module

public import PaperLib.Geometry.Convex.OrthogonalShadow

import PaperLib.Geometry.Convex.Polytope.MakaiVolume
import PaperLib.Geometry.Convex.Polytope.SimplexCriteria
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Equality Characterizations in Zhang's Inequality

Equality characterizations for Zhang's projection-volume inequality (1991) and its planar
two-chord determinant bound, together with concrete benchmarks and sharpness witnesses:

- **Planar four-point determinant equality**
  (`Convex.eq_convexHull_and_triangle_or_quad_of_volumeReal_eq_half_areaForm`,
  `Convex.eq_diagonal_sub_of_quad_volumeReal_eq`): when a planar full-dimensional convex body `K`
  attains `volume.real K = 2⁻¹ * |o.areaForm (p₃ - p₁) (p₄ - p₂)|` on `p₁, p₂, p₃, p₄ ∈ K`,
  `K = convexHull ℝ {p₁, p₂, p₃, p₄}` is either a triangle (`IsSimplex K`) or a convex
  quadrilateral with intersecting open diagonals `[p₁, p₃]` and `[p₂, p₄]` and extreme points
  `{p₁, p₂, p₃, p₄}`.
- **General-dimension Steiner bipyramid and polytope vertex-count characterization**
  (`Convex.steinerSymmetral_eq_bipyramid_of_zhang_eq`,
  `Convex.subsingleton_fiber_of_steinerSymmetral_eq_bipyramid`,
  `Convex.isPolytope_and_ncard_extremePoints_le_add_two_of_zhang_eq`): equality in
  `Convex.zhang_inequality_sub` forces `Set.steinerSymmetral (a - b) K` to equal the symmetric
  bipyramid over `PaperLib.Convex.hyperplaneProj (a - b) K`; whenever `orthShadow (a - b) K` is
  a polytope with `m` extreme points, `K` is a polytope with at most `m + 2` extreme points
  (in particular `≤ 5` over a triangle and `≤ 6` over a quadrilateral).
- **Concrete benchmarks and sharpness witnesses**: exact equality on `TauCeti.fullSimplex 2`,
  `Convex.symmUnitCube 2`, and `TauCeti.fullSimplex 3`; strict inequality on `Metric.closedBall 0 1`
  in `ℝ²`; necessity of `u ∈ K - K` and nonempty interior.

## Main declarations

- `Convex.eq_convexHull_and_triangle_or_quad_of_volumeReal_eq_half_areaForm`,
  `Convex.eq_diagonal_sub_of_quad_volumeReal_eq`.
- `Convex.steinerSymmetral_eq_bipyramid_of_zhang_eq`,
  `Convex.subsingleton_fiber_of_steinerSymmetral_eq_bipyramid`,
  `Convex.isPolytope_and_ncard_extremePoints_le_add_two_of_zhang_eq`,
  `Convex.isPolytope_and_ncard_extremePoints_le_five_of_zhang_eq_triangle`,
  `Convex.isPolytope_and_ncard_extremePoints_le_six_of_zhang_eq_quad`.
- `Convex.two_inv_mul_abs_areaForm_eq_volumeReal_fullSimplex_two`,
  `Convex.two_inv_mul_abs_areaForm_eq_volumeReal_symmUnitCube_two`,
  `Convex.zhang_inequality_sub_eq_fullSimplex_three`,
  `Convex.zhang_inequality_strict_closedBall_two`,
  `Convex.exists_not_mem_sub_violating_zhang_inequality`,
  `Convex.exists_empty_interior_eq_not_isSimplex_not_diag`.
-/

public section

open Module MeasureTheory Set
open scoped EuclideanGeometry InnerProductSpace Pointwise RealInnerProductSpace

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Planar four-point determinant equality characterization -/

section PlanarFourPointEquality

private lemma extremePoints_image_affineEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ᵃ[ℝ] F) (s : Set E) :
    e '' s.extremePoints ℝ = (e '' s).extremePoints ℝ := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  have hseg : ∀ a b : E, e '' openSegment ℝ a b = openSegment ℝ (e a) (e b) := fun a b ↦
    image_openSegment ℝ e.toAffineMap a b
  simp only [mem_extremePoints, e.surjective.forall, e.injective.mem_set_image,
    e.injective.eq_iff, ← hseg]

private noncomputable def finTwoBasisEquiv (e₁ e₂ : EuclideanSpace ℝ (Fin 2))
    (hd : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun z ↦ z 0 • e₁ + z 1 • e₂
    invFun := fun z ↦
      !₂[(z 0 * e₂ 1 - z 1 * e₂ 0) / (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0),
        (e₁ 0 * z 1 - e₁ 1 * z 0) / (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0)]
    map_add' := fun x y ↦ by simp [add_smul]; abel
    map_smul' := fun c x ↦ by simp [smul_add, smul_smul]
    left_inv := fun z ↦ by
      have hd' : e₁ 0 * e₂ 1 - e₂ 0 * e₁ 1 ≠ 0 := fun h ↦ hd (by linear_combination h)
      ext i; revert i; rw [Fin.forall_fin_two]; constructor
      · dsimp; field_simp [hd, hd']; ring
      · dsimp; field_simp [hd, hd']; ring
    right_inv := fun z ↦ by
      have hd'' : e₂ 1 * e₁ 0 - e₂ 0 * e₁ 1 ≠ 0 := fun h ↦ hd (by linear_combination h)
      ext i; revert i; rw [Fin.forall_fin_two]; constructor
      · dsimp; field_simp [hd'']; ring
      · dsimp; field_simp [hd'']; ring }

private lemma finTwoBasisEquiv_apply (e₁ e₂ : EuclideanSpace ℝ (Fin 2))
    (hd : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 ≠ 0) (z : EuclideanSpace ℝ (Fin 2)) :
    finTwoBasisEquiv e₁ e₂ hd z = z 0 • e₁ + z 1 • e₂ := rfl

private lemma finTwoBasisEquiv_det (e₁ e₂ : EuclideanSpace ℝ (Fin 2))
    (hd : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 ≠ 0) :
    LinearMap.det (finTwoBasisEquiv e₁ e₂ hd :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hM0 (j : Fin 2) :
      LinearMap.toMatrix b b (finTwoBasisEquiv e₁ e₂ hd) j 0 = e₁ j := by
    simp [b, LinearMap.toMatrix_apply, finTwoBasisEquiv_apply, EuclideanSpace.basisFun_apply]
  have hM1 (j : Fin 2) :
      LinearMap.toMatrix b b (finTwoBasisEquiv e₁ e₂ hd) j 1 = e₂ j := by
    simp [b, LinearMap.toMatrix_apply, finTwoBasisEquiv_apply, EuclideanSpace.basisFun_apply]
  rw [hM0 0, hM0 1, hM1 0, hM1 1]; ring

private lemma volumeReal_triangle_finTwo (a b c : EuclideanSpace ℝ (Fin 2)) :
    volume.real (convexHull ℝ (Set.range ![a, b, c])) =
      2⁻¹ * |EuclideanGeometry.stdPlaneOrientation.areaForm (b - a) (c - a)| := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![a, b, c]
  have hvol := volumeReal_convexHull_range_eq_abs_det_vertexDiffLinearMap p
  let bas := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let M := LinearMap.toMatrix bas bas (vertexDiffLinearMap p)
  have hdet : LinearMap.det (vertexDiffLinearMap p) = M.det :=
    (LinearMap.det_toMatrix bas (vertexDiffLinearMap p)).symm
  have hM (k j : Fin 2) : M k j = p k.castSucc j - p k.succ j := by
    rw [show M k j = bas.repr (vertexDiffLinearMap p (bas j)) k from
      LinearMap.toMatrix_apply bas bas (vertexDiffLinearMap p) k j,
      show bas j = EuclideanSpace.single j 1 by simp [bas]]
    simp [bas, EuclideanSpace.basisFun_repr, vertexDiffLinearMap_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply]
  have hdet_eq : M.det = EuclideanGeometry.stdPlaneOrientation.areaForm (b - a) (c - a) := by
    rw [Matrix.det_fin_two, hM 0 0, hM 0 1, hM 1 0, hM 1 1]
    simp [p, EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
    ring
  rw [hvol, hdet, hdet_eq]; norm_num [Nat.factorial]

private lemma isSimplex_triangle_finTwo {a b c : EuclideanSpace ℝ (Fin 2)}
    (hne : EuclideanGeometry.stdPlaneOrientation.areaForm (b - a) (c - a) ≠ 0) :
    IsSimplex (convexHull ℝ (Set.range ![a, b, c])) := by
  have hind := (EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent
    a b c).mp hne
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 = 3 := by
    rw [finrank_euclideanSpace_fin]
  let e : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1) ≃ Fin 3 := finCongr hrank
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2))
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
    ⟨![a, b, c] ∘ e, hind.comp_embedding e.toEmbedding⟩
  refine ⟨inferInstance, s, ?_⟩
  rw [Affine.Simplex.closedSimplex_def]
  congr 1
  simp [s, Set.range_comp]

private lemma eq_triangle_of_subset_and_area {K₀ S : Set (EuclideanSpace ℝ (Fin 2))}
    (hK₀ : IsConvexBody K₀) (hvol : volume.real K₀ = 2⁻¹) (hS_sub : S ⊆ K₀)
    {a b c : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (harea : |EuclideanGeometry.stdPlaneOrientation.areaForm (b - a) (c - a)| = 1) :
    K₀ = convexHull ℝ S ∧ IsSimplex K₀ := by
  let Δ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (Set.range ![a, b, c])
  have hΔ_sub : Δ ⊆ convexHull ℝ S := convexHull_mono (by
    rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption)
  have hS_conv_sub : convexHull ℝ S ⊆ K₀ := convexHull_min hS_sub hK₀.convex
  have hne : EuclideanGeometry.stdPlaneOrientation.areaForm (b - a) (c - a) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at harea; norm_num at harea
  have hΔ_simp : IsSimplex Δ := isSimplex_triangle_finTwo hne
  have hΔ_vol : volume.real Δ = 2⁻¹ := by
    rw [volumeReal_triangle_finTwo, harea, mul_one]
  have hK₀_eq_Δ : Δ = K₀ := eq_of_subset_of_volume_real_le hΔ_simp.isClosed hK₀.convex
    hΔ_simp.nonempty_interior (hΔ_sub.trans hS_conv_sub) hK₀.isCompact.isBounded
    (by linarith)
  exact ⟨Subset.antisymm (hK₀_eq_Δ ▸ hΔ_sub) hS_conv_sub, hK₀_eq_Δ ▸ hΔ_simp⟩

private lemma mem_extremePoints_of_unique_max_finTwo
    {Q₀ : Set (EuclideanSpace ℝ (Fin 2))} {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ Q₀) (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) {M : ℝ}
    (hM : M < L v) (hB₀_ne : ({x : EuclideanSpace ℝ (Fin 2) | L x ≤ M}).Nonempty)
    (hQ₀ : ∀ w ∈ Q₀, w = v ∨ L w ≤ M) :
    v ∈ (convexHull ℝ Q₀).extremePoints ℝ := by
  let B₀ : Set (EuclideanSpace ℝ (Fin 2)) := {x | L x ≤ M}
  have hB₀_conv : Convex ℝ B₀ := (convex_Iic M).linear_preimage L
  refine ⟨subset_convexHull ℝ Q₀ hv, fun a ha b hb ⟨t, s, ht, hs, hts, htab⟩ ↦ ?_⟩
  have hle_v : ∀ x ∈ convexHull ℝ Q₀, L x ≤ L v := convexHull_min (fun w hw ↦
    (hQ₀ w hw).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (h.trans hM.le))
    ((convex_Iic (L v)).linear_preimage L)
  have hsum : t * L a + s * L b = L v := by
    have := congrArg L htab; simpa [map_add, map_smul, smul_eq_mul] using this
  have h1 := hle_v a ha; have h2 := hle_v b hb
  have hLa : L a = L v := by
    by_contra hne
    have hlt := lt_of_le_of_ne h1 hne
    have hm1 := mul_lt_mul_of_pos_left hlt ht
    have hm2 := mul_le_mul_of_nonneg_left h2 hs.le
    linarith [show t * L v + s * L v = L v by rw [← add_mul, hts, one_mul]]
  have hsub : convexHull ℝ Q₀ ⊆ convexHull ℝ (insert v B₀) := convexHull_mono fun w hw ↦
    (hQ₀ w hw).elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr h)
  have huniq : ∀ x ∈ convexHull ℝ Q₀, L x = L v → x = v := fun x hx hLx ↦ by
    have hx' := hsub hx
    rw [convexHull_insert_eq_lineMap hB₀_ne hB₀_conv] at hx'
    obtain ⟨c, hc, y, hy, rfl⟩ := hx'
    have hLy : L y ≤ M := hy
    have heq : (1 - c) * L y + c * L v = L v := by
      simpa [map_add, map_smul, smul_eq_mul] using hLx
    have hc1 : c = 1 := by nlinarith [hc.1, hc.2]
    rw [hc1]; simp
  exact huniq a ha hLa

private lemma convexHull_four_eq_of_unit_coords {K₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hK₀ : IsConvexBody K₀) (hvol : volume.real K₀ = 2⁻¹) {α β : ℝ}
    (h00 : !₂[(0 : ℝ), 0] ∈ K₀) (h10 : !₂[(1 : ℝ), 0] ∈ K₀)
    (hab : !₂[α, β] ∈ K₀) (hab1 : !₂[α, β + 1] ∈ K₀) :
    let Q₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {!₂[(0 : ℝ), 0], !₂[α, β], !₂[(1 : ℝ), 0], !₂[α, β + 1]}
    K₀ = convexHull ℝ Q₀ ∧
      (IsSimplex K₀ ∨
        ((openSegment ℝ !₂[(0 : ℝ), 0] !₂[(1 : ℝ), 0] ∩
            openSegment ℝ !₂[α, β] !₂[α, β + 1]).Nonempty ∧
          0 < α ∧ α < 1 ∧ -1 < β ∧ β < 0 ∧
          K₀.extremePoints ℝ = Q₀)) := by
  intro Q₀
  have hQ₀_sub : Q₀ ⊆ K₀ := by
    rintro x (rfl | rfl | rfl | rfl) <;> assumption
  have htri_le : ∀ a b c : EuclideanSpace ℝ (Fin 2), a ∈ K₀ → b ∈ K₀ → c ∈ K₀ →
      |EuclideanGeometry.stdPlaneOrientation.areaForm (b - a) (c - a)| ≤ 1 := by
    intro a b c ha hb hc
    have hsub : convexHull ℝ (Set.range ![a, b, c]) ⊆ K₀ := convexHull_min
      (by rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption) hK₀.convex
    have hle : volume.real (convexHull ℝ (Set.range ![a, b, c])) ≤ volume.real K₀ :=
      measureReal_mono hsub hK₀.isCompact.measure_lt_top.ne
    rw [volumeReal_triangle_finTwo, hvol] at hle
    linarith
  have hβ1_le : |β + 1| ≤ 1 := by
    simpa [EuclideanGeometry.stdPlaneOrientation_areaForm_apply] using
      htri_le !₂[0, 0] !₂[1, 0] !₂[α, β + 1] h00 h10 hab1
  have hβ_le : |β| ≤ 1 := by
    simpa [EuclideanGeometry.stdPlaneOrientation_areaForm_apply] using
      htri_le !₂[0, 0] !₂[1, 0] !₂[α, β] h00 h10 hab
  have hα1_le : |1 - α| ≤ 1 := by
    have h := htri_le !₂[α, β] !₂[α, β + 1] !₂[1, 0] hab hab1 h10
    rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply] at h
    have hval : (!₂[α, β + 1] - !₂[α, β]) 0 * (!₂[(1 : ℝ), 0] - !₂[α, β]) 1 -
        (!₂[α, β + 1] - !₂[α, β]) 1 * (!₂[(1 : ℝ), 0] - !₂[α, β]) 0 = -(1 - α) := by simp
    rw [hval, abs_neg] at h
    exact h
  have hα_le : |α| ≤ 1 := by
    have h := htri_le !₂[α, β] !₂[α, β + 1] !₂[0, 0] hab hab1 h00
    rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply] at h
    have hval : (!₂[α, β + 1] - !₂[α, β]) 0 * (!₂[(0 : ℝ), 0] - !₂[α, β]) 1 -
        (!₂[α, β + 1] - !₂[α, β]) 1 * (!₂[(0 : ℝ), 0] - !₂[α, β]) 0 = α := by simp
    rw [hval] at h
    exact h
  have hβ_low : -1 ≤ β := (abs_le.mp hβ_le).1
  have hβ_high : β ≤ 0 := by linarith [(abs_le.mp hβ1_le).2]
  have hα_low : 0 ≤ α := by linarith [(abs_le.mp hα1_le).2]
  have hα_high : α ≤ 1 := (abs_le.mp hα_le).2
  have hmem00 : !₂[(0 : ℝ), 0] ∈ Q₀ := by simp [Q₀]
  have hmemab : !₂[α, β] ∈ Q₀ := by simp [Q₀]
  have hmem10 : !₂[(1 : ℝ), 0] ∈ Q₀ := by simp [Q₀]
  have hmemab1 : !₂[α, β + 1] ∈ Q₀ := by simp [Q₀]
  rcases eq_or_lt_of_le hβ_high with rfl | hβ_neg
  · have h := eq_triangle_of_subset_and_area hK₀ hvol hQ₀_sub hmem00 hmem10 hmemab1
      (by simp [EuclideanGeometry.stdPlaneOrientation_areaForm_apply])
    exact ⟨h.1, Or.inl h.2⟩
  rcases eq_or_lt_of_le hβ_low with hβ_m1 | hβ_gt
  · have h := eq_triangle_of_subset_and_area hK₀ hvol hQ₀_sub hmem00 hmem10 hmemab
      (by simp [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, ← hβ_m1])
    exact ⟨h.1, Or.inl h.2⟩
  rcases eq_or_lt_of_le hα_low with rfl | hα_pos
  · have h := eq_triangle_of_subset_and_area hK₀ hvol hQ₀_sub hmemab hmemab1 hmem10
      (by simp [EuclideanGeometry.stdPlaneOrientation_areaForm_apply])
    exact ⟨h.1, Or.inl h.2⟩
  rcases eq_or_lt_of_le hα_high with rfl | hα_lt
  · have h := eq_triangle_of_subset_and_area hK₀ hvol hQ₀_sub hmemab hmemab1 hmem00
      (by simp [EuclideanGeometry.stdPlaneOrientation_areaForm_apply])
    exact ⟨h.1, Or.inl h.2⟩
  · let poly₀ : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
      ⟨![!₂[(0 : ℝ), 0], !₂[α, β], !₂[(1 : ℝ), 0], !₂[α, β + 1]]⟩
    have hrot4 : finRotate 4 0 = 1 ∧ finRotate 4 1 = 2 ∧
        finRotate 4 2 = 3 ∧ finRotate 4 3 = 0 := by decide
    have hpoly_pos : poly₀.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
      refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
      fin_cases i <;> fin_cases k <;>
        simp [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, poly₀,
          EuclideanGeometry.stdPlaneOrientation_areaForm_apply, hrot4] at hki hkr ⊢
      all_goals nlinarith
    have hhull_eq : poly₀.hull ℝ = convexHull ℝ Q₀ := by
      rw [Polygon.hull_def]; congr 1
      ext x; simp only [Polygon.mem_vertexSet_iff, Q₀, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [poly₀]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    have hvol_hull : volume.real (poly₀.hull ℝ) = 2⁻¹ := by
      rw [hpoly_pos.measureReal_hull_eq_signedArea, Polygon.signedArea_four_eq_diag]
      simp [poly₀, EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
    have hΔ_sub : convexHull ℝ (Set.range ![!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[α, β + 1]]) ⊆
        convexHull ℝ Q₀ := convexHull_mono (by
      rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [Q₀])
    have hΔ_simp : IsSimplex
        (convexHull ℝ (Set.range ![!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[α, β + 1]])) :=
      isSimplex_triangle_finTwo (by
        simp [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]; linarith)
    have hhull_closed : IsClosed (poly₀.hull ℝ) := by
      rw [Polygon.hull_def]
      exact (Set.finite_range poly₀.1).isCompact.convexHull.isClosed
    have hK₀_eq : K₀ = convexHull ℝ Q₀ := by
      rw [← hhull_eq]
      exact (eq_of_subset_of_volume_real_le hhull_closed hK₀.convex
        (hΔ_simp.nonempty_interior.mono (interior_mono (hhull_eq ▸ hΔ_sub)))
        (hhull_eq ▸ convexHull_min hQ₀_sub hK₀.convex)
        hK₀.isCompact.isBounded (by linarith)).symm
    have hdiag : (openSegment ℝ !₂[(0 : ℝ), 0] !₂[(1 : ℝ), 0] ∩
        openSegment ℝ !₂[α, β] !₂[α, β + 1]).Nonempty := by
      refine ⟨!₂[α, 0], ⟨1 - α, α, by linarith, hα_pos, by ring, ?_⟩,
        ⟨β + 1, -β, by linarith, by linarith, by ring, ?_⟩⟩ <;>
        · ext i; fin_cases i <;> simp <;> ring
    have hext : K₀.extremePoints ℝ = Q₀ := by
      rw [hK₀_eq]
      refine Subset.antisymm extremePoints_convexHull_subset ?_
      rintro x (rfl | rfl | rfl | rfl)
      · refine mem_extremePoints_of_unique_max_finTwo hmem00
          (-(EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap)
          (M := -α) (by simp; linarith) ⟨!₂[1, 0], by simp; linarith⟩ ?_
        rintro w (rfl | rfl | rfl | rfl) <;>
          [exact Or.inl rfl; (right; simp); (right; simp; linarith); (right; simp)]
      · refine mem_extremePoints_of_unique_max_finTwo hmemab
          (-(EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap)
          (M := 0) (by simp; linarith) ⟨!₂[0, 0], by simp⟩ ?_
        rintro w (rfl | rfl | rfl | rfl) <;>
          [(right; simp); exact Or.inl rfl; (right; simp); (right; simp; linarith)]
      · refine mem_extremePoints_of_unique_max_finTwo hmem10
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap
          (M := α) (by simp; linarith) ⟨!₂[0, 0], by simp; linarith⟩ ?_
        rintro w (rfl | rfl | rfl | rfl) <;>
          [(right; simp; linarith); (right; simp); exact Or.inl rfl; (right; simp)]
      · refine mem_extremePoints_of_unique_max_finTwo hmemab1
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap
          (M := 0) (by simp; linarith) ⟨!₂[0, 0], by simp⟩ ?_
        rintro w (rfl | rfl | rfl | rfl) <;>
          [(right; simp); (right; simp; linarith); (right; simp); exact Or.inl rfl]
    exact ⟨hK₀_eq, Or.inr ⟨hdiag, hα_pos, hα_lt, hβ_gt, hβ_neg, hext⟩⟩

/-- **Planar four-point Zhang equality characterization**: if a full-dimensional planar convex
body `K` attains equality `volume.real K = 2⁻¹ * |o.areaForm (p₃ - p₁) (p₄ - p₂)|` on four
points `p₁, p₂, p₃, p₄ ∈ K`, then `K = convexHull ℝ {p₁, p₂, p₃, p₄}` and either `K` is a
triangle (`IsSimplex K`) or `p₁, p₂, p₃, p₄` are pairwise distinct vertices with intersecting
open diagonals `[p₁, p₃]` and `[p₂, p₄]` and `K.extremePoints ℝ = {p₁, p₂, p₃, p₄}`. -/
theorem eq_convexHull_and_triangle_or_quad_of_volumeReal_eq_half_areaForm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2)) {K : Set E} (hK : IsConvexBody K)
    {p₁ p₂ p₃ p₄ : E} (hp₁ : p₁ ∈ K) (hp₂ : p₂ ∈ K) (hp₃ : p₃ ∈ K) (hp₄ : p₄ ∈ K)
    (hvol : volume.real K = 2⁻¹ * |o.areaForm (p₃ - p₁) (p₄ - p₂)|) :
    K = convexHull ℝ {p₁, p₂, p₃, p₄} ∧
      (IsSimplex K ∨
        ((openSegment ℝ p₁ p₃ ∩ openSegment ℝ p₂ p₄).Nonempty ∧
          p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
          K.extremePoints ℝ = {p₁, p₂, p₃, p₄})) := by
  let U : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2)))
      (finCongr (by rw [(Fact.out : Module.finrank ℝ E = 2), finrank_euclideanSpace_fin]))
  let K₁ : Set (EuclideanSpace ℝ (Fin 2)) := U '' K
  have hK₁ : IsConvexBody K₁ := hK.image_affineEquiv U.toLinearEquiv.toAffineEquiv
  have hvol₁ : volume.real K₁ = volume.real K := by
    rw [measureReal_def, measureReal_def, volume_image_linearIsometryEquiv U]
  have harea_eq : |EuclideanGeometry.stdPlaneOrientation.areaForm (U p₃ - U p₁) (U p₄ - U p₂)| =
      |o.areaForm (p₃ - p₁) (p₄ - p₂)| := by
    rw [← sq_eq_sq_iff_abs_eq_abs, ← map_sub, ← map_sub]
    have h1 := EuclideanGeometry.stdPlaneOrientation.inner_sq_add_areaForm_sq
      (U (p₃ - p₁)) (U (p₄ - p₂))
    have h2 := o.inner_sq_add_areaForm_sq (p₃ - p₁) (p₄ - p₂)
    rw [U.norm_map, U.norm_map, U.inner_map_map] at h1
    linarith
  let e₁ : EuclideanSpace ℝ (Fin 2) := U p₃ - U p₁
  let e₂ : EuclideanSpace ℝ (Fin 2) := U p₄ - U p₂
  let d : ℝ := EuclideanGeometry.stdPlaneOrientation.areaForm e₁ e₂
  have hd : d ≠ 0 := by
    intro h0
    have hpos : 0 < volume.real K := hK.volumeReal_pos
    rw [hvol, ← harea_eq, show EuclideanGeometry.stdPlaneOrientation.areaForm (U p₃ - U p₁)
      (U p₄ - U p₂) = d from rfl, h0, abs_zero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hd' : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 ≠ 0 := by
    simpa [d, EuclideanGeometry.stdPlaneOrientation_areaForm_apply] using hd
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := finTwoBasisEquiv e₁ e₂ hd'
  have hL_det : LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = d :=
    (finTwoBasisEquiv_det e₁ e₂ hd').trans
      (EuclideanGeometry.stdPlaneOrientation_areaForm_apply e₁ e₂).symm
  let A : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (U p₁))
  let K₀ : Set (EuclideanSpace ℝ (Fin 2)) := A.symm '' K₁
  have hK₀ : IsConvexBody K₀ := hK₁.image_affineEquiv A.symm
  have hvol₀ : volume.real K₀ = 2⁻¹ := by
    have himg : A '' K₀ = K₁ := by
      ext x; exact ⟨fun ⟨y, ⟨z, hz, hyz⟩, hyx⟩ ↦ hyx ▸ by simpa [← hyz] using hz,
        fun hx ↦ ⟨A.symm x, ⟨x, hx, rfl⟩, A.apply_symm_apply x⟩⟩
    have hvadd_img : A '' K₀ = U p₁ +ᵥ ((L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 2)) '' K₀) := by
      ext z; simp only [mem_image, mem_vadd_set, vadd_eq_add]; constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨L w, ⟨w, hw, rfl⟩, by simp [A, add_comm]⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, by simp [A, add_comm]⟩
    have hK₁_eq : volume.real K₁ = |d| * volume.real K₀ := by
      rw [← himg, hvadd_img, measureReal_def, measure_vadd,
        Measure.addHaar_image_linearMap, hL_det, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg d), ← measureReal_def]
    rw [hvol₁, hvol, ← harea_eq] at hK₁_eq
    change 2⁻¹ * |d| = |d| * volume.real K₀ at hK₁_eq
    have hd_pos : 0 < |d| := abs_pos.mpr hd
    nlinarith
  have hA00 : A !₂[(0 : ℝ), 0] = U p₁ := by
    have hL0 : L !₂[(0 : ℝ), 0] = 0 := by simp [L, finTwoBasisEquiv_apply]
    change L !₂[(0 : ℝ), 0] + U p₁ = U p₁
    rw [hL0, zero_add]
  have hA10 : A !₂[(1 : ℝ), 0] = U p₃ := by
    have hL1 : L !₂[(1 : ℝ), 0] = e₁ := by simp [L, finTwoBasisEquiv_apply]
    change L !₂[(1 : ℝ), 0] + U p₁ = U p₃
    rw [hL1]; simp [e₁]
  let α : ℝ := (A.symm (U p₂)) 0
  let β : ℝ := (A.symm (U p₂)) 1
  have hAab : A !₂[α, β] = U p₂ := by
    have hvec : !₂[α, β] = A.symm (U p₂) := by ext i; fin_cases i <;> rfl
    rw [hvec, A.apply_symm_apply]
  have hAab1 : A !₂[α, β + 1] = U p₄ := by
    have hvec : !₂[α, β + 1] = !₂[α, β] + !₂[0, 1] := by ext i; fin_cases i <;> simp
    have hL01 : L !₂[(0 : ℝ), 1] = e₂ := by simp [L, finTwoBasisEquiv_apply]
    have hAadd : A (!₂[α, β] + !₂[0, 1]) = A !₂[α, β] + L !₂[0, 1] := by
      change L (!₂[α, β] + !₂[0, 1]) + U p₁ = (L !₂[α, β] + U p₁) + L !₂[0, 1]
      rw [map_add]; abel
    rw [hvec, hAadd, hAab, hL01]
    simp [e₂]
  have h00 : !₂[(0 : ℝ), 0] ∈ K₀ := ⟨U p₁, ⟨p₁, hp₁, rfl⟩, by rw [← hA00, A.symm_apply_apply]⟩
  have h10 : !₂[(1 : ℝ), 0] ∈ K₀ := ⟨U p₃, ⟨p₃, hp₃, rfl⟩, by rw [← hA10, A.symm_apply_apply]⟩
  have hab : !₂[α, β] ∈ K₀ := ⟨U p₂, ⟨p₂, hp₂, rfl⟩, by rw [← hAab, A.symm_apply_apply]⟩
  have hab1 : !₂[α, β + 1] ∈ K₀ := ⟨U p₄, ⟨p₄, hp₄, rfl⟩, by rw [← hAab1, A.symm_apply_apply]⟩
  obtain ⟨hK₀_eq, hcases⟩ := convexHull_four_eq_of_unit_coords hK₀ hvol₀ h00 h10 hab hab1
  let B : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] E := A.trans U.symm.toLinearEquiv.toAffineEquiv
  have hBK₀ : B '' K₀ = K := by
    ext x; simp only [B, K₀, K₁, AffineEquiv.trans_apply, mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      simp [A.apply_symm_apply, hy]
    · intro hx
      refine ⟨A.symm (U x), ⟨U x, ⟨x, hx, rfl⟩, rfl⟩, by simp⟩
  have hB00 : B !₂[(0 : ℝ), 0] = p₁ := by simp [B, hA00]
  have hB10 : B !₂[(1 : ℝ), 0] = p₃ := by simp [B, hA10]
  have hBab : B !₂[α, β] = p₂ := by simp [B, hAab]
  have hBab1 : B !₂[α, β + 1] = p₄ := by simp [B, hAab1]
  have hK_eq : K = convexHull ℝ {p₁, p₂, p₃, p₄} := by
    rw [← hBK₀, hK₀_eq, ← B.coe_toAffineMap, AffineMap.image_convexHull]
    congr 1; ext z; simp only [mem_image, mem_insert_iff, mem_singleton_iff, B.coe_toAffineMap]
    constructor
    · rintro ⟨w, (rfl | rfl | rfl | rfl), rfl⟩ <;> [rw [hB00]; rw [hBab]; rw [hB10]; rw [hBab1]] <;>
        simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨!₂[0, 0], Or.inl rfl, hB00⟩
      · exact ⟨!₂[α, β], Or.inr (Or.inl rfl), hBab⟩
      · exact ⟨!₂[1, 0], Or.inr (Or.inr (Or.inl rfl)), hB10⟩
      · exact ⟨!₂[α, β + 1], Or.inr (Or.inr (Or.inr rfl)), hBab1⟩
  refine ⟨hK_eq, ?_⟩
  rcases hcases with hsimp | ⟨hdiag, hα_pos, hα_lt, hβ_gt, hβ_neg, hext⟩
  · exact Or.inl (hBK₀ ▸ (isSimplex_image_affineEquiv B K₀).mpr hsimp)
  · right
    have hdiag' : (openSegment ℝ p₁ p₃ ∩ openSegment ℝ p₂ p₄).Nonempty := by
      obtain ⟨m, hm1, hm2⟩ := hdiag
      refine ⟨B m, ?_, ?_⟩
      · rw [← hB00, ← hB10, ← B.coe_toAffineMap, ← image_openSegment ℝ B.toAffineMap]
        exact ⟨m, hm1, rfl⟩
      · rw [← hBab, ← hBab1, ← B.coe_toAffineMap, ← image_openSegment ℝ B.toAffineMap]
        exact ⟨m, hm2, rfl⟩
    have hne : !₂[(0 : ℝ), 0] ≠ !₂[α, β] ∧ !₂[(0 : ℝ), 0] ≠ !₂[(1 : ℝ), 0] ∧
        !₂[(0 : ℝ), 0] ≠ !₂[α, β + 1] ∧ !₂[α, β] ≠ !₂[(1 : ℝ), 0] ∧
        !₂[α, β] ≠ !₂[α, β + 1] ∧ !₂[(1 : ℝ), 0] ≠ !₂[α, β + 1] :=
      let f0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
      let f1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 1
      ⟨fun h ↦ by have := congrArg f0 h; dsimp [f0] at this; linarith,
        fun h ↦ by have := congrArg f0 h; dsimp [f0] at this; linarith,
        fun h ↦ by have := congrArg f0 h; dsimp [f0] at this; linarith,
        fun h ↦ by have := congrArg f0 h; dsimp [f0] at this; linarith,
        fun h ↦ by have := congrArg f1 h; dsimp [f1] at this; linarith,
        fun h ↦ by have := congrArg f0 h; dsimp [f0] at this; linarith⟩
    have hext' : K.extremePoints ℝ = {p₁, p₂, p₃, p₄} := by
      rw [← hBK₀, ← extremePoints_image_affineEquiv B K₀, hext]
      ext z; simp only [mem_image, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ hw.elim (fun h1 ↦ Or.inl (h1 ▸ hB00)) fun h1 ↦
          h1.elim (fun h2 ↦ Or.inr (Or.inl (h2 ▸ hBab))) fun h2 ↦
            h2.elim (fun h3 ↦ Or.inr (Or.inr (Or.inl (h3 ▸ hB10))))
              (fun h3 ↦ Or.inr (Or.inr (Or.inr (h3 ▸ hBab1)))),
        fun h ↦ h.elim (fun h1 ↦ ⟨!₂[0, 0], Or.inl rfl, h1 ▸ hB00⟩) fun h1 ↦
          h1.elim (fun h2 ↦ ⟨!₂[α, β], Or.inr (Or.inl rfl), h2 ▸ hBab⟩) fun h2 ↦
            h2.elim (fun h3 ↦ ⟨!₂[1, 0], Or.inr (Or.inr (Or.inl rfl)), h3 ▸ hB10⟩)
              (fun h3 ↦ ⟨!₂[α, β + 1], Or.inr (Or.inr (Or.inr rfl)), h3 ▸ hBab1⟩)⟩
    refine ⟨hdiag', fun h ↦ hne.1 (B.injective (hB00.trans (h.trans hBab.symm))),
      fun h ↦ hne.2.1 (B.injective (hB00.trans (h.trans hB10.symm))),
      fun h ↦ hne.2.2.1 (B.injective (hB00.trans (h.trans hBab1.symm))),
      fun h ↦ hne.2.2.2.1 (B.injective (hBab.trans (h.trans hB10.symm))),
      fun h ↦ hne.2.2.2.2.1 (B.injective (hBab.trans (h.trans hBab1.symm))),
      fun h ↦ hne.2.2.2.2.2 (B.injective (hB10.trans (h.trans hBab1.symm))), hext'⟩

/-- **Planar difference-chord quadrilateral characterization**: if a non-simplicial planar convex
body `K` attains `volume.real K = 2⁻¹ * |o.areaForm u v|` for `u, v ∈ K - K`, then `u = p₃ - p₁`
and `v = p₄ - p₂` are the two diagonals of a convex quadrilateral
`K = convexHull ℝ {p₁, p₂, p₃, p₄}` whose four vertices are `K.extremePoints ℝ`. -/
theorem eq_diagonal_sub_of_quad_volumeReal_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fact (Module.finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2)) {K : Set E}
    (hK : IsConvexBody K) (hnot : ¬ IsSimplex K) {u v : E} (hu : u ∈ K - K) (hv : v ∈ K - K)
    (hvol : volume.real K = 2⁻¹ * |o.areaForm u v|) :
    ∃ p₁ p₂ p₃ p₄ : E,
      p₁ ∈ K ∧ p₂ ∈ K ∧ p₃ ∈ K ∧ p₄ ∈ K ∧
      u = p₃ - p₁ ∧ v = p₄ - p₂ ∧
      K = convexHull ℝ {p₁, p₂, p₃, p₄} ∧
      (openSegment ℝ p₁ p₃ ∩ openSegment ℝ p₂ p₄).Nonempty ∧
      K.extremePoints ℝ = {p₁, p₂, p₃, p₄} := by
  obtain ⟨p₃, hp₃, p₁, hp₁, rfl⟩ := Set.mem_sub.mp hu
  obtain ⟨p₄, hp₄, p₂, hp₂, rfl⟩ := Set.mem_sub.mp hv
  obtain ⟨hK_eq, hcases⟩ := eq_convexHull_and_triangle_or_quad_of_volumeReal_eq_half_areaForm
    o hK hp₁ hp₂ hp₃ hp₄ hvol
  rcases hcases with hsimp | ⟨hdiag, _, _, _, _, _, _, hext⟩
  · exact (hnot hsimp).elim
  · exact ⟨p₁, p₂, p₃, p₄, hp₁, hp₂, hp₃, hp₄, rfl, rfl, hK_eq, hdiag, hext⟩

end PlanarFourPointEquality

/-! ### 2. General-dimension Steiner bipyramid and vertex-count characterizations -/

section GeneralDimensionEquality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Zhang equality Steiner-bipyramid characterization**: if a full-dimensional convex body
`K ⊆ E` attains equality in `Convex.zhang_inequality_sub` along a nonzero chord `u = a - b`,
then `Set.steinerSymmetral u K` equals the symmetric bipyramid over
`PaperLib.Convex.hyperplaneProj u K`. -/
theorem steinerSymmetral_eq_bipyramid_of_zhang_eq [Nontrivial E] {K : Set E}
    (hK : IsConvexBody K) {a b : E} (ha : a ∈ K) (hb : b ∈ K) (hab : a - b ≠ 0)
    (hvol : volume.real K =
      (Module.finrank ℝ E : ℝ)⁻¹ * ‖a - b‖ * volume.real (orthShadow (a - b) K)) :
    let u := a - b
    let e := ‖u‖⁻¹ • u
    let y₀ := EuclideanGeometry.orthComplProj u a
    Set.steinerSymmetral u K =
      convexHull ℝ
        ({y₀ + (‖u‖ / 2) • e, y₀ - (‖u‖ / 2) • e} ∪ PaperLib.Convex.hyperplaneProj u K) := by
  intro u e y₀
  have he : ‖e‖ = 1 := norm_smul_inv_norm hab
  let C : Set E :=
    convexHull ℝ ({y₀ + (‖u‖ / 2) • e, y₀ - (‖u‖ / 2) • e} ∪ PaperLib.Convex.hyperplaneProj u K)
  have hC_sub : C ⊆ Set.steinerSymmetral u K :=
    zhang_bipyramid_subset_steinerSymmetral hK.isCompact hK.convex ha hb hab
  have hB_cpt : IsCompact (orthShadow u K) := isCompact_orthShadow u hK.isCompact
  have hB₀_cpt : IsCompact (PaperLib.Convex.hyperplaneProj u K) := by
    rw [← image_coe_orthShadow u K]; exact hB_cpt.image continuous_subtype_val
  have hC_cl : IsClosed C :=
    (((isCompact_singleton.insert _).union hB₀_cpt).convexHull).isClosed
  have hS_conv : Convex ℝ (Set.steinerSymmetral u K) :=
    Set.convex_steinerSymmetral u hK.isCompact hK.convex
  let K_body : ConvexBody E := ⟨K, hK.convex, hK.isCompact, hK.nonempty⟩
  have hS_cpt : IsCompact (Set.steinerSymmetral u K) := (K_body.steinerSymmetral u).isCompact
  have hS_vol : volume.real (Set.steinerSymmetral u K) = volume.real K :=
    K_body.volume_steinerSymmetral u
  have hspan : (ℝ ∙ u) = (ℝ ∙ e) :=
    (Submodule.span_singleton_smul_eq
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hab))) u).symm
  have horth : (ℝ ∙ u)ᗮ = (ℝ ∙ e)ᗮ := congrArg (fun M : Submodule ℝ E ↦ Mᗮ) hspan
  let iso : (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ e)ᗮ := LinearIsometryEquiv.ofEq _ _ horth
  let B : Set (ℝ ∙ e)ᗮ := iso '' orthShadow u K
  have himgB : Subtype.val '' B = PaperLib.Convex.hyperplaneProj u K := by
    rw [← image_coe_orthShadow u K]; ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by simp [iso]⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨iso y, ⟨y, hy, rfl⟩, by simp [iso]⟩
  have hvolB : volume.real B = volume.real (orthShadow u K) := by
    rw [measureReal_def, measureReal_def, show B = iso '' orthShadow u K from rfl,
      volume_image_linearIsometryEquiv]
  let y₀' : (ℝ ∙ e)ᗮ := ⟨y₀, horth ▸ EuclideanGeometry.orthComplProj_mem_orthogonal u a⟩
  have hy₀' : y₀' ∈ B := by
    refine ⟨⟨y₀, EuclideanGeometry.orthComplProj_mem_orthogonal u a⟩, ?_, Subtype.ext rfl⟩
    rw [mem_orthShadow_iff, ← EuclideanGeometry.orthComplProj_def]; exact ⟨a, ha, rfl⟩
  have hC_vol : volume.real C = volume.real K := by
    rw [hvol, ← hvolB, show C = convexHull ℝ
      ({(y₀' : E) + (‖u‖ / 2) • e, (y₀' : E) - (‖u‖ / 2) • e} ∪ Subtype.val '' B) by
        dsimp [C]; rw [himgB]]
    exact volumeReal_symmBipyramid_orthogonal he ((orthShadow_nonempty u ⟨a, ha⟩).image iso)
      ((convex_orthShadow u hK.convex).linear_image iso.toLinearEquiv.toLinearMap)
      (hB_cpt.image iso.continuous) hy₀' (norm_nonneg u)
  obtain ⟨w₀, hw₀⟩ := nonempty_interior_orthShadow u hK.nonempty_interior
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw₀)
  let p₁ : E := y₀ + (‖u‖ / 2) • e
  let p₂ : E := y₀ - (‖u‖ / 2) • e
  let m : E := (1 / 2 : ℝ) • (w₀ : E) + (1 / 2 : ℝ) • y₀
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hab
  let δ : ℝ := min (r / 4) (‖u‖ / 8)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hC_int : (interior C).Nonempty := by
    refine ⟨m, mem_interior.mpr ⟨Metric.ball m δ, fun x hx ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hδ⟩⟩
    have hx_norm : ‖x - m‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    let d := x - m
    let z₀ : E := EuclideanGeometry.orthComplProj e d
    let t : ℝ := ⟪e, d⟫_ℝ
    have hd_eq : d = z₀ + t • e := by
      have h1 := EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one he d
      simpa [z₀, t, add_comm] using h1.symm
    have hz₀_orth : z₀ ∈ (ℝ ∙ u)ᗮ := by
      rw [horth]
      dsimp only [z₀]
      rw [EuclideanGeometry.orthComplProj_def]
      exact Submodule.starProjection_apply_mem _ d
    have hz₀_norm : ‖z₀‖ < r / 4 := by
      have hle : ‖z₀‖ ≤ ‖d‖ := by
        dsimp only [z₀]
        rw [EuclideanGeometry.orthComplProj_def]
        exact Submodule.norm_starProjection_apply_le _ d
      exact hle.trans_lt (hx_norm.trans_le (min_le_left _ _))
    have ht_abs : |t| < ‖u‖ / 8 := by
      have hle : |t| ≤ ‖d‖ := by
        simpa [t, he, one_mul] using abs_real_inner_le_norm e d
      exact hle.trans_lt (hx_norm.trans_le (min_le_right _ _))
    let w : (ℝ ∙ u)ᗮ := w₀ + (2 : ℝ) • ⟨z₀, hz₀_orth⟩
    have hw_mem : w ∈ orthShadow u K := hball <| by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : w - w₀ = (2 : ℝ) • ⟨z₀, hz₀_orth⟩ := by simp [w]
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      change 2 * ‖z₀‖ < r
      linarith
    have hw_coe : (w : E) ∈ C := subset_convexHull ℝ _ (Or.inr ((image_coe_orthShadow u K) ▸
      ⟨w, hw_mem, rfl⟩))
    have hp₁_mem : p₁ ∈ C := subset_convexHull ℝ _ (Or.inl (Or.inl rfl))
    have hp₂_mem : p₂ ∈ C := subset_convexHull ℝ _ (Or.inl (Or.inr rfl))
    let c₁ : ℝ := 1 / 2 + 2 * t / ‖u‖
    let c₂ : ℝ := 1 / 2 - 2 * t / ‖u‖
    have hdiv : |2 * t / ‖u‖| < 1 / 4 := by
      rw [abs_div, abs_of_pos hu_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        div_lt_iff₀ hu_pos]
      linarith
    have hc₁ : 0 ≤ c₁ := by have := (abs_lt.mp hdiv).1; dsimp [c₁]; linarith
    have hc₂ : 0 ≤ c₂ := by have := (abs_lt.mp hdiv).2; dsimp [c₂]; linarith
    have hmid_p : c₁ • p₁ + c₂ • p₂ ∈ C :=
      convex_convexHull ℝ _ hp₁_mem hp₂_mem hc₁ hc₂ (by dsimp [c₁, c₂]; ring)
    have hcomb : (1 / 2 : ℝ) • (w : E) + (1 / 2 : ℝ) • (c₁ • p₁ + c₂ • p₂) = x := by
      have hw_coe' : (w : E) = (w₀ : E) + (2 : ℝ) • z₀ := rfl
      have hcp : c₁ • p₁ + c₂ • p₂ = y₀ + (2 * t) • e := by
        have h1 : c₁ * (‖u‖ / 2) - c₂ * (‖u‖ / 2) = 2 * t := by
          dsimp [c₁, c₂]; field_simp [hu_pos.ne']; ring
        have h2 : c₁ + c₂ = 1 := by dsimp [c₁, c₂]; ring
        calc c₁ • (y₀ + (‖u‖ / 2) • e) + c₂ • (y₀ - (‖u‖ / 2) • e)
            = (c₁ + c₂) • y₀ + (c₁ * (‖u‖ / 2) - c₂ * (‖u‖ / 2)) • e := by module
          _ = y₀ + (2 * t) • e := by rw [h2, one_smul, h1]
      rw [hw_coe', hcp]
      calc (1 / 2 : ℝ) • ((w₀ : E) + (2 : ℝ) • z₀) + (1 / 2 : ℝ) • (y₀ + (2 * t) • e)
          = m + (z₀ + t • e) := by dsimp [m]; module
        _ = m + d := by rw [← hd_eq]
        _ = x := by dsimp [d]; abel
    rw [← hcomb]
    exact convex_convexHull ℝ _ hw_coe hmid_p (by positivity) (by positivity) (by norm_num)
  exact (eq_of_subset_of_volume_real_le hC_cl hS_conv hC_int hC_sub hS_cpt.isBounded
    (by rw [hS_vol, hC_vol])).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Extreme-point fiber uniqueness under Steiner-bipyramid equality**: if
`Set.steinerSymmetral (a - b) K` equals the symmetric bipyramid over
`PaperLib.Convex.hyperplaneProj (a - b) K`, then every extreme point
`z ∈ (PaperLib.Convex.hyperplaneProj (a - b) K).extremePoints ℝ` distinct from
`orthComplProj (a - b) a` has a unique preimage in `K` under `orthComplProj (a - b)`. -/
theorem subsingleton_fiber_of_steinerSymmetral_eq_bipyramid {K : Set E}
    (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K) {a b : E} (ha : a ∈ K)
    (hab : a - b ≠ 0)
    (hS_eq : Set.steinerSymmetral (a - b) K =
      convexHull ℝ ({EuclideanGeometry.orthComplProj (a - b) a +
          (‖a - b‖ / 2) • (‖a - b‖⁻¹ • (a - b)),
        EuclideanGeometry.orthComplProj (a - b) a -
          (‖a - b‖ / 2) • (‖a - b‖⁻¹ • (a - b))} ∪ PaperLib.Convex.hyperplaneProj (a - b) K))
    {z : E} (hz : z ∈ (PaperLib.Convex.hyperplaneProj (a - b) K).extremePoints ℝ)
    (hzy₀ : z ≠ EuclideanGeometry.orthComplProj (a - b) a)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K)
    (hpx₁ : EuclideanGeometry.orthComplProj (a - b) x₁ = z)
    (hpx₂ : EuclideanGeometry.orthComplProj (a - b) x₂ = z) :
    x₁ = x₂ := by
  let u := a - b
  let e := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := norm_smul_inv_norm hab
  let y₀ := EuclideanGeometry.orthComplProj u a
  let B₀ := PaperLib.Convex.hyperplaneProj u K
  have hy₀_mem : y₀ ∈ B₀ := by
    rw [PaperLib.Convex.mem_hyperplaneProj_iff, ← EuclideanGeometry.orthComplProj_def]
    exact ⟨a, ha, rfl⟩
  have hB₀_conv : Convex ℝ B₀ := by
    rw [show B₀ = PaperLib.Convex.hyperplaneProj u K from rfl, PaperLib.Convex.hyperplaneProj_def]
    exact hK_conv.linear_image ((ℝ ∙ u)ᗮ.starProjection : E →ₗ[ℝ] E)
  have hproj_e : EuclideanGeometry.orthComplProj u = EuclideanGeometry.orthComplProj e :=
    (EuclideanGeometry.orthComplProj_smul_left (inv_ne_zero (norm_ne_zero_iff.mpr hab)) u).symm
  have hrefl_e : EuclideanGeometry.orthReflection u e = -e := by
    rw [show e = ‖u‖⁻¹ • u from rfl, map_smul, EuclideanGeometry.orthReflection_self, smul_neg]
  have hz_orth : ⟪e, z⟫_ℝ = 0 := by
    have h1 := PaperLib.Convex.hyperplaneProj_subset_orthogonal u K hz.1
    rw [← Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hspan : (ℝ ∙ u) = (ℝ ∙ e) :=
      (Submodule.span_singleton_smul_eq
        (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hab))) u).symm
    exact (congrArg (fun M : Submodule ℝ E ↦ Mᗮ) hspan ▸ h1)
  have hy₀_orth : ⟪e, y₀⟫_ℝ = 0 := by
    rw [show y₀ = EuclideanGeometry.orthComplProj u a from rfl, hproj_e]
    exact EuclideanGeometry.inner_orthComplProj_right e a
  have hdecomp (x : E) (hx : EuclideanGeometry.orthComplProj u x = z) :
      x = z + ⟪e, x⟫_ℝ • e := by
    have h1 := EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one he x
    rw [← hproj_e, hx] at h1; simpa [add_comm] using h1.symm
  by_contra hne
  have hdiff_ne : ⟪e, x₁⟫_ℝ ≠ ⟪e, x₂⟫_ℝ := fun heq ↦ hne (by
    rw [hdecomp x₁ hpx₁, hdecomp x₂ hpx₂, heq])
  have hmid_mem (p q : E) (hp : p ∈ K) (hq : q ∈ K)
      (hpz : EuclideanGeometry.orthComplProj u p = z)
      (hqz : EuclideanGeometry.orthComplProj u q = z) (hlt : ⟪e, q⟫_ℝ < ⟪e, p⟫_ℝ) : False := by
    let r : ℝ := (⟪e, p⟫_ℝ - ⟪e, q⟫_ℝ) / 2
    have hr : 0 < r := by dsimp [r]; linarith
    let m : E := (1 / 2 : ℝ) • (p + EuclideanGeometry.orthReflection u q)
    have hm_S : m ∈ Set.steinerSymmetral u K := by
      rw [Set.mem_steinerSymmetral_iff_midpoint hab hK_cpt hK_conv]
      exact ⟨p, hp, q, hq, hpz.trans hqz.symm, rfl⟩
    have hrefl_z : EuclideanGeometry.orthReflection u z = z := by
      have hz_u : ⟪u, z⟫_ℝ = 0 := by
        rw [← hpx₁, show a - b = u from rfl]
        exact EuclideanGeometry.inner_orthComplProj_right u x₁
      exact EuclideanGeometry.orthReflection_eq_self_of_inner_eq_zero hz_u
    have hm_eq : m = z + r • e := by
      have hq_refl : EuclideanGeometry.orthReflection u q = z - ⟪e, q⟫_ℝ • e := by
        conv_lhs => rw [hdecomp q hqz]
        rw [map_add, hrefl_z, map_smul, hrefl_e, smul_neg]; module
      calc m = (1 / 2 : ℝ) • ((z + ⟪e, p⟫_ℝ • e) + (z - ⟪e, q⟫_ℝ • e)) := by
            dsimp [m]; conv_lhs => rw [hdecomp p hpz, hq_refl]
        _ = z + r • e := by dsimp [r]; module
    have hm_C : m ∈ convexHull ℝ ({y₀ + (‖u‖ / 2) • e, y₀ - (‖u‖ / 2) • e} ∪ B₀) :=
      hS_eq ▸ hm_S
    have hmeet : (segment ℝ (y₀ + (‖u‖ / 2) • e) (y₀ - (‖u‖ / 2) • e) ∩ B₀).Nonempty :=
      ⟨y₀, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩, hy₀_mem⟩
    rw [convexHull_pair_union_eq_union_cones hB₀_conv hmeet] at hm_C
    rcases hm_C with hm_C1 | hm_C2
    · rw [convexHull_insert_eq_lineMap ⟨y₀, hy₀_mem⟩ hB₀_conv] at hm_C1
      obtain ⟨t, ht, w, hw, hm_comb⟩ := hm_C1
      have hw_orth : ⟪e, w⟫_ℝ = 0 := by
        have h1 := PaperLib.Convex.hyperplaneProj_subset_orthogonal u K hw
        rw [← Submodule.mem_orthogonal_singleton_iff_inner_right]
        have hspan : (ℝ ∙ u) = (ℝ ∙ e) :=
          (Submodule.span_singleton_smul_eq
            (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hab))) u).symm
        exact (congrArg (fun M : Submodule ℝ E ↦ Mᗮ) hspan ▸ h1)
      have hinner : r = t * (‖u‖ / 2) := by
        have h1 := congrArg (fun x : E ↦ ⟪e, x⟫_ℝ) hm_comb
        rw [hm_eq, inner_add_right, hz_orth, zero_add, real_inner_smul_right,
          real_inner_self_eq_norm_sq, he, one_pow, mul_one, inner_add_right,
          real_inner_smul_right, real_inner_smul_right, hw_orth, mul_zero, zero_add,
          inner_add_right, hy₀_orth, zero_add, real_inner_smul_right,
          real_inner_self_eq_norm_sq, he, one_pow, mul_one] at h1
        exact h1
      have ht_pos : 0 < t := by
        by_contra hnot
        have ht0 : t = 0 := le_antisymm (not_lt.mp hnot) ht.1
        rw [ht0, zero_mul] at hinner; linarith
      have hproj_eq : z = (1 - t) • w + t • y₀ := by
        have h1 := congrArg (EuclideanGeometry.orthComplProj u) hm_comb
        have hpw : EuclideanGeometry.orthComplProj u w = w := by
          rw [EuclideanGeometry.orthComplProj_def]
          exact Submodule.starProjection_eq_self_iff.mpr
            (PaperLib.Convex.hyperplaneProj_subset_orthogonal u K hw)
        have hpy₀ : EuclideanGeometry.orthComplProj u y₀ = y₀ := by
          rw [EuclideanGeometry.orthComplProj_def]
          exact Submodule.starProjection_eq_self_iff.mpr
            (EuclideanGeometry.orthComplProj_mem_orthogonal u a)
        have hpz' : EuclideanGeometry.orthComplProj u z = z := by
          rw [← hpx₁, EuclideanGeometry.orthComplProj_def]
          exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
        have hpe : EuclideanGeometry.orthComplProj u e = 0 := by
          rw [show e = ‖u‖⁻¹ • u from rfl, map_smul, EuclideanGeometry.orthComplProj_self,
            smul_zero]
        rw [hm_eq, map_add, map_smul, hpz', hpe, smul_zero, add_zero, map_add, map_smul, map_smul,
          hpw, map_add, map_smul, hpy₀, hpe, smul_zero, add_zero] at h1
        exact h1
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [sub_self, zero_smul, zero_add, one_smul] at hproj_eq; exact hzy₀ hproj_eq
      · have heq := (mem_extremePoints.mp hz).2 w hw y₀ hy₀_mem
          ⟨1 - t, t, sub_pos.mpr ht1, ht_pos, by ring, hproj_eq.symm⟩
        exact hzy₀ heq.2.symm
    · have hC₂_sub : convexHull ℝ (insert (y₀ - (‖u‖ / 2) • e) B₀) ⊆ {x : E | ⟪e, x⟫_ℝ ≤ 0} :=
        convexHull_min (fun x hx ↦ by
          dsimp only [mem_ofPred_eq]
          rcases hx with rfl | hxB
          · rw [inner_sub_right, hy₀_orth, zero_sub, real_inner_smul_right,
              real_inner_self_eq_norm_sq, he, one_pow, mul_one]
            linarith [norm_nonneg u]
          · have h1 := PaperLib.Convex.hyperplaneProj_subset_orthogonal u K hxB
            have hspan : (ℝ ∙ u) = (ℝ ∙ e) :=
              (Submodule.span_singleton_smul_eq
                (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hab))) u).symm
            rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp
              (congrArg (fun M : Submodule ℝ E ↦ Mᗮ) hspan ▸ h1)])
          ((convex_Iic 0).linear_preimage (innerₛₗ ℝ e))
      have hle0 : ⟪e, m⟫_ℝ ≤ 0 := hC₂_sub hm_C2
      have hpos : 0 < ⟪e, m⟫_ℝ := by
        rw [hm_eq, inner_add_right, hz_orth, zero_add, real_inner_smul_right,
          real_inner_self_eq_norm_sq, he, one_pow, mul_one]; exact hr
      linarith
  rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt
  · exact hmid_mem x₂ x₁ hx₂ hx₁ hpx₂ hpx₁ hlt
  · exact hmid_mem x₁ x₂ hx₁ hx₂ hpx₁ hpx₂ hgt

/-- **Polytope vertex-count bound for Zhang equality**: if a full-dimensional convex body `K ⊆ E`
attains equality in `Convex.zhang_inequality_sub` along a nonzero chord `u = a - b` whose
orthogonal shadow `orthShadow (a - b) K` is a polytope with `m` extreme points, then `K` is a
polytope with at most `m + 2` extreme points. -/
theorem isPolytope_and_ncard_extremePoints_le_add_two_of_zhang_eq [Nontrivial E] {K : Set E}
    (hK : IsConvexBody K) {a b : E} (ha : a ∈ K) (hb : b ∈ K) (hab : a - b ≠ 0)
    (hvol : volume.real K =
      (Module.finrank ℝ E : ℝ)⁻¹ * ‖a - b‖ * volume.real (orthShadow (a - b) K))
    (hpoly : IsPolytope (orthShadow (a - b) K)) :
    IsPolytope K ∧
      (K.extremePoints ℝ).ncard ≤ ((orthShadow (a - b) K).extremePoints ℝ).ncard + 2 := by
  classical
  let u := a - b
  let e := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := norm_smul_inv_norm hab
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hab
  let y₀ := EuclideanGeometry.orthComplProj u a
  let B₀ := PaperLib.Convex.hyperplaneProj u K
  have hB₀_poly : IsPolytope B₀ := (isPolytope_orthShadow_iff_hyperplaneProj u K).mp hpoly
  have hB₀_cpt : IsCompact B₀ := hB₀_poly.isCompact
  have hB₀_conv : Convex ℝ B₀ := hB₀_poly.convex
  have hS_eq := steinerSymmetral_eq_bipyramid_of_zhang_eq hK ha hb hab hvol
  let V_B : Set E := B₀.extremePoints ℝ
  have hV_fin : V_B.Finite := hB₀_poly.extremePoints_finite
  have hV_hull : convexHull ℝ V_B = B₀ := hB₀_poly.convexHull_extremePoints.symm
  have hy₀_mem : y₀ ∈ B₀ := by
    rw [show B₀ = PaperLib.Convex.hyperplaneProj u K from rfl,
      PaperLib.Convex.mem_hyperplaneProj_iff, ← EuclideanGeometry.orthComplProj_def]
    exact ⟨a, ha, rfl⟩
  have hq_exists : ∀ v ∈ V_B, ∃ x ∈ K, EuclideanGeometry.orthComplProj u x = v := fun v hv ↦ by
    have hv' := extremePoints_subset hv
    rwa [show B₀ = PaperLib.Convex.hyperplaneProj u K from rfl,
      PaperLib.Convex.mem_hyperplaneProj_iff, ← EuclideanGeometry.orthComplProj_def] at hv'
  let q : E → E := fun v ↦ if hv : v ∈ V_B then (hq_exists v hv).choose else a
  have hq_mem {v : E} (hv : v ∈ V_B) : q v ∈ K := by
    simp only [q]; split_ifs; exact (hq_exists v hv).choose_spec.1
  have hq_proj {v : E} (hv : v ∈ V_B) : EuclideanGeometry.orthComplProj u (q v) = v := by
    simp only [q]; split_ifs; exact (hq_exists v hv).choose_spec.2
  let V_diff : Finset E := hV_fin.toFinset.erase y₀
  let V₀ : Finset E := insert a (insert b (V_diff.image q))
  have hV₀_sub : (V₀ : Set E) ⊆ K := by
    intro x hx
    simp only [V₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, V_diff,
      Finset.mem_erase, Set.Finite.mem_toFinset] at hx
    rcases hx with rfl | rfl | ⟨v, ⟨_, hv⟩, rfl⟩
    · exact ha
    · exact hb
    · exact hq_mem hv
  have ha_V₀ : a ∈ (V₀ : Set E) := Finset.mem_coe.mpr (Finset.mem_insert_self a _)
  have hb_V₀ : b ∈ (V₀ : Set E) :=
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
  have hspan : (ℝ ∙ u) = (ℝ ∙ e) :=
    (Submodule.span_singleton_smul_eq
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hab))) u).symm
  have horth : (ℝ ∙ u)ᗮ = (ℝ ∙ e)ᗮ := congrArg (fun M : Submodule ℝ E ↦ Mᗮ) hspan
  have hproj_e : EuclideanGeometry.orthComplProj u = EuclideanGeometry.orthComplProj e :=
    (EuclideanGeometry.orthComplProj_smul_left (inv_ne_zero (norm_ne_zero_iff.mpr hab)) u).symm
  have inner_B₀ {w : E} (hw : w ∈ B₀) : ⟪e, w⟫_ℝ = 0 := by
    have h1 := PaperLib.Convex.hyperplaneProj_subset_orthogonal u K hw
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (horth ▸ h1)
  have hy₀_orth : ⟪e, y₀⟫_ℝ = 0 := inner_B₀ hy₀_mem
  have hab_inner : ⟪e, a⟫_ℝ - ⟪e, b⟫_ℝ = ‖u‖ := by
    rw [← inner_sub_right, show a - b = u from rfl, show e = ‖u‖⁻¹ • u from rfl,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hu_pos.ne']
  have hmeet : (segment ℝ (y₀ + (‖u‖ / 2) • e) (y₀ - (‖u‖ / 2) • e) ∩ B₀).Nonempty :=
    ⟨y₀, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩, hy₀_mem⟩
  have hC_bound : ∀ m ∈ Set.steinerSymmetral u K, |⟪e, m⟫_ℝ| ≤ ‖u‖ / 2 := fun m hm ↦ by
    rw [hS_eq] at hm
    have hconv_Icc : Convex ℝ {x : E | |⟪e, x⟫_ℝ| ≤ ‖u‖ / 2} := by
      convert (convex_Icc (-(‖u‖ / 2)) (‖u‖ / 2)).linear_preimage (innerₛₗ ℝ e) using 1
      ext x; simp [abs_le]
    have hsub : convexHull ℝ ({y₀ + (‖u‖ / 2) • e, y₀ - (‖u‖ / 2) • e} ∪ B₀) ⊆
        {x : E | |⟪e, x⟫_ℝ| ≤ ‖u‖ / 2} :=
      convexHull_min (fun x hx ↦ by
        dsimp only [mem_ofPred_eq]
        rcases hx with (rfl | rfl) | hxB
        · rw [inner_add_right, hy₀_orth, zero_add, real_inner_smul_right,
            real_inner_self_eq_norm_sq, he, one_pow, mul_one, abs_of_nonneg (by positivity)]
        · rw [inner_sub_right, hy₀_orth, zero_sub, real_inner_smul_right,
            real_inner_self_eq_norm_sq, he, one_pow, mul_one, abs_neg,
            abs_of_nonneg (by positivity)]
        · rw [inner_B₀ hxB, abs_zero]; positivity)
        hconv_Icc
    exact hsub hm
  have hrefl_e : EuclideanGeometry.orthReflection u e = -e := by
    rw [show e = ‖u‖⁻¹ • u from rfl, map_smul, EuclideanGeometry.orthReflection_self, smul_neg]
  have hK_eq : K = convexHull ℝ (V₀ : Set E) := by
    refine Subset.antisymm (fun x hx ↦ ?_) (convexHull_min hV₀_sub hK.convex)
    let z : E := EuclideanGeometry.orthComplProj u x
    have hz_mem : z ∈ B₀ := by
      rw [show B₀ = PaperLib.Convex.hyperplaneProj u K from rfl,
        PaperLib.Convex.mem_hyperplaneProj_iff, ← EuclideanGeometry.orthComplProj_def]
      exact ⟨x, hx, rfl⟩
    let S_z : Set (ℝ × E) := {p ∈ Icc (0 : ℝ) 1 ×ˢ B₀ | z = p.1 • y₀ + (1 - p.1) • p.2}
    have hS_z_ne : S_z.Nonempty := ⟨(0, z), ⟨⟨le_rfl, zero_le_one⟩, hz_mem⟩, by simp⟩
    have hS_z_cpt : IsCompact S_z := by
      refine (isCompact_Icc.prod hB₀_cpt).of_isClosed_subset ?_ (fun _ h ↦ h.1)
      refine (isClosed_Icc.prod hB₀_cpt.isClosed).inter (isClosed_eq continuous_const
        ((continuous_fst.smul continuous_const).add
          ((continuous_const.sub continuous_fst).smul continuous_snd)))
    obtain ⟨⟨θ, w⟩, hθw_mem, hθ_max⟩ := hS_z_cpt.exists_isMaxOn hS_z_ne continuous_fst.continuousOn
    have hw_B₀ : w ∈ B₀ := hθw_mem.1.2
    have hθ0 : 0 ≤ θ := hθw_mem.1.1.1
    have hθ1 : θ ≤ 1 := hθw_mem.1.1.2
    have hz_eq : z = θ • y₀ + (1 - θ) • w := hθw_mem.2
    have hseg_eq : ∀ x' : E, EuclideanGeometry.orthComplProj u x' = z →
        ∀ x₁ x₂ : E, x₁ ∈ K → x₂ ∈ K →
        EuclideanGeometry.orthComplProj u x₁ = z → EuclideanGeometry.orthComplProj u x₂ = z →
        ⟪e, x₁⟫_ℝ - ⟪e, x₂⟫_ℝ = θ * ‖u‖ →
        ⟪e, x₂⟫_ℝ ≤ ⟪e, x'⟫_ℝ ∧ ⟪e, x'⟫_ℝ ≤ ⟪e, x₁⟫_ℝ →
        x' ∈ convexHull ℝ ({x₁, x₂} : Set E) := by
      intro x' hx' x₁ x₂ hx₁ hx₂ hpx₁ hpx₂ hdiff ⟨hlo, hhi⟩
      have hdecomp (y : E) (hy : EuclideanGeometry.orthComplProj u y = z) :
          y = z + ⟪e, y⟫_ℝ • e := by
        have h1 := EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one he y
        rw [← hproj_e, hy] at h1; simpa [add_comm] using h1.symm
      rcases eq_or_lt_of_le (show 0 ≤ θ * ‖u‖ from mul_nonneg hθ0 hu_pos.le) with h0 | hpos_diff
      · have heqx : x' = x₁ := by
          rw [hdecomp x' hx', hdecomp x₁ hpx₁, show ⟪e, x'⟫_ℝ = ⟪e, x₁⟫_ℝ by linarith]
        rw [heqx]; exact subset_convexHull ℝ _ (Or.inl rfl)
      · have hpos_num : 0 < ⟪e, x₁⟫_ℝ - ⟪e, x₂⟫_ℝ := hdiff.symm ▸ hpos_diff
        let t := (⟪e, x'⟫_ℝ - ⟪e, x₂⟫_ℝ) / (⟪e, x₁⟫_ℝ - ⟪e, x₂⟫_ℝ)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hpos_num.le
        have ht1 : t ≤ 1 := (div_le_one hpos_num).mpr (by linarith)
        have hx'_comb : (1 - t) • x₂ + t • x₁ = x' := by
          rw [hdecomp x₂ hpx₂, hdecomp x₁ hpx₁, hdecomp x' hx']
          have hcoef : (1 - t) * ⟪e, x₂⟫_ℝ + t * ⟪e, x₁⟫_ℝ = ⟪e, x'⟫_ℝ := by
            dsimp [t]; field_simp [hpos_num.ne']; ring
          calc (1 - t) • (z + ⟪e, x₂⟫_ℝ • e) + t • (z + ⟪e, x₁⟫_ℝ • e)
              = ((1 - t) + t) • z + ((1 - t) * ⟪e, x₂⟫_ℝ + t * ⟪e, x₁⟫_ℝ) • e := by module
            _ = z + ⟪e, x'⟫_ℝ • e := by rw [hcoef, show (1 - t) + t = 1 by ring, one_smul]
        rw [← hx'_comb]
        exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Or.inr rfl))
          (subset_convexHull ℝ _ (Or.inl rfl)) (sub_nonneg.mpr ht1) ht0 (by ring)
    have hno_exceed : ∀ p q : E, p ∈ K → q ∈ K →
        EuclideanGeometry.orthComplProj u p = z → EuclideanGeometry.orthComplProj u q = z →
        ⟪e, p⟫_ℝ - ⟪e, q⟫_ℝ ≤ θ * ‖u‖ := fun p q hp hq hpz hqz ↦ by
      by_contra hgt
      rw [not_le] at hgt
      have hdecomp (y : E) (hy : EuclideanGeometry.orthComplProj u y = z) :
          y = z + ⟪e, y⟫_ℝ • e := by
        have h1 := EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one he y
        rw [← hproj_e, hy] at h1; simpa [add_comm] using h1.symm
      let m : E := (1 / 2 : ℝ) • (p + EuclideanGeometry.orthReflection u q)
      have hm_S : m ∈ Set.steinerSymmetral u K := by
        rw [Set.mem_steinerSymmetral_iff_midpoint hab hK.isCompact hK.convex]
        exact ⟨p, hp, q, hq, hpz.trans hqz.symm, rfl⟩
      have hrefl_z : EuclideanGeometry.orthReflection u z = z := by
        rw [← hpz]
        exact EuclideanGeometry.orthReflection_eq_self_of_inner_eq_zero
          (EuclideanGeometry.inner_orthComplProj_right u p)
      have hm_eq : m = z + ((⟪e, p⟫_ℝ - ⟪e, q⟫_ℝ) / 2) • e := by
        have hq_refl : EuclideanGeometry.orthReflection u q = z - ⟪e, q⟫_ℝ • e := by
          conv_lhs => rw [hdecomp q hqz]
          rw [map_add, hrefl_z, map_smul, hrefl_e, smul_neg]; module
        calc m = (1 / 2 : ℝ) • ((z + ⟪e, p⟫_ℝ • e) + (z - ⟪e, q⟫_ℝ • e)) := by
              dsimp [m]; conv_lhs => rw [hdecomp p hpz, hq_refl]
          _ = z + ((⟪e, p⟫_ℝ - ⟪e, q⟫_ℝ) / 2) • e := by module
      have hm_C : m ∈ convexHull ℝ ({y₀ + (‖u‖ / 2) • e, y₀ - (‖u‖ / 2) • e} ∪ B₀) :=
        hS_eq ▸ hm_S
      rw [convexHull_pair_union_eq_union_cones hB₀_conv hmeet] at hm_C
      have hz_orth : ⟪e, z⟫_ℝ = 0 := inner_B₀ hz_mem
      have hm_pos : 0 < ⟪e, m⟫_ℝ := by
        rw [hm_eq, inner_add_right, hz_orth, zero_add, real_inner_smul_right,
          real_inner_self_eq_norm_sq, he, one_pow, mul_one]
        nlinarith [mul_nonneg hθ0 hu_pos.le]
      rcases hm_C with hm_C1 | hm_C2
      · rw [convexHull_insert_eq_lineMap ⟨y₀, hy₀_mem⟩ hB₀_conv] at hm_C1
        obtain ⟨t, ht, w₁, hw₁, hm_comb⟩ := hm_C1
        have hinner : (⟪e, p⟫_ℝ - ⟪e, q⟫_ℝ) / 2 = t * (‖u‖ / 2) := by
          have h1 := congrArg (fun y : E ↦ ⟪e, y⟫_ℝ) hm_comb
          rw [hm_eq, inner_add_right, hz_orth, zero_add, real_inner_smul_right,
            real_inner_self_eq_norm_sq, he, one_pow, mul_one, inner_add_right,
            real_inner_smul_right, real_inner_smul_right, inner_B₀ hw₁, mul_zero, zero_add,
            inner_add_right, hy₀_orth, zero_add, real_inner_smul_right,
            real_inner_self_eq_norm_sq, he, one_pow, mul_one] at h1
          exact h1
        have hproj : z = t • y₀ + (1 - t) • w₁ := by
          have h1 := congrArg (EuclideanGeometry.orthComplProj u) hm_comb
          have hpw : EuclideanGeometry.orthComplProj u w₁ = w₁ := by
            rw [EuclideanGeometry.orthComplProj_def]
            exact Submodule.starProjection_eq_self_iff.mpr
              (PaperLib.Convex.hyperplaneProj_subset_orthogonal u K hw₁)
          have hpy₀ : EuclideanGeometry.orthComplProj u y₀ = y₀ := by
            rw [EuclideanGeometry.orthComplProj_def]
            exact Submodule.starProjection_eq_self_iff.mpr
              (EuclideanGeometry.orthComplProj_mem_orthogonal u a)
          have hpz' : EuclideanGeometry.orthComplProj u z = z := by
            rw [← hpz, EuclideanGeometry.orthComplProj_def]
            exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
          have hpe : EuclideanGeometry.orthComplProj u e = 0 := by
            rw [show e = ‖u‖⁻¹ • u from rfl, map_smul, EuclideanGeometry.orthComplProj_self,
              smul_zero]
          rw [hm_eq, map_add, map_smul, hpz', hpe, smul_zero, add_zero, map_add, map_smul,
            map_smul, hpw, map_add, map_smul, hpy₀, hpe, smul_zero, add_zero] at h1
          rw [h1]; abel
        have ht_gt : θ < t := by nlinarith
        have hmem_Sz : (t, w₁) ∈ S_z := ⟨⟨ht, hw₁⟩, hproj⟩
        exact lt_irrefl θ (lt_of_lt_of_le ht_gt (hθ_max hmem_Sz))
      · have hC₂_sub : convexHull ℝ (insert (y₀ - (‖u‖ / 2) • e) B₀) ⊆ {x : E | ⟪e, x⟫_ℝ ≤ 0} :=
          convexHull_min (fun x hx ↦ by
            dsimp only [mem_ofPred_eq]
            rcases hx with rfl | hxB
            · rw [inner_sub_right, hy₀_orth, zero_sub, real_inner_smul_right,
                real_inner_self_eq_norm_sq, he, one_pow, mul_one]
              linarith [norm_nonneg u]
            · rw [inner_B₀ hxB])
            ((convex_Iic 0).linear_preimage (innerₛₗ ℝ e))
        have hle0 : ⟪e, m⟫_ℝ ≤ 0 := hC₂_sub hm_C2
        linarith
    rcases eq_or_lt_of_le hθ1 with hθ_eq | hθ_lt
    · rw [hθ_eq] at hz_eq hseg_eq hno_exceed
      have hz_y₀ : z = y₀ := by simpa using hz_eq
      have hpa : EuclideanGeometry.orthComplProj u a = z := hz_y₀.symm
      have hpb : EuclideanGeometry.orthComplProj u b = z := by
        rw [← hz_y₀.symm]; dsimp [y₀]
        rw [← sub_eq_zero, ← map_sub, show b - a = -u from by simp [u], map_neg,
          EuclideanGeometry.orthComplProj_self, neg_zero]
      have hax := hno_exceed x b hx hb (rfl : EuclideanGeometry.orthComplProj u x = z) hpb
      have hxb := hno_exceed a x ha hx hpa (rfl : EuclideanGeometry.orthComplProj u x = z)
      have hx_ab : x ∈ convexHull ℝ ({a, b} : Set E) :=
        hseg_eq x rfl a b ha hb hpa hpb (by simpa using hab_inner) ⟨by linarith, by linarith⟩
      exact convexHull_mono (fun y hy ↦ by
        rcases hy with rfl | rfl
        · exact ha_V₀
        · exact hb_V₀) hx_ab
    · have hw_hull : w ∈ convexHull ℝ (V_B \ {y₀}) := by
        have hw_V : w ∈ convexHull ℝ (hV_fin.toFinset : Set E) := by
          rwa [hV_fin.coe_toFinset, hV_hull]
        rw [Finset.mem_convexHull'] at hw_V
        obtain ⟨c, hc0, hc1, hcw⟩ := hw_V
        by_cases hy₀_V : y₀ ∈ hV_fin.toFinset
        · have hc0_zero : c y₀ = 0 := by
            by_contra hc0_ne
            have hc0_pos : 0 < c y₀ := lt_of_le_of_ne (hc0 y₀ hy₀_V) (Ne.symm hc0_ne)
            rcases eq_or_lt_of_le (show c y₀ ≤ 1 from
              hc1 ▸ Finset.single_le_sum (fun v hv ↦ hc0 v hv) hy₀_V) with hcy1 | hcy_lt
            · have hc_zero : ∀ v ∈ hV_fin.toFinset, v ≠ y₀ → c v = 0 := fun v hv hvy ↦ by
                have hle : c y₀ + c v ≤ 1 := by
                  rw [← hc1, ← Finset.sum_erase_add _ _ hy₀_V]
                  linarith [Finset.single_le_sum (fun x hx ↦ hc0 x (Finset.mem_of_mem_erase hx))
                    (Finset.mem_erase.mpr ⟨hvy, hv⟩)]
                linarith [hc0 v hv]
              have hw_y₀ : w = y₀ := by
                rw [← hcw, ← Finset.add_sum_erase _ _ hy₀_V, hcy1, one_smul,
                  Finset.sum_eq_zero fun v hv ↦ by
                    rw [hc_zero v (Finset.mem_of_mem_erase hv) (Finset.mem_erase.mp hv).1,
                      zero_smul], add_zero]
              have hmem1 : (1, y₀) ∈ S_z := ⟨⟨⟨zero_le_one, le_rfl⟩, hy₀_mem⟩, by
                rw [hz_eq, hw_y₀]; module⟩
              exact lt_irrefl θ (lt_of_lt_of_le hθ_lt (hθ_max hmem1))
            · let denom := 1 - c y₀
              have hdenom : 0 < denom := sub_pos.mpr hcy_lt
              let w' : E := denom⁻¹ • ∑ v ∈ hV_fin.toFinset.erase y₀, c v • v
              have hw'_mem : w' ∈ B₀ := by
                rw [← hV_hull, ← hV_fin.coe_toFinset, Finset.mem_convexHull']
                refine ⟨fun v ↦ if v = y₀ then 0 else denom⁻¹ * c v, fun v hv ↦ ?_, ?_, ?_⟩
                · by_cases hvy : v = y₀
                  · simp [hvy]
                  · simp [hvy, mul_nonneg (inv_nonneg.mpr hdenom.le) (hc0 v hv)]
                · rw [← Finset.add_sum_erase _ _ hy₀_V,
                    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add]
                  have hsum : ∑ v ∈ hV_fin.toFinset.erase y₀, c v = denom := by
                    have := hc1; rw [← Finset.add_sum_erase _ _ hy₀_V] at this
                    dsimp [denom]; linarith
                  rw [Finset.sum_congr rfl fun v hv ↦
                      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hv).1,
                    ← Finset.mul_sum, hsum, inv_mul_cancel₀ hdenom.ne']
                · rw [← Finset.add_sum_erase _ (fun v ↦ (if v = y₀ then 0 else denom⁻¹ * c v) • v)
                      hy₀_V,
                    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_smul, zero_add,
                    Finset.sum_congr rfl fun v hv ↦ by
                      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hv).1,
                        mul_smul],
                    ← Finset.smul_sum]
              let θ' := θ + (1 - θ) * c y₀
              have hθ'_gt : θ < θ' := by nlinarith
              have hθ'_le : θ' ≤ 1 := by
                have := hc1; rw [← Finset.add_sum_erase _ _ hy₀_V] at this
                have hcy_le : c y₀ ≤ 1 := by
                  linarith [Finset.sum_nonneg (s := hV_fin.toFinset.erase y₀)
                    fun v hv ↦ hc0 v (Finset.mem_of_mem_erase hv)]
                nlinarith
              have hcomb' : θ' • y₀ + (1 - θ') • w' = z := by
                have h1t : 1 - θ' = (1 - θ) * denom := by dsimp [θ', denom]; ring
                rw [h1t]
                have hdw : ((1 - θ) * denom) • w' =
                    (1 - θ) • ∑ v ∈ hV_fin.toFinset.erase y₀, c v • v := by
                  dsimp [w']
                  rw [smul_smul, mul_assoc, mul_inv_cancel₀ hdenom.ne', mul_one]
                rw [hdw]
                have hw_split : w = c y₀ • y₀ + ∑ v ∈ hV_fin.toFinset.erase y₀, c v • v := by
                  rw [← hcw, ← Finset.add_sum_erase _ (fun v ↦ c v • v) hy₀_V]
                rw [hz_eq, hw_split, smul_add, smul_smul]; dsimp [θ']; module
              have hmem_Sz' : (θ', w') ∈ S_z := ⟨⟨⟨by nlinarith, hθ'_le⟩, hw'_mem⟩, hcomb'.symm⟩
              exact lt_irrefl θ (lt_of_lt_of_le hθ'_gt (hθ_max hmem_Sz'))
          have hsub_V : ((hV_fin.toFinset.erase y₀ : Finset E) : Set E) ⊆ V_B \ {y₀} := by
            intro v hv
            rw [Finset.mem_coe, Finset.mem_erase, hV_fin.mem_toFinset] at hv
            exact ⟨hv.2, hv.1⟩
          refine convexHull_mono hsub_V (Finset.mem_convexHull'.mpr ?_)
          refine ⟨c, fun v hv ↦ hc0 v (Finset.mem_of_mem_erase hv), ?_, ?_⟩
          · rw [← hc1, ← Finset.add_sum_erase _ _ hy₀_V, hc0_zero, zero_add]
          · rw [← hcw, ← Finset.add_sum_erase _ (fun v ↦ c v • v) hy₀_V,
              hc0_zero, zero_smul, zero_add]
        · have hsub_V : (hV_fin.toFinset : Set E) ⊆ V_B \ {y₀} := by
            intro v hv; rw [Finset.mem_coe, hV_fin.mem_toFinset] at hv
            exact ⟨hv, fun h ↦ hy₀_V (h ▸ hV_fin.mem_toFinset.mpr hv)⟩
          exact convexHull_mono hsub_V (Finset.mem_convexHull'.mpr ⟨c, hc0, hc1, hcw⟩)
      have hw_img : w ∈ (EuclideanGeometry.orthComplProj u) ''
          convexHull ℝ (q '' (V_B \ {y₀})) := by
        change w ∈ (EuclideanGeometry.orthComplProj u).toLinearMap.toAffineMap ''
          convexHull ℝ (q '' (V_B \ {y₀}))
        rw [AffineMap.image_convexHull]
        have himg_V : (EuclideanGeometry.orthComplProj u).toLinearMap.toAffineMap ''
            (q '' (V_B \ {y₀})) = V_B \ {y₀} := by
          ext v; simp only [mem_image, mem_sdiff, mem_singleton_iff,
            LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe]
          refine ⟨fun ⟨_, ⟨t, ⟨ht, hty⟩, rfl⟩, h⟩ ↦ ?_,
            fun ⟨hv, hvy⟩ ↦ ⟨q v, ⟨v, ⟨hv, hvy⟩, rfl⟩, hq_proj hv⟩⟩
          rw [← h, hq_proj ht]; exact ⟨ht, hty⟩
        rwa [himg_V]
      obtain ⟨q_w, hqw_hull, hqw_proj⟩ := hw_img
      have hqw_K : q_w ∈ K := convexHull_min (fun _ hy ↦ by
        rcases hy with ⟨v, ⟨hv, _⟩, rfl⟩; exact hq_mem hv) hK.convex hqw_hull
      have hqw_V₀ : q_w ∈ convexHull ℝ (V₀ : Set E) := convexHull_mono (fun _ hy ↦ by
        rcases hy with ⟨v, ⟨hv, hvy⟩, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hvy, hV_fin.mem_toFinset.mpr hv⟩,
            rfl⟩)))) hqw_hull
      let x_pos := θ • a + (1 - θ) • q_w
      let x_neg := θ • b + (1 - θ) • q_w
      have hx_pos_K : x_pos ∈ K := hK.convex ha hqw_K hθ0 (sub_nonneg.mpr hθ1) (by ring)
      have hx_neg_K : x_neg ∈ K := hK.convex hb hqw_K hθ0 (sub_nonneg.mpr hθ1) (by ring)
      have hx_pos_proj : EuclideanGeometry.orthComplProj u x_pos = z := by
        dsimp [x_pos]; rw [map_add, map_smul, map_smul, hqw_proj,
          show EuclideanGeometry.orthComplProj u a = y₀ from rfl, ← hz_eq]
      have hx_neg_proj : EuclideanGeometry.orthComplProj u x_neg = z := by
        have hy₀_b : EuclideanGeometry.orthComplProj u b = y₀ := by
          dsimp [y₀]; rw [← sub_eq_zero, ← map_sub, show b - a = -u from by simp [u],
            map_neg, EuclideanGeometry.orthComplProj_self, neg_zero]
        dsimp [x_neg]; rw [map_add, map_smul, map_smul, hqw_proj, hy₀_b, ← hz_eq]
      have hx_diff : ⟪e, x_pos⟫_ℝ - ⟪e, x_neg⟫_ℝ = θ * ‖u‖ := by
        dsimp [x_pos, x_neg]; rw [← inner_sub_right]
        have hsub : θ • a + (1 - θ) • q_w - (θ • b + (1 - θ) • q_w) = θ • (a - b) := by module
        rw [hsub, real_inner_smul_right, show a - b = u from rfl, ← hab_inner, inner_sub_right,
          mul_sub]
      have hx_upper := hno_exceed x x_neg hx hx_neg_K rfl hx_neg_proj
      have hx_lower := hno_exceed x_pos x hx_pos_K hx hx_pos_proj rfl
      have hx_seg := hseg_eq x rfl x_pos x_neg hx_pos_K hx_neg_K hx_pos_proj hx_neg_proj hx_diff
        ⟨by linarith, by linarith⟩
      have hx_pos_V₀ : x_pos ∈ convexHull ℝ (V₀ : Set E) := convex_convexHull ℝ _
        (subset_convexHull ℝ _ ha_V₀) hqw_V₀ hθ0 (sub_nonneg.mpr hθ1) (by ring)
      have hx_neg_V₀ : x_neg ∈ convexHull ℝ (V₀ : Set E) := convex_convexHull ℝ _
        (subset_convexHull ℝ _ hb_V₀) hqw_V₀ hθ0 (sub_nonneg.mpr hθ1) (by ring)
      exact convexHull_min (fun y hy ↦ by rcases hy with rfl | rfl <;> assumption)
        (convex_convexHull ℝ _) hx_seg
  refine ⟨⟨V₀, hK_eq.symm⟩, ?_⟩
  have hext_sub : K.extremePoints ℝ ⊆ (V₀ : Set E) := hK_eq ▸ extremePoints_convexHull_subset
  have hncard_le : (K.extremePoints ℝ).ncard ≤ V₀.card :=
    (Set.ncard_le_ncard hext_sub V₀.finite_toSet).trans_eq (Set.ncard_coe_finset V₀)
  have hV₀_card : V₀.card ≤ ((orthShadow (a - b) K).extremePoints ℝ).ncard + 2 := by
    rw [ncard_extremePoints_orthShadow]; change V₀.card ≤ V_B.ncard + 2
    rw [Set.ncard_eq_toFinset_card _ hV_fin]
    have h1 : V₀.card ≤ (insert b (V_diff.image q)).card + 1 := Finset.card_insert_le _ _
    have h2 : (insert b (V_diff.image q)).card ≤ (V_diff.image q).card + 1 :=
      Finset.card_insert_le _ _
    have h3 : (V_diff.image q).card ≤ V_diff.card := Finset.card_image_le
    have h4 : V_diff.card ≤ hV_fin.toFinset.card := Finset.card_erase_le
    omega
  exact hncard_le.trans hV₀_card

/-- **3D Zhang equality over a triangular shadow (`≤ 5` vertices)**: if `Module.finrank ℝ E = 3`
and a full-dimensional convex body `K ⊆ E` attains Zhang equality along a nonzero chord `a - b`
whose orthogonal shadow `orthShadow (a - b) K` is a simplex (triangle), then `K` is a polytope
with at most `5` extreme points. -/
theorem isPolytope_and_ncard_extremePoints_le_five_of_zhang_eq_triangle
    [Fact (Module.finrank ℝ E = 3)] {K : Set E} (hK : IsConvexBody K) {a b : E}
    (ha : a ∈ K) (hb : b ∈ K) (hab : a - b ≠ 0)
    (hvol : volume.real K =
      (Module.finrank ℝ E : ℝ)⁻¹ * ‖a - b‖ * volume.real (orthShadow (a - b) K))
    (hsimp : IsSimplex (orthShadow (a - b) K)) :
    IsPolytope K ∧ (K.extremePoints ℝ).ncard ≤ 5 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 3)
  have hpoly := IsSimplex.isPolytope hsimp
  have hres := isPolytope_and_ncard_extremePoints_le_add_two_of_zhang_eq hK ha hb hab hvol hpoly
  have hdim_orth : Module.finrank ℝ (ℝ ∙ (a - b))ᗮ = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (a - b))
    rw [finrank_span_singleton hab, (Fact.out : Module.finrank ℝ E = 3)] at h1; omega
  have hcard : ((orthShadow (a - b) K).extremePoints ℝ).ncard = 3 := by
    have hint := hsimp.nonempty_interior
    have hiff := (isSimplex_iff_ncard_extremePoints hpoly hint).mp hsimp
    have hdir : Module.finrank ℝ (vectorSpan ℝ (orthShadow (a - b) K)) = 2 := by
      rw [← direction_affineSpan, eq_top_iff.mpr ((isOpen_interior.affineSpan_eq_top
        hint).symm.le.trans (affineSpan_mono ℝ interior_subset)),
        AffineSubspace.direction_top, finrank_top, hdim_orth]
    omega
  exact ⟨hres.1, by omega⟩

/-- **3D Zhang equality over a shadow with at most `4` extreme points (`≤ 6` vertices)**: if a
full-dimensional convex body `K` attains Zhang equality along `a - b ≠ 0` whose shadow is a
polytope with at most `4` extreme points, then `K` is a polytope with at most `6` extreme
points. -/
theorem isPolytope_and_ncard_extremePoints_le_six_of_zhang_eq_quad [Nontrivial E] {K : Set E}
    (hK : IsConvexBody K) {a b : E} (ha : a ∈ K) (hb : b ∈ K) (hab : a - b ≠ 0)
    (hvol : volume.real K =
      (Module.finrank ℝ E : ℝ)⁻¹ * ‖a - b‖ * volume.real (orthShadow (a - b) K))
    (hpoly : IsPolytope (orthShadow (a - b) K))
    (hcard : ((orthShadow (a - b) K).extremePoints ℝ).ncard ≤ 4) :
    IsPolytope K ∧ (K.extremePoints ℝ).ncard ≤ 6 :=
  ⟨(isPolytope_and_ncard_extremePoints_le_add_two_of_zhang_eq hK ha hb hab hvol hpoly).1,
    by have := (isPolytope_and_ncard_extremePoints_le_add_two_of_zhang_eq
      hK ha hb hab hvol hpoly).2; omega⟩

end GeneralDimensionEquality

/-! ### 3. Concrete benchmarks and sharpness witnesses -/

section BenchmarksAndSharpness

/-- **Planar simplex equality benchmark**: `TauCeti.fullSimplex 2` attains equality in
`Convex.two_inv_mul_abs_areaForm_le_volumeReal` on `!₂[0, 0]`, `!₂[1, 0]`, `!₂[0, 1]`. -/
theorem two_inv_mul_abs_areaForm_eq_volumeReal_fullSimplex_two :
    2⁻¹ * |EuclideanGeometry.stdPlaneOrientation.areaForm
        (!₂[(1 : ℝ), 0] - !₂[(0 : ℝ), 0]) (!₂[(0 : ℝ), 1] - !₂[(0 : ℝ), 0])| =
      volume.real (TauCeti.fullSimplex 2) := by
  rw [volumeReal_fullSimplex, EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  norm_num [Nat.factorial]

/-- **Planar square equality benchmark**: `Convex.symmUnitCube 2 = [-1, 1]^2` attains equality
in `Convex.two_inv_mul_abs_areaForm_le_volumeReal` on its four vertices. -/
theorem two_inv_mul_abs_areaForm_eq_volumeReal_symmUnitCube_two :
    2⁻¹ * |EuclideanGeometry.stdPlaneOrientation.areaForm
        (!₂[(1 : ℝ), 1] - !₂[(-1 : ℝ), -1]) (!₂[(1 : ℝ), -1] - !₂[(-1 : ℝ), 1])| =
      volume.real (symmUnitCube 2) := by
  rw [volumeReal_symmUnitCube, EuclideanGeometry.stdPlaneOrientation_areaForm_apply]; norm_num

/-- **3D simplex Zhang equality benchmark**: `TauCeti.fullSimplex 3` attains equality in
`Convex.zhang_inequality_sub` along the axis chord `!₂[1, 0, 0] - 0` (both equal `6⁻¹`). -/
theorem zhang_inequality_sub_eq_fullSimplex_three :
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)⁻¹ * ‖!₂[(1 : ℝ), 0, 0] - 0‖ *
        volume.real (orthShadow (!₂[(1 : ℝ), 0, 0] - 0) (TauCeti.fullSimplex 3)) =
      volume.real (TauCeti.fullSimplex 3) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := !₂[(1 : ℝ), 0, 0]
  have he₀ : e₀ - 0 = e₀ := sub_zero e₀
  have hnorm : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]; simp [e₀]
  let ψ : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] (ℝ ∙ e₀)ᗮ :=
    { toFun := fun y ↦ ⟨!₂[(0 : ℝ), y 0, y 1], by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [e₀]⟩
      map_add' := fun x y ↦ Subtype.ext (by ext i; fin_cases i <;> simp)
      map_smul' := fun c x ↦ Subtype.ext (by ext i; fin_cases i <;> simp)
      norm_map' := fun y ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        change ‖!₂[(0 : ℝ), y 0, y 1]‖ ^ 2 = ‖y‖ ^ 2
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
          Fin.sum_univ_two]; simp }
  have hψ_surj : Function.Surjective ψ := fun z ↦ by
    refine ⟨!₂[z.1 1, z.1 2], Subtype.ext ?_⟩
    have hz0 : z.1 0 = 0 := by
      have h1 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.2
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h1
      simpa [e₀] using h1
    ext i; fin_cases i <;> simp [ψ, hz0]
  let φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] (ℝ ∙ e₀)ᗮ := LinearIsometryEquiv.ofSurjective ψ hψ_surj
  have himg : φ '' TauCeti.fullSimplex 2 = orthShadow e₀ (TauCeti.fullSimplex 3) := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩
      rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two] at hy; rw [mem_orthShadow_iff]
      refine ⟨(φ y : EuclideanSpace ℝ (Fin 3)), TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ by
          change (ψ y : EuclideanSpace ℝ (Fin 3)) i ≥ 0
          fin_cases i <;> [simp [ψ]; exact hy.1 0; exact hy.1 1], by
        rw [Fin.sum_univ_three]; change (ψ y : EuclideanSpace ℝ (Fin 3)) 0 +
          (ψ y : EuclideanSpace ℝ (Fin 3)) 1 + (ψ y : EuclideanSpace ℝ (Fin 3)) 2 ≤ 1
        simp [ψ]; linarith [hy.2]⟩, Submodule.starProjection_eq_self_iff.mpr (φ y).2⟩
    · intro hz; rw [mem_orthShadow_iff] at hz; obtain ⟨x, hx, hxz⟩ := hz
      rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_three] at hx
      refine ⟨!₂[x 1, x 2], TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ by
          fin_cases i <;> [exact hx.1 1; exact hx.1 2], by
        rw [Fin.sum_univ_two]; change x 1 + x 2 ≤ 1; linarith [hx.1 0, hx.2]⟩, Subtype.ext ?_⟩
      have hstar : (ℝ ∙ e₀)ᗮ.starProjection x = x - ⟪e₀, x⟫_ℝ • e₀ := by
        have hdec := EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one hnorm x
        rw [EuclideanGeometry.orthComplProj_def] at hdec
        exact eq_sub_of_add_eq' hdec
      rw [← hxz, hstar]
      ext i; fin_cases i
      · change (ψ !₂[x 1, x 2] : EuclideanSpace ℝ (Fin 3)) 0 = x 0 - ⟪e₀, x⟫_ℝ * e₀ 0
        have : ⟪e₀, x⟫_ℝ = x 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [e₀]
        simp [ψ, e₀, this]
      · simp [φ, ψ, e₀]
      · simp [φ, ψ, e₀]
  have hvol_shadow : volume.real (orthShadow e₀ (TauCeti.fullSimplex 3)) = 2⁻¹ := by
    rw [← himg, measureReal_def, volume_image_linearIsometryEquiv φ, ← measureReal_def,
      volumeReal_fullSimplex]; norm_num [Nat.factorial]
  rw [he₀, hnorm, hvol_shadow, finrank_euclideanSpace_fin, volumeReal_fullSimplex]
  norm_num [Nat.factorial]

private lemma volumeReal_orthShadow_eq_two_of_coord1 {K : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2)} (hu0 : u 0 ≠ 0) (hu1 : u 1 = 0)
    (hsub : ∀ x ∈ K, |x 1| ≤ 1)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, !₂[(0 : ℝ), (1 - t) * (-1) + t * 1] ∈ K) :
    volume.real (orthShadow u K) = 2 := by
  have hu_ne : u ≠ 0 := fun h ↦ hu0 (by simp [h])
  have hdim_orth : Module.finrank ℝ (ℝ ∙ u)ᗮ = 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at h1; omega
  have horth_pt : ∀ s : ℝ, !₂[(0 : ℝ), s] ∈ (ℝ ∙ u)ᗮ := fun s ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [hu1]
  have hshadow : orthShadow u K = segment ℝ ⟨!₂[0, -1], horth_pt (-1)⟩ ⟨!₂[0, 1], horth_pt 1⟩ := by
    ext y; rw [mem_orthShadow_iff, segment_eq_image]
    simp only [mem_image]; constructor
    · rintro ⟨x, hx, hxy⟩
      have hy0 : (y : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by
        have h1 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h1
        exact (mul_eq_zero.mp (by simpa [hu1] using h1 :
          (y : EuclideanSpace ℝ (Fin 2)) 0 * u 0 = 0)).resolve_right hu0
      have hstar1 : ((ℝ ∙ u)ᗮ.starProjection x) 1 = x 1 := by
        have hdiff : x - (ℝ ∙ u)ᗮ.starProjection x ∈ ℝ ∙ u := by
          have := (ℝ ∙ u).starProjection_add_starProjection_orthogonal x
          rw [← eq_sub_of_add_eq this]; exact Submodule.starProjection_apply_mem _ x
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdiff
        have hc1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hc
        change c * u 1 = x 1 - ((ℝ ∙ u)ᗮ.starProjection x) 1 at hc1
        rw [hu1, mul_zero] at hc1; linarith
      have hy1 : (y : EuclideanSpace ℝ (Fin 2)) 1 = x 1 := by rw [← hxy, hstar1]
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hsub x hx)
      refine ⟨((y : EuclideanSpace ℝ (Fin 2)) 1 + 1) / 2,
        ⟨by linarith, by linarith⟩, Subtype.ext ?_⟩
      ext i; fin_cases i <;> [simp [hy0]; (simp; ring)]
    · rintro ⟨t, ht, hty⟩
      refine ⟨(y : EuclideanSpace ℝ (Fin 2)), ?_,
        Submodule.starProjection_eq_self_iff.mpr y.2⟩
      have hvec : (y : EuclideanSpace ℝ (Fin 2)) =
          !₂[(0 : ℝ), (1 - t) * (-1) + t * 1] := by
        have h := congrArg Subtype.val hty.symm
        ext i; fin_cases i
        · simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
        · simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
      rw [hvec]; exact hmem t ht
  rw [hshadow, volumeReal_segment_oneDim hdim_orth]
  change ‖!₂[(0 : ℝ), -1] - !₂[(0 : ℝ), 1]‖ = 2
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]; simp; norm_num

/-- **Strict inequality witness**: the closed unit disk `Metric.closedBall 0 1` in `ℝ²`
satisfies strict inequality in Zhang's inequality along `!₂[2, 0] ∈ K - K` (`2 < π`). -/
theorem zhang_inequality_strict_closedBall_two :
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)⁻¹ * ‖!₂[(2 : ℝ), 0]‖ *
        volume.real (orthShadow !₂[(2 : ℝ), 0]
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) <
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let u : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  have hu_norm : ‖u‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp [u]
  have hseg_len : volume.real (orthShadow u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      2 := by
    refine volumeReal_orthShadow_eq_two_of_coord1 (by simp [u]) (by simp [u])
      (fun x hx ↦ ?_) (fun t ht ↦ ?_)
    · exact (PiLp.norm_apply_le x 1).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    · rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add]
      nlinarith [ht.1, ht.2]
  have hvol_ball : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    rw [measureReal_def, InnerProductSpace.volume_closedBall, finrank_euclideanSpace_fin]
    have hpi : (√Real.pi ^ 2 / Real.Gamma ((2 : ℝ) / 2 + 1)) = Real.pi := by
      norm_num [Real.Gamma_add_one, Real.sq_sqrt Real.pi_pos.le]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat, hpi,
      ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [finrank_euclideanSpace_fin, hu_norm, hseg_len, hvol_ball]
  linarith [Real.pi_gt_three]

/-- **Chord-membership sharpness witness**: the hypothesis `u ∈ K - K` in `Convex.zhang_inequality`
cannot be dropped: for `K = symmUnitCube 2` (`[-1, 1]^2`) and `u = !₂[5, 0] ∉ K - K`,
`2⁻¹ * ‖u‖ * volume.real (orthShadow u K) = 5 > 4 = volume.real K`. -/
theorem exists_not_mem_sub_violating_zhang_inequality :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2)),
      IsConvexBody K ∧ u ∉ K - K ∧
        volume.real K < (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)⁻¹ * ‖u‖ *
          volume.real (orthShadow u K) := by
  let K := symmUnitCube 2
  let u : EuclideanSpace ℝ (Fin 2) := !₂[5, 0]
  have hu_not : u ∉ K - K := by
    rintro ⟨a, ha, b, hb, hab⟩
    have ha0 := abs_le.mp ((mem_symmUnitCube_iff.mp ha) 0)
    have hb0 := abs_le.mp ((mem_symmUnitCube_iff.mp hb) 0)
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hab
    simp [u] at h0; linarith
  have hu_norm : ‖u‖ = 5 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 5), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp [u]
  have hseg_len : volume.real (orthShadow u K) = 2 := by
    refine volumeReal_orthShadow_eq_two_of_coord1 (by simp [u]) (by simp [u])
      (fun x hx ↦ mem_symmUnitCube_iff.mp hx 1) (fun t ht ↦ mem_symmUnitCube_iff.mpr fun i ↦ ?_)
    fin_cases i <;>
      [simp; (simp only [Fin.mk_one, Fin.isValue, mul_neg, mul_one, neg_sub,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; rw [abs_le]; constructor <;>
          nlinarith [ht.1, ht.2])]
  refine ⟨K, u, isConvexBody_symmUnitCube 2, hu_not, ?_⟩
  rw [finrank_euclideanSpace_fin, hu_norm, hseg_len, volumeReal_symmUnitCube]
  norm_num

/-- **Nonempty-interior sharpness witness**: the nonempty-interior assumption in
`Convex.eq_convexHull_and_triangle_or_quad_of_volumeReal_eq_half_areaForm` cannot be dropped:
the degenerate segment `K = segment ℝ !₂[0, 0] !₂[1, 0]` is compact and convex and satisfies
`volume.real K = 2⁻¹ * |stdPlaneOrientation.areaForm ...|`, yet is neither a `2`-simplex nor a
nondegenerate quadrilateral. -/
theorem exists_empty_interior_eq_not_isSimplex_not_diag :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2))) (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)),
      Convex ℝ K ∧ IsCompact K ∧ K.Nonempty ∧
      p₁ ∈ K ∧ p₂ ∈ K ∧ p₃ ∈ K ∧ p₄ ∈ K ∧
      volume.real K = 2⁻¹ * |EuclideanGeometry.stdPlaneOrientation.areaForm (p₃ - p₁) (p₄ - p₂)| ∧
      ¬ IsSimplex K ∧
      ¬ (openSegment ℝ p₁ p₃ ∩ openSegment ℝ p₂ p₄).Nonempty := by
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]; let p₂ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let K : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ p₁ p₂
  have hK_conv : Convex ℝ K := convex_segment p₁ p₂
  have hK_cpt : IsCompact K := by
    rw [show K = segment ℝ p₁ p₂ from rfl, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {!₂[(1 : ℝ), 0]}
  have hp₁_L : p₁ ∈ L := (show p₁ = 0 by ext i; fin_cases i <;> rfl) ▸ L.zero_mem
  have hp₂_L : p₂ ∈ L := Submodule.subset_span (mem_singleton _)
  have hK_sub : K ⊆ (L : Set (EuclideanSpace ℝ (Fin 2))) := fun _ ⟨a, b, _, _, _, hx⟩ ↦
    hx ▸ L.add_mem (L.smul_mem a hp₁_L) (L.smul_mem b hp₂_L)
  have hL_ne : L ≠ ⊤ := fun h ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h ▸ trivial : !₂[(0 : ℝ), 1] ∈ (L : Set _))
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hc; simp at h2
  have hvol0 : volume.real K = 0 := by
    rw [measureReal_def, measure_mono_null hK_sub (Measure.addHaar_submodule volume _ hL_ne),
      ENNReal.toReal_zero]
  refine ⟨K, p₁, p₂, p₁, p₂, hK_conv, hK_cpt, ⟨p₁, left_mem_segment ℝ p₁ p₂⟩,
    left_mem_segment ℝ p₁ p₂, right_mem_segment ℝ p₁ p₂, left_mem_segment ℝ p₁ p₂,
    right_mem_segment ℝ p₁ p₂, ?_, fun hsimp ↦ ?_, fun ⟨m, hm1, hm2⟩ ↦ ?_⟩
  · rw [hvol0, sub_self, map_zero, LinearMap.zero_apply, abs_zero, mul_zero]
  · obtain ⟨y, hy⟩ := hsimp.nonempty_interior
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hK_sub (interior_subset hy))
    have hy1 : y 1 = 0 := by
      simpa using (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hc).symm
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    let y' : EuclideanSpace ℝ (Fin 2) := y + !₂[0, δ / 2]
    have hy'_ball : y' ∈ Metric.ball y δ := by
      rw [Metric.mem_ball, dist_eq_norm,
        show y' - y = !₂[0, δ / 2] by ext i; fin_cases i <;> simp [y'],
        ← sq_lt_sq₀ (norm_nonneg _) hδ.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp; nlinarith [sq_abs δ]
    obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.mp (hK_sub (hball hy'_ball))
    have hy'1 : y' 1 = 0 := by
      simpa using (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hc').symm
    simp [y', hy1] at hy'1; linarith
  · rw [openSegment_same] at hm1 hm2
    have h01 : p₁ = p₂ := (mem_singleton_iff.mp hm1).symm.trans (mem_singleton_iff.mp hm2)
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h01; simp [p₁, p₂] at h0

end BenchmarksAndSharpness
end Convex
