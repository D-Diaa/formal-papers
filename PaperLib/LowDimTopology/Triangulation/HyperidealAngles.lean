module

public import PaperLib.LowDimTopology.Triangulation.HyperidealTetrahedron
public import PaperLib.Geometry.Hyperbolic.Trigonometry.SecondLaw

/-!
# Dihedral Angles, Polar Truncation Triangles, and Regular Hyperideal Tetrahedra

This module develops the dihedral-angle geometry of three-dimensional Beltrami–Klein hyperideal
tetrahedra (`PaperLib.IdealTriangulation.HyperidealTetrahedron`) over `EuclideanSpace ℝ (Fin 3)`:
interior face and edge dihedral angles, hyperboloid lifts of Kojima polar truncation points, the
identification of each edge dihedral angle with the intrinsic hyperbolic vertex angle of the polar
truncation triangle, strict vertex angle-sum and negative combinatorial-area inequalities
(`∑ θᵢⱼ < π` and `∑ θᵢⱼ - π < 0`), and the explicit one-parameter regular hyperideal tetrahedron
family including the `π / 4` witness.

## Main definitions

* `PaperLib.IdealTriangulation.HyperidealTetrahedron.faceDihedralAngle`,
  `PaperLib.IdealTriangulation.HyperidealTetrahedron.edgeDihedralAngle`: interior face and edge
  dihedral angles of a Beltrami–Klein hyperideal tetrahedron.
* `PaperLib.IdealTriangulation.HyperidealTetrahedron.truncationHyperboloidVertex`: hyperboloid lift
  of the Kojima polar truncation point along an edge.
* `PaperLib.IdealTriangulation.HyperidealTetrahedron.vertexAngleSum`,
  `PaperLib.IdealTriangulation.HyperidealTetrahedron.vertexCombArea`: vertex dihedral angle sum and
  combinatorial normal-triangle area.
* `PaperLib.IdealTriangulation.regularHyperidealTetrahedron`,
  `PaperLib.IdealTriangulation.piDivFourHyperidealTetrahedron`: explicit regular one-parameter
  hyperideal tetrahedron family and the concrete `π / 4` witness.

## Main results

* `PaperLib.IdealTriangulation.HyperidealTetrahedron.areIntersectingPolar_faceNormal`,
  `PaperLib.IdealTriangulation.HyperidealTetrahedron.faceDihedralAngle_mem_Ioo`,
  `PaperLib.IdealTriangulation.HyperidealTetrahedron.cos_faceDihedralAngle`,
  `PaperLib.IdealTriangulation.HyperidealTetrahedron.edgeDihedralAngle_mem_Ioo`: intersecting face
  hyperplanes and strict `(0, π)` dihedral-angle bounds.
* `PaperLib.IdealTriangulation.HyperidealTetrahedron.edgeDihedralAngle_eq_hyperboloidAngle`
  (with noncollinearity of the polar truncation triangle): identification of edge dihedral angles
  with intrinsic hyperbolic vertex angles.
* `PaperLib.IdealTriangulation.HyperidealTetrahedron.vertexAngleSum_lt_pi`,
  `PaperLib.IdealTriangulation.HyperidealTetrahedron.vertexCombArea_neg`: strict vertex angle-sum
  inequality and negative combinatorial area.
* `PaperLib.IdealTriangulation.cos_faceDihedralAngle_regularHyperidealTetrahedron`,
  `PaperLib.IdealTriangulation.faceDihedralAngle_piDivFourHyperidealTetrahedron`,
  `PaperLib.IdealTriangulation.vertexAngleSum_piDivFourHyperidealTetrahedron`,
  `PaperLib.IdealTriangulation.vertexCombArea_piDivFourHyperidealTetrahedron`: explicit dihedral
  angle evaluations on the regular family and the `π / 4` witness.

## References

* S. Kojima, *Polyhedral decomposition of hyperbolic 3-manifolds with totally geodesic boundary*,
  Adv. Stud. Pure Math. 20 (1992), 93–112, DOI: 10.2969/aspm/02010093.
* M. Lackenby, *Word hyperbolic Dehn surgery*, Invent. Math. 140 (2000), 243–282,
  DOI: 10.1007/s002220000047.
* F. Luo and S. Tillmann, *Angle structures and normal surfaces*, Trans. Amer. Math. Soc. 360
  (2008), 2849–2866, DOI: 10.1090/s0002-9947-08-04301-8.
-/

public section

namespace PaperLib.IdealTriangulation

open Set Matrix TauCeti TauCeti.Hyperboloid
open PaperLib.Geometry.Hyperbolic PaperLib.Geometry.Hyperbolic.Hyperboloid
open scoped InnerProductSpace

section PrivateHelpers

private lemma lf_smul_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℝ) (x y : ℝ × E) :
    lorentzForm (a • x) y = a * lorentzForm x y := by
  simp [map_smul]

private lemma lf_add_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₁ x₂ y : ℝ × E) :
    lorentzForm (x₁ + x₂) y = lorentzForm x₁ y + lorentzForm x₂ y := by
  simp [map_add]

private lemma lf_sub_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₁ x₂ y : ℝ × E) :
    lorentzForm (x₁ - x₂) y = lorentzForm x₁ y - lorentzForm x₂ y := by
  simp [map_sub]

private lemma norm_affine_comb_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v w : E} {a b : ℝ} :
    ‖a • v + b • w‖ ^ 2 = a ^ 2 * ‖v‖ ^ 2 + 2 * a * b * ⟪v, w⟫_ℝ + b ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  ring

private lemma eq_zero_of_lorentzForm_eq_zero_four {m : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hm : LinearIndependent ℝ m) {z : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hz : ∀ j : Fin 4, lorentzForm z (m j) = 0) : z = 0 := by
  have heq : z + dualFaceVec m 0 = dualFaceVec m 0 :=
    dualFaceVec_eq_of_lorentzForm hm fun j ↦ by
      rw [lf_add_left, hz j, zero_add, lorentzForm_dualFaceVec_normal hm 0 j]
  simpa using heq

end PrivateHelpers

/-! ### 1. Interior face and edge dihedral angles -/

namespace HyperidealTetrahedron

/-- The interior **dihedral angle** `arccos (-lorentzForm (T.faceNormal f₁) (T.faceNormal f₂))`
between faces `f₁` and `f₂` of `T`. -/
noncomputable def faceDihedralAngle (T : HyperidealTetrahedron) (f₁ f₂ : Fin 4) : ℝ :=
  Real.arccos (-lorentzForm (T.faceNormal f₁) (T.faceNormal f₂))

lemma faceDihedralAngle_def (T : HyperidealTetrahedron) (f₁ f₂ : Fin 4) :
    T.faceDihedralAngle f₁ f₂ = Real.arccos (-lorentzForm (T.faceNormal f₁) (T.faceNormal f₂)) := by
  rfl

/-- Symmetry of `T.faceDihedralAngle`. -/
theorem faceDihedralAngle_comm (T : HyperidealTetrahedron) (f₁ f₂ : Fin 4) :
    T.faceDihedralAngle f₁ f₂ = T.faceDihedralAngle f₂ f₁ := by
  rw [faceDihedralAngle_def, faceDihedralAngle_def, lorentzForm_comm]

@[simp, grind =]
theorem faceDihedralAngle_reindex (T : HyperidealTetrahedron) (σ : Equiv.Perm (Fin 4))
    (f₁ f₂ : Fin 4) :
    (T.reindex σ).faceDihedralAngle f₁ f₂ = T.faceDihedralAngle (σ f₁) (σ f₂) := by
  simp only [faceDihedralAngle_def, faceNormal_reindex]

/-- Distinct face normals of `T` define intersecting hyperbolic hyperplanes. -/
theorem areIntersectingPolar_faceNormal (T : HyperidealTetrahedron) {f₁ f₂ : Fin 4}
    (hne : f₁ ≠ f₂) :
    AreIntersectingPolar (T.faceNormal f₁) (T.faceNormal f₂) := by
  have hu₁ := T.isSpacelikeUnit_faceNormal f₁
  have hu₂ := T.isSpacelikeUnit_faceNormal f₂
  have hne_vec : T.faceNormal f₁ ≠ T.faceNormal f₂ := fun h ↦ by
    have := T.vertex_interior_side f₁
    rw [h, mem_kleinHyperplane.mp (T.vertex_mem_faceHyperplane f₁ f₂ hne)] at this
    exact lt_irrefl _ this
  have hne_neg : T.faceNormal f₁ ≠ -T.faceNormal f₂ := fun h ↦ by
    have := T.vertex_interior_side f₁
    rw [h, map_neg, mem_kleinHyperplane.mp (T.vertex_mem_faceHyperplane f₁ f₂ hne),
      neg_zero] at this
    exact lt_irrefl _ this
  set i := (finFourCompl f₁ f₂).1
  set j := (finFourCompl f₁ f₂).2
  have hi_ne := finFourCompl_ne_left hne
  have hj_ne := finFourCompl_ne_right hne
  obtain ⟨_, ⟨a, b, _, _, hab, rfl⟩, hy_ball⟩ :=
    T.edge_meets_ball i j (finFourCompl_fst_ne_snd hne)
  have hy_comb : ((1 : ℝ), a • T.vertex i + b • T.vertex j) =
      a • ((1 : ℝ), T.vertex i) + b • ((1 : ℝ), T.vertex j) :=
    Prod.ext (by simp [hab]) rfl
  have hy_mem : ∀ f : Fin 4, i ≠ f → j ≠ f →
      a • T.vertex i + b • T.vertex j ∈ kleinHyperplane (T.faceNormal f) := fun f hif hjf ↦ by
    rw [mem_kleinHyperplane, hy_comb, lf_add_left, lf_smul_left, lf_smul_left,
      mem_kleinHyperplane.mp (T.vertex_mem_faceHyperplane i f hif),
      mem_kleinHyperplane.mp (T.vertex_mem_faceHyperplane j f hjf)]; ring
  exact ⟨hu₁, hu₂, (nonempty_inter_kleinHyperplane_ball_iff hu₁ hu₂ hne_vec hne_neg).mp
    ⟨a • T.vertex i + b • T.vertex j, ⟨hy_mem f₁ hi_ne.1 hj_ne.1, hy_mem f₂ hi_ne.2 hj_ne.2⟩,
      hy_ball⟩⟩

/-- For distinct faces `f₁ ≠ f₂`, `|lorentzForm (T.faceNormal f₁) (T.faceNormal f₂)| < 1`. -/
theorem abs_lorentzForm_faceNormal_lt_one (T : HyperidealTetrahedron) {f₁ f₂ : Fin 4}
    (hne : f₁ ≠ f₂) :
    |lorentzForm (T.faceNormal f₁) (T.faceNormal f₂)| < 1 :=
  (T.areIntersectingPolar_faceNormal hne).2.2

/-- Every dihedral angle between distinct faces of `T` lies strictly in `(0, π)`. -/
theorem faceDihedralAngle_mem_Ioo (T : HyperidealTetrahedron) {f₁ f₂ : Fin 4} (hne : f₁ ≠ f₂) :
    T.faceDihedralAngle f₁ f₂ ∈ Ioo 0 Real.pi :=
  (arccos_neg_lorentzForm_mem_Ioo_of_areIntersectingPolar
    (T.areIntersectingPolar_faceNormal hne)).1

/-- Cosine of `T.faceDihedralAngle f₁ f₂` for `f₁ ≠ f₂`. -/
@[simp, grind =]
theorem cos_faceDihedralAngle (T : HyperidealTetrahedron) {f₁ f₂ : Fin 4} (hne : f₁ ≠ f₂) :
    Real.cos (T.faceDihedralAngle f₁ f₂) = -lorentzForm (T.faceNormal f₁) (T.faceNormal f₂) :=
  (arccos_neg_lorentzForm_mem_Ioo_of_areIntersectingPolar
    (T.areIntersectingPolar_faceNormal hne)).2

/-- The interior **dihedral angle along edge `{i, j}`** of `T`, opposite `finFourCompl i j`. -/
noncomputable def edgeDihedralAngle (T : HyperidealTetrahedron) (i j : Fin 4) : ℝ :=
  T.faceDihedralAngle (finFourCompl i j).1 (finFourCompl i j).2

lemma edgeDihedralAngle_def (T : HyperidealTetrahedron) (i j : Fin 4) :
    T.edgeDihedralAngle i j = T.faceDihedralAngle (finFourCompl i j).1 (finFourCompl i j).2 := by
  rfl

/-- Symmetry of `T.edgeDihedralAngle`. -/
theorem edgeDihedralAngle_comm (T : HyperidealTetrahedron) (i j : Fin 4) :
    T.edgeDihedralAngle i j = T.edgeDihedralAngle j i := by
  rw [edgeDihedralAngle_def, edgeDihedralAngle_def, finFourCompl_comm]

/-- Reindexing `T` permutes `edgeDihedralAngle` on distinct vertices. -/
theorem edgeDihedralAngle_reindex (T : HyperidealTetrahedron) (σ : Equiv.Perm (Fin 4))
    {i j : Fin 4} (hij : i ≠ j) :
    (T.reindex σ).edgeDihedralAngle i j = T.edgeDihedralAngle (σ i) (σ j) := by
  rw [edgeDihedralAngle_def, edgeDihedralAngle_def, faceDihedralAngle_reindex]
  rcases finFourCompl_map_perm σ hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, faceDihedralAngle_comm]

/-- For `i ≠ j`, `T.edgeDihedralAngle i j ∈ (0, π)`. -/
theorem edgeDihedralAngle_mem_Ioo (T : HyperidealTetrahedron) {i j : Fin 4} (hij : i ≠ j) :
    T.edgeDihedralAngle i j ∈ Ioo 0 Real.pi :=
  T.faceDihedralAngle_mem_Ioo (finFourCompl_fst_ne_snd hij)

/-! ### 2. Polar truncation triangles and strict vertex angle-sum inequality -/

/-- Hyperboloid lift of the polar truncation point on edge `(i, j)` (`i ≠ j`). -/
noncomputable def truncationHyperboloidVertex (T : HyperidealTetrahedron) {i j : Fin 4}
    (hij : i ≠ j) : hyperboloid (EuclideanSpace ℝ (Fin 3)) :=
  (hyperboloidToKlein.symm
    (KleinBall.ofBall ⟨polarTruncationPoint (T.vertex i) (T.vertex j),
      polarTruncationPoint_mem_ball (T.vertex_mem_exterior i) (T.vertex_mem_exterior j)
        (T.edge_meets_ball i j hij)⟩)).toHyperboloid

theorem truncationHyperboloidVertex_def (T : HyperidealTetrahedron) {i j : Fin 4}
    (hij : i ≠ j) :
    T.truncationHyperboloidVertex hij =
      (hyperboloidToKlein.symm
        (KleinBall.ofBall ⟨polarTruncationPoint (T.vertex i) (T.vertex j),
          polarTruncationPoint_mem_ball (T.vertex_mem_exterior i) (T.vertex_mem_exterior j)
            (T.edge_meets_ball i j hij)⟩)).toHyperboloid := by rfl

private lemma lorentzForm_truncationHyperboloidVertex_polar (T : HyperidealTetrahedron)
    {i j : Fin 4} (hij : i ≠ j) :
    lorentzForm (T.truncationHyperboloidVertex hij : ℝ × EuclideanSpace ℝ (Fin 3))
      (polarUnitNormal (T.vertex i)) = 0 :=
  mem_hyperboloidGeodesic.mp ((mem_hyperboloidGeodesic_hyperboloidToKlein_symm_iff
    (KleinBall.ofBall ⟨polarTruncationPoint (T.vertex i) (T.vertex j),
      polarTruncationPoint_mem_ball (T.vertex_mem_exterior i) (T.vertex_mem_exterior j)
        (T.edge_meets_ball i j hij)⟩)
    (polarUnitNormal (T.vertex i))).mpr
      (polarTruncationPoint_mem_kleinHyperplane (T.vertex_mem_exterior i) (T.vertex_mem_exterior j)
        (T.edge_meets_ball i j hij)))

private lemma lorentzForm_truncationHyperboloidVertex_faceNormal_eq_zero (T : HyperidealTetrahedron)
    {i j f : Fin 4} (hij : i ≠ j) (hif : i ≠ f) (hjf : j ≠ f) :
    lorentzForm (T.truncationHyperboloidVertex hij : ℝ × EuclideanSpace ℝ (Fin 3))
      (T.faceNormal f) = 0 := by
  obtain ⟨a, b, _, _, hab, hq⟩ := polarTruncationPoint_mem_openSegment
    (T.vertex_mem_exterior i) (T.vertex_mem_exterior j) (T.edge_meets_ball i j hij)
  have hq_mem :
      polarTruncationPoint (T.vertex i) (T.vertex j) ∈ kleinHyperplane (T.faceNormal f) := by
    have hcomb : ((1 : ℝ), polarTruncationPoint (T.vertex i) (T.vertex j)) =
        a • ((1 : ℝ), T.vertex i) + b • ((1 : ℝ), T.vertex j) :=
      Prod.ext (by simp [hab]) hq.symm
    rw [mem_kleinHyperplane, hcomb, lf_add_left, lf_smul_left, lf_smul_left,
      mem_kleinHyperplane.mp (T.vertex_mem_faceHyperplane i f hif),
      mem_kleinHyperplane.mp (T.vertex_mem_faceHyperplane j f hjf)]; ring
  exact mem_hyperboloidGeodesic.mp ((mem_hyperboloidGeodesic_hyperboloidToKlein_symm_iff
    (KleinBall.ofBall ⟨polarTruncationPoint (T.vertex i) (T.vertex j),
      polarTruncationPoint_mem_ball (T.vertex_mem_exterior i) (T.vertex_mem_exterior j)
        (T.edge_meets_ball i j hij)⟩)
    (T.faceNormal f)).mpr hq_mem)

private lemma lorentzForm_truncationHyperboloidVertex_faceNormal_neg (T : HyperidealTetrahedron)
    {i j : Fin 4} (hij : i ≠ j) :
    lorentzForm (T.truncationHyperboloidVertex hij : ℝ × EuclideanSpace ℝ (Fin 3))
      (T.faceNormal j) < 0 := by
  set kb := KleinBall.ofBall ⟨polarTruncationPoint (T.vertex i) (T.vertex j),
    polarTruncationPoint_mem_ball (T.vertex_mem_exterior i) (T.vertex_mem_exterior j)
      (T.edge_meets_ball i j hij)⟩
  have hs_pos : 0 < Real.sqrt (1 - ‖kb.toBall.1‖ ^ 2) :=
    Real.sqrt_pos.mpr kb.one_sub_norm_sq_pos
  have hlift : (T.truncationHyperboloidVertex hij : ℝ × EuclideanSpace ℝ (Fin 3)) =
      (Real.sqrt (1 - ‖kb.toBall.1‖ ^ 2))⁻¹ • ((1 : ℝ), kb.toBall.1) := by
    change ((hyperboloidToKlein.symm kb).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 3)) = _
    rw [val_hyperboloidToKlein_symm]; exact Prod.ext (by simp) rfl
  obtain ⟨a, b, _, hb, hab, hq⟩ := polarTruncationPoint_mem_openSegment
    (T.vertex_mem_exterior i) (T.vertex_mem_exterior j) (T.edge_meets_ball i j hij)
  have hcomb : ((1 : ℝ), kb.toBall.1) =
      a • ((1 : ℝ), T.vertex i) + b • ((1 : ℝ), T.vertex j) :=
    Prod.ext (by simp [hab]) hq.symm
  rw [hlift, hcomb, lf_smul_left, lf_add_left, lf_smul_left, lf_smul_left,
    mem_kleinHyperplane.mp (T.vertex_mem_faceHyperplane i j hij), mul_zero, zero_add]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hs_pos)
    (mul_neg_of_pos_of_neg hb (T.vertex_interior_side j))

private lemma linearIndependent_truncationQuad (T : HyperidealTetrahedron)
    {i j₁ j₂ j₃ : Fin 4} (hij₁ : i ≠ j₁) (hij₂ : i ≠ j₂) (hij₃ : i ≠ j₃)
    (h12 : j₁ ≠ j₂) (h23 : j₂ ≠ j₃) (h31 : j₃ ≠ j₁) :
    LinearIndependent ℝ
      ![(T.truncationHyperboloidVertex hij₁ : ℝ × EuclideanSpace ℝ (Fin 3)),
        (T.truncationHyperboloidVertex hij₂ : ℝ × EuclideanSpace ℝ (Fin 3)),
        (T.truncationHyperboloidVertex hij₃ : ℝ × EuclideanSpace ℝ (Fin 3)),
        polarUnitNormal (T.vertex i)] := by
  set P₁ := (T.truncationHyperboloidVertex hij₁ : ℝ × EuclideanSpace ℝ (Fin 3))
  set P₂ := (T.truncationHyperboloidVertex hij₂ : ℝ × EuclideanSpace ℝ (Fin 3))
  set P₃ := (T.truncationHyperboloidVertex hij₃ : ℝ × EuclideanSpace ℝ (Fin 3))
  set u := polarUnitNormal (T.vertex i)
  have hu_unit := isSpacelikeUnit_polarUnitNormal (T.vertex_mem_exterior i)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • P₁ + c 1 • P₂ + c 2 • P₃ + c 3 • u = 0 := by
    rw [Fin.sum_univ_four] at hc; simpa [add_assoc] using hc
  have hu_eq : c 3 = 0 := by
    have hp : lorentzForm (c 0 • P₁ + c 1 • P₂ + c 2 • P₃ + c 3 • u) u = 0 := by simp [hsum]
    rw [lf_add_left, lf_add_left, lf_add_left, lf_smul_left, lf_smul_left, lf_smul_left,
      lf_smul_left, T.lorentzForm_truncationHyperboloidVertex_polar hij₁,
      T.lorentzForm_truncationHyperboloidVertex_polar hij₂,
      T.lorentzForm_truncationHyperboloidVertex_polar hij₃,
      isSpacelikeUnit_iff.mp hu_unit] at hp
    linarith
  have hsum3 : c 0 • P₁ + c 1 • P₂ + c 2 • P₃ = 0 := by
    rw [hu_eq, zero_smul, add_zero] at hsum; exact hsum
  intro k
  fin_cases k
  · have hp : lorentzForm (c 0 • P₁ + c 1 • P₂ + c 2 • P₃) (T.faceNormal j₁) = 0 := by
      simp [hsum3]
    rw [lf_add_left, lf_add_left, lf_smul_left, lf_smul_left, lf_smul_left,
      T.lorentzForm_truncationHyperboloidVertex_faceNormal_eq_zero hij₂ hij₁ h12.symm,
      T.lorentzForm_truncationHyperboloidVertex_faceNormal_eq_zero hij₃ hij₁ h31,
      mul_zero, mul_zero, add_zero, add_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_right
      (T.lorentzForm_truncationHyperboloidVertex_faceNormal_neg hij₁).ne
  · have hp : lorentzForm (c 0 • P₁ + c 1 • P₂ + c 2 • P₃) (T.faceNormal j₂) = 0 := by
      simp [hsum3]
    rw [lf_add_left, lf_add_left, lf_smul_left, lf_smul_left, lf_smul_left,
      T.lorentzForm_truncationHyperboloidVertex_faceNormal_eq_zero hij₁ hij₂ h12,
      T.lorentzForm_truncationHyperboloidVertex_faceNormal_eq_zero hij₃ hij₂ h23.symm,
      mul_zero, mul_zero, zero_add, add_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_right
      (T.lorentzForm_truncationHyperboloidVertex_faceNormal_neg hij₂).ne
  · have hp : lorentzForm (c 0 • P₁ + c 1 • P₂ + c 2 • P₃) (T.faceNormal j₃) = 0 := by
      simp [hsum3]
    rw [lf_add_left, lf_add_left, lf_smul_left, lf_smul_left, lf_smul_left,
      T.lorentzForm_truncationHyperboloidVertex_faceNormal_eq_zero hij₁ hij₃ h31.symm,
      T.lorentzForm_truncationHyperboloidVertex_faceNormal_eq_zero hij₂ hij₃ h23,
      mul_zero, mul_zero, add_zero, zero_add] at hp
    exact (mul_eq_zero.mp hp).resolve_right
      (T.lorentzForm_truncationHyperboloidVertex_faceNormal_neg hij₃).ne
  · exact hu_eq

private lemma isNoncollinearTriple_of_linearIndependent {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q r : hyperboloid E}
    (hli : LinearIndependent ℝ ![(p : ℝ × E), (q : ℝ × E), (r : ℝ × E)]) :
    IsNoncollinearTriple p q r := by
  have hqp : q ≠ p := fun h ↦ by
    have hinj := hli.injective (by simp [h] : ![(p : ℝ × E), (q : ℝ × E), (r : ℝ × E)] 1 =
      ![(p : ℝ × E), (q : ℝ × E), (r : ℝ × E)] 0)
    norm_num at hinj
  have hrp : r ≠ p := fun h ↦ by
    have hinj := hli.injective (by simp [h] : ![(p : ℝ × E), (q : ℝ × E), (r : ℝ × E)] 2 =
      ![(p : ℝ × E), (q : ℝ × E), (r : ℝ × E)] 0)
    norm_num at hinj
  have hsq_lt : hyperboloidCosAngle p q r ^ 2 < 1 := by
    refine lt_of_le_of_ne (hyperboloidCosAngle_sq_le_one p q r) fun heq ↦ ?_
    set c : ℝ := hyperboloidCosAngle p q r
    set sq_d : ℝ := Real.sinh (hyperboloidDist p q)
    set sr_d : ℝ := Real.sinh (hyperboloidDist p r)
    have hsq_pos : 0 < sq_d :=
      Real.sinh_pos_iff.mpr ((hyperboloidDist_pos_iff p q).mpr hqp.symm)
    have hsr_pos : 0 < sr_d :=
      Real.sinh_pos_iff.mpr ((hyperboloidDist_pos_iff p r).mpr hrp.symm)
    have hpair : lorentzForm (tangentProjection p q : ℝ × E) (tangentProjection p r) =
        c * (sq_d * sr_d) := by
      have h1 := (hyperboloidCosAngle_def p q r).symm
      rw [div_eq_iff (mul_pos hsq_pos hsr_pos).ne'] at h1
      exact h1
    let w : tangent p := sr_d • tangentProjection p q - (c * sq_d) • tangentProjection p r
    have hw0 : w = 0 := by
      by_contra hw_ne
      refine (lorentzForm_self_pos p w hw_ne).ne' ?_
      have hqq := lorentzForm_tangentProjection_self_eq_sinh_sq p q
      have hrr := lorentzForm_tangentProjection_self_eq_sinh_sq p r
      change lorentzForm
        (sr_d • (tangentProjection p q : ℝ × E) - (c * sq_d) • (tangentProjection p r : ℝ × E))
        (sr_d • (tangentProjection p q : ℝ × E) - (c * sq_d) • (tangentProjection p r : ℝ × E)) = 0
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        lorentzForm_comm (tangentProjection p r : ℝ × E) (tangentProjection p q : ℝ × E)]
      change sr_d * (sr_d * lorentzForm (tangentProjection p q : ℝ × E) (tangentProjection p q) -
          c * sq_d * lorentzForm (tangentProjection p q : ℝ × E) (tangentProjection p r)) -
        c * sq_d * (sr_d * lorentzForm (tangentProjection p q : ℝ × E) (tangentProjection p r) -
          c * sq_d * lorentzForm (tangentProjection p r : ℝ × E) (tangentProjection p r)) = 0
      rw [hqq, hrr, hpair]
      dsimp only [sq_d, sr_d, c]
      linear_combination -(sq_d ^ 2 * sr_d ^ 2) * heq
    have hw_val : (w : ℝ × E) = 0 := congrArg Subtype.val hw0
    simp only [w, Submodule.coe_sub, Submodule.coe_smul_of_tower, coe_tangentProjection] at hw_val
    have hcomb : (sr_d * lorentzForm (p : ℝ × E) q - c * sq_d * lorentzForm (p : ℝ × E) r) •
        (p : ℝ × E) + sr_d • (q : ℝ × E) + (-(c * sq_d)) • (r : ℝ × E) = 0 := by
      calc _ = sr_d • ((q : ℝ × E) + lorentzForm (p : ℝ × E) q • (p : ℝ × E)) -
            (c * sq_d) • ((r : ℝ × E) + lorentzForm (p : ℝ × E) r • (p : ℝ × E)) := by
            module
        _ = 0 := hw_val
    have hcoeff := Fintype.linearIndependent_iff.mp hli
      ![sr_d * lorentzForm (p : ℝ × E) q - c * sq_d * lorentzForm (p : ℝ × E) r, sr_d, -(c * sq_d)]
      (by rw [Fin.sum_univ_three]; simpa [add_assoc] using hcomb) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hcoeff
    exact hsr_pos.ne' hcoeff
  have habs_lt : |hyperboloidCosAngle p q r| < 1 := by
    nlinarith [abs_nonneg (hyperboloidCosAngle p q r), sq_abs (hyperboloidCosAngle p q r)]
  have hcos_lt : hyperboloidCosAngle p q r < 1 := (abs_lt.mp habs_lt).2
  have hcos_gt : -1 < hyperboloidCosAngle p q r := (abs_lt.mp habs_lt).1
  exact (isNoncollinearTriple_iff_angle_mem_Ioo p q r).mpr
    ⟨hqp, hrp, by rw [hyperboloidAngle_def]; exact Real.arccos_pos.mpr hcos_lt,
      by rw [hyperboloidAngle_def]; exact Real.arccos_lt_pi.mpr hcos_gt⟩

/-- For pairwise distinct neighbors `j₁, j₂, j₃ ≠ i`, the three polar truncation vertices on the
edges from `i` form a noncollinear hyperbolic triangle. -/
theorem isNoncollinearTriple_truncationHyperboloidVertex (T : HyperidealTetrahedron)
    {i j₁ j₂ j₃ : Fin 4} (hij₁ : i ≠ j₁) (hij₂ : i ≠ j₂) (hij₃ : i ≠ j₃)
    (h12 : j₁ ≠ j₂) (h23 : j₂ ≠ j₃) (h31 : j₃ ≠ j₁) :
    IsNoncollinearTriple (T.truncationHyperboloidVertex hij₁)
      (T.truncationHyperboloidVertex hij₂) (T.truncationHyperboloidVertex hij₃) := by
  have hli4 := T.linearIndependent_truncationQuad hij₁ hij₂ hij₃ h12 h23 h31
  apply isNoncollinearTriple_of_linearIndependent
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hc4 : ∑ m : Fin 4, (![c 0, c 1, c 2, 0] m) •
      ![(T.truncationHyperboloidVertex hij₁ : ℝ × EuclideanSpace ℝ (Fin 3)),
        (T.truncationHyperboloidVertex hij₂ : ℝ × EuclideanSpace ℝ (Fin 3)),
        (T.truncationHyperboloidVertex hij₃ : ℝ × EuclideanSpace ℝ (Fin 3)),
        polarUnitNormal (T.vertex i)] m = 0 := by
    rw [Fin.sum_univ_four]; rw [Fin.sum_univ_three] at hc; simpa [add_assoc] using hc
  have h0 := Fintype.linearIndependent_iff.mp hli4 ![c 0, c 1, c 2, 0] hc4
  fin_cases k <;> [exact h0 0; exact h0 1; exact h0 2]

private lemma faceNormal_eq_tangent_comb (T : HyperidealTetrahedron)
    {i j₁ j₂ j₃ : Fin 4} (hij₁ : i ≠ j₁) (hij₂ : i ≠ j₂) (hij₃ : i ≠ j₃)
    (h12 : j₁ ≠ j₂) (h23 : j₂ ≠ j₃) (h31 : j₃ ≠ j₁) :
    let P₁ := T.truncationHyperboloidVertex hij₁
    let P₂ := T.truncationHyperboloidVertex hij₂
    let P₃ := T.truncationHyperboloidVertex hij₃
    let L₂ := Real.sinh (hyperboloidDist P₁ P₂)
    let L₃ := Real.sinh (hyperboloidDist P₁ P₃)
    let θ := hyperboloidAngle P₁ P₂ P₃
    T.faceNormal j₂ =
      -(L₂ * Real.sin θ)⁻¹ • (tangentProjection P₁ P₂ : ℝ × EuclideanSpace ℝ (Fin 3)) +
        (Real.cos θ / (L₃ * Real.sin θ)) •
          (tangentProjection P₁ P₃ : ℝ × EuclideanSpace ℝ (Fin 3)) := by
  intro P₁ P₂ P₃ L₂ L₃ θ
  set ξ₂ : ℝ × EuclideanSpace ℝ (Fin 3) := (tangentProjection P₁ P₂ : ℝ × EuclideanSpace ℝ (Fin 3))
  set ξ₃ : ℝ × EuclideanSpace ℝ (Fin 3) := (tangentProjection P₁ P₃ : ℝ × EuclideanSpace ℝ (Fin 3))
  set u := polarUnitNormal (T.vertex i)
  have hnc := T.isNoncollinearTriple_truncationHyperboloidVertex hij₁ hij₂ hij₃ h12 h23 h31
  have hli4 := T.linearIndependent_truncationQuad hij₁ hij₂ hij₃ h12 h23 h31
  have hL₂ : 0 < L₂ :=
    Real.sinh_pos_iff.mpr ((hyperboloidDist_pos_iff P₁ P₂).mpr (ne_of_isNoncollinearTriple_pq hnc))
  have hL₃ : 0 < L₃ :=
    Real.sinh_pos_iff.mpr ((hyperboloidDist_pos_iff P₁ P₃).mpr (ne_of_isNoncollinearTriple_pr hnc))
  have hsin : 0 < Real.sin θ := sin_hyperboloidAngle_pos_of_isNoncollinearTriple hnc
  have hξ₂_self : lorentzForm ξ₂ ξ₂ = L₂ ^ 2 := lorentzForm_tangentProjection_self_eq_sinh_sq P₁ P₂
  have hξ₃_self : lorentzForm ξ₃ ξ₃ = L₃ ^ 2 := lorentzForm_tangentProjection_self_eq_sinh_sq P₁ P₃
  have hξ23 : lorentzForm ξ₂ ξ₃ = L₂ * L₃ * Real.cos θ := by
    have hcos := cos_hyperboloidAngle P₁ P₂ P₃
    rw [hyperboloidCosAngle_def, eq_div_iff (mul_pos hL₂ hL₃).ne'] at hcos
    dsimp only [ξ₂, ξ₃, L₂, L₃, θ]; linarith
  have hξ₂_P₁ : lorentzForm ξ₂ P₁ = 0 :=
    lorentzForm_comm (P₁ : ℝ × EuclideanSpace ℝ (Fin 3)) ξ₂ ▸
      lorentzForm_eq_zero_of_mem_tangent P₁ (tangentProjection P₁ P₂).2
  have hξ₃_P₁ : lorentzForm ξ₃ P₁ = 0 :=
    lorentzForm_comm (P₁ : ℝ × EuclideanSpace ℝ (Fin 3)) ξ₃ ▸
      lorentzForm_eq_zero_of_mem_tangent P₁ (tangentProjection P₁ P₃).2
  let cand : ℝ × EuclideanSpace ℝ (Fin 3) :=
    -(L₂ * Real.sin θ)⁻¹ • ξ₂ + (Real.cos θ / (L₃ * Real.sin θ)) • ξ₃
  have hcand_ξ₃ : lorentzForm cand ξ₃ = 0 := by
    dsimp only [cand]; rw [lf_add_left, lf_smul_left, lf_smul_left, hξ23, hξ₃_self]
    field_simp [hL₂.ne', hL₃.ne', hsin.ne']; ring
  have hcand_ξ₂ : lorentzForm cand ξ₂ = -L₂ * Real.sin θ := by
    dsimp only [cand]; rw [lf_add_left, lf_smul_left, lf_smul_left,
      lorentzForm_comm ξ₃ ξ₂, hξ23, hξ₂_self]
    have hsc := Real.sin_sq_add_cos_sq θ
    field_simp [hL₂.ne', hL₃.ne', hsin.ne']; nlinarith
  have hcand_unit : lorentzForm cand cand = 1 := by
    calc lorentzForm cand cand
        = -(L₂ * Real.sin θ)⁻¹ * lorentzForm cand ξ₂ +
            (Real.cos θ / (L₃ * Real.sin θ)) * lorentzForm cand ξ₃ := by
          dsimp only [cand]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      _ = 1 := by rw [hcand_ξ₂, hcand_ξ₃]; field_simp [hL₂.ne', hsin.ne']; ring
  have hcand_P₁ : lorentzForm cand P₁ = 0 := by
    dsimp only [cand]; rw [lf_add_left, lf_smul_left, lf_smul_left, hξ₂_P₁, hξ₃_P₁]; ring
  have hcand_P₃ : lorentzForm cand P₃ = 0 := by
    have : (P₃ : ℝ × EuclideanSpace ℝ (Fin 3)) =
        ξ₃ - lorentzForm (P₁ : ℝ × EuclideanSpace ℝ (Fin 3)) P₃ • P₁ := by
      dsimp only [ξ₃]; rw [coe_tangentProjection]; abel
    rw [this, map_sub, map_smul, smul_eq_mul, hcand_ξ₃, hcand_P₁]; ring
  have hcand_P₂ : lorentzForm cand P₂ = -L₂ * Real.sin θ := by
    have : (P₂ : ℝ × EuclideanSpace ℝ (Fin 3)) =
        ξ₂ - lorentzForm (P₁ : ℝ × EuclideanSpace ℝ (Fin 3)) P₂ • P₁ := by
      dsimp only [ξ₂]; rw [coe_tangentProjection]; abel
    rw [this, map_sub, map_smul, smul_eq_mul, hcand_ξ₂, hcand_P₁]; ring
  have hcand_u : lorentzForm cand u = 0 := by
    have h2 : lorentzForm ξ₂ u = 0 := by
      dsimp only [ξ₂]; rw [coe_tangentProjection, lf_add_left, lf_smul_left,
        T.lorentzForm_truncationHyperboloidVertex_polar hij₁,
        T.lorentzForm_truncationHyperboloidVertex_polar hij₂]; ring
    have h3 : lorentzForm ξ₃ u = 0 := by
      dsimp only [ξ₃]; rw [coe_tangentProjection, lf_add_left, lf_smul_left,
        T.lorentzForm_truncationHyperboloidVertex_polar hij₁,
        T.lorentzForm_truncationHyperboloidVertex_polar hij₃]; ring
    dsimp only [cand]
    rw [lf_add_left, lf_smul_left, lf_smul_left, h2, h3]; ring
  set α : ℝ := lorentzForm (T.faceNormal j₂) P₂
  have hα_neg : α < 0 := by
    dsimp only [α]; rw [lorentzForm_comm]
    exact T.lorentzForm_truncationHyperboloidVertex_faceNormal_neg hij₂
  set r : ℝ := α / (-L₂ * Real.sin θ)
  have hr_pos : 0 < r := div_pos_of_neg_of_neg hα_neg (by nlinarith)
  have hdiff : T.faceNormal j₂ - r • cand = 0 :=
    eq_zero_of_lorentzForm_eq_zero_four hli4 fun k ↦ by
      fin_cases k <;> dsimp only <;> rw [lf_sub_left, lf_smul_left]
      · change lorentzForm (T.faceNormal j₂) P₁ - r * lorentzForm cand P₁ = 0
        rw [lorentzForm_comm (T.faceNormal j₂), hcand_P₁,
          T.lorentzForm_truncationHyperboloidVertex_faceNormal_eq_zero hij₁ hij₂ h12]; ring
      · change lorentzForm (T.faceNormal j₂) P₂ - r * lorentzForm cand P₂ = 0
        rw [hcand_P₂]; dsimp only [α, r]; field_simp [hL₂.ne', hsin.ne']; ring
      · change lorentzForm (T.faceNormal j₂) P₃ - r * lorentzForm cand P₃ = 0
        rw [lorentzForm_comm (T.faceNormal j₂), hcand_P₃,
          T.lorentzForm_truncationHyperboloidVertex_faceNormal_eq_zero hij₃ hij₂ h23.symm]; ring
      · change lorentzForm (T.faceNormal j₂) u - r * lorentzForm cand u = 0
        rw [lorentzForm_comm (T.faceNormal j₂) u, hcand_u,
          T.lorentzForm_polarUnitNormal_faceNormal_eq_zero hij₂]; ring
  have heq_r : T.faceNormal j₂ = r • cand := sub_eq_zero.mp hdiff
  have hr_sq : r ^ 2 = 1 := by
    have hu := isSpacelikeUnit_iff.mp (T.isSpacelikeUnit_faceNormal j₂)
    rw [heq_r, lf_smul_left, map_smul, smul_eq_mul, hcand_unit, mul_one] at hu
    nlinarith
  rw [heq_r, show r = 1 by nlinarith, one_smul]

/-- **Truncation-triangle angle identification**: the interior dihedral angle `T.edgeDihedralAngle`
along edge `{i, j₁}` equals the intrinsic hyperbolic vertex angle at `Q₁` of the polar truncation
triangle `(Q₁, Q₂, Q₃)`. -/
theorem edgeDihedralAngle_eq_hyperboloidAngle (T : HyperidealTetrahedron)
    {i j₁ j₂ j₃ : Fin 4} (hij₁ : i ≠ j₁) (hij₂ : i ≠ j₂) (hij₃ : i ≠ j₃)
    (h12 : j₁ ≠ j₂) (h23 : j₂ ≠ j₃) (h31 : j₃ ≠ j₁) :
    T.edgeDihedralAngle i j₁ =
      hyperboloidAngle (T.truncationHyperboloidVertex hij₁)
        (T.truncationHyperboloidVertex hij₂) (T.truncationHyperboloidVertex hij₃) := by
  set P₁ := T.truncationHyperboloidVertex hij₁
  set P₂ := T.truncationHyperboloidVertex hij₂
  set P₃ := T.truncationHyperboloidVertex hij₃
  set ξ₂ : ℝ × EuclideanSpace ℝ (Fin 3) := (tangentProjection P₁ P₂ : ℝ × EuclideanSpace ℝ (Fin 3))
  set ξ₃ : ℝ × EuclideanSpace ℝ (Fin 3) := (tangentProjection P₁ P₃ : ℝ × EuclideanSpace ℝ (Fin 3))
  set L₂ : ℝ := Real.sinh (hyperboloidDist P₁ P₂)
  set L₃ : ℝ := Real.sinh (hyperboloidDist P₁ P₃)
  set θ : ℝ := hyperboloidAngle P₁ P₂ P₃
  have hnc := T.isNoncollinearTriple_truncationHyperboloidVertex hij₁ hij₂ hij₃ h12 h23 h31
  have hL₂ : 0 < L₂ :=
    Real.sinh_pos_iff.mpr ((hyperboloidDist_pos_iff P₁ P₂).mpr (ne_of_isNoncollinearTriple_pq hnc))
  have hL₃ : 0 < L₃ :=
    Real.sinh_pos_iff.mpr ((hyperboloidDist_pos_iff P₁ P₃).mpr (ne_of_isNoncollinearTriple_pr hnc))
  have hsin : 0 < Real.sin θ := sin_hyperboloidAngle_pos_of_isNoncollinearTriple hnc
  have hn₂ := T.faceNormal_eq_tangent_comb hij₁ hij₂ hij₃ h12 h23 h31
  have hn₃ := T.faceNormal_eq_tangent_comb hij₁ hij₃ hij₂ h31.symm h23.symm h12.symm
  dsimp only at hn₂ hn₃
  rw [hyperboloidAngle_comm P₁ P₃ P₂] at hn₃
  have hξ₂_self : lorentzForm ξ₂ ξ₂ = L₂ ^ 2 := lorentzForm_tangentProjection_self_eq_sinh_sq P₁ P₂
  have hξ₃_self : lorentzForm ξ₃ ξ₃ = L₃ ^ 2 := lorentzForm_tangentProjection_self_eq_sinh_sq P₁ P₃
  have hξ23 : lorentzForm ξ₂ ξ₃ = L₂ * L₃ * Real.cos θ := by
    have hcos := cos_hyperboloidAngle P₁ P₂ P₃
    rw [hyperboloidCosAngle_def, eq_div_iff (mul_pos hL₂ hL₃).ne'] at hcos
    dsimp only [ξ₂, ξ₃, L₂, L₃, θ]; linarith
  have hcompl : (finFourCompl i j₁ = (j₂, j₃)) ∨ (finFourCompl i j₁ = (j₃, j₂)) := by
    have hm₂ := (mem_finFourCompl_iff hij₁).mpr ⟨hij₂.symm, h12.symm⟩
    have hm₃ := (mem_finFourCompl_iff hij₁).mpr ⟨hij₃.symm, h31⟩
    rcases hm₂ with h2a | h2b <;> rcases hm₃ with h3a | h3b
    · exact (h23 (h2a.trans h3a.symm)).elim
    · exact Or.inl (Prod.ext h2a.symm h3b.symm)
    · exact Or.inr (Prod.ext h3a.symm h2b.symm)
    · exact (h23 (h2b.trans h3b.symm)).elim
  have hdihed : T.edgeDihedralAngle i j₁ = T.faceDihedralAngle j₂ j₃ := by
    rw [edgeDihedralAngle_def]
    rcases hcompl with h | h <;> [rw [h]; rw [h, faceDihedralAngle_comm]]
  have hpair23 : -lorentzForm (T.faceNormal j₂) (T.faceNormal j₃) = Real.cos θ := by
    rw [hn₂, hn₃, lf_add_left, lf_smul_left, lf_smul_left]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [lorentzForm_comm (tangentProjection P₁ P₃ : ℝ × EuclideanSpace ℝ (Fin 3))
      (tangentProjection P₁ P₂ : ℝ × EuclideanSpace ℝ (Fin 3)),
      hξ₂_self, hξ₃_self, hξ23]
    have hsc := Real.sin_sq_add_cos_sq θ
    dsimp only [ξ₂, ξ₃, L₂, L₃, θ, P₁, P₂, P₃] at hL₂ hL₃ hsin hsc ⊢
    field_simp [hL₂.ne', hL₃.ne', hsin.ne']
    linear_combination -Real.cos θ * hsc
  rw [hdihed, faceDihedralAngle_def, hpair23]
  exact Real.arccos_cos (hyperboloidAngle_nonneg P₁ P₂ P₃) (hyperboloidAngle_le_pi P₁ P₂ P₃)

/-- Sum of the three interior dihedral angles at the edges incident to vertex `i` of `T`. -/
noncomputable def vertexAngleSum (T : HyperidealTetrahedron) (i : Fin 4) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, T.edgeDihedralAngle i j

lemma vertexAngleSum_def (T : HyperidealTetrahedron) (i : Fin 4) :
    T.vertexAngleSum i = ∑ j ∈ Finset.univ.erase i, T.edgeDihedralAngle i j := by rfl

/-- Combinatorial normal-triangle area `T.vertexAngleSum i - π` at vertex `i` of `T`. -/
noncomputable def vertexCombArea (T : HyperidealTetrahedron) (i : Fin 4) : ℝ :=
  T.vertexAngleSum i - Real.pi

lemma vertexCombArea_def (T : HyperidealTetrahedron) (i : Fin 4) :
    T.vertexCombArea i = T.vertexAngleSum i - Real.pi := by rfl

/-- Explicit sum of `T.vertexAngleSum i` over any ordering `(j₁, j₂, j₃)` of the three neighbors
of `i`. -/
theorem vertexAngleSum_eq_triple (T : HyperidealTetrahedron) {i j₁ j₂ j₃ : Fin 4}
    (hij₁ : i ≠ j₁) (hij₂ : i ≠ j₂) (hij₃ : i ≠ j₃)
    (h12 : j₁ ≠ j₂) (h23 : j₂ ≠ j₃) (h31 : j₃ ≠ j₁) :
    T.vertexAngleSum i =
      T.edgeDihedralAngle i j₁ + T.edgeDihedralAngle i j₂ + T.edgeDihedralAngle i j₃ := by
  have huniv : Finset.univ.erase i = {j₁, j₂, j₃} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
      by_contra! hnot
      have hsub : ({i, j₁, j₂, j₃, x} : Finset (Fin 4)).card ≤ 4 := by
        calc ({i, j₁, j₂, j₃, x} : Finset (Fin 4)).card
            ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = 4 := Fintype.card_fin 4
      rw [Finset.card_insert_of_notMem (by simp [hij₁, hij₂, hij₃, hxi.symm]),
        Finset.card_insert_of_notMem (by simp [h12, h31.symm, Ne.symm hnot.1]),
        Finset.card_insert_of_notMem (by simp [h23, Ne.symm hnot.2.1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hnot.2.2]),
        Finset.card_singleton] at hsub
      omega
    · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem (by simp [h12, h31.symm]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  rw [vertexAngleSum_def, huniv, Finset.sum_insert (by simp [h12, h31.symm]),
    Finset.sum_insert (by simp [h23]), Finset.sum_singleton, add_assoc]

/-- **Strict hyperideal vertex angle-sum inequality**: at every vertex `i` of `T`, the sum of the
three incident interior dihedral angles is strictly less than `π`. -/
theorem vertexAngleSum_lt_pi (T : HyperidealTetrahedron) (i : Fin 4) :
    T.vertexAngleSum i < Real.pi := by
  let j₁ : Fin 4 := if i = 0 then 1 else 0
  let j₂ : Fin 4 := if i = 0 ∨ i = 1 then 2 else 1
  let j₃ : Fin 4 := if i = 3 then 2 else 3
  have hij₁ : i ≠ j₁ := by fin_cases i <;> decide
  have hij₂ : i ≠ j₂ := by fin_cases i <;> decide
  have hij₃ : i ≠ j₃ := by fin_cases i <;> decide
  have h12 : j₁ ≠ j₂ := by fin_cases i <;> decide
  have h23 : j₂ ≠ j₃ := by fin_cases i <;> decide
  have h31 : j₃ ≠ j₁ := by fin_cases i <;> decide
  rw [T.vertexAngleSum_eq_triple hij₁ hij₂ hij₃ h12 h23 h31,
    T.edgeDihedralAngle_eq_hyperboloidAngle hij₁ hij₂ hij₃ h12 h23 h31,
    T.edgeDihedralAngle_eq_hyperboloidAngle hij₂ hij₃ hij₁ h23 h31 h12,
    T.edgeDihedralAngle_eq_hyperboloidAngle hij₃ hij₁ hij₂ h31 h12 h23]
  exact hyperboloidAngle_sum_lt_pi
    (T.isNoncollinearTriple_truncationHyperboloidVertex hij₁ hij₂ hij₃ h12 h23 h31)

/-- At every vertex `i` of `T`, the combinatorial area `T.vertexCombArea i` is strictly negative. -/
theorem vertexCombArea_neg (T : HyperidealTetrahedron) (i : Fin 4) :
    T.vertexCombArea i < 0 := by
  rw [vertexCombArea_def]; linarith [T.vertexAngleSum_lt_pi i]

end HyperidealTetrahedron

/-! ### 3. Explicit regular and `π / 4` hyperideal tetrahedron witnesses -/

section RegularWitnesses

private def regSignVec : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 1, 1]
  | 1 => WithLp.toLp 2 ![1, -1, -1]
  | 2 => WithLp.toLp 2 ![-1, 1, -1]
  | 3 => WithLp.toLp 2 ![-1, -1, 1]

private lemma inner_regSignVec (i j : Fin 4) :
    ⟪regSignVec i, regSignVec j⟫_ℝ = if i = j then 3 else -1 := by
  fin_cases i <;> fin_cases j <;>
    rw [PiLp.inner_apply, Fin.sum_univ_three] <;> simp [regSignVec] <;> norm_num

private lemma norm_sq_regSignVec (i : Fin 4) : ‖regSignVec i‖ ^ 2 = 3 := by
  rw [← real_inner_self_eq_norm_sq, inner_regSignVec]; simp

/-- Explicit **regular hyperideal tetrahedron** for `0 < c < 1` and `1 / 3 < c ^ 2`, with vertices
`(c, c, c), (c, -c, -c), (-c, c, -c), (-c, -c, c)` and outward unit spacelike face normals
`(√(3 - c²))⁻¹ • (c, -regSignVec f)`. -/
noncomputable def regularHyperidealTetrahedron (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1) (hc3 : 1 / 3 < c ^ 2) : HyperidealTetrahedron where
  vertex i := c • regSignVec i
  faceNormal f := (Real.sqrt (3 - c ^ 2))⁻¹ • ((c : ℝ), -regSignVec f)
  vertex_mem_exterior i := by
    rw [mem_kleinExterior]
    have hsq : 1 < ‖c • regSignVec i‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_regSignVec]; linarith
    nlinarith [norm_nonneg (c • regSignVec i)]
  affineIndependent := by
    rw [affineIndependent_iff]
    intro s w hw₀ hwp i hi
    have hpair : ⟪∑ k ∈ s, w k • (c • regSignVec k), regSignVec i⟫_ℝ = 0 := by
      rw [hwp, inner_zero_left]
    rw [sum_inner] at hpair
    have hcalc : ∑ k ∈ s, ⟪w k • (c • regSignVec k), regSignVec i⟫_ℝ = 4 * c * w i := by
      have h1 : ∀ k ∈ s, ⟪w k • (c • regSignVec k), regSignVec i⟫_ℝ =
          -c * w k + if k = i then 4 * c * w k else 0 := fun k _ ↦ by
        rw [real_inner_smul_left, real_inner_smul_left, inner_regSignVec]
        by_cases hki : k = i <;> simp [hki] <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq' s i]
      have hsum0 : ∑ k ∈ s, -c * w k = -c * ∑ k ∈ s, w k := by rw [Finset.mul_sum]
      rw [hsum0, hw₀]; simp [hi]
    rw [hcalc] at hpair
    exact (mul_eq_zero.mp hpair).resolve_left (by positivity)
  edge_meets_ball i j hij := by
    refine ⟨(1 / 2 : ℝ) • (c • regSignVec i) + (1 / 2 : ℝ) • (c • regSignVec j),
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩, ?_⟩
    rw [mem_ball_zero_iff]
    have hsq : ‖(1 / 2 : ℝ) • (c • regSignVec i) + (1 / 2 : ℝ) • (c • regSignVec j)‖ ^ 2 =
        c ^ 2 := by
      rw [norm_affine_comb_sq, norm_smul, norm_smul, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, norm_sq_regSignVec, norm_sq_regSignVec,
        real_inner_smul_left, real_inner_smul_right, inner_regSignVec]
      simp only [hij, ↓reduceIte]; ring
    exact (sq_lt_one_iff₀ (norm_nonneg _)).mp (by nlinarith)
  isSpacelikeUnit_faceNormal f := by
    have hpos : 0 < 3 - c ^ 2 := by nlinarith
    rw [isSpacelikeUnit_iff, lf_smul_left, map_smul, smul_eq_mul, lorentzForm_apply,
      real_inner_self_eq_norm_sq, norm_neg, norm_sq_regSignVec]
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
    rw [Real.sq_sqrt hpos.le]
  vertex_mem_faceHyperplane i f hif := by
    rw [mem_kleinHyperplane, map_smul, smul_eq_mul, lorentzForm_apply, inner_neg_right,
      real_inner_smul_left, inner_regSignVec]
    simp only [hif, ↓reduceIte]; ring
  vertex_interior_side f := by
    have hpos : 0 < 3 - c ^ 2 := by nlinarith
    rw [map_smul, smul_eq_mul, lorentzForm_apply, inner_neg_right, real_inner_smul_left,
      inner_regSignVec]
    simp only [↓reduceIte]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (Real.sqrt_pos.mpr hpos)) (by linarith)

theorem regularHyperidealTetrahedron_def (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1) (hc3 : 1 / 3 < c ^ 2) :
    (regularHyperidealTetrahedron c hc0 hc1 hc3).vertex =
      (fun i : Fin 4 ↦ c • (match i with
        | 0 => WithLp.toLp 2 ![(1 : ℝ), 1, 1]
        | 1 => WithLp.toLp 2 ![(1 : ℝ), -1, -1]
        | 2 => WithLp.toLp 2 ![(-1 : ℝ), 1, -1]
        | 3 => WithLp.toLp 2 ![(-1 : ℝ), -1, 1] : EuclideanSpace ℝ (Fin 3))) ∧
    (regularHyperidealTetrahedron c hc0 hc1 hc3).faceNormal =
      (fun f : Fin 4 ↦ (Real.sqrt (3 - c ^ 2))⁻¹ • ((c : ℝ), -(match f with
        | 0 => WithLp.toLp 2 ![(1 : ℝ), 1, 1]
        | 1 => WithLp.toLp 2 ![(1 : ℝ), -1, -1]
        | 2 => WithLp.toLp 2 ![(-1 : ℝ), 1, -1]
        | 3 => WithLp.toLp 2 ![(-1 : ℝ), -1, 1] : EuclideanSpace ℝ (Fin 3)))) := by
  constructor <;> (funext i; fin_cases i <;> rfl)

/-- Every interior dihedral angle of `regularHyperidealTetrahedron c` satisfies
`cos θ = (1 + c²) / (3 - c²)`. -/
theorem cos_faceDihedralAngle_regularHyperidealTetrahedron {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hc3 : 1 / 3 < c ^ 2) {f₁ f₂ : Fin 4} (hne : f₁ ≠ f₂) :
    Real.cos ((regularHyperidealTetrahedron c hc0 hc1 hc3).faceDihedralAngle f₁ f₂) =
      (1 + c ^ 2) / (3 - c ^ 2) := by
  have hpos : 0 < 3 - c ^ 2 := by nlinarith
  rw [HyperidealTetrahedron.cos_faceDihedralAngle _ hne]
  change -lorentzForm ((Real.sqrt (3 - c ^ 2))⁻¹ • ((c : ℝ), -regSignVec f₁))
      ((Real.sqrt (3 - c ^ 2))⁻¹ • ((c : ℝ), -regSignVec f₂)) = _
  rw [lf_smul_left, map_smul, smul_eq_mul, lorentzForm_apply, inner_neg_left, inner_neg_right,
    neg_neg, inner_regSignVec]
  simp only [hne, ↓reduceIte]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']
  rw [Real.sq_sqrt hpos.le]; ring

private lemma piDivFour_param_bounds :
    0 < Real.sqrt (4 * Real.sqrt 2 - 5) ∧
      Real.sqrt (4 * Real.sqrt 2 - 5) < 1 ∧
      1 / 3 < Real.sqrt (4 * Real.sqrt 2 - 5) ^ 2 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt_43 : 4 / 3 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, show (4 / 3 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 by rw [hsq2]; norm_num]
  have hlt_32 : Real.sqrt 2 < 3 / 2 := by
    nlinarith [Real.sqrt_nonneg 2, show Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 by rw [hsq2]; norm_num]
  have hpos : 0 < 4 * Real.sqrt 2 - 5 := by linarith
  have hsq_c : Real.sqrt (4 * Real.sqrt 2 - 5) ^ 2 = 4 * Real.sqrt 2 - 5 := Real.sq_sqrt hpos.le
  refine ⟨Real.sqrt_pos.mpr hpos, ?_, by rw [hsq_c]; linarith⟩
  nlinarith [Real.sqrt_nonneg (4 * Real.sqrt 2 - 5),
    show Real.sqrt (4 * Real.sqrt 2 - 5) ^ 2 < 1 ^ 2 by rw [hsq_c]; linarith]

/-- Concrete regular hyperideal tetrahedron at `c = √(4√2 - 5)` all six of whose interior dihedral
angles equal `π / 4`. -/
noncomputable def piDivFourHyperidealTetrahedron : HyperidealTetrahedron :=
  regularHyperidealTetrahedron (Real.sqrt (4 * Real.sqrt 2 - 5))
    piDivFour_param_bounds.1 piDivFour_param_bounds.2.1 piDivFour_param_bounds.2.2

theorem piDivFourHyperidealTetrahedron_def :
    ∃ (hc0 : 0 < Real.sqrt (4 * Real.sqrt 2 - 5))
      (hc1 : Real.sqrt (4 * Real.sqrt 2 - 5) < 1)
      (hc3 : 1 / 3 < Real.sqrt (4 * Real.sqrt 2 - 5) ^ 2),
      piDivFourHyperidealTetrahedron =
        regularHyperidealTetrahedron (Real.sqrt (4 * Real.sqrt 2 - 5)) hc0 hc1 hc3 := by
  exact ⟨piDivFour_param_bounds.1, piDivFour_param_bounds.2.1, piDivFour_param_bounds.2.2, rfl⟩

/-- Every dihedral angle of `piDivFourHyperidealTetrahedron` equals `π / 4`. -/
theorem faceDihedralAngle_piDivFourHyperidealTetrahedron {f₁ f₂ : Fin 4} (hne : f₁ ≠ f₂) :
    piDivFourHyperidealTetrahedron.faceDihedralAngle f₁ f₂ = Real.pi / 4 := by
  have hmem := piDivFourHyperidealTetrahedron.faceDihedralAngle_mem_Ioo hne
  apply Real.injOn_cos ⟨hmem.1.le, hmem.2.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [piDivFourHyperidealTetrahedron, cos_faceDihedralAngle_regularHyperidealTetrahedron _ _ _ hne,
    Real.cos_pi_div_four]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt : 0 < 4 * Real.sqrt 2 - 5 := by
    nlinarith [Real.sqrt_nonneg 2, show (5 / 4 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 by rw [hsq2]; norm_num]
  rw [Real.sq_sqrt hgt.le]
  have hden : 3 - (4 * Real.sqrt 2 - 5) ≠ 0 := by
    nlinarith [Real.sqrt_nonneg 2, show Real.sqrt 2 ^ 2 < 2 ^ 2 by rw [hsq2]; norm_num]
  rw [div_eq_div_iff hden two_ne_zero]
  nlinarith [hsq2]

/-- Every vertex angle sum of `piDivFourHyperidealTetrahedron` equals `3 * π / 4`. -/
theorem vertexAngleSum_piDivFourHyperidealTetrahedron (i : Fin 4) :
    piDivFourHyperidealTetrahedron.vertexAngleSum i = 3 * Real.pi / 4 := by
  rw [HyperidealTetrahedron.vertexAngleSum_def]
  have heq : ∀ j ∈ Finset.univ.erase i,
      piDivFourHyperidealTetrahedron.edgeDihedralAngle i j = Real.pi / 4 := fun j hj ↦ by
    rw [HyperidealTetrahedron.edgeDihedralAngle_def]
    exact faceDihedralAngle_piDivFourHyperidealTetrahedron
      (finFourCompl_fst_ne_snd (Finset.mem_erase.mp hj).1.symm)
  rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  norm_num; ring

/-- Every vertex normal triangle of `piDivFourHyperidealTetrahedron` has combinatorial area
`-π / 4`. -/
theorem vertexCombArea_piDivFourHyperidealTetrahedron (i : Fin 4) :
    piDivFourHyperidealTetrahedron.vertexCombArea i = -Real.pi / 4 := by
  rw [HyperidealTetrahedron.vertexCombArea_def, vertexAngleSum_piDivFourHyperidealTetrahedron]
  ring

end RegularWitnesses

end PaperLib.IdealTriangulation
