module

public import PaperLib.NumericalAnalysis.BoundaryElement.SurfaceMesh

/-!
# Polyhedral Surface Triangulation of the Unit Cube Boundary

Construction of the closed three-dimensional polyhedral surface triangulation family
`unitCubeSurfaceTriangulation` on the boundary `∂([0, 1]^3)` in `EuclideanSpace ℝ (Fin 3)`,
subdividing the six unit-cube faces into `12 * m ^ 2` congruent right triangles of mesh width
`1 / m` (`m ≥ 1`), together with exact total surface area `6` and patch-union boundary identity.

## Main declarations

* `BoundaryElement.unitCubeSurfaceTriangulation`: `SurfaceTriangulation (12 * m ^ 2)` of
  `∂([0, 1]^3)` for `1 ≤ m` with `meshWidth = 1 / m`, `lipLower = lipUpper = 1`,
  `jacLower = jacUpper = 1`, `collarSep = 1 / 6`, and `ahlforsUpper = 24`.
* `BoundaryElement.surfaceMeasure_real_univ_unitCubeSurfaceTriangulation`: exact total surface area
  `(unitCubeSurfaceTriangulation m hm).surfaceMeasure.real univ = 6`.
* `BoundaryElement.iUnion_image_chart_unitCubeSurfaceTriangulation`: the union of the `12 * m ^ 2`
  closed triangle patches equals `∂([0, 1]^3)`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix Pointwise

namespace BoundaryElement
section UnitCubeSurface

private def cubePatchEquiv (m : ℕ) : (Fin 6 × Fin m × Fin m × Fin 2) ≃ Fin (12 * m ^ 2) :=
  ((Equiv.prodCongr (Equiv.refl (Fin 6))
    ((Equiv.prodCongr (Equiv.refl (Fin m)) finProdFinEquiv).trans finProdFinEquiv)).trans
    finProdFinEquiv).trans (finCongr (by ring))

private noncomputable def cubeFaceEmbed :
    Fin 6 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
  ![fun u ↦ WithLp.toLp 2 ![0, u 0, u 1], fun u ↦ WithLp.toLp 2 ![1, u 0, u 1],
    fun u ↦ WithLp.toLp 2 ![u 0, 0, u 1], fun u ↦ WithLp.toLp 2 ![u 0, 1, u 1],
    fun u ↦ WithLp.toLp 2 ![u 0, u 1, 0], fun u ↦ WithLp.toLp 2 ![u 0, u 1, 1]]

private def cubeFaceAxis : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]

private def cubeFaceTan0 : Fin 6 → Fin 3 := ![1, 1, 0, 0, 0, 0]

private def cubeFaceTan1 : Fin 6 → Fin 3 := ![2, 2, 2, 2, 1, 1]

private lemma continuous_cubeFaceEmbed (f : Fin 6) : Continuous (cubeFaceEmbed f) := by
  have hc0 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1 := PiLp.continuous_apply 2 _ 1
  fin_cases f <;> dsimp only [cubeFaceEmbed, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c ↦ ?_) <;>
    fin_cases c <;> simp [hc0, hc1, continuous_const]

private lemma norm_cubeFaceEmbed_sub (f : Fin 6) (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖cubeFaceEmbed f u - cubeFaceEmbed f v‖ = ‖u - v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]
  fin_cases f <;> simp [cubeFaceEmbed, sq_abs]

private lemma cubeFaceEmbed_tan (f : Fin 6) (u : EuclideanSpace ℝ (Fin 2)) :
    cubeFaceEmbed f u (cubeFaceTan0 f) = u 0 ∧ cubeFaceEmbed f u (cubeFaceTan1 f) = u 1 := by
  fin_cases f <;> simp [cubeFaceEmbed, cubeFaceTan0, cubeFaceTan1]

private lemma cubeFaceEmbed_apply_axis_of_ne {f f' : Fin 6} (hne : f ≠ f')
    (u v : EuclideanSpace ℝ (Fin 2)) :
    (cubeFaceEmbed f u (cubeFaceAxis f') = 0 ∧ cubeFaceEmbed f' v (cubeFaceAxis f') = 1) ∨
      (cubeFaceEmbed f u (cubeFaceAxis f') = 1 ∧ cubeFaceEmbed f' v (cubeFaceAxis f') = 0) ∨
      ((cubeFaceEmbed f u (cubeFaceAxis f') = u 0 ∨ cubeFaceEmbed f u (cubeFaceAxis f') = u 1) ∧
        (cubeFaceEmbed f' v (cubeFaceAxis f') = 0 ∨
          cubeFaceEmbed f' v (cubeFaceAxis f') = 1)) := by
  fin_cases f <;> fin_cases f' <;> simp_all [cubeFaceEmbed, cubeFaceAxis]

private lemma dist_cubeFaceEmbed_ge_of_ne {f f' : Fin 6} (hne : f ≠ f') {δ : ℝ} (hδ_le : δ ≤ 1 / 2)
    {u v : EuclideanSpace ℝ (Fin 2)} (hu0 : u 0 ∈ Icc δ (1 - δ)) (hu1 : u 1 ∈ Icc δ (1 - δ)) :
    δ ≤ ‖cubeFaceEmbed f u - cubeFaceEmbed f' v‖ := by
  refine le_trans ?_ (PiLp.norm_apply_le (cubeFaceEmbed f u - cubeFaceEmbed f' v) (cubeFaceAxis f'))
  rw [PiLp.sub_apply, Real.norm_eq_abs, le_abs]
  rcases cubeFaceEmbed_apply_axis_of_ne hne u v with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨ht, he⟩
  · right; linarith
  · left; linarith
  · rcases ht with h1 | h1 <;> rcases he with h2 | h2
    · left; linarith [hu0.1]
    · right; linarith [hu0.2]
    · left; linarith [hu1.1]
    · right; linarith [hu1.2]

private noncomputable def squareTriBase (m : ℕ) (i j : Fin m) (b : Fin 2) :
    EuclideanSpace ℝ (Fin 2) :=
  if b = 0 then WithLp.toLp 2 ![(i.val : ℝ) * (1 / (m : ℝ)), (j.val : ℝ) * (1 / (m : ℝ))]
  else WithLp.toLp 2 ![((i.val : ℝ) + 1) * (1 / (m : ℝ)), ((j.val : ℝ) + 1) * (1 / (m : ℝ))]

private def squareTriSign (b : Fin 2) : ℝ := if b = 0 then 1 else -1

private noncomputable def squareTriMap (m : ℕ) (i j : Fin m) (b : Fin 2)
    (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  squareTriBase m i j b + (squareTriSign b * (1 / (m : ℝ))) • ξ

private noncomputable def squareTriInv (m : ℕ) (i j : Fin m) (b : Fin 2)
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (squareTriSign b * (m : ℝ)) • (u - squareTriBase m i j b)

private lemma abs_squareTriSign (b : Fin 2) : |squareTriSign b| = 1 := by
  fin_cases b <;> simp [squareTriSign]

private lemma squareTriSign_mul_self (b : Fin 2) : squareTriSign b * squareTriSign b = 1 := by
  fin_cases b <;> simp [squareTriSign]

private lemma fin_succ_mul_inv_le_one {m : ℕ} (hm : 1 ≤ m) (i : Fin m) :
    ((i.val : ℝ) + 1) * (1 / (m : ℝ)) ≤ 1 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hi1 : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  exact (mul_le_mul_of_nonneg_right hi1 (by positivity)).trans_eq (mul_one_div_cancel hm_pos.ne')

private lemma squareTriMap_leftInv {m : ℕ} (hm : 1 ≤ m) (i j : Fin m) (b : Fin 2)
    (ξ : EuclideanSpace ℝ (Fin 2)) : squareTriInv m i j b (squareTriMap m i j b ξ) = ξ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  dsimp [squareTriInv, squareTriMap]; rw [add_sub_cancel_left, smul_smul]
  rw [show squareTriSign b * (m : ℝ) * (squareTriSign b * (1 / (m : ℝ))) =
    (squareTriSign b * squareTriSign b) * ((m : ℝ) * (1 / (m : ℝ))) by ring,
    squareTriSign_mul_self, mul_one_div_cancel hm_pos.ne', one_mul, one_smul]

private lemma squareTriMap_rightInv {m : ℕ} (hm : 1 ≤ m) (i j : Fin m) (b : Fin 2)
    (u : EuclideanSpace ℝ (Fin 2)) : squareTriMap m i j b (squareTriInv m i j b u) = u := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  dsimp [squareTriInv, squareTriMap]; rw [smul_smul]
  rw [show squareTriSign b * (1 / (m : ℝ)) * (squareTriSign b * (m : ℝ)) =
    (squareTriSign b * squareTriSign b) * ((1 / (m : ℝ)) * (m : ℝ)) by ring,
    squareTriSign_mul_self, one_div_mul_cancel hm_pos.ne', one_mul, one_smul, add_sub_cancel]

private lemma norm_squareTriMap_sub {m : ℕ} (hm : 1 ≤ m) (i j : Fin m) (b : Fin 2)
    (ξ η : EuclideanSpace ℝ (Fin 2)) :
    ‖squareTriMap m i j b ξ - squareTriMap m i j b η‖ = (1 / (m : ℝ)) * ‖ξ - η‖ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [show squareTriMap m i j b ξ - squareTriMap m i j b η =
    (squareTriSign b * (1 / (m : ℝ))) • (ξ - η) by
      simp only [squareTriMap, add_sub_add_left_eq_sub, smul_sub],
    norm_smul, Real.norm_eq_abs, abs_mul, abs_squareTriSign, one_mul,
    abs_of_pos (one_div_pos.mpr hm_pos)]

private lemma squareTriMap_zero_coords (m : ℕ) (i j : Fin m) (ξ : EuclideanSpace ℝ (Fin 2)) :
    squareTriMap m i j 0 ξ 0 = (i.val : ℝ) * (1 / (m : ℝ)) + (1 / (m : ℝ)) * ξ 0 ∧
      squareTriMap m i j 0 ξ 1 = (j.val : ℝ) * (1 / (m : ℝ)) + (1 / (m : ℝ)) * ξ 1 := by
  simp [squareTriMap, squareTriBase, squareTriSign]

private lemma squareTriMap_one_coords (m : ℕ) (i j : Fin m) (ξ : EuclideanSpace ℝ (Fin 2)) :
    squareTriMap m i j 1 ξ 0 = ((i.val : ℝ) + 1) * (1 / (m : ℝ)) - (1 / (m : ℝ)) * ξ 0 ∧
      squareTriMap m i j 1 ξ 1 = ((j.val : ℝ) + 1) * (1 / (m : ℝ)) - (1 / (m : ℝ)) * ξ 1 := by
  simp [squareTriMap, squareTriBase, squareTriSign, sub_eq_add_neg]

private lemma squareTriMap_cell_bounds {m : ℕ} (hm : 1 ≤ m) (i j : Fin m) (b : Fin 2)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ refTriangle) :
    (i.val : ℝ) * (1 / (m : ℝ)) ≤ squareTriMap m i j b ξ 0 ∧
      squareTriMap m i j b ξ 0 ≤ ((i.val : ℝ) + 1) * (1 / (m : ℝ)) ∧
      (j.val : ℝ) * (1 / (m : ℝ)) ≤ squareTriMap m i j b ξ 1 ∧
      squareTriMap m i j b ξ 1 ≤ ((j.val : ℝ) + 1) * (1 / (m : ℝ)) := by
  have hh_pos : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.mpr (by exact_mod_cast hm)
  rw [mem_refTriangle_iff] at hξ; fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one]
  · obtain ⟨c0, c1⟩ := squareTriMap_zero_coords m i j ξ; rw [c0, c1]
    exact ⟨by nlinarith [hξ.1], by nlinarith [hξ.2.1, hξ.2.2],
      by nlinarith [hξ.2.1], by nlinarith [hξ.1, hξ.2.2]⟩
  · obtain ⟨c0, c1⟩ := squareTriMap_one_coords m i j ξ; rw [c0, c1]
    exact ⟨by nlinarith [hξ.2.1, hξ.2.2], by nlinarith [hξ.1],
      by nlinarith [hξ.1, hξ.2.2], by nlinarith [hξ.2.1]⟩

private lemma squareTriMap_strict_bounds {m : ℕ} (hm : 1 ≤ m) (i j : Fin m) (b : Fin 2)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ interior refTriangle) :
    (i.val : ℝ) * (1 / (m : ℝ)) < squareTriMap m i j b ξ 0 ∧
      squareTriMap m i j b ξ 0 < ((i.val : ℝ) + 1) * (1 / (m : ℝ)) ∧
      (j.val : ℝ) * (1 / (m : ℝ)) < squareTriMap m i j b ξ 1 ∧
      squareTriMap m i j b ξ 1 < ((j.val : ℝ) + 1) * (1 / (m : ℝ)) := by
  have hh_pos : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.mpr (by exact_mod_cast hm)
  rw [interior_refTriangle_eq] at hξ; change 0 < ξ 0 ∧ 0 < ξ 1 ∧ ξ 0 + ξ 1 < 1 at hξ
  fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one]
  · obtain ⟨c0, c1⟩ := squareTriMap_zero_coords m i j ξ; rw [c0, c1]
    exact ⟨by nlinarith [hξ.1], by nlinarith [hξ.2.1, hξ.2.2],
      by nlinarith [hξ.2.1], by nlinarith [hξ.1, hξ.2.2]⟩
  · obtain ⟨c0, c1⟩ := squareTriMap_one_coords m i j ξ; rw [c0, c1]
    exact ⟨by nlinarith [hξ.2.1, hξ.2.2], by nlinarith [hξ.1],
      by nlinarith [hξ.1, hξ.2.2], by nlinarith [hξ.2.1]⟩

private lemma fin_eq_of_strict_cell_bounds {m : ℕ} {h : ℝ} (hh : 0 ≤ h) {a a' : Fin m} {t : ℝ}
    (ha_l : (a.val : ℝ) * h < t) (ha_u : t < ((a.val : ℝ) + 1) * h)
    (ha'_l : (a'.val : ℝ) * h ≤ t) (ha'_u : t ≤ ((a'.val : ℝ) + 1) * h) : a = a' := by
  have h1 : a.val < a'.val + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (ha_l.trans_le ha'_u) hh
  have h2 : a'.val < a.val + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (ha'_l.trans_lt ha_u) hh
  exact Fin.ext (by omega)

private lemma squareTriMap_interior_disjoint {m : ℕ} (hm : 1 ≤ m)
    {p p' : Fin m × Fin m × Fin 2} (hne : p ≠ p') :
    Disjoint (squareTriMap m p.1 p.2.1 p.2.2 '' interior refTriangle)
      (squareTriMap m p'.1 p'.2.1 p'.2.2 '' refTriangle) := by
  rcases p with ⟨i, j, b⟩; rcases p' with ⟨i', j', b'⟩
  rw [Set.disjoint_left]; rintro _ ⟨ξ, hξ_int, rfl⟩ ⟨η, hη, heq⟩
  change squareTriMap m i' j' b' η = squareTriMap m i j b ξ at heq
  have hh_pos : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.mpr (by exact_mod_cast hm)
  have hξ_s := squareTriMap_strict_bounds hm i j b hξ_int
  have hη_b := squareTriMap_cell_bounds hm i' j' b' hη; rw [heq] at hη_b
  have hi_eq := fin_eq_of_strict_cell_bounds hh_pos.le hξ_s.1 hξ_s.2.1 hη_b.1 hη_b.2.1
  have hj_eq := fin_eq_of_strict_cell_bounds hh_pos.le hξ_s.2.2.1 hξ_s.2.2.2 hη_b.2.2.1 hη_b.2.2.2
  subst hi_eq hj_eq; have hb_ne : b ≠ b' := fun hb ↦ hne (by subst hb; rfl)
  have hsum_eq : squareTriMap m i j b' η 0 + squareTriMap m i j b' η 1 =
      squareTriMap m i j b ξ 0 + squareTriMap m i j b ξ 1 := by rw [heq]
  rw [interior_refTriangle_eq] at hξ_int; change 0 < ξ 0 ∧ 0 < ξ 1 ∧ ξ 0 + ξ 1 < 1 at hξ_int
  rw [mem_refTriangle_iff] at hη
  fin_cases b <;> fin_cases b' <;> simp only [Fin.zero_eta, Fin.mk_one] at hb_ne hsum_eq
  · exact absurd rfl hb_ne
  · obtain ⟨c0, c1⟩ := squareTriMap_zero_coords m i j ξ
    obtain ⟨d0, d1⟩ := squareTriMap_one_coords m i j η
    rw [c0, c1, d0, d1] at hsum_eq; nlinarith [hξ_int.2.2, hη.2.2]
  · obtain ⟨c0, c1⟩ := squareTriMap_one_coords m i j ξ
    obtain ⟨d0, d1⟩ := squareTriMap_zero_coords m i j η
    rw [c0, c1, d0, d1] at hsum_eq; nlinarith [hξ_int.2.2, hη.2.2]
  · exact absurd rfl hb_ne

private lemma squareTriMap_collar_unitBounds {m : ℕ} (hm : 1 ≤ m) (i j : Fin m) (b : Fin 2)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ refInnerSquare) :
    squareTriMap m i j b ξ 0 ∈ Icc ((1 / 6) * (1 / (m : ℝ))) (1 - (1 / 6) * (1 / (m : ℝ))) ∧
      squareTriMap m i j b ξ 1 ∈ Icc ((1 / 6) * (1 / (m : ℝ))) (1 - (1 / 6) * (1 / (m : ℝ))) := by
  have hh_pos : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.mpr (by exact_mod_cast hm)
  have him := fin_succ_mul_inv_le_one hm i; have hjm := fin_succ_mul_inv_le_one hm j
  have hi0 : 0 ≤ (i.val : ℝ) * (1 / (m : ℝ)) := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
  have hj0 : 0 ≤ (j.val : ℝ) * (1 / (m : ℝ)) := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
  rw [mem_refInnerSquare_iff] at hξ; fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, mem_Icc]
  · obtain ⟨c0, c1⟩ := squareTriMap_zero_coords m i j ξ; rw [c0, c1]
    exact ⟨⟨by nlinarith [hξ.1.1], by nlinarith [hξ.1.2, him]⟩,
      ⟨by nlinarith [hξ.2.1], by nlinarith [hξ.2.2, hjm]⟩⟩
  · obtain ⟨c0, c1⟩ := squareTriMap_one_coords m i j ξ; rw [c0, c1]
    exact ⟨⟨by nlinarith [hξ.1.2, hi0], by nlinarith [hξ.1.1, him]⟩,
      ⟨by nlinarith [hξ.2.2, hj0], by nlinarith [hξ.2.1, hjm]⟩⟩

private lemma volume_image_squareTriMap {m : ℕ} (hm : 1 ≤ m) (i j : Fin m) (b : Fin 2)
    (A : Set (EuclideanSpace ℝ (Fin 2))) :
    volume (squareTriMap m i j b '' A) = ENNReal.ofReal ((1 / (m : ℝ)) ^ 2) * volume A := by
  let s : ℝ := squareTriSign b * (1 / (m : ℝ))
  have himg : squareTriMap m i j b '' A = (fun u ↦ squareTriBase m i j b + u) '' (s • A) := by
    ext u; simp only [squareTriMap, mem_image, mem_smul_set]
    exact ⟨fun ⟨ξ, hξ, h⟩ ↦ ⟨s • ξ, ⟨ξ, hξ, rfl⟩, h⟩, fun ⟨_, ⟨ξ, hξ, rfl⟩, h⟩ ↦ ⟨ξ, hξ, h⟩⟩
  have hs_abs : |s| = 1 / (m : ℝ) := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    dsimp [s]; rw [abs_mul, abs_squareTriSign, one_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
  rw [himg, image_add_left, measure_preimage_add, Measure.addHaar_smul,
    finrank_euclideanSpace, Fintype.card_fin, abs_pow, hs_abs]

private lemma continuous_squareTriMap (m : ℕ) (i j : Fin m) (b : Fin 2) :
    Continuous (squareTriMap m i j b) := by unfold squareTriMap; fun_prop

private lemma continuous_squareTriInv (m : ℕ) (i j : Fin m) (b : Fin 2) :
    Continuous (squareTriInv m i j b) := by unfold squareTriInv; fun_prop

/-- **Closed 3D polyhedral surface triangulation of `∂([0, 1]^3)`** into `12 * m ^ 2` congruent
right triangles (`m ≥ 1`), with `meshWidth = 1 / m`, `lipLower = lipUpper = 1`,
`jacobian = (1 / m) ^ 2`, `jacLower = jacUpper = 1`, `collarSep = 1 / 6`, `ahlforsUpper = 24`. -/
noncomputable def unitCubeSurfaceTriangulation (m : ℕ) (hm : 1 ≤ m) :
    SurfaceTriangulation (12 * m ^ 2) where
  meshWidth := 1 / (m : ℝ)
  meshWidth_pos := one_div_pos.mpr (by exact_mod_cast hm)
  chart k ξ :=
    let hcard : 6 * (m * (m * 2)) = 12 * m ^ 2 := (Nat.mul_assoc 6 m (m * 2)).symm.trans <|
      (Nat.mul_assoc (6 * m) m 2).symm.trans <| (Nat.mul_comm (6 * m * m) 2).trans <|
        (congrArg (2 * ·) (Nat.mul_assoc 6 m m)).trans <|
          (Nat.mul_assoc 2 6 (m * m)).symm.trans (congrArg (12 * ·) (sq m).symm)
    let q := (((Equiv.prodCongr (Equiv.refl (Fin 6))
      ((Equiv.prodCongr (Equiv.refl (Fin m)) finProdFinEquiv).trans finProdFinEquiv)).trans
      finProdFinEquiv).trans (finCongr hcard)).symm k
    let u : EuclideanSpace ℝ (Fin 2) :=
      (if q.2.2.2 = 0 then
        WithLp.toLp 2 ![(q.2.1.val : ℝ) * (1 / (m : ℝ)), (q.2.2.1.val : ℝ) * (1 / (m : ℝ))]
      else WithLp.toLp 2 ![((q.2.1.val : ℝ) + 1) * (1 / (m : ℝ)),
        ((q.2.2.1.val : ℝ) + 1) * (1 / (m : ℝ))]) +
        ((if q.2.2.2 = 0 then (1 : ℝ) else -1) * (1 / (m : ℝ))) • ξ
    (![fun v : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![0, v 0, v 1],
       fun v ↦ WithLp.toLp 2 ![1, v 0, v 1], fun v ↦ WithLp.toLp 2 ![v 0, 0, v 1],
       fun v ↦ WithLp.toLp 2 ![v 0, 1, v 1], fun v ↦ WithLp.toLp 2 ![v 0, v 1, 0],
       fun v ↦ WithLp.toLp 2 ![v 0, v 1, 1]] q.1) u
  continuous_chart k := by
    let q := (cubePatchEquiv m).symm k
    change Continuous fun ξ ↦ cubeFaceEmbed q.1 (squareTriMap m q.2.1 q.2.2.1 q.2.2.2 ξ)
    exact (continuous_cubeFaceEmbed q.1).comp (continuous_squareTriMap m q.2.1 q.2.2.1 q.2.2.2)
  jacobian _ _ := (1 / (m : ℝ)) ^ 2
  measurable_jacobian _ := measurable_const
  lipLower := 1
  lipUpper := 1
  lipLower_pos := zero_lt_one
  chart_biLipschitz k ξ _ η _ := by
    let q := (cubePatchEquiv m).symm k
    change 1 * (1 / (m : ℝ)) * ‖ξ - η‖ ≤ ‖cubeFaceEmbed q.1 (squareTriMap m q.2.1 q.2.2.1 q.2.2.2 ξ)
      - cubeFaceEmbed q.1 (squareTriMap m q.2.1 q.2.2.1 q.2.2.2 η)‖ ∧
      ‖cubeFaceEmbed q.1 (squareTriMap m q.2.1 q.2.2.1 q.2.2.2 ξ) -
        cubeFaceEmbed q.1 (squareTriMap m q.2.1 q.2.2.1 q.2.2.2 η)‖ ≤ 1 * (1 / (m : ℝ)) * ‖ξ - η‖
    rw [norm_cubeFaceEmbed_sub, norm_squareTriMap_sub hm, one_mul]; exact ⟨le_rfl, le_rfl⟩
  jacLower := 1
  jacUpper := 1
  jacLower_pos := zero_lt_one
  jacobian_bounds _ _ _ := by simp
  patch_interior_disjoint {k k'} hne := by
    let q := (cubePatchEquiv m).symm k; let q' := (cubePatchEquiv m).symm k'
    have hq_ne : q ≠ q' := fun h ↦ hne ((cubePatchEquiv m).symm.injective h)
    rw [Set.disjoint_left]; rintro _ ⟨ξ, hξ_int, rfl⟩ ⟨η, hη, heq⟩
    change cubeFaceEmbed q'.1 (squareTriMap m q'.2.1 q'.2.2.1 q'.2.2.2 η) =
      cubeFaceEmbed q.1 (squareTriMap m q.2.1 q.2.2.1 q.2.2.2 ξ) at heq
    by_cases hf : q.1 = q'.1
    · have hp_ne : q.2 ≠ q'.2 := fun hp ↦ hq_ne (Prod.ext hf hp)
      have hn := norm_cubeFaceEmbed_sub q.1
        (squareTriMap m q.2.1 q.2.2.1 q.2.2.2 ξ) (squareTriMap m q'.2.1 q'.2.2.1 q'.2.2.2 η)
      rw [← hf] at heq; rw [heq, sub_self, norm_zero] at hn
      exact Set.disjoint_left.mp (squareTriMap_interior_disjoint hm hp_ne)
        ⟨ξ, hξ_int, rfl⟩ ⟨η, hη, (sub_eq_zero.mp (norm_eq_zero.mp hn.symm)).symm⟩
    · let u := squareTriMap m q.2.1 q.2.2.1 q.2.2.2 ξ
      have hs := squareTriMap_strict_bounds hm q.2.1 q.2.2.1 q.2.2.2 hξ_int
      have hu_open : 0 < u 0 ∧ u 0 < 1 ∧ 0 < u 1 ∧ u 1 < 1 :=
        ⟨lt_of_le_of_lt (by positivity) hs.1, hs.2.1.trans_le (fin_succ_mul_inv_le_one hm q.2.1),
          lt_of_le_of_lt (by positivity) hs.2.2.1,
          hs.2.2.2.trans_le (fin_succ_mul_inv_le_one hm q.2.2.1)⟩
      let δ : ℝ := min (min (u 0) (1 - u 0)) (min (u 1) (1 - u 1))
      have hδ_pos : 0 < δ := lt_min (lt_min hu_open.1 (sub_pos.mpr hu_open.2.1))
        (lt_min hu_open.2.2.1 (sub_pos.mpr hu_open.2.2.2))
      have hδ_le : δ ≤ 1 / 2 := (min_le_left _ _).trans
        (by linarith [min_le_left (u 0) (1 - u 0), min_le_right (u 0) (1 - u 0)])
      have hd0_u : δ ≤ 1 - u 0 := (min_le_left _ _).trans (min_le_right _ _)
      have hd1_u : δ ≤ 1 - u 1 := (min_le_right _ _).trans (min_le_right _ _)
      have hge := dist_cubeFaceEmbed_ge_of_ne hf hδ_le
        ⟨(min_le_left _ _).trans (min_le_left _ _), by linarith⟩
        ⟨(min_le_right _ _).trans (min_le_left _ _), by linarith⟩
        (v := squareTriMap m q'.2.1 q'.2.2.1 q'.2.2.2 η)
      rw [heq, sub_self, norm_zero] at hge; linarith
  collarSep := 1 / 6
  collarSep_pos := by positivity
  collar_separation {k k'} hne ξ hξ η hη := by
    let q := (cubePatchEquiv m).symm k; let q' := (cubePatchEquiv m).symm k'
    have hq_ne : q ≠ q' := fun h ↦ hne ((cubePatchEquiv m).symm.injective h)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    change (1 / 6 : ℝ) * (1 / (m : ℝ)) ≤
      ‖cubeFaceEmbed q.1 (squareTriMap m q.2.1 q.2.2.1 q.2.2.2 ξ) -
        cubeFaceEmbed q'.1 (squareTriMap m q'.2.1 q'.2.2.1 q'.2.2.2 η)‖
    by_cases hf : q.1 = q'.1
    · have hp_ne : q.2 ≠ q'.2 := fun hp ↦ hq_ne (Prod.ext hf hp)
      rw [← hf, norm_cubeFaceEmbed_sub]
      let v := squareTriMap m q'.2.1 q'.2.2.1 q'.2.2.2 η
      let ζ := squareTriInv m q.2.1 q.2.2.1 q.2.2.2 v
      have hmap_ζ : squareTriMap m q.2.1 q.2.2.1 q.2.2.2 ζ = v := squareTriMap_rightInv hm _ _ _ v
      have hζ_not_int : ζ ∉ interior refTriangle := fun hζ_int ↦
        Set.disjoint_left.mp (squareTriMap_interior_disjoint hm hp_ne)
          ⟨ζ, hζ_int, hmap_ζ⟩ ⟨η, hη, rfl⟩
      have hdist := dist_ge_one_sixth_of_mem_refInnerSquare_of_notMem_interior hξ hζ_not_int
      change (1 / 6 : ℝ) * (1 / (m : ℝ)) ≤ ‖squareTriMap m q.2.1 q.2.2.1 q.2.2.2 ξ - v‖
      rw [← hmap_ζ, norm_squareTriMap_sub hm]
      linarith [mul_le_mul_of_nonneg_left hdist (one_div_nonneg.mpr hm_pos.le)]
    · have hub := squareTriMap_collar_unitBounds hm q.2.1 q.2.2.1 q.2.2.2 hξ
      have hm1 : (1 : ℝ) / m ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) hm_pos.le
      exact dist_cubeFaceEmbed_ge_of_ne hf (by linarith) hub.1 hub.2
  ahlforsUpper := 24
  ahlforsUpper_pos := by positivity
  ahlfors_upper x {r} hr := by
    classical
    rw [Measure.sum_apply _ Metric.isOpen_ball.measurableSet, tsum_fintype,
      ← (cubePatchEquiv m).sum_comp, Fintype.sum_prod_type]
    change ∑ f : Fin 6, ∑ p : Fin m × Fin m × Fin 2, trianglePatchMeasure
      (fun ξ ↦ let q := (cubePatchEquiv m).symm (cubePatchEquiv m (f, p))
        cubeFaceEmbed q.1 (squareTriMap m q.2.1 q.2.2.1 q.2.2.2 ξ))
      (fun _ ↦ (1 / (m : ℝ)) ^ 2) (Metric.ball x r) ≤ ENNReal.ofReal (24 * r ^ 2)
    simp only [Equiv.symm_apply_apply]
    have hface : ∀ f : Fin 6, (∑ p : Fin m × Fin m × Fin 2,
        trianglePatchMeasure (fun ξ ↦ cubeFaceEmbed f (squareTriMap m p.1 p.2.1 p.2.2 ξ))
          (fun _ ↦ (1 / (m : ℝ)) ^ 2) (Metric.ball x r)) ≤ ENNReal.ofReal (4 * r ^ 2) := fun f ↦ by
      let S : Set (EuclideanSpace ℝ (Fin 2)) := cubeFaceEmbed f ⁻¹' Metric.ball x r
      have hS_meas : MeasurableSet S :=
        (Metric.isOpen_ball.preimage (continuous_cubeFaceEmbed f)).measurableSet
      let U : Fin m × Fin m × Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
        fun p ↦ (squareTriMap m p.1 p.2.1 p.2.2 '' interior refTriangle) ∩ S
      have hterm : ∀ p : Fin m × Fin m × Fin 2,
          trianglePatchMeasure (fun ξ ↦ cubeFaceEmbed f (squareTriMap m p.1 p.2.1 p.2.2 ξ))
            (fun _ ↦ (1 / (m : ℝ)) ^ 2) (Metric.ball x r) = volume (U p) := fun p ↦ by
        have hsm_meas := (continuous_squareTriMap m p.1 p.2.1 p.2.2).measurable
        have hch_meas : Measurable (fun ξ ↦ cubeFaceEmbed f (squareTriMap m p.1 p.2.1 p.2.2 ξ)) :=
          (continuous_cubeFaceEmbed f).measurable.comp hsm_meas
        have hp_meas := hS_meas.preimage hsm_meas
        rw [trianglePatchMeasure_def, Measure.map_apply hch_meas Metric.isOpen_ball.measurableSet]
        change ((volume.restrict refTriangle).withDensity
          fun _ ↦ ENNReal.ofReal ((1 / (m : ℝ)) ^ 2))
          (squareTriMap m p.1 p.2.1 p.2.2 ⁻¹' S) = volume (U p)
        rw [withDensity_apply _ hp_meas, Measure.restrict_restrict hp_meas, setLIntegral_const]
        let P_pre : Set (EuclideanSpace ℝ (Fin 2)) := squareTriMap m p.1 p.2.1 p.2.2 ⁻¹' S
        have hvol_eq : volume (P_pre ∩ refTriangle) = volume (interior refTriangle ∩ P_pre) := by
          refine le_antisymm ?_ (measure_mono fun _ h ↦ ⟨h.2, interior_subset h.1⟩)
          refine (measure_mono (s := P_pre ∩ refTriangle) (t := (interior refTriangle ∩ P_pre) ∪
            (refTriangle \ interior refTriangle)) fun ξ h ↦
              if hi : ξ ∈ interior refTriangle then Or.inl ⟨hi, h.1⟩ else Or.inr ⟨h.2, hi⟩).trans
            ((measure_union_le _ _).trans ?_)
          rw [volume_refTriangle_diff_interior, add_zero]
        have himg_U : squareTriMap m p.1 p.2.1 p.2.2 '' (interior refTriangle ∩ P_pre) = U p := by
          ext u; simp only [U, P_pre, mem_image, mem_inter_iff, mem_preimage]
          exact ⟨fun ⟨ξ, ⟨hi, hs⟩, hmap⟩ ↦ ⟨⟨ξ, hi, hmap⟩, hmap ▸ hs⟩,
            fun ⟨⟨ξ, hi, hmap⟩, hs⟩ ↦ ⟨ξ, ⟨hi, hmap.symm ▸ hs⟩, hmap⟩⟩
        change ENNReal.ofReal ((1 / (m : ℝ)) ^ 2) * volume (P_pre ∩ refTriangle) = volume (U p)
        rw [hvol_eq, ← himg_U, volume_image_squareTriMap hm]
      have hU_meas : ∀ p : Fin m × Fin m × Fin 2, MeasurableSet (U p) := fun p ↦ by
        have himg_eq : squareTriMap m p.1 p.2.1 p.2.2 '' interior refTriangle =
            squareTriInv m p.1 p.2.1 p.2.2 ⁻¹' interior refTriangle := by
          ext u; simp only [mem_image, mem_preimage]
          exact ⟨fun ⟨ξ, hi, h⟩ ↦ h ▸ (squareTriMap_leftInv hm _ _ _ ξ).symm ▸ hi,
            fun hi ↦ ⟨_, hi, squareTriMap_rightInv hm _ _ _ u⟩⟩
        dsimp [U]; rw [himg_eq]
        exact (isOpen_interior.preimage
          (continuous_squareTriInv m p.1 p.2.1 p.2.2)).measurableSet.inter hS_meas
      have hU_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m × Fin m × Fin 2))) U :=
        fun p _ p' _ hne ↦ (squareTriMap_interior_disjoint hm hne).mono inter_subset_left
          (inter_subset_left.trans (image_mono interior_subset))
      have hS_rect : S ⊆ {u : EuclideanSpace ℝ (Fin 2) |
          u 0 ∈ Icc (x (cubeFaceTan0 f) - r) (x (cubeFaceTan0 f) + r) ∧
            u 1 ∈ Icc (x (cubeFaceTan1 f) - r) (x (cubeFaceTan1 f) + r)} := fun u hu ↦ by
        rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hu
        obtain ⟨ht0, ht1⟩ := cubeFaceEmbed_tan f u
        have h0 := abs_le.mp ((PiLp.norm_apply_le (cubeFaceEmbed f u - x)
          (cubeFaceTan0 f)).trans hu.le)
        have h1 := abs_le.mp ((PiLp.norm_apply_le (cubeFaceEmbed f u - x)
          (cubeFaceTan1 f)).trans hu.le)
        simp only [PiLp.sub_apply] at h0 h1; rw [ht0] at h0; rw [ht1] at h1
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      simp_rw [hterm]
      calc ∑ p : Fin m × Fin m × Fin 2, volume (U p)
          = volume (⋃ p ∈ (Finset.univ : Finset (Fin m × Fin m × Fin 2)), U p) :=
            (measure_biUnion_finset hU_disj fun p _ ↦ hU_meas p).symm
        _ ≤ volume {u : EuclideanSpace ℝ (Fin 2) |
              u 0 ∈ Icc (x (cubeFaceTan0 f) - r) (x (cubeFaceTan0 f) + r) ∧
                u 1 ∈ Icc (x (cubeFaceTan1 f) - r) (x (cubeFaceTan1 f) + r)} :=
            measure_mono ((iUnion₂_subset fun _ _ ↦ inter_subset_right).trans hS_rect)
        _ = ENNReal.ofReal (4 * r ^ 2) := by rw [volume_coordRect (by linarith)]; congr 1; ring
    calc ∑ f : Fin 6, ∑ p : Fin m × Fin m × Fin 2,
            trianglePatchMeasure (fun ξ ↦ cubeFaceEmbed f (squareTriMap m p.1 p.2.1 p.2.2 ξ))
              (fun _ ↦ (1 / (m : ℝ)) ^ 2) (Metric.ball x r)
        ≤ ∑ _f : Fin 6, ENNReal.ofReal (4 * r ^ 2) := Finset.sum_le_sum fun f _ ↦ hface f
      _ = ENNReal.ofReal (24 * r ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; push_cast; ring

private lemma chart_unitCubeSurfaceTriangulation_eq (m : ℕ) (hm : 1 ≤ m)
    (k : Fin (12 * m ^ 2)) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (unitCubeSurfaceTriangulation m hm).chart k ξ = let q := (cubePatchEquiv m).symm k
      cubeFaceEmbed q.1 (squareTriMap m q.2.1 q.2.2.1 q.2.2.2 ξ) := by
  unfold unitCubeSurfaceTriangulation; rfl

@[simp, grind =] theorem meshWidth_unitCubeSurfaceTriangulation (m : ℕ) (hm : 1 ≤ m) :
    (unitCubeSurfaceTriangulation m hm).meshWidth = 1 / (m : ℝ) := by
  simp [unitCubeSurfaceTriangulation]

@[simp, grind =] theorem jacobian_unitCubeSurfaceTriangulation (m : ℕ) (hm : 1 ≤ m)
    (k : Fin (12 * m ^ 2)) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (unitCubeSurfaceTriangulation m hm).jacobian k ξ = (1 / (m : ℝ)) ^ 2 := by
  simp [unitCubeSurfaceTriangulation]

@[simp, grind =] theorem lipLower_unitCubeSurfaceTriangulation (m : ℕ) (hm : 1 ≤ m) :
    (unitCubeSurfaceTriangulation m hm).lipLower = 1 := by simp [unitCubeSurfaceTriangulation]

@[simp, grind =] theorem lipUpper_unitCubeSurfaceTriangulation (m : ℕ) (hm : 1 ≤ m) :
    (unitCubeSurfaceTriangulation m hm).lipUpper = 1 := by simp [unitCubeSurfaceTriangulation]

@[simp, grind =] theorem jacLower_unitCubeSurfaceTriangulation (m : ℕ) (hm : 1 ≤ m) :
    (unitCubeSurfaceTriangulation m hm).jacLower = 1 := by simp [unitCubeSurfaceTriangulation]

@[simp, grind =] theorem jacUpper_unitCubeSurfaceTriangulation (m : ℕ) (hm : 1 ≤ m) :
    (unitCubeSurfaceTriangulation m hm).jacUpper = 1 := by simp [unitCubeSurfaceTriangulation]

@[simp, grind =] theorem collarSep_unitCubeSurfaceTriangulation (m : ℕ) (hm : 1 ≤ m) :
    (unitCubeSurfaceTriangulation m hm).collarSep = 1 / 6 := by simp [unitCubeSurfaceTriangulation]

@[simp, grind =] theorem ahlforsUpper_unitCubeSurfaceTriangulation (m : ℕ) (hm : 1 ≤ m) :
    (unitCubeSurfaceTriangulation m hm).ahlforsUpper = 24 := by simp [unitCubeSurfaceTriangulation]

/-- Total surface area of `unitCubeSurfaceTriangulation m hm` equals `6`. -/
@[simp, grind =]
theorem surfaceMeasure_real_univ_unitCubeSurfaceTriangulation (m : ℕ) (hm : 1 ≤ m) :
    (unitCubeSurfaceTriangulation m hm).surfaceMeasure.real univ = 6 := by
  let T := unitCubeSurfaceTriangulation m hm; have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hpatch : ∀ k : Fin (12 * m ^ 2),
      T.patchMeasure k univ = ENNReal.ofReal ((1 / (m : ℝ)) ^ 2 / 2) := fun k ↦ by
    rw [T.patchMeasure_apply k MeasurableSet.univ, preimage_univ, inter_univ]
    simp only [T, jacobian_unitCubeSurfaceTriangulation, setLIntegral_const, volume_refTriangle,
      ← ENNReal.ofReal_mul (show 0 ≤ (1 / (m : ℝ)) ^ 2 by positivity)]; congr 1; ring
  have hsurf : T.surfaceMeasure univ = ENNReal.ofReal 6 := by
    rw [T.surfaceMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp_rw [hpatch]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; push_cast; field_simp [hm_pos.ne']; ring
  rw [Measure.real, hsurf, ENNReal.toReal_ofReal (by positivity)]

private lemma cubeFaceEmbed_mem_Icc (f : Fin 6) {u : EuclideanSpace ℝ (Fin 2)}
    (hu0 : u 0 ∈ Icc (0 : ℝ) 1) (hu1 : u 1 ∈ Icc (0 : ℝ) 1) (c : Fin 3) :
    cubeFaceEmbed f u c ∈ Icc (0 : ℝ) 1 := by
  fin_cases f <;> fin_cases c <;> simp_all [cubeFaceEmbed]

private lemma exists_cubeFaceEmbed_eq {x : EuclideanSpace ℝ (Fin 3)}
    (hIcc : ∀ c : Fin 3, x c ∈ Icc (0 : ℝ) 1) (hex : ∃ c : Fin 3, x c = 0 ∨ x c = 1) :
    ∃ (f : Fin 6) (u : EuclideanSpace ℝ (Fin 2)),
      u 0 ∈ Icc (0 : ℝ) 1 ∧ u 1 ∈ Icc (0 : ℝ) 1 ∧ cubeFaceEmbed f u = x := by
  let p (f : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![x (cubeFaceTan0 f), x (cubeFaceTan1 f)]
  suffices ∃ f : Fin 6, cubeFaceEmbed f (p f) = x from
    let ⟨f, hf⟩ := this; ⟨f, p f, hIcc _, hIcc _, hf⟩
  rcases hex with ⟨c, hc⟩; fin_cases c <;> dsimp at hc <;> rcases hc with h | h <;>
    [refine ⟨0, ?_⟩; refine ⟨1, ?_⟩; refine ⟨2, ?_⟩; refine ⟨3, ?_⟩; refine ⟨4, ?_⟩;
      refine ⟨5, ?_⟩] <;>
    (ext d; fin_cases d <;> simp [cubeFaceEmbed, cubeFaceTan0, cubeFaceTan1, p, h])

/-- The union of the `12 * m ^ 2` closed triangle patches of `unitCubeSurfaceTriangulation m hm`
is the exact boundary `∂([0, 1]^3)` of the three-dimensional unit cube. -/
theorem iUnion_image_chart_unitCubeSurfaceTriangulation (m : ℕ) (hm : 1 ≤ m) :
    (⋃ k : Fin (12 * m ^ 2), (unitCubeSurfaceTriangulation m hm).chart k '' refTriangle) =
      {x : EuclideanSpace ℝ (Fin 3) |
        (∀ c : Fin 3, x c ∈ Icc (0 : ℝ) 1) ∧ ∃ c : Fin 3, x c = 0 ∨ x c = 1} := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨k, rfl⟩, ξ, hξ, rfl⟩; rw [chart_unitCubeSurfaceTriangulation_eq]; dsimp only
    rcases hq : (cubePatchEquiv m).symm k with ⟨f, i, j, b⟩
    have hbds := squareTriMap_cell_bounds hm i j b hξ
    have hu0 : squareTriMap m i j b ξ 0 ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans (by positivity) hbds.1, hbds.2.1.trans (fin_succ_mul_inv_le_one hm i)⟩
    have hu1 : squareTriMap m i j b ξ 1 ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans (by positivity) hbds.2.2.1, hbds.2.2.2.trans (fin_succ_mul_inv_le_one hm j)⟩
    exact ⟨cubeFaceEmbed_mem_Icc f hu0 hu1,
      ⟨cubeFaceAxis f, by fin_cases f <;> simp [cubeFaceEmbed, cubeFaceAxis]⟩⟩
  · rintro x ⟨hIcc, hex⟩; obtain ⟨f, u, hu0, hu1, hfu⟩ := exists_cubeFaceEmbed_eq hIcc hex
    have hcell : ∀ t ∈ Icc (0 : ℝ) 1, ∃ idx : Fin m,
        (idx.val : ℝ) * (1 / (m : ℝ)) ≤ t ∧ t ≤ ((idx.val : ℝ) + 1) * (1 / (m : ℝ)) := fun t ht ↦ by
      let k_nat : ℕ := min ⌊t * m⌋₊ (m - 1); refine ⟨⟨k_nat, by omega⟩, ?_, ?_⟩
      · have hk_le : (k_nat : ℝ) ≤ t * m :=
          (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (Nat.floor_le (mul_nonneg ht.1 hm_pos.le))
        exact (mul_le_mul_of_nonneg_right hk_le (by positivity)).trans_eq
          (by field_simp [hm_pos.ne'])
      · by_cases hlt : ⌊t * m⌋₊ ≤ m - 1
        · have hgt : t * m ≤ (k_nat : ℝ) + 1 := by
            dsimp [k_nat]; rw [Nat.min_eq_left hlt]; exact (Nat.lt_floor_add_one _).le
          exact (show t = (t * m) * (1 / (m : ℝ)) by field_simp [hm_pos.ne']).trans_le
            (mul_le_mul_of_nonneg_right hgt (by positivity))
        · have hk1 : (k_nat : ℝ) + 1 = m := by
            dsimp [k_nat]; rw [Nat.min_eq_right (by omega), Nat.cast_sub hm]; simp
          rw [hk1, mul_one_div_cancel hm_pos.ne']; exact ht.2
    obtain ⟨i, hi_l, hi_u⟩ := hcell (u 0) hu0; obtain ⟨j, hj_l, hj_u⟩ := hcell (u 1) hu1
    let α : ℝ := (u 0 - (i.val : ℝ) * (1 / (m : ℝ))) * m
    let β : ℝ := (u 1 - (j.val : ℝ) * (1 / (m : ℝ))) * m
    have hα0 : 0 ≤ α := mul_nonneg (sub_nonneg.mpr hi_l) hm_pos.le
    have hβ0 : 0 ≤ β := mul_nonneg (sub_nonneg.mpr hj_l) hm_pos.le
    have hα1 : α ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith) hm_pos.le).trans_eq
      (one_div_mul_cancel hm_pos.ne')
    have hβ1 : β ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith) hm_pos.le).trans_eq
      (one_div_mul_cancel hm_pos.ne')
    have hpatch (b : Fin 2) (ξ : EuclideanSpace ℝ (Fin 2)) (hξ : ξ ∈ refTriangle)
        (hmap : squareTriMap m i j b ξ = u) :
        x ∈ ⋃ k : Fin (12 * m ^ 2), (unitCubeSurfaceTriangulation m hm).chart k '' refTriangle := by
      refine mem_iUnion.mpr ⟨cubePatchEquiv m (f, i, j, b), ξ, hξ, ?_⟩
      rw [chart_unitCubeSurfaceTriangulation_eq]; dsimp only
      rw [(cubePatchEquiv m).symm_apply_apply, hmap, hfu]
    by_cases hsum : α + β ≤ 1
    · refine hpatch 0 (WithLp.toLp 2 ![α, β]) ⟨hα0, hβ0, hsum⟩ ?_
      ext d; fin_cases d <;>
        (simp [squareTriMap, squareTriBase, squareTriSign, α, β]; field_simp [hm_pos.ne']; ring)
    · push Not at hsum
      refine hpatch 1 (WithLp.toLp 2 ![1 - α, 1 - β])
        ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩ ?_
      ext d; fin_cases d <;>
        (simp [squareTriMap, squareTriBase, squareTriSign, α, β]; field_simp [hm_pos.ne']; ring)

end UnitCubeSurface
end BoundaryElement
end
