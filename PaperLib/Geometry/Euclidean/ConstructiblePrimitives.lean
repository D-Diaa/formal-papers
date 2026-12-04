module

public import PaperLib.Geometry.Euclidean.ConstructibleClosure

/-!
# Synthetic Primitives and Coordinate Transfer for Constructible Plane Geometry

Fundamental straightedge-and-compass geometric constructions and coordinate-transfer equivalences
for `EuclideanGeometry.constructibleClosure extra S` on `EuclideanSpace ℝ (Fin 2)`. All results
hold uniformly for any auxiliary closure operator
`extra : Set (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))` and rely solely on the
line-line, line-circle, and circle-circle closure rules established in
`PaperLib.Geometry.Euclidean.ConstructibleClosure`.

## Main declarations

* `EuclideanGeometry.neg_unitX_mem_constructibleClosure`,
  `EuclideanGeometry.unitY_mem_constructibleClosure`,
  `EuclideanGeometry.neg_unitY_mem_constructibleClosure`: construction of `(-1, 0)` and `(0, ±1)`
  from `0` and `(1, 0)`.
* `EuclideanGeometry.reflect_mem_constructibleClosure`,
  `EuclideanGeometry.midpoint_mem_constructibleClosure`,
  `EuclideanGeometry.exists_perp_mem_constructibleClosure`,
  `EuclideanGeometry.exists_parallel_mem_constructibleClosure`: point reflections, midpoints,
  perpendiculars, and parallels through constructible points.
* `EuclideanGeometry.xAxis_abs_mem_constructibleClosure_of_dist`,
  `EuclideanGeometry.xAxis_neg_mem_constructibleClosure`,
  `EuclideanGeometry.xAxis_iff_yAxis_mem_constructibleClosure`,
  `EuclideanGeometry.point_mem_constructibleClosure_iff_axes`,
  `EuclideanGeometry.isConstructibleNumber_iff_xAxis_mem`: coordinate transfer between distances,
  coordinate axes, planar points, and constructible real numbers.
-/

public section

open scoped Real InnerProductSpace

namespace EuclideanGeometry

/-! ### Private planar coordinate and affine-line helpers -/

private lemma fin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma fin2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_eq]; ring

private lemma fin2_dist_sq_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, fin2_norm_sq_eq]; simp

private lemma dist_eq_of_sq_eq {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (hsq : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = r ^ 2) : dist x y = r := by
  have hd : dist x y ^ 2 = r ^ 2 := by rw [fin2_dist_sq_eq, hsq]
  nlinarith [dist_nonneg (x := x) (y := y)]

private lemma mem_line_of_smul {p₁ p₂ x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : x = p₁ + t • (p₂ - p₁)) : x ∈ (affineSpan ℝ ({p₁, p₂} : Set _) : Set _) := by
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  exact ⟨t, by rw [AffineMap.lineMap_apply_module', hx]; abel⟩

private lemma mem_line_iff_exists_add_smul {p₁ p₂ x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (affineSpan ℝ ({p₁, p₂} : Set _) : Set _) ↔ ∃ t : ℝ, x = p₁ + t • (p₂ - p₁) := by
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t, by rw [AffineMap.lineMap_apply_module']; abel⟩
  · rintro ⟨t, rfl⟩; exact ⟨t, by rw [AffineMap.lineMap_apply_module']; abel⟩

private lemma affineSpan_pair_ne_of_planarCross_ne_zero {p₁ p₂ q₁ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hcross : planarCross (p₂ - p₁) (q₂ - q₁) ≠ 0) :
    affineSpan ℝ ({p₁, p₂} : Set _) ≠ affineSpan ℝ ({q₁, q₂} : Set _) := by
  intro heq
  have hq1 : q₁ ∈ (affineSpan ℝ ({p₁, p₂} : Set _) : Set _) := by
    rw [heq]; exact left_mem_affineSpan_pair ℝ q₁ q₂
  have hq2 : q₂ ∈ (affineSpan ℝ ({p₁, p₂} : Set _) : Set _) := by
    rw [heq]; exact right_mem_affineSpan_pair ℝ q₁ q₂
  obtain ⟨t₁, ht₁⟩ := mem_line_iff_exists_add_smul.mp hq1
  obtain ⟨t₂, ht₂⟩ := mem_line_iff_exists_add_smul.mp hq2
  have hsub : q₂ - q₁ = (t₂ - t₁) • (p₂ - p₁) := by rw [ht₁, ht₂, sub_smul]; abel
  rw [hsub, planarCross_smul_right, planarCross_self, mul_zero] at hcross
  exact hcross rfl

private lemma chord_unit_norm {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    ‖(dist a b)⁻¹ • (b - a)‖ = 1 := by
  have hd : 0 < dist a b := dist_pos.mpr hab
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm, dist_comm b a,
    inv_mul_cancel₀ hd.ne']

private lemma dist_smul_chord_unit {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    dist a b • ((dist a b)⁻¹ • (b - a)) = b - a := by
  rw [smul_smul, mul_inv_cancel₀ (dist_pos.mpr hab).ne', one_smul]

private lemma inner_sub_eq_zero_of_dist_eq {a b p q : EuclideanSpace ℝ (Fin 2)}
    (ha : dist q a = dist p a) (hb : dist q b = dist p b) :
    inner ℝ (q - p) (b - a) = 0 := by
  have hda : ‖q - a‖ ^ 2 = ‖p - a‖ ^ 2 := by rw [← dist_eq_norm, ← dist_eq_norm, ha]
  have hdb : ‖q - b‖ ^ 2 = ‖p - b‖ ^ 2 := by rw [← dist_eq_norm, ← dist_eq_norm, hb]
  have h1 : ‖q - b‖ ^ 2 = ‖q - a‖ ^ 2 - 2 * inner ℝ (q - a) (b - a) + ‖b - a‖ ^ 2 := by
    rw [show q - b = (q - a) - (b - a) by abel, norm_sub_sq_real]
  have h2 : ‖p - b‖ ^ 2 = ‖p - a‖ ^ 2 - 2 * inner ℝ (p - a) (b - a) + ‖b - a‖ ^ 2 := by
    rw [show p - b = (p - a) - (b - a) by abel, norm_sub_sq_real]
  rw [show q - p = (q - a) - (p - a) by abel, inner_sub_left]; linarith

private lemma dist_xAxis_zero (x : ℝ) :
    dist (WithLp.toLp 2 ![x, 0] : EuclideanSpace ℝ (Fin 2)) 0 = |x| := by
  apply dist_eq_of_sq_eq (abs_nonneg x); simp [sq_abs]

private lemma dist_yAxis_zero (y : ℝ) :
    dist (WithLp.toLp 2 ![0, y] : EuclideanSpace ℝ (Fin 2)) 0 = |y| := by
  apply dist_eq_of_sq_eq (abs_nonneg y); simp [sq_abs]

private lemma sphere_ne_of_center_ne {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hc : c₁ ≠ c₂) (hr₁ : 0 < r₁) :
    Metric.sphere c₁ r₁ ≠ Metric.sphere c₂ r₂ := by
  intro heq
  have hd : 0 < dist c₁ c₂ := dist_pos.mpr hc
  set u := (dist c₁ c₂)⁻¹ • (c₂ - c₁)
  have hu : ‖u‖ = 1 := chord_unit_norm hc
  have hpos : c₁ + r₁ • u ∈ Metric.sphere c₁ r₁ := by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr₁.le, hu, mul_one]
  have hneg : c₁ - r₁ • u ∈ Metric.sphere c₁ r₁ := by
    rw [Metric.mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hr₁.le, hu, mul_one]
  rw [heq, Metric.mem_sphere] at hpos hneg
  have hdu : c₂ - c₁ = dist c₁ c₂ • u := (dist_smul_chord_unit hc).symm
  have h1 : dist (c₁ + r₁ • u) c₂ = |r₁ - dist c₁ c₂| := by
    rw [dist_eq_norm,
      show c₁ + r₁ • u - c₂ = (r₁ - dist c₁ c₂) • u by rw [sub_smul, ← hdu]; abel,
      norm_smul, Real.norm_eq_abs, hu, mul_one]
  have h2 : dist (c₁ - r₁ • u) c₂ = r₁ + dist c₁ c₂ := by
    rw [dist_eq_norm,
      show c₁ - r₁ • u - c₂ = -(r₁ + dist c₁ c₂) • u by rw [neg_smul, add_smul, ← hdu]; abel,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), hu, mul_one]
  rw [h1] at hpos; rw [h2] at hneg
  have habs : |r₁ - dist c₁ c₂| = r₁ + dist c₁ c₂ := hpos.trans hneg.symm
  rcases le_or_gt 0 (r₁ - dist c₁ c₂) with hge | hlt
  · rw [abs_of_nonneg hge] at habs; linarith
  · rw [abs_of_neg hlt] at habs; linarith

/-! ### Section 1: Fundamental Straightedge-and-Compass Primitives -/

section GeometricPrimitives

variable {extra : Set (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))}
  {S : Set (EuclideanSpace ℝ (Fin 2))}

/-- Reflecting `(1, 0)` across `0` yields `(-1, 0) ∈ constructibleClosure extra S`. -/
theorem neg_unitX_mem_constructibleClosure
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ constructibleClosure extra S)
    (hx : unitX ∈ constructibleClosure extra S) :
    -unitX ∈ constructibleClosure extra S := by
  refine mem_constructibleClosure_of_inter_line_circle h0 hx h0 h0 hx
    unitX_ne_zero.symm unitX_ne_zero.symm (mem_line_of_smul (t := -1) (by simp)) ?_
  rw [dist_zero_unitX]
  apply dist_eq_of_sq_eq (by norm_num); simp

/-- Constructing the vertical unit vector `(0, 1)` from `0` and `(1, 0)` via equilateral circle
intersections around `(1, 0)` and `(-1, 0)` followed by intersection with the unit circle. -/
theorem unitY_mem_constructibleClosure
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ constructibleClosure extra S)
    (hx : unitX ∈ constructibleClosure extra S) :
    unitY ∈ constructibleClosure extra S := by
  have hnx : -unitX ∈ constructibleClosure extra S := neg_unitX_mem_constructibleClosure h0 hx
  have hneX : unitX ≠ -unitX := by
    intro h
    have hcoord : unitX 0 = (-unitX) 0 := congrArg (fun v ↦ v 0) h
    simp at hcoord
    norm_num at hcoord
  have hdistX : dist unitX (-unitX) = 2 := by
    apply dist_eq_of_sq_eq (by norm_num)
    simp
    norm_num
  set topPt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.sqrt 3]
  have htop_mem : topPt ∈ constructibleClosure extra S := by
    refine mem_constructibleClosure_of_inter_circle_circle hx hx hnx hnx hx hnx
      hneX hneX (sphere_ne_of_center_ne hneX (dist_pos.mpr hneX)) ?_ ?_
    · rw [hdistX]; apply dist_eq_of_sq_eq (by norm_num)
      simp [topPt]
      norm_num
    · rw [hdistX]; apply dist_eq_of_sq_eq (by norm_num)
      simp [topPt]
      norm_num
  have htop_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ topPt := by
    intro h
    have hcoord : (0 : EuclideanSpace ℝ (Fin 2)) 1 = topPt 1 := congrArg (fun v ↦ v 1) h
    simp [topPt] at hcoord
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  refine mem_constructibleClosure_of_inter_line_circle h0 htop_mem h0 h0 hx
    htop_ne unitX_ne_zero.symm ?_ (by rw [dist_zero_unitX, dist_unitY_zero])
  refine mem_line_of_smul (t := (Real.sqrt 3)⁻¹) ?_
  ext i; fin_cases i <;> simp [topPt]

/-- Constructing `(0, -1)` from `0` and `(1, 0)`. -/
theorem neg_unitY_mem_constructibleClosure
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ constructibleClosure extra S)
    (hx : unitX ∈ constructibleClosure extra S) :
    -unitY ∈ constructibleClosure extra S := by
  have hy : unitY ∈ constructibleClosure extra S := unitY_mem_constructibleClosure h0 hx
  refine mem_constructibleClosure_of_inter_line_circle h0 hy h0 h0 hx
    unitY_ne_zero.symm unitX_ne_zero.symm (mem_line_of_smul (t := -1) (by simp)) ?_
  rw [dist_zero_unitX]
  apply dist_eq_of_sq_eq (by norm_num); simp

/-- The reflection `2 • c - p` of a constructible point `p` across a constructible center `c` is
constructible. -/
theorem reflect_mem_constructibleClosure {p c : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ constructibleClosure extra S) (hc : c ∈ constructibleClosure extra S) :
    (2 : ℝ) • c - p ∈ constructibleClosure extra S := by
  by_cases hpc : p = c
  · subst hpc
    have heq : (2 : ℝ) • p - p = p := by module
    rwa [heq]
  · refine mem_constructibleClosure_of_inter_line_circle hc hp hc hp hc
      (Ne.symm hpc) hpc (mem_line_of_smul (t := -1) (by module)) ?_
    rw [dist_eq_norm, dist_eq_norm, show (2 : ℝ) • c - p - c = -(p - c) by module, norm_neg]

/-- The midpoint `(1 / 2) • (p + q)` of any two constructible points `p, q` is constructible. -/
theorem midpoint_mem_constructibleClosure {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ constructibleClosure extra S) (hq : q ∈ constructibleClosure extra S) :
    (1 / 2 : ℝ) • (p + q) ∈ constructibleClosure extra S := by
  by_cases hpq : p = q
  · subst hpq
    have heq : (1 / 2 : ℝ) • (p + p) = p := by module
    rwa [heq]
  · set d := dist p q
    have hd : 0 < d := dist_pos.mpr hpq
    set rPos := circleInterPos p q d d
    set rNeg := circleInterNeg p q d d
    have hlo : |d - d| ≤ dist p q := by simp [dist_nonneg]
    have hhi : dist p q ≤ d + d := by dsimp [d]; linarith
    have hsphere : Metric.sphere p (dist p q) ≠ Metric.sphere q (dist p q) :=
      sphere_ne_of_center_ne hpq hd
    have hrPos_mem : rPos ∈ constructibleClosure extra S :=
      mem_constructibleClosure_of_inter_circle_circle hp hp hq hq hp hq hpq hpq hsphere
        (dist_circleInterPos_left hpq hd.le hd.le hlo hhi)
        (dist_circleInterPos_right hpq hd.le hd.le hlo hhi)
    have hrNeg_mem : rNeg ∈ constructibleClosure extra S :=
      mem_constructibleClosure_of_inter_circle_circle hp hp hq hq hp hq hpq hpq hsphere
        (dist_circleInterNeg_left hpq hd.le hd.le hlo hhi)
        (dist_circleInterNeg_right hpq hd.le hd.le hlo hhi)
    have hdisc : d ^ 2 - ((d ^ 2 + d ^ 2 - d ^ 2) / (2 * d)) ^ 2 = (3 / 4 : ℝ) * d ^ 2 := by
      field_simp [hd.ne']; ring
    have hdisc_pos : 0 < d ^ 2 - ((d ^ 2 + d ^ 2 - d ^ 2) / (2 * d)) ^ 2 := by
      rw [hdisc]; positivity
    have hsqrt_pos : 0 < Real.sqrt (max 0 (d ^ 2 - ((d ^ 2 + d ^ 2 - d ^ 2) / (2 * d)) ^ 2)) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le hdisc_pos (le_max_right _ _))
    have hcross_pos : 0 < planarCross (q - p) (rPos - p) := by
      rw [planarCross_circleInterPos hpq]; exact mul_pos hd hsqrt_pos
    have hcross_neg : planarCross (q - p) (rNeg - p) < 0 := by
      rw [planarCross_circleInterNeg hpq]; exact neg_lt_zero.mpr (mul_pos hd hsqrt_pos)
    have hcross_sub : planarCross (q - p) (rNeg - rPos) ≠ 0 := by
      rw [show rNeg - rPos = (rNeg - p) - (rPos - p) by abel, planarCross_sub_right]; linarith
    have hr_ne : rPos ≠ rNeg := fun h ↦ by
      rw [h, sub_self, planarCross_zero_right] at hcross_sub; exact hcross_sub rfl
    have hline_ne : affineSpan ℝ ({p, q} : Set _) ≠ affineSpan ℝ ({rPos, rNeg} : Set _) :=
      affineSpan_pair_ne_of_planarCross_ne_zero hcross_sub
    have hsum_r : rPos + rNeg = p + q := by
      rw [show rPos = circleInterPos p q d d from rfl, show rNeg = circleInterNeg p q d d from rfl,
        circleInterPos_def, circleInterNeg_def]
      have ha : (d ^ 2 + d ^ 2 - d ^ 2) / (2 * d) = d / 2 := by field_simp [hd.ne']; ring
      have hdu : (d / 2) • (d⁻¹ • (q - p)) = (1 / 2 : ℝ) • (q - p) := by
        rw [smul_smul]; congr 1; field_simp [hd.ne']
      rw [show dist p q = d from rfl, ha, hdu]; module
    refine mem_constructibleClosure_of_inter_line_line hp hq hrPos_mem hrNeg_mem
      hpq hr_ne hline_ne (mem_line_of_smul (t := 1 / 2) (by module)) ?_
    refine mem_line_of_smul (t := 1 / 2) ?_
    rw [show (1 / 2 : ℝ) • (p + q) = (1 / 2 : ℝ) • (rPos + rNeg) by rw [hsum_r]]; module

private lemma exists_perp_on_line {p a b : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ constructibleClosure extra S) (ha : a ∈ constructibleClosure extra S)
    (hb : b ∈ constructibleClosure extra S) (hab : a ≠ b)
    (hline : p ∈ (affineSpan ℝ ({a, b} : Set _) : Set _)) :
    ∃ q ∈ constructibleClosure extra S, q ≠ p ∧ inner ℝ (q - p) (b - a) = 0 := by
  have hd_ab : 0 < dist a b := dist_pos.mpr hab
  obtain ⟨t₀, ht₀⟩ := mem_line_iff_exists_add_smul.mp hline
  set p₁ := p + (b - a)
  set p₂ := p - (b - a)
  have hp₁_line : p₁ ∈ (affineSpan ℝ ({a, b} : Set _) : Set _) := by
    refine mem_line_of_smul (t := t₀ + 1) ?_
    rw [show p₁ = p + (b - a) from rfl, ht₀]; module
  have hp₂_line : p₂ ∈ (affineSpan ℝ ({a, b} : Set _) : Set _) := by
    refine mem_line_of_smul (t := t₀ - 1) ?_
    rw [show p₂ = p - (b - a) from rfl, ht₀]; module
  have hp₁_dist : dist p₁ p = dist a b := by
    rw [dist_eq_norm, show p₁ - p = b - a by dsimp [p₁]; abel, ← dist_eq_norm, dist_comm]
  have hp₂_dist : dist p₂ p = dist a b := by
    rw [dist_eq_norm, show p₂ - p = -(b - a) by dsimp [p₂]; abel, norm_neg,
      ← dist_eq_norm, dist_comm]
  have hp₁_mem : p₁ ∈ constructibleClosure extra S :=
    mem_constructibleClosure_of_inter_line_circle ha hb hp ha hb hab hab hp₁_line hp₁_dist
  have hp₂_mem : p₂ ∈ constructibleClosure extra S :=
    mem_constructibleClosure_of_inter_line_circle ha hb hp ha hb hab hab hp₂_line hp₂_dist
  have hdp₁₂ : dist p₁ p₂ = 2 * dist a b := by
    rw [dist_eq_norm, show p₁ - p₂ = (2 : ℝ) • (b - a) by dsimp [p₁, p₂]; module, norm_smul,
      Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, dist_comm]
  have hp₁₂_ne : p₁ ≠ p₂ := fun heq ↦ by rw [heq, dist_self] at hdp₁₂; linarith
  set q := circleInterPos p₁ p₂ (dist p₁ p₂) (dist p₁ p₂)
  have hlo : |dist p₁ p₂ - dist p₁ p₂| ≤ dist p₁ p₂ := by simp [dist_nonneg]
  have hhi : dist p₁ p₂ ≤ dist p₁ p₂ + dist p₁ p₂ := by linarith [dist_nonneg (x := p₁) (y := p₂)]
  have hq_d1 : dist q p₁ = dist p₁ p₂ :=
    dist_circleInterPos_left hp₁₂_ne dist_nonneg dist_nonneg hlo hhi
  have hq_d2 : dist q p₂ = dist p₁ p₂ :=
    dist_circleInterPos_right hp₁₂_ne dist_nonneg dist_nonneg hlo hhi
  have hq_mem : q ∈ constructibleClosure extra S :=
    mem_constructibleClosure_of_inter_circle_circle hp₁_mem hp₁_mem hp₂_mem hp₂_mem
      hp₁_mem hp₂_mem hp₁₂_ne hp₁₂_ne (sphere_ne_of_center_ne hp₁₂_ne (dist_pos.mpr hp₁₂_ne))
      hq_d1 hq_d2
  have hq_ne : q ≠ p := fun heq ↦ by rw [heq, dist_comm, hp₁_dist, hdp₁₂] at hq_d1; linarith
  have hinner : inner ℝ (q - p) (b - a) = 0 := by
    have hnorm_eq : ‖q - p₁‖ ^ 2 = ‖q - p₂‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, hq_d1, hq_d2]
    have h1 : q - p₁ = (q - p) - (b - a) := by dsimp [p₁]; abel
    have h2 : q - p₂ = (q - p) + (b - a) := by dsimp [p₂]; abel
    rw [h1, h2, norm_sub_sq_real, norm_add_sq_real] at hnorm_eq; linarith
  exact ⟨q, hq_mem, hq_ne, hinner⟩

private lemma exists_perp_off_line {p a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ constructibleClosure extra S) (hb : b ∈ constructibleClosure extra S)
    (hp : p ∈ constructibleClosure extra S) (hab : a ≠ b)
    (hline : p ∉ (affineSpan ℝ ({a, b} : Set _) : Set _)) :
    ∃ q ∈ constructibleClosure extra S, q ≠ p ∧ inner ℝ (q - p) (b - a) = 0 := by
  have hd_ab : 0 < dist a b := dist_pos.mpr hab
  have hpa : p ≠ a := fun h ↦ hline (h ▸ left_mem_affineSpan_pair ℝ a b)
  have hpb : p ≠ b := fun h ↦ hline (h ▸ right_mem_affineSpan_pair ℝ a b)
  have hpa_pos : 0 < dist p a := dist_pos.mpr hpa
  have hpb_pos : 0 < dist p b := dist_pos.mpr hpb
  have hcross_ne : planarCross (b - a) (p - a) ≠ 0 := by
    intro hzero
    apply hline
    set u := (dist a b)⁻¹ • (b - a)
    have hrot : inner ℝ (p - a) (rot90 u) = 0 := by
      rw [(dist_smul_chord_unit hab).symm, planarCross_smul_left, planarCross_eq_inner_rot90,
        real_inner_comm] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left hd_ab.ne'
    have hdecomp := eq_inner_smul_add_rot90_of_norm_eq_one (chord_unit_norm hab) (p - a)
    rw [hrot, zero_smul, add_zero] at hdecomp
    refine mem_line_of_smul (t := inner ℝ (p - a) u * (dist a b)⁻¹) ?_
    conv_lhs => rw [show p = a + (p - a) by abel, hdecomp]
    congr 1
    change inner ℝ (p - a) u • ((dist a b)⁻¹ • (b - a)) =
      (inner ℝ (p - a) u * (dist a b)⁻¹) • (b - a)
    rw [smul_smul]
  have hlo : |dist p a - dist p b| ≤ dist a b := by
    simpa [dist_comm] using abs_dist_sub_le a b p
  have hhi : dist a b ≤ dist p a + dist p b := by
    simpa [dist_comm] using dist_triangle a p b
  have hsphere : Metric.sphere a (dist p a) ≠ Metric.sphere b (dist p b) :=
    sphere_ne_of_center_ne hab hpa_pos
  rcases lt_or_gt_of_ne hcross_ne with hlt | hgt
  · set q := circleInterPos a b (dist p a) (dist p b)
    have hda : dist q a = dist p a := dist_circleInterPos_left hab hpa_pos.le hpb_pos.le hlo hhi
    have hdb : dist q b = dist p b := dist_circleInterPos_right hab hpa_pos.le hpb_pos.le hlo hhi
    have hq_mem : q ∈ constructibleClosure extra S :=
      mem_constructibleClosure_of_inter_circle_circle ha hp ha hb hp hb hpa hpb hsphere hda hdb
    have hq_ne : q ≠ p := fun heq ↦ by
      have hnonneg := planarCross_circleInterPos_nonneg hab (dist p a) (dist p b)
      change 0 ≤ planarCross (b - a) (q - a) at hnonneg; rw [heq] at hnonneg; linarith
    exact ⟨q, hq_mem, hq_ne, inner_sub_eq_zero_of_dist_eq hda hdb⟩
  · set q := circleInterNeg a b (dist p a) (dist p b)
    have hda : dist q a = dist p a := dist_circleInterNeg_left hab hpa_pos.le hpb_pos.le hlo hhi
    have hdb : dist q b = dist p b := dist_circleInterNeg_right hab hpa_pos.le hpb_pos.le hlo hhi
    have hq_mem : q ∈ constructibleClosure extra S :=
      mem_constructibleClosure_of_inter_circle_circle ha hp ha hb hp hb hpa hpb hsphere hda hdb
    have hq_ne : q ≠ p := fun heq ↦ by
      have hnonpos := planarCross_circleInterNeg_nonpos hab (dist p a) (dist p b)
      change planarCross (b - a) (q - a) ≤ 0 at hnonpos; rw [heq] at hnonpos; linarith
    exact ⟨q, hq_mem, hq_ne, inner_sub_eq_zero_of_dist_eq hda hdb⟩

/-- Given constructible points `p, a, b` with `a ≠ b`, there exists a constructible point `q ≠ p`
such that `q - p` is perpendicular to `b - a`. -/
theorem exists_perp_mem_constructibleClosure {p a b : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ constructibleClosure extra S) (ha : a ∈ constructibleClosure extra S)
    (hb : b ∈ constructibleClosure extra S) (hab : a ≠ b) :
    ∃ q ∈ constructibleClosure extra S, q ≠ p ∧ inner ℝ (q - p) (b - a) = 0 := by
  by_cases hline : p ∈ (affineSpan ℝ ({a, b} : Set _) : Set _)
  · exact exists_perp_on_line hp ha hb hab hline
  · exact exists_perp_off_line ha hb hp hab hline

/-- Given constructible points `p, a, b` with `a ≠ b`, there exists a constructible point `q ≠ p`
such that `q - p` is a nonzero scalar multiple of `b - a`. -/
theorem exists_parallel_mem_constructibleClosure {p a b : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ constructibleClosure extra S) (ha : a ∈ constructibleClosure extra S)
    (hb : b ∈ constructibleClosure extra S) (hab : a ≠ b) :
    ∃ q ∈ constructibleClosure extra S, q ≠ p ∧ ∃ t : ℝ, t ≠ 0 ∧ q - p = t • (b - a) := by
  obtain ⟨r, hr_mem, hr_ne, hr_perp⟩ := exists_perp_mem_constructibleClosure hp ha hb hab
  obtain ⟨q, hq_mem, hq_ne, hq_perp⟩ := exists_perp_mem_constructibleClosure hp hp hr_mem hr_ne.symm
  refine ⟨q, hq_mem, hq_ne, ?_⟩
  have hd_ab : 0 < dist a b := dist_pos.mpr hab
  set u := (dist a b)⁻¹ • (b - a)
  have hr_u : inner ℝ (r - p) u = 0 := by
    rw [(dist_smul_chord_unit hab).symm, real_inner_smul_right] at hr_perp
    exact (mul_eq_zero.mp hr_perp).resolve_left hd_ab.ne'
  have hr_decomp := eq_inner_smul_add_rot90_of_norm_eq_one (chord_unit_norm hab) (r - p)
  rw [hr_u, zero_smul, zero_add] at hr_decomp
  have hr_rot_ne : inner ℝ (r - p) (rot90 u) ≠ 0 := fun hzero ↦ by
    rw [hzero, zero_smul] at hr_decomp; exact hr_ne (sub_eq_zero.mp hr_decomp)
  have hq_rot : inner ℝ (q - p) (rot90 u) = 0 := by
    rw [hr_decomp, real_inner_smul_right] at hq_perp
    exact (mul_eq_zero.mp hq_perp).resolve_left hr_rot_ne
  have hq_decomp := eq_inner_smul_add_rot90_of_norm_eq_one (chord_unit_norm hab) (q - p)
  rw [hq_rot, zero_smul, add_zero] at hq_decomp
  have ht_ne : inner ℝ (q - p) u * (dist a b)⁻¹ ≠ 0 := fun hzero ↦ by
    have hqu : inner ℝ (q - p) u = 0 :=
      (mul_eq_zero.mp hzero).resolve_right (inv_ne_zero hd_ab.ne')
    rw [hqu, zero_smul] at hq_decomp; exact hq_ne (sub_eq_zero.mp hq_decomp)
  refine ⟨inner ℝ (q - p) u * (dist a b)⁻¹, ht_ne, ?_⟩
  conv_lhs => rw [hq_decomp]
  change inner ℝ (q - p) u • ((dist a b)⁻¹ • (b - a)) =
    (inner ℝ (q - p) u * (dist a b)⁻¹) • (b - a)
  rw [smul_smul]

end GeometricPrimitives

/-! ### Section 2: Axes, Coordinates, and Constructible Numbers -/

section Coordinates

variable {extra : Set (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))}
  {S : Set (EuclideanSpace ℝ (Fin 2))}

/-- Transferring any distance `dist p q` between constructible points onto the positive `x`-axis
point `(dist p q, 0)`. -/
theorem xAxis_abs_mem_constructibleClosure_of_dist {p q : EuclideanSpace ℝ (Fin 2)}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ constructibleClosure extra S)
    (hx : unitX ∈ constructibleClosure extra S)
    (hp : p ∈ constructibleClosure extra S) (hq : q ∈ constructibleClosure extra S) :
    WithLp.toLp 2 ![dist p q, 0] ∈ constructibleClosure extra S := by
  by_cases hpq : p = q
  · subst hpq
    have hzero : (WithLp.toLp 2 ![dist p p, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext i; fin_cases i <;> simp
    rwa [hzero]
  · refine mem_constructibleClosure_of_inter_line_circle h0 hx h0 hp hq unitX_ne_zero.symm hpq ?_ ?_
    · refine mem_line_of_smul (t := dist p q) ?_
      ext i; fin_cases i <;> simp
    · apply dist_eq_of_sq_eq dist_nonneg; simp

/-- Reflection along the `x`-axis: if `(x, 0)` is constructible then `(-x, 0)` is constructible. -/
theorem xAxis_neg_mem_constructibleClosure {x : ℝ}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ constructibleClosure extra S)
    (hx : unitX ∈ constructibleClosure extra S)
    (hpx : WithLp.toLp 2 ![x, 0] ∈ constructibleClosure extra S) :
    WithLp.toLp 2 ![-x, 0] ∈ constructibleClosure extra S := by
  by_cases hx0 : x = 0
  · subst hx0; simpa using hpx
  · have hp_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![x, 0] := fun h ↦ by
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp at hcoord; exact hx0 hcoord.symm
    refine mem_constructibleClosure_of_inter_line_circle h0 hx h0 h0 hpx
      unitX_ne_zero.symm hp_ne ?_ (by rw [dist_xAxis_zero, dist_comm, dist_xAxis_zero, abs_neg])
    refine mem_line_of_smul (t := -x) ?_
    ext i; fin_cases i <;> simp

/-- Transferring a coordinate between the `x`-axis and the `y`-axis: `(x, 0)` is constructible
if and only if `(0, x)` is constructible. -/
theorem xAxis_iff_yAxis_mem_constructibleClosure {x : ℝ}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ constructibleClosure extra S)
    (hx : unitX ∈ constructibleClosure extra S) :
    WithLp.toLp 2 ![x, 0] ∈ constructibleClosure extra S ↔
      WithLp.toLp 2 ![0, x] ∈ constructibleClosure extra S := by
  have hy : unitY ∈ constructibleClosure extra S := unitY_mem_constructibleClosure h0 hx
  constructor
  · intro hpx
    by_cases hx0 : x = 0
    · subst hx0
      have heq : (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
        ext i; fin_cases i <;> simp
      rwa [heq]
    · have hp_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![x, 0] := fun h ↦ by
        have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
        simp at hcoord; exact hx0 hcoord.symm
      refine mem_constructibleClosure_of_inter_line_circle h0 hy h0 h0 hpx
        unitY_ne_zero.symm hp_ne ?_ (by rw [dist_yAxis_zero, dist_comm, dist_xAxis_zero])
      refine mem_line_of_smul (t := x) ?_
      ext i; fin_cases i <;> simp
  · intro hpy
    by_cases hx0 : x = 0
    · subst hx0
      have heq : (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
        ext i; fin_cases i <;> simp
      rwa [heq]
    · have hp_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![0, x] := fun h ↦ by
        have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
        simp at hcoord; exact hx0 hcoord.symm
      refine mem_constructibleClosure_of_inter_line_circle h0 hx h0 h0 hpy
        unitX_ne_zero.symm hp_ne ?_ (by rw [dist_xAxis_zero, dist_comm, dist_yAxis_zero])
      refine mem_line_of_smul (t := x) ?_
      ext i; fin_cases i <;> simp

/-- A planar point `(x, y)` lies in `constructibleClosure extra S` if and only if both of its
coordinate projections `(x, 0)` and `(0, y)` do. -/
theorem point_mem_constructibleClosure_iff_axes {x y : ℝ}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ constructibleClosure extra S)
    (hx : unitX ∈ constructibleClosure extra S) :
    WithLp.toLp 2 ![x, y] ∈ constructibleClosure extra S ↔
      WithLp.toLp 2 ![x, 0] ∈ constructibleClosure extra S ∧
        WithLp.toLp 2 ![0, y] ∈ constructibleClosure extra S := by
  have hy : unitY ∈ constructibleClosure extra S := unitY_mem_constructibleClosure h0 hx
  set pt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
  set px : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]
  set py : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, y]
  constructor
  · intro hpt
    constructor
    · by_cases hy0 : y = 0
      · have heq : px = pt := by ext i; fin_cases i <;> simp [px, pt, hy0]
        rwa [heq]
      · obtain ⟨q, hq_mem, hq_ne, hq_perp⟩ :=
          exists_perp_mem_constructibleClosure hpt h0 hx unitX_ne_zero.symm
        have hq0 : q 0 = x := by rw [fin2_inner_eq] at hq_perp; simp [pt] at hq_perp; linarith
        have hq1_ne : q 1 ≠ y := fun heq ↦ hq_ne (by ext i; fin_cases i <;> simp [pt, hq0, heq])
        have hcross : planarCross (unitX - 0) (q - pt) ≠ 0 := by
          have hval : planarCross (unitX - 0) (q - pt) = q 1 - y := by
            rw [planarCross_def]; simp [pt]
          rw [hval]; exact sub_ne_zero.mpr hq1_ne
        refine mem_constructibleClosure_of_inter_line_line h0 hx hpt hq_mem
          unitX_ne_zero.symm hq_ne.symm (affineSpan_pair_ne_of_planarCross_ne_zero hcross) ?_ ?_
        · refine mem_line_of_smul (t := x) ?_
          ext i; fin_cases i <;> simp [px]
        · refine mem_line_of_smul (t := -y / (q 1 - y)) ?_
          ext i; fin_cases i
          · simp [px, pt, hq0]
          · have hsub_ne : q 1 - y ≠ 0 := sub_ne_zero.mpr hq1_ne
            simp [px, pt]
            field_simp [hsub_ne]; ring
    · by_cases hx0 : x = 0
      · have heq : py = pt := by ext i; fin_cases i <;> simp [py, pt, hx0]
        rwa [heq]
      · obtain ⟨q, hq_mem, hq_ne, hq_perp⟩ :=
          exists_perp_mem_constructibleClosure hpt h0 hy unitY_ne_zero.symm
        have hq1 : q 1 = y := by rw [fin2_inner_eq] at hq_perp; simp [pt] at hq_perp; linarith
        have hq0_ne : q 0 ≠ x := fun heq ↦ hq_ne (by ext i; fin_cases i <;> simp [pt, heq, hq1])
        have hcross : planarCross (unitY - 0) (q - pt) ≠ 0 := by
          have hval : planarCross (unitY - 0) (q - pt) = -(q 0 - x) := by
            rw [planarCross_def]; simp [pt]
          rw [hval]; exact neg_ne_zero.mpr (sub_ne_zero.mpr hq0_ne)
        refine mem_constructibleClosure_of_inter_line_line h0 hy hpt hq_mem
          unitY_ne_zero.symm hq_ne.symm (affineSpan_pair_ne_of_planarCross_ne_zero hcross) ?_ ?_
        · refine mem_line_of_smul (t := y) ?_
          ext i; fin_cases i <;> simp [py]
        · refine mem_line_of_smul (t := -x / (q 0 - x)) ?_
          ext i; fin_cases i
          · have hsub_ne : q 0 - x ≠ 0 := sub_ne_zero.mpr hq0_ne
            simp [py, pt]
            field_simp [hsub_ne]; ring
          · simp [py, pt, hq1]
  · rintro ⟨hpx, hpy⟩
    obtain ⟨qx, hqx_mem, hqx_ne, hqx_perp⟩ :=
      exists_perp_mem_constructibleClosure hpx h0 hx unitX_ne_zero.symm
    obtain ⟨qy, hqy_mem, hqy_ne, hqy_perp⟩ :=
      exists_perp_mem_constructibleClosure hpy h0 hy unitY_ne_zero.symm
    have hqx0 : qx 0 = x := by rw [fin2_inner_eq] at hqx_perp; simp [px] at hqx_perp; linarith
    have hqx1_ne : qx 1 ≠ 0 := fun heq ↦ hqx_ne (by ext i; fin_cases i <;> simp [px, hqx0, heq])
    have hqy1 : qy 1 = y := by rw [fin2_inner_eq] at hqy_perp; simp [py] at hqy_perp; linarith
    have hqy0_ne : qy 0 ≠ 0 := fun heq ↦ hqy_ne (by ext i; fin_cases i <;> simp [py, heq, hqy1])
    have hcross : planarCross (qx - px) (qy - py) ≠ 0 := by
      have hval : planarCross (qx - px) (qy - py) = -(qx 1 * qy 0) := by
        rw [planarCross_def]; simp [px, py, hqx0, hqy1]
      rw [hval]; exact neg_ne_zero.mpr (mul_ne_zero hqx1_ne hqy0_ne)
    refine mem_constructibleClosure_of_inter_line_line hpx hqx_mem hpy hqy_mem
      hqx_ne.symm hqy_ne.symm (affineSpan_pair_ne_of_planarCross_ne_zero hcross) ?_ ?_
    · refine mem_line_of_smul (t := y / qx 1) ?_
      ext i; fin_cases i
      · simp [pt, px, hqx0]
      · simp [pt, px, div_mul_cancel₀ _ hqx1_ne]
    · refine mem_line_of_smul (t := x / qy 0) ?_
      ext i; fin_cases i
      · simp [pt, py, div_mul_cancel₀ _ hqy0_ne]
      · simp [pt, py, hqy1]

/-- A real number `r` is constructible if and only if the point `(r, 0)` belongs to
`constructibleClosure extra S` (assuming `0, (1, 0) ∈ constructibleClosure extra S`). -/
theorem isConstructibleNumber_iff_xAxis_mem {r : ℝ}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ constructibleClosure extra S)
    (hx : unitX ∈ constructibleClosure extra S) :
    IsConstructibleNumber extra S r ↔
      WithLp.toLp 2 ![r, 0] ∈ constructibleClosure extra S := by
  rw [isConstructibleNumber_iff]
  constructor
  · rintro ⟨p, hp, q, hq, hr⟩
    have habs : WithLp.toLp 2 ![|r|, 0] ∈ constructibleClosure extra S :=
      hr ▸ xAxis_abs_mem_constructibleClosure_of_dist h0 hx hp hq
    rcases le_or_gt 0 r with hnonneg | hneg
    · rwa [abs_of_nonneg hnonneg] at habs
    · rw [abs_of_neg hneg] at habs
      simpa using xAxis_neg_mem_constructibleClosure h0 hx habs
  · intro hpr
    exact ⟨0, h0, WithLp.toLp 2 ![r, 0], hpr, by rw [dist_comm, dist_xAxis_zero]⟩

end Coordinates

end EuclideanGeometry
