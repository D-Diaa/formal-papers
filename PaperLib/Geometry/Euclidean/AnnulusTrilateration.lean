module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Planar Circle-Circle Intersection, 3-Anchor Trilateration, and Quantitative Annulus Geometry

Exact and quantitative planar Euclidean trilateration and square corner-angle geometry on
`EuclideanSpace ℝ (Fin 2)`:

* **Planar cross product and quarter-turn frame**: `planarCross`, `rot90`, Lagrange's identity,
  and orthonormal frame decomposition.
* **Half-plane circle-circle intersection**: `circleInterPos`, `circleInterNeg`, exact radii,
  chord orientation, and half-plane uniqueness.
* **Exact 3-anchor non-collinear trilateration**: equivalence of `planarCross (p₂ - p₁) (p₃ - p₁)
  ≠ 0`, `AffineIndependent ℝ ![p₁, p₂, p₃]`, and `¬ Collinear ℝ {p₁, p₂, p₃}`, closed-form
  `trilaterateThreeAnchors`, exact recovery, uniqueness, and nontrivial witnesses.
* **Quantitative two-annulus ("squarelike rhombus") intersection bound**: non-asymptotic bound
  `dist x y ≤ 2 * h + 18 * h ^ 2 / Rmin` for `0 ≤ h`, `20 * h ≤ Rmin ≤ R₁, R₂`, angle in
  `[π / 3, 2 * π / 3]` (at `y` or at `x`), and same-side chord orientation, plus automatic circle
  intersection existence and direct bounds to `circleInterPos` / `circleInterNeg`.
* **Square quarter-proximity and corner-pair angle theorems**: algebraic minimization of corner
  distance differences outside a quarter-square with sharp closed-form lower bounds, the
  scale-invariant far-corner diagonal angle bound in `[π / 2, 2 * π / 3]`, and the three-corner
  angle-triad selection theorem with strictly negative chord orientation.

## Main declarations

* `EuclideanGeometry.planarCross`, `EuclideanGeometry.rot90`: planar alternating cross product and
  quarter-turn rotation with Lagrange and orthonormal frame identities.
* `EuclideanGeometry.circleInterPos`, `EuclideanGeometry.circleInterNeg`,
  `EuclideanGeometry.eq_circleInterPos_of_dist_eq`,
  `EuclideanGeometry.eq_circleInterNeg_of_dist_eq`,
  `EuclideanGeometry.eq_circleInterPos_or_circleInterNeg_of_dist_eq`: half-plane circle-circle
  intersection formulas and uniqueness.
* `EuclideanGeometry.planarCross_ne_zero_iff_affineIndependent`,
  `EuclideanGeometry.planarCross_ne_zero_iff_not_collinear`,
  `EuclideanGeometry.trilaterateThreeAnchors`,
  `EuclideanGeometry.trilaterateThreeAnchors_eq_self`,
  `EuclideanGeometry.eq_of_dist_eq_threeAnchors`: non-collinear 3-anchor trilateration and
  non-vacuity witnesses.
* `EuclideanGeometry.dist_le_of_annulus_inter_angle_right`,
  `EuclideanGeometry.dist_le_of_annulus_inter_angle_left`,
  `EuclideanGeometry.circle_inter_conditions_of_annulus_angle`,
  `EuclideanGeometry.dist_circleInterPos_le_of_annulus_angle`,
  `EuclideanGeometry.dist_circleInterNeg_le_of_annulus_angle`: quantitative two-annulus
  intersection error bounds with leading constant `2 * h`.
* `EuclideanGeometry.quarterSquare_adj_dist_sub_ge`,
  `EuclideanGeometry.quarterSquare_opp_dist_sub_ge`,
  `EuclideanGeometry.quarterSquare_ref_gap_ge_div_sqrt`,
  `EuclideanGeometry.quarterSquare_ref_gap_ge_sub`,
  `EuclideanGeometry.square_sum_ge_div_sqrt_three_of_dist_corner_ge`,
  `EuclideanGeometry.square_diag_angle_mem_of_sum_ge`,
  `EuclideanGeometry.square_diag_angle_mem_of_dist_corner_ge`,
  `EuclideanGeometry.exists_square_corner_pair_angle_mem`: quarter-square proximity gaps and
  scale-invariant square corner-pair angle bounds.
-/

public section

open scoped Real InnerProductSpace

namespace EuclideanGeometry

/-! ### Private coordinate and angle helpers -/

private lemma fin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma fin2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_eq]; ring

private lemma fin2_dist_sq_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, fin2_norm_sq_eq]; simp

private lemma fin2_dist_eq_sqrt (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, fin2_dist_sq_eq]

private lemma cos_two_pi_div_three : Real.cos (2 * π / 3) = -(1 / 2) := by
  rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma abs_cos_le_half_of_angle_mem {θ : ℝ} (hlo : π / 3 ≤ θ) (hhi : θ ≤ 2 * π / 3) :
    |Real.cos θ| ≤ 1 / 2 := by
  have hpi := Real.pi_pos
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [← cos_two_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hhi
  · rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlo

private lemma angle_le_of_cos_ge {a b c : EuclideanSpace ℝ (Fin 2)} {φ : ℝ}
    (hφ0 : 0 ≤ φ) (hφπ : φ ≤ π) (h : Real.cos φ ≤ Real.cos (angle a b c)) :
    angle a b c ≤ φ :=
  (Real.strictAntiOn_cos.le_iff_ge ⟨hφ0, hφπ⟩ ⟨angle_nonneg a b c, angle_le_pi a b c⟩).mp h

private lemma le_angle_of_cos_le {a b c : EuclideanSpace ℝ (Fin 2)} {φ : ℝ}
    (hφ0 : 0 ≤ φ) (hφπ : φ ≤ π) (h : Real.cos (angle a b c) ≤ Real.cos φ) :
    φ ≤ angle a b c :=
  (Real.strictAntiOn_cos.le_iff_ge ⟨angle_nonneg a b c, angle_le_pi a b c⟩ ⟨hφ0, hφπ⟩).mp h

private lemma cos_angle_eq_inner_div (a b c : EuclideanSpace ℝ (Fin 2)) :
    Real.cos (angle a b c) = inner ℝ (a - b) (c - b) / (‖a - b‖ * ‖c - b‖) := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub]

private lemma law_of_cosines_planar (c₁ c₂ p : EuclideanSpace ℝ (Fin 2))
    (h₁ : dist p c₁ ≠ 0) (h₂ : dist p c₂ ≠ 0) :
    dist c₁ c₂ ^ 2 = dist p c₁ ^ 2 + dist p c₂ ^ 2 -
      2 * dist p c₁ * dist p c₂ * Real.cos (angle c₁ p c₂) := by
  have hc1 : ‖c₁ - p‖ = dist p c₁ := by rw [← dist_eq_norm, dist_comm]
  have hc2 : ‖c₂ - p‖ = dist p c₂ := by rw [← dist_eq_norm, dist_comm]
  have hinner : inner ℝ (c₁ - p) (c₂ - p) = dist p c₁ * dist p c₂ * Real.cos (angle c₁ p c₂) := by
    have hcos := cos_angle_eq_inner_div c₁ p c₂
    rw [hc1, hc2] at hcos; rw [hcos]; field_simp [mul_ne_zero h₁ h₂]
  rw [dist_eq_norm, show c₁ - c₂ = (c₁ - p) - (c₂ - p) by abel, norm_sub_sq_real, hc1, hc2, hinner]
  ring

/-! ### Section 1: Planar Cross Product and Quarter-Turn Orthonormal Frame -/

section PlanarFrame

/-- The signed planar cross product `u 0 * v 1 - u 1 * v 0` of two vectors in `ℝ²`. -/
def planarCross (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Definitional unfolding of `EuclideanGeometry.planarCross`. -/
theorem planarCross_def (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross u v = u 0 * v 1 - u 1 * v 0 := by rfl

@[simp, grind =]
theorem planarCross_self (u : EuclideanSpace ℝ (Fin 2)) : planarCross u u = 0 := by
  rw [planarCross_def]; ring

theorem planarCross_antisymm (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross u v = -planarCross v u := by rw [planarCross_def, planarCross_def]; ring

@[simp]
theorem planarCross_zero_left (v : EuclideanSpace ℝ (Fin 2)) : planarCross 0 v = 0 := by
  simp [planarCross_def]

@[simp]
theorem planarCross_zero_right (u : EuclideanSpace ℝ (Fin 2)) : planarCross u 0 = 0 := by
  simp [planarCross_def]

theorem planarCross_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    planarCross (u₁ + u₂) v = planarCross u₁ v + planarCross u₂ v := by
  simp only [planarCross_def, PiLp.add_apply]; ring

theorem planarCross_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarCross u (v₁ + v₂) = planarCross u v₁ + planarCross u v₂ := by
  simp only [planarCross_def, PiLp.add_apply]; ring

theorem planarCross_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    planarCross (u₁ - u₂) v = planarCross u₁ v - planarCross u₂ v := by
  simp only [planarCross_def, PiLp.sub_apply]; ring

theorem planarCross_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarCross u (v₁ - v₂) = planarCross u v₁ - planarCross u v₂ := by
  simp only [planarCross_def, PiLp.sub_apply]; ring

theorem planarCross_smul_left (a : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross (a • u) v = a * planarCross u v := by
  simp only [planarCross_def, PiLp.smul_apply, smul_eq_mul]; ring

theorem planarCross_smul_right (a : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross u (a • v) = a * planarCross u v := by
  simp only [planarCross_def, PiLp.smul_apply, smul_eq_mul]; ring

/-- Lagrange's identity in `ℝ²`: `planarCross u v ^ 2 + ⟨u, v⟩ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2`. -/
theorem planarCross_sq_add_inner_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross u v ^ 2 + inner ℝ u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [planarCross_def, fin2_inner_eq, fin2_norm_sq_eq, fin2_norm_sq_eq]; ring

/-- Counterclockwise $90^\circ$ rotation `(-v 1, v 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v 1, v 0]

/-- Definitional unfolding of `EuclideanGeometry.rot90`. -/
theorem rot90_def (v : EuclideanSpace ℝ (Fin 2)) : rot90 v = WithLp.toLp 2 ![-v 1, v 0] := by rfl

@[simp, grind =]
theorem rot90_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 0 = -v 1 := by simp [rot90_def]

@[simp, grind =]
theorem rot90_apply_one (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 1 = v 0 := by simp [rot90_def]

theorem rot90_add (u v : EuclideanSpace ℝ (Fin 2)) : rot90 (u + v) = rot90 u + rot90 v := by
  ext i; fin_cases i <;> simp [add_comm]

theorem rot90_smul (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : rot90 (a • v) = a • rot90 v := by
  ext i; fin_cases i <;> simp

@[simp]
theorem rot90_rot90 (v : EuclideanSpace ℝ (Fin 2)) : rot90 (rot90 v) = -v := by
  ext i; fin_cases i <;> simp

@[simp]
theorem norm_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90 v‖ = ‖v‖ := by
  have hsq : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by rw [fin2_norm_sq_eq, fin2_norm_sq_eq]; simp; ring
  nlinarith [norm_nonneg (rot90 v), norm_nonneg v]

@[simp]
theorem inner_self_rot90 (v : EuclideanSpace ℝ (Fin 2)) : inner ℝ v (rot90 v) = 0 := by
  rw [fin2_inner_eq]; simp; ring

@[simp]
theorem inner_rot90_self (v : EuclideanSpace ℝ (Fin 2)) : inner ℝ (rot90 v) v = 0 := by
  rw [real_inner_comm, inner_self_rot90]

theorem planarCross_eq_inner_rot90 (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross u v = inner ℝ (rot90 u) v := by rw [planarCross_def, fin2_inner_eq]; simp; ring

theorem planarCross_self_rot90 (v : EuclideanSpace ℝ (Fin 2)) :
    planarCross v (rot90 v) = ‖v‖ ^ 2 := by rw [planarCross_def, fin2_norm_sq_eq]; simp; ring

/-- Orthonormal frame decomposition along a unit vector `u` and its quarter-turn `rot90 u`. -/
theorem eq_inner_smul_add_rot90_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (w : EuclideanSpace ℝ (Fin 2)) :
    w = (inner ℝ w u) • u + (inner ℝ w (rot90 u)) • rot90 u := by
  have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← fin2_norm_sq_eq, hu, one_pow]
  ext i; fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fin2_inner_eq,
      rot90_apply_zero, rot90_apply_one, Fin.zero_eta]
    linear_combination -w 0 * h1
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fin2_inner_eq,
      rot90_apply_zero, rot90_apply_one, Fin.mk_one]
    linear_combination -w 1 * h1

/-- Pythagorean norm-squared identity in the orthonormal frame `(u, rot90 u)` for `‖u‖ = 1`. -/
theorem norm_sq_eq_inner_sq_add_inner_rot90_sq {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ^ 2 = inner ℝ w u ^ 2 + inner ℝ w (rot90 u) ^ 2 := by
  have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← fin2_norm_sq_eq, hu, one_pow]
  rw [fin2_norm_sq_eq, fin2_inner_eq, fin2_inner_eq]
  simp only [rot90_apply_zero, rot90_apply_one]
  linear_combination -(w 0 ^ 2 + w 1 ^ 2) * h1

end PlanarFrame

/-! ### Section 2: Half-Plane Circle-Circle Intersection -/

section CircleIntersection

/-- The intersection point of the circles centered at `c₁, c₂` with radii `r₁, r₂` lying in the
nonnegative half-plane `0 ≤ planarCross (c₂ - c₁) (x - c₁)` relative to `c₂ - c₁`. -/
noncomputable def circleInterPos (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let d := dist c₁ c₂
  let u := d⁻¹ • (c₂ - c₁)
  let a := (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)
  let h := Real.sqrt (max 0 (r₁ ^ 2 - a ^ 2))
  c₁ + a • u + h • rot90 u

/-- The intersection point of the circles centered at `c₁, c₂` with radii `r₁, r₂` lying in the
nonpositive half-plane `planarCross (c₂ - c₁) (x - c₁) ≤ 0` relative to `c₂ - c₁`. -/
noncomputable def circleInterNeg (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let d := dist c₁ c₂
  let u := d⁻¹ • (c₂ - c₁)
  let a := (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)
  let h := Real.sqrt (max 0 (r₁ ^ 2 - a ^ 2))
  c₁ + a • u - h • rot90 u

/-- Definitional unfolding of `EuclideanGeometry.circleInterPos`. -/
theorem circleInterPos_def (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) :
    circleInterPos c₁ c₂ r₁ r₂ =
      c₁ + ((dist c₁ c₂ ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist c₁ c₂)) •
          ((dist c₁ c₂)⁻¹ • (c₂ - c₁)) +
        Real.sqrt (max 0 (r₁ ^ 2 - ((dist c₁ c₂ ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist c₁ c₂)) ^ 2)) •
          rot90 ((dist c₁ c₂)⁻¹ • (c₂ - c₁)) := by rfl

/-- Definitional unfolding of `EuclideanGeometry.circleInterNeg`. -/
theorem circleInterNeg_def (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) :
    circleInterNeg c₁ c₂ r₁ r₂ =
      c₁ + ((dist c₁ c₂ ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist c₁ c₂)) •
          ((dist c₁ c₂)⁻¹ • (c₂ - c₁)) -
        Real.sqrt (max 0 (r₁ ^ 2 - ((dist c₁ c₂ ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist c₁ c₂)) ^ 2)) •
          rot90 ((dist c₁ c₂)⁻¹ • (c₂ - c₁)) := by rfl

private lemma circle_chord_unit_norm {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hne : c₁ ≠ c₂) :
    ‖(dist c₁ c₂)⁻¹ • (c₂ - c₁)‖ = 1 := by
  have hd : 0 < dist c₁ c₂ := dist_pos.mpr hne
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm, dist_comm c₂ c₁,
    inv_mul_cancel₀ hd.ne']

private lemma circle_radical_discriminant_nonneg {d r₁ r₂ : ℝ} (hd : 0 < d) (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) (hlo : |r₁ - r₂| ≤ d) (hhi : d ≤ r₁ + r₂) :
    0 ≤ r₁ ^ 2 - ((d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)) ^ 2 := by
  have h1 : 0 ≤ (r₁ + r₂) ^ 2 - d ^ 2 := by nlinarith
  have h2 : 0 ≤ d ^ 2 - (r₁ - r₂) ^ 2 := by
    have : (r₁ - r₂) ^ 2 ≤ d ^ 2 := by rw [← sq_abs (r₁ - r₂)]; nlinarith [abs_nonneg (r₁ - r₂)]
    linarith
  have hid :
      4 * d ^ 2 * (r₁ ^ 2 - ((d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)) ^ 2) =
        ((r₁ + r₂) ^ 2 - d ^ 2) * (d ^ 2 - (r₁ - r₂) ^ 2) := by field_simp [hd.ne']; ring
  nlinarith [mul_nonneg h1 h2, sq_pos_of_pos hd]

private lemma norm_sq_lincomb_frame {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (p q : ℝ) :
    ‖p • u + q • rot90 u‖ ^ 2 = p ^ 2 + q ^ 2 := by
  rw [norm_sq_eq_inner_sq_add_inner_rot90_sq hu, inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_rot90, hu, inner_rot90_self,
    inner_self_rot90]
  ring

private lemma circleInter_signed_dists {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ sgn : ℝ}
    (hne : c₁ ≠ c₂) (hsgn : sgn ^ 2 = 1) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hlo : |r₁ - r₂| ≤ dist c₁ c₂) (hhi : dist c₁ c₂ ≤ r₁ + r₂) :
    let d := dist c₁ c₂
    let u := d⁻¹ • (c₂ - c₁)
    let a := (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)
    let p := c₁ + a • u + (sgn * Real.sqrt (max 0 (r₁ ^ 2 - a ^ 2))) • rot90 u
    dist p c₁ = r₁ ∧ dist p c₂ = r₂ := by
  have hd : 0 < dist c₁ c₂ := dist_pos.mpr hne
  have hu : ‖(dist c₁ c₂)⁻¹ • (c₂ - c₁)‖ = 1 := circle_chord_unit_norm hne
  set d := dist c₁ c₂; set u := d⁻¹ • (c₂ - c₁); set a := (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)
  set h := Real.sqrt (max 0 (r₁ ^ 2 - a ^ 2)); set p := c₁ + a • u + (sgn * h) • rot90 u
  have hdisc := circle_radical_discriminant_nonneg hd hr₁ hr₂ hlo hhi
  have hh2 : (sgn * h) ^ 2 = r₁ ^ 2 - a ^ 2 := by
    rw [mul_pow, hsgn, one_mul, Real.sq_sqrt (le_max_left 0 _), max_eq_right hdisc]
  have hdu : d • u = c₂ - c₁ := by
    change d • (d⁻¹ • (c₂ - c₁)) = c₂ - c₁; rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  refine ⟨?_, ?_⟩
  · have hsq : dist p c₁ ^ 2 = r₁ ^ 2 := by
      rw [dist_eq_norm, show p - c₁ = a • u + (sgn * h) • rot90 u by dsimp [p]; abel,
        norm_sq_lincomb_frame hu, hh2]; ring
    nlinarith [dist_nonneg (x := p) (y := c₁)]
  · have hsq : dist p c₂ ^ 2 = r₂ ^ 2 := by
      have ha : 2 * d * a = d ^ 2 + r₁ ^ 2 - r₂ ^ 2 := by dsimp [a]; field_simp [hd.ne']
      rw [dist_eq_norm, show p - c₂ = (a - d) • u + (sgn * h) • rot90 u by
        dsimp [p]; rw [sub_smul, hdu]; abel, norm_sq_lincomb_frame hu, hh2]
      nlinarith
    nlinarith [dist_nonneg (x := p) (y := c₂)]

/-- `circleInterPos c₁ c₂ r₁ r₂` lies at distance `r₁` from `c₁`. -/
theorem dist_circleInterPos_left {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} (hne : c₁ ≠ c₂)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hlo : |r₁ - r₂| ≤ dist c₁ c₂) (hhi : dist c₁ c₂ ≤ r₁ + r₂) :
    dist (circleInterPos c₁ c₂ r₁ r₂) c₁ = r₁ := by
  simpa [circleInterPos_def] using (circleInter_signed_dists (sgn := 1) hne (by norm_num)
    hr₁ hr₂ hlo hhi).1

/-- `circleInterPos c₁ c₂ r₁ r₂` lies at distance `r₂` from `c₂`. -/
theorem dist_circleInterPos_right {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} (hne : c₁ ≠ c₂)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hlo : |r₁ - r₂| ≤ dist c₁ c₂) (hhi : dist c₁ c₂ ≤ r₁ + r₂) :
    dist (circleInterPos c₁ c₂ r₁ r₂) c₂ = r₂ := by
  simpa [circleInterPos_def] using (circleInter_signed_dists (sgn := 1) hne (by norm_num)
    hr₁ hr₂ hlo hhi).2

/-- `circleInterNeg c₁ c₂ r₁ r₂` lies at distance `r₁` from `c₁`. -/
theorem dist_circleInterNeg_left {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} (hne : c₁ ≠ c₂)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hlo : |r₁ - r₂| ≤ dist c₁ c₂) (hhi : dist c₁ c₂ ≤ r₁ + r₂) :
    dist (circleInterNeg c₁ c₂ r₁ r₂) c₁ = r₁ := by
  simpa [circleInterNeg_def, sub_eq_add_neg, neg_smul] using
    (circleInter_signed_dists (sgn := -1) hne (by norm_num) hr₁ hr₂ hlo hhi).1

/-- `circleInterNeg c₁ c₂ r₁ r₂` lies at distance `r₂` from `c₂`. -/
theorem dist_circleInterNeg_right {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} (hne : c₁ ≠ c₂)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hlo : |r₁ - r₂| ≤ dist c₁ c₂) (hhi : dist c₁ c₂ ≤ r₁ + r₂) :
    dist (circleInterNeg c₁ c₂ r₁ r₂) c₂ = r₂ := by
  simpa [circleInterNeg_def, sub_eq_add_neg, neg_smul] using
    (circleInter_signed_dists (sgn := -1) hne (by norm_num) hr₁ hr₂ hlo hhi).2

private lemma planarCross_chord_lincomb {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hne : c₁ ≠ c₂)
    (a b : ℝ) :
    planarCross (c₂ - c₁)
        (a • ((dist c₁ c₂)⁻¹ • (c₂ - c₁)) + b • rot90 ((dist c₁ c₂)⁻¹ • (c₂ - c₁))) =
      dist c₁ c₂ * b := by
  have hd : 0 < dist c₁ c₂ := dist_pos.mpr hne
  have hu : ‖(dist c₁ c₂)⁻¹ • (c₂ - c₁)‖ = 1 := circle_chord_unit_norm hne
  have hdu : c₂ - c₁ = dist c₁ c₂ • ((dist c₁ c₂)⁻¹ • (c₂ - c₁)) := by
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  conv_lhs => arg 1; rw [hdu]
  rw [planarCross_add_right, planarCross_smul_left, planarCross_smul_right, planarCross_self,
    planarCross_smul_left, planarCross_smul_right, planarCross_self_rot90, hu]
  ring

/-- Exact signed cross product of `circleInterPos c₁ c₂ r₁ r₂ - c₁` with the chord `c₂ - c₁`. -/
theorem planarCross_circleInterPos {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hne : c₁ ≠ c₂) (r₁ r₂ : ℝ) :
    planarCross (c₂ - c₁) (circleInterPos c₁ c₂ r₁ r₂ - c₁) =
      dist c₁ c₂ * Real.sqrt
        (max 0 (r₁ ^ 2 - ((dist c₁ c₂ ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist c₁ c₂)) ^ 2)) := by
  rw [circleInterPos_def, show ∀ x y : EuclideanSpace ℝ (Fin 2), c₁ + x + y - c₁ = x + y from
    fun _ _ => by abel]
  exact planarCross_chord_lincomb hne _ _

/-- `circleInterPos c₁ c₂ r₁ r₂` lies in the nonnegative half-plane relative to `c₂ - c₁`. -/
theorem planarCross_circleInterPos_nonneg {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hne : c₁ ≠ c₂)
    (r₁ r₂ : ℝ) :
    0 ≤ planarCross (c₂ - c₁) (circleInterPos c₁ c₂ r₁ r₂ - c₁) := by
  rw [planarCross_circleInterPos hne]; exact mul_nonneg dist_nonneg (Real.sqrt_nonneg _)

/-- Exact signed cross product of `circleInterNeg c₁ c₂ r₁ r₂ - c₁` with the chord `c₂ - c₁`. -/
theorem planarCross_circleInterNeg {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hne : c₁ ≠ c₂) (r₁ r₂ : ℝ) :
    planarCross (c₂ - c₁) (circleInterNeg c₁ c₂ r₁ r₂ - c₁) =
      -(dist c₁ c₂ * Real.sqrt
        (max 0 (r₁ ^ 2 - ((dist c₁ c₂ ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist c₁ c₂)) ^ 2))) := by
  rw [circleInterNeg_def,
    show ∀ (x v : EuclideanSpace ℝ (Fin 2)) (b : ℝ), c₁ + x - b • v - c₁ = x + (-b) • v from
      fun _ _ _ => by rw [neg_smul]; abel,
    planarCross_chord_lincomb hne]
  ring

/-- `circleInterNeg c₁ c₂ r₁ r₂` lies in the nonpositive half-plane relative to `c₂ - c₁`. -/
theorem planarCross_circleInterNeg_nonpos {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hne : c₁ ≠ c₂)
    (r₁ r₂ : ℝ) :
    planarCross (c₂ - c₁) (circleInterNeg c₁ c₂ r₁ r₂ - c₁) ≤ 0 := by
  rw [planarCross_circleInterNeg hne]
  exact neg_nonpos.mpr (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))

private lemma chord_frame_coords_of_dist {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (x : EuclideanSpace ℝ (Fin 2)) {r₁ r₂ : ℝ} (hne : c₁ ≠ c₂)
    (hx₁ : dist x c₁ = r₁) (hx₂ : dist x c₂ = r₂) :
    let d := dist c₁ c₂
    let u := d⁻¹ • (c₂ - c₁)
    let a := (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)
    inner ℝ (x - c₁) u = a ∧
      inner ℝ (x - c₁) (rot90 u) ^ 2 = r₁ ^ 2 - a ^ 2 ∧
      planarCross (c₂ - c₁) (x - c₁) = d * inner ℝ (x - c₁) (rot90 u) := by
  have hd : 0 < dist c₁ c₂ := dist_pos.mpr hne
  have hu : ‖(dist c₁ c₂)⁻¹ • (c₂ - c₁)‖ = 1 := circle_chord_unit_norm hne
  set d := dist c₁ c₂; set u := d⁻¹ • (c₂ - c₁)
  set p := inner ℝ (x - c₁) u; set q := inner ℝ (x - c₁) (rot90 u)
  have hdu : c₂ - c₁ = d • u := by
    change c₂ - c₁ = d • (d⁻¹ • (c₂ - c₁)); rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have h1 : p ^ 2 + q ^ 2 = r₁ ^ 2 := by
    rw [← norm_sq_eq_inner_sq_add_inner_rot90_sq hu (x - c₁), ← dist_eq_norm, hx₁]
  have h2 : (p - d) ^ 2 + q ^ 2 = r₂ ^ 2 := by
    have hxc₂ : x - c₂ = (p - d) • u + q • rot90 u := by
      have := eq_inner_smul_add_rot90_of_norm_eq_one hu (x - c₁)
      rw [show x - c₂ = (x - c₁) - d • u by rw [← hdu]; abel, this, sub_smul]; abel
    rw [← hx₂, dist_eq_norm, hxc₂, norm_sq_lincomb_frame hu]
  have hp : p = (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d) := by field_simp [hd.ne']; linarith
  have hq : q ^ 2 = r₁ ^ 2 - ((d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)) ^ 2 := by rw [← hp]; linarith
  have hcross : planarCross (c₂ - c₁) (x - c₁) = d * q := by
    rw [hdu, planarCross_smul_left, planarCross_eq_inner_rot90, real_inner_comm]
  exact ⟨hp, hq, hcross⟩

/-- Uniqueness of circle-circle intersection in the nonnegative half-plane relative to `c₂ - c₁`. -/
theorem eq_circleInterPos_of_dist_eq {c₁ c₂ x : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hne : c₁ ≠ c₂) (hx₁ : dist x c₁ = r₁) (hx₂ : dist x c₂ = r₂)
    (hside : 0 ≤ planarCross (c₂ - c₁) (x - c₁)) :
    x = circleInterPos c₁ c₂ r₁ r₂ := by
  have hd : 0 < dist c₁ c₂ := dist_pos.mpr hne
  have hu : ‖(dist c₁ c₂)⁻¹ • (c₂ - c₁)‖ = 1 := circle_chord_unit_norm hne
  obtain ⟨hp, hq, hcross⟩ := chord_frame_coords_of_dist x hne hx₁ hx₂
  have hq0 : 0 ≤ inner ℝ (x - c₁) (rot90 ((dist c₁ c₂)⁻¹ • (c₂ - c₁))) := by
    rw [hcross] at hside; nlinarith
  have hqeq : inner ℝ (x - c₁) (rot90 ((dist c₁ c₂)⁻¹ • (c₂ - c₁))) =
      Real.sqrt (max 0 (r₁ ^ 2 - ((dist c₁ c₂ ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist c₁ c₂)) ^ 2)) := by
    rw [max_eq_right (by rw [← hq]; exact sq_nonneg _), ← hq, Real.sqrt_sq hq0]
  have hdecomp := eq_inner_smul_add_rot90_of_norm_eq_one hu (x - c₁)
  rw [hp, hqeq] at hdecomp
  rw [circleInterPos_def, show x = c₁ + (x - c₁) by abel, hdecomp]; abel

/-- Uniqueness of circle-circle intersection in the nonpositive half-plane relative to `c₂ - c₁`. -/
theorem eq_circleInterNeg_of_dist_eq {c₁ c₂ x : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hne : c₁ ≠ c₂) (hx₁ : dist x c₁ = r₁) (hx₂ : dist x c₂ = r₂)
    (hside : planarCross (c₂ - c₁) (x - c₁) ≤ 0) :
    x = circleInterNeg c₁ c₂ r₁ r₂ := by
  have hd : 0 < dist c₁ c₂ := dist_pos.mpr hne
  have hu : ‖(dist c₁ c₂)⁻¹ • (c₂ - c₁)‖ = 1 := circle_chord_unit_norm hne
  obtain ⟨hp, hq, hcross⟩ := chord_frame_coords_of_dist x hne hx₁ hx₂
  have hq0 : inner ℝ (x - c₁) (rot90 ((dist c₁ c₂)⁻¹ • (c₂ - c₁))) ≤ 0 := by
    rw [hcross] at hside; nlinarith
  have hqeq : inner ℝ (x - c₁) (rot90 ((dist c₁ c₂)⁻¹ • (c₂ - c₁))) =
      -Real.sqrt
        (max 0 (r₁ ^ 2 - ((dist c₁ c₂ ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist c₁ c₂)) ^ 2)) := by
    rw [max_eq_right (by rw [← hq]; exact sq_nonneg _), ← hq, Real.sqrt_sq_eq_abs,
      abs_of_nonpos hq0, neg_neg]
  have hdecomp := eq_inner_smul_add_rot90_of_norm_eq_one hu (x - c₁)
  rw [hp, hqeq, neg_smul] at hdecomp
  rw [circleInterNeg_def, show x = c₁ + (x - c₁) by abel, hdecomp]; abel

/-- Every common intersection point of two distinct circles equals either `circleInterPos` or
`circleInterNeg`. -/
theorem eq_circleInterPos_or_circleInterNeg_of_dist_eq {c₁ c₂ x : EuclideanSpace ℝ (Fin 2)}
    {r₁ r₂ : ℝ} (hne : c₁ ≠ c₂) (hx₁ : dist x c₁ = r₁) (hx₂ : dist x c₂ = r₂) :
    x = circleInterPos c₁ c₂ r₁ r₂ ∨ x = circleInterNeg c₁ c₂ r₁ r₂ := by
  rcases le_total 0 (planarCross (c₂ - c₁) (x - c₁)) with h | h
  · exact Or.inl (eq_circleInterPos_of_dist_eq hne hx₁ hx₂ h)
  · exact Or.inr (eq_circleInterNeg_of_dist_eq hne hx₁ hx₂ h)

end CircleIntersection

/-! ### Section 3: Exact 3-Anchor Non-Collinear Trilateration -/

section ThreeAnchorTrilateration

/-- Three planar points are affinely independent if and only if the cross product of their edge
vectors from `p₁` is nonzero. -/
theorem planarCross_ne_zero_iff_affineIndependent (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    planarCross (p₂ - p₁) (p₃ - p₁) ≠ 0 ↔ AffineIndependent ℝ ![p₁, p₂, p₃] := by
  rw [affineIndependent_iff_of_fintype]
  constructor
  · intro hne w hwsum hwcomb
    rw [Finset.univ.weightedVSub_eq_linear_combination hwsum] at hwcomb
    have hsum : w 0 + w 1 + w 2 = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hwsum
    have hcomb : w 0 • p₁ + w 1 • p₂ + w 2 • p₃ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hwcomb
    have hvec : w 1 • (p₂ - p₁) + w 2 • (p₃ - p₁) = 0 := by
      rw [show w 0 = -(w 1 + w 2) by linarith] at hcomb
      rw [show w 1 • (p₂ - p₁) + w 2 • (p₃ - p₁) =
        -(w 1 + w 2) • p₁ + w 1 • p₂ + w 2 • p₃ by module, hcomb]
    have hw2 : w 2 = 0 := by
      have hc := congr_arg (planarCross (p₂ - p₁)) hvec
      rw [planarCross_add_right, planarCross_smul_right, planarCross_self,
        planarCross_smul_right, planarCross_zero_right] at hc
      exact (mul_eq_zero.mp (by linarith : w 2 * planarCross (p₂ - p₁) (p₃ - p₁) = 0)).resolve_right
        hne
    have hw1 : w 1 = 0 := by
      have hc := congr_arg (fun z => planarCross z (p₃ - p₁)) hvec
      rw [planarCross_add_left, planarCross_smul_left, planarCross_smul_left, planarCross_self,
        planarCross_zero_left] at hc
      exact (mul_eq_zero.mp (by linarith : w 1 * planarCross (p₂ - p₁) (p₃ - p₁) = 0)).resolve_right
        hne
    have hw0 : w 0 = 0 := by linarith
    intro i; fin_cases i <;> assumption
  · intro hind hzero
    set v := p₂ - p₁; set u := p₃ - p₁
    have hdet : v 0 * u 1 = v 1 * u 0 := by rw [planarCross_def] at hzero; linarith
    have hcoord : ∀ k : Fin 2, v k = 0 := by
      intro k
      have hsum : ∑ i : Fin 3, (![v k - u k, u k, -v k] : Fin 3 → ℝ) i = 0 := by
        simp [Fin.sum_univ_three]
      have hw := hind ![v k - u k, u k, -v k] hsum (by
        rw [Finset.univ.weightedVSub_eq_linear_combination hsum]
        ext i; fin_cases k <;> fin_cases i <;>
          simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] <;>
          (dsimp [v, u] at hdet ⊢; linarith))
      exact neg_eq_zero.mp (hw 2)
    have hp : p₂ = p₁ := sub_eq_zero.mp (by ext i; fin_cases i <;> simp [v, hcoord])
    have hsum : ∑ i : Fin 3, (![-1, 1, 0] : Fin 3 → ℝ) i = 0 := by simp [Fin.sum_univ_three]
    have hw := hind ![-1, 1, 0] hsum (by
      rw [Finset.univ.weightedVSub_eq_linear_combination hsum]; simp [Fin.sum_univ_three, hp])
    have := hw 1; norm_num at this

/-- Three planar points are non-collinear if and only if the cross product of their edge vectors
from `p₁` is nonzero. -/
theorem planarCross_ne_zero_iff_not_collinear (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    planarCross (p₂ - p₁) (p₃ - p₁) ≠ 0 ↔
      ¬Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [planarCross_ne_zero_iff_affineIndependent, affineIndependent_iff_not_collinear_set]

/-- Closed-form $O(1)$ linear-solve trilateration from three planar anchors `p₁, p₂, p₃` and
unsquared distances `d₁, d₂, d₃`. -/
noncomputable def trilaterateThreeAnchors (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
    (d₁ d₂ d₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let v := p₂ - p₁
  let w := p₃ - p₁
  let b₁ := (d₁ ^ 2 + ‖v‖ ^ 2 - d₂ ^ 2) / 2
  let b₂ := (d₁ ^ 2 + ‖w‖ ^ 2 - d₃ ^ 2) / 2
  p₁ + (planarCross v w)⁻¹ • (b₂ • rot90 v - b₁ • rot90 w)

/-- Definitional unfolding of `EuclideanGeometry.trilaterateThreeAnchors`. -/
theorem trilaterateThreeAnchors_def (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) (d₁ d₂ d₃ : ℝ) :
    trilaterateThreeAnchors p₁ p₂ p₃ d₁ d₂ d₃ =
      p₁ + (planarCross (p₂ - p₁) (p₃ - p₁))⁻¹ •
        (((d₁ ^ 2 + ‖p₃ - p₁‖ ^ 2 - d₃ ^ 2) / 2) • rot90 (p₂ - p₁) -
          ((d₁ ^ 2 + ‖p₂ - p₁‖ ^ 2 - d₂ ^ 2) / 2) • rot90 (p₃ - p₁)) := by rfl

/-- Exact recovery of any planar point `x` from its distances to three non-collinear anchors. -/
theorem trilaterateThreeAnchors_eq_self {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hne : planarCross (p₂ - p₁) (p₃ - p₁) ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    trilaterateThreeAnchors p₁ p₂ p₃ (dist x p₁) (dist x p₂) (dist x p₃) = x := by
  rw [trilaterateThreeAnchors_def]
  set v := p₂ - p₁; set w := p₃ - p₁; set z := x - p₁
  have hb₁ : (dist x p₁ ^ 2 + ‖v‖ ^ 2 - dist x p₂ ^ 2) / 2 = inner ℝ z v := by
    rw [dist_eq_norm x p₁, dist_eq_norm x p₂, show x - p₂ = z - v by dsimp [z, v]; abel,
      norm_sub_sq_real z v]; ring
  have hb₂ : (dist x p₁ ^ 2 + ‖w‖ ^ 2 - dist x p₃ ^ 2) / 2 = inner ℝ z w := by
    rw [dist_eq_norm x p₁, dist_eq_norm x p₃, show x - p₃ = z - w by dsimp [z, w]; abel,
      norm_sub_sq_real z w]; ring
  rw [hb₂, hb₁]
  have hvec : inner ℝ z w • rot90 v - inner ℝ z v • rot90 w = planarCross v w • z := by
    ext i; fin_cases i
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, fin2_inner_eq, planarCross_def,
        rot90_apply_zero, Fin.zero_eta]; ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, fin2_inner_eq, planarCross_def,
        rot90_apply_one, Fin.mk_one]; ring
  rw [hvec, smul_smul, inv_mul_cancel₀ hne, one_smul]; dsimp [z]; abel

/-- Exact 3-anchor trilateration recovery under `AffineIndependent ℝ ![p₁, p₂, p₃]`. -/
theorem trilaterateThreeAnchors_eq_self_of_affineIndependent {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hind : AffineIndependent ℝ ![p₁, p₂, p₃]) (x : EuclideanSpace ℝ (Fin 2)) :
    trilaterateThreeAnchors p₁ p₂ p₃ (dist x p₁) (dist x p₂) (dist x p₃) = x :=
  trilaterateThreeAnchors_eq_self ((planarCross_ne_zero_iff_affineIndependent p₁ p₂ p₃).mpr hind) x

/-- Exact 3-anchor trilateration recovery under `¬ Collinear ℝ {p₁, p₂, p₃}`. -/
theorem trilaterateThreeAnchors_eq_self_of_not_collinear {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    trilaterateThreeAnchors p₁ p₂ p₃ (dist x p₁) (dist x p₂) (dist x p₃) = x :=
  trilaterateThreeAnchors_eq_self ((planarCross_ne_zero_iff_not_collinear p₁ p₂ p₃).mpr hnc) x

/-- Uniqueness of planar location from distances to three non-collinear anchors. -/
theorem eq_of_dist_eq_threeAnchors {p₁ p₂ p₃ x y : EuclideanSpace ℝ (Fin 2)}
    (hne : planarCross (p₂ - p₁) (p₃ - p₁) ≠ 0)
    (h₁ : dist x p₁ = dist y p₁) (h₂ : dist x p₂ = dist y p₂) (h₃ : dist x p₃ = dist y p₃) :
    x = y := by
  rw [← trilaterateThreeAnchors_eq_self hne x, ← trilaterateThreeAnchors_eq_self hne y, h₁, h₂, h₃]

/-- Nontrivial positive witness: three affinely independent planar anchors with nonzero cross
product. -/
theorem exists_planarCross_ne_zero_and_affineIndependent :
    ∃ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2),
      planarCross (p₂ - p₁) (p₃ - p₁) ≠ 0 ∧ AffineIndependent ℝ ![p₁, p₂, p₃] := by
  refine ⟨WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1],
    by simp [planarCross_def],
    (planarCross_ne_zero_iff_affineIndependent _ _ _).mp (by simp [planarCross_def])⟩

/-- Nontrivial negative witness: three distinct collinear planar points with vanishing cross
product. -/
theorem exists_planarCross_eq_zero_and_collinear :
    ∃ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2),
      p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₁ ≠ p₃ ∧
      planarCross (p₂ - p₁) (p₃ - p₁) = 0 ∧
      Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![2, 0],
    fun h => by have := congr_fun (congr_arg WithLp.ofLp h) 0; norm_num at this,
    fun h => by have := congr_fun (congr_arg WithLp.ofLp h) 0; norm_num at this,
    fun h => by have := congr_fun (congr_arg WithLp.ofLp h) 0; norm_num at this,
    by simp [planarCross_def], ?_⟩
  by_contra hnc
  exact ((planarCross_ne_zero_iff_not_collinear _ _ _).mpr hnc) (by simp [planarCross_def])

end ThreeAnchorTrilateration

/-! ### Section 4: Quantitative Two-Annulus ("Squarelike Rhombus") Intersection Bound -/

section AnnulusRhombus

/-- Planar unit-vector Gramian identity: for unit vectors `u₁, u₂` in `ℝ²` and any `v`,
`(1 - ⟨u₁, u₂⟩ ^ 2) * ‖v‖ ^ 2 = ⟨v, u₁⟩ ^ 2 + ⟨v, u₂⟩ ^ 2 - 2 * ⟨u₁, u₂⟩ * ⟨v, u₁⟩ * ⟨v, u₂⟩`. -/
theorem unit_gramian_norm_sq_mul_one_sub_inner_sq {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (v : EuclideanSpace ℝ (Fin 2)) :
    (1 - inner ℝ u₁ u₂ ^ 2) * ‖v‖ ^ 2 =
      inner ℝ v u₁ ^ 2 + inner ℝ v u₂ ^ 2 - 2 * inner ℝ u₁ u₂ * inner ℝ v u₁ * inner ℝ v u₂ := by
  set c := inner ℝ u₁ u₂; set s := inner ℝ u₂ (rot90 u₁)
  set α := inner ℝ v u₁; set β := inner ℝ v (rot90 u₁)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h := norm_sq_eq_inner_sq_add_inner_rot90_sq hu₁ u₂
    rw [hu₂, one_pow, real_inner_comm u₁ u₂] at h; exact h.symm
  have hvnorm : ‖v‖ ^ 2 = α ^ 2 + β ^ 2 := norm_sq_eq_inner_sq_add_inner_rot90_sq hu₁ v
  have hvu₂ : inner ℝ v u₂ = c * α + s * β := by
    conv_lhs => rw [eq_inner_smul_add_rot90_of_norm_eq_one hu₁ v]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm u₂ (rot90 u₁)]
    ring
  rw [hvnorm, hvu₂]; nlinarith

private lemma norm_le_two_mul_of_abs_inner_le {u₁ u₂ v : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) {M : ℝ} (hM : 0 ≤ M)
    (hc : |inner ℝ u₁ u₂| ≤ 1 / 2)
    (h1 : |inner ℝ v u₁| ≤ M) (h2 : |inner ℝ v u₂| ≤ M) :
    ‖v‖ ≤ 2 * M := by
  set c := inner ℝ u₁ u₂
  have hgram := unit_gramian_norm_sq_mul_one_sub_inner_sq hu₁ hu₂ v
  have ha1 : inner ℝ v u₁ ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (inner ℝ v u₁)]; nlinarith [abs_nonneg (inner ℝ v u₁)]
  have ha2 : inner ℝ v u₂ ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (inner ℝ v u₂)]; nlinarith [abs_nonneg (inner ℝ v u₂)]
  have hcross : -(2 * c * inner ℝ v u₁ * inner ℝ v u₂) ≤ 2 * |c| * M ^ 2 := by
    have hprod : |inner ℝ v u₁ * inner ℝ v u₂| ≤ M ^ 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg (inner ℝ v u₁), abs_nonneg (inner ℝ v u₂)]
    have habs : |2 * c * inner ℝ v u₁ * inner ℝ v u₂| =
        2 * |c| * |inner ℝ v u₁ * inner ℝ v u₂| := by
      rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [neg_le_abs (2 * c * inner ℝ v u₁ * inner ℝ v u₂),
      mul_le_mul_of_nonneg_left hprod (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg c))]
  have h1c : (1 - |c|) * (1 + |c|) = 1 - c ^ 2 := by nlinarith [sq_abs c]
  have hpos : 0 < 1 + |c| := by linarith [abs_nonneg c]
  have hcancel : (1 - |c|) * ‖v‖ ^ 2 ≤ 2 * M ^ 2 := by nlinarith
  have hsq : ‖v‖ ^ 2 ≤ (2 * M) ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  nlinarith [norm_nonneg v]

private lemma crude_chord_bounds {R₁ R₂ Rmin d c : ℝ} (hRmin : 0 < Rmin) (hR₁ : Rmin ≤ R₁)
    (hR₁₂ : R₁ ≤ R₂) (hd0 : 0 ≤ d) (hang : |c| ≤ 1 / 2)
    (hlaw : d ^ 2 = R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * c) :
    Rmin ≤ d ∧ R₁ + R₂ ≤ 2 * d ∧ d ^ 2 ≤ 3 * R₂ ^ 2 := by
  have hR₁pos : 0 < R₁ := lt_of_lt_of_le hRmin hR₁
  have hR₂pos : 0 < R₂ := lt_of_lt_of_le hR₁pos hR₁₂
  have hclo := (abs_le.mp hang).1; have hchi := (abs_le.mp hang).2
  have hprod : 0 < R₁ * R₂ := mul_pos hR₁pos hR₂pos
  refine ⟨?_, ?_, ?_⟩
  · have : Rmin ^ 2 ≤ d ^ 2 := by nlinarith [sq_nonneg (R₁ - R₂)]
    nlinarith
  · have : (R₁ + R₂) ^ 2 ≤ (2 * d) ^ 2 := by nlinarith [sq_nonneg (R₁ - R₂)]
    nlinarith
  · nlinarith [sq_nonneg (R₂ - R₁), mul_le_mul_of_nonneg_right hR₁₂ hR₂pos.le]

private lemma abs_add_eq_add_abs_of_mul_nonneg {a b : ℝ} (h : 0 ≤ a * b) :
    |a + b| = |a| + |b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by linarith)]
  · have : a * b = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos ha hb) h
    rcases mul_eq_zero.mp this with rfl | rfl <;> simp
  · have : a * b = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg ha hb) h
    rcases mul_eq_zero.mp this with rfl | rfl <;> simp
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (by linarith)]; ring

private lemma crude_qy_ge_half {d R₁ R₂ q c : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hd_hi : d ^ 2 ≤ 3 * R₂ ^ 2) (hc : |c| ≤ 1 / 2)
    (hdq : d ^ 2 * q ^ 2 = R₁ ^ 2 * R₂ ^ 2 * (1 - c ^ 2)) : R₁ / 2 ≤ |q| := by
  have h1mc : 3 / 4 ≤ 1 - c ^ 2 := by
    have : c ^ 2 ≤ 1 / 4 := by rw [← sq_abs c]; nlinarith [abs_nonneg c]
    linarith
  have h1 : 3 * R₂ ^ 2 * (R₁ / 2) ^ 2 ≤ d ^ 2 * q ^ 2 := by
    have : 0 ≤ R₁ ^ 2 * R₂ ^ 2 := by positivity
    nlinarith
  have h2 : d ^ 2 * q ^ 2 ≤ 3 * R₂ ^ 2 * q ^ 2 := mul_le_mul_of_nonneg_right hd_hi (sq_nonneg q)
  have h3 : (R₁ / 2) ^ 2 ≤ q ^ 2 := by nlinarith [sq_pos_of_pos hR₂]
  rw [← sq_abs q] at h3; nlinarith [abs_nonneg q]

private lemma crude_q_diff_le {R₁ h r₁ p_x p_y q_x q_y : ℝ} (hh : 0 ≤ h) (hR₁ : 0 < R₁)
    (h19 : 19 * h ≤ R₁) (hr₁ : 0 ≤ r₁) (hxr : |r₁ - R₁| ≤ h)
    (hpy_sq : p_y ^ 2 + q_y ^ 2 = R₁ ^ 2) (hpx_sq : p_x ^ 2 + q_x ^ 2 = r₁ ^ 2)
    (hp_diff : |p_x - p_y| ≤ (39 / 19) * h) (hqy_ge : R₁ / 2 ≤ |q_y|)
    (hsame : 0 ≤ q_x * q_y) : |q_x - q_y| ≤ (4524 / 361) * h := by
  have hpy_abs : |p_y| ≤ R₁ :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg q_y], by nlinarith [sq_nonneg q_y]⟩
  have hpx_abs : |p_x| ≤ R₁ + h := by
    have hrx : r₁ ≤ R₁ + h := by linarith [(abs_le.mp hxr).2]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg q_x], by nlinarith [sq_nonneg q_x]⟩
  have hq2 : q_x ^ 2 - q_y ^ 2 = (r₁ - R₁) * (r₁ + R₁) - (p_x - p_y) * (p_x + p_y) := by linarith
  have hq2_abs : |q_x ^ 2 - q_y ^ 2| ≤ (2262 / 361) * h * R₁ := by
    have hrx_sum : r₁ + R₁ ≤ (39 / 19) * R₁ := by linarith [(abs_le.mp hxr).2]
    have hp_sum : |p_x + p_y| ≤ (39 / 19) * R₁ := by linarith [abs_add_le p_x p_y]
    calc |q_x ^ 2 - q_y ^ 2|
        ≤ |(r₁ - R₁) * (r₁ + R₁)| + |(p_x - p_y) * (p_x + p_y)| := by rw [hq2]; exact abs_sub _ _
      _ = |r₁ - R₁| * (r₁ + R₁) + |p_x - p_y| * |p_x + p_y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg hr₁ hR₁.le)]
      _ ≤ h * ((39 / 19) * R₁) + ((39 / 19) * h) * ((39 / 19) * R₁) := by
          nlinarith [abs_nonneg (r₁ - R₁), abs_nonneg (p_x - p_y), abs_nonneg (p_x + p_y)]
      _ = (2262 / 361) * h * R₁ := by ring
  have hprod : |q_x - q_y| * (|q_x| + |q_y|) = |q_x ^ 2 - q_y ^ 2| := by
    rw [← abs_add_eq_add_abs_of_mul_nonneg hsame, ← abs_mul,
      show (q_x - q_y) * (q_x + q_y) = q_x ^ 2 - q_y ^ 2 by ring]
  have hdenom : R₁ / 2 ≤ |q_x| + |q_y| := by linarith [abs_nonneg q_x]
  nlinarith [abs_nonneg (q_x - q_y)]

private lemma crude_dist_le_15_mul_of_ordered {c₁ c₂ x y : EuclideanSpace ℝ (Fin 2)}
    {R₁ R₂ Rmin h : ℝ} (hh : 0 ≤ h) (hRmin : 0 < Rmin) (hR₁ : Rmin ≤ R₁) (hR₁₂ : R₁ ≤ R₂)
    (hsmall : 19 * h ≤ Rmin) (hy₁ : dist y c₁ = R₁) (hy₂ : dist y c₂ = R₂)
    (hx₁ : |dist x c₁ - R₁| ≤ h) (hx₂ : |dist x c₂ - R₂| ≤ h)
    (hang : |Real.cos (angle c₁ y c₂)| ≤ 1 / 2)
    (hside : 0 ≤ planarCross (c₂ - c₁) (x - c₁) * planarCross (c₂ - c₁) (y - c₁)) :
    dist x y ≤ 15 * h := by
  have hR₁pos : 0 < R₁ := lt_of_lt_of_le hRmin hR₁
  have hR₂pos : 0 < R₂ := lt_of_lt_of_le hR₁pos hR₁₂
  have hlaw : dist c₁ c₂ ^ 2 = R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos (angle c₁ y c₂) := by
    have := law_of_cosines_planar c₁ c₂ y (by rw [hy₁]; exact hR₁pos.ne')
      (by rw [hy₂]; exact hR₂pos.ne')
    rwa [hy₁, hy₂] at this
  obtain ⟨hd_ge_Rmin, hsum_le_2d, hd_sq_hi⟩ :=
    crude_chord_bounds hRmin hR₁ hR₁₂ dist_nonneg hang hlaw
  have hd_pos : 0 < dist c₁ c₂ := lt_of_lt_of_le hRmin hd_ge_Rmin
  have hne : c₁ ≠ c₂ := dist_pos.mp hd_pos
  have hu : ‖(dist c₁ c₂)⁻¹ • (c₂ - c₁)‖ = 1 := circle_chord_unit_norm hne
  obtain ⟨hpy, _, hcross_y⟩ := chord_frame_coords_of_dist y hne hy₁ hy₂
  obtain ⟨hpx, _, hcross_x⟩ := chord_frame_coords_of_dist x hne rfl rfl
  set u := (dist c₁ c₂)⁻¹ • (c₂ - c₁)
  set p_y := inner ℝ (y - c₁) u; set q_y := inner ℝ (y - c₁) (rot90 u)
  set p_x := inner ℝ (x - c₁) u; set q_x := inner ℝ (x - c₁) (rot90 u)
  have hp_diff : |p_x - p_y| ≤ (39 / 19) * h := by
    have h2d : 2 * dist c₁ c₂ * (p_x - p_y) =
        (dist x c₁ - R₁) * (dist x c₁ + R₁) - (dist x c₂ - R₂) * (dist x c₂ + R₂) := by
      rw [hpx, hpy]; field_simp [hd_pos.ne']; ring
    have hr1_hi : dist x c₁ + R₁ ≤ 2 * R₁ + h := by linarith [(abs_le.mp hx₁).2]
    have hr2_hi : dist x c₂ + R₂ ≤ 2 * R₂ + h := by linarith [(abs_le.mp hx₂).2]
    have habs : |2 * dist c₁ c₂ * (p_x - p_y)| ≤ 2 * h * (R₁ + R₂ + h) := by
      rw [h2d]
      calc |(dist x c₁ - R₁) * (dist x c₁ + R₁) - (dist x c₂ - R₂) * (dist x c₂ + R₂)|
          ≤ |(dist x c₁ - R₁) * (dist x c₁ + R₁)| + |(dist x c₂ - R₂) * (dist x c₂ + R₂)| :=
            abs_sub _ _
        _ = |dist x c₁ - R₁| * (dist x c₁ + R₁) + |dist x c₂ - R₂| * (dist x c₂ + R₂) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg hR₁pos.le),
              abs_of_nonneg (add_nonneg dist_nonneg hR₂pos.le)]
        _ ≤ h * (2 * R₁ + h) + h * (2 * R₂ + h) := by
            nlinarith [abs_nonneg (dist x c₁ - R₁), abs_nonneg (dist x c₂ - R₂)]
        _ = 2 * h * (R₁ + R₂ + h) := by ring
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * dist c₁ c₂)] at habs
    have h19 : 19 * (R₁ + R₂ + h) ≤ 39 * dist c₁ c₂ := by linarith
    nlinarith
  have hqy_ge : R₁ / 2 ≤ |q_y| := by
    have hcross_eq : planarCross (c₂ - c₁) (y - c₁) = planarCross (c₁ - y) (c₂ - y) := by
      simp only [planarCross_def, PiLp.sub_apply]; ring
    have hlag := planarCross_sq_add_inner_sq (c₁ - y) (c₂ - y)
    have hc1 : ‖c₁ - y‖ = R₁ := by rw [← dist_eq_norm, dist_comm, hy₁]
    have hc2 : ‖c₂ - y‖ = R₂ := by rw [← dist_eq_norm, dist_comm, hy₂]
    have hinner : inner ℝ (c₁ - y) (c₂ - y) = R₁ * R₂ * Real.cos (angle c₁ y c₂) := by
      have hcos := cos_angle_eq_inner_div c₁ y c₂
      rw [hc1, hc2] at hcos; rw [hcos]; field_simp [mul_ne_zero hR₁pos.ne' hR₂pos.ne']
    rw [← hcross_eq, hcross_y, hc1, hc2, hinner] at hlag
    exact crude_qy_ge_half hR₁pos hR₂pos hd_sq_hi hang (by linarith)
  have hqx_qy_nonneg : 0 ≤ q_x * q_y := by
    rw [hcross_x, hcross_y] at hside; nlinarith [sq_pos_of_pos hd_pos]
  have hq_diff : |q_x - q_y| ≤ (4524 / 361) * h :=
    crude_q_diff_le hh hR₁pos (by linarith) dist_nonneg hx₁
      (by rw [← norm_sq_eq_inner_sq_add_inner_rot90_sq hu (y - c₁), ← dist_eq_norm, hy₁])
      (by rw [← norm_sq_eq_inner_sq_add_inner_rot90_sq hu (x - c₁), ← dist_eq_norm])
      hp_diff hqy_ge hqx_qy_nonneg
  have hxy_sq : dist x y ^ 2 = (p_x - p_y) ^ 2 + (q_x - q_y) ^ 2 := by
    rw [dist_eq_norm, show x - y = (x - c₁) - (y - c₁) by abel,
      norm_sq_eq_inner_sq_add_inner_rot90_sq hu,
      inner_sub_left (x - c₁) (y - c₁) u, inner_sub_left (x - c₁) (y - c₁) (rot90 u)]
  have hxy_le : dist x y ≤ |p_x - p_y| + |q_x - q_y| := by
    have hsq : dist x y ^ 2 ≤ (|p_x - p_y| + |q_x - q_y|) ^ 2 := by
      calc dist x y ^ 2 = |p_x - p_y| ^ 2 + |q_x - q_y| ^ 2 := by
            rw [hxy_sq, sq_abs, sq_abs]
        _ ≤ (|p_x - p_y| + |q_x - q_y|) ^ 2 := by
            linarith [mul_nonneg (abs_nonneg (p_x - p_y)) (abs_nonneg (q_x - q_y))]
    exact le_of_sq_le_sq hsq (add_nonneg (abs_nonneg _) (abs_nonneg _))
  linarith

private lemma quadratic_bootstrap_step {Rmin h t : ℝ} (hh : 0 < h) (hRmin : 0 < Rmin)
    (hsmall : 19 * h ≤ Rmin) (hcrude : t ≤ 15 * h)
    (hquad : 0 ≤ t ^ 2 - Rmin * t + 2 * h * Rmin + h ^ 2) :
    t ≤ 2 * h + 8 * h ^ 2 / Rmin := by
  set a := 2 * h + 8 * h ^ 2 / Rmin; set b := 15 * h
  by_contra hgt; push Not at hgt
  have hba : 0 < b - a := by
    have : h ^ 2 / Rmin ≤ h / 19 := by
      rw [div_le_div_iff₀ hRmin (by norm_num : (0 : ℝ) < 19)]; nlinarith
    dsimp [a, b]; linarith
  have hfa : a ^ 2 - Rmin * a + 2 * h * Rmin + h ^ 2 < 0 := by
    have hmul : Rmin ^ 2 * (a ^ 2 - Rmin * a + 2 * h * Rmin + h ^ 2) =
        h ^ 2 * (-3 * Rmin ^ 2 + 32 * h * Rmin + 64 * h ^ 2) := by
      dsimp [a]; field_simp [hRmin.ne']; ring
    have hprod : Rmin ^ 2 * (a ^ 2 - Rmin * a + 2 * h * Rmin + h ^ 2) < 0 := by
      rw [hmul]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos hh) (by nlinarith)
    nlinarith [sq_pos_of_pos hRmin]
  have hfb : b ^ 2 - Rmin * b + 2 * h * Rmin + h ^ 2 < 0 := by dsimp [b]; nlinarith
  have hid : (b - a) * (t ^ 2 - Rmin * t + 2 * h * Rmin + h ^ 2) =
      (b - t) * (a ^ 2 - Rmin * a + 2 * h * Rmin + h ^ 2) +
        (t - a) * (b ^ 2 - Rmin * b + 2 * h * Rmin + h ^ 2) - (b - a) * (b - t) * (t - a) := by
    ring
  have h1 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ b - t) hfa.le
  have h2 := mul_neg_of_pos_of_neg (by linarith : 0 < t - a) hfb
  have h3 : 0 ≤ (b - a) * (b - t) * (t - a) :=
    mul_nonneg (mul_nonneg hba.le (by linarith)) (by linarith)
  linarith [mul_nonneg hba.le hquad]

private lemma dist_le_bootstrap_core {c₁ c₂ x y : EuclideanSpace ℝ (Fin 2)}
    {R₁ R₂ Rmin h : ℝ} (hh : 0 ≤ h) (hRmin : 0 < Rmin) (hR₁ : Rmin ≤ R₁) (hR₂ : Rmin ≤ R₂)
    (hsmall : 19 * h ≤ Rmin) (hy₁ : dist y c₁ = R₁) (hy₂ : dist y c₂ = R₂)
    (hx₁ : |dist x c₁ - R₁| ≤ h) (hx₂ : |dist x c₂ - R₂| ≤ h)
    (hang : |Real.cos (angle c₁ y c₂)| ≤ 1 / 2)
    (hside : 0 ≤ planarCross (c₂ - c₁) (x - c₁) * planarCross (c₂ - c₁) (y - c₁)) :
    dist x y ≤ 2 * h + 8 * h ^ 2 / Rmin := by
  have hcrude : dist x y ≤ 15 * h := by
    rcases le_total R₁ R₂ with hle | hle
    · exact crude_dist_le_15_mul_of_ordered hh hRmin hR₁ hle hsmall hy₁ hy₂ hx₁ hx₂ hang hside
    · have hside' : 0 ≤ planarCross (c₁ - c₂) (x - c₂) * planarCross (c₁ - c₂) (y - c₂) := by
        have h1 : planarCross (c₁ - c₂) (x - c₂) = -planarCross (c₂ - c₁) (x - c₁) := by
          simp only [planarCross_def, PiLp.sub_apply]; ring
        have h2 : planarCross (c₁ - c₂) (y - c₂) = -planarCross (c₂ - c₁) (y - c₁) := by
          simp only [planarCross_def, PiLp.sub_apply]; ring
        rw [h1, h2]; linarith
      exact crude_dist_le_15_mul_of_ordered hh hRmin hR₂ hle hsmall hy₂ hy₁ hx₂ hx₁
        (by rw [angle_comm]; exact hang) hside'
  rcases eq_or_lt_of_le hh with rfl | hhpos
  · rw [le_antisymm (by linarith) dist_nonneg]; positivity
  set t := dist x y
  have hR₁pos : 0 < R₁ := lt_of_lt_of_le hRmin hR₁
  have hR₂pos : 0 < R₂ := lt_of_lt_of_le hRmin hR₂
  set u₁ := R₁⁻¹ • (y - c₁); set u₂ := R₂⁻¹ • (y - c₂)
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₁pos.le), ← dist_eq_norm, hy₁,
      inv_mul_cancel₀ hR₁pos.ne']
  have hu₂ : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₂pos.le), ← dist_eq_norm, hy₂,
      inv_mul_cancel₀ hR₂pos.ne']
  have hcos_eq : inner ℝ u₁ u₂ = Real.cos (angle c₁ y c₂) := by
    rw [cos_angle_eq_inner_div, show c₁ - y = -(y - c₁) by abel, show c₂ - y = -(y - c₂) by abel,
      inner_neg_neg, norm_neg, norm_neg, ← dist_eq_norm, ← dist_eq_norm, hy₁, hy₂]
    dsimp [u₁, u₂]; rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hinner_bound : ∀ {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ},
      Rmin ≤ R → dist y c = R → |dist x c - R| ≤ h →
      |inner ℝ (x - y) (R⁻¹ • (y - c))| ≤ h + (h ^ 2 + t ^ 2) / (2 * Rmin) := by
    intro c R hR hyc hxc
    have hRpos : 0 < R := lt_of_lt_of_le hRmin hR
    have hsq : dist x c ^ 2 = t ^ 2 + 2 * inner ℝ (x - y) (y - c) + R ^ 2 := by
      rw [dist_eq_norm, show x - c = (x - y) + (y - c) by abel, norm_add_sq_real,
        ← dist_eq_norm, ← dist_eq_norm, hyc]
    have hdiv : inner ℝ (x - y) (R⁻¹ • (y - c)) =
        (dist x c - R) + ((dist x c - R) ^ 2 - t ^ 2) / (2 * R) := by
      rw [real_inner_smul_right]; field_simp [hRpos.ne']; linarith
    have hdiff_abs : |(dist x c - R) ^ 2 - t ^ 2| ≤ h ^ 2 + t ^ 2 := by
      have : (dist x c - R) ^ 2 ≤ h ^ 2 := by
        rw [← sq_abs (dist x c - R)]; nlinarith [abs_nonneg (dist x c - R)]
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (dist x c - R), sq_nonneg t]
    have hfrac : |((dist x c - R) ^ 2 - t ^ 2) / (2 * R)| ≤ (h ^ 2 + t ^ 2) / (2 * Rmin) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * R)]
      exact (div_le_div_of_nonneg_right hdiff_abs (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    rw [hdiv]; linarith [abs_add_le (dist x c - R) (((dist x c - R) ^ 2 - t ^ 2) / (2 * R))]
  have ht_le : t ≤ 2 * (h + (h ^ 2 + t ^ 2) / (2 * Rmin)) := by
    rw [show t = ‖x - y‖ from dist_eq_norm x y]
    exact norm_le_two_mul_of_abs_inner_le hu₁ hu₂ (by positivity) (by rw [hcos_eq]; exact hang)
      (hinner_bound hR₁ hy₁ hx₁) (hinner_bound hR₂ hy₂ hx₂)
  have hquad : 0 ≤ t ^ 2 - Rmin * t + 2 * h * Rmin + h ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left ht_le hRmin.le
    have : Rmin * (2 * (h + (h ^ 2 + t ^ 2) / (2 * Rmin))) = 2 * h * Rmin + h ^ 2 + t ^ 2 := by
      field_simp [hRmin.ne']; ring
    linarith
  exact quadratic_bootstrap_step hhpos hRmin hsmall hcrude hquad

/-- Quantitative two-annulus ("squarelike rhombus") intersection bound when the intersection angle
at the exact circle intersection point `y` lies in `[π / 3, 2 * π / 3]`. -/
theorem dist_le_of_annulus_inter_angle_right {c₁ c₂ x y : EuclideanSpace ℝ (Fin 2)}
    {R₁ R₂ Rmin h : ℝ} (hh : 0 ≤ h) (hRmin : 0 < Rmin) (hR₁ : Rmin ≤ R₁) (hR₂ : Rmin ≤ R₂)
    (hsmall : 20 * h ≤ Rmin) (hy₁ : dist y c₁ = R₁) (hy₂ : dist y c₂ = R₂)
    (hx₁ : |dist x c₁ - R₁| ≤ h) (hx₂ : |dist x c₂ - R₂| ≤ h)
    (hlo : π / 3 ≤ angle c₁ y c₂) (hhi : angle c₁ y c₂ ≤ 2 * π / 3)
    (hside : 0 ≤ planarCross (c₂ - c₁) (x - c₁) * planarCross (c₂ - c₁) (y - c₁)) :
    dist x y ≤ 2 * h + 18 * h ^ 2 / Rmin := by
  have hcore := dist_le_bootstrap_core hh hRmin hR₁ hR₂ (by linarith) hy₁ hy₂ hx₁ hx₂
    (abs_cos_le_half_of_angle_mem hlo hhi) hside
  linarith [div_le_div_of_nonneg_right (by nlinarith : 8 * h ^ 2 ≤ 18 * h ^ 2) hRmin.le]

/-- Quantitative two-annulus ("squarelike rhombus") intersection bound when the angle at the
perturbed point `x` lies in `[π / 3, 2 * π / 3]`. -/
theorem dist_le_of_annulus_inter_angle_left {c₁ c₂ x y : EuclideanSpace ℝ (Fin 2)}
    {R₁ R₂ Rmin h : ℝ} (hh : 0 ≤ h) (hRmin : 0 < Rmin) (hR₁ : Rmin ≤ R₁) (hR₂ : Rmin ≤ R₂)
    (hsmall : 20 * h ≤ Rmin) (hy₁ : dist y c₁ = R₁) (hy₂ : dist y c₂ = R₂)
    (hx₁ : |dist x c₁ - R₁| ≤ h) (hx₂ : |dist x c₂ - R₂| ≤ h)
    (hlo : π / 3 ≤ angle c₁ x c₂) (hhi : angle c₁ x c₂ ≤ 2 * π / 3)
    (hside : 0 ≤ planarCross (c₂ - c₁) (x - c₁) * planarCross (c₂ - c₁) (y - c₁)) :
    dist x y ≤ 2 * h + 18 * h ^ 2 / Rmin := by
  set Rmin' := (19 / 20) * Rmin
  have hcore := dist_le_bootstrap_core hh (by positivity : 0 < Rmin')
    (by dsimp [Rmin']; linarith [(abs_le.mp hx₁).1])
    (by dsimp [Rmin']; linarith [(abs_le.mp hx₂).1])
    (by dsimp [Rmin']; linarith) rfl rfl
    (by rw [hy₁, abs_sub_comm]; exact hx₁) (by rw [hy₂, abs_sub_comm]; exact hx₂)
    (abs_cos_le_half_of_angle_mem hlo hhi) (by linarith)
  rw [dist_comm] at hcore
  have hmono : 8 * h ^ 2 / Rmin' ≤ 18 * h ^ 2 / Rmin := by
    dsimp [Rmin']; rw [div_le_div_iff₀ (by positivity) hRmin]; nlinarith
  linarith

/-- Under the squarelike two-annulus hypotheses at `x`, the two target circles centered at `c₁`
and `c₂` with radii `R₁, R₂` have distinct centers and automatically intersect. -/
theorem circle_inter_conditions_of_annulus_angle {c₁ c₂ x : EuclideanSpace ℝ (Fin 2)}
    {R₁ R₂ Rmin h : ℝ} (hh : 0 ≤ h) (hRmin : 0 < Rmin) (hR₁ : Rmin ≤ R₁) (hR₂ : Rmin ≤ R₂)
    (hsmall : 20 * h ≤ Rmin) (hx₁ : |dist x c₁ - R₁| ≤ h) (hx₂ : |dist x c₂ - R₂| ≤ h)
    (hlo : π / 3 ≤ angle c₁ x c₂) (hhi : angle c₁ x c₂ ≤ 2 * π / 3) :
    c₁ ≠ c₂ ∧ |R₁ - R₂| ≤ dist c₁ c₂ ∧ dist c₁ c₂ ≤ R₁ + R₂ := by
  set r₁ := dist x c₁; set r₂ := dist x c₂; set c := Real.cos (angle c₁ x c₂)
  have hr₁ : (19 / 20) * Rmin ≤ r₁ := by linarith [(abs_le.mp hx₁).1]
  have hr₂ : (19 / 20) * Rmin ≤ r₂ := by linarith [(abs_le.mp hx₂).1]
  have hr₁pos : 0 < r₁ := by linarith
  have hr₂pos : 0 < r₂ := by linarith
  have hprod : 0 < r₁ * r₂ := mul_pos hr₁pos hr₂pos
  have hang := abs_cos_le_half_of_angle_mem hlo hhi
  have hclo := (abs_le.mp hang).1; have hchi := (abs_le.mp hang).2
  have hlaw : dist c₁ c₂ ^ 2 = r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * c :=
    law_of_cosines_planar c₁ c₂ x hr₁pos.ne' hr₂pos.ne'
  have hd_pos : 0 < dist c₁ c₂ := by
    have : 0 < dist c₁ c₂ ^ 2 := by nlinarith [sq_nonneg (r₁ - r₂)]
    nlinarith [dist_nonneg (x := c₁) (y := c₂)]
  have h19r1 : 19 * h ≤ r₁ := by linarith
  have h19r2 : 19 * h ≤ r₂ := by linarith
  refine ⟨dist_pos.mp hd_pos, ?_, ?_⟩
  · have hRdiff : |R₁ - R₂| ≤ |r₁ - r₂| + 2 * h := by
      rw [show R₁ - R₂ = (r₁ - r₂) - (r₁ - R₁) + (r₂ - R₂) by ring]
      linarith [abs_add_le ((r₁ - r₂) - (r₁ - R₁)) (r₂ - R₂), abs_sub (r₁ - r₂) (r₁ - R₁)]
    have habs_le : |r₁ - r₂| ≤ r₁ + r₂ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : (|r₁ - r₂| + 2 * h) ^ 2 ≤ dist c₁ c₂ ^ 2 := by
      have h1 : (r₁ - r₂) ^ 2 + r₁ * r₂ ≤ dist c₁ c₂ ^ 2 := by nlinarith
      have h2 : 4 * h * (r₁ + r₂) + 4 * h ^ 2 ≤ r₁ * r₂ := by nlinarith
      nlinarith [sq_abs (r₁ - r₂)]
    nlinarith [abs_nonneg (r₁ - r₂), dist_nonneg (x := c₁) (y := c₂)]
  · have hRsum : r₁ + r₂ - 2 * h ≤ R₁ + R₂ := by linarith [(abs_le.mp hx₁).2, (abs_le.mp hx₂).2]
    have hsq : dist c₁ c₂ ^ 2 ≤ (r₁ + r₂ - 2 * h) ^ 2 := by
      have h1 : dist c₁ c₂ ^ 2 ≤ r₁ ^ 2 + r₂ ^ 2 + r₁ * r₂ := by nlinarith
      have h2 : 4 * h * (r₁ + r₂) ≤ r₁ * r₂ := by nlinarith
      nlinarith
    nlinarith [dist_nonneg (x := c₁) (y := c₂)]

/-- Quantitative two-annulus error bound to `circleInterPos c₁ c₂ R₁ R₂` when `x` lies in the
nonnegative half-plane relative to `c₂ - c₁`. -/
theorem dist_circleInterPos_le_of_annulus_angle {c₁ c₂ x : EuclideanSpace ℝ (Fin 2)}
    {R₁ R₂ Rmin h : ℝ} (hh : 0 ≤ h) (hRmin : 0 < Rmin) (hR₁ : Rmin ≤ R₁) (hR₂ : Rmin ≤ R₂)
    (hsmall : 20 * h ≤ Rmin) (hx₁ : |dist x c₁ - R₁| ≤ h) (hx₂ : |dist x c₂ - R₂| ≤ h)
    (hlo : π / 3 ≤ angle c₁ x c₂) (hhi : angle c₁ x c₂ ≤ 2 * π / 3)
    (hside : 0 ≤ planarCross (c₂ - c₁) (x - c₁)) :
    dist x (circleInterPos c₁ c₂ R₁ R₂) ≤ 2 * h + 18 * h ^ 2 / Rmin := by
  obtain ⟨hne, hlo_d, hhi_d⟩ :=
    circle_inter_conditions_of_annulus_angle hh hRmin hR₁ hR₂ hsmall hx₁ hx₂ hlo hhi
  exact dist_le_of_annulus_inter_angle_left hh hRmin hR₁ hR₂ hsmall
    (dist_circleInterPos_left hne (hRmin.le.trans hR₁) (hRmin.le.trans hR₂) hlo_d hhi_d)
    (dist_circleInterPos_right hne (hRmin.le.trans hR₁) (hRmin.le.trans hR₂) hlo_d hhi_d)
    hx₁ hx₂ hlo hhi (mul_nonneg hside (planarCross_circleInterPos_nonneg hne R₁ R₂))

/-- Quantitative two-annulus error bound to `circleInterNeg c₁ c₂ R₁ R₂` when `x` lies in the
nonpositive half-plane relative to `c₂ - c₁`. -/
theorem dist_circleInterNeg_le_of_annulus_angle {c₁ c₂ x : EuclideanSpace ℝ (Fin 2)}
    {R₁ R₂ Rmin h : ℝ} (hh : 0 ≤ h) (hRmin : 0 < Rmin) (hR₁ : Rmin ≤ R₁) (hR₂ : Rmin ≤ R₂)
    (hsmall : 20 * h ≤ Rmin) (hx₁ : |dist x c₁ - R₁| ≤ h) (hx₂ : |dist x c₂ - R₂| ≤ h)
    (hlo : π / 3 ≤ angle c₁ x c₂) (hhi : angle c₁ x c₂ ≤ 2 * π / 3)
    (hside : planarCross (c₂ - c₁) (x - c₁) ≤ 0) :
    dist x (circleInterNeg c₁ c₂ R₁ R₂) ≤ 2 * h + 18 * h ^ 2 / Rmin := by
  obtain ⟨hne, hlo_d, hhi_d⟩ :=
    circle_inter_conditions_of_annulus_angle hh hRmin hR₁ hR₂ hsmall hx₁ hx₂ hlo hhi
  exact dist_le_of_annulus_inter_angle_left hh hRmin hR₁ hR₂ hsmall
    (dist_circleInterNeg_left hne (hRmin.le.trans hR₁) (hRmin.le.trans hR₂) hlo_d hhi_d)
    (dist_circleInterNeg_right hne (hRmin.le.trans hR₁) (hRmin.le.trans hR₂) hlo_d hhi_d)
    hx₁ hx₂ hlo hhi
    (mul_nonneg_of_nonpos_of_nonpos hside (planarCross_circleInterNeg_nonpos hne R₁ R₂))

/-- Zero-perturbation edge case: when `h = 0` under the two-annulus intersection hypotheses,
`dist x y = 0`. -/
theorem dist_eq_zero_of_annulus_inter_zero {c₁ c₂ x y : EuclideanSpace ℝ (Fin 2)}
    {R₁ R₂ Rmin : ℝ} (hRmin : 0 < Rmin) (hR₁ : Rmin ≤ R₁) (hR₂ : Rmin ≤ R₂)
    (hy₁ : dist y c₁ = R₁) (hy₂ : dist y c₂ = R₂)
    (hx₁ : dist x c₁ = R₁) (hx₂ : dist x c₂ = R₂)
    (hlo : π / 3 ≤ angle c₁ y c₂) (hhi : angle c₁ y c₂ ≤ 2 * π / 3)
    (hside : 0 ≤ planarCross (c₂ - c₁) (x - c₁) * planarCross (c₂ - c₁) (y - c₁)) :
    dist x y = 0 := by
  have hle := dist_le_of_annulus_inter_angle_right (h := 0) le_rfl hRmin hR₁ hR₂
    (by linarith) hy₁ hy₂ (by simp [hx₁]) (by simp [hx₂]) hlo hhi hside
  norm_num at hle; rw [hle, dist_self]

end AnnulusRhombus

/-! ### Section 5: Square Quarter-Proximity and Corner-Pair Angle Theorems -/

section SquareQuarterAndAngles

private lemma sqrt_diff_anti_z {a b z₁ z₂ : ℝ} (hab : 0 ≤ a ^ 2 - b ^ 2) (ha : 0 < a)
    (hz : z₁ ^ 2 ≤ z₂ ^ 2) :
    Real.sqrt (a ^ 2 + z₂ ^ 2) - Real.sqrt (b ^ 2 + z₂ ^ 2) ≤
      Real.sqrt (a ^ 2 + z₁ ^ 2) - Real.sqrt (b ^ 2 + z₁ ^ 2) := by
  set A := Real.sqrt (a ^ 2 + z₂ ^ 2); set B := Real.sqrt (b ^ 2 + z₂ ^ 2)
  set C := Real.sqrt (a ^ 2 + z₁ ^ 2); set D := Real.sqrt (b ^ 2 + z₁ ^ 2)
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have hCA : C ≤ A := Real.sqrt_le_sqrt (by linarith)
  have hDB : D ≤ B := Real.sqrt_le_sqrt (by linarith)
  have h1 : (A - B) * (A + B) = a ^ 2 - b ^ 2 := by
    have : A ^ 2 = a ^ 2 + z₂ ^ 2 := Real.sq_sqrt (by positivity)
    have : B ^ 2 = b ^ 2 + z₂ ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have h2 : (C - D) * (C + D) = a ^ 2 - b ^ 2 := by
    have : C ^ 2 = a ^ 2 + z₁ ^ 2 := Real.sq_sqrt (by positivity)
    have : D ^ 2 = b ^ 2 + z₁ ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have hAB : 0 < A + B := by linarith [Real.sqrt_nonneg (b ^ 2 + z₂ ^ 2)]
  have hCD : 0 < C + D := by linarith [Real.sqrt_nonneg (b ^ 2 + z₁ ^ 2)]
  have hAB0 : 0 ≤ A - B := by nlinarith
  nlinarith

/-- Adjacent quarter-square difference minimization: for `x ∈ [-L/2, 0] × [-L/2, 0]` with
`x 0 ≤ -r`, `dist x (L/2, -L/2) - dist x (-L/2, -L/2)` is minimized at `(-r, 0)`. -/
theorem quarterSquare_adj_dist_sub_ge {L r : ℝ} (hL : 0 < L) (hr0 : 0 ≤ r) (hrL : r ≤ L / 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0_lo : -(L / 2) ≤ x 0) (hx0_hi : x 0 ≤ -r)
    (hx1_lo : -(L / 2) ≤ x 1) (hx1_hi : x 1 ≤ 0) :
    dist (WithLp.toLp 2 ![-r, 0]) (WithLp.toLp 2 ![L / 2, -(L / 2)]) -
        dist (WithLp.toLp 2 ![-r, 0]) (WithLp.toLp 2 ![-(L / 2), -(L / 2)]) ≤
      dist x (WithLp.toLp 2 ![L / 2, -(L / 2)]) -
        dist x (WithLp.toLp 2 ![-(L / 2), -(L / 2)]) := by
  simp only [fin2_dist_eq_sqrt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set s := -x 0; set z := x 1 + L / 2
  have hs_lo : r ≤ s := by dsimp [s]; linarith
  have hs_hi : s ≤ L / 2 := by dsimp [s]; linarith
  have hz_lo : 0 ≤ z := by dsimp [z]; linarith
  have hz_hi : z ≤ L / 2 := by dsimp [z]; linarith
  rw [show (x 0 - L / 2) ^ 2 + (x 1 - -(L / 2)) ^ 2 = (L / 2 + s) ^ 2 + z ^ 2 by
      dsimp [s, z]; ring,
    show (x 0 - -(L / 2)) ^ 2 + (x 1 - -(L / 2)) ^ 2 = (L / 2 - s) ^ 2 + z ^ 2 by
      dsimp [s, z]; ring,
    show (-r - L / 2) ^ 2 + (0 - -(L / 2)) ^ 2 = (L / 2 + r) ^ 2 + (L / 2) ^ 2 by ring,
    show (-r - -(L / 2)) ^ 2 + (0 - -(L / 2)) ^ 2 = (L / 2 - r) ^ 2 + (L / 2) ^ 2 by ring]
  have h1 := Real.sqrt_le_sqrt (show (L / 2 + r) ^ 2 + z ^ 2 ≤ (L / 2 + s) ^ 2 + z ^ 2 by nlinarith)
  have h2 := Real.sqrt_le_sqrt (show (L / 2 - s) ^ 2 + z ^ 2 ≤ (L / 2 - r) ^ 2 + z ^ 2 by nlinarith)
  have h3 := sqrt_diff_anti_z (a := L / 2 + r) (b := L / 2 - r) (z₁ := z) (z₂ := L / 2)
    (by nlinarith) (by linarith) (by nlinarith)
  linarith

/-- Opposite quarter-square difference minimization: for `x ∈ [-L/2, 0] × [0, L/2]` with
`r ≤ dist x 0`, `dist x (L/2, -L/2) - dist x (-L/2, L/2)` is minimized at `(-r, 0)`. -/
theorem quarterSquare_opp_dist_sub_ge {L r : ℝ} (hL : 0 < L) (hr0 : 0 ≤ r) (hrL : r ≤ L / 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0_lo : -(L / 2) ≤ x 0) (hx0_hi : x 0 ≤ 0)
    (hx1_lo : 0 ≤ x 1) (hx1_hi : x 1 ≤ L / 2) (hdist : r ≤ dist x 0) :
    dist (WithLp.toLp 2 ![-r, 0]) (WithLp.toLp 2 ![L / 2, -(L / 2)]) -
        dist (WithLp.toLp 2 ![-r, 0]) (WithLp.toLp 2 ![-(L / 2), L / 2]) ≤
      dist x (WithLp.toLp 2 ![L / 2, -(L / 2)]) -
        dist x (WithLp.toLp 2 ![-(L / 2), L / 2]) := by
  simp only [fin2_dist_eq_sqrt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set a := -x 0; set b := x 1
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have haL : a ≤ L / 2 := by dsimp [a]; linarith
  have hrho_sq : dist x 0 ^ 2 = a ^ 2 + b ^ 2 := by rw [fin2_dist_sq_eq]; simp [a, b]
  rw [show (x 0 - L / 2) ^ 2 + (x 1 - -(L / 2)) ^ 2 = (L / 2 + a) ^ 2 + (L / 2 + b) ^ 2 by
      dsimp [a, b]; ring,
    show (x 0 - -(L / 2)) ^ 2 + (x 1 - L / 2) ^ 2 = (L / 2 - a) ^ 2 + (L / 2 - b) ^ 2 by
      dsimp [a, b]; ring,
    show (-r - L / 2) ^ 2 + (0 - -(L / 2)) ^ 2 = L ^ 2 / 2 + r ^ 2 + L * r by ring,
    show (-r - -(L / 2)) ^ 2 + (0 - L / 2) ^ 2 = L ^ 2 / 2 + r ^ 2 - L * r by ring]
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := (0 : EuclideanSpace ℝ (Fin 2)))) with h0 | hpos
  · rw [show r = 0 by linarith, show a = 0 by nlinarith, show b = 0 by nlinarith]; ring_nf; rfl
  · set t := r / dist x 0; set a' := t * a; set b' := t * b
    have ht0 : 0 ≤ t := div_nonneg hr0 hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr hdist
    have ha'0 : 0 ≤ a' := mul_nonneg ht0 ha0; have hb'0 : 0 ≤ b' := mul_nonneg ht0 hx1_lo
    have ha'le : a' ≤ a := mul_le_of_le_one_left ha0 ht1
    have hb'le : b' ≤ b := mul_le_of_le_one_left hx1_lo ht1
    have hcirc : a' ^ 2 + b' ^ 2 = r ^ 2 := by
      have : a' ^ 2 + b' ^ 2 = t ^ 2 * (a ^ 2 + b ^ 2) := by dsimp [a', b']; ring
      rw [this, ← hrho_sq]; dsimp [t]; field_simp [hpos.ne']
    have hsum_ge : r ≤ a' + b' := by
      have : r ^ 2 ≤ (a' + b') ^ 2 := by nlinarith [mul_nonneg ha'0 hb'0]
      nlinarith
    have h1 : Real.sqrt (L ^ 2 / 2 + r ^ 2 + L * r) ≤
        Real.sqrt ((L / 2 + a) ^ 2 + (L / 2 + b) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have h2 : Real.sqrt ((L / 2 - a) ^ 2 + (L / 2 - b) ^ 2) ≤
        Real.sqrt (L ^ 2 / 2 + r ^ 2 - L * r) := Real.sqrt_le_sqrt (by nlinarith)
    linarith

/-- By horizontal reflection symmetry, the reference point `(-r, 0)` is equidistant from the two
left corners `(-L/2, L/2)` and `(-L/2, -L/2)`. -/
theorem quarterSquare_ref_dist_eq (L r : ℝ) :
    dist (WithLp.toLp 2 ![-r, 0]) (WithLp.toLp 2 ![-(L / 2), L / 2]) =
      dist (WithLp.toLp 2 ![-r, 0]) (WithLp.toLp 2 ![-(L / 2), -(L / 2)]) := by
  simp only [fin2_dist_eq_sqrt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  congr 1; ring

/-- Sharp closed-form lower bound on the quarter-square reference gap:
`dist (-r, 0) (L/2, -L/2) - dist (-r, 0) (-L/2, -L/2) ≥ √2 * r / √(1 + 2 * (r / L) ^ 2)`. -/
theorem quarterSquare_ref_gap_ge_div_sqrt {L r : ℝ} (hL : 0 < L) (hr0 : 0 ≤ r) :
    Real.sqrt 2 * r / Real.sqrt (1 + 2 * (r / L) ^ 2) ≤
      dist (WithLp.toLp 2 ![-r, 0]) (WithLp.toLp 2 ![L / 2, -(L / 2)]) -
        dist (WithLp.toLp 2 ![-r, 0]) (WithLp.toLp 2 ![-(L / 2), -(L / 2)]) := by
  simp only [fin2_dist_eq_sqrt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set A := Real.sqrt ((-r - L / 2) ^ 2 + (0 - -(L / 2)) ^ 2)
  set B := Real.sqrt ((-r - -(L / 2)) ^ 2 + (0 - -(L / 2)) ^ 2)
  have hA2 : A ^ 2 = L ^ 2 / 2 + L * r + r ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
  have hB2 : B ^ 2 = L ^ 2 / 2 - L * r + r ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
  have hAB_pos : 0 < A + B := by
    linarith [Real.sqrt_pos.mpr (by nlinarith : 0 < (-r - L / 2) ^ 2 + (0 - -(L / 2)) ^ 2),
      Real.sqrt_nonneg ((-r - -(L / 2)) ^ 2 + (0 - -(L / 2)) ^ 2)]
  have hprod : (A - B) * (A + B) = 2 * L * r := by nlinarith
  have hcs : A + B ≤ Real.sqrt 2 * L * Real.sqrt (1 + 2 * (r / L) ^ 2) := by
    have hsq : (A + B) ^ 2 ≤ (Real.sqrt 2 * L * Real.sqrt (1 + 2 * (r / L) ^ 2)) ^ 2 := by
      have h1 : (A + B) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (A - B)]
      have h2 : (Real.sqrt 2 * L * Real.sqrt (1 + 2 * (r / L) ^ 2)) ^ 2 =
          2 * (L ^ 2 + 2 * r ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
        field_simp [hL.ne']
      nlinarith
    nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hL.le)
      (Real.sqrt_nonneg (1 + 2 * (r / L) ^ 2))]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hmul : (A - B) * Real.sqrt (1 + 2 * (r / L) ^ 2) * (A + B) =
      2 * L * r * Real.sqrt (1 + 2 * (r / L) ^ 2) := by rw [mul_right_comm, hprod]
  have hmul2 := mul_le_mul_of_nonneg_left hcs (mul_nonneg (Real.sqrt_nonneg 2) hr0)
  have hsq2 : Real.sqrt 2 * r * (Real.sqrt 2 * L * Real.sqrt (1 + 2 * (r / L) ^ 2)) =
      2 * L * r * Real.sqrt (1 + 2 * (r / L) ^ 2) := by
    calc Real.sqrt 2 * r * (Real.sqrt 2 * L * Real.sqrt (1 + 2 * (r / L) ^ 2))
        = (Real.sqrt 2 * Real.sqrt 2) * L * r * Real.sqrt (1 + 2 * (r / L) ^ 2) := by ring
      _ = 2 * L * r * Real.sqrt (1 + 2 * (r / L) ^ 2) := by rw [Real.mul_self_sqrt (by norm_num)]
  nlinarith

/-- Quadratic-denominator lower bound on the quarter-square reference gap:
`dist (-r, 0) (L/2, -L/2) - dist (-r, 0) (-L/2, -L/2) ≥ √2 * r / √(1 + 2(r/L) + 2(r/L)²)`. -/
theorem quarterSquare_ref_gap_ge_div_sqrt_quad {L r : ℝ} (hL : 0 < L) (hr0 : 0 ≤ r) :
    Real.sqrt 2 * r / Real.sqrt (1 + 2 * (r / L) + 2 * (r / L) ^ 2) ≤
      dist (WithLp.toLp 2 ![-r, 0]) (WithLp.toLp 2 ![L / 2, -(L / 2)]) -
        dist (WithLp.toLp 2 ![-r, 0]) (WithLp.toLp 2 ![-(L / 2), -(L / 2)]) := by
  refine le_trans ?_ (quarterSquare_ref_gap_ge_div_sqrt hL hr0)
  apply div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
  exact Real.sqrt_le_sqrt (by linarith [div_nonneg hr0 hL.le])

/-- Linear-error lower bound on the quarter-square reference gap:
`dist (-r, 0) (L/2, -L/2) - dist (-r, 0) (-L/2, -L/2) ≥ √2 * r - 4 * r ^ 2 / L`
for `0 ≤ r ≤ L / 2`. -/
theorem quarterSquare_ref_gap_ge_sub {L r : ℝ} (hL : 0 < L) (hr0 : 0 ≤ r) (hrL : r ≤ L / 2) :
    Real.sqrt 2 * r - 4 * r ^ 2 / L ≤
      dist (WithLp.toLp 2 ![-r, 0]) (WithLp.toLp 2 ![L / 2, -(L / 2)]) -
        dist (WithLp.toLp 2 ![-r, 0]) (WithLp.toLp 2 ![-(L / 2), -(L / 2)]) := by
  have hgap := quarterSquare_ref_gap_ge_div_sqrt hL hr0
  set u := r / L
  have hu0 : 0 ≤ u := div_nonneg hr0 hL.le
  have hu_le : u ≤ 1 / 2 := (div_le_iff₀ hL).mpr (by linarith)
  have hden_pos : 0 < Real.sqrt (1 + 2 * u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hfrac : Real.sqrt 2 * r * (1 - u ^ 2) ≤ Real.sqrt 2 * r / Real.sqrt (1 + 2 * u ^ 2) := by
    rw [le_div_iff₀ hden_pos]
    have hsqrt_le : (1 - u ^ 2) * Real.sqrt (1 + 2 * u ^ 2) ≤ 1 := by
      have hsq : ((1 - u ^ 2) * Real.sqrt (1 + 2 * u ^ 2)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hfac : 1 - (1 - u ^ 2) ^ 2 * (1 + 2 * u ^ 2) = u ^ 4 * (3 - 2 * u ^ 2) := by ring
        have hnn : 0 ≤ u ^ 4 * (3 - 2 * u ^ 2) := mul_nonneg (by positivity) (by nlinarith)
        linarith
      nlinarith [mul_nonneg (by nlinarith : 0 ≤ 1 - u ^ 2) hden_pos.le]
    calc Real.sqrt 2 * r * (1 - u ^ 2) * Real.sqrt (1 + 2 * u ^ 2)
        = Real.sqrt 2 * r * ((1 - u ^ 2) * Real.sqrt (1 + 2 * u ^ 2)) := by ring
      _ ≤ Real.sqrt 2 * r * 1 := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = Real.sqrt 2 * r := mul_one _
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    have : Real.sqrt 2 ^ 2 ≤ 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have herr : Real.sqrt 2 * r * u ^ 2 ≤ 4 * r ^ 2 / L := by
    rw [show Real.sqrt 2 * r * u ^ 2 = Real.sqrt 2 * u * (r ^ 2 / L) by
        dsimp [u]; field_simp [hL.ne'],
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith

/-- Scale-invariant far-corner sum bound: any point `x ∈ [-L/2, L/2]²` at distance at least
`2 * L / √3` from `(-L/2, -L/2)` satisfies `L / √3 ≤ x 0 + x 1`. -/
theorem square_sum_ge_div_sqrt_three_of_dist_corner_ge {L : ℝ} (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx0_lo : -(L / 2) ≤ x 0) (hx0_hi : x 0 ≤ L / 2)
    (hx1_lo : -(L / 2) ≤ x 1) (hx1_hi : x 1 ≤ L / 2)
    (hdist : 2 * L / Real.sqrt 3 ≤ dist x (WithLp.toLp 2 ![-(L / 2), -(L / 2)])) :
    L / Real.sqrt 3 ≤ x 0 + x 1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hd2 : 4 * L ^ 2 / 3 ≤ (x 0 + L / 2) ^ 2 + (x 1 + L / 2) ^ 2 := by
    have h1 : (2 * L / Real.sqrt 3) ^ 2 ≤ dist x (WithLp.toLp 2 ![-(L / 2), -(L / 2)]) ^ 2 := by
      nlinarith [div_nonneg (by linarith : (0 : ℝ) ≤ 2 * L) h3pos.le]
    rw [fin2_dist_sq_eq] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_neg_eq_add] at h1
    rw [show (2 * L / Real.sqrt 3) ^ 2 = 4 * L ^ 2 / 3 by rw [div_pow, mul_pow, hsq3]; ring] at h1
    exact h1
  have hpos_sum : 0 < x 0 + x 1 := by
    by_contra hle; push Not at hle
    nlinarith [mul_nonneg (by linarith : 0 ≤ x 0 + L / 2) (by linarith : 0 ≤ x 1 + L / 2)]
  have hprod : 0 ≤ (L / 2 - x 0) * (L / 2 - x 1) := mul_nonneg (by linarith) (by linarith)
  have hsq_sum : (L / Real.sqrt 3) ^ 2 ≤ (x 0 + x 1) ^ 2 := by
    rw [div_pow, hsq3]; nlinarith
  nlinarith [div_nonneg hL.le h3pos.le]

private lemma diag_angle_poly_nonneg {L s d : ℝ} (hs2 : L ^ 2 / 3 ≤ s ^ 2)
    (hsd : s ^ 2 + d ^ 2 ≤ L ^ 2) :
    4 * ((s ^ 2 + d ^ 2 - L ^ 2) / 2) ^ 2 ≤
      ((s ^ 2 + (d + L) ^ 2) / 2) * ((s ^ 2 + (d - L) ^ 2) / 2) := by
  have hpoly : 4 * (((s ^ 2 + (d + L) ^ 2) / 2) * ((s ^ 2 + (d - L) ^ 2) / 2) -
      4 * ((s ^ 2 + d ^ 2 - L ^ 2) / 2) ^ 2) =
      4 * L ^ 2 * s ^ 2 - 3 * (L ^ 2 - s ^ 2 - d ^ 2) ^ 2 := by ring
  have hsq_le : (L ^ 2 - s ^ 2 - d ^ 2) ^ 2 ≤ (L ^ 2 - s ^ 2) ^ 2 := by nlinarith [sq_nonneg d]
  have hfact : 4 * L ^ 2 * s ^ 2 - 3 * (L ^ 2 - s ^ 2) ^ 2 =
      (3 * s ^ 2 - L ^ 2) * (3 * L ^ 2 - s ^ 2) := by ring
  have hfac_nn : 0 ≤ (3 * s ^ 2 - L ^ 2) * (3 * L ^ 2 - s ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg d])
  linarith

/-- Scale-invariant far-corner diagonal angle theorem: for every `x ∈ [-L/2, L/2]²` with
`L / √3 ≤ x 0 + x 1`, the angle subtended by `(-L/2, L/2)` and `(L/2, -L/2)` at `x` lies in
`[π / 2, 2 * π / 3]`. -/
theorem square_diag_angle_mem_of_sum_ge {L : ℝ} (hL : 0 < L) {x : EuclideanSpace ℝ (Fin 2)}
    (hx0_lo : -(L / 2) ≤ x 0) (hx0_hi : x 0 ≤ L / 2)
    (hx1_lo : -(L / 2) ≤ x 1) (hx1_hi : x 1 ≤ L / 2)
    (hsum : L / Real.sqrt 3 ≤ x 0 + x 1) :
    π / 2 ≤ angle (WithLp.toLp 2 ![-(L / 2), L / 2]) x (WithLp.toLp 2 ![L / 2, -(L / 2)]) ∧
      angle (WithLp.toLp 2 ![-(L / 2), L / 2]) x (WithLp.toLp 2 ![L / 2, -(L / 2)]) ≤
        2 * π / 3 := by
  set c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(L / 2), L / 2]
  set c₄ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![L / 2, -(L / 2)]
  set s := x 0 + x 1; set d := x 0 - x 1
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_pos : 0 < s := lt_of_lt_of_le (div_pos hL h3pos) hsum
  have hs2 : L ^ 2 / 3 ≤ s ^ 2 := by
    have h1 : (L / Real.sqrt 3) ^ 2 ≤ s ^ 2 := by nlinarith [div_nonneg hL.le h3pos.le]
    rwa [div_pow, Real.sq_sqrt (by norm_num)] at h1
  have hinner : inner ℝ (c₂ - x) (c₄ - x) = (s ^ 2 + d ^ 2 - L ^ 2) / 2 := by
    rw [fin2_inner_eq]; simp [c₂, c₄, s, d]; ring
  have hsd_le : s ^ 2 + d ^ 2 ≤ L ^ 2 := by
    have : s ^ 2 + d ^ 2 = 2 * (x 0 ^ 2 + x 1 ^ 2) := by dsimp [s, d]; ring
    nlinarith
  have hn1 : ‖c₂ - x‖ ^ 2 = (s ^ 2 + (d + L) ^ 2) / 2 := by
    rw [fin2_norm_sq_eq]; simp [c₂, s, d]; ring
  have hn2 : ‖c₄ - x‖ ^ 2 = (s ^ 2 + (d - L) ^ 2) / 2 := by
    rw [fin2_norm_sq_eq]; simp [c₄, s, d]; ring
  have hn1_pos : 0 < ‖c₂ - x‖ := by
    have : 0 < ‖c₂ - x‖ ^ 2 := by rw [hn1]; nlinarith [sq_nonneg (d + L)]
    nlinarith [norm_nonneg (c₂ - x)]
  have hn2_pos : 0 < ‖c₄ - x‖ := by
    have : 0 < ‖c₄ - x‖ ^ 2 := by rw [hn2]; nlinarith [sq_nonneg (d - L)]
    nlinarith [norm_nonneg (c₄ - x)]
  have hpi := Real.pi_pos
  refine ⟨le_angle_of_cos_le (by linarith) (by linarith) ?_,
    angle_le_of_cos_ge (by linarith) (by linarith) ?_⟩
  · rw [Real.cos_pi_div_two, cos_angle_eq_inner_div, hinner]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hn1_pos.le hn2_pos.le)
  · rw [cos_two_pi_div_three, cos_angle_eq_inner_div, le_div_iff₀ (mul_pos hn1_pos hn2_pos)]
    have hpoly := diag_angle_poly_nonneg hs2 hsd_le
    rw [← hn1, ← hn2, ← hinner] at hpoly
    have hsq : (-(2 * inner ℝ (c₂ - x) (c₄ - x))) ^ 2 ≤ (‖c₂ - x‖ * ‖c₄ - x‖) ^ 2 := by nlinarith
    nlinarith [mul_pos hn1_pos hn2_pos]

/-- Scale-invariant far-corner diagonal angle theorem directly from `2 * L / √3 ≤ dist x c₁`. -/
theorem square_diag_angle_mem_of_dist_corner_ge {L : ℝ} (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx0_lo : -(L / 2) ≤ x 0) (hx0_hi : x 0 ≤ L / 2)
    (hx1_lo : -(L / 2) ≤ x 1) (hx1_hi : x 1 ≤ L / 2)
    (hdist : 2 * L / Real.sqrt 3 ≤ dist x (WithLp.toLp 2 ![-(L / 2), -(L / 2)])) :
    π / 2 ≤ angle (WithLp.toLp 2 ![-(L / 2), L / 2]) x (WithLp.toLp 2 ![L / 2, -(L / 2)]) ∧
      angle (WithLp.toLp 2 ![-(L / 2), L / 2]) x (WithLp.toLp 2 ![L / 2, -(L / 2)]) ≤
        2 * π / 3 :=
  square_diag_angle_mem_of_sum_ge hL hx0_lo hx0_hi hx1_lo hx1_hi
    (square_sum_ge_div_sqrt_three_of_dist_corner_ge hL hx0_lo hx0_hi hx1_lo hx1_hi hdist)

private lemma side_angle_le_two_pi_div_three {L A v : ℝ} (hL : 0 < L) (hA : (3 / 10) * L ≤ A) :
    -(1 / 2) ≤ (A ^ 2 + v ^ 2 - L ^ 2 / 4) /
      (Real.sqrt (A ^ 2 + (L / 2 + v) ^ 2) * Real.sqrt (A ^ 2 + (L / 2 - v) ^ 2)) := by
  have hn1 : 0 < Real.sqrt (A ^ 2 + (L / 2 + v) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hn2 : 0 < Real.sqrt (A ^ 2 + (L / 2 - v) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  rw [le_div_iff₀ (mul_pos hn1 hn2)]
  by_cases hpos : 0 ≤ A ^ 2 + v ^ 2 - L ^ 2 / 4
  · nlinarith [mul_pos hn1 hn2]
  · push Not at hpos; set t := A ^ 2 + v ^ 2
    have hpoly : (A ^ 2 + (L / 2 + v) ^ 2) * (A ^ 2 + (L / 2 - v) ^ 2) - 4 * (t - L ^ 2 / 4) ^ 2 =
        3 * t * (L ^ 2 / 2 - t) + L ^ 2 * A ^ 2 - (3 / 16) * L ^ 4 := by dsimp [t]; ring
    have hinc : 3 * A ^ 2 * (L ^ 2 / 2 - A ^ 2) ≤ 3 * t * (L ^ 2 / 2 - t) := by
      have : 3 * t * (L ^ 2 / 2 - t) - 3 * A ^ 2 * (L ^ 2 / 2 - A ^ 2) =
          3 * (t - A ^ 2) * (L ^ 2 / 2 - t - A ^ 2) := by ring
      nlinarith [sq_nonneg v]
    have hfact : 3 * A ^ 2 * (L ^ 2 / 2 - A ^ 2) + L ^ 2 * A ^ 2 - (3 / 16) * L ^ 4 =
        3 * ((3 / 4) * L ^ 2 - A ^ 2) * (A ^ 2 - L ^ 2 / 12) := by ring
    have hnonneg : 0 ≤ (A ^ 2 + (L / 2 + v) ^ 2) * (A ^ 2 + (L / 2 - v) ^ 2) -
        4 * (A ^ 2 + v ^ 2 - L ^ 2 / 4) ^ 2 := by
      nlinarith [mul_nonneg (by nlinarith [sq_nonneg v] : 0 ≤ (3 / 4) * L ^ 2 - A ^ 2)
        (by nlinarith : 0 ≤ A ^ 2 - L ^ 2 / 12)]
    have hsq : (-(2 * (A ^ 2 + v ^ 2 - L ^ 2 / 4))) ^ 2 ≤
        (Real.sqrt (A ^ 2 + (L / 2 + v) ^ 2) * Real.sqrt (A ^ 2 + (L / 2 - v) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; linarith
    nlinarith [mul_pos hn1 hn2]

private lemma side_angle_cos_le_half_near_origin {L r A v : ℝ} (hL : 0 < L)
    (hr0 : 0 ≤ r) (hrL : 5 * r ≤ L) (hAlo : L / 2 - r ≤ A) (hAhi : A ≤ L / 2 + r)
    (hv : |v| ≤ r) :
    (A ^ 2 + v ^ 2 - L ^ 2 / 4) /
      (Real.sqrt (A ^ 2 + (L / 2 + v) ^ 2) * Real.sqrt (A ^ 2 + (L / 2 - v) ^ 2)) ≤ 1 / 2 := by
  have hn1 : 0 < Real.sqrt (A ^ 2 + (L / 2 + v) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hn2 : 0 < Real.sqrt (A ^ 2 + (L / 2 - v) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  rw [div_le_iff₀ (mul_pos hn1 hn2)]
  set t := A ^ 2 + v ^ 2
  by_cases hneg : t - L ^ 2 / 4 ≤ 0
  · nlinarith [mul_pos hn1 hn2]
  · push Not at hneg
    have hv2 : v ^ 2 ≤ r ^ 2 := by rw [← sq_abs v]; nlinarith [abs_nonneg v]
    have ht_hi : t ≤ (53 / 100) * L ^ 2 := by nlinarith
    have hpoly : (A ^ 2 + (L / 2 + v) ^ 2) * (A ^ 2 + (L / 2 - v) ^ 2) - 4 * (t - L ^ 2 / 4) ^ 2 =
        -3 * t ^ 2 + (3 / 2) * L ^ 2 * t + L ^ 2 * A ^ 2 - (3 / 16) * L ^ 4 := by dsimp [t]; ring
    have hnonneg : 0 ≤ (A ^ 2 + (L / 2 + v) ^ 2) * (A ^ 2 + (L / 2 - v) ^ 2) -
        4 * (t - L ^ 2 / 4) ^ 2 := by
      have h1 : 0 ≤ (t - L ^ 2 / 4) * ((53 / 100) * L ^ 2 - t) :=
        mul_nonneg (by linarith) (by linarith)
      have hr2 : r ^ 2 ≤ (1 / 25) * L ^ 2 := by nlinarith
      nlinarith
    have hsq : (2 * (t - L ^ 2 / 4)) ^ 2 ≤
        (Real.sqrt (A ^ 2 + (L / 2 + v) ^ 2) * Real.sqrt (A ^ 2 + (L / 2 - v) ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; linarith
    nlinarith [mul_pos hn1 hn2]

/-- Three-corner angle-triad selection near the bottom-right quarter-square: for `0 < L`,
`0 ≤ r`, `5 * r ≤ L`, and any `x` with `-r ≤ x 0 ≤ L / 2` and `-L / 2 ≤ x 1 ≤ r`, at least one of
`(c₁, c₂)`, `(c₂, c₃)`, `(c₁, c₃)` subtends an angle in `[π / 3, 2 * π / 3]` at `x` and places `x`
strictly in the negative half-plane of that oriented chord. -/
theorem exists_square_corner_pair_angle_mem {L r : ℝ} (hL : 0 < L) (hr0 : 0 ≤ r) (hrL : 5 * r ≤ L)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx0_lo : -r ≤ x 0) (hx0_hi : x 0 ≤ L / 2)
    (hx1_lo : -(L / 2) ≤ x 1) (hx1_hi : x 1 ≤ r) :
    let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(L / 2), -(L / 2)]
    let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(L / 2), L / 2]
    let c₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![L / 2, L / 2]
    (π / 3 ≤ angle c₁ x c₂ ∧ angle c₁ x c₂ ≤ 2 * π / 3 ∧ planarCross (c₂ - c₁) (x - c₁) < 0) ∨
    (π / 3 ≤ angle c₂ x c₃ ∧ angle c₂ x c₃ ≤ 2 * π / 3 ∧ planarCross (c₃ - c₂) (x - c₂) < 0) ∨
    (π / 3 ≤ angle c₁ x c₃ ∧ angle c₁ x c₃ ≤ 2 * π / 3 ∧ planarCross (c₃ - c₁) (x - c₁) < 0) := by
  set c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(L / 2), -(L / 2)]
  set c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(L / 2), L / 2]
  set c₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![L / 2, L / 2]
  have hpi := Real.pi_pos
  have hcos_beta : Real.cos (angle c₁ x c₂) =
      ((L / 2 + x 0) ^ 2 + x 1 ^ 2 - L ^ 2 / 4) /
        (Real.sqrt ((L / 2 + x 0) ^ 2 + (L / 2 + x 1) ^ 2) *
          Real.sqrt ((L / 2 + x 0) ^ 2 + (L / 2 - x 1) ^ 2)) := by
    rw [cos_angle_eq_inner_div, fin2_inner_eq, ← Real.sqrt_sq (norm_nonneg (c₁ - x)),
      ← Real.sqrt_sq (norm_nonneg (c₂ - x)), fin2_norm_sq_eq, fin2_norm_sq_eq]
    simp only [PiLp.sub_apply, c₁, c₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    congr 1; · ring
    · congr 1 <;> congr 1 <;> ring
  have hcos_alpha : Real.cos (angle c₂ x c₃) =
      ((L / 2 - x 1) ^ 2 + x 0 ^ 2 - L ^ 2 / 4) /
        (Real.sqrt ((L / 2 - x 1) ^ 2 + (L / 2 + x 0) ^ 2) *
          Real.sqrt ((L / 2 - x 1) ^ 2 + (L / 2 - x 0) ^ 2)) := by
    rw [cos_angle_eq_inner_div, fin2_inner_eq, ← Real.sqrt_sq (norm_nonneg (c₂ - x)),
      ← Real.sqrt_sq (norm_nonneg (c₃ - x)), fin2_norm_sq_eq, fin2_norm_sq_eq]
    simp only [PiLp.sub_apply, c₂, c₃, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    congr 1; · ring
    · congr 1 <;> congr 1 <;> ring
  have hbeta_hi : angle c₁ x c₂ ≤ 2 * π / 3 :=
    angle_le_of_cos_ge (by linarith) (by linarith) (by
      rw [cos_two_pi_div_three, hcos_beta]; exact side_angle_le_two_pi_div_three hL (by linarith))
  have halpha_hi : angle c₂ x c₃ ≤ 2 * π / 3 :=
    angle_le_of_cos_ge (by linarith) (by linarith) (by
      rw [cos_two_pi_div_three, hcos_alpha]; exact side_angle_le_two_pi_div_three hL (by linarith))
  have hcross12 : planarCross (c₂ - c₁) (x - c₁) < 0 := by
    rw [show planarCross (c₂ - c₁) (x - c₁) = -(L * (L / 2 + x 0)) by
      simp only [planarCross_def, PiLp.sub_apply, c₁, c₂, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring]
    nlinarith
  have hcross23 : planarCross (c₃ - c₂) (x - c₂) < 0 := by
    rw [show planarCross (c₃ - c₂) (x - c₂) = -(L * (L / 2 - x 1)) by
      simp only [planarCross_def, PiLp.sub_apply, c₂, c₃, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring]
    nlinarith
  by_cases hbeta_lo : π / 3 ≤ angle c₁ x c₂
  · exact Or.inl ⟨hbeta_lo, hbeta_hi, hcross12⟩
  · by_cases halpha_lo : π / 3 ≤ angle c₂ x c₃
    · exact Or.inr (Or.inl ⟨halpha_lo, halpha_hi, hcross23⟩)
    · push Not at hbeta_lo halpha_lo
      refine Or.inr (Or.inr ⟨?_, by linarith [angle_le_angle_add_angle x c₁ c₂ c₃], ?_⟩)
      · have hpi2 : π / 2 ≤ angle c₁ x c₃ :=
          le_angle_of_cos_le (by linarith) (by linarith) (by
            rw [Real.cos_pi_div_two, cos_angle_eq_inner_div]
            have hinner : inner ℝ (c₁ - x) (c₃ - x) = x 0 ^ 2 + x 1 ^ 2 - L ^ 2 / 2 := by
              rw [fin2_inner_eq]; simp [c₁, c₃]; ring
            exact div_nonpos_of_nonpos_of_nonneg (by rw [hinner]; nlinarith)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        linarith
      · rw [show planarCross (c₃ - c₁) (x - c₁) = L * (x 1 - x 0) by
          simp only [planarCross_def, PiLp.sub_apply, c₁, c₃, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring]
        have hx1lt : x 1 < x 0 := by
          by_contra hge; push Not at hge
          have hcos_le : Real.cos (angle c₁ x c₂) ≤ Real.cos (π / 3) := by
            rw [Real.cos_pi_div_three, hcos_beta]
            exact side_angle_cos_le_half_near_origin hL hr0 hrL (by linarith) (by linarith)
              (abs_le.mpr ⟨by linarith, by linarith⟩)
          linarith [le_angle_of_cos_le (by linarith) (by linarith) hcos_le]
        nlinarith

end SquareQuarterAndAngles

end EuclideanGeometry
