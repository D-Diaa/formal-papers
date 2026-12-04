module

public import PaperLib.Geometry.Euclidean.Ellipse
public import PaperLib.Geometry.Polygon.SignedArea

import Mathlib.Analysis.MeanInequalities

/-!
# Inscribed Extremality in Axis-Aligned Ellipsoids

Curated Euclidean geometry definitions and extremality theorems for inscribed boxes, triangles,
and cuboids in axis-aligned ellipses and ellipsoids on `EuclideanSpace ℝ (Fin d)`:

* **Axis-aligned ellipsoids**: general `d`-dimensional `axisEllipsoid` (coinciding with
  `EuclideanGeometry.axisEllipse` for `d = 2`) and $3$-dimensional `ellipsoid3D`, with `_def`,
  `@[simp, grind =]` coordinate APIs, and dimension bridges to `axisEllipse`.
* **Inscribed rectangle extremality**: sharp area upper bound $4 u v \le 2 a b$ for axis-aligned
  rectangles in `axisEllipse 0 a b` ($a, b > 0$), uniqueness of the optimal corner
  $(a / \sqrt{2}, b / \sqrt{2})$, membership of the optimal corner, and containment of the optimal
  inscribed rectangle in `axisEllipse 0 a b`.
* **Inscribed triangle extremality**: sharp unsigned area upper bound
  $|(p_1, p_2, p_3).\mathrm{signedArea}(\mathrm{stdPlaneOrientation})| \le \frac{3\sqrt{3}}{4} a b$
  (and `t.volume ≤ (3 * √3 / 4) * a * b` for `t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`)
  for triangles with vertices in `axisEllipse 0 a b` ($a, b > 0$), together with the explicit
  centered witness triangle attaining equality.
* **Inscribed cuboid and $d$-dimensional box extremality**: sharp volume upper bound
  $8 u v w \le \frac{8}{3\sqrt{3}} a b c$ for axis-aligned cuboids in `ellipsoid3D 0 a b c`
  ($a, b, c > 0$), uniqueness of the optimal corner $(a / \sqrt{3}, b / \sqrt{3}, c / \sqrt{3})$,
  membership and containment of the optimal cuboid, and the general $d$-dimensional box volume
  bound $\prod_{i=0}^{d-1} (2 u_i) \le 2^d (\prod_{i=0}^{d-1} a_i) / (\sqrt{d})^d$ in
  `axisEllipsoid 0 a`.

## Main declarations

* `EuclideanGeometry.axisEllipsoid`, `EuclideanGeometry.axisEllipsoid_def`,
  `EuclideanGeometry.mem_axisEllipsoid_iff`, `EuclideanGeometry.center_mem_axisEllipsoid`,
  `EuclideanGeometry.axisEllipsoid_fin_two`, `EuclideanGeometry.axisEllipse_eq_axisEllipsoid`.
* `EuclideanGeometry.ellipsoid3D`, `EuclideanGeometry.ellipsoid3D_def`,
  `EuclideanGeometry.mem_ellipsoid3D_iff`, `EuclideanGeometry.center_mem_ellipsoid3D`,
  `EuclideanGeometry.ellipsoid3D_eq_axisEllipsoid`.
* `EuclideanGeometry.rect_area_le_of_mem_axisEllipse`,
  `EuclideanGeometry.rect_area_eq_iff_of_mem_axisEllipse`,
  `EuclideanGeometry.mem_axisEllipse_optimalRect`,
  `EuclideanGeometry.mem_axisEllipse_of_abs_le_optimalRect`.
* `EuclideanGeometry.abs_signedArea_triangle_le_of_mem_axisEllipse`,
  `EuclideanGeometry.volume_triangle_le_of_mem_axisEllipse`,
  `EuclideanGeometry.optimalInscribedTriangle_mem_axisEllipse`.
* `EuclideanGeometry.cuboid_volume_le_of_mem_ellipsoid3D`,
  `EuclideanGeometry.cuboid_volume_eq_iff_of_mem_ellipsoid3D`,
  `EuclideanGeometry.mem_ellipsoid3D_optimalCuboid`,
  `EuclideanGeometry.mem_ellipsoid3D_of_abs_le_optimalCuboid`,
  `EuclideanGeometry.box_volume_le_of_mem_axisEllipsoid`,
  `EuclideanGeometry.mem_axisEllipsoid_optimalBox`.
-/

@[expose] public section

namespace EuclideanGeometry

/-! ### Internal Algebraic Helpers -/

private lemma div_sqrt_sq_div_self {a : ℝ} (ha : a ≠ 0) {n : ℝ} (hn : 0 ≤ n) :
    (a / Real.sqrt n) ^ 2 / a ^ 2 = 1 / n := by
  have hsqrt : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn
  rw [div_pow, hsqrt, div_div, mul_comm n (a ^ 2), ← div_div, div_self (pow_ne_zero 2 ha)]

private lemma abs_le_div_sqrt_sq_div {a x : ℝ} (ha : 0 < a) {n : ℝ} (hn : 0 ≤ n)
    (hx : |x| ≤ a / Real.sqrt n) :
    x ^ 2 / a ^ 2 ≤ 1 / n := by
  have hsq : x ^ 2 ≤ (a / Real.sqrt n) ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  calc
    x ^ 2 / a ^ 2 ≤ (a / Real.sqrt n) ^ 2 / a ^ 2 :=
      div_le_div_of_nonneg_right hsq (sq_nonneg a)
    _ = 1 / n := div_sqrt_sq_div_self ha.ne' hn

private lemma eq_div_sqrt_of_sq_div_eq {a u n : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hn : 0 < n)
    (h : u ^ 2 / a ^ 2 = 1 / n) :
    u = a / Real.sqrt n := by
  have hsqrt : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  rw [div_eq_div_iff (pow_ne_zero 2 ha.ne') hn.ne'] at h
  have hsq : u ^ 2 = (a / Real.sqrt n) ^ 2 := by
    rw [div_pow, hsqrt, eq_div_iff hn.ne']
    linarith
  exact (sq_eq_sq₀ hu (by positivity)).mp hsq

private lemma unit_disk_triangle_det_sq {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (h₁ : x₁ ^ 2 + y₁ ^ 2 ≤ 1) (h₂ : x₂ ^ 2 + y₂ ^ 2 ≤ 1) (h₃ : x₃ ^ 2 + y₃ ^ 2 ≤ 1) :
    ((x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁)) ^ 2 ≤ 27 / 4 := by
  set mx : ℝ := (x₁ + x₂ + x₃) / 3
  set my : ℝ := (y₁ + y₂ + y₃) / 3
  set u₁ : ℝ := x₁ - mx
  set u₂ : ℝ := x₂ - mx
  set w₁ : ℝ := y₁ - my
  set w₂ : ℝ := y₂ - my
  set U : ℝ := u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2
  set W : ℝ := w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2
  have hdet : (x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁) =
      3 * (u₁ * w₂ - u₂ * w₁) := by
    dsimp [u₁, u₂, w₁, w₂, mx, my]
    ring
  have hU_eq : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 2 * U + 3 * mx ^ 2 := by
    dsimp [U, u₁, u₂, mx]
    ring
  have hW_eq : y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = 2 * W + 3 * my ^ 2 := by
    dsimp [W, w₁, w₂, my]
    ring
  have hU_nonneg : 0 ≤ U := by
    have h4U : 4 * U = (2 * u₁ + u₂) ^ 2 + 3 * u₂ ^ 2 := by ring
    linarith [sq_nonneg (2 * u₁ + u₂), sq_nonneg u₂]
  have hW_nonneg : 0 ≤ W := by
    have h4W : 4 * W = (2 * w₁ + w₂) ^ 2 + 3 * w₂ ^ 2 := by ring
    linarith [sq_nonneg (2 * w₁ + w₂), sq_nonneg w₂]
  have hUW_sum : U + W ≤ 3 / 2 := by
    linarith [sq_nonneg mx, sq_nonneg my]
  have hLagrange : 4 * U * W =
      (2 * u₁ * w₁ + u₁ * w₂ + u₂ * w₁ + 2 * u₂ * w₂) ^ 2 +
        3 * (u₁ * w₂ - u₂ * w₁) ^ 2 := by
    dsimp [U, W]
    ring
  have h4UW : 4 * U * W ≤ 9 / 4 := by
    have hsq_sum : (U + W) ^ 2 ≤ (3 / 2) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hU_nonneg hW_nonneg) hUW_sum 2
    linarith [sq_nonneg (U - W)]
  have h3Q : 3 * (u₁ * w₂ - u₂ * w₁) ^ 2 ≤ 9 / 4 := by
    linarith [sq_nonneg (2 * u₁ * w₁ + u₁ * w₂ + u₂ * w₁ + 2 * u₂ * w₂)]
  rw [hdet]
  linarith

private lemma sum_cube_sub_27_mul {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    27 * A * B * C ≤ (A + B + C) ^ 3 := by
  have hid : (A + B + C) ^ 3 - 27 * A * B * C =
      (A + B + C) * ((A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2) / 2 +
        3 * (A * (B - C) ^ 2 + B * (C - A) ^ 2 + C * (A - B) ^ 2) := by
    ring
  have hnonneg : 0 ≤ (A + B + C) * ((A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2) / 2 +
      3 * (A * (B - C) ^ 2 + B * (C - A) ^ 2 + C * (A - B) ^ 2) := by
    positivity
  linarith

private lemma eq_of_27_mul_eq_one {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hsum : A + B + C ≤ 1) (hmul : 27 * A * B * C = 1) :
    A = 1 / 3 ∧ B = 1 / 3 ∧ C = 1 / 3 := by
  have hid : (A + B + C) ^ 3 - 27 * A * B * C =
      (A + B + C) * ((A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2) / 2 +
        3 * (A * (B - C) ^ 2 + B * (C - A) ^ 2 + C * (A - B) ^ 2) := by
    ring
  have hcube : (A + B + C) ^ 3 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hsum 3
  have hterm1 : (A + B + C) * ((A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2) / 2 ≤ 0 := by
    have hterm2 : 0 ≤ 3 * (A * (B - C) ^ 2 + B * (C - A) ^ 2 + C * (A - B) ^ 2) := by
      positivity
    linarith
  have hsum_pos : 0 < A + B + C := by
    by_contra hle
    push Not at hle
    have hsum0 : A + B + C = 0 := le_antisymm hle (by positivity)
    have hA0 : A = 0 := by linarith
    rw [hA0] at hmul
    norm_num at hmul
  have hsq_le : (A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2 ≤ 0 := by
    nlinarith
  have hAB : A = B :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (B - C), sq_nonneg (C - A)]))
  have hBC : B = C :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (A - B), sq_nonneg (C - A)]))
  have hcube1 : (A + B + C) ^ 3 = 1 := by
    calc
      (A + B + C) ^ 3 = 27 * A * B * C := by rw [hAB, hBC]; ring
      _ = 1 := hmul
  have hsum1 : A + B + C = 1 :=
    (pow_eq_one_iff_of_nonneg (by positivity) (by norm_num : 3 ≠ 0)).mp hcube1
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma prod_nonneg_le_inv_sqrt_pow {d : ℕ} (hd : 0 < d) {z : Fin d → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hsum : ∑ i : Fin d, z i ^ 2 ≤ 1) :
    ∏ i : Fin d, z i ≤ 1 / (Real.sqrt d) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let w : Fin d → ℝ := fun _ ↦ 1 / (d : ℝ)
  have hw_nonneg : ∀ i ∈ Finset.univ, 0 ≤ w i := fun _ _ ↦ by positivity
  have hw_sum : ∑ i ∈ Finset.univ, w i = 1 := by
    simp [w, hd_pos.ne']
  have hz2_nonneg : ∀ i ∈ Finset.univ, 0 ≤ z i ^ 2 := fun i _ ↦ sq_nonneg (z i)
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun i ↦ z i ^ 2)
    hw_nonneg hw_sum hz2_nonneg
  have hrhs : ∑ i : Fin d, w i * z i ^ 2 ≤ 1 / (d : ℝ) := by
    calc
      ∑ i : Fin d, w i * z i ^ 2 = (1 / (d : ℝ)) * ∑ i : Fin d, z i ^ 2 := by
        simp [w, Finset.mul_sum]
      _ ≤ (1 / (d : ℝ)) * 1 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 / (d : ℝ) := mul_one _
  have hgm_le : ∏ i : Fin d, (z i ^ 2) ^ (1 / (d : ℝ)) ≤ 1 / (d : ℝ) :=
    le_trans hamgm hrhs
  have hgm_pow : (∏ i : Fin d, (z i ^ 2) ^ (1 / (d : ℝ))) ^ d ≤ (1 / (d : ℝ)) ^ d :=
    pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (sq_nonneg (z i)) _)
      hgm_le d
  have hlhs_eq : (∏ i : Fin d, (z i ^ 2) ^ (1 / (d : ℝ))) ^ d = (∏ i : Fin d, z i) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg (z i)),
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  have hrhs_eq : (1 / (d : ℝ)) ^ d = (1 / (Real.sqrt d) ^ d) ^ 2 := by
    have hsqrt : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
    conv_lhs => rw [← hsqrt]
    rw [one_div_pow, one_div_pow, ← pow_mul, ← pow_mul, mul_comm 2 d]
  rw [hlhs_eq, hrhs_eq] at hgm_pow
  exact (sq_le_sq₀ (Finset.prod_nonneg fun i _ ↦ hz i) (by positivity)).mp hgm_pow

private lemma mem_axisEllipse_zero_iff (a b x y : ℝ) :
    WithLp.toLp 2 ![x, y] ∈ axisEllipse 0 a b ↔ x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 ≤ 1 := by
  rw [mem_axisEllipse_iff]
  simp

/-! ### Axis-Aligned Ellipsoids -/

section Definitions

/-- The closed axis-aligned ellipsoid centered at $c \in \mathbb{R}^d$ with semi-axes $a$:
$\{p \in \mathbb{R}^d \mid \sum_{i = 0}^{d - 1} (p_i - c_i)^2 / a_i^2 \le 1\}$. -/
def axisEllipsoid {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (a : Fin d → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {p | ∑ i, (p i - c i) ^ 2 / (a i) ^ 2 ≤ 1}

/-- Definitional unfolding lemma for `axisEllipsoid`. -/
theorem axisEllipsoid_def {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (a : Fin d → ℝ) :
    axisEllipsoid c a = {p | ∑ i, (p i - c i) ^ 2 / (a i) ^ 2 ≤ 1} :=
  rfl

/-- Membership characterization for `axisEllipsoid`. -/
@[simp, grind =]
theorem mem_axisEllipsoid_iff {d : ℕ} {c p : EuclideanSpace ℝ (Fin d)} {a : Fin d → ℝ} :
    p ∈ axisEllipsoid c a ↔ ∑ i, (p i - c i) ^ 2 / (a i) ^ 2 ≤ 1 :=
  Iff.rfl

/-- The center $c$ lies in `axisEllipsoid c a` unconditionally. -/
theorem center_mem_axisEllipsoid {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (a : Fin d → ℝ) :
    c ∈ axisEllipsoid c a := by
  simp

/-- In dimension $2$, `axisEllipsoid c a` coincides with `EuclideanGeometry.axisEllipse`. -/
theorem axisEllipsoid_fin_two (c : EuclideanSpace ℝ (Fin 2)) (a : Fin 2 → ℝ) :
    axisEllipsoid c a = axisEllipse c (a 0) (a 1) := by
  ext p
  simp [Fin.sum_univ_two]

/-- In dimension $2$, `EuclideanGeometry.axisEllipse` coincides with `axisEllipsoid c ![a, b]`. -/
theorem axisEllipse_eq_axisEllipsoid (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    axisEllipse c a b = axisEllipsoid c ![a, b] := by
  simp [axisEllipsoid_fin_two]

/-- The closed axis-aligned ellipsoid in $\mathbb{R}^3$ centered at $c$ with semi-axes
$a, b, d$: $\{p \in \mathbb{R}^3 \mid (p_0 - c_0)^2 / a^2 + (p_1 - c_1)^2 / b^2 +
(p_2 - c_2)^2 / d^2 \le 1\}$. -/
noncomputable def ellipsoid3D (c : EuclideanSpace ℝ (Fin 3)) (a b d : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (p 0 - c 0) ^ 2 / a ^ 2 + (p 1 - c 1) ^ 2 / b ^ 2 + (p 2 - c 2) ^ 2 / d ^ 2 ≤ 1}

/-- Definitional unfolding lemma for `ellipsoid3D`. -/
theorem ellipsoid3D_def (c : EuclideanSpace ℝ (Fin 3)) (a b d : ℝ) :
    ellipsoid3D c a b d =
      {p | (p 0 - c 0) ^ 2 / a ^ 2 + (p 1 - c 1) ^ 2 / b ^ 2 + (p 2 - c 2) ^ 2 / d ^ 2 ≤ 1} :=
  rfl

/-- Membership characterization for `ellipsoid3D`. -/
@[simp, grind =]
theorem mem_ellipsoid3D_iff {c p : EuclideanSpace ℝ (Fin 3)} {a b d : ℝ} :
    p ∈ ellipsoid3D c a b d ↔
      (p 0 - c 0) ^ 2 / a ^ 2 + (p 1 - c 1) ^ 2 / b ^ 2 + (p 2 - c 2) ^ 2 / d ^ 2 ≤ 1 :=
  Iff.rfl

/-- The center $c$ lies in `ellipsoid3D c a b d` unconditionally. -/
theorem center_mem_ellipsoid3D (c : EuclideanSpace ℝ (Fin 3)) (a b d : ℝ) :
    c ∈ ellipsoid3D c a b d := by
  simp

/-- In dimension $3$, `ellipsoid3D c a b d` coincides with `axisEllipsoid c ![a, b, d]`. -/
theorem ellipsoid3D_eq_axisEllipsoid (c : EuclideanSpace ℝ (Fin 3)) (a b d : ℝ) :
    ellipsoid3D c a b d = axisEllipsoid c ![a, b, d] := by
  ext p
  simp [Fin.sum_univ_three, add_assoc]

end Definitions

/-! ### Inscribed Axis-Aligned Rectangle Extremality -/

section InscribedRectangle

/-- Every axis-aligned rectangle $[-u, u] \times [-v, v]$ ($u, v \ge 0$) with corner $(u, v)$ in
`axisEllipse 0 a b` ($a, b > 0$) has area $4 u v \le 2 a b$. -/
theorem rect_area_le_of_mem_axisEllipse {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hmem : WithLp.toLp 2 ![u, v] ∈ axisEllipse 0 a b) :
    4 * u * v ≤ 2 * a * b := by
  rw [mem_axisEllipse_zero_iff] at hmem
  have h2uv : 2 * (u / a) * (v / b) ≤ 1 := by
    have hsq : 0 ≤ (u / a - v / b) ^ 2 := sq_nonneg _
    have hsum : (u / a) ^ 2 + (v / b) ^ 2 ≤ 1 := by
      simpa only [div_pow] using hmem
    linarith
  have hsq : (4 * u * v) ^ 2 ≤ (2 * a * b) ^ 2 := by
    have hprod_sq : (2 * (u / a) * (v / b)) ^ 2 ≤ 1 ^ 2 := by
      have hnonneg : 0 ≤ 2 * (u / a) * (v / b) := by positivity
      exact pow_le_pow_left₀ hnonneg h2uv 2
    have hid : (4 * u * v) ^ 2 = (2 * a * b) ^ 2 * (2 * (u / a) * (v / b)) ^ 2 := by
      field_simp [ha.ne', hb.ne']
      ring
    rw [hid]
    nlinarith [sq_nonneg (2 * a * b)]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

/-- An axis-aligned rectangle $[-u, u] \times [-v, v]$ ($u, v \ge 0$) with corner $(u, v)$ in
`axisEllipse 0 a b` ($a, b > 0$) achieves maximum area $4 u v = 2 a b$ if and only if
$u = a / \sqrt{2}$ and $v = b / \sqrt{2}$. -/
theorem rect_area_eq_iff_of_mem_axisEllipse {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hmem : WithLp.toLp 2 ![u, v] ∈ axisEllipse 0 a b) :
    4 * u * v = 2 * a * b ↔ u = a / Real.sqrt 2 ∧ v = b / Real.sqrt 2 := by
  rw [mem_axisEllipse_zero_iff] at hmem
  constructor
  · intro heq
    have h2uv : 2 * (u / a) * (v / b) = 1 := by
      field_simp [ha.ne', hb.ne']
      linarith
    have hsum : (u / a) ^ 2 + (v / b) ^ 2 ≤ 1 := by
      simpa only [div_pow] using hmem
    have hdiff : u / a = v / b :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u / a - v / b)]))
    have hu_sq : u ^ 2 / a ^ 2 = 1 / 2 := by
      rw [← div_pow]
      nlinarith
    have hv_sq : v ^ 2 / b ^ 2 = 1 / 2 := by
      rw [← div_pow]
      nlinarith
    exact ⟨eq_div_sqrt_of_sq_div_eq ha hu (by norm_num) hu_sq,
      eq_div_sqrt_of_sq_div_eq hb hv (by norm_num) hv_sq⟩
  · rintro ⟨rfl, rfl⟩
    have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    linarith

/-- For nonzero semi-axes $a, b \ne 0$, the optimal rectangle corner $(a / \sqrt{2}, b / \sqrt{2})$
lies in `axisEllipse 0 a b`. -/
theorem mem_axisEllipse_optimalRect {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    WithLp.toLp 2 ![a / Real.sqrt 2, b / Real.sqrt 2] ∈ axisEllipse 0 a b := by
  rw [mem_axisEllipse_zero_iff, div_sqrt_sq_div_self ha (by norm_num),
    div_sqrt_sq_div_self hb (by norm_num)]
  norm_num

/-- Every point $(x, y)$ in the optimal inscribed rectangle
$[-a / \sqrt{2}, a / \sqrt{2}] \times [-b / \sqrt{2}, b / \sqrt{2}]$ ($a, b > 0$) lies in
`axisEllipse 0 a b`. -/
theorem mem_axisEllipse_of_abs_le_optimalRect {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : |x| ≤ a / Real.sqrt 2) (hy : |y| ≤ b / Real.sqrt 2) :
    WithLp.toLp 2 ![x, y] ∈ axisEllipse 0 a b := by
  rw [mem_axisEllipse_zero_iff]
  linarith [abs_le_div_sqrt_sq_div ha (by norm_num : (0 : ℝ) ≤ 2) hx,
    abs_le_div_sqrt_sq_div hb (by norm_num : (0 : ℝ) ≤ 2) hy]

end InscribedRectangle

/-! ### Inscribed Triangle Extremality -/

section InscribedTriangle

private lemma signedArea_three_stdPlaneOrientation
    (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    (⟨![p₁, p₂, p₃]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3).signedArea stdPlaneOrientation =
      ((p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₃ 0 - p₁ 0) * (p₂ 1 - p₁ 1)) / 2 := by
  rw [Polygon.signedArea_three]
  have h2 : (![p₁, p₂, p₃] : Fin 3 → EuclideanSpace ℝ (Fin 2)) 2 = p₃ := rfl
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, h2, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
  ring

/-- Every planar $3$-gon with vertices $p_1, p_2, p_3 \in \mathrm{axisEllipse}(0, a, b)$
($a, b > 0$) has unsigned oriented area at most $\frac{3\sqrt{3}}{4} a b$. -/
theorem abs_signedArea_triangle_le_of_mem_axisEllipse {a b : ℝ}
    {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)} (ha : 0 < a) (hb : 0 < b)
    (hp₁ : p₁ ∈ axisEllipse 0 a b) (hp₂ : p₂ ∈ axisEllipse 0 a b)
    (hp₃ : p₃ ∈ axisEllipse 0 a b) :
    |(⟨![p₁, p₂, p₃]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3).signedArea
      stdPlaneOrientation| ≤ (3 * Real.sqrt 3 / 4) * a * b := by
  rw [mem_axisEllipse_iff] at hp₁ hp₂ hp₃
  simp only [PiLp.zero_apply, sub_zero] at hp₁ hp₂ hp₃
  have h1 : (p₁ 0 / a) ^ 2 + (p₁ 1 / b) ^ 2 ≤ 1 := by
    simpa only [div_pow] using hp₁
  have h2 : (p₂ 0 / a) ^ 2 + (p₂ 1 / b) ^ 2 ≤ 1 := by
    simpa only [div_pow] using hp₂
  have h3 : (p₃ 0 / a) ^ 2 + (p₃ 1 / b) ^ 2 ≤ 1 := by
    simpa only [div_pow] using hp₃
  have hdet := unit_disk_triangle_det_sq h1 h2 h3
  have harea :
      (⟨![p₁, p₂, p₃]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3).signedArea stdPlaneOrientation =
        (a * b / 2) * ((p₂ 0 / a - p₁ 0 / a) * (p₃ 1 / b - p₁ 1 / b) -
          (p₃ 0 / a - p₁ 0 / a) * (p₂ 1 / b - p₁ 1 / b)) := by
    rw [signedArea_three_stdPlaneOrientation]
    field_simp [ha.ne', hb.ne']
  have hsq :
      (⟨![p₁, p₂, p₃]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3).signedArea
          stdPlaneOrientation ^ 2 ≤
        ((3 * Real.sqrt 3 / 4) * a * b) ^ 2 := by
    have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrhs : ((3 * Real.sqrt 3 / 4) * a * b) ^ 2 = (a * b / 2) ^ 2 * (27 / 4) := by
      linear_combination (9 / 16 * a ^ 2 * b ^ 2) * hsqrt
    rw [harea, mul_pow, hrhs]
    exact mul_le_mul_of_nonneg_left hdet (sq_nonneg _)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

/-- Every Euclidean triangle `t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` whose vertices lie
in `axisEllipse 0 a b` ($a, b > 0$) has $2$-dimensional volume
`t.volume ≤ (3 * Real.sqrt 3 / 4) * a * b`. -/
theorem volume_triangle_le_of_mem_axisEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (ht : ∀ i : Fin 3, t.points i ∈ axisEllipse 0 a b) :
    t.volume ≤ (3 * Real.sqrt 3 / 4) * a * b := by
  rw [← t.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation]
  have harea :
      t.toPolygon.signedArea stdPlaneOrientation =
        (⟨![t.points 0, t.points 1, t.points 2]⟩ :
          Polygon (EuclideanSpace ℝ (Fin 2)) 3).signedArea stdPlaneOrientation := by
    rw [Polygon.signedArea_three, Polygon.signedArea_three]
    rfl
  rw [harea]
  exact abs_signedArea_triangle_le_of_mem_axisEllipse ha hb (ht 0) (ht 1) (ht 2)

/-- For $a, b > 0$, the centered triangle with vertices $(-a, 0)$, $(a / 2, \sqrt{3} b / 2)$, and
$(a / 2, -\sqrt{3} b / 2)$ lies in `axisEllipse 0 a b`, attains unsigned area
$\frac{3\sqrt{3}}{4} a b$, and has vertices summing to $0$. -/
theorem optimalInscribedTriangle_mem_axisEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    WithLp.toLp 2 ![-a, 0] ∈ axisEllipse 0 a b ∧
      WithLp.toLp 2 ![a / 2, Real.sqrt 3 * b / 2] ∈ axisEllipse 0 a b ∧
      WithLp.toLp 2 ![a / 2, -Real.sqrt 3 * b / 2] ∈ axisEllipse 0 a b ∧
      |(⟨![WithLp.toLp 2 ![-a, 0], WithLp.toLp 2 ![a / 2, Real.sqrt 3 * b / 2],
          WithLp.toLp 2 ![a / 2, -Real.sqrt 3 * b / 2]]⟩ :
          Polygon (EuclideanSpace ℝ (Fin 2)) 3).signedArea stdPlaneOrientation| =
        (3 * Real.sqrt 3 / 4) * a * b ∧
      WithLp.toLp 2 ![-a, 0] +
        WithLp.toLp 2 ![a / 2, Real.sqrt 3 * b / 2] +
        WithLp.toLp 2 ![a / 2, -Real.sqrt 3 * b / 2] = 0 := by
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_axisEllipse_zero_iff, neg_sq, zero_pow (by norm_num), zero_div, add_zero,
      div_self (pow_ne_zero 2 ha.ne')]
  · rw [mem_axisEllipse_zero_iff]
    field_simp [ha.ne', hb.ne']
    nlinarith
  · rw [mem_axisEllipse_zero_iff]
    field_simp [ha.ne', hb.ne']
    nlinarith
  · rw [signedArea_three_stdPlaneOrientation]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hval : ((a / 2 - -a) * (-Real.sqrt 3 * b / 2 - 0) -
        (a / 2 - -a) * (Real.sqrt 3 * b / 2 - 0)) / 2 = -((3 * Real.sqrt 3 / 4) * a * b) := by
      ring
    rw [hval, abs_neg, abs_of_pos (by positivity)]
  · ext i
    fin_cases i <;> simp <;> ring

end InscribedTriangle

/-! ### Inscribed Cuboid and Dimension-$d$ Box Extremality -/

section InscribedCuboidAndBox

private lemma mem_ellipsoid3D_zero_iff (a b c x y z : ℝ) :
    WithLp.toLp 2 ![x, y, z] ∈ ellipsoid3D 0 a b c ↔
      x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 + z ^ 2 / c ^ 2 ≤ 1 := by
  rw [mem_ellipsoid3D_iff]
  simp

/-- Every axis-aligned cuboid $[-u, u] \times [-v, v] \times [-w, w]$ ($u, v, w \ge 0$) with
corner $(u, v, w) \in \mathrm{ellipsoid3D}(0, a, b, c)$ ($a, b, c > 0$) has volume
$8 u v w \le \frac{8}{3\sqrt{3}} a b c$. -/
theorem cuboid_volume_le_of_mem_ellipsoid3D {a b c u v w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hmem : WithLp.toLp 2 ![u, v, w] ∈ ellipsoid3D 0 a b c) :
    8 * u * v * w ≤ (8 / (3 * Real.sqrt 3)) * a * b * c := by
  rw [mem_ellipsoid3D_zero_iff] at hmem
  have h27 : 27 * (u ^ 2 / a ^ 2) * (v ^ 2 / b ^ 2) * (w ^ 2 / c ^ 2) ≤ 1 := by
    have hcube : (u ^ 2 / a ^ 2 + v ^ 2 / b ^ 2 + w ^ 2 / c ^ 2) ^ 3 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hmem 3
    exact le_trans (sum_cube_sub_27_mul (by positivity) (by positivity) (by positivity)) hcube
  have hsq : (8 * u * v * w) ^ 2 ≤ ((8 / (3 * Real.sqrt 3)) * a * b * c) ^ 2 := by
    have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrhs : ((8 / (3 * Real.sqrt 3)) * a * b * c) ^ 2 = (64 / 27) * a ^ 2 * b ^ 2 * c ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, div_pow, mul_pow, show (3 : ℝ) ^ 2 = 9 by norm_num, hsqrt]
      ring
    have hlhs : (8 * u * v * w) ^ 2 =
        ((64 / 27) * a ^ 2 * b ^ 2 * c ^ 2) *
          (27 * (u ^ 2 / a ^ 2) * (v ^ 2 / b ^ 2) * (w ^ 2 / c ^ 2)) := by
      field_simp [ha.ne', hb.ne', hc.ne']
      ring
    rw [hlhs, hrhs]
    exact mul_le_of_le_one_right (by positivity) h27
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

/-- An axis-aligned cuboid $[-u, u] \times [-v, v] \times [-w, w]$ ($u, v, w \ge 0$) with
corner $(u, v, w) \in \mathrm{ellipsoid3D}(0, a, b, c)$ ($a, b, c > 0$) achieves maximum volume
$8 u v w = \frac{8}{3\sqrt{3}} a b c$ if and only if
$u = a / \sqrt{3}$, $v = b / \sqrt{3}$, and $w = c / \sqrt{3}$. -/
theorem cuboid_volume_eq_iff_of_mem_ellipsoid3D {a b c u v w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hmem : WithLp.toLp 2 ![u, v, w] ∈ ellipsoid3D 0 a b c) :
    8 * u * v * w = (8 / (3 * Real.sqrt 3)) * a * b * c ↔
      u = a / Real.sqrt 3 ∧ v = b / Real.sqrt 3 ∧ w = c / Real.sqrt 3 := by
  rw [mem_ellipsoid3D_zero_iff] at hmem
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro heq
    have hmul : 27 * (u ^ 2 / a ^ 2) * (v ^ 2 / b ^ 2) * (w ^ 2 / c ^ 2) = 1 := by
      have hsq := congrArg (· ^ 2) heq
      have hrhs : ((8 / (3 * Real.sqrt 3)) * a * b * c) ^ 2 =
          (64 / 27) * a ^ 2 * b ^ 2 * c ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, div_pow, mul_pow, show (3 : ℝ) ^ 2 = 9 by norm_num, hsqrt]
        ring
      rw [hrhs] at hsq
      field_simp [ha.ne', hb.ne', hc.ne'] at hsq ⊢
      linarith
    obtain ⟨hu2, hv2, hw2⟩ :=
      eq_of_27_mul_eq_one (by positivity) (by positivity) (by positivity) hmem hmul
    exact ⟨eq_div_sqrt_of_sq_div_eq ha hu (by norm_num) hu2,
      eq_div_sqrt_of_sq_div_eq hb hv (by norm_num) hv2,
      eq_div_sqrt_of_sq_div_eq hc hw (by norm_num) hw2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    field_simp
    rw [hsqrt]

/-- For nonzero semi-axes $a, b, c \ne 0$, the optimal cuboid corner
$(a / \sqrt{3}, b / \sqrt{3}, c / \sqrt{3})$ lies in `ellipsoid3D 0 a b c`. -/
theorem mem_ellipsoid3D_optimalCuboid {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    WithLp.toLp 2 ![a / Real.sqrt 3, b / Real.sqrt 3, c / Real.sqrt 3] ∈ ellipsoid3D 0 a b c := by
  rw [mem_ellipsoid3D_zero_iff, div_sqrt_sq_div_self ha (by norm_num),
    div_sqrt_sq_div_self hb (by norm_num), div_sqrt_sq_div_self hc (by norm_num)]
  norm_num

/-- Every point $(x, y, z)$ in the optimal inscribed cuboid
$[-a / \sqrt{3}, a / \sqrt{3}] \times [-b / \sqrt{3}, b / \sqrt{3}] \times
[-c / \sqrt{3}, c / \sqrt{3}]$ ($a, b, c > 0$) lies in `ellipsoid3D 0 a b c`. -/
theorem mem_ellipsoid3D_of_abs_le_optimalCuboid {a b c x y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hx : |x| ≤ a / Real.sqrt 3) (hy : |y| ≤ b / Real.sqrt 3)
    (hz : |z| ≤ c / Real.sqrt 3) :
    WithLp.toLp 2 ![x, y, z] ∈ ellipsoid3D 0 a b c := by
  rw [mem_ellipsoid3D_zero_iff]
  linarith [abs_le_div_sqrt_sq_div ha (by norm_num : (0 : ℝ) ≤ 3) hx,
    abs_le_div_sqrt_sq_div hb (by norm_num : (0 : ℝ) ≤ 3) hy,
    abs_le_div_sqrt_sq_div hc (by norm_num : (0 : ℝ) ≤ 3) hz]

/-- For $d > 0$, every axis-aligned box $\prod_{i=0}^{d-1} [-u_i, u_i]$ ($u_i \ge 0$) with corner
$u \in \mathrm{axisEllipsoid}(0, a)$ ($a_i > 0$) has volume
$\prod_{i=0}^{d-1} (2 u_i) \le 2^d \bigl(\prod_{i=0}^{d-1} a_i\bigr) / (\sqrt{d})^d$. -/
theorem box_volume_le_of_mem_axisEllipsoid {d : ℕ} (hd : 0 < d) {a u : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) (hu : ∀ i : Fin d, 0 ≤ u i)
    (hmem : WithLp.toLp 2 u ∈ axisEllipsoid 0 a) :
    ∏ i : Fin d, (2 * u i) ≤ 2 ^ d * (∏ i : Fin d, a i) / (Real.sqrt d) ^ d := by
  rw [mem_axisEllipsoid_iff] at hmem
  simp only [PiLp.zero_apply, sub_zero] at hmem
  have hsum : ∑ i : Fin d, (u i / a i) ^ 2 ≤ 1 := by
    simpa only [div_pow] using hmem
  have hprod_le : ∏ i : Fin d, u i / a i ≤ 1 / (Real.sqrt d) ^ d :=
    prod_nonneg_le_inv_sqrt_pow hd (fun i ↦ div_nonneg (hu i) (ha i).le) hsum
  have hprod_eq : ∏ i : Fin d, (2 * u i) =
      2 ^ d * (∏ i : Fin d, a i) * ∏ i : Fin d, u i / a i := by
    calc
      ∏ i : Fin d, (2 * u i) = ∏ i : Fin d, 2 * (a i * (u i / a i)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [mul_div_cancel₀ _ (ha i).ne']
      _ = (∏ _ : Fin d, (2 : ℝ)) * ((∏ i : Fin d, a i) * ∏ i : Fin d, u i / a i) := by
        simp_rw [Finset.prod_mul_distrib]
      _ = 2 ^ d * (∏ i : Fin d, a i) * ∏ i : Fin d, u i / a i := by
        simp [mul_assoc]
  rw [hprod_eq, ← mul_one_div (2 ^ d * ∏ i : Fin d, a i)]
  exact mul_le_mul_of_nonneg_left hprod_le
    (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ (ha i).le))

/-- For $d > 0$ and nonzero semi-axes $a_i \ne 0$, the optimal box corner
$(a_0 / \sqrt{d}, \dots, a_{d-1} / \sqrt{d})$ lies in `axisEllipsoid 0 a`. -/
theorem mem_axisEllipsoid_optimalBox {d : ℕ} (hd : 0 < d) {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, a i ≠ 0) :
    WithLp.toLp 2 (fun i ↦ a i / Real.sqrt d) ∈ axisEllipsoid 0 a := by
  rw [mem_axisEllipsoid_iff]
  simp only [PiLp.zero_apply, sub_zero]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hterm : ∑ i : Fin d, (a i / Real.sqrt d) ^ 2 / a i ^ 2 = ∑ _ : Fin d, (1 / (d : ℝ)) :=
    Finset.sum_congr rfl fun i _ ↦ div_sqrt_sq_div_self (ha i) hd_pos.le
  rw [hterm]
  simp [hd_pos.ne']

end InscribedCuboidAndBox

end EuclideanGeometry
