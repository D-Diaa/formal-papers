module

public import PaperLib.Geometry.Discrete.HexagonTiling.Hexagon

/-!
# Cosine Triple Parameterization for Unit-Diameter Rectilinear Hexagons

Exact algebraic cosine-triple parameterization `(p, q, r)` of unit-diameter rectilinear hexagons in
`EuclideanSpace ℝ (Fin 2)`:

* **Cosine triple maps and edge-length formulas (`PaperLib.Polygon.hexCosP`,
  `PaperLib.Polygon.hexCosQ`, `PaperLib.Polygon.hexCosR`, `PaperLib.Polygon.hexCosineTriple`)**:
  the central-angle cosine coordinates `p = 2 x₀² - 1`,
  `q = x₀ x₂ + √(1 - x₀²) √(1 - x₂²)`, and `r = x₀ x₂ - √(1 - x₀²) √(1 - x₂²)`, recovering squared
  edge lengths `(1 - p) / 2`, `(1 - q) / 2`, and `(1 + r) / 2` of
  `PaperLib.Polygon.rectilinearHexagon x₀ x₂`.
* **Admissibility predicate and exact bijection (`PaperLib.Polygon.IsHexCosineTriple`)**: the
  algebraic locus `|p| < 1 ∧ |q| < 1 ∧ 0 < p + q ∧ r ≤ p * q ∧ p² + q² + r² - 2pqr = 1` stands in
  explicit bijection with `PaperLib.Polygon.IsRectilinearHexParam x₀ x₂` via
  `x₀ = √((1 + p) / 2)` and `x₂ = (q + r) / (2 x₀)`, specializing on `semiRegularHexagon r` to
  `(1 - 2r², r, -r)`.
* **Concrete cosine-triple witnesses**: `isHexCosineTriple_regularUnitHexagon`,
  `isHexCosineTriple_semiRegular_one_fifth`, and
  `isHexCosineTriple_rectilinear_four_fifths_three_fifths`.

## Main declarations

* `PaperLib.Polygon.hexCosP`, `PaperLib.Polygon.hexCosQ`, `PaperLib.Polygon.hexCosR`,
  `PaperLib.Polygon.hexCosineTriple`, `PaperLib.Polygon.hexCosQ_add_hexCosR`,
  `PaperLib.Polygon.hexCosQ_sub_hexCosR`, `PaperLib.Polygon.edgeLength_rectilinearHexagon_zero_sq`,
  `PaperLib.Polygon.edgeLength_rectilinearHexagon_one_sq`,
  `PaperLib.Polygon.edgeLength_rectilinearHexagon_two_sq`.
* `PaperLib.Polygon.IsHexCosineTriple`,
  `PaperLib.Polygon.IsRectilinearHexParam.isHexCosineTriple`,
  `PaperLib.Polygon.IsHexCosineTriple.abs_r_lt_one`,
  `PaperLib.Polygon.IsHexCosineTriple.r_lt_q`,
  `PaperLib.Polygon.IsHexCosineTriple.abs_q_add_r_lt_one_add_p`,
  `PaperLib.Polygon.IsHexCosineTriple.isRectilinearHexParam`,
  `PaperLib.Polygon.IsHexCosineTriple.hexCosP_reconstruct`,
  `PaperLib.Polygon.IsHexCosineTriple.hexCosQ_reconstruct`,
  `PaperLib.Polygon.IsHexCosineTriple.hexCosR_reconstruct`,
  `PaperLib.Polygon.IsHexCosineTriple.hexCosineTriple_reconstruct`,
  `PaperLib.Polygon.isHexCosineTriple_iff_exists_rectilinearHexParam`,
  `PaperLib.Polygon.hexCosineTriple_injOn`, `PaperLib.Polygon.hexCosineTriple_semiRegular`.
* `PaperLib.Polygon.isHexCosineTriple_regularUnitHexagon`,
  `PaperLib.Polygon.isHexCosineTriple_semiRegular_one_fifth`,
  `PaperLib.Polygon.isHexCosineTriple_rectilinear_four_fifths_three_fifths`.
-/

public section

open PaperLib.EuclideanGeometry _root_.Polygon

namespace PaperLib.Polygon

/-! ### Section 1: Cosine Triple Functions and Edge-Length Identities -/

section CosineTripleDefs

/-- First central-angle cosine `p = 2 * x₀² - 1` of a rectilinear hexagon. -/
noncomputable def hexCosP (x₀ : ℝ) : ℝ := 2 * x₀ ^ 2 - 1

/-- Definitional unfolding of `PaperLib.Polygon.hexCosP`. -/
theorem hexCosP_def (x₀ : ℝ) : hexCosP x₀ = 2 * x₀ ^ 2 - 1 := by rfl

/-- Second central-angle cosine `q = x₀ * x₂ + √(1 - x₀²) * √(1 - x₂²)` of a rectilinear
hexagon. -/
noncomputable def hexCosQ (x₀ x₂ : ℝ) : ℝ :=
  x₀ * x₂ + Real.sqrt (1 - x₀ ^ 2) * Real.sqrt (1 - x₂ ^ 2)

/-- Definitional unfolding of `PaperLib.Polygon.hexCosQ`. -/
theorem hexCosQ_def (x₀ x₂ : ℝ) :
    hexCosQ x₀ x₂ = x₀ * x₂ + Real.sqrt (1 - x₀ ^ 2) * Real.sqrt (1 - x₂ ^ 2) := by rfl

/-- Third central-angle cosine `r = x₀ * x₂ - √(1 - x₀²) * √(1 - x₂²)` of a rectilinear
hexagon. -/
noncomputable def hexCosR (x₀ x₂ : ℝ) : ℝ :=
  x₀ * x₂ - Real.sqrt (1 - x₀ ^ 2) * Real.sqrt (1 - x₂ ^ 2)

/-- Definitional unfolding of `PaperLib.Polygon.hexCosR`. -/
theorem hexCosR_def (x₀ x₂ : ℝ) :
    hexCosR x₀ x₂ = x₀ * x₂ - Real.sqrt (1 - x₀ ^ 2) * Real.sqrt (1 - x₂ ^ 2) := by rfl

/-- Bundled cosine triple `(p, q, r)` associated to `(x₀, x₂)`. -/
noncomputable def hexCosineTriple (x₀ x₂ : ℝ) : ℝ × ℝ × ℝ :=
  (hexCosP x₀, hexCosQ x₀ x₂, hexCosR x₀ x₂)

/-- Definitional unfolding of `PaperLib.Polygon.hexCosineTriple`. -/
theorem hexCosineTriple_def (x₀ x₂ : ℝ) :
    hexCosineTriple x₀ x₂ = (hexCosP x₀, hexCosQ x₀ x₂, hexCosR x₀ x₂) := by rfl

/-- Sum relation `hexCosQ x₀ x₂ + hexCosR x₀ x₂ = 2 * x₀ * x₂`. -/
theorem hexCosQ_add_hexCosR (x₀ x₂ : ℝ) :
    hexCosQ x₀ x₂ + hexCosR x₀ x₂ = 2 * x₀ * x₂ := by
  rw [hexCosQ_def, hexCosR_def]
  ring

/-- Difference relation `hexCosQ x₀ x₂ - hexCosR x₀ x₂ = 2 * √(1 - x₀²) * √(1 - x₂²)`. -/
theorem hexCosQ_sub_hexCosR (x₀ x₂ : ℝ) :
    hexCosQ x₀ x₂ - hexCosR x₀ x₂ = 2 * Real.sqrt (1 - x₀ ^ 2) * Real.sqrt (1 - x₂ ^ 2) := by
  rw [hexCosQ_def, hexCosR_def]
  ring

/-- Vertical edge squared length `(edgeLength 0)² = (1 - hexCosP x₀) / 2` for `x₀² ≤ 1`. -/
theorem edgeLength_rectilinearHexagon_zero_sq {x₀ : ℝ} (hx₀ : x₀ ^ 2 ≤ 1) (x₂ : ℝ) :
    (rectilinearHexagon x₀ x₂).edgeLength 0 ^ 2 = (1 - hexCosP x₀) / 2 := by
  rw [edgeLength_def, dist_eq_norm, show finRotate 6 0 = 1 by decide, rectilinearHexagon_zero,
    rectilinearHexagon_one, sub_pt2, norm_pt2_sq, hexCosP_def,
    show (x₀ / 2 - x₀ / 2) ^ 2 + (-Real.sqrt (1 - x₀ ^ 2) / 2 - Real.sqrt (1 - x₀ ^ 2) / 2) ^ 2 =
      Real.sqrt (1 - x₀ ^ 2) ^ 2 by ring,
    Real.sq_sqrt (sub_nonneg.mpr hx₀)]
  ring

/-- Upper-right slanted edge squared length `(edgeLength 1)² = (1 - hexCosQ x₀ x₂) / 2`. -/
theorem edgeLength_rectilinearHexagon_one_sq {x₀ x₂ : ℝ} (hx₀ : x₀ ^ 2 ≤ 1) (hx₂ : x₂ ^ 2 ≤ 1) :
    (rectilinearHexagon x₀ x₂).edgeLength 1 ^ 2 = (1 - hexCosQ x₀ x₂) / 2 := by
  rw [edgeLength_def, dist_eq_norm, show finRotate 6 1 = 2 by decide, rectilinearHexagon_one,
    rectilinearHexagon_two, sub_pt2, norm_pt2_sq, hexCosQ_def]
  have hy₀ : Real.sqrt (1 - x₀ ^ 2) ^ 2 = 1 - x₀ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx₀)
  have hy₂ : Real.sqrt (1 - x₂ ^ 2) ^ 2 = 1 - x₂ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx₂)
  nlinarith [hy₀, hy₂]

/-- Upper-left slanted edge squared length `(edgeLength 2)² = (1 + hexCosR x₀ x₂) / 2`. -/
theorem edgeLength_rectilinearHexagon_two_sq {x₀ x₂ : ℝ} (hx₀ : x₀ ^ 2 ≤ 1) (hx₂ : x₂ ^ 2 ≤ 1) :
    (rectilinearHexagon x₀ x₂).edgeLength 2 ^ 2 = (1 + hexCosR x₀ x₂) / 2 := by
  rw [edgeLength_def, dist_eq_norm, show finRotate 6 2 = 3 by decide, rectilinearHexagon_two,
    rectilinearHexagon_three, sub_pt2, norm_pt2_sq, hexCosR_def]
  have hy₀ : Real.sqrt (1 - x₀ ^ 2) ^ 2 = 1 - x₀ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx₀)
  have hy₂ : Real.sqrt (1 - x₂ ^ 2) ^ 2 = 1 - x₂ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx₂)
  nlinarith [hy₀, hy₂]

end CosineTripleDefs

/-! ### Section 2: Admissibility Predicate and Bijection -/

section CosineTripleBijection

/-- Admissibility predicate for cosine triples `(p, q, r)` parameterizing unit-diameter rectilinear
hexagons. -/
def IsHexCosineTriple (p q r : ℝ) : Prop :=
  |p| < 1 ∧ |q| < 1 ∧ 0 < p + q ∧ r ≤ p * q ∧ p ^ 2 + q ^ 2 + r ^ 2 - 2 * p * q * r = 1

/-- Definitional unfolding of `PaperLib.Polygon.IsHexCosineTriple`. -/
theorem isHexCosineTriple_def (p q r : ℝ) :
    IsHexCosineTriple p q r =
      (|p| < 1 ∧ |q| < 1 ∧ 0 < p + q ∧ r ≤ p * q ∧ p ^ 2 + q ^ 2 + r ^ 2 - 2 * p * q * r = 1) := by
  rfl

/-- Characterization of `PaperLib.Polygon.IsHexCosineTriple`. -/
@[grind =]
theorem isHexCosineTriple_iff {p q r : ℝ} :
    IsHexCosineTriple p q r ↔
      |p| < 1 ∧ |q| < 1 ∧ 0 < p + q ∧ r ≤ p * q ∧ p ^ 2 + q ^ 2 + r ^ 2 - 2 * p * q * r = 1 := by
  rfl

private lemma mul_sqrt_sub_mul_sqrt_pos_of_param {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) :
    0 < x₀ * Real.sqrt (1 - x₂ ^ 2) - x₂ * Real.sqrt (1 - x₀ ^ 2) := by
  have hy₂ : 0 < Real.sqrt (1 - x₂ ^ 2) := h.sqrt_one_sub_sq_right_pos
  have hsq : |x₂ * Real.sqrt (1 - x₀ ^ 2)| ^ 2 < (x₀ * Real.sqrt (1 - x₂ ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt h.one_sub_sq_pos.le,
      Real.sq_sqrt h.one_sub_sq_right_pos.le]
    nlinarith [h.sq_lt_sq]
  exact sub_pos.mpr (_root_.abs_lt.mp
    ((sq_lt_sq₀ (abs_nonneg _) (mul_pos h.pos hy₂).le).mp hsq)).2

namespace IsRectilinearHexParam

/-- Forward cosine-triple admissibility: valid rectilinear hexagon parameters `(x₀, x₂)` produce a
valid cosine triple `(hexCosP x₀, hexCosQ x₀ x₂, hexCosR x₀ x₂)`. -/
theorem isHexCosineTriple {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) :
    IsHexCosineTriple (hexCosP x₀) (hexCosQ x₀ x₂) (hexCosR x₀ x₂) := by
  have hy₀_sq : Real.sqrt (1 - x₀ ^ 2) ^ 2 = 1 - x₀ ^ 2 := Real.sq_sqrt h.one_sub_sq_pos.le
  have hy₂_sq : Real.sqrt (1 - x₂ ^ 2) ^ 2 = 1 - x₂ ^ 2 :=
    Real.sq_sqrt h.one_sub_sq_right_pos.le
  have hp_abs : |hexCosP x₀| < 1 := by
    rw [hexCosP_def, _root_.abs_lt]
    constructor <;> nlinarith [h.pos, h.lt_one]
  have hcross_sub : 0 < x₀ * Real.sqrt (1 - x₂ ^ 2) - x₂ * Real.sqrt (1 - x₀ ^ 2) :=
    mul_sqrt_sub_mul_sqrt_pos_of_param h
  have hq_sq : 1 - hexCosQ x₀ x₂ ^ 2 =
      (x₀ * Real.sqrt (1 - x₂ ^ 2) - x₂ * Real.sqrt (1 - x₀ ^ 2)) ^ 2 := by
    rw [hexCosQ_def]
    nlinarith [hy₀_sq, hy₂_sq]
  have hq_abs : |hexCosQ x₀ x₂| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    nlinarith [hq_sq, sq_pos_of_pos hcross_sub]
  have hpq_pos : 0 < hexCosP x₀ + hexCosQ x₀ x₂ := by
    have heq : hexCosP x₀ + hexCosQ x₀ x₂ = x₀ * (x₀ + x₂) +
        Real.sqrt (1 - x₀ ^ 2) * (Real.sqrt (1 - x₂ ^ 2) - Real.sqrt (1 - x₀ ^ 2)) := by
      rw [hexCosP_def, hexCosQ_def]
      nlinarith [hy₀_sq]
    rw [heq]
    have hx_add : 0 < x₀ + x₂ := by linarith [(_root_.abs_lt.mp h.abs_lt).1]
    have hy_sub : 0 < Real.sqrt (1 - x₂ ^ 2) - Real.sqrt (1 - x₀ ^ 2) := sub_pos.mpr h.sqrt_lt_sqrt
    exact add_pos (mul_pos h.pos hx_add) (mul_pos h.sqrt_one_sub_sq_pos hy_sub)
  have hr_le : hexCosR x₀ x₂ ≤ hexCosP x₀ * hexCosQ x₀ x₂ := by
    have heq : hexCosP x₀ * hexCosQ x₀ x₂ - hexCosR x₀ x₂ =
        2 * x₀ * Real.sqrt (1 - x₀ ^ 2) *
          (x₀ * Real.sqrt (1 - x₂ ^ 2) - x₂ * Real.sqrt (1 - x₀ ^ 2)) := by
      set y₀ := Real.sqrt (1 - x₀ ^ 2)
      set y₂ := Real.sqrt (1 - x₂ ^ 2)
      rw [hexCosP_def, hexCosQ_def, hexCosR_def,
        show 2 * x₀ ^ 2 - 1 = x₀ ^ 2 - y₀ ^ 2 by linarith [hy₀_sq]]
      calc
        (x₀ ^ 2 - y₀ ^ 2) * (x₀ * x₂ + y₀ * y₂) - (x₀ * x₂ - y₀ * y₂)
          = (x₀ ^ 2 - y₀ ^ 2) * (x₀ * x₂ + y₀ * y₂) - (x₀ * x₂ - y₀ * y₂) * (x₀ ^ 2 + y₀ ^ 2) := by
            rw [show x₀ ^ 2 + y₀ ^ 2 = 1 by linarith [hy₀_sq], mul_one]
        _ = 2 * x₀ * y₀ * (x₀ * y₂ - x₂ * y₀) := by ring
    have hy₀_pos := h.sqrt_one_sub_sq_pos
    have hx₀_pos := h.pos
    have hprod_pos : 0 < 2 * x₀ * Real.sqrt (1 - x₀ ^ 2) *
        (x₀ * Real.sqrt (1 - x₂ ^ 2) - x₂ * Real.sqrt (1 - x₀ ^ 2)) := by
      positivity
    linarith
  have hcubic : hexCosP x₀ ^ 2 + hexCosQ x₀ x₂ ^ 2 + hexCosR x₀ x₂ ^ 2 -
      2 * hexCosP x₀ * hexCosQ x₀ x₂ * hexCosR x₀ x₂ = 1 := by
    rw [hexCosP_def, hexCosQ_def, hexCosR_def]
    have hfac : (x₀ * x₂ - Real.sqrt (1 - x₀ ^ 2) * Real.sqrt (1 - x₂ ^ 2) -
          (2 * x₀ ^ 2 - 1) * (x₀ * x₂ + Real.sqrt (1 - x₀ ^ 2) * Real.sqrt (1 - x₂ ^ 2))) ^ 2 =
        (1 - (2 * x₀ ^ 2 - 1) ^ 2) *
          (1 - (x₀ * x₂ + Real.sqrt (1 - x₀ ^ 2) * Real.sqrt (1 - x₂ ^ 2)) ^ 2) := by
      have hl : x₀ * x₂ - Real.sqrt (1 - x₀ ^ 2) * Real.sqrt (1 - x₂ ^ 2) -
          (2 * x₀ ^ 2 - 1) * (x₀ * x₂ + Real.sqrt (1 - x₀ ^ 2) * Real.sqrt (1 - x₂ ^ 2)) =
          -(2 * x₀ * Real.sqrt (1 - x₀ ^ 2) *
            (x₀ * Real.sqrt (1 - x₂ ^ 2) - x₂ * Real.sqrt (1 - x₀ ^ 2))) := by
        set y₀ := Real.sqrt (1 - x₀ ^ 2)
        set y₂ := Real.sqrt (1 - x₂ ^ 2)
        rw [show 2 * x₀ ^ 2 - 1 = x₀ ^ 2 - y₀ ^ 2 by linarith [hy₀_sq]]
        calc
          x₀ * x₂ - y₀ * y₂ - (x₀ ^ 2 - y₀ ^ 2) * (x₀ * x₂ + y₀ * y₂)
            = (x₀ * x₂ - y₀ * y₂) * (x₀ ^ 2 + y₀ ^ 2) -
                (x₀ ^ 2 - y₀ ^ 2) * (x₀ * x₂ + y₀ * y₂) := by
              rw [show x₀ ^ 2 + y₀ ^ 2 = 1 by linarith [hy₀_sq], mul_one]
          _ = -(2 * x₀ * y₀ * (x₀ * y₂ - x₂ * y₀)) := by ring
      rw [hl, neg_sq, mul_pow, mul_pow, mul_pow, hy₀_sq, ← hq_sq, hexCosQ_def]
      ring
    linarith [hfac]
  exact ⟨hp_abs, hq_abs, hpq_pos, hr_le, hcubic⟩

end IsRectilinearHexParam

namespace IsHexCosineTriple

/-- Strict bound `|r| < 1` implied by `PaperLib.Polygon.IsHexCosineTriple p q r`. -/
theorem abs_r_lt_one {p q r : ℝ} (h : IsHexCosineTriple p q r) : |r| < 1 := by
  rcases h with ⟨hp, hq, hpq, hr_le, hcubic⟩
  have hpq_abs : |p * q| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg p, abs_nonneg q, hp, hq]
  have hpq_bounds : -1 < p * q ∧ p * q < 1 := abs_lt.mp hpq_abs
  have hr_lt_one : r < 1 := lt_of_le_of_lt hr_le hpq_bounds.2
  have hfac : (1 + r) * (1 - r + 2 * p * q) = (p + q) ^ 2 := by
    linear_combination -hcubic
  have hfac_pos : 0 < 1 - r + 2 * p * q := by linarith [hpq_bounds.1, hr_le]
  have h1r_pos : 0 < 1 + r := by nlinarith [sq_pos_of_pos hpq]
  exact abs_lt.mpr ⟨by linarith, hr_lt_one⟩

/-- Strict ordering `r < q` implied by `PaperLib.Polygon.IsHexCosineTriple p q r`. -/
theorem r_lt_q {p q r : ℝ} (h : IsHexCosineTriple p q r) : r < q := by
  rcases h with ⟨hp, hq, hpq, hr_le, hcubic⟩
  have hp_bounds := abs_lt.mp hp
  have hq_bounds := abs_lt.mp hq
  have h1p : 0 < 1 - p := by linarith
  have h1p' : 0 < 1 + p := by linarith
  have h1q : 0 < 1 - q ^ 2 := by nlinarith [hq_bounds.1, hq_bounds.2]
  have hr_sub_sq : (p * q - r) ^ 2 = (1 - p ^ 2) * (1 - q ^ 2) := by
    linear_combination hcubic
  have hr_eq : p * q - r = Real.sqrt (1 - p ^ 2) * Real.sqrt (1 - q ^ 2) := by
    rw [← Real.sqrt_mul (by nlinarith [hp_bounds.1, hp_bounds.2]), ← hr_sub_sq,
      Real.sqrt_sq (sub_nonneg.mpr hr_le)]
  have hr_sub_q : q - r = Real.sqrt (1 - p) *
      (q * Real.sqrt (1 - p) + Real.sqrt (1 + p) * Real.sqrt (1 - q ^ 2)) := by
    have hsqrt_p : Real.sqrt (1 - p ^ 2) = Real.sqrt (1 - p) * Real.sqrt (1 + p) := by
      rw [← Real.sqrt_mul h1p.le]
      congr 1
      ring
    have hq1 : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p := Real.mul_self_sqrt h1p.le
    calc
      q - r = q * (1 - p) + (p * q - r) := by ring
      _ = q * (Real.sqrt (1 - p) * Real.sqrt (1 - p)) +
          Real.sqrt (1 - p) * Real.sqrt (1 + p) * Real.sqrt (1 - q ^ 2) := by
        rw [hq1, hr_eq, hsqrt_p]
      _ = Real.sqrt (1 - p) *
          (q * Real.sqrt (1 - p) + Real.sqrt (1 + p) * Real.sqrt (1 - q ^ 2)) := by ring
  have hinner_pos : 0 < q * Real.sqrt (1 - p) + Real.sqrt (1 + p) * Real.sqrt (1 - q ^ 2) := by
    by_cases hq0 : 0 ≤ q
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hq0 (Real.sqrt_nonneg _))
        (mul_pos (Real.sqrt_pos.mpr h1p') (Real.sqrt_pos.mpr h1q))
    · push Not at hq0
      have hsq : (-q * Real.sqrt (1 - p)) ^ 2 <
          (Real.sqrt (1 + p) * Real.sqrt (1 - q ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, neg_sq, Real.sq_sqrt h1p.le, Real.sq_sqrt h1p'.le,
          Real.sq_sqrt h1q.le]
        have hdiff : (1 + p) * (1 - q ^ 2) - q ^ 2 * (1 - p) = 1 + p - 2 * q ^ 2 := by ring
        have hpos1 : 0 < (1 + q) * (1 - 2 * q) := mul_pos (by linarith) (by linarith)
        nlinarith [hdiff, hpos1]
      have hlt := (sq_lt_sq₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq
      linarith
  exact sub_pos.mp (hr_sub_q ▸ mul_pos (Real.sqrt_pos.mpr h1p) hinner_pos)

private lemma mul_r_lt_p {p q r : ℝ} (h : IsHexCosineTriple p q r) : q * r < p := by
  rcases h with ⟨hp, hq, hpq, hr_le, hcubic⟩
  have hp_bounds := abs_lt.mp hp
  have hq_bounds := abs_lt.mp hq
  have h1p : 0 < 1 - p ^ 2 := by nlinarith [hp_bounds.1, hp_bounds.2]
  have h1q : 0 < 1 - q ^ 2 := by nlinarith [hq_bounds.1, hq_bounds.2]
  have hr_sub_sq : (p * q - r) ^ 2 = (1 - p ^ 2) * (1 - q ^ 2) := by
    linear_combination hcubic
  have hr_eq : p * q - r = Real.sqrt (1 - p ^ 2) * Real.sqrt (1 - q ^ 2) := by
    rw [← Real.sqrt_mul h1p.le, ← hr_sub_sq, Real.sqrt_sq (sub_nonneg.mpr hr_le)]
  have hp_sub : p - q * r = Real.sqrt (1 - q ^ 2) *
      (p * Real.sqrt (1 - q ^ 2) + q * Real.sqrt (1 - p ^ 2)) := by
    have hsqq : Real.sqrt (1 - q ^ 2) * Real.sqrt (1 - q ^ 2) = 1 - q ^ 2 :=
      Real.mul_self_sqrt h1q.le
    calc
      p - q * r = p * (1 - q ^ 2) + q * (p * q - r) := by ring
      _ = p * (Real.sqrt (1 - q ^ 2) * Real.sqrt (1 - q ^ 2)) +
          q * (Real.sqrt (1 - p ^ 2) * Real.sqrt (1 - q ^ 2)) := by rw [hsqq, hr_eq]
      _ = Real.sqrt (1 - q ^ 2) *
          (p * Real.sqrt (1 - q ^ 2) + q * Real.sqrt (1 - p ^ 2)) := by ring
  have hinner_pos : 0 < p * Real.sqrt (1 - q ^ 2) + q * Real.sqrt (1 - p ^ 2) := by
    by_cases hp0 : 0 ≤ p <;> by_cases hq0 : 0 ≤ q
    · rcases eq_or_lt_of_le hp0 with rfl | hp_pos
      · simpa using mul_pos (by linarith : 0 < q) (Real.sqrt_pos.mpr h1p)
      · exact add_pos_of_pos_of_nonneg
          (mul_pos hp_pos (Real.sqrt_pos.mpr h1q)) (mul_nonneg hq0 (Real.sqrt_nonneg _))
    · push Not at hq0
      have hsq : (-q * Real.sqrt (1 - p ^ 2)) ^ 2 < (p * Real.sqrt (1 - q ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, neg_sq, Real.sq_sqrt h1p.le, Real.sq_sqrt h1q.le]
        have hdiff : p ^ 2 * (1 - q ^ 2) - q ^ 2 * (1 - p ^ 2) = (p + q) * (p - q) := by ring
        have hpq_diff : 0 < (p + q) * (p - q) := mul_pos hpq (by linarith)
        linarith
      have hlt := (sq_lt_sq₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
        (mul_nonneg hp0 (Real.sqrt_nonneg _))).mp hsq
      linarith
    · push Not at hp0
      have hsq : (-p * Real.sqrt (1 - q ^ 2)) ^ 2 < (q * Real.sqrt (1 - p ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, neg_sq, Real.sq_sqrt h1p.le, Real.sq_sqrt h1q.le]
        have hdiff : q ^ 2 * (1 - p ^ 2) - p ^ 2 * (1 - q ^ 2) = (q + p) * (q - p) := by ring
        have hqp_diff : 0 < (q + p) * (q - p) := mul_pos (by linarith) (by linarith)
        linarith
      have hlt := (sq_lt_sq₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
        (mul_nonneg hq0 (Real.sqrt_nonneg _))).mp hsq
      linarith
    · push Not at hp0 hq0
      linarith
  exact sub_pos.mp (hp_sub ▸ mul_pos (Real.sqrt_pos.mpr h1q) hinner_pos)

/-- Strict inequality `|q + r| < 1 + p` implied by `PaperLib.Polygon.IsHexCosineTriple p q r`. -/
theorem abs_q_add_r_lt_one_add_p {p q r : ℝ} (h : IsHexCosineTriple p q r) :
    |q + r| < 1 + p := by
  have hp := abs_lt.mp h.1
  have h1p : 0 < 1 + p := by linarith
  have hqr : 0 < p - q * r := sub_pos.mpr (mul_r_lt_p h)
  have hdiff : (1 + p) ^ 2 - (q + r) ^ 2 = 2 * (1 + p) * (p - q * r) := by
    linear_combination -h.2.2.2.2
  have hsq : |q + r| ^ 2 < (1 + p) ^ 2 := by
    rw [sq_abs]
    nlinarith [mul_pos h1p hqr]
  exact (sq_lt_sq₀ (abs_nonneg _) h1p.le).mp hsq

/-- Inverse reconstruction produces valid rectilinear hexagon parameters `(x₀, x₂)` from any
admissible cosine triple `(p, q, r)`. -/
theorem isRectilinearHexParam {p q r : ℝ} (h : IsHexCosineTriple p q r) :
    IsRectilinearHexParam (Real.sqrt ((1 + p) / 2))
      ((q + r) / (2 * Real.sqrt ((1 + p) / 2))) := by
  have hp := abs_lt.mp h.1
  have hhalf_pos : 0 < (1 + p) / 2 := by linarith
  have hhalf_lt : (1 + p) / 2 < 1 := by linarith
  set x₀ := Real.sqrt ((1 + p) / 2)
  have hx₀_pos : 0 < x₀ := Real.sqrt_pos.mpr hhalf_pos
  have hx₀_lt : x₀ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hx₀_sq : x₀ ^ 2 = (1 + p) / 2 := Real.sq_sqrt hhalf_pos.le
  refine isRectilinearHexParam_iff.mpr ⟨hx₀_pos, hx₀_lt, ?_⟩
  rw [abs_div, abs_of_pos (mul_pos zero_lt_two hx₀_pos), div_lt_iff₀ (mul_pos zero_lt_two hx₀_pos),
    show x₀ * (2 * x₀) = 2 * x₀ ^ 2 by ring, hx₀_sq, show 2 * ((1 + p) / 2) = 1 + p by ring]
  exact h.abs_q_add_r_lt_one_add_p

/-- Reconstructing `(x₀, x₂)` from `IsHexCosineTriple p q r` recovers `p` via `hexCosP`. -/
theorem hexCosP_reconstruct {p q r : ℝ} (h : IsHexCosineTriple p q r) :
    hexCosP (Real.sqrt ((1 + p) / 2)) = p := by
  have hp := abs_lt.mp h.1
  rw [hexCosP_def, Real.sq_sqrt (by linarith)]
  ring

/-- Reconstructing `(x₀, x₂)` from `IsHexCosineTriple p q r` recovers `q` via `hexCosQ`. -/
theorem hexCosQ_reconstruct {p q r : ℝ} (h : IsHexCosineTriple p q r) :
    hexCosQ (Real.sqrt ((1 + p) / 2)) ((q + r) / (2 * Real.sqrt ((1 + p) / 2))) = q := by
  have hp := abs_lt.mp h.1
  have hr_lt_q := h.r_lt_q
  set x₀ := Real.sqrt ((1 + p) / 2)
  set x₂ := (q + r) / (2 * x₀)
  have hrec := h.isRectilinearHexParam
  have hx₀_pos : 0 < x₀ := hrec.pos
  have hx₀_sq : x₀ ^ 2 = (1 + p) / 2 := Real.sq_sqrt (by linarith)
  have hy₀_sq : Real.sqrt (1 - x₀ ^ 2) ^ 2 = (1 - p) / 2 := by
    rw [Real.sq_sqrt hrec.one_sub_sq_pos.le, hx₀_sq]; ring
  have hy₂_sq : Real.sqrt (1 - x₂ ^ 2) ^ 2 = 1 - x₂ ^ 2 :=
    Real.sq_sqrt hrec.one_sub_sq_right_pos.le
  have hx₂_mul : 2 * x₀ * x₂ = q + r := by
    dsimp [x₂]
    field_simp [hx₀_pos.ne']
  have hx₂_sq : (2 * x₀ * x₂) ^ 2 = 2 * (1 + p) * x₂ ^ 2 := by
    linear_combination 4 * x₂ ^ 2 * hx₀_sq
  have hmul : 2 * (1 + p) * (4 * Real.sqrt (1 - x₀ ^ 2) ^ 2 * Real.sqrt (1 - x₂ ^ 2) ^ 2) =
      2 * (1 + p) * (q - r) ^ 2 := by
    have h1 : 2 * (1 + p) * (4 * ((1 - p) / 2) * (1 - x₂ ^ 2)) =
        4 * (1 - p ^ 2) - 2 * (1 - p) * (2 * x₀ * x₂) ^ 2 := by
      linear_combination 2 * (1 - p) * hx₂_sq
    rw [hy₀_sq, hy₂_sq, h1, hx₂_mul]
    linear_combination -4 * h.2.2.2.2
  have h1p : 0 < 1 + p := by linarith
  have hdiv : 4 * Real.sqrt (1 - x₀ ^ 2) ^ 2 * Real.sqrt (1 - x₂ ^ 2) ^ 2 = (q - r) ^ 2 :=
    mul_left_cancel₀ (by linarith) hmul
  have hprod_sq : (2 * Real.sqrt (1 - x₀ ^ 2) * Real.sqrt (1 - x₂ ^ 2)) ^ 2 = (q - r) ^ 2 := by
    linarith [show (2 * Real.sqrt (1 - x₀ ^ 2) * Real.sqrt (1 - x₂ ^ 2)) ^ 2 =
        4 * Real.sqrt (1 - x₀ ^ 2) ^ 2 * Real.sqrt (1 - x₂ ^ 2) ^ 2 by ring]
  have hprod : 2 * Real.sqrt (1 - x₀ ^ 2) * Real.sqrt (1 - x₂ ^ 2) = q - r :=
    (sq_eq_sq₀ (by positivity) (sub_nonneg.mpr hr_lt_q.le)).mp hprod_sq
  rw [hexCosQ_def]
  have hx_mul : x₀ * x₂ = (q + r) / 2 := by linarith [hx₂_mul]
  linarith

/-- Reconstructing `(x₀, x₂)` from `IsHexCosineTriple p q r` recovers `r` via `hexCosR`. -/
theorem hexCosR_reconstruct {p q r : ℝ} (h : IsHexCosineTriple p q r) :
    hexCosR (Real.sqrt ((1 + p) / 2)) ((q + r) / (2 * Real.sqrt ((1 + p) / 2))) = r := by
  have hp := abs_lt.mp h.1
  have hx₀_pos : 0 < Real.sqrt ((1 + p) / 2) := Real.sqrt_pos.mpr (by linarith)
  have hsum := hexCosQ_add_hexCosR (Real.sqrt ((1 + p) / 2))
    ((q + r) / (2 * Real.sqrt ((1 + p) / 2)))
  have hq_rec := h.hexCosQ_reconstruct
  have hmul : 2 * Real.sqrt ((1 + p) / 2) *
      ((q + r) / (2 * Real.sqrt ((1 + p) / 2))) = q + r := by
    field_simp [hx₀_pos.ne']
  linarith

/-- Bundled triple reconstruction identity for `PaperLib.Polygon.hexCosineTriple`. -/
theorem hexCosineTriple_reconstruct {p q r : ℝ} (h : IsHexCosineTriple p q r) :
    hexCosineTriple (Real.sqrt ((1 + p) / 2))
      ((q + r) / (2 * Real.sqrt ((1 + p) / 2))) = (p, q, r) := by
  rw [hexCosineTriple_def, h.hexCosP_reconstruct, h.hexCosQ_reconstruct, h.hexCosR_reconstruct]

end IsHexCosineTriple

/-- Exact image characterization: `(p, q, r)` satisfies `PaperLib.Polygon.IsHexCosineTriple` if and
only if it arises from a valid rectilinear hexagon parameter pair `(x₀, x₂)`. -/
theorem isHexCosineTriple_iff_exists_rectilinearHexParam {p q r : ℝ} :
    IsHexCosineTriple p q r ↔
      ∃ x₀ x₂ : ℝ, IsRectilinearHexParam x₀ x₂ ∧ hexCosineTriple x₀ x₂ = (p, q, r) := by
  refine ⟨fun h ↦ ⟨Real.sqrt ((1 + p) / 2), (q + r) / (2 * Real.sqrt ((1 + p) / 2)),
      h.isRectilinearHexParam, h.hexCosineTriple_reconstruct⟩, ?_⟩
  rintro ⟨x₀, x₂, hx, htrip⟩
  rw [hexCosineTriple_def, Prod.mk.injEq, Prod.mk.injEq] at htrip
  rcases htrip with ⟨rfl, rfl, rfl⟩
  exact hx.isHexCosineTriple

/-- Injectivity of `PaperLib.Polygon.hexCosineTriple` on valid rectilinear hexagon parameters. -/
theorem hexCosineTriple_injOn :
    Set.InjOn (fun x : ℝ × ℝ ↦ hexCosineTriple x.1 x.2)
      {x : ℝ × ℝ | IsRectilinearHexParam x.1 x.2} := by
  rintro ⟨x₀, x₂⟩ hx ⟨y₀, y₂⟩ hy heq
  dsimp only at heq
  rw [hexCosineTriple_def, hexCosineTriple_def, Prod.mk.injEq, Prod.mk.injEq] at heq
  rcases heq with ⟨hp, hq, hr⟩
  have hx0_sq : x₀ ^ 2 = y₀ ^ 2 := by
    rw [hexCosP_def, hexCosP_def] at hp
    linarith
  have hx0_eq : x₀ = y₀ := (sq_eq_sq₀ hx.pos.le hy.pos.le).mp hx0_sq
  have hx2_mul : 2 * x₀ * x₂ = 2 * y₀ * y₂ := by
    rw [← hexCosQ_add_hexCosR x₀ x₂, ← hexCosQ_add_hexCosR y₀ y₂, hq, hr]
  have hx2_eq : x₂ = y₂ := by
    rw [hx0_eq] at hx2_mul
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hy.pos.ne') hx2_mul
  exact Prod.ext hx0_eq hx2_eq

/-- Semi-regular specialization of `PaperLib.Polygon.hexCosineTriple` for `0 ≤ r ≤ 1`:
`hexCosineTriple √(1 - r²) 0 = (1 - 2r², r, -r)`. -/
theorem hexCosineTriple_semiRegular {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    hexCosineTriple (Real.sqrt (1 - r ^ 2)) 0 = (1 - 2 * r ^ 2, r, -r) := by
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (1 - Real.sqrt (1 - r ^ 2) ^ 2) = r := by
    rw [Real.sq_sqrt h1r, show 1 - (1 - r ^ 2) = r ^ 2 by ring, Real.sqrt_sq hr0]
  rw [hexCosineTriple_def, hexCosP_def, hexCosQ_def, hexCosR_def, hsqrt, Real.sq_sqrt h1r,
    show (1 : ℝ) - 0 ^ 2 = 1 by norm_num, Real.sqrt_one]
  simp only [Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

end CosineTripleBijection

/-! ### Section 3: Cosine Triple Witnesses -/

section CosineTripleWitnesses

/-- Cosine triple witness for `PaperLib.Polygon.regularUnitHexagon`: `(1 / 2, 1 / 2, -(1 / 2))` is
admissible and agrees with `hexCosineTriple (√3 / 2) 0`. -/
theorem isHexCosineTriple_regularUnitHexagon :
    hexCosineTriple (Real.sqrt 3 / 2) 0 = (1 / 2, 1 / 2, -(1 / 2)) ∧
      IsHexCosineTriple (1 / 2) (1 / 2) (-(1 / 2)) := by
  have h1 : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    rw [show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have htrip : hexCosineTriple (Real.sqrt 3 / 2) 0 = (1 / 2, 1 / 2, -(1 / 2)) := by
    rw [← h1, hexCosineTriple_semiRegular (by norm_num) (by norm_num)]
    norm_num
  refine ⟨htrip, ?_⟩
  rw [isHexCosineTriple_iff]
  norm_num

/-- Cosine triple witness for the optimal `k = 8` semi-regular hexagon `semiRegularHexagon (1 / 5)`:
`(23 / 25, 1 / 5, -(1 / 5))` is admissible and matches `hexCosineTriple √(1 - (1 / 5)²) 0`. -/
theorem isHexCosineTriple_semiRegular_one_fifth :
    hexCosineTriple (Real.sqrt (1 - (1 / 5) ^ 2)) 0 = (23 / 25, 1 / 5, -(1 / 5)) ∧
      IsHexCosineTriple (23 / 25) (1 / 5) (-(1 / 5)) := by
  have htrip :
      hexCosineTriple (Real.sqrt (1 - (1 / 5 : ℝ) ^ 2)) 0 = (23 / 25, 1 / 5, -(1 / 5)) := by
    rw [hexCosineTriple_semiRegular (by norm_num) (by norm_num)]
    norm_num
  refine ⟨htrip, ?_⟩
  rw [isHexCosineTriple_iff]
  norm_num

/-- Cosine triple witness for the rational non-semi-regular rectilinear hexagon
`rectilinearHexagon (4 / 5) (3 / 5)`: `(7 / 25, 24 / 25, 0)` is admissible and realizes distinct
slanted squared edge lengths `1 / 50` and `1 / 2`. -/
theorem isHexCosineTriple_rectilinear_four_fifths_three_fifths :
    hexCosineTriple (4 / 5) (3 / 5) = (7 / 25, 24 / 25, 0) ∧
      IsHexCosineTriple (7 / 25) (24 / 25) 0 ∧
      (rectilinearHexagon (4 / 5) (3 / 5)).edgeLength 1 ^ 2 = 1 / 50 ∧
      (rectilinearHexagon (4 / 5) (3 / 5)).edgeLength 2 ^ 2 = 1 / 2 := by
  have hx₀ : (4 / 5 : ℝ) ^ 2 ≤ 1 := by norm_num
  have hx₂ : (3 / 5 : ℝ) ^ 2 ≤ 1 := by norm_num
  have hy₀ : Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
    rw [show (1 : ℝ) - (4 / 5 : ℝ) ^ 2 = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hy₂ : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 : ℝ) - (3 / 5 : ℝ) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have htrip : hexCosineTriple (4 / 5) (3 / 5) = (7 / 25, 24 / 25, 0) := by
    rw [hexCosineTriple_def, hexCosP_def, hexCosQ_def, hexCosR_def, hy₀, hy₂]
    norm_num
  have hcos : IsHexCosineTriple (7 / 25) (24 / 25) 0 := by
    rw [isHexCosineTriple_iff]
    norm_num
  have he1 : (rectilinearHexagon (4 / 5) (3 / 5)).edgeLength 1 ^ 2 = 1 / 50 := by
    rw [edgeLength_rectilinearHexagon_one_sq hx₀ hx₂, hexCosQ_def, hy₀, hy₂]
    norm_num
  have he2 : (rectilinearHexagon (4 / 5) (3 / 5)).edgeLength 2 ^ 2 = 1 / 2 := by
    rw [edgeLength_rectilinearHexagon_two_sq hx₀ hx₂, hexCosR_def, hy₀, hy₂]
    norm_num
  exact ⟨htrip, hcos, he1, he2⟩

end CosineTripleWitnesses

end PaperLib.Polygon
