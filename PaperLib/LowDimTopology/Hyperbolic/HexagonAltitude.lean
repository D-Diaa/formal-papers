module

public import PaperLib.LowDimTopology.Hyperbolic.HyperbolicHexagon

/-!
# Right-Angled Hexagon Altitudes, Return Orthogeodesics, and Collar Bounds

This module extends `PaperLib.Topology.LowDimensional.HyperbolicHexagon` with the altitude
`TauCeti.Hyperboloid.hexagonAltitude` between opposite sides of a right-angled hyperbolic
hexagon and the associated pair-of-pants return orthogeodesic arc length
`TauCeti.Hyperboloid.pantsReturnArcLength`, proving exact Lorentzian realization in `ℝ × ℝ²`,
evenness and swap symmetries, uniform Keen–Bers collar lower bounds, and asymptotic decay.

## Main declarations

- `TauCeti.Hyperboloid.hexagonAltitude`, `TauCeti.Hyperboloid.hexagonAltitude_def`,
  `TauCeti.Hyperboloid.hexagonAltitude_zero_left`,
  `TauCeti.Hyperboloid.hexagonAltitude_neg_left`,
  `TauCeti.Hyperboloid.hexagonAltitude_neg_mid`,
  `TauCeti.Hyperboloid.hexagonAltitude_neg_right`,
  `TauCeti.Hyperboloid.hexagonAltitude_swap_last`: altitude of a right-angled hyperbolic hexagon
  opposite side `a₁` and its boundary, parity, and swap symmetries.
- `TauCeti.Hyperboloid.pantsReturnArcLength`, `TauCeti.Hyperboloid.pantsReturnArcLength_def`,
  `TauCeti.Hyperboloid.pantsReturnArcLength_zero_left`,
  `TauCeti.Hyperboloid.pantsReturnArcLength_neg_left`,
  `TauCeti.Hyperboloid.pantsReturnArcLength_neg_mid`,
  `TauCeti.Hyperboloid.pantsReturnArcLength_neg_right`,
  `TauCeti.Hyperboloid.pantsReturnArcLength_swap_last`: pair-of-pants simple return
  orthogeodesic arc length leaving and returning perpendicularly to the first cuff.
- `TauCeti.Hyperboloid.neg_det_hexagonGram_eq`,
  `TauCeti.Hyperboloid.one_lt_sqrt_neg_det_hexagonGram_div_abs_sinh`,
  `TauCeti.Hyperboloid.hexagonAltitude_nonneg`, `TauCeti.Hyperboloid.hexagonAltitude_pos`,
  `TauCeti.Hyperboloid.hexagonAltitude_pos_iff`, `TauCeti.Hyperboloid.cosh_hexagonAltitude`,
  `TauCeti.Hyperboloid.sinh_sq_hexagonAltitude`,
  `TauCeti.Hyperboloid.pantsReturnArcLength_nonneg`,
  `TauCeti.Hyperboloid.pantsReturnArcLength_pos`,
  `TauCeti.Hyperboloid.pantsReturnArcLength_pos_iff`: Gram determinant expansion, positivity, and
  hyperbolic trigonometry of `hexagonAltitude` and `pantsReturnArcLength`.
- `TauCeti.Hyperboloid.abs_lorentzForm_hexagonCuffNormal_zero_seamNormal_zero`,
  `TauCeti.Hyperboloid.hexagonAltitude_eq_arcosh_abs_lorentzForm`,
  `TauCeti.Hyperboloid.isSpacelikeUnit_hexagonSeamNormal_zero`,
  `TauCeti.Hyperboloid.hexagonAltitude_le_hyperboloidDist`,
  `TauCeti.Hyperboloid.exists_mem_geodesic_hyperboloidDist_eq_hexagonAltitude`: Lorentzian
  cross-product realization of `hexagonAltitude` as the exact minimum distance between the
  opposite geodesics `hexagonCuffNormal ... 0` and `hexagonSeamNormal ... 0`.
- `TauCeti.Hyperboloid.four_add_sinh_sq_le_neg_det_hexagonGram`,
  `TauCeti.Hyperboloid.arcosh_le_hexagonAltitude_of_abs_le`,
  `TauCeti.Hyperboloid.forall_arcosh_le_hexagonAltitude_of_abs_le`,
  `TauCeti.Hyperboloid.collar_lower_bound_pantsReturnArcLength`,
  `TauCeti.Hyperboloid.forall_collar_lower_bound_pantsReturnArcLength`: uniform Keen–Bers collar
  lower bounds depending only on a cuff upper bound `A` or `ε₀`.
- `TauCeti.Hyperboloid.tendsto_hexagonAltitude_zero`,
  `TauCeti.Hyperboloid.tendsto_pantsReturnArcLength_zero`: asymptotic decay as the base cuff
  parameter tends to `+∞`.
- `TauCeti.Hyperboloid.hexagonAltitude_one_one_one_pos`,
  `TauCeti.Hyperboloid.pantsReturnArcLength_two_two_two_pos`,
  `TauCeti.Hyperboloid.collar_strict_witness_two_two_two`: concrete positive and strict collar
  witnesses on `ℝ`.
-/

@[expose] public section

namespace TauCeti.Hyperboloid

/-! ### Hexagon altitude, return orthogeodesic arc length, and algebraic identities -/

section Altitude

/-- The **altitude** of a right-angled hyperbolic hexagon from the side of length `a₁` to its
opposite side, defined by `arcosh (√(-det (hexagonGram a₁ a₂ a₃)) / |sinh a₁|)` (and `0` at
`a₁ = 0`). -/
noncomputable def hexagonAltitude (a₁ a₂ a₃ : ℝ) : ℝ :=
  Real.arcosh (Real.sqrt (-Matrix.det (hexagonGram a₁ a₂ a₃)) / |Real.sinh a₁|)

/-- Definitional unfolding of `TauCeti.Hyperboloid.hexagonAltitude`. -/
lemma hexagonAltitude_def (a₁ a₂ a₃ : ℝ) :
    hexagonAltitude a₁ a₂ a₃ =
      Real.arcosh (Real.sqrt (-Matrix.det (hexagonGram a₁ a₂ a₃)) / |Real.sinh a₁|) := rfl

/-- Boundary value of `hexagonAltitude` at `a₁ = 0`. -/
@[simp, grind =]
theorem hexagonAltitude_zero_left (a₂ a₃ : ℝ) : hexagonAltitude 0 a₂ a₃ = 0 := by
  rw [hexagonAltitude_def, Real.sinh_zero, abs_zero, div_zero, Real.arcosh]
  norm_num [Real.sqrt_eq_zero']

/-- Evenness of `hexagonAltitude` in its first argument `a₁`. -/
@[simp, grind =]
theorem hexagonAltitude_neg_left (a₁ a₂ a₃ : ℝ) :
    hexagonAltitude (-a₁) a₂ a₃ = hexagonAltitude a₁ a₂ a₃ := by
  simp only [hexagonAltitude_def, det_hexagonGram, Real.cosh_neg, Real.sinh_neg, abs_neg]

/-- Evenness of `hexagonAltitude` in its second argument `a₂`. -/
@[simp, grind =]
theorem hexagonAltitude_neg_mid (a₁ a₂ a₃ : ℝ) :
    hexagonAltitude a₁ (-a₂) a₃ = hexagonAltitude a₁ a₂ a₃ := by
  simp only [hexagonAltitude_def, det_hexagonGram, Real.cosh_neg]

/-- Evenness of `hexagonAltitude` in its third argument `a₃`. -/
@[simp, grind =]
theorem hexagonAltitude_neg_right (a₁ a₂ a₃ : ℝ) :
    hexagonAltitude a₁ a₂ (-a₃) = hexagonAltitude a₁ a₂ a₃ := by
  simp only [hexagonAltitude_def, det_hexagonGram, Real.cosh_neg]

/-- Symmetry of `hexagonAltitude` under swapping the last two parameters `a₂, a₃`. -/
theorem hexagonAltitude_swap_last (a₁ a₂ a₃ : ℝ) :
    hexagonAltitude a₁ a₃ a₂ = hexagonAltitude a₁ a₂ a₃ := by
  have hdet : Matrix.det (hexagonGram a₁ a₃ a₂) = Matrix.det (hexagonGram a₁ a₂ a₃) := by
    rw [det_hexagonGram, det_hexagonGram]
    ring
  rw [hexagonAltitude_def, hexagonAltitude_def, hdet]

/-- Length of the simple orthogeodesic arc in a hyperbolic pair of pants with cuff lengths
`ℓ₁, ℓ₂, ℓ₃` that leaves the first cuff orthogonally, crosses the opposite seam orthogonally, and
returns to the first cuff (`2 * hexagonAltitude (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2)`). -/
noncomputable def pantsReturnArcLength (ℓ₁ ℓ₂ ℓ₃ : ℝ) : ℝ :=
  2 * hexagonAltitude (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2)

/-- Definitional unfolding of `TauCeti.Hyperboloid.pantsReturnArcLength`. -/
lemma pantsReturnArcLength_def (ℓ₁ ℓ₂ ℓ₃ : ℝ) :
    pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃ = 2 * hexagonAltitude (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2) := rfl

/-- Boundary value of `pantsReturnArcLength` at `ℓ₁ = 0`. -/
@[simp, grind =]
theorem pantsReturnArcLength_zero_left (ℓ₂ ℓ₃ : ℝ) : pantsReturnArcLength 0 ℓ₂ ℓ₃ = 0 := by
  rw [pantsReturnArcLength_def, zero_div, hexagonAltitude_zero_left, mul_zero]

/-- Evenness of `pantsReturnArcLength` in the first cuff parameter `ℓ₁`. -/
@[simp, grind =]
theorem pantsReturnArcLength_neg_left (ℓ₁ ℓ₂ ℓ₃ : ℝ) :
    pantsReturnArcLength (-ℓ₁) ℓ₂ ℓ₃ = pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃ := by
  rw [pantsReturnArcLength_def, pantsReturnArcLength_def, neg_div, hexagonAltitude_neg_left]

/-- Evenness of `pantsReturnArcLength` in the second cuff parameter `ℓ₂`. -/
@[simp, grind =]
theorem pantsReturnArcLength_neg_mid (ℓ₁ ℓ₂ ℓ₃ : ℝ) :
    pantsReturnArcLength ℓ₁ (-ℓ₂) ℓ₃ = pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃ := by
  rw [pantsReturnArcLength_def, pantsReturnArcLength_def, neg_div, hexagonAltitude_neg_mid]

/-- Evenness of `pantsReturnArcLength` in the third cuff parameter `ℓ₃`. -/
@[simp, grind =]
theorem pantsReturnArcLength_neg_right (ℓ₁ ℓ₂ ℓ₃ : ℝ) :
    pantsReturnArcLength ℓ₁ ℓ₂ (-ℓ₃) = pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃ := by
  rw [pantsReturnArcLength_def, pantsReturnArcLength_def, neg_div, hexagonAltitude_neg_right]

/-- Symmetry of `pantsReturnArcLength` under swapping the last two cuff lengths `ℓ₂, ℓ₃`. -/
theorem pantsReturnArcLength_swap_last (ℓ₁ ℓ₂ ℓ₃ : ℝ) :
    pantsReturnArcLength ℓ₁ ℓ₃ ℓ₂ = pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃ := by
  rw [pantsReturnArcLength_def, pantsReturnArcLength_def, hexagonAltitude_swap_last]

/-- Exact expansion of `-det (hexagonGram a₁ a₂ a₃)` isolating `sinh(a₁)^2`. -/
theorem neg_det_hexagonGram_eq (a₁ a₂ a₃ : ℝ) :
    -Matrix.det (hexagonGram a₁ a₂ a₃) =
      Real.sinh a₁ ^ 2 +
        (Real.cosh a₂ ^ 2 + Real.cosh a₃ ^ 2 +
          2 * Real.cosh a₁ * Real.cosh a₂ * Real.cosh a₃) := by
  rw [det_hexagonGram]
  linear_combination Real.cosh_sq_sub_sinh_sq a₁

private lemma four_le_cosh_sq_add_cosh_sq_add_two_mul_cosh (a₁ a₂ a₃ : ℝ) :
    4 ≤ Real.cosh a₂ ^ 2 + Real.cosh a₃ ^ 2 +
      2 * Real.cosh a₁ * Real.cosh a₂ * Real.cosh a₃ := by
  have h₁ : 1 ≤ Real.cosh a₁ := Real.one_le_cosh a₁
  have h₂ : 1 ≤ Real.cosh a₂ := Real.one_le_cosh a₂
  have h₃ : 1 ≤ Real.cosh a₃ := Real.one_le_cosh a₃
  have h₁₂ : 1 ≤ Real.cosh a₁ * Real.cosh a₂ := by nlinarith
  nlinarith

/-- Uniform lower bound `4 + sinh(a₁)^2 ≤ -det (hexagonGram a₁ a₂ a₃)` for all real
`a₁, a₂, a₃`. -/
theorem four_add_sinh_sq_le_neg_det_hexagonGram (a₁ a₂ a₃ : ℝ) :
    4 + Real.sinh a₁ ^ 2 ≤ -Matrix.det (hexagonGram a₁ a₂ a₃) := by
  rw [neg_det_hexagonGram_eq]
  linarith [four_le_cosh_sq_add_cosh_sq_add_two_mul_cosh a₁ a₂ a₃]

/-- Whenever `a₁ ≠ 0`, the hexagon altitude ratio `√(-det G) / |sinh a₁|` strictly exceeds `1`. -/
theorem one_lt_sqrt_neg_det_hexagonGram_div_abs_sinh {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (a₂ a₃ : ℝ) :
    1 < Real.sqrt (-Matrix.det (hexagonGram a₁ a₂ a₃)) / |Real.sinh a₁| := by
  have hs_pos : 0 < |Real.sinh a₁| := abs_pos.mpr (Real.sinh_ne_zero.mpr ha₁)
  rw [one_lt_div hs_pos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _)
    (by linarith [four_add_sinh_sq_le_neg_det_hexagonGram a₁ a₂ a₃])

/-- Strict positivity of `hexagonAltitude a₁ a₂ a₃` whenever `a₁ ≠ 0`. -/
theorem hexagonAltitude_pos {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (a₂ a₃ : ℝ) :
    0 < hexagonAltitude a₁ a₂ a₃ := by
  rw [hexagonAltitude_def]
  exact Real.arcosh_pos (one_lt_sqrt_neg_det_hexagonGram_div_abs_sinh ha₁ a₂ a₃)

/-- Unconditional nonnegativity of `hexagonAltitude a₁ a₂ a₃`. -/
theorem hexagonAltitude_nonneg (a₁ a₂ a₃ : ℝ) : 0 ≤ hexagonAltitude a₁ a₂ a₃ := by
  rcases eq_or_ne a₁ 0 with rfl | ha₁
  · simp
  · exact (hexagonAltitude_pos ha₁ a₂ a₃).le

/-- Positivity of `hexagonAltitude a₁ a₂ a₃` holds if and only if `a₁ ≠ 0`. -/
theorem hexagonAltitude_pos_iff (a₁ a₂ a₃ : ℝ) : 0 < hexagonAltitude a₁ a₂ a₃ ↔ a₁ ≠ 0 :=
  ⟨fun h h0 ↦ by simp [h0] at h, fun h ↦ hexagonAltitude_pos h a₂ a₃⟩

/-- Hyperbolic cosine of `hexagonAltitude a₁ a₂ a₃` for `a₁ ≠ 0`. -/
theorem cosh_hexagonAltitude {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (a₂ a₃ : ℝ) :
    Real.cosh (hexagonAltitude a₁ a₂ a₃) =
      Real.sqrt (-Matrix.det (hexagonGram a₁ a₂ a₃)) / |Real.sinh a₁| := by
  rw [hexagonAltitude_def]
  exact Real.cosh_arcosh (one_lt_sqrt_neg_det_hexagonGram_div_abs_sinh ha₁ a₂ a₃).le

/-- Squared hyperbolic sine of `hexagonAltitude a₁ a₂ a₃` for `a₁ ≠ 0`. -/
theorem sinh_sq_hexagonAltitude {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (a₂ a₃ : ℝ) :
    Real.sinh (hexagonAltitude a₁ a₂ a₃) ^ 2 =
      (Real.cosh a₂ ^ 2 + Real.cosh a₃ ^ 2 + 2 * Real.cosh a₁ * Real.cosh a₂ * Real.cosh a₃) /
        Real.sinh a₁ ^ 2 := by
  have hs₁ : Real.sinh a₁ ≠ 0 := Real.sinh_ne_zero.mpr ha₁
  have hcs := Real.cosh_sq_sub_sinh_sq (hexagonAltitude a₁ a₂ a₃)
  have hdet_nn : 0 ≤ -Matrix.det (hexagonGram a₁ a₂ a₃) :=
    by linarith [det_hexagonGram_neg a₁ a₂ a₃]
  have hcosh_sq : Real.cosh (hexagonAltitude a₁ a₂ a₃) ^ 2 =
      -Matrix.det (hexagonGram a₁ a₂ a₃) / Real.sinh a₁ ^ 2 := by
    rw [cosh_hexagonAltitude ha₁ a₂ a₃, div_pow, Real.sq_sqrt hdet_nn, sq_abs]
  rw [neg_det_hexagonGram_eq, add_div, div_self (pow_ne_zero 2 hs₁)] at hcosh_sq
  linarith

/-- Unconditional nonnegativity of `pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃`. -/
theorem pantsReturnArcLength_nonneg (ℓ₁ ℓ₂ ℓ₃ : ℝ) : 0 ≤ pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃ := by
  rw [pantsReturnArcLength_def]
  exact mul_nonneg zero_le_two (hexagonAltitude_nonneg (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2))

/-- Strict positivity of `pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃` for `0 < ℓ₁` and arbitrary `ℓ₂, ℓ₃`. -/
theorem pantsReturnArcLength_pos {ℓ₁ : ℝ} (hℓ₁ : 0 < ℓ₁) (ℓ₂ ℓ₃ : ℝ) :
    0 < pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃ := by
  rw [pantsReturnArcLength_def]
  exact mul_pos two_pos (hexagonAltitude_pos (half_pos hℓ₁).ne' (ℓ₂ / 2) (ℓ₃ / 2))

/-- Positivity of `pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃` holds if and only if `ℓ₁ ≠ 0`. -/
theorem pantsReturnArcLength_pos_iff (ℓ₁ ℓ₂ ℓ₃ : ℝ) :
    0 < pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃ ↔ ℓ₁ ≠ 0 := by
  rw [pantsReturnArcLength_def]
  constructor
  · intro h h0
    simp [h0] at h
  · intro h
    exact mul_pos two_pos (hexagonAltitude_pos (div_ne_zero h two_ne_zero) (ℓ₂ / 2) (ℓ₃ / 2))

end Altitude

/-! ### Exact Lorentzian cross-product realization of the hexagon altitude -/

section Realization

private lemma radicand_mul_sinh_sq_eq_neg_det (a₁ a₂ : ℝ) {a₃ : ℝ} (ha₃ : a₃ ≠ 0) :
    Real.sinh a₃ ^ 2 *
      ((Real.cosh a₂ * (Real.cosh a₃ / Real.sinh a₃) + Real.cosh a₁ / Real.sinh a₃) ^ 2 -
        Real.cosh a₂ ^ 2 + 1) = -Matrix.det (hexagonGram a₁ a₂ a₃) := by
  have hs₃ : Real.sinh a₃ ≠ 0 := Real.sinh_ne_zero.mpr ha₃
  have hcs₃ := Real.cosh_sq_sub_sinh_sq a₃
  rw [det_hexagonGram]
  calc Real.sinh a₃ ^ 2 *
        ((Real.cosh a₂ * (Real.cosh a₃ / Real.sinh a₃) + Real.cosh a₁ / Real.sinh a₃) ^ 2 -
          Real.cosh a₂ ^ 2 + 1)
    _ = (Real.cosh a₂ * Real.cosh a₃ + Real.cosh a₁) ^ 2 +
          (1 - Real.cosh a₂ ^ 2) * Real.sinh a₃ ^ 2 := by field_simp [hs₃]; ring
    _ = -(1 - Real.cosh a₁ ^ 2 - Real.cosh a₂ ^ 2 - Real.cosh a₃ ^ 2 -
          2 * Real.cosh a₁ * Real.cosh a₂ * Real.cosh a₃) := by
        linear_combination (Real.cosh a₂ ^ 2 - 1) * hcs₃

/-- Exact Lorentz pairing between the cuff normal `hexagonCuffNormal a₁ a₂ a₃ 0` and the opposite
seam normal `hexagonSeamNormal a₁ a₂ a₃ 0` for `a₃ ≠ 0` and arbitrary `a₁, a₂ : ℝ`. -/
theorem abs_lorentzForm_hexagonCuffNormal_zero_seamNormal_zero
    (a₁ a₂ : ℝ) {a₃ : ℝ} (ha₃ : a₃ ≠ 0) :
    |lorentzForm (hexagonCuffNormal a₁ a₂ a₃ 0) (hexagonSeamNormal a₁ a₂ a₃ 0)| =
      Real.sqrt (-Matrix.det (hexagonGram a₁ a₂ a₃)) / |Real.sinh a₁| := by
  have hcross : lorentzForm (hexagonCuffNormal a₁ a₂ a₃ 0)
      (lorentzCross (hexagonCuffNormal a₁ a₂ a₃ 1) (hexagonCuffNormal a₁ a₂ a₃ 2)) =
      -(Real.sinh a₃ * Real.sqrt ((Real.cosh a₂ * (Real.cosh a₃ / Real.sinh a₃) +
        Real.cosh a₁ / Real.sinh a₃) ^ 2 - Real.cosh a₂ ^ 2 + 1)) := by
    rw [lorentzForm_apply, hexagonCuffNormal_zero, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lorentzCross_snd_zero,
      hexagonCuffNormal_one, hexagonCuffNormal_two, RCLike.inner_apply, conj_trivial]
    ring
  rw [hexagonSeamNormal_zero, map_smul, smul_eq_mul, hcross, abs_mul, abs_inv, abs_neg, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq_eq_abs (Real.sinh a₃),
    ← Real.sqrt_mul (sq_nonneg _), radicand_mul_sinh_sq_eq_neg_det a₁ a₂ ha₃, inv_mul_eq_div]

/-- Identification of `hexagonAltitude a₁ a₂ a₃` with `arcosh |lorentzForm v₀ u₀|` whenever
`a₃ ≠ 0`. -/
theorem hexagonAltitude_eq_arcosh_abs_lorentzForm (a₁ a₂ : ℝ) {a₃ : ℝ} (ha₃ : a₃ ≠ 0) :
    hexagonAltitude a₁ a₂ a₃ =
      Real.arcosh |lorentzForm (hexagonCuffNormal a₁ a₂ a₃ 0) (hexagonSeamNormal a₁ a₂ a₃ 0)| := by
  rw [hexagonAltitude_def, abs_lorentzForm_hexagonCuffNormal_zero_seamNormal_zero a₁ a₂ ha₃]

/-- The opposite seam vector `hexagonSeamNormal a₁ a₂ a₃ 0` is a unit spacelike normal whenever
`a₁ ≠ 0` and `a₃ ≠ 0` (for any `a₂ : ℝ`). -/
theorem isSpacelikeUnit_hexagonSeamNormal_zero {a₁ : ℝ} (a₂ : ℝ) {a₃ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₃ : a₃ ≠ 0) :
    IsSpacelikeUnit (hexagonSeamNormal a₁ a₂ a₃ 0) := by
  have hs₁ : Real.sinh a₁ ≠ 0 := Real.sinh_ne_zero.mpr ha₁
  rw [isSpacelikeUnit_iff, hexagonSeamNormal_zero]
  simp only [map_smul, smul_apply, smul_eq_mul, lorentzForm_lorentzCross_self,
    lorentzForm_hexagonCuffNormal a₁ a₂ ha₃, hexagonGram_one_two, hexagonGram_one_one,
    hexagonGram_two_two]
  field_simp [hs₁]
  linear_combination Real.cosh_sq_sub_sinh_sq a₁

/-- Universal distance lower bound between the opposite geodesics `hexagonCuffNormal ... 0` and
`hexagonSeamNormal ... 0` whenever `a₁ ≠ 0` and `a₃ ≠ 0`. -/
theorem hexagonAltitude_le_hyperboloidDist {a₁ : ℝ} (a₂ : ℝ) {a₃ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₃ : a₃ ≠ 0)
    {p q : hyperboloid (EuclideanSpace ℝ (Fin 2))}
    (hp : p ∈ hyperboloidGeodesic (hexagonCuffNormal a₁ a₂ a₃ 0))
    (hq : q ∈ hyperboloidGeodesic (hexagonSeamNormal a₁ a₂ a₃ 0)) :
    hexagonAltitude a₁ a₂ a₃ ≤ hyperboloidDist p q :=
  le_hyperboloidDist_of_abs_lorentzForm_eq_cosh
    (isSpacelikeUnit_hexagonCuffNormal a₁ a₂ ha₃ 0)
    (isSpacelikeUnit_hexagonSeamNormal_zero a₂ ha₁ ha₃)
    (hexagonAltitude_pos ha₁ a₂ a₃).le
    ((abs_lorentzForm_hexagonCuffNormal_zero_seamNormal_zero a₁ a₂ ha₃).trans
      (cosh_hexagonAltitude ha₁ a₂ a₃).symm)
    hp hq

/-- **Common-perpendicular altitude realization**: for `a₁ ≠ 0`, `a₃ ≠ 0`, and any `a₂ : ℝ`, there
exist points `p ∈ hyperboloidGeodesic (hexagonCuffNormal a₁ a₂ a₃ 0)` and
`q ∈ hyperboloidGeodesic (hexagonSeamNormal a₁ a₂ a₃ 0)` attaining exact hyperboloid distance
`hexagonAltitude a₁ a₂ a₃`. -/
theorem exists_mem_geodesic_hyperboloidDist_eq_hexagonAltitude {a₁ : ℝ} (a₂ : ℝ) {a₃ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₃ : a₃ ≠ 0) :
    ∃ p ∈ hyperboloidGeodesic (hexagonCuffNormal a₁ a₂ a₃ 0),
      ∃ q ∈ hyperboloidGeodesic (hexagonSeamNormal a₁ a₂ a₃ 0),
        hyperboloidDist p q = hexagonAltitude a₁ a₂ a₃ := by
  have h_ultra : 1 < |lorentzForm (hexagonCuffNormal a₁ a₂ a₃ 0)
      (hexagonSeamNormal a₁ a₂ a₃ 0)| := by
    rw [abs_lorentzForm_hexagonCuffNormal_zero_seamNormal_zero a₁ a₂ ha₃]
    exact one_lt_sqrt_neg_det_hexagonGram_div_abs_sinh ha₁ a₂ a₃
  obtain ⟨p, hp, q, hq, hdist⟩ := exists_mem_geodesic_hyperboloidDist_eq_arcosh
    (isSpacelikeUnit_hexagonCuffNormal a₁ a₂ ha₃ 0)
    (isSpacelikeUnit_hexagonSeamNormal_zero a₂ ha₁ ha₃) h_ultra
  exact ⟨p, hp, q, hq, hdist.trans (hexagonAltitude_eq_arcosh_abs_lorentzForm a₁ a₂ ha₃).symm⟩

end Realization

/-! ### Uniform Keen–Bers collar lower bounds and asymptotic decay -/

section CollarAndAsymptotics

private lemma arcosh_sqrt_one_add_four_div_sinh_sq_pos {A : ℝ} (hA : A ≠ 0) :
    0 < Real.arcosh (Real.sqrt (1 + 4 / Real.sinh A ^ 2)) := by
  have hsA_sq : 0 < Real.sinh A ^ 2 := sq_pos_of_ne_zero (Real.sinh_ne_zero.mpr hA)
  have hgt : 1 < Real.sqrt (1 + 4 / Real.sinh A ^ 2) :=
    Real.sqrt_one.symm.trans_lt
      (Real.sqrt_lt_sqrt zero_le_one (by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hsA_sq]))
  exact Real.arcosh_pos hgt

/-- **Uniform hexagon altitude collar lower bound**: whenever `a₁ ≠ 0` and `|a₁| ≤ A`,
`hexagonAltitude a₁ a₂ a₃` is bounded below by the positive constant
`arcosh (√(1 + 4 / sinh(A)^2))` depending only on `A`, uniformly over all `a₂, a₃ : ℝ`. -/
theorem arcosh_le_hexagonAltitude_of_abs_le {a₁ A : ℝ} (ha₁ : a₁ ≠ 0) (hA : |a₁| ≤ A)
    (a₂ a₃ : ℝ) :
    Real.arcosh (Real.sqrt (1 + 4 / Real.sinh A ^ 2)) ≤ hexagonAltitude a₁ a₂ a₃ := by
  have hs₁_pos : 0 < Real.sinh a₁ ^ 2 := sq_pos_of_ne_zero (Real.sinh_ne_zero.mpr ha₁)
  have hs_le : |Real.sinh a₁| ≤ Real.sinh A := by
    rw [Real.abs_sinh]
    exact Real.sinh_le_sinh.mpr hA
  have hs_sq_le : Real.sinh a₁ ^ 2 ≤ Real.sinh A ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs_le 2
  have hrad_le :
      1 + 4 / Real.sinh A ^ 2 ≤ -Matrix.det (hexagonGram a₁ a₂ a₃) / Real.sinh a₁ ^ 2 := by
    have hdiv_le : 4 / Real.sinh A ^ 2 ≤ 4 / Real.sinh a₁ ^ 2 := by gcongr
    have hdet : 1 + 4 / Real.sinh a₁ ^ 2 = (4 + Real.sinh a₁ ^ 2) / Real.sinh a₁ ^ 2 := by
      field_simp [hs₁_pos.ne']; ring
    have h4 := div_le_div_of_nonneg_right (four_add_sinh_sq_le_neg_det_hexagonGram a₁ a₂ a₃)
      hs₁_pos.le
    linarith
  have hsqrt_le : Real.sqrt (1 + 4 / Real.sinh A ^ 2) ≤
      Real.sqrt (-Matrix.det (hexagonGram a₁ a₂ a₃)) / |Real.sinh a₁| := by
    have h1 := Real.sqrt_le_sqrt hrad_le
    rwa [Real.sqrt_div (by linarith [det_hexagonGram_neg a₁ a₂ a₃]), Real.sqrt_sq_eq_abs] at h1
  have hc_pos : 0 < Real.sqrt (1 + 4 / Real.sinh A ^ 2) := by positivity
  have hr_pos : 0 < Real.sqrt (-Matrix.det (hexagonGram a₁ a₂ a₃)) / |Real.sinh a₁| :=
    zero_lt_one.trans (one_lt_sqrt_neg_det_hexagonGram_div_abs_sinh ha₁ a₂ a₃)
  rw [hexagonAltitude_def]
  exact (Real.arcosh_le_arcosh hc_pos hr_pos).mpr hsqrt_le

/-- Quantified Keen–Bers altitude collar constant: for every `A > 0`, the constant
`arcosh (√(1 + 4 / sinh(A)^2))` is strictly positive and bounds `hexagonAltitude a₁ a₂ a₃` from
below for all `a₁ ≠ 0` with `|a₁| ≤ A` and all `a₂, a₃ : ℝ`. -/
theorem forall_arcosh_le_hexagonAltitude_of_abs_le {A : ℝ} (hA : 0 < A) :
    0 < Real.arcosh (Real.sqrt (1 + 4 / Real.sinh A ^ 2)) ∧
      ∀ a₁ a₂ a₃ : ℝ, a₁ ≠ 0 → |a₁| ≤ A →
        Real.arcosh (Real.sqrt (1 + 4 / Real.sinh A ^ 2)) ≤ hexagonAltitude a₁ a₂ a₃ :=
  ⟨arcosh_sqrt_one_add_four_div_sinh_sq_pos hA.ne',
    fun _ a₂ a₃ ha₁ hle ↦ arcosh_le_hexagonAltitude_of_abs_le ha₁ hle a₂ a₃⟩

/-- **Keen–Bers collar lower bound for return orthogeodesics**: for any pair of pants whose
first cuff length satisfies `0 < ℓ₁ ≤ ε₀`, the simple return orthogeodesic arc length is at least
`2 * arcosh (√(1 + 4 / sinh(ε₀ / 2)^2))`, independent of `ℓ₁, ℓ₂, ℓ₃`. -/
theorem collar_lower_bound_pantsReturnArcLength {ℓ₁ ε₀ : ℝ}
    (hℓ₁ : 0 < ℓ₁) (hε₀ : ℓ₁ ≤ ε₀) (ℓ₂ ℓ₃ : ℝ) :
    2 * Real.arcosh (Real.sqrt (1 + 4 / Real.sinh (ε₀ / 2) ^ 2)) ≤
      pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃ := by
  rw [pantsReturnArcLength_def]
  have habs_le : |ℓ₁ / 2| ≤ ε₀ / 2 := by
    rw [abs_of_pos (half_pos hℓ₁)]
    linarith
  exact mul_le_mul_of_nonneg_left
    (arcosh_le_hexagonAltitude_of_abs_le (half_pos hℓ₁).ne' habs_le (ℓ₂ / 2) (ℓ₃ / 2))
    zero_le_two

/-- Quantified Keen–Bers collar constant for `pantsReturnArcLength`: for every `ε₀ > 0`, the
collar bound `2 * arcosh (√(1 + 4 / sinh(ε₀ / 2)^2))` is strictly positive and holds uniformly for
all `0 < ℓ₁ ≤ ε₀` and all `ℓ₂, ℓ₃ : ℝ`. -/
theorem forall_collar_lower_bound_pantsReturnArcLength {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    0 < 2 * Real.arcosh (Real.sqrt (1 + 4 / Real.sinh (ε₀ / 2) ^ 2)) ∧
      ∀ ℓ₁ ℓ₂ ℓ₃ : ℝ, 0 < ℓ₁ → ℓ₁ ≤ ε₀ →
        2 * Real.arcosh (Real.sqrt (1 + 4 / Real.sinh (ε₀ / 2) ^ 2)) ≤
          pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃ :=
  ⟨mul_pos two_pos (arcosh_sqrt_one_add_four_div_sinh_sq_pos (half_pos hε₀).ne'),
    fun _ ℓ₂ ℓ₃ hℓ₁ hle ↦ collar_lower_bound_pantsReturnArcLength hℓ₁ hle ℓ₂ ℓ₃⟩

private lemma tendsto_sinh_atTop : Filter.Tendsto Real.sinh Filter.atTop Filter.atTop := by
  have hmono : ∀ᶠ x : ℝ in Filter.atTop, (Real.exp x - 1) / 2 ≤ Real.sinh x := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.sinh_eq]
    have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hlim : Filter.Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / 2) Filter.atTop Filter.atTop := by
    simpa [sub_eq_add_neg] using
      (Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ)
        Real.tendsto_exp_atTop).atTop_div_const two_pos
  exact Filter.tendsto_atTop_mono' Filter.atTop hmono hlim

/-- **Asymptotic decay of the hexagon altitude**: for fixed `a₂, a₃ : ℝ`,
`hexagonAltitude a₁ a₂ a₃ → 0` as `a₁ → +∞`. -/
theorem tendsto_hexagonAltitude_zero (a₂ a₃ : ℝ) :
    Filter.Tendsto (fun a₁ : ℝ ↦ hexagonAltitude a₁ a₂ a₃) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun a₁ : ℝ ↦ (Real.sinh a₁)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sinh_atTop
  have hinv_sq : Filter.Tendsto (fun a₁ : ℝ ↦ ((Real.sinh a₁)⁻¹) ^ 2) Filter.atTop (nhds 0) := by
    simpa using hinv.pow 2
  have hcosh_div :
      Filter.Tendsto (fun a₁ : ℝ ↦ Real.cosh a₁ / Real.sinh a₁ ^ 2) Filter.atTop (nhds 0) := by
    have hsum : Filter.Tendsto
        (fun a₁ : ℝ ↦ (Real.sinh a₁)⁻¹ + Real.exp (-a₁) * ((Real.sinh a₁)⁻¹) ^ 2)
        Filter.atTop (nhds 0) := by
      simpa using hinv.add (Real.tendsto_exp_neg_atTop_nhds_zero.mul hinv_sq)
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with a₁ ha₁
    have hs : Real.sinh a₁ ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
    have hcs := Real.cosh_sub_sinh a₁
    have hcosh : Real.cosh a₁ = Real.sinh a₁ + Real.exp (-a₁) := by linarith
    rw [hcosh]
    field_simp [hs]
  let g : ℝ → ℝ := fun a₁ ↦
    1 + (Real.cosh a₂ ^ 2 + Real.cosh a₃ ^ 2) * ((Real.sinh a₁)⁻¹) ^ 2 +
      (2 * Real.cosh a₂ * Real.cosh a₃) * (Real.cosh a₁ / Real.sinh a₁ ^ 2)
  have hg : Filter.Tendsto g Filter.atTop (nhds 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := Real.cosh a₂ ^ 2 + Real.cosh a₃ ^ 2)).mul hinv_sq)).add
      ((tendsto_const_nhds (x := 2 * Real.cosh a₂ * Real.cosh a₃)).mul hcosh_div)
    simpa [g] using h1
  have hsqrt : Filter.Tendsto
      (fun a₁ : ℝ ↦ Real.sqrt (-Matrix.det (hexagonGram a₁ a₂ a₃)) / |Real.sinh a₁|)
      Filter.atTop (nhds 1) := by
    have hgsqrt : Filter.Tendsto (fun a₁ : ℝ ↦ Real.sqrt (g a₁)) Filter.atTop (nhds 1) := by
      simpa using hg.sqrt
    refine hgsqrt.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with a₁ ha₁
    have hs_pos : 0 < Real.sinh a₁ := Real.sinh_pos_iff.mpr (by linarith)
    have hdet_nn : 0 ≤ -Matrix.det (hexagonGram a₁ a₂ a₃) :=
      by linarith [det_hexagonGram_neg a₁ a₂ a₃]
    have hg_eq : g a₁ = -Matrix.det (hexagonGram a₁ a₂ a₃) / Real.sinh a₁ ^ 2 := by
      dsimp only [g]
      rw [neg_det_hexagonGram_eq]
      field_simp [hs_pos.ne']
      ring
    rw [hg_eq, Real.sqrt_div hdet_nn, Real.sqrt_sq hs_pos.le, abs_of_pos hs_pos]
  have hc : ContinuousWithinAt Real.arcosh (Set.Ici 1) 1 :=
    Real.continuousOn_arcosh 1 (Set.mem_Ici.mpr le_rfl)
  have hev : ∀ᶠ a₁ : ℝ in Filter.atTop,
      Real.sqrt (-Matrix.det (hexagonGram a₁ a₂ a₃)) / |Real.sinh a₁| ∈ Set.Ici 1 := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with a₁ ha₁
    exact Set.mem_Ici.mpr
      (one_lt_sqrt_neg_det_hexagonGram_div_abs_sinh (by linarith) a₂ a₃).le
  have har := hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsqrt hev)
  rw [Real.arcosh_zero] at har
  exact har.congr (fun a₁ ↦ (hexagonAltitude_def a₁ a₂ a₃).symm)

/-- **Asymptotic decay of the return orthogeodesic arc length**: for fixed `ℓ₂, ℓ₃ : ℝ`,
`pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃ → 0` as `ℓ₁ → +∞`. -/
theorem tendsto_pantsReturnArcLength_zero (ℓ₂ ℓ₃ : ℝ) :
    Filter.Tendsto (fun ℓ₁ : ℝ ↦ pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃) Filter.atTop (nhds 0) := by
  have hhalf : Filter.Tendsto (fun ℓ₁ : ℝ ↦ ℓ₁ / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_div_const two_pos
  have hcomp := (tendsto_hexagonAltitude_zero (ℓ₂ / 2) (ℓ₃ / 2)).comp hhalf
  simpa [pantsReturnArcLength_def] using hcomp.const_mul 2

end CollarAndAsymptotics

/-! ### Concrete `[Nontrivial]` positivity and strict collar witnesses -/

section Witnesses

/-- Concrete positivity witness for `hexagonAltitude` at `(1, 1, 1)`. -/
theorem hexagonAltitude_one_one_one_pos : 0 < hexagonAltitude 1 1 1 :=
  hexagonAltitude_pos one_ne_zero 1 1

/-- Concrete positivity witness for `pantsReturnArcLength` at `(2, 2, 2)`. -/
theorem pantsReturnArcLength_two_two_two_pos : 0 < pantsReturnArcLength 2 2 2 :=
  pantsReturnArcLength_pos two_pos 2 2

/-- Strict collar bound witness on the symmetric pair of pants with cuff lengths `(2, 2, 2)` and
collar threshold `ε₀ = 2`. -/
theorem collar_strict_witness_two_two_two :
    0 < 2 * Real.arcosh (Real.sqrt (1 + 4 / Real.sinh 1 ^ 2)) ∧
      2 * Real.arcosh (Real.sqrt (1 + 4 / Real.sinh 1 ^ 2)) < pantsReturnArcLength 2 2 2 := by
  have hpos : 0 < 2 * Real.arcosh (Real.sqrt (1 + 4 / Real.sinh 1 ^ 2)) := by
    have h := (forall_collar_lower_bound_pantsReturnArcLength (two_pos : (0 : ℝ) < 2)).1
    simpa using h
  have hcosh1 : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  have hs1 : 0 < Real.sinh 1 ^ 2 := sq_pos_of_ne_zero (Real.sinh_ne_zero.mpr one_ne_zero)
  have hnum_gt : 4 < Real.cosh 1 ^ 2 + Real.cosh 1 ^ 2 +
      2 * Real.cosh 1 * Real.cosh 1 * Real.cosh 1 := by
    have h12 : 1 < Real.cosh 1 * Real.cosh 1 := by nlinarith
    nlinarith
  have hrad_lt : 1 + 4 / Real.sinh 1 ^ 2 < -Matrix.det (hexagonGram 1 1 1) / Real.sinh 1 ^ 2 := by
    have hdiv_lt : 4 / Real.sinh 1 ^ 2 <
        (Real.cosh 1 ^ 2 + Real.cosh 1 ^ 2 +
          2 * Real.cosh 1 * Real.cosh 1 * Real.cosh 1) / Real.sinh 1 ^ 2 :=
      div_lt_div_of_pos_right hnum_gt hs1
    rw [neg_det_hexagonGram_eq, add_div, div_self hs1.ne']
    linarith
  have hsqrt_lt : Real.sqrt (1 + 4 / Real.sinh 1 ^ 2) <
      Real.sqrt (-Matrix.det (hexagonGram 1 1 1)) / |Real.sinh 1| := by
    have h1 := Real.sqrt_lt_sqrt (by positivity) hrad_lt
    rwa [Real.sqrt_div (by linarith [det_hexagonGram_neg 1 1 1]), Real.sqrt_sq_eq_abs] at h1
  have har_lt : Real.arcosh (Real.sqrt (1 + 4 / Real.sinh 1 ^ 2)) < hexagonAltitude 1 1 1 := by
    have hc_pos : 0 < Real.sqrt (1 + 4 / Real.sinh 1 ^ 2) := by positivity
    have hr_pos : 0 < Real.sqrt (-Matrix.det (hexagonGram 1 1 1)) / |Real.sinh 1| :=
      zero_lt_one.trans (one_lt_sqrt_neg_det_hexagonGram_div_abs_sinh one_ne_zero 1 1)
    rw [hexagonAltitude_def]
    exact (Real.arcosh_lt_arcosh hc_pos hr_pos).mpr hsqrt_lt
  refine ⟨hpos, ?_⟩
  rw [pantsReturnArcLength_def]
  norm_num
  linarith

end Witnesses

end TauCeti.Hyperboloid
