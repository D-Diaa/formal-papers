module

public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Two-Factor Product Marchenko–Pastur Edges, Cardano Radical, and Density

For aspect ratio `γ > 0` and variance scale `σ² > 0`, the two-factor product Marchenko–Pastur
(Fuss–Catalan) law on `[0, ∞)` has squared-domain bulk edges `α(γ, σ²)`
(`PaperLib.ProbabilityTheory.productMPSqLowerEdge`) and `β(γ, σ²)`
(`PaperLib.ProbabilityTheory.productMPSqUpperEdge`), singular-value bulk edges
`a(γ, σ²) = √(max 0 α(γ, σ²))` (`PaperLib.ProbabilityTheory.productMPLowerEdge`) and
`b(γ, σ²) = √(β(γ, σ²))` (`PaperLib.ProbabilityTheory.productMPUpperEdge`), Cardano auxiliary
quantities `U`, `V`, and denominator `κ` (`PaperLib.ProbabilityTheory.productMPCardanoU`,
`PaperLib.ProbabilityTheory.productMPCardanoV`,
`PaperLib.ProbabilityTheory.productMPCardanoKappa`), and explicit densities `g_{γ, σ²}`
(`PaperLib.ProbabilityTheory.productMarchenkoPasturDensity`) and
`f_{γ, σ²}^{\mathrm{sq}}` (`PaperLib.ProbabilityTheory.productMPSqDensity`). All results are
proved under standard Lean axioms.

## Main declarations

- `productMPSqLowerEdge`, `productMPSqUpperEdge`, `productMPSqLowerEdge_one`,
  `productMPSqUpperEdge_one`, `productMPSqLowerEdge_add_upperEdge`,
  `productMPSqLowerEdge_mul_upperEdge`, `productMPSqLowerEdge_lt_upperEdge`,
  `productMPSqUpperEdge_pos`, `productMPSqLowerEdge_pos_iff`, `productMPSqLowerEdge_eq_zero_iff`,
  `productMPSqLowerEdge_nonpos_iff`: squared-domain edges, Vieta laws, and trichotomy at `1`.
- `productMPLowerEdge`, `productMPUpperEdge`, `productMPLowerEdge_nonneg`,
  `productMPLowerEdge_pos_iff`, `productMPUpperEdge_pos`, `productMPUpperEdge_sq`,
  `productMPLowerEdge_sq_of_lt_one`, `productMPLowerEdge_sq`, `productMPLowerEdge_lt_upperEdge`,
  `strictMonoOn_productMPUpperEdge`: singular-value edges, squaring identities, and monotonicity.
- `productMPCardanoU`, `productMPCardanoV`, `productMPCardanoKappa`,
  `productMPCardanoV_sq_sub_U_sq`, `productMPCardanoKappa_nonneg`,
  `productMPCardanoKappa_pos_of_pos`, `productMPCardanoV_one_zero`,
  `productMPCardanoKappa_one_zero`, `continuousOn_productMPCardanoKappa`: Cardano denominator,
  cubic identity, and continuity.
- `productMarchenkoPasturDensity`, `productMPSqDensity`, `productMarchenkoPasturDensity_nonneg`,
  `productMarchenkoPasturDensity_eq_zero_of_le_zero`, `productMarchenkoPasturDensity_pos_iff`,
  `productMarchenkoPasturDensity_eq_cardano_diff`,
  `productMarchenkoPasturDensity_eq_cardano_diff_explicit`, `productMarchenkoPasturDensity_scale`,
  `productMarchenkoPasturDensity_eq_two_mul_sqDensity`,
  `continuousOn_productMarchenkoPasturDensity_Ioi`, `measurable_productMarchenkoPasturDensity`,
  `measurable_productMPSqDensity`, `tsupport_productMarchenkoPasturDensity`: explicit densities,
  Cardano difference form, scaling, regularity, and topological support `[a(γ, σ²), b(γ, σ²)]`.
-/

public section

open Set

namespace PaperLib.ProbabilityTheory

private lemma signedCbrt_sq (x : ℝ) : Real.signedCbrt x ^ 2 = |x| ^ ((2 : ℝ) / 3) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [Real.signedCbrt_of_nonneg hx, abs_of_nonneg hx, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  · have hnx : 0 ≤ -x := by linarith
    rw [Real.signedCbrt_of_neg hx, neg_sq, abs_of_neg hx, ← Real.rpow_natCast, ← Real.rpow_mul hnx]
    norm_num

/-! ### Squared-domain bulk edges -/

section SquaredEdges

/-- Squared-domain lower bulk edge
`α(γ, σ²) = ((8 + 20 γ - γ²) - √(γ (γ + 8)³)) / 8 · (σ²)²` of the two-factor product
Marchenko–Pastur distribution. -/
noncomputable def productMPSqLowerEdge (γ σSq : ℝ) : ℝ :=
  ((8 + 20 * γ - γ ^ 2) - Real.sqrt (γ * (γ + 8) ^ 3)) / 8 * σSq ^ 2

/-- Definitional formula for `productMPSqLowerEdge`. -/
theorem productMPSqLowerEdge_def (γ σSq : ℝ) :
    productMPSqLowerEdge γ σSq =
      ((8 + 20 * γ - γ ^ 2) - Real.sqrt (γ * (γ + 8) ^ 3)) / 8 * σSq ^ 2 := (rfl)

/-- Squared-domain upper bulk edge
`β(γ, σ²) = ((8 + 20 γ - γ²) + √(γ (γ + 8)³)) / 8 · (σ²)²` of the two-factor product
Marchenko–Pastur distribution. -/
noncomputable def productMPSqUpperEdge (γ σSq : ℝ) : ℝ :=
  ((8 + 20 * γ - γ ^ 2) + Real.sqrt (γ * (γ + 8) ^ 3)) / 8 * σSq ^ 2

/-- Definitional formula for `productMPSqUpperEdge`. -/
theorem productMPSqUpperEdge_def (γ σSq : ℝ) :
    productMPSqUpperEdge γ σSq =
      ((8 + 20 * γ - γ ^ 2) + Real.sqrt (γ * (γ + 8) ^ 3)) / 8 * σSq ^ 2 := (rfl)

/-- At `γ = 0`, the squared-domain lower edge equals `(σ²)²`. -/
@[simp, grind =] theorem productMPSqLowerEdge_zero_left (σSq : ℝ) :
    productMPSqLowerEdge 0 σSq = σSq ^ 2 := by simp [productMPSqLowerEdge_def]

/-- At `γ = 0`, the squared-domain upper edge equals `(σ²)²`. -/
@[simp, grind =] theorem productMPSqUpperEdge_zero_left (σSq : ℝ) :
    productMPSqUpperEdge 0 σSq = σSq ^ 2 := by simp [productMPSqUpperEdge_def]

/-- At zero variance scale `σSq = 0`, the squared-domain lower edge vanishes. -/
@[simp, grind =] theorem productMPSqLowerEdge_zero_right (γ : ℝ) :
    productMPSqLowerEdge γ 0 = 0 := by simp [productMPSqLowerEdge_def]

/-- At zero variance scale `σSq = 0`, the squared-domain upper edge vanishes. -/
@[simp, grind =] theorem productMPSqUpperEdge_zero_right (γ : ℝ) :
    productMPSqUpperEdge γ 0 = 0 := by simp [productMPSqUpperEdge_def]

/-- Scaling of `productMPSqLowerEdge` in the variance parameter `σSq`. -/
theorem productMPSqLowerEdge_eq_mul_sq (γ σSq : ℝ) :
    productMPSqLowerEdge γ σSq = σSq ^ 2 * productMPSqLowerEdge γ 1 := by
  rw [productMPSqLowerEdge_def, productMPSqLowerEdge_def]; ring

/-- Scaling of `productMPSqUpperEdge` in the variance parameter `σSq`. -/
theorem productMPSqUpperEdge_eq_mul_sq (γ σSq : ℝ) :
    productMPSqUpperEdge γ σSq = σSq ^ 2 * productMPSqUpperEdge γ 1 := by
  rw [productMPSqUpperEdge_def, productMPSqUpperEdge_def]; ring

private lemma sqrt_one_disc : Real.sqrt ((1 : ℝ) * (1 + 8) ^ 3) = 27 := by
  rw [show (1 : ℝ) * (1 + 8) ^ 3 = 27 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- At `γ = 1`, the squared-domain lower edge vanishes. -/
theorem productMPSqLowerEdge_one (σSq : ℝ) :
    productMPSqLowerEdge 1 σSq = 0 := by
  rw [productMPSqLowerEdge_def, sqrt_one_disc]; ring

/-- At `γ = 1`, the squared-domain upper edge equals the Fuss–Catalan edge `27 / 4 · (σ²)²`. -/
theorem productMPSqUpperEdge_one (σSq : ℝ) :
    productMPSqUpperEdge 1 σSq = 27 / 4 * σSq ^ 2 := by
  rw [productMPSqUpperEdge_def, sqrt_one_disc]; ring

/-- Vieta sum identity `α(γ, σ²) + β(γ, σ²) = (8 + 20 γ - γ²) / 4 · (σ²)²`. -/
theorem productMPSqLowerEdge_add_upperEdge (γ σSq : ℝ) :
    productMPSqLowerEdge γ σSq + productMPSqUpperEdge γ σSq =
      (8 + 20 * γ - γ ^ 2) / 4 * σSq ^ 2 := by
  rw [productMPSqLowerEdge_def, productMPSqUpperEdge_def]; ring

/-- Difference of the squared-domain bulk edges
`β(γ, σ²) - α(γ, σ²) = √(γ (γ + 8)³) / 4 · (σ²)²`. -/
theorem productMPSqUpperEdge_sub_lowerEdge (γ σSq : ℝ) :
    productMPSqUpperEdge γ σSq - productMPSqLowerEdge γ σSq =
      Real.sqrt (γ * (γ + 8) ^ 3) / 4 * σSq ^ 2 := by
  rw [productMPSqUpperEdge_def, productMPSqLowerEdge_def]; ring

/-- Vieta product identity `α(γ, σ²) β(γ, σ²) = (1 - γ)³ (σ²)⁴` for `0 ≤ γ`. -/
theorem productMPSqLowerEdge_mul_upperEdge {γ : ℝ} (hγ : 0 ≤ γ) (σSq : ℝ) :
    productMPSqLowerEdge γ σSq * productMPSqUpperEdge γ σSq = (1 - γ) ^ 3 * σSq ^ 4 := by
  rw [productMPSqLowerEdge_def, productMPSqUpperEdge_def]
  have hsq : Real.sqrt (γ * (γ + 8) ^ 3) ^ 2 = γ * (γ + 8) ^ 3 := Real.sq_sqrt (by positivity)
  linear_combination -(σSq ^ 4 / 64) * hsq

/-- The squared-domain lower edge never exceeds the upper edge. -/
theorem productMPSqLowerEdge_le_upperEdge (γ σSq : ℝ) :
    productMPSqLowerEdge γ σSq ≤ productMPSqUpperEdge γ σSq := by
  have h : 0 ≤ productMPSqUpperEdge γ σSq - productMPSqLowerEdge γ σSq := by
    rw [productMPSqUpperEdge_sub_lowerEdge]; positivity
  linarith

/-- For `0 < γ` and `0 < σSq`, the squared-domain lower edge is strictly below the upper edge. -/
theorem productMPSqLowerEdge_lt_upperEdge {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    productMPSqLowerEdge γ σSq < productMPSqUpperEdge γ σSq := by
  have h : 0 < productMPSqUpperEdge γ σSq - productMPSqLowerEdge γ σSq := by
    rw [productMPSqUpperEdge_sub_lowerEdge]
    exact mul_pos (div_pos (Real.sqrt_pos.mpr (by positivity)) (by norm_num)) (sq_pos_of_pos hσ)
  linarith

/-- For `0 < γ` and `0 < σSq`, the squared-domain upper bulk edge is strictly positive. -/
theorem productMPSqUpperEdge_pos {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    0 < productMPSqUpperEdge γ σSq := by
  rw [productMPSqUpperEdge_def]
  have hrad : 0 < γ * (γ + 8) ^ 3 := by positivity
  have hsqrt : 0 < Real.sqrt (γ * (γ + 8) ^ 3) := Real.sqrt_pos.mpr hrad
  have hnum : 0 < (8 + 20 * γ - γ ^ 2) + Real.sqrt (γ * (γ + 8) ^ 3) := by
    rcases le_or_gt 0 (8 + 20 * γ - γ ^ 2) with hpos | hneg
    · linarith
    · have h1 : 1 - γ < 0 := by nlinarith
      have hcube : (1 - γ) ^ 3 < 0 := by nlinarith [h1, sq_nonneg (1 - γ)]
      have hsq_lt : (-(8 + 20 * γ - γ ^ 2)) ^ 2 < Real.sqrt (γ * (γ + 8) ^ 3) ^ 2 := by
        rw [Real.sq_sqrt hrad.le]; nlinarith
      nlinarith
  exact mul_pos (by linarith) (sq_pos_of_pos hσ)

/-- For `0 < γ` and `0 < σSq`, `α(γ, σ²) > 0` if and only if `γ < 1`. -/
theorem productMPSqLowerEdge_pos_iff {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    0 < productMPSqLowerEdge γ σSq ↔ γ < 1 := by
  have hβ := productMPSqUpperEdge_pos hγ hσ
  have hmul := productMPSqLowerEdge_mul_upperEdge hγ.le σSq
  have hσ4 : 0 < σSq ^ 4 := pow_pos hσ 4
  constructor
  · intro hα
    have hcube : 0 < (1 - γ) ^ 3 :=
      (mul_pos_iff_of_pos_right hσ4).mp (hmul ▸ mul_pos hα hβ)
    by_contra hge
    push Not at hge
    nlinarith [sq_nonneg (1 - γ)]
  · intro hlt
    exact (mul_pos_iff_of_pos_right hβ).mp (hmul.symm ▸ mul_pos (pow_pos (by linarith) 3) hσ4)

/-- For `0 < γ` and `0 < σSq`, `α(γ, σ²) = 0` if and only if `γ = 1`. -/
theorem productMPSqLowerEdge_eq_zero_iff {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    productMPSqLowerEdge γ σSq = 0 ↔ γ = 1 := by
  have hmul := productMPSqLowerEdge_mul_upperEdge hγ.le σSq
  have hσ4 : σSq ^ 4 ≠ 0 := (pow_pos hσ 4).ne'
  constructor
  · intro hα
    have h1 : 1 - γ = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (by rw [← hmul, hα, zero_mul])).resolve_right hσ4)
    linarith
  · rintro rfl; exact productMPSqLowerEdge_one σSq

/-- For `0 < γ` and `0 < σSq`, `α(γ, σ²) ≤ 0` if and only if `1 ≤ γ`. -/
theorem productMPSqLowerEdge_nonpos_iff {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    productMPSqLowerEdge γ σSq ≤ 0 ↔ 1 ≤ γ := by
  rw [← not_lt, productMPSqLowerEdge_pos_iff hγ hσ, not_lt]

end SquaredEdges

/-! ### Singular-value bulk edges -/

section SingularEdges

/-- Singular-value lower bulk edge
`a(γ, σ²) = σ² √((2 + γ - √(γ (γ + 8))) / 2) ((4 - γ - √(γ (γ + 8))) / 4)` for `γ < 1`, and
`0` for `1 ≤ γ`. -/
noncomputable def productMPLowerEdge (γ σSq : ℝ) : ℝ :=
  if γ < 1 then
    σSq * Real.sqrt ((2 + γ - Real.sqrt (γ * (γ + 8))) / 2) *
      ((4 - γ - Real.sqrt (γ * (γ + 8))) / 4)
  else 0

/-- Definitional formula for `productMPLowerEdge`. -/
theorem productMPLowerEdge_def (γ σSq : ℝ) :
    productMPLowerEdge γ σSq =
      if γ < 1 then
        σSq * Real.sqrt ((2 + γ - Real.sqrt (γ * (γ + 8))) / 2) *
          ((4 - γ - Real.sqrt (γ * (γ + 8))) / 4)
      else 0 := (rfl)

/-- Singular-value upper bulk edge
`b(γ, σ²) = σ² √((2 + γ + √(γ (γ + 8))) / 2) ((4 - γ + √(γ (γ + 8))) / 4)`. -/
noncomputable def productMPUpperEdge (γ σSq : ℝ) : ℝ :=
  σSq * Real.sqrt ((2 + γ + Real.sqrt (γ * (γ + 8))) / 2) *
    ((4 - γ + Real.sqrt (γ * (γ + 8))) / 4)

/-- Definitional formula for `productMPUpperEdge`. -/
theorem productMPUpperEdge_def (γ σSq : ℝ) :
    productMPUpperEdge γ σSq =
      σSq * Real.sqrt ((2 + γ + Real.sqrt (γ * (γ + 8))) / 2) *
        ((4 - γ + Real.sqrt (γ * (γ + 8))) / 4) := (rfl)

/-- At `γ = 0`, the singular-value lower edge equals `σ²`. -/
@[simp, grind =] theorem productMPLowerEdge_zero_left (σSq : ℝ) :
    productMPLowerEdge 0 σSq = σSq := by simp [productMPLowerEdge_def]

/-- At `γ = 0`, the singular-value upper edge equals `σ²`. -/
@[simp, grind =] theorem productMPUpperEdge_zero_left (σSq : ℝ) :
    productMPUpperEdge 0 σSq = σSq := by simp [productMPUpperEdge_def]

/-- At zero variance scale `σSq = 0`, the singular-value lower edge vanishes. -/
@[simp, grind =] theorem productMPLowerEdge_zero_right (γ : ℝ) :
    productMPLowerEdge γ 0 = 0 := by simp [productMPLowerEdge_def]

/-- At zero variance scale `σSq = 0`, the singular-value upper edge vanishes. -/
@[simp, grind =] theorem productMPUpperEdge_zero_right (γ : ℝ) :
    productMPUpperEdge γ 0 = 0 := by simp [productMPUpperEdge_def]

/-- Scaling of `productMPLowerEdge` in the variance parameter `σSq`. -/
theorem productMPLowerEdge_eq_mul (γ σSq : ℝ) :
    productMPLowerEdge γ σSq = σSq * productMPLowerEdge γ 1 := by
  rw [productMPLowerEdge_def, productMPLowerEdge_def]; split_ifs <;> ring

/-- Scaling of `productMPUpperEdge` in the variance parameter `σSq`. -/
theorem productMPUpperEdge_eq_mul (γ σSq : ℝ) :
    productMPUpperEdge γ σSq = σSq * productMPUpperEdge γ 1 := by
  rw [productMPUpperEdge_def, productMPUpperEdge_def]; ring

/-- For `1 ≤ γ`, the singular-value lower bulk edge vanishes. -/
theorem productMPLowerEdge_eq_zero_of_ge {γ : ℝ} (hγ : 1 ≤ γ) (σSq : ℝ) :
    productMPLowerEdge γ σSq = 0 := by
  rw [productMPLowerEdge_def, ite_eq_right (not_lt.mpr hγ)]

private lemma sqrt_mul_add_eight_lt_two_add {γ : ℝ} (hγ : 0 ≤ γ) (hlt : γ < 1) :
    Real.sqrt (γ * (γ + 8)) < 2 + γ :=
  (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)

private lemma sqrt_mul_add_eight_lt_four_sub {γ : ℝ} (hlt : γ < 1) :
    Real.sqrt (γ * (γ + 8)) < 4 - γ :=
  (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)

private lemma le_sqrt_mul_add_eight {γ : ℝ} (hγ : 0 ≤ γ) :
    γ ≤ Real.sqrt (γ * (γ + 8)) :=
  calc γ = Real.sqrt (γ ^ 2) := (Real.sqrt_sq hγ).symm
    _ ≤ Real.sqrt (γ * (γ + 8)) := Real.sqrt_le_sqrt (by nlinarith)

private lemma mul_sqrt_mul_add_eight_eq {γ : ℝ} (hγ : 0 ≤ γ) :
    (γ + 8) * Real.sqrt (γ * (γ + 8)) = Real.sqrt (γ * (γ + 8) ^ 3) :=
  calc (γ + 8) * Real.sqrt (γ * (γ + 8))
      = Real.sqrt ((γ + 8) ^ 2) * Real.sqrt (γ * (γ + 8)) := by rw [Real.sqrt_sq (by linarith)]
    _ = Real.sqrt ((γ + 8) ^ 2 * (γ * (γ + 8))) := (Real.sqrt_mul (sq_nonneg _) _).symm
    _ = Real.sqrt (γ * (γ + 8) ^ 3) := by congr 1; ring

/-- For `0 ≤ σSq`, the singular-value lower bulk edge `a(γ, σ²)` is nonnegative. -/
theorem productMPLowerEdge_nonneg (γ : ℝ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    0 ≤ productMPLowerEdge γ σSq := by
  rw [productMPLowerEdge_def]
  split_ifs with hlt
  · have hf : 0 < (4 - γ - Real.sqrt (γ * (γ + 8))) / 4 := by
      linarith [sqrt_mul_add_eight_lt_four_sub hlt]
    exact mul_nonneg (mul_nonneg hσ (Real.sqrt_nonneg _)) hf.le
  · exact le_rfl

/-- For `0 < γ` and `0 < σSq`, `0 < a(γ, σ²)` if and only if `γ < 1`. -/
theorem productMPLowerEdge_pos_iff {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    0 < productMPLowerEdge γ σSq ↔ γ < 1 := by
  rw [productMPLowerEdge_def]
  split_ifs with hlt
  · simp only [hlt, iff_true]
    have hrad : 0 < (2 + γ - Real.sqrt (γ * (γ + 8))) / 2 := by
      linarith [sqrt_mul_add_eight_lt_two_add hγ.le hlt]
    have hf : 0 < (4 - γ - Real.sqrt (γ * (γ + 8))) / 4 := by
      linarith [sqrt_mul_add_eight_lt_four_sub hlt]
    exact mul_pos (mul_pos hσ (Real.sqrt_pos.mpr hrad)) hf
  · exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h hlt⟩

/-- For `0 ≤ γ` and `0 < σSq`, the singular-value upper bulk edge is strictly positive. -/
theorem productMPUpperEdge_pos {γ σSq : ℝ} (hγ : 0 ≤ γ) (hσ : 0 < σSq) :
    0 < productMPUpperEdge γ σSq := by
  rw [productMPUpperEdge_def]
  have hrad : 0 < (2 + γ + Real.sqrt (γ * (γ + 8))) / 2 := by
    linarith [Real.sqrt_nonneg (γ * (γ + 8))]
  have hf : 0 < (4 - γ + Real.sqrt (γ * (γ + 8))) / 4 := by
    linarith [le_sqrt_mul_add_eight hγ]
  exact mul_pos (mul_pos hσ (Real.sqrt_pos.mpr hrad)) hf

/-- Squaring identity `(b(γ, σ²))² = β(γ, σ²)` for `0 ≤ γ`. -/
theorem productMPUpperEdge_sq {γ : ℝ} (hγ : 0 ≤ γ) (σSq : ℝ) :
    productMPUpperEdge γ σSq ^ 2 = productMPSqUpperEdge γ σSq := by
  rw [productMPUpperEdge_def, productMPSqUpperEdge_def]
  set r := Real.sqrt (γ * (γ + 8))
  have hr2 : r ^ 2 = γ * (γ + 8) := Real.sq_sqrt (by positivity)
  have hrad : 0 ≤ (2 + γ + r) / 2 := by linarith [Real.sqrt_nonneg (γ * (γ + 8))]
  calc (σSq * Real.sqrt ((2 + γ + r) / 2) * ((4 - γ + r) / 4)) ^ 2
      = σSq ^ 2 * Real.sqrt ((2 + γ + r) / 2) ^ 2 * ((4 - γ + r) / 4) ^ 2 := by ring
    _ = σSq ^ 2 * ((2 + γ + r) / 2) * ((4 - γ + r) / 4) ^ 2 := by rw [Real.sq_sqrt hrad]
    _ = ((8 + 20 * γ - γ ^ 2) + (γ + 8) * r) / 8 * σSq ^ 2 := by
        linear_combination σSq ^ 2 * ((r + 10 - γ) / 32) * hr2
    _ = ((8 + 20 * γ - γ ^ 2) + Real.sqrt (γ * (γ + 8) ^ 3)) / 8 * σSq ^ 2 := by
        rw [mul_sqrt_mul_add_eight_eq hγ]

/-- Squaring identity `(a(γ, σ²))² = α(γ, σ²)` in the positive-lower-edge regime `0 ≤ γ < 1`. -/
theorem productMPLowerEdge_sq_of_lt_one {γ : ℝ} (hγ : 0 ≤ γ) (hlt : γ < 1) (σSq : ℝ) :
    productMPLowerEdge γ σSq ^ 2 = productMPSqLowerEdge γ σSq := by
  rw [productMPLowerEdge_def, ite_eq_left hlt, productMPSqLowerEdge_def]
  set r := Real.sqrt (γ * (γ + 8))
  have hr2 : r ^ 2 = γ * (γ + 8) := Real.sq_sqrt (by positivity)
  have hrad : 0 ≤ (2 + γ - r) / 2 := by
    linarith [sqrt_mul_add_eight_lt_two_add hγ hlt]
  calc (σSq * Real.sqrt ((2 + γ - r) / 2) * ((4 - γ - r) / 4)) ^ 2
      = σSq ^ 2 * Real.sqrt ((2 + γ - r) / 2) ^ 2 * ((4 - γ - r) / 4) ^ 2 := by ring
    _ = σSq ^ 2 * ((2 + γ - r) / 2) * ((4 - γ - r) / 4) ^ 2 := by rw [Real.sq_sqrt hrad]
    _ = ((8 + 20 * γ - γ ^ 2) - (γ + 8) * r) / 8 * σSq ^ 2 := by
        linear_combination σSq ^ 2 * ((10 - γ - r) / 32) * hr2
    _ = ((8 + 20 * γ - γ ^ 2) - Real.sqrt (γ * (γ + 8) ^ 3)) / 8 * σSq ^ 2 := by
        rw [mul_sqrt_mul_add_eight_eq hγ]

/-- Universal squaring identity `(a(γ, σ²))² = max 0 α(γ, σ²)` for `0 ≤ γ`. -/
theorem productMPLowerEdge_sq {γ : ℝ} (hγ : 0 ≤ γ) (σSq : ℝ) :
    productMPLowerEdge γ σSq ^ 2 = max 0 (productMPSqLowerEdge γ σSq) := by
  rcases lt_or_ge γ 1 with hlt | hge
  · rw [productMPLowerEdge_sq_of_lt_one hγ hlt σSq]
    exact (max_eq_right (productMPLowerEdge_sq_of_lt_one hγ hlt σSq ▸ sq_nonneg _)).symm
  · rw [productMPLowerEdge_eq_zero_of_ge hge σSq, sq, mul_zero]
    have hnp : productMPSqLowerEdge γ σSq ≤ 0 := by
      rw [productMPSqLowerEdge_eq_mul_sq]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        ((productMPSqLowerEdge_nonpos_iff (by linarith) zero_lt_one).mpr hge)
    exact (max_eq_left hnp).symm

/-- For `0 < γ` and `0 < σSq`, the singular-value lower edge is strictly below the upper edge. -/
theorem productMPLowerEdge_lt_upperEdge {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    productMPLowerEdge γ σSq < productMPUpperEdge γ σSq := by
  have hb_pos := productMPUpperEdge_pos hγ.le hσ
  rcases lt_or_ge γ 1 with hlt | hge
  · have hsq : productMPLowerEdge γ σSq ^ 2 < productMPUpperEdge γ σSq ^ 2 := by
      rw [productMPLowerEdge_sq_of_lt_one hγ.le hlt σSq, productMPUpperEdge_sq hγ.le σSq]
      exact productMPSqLowerEdge_lt_upperEdge hγ hσ
    nlinarith [productMPLowerEdge_nonneg γ hσ.le]
  · rw [productMPLowerEdge_eq_zero_of_ge hge σSq]; exact hb_pos

private lemma sqrt_mul_add_eight_sub_strictMonoOn :
    StrictMonoOn (fun γ : ℝ ↦ Real.sqrt (γ * (γ + 8)) - γ) (Ici 0) := by
  intro γ₁ hγ₁ γ₂ _hγ₂ hlt
  dsimp only
  have hγ₁' : 0 ≤ γ₁ := hγ₁
  have hγ₂' : 0 < γ₂ := hγ₁'.trans_lt hlt
  rcases hγ₁'.eq_or_lt with rfl | hγ₁_pos
  · rw [show (0 : ℝ) * (0 + 8) = 0 by norm_num, Real.sqrt_zero, sub_zero]
    have hlt' : γ₂ < Real.sqrt (γ₂ * (γ₂ + 8)) :=
      calc γ₂ = Real.sqrt (γ₂ ^ 2) := (Real.sqrt_sq hγ₂'.le).symm
        _ < Real.sqrt (γ₂ * (γ₂ + 8)) := Real.sqrt_lt_sqrt (sq_nonneg γ₂) (by nlinarith)
    linarith
  · have hq : ∀ {γ : ℝ}, 0 < γ →
        Real.sqrt (γ * (γ + 8)) - γ = 8 / (Real.sqrt (γ * (γ + 8)) / γ + 1) := by
      intro γ hγ; set r := Real.sqrt (γ * (γ + 8))
      have hr2 : r ^ 2 = γ * (γ + 8) := Real.sq_sqrt (by positivity)
      rw [eq_div_iff (by positivity : r / γ + 1 ≠ 0)]
      field_simp [hγ.ne']; linear_combination hr2
    have hsq : ∀ {γ : ℝ}, 0 < γ → (Real.sqrt (γ * (γ + 8)) / γ) ^ 2 = 1 + 8 / γ := by
      intro γ hγ; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hγ.ne']
    have hratio_sq : (Real.sqrt (γ₂ * (γ₂ + 8)) / γ₂) ^ 2 <
        (Real.sqrt (γ₁ * (γ₁ + 8)) / γ₁) ^ 2 := by
      rw [hsq hγ₁_pos, hsq hγ₂']
      linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 8) hγ₁_pos hlt]
    have hratio : Real.sqrt (γ₂ * (γ₂ + 8)) / γ₂ < Real.sqrt (γ₁ * (γ₁ + 8)) / γ₁ := by
      have hp₁ : 0 < Real.sqrt (γ₁ * (γ₁ + 8)) / γ₁ := by positivity
      have hp₂ : 0 < Real.sqrt (γ₂ * (γ₂ + 8)) / γ₂ := by positivity
      nlinarith
    rw [hq hγ₁_pos, hq hγ₂']
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

/-- For `0 < σSq`, the singular-value upper edge `γ ↦ b(γ, σ²)` is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_productMPUpperEdge_Ici {σSq : ℝ} (hσ : 0 < σSq) :
    StrictMonoOn (fun γ : ℝ ↦ productMPUpperEdge γ σSq) (Ici 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  dsimp only
  rw [productMPUpperEdge_def, productMPUpperEdge_def]
  have hγ₁' : 0 ≤ γ₁ := hγ₁
  have hr_lt : Real.sqrt (γ₁ * (γ₁ + 8)) < Real.sqrt (γ₂ * (γ₂ + 8)) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have h1_pos : 0 < Real.sqrt ((2 + γ₁ + Real.sqrt (γ₁ * (γ₁ + 8))) / 2) :=
    Real.sqrt_pos.mpr (by linarith [Real.sqrt_nonneg (γ₁ * (γ₁ + 8))])
  have h1_lt : Real.sqrt ((2 + γ₁ + Real.sqrt (γ₁ * (γ₁ + 8))) / 2) <
      Real.sqrt ((2 + γ₂ + Real.sqrt (γ₂ * (γ₂ + 8))) / 2) :=
    Real.sqrt_lt_sqrt (by linarith [Real.sqrt_nonneg (γ₁ * (γ₁ + 8))]) (by linarith)
  have h2_pos : 0 < (4 - γ₁ + Real.sqrt (γ₁ * (γ₁ + 8))) / 4 := by
    linarith [le_sqrt_mul_add_eight hγ₁']
  have h2_lt : (4 - γ₁ + Real.sqrt (γ₁ * (γ₁ + 8))) / 4 <
      (4 - γ₂ + Real.sqrt (γ₂ * (γ₂ + 8))) / 4 := by
    linarith [sqrt_mul_add_eight_sub_strictMonoOn hγ₁ hγ₂ hlt]
  exact mul_lt_mul'' (mul_lt_mul_of_pos_left h1_lt hσ) h2_lt (mul_pos hσ h1_pos).le h2_pos.le

/-- For `0 < σSq`, the singular-value upper edge `γ ↦ b(γ, σ²)` is strictly increasing on
`(0, ∞)`. -/
theorem strictMonoOn_productMPUpperEdge {σSq : ℝ} (hσ : 0 < σSq) :
    StrictMonoOn (fun γ : ℝ ↦ productMPUpperEdge γ σSq) (Ioi 0) :=
  (strictMonoOn_productMPUpperEdge_Ici hσ).mono Ioi_subset_Ici_self

end SingularEdges

/-! ### Cardano auxiliary quantities and denominator `κ` -/

section CardanoDenominator

/-- Cardano radical auxiliary quantity `U(γ, σ², t) = t √((t² - α)(β - t²))`. -/
noncomputable def productMPCardanoU (γ σSq t : ℝ) : ℝ :=
  t * Real.sqrt ((t ^ 2 - productMPSqLowerEdge γ σSq) * (productMPSqUpperEdge γ σSq - t ^ 2))

/-- Definitional formula for `productMPCardanoU`. -/
theorem productMPCardanoU_def (γ σSq t : ℝ) :
    productMPCardanoU γ σSq t =
      t * Real.sqrt
        ((t ^ 2 - productMPSqLowerEdge γ σSq) * (productMPSqUpperEdge γ σSq - t ^ 2)) := (rfl)

/-- Cardano cubic auxiliary quantity
`V(γ, σ², t) = (9 (γ + 2) σ² t² + 2 (γ - 1)³ (σ²)³) / (6 √3)`. -/
noncomputable def productMPCardanoV (γ σSq t : ℝ) : ℝ :=
  (9 * (γ + 2) * σSq * t ^ 2 + 2 * (γ - 1) ^ 3 * σSq ^ 3) / (6 * Real.sqrt 3)

/-- Definitional formula for `productMPCardanoV`. -/
theorem productMPCardanoV_def (γ σSq t : ℝ) :
    productMPCardanoV γ σSq t =
      (9 * (γ + 2) * σSq * t ^ 2 + 2 * (γ - 1) ^ 3 * σSq ^ 3) / (6 * Real.sqrt 3) := (rfl)

/-- Cardano denominator
`κ(γ, σ², t) = |U + V|^(2/3) + |U - V|^(2/3) + (3 t² + (γ - 1)² (σ²)²) / 3`. -/
noncomputable def productMPCardanoKappa (γ σSq t : ℝ) : ℝ :=
  |productMPCardanoU γ σSq t + productMPCardanoV γ σSq t| ^ ((2 : ℝ) / 3) +
    |productMPCardanoU γ σSq t - productMPCardanoV γ σSq t| ^ ((2 : ℝ) / 3) +
    (3 * t ^ 2 + (γ - 1) ^ 2 * σSq ^ 2) / 3

/-- Definitional formula for `productMPCardanoKappa`. -/
theorem productMPCardanoKappa_def (γ σSq t : ℝ) :
    productMPCardanoKappa γ σSq t =
      |productMPCardanoU γ σSq t + productMPCardanoV γ σSq t| ^ ((2 : ℝ) / 3) +
        |productMPCardanoU γ σSq t - productMPCardanoV γ σSq t| ^ ((2 : ℝ) / 3) +
        (3 * t ^ 2 + (γ - 1) ^ 2 * σSq ^ 2) / 3 := (rfl)

/-- At `t = 0`, the Cardano radical invariant `productMPCardanoU` vanishes. -/
@[simp, grind =] theorem productMPCardanoU_zero (γ σSq : ℝ) :
    productMPCardanoU γ σSq 0 = 0 := by simp [productMPCardanoU_def]

/-- At `(γ, t) = (1, 0)`, the Cardano cubic invariant `productMPCardanoV` vanishes. -/
theorem productMPCardanoV_one_zero (σSq : ℝ) :
    productMPCardanoV 1 σSq 0 = 0 := by rw [productMPCardanoV_def]; ring

private lemma sq_sub_lower_mul_upper_sub_sq_scale (γ : ℝ) {σSq : ℝ} (hσ : σSq ≠ 0) (t : ℝ) :
    (t ^ 2 - productMPSqLowerEdge γ σSq) * (productMPSqUpperEdge γ σSq - t ^ 2) =
      σSq ^ 4 * (((t / σSq) ^ 2 - productMPSqLowerEdge γ 1) *
        (productMPSqUpperEdge γ 1 - (t / σSq) ^ 2)) := by
  rw [productMPSqLowerEdge_eq_mul_sq, productMPSqUpperEdge_eq_mul_sq]; field_simp [hσ]

/-- Scaling of `productMPCardanoU` in the variance parameter `σSq > 0`. -/
theorem productMPCardanoU_scale (γ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) (t : ℝ) :
    productMPCardanoU γ σSq t = σSq ^ 3 * productMPCardanoU γ 1 (t / σSq) := by
  rw [productMPCardanoU_def, productMPCardanoU_def,
    sq_sub_lower_mul_upper_sub_sq_scale γ hσ.ne' t, show σSq ^ 4 = (σSq ^ 2) ^ 2 by ring,
    Real.sqrt_mul (sq_nonneg (σSq ^ 2)), Real.sqrt_sq (sq_nonneg σSq)]
  field_simp [hσ.ne']

/-- Scaling of `productMPCardanoV` in the variance parameter `σSq ≠ 0`. -/
theorem productMPCardanoV_scale (γ : ℝ) {σSq : ℝ} (hσ : σSq ≠ 0) (t : ℝ) :
    productMPCardanoV γ σSq t = σSq ^ 3 * productMPCardanoV γ 1 (t / σSq) := by
  rw [productMPCardanoV_def, productMPCardanoV_def]; field_simp [hσ]

private lemma abs_mul_cube_rpow_two_thirds {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    |s ^ 3 * x| ^ ((2 : ℝ) / 3) = s ^ 2 * |x| ^ ((2 : ℝ) / 3) := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg hs 3), Real.mul_rpow (pow_nonneg hs 3) (abs_nonneg x),
    ← Real.rpow_natCast s 3, ← Real.rpow_mul hs]
  norm_num

/-- Scaling of `productMPCardanoKappa` in the variance parameter `σSq > 0`. -/
theorem productMPCardanoKappa_scale (γ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) (t : ℝ) :
    productMPCardanoKappa γ σSq t = σSq ^ 2 * productMPCardanoKappa γ 1 (t / σSq) := by
  rw [productMPCardanoKappa_def, productMPCardanoKappa_def,
    productMPCardanoU_scale γ hσ t, productMPCardanoV_scale γ hσ.ne' t, ← mul_add, ← mul_sub,
    abs_mul_cube_rpow_two_thirds hσ.le, abs_mul_cube_rpow_two_thirds hσ.le]
  have hlin : (3 * t ^ 2 + (γ - 1) ^ 2 * σSq ^ 2) / 3 =
      σSq ^ 2 * ((3 * (t / σSq) ^ 2 + (γ - 1) ^ 2 * 1 ^ 2) / 3) := by field_simp [hσ.ne']
  rw [hlin]; ring

/-- Fundamental Cardano algebraic identity `V² - U² = ((3 t² + (γ - 1)² (σ²)²) / 3)³` on
the squared bulk `α(γ, σ²) ≤ t² ≤ β(γ, σ²)` for `0 ≤ γ`. -/
theorem productMPCardanoV_sq_sub_U_sq {γ σSq t : ℝ} (hγ : 0 ≤ γ)
    (hlo : productMPSqLowerEdge γ σSq ≤ t ^ 2) (hhi : t ^ 2 ≤ productMPSqUpperEdge γ σSq) :
    productMPCardanoV γ σSq t ^ 2 - productMPCardanoU γ σSq t ^ 2 =
      ((3 * t ^ 2 + (γ - 1) ^ 2 * σSq ^ 2) / 3) ^ 3 := by
  rw [productMPCardanoV_def, productMPCardanoU_def]
  have hU2 : (t * Real.sqrt
        ((t ^ 2 - productMPSqLowerEdge γ σSq) * (productMPSqUpperEdge γ σSq - t ^ 2))) ^ 2 =
      t ^ 2 * (-t ^ 4 + (8 + 20 * γ - γ ^ 2) / 4 * σSq ^ 2 * t ^ 2 -
        (1 - γ) ^ 3 * σSq ^ 4) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi))]
    linear_combination t ^ 2 *
      (t ^ 2 * productMPSqLowerEdge_add_upperEdge γ σSq -
        productMPSqLowerEdge_mul_upperEdge hγ σSq)
  have hV2 : ((9 * (γ + 2) * σSq * t ^ 2 + 2 * (γ - 1) ^ 3 * σSq ^ 3) / (6 * Real.sqrt 3)) ^ 2 =
      (9 * (γ + 2) * σSq * t ^ 2 + 2 * (γ - 1) ^ 3 * σSq ^ 3) ^ 2 / 108 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  rw [hV2, hU2]; ring

/-- The Cardano denominator `productMPCardanoKappa` is everywhere nonnegative. -/
theorem productMPCardanoKappa_nonneg (γ σSq t : ℝ) : 0 ≤ productMPCardanoKappa γ σSq t := by
  rw [productMPCardanoKappa_def]; positivity

/-- For `0 < t`, the Cardano denominator `productMPCardanoKappa γ σSq t` is strictly positive. -/
theorem productMPCardanoKappa_pos_of_pos {γ σSq t : ℝ} (ht : 0 < t) :
    0 < productMPCardanoKappa γ σSq t := by
  rw [productMPCardanoKappa_def]
  exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

/-- Sharpness witness: at `(γ, t) = (1, 0)`, the Cardano denominator vanishes identically. -/
theorem productMPCardanoKappa_one_zero (σSq : ℝ) :
    productMPCardanoKappa 1 σSq 0 = 0 := by
  rw [productMPCardanoKappa_def, productMPCardanoU_zero, productMPCardanoV_one_zero]; norm_num

private lemma continuous_productMPRadical (γ σSq : ℝ) :
    Continuous (fun t : ℝ ↦
      Real.sqrt ((t ^ 2 - productMPSqLowerEdge γ σSq) * (productMPSqUpperEdge γ σSq - t ^ 2))) :=
  Real.continuous_sqrt.comp <|
    ((continuous_pow 2).sub continuous_const).mul (continuous_const.sub (continuous_pow 2))

/-- `t ↦ productMPCardanoKappa γ σSq t` is continuous on all of `ℝ`. -/
theorem continuous_productMPCardanoKappa (γ σSq : ℝ) :
    Continuous (productMPCardanoKappa γ σSq) := by
  have hU : Continuous (productMPCardanoU γ σSq) :=
    continuous_id.mul (continuous_productMPRadical γ σSq)
  have hV : Continuous (productMPCardanoV γ σSq) :=
    ((continuous_const.mul (continuous_pow 2)).add continuous_const).div_const _
  have h1 : Continuous (fun t : ℝ ↦
      |productMPCardanoU γ σSq t + productMPCardanoV γ σSq t| ^ ((2 : ℝ) / 3)) :=
    (continuous_abs.comp (hU.add hV)).rpow_const fun _ ↦ Or.inr (by norm_num)
  have h2 : Continuous (fun t : ℝ ↦
      |productMPCardanoU γ σSq t - productMPCardanoV γ σSq t| ^ ((2 : ℝ) / 3)) :=
    (continuous_abs.comp (hU.sub hV)).rpow_const fun _ ↦ Or.inr (by norm_num)
  have h3 : Continuous (fun t : ℝ ↦ (3 * t ^ 2 + (γ - 1) ^ 2 * σSq ^ 2) / 3) :=
    ((continuous_const.mul (continuous_pow 2)).add continuous_const).div_const 3
  exact (h1.add h2).add h3

/-- `t ↦ productMPCardanoKappa γ σSq t` is continuous on every subset `s ⊆ ℝ`. -/
theorem continuousOn_productMPCardanoKappa (γ σSq : ℝ) (s : Set ℝ) :
    ContinuousOn (productMPCardanoKappa γ σSq) s :=
  (continuous_productMPCardanoKappa γ σSq).continuousOn

end CardanoDenominator

/-! ### Explicit product Marchenko–Pastur densities -/

section Density

/-- Explicit probability density `g_{γ, σ²}(t)` of the absolutely continuous part of the
two-factor product Marchenko–Pastur (Fuss–Catalan) singular-value distribution on `ℝ`. -/
noncomputable def productMarchenkoPasturDensity (γ σSq t : ℝ) : ℝ :=
  if 0 < γ ∧ 0 < σSq ∧ 0 < t ∧
      productMPSqLowerEdge γ σSq ≤ t ^ 2 ∧ t ^ 2 ≤ productMPSqUpperEdge γ σSq then
    2 * Real.sqrt
        ((t ^ 2 - productMPSqLowerEdge γ σSq) * (productMPSqUpperEdge γ σSq - t ^ 2)) /
      (productMPCardanoKappa γ σSq t * Real.pi * γ * σSq)
  else 0

/-- Definitional formula for `productMarchenkoPasturDensity`. -/
theorem productMarchenkoPasturDensity_def (γ σSq t : ℝ) :
    productMarchenkoPasturDensity γ σSq t =
      if 0 < γ ∧ 0 < σSq ∧ 0 < t ∧
          productMPSqLowerEdge γ σSq ≤ t ^ 2 ∧ t ^ 2 ≤ productMPSqUpperEdge γ σSq then
        2 * Real.sqrt
            ((t ^ 2 - productMPSqLowerEdge γ σSq) * (productMPSqUpperEdge γ σSq - t ^ 2)) /
          (productMPCardanoKappa γ σSq t * Real.pi * γ * σSq)
      else 0 := (rfl)

/-- Squared-domain (eigenvalue) probability density `f_{γ, σ²}^{\mathrm{sq}}(y)` of the
two-factor product Marchenko–Pastur distribution, related to `productMarchenkoPasturDensity` by
the change of variables `y = t²`. -/
noncomputable def productMPSqDensity (γ σSq y : ℝ) : ℝ :=
  if 0 < y then productMarchenkoPasturDensity γ σSq (Real.sqrt y) / (2 * Real.sqrt y) else 0

/-- Definitional formula for `productMPSqDensity`. -/
theorem productMPSqDensity_def (γ σSq y : ℝ) :
    productMPSqDensity γ σSq y =
      if 0 < y then productMarchenkoPasturDensity γ σSq (Real.sqrt y) / (2 * Real.sqrt y)
      else 0 := (rfl)

/-- The density `productMarchenkoPasturDensity γ σSq t` is everywhere nonnegative. -/
theorem productMarchenkoPasturDensity_nonneg (γ σSq t : ℝ) :
    0 ≤ productMarchenkoPasturDensity γ σSq t := by
  rw [productMarchenkoPasturDensity_def]
  split_ifs with h
  · rcases h with ⟨hγ, hσ, ht, -, -⟩
    have hκ := productMPCardanoKappa_pos_of_pos (γ := γ) (σSq := σSq) ht
    exact div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by positivity [Real.pi_pos])
  · exact le_rfl

/-- The density `productMarchenkoPasturDensity` vanishes on `(-∞, 0]`. -/
theorem productMarchenkoPasturDensity_eq_zero_of_le_zero {γ σSq t : ℝ} (ht : t ≤ 0) :
    productMarchenkoPasturDensity γ σSq t = 0 := by
  rw [productMarchenkoPasturDensity_def, ite_eq_right]
  rintro ⟨-, -, hpos, -, -⟩; linarith

/-- At `t = 0`, the singular-value density `productMarchenkoPasturDensity` vanishes. -/
@[simp, grind =] theorem productMarchenkoPasturDensity_zero (γ σSq : ℝ) :
    productMarchenkoPasturDensity γ σSq 0 = 0 :=
  productMarchenkoPasturDensity_eq_zero_of_le_zero le_rfl

/-- For `0 < γ`, `0 < σSq`, and `0 < t`, `productMarchenkoPasturDensity γ σSq t` agrees with
the unbranched radical quotient on all of `(0, ∞)`. -/
theorem productMarchenkoPasturDensity_eq_sqrt_div_of_pos {γ σSq t : ℝ} (hγ : 0 < γ)
    (hσ : 0 < σSq) (ht : 0 < t) :
    productMarchenkoPasturDensity γ σSq t =
      2 * Real.sqrt
          ((t ^ 2 - productMPSqLowerEdge γ σSq) * (productMPSqUpperEdge γ σSq - t ^ 2)) /
        (productMPCardanoKappa γ σSq t * Real.pi * γ * σSq) := by
  rw [productMarchenkoPasturDensity_def]
  split_ifs with h
  · rfl
  · have hle := productMPSqLowerEdge_le_upperEdge γ σSq
    have hnp : (t ^ 2 - productMPSqLowerEdge γ σSq) * (productMPSqUpperEdge γ σSq - t ^ 2) ≤ 0 := by
      by_cases hlo : productMPSqLowerEdge γ σSq ≤ t ^ 2
      · have hhi : productMPSqUpperEdge γ σSq < t ^ 2 := by
          by_contra hle'; exact h ⟨hγ, hσ, ht, hlo, not_lt.mp hle'⟩
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) (by linarith)
      · have hlo' : t ^ 2 < productMPSqLowerEdge γ σSq := not_le.mp hlo
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hlo', hle])
    rw [Real.sqrt_eq_zero_of_nonpos hnp, mul_zero, zero_div]

/-- Exact positivity characterization of `productMarchenkoPasturDensity`:
`0 < g_{γ, σ²}(t)` if and only if `0 < γ`, `0 < σ²`, and `a(γ, σ²) < t < b(γ, σ²)`. -/
theorem productMarchenkoPasturDensity_pos_iff (γ σSq t : ℝ) :
    0 < productMarchenkoPasturDensity γ σSq t ↔
      0 < γ ∧ 0 < σSq ∧ productMPLowerEdge γ σSq < t ∧ t < productMPUpperEdge γ σSq := by
  constructor
  · intro hpos
    rw [productMarchenkoPasturDensity_def] at hpos
    split_ifs at hpos with h
    · rcases h with ⟨hγ, hσ, ht, hlo, hhi⟩
      have hκ := productMPCardanoKappa_pos_of_pos (γ := γ) (σSq := σSq) ht
      have hden : 0 < productMPCardanoKappa γ σSq t * Real.pi * γ * σSq := by
        positivity [Real.pi_pos]
      have hsq_pos :
          0 < (t ^ 2 - productMPSqLowerEdge γ σSq) * (productMPSqUpperEdge γ σSq - t ^ 2) := by
        refine Real.sqrt_pos.mp ?_
        have hmul_pos : 0 < 2 * Real.sqrt
            ((t ^ 2 - productMPSqLowerEdge γ σSq) * (productMPSqUpperEdge γ σSq - t ^ 2)) :=
          (div_pos_iff_of_pos_right hden).mp hpos
        linarith
      have hlo_lt : productMPSqLowerEdge γ σSq < t ^ 2 :=
        hlo.lt_of_ne fun heq ↦ by simp [heq] at hsq_pos
      have hhi_lt : t ^ 2 < productMPSqUpperEdge γ σSq :=
        hhi.lt_of_ne fun heq ↦ by simp [heq] at hsq_pos
      have hb : t < productMPUpperEdge γ σSq := by
        rw [← productMPUpperEdge_sq hγ.le σSq] at hhi_lt
        nlinarith [productMPUpperEdge_pos hγ.le hσ]
      have ha : productMPLowerEdge γ σSq < t := by
        rcases lt_or_ge γ 1 with hlt | hge
        · rw [← productMPLowerEdge_sq_of_lt_one hγ.le hlt σSq] at hlo_lt
          nlinarith [productMPLowerEdge_nonneg γ hσ.le]
        · rw [productMPLowerEdge_eq_zero_of_ge hge σSq]; exact ht
      exact ⟨hγ, hσ, ha, hb⟩
    · exact absurd hpos (lt_irrefl 0)
  · rintro ⟨hγ, hσ, ha, hb⟩
    have ht : 0 < t := (productMPLowerEdge_nonneg γ hσ.le).trans_lt ha
    have hhi_lt : t ^ 2 < productMPSqUpperEdge γ σSq := by
      rw [← productMPUpperEdge_sq hγ.le σSq]; exact pow_lt_pow_left₀ hb ht.le two_ne_zero
    have hlo_lt : productMPSqLowerEdge γ σSq < t ^ 2 := by
      rcases lt_or_ge γ 1 with hlt | hge
      · rw [← productMPLowerEdge_sq_of_lt_one hγ.le hlt σSq]
        exact pow_lt_pow_left₀ ha (productMPLowerEdge_nonneg γ hσ.le) two_ne_zero
      · exact ((productMPSqLowerEdge_nonpos_iff hγ hσ).mpr hge).trans_lt (sq_pos_of_pos ht)
    rw [productMarchenkoPasturDensity_eq_sqrt_div_of_pos hγ hσ ht]
    have hκ := productMPCardanoKappa_pos_of_pos (γ := γ) (σSq := σSq) ht
    exact div_pos
      (mul_pos (by norm_num)
        (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hlo_lt) (sub_pos.mpr hhi_lt))))
      (by positivity [Real.pi_pos])

/-- Factored Cardano signed-cube-root representation of `productMarchenkoPasturDensity`:
`g_{γ, σ²}(t) = (signedCbrt (V + U) - signedCbrt (V - U)) / (π γ σ² t)`. -/
theorem productMarchenkoPasturDensity_eq_signedCbrt_sub {γ σSq t : ℝ} (hγ : 0 < γ)
    (hσ : 0 < σSq) (ht : 0 < t) (hlo : productMPSqLowerEdge γ σSq ≤ t ^ 2)
    (hhi : t ^ 2 ≤ productMPSqUpperEdge γ σSq) :
    productMarchenkoPasturDensity γ σSq t =
      (Real.signedCbrt (productMPCardanoV γ σSq t + productMPCardanoU γ σSq t) -
          Real.signedCbrt (productMPCardanoV γ σSq t - productMPCardanoU γ σSq t)) /
        (Real.pi * γ * σSq * t) := by
  set U := productMPCardanoU γ σSq t
  set V := productMPCardanoV γ σSq t
  set w₁ := Real.signedCbrt (V + U)
  set w₂ := Real.signedCbrt (V - U)
  have hw_mul : w₁ * w₂ = (3 * t ^ 2 + (γ - 1) ^ 2 * σSq ^ 2) / 3 := by
    rw [← Real.signedCbrt_mul, show (V + U) * (V - U) = V ^ 2 - U ^ 2 by ring,
      productMPCardanoV_sq_sub_U_sq hγ.le hlo hhi, Real.signedCbrt_cube]
  have hκ_eq : w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2 = productMPCardanoKappa γ σSq t := by
    rw [hw_mul, productMPCardanoKappa_def, signedCbrt_sq, signedCbrt_sq, add_comm V U,
      abs_sub_comm V U]; ring
  have hdiff_mul : (w₁ - w₂) * productMPCardanoKappa γ σSq t = 2 * U := by
    rw [← hκ_eq]
    calc (w₁ - w₂) * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) = w₁ ^ 3 - w₂ ^ 3 := by ring
      _ = (V + U) - (V - U) := by rw [Real.signedCbrt_pow_three, Real.signedCbrt_pow_three]
      _ = 2 * U := by ring
  have hκ_pos := productMPCardanoKappa_pos_of_pos (γ := γ) (σSq := σSq) ht
  have hπ_pos := Real.pi_pos
  rw [productMarchenkoPasturDensity_eq_sqrt_div_of_pos hγ hσ ht,
    div_eq_div_iff (by positivity) (by positivity)]
  have hU_def : U = t * Real.sqrt
      ((t ^ 2 - productMPSqLowerEdge γ σSq) * (productMPSqUpperEdge γ σSq - t ^ 2)) := rfl
  calc 2 * Real.sqrt ((t ^ 2 - productMPSqLowerEdge γ σSq) * (productMPSqUpperEdge γ σSq - t ^ 2)) *
        (Real.pi * γ * σSq * t)
      = Real.pi * γ * σSq * (2 * U) := by rw [hU_def]; ring
    _ = Real.pi * γ * σSq * ((w₁ - w₂) * productMPCardanoKappa γ σSq t) := by rw [hdiff_mul]
    _ = (w₁ - w₂) * (productMPCardanoKappa γ σSq t * Real.pi * γ * σSq) := by ring

/-- Cardano difference representation of `productMarchenkoPasturDensity`:
`g_{γ, σ²}(t) = (√3 / (π γ σ²)) · (y₁ - y₂)` where
`y₁, y₂ = signedCbrt ((V ± U) / (3 √3 t³))`. -/
theorem productMarchenkoPasturDensity_eq_cardano_diff {γ σSq t : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq)
    (ht : 0 < t) (hlo : productMPSqLowerEdge γ σSq ≤ t ^ 2)
    (hhi : t ^ 2 ≤ productMPSqUpperEdge γ σSq) :
    productMarchenkoPasturDensity γ σSq t =
      Real.sqrt 3 / (Real.pi * γ * σSq) *
        (Real.signedCbrt
            ((productMPCardanoV γ σSq t + productMPCardanoU γ σSq t) /
              (3 * Real.sqrt 3 * t ^ 3)) -
          Real.signedCbrt
            ((productMPCardanoV γ σSq t - productMPCardanoU γ σSq t) /
              (3 * Real.sqrt 3 * t ^ 3))) := by
  have hcube : 3 * Real.sqrt 3 * t ^ 3 = (Real.sqrt 3 * t) ^ 3 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination -Real.sqrt 3 * t ^ 3 * h3
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [productMarchenkoPasturDensity_eq_signedCbrt_sub hγ hσ ht hlo hhi, hcube,
    Real.signedCbrt_div, Real.signedCbrt_div, Real.signedCbrt_cube]
  field_simp [hsqrt3_pos.ne', Real.pi_pos.ne', hγ.ne', hσ.ne', ht.ne']

/-- Explicit Cardano difference representation matching the expanded radical form of the
two-factor product Marchenko–Pastur density. -/
theorem productMarchenkoPasturDensity_eq_cardano_diff_explicit {γ σSq t : ℝ} (hγ : 0 < γ)
    (hσ : 0 < σSq) (ht : 0 < t) (hlo : productMPSqLowerEdge γ σSq ≤ t ^ 2)
    (hhi : t ^ 2 ≤ productMPSqUpperEdge γ σSq) :
    productMarchenkoPasturDensity γ σSq t =
      Real.sqrt 3 / (Real.pi * γ * σSq) *
        (Real.signedCbrt (σSq * (γ + 2) / (6 * t) - σSq ^ 3 * (1 - γ) ^ 3 / (27 * t ^ 3) +
            σSq ^ 2 / (3 * Real.sqrt 3 * t ^ 2) *
              Real.sqrt (γ * (γ + 8) ^ 3 / 64 -
                (t ^ 2 / σSq ^ 2 - (8 + 20 * γ - γ ^ 2) / 8) ^ 2)) -
          Real.signedCbrt (σSq * (γ + 2) / (6 * t) - σSq ^ 3 * (1 - γ) ^ 3 / (27 * t ^ 3) -
            σSq ^ 2 / (3 * Real.sqrt 3 * t ^ 2) *
              Real.sqrt (γ * (γ + 8) ^ 3 / 64 -
                (t ^ 2 / σSq ^ 2 - (8 + 20 * γ - γ ^ 2) / 8) ^ 2))) := by
  rw [productMarchenkoPasturDensity_eq_cardano_diff hγ hσ ht hlo hhi]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hV_term :
      productMPCardanoV γ σSq t / (3 * Real.sqrt 3 * t ^ 3) =
        σSq * (γ + 2) / (6 * t) - σSq ^ 3 * (1 - γ) ^ 3 / (27 * t ^ 3) := by
    rw [productMPCardanoV_def, div_div,
      show 6 * Real.sqrt 3 * (3 * Real.sqrt 3 * t ^ 3) = 18 * Real.sqrt 3 ^ 2 * t ^ 3 by ring,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp [ht.ne']; ring
  have hrad_eq :
      γ * (γ + 8) ^ 3 / 64 - (t ^ 2 / σSq ^ 2 - (8 + 20 * γ - γ ^ 2) / 8) ^ 2 =
        (t ^ 2 - productMPSqLowerEdge γ σSq) * (productMPSqUpperEdge γ σSq - t ^ 2) / σSq ^ 4 := by
    have hsum := productMPSqLowerEdge_add_upperEdge γ σSq
    have hmul := productMPSqLowerEdge_mul_upperEdge hγ.le σSq
    have hexp : (t ^ 2 - productMPSqLowerEdge γ σSq) * (productMPSqUpperEdge γ σSq - t ^ 2) =
        -t ^ 4 + (8 + 20 * γ - γ ^ 2) / 4 * σSq ^ 2 * t ^ 2 - (1 - γ) ^ 3 * σSq ^ 4 := by
      linear_combination t ^ 2 * hsum - hmul
    rw [hexp]; field_simp [hσ.ne']; ring
  have hU_term :
      productMPCardanoU γ σSq t / (3 * Real.sqrt 3 * t ^ 3) =
        σSq ^ 2 / (3 * Real.sqrt 3 * t ^ 2) *
          Real.sqrt (γ * (γ + 8) ^ 3 / 64 -
            (t ^ 2 / σSq ^ 2 - (8 + 20 * γ - γ ^ 2) / 8) ^ 2) := by
    rw [productMPCardanoU_def, hrad_eq, Real.sqrt_div',
      show σSq ^ 4 = (σSq ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg σSq)]
    · field_simp [hsqrt3_pos.ne', hσ.ne', ht.ne']
    · exact pow_nonneg hσ.le 4
  rw [add_div, sub_div, hV_term, hU_term]

/-- Variance-scale homogeneity: `g_{γ, σ²}(t) = (σ²)⁻¹ g_{γ, 1}(t / σ²)` for `0 < σ²`. -/
theorem productMarchenkoPasturDensity_scale (γ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) (t : ℝ) :
    productMarchenkoPasturDensity γ σSq t =
      σSq⁻¹ * productMarchenkoPasturDensity γ 1 (t / σSq) := by
  by_cases hγ : 0 < γ
  · by_cases ht : 0 < t
    · have ht' : 0 < t / σSq := div_pos ht hσ
      rw [productMarchenkoPasturDensity_eq_sqrt_div_of_pos hγ hσ ht,
        productMarchenkoPasturDensity_eq_sqrt_div_of_pos hγ zero_lt_one ht',
        sq_sub_lower_mul_upper_sub_sq_scale γ hσ.ne' t, show σSq ^ 4 = (σSq ^ 2) ^ 2 by ring,
        Real.sqrt_mul (sq_nonneg (σSq ^ 2)), Real.sqrt_sq (sq_nonneg σSq),
        productMPCardanoKappa_scale γ hσ t]
      have hκ' := productMPCardanoKappa_pos_of_pos (γ := γ) (σSq := 1) ht'
      field_simp [hσ.ne', hκ'.ne', Real.pi_pos.ne', hγ.ne']
    · have ht_le : t ≤ 0 := not_lt.mp ht
      have hdiv_le : t / σSq ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht_le hσ.le
      rw [productMarchenkoPasturDensity_eq_zero_of_le_zero ht_le,
        productMarchenkoPasturDensity_eq_zero_of_le_zero hdiv_le, mul_zero]
  · rw [productMarchenkoPasturDensity_def, productMarchenkoPasturDensity_def,
      ite_eq_right (fun h ↦ hγ h.1), ite_eq_right (fun h ↦ hγ h.1), mul_zero]

/-- Change-of-variables relation `g_{γ, σ²}(t) = 2 t f_{γ, σ²}^{\mathrm{sq}}(t²)` for `0 < t`. -/
theorem productMarchenkoPasturDensity_eq_two_mul_sqDensity (γ σSq : ℝ) {t : ℝ} (ht : 0 < t) :
    productMarchenkoPasturDensity γ σSq t = 2 * t * productMPSqDensity γ σSq (t ^ 2) := by
  rw [productMPSqDensity_def, ite_eq_left (sq_pos_of_pos ht), Real.sqrt_sq ht.le]
  field_simp [ht.ne']

/-- The squared-domain density `productMPSqDensity` is everywhere nonnegative. -/
theorem productMPSqDensity_nonneg (γ σSq y : ℝ) : 0 ≤ productMPSqDensity γ σSq y := by
  rw [productMPSqDensity_def]
  split_ifs with hy
  · exact div_nonneg (productMarchenkoPasturDensity_nonneg γ σSq _) (by positivity)
  · exact le_rfl

/-- The squared-domain density `productMPSqDensity` vanishes on `(-∞, 0]`. -/
theorem productMPSqDensity_eq_zero_of_le_zero {γ σSq y : ℝ} (hy : y ≤ 0) :
    productMPSqDensity γ σSq y = 0 := by
  rw [productMPSqDensity_def, ite_eq_right (not_lt.mpr hy)]

private lemma continuous_productMPDenom (γ σSq : ℝ) :
    Continuous (fun t : ℝ ↦ productMPCardanoKappa γ σSq t * Real.pi * γ * σSq) :=
  (((continuous_productMPCardanoKappa γ σSq).mul continuous_const).mul continuous_const).mul
    continuous_const

/-- `productMarchenkoPasturDensity γ σSq` is continuous on `(0, ∞)`. -/
theorem continuousOn_productMarchenkoPasturDensity_Ioi (γ σSq : ℝ) :
    ContinuousOn (productMarchenkoPasturDensity γ σSq) (Ioi 0) := by
  by_cases hpar : 0 < γ ∧ 0 < σSq
  · rcases hpar with ⟨hγ, hσ⟩
    have hcont : ContinuousOn (fun t : ℝ ↦
        2 * Real.sqrt
            ((t ^ 2 - productMPSqLowerEdge γ σSq) * (productMPSqUpperEdge γ σSq - t ^ 2)) /
          (productMPCardanoKappa γ σSq t * Real.pi * γ * σSq)) (Ioi 0) :=
      (continuous_const.mul (continuous_productMPRadical γ σSq)).continuousOn.div
        (continuous_productMPDenom γ σSq).continuousOn fun t ht ↦ by
          have hκ := productMPCardanoKappa_pos_of_pos (γ := γ) (σSq := σSq) ht
          positivity [Real.pi_pos]
    exact hcont.congr fun t ht ↦ productMarchenkoPasturDensity_eq_sqrt_div_of_pos hγ hσ ht
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun t _ ↦ ?_
    rw [productMarchenkoPasturDensity_def, ite_eq_right]
    rintro ⟨hγ, hσ, -⟩; exact hpar ⟨hγ, hσ⟩

/-- `productMarchenkoPasturDensity γ σSq` is Borel measurable on `ℝ`. -/
theorem measurable_productMarchenkoPasturDensity (γ σSq : ℝ) :
    Measurable (productMarchenkoPasturDensity γ σSq) := by
  by_cases hpar : 0 < γ ∧ 0 < σSq
  · rcases hpar with ⟨hγ, hσ⟩
    have heq : productMarchenkoPasturDensity γ σSq =
        (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦
          2 * Real.sqrt
              ((t ^ 2 - productMPSqLowerEdge γ σSq) * (productMPSqUpperEdge γ σSq - t ^ 2)) /
            (productMPCardanoKappa γ σSq t * Real.pi * γ * σSq)) := by
      ext t
      by_cases ht : 0 < t
      · rw [indicator_of_mem ht, productMarchenkoPasturDensity_eq_sqrt_div_of_pos hγ hσ ht]
      · rw [indicator_of_notMem ht, productMarchenkoPasturDensity_eq_zero_of_le_zero (not_lt.mp ht)]
    rw [heq]
    exact ((continuous_const.mul (continuous_productMPRadical γ σSq)).measurable.div
      (continuous_productMPDenom γ σSq).measurable).indicator measurableSet_Ioi
  · have heq : productMarchenkoPasturDensity γ σSq = fun _ ↦ 0 := by
      ext t; rw [productMarchenkoPasturDensity_def, ite_eq_right]
      rintro ⟨hγ, hσ, -⟩; exact hpar ⟨hγ, hσ⟩
    rw [heq]; exact measurable_const

/-- `productMPSqDensity γ σSq` is Borel measurable on `ℝ`. -/
theorem measurable_productMPSqDensity (γ σSq : ℝ) :
    Measurable (productMPSqDensity γ σSq) := by
  have heq : productMPSqDensity γ σSq =
      (Ioi (0 : ℝ)).indicator (fun y : ℝ ↦
        productMarchenkoPasturDensity γ σSq (Real.sqrt y) / (2 * Real.sqrt y)) := by
    ext y
    by_cases hy : 0 < y
    · rw [indicator_of_mem hy, productMPSqDensity_def, ite_eq_left hy]
    · rw [indicator_of_notMem hy, productMPSqDensity_def, ite_eq_right hy]
  rw [heq]
  exact (((measurable_productMarchenkoPasturDensity γ σSq).comp Real.continuous_sqrt.measurable).div
    (measurable_const.mul Real.continuous_sqrt.measurable)).indicator measurableSet_Ioi

/-- Open support of `productMarchenkoPasturDensity γ σSq`: for `0 < γ` and `0 < σSq`,
`Function.support (productMarchenkoPasturDensity γ σSq) = (a(γ, σ²), b(γ, σ²))`. -/
theorem support_productMarchenkoPasturDensity {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    Function.support (productMarchenkoPasturDensity γ σSq) =
      Ioo (productMPLowerEdge γ σSq) (productMPUpperEdge γ σSq) := by
  ext t
  rw [Function.mem_support, ← (productMarchenkoPasturDensity_nonneg γ σSq t).lt_iff_ne',
    productMarchenkoPasturDensity_pos_iff]
  simp [hγ, hσ]

/-- Topological support of `productMarchenkoPasturDensity γ σSq`: for `0 < γ` and `0 < σSq`,
`tsupport (productMarchenkoPasturDensity γ σSq) = [a(γ, σ²), b(γ, σ²)]`. -/
theorem tsupport_productMarchenkoPasturDensity {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    tsupport (productMarchenkoPasturDensity γ σSq) =
      Icc (productMPLowerEdge γ σSq) (productMPUpperEdge γ σSq) := by
  rw [tsupport, support_productMarchenkoPasturDensity hγ hσ,
    closure_Ioo (productMPLowerEdge_lt_upperEdge hγ hσ).ne]

end Density

end PaperLib.ProbabilityTheory
