module

public import PaperLib.Geometry.Hyperbolic.SpinorHorosphere.Correspondence

/-!
# Complex Spin Mismatch, Complex Lambda-Lengths, and Planar Tangency

Paper-independent theory of complex spin mismatch, complex hyperbolic distance, and complex
`λ`-lengths for pairs of spin-decorated horospheres in three-dimensional hyperbolic upper
half-space `Metric.PoincareHalfSpace ℂ`:

1. **Complex spin mismatch along an oriented geodesic**: for `D₁ D₂ : SpinDecoratedHorosphere`
   with `D₁.horosphere.center ≠ D₂.horosphere.center`, the relative frame matrix
   `frameMismatch D₁ D₂ hc : Matrix.specialUnitaryGroup (Fin 2) ℂ` along
   `canonicalGeodesicLift D₁.horosphere.center D₂.horosphere.center hc`, canonical `Circle` phase
   `spinMismatch D₁ D₂ hc`, identification of `su2ToSO3 (frameMismatch D₁ D₂ hc)` as a spatial
   rotation about the oriented geodesic axis, independence of the boundary-normalizing lift, and
   full `SL(2, ℂ)`-invariance.
2. **Complex distance and complex `λ`-lengths**: definition of `complexLambdaLength D₁ D₂ hc`,
   exponential parameterization `exp ((signedDist + I * θ) / 2)` compatible with the rotation
   angle `θ` of `frameMismatch`, exact evaluation `complexLambdaLength_spinorToHorosphere`
   identifying `complexLambdaLength` with `spinorForm` (the complex `λ`-length formula),
   vanishing criterion `spinorForm_eq_zero_iff_center_eq`, `SL(2, ℂ)`-invariance, skew-symmetry,
   sign flips under `(-1 : SL(2, ℂ))`, and the complex Ptolemy relation.
3. **Planar reduction and tangency criteria**: reality of `complexLambdaLength` on pairs of
   planar horocycles `IsPlanarHorocycle`, metric tangency characterization
   `‖complexLambdaLength D₁ D₂ hc‖ = 1`, signed unit tangency `complexLambdaLength = ±1` in the
   planar case, and the spinor tangency criteria `‖spinorForm α₁.1 α₂.1‖ = 1` and
   `|(spinorForm α₁.1 α₂.1).re| = 1`.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `HyperbolicGeometry.UpperHalfSpace.frameMismatch`,
  `HyperbolicGeometry.UpperHalfSpace.spinMismatch`,
  `HyperbolicGeometry.UpperHalfSpace.frameMismatch_eq_rot`,
  `HyperbolicGeometry.UpperHalfSpace.su2ToSO3_frameMismatch`,
  `HyperbolicGeometry.UpperHalfSpace.frameMismatch_independent`,
  `HyperbolicGeometry.UpperHalfSpace.spinMismatch_independent`
- `HyperbolicGeometry.UpperHalfSpace.complexLambdaLength`,
  `HyperbolicGeometry.UpperHalfSpace.exists_angle_complexLambdaLength`,
  `HyperbolicGeometry.UpperHalfSpace.complexLambdaLength_smul`,
  `HyperbolicGeometry.UpperHalfSpace.spinorForm_eq_zero_iff_center_eq`,
  `HyperbolicGeometry.UpperHalfSpace.complexLambdaLength_spinorToHorosphere`,
  `HyperbolicGeometry.UpperHalfSpace.complexLambdaLength_eq_spinorForm_horosphereToSpinor`,
  `HyperbolicGeometry.UpperHalfSpace.complexLambdaLength_antisymm`,
  `HyperbolicGeometry.UpperHalfSpace.complexLambdaLength_neg_left`,
  `HyperbolicGeometry.UpperHalfSpace.complexLambdaLength_neg_right`,
  `HyperbolicGeometry.UpperHalfSpace.complexLambdaLength_ptolemy`
- `HyperbolicGeometry.UpperHalfSpace.complexLambdaLength_im_eq_zero_of_isPlanar`,
  `HyperbolicGeometry.UpperHalfSpace.isTangent_iff_norm_complexLambdaLength_eq_one`,
  `HyperbolicGeometry.UpperHalfSpace.isTangent_iff_complexLambdaLength_eq_one_or_neg_one`,
  `HyperbolicGeometry.UpperHalfSpace.isTangent_iff_norm_spinorForm_eq_one`,
  `HyperbolicGeometry.UpperHalfSpace.isTangent_iff_abs_spinorForm_eq_one`
-/

public section

open scoped ComplexConjugate Matrix MatrixGroups Quaternion
open Metric Metric.PoincareHalfSpace OnePoint

namespace HyperbolicGeometry.UpperHalfSpace

private lemma su2Diag_inv (u : Circle) : (su2Diag u)⁻¹ = su2Diag u⁻¹ :=
  inv_eq_of_mul_eq_one_left (by rw [← su2Diag_mul, inv_mul_cancel, su2Diag_one])

private lemma diagSL2_inv (u : ℂˣ) : (diagSL2 u)⁻¹ = diagSL2 u⁻¹ :=
  inv_eq_of_mul_eq_one_left (by rw [← diagSL2_mul, inv_mul_cancel, diagSL2_one])

private noncomputable def circleUnit (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    change z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]⟩

private lemma coe_circleUnit (z : ℂ) (hz : z ≠ 0) :
    (circleUnit z hz : ℂ) = z / (‖z‖ : ℂ) := (rfl)

private lemma circleUnit_inv (u : ℂˣ) :
    circleUnit ((u⁻¹ : ℂˣ) : ℂ) u⁻¹.ne_zero = (circleUnit (u : ℂ) u.ne_zero)⁻¹ := by
  apply Subtype.ext
  rw [Circle.coe_inv, coe_circleUnit, coe_circleUnit, Units.val_inv_eq_inv_val, norm_inv,
    Complex.ofReal_inv, inv_div_inv, inv_div]

private lemma canonicalGeodesicLift_inv_smul_center_left (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    ((canonicalGeodesicLift D₁.horosphere.center D₂.horosphere.center hc)⁻¹ •
      D₁).horosphere.center = ∞ := by
  rw [SpinDecoratedHorosphere.smul_horosphere, Horosphere.smul_center]
  nth_rw 2 [← moebiusBoundary_canonicalGeodesicLift_infty
    D₁.horosphere.center D₂.horosphere.center hc]
  rw [moebiusBoundary_inv_apply]

private lemma canonicalGeodesicLift_inv_smul_center_right (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    ((canonicalGeodesicLift D₁.horosphere.center D₂.horosphere.center hc)⁻¹ •
      D₂).horosphere.center = ((0 : ℂ) : OnePoint ℂ) := by
  rw [SpinDecoratedHorosphere.smul_horosphere, Horosphere.smul_center]
  nth_rw 2 [← moebiusBoundary_canonicalGeodesicLift_zero
    D₁.horosphere.center D₂.horosphere.center hc]
  rw [moebiusBoundary_inv_apply]

private lemma canonicalGeodesicLift_infty_zero (hc : ∞ ≠ ((0 : ℂ) : OnePoint ℂ)) :
    canonicalGeodesicLift ∞ ((0 : ℂ) : OnePoint ℂ) hc = 1 := by
  ext i j
  change (canonicalGeodesicLift ∞ ((0 : ℂ) : OnePoint ℂ) hc : Matrix (Fin 2) (Fin 2) ℂ) i j =
    (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
  rw [canonicalGeodesicLift_infty_coe]
  fin_cases i <;> fin_cases j <;> simp

private lemma circle_eq_one_or_neg_one_of_im_eq_zero {w : Circle} (hw : (w : ℂ).im = 0) :
    w = 1 ∨ w = -1 := by
  have hns : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe w
  have hre : (w : ℂ).re ^ 2 = 1 := by nlinarith [hw]
  rcases sq_eq_one_iff.mp hre with h1 | h1
  · left; exact Subtype.ext (Complex.ext h1 hw)
  · right; exact Subtype.ext (Complex.ext h1 (by simpa using hw))

/-! ### Complex spin mismatch along the oriented connecting geodesic -/

/-- Relative `SU(2)` spin frame mismatch along the canonical oriented geodesic from
`D₁.horosphere.center` to `D₂.horosphere.center`. -/
noncomputable def frameMismatch (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  let g := canonicalGeodesicLift D₁.horosphere.center D₂.horosphere.center hc
  (g⁻¹ • D₁).inwardSpin⁻¹ * (g⁻¹ • D₂).outwardSpin

/-- Definitional formula for `frameMismatch`. -/
theorem frameMismatch_def (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    frameMismatch D₁ D₂ hc =
      let g := canonicalGeodesicLift D₁.horosphere.center D₂.horosphere.center hc
      (g⁻¹ • D₁).inwardSpin⁻¹ * (g⁻¹ • D₂).outwardSpin := (rfl)

/-- Exact `2 × 2` matrix formula for `D₁.inwardSpin⁻¹ * D₂.outwardSpin` when `D₁` is centered
at `∞` and `D₂` is centered at a finite point `c : ℂ`. -/
theorem inwardSpin_inv_mul_outwardSpin_of_infty_coe (D₁ D₂ : SpinDecoratedHorosphere) {c : ℂ}
    (h₁ : D₁.horosphere.center = ∞) (h₂ : D₂.horosphere.center = (c : OnePoint ℂ)) :
    ((D₁.inwardSpin⁻¹ * D₂.outwardSpin : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![(((D₁.spinUnit * D₂.spinUnit : Circle) : ℂ).re : ℂ),
          Complex.I * ((D₁.spinUnit * D₂.spinUnit : Circle) : ℂ).im],
        ![Complex.I * ((D₁.spinUnit * D₂.spinUnit : Circle) : ℂ).im,
          (((D₁.spinUnit * D₂.spinUnit : Circle) : ℂ).re : ℂ)]] := by
  let w : Circle := D₁.spinUnit * D₂.spinUnit
  have hin₁ : D₁.inwardSpin⁻¹ = su2Rot (-(Real.pi / 4)) * su2Diag D₁.spinUnit⁻¹ := by
    rw [SpinDecoratedHorosphere.inwardSpin_eq_of_center_infty h₁, mul_inv_rev,
      su2Rot_neg, su2Diag_inv]
  have hout₂ : D₂.outwardSpin =
      su2Rot (Real.pi / 2) * su2Diag D₂.spinUnit * su2Rot (-(Real.pi / 4)) := by
    rw [SpinDecoratedHorosphere.outwardSpin_def,
      SpinDecoratedHorosphere.inwardSpin_eq_of_center_coe h₂,
      mul_assoc (su2Rot (Real.pi / 2) * su2Diag D₂.spinUnit), ← su2Rot_add,
      show Real.pi / 4 + -(Real.pi / 2) = -(Real.pi / 4) by ring]
  have hprod : D₁.inwardSpin⁻¹ * D₂.outwardSpin =
      su2Rot (-(Real.pi / 4)) * (su2Diag D₁.spinUnit⁻¹ * su2Rot (Real.pi / 2) *
        su2Diag D₂.spinUnit) * su2Rot (-(Real.pi / 4)) := by
    rw [hin₁, hout₂]; simp only [mul_assoc]
  have hw_def : (w : ℂ) = (D₁.spinUnit : ℂ) * (D₂.spinUnit : ℂ) := Circle.coe_mul _ _
  have hsq : ((√2 / 2 : ℝ) : ℂ) * ((√2 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    nlinarith [Real.sq_sqrt zero_le_two]
  have hinv₁ : (D₁.spinUnit : ℂ)⁻¹ = (starRingEnd ℂ) (D₁.spinUnit : ℂ) :=
    Complex.inv_eq_conj (Circle.norm_coe _)
  have hmid : ((su2Diag D₁.spinUnit⁻¹ * su2Rot (Real.pi / 2) * su2Diag D₂.spinUnit :
      Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![0, -star (w : ℂ)], ![(w : ℂ), 0]] := by
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_su2Diag, coe_su2Rot, coe_su2Diag]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_pi_div_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Real.sin_pi_div_two, hinv₁,
        ← map_mul, ← hw_def]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Real.sin_pi_div_two, hinv₁,
        hw_def, mul_comm]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_pi_div_two]
  let a : ℂ := ((√2 / 2 : ℝ) : ℂ)
  have hrot : ((su2Rot (-(Real.pi / 4)) : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![a, a], ![-a, a]] := by
    rw [coe_su2Rot]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a]
  have hmat : ∀ z : ℂ,
      Matrix.of ![![a, a], ![-a, a]] * Matrix.of ![![0, -star z], ![z, 0]] *
        Matrix.of ![![a, a], ![-a, a]] =
      Matrix.of ![![(z.re : ℂ), Complex.I * z.im], ![Complex.I * z.im, (z.re : ℂ)]] := by
    intro z
    have hz_re : z + star z = 2 * (z.re : ℂ) := by
      simpa [Complex.star_def] using Complex.add_conj z
    have hz_im : z - star z = 2 * (Complex.I * z.im) := by
      have h := Complex.sub_conj z
      rw [Complex.star_def, h]
      push_cast; ring
    have hz00 : a * z * a + a * (starRingEnd ℂ) z * a = (z.re : ℂ) := by
      calc a * z * a + a * (starRingEnd ℂ) z * a
          = (a * a) * (z + star z) := by rw [Complex.star_def]; ring
        _ = ((1 / 2 : ℝ) : ℂ) * (2 * (z.re : ℂ)) := by rw [hsq, hz_re]
        _ = (z.re : ℂ) := by push_cast; ring
    have hz01 : a * z * a + -(a * (starRingEnd ℂ) z * a) = Complex.I * z.im := by
      calc a * z * a + -(a * (starRingEnd ℂ) z * a)
          = (a * a) * (z - star z) := by rw [Complex.star_def]; ring
        _ = ((1 / 2 : ℝ) : ℂ) * (2 * (Complex.I * z.im)) := by rw [hsq, hz_im]
        _ = Complex.I * z.im := by push_cast; ring
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hz00]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hz01]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hz01]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hz00]
  rw [hprod, MulMemClass.coe_mul, MulMemClass.coe_mul, hmid, hrot]
  exact hmat (w : ℂ)

/-- When `D₁` is centered at `∞` and `D₂` at `c : ℂ`, the sum of the top-row entries of
`D₁.inwardSpin⁻¹ * D₂.outwardSpin` equals `(D₁.spinUnit : ℂ) * (D₂.spinUnit : ℂ)`. -/
theorem inwardSpin_inv_mul_outwardSpin_entry_add (D₁ D₂ : SpinDecoratedHorosphere) {c : ℂ}
    (h₁ : D₁.horosphere.center = ∞) (h₂ : D₂.horosphere.center = (c : OnePoint ℂ)) :
    ((D₁.inwardSpin⁻¹ * D₂.outwardSpin : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
      ((D₁.inwardSpin⁻¹ * D₂.outwardSpin : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      (D₁.spinUnit : ℂ) * (D₂.spinUnit : ℂ) := by
  rw [inwardSpin_inv_mul_outwardSpin_of_infty_coe D₁ D₂ h₁ h₂]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_comm Complex.I ((D₁.spinUnit * D₂.spinUnit : Circle) : ℂ).im,
    Complex.re_add_im, Circle.coe_mul]

/-- The sum of the top-row entries of `frameMismatch D₁ D₂ hc` has complex norm `1`. -/
theorem frameMismatch_entry_add_norm_eq_one (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    ‖(frameMismatch D₁ D₂ hc : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
      (frameMismatch D₁ D₂ hc : Matrix (Fin 2) (Fin 2) ℂ) 0 1‖ = 1 := by
  let g := canonicalGeodesicLift D₁.horosphere.center D₂.horosphere.center hc
  have h₁ := canonicalGeodesicLift_inv_smul_center_left D₁ D₂ hc
  have h₂ := canonicalGeodesicLift_inv_smul_center_right D₁ D₂ hc
  change ‖(((g⁻¹ • D₁).inwardSpin⁻¹ * (g⁻¹ • D₂).outwardSpin :
      Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
    (((g⁻¹ • D₁).inwardSpin⁻¹ * (g⁻¹ • D₂).outwardSpin :
      Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1‖ = 1
  rw [inwardSpin_inv_mul_outwardSpin_entry_add (g⁻¹ • D₁) (g⁻¹ • D₂) h₁ h₂, norm_mul,
    Circle.norm_coe, Circle.norm_coe, mul_one]

/-- Complex spin mismatch phase in `Circle` along the oriented geodesic from `D₁` to `D₂`. -/
noncomputable def spinMismatch (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) : Circle :=
  ⟨(frameMismatch D₁ D₂ hc : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
    (frameMismatch D₁ D₂ hc : Matrix (Fin 2) (Fin 2) ℂ) 0 1, by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    exact frameMismatch_entry_add_norm_eq_one D₁ D₂ hc⟩

/-- Definitional formula for `(spinMismatch D₁ D₂ hc : ℂ)`. -/
theorem coe_spinMismatch_def (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    (spinMismatch D₁ D₂ hc : ℂ) =
      (frameMismatch D₁ D₂ hc : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
        (frameMismatch D₁ D₂ hc : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := (rfl)

/-- Expressing `spinMismatch` directly as the product of the normalized spin units. -/
theorem spinMismatch_eq_mul_spinUnit (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    let g := canonicalGeodesicLift D₁.horosphere.center D₂.horosphere.center hc
    spinMismatch D₁ D₂ hc = (g⁻¹ • D₁).spinUnit * (g⁻¹ • D₂).spinUnit := by
  intro g
  apply Subtype.ext
  rw [coe_spinMismatch_def, frameMismatch_def, Circle.coe_mul]
  exact inwardSpin_inv_mul_outwardSpin_entry_add (g⁻¹ • D₁) (g⁻¹ • D₂)
    (canonicalGeodesicLift_inv_smul_center_left D₁ D₂ hc)
    (canonicalGeodesicLift_inv_smul_center_right D₁ D₂ hc)

/-- Simplification of `spinMismatch` when `D₁` is centered at `∞` and `D₂` is centered at `0`. -/
theorem spinMismatch_of_infty_zero (D₁ D₂ : SpinDecoratedHorosphere)
    (h₁ : D₁.horosphere.center = ∞) (h₂ : D₂.horosphere.center = ((0 : ℂ) : OnePoint ℂ))
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    spinMismatch D₁ D₂ hc = D₁.spinUnit * D₂.spinUnit := by
  rw [spinMismatch_eq_mul_spinUnit]
  have hg : canonicalGeodesicLift D₁.horosphere.center D₂.horosphere.center hc = 1 := by
    cases D₁ with | mk H₁ d₁ s₁ hs₁ =>
    cases D₂ with | mk H₂ d₂ s₂ hs₂ =>
    cases H₁ with | mk c₁ r₁ hr₁ =>
    cases H₂ with | mk c₂ r₂ hr₂ =>
    dsimp at h₁ h₂; subst h₁ h₂
    exact canonicalGeodesicLift_infty_zero hc
  rw [hg, inv_one, one_smul, one_smul]

/-- `frameMismatch D₁ D₂ hc` has the canonical diagonal-imaginary-off-diagonal rotation form
determined by `spinMismatch D₁ D₂ hc`. -/
theorem frameMismatch_eq_rot (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    (frameMismatch D₁ D₂ hc : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![((spinMismatch D₁ D₂ hc : ℂ).re : ℂ),
          Complex.I * (spinMismatch D₁ D₂ hc : ℂ).im],
        ![Complex.I * (spinMismatch D₁ D₂ hc : ℂ).im,
          ((spinMismatch D₁ D₂ hc : ℂ).re : ℂ)]] := by
  let g := canonicalGeodesicLift D₁.horosphere.center D₂.horosphere.center hc
  have hsm : spinMismatch D₁ D₂ hc = (g⁻¹ • D₁).spinUnit * (g⁻¹ • D₂).spinUnit :=
    spinMismatch_eq_mul_spinUnit D₁ D₂ hc
  rw [frameMismatch_def, hsm]
  exact inwardSpin_inv_mul_outwardSpin_of_infty_coe (g⁻¹ • D₁) (g⁻¹ • D₂)
    (canonicalGeodesicLift_inv_smul_center_left D₁ D₂ hc)
    (canonicalGeodesicLift_inv_smul_center_right D₁ D₂ hc)

/-- Under the spin double cover `su2ToSO3`, `frameMismatch D₁ D₂ hc` fixes the first frame vector
(oriented geodesic tangent) and rotates the normal plane by `(spinMismatch D₁ D₂ hc) ^ 2`. -/
theorem su2ToSO3_frameMismatch (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    (su2ToSO3 (frameMismatch D₁ D₂ hc) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![1, 0, 0],
        ![0, ((spinMismatch D₁ D₂ hc : ℂ) ^ 2).re, -((spinMismatch D₁ D₂ hc : ℂ) ^ 2).im],
        ![0, ((spinMismatch D₁ D₂ hc : ℂ) ^ 2).im, ((spinMismatch D₁ D₂ hc : ℂ) ^ 2).re]] := by
  let M := frameMismatch D₁ D₂ hc
  let w : ℂ := (spinMismatch D₁ D₂ hc : ℂ)
  have hM := frameMismatch_eq_rot D₁ D₂ hc
  have h00 : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (w.re : ℂ) := by
    rw [show M = frameMismatch D₁ D₂ hc from rfl, hM]; simp [w]
  have h01 : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = Complex.I * w.im := by
    rw [show M = frameMismatch D₁ D₂ hc from rfl, hM]; simp [w]
  have hre : (su2ToQuat M : ℍ[ℝ]).re = w.re := by
    rw [re_su2ToQuat, h00]; simp
  have himI : (su2ToQuat M : ℍ[ℝ]).imI = 0 := by
    rw [imI_su2ToQuat, h00]; simp
  have himJ : (su2ToQuat M : ℍ[ℝ]).imJ = 0 := by
    rw [imJ_su2ToQuat, h01]; simp
  have himK : (su2ToQuat M : ℍ[ℝ]).imK = w.im := by
    rw [imK_su2ToQuat, h01]; simp
  have hre2 : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by simp [pow_two, Complex.mul_re]
  have him2 : (w ^ 2).im = 2 * w.re * w.im := by simp [pow_two, Complex.mul_im]; ring
  have hns : w.re ^ 2 + w.im ^ 2 = 1 := by
    simpa [w, Complex.normSq_apply, sq] using Circle.normSq_coe (spinMismatch D₁ D₂ hc)
  rw [coe_su2ToSO3, quatToSO3Matrix_def]
  change Matrix.of _ = Matrix.of ![
    ![1, 0, 0],
    ![0, (w ^ 2).re, -(w ^ 2).im],
    ![0, (w ^ 2).im, (w ^ 2).re]]
  rw [show (su2ToQuat (frameMismatch D₁ D₂ hc) : ℍ[ℝ]) = (su2ToQuat M : ℍ[ℝ]) from rfl,
    hre, himI, himJ, himK, hre2, him2]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [hns]
  all_goals simp

/-- The spatial rotation `su2ToSO3 (frameMismatch D₁ D₂ hc)` fixes the first basis vector
`![1, 0, 0]` along the oriented geodesic. -/
theorem su2ToSO3_frameMismatch_mulVec_basis0 (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    (su2ToSO3 (frameMismatch D₁ D₂ hc) : Matrix (Fin 3) (Fin 3) ℝ).mulVec ![1, 0, 0] =
      ![1, 0, 0] := by
  rw [su2ToSO3_frameMismatch]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma diagSL2_smul_spinUnit_infty {E : SpinDecoratedHorosphere} (v : ℂˣ)
    (h : E.horosphere.center = ∞) :
    (diagSL2 v • E).spinUnit = circleUnit (v : ℂ) v.ne_zero * E.spinUnit := by
  let α := horosphereToSpinor E
  have hE : spinorToHorosphere α = E := spinorToHorosphere_horosphereToSpinor E
  have hα_c : (spinorToHorosphere α).horosphere.center = ∞ := by rw [hE, h]
  have hα₂ : α.1.2 = 0 := by
    rw [spinorToHorosphere_center] at hα_c
    by_contra hne
    rw [ite_eq_right_iff.mpr fun h0 ↦ False.elim (hne h0)] at hα_c
    exact OnePoint.coe_ne_infty _ hα_c
  have hα₁ : α.1.1 ≠ 0 := fun h0 ↦ α.2 (Prod.ext h0 hα₂)
  have hE_u : (E.spinUnit : ℂ) = α.1.1 / (‖α.1.1‖ : ℂ) := by
    rw [← hE, spinorToHorosphere_spinUnit_of_snd_eq_zero hα₂]
  have hsmul : diagSL2 v • E = spinorToHorosphere (spinorActNonzero (diagSL2 v) α) := by
    rw [← hE, spinorToHorosphere_smul]
  have hact : (spinorActNonzero (diagSL2 v) α).1 = ((v : ℂ) * α.1.1, 0) := by
    rw [coe_spinorActNonzero, spinorAct_diagSL2, hα₂, mul_zero]
  have hsnd : (spinorActNonzero (diagSL2 v) α).1.2 = 0 := congrArg Prod.snd hact
  have hfst : (spinorActNonzero (diagSL2 v) α).1.1 = (v : ℂ) * α.1.1 := congrArg Prod.fst hact
  apply Subtype.ext
  rw [hsmul, spinorToHorosphere_spinUnit_of_snd_eq_zero hsnd, hfst, Circle.coe_mul,
    coe_circleUnit, hE_u, norm_mul, Complex.ofReal_mul, div_mul_div_comm]

private lemma diagSL2_smul_spinUnit_zero {E : SpinDecoratedHorosphere} (v : ℂˣ)
    (h : E.horosphere.center = ((0 : ℂ) : OnePoint ℂ)) :
    (diagSL2 v • E).spinUnit = (circleUnit (v : ℂ) v.ne_zero)⁻¹ * E.spinUnit := by
  let α := horosphereToSpinor E
  have hE : spinorToHorosphere α = E := spinorToHorosphere_horosphereToSpinor E
  have hα_c : (spinorToHorosphere α).horosphere.center = ((0 : ℂ) : OnePoint ℂ) := by
    rw [hE, h]
  rw [spinorToHorosphere_center] at hα_c
  have hα₂ : α.1.2 ≠ 0 := by
    intro h0
    rw [ite_eq_left_iff.mpr fun hne ↦ False.elim (hne h0)] at hα_c
    exact OnePoint.infty_ne_coe _ hα_c
  have hα₁ : α.1.1 = 0 := by
    rw [ite_eq_right_iff.mpr fun h0 ↦ False.elim (hα₂ h0)] at hα_c
    exact (div_eq_zero_iff.mp (OnePoint.coe_eq_coe.mp hα_c)).resolve_right hα₂
  have hE_u : (E.spinUnit : ℂ) = α.1.2 / (‖α.1.2‖ : ℂ) := by
    rw [← hE, spinorToHorosphere_spinUnit_of_snd_ne_zero hα₂]
  have hsmul : diagSL2 v • E = spinorToHorosphere (spinorActNonzero (diagSL2 v) α) := by
    rw [← hE, spinorToHorosphere_smul]
  have hact : (spinorActNonzero (diagSL2 v) α).1 = (0, ((v⁻¹ : ℂˣ) : ℂ) * α.1.2) := by
    rw [coe_spinorActNonzero, spinorAct_diagSL2, hα₁, mul_zero]
  have hsnd : (spinorActNonzero (diagSL2 v) α).1.2 = ((v⁻¹ : ℂˣ) : ℂ) * α.1.2 :=
    congrArg Prod.snd hact
  have hsnd_ne : (spinorActNonzero (diagSL2 v) α).1.2 ≠ 0 := by
    rw [hsnd]; exact mul_ne_zero v⁻¹.ne_zero hα₂
  apply Subtype.ext
  rw [hsmul, spinorToHorosphere_spinUnit_of_snd_ne_zero hsnd_ne, hsnd, Circle.coe_mul,
    ← circleUnit_inv v, coe_circleUnit, hE_u, norm_mul, Complex.ofReal_mul, div_mul_div_comm]

/-- `frameMismatch` is independent of the choice of `g ∈ SL(2, ℂ)` mapping `∞ ↦ D₁.center` and
`0 ↦ D₂.center`. -/
theorem frameMismatch_independent {D₁ D₂ : SpinDecoratedHorosphere}
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center)
    {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (h₁ : moebiusBoundary g ∞ = D₁.horosphere.center)
    (h₂ : moebiusBoundary g ((0 : ℂ) : OnePoint ℂ) = D₂.horosphere.center) :
    (g⁻¹ • D₁).inwardSpin⁻¹ * (g⁻¹ • D₂).outwardSpin = frameMismatch D₁ D₂ hc := by
  obtain ⟨v, hv⟩ := exists_diagSL2_of_moebiusBoundary_eq hc h₁ h₂
  let g₀ := canonicalGeodesicLift D₁.horosphere.center D₂.horosphere.center hc
  have hginv : g⁻¹ = diagSL2 v⁻¹ * g₀⁻¹ := by
    rw [hv, mul_inv_rev, diagSL2_inv]
  have hc₁ : (g⁻¹ • D₁).horosphere.center = ∞ := by
    rw [SpinDecoratedHorosphere.smul_horosphere, Horosphere.smul_center,
      ← h₁, moebiusBoundary_inv_apply]
  have hc₂ : (g⁻¹ • D₂).horosphere.center = ((0 : ℂ) : OnePoint ℂ) := by
    rw [SpinDecoratedHorosphere.smul_horosphere, Horosphere.smul_center,
      ← h₂, moebiusBoundary_inv_apply]
  have h₀₁ : (g₀⁻¹ • D₁).horosphere.center = ∞ :=
    canonicalGeodesicLift_inv_smul_center_left D₁ D₂ hc
  have h₀₂ : (g₀⁻¹ • D₂).horosphere.center = ((0 : ℂ) : OnePoint ℂ) :=
    canonicalGeodesicLift_inv_smul_center_right D₁ D₂ hc
  have hspin : (g⁻¹ • D₁).spinUnit * (g⁻¹ • D₂).spinUnit =
      (g₀⁻¹ • D₁).spinUnit * (g₀⁻¹ • D₂).spinUnit := by
    rw [hginv, mul_smul, mul_smul, diagSL2_smul_spinUnit_infty v⁻¹ h₀₁,
      diagSL2_smul_spinUnit_zero v⁻¹ h₀₂]
    rw [mul_assoc, mul_left_comm (g₀⁻¹ • D₁).spinUnit, mul_inv_cancel_left]
  apply Subtype.ext
  rw [inwardSpin_inv_mul_outwardSpin_of_infty_coe (g⁻¹ • D₁) (g⁻¹ • D₂) hc₁ hc₂, hspin,
    frameMismatch_def]
  exact (inwardSpin_inv_mul_outwardSpin_of_infty_coe (g₀⁻¹ • D₁) (g₀⁻¹ • D₂) h₀₁ h₀₂).symm

/-- `spinMismatch` is independent of the choice of `g ∈ SL(2, ℂ)` mapping `∞ ↦ D₁.center` and
`0 ↦ D₂.center`. -/
theorem spinMismatch_independent {D₁ D₂ : SpinDecoratedHorosphere}
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center)
    {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (h₁ : moebiusBoundary g ∞ = D₁.horosphere.center)
    (h₂ : moebiusBoundary g ((0 : ℂ) : OnePoint ℂ) = D₂.horosphere.center) :
    (((g⁻¹ • D₁).inwardSpin⁻¹ * (g⁻¹ • D₂).outwardSpin :
        Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
      (((g⁻¹ • D₁).inwardSpin⁻¹ * (g⁻¹ • D₂).outwardSpin :
        Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      (spinMismatch D₁ D₂ hc : ℂ) := by
  rw [frameMismatch_independent hc h₁ h₂, coe_spinMismatch_def]

/-- `SL(2, ℂ)`-invariance of `frameMismatch`. -/
theorem frameMismatch_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center)
    (hc' : (g • D₁).horosphere.center ≠ (g • D₂).horosphere.center :=
      fun h ↦ hc (moebiusBoundary_injective g (by simpa using h))) :
    frameMismatch (g • D₁) (g • D₂) hc' = frameMismatch D₁ D₂ hc := by
  let g₀ := canonicalGeodesicLift D₁.horosphere.center D₂.horosphere.center hc
  have h₁ : moebiusBoundary (g * g₀) ∞ = (g • D₁).horosphere.center := by
    rw [moebiusBoundary_mul, moebiusBoundary_canonicalGeodesicLift_infty,
      SpinDecoratedHorosphere.smul_horosphere, Horosphere.smul_center]
  have h₂ : moebiusBoundary (g * g₀) ((0 : ℂ) : OnePoint ℂ) = (g • D₂).horosphere.center := by
    rw [moebiusBoundary_mul, moebiusBoundary_canonicalGeodesicLift_zero,
      SpinDecoratedHorosphere.smul_horosphere, Horosphere.smul_center]
  have hind := frameMismatch_independent hc' h₁ h₂
  rw [mul_inv_rev, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul] at hind
  exact hind.symm

/-- `SL(2, ℂ)`-invariance of `spinMismatch`. -/
theorem spinMismatch_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center)
    (hc' : (g • D₁).horosphere.center ≠ (g • D₂).horosphere.center :=
      fun h ↦ hc (moebiusBoundary_injective g (by simpa using h))) :
    spinMismatch (g • D₁) (g • D₂) hc' = spinMismatch D₁ D₂ hc := by
  apply Subtype.ext
  rw [coe_spinMismatch_def, coe_spinMismatch_def, frameMismatch_smul g D₁ D₂ hc hc']

/-! ### Complex distance, complex `λ`-length, symmetry, and Ptolemy identity -/

/-- Complex `λ`-length `exp (signedDist / 2) * spinMismatch` of two spin-decorated horospheres
with distinct conformal centers. -/
noncomputable def complexLambdaLength (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) : ℂ :=
  (Real.exp (Horosphere.signedDist D₁.horosphere D₂.horosphere hc / 2) : ℂ) *
    (spinMismatch D₁ D₂ hc : ℂ)

/-- Definitional formula for `complexLambdaLength`. -/
theorem complexLambdaLength_def (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    complexLambdaLength D₁ D₂ hc =
      (Real.exp (Horosphere.signedDist D₁.horosphere D₂.horosphere hc / 2) : ℂ) *
        (spinMismatch D₁ D₂ hc : ℂ) := (rfl)

/-- Norm of `complexLambdaLength D₁ D₂ hc` equals `Real.exp (signedDist / 2)`. -/
@[simp, grind =] theorem norm_complexLambdaLength (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    ‖complexLambdaLength D₁ D₂ hc‖ =
      Real.exp (Horosphere.signedDist D₁.horosphere D₂.horosphere hc / 2) := by
  rw [complexLambdaLength_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Circle.norm_coe, mul_one]

/-- `complexLambdaLength D₁ D₂ hc` is nonzero whenever `D₁` and `D₂` have distinct centers. -/
theorem complexLambdaLength_ne_zero (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    complexLambdaLength D₁ D₂ hc ≠ 0 := by
  rw [complexLambdaLength_def]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (Circle.coe_ne_zero _)

/-- Angular parameterization: there exists `θ : ℝ` such that
`complexLambdaLength D₁ D₂ hc = Complex.exp ((signedDist + I * θ) / 2)` while
`frameMismatch` lifts the spatial rotation by `θ` around the oriented geodesic axis. -/
theorem exists_angle_complexLambdaLength (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    ∃ θ : ℝ,
      complexLambdaLength D₁ D₂ hc =
        Complex.exp (((Horosphere.signedDist D₁.horosphere D₂.horosphere hc : ℂ) +
          Complex.I * θ) / 2) ∧
      (frameMismatch D₁ D₂ hc : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.of ![![(Real.cos (θ / 2) : ℂ), Complex.I * Real.sin (θ / 2)],
          ![Complex.I * Real.sin (θ / 2), (Real.cos (θ / 2) : ℂ)]] ∧
      (su2ToSO3 (frameMismatch D₁ D₂ hc) : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.of ![![1, 0, 0],
          ![0, Real.cos θ, -Real.sin θ],
          ![0, Real.sin θ, Real.cos θ]] := by
  let w : ℂ := (spinMismatch D₁ D₂ hc : ℂ)
  let θ : ℝ := 2 * Complex.arg w
  have hw_exp : Complex.exp ((θ / 2 : ℝ) * Complex.I) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    simpa [θ] using h
  have hw_re : w.re = Real.cos (θ / 2) := by
    rw [← hw_exp]; exact Complex.exp_ofReal_mul_I_re (θ / 2)
  have hw_im : w.im = Real.sin (θ / 2) := by
    rw [← hw_exp]; exact Complex.exp_ofReal_mul_I_im (θ / 2)
  have hw2_exp : Complex.exp ((θ : ℝ) * Complex.I) = w ^ 2 := by
    rw [← hw_exp, ← Complex.exp_nat_mul, Nat.cast_ofNat]
    congr 1; simp [θ]; ring
  have hw2_re : (w ^ 2).re = Real.cos θ := by
    rw [← hw2_exp]; exact Complex.exp_ofReal_mul_I_re θ
  have hw2_im : (w ^ 2).im = Real.sin θ := by
    rw [← hw2_exp]; exact Complex.exp_ofReal_mul_I_im θ
  refine ⟨θ, ?_, ?_, ?_⟩
  · rw [complexLambdaLength_def, Complex.ofReal_exp,
      show (spinMismatch D₁ D₂ hc : ℂ) = w from rfl, ← hw_exp]
    rw [show (((Horosphere.signedDist D₁.horosphere D₂.horosphere hc : ℂ) +
        Complex.I * (θ : ℂ)) / 2) =
      ((Horosphere.signedDist D₁.horosphere D₂.horosphere hc / 2 : ℝ) : ℂ) +
        ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact (Complex.exp_add _ _).symm
  · rw [frameMismatch_eq_rot]
    change Matrix.of ![![(w.re : ℂ), Complex.I * w.im], ![Complex.I * w.im, (w.re : ℂ)]] = _
    rw [hw_re, hw_im]
  · rw [su2ToSO3_frameMismatch]
    change Matrix.of ![![1, 0, 0], ![0, (w ^ 2).re, -(w ^ 2).im], ![0, (w ^ 2).im, (w ^ 2).re]] =
      _
    rw [hw2_re, hw2_im]

private lemma signedDist_congr {H₁ H₁' H₂ H₂' : Horosphere}
    (e₁ : H₁ = H₁') (e₂ : H₂ = H₂')
    (hc₁ : H₁.center ≠ H₂.center) (hc₂ : H₁'.center ≠ H₂'.center) :
    Horosphere.signedDist H₁ H₂ hc₁ = Horosphere.signedDist H₁' H₂' hc₂ := by
  subst e₁; subst e₂; rfl

/-- `SL(2, ℂ)`-invariance of `complexLambdaLength`. -/
theorem complexLambdaLength_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center)
    (hc' : (g • D₁).horosphere.center ≠ (g • D₂).horosphere.center :=
      fun h ↦ hc (moebiusBoundary_injective g (by simpa using h))) :
    complexLambdaLength (g • D₁) (g • D₂) hc' = complexLambdaLength D₁ D₂ hc := by
  have hsd : Horosphere.signedDist (g • D₁).horosphere (g • D₂).horosphere hc' =
      Horosphere.signedDist D₁.horosphere D₂.horosphere hc :=
    (signedDist_congr (SpinDecoratedHorosphere.smul_horosphere g D₁)
      (SpinDecoratedHorosphere.smul_horosphere g D₂) hc' _).trans
      (Horosphere.signedDist_smul g D₁.horosphere D₂.horosphere hc)
  have hsm := spinMismatch_smul g D₁ D₂ hc hc'
  rw [complexLambdaLength_def, complexLambdaLength_def, hsd, hsm]

/-- Vanishing of `spinorForm α₁.1 α₂.1` characterizes equality of conformal horosphere centers. -/
theorem spinorForm_eq_zero_iff_center_eq (α₁ α₂ : {α : ℂ × ℂ // α ≠ 0}) :
    spinorForm α₁.1 α₂.1 = 0 ↔
      (spinorToHorosphere α₁).horosphere.center = (spinorToHorosphere α₂).horosphere.center := by
  by_cases h₁ : α₁.1.2 = 0 <;> by_cases h₂ : α₂.1.2 = 0
  · simp [spinorForm_apply, h₁, h₂]
  · have hξ₁ : α₁.1.1 ≠ 0 := fun h0 ↦ α₁.2 (Prod.ext h0 h₁)
    simp [spinorForm_apply, h₁, h₂, mul_ne_zero hξ₁ h₂]
  · have hξ₂ : α₂.1.1 ≠ 0 := fun h0 ↦ α₂.2 (Prod.ext h0 h₂)
    simp [spinorForm_apply, h₁, h₂, mul_ne_zero h₁ hξ₂]
  · simp only [spinorForm_apply, spinorToHorosphere_center, h₁, ↓reduceIte, h₂,
      OnePoint.coe_eq_coe, sub_eq_zero]
    constructor
    · intro h
      field_simp [h₁, h₂]
      exact h
    · intro h
      calc α₁.1.1 * α₂.1.2 = (α₁.1.1 / α₁.1.2) * α₁.1.2 * α₂.1.2 := by
            rw [div_mul_cancel₀ _ h₁]
        _ = (α₂.1.1 / α₂.1.2) * α₁.1.2 * α₂.1.2 := by rw [h]
        _ = α₁.1.2 * α₂.1.1 := by rw [mul_assoc, mul_comm α₁.1.2, ← mul_assoc,
            div_mul_cancel₀ _ h₂, mul_comm]

/-- Complex `λ`-length formula (`spinorForm` equality): for any two nonzero spinors `α₁, α₂`
whose horospheres have distinct centers, `complexLambdaLength` equals `spinorForm α₁.1 α₂.1`. -/
theorem complexLambdaLength_spinorToHorosphere (α₁ α₂ : {α : ℂ × ℂ // α ≠ 0})
    (hc : (spinorToHorosphere α₁).horosphere.center ≠
      (spinorToHorosphere α₂).horosphere.center) :
    complexLambdaLength (spinorToHorosphere α₁) (spinorToHorosphere α₂) hc =
      spinorForm α₁.1 α₂.1 := by
  let D₁ := spinorToHorosphere α₁
  let D₂ := spinorToHorosphere α₂
  let g := canonicalGeodesicLift D₁.horosphere.center D₂.horosphere.center hc
  let β₁ := spinorActNonzero g⁻¹ α₁
  let β₂ := spinorActNonzero g⁻¹ α₂
  have hc' : (spinorToHorosphere β₁).horosphere.center ≠
      (spinorToHorosphere β₂).horosphere.center := by
    rw [spinorToHorosphere_smul, spinorToHorosphere_smul]
    exact fun h ↦ hc (moebiusBoundary_injective g⁻¹ (by simpa [D₁, D₂] using h))
  have hred : complexLambdaLength D₁ D₂ hc =
      complexLambdaLength (spinorToHorosphere β₁) (spinorToHorosphere β₂) hc' := by
    rw [← complexLambdaLength_smul g⁻¹ D₁ D₂ hc]
    simp [D₁, D₂, β₁, β₂, spinorToHorosphere_smul]
  have hc₁ : (spinorToHorosphere β₁).horosphere.center = ∞ := by
    rw [spinorToHorosphere_smul]
    exact canonicalGeodesicLift_inv_smul_center_left D₁ D₂ hc
  have hc₂ : (spinorToHorosphere β₂).horosphere.center = ((0 : ℂ) : OnePoint ℂ) := by
    rw [spinorToHorosphere_smul]
    exact canonicalGeodesicLift_inv_smul_center_right D₁ D₂ hc
  have hβ₁₂ : β₁.1.2 = 0 := by
    rw [spinorToHorosphere_center] at hc₁
    by_contra hne
    rw [ite_eq_right_iff.mpr fun h0 ↦ False.elim (hne h0)] at hc₁
    exact OnePoint.coe_ne_infty _ hc₁
  have hβ₁₁ : β₁.1.1 ≠ 0 := fun h0 ↦ β₁.2 (Prod.ext h0 hβ₁₂)
  have hβ₂₂ : β₂.1.2 ≠ 0 := by
    rw [spinorToHorosphere_center] at hc₂
    intro h0
    rw [ite_eq_left_iff.mpr fun hne ↦ False.elim (hne h0)] at hc₂
    exact OnePoint.infty_ne_coe _ hc₂
  have hβ₂₁ : β₂.1.1 = 0 := by
    rw [spinorToHorosphere_center, ite_eq_right_iff.mpr fun h0 ↦ False.elim (hβ₂₂ h0)] at hc₂
    exact (div_eq_zero_iff.mp (OnePoint.coe_eq_coe.mp hc₂)).resolve_right hβ₂₂
  have hu₁ : ((spinorToHorosphere β₁).spinUnit : ℂ) = β₁.1.1 / (‖β₁.1.1‖ : ℂ) :=
    spinorToHorosphere_spinUnit_of_snd_eq_zero hβ₁₂
  have hu₂ : ((spinorToHorosphere β₂).spinUnit : ℂ) = β₂.1.2 / (‖β₂.1.2‖ : ℂ) :=
    spinorToHorosphere_spinUnit_of_snd_ne_zero hβ₂₂
  have hs₁ : (spinorToHorosphere β₁).horosphere.scale = ‖β₁.1.1‖ ^ 2 := by
    simp [hβ₁₂]
  have hs₂ : (spinorToHorosphere β₂).horosphere.scale = (‖β₂.1.2‖ ^ 2)⁻¹ := by
    simp [hβ₂₂]
  have hexp : Real.exp (Horosphere.signedDist (spinorToHorosphere β₁).horosphere
      (spinorToHorosphere β₂).horosphere hc' / 2) = ‖β₁.1.1‖ * ‖β₂.1.2‖ := by
    rw [Horosphere.exp_half_signedDist_infty_coe hc₁ hc₂ hc', hs₁, hs₂, div_inv_eq_mul,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hsm : (spinMismatch (spinorToHorosphere β₁) (spinorToHorosphere β₂) hc' : ℂ) =
      (β₁.1.1 / (‖β₁.1.1‖ : ℂ)) * (β₂.1.2 / (‖β₂.1.2‖ : ℂ)) := by
    rw [spinMismatch_of_infty_zero _ _ hc₁ hc₂ hc', Circle.coe_mul, hu₁, hu₂]
  have hn₁ : (‖β₁.1.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβ₁₁)
  have hn₂ : (‖β₂.1.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβ₂₂)
  rw [hred, complexLambdaLength_def, hexp, hsm]
  calc ((‖β₁.1.1‖ * ‖β₂.1.2‖ : ℝ) : ℂ) * ((β₁.1.1 / (‖β₁.1.1‖ : ℂ)) *
        (β₂.1.2 / (‖β₂.1.2‖ : ℂ)))
      = β₁.1.1 * β₂.1.2 := by push_cast; field_simp [hn₁, hn₂]
    _ = spinorForm β₁.1 β₂.1 := by simp [spinorForm_apply, hβ₁₂, hβ₂₁]
    _ = spinorForm α₁.1 α₂.1 := by
        simpa [β₁, β₂] using spinorForm_spinorAct g⁻¹ α₁.1 α₂.1

/-- Evaluation of `complexLambdaLength D₁ D₂ hc` via the inverse spinors `horosphereToSpinor`. -/
theorem complexLambdaLength_eq_spinorForm_horosphereToSpinor (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    complexLambdaLength D₁ D₂ hc =
      spinorForm (horosphereToSpinor D₁).1 (horosphereToSpinor D₂).1 := by
  let α₁ := horosphereToSpinor D₁
  let α₂ := horosphereToSpinor D₂
  have hD₁ : spinorToHorosphere α₁ = D₁ := spinorToHorosphere_horosphereToSpinor D₁
  have hD₂ : spinorToHorosphere α₂ = D₂ := spinorToHorosphere_horosphereToSpinor D₂
  have hc' : (spinorToHorosphere α₁).horosphere.center ≠
      (spinorToHorosphere α₂).horosphere.center := by
    rw [hD₁, hD₂]; exact hc
  calc complexLambdaLength D₁ D₂ hc
      = complexLambdaLength (spinorToHorosphere α₁) (spinorToHorosphere α₂) hc' := by
          congr 1
          · exact hD₁.symm
          · exact hD₂.symm
    _ = spinorForm α₁.1 α₂.1 := complexLambdaLength_spinorToHorosphere α₁ α₂ hc'

/-- Skew-symmetry of `complexLambdaLength` under exchanging `D₁` and `D₂`. -/
theorem complexLambdaLength_antisymm (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    complexLambdaLength D₁ D₂ hc = -complexLambdaLength D₂ D₁ hc.symm := by
  rw [complexLambdaLength_eq_spinorForm_horosphereToSpinor D₁ D₂ hc,
    complexLambdaLength_eq_spinorForm_horosphereToSpinor D₂ D₁ hc.symm, spinorForm_antisymm]

/-- Skew-symmetry of `spinMismatch` under exchanging `D₁` and `D₂`. -/
theorem spinMismatch_antisymm (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    spinMismatch D₁ D₂ hc = -spinMismatch D₂ D₁ hc.symm := by
  have h := complexLambdaLength_antisymm D₁ D₂ hc
  rw [complexLambdaLength_def, complexLambdaLength_def,
    Horosphere.signedDist_symm D₁.horosphere D₂.horosphere hc,
    show -((Real.exp (Horosphere.signedDist D₂.horosphere D₁.horosphere hc.symm / 2) : ℂ) *
        (spinMismatch D₂ D₁ hc.symm : ℂ)) =
      (Real.exp (Horosphere.signedDist D₂.horosphere D₁.horosphere hc.symm / 2) : ℂ) *
        -(spinMismatch D₂ D₁ hc.symm : ℂ) by ring] at h
  have hcoe : (spinMismatch D₁ D₂ hc : ℂ) = -(spinMismatch D₂ D₁ hc.symm : ℂ) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') h
  exact Subtype.ext (by rw [Circle.coe_neg, hcoe])

/-- Acting on `D₁` by `(-1 : SL(2, ℂ))` negates `complexLambdaLength`. -/
theorem complexLambdaLength_neg_left (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center)
    (hc' : ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) • D₁).horosphere.center ≠
      D₂.horosphere.center := by simpa using hc) :
    complexLambdaLength ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) • D₁) D₂ hc' =
      -complexLambdaLength D₁ D₂ hc := by
  rw [complexLambdaLength_eq_spinorForm_horosphereToSpinor _ _ hc',
    complexLambdaLength_eq_spinorForm_horosphereToSpinor D₁ D₂ hc,
    horosphereToSpinor_smul, coe_spinorActNonzero, spinorAct_neg, spinorAct_one,
    spinorForm_neg_left]

/-- Acting on `D₂` by `(-1 : SL(2, ℂ))` negates `complexLambdaLength`. -/
theorem complexLambdaLength_neg_right (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center)
    (hc' : D₁.horosphere.center ≠
      ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) • D₂).horosphere.center := by simpa using hc) :
    complexLambdaLength D₁ ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) • D₂) hc' =
      -complexLambdaLength D₁ D₂ hc := by
  rw [complexLambdaLength_antisymm _ _ hc',
    complexLambdaLength_neg_left D₂ D₁ hc.symm (by simpa using hc'.symm),
    complexLambdaLength_antisymm D₁ D₂ hc]

/-- Complex Ptolemy identity for four spin-decorated horospheres with pairwise distinct
centers. -/
theorem complexLambdaLength_ptolemy {D₁ D₂ D₃ D₄ : SpinDecoratedHorosphere}
    (h₁₂ : D₁.horosphere.center ≠ D₂.horosphere.center)
    (h₃₄ : D₃.horosphere.center ≠ D₄.horosphere.center)
    (h₂₃ : D₂.horosphere.center ≠ D₃.horosphere.center)
    (h₁₄ : D₁.horosphere.center ≠ D₄.horosphere.center)
    (h₁₃ : D₁.horosphere.center ≠ D₃.horosphere.center)
    (h₂₄ : D₂.horosphere.center ≠ D₄.horosphere.center) :
    complexLambdaLength D₁ D₂ h₁₂ * complexLambdaLength D₃ D₄ h₃₄ +
        complexLambdaLength D₂ D₃ h₂₃ * complexLambdaLength D₁ D₄ h₁₄ =
      complexLambdaLength D₁ D₃ h₁₃ * complexLambdaLength D₂ D₄ h₂₄ := by
  rw [complexLambdaLength_eq_spinorForm_horosphereToSpinor D₁ D₂ h₁₂,
    complexLambdaLength_eq_spinorForm_horosphereToSpinor D₃ D₄ h₃₄,
    complexLambdaLength_eq_spinorForm_horosphereToSpinor D₂ D₃ h₂₃,
    complexLambdaLength_eq_spinorForm_horosphereToSpinor D₁ D₄ h₁₄,
    complexLambdaLength_eq_spinorForm_horosphereToSpinor D₁ D₃ h₁₃,
    complexLambdaLength_eq_spinorForm_horosphereToSpinor D₂ D₄ h₂₄]
  exact spinorForm_plucker _ _ _ _

/-! ### Planar reduction and tangency criteria -/

/-- For two planar horocycles, `complexLambdaLength D₁ D₂ hc` is real (`im = 0`). -/
theorem complexLambdaLength_im_eq_zero_of_isPlanar {D₁ D₂ : SpinDecoratedHorosphere}
    (hp₁ : IsPlanarHorocycle D₁) (hp₂ : IsPlanarHorocycle D₂)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    (complexLambdaLength D₁ D₂ hc).im = 0 := by
  let α₁ := horosphereToSpinor D₁
  let α₂ := horosphereToSpinor D₂
  have hr₁ : α₁.1.1.im = 0 ∧ α₁.1.2.im = 0 :=
    (isPlanarHorocycle_spinorToHorosphere_iff α₁).mp
      ((spinorToHorosphere_horosphereToSpinor D₁).symm ▸ hp₁)
  have hr₂ : α₂.1.1.im = 0 ∧ α₂.1.2.im = 0 :=
    (isPlanarHorocycle_spinorToHorosphere_iff α₂).mp
      ((spinorToHorosphere_horosphereToSpinor D₂).symm ▸ hp₂)
  rw [complexLambdaLength_eq_spinorForm_horosphereToSpinor D₁ D₂ hc, spinorForm_apply]
  simp [α₁, α₂, hr₁.1, hr₁.2, hr₂.1, hr₂.2]

/-- For two planar horocycles, `|(complexLambdaLength D₁ D₂ hc).re|` equals
`Real.exp (Horosphere.signedDist D₁.horosphere D₂.horosphere hc / 2)`. -/
theorem abs_re_complexLambdaLength_of_isPlanar {D₁ D₂ : SpinDecoratedHorosphere}
    (hp₁ : IsPlanarHorocycle D₁) (hp₂ : IsPlanarHorocycle D₂)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    |(complexLambdaLength D₁ D₂ hc).re| =
      Real.exp (Horosphere.signedDist D₁.horosphere D₂.horosphere hc / 2) := by
  have him := complexLambdaLength_im_eq_zero_of_isPlanar hp₁ hp₂ hc
  have hnorm : ‖complexLambdaLength D₁ D₂ hc‖ = |(complexLambdaLength D₁ D₂ hc).re| := by
    have hcoe : complexLambdaLength D₁ D₂ hc = ((complexLambdaLength D₁ D₂ hc).re : ℂ) :=
      Complex.ext rfl him
    conv_lhs => rw [hcoe]
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [← hnorm, norm_complexLambdaLength]

/-- For two planar horocycles, `spinMismatch D₁ D₂ hc` equals `1` or `-1`. -/
theorem spinMismatch_eq_one_or_neg_one_of_isPlanar {D₁ D₂ : SpinDecoratedHorosphere}
    (hp₁ : IsPlanarHorocycle D₁) (hp₂ : IsPlanarHorocycle D₂)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    spinMismatch D₁ D₂ hc = 1 ∨ spinMismatch D₁ D₂ hc = -1 := by
  have him := complexLambdaLength_im_eq_zero_of_isPlanar hp₁ hp₂ hc
  rw [complexLambdaLength_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, mul_eq_zero] at him
  have hexp : Real.exp (Horosphere.signedDist D₁.horosphere D₂.horosphere hc / 2) ≠ 0 :=
    (Real.exp_pos _).ne'
  exact circle_eq_one_or_neg_one_of_im_eq_zero (him.resolve_left hexp)

/-- General metric tangency criterion: two spin-decorated horospheres with distinct centers have
tangent underlying horospheres if and only if `‖complexLambdaLength D₁ D₂ hc‖ = 1`. -/
theorem isTangent_iff_norm_complexLambdaLength_eq_one (D₁ D₂ : SpinDecoratedHorosphere)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    D₁.horosphere.IsTangent D₂.horosphere ↔ ‖complexLambdaLength D₁ D₂ hc‖ = 1 := by
  rw [norm_complexLambdaLength, Real.exp_eq_one_iff, div_eq_zero_iff,
    or_iff_left two_ne_zero, Horosphere.isTangent_def]
  exact ⟨fun ⟨_, h0⟩ ↦ h0, fun h0 ↦ ⟨hc, h0⟩⟩

/-- Planar tangency criterion: two planar horocycles with distinct centers have tangent
underlying horospheres if and only if `complexLambdaLength D₁ D₂ hc = 1 ∨ ... = -1`. -/
theorem isTangent_iff_complexLambdaLength_eq_one_or_neg_one {D₁ D₂ : SpinDecoratedHorosphere}
    (hp₁ : IsPlanarHorocycle D₁) (hp₂ : IsPlanarHorocycle D₂)
    (hc : D₁.horosphere.center ≠ D₂.horosphere.center) :
    D₁.horosphere.IsTangent D₂.horosphere ↔
      complexLambdaLength D₁ D₂ hc = 1 ∨ complexLambdaLength D₁ D₂ hc = -1 := by
  rw [isTangent_iff_norm_complexLambdaLength_eq_one D₁ D₂ hc, norm_complexLambdaLength,
    ← abs_re_complexLambdaLength_of_isPlanar hp₁ hp₂ hc, abs_eq zero_le_one]
  have him := complexLambdaLength_im_eq_zero_of_isPlanar hp₁ hp₂ hc
  constructor
  · rintro (h1 | h1)
    · left; exact Complex.ext h1 him
    · right; exact Complex.ext h1 (by simpa using him)
  · rintro (h1 | h1)
    · left; simp [h1]
    · right; simp [h1]

/-- General spinor tangency criterion: `(spinorToHorosphere α₁).horosphere` and
`(spinorToHorosphere α₂).horosphere` are tangent if and only if `‖spinorForm α₁.1 α₂.1‖ = 1`. -/
theorem isTangent_iff_norm_spinorForm_eq_one (α₁ α₂ : {α : ℂ × ℂ // α ≠ 0}) :
    (spinorToHorosphere α₁).horosphere.IsTangent (spinorToHorosphere α₂).horosphere ↔
      ‖spinorForm α₁.1 α₂.1‖ = 1 := by
  by_cases hc : (spinorToHorosphere α₁).horosphere.center =
      (spinorToHorosphere α₂).horosphere.center
  · have hzero : spinorForm α₁.1 α₂.1 = 0 := (spinorForm_eq_zero_iff_center_eq α₁ α₂).mpr hc
    constructor
    · intro ht; exact absurd hc ht.center_ne
    · intro h1; rw [hzero, norm_zero] at h1; norm_num at h1
  · rw [isTangent_iff_norm_complexLambdaLength_eq_one _ _ hc,
      complexLambdaLength_spinorToHorosphere α₁ α₂ hc]

/-- Planar spinor tangency criterion: for real nonzero spinors `α₁, α₂`, their horospheres are
tangent if and only if `|(spinorForm α₁.1 α₂.1).re| = 1`. -/
theorem isTangent_iff_abs_spinorForm_eq_one {α₁ α₂ : {α : ℂ × ℂ // α ≠ 0}}
    (h₁ : α₁.1.1.im = 0 ∧ α₁.1.2.im = 0) (h₂ : α₂.1.1.im = 0 ∧ α₂.1.2.im = 0) :
    (spinorToHorosphere α₁).horosphere.IsTangent (spinorToHorosphere α₂).horosphere ↔
      |(spinorForm α₁.1 α₂.1).re| = 1 := by
  have him : (spinorForm α₁.1 α₂.1).im = 0 := by
    simp [spinorForm_apply, h₁.1, h₁.2, h₂.1, h₂.2]
  have hnorm : ‖spinorForm α₁.1 α₂.1‖ = |(spinorForm α₁.1 α₂.1).re| := by
    have hcoe : spinorForm α₁.1 α₂.1 = ((spinorForm α₁.1 α₂.1).re : ℂ) :=
      Complex.ext rfl him
    conv_lhs => rw [hcoe]
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [isTangent_iff_norm_spinorForm_eq_one, hnorm]

/-- Signed unit spinor tangency criterion for real nonzero spinors `α₁, α₂`. -/
theorem isTangent_iff_spinorForm_eq_one_or_neg_one {α₁ α₂ : {α : ℂ × ℂ // α ≠ 0}}
    (h₁ : α₁.1.1.im = 0 ∧ α₁.1.2.im = 0) (h₂ : α₂.1.1.im = 0 ∧ α₂.1.2.im = 0) :
    (spinorToHorosphere α₁).horosphere.IsTangent (spinorToHorosphere α₂).horosphere ↔
      spinorForm α₁.1 α₂.1 = 1 ∨ spinorForm α₁.1 α₂.1 = -1 := by
  have him : (spinorForm α₁.1 α₂.1).im = 0 := by
    simp [spinorForm_apply, h₁.1, h₁.2, h₂.1, h₂.2]
  rw [isTangent_iff_abs_spinorForm_eq_one h₁ h₂, abs_eq zero_le_one]
  constructor
  · rintro (h | h)
    · left; exact Complex.ext h him
    · right; exact Complex.ext h (by simpa using him)
  · rintro (h | h)
    · left; rw [h]; simp
    · right; rw [h]; simp

end HyperbolicGeometry.UpperHalfSpace

end
