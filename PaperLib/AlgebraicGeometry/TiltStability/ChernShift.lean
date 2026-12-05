module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Exponential Chern-Character Shifts, Tilt Discriminants, and BMT Quadratic Forms

This module develops the domain-agnostic real-vector and calculus core of tilt-stability for
degree-truncated Chern character vectors `v : Fin 4 → ℝ` (`v 0, v 1, v 2, v 3` modeling
`H^n · ch_0, H^{n-1} · ch_1, H^{n-2} · ch_2, H^{n-3} · ch_3`):

1. **Exponential Chern character twist (`tiltShift`)**: the unipotent linear equivalence
   `tiltShift b : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)` sending `v` to `e^{-b} · v`, with its
   one-parameter group law `tiltShift_tiltShift`, inverse `(tiltShift b).symm = tiltShift (-b)`,
   and complete componentwise `@[simp]` API.
2. **Bogomolov and ε-discriminants, central charge, and tilt slope**: `bogomolovDisc`, `epsDisc`,
   their shift-invariance under `tiltShift`, `tiltCentralCharge`, `tiltSlope`, cross-product slope
   comparison lemmas, and the Lorentzian subadditivity inequality
   `√Δ̄_ε(u) + √Δ̄_ε(w) ≤ √Δ̄_ε(u + w)` for equal-slope positive-imaginary vectors when `ε ≤ α²`.
3. **BMT quadratic forms and Γ-BMT surplus identity**: `bmtQuadraticForm`, `epsBMTQuadraticForm`,
   and `gammaBMTForm`, the exact nonnegative algebraic surplus identity relating `gammaBMTForm` to
   `bmtQuadraticForm`, and the zero-slope quadratic-form reduction along the Bertram semicircle.
4. **Zero-slope hyperbola calculus and propagation**: explicit parameterization `zeroSlopeShift` of
   the zero-slope curve `ν_{√t, b(t)}(v) = 0`, its exact `HasDerivAt` laws for the shifted Chern
   coordinates and BMT defect functionals, and Mean-Value-Theorem monotonicity/propagation bounds.
5. **Slope-gap quadratic bounds and Bertram semicircle intersections**: sharp quadratic inequalities
   for the `(α, ε)` slope gap and exact intersection/separation criteria for Bertram semicircles
   and vertical walls in the `(β, α)` upper half-plane.
6. **Authentic nontrivial witnesses**: concrete numeric witnesses in `Fin 4 → ℝ` verifying shift
   invariance, strict `√Δ̄_ε` subadditivity, positive and negative sign separation for
   `bmtQuadraticForm`, and non-vacuity of the zero-slope hyperbola.

## Main declarations

- `AlgebraicGeometry.TiltStability.tiltShift`, `tiltShift_apply_zero`, `tiltShift_apply_one`,
  `tiltShift_apply_two`, `tiltShift_apply_three`, `tiltShift_zero`, `tiltShift_tiltShift`,
  `tiltShift_symm`, `tiltShift_add`, `tiltShift_smul`.
- `AlgebraicGeometry.TiltStability.bogomolovDisc`, `epsDisc`, `bogomolovDisc_tiltShift`,
  `epsDisc_tiltShift`, `tiltCentralCharge`, `tiltSlope`, `sqrt_epsDisc_add_le`,
  `epsDisc_le_epsDisc_add_left`, `epsDisc_le_epsDisc_add_right`, `epsDisc_add_nonneg`.
- `AlgebraicGeometry.TiltStability.bmtQuadraticForm`, `epsBMTQuadraticForm`, `gammaBMTForm`,
  `gammaBMTForm_sub_bmtQuadraticForm`, `bmtQuadraticForm_nonneg_imp_gammaBMTForm_nonneg`,
  `epsBMTQuadraticForm_of_zero_slope_bound`, `bmtQuadraticForm_of_zero_slope_bound`.
- `AlgebraicGeometry.TiltStability.zeroSlopeShift`, `zeroSlopeV1`, `hasDerivAt_zeroSlopeV1`,
  `hasDerivAt_zeroSlopeShift`, `hasDerivAt_zeroSlopeDefect`, `hasDerivAt_zeroSlopeGammaDefect`,
  `zeroSlopeDefect_propagate_le`, `zeroSlopeDefect_propagate_ge`, `zeroSlopeGammaDefect_antitoneOn`.
- `AlgebraicGeometry.TiltStability.slopeGap_upper_of_quadratic`,
  `slopeGap_lower_of_quadratic`, `bertramSemicircleSq`,
  `bertramSemicircle_tiltShift_eq_zero`, `exists_bertramSemicircle_intersection`,
  `exists_bertramSemicircle_vertical_intersection`.
- `AlgebraicGeometry.TiltStability.tiltShift_nontrivial_witness`,
  `sqrt_epsDisc_strict_subadd_witness`, `bmtQuadraticForm_sign_separation_witness`,
  `zeroSlopeShift_nontrivial_witness`.
-/

@[expose] public section

namespace AlgebraicGeometry.TiltStability

/-! ### Section 1: Exponential Chern Character Twist `tiltShift` -/

section TiltShift

/-- The exponential Chern-character shift `e^{-b} · v` on degree-truncated real Chern vectors
`Fin 4 → ℝ`, sending `(v₀, v₁, v₂, v₃)` to
`(v₀, v₁ - b v₀, v₂ - b v₁ + (b² / 2) v₀, v₃ - b v₂ + (b² / 2) v₁ - (b³ / 6) v₀)`. -/
noncomputable def tiltShift (b : ℝ) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v
    | ⟨0, _⟩ => v 0
    | ⟨1, _⟩ => v 1 - b * v 0
    | ⟨2, _⟩ => v 2 - b * v 1 + (b ^ 2 / 2) * v 0
    | ⟨3, _⟩ => v 3 - b * v 2 + (b ^ 2 / 2) * v 1 - (b ^ 3 / 6) * v 0
  map_add' u w := by ext i; fin_cases i <;> simp only [Pi.add_apply] <;> ring
  map_smul' c v := by
    ext i; fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring
  invFun v
    | ⟨0, _⟩ => v 0
    | ⟨1, _⟩ => v 1 - (-b) * v 0
    | ⟨2, _⟩ => v 2 - (-b) * v 1 + ((-b) ^ 2 / 2) * v 0
    | ⟨3, _⟩ => v 3 - (-b) * v 2 + ((-b) ^ 2 / 2) * v 1 - ((-b) ^ 3 / 6) * v 0
  left_inv v := by
    ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  right_inv v := by
    ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- Componentwise unfolding equation for `tiltShift`. -/
lemma tiltShift_def (b : ℝ) (v : Fin 4 → ℝ) (i : Fin 4) :
    tiltShift b v i = match i with
      | ⟨0, _⟩ => v 0 | ⟨1, _⟩ => v 1 - b * v 0
      | ⟨2, _⟩ => v 2 - b * v 1 + (b ^ 2 / 2) * v 0
      | ⟨3, _⟩ => v 3 - b * v 2 + (b ^ 2 / 2) * v 1 - (b ^ 3 / 6) * v 0 := by fin_cases i <;> rfl

@[simp, grind =] lemma tiltShift_apply_zero (b : ℝ) (v : Fin 4 → ℝ) : tiltShift b v 0 = v 0 := rfl

@[simp, grind =] lemma tiltShift_apply_one (b : ℝ) (v : Fin 4 → ℝ) :
    tiltShift b v 1 = v 1 - b * v 0 := rfl

@[simp, grind =] lemma tiltShift_apply_two (b : ℝ) (v : Fin 4 → ℝ) :
    tiltShift b v 2 = v 2 - b * v 1 + (b ^ 2 / 2) * v 0 := rfl

@[simp, grind =] lemma tiltShift_apply_three (b : ℝ) (v : Fin 4 → ℝ) :
    tiltShift b v 3 = v 3 - b * v 2 + (b ^ 2 / 2) * v 1 - (b ^ 3 / 6) * v 0 := rfl

@[simp, grind =] lemma tiltShift_zero (v : Fin 4 → ℝ) : tiltShift 0 v = v := by
  ext i; fin_cases i
  · exact tiltShift_apply_zero 0 v
  · rw [Fin.mk_one, tiltShift_apply_one]; ring
  · change tiltShift 0 v 2 = v 2; rw [tiltShift_apply_two]; ring
  · change tiltShift 0 v 3 = v 3; rw [tiltShift_apply_three]; ring

@[simp, grind =] lemma tiltShift_tiltShift (b₁ b₂ : ℝ) (v : Fin 4 → ℝ) :
    tiltShift b₁ (tiltShift b₂ v) = tiltShift (b₁ + b₂) v := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, tiltShift_apply_zero]
  · simp only [Fin.mk_one, tiltShift_apply_one, tiltShift_apply_zero]; ring
  · change tiltShift b₁ (tiltShift b₂ v) 2 = tiltShift (b₁ + b₂) v 2
    simp only [tiltShift_apply_two, tiltShift_apply_one, tiltShift_apply_zero]; ring
  · change tiltShift b₁ (tiltShift b₂ v) 3 = tiltShift (b₁ + b₂) v 3
    simp only [tiltShift_apply_three, tiltShift_apply_two, tiltShift_apply_one,
      tiltShift_apply_zero]; ring

@[simp] lemma tiltShift_symm (b : ℝ) : (tiltShift b).symm = tiltShift (-b) := by
  ext v i; fin_cases i <;> rfl

@[simp] lemma tiltShift_add (b : ℝ) (u w : Fin 4 → ℝ) :
    tiltShift b (u + w) = tiltShift b u + tiltShift b w := map_add (tiltShift b) u w

lemma tiltShift_smul (b c : ℝ) (v : Fin 4 → ℝ) :
    tiltShift b (c • v) = c • tiltShift b v := map_smul (tiltShift b) c v

@[simp] lemma tiltShift_apply_zero_vec (b : ℝ) : tiltShift b 0 = 0 := map_zero (tiltShift b)

@[simp] lemma tiltShift_neg (b : ℝ) (v : Fin 4 → ℝ) :
    tiltShift b (-v) = -tiltShift b v := map_neg (tiltShift b) v

@[simp] lemma tiltShift_sub (b : ℝ) (u w : Fin 4 → ℝ) :
    tiltShift b (u - w) = tiltShift b u - tiltShift b w := map_sub (tiltShift b) u w

end TiltShift

/-! ### Section 2: Discriminants, Central Charge, Tilt Slope, and √Δ̄_ε Subadditivity -/

section DiscriminantAndSlope

/-- The Bogomolov discriminant `Δ̄(v) = v₁² - 2 v₀ v₂` of a Chern vector `v : Fin 4 → ℝ`. -/
def bogomolovDisc (v : Fin 4 → ℝ) : ℝ := (v 1) ^ 2 - 2 * v 0 * v 2

lemma bogomolovDisc_def (v : Fin 4 → ℝ) : bogomolovDisc v = (v 1) ^ 2 - 2 * v 0 * v 2 := rfl

/-- The `ε`-shifted Bogomolov discriminant `Δ̄_ε(v) = v₁² - 2 v₀ v₂ + ε v₀²`. -/
def epsDisc (ε : ℝ) (v : Fin 4 → ℝ) : ℝ := bogomolovDisc v + ε * (v 0) ^ 2

lemma epsDisc_def (ε : ℝ) (v : Fin 4 → ℝ) : epsDisc ε v = bogomolovDisc v + ε * (v 0) ^ 2 := rfl

@[simp, grind =] lemma epsDisc_zero (v : Fin 4 → ℝ) : epsDisc 0 v = bogomolovDisc v := by
  simp only [epsDisc_def, zero_mul, add_zero]

@[simp, grind =] lemma bogomolovDisc_tiltShift (b : ℝ) (v : Fin 4 → ℝ) :
    bogomolovDisc (tiltShift b v) = bogomolovDisc v := by
  simp only [bogomolovDisc_def, tiltShift_apply_zero, tiltShift_apply_one, tiltShift_apply_two]
  ring

@[simp, grind =] lemma epsDisc_tiltShift (ε b : ℝ) (v : Fin 4 → ℝ) :
    epsDisc ε (tiltShift b v) = epsDisc ε v := by
  simp only [epsDisc_def, bogomolovDisc_tiltShift, tiltShift_apply_zero]

@[simp] lemma bogomolovDisc_smul (c : ℝ) (v : Fin 4 → ℝ) :
    bogomolovDisc (c • v) = c ^ 2 * bogomolovDisc v := by
  simp only [bogomolovDisc_def, Pi.smul_apply, smul_eq_mul]; ring

@[simp] lemma epsDisc_smul (ε c : ℝ) (v : Fin 4 → ℝ) :
    epsDisc ε (c • v) = c ^ 2 * epsDisc ε v := by
  simp only [epsDisc_def, bogomolovDisc_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- The tilt central charge `Z_{α, b}(v) = -(v₂^b - (α²/2) v₀^b) + i · v₁^b`. -/
noncomputable def tiltCentralCharge (α b : ℝ) (v : Fin 4 → ℝ) : ℂ :=
  ⟨-(tiltShift b v 2 - (α ^ 2 / 2) * tiltShift b v 0), tiltShift b v 1⟩

lemma tiltCentralCharge_def (α b : ℝ) (v : Fin 4 → ℝ) :
    tiltCentralCharge α b v =
      ⟨-(tiltShift b v 2 - (α ^ 2 / 2) * tiltShift b v 0), tiltShift b v 1⟩ := rfl

@[simp, grind =] lemma tiltCentralCharge_re (α b : ℝ) (v : Fin 4 → ℝ) :
    (tiltCentralCharge α b v).re = -(tiltShift b v 2 - (α ^ 2 / 2) * tiltShift b v 0) := rfl

@[simp, grind =] lemma tiltCentralCharge_im (α b : ℝ) (v : Fin 4 → ℝ) :
    (tiltCentralCharge α b v).im = tiltShift b v 1 := rfl

@[simp] lemma tiltCentralCharge_add (α b : ℝ) (u w : Fin 4 → ℝ) :
    tiltCentralCharge α b (u + w) = tiltCentralCharge α b u + tiltCentralCharge α b w := by
  apply Complex.ext
  · simp only [tiltCentralCharge_re, Complex.add_re, tiltShift_add, Pi.add_apply]; ring
  · simp only [tiltCentralCharge_im, Complex.add_im, tiltShift_add, Pi.add_apply]

@[simp] lemma tiltCentralCharge_smul (α b c : ℝ) (v : Fin 4 → ℝ) :
    tiltCentralCharge α b (c • v) = (c : ℂ) * tiltCentralCharge α b v := by
  apply Complex.ext <;> simp only [tiltCentralCharge_re, tiltCentralCharge_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, tiltShift_smul, Pi.smul_apply,
    smul_eq_mul] <;> ring

/-- The tilt slope `ν_{α, b}(v) = (v₂^b - (α² / 2) v₀^b) / v₁^b` (guarded by `v₁^b > 0` in
comparison lemmas). -/
noncomputable def tiltSlope (α b : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  (tiltShift b v 2 - (α ^ 2 / 2) * tiltShift b v 0) / tiltShift b v 1

lemma tiltSlope_def (α b : ℝ) (v : Fin 4 → ℝ) :
    tiltSlope α b v = (tiltShift b v 2 - (α ^ 2 / 2) * tiltShift b v 0) / tiltShift b v 1 := rfl

lemma tiltSlope_le_iff {α b : ℝ} {u w : Fin 4 → ℝ}
    (hu : 0 < tiltShift b u 1) (hw : 0 < tiltShift b w 1) :
    tiltSlope α b u ≤ tiltSlope α b w ↔
      (tiltShift b u 2 - (α ^ 2 / 2) * tiltShift b u 0) * tiltShift b w 1 ≤
        (tiltShift b w 2 - (α ^ 2 / 2) * tiltShift b w 0) * tiltShift b u 1 := by
  rw [tiltSlope_def, tiltSlope_def, div_le_div_iff₀ hu hw]

lemma tiltSlope_lt_iff {α b : ℝ} {u w : Fin 4 → ℝ}
    (hu : 0 < tiltShift b u 1) (hw : 0 < tiltShift b w 1) :
    tiltSlope α b u < tiltSlope α b w ↔
      (tiltShift b u 2 - (α ^ 2 / 2) * tiltShift b u 0) * tiltShift b w 1 <
        (tiltShift b w 2 - (α ^ 2 / 2) * tiltShift b w 0) * tiltShift b u 1 := by
  rw [tiltSlope_def, tiltSlope_def, div_lt_div_iff₀ hu hw]

lemma tiltSlope_eq_iff {α b : ℝ} {u w : Fin 4 → ℝ}
    (hu : 0 < tiltShift b u 1) (hw : 0 < tiltShift b w 1) :
    tiltSlope α b u = tiltSlope α b w ↔
      (tiltShift b u 2 - (α ^ 2 / 2) * tiltShift b u 0) * tiltShift b w 1 =
        (tiltShift b w 2 - (α ^ 2 / 2) * tiltShift b w 0) * tiltShift b u 1 := by
  rw [tiltSlope_def, tiltSlope_def, div_eq_div_iff hu.ne' hw.ne']

/-- Vanishing criterion for `tiltSlope α b v` when `tiltShift b v 1 ≠ 0`. -/
lemma tiltSlope_eq_zero_iff {α b : ℝ} {v : Fin 4 → ℝ} (hv : tiltShift b v 1 ≠ 0) :
    tiltSlope α b v = 0 ↔ tiltShift b v 2 = (α ^ 2 / 2) * tiltShift b v 0 := by
  rw [tiltSlope_def, div_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hv, Or.inl⟩

/-- Shifting a vector `v` of slope `μ = tiltSlope α b v` by `b' = b + μ` and `α' = √(α² + μ²)`
produces zero shifted slope numerator: `v₂^{b+μ} - ((α² + μ²)/2) v₀^{b+μ} = 0`. -/
lemma tiltSlope_tiltShift_eq_zero_of_bertram {α b μ : ℝ} {v : Fin 4 → ℝ}
    (hμ : tiltShift b v 2 - (α ^ 2 / 2) * tiltShift b v 0 = μ * tiltShift b v 1) :
    tiltShift (b + μ) v 2 - ((α ^ 2 + μ ^ 2) / 2) * tiltShift (b + μ) v 0 = 0 := by
  rw [add_comm b μ, ← tiltShift_tiltShift, tiltShift_apply_two]
  simp only [tiltShift_apply_zero] at hμ ⊢
  linarith

/-- Lorentzian polarization identity: for vectors `u, w` of equal `(α, b)`-slope, the cross term
in `Δ̄_ε(u + w) - Δ̄_ε(u) - Δ̄_ε(w)` decomposes into a weighted sum of `Δ̄_ε(u)`, `Δ̄_ε(w)`, and an
`(α² - ε)`-scaled determinant square. -/
theorem epsDisc_bilinear_identity {ε α b : ℝ} {u w : Fin 4 → ℝ}
    (heq : (tiltShift b u 2 - (α ^ 2 / 2) * tiltShift b u 0) * tiltShift b w 1 =
      (tiltShift b w 2 - (α ^ 2 / 2) * tiltShift b w 0) * tiltShift b u 1) :
    tiltShift b u 1 * tiltShift b w 1 *
        (epsDisc ε (u + w) - epsDisc ε u - epsDisc ε w) =
      (tiltShift b w 1) ^ 2 * epsDisc ε u + (tiltShift b u 1) ^ 2 * epsDisc ε w +
        (α ^ 2 - ε) * (tiltShift b u 0 * tiltShift b w 1 - tiltShift b w 0 * tiltShift b u 1) ^ 2
          := by
  rw [← epsDisc_tiltShift ε b (u + w), ← epsDisc_tiltShift ε b u, ← epsDisc_tiltShift ε b w,
    tiltShift_add]
  simp only [epsDisc_def, bogomolovDisc_def, Pi.add_apply]
  have hlin : (tiltShift b u 2 * tiltShift b w 1 - tiltShift b w 2 * tiltShift b u 1) =
      (α ^ 2 / 2) * (tiltShift b u 0 * tiltShift b w 1 - tiltShift b w 0 * tiltShift b u 1) := by
    linarith
  have hmul :
      2 * (tiltShift b u 0 * tiltShift b w 2 + tiltShift b w 0 * tiltShift b u 2) *
          (tiltShift b u 1 * tiltShift b w 1) =
        2 * tiltShift b u 0 * tiltShift b u 2 * (tiltShift b w 1) ^ 2 +
          2 * tiltShift b w 0 * tiltShift b w 2 * (tiltShift b u 1) ^ 2 -
          2 * (tiltShift b u 0 * tiltShift b w 1 - tiltShift b w 0 * tiltShift b u 1) *
            (tiltShift b u 2 * tiltShift b w 1 - tiltShift b w 2 * tiltShift b u 1) := by
    ring
  rw [hlin] at hmul
  nlinarith

/-- Lorentzian subadditivity of `√Δ̄_ε`: for two vectors `u, w : Fin 4 → ℝ` with positive shifted
first coordinates `v₁^b > 0`, equal `(α, b)`-slope, nonnegative `ε`-discriminants, and `ε ≤ α²`,
we have `√(Δ̄_ε(u)) + √(Δ̄_ε(w)) ≤ √(Δ̄_ε(u + w))`. -/
theorem sqrt_epsDisc_add_le {ε α b : ℝ} {u w : Fin 4 → ℝ}
    (hu₁ : 0 < tiltShift b u 1) (hw₁ : 0 < tiltShift b w 1)
    (heq : (tiltShift b u 2 - (α ^ 2 / 2) * tiltShift b u 0) * tiltShift b w 1 =
      (tiltShift b w 2 - (α ^ 2 / 2) * tiltShift b w 0) * tiltShift b u 1)
    (hdu : 0 ≤ epsDisc ε u) (hdw : 0 ≤ epsDisc ε w) (hε : ε ≤ α ^ 2) :
    Real.sqrt (epsDisc ε u) + Real.sqrt (epsDisc ε w) ≤ Real.sqrt (epsDisc ε (u + w)) := by
  have hid := epsDisc_bilinear_identity (ε := ε) heq
  have hprod : 0 < tiltShift b u 1 * tiltShift b w 1 := mul_pos hu₁ hw₁
  have hextra : 0 ≤ (α ^ 2 - ε) *
      (tiltShift b u 0 * tiltShift b w 1 - tiltShift b w 0 * tiltShift b u 1) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hε) (sq_nonneg _)
  have hsu : (Real.sqrt (epsDisc ε u)) ^ 2 = epsDisc ε u := Real.sq_sqrt hdu
  have hsw : (Real.sqrt (epsDisc ε w)) ^ 2 = epsDisc ε w := Real.sq_sqrt hdw
  have ham : 2 * (tiltShift b u 1 * tiltShift b w 1) *
      (Real.sqrt (epsDisc ε u) * Real.sqrt (epsDisc ε w)) ≤
      (tiltShift b w 1) ^ 2 * epsDisc ε u + (tiltShift b u 1) ^ 2 * epsDisc ε w := by
    nlinarith [sq_nonneg (tiltShift b w 1 * Real.sqrt (epsDisc ε u) -
      tiltShift b u 1 * Real.sqrt (epsDisc ε w))]
  have hcross : 2 * (Real.sqrt (epsDisc ε u) * Real.sqrt (epsDisc ε w)) ≤
      epsDisc ε (u + w) - epsDisc ε u - epsDisc ε w := by nlinarith
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- Nonnegativity of `epsDisc ε (u + w)` for equal-slope positive-imaginary summands with
`0 ≤ epsDisc ε u`, `0 ≤ epsDisc ε w`, and `ε ≤ α²`. -/
theorem epsDisc_add_nonneg {ε α b : ℝ} {u w : Fin 4 → ℝ}
    (hu₁ : 0 < tiltShift b u 1) (hw₁ : 0 < tiltShift b w 1)
    (heq : (tiltShift b u 2 - (α ^ 2 / 2) * tiltShift b u 0) * tiltShift b w 1 =
      (tiltShift b w 2 - (α ^ 2 / 2) * tiltShift b w 0) * tiltShift b u 1)
    (hdu : 0 ≤ epsDisc ε u) (hdw : 0 ≤ epsDisc ε w) (hε : ε ≤ α ^ 2) :
    0 ≤ epsDisc ε (u + w) := by
  have hid := epsDisc_bilinear_identity (ε := ε) heq
  have hprod : 0 < tiltShift b u 1 * tiltShift b w 1 := mul_pos hu₁ hw₁
  have hnonneg : 0 ≤ (tiltShift b w 1) ^ 2 * epsDisc ε u + (tiltShift b u 1) ^ 2 * epsDisc ε w +
      (α ^ 2 - ε) * (tiltShift b u 0 * tiltShift b w 1 - tiltShift b w 0 * tiltShift b u 1) ^ 2 :=
    add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) hdu) (mul_nonneg (sq_nonneg _) hdw))
      (mul_nonneg (sub_nonneg.mpr hε) (sq_nonneg _))
  nlinarith

/-- Left monotonicity `epsDisc ε u ≤ epsDisc ε (u + w)` under the equal-slope hypothesis. -/
theorem epsDisc_le_epsDisc_add_left {ε α b : ℝ} {u w : Fin 4 → ℝ}
    (hu₁ : 0 < tiltShift b u 1) (hw₁ : 0 < tiltShift b w 1)
    (heq : (tiltShift b u 2 - (α ^ 2 / 2) * tiltShift b u 0) * tiltShift b w 1 =
      (tiltShift b w 2 - (α ^ 2 / 2) * tiltShift b w 0) * tiltShift b u 1)
    (hdu : 0 ≤ epsDisc ε u) (hdw : 0 ≤ epsDisc ε w) (hε : ε ≤ α ^ 2) :
    epsDisc ε u ≤ epsDisc ε (u + w) := by
  have hle : Real.sqrt (epsDisc ε u) ≤ Real.sqrt (epsDisc ε (u + w)) :=
    le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      (sqrt_epsDisc_add_le hu₁ hw₁ heq hdu hdw hε)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rwa [Real.sq_sqrt hdu, Real.sq_sqrt (epsDisc_add_nonneg hu₁ hw₁ heq hdu hdw hε)] at hsq

/-- Right monotonicity `epsDisc ε w ≤ epsDisc ε (u + w)` under the equal-slope hypothesis. -/
theorem epsDisc_le_epsDisc_add_right {ε α b : ℝ} {u w : Fin 4 → ℝ}
    (hu₁ : 0 < tiltShift b u 1) (hw₁ : 0 < tiltShift b w 1)
    (heq : (tiltShift b u 2 - (α ^ 2 / 2) * tiltShift b u 0) * tiltShift b w 1 =
      (tiltShift b w 2 - (α ^ 2 / 2) * tiltShift b w 0) * tiltShift b u 1)
    (hdu : 0 ≤ epsDisc ε u) (hdw : 0 ≤ epsDisc ε w) (hε : ε ≤ α ^ 2) :
    epsDisc ε w ≤ epsDisc ε (u + w) := by
  rw [add_comm u w]
  exact epsDisc_le_epsDisc_add_left hw₁ hu₁ heq.symm hdw hdu hε

end DiscriminantAndSlope

/-! ### Section 3: BMT Quadratic Forms, Γ-BMT Surplus Identity, and Zero-Slope Reduction -/

section BMTQuadraticForms

/-- The BMT quadratic form with square-root discriminant correction:
`Q^C_{α, b}(v) = α² Δ̄(v) + 4 (v₂^b)² - 6 v₁^b (v₃^b - C √(Δ̄(v)))`. -/
noncomputable def bmtQuadraticForm (C α b : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  α ^ 2 * bogomolovDisc v + 4 * (tiltShift b v 2) ^ 2 -
    6 * tiltShift b v 1 * (tiltShift b v 3 - C * Real.sqrt (bogomolovDisc v))

lemma bmtQuadraticForm_def (C α b : ℝ) (v : Fin 4 → ℝ) :
    bmtQuadraticForm C α b v = α ^ 2 * bogomolovDisc v + 4 * (tiltShift b v 2) ^ 2 -
      6 * tiltShift b v 1 * (tiltShift b v 3 - C * Real.sqrt (bogomolovDisc v)) := rfl

/-- The `ε`-twisted BMT quadratic form:
`(α² - ε) Δ̄_ε(v) + 4 (v₂^b - (ε/2) v₀^b)² - 6 v₁^b (v₃^b - (ε/2) v₁^b) + 6 C v₁^b √(Δ̄_ε(v))`. -/
noncomputable def epsBMTQuadraticForm (ε C α b : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  (α ^ 2 - ε) * epsDisc ε v + 4 * (tiltShift b v 2 - (ε / 2) * tiltShift b v 0) ^ 2 -
    6 * tiltShift b v 1 * (tiltShift b v 3 - (ε / 2) * tiltShift b v 1) +
    6 * C * tiltShift b v 1 * Real.sqrt (epsDisc ε v)

lemma epsBMTQuadraticForm_def (ε C α b : ℝ) (v : Fin 4 → ℝ) :
    epsBMTQuadraticForm ε C α b v = (α ^ 2 - ε) * epsDisc ε v +
      4 * (tiltShift b v 2 - (ε / 2) * tiltShift b v 0) ^ 2 -
      6 * tiltShift b v 1 * (tiltShift b v 3 - (ε / 2) * tiltShift b v 1) +
      6 * C * tiltShift b v 1 * Real.sqrt (epsDisc ε v) := rfl

@[simp, grind =] lemma epsBMTQuadraticForm_zero (C α b : ℝ) (v : Fin 4 → ℝ) :
    epsBMTQuadraticForm 0 C α b v = bmtQuadraticForm C α b v := by
  simp only [epsBMTQuadraticForm_def, bmtQuadraticForm_def, epsDisc_zero]; ring

/-- The `Γ`-BMT quadratic form for `Γ = C H^{n-1}`:
`Q^{Γ}_{α, b}(v) = α² (Δ̄(v) + 3 C (v₀^b)²) + 2 v₂^b (2 v₂^b - 3 C v₀^b) - 6 v₁^b (v₃^b - C v₁^b)`.
-/
noncomputable def gammaBMTForm (C α b : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  α ^ 2 * (bogomolovDisc v + 3 * C * (tiltShift b v 0) ^ 2) +
    2 * tiltShift b v 2 * (2 * tiltShift b v 2 - 3 * C * tiltShift b v 0) -
    6 * tiltShift b v 1 * (tiltShift b v 3 - C * tiltShift b v 1)

lemma gammaBMTForm_def (C α b : ℝ) (v : Fin 4 → ℝ) :
    gammaBMTForm C α b v = α ^ 2 * (bogomolovDisc v + 3 * C * (tiltShift b v 0) ^ 2) +
      2 * tiltShift b v 2 * (2 * tiltShift b v 2 - 3 * C * tiltShift b v 0) -
      6 * tiltShift b v 1 * (tiltShift b v 3 - C * tiltShift b v 1) := rfl

/-- Exact algebraic surplus identity between `gammaBMTForm` and `bmtQuadraticForm`:
`Q^Γ_{α, b}(v) - Q^C_{α, b}(v) = 3 C (α² (v₀^b)² + (v₁^b - √(Δ̄(v)))²)` whenever `0 ≤ Δ̄(v)`. -/
theorem gammaBMTForm_sub_bmtQuadraticForm {C α b : ℝ} {v : Fin 4 → ℝ}
    (hΔ : 0 ≤ bogomolovDisc v) :
    gammaBMTForm C α b v - bmtQuadraticForm C α b v =
      3 * C * (α ^ 2 * (tiltShift b v 0) ^ 2 +
        (tiltShift b v 1 - Real.sqrt (bogomolovDisc v)) ^ 2) := by
  have hsq : (Real.sqrt (bogomolovDisc v)) ^ 2 = bogomolovDisc v := Real.sq_sqrt hΔ
  have hdisc : bogomolovDisc v =
      (tiltShift b v 1) ^ 2 - 2 * tiltShift b v 0 * tiltShift b v 2 := by
    rw [← bogomolovDisc_tiltShift b v, bogomolovDisc_def]
  rw [gammaBMTForm_def, bmtQuadraticForm_def]
  have hkey : 3 * C * ((tiltShift b v 1) ^ 2 - 2 * tiltShift b v 0 * tiltShift b v 2) =
      3 * C * (Real.sqrt (bogomolovDisc v)) ^ 2 := by rw [hsq, hdisc]
  linarith

/-- Nonnegativity of `bmtQuadraticForm` implies nonnegativity of `gammaBMTForm` whenever `0 ≤ C`
and `0 ≤ bogomolovDisc v`. -/
theorem bmtQuadraticForm_nonneg_imp_gammaBMTForm_nonneg {C α b : ℝ} {v : Fin 4 → ℝ}
    (hC : 0 ≤ C) (hΔ : 0 ≤ bogomolovDisc v) (hQ : 0 ≤ bmtQuadraticForm C α b v) :
    0 ≤ gammaBMTForm C α b v := by
  have hdiff := gammaBMTForm_sub_bmtQuadraticForm (C := C) (α := α) (b := b) hΔ
  have hsurplus : 0 ≤ 3 * C * (α ^ 2 * (tiltShift b v 0) ^ 2 +
      (tiltShift b v 1 - Real.sqrt (bogomolovDisc v)) ^ 2) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  linarith

/-- Exact shift identity expressing `epsBMTQuadraticForm` at `(α, b)` in terms of the zero-slope
defect at the Bertram vertex `(α', b') = (√(α² + μ²), b + μ)` where `μ = ν_{α, b}(v)`. -/
theorem epsBMTQuadraticForm_identity {ε C α b μ : ℝ} {v : Fin 4 → ℝ}
    (hμ : tiltShift b v 2 - (α ^ 2 / 2) * tiltShift b v 0 = μ * tiltShift b v 1) :
    epsBMTQuadraticForm ε C α b v =
      6 * tiltShift b v 1 *
        (((α ^ 2 + μ ^ 2 + 2 * ε) / 6) * tiltShift (b + μ) v 1 +
          C * Real.sqrt (epsDisc ε v) - tiltShift (b + μ) v 3) := by
  rw [epsBMTQuadraticForm_def, ← epsDisc_tiltShift ε b v, epsDisc_def, bogomolovDisc_def]
  have h1 : tiltShift (b + μ) v 1 = tiltShift b v 1 - μ * tiltShift b v 0 := by
    rw [add_comm b μ, ← tiltShift_tiltShift, tiltShift_apply_one]
  have h3 : tiltShift (b + μ) v 3 = tiltShift b v 3 - μ * tiltShift b v 2 +
      (μ ^ 2 / 2) * tiltShift b v 1 - (μ ^ 3 / 6) * tiltShift b v 0 := by
    rw [add_comm b μ, ← tiltShift_tiltShift, tiltShift_apply_three]
  have hv2 : tiltShift b v 2 = (α ^ 2 / 2) * tiltShift b v 0 + μ * tiltShift b v 1 := by linarith
  rw [h1, h3, hv2]; ring

/-- Zero-slope quadratic-form reduction (general `ε`-twisted case): if `v₁^b ≥ 0`, `ε ≤ α²`,
`0 ≤ Δ̄_ε(v)`, and either `v₁^b = 0` or the Bertram zero-slope shift satisfies
`v₃^{b+μ} - ((α² + μ² + 2ε)/6) v₁^{b+μ} ≤ C √(Δ̄_ε(v))`, then `epsBMTQuadraticForm ε C α b v ≥ 0`.
-/
theorem epsBMTQuadraticForm_of_zero_slope_bound {ε C α b : ℝ} {v : Fin 4 → ℝ}
    (hv₁ : 0 ≤ tiltShift b v 1) (hε : ε ≤ α ^ 2) (hΔ : 0 ≤ epsDisc ε v)
    (hbound : 0 < tiltShift b v 1 →
      let μ := tiltSlope α b v
      tiltShift (b + μ) v 3 - ((α ^ 2 + μ ^ 2 + 2 * ε) / 6) * tiltShift (b + μ) v 1 ≤
        C * Real.sqrt (epsDisc ε v)) :
    0 ≤ epsBMTQuadraticForm ε C α b v := by
  rcases hv₁.eq_or_lt with hv0 | hvpos
  · rw [epsBMTQuadraticForm_def, ← hv0]
    have h1 : 0 ≤ (α ^ 2 - ε) * epsDisc ε v := mul_nonneg (sub_nonneg.mpr hε) hΔ
    have h2 : 0 ≤ 4 * (tiltShift b v 2 - ε / 2 * tiltShift b v 0) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  · have hμ : tiltShift b v 2 - (α ^ 2 / 2) * tiltShift b v 0 =
        tiltSlope α b v * tiltShift b v 1 := by
      rw [tiltSlope_def, div_mul_cancel₀ _ hvpos.ne']
    rw [epsBMTQuadraticForm_identity (C := C) hμ]
    have hle := hbound hvpos
    nlinarith

/-- Characteristic-zero (`ε = 0`) specialization of `epsBMTQuadraticForm_of_zero_slope_bound`. -/
theorem bmtQuadraticForm_of_zero_slope_bound {C α b : ℝ} {v : Fin 4 → ℝ}
    (hv₁ : 0 ≤ tiltShift b v 1) (hΔ : 0 ≤ bogomolovDisc v)
    (hbound : 0 < tiltShift b v 1 →
      let μ := tiltSlope α b v
      tiltShift (b + μ) v 3 - ((α ^ 2 + μ ^ 2) / 6) * tiltShift (b + μ) v 1 ≤
        C * Real.sqrt (bogomolovDisc v)) :
    0 ≤ bmtQuadraticForm C α b v := by
  rw [← epsBMTQuadraticForm_zero]
  refine epsBMTQuadraticForm_of_zero_slope_bound hv₁ (sq_nonneg α) (by simpa using hΔ) ?_
  intro hpos; simpa using hbound hpos

end BMTQuadraticForms

/-! ### Section 4: Zero-Slope Hyperbola Calculus and Propagation -/

section HyperbolaPropagation

/-- Positive shifted `v₁`-coordinate along the zero-slope hyperbola `ν_{√t, b(t)}(v) = 0`:
`v₁(t) = √(Δ̄_ε(v) + (t - ε) v₀²)`. -/
noncomputable def zeroSlopeV1 (ε : ℝ) (v : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (epsDisc ε v + (t - ε) * (v 0) ^ 2)

lemma zeroSlopeV1_def (ε : ℝ) (v : Fin 4 → ℝ) (t : ℝ) :
    zeroSlopeV1 ε v t = Real.sqrt (epsDisc ε v + (t - ε) * (v 0) ^ 2) := rfl

/-- The shift parameter `b(t)` along the zero-slope hyperbola `ν_{√t, b(t)}(v) = 0`, defined as
`(v₁ - v₁(t)) / v₀` when `v₀ ≠ 0` and constantly `b₀` when `v₀ = 0`. -/
noncomputable def zeroSlopeShift (ε b₀ : ℝ) (v : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  if v 0 = 0 then b₀ else (v 1 - zeroSlopeV1 ε v t) / v 0

lemma zeroSlopeShift_def (ε b₀ : ℝ) (v : Fin 4 → ℝ) (t : ℝ) :
    zeroSlopeShift ε b₀ v t = if v 0 = 0 then b₀ else (v 1 - zeroSlopeV1 ε v t) / v 0 := rfl

lemma zeroSlopeV1_pos {ε t : ℝ} {v : Fin 4 → ℝ}
    (hpos : 0 < epsDisc ε v + (t - ε) * (v 0) ^ 2) : 0 < zeroSlopeV1 ε v t :=
  Real.sqrt_pos.mpr hpos

lemma sqrt_epsDisc_le_zeroSlopeV1 {ε t : ℝ} {v : Fin 4 → ℝ} (ht : ε ≤ t) :
    Real.sqrt (epsDisc ε v) ≤ zeroSlopeV1 ε v t := by
  rw [zeroSlopeV1_def]
  exact Real.sqrt_le_sqrt (by nlinarith [sub_nonneg.mpr ht, sq_nonneg (v 0)])

/-- Along `zeroSlopeShift`, the shifted first coordinate equals `zeroSlopeV1` (provided `v 1 ≥ 0`
when `v 0 = 0`). -/
lemma tiltShift_zeroSlopeShift_one {ε b₀ t : ℝ} {v : Fin 4 → ℝ} (hv₁ : v 0 = 0 → 0 ≤ v 1) :
    tiltShift (zeroSlopeShift ε b₀ v t) v 1 = zeroSlopeV1 ε v t := by
  rw [tiltShift_apply_one, zeroSlopeShift_def]
  split_ifs with h0
  · rw [zeroSlopeV1_def, epsDisc_def, bogomolovDisc_def, h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      sub_zero, add_zero]
    exact (Real.sqrt_sq (hv₁ h0)).symm
  · rw [div_mul_cancel₀ _ h0]; ring

/-- Along `zeroSlopeShift`, the shifted second coordinate satisfies `v₂^{b(t)} = (t / 2) v₀`
whenever `0 ≤ Δ̄_ε(v) + (t - ε) v₀²` (and `v 2 - b₀ v 1 = 0` when `v 0 = 0`). -/
lemma tiltShift_zeroSlopeShift_two {ε b₀ t : ℝ} {v : Fin 4 → ℝ}
    (harg : 0 ≤ epsDisc ε v + (t - ε) * (v 0) ^ 2) (hv₂ : v 0 = 0 → v 2 - b₀ * v 1 = 0) :
    tiltShift (zeroSlopeShift ε b₀ v t) v 2 = (t / 2) * v 0 := by
  rw [tiltShift_apply_two, zeroSlopeShift_def]
  split_ifs with h0
  · rw [h0]; have hsub := hv₂ h0; linarith
  · have hsq : (zeroSlopeV1 ε v t) ^ 2 = epsDisc ε v + (t - ε) * (v 0) ^ 2 := Real.sq_sqrt harg
    have hdisc : epsDisc ε v = (v 1) ^ 2 - 2 * v 0 * v 2 + ε * (v 0) ^ 2 := rfl
    field_simp [h0]; nlinarith

/-- Along `zeroSlopeShift`, the tilt slope at `(α, b(α²))` vanishes. -/
lemma tiltSlope_zeroSlopeShift_eq_zero {ε b₀ α : ℝ} {v : Fin 4 → ℝ}
    (hpos : 0 < epsDisc ε v + (α ^ 2 - ε) * (v 0) ^ 2)
    (hv₁ : v 0 = 0 → 0 ≤ v 1) (hv₂ : v 0 = 0 → v 2 - b₀ * v 1 = 0) :
    tiltSlope α (zeroSlopeShift ε b₀ v (α ^ 2)) v = 0 := by
  have h1pos : 0 < tiltShift (zeroSlopeShift ε b₀ v (α ^ 2)) v 1 := by
    rw [tiltShift_zeroSlopeShift_one hv₁]; exact zeroSlopeV1_pos hpos
  rw [tiltSlope_eq_zero_iff h1pos.ne', tiltShift_apply_zero]
  exact tiltShift_zeroSlopeShift_two hpos.le hv₂

/-- Exact derivative of `t ↦ zeroSlopeV1 ε v t`: `d/dt v₁(t) = v₀² / (2 v₁(t))`. -/
theorem hasDerivAt_zeroSlopeV1 {ε t : ℝ} {v : Fin 4 → ℝ}
    (hpos : 0 < epsDisc ε v + (t - ε) * (v 0) ^ 2) :
    HasDerivAt (zeroSlopeV1 ε v) ((v 0) ^ 2 / (2 * zeroSlopeV1 ε v t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ epsDisc ε v + (s - ε) * (v 0) ^ 2) ((v 0) ^ 2) t := by
    simpa only [one_mul] using
      (((hasDerivAt_id' t).sub_const ε).mul_const ((v 0) ^ 2)).const_add (epsDisc ε v)
  exact hlin.sqrt hpos.ne'

/-- Exact derivative of `t ↦ zeroSlopeShift ε b₀ v t`: `b'(t) = -v₀ / (2 v₁(t))`. -/
theorem hasDerivAt_zeroSlopeShift {ε b₀ t : ℝ} {v : Fin 4 → ℝ}
    (hpos : 0 < epsDisc ε v + (t - ε) * (v 0) ^ 2) :
    HasDerivAt (zeroSlopeShift ε b₀ v) (-(v 0) / (2 * zeroSlopeV1 ε v t)) t := by
  by_cases h0 : v 0 = 0
  · have hfn : zeroSlopeShift ε b₀ v = fun _ ↦ b₀ := by
      ext s; simp only [zeroSlopeShift_def, h0, ↓reduceIte]
    rw [hfn, h0, neg_zero, zero_div]; exact hasDerivAt_const t b₀
  · have hfn : zeroSlopeShift ε b₀ v = fun s ↦ (v 1 - zeroSlopeV1 ε v s) / v 0 := by
      ext s; simp only [zeroSlopeShift_def, h0, ↓reduceIte]
    rw [hfn]
    convert ((hasDerivAt_zeroSlopeV1 hpos).const_sub (v 1)).div_const (v 0) using 1
    field_simp [h0]

/-- Exact derivative of the zero-slope BMT defect functional
`F(t) = v₃^{b(t)} - ((t + 2ε)/6) v₁^{b(t)}` along the zero-slope hyperbola:
`F'(t) = -Δ̄_ε(v) / (6 v₁(t))`. -/
theorem hasDerivAt_zeroSlopeDefect {ε b₀ t : ℝ} {v : Fin 4 → ℝ}
    (hpos : 0 < epsDisc ε v + (t - ε) * (v 0) ^ 2)
    (hv₁ : v 0 = 0 → 0 ≤ v 1) (hv₂ : v 0 = 0 → v 2 - b₀ * v 1 = 0) :
    HasDerivAt (fun s : ℝ ↦ tiltShift (zeroSlopeShift ε b₀ v s) v 3 -
        ((s + 2 * ε) / 6) * tiltShift (zeroSlopeShift ε b₀ v s) v 1)
      (-epsDisc ε v / (6 * zeroSlopeV1 ε v t)) t := by
  set b := zeroSlopeShift ε b₀ v
  set b' := -(v 0) / (2 * zeroSlopeV1 ε v t)
  have hb : HasDerivAt b b' t := hasDerivAt_zeroSlopeShift hpos
  have hv3_d : HasDerivAt (fun s : ℝ ↦ tiltShift (b s) v 3) (-(tiltShift (b t) v 2) * b') t := by
    have h3 : (fun s : ℝ ↦ tiltShift (b s) v 3) = fun s : ℝ ↦
        v 3 - b s * v 2 + (b s ^ 2 / 2) * v 1 - (b s ^ 3 / 6) * v 0 := funext fun s ↦ rfl
    rw [h3]
    convert (((hb.mul_const (v 2)).const_sub (v 3)).add
      (((hb.pow 2).div_const 2).mul_const (v 1))).sub
      (((hb.pow 3).div_const 6).mul_const (v 0)) using 1
    rw [tiltShift_apply_two]; ring
  have hterm2 : HasDerivAt (fun s : ℝ ↦ ((s + 2 * ε) / 6) * tiltShift (b s) v 1)
      ((1 / 6) * zeroSlopeV1 ε v t +
        ((t + 2 * ε) / 6) * ((v 0) ^ 2 / (2 * zeroSlopeV1 ε v t))) t := by
    rw [show (fun s : ℝ ↦ ((s + 2 * ε) / 6) * tiltShift (b s) v 1) =
        fun s : ℝ ↦ ((s + 2 * ε) / 6) * zeroSlopeV1 ε v s from
      funext fun s ↦ by rw [tiltShift_zeroSlopeShift_one hv₁]]
    exact (((hasDerivAt_id t).add_const (2 * ε)).div_const 6).mul (hasDerivAt_zeroSlopeV1 hpos)
  convert hv3_d.sub hterm2 using 1
  have hv2t := tiltShift_zeroSlopeShift_two (b₀ := b₀) hpos.le hv₂
  have hv1pos : 0 < zeroSlopeV1 ε v t := zeroSlopeV1_pos hpos
  have hsq : (zeroSlopeV1 ε v t) ^ 2 = epsDisc ε v + (t - ε) * (v 0) ^ 2 := Real.sq_sqrt hpos.le
  rw [hv2t]; dsimp only [b']; field_simp [hv1pos.ne']; nlinarith

/-- Exact derivative of the `Γ`-adjusted zero-slope defect functional
`G(t) = v₃^{b(t)} - (t / 6) v₁^{b(t)} - (γ₁ - g v₀ b(t))` (representing `Γ · ch_1^{b(t)}`
with scalar slope `g = H · Γ / H^n`): `G'(t) = -(Δ̄_ε(v) + (3 g - ε) v₀²) / (6 v₁(t))`. -/
theorem hasDerivAt_zeroSlopeGammaDefect {ε b₀ g γ₁ t : ℝ} {v : Fin 4 → ℝ}
    (hpos : 0 < epsDisc ε v + (t - ε) * (v 0) ^ 2)
    (hv₁ : v 0 = 0 → 0 ≤ v 1) (hv₂ : v 0 = 0 → v 2 - b₀ * v 1 = 0) :
    HasDerivAt (fun s : ℝ ↦ tiltShift (zeroSlopeShift ε b₀ v s) v 3 -
        (s / 6) * tiltShift (zeroSlopeShift ε b₀ v s) v 1 -
        (γ₁ - g * v 0 * zeroSlopeShift ε b₀ v s))
      (-(epsDisc ε v + (3 * g - ε) * (v 0) ^ 2) / (6 * zeroSlopeV1 ε v t)) t := by
  have hF := hasDerivAt_zeroSlopeDefect (ε := ε) (b₀ := b₀) hpos hv₁ hv₂
  have hlin : HasDerivAt (fun s : ℝ ↦ (ε / 3) * tiltShift (zeroSlopeShift ε b₀ v s) v 1 -
        (γ₁ - g * v 0 * zeroSlopeShift ε b₀ v s))
      ((ε / 3) * ((v 0) ^ 2 / (2 * zeroSlopeV1 ε v t)) -
        (-(g * v 0 * (-(v 0) / (2 * zeroSlopeV1 ε v t))))) t := by
    rw [show (fun s : ℝ ↦ (ε / 3) * tiltShift (zeroSlopeShift ε b₀ v s) v 1 -
          (γ₁ - g * v 0 * zeroSlopeShift ε b₀ v s)) =
        fun s : ℝ ↦ (ε / 3) * zeroSlopeV1 ε v s - (γ₁ - g * v 0 * zeroSlopeShift ε b₀ v s) from
      funext fun s ↦ by rw [tiltShift_zeroSlopeShift_one hv₁]]
    exact ((hasDerivAt_zeroSlopeV1 hpos).const_mul (ε / 3)).sub
      (((hasDerivAt_zeroSlopeShift (b₀ := b₀) hpos).const_mul (g * v 0)).const_sub γ₁)
  rw [show (fun s : ℝ ↦ tiltShift (zeroSlopeShift ε b₀ v s) v 3 -
        (s / 6) * tiltShift (zeroSlopeShift ε b₀ v s) v 1 -
        (γ₁ - g * v 0 * zeroSlopeShift ε b₀ v s)) =
      fun s : ℝ ↦ (tiltShift (zeroSlopeShift ε b₀ v s) v 3 -
          ((s + 2 * ε) / 6) * tiltShift (zeroSlopeShift ε b₀ v s) v 1) +
        ((ε / 3) * tiltShift (zeroSlopeShift ε b₀ v s) v 1 -
          (γ₁ - g * v 0 * zeroSlopeShift ε b₀ v s)) from funext fun s ↦ by ring]
  convert hF.add hlin using 1
  have hv1pos : 0 < zeroSlopeV1 ε v t := zeroSlopeV1_pos hpos
  field_simp [hv1pos.ne']; ring

private lemma zeroSlope_arg_pos_on_Icc {ε t₁ t₂ : ℝ} {v : Fin 4 → ℝ}
    (hΔ : 0 ≤ epsDisc ε v) (hε : ε < t₁) (hnz : 0 < epsDisc ε v ∨ v 0 ≠ 0) :
    ∀ s ∈ Set.Icc t₁ t₂, 0 < epsDisc ε v + (s - ε) * (v 0) ^ 2 := by
  intro s hs
  have hsε : 0 < s - ε := sub_pos.mpr (lt_of_lt_of_le hε hs.1)
  rcases hnz with hΔpos | hv0
  · linarith [mul_nonneg hsε.le (sq_nonneg (v 0))]
  · linarith [mul_pos hsε (sq_pos_of_ne_zero hv0)]

private lemma zeroSlope_degenerate {ε : ℝ} {v : Fin 4 → ℝ}
    (hΔ : 0 ≤ epsDisc ε v) (hnz : ¬(0 < epsDisc ε v ∨ v 0 ≠ 0)) :
    epsDisc ε v = 0 ∧ v 0 = 0 ∧ v 1 = 0 := by
  push Not at hnz
  have hΔ0 : epsDisc ε v = 0 := le_antisymm hnz.1 hΔ
  have hv0 : v 0 = 0 := hnz.2
  have h10 : v 1 = 0 := by rw [epsDisc_def, bogomolovDisc_def, hv0] at hΔ0; nlinarith
  exact ⟨hΔ0, hv0, h10⟩

/-- Upper-regime (`t ≥ A²`) propagation along the zero-slope hyperbola: the defect
`F(t) = v₃^{b(t)} - ((t + 2ε)/6) v₁^{b(t)}` is antitone on `[t₁, t₂]` for `t₁ > ε`. -/
theorem zeroSlopeDefect_propagate_ge {ε b₀ t₁ t₂ : ℝ} {v : Fin 4 → ℝ}
    (hΔ : 0 ≤ epsDisc ε v) (hε : ε < t₁) (ht : t₁ ≤ t₂)
    (hv₁ : v 0 = 0 → 0 ≤ v 1) (hv₂ : v 0 = 0 → v 2 - b₀ * v 1 = 0) :
    tiltShift (zeroSlopeShift ε b₀ v t₂) v 3 -
        ((t₂ + 2 * ε) / 6) * tiltShift (zeroSlopeShift ε b₀ v t₂) v 1 ≤
      tiltShift (zeroSlopeShift ε b₀ v t₁) v 3 -
        ((t₁ + 2 * ε) / 6) * tiltShift (zeroSlopeShift ε b₀ v t₁) v 1 := by
  by_cases hnz : 0 < epsDisc ε v ∨ v 0 ≠ 0
  · have harg := zeroSlope_arg_pos_on_Icc (t₂ := t₂) hΔ hε hnz
    set F : ℝ → ℝ := fun s ↦ tiltShift (zeroSlopeShift ε b₀ v s) v 3 -
      ((s + 2 * ε) / 6) * tiltShift (zeroSlopeShift ε b₀ v s) v 1
    have hderiv : ∀ s ∈ Set.Icc t₁ t₂,
        HasDerivAt F (-epsDisc ε v / (6 * zeroSlopeV1 ε v s)) s :=
      fun s hs ↦ hasDerivAt_zeroSlopeDefect (harg s hs) hv₁ hv₂
    have hanti : AntitoneOn F (Set.Icc t₁ t₂) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂)
        (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt) ?_
      intro s hs
      have hv1p := zeroSlopeV1_pos (harg s (interior_subset hs))
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΔ) (by linarith)
    exact hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  · obtain ⟨_, hv0, h10⟩ := zeroSlope_degenerate hΔ hnz
    simp only [zeroSlopeShift_def, hv0, ↓reduceIte, tiltShift_apply_three, tiltShift_apply_one,
      h10, mul_zero, sub_zero, add_zero, le_refl]

/-- Lower-regime (`t ≤ A²`) propagation along the zero-slope hyperbola: the modified defect
`F(t) - ((A² - t)/6) √(Δ̄_ε(v))` is monotone on `[t₁, t₂]` for `t₁ > ε`. In particular,
`F(t₁) - ((t₂ - t₁)/6) √(Δ̄_ε(v)) ≤ F(t₂)`. -/
theorem zeroSlopeDefect_propagate_le {ε b₀ t₁ t₂ : ℝ} {v : Fin 4 → ℝ}
    (hΔ : 0 ≤ epsDisc ε v) (hε : ε < t₁) (ht : t₁ ≤ t₂)
    (hv₁ : v 0 = 0 → 0 ≤ v 1) (hv₂ : v 0 = 0 → v 2 - b₀ * v 1 = 0) :
    tiltShift (zeroSlopeShift ε b₀ v t₁) v 3 -
        ((t₁ + 2 * ε) / 6) * tiltShift (zeroSlopeShift ε b₀ v t₁) v 1 -
        ((t₂ - t₁) / 6) * Real.sqrt (epsDisc ε v) ≤
      tiltShift (zeroSlopeShift ε b₀ v t₂) v 3 -
        ((t₂ + 2 * ε) / 6) * tiltShift (zeroSlopeShift ε b₀ v t₂) v 1 := by
  by_cases hnz : 0 < epsDisc ε v ∨ v 0 ≠ 0
  · have harg := zeroSlope_arg_pos_on_Icc (t₂ := t₂) hΔ hε hnz
    set H : ℝ → ℝ := fun s ↦ tiltShift (zeroSlopeShift ε b₀ v s) v 3 -
      ((s + 2 * ε) / 6) * tiltShift (zeroSlopeShift ε b₀ v s) v 1 +
      (s / 6) * Real.sqrt (epsDisc ε v)
    have hderiv : ∀ s ∈ Set.Icc t₁ t₂,
        HasDerivAt H (-epsDisc ε v / (6 * zeroSlopeV1 ε v s) +
          (1 / 6) * Real.sqrt (epsDisc ε v)) s := fun s hs ↦
      (hasDerivAt_zeroSlopeDefect (b₀ := b₀) (harg s hs) hv₁ hv₂).add
        (((hasDerivAt_id s).div_const 6).mul_const (Real.sqrt (epsDisc ε v)))
    have hmono : MonotoneOn H (Set.Icc t₁ t₂) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₁ t₂)
        (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt) ?_
      intro s hs
      have hsIcc := interior_subset hs
      have hv1p := zeroSlopeV1_pos (harg s hsIcc)
      have hle := sqrt_epsDisc_le_zeroSlopeV1 (v := v) (le_trans hε.le hsIcc.1)
      have hsq : (Real.sqrt (epsDisc ε v)) ^ 2 = epsDisc ε v := Real.sq_sqrt hΔ
      have hmul : epsDisc ε v ≤ zeroSlopeV1 ε v s * Real.sqrt (epsDisc ε v) := by
        nlinarith [Real.sqrt_nonneg (epsDisc ε v)]
      rw [neg_div, le_neg_add_iff_add_le, add_zero, div_le_iff₀ (by linarith)]; linarith
    have hineq := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    dsimp only [H] at hineq; linarith
  · obtain ⟨hΔ0, hv0, h10⟩ := zeroSlope_degenerate hΔ hnz
    simp only [zeroSlopeShift_def, hv0, ↓reduceIte, tiltShift_apply_three, tiltShift_apply_one,
      h10, hΔ0, Real.sqrt_zero, mul_zero, sub_zero, add_zero, le_refl]

/-- Monotonicity of the `Γ`-adjusted defect along the zero-slope hyperbola: if `g ≥ ε / 3`,
`0 ≤ Δ̄_ε(v)`, and `ε < t₁ ≤ t₂`, then `G(t₂) ≤ G(t₁)`. -/
theorem zeroSlopeGammaDefect_antitoneOn {ε b₀ g γ₁ t₁ t₂ : ℝ} {v : Fin 4 → ℝ}
    (hΔ : 0 ≤ epsDisc ε v) (hg : ε / 3 ≤ g) (hε : ε < t₁) (ht : t₁ ≤ t₂)
    (hv₁ : v 0 = 0 → 0 ≤ v 1) (hv₂ : v 0 = 0 → v 2 - b₀ * v 1 = 0) :
    tiltShift (zeroSlopeShift ε b₀ v t₂) v 3 -
        (t₂ / 6) * tiltShift (zeroSlopeShift ε b₀ v t₂) v 1 -
        (γ₁ - g * v 0 * zeroSlopeShift ε b₀ v t₂) ≤
      tiltShift (zeroSlopeShift ε b₀ v t₁) v 3 -
        (t₁ / 6) * tiltShift (zeroSlopeShift ε b₀ v t₁) v 1 -
        (γ₁ - g * v 0 * zeroSlopeShift ε b₀ v t₁) := by
  by_cases hnz : 0 < epsDisc ε v ∨ v 0 ≠ 0
  · have harg := zeroSlope_arg_pos_on_Icc (t₂ := t₂) hΔ hε hnz
    set G : ℝ → ℝ := fun s ↦ tiltShift (zeroSlopeShift ε b₀ v s) v 3 -
      (s / 6) * tiltShift (zeroSlopeShift ε b₀ v s) v 1 -
      (γ₁ - g * v 0 * zeroSlopeShift ε b₀ v s)
    have hderiv : ∀ s ∈ Set.Icc t₁ t₂,
        HasDerivAt G (-(epsDisc ε v + (3 * g - ε) * (v 0) ^ 2) / (6 * zeroSlopeV1 ε v s)) s :=
      fun s hs ↦ hasDerivAt_zeroSlopeGammaDefect (harg s hs) hv₁ hv₂
    have hanti : AntitoneOn G (Set.Icc t₁ t₂) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂)
        (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt) ?_
      intro s hs
      have hv1p := zeroSlopeV1_pos (harg s (interior_subset hs))
      have hnum : 0 ≤ epsDisc ε v + (3 * g - ε) * (v 0) ^ 2 :=
        add_nonneg hΔ (mul_nonneg (by linarith) (sq_nonneg _))
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) (by linarith)
    exact hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  · obtain ⟨_, hv0, h10⟩ := zeroSlope_degenerate hΔ hnz
    simp only [zeroSlopeShift_def, hv0, ↓reduceIte, tiltShift_apply_three, tiltShift_apply_one,
      h10, mul_zero, zero_mul, sub_zero, add_zero, le_refl]

end HyperbolaPropagation

/-! ### Section 5: Slope-Gap Quadratic Bounds and Bertram Semicircle Intersections -/

section SlopeGapAndSemicircles

/-- Quadratic bound for the lower slope gap: if `0 < d`, `0 ≤ α² - ε`, and
`(α² - ε - d²) / (2 d) ≤ μ`, then `√(α² - ε + μ²) - μ ≤ d`. -/
theorem slopeGap_lower_of_quadratic {α ε μ d : ℝ} (hd : 0 < d) (hε : ε ≤ α ^ 2)
    (hineq : (α ^ 2 - ε - d ^ 2) / (2 * d) ≤ μ) :
    Real.sqrt (α ^ 2 - ε + μ ^ 2) - μ ≤ d := by
  have hmul : α ^ 2 - ε - d ^ 2 ≤ 2 * d * μ := by
    rwa [div_le_iff₀ (by linarith : 0 < 2 * d), mul_comm μ (2 * d)] at hineq
  have hsq : α ^ 2 - ε + μ ^ 2 ≤ (d + μ) ^ 2 := by nlinarith
  have hdm : 0 ≤ d + μ := by nlinarith [sub_nonneg.mpr hε, sq_nonneg d, sq_nonneg μ]
  linarith [Real.sqrt_le_iff.mpr ⟨hdm, hsq⟩]

/-- Quadratic bound for the upper slope gap: if `0 < e`, `0 ≤ α² - ε`, and
`μ ≤ (e² - (α² - ε)) / (2 e)`, then `μ + √(α² - ε + μ²) ≤ e`. -/
theorem slopeGap_upper_of_quadratic {α ε μ e : ℝ} (he : 0 < e) (hε : ε ≤ α ^ 2)
    (hineq : μ ≤ (e ^ 2 - (α ^ 2 - ε)) / (2 * e)) :
    μ + Real.sqrt (α ^ 2 - ε + μ ^ 2) ≤ e := by
  have hmul : 2 * e * μ ≤ e ^ 2 - (α ^ 2 - ε) := by
    rwa [le_div_iff₀ (by linarith : 0 < 2 * e), mul_comm μ (2 * e)] at hineq
  have hsq : α ^ 2 - ε + μ ^ 2 ≤ (e - μ) ^ 2 := by nlinarith
  have hem : 0 ≤ e - μ := by nlinarith [sub_nonneg.mpr hε, sq_nonneg e]
  linarith [Real.sqrt_le_iff.mpr ⟨hem, hsq⟩]

/-- Tilt-slope upper bound from `epsDisc ε v ≥ 0`: if `v 0 > 0` and `e = v₁^b / v₀ > 0`, then
`tiltSlope α b v ≤ (e² - (α² - ε)) / (2 e)`. -/
theorem slopeGap_tiltSlope_upper {ε α b : ℝ} {v : Fin 4 → ℝ}
    (hv0 : 0 < v 0) (hv1 : 0 < tiltShift b v 1) (hΔ : 0 ≤ epsDisc ε v) :
    let e := tiltShift b v 1 / v 0
    tiltSlope α b v ≤ (e ^ 2 - (α ^ 2 - ε)) / (2 * e) := by
  intro e
  have he : 0 < e := div_pos hv1 hv0
  rw [tiltSlope_def, tiltShift_apply_zero, div_le_div_iff₀ hv1 (by linarith)]
  have hdisc := hΔ
  rw [← epsDisc_tiltShift ε b v, epsDisc_def, bogomolovDisc_def, tiltShift_apply_zero] at hdisc
  dsimp only [e]; field_simp [hv0.ne']; nlinarith

/-- Tilt-slope lower bound from `epsDisc ε v ≥ 0` (shifted rank-negative `U[1]` case):
if `v 0 < 0` and `d = -v₁^b / v₀ > 0`, then `(α² - ε - d²) / (2 d) ≤ tiltSlope α b v`. -/
theorem slopeGap_tiltSlope_lower {ε α b : ℝ} {v : Fin 4 → ℝ}
    (hv0 : v 0 < 0) (hv1 : 0 < tiltShift b v 1) (hΔ : 0 ≤ epsDisc ε v) :
    let d := -(tiltShift b v 1 / v 0)
    (α ^ 2 - ε - d ^ 2) / (2 * d) ≤ tiltSlope α b v := by
  intro d
  have hd : 0 < d := neg_pos.mpr (div_neg_of_pos_of_neg hv1 hv0)
  rw [tiltSlope_def, tiltShift_apply_zero, div_le_div_iff₀ (by linarith) hv1]
  have hdisc := hΔ
  rw [← epsDisc_tiltShift ε b v, epsDisc_def, bogomolovDisc_def, tiltShift_apply_zero] at hdisc
  dsimp only [d]
  have hne : v 0 ≠ 0 := hv0.ne
  have hlhs : (α ^ 2 - ε - (-(tiltShift b v 1 / v 0)) ^ 2) * tiltShift b v 1 * (v 0) ^ 2 =
      ((α ^ 2 - ε) * (v 0) ^ 2 - (tiltShift b v 1) ^ 2) * tiltShift b v 1 := by field_simp [hne]
  have hrhs : (tiltShift b v 2 - α ^ 2 / 2 * v 0) * (2 * -(tiltShift b v 1 / v 0)) * (v 0) ^ 2 =
      (-2 * v 0 * tiltShift b v 2 + α ^ 2 * (v 0) ^ 2) * tiltShift b v 1 := by
    field_simp [hne]; ring
  exact le_of_mul_le_mul_right (by rw [hlhs, hrhs]; nlinarith) (sq_pos_of_ne_zero hne)

/-- Squared vertical coordinate `(α')²` of the Bertram semicircle through `(β, α)` with slope `μ`:
`bertramSemicircleSq α β μ β' = α² + 2 μ (β' - β) - (β' - β)² = (α² + μ²) - (β' - β - μ)²`. -/
def bertramSemicircleSq (α β μ β' : ℝ) : ℝ := α ^ 2 + 2 * μ * (β' - β) - (β' - β) ^ 2

lemma bertramSemicircleSq_def (α β μ β' : ℝ) :
    bertramSemicircleSq α β μ β' = α ^ 2 + 2 * μ * (β' - β) - (β' - β) ^ 2 := rfl

@[simp, grind =] lemma bertramSemicircleSq_at_base (α β μ : ℝ) :
    bertramSemicircleSq α β μ β = α ^ 2 := by
  simp only [bertramSemicircleSq_def, sub_self, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero]

@[simp, grind =] lemma bertramSemicircleSq_vertex (α β μ : ℝ) :
    bertramSemicircleSq α β μ (β + μ) = α ^ 2 + μ ^ 2 := by
  simp only [bertramSemicircleSq_def]; ring

lemma bertramSemicircleSq_eq_sub_sq (α β μ β' : ℝ) :
    bertramSemicircleSq α β μ β' = α ^ 2 + μ ^ 2 - (β' - β - μ) ^ 2 := by
  rw [bertramSemicircleSq_def]; ring

/-- Along the Bertram semicircle `(α')² = bertramSemicircleSq α β μ β'`, the tilt slope of `v`
at `(α', β')` satisfies `v₂^{β'} - ((α')² / 2) v₀ = (β + μ - β') v₁^{β'}`. -/
theorem bertramSemicircle_tiltShift_eq_zero {α β μ α' β' : ℝ} {v : Fin 4 → ℝ}
    (hμ : tiltShift β v 2 - (α ^ 2 / 2) * tiltShift β v 0 = μ * tiltShift β v 1)
    (hsemi : α' ^ 2 = bertramSemicircleSq α β μ β') :
    tiltShift β' v 2 - (α' ^ 2 / 2) * tiltShift β' v 0 = (β + μ - β') * tiltShift β' v 1 := by
  have hshift : tiltShift β' v = tiltShift (β' - β) (tiltShift β v) := by
    rw [tiltShift_tiltShift, sub_add_cancel]
  rw [hshift, hsemi, bertramSemicircleSq_def]
  simp only [tiltShift_apply_two, tiltShift_apply_one, tiltShift_apply_zero] at hμ ⊢
  linarith

/-- Explicit tilt-slope formula along the Bertram semicircle when `tiltShift β' v 1 ≠ 0`:
`ν_{α', β'}(v) = μ - β' + β`. -/
theorem bertramSemicircle_tiltSlope_eq {α β μ α' β' : ℝ} {v : Fin 4 → ℝ}
    (hμ : tiltShift β v 2 - (α ^ 2 / 2) * tiltShift β v 0 = μ * tiltShift β v 1)
    (hsemi : α' ^ 2 = bertramSemicircleSq α β μ β') (hv1 : tiltShift β' v 1 ≠ 0) :
    tiltSlope α' β' v = μ - β' + β := by
  rw [tiltSlope_def, bertramSemicircle_tiltShift_eq_zero hμ hsemi, mul_div_cancel_right₀ _ hv1]
  ring

/-- Intersection of two Bertram semicircles above the horizontal threshold `α' > √ε`:
given `0 ≤ ε < α²`, `μ > 0`, `λ ≤ 0`, and `t ≥ 0` satisfying
`√(α² - ε + μ²) + t - μ < √(α² - ε)`, the semicircles through `(β, α)` (slope `μ`) and
`(β + t, α)` (slope `λ`) intersect at a unique point `(α₁, β₁)` with
`β - (√(α² - ε + μ²) - μ) < β₁ ≤ β + t`, `α₁ > √ε`, and `μ - β₁ + β > λ + t - β₁ + β`. -/
theorem exists_bertramSemicircle_intersection {ε α β μ lam t : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < α ^ 2) (hμ : 0 < μ) (hlam : lam ≤ 0) (ht0 : 0 ≤ t)
    (ht : Real.sqrt (α ^ 2 - ε + μ ^ 2) + t - μ < Real.sqrt (α ^ 2 - ε)) :
    ∃ α₁ β₁ : ℝ,
      β - (Real.sqrt (α ^ 2 - ε + μ ^ 2) - μ) < β₁ ∧ β₁ ≤ β + t ∧
      ε < α₁ ^ 2 ∧ 0 < α₁ ∧
      α₁ ^ 2 = bertramSemicircleSq α β μ β₁ ∧
      α₁ ^ 2 = bertramSemicircleSq α (β + t) lam β₁ ∧
      lam + t - β₁ + β < μ - β₁ + β := by
  set θ := Real.sqrt (α ^ 2 - ε + μ ^ 2) - μ
  have hθ_pos : 0 < θ := by
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg μ) (show μ ^ 2 < α ^ 2 - ε + μ ^ 2 by linarith)
    rw [Real.sqrt_sq hμ.le] at hlt; dsimp only [θ]; linarith
  have ht_lt_μ : t < μ := by
    have hle := Real.sqrt_le_sqrt (show α ^ 2 - ε ≤ α ^ 2 - ε + μ ^ 2 by nlinarith [sq_nonneg μ])
    linarith
  have hdenom : 0 < 2 * (μ - lam - t) := by linarith
  set x := t * (-t - 2 * lam) / (2 * (μ - lam - t))
  have hxeq : 2 * (μ - lam - t) * x = t * (-t - 2 * lam) := mul_div_cancel₀ _ hdenom.ne'
  have hx_le_t : x ≤ t := by
    have hnonpos : t * (t - 2 * μ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (by linarith)
    nlinarith
  have hθ_sq : θ ^ 2 + 2 * μ * θ = α ^ 2 - ε := by
    have hsq := Real.sq_sqrt (show 0 ≤ α ^ 2 - ε + μ ^ 2 by nlinarith [sq_nonneg μ])
    dsimp only [θ]; nlinarith
  have hx_gt_negθ : -θ < x := by
    have htθ_sq : (t + θ) ^ 2 < α ^ 2 - ε := by
      calc (t + θ) ^ 2 < (Real.sqrt (α ^ 2 - ε)) ^ 2 :=
            pow_lt_pow_left₀ (by dsimp only [θ]; linarith) (by linarith) two_ne_zero
        _ = α ^ 2 - ε := Real.sq_sqrt (sub_nonneg.mpr hε.le)
    have h1 : 0 ≤ -2 * lam * (t + θ) := by nlinarith
    nlinarith
  have hsemi_pos : ε < bertramSemicircleSq α β μ (β + x) := by
    rw [bertramSemicircleSq_def, show β + x - β = x by ring]
    nlinarith
  have hsemi_eq : bertramSemicircleSq α β μ (β + x) =
      bertramSemicircleSq α (β + t) lam (β + x) := by
    rw [bertramSemicircleSq_def, bertramSemicircleSq_def,
      show β + x - β = x by ring, show β + x - (β + t) = x - t by ring]
    linarith
  have hα₁_arg : 0 < bertramSemicircleSq α β μ (β + x) := lt_of_le_of_lt hε0 hsemi_pos
  exact ⟨Real.sqrt (bertramSemicircleSq α β μ (β + x)), β + x, by linarith, by linarith,
    by rw [Real.sq_sqrt hα₁_arg.le]; exact hsemi_pos, Real.sqrt_pos.mpr hα₁_arg,
    Real.sq_sqrt hα₁_arg.le, (Real.sq_sqrt hα₁_arg.le).trans hsemi_eq, by linarith⟩

/-- Intersection of a Bertram semicircle through `(β, α)` (slope `μ`) with a vertical line
`β' = β₀` whenever `|β₀ - β - μ| < √(α² - ε + μ²)` and `0 ≤ ε`. -/
theorem exists_bertramSemicircle_vertical_intersection {ε α β μ β₀ : ℝ}
    (hε0 : 0 ≤ ε) (hdist : (β₀ - β - μ) ^ 2 < α ^ 2 - ε + μ ^ 2) :
    ∃ α₁ : ℝ, ε < α₁ ^ 2 ∧ 0 < α₁ ∧ α₁ ^ 2 = bertramSemicircleSq α β μ β₀ := by
  have hgt : ε < bertramSemicircleSq α β μ β₀ := by
    rw [bertramSemicircleSq_eq_sub_sq]; linarith
  have hpos : 0 < bertramSemicircleSq α β μ β₀ := lt_of_le_of_lt hε0 hgt
  exact ⟨Real.sqrt (bertramSemicircleSq α β μ β₀), by rwa [Real.sq_sqrt hpos.le],
    Real.sqrt_pos.mpr hpos, Real.sq_sqrt hpos.le⟩

end SlopeGapAndSemicircles

/-! ### Section 6: Authentic Nontrivial Witnesses -/

section Witnesses

private def mkChernVec (v0 v1 v2 v3 : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3

private lemma mkChernVec_zero (v0 v1 v2 v3 : ℝ) : mkChernVec v0 v1 v2 v3 0 = v0 := rfl

private lemma mkChernVec_one (v0 v1 v2 v3 : ℝ) : mkChernVec v0 v1 v2 v3 1 = v1 := rfl

private lemma mkChernVec_two (v0 v1 v2 v3 : ℝ) : mkChernVec v0 v1 v2 v3 2 = v2 := rfl

private lemma mkChernVec_three (v0 v1 v2 v3 : ℝ) : mkChernVec v0 v1 v2 v3 3 = v3 := rfl

private lemma bogomolovDisc_mkChernVec (v0 v1 v2 v3 : ℝ) :
    bogomolovDisc (mkChernVec v0 v1 v2 v3) = v1 ^ 2 - 2 * v0 * v2 := rfl

/-- Nontriviality witness for `tiltShift` and discriminant shift-invariance: for `v = (2, 3, 1, 5)`
shifted by `b = 1`, `tiltShift 1 v ≠ v` while `bogomolovDisc (tiltShift 1 v) = bogomolovDisc v = 5`.
-/
theorem tiltShift_nontrivial_witness :
    ∃ (b : ℝ) (v : Fin 4 → ℝ),
      tiltShift b v ≠ v ∧ bogomolovDisc v = 5 ∧ bogomolovDisc (tiltShift b v) = 5 := by
  refine ⟨1, mkChernVec 2 3 1 5, fun heq ↦ ?_, ?_, ?_⟩
  · have h1 := congr_fun heq 1
    simp only [tiltShift_apply_one, mkChernVec_one, mkChernVec_zero] at h1; norm_num at h1
  · rw [bogomolovDisc_mkChernVec]; norm_num
  · rw [bogomolovDisc_tiltShift, bogomolovDisc_mkChernVec]; norm_num

/-- Strict subadditivity witness for `√Δ̄_ε`: for `u = (0, 2, 0, 0)` and `w = (1, 2, 2, 0)` at
`α = 2, b = 0, ε = 0`, both vectors have positive `v₁`, equal `(2, 0)`-slope `0`, and satisfy
`√(Δ̄_0(u)) + √(Δ̄_0(w)) = 2 < 2 √3 = √(Δ̄_0(u + w))`. -/
theorem sqrt_epsDisc_strict_subadd_witness :
    ∃ (u w : Fin 4 → ℝ),
      0 < tiltShift 0 u 1 ∧ 0 < tiltShift 0 w 1 ∧
      tiltSlope 2 0 u = tiltSlope 2 0 w ∧
      0 ≤ epsDisc 0 u ∧ 0 ≤ epsDisc 0 w ∧
      Real.sqrt (epsDisc 0 u) + Real.sqrt (epsDisc 0 w) < Real.sqrt (epsDisc 0 (u + w)) := by
  refine ⟨mkChernVec 0 2 0 0, mkChernVec 1 2 2 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [tiltShift_zero, mkChernVec_one]; norm_num
  · simp only [tiltShift_zero, mkChernVec_one]; norm_num
  · simp only [tiltSlope_def, tiltShift_zero, mkChernVec_zero, mkChernVec_one, mkChernVec_two]
    norm_num
  · rw [epsDisc_zero, bogomolovDisc_mkChernVec]; norm_num
  · rw [epsDisc_zero, bogomolovDisc_mkChernVec]; norm_num
  · have hu : epsDisc 0 (mkChernVec 0 2 0 0) = 4 := by
      rw [epsDisc_zero, bogomolovDisc_mkChernVec]; norm_num
    have hw : epsDisc 0 (mkChernVec 1 2 2 0) = 0 := by
      rw [epsDisc_zero, bogomolovDisc_mkChernVec]; norm_num
    have huw : epsDisc 0 (mkChernVec 0 2 0 0 + mkChernVec 1 2 2 0) = 12 := by
      simp only [epsDisc_zero, bogomolovDisc_def, Pi.add_apply, mkChernVec_zero, mkChernVec_one,
        mkChernVec_two]; norm_num
    rw [hu, hw, huw, Real.sqrt_zero, add_zero]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Positive and negative sign-separation witness for `bmtQuadraticForm` (and positive witness for
`gammaBMTForm`): at `C = 1, α = 1, b = 0`, `v_+ = (1, 2, 1, 0)` gives `bmtQuadraticForm > 0`
(and hence `gammaBMTForm > 0`), whereas `v_- = (1, 2, 1, 10)` gives `bmtQuadraticForm < 0`. -/
theorem bmtQuadraticForm_sign_separation_witness :
    ∃ (vPos vNeg : Fin 4 → ℝ),
      0 < bogomolovDisc vPos ∧ 0 < bmtQuadraticForm 1 1 0 vPos ∧
      0 < gammaBMTForm 1 1 0 vPos ∧ 0 < bogomolovDisc vNeg ∧
      bmtQuadraticForm 1 1 0 vNeg < 0 := by
  have hΔpos : bogomolovDisc (mkChernVec 1 2 1 0) = 2 := by rw [bogomolovDisc_mkChernVec]; norm_num
  have hΔneg : bogomolovDisc (mkChernVec 1 2 1 10) = 2 := by rw [bogomolovDisc_mkChernVec]; norm_num
  refine ⟨mkChernVec 1 2 1 0, mkChernVec 1 2 1 10, by linarith, ?_, ?_, by linarith, ?_⟩
  · rw [bmtQuadraticForm_def, hΔpos, tiltShift_zero, mkChernVec_one, mkChernVec_two,
      mkChernVec_three]
    linarith [Real.sqrt_nonneg 2]
  · rw [gammaBMTForm_def, hΔpos, tiltShift_zero, mkChernVec_zero, mkChernVec_one, mkChernVec_two,
      mkChernVec_three]; norm_num
  · rw [bmtQuadraticForm_def, hΔneg, tiltShift_zero, mkChernVec_one, mkChernVec_two,
      mkChernVec_three]
    have hsq : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

/-- Non-vacuity witness for the zero-slope hyperbola `zeroSlopeShift`: for `v = (1, 0, -2, 0)`
at `ε = 0`, `α = 2` (`t = 4`), we have `zeroSlopeV1 0 v 4 = 2 √2 > 0` and
`tiltSlope 2 (zeroSlopeShift 0 0 v 4) v = 0`. -/
theorem zeroSlopeShift_nontrivial_witness :
    ∃ (v : Fin 4 → ℝ),
      0 < epsDisc 0 v ∧ 0 < zeroSlopeV1 0 v 4 ∧ tiltSlope 2 (zeroSlopeShift 0 0 v 4) v = 0 := by
  have hΔ : epsDisc 0 (mkChernVec 1 0 (-2) 0) = 4 := by
    rw [epsDisc_zero, bogomolovDisc_mkChernVec]; norm_num
  have h0ne : mkChernVec 1 0 (-2) 0 0 ≠ 0 := by simp only [mkChernVec_zero]; norm_num
  refine ⟨mkChernVec 1 0 (-2) 0, by linarith,
    zeroSlopeV1_pos (by rw [hΔ, mkChernVec_zero]; norm_num), ?_⟩
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
  exact tiltSlope_zeroSlopeShift_eq_zero (by rw [hΔ, mkChernVec_zero]; norm_num)
    (fun h ↦ (h0ne h).elim) (fun h ↦ (h0ne h).elim)

end Witnesses

end AlgebraicGeometry.TiltStability
