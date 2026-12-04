/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.EddingtonFinkelstein
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rotating Kerr Spacetime Metrics, Horizons, Ergoregion, and Radial Foliations

Algebraic and coordinate-geometric foundations of four-dimensional rotating Kerr spacetimes
parameterized by specific angular momentum `a : ℝ` and mass `m : ℝ`:

1. **Subextremality, Horizon Roots, and Ergoregion Geometry**:
   - `Lorentzian.IsSubextremalKerr`, `Lorentzian.kerrDelta`, `Lorentzian.kerrRhoSq`,
     `Lorentzian.kerrSigmaSq`, `Lorentzian.kerrMu`, `Lorentzian.kerrOuterHorizon`,
     `Lorentzian.kerrInnerHorizon`, and `Lorentzian.kerrErgoradius`.
   - Exact root factorization `Δ(r) = (r - r_+)(r - r_-)`, positivity of `Σ²` on `r > 0` for
     `m ≥ 0`, sign trichotomy of `Δ(r)` inside and outside the black hole, and ergoregion bounds
     `r_+ ≤ r_ergo(θ) ≤ 2m < 3m`.
2. **Boyer–Lindquist Metric and Inverse Metric (`(t, r, θ, φ)`)**:
   - `Lorentzian.kerrBLMetric` and `Lorentzian.kerrBLInvMetric` on `Fin 4 → ℝ`, exact determinant
     `det(g_BL) = -(|q|⁴ sin² θ)`, exact matrix inversion away from the horizon and poles,
     Schwarzschild reduction at `a = 0`, and causal character of `∂_t` across the ergosphere.
3. **Ingoing Eddington–Finkelstein and Radial-Shift Coordinates (`(τ, r, θ, φ̃)`)**:
   - `Lorentzian.kerrModMetric`, `Lorentzian.kerrModInvMetric`, `Lorentzian.kerrIEFMetric`, and
     `Lorentzian.kerrIEFInvMetric` for smooth radial shifts `τ = v_+ - t_mod(r)`,
     `φ̃ = φ_+ - φ_mod(r)` with derivatives `(tmod', phimod')`.
   - Exact horizon-regular determinant `det(g_mod) = -(|q|⁴ sin² θ)` and matrix inversion
     `g_mod * g_mod⁻¹ = 1` valid across `Δ(r) = 0`, bridge at `a = 0` to `Lorentzian.efMetric`,
     axial reflection symmetry `(a, phimod') ↦ (-a, -phimod')`, and spacelike `τ`-slice criteria.

## Main declarations

* `Lorentzian.IsSubextremalKerr`, `Lorentzian.kerrDelta`, `Lorentzian.kerrRhoSq`,
  `Lorentzian.kerrSigmaSq`, `Lorentzian.kerrMu`, `Lorentzian.kerrOuterHorizon`,
  `Lorentzian.kerrInnerHorizon`, `Lorentzian.kerrErgoradius`.
* `Lorentzian.kerrDelta_eq_mul_horizons`, `Lorentzian.kerrSigmaSq_eq_add`,
  `Lorentzian.kerrSigmaSq_pos`, `Lorentzian.kerrDelta_sub_sin_sq_eq`,
  `Lorentzian.kerrOuterHorizon_le_kerrErgoradius`, `Lorentzian.kerrErgoradius_le_two_mul_mass`.
* `Lorentzian.kerrBLMetric`, `Lorentzian.kerrBLInvMetric`, `Lorentzian.det_kerrBLMetric`,
  `Lorentzian.kerrBLMetric_mul_kerrBLInvMetric`, `Lorentzian.kerrBLMetric_00_lt_zero_iff`.
* `Lorentzian.kerrModMetric`, `Lorentzian.kerrModInvMetric`, `Lorentzian.kerrIEFMetric`,
  `Lorentzian.kerrIEFInvMetric`, `Lorentzian.det_kerrModMetric`,
  `Lorentzian.kerrModMetric_mul_kerrModInvMetric`, `Lorentzian.kerrIEFMetric_zero_eq_efMetric`,
  `Lorentzian.kerrModInvMetric_00_lt_zero_of_tmod_near`,
  `Lorentzian.kerrModInvMetric_00_lt_zero_of_tmod_far`,
  `Lorentzian.kerrModInvMetric_00_lt_zero_iff_mem_Ioo`.
-/

public section

noncomputable section

open scoped Matrix

namespace Lorentzian

/-! ### 1. Kerr Polynomials, Subextremality, Horizons, and Ergoregion -/

section PolynomialsAndHorizons

/-- Subextremal parameter regime `|a| < m` for a rotating Kerr black hole of specific angular
momentum `a` and mass `m`. -/
def IsSubextremalKerr (a m : ℝ) : Prop := |a| < m

theorem isSubextremalKerr_def (a m : ℝ) : IsSubextremalKerr a m ↔ |a| < m := by rfl

@[simp, grind =]
theorem isSubextremalKerr_iff {a m : ℝ} : IsSubextremalKerr a m ↔ |a| < m := by rfl

theorem IsSubextremalKerr.mass_pos {a m : ℝ} (h : IsSubextremalKerr a m) : 0 < m :=
  lt_of_le_of_lt (abs_nonneg a) h

theorem IsSubextremalKerr.abs_le {a m : ℝ} (h : IsSubextremalKerr a m) : |a| ≤ m := h.le

theorem IsSubextremalKerr.sq_lt_sq {a m : ℝ} (h : IsSubextremalKerr a m) : a ^ 2 < m ^ 2 := by
  have hm : 0 ≤ m := h.mass_pos.le
  have h1 : |a| ^ 2 < m ^ 2 := _root_.sq_lt_sq.mpr (by simpa [abs_of_nonneg hm] using h)
  simpa [sq_abs] using h1

theorem IsSubextremalKerr.disc_pos {a m : ℝ} (h : IsSubextremalKerr a m) : 0 < m ^ 2 - a ^ 2 :=
  sub_pos.mpr h.sq_lt_sq

theorem IsSubextremalKerr.neg_left {a m : ℝ} (h : IsSubextremalKerr a m) :
    IsSubextremalKerr (-a) m := by
  simpa [IsSubextremalKerr, abs_neg] using h

/-- Positive Schwarzschild witness `a = 0` for `IsSubextremalKerr`. -/
theorem isSubextremalKerr_zero {m : ℝ} (hm : 0 < m) : IsSubextremalKerr 0 m := by
  simpa [IsSubextremalKerr] using hm

/-- Extremal Kerr (`a = m`) is not subextremal. -/
theorem not_isSubextremalKerr_self (m : ℝ) : ¬ IsSubextremalKerr m m := by
  simp [IsSubextremalKerr, le_abs_self, not_lt_of_ge]

/-- Horizon quadratic `Δ(r) = r² - 2 m r + a²` of the Kerr geometry. -/
def kerrDelta (a m r : ℝ) : ℝ := r ^ 2 - 2 * m * r + a ^ 2

theorem kerrDelta_def (a m r : ℝ) : kerrDelta a m r = r ^ 2 - 2 * m * r + a ^ 2 := by rfl

@[simp, grind =]
theorem kerrDelta_neg_left (a m r : ℝ) : kerrDelta (-a) m r = kerrDelta a m r := by
  simp [kerrDelta]

@[simp, grind =]
theorem kerrDelta_zero_left (m r : ℝ) : kerrDelta 0 m r = r * (r - 2 * m) := by
  simp [kerrDelta]; ring

/-- Squared Boyer–Lindquist radial-polar factor `|q|² = ρ² = r² + a² cos² θ`. -/
def kerrRhoSq (a r θ : ℝ) : ℝ := r ^ 2 + a ^ 2 * Real.cos θ ^ 2

theorem kerrRhoSq_def (a r θ : ℝ) : kerrRhoSq a r θ = r ^ 2 + a ^ 2 * Real.cos θ ^ 2 := by rfl

@[simp, grind =]
theorem kerrRhoSq_neg_left (a r θ : ℝ) : kerrRhoSq (-a) r θ = kerrRhoSq a r θ := by
  simp [kerrRhoSq]

@[simp, grind =]
theorem kerrRhoSq_zero_left (r θ : ℝ) : kerrRhoSq 0 r θ = r ^ 2 := by
  simp [kerrRhoSq]

theorem kerrRhoSq_nonneg (a r θ : ℝ) : 0 ≤ kerrRhoSq a r θ := by
  rw [kerrRhoSq_def]; positivity

theorem kerrRhoSq_pos_of_ne_zero {a r θ : ℝ} (hr : r ≠ 0) : 0 < kerrRhoSq a r θ := by
  rw [kerrRhoSq_def]
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have ha2 : 0 ≤ a ^ 2 * Real.cos θ ^ 2 := by positivity
  linarith

theorem kerrRhoSq_le_sq_add_sq (a r θ : ℝ) : kerrRhoSq a r θ ≤ r ^ 2 + a ^ 2 := by
  rw [kerrRhoSq_def]
  have hc : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
  nlinarith [sq_nonneg a]

/-- Kerr metric factor `Σ² = (r² + a²)² - a² sin² θ Δ(r)`. -/
def kerrSigmaSq (a m r θ : ℝ) : ℝ :=
  (r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Real.sin θ ^ 2 * kerrDelta a m r

theorem kerrSigmaSq_def (a m r θ : ℝ) :
    kerrSigmaSq a m r θ = (r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Real.sin θ ^ 2 * kerrDelta a m r := by
  rfl

@[simp, grind =]
theorem kerrSigmaSq_neg_left (a m r θ : ℝ) : kerrSigmaSq (-a) m r θ = kerrSigmaSq a m r θ := by
  simp [kerrSigmaSq]

@[simp, grind =]
theorem kerrSigmaSq_zero_left (m r θ : ℝ) : kerrSigmaSq 0 m r θ = r ^ 4 := by
  simp [kerrSigmaSq]; ring

/-- Positive decomposition `Σ² = (r² + a²) |q|² + 2 m r a² sin² θ`. -/
theorem kerrSigmaSq_eq_add (a m r θ : ℝ) :
    kerrSigmaSq a m r θ =
      (r ^ 2 + a ^ 2) * kerrRhoSq a r θ + 2 * m * r * a ^ 2 * Real.sin θ ^ 2 := by
  rw [kerrSigmaSq_def, kerrRhoSq_def, kerrDelta_def]
  have hsc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq' θ
  rw [hsc]; ring

theorem kerrSigmaSq_pos {a m r θ : ℝ} (hm : 0 ≤ m) (hr : 0 < r) : 0 < kerrSigmaSq a m r θ := by
  rw [kerrSigmaSq_eq_add]
  have h1 : 0 < r ^ 2 + a ^ 2 := by nlinarith [sq_nonneg a]
  have h2 : 0 < kerrRhoSq a r θ := kerrRhoSq_pos_of_ne_zero hr.ne'
  have h3 : 0 ≤ 2 * m * r * a ^ 2 * Real.sin θ ^ 2 := by positivity
  nlinarith

/-- Tortoise lapse ratio `μ(r) = Δ(r) / (r² + a²)`. -/
def kerrMu (a m r : ℝ) : ℝ := kerrDelta a m r / (r ^ 2 + a ^ 2)

theorem kerrMu_def (a m r : ℝ) : kerrMu a m r = kerrDelta a m r / (r ^ 2 + a ^ 2) := by rfl

@[simp, grind =]
theorem kerrMu_neg_left (a m r : ℝ) : kerrMu (-a) m r = kerrMu a m r := by
  simp [kerrMu]

/-- Outer event horizon radius `r_+ = m + √(m² - a²)`. -/
def kerrOuterHorizon (a m : ℝ) : ℝ := m + Real.sqrt (m ^ 2 - a ^ 2)

/-- Inner Cauchy horizon radius `r_- = m - √(m² - a²)`. -/
def kerrInnerHorizon (a m : ℝ) : ℝ := m - Real.sqrt (m ^ 2 - a ^ 2)

theorem kerrOuterHorizon_def (a m : ℝ) :
    kerrOuterHorizon a m = m + Real.sqrt (m ^ 2 - a ^ 2) := by rfl

theorem kerrInnerHorizon_def (a m : ℝ) :
    kerrInnerHorizon a m = m - Real.sqrt (m ^ 2 - a ^ 2) := by rfl

@[simp, grind =]
theorem kerrOuterHorizon_neg_left (a m : ℝ) :
    kerrOuterHorizon (-a) m = kerrOuterHorizon a m := by simp [kerrOuterHorizon]

@[simp, grind =]
theorem kerrInnerHorizon_neg_left (a m : ℝ) :
    kerrInnerHorizon (-a) m = kerrInnerHorizon a m := by simp [kerrInnerHorizon]

@[simp, grind =]
theorem kerrOuterHorizon_zero {m : ℝ} (hm : 0 ≤ m) : kerrOuterHorizon 0 m = 2 * m := by
  rw [kerrOuterHorizon_def, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hm, two_mul]

@[simp, grind =]
theorem kerrInnerHorizon_zero {m : ℝ} (hm : 0 ≤ m) : kerrInnerHorizon 0 m = 0 := by
  rw [kerrInnerHorizon_def, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hm, sub_self]

theorem mass_lt_kerrOuterHorizon {a m : ℝ} (h : IsSubextremalKerr a m) :
    m < kerrOuterHorizon a m := by
  rw [kerrOuterHorizon_def]
  exact lt_add_of_pos_right m (Real.sqrt_pos.mpr h.disc_pos)

theorem kerrOuterHorizon_pos {a m : ℝ} (h : IsSubextremalKerr a m) :
    0 < kerrOuterHorizon a m :=
  lt_trans h.mass_pos (mass_lt_kerrOuterHorizon h)

theorem kerrOuterHorizon_le_two_mul_mass (a m : ℝ) (hm : 0 ≤ m) :
    kerrOuterHorizon a m ≤ 2 * m := by
  rw [kerrOuterHorizon_def]
  have hs : Real.sqrt (m ^ 2 - a ^ 2) ≤ m :=
    Real.sqrt_le_iff.mpr ⟨hm, sub_le_self _ (sq_nonneg a)⟩
  linarith

theorem kerrInnerHorizon_lt_outerHorizon {a m : ℝ} (h : IsSubextremalKerr a m) :
    kerrInnerHorizon a m < kerrOuterHorizon a m := by
  rw [kerrInnerHorizon_def, kerrOuterHorizon_def]
  linarith [Real.sqrt_pos.mpr h.disc_pos]

theorem kerrInnerHorizon_nonneg {a m : ℝ} (hm : 0 ≤ m) : 0 ≤ kerrInnerHorizon a m := by
  rw [kerrInnerHorizon_def]
  have hs : Real.sqrt (m ^ 2 - a ^ 2) ≤ m :=
    Real.sqrt_le_iff.mpr ⟨hm, sub_le_self _ (sq_nonneg a)⟩
  linarith

/-- Exact factorization `Δ(r) = (r - r_+)(r - r_-)` whenever `|a| ≤ m`. -/
theorem kerrDelta_eq_mul_horizons {a m : ℝ} (ha : |a| ≤ m) (r : ℝ) :
    kerrDelta a m r = (r - kerrOuterHorizon a m) * (r - kerrInnerHorizon a m) := by
  have hm : 0 ≤ m := le_trans (abs_nonneg a) ha
  have hdisc : 0 ≤ m ^ 2 - a ^ 2 := by
    have h1 : |a| ^ 2 ≤ m ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hm] using ha)
    linarith [sq_abs a]
  rw [kerrDelta_def, kerrOuterHorizon_def, kerrInnerHorizon_def]
  have hsq : Real.sqrt (m ^ 2 - a ^ 2) ^ 2 = m ^ 2 - a ^ 2 := Real.sq_sqrt hdisc
  nlinarith

@[simp, grind =]
theorem kerrDelta_outerHorizon {a m : ℝ} (ha : |a| ≤ m) :
    kerrDelta a m (kerrOuterHorizon a m) = 0 := by
  rw [kerrDelta_eq_mul_horizons ha, sub_self, zero_mul]

@[simp, grind =]
theorem kerrDelta_innerHorizon {a m : ℝ} (ha : |a| ≤ m) :
    kerrDelta a m (kerrInnerHorizon a m) = 0 := by
  rw [kerrDelta_eq_mul_horizons ha, sub_self, mul_zero]

theorem kerrDelta_pos_of_gt_outerHorizon {a m r : ℝ} (ha : |a| ≤ m)
    (hr : kerrOuterHorizon a m < r) : 0 < kerrDelta a m r := by
  rw [kerrDelta_eq_mul_horizons ha]
  have hle : kerrInnerHorizon a m ≤ kerrOuterHorizon a m := by
    rw [kerrInnerHorizon_def, kerrOuterHorizon_def]; linarith [Real.sqrt_nonneg (m ^ 2 - a ^ 2)]
  exact mul_pos (sub_pos.mpr hr) (sub_pos.mpr (lt_of_le_of_lt hle hr))

theorem kerrDelta_neg_of_mem_Ioo {a m r : ℝ} (ha : |a| ≤ m)
    (hr : r ∈ Set.Ioo (kerrInnerHorizon a m) (kerrOuterHorizon a m)) :
    kerrDelta a m r < 0 := by
  rw [kerrDelta_eq_mul_horizons ha]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hr.2) (sub_pos.mpr hr.1)

/-- Outer ergosphere radius `r_ergo(θ) = m + √(m² - a² cos² θ)`. -/
def kerrErgoradius (a m θ : ℝ) : ℝ := m + Real.sqrt (m ^ 2 - a ^ 2 * Real.cos θ ^ 2)

theorem kerrErgoradius_def (a m θ : ℝ) :
    kerrErgoradius a m θ = m + Real.sqrt (m ^ 2 - a ^ 2 * Real.cos θ ^ 2) := by rfl

@[simp, grind =]
theorem kerrErgoradius_pi_div_two {a m : ℝ} (hm : 0 ≤ m) :
    kerrErgoradius a m (Real.pi / 2) = 2 * m := by
  rw [kerrErgoradius_def, Real.cos_pi_div_two, zero_pow two_ne_zero, mul_zero, sub_zero,
    Real.sqrt_sq hm, two_mul]

theorem kerrOuterHorizon_le_kerrErgoradius (a m θ : ℝ) :
    kerrOuterHorizon a m ≤ kerrErgoradius a m θ := by
  rw [kerrOuterHorizon_def, kerrErgoradius_def]
  have hc : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
  exact add_le_add_right (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])) m

theorem kerrErgoradius_le_two_mul_mass (a m θ : ℝ) (hm : 0 ≤ m) :
    kerrErgoradius a m θ ≤ 2 * m := by
  rw [kerrErgoradius_def]
  have hnn : 0 ≤ a ^ 2 * Real.cos θ ^ 2 := by positivity
  have hs : Real.sqrt (m ^ 2 - a ^ 2 * Real.cos θ ^ 2) ≤ m :=
    Real.sqrt_le_iff.mpr ⟨hm, sub_le_self _ hnn⟩
  linarith

theorem kerrErgoradius_lt_three_mul_mass (a m θ : ℝ) (hm : 0 < m) :
    kerrErgoradius a m θ < 3 * m := by
  linarith [kerrErgoradius_le_two_mul_mass a m θ hm.le]

/-- Factorization of `Δ(r) - a² sin² θ` defining the stationary limit surface (ergosphere). -/
theorem kerrDelta_sub_sin_sq_eq {a m : ℝ} (ha : |a| ≤ m) (r θ : ℝ) :
    kerrDelta a m r - a ^ 2 * Real.sin θ ^ 2 =
      (r - kerrErgoradius a m θ) *
        (r - (m - Real.sqrt (m ^ 2 - a ^ 2 * Real.cos θ ^ 2))) := by
  have hm : 0 ≤ m := le_trans (abs_nonneg a) ha
  have h1 : |a| ^ 2 ≤ m ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hm] using ha)
  have hc : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
  have hdisc : 0 ≤ m ^ 2 - a ^ 2 * Real.cos θ ^ 2 := by nlinarith [sq_abs a, sq_nonneg a]
  have hsq : Real.sqrt (m ^ 2 - a ^ 2 * Real.cos θ ^ 2) ^ 2 = m ^ 2 - a ^ 2 * Real.cos θ ^ 2 :=
    Real.sq_sqrt hdisc
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  rw [kerrDelta_def, kerrErgoradius_def]
  nlinarith

/-- For `r ≥ m` and `|a| ≤ m`, `Δ(r) > a² sin² θ` holds iff `r > r_ergo(θ)`. -/
theorem kerrDelta_gt_sin_sq_iff {a m r θ : ℝ} (ha : |a| ≤ m) (hr : m ≤ r) :
    a ^ 2 * Real.sin θ ^ 2 < kerrDelta a m r ↔ kerrErgoradius a m θ < r := by
  rw [← sub_pos, kerrDelta_sub_sin_sq_eq ha]
  set s := Real.sqrt (m ^ 2 - a ^ 2 * Real.cos θ ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  constructor
  · intro hp
    by_contra hle
    push Not at hle
    have h1 : r - kerrErgoradius a m θ ≤ 0 := sub_nonpos.mpr hle
    have h2 : 0 ≤ r - (m - s) := by linarith
    linarith [mul_nonpos_of_nonpos_of_nonneg h1 h2]
  · intro hgt
    have hgt' : m + s < r := hgt
    exact mul_pos (sub_pos.mpr hgt) (by linarith)

end PolynomialsAndHorizons

/-! ### 2. Boyer–Lindquist Metric and Inverse Metric on `Fin 4 → ℝ` -/

section BoyerLindquist

variable (a m : ℝ) (x : Fin 4 → ℝ)

/-- Symmetric `4 × 4` Boyer–Lindquist metric matrix `g_BL(a, m)` at `x = (t, r, θ, φ)`. -/
def kerrBLMetric : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let θ := x 2
  let q2 := kerrRhoSq a r θ
  let Δ := kerrDelta a m r
  let s2 := Real.sin θ ^ 2
  Matrix.of ![![-(Δ - a ^ 2 * s2) / q2, 0, 0, -2 * a * m * r * s2 / q2],
    ![0, q2 / Δ, 0, 0],
    ![0, 0, q2, 0],
    ![-2 * a * m * r * s2 / q2, 0, 0, kerrSigmaSq a m r θ * s2 / q2]]

theorem kerrBLMetric_def : kerrBLMetric a m x =
    Matrix.of ![![-(kerrDelta a m (x 1) - a ^ 2 * Real.sin (x 2) ^ 2) / kerrRhoSq a (x 1) (x 2),
      0, 0, -2 * a * m * x 1 * Real.sin (x 2) ^ 2 / kerrRhoSq a (x 1) (x 2)],
    ![0, kerrRhoSq a (x 1) (x 2) / kerrDelta a m (x 1), 0, 0],
    ![0, 0, kerrRhoSq a (x 1) (x 2), 0],
    ![-2 * a * m * x 1 * Real.sin (x 2) ^ 2 / kerrRhoSq a (x 1) (x 2), 0, 0,
      kerrSigmaSq a m (x 1) (x 2) * Real.sin (x 2) ^ 2 / kerrRhoSq a (x 1) (x 2)]] := by rfl

@[simp, grind =]
theorem kerrBLMetric_00 :
    kerrBLMetric a m x 0 0 =
      -(kerrDelta a m (x 1) - a ^ 2 * Real.sin (x 2) ^ 2) / kerrRhoSq a (x 1) (x 2) := by rfl

@[simp, grind =]
theorem kerrBLMetric_03 :
    kerrBLMetric a m x 0 3 =
      -2 * a * m * x 1 * Real.sin (x 2) ^ 2 / kerrRhoSq a (x 1) (x 2) := by rfl

@[simp, grind =]
theorem kerrBLMetric_11 :
    kerrBLMetric a m x 1 1 = kerrRhoSq a (x 1) (x 2) / kerrDelta a m (x 1) := by rfl

@[simp, grind =]
theorem kerrBLMetric_22 : kerrBLMetric a m x 2 2 = kerrRhoSq a (x 1) (x 2) := by rfl

@[simp, grind =]
theorem kerrBLMetric_33 :
    kerrBLMetric a m x 3 3 =
      kerrSigmaSq a m (x 1) (x 2) * Real.sin (x 2) ^ 2 / kerrRhoSq a (x 1) (x 2) := by rfl

theorem isSymm_kerrBLMetric : (kerrBLMetric a m x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Causal character of the stationary Killing vector `∂_t`: `(g_BL)_{tt} < 0` outside `r = 0` iff
`a² sin² θ < Δ(r)`. -/
theorem kerrBLMetric_00_lt_zero_iff {a m : ℝ} {x : Fin 4 → ℝ} (hr : x 1 ≠ 0) :
    kerrBLMetric a m x 0 0 < 0 ↔ a ^ 2 * Real.sin (x 2) ^ 2 < kerrDelta a m (x 1) := by
  have hq : 0 < kerrRhoSq a (x 1) (x 2) := kerrRhoSq_pos_of_ne_zero hr
  rw [kerrBLMetric_00, div_lt_iff₀ hq, zero_mul]
  constructor <;> intro h <;> linarith

/-- Inverse Boyer–Lindquist metric matrix `g_BL⁻¹(a, m)` at `x = (t, r, θ, φ)`. -/
def kerrBLInvMetric : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let θ := x 2
  let q2 := kerrRhoSq a r θ
  let Δ := kerrDelta a m r
  let s2 := Real.sin θ ^ 2
  Matrix.of ![![-kerrSigmaSq a m r θ / (q2 * Δ), 0, 0, -2 * a * m * r / (q2 * Δ)],
    ![0, Δ / q2, 0, 0],
    ![0, 0, 1 / q2, 0],
    ![-2 * a * m * r / (q2 * Δ), 0, 0, (Δ - a ^ 2 * s2) / (q2 * Δ * s2)]]

theorem kerrBLInvMetric_def : kerrBLInvMetric a m x =
    Matrix.of ![![-kerrSigmaSq a m (x 1) (x 2) / (kerrRhoSq a (x 1) (x 2) * kerrDelta a m (x 1)),
      0, 0, -2 * a * m * x 1 / (kerrRhoSq a (x 1) (x 2) * kerrDelta a m (x 1))],
    ![0, kerrDelta a m (x 1) / kerrRhoSq a (x 1) (x 2), 0, 0],
    ![0, 0, 1 / kerrRhoSq a (x 1) (x 2), 0],
    ![-2 * a * m * x 1 / (kerrRhoSq a (x 1) (x 2) * kerrDelta a m (x 1)), 0, 0,
      (kerrDelta a m (x 1) - a ^ 2 * Real.sin (x 2) ^ 2) /
        (kerrRhoSq a (x 1) (x 2) * kerrDelta a m (x 1) * Real.sin (x 2) ^ 2)]] := by rfl

theorem isSymm_kerrBLInvMetric : (kerrBLInvMetric a m x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact Boyer–Lindquist determinant `det(g_BL) = -(|q|⁴ sin² θ)` wherever `Δ(r) ≠ 0` and
`|q|² ≠ 0`. -/
theorem det_kerrBLMetric {a m : ℝ} {x : Fin 4 → ℝ}
    (hΔ : kerrDelta a m (x 1) ≠ 0) (hq : kerrRhoSq a (x 1) (x 2) ≠ 0) :
    (kerrBLMetric a m x).det = -(kerrRhoSq a (x 1) (x 2) ^ 2 * Real.sin (x 2) ^ 2) := by
  have hsc : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := Real.cos_sq' (x 2)
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.det_fin_zero, kerrBLMetric_def, Fin.succAbove,
    Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]
  field_simp [hΔ, hq]
  simp only [kerrSigmaSq_def, kerrRhoSq_def, kerrDelta_def, hsc]
  ring

/-- Right-inverse identity `g_BL * g_BL⁻¹ = 1` away from the horizon and coordinate poles. -/
theorem kerrBLMetric_mul_kerrBLInvMetric {a m : ℝ} {x : Fin 4 → ℝ}
    (hΔ : kerrDelta a m (x 1) ≠ 0) (hq : kerrRhoSq a (x 1) (x 2) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) : kerrBLMetric a m x * kerrBLInvMetric a m x = 1 := by
  have hsc : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := Real.cos_sq' (x 2)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, kerrBLMetric, kerrBLInvMetric] <;>
    field_simp [hΔ, hq, hs] <;>
    simp only [kerrSigmaSq_def, kerrRhoSq_def, kerrDelta_def, hsc] <;> ring

/-- Left-inverse identity `g_BL⁻¹ * g_BL = 1` away from the horizon and coordinate poles. -/
theorem kerrBLInvMetric_mul_kerrBLMetric {a m : ℝ} {x : Fin 4 → ℝ}
    (hΔ : kerrDelta a m (x 1) ≠ 0) (hq : kerrRhoSq a (x 1) (x 2) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) : kerrBLInvMetric a m x * kerrBLMetric a m x = 1 := by
  have h := congrArg Matrix.transpose (kerrBLMetric_mul_kerrBLInvMetric hΔ hq hs)
  rwa [Matrix.transpose_mul, Matrix.transpose_one, (isSymm_kerrBLInvMetric a m x).eq,
    (isSymm_kerrBLMetric a m x).eq] at h

end BoyerLindquist

/-! ### 3. Ingoing Eddington–Finkelstein and Radial-Shift Normalized Coordinates -/

section RadialShiftCoordinates

/-- Kerr metric matrix in radial-shift coordinates `τ = v_+ - t_mod(r)`, `φ̃ = φ_+ - φ_mod(r)` with
radial derivatives `tp = t_mod'(r)` and `pp = φ_mod'(r)` at `x = (τ, r, θ, φ̃)`. -/
def kerrModMetric (a m tp pp : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let θ := x 2
  let q2 := kerrRhoSq a r θ
  let s2 := Real.sin θ ^ 2
  let sig2 := kerrSigmaSq a m r θ
  let g00 := -(1 - 2 * m * r / q2)
  let g03 := -2 * a * m * r * s2 / q2
  let g33 := sig2 * s2 / q2
  let g01 := g00 * tp + 1 + g03 * pp
  let g13 := g03 * tp - a * s2 + g33 * pp
  let g11 := g00 * tp ^ 2 + 2 * tp + 2 * g03 * tp * pp - 2 * a * s2 * pp + g33 * pp ^ 2
  Matrix.of ![![g00, g01, 0, g03],
    ![g01, g11, 0, g13],
    ![0, 0, q2, 0],
    ![g03, g13, 0, g33]]

theorem kerrModMetric_def (a m tp pp : ℝ) (x : Fin 4 → ℝ) :
    kerrModMetric a m tp pp x =
      let r := x 1; let θ := x 2; let q2 := kerrRhoSq a r θ
      let s2 := Real.sin θ ^ 2; let sig2 := kerrSigmaSq a m r θ
      let g00 := -(1 - 2 * m * r / q2); let g03 := -2 * a * m * r * s2 / q2
      let g33 := sig2 * s2 / q2
      Matrix.of ![![g00, g00 * tp + 1 + g03 * pp, 0, g03],
        ![g00 * tp + 1 + g03 * pp,
          g00 * tp ^ 2 + 2 * tp + 2 * g03 * tp * pp - 2 * a * s2 * pp + g33 * pp ^ 2,
          0, g03 * tp - a * s2 + g33 * pp],
        ![0, 0, q2, 0],
        ![g03, g03 * tp - a * s2 + g33 * pp, 0, g33]] := by rfl

theorem isSymm_kerrModMetric (a m tp pp : ℝ) (x : Fin 4 → ℝ) :
    (kerrModMetric a m tp pp x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Inverse Kerr metric matrix in radial-shift coordinates `(τ, r, θ, φ̃)`, smooth across the
future event horizon `Δ(r) = 0`. -/
def kerrModInvMetric (a m tp pp : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let θ := x 2
  let q2 := kerrRhoSq a r θ
  let Δ := kerrDelta a m r
  let R := r ^ 2 + a ^ 2
  let s2 := Real.sin θ ^ 2
  let gi00 := (a ^ 2 * s2 - 2 * R * tp + Δ * tp ^ 2) / q2
  let gi01 := (R - Δ * tp) / q2
  let gi03 := (a * (1 - tp) - pp * (R - Δ * tp)) / q2
  let gi11 := Δ / q2
  let gi13 := (a - Δ * pp) / q2
  let gi33 := (1 / s2 - 2 * a * pp + Δ * pp ^ 2) / q2
  Matrix.of ![![gi00, gi01, 0, gi03],
    ![gi01, gi11, 0, gi13],
    ![0, 0, 1 / q2, 0],
    ![gi03, gi13, 0, gi33]]

theorem kerrModInvMetric_def (a m tp pp : ℝ) (x : Fin 4 → ℝ) :
    kerrModInvMetric a m tp pp x =
      let r := x 1; let θ := x 2; let q2 := kerrRhoSq a r θ
      let Δ := kerrDelta a m r; let R := r ^ 2 + a ^ 2; let s2 := Real.sin θ ^ 2
      Matrix.of ![![(a ^ 2 * s2 - 2 * R * tp + Δ * tp ^ 2) / q2, (R - Δ * tp) / q2, 0,
          (a * (1 - tp) - pp * (R - Δ * tp)) / q2],
        ![(R - Δ * tp) / q2, Δ / q2, 0, (a - Δ * pp) / q2],
        ![0, 0, 1 / q2, 0],
        ![(a * (1 - tp) - pp * (R - Δ * tp)) / q2, (a - Δ * pp) / q2, 0,
          (1 / s2 - 2 * a * pp + Δ * pp ^ 2) / q2]] := by rfl

@[simp, grind =]
theorem kerrModInvMetric_00 (a m tp pp : ℝ) (x : Fin 4 → ℝ) :
    kerrModInvMetric a m tp pp x 0 0 =
      (a ^ 2 * Real.sin (x 2) ^ 2 - 2 * ((x 1) ^ 2 + a ^ 2) * tp +
        kerrDelta a m (x 1) * tp ^ 2) / kerrRhoSq a (x 1) (x 2) := by rfl

@[simp, grind =]
theorem kerrModInvMetric_01 (a m tp pp : ℝ) (x : Fin 4 → ℝ) :
    kerrModInvMetric a m tp pp x 0 1 =
      ((x 1) ^ 2 + a ^ 2 - kerrDelta a m (x 1) * tp) / kerrRhoSq a (x 1) (x 2) := by rfl

@[simp, grind =]
theorem kerrModInvMetric_11 (a m tp pp : ℝ) (x : Fin 4 → ℝ) :
    kerrModInvMetric a m tp pp x 1 1 = kerrDelta a m (x 1) / kerrRhoSq a (x 1) (x 2) := by rfl

@[simp, grind =]
theorem kerrModInvMetric_22 (a m tp pp : ℝ) (x : Fin 4 → ℝ) :
    kerrModInvMetric a m tp pp x 2 2 = 1 / kerrRhoSq a (x 1) (x 2) := by rfl

theorem isSymm_kerrModInvMetric (a m tp pp : ℝ) (x : Fin 4 → ℝ) :
    (kerrModInvMetric a m tp pp x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Equivalence of `(R - Δ tp) / |q|²` with the `1 - μ tp` form whenever `r² + a² ≠ 0`. -/
theorem kerrModInvMetric_01_eq_one_sub_mu {a m tp pp : ℝ} {x : Fin 4 → ℝ}
    (hR : (x 1) ^ 2 + a ^ 2 ≠ 0) :
    kerrModInvMetric a m tp pp x 0 1 =
      ((x 1) ^ 2 + a ^ 2) * (1 - kerrMu a m (x 1) * tp) / kerrRhoSq a (x 1) (x 2) := by
  rw [kerrModInvMetric_01, kerrMu_def]
  field_simp [hR]

/-- Ingoing Eddington–Finkelstein Kerr metric (`tp = 0`, `pp = 0`). -/
def kerrIEFMetric (a m : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  kerrModMetric a m 0 0 x

/-- Ingoing Eddington–Finkelstein inverse Kerr metric (`tp = 0`, `pp = 0`). -/
def kerrIEFInvMetric (a m : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  kerrModInvMetric a m 0 0 x

theorem kerrIEFMetric_def (a m : ℝ) (x : Fin 4 → ℝ) :
    kerrIEFMetric a m x = kerrModMetric a m 0 0 x := by rfl

theorem kerrIEFInvMetric_def (a m : ℝ) (x : Fin 4 → ℝ) :
    kerrIEFInvMetric a m x = kerrModInvMetric a m 0 0 x := by rfl

/-- Unipotent Jacobian matrix `J(tp, pp)` of the radial coordinate shift
`dv_+ = dτ + tp dr`, `dφ_+ = dφ̃ + pp dr`. -/
def kerrModShiftMatrix (tp pp : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, tp, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, pp, 0, 1]]

theorem kerrModShiftMatrix_def (tp pp : ℝ) :
    kerrModShiftMatrix tp pp =
      Matrix.of ![![1, tp, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, pp, 0, 1]] := by rfl

theorem det_kerrModShiftMatrix (tp pp : ℝ) : (kerrModShiftMatrix tp pp).det = 1 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.det_fin_zero, kerrModShiftMatrix_def, Fin.succAbove,
    Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]

theorem kerrModShiftMatrix_mul_neg (tp pp : ℝ) :
    kerrModShiftMatrix tp pp * kerrModShiftMatrix (-tp) (-pp) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, kerrModShiftMatrix]

theorem kerrModMetric_eq_shift_congr (a m tp pp : ℝ) (x : Fin 4 → ℝ) :
    kerrModMetric a m tp pp x =
      (kerrModShiftMatrix tp pp)ᵀ * kerrIEFMetric a m x * kerrModShiftMatrix tp pp := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, kerrModMetric, kerrIEFMetric,
      kerrModShiftMatrix] <;> ring

theorem kerrModInvMetric_eq_shift_congr {a m tp pp : ℝ} {x : Fin 4 → ℝ}
    (hq : kerrRhoSq a (x 1) (x 2) ≠ 0) :
    kerrModInvMetric a m tp pp x =
      kerrModShiftMatrix (-tp) (-pp) * kerrIEFInvMetric a m x *
        (kerrModShiftMatrix (-tp) (-pp))ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, kerrModInvMetric, kerrIEFInvMetric,
      kerrModShiftMatrix]
  all_goals field_simp [hq]; ring

/-- At `a = 0` and `r ≠ 0`, `kerrIEFMetric 0 m` coincides with `efMetric 1 (1 - 2 m / r)`. -/
theorem kerrIEFMetric_zero_eq_efMetric {m : ℝ} {x : Fin 4 → ℝ} (hr : x 1 ≠ 0) :
    kerrIEFMetric 0 m x = efMetric 1 (fun _ r ↦ 1 - 2 * m / r) x := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kerrIEFMetric, kerrModMetric, efMetric_def, kerrRhoSq_zero_left, kerrSigmaSq_zero_left]
  · field_simp [hr]
  · field_simp [hr]

/-- Horizon-regular right-inverse identity `g_IEF * g_IEF⁻¹ = 1` in ingoing Eddington–Finkelstein
coordinates, valid across `Δ(r) = 0`. -/
theorem kerrIEFMetric_mul_kerrIEFInvMetric {a m : ℝ} {x : Fin 4 → ℝ}
    (hq : kerrRhoSq a (x 1) (x 2) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    kerrIEFMetric a m x * kerrIEFInvMetric a m x = 1 := by
  have hsc : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := Real.cos_sq' (x 2)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, kerrIEFMetric, kerrIEFInvMetric,
      kerrModMetric, kerrModInvMetric, mul_inv_cancel₀ hq]
  all_goals
    field_simp [hq, hs]
    simp only [kerrSigmaSq_def, kerrRhoSq_def, kerrDelta_def, hsc]
    ring

/-- Horizon-regular determinant `det(g_mod) = -(|q|⁴ sin² θ)` for arbitrary radial shifts
`(tp, pp)`, requiring only `|q|² ≠ 0` (valid on and across `Δ(r) = 0`). -/
theorem det_kerrModMetric {a m tp pp : ℝ} {x : Fin 4 → ℝ}
    (hq : kerrRhoSq a (x 1) (x 2) ≠ 0) :
    (kerrModMetric a m tp pp x).det = -(kerrRhoSq a (x 1) (x 2) ^ 2 * Real.sin (x 2) ^ 2) := by
  have hsc : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := Real.cos_sq' (x 2)
  rw [kerrModMetric_eq_shift_congr, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_kerrModShiftMatrix, one_mul, mul_one]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.det_fin_zero, kerrIEFMetric_def, kerrModMetric_def,
    Fin.succAbove, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]
  field_simp [hq]
  rw [kerrSigmaSq_def, kerrRhoSq_def, kerrDelta_def, hsc]
  ring

/-- Exact horizon-regular right-inverse identity `g_mod * g_mod⁻¹ = 1` for arbitrary `(tp, pp)`,
requiring only `|q|² ≠ 0` and `sin θ ≠ 0` (valid across the event horizon `Δ(r) = 0`). -/
theorem kerrModMetric_mul_kerrModInvMetric {a m tp pp : ℝ} {x : Fin 4 → ℝ}
    (hq : kerrRhoSq a (x 1) (x 2) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    kerrModMetric a m tp pp x * kerrModInvMetric a m tp pp x = 1 := by
  rw [kerrModMetric_eq_shift_congr, kerrModInvMetric_eq_shift_congr hq]
  have hJ : kerrModShiftMatrix tp pp * kerrModShiftMatrix (-tp) (-pp) = 1 :=
    kerrModShiftMatrix_mul_neg tp pp
  have hJT : (kerrModShiftMatrix tp pp)ᵀ * (kerrModShiftMatrix (-tp) (-pp))ᵀ = 1 := by
    have ht := congrArg Matrix.transpose (kerrModShiftMatrix_mul_neg (-tp) (-pp))
    simpa [Matrix.transpose_mul, neg_neg] using ht
  calc ((kerrModShiftMatrix tp pp)ᵀ * kerrIEFMetric a m x * kerrModShiftMatrix tp pp) *
        (kerrModShiftMatrix (-tp) (-pp) * kerrIEFInvMetric a m x *
          (kerrModShiftMatrix (-tp) (-pp))ᵀ)
      = (kerrModShiftMatrix tp pp)ᵀ * kerrIEFMetric a m x *
          (kerrModShiftMatrix tp pp * kerrModShiftMatrix (-tp) (-pp)) *
          kerrIEFInvMetric a m x * (kerrModShiftMatrix (-tp) (-pp))ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = (kerrModShiftMatrix tp pp)ᵀ *
          (kerrIEFMetric a m x * kerrIEFInvMetric a m x) *
          (kerrModShiftMatrix (-tp) (-pp))ᵀ := by
        rw [hJ, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [kerrIEFMetric_mul_kerrIEFInvMetric hq hs, Matrix.mul_one, hJT]

/-- Exact horizon-regular left-inverse identity `g_mod⁻¹ * g_mod = 1`. -/
theorem kerrModInvMetric_mul_kerrModMetric {a m tp pp : ℝ} {x : Fin 4 → ℝ}
    (hq : kerrRhoSq a (x 1) (x 2) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    kerrModInvMetric a m tp pp x * kerrModMetric a m tp pp x = 1 := by
  have h := congrArg Matrix.transpose (kerrModMetric_mul_kerrModInvMetric (a := a) (m := m)
    (tp := tp) (pp := pp) hq hs)
  rwa [Matrix.transpose_mul, Matrix.transpose_one, (isSymm_kerrModInvMetric a m tp pp x).eq,
    (isSymm_kerrModMetric a m tp pp x).eq] at h

/-- Boyer–Lindquist inverse specialization: setting `tp = (r² + a²) / Δ` and `pp = a / Δ` recovers
`kerrBLInvMetric`. -/
theorem kerrModInvMetric_boyerLindquist {a m : ℝ} {x : Fin 4 → ℝ}
    (hΔ : kerrDelta a m (x 1) ≠ 0) (hq : kerrRhoSq a (x 1) (x 2) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    kerrModInvMetric a m (((x 1) ^ 2 + a ^ 2) / kerrDelta a m (x 1))
      (a / kerrDelta a m (x 1)) x = kerrBLInvMetric a m x := by
  have hsc : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := Real.cos_sq' (x 2)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kerrModInvMetric, kerrBLInvMetric, -div_eq_zero_iff]
  all_goals
    field_simp [hΔ, hq, hs]
    simp only [kerrSigmaSq_def, kerrRhoSq_def, kerrDelta_def, hsc]
    ring

/-- Boyer–Lindquist metric specialization: setting `tp = (r² + a²) / Δ` and `pp = a / Δ` recovers
`kerrBLMetric` by uniqueness of two-sided matrix inverses. -/
theorem kerrModMetric_boyerLindquist {a m : ℝ} {x : Fin 4 → ℝ}
    (hΔ : kerrDelta a m (x 1) ≠ 0) (hq : kerrRhoSq a (x 1) (x 2) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    kerrModMetric a m (((x 1) ^ 2 + a ^ 2) / kerrDelta a m (x 1))
      (a / kerrDelta a m (x 1)) x = kerrBLMetric a m x := by
  set tp := ((x 1) ^ 2 + a ^ 2) / kerrDelta a m (x 1)
  set pp := a / kerrDelta a m (x 1)
  have h1 := kerrModMetric_mul_kerrModInvMetric (a := a) (m := m) (tp := tp) (pp := pp) hq hs
  rw [kerrModInvMetric_boyerLindquist hΔ hq hs] at h1
  calc kerrModMetric a m tp pp x
      = kerrModMetric a m tp pp x * (kerrBLInvMetric a m x * kerrBLMetric a m x) := by
        rw [kerrBLInvMetric_mul_kerrBLMetric hΔ hq hs, Matrix.mul_one]
    _ = (kerrModMetric a m tp pp x * kerrBLInvMetric a m x) * kerrBLMetric a m x := by
        rw [Matrix.mul_assoc]
    _ = kerrBLMetric a m x := by rw [h1, Matrix.one_mul]

/-- Axial parity transformation `(a, φ̃) ↦ (-a, -φ̃)` when `pp = a * pp0` conjugates
`kerrModInvMetric` by `diag(1, 1, 1, -1)`. -/
theorem kerrModInvMetric_axial_parity (a m tp pp0 : ℝ) (x : Fin 4 → ℝ) :
    let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, 1, -1]
    kerrModInvMetric (-a) m tp ((-a) * pp0) x =
      P * kerrModInvMetric a m tp (a * pp0) x * P := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, kerrModInvMetric, kerrRhoSq_neg_left,
      kerrDelta_neg_left] <;> ring

/-! ### 4. Spacelike `τ`-Hypersurface Criteria in Radial-Shift Coordinates -/

private theorem near_far_spacelike_num_pos {a m r θ : ℝ} (h : IsSubextremalKerr a m)
    (hr : m / 2 ≤ r) :
    0 < m ^ 2 * (r ^ 2 + a ^ 2) * (r ^ 2 - m ^ 2) +
      r ^ 4 * (m ^ 2 - a ^ 2 * Real.sin θ ^ 2) + a ^ 2 * r ^ 2 * m ^ 2 + 2 * m ^ 5 * r := by
  have hm : 0 < m := h.mass_pos
  have ha2 : a ^ 2 < m ^ 2 := h.sq_lt_sq
  have hs2 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hterm_sin : 0 ≤ r ^ 4 * (m ^ 2 - a ^ 2 * Real.sin θ ^ 2) := by
    have h1 : a ^ 2 * Real.sin θ ^ 2 ≤ m ^ 2 := by nlinarith [sq_nonneg a]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h1)
  have hcore : (1 / 4 : ℝ) * m ^ 6 ≤
      m ^ 2 * (r ^ 2 + a ^ 2) * (r ^ 2 - m ^ 2) + a ^ 2 * r ^ 2 * m ^ 2 + 2 * m ^ 5 * r := by
    have hr2 : m ^ 2 / 4 ≤ r ^ 2 := by nlinarith
    have hrem : a ^ 2 * m ^ 2 * (m ^ 2 - 2 * r ^ 2) ≤ (1 / 2 : ℝ) * m ^ 6 := by
      by_cases hsign : 0 ≤ m ^ 2 - 2 * r ^ 2
      · have hle : m ^ 2 - 2 * r ^ 2 ≤ m ^ 2 / 2 := by linarith
        have h_am : a ^ 2 * m ^ 2 ≤ m ^ 2 * m ^ 2 :=
          mul_le_mul_of_nonneg_right ha2.le (sq_nonneg m)
        calc a ^ 2 * m ^ 2 * (m ^ 2 - 2 * r ^ 2)
            ≤ (m ^ 2 * m ^ 2) * (m ^ 2 / 2) :=
              mul_le_mul h_am hle hsign (by positivity)
          _ = (1 / 2 : ℝ) * m ^ 6 := by ring
      · push Not at hsign
        have hneg : a ^ 2 * m ^ 2 * (m ^ 2 - 2 * r ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hsign.le
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * m ^ 6 by positivity]
    have h5 : m ^ 6 ≤ 2 * m ^ 5 * r := by
      have hm5 : 0 ≤ m ^ 5 := by positivity
      nlinarith
    have hid : m ^ 2 * (r ^ 2 + a ^ 2) * (r ^ 2 - m ^ 2) + a ^ 2 * r ^ 2 * m ^ 2 +
        2 * m ^ 5 * r =
        m ^ 2 * (r ^ 2 - m ^ 2 / 2) ^ 2 + (2 * m ^ 5 * r - m ^ 6) + (3 / 4 : ℝ) * m ^ 6 -
          a ^ 2 * m ^ 2 * (m ^ 2 - 2 * r ^ 2) := by ring
    rw [hid]
    have hsq0 : 0 ≤ m ^ 2 * (r ^ 2 - m ^ 2 / 2) ^ 2 := by positivity
    linarith
  have hm6 : 0 < (1 / 4 : ℝ) * m ^ 6 := by positivity
  linarith

/-- Near-horizon choice `tp = m² / r²` makes constant-`τ` slices strictly spacelike
(`g^{ττ} < 0`) for every subextremal Kerr spacetime and every `r ≥ m / 2`. -/
theorem kerrModInvMetric_00_lt_zero_of_tmod_near {a m pp : ℝ} (h : IsSubextremalKerr a m)
    {x : Fin 4 → ℝ} (hr : m / 2 ≤ x 1) :
    kerrModInvMetric a m (m ^ 2 / (x 1) ^ 2) pp x 0 0 < 0 := by
  have hm : 0 < m := h.mass_pos
  have hrx : 0 < x 1 := by linarith
  have hq : 0 < kerrRhoSq a (x 1) (x 2) := kerrRhoSq_pos_of_ne_zero hrx.ne'
  have hnum := near_far_spacelike_num_pos (θ := x 2) h hr
  have hid : kerrModInvMetric a m (m ^ 2 / (x 1) ^ 2) pp x 0 0 =
      -(m ^ 2 * ((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 - m ^ 2) +
        (x 1) ^ 4 * (m ^ 2 - a ^ 2 * Real.sin (x 2) ^ 2) +
        a ^ 2 * (x 1) ^ 2 * m ^ 2 + 2 * m ^ 5 * (x 1)) /
        (kerrRhoSq a (x 1) (x 2) * (x 1) ^ 4) := by
    rw [kerrModInvMetric_00, kerrDelta_def]
    field_simp [hq.ne', hrx.ne']
    ring
  rw [hid]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) (by positivity)

/-- Hyperboloidal far-field choice `tp = 2 * (kerrMu a m r)⁻¹ - m² / r²` yields the exact same
negative `g^{ττ}` value wherever `Δ(r) ≠ 0` and `r ≥ m / 2`. -/
theorem kerrModInvMetric_00_lt_zero_of_tmod_far {a m pp : ℝ} (h : IsSubextremalKerr a m)
    {x : Fin 4 → ℝ} (hr : m / 2 ≤ x 1) (hΔ : kerrDelta a m (x 1) ≠ 0) :
    kerrModInvMetric a m (2 * (kerrMu a m (x 1))⁻¹ - m ^ 2 / (x 1) ^ 2) pp x 0 0 < 0 := by
  have hm : 0 < m := h.mass_pos
  have hrx : 0 < x 1 := by linarith
  have hR : (x 1) ^ 2 + a ^ 2 ≠ 0 := by positivity
  have heq : kerrModInvMetric a m (2 * (kerrMu a m (x 1))⁻¹ - m ^ 2 / (x 1) ^ 2) pp x 0 0 =
      kerrModInvMetric a m (m ^ 2 / (x 1) ^ 2) pp x 0 0 := by
    simp only [kerrModInvMetric_00, kerrMu_def, inv_div]
    field_simp [hΔ, hrx.ne', hR]
    ring
  rw [heq]
  exact kerrModInvMetric_00_lt_zero_of_tmod_near h hr

/-- Quadratic root interval characterization of `g^{ττ} < 0` in the exterior region `Δ(r) > 0`. -/
theorem kerrModInvMetric_00_lt_zero_iff_mem_Ioo {a m tp pp : ℝ} {x : Fin 4 → ℝ}
    (hm : 0 ≤ m) (hr : 0 < x 1) (hΔ : 0 < kerrDelta a m (x 1)) :
    kerrModInvMetric a m tp pp x 0 0 < 0 ↔
      tp ∈ Set.Ioo
        (((x 1) ^ 2 + a ^ 2 - Real.sqrt (kerrSigmaSq a m (x 1) (x 2))) / kerrDelta a m (x 1))
        (((x 1) ^ 2 + a ^ 2 + Real.sqrt (kerrSigmaSq a m (x 1) (x 2))) / kerrDelta a m (x 1)) := by
  have hq : 0 < kerrRhoSq a (x 1) (x 2) := kerrRhoSq_pos_of_ne_zero hr.ne'
  have hSig : 0 < kerrSigmaSq a m (x 1) (x 2) := kerrSigmaSq_pos hm hr
  have hsq : Real.sqrt (kerrSigmaSq a m (x 1) (x 2)) ^ 2 = kerrSigmaSq a m (x 1) (x 2) :=
    Real.sq_sqrt hSig.le
  set r := x 1; set θ := x 2; set Δ := kerrDelta a m r; set R := r ^ 2 + a ^ 2
  set S := Real.sqrt (kerrSigmaSq a m r θ)
  have hS : 0 < S := Real.sqrt_pos.mpr hSig
  have hfac : a ^ 2 * Real.sin θ ^ 2 - 2 * R * tp + Δ * tp ^ 2 =
      Δ * (tp - (R - S) / Δ) * (tp - (R + S) / Δ) := by
    field_simp [hΔ.ne']
    nlinarith [kerrSigmaSq_def a m r θ]
  rw [kerrModInvMetric_00, div_lt_iff₀ hq, zero_mul, hfac]
  simp only [Set.mem_Ioo]
  constructor
  · intro hneg
    have hprod : (tp - (R - S) / Δ) * (tp - (R + S) / Δ) < 0 := by nlinarith
    rcases mul_neg_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exfalso
      have hlt : (R - S) / Δ < (R + S) / Δ := div_lt_div_of_pos_right (by linarith) hΔ
      linarith
  · rintro ⟨h1, h2⟩
    have hprod : (tp - (R - S) / Δ) * (tp - (R + S) / Δ) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr h1) (sub_neg.mpr h2)
    nlinarith

end RadialShiftCoordinates

end Lorentzian
