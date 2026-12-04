module

public import TauCeti.Analysis.Calculus.Taylor.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Uniform Forward Finite-Difference Approximations

First-order and second-order forward finite-difference derivative approximations on arbitrary
(possibly non-uniform) grids, algebraic denominator factorization, polynomial exactness on affine
and quadratic functions, specialization to uniform step sizes, and quantitative Taylor truncation
error bounds.

## Main declarations

* `NumericalAnalysis.fwdDiff1`: first-order forward finite difference
  `(t₁ - t₀)⁻¹ • (x t₁ - x t₀)`.
* `NumericalAnalysis.fwdDiff2`: second-order three-point forward finite difference on nodes
  `(t₀, t₁, t₂)`.
* `NumericalAnalysis.fwdDiff2_denom_eq`: algebraic factorization of the three-point denominator
  as `(t₁ - t₀) * (t₂ - t₁) * (t₂ - t₀)`.
* `NumericalAnalysis.fwdDiff1_affine`: exactness of `fwdDiff1` on affine curves.
* `NumericalAnalysis.fwdDiff2_quadratic`: exactness of `fwdDiff2` on quadratic curves.
* `NumericalAnalysis.fwdDiff2_uniform`: reduction of `fwdDiff2` on uniform nodes `t₀, t₀ + h,
  t₀ + 2h` to `(-(x (t₀ + 2h)) + 4 • x (t₀ + h) - 3 • x t₀) / (2h)`.
* `NumericalAnalysis.abs_fwdDiff1_sub_deriv_le`: `O(|t₁ - t₀|)` truncation bound for `C²` functions.
* `NumericalAnalysis.abs_fwdDiff2_sub_deriv_le`: `O(|t₁ - t₀| * |t₂ - t₀|)` truncation bound for
  `C³` functions.
-/

public section

open Filter Set

namespace NumericalAnalysis

section Algebraic
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- First-order forward finite difference `(t₁ - t₀)⁻¹ • (x t₁ - x t₀)` on an arbitrary grid. -/
@[expose] noncomputable def fwdDiff1 (x : ℝ → E) (t₀ t₁ : ℝ) : E :=
  (t₁ - t₀)⁻¹ • (x t₁ - x t₀)

lemma fwdDiff1_def (x : ℝ → E) (t₀ t₁ : ℝ) :
    fwdDiff1 x t₀ t₁ = (t₁ - t₀)⁻¹ • (x t₁ - x t₀) := rfl

@[simp, grind =]
lemma fwdDiff1_apply (x : ℝ → E) (t₀ t₁ : ℝ) :
    fwdDiff1 x t₀ t₁ = (t₁ - t₀)⁻¹ • (x t₁ - x t₀) := rfl

/-- Second-order three-point forward finite difference on arbitrary nodes `t₀, t₁, t₂`,
eliminating the second-derivative term from the two-step Taylor expansion. -/
@[expose] noncomputable def fwdDiff2 (x : ℝ → E) (t₀ t₁ t₂ : ℝ) : E :=
  (((t₁ - t₀) * ((t₂ - t₀) ^ 2 - (t₁ - t₀) ^ 2) - (t₂ - t₁) * (t₁ - t₀) ^ 2))⁻¹ •
    (((t₂ - t₀) ^ 2 - (t₁ - t₀) ^ 2) • (x t₁ - x t₀) - (t₁ - t₀) ^ 2 • (x t₂ - x t₁))

lemma fwdDiff2_def (x : ℝ → E) (t₀ t₁ t₂ : ℝ) :
    fwdDiff2 x t₀ t₁ t₂ =
      (((t₁ - t₀) * ((t₂ - t₀) ^ 2 - (t₁ - t₀) ^ 2) - (t₂ - t₁) * (t₁ - t₀) ^ 2))⁻¹ •
        (((t₂ - t₀) ^ 2 - (t₁ - t₀) ^ 2) • (x t₁ - x t₀) - (t₁ - t₀) ^ 2 • (x t₂ - x t₁)) :=
  rfl

@[simp, grind =]
lemma fwdDiff2_apply (x : ℝ → E) (t₀ t₁ t₂ : ℝ) :
    fwdDiff2 x t₀ t₁ t₂ =
      (((t₁ - t₀) * ((t₂ - t₀) ^ 2 - (t₁ - t₀) ^ 2) - (t₂ - t₁) * (t₁ - t₀) ^ 2))⁻¹ •
        (((t₂ - t₀) ^ 2 - (t₁ - t₀) ^ 2) • (x t₁ - x t₀) - (t₁ - t₀) ^ 2 • (x t₂ - x t₁)) :=
  rfl

/-- Algebraic factorization of the three-point forward-difference denominator:
`(t₁ - t₀)((t₂ - t₀)² - (t₁ - t₀)²) - (t₂ - t₁)(t₁ - t₀)² = (t₁ - t₀)(t₂ - t₁)(t₂ - t₀)`. -/
theorem fwdDiff2_denom_eq (t₀ t₁ t₂ : ℝ) :
    (t₁ - t₀) * ((t₂ - t₀) ^ 2 - (t₁ - t₀) ^ 2) - (t₂ - t₁) * (t₁ - t₀) ^ 2 =
      (t₁ - t₀) * (t₂ - t₁) * (t₂ - t₀) := by
  ring

/-- `fwdDiff1` recovers the exact slope `c₁` on every affine curve `t ↦ c₀ + (t - t₀) • c₁`
whenever `t₁ ≠ t₀`. -/
theorem fwdDiff1_affine (c₀ c₁ : E) {t₀ t₁ : ℝ} (h01 : t₁ ≠ t₀) :
    fwdDiff1 (fun t ↦ c₀ + (t - t₀) • c₁) t₀ t₁ = c₁ := by
  simp only [fwdDiff1_apply, sub_self, zero_smul, add_zero, add_sub_cancel_left]
  rw [← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h01), one_smul]

/-- `fwdDiff2` recovers the exact first derivative `c₁` at `t₀` on every quadratic curve
`t ↦ c₀ + (t - t₀) • c₁ + ((t - t₀) ^ 2) • c₂` whenever `t₀, t₁, t₂` are pairwise distinct. -/
theorem fwdDiff2_quadratic (c₀ c₁ c₂ : E) {t₀ t₁ t₂ : ℝ}
    (h01 : t₁ ≠ t₀) (h12 : t₂ ≠ t₁) (h02 : t₂ ≠ t₀) :
    fwdDiff2 (fun t ↦ c₀ + (t - t₀) • c₁ + ((t - t₀) ^ 2) • c₂) t₀ t₁ t₂ = c₁ := by
  set h₁ : ℝ := t₁ - t₀
  set h₂ : ℝ := t₂ - t₀
  set h₁₂ : ℝ := t₂ - t₁
  have hh₁ : h₁ ≠ 0 := sub_ne_zero.mpr h01
  have hh₁₂ : h₁₂ ≠ 0 := sub_ne_zero.mpr h12
  have hh₂ : h₂ ≠ 0 := sub_ne_zero.mpr h02
  have hden : h₁ * (h₂ ^ 2 - h₁ ^ 2) - h₁₂ * h₁ ^ 2 = h₁ * h₁₂ * h₂ := by
    dsimp [h₁, h₂, h₁₂]; ring
  have hden_ne : h₁ * h₁₂ * h₂ ≠ 0 := mul_ne_zero (mul_ne_zero hh₁ hh₁₂) hh₂
  have hnum :
      (h₂ ^ 2 - h₁ ^ 2) •
          ((c₀ + h₁ • c₁ + (h₁ ^ 2) • c₂) - (c₀ + ((t₀ - t₀) • c₁) + ((t₀ - t₀) ^ 2) • c₂)) -
        h₁ ^ 2 •
          ((c₀ + h₂ • c₁ + (h₂ ^ 2) • c₂) - (c₀ + h₁ • c₁ + (h₁ ^ 2) • c₂)) =
      (h₁ * h₁₂ * h₂) • c₁ := by
    have hsub1 : (c₀ + h₁ • c₁ + (h₁ ^ 2) • c₂) -
        (c₀ + ((t₀ - t₀) • c₁) + ((t₀ - t₀) ^ 2) • c₂) =
        h₁ • c₁ + (h₁ ^ 2) • c₂ := by
      simp only [sub_self, zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      abel_nf
    have hsub2 : (c₀ + h₂ • c₁ + (h₂ ^ 2) • c₂) - (c₀ + h₁ • c₁ + (h₁ ^ 2) • c₂) =
        (h₂ - h₁) • c₁ + (h₂ ^ 2 - h₁ ^ 2) • c₂ := by
      rw [sub_smul, sub_smul]
      dsimp [h₁, h₂]
      module
    rw [hsub1, hsub2, smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
    have hcoeff1 : (h₂ ^ 2 - h₁ ^ 2) * h₁ - h₁ ^ 2 * (h₂ - h₁) = h₁ * h₁₂ * h₂ := by
      dsimp [h₁, h₂, h₁₂]; ring
    have hcoeff2 : (h₂ ^ 2 - h₁ ^ 2) * h₁ ^ 2 - h₁ ^ 2 * (h₂ ^ 2 - h₁ ^ 2) = 0 := by ring
    calc
      ((h₂ ^ 2 - h₁ ^ 2) * h₁) • c₁ + ((h₂ ^ 2 - h₁ ^ 2) * h₁ ^ 2) • c₂ -
          ((h₁ ^ 2 * (h₂ - h₁)) • c₁ + (h₁ ^ 2 * (h₂ ^ 2 - h₁ ^ 2)) • c₂)
        = ((h₂ ^ 2 - h₁ ^ 2) * h₁ - h₁ ^ 2 * (h₂ - h₁)) • c₁ +
            ((h₂ ^ 2 - h₁ ^ 2) * h₁ ^ 2 - h₁ ^ 2 * (h₂ ^ 2 - h₁ ^ 2)) • c₂ := by
          rw [sub_smul, sub_smul]; abel_nf
      _ = (h₁ * h₁₂ * h₂) • c₁ := by rw [hcoeff1, hcoeff2, zero_smul, add_zero]
  simp only [fwdDiff2_apply]
  change (h₁ * (h₂ ^ 2 - h₁ ^ 2) - h₁₂ * h₁ ^ 2)⁻¹ •
    ((h₂ ^ 2 - h₁ ^ 2) •
        ((c₀ + h₁ • c₁ + (h₁ ^ 2) • c₂) - (c₀ + ((t₀ - t₀) • c₁) + ((t₀ - t₀) ^ 2) • c₂)) -
      h₁ ^ 2 •
        ((c₀ + h₂ • c₁ + (h₂ ^ 2) • c₂) - (c₀ + h₁ • c₁ + (h₁ ^ 2) • c₂))) = c₁
  rw [hden, hnum, ← mul_smul, inv_mul_cancel₀ hden_ne, one_smul]

/-- Specialization of `fwdDiff2` to uniform spacing `t₁ = t₀ + h`, `t₂ = t₀ + 2h` (`h ≠ 0`),
yielding the three-point forward stencil
`(2h)⁻¹ • (-x(t₀ + 2h) + 4 x(t₀ + h) - 3 x(t₀))`. -/
theorem fwdDiff2_uniform (x : ℝ → E) (t₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    fwdDiff2 x t₀ (t₀ + h) (t₀ + 2 * h) =
      (2 * h)⁻¹ • (-(x (t₀ + 2 * h)) + (4 : ℝ) • x (t₀ + h) - (3 : ℝ) • x t₀) := by
  have h1 : t₀ + h - t₀ = h := by ring
  have h2 : t₀ + 2 * h - t₀ = 2 * h := by ring
  have h12 : t₀ + 2 * h - (t₀ + h) = h := by ring
  simp only [fwdDiff2_apply, h1, h2, h12]
  have hden : h * ((2 * h) ^ 2 - h ^ 2) - h * h ^ 2 = (2 * h) * h ^ 2 := by ring
  have hc1 : (2 * h) ^ 2 - h ^ 2 = 3 * h ^ 2 := by ring
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  rw [hden, hc1, mul_inv, mul_smul]
  congr 1
  have hs1 : (h ^ 2)⁻¹ * (3 * h ^ 2) = 3 := by field_simp [hh2]
  have hs2 : (h ^ 2)⁻¹ * h ^ 2 = 1 := inv_mul_cancel₀ hh2
  rw [smul_sub, ← mul_smul, ← mul_smul, hs1, hs2, one_smul]
  module

end Algebraic

section TruncationBounds

/-- First-order Taylor truncation error bound for `fwdDiff1` on `C²` scalar functions:
`|fwdDiff1 x t₀ t₁ - deriv x t₀| ≤ M₂ * |t₁ - t₀| / 2`. -/
theorem abs_fwdDiff1_sub_deriv_le {x : ℝ → ℝ} {M₂ t₀ t₁ : ℝ} (ht : t₁ ≠ t₀)
    (hx : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 x t)
    (hM₂ : ∀ t ∈ uIoo t₀ t₁, |iteratedDeriv 2 x t| ≤ M₂) :
    |fwdDiff1 x t₀ t₁ - deriv x t₀| ≤ M₂ * |t₁ - t₀| / 2 := by
  have htay := TauCeti.abs_sub_taylorWithinEval_le (n := 1) hx hM₂
  have hpoly : taylorWithinEval x 1 univ t₀ t₁ = x t₀ + deriv x t₀ * (t₁ - t₀) := by
    rw [taylorWithinEval_succ]
    simp [mul_comm]
  rw [hpoly] at htay
  have hdiff : fwdDiff1 x t₀ t₁ - deriv x t₀ =
      (t₁ - t₀)⁻¹ * (x t₁ - (x t₀ + deriv x t₀ * (t₁ - t₀))) := by
    simp only [fwdDiff1_apply, smul_eq_mul]
    field_simp [sub_ne_zero.mpr ht]
    ring
  rw [hdiff, abs_mul, abs_inv]
  have hpos : 0 < |t₁ - t₀| := abs_pos.mpr (sub_ne_zero.mpr ht)
  calc
    |t₁ - t₀|⁻¹ * |x t₁ - (x t₀ + deriv x t₀ * (t₁ - t₀))|
      ≤ |t₁ - t₀|⁻¹ * (M₂ * |t₁ - t₀| ^ 2 / (Nat.factorial 2 : ℝ)) := by
        gcongr
    _ = M₂ * |t₁ - t₀| / 2 := by
        norm_num [Nat.factorial]
        rw [← sq_abs]
        field_simp [hpos.ne']

/-- Second-order Taylor truncation error bound for `fwdDiff2` on `C³` scalar functions over
ordered nodes `t₀ < t₁ < t₂`:
`|fwdDiff2 x t₀ t₁ t₂ - deriv x t₀| ≤`
`M₃ * (t₁ - t₀) * (t₂ - t₀) * (t₁ + t₂ - 2 * t₀) / (6 * (t₂ - t₁))`. -/
theorem abs_fwdDiff2_sub_deriv_le {x : ℝ → ℝ} {M₃ t₀ t₁ t₂ : ℝ}
    (h01 : t₀ < t₁) (h12 : t₁ < t₂)
    (hx : ∀ t ∈ uIcc t₀ t₂, ContDiffAt ℝ 3 x t)
    (hM₃ : ∀ t ∈ uIoo t₀ t₂, |iteratedDeriv 3 x t| ≤ M₃) :
    |fwdDiff2 x t₀ t₁ t₂ - deriv x t₀| ≤
      M₃ * (t₁ - t₀) * (t₂ - t₀) * (t₁ + t₂ - 2 * t₀) / (6 * (t₂ - t₁)) := by
  have h02 : t₀ < t₂ := lt_trans h01 h12
  have hu01 : uIcc t₀ t₁ ⊆ uIcc t₀ t₂ := by
    rw [uIcc_of_le h01.le, uIcc_of_le h02.le]
    exact Icc_subset_Icc_right h12.le
  have hoo01 : uIoo t₀ t₁ ⊆ uIoo t₀ t₂ := by
    rw [uIoo_of_le h01.le, uIoo_of_le h02.le]
    exact Ioo_subset_Ioo_right h12.le
  have htay1 := TauCeti.abs_sub_taylorWithinEval_le (n := 2)
    (fun t ht ↦ hx t (hu01 ht)) (fun t ht ↦ hM₃ t (hoo01 ht))
  have htay2 := TauCeti.abs_sub_taylorWithinEval_le (n := 2) hx hM₃
  rw [TauCeti.taylorWithinEval_univ_two] at htay1 htay2
  set h₁ : ℝ := t₁ - t₀
  set h₂ : ℝ := t₂ - t₀
  set h₁₂ : ℝ := t₂ - t₁
  have hh₁ : 0 < h₁ := sub_pos.mpr h01
  have hh₁₂ : 0 < h₁₂ := sub_pos.mpr h12
  have hh₂ : 0 < h₂ := sub_pos.mpr h02
  have hden : h₁ * (h₂ ^ 2 - h₁ ^ 2) - h₁₂ * h₁ ^ 2 = h₁ * h₁₂ * h₂ := by
    dsimp [h₁, h₂, h₁₂]; ring
  have hden_pos : 0 < h₁ * h₁₂ * h₂ := mul_pos (mul_pos hh₁ hh₁₂) hh₂
  set R₁ : ℝ := x t₁ - (x t₀ + deriv x t₀ * h₁ + 1 / 2 * deriv (deriv x) t₀ * h₁ ^ 2)
  set R₂ : ℝ := x t₂ - (x t₀ + deriv x t₀ * h₂ + 1 / 2 * deriv (deriv x) t₀ * h₂ ^ 2)
  have hR₁ : |R₁| ≤ M₃ * h₁ ^ 3 / 6 := by
    have h1' : |R₁| ≤ M₃ * |h₁| ^ 3 / (Nat.factorial 3 : ℝ) := htay1
    rw [abs_of_pos hh₁] at h1'
    simpa [Nat.factorial] using h1'
  have hR₂ : |R₂| ≤ M₃ * h₂ ^ 3 / 6 := by
    have h2' : |R₂| ≤ M₃ * |h₂| ^ 3 / (Nat.factorial 3 : ℝ) := htay2
    rw [abs_of_pos hh₂] at h2'
    simpa [Nat.factorial] using h2'
  have hid : fwdDiff2 x t₀ t₁ t₂ - deriv x t₀ =
      (h₁ * h₁₂ * h₂)⁻¹ * (h₂ ^ 2 * R₁ - h₁ ^ 2 * R₂) := by
    have hx₁ : x t₁ - x t₀ = deriv x t₀ * h₁ + 1 / 2 * deriv (deriv x) t₀ * h₁ ^ 2 + R₁ := by
      dsimp [R₁]; ring
    have hx₂ : x t₂ - x t₁ =
        deriv x t₀ * h₁₂ + 1 / 2 * deriv (deriv x) t₀ * (h₂ ^ 2 - h₁ ^ 2) + (R₂ - R₁) := by
      dsimp [R₁, R₂, h₁, h₂, h₁₂]; ring
    simp only [fwdDiff2_apply, smul_eq_mul]
    change (h₁ * (h₂ ^ 2 - h₁ ^ 2) - h₁₂ * h₁ ^ 2)⁻¹ *
      ((h₂ ^ 2 - h₁ ^ 2) * (x t₁ - x t₀) - h₁ ^ 2 * (x t₂ - x t₁)) - deriv x t₀ =
      (h₁ * h₁₂ * h₂)⁻¹ * (h₂ ^ 2 * R₁ - h₁ ^ 2 * R₂)
    rw [hden, hx₁, hx₂]
    have hlin : (h₂ ^ 2 - h₁ ^ 2) * (deriv x t₀ * h₁ + 1 / 2 * deriv (deriv x) t₀ * h₁ ^ 2 + R₁) -
        h₁ ^ 2 * (deriv x t₀ * h₁₂ + 1 / 2 * deriv (deriv x) t₀ * (h₂ ^ 2 - h₁ ^ 2) + (R₂ - R₁)) =
        (h₁ * h₁₂ * h₂) * deriv x t₀ + (h₂ ^ 2 * R₁ - h₁ ^ 2 * R₂) := by
      dsimp [h₁, h₂, h₁₂]; ring
    rw [hlin]
    field_simp [hden_pos.ne']
    ring
  rw [hid, abs_mul, abs_inv, abs_of_pos hden_pos]
  have htri : |h₂ ^ 2 * R₁ - h₁ ^ 2 * R₂| ≤ M₃ / 6 * h₁ ^ 2 * h₂ ^ 2 * (h₁ + h₂) := by
    calc
      |h₂ ^ 2 * R₁ - h₁ ^ 2 * R₂|
        ≤ |h₂ ^ 2 * R₁| + |h₁ ^ 2 * R₂| := abs_sub _ _
      _ = h₂ ^ 2 * |R₁| + h₁ ^ 2 * |R₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h₂), abs_of_nonneg (sq_nonneg h₁)]
      _ ≤ h₂ ^ 2 * (M₃ * h₁ ^ 3 / 6) + h₁ ^ 2 * (M₃ * h₂ ^ 3 / 6) := by
          gcongr
      _ = M₃ / 6 * h₁ ^ 2 * h₂ ^ 2 * (h₁ + h₂) := by ring
  calc
    (h₁ * h₁₂ * h₂)⁻¹ * |h₂ ^ 2 * R₁ - h₁ ^ 2 * R₂|
      ≤ (h₁ * h₁₂ * h₂)⁻¹ * (M₃ / 6 * h₁ ^ 2 * h₂ ^ 2 * (h₁ + h₂)) := by
          gcongr
    _ = M₃ * h₁ * h₂ * (h₁ + h₂) / (6 * h₁₂) := by
          field_simp [hh₁.ne', hh₁₂.ne', hh₂.ne']
    _ = M₃ * (t₁ - t₀) * (t₂ - t₀) * (t₁ + t₂ - 2 * t₀) / (6 * (t₂ - t₁)) := by
          dsimp [h₁, h₂, h₁₂]; ring

end TruncationBounds

end NumericalAnalysis
