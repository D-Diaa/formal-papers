module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import PaperLib.Analysis.Complex.ThreeCircles
import PaperLib.NumericalAnalysis.Approximation.Joukowsky
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Polynomial

/-!
# Subinterval-to-Origin Bounds for Unit-Disk Analytic Functions

This module proves the Borwein--Erdélyi--Kós subinterval-to-origin inequality for holomorphic
functions on the open complex unit disk `Metric.ball (0 : ℂ) 1` satisfying the radial growth bound
`‖f z‖ ≤ (1 - ‖z‖)⁻¹`: for every `a ∈ (0, 1]`, the value at the origin is controlled by the
supremum of `‖f‖` on `[1 - a, 1 - a / 2]` (and hence on `[1 - a, 1]`) via explicit universal
constants `c₁ = 16` and `c₂ = 16 * Real.log 16`.

The proof regularizes `f` near `1` via `F(z) = (1 - z) ^ 2 * f(z)`, pulls `F` back along the
real-center unit-disk Möbius automorphism `Complex.diskMoebiusShift β` (`β = 1 - 3 * a / 4`) so
that `[-1 / 9, 1 / 9]` maps into `[1 - a, 1 - a / 2]` while `‖F(Φ_β(ζ))‖ ≤ 16` on
`‖ζ‖ ≤ 1 - 3 * a / 8`, and then pulls back further along the scaled Joukowsky map
`w ↦ Complex.joukowsky w / 9` to apply Hadamard's three-circles theorem
(`Complex.norm_le_rpow_annulusExponent`) on a concentric annulus sending the unit circle onto
`[-1 / 9, 1 / 9]` and an interior point `-r` to `0`.

## Main declarations

* `Complex.diskMoebiusShift`, `Complex.diskMoebiusShift_def`, `Complex.diskMoebiusShift_zero`,
  `Complex.diskMoebiusShift_zero_left`, `Complex.diskMoebiusShift_neg_self`,
  `Complex.diskMoebiusShift_ofReal`, `Complex.one_sub_norm_diskMoebiusShift_sq`,
  `Complex.one_sub_diskMoebiusShift`, `Complex.norm_diskMoebiusShift_lt_one`,
  `Complex.mapsTo_diskMoebiusShift_ball`, `Complex.differentiableOn_diskMoebiusShift_ball`,
  `Complex.diskMoebiusShift_neg_diskMoebiusShift`: real-center unit-disk Möbius shift and its
  conformal mapping identities.
* `Complex.bddAbove_norm_image_Icc_sub_half`,
  `Complex.norm_zero_rpow_le_exp_mul_sSup_Icc_sub_half`: explicit-constant (`c₁ = 16`,
  `c₂ = 16 * Real.log 16`) subinterval-to-origin bound on `Set.Icc (1 - a) (1 - a / 2)`.
* `Complex.enorm_zero_rpow_le_exp_mul_iSup_Icc`,
  `Complex.exists_subinterval_origin_enorm_bound`,
  `Complex.exists_subinterval_origin_enorm_bound_of_lt`: unconditional `ℝ≥0∞`-valued bounds on
  `Set.Icc (1 - a) 1` under `≤ (1 - ‖z‖)⁻¹` and `< (1 - ‖z‖)⁻¹`, free of real-supremum
  unboundedness collapse.
* `Complex.norm_zero_rpow_le_exp_mul_sSup_Icc`,
  `Complex.norm_zero_rpow_le_exp_mul_sSup_Icc_of_continuousOn`,
  `Complex.exists_subinterval_origin_sSup_bound`: real `sSup` bounds on `Set.Icc (1 - a) 1` under
  `BddAbove` or continuity on `Complex.ofReal '' Set.Icc (1 - a) 1`.
* `Polynomial.norm_eval_le_inv_one_sub_norm`,
  `Polynomial.norm_eval_zero_rpow_le_exp_mul_sSup_Icc`: unit-disk growth bound and
  subinterval-to-origin bound for complex polynomials with `∀ i, ‖P.coeff i‖ ≤ 1`.
* `Polynomial.exists_nonconst_subinterval_origin_witness`,
  `Complex.exists_strict_growth_not_bddAbove_Icc_witness`,
  `Complex.not_exists_subinterval_origin_bound_without_growth`: non-constant joint non-vacuity,
  boundary-blowup, and growth-hypothesis sharpness witnesses.
-/

public section

open Metric Set
open scoped ENNReal Polynomial

namespace Complex

/-! ### Real-center unit-disk Möbius shifts -/

/-- The unit-disk Möbius transformation `ζ ↦ (ζ + β) / (1 + β * ζ)` associated with a real shift
parameter `β ∈ ℝ`, sending `0` to `β` and `-β` to `0`. -/
noncomputable def diskMoebiusShift (β : ℝ) (ζ : ℂ) : ℂ :=
  (ζ + (β : ℂ)) / (1 + (β : ℂ) * ζ)

/-- Definitional formula for `Complex.diskMoebiusShift`. -/
theorem diskMoebiusShift_def (β : ℝ) (ζ : ℂ) :
    diskMoebiusShift β ζ = (ζ + (β : ℂ)) / (1 + (β : ℂ) * ζ) := by
  rfl

/-- At `ζ = 0`, `Complex.diskMoebiusShift β` evaluates to `β`. -/
@[simp, grind =]
theorem diskMoebiusShift_zero (β : ℝ) : diskMoebiusShift β 0 = (β : ℂ) := by
  simp [diskMoebiusShift]

/-- For shift parameter `β = 0`, `Complex.diskMoebiusShift 0` is the identity map on `ℂ`. -/
@[simp, grind =]
theorem diskMoebiusShift_zero_left (ζ : ℂ) : diskMoebiusShift 0 ζ = ζ := by
  simp [diskMoebiusShift]

/-- At `ζ = -β`, `Complex.diskMoebiusShift β` evaluates to `0`. -/
@[simp, grind =]
theorem diskMoebiusShift_neg_self (β : ℝ) : diskMoebiusShift β (-(β : ℂ)) = 0 := by
  simp [diskMoebiusShift]

/-- `Complex.diskMoebiusShift` commutes with the real-to-complex coercion `ℝ → ℂ`. -/
@[simp, grind =]
theorem diskMoebiusShift_ofReal (β s : ℝ) :
    diskMoebiusShift β (s : ℂ) = (((s + β) / (1 + β * s) : ℝ) : ℂ) := by
  simp [diskMoebiusShift]

private lemma one_add_ofReal_mul_ne_zero {β : ℝ} (hβ : β ∈ Ioo (-1 : ℝ) 1) {ζ : ℂ}
    (hζ : ‖ζ‖ < 1) : 1 + (β : ℂ) * ζ ≠ 0 := by
  have habs : |β| < 1 := abs_lt.mpr hβ
  have hprod : ‖(β : ℂ) * ζ‖ < 1 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg β, norm_nonneg ζ]
  intro hzero
  have hneg : (β : ℂ) * ζ = -1 := eq_neg_of_add_eq_zero_right hzero
  have hnorm_one : ‖(β : ℂ) * ζ‖ = 1 := by rw [hneg, norm_neg, norm_one]
  linarith

private lemma norm_one_add_mul_sq_sub_norm_add_sq (β : ℝ) (ζ : ℂ) :
    ‖1 + (β : ℂ) * ζ‖ ^ 2 - ‖ζ + (β : ℂ)‖ ^ 2 = (1 - β ^ 2) * (1 - ‖ζ‖ ^ 2) := by
  simp only [← normSq_eq_norm_sq, normSq_apply, add_re, one_re, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero, add_im, one_im, mul_im, add_zero, zero_add]
  ring

/-- Exact radial-deficit identity for `Complex.diskMoebiusShift`: whenever `1 + β * ζ ≠ 0`,
`1 - ‖diskMoebiusShift β ζ‖ ^ 2 = (1 - β ^ 2) * (1 - ‖ζ‖ ^ 2) / ‖1 + β * ζ‖ ^ 2`. -/
theorem one_sub_norm_diskMoebiusShift_sq {β : ℝ} {ζ : ℂ} (hne : 1 + (β : ℂ) * ζ ≠ 0) :
    1 - ‖diskMoebiusShift β ζ‖ ^ 2 =
      (1 - β ^ 2) * (1 - ‖ζ‖ ^ 2) / ‖1 + (β : ℂ) * ζ‖ ^ 2 := by
  have hnorm_ne : ‖1 + (β : ℂ) * ζ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  rw [diskMoebiusShift_def, norm_div, div_pow, one_sub_div hnorm_ne,
    norm_one_add_mul_sq_sub_norm_add_sq]

/-- Exact boundary-factor identity at `1` for `Complex.diskMoebiusShift`: whenever
`1 + β * ζ ≠ 0`, `1 - diskMoebiusShift β ζ = (1 - β) * (1 - ζ) / (1 + β * ζ)`. -/
theorem one_sub_diskMoebiusShift {β : ℝ} {ζ : ℂ} (hne : 1 + (β : ℂ) * ζ ≠ 0) :
    1 - diskMoebiusShift β ζ = (1 - (β : ℂ)) * (1 - ζ) / (1 + (β : ℂ) * ζ) := by
  rw [diskMoebiusShift_def, one_sub_div hne]
  congr 1
  ring

/-- For `β ∈ (-1, 1)` and `‖ζ‖ < 1`, `Complex.diskMoebiusShift β ζ` has norm strictly less than
`1`. -/
theorem norm_diskMoebiusShift_lt_one {β : ℝ} (hβ : β ∈ Ioo (-1 : ℝ) 1) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    ‖diskMoebiusShift β ζ‖ < 1 := by
  have hne := one_add_ofReal_mul_ne_zero hβ hζ
  have hβ_sq : 0 < 1 - β ^ 2 := by nlinarith [hβ.1, hβ.2]
  have hζ_sq : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  have hden_pos : 0 < ‖1 + (β : ℂ) * ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hpos : 0 < 1 - ‖diskMoebiusShift β ζ‖ ^ 2 := by
    rw [one_sub_norm_diskMoebiusShift_sq hne]
    exact div_pos (mul_pos hβ_sq hζ_sq) hden_pos
  nlinarith [norm_nonneg (diskMoebiusShift β ζ)]

/-- For `β ∈ (-1, 1)`, `Complex.diskMoebiusShift β` maps the open unit disk `Metric.ball 0 1` into
itself. -/
theorem mapsTo_diskMoebiusShift_ball {β : ℝ} (hβ : β ∈ Ioo (-1 : ℝ) 1) :
    MapsTo (diskMoebiusShift β) (ball 0 1) (ball 0 1) :=
  fun _ hζ ↦ mem_ball_zero_iff.mpr (norm_diskMoebiusShift_lt_one hβ (mem_ball_zero_iff.mp hζ))

/-- For `β ∈ (-1, 1)`, `Complex.diskMoebiusShift β` is complex-differentiable on the open unit disk
`Metric.ball 0 1`. -/
theorem differentiableOn_diskMoebiusShift_ball {β : ℝ} (hβ : β ∈ Ioo (-1 : ℝ) 1) :
    DifferentiableOn ℂ (diskMoebiusShift β) (ball 0 1) := by
  intro ζ hζ
  have hne := one_add_ofReal_mul_ne_zero hβ (mem_ball_zero_iff.mp hζ)
  exact ((differentiableAt_id.add (differentiableAt_const (β : ℂ))).div
    ((differentiableAt_const (1 : ℂ)).add (differentiableAt_id.const_mul (β : ℂ)))
    hne).differentiableWithinAt

/-- Involutive inversion on the open unit disk: for `β ∈ (-1, 1)` and `‖ζ‖ < 1`, applying
`Complex.diskMoebiusShift (-β)` to `Complex.diskMoebiusShift β ζ` recovers `ζ`. -/
theorem diskMoebiusShift_neg_diskMoebiusShift {β : ℝ} (hβ : β ∈ Ioo (-1 : ℝ) 1) {ζ : ℂ}
    (hζ : ‖ζ‖ < 1) : diskMoebiusShift (-β) (diskMoebiusShift β ζ) = ζ := by
  have hne₁ := one_add_ofReal_mul_ne_zero hβ hζ
  have hβ_neg : -β ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  have hne₂ := one_add_ofReal_mul_ne_zero hβ_neg (norm_diskMoebiusShift_lt_one hβ hζ)
  rw [ofReal_neg] at hne₂
  rw [diskMoebiusShift_def, ofReal_neg, div_eq_iff hne₂, diskMoebiusShift_def]
  apply mul_right_cancel₀ hne₁
  calc
    ((ζ + (β : ℂ)) / (1 + (β : ℂ) * ζ) + -(β : ℂ)) * (1 + (β : ℂ) * ζ)
      = (ζ + (β : ℂ)) / (1 + (β : ℂ) * ζ) * (1 + (β : ℂ) * ζ) -
          (β : ℂ) * (1 + (β : ℂ) * ζ) := by ring
    _ = (ζ + (β : ℂ)) - (β : ℂ) * (1 + (β : ℂ) * ζ) := by rw [div_mul_cancel₀ _ hne₁]
    _ = ζ * ((1 + (β : ℂ) * ζ) - (β : ℂ) * (ζ + (β : ℂ))) := by ring
    _ = ζ * ((1 + (β : ℂ) * ζ) -
          (β : ℂ) * ((ζ + (β : ℂ)) / (1 + (β : ℂ) * ζ) * (1 + (β : ℂ) * ζ))) := by
      rw [div_mul_cancel₀ _ hne₁]
    _ = ζ * (1 + -(β : ℂ) * ((ζ + (β : ℂ)) / (1 + (β : ℂ) * ζ))) * (1 + (β : ℂ) * ζ) := by ring

/-! ### Private conformal-interpolation helpers -/

private lemma real_moebius_mem_Icc_sub_half {a s : ℝ} (ha : a ∈ Ioc 0 1)
    (hs : s ∈ Icc (-1 / 9 : ℝ) (1 / 9)) :
    (s + (1 - 3 * a / 4)) / (1 + (1 - 3 * a / 4) * s) ∈ Icc (1 - a) (1 - a / 2) := by
  set β : ℝ := 1 - 3 * a / 4
  have hβ_lo : 1 / 4 ≤ β := by change 1 / 4 ≤ 1 - 3 * a / 4; linarith [ha.2]
  have hβ_hi : β < 1 := by change 1 - 3 * a / 4 < 1; linarith [ha.1]
  have hden : 0 < 1 + β * s := by nlinarith [hs.1, hs.2]
  refine ⟨(le_div_iff₀ hden).mpr ?_, (div_le_iff₀ hden).mpr ?_⟩
  · have hcoeff : 0 ≤ 1 - (1 - a) * β := by
      change 0 ≤ 1 - (1 - a) * (1 - 3 * a / 4)
      nlinarith [ha.1, ha.2]
    have hgap : (s + β) - (1 - a) * (1 + β * s) = s * (1 - (1 - a) * β) + a / 4 := by
      change (s + (1 - 3 * a / 4)) - (1 - a) * (1 + (1 - 3 * a / 4) * s) =
        s * (1 - (1 - a) * (1 - 3 * a / 4)) + a / 4
      ring
    nlinarith [hs.1, ha.1, ha.2]
  · have hcoeff : 0 ≤ 1 - (1 - a / 2) * β := by
      change 0 ≤ 1 - (1 - a / 2) * (1 - 3 * a / 4)
      nlinarith [ha.1, ha.2]
    have hgap : (1 - a / 2) * (1 + β * s) - (s + β) = a / 4 - s * (1 - (1 - a / 2) * β) := by
      change (1 - a / 2) * (1 + (1 - 3 * a / 4) * s) - (s + (1 - 3 * a / 4)) =
        a / 4 - s * (1 - (1 - a / 2) * (1 - 3 * a / 4))
      ring
    nlinarith [hs.2, ha.1, ha.2]

private lemma regularized_moebius_norm_le_sixteen {f : ℂ → ℂ} {a : ℝ} (ha : a ∈ Ioc 0 1)
    (hgrowth : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ (1 - ‖z‖)⁻¹) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ 1 - 3 * a / 8) :
    let β := 1 - 3 * a / 4
    ‖(1 - diskMoebiusShift β ζ) ^ 2 * f (diskMoebiusShift β ζ)‖ ≤ 16 := by
  intro β
  have hβ_mem : β ∈ Ioo (-1 : ℝ) 1 := ⟨by change -1 < 1 - 3 * a / 4; linarith [ha.2],
    by change 1 - 3 * a / 4 < 1; linarith [ha.1]⟩
  have hζ_lt : ‖ζ‖ < 1 := by linarith [ha.1]
  set z : ℂ := diskMoebiusShift β ζ
  have hz_lt : ‖z‖ < 1 := norm_diskMoebiusShift_lt_one hβ_mem hζ_lt
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz_lt
  have hne : 1 + (β : ℂ) * ζ ≠ 0 := one_add_ofReal_mul_ne_zero hβ_mem hζ_lt
  have hden_pos : 0 < ‖1 + (β : ℂ) * ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have h1z_sq_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1ζ_sq_ge : 3 * a / 8 ≤ 1 - ‖ζ‖ ^ 2 := by
    have h1 : 3 * a / 8 ≤ 1 - ‖ζ‖ := by linarith
    have h2 : 1 ≤ 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
    nlinarith
  have h1ζ_sq_pos : 0 < 1 - ‖ζ‖ ^ 2 := by linarith [ha.1]
  have h1_sub_ζ_le : ‖1 - ζ‖ ^ 2 ≤ 4 := by
    have htri : ‖1 - ζ‖ ≤ 2 := by
      calc
        ‖(1 : ℂ) - ζ‖ ≤ ‖(1 : ℂ)‖ + ‖ζ‖ := norm_sub_le 1 ζ
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    nlinarith [norm_nonneg (1 - ζ)]
  have h1_sub_z_sq :
      ‖1 - z‖ ^ 2 = (1 - β) ^ 2 * ‖1 - ζ‖ ^ 2 / ‖1 + (β : ℂ) * ζ‖ ^ 2 := by
    have hsub := congrArg (fun w ↦ ‖w‖ ^ 2) (one_sub_diskMoebiusShift hne)
    rw [norm_div, norm_mul, div_pow, mul_pow] at hsub
    have h1β : ‖(1 : ℂ) - (β : ℂ)‖ ^ 2 = (1 - β) ^ 2 := by
      rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, sq_abs]
    simpa [z, h1β] using hsub
  have hstep1 : ‖(1 - z) ^ 2 * f z‖ ≤ 2 * ‖1 - z‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
    rw [norm_mul, norm_pow]
    calc
      ‖1 - z‖ ^ 2 * ‖f z‖ ≤ ‖1 - z‖ ^ 2 * (1 - ‖z‖)⁻¹ :=
        mul_le_mul_of_nonneg_left (hgrowth z hz_ball) (sq_nonneg _)
      _ = ‖1 - z‖ ^ 2 * (1 + ‖z‖) / (1 - ‖z‖ ^ 2) := by
        have hfac : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
        have h1pl : 1 + ‖z‖ ≠ 0 := by linarith [norm_nonneg z]
        rw [hfac, ← div_eq_mul_inv]
        field_simp [h1z_pos.ne', h1pl]
      _ ≤ 2 * ‖1 - z‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
        refine div_le_div_of_nonneg_right ?_ h1z_sq_pos.le
        nlinarith [sq_nonneg ‖1 - z‖, norm_nonneg z]
  have hstep2 :
      2 * ‖1 - z‖ ^ 2 / (1 - ‖z‖ ^ 2) =
        2 * (1 - β) / (1 + β) * (‖1 - ζ‖ ^ 2 / (1 - ‖ζ‖ ^ 2)) := by
    rw [h1_sub_z_sq, one_sub_norm_diskMoebiusShift_sq hne]
    have hden_ne : ‖1 + (β : ℂ) * ζ‖ ^ 2 ≠ 0 := hden_pos.ne'
    have h1β_pl : 1 + β ≠ 0 := by linarith [hβ_mem.1]
    have h1β_sq : 1 - β ^ 2 ≠ 0 := by nlinarith [hβ_mem.1, hβ_mem.2]
    have h1ζ_ne : 1 - ‖ζ‖ ^ 2 ≠ 0 := h1ζ_sq_pos.ne'
    have hB_ne : (1 - β ^ 2) * (1 - ‖ζ‖ ^ 2) / ‖1 + (β : ℂ) * ζ‖ ^ 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero h1β_sq h1ζ_ne) hden_ne
    rw [div_eq_iff hB_ne, div_mul_div_comm, eq_comm, div_mul_eq_mul_div,
      div_eq_iff (mul_ne_zero h1β_pl h1ζ_ne)]
    simp only [div_eq_mul_inv]
    ring
  calc
    ‖(1 - z) ^ 2 * f z‖ ≤ 2 * ‖1 - z‖ ^ 2 / (1 - ‖z‖ ^ 2) := hstep1
    _ = 2 * (1 - β) / (1 + β) * (‖1 - ζ‖ ^ 2 / (1 - ‖ζ‖ ^ 2)) := hstep2
    _ ≤ (3 * a / 2) * (4 / (3 * a / 8)) := by
      have hcoef : 2 * (1 - β) / (1 + β) ≤ 3 * a / 2 := by
        have h1β_pos : 1 ≤ 1 + β := by change 1 ≤ 1 + (1 - 3 * a / 4); linarith [ha.2]
        have hnum : 2 * (1 - β) = 3 * a / 2 := by change 2 * (1 - (1 - 3 * a / 4)) = 3 * a / 2; ring
        rw [hnum]
        exact div_le_self (by linarith [ha.1]) h1β_pos
      have hfrac : ‖1 - ζ‖ ^ 2 / (1 - ‖ζ‖ ^ 2) ≤ 4 / (3 * a / 8) := by
        have ha38 : 0 < 3 * a / 8 := by linarith [ha.1]
        exact div_le_div₀ zero_le_four h1_sub_ζ_le ha38 h1ζ_sq_ge
      exact mul_le_mul hcoef hfrac (div_nonneg (sq_nonneg _) h1ζ_sq_pos.le) (by linarith [ha.1])
    _ = 16 := by
      have ha_ne : a ≠ 0 := ha.1.ne'
      field_simp [ha_ne]
      norm_num

private noncomputable def invSemiMajor (B : ℝ) : ℝ :=
  B + Real.sqrt (B ^ 2 - 1)

private lemma one_lt_invSemiMajor {B : ℝ} (hB : 1 < B) : 1 < invSemiMajor B := by
  have hpos : 0 < Real.sqrt (B ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  rw [invSemiMajor]
  linarith

private lemma invSemiMajor_lt_two_mul {B : ℝ} (hB : 1 < B) : invSemiMajor B < 2 * B := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hlt : Real.sqrt (B ^ 2 - 1) < B := by
    calc
      Real.sqrt (B ^ 2 - 1) < Real.sqrt (B ^ 2) :=
        Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
      _ = B := Real.sqrt_sq hB0.le
  rw [invSemiMajor]
  linarith

private lemma inv_invSemiMajor {B : ℝ} (hB : 1 < B) :
    (invSemiMajor B)⁻¹ = B - Real.sqrt (B ^ 2 - 1) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [invSemiMajor]
  have hsq : Real.sqrt (B ^ 2 - 1) ^ 2 = B ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  nlinarith

private lemma bernsteinSemiMajor_invSemiMajor {B : ℝ} (hB : 1 < B) :
    bernsteinSemiMajor (invSemiMajor B) = B := by
  rw [bernsteinSemiMajor_def, inv_invSemiMajor hB, invSemiMajor]
  ring

private lemma invSemiMajor_strictMono {B₁ B₂ : ℝ} (hB₁ : 1 < B₁) (h : B₁ < B₂) :
    invSemiMajor B₁ < invSemiMajor B₂ := by
  have hlt : Real.sqrt (B₁ ^ 2 - 1) < Real.sqrt (B₂ ^ 2 - 1) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  rw [invSemiMajor, invSemiMajor]
  linarith

private lemma div_lt_invSemiMajor_div {B₁ B₂ : ℝ} (hB₁ : 1 < B₁) (h : B₁ < B₂) :
    B₂ / B₁ < invSemiMajor B₂ / invSemiMajor B₁ := by
  have hB₁_pos : 0 < B₁ := zero_lt_one.trans hB₁
  have hB₂_pos : 0 < B₂ := hB₁_pos.trans h
  have hr₁_pos : 0 < invSemiMajor B₁ := zero_lt_one.trans (one_lt_invSemiMajor hB₁)
  rw [div_lt_div_iff₀ hB₁_pos hr₁_pos]
  have hsq_lt : (B₂ * Real.sqrt (B₁ ^ 2 - 1)) ^ 2 < (B₁ * Real.sqrt (B₂ ^ 2 - 1)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
    nlinarith
  have hmul_lt : B₂ * Real.sqrt (B₁ ^ 2 - 1) < B₁ * Real.sqrt (B₂ ^ 2 - 1) := by
    nlinarith [mul_nonneg hB₂_pos.le (Real.sqrt_nonneg (B₁ ^ 2 - 1)),
      mul_nonneg hB₁_pos.le (Real.sqrt_nonneg (B₂ ^ 2 - 1))]
  rw [invSemiMajor, invSemiMajor]
  linarith

private lemma norm_joukowsky_le_bernsteinSemiMajor (w : ℂ) :
    ‖joukowsky w‖ ≤ bernsteinSemiMajor ‖w‖ := by
  rw [joukowsky_def, bernsteinSemiMajor_def, norm_div, RCLike.norm_ofNat]
  exact div_le_div_of_nonneg_right ((norm_add_le w w⁻¹).trans (by rw [norm_inv])) zero_le_two

private lemma bernsteinSemiMajor_lt_of_mem_openAnnulus {ρ : ℝ} (hρ : 1 < ρ) {w : ℂ}
    (hw : w ∈ openAnnulusAt 0 ρ⁻¹ ρ) : bernsteinSemiMajor ‖w‖ < bernsteinSemiMajor ρ := by
  rw [mem_openAnnulusAt, sub_zero] at hw
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hw0 : 0 < ‖w‖ := (inv_pos.mpr hρ0).trans hw.1
  have hmul : 1 < ‖w‖ * ρ := (inv_lt_iff_one_lt_mul₀ hρ0).mp hw.1
  have hdiff :
      bernsteinSemiMajor ρ - bernsteinSemiMajor ‖w‖ =
        (ρ - ‖w‖) * (‖w‖ * ρ - 1) / (2 * ρ * ‖w‖) := by
    rw [bernsteinSemiMajor_def, bernsteinSemiMajor_def]
    field_simp
    ring
  have hpos : 0 < (ρ - ‖w‖) * (‖w‖ * ρ - 1) / (2 * ρ * ‖w‖) :=
    div_pos (mul_pos (sub_pos.mpr hw.2) (sub_pos.mpr hmul))
      (mul_pos (mul_pos two_pos hρ0) hw0)
  linarith

private lemma inv_one_sub_annulusExponent_le_sixteen_div {a : ℝ} (ha : a ∈ Ioc 0 1) :
    let β := 1 - 3 * a / 4
    let R₂ := 1 - 3 * a / 8
    let r := invSemiMajor (9 * β)
    let r₂ := invSemiMajor (9 * R₂)
    1 / (1 - annulusExponent 1 r₂ r) ≤ 16 / a := by
  intro β R₂ r r₂
  have hβ_lo : 1 / 4 ≤ β := by change 1 / 4 ≤ 1 - 3 * a / 4; linarith [ha.2]
  have hβ_lt_R₂ : β < R₂ := by change 1 - 3 * a / 4 < 1 - 3 * a / 8; linarith [ha.1]
  have hR₂_lt_one : R₂ < 1 := by change 1 - 3 * a / 8 < 1; linarith [ha.1]
  have hR₂_pos : 0 < R₂ := by linarith
  have hB₁_gt : 1 < 9 * β := by linarith
  have hB_lt : 9 * β < 9 * R₂ := by linarith
  have hB₂_gt : 1 < 9 * R₂ := hB₁_gt.trans hB_lt
  have hr_gt : 1 < r := one_lt_invSemiMajor hB₁_gt
  have hr_lt_r₂ : r < r₂ := invSemiMajor_strictMono hB₁_gt hB_lt
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  have hr₂_pos : 0 < r₂ := hr_pos.trans hr_lt_r₂
  have hr₂_lt_18 : r₂ < 18 := by
    have h2 : r₂ < 2 * (9 * R₂) := invSemiMajor_lt_two_mul hB₂_gt
    linarith
  have hexp5 : (18 : ℝ) < Real.exp 5 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h32 : (32 : ℝ) ≤ Real.exp 5 := by
      calc
        (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ zero_le_two h2e 5
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hlog_r₂_lt : Real.log r₂ < 5 := by
    calc
      Real.log r₂ < Real.log (Real.exp 5) := Real.log_lt_log hr₂_pos (hr₂_lt_18.trans hexp5)
      _ = 5 := Real.log_exp 5
  have hratio_gt : R₂ / β < r₂ / r := by
    have hdiv := div_lt_invSemiMajor_div hB₁_gt hB_lt
    have h9 : (9 * R₂) / (9 * β) = R₂ / β := by
      field_simp [(by linarith : β ≠ 0)]
    rwa [← h9]
  have hβ_pos : 0 < β := by linarith
  have hlog_div_gt : 3 * a / 8 < Real.log (r₂ / r) := by
    have h1 : 1 - (R₂ / β)⁻¹ ≤ Real.log (R₂ / β) :=
      Real.one_sub_inv_le_log_of_pos (div_pos hR₂_pos hβ_pos)
    have h2 : 1 - (R₂ / β)⁻¹ = (3 * a / 8) / R₂ := by
      rw [inv_div]
      have hdiff : R₂ - β = 3 * a / 8 := by
        change (1 - 3 * a / 8) - (1 - 3 * a / 4) = 3 * a / 8
        ring
      rw [one_sub_div hR₂_pos.ne', hdiff]
    have h3 : 3 * a / 8 < (3 * a / 8) / R₂ :=
      (lt_div_iff₀ hR₂_pos).mpr (by nlinarith [ha.1, hR₂_lt_one])
    have h4 : Real.log (R₂ / β) < Real.log (r₂ / r) :=
      Real.log_lt_log (div_pos hR₂_pos hβ_pos) hratio_gt
    linarith
  have hlog_r₂_pos : 0 < Real.log r₂ := Real.log_pos (hr_gt.trans hr_lt_r₂)
  have h1_sub_θ : 1 - annulusExponent 1 r₂ r = Real.log (r₂ / r) / Real.log r₂ := by
    rw [annulusExponent_def, div_one, div_one, one_sub_div hlog_r₂_pos.ne',
      ← Real.log_div hr₂_pos.ne' hr_pos.ne']
  rw [h1_sub_θ, one_div_div]
  calc
    Real.log r₂ / Real.log (r₂ / r) ≤ 5 / (3 * a / 8) := by
      have ha38 : 0 < 3 * a / 8 := by linarith [ha.1]
      exact div_le_div₀ (by norm_num) hlog_r₂_lt.le ha38 hlog_div_gt.le
    _ = 40 / (3 * a) := by
      have ha_ne : a ≠ 0 := ha.1.ne'
      field_simp [ha_ne]
      norm_num
    _ ≤ 16 / a := by
      rw [div_le_div_iff₀ (by linarith [ha.1]) ha.1]
      linarith [ha.1]

/-! ### The Borwein--Erdélyi--Kós subinterval-to-origin inequalities -/

/-- For every `a ∈ (0, 1]` and `f : ℂ → ℂ` complex-differentiable on `Metric.ball 0 1`, the image
of `Set.Icc (1 - a) (1 - a / 2)` under `t ↦ ‖f t‖` is bounded above in `ℝ`. -/
theorem bddAbove_norm_image_Icc_sub_half {f : ℂ → ℂ} {a : ℝ} (ha : a ∈ Ioc 0 1)
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    BddAbove ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - a) (1 - a / 2)) := by
  have hmaps : MapsTo Complex.ofReal (Icc (1 - a) (1 - a / 2)) (ball 0 1) := by
    intro t ht
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1, ha.2], by linarith [ht.2, ha.1]⟩
  exact isCompact_Icc.bddAbove_image
    (hf.continuousOn.comp continuous_ofReal.continuousOn hmaps).norm

/-- **Borwein--Erdélyi--Kós subinterval-to-origin inequality** (explicit constants on the compact
interior subinterval `[1 - a, 1 - a / 2]`): for every `a ∈ (0, 1]` and every holomorphic function
`f` on `Metric.ball (0 : ℂ) 1` satisfying `∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ (1 - ‖z‖)⁻¹`,
`‖f 0‖ ^ (16 / a) ≤ Real.exp (16 * Real.log 16 / a) * sup_{t ∈ [1 - a, 1 - a / 2]} ‖f t‖`. -/
theorem norm_zero_rpow_le_exp_mul_sSup_Icc_sub_half {f : ℂ → ℂ} {a : ℝ}
    (ha : a ∈ Ioc 0 1)
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hgrowth : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ (1 - ‖z‖)⁻¹) :
    ‖f 0‖ ^ (16 / a) ≤
      Real.exp (16 * Real.log 16 / a) *
        sSup ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - a) (1 - a / 2)) := by
  have ha_pos : 0 < a := ha.1
  set I_a : Set ℝ := Icc (1 - a) (1 - a / 2)
  set M₀ : ℝ := sSup ((fun t : ℝ ↦ ‖f t‖) '' I_a)
  have hbdd : BddAbove ((fun t : ℝ ↦ ‖f t‖) '' I_a) := bddAbove_norm_image_Icc_sub_half ha hf
  have hmem_left : 1 - a ∈ I_a := ⟨le_rfl, by linarith⟩
  have hM₀_nonneg : 0 ≤ M₀ :=
    (norm_nonneg (f ((1 - a : ℝ) : ℂ))).trans (le_csSup hbdd ⟨1 - a, hmem_left, rfl⟩)
  by_cases hf0 : ‖f 0‖ = 0
  · rw [hf0, Real.zero_rpow (by positivity)]
    exact mul_nonneg (Real.exp_pos _).le hM₀_nonneg
  have hf0_pos : 0 < ‖f 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0)
  have hf0_le_one : ‖f 0‖ ≤ 1 := by
    simpa using hgrowth 0 (mem_ball_self zero_lt_one)
  set F : ℂ → ℂ := fun z ↦ (1 - z) ^ 2 * f z
  have hF_diff : DifferentiableOn ℂ F (ball 0 1) :=
    ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).pow 2 |>.mul hf
  set β : ℝ := 1 - 3 * a / 4
  set R₂ : ℝ := 1 - 3 * a / 8
  set R₃ : ℝ := (1 + R₂) / 2
  have hβ_mem : β ∈ Ioo (-1 : ℝ) 1 := ⟨by change -1 < 1 - 3 * a / 4; linarith [ha.2],
    by change 1 - 3 * a / 4 < 1; linarith⟩
  have hβ_lo : 1 / 4 ≤ β := by change 1 / 4 ≤ 1 - 3 * a / 4; linarith [ha.2]
  have hβ_lt_R₂ : β < R₂ := by change 1 - 3 * a / 4 < 1 - 3 * a / 8; linarith
  have hR₂_lt_one : R₂ < 1 := by change 1 - 3 * a / 8 < 1; linarith
  have hR₂_lt_R₃ : R₂ < R₃ := by change R₂ < (1 + R₂) / 2; linarith
  have hR₃_lt_one : R₃ < 1 := by change (1 + R₂) / 2 < 1; linarith
  have hB₁_gt : 1 < 9 * β := by linarith
  have hB₂_gt : 1 < 9 * R₂ := by linarith
  have hB₃_gt : 1 < 9 * R₃ := by linarith
  set r : ℝ := invSemiMajor (9 * β)
  set r₂ : ℝ := invSemiMajor (9 * R₂)
  set r₃ : ℝ := invSemiMajor (9 * R₃)
  have hr_gt : 1 < r := one_lt_invSemiMajor hB₁_gt
  have hr_lt_r₂ : r < r₂ := invSemiMajor_strictMono hB₁_gt (by linarith)
  have hr₂_lt_r₃ : r₂ < r₃ := invSemiMajor_strictMono hB₂_gt (by linarith)
  have hr₁_lt_r₂ : 1 < r₂ := hr_gt.trans hr_lt_r₂
  have hr₃_gt : 1 < r₃ := hr₁_lt_r₂.trans hr₂_lt_r₃
  set ψ : ℂ → ℂ := fun w ↦ joukowsky w / 9
  have h0_notMem : (0 : ℂ) ∉ openAnnulusAt 0 r₃⁻¹ r₃ := by
    rw [mem_openAnnulusAt, sub_zero, norm_zero]
    intro h
    have hr₃_inv_pos : 0 < r₃⁻¹ := inv_pos.mpr (zero_lt_one.trans hr₃_gt)
    linarith [h.1]
  have hψ_diff : DifferentiableOn ℂ ψ (openAnnulusAt 0 r₃⁻¹ r₃) :=
    (differentiableOn_joukowsky h0_notMem).div_const 9
  have hψ_maps : MapsTo ψ (openAnnulusAt 0 r₃⁻¹ r₃) (ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff]
    have hj_lt : ‖joukowsky w‖ < 9 * R₃ := by
      calc
        ‖joukowsky w‖ ≤ bernsteinSemiMajor ‖w‖ := norm_joukowsky_le_bernsteinSemiMajor w
        _ < bernsteinSemiMajor r₃ := bernsteinSemiMajor_lt_of_mem_openAnnulus hr₃_gt hw
        _ = 9 * R₃ := bernsteinSemiMajor_invSemiMajor hB₃_gt
    change ‖joukowsky w / 9‖ < 1
    rw [norm_div, RCLike.norm_ofNat]
    linarith
  set H : ℂ → ℂ := fun w ↦ F (diskMoebiusShift β (ψ w))
  have hH_diff_big : DifferentiableOn ℂ H (openAnnulusAt 0 r₃⁻¹ r₃) :=
    (hF_diff.comp (differentiableOn_diskMoebiusShift_ball hβ_mem)
      (mapsTo_diskMoebiusShift_ball hβ_mem)).comp hψ_diff hψ_maps
  have hclosed_sub : closedAnnulusAt 0 1 r₂ ⊆ openAnnulusAt 0 r₃⁻¹ r₃ := by
    intro w hw
    rw [mem_closedAnnulusAt, sub_zero] at hw
    rw [mem_openAnnulusAt, sub_zero]
    exact ⟨(inv_lt_one_of_one_lt₀ hr₃_gt).trans_le hw.1, hw.2.trans_lt hr₂_lt_r₃⟩
  have hopen_sub : openAnnulusAt 0 1 r₂ ⊆ openAnnulusAt 0 r₃⁻¹ r₃ :=
    (openAnnulusAt_subset_closedAnnulusAt 0 1 r₂).trans hclosed_sub
  have hH_cont : ContinuousOn H (closedAnnulusAt 0 1 r₂) :=
    (hH_diff_big.mono hclosed_sub).continuousOn
  have hH_diff : DifferentiableOn ℂ H (openAnnulusAt 0 1 r₂) :=
    hH_diff_big.mono hopen_sub
  have hH_inner : ∀ w ∈ sphere (0 : ℂ) 1, ‖H w‖ ≤ M₀ := by
    intro w hw
    have hj_mem : joukowsky w ∈ Complex.ofReal '' Icc (-1 : ℝ) 1 := by
      rw [← image_joukowsky_sphere_one]
      exact ⟨w, hw, rfl⟩
    rcases hj_mem with ⟨x, hx, hxj⟩
    set s : ℝ := x / 9
    have hs : s ∈ Icc (-1 / 9 : ℝ) (1 / 9) := ⟨by change -1 / 9 ≤ x / 9; linarith [hx.1],
      by change x / 9 ≤ 1 / 9; linarith [hx.2]⟩
    have hψw : ψ w = (s : ℂ) := by
      change joukowsky w / 9 = ((x / 9 : ℝ) : ℂ)
      rw [← hxj, ofReal_div, ofReal_ofNat]
    set t : ℝ := (s + β) / (1 + β * s)
    have ht_mem : t ∈ I_a := real_moebius_mem_Icc_sub_half ha hs
    have hHw : H w = F (t : ℂ) := by
      change F (diskMoebiusShift β (ψ w)) = F (t : ℂ)
      rw [hψw, diskMoebiusShift_ofReal]
    have h1t_le : ‖(1 : ℂ) - (t : ℂ)‖ ≤ 1 := by
      rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [ht_mem.2, ha.1], by linarith [ht_mem.1, ha.2]⟩
    have h1t_sq_le : ‖(1 : ℂ) - (t : ℂ)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg ((1 : ℂ) - (t : ℂ))]
    rw [hHw]
    change ‖(1 - (t : ℂ)) ^ 2 * f (t : ℂ)‖ ≤ M₀
    rw [norm_mul, norm_pow]
    calc
      ‖(1 : ℂ) - (t : ℂ)‖ ^ 2 * ‖f (t : ℂ)‖ ≤ 1 * ‖f (t : ℂ)‖ :=
        mul_le_mul_of_nonneg_right h1t_sq_le (norm_nonneg _)
      _ = ‖f (t : ℂ)‖ := one_mul _
      _ ≤ M₀ := le_csSup hbdd ⟨t, ht_mem, rfl⟩
  have hH_outer : ∀ w ∈ sphere (0 : ℂ) r₂, ‖H w‖ ≤ 16 := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    have hψ_le : ‖ψ w‖ ≤ R₂ := by
      have hj_le : ‖joukowsky w‖ ≤ 9 * R₂ := by
        calc
          ‖joukowsky w‖ ≤ bernsteinSemiMajor ‖w‖ := norm_joukowsky_le_bernsteinSemiMajor w
          _ = bernsteinSemiMajor r₂ := by rw [hw]
          _ = 9 * R₂ := bernsteinSemiMajor_invSemiMajor hB₂_gt
      change ‖joukowsky w / 9‖ ≤ R₂
      rw [norm_div, RCLike.norm_ofNat]
      linarith
    exact regularized_moebius_norm_le_sixteen ha hgrowth hψ_le
  set w₀ : ℂ := -(r : ℂ)
  have hw₀_norm : ‖w₀ - 0‖ = r := by
    rw [sub_zero, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr_gt)]
  have hw₀_mem : w₀ ∈ closedAnnulusAt 0 1 r₂ := by
    rw [mem_closedAnnulusAt, hw₀_norm]
    exact ⟨hr_gt.le, hr_lt_r₂.le⟩
  have hHw₀ : H w₀ = f 0 := by
    have hj_r : joukowsky (r : ℂ) = ((9 * β : ℝ) : ℂ) := by
      have hb := bernsteinSemiMajor_invSemiMajor hB₁_gt
      rw [bernsteinSemiMajor_def] at hb
      rw [joukowsky_def, ← ofReal_inv, ← ofReal_add, ← ofReal_ofNat, ← ofReal_div]
      exact congrArg Complex.ofReal hb
    have hψ_w₀ : ψ w₀ = -(β : ℂ) := by
      change joukowsky (-(r : ℂ)) / 9 = -(β : ℂ)
      rw [joukowsky_neg, hj_r]
      push_cast
      ring
    change F (diskMoebiusShift β (ψ w₀)) = f 0
    rw [hψ_w₀, diskMoebiusShift_neg_self]
    simp [F]
  have h3c := norm_le_rpow_annulusExponent zero_lt_one hr₁_lt_r₂ hH_cont hH_diff
    hH_inner hH_outer hw₀_mem
  rw [hHw₀, hw₀_norm] at h3c
  set θ : ℝ := annulusExponent 1 r₂ r
  have hθ_mem : θ ∈ Ioo 0 1 := annulusExponent_mem_Ioo zero_lt_one ⟨hr_gt, hr_lt_r₂⟩
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_mem.2
  have hexp_bound : 1 / (1 - θ) ≤ 16 / a := inv_one_sub_annulusExponent_le_sixteen_div ha
  calc
    ‖f 0‖ ^ (16 / a) ≤ ‖f 0‖ ^ (1 / (1 - θ)) :=
      Real.rpow_le_rpow_of_exponent_ge hf0_pos hf0_le_one hexp_bound
    _ ≤ (M₀ ^ (1 - θ) * (16 : ℝ) ^ θ) ^ (1 / (1 - θ)) :=
      Real.rpow_le_rpow (norm_nonneg _) h3c (div_pos zero_lt_one h1θ_pos).le
    _ = M₀ * (16 : ℝ) ^ (θ / (1 - θ)) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hM₀_nonneg _) (by positivity),
        ← Real.rpow_mul hM₀_nonneg, ← Real.rpow_mul (by norm_num),
        mul_one_div_cancel h1θ_pos.ne', Real.rpow_one, mul_one_div]
    _ ≤ M₀ * (16 : ℝ) ^ (16 / a) := by
      have hθ_div_le : θ / (1 - θ) ≤ 16 / a := by
        have hlt : θ / (1 - θ) ≤ 1 / (1 - θ) :=
          div_le_div_of_nonneg_right hθ_mem.2.le h1θ_pos.le
        exact hlt.trans hexp_bound
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ_div_le) hM₀_nonneg
    _ = Real.exp (16 * Real.log 16 / a) * M₀ := by
      rw [mul_comm, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 16)]
      ring_nf

/-- Explicit-constant `ℝ≥0∞`-valued subinterval-to-origin bound on `[1 - a, 1]`: for every
`a ∈ (0, 1]` and every holomorphic function `f` on `Metric.ball (0 : ℂ) 1` satisfying
`∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ (1 - ‖z‖)⁻¹`,
`‖f 0‖ₑ ^ (16 / a) ≤ ENNReal.ofReal (Real.exp (16 * Real.log 16 / a)) * ⨆ t ∈ [1 - a, 1], ‖f t‖ₑ`.
-/
theorem enorm_zero_rpow_le_exp_mul_iSup_Icc {f : ℂ → ℂ} {a : ℝ}
    (ha : a ∈ Ioc 0 1)
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hgrowth : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ (1 - ‖z‖)⁻¹) :
    ‖f 0‖ₑ ^ (16 / a) ≤
      ENNReal.ofReal (Real.exp (16 * Real.log 16 / a)) *
        ⨆ t ∈ Icc (1 - a) 1, ‖f t‖ₑ := by
  have hsub_bound := norm_zero_rpow_le_exp_mul_sSup_Icc_sub_half ha hf hgrowth
  have hne : (Icc (1 - a) (1 - a / 2)).Nonempty := ⟨1 - a, le_rfl, by linarith [ha.1]⟩
  have hmaps : MapsTo Complex.ofReal (Icc (1 - a) (1 - a / 2)) (ball 0 1) := by
    intro t ht
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1, ha.2], by linarith [ht.2, ha.1]⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖f t‖) (Icc (1 - a) (1 - a / 2)) :=
    (hf.continuousOn.comp continuous_ofReal.continuousOn hmaps).norm
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hbdd : BddAbove ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - a) (1 - a / 2)) :=
    bddAbove_norm_image_Icc_sub_half ha hf
  have hsSup_le : sSup ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - a) (1 - a / 2)) ≤ ‖f t₀‖ := by
    rw [csSup_le_iff hbdd (hne.image _), forall_mem_image]
    exact fun t ht ↦ isMaxOn_iff.mp hmax t ht
  have hle_real : ‖f 0‖ ^ (16 / a) ≤ Real.exp (16 * Real.log 16 / a) * ‖f t₀‖ :=
    hsub_bound.trans (mul_le_mul_of_nonneg_left hsSup_le (Real.exp_pos _).le)
  have hp_nonneg : 0 ≤ 16 / a := div_nonneg (by norm_num) ha.1.le
  have ht₀_Icc : t₀ ∈ Icc (1 - a) 1 := ⟨ht₀.1, ht₀.2.trans (by linarith [ha.1])⟩
  calc
    ‖f 0‖ₑ ^ (16 / a) = ENNReal.ofReal (‖f 0‖ ^ (16 / a)) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_nonneg]
    _ ≤ ENNReal.ofReal (Real.exp (16 * Real.log 16 / a) * ‖f t₀‖) :=
      ENNReal.ofReal_le_ofReal hle_real
    _ = ENNReal.ofReal (Real.exp (16 * Real.log 16 / a)) * ‖f t₀‖ₑ := by
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_norm]
    _ ≤ ENNReal.ofReal (Real.exp (16 * Real.log 16 / a)) * ⨆ t ∈ Icc (1 - a) 1, ‖f t‖ₑ :=
      mul_le_mul_of_nonneg_left (le_biSup (fun t : ℝ ↦ ‖f t‖ₑ) ht₀_Icc) zero_le

/-- **Borwein--Erdélyi--Kós subinterval-to-origin theorem** (`ℝ≥0∞` supremum form under
`‖f z‖ ≤ (1 - ‖z‖)⁻¹`): there exist absolute constants `c₁ > 0` and `c₂ > 0` such that for every
function `f` holomorphic on `Metric.ball (0 : ℂ) 1` with `‖f z‖ ≤ (1 - ‖z‖)⁻¹` on the open unit
disk and every `a ∈ (0, 1]`,
`‖f 0‖ₑ ^ (c₁ / a) ≤ ENNReal.ofReal (Real.exp (c₂ / a)) * ⨆ t ∈ [1 - a, 1], ‖f t‖ₑ`. -/
theorem exists_subinterval_origin_enorm_bound :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      ∀ (f : ℂ → ℂ),
        DifferentiableOn ℂ f (ball 0 1) →
        (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ (1 - ‖z‖)⁻¹) →
        ∀ a ∈ Ioc (0 : ℝ) 1,
          ‖f 0‖ₑ ^ (c₁ / a) ≤
            ENNReal.ofReal (Real.exp (c₂ / a)) * ⨆ t ∈ Icc (1 - a) 1, ‖f t‖ₑ := by
  refine ⟨16, by norm_num, 16 * Real.log 16, mul_pos (by norm_num) (Real.log_pos (by norm_num)),
    fun f hf hgrowth a ha ↦ enorm_zero_rpow_le_exp_mul_iSup_Icc ha hf hgrowth⟩

/-- **Borwein--Erdélyi--Kós subinterval-to-origin theorem** (`ℝ≥0∞` supremum form under strict
growth `‖f z‖ < (1 - ‖z‖)⁻¹`): there exist absolute constants `c₁ > 0` and `c₂ > 0` such that for
every function `f` holomorphic on `Metric.ball (0 : ℂ) 1` with `‖f z‖ < (1 - ‖z‖)⁻¹` on the open
unit disk and every `a ∈ (0, 1]`,
`‖f 0‖ₑ ^ (c₁ / a) ≤ ENNReal.ofReal (Real.exp (c₂ / a)) * ⨆ t ∈ [1 - a, 1], ‖f t‖ₑ`. -/
theorem exists_subinterval_origin_enorm_bound_of_lt :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      ∀ (f : ℂ → ℂ),
        DifferentiableOn ℂ f (ball 0 1) →
        (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < (1 - ‖z‖)⁻¹) →
        ∀ a ∈ Ioc (0 : ℝ) 1,
          ‖f 0‖ₑ ^ (c₁ / a) ≤
            ENNReal.ofReal (Real.exp (c₂ / a)) * ⨆ t ∈ Icc (1 - a) 1, ‖f t‖ₑ := by
  obtain ⟨c₁, hc₁, c₂, hc₂, h⟩ := exists_subinterval_origin_enorm_bound
  exact ⟨c₁, hc₁, c₂, hc₂, fun f hf hlt a ha ↦ h f hf (fun z hz ↦ (hlt z hz).le) a ha⟩

/-- Explicit-constant real-`sSup` subinterval-to-origin bound on `[1 - a, 1]` when `t ↦ ‖f t‖` is
bounded above on `Set.Icc (1 - a) 1`. -/
theorem norm_zero_rpow_le_exp_mul_sSup_Icc {f : ℂ → ℂ} {a : ℝ}
    (ha : a ∈ Ioc 0 1)
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hgrowth : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ (1 - ‖z‖)⁻¹)
    (hbdd : BddAbove ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - a) 1)) :
    ‖f 0‖ ^ (16 / a) ≤
      Real.exp (16 * Real.log 16 / a) *
        sSup ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - a) 1) := by
  have hne : ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - a) (1 - a / 2)).Nonempty :=
    ⟨‖f ((1 - a : ℝ) : ℂ)‖, 1 - a, ⟨le_rfl, by linarith [ha.1]⟩, rfl⟩
  have hsub : Icc (1 - a) (1 - a / 2) ⊆ Icc (1 - a) 1 :=
    fun _ ht ↦ ⟨ht.1, ht.2.trans (by linarith [ha.1])⟩
  exact (norm_zero_rpow_le_exp_mul_sSup_Icc_sub_half ha hf hgrowth).trans
    (mul_le_mul_of_nonneg_left (csSup_le_csSup hbdd hne (image_mono hsub)) (Real.exp_pos _).le)

/-- Explicit-constant real-`sSup` subinterval-to-origin bound on `[1 - a, 1]` for functions
extending continuously to the real segment `Complex.ofReal '' Set.Icc (1 - a) 1`. -/
theorem norm_zero_rpow_le_exp_mul_sSup_Icc_of_continuousOn {f : ℂ → ℂ} {a : ℝ}
    (ha : a ∈ Ioc 0 1)
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hgrowth : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ (1 - ‖z‖)⁻¹)
    (hcont : ContinuousOn f (Complex.ofReal '' Icc (1 - a) 1)) :
    ‖f 0‖ ^ (16 / a) ≤
      Real.exp (16 * Real.log 16 / a) *
        sSup ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - a) 1) := by
  have hbdd : BddAbove ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - a) 1) :=
    isCompact_Icc.bddAbove_image
      (hcont.comp continuous_ofReal.continuousOn (mapsTo_image _ _)).norm
  exact norm_zero_rpow_le_exp_mul_sSup_Icc ha hf hgrowth hbdd

/-- **Borwein--Erdélyi--Kós subinterval-to-origin theorem** (real `sSup` form on `[1 - a, 1]`):
there exist absolute constants `c₁ > 0` and `c₂ > 0` such that for every `f : ℂ → ℂ` holomorphic on
`Metric.ball (0 : ℂ) 1` with `‖f z‖ ≤ (1 - ‖z‖)⁻¹` on the open unit disk and every `a ∈ (0, 1]` for
which `t ↦ ‖f t‖` is bounded above on `Set.Icc (1 - a) 1`,
`‖f 0‖ ^ (c₁ / a) ≤ Real.exp (c₂ / a) * sSup ((fun t : ℝ ↦ ‖f t‖) '' Set.Icc (1 - a) 1)`. -/
theorem exists_subinterval_origin_sSup_bound :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      ∀ (f : ℂ → ℂ),
        DifferentiableOn ℂ f (ball 0 1) →
        (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ (1 - ‖z‖)⁻¹) →
        ∀ a ∈ Ioc (0 : ℝ) 1,
          BddAbove ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - a) 1) →
          ‖f 0‖ ^ (c₁ / a) ≤
            Real.exp (c₂ / a) * sSup ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - a) 1) := by
  refine ⟨16, by norm_num, 16 * Real.log 16, mul_pos (by norm_num) (Real.log_pos (by norm_num)),
    fun f hf hgrowth a ha hbdd ↦ norm_zero_rpow_le_exp_mul_sSup_Icc ha hf hgrowth hbdd⟩

end Complex

/-! ### Polynomial consequences -/

namespace Polynomial

/-- Every complex polynomial `P : ℂ[X]` whose coefficients satisfy `∀ i, ‖P.coeff i‖ ≤ 1` obeys the
radial unit-disk growth bound `‖P.eval z‖ ≤ (1 - ‖z‖)⁻¹` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_eval_le_inv_one_sub_norm {P : ℂ[X]} (hP : ∀ i : ℕ, ‖P.coeff i‖ ≤ 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ‖P.eval z‖ ≤ (1 - ‖z‖)⁻¹ := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  rw [eval_eq_sum_range]
  calc
    ‖∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * z ^ i‖
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i * z ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * ‖z‖ ^ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_mul, norm_pow]
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), 1 * ‖z‖ ^ i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hP i) (pow_nonneg (norm_nonneg z) i)
    _ ≤ (1 - ‖z‖)⁻¹ := by
      simp only [one_mul]
      rw [inv_eq_one_div, le_div_iff₀ h1z_pos]
      have hgeom :
          (∑ i ∈ Finset.range (P.natDegree + 1), ‖z‖ ^ i) * (1 - ‖z‖) =
            1 - ‖z‖ ^ (P.natDegree + 1) := by
        simpa [mul_comm] using mul_neg_geom_sum ‖z‖ (P.natDegree + 1)
      have hpow_nonneg : 0 ≤ ‖z‖ ^ (P.natDegree + 1) := pow_nonneg (norm_nonneg z) _
      linarith

/-- **Borwein--Erdélyi--Kós subinterval-to-origin bound for coefficient-bounded polynomials**:
if `P : ℂ[X]` satisfies `∀ i, ‖P.coeff i‖ ≤ 1`, then for every `a ∈ (0, 1]`,
`‖P.eval 0‖ ^ (16 / a) ≤ Real.exp (16 * Real.log 16 / a) * sup_{t ∈ [1 - a, 1]} ‖P.eval t‖`. -/
theorem norm_eval_zero_rpow_le_exp_mul_sSup_Icc {P : ℂ[X]}
    (hP : ∀ i : ℕ, ‖P.coeff i‖ ≤ 1) {a : ℝ} (ha : a ∈ Ioc 0 1) :
    ‖P.eval 0‖ ^ (16 / a) ≤
      Real.exp (16 * Real.log 16 / a) *
        sSup ((fun t : ℝ ↦ ‖P.eval (t : ℂ)‖) '' Icc (1 - a) 1) :=
  Complex.norm_zero_rpow_le_exp_mul_sSup_Icc_of_continuousOn ha
    P.differentiable.differentiableOn
    (fun _ hz ↦ norm_eval_le_inv_one_sub_norm hP hz)
    P.continuous.continuousOn

/-! ### Non-vacuity, boundary-blowup, and growth-sharpness witnesses -/

/-- Non-constant polynomial non-vacuity witness (`P = 1 - (1 / 2) * X`): `P` has degree `1`,
satisfies `∀ i, ‖P.coeff i‖ ≤ 1`, has `P.eval 0 = 1 ≠ 0`, and at `a = 1 / 2` satisfies the
explicit subinterval-to-origin inequality with nonvanishing left-hand side `1`. -/
theorem exists_nonconst_subinterval_origin_witness :
    ∃ P : ℂ[X],
      P.natDegree = 1 ∧
      (∀ i : ℕ, ‖P.coeff i‖ ≤ 1) ∧
      P.eval 0 ≠ 0 ∧
      ‖P.eval 0‖ ^ (16 / (1 / 2 : ℝ)) ≤
        Real.exp (16 * Real.log 16 / (1 / 2 : ℝ)) *
          sSup ((fun t : ℝ ↦ ‖P.eval (t : ℂ)‖) '' Icc (1 - (1 / 2 : ℝ)) 1) := by
  let P : ℂ[X] := 1 - C (1 / 2 : ℂ) * X
  have hcoeff : ∀ i : ℕ, ‖P.coeff i‖ ≤ 1 := by
    intro i
    simp only [P, coeff_sub, coeff_one, coeff_C_mul, coeff_X]
    rcases i with _ | _ | i
    · norm_num
    · norm_num
    · simp
  refine ⟨P, le_antisymm ?_ ?_, hcoeff, ?_,
    norm_eval_zero_rpow_le_exp_mul_sSup_Icc hcoeff ⟨by norm_num, by norm_num⟩⟩
  · exact (natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  · exact le_natDegree_of_ne_zero (by simp [P, coeff_one])
  · norm_num [P]

end Polynomial

namespace Complex

/-- Boundary-blowup witness (`f(z) = (2 * (1 - z))⁻¹`): there exists a function `f : ℂ → ℂ`
holomorphic on `Metric.ball (0 : ℂ) 1` satisfying the strict unit-disk bound
`∀ z ∈ Metric.ball 0 1, ‖f z‖ < (1 - ‖z‖)⁻¹` with `f 0 ≠ 0`, yet whose norm on `[1 - a, 1]` is
unbounded above for every `a ∈ (0, 1]` (demonstrating why the unconditional `[1 - a, 1]` bound
requires `ℝ≥0∞` or an explicit `BddAbove` hypothesis). -/
theorem exists_strict_growth_not_bddAbove_Icc_witness :
    ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < (1 - ‖z‖)⁻¹) ∧
      f 0 ≠ 0 ∧
      ∀ a ∈ Ioc (0 : ℝ) 1, ¬ BddAbove ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - a) 1) := by
  let f : ℂ → ℂ := fun z ↦ (2 * (1 - z))⁻¹
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h1z : (1 : ℂ) - z ≠ 0 := by
      intro h0
      have heq : z = 1 := (sub_eq_zero.mp h0).symm
      rw [mem_ball_zero_iff, heq, norm_one] at hz
      exact lt_irrefl 1 hz
    exact (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_mul 2
      |>.inv (mul_ne_zero two_ne_zero h1z)).differentiableWithinAt
  · intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
    have h1_le : 1 - ‖z‖ ≤ ‖(1 : ℂ) - z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) z
      rwa [norm_one] at htri
    simp only [f, norm_inv, norm_mul, RCLike.norm_ofNat]
    calc
      (2 * ‖(1 : ℂ) - z‖)⁻¹ ≤ (2 * (1 - ‖z‖))⁻¹ :=
        inv_anti₀ (mul_pos two_pos h1z_pos) (mul_le_mul_of_nonneg_left h1_le zero_le_two)
      _ < (1 - ‖z‖)⁻¹ := inv_strictAnti₀ h1z_pos (by linarith)
  · norm_num [f]
  · intro a ha ⟨M, hM⟩
    set B : ℝ := max M 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    set ε : ℝ := min (a / 2) (1 / (4 * B))
    have hε_pos : 0 < ε := lt_min (half_pos ha.1) (by positivity)
    have hε_le_a : ε ≤ a := (min_le_left _ _).trans (by linarith [ha.1])
    have hε_le_B : ε ≤ 1 / (4 * B) := min_le_right _ _
    set t : ℝ := 1 - ε
    have ht_mem : t ∈ Icc (1 - a) 1 := ⟨by linarith, by linarith⟩
    have hft_le : ‖f (t : ℂ)‖ ≤ M := hM ⟨t, ht_mem, rfl⟩
    have hft_eq : ‖f (t : ℂ)‖ = (2 * ε)⁻¹ := by
      have h1t : (1 : ℂ) - (t : ℂ) = (ε : ℂ) := by
        change (1 : ℂ) - ((1 - ε : ℝ) : ℂ) = (ε : ℂ)
        push_cast
        ring
      simp only [f, h1t, norm_inv, norm_mul, RCLike.norm_ofNat, norm_real, Real.norm_eq_abs,
        abs_of_pos hε_pos]
    have h2B_le : 2 * B ≤ (2 * ε)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (mul_pos two_pos hε_pos)]
      have h4Bε : ε * (4 * B) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 4 * B)).mp hε_le_B
      calc
        2 * B * (2 * ε) = ε * (4 * B) := by ring
        _ ≤ 1 := h4Bε
    have hM_le_B : M ≤ B := le_max_left M 1
    linarith

/-- Sharpness of the unit-disk growth hypothesis: if the radial growth bound
`∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ (1 - ‖z‖)⁻¹` is omitted, there do not exist positive constants
`c₁, c₂ > 0` satisfying `‖f 0‖ ^ (c₁ / a) ≤ Real.exp (c₂ / a) * sup_{t ∈ [1 - a, 1]} ‖f t‖` at
`a = 1 / 2`, even when `f` ranges only over entire polynomial functions `z ↦ (1 - (4 / 3) * z) ^ N`
that are bounded and continuous on `[1 - a, 1]`. -/
theorem not_exists_subinterval_origin_bound_without_growth :
    ¬ ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      ∀ (f : ℂ → ℂ),
        DifferentiableOn ℂ f (ball 0 1) →
        BddAbove ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - (1 / 2 : ℝ)) 1) →
        ‖f 0‖ ^ (c₁ / (1 / 2 : ℝ)) ≤
          Real.exp (c₂ / (1 / 2 : ℝ)) *
            sSup ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - (1 / 2 : ℝ)) 1) := by
  rintro ⟨c₁, -, c₂, -, hbound⟩
  set E : ℝ := Real.exp (c₂ / (1 / 2 : ℝ))
  have hE_pos : 0 < E := Real.exp_pos _
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 3 : ℝ) ^ N < E⁻¹ :=
    exists_pow_lt_of_lt_one (inv_pos.mpr hE_pos) (by norm_num)
  let f : ℂ → ℂ := fun z ↦ (1 - (4 / 3 : ℂ) * z) ^ N
  have hf_diff : DifferentiableOn ℂ f (ball 0 1) :=
    ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (4 / 3 : ℂ))).pow N
  have hf_cont : Continuous f := by fun_prop
  have hf_bdd : BddAbove ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - (1 / 2 : ℝ)) 1) :=
    isCompact_Icc.bddAbove_image (hf_cont.comp continuous_ofReal).continuousOn.norm
  have hle := hbound f hf_diff hf_bdd
  have hf0 : ‖f 0‖ ^ (c₁ / (1 / 2 : ℝ)) = 1 := by
    simp [f]
  have hsSup_le :
      sSup ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - (1 / 2 : ℝ)) 1) ≤ (1 / 3 : ℝ) ^ N := by
    have hne : ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - (1 / 2 : ℝ)) 1).Nonempty :=
      ⟨‖f (1 : ℂ)‖, 1, ⟨by norm_num, le_rfl⟩, rfl⟩
    rw [csSup_le_iff hf_bdd hne, forall_mem_image]
    intro t ht
    have ht_lo : (1 / 2 : ℝ) ≤ t := by linarith [ht.1]
    have ht_hi : t ≤ 1 := ht.2
    have hft_eq : f (t : ℂ) = (((1 - 4 / 3 * t) ^ N : ℝ) : ℂ) := by
      simp [f]
    rw [hft_eq, norm_real, Real.norm_eq_abs, abs_pow]
    have habs : |1 - 4 / 3 * t| ≤ 1 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact pow_le_pow_left₀ (abs_nonneg _) habs N
  rw [hf0] at hle
  have hmul_lt : E * sSup ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - (1 / 2 : ℝ)) 1) < 1 := by
    calc
      E * sSup ((fun t : ℝ ↦ ‖f t‖) '' Icc (1 - (1 / 2 : ℝ)) 1)
        ≤ E * (1 / 3 : ℝ) ^ N := mul_le_mul_of_nonneg_left hsSup_le hE_pos.le
      _ < E * E⁻¹ := mul_lt_mul_of_pos_left hN hE_pos
      _ = 1 := mul_inv_cancel₀ hE_pos.ne'
  linarith

end Complex
