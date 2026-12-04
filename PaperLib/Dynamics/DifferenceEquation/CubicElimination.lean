module

public import PaperLib.Dynamics.DifferenceEquation.TaylorNormalForm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Cubic Normal-Form Elimination and Quartic Remainder Estimates

This module formalizes the homogeneous quadratic and cubic complex polynomials `deg2Poly` and
`deg3Poly`, the algebraic degree-4 normal-form remainder estimate
`Dynamics.ns_cubic_normalForm_elim`, and the planar cubic Taylor expansion and quartic remainder
matching lemma `Dynamics.planar_cubic_taylor_remainder` under standard Lean axioms.

## Main declarations

- `Dynamics.deg2Poly`: homogeneous quadratic polynomial in `w` and `w̄`
  (with `Dynamics.deg2Poly_def` and `Dynamics.deg2Poly_zero`).
- `Dynamics.deg3Poly`: homogeneous cubic polynomial in `w` and `w̄`
  (with `Dynamics.deg3Poly_def` and `Dynamics.deg3Poly_zero`).
- `Dynamics.ns_cubic_normalForm_elim`: explicit cancellation of quadratic and non-resonant cubic
  terms by a near-identity polynomial conjugacy `Φ(w) = w + H₂₃(w)`, giving `O(‖w‖⁴)` remainder
  and `O(r³)` local Lipschitz bounds on `closedBall 0 r` (`0 ≤ r ≤ 1`).
- `Dynamics.planar_cubic_taylor_remainder`: matches the degree-2 and degree-3 Taylor polynomials
  of a `C^5` planar map at `(0, 0)` with `deg2Poly`/`deg3Poly` and proves `O(s³)` Lipschitz and
  `O(‖z‖⁴)` pointwise bounds on the fourth-order Taylor remainder.
-/

public section

open Filter Metric Set Topology

namespace Dynamics

section CubicNormalFormAndTaylor

/-- Homogeneous quadratic polynomial `a w² + b w w̄ + c w̄²` on `ℂ`. -/
def deg2Poly (a b c w : ℂ) : ℂ :=
  a * w ^ 2 + b * w * starRingEnd ℂ w + c * (starRingEnd ℂ w) ^ 2

/-- Definitional equation for `Dynamics.deg2Poly`. -/
theorem deg2Poly_def (a b c w : ℂ) :
    deg2Poly a b c w =
      a * w ^ 2 + b * w * starRingEnd ℂ w + c * (starRingEnd ℂ w) ^ 2 := by
  rfl

/-- Evaluation of `Dynamics.deg2Poly` at `0`. -/
@[simp] theorem deg2Poly_zero (a b c : ℂ) : deg2Poly a b c 0 = 0 := by
  simp [deg2Poly_def]

private def deg2Bilin (a b c u v : ℂ) : ℂ :=
  2 * a * u * v + b * (u * starRingEnd ℂ v + starRingEnd ℂ u * v) +
    2 * c * starRingEnd ℂ u * starRingEnd ℂ v

/-- Homogeneous cubic polynomial `p w³ + q w² w̄ + r w w̄² + s w̄³` on `ℂ`. -/
def deg3Poly (p q r s w : ℂ) : ℂ :=
  p * w ^ 3 + q * w ^ 2 * starRingEnd ℂ w + r * w * (starRingEnd ℂ w) ^ 2 +
    s * (starRingEnd ℂ w) ^ 3

/-- Definitional equation for `Dynamics.deg3Poly`. -/
theorem deg3Poly_def (p q r s w : ℂ) :
    deg3Poly p q r s w =
      p * w ^ 3 + q * w ^ 2 * starRingEnd ℂ w + r * w * (starRingEnd ℂ w) ^ 2 +
        s * (starRingEnd ℂ w) ^ 3 := by
  rfl

/-- Evaluation of `Dynamics.deg3Poly` at `0`. -/
@[simp] theorem deg3Poly_zero (p q r s : ℂ) : deg3Poly p q r s 0 = 0 := by
  simp [deg3Poly_def]

private lemma norm_deg2Bilin_sub_le (a b c u₁ u₂ v₁ v₂ : ℂ) :
    ‖deg2Bilin a b c u₁ v₁ - deg2Bilin a b c u₂ v₂‖ ≤
      2 * (‖a‖ + ‖b‖ + ‖c‖) * (‖u₁ - u₂‖ * ‖v₁‖ + ‖u₂‖ * ‖v₁ - v₂‖) := by
  have hid : deg2Bilin a b c u₁ v₁ - deg2Bilin a b c u₂ v₂ =
      deg2Bilin a b c (u₁ - u₂) v₁ + deg2Bilin a b c u₂ (v₁ - v₂) := by
    simp only [deg2Bilin, map_sub]; ring
  have hbd : ∀ u v : ℂ, ‖deg2Bilin a b c u v‖ ≤ 2 * (‖a‖ + ‖b‖ + ‖c‖) * (‖u‖ * ‖v‖) := by
    intro u v
    simp only [deg2Bilin]
    have h1 : ‖2 * a * u * v‖ = 2 * ‖a‖ * (‖u‖ * ‖v‖) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_two]; ring
    have h2 : ‖b * (u * starRingEnd ℂ v + starRingEnd ℂ u * v)‖ ≤ 2 * ‖b‖ * (‖u‖ * ‖v‖) := by
      calc ‖b * (u * starRingEnd ℂ v + starRingEnd ℂ u * v)‖
          = ‖b‖ * ‖u * starRingEnd ℂ v + starRingEnd ℂ u * v‖ := norm_mul _ _
        _ ≤ ‖b‖ * (‖u * starRingEnd ℂ v‖ + ‖starRingEnd ℂ u * v‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg b)
        _ = 2 * ‖b‖ * (‖u‖ * ‖v‖) := by
            rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]; ring
    have h3 : ‖2 * c * starRingEnd ℂ u * starRingEnd ℂ v‖ = 2 * ‖c‖ * (‖u‖ * ‖v‖) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_two, Complex.norm_conj, Complex.norm_conj]
      ring
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1.le h2))
      h3.le)).trans_eq (by ring)
  rw [hid]
  exact ((norm_add_le _ _).trans (add_le_add (hbd _ _) (hbd _ _))).trans_eq (by ring)

private lemma deg3Poly_fourPoint (p q r s : ℂ) {z₁ z₂ w₁ w₂ : ℂ} {ρ : ℝ}
    (hz₁ : ‖z₁‖ ≤ ρ) (hz₂ : ‖z₂‖ ≤ ρ) (hw₁ : ‖w₁‖ ≤ ρ) (hw₂ : ‖w₂‖ ≤ ρ) :
    ‖(deg3Poly p q r s z₁ - deg3Poly p q r s w₁) -
        (deg3Poly p q r s z₂ - deg3Poly p q r s w₂)‖ ≤
      (‖p‖ + ‖q‖ + ‖r‖ + ‖s‖) * (3 * ρ ^ 2 * ‖(z₁ - w₁) - (z₂ - w₂)‖ +
        3 * ρ * (‖z₁ - w₁‖ + ‖z₂ - w₂‖) * ‖w₁ - w₂‖) := by
  let idC : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ
  let conjC : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hid : ∀ z, ‖idC z‖ = ‖z‖ := fun _ ↦ rfl
  have hcj : ∀ z, ‖conjC z‖ = ‖z‖ := fun z ↦ Complex.norm_conj z
  have d30 := norm_fourPoint_deg3 idC idC idC hid hid hid hz₁ hz₂ hw₁ hw₂
  have d21 := norm_fourPoint_deg3 idC idC conjC hid hid hcj hz₁ hz₂ hw₁ hw₂
  have d12 := norm_fourPoint_deg3 idC conjC conjC hid hcj hcj hz₁ hz₂ hw₁ hw₂
  have d03 := norm_fourPoint_deg3 conjC conjC conjC hcj hcj hcj hz₁ hz₂ hw₁ hw₂
  have hsplit : (deg3Poly p q r s z₁ - deg3Poly p q r s w₁) -
        (deg3Poly p q r s z₂ - deg3Poly p q r s w₂) =
      p * ((idC z₁ * idC z₁ * idC z₁ - idC w₁ * idC w₁ * idC w₁) -
        (idC z₂ * idC z₂ * idC z₂ - idC w₂ * idC w₂ * idC w₂)) +
      q * ((idC z₁ * idC z₁ * conjC z₁ - idC w₁ * idC w₁ * conjC w₁) -
        (idC z₂ * idC z₂ * conjC z₂ - idC w₂ * idC w₂ * conjC w₂)) +
      r * ((idC z₁ * conjC z₁ * conjC z₁ - idC w₁ * conjC w₁ * conjC w₁) -
        (idC z₂ * conjC z₂ * conjC z₂ - idC w₂ * conjC w₂ * conjC w₂)) +
      s * ((conjC z₁ * conjC z₁ * conjC z₁ - conjC w₁ * conjC w₁ * conjC w₁) -
        (conjC z₂ * conjC z₂ * conjC z₂ - conjC w₂ * conjC w₂ * conjC w₂)) := by
    simp only [deg3Poly_def, idC, conjC, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    ring
  rw [hsplit]
  have hb : ∀ (k x : ℂ) {m : ℝ}, ‖x‖ ≤ m → ‖k * x‖ ≤ ‖k‖ * m := fun k x m hx ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg k)
  have s12 := (norm_add_le _ _).trans (add_le_add (hb p _ d30) (hb q _ d21))
  have s123 := (norm_add_le _ _).trans (add_le_add s12 (hb r _ d12))
  exact ((norm_add_le _ _).trans (add_le_add s123 (hb s _ d03))).trans (by linarith)

private lemma norm_polyH2 (a b c w : ℂ) {r : ℝ} (hw : ‖w‖ ≤ r) :
    ‖polyH23 a b c 0 0 0 w‖ ≤ (‖a‖ + ‖b‖ + ‖c‖) * r ^ 2 := by
  simp only [polyH23_def, zero_mul, add_zero]
  have h1 : ‖a * w ^ 2‖ ≤ ‖a‖ * r ^ 2 := by
    rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2)
      (norm_nonneg _)
  have h2 : ‖b * w * starRingEnd ℂ w‖ ≤ ‖b‖ * r ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (norm_nonneg _)
  have h3 : ‖c * (starRingEnd ℂ w) ^ 2‖ ≤ ‖c‖ * r ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (norm_nonneg _)
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
    h3)).trans_eq (by ring)

private lemma norm_polyH3 (p q s w : ℂ) {r : ℝ} (hw : ‖w‖ ≤ r) :
    ‖polyH23 0 0 0 p q s w‖ ≤ (‖p‖ + ‖q‖ + ‖s‖) * r ^ 3 := by
  simp only [polyH23_def, zero_mul, zero_add]
  have h1 : ‖p * w ^ 3‖ ≤ ‖p‖ * r ^ 3 := by
    rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 3)
      (norm_nonneg _)
  have h2 : ‖q * w * (starRingEnd ℂ w) ^ 2‖ ≤ ‖q‖ * r ^ 3 := by
    calc ‖q * w * (starRingEnd ℂ w) ^ 2‖
        = ‖q‖ * (‖w‖ * ‖w‖ ^ 2) := by
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj]; ring
      _ ≤ ‖q‖ * (r * r ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hw (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg _)
                ((norm_nonneg w).trans hw)) (norm_nonneg _)
      _ = ‖q‖ * r ^ 3 := by ring
  have h3 : ‖s * (starRingEnd ℂ w) ^ 3‖ ≤ ‖s‖ * r ^ 3 := by
    rw [norm_mul, norm_pow, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 3) (norm_nonneg _)
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
    h3)).trans_eq (by ring)

private lemma cubic_rem_lip_bound
    (μ₀ g20 g11 g02 g30 g21 g12 g03 h20 h11 h02 h30 h12 h03 d₁ : ℂ)
    (hnorm_μ0 : ‖μ₀‖ = 1) (rem₀ : ℂ → ℂ) (hrem₀0 : rem₀ 0 = 0)
    (hrem_eq : ∀ w : ℂ, rem₀ w =
      deg2Bilin g20 g11 g02 w (polyH23 0 0 0 h30 h12 h03 w) +
      polyH23 g20 g11 g02 0 0 0 (polyH23 h20 h11 h02 h30 h12 h03 w) +
      (deg3Poly g30 g21 g12 g03 (w + polyH23 h20 h11 h02 h30 h12 h03 w) -
        deg3Poly g30 g21 g12 g03 w) -
      (polyH23 h20 h11 h02 0 0 0 (μ₀ * w + d₁ * w ^ 2 * starRingEnd ℂ w) -
        polyH23 h20 h11 h02 0 0 0 (μ₀ * w)) -
      (polyH23 0 0 0 h30 h12 h03 (μ₀ * w + d₁ * w ^ 2 * starRingEnd ℂ w) -
        polyH23 0 0 0 h30 h12 h03 (μ₀ * w))) :
    ∃ C ≥ (0 : ℝ),
      (∀ w ∈ Metric.closedBall (0 : ℂ) 1, ‖rem₀ w‖ ≤ C * ‖w‖ ^ 4) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ w₁ ∈ Metric.closedBall (0 : ℂ) r,
        ∀ w₂ ∈ Metric.closedBall (0 : ℂ) r, ‖rem₀ w₁ - rem₀ w₂‖ ≤ C * r ^ 3 * ‖w₁ - w₂‖) := by
  let cQ := ‖g20‖ + ‖g11‖ + ‖g02‖
  let cK := ‖g30‖ + ‖g21‖ + ‖g12‖ + ‖g03‖
  let cH₂ := ‖h20‖ + ‖h11‖ + ‖h02‖
  let cH₃ := ‖h30‖ + ‖h12‖ + ‖h03‖
  let cH := cH₂ + cH₃
  let cHL := 3 * cH₂ + 6 * cH₃
  let cD := ‖d₁‖
  let C₁ := 14 * cQ * cH₃
  let C₂ := 3 * cQ * cH * cHL
  let C₃ := cK * (3 * (1 + cH) ^ 2 * cHL + 6 * (1 + cH) * cH)
  let C₄ := cH₂ * (6 * (1 + cD) * cD + 2 * cD)
  let C₅ := cH₃ * (9 * (1 + cD) ^ 2 * cD + 6 * (1 + cD) * cD)
  let C := C₁ + C₂ + C₃ + C₄ + C₅
  have hC_nn : 0 ≤ C := by positivity
  have hlip_all : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ w₁ ∈ Metric.closedBall (0 : ℂ) r,
      ∀ w₂ ∈ Metric.closedBall (0 : ℂ) r, ‖rem₀ w₁ - rem₀ w₂‖ ≤ C * r ^ 3 * ‖w₁ - w₂‖ := by
    intro r hr w₁ hw₁ w₂ hw₂
    have hr0 : 0 ≤ r := hr.1
    have hr1 : r ≤ 1 := hr.2
    have hn₁ : ‖w₁‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw₁
    have hn₂ : ‖w₂‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw₂
    have hr21 : r ^ 2 ≤ r := by simpa [sq] using mul_le_of_le_one_right hr0 hr1
    have hr32 : r ^ 3 ≤ r ^ 2 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg r) hr1
    have hH_bd : ∀ w, ‖w‖ ≤ r → ‖polyH23 h20 h11 h02 h30 h12 h03 w‖ ≤ cH * r ^ 2 := fun w hw ↦ by
      have hsp : polyH23 h20 h11 h02 h30 h12 h03 w =
          polyH23 h20 h11 h02 0 0 0 w + polyH23 0 0 0 h30 h12 h03 w := by
        simp only [polyH23_def]; ring
      rw [hsp]
      have hsum := (norm_add_le _ _).trans (add_le_add (norm_polyH2 h20 h11 h02 w hw)
        (norm_polyH3 h30 h12 h03 w hw))
      have h3 : cH₃ * r ^ 3 ≤ cH₃ * r ^ 2 := mul_le_mul_of_nonneg_left hr32 (by positivity)
      have hc : cH * r ^ 2 = cH₂ * r ^ 2 + cH₃ * r ^ 2 := by dsimp [cH]; ring
      linarith only [hsum, h3, hc]
    have hH₃_lip : ‖polyH23 0 0 0 h30 h12 h03 w₁ - polyH23 0 0 0 h30 h12 h03 w₂‖ ≤
        6 * cH₃ * r ^ 2 * ‖w₁ - w₂‖ := by
      simpa [cH₃] using polyH23_lip 0 0 0 h30 h12 h03 hn₁ hn₂
    have hH_lip : ‖polyH23 h20 h11 h02 h30 h12 h03 w₁ - polyH23 h20 h11 h02 h30 h12 h03 w₂‖ ≤
        cHL * r * ‖w₁ - w₂‖ := by
      have h := polyH23_lip h20 h11 h02 h30 h12 h03 hn₁ hn₂
      have hle : 3 * cH₂ * r + 6 * cH₃ * r ^ 2 ≤ cHL * r := by
        have h6 := mul_le_mul_of_nonneg_left hr21 (show 0 ≤ 6 * cH₃ by positivity)
        have hdef : cHL * r = 3 * cH₂ * r + 6 * cH₃ * r := by dsimp [cHL]; ring
        linarith only [h6, hdef]
      exact h.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
    have hD_bd : ∀ w, ‖w‖ ≤ r → ‖d₁ * w ^ 2 * starRingEnd ℂ w‖ ≤ cD * r ^ 3 := fun w hw ↦ by
      calc ‖d₁ * w ^ 2 * starRingEnd ℂ w‖
          = cD * (‖w‖ * ‖w‖ ^ 2) := by
              rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj]; dsimp [cD]; ring
        _ ≤ cD * (r * r ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hw (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg _) hr0)
              (norm_nonneg _)
        _ = cD * r ^ 3 := by ring
    have hD_lip : ‖d₁ * w₁ ^ 2 * starRingEnd ℂ w₁ - d₁ * w₂ ^ 2 * starRingEnd ℂ w₂‖ ≤
        3 * cD * r ^ 2 * ‖w₁ - w₂‖ := by
      have h := deg3Poly_fourPoint 0 d₁ 0 0 hn₁ hn₂ (by simp [hr0] : ‖(0 : ℂ)‖ ≤ r)
        (by simp [hr0] : ‖(0 : ℂ)‖ ≤ r)
      simp only [deg3Poly_def, zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero,
        zero_add, add_zero, sub_zero, norm_zero] at h
      exact h.trans_eq (by dsimp [cD]; ring)
    have ht1 : ‖deg2Bilin g20 g11 g02 w₁ (polyH23 0 0 0 h30 h12 h03 w₁) -
          deg2Bilin g20 g11 g02 w₂ (polyH23 0 0 0 h30 h12 h03 w₂)‖ ≤ C₁ * r ^ 3 * ‖w₁ - w₂‖ := by
      have h := norm_deg2Bilin_sub_le g20 g11 g02 w₁ w₂
        (polyH23 0 0 0 h30 h12 h03 w₁) (polyH23 0 0 0 h30 h12 h03 w₂)
      have hb1 : ‖w₁ - w₂‖ * ‖polyH23 0 0 0 h30 h12 h03 w₁‖ ≤ ‖w₁ - w₂‖ * (cH₃ * r ^ 3) :=
        mul_le_mul_of_nonneg_left (norm_polyH3 h30 h12 h03 w₁ hn₁) (norm_nonneg _)
      have hb2 : ‖w₂‖ * ‖polyH23 0 0 0 h30 h12 h03 w₁ - polyH23 0 0 0 h30 h12 h03 w₂‖ ≤
          r * (6 * cH₃ * r ^ 2 * ‖w₁ - w₂‖) :=
        mul_le_mul hn₂ hH₃_lip (norm_nonneg _) hr0
      refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (by positivity)).trans_eq ?_)
      dsimp [C₁, cQ, cH₃]; ring
    have ht2 : ‖polyH23 g20 g11 g02 0 0 0 (polyH23 h20 h11 h02 h30 h12 h03 w₁) -
          polyH23 g20 g11 g02 0 0 0 (polyH23 h20 h11 h02 h30 h12 h03 w₂)‖ ≤
        C₂ * r ^ 3 * ‖w₁ - w₂‖ := by
      have h := polyH23_lip g20 g11 g02 0 0 0 (hH_bd w₁ hn₁) (hH_bd w₂ hn₂)
      simp only [norm_zero, add_zero, mul_zero, zero_mul] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hH_lip (by positivity)).trans_eq (by
        dsimp [C₂, cQ]; ring))
    have ht3 : ‖(deg3Poly g30 g21 g12 g03 (w₁ + polyH23 h20 h11 h02 h30 h12 h03 w₁) -
            deg3Poly g30 g21 g12 g03 w₁) -
          (deg3Poly g30 g21 g12 g03 (w₂ + polyH23 h20 h11 h02 h30 h12 h03 w₂) -
            deg3Poly g30 g21 g12 g03 w₂)‖ ≤ C₃ * r ^ 3 * ‖w₁ - w₂‖ := by
      let ρ := (1 + cH) * r
      have hcH_nn : 0 ≤ cH := by positivity
      have hρ1 : ‖w₁ + polyH23 h20 h11 h02 h30 h12 h03 w₁‖ ≤ ρ := by
        have hcr := mul_le_mul_of_nonneg_left hr21 hcH_nn
        have hρd : ρ = r + cH * r := by dsimp [ρ]; ring
        linarith only [norm_add_le w₁ (polyH23 h20 h11 h02 h30 h12 h03 w₁),
          hn₁, hH_bd w₁ hn₁, hcr, hρd]
      have hρ2 : ‖w₂ + polyH23 h20 h11 h02 h30 h12 h03 w₂‖ ≤ ρ := by
        have hcr := mul_le_mul_of_nonneg_left hr21 hcH_nn
        have hρd : ρ = r + cH * r := by dsimp [ρ]; ring
        linarith only [norm_add_le w₂ (polyH23 h20 h11 h02 h30 h12 h03 w₂),
          hn₂, hH_bd w₂ hn₂, hcr, hρd]
      have hrρ : r ≤ ρ := le_mul_of_one_le_left hr0 (by linarith only [hcH_nn])
      have hwρ1 : ‖w₁‖ ≤ ρ := hn₁.trans hrρ
      have hwρ2 : ‖w₂‖ ≤ ρ := hn₂.trans hrρ
      have h := deg3Poly_fourPoint g30 g21 g12 g03 hρ1 hρ2 hwρ1 hwρ2
      simp only [add_sub_cancel_left] at h
      have h1 : 3 * ρ ^ 2 * ‖polyH23 h20 h11 h02 h30 h12 h03 w₁ -
          polyH23 h20 h11 h02 h30 h12 h03 w₂‖ ≤ 3 * ρ ^ 2 * (cHL * r * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left hH_lip (by positivity)
      have h2 : 3 * ρ * (‖polyH23 h20 h11 h02 h30 h12 h03 w₁‖ +
          ‖polyH23 h20 h11 h02 h30 h12 h03 w₂‖) * ‖w₁ - w₂‖ ≤
          3 * ρ * (2 * cH * r ^ 2) * ‖w₁ - w₂‖ := by
        gcongr; linarith only [hH_bd w₁ hn₁, hH_bd w₂ hn₂]
      refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans_eq ?_)
      dsimp [C₃, cK, ρ]; ring
    let ρD := (1 + cD) * r
    have hcD_nn : 0 ≤ cD := by positivity
    have hμw : ∀ w, ‖w‖ ≤ r → ‖μ₀ * w‖ ≤ r := fun w hw ↦ by
      rw [norm_mul, hnorm_μ0, one_mul]; exact hw
    have hρD1 : ‖μ₀ * w₁ + d₁ * w₁ ^ 2 * starRingEnd ℂ w₁‖ ≤ ρD := by
      have h31 := hr32.trans hr21
      have hcr := mul_le_mul_of_nonneg_left h31 hcD_nn
      have hρd : ρD = r + cD * r := by dsimp [ρD]; ring
      linarith only [norm_add_le (μ₀ * w₁) (d₁ * w₁ ^ 2 * starRingEnd ℂ w₁),
        hμw w₁ hn₁, hD_bd w₁ hn₁, hcr, hρd]
    have hρD2 : ‖μ₀ * w₂ + d₁ * w₂ ^ 2 * starRingEnd ℂ w₂‖ ≤ ρD := by
      have h31 := hr32.trans hr21
      have hcr := mul_le_mul_of_nonneg_left h31 hcD_nn
      have hρd : ρD = r + cD * r := by dsimp [ρD]; ring
      linarith only [norm_add_le (μ₀ * w₂) (d₁ * w₂ ^ 2 * starRingEnd ℂ w₂),
        hμw w₂ hn₂, hD_bd w₂ hn₂, hcr, hρd]
    have hrρD : r ≤ ρD := le_mul_of_one_le_left hr0 (by linarith only [hcD_nn])
    have hwD1 : ‖μ₀ * w₁‖ ≤ ρD := (hμw w₁ hn₁).trans hrρD
    have hwD2 : ‖μ₀ * w₂‖ ≤ ρD := (hμw w₂ hn₂).trans hrρD
    have hmw : ‖μ₀ * w₁ - μ₀ * w₂‖ = ‖w₁ - w₂‖ := by
      rw [← mul_sub, norm_mul, hnorm_μ0, one_mul]
    have ht4 : ‖(polyH23 h20 h11 h02 0 0 0 (μ₀ * w₁ + d₁ * w₁ ^ 2 * starRingEnd ℂ w₁) -
            polyH23 h20 h11 h02 0 0 0 (μ₀ * w₁)) -
          (polyH23 h20 h11 h02 0 0 0 (μ₀ * w₂ + d₁ * w₂ ^ 2 * starRingEnd ℂ w₂) -
            polyH23 h20 h11 h02 0 0 0 (μ₀ * w₂))‖ ≤ C₄ * r ^ 3 * ‖w₁ - w₂‖ := by
      have h := polyH23_fourPoint h20 h11 h02 0 0 0 hρD1 hρD2 hwD1 hwD2
      simp only [add_sub_cancel_left, norm_zero, add_zero, mul_zero, zero_mul] at h
      rw [hmw] at h
      have h1 : 2 * cH₂ * ρD * ‖d₁ * w₁ ^ 2 * starRingEnd ℂ w₁ -
          d₁ * w₂ ^ 2 * starRingEnd ℂ w₂‖ ≤ 2 * cH₂ * ρD * (3 * cD * r ^ 2 * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left hD_lip (by positivity)
      have h2 : cH₂ * (‖d₁ * w₁ ^ 2 * starRingEnd ℂ w₁‖ +
          ‖d₁ * w₂ ^ 2 * starRingEnd ℂ w₂‖) * ‖w₁ - w₂‖ ≤ cH₂ * (2 * cD * r ^ 3) * ‖w₁ - w₂‖ := by
        gcongr; linarith [hD_bd w₁ hn₁, hD_bd w₂ hn₂]
      exact h.trans ((add_le_add h1 h2).trans_eq (by dsimp [C₄, cH₂, ρD]; ring))
    have ht5 : ‖(polyH23 0 0 0 h30 h12 h03 (μ₀ * w₁ + d₁ * w₁ ^ 2 * starRingEnd ℂ w₁) -
            polyH23 0 0 0 h30 h12 h03 (μ₀ * w₁)) -
          (polyH23 0 0 0 h30 h12 h03 (μ₀ * w₂ + d₁ * w₂ ^ 2 * starRingEnd ℂ w₂) -
            polyH23 0 0 0 h30 h12 h03 (μ₀ * w₂))‖ ≤ C₅ * r ^ 3 * ‖w₁ - w₂‖ := by
      have h := polyH23_fourPoint 0 0 0 h30 h12 h03 hρD1 hρD2 hwD1 hwD2
      simp only [add_sub_cancel_left, norm_zero, add_zero, zero_add, mul_zero, zero_mul] at h
      rw [hmw] at h
      have h1 : 3 * cH₃ * ρD ^ 2 * ‖d₁ * w₁ ^ 2 * starRingEnd ℂ w₁ -
          d₁ * w₂ ^ 2 * starRingEnd ℂ w₂‖ ≤
          3 * cH₃ * ρD ^ 2 * (3 * cD * r ^ 2 * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left hD_lip (by positivity)
      have h2 : 3 * cH₃ * ρD * (‖d₁ * w₁ ^ 2 * starRingEnd ℂ w₁‖ +
          ‖d₁ * w₂ ^ 2 * starRingEnd ℂ w₂‖) * ‖w₁ - w₂‖ ≤
          3 * cH₃ * ρD * (2 * cD * r ^ 3) * ‖w₁ - w₂‖ := by
        gcongr; linarith [hD_bd w₁ hn₁, hD_bd w₂ hn₂]
      calc _ ≤ 3 * cH₃ * ρD ^ 2 * (3 * cD * r ^ 2 * ‖w₁ - w₂‖) +
            3 * cH₃ * ρD * (2 * cD * r ^ 3) * ‖w₁ - w₂‖ := by
              dsimp [cH₃]
              exact h.trans (add_le_add h1 h2)
        _ = C₅ * r ^ 4 * ‖w₁ - w₂‖ := by dsimp [C₅, cH₃, ρD]; ring
        _ ≤ C₅ * r ^ 3 * ‖w₁ - w₂‖ := by
            have hr43 : r ^ 4 ≤ r ^ 3 := by
              rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr0 3) hr1
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr43 (by positivity))
              (norm_nonneg _)
    have hsplit : rem₀ w₁ - rem₀ w₂ =
        (deg2Bilin g20 g11 g02 w₁ (polyH23 0 0 0 h30 h12 h03 w₁) -
          deg2Bilin g20 g11 g02 w₂ (polyH23 0 0 0 h30 h12 h03 w₂)) +
        (polyH23 g20 g11 g02 0 0 0 (polyH23 h20 h11 h02 h30 h12 h03 w₁) -
          polyH23 g20 g11 g02 0 0 0 (polyH23 h20 h11 h02 h30 h12 h03 w₂)) +
        ((deg3Poly g30 g21 g12 g03 (w₁ + polyH23 h20 h11 h02 h30 h12 h03 w₁) -
            deg3Poly g30 g21 g12 g03 w₁) -
          (deg3Poly g30 g21 g12 g03 (w₂ + polyH23 h20 h11 h02 h30 h12 h03 w₂) -
            deg3Poly g30 g21 g12 g03 w₂)) -
        ((polyH23 h20 h11 h02 0 0 0 (μ₀ * w₁ + d₁ * w₁ ^ 2 * starRingEnd ℂ w₁) -
            polyH23 h20 h11 h02 0 0 0 (μ₀ * w₁)) -
          (polyH23 h20 h11 h02 0 0 0 (μ₀ * w₂ + d₁ * w₂ ^ 2 * starRingEnd ℂ w₂) -
            polyH23 h20 h11 h02 0 0 0 (μ₀ * w₂))) -
        ((polyH23 0 0 0 h30 h12 h03 (μ₀ * w₁ + d₁ * w₁ ^ 2 * starRingEnd ℂ w₁) -
            polyH23 0 0 0 h30 h12 h03 (μ₀ * w₁)) -
          (polyH23 0 0 0 h30 h12 h03 (μ₀ * w₂ + d₁ * w₂ ^ 2 * starRingEnd ℂ w₂) -
            polyH23 0 0 0 h30 h12 h03 (μ₀ * w₂))) := by
      rw [hrem_eq w₁, hrem_eq w₂]; ring
    rw [hsplit]
    have s12 := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have s123 := (norm_add_le _ _).trans (add_le_add s12 ht3)
    have s1234 := (norm_sub_le _ _).trans (add_le_add s123 ht4)
    refine ((norm_sub_le _ _).trans (add_le_add s1234 ht5)).trans_eq ?_
    dsimp [C]; ring
  refine ⟨C, hC_nn, fun w hw ↦ ?_, hlip_all⟩
  have hn : ‖w‖ ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg w, by
    simpa [Metric.mem_closedBall, dist_zero_right] using hw⟩
  have hw_mem : w ∈ Metric.closedBall (0 : ℂ) ‖w‖ := by
    simp [Metric.mem_closedBall, dist_zero_right]
  have hl := hlip_all ‖w‖ hn w hw_mem 0 (Metric.mem_closedBall_self (norm_nonneg w))
  rw [hrem₀0, sub_zero, sub_zero] at hl
  calc ‖rem₀ w‖ ≤ C * ‖w‖ ^ 3 * ‖w‖ := hl
    _ = C * ‖w‖ ^ 4 := by ring

/-- Algebraic cancellation of quadratic and non-resonant cubic terms by the near-identity
conjugacy `Φ w = w + polyH23 h20 h11 h02 h30 h12 h03 w`, yielding `O(‖w‖⁴)` remainder and
`O(r³)` local Lipschitz bounds on `closedBall 0 r` (`0 ≤ r ≤ 1`). -/
theorem ns_cubic_normalForm_elim (μ₀ g20 g11 g02 g30 g21 g12 g03 : ℂ)
    (hunit : μ₀.re ^ 2 + μ₀.im ^ 2 = 1)
    (hnonres : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → μ₀ ^ m ≠ 1) :
    let μ₀Conj := starRingEnd ℂ μ₀
    let h20 := g20 / (μ₀ ^ 2 - μ₀)
    let h11 := g11 / (1 - μ₀)
    let h02 := g02 / (μ₀Conj ^ 2 - μ₀)
    let h30 := (2 * g20 * h20 + g11 * starRingEnd ℂ h02 + g30) / (μ₀ ^ 3 - μ₀)
    let h12 := (2 * g20 * h02 + g11 * starRingEnd ℂ h20 + g11 * h11 +
      2 * g02 * starRingEnd ℂ h11 + g12) / (μ₀Conj - μ₀)
    let h03 := (g11 * h02 + 2 * g02 * starRingEnd ℂ h20 + g03) / (μ₀Conj ^ 3 - μ₀)
    let d₁ := 2 * g20 * h11 + g11 * starRingEnd ℂ h11 + g11 * h20 +
      2 * g02 * starRingEnd ℂ h02 + g21
    let Φ : ℂ → ℂ := fun w ↦ w + polyH23 h20 h11 h02 h30 h12 h03 w
    let Q : ℂ → ℂ := fun z ↦ deg2Poly g20 g11 g02 z
    let K : ℂ → ℂ := fun z ↦ deg3Poly g30 g21 g12 g03 z
    let rem₀ : ℂ → ℂ := fun w ↦
      (μ₀ * Φ w + Q (Φ w) + K (Φ w)) - Φ (μ₀ * w + d₁ * ((‖w‖ ^ 2 : ℝ) : ℂ) * w)
    ∃ C ≥ (0 : ℝ),
      (∀ w ∈ Metric.closedBall (0 : ℂ) 1, ‖rem₀ w‖ ≤ C * ‖w‖ ^ 4) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ w₁ ∈ Metric.closedBall (0 : ℂ) r,
        ∀ w₂ ∈ Metric.closedBall (0 : ℂ) r, ‖rem₀ w₁ - rem₀ w₂‖ ≤ C * r ^ 3 * ‖w₁ - w₂‖) := by
  intro μ₀Conj h20 h11 h02 h30 h12 h03 d₁ Φ Q K rem₀
  have hmc_mul : μ₀ * μ₀Conj = 1 := by
    rw [Complex.mul_conj]
    exact_mod_cast (show Complex.normSq μ₀ = 1 by
      simp only [Complex.normSq_apply]; linear_combination hunit)
  have hμ0 : μ₀ ≠ 0 := left_ne_zero_of_mul_eq_one hmc_mul
  have hnorm_μ0 : ‖μ₀‖ = 1 := by
    rw [Complex.norm_def, show Complex.normSq μ₀ = 1 by
      simp only [Complex.normSq_apply]; linear_combination hunit, Real.sqrt_one]
  have hp : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → μ₀ ^ m - 1 ≠ 0 :=
    fun m hm1 hm4 ↦ sub_ne_zero.mpr (hnonres m hm1 hm4)
  have hd20 : μ₀ ^ 2 - μ₀ ≠ 0 := by
    rw [show μ₀ ^ 2 - μ₀ = μ₀ * (μ₀ ^ 1 - 1) by ring]
    exact mul_ne_zero hμ0 (hp 1 (by norm_num) (by norm_num))
  have hd11 : 1 - μ₀ ≠ 0 :=
    sub_ne_zero.mpr (by simpa using (hnonres 1 (by norm_num) (by norm_num)).symm)
  have hd02 : μ₀Conj ^ 2 - μ₀ ≠ 0 := by
    intro h
    have h1 : μ₀ ^ 2 * (μ₀Conj ^ 2 - μ₀) = 1 - μ₀ ^ 3 := by
      calc μ₀ ^ 2 * (μ₀Conj ^ 2 - μ₀) = (μ₀ * μ₀Conj) ^ 2 - μ₀ ^ 3 := by ring
        _ = 1 - μ₀ ^ 3 := by rw [hmc_mul, one_pow]
    rw [h, mul_zero] at h1
    exact (hp 3 (by norm_num) (by norm_num)) (by linear_combination h1)
  have hd30 : μ₀ ^ 3 - μ₀ ≠ 0 := by
    rw [show μ₀ ^ 3 - μ₀ = μ₀ * (μ₀ ^ 2 - 1) by ring]
    exact mul_ne_zero hμ0 (hp 2 (by norm_num) (by norm_num))
  have hd12 : μ₀Conj - μ₀ ≠ 0 := by
    intro h
    have h1 : μ₀ * (μ₀Conj - μ₀) = 1 - μ₀ ^ 2 := by
      calc μ₀ * (μ₀Conj - μ₀) = μ₀ * μ₀Conj - μ₀ ^ 2 := by ring
        _ = 1 - μ₀ ^ 2 := by rw [hmc_mul]
    rw [h, mul_zero] at h1
    exact (hp 2 (by norm_num) (by norm_num)) (by linear_combination h1)
  have hd03 : μ₀Conj ^ 3 - μ₀ ≠ 0 := by
    intro h
    have h1 : μ₀ ^ 3 * (μ₀Conj ^ 3 - μ₀) = 1 - μ₀ ^ 4 := by
      calc μ₀ ^ 3 * (μ₀Conj ^ 3 - μ₀) = (μ₀ * μ₀Conj) ^ 3 - μ₀ ^ 4 := by ring
        _ = 1 - μ₀ ^ 4 := by rw [hmc_mul, one_pow]
    rw [h, mul_zero] at h1
    exact (hp 4 (by norm_num) (by norm_num)) (by linear_combination h1)
  have e20 : (μ₀ ^ 2 - μ₀) * h20 = g20 := mul_div_cancel₀ _ hd20
  have e11 : (1 - μ₀) * h11 = g11 := mul_div_cancel₀ _ hd11
  have e02 : (μ₀Conj ^ 2 - μ₀) * h02 = g02 := mul_div_cancel₀ _ hd02
  have e30 : (μ₀ ^ 3 - μ₀) * h30 = 2 * g20 * h20 + g11 * starRingEnd ℂ h02 + g30 :=
    mul_div_cancel₀ _ hd30
  have e12 : (μ₀Conj - μ₀) * h12 = 2 * g20 * h02 + g11 * starRingEnd ℂ h20 + g11 * h11 +
      2 * g02 * starRingEnd ℂ h11 + g12 := mul_div_cancel₀ _ hd12
  have e03 : (μ₀Conj ^ 3 - μ₀) * h03 = g11 * h02 + 2 * g02 * starRingEnd ℂ h20 + g03 :=
    mul_div_cancel₀ _ hd03
  have hrem_eq : ∀ w : ℂ, rem₀ w =
      deg2Bilin g20 g11 g02 w (polyH23 0 0 0 h30 h12 h03 w) +
      polyH23 g20 g11 g02 0 0 0 (polyH23 h20 h11 h02 h30 h12 h03 w) +
      (deg3Poly g30 g21 g12 g03 (w + polyH23 h20 h11 h02 h30 h12 h03 w) -
        deg3Poly g30 g21 g12 g03 w) -
      (polyH23 h20 h11 h02 0 0 0 (μ₀ * w + d₁ * w ^ 2 * starRingEnd ℂ w) -
        polyH23 h20 h11 h02 0 0 0 (μ₀ * w)) -
      (polyH23 0 0 0 h30 h12 h03 (μ₀ * w + d₁ * w ^ 2 * starRingEnd ℂ w) -
        polyH23 0 0 0 h30 h12 h03 (μ₀ * w)) := by
    intro w
    have hw_sq : ((‖w‖ ^ 2 : ℝ) : ℂ) * w = w ^ 2 * starRingEnd ℂ w := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring
    have hH_split : polyH23 h20 h11 h02 h30 h12 h03 w =
        polyH23 h20 h11 h02 0 0 0 w + polyH23 0 0 0 h30 h12 h03 w := by
      simp only [polyH23_def]; ring
    have hQ_eq : Q (Φ w) = deg2Poly g20 g11 g02 w +
        deg2Bilin g20 g11 g02 w (polyH23 h20 h11 h02 0 0 0 w) +
        deg2Bilin g20 g11 g02 w (polyH23 0 0 0 h30 h12 h03 w) +
        polyH23 g20 g11 g02 0 0 0 (polyH23 h20 h11 h02 h30 h12 h03 w) := by
      have hH_w : Φ w = w + (polyH23 h20 h11 h02 0 0 0 w + polyH23 0 0 0 h30 h12 h03 w) := by
        simp only [Φ, hH_split]
      simp only [Q, hH_w, deg2Poly_def, deg2Bilin, polyH23_def, map_add, map_mul, map_pow,
        zero_mul, zero_add, add_zero]
      ring
    have hD_eq : d₁ * ((‖w‖ ^ 2 : ℝ) : ℂ) * w = d₁ * w ^ 2 * starRingEnd ℂ w := by
      rw [mul_assoc, hw_sq, ← mul_assoc]
    have hΦ_eq : Φ (μ₀ * w + d₁ * w ^ 2 * starRingEnd ℂ w) =
        (μ₀ * w + d₁ * w ^ 2 * starRingEnd ℂ w) +
          polyH23 h20 h11 h02 0 0 0 (μ₀ * w + d₁ * w ^ 2 * starRingEnd ℂ w) +
          polyH23 0 0 0 h30 h12 h03 (μ₀ * w + d₁ * w ^ 2 * starRingEnd ℂ w) := by
      simp only [Φ, polyH23_def]; ring
    have hcancel2 : μ₀ * polyH23 h20 h11 h02 0 0 0 w + deg2Poly g20 g11 g02 w -
        polyH23 h20 h11 h02 0 0 0 (μ₀ * w) = 0 := by
      simp only [polyH23_def, deg2Poly_def, map_mul, show starRingEnd ℂ μ₀ = μ₀Conj from rfl,
        zero_mul, add_zero]
      linear_combination -w ^ 2 * e20 - w * starRingEnd ℂ w * e11 -
        (starRingEnd ℂ w) ^ 2 * e02 - h11 * w * starRingEnd ℂ w * hmc_mul
    have hcancel3 : μ₀ * polyH23 0 0 0 h30 h12 h03 w +
        deg2Bilin g20 g11 g02 w (polyH23 h20 h11 h02 0 0 0 w) + K w -
        d₁ * w ^ 2 * starRingEnd ℂ w - polyH23 0 0 0 h30 h12 h03 (μ₀ * w) = 0 := by
      simp only [polyH23_def, deg2Bilin, K, deg3Poly_def, map_add, map_mul, map_pow,
        Complex.conj_conj, show starRingEnd ℂ μ₀ = μ₀Conj from rfl,
        zero_mul, zero_add, add_zero]
      linear_combination -w ^ 3 * e30 - w * (starRingEnd ℂ w) ^ 2 * e12 -
        (starRingEnd ℂ w) ^ 3 * e03 - h12 * w * μ₀Conj * (starRingEnd ℂ w) ^ 2 * hmc_mul
    dsimp only [rem₀]
    rw [hD_eq, hΦ_eq, hQ_eq, show Φ w = w + polyH23 h20 h11 h02 h30 h12 h03 w from rfl, hH_split]
    linear_combination hcancel2 + hcancel3
  have hrem0 : rem₀ 0 = 0 := by
    simp [rem₀, Φ, Q, K]
  exact cubic_rem_lip_bound μ₀ g20 g11 g02 g30 g21 g12 g03 h20 h11 h02 h30 h12 h03 d₁
    hnorm_μ0 rem₀ hrem0 hrem_eq

private lemma cmmap2_symm_expand {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E [×2]→L[ℝ] G) (hB : ∀ u v, B ![u, v] = B ![v, u]) (u₁ u₂ : E) (x y : ℝ) :
    B ![x • u₁ + y • u₂, x • u₁ + y • u₂] =
      (x ^ 2) • B ![u₁, u₁] + (2 * x * y) • B ![u₁, u₂] + (y ^ 2) • B ![u₂, u₂] := by
  have u0 : ∀ p q z : E, Function.update ![p, q] 0 z = ![z, q] := fun _ _ _ ↦ by
    ext i; fin_cases i <;> rfl
  have u1 : ∀ p q z : E, Function.update ![p, q] 1 z = ![p, z] := fun _ _ _ ↦ by
    ext i; fin_cases i <;> rfl
  have add0 : ∀ a b c, B ![a + b, c] = B ![a, c] + B ![b, c] := fun a b c ↦ by
    simpa [u0] using B.map_update_add ![a, c] 0 a b
  have add1 : ∀ a b c, B ![a, b + c] = B ![a, b] + B ![a, c] := fun a b c ↦ by
    simpa [u1] using B.map_update_add ![a, b] 1 b c
  have smul0 : ∀ r a b, B ![r • a, b] = r • B ![a, b] := fun r a b ↦ by
    simpa [u0] using B.map_update_smul ![a, b] 0 r a
  have smul1 : ∀ r a b, B ![a, r • b] = r • B ![a, b] := fun r a b ↦ by
    simpa [u1] using B.map_update_smul ![a, b] 1 r b
  rw [add0, add1, add1]
  simp only [smul0, smul1, hB u₂ u₁]
  module

private lemma cmmap3_symm_expand {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E [×3]→L[ℝ] G)
    (hT01 : ∀ u v w, T ![u, v, w] = T ![v, u, w])
    (hT12 : ∀ u v w, T ![u, v, w] = T ![u, w, v]) (u₁ u₂ : E) (x y : ℝ) :
    let v := x • u₁ + y • u₂
    T ![v, v, v] =
      (x ^ 3) • T ![u₁, u₁, u₁] + (3 * x ^ 2 * y) • T ![u₁, u₁, u₂] +
      (3 * x * y ^ 2) • T ![u₁, u₂, u₂] + (y ^ 3) • T ![u₂, u₂, u₂] := by
  have u0 : ∀ p q r z : E, Function.update ![p, q, r] 0 z = ![z, q, r] := fun _ _ _ _ ↦ by
    ext i; fin_cases i <;> rfl
  have u1 : ∀ p q r z : E, Function.update ![p, q, r] 1 z = ![p, z, r] := fun _ _ _ _ ↦ by
    ext i; fin_cases i <;> rfl
  have u2 : ∀ p q r z : E, Function.update ![p, q, r] 2 z = ![p, q, z] := fun _ _ _ _ ↦ by
    ext i; fin_cases i <;> rfl
  have add0 : ∀ a b c d, T ![a + b, c, d] = T ![a, c, d] + T ![b, c, d] := fun a b c d ↦ by
    simpa [u0] using T.map_update_add ![a, c, d] 0 a b
  have add1 : ∀ a b c d, T ![a, b + c, d] = T ![a, b, d] + T ![a, c, d] := fun a b c d ↦ by
    simpa [u1] using T.map_update_add ![a, b, d] 1 b c
  have add2 : ∀ a b c d, T ![a, b, c + d] = T ![a, b, c] + T ![a, b, d] := fun a b c d ↦ by
    simpa [u2] using T.map_update_add ![a, b, c] 2 c d
  have smul0 : ∀ r a b c, T ![r • a, b, c] = r • T ![a, b, c] := fun r a b c ↦ by
    simpa [u0] using T.map_update_smul ![a, b, c] 0 r a
  have smul1 : ∀ r a b c, T ![a, r • b, c] = r • T ![a, b, c] := fun r a b c ↦ by
    simpa [u1] using T.map_update_smul ![a, b, c] 1 r b
  have smul2 : ∀ r a b c, T ![a, b, r • c] = r • T ![a, b, c] := fun r a b c ↦ by
    simpa [u2] using T.map_update_smul ![a, b, c] 2 r c
  intro v; dsimp only [v]
  rw [add0, add1, add1, add2, add2, add2, add2]
  simp only [smul0, smul1, smul2]
  have h121 : T ![u₁, u₂, u₁] = T ![u₁, u₁, u₂] := hT12 u₁ u₂ u₁
  have h211 : T ![u₂, u₁, u₁] = T ![u₁, u₁, u₂] := by rw [hT01 u₂ u₁ u₁, hT12 u₁ u₂ u₁]
  have h212 : T ![u₂, u₁, u₂] = T ![u₁, u₂, u₂] := hT01 u₂ u₁ u₂
  have h221 : T ![u₂, u₂, u₁] = T ![u₁, u₂, u₂] := by rw [hT12 u₂ u₂ u₁, hT01 u₂ u₁ u₂]
  rw [h121, h211, h212, h221]
  module

/-- Matches the degree-2 and degree-3 Taylor polynomials of a `C^5` planar map `F0` at `(0, 0)`
with `deg2Poly g20 g11 g02` and `deg3Poly g30 g21 g12 g03` under `ℂ ≃ ℝ × ℝ`, and proves
`O(s³)` Lipschitz and `O(‖z‖⁴)` pointwise bounds on the fourth-order Taylor remainder over
`closedBall 0 (r_y / 2)`. -/
theorem planar_cubic_taylor_remainder
    {F0 : ℝ × ℝ → ℝ × ℝ} {α₀ β₀ r_x r_y : ℝ}
    (hr_x : 0 < r_x) (hr_y : 0 < r_y) (hr_yx : r_y ≤ r_x / 2)
    (hF0_smooth : ContDiffOn ℝ 5 F0 (Metric.ball ((0, 0) : ℝ × ℝ) r_x))
    (hF0_fix : F0 (0, 0) = (0, 0))
    (hrot : ∀ v : ℝ × ℝ, fderiv ℝ F0 (0, 0) v = (α₀ * v.1 - β₀ * v.2, β₀ * v.1 + α₀ * v.2)) :
    let μ₀ : ℂ := ⟨α₀, β₀⟩
    let d2 := iteratedFDeriv ℝ 2 F0 (0, 0)
    let d3 := iteratedFDeriv ℝ 3 F0 (0, 0)
    let fXX : ℝ := (d2 ![(1, 0), (1, 0)]).1
    let fXY : ℝ := (d2 ![(1, 0), (0, 1)]).1
    let fYY : ℝ := (d2 ![(0, 1), (0, 1)]).1
    let gXX : ℝ := (d2 ![(1, 0), (1, 0)]).2
    let gXY : ℝ := (d2 ![(1, 0), (0, 1)]).2
    let gYY : ℝ := (d2 ![(0, 1), (0, 1)]).2
    let fXXX : ℝ := (d3 ![(1, 0), (1, 0), (1, 0)]).1
    let fXXY : ℝ := (d3 ![(1, 0), (1, 0), (0, 1)]).1
    let fXYY : ℝ := (d3 ![(1, 0), (0, 1), (0, 1)]).1
    let fYYY : ℝ := (d3 ![(0, 1), (0, 1), (0, 1)]).1
    let gXXX : ℝ := (d3 ![(1, 0), (1, 0), (1, 0)]).2
    let gXXY : ℝ := (d3 ![(1, 0), (1, 0), (0, 1)]).2
    let gXYY : ℝ := (d3 ![(1, 0), (0, 1), (0, 1)]).2
    let gYYY : ℝ := (d3 ![(0, 1), (0, 1), (0, 1)]).2
    let g20 : ℂ := (((fXX - fYY + 2 * gXY) / 8 : ℝ) : ℂ) +
      Complex.I * (((gXX - gYY - 2 * fXY) / 8 : ℝ) : ℂ)
    let g11 : ℂ := (((fXX + fYY) / 4 : ℝ) : ℂ) +
      Complex.I * (((gXX + gYY) / 4 : ℝ) : ℂ)
    let g02 : ℂ := (((fXX - fYY - 2 * gXY) / 8 : ℝ) : ℂ) +
      Complex.I * (((gXX - gYY + 2 * fXY) / 8 : ℝ) : ℂ)
    let g30 : ℂ := (((fXXX - 3 * fXYY + 3 * gXXY - gYYY) / 48 : ℝ) : ℂ) +
      Complex.I * (((gXXX - 3 * gXYY - 3 * fXXY + fYYY) / 48 : ℝ) : ℂ)
    let g21 : ℂ := (((fXXX + fXYY + gXXY + gYYY) / 16 : ℝ) : ℂ) +
      Complex.I * (((gXXX + gXYY - fXXY - fYYY) / 16 : ℝ) : ℂ)
    let g12 : ℂ := (((fXXX + fXYY - gXXY - gYYY) / 16 : ℝ) : ℂ) +
      Complex.I * (((gXXX + gXYY + fXXY + fYYY) / 16 : ℝ) : ℂ)
    let g03 : ℂ := (((fXXX - 3 * fXYY - 3 * gXXY + gYYY) / 48 : ℝ) : ℂ) +
      Complex.I * (((gXXX - 3 * gXYY + 3 * fXXY - fYYY) / 48 : ℝ) : ℂ)
    let f0 : ℂ → ℂ := fun z ↦ Complex.equivRealProdCLM.symm (F0 (Complex.equivRealProdCLM z))
    let R4 : ℂ → ℂ := fun z ↦
      f0 z - (μ₀ * z + deg2Poly g20 g11 g02 z + deg3Poly g30 g21 g12 g03 z)
    ∃ M4 ≥ (0 : ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) (r_y / 2), ∀ z₁ ∈ Metric.closedBall (0 : ℂ) s,
        ∀ z₂ ∈ Metric.closedBall (0 : ℂ) s, ‖R4 z₁ - R4 z₂‖ ≤ M4 * s ^ 3 * ‖z₁ - z₂‖) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) (r_y / 2), ‖R4 z‖ ≤ M4 * ‖z‖ ^ 4) := by
  intro μ₀ d2 d3 fXX fXY fYY gXX gXY gYY fXXX fXXY fXYY fYYY gXXX gXXY gXYY gYYY
    g20 g11 g02 g30 g21 g12 g03 f0 R4
  let ι := Complex.equivRealProdCLM
  have hmaps : Set.MapsTo ι (Metric.ball (0 : ℂ) r_y) (Metric.ball ((0, 0) : ℝ × ℝ) r_x) := by
    intro z hz
    have hzr : ‖z‖ < r_y := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hiz : ‖ι z‖ < r_x := (norm_equivRealProdCLM_le z).trans_lt (hzr.trans_le (by linarith))
    rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, Metric.mem_ball, dist_zero_right]
    exact hiz
  have hf0_c5 : ContDiffOn ℝ 5 f0 (Metric.ball (0 : ℂ) r_y) :=
    (ι.symm : (ℝ × ℝ) →L[ℝ] ℂ).contDiff.contDiffOn.comp
      (hF0_smooth.comp (ι : ℂ →L[ℝ] ℝ × ℝ).contDiff.contDiffOn hmaps) (Set.mapsTo_univ _ _)
  have hf0_at5 : ContDiffAt ℝ 5 f0 0 :=
    hf0_c5.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_y))
  have hf0_at3 : ContDiffAt ℝ 3 f0 0 := hf0_at5.of_le (by norm_num)
  have hF0_at5 : ContDiffAt ℝ 5 F0 (0, 0) :=
    hF0_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_x))
  have hF0_at2 : ContDiffAt ℝ 2 F0 (0, 0) := hF0_at5.of_le (by norm_num)
  have hd2_symm : ∀ u v : ℝ × ℝ, d2 ![u, v] = d2 ![v, u] := fun u v ↦
    (hF0_at2.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons
  have hd3_symm :=
    iteratedFDeriv_three_symm (hF0_at5.of_le (by norm_num) : ContDiffAt ℝ 3 F0 (0, 0))
  have hf0_d1 : fderiv ℝ f0 0 = ContinuousLinearMap.mul ℝ ℂ μ₀ := by
    have hdiff : DifferentiableAt ℝ F0 (0, 0) := hF0_at5.differentiableAt (by norm_num)
    have hcomp : HasFDerivAt f0
        (((ι.symm : (ℝ × ℝ) →L[ℝ] ℂ).comp (fderiv ℝ F0 (0, 0))).comp (ι : ℂ →L[ℝ] ℝ × ℝ)) 0 :=
      (ι.symm : (ℝ × ℝ) →L[ℝ] ℂ).hasFDerivAt.comp 0
        ((show HasFDerivAt F0 (fderiv ℝ F0 (0, 0)) (ι 0) from hdiff.hasFDerivAt).comp 0
          (ι : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt)
    rw [hcomp.fderiv]
    ext z
    apply Complex.ext <;>
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.mul_apply', ι, Complex.equivRealProdCLM_apply] <;>
      rw [hrot (z.re, z.im)] <;>
      simp only [Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im,
        Complex.mul_re, Complex.mul_im, μ₀]; ring
  have hf0_k : ∀ (k : ℕ) (m : Fin k → ℂ),
      iteratedFDeriv ℝ k f0 0 m = ι.symm (iteratedFDeriv ℝ k F0 (0, 0) (fun i ↦ ι (m i))) := by
    intro k m
    have hcomp : f0 = (⇑(ι.symm : (ℝ × ℝ) ≃L[ℝ] ℂ)) ∘ (F0 ∘ (⇑ι)) := rfl
    rw [hcomp, ContinuousLinearEquiv.iteratedFDeriv_comp_left ι.symm,
      ContinuousLinearEquiv.iteratedFDeriv_comp_right ι F0 0 k]
    rfl
  have hQ_match : ∀ z : ℂ,
      (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 f0 0 ![z, z] = deg2Poly g20 g11 g02 z := by
    intro z
    rw [hf0_k 2 ![z, z], show (fun i : Fin 2 ↦ ι (![z, z] i)) = ![ι z, ι z] by
      funext i; fin_cases i <;> rfl]
    have hιz : ι z = z.re • ((1, 0) : ℝ × ℝ) + z.im • ((0, 1) : ℝ × ℝ) := by ext <;> simp [ι]
    rw [hιz]
    change (1 / 2 : ℝ) • ι.symm (d2 ![z.re • (1, 0) + z.im • (0, 1),
      z.re • (1, 0) + z.im • (0, 1)]) = deg2Poly g20 g11 g02 z
    rw [cmmap2_symm_expand d2 hd2_symm (1, 0) (0, 1) z.re z.im,
      map_add, map_add, map_smul, map_smul, map_smul, smul_add, smul_add]
    simp only [Complex.real_smul]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, sub_zero, mul_zero, one_mul, add_zero, deg2Poly_def,
        Complex.conj_re, Complex.conj_im, pow_succ, pow_zero, ι,
        Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im,
        g20, g11, g02] <;>
      dsimp [fXX, fXY, fYY, gXX, gXY, gYY] <;> ring
  have hK_match : ∀ z : ℂ,
      (1 / 6 : ℝ) • iteratedFDeriv ℝ 3 f0 0 ![z, z, z] = deg3Poly g30 g21 g12 g03 z := by
    intro z
    rw [hf0_k 3 ![z, z, z], show (fun i : Fin 3 ↦ ι (![z, z, z] i)) = ![ι z, ι z, ι z] by
      funext i; fin_cases i <;> rfl]
    have hιz : ι z = z.re • ((1, 0) : ℝ × ℝ) + z.im • ((0, 1) : ℝ × ℝ) := by ext <;> simp [ι]
    rw [hιz]
    change (1 / 6 : ℝ) • ι.symm (d3 ![z.re • (1, 0) + z.im • (0, 1),
      z.re • (1, 0) + z.im • (0, 1), z.re • (1, 0) + z.im • (0, 1)]) =
      deg3Poly g30 g21 g12 g03 z
    rw [cmmap3_symm_expand d3 (fun u v w ↦ (hd3_symm u v w).1)
        (fun u v w ↦ (hd3_symm u v w).2.1) (1, 0) (0, 1) z.re z.im,
      map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      smul_add, smul_add, smul_add]
    simp only [Complex.real_smul]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, sub_zero, mul_zero, one_mul, add_zero, deg3Poly_def,
        Complex.conj_re, Complex.conj_im, pow_succ, pow_zero, ι,
        Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im,
        g30, g21, g12, g03] <;>
      dsimp [fXXX, fXXY, fXYY, fYYY, gXXX, gXXY, gXYY, gYYY] <;> ring
  let P_tay : ℂ → ℂ := fun z ↦
    fderiv ℝ f0 0 z + (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 f0 0 ![z, z] +
      (1 / 6 : ℝ) • iteratedFDeriv ℝ 3 f0 0 ![z, z, z]
  have hP_eq : ∀ z : ℂ, P_tay z = μ₀ * z + deg2Poly g20 g11 g02 z + deg3Poly g30 g21 g12 g03 z :=
    fun z ↦ by
      dsimp only [P_tay]; rw [hf0_d1, ContinuousLinearMap.mul_apply', hQ_match z, hK_match z]
  have hR4_eq : R4 = f0 - P_tay := by ext z; simp only [R4, Pi.sub_apply, hP_eq z]
  have hf0_2s : ∀ u v : ℂ,
      iteratedFDeriv ℝ 2 f0 0 ![u, v] = iteratedFDeriv ℝ 2 f0 0 ![v, u] := fun u v ↦
    (hf0_at3.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons
  have hf0_3s := iteratedFDeriv_three_symm hf0_at3
  obtain ⟨hP_cinf, hP0, hP1, hP2, hP3⟩ := iteratedFDeriv_cubic_taylor
    (fderiv ℝ f0 0) (iteratedFDeriv ℝ 2 f0 0) (iteratedFDeriv ℝ 3 f0 0)
    hf0_2s (fun u v w ↦ (hf0_3s u v w).1) (fun u v w ↦ (hf0_3s u v w).2.1)
  have hR4_c4 : ContDiffOn ℝ 4 R4 (Metric.ball (0 : ℂ) r_y) := by
    rw [hR4_eq]; exact (hf0_c5.of_le (by norm_num)).sub (hP_cinf.contDiffOn.of_le le_top)
  have hR4_0 : R4 0 = 0 := by
    have hf00 : f0 0 = 0 := by
      dsimp only [f0]; rw [show ι 0 = (0, 0) from rfl, hF0_fix]; exact map_zero ι.symm
    rw [hR4_eq, Pi.sub_apply, hf00]
    have hP0' : P_tay 0 = 0 := hP0
    rw [hP0', sub_zero]
  have hR4_1 : iteratedFDeriv ℝ 1 R4 0 = 0 := by
    rw [hR4_eq, iteratedFDeriv_sub_apply (hf0_at5.of_le (by norm_num))
      (hP_cinf.contDiffAt.of_le le_top), hP1]
    have h1 : iteratedFDeriv ℝ 1 f0 0 =
        (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm (fderiv ℝ f0 0) := by
      ext m; rw [iteratedFDeriv_one_apply]; rfl
    rw [h1, sub_self]
  have hR4_2 : iteratedFDeriv ℝ 2 R4 0 = 0 := by
    rw [hR4_eq, iteratedFDeriv_sub_apply (hf0_at5.of_le (by norm_num))
      (hP_cinf.contDiffAt.of_le le_top), hP2, sub_self]
  have hR4_3 : iteratedFDeriv ℝ 3 R4 0 = 0 := by
    rw [hR4_eq, iteratedFDeriv_sub_apply (hf0_at5.of_le (by norm_num))
      (hP_cinf.contDiffAt.of_le le_top), hP3, sub_self]
  obtain ⟨M4, hM4_nn, hM4_bd⟩ := hR4_c4.exists_nonneg_bound_iteratedFDeriv_of_isOpen
    Metric.isOpen_ball (isCompact_closedBall (0 : ℂ) (r_y / 2))
    (Metric.closedBall_subset_ball (by linarith))
  have hM4_4 : ∀ z ∈ Metric.closedBall (0 : ℂ) (r_y / 2), ‖iteratedFDeriv ℝ 4 R4 z‖ ≤ M4 :=
    fun z hz ↦ hM4_bd 4 le_rfl z hz
  obtain ⟨hlip, hpt⟩ := mvt_quartic_remainder (by positivity : 0 < r_y / 2)
    (by linarith : r_y / 2 < r_y) hR4_c4 hR4_0 hR4_1 hR4_2 hR4_3 hM4_4
  exact ⟨M4, hM4_nn, hlip, hpt⟩

end CubicNormalFormAndTaylor

end Dynamics
