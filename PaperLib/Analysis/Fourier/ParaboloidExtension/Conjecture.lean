/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.ParaboloidExtension.Scaling
public import Mathlib.Analysis.Fourier.LpSpace

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Stein's Paraboloid Fourier Extension Conjecture, Interpolation, and Knapp Necessity

This module formalizes Stein's Fourier extension (restriction) conjecture for the paraboloid
in Euclidean spacetime `WithLp 2 (ℝ × E)` (ambient dimension `d = n + 1`, where
`n = finrank ℝ E ≥ 1`).

We define:
* `MeasureTheory.IsParaboloidKnappPair n p q`: Stein's necessary Knapp exponent conditions
  `1 ≤ n`, `1 ≤ p`, `1 ≤ q`, `q⁻¹ < n / (2 * (n + 1))`, and `(n + 2) * q⁻¹ ≤ n * (1 - p⁻¹)`,
  corresponding to `q > 2 d / (d - 1)` and `1 / p + ((d + 1) / (d - 1)) / q ≤ 1` in ambient
  dimension `d = n + 1`;
* `MeasureTheory.paraboloidKnappArc n`: the Knapp criticality arc
  `1 / p + ((n + 2) / n) / q = 1` with `2 ≤ p < 2 (n + 1) / n`;
* `MeasureTheory.HasParaboloidFourierExtension E U p q`: the `L^p(U) → L^q(ℝ × E)` extension
  estimate `eLpNorm (paraboloidExtOn U g) q volume ≤ C * eLpNorm g p (volume.restrict U)`;
* `MeasureTheory.ParaboloidFourierExtensionConjectureFor E` and
  `MeasureTheory.ParaboloidFourierExtensionConjecture`.

Alongside the conjecture predicates, we prove unconditional theorems:
* the `(1, ∞)` endpoint `MeasureTheory.hasParaboloidFourierExtension_one_top`;
* Riesz–Thorin convexity from `(1, ∞)` with explicit constant `M₁ ^ θ`
  (`MeasureTheory.eLpNorm_paraboloidExtOn_le_rpow_of_interp_one_top`,
  `MeasureTheory.hasParaboloidFourierExtension_interp_one_top`);
* the conditional `L²` Fourier-extension consequence
  `MeasureTheory.eLpNorm_paraboloidExt_fourier_le_of_hasParaboloidFourierExtension`;
* unconditional **Knapp cap scaling necessity** on the unit ball `Metric.ball (0 : E) 1`
  (`MeasureTheory.knapp_ineq_of_hasParaboloidFourierExtension_ball`), together with concrete
  `[Nontrivial E]` negative witnesses (`p = 2, q = 2`) refuting uncritical exponents.

## Main declarations

* `MeasureTheory.IsParaboloidKnappPair`: Stein's Knapp exponent condition in `ℝ≥0∞`.
* `MeasureTheory.paraboloidKnappArc`: the Knapp criticality arc `A_Knapp`.
* `MeasureTheory.HasParaboloidFourierExtension`: object-wise `L^p(U) → L^q(ℝ × E)` extension
  bound.
* `MeasureTheory.ParaboloidFourierExtensionConjectureFor`,
  `MeasureTheory.ParaboloidFourierExtensionConjecture`: canonical open conjecture predicates.
* `MeasureTheory.hasParaboloidFourierExtension_one_top`: unconditional `(1, ∞)` endpoint.
* `MeasureTheory.eLpNorm_paraboloidExtOn_le_rpow_of_interp_one_top`,
  `MeasureTheory.hasParaboloidFourierExtension_interp_one_top`: quantitative (`M₁ ^ θ`) and
  existential Riesz–Thorin interpolation with `(1, ∞)` on bounded measurable sets `U`.
* `MeasureTheory.eLpNorm_paraboloidExt_fourier_le_of_hasParaboloidFourierExtension`: conditional
  `L²` Fourier bound.
* `MeasureTheory.knapp_ineq_of_hasParaboloidFourierExtension_ball`: unconditional Knapp scaling
  necessity on `Metric.ball (0 : E) 1`.
* `MeasureTheory.not_hasParaboloidFourierExtension_ball_two_two`: `[Nontrivial E]` sharpness
  counterexample.
-/

public section

noncomputable section

open MeasureTheory Module Filter Topology
open scoped ENNReal NNReal FourierTransform InnerProductSpace Real Pointwise

namespace MeasureTheory

/-! ### Stein's Knapp exponent range and Knapp arc -/

section KnappExponents

/-- **Stein's Knapp exponent condition** for the paraboloid Fourier extension operator in spatial
dimension `n ≥ 1` (ambient spacetime dimension `d = n + 1`):
* `1 ≤ n`, `1 ≤ p`, `1 ≤ q`;
* `q⁻¹ < n / (2 * (n + 1))`, i.e. `q > 2d / (d - 1)`;
* `(n + 2) * q⁻¹ ≤ n * (1 - p⁻¹)`, i.e. `1 / p + ((d + 1) / (d - 1)) / q ≤ 1`. -/
def IsParaboloidKnappPair (n : ℕ) (p q : ℝ≥0∞) : Prop :=
  1 ≤ n ∧ 1 ≤ p ∧ 1 ≤ q ∧ q⁻¹ < (n : ℝ≥0∞) / (2 * (n + 1)) ∧
    ((n + 2 : ℕ) : ℝ≥0∞) * q⁻¹ ≤ (n : ℝ≥0∞) * (1 - p⁻¹)

theorem isParaboloidKnappPair_def (n : ℕ) (p q : ℝ≥0∞) :
    IsParaboloidKnappPair n p q ↔
      1 ≤ n ∧ 1 ≤ p ∧ 1 ≤ q ∧ q⁻¹ < (n : ℝ≥0∞) / (2 * (n + 1)) ∧
        ((n + 2 : ℕ) : ℝ≥0∞) * q⁻¹ ≤ (n : ℝ≥0∞) * (1 - p⁻¹) :=
  Iff.rfl

theorem isParaboloidKnappPair_iff (n : ℕ) (p q : ℝ≥0∞) :
    IsParaboloidKnappPair n p q ↔
      1 ≤ n ∧ 1 ≤ p ∧ 1 ≤ q ∧ q⁻¹ < (n : ℝ≥0∞) / (2 * (n + 1)) ∧
        ((n + 2 : ℕ) : ℝ≥0∞) * q⁻¹ ≤ (n : ℝ≥0∞) * (1 - p⁻¹) :=
  Iff.rfl

/-- Real-exponent characterization of `IsParaboloidKnappPair` for finite `p, q ∈ ℝ`. -/
theorem isParaboloidKnappPair_ofReal_iff {n : ℕ} (hn : 1 ≤ n) {p q : ℝ} (hp : 1 ≤ p) :
    IsParaboloidKnappPair n (ENNReal.ofReal p) (ENNReal.ofReal q) ↔
      2 * ((n : ℝ) + 1) / n < q ∧
        1 / p + (((n : ℝ) + 2) / n) * (1 / q) ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpinv : (ENNReal.ofReal p)⁻¹ = ENNReal.ofReal p⁻¹ := (ENNReal.ofReal_inv_of_pos hp0).symm
  have h1sub : (1 : ℝ≥0∞) - (ENNReal.ofReal p)⁻¹ = ENNReal.ofReal (1 - p⁻¹) := by
    rw [hpinv, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (inv_nonneg.2 hp0.le)]
  have hrhs : (n : ℝ≥0∞) / (2 * (n + 1)) =
      ENNReal.ofReal ((n : ℝ) / (2 * ((n : ℝ) + 1))) := by
    have hden : 2 * ((n : ℝ≥0∞) + 1) = ENNReal.ofReal (2 * ((n : ℝ) + 1)) := by
      rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_add hn0.le zero_le_one, ← ENNReal.ofReal_mul zero_le_two]
    have hnum : (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast n).symm
    rw [hden]
    rw [hnum, ← ENNReal.ofReal_div_of_pos (by positivity)]
  constructor
  · rintro ⟨_, _, h1q, hqlt, hknapp⟩
    have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.1 h1q
    have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
    have hqinv : (ENNReal.ofReal q)⁻¹ = ENNReal.ofReal q⁻¹ := (ENNReal.ofReal_inv_of_pos hq0).symm
    rw [hqinv, hrhs, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hqlt
    have hqgt : 2 * ((n : ℝ) + 1) / n < q := by
      rw [div_lt_iff₀ hn0]
      have hmul := mul_lt_mul_of_pos_right hqlt
        (mul_pos hq0 (by positivity : 0 < 2 * ((n : ℝ) + 1)))
      have hcancel1 : q⁻¹ * (q * (2 * ((n : ℝ) + 1))) = 2 * ((n : ℝ) + 1) := by field_simp
      have hcancel2 : (n : ℝ) / (2 * ((n : ℝ) + 1)) * (q * (2 * ((n : ℝ) + 1))) = q * n := by
        field_simp
      linarith
    refine ⟨hqgt, ?_⟩
    rw [hqinv, h1sub, ← ENNReal.ofReal_natCast (n + 2), ← ENNReal.ofReal_natCast n,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (by positivity) (sub_nonneg.2 (inv_le_one_of_one_le₀ hp)))] at hknapp
    have hknapp' : ((n : ℝ) + 2) * q⁻¹ ≤ (n : ℝ) * (1 - p⁻¹) := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using hknapp
    have hdiv := div_le_div_of_nonneg_right hknapp' hn0.le
    rw [mul_div_cancel_left₀ _ hn0.ne'] at hdiv
    linarith [show 1 / p = p⁻¹ from one_div p, show 1 / q = q⁻¹ from one_div q,
      show (((n : ℝ) + 2) / n) * (1 / q) = ((n : ℝ) + 2) * q⁻¹ / n by ring]
  · rintro ⟨hqgt, hknapp⟩
    have hq1 : 1 ≤ q := by
      have h2 : (1 : ℝ) ≤ 2 * ((n : ℝ) + 1) / n := by
        rw [le_div_iff₀ hn0]
        linarith
      exact le_trans h2 hqgt.le
    have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
    have h1q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq1
    have hqinv : (ENNReal.ofReal q)⁻¹ = ENNReal.ofReal q⁻¹ := (ENNReal.ofReal_inv_of_pos hq0).symm
    refine ⟨hn, h1p, h1q, ?_, ?_⟩
    · rw [hqinv, hrhs, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      rw [div_lt_iff₀ hn0] at hqgt
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))]
      have hmul := mul_lt_mul_of_pos_right hqgt (inv_pos.2 hq0)
      have h1 : q⁻¹ * (2 * ((n : ℝ) + 1)) = 2 * ((n : ℝ) + 1) * q⁻¹ := by ring
      have h2 : q * n * q⁻¹ = n := by field_simp
      linarith
    · rw [hqinv, h1sub, ← ENNReal.ofReal_natCast (n + 2), ← ENNReal.ofReal_natCast n,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg (by positivity) (sub_nonneg.2 (inv_le_one_of_one_le₀ hp)))]
      have h1 : (((n : ℝ) + 2) / n) * (1 / q) ≤ 1 - p⁻¹ := by
        linarith [show 1 / p = p⁻¹ from one_div p]
      have h2 := mul_le_mul_of_nonneg_left h1 hn0.le
      have h3 : (n : ℝ) * (((n : ℝ) + 2) / n * (1 / q)) = ((n : ℝ) + 2) * q⁻¹ := by
        field_simp
      rw [h3] at h2
      simpa [Nat.cast_add, Nat.cast_ofNat] using h2

/-- Diagonal `(p, p)` Knapp characterization: `IsParaboloidKnappPair n p p` holds iff
`2 (n + 1) / n < p` (and `1 ≤ n`). -/
theorem isParaboloidKnappPair_self_iff {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0∞) :
    IsParaboloidKnappPair n p p ↔ 2 * ((n : ℝ≥0∞) + 1) / n < p := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hn_top : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  have h2n : (2 * ((n : ℝ≥0∞) + 1)) ≠ 0 := by positivity
  have h2n_top : (2 * ((n : ℝ≥0∞) + 1)) ≠ ∞ := by finiteness
  have h1le : (1 : ℝ≥0∞) ≤ 2 * ((n : ℝ≥0∞) + 1) / n := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl hn_top), one_mul]
    calc (n : ℝ≥0∞) ≤ (n : ℝ≥0∞) + 1 := le_self_add
      _ ≤ 2 * ((n : ℝ≥0∞) + 1) := le_mul_of_one_le_left (by simp) one_le_two
  have hinv_iff : p⁻¹ < (n : ℝ≥0∞) / (2 * (n + 1)) ↔ 2 * ((n : ℝ≥0∞) + 1) / n < p := by
    rw [← ENNReal.inv_lt_inv, ENNReal.inv_div (Or.inl h2n_top) (Or.inl h2n), inv_inv]
  constructor
  · rintro ⟨_, _, _, hlt, _⟩
    exact hinv_iff.1 hlt
  · intro hp
    have h1p : 1 ≤ p := h1le.trans hp.le
    refine ⟨hn, h1p, h1p, hinv_iff.2 hp, ?_⟩
    have hlt : p⁻¹ < (n : ℝ≥0∞) / (2 * (n + 1)) := hinv_iff.2 hp
    have h2 : (2 * ((n : ℝ≥0∞) + 1)) * p⁻¹ ≤ n := by
      have hlt' := (ENNReal.lt_div_iff_mul_lt (Or.inl h2n) (Or.inl h2n_top)).1 hlt
      rw [mul_comm] at hlt'
      exact hlt'.le
    have hcast : ((n + 2 : ℕ) : ℝ≥0∞) = 2 * ((n : ℝ≥0∞) + 1) - (n : ℝ≥0∞) := by
      refine ENNReal.eq_sub_of_add_eq hn_top ?_
      push_cast
      ring
    have hp_inv_top : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le h1p).ne'
    calc ((n + 2 : ℕ) : ℝ≥0∞) * p⁻¹
        = (2 * ((n : ℝ≥0∞) + 1) - (n : ℝ≥0∞)) * p⁻¹ := by rw [hcast]
      _ = 2 * ((n : ℝ≥0∞) + 1) * p⁻¹ - (n : ℝ≥0∞) * p⁻¹ :=
          ENNReal.sub_mul (fun _ _ ↦ hp_inv_top)
      _ ≤ n - (n : ℝ≥0∞) * p⁻¹ := tsub_le_tsub_right h2 _
      _ = (n : ℝ≥0∞) * (1 - p⁻¹) := by
          rw [ENNReal.mul_sub (fun _ _ ↦ hn_top), mul_one]

/-- Stein–Tomas `p = 2` exponent characterization: `IsParaboloidKnappPair n 2 q` holds iff
`1 ≤ n` and `2 (n + 2) / n ≤ q`. -/
theorem isParaboloidKnappPair_two_left_iff {n : ℕ} (hn : 1 ≤ n) (q : ℝ≥0∞) :
    IsParaboloidKnappPair n 2 q ↔ 2 * ((n + 2 : ℕ) : ℝ≥0∞) / n ≤ q := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hn_top : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  have h12 : (1 : ℝ≥0∞) ≤ 2 := one_le_two
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    rw [ENNReal.sub_eq_of_eq_add (by simp)]
    exact (ENNReal.inv_two_add_inv_two).symm
  have hknapp_iff :
      ((n + 2 : ℕ) : ℝ≥0∞) * q⁻¹ ≤ (n : ℝ≥0∞) * (1 - 2⁻¹) ↔
        2 * ((n + 2 : ℕ) : ℝ≥0∞) / n ≤ q := by
    rw [hsub]
    have hmul : ((n + 2 : ℕ) : ℝ≥0∞) * q⁻¹ ≤ (n : ℝ≥0∞) * 2⁻¹ ↔
        2 * ((n + 2 : ℕ) : ℝ≥0∞) ≤ n * q := by
      rcases eq_or_ne q ∞ with rfl | hqtop
      · simp [hn0]
      rcases eq_or_ne q 0 with rfl | hq0
      · simp only [ENNReal.inv_zero, mul_zero]
        constructor
        · intro h
          exfalso
          have hpos : (0 : ℝ≥0∞) < ((n + 2 : ℕ) : ℝ≥0∞) := by positivity
          rw [ENNReal.mul_top hpos.ne'] at h
          have hlt : (n : ℝ≥0∞) * 2⁻¹ < ∞ := by finiteness
          exact hlt.not_ge h
        · intro h
          exfalso
          have hpos : (0 : ℝ≥0∞) < 2 * ((n + 2 : ℕ) : ℝ≥0∞) := by positivity
          exact not_le_of_gt hpos h
      · have hqmul : ((n + 2 : ℕ) : ℝ≥0∞) * q⁻¹ ≤ (n : ℝ≥0∞) * 2⁻¹ ↔
            q * (((n + 2 : ℕ) : ℝ≥0∞) * q⁻¹) ≤ q * ((n : ℝ≥0∞) * 2⁻¹) :=
          (ENNReal.mul_le_mul_iff_right hq0 hqtop).symm
        rw [hqmul, mul_left_comm q ((n + 2 : ℕ) : ℝ≥0∞) q⁻¹, ENNReal.mul_inv_cancel hq0 hqtop,
          mul_one]
        have h2mul : ((n + 2 : ℕ) : ℝ≥0∞) ≤ q * ((n : ℝ≥0∞) * 2⁻¹) ↔
            2 * ((n + 2 : ℕ) : ℝ≥0∞) ≤ 2 * (q * ((n : ℝ≥0∞) * 2⁻¹)) :=
          (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).symm
        rw [h2mul]
        have hrhs : 2 * (q * ((n : ℝ≥0∞) * 2⁻¹)) = n * q := by
          calc 2 * (q * ((n : ℝ≥0∞) * 2⁻¹))
              = (n * q) * (2 * 2⁻¹) := by ring
            _ = n * q := by rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
        rw [hrhs]
    rw [hmul, ENNReal.div_le_iff_le_mul (Or.inl hn0) (Or.inl hn_top), mul_comm q n]
  have hstrict : 2 * ((n + 2 : ℕ) : ℝ≥0∞) / n ≤ q →
      (1 ≤ q ∧ q⁻¹ < (n : ℝ≥0∞) / (2 * (n + 1))) := by
    intro hq
    have hge1 : (1 : ℝ≥0∞) ≤ 2 * ((n + 2 : ℕ) : ℝ≥0∞) / n := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl hn_top), one_mul]
      calc (n : ℝ≥0∞) ≤ n + 2 := le_self_add
        _ ≤ 2 * ((n + 2 : ℕ) : ℝ≥0∞) := by
          norm_cast
          omega
    refine ⟨hge1.trans hq, ?_⟩
    have hlt_base : 2 * ((n : ℝ≥0∞) + 1) / n < 2 * ((n + 2 : ℕ) : ℝ≥0∞) / n := by
      have hnum : 2 * ((n : ℝ≥0∞) + 1) < 2 * ((n + 2 : ℕ) : ℝ≥0∞) := by
        norm_cast
        omega
      rw [ENNReal.div_lt_iff (Or.inl hn0) (Or.inl hn_top),
        ENNReal.div_mul_cancel hn0 hn_top]
      exact hnum
    have hq_gt : 2 * ((n : ℝ≥0∞) + 1) / n < q := hlt_base.trans_le hq
    have hinv_eq : (2 * ((n : ℝ≥0∞) + 1) / n)⁻¹ = (n : ℝ≥0∞) / (2 * (n + 1)) :=
      ENNReal.inv_div (Or.inl hn_top) (Or.inl hn0)
    rw [← hinv_eq]
    exact ENNReal.inv_lt_inv.2 hq_gt
  constructor
  · rintro ⟨_, _, _, _, hknapp⟩
    exact hknapp_iff.1 hknapp
  · intro hq
    obtain ⟨h1q, hqlt⟩ := hstrict hq
    exact ⟨hn, h12, h1q, hqlt, hknapp_iff.2 hq⟩

/-- The trivial `(1, ∞)` endpoint satisfies `IsParaboloidKnappPair n 1 ∞` for all `n ≥ 1`. -/
theorem isParaboloidKnappPair_one_top {n : ℕ} (hn : 1 ≤ n) :
    IsParaboloidKnappPair n 1 ∞ := by
  refine ⟨hn, le_rfl, le_top, ?_, ?_⟩
  · simp only [ENNReal.inv_top]
    have hnpos : (0 : ℝ≥0∞) < n := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    exact ENNReal.div_pos hnpos.ne' (by finiteness)
  · simp

/-- **The Knapp criticality arc** `A_Knapp` in dimension `n ≥ 1`:
pairs `(p, q)` on the critical Knapp line `(n + 2) * q⁻¹ = n * (1 - p⁻¹)` with
`2 ≤ p < 2 (n + 1) / n`. -/
def paraboloidKnappArc (n : ℕ) : Set (ℝ≥0∞ × ℝ≥0∞) :=
  {pq | 2 ≤ pq.1 ∧ pq.1 < 2 * ((n : ℝ≥0∞) + 1) / n ∧
    ((n + 2 : ℕ) : ℝ≥0∞) * pq.2⁻¹ = (n : ℝ≥0∞) * (1 - pq.1⁻¹)}

theorem mem_paraboloidKnappArc_iff (n : ℕ) (p q : ℝ≥0∞) :
    (p, q) ∈ paraboloidKnappArc n ↔
      2 ≤ p ∧ p < 2 * ((n : ℝ≥0∞) + 1) / n ∧
        ((n + 2 : ℕ) : ℝ≥0∞) * q⁻¹ = (n : ℝ≥0∞) * (1 - p⁻¹) :=
  Iff.rfl

/-- Every pair on the Knapp criticality arc `paraboloidKnappArc n` satisfies
`IsParaboloidKnappPair n` for `1 ≤ n`. -/
theorem paraboloidKnappArc_subset_knappPair {n : ℕ} (hn : 1 ≤ n) :
    paraboloidKnappArc n ⊆ {pq | IsParaboloidKnappPair n pq.1 pq.2} := by
  rintro ⟨p, q⟩ ⟨hp2, hplt, heq⟩
  dsimp only at hp2 hplt heq
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hn_top : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  have hn2_top : ((n + 2 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top (n + 2)
  have h1p : 1 ≤ p := one_le_two.trans hp2
  have h2n : (2 * ((n : ℝ≥0∞) + 1)) ≠ 0 := by positivity
  have h2n_top : (2 * ((n : ℝ≥0∞) + 1)) ≠ ∞ := by finiteness
  have hp_inv_gt : (n : ℝ≥0∞) / (2 * (n + 1)) < p⁻¹ := by
    rw [← ENNReal.inv_lt_inv, ENNReal.inv_div (Or.inl h2n_top) (Or.inl h2n), inv_inv]
    exact hplt
  have hq_inv_lt : q⁻¹ < (n : ℝ≥0∞) / (2 * (n + 1)) := by
    have hmul_lt : ((n + 2 : ℕ) : ℝ≥0∞) * q⁻¹ <
        ((n + 2 : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞) / (2 * (n + 1))) := by
      rw [heq]
      have hsub_lt : 1 - p⁻¹ < ((n + 2 : ℕ) : ℝ≥0∞) / (2 * (n + 1)) := by
        have hadd : (n : ℝ≥0∞) / (2 * (n + 1)) + ((n + 2 : ℕ) : ℝ≥0∞) / (2 * (n + 1)) = 1 := by
          rw [← ENNReal.add_div, ← Nat.cast_add]
          have hnum : n + (n + 2) = 2 * (n + 1) := by omega
          rw [hnum]
          push_cast
          exact ENNReal.div_self h2n h2n_top
        have hp_inv_le_one : p⁻¹ ≤ 1 := ENNReal.inv_le_one.2 h1p
        have hsum_lt : (n : ℝ≥0∞) / (2 * (n + 1)) + (1 - p⁻¹) <
            (n : ℝ≥0∞) / (2 * (n + 1)) + ((n + 2 : ℕ) : ℝ≥0∞) / (2 * (n + 1)) := by
          rw [hadd]
          have hsub_ne_top : 1 - p⁻¹ ≠ ∞ := (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
          have hlt' := ENNReal.add_lt_add_right hsub_ne_top hp_inv_gt
          rwa [add_tsub_cancel_of_le hp_inv_le_one] at hlt'
        exact (ENNReal.add_lt_add_iff_left (ENNReal.div_lt_top hn_top h2n).ne).1 hsum_lt
      calc (n : ℝ≥0∞) * (1 - p⁻¹)
          < (n : ℝ≥0∞) * (((n + 2 : ℕ) : ℝ≥0∞) / (2 * (n + 1))) :=
            (ENNReal.mul_lt_mul_iff_right hn0 hn_top).2 hsub_lt
        _ = ((n + 2 : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞) / (2 * (n + 1))) := by
            rw [mul_div_assoc', mul_div_assoc', mul_comm (n : ℝ≥0∞)]
    exact (ENNReal.mul_lt_mul_iff_right (by positivity) hn2_top).1 hmul_lt
  have h1q : 1 ≤ q := by
    have hlt1 : q⁻¹ < 1 := by
      refine hq_inv_lt.trans_le ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl h2n) (Or.inl h2n_top), one_mul]
      calc (n : ℝ≥0∞) ≤ n + 1 := le_self_add
        _ ≤ 2 * ((n : ℝ≥0∞) + 1) := le_mul_of_one_le_left (by simp) one_le_two
    exact ENNReal.inv_le_one.1 hlt1.le
  exact ⟨hn, h1p, h1q, hq_inv_lt, heq.le⟩

end KnappExponents

/-! ### Paraboloid Fourier extension property and Stein's conjecture -/

section ConjectureDefs

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Object-wise paraboloid Fourier extension property** on `U ⊆ E` from `L^p(U)` to
`L^q(ℝ × E)`: there exists `C : ℝ≥0` such that every `g` integrable on `U` satisfies
`eLpNorm (paraboloidExtOn U g) q volume ≤ C * eLpNorm g p (volume.restrict U)`. -/
def HasParaboloidFourierExtension (U : Set E) (p q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ g : E → ℂ, IntegrableOn g U volume →
    eLpNorm (paraboloidExtOn U g) q volume ≤ (C : ℝ≥0∞) * eLpNorm g p (volume.restrict U)

theorem hasParaboloidFourierExtension_def (U : Set E) (p q : ℝ≥0∞) :
    HasParaboloidFourierExtension E U p q ↔
      ∃ C : ℝ≥0, ∀ g : E → ℂ, IntegrableOn g U volume →
        eLpNorm (paraboloidExtOn U g) q volume ≤ (C : ℝ≥0∞) * eLpNorm g p (volume.restrict U) :=
  Iff.rfl

/-- **Stein's Paraboloid Fourier Extension Conjecture on `E`** (`1 ≤ finrank ℝ E`):
every bounded measurable set `U ⊆ E` and every Knapp pair `(p, q)` satisfies
`HasParaboloidFourierExtension E U p q`. -/
def ParaboloidFourierExtensionConjectureFor : Prop :=
  1 ≤ finrank ℝ E →
    ∀ U : Set E, MeasurableSet U → Bornology.IsBounded U →
      ∀ p q : ℝ≥0∞, IsParaboloidKnappPair (finrank ℝ E) p q →
        HasParaboloidFourierExtension E U p q

theorem paraboloidFourierExtensionConjectureFor_def :
    ParaboloidFourierExtensionConjectureFor E ↔
      (1 ≤ finrank ℝ E →
        ∀ U : Set E, MeasurableSet U → Bornology.IsBounded U →
          ∀ p q : ℝ≥0∞, IsParaboloidKnappPair (finrank ℝ E) p q →
            HasParaboloidFourierExtension E U p q) :=
  Iff.rfl

/-- **Stein's Paraboloid Fourier Extension Conjecture** across all spatial dimensions `n ≥ 1`
(ambient spacetime dimension `d = n + 1 ≥ 2`). -/
def ParaboloidFourierExtensionConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ParaboloidFourierExtensionConjectureFor (EuclideanSpace ℝ (Fin n))

theorem paraboloidFourierExtensionConjecture_def :
    ParaboloidFourierExtensionConjecture ↔
      ∀ n : ℕ, 1 ≤ n → ParaboloidFourierExtensionConjectureFor (EuclideanSpace ℝ (Fin n)) :=
  Iff.rfl

/-- On a bounded measurable set `U` and for `1 ≤ p`, `HasParaboloidFourierExtension E U p q` is
equivalent to quantifying over all `g` with `MemLp g p (volume.restrict U)`. -/
theorem hasParaboloidFourierExtension_iff_memLp_of_isBounded {U : Set E} (hU : MeasurableSet U)
    (hUb : Bornology.IsBounded U) {p : ℝ≥0∞} (hp : 1 ≤ p) (q : ℝ≥0∞) :
    HasParaboloidFourierExtension E U p q ↔
      ∃ C : ℝ≥0, ∀ g : E → ℂ, MemLp g p (volume.restrict U) →
        eLpNorm (paraboloidExtOn U g) q volume ≤ (C : ℝ≥0∞) * eLpNorm g p (volume.restrict U) := by
  have hfin : volume U < ∞ := hUb.measure_lt_top
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hfin]⟩
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun g hg ↦ ?_⟩
    have hg1 : IntegrableOn g U volume := memLp_one_iff_integrable.1 (hg.mono_exponent hp)
    exact hC g hg1
  · rintro ⟨C, hC⟩
    rcases eq_or_ne q 0 with rfl | hq0
    · exact ⟨0, fun g hg1 ↦ by
        simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero]
        exact eLpNorm_exponent_zero (continuous_paraboloidExtOn hU hg1).aestronglyMeasurable⟩
    refine ⟨max C 1, fun g hg1 ↦ ?_⟩
    by_cases hgp : MemLp g p (volume.restrict U)
    · refine (hC g hgp).trans ?_
      gcongr
      exact_mod_cast le_max_left C 1
    · have htop : eLpNorm g p (volume.restrict U) = ∞ := by
        simpa [MemLp, hg1.aestronglyMeasurable] using hgp
      have hpos : ((max C 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (zero_lt_one.trans_le (le_max_right C 1)).ne'
      rw [htop, ENNReal.mul_top hpos]
      exact le_top

end ConjectureDefs

/-! ### Unconditional `(1, ∞)` endpoint, Riesz–Thorin interpolation, and `L²` bridge -/

section PositiveAndInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Unconditional `(1, ∞)` endpoint:** `HasParaboloidFourierExtension E U 1 ∞` holds for every
measurable set `U ⊆ E`, with constant `C = 1`. -/
theorem hasParaboloidFourierExtension_one_top {U : Set E} (hU : MeasurableSet U) :
    HasParaboloidFourierExtension E U 1 ∞ :=
  ⟨1, fun g hg ↦ by simpa using eLpNorm_paraboloidExtOn_top_le hU hg⟩

private theorem integrableOn_simpleFunc_of_measure_lt_top (U : Set E) (hUfin : volume U < ∞)
    (s : SimpleFunc E ℂ) : IntegrableOn s U volume := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hUfin]⟩
  exact memLp_one_iff_integrable.1 ((s.memLp_top (volume.restrict U)).mono_exponent le_top)

/-- On a finite-measure measurable set `U`, `paraboloidExtOn U` defines a `ℂ`-linear map from
`SimpleFunc E ℂ` to `(WithLp 2 (ℝ × E) →ₘ[volume] ℂ)`. -/
private def paraboloidExtOnSimpleLM (U : Set E) (hU : MeasurableSet U)
    (hUfin : volume U < ∞) :
    SimpleFunc E ℂ →ₗ[ℂ] (WithLp 2 (ℝ × E) →ₘ[volume] ℂ) where
  toFun s :=
    AEEqFun.mk (paraboloidExtOn U s)
      (continuous_paraboloidExtOn hU
        (integrableOn_simpleFunc_of_measure_lt_top U hUfin s)).aestronglyMeasurable
  map_add' s₁ s₂ := by
    apply AEEqFun.ext
    have hs₁ := integrableOn_simpleFunc_of_measure_lt_top U hUfin s₁
    have hs₂ := integrableOn_simpleFunc_of_measure_lt_top U hUfin s₂
    have hs12 : (⇑(s₁ + s₂) : E → ℂ) = ⇑s₁ + ⇑s₂ := rfl
    filter_upwards [AEEqFun.coeFn_mk (paraboloidExtOn U ⇑(s₁ + s₂)) _,
      AEEqFun.coeFn_add
        (AEEqFun.mk (paraboloidExtOn U s₁)
          (continuous_paraboloidExtOn hU hs₁).aestronglyMeasurable)
        (AEEqFun.mk (paraboloidExtOn U s₂)
          (continuous_paraboloidExtOn hU hs₂).aestronglyMeasurable),
      AEEqFun.coeFn_mk (paraboloidExtOn U ⇑s₁) _,
      AEEqFun.coeFn_mk (paraboloidExtOn U ⇑s₂) _] with p h1 h2 h3 h4
    change _ = _ at h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, hs12]
    exact paraboloidExtOn_add hU hs₁ hs₂ p
  map_smul' c s := by
    apply AEEqFun.ext
    have hs := integrableOn_simpleFunc_of_measure_lt_top U hUfin s
    have hcs : (⇑(c • s) : E → ℂ) = c • ⇑s := rfl
    filter_upwards [AEEqFun.coeFn_mk (paraboloidExtOn U ⇑(c • s)) _,
      AEEqFun.coeFn_smul c
        (AEEqFun.mk (paraboloidExtOn U s)
          (continuous_paraboloidExtOn hU hs).aestronglyMeasurable),
      AEEqFun.coeFn_mk (paraboloidExtOn U ⇑s) _] with p h1 h2 h3
    change _ = _ at h1 h2 h3
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, hcs]
    exact paraboloidExtOn_smul U c s p

/-- **Quantitative Riesz–Thorin convexity for paraboloid Fourier extension:** on a bounded
measurable set `U ⊆ E`, if `paraboloidExtOn U` satisfies an `L^{p₁}(U) → L^{q₁}(ℝ × E)` bound with
constant `M₁` (`1 ≤ p₁`, `1 ≤ q₁`, `q ≠ ∞`), then for every `θ ∈ (0, 1)` the interpolated pair
`1 / p = (1 - θ) / 1 + θ / p₁`, `1 / q = θ / q₁` satisfies the `L^p(U) → L^q(ℝ × E)` bound with
explicit constant `M₁ ^ θ`. -/
theorem eLpNorm_paraboloidExtOn_le_rpow_of_interp_one_top {U : Set E} (hU : MeasurableSet U)
    (hUb : Bornology.IsBounded U) {p₁ q₁ p q : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 1⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * ∞⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (hqtop : q ≠ ∞)
    {M₁ : ℝ≥0}
    (hM₁ : ∀ g : E → ℂ, IntegrableOn g U volume →
      eLpNorm (paraboloidExtOn U g) q₁ volume ≤ (M₁ : ℝ≥0∞) * eLpNorm g p₁ (volume.restrict U))
    {g : E → ℂ} (hg1 : IntegrableOn g U volume) :
    eLpNorm (paraboloidExtOn U g) q volume ≤
      ((M₁ ^ θ : ℝ≥0) : ℝ≥0∞) * eLpNorm g p (volume.restrict U) := by
  have hUfin : volume U < ∞ := hUb.measure_lt_top
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hUfin]⟩
  let T := paraboloidExtOnSimpleLM U hU hUfin
  have hT_top : ∀ s : SimpleFunc E ℂ,
      eLpNorm (T s) ∞ volume ≤ ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm s 1 (volume.restrict U) := by
    intro s
    have hs := integrableOn_simpleFunc_of_measure_lt_top U hUfin s
    calc eLpNorm (T s) ∞ volume
        = eLpNorm (paraboloidExtOn U s) ∞ volume :=
          eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)
      _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm s 1 (volume.restrict U) := by
          simpa using eLpNorm_paraboloidExtOn_top_le hU hs
  have hT_one : ∀ s : SimpleFunc E ℂ,
      eLpNorm (T s) q₁ volume ≤ (M₁ : ℝ≥0∞) * eLpNorm s p₁ (volume.restrict U) := by
    intro s
    have hs := integrableOn_simpleFunc_of_measure_lt_top U hUfin s
    calc eLpNorm (T s) q₁ volume
        = eLpNorm (paraboloidExtOn U s) q₁ volume :=
          eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)
      _ ≤ (M₁ : ℝ≥0∞) * eLpNorm s p₁ (volume.restrict U) := hM₁ s hs
  have hRT : ∀ s : SimpleFunc E ℂ,
      eLpNorm (paraboloidExtOn U s) q volume ≤
        ((M₁ ^ θ : ℝ≥0) : ℝ≥0∞) * eLpNorm s p (volume.restrict U) := by
    intro s
    have hbound := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := T)
      (μ := volume.restrict U) (ν := volume) le_top hq₁ hθ hp hq hqtop hT_top hT_one s
    have hcoe : eLpNorm (T s) q volume = eLpNorm (paraboloidExtOn U s) q volume :=
      eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)
    rw [hcoe, NNReal.one_rpow, one_mul] at hbound
    exact hbound
  have hp1 : 1 ≤ p := TauCeti.one_le_of_inv_eq le_rfl hp₁ (Set.Ioo_subset_Icc_self hθ) hp
  have hptop : p ≠ ∞ := by
    intro htop
    have := (TauCeti.eq_top_iff_of_inv_eq hθ hp).1 htop
    exact ENNReal.one_ne_top this.1
  by_cases hgp : MemLp g p (volume.restrict U)
  · have hgm := hgp.aestronglyMeasurable
    set φ := hgm.mk g
    have hφ : Measurable φ := hgm.stronglyMeasurable_mk.measurable
    have := hgm.stronglyMeasurable_mk.separableSpace_range_union_singleton (b := 0)
    have hgφ : g =ᵐ[volume.restrict U] φ := hgm.ae_eq_mk
    have hφp : MemLp φ p (volume.restrict U) := hgp.ae_eq hgφ
    have hφ1 : IntegrableOn φ U volume := memLp_one_iff_integrable.1 (hφp.mono_exponent hp1)
    set s : ℕ → SimpleFunc E ℂ :=
      fun k ↦ SimpleFunc.approxOn φ hφ (Set.range φ ∪ {0}) 0 (by simp) k
    have hsp : ∀ k, MemLp (s k) p (volume.restrict U) :=
      SimpleFunc.memLp_approxOn_range hφ hφp
    have htend_p : Tendsto (fun k ↦ eLpNorm (⇑(s k) - φ) p (volume.restrict U)) atTop (𝓝 0) :=
      SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm hptop hφ hφp.eLpNorm_lt_top
    have htend_1 : Tendsto (fun k ↦ eLpNorm (⇑(s k) - φ) 1 (volume.restrict U)) atTop (𝓝 0) := by
      have hvol_ne_top :
          (volume.restrict U) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg
          (sub_nonneg.2 (one_div_le_one_div_of_le one_pos (by
            simpa using ENNReal.toReal_mono hptop hp1)))
          (by simpa using hUfin.ne)
      have hmul_zero : Tendsto
          (fun k ↦ eLpNorm (⇑(s k) - φ) p (volume.restrict U) *
            (volume.restrict U) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal))
          atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.mul_const htend_p (Or.inr hvol_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul_zero
        (fun _ ↦ by simp) (fun k ↦ ?_)
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 ((hsp k).sub hφp).aestronglyMeasurable
    have hptwise : ∀ p0 : WithLp 2 (ℝ × E),
        Tendsto (fun k ↦ paraboloidExtOn U (s k) p0) atTop (𝓝 (paraboloidExtOn U φ p0)) := by
      intro p0
      rw [Metric.tendsto_atTop]
      intro ε hε
      have htend_real :
          Tendsto (fun k ↦ (eLpNorm (⇑(s k) - φ) 1 (volume.restrict U)).toReal)
            atTop (𝓝 0) := by
        have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_1
        simpa [Function.comp_def] using hcomp
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend_real ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have hsk1 : IntegrableOn (s k) U volume :=
        integrableOn_simpleFunc_of_measure_lt_top U hUfin (s k)
      rw [dist_eq_norm, ← paraboloidExtOn_sub hU hsk1 hφ1 p0]
      refine (norm_paraboloidExtOn_le hU _ p0).trans_lt ?_
      have hnorm : ∫ ξ in U, ‖(⇑(s k) - φ) ξ‖ =
          (eLpNorm (⇑(s k) - φ) 1 (volume.restrict U)).toReal := by
        have hint : IntegrableOn (⇑(s k) - φ) U volume := hsk1.sub hφ1
        rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hint,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      rw [hnorm]
      have hNk := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hNk
      exact hNk
    have hlim_rhs : Tendsto
        (fun k ↦ ((M₁ ^ θ : ℝ≥0) : ℝ≥0∞) *
          (eLpNorm g p (volume.restrict U) + eLpNorm (⇑(s k) - φ) p (volume.restrict U)))
        atTop (𝓝 (((M₁ ^ θ : ℝ≥0) : ℝ≥0∞) * (eLpNorm g p (volume.restrict U) + 0))) :=
      ENNReal.Tendsto.const_mul (tendsto_const_nhds.add htend_p) (Or.inr ENNReal.coe_ne_top)
    have heq_g : paraboloidExtOn U g = paraboloidExtOn U φ := by
      ext p0
      exact paraboloidExtOn_congr_ae hU hgφ p0
    rw [heq_g]
    calc eLpNorm (paraboloidExtOn U φ) q volume
        ≤ atTop.liminf fun k ↦ eLpNorm (paraboloidExtOn U (s k)) q volume := by
          refine Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ ?_) _ ?_ (ae_of_all _ hptwise)
          · exact (continuous_paraboloidExtOn hU
              (integrableOn_simpleFunc_of_measure_lt_top U hUfin (s k))).aestronglyMeasurable
          · exact (continuous_paraboloidExtOn hU hφ1).aestronglyMeasurable
      _ ≤ atTop.liminf fun k ↦ ((M₁ ^ θ : ℝ≥0) : ℝ≥0∞) *
            (eLpNorm g p (volume.restrict U) + eLpNorm (⇑(s k) - φ) p (volume.restrict U)) := by
          refine liminf_le_liminf (Eventually.of_forall fun k ↦ (hRT (s k)).trans ?_)
          gcongr
          calc eLpNorm (s k) p (volume.restrict U)
              = eLpNorm (φ + (⇑(s k) - φ)) p (volume.restrict U) := by
                congr 1; ext ξ; simp
            _ ≤ eLpNorm φ p (volume.restrict U) +
                  eLpNorm (⇑(s k) - φ) p (volume.restrict U) := eLpNorm_add_le hp1
            _ = eLpNorm g p (volume.restrict U) +
                  eLpNorm (⇑(s k) - φ) p (volume.restrict U) := by
                rw [eLpNorm_congr_ae hgφ.symm]
      _ = ((M₁ ^ θ : ℝ≥0) : ℝ≥0∞) * eLpNorm g p (volume.restrict U) := by
          rw [hlim_rhs.liminf_eq, add_zero]
  · have htop : eLpNorm g p (volume.restrict U) = ∞ := by
      simpa [MemLp, hg1.aestronglyMeasurable] using hgp
    rcases eq_or_ne (M₁ ^ θ) 0 with hM0 | hM0
    · have h0 : ∀ s : SimpleFunc E ℂ, eLpNorm (paraboloidExtOn U s) q volume = 0 := by
        intro s
        have := hRT s
        rw [hM0, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at this
        exact this
      have hg_meas : AEStronglyMeasurable g (volume.restrict U) := hg1.aestronglyMeasurable
      set φ := hg_meas.mk g
      have hφ : Measurable φ := hg_meas.stronglyMeasurable_mk.measurable
      have := hg_meas.stronglyMeasurable_mk.separableSpace_range_union_singleton (b := 0)
      have hgφ : g =ᵐ[volume.restrict U] φ := hg_meas.ae_eq_mk
      have hφ1 : IntegrableOn φ U volume := (memLp_one_iff_integrable.1
        ((memLp_one_iff_integrable.2 hg1).ae_eq hgφ))
      set s : ℕ → SimpleFunc E ℂ :=
        fun k ↦ SimpleFunc.approxOn φ hφ (Set.range φ ∪ {0}) 0 (by simp) k
      have htend_1 : Tendsto (fun k ↦ eLpNorm (⇑(s k) - φ) 1 (volume.restrict U)) atTop (𝓝 0) :=
        SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm ENNReal.one_ne_top hφ
          (memLp_one_iff_integrable.2 hφ1).eLpNorm_lt_top
      have hptwise : ∀ p0 : WithLp 2 (ℝ × E),
          Tendsto (fun k ↦ paraboloidExtOn U (s k) p0) atTop (𝓝 (paraboloidExtOn U φ p0)) := by
        intro p0
        rw [Metric.tendsto_atTop]
        intro ε hε
        have htend_real :
            Tendsto (fun k ↦ (eLpNorm (⇑(s k) - φ) 1 (volume.restrict U)).toReal)
              atTop (𝓝 0) := by
          have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_1
          simpa [Function.comp_def] using hcomp
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend_real ε hε
        refine ⟨N, fun k hk ↦ ?_⟩
        have hsk1 : IntegrableOn (s k) U volume :=
          integrableOn_simpleFunc_of_measure_lt_top U hUfin (s k)
        rw [dist_eq_norm, ← paraboloidExtOn_sub hU hsk1 hφ1 p0]
        refine (norm_paraboloidExtOn_le hU _ p0).trans_lt ?_
        have hnorm : ∫ ξ in U, ‖(⇑(s k) - φ) ξ‖ =
            (eLpNorm (⇑(s k) - φ) 1 (volume.restrict U)).toReal := by
          have hint : IntegrableOn (⇑(s k) - φ) U volume := hsk1.sub hφ1
          rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
            ← ofReal_integral_norm_eq_lintegral_eNorm hint,
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        rw [hnorm]
        have hNk := hN k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hNk
        exact hNk
      have heq_g : paraboloidExtOn U g = paraboloidExtOn U φ := by
        ext p0
        exact paraboloidExtOn_congr_ae hU hgφ p0
      rw [heq_g]
      calc eLpNorm (paraboloidExtOn U φ) q volume
          ≤ atTop.liminf fun k ↦ eLpNorm (paraboloidExtOn U (s k)) q volume := by
            refine Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ ?_) _ ?_ (ae_of_all _ hptwise)
            · exact (continuous_paraboloidExtOn hU
                (integrableOn_simpleFunc_of_measure_lt_top U hUfin (s k))).aestronglyMeasurable
            · exact (continuous_paraboloidExtOn hU hφ1).aestronglyMeasurable
        _ = 0 := by simp [h0]
        _ ≤ _ := by simp
    · rw [htop, ENNReal.mul_top (by exact_mod_cast hM0)]
      exact le_top

/-- **Riesz–Thorin convexity for paraboloid Fourier extension:** on a bounded measurable set
`U ⊆ E`, if `HasParaboloidFourierExtension E U p₁ q₁` holds (`1 ≤ p₁`, `1 ≤ q₁`, `q ≠ ∞`),
then for every `θ ∈ (0, 1)` the interpolated pair `1 / p = (1 - θ) / 1 + θ / p₁`, `1 / q = θ / q₁`
also satisfies `HasParaboloidFourierExtension E U p q`. -/
theorem hasParaboloidFourierExtension_interp_one_top {U : Set E} (hU : MeasurableSet U)
    (hUb : Bornology.IsBounded U) {p₁ q₁ p q : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 1⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * ∞⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (hqtop : q ≠ ∞)
    (h1 : HasParaboloidFourierExtension E U p₁ q₁) :
    HasParaboloidFourierExtension E U p q := by
  obtain ⟨M₁, hM₁⟩ := h1
  exact ⟨M₁ ^ θ, fun _ hg1 ↦ eLpNorm_paraboloidExtOn_le_rpow_of_interp_one_top hU hUb hp₁ hq₁ hθ hp
    hq hqtop hM₁ hg1⟩

/-- **Conditional `L²` Fourier-extension consequence:** if
`HasParaboloidFourierExtension E Set.univ 2 q` holds with constant `C`, then for every
`f : E → ℂ` in `L¹ ∩ L²`, `eLpNorm (paraboloidExt (𝓕 f)) q volume ≤ C * eLpNorm f 2 volume`. -/
theorem eLpNorm_paraboloidExt_fourier_le_of_hasParaboloidFourierExtension {q : ℝ≥0∞}
    (hExt : HasParaboloidFourierExtension E Set.univ 2 q) :
    ∃ C : ℝ≥0, ∀ f : E → ℂ, Integrable f volume → MemLp f 2 volume →
      Integrable (𝓕 f) volume →
      eLpNorm (paraboloidExt (𝓕 f)) q volume ≤ (C : ℝ≥0∞) * eLpNorm f 2 volume := by
  obtain ⟨C, hC⟩ := hExt
  refine ⟨C, fun f hf₁ hf₂ hFf₁ ↦ ?_⟩
  have h1 := hC (𝓕 f) (by simpa using hFf₁)
  rw [paraboloidExtOn_univ, Measure.restrict_univ,
    hf₁.eLpNorm_fourier_two_eq hf₂] at h1
  exact h1

end PositiveAndInterpolation

/-! ### Unconditional Knapp scaling necessity and negative witnesses -/

section KnappNecessity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Helper lower bound on the real part of the Fourier character `𝐞 θ` when `|θ| ≤ 1/8`. -/
private lemma re_fourierChar_ge_of_abs_le {θ : ℝ} (hθ : |θ| ≤ 1 / 8) :
    Real.sqrt 2 / 2 ≤ ((Real.fourierChar θ : ℂ)).re := by
  rw [Real.fourierChar_apply, Complex.exp_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, Real.exp_zero, one_mul]
  have hle : |2 * Real.pi * θ| ≤ Real.pi / 4 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc 2 * Real.pi * |θ| ≤ 2 * Real.pi * (1 / 8) := by gcongr
      _ = Real.pi / 4 := by ring
  have hcos : Real.cos (Real.pi / 4) ≤ Real.cos (2 * Real.pi * θ) := by
    rw [← Real.cos_abs (2 * Real.pi * θ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hle
  simpa [Real.cos_pi_div_four] using hcos

/-- On `WithLp 2 (ℝ × E)`, the set `Ioo (-a) a ×ˢ ball 0 b` (mapped by `toLp 2`) has volume
`2 * a * volume (ball (0 : E) b)`. -/
private lemma volume_toLp_Ioo_prod_ball {a b : ℝ} :
    volume (WithLp.toLp 2 '' (Set.Ioo (-a) a ×ˢ Metric.ball (0 : E) b)) =
      ENNReal.ofReal (2 * a) * volume (Metric.ball (0 : E) b) := by
  have hmp : MeasurePreserving (WithLp.ofLp : WithLp 2 (ℝ × E) → ℝ × E) volume volume :=
    WithLp.volume_preserving_ofLp ℝ E
  have hpre : WithLp.toLp 2 '' (Set.Ioo (-a) a ×ˢ Metric.ball (0 : E) b) =
      WithLp.ofLp ⁻¹' (Set.Ioo (-a) a ×ˢ Metric.ball (0 : E) b) := by
    ext p
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨t, x, hmem, rfl⟩
      exact hmem
    · intro hmem
      exact ⟨p.fst, p.snd, hmem, WithLp.ofLp_injective 2 (Prod.ext rfl rfl)⟩
  rw [hpre, hmp.measure_preimage
    ((measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet).nullMeasurableSet),
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  congr 1
  have h2a : a - -a = 2 * a := by ring
  rw [h2a]

/-- **Unconditional Knapp cap scaling necessity on the unit ball:** if
`HasParaboloidFourierExtension E (Metric.ball (0 : E) 1) p q` holds on a nontrivial space `E`
with `1 ≤ p < ∞` and `1 ≤ q < ∞`, then the Knapp scaling inequality
`(n + 2) / q.toReal ≤ n * (1 - 1 / p.toReal)` (where `n = finrank ℝ E`) holds. -/
theorem knapp_ineq_of_hasParaboloidFourierExtension_ball [Nontrivial E]
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞) (hq1 : 1 ≤ q) (hqtop : q ≠ ∞)
    (hExt : HasParaboloidFourierExtension E (Metric.ball (0 : E) 1) p q) :
    ((finrank ℝ E : ℝ) + 2) / q.toReal ≤ (finrank ℝ E : ℝ) * (1 - 1 / p.toReal) := by
  obtain ⟨C, hC⟩ := hExt
  set n := finrank ℝ E
  have hn_pos : 0 < n := finrank_pos
  have hn_real : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hvol_unit_pos : 0 < volume (Metric.ball (0 : E) 1) :=
    Metric.measure_ball_pos volume (0 : E) zero_lt_one
  have hvol_unit_lt : volume (Metric.ball (0 : E) 1) < ∞ := measure_ball_lt_top
  set V₀ : ℝ := volume.real (Metric.ball (0 : E) 1)
  have hV₀ : 0 < V₀ := ENNReal.toReal_pos hvol_unit_pos.ne' hvol_unit_lt.ne
  set c₁ : ℝ := 1 / (32 * Real.pi)
  set c₂ : ℝ := 1 / 16
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hδ_bound : ∀ δ : ℝ, 0 < δ → δ < 1 →
      (Real.sqrt 2 / 2) * V₀ * (2 * c₁ * V₀ * c₂ ^ n) ^ (1 / q.toReal) *
          δ ^ ((n : ℝ) - ((n : ℝ) + 2) / q.toReal) ≤
        (C : ℝ) * V₀ ^ (1 / p.toReal) * δ ^ ((n : ℝ) / p.toReal) := by
    intro δ hδ0 hδ1
    let Bδ : Set E := Metric.ball (0 : E) δ
    have hBδ_meas : MeasurableSet Bδ := Metric.isOpen_ball.measurableSet
    have hBδ_sub : Bδ ⊆ Metric.ball (0 : E) 1 := Metric.ball_subset_ball hδ1.le
    let g : E → ℂ := Bδ.indicator fun _ ↦ (1 : ℂ)
    have hvol_Bδ : volume Bδ = ENNReal.ofReal (δ ^ n) * volume (Metric.ball (0 : E) 1) := by
      rw [Measure.addHaar_ball_of_pos volume (0 : E) hδ0]
    have hvol_Bδ_lt : volume Bδ < ∞ := by
      rw [hvol_Bδ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_unit_lt
    have hvol_Bδ_real : volume.real Bδ = δ ^ n * V₀ := by
      simp [Measure.real, hvol_Bδ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hδ0.le _),
        V₀]
    have hg0 : Integrable g volume :=
      (integrable_indicator_iff hBδ_meas).2 (integrableOn_const (hs := hvol_Bδ_lt.ne))
    have hg_int : IntegrableOn g (Metric.ball (0 : E) 1) volume := hg0.integrableOn
    have hbound := hC g hg_int
    have hg_ind_eq : (Metric.ball (0 : E) 1).indicator g = g :=
      Set.indicator_eq_self.2 (fun x hx ↦ by
        by_contra hxn
        apply hxn
        apply hBδ_sub
        by_contra hxB
        simp [g, hxB] at hx)
    have hg_eLp : eLpNorm g p (volume.restrict (Metric.ball (0 : E) 1)) =
        (volume Bδ) ^ (1 / p.toReal) := by
      have h1 : eLpNorm g p (volume.restrict (Metric.ball (0 : E) 1)) =
          eLpNorm (Bδ.indicator fun _ ↦ (1 : ℂ)) p (volume.restrict (Metric.ball (0 : E) 1)) :=
        rfl
      rw [h1, eLpNorm_indicator_const hBδ_meas.nullMeasurableSet hp0 hptop]
      simp only [eNorm_one, one_mul, Measure.restrict_apply hBδ_meas,
        Set.inter_eq_left.2 hBδ_sub, one_div]
    let Pδ : Set (WithLp 2 (ℝ × E)) :=
      WithLp.toLp 2 '' (Set.Ioo (-(c₁ * δ⁻¹ ^ 2)) (c₁ * δ⁻¹ ^ 2) ×ˢ Metric.ball (0 : E) (c₂ * δ⁻¹))
    have hPδ_meas : MeasurableSet Pδ := by
      have hsub : Pδ = WithLp.ofLp ⁻¹'
          (Set.Ioo (-(c₁ * δ⁻¹ ^ 2)) (c₁ * δ⁻¹ ^ 2) ×ˢ Metric.ball (0 : E) (c₂ * δ⁻¹)) := by
        ext p
        simp only [Pδ, Set.mem_image, Set.mem_preimage, Set.mem_prod, Prod.exists]
        constructor
        · rintro ⟨t, x, hmem, rfl⟩; exact hmem
        · intro hmem; exact ⟨p.fst, p.snd, hmem, WithLp.ofLp_injective 2 (Prod.ext rfl rfl)⟩
      rw [hsub]
      exact (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet).preimage
        (WithLp.volume_preserving_ofLp ℝ E).measurable
    have hPδ_vol : volume Pδ =
        ENNReal.ofReal (2 * c₁ * δ⁻¹ ^ 2) *
          (ENNReal.ofReal ((c₂ * δ⁻¹) ^ n) * volume (Metric.ball (0 : E) 1)) := by
      rw [volume_toLp_Ioo_prod_ball, Measure.addHaar_ball_of_pos volume (0 : E) (by positivity)]
      congr 2
      ring
    have hpt_lower : ∀ p0 ∈ Pδ,
        Real.sqrt 2 / 2 * (δ ^ n * V₀) ≤ ‖paraboloidExtOn (Metric.ball (0 : E) 1) g p0‖ := by
      rintro p0 ⟨⟨τ, x⟩, ⟨hτ, hx⟩, rfl⟩
      rw [paraboloidExtOn_def, hg_ind_eq, paraboloidExt_def]
      have hint_char : Integrable (fun ξ : E ↦
          Real.fourierChar (paraboloidPhase ξ (WithLp.toLp 2 (τ, x))) • g ξ) volume := by
        have hcont : Continuous fun ξ : E ↦
            (Real.fourierChar (paraboloidPhase ξ (WithLp.toLp 2 (τ, x))) : ℂ) :=
          continuous_subtype_val.comp
            (Real.continuous_fourierChar.comp (continuous_paraboloidPhase.comp
              (continuous_id.prodMk continuous_const)))
        refine hg0.norm.mono' ?_ (ae_of_all _ fun ξ ↦ by simp [Circle.norm_smul])
        have hmul : AEStronglyMeasurable (fun ξ : E ↦
            (Real.fourierChar (paraboloidPhase ξ (WithLp.toLp 2 (τ, x))) : ℂ) * g ξ) volume :=
          hcont.aestronglyMeasurable.mul hg0.aestronglyMeasurable
        simpa only [Circle.smul_def, smul_eq_mul] using hmul
      have hnorm_ge : (∫ ξ : E,
          ((Real.fourierChar (paraboloidPhase ξ (WithLp.toLp 2 (τ, x))) • g ξ)).re) ≤
          ‖∫ ξ : E, Real.fourierChar (paraboloidPhase ξ (WithLp.toLp 2 (τ, x))) • g ξ‖ := by
        have hre_int :
            (∫ ξ : E,
              (Real.fourierChar (paraboloidPhase ξ (WithLp.toLp 2 (τ, x))) • g ξ).re) =
            (∫ ξ : E,
              Real.fourierChar (paraboloidPhase ξ (WithLp.toLp 2 (τ, x))) • g ξ).re :=
          integral_re hint_char
        rw [hre_int]
        exact Complex.re_le_norm _
      refine le_trans ?_ hnorm_ge
      have hrew : (fun ξ : E ↦
          ((Real.fourierChar (paraboloidPhase ξ (WithLp.toLp 2 (τ, x))) • g ξ)).re) =
          Bδ.indicator (fun ξ : E ↦
            ((Real.fourierChar (paraboloidPhase ξ (WithLp.toLp 2 (τ, x))) : ℂ)).re) := by
        ext ξ
        by_cases hξ : ξ ∈ Bδ <;> simp [g, hξ, Circle.smul_def]
      rw [hrew, integral_indicator hBδ_meas]
      have hconst_int : IntegrableOn (fun _ : E ↦ Real.sqrt 2 / 2) Bδ volume :=
        integrableOn_const (hs := hvol_Bδ_lt.ne)
      have hre_int : IntegrableOn
          (fun ξ : E ↦ ((Real.fourierChar (paraboloidPhase ξ (WithLp.toLp 2 (τ, x))) : ℂ)).re)
          Bδ volume := by
        rw [← integrable_indicator_iff hBδ_meas, ← hrew]
        exact hint_char.re
      have hset_le : ∫ ξ in Bδ, Real.sqrt 2 / 2 ≤
          ∫ ξ in Bδ, ((Real.fourierChar (paraboloidPhase ξ (WithLp.toLp 2 (τ, x))) : ℂ)).re := by
        refine setIntegral_mono_on hconst_int hre_int hBδ_meas fun ξ hξ ↦ ?_
        have hξ_norm : ‖ξ‖ < δ := by simpa [Bδ, Metric.mem_ball, dist_zero_right] using hξ
        have hτ_abs : |τ| < c₁ * δ⁻¹ ^ 2 := abs_lt.2 (by simpa using hτ)
        have hx_norm : ‖x‖ < c₂ * δ⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hx
        refine re_fourierChar_ge_of_abs_le ?_
        rw [paraboloidPhase_def, WithLp.toLp_fst, WithLp.toLp_snd]
        have h1 : |2 * Real.pi * ‖ξ‖ ^ 2 * τ| ≤ 1 / 16 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (zero_lt_two' ℝ), abs_of_pos Real.pi_pos,
            abs_of_nonneg (sq_nonneg _)]
          calc 2 * Real.pi * ‖ξ‖ ^ 2 * |τ|
              ≤ 2 * Real.pi * δ ^ 2 * (c₁ * δ⁻¹ ^ 2) := by gcongr
            _ = 1 / 16 := by
                simp only [c₁]
                field_simp
                norm_num
        have h2 : |⟪ξ, x⟫_ℝ| ≤ 1 / 16 := by
          calc |⟪ξ, x⟫_ℝ| ≤ ‖ξ‖ * ‖x‖ := abs_real_inner_le_norm ξ x
            _ ≤ δ * (c₂ * δ⁻¹) := by gcongr
            _ = 1 / 16 := by
                simp only [c₂]
                field_simp
        calc |2 * Real.pi * ‖ξ‖ ^ 2 * τ + ⟪ξ, x⟫_ℝ|
            ≤ |2 * Real.pi * ‖ξ‖ ^ 2 * τ| + |⟪ξ, x⟫_ℝ| := abs_add_le _ _
          _ ≤ 1 / 16 + 1 / 16 := add_le_add h1 h2
          _ = 1 / 8 := by norm_num
      calc Real.sqrt 2 / 2 * (δ ^ n * V₀)
          = ∫ ξ in Bδ, Real.sqrt 2 / 2 := by
            rw [setIntegral_const, smul_eq_mul, hvol_Bδ_real, mul_comm]
        _ ≤ _ := hset_le
    have hlower_enn :
        ENNReal.ofReal (Real.sqrt 2 / 2 * (δ ^ n * V₀)) * (volume Pδ) ^ (1 / q.toReal) ≤
        eLpNorm (paraboloidExtOn (Metric.ball (0 : E) 1) g) q volume := by
      have hmono :
          eLpNorm (Pδ.indicator fun _ : WithLp 2 (ℝ × E) ↦
            ((Real.sqrt 2 / 2 * (δ ^ n * V₀) : ℝ) : ℂ)) q volume ≤
            eLpNorm (paraboloidExtOn (Metric.ball (0 : E) 1) g) q volume := by
        refine eLpNorm_mono_ae
          (aestronglyMeasurable_const.indicator hPδ_meas)
          (Filter.Eventually.of_forall fun p0 ↦ ?_)
        by_cases hp0_mem : p0 ∈ Pδ
        · rw [Set.indicator_of_mem hp0_mem, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
          exact hpt_lower p0 hp0_mem
        · rw [Set.indicator_of_notMem hp0_mem, norm_zero]
          exact norm_nonneg _
      refine le_trans ?_ hmono
      rw [eLpNorm_indicator_const hPδ_meas.nullMeasurableSet hq0 hqtop,
        ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), one_div]
    have hcomb := hlower_enn.trans (hbound.trans_eq (by rw [hg_eLp]))
    have hBδ_ne_top : volume Bδ ≠ ∞ := hvol_Bδ_lt.ne
    have hcomb_real := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hBδ_ne_top))
      hcomb
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.coe_toReal, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hcomb_real
    have hPδ_real : (volume Pδ).toReal = 2 * c₁ * V₀ * c₂ ^ n * δ ^ (-(n : ℝ) - 2) := by
      rw [hPδ_vol, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
      have hpow1 : (c₂ * δ⁻¹) ^ n = c₂ ^ n * δ ^ (-(n : ℝ)) := by
        rw [mul_pow, inv_pow, ← Real.rpow_natCast δ, ← Real.rpow_neg hδ0.le]
      have hpow2 : δ⁻¹ ^ 2 = δ ^ (-2 : ℝ) := by
        rw [inv_pow, ← Real.rpow_natCast δ 2, ← Real.rpow_neg hδ0.le]
        norm_num
      rw [hpow1, hpow2]
      calc 2 * c₁ * δ ^ (-2 : ℝ) * (c₂ ^ n * δ ^ (-(n : ℝ)) * V₀)
          = 2 * c₁ * V₀ * c₂ ^ n * (δ ^ (-(n : ℝ)) * δ ^ (-2 : ℝ)) := by ring
        _ = 2 * c₁ * V₀ * c₂ ^ n * δ ^ (-(n : ℝ) - 2) := by
            rw [← Real.rpow_add hδ0, sub_eq_add_neg]
    have hBδ_real : (volume Bδ).toReal = V₀ * δ ^ (n : ℝ) := by
      simp only [Measure.real] at hvol_Bδ_real
      rw [hvol_Bδ_real, Real.rpow_natCast, mul_comm]
    rw [hPδ_real, hBδ_real, Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ0.le _),
      Real.mul_rpow hV₀.le (Real.rpow_nonneg hδ0.le _),
      ← Real.rpow_mul hδ0.le, ← Real.rpow_mul hδ0.le] at hcomb_real
    have hexp1 : (-(n : ℝ) - 2) * (1 / q.toReal) = -(((n : ℝ) + 2) / q.toReal) := by ring
    have hexp2 : (n : ℝ) * (1 / p.toReal) = (n : ℝ) / p.toReal := by ring
    rw [hexp1, hexp2] at hcomb_real
    calc (Real.sqrt 2 / 2) * V₀ * (2 * c₁ * V₀ * c₂ ^ n) ^ (1 / q.toReal) *
          δ ^ ((n : ℝ) - ((n : ℝ) + 2) / q.toReal)
        = Real.sqrt 2 / 2 * (δ ^ n * V₀) *
            ((2 * c₁ * V₀ * c₂ ^ n) ^ (1 / q.toReal) * δ ^ (-(((n : ℝ) + 2) / q.toReal))) := by
          rw [sub_eq_add_neg, Real.rpow_add hδ0, Real.rpow_natCast]
          ring
      _ ≤ (C : ℝ) * (V₀ ^ (1 / p.toReal) * δ ^ ((n : ℝ) / p.toReal)) := hcomb_real
      _ = (C : ℝ) * V₀ ^ (1 / p.toReal) * δ ^ ((n : ℝ) / p.toReal) := by ring
  set A : ℝ := (Real.sqrt 2 / 2) * V₀ * (2 * c₁ * V₀ * c₂ ^ n) ^ (1 / q.toReal)
  set B : ℝ := (C : ℝ) * V₀ ^ (1 / p.toReal)
  have hA : 0 < A := by positivity
  by_contra hlt
  push Not at hlt
  have hdiff : ((n : ℝ) - ((n : ℝ) + 2) / q.toReal) < (n : ℝ) / p.toReal := by
    have hmul : (n : ℝ) * (1 - 1 / p.toReal) = (n : ℝ) - (n : ℝ) / p.toReal := by ring
    linarith
  have hneg : ((n : ℝ) / p.toReal - ((n : ℝ) - ((n : ℝ) + 2) / q.toReal)) > 0 := by linarith
  have hdiv : ∀ δ : ℝ, 0 < δ → δ < 1 →
      A ≤ B * δ ^ ((n : ℝ) / p.toReal - ((n : ℝ) - ((n : ℝ) + 2) / q.toReal)) := by
    intro δ hδ0 hδ1
    have hpow_pos : 0 < δ ^ ((n : ℝ) - ((n : ℝ) + 2) / q.toReal) := Real.rpow_pos_of_pos hδ0 _
    have h1 := hδ_bound δ hδ0 hδ1
    have h2 : A ≤ B * δ ^ ((n : ℝ) / p.toReal) / δ ^ ((n : ℝ) - ((n : ℝ) + 2) / q.toReal) :=
      (le_div_iff₀ hpow_pos).2 h1
    rwa [mul_div_assoc, ← Real.rpow_sub hδ0] at h2
  have hB0 : 0 ≤ B := by positivity
  rcases hB0.eq_or_lt with hBzero | hBpos
  · have := hdiv (1 / 2) (by norm_num) (by norm_num)
    rw [← hBzero, zero_mul] at this
    linarith
  · have htend : Tendsto
        (fun k : ℕ ↦ B * ((1 / 2 : ℝ) ^ (k + 1)) ^
          ((n : ℝ) / p.toReal - ((n : ℝ) - ((n : ℝ) + 2) / q.toReal)))
        atTop (𝓝 0) := by
      have ht0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      have hpow0 : Tendsto
          (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (k + 1)) ^
            ((n : ℝ) / p.toReal - ((n : ℝ) - ((n : ℝ) + 2) / q.toReal)))
          atTop (𝓝 0) := by
        have hcomp := (Real.continuous_rpow_const hneg.le).continuousAt.tendsto.comp ht0
        simpa [Function.comp_def, Real.zero_rpow hneg.ne'] using hcomp
      simpa using tendsto_const_nhds.mul hpow0
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hA)).exists
    have hδ0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hδ1 : (1 / 2 : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact (hdiv _ hδ0 hδ1).not_gt hk

/-- **Concrete `[Nontrivial E]` sharpness counterexample:** for any nontrivial finite-dimensional
real inner product space `E`, the paraboloid extension estimate fails on the unit ball
`Metric.ball (0 : E) 1` at `p = 2, q = 2`. -/
theorem not_hasParaboloidFourierExtension_ball_two_two [Nontrivial E] :
    ¬ HasParaboloidFourierExtension E (Metric.ball (0 : E) 1) 2 2 := by
  intro hExt
  have hknapp := knapp_ineq_of_hasParaboloidFourierExtension_ball
    one_le_two ENNReal.ofNat_ne_top one_le_two ENNReal.ofNat_ne_top hExt
  simp only [ENNReal.toReal_ofNat] at hknapp
  linarith

end KnappNecessity

end MeasureTheory
