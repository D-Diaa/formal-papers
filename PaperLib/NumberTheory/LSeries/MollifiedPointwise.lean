/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.LSeries.MollifiedContourDiag

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.NumberTheory.Analytic.SelbergMollifier
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Pointwise Gaussian-Mellin Decomposition of the Shifted Mollified Zeta Square

This module combines `ShiftedZetaContour` and `MollifiedContourDiag` to establish the master
pointwise Dirichlet-series decomposition and upper bound for
`‖riemannZeta ((1 / 2 + δ) + t * I) * selbergMollifierPoly X δ ((1 / 2 + δ) + t * I)‖ ^ 2`
when `4 ≤ X`, `0 < δ ≤ 1 / 6`, `X ^ (-2 * δ) ≤ 1 / 2`, and `200 ≤ t`.

## Main results

- `PaperLib.LSeries.exists_mollified_zeta_sq_pointwise_le`: master pointwise upper bound
  decomposing `‖ζ((1 / 2 + δ) + t * I) * M_X((1 / 2 + δ) + t * I)‖ ^ 2` into `1 + 4 * X ^ (-2 * δ)`,
  the absolutely summable off-diagonal series `mollifiedOffDiagTerm`, and
  `O(X / t + X ^ 2 * t ^ (-3 / 8))`.

## References

- A. Selberg, *Contributions to the theory of the Riemann zeta-function*, Arch. Math. Naturv. B
  **48** (1946), no. 5, 89–155, §4.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986, §9.22.
-/

public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped ComplexConjugate Interval
open PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta

namespace PaperLib.LSeries

/-- **Master pointwise Gaussian-Mellin upper bound** for the shifted mollified zeta square:
for `4 ≤ X`, `0 < δ ≤ 1 / 6`, `X ^ (-2 * δ) ≤ 1 / 2`, and `200 ≤ t`, every `(q₁, q₂)` off-diagonal
series `mollifiedOffDiagTerm X δ t q₁ q₂` is absolutely summable, and
`‖ζ((1/2 + δ) + it) * M_X((1/2 + δ) + it)‖ ^ 2 ≤ 1 + 4 * X ^ (-2 * δ) +
∑_{q₁, q₂ ∈ Q} (∑' p, mollifiedOffDiagTerm X δ t q₁ q₂ p).re +
C_pt * (X / t + X ^ 2 * t ^ (-3 / 8))`. -/
theorem exists_mollified_zeta_sq_pointwise_le :
    ∃ C_pt : ℝ, 0 < C_pt ∧
      ∀ (X δ t : ℝ), 4 ≤ X → 0 < δ → δ ≤ 1 / 6 → X ^ (-2 * δ) ≤ 1 / 2 → 200 ≤ t →
        (∀ q₁ ∈ selbergPrimeSets ⌊X⌋₊, ∀ q₂ ∈ selbergPrimeSets ⌊X⌋₊,
          Summable fun p : ℕ × ℕ ↦ ‖mollifiedOffDiagTerm X δ t q₁ q₂ p‖) ∧
        ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            selbergMollifierPoly X δ (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
          1 + 4 * X ^ (-2 * δ) +
            (∑ q₁ ∈ selbergPrimeSets ⌊X⌋₊, ∑ q₂ ∈ selbergPrimeSets ⌊X⌋₊,
              (∑' p : ℕ × ℕ, mollifiedOffDiagTerm X δ t q₁ q₂ p).re) +
            C_pt * (X / t + X ^ 2 * t ^ (-(3 / 8 : ℝ))) := by
  obtain ⟨C_sh, hC_sh, hsh⟩ := exists_abs_zeta_shifted_sq_sub_approx_le
  obtain ⟨C_dg, hC_dg, hdg⟩ := exists_diagonal_mollified_contour_le
  let C_pt : ℝ := max (4 * C_sh) C_dg + 1
  refine ⟨C_pt, by positivity, fun X δ t hX hδ0 hδ1 hXδ ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have hX_pos : 0 < X := by linarith
  have hδ_abs : |δ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  set Q := selbergPrimeSets ⌊X⌋₊
  set s₁ : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I
  -- 1. Expand each `(q₁, q₂)` slice of `shiftedApproxIntegrand` on `Re u = 1`.
  let H_qp : Finset ℕ → Finset ℕ → (ℕ × ℕ) → ℝ → ℂ := fun q₁ q₂ p y ↦
    let u : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ : ℝ) : ℂ) *
      (((∏ r ∈ q₁, r : ℕ) : ℂ) ^ (-s₁) * ((∏ r ∈ q₂, r : ℕ) : ℂ) ^ (-(conj s₁))) *
      (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ)) *
        ((1 / ((p.1 : ℂ) + 1) ^ (RiemannZeta.critPt t + u)) *
          (1 / ((p.2 : ℂ) + 1) ^ (1 - RiemannZeta.critPt t + u))) *
        Complex.exp (u ^ 2 - (δ : ℂ) ^ 2) * shiftedPoleKernel δ u)
  have hhas32 : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))
      (riemannZeta (3 / 2)).re := by
    simpa using TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 3 / 2) (by norm_num)
  have hsum_32 : Summable (fun p : ℕ × ℕ ↦
      ((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
    hhas32.summable.mul_of_nonneg hhas32.summable (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hdom_y : Integrable
      (fun y : ℝ ↦ (2 * t * Real.exp 1) * Real.exp (-1 * y ^ 2)) volume :=
    (integrable_exp_neg_mul_sq one_pos).const_mul _
  let I_dy : ℝ := ∫ y : ℝ, (2 * t * Real.exp 1) * Real.exp (-1 * y ^ 2)
  have hH_norm : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ∀ (p : ℕ × ℕ) (y : ℝ),
      ‖H_qp q₁ q₂ p y‖ ≤
        (((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) *
          ((2 * t * Real.exp 1) * Real.exp (-1 * y ^ 2)) := by
    intro q₁ hq₁ q₂ hq₂ p y
    set u : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    have hp1_pos : 1 ≤ ∏ r ∈ q₁, r :=
      prod_pos_of_forall_prime (mem_selbergPrimeSets_iff.mp hq₁).2.1
    have hp2_pos : 1 ≤ ∏ r ∈ q₂, r :=
      prod_pos_of_forall_prime (mem_selbergPrimeSets_iff.mp hq₂).2.1
    set P₁ : ℝ := ((∏ r ∈ q₁, r : ℕ) : ℝ)
    set P₂ : ℝ := ((∏ r ∈ q₂, r : ℕ) : ℝ)
    have hP₁_1 : 1 ≤ P₁ := by dsimp [P₁]; exact_mod_cast hp1_pos
    have hP₂_1 : 1 ≤ P₂ := by dsimp [P₂]; exact_mod_cast hp2_pos
    have hM_fac : ‖((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ : ℝ) : ℂ) *
        (((∏ r ∈ q₁, r : ℕ) : ℂ) ^ (-s₁) * ((∏ r ∈ q₂, r : ℕ) : ℂ) ^ (-(conj s₁)))‖ ≤ 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        show ((∏ r ∈ q₁, r : ℕ) : ℂ) = (P₁ : ℂ) from (Complex.ofReal_natCast _).symm,
        show ((∏ r ∈ q₂, r : ℕ) : ℂ) = (P₂ : ℂ) from (Complex.ofReal_natCast _).symm,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      have hw1 := abs_selbergMollifierWeight_le_one (X := X) (by linarith) hδ0.le q₁
      have hw2 := abs_selbergMollifierWeight_le_one (X := X) (by linarith) hδ0.le q₂
      have hr1 : P₁ ^ (-s₁).re ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hP₁_1 (by simp [s₁]; linarith)
      have hr2 : P₂ ^ (-(conj s₁)).re ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hP₂_1 (by simp [s₁]; linarith)
      calc (|selbergMollifierWeight X δ q₁| * |selbergMollifierWeight X δ q₂|) *
            (P₁ ^ (-s₁).re * P₂ ^ (-(conj s₁)).re)
          ≤ (1 * 1) * (1 * 1) :=
            mul_le_mul (mul_le_mul hw1 hw2 (abs_nonneg _) zero_le_one)
              (mul_le_mul hr1 hr2 (by positivity) zero_le_one) (by positivity) (by norm_num)
        _ = 1 := by ring
    have hre1 : (RiemannZeta.critPt t + u).re = 3 / 2 := by
      rw [RiemannZeta.critPt_add_one_add_mul_I]; simp
    have hre2 : (1 - RiemannZeta.critPt t + u).re = 3 / 2 := by
      rw [RiemannZeta.one_sub_critPt_add_one_add_mul_I]; simp
    have hpow_t : ‖((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ))‖ ≤ t := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
        show (u - (δ : ℂ)).re = 1 - δ by simp [u] ]
      calc (t / (2 * Real.pi)) ^ (1 - δ)
          ≤ (t / (2 * Real.pi)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le
              (by rw [one_le_div (by positivity)]; linarith [Real.pi_lt_four]) (by linarith)
        _ ≤ t := by rw [Real.rpow_one]; exact div_le_self ht_pos.le (by linarith [Real.two_le_pi])
    have hn1_norm : ‖1 / ((p.1 : ℂ) + 1) ^ (RiemannZeta.critPt t + u)‖ =
        ((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      rw [one_div, norm_inv,
        show ((p.1 : ℂ) + 1) = (((p.1 : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre1,
        ← Real.rpow_neg (by positivity)]
    have hn2_norm : ‖1 / ((p.2 : ℂ) + 1) ^ (1 - RiemannZeta.critPt t + u)‖ =
        ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      rw [one_div, norm_inv,
        show ((p.2 : ℂ) + 1) = (((p.2 : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre2,
        ← Real.rpow_neg (by positivity)]
    have hexp_u : ‖Complex.exp (u ^ 2 - (δ : ℂ) ^ 2)‖ ≤ Real.exp 1 * Real.exp (-(y ^ 2)) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hre : (u ^ 2 - (δ : ℂ) ^ 2).re = 1 - y ^ 2 - δ ^ 2 := by
        dsimp [u]; rw [sq, sq]; simp [Complex.mul_re]; ring
      rw [hre]; nlinarith [sq_nonneg δ]
    have hpk : ‖shiftedPoleKernel δ u‖ ≤ 2 := norm_shiftedPoleKernel_one_add_mul_I_le hδ_abs y
    change ‖((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ : ℝ) : ℂ) *
        (((∏ r ∈ q₁, r : ℕ) : ℂ) ^ (-s₁) * ((∏ r ∈ q₂, r : ℕ) : ℂ) ^ (-(conj s₁))) *
        (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ)) *
          ((1 / ((p.1 : ℂ) + 1) ^ (RiemannZeta.critPt t + u)) *
            (1 / ((p.2 : ℂ) + 1) ^ (1 - RiemannZeta.critPt t + u))) *
          Complex.exp (u ^ 2 - (δ : ℂ) ^ 2) * shiftedPoleKernel δ u)‖ ≤ _
    rw [norm_mul, norm_mul (((t / (2 * Real.pi) : ℝ) : ℂ) ^ _ * _ * _),
      norm_mul (((t / (2 * Real.pi) : ℝ) : ℂ) ^ _ * _),
      norm_mul (((t / (2 * Real.pi) : ℝ) : ℂ) ^ _),
      norm_mul (1 / ((p.1 : ℂ) + 1) ^ _), hn1_norm, hn2_norm]
    calc _ ≤ 1 * (t * (((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) *
            (Real.exp 1 * Real.exp (-(y ^ 2))) * 2) :=
          mul_le_mul hM_fac
            (mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_right hpow_t (by positivity))
                hexp_u (norm_nonneg _) (by positivity))
              hpk (norm_nonneg _) (by positivity))
            (by positivity) zero_le_one
      _ = (((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) *
            ((2 * t * Real.exp 1) * Real.exp (-1 * y ^ 2)) := by
          rw [show -(y ^ 2) = -1 * y ^ 2 by ring]; ring
  have hH_eval : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ∀ (p : ℕ × ℕ) (y : ℝ),
      H_qp q₁ q₂ p y =
        let P₁ : ℝ := ((∏ r ∈ q₁, r : ℕ) : ℝ)
        let P₂ : ℝ := ((∏ r ∈ q₂, r : ℕ) : ℝ)
        let m : ℝ := ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)
        let u : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
        ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
            (P₁ * P₂) ^ (-(1 / 2 + δ)) * m ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (((((p.2 : ℝ) + 1) * P₂) / (((p.1 : ℝ) + 1) * P₁) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) *
          (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ)) * (m : ℂ) ^ (-u) *
            Complex.exp (u ^ 2 - (δ : ℂ) ^ 2) * shiftedPoleKernel δ u) := by
    intro q₁ hq₁ q₂ hq₂ p y
    set P₁ : ℝ := ((∏ r ∈ q₁, r : ℕ) : ℝ)
    set P₂ : ℝ := ((∏ r ∈ q₂, r : ℕ) : ℝ)
    set a₁ : ℝ := (p.1 : ℝ) + 1
    set a₂ : ℝ := (p.2 : ℝ) + 1
    set m : ℝ := a₁ * a₂
    set u : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    have hP₁ : 0 < P₁ := by
      dsimp [P₁]; exact_mod_cast prod_pos_of_forall_prime (mem_selbergPrimeSets_iff.mp hq₁).2.1
    have hP₂ : 0 < P₂ := by
      dsimp [P₂]; exact_mod_cast prod_pos_of_forall_prime (mem_selbergPrimeSets_iff.mp hq₂).2.1
    have ha₁ : 0 < a₁ := by dsimp [a₁]; positivity
    have ha₂ : 0 < a₂ := by dsimp [a₂]; positivity
    have hm : 0 < m := mul_pos ha₁ ha₂
    dsimp only [H_qp]
    have hcore : (((∏ r ∈ q₁, r : ℕ) : ℂ) ^ (-s₁) *
          ((∏ r ∈ q₂, r : ℕ) : ℂ) ^ (-(conj s₁))) *
        ((1 / ((p.1 : ℂ) + 1) ^ (RiemannZeta.critPt t + u)) *
          (1 / ((p.2 : ℂ) + 1) ^ (1 - RiemannZeta.critPt t + u))) =
        (((P₁ * P₂) ^ (-(1 / 2 + δ)) * m ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (((a₂ * P₂) / (a₁ * P₁) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) * (m : ℂ) ^ (-u) := by
      rw [show ((∏ r ∈ q₁, r : ℕ) : ℂ) = (P₁ : ℂ) from (Complex.ofReal_natCast _).symm,
        show ((∏ r ∈ q₂, r : ℕ) : ℂ) = (P₂ : ℂ) from (Complex.ofReal_natCast _).symm,
        show ((p.1 : ℂ) + 1) = (a₁ : ℂ) by dsimp [a₁]; push_cast; ring,
        show ((p.2 : ℂ) + 1) = (a₂ : ℂ) by dsimp [a₂]; push_cast; ring,
        one_div, one_div, ← Complex.cpow_neg, ← Complex.cpow_neg,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hP₁.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hP₂.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha₁.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha₂.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne'),
        ← Complex.ofReal_log hP₁.le, ← Complex.ofReal_log hP₂.le,
        ← Complex.ofReal_log ha₁.le, ← Complex.ofReal_log ha₂.le,
        ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hm.le,
        Real.rpow_def_of_pos (mul_pos hP₁ hP₂), Real.rpow_def_of_pos hm,
        Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp]
      simp only [← Complex.exp_add]
      congr 1
      have hlP : Real.log (P₁ * P₂) = Real.log P₁ + Real.log P₂ := Real.log_mul hP₁.ne' hP₂.ne'
      have hlm : Real.log m = Real.log a₁ + Real.log a₂ := Real.log_mul ha₁.ne' ha₂.ne'
      have hlq : Real.log ((a₂ * P₂) / (a₁ * P₁)) =
          Real.log a₂ + Real.log P₂ - Real.log a₁ - Real.log P₁ := by
        rw [Real.log_div (mul_pos ha₂ hP₂).ne' (mul_pos ha₁ hP₁).ne',
          Real.log_mul ha₂.ne' hP₂.ne', Real.log_mul ha₁.ne' hP₁.ne']; ring
      have hcs1 : -(conj s₁) = -((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [s₁]
      rw [hlP, hlm, hlq, hcs1, RiemannZeta.critPt_def]
      dsimp only [s₁]; push_cast; ring
    calc ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ : ℝ) : ℂ) *
            (((∏ r ∈ q₁, r : ℕ) : ℂ) ^ (-s₁) * ((∏ r ∈ q₂, r : ℕ) : ℂ) ^ (-(conj s₁))) *
            (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ)) *
              ((1 / ((p.1 : ℂ) + 1) ^ (RiemannZeta.critPt t + u)) *
                (1 / ((p.2 : ℂ) + 1) ^ (1 - RiemannZeta.critPt t + u))) *
              Complex.exp (u ^ 2 - (δ : ℂ) ^ 2) * shiftedPoleKernel δ u)
        = ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ : ℝ) : ℂ) *
            ((((∏ r ∈ q₁, r : ℕ) : ℂ) ^ (-s₁) * ((∏ r ∈ q₂, r : ℕ) : ℂ) ^ (-(conj s₁))) *
              ((1 / ((p.1 : ℂ) + 1) ^ (RiemannZeta.critPt t + u)) *
                (1 / ((p.2 : ℂ) + 1) ^ (1 - RiemannZeta.critPt t + u)))) *
            (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ)) *
              Complex.exp (u ^ 2 - (δ : ℂ) ^ 2) * shiftedPoleKernel δ u) := by ring
      _ = _ := by rw [hcore]; push_cast; ring
  have hH_int : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ∀ p : ℕ × ℕ, Integrable (H_qp q₁ q₂ p) volume := by
    intro q₁ hq₁ q₂ hq₂ p
    refine (hdom_y.const_mul
      (((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ)))).mono' ?_
      (Eventually.of_forall (hH_norm q₁ hq₁ q₂ hq₂ p))
    have hfun : H_qp q₁ q₂ p = _ := funext (hH_eval q₁ hq₁ q₂ hq₂ p)
    rw [hfun]
    set m : ℝ := ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)
    have hm : 0 < m := by positivity
    have hc1 : Continuous (fun y : ℝ ↦
        ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ))) := by
      have heq : (fun y : ℝ ↦
          ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ))) =
          fun y : ℝ ↦ Complex.exp ((Real.log (t / (2 * Real.pi)) : ℂ) *
            (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ))) := by
        ext y; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
          ← Complex.ofReal_log (by positivity)]
      rw [heq]; fun_prop
    have hc2 : Continuous (fun y : ℝ ↦ (m : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I))) := by
      have heq : (fun y : ℝ ↦ (m : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I))) =
          fun y : ℝ ↦ Complex.exp ((Real.log m : ℂ) * (-((1 : ℂ) + (y : ℂ) * Complex.I))) := by
        ext y; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne'),
          ← Complex.ofReal_log hm.le]
      rw [heq]; fun_prop
    have hc4 : Continuous (fun y : ℝ ↦ shiftedPoleKernel δ ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
      simp_rw [shiftedPoleKernel_def]
      refine continuous_const.mul ((Continuous.inv₀ (by fun_prop) fun y h ↦ ?_).add
        (Continuous.inv₀ (by fun_prop) fun y h ↦ ?_))
      · have := congrArg Complex.re h; simp at this; linarith
      · have := congrArg Complex.re h; simp at this; linarith
    exact (continuous_const.mul (((hc1.mul hc2).mul (by fun_prop)).mul hc4)).aestronglyMeasurable
  have hsum_int : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, Summable (fun p : ℕ × ℕ ↦ ∫ y : ℝ, ‖H_qp q₁ q₂ p y‖) := by
    intro q₁ hq₁ q₂ hq₂
    refine (hsum_32.mul_right I_dy).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hle := integral_mono (hH_int q₁ hq₁ q₂ hq₂ p).norm
      (hdom_y.const_mul (((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ))))
      (hH_norm q₁ hq₁ q₂ hq₂ p)
    rwa [integral_const_mul] at hle
  -- Off-diagonal integral evaluation and summability.
  have hoff_eq : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ∀ p : ℕ × ℕ,
      (p.1 + 1) * (∏ r ∈ q₁, r) ≠ (p.2 + 1) * (∏ r ∈ q₂, r) →
        ((Real.pi⁻¹ : ℝ) : ℂ) * (∫ y : ℝ, H_qp q₁ q₂ p y) =
          mollifiedOffDiagTerm X δ t q₁ q₂ p := by
    intro q₁ hq₁ q₂ hq₂ p hne
    simp_rw [hH_eval q₁ hq₁ q₂ hq₂ p]
    rw [integral_const_mul]
    set P₁ : ℝ := ((∏ r ∈ q₁, r : ℕ) : ℝ)
    set P₂ : ℝ := ((∏ r ∈ q₂, r : ℕ) : ℝ)
    set m : ℝ := ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)
    have hm : 0 < m := by dsimp [m]; positivity
    have hmel := integral_shifted_mellin_m_eq ht_pos hδ0 hδ1 hm
    have hpull : ((Real.pi⁻¹ : ℝ) : ℂ) *
        (((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
            (P₁ * P₂) ^ (-(1 / 2 + δ)) * m ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (((((p.2 : ℝ) + 1) * P₂) / (((p.1 : ℝ) + 1) * P₁) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) *
          ∫ y : ℝ,
            ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ)) *
              (m : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
              Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2 - (δ : ℂ) ^ 2) *
              shiftedPoleKernel δ ((1 : ℂ) + (y : ℂ) * Complex.I)) =
        ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
            (P₁ * P₂) ^ (-(1 / 2 + δ)) * m ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (((((p.2 : ℝ) + 1) * P₂) / (((p.1 : ℝ) + 1) * P₁) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) *
          (((Real.pi⁻¹ : ℝ) : ℂ) * ∫ y : ℝ,
            ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ)) *
              (m : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
              Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2 - (δ : ℂ) ^ 2) *
              shiftedPoleKernel δ ((1 : ℂ) + (y : ℂ) * Complex.I)) := by ring
    rw [hpull, hmel]
    rw [mollifiedOffDiagTerm_of_ne X δ t q₁ q₂ hne]
    have hrp1 : m ^ (-(1 / 2 : ℝ)) * m ^ (-δ) = m ^ (-(1 / 2 + δ)) := by
      rw [← Real.rpow_add hm]; congr 1; ring
    have hrp2 : m ^ (-(1 / 2 : ℝ)) * m ^ δ = m ^ (-(1 / 2 - δ)) := by
      rw [← Real.rpow_add hm]; congr 1; ring
    have halg : selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
          (P₁ * P₂) ^ (-(1 / 2 + δ)) * m ^ (-(1 / 2 : ℝ)) *
          (m ^ (-δ) * cutoffTimeWeight (2 * Real.pi * m * Real.exp (-2 * δ)) t +
            (t / (2 * Real.pi)) ^ (-2 * δ) * m ^ δ *
              cutoffTimeWeight (2 * Real.pi * m * Real.exp (2 * δ)) t) =
        selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
          (P₁ * P₂) ^ (-(1 / 2 + δ)) *
          (m ^ (-(1 / 2 + δ)) *
              cutoffTimeWeight (2 * Real.pi * m * Real.exp (-2 * δ)) t +
            (t / (2 * Real.pi)) ^ (-2 * δ) * m ^ (-(1 / 2 - δ)) *
              cutoffTimeWeight (2 * Real.pi * m * Real.exp (2 * δ)) t) := by
      rw [← hrp1, ← hrp2]; ring
    have hmul_c :
        ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
            (P₁ * P₂) ^ (-(1 / 2 + δ)) * m ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (((m ^ (-δ) * cutoffTimeWeight (2 * Real.pi * m * Real.exp (-2 * δ)) t +
              (t / (2 * Real.pi)) ^ (-2 * δ) * m ^ δ *
                cutoffTimeWeight (2 * Real.pi * m * Real.exp (2 * δ)) t) : ℝ) : ℂ) =
        ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
            (P₁ * P₂) ^ (-(1 / 2 + δ)) *
            (m ^ (-(1 / 2 + δ)) *
                cutoffTimeWeight (2 * Real.pi * m * Real.exp (-2 * δ)) t +
              (t / (2 * Real.pi)) ^ (-2 * δ) * m ^ (-(1 / 2 - δ)) *
                cutoffTimeWeight (2 * Real.pi * m * Real.exp (2 * δ)) t) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, halg]
    dsimp only [P₁, P₂, m] at hmul_c ⊢
    linear_combination
      (((((p.2 : ℝ) + 1) * ((∏ r ∈ q₂, r : ℕ) : ℝ)) /
        (((p.1 : ℝ) + 1) * ((∏ r ∈ q₁, r : ℕ) : ℝ)) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) * hmul_c
  have hsum_off : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q,
      Summable fun p : ℕ × ℕ ↦ ‖mollifiedOffDiagTerm X δ t q₁ q₂ p‖ := by
    intro q₁ hq₁ q₂ hq₂
    refine ((hsum_int q₁ hq₁ q₂ hq₂).mul_left Real.pi⁻¹).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    by_cases h : (p.1 + 1) * (∏ r ∈ q₁, r) = (p.2 + 1) * (∏ r ∈ q₂, r)
    · rw [mollifiedOffDiagTerm_of_diag_eq X δ t q₁ q₂ h, norm_zero]
      exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
    · rw [← hoff_eq q₁ hq₁ q₂ hq₂ p h, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
  refine ⟨hsum_off, ?_⟩
  -- 2. Split each `(q₁, q₂)` integral into diagonal + off-diagonal and evaluate the diagonal.
  let H_diag : Finset ℕ → Finset ℕ → (ℕ × ℕ) → ℝ → ℂ := fun q₁ q₂ p y ↦
    if (p.1 + 1) * (∏ r ∈ q₁, r) = (p.2 + 1) * (∏ r ∈ q₂, r) then H_qp q₁ q₂ p y else 0
  have hslice_eq : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q,
      ((Real.pi⁻¹ : ℝ) : ℂ) *
          (∫ y : ℝ,
            ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ : ℝ) : ℂ) *
              (((∏ r ∈ q₁, r : ℕ) : ℂ) ^ (-s₁) * ((∏ r ∈ q₂, r : ℕ) : ℂ) ^ (-(conj s₁))) *
              shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)) =
        (((Real.pi⁻¹ : ℝ) : ℂ) * ∫ y : ℝ,
          ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ)) *
            riemannZeta (1 + 2 * ((1 : ℂ) + (y : ℂ) * Complex.I)) *
            (((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
                ((∏ p ∈ q₁ ∩ q₂, p : ℕ) : ℝ) ^ (-(1 + 2 * δ)) : ℝ) : ℂ) *
              ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) ^
                (-(1 + (δ : ℂ) + ((1 : ℂ) + (y : ℂ) * Complex.I)))) *
            Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2 - (δ : ℂ) ^ 2) *
            shiftedPoleKernel δ ((1 : ℂ) + (y : ℂ) * Complex.I)) +
          ∑' p : ℕ × ℕ, mollifiedOffDiagTerm X δ t q₁ q₂ p := by
    intro q₁ hq₁ q₂ hq₂
    have htsum_y : ∀ y : ℝ, (∑' p : ℕ × ℕ, H_qp q₁ q₂ p y) =
        ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ : ℝ) : ℂ) *
          (((∏ r ∈ q₁, r : ℕ) : ℂ) ^ (-s₁) * ((∏ r ∈ q₂, r : ℕ) : ℂ) ^ (-(conj s₁))) *
          shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I) := by
      intro y
      set u : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
      have hre1 : (RiemannZeta.critPt t + u).re = 3 / 2 := by
        rw [RiemannZeta.critPt_add_one_add_mul_I]; simp
      have hre2 : (1 - RiemannZeta.critPt t + u).re = 3 / 2 := by
        rw [RiemannZeta.one_sub_critPt_add_one_add_mul_I]; simp
      have hsn : ∀ z : ℂ, z.re = 3 / 2 → Summable (fun n : ℕ ↦ ‖1 / ((n : ℂ) + 1) ^ z‖) :=
        fun z hz ↦ hhas32.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
          rw [one_div, norm_inv,
            show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hz,
            ← Real.rpow_neg (by positivity)]
      dsimp only [H_qp]
      rw [shiftedApproxIntegrand_def]
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by rw [hre1]; norm_num),
        zeta_eq_tsum_one_div_nat_add_one_cpow (by rw [hre2]; norm_num),
        tsum_mul_tsum_of_summable_norm (hsn _ hre1) (hsn _ hre2)]
      simp_rw [← tsum_mul_left, ← tsum_mul_right]
      dsimp only [u]
      rw [← tsum_mul_left]
    have hswap1 := (MeasureTheory.integral_tsum_of_summable_integral_norm
      (hH_int q₁ hq₁ q₂ hq₂) (hsum_int q₁ hq₁ q₂ hq₂)).symm
    simp_rw [htsum_y] at hswap1
    rw [hswap1, ← tsum_mul_left]
    let A_p : ℕ × ℕ → ℂ := fun p ↦ ((Real.pi⁻¹ : ℝ) : ℂ) * ∫ y : ℝ, H_qp q₁ q₂ p y
    let A_dg : ℕ × ℕ → ℂ := fun p ↦ ((Real.pi⁻¹ : ℝ) : ℂ) * ∫ y : ℝ, H_diag q₁ q₂ p y
    have hHd_int : ∀ p : ℕ × ℕ, Integrable (H_diag q₁ q₂ p) volume := fun p ↦ by
      dsimp only [H_diag]
      split_ifs
      · exact hH_int q₁ hq₁ q₂ hq₂ p
      · exact integrable_zero _ _ _
    have hsum_d_int : Summable (fun p : ℕ × ℕ ↦ ∫ y : ℝ, ‖H_diag q₁ q₂ p y‖) :=
      (hsum_int q₁ hq₁ q₂ hq₂).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦
        integral_mono (hHd_int p).norm (hH_int q₁ hq₁ q₂ hq₂ p).norm fun y ↦ by
          dsimp only [H_diag]; split_ifs <;> simp
    have hs_Adg : Summable A_dg := Summable.of_norm
      ((hsum_d_int.mul_left Real.pi⁻¹).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
        dsimp only [A_dg]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity))
    have hs_off_c : Summable (mollifiedOffDiagTerm X δ t q₁ q₂) :=
      Summable.of_norm (hsum_off q₁ hq₁ q₂ hq₂)
    have hA_split : A_p = fun p ↦ A_dg p + mollifiedOffDiagTerm X δ t q₁ q₂ p := by
      ext p
      dsimp only [A_p, A_dg, H_diag]
      by_cases h : (p.1 + 1) * (∏ r ∈ q₁, r) = (p.2 + 1) * (∏ r ∈ q₂, r)
      · simp [h]
      · simp only [h, ↓reduceIte, integral_zero, mul_zero, zero_add]
        exact hoff_eq q₁ hq₁ q₂ hq₂ p h
    change ∑' p : ℕ × ℕ, A_p p = _
    rw [hA_split, (hs_Adg.hasSum.add hs_off_c.hasSum).tsum_eq]
    congr 1
    dsimp only [A_dg]
    rw [tsum_mul_left, MeasureTheory.integral_tsum_of_summable_integral_norm hHd_int hsum_d_int]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    -- Evaluate `∑' p, H_diag q₁ q₂ p y` via coprime factorization `n₁ = (r + 1) * D₂`,
    -- `n₂ = (r + 1) * D₁`.
    have hp1_pr := (mem_selbergPrimeSets_iff.mp hq₁).2.1
    have hp2_pr := (mem_selbergPrimeSets_iff.mp hq₂).2.1
    set D₁ : ℕ := ∏ r ∈ q₁ \ q₂, r
    set D₂ : ℕ := ∏ r ∈ q₂ \ q₁, r
    set G : ℕ := ∏ r ∈ q₁ ∩ q₂, r
    have hD₁_pos : 0 < D₁ :=
      prod_pos_of_forall_prime fun r hr ↦ hp1_pr r (Finset.mem_sdiff.mp hr).1
    have hD₂_pos : 0 < D₂ :=
      prod_pos_of_forall_prime fun r hr ↦ hp2_pr r (Finset.mem_sdiff.mp hr).1
    have hG_pos : 0 < G :=
      prod_pos_of_forall_prime fun r hr ↦ hp1_pr r (Finset.mem_inter.mp hr).1
    have hP₁_fac : ∏ r ∈ q₁, r = D₁ * G := by
      rw [← Finset.prod_union (Finset.disjoint_sdiff_inter q₁ q₂), Finset.sdiff_union_inter]
    have hP₂_fac : ∏ r ∈ q₂, r = D₂ * G := by
      dsimp only [D₂, G]
      rw [← Finset.inter_comm q₂ q₁, ← Finset.prod_union (Finset.disjoint_sdiff_inter q₂ q₁),
        Finset.sdiff_union_inter]
    have hSD_fac : ∏ r ∈ symmDiff q₁ q₂, r = D₁ * D₂ := by
      rw [Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]
    have hcop : Nat.Coprime D₁ D₂ := coprime_prod_sdiff_of_prime hp1_pr hp2_pr
    let bij : ℕ → ℕ × ℕ := fun r ↦ ((r + 1) * D₂ - 1, (r + 1) * D₁ - 1)
    have hbij_inj : Function.Injective bij := by
      intro r₁ r₂ hEq
      have h1 : (r₁ + 1) * D₂ - 1 = (r₂ + 1) * D₂ - 1 := (Prod.mk.inj hEq).1
      have ha : 1 ≤ (r₁ + 1) * D₂ := Nat.mul_pos (Nat.succ_pos _) hD₂_pos
      have hb : 1 ≤ (r₂ + 1) * D₂ := Nat.mul_pos (Nat.succ_pos _) hD₂_pos
      have hm : (r₁ + 1) * D₂ = (r₂ + 1) * D₂ := by omega
      have := Nat.mul_right_cancel hD₂_pos hm
      omega
    have hsupp_d : Function.support (fun p ↦ H_diag q₁ q₂ p y) ⊆ Set.range bij := by
      intro p hp
      rw [Function.mem_support] at hp
      by_cases hEq : (p.1 + 1) * (∏ r ∈ q₁, r) = (p.2 + 1) * (∏ r ∈ q₂, r)
      · rw [hP₁_fac, hP₂_fac, ← mul_assoc, ← mul_assoc] at hEq
        have hcG := Nat.mul_right_cancel hG_pos hEq
        have hdvd : D₂ ∣ D₁ * (p.1 + 1) := ⟨p.2 + 1, by linarith⟩
        obtain ⟨k, hk⟩ := hcop.symm.dvd_of_dvd_mul_left hdvd
        have hk_pos : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · simp at hk
          · exact hk0
        refine ⟨k - 1, ?_⟩
        have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
        have hp1_eq : p.1 + 1 = (k - 1 + 1) * D₂ := by rw [hk1, mul_comm]; exact hk
        have hp2_mul : (p.2 + 1) * D₂ = ((k - 1 + 1) * D₁) * D₂ := by
          calc (p.2 + 1) * D₂ = (p.1 + 1) * D₁ := hcG.symm
            _ = ((k - 1 + 1) * D₂) * D₁ := by rw [hp1_eq]
            _ = ((k - 1 + 1) * D₁) * D₂ := by ring
        have hp2_eq : p.2 + 1 = (k - 1 + 1) * D₁ := Nat.mul_right_cancel hD₂_pos hp2_mul
        exact Prod.ext (by dsimp [bij]; omega) (by dsimp [bij]; omega)
      · exact False.elim (hp (by simp [H_diag, hEq]))
    rw [← hbij_inj.tsum_eq (f := fun p ↦ H_diag q₁ q₂ p y) hsupp_d]
    set u : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    have hbij_val : ∀ r : ℕ, H_diag q₁ q₂ (bij r) y =
        ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ)) *
          (1 / ((r : ℂ) + 1) ^ (1 + 2 * u)) *
          (((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
              ((∏ p ∈ q₁ ∩ q₂, p : ℕ) : ℝ) ^ (-(1 + 2 * δ)) : ℝ) : ℂ) *
            ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) ^ (-(1 + (δ : ℂ) + u))) *
          Complex.exp (u ^ 2 - (δ : ℂ) ^ 2) * shiftedPoleKernel δ u := by
      intro r
      have ha1_pos : 1 ≤ (r + 1) * D₂ := Nat.mul_pos (Nat.succ_pos _) hD₂_pos
      have ha2_pos : 1 ≤ (r + 1) * D₁ := Nat.mul_pos (Nat.succ_pos _) hD₁_pos
      have hdiag_true : ((bij r).1 + 1) * (∏ k ∈ q₁, k) = ((bij r).2 + 1) * (∏ k ∈ q₂, k) := by
        dsimp only [bij]
        rw [Nat.sub_add_cancel ha1_pos, Nat.sub_add_cancel ha2_pos, hP₁_fac, hP₂_fac]
        ring
      dsimp only [H_diag]
      simp only [hdiag_true, ↓reduceIte]
      rw [hH_eval q₁ hq₁ q₂ hq₂ (bij r) y]
      dsimp only
      set R1 : ℝ := (r : ℝ) + 1
      have hR1 : 0 < R1 := by dsimp [R1]; positivity
      have hD₁_r : 0 < (D₁ : ℝ) := by exact_mod_cast hD₁_pos
      have hD₂_r : 0 < (D₂ : ℝ) := by exact_mod_cast hD₂_pos
      have hG_r : 0 < (G : ℝ) := by exact_mod_cast hG_pos
      have hb1_r : (((bij r).1 : ℝ) + 1) = R1 * (D₂ : ℝ) := by
        dsimp only [bij, R1]
        have : (((r + 1) * D₂ - 1 : ℕ) : ℝ) + 1 = (((r + 1) * D₂ - 1 + 1 : ℕ) : ℝ) := by
          push_cast; rfl
        rw [this, Nat.sub_add_cancel ha1_pos]; push_cast; ring
      have hb2_r : (((bij r).2 : ℝ) + 1) = R1 * (D₁ : ℝ) := by
        dsimp only [bij, R1]
        have : (((r + 1) * D₁ - 1 : ℕ) : ℝ) + 1 = (((r + 1) * D₁ - 1 + 1 : ℕ) : ℝ) := by
          push_cast; rfl
        rw [this, Nat.sub_add_cancel ha2_pos]; push_cast; ring
      have hP₁_r : ((∏ k ∈ q₁, k : ℕ) : ℝ) = (D₁ : ℝ) * (G : ℝ) := by
        rw [hP₁_fac]; push_cast; rfl
      have hP₂_r : ((∏ k ∈ q₂, k : ℕ) : ℝ) = (D₂ : ℝ) * (G : ℝ) := by
        rw [hP₂_fac]; push_cast; rfl
      have hSD_c : ((∏ k ∈ symmDiff q₁ q₂, k : ℕ) : ℂ) = (((D₁ : ℝ) * (D₂ : ℝ) : ℝ) : ℂ) := by
        rw [hSD_fac]; push_cast; rfl
      have hratio1 : ((R1 * (D₁ : ℝ)) * ((D₂ : ℝ) * (G : ℝ))) /
          ((R1 * (D₂ : ℝ)) * ((D₁ : ℝ) * (G : ℝ))) = (1 : ℝ) := by
        field_simp [hR1.ne', hD₁_r.ne', hD₂_r.ne', hG_r.ne']
      rw [hb1_r, hb2_r, hP₁_r, hP₂_r, hratio1, Complex.ofReal_one, Complex.one_cpow, mul_one,
        hSD_c, show (1 : ℂ) + (y : ℂ) * Complex.I = u from rfl]
      have hpow_id : ((((D₁ : ℝ) * (G : ℝ) * ((D₂ : ℝ) * (G : ℝ))) ^ (-(1 / 2 + δ)) *
            (R1 * (D₂ : ℝ) * (R1 * (D₁ : ℝ))) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (((R1 * (D₂ : ℝ) * (R1 * (D₁ : ℝ)) : ℝ) : ℂ) ^ (-u)) =
          (1 / ((r : ℂ) + 1) ^ (1 + 2 * u)) *
            ((((G : ℝ) ^ (-(1 + 2 * δ)) : ℝ) : ℂ) *
              (((D₁ : ℝ) * (D₂ : ℝ) : ℝ) : ℂ) ^ (-(1 + (δ : ℂ) + u))) := by
        rw [show ((r : ℂ) + 1) = (R1 : ℂ) by dsimp [R1]; push_cast; ring,
          one_div ((R1 : ℂ) ^ (1 + 2 * u)), ← Complex.cpow_neg,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hR1.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
          ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hR1.le,
          ← Complex.ofReal_log (by positivity),
          Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
          Real.rpow_def_of_pos hG_r,
          Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_exp,
          ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        have hl1 : Real.log ((D₁ : ℝ) * (G : ℝ) * ((D₂ : ℝ) * (G : ℝ))) =
            Real.log D₁ + Real.log D₂ + 2 * Real.log G := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul hD₁_r.ne' hG_r.ne', Real.log_mul hD₂_r.ne' hG_r.ne']; ring
        have hl2 : Real.log (R1 * (D₂ : ℝ) * (R1 * (D₁ : ℝ))) =
            2 * Real.log R1 + Real.log D₁ + Real.log D₂ := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul hR1.ne' hD₂_r.ne', Real.log_mul hR1.ne' hD₁_r.ne']; ring
        have hl3 : Real.log ((D₁ : ℝ) * (D₂ : ℝ)) = Real.log D₁ + Real.log D₂ :=
          Real.log_mul hD₁_r.ne' hD₂_r.ne'
        rw [hl1, hl2, hl3]; push_cast; ring
      have hG_def : ((∏ p ∈ q₁ ∩ q₂, p : ℕ) : ℝ) = (G : ℝ) := rfl
      rw [hG_def]
      calc ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
              ((D₁ : ℝ) * (G : ℝ) * ((D₂ : ℝ) * (G : ℝ))) ^ (-(1 / 2 + δ)) *
              (R1 * (D₂ : ℝ) * (R1 * (D₁ : ℝ))) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ)) *
              (((R1 * (D₂ : ℝ) * (R1 * (D₁ : ℝ)) : ℝ) : ℂ) ^ (-u)) *
              Complex.exp (u ^ 2 - (δ : ℂ) ^ 2) * shiftedPoleKernel δ u)
          = ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ : ℝ) : ℂ) *
              (((((D₁ : ℝ) * (G : ℝ) * ((D₂ : ℝ) * (G : ℝ))) ^ (-(1 / 2 + δ)) *
                  (R1 * (D₂ : ℝ) * (R1 * (D₁ : ℝ))) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                (((R1 * (D₂ : ℝ) * (R1 * (D₁ : ℝ)) : ℝ) : ℂ) ^ (-u))) *
              (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ)) *
                Complex.exp (u ^ 2 - (δ : ℂ) ^ 2) * shiftedPoleKernel δ u) := by
              push_cast; ring
        _ = _ := by rw [hpow_id]; push_cast; ring
    simp_rw [hbij_val]
    have hre_12u : (1 + 2 * u).re = 3 := by simp [u]; norm_num
    dsimp only [G]
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (s := 1 + 2 * u) (by rw [hre_12u]; norm_num)]
    simp_rw [← tsum_mul_left, ← tsum_mul_right]
  -- 3. Sum `hslice_eq` over `q₁, q₂ ∈ Q` and combine with `hsh` and `hdg`.
  have hM_sq_le : ‖selbergMollifierPoly X δ s₁‖ ^ 2 ≤ 4 * X := by
    have hle := norm_selbergMollifierPoly_le_two_mul_sqrt_of_half_le_re
      (by linarith : 1 ≤ X) hδ0.le (z := s₁) (by simp [s₁]; linarith)
    calc ‖selbergMollifierPoly X δ s₁‖ ^ 2
        ≤ (2 * √X) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = 4 * X := by rw [mul_pow, Real.sq_sqrt hX_pos.le]; ring
  have hint_app := integrable_shiftedApproxIntegrand_one ht_pos hδ_abs
  have hM_expand : (((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re *
      ‖selbergMollifierPoly X δ s₁‖ ^ 2 =
      (∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
        ((Real.pi⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ,
            ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ : ℝ) : ℂ) *
              (((∏ r ∈ q₁, r : ℕ) : ℂ) ^ (-s₁) * ((∏ r ∈ q₂, r : ℕ) : ℂ) ^ (-(conj s₁))) *
              shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re := by
    have hnorm_c : ((‖selbergMollifierPoly X δ s₁‖ ^ 2 : ℝ) : ℂ) =
        ∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
          ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ : ℝ) : ℂ) *
            (((∏ r ∈ q₁, r : ℕ) : ℂ) ^ (-s₁) * ((∏ r ∈ q₂, r : ℕ) : ℂ) ^ (-(conj s₁))) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', selbergMollifierPoly_def, map_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
      have hpos2 : 0 < ((∏ r ∈ q₂, r : ℕ) : ℝ) := by
        exact_mod_cast prod_pos_of_forall_prime (mem_selbergPrimeSets_iff.mp hq₂).2.1
      have hconj_p : conj (((∏ r ∈ q₂, r : ℕ) : ℂ) ^ (-s₁)) =
          ((∏ r ∈ q₂, r : ℕ) : ℂ) ^ (-(conj s₁)) := by
        rw [show ((∏ r ∈ q₂, r : ℕ) : ℂ) = (((∏ r ∈ q₂, r : ℕ) : ℝ) : ℂ) from
          (Complex.ofReal_natCast _).symm,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos2.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos2.ne'),
          ← Complex.ofReal_log hpos2.le, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
          map_neg]
      rw [map_mul, Complex.conj_ofReal, hconj_p]
      push_cast; ring
    rw [mul_comm, ← Complex.re_ofReal_mul, hnorm_c, Finset.sum_mul]
    congr 1
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  -- Combine diagonal integrals over `Q × Q`.
  have hsum_slices : (∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
        ((Real.pi⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ,
            ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ : ℝ) : ℂ) *
              (((∏ r ∈ q₁, r : ℕ) : ℂ) ^ (-s₁) * ((∏ r ∈ q₂, r : ℕ) : ℂ) ^ (-(conj s₁))) *
              shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re =
      (((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ,
          ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ)) *
            riemannZeta (1 + 2 * ((1 : ℂ) + (y : ℂ) * Complex.I)) *
            (∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
              ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
                  ((∏ p ∈ q₁ ∩ q₂, p : ℕ) : ℝ) ^ (-(1 + 2 * δ)) : ℝ) : ℂ) *
                ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) ^
                  (-(1 + (δ : ℂ) + ((1 : ℂ) + (y : ℂ) * Complex.I)))) *
            Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2 - (δ : ℂ) ^ 2) *
            shiftedPoleKernel δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re +
        ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, (∑' p : ℕ × ℕ, mollifiedOffDiagTerm X δ t q₁ q₂ p).re := by
    have hcongr_s : (∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
        ((Real.pi⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ,
            ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ : ℝ) : ℂ) *
              (((∏ r ∈ q₁, r : ℕ) : ℂ) ^ (-s₁) * ((∏ r ∈ q₂, r : ℕ) : ℂ) ^ (-(conj s₁))) *
              shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)) =
        (∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
          ((Real.pi⁻¹ : ℝ) : ℂ) * ∫ y : ℝ,
            ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ)) *
              riemannZeta (1 + 2 * ((1 : ℂ) + (y : ℂ) * Complex.I)) *
              (((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
                  ((∏ p ∈ q₁ ∩ q₂, p : ℕ) : ℝ) ^ (-(1 + 2 * δ)) : ℝ) : ℂ) *
                ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) ^
                  (-(1 + (δ : ℂ) + ((1 : ℂ) + (y : ℂ) * Complex.I)))) *
              Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2 - (δ : ℂ) ^ 2) *
              shiftedPoleKernel δ ((1 : ℂ) + (y : ℂ) * Complex.I)) +
        ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, ∑' p : ℕ × ℕ, mollifiedOffDiagTerm X δ t q₁ q₂ p := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.sum_congr rfl fun q₂ hq₂ ↦
        hslice_eq q₁ hq₁ q₂ hq₂
    rw [hcongr_s, Complex.add_re]
    congr 1
    · simp_rw [← Finset.mul_sum]
      congr 2
      -- Exchange `∑ q₁ ∈ Q, ∑ q₂ ∈ Q` with `∫ y : ℝ`.
      have hint_term : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, Integrable (fun y : ℝ ↦
          ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ)) *
            riemannZeta (1 + 2 * ((1 : ℂ) + (y : ℂ) * Complex.I)) *
            (((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
                ((∏ p ∈ q₁ ∩ q₂, p : ℕ) : ℝ) ^ (-(1 + 2 * δ)) : ℝ) : ℂ) *
              ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) ^
                (-(1 + (δ : ℂ) + ((1 : ℂ) + (y : ℂ) * Complex.I)))) *
            Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2 - (δ : ℂ) ^ 2) *
            shiftedPoleKernel δ ((1 : ℂ) + (y : ℂ) * Complex.I)) volume := by
        intro q₁ hq₁ q₂ hq₂
        -- Identical to `(∫ y, H_diag q₁ q₂ p y)` swapped; verify directly by Gaussian domination:
        have hdom_q : Integrable
            (fun y : ℝ ↦ (4 * t * (riemannZeta 3).re * Real.exp 1) * Real.exp (-1 * y ^ 2))
            volume := (integrable_exp_neg_mul_sq one_pos).const_mul _
        have hhas3 : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-3 : ℝ)) (riemannZeta 3).re := by
          simpa using TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 3) (by norm_num)
        have hζ3_le : ∀ y : ℝ,
            ‖riemannZeta (1 + 2 * ((1 : ℂ) + (y : ℂ) * Complex.I))‖ ≤ (riemannZeta 3).re := by
          intro y
          set z : ℂ := 1 + 2 * ((1 : ℂ) + (y : ℂ) * Complex.I)
          have hz_re : z.re = 3 := by simp [z]; norm_num
          rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by rw [hz_re]; norm_num)]
          have ht3 : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ z‖ ≤ ((n : ℝ) + 1) ^ (-3 : ℝ) := fun n ↦ by
            rw [one_div, norm_inv,
              show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hz_re,
              ← Real.rpow_neg (by positivity)]
          have hsn := hhas3.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ht3
          exact (norm_tsum_le_tsum_norm hsn).trans
            ((Summable.tsum_le_tsum ht3 hsn hhas3.summable).trans_eq hhas3.tsum_eq)
        have hp1 := (mem_selbergPrimeSets_iff.mp hq₁).2.1
        have hp2 := (mem_selbergPrimeSets_iff.mp hq₂).2.1
        have hpos_s : 1 ≤ ∏ p ∈ symmDiff q₁ q₂, p := prod_pos_of_forall_prime fun p hp ↦ by
          rcases Finset.mem_symmDiff.mp hp with ⟨h, _⟩ | ⟨h, _⟩
          · exact hp1 p h
          · exact hp2 p h
        have hpos_i : 1 ≤ ∏ p ∈ q₁ ∩ q₂, p :=
          prod_pos_of_forall_prime fun p hp ↦ hp1 p (Finset.mem_inter.mp hp).1
        have hcont_q : Continuous (fun y : ℝ ↦
            ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ)) *
              riemannZeta (1 + 2 * ((1 : ℂ) + (y : ℂ) * Complex.I)) *
              (((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
                  ((∏ p ∈ q₁ ∩ q₂, p : ℕ) : ℝ) ^ (-(1 + 2 * δ)) : ℝ) : ℂ) *
                ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) ^
                  (-(1 + (δ : ℂ) + ((1 : ℂ) + (y : ℂ) * Complex.I)))) *
              Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2 - (δ : ℂ) ^ 2) *
              shiftedPoleKernel δ ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
          have hc1 : Continuous (fun y : ℝ ↦
              ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ))) := by
            have heq : (fun y : ℝ ↦
                ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ))) =
                fun y : ℝ ↦ Complex.exp ((Real.log (t / (2 * Real.pi)) : ℂ) *
                  (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ))) := by
              ext y; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
                ← Complex.ofReal_log (by positivity)]
            rw [heq]; fun_prop
          have hc2 : Continuous (fun y : ℝ ↦
              riemannZeta (1 + 2 * ((1 : ℂ) + (y : ℂ) * Complex.I))) :=
            continuous_iff_continuousAt.mpr fun y ↦
              ((differentiableAt_riemannZeta (by
                intro h; have := congrArg Complex.re h; simp at this)).continuousAt).comp
                (f := fun v : ℝ ↦ 1 + 2 * ((1 : ℂ) + (v : ℂ) * Complex.I)) (by fun_prop)
          have hc3 : Continuous (fun y : ℝ ↦
              ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) ^
                (-(1 + (δ : ℂ) + ((1 : ℂ) + (y : ℂ) * Complex.I)))) := by
            have hne : ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (by omega)
            have heq : (fun y : ℝ ↦ ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) ^
                (-(1 + (δ : ℂ) + ((1 : ℂ) + (y : ℂ) * Complex.I)))) =
                fun y : ℝ ↦ Complex.exp (Complex.log ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) *
                  (-(1 + (δ : ℂ) + ((1 : ℂ) + (y : ℂ) * Complex.I)))) := by
              ext y; rw [Complex.cpow_def_of_ne_zero hne]
            rw [heq]; fun_prop
          have hc5 : Continuous
              (fun y : ℝ ↦ shiftedPoleKernel δ ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
            simp_rw [shiftedPoleKernel_def]
            refine continuous_const.mul ((Continuous.inv₀ (by fun_prop) fun y h ↦ ?_).add
              (Continuous.inv₀ (by fun_prop) fun y h ↦ ?_))
            · have := congrArg Complex.re h; simp at this; linarith
            · have := congrArg Complex.re h; simp at this; linarith
          exact ((((hc1.mul hc2).mul (continuous_const.mul hc3)).mul (by fun_prop)).mul hc5)
        refine hdom_q.mono' hcont_q.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
        set u : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
        have hpow_t : ‖((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ))‖ ≤ t := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
            show (u - (δ : ℂ)).re = 1 - δ by simp [u] ]
          calc (t / (2 * Real.pi)) ^ (1 - δ)
              ≤ (t / (2 * Real.pi)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le
                  (by rw [one_le_div (by positivity)]; linarith [Real.pi_lt_four]) (by linarith)
            _ ≤ t := by
                rw [Real.rpow_one]
                exact div_le_self ht_pos.le (by linarith [Real.two_le_pi])
        have hq_le1 : ‖(((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
              ((∏ p ∈ q₁ ∩ q₂, p : ℕ) : ℝ) ^ (-(1 + 2 * δ)) : ℝ) : ℂ) *
            ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) ^ (-(1 + (δ : ℂ) + u)))‖ ≤ 1 := by
          set Gi : ℝ := ((∏ p ∈ q₁ ∩ q₂, p : ℕ) : ℝ)
          set Gs : ℝ := ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℝ)
          have hGi1 : 1 ≤ Gi := by dsimp [Gi]; exact_mod_cast hpos_i
          have hGs1 : 1 ≤ Gs := by dsimp [Gs]; exact_mod_cast hpos_s
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
            show ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) = (Gs : ℂ) from
              (Complex.ofReal_natCast _).symm,
            Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
          have hw1 := abs_selbergMollifierWeight_le_one (X := X) (by linarith) hδ0.le q₁
          have hw2 := abs_selbergMollifierWeight_le_one (X := X) (by linarith) hδ0.le q₂
          have h1 : |Gi ^ (-(1 + 2 * δ))| ≤ 1 := by
            rw [abs_of_pos (by positivity)]
            exact Real.rpow_le_one_of_one_le_of_nonpos hGi1 (by linarith)
          have h2 : Gs ^ (-(1 + (δ : ℂ) + u)).re ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hGs1 (by simp [u]; linarith)
          calc _ ≤ 1 * 1 * 1 * 1 :=
                mul_le_mul (mul_le_mul (mul_le_mul hw1 hw2 (abs_nonneg _) zero_le_one)
                  h1 (abs_nonneg _) (by positivity)) h2 (by positivity) (by positivity)
            _ = 1 := by ring
        have hexp_u : ‖Complex.exp (u ^ 2 - (δ : ℂ) ^ 2)‖ ≤ Real.exp 1 * Real.exp (-(y ^ 2)) := by
          rw [Complex.norm_exp, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hre : (u ^ 2 - (δ : ℂ) ^ 2).re = 1 - y ^ 2 - δ ^ 2 := by
            dsimp [u]; rw [sq, sq]; simp [Complex.mul_re]; ring
          rw [hre]; nlinarith [sq_nonneg δ]
        have hpk := norm_shiftedPoleKernel_one_add_mul_I_le hδ_abs y
        have hζ3_nn : 0 ≤ (riemannZeta 3).re := (norm_nonneg _).trans (hζ3_le 0)
        rw [norm_mul, norm_mul, norm_mul, norm_mul]
        calc _ ≤ t * (riemannZeta 3).re * 1 * (Real.exp 1 * Real.exp (-(y ^ 2))) * 2 :=
              mul_le_mul
                (mul_le_mul
                  (mul_le_mul (mul_le_mul hpow_t (hζ3_le y) (norm_nonneg _) ht_pos.le)
                    hq_le1 (norm_nonneg _) (by positivity))
                  hexp_u (norm_nonneg _) (by positivity))
                hpk (norm_nonneg _) (by positivity)
          _ = 2 * (t * (riemannZeta 3).re * Real.exp 1 * Real.exp (-1 * y ^ 2)) := by
              rw [show -(y ^ 2) = -1 * y ^ 2 by ring]; ring
          _ ≤ (4 * t * (riemannZeta 3).re * Real.exp 1) * Real.exp (-1 * y ^ 2) := by
              have hprod_nn : 0 ≤ t * (riemannZeta 3).re * Real.exp 1 * Real.exp (-1 * y ^ 2) := by
                positivity
              linarith
      let f_q : Finset ℕ → Finset ℕ → ℝ → ℂ := fun q₁ q₂ y ↦
        ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ)) *
          riemannZeta (1 + 2 * ((1 : ℂ) + (y : ℂ) * Complex.I)) *
          (((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
              ((∏ p ∈ q₁ ∩ q₂, p : ℕ) : ℝ) ^ (-(1 + 2 * δ)) : ℝ) : ℂ) *
            ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) ^
              (-(1 + (δ : ℂ) + ((1 : ℂ) + (y : ℂ) * Complex.I)))) *
          Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2 - (δ : ℂ) ^ 2) *
          shiftedPoleKernel δ ((1 : ℂ) + (y : ℂ) * Complex.I)
      have hswap_q1 : (∑ q₁ ∈ Q, ∑ q₂ ∈ Q, ∫ y : ℝ, f_q q₁ q₂ y) =
          ∑ q₁ ∈ Q, ∫ y : ℝ, ∑ q₂ ∈ Q, f_q q₁ q₂ y :=
        Finset.sum_congr rfl fun q₁ hq₁ ↦
          (integral_finsetSum Q fun q₂ hq₂ ↦ hint_term q₁ hq₁ q₂ hq₂).symm
      have hswap_q2 : (∑ q₁ ∈ Q, ∫ y : ℝ, ∑ q₂ ∈ Q, f_q q₁ q₂ y) =
          ∫ y : ℝ, ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, f_q q₁ q₂ y :=
        (integral_finsetSum Q fun q₁ hq₁ ↦
          integrable_finsetSum Q fun q₂ hq₂ ↦ hint_term q₁ hq₁ q₂ hq₂).symm
      change (∑ q₁ ∈ Q, ∑ q₂ ∈ Q, ∫ y : ℝ, f_q q₁ q₂ y) = _
      rw [hswap_q1, hswap_q2]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [f_q]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
    · simp only [Complex.re_sum]
  have hζ_le : ‖riemannZeta s₁‖ ^ 2 ≤
      (((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re +
        C_sh / t := by
    have h := (le_abs_self _).trans (hsh t δ ht hδ0 hδ1)
    linarith
  have hmul_le : ‖riemannZeta s₁ * selbergMollifierPoly X δ s₁‖ ^ 2 ≤
      (((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re *
        ‖selbergMollifierPoly X δ s₁‖ ^ 2 +
      (C_sh / t) * (4 * X) := by
    rw [norm_mul, mul_pow]
    calc ‖riemannZeta s₁‖ ^ 2 * ‖selbergMollifierPoly X δ s₁‖ ^ 2
        ≤ ((((Real.pi⁻¹ : ℝ) : ℂ) *
            ∫ y : ℝ, shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re +
            C_sh / t) * ‖selbergMollifierPoly X δ s₁‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hζ_le (sq_nonneg _)
      _ = (((Real.pi⁻¹ : ℝ) : ℂ) *
            ∫ y : ℝ, shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re *
            ‖selbergMollifierPoly X δ s₁‖ ^ 2 +
          (C_sh / t) * ‖selbergMollifierPoly X δ s₁‖ ^ 2 := add_mul _ _ _
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hM_sq_le (by positivity))
  rw [hM_expand, hsum_slices] at hmul_le
  have hdg_le := hdg X δ t hX hδ0 hδ1 hXδ ht
  have herr_le : (C_sh / t) * (4 * X) + C_dg * X ^ 2 * t ^ (-(3 / 8 : ℝ)) ≤
      C_pt * (X / t + X ^ 2 * t ^ (-(3 / 8 : ℝ))) := by
    have h1 : 4 * C_sh ≤ C_pt := (le_max_left _ _).trans (by dsimp [C_pt]; linarith)
    have h2 : C_dg ≤ C_pt := (le_max_right _ _).trans (by dsimp [C_pt]; linarith)
    have hXt : 0 ≤ X / t := by positivity
    have hXt2 : 0 ≤ X ^ 2 * t ^ (-(3 / 8 : ℝ)) := by positivity
    have heq1 : (C_sh / t) * (4 * X) = (4 * C_sh) * (X / t) := by ring
    rw [heq1, mul_assoc C_dg, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 hXt)
      (mul_le_mul_of_nonneg_right h2 hXt2)
  linarith

end PaperLib.LSeries
