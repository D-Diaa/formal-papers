/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BarrierEstimates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fractional Barrier Profiles and Regularized Hilbert Linearity

Provides linearity lemmas for `regHilbertDeriv`, elementary window-shift tail integral bounds
`abs_tail_integral_le` / `abs_tail_integral_right_le`, and the symmetric fractional barrier
`barrG` / `barrierFn` (`c_b * (fracBarrierL yL' t + fracBarrierR yR' t) / stdSemicircleDensity t`)
with:
- Positivity on `(yL', yR') ∩ (-2, 2)`,
- `C³` derivative chains `hasDerivAt_barrG_chain` and `hasDerivAt_barrierFn_chain`,
- Relative derivative bounds `barrG_rel_deriv_bounds` (`1/4`, `5/16`, `45/64`),
- Wall-compatibility ratio bound `abs_barrierDeriv_le_mul_barrierFn`,
- Exact `continuumOp` lower bound
  `c_b * (π / 4) * ((x - yL')^(-5/4) + (yR' - x)^(-5/4)) ≤ continuumOp s_L s_R b b' x`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability Topology

namespace ProbabilityTheory

/-! ### 1. Linearity helpers for `regHilbertDeriv` -/

/-- Scaling property of `regHilbertDeriv` for any real scalar `c`. -/
theorem regHilbertDeriv_const_mul (s_L s_R x c : ℝ) (g g' : ℝ → ℝ) :
    regHilbertDeriv s_L s_R (fun t ↦ c * g t) (fun t ↦ c * g' t) x =
      c * regHilbertDeriv s_L s_R g g' x := by
  rw [regHilbertDeriv_def, regHilbertDeriv_def, quadDiffInt_def, quadDiffInt_def]
  have h1 : (∫ t in s_L..s_R, (c * g x - c * g t - (c * g' x) * (x - t)) / (x - t) ^ 2) =
      c * ∫ t in s_L..s_R, (g x - g t - g' x * (x - t)) / (x - t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [h1]; ring

/-- Additivity of `regHilbertDeriv` when both quadratic-difference integrands are integrable. -/
theorem regHilbertDeriv_add {s_L s_R x : ℝ} {g₁ g₁' g₂ g₂' : ℝ → ℝ}
    (h1 : IntervalIntegrable (fun t ↦ (g₁ x - g₁ t - g₁' x * (x - t)) / (x - t) ^ 2)
      volume s_L s_R)
    (h2 : IntervalIntegrable (fun t ↦ (g₂ x - g₂ t - g₂' x * (x - t)) / (x - t) ^ 2)
      volume s_L s_R) :
    regHilbertDeriv s_L s_R (fun t ↦ g₁ t + g₂ t) (fun t ↦ g₁' t + g₂' t) x =
      regHilbertDeriv s_L s_R g₁ g₁' x + regHilbertDeriv s_L s_R g₂ g₂' x := by
  rw [regHilbertDeriv_def, regHilbertDeriv_def, regHilbertDeriv_def,
    quadDiffInt_def, quadDiffInt_def, quadDiffInt_def]
  have hcongr : (∫ t in s_L..s_R,
      ((g₁ x + g₂ x) - (g₁ t + g₂ t) - (g₁' x + g₂' x) * (x - t)) / (x - t) ^ 2) =
      (∫ t in s_L..s_R, (g₁ x - g₁ t - g₁' x * (x - t)) / (x - t) ^ 2) +
      (∫ t in s_L..s_R, (g₂ x - g₂ t - g₂' x * (x - t)) / (x - t) ^ 2) := by
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hcongr]; ring

/-- Finite-sum linearity of `regHilbertDeriv`. -/
theorem regHilbertDeriv_finset_sum {ι : Type*} (S : Finset ι) {s_L s_R x : ℝ}
    (g g' : ι → ℝ → ℝ)
    (hint : ∀ i ∈ S, IntervalIntegrable
      (fun t ↦ (g i x - g i t - g' i x * (x - t)) / (x - t) ^ 2) volume s_L s_R) :
    regHilbertDeriv s_L s_R (fun t ↦ ∑ i ∈ S, g i t) (fun t ↦ ∑ i ∈ S, g' i t) x =
      ∑ i ∈ S, regHilbertDeriv s_L s_R (g i) (g' i) x := by
  induction S using Finset.cons_induction with
  | empty => simp [regHilbertDeriv_def, quadDiffInt_def]
  | @cons a S ha ih =>
    have ha_int := hint a (Finset.mem_cons_self a S)
    have hS_int : ∀ i ∈ S, IntervalIntegrable
        (fun t ↦ (g i x - g i t - g' i x * (x - t)) / (x - t) ^ 2) volume s_L s_R :=
      fun i hi ↦ hint i (Finset.mem_cons_of_mem hi)
    have hsum_int : IntervalIntegrable
        (fun t ↦ ((∑ i ∈ S, g i x) - (∑ i ∈ S, g i t) - (∑ i ∈ S, g' i x) * (x - t)) /
          (x - t) ^ 2) volume s_L s_R := by
      have h1 := IntervalIntegrable.sum (s := S) hS_int
      have heq : (∑ i ∈ S, fun t ↦ (g i x - g i t - g' i x * (x - t)) / (x - t) ^ 2) =
          fun t ↦ ((∑ i ∈ S, g i x) - (∑ i ∈ S, g i t) -
            (∑ i ∈ S, g' i x) * (x - t)) / (x - t) ^ 2 := by
        ext t
        rw [Finset.sum_apply, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul]
      exact heq ▸ h1
    have hf1 : (fun t ↦ ∑ i ∈ Finset.cons a S ha, g i t) =
        fun t ↦ g a t + ∑ i ∈ S, g i t := by ext t; exact Finset.sum_cons ha
    have hf2 : (fun t ↦ ∑ i ∈ Finset.cons a S ha, g' i t) =
        fun t ↦ g' a t + ∑ i ∈ S, g' i t := by ext t; exact Finset.sum_cons ha
    rw [hf1, hf2, regHilbertDeriv_add ha_int hsum_int, Finset.sum_cons ha, ih hS_int]

/-! ### 2. Window-shift tail integral bounds -/

/-- Left-side tail integral bound: for `a ≤ b < x` and `|g| ≤ M` on `[a, b]`,
`|∫_a^b g(t) / (x - t)²| ≤ M * (b - a) / ((x - b) * (x - a))`. -/
theorem abs_tail_integral_le {a b x M : ℝ} (hab : a ≤ b) (hbx : b < x) (_hM : 0 ≤ M)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b)
    (hg_bd : ∀ t ∈ Icc a b, |g t| ≤ M) :
    |∫ t in a..b, g t / (x - t) ^ 2| ≤ M * (b - a) / ((x - b) * (x - a)) := by
  have hc_inv2 : ContinuousOn (fun t : ℝ ↦ ((x - t) ^ 2)⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact ((continuousOn_const.sub continuousOn_id).pow 2).inv₀ fun t ht ↦
      pow_ne_zero 2 (by dsimp; linarith only [ht.2, hbx])
  have hi_g2 : IntervalIntegrable (fun t ↦ g t / (x - t) ^ 2) volume a b := by
    simpa [div_eq_mul_inv] using hg.mul_continuousOn hc_inv2
  have hi_inv2 : IntervalIntegrable (fun t : ℝ ↦ 1 / (x - t) ^ 2) volume a b :=
    (continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) fun t ht ↦
      pow_ne_zero 2 (by dsimp; linarith only [ht.2, hbx])).intervalIntegrable_of_Icc hab
  have h1 : ∫ t in a..b, 1 / (x - t) ^ 2 = (b - a) / ((x - b) * (x - a)) := by
    have hftc : ∫ t in a..b, 1 / (x - t) ^ 2 = 1 / (x - b) - 1 / (x - a) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r ↦ 1 / (x - r)) ?_ hi_inv2
      intro t ht; rw [uIcc_of_le hab] at ht
      have hne : x - t ≠ 0 := by linarith only [ht.2, hbx]
      exact ((hasDerivAt_const t (1 : ℝ)).div
        (by simpa using (hasDerivAt_id t).const_sub x) hne).congr_deriv (by ring)
    rw [hftc]
    have hxb : x - b ≠ 0 := (sub_pos.mpr hbx).ne'
    have hxa : x - a ≠ 0 := (sub_pos.mpr (lt_of_le_of_lt hab hbx)).ne'
    field_simp [hxb, hxa]; ring
  calc |∫ t in a..b, g t / (x - t) ^ 2|
      ≤ ∫ t in a..b, |g t / (x - t) ^ 2| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, M * (1 / (x - t) ^ 2) := by
        refine intervalIntegral.integral_mono_on hab hi_g2.abs (hi_inv2.const_mul M) fun t ht ↦ ?_
        rw [abs_div, abs_of_nonneg (sq_nonneg (x - t)), mul_one_div]
        exact div_le_div_of_nonneg_right (hg_bd t ht) (sq_nonneg (x - t))
    _ = M * ∫ t in a..b, 1 / (x - t) ^ 2 := intervalIntegral.integral_const_mul _ _
    _ = M * (b - a) / ((x - b) * (x - a)) := by rw [h1]; ring

/-- Right-side tail integral bound by reflection: for `x < a ≤ b` and `|g| ≤ M` on `[a, b]`,
`|∫_a^b g(t) / (x - t)²| ≤ M * (b - a) / ((a - x) * (b - x))`. -/
theorem abs_tail_integral_right_le {a b x M : ℝ} (hab : a ≤ b) (hxa : x < a) (hM : 0 ≤ M)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b)
    (hg_bd : ∀ t ∈ Icc a b, |g t| ≤ M) :
    |∫ t in a..b, g t / (x - t) ^ 2| ≤ M * (b - a) / ((a - x) * (b - x)) := by
  have hg' : IntervalIntegrable (fun u ↦ g (-u)) volume (-b) (-a) := by
    have h0 := IntervalIntegrable.comp_sub_left hg 0
    simpa [zero_sub] using h0.symm
  have hbd' : ∀ u ∈ Icc (-b) (-a), |g (-u)| ≤ M := fun u hu ↦
    hg_bd (-u) ⟨by linarith only [hu.2], by linarith only [hu.1]⟩
  have heq : ∫ t in a..b, g t / (x - t) ^ 2 = ∫ u in (-b)..(-a), g (-u) / ((-x) - u) ^ 2 := by
    have h1 := intervalIntegral.integral_comp_neg (f := fun u ↦ g (-u) / ((-x) - u) ^ 2)
      (a := a) (b := b)
    rw [← h1]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [neg_neg, show -x - -t = -(x - t) by ring, neg_sq]
  rw [heq]
  have h := abs_tail_integral_le (a := -b) (b := -a) (x := -x) (by linarith only [hab])
    (by linarith only [hxa]) hM hg' hbd'
  simpa [show (-a) - (-b) = b - a by ring, show (-x) - (-a) = a - x by ring,
    show (-x) - (-b) = b - x by ring] using h

/-! ### 3. Symmetric fractional barrier `barrG` and `barrierFn` -/

/-- Unweighted fractional barrier `c_b * (fracBarrierL yL' t + fracBarrierR yR' t)` on
`(yL', yR')`. -/
def barrG (c_b yL' yR' t : ℝ) : ℝ :=
  c_b * (fracBarrierL yL' t + fracBarrierR yR' t)

/-- Definitional expansion of `ProbabilityTheory.barrG`. -/
theorem barrG_def (c_b yL' yR' t : ℝ) :
    barrG c_b yL' yR' t = c_b * (fracBarrierL yL' t + fracBarrierR yR' t) := (rfl)

/-- First derivative of `barrG` on `(yL', yR')`. -/
def barrGDeriv (c_b yL' yR' t : ℝ) : ℝ :=
  c_b * (fracBarrierLDeriv yL' t + fracBarrierRDeriv yR' t)

/-- Definitional expansion of `ProbabilityTheory.barrGDeriv`. -/
theorem barrGDeriv_def (c_b yL' yR' t : ℝ) :
    barrGDeriv c_b yL' yR' t = c_b * (fracBarrierLDeriv yL' t + fracBarrierRDeriv yR' t) := (rfl)

/-- Second derivative of `barrG` on `(yL', yR')`. -/
def barrGDeriv2 (c_b yL' yR' t : ℝ) : ℝ :=
  c_b * ((5 / 16 : ℝ) * (t - yL') ^ (-(9 / 4 : ℝ)) +
    (5 / 16 : ℝ) * (yR' - t) ^ (-(9 / 4 : ℝ)))

/-- Definitional expansion of `ProbabilityTheory.barrGDeriv2`. -/
theorem barrGDeriv2_def (c_b yL' yR' t : ℝ) :
    barrGDeriv2 c_b yL' yR' t =
      c_b * ((5 / 16 : ℝ) * (t - yL') ^ (-(9 / 4 : ℝ)) +
        (5 / 16 : ℝ) * (yR' - t) ^ (-(9 / 4 : ℝ))) := (rfl)

/-- Third derivative of `barrG` on `(yL', yR')`. -/
def barrGDeriv3 (c_b yL' yR' t : ℝ) : ℝ :=
  c_b * (-(45 / 64 : ℝ) * (t - yL') ^ (-(13 / 4 : ℝ)) +
    (45 / 64 : ℝ) * (yR' - t) ^ (-(13 / 4 : ℝ)))

/-- Definitional expansion of `ProbabilityTheory.barrGDeriv3`. -/
theorem barrGDeriv3_def (c_b yL' yR' t : ℝ) :
    barrGDeriv3 c_b yL' yR' t =
      c_b * (-(45 / 64 : ℝ) * (t - yL') ^ (-(13 / 4 : ℝ)) +
        (45 / 64 : ℝ) * (yR' - t) ^ (-(13 / 4 : ℝ))) := (rfl)

/-- Density-normalized fractional barrier `barrierFn = barrG / stdSemicircleDensity`. -/
def barrierFn (c_b yL' yR' t : ℝ) : ℝ :=
  barrG c_b yL' yR' t / stdSemicircleDensity t

/-- Definitional expansion of `ProbabilityTheory.barrierFn`. -/
theorem barrierFn_def (c_b yL' yR' t : ℝ) :
    barrierFn c_b yL' yR' t = barrG c_b yL' yR' t / stdSemicircleDensity t := (rfl)

/-- First derivative of `barrierFn` on `(yL', yR')`. -/
def barrierDeriv (c_b yL' yR' t : ℝ) : ℝ :=
  divRhoDeriv (barrG c_b yL' yR') (barrGDeriv c_b yL' yR') t

/-- Definitional expansion of `ProbabilityTheory.barrierDeriv`. -/
theorem barrierDeriv_def (c_b yL' yR' t : ℝ) :
    barrierDeriv c_b yL' yR' t =
      divRhoDeriv (barrG c_b yL' yR') (barrGDeriv c_b yL' yR') t := (rfl)

/-- Second derivative of `barrierFn` on `(yL', yR')`. -/
def barrierDeriv2 (c_b yL' yR' t : ℝ) : ℝ :=
  divRhoDeriv2 (barrG c_b yL' yR') (barrGDeriv c_b yL' yR') (barrGDeriv2 c_b yL' yR') t

/-- Definitional expansion of `ProbabilityTheory.barrierDeriv2`. -/
theorem barrierDeriv2_def (c_b yL' yR' t : ℝ) :
    barrierDeriv2 c_b yL' yR' t =
      divRhoDeriv2 (barrG c_b yL' yR') (barrGDeriv c_b yL' yR') (barrGDeriv2 c_b yL' yR') t :=
  (rfl)

/-- Third derivative of `barrierFn` on `(yL', yR')`. -/
def barrierDeriv3 (c_b yL' yR' t : ℝ) : ℝ :=
  divRhoDeriv3 (barrG c_b yL' yR') (barrGDeriv c_b yL' yR')
    (barrGDeriv2 c_b yL' yR') (barrGDeriv3 c_b yL' yR') t

/-- Definitional expansion of `ProbabilityTheory.barrierDeriv3`. -/
theorem barrierDeriv3_def (c_b yL' yR' t : ℝ) :
    barrierDeriv3 c_b yL' yR' t =
      divRhoDeriv3 (barrG c_b yL' yR') (barrGDeriv c_b yL' yR')
        (barrGDeriv2 c_b yL' yR') (barrGDeriv3 c_b yL' yR') t := (rfl)

/-- Strict positivity of `barrG` on `(yL', yR')` when `0 < c_b`. -/
theorem barrG_pos {c_b yL' yR' t : ℝ} (hc : 0 < c_b) (ht : t ∈ Ioo yL' yR') :
    0 < barrG c_b yL' yR' t := by
  rw [barrG_def]
  exact mul_pos hc (add_pos (fracBarrierL_pos ht.1) (fracBarrierR_pos ht.2))

/-- Strict positivity of `barrierFn` on `(yL', yR') ∩ (-2, 2)` when `0 < c_b`. -/
theorem barrierFn_pos {c_b yL' yR' t : ℝ} (hc : 0 < c_b) (ht : t ∈ Ioo yL' yR')
    (ht_sc : t ∈ Ioo (-2 : ℝ) 2) :
    0 < barrierFn c_b yL' yR' t := by
  rw [barrierFn_def]
  exact div_pos (barrG_pos hc ht) (stdSemicircleDensity_pos_iff.mpr ht_sc)

/-- `C³` derivative chain for `barrG` on `(yL', yR')`. -/
theorem hasDerivAt_barrG_chain {c_b yL' yR' t : ℝ} (ht : t ∈ Ioo yL' yR') :
    HasDerivAt (barrG c_b yL' yR') (barrGDeriv c_b yL' yR' t) t ∧
    HasDerivAt (barrGDeriv c_b yL' yR') (barrGDeriv2 c_b yL' yR' t) t ∧
    HasDerivAt (barrGDeriv2 c_b yL' yR') (barrGDeriv3 c_b yL' yR' t) t := by
  have htL : 0 < t - yL' := sub_pos.mpr ht.1
  have htR : 0 < yR' - t := sub_pos.mpr ht.2
  refine ⟨?_, ?_, ?_⟩
  · have heq : barrG c_b yL' yR' = fun r ↦ c_b * (fracBarrierL yL' r + fracBarrierR yR' r) :=
      funext (barrG_def c_b yL' yR')
    rw [heq, barrGDeriv_def]
    exact ((hasDerivAt_fracBarrierL ht.1).add (hasDerivAt_fracBarrierR ht.2)).const_mul c_b
  · have heq : barrGDeriv c_b yL' yR' =
        fun r ↦ c_b * (fracBarrierLDeriv yL' r + fracBarrierRDeriv yR' r) :=
      funext (barrGDeriv_def c_b yL' yR')
    rw [heq, barrGDeriv2_def]
    exact ((hasDerivAt_fracBarrierLDeriv ht.1).add
      (hasDerivAt_fracBarrierRDeriv ht.2)).const_mul c_b
  · have heq : barrGDeriv2 c_b yL' yR' = fun r ↦
        c_b * ((5 / 16 : ℝ) * (r - yL') ^ (-(9 / 4 : ℝ)) +
          (5 / 16 : ℝ) * (yR' - r) ^ (-(9 / 4 : ℝ))) :=
      funext (barrGDeriv2_def c_b yL' yR')
    rw [heq, barrGDeriv3_def]
    have hdL : HasDerivAt (fun r : ℝ ↦ (5 / 16 : ℝ) * (r - yL') ^ (-(9 / 4 : ℝ)))
        (-(45 / 64 : ℝ) * (t - yL') ^ (-(13 / 4 : ℝ))) t := by
      have h1 := ((hasDerivAt_id t).sub_const yL').rpow_const (p := -(9 / 4 : ℝ))
        (Or.inl htL.ne')
      refine (h1.const_mul (5 / 16 : ℝ)).congr_deriv ?_
      dsimp only [id]; rw [show -(9 / 4 : ℝ) - 1 = -(13 / 4 : ℝ) by norm_num]; ring
    have hdR : HasDerivAt (fun r : ℝ ↦ (5 / 16 : ℝ) * (yR' - r) ^ (-(9 / 4 : ℝ)))
        ((45 / 64 : ℝ) * (yR' - t) ^ (-(13 / 4 : ℝ))) t := by
      have hs : HasDerivAt (fun r : ℝ ↦ yR' - r) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub yR'
      have h1 := hs.rpow_const (p := -(9 / 4 : ℝ)) (Or.inl htR.ne')
      refine (h1.const_mul (5 / 16 : ℝ)).congr_deriv ?_
      rw [show -(9 / 4 : ℝ) - 1 = -(13 / 4 : ℝ) by norm_num]; ring
    exact (hdL.add hdR).const_mul c_b

/-- `C³` derivative chain for `barrierFn` on `(yL', yR') ∩ (-2, 2)`. -/
theorem hasDerivAt_barrierFn_chain {c_b yL' yR' t : ℝ} (ht : t ∈ Ioo yL' yR')
    (ht_sc : t ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt (barrierFn c_b yL' yR') (barrierDeriv c_b yL' yR' t) t ∧
    HasDerivAt (barrierDeriv c_b yL' yR') (barrierDeriv2 c_b yL' yR' t) t ∧
    HasDerivAt (barrierDeriv2 c_b yL' yR') (barrierDeriv3 c_b yL' yR' t) t := by
  have ⟨hd0, hd1, hd2⟩ := hasDerivAt_barrG_chain (c_b := c_b) ht
  exact hasDerivAt_divRho_chain ht_sc hd0 hd1 hd2

/-- Relative derivative bounds for `barrG` on `(yL', yR')`: with `d = min (t - yL') (yR' - t)`,
* `|barrG'| ≤ (1 / 4) * barrG / d`
* `|barrG''| ≤ (5 / 16) * barrG / d²`
* `|barrG'''| ≤ (45 / 64) * barrG / d³`. -/
theorem barrG_rel_deriv_bounds {c_b yL' yR' t : ℝ} (hc : 0 ≤ c_b) (ht : t ∈ Ioo yL' yR') :
    let d := min (t - yL') (yR' - t)
    |barrGDeriv c_b yL' yR' t| ≤ (1 / 4 : ℝ) * barrG c_b yL' yR' t / d ∧
    |barrGDeriv2 c_b yL' yR' t| ≤ (5 / 16 : ℝ) * barrG c_b yL' yR' t / d ^ 2 ∧
    |barrGDeriv3 c_b yL' yR' t| ≤ (45 / 64 : ℝ) * barrG c_b yL' yR' t / d ^ 3 := by
  intro d
  have hu : 0 < t - yL' := sub_pos.mpr ht.1
  have hv : 0 < yR' - t := sub_pos.mpr ht.2
  have hd : 0 < d := lt_min hu hv
  have hdu : d ≤ t - yL' := min_le_left _ _
  have hdv : d ≤ yR' - t := min_le_right _ _
  have hpow : ∀ {s : ℝ} (hs : 0 < s) (k : ℕ),
      s ^ (-(1 / 4 : ℝ) - (k : ℝ)) = s ^ (-(1 / 4 : ℝ)) / s ^ k := fun {s} hs k ↦ by
    rw [Real.rpow_sub hs, Real.rpow_natCast]
  have h1u : (t - yL') ^ (-(5 / 4 : ℝ)) = (t - yL') ^ (-(1 / 4 : ℝ)) / (t - yL') := by
    have h := hpow hu 1
    rw [Nat.cast_one, pow_one, show -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) by norm_num] at h
    exact h
  have h1v : (yR' - t) ^ (-(5 / 4 : ℝ)) = (yR' - t) ^ (-(1 / 4 : ℝ)) / (yR' - t) := by
    have h := hpow hv 1
    rw [Nat.cast_one, pow_one, show -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) by norm_num] at h
    exact h
  have h2u : (t - yL') ^ (-(9 / 4 : ℝ)) = (t - yL') ^ (-(1 / 4 : ℝ)) / (t - yL') ^ 2 := by
    have h := hpow hu 2
    rw [Nat.cast_ofNat, show -(1 / 4 : ℝ) - 2 = -(9 / 4 : ℝ) by norm_num] at h
    exact h
  have h2v : (yR' - t) ^ (-(9 / 4 : ℝ)) = (yR' - t) ^ (-(1 / 4 : ℝ)) / (yR' - t) ^ 2 := by
    have h := hpow hv 2
    rw [Nat.cast_ofNat, show -(1 / 4 : ℝ) - 2 = -(9 / 4 : ℝ) by norm_num] at h
    exact h
  have h3u : (t - yL') ^ (-(13 / 4 : ℝ)) = (t - yL') ^ (-(1 / 4 : ℝ)) / (t - yL') ^ 3 := by
    have h := hpow hu 3
    rw [Nat.cast_ofNat, show -(1 / 4 : ℝ) - 3 = -(13 / 4 : ℝ) by norm_num] at h
    exact h
  have h3v : (yR' - t) ^ (-(13 / 4 : ℝ)) = (yR' - t) ^ (-(1 / 4 : ℝ)) / (yR' - t) ^ 3 := by
    have h := hpow hv 3
    rw [Nat.cast_ofNat, show -(1 / 4 : ℝ) - 3 = -(13 / 4 : ℝ) by norm_num] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · rw [barrGDeriv_def, barrG_def, fracBarrierLDeriv_def, fracBarrierRDeriv_def,
      fracBarrierL_def, fracBarrierR_def, abs_mul, abs_of_nonneg hc, h1u, h1v]
    have hsum : |-(1 / 4 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) / (t - yL')) +
        (1 / 4 : ℝ) * ((yR' - t) ^ (-(1 / 4 : ℝ)) / (yR' - t))| ≤
        (1 / 4 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ))) / d := by
      have ha := abs_add_le (-(1 / 4 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) / (t - yL')))
        ((1 / 4 : ℝ) * ((yR' - t) ^ (-(1 / 4 : ℝ)) / (yR' - t)))
      have hn1 : |-(1 / 4 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) / (t - yL'))| =
          (1 / 4 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) / (t - yL')) := by
        rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num)
          (div_nonneg (Real.rpow_nonneg hu.le _) hu.le))]
      have hn2 : |(1 / 4 : ℝ) * ((yR' - t) ^ (-(1 / 4 : ℝ)) / (yR' - t))| =
          (1 / 4 : ℝ) * ((yR' - t) ^ (-(1 / 4 : ℝ)) / (yR' - t)) :=
        abs_of_nonneg (mul_nonneg (by norm_num) (div_nonneg (Real.rpow_nonneg hv.le _) hv.le))
      have hu' : (t - yL') ^ (-(1 / 4 : ℝ)) / (t - yL') ≤ (t - yL') ^ (-(1 / 4 : ℝ)) / d :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hu.le _) hd hdu
      have hv' : (yR' - t) ^ (-(1 / 4 : ℝ)) / (yR' - t) ≤ (yR' - t) ^ (-(1 / 4 : ℝ)) / d :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hv.le _) hd hdv
      calc |-(1 / 4 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) / (t - yL')) +
            (1 / 4 : ℝ) * ((yR' - t) ^ (-(1 / 4 : ℝ)) / (yR' - t))|
          ≤ (1 / 4 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) / (t - yL')) +
              (1 / 4 : ℝ) * ((yR' - t) ^ (-(1 / 4 : ℝ)) / (yR' - t)) := by rwa [hn1, hn2] at ha
        _ ≤ (1 / 4 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) / d) +
              (1 / 4 : ℝ) * ((yR' - t) ^ (-(1 / 4 : ℝ)) / d) := by gcongr
        _ = (1 / 4 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) +
              (yR' - t) ^ (-(1 / 4 : ℝ))) / d := by ring
    calc c_b * _ ≤ c_b * ((1 / 4 : ℝ) *
          ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ))) / d) :=
          mul_le_mul_of_nonneg_left hsum hc
      _ = _ := by ring
  · rw [barrGDeriv2_def, barrG_def, fracBarrierL_def, fracBarrierR_def,
      abs_mul, abs_of_nonneg hc, h2u, h2v]
    rw [abs_of_nonneg (by positivity)]
    have hu' : (t - yL') ^ (-(1 / 4 : ℝ)) / (t - yL') ^ 2 ≤
        (t - yL') ^ (-(1 / 4 : ℝ)) / d ^ 2 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hu.le _) (sq_pos_of_pos hd)
        (by nlinarith only [hd, hdu])
    have hv' : (yR' - t) ^ (-(1 / 4 : ℝ)) / (yR' - t) ^ 2 ≤
        (yR' - t) ^ (-(1 / 4 : ℝ)) / d ^ 2 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hv.le _) (sq_pos_of_pos hd)
        (by nlinarith only [hd, hdv])
    calc c_b * _ ≤ c_b * ((5 / 16 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) / d ^ 2) +
          (5 / 16 : ℝ) * ((yR' - t) ^ (-(1 / 4 : ℝ)) / d ^ 2)) :=
          mul_le_mul_of_nonneg_left (by gcongr) hc
      _ = _ := by ring
  · rw [barrGDeriv3_def, barrG_def, fracBarrierL_def, fracBarrierR_def,
      abs_mul, abs_of_nonneg hc, h3u, h3v]
    have hsum : |-(45 / 64 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) / (t - yL') ^ 3) +
        (45 / 64 : ℝ) * ((yR' - t) ^ (-(1 / 4 : ℝ)) / (yR' - t) ^ 3)| ≤
        (45 / 64 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) +
          (yR' - t) ^ (-(1 / 4 : ℝ))) / d ^ 3 := by
      have ha := abs_add_le (-(45 / 64 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) / (t - yL') ^ 3))
        ((45 / 64 : ℝ) * ((yR' - t) ^ (-(1 / 4 : ℝ)) / (yR' - t) ^ 3))
      have hn1 : |-(45 / 64 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) / (t - yL') ^ 3)| =
          (45 / 64 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) / (t - yL') ^ 3) := by
        rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num)
          (div_nonneg (Real.rpow_nonneg hu.le _) (pow_nonneg hu.le 3)))]
      have hn2 : |(45 / 64 : ℝ) * ((yR' - t) ^ (-(1 / 4 : ℝ)) / (yR' - t) ^ 3)| =
          (45 / 64 : ℝ) * ((yR' - t) ^ (-(1 / 4 : ℝ)) / (yR' - t) ^ 3) :=
        abs_of_nonneg (mul_nonneg (by norm_num)
          (div_nonneg (Real.rpow_nonneg hv.le _) (pow_nonneg hv.le 3)))
      have hu' : (t - yL') ^ (-(1 / 4 : ℝ)) / (t - yL') ^ 3 ≤
          (t - yL') ^ (-(1 / 4 : ℝ)) / d ^ 3 :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hu.le _) (pow_pos hd 3)
          (pow_le_pow_left₀ hd.le hdu 3)
      have hv' : (yR' - t) ^ (-(1 / 4 : ℝ)) / (yR' - t) ^ 3 ≤
          (yR' - t) ^ (-(1 / 4 : ℝ)) / d ^ 3 :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hv.le _) (pow_pos hd 3)
          (pow_le_pow_left₀ hd.le hdv 3)
      calc |-(45 / 64 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) / (t - yL') ^ 3) +
            (45 / 64 : ℝ) * ((yR' - t) ^ (-(1 / 4 : ℝ)) / (yR' - t) ^ 3)|
          ≤ (45 / 64 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) / (t - yL') ^ 3) +
              (45 / 64 : ℝ) * ((yR' - t) ^ (-(1 / 4 : ℝ)) / (yR' - t) ^ 3) := by
              rwa [hn1, hn2] at ha
        _ ≤ (45 / 64 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) / d ^ 3) +
              (45 / 64 : ℝ) * ((yR' - t) ^ (-(1 / 4 : ℝ)) / d ^ 3) := by gcongr
        _ = (45 / 64 : ℝ) * ((t - yL') ^ (-(1 / 4 : ℝ)) +
              (yR' - t) ^ (-(1 / 4 : ℝ))) / d ^ 3 := by ring
    calc c_b * _ ≤ c_b * ((45 / 64 : ℝ) *
          ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ))) / d ^ 3) :=
          mul_le_mul_of_nonneg_left hsum hc
      _ = _ := by ring

/-- Pointwise wall-compatibility ratio bound for `barrierFn`: if `t ∈ [-2 + c, 2 - c]` and
`d = min (t - yL') (yR' - t) > 0`, then
`|barrierDeriv t| ≤ (1 / (4 * d) + 1 / c) * barrierFn t`. -/
theorem abs_barrierDeriv_le_mul_barrierFn {c_b yL' yR' c t : ℝ} (hc_b : 0 ≤ c_b) (hc : 0 < c)
    (ht : t ∈ Ioo yL' yR') (ht_bulk : t ∈ Icc (-2 + c) (2 - c)) :
    |barrierDeriv c_b yL' yR' t| ≤
      (1 / (4 * min (t - yL') (yR' - t)) + 1 / c) * barrierFn c_b yL' yR' t := by
  have hd : 0 < min (t - yL') (yR' - t) := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
  have hsc : t ∈ Ioo (-2 : ℝ) 2 :=
    ⟨by linarith only [ht_bulk.1, hc], by linarith only [ht_bulk.2, hc]⟩
  have hρ_pos : 0 < stdSemicircleDensity t := stdSemicircleDensity_pos_iff.mpr hsc
  have hg_nn : 0 ≤ barrG c_b yL' yR' t := by
    rw [barrG_def]; exact mul_nonneg hc_b (add_nonneg (fracBarrierL_pos ht.1).le
      (fracBarrierR_pos ht.2).le)
  have hg' := (barrG_rel_deriv_bounds hc_b ht).1
  have hrat : |stdSemicircleDensityDeriv t| / stdSemicircleDensity t ≤ 1 / c := by
    have h4 : 2 * c ≤ 4 - t ^ 2 := by nlinarith only [ht_bulk.1, ht_bulk.2, hc]
    have hpos : 0 < 4 - t ^ 2 := lt_of_lt_of_le (by positivity) h4
    have hsq_pos : 0 < Real.sqrt (4 - t ^ 2) := Real.sqrt_pos.mpr hpos
    rw [stdSemicircleDensityDeriv_def, stdSemicircleDensity_def,
      abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi * Real.sqrt (4 - t ^ 2))]
    have heq : (|t| / (2 * Real.pi * Real.sqrt (4 - t ^ 2))) /
        ((2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2)) = |t| / (4 - t ^ 2) := by
      field_simp [Real.pi_pos.ne', hsq_pos.ne']
      rw [Real.sq_sqrt hpos.le]
    rw [heq]
    have ht_abs : |t| ≤ 2 := abs_le.mpr ⟨by linarith only [hsc.1], by linarith only [hsc.2]⟩
    calc |t| / (4 - t ^ 2) ≤ 2 / (2 * c) :=
          div_le_div₀ (by norm_num) ht_abs (by positivity) h4
      _ = 1 / c := by ring
  rw [barrierDeriv_def, divRhoDeriv_def, barrierFn_def]
  rw [show (barrGDeriv c_b yL' yR' t * stdSemicircleDensity t -
      barrG c_b yL' yR' t * stdSemicircleDensityDeriv t) / stdSemicircleDensity t ^ 2 =
      barrGDeriv c_b yL' yR' t / stdSemicircleDensity t -
      (barrG c_b yL' yR' t / stdSemicircleDensity t) *
        (stdSemicircleDensityDeriv t / stdSemicircleDensity t) by field_simp [hρ_pos.ne']]
  calc |barrGDeriv c_b yL' yR' t / stdSemicircleDensity t -
        (barrG c_b yL' yR' t / stdSemicircleDensity t) *
          (stdSemicircleDensityDeriv t / stdSemicircleDensity t)|
      ≤ |barrGDeriv c_b yL' yR' t / stdSemicircleDensity t| +
        |(barrG c_b yL' yR' t / stdSemicircleDensity t) *
          (stdSemicircleDensityDeriv t / stdSemicircleDensity t)| := abs_sub _ _
    _ = |barrGDeriv c_b yL' yR' t| / stdSemicircleDensity t +
        (barrG c_b yL' yR' t / stdSemicircleDensity t) *
          (|stdSemicircleDensityDeriv t| / stdSemicircleDensity t) := by
        rw [abs_div, abs_of_pos hρ_pos, abs_mul, abs_of_nonneg (div_nonneg hg_nn hρ_pos.le),
          abs_div, abs_of_pos hρ_pos]
    _ ≤ ((1 / 4 : ℝ) * barrG c_b yL' yR' t / min (t - yL') (yR' - t)) / stdSemicircleDensity t +
        (barrG c_b yL' yR' t / stdSemicircleDensity t) * (1 / c) := by gcongr
    _ = (1 / (4 * min (t - yL') (yR' - t)) + 1 / c) *
          (barrG c_b yL' yR' t / stdSemicircleDensity t) := by ring

/-- Exact `continuumOp` lower bound for `barrierFn` on `[s_L, s_R] ⊂ (yL', yR') ⊆ (-2, 2)`:
`c_b * (π / 4) * ((x - yL')^(-5/4) + (yR' - x)^(-5/4)) ≤ continuumOp s_L s_R b b' x`.
Both tail integrals from the window shift are nonnegative and strictly help! -/
theorem continuumOp_barrierFn_ge {c_b yL' s_L x s_R yR' : ℝ} (hc_b : 0 ≤ c_b)
    (hyL_sc : -2 < yL') (hyL : yL' < s_L) (hxL : s_L < x) (hxR : x < s_R)
    (hyR : s_R < yR') (hyR_sc : yR' < 2) :
    c_b * (Real.pi / 4) * ((x - yL') ^ (-(5 / 4 : ℝ)) + (yR' - x) ^ (-(5 / 4 : ℝ))) ≤
      continuumOp s_L s_R (barrierFn c_b yL' yR') (barrierDeriv c_b yL' yR') x := by
  set g := barrG c_b yL' yR'
  set g' := barrGDeriv c_b yL' yR'
  set b := barrierFn c_b yL' yR'
  set b' := barrierDeriv c_b yL' yR'
  set b'' := barrierDeriv2 c_b yL' yR'
  have hsub_y : Icc s_L s_R ⊆ Ioo yL' yR' := fun t ht ↦
    ⟨lt_of_lt_of_le hyL ht.1, lt_of_le_of_lt ht.2 hyR⟩
  have hsub_sc : Icc s_L s_R ⊆ Ioo (-2 : ℝ) 2 := fun t ht ↦
    ⟨lt_trans hyL_sc (hsub_y ht).1, lt_trans (hsub_y ht).2 hyR_sc⟩
  have hb_c : ∀ t ∈ Icc s_L s_R, HasDerivAt b (b' t) t := fun t ht ↦
    (hasDerivAt_barrierFn_chain (hsub_y ht) (hsub_sc ht)).1
  have hb'_c : ∀ t ∈ Icc s_L s_R, HasDerivAt b' (b'' t) t := fun t ht ↦
    (hasDerivAt_barrierFn_chain (hsub_y ht) (hsub_sc ht)).2.1
  have hb''_cont : ContinuousOn b'' (Icc s_L s_R) := fun t ht ↦
    (hasDerivAt_barrierFn_chain (hsub_y ht) (hsub_sc ht)).2.2.continuousAt.continuousWithinAt
  have hcont_eq := regHilbertDeriv_mul_stdSemicircleDensity
    (by linarith only [hyL_sc, hyL]) hxL hxR (by linarith only [hyR, hyR_sc]) hb_c hb'_c hb''_cont
  have hmul_eq : ∀ t ∈ Icc s_L s_R, b t * stdSemicircleDensity t = g t := fun t ht ↦ by
    dsimp only [b]; rw [barrierFn_def]
    exact div_mul_cancel₀ _ (stdSemicircleDensity_pos_iff.mpr (hsub_sc ht)).ne'
  have hd_x : b' x * stdSemicircleDensity x + b x * stdSemicircleDensityDeriv x = g' x := by
    dsimp only [b, b', g']; rw [barrierFn_def, barrierDeriv_def]
    exact divRho_product_deriv (hsub_sc ⟨hxL.le, hxR.le⟩)
  have hreg_eq : regHilbertDeriv s_L s_R (fun t ↦ b t * stdSemicircleDensity t)
      (fun t ↦ b' t * stdSemicircleDensity t + b t * stdSemicircleDensityDeriv t) x =
      regHilbertDeriv s_L s_R g g' x := by
    rw [regHilbertDeriv_def, regHilbertDeriv_def, quadDiffInt_def, quadDiffInt_def,
      hmul_eq x ⟨hxL.le, hxR.le⟩, hd_x]
    congr 1; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (le_trans hxL.le hxR.le)] at ht
    rw [hmul_eq t ht]
  have hfl_int : ∀ a : ℝ, IntervalIntegrable (fracBarrierL yL') volume yL' a := fun a ↦ by
    have heq : fracBarrierL yL' = fun t ↦ (t - yL') ^ (-(1 / 4 : ℝ)) :=
      funext (fracBarrierL_def yL')
    rw [heq]
    have hr : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 4 : ℝ))) volume 0 (a - yL') :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    simpa [sub_self] using hr.comp_sub_right yL'
  have hfr_int : ∀ a : ℝ, IntervalIntegrable (fracBarrierR yR') volume a yR' := fun a ↦ by
    have heq : fracBarrierR yR' = fun t ↦ (yR' - t) ^ (-(1 / 4 : ℝ)) :=
      funext (fracBarrierR_def yR')
    rw [heq]
    have hr : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 4 : ℝ))) volume (yR' - a) 0 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    simpa [sub_sub_cancel] using hr.comp_sub_left yR'
  have hfl_intL : IntervalIntegrable (fracBarrierL yL') volume yL' s_L := hfl_int s_L
  have hfr_intL : IntervalIntegrable (fracBarrierR yR') volume yL' s_L :=
    (hfr_int yL').mono_set (by
      rw [uIcc_of_le hyL.le, uIcc_of_le (by linarith only [hyL, hxL, hxR, hyR])]
      exact Icc_subset_Icc le_rfl (by linarith only [hxL, hxR, hyR]))
  have hfl_intR : IntervalIntegrable (fracBarrierL yL') volume s_R yR' :=
    (hfl_int yR').mono_set (by
      rw [uIcc_of_le hyR.le, uIcc_of_le (by linarith only [hyL, hxL, hxR, hyR])]
      exact Icc_subset_Icc (by linarith only [hyL, hxL, hxR]) le_rfl)
  have hfr_intR : IntervalIntegrable (fracBarrierR yR') volume s_R yR' := hfr_int s_R
  have hgL : IntervalIntegrable g volume yL' s_L := by
    have : g = fun t ↦ c_b * (fracBarrierL yL' t + fracBarrierR yR' t) :=
      funext (barrG_def c_b yL' yR')
    rw [this]; exact (hfl_intL.add hfr_intL).const_mul c_b
  have hgR : IntervalIntegrable g volume s_R yR' := by
    have : g = fun t ↦ c_b * (fracBarrierL yL' t + fracBarrierR yR' t) :=
      funext (barrG_def c_b yL' yR')
    rw [this]; exact (hfl_intR.add hfr_intR).const_mul c_b
  have hqM : IntervalIntegrable (fun t ↦ (g x - g t - g' x * (x - t)) / (x - t) ^ 2)
      volume s_L s_R :=
    (hasDerivAt_integral_diff_quot_local hxL hxR
      (fun t ht ↦ (hasDerivAt_barrG_chain (c_b := c_b) (hsub_y ht)).1)
      (fun t ht ↦ (hasDerivAt_barrG_chain (c_b := c_b) (hsub_y ht)).2.1)
      (fun t ht ↦
        (hasDerivAt_barrG_chain (c_b := c_b) (hsub_y ht)).2.2.continuousAt.continuousWithinAt)).2.1
  have hshift := regHilbertDeriv_window_shift hyL hxL hxR hyR hgL hgR hqM
  have htailL : 0 ≤ ∫ t in yL'..s_L, g t / (x - t) ^ 2 := by
    refine intervalIntegral.integral_nonneg hyL.le fun t ht ↦ ?_
    refine div_nonneg ?_ (sq_nonneg _)
    dsimp only [g]; rw [barrG_def, fracBarrierL_def, fracBarrierR_def]
    exact mul_nonneg hc_b (add_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _)
      (Real.rpow_nonneg (by linarith only [ht.2, hxL, hxR, hyR]) _))
  have htailR : 0 ≤ ∫ t in s_R..yR', g t / (x - t) ^ 2 := by
    refine intervalIntegral.integral_nonneg hyR.le fun t ht ↦ ?_
    refine div_nonneg ?_ (sq_nonneg _)
    dsimp only [g]; rw [barrG_def, fracBarrierL_def, fracBarrierR_def]
    exact mul_nonneg hc_b (add_nonneg
      (Real.rpow_nonneg (by linarith only [ht.1, hyL, hxL, hxR]) _)
      (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))
  have hqL_full : IntervalIntegrable
      (fun t ↦ (fracBarrierL yL' x - fracBarrierL yL' t -
        fracBarrierLDeriv yL' x * (x - t)) / (x - t) ^ 2) volume yL' yR' := by
    have hlinL : IntervalIntegrable
        (fun t : ℝ ↦ fracBarrierLDeriv yL' x * (x - t)) volume yL' s_L :=
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).intervalIntegrable_of_Icc
        hyL.le
    have hlinR : IntervalIntegrable
        (fun t : ℝ ↦ fracBarrierLDeriv yL' x * (x - t)) volume s_R yR' :=
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).intervalIntegrable_of_Icc
        hyR.le
    have hiL : IntervalIntegrable (fun t ↦ (fracBarrierL yL' x - fracBarrierL yL' t -
        fracBarrierLDeriv yL' x * (x - t)) / (x - t) ^ 2) volume yL' s_L := by
      have hc' : ContinuousOn (fun t : ℝ ↦ ((x - t) ^ 2)⁻¹) (uIcc yL' s_L) := by
        rw [uIcc_of_le hyL.le]
        exact ((continuousOn_const.sub continuousOn_id).pow 2).inv₀ fun t ht ↦
          pow_ne_zero 2 (by dsimp; linarith only [ht.2, hxL])
      simpa [div_eq_mul_inv] using ((intervalIntegrable_const.sub hfl_intL).sub hlinL)
        |>.mul_continuousOn hc'
    have hiR : IntervalIntegrable (fun t ↦ (fracBarrierL yL' x - fracBarrierL yL' t -
        fracBarrierLDeriv yL' x * (x - t)) / (x - t) ^ 2) volume s_R yR' := by
      have hc' : ContinuousOn (fun t : ℝ ↦ ((x - t) ^ 2)⁻¹) (uIcc s_R yR') := by
        rw [uIcc_of_le hyR.le]
        exact ((continuousOn_const.sub continuousOn_id).pow 2).inv₀ fun t ht ↦
          pow_ne_zero 2 (by dsimp; linarith only [ht.1, hxR])
      simpa [div_eq_mul_inv] using ((intervalIntegrable_const.sub hfl_intR).sub hlinR)
        |>.mul_continuousOn hc'
    have hiM : IntervalIntegrable (fun t ↦ (fracBarrierL yL' x - fracBarrierL yL' t -
        fracBarrierLDeriv yL' x * (x - t)) / (x - t) ^ 2) volume s_L s_R :=
      (hasDerivAt_integral_diff_quot_local hxL hxR
        (fun t ht ↦ hasDerivAt_fracBarrierL (hsub_y ht).1)
        (fun t ht ↦ hasDerivAt_fracBarrierLDeriv (hsub_y ht).1)
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const fun t ht ↦
          Or.inl (sub_pos.mpr (hsub_y ht).1).ne'))).2.1
    exact (hiL.trans hiM).trans hiR
  have hqR_full : IntervalIntegrable
      (fun t ↦ (fracBarrierR yR' x - fracBarrierR yR' t -
        fracBarrierRDeriv yR' x * (x - t)) / (x - t) ^ 2) volume yL' yR' := by
    have hlinL : IntervalIntegrable
        (fun t : ℝ ↦ fracBarrierRDeriv yR' x * (x - t)) volume yL' s_L :=
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).intervalIntegrable_of_Icc
        hyL.le
    have hlinR : IntervalIntegrable
        (fun t : ℝ ↦ fracBarrierRDeriv yR' x * (x - t)) volume s_R yR' :=
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).intervalIntegrable_of_Icc
        hyR.le
    have hiL : IntervalIntegrable (fun t ↦ (fracBarrierR yR' x - fracBarrierR yR' t -
        fracBarrierRDeriv yR' x * (x - t)) / (x - t) ^ 2) volume yL' s_L := by
      have hc' : ContinuousOn (fun t : ℝ ↦ ((x - t) ^ 2)⁻¹) (uIcc yL' s_L) := by
        rw [uIcc_of_le hyL.le]
        exact ((continuousOn_const.sub continuousOn_id).pow 2).inv₀ fun t ht ↦
          pow_ne_zero 2 (by dsimp; linarith only [ht.2, hxL])
      simpa [div_eq_mul_inv] using ((intervalIntegrable_const.sub hfr_intL).sub hlinL)
        |>.mul_continuousOn hc'
    have hiR : IntervalIntegrable (fun t ↦ (fracBarrierR yR' x - fracBarrierR yR' t -
        fracBarrierRDeriv yR' x * (x - t)) / (x - t) ^ 2) volume s_R yR' := by
      have hc' : ContinuousOn (fun t : ℝ ↦ ((x - t) ^ 2)⁻¹) (uIcc s_R yR') := by
        rw [uIcc_of_le hyR.le]
        exact ((continuousOn_const.sub continuousOn_id).pow 2).inv₀ fun t ht ↦
          pow_ne_zero 2 (by dsimp; linarith only [ht.1, hxR])
      simpa [div_eq_mul_inv] using ((intervalIntegrable_const.sub hfr_intR).sub hlinR)
        |>.mul_continuousOn hc'
    have hiM : IntervalIntegrable (fun t ↦ (fracBarrierR yR' x - fracBarrierR yR' t -
        fracBarrierRDeriv yR' x * (x - t)) / (x - t) ^ 2) volume s_L s_R :=
      (hasDerivAt_integral_diff_quot_local hxL hxR
        (fun t ht ↦ hasDerivAt_fracBarrierR (hsub_y ht).2)
        (fun t ht ↦ hasDerivAt_fracBarrierRDeriv (hsub_y ht).2)
        (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
          Or.inl (sub_pos.mpr (hsub_y ht).2).ne'))).2.1
    exact (hiL.trans hiM).trans hiR
  have hge_y : c_b * (Real.pi / 4) *
        ((x - yL') ^ (-(5 / 4 : ℝ)) + (yR' - x) ^ (-(5 / 4 : ℝ))) ≤
      regHilbertDeriv yL' yR' g g' x := by
    have heq_g : g = fun t ↦ c_b * (fracBarrierL yL' t + fracBarrierR yR' t) :=
      funext (barrG_def c_b yL' yR')
    have heq_g' : g' = fun t ↦ c_b * (fracBarrierLDeriv yL' t + fracBarrierRDeriv yR' t) :=
      funext (barrGDeriv_def c_b yL' yR')
    rw [heq_g, heq_g', regHilbertDeriv_const_mul, regHilbertDeriv_add hqL_full hqR_full]
    have hL := regHilbertDeriv_fracBarrierL_ge (lt_trans hyL hxL) (lt_trans hxR hyR)
    have hR := regHilbertDeriv_fracBarrierR_ge (lt_trans hyL hxL) (lt_trans hxR hyR)
    calc c_b * (Real.pi / 4) * ((x - yL') ^ (-(5 / 4 : ℝ)) + (yR' - x) ^ (-(5 / 4 : ℝ)))
        = c_b * ((Real.pi / 4) * (x - yL') ^ (-(5 / 4 : ℝ)) +
            (Real.pi / 4) * (yR' - x) ^ (-(5 / 4 : ℝ))) := by ring
      _ ≤ c_b * (regHilbertDeriv yL' yR' (fracBarrierL yL') (fracBarrierLDeriv yL') x +
            regHilbertDeriv yL' yR' (fracBarrierR yR') (fracBarrierRDeriv yR') x) :=
          mul_le_mul_of_nonneg_left (add_le_add hL hR) hc_b
  rw [← hcont_eq, hreg_eq]
  linarith only [hshift, htailL, htailR, hge_y]

@[simp] theorem barrG_zero (yL' yR' t : ℝ) : barrG 0 yL' yR' t = 0 := by
  simp [barrG_def]

@[simp] theorem barrierFn_zero (yL' yR' t : ℝ) : barrierFn 0 yL' yR' t = 0 := by
  simp [barrierFn_def]

end ProbabilityTheory
