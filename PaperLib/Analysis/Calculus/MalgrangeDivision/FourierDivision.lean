/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.MalgrangeDivision.FourierCutoffs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Calculus.MalgrangeDivision.WeierstrassRoots
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.Complex.Pompeiu.Basic
import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# Smoothed Cauchy–Pompeiu Fourier-Mode Malgrange Division

This module formalizes Nirenberg's smoothed Cauchy–Pompeiu division of oscillatory Fourier modes
`t ↦ Complex.exp (Real.pi * Complex.I * n * t)` by real monic Weierstrass polynomials
`weierstrassPoly k (t : ℂ) a = (t : ℂ) ^ k + ∑ j : Fin k, (a j : ℂ) * (t : ℂ) ^ (j : ℕ)`,
building on `PaperLib.Analysis.Calculus.MalgrangeDivision.FourierCutoffs` and
`PaperLib.Analysis.Calculus.MalgrangeDivision.WeierstrassRoots`. All proofs rely solely on
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MalgrangeDivision.exists_fourierMode_division`: existence of globally smooth families
  `q n : ℝ × (Fin k → ℝ) → ℂ` and `r n j : (Fin k → ℝ) → ℂ` dividing
  `t ↦ Complex.exp (Real.pi * Complex.I * n * t)` by `weierstrassPoly k (t : ℂ) a` for
  `t ∈ Set.Icc (-1 : ℝ) 1` and `‖a‖ ≤ R`, with global `C^m` bounds polynomial in `1 + |(n : ℝ)|`.
* `MalgrangeDivision.weierstrassPoly_degree_two_witness`,
  `MalgrangeDivision.fourierMode_division_degree_one_witness`,
  `MalgrangeDivision.fourierMode_division_degree_two_witness`: concrete non-degenerate witnesses.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Interval Real Topology

namespace MalgrangeDivision

private def scaleS (n : ℤ) : ℝ :=
  1 + |(n : ℝ)|

private lemma one_le_scaleS (n : ℤ) : 1 ≤ scaleS n := by
  unfold scaleS
  linarith [abs_nonneg (n : ℝ)]

private lemma scaleS_pos (n : ℤ) : 0 < scaleS n :=
  lt_of_lt_of_le zero_lt_one (one_le_scaleS n)

private lemma polySmoothBound_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℤ → E → F} (hf : PolySmoothBound f) (n : ℤ) :
    ContDiff ℝ ∞ (f n) :=
  ((polySmoothBound_def f).mp hf).1 n

private lemma polySmoothBound_bounds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℤ → E → F} (hf : PolySmoothBound f) (m : ℕ) :
    ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ n : ℤ, ∀ d ≤ m, ∀ x : E, ‖iteratedFDeriv ℝ d (f n) x‖ ≤ C * (1 + |(n : ℝ)|) ^ p :=
  ((polySmoothBound_def f).mp hf).2 m

private lemma continuous_finset_sum' {ι X G : Type*} [TopologicalSpace X] [AddCommMonoid G]
    [TopologicalSpace G] [ContinuousAdd G] (s : Finset ι) {f : ι → X → G}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hsum]
    exact h1.add h2

private lemma integrable_finset_sum' {ι X G : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup G] (s : Finset ι) {f : ι → X → G}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero X G μ
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hsum]
    exact h1.add h2

private lemma integral_finset_sum' {ι X G : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (s : Finset ι) {f : ι → X → G}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hint : Integrable (fun x ↦ ∑ j ∈ s, f j x) μ := integrable_finset_sum' s h2
    simp only [Finset.sum_insert hi]
    rw [integral_add h1 hint, ih h2]

/-! ### 1. Auxiliary Smooth Cutoffs, Detector, and Extension for Positive Degree -/

private def auxR' (k : ℕ) (R : ℝ) : ℝ :=
  max 1 (Real.sqrt (2 * ((k : ℝ) * R ^ 2 + 1)))

private def auxRb (k : ℕ) (R : ℝ) : ℝ :=
  2 + 2 * auxR' k R

private def auxRlip (k : ℕ) (R : ℝ) : ℝ :=
  auxRb k R + 1

private def auxLp (k : ℕ) (R : ℝ) : ℝ :=
  (1 + (k : ℝ) * auxR' k R) * ((k : ℝ) * auxRlip k R ^ k)

private def auxRZ (k : ℕ) (R : ℝ) : ℝ :=
  auxRb k R + 3

private def auxH (k : ℕ) (n : ℤ) : ℝ :=
  (8 * ((k : ℝ) + 2) * scaleS n)⁻¹

private def auxDn (k : ℕ) (R : ℝ) (n : ℤ) : ℝ :=
  auxH k n ^ k / (4 * auxLp k R)

private def auxEta (k : ℕ) (n : ℤ) : ℝ :=
  (1 / 16 : ℝ) * auxH k n ^ (2 * k)

private lemma one_le_auxR' (k : ℕ) (R : ℝ) : 1 ≤ auxR' k R :=
  le_max_left _ _

private lemma four_le_auxRb (k : ℕ) (R : ℝ) : 4 ≤ auxRb k R := by
  dsimp [auxRb]
  linarith [one_le_auxR' k R]

private lemma one_le_auxRlip (k : ℕ) (R : ℝ) : 1 ≤ auxRlip k R := by
  dsimp [auxRlip]
  linarith [four_le_auxRb k R]

private lemma one_le_auxLp {k : ℕ} (hk : 1 ≤ k) (R : ℝ) : 1 ≤ auxLp k R := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : 1 ≤ 1 + (k : ℝ) * auxR' k R := by
    linarith [mul_nonneg (Nat.cast_nonneg k) (zero_le_one.trans (one_le_auxR' k R))]
  have h2 : 1 ≤ (k : ℝ) * auxRlip k R ^ k :=
    one_le_mul_of_one_le_of_one_le hk1 (one_le_pow₀ (one_le_auxRlip k R))
  exact one_le_mul_of_one_le_of_one_le h1 h2

private lemma auxRZ_pos (k : ℕ) (R : ℝ) : 0 < auxRZ k R := by
  dsimp [auxRZ]
  linarith [four_le_auxRb k R]

private lemma auxH_pos (k : ℕ) (n : ℤ) : 0 < auxH k n :=
  inv_pos.mpr (by positivity [scaleS_pos n])

private lemma auxH_le (k : ℕ) (n : ℤ) : auxH k n ≤ 1 / 8 := by
  dsimp [auxH]
  have hden : 8 ≤ 8 * ((k : ℝ) + 2) * scaleS n := by
    have hk2 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith [one_le_scaleS n]
  rw [inv_eq_one_div, one_div_le_one_div (by positivity [scaleS_pos n]) (by norm_num)]
  exact hden

private lemma auxH_top_bound (k : ℕ) (n : ℤ) (s : Fin (k + 1)) :
    (3 * (s : ℝ) + 3) * auxH k n ≤ 3 / (8 * scaleS n) := by
  have hs_le : (s : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp s.isLt)
  have h1 : (3 * (s : ℝ) + 3) * auxH k n ≤ (3 * ((k : ℝ) + 1)) * auxH k n := by
    have hpos : 0 ≤ auxH k n := (auxH_pos k n).le
    nlinarith
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  calc (3 * (s : ℝ) + 3) * auxH k n
      ≤ (3 * ((k : ℝ) + 1)) * auxH k n := h1
    _ = 3 * ((k : ℝ) + 1) / (8 * ((k : ℝ) + 2) * scaleS n) := by
        simp only [auxH, inv_eq_one_div]; ring
    _ ≤ 3 * ((k : ℝ) + 2) / (8 * ((k : ℝ) + 2) * scaleS n) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity [scaleS_pos n])
    _ = 3 / (8 * scaleS n) := by field_simp [hk2, (scaleS_pos n).ne']

private lemma auxDn_pos {k : ℕ} (hk : 1 ≤ k) (R : ℝ) (n : ℤ) : 0 < auxDn k R n :=
  div_pos (pow_pos (auxH_pos k n) k) (by linarith [one_le_auxLp hk R])

private lemma auxEta_pos (k : ℕ) (n : ℤ) : 0 < auxEta k n := by
  dsimp [auxEta]
  positivity [auxH_pos k n]

private lemma auxEta_le_one (k : ℕ) (n : ℤ) : auxEta k n ≤ 1 := by
  have hh1 : auxH k n ≤ 1 := (auxH_le k n).trans (by norm_num)
  have hpow : auxH k n ^ (2 * k) ≤ 1 := pow_le_one₀ (auxH_pos k n).le hh1
  dsimp [auxEta]
  linarith

private lemma clampVec_norm_le_auxR' (k : ℕ) (R : ℝ) (a : Fin k → ℝ) :
    ‖clampVec R a‖ ≤ auxR' k R :=
  (clampVec_norm_le R a).trans (le_max_right _ _)

private lemma clampVec_abs_le_auxR' (k : ℕ) (R : ℝ) (a : Fin k → ℝ) (j : Fin k) :
    |clampVec R a j| ≤ auxR' k R := by
  have h := (norm_le_pi_norm (clampVec R a) j).trans (clampVec_norm_le_auxR' k R a)
  simpa only [Real.norm_eq_abs] using h

private lemma clampVec_idem (k : ℕ) (R : ℝ) (a : Fin k → ℝ) :
    clampVec (auxR' k R) (clampVec R a) = clampVec R a :=
  clampVec_eq_self (clampVec_norm_le_auxR' k R a)

private def badnessInt (k : ℕ) (R : ℝ) (n : ℤ) (x : ℝ) (p : ℝ × (Fin k → ℝ)) : ℝ :=
  1 - smoothStep (Complex.normSq
    (weierstrassPoly k ((scalarClamp (auxRb k R) x : ℂ) + Complex.I * (scalarClamp 2 p.1 : ℂ))
      (clampVec (auxR' k R) p.2)) / auxH k n ^ (2 * k))

private def badnessBn (k : ℕ) (R : ℝ) (n : ℤ) (p : ℝ × (Fin k → ℝ)) : ℝ :=
  ∫ x in Set.Icc (-auxRb k R) (auxRb k R), badnessInt k R n x p

private def stripDetector (k : ℕ) (R : ℝ) (n : ℤ) (p : ℝ × (Fin k → ℝ)) : ℝ :=
  1 - smoothStep (badnessBn k R n p / auxDn k R n)

private def accumG (k : ℕ) (R : ℝ) (n : ℤ) (p : ℝ × (Fin k → ℝ)) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1,
    scalarClamp 2 p.1 * stripDetector k R n (scalarClamp 1 t * scalarClamp 2 p.1, clampVec R p.2)

private def cutoffOuter (y : ℝ) : ℝ :=
  1 - smoothStep (y ^ 2)

private def cutoffY (k : ℕ) (R : ℝ) (n : ℤ) (p : ℝ × (Fin k → ℝ)) : ℝ :=
  cutoffOuter p.1 * (1 - smoothStep (accumG k R n p ^ 2 / auxH k n ^ 2))

private def cutoffX (k : ℕ) (R x : ℝ) : ℝ :=
  1 - smoothStep ((x ^ 2 - auxRb k R ^ 2) / (4 * auxRb k R + 4))

private def envE10 (n : ℤ) (u : ℝ) : ℝ :=
  cutoffOuter u * expClamp ((-Real.pi * ((n : ℝ) / scaleS n)) * scalarClamp 1 u)

private def extU (k : ℕ) (R : ℝ) (n : ℤ) (p : ℂ × (Fin k → ℝ)) : ℂ :=
  (cutoffY k R n (p.1.im, p.2) : ℂ) *
    ((cutoffX k R p.1.re : ℂ) * Complex.exp (Real.pi * Complex.I * n * p.1.re)) *
    (envE10 n (scaleS n * p.1.im) : ℂ)

private def extDbar (k : ℕ) (R : ℝ) (n : ℤ) (p : ℂ × (Fin k → ℝ)) : ℂ :=
  conjWirtingerDeriv (fun w ↦ extU k R n (w, p.2)) p.1 1

private def cutoffZ (k : ℕ) (R : ℝ) (z : ℂ) : ℂ :=
  Real.smoothTransition (2 - 2 * Complex.normSq z / (2 * auxRZ k R ^ 2)) • z

private def divIntegrand (k : ℕ) (R : ℝ) (n : ℤ) (p : ℂ × (Fin k → ℝ)) : ℂ :=
  safeInv (auxEta k n) (weierstrassPoly k (cutoffZ k R p.1) (clampVec R p.2)) * extDbar k R n p

private lemma polySmoothBound_badnessInt (k : ℕ) (R : ℝ) :
    PolySmoothBound (fun n (q : ℝ × (ℝ × (Fin k → ℝ))) ↦ badnessInt k R n q.1 q.2) := by
  let p_x : ℝ × (ℝ × (Fin k → ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin k → ℝ))
  let p_y : ℝ × (ℝ × (Fin k → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin k → ℝ)))
  let p_w : ℝ × (ℝ × (Fin k → ℝ)) →L[ℝ] Fin k → ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin k → ℝ)))
  have hx_on : PolySmoothBound (fun (_ : ℤ) (q : ℝ × (ℝ × (Fin k → ℝ))) ↦
      (scalarClamp (auxRb k R) q.1 : ℂ)) :=
    polySmoothBound_ofReal (polySmoothBound_comp_clm p_x
      (polySmoothBound_scalarClamp (by linarith [four_le_auxRb k R])))
  have hy_on : PolySmoothBound (fun (_ : ℤ) (q : ℝ × (ℝ × (Fin k → ℝ))) ↦
      Complex.I * (scalarClamp 2 q.2.1 : ℂ)) :=
    polySmoothBound_mul (polySmoothBound_const_fun ⟨0, 1, zero_le_one, fun _ ↦ by simp⟩)
      (polySmoothBound_ofReal (polySmoothBound_comp_clm p_y
        (polySmoothBound_scalarClamp zero_lt_two)))
  obtain ⟨hb'_cd, hb'_supp⟩ := contDiff_and_hasCompactSupport_clampVec (k := k) (auxR' k R)
  have hb'_on : PolySmoothBound (fun (_ : ℤ) (q : ℝ × (ℝ × (Fin k → ℝ))) ↦
      clampVec (auxR' k R) q.2.2) :=
    polySmoothBound_comp_clm p_w (polySmoothBound_of_hasCompactSupport hb'_cd hb'_supp)
  have hns := polySmoothBound_normSq (polySmoothBound_weierstrassPoly
    (polySmoothBound_add hx_on hy_on) hb'_on)
  have hpow_inv : PolySmoothBound (fun n (_ : ℝ × (ℝ × (Fin k → ℝ))) ↦ (auxH k n ^ (2 * k))⁻¹) :=
    polySmoothBound_const_fun ⟨2 * k, (8 * ((k : ℝ) + 2)) ^ (2 * k), by positivity, fun n ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (auxH_pos k n).le _))]
      simp [auxH, scaleS, inv_pow, mul_pow]⟩
  simpa only [badnessInt, div_eq_mul_inv] using
    polySmoothBound_comp polySmoothBound_one_sub_smoothStep (polySmoothBound_mul hns hpow_inv)

private lemma polySmoothBound_badnessBn (k : ℕ) (R : ℝ) :
    PolySmoothBound (badnessBn k R) :=
  polySmoothBoundOn_integral_compact isCompact_Icc
    (polySmoothBoundOn_of_prod (Set.Icc (-auxRb k R) (auxRb k R)) (polySmoothBound_badnessInt k R))

private lemma polySmoothBound_stripDetector {k : ℕ} (hk : 1 ≤ k) (R : ℝ) :
    PolySmoothBound (stripDetector k R) := by
  have hdn_inv : PolySmoothBound (fun n (_ : ℝ × (Fin k → ℝ)) ↦ (auxDn k R n)⁻¹) :=
    polySmoothBound_const_fun
      ⟨k, 4 * auxLp k R * (8 * ((k : ℝ) + 2)) ^ k, by positivity [one_le_auxLp hk R], fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (auxDn_pos hk R n).le)]
        have heq : (auxDn k R n)⁻¹ =
            4 * auxLp k R * (8 * ((k : ℝ) + 2)) ^ k * (1 + |(n : ℝ)|) ^ k := by
          dsimp [auxDn, auxH, scaleS]
          rw [inv_div, div_eq_mul_inv, inv_pow, inv_inv, mul_pow]
          ring
        rw [heq]⟩
  have heq : stripDetector k R =
      fun n p ↦ 1 - smoothStep (badnessBn k R n p * (auxDn k R n)⁻¹) := by
    ext n p
    simp only [stripDetector, div_eq_mul_inv]
  rw [heq]
  exact polySmoothBound_comp (g := fun (_ : ℤ) r ↦ 1 - smoothStep r)
    polySmoothBound_one_sub_smoothStep
    (polySmoothBound_mul (polySmoothBound_badnessBn k R) hdn_inv)

private lemma stripDetector_nonneg (k : ℕ) (R : ℝ) (n : ℤ) (p : ℝ × (Fin k → ℝ)) :
    0 ≤ stripDetector k R n p := by
  dsimp [stripDetector]
  linarith [smoothStep_le_one (badnessBn k R n p / auxDn k R n)]

private lemma stripDetector_le_one (k : ℕ) (R : ℝ) (n : ℤ) (p : ℝ × (Fin k → ℝ)) :
    stripDetector k R n p ≤ 1 := by
  dsimp [stripDetector]
  linarith [smoothStep_nonneg (badnessBn k R n p / auxDn k R n)]

private lemma stripDetector_eq_one_of_strip {k : ℕ} (R : ℝ) (n : ℤ) (a : Fin k → ℝ)
    (s : Fin (k + 1))
    (hs : ∀ z : ℂ, weierstrassPoly k z (clampVec R a) = 0 →
      z.im ∉ Set.Ioo ((3 * (s : ℝ) + 1) * auxH k n) ((3 * (s : ℝ) + 4) * auxH k n) ∧
      (-z.im) ∉ Set.Ioo ((3 * (s : ℝ) + 1) * auxH k n) ((3 * (s : ℝ) + 4) * auxH k n))
    {y : ℝ} (hy : |y| ∈ Set.Icc ((3 * (s : ℝ) + 2) * auxH k n) ((3 * (s : ℝ) + 3) * auxH k n)) :
    stripDetector k R n (y, clampVec R a) = 1 := by
  have hy_ub : |y| ≤ 3 / (8 * scaleS n) := hy.2.trans (auxH_top_bound k n s)
  have hy2 : |y| ≤ 2 := by
    calc |y| ≤ 3 / (8 * scaleS n) := hy_ub
      _ ≤ 3 / (8 * 1) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [one_le_scaleS n])
      _ ≤ 2 := by norm_num
  have hBn : badnessBn k R n (y, clampVec R a) = 0 := by
    dsimp only [badnessBn]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [badnessInt, clampVec_idem,
      scalarClamp_eq_self (by linarith [four_le_auxRb k R]) (abs_le.mpr hx),
      scalarClamp_eq_self zero_lt_two hy2]
    have him : |((x : ℂ) + Complex.I * (y : ℂ)).im| ∈
        Set.Icc ((3 * (s : ℝ) + 2) * auxH k n) ((3 * (s : ℝ) + 3) * auxH k n) := by
      simpa using hy
    have hge := norm_weierstrassPoly_ge_pow_of_strip (clampVec R a) (auxH_pos k n) hs him
    have hns_ge : auxH k n ^ (2 * k) ≤
        Complex.normSq (weierstrassPoly k ((x : ℂ) + Complex.I * (y : ℂ)) (clampVec R a)) := by
      rw [Complex.normSq_eq_norm_sq, show 2 * k = k * 2 by ring, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (auxH_pos k n).le k) hge 2
    have hdiv : 1 / 2 ≤
        Complex.normSq (weierstrassPoly k ((x : ℂ) + Complex.I * (y : ℂ)) (clampVec R a)) /
          auxH k n ^ (2 * k) := by
      linarith [(one_le_div (pow_pos (auxH_pos k n) (2 * k))).mpr hns_ge]
    rw [smoothStep_one_of_ge hdiv, sub_self]
  dsimp only [stripDetector]
  rw [hBn, zero_div, smoothStep_zero_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4), sub_zero]

private lemma stripDetector_ne_zero_lower {k : ℕ} (hk : 1 ≤ k) (R : ℝ) (n : ℤ)
    (a : Fin k → ℝ) {y : ℝ} (hy : |y| ≤ 1) (hD : stripDetector k R n (y, clampVec R a) ≠ 0)
    (x : ℝ) :
    auxEta k n ≤
      Complex.normSq (weierstrassPoly k ((x : ℂ) + Complex.I * (y : ℂ)) (clampVec R a)) := by
  by_contra hlt
  rw [not_le] at hlt
  have hnorm_lt :
      ‖weierstrassPoly k ((x : ℂ) + Complex.I * (y : ℂ)) (clampVec R a)‖ < auxH k n ^ k / 4 := by
    have hsq :
        ‖weierstrassPoly k ((x : ℂ) + Complex.I * (y : ℂ)) (clampVec R a)‖ ^ 2 <
          (auxH k n ^ k / 4) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      linarith [show (auxH k n ^ k / 4) ^ 2 = auxEta k n by simp only [auxEta]; ring]
    exact lt_of_pow_lt_pow_left₀ 2 (div_nonneg (pow_nonneg (auxH_pos k n).le k) (by norm_num)) hsq
  have hx_mem : x ∈ Set.Icc (-auxRb k R) (auxRb k R) := by
    by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    have hx_ge : auxRb k R ≤ |x| := by
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith [four_le_auxRb k R])]; linarith
      · rw [abs_of_nonneg (by linarith [four_le_auxRb k R])]; linarith
    have hz_ge : 2 + 2 * auxR' k R ≤ ‖(x : ℂ) + Complex.I * (y : ℂ)‖ := by
      have hre := Complex.abs_re_le_norm ((x : ℂ) + Complex.I * (y : ℂ))
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero] at hre
      exact le_trans hx_ge hre
    have hge1 := norm_weierstrassPoly_ge_one hk (one_le_auxR' k R)
      (clampVec_abs_le_auxR' k R a) hz_ge
    have hk1 : auxH k n ^ k ≤ 1 := pow_le_one₀ (auxH_pos k n).le ((auxH_le k n).trans (by norm_num))
    linarith
  have hdn_le : 2 * auxDn k R n ≤ auxRb k R - (-auxRb k R) := by
    have hk1 : auxH k n ^ k ≤ 1 := pow_le_one₀ (auxH_pos k n).le ((auxH_le k n).trans (by norm_num))
    have h1 : auxDn k R n ≤ 1 / 4 := by
      dsimp [auxDn]
      calc auxH k n ^ k / (4 * auxLp k R)
          ≤ 1 / (4 * 1) :=
            div_le_div₀ zero_le_one hk1 (by norm_num) (by linarith [one_le_auxLp hk R])
        _ = 1 / 4 := by ring
    linarith [four_le_auxRb k R]
  obtain ⟨u₁, u₂, hu₁, hu₁₂, hu₂, hlen, hclose⟩ :=
    subinterval_of_mem_Icc (auxDn_pos hk R n).le hdn_le hx_mem
  have hsub : Set.Icc u₁ u₂ ⊆ Set.Icc (-auxRb k R) (auxRb k R) :=
    fun u hu ↦ ⟨hu₁.trans hu.1, hu.2.trans hu₂⟩
  have hval1 : ∀ u ∈ Set.Icc u₁ u₂, badnessInt k R n u (y, clampVec R a) = 1 := fun u hu ↦ by
    have huRb : |u| ≤ auxRb k R := abs_le.mpr (hsub hu)
    have hz_u : (u : ℂ) + Complex.I * (y : ℂ) ∈ closedBall (0 : ℂ) (auxRlip k R) := by
      rw [mem_closedBall_zero_iff]
      calc ‖(u : ℂ) + Complex.I * (y : ℂ)‖
          ≤ ‖(u : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
        _ = |u| + |y| := by simp
        _ ≤ auxRb k R + 1 := add_le_add huRb hy
    have hz_x : (x : ℂ) + Complex.I * (y : ℂ) ∈ closedBall (0 : ℂ) (auxRlip k R) := by
      rw [mem_closedBall_zero_iff]
      calc ‖(x : ℂ) + Complex.I * (y : ℂ)‖
          ≤ ‖(x : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
        _ = |x| + |y| := by simp
        _ ≤ auxRb k R + 1 := add_le_add (abs_le.mpr hx_mem) hy
    have hdiff := weierstrassPoly_lipschitz (zero_le_one.trans (one_le_auxR' k R))
      (one_le_auxRlip k R) (clampVec_abs_le_auxR' k R a) hz_u hz_x
    have hdist : ‖((u : ℂ) + Complex.I * (y : ℂ)) - ((x : ℂ) + Complex.I * (y : ℂ))‖ =
        |u - x| := by
      rw [show ((u : ℂ) + Complex.I * (y : ℂ)) - ((x : ℂ) + Complex.I * (y : ℂ)) =
          ((u - x : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    have hnorm_u :
        ‖weierstrassPoly k ((u : ℂ) + Complex.I * (y : ℂ)) (clampVec R a)‖ ≤ auxH k n ^ k / 2 := by
      have hdiff' :
          ‖weierstrassPoly k ((u : ℂ) + Complex.I * (y : ℂ)) (clampVec R a) -
              weierstrassPoly k ((x : ℂ) + Complex.I * (y : ℂ)) (clampVec R a)‖ ≤
            auxLp k R * |u - x| := by
        dsimp only [auxLp]
        rw [← hdist]
        exact hdiff
      have htri :
          ‖weierstrassPoly k ((u : ℂ) + Complex.I * (y : ℂ)) (clampVec R a)‖ ≤
            ‖weierstrassPoly k ((x : ℂ) + Complex.I * (y : ℂ)) (clampVec R a)‖ +
              auxLp k R * |u - x| := by
        calc ‖weierstrassPoly k ((u : ℂ) + Complex.I * (y : ℂ)) (clampVec R a)‖
            = ‖weierstrassPoly k ((x : ℂ) + Complex.I * (y : ℂ)) (clampVec R a) +
                (weierstrassPoly k ((u : ℂ) + Complex.I * (y : ℂ)) (clampVec R a) -
                  weierstrassPoly k ((x : ℂ) + Complex.I * (y : ℂ)) (clampVec R a))‖ := by
              rw [add_sub_cancel]
          _ ≤ ‖weierstrassPoly k ((x : ℂ) + Complex.I * (y : ℂ)) (clampVec R a)‖ +
                ‖weierstrassPoly k ((u : ℂ) + Complex.I * (y : ℂ)) (clampVec R a) -
                  weierstrassPoly k ((x : ℂ) + Complex.I * (y : ℂ)) (clampVec R a)‖ :=
              norm_add_le _ _
          _ ≤ ‖weierstrassPoly k ((x : ℂ) + Complex.I * (y : ℂ)) (clampVec R a)‖ +
                auxLp k R * |u - x| := add_le_add le_rfl hdiff'
      have hLp_ne : auxLp k R ≠ 0 := by linarith [one_le_auxLp hk R]
      have hLp_u : auxLp k R * |u - x| ≤ auxH k n ^ k / 4 := by
        calc auxLp k R * |u - x|
            ≤ auxLp k R * auxDn k R n := mul_le_mul_of_nonneg_left (hclose u hu)
                (zero_le_one.trans (one_le_auxLp hk R))
          _ = auxH k n ^ k / 4 := by
              dsimp [auxDn]
              field_simp [hLp_ne]
      linarith
    have hns_le :
        Complex.normSq (weierstrassPoly k ((u : ℂ) + Complex.I * (y : ℂ)) (clampVec R a)) /
          auxH k n ^ (2 * k) ≤ 1 / 4 := by
      rw [Complex.normSq_eq_norm_sq, div_le_iff₀ (pow_pos (auxH_pos k n) (2 * k))]
      have hsq :
          ‖weierstrassPoly k ((u : ℂ) + Complex.I * (y : ℂ)) (clampVec R a)‖ ^ 2 ≤
            (auxH k n ^ k / 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_u 2
      have heq : (auxH k n ^ k / 2) ^ 2 = (1 / 4 : ℝ) * auxH k n ^ (2 * k) := by
        rw [div_pow, ← pow_mul, mul_comm k 2]
        ring
      linarith
    dsimp only [badnessInt]
    rw [clampVec_idem, scalarClamp_eq_self (by linarith [four_le_auxRb k R]) huRb,
      scalarClamp_eq_self zero_lt_two (hy.trans (by norm_num)), smoothStep_zero_of_le hns_le,
      sub_zero]
  have hcont_integ :
      ContinuousOn (fun u ↦ badnessInt k R n u (y, clampVec R a))
        (Set.Icc (-auxRb k R) (auxRb k R)) := by
    have hB : ContDiff ℝ ∞ (fun u : ℝ ↦ badnessInt k R n u (y, clampVec R a)) :=
      (polySmoothBound_contDiff (polySmoothBound_badnessInt k R) n).comp
        (contDiff_id.prodMk contDiff_const)
    exact hB.continuous.continuousOn
  have hmono :
      (∫ u in Set.Icc u₁ u₂, badnessInt k R n u (y, clampVec R a)) ≤
        badnessBn k R n (y, clampVec R a) :=
    setIntegral_mono_set hcont_integ.integrableOn_Icc
      (Eventually.of_forall fun u ↦ by
        dsimp [badnessInt]
        linarith [smoothStep_le_one (Complex.normSq
          (weierstrassPoly k ((scalarClamp (auxRb k R) u : ℂ) + Complex.I * (scalarClamp 2 y : ℂ))
            (clampVec (auxR' k R) (clampVec R a))) / auxH k n ^ (2 * k))])
      (Eventually.of_forall hsub)
  have hlow : auxDn k R n ≤ badnessBn k R n (y, clampVec R a) := by
    have heq : (∫ u in Set.Icc u₁ u₂, badnessInt k R n u (y, clampVec R a)) =
        ∫ _ in Set.Icc u₁ u₂, (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Icc hval1
    rw [heq, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le hu₁₂, hlen] at hmono
    exact hmono
  have hdiv1 : 1 / 2 ≤ badnessBn k R n (y, clampVec R a) / auxDn k R n := by
    linarith [(one_le_div (auxDn_pos hk R n)).mpr hlow]
  apply hD
  dsimp only [stripDetector]
  rw [smoothStep_one_of_ge hdiv1, sub_self]

private lemma polySmoothBound_accumG {k : ℕ} (hk : 1 ≤ k) (R : ℝ) :
    PolySmoothBound (accumG k R) := by
  let q_t : ℝ × (ℝ × (Fin k → ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin k → ℝ))
  let q_y : ℝ × (ℝ × (Fin k → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin k → ℝ)))
  let q_a : ℝ × (ℝ × (Fin k → ℝ)) →L[ℝ] Fin k → ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin k → ℝ)))
  have hkt : PolySmoothBound (fun (_ : ℤ) (q : ℝ × (ℝ × (Fin k → ℝ))) ↦ scalarClamp 1 q.1) :=
    polySmoothBound_comp_clm q_t (polySmoothBound_scalarClamp zero_lt_one)
  have hky : PolySmoothBound (fun (_ : ℤ) (q : ℝ × (ℝ × (Fin k → ℝ))) ↦ scalarClamp 2 q.2.1) :=
    polySmoothBound_comp_clm q_y (polySmoothBound_scalarClamp zero_lt_two)
  obtain ⟨hb_cd, hb_supp⟩ := contDiff_and_hasCompactSupport_clampVec (k := k) R
  have hba : PolySmoothBound (fun (_ : ℤ) (q : ℝ × (ℝ × (Fin k → ℝ))) ↦ clampVec R q.2.2) :=
    polySmoothBound_comp_clm q_a (polySmoothBound_of_hasCompactSupport hb_cd hb_supp)
  have hDn0_comp := polySmoothBound_comp (polySmoothBound_stripDetector hk R)
    (polySmoothBound_prodMk (polySmoothBound_mul hkt hky) hba)
  exact polySmoothBoundOn_integral_compact isCompact_Icc
    (polySmoothBoundOn_of_prod (Set.Icc (0 : ℝ) 1) (polySmoothBound_mul hky hDn0_comp))

private lemma accumG_eq_interval {k : ℕ} (R : ℝ) (n : ℤ) (a : Fin k → ℝ) {y : ℝ} (hy : |y| ≤ 2) :
    accumG k R n (y, a) = ∫ u in (0 : ℝ)..y, stripDetector k R n (u, clampVec R a) := by
  have heq1 : accumG k R n (y, a) =
      ∫ t in Set.Icc (0 : ℝ) 1, y * stripDetector k R n (t * y, clampVec R a) := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    rw [scalarClamp_eq_self zero_lt_two hy, scalarClamp_eq_self zero_lt_one
      (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
  rw [heq1, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
  by_cases hy0 : y = 0
  · subst hy0; simp
  · rw [intervalIntegral.integral_comp_mul_right (fun u ↦ stripDetector k R n (u, clampVec R a))
      hy0, smul_eq_mul, zero_mul, one_mul, mul_inv_cancel_left₀ hy0]

private lemma accumG_hasDeriv {k : ℕ} (hk : 1 ≤ k) (R : ℝ) (n : ℤ) (a : Fin k → ℝ) {y : ℝ}
    (hy : |y| < 2) :
    HasDerivAt (fun y' ↦ accumG k R n (y', a)) (stripDetector k R n (y, clampVec R a)) y := by
  have hcont : Continuous (fun u ↦ stripDetector k R n (u, clampVec R a)) :=
    (polySmoothBound_contDiff (polySmoothBound_stripDetector hk R) n).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hid :
      HasDerivAt (fun y' ↦ ∫ u in (0 : ℝ)..y', stripDetector k R n (u, clampVec R a))
        (stripDetector k R n (y, clampVec R a)) y :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 y)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  refine hid.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds y (sub_pos.mpr hy)] with y' hy'
  rw [Metric.mem_ball, Real.dist_eq] at hy'
  have hy'2 : |y'| ≤ 2 := by
    have htri := abs_sub_abs_le_abs_sub y' y
    linarith [(abs_le.mp (le_of_lt hy')).1, (abs_le.mp (le_of_lt hy')).2]
  exact accumG_eq_interval R n a hy'2

private lemma accumG_le_half {k : ℕ} (hk : 1 ≤ k) (R : ℝ) (n : ℤ) (a : Fin k → ℝ) {y : ℝ}
    (hy : |y| ≤ auxH k n / 2) : |accumG k R n (y, a)| ≤ auxH k n / 2 := by
  have hy2 : |y| ≤ 2 :=
    hy.trans ((half_le_self (auxH_pos k n).le).trans ((auxH_le k n).trans (by norm_num)))
  have heq : accumG k R n (y, a) =
      y * ∫ t in Set.Icc (0 : ℝ) 1, stripDetector k R n (t * y, clampVec R a) := by
    dsimp [accumG]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    rw [scalarClamp_eq_self zero_lt_two hy2, scalarClamp_eq_self zero_lt_one
      (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
  have hcont : ContinuousOn (fun t ↦ stripDetector k R n (t * y, clampVec R a)) (Set.Icc 0 1) :=
    ((polySmoothBound_contDiff (polySmoothBound_stripDetector hk R) n).continuous.comp
      ((continuous_id.mul continuous_const).prodMk continuous_const)).continuousOn
  have hnn : 0 ≤ ∫ t in Set.Icc (0 : ℝ) 1, stripDetector k R n (t * y, clampVec R a) :=
    setIntegral_nonneg measurableSet_Icc fun t _ ↦ stripDetector_nonneg k R n (t * y, clampVec R a)
  have hle1 : (∫ t in Set.Icc (0 : ℝ) 1, stripDetector k R n (t * y, clampVec R a)) ≤ 1 := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1) volume :=
      continuousOn_const.integrableOn_Icc
    have hmono := setIntegral_mono_on hcont.integrableOn_Icc hconst
      measurableSet_Icc fun t _ ↦ stripDetector_le_one k R n (t * y, clampVec R a)
    simpa [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one] using hmono
  rw [heq, abs_mul, abs_of_nonneg hnn]
  calc |y| * ∫ t in Set.Icc (0 : ℝ) 1, stripDetector k R n (t * y, clampVec R a)
      ≤ |y| * 1 := mul_le_mul_of_nonneg_left hle1 (abs_nonneg y)
    _ ≤ auxH k n / 2 := by linarith

private lemma accumG_ge_strip {k : ℕ} (hk : 1 ≤ k) (R : ℝ) (n : ℤ) (a : Fin k → ℝ)
    (s : Fin (k + 1))
    (hs : ∀ z : ℂ, weierstrassPoly k z (clampVec R a) = 0 →
      z.im ∉ Set.Ioo ((3 * (s : ℝ) + 1) * auxH k n) ((3 * (s : ℝ) + 4) * auxH k n) ∧
      (-z.im) ∉ Set.Ioo ((3 * (s : ℝ) + 1) * auxH k n) ((3 * (s : ℝ) + 4) * auxH k n))
    {y : ℝ} (hylb : (3 * (s : ℝ) + 3) * auxH k n ≤ |y|) (hyub : |y| ≤ 2) :
    auxH k n ≤ |accumG k R n (y, a)| := by
  have hypos : 0 < |y| := lt_of_lt_of_le (mul_pos (by positivity) (auxH_pos k n)) hylb
  have heq : accumG k R n (y, a) =
      y * ∫ t in Set.Icc (0 : ℝ) 1, stripDetector k R n (t * y, clampVec R a) := by
    dsimp [accumG]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    rw [scalarClamp_eq_self zero_lt_two hyub, scalarClamp_eq_self zero_lt_one
      (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
  let t₁ : ℝ := (3 * (s : ℝ) + 2) * auxH k n / |y|
  let t₂ : ℝ := (3 * (s : ℝ) + 3) * auxH k n / |y|
  have ht10 : 0 ≤ t₁ := div_nonneg (by positivity [auxH_pos k n]) hypos.le
  have ht12 : t₁ ≤ t₂ := div_le_div_of_nonneg_right (by linarith [auxH_pos k n]) hypos.le
  have ht21 : t₂ ≤ 1 := (div_le_one hypos).mpr hylb
  have hsub : Set.Icc t₁ t₂ ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦ ⟨ht10.trans ht.1, ht.2.trans ht21⟩
  have hval1 : ∀ t ∈ Set.Icc t₁ t₂, stripDetector k R n (t * y, clampVec R a) = 1 := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht10.trans ht.1
    have him : |t * y| ∈ Set.Icc ((3 * (s : ℝ) + 2) * auxH k n) ((3 * (s : ℝ) + 3) * auxH k n) := by
      rw [abs_mul, abs_of_nonneg ht0]
      constructor
      · calc (3 * (s : ℝ) + 2) * auxH k n = t₁ * |y| := (div_mul_cancel₀ _ hypos.ne').symm
          _ ≤ t * |y| := mul_le_mul_of_nonneg_right ht.1 hypos.le
      · calc t * |y| ≤ t₂ * |y| := mul_le_mul_of_nonneg_right ht.2 hypos.le
          _ = (3 * (s : ℝ) + 3) * auxH k n := div_mul_cancel₀ _ hypos.ne'
    exact stripDetector_eq_one_of_strip R n a s hs him
  have hcont : ContinuousOn (fun t ↦ stripDetector k R n (t * y, clampVec R a)) (Set.Icc 0 1) :=
    ((polySmoothBound_contDiff (polySmoothBound_stripDetector hk R) n).continuous.comp
      ((continuous_id.mul continuous_const).prodMk continuous_const)).continuousOn
  have hmono : (∫ t in Set.Icc t₁ t₂, stripDetector k R n (t * y, clampVec R a)) ≤
      ∫ t in Set.Icc (0 : ℝ) 1, stripDetector k R n (t * y, clampVec R a) :=
    setIntegral_mono_set hcont.integrableOn_Icc
      (Eventually.of_forall fun t ↦ stripDetector_nonneg k R n (t * y, clampVec R a))
      (Eventually.of_forall hsub)
  have hlow_int : auxH k n / |y| ≤
      ∫ t in Set.Icc (0 : ℝ) 1, stripDetector k R n (t * y, clampVec R a) := by
    have heq1 : (∫ t in Set.Icc t₁ t₂, stripDetector k R n (t * y, clampVec R a)) =
        ∫ _ in Set.Icc t₁ t₂, (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Icc hval1
    rw [heq1, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le ht12] at hmono
    have hdiff : t₂ - t₁ = auxH k n / |y| := by dsimp [t₁, t₂]; ring
    linarith
  have hnn_int : 0 ≤ ∫ t in Set.Icc (0 : ℝ) 1, stripDetector k R n (t * y, clampVec R a) :=
    (div_nonneg (auxH_pos k n).le hypos.le).trans hlow_int
  rw [heq, abs_mul, abs_of_nonneg hnn_int]
  calc auxH k n = |y| * (auxH k n / |y|) := (mul_div_cancel₀ _ hypos.ne').symm
    _ ≤ |y| * ∫ t in Set.Icc (0 : ℝ) 1, stripDetector k R n (t * y, clampVec R a) :=
        mul_le_mul_of_nonneg_left hlow_int hypos.le

private lemma polySmoothBound_cutoffOuter :
    PolySmoothBound (fun (_ : ℤ) y ↦ cutoffOuter y) := by
  have hcd : ContDiff ℝ ∞ cutoffOuter :=
    (polySmoothBound_contDiff polySmoothBound_one_sub_smoothStep 0).comp (contDiff_id.pow 2)
  have hsupp : HasCompactSupport cutoffOuter :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 1) fun y hy ↦ by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at hy
      have hy2 : 1 / 2 ≤ y ^ 2 := by nlinarith [sq_abs y]
      dsimp only [cutoffOuter]
      rw [smoothStep_one_of_ge hy2, sub_self]
  exact polySmoothBound_of_hasCompactSupport hcd hsupp

private lemma polySmoothBound_cutoffY {k : ℕ} (hk : 1 ≤ k) (R : ℝ) :
    PolySmoothBound (cutoffY k R) := by
  have houter : PolySmoothBound (fun (_ : ℤ) (p : ℝ × (Fin k → ℝ)) ↦ cutoffOuter p.1) :=
    polySmoothBound_comp_clm (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)) polySmoothBound_cutoffOuter
  have hh2 : PolySmoothBound (fun n (_ : ℝ × (Fin k → ℝ)) ↦ (auxH k n ^ 2)⁻¹) :=
    polySmoothBound_const_fun ⟨2, (8 * ((k : ℝ) + 2)) ^ 2, by positivity, fun n ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (auxH_pos k n).le _))]
      simp [auxH, scaleS, inv_pow, mul_pow]⟩
  have hinner := polySmoothBound_comp (g := fun (_ : ℤ) r ↦ 1 - smoothStep r)
    polySmoothBound_one_sub_smoothStep
    (polySmoothBound_mul (polySmoothBound_pow (polySmoothBound_accumG hk R) 2) hh2)
  have heq : cutoffY k R =
      fun n p ↦ cutoffOuter p.1 • (1 - smoothStep (accumG k R n p ^ 2 * (auxH k n ^ 2)⁻¹)) := by
    ext n p
    simp only [cutoffY, smul_eq_mul, div_eq_mul_inv]
  rw [heq]
  exact polySmoothBound_smul houter hinner

private lemma cutoffY_zero_of_strip {k : ℕ} (hk : 1 ≤ k) (R : ℝ) (n : ℤ) (a : Fin k → ℝ)
    (s : Fin (k + 1))
    (hs : ∀ z : ℂ, weierstrassPoly k z (clampVec R a) = 0 →
      z.im ∉ Set.Ioo ((3 * (s : ℝ) + 1) * auxH k n) ((3 * (s : ℝ) + 4) * auxH k n) ∧
      (-z.im) ∉ Set.Ioo ((3 * (s : ℝ) + 1) * auxH k n) ((3 * (s : ℝ) + 4) * auxH k n))
    {y : ℝ} (hy : (3 * (s : ℝ) + 3) * auxH k n ≤ |y|) : cutoffY k R n (y, a) = 0 := by
  dsimp only [cutoffY, cutoffOuter]
  by_cases hy1 : 1 ≤ |y|
  · have hy2 : 1 / 2 ≤ y ^ 2 := by rw [← sq_abs y]; nlinarith
    rw [smoothStep_one_of_ge hy2, sub_self, zero_mul]
  · rw [not_le] at hy1
    have hG := accumG_ge_strip hk R n a s hs hy (hy1.le.trans (by norm_num))
    have hdiv : 1 / 2 ≤ accumG k R n (y, a) ^ 2 / auxH k n ^ 2 := by
      have hsq : auxH k n ^ 2 ≤ accumG k R n (y, a) ^ 2 := by
        rw [← sq_abs (accumG k R n (y, a))]
        nlinarith [auxH_pos k n, abs_nonneg (accumG k R n (y, a))]
      linarith [(one_le_div (pow_pos (auxH_pos k n) 2)).mpr hsq]
    rw [smoothStep_one_of_ge hdiv, sub_self, mul_zero]

private lemma cutoffY_one {k : ℕ} (hk : 1 ≤ k) (R : ℝ) (n : ℤ) (a : Fin k → ℝ) {y : ℝ}
    (hy : |y| ≤ auxH k n / 2) : cutoffY k R n (y, a) = 1 := by
  have hy12 : |y| ≤ 1 / 2 := hy.trans (by linarith [auxH_le k n])
  have hy2 : y ^ 2 ≤ 1 / 4 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
  have hG := accumG_le_half hk R n a hy
  have hG2 : accumG k R n (y, a) ^ 2 / auxH k n ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (pow_pos (auxH_pos k n) 2), ← sq_abs (accumG k R n (y, a))]
    nlinarith [abs_nonneg (accumG k R n (y, a)), auxH_pos k n]
  dsimp only [cutoffY, cutoffOuter]
  rw [smoothStep_zero_of_le hy2, smoothStep_zero_of_le hG2, sub_zero, mul_one]

private lemma cutoffX_one (k : ℕ) (R : ℝ) {x : ℝ} (hx : |x| ≤ auxRb k R) :
    cutoffX k R x = 1 := by
  have hx2 : x ^ 2 ≤ auxRb k R ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
  have hle : (x ^ 2 - auxRb k R ^ 2) / (4 * auxRb k R + 4) ≤ 1 / 4 :=
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [four_le_auxRb k R])).trans
      (by norm_num)
  dsimp only [cutoffX]
  rw [smoothStep_zero_of_le hle, sub_zero]

private lemma cutoffX_zero (k : ℕ) (R : ℝ) {x : ℝ} (hx : auxRb k R + 2 ≤ |x|) :
    cutoffX k R x = 0 := by
  have hsq : auxRb k R ^ 2 + 4 * auxRb k R + 4 ≤ x ^ 2 := by
    rw [← sq_abs x]
    nlinarith [four_le_auxRb k R]
  have hge : 1 / 2 ≤ (x ^ 2 - auxRb k R ^ 2) / (4 * auxRb k R + 4) := by
    rw [le_div_iff₀ (by linarith [four_le_auxRb k R])]
    nlinarith [four_le_auxRb k R]
  dsimp only [cutoffX]
  rw [smoothStep_one_of_ge hge, sub_self]

private lemma polySmoothBound_cutoffX (k : ℕ) (R : ℝ) :
    PolySmoothBound (fun (_ : ℤ) x ↦ cutoffX k R x) :=
  polySmoothBound_of_hasCompactSupport
    ((polySmoothBound_contDiff polySmoothBound_one_sub_smoothStep 0).comp
      (((contDiff_id.pow 2).sub contDiff_const).div_const _))
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (auxRb k R + 2)) fun x hx ↦ by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at hx
      exact cutoffX_zero k R hx.le)

private lemma polySmoothBound_extU {k : ℕ} (hk : 1 ≤ k) (R : ℝ) :
    PolySmoothBound (extU k R) := by
  have hcoeff : PolySmoothBound (fun n (_ : ℝ) ↦ -Real.pi * ((n : ℝ) / scaleS n)) :=
    polySmoothBound_const_fun ⟨0, Real.pi, Real.pi_pos.le, fun n ↦ by
      have hdiv : |(n : ℝ)| / scaleS n ≤ 1 := by
        rw [div_le_one (scaleS_pos n)]; dsimp [scaleS]; linarith
      calc ‖-Real.pi * ((n : ℝ) / scaleS n)‖
          = Real.pi * (|(n : ℝ)| / scaleS n) := by
            rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_div,
              abs_of_pos (scaleS_pos n)]
        _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left hdiv Real.pi_pos.le
        _ = Real.pi * (1 + |(n : ℝ)|) ^ 0 := by simp⟩
  have hE10 : PolySmoothBound envE10 :=
    polySmoothBound_mul polySmoothBound_cutoffOuter
      (polySmoothBound_comp polySmoothBound_expClamp
        (polySmoothBound_mul hcoeff (polySmoothBound_scalarClamp zero_lt_one)))
  have hS_bd : ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n : ℤ, |scaleS n| ≤ C * (1 + |(n : ℝ)|) ^ p :=
    ⟨1, 1, zero_le_one, fun n ↦ by rw [abs_of_pos (scaleS_pos n)]; simp [scaleS]⟩
  have hE1 : PolySmoothBound (fun n y ↦ envE10 n (scaleS n * y)) := by
    simpa only [smul_eq_mul, add_zero] using
      polySmoothBound_comp_const_smul_add hS_bd (fun _ ↦ (0 : ℝ)) hE10
  have hE2 : PolySmoothBound (fun n x ↦
      (cutoffX k R x : ℂ) * Complex.exp (Real.pi * Complex.I * n * x)) :=
    polySmoothBound_mul (polySmoothBound_ofReal (polySmoothBound_cutoffX k R))
      polySmoothBound_cexp_fourier
  have h1 : PolySmoothBound (fun n (p : ℂ × (Fin k → ℝ)) ↦ (cutoffY k R n (p.1.im, p.2) : ℂ)) :=
    polySmoothBound_ofReal (polySmoothBound_comp_clm
      (ContinuousLinearMap.prod
        (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ (Fin k → ℝ)))
        (ContinuousLinearMap.snd ℝ ℂ (Fin k → ℝ))) (polySmoothBound_cutoffY hk R))
  have h2 : PolySmoothBound (fun n (p : ℂ × (Fin k → ℝ)) ↦
      (cutoffX k R p.1.re : ℂ) * Complex.exp (Real.pi * Complex.I * n * p.1.re)) :=
    polySmoothBound_comp_clm (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ (Fin k → ℝ))) hE2
  have h3 : PolySmoothBound (fun n (p : ℂ × (Fin k → ℝ)) ↦ (envE10 n (scaleS n * p.1.im) : ℂ)) :=
    polySmoothBound_ofReal
      (polySmoothBound_comp_clm (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ (Fin k → ℝ))) hE1)
  exact polySmoothBound_mul (polySmoothBound_mul h1 h2) h3

private lemma extU_eq_exp {k : ℕ} (hk : 1 ≤ k) (R : ℝ) (n : ℤ) (z : ℂ) (a : Fin k → ℝ) :
    extU k R n (z, a) =
      (cutoffX k R z.re : ℂ) * (cutoffY k R n (z.im, a) : ℂ) *
        Complex.exp (Real.pi * Complex.I * n * z) := by
  by_cases hχ0 : cutoffY k R n (z.im, a) = 0
  · simp [extU, hχ0]
  · obtain ⟨s, hs⟩ := exists_rootFree_strip (clampVec R a) (auxH_pos k n)
    have him_lt : |z.im| < (3 * (s : ℝ) + 3) * auxH k n := by
      by_contra hge
      exact hχ0 (cutoffY_zero_of_strip hk R n a s hs (not_lt.mp hge))
    have him_scale : |scaleS n * z.im| ≤ 1 / 2 := by
      have h1 : |z.im| ≤ 3 / (8 * scaleS n) := him_lt.le.trans (auxH_top_bound k n s)
      rw [abs_mul, abs_of_pos (scaleS_pos n)]
      calc scaleS n * |z.im| ≤ scaleS n * (3 / (8 * scaleS n)) :=
            mul_le_mul_of_nonneg_left h1 (scaleS_pos n).le
        _ = 3 / 8 := by have hsne := (scaleS_pos n).ne'; field_simp [hsne]
        _ ≤ 1 / 2 := by norm_num
    have hu2 : (scaleS n * z.im) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs (scaleS n * z.im)]; nlinarith [abs_nonneg (scaleS n * z.im)]
    have hψ1 : cutoffOuter (scaleS n * z.im) = 1 := by
      dsimp only [cutoffOuter]
      rw [smoothStep_zero_of_le hu2, sub_zero]
    have hcl1 : scalarClamp 1 (scaleS n * z.im) = scaleS n * z.im :=
      scalarClamp_eq_self zero_lt_one (him_scale.trans (by norm_num))
    have harg_bd : |-Real.pi * ((n : ℝ) / scaleS n) * (scaleS n * z.im)| ≤ 3 * Real.pi := by
      have hns : |(n : ℝ) / scaleS n| ≤ 1 := by
        rw [abs_div, abs_of_pos (scaleS_pos n), div_le_one (scaleS_pos n)]
        dsimp [scaleS]; linarith
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos]
      calc Real.pi * |(n : ℝ) / scaleS n| * |scaleS n * z.im|
          ≤ Real.pi * 1 * (1 / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hns Real.pi_pos.le) him_scale
              (abs_nonneg _) (by positivity)
        _ ≤ 3 * Real.pi := by linarith [Real.pi_pos]
    have hE1_eq : envE10 n (scaleS n * z.im) = Real.exp (-Real.pi * (n : ℝ) * z.im) := by
      dsimp [envE10]
      rw [hψ1, one_mul, hcl1, expClamp_eq_exp harg_bd]
      congr 1
      have hsne := (scaleS_pos n).ne'
      field_simp [hsne]
    have hz_split : (Real.pi * Complex.I * n * z : ℂ) =
        Real.pi * Complex.I * n * (z.re : ℂ) + ((-Real.pi * (n : ℝ) * z.im : ℝ) : ℂ) := by
      conv_lhs => rw [← Complex.re_add_im z]
      push_cast
      have : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (Real.pi * n * z.im : ℂ) * this
    rw [hz_split, Complex.exp_add, ← Complex.ofReal_exp]
    dsimp [extU]
    rw [hE1_eq]
    ring

private lemma extU_supp (k : ℕ) (R : ℝ) (n : ℤ) (a : Fin k → ℝ) {z : ℂ}
    (hz : z ∉ closedBall (0 : ℂ) (auxRZ k R)) : extU k R n (z, a) = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hz
  by_cases him : 1 < |z.im|
  · have him2 : 1 / 2 ≤ z.im ^ 2 := by rw [← sq_abs z.im]; nlinarith
    dsimp only [extU, cutoffY, cutoffOuter]
    rw [smoothStep_one_of_ge him2, sub_self, zero_mul, Complex.ofReal_zero, zero_mul, zero_mul]
  · rw [not_lt] at him
    have hre : auxRb k R + 2 < |z.re| := by
      have htri := Complex.norm_le_abs_re_add_abs_im z
      dsimp [auxRZ] at hz
      linarith
    simp [extU, cutoffX_zero k R hre.le]

private lemma extDbar_supp (k : ℕ) (R : ℝ) (n : ℤ) (a : Fin k → ℝ) {z : ℂ}
    (hz : z ∉ closedBall (0 : ℂ) (auxRZ k R)) : extDbar k R n (z, a) = 0 := by
  have hev : (fun w ↦ extU k R n (w, a)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [(isClosed_closedBall (x := (0 : ℂ)) (ε := auxRZ k R)).isOpen_compl.mem_nhds
      hz] with w hw
    exact extU_supp k R n a hw
  dsimp [extDbar]
  rw [hev.conjWirtingerDeriv_eq, (differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero,
    zero_apply]

private lemma polySmoothBound_extDbar {k : ℕ} (hk : 1 ≤ k) (R : ℝ) :
    PolySmoothBound (extDbar k R) := by
  have hU := polySmoothBound_extU hk R
  have hDbar_eq : ∀ n (p : ℂ × (Fin k → ℝ)), extDbar k R n p =
      (2 : ℂ)⁻¹ * (fderiv ℝ (extU k R n) p ((1 : ℂ), 0) +
        Complex.I * fderiv ℝ (extU k R n) p (Complex.I, 0)) := by
    intro n ⟨z, a⟩
    have hcomp (v : ℂ) :
        fderiv ℝ (fun w ↦ extU k R n (w, a)) z v = fderiv ℝ (extU k R n) (z, a) (v, 0) := by
      have hfd := ((polySmoothBound_contDiff hU n).differentiable (by simp)
        (z, a)).hasFDerivAt.comp z
        ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (𝕜 := ℝ) a z))
      have hfun : (extU k R n ∘ fun x ↦ (id x, a)) = fun w ↦ extU k R n (w, a) := rfl
      rw [hfun] at hfd
      rw [hfd.fderiv]
      rfl
    dsimp [extDbar]
    rw [TauCeti.conjWirtingerDeriv_apply]
    simp only [smul_eq_mul, mul_one, hcomp 1, hcomp Complex.I]
  have h1 := polySmoothBound_fderiv_apply hU ((1 : ℂ), (0 : Fin k → ℝ))
  have hI := polySmoothBound_fderiv_apply hU (Complex.I, (0 : Fin k → ℝ))
  have htot := polySmoothBound_mul
    (polySmoothBound_const_fun (E := ℂ × (Fin k → ℝ)) (c := fun _ ↦ (2 : ℂ)⁻¹)
      ⟨0, ‖(2 : ℂ)⁻¹‖, norm_nonneg _, fun _ ↦ by simp⟩)
    (polySmoothBound_add h1 (polySmoothBound_mul
      (polySmoothBound_const_fun (c := fun _ ↦ Complex.I) ⟨0, 1, zero_le_one, fun _ ↦ by simp⟩)
      hI))
  simpa only [← hDbar_eq] using htot

private lemma cutoffZ_eq {k : ℕ} (R : ℝ) {z : ℂ} (hz : ‖z‖ ≤ auxRZ k R) :
    cutoffZ k R z = z := by
  have hz2 : 2 * Complex.normSq z / (2 * auxRZ k R ^ 2) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq, div_le_one (by positivity [auxRZ_pos k R])]
    nlinarith [norm_nonneg z]
  have hst : Real.smoothTransition (2 - 2 * Complex.normSq z / (2 * auxRZ k R ^ 2)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [cutoffZ, hst, one_smul]

private lemma polySmoothBound_cutoffZ (k : ℕ) (R : ℝ) :
    PolySmoothBound (fun (_ : ℤ) z ↦ cutoffZ k R z) :=
  polySmoothBound_of_hasCompactSupport
    (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (contDiff_const.sub ((contDiff_const.mul contDiff_normSq).div_const _))).smul contDiff_id)
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * auxRZ k R)) fun z hz ↦ by
      rw [mem_closedBall_zero_iff, not_le] at hz
      have hz2 : 2 ≤ 2 * Complex.normSq z / (2 * auxRZ k R ^ 2) := by
        rw [Complex.normSq_eq_norm_sq, le_div_iff₀ (by positivity [auxRZ_pos k R])]
        nlinarith [norm_nonneg z, auxRZ_pos k R]
      have hst : Real.smoothTransition (2 - 2 * Complex.normSq z / (2 * auxRZ k R ^ 2)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [cutoffZ, hst, zero_smul])

private lemma extDbar_lower {k : ℕ} (hk : 1 ≤ k) (R : ℝ) (n : ℤ) (z : ℂ) (a : Fin k → ℝ)
    (hD : extDbar k R n (z, a) ≠ 0) :
    auxEta k n ≤ Complex.normSq (weierstrassPoly k (cutoffZ k R z) (clampVec R a)) := by
  have hzRZ : ‖z‖ ≤ auxRZ k R := by
    by_contra hgt
    exact hD (extDbar_supp k R n a (by simpa [mem_closedBall_zero_iff] using hgt))
  rw [cutoffZ_eq R hzRZ]
  by_cases hre : auxRb k R ≤ |z.re|
  · have hz_ge : 2 + 2 * auxR' k R ≤ ‖z‖ := le_trans hre (Complex.abs_re_le_norm z)
    have hge1 := norm_weierstrassPoly_ge_one hk (one_le_auxR' k R)
      (clampVec_abs_le_auxR' k R a) hz_ge
    have hsq1 : 1 ≤ Complex.normSq (weierstrassPoly k z (clampVec R a)) := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith
    exact (auxEta_le_one k n).trans hsq1
  · rw [not_le] at hre
    have him_half : |z.im| < 1 / 2 := by
      by_contra him_ge
      rw [not_lt] at him_ge
      obtain ⟨s, hs⟩ := exists_rootFree_strip (clampVec R a) (auxH_pos k n)
      let δ : ℝ := min (auxRb k R - |z.re|) (1 / 16)
      have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
      have hev : (fun w ↦ extU k R n (w, a)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
        rw [Metric.mem_ball, Complex.dist_eq] at hw
        have hw_im_diff : |w.im - z.im| < 1 / 16 :=
          (Complex.abs_im_le_norm (w - z)).trans_lt (hw.trans_le (min_le_right _ _))
        have hw_im : 7 / 16 < |w.im| := by
          have := abs_sub_abs_le_abs_sub z.im w.im
          rw [abs_sub_comm] at hw_im_diff
          linarith [(abs_le.mp hw_im_diff.le).1, (abs_le.mp hw_im_diff.le).2]
        have hs_ub : (3 * (s : ℝ) + 3) * auxH k n ≤ 3 / 8 := by
          calc (3 * (s : ℝ) + 3) * auxH k n ≤ 3 / (8 * scaleS n) := auxH_top_bound k n s
            _ ≤ 3 / (8 * 1) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity)
                  (by linarith [one_le_scaleS n])
            _ = 3 / 8 := by norm_num
        have hw_strip : (3 * (s : ℝ) + 3) * auxH k n ≤ |w.im| := by linarith
        simp [extU_eq_exp hk R n w a, cutoffY_zero_of_strip hk R n a s hs hw_strip]
      dsimp [extDbar] at hD
      rw [hev.conjWirtingerDeriv_eq, (differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero,
        zero_apply] at hD
      exact hD rfl
    have hDn_ne : stripDetector k R n (z.im, clampVec R a) ≠ 0 := by
      intro hDn0
      let δ : ℝ := min (auxRb k R - |z.re|) (1 / 2 - |z.im|)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      let ψ : ℝ → ℝ := fun y ↦ 1 - smoothStep (accumG k R n (y, a) ^ 2 / auxH k n ^ 2)
      have hψ_deriv : HasDerivAt ψ 0 z.im := by
        have hG := accumG_hasDeriv hk R n a (him_half.trans (by norm_num))
        rw [hDn0] at hG
        have hsq : HasDerivAt (fun y ↦ accumG k R n (y, a) ^ 2 / auxH k n ^ 2) 0 z.im := by
          simpa using ((hG.pow 2).div_const (auxH k n ^ 2))
        have hst_cd : ContDiff ℝ ∞ (fun r : ℝ ↦ 1 - smoothStep r) :=
          polySmoothBound_contDiff polySmoothBound_one_sub_smoothStep 0
        have hst_diff : DifferentiableAt ℝ (fun r : ℝ ↦ 1 - smoothStep r)
            (accumG k R n (z.im, a) ^ 2 / auxH k n ^ 2) :=
          hst_cd.differentiable (by simp) _
        simpa [ψ, Function.comp_def, mul_zero] using hst_diff.hasDerivAt.comp z.im hsq
      have hψ_im := hψ_deriv.hasFDerivAt.comp z (Complex.imCLM.hasFDerivAt (x := z))
      have hφ_comp := (Complex.ofRealCLM.hasFDerivAt (x := ψ z.im)).comp z hψ_im
      have hφ_fun : (⇑Complex.ofRealCLM ∘ (ψ ∘ Complex.im)) =
          fun w : ℂ ↦ (ψ w.im : ℂ) := rfl
      have h0_span : ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) = 0 := by ext; simp
      rw [hφ_fun, h0_span, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
        at hφ_comp
      have hE_diff : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (Real.pi * Complex.I * n * w)) z :=
        (differentiableAt_id.const_mul _).cexp
      have hev : (fun w ↦ extU k R n (w, a)) =ᶠ[𝓝 z]
          fun w ↦ (ψ w.im : ℂ) * Complex.exp (Real.pi * Complex.I * n * w) := by
        filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
        rw [Metric.mem_ball, Complex.dist_eq] at hw
        have hw_re : |w.re| ≤ auxRb k R := by
          have hdiff := (Complex.abs_re_le_norm (w - z)).trans_lt (hw.trans_le (min_le_left _ _))
          rw [Complex.sub_re] at hdiff
          have := abs_sub_abs_le_abs_sub w.re z.re
          linarith
        have hw_im : |w.im| ≤ 1 / 2 := by
          have hdiff := (Complex.abs_im_le_norm (w - z)).trans_lt (hw.trans_le (min_le_right _ _))
          rw [Complex.sub_im] at hdiff
          have := abs_sub_abs_le_abs_sub w.im z.im
          linarith
        have hw_im2 : w.im ^ 2 ≤ 1 / 4 := by rw [← sq_abs w.im]; nlinarith [abs_nonneg w.im]
        rw [extU_eq_exp hk R n w a, cutoffX_one k R hw_re, Complex.ofReal_one, one_mul]
        dsimp [cutoffY, cutoffOuter, ψ]
        rw [smoothStep_zero_of_le hw_im2, sub_zero, one_mul]
      have hmul : conjWirtingerDeriv
          (fun w ↦ (ψ w.im : ℂ) * Complex.exp (Real.pi * Complex.I * n * w)) z = 0 := by
        rw [TauCeti.conjWirtingerDeriv_fun_mul hφ_comp.differentiableAt
          (hE_diff.restrictScalars ℝ), hE_diff.conjWirtingerDeriv_eq_zero, smul_zero, zero_add]
        have hcd_zero : conjWirtingerDeriv (fun w : ℂ ↦ (ψ w.im : ℂ)) z = 0 := by
          ext v
          simp [TauCeti.conjWirtingerDeriv_apply, hφ_comp.fderiv]
        rw [hcd_zero, smul_zero]
      dsimp [extDbar] at hD
      rw [hev.conjWirtingerDeriv_eq, hmul, zero_apply] at hD
      exact hD rfl
    have hz_split : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
      rw [mul_comm, Complex.re_add_im]
    conv_rhs => rw [hz_split]
    exact stripDetector_ne_zero_lower hk R n a (him_half.le.trans (by norm_num)) hDn_ne z.re

private lemma polySmoothBound_divIntegrand {k : ℕ} (hk : 1 ≤ k) (R : ℝ) :
    PolySmoothBound (divIntegrand k R) := by
  have hη_bd : ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ n, (Real.sqrt (auxEta k n))⁻¹ ≤ C * (1 + |(n : ℝ)|) ^ p := by
    refine ⟨k, 4 * (8 * ((k : ℝ) + 2)) ^ k, by positivity, fun n ↦ ?_⟩
    have hsq : Real.sqrt (auxEta k n) = (1 / 4 : ℝ) * auxH k n ^ k := by
      dsimp [auxEta]
      rw [Real.sqrt_mul (by norm_num), show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), show 2 * k = k * 2 by ring, pow_mul,
        Real.sqrt_sq (pow_nonneg (auxH_pos k n).le k)]
    rw [hsq, mul_inv, show ((1 / 4 : ℝ)⁻¹) = 4 by norm_num,
      show auxH k n = (8 * ((k : ℝ) + 2) * scaleS n)⁻¹ from rfl, inv_pow, inv_inv, mul_pow]
    simp [scaleS, mul_assoc]
  obtain ⟨hb_cd, hb_supp⟩ := contDiff_and_hasCompactSupport_clampVec (k := k) R
  have hP_poly : PolySmoothBound (fun n (p : ℂ × (Fin k → ℝ)) ↦
      weierstrassPoly k (cutoffZ k R p.1) (clampVec R p.2)) :=
    polySmoothBound_weierstrassPoly
      (polySmoothBound_comp_clm (ContinuousLinearMap.fst ℝ ℂ (Fin k → ℝ))
        (polySmoothBound_cutoffZ k R))
      (polySmoothBound_comp_clm (ContinuousLinearMap.snd ℝ ℂ (Fin k → ℝ))
        (polySmoothBound_of_hasCompactSupport hb_cd hb_supp))
  exact polySmoothBound_mul
    (polySmoothBound_comp (polySmoothBound_safeInv (auxEta_pos k) hη_bd) hP_poly)
    (polySmoothBound_extDbar hk R)

/-! ### 2. Degree Zero and Positive Degree Fourier-Mode Division -/

private lemma exists_fourierMode_division_zero {R : ℝ} :
    ∃ (q : ℤ → ℝ × (Fin 0 → ℝ) → ℂ) (r : ℤ → Fin 0 → (Fin 0 → ℝ) → ℂ),
      (∀ n, ContDiff ℝ ∞ (q n)) ∧ (∀ n j, ContDiff ℝ ∞ (r n j)) ∧
      (∀ n : ℤ, ∀ (t : ℝ) (a : Fin 0 → ℝ), t ∈ Set.Icc (-1 : ℝ) 1 → ‖a‖ ≤ R →
        Complex.exp (Real.pi * Complex.I * n * t) =
          weierstrassPoly 0 (t : ℂ) a * q n (t, a) +
            ∑ j : Fin 0, r n j a * (t : ℂ) ^ (j : ℕ)) ∧
      (∀ m : ℕ, ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n : ℤ,
        (∀ d ≤ m, ∀ x : ℝ × (Fin 0 → ℝ),
          ‖iteratedFDeriv ℝ d (q n) x‖ ≤ C * (1 + |(n : ℝ)|) ^ p) ∧
        (∀ j, ∀ d ≤ m, ∀ a : Fin 0 → ℝ,
          ‖iteratedFDeriv ℝ d (r n j) a‖ ≤ C * (1 + |(n : ℝ)|) ^ p)) := by
  let q : ℤ → ℝ × (Fin 0 → ℝ) → ℂ := fun n x ↦ Complex.exp (Real.pi * Complex.I * n * x.1)
  let r : ℤ → Fin 0 → (Fin 0 → ℝ) → ℂ := fun _ j ↦ Fin.elim0 j
  have hq_poly : PolySmoothBound q :=
    polySmoothBound_comp_clm (ContinuousLinearMap.fst ℝ ℝ (Fin 0 → ℝ)) polySmoothBound_cexp_fourier
  refine ⟨q, r, fun n ↦ polySmoothBound_contDiff hq_poly n, fun _ j ↦ j.elim0,
    fun n t a _ _ ↦ by simp [q, weierstrassPoly_apply, mul_assoc], fun m ↦ ?_⟩
  obtain ⟨p, C, hC0, hC⟩ := polySmoothBound_bounds hq_poly m
  exact ⟨p, C, hC0, fun n ↦ ⟨fun d hd x ↦ hC n d hd x, fun j ↦ j.elim0⟩⟩

private lemma exists_fourierMode_division_pos {k : ℕ} (hk : 1 ≤ k) (R : ℝ) :
    ∃ (q : ℤ → ℝ × (Fin k → ℝ) → ℂ) (r : ℤ → Fin k → (Fin k → ℝ) → ℂ),
      (∀ n, ContDiff ℝ ∞ (q n)) ∧ (∀ n j, ContDiff ℝ ∞ (r n j)) ∧
      (∀ n : ℤ, ∀ (t : ℝ) (a : Fin k → ℝ), t ∈ Set.Icc (-1 : ℝ) 1 → ‖a‖ ≤ R →
        Complex.exp (Real.pi * Complex.I * n * t) =
          weierstrassPoly k (t : ℂ) a * q n (t, a) +
            ∑ j : Fin k, r n j a * (t : ℂ) ^ (j : ℕ)) ∧
      (∀ m : ℕ, ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n : ℤ,
        (∀ d ≤ m, ∀ x : ℝ × (Fin k → ℝ),
          ‖iteratedFDeriv ℝ d (q n) x‖ ≤ C * (1 + |(n : ℝ)|) ^ p) ∧
        (∀ j, ∀ d ≤ m, ∀ a : Fin k → ℝ,
          ‖iteratedFDeriv ℝ d (r n j) a‖ ≤ C * (1 + |(n : ℝ)|) ^ p)) := by
  have hF_poly := polySmoothBound_divIntegrand hk R
  have hF_supp : ∀ n a z, z ∉ closedBall (0 : ℂ) (auxRZ k R) → divIntegrand k R n (z, a) = 0 :=
    fun n a z hz ↦ by simp [divIntegrand, extDbar_supp k R n a hz]
  have hPF : ∀ n z a,
      weierstrassPoly k (cutoffZ k R z) (clampVec R a) * divIntegrand k R n (z, a) =
        extDbar k R n (z, a) := by
    intro n z a
    by_cases hD : extDbar k R n (z, a) = 0
    · simp [divIntegrand, hD]
    · have hns := extDbar_lower hk R n z a hD
      have hinv := safeInv_eq_inv_of_le_normSq (auxEta_pos k n) hns
      have hPne : weierstrassPoly k (cutoffZ k R z) (clampVec R a) ≠ 0 := by
        intro h0
        have h0ns : Complex.normSq (weierstrassPoly k (cutoffZ k R z) (clampVec R a)) = 0 := by
          rw [h0, Complex.normSq_zero]
        linarith [auxEta_pos k n]
      dsimp [divIntegrand]
      rw [hinv, ← mul_assoc, mul_inv_cancel₀ hPne, one_mul]
  let q : ℤ → ℝ × (Fin k → ℝ) → ℂ := fun n x ↦
    (Real.pi : ℂ)⁻¹ *
      ∫ u : ℂ, truncatedCauchyKernel (auxRZ k R + 1) u * divIntegrand k R n ((x.1 : ℂ) - u, x.2)
  let r : ℤ → Fin k → (Fin k → ℝ) → ℂ := fun n j a ↦
    -(Real.pi : ℂ)⁻¹ *
      ∫ z : ℂ, polyFactor k j (cutoffZ k R z) (clampVec R a) * divIntegrand k R n (z, a)
  have hq_poly : PolySmoothBound q :=
    polySmoothBound_mul (polySmoothBound_const_fun (E := ℝ × (Fin k → ℝ))
      (c := fun _ ↦ (Real.pi : ℂ)⁻¹) ⟨0, ‖(Real.pi : ℂ)⁻¹‖, norm_nonneg _, fun _ ↦ by simp⟩)
      (polySmoothBound_integral_cauchy (auxRZ k R + 1) hF_poly)
  obtain ⟨hb_cd, hb_supp⟩ := contDiff_and_hasCompactSupport_clampVec (k := k) R
  have hpf_factor : ∀ j : Fin k, PolySmoothBound (fun n (p : ℂ × (Fin k → ℝ)) ↦
      polyFactor k j (cutoffZ k R p.1) (clampVec R p.2)) := fun j ↦
    polySmoothBound_polyFactor j
      (polySmoothBound_comp_clm (ContinuousLinearMap.fst ℝ ℂ (Fin k → ℝ))
        (polySmoothBound_cutoffZ k R))
      (polySmoothBound_comp_clm (ContinuousLinearMap.snd ℝ ℂ (Fin k → ℝ))
        (polySmoothBound_of_hasCompactSupport hb_cd hb_supp))
  have hr_poly : ∀ j : Fin k, PolySmoothBound (fun n a ↦ r n j a) := by
    intro j
    have hpf : PolySmoothBound (fun n (p : ℂ × (Fin k → ℝ)) ↦
        polyFactor k j (cutoffZ k R p.1) (clampVec R p.2) * divIntegrand k R n p) :=
      polySmoothBound_mul (hpf_factor j) hF_poly
    have hint := polySmoothBoundOn_integral_closedBall (polySmoothBoundOn_of_prod
      (closedBall (0 : ℂ) (auxRZ k R)) hpf) (fun n z a hz ↦ by simp [hF_supp n a z hz])
    exact polySmoothBound_mul (polySmoothBound_const_fun (E := Fin k → ℝ)
      (c := fun _ ↦ -(Real.pi : ℂ)⁻¹) ⟨0, ‖-(Real.pi : ℂ)⁻¹‖, norm_nonneg _, fun _ ↦ by simp⟩)
      hint
  refine ⟨q, r, fun n ↦ polySmoothBound_contDiff hq_poly n,
    fun n j ↦ polySmoothBound_contDiff (hr_poly j) n, ?_, ?_⟩
  · intro n t a ht ha
    have ha_eq : clampVec R a = a := clampVec_eq_self ha
    let w : ℂ := (t : ℂ)
    have hw_norm : ‖w‖ ≤ 1 := by simpa [w] using abs_le.mpr ht
    have hU_cd_1 : ContDiff ℝ 1 (fun z : ℂ ↦ extU k R n (z, a)) :=
      ((polySmoothBound_contDiff (polySmoothBound_extU hk R) n).comp
        (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    have hU_supp_1 : HasCompactSupport (fun z : ℂ ↦ extU k R n (z, a)) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (auxRZ k R)) fun z hz ↦
        extU_supp k R n a hz
    have hU_w : extU k R n (w, a) = Complex.exp (Real.pi * Complex.I * n * t) := by
      have ht_Rb : |t| ≤ auxRb k R := (abs_le.mpr ht).trans (by linarith [four_le_auxRb k R])
      have h0_le : |(0 : ℝ)| ≤ auxH k n / 2 := by
        rw [abs_zero]
        exact div_nonneg (auxH_pos k n).le zero_le_two
      rw [extU_eq_exp hk R n w a, show w.re = t from rfl, show w.im = 0 from rfl,
        cutoffX_one k R ht_Rb, cutoffY_one hk R n a h0_le, Complex.ofReal_one, one_mul, one_mul]
    have hpom := hU_supp_1.cauchyTransform_conjWirtingerDeriv hU_cd_1 w
    rw [hU_w] at hpom
    have hct_eq :
        cauchyTransform (fun z ↦ conjWirtingerDeriv (fun z' ↦ extU k R n (z', a)) z 1) w =
          (Real.pi : ℂ)⁻¹ *
            ∫ z : ℂ, (w - z)⁻¹ * (weierstrassPoly k z a * divIntegrand k R n (z, a)) := by
      rw [cauchyTransform_apply, smul_eq_mul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [smul_eq_mul]
      have hdz : conjWirtingerDeriv (fun z' ↦ extU k R n (z', a)) z 1 = extDbar k R n (z, a) := rfl
      by_cases hz : z ∈ closedBall (0 : ℂ) (auxRZ k R)
      · rw [hdz, ← hPF n z a, cutoffZ_eq R (mem_closedBall_zero_iff.mp hz), ha_eq]
      · rw [hF_supp n a z hz, mul_zero, mul_zero, hdz, extDbar_supp k R n a hz, mul_zero]
    have hF_cont : Continuous (fun z : ℂ ↦ divIntegrand k R n (z, a)) :=
      (polySmoothBound_contDiff hF_poly n).continuous.comp (continuous_id.prodMk continuous_const)
    have hint1 :
        Integrable (fun z : ℂ ↦ weierstrassPoly k w a * ((w - z)⁻¹ * divIntegrand k R n (z, a))) :=
      (integrable_sub_inv_mul_of_closedBall hF_cont (hF_supp n a) w).const_mul _
    have hterm_int (j : Fin k) :
        Integrable
          (fun z : ℂ ↦ (polyFactor k j z a * divIntegrand k R n (z, a)) * w ^ (j : ℕ)) := by
      have hpf_cont : Continuous (fun z : ℂ ↦ polyFactor k j (cutoffZ k R z) (clampVec R a)) :=
        ((polySmoothBound_contDiff (hpf_factor j) 0).comp
          (contDiff_id.prodMk contDiff_const)).continuous
      have hint_cut : Integrable (fun z : ℂ ↦
          (polyFactor k j (cutoffZ k R z) (clampVec R a) * divIntegrand k R n (z, a)) *
            w ^ (j : ℕ)) :=
        ((hpf_cont.mul hF_cont).mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (auxRZ k R)) fun z hz ↦ by
            simp [hF_supp n a z hz])
      refine hint_cut.congr (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      by_cases hz : z ∈ closedBall (0 : ℂ) (auxRZ k R)
      · rw [cutoffZ_eq R (mem_closedBall_zero_iff.mp hz), ha_eq]
      · simp [hF_supp n a z hz]
    have hint2 :
        Integrable (fun z : ℂ ↦
          ∑ j : Fin k, (polyFactor k j z a * divIntegrand k R n (z, a)) * w ^ (j : ℕ)) :=
      integrable_finset_sum' Finset.univ fun j _ ↦ hterm_int j
    have hae : (fun z : ℂ ↦ (w - z)⁻¹ *
          (weierstrassPoly k z a * divIntegrand k R n (z, a))) =ᵐ[volume]
        fun z : ℂ ↦ weierstrassPoly k w a * ((w - z)⁻¹ * divIntegrand k R n (z, a)) -
          ∑ j : Fin k, (polyFactor k j z a * divIntegrand k R n (z, a)) * w ^ (j : ℕ) := by
      have hne : ∀ᵐ z : ℂ ∂volume, z ≠ w := by
        rw [ae_iff]; simp [MeasureTheory.measure_singleton]
      filter_upwards [hne] with z hzw
      have hwz : w - z ≠ 0 := sub_ne_zero.mpr hzw.symm
      have hpoly : weierstrassPoly k z a =
          weierstrassPoly k w a - (w - z) * ∑ j : Fin k, polyFactor k j z a * w ^ (j : ℕ) := by
        rw [← weierstrassPoly_sub_eq w z a]
        ring
      calc (w - z)⁻¹ * (weierstrassPoly k z a * divIntegrand k R n (z, a))
          = weierstrassPoly k w a * ((w - z)⁻¹ * divIntegrand k R n (z, a)) -
              ((w - z)⁻¹ * (w - z)) *
                ((∑ j : Fin k, polyFactor k j z a * w ^ (j : ℕ)) * divIntegrand k R n (z, a)) := by
              rw [hpoly]; ring
        _ = weierstrassPoly k w a * ((w - z)⁻¹ * divIntegrand k R n (z, a)) -
              ∑ j : Fin k, (polyFactor k j z a * divIntegrand k R n (z, a)) * w ^ (j : ℕ) := by
              rw [inv_mul_cancel₀ hwz, one_mul, Finset.sum_mul]
              congr 1
              exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hq_w : q n (t, a) = (Real.pi : ℂ)⁻¹ * ∫ z : ℂ, (w - z)⁻¹ * divIntegrand k R n (z, a) := by
      dsimp [q]
      congr 1
      have hsmul := TauCeti.integral_sub_inv_smul_eq_truncatedCauchyKernel_smul
        (f := fun z : ℂ ↦ divIntegrand k R n (z, a)) (c := (0 : ℂ)) (w := w)
        (r := auxRZ k R) (R := 1)
        (fun z hz ↦ by by_contra hnot; exact hz (hF_supp n a z hnot))
        (mem_closedBall_zero_iff.mpr hw_norm)
      symm
      simpa only [smul_eq_mul] using hsmul
    have hr_w (j : Fin k) :
        r n j a = -(Real.pi : ℂ)⁻¹ * ∫ z : ℂ, polyFactor k j z a * divIntegrand k R n (z, a) := by
      dsimp [r]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      by_cases hz : z ∈ closedBall (0 : ℂ) (auxRZ k R)
      · rw [cutoffZ_eq R (mem_closedBall_zero_iff.mp hz), ha_eq]
      · rw [hF_supp n a z hz, mul_zero, mul_zero]
    rw [← hpom, hct_eq, integral_congr_ae hae, integral_sub hint1 hint2,
      integral_const_mul, integral_finset_sum' _ fun j _ ↦ hterm_int j]
    simp_rw [integral_mul_const]
    calc (Real.pi : ℂ)⁻¹ *
          (weierstrassPoly k w a * (∫ z : ℂ, (w - z)⁻¹ * divIntegrand k R n (z, a)) -
            ∑ j : Fin k, (∫ z : ℂ, polyFactor k j z a * divIntegrand k R n (z, a)) * w ^ (j : ℕ))
        = weierstrassPoly k w a *
              ((Real.pi : ℂ)⁻¹ * ∫ z : ℂ, (w - z)⁻¹ * divIntegrand k R n (z, a)) +
            ∑ j : Fin k,
              (-(Real.pi : ℂ)⁻¹ * ∫ z : ℂ, polyFactor k j z a * divIntegrand k R n (z, a)) *
                w ^ (j : ℕ) := by
            rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
            congr 1
            · ring
            · exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = weierstrassPoly k (t : ℂ) a * q n (t, a) +
            ∑ j : Fin k, r n j a * (t : ℂ) ^ (j : ℕ) := by
            rw [← hq_w]
            simp_rw [← hr_w]
            rfl
  · intro m
    obtain ⟨pq, Cq, hCq0, hCq⟩ := polySmoothBound_bounds hq_poly m
    choose pr Cr hCr0 hCr using fun j ↦ polySmoothBound_bounds (hr_poly j) m
    let p : ℕ := max pq (Finset.univ.sup pr)
    let C : ℝ := max Cq (Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ Cr)
    have hC0 : 0 ≤ C := le_trans hCq0 (le_max_left _ _)
    refine ⟨p, C, hC0, fun n ↦ ⟨fun d hd x ↦ ?_, fun j d hd a ↦ ?_⟩⟩
    · have hS : (1 : ℝ) ≤ 1 + |(n : ℝ)| := one_le_scaleS n
      calc ‖iteratedFDeriv ℝ d (q n) x‖
          ≤ Cq * (1 + |(n : ℝ)|) ^ pq := hCq n d hd x
        _ ≤ C * (1 + |(n : ℝ)|) ^ p :=
            mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hS (le_max_left _ _))
              (pow_nonneg (scaleS_pos n).le _) hC0
    · have hS : (1 : ℝ) ≤ 1 + |(n : ℝ)| := one_le_scaleS n
      have hpj : pr j ≤ p := (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
      have hCj : Cr j ≤ C :=
        (Finset.le_sup' Cr (Finset.mem_univ j)).trans (le_max_right _ _)
      calc ‖iteratedFDeriv ℝ d (r n j) a‖
          ≤ Cr j * (1 + |(n : ℝ)|) ^ pr j := hCr j n d hd a
        _ ≤ C * (1 + |(n : ℝ)|) ^ p :=
            mul_le_mul hCj (pow_le_pow_right₀ hS hpj)
              (pow_nonneg (scaleS_pos n).le _) hC0

/-- **Existence of Fourier-mode Malgrange division** (`k : ℕ`, arbitrary radius `R : ℝ`): there
exist globally $C^\infty$ families `q n : ℝ × (Fin k → ℝ) → ℂ` and `r n j : (Fin k → ℝ) → ℂ`
dividing `t ↦ Complex.exp (Real.pi * Complex.I * n * t)` by `weierstrassPoly k (t : ℂ) a` for
`t ∈ Set.Icc (-1 : ℝ) 1` and `‖a‖ ≤ R`, with uniform global `C^m` bounds polynomial in
`1 + |(n : ℝ)|`. -/
theorem exists_fourierMode_division (k : ℕ) (R : ℝ) :
    ∃ (q : ℤ → ℝ × (Fin k → ℝ) → ℂ) (r : ℤ → Fin k → (Fin k → ℝ) → ℂ),
      (∀ n, ContDiff ℝ ∞ (q n)) ∧ (∀ n j, ContDiff ℝ ∞ (r n j)) ∧
      (∀ n : ℤ, ∀ (t : ℝ) (a : Fin k → ℝ), t ∈ Set.Icc (-1 : ℝ) 1 → ‖a‖ ≤ R →
        Complex.exp (Real.pi * Complex.I * n * t) =
          weierstrassPoly k (t : ℂ) a * q n (t, a) +
            ∑ j : Fin k, r n j a * (t : ℂ) ^ (j : ℕ)) ∧
      (∀ m : ℕ, ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n : ℤ,
        (∀ d ≤ m, ∀ x : ℝ × (Fin k → ℝ),
          ‖iteratedFDeriv ℝ d (q n) x‖ ≤ C * (1 + |(n : ℝ)|) ^ p) ∧
        (∀ j, ∀ d ≤ m, ∀ a : Fin k → ℝ,
          ‖iteratedFDeriv ℝ d (r n j) a‖ ≤ C * (1 + |(n : ℝ)|) ^ p)) := by
  cases k with
  | zero => exact exists_fourierMode_division_zero
  | succ k => exact exists_fourierMode_division_pos (Nat.succ_pos k) R

/-! ### 3. Concrete Non-Degenerate Witnesses -/

/-- Degree-2 Weierstrass polynomial witness `P₂(t; -1/4, 0) = t^2 - 1/4` with simple roots
at `t = ±1/2` in `[-1, 1]`. -/
theorem weierstrassPoly_degree_two_witness :
    let a : Fin 2 → ℝ := ![(-1 / 4 : ℝ), 0]
    weierstrassPolyReal 2 (1 / 2) a = 0 ∧
      weierstrassPolyReal 2 (-1 / 2) a = 0 ∧
      weierstrassPolyReal 2 0 a = -1 / 4 := by
  dsimp only
  simp only [weierstrassPolyReal_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Non-degenerate degree-1 Fourier-mode division witness at `a = ![0]` forcing `r n 0 ![0] = 1`
for every `n : ℤ`. -/
theorem fourierMode_division_degree_one_witness :
    ∃ (q : ℤ → ℝ × (Fin 1 → ℝ) → ℂ) (r : ℤ → Fin 1 → (Fin 1 → ℝ) → ℂ),
      (∀ n, ContDiff ℝ ∞ (q n)) ∧ (∀ n j, ContDiff ℝ ∞ (r n j)) ∧
      (∀ n : ℤ, ∀ (t : ℝ) (a : Fin 1 → ℝ), t ∈ Set.Icc (-1 : ℝ) 1 → ‖a‖ ≤ 1 →
        Complex.exp (Real.pi * Complex.I * n * t) =
          weierstrassPoly 1 (t : ℂ) a * q n (t, a) +
            ∑ j : Fin 1, r n j a * (t : ℂ) ^ (j : ℕ)) ∧
      (∀ n : ℤ, r n 0 ![0] = 1) := by
  obtain ⟨q, r, hq, hr, hdiv, _⟩ := exists_fourierMode_division 1 1
  refine ⟨q, r, hq, hr, hdiv, fun n ↦ ?_⟩
  have ha0 : ‖(![0] : Fin 1 → ℝ)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    fin_cases j
    norm_num
  have hev := hdiv n 0 ![0] (by constructor <;> norm_num) ha0
  simpa [weierstrassPoly_apply] using hev.symm

/-- Non-degenerate degree-2 Fourier-mode division witness at `a = ![-1/4, 0]` (`t^2 - 1/4`)
for mode `n = 1`, where evaluating at the roots `t = ±1/2` forces `r 1 1 a = 2 * I ≠ 0`. -/
theorem fourierMode_division_degree_two_witness :
    ∃ (q : ℤ → ℝ × (Fin 2 → ℝ) → ℂ) (r : ℤ → Fin 2 → (Fin 2 → ℝ) → ℂ),
      (∀ n, ContDiff ℝ ∞ (q n)) ∧ (∀ n j, ContDiff ℝ ∞ (r n j)) ∧
      (∀ n : ℤ, ∀ (t : ℝ) (a : Fin 2 → ℝ), t ∈ Set.Icc (-1 : ℝ) 1 → ‖a‖ ≤ 1 →
        Complex.exp (Real.pi * Complex.I * n * t) =
          weierstrassPoly 2 (t : ℂ) a * q n (t, a) +
            ∑ j : Fin 2, r n j a * (t : ℂ) ^ (j : ℕ)) ∧
      r 1 0 ![(-1 / 4 : ℝ), 0] = 0 ∧
      r 1 1 ![(-1 / 4 : ℝ), 0] = 2 * Complex.I := by
  obtain ⟨q, r, hq, hr, hdiv, _⟩ := exists_fourierMode_division 2 1
  refine ⟨q, r, hq, hr, hdiv, ?_⟩
  have ha : ‖(![(-1 / 4 : ℝ), 0] : Fin 2 → ℝ)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    fin_cases j <;> norm_num
  have hpos := hdiv 1 (1 / 2 : ℝ) ![(-1 / 4 : ℝ), 0] (by constructor <;> norm_num) ha
  have hneg := hdiv 1 (-1 / 2 : ℝ) ![(-1 / 4 : ℝ), 0] (by constructor <;> norm_num) ha
  have hPpos : weierstrassPoly 2 ((1 / 2 : ℝ) : ℂ) ![(-1 / 4 : ℝ), 0] = 0 := by
    simp [weierstrassPoly_apply, Fin.sum_univ_two]; norm_num
  have hPneg : weierstrassPoly 2 ((-1 / 2 : ℝ) : ℂ) ![(-1 / 4 : ℝ), 0] = 0 := by
    simp [weierstrassPoly_apply, Fin.sum_univ_two]; norm_num
  have hexp_pos : Complex.exp (Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
      Complex.I := by
    rw [show (Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp_neg : Complex.exp (Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((-1 / 2 : ℝ) : ℂ)) =
      -Complex.I := by
    rw [show (Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((-1 / 2 : ℝ) : ℂ)) =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [hPpos, zero_mul, zero_add, hexp_pos, Fin.sum_univ_two] at hpos
  rw [hPneg, zero_mul, zero_add, hexp_neg, Fin.sum_univ_two] at hneg
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ, pow_zero, mul_one,
    pow_one, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_neg] at hpos hneg
  constructor
  · linear_combination -(hpos + hneg) / 2
  · linear_combination -(hpos - hneg)

end MalgrangeDivision
