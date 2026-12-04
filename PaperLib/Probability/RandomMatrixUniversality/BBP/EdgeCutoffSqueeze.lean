/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.EdgeDerivBounds
public import PaperLib.Probability.RandomMatrixUniversality.BBP.MarchenkoPasturStieltjes
public import PaperLib.Probability.RandomMatrixUniversality.PainleveTracyWidom

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.LinearAlgebra.Matrix.HermitianPerturbation.Weyl

/-!
# Resolvent Product `C²` Calculus and Unspiked CDF Squeezing

This module develops (under standard Lean axioms) the single-entry `C²` product calculus for
`t ↦ deriv F (Y t) * G(t, w)_{ab}` with an arbitrary `C³` function `F : ℝ → ℝ`, together with the
smooth edge-cutoff integral sandwich and unspiked CDF squeezing theorem used in random-matrix
soft-edge universality.

## Main results

* `PaperLib.ProbabilityTheory.hasDerivAt_deriv_linearizedResolvent_singleEntry`: exact complex
  second derivative of a single-entry perturbed linearized resolvent entry.
* `PaperLib.ProbabilityTheory.contDiff_two_linearizedResolvent_re_im`: `C²` regularity of the
  real and imaginary parts of single-entry perturbed linearized resolvent entries.
* `PaperLib.ProbabilityTheory.deriv_and_iteratedDeriv_two_edgeCutoff_mul_resolvent`: `C²`
  regularity and exact first and second derivative identities for `t ↦ deriv F (Y t) * G_{ab}`.
* `PaperLib.ProbabilityTheory.abs_iteratedDeriv_two_edgeCutoff_mul_resolvent_coarse_le`: coarse
  second-derivative bound `48 * CF * M ^ 3` (`M ≥ 0`).
* `PaperLib.ProbabilityTheory.abs_iteratedDeriv_two_edgeCutoff_mul_resolvent_sharp_le`: sharp
  off-diagonal second-derivative bound `100 * CF * C ^ 2 * Ψ`.
* `PaperLib.ProbabilityTheory.edgeCutoff_integral_sandwich`: expectation sandwich for the smoothed
  edge-cutoff observable between shifted spectral-edge indicator probabilities.
* `PaperLib.ProbabilityTheory.tendsto_unspiked_bbpRescaled_of_edgeCutoff_comparison`: CDF
  convergence of rescaled largest eigenvalues from asymptotic edge-cutoff expectation comparison.

## References

* P. Billingsley, *Convergence of Probability Measures*, Wiley, 1999.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*,
  Springer, 1996.
* N. S. Pillai and J. Yin, *Universality of covariance matrices*, Ann. Appl. Probab. 24 (2014).
* A. Soshnikov, *A note on universality of the distribution of the largest eigenvalues in certain
  sample covariance matrices*, J. Statist. Phys. 108 (2002).
* J. O. Lee and K. Schnelli, *Tracy--Widom distribution for the largest eigenvalue of real sample
  covariance matrices with general population*, Ann. Appl. Probab. 26 (2016).
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal Matrix NNReal

namespace PaperLib.ProbabilityTheory
/-! ### Single-entry `C²` calculus for `t ↦ deriv F (Y t) * G(t, w)_{a b}` -/

section ResolventProductCalculus

variable {p n : ℕ}

private lemma hasDerivAt_re_of_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {s : ℝ}
    (hf : HasDerivAt f f' s) : HasDerivAt (fun t ↦ (f t).re) f'.re s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf

private lemma hasDerivAt_im_of_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {s : ℝ}
    (hf : HasDerivAt f f' s) : HasDerivAt (fun t ↦ (f t).im) f'.im s :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf

private lemma contDiff_iteratedDeriv_nat {f : ℝ → ℝ} :
    ∀ (k m : ℕ), ContDiff ℝ (m + k : ℕ) f → ContDiff ℝ (m : ℕ) (iteratedDeriv k f) := by
  intro k
  induction k with
  | zero =>
    intro m hf
    simpa only [iteratedDeriv_zero, Nat.add_zero] using hf
  | succ r ih =>
    intro m hf
    have h1 : ContDiff ℝ ((m + 1 : ℕ) + r : ℕ) f := by
      have : (m + 1) + r = m + (r + 1) := by omega
      rwa [this]
    have hr := ih (m + 1) h1
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at hr
    have heq : iteratedDeriv (r + 1) f = deriv (iteratedDeriv r f) := iteratedDeriv_succ
    rw [heq]
    exact hr.2.2

private lemma hasDerivAt_iteratedDeriv_of_contDiff {f : ℝ → ℝ} {k n : ℕ} (hk : k + 1 ≤ n)
    (hf : ContDiff ℝ (n : ℕ) f) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hle : ContDiff ℝ ((1 + k : ℕ) : WithTop ℕ∞) f :=
    hf.of_le (by exact_mod_cast (show 1 + k ≤ n by omega))
  have h1 : ContDiff ℝ (1 : ℕ) (iteratedDeriv k f) := contDiff_iteratedDeriv_nat k 1 hle
  rw [Nat.cast_one, contDiff_one_iff_deriv] at h1
  rw [iteratedDeriv_succ]
  exact (h1.1 x).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_comp_of_contDiff {F Y : ℝ → ℝ} {k n : ℕ} (hk : k + 1 ≤ n)
    (hF : ContDiff ℝ (n : ℕ) F) (hY : ContDiff ℝ (1 : ℕ) Y) (x : ℝ) :
    HasDerivAt (fun t ↦ iteratedDeriv k F (Y t))
      (iteratedDeriv (k + 1) F (Y x) * iteratedDeriv 1 Y x) x := by
  have h1 := hasDerivAt_iteratedDeriv_of_contDiff hk hF (Y x)
  have h2 := hasDerivAt_iteratedDeriv_of_contDiff (k := 0) (n := 1) le_rfl hY x
  simpa only [Function.comp_def, iteratedDeriv_zero] using h1.comp x h2

/-- Exact second derivative of `t ↦ G(X + t u E_{j₀ μ₀}, w)_{a b}` (complex-valued). -/
theorem hasDerivAt_deriv_linearizedResolvent_singleEntry (X : Matrix (Fin p) (Fin n) ℂ)
    (j₀ : Fin p) (μ₀ : Fin n) (u : ℂ) {w : ℂ} (hw : 0 < w.im)
    (a b : Fin p ⊕ Fin n) (s : ℝ) :
    let G : ℝ → Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℂ := fun t ↦
      Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u t) w
    let G' : ℝ → (Fin p ⊕ Fin n) → (Fin p ⊕ Fin n) → ℂ := fun t x y ↦
      -(u * G t x (Sum.inl j₀) * G t (Sum.inr μ₀) y +
        conj u * G t x (Sum.inr μ₀) * G t (Sum.inl j₀) y)
    HasDerivAt (fun t ↦ G' t a b)
      (-(u * (G' s a (Sum.inl j₀) * G s (Sum.inr μ₀) b +
            G s a (Sum.inl j₀) * G' s (Sum.inr μ₀) b) +
        conj u * (G' s a (Sum.inr μ₀) * G s (Sum.inl j₀) b +
            G s a (Sum.inr μ₀) * G' s (Sum.inl j₀) b))) s := by
  intro G G'
  have h1 := Matrix.hasDerivAt_linearizedResolvent_apply_singleEntryUpdate
    X j₀ μ₀ u hw a (Sum.inl j₀) s
  have h2 := Matrix.hasDerivAt_linearizedResolvent_apply_singleEntryUpdate
    X j₀ μ₀ u hw (Sum.inr μ₀) b s
  have h3 := Matrix.hasDerivAt_linearizedResolvent_apply_singleEntryUpdate
    X j₀ μ₀ u hw a (Sum.inr μ₀) s
  have h4 := Matrix.hasDerivAt_linearizedResolvent_apply_singleEntryUpdate
    X j₀ μ₀ u hw (Sum.inl j₀) b s
  have hd := (((h1.const_mul u).mul h2).add ((h3.const_mul (conj u)).mul h4)).neg
  convert hd using 1
  simp only [G, G']; ring

/-- `C²` regularity of `t ↦ (G(X + t u E_{j₀ μ₀}, w)_{a b}).re` and `.im`. -/
theorem contDiff_two_linearizedResolvent_re_im (X : Matrix (Fin p) (Fin n) ℂ)
    (j₀ : Fin p) (μ₀ : Fin n) (u : ℂ) {w : ℂ} (hw : 0 < w.im) (a b : Fin p ⊕ Fin n) :
    ContDiff ℝ (2 : ℕ) (fun t : ℝ ↦
        (Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u t) w a b).re) ∧
    ContDiff ℝ (2 : ℕ) (fun t : ℝ ↦
        (Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u t) w a b).im) := by
  have hcont_c : ∀ x y : Fin p ⊕ Fin n, Continuous fun t : ℝ ↦
      Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u t) w x y := fun x y ↦
    continuous_iff_continuousAt.mpr fun s ↦
      (Matrix.hasDerivAt_linearizedResolvent_apply_singleEntryUpdate
        X j₀ μ₀ u hw x y s).continuousAt
  set G : ℝ → Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℂ := fun t ↦
    Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u t) w
  set G' : ℝ → (Fin p ⊕ Fin n) → (Fin p ⊕ Fin n) → ℂ := fun t x y ↦
    -(u * G t x (Sum.inl j₀) * G t (Sum.inr μ₀) y +
      conj u * G t x (Sum.inr μ₀) * G t (Sum.inl j₀) y)
  have hcont_G' : ∀ x y : Fin p ⊕ Fin n, Continuous fun t : ℝ ↦ G' t x y := fun x y ↦
    (((continuous_const.mul (hcont_c x (Sum.inl j₀))).mul (hcont_c (Sum.inr μ₀) y)).add
      ((continuous_const.mul (hcont_c x (Sum.inr μ₀))).mul (hcont_c (Sum.inl j₀) y))).neg
  have hcont_G'' : Continuous fun t : ℝ ↦
      -(u * (G' t a (Sum.inl j₀) * G t (Sum.inr μ₀) b +
            G t a (Sum.inl j₀) * G' t (Sum.inr μ₀) b) +
        conj u * (G' t a (Sum.inr μ₀) * G t (Sum.inl j₀) b +
            G t a (Sum.inr μ₀) * G' t (Sum.inl j₀) b)) :=
    ((continuous_const.mul (((hcont_G' a (Sum.inl j₀)).mul (hcont_c (Sum.inr μ₀) b)).add
        ((hcont_c a (Sum.inl j₀)).mul (hcont_G' (Sum.inr μ₀) b)))).add
      (continuous_const.mul (((hcont_G' a (Sum.inr μ₀)).mul (hcont_c (Sum.inl j₀) b)).add
        ((hcont_c a (Sum.inr μ₀)).mul (hcont_G' (Sum.inl j₀) b))))).neg
  constructor
  · rw [show ((2 : ℕ) : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_re_of_hasDerivAt
      (Matrix.hasDerivAt_linearizedResolvent_apply_singleEntryUpdate
        X j₀ μ₀ u hw a b s)).differentiableAt,
      by simp, ?_⟩
    have hd1 : deriv (fun t ↦ (G t a b).re) = fun t ↦ (G' t a b).re := funext fun s ↦
      (hasDerivAt_re_of_hasDerivAt
        (Matrix.hasDerivAt_linearizedResolvent_apply_singleEntryUpdate
          X j₀ μ₀ u hw a b s)).deriv
    rw [hd1, contDiff_one_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_re_of_hasDerivAt
      (hasDerivAt_deriv_linearizedResolvent_singleEntry X j₀ μ₀ u hw a b s)).differentiableAt, ?_⟩
    have hd2 : deriv (fun t ↦ (G' t a b).re) = fun t ↦
        (-(u * (G' t a (Sum.inl j₀) * G t (Sum.inr μ₀) b +
              G t a (Sum.inl j₀) * G' t (Sum.inr μ₀) b) +
          conj u * (G' t a (Sum.inr μ₀) * G t (Sum.inl j₀) b +
              G t a (Sum.inr μ₀) * G' t (Sum.inl j₀) b))).re := funext fun s ↦
      (hasDerivAt_re_of_hasDerivAt
        (hasDerivAt_deriv_linearizedResolvent_singleEntry X j₀ μ₀ u hw a b s)).deriv
    rw [hd2]
    exact Complex.continuous_re.comp hcont_G''
  · rw [show ((2 : ℕ) : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_im_of_hasDerivAt
      (Matrix.hasDerivAt_linearizedResolvent_apply_singleEntryUpdate
        X j₀ μ₀ u hw a b s)).differentiableAt,
      by simp, ?_⟩
    have hd1 : deriv (fun t ↦ (G t a b).im) = fun t ↦ (G' t a b).im := funext fun s ↦
      (hasDerivAt_im_of_hasDerivAt
        (Matrix.hasDerivAt_linearizedResolvent_apply_singleEntryUpdate
          X j₀ μ₀ u hw a b s)).deriv
    rw [hd1, contDiff_one_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_im_of_hasDerivAt
      (hasDerivAt_deriv_linearizedResolvent_singleEntry X j₀ μ₀ u hw a b s)).differentiableAt, ?_⟩
    have hd2 : deriv (fun t ↦ (G' t a b).im) = fun t ↦
        (-(u * (G' t a (Sum.inl j₀) * G t (Sum.inr μ₀) b +
              G t a (Sum.inl j₀) * G' t (Sum.inr μ₀) b) +
          conj u * (G' t a (Sum.inr μ₀) * G t (Sum.inl j₀) b +
              G t a (Sum.inr μ₀) * G' t (Sum.inl j₀) b))).im := funext fun s ↦
      (hasDerivAt_im_of_hasDerivAt
        (hasDerivAt_deriv_linearizedResolvent_singleEntry X j₀ μ₀ u hw a b s)).deriv
    rw [hd2]
    exact Complex.continuous_im.comp hcont_G''

/-- Exact `C²` regularity and first and second derivative formulas for
`t ↦ deriv F (Y t) * (G(t, w)_{a b}).re` and `.im` for any `C³` function `F : ℝ → ℝ`. -/
theorem deriv_and_iteratedDeriv_two_edgeCutoff_mul_resolvent
    (X : Matrix (Fin p) (Fin n) ℂ) (j₀ : Fin p) (μ₀ : Fin n) (u : ℂ)
    {F : ℝ → ℝ} (hF : ContDiff ℝ (3 : ℕ) F)
    {E₁ E₂ η : ℝ} (hη : 0 < η) {w : ℂ} (hw : 0 < w.im) (a b : Fin p ⊕ Fin n) :
    let Y : ℝ → ℝ := fun t ↦
      Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate X j₀ μ₀ u t) E₁ E₂ η
    let G : ℝ → Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℂ := fun t ↦
      Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u t) w
    let G' : ℝ → (Fin p ⊕ Fin n) → (Fin p ⊕ Fin n) → ℂ := fun t x y ↦
      -(u * G t x (Sum.inl j₀) * G t (Sum.inr μ₀) y +
        conj u * G t x (Sum.inr μ₀) * G t (Sum.inl j₀) y)
    let G'' : ℝ → ℂ := fun t ↦
      -(u * (G' t a (Sum.inl j₀) * G t (Sum.inr μ₀) b +
            G t a (Sum.inl j₀) * G' t (Sum.inr μ₀) b) +
        conj u * (G' t a (Sum.inr μ₀) * G t (Sum.inl j₀) b +
            G t a (Sum.inr μ₀) * G' t (Sum.inl j₀) b))
    ContDiff ℝ (2 : ℕ) (fun t ↦ deriv F (Y t) * (G t a b).re) ∧
    ContDiff ℝ (2 : ℕ) (fun t ↦ deriv F (Y t) * (G t a b).im) ∧
    (∀ s : ℝ, deriv (fun t ↦ deriv F (Y t) * (G t a b).re) s =
        iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s * (G s a b).re +
          deriv F (Y s) * (G' s a b).re) ∧
    (∀ s : ℝ, deriv (fun t ↦ deriv F (Y t) * (G t a b).im) s =
        iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s * (G s a b).im +
          deriv F (Y s) * (G' s a b).im) ∧
    (∀ s : ℝ, iteratedDeriv 2 (fun t ↦ deriv F (Y t) * (G t a b).re) s =
        (iteratedDeriv 3 F (Y s) * iteratedDeriv 1 Y s ^ 2 +
            iteratedDeriv 2 F (Y s) * iteratedDeriv 2 Y s) * (G s a b).re +
          2 * (iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s) * (G' s a b).re +
          deriv F (Y s) * (G'' s).re) ∧
    (∀ s : ℝ, iteratedDeriv 2 (fun t ↦ deriv F (Y t) * (G t a b).im) s =
        (iteratedDeriv 3 F (Y s) * iteratedDeriv 1 Y s ^ 2 +
            iteratedDeriv 2 F (Y s) * iteratedDeriv 2 Y s) * (G s a b).im +
          2 * (iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s) * (G' s a b).im +
          deriv F (Y s) * (G'' s).im) := by
  intro Y G G' G''
  have hY2 : ContDiff ℝ (2 : ℕ) Y := Matrix.contDiff_resolventEdgeIntegral X j₀ μ₀ u hη 2
  have hY1 : ContDiff ℝ (1 : ℕ) Y := hY2.of_le (by norm_num)
  have hF'_cd : ContDiff ℝ (2 : ℕ) (deriv F) := by
    have h := contDiff_iteratedDeriv_nat (f := F) 1 2 hF
    rwa [show iteratedDeriv 1 F = deriv F from
      funext fun x ↦ congrFun iteratedDeriv_one x] at h
  have hFY_cd : ContDiff ℝ (2 : ℕ) (fun t ↦ deriv F (Y t)) := hF'_cd.comp hY2
  have hGre_im := contDiff_two_linearizedResolvent_re_im X j₀ μ₀ u hw a b
  have hFY_d1 : ∀ s : ℝ, HasDerivAt (fun t ↦ deriv F (Y t))
      (iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s) s := fun s ↦ by
    have h := hasDerivAt_iteratedDeriv_comp_of_contDiff (k := 1) (n := 3) (by omega) hF hY1 s
    simpa only [iteratedDeriv_one] using h
  have hFY_d2 : ∀ s : ℝ, HasDerivAt (fun t ↦ iteratedDeriv 2 F (Y t) * iteratedDeriv 1 Y t)
      (iteratedDeriv 3 F (Y s) * iteratedDeriv 1 Y s ^ 2 +
        iteratedDeriv 2 F (Y s) * iteratedDeriv 2 Y s) s := fun s ↦ by
    have hd1 := hasDerivAt_iteratedDeriv_comp_of_contDiff (k := 2) (n := 3) le_rfl hF hY1 s
    have hd2 := hasDerivAt_iteratedDeriv_of_contDiff (k := 1) (n := 2) le_rfl hY2 s
    convert hd1.mul hd2 using 1; ring
  have hderiv_re : ∀ s : ℝ, deriv (fun t ↦ deriv F (Y t) * (G t a b).re) s =
      iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s * (G s a b).re +
        deriv F (Y s) * (G' s a b).re := fun s ↦
    ((hFY_d1 s).mul (hasDerivAt_re_of_hasDerivAt
      (Matrix.hasDerivAt_linearizedResolvent_apply_singleEntryUpdate
        X j₀ μ₀ u hw a b s))).deriv
  have hderiv_im : ∀ s : ℝ, deriv (fun t ↦ deriv F (Y t) * (G t a b).im) s =
      iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s * (G s a b).im +
        deriv F (Y s) * (G' s a b).im := fun s ↦
    ((hFY_d1 s).mul (hasDerivAt_im_of_hasDerivAt
      (Matrix.hasDerivAt_linearizedResolvent_apply_singleEntryUpdate
        X j₀ μ₀ u hw a b s))).deriv
  refine ⟨hFY_cd.mul hGre_im.1, hFY_cd.mul hGre_im.2, hderiv_re, hderiv_im, fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, funext hderiv_re]
    have hd1 := (hFY_d2 s).mul (hasDerivAt_re_of_hasDerivAt
      (Matrix.hasDerivAt_linearizedResolvent_apply_singleEntryUpdate X j₀ μ₀ u hw a b s))
    have hd2 := (hFY_d1 s).mul (hasDerivAt_re_of_hasDerivAt
      (hasDerivAt_deriv_linearizedResolvent_singleEntry X j₀ μ₀ u hw a b s))
    have hsum : deriv (fun t ↦
        iteratedDeriv 2 F (Y t) * iteratedDeriv 1 Y t * (G t a b).re +
        deriv F (Y t) * (G' t a b).re) s = _ := (hd1.add hd2).deriv
    rw [hsum]; ring
  · rw [iteratedDeriv_succ, iteratedDeriv_one, funext hderiv_im]
    have hd1 := (hFY_d2 s).mul (hasDerivAt_im_of_hasDerivAt
      (Matrix.hasDerivAt_linearizedResolvent_apply_singleEntryUpdate X j₀ μ₀ u hw a b s))
    have hd2 := (hFY_d1 s).mul (hasDerivAt_im_of_hasDerivAt
      (hasDerivAt_deriv_linearizedResolvent_singleEntry X j₀ μ₀ u hw a b s))
    have hsum : deriv (fun t ↦
        iteratedDeriv 2 F (Y t) * iteratedDeriv 1 Y t * (G t a b).im +
        deriv F (Y t) * (G' t a b).im) s = _ := (hd1.add hd2).deriv
    rw [hsum]; ring

/-- Universal coarse second-derivative bound `≤ 48 * CF * M ^ 3` for both `.re` and `.im` of
`t ↦ deriv F (Y t) * G(t, w)_{a b}` whenever `F : ℝ → ℝ` is `C³` with `|F⁽ᵏ⁾| ≤ CF` for
`1 ≤ k ≤ 3` and all entries of `G(s, w')` (`w' ∈ {w, w₁, w₂}`) are bounded by `M ≥ 0`. -/
theorem abs_iteratedDeriv_two_edgeCutoff_mul_resolvent_coarse_le
    (X : Matrix (Fin p) (Fin n) ℂ) (j₀ : Fin p) (μ₀ : Fin n) {u : ℂ} (hu : ‖u‖ = 1)
    {E₁ E₂ η M CF : ℝ} (hη : 0 < η) {w : ℂ} (hw : 0 < w.im) (hM : 0 ≤ M) (hCF : 0 ≤ CF)
    {F : ℝ → ℝ} (hFcd : ContDiff ℝ (3 : ℕ) F)
    (hF : ∀ k, 1 ≤ k → k ≤ 3 → ∀ x : ℝ, |iteratedDeriv k F x| ≤ CF)
    (a b : Fin p ⊕ Fin n) (s : ℝ)
    (hGw : ∀ x y : Fin p ⊕ Fin n,
      ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u s) w x y‖ ≤ M)
    (hB₁ : ∀ x y : Fin 2, ‖Matrix.resolventBlock2x2 (Matrix.singleEntryUpdate X j₀ μ₀ u s) j₀ μ₀
      ((E₁ : ℂ) + (η : ℂ) * I) x y‖ ≤ M)
    (hB₂ : ∀ x y : Fin 2, ‖Matrix.resolventBlock2x2 (Matrix.singleEntryUpdate X j₀ μ₀ u s) j₀ μ₀
      ((E₂ : ℂ) + (η : ℂ) * I) x y‖ ≤ M) :
    let Y : ℝ → ℝ := fun t ↦
      Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate X j₀ μ₀ u t) E₁ E₂ η
    let G : ℝ → Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℂ := fun t ↦
      Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u t) w
    |iteratedDeriv 2 (fun t ↦ deriv F (Y t) * (G t a b).re) s| ≤ 48 * CF * M ^ 3 ∧
    |iteratedDeriv 2 (fun t ↦ deriv F (Y t) * (G t a b).im) s| ≤ 48 * CF * M ^ 3 := by
  intro Y G
  have hcalc := deriv_and_iteratedDeriv_two_edgeCutoff_mul_resolvent
    (E₁ := E₁) (E₂ := E₂) X j₀ μ₀ u hFcd hη hw a b
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hy1 : |iteratedDeriv 1 Y s| ≤ 4 * M := by
    have hb := Matrix.abs_iteratedDeriv_resolventEdgeIntegral_le X j₀ μ₀ hu hη hM
      (k := 1) le_rfl s hB₁ hB₂
    have h1 : ((1 - 1).factorial : ℝ) * (2 : ℝ) ^ (1 + 1) * M ^ 1 / Real.pi ≤ 4 * M := by
      rw [div_le_iff₀ Real.pi_pos]; norm_num [Nat.factorial]; nlinarith
    exact hb.trans h1
  have hy2 : |iteratedDeriv 2 Y s| ≤ 8 * M ^ 2 := by
    have hb := Matrix.abs_iteratedDeriv_resolventEdgeIntegral_le X j₀ μ₀ hu hη hM
      (k := 2) (by omega) s hB₁ hB₂
    have h1 : ((2 - 1).factorial : ℝ) * (2 : ℝ) ^ (2 + 1) * M ^ 2 / Real.pi ≤ 8 * M ^ 2 := by
      rw [div_le_iff₀ Real.pi_pos]; norm_num [Nat.factorial]; nlinarith [sq_nonneg M]
    exact hb.trans h1
  have hG' : ∀ x y : Fin p ⊕ Fin n,
      ‖-(u * G s x (Sum.inl j₀) * G s (Sum.inr μ₀) y +
        conj u * G s x (Sum.inr μ₀) * G s (Sum.inl j₀) y)‖ ≤ 2 * M ^ 2 := fun x y ↦ by
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hu, RCLike.norm_conj, hu, one_mul, one_mul]
    have t1 := mul_le_mul (hGw x (Sum.inl j₀)) (hGw (Sum.inr μ₀) y) (norm_nonneg _) hM
    have t2 := mul_le_mul (hGw x (Sum.inr μ₀)) (hGw (Sum.inl j₀) y) (norm_nonneg _) hM
    linarith [sq M]
  have hG'' :
      ‖-(u * ((-(u * G s a (Sum.inl j₀) * G s (Sum.inr μ₀) (Sum.inl j₀) +
              conj u * G s a (Sum.inr μ₀) * G s (Sum.inl j₀) (Sum.inl j₀))) *
            G s (Sum.inr μ₀) b +
          G s a (Sum.inl j₀) *
            (-(u * G s (Sum.inr μ₀) (Sum.inl j₀) * G s (Sum.inr μ₀) b +
              conj u * G s (Sum.inr μ₀) (Sum.inr μ₀) * G s (Sum.inl j₀) b))) +
        conj u * ((-(u * G s a (Sum.inl j₀) * G s (Sum.inr μ₀) (Sum.inr μ₀) +
              conj u * G s a (Sum.inr μ₀) * G s (Sum.inl j₀) (Sum.inr μ₀))) *
            G s (Sum.inl j₀) b +
          G s a (Sum.inr μ₀) *
            (-(u * G s (Sum.inl j₀) (Sum.inl j₀) * G s (Sum.inr μ₀) b +
              conj u * G s (Sum.inl j₀) (Sum.inr μ₀) * G s (Sum.inl j₀) b))))‖ ≤ 8 * M ^ 3 := by
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hu, RCLike.norm_conj, hu, one_mul, one_mul]
    have p1 : ‖(-(u * G s a (Sum.inl j₀) * G s (Sum.inr μ₀) (Sum.inl j₀) +
          conj u * G s a (Sum.inr μ₀) * G s (Sum.inl j₀) (Sum.inl j₀))) *
        G s (Sum.inr μ₀) b‖ ≤ 2 * M ^ 3 := by
      rw [norm_mul]
      have hm := mul_le_mul (hG' a (Sum.inl j₀)) (hGw (Sum.inr μ₀) b) (norm_nonneg _)
        (by positivity)
      linarith [show 2 * M ^ 2 * M = 2 * M ^ 3 by ring]
    have p2 : ‖G s a (Sum.inl j₀) * (-(u * G s (Sum.inr μ₀) (Sum.inl j₀) * G s (Sum.inr μ₀) b +
          conj u * G s (Sum.inr μ₀) (Sum.inr μ₀) * G s (Sum.inl j₀) b))‖ ≤ 2 * M ^ 3 := by
      rw [norm_mul]
      have hm := mul_le_mul (hGw a (Sum.inl j₀)) (hG' (Sum.inr μ₀) b) (norm_nonneg _)
        (by positivity)
      linarith [show M * (2 * M ^ 2) = 2 * M ^ 3 by ring]
    have p3 : ‖(-(u * G s a (Sum.inl j₀) * G s (Sum.inr μ₀) (Sum.inr μ₀) +
          conj u * G s a (Sum.inr μ₀) * G s (Sum.inl j₀) (Sum.inr μ₀))) *
        G s (Sum.inl j₀) b‖ ≤ 2 * M ^ 3 := by
      rw [norm_mul]
      have hm := mul_le_mul (hG' a (Sum.inr μ₀)) (hGw (Sum.inl j₀) b) (norm_nonneg _)
        (by positivity)
      linarith [show 2 * M ^ 2 * M = 2 * M ^ 3 by ring]
    have p4 : ‖G s a (Sum.inr μ₀) * (-(u * G s (Sum.inl j₀) (Sum.inl j₀) * G s (Sum.inr μ₀) b +
          conj u * G s (Sum.inl j₀) (Sum.inr μ₀) * G s (Sum.inl j₀) b))‖ ≤ 2 * M ^ 3 := by
      rw [norm_mul]
      have hm := mul_le_mul (hGw a (Sum.inr μ₀)) (hG' (Sum.inl j₀) b) (norm_nonneg _)
        (by positivity)
      linarith [show M * (2 * M ^ 2) = 2 * M ^ 3 by ring]
    exact (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans (by linarith [p1, p2, p3, p4])
  have hf1 : |deriv F (Y s)| ≤ CF := by
    rw [← iteratedDeriv_one]; exact hF 1 le_rfl (by omega) _
  have hf2 : |iteratedDeriv 2 F (Y s)| ≤ CF := hF 2 (by omega) (by omega) _
  have hf3 : |iteratedDeriv 3 F (Y s)| ≤ CF := hF 3 (by omega) le_rfl _
  have hcombine : ∀ {g0 g1 g2 : ℝ}, |g0| ≤ M → |g1| ≤ 2 * M ^ 2 → |g2| ≤ 8 * M ^ 3 →
      |(iteratedDeriv 3 F (Y s) * iteratedDeriv 1 Y s ^ 2 +
          iteratedDeriv 2 F (Y s) * iteratedDeriv 2 Y s) * g0 +
        2 * (iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s) * g1 +
        deriv F (Y s) * g2| ≤ 48 * CF * M ^ 3 := fun {g0 g1 g2} hg0 hg1 hg2 ↦ by
    have ha1 : |iteratedDeriv 3 F (Y s) * iteratedDeriv 1 Y s ^ 2 +
        iteratedDeriv 2 F (Y s) * iteratedDeriv 2 Y s| ≤ 24 * CF * M ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_pow, abs_mul]
      have hp : |iteratedDeriv 1 Y s| ^ 2 ≤ 16 * M ^ 2 := by
        calc |iteratedDeriv 1 Y s| ^ 2 ≤ (4 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy1 2
          _ = 16 * M ^ 2 := by ring
      have m1 := mul_le_mul hf3 hp (sq_nonneg _) hCF
      have m2 := mul_le_mul hf2 hy2 (abs_nonneg _) hCF
      linarith
    have t1 : |(iteratedDeriv 3 F (Y s) * iteratedDeriv 1 Y s ^ 2 +
        iteratedDeriv 2 F (Y s) * iteratedDeriv 2 Y s) * g0| ≤ 24 * CF * M ^ 3 := by
      rw [abs_mul]
      have m := mul_le_mul ha1 hg0 (abs_nonneg _) (by positivity)
      linarith [show 24 * CF * M ^ 2 * M = 24 * CF * M ^ 3 by ring]
    have t2 : |2 * (iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s) * g1| ≤
        16 * CF * M ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have m1 := mul_le_mul hf2 hy1 (abs_nonneg _) hCF
      have m2 := mul_le_mul m1 hg1 (abs_nonneg _) (by positivity)
      linarith [show 2 * (CF * (4 * M) * (2 * M ^ 2)) = 16 * CF * M ^ 3 by ring]
    have t3 : |deriv F (Y s) * g2| ≤ 8 * CF * M ^ 3 := by
      rw [abs_mul]
      have m := mul_le_mul hf1 hg2 (abs_nonneg _) hCF; linarith
    linarith [abs_add_le ((iteratedDeriv 3 F (Y s) * iteratedDeriv 1 Y s ^ 2 +
          iteratedDeriv 2 F (Y s) * iteratedDeriv 2 Y s) * g0 +
        2 * (iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s) * g1)
      (deriv F (Y s) * g2),
      abs_add_le ((iteratedDeriv 3 F (Y s) * iteratedDeriv 1 Y s ^ 2 +
          iteratedDeriv 2 F (Y s) * iteratedDeriv 2 Y s) * g0)
        (2 * (iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s) * g1)]
  constructor
  · rw [hcalc.2.2.2.2.1 s]
    exact hcombine ((Complex.abs_re_le_norm _).trans (hGw a b))
      ((Complex.abs_re_le_norm _).trans (hG' a b)) ((Complex.abs_re_le_norm _).trans hG'')
  · rw [hcalc.2.2.2.2.2 s]
    exact hcombine ((Complex.abs_im_le_norm _).trans (hGw a b))
      ((Complex.abs_im_le_norm _).trans (hG' a b)) ((Complex.abs_im_le_norm _).trans hG'')

/-- Sharp local second-derivative bound `≤ 100 * CF * C ^ 2 * Ψ` for `t ↦ deriv F (Y t) *
G(t, w)_{a b}` whenever `F : ℝ → ℝ` is `C³` with `|F⁽ᵏ⁾| ≤ CF` for `1 ≤ k ≤ 3`, `G(s, w)` has
diagonal entries `≤ C`, off-diagonal entries `≤ Ψ`, `a ≠ b`, and `(a, b)` is neither
`(inl j₀, inr μ₀)` nor `(inr μ₀, inl j₀)` (in particular for `a = inl j₀, b = inl i` with
`j₀ ≠ i` in the first-order Stein bound of `E[F'(Y) G_{μi}]`). -/
theorem abs_iteratedDeriv_two_edgeCutoff_mul_resolvent_sharp_le
    (X : Matrix (Fin p) (Fin n) ℂ) (j₀ : Fin p) (μ₀ : Fin n) {u : ℂ} (hu : ‖u‖ = 1)
    {E₁ E₂ η C Ψ CF : ℝ} (hη : 0 < η) {w : ℂ} (hw : 0 < w.im)
    (hC : 1 ≤ C) (hΨ : 0 ≤ Ψ) (hΨC : Ψ ≤ C) (hCF : 0 ≤ CF)
    {F : ℝ → ℝ} (hFcd : ContDiff ℝ (3 : ℕ) F)
    (hF : ∀ k, 1 ≤ k → k ≤ 3 → ∀ x : ℝ, |iteratedDeriv k F x| ≤ CF)
    {a b : Fin p ⊕ Fin n} (hab : a ≠ b)
    (hpair : ¬(a = Sum.inl j₀ ∧ b = Sum.inr μ₀) ∧ ¬(a = Sum.inr μ₀ ∧ b = Sum.inl j₀)) (s : ℝ)
    (hGw_diag : ∀ x : Fin p ⊕ Fin n,
      ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u s) w x x‖ ≤ C)
    (hGw_off : ∀ x y : Fin p ⊕ Fin n, x ≠ y →
      ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u s) w x y‖ ≤ Ψ)
    (h₁ : ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl j₀) (Sum.inl j₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl j₀) (Sum.inr μ₀)‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inl j₀)‖ ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl j₀) (Sum.inl j₀)).im| ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)).im| ≤ Ψ)
    (h₂ : ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl j₀) (Sum.inl j₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl j₀) (Sum.inr μ₀)‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inl j₀)‖ ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl j₀) (Sum.inl j₀)).im| ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)).im| ≤ Ψ) :
    let Y : ℝ → ℝ := fun t ↦
      Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate X j₀ μ₀ u t) E₁ E₂ η
    let G : ℝ → Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℂ := fun t ↦
      Matrix.linearizedResolvent (Matrix.singleEntryUpdate X j₀ μ₀ u t) w
    |iteratedDeriv 2 (fun t ↦ deriv F (Y t) * (G t a b).re) s| ≤
        100 * CF * C ^ 2 * Ψ ∧
    |iteratedDeriv 2 (fun t ↦ deriv F (Y t) * (G t a b).im) s| ≤
        100 * CF * C ^ 2 * Ψ := by
  intro Y G
  have hu' : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    simp
  have hcalc := deriv_and_iteratedDeriv_two_edgeCutoff_mul_resolvent
    (E₁ := E₁) (E₂ := E₂) X j₀ μ₀ u hFcd hη hw a b
  have hGw_all : ∀ x y : Fin p ⊕ Fin n, ‖G s x y‖ ≤ C := fun x y ↦ by
    by_cases h : x = y
    · subst h; exact hGw_diag x
    · exact (hGw_off x y h).trans hΨC
  have hG'_ab :
      ‖-(u * G s a (Sum.inl j₀) * G s (Sum.inr μ₀) b +
        conj u * G s a (Sum.inr μ₀) * G s (Sum.inl j₀) b)‖ ≤ 2 * C * Ψ := by
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hu, RCLike.norm_conj, hu, one_mul, one_mul]
    have t1 : ‖G s a (Sum.inl j₀)‖ * ‖G s (Sum.inr μ₀) b‖ ≤ C * Ψ := by
      by_cases hx : a = Sum.inl j₀
      · by_cases hy : Sum.inr μ₀ = b
        · exact absurd ⟨hx, hy.symm⟩ hpair.1
        · rw [hx]; exact mul_le_mul (hGw_diag _) (hGw_off _ _ hy) (norm_nonneg _) (by linarith)
      · have := mul_le_mul (hGw_off a (Sum.inl j₀) hx) (hGw_all (Sum.inr μ₀) b)
          (norm_nonneg _) hΨ
        linarith
    have t2 : ‖G s a (Sum.inr μ₀)‖ * ‖G s (Sum.inl j₀) b‖ ≤ C * Ψ := by
      by_cases hx : a = Sum.inr μ₀
      · by_cases hy : Sum.inl j₀ = b
        · exact absurd ⟨hx, hy.symm⟩ hpair.2
        · rw [hx]; exact mul_le_mul (hGw_diag _) (hGw_off _ _ hy) (norm_nonneg _) (by linarith)
      · have := mul_le_mul (hGw_off a (Sum.inr μ₀) hx) (hGw_all (Sum.inl j₀) b)
          (norm_nonneg _) hΨ
        linarith
    linarith
  -- In `G''(s)` for `a ≠ b`, EVERY of the 8 triple products contains an off-diagonal entry!
  have hG'' :
      ‖-(u * ((-(u * G s a (Sum.inl j₀) * G s (Sum.inr μ₀) (Sum.inl j₀) +
              conj u * G s a (Sum.inr μ₀) * G s (Sum.inl j₀) (Sum.inl j₀))) *
            G s (Sum.inr μ₀) b +
          G s a (Sum.inl j₀) *
            (-(u * G s (Sum.inr μ₀) (Sum.inl j₀) * G s (Sum.inr μ₀) b +
              conj u * G s (Sum.inr μ₀) (Sum.inr μ₀) * G s (Sum.inl j₀) b))) +
        conj u * ((-(u * G s a (Sum.inl j₀) * G s (Sum.inr μ₀) (Sum.inr μ₀) +
              conj u * G s a (Sum.inr μ₀) * G s (Sum.inl j₀) (Sum.inr μ₀))) *
            G s (Sum.inl j₀) b +
          G s a (Sum.inr μ₀) *
            (-(u * G s (Sum.inl j₀) (Sum.inl j₀) * G s (Sum.inr μ₀) b +
              conj u * G s (Sum.inl j₀) (Sum.inr μ₀) * G s (Sum.inl j₀) b))))‖ ≤
      8 * C ^ 2 * Ψ := by
    have hprod3 : ∀ x y z w' : Fin p ⊕ Fin n,
        (a ≠ x ∨ y ≠ z ∨ w' ≠ b) → ‖G s a x * G s y z * G s w' b‖ ≤ C ^ 2 * Ψ :=
      fun x y z w' hne ↦ by
        rw [norm_mul, norm_mul]
        rcases hne with h1 | h2 | h3
        · have m1 := mul_le_mul (hGw_off a x h1) (hGw_all y z) (norm_nonneg _) hΨ
          have m2 := mul_le_mul m1 (hGw_all w' b) (norm_nonneg _) (by positivity)
          linarith [show Ψ * C * C = C ^ 2 * Ψ by ring]
        · have m1 := mul_le_mul (hGw_all a x) (hGw_off y z h2) (norm_nonneg _) (by linarith)
          have m2 := mul_le_mul m1 (hGw_all w' b) (norm_nonneg _) (by positivity)
          linarith [show C * Ψ * C = C ^ 2 * Ψ by ring]
        · have m1 := mul_le_mul (hGw_all a x) (hGw_all y z) (norm_nonneg _) (by linarith)
          have m2 := mul_le_mul m1 (hGw_off w' b h3) (norm_nonneg _) (by positivity)
          linarith [show C * C * Ψ = C ^ 2 * Ψ by ring]
    have hterm : ∀ {c : ℂ} {x y z w' : Fin p ⊕ Fin n}, ‖c‖ = 1 →
        (a ≠ x ∨ y ≠ z ∨ w' ≠ b) → ‖c * (G s a x * G s y z * G s w' b)‖ ≤ C ^ 2 * Ψ :=
      fun {c x y z w'} hc hne ↦ by rw [norm_mul, hc, one_mul]; exact hprod3 x y z w' hne
    have h1 : a ≠ Sum.inl j₀ ∨ Sum.inr μ₀ ≠ Sum.inl j₀ ∨ Sum.inr μ₀ ≠ b := Or.inr (Or.inl (by simp))
    have h2 : a ≠ Sum.inr μ₀ ∨ (Sum.inl j₀ : Fin p ⊕ Fin n) ≠ Sum.inl j₀ ∨ Sum.inr μ₀ ≠ b := by
      by_cases ha : a = Sum.inr μ₀
      · right; right; intro hb; exact hab (ha.trans hb)
      · left; exact ha
    have h3 : a ≠ Sum.inl j₀ ∨ Sum.inr μ₀ ≠ Sum.inl j₀ ∨ Sum.inr μ₀ ≠ b := Or.inr (Or.inl (by simp))
    have h4 : a ≠ Sum.inl j₀ ∨ (Sum.inr μ₀ : Fin p ⊕ Fin n) ≠ Sum.inr μ₀ ∨ Sum.inl j₀ ≠ b := by
      by_cases ha : a = Sum.inl j₀
      · right; right; intro hb; exact hab (ha.trans hb)
      · left; exact ha
    have h5 : a ≠ Sum.inl j₀ ∨ (Sum.inr μ₀ : Fin p ⊕ Fin n) ≠ Sum.inr μ₀ ∨ Sum.inl j₀ ≠ b := h4
    have h6 : a ≠ Sum.inr μ₀ ∨ Sum.inl j₀ ≠ Sum.inr μ₀ ∨ Sum.inl j₀ ≠ b := Or.inr (Or.inl (by simp))
    have h7 : a ≠ Sum.inr μ₀ ∨ (Sum.inl j₀ : Fin p ⊕ Fin n) ≠ Sum.inl j₀ ∨ Sum.inr μ₀ ≠ b := h2
    have h8 : a ≠ Sum.inr μ₀ ∨ Sum.inl j₀ ≠ Sum.inr μ₀ ∨ Sum.inl j₀ ≠ b := Or.inr (Or.inl (by simp))
    have hu2 : ‖u ^ 2‖ = 1 := by rw [norm_pow, hu, one_pow]
    have hu1 : ‖u * conj u‖ = 1 := by rw [hu', norm_one]
    have huc2 : ‖conj u ^ 2‖ = 1 := by rw [norm_pow, RCLike.norm_conj, hu, one_pow]
    have hexp :
        -(u * ((-(u * G s a (Sum.inl j₀) * G s (Sum.inr μ₀) (Sum.inl j₀) +
                conj u * G s a (Sum.inr μ₀) * G s (Sum.inl j₀) (Sum.inl j₀))) *
              G s (Sum.inr μ₀) b +
            G s a (Sum.inl j₀) *
              (-(u * G s (Sum.inr μ₀) (Sum.inl j₀) * G s (Sum.inr μ₀) b +
                conj u * G s (Sum.inr μ₀) (Sum.inr μ₀) * G s (Sum.inl j₀) b))) +
          conj u * ((-(u * G s a (Sum.inl j₀) * G s (Sum.inr μ₀) (Sum.inr μ₀) +
                conj u * G s a (Sum.inr μ₀) * G s (Sum.inl j₀) (Sum.inr μ₀))) *
              G s (Sum.inl j₀) b +
            G s a (Sum.inr μ₀) *
              (-(u * G s (Sum.inl j₀) (Sum.inl j₀) * G s (Sum.inr μ₀) b +
                conj u * G s (Sum.inl j₀) (Sum.inr μ₀) * G s (Sum.inl j₀) b)))) =
        (u ^ 2 * (G s a (Sum.inl j₀) * G s (Sum.inr μ₀) (Sum.inl j₀) * G s (Sum.inr μ₀) b) +
          (u * conj u) * (G s a (Sum.inr μ₀) * G s (Sum.inl j₀) (Sum.inl j₀) *
            G s (Sum.inr μ₀) b) +
          u ^ 2 * (G s a (Sum.inl j₀) * G s (Sum.inr μ₀) (Sum.inl j₀) * G s (Sum.inr μ₀) b) +
          (u * conj u) * (G s a (Sum.inl j₀) * G s (Sum.inr μ₀) (Sum.inr μ₀) *
            G s (Sum.inl j₀) b)) +
        ((u * conj u) * (G s a (Sum.inl j₀) * G s (Sum.inr μ₀) (Sum.inr μ₀) *
            G s (Sum.inl j₀) b) +
          conj u ^ 2 * (G s a (Sum.inr μ₀) * G s (Sum.inl j₀) (Sum.inr μ₀) *
            G s (Sum.inl j₀) b) +
          (u * conj u) * (G s a (Sum.inr μ₀) * G s (Sum.inl j₀) (Sum.inl j₀) *
            G s (Sum.inr μ₀) b) +
          conj u ^ 2 * (G s a (Sum.inr μ₀) * G s (Sum.inl j₀) (Sum.inr μ₀) *
            G s (Sum.inl j₀) b)) := by ring
    rw [hexp]
    have htri4 : ∀ p₁ p₂ p₃ p₄ : ℂ, ‖p₁ + p₂ + p₃ + p₄‖ ≤ ‖p₁‖ + ‖p₂‖ + ‖p₃‖ + ‖p₄‖ :=
      fun p₁ p₂ p₃ p₄ ↦ by
        linarith [norm_add_le (p₁ + p₂ + p₃) p₄, norm_add_le (p₁ + p₂) p₃, norm_add_le p₁ p₂]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (htri4 _ _ _ _) (htri4 _ _ _ _)).trans ?_
    linarith [hterm hu2 h1, hterm hu1 h2, hterm hu2 h3, hterm hu1 h4,
      hterm hu1 h5, hterm huc2 h6, hterm hu1 h7, hterm huc2 h8]
  have hy1 : |iteratedDeriv 1 Y s| ≤ 2 * Ψ :=
    abs_iteratedDeriv_one_resolventEdgeIntegral_le X j₀ μ₀ hu hη hΨ s
      ⟨h₁.2.2.1, h₁.2.2.2.1⟩ ⟨h₂.2.2.1, h₂.2.2.2.1⟩
  have hy2 : |iteratedDeriv 2 Y s| ≤ 12 * C * Ψ :=
    abs_iteratedDeriv_two_resolventEdgeIntegral_le X j₀ μ₀ hu hu' hη hC hΨ hΨC s h₁ h₂
  have hf1 : |deriv F (Y s)| ≤ CF := by
    rw [← iteratedDeriv_one]; exact hF 1 le_rfl (by omega) _
  have hf2 : |iteratedDeriv 2 F (Y s)| ≤ CF := hF 2 (by omega) (by omega) _
  have hf3 : |iteratedDeriv 3 F (Y s)| ≤ CF := hF 3 (by omega) le_rfl _
  have hΨ2 : Ψ ^ 2 ≤ C * Ψ := by rw [sq]; exact mul_le_mul_of_nonneg_right hΨC hΨ
  have hcombine : ∀ {g0 g1 g2 : ℝ}, |g0| ≤ Ψ → |g1| ≤ 2 * C * Ψ → |g2| ≤ 8 * C ^ 2 * Ψ →
      |(iteratedDeriv 3 F (Y s) * iteratedDeriv 1 Y s ^ 2 +
          iteratedDeriv 2 F (Y s) * iteratedDeriv 2 Y s) * g0 +
        2 * (iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s) * g1 +
        deriv F (Y s) * g2| ≤ 100 * CF * C ^ 2 * Ψ := fun {g0 g1 g2} hg0 hg1 hg2 ↦ by
    have ha1 : |iteratedDeriv 3 F (Y s) * iteratedDeriv 1 Y s ^ 2 +
        iteratedDeriv 2 F (Y s) * iteratedDeriv 2 Y s| ≤ 16 * CF * C ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_pow, abs_mul]
      have hp : |iteratedDeriv 1 Y s| ^ 2 ≤ 4 * C ^ 2 := by
        calc |iteratedDeriv 1 Y s| ^ 2 ≤ (2 * Ψ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy1 2
          _ = 4 * Ψ ^ 2 := by ring
          _ ≤ 4 * C ^ 2 := by nlinarith [pow_le_pow_left₀ hΨ hΨC 2]
      have hy2C : |iteratedDeriv 2 Y s| ≤ 12 * C ^ 2 := hy2.trans (by nlinarith)
      have m1 := mul_le_mul hf3 hp (sq_nonneg _) hCF
      have m2 := mul_le_mul hf2 hy2C (abs_nonneg _) hCF
      linarith
    have t1 : |(iteratedDeriv 3 F (Y s) * iteratedDeriv 1 Y s ^ 2 +
        iteratedDeriv 2 F (Y s) * iteratedDeriv 2 Y s) * g0| ≤ 16 * CF * C ^ 2 * Ψ := by
      rw [abs_mul]; exact mul_le_mul ha1 hg0 (abs_nonneg _) (by positivity)
    have t2 : |2 * (iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s) * g1| ≤
        8 * CF * C ^ 2 * Ψ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have m1 := mul_le_mul hf2 hy1 (abs_nonneg _) hCF
      have m2 := mul_le_mul m1 hg1 (abs_nonneg _) (by positivity)
      have h8 : 2 * (CF * (2 * Ψ) * (2 * C * Ψ)) = 8 * CF * C * Ψ ^ 2 := by ring
      have hle : 8 * CF * C * Ψ ^ 2 ≤ 8 * CF * C ^ 2 * Ψ := by
        nlinarith [mul_nonneg hCF (show 0 ≤ C by linarith)]
      linarith
    have t3 : |deriv F (Y s) * g2| ≤ 8 * CF * C ^ 2 * Ψ := by
      rw [abs_mul]
      have m := mul_le_mul hf1 hg2 (abs_nonneg _) hCF; linarith
    have hnn : 0 ≤ CF * C ^ 2 * Ψ := by positivity
    linarith [abs_add_le ((iteratedDeriv 3 F (Y s) * iteratedDeriv 1 Y s ^ 2 +
          iteratedDeriv 2 F (Y s) * iteratedDeriv 2 Y s) * g0 +
        2 * (iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s) * g1)
      (deriv F (Y s) * g2),
      abs_add_le ((iteratedDeriv 3 F (Y s) * iteratedDeriv 1 Y s ^ 2 +
          iteratedDeriv 2 F (Y s) * iteratedDeriv 2 Y s) * g0)
        (2 * (iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s) * g1)]
  constructor
  · rw [hcalc.2.2.2.2.1 s]
    exact hcombine ((Complex.abs_re_le_norm _).trans (hGw_off a b hab))
      ((Complex.abs_re_le_norm _).trans hG'_ab) ((Complex.abs_re_le_norm _).trans hG'')
  · rw [hcalc.2.2.2.2.2 s]
    exact hcombine ((Complex.abs_im_le_norm _).trans (hGw_off a b hab))
      ((Complex.abs_im_le_norm _).trans hG'_ab) ((Complex.abs_im_le_norm _).trans hG'')

end ResolventProductCalculus

/-! ### Unspiked CDF squeezing from smooth edge-cutoff comparison -/

section CDFSqueezing

private lemma tendsto_natCast_rpow_of_neg' {α : ℝ} (hα : α < 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop (nhds 0) := by
  simpa only [Function.comp_def, neg_neg] using
    (tendsto_rpow_neg_atTop (show 0 < -α by linarith)).comp tendsto_natCast_atTop_atTop

private lemma continuous_sum_aux {X ι α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    [AddCommMonoid α] [ContinuousAdd α] (s : Finset ι) {f : ι → X → α}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_mul_conjTranspose_self {p n : ℕ} :
    Continuous fun M : Matrix (Fin p) (Fin n) ℂ ↦ M * Mᴴ := by
  have hentry : ∀ (r : Fin p) (c : Fin n),
      Continuous fun M : Matrix (Fin p) (Fin n) ℂ ↦ M r c := fun r c ↦
    (continuous_apply c).comp
      (continuous_apply r : Continuous fun M : Fin p → Fin n → ℂ ↦ M r)
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact continuous_sum_aux _ fun k _ ↦ (hentry i k).mul (continuous_star.comp (hentry j k))

/-- Pointwise sandwich relating `bbpECutoff (resolventEdgeIntegral X E₁ E₂ η)` to the indicator of
`λ_max(X Xᴴ) ≤ E₁ ± ℓ`. -/
theorem edgeCutoff_integral_sandwich {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p n : ℕ} (hp : 0 < p)
    (X : Ω → Matrix (Fin p) (Fin n) ℂ) (hX : AEMeasurable X P)
    {E₁ E₂ η ℓ : ℝ} (hη : 0 < η) (hℓ : 2 * η ≤ ℓ) (hE : E₁ + ℓ ≤ E₂ - ℓ) :
    P.real {ω | (Matrix.isHermitian_mul_conjTranspose_self (X ω)).eigenvalues₀
        ⟨0, by simpa using hp⟩ ≤ E₁ - ℓ} -
      P.real {ω | (1 : ℝ) / 3 < (2 / Real.pi) * (η / ℓ) * (E₂ - E₁) *
        ((Matrix.sampleCovResolvent (X ω) ((E₁ : ℂ) + (ℓ : ℂ) * I)).trace).im} ≤
      ∫ ω, bbpECutoff (Matrix.resolventEdgeIntegral (X ω) E₁ E₂ η) ∂P ∧
    ∫ ω, bbpECutoff (Matrix.resolventEdgeIntegral (X ω) E₁ E₂ η) ∂P ≤
      P.real {ω | (Matrix.isHermitian_mul_conjTranspose_self (X ω)).eigenvalues₀
        ⟨0, by simpa using hp⟩ ≤ E₁ + ℓ} +
      P.real {ω | E₂ - ℓ < (Matrix.isHermitian_mul_conjTranspose_self (X ω)).eigenvalues₀
        ⟨0, by simpa using hp⟩} := by
  have hℓpos : 0 < ℓ := by linarith
  have hE12 : E₁ ≤ E₂ := by linarith
  -- Continuity of `M ↦ bbpECutoff (resolventEdgeIntegral M E₁ E₂ η)` gives measurability & L¹.
  have hf_le1 : ∀ ω, bbpECutoff (Matrix.resolventEdgeIntegral (X ω) E₁ E₂ η) ≤ 1 := fun ω ↦
    bbp_eCut_le_one _
  have hf_nn : ∀ ω, 0 ≤ bbpECutoff (Matrix.resolventEdgeIntegral (X ω) E₁ E₂ η) := fun ω ↦
    bbp_eCut_nonneg _
  -- Build measurable supersets / subsets using the pointwise deterministic sandwich.
  set S_lo := {ω | (Matrix.isHermitian_mul_conjTranspose_self (X ω)).eigenvalues₀
    ⟨0, by simpa using hp⟩ ≤ E₁ - ℓ}
  set B_im := {ω | (1 : ℝ) / 3 < (2 / Real.pi) * (η / ℓ) * (E₂ - E₁) *
    ((Matrix.sampleCovResolvent (X ω) ((E₁ : ℂ) + (ℓ : ℂ) * I)).trace).im}
  set S_hi := {ω | (Matrix.isHermitian_mul_conjTranspose_self (X ω)).eigenvalues₀
    ⟨0, by simpa using hp⟩ ≤ E₁ + ℓ}
  set B_hi := {ω | E₂ - ℓ < (Matrix.isHermitian_mul_conjTranspose_self (X ω)).eigenvalues₀
    ⟨0, by simpa using hp⟩}
  have hpt_lo : ∀ ω, (S_lo \ B_im).indicator (fun _ ↦ (1 : ℝ)) ω ≤
      bbpECutoff (Matrix.resolventEdgeIntegral (X ω) E₁ E₂ η) := fun ω ↦ by
    by_cases hω : ω ∈ S_lo \ B_im
    · rw [Set.indicator_of_mem hω]
      have hlam : ∀ k : Fin p,
          (Matrix.isHermitian_mul_conjTranspose_self (X ω)).eigenvalues k ≤ E₁ - ℓ := fun k ↦ by
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
        have hk : (Matrix.isHermitian_mul_conjTranspose_self (X ω)).eigenvalues k =
            (Matrix.isHermitian_mul_conjTranspose_self (X ω)).eigenvalues₀ (e.symm k) := by
          rw [← (Matrix.isHermitian_mul_conjTranspose_self (X ω)).eigenvalues_apply_equivOfCardEq
            (e.symm k), e.apply_symm_apply]
        rw [hk]
        exact ((Matrix.isHermitian_mul_conjTranspose_self (X ω)).eigenvalues₀_antitone
          (Nat.zero_le _)).trans hω.1
      have hY := Matrix.resolventEdgeIntegral_le_of_eigenvalues_le (X ω) hE12 hη hℓpos hlam
      have hbad : (2 / Real.pi) * (η / ℓ) * (E₂ - E₁) *
          ((Matrix.sampleCovResolvent (X ω) ((E₁ : ℂ) + (ℓ : ℂ) * I)).trace).im ≤ 1 / 3 :=
        not_lt.mp hω.2
      rw [bbp_eCut_one_of_le (hY.trans hbad)]
    · rw [Set.indicator_of_notMem hω]; exact hf_nn ω
  have hpt_hi : ∀ ω, bbpECutoff (Matrix.resolventEdgeIntegral (X ω) E₁ E₂ η) ≤
      (S_hi ∪ B_hi).indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    by_cases hω : ω ∈ S_hi ∪ B_hi
    · rw [Set.indicator_of_mem hω]; exact hf_le1 ω
    · rw [Set.indicator_of_notMem hω]
      have hgt : E₁ + ℓ < (Matrix.isHermitian_mul_conjTranspose_self (X ω)).eigenvalues₀
          ⟨0, by simpa using hp⟩ := not_le.mp fun h ↦ hω (Or.inl h)
      have hle : (Matrix.isHermitian_mul_conjTranspose_self (X ω)).eigenvalues₀
          ⟨0, by simpa using hp⟩ ≤ E₂ - ℓ := not_lt.mp fun h ↦ hω (Or.inr h)
      let k₀ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
        ⟨0, by simpa using hp⟩
      have hk₀ : (Matrix.isHermitian_mul_conjTranspose_self (X ω)).eigenvalues k₀ =
          (Matrix.isHermitian_mul_conjTranspose_self (X ω)).eigenvalues₀
            ⟨0, by simpa using hp⟩ :=
        (Matrix.isHermitian_mul_conjTranspose_self (X ω)).eigenvalues_apply_equivOfCardEq _
      have hY := Matrix.resolventEdgeIntegral_ge_two_thirds (X ω) hη hℓ
        ⟨k₀, hk₀ ▸ hgt.le, hk₀ ▸ hle⟩
      rw [bbp_eCut_zero_of_ge hY]
  -- Continuity of `M ↦ resolventEdgeIntegral M E₁ E₂ η` and eigenvalues gives integrability.
  have hcont_Y : Continuous fun M : Matrix (Fin p) (Fin n) ℂ ↦
      bbpECutoff (Matrix.resolventEdgeIntegral M E₁ E₂ η) := by
    have hcont_r : Continuous fun M : Matrix (Fin p) (Fin n) ℂ ↦
        Matrix.resolventEdgeIntegral M E₁ E₂ η := by
      have heq : (fun M : Matrix (Fin p) (Fin n) ℂ ↦ Matrix.resolventEdgeIntegral M E₁ E₂ η) =
          fun M ↦ (1 / Real.pi) * ∑ k : Fin p,
            (Real.arctan ((E₂ - (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues k) / η) -
              Real.arctan ((E₁ -
                (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues k) / η)) :=
        funext fun M ↦ Matrix.resolventEdgeIntegral_eq_sum_arctan M hη
      rw [heq]
      -- Continuity via `PaperLib.Matrix.IsHermitian.continuous_eigenvalues₀`.
      have hsum_eq : ∀ M : Matrix (Fin p) (Fin n) ℂ,
          ∑ k : Fin p,
            (Real.arctan ((E₂ - (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues k) / η) -
              Real.arctan ((E₁ -
                (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues k) / η)) =
          ∑ j : Fin (Fintype.card (Fin p)),
            (Real.arctan ((E₂ - (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues₀ j) / η) -
              Real.arctan ((E₁ -
                (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues₀ j) / η)) := fun M ↦ by
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
        refine Fintype.sum_equiv e.symm _ _ fun k ↦ ?_
        have hk : (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues k =
            (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues₀ (e.symm k) := by
          rw [← (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues_apply_equivOfCardEq
            (e.symm k), e.apply_symm_apply]
        rw [hk]
      simp_rw [hsum_eq]
      have heig_cont : ∀ j : Fin (Fintype.card (Fin p)),
          Continuous fun M : Matrix (Fin p) (Fin n) ℂ ↦
            (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues₀ j := fun j ↦
        PaperLib.Matrix.IsHermitian.continuous_eigenvalues₀
          Matrix.isHermitian_mul_conjTranspose_self continuous_mul_conjTranspose_self j
      have hterm : ∀ j : Fin (Fintype.card (Fin p)), Continuous fun M : Matrix (Fin p) (Fin n) ℂ ↦
          Real.arctan ((E₂ - (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues₀ j) / η) -
          Real.arctan ((E₁ - (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues₀ j) / η) :=
        fun j ↦ (Real.continuous_arctan.comp ((continuous_const.sub (heig_cont j)).div_const η)).sub
          (Real.continuous_arctan.comp ((continuous_const.sub (heig_cont j)).div_const η))
      refine continuous_const.mul ?_
      exact continuous_sum_aux _ fun j _ ↦ hterm j
    exact (bbp_cd_eCut (k := (⊤ : ℕ∞))).continuous.comp hcont_r
  have hf_int : Integrable (fun ω ↦ bbpECutoff (Matrix.resolventEdgeIntegral (X ω) E₁ E₂ η)) P :=
    Integrable.of_bound (hcont_Y.measurable.comp_aemeasurable hX).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn ω)]; exact hf_le1 ω)
  -- Measurability of `S_lo`, `B_im`, `S_hi`, `B_hi`.
  have hlam0_cont : Continuous fun M : Matrix (Fin p) (Fin n) ℂ ↦
      (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues₀ ⟨0, by simpa using hp⟩ :=
    PaperLib.Matrix.IsHermitian.continuous_eigenvalues₀
      Matrix.isHermitian_mul_conjTranspose_self continuous_mul_conjTranspose_self
      ⟨0, by simpa using hp⟩
  have hlam0_meas : AEMeasurable (fun ω ↦
      (Matrix.isHermitian_mul_conjTranspose_self (X ω)).eigenvalues₀ ⟨0, by simpa using hp⟩) P :=
    hlam0_cont.measurable.comp_aemeasurable hX
  have him_cont : Continuous fun M : Matrix (Fin p) (Fin n) ℂ ↦
      (2 / Real.pi) * (η / ℓ) * (E₂ - E₁) *
        ((Matrix.sampleCovResolvent M ((E₁ : ℂ) + (ℓ : ℂ) * I)).trace).im := by
    have hw : ((E₁ : ℂ) + (ℓ : ℂ) * I).im ≠ 0 := by simp [hℓpos.ne']
    have htr : ∀ M : Matrix (Fin p) (Fin n) ℂ,
        ((Matrix.sampleCovResolvent M ((E₁ : ℂ) + (ℓ : ℂ) * I)).trace).im =
        ∑ j : Fin (Fintype.card (Fin p)),
          ℓ / ((E₁ - (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues₀ j) ^ 2 +
            ℓ ^ 2) := by
      intro M
      rw [Matrix.trace_sampleCovResolvent_eq_sum_eigenvalues M hw, Complex.im_sum]
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
      refine Fintype.sum_equiv e.symm _ _ fun k ↦ ?_
      have hk : (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues k =
          (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues₀ (e.symm k) := by
        rw [← (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues_apply_equivOfCardEq
          (e.symm k), e.apply_symm_apply]
      rw [hk]
      set lam := (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues₀ (e.symm k)
      have hrew : (lam : ℂ) - ((E₁ : ℂ) + (ℓ : ℂ) * I) =
          ((lam - E₁ : ℝ) : ℂ) + ((-ℓ : ℝ) : ℂ) * I := by push_cast; ring
      rw [hrew, Complex.inv_im]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero, Complex.normSq_apply,
        Complex.add_re, Complex.mul_re, sub_zero]
      ring
    simp_rw [htr]
    refine continuous_const.mul (continuous_sum_aux _ fun j _ ↦ ?_)
    have hj : Continuous fun M : Matrix (Fin p) (Fin n) ℂ ↦
        (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues₀ j :=
      PaperLib.Matrix.IsHermitian.continuous_eigenvalues₀
        Matrix.isHermitian_mul_conjTranspose_self continuous_mul_conjTranspose_self j
    exact continuous_const.div (((continuous_const.sub hj).pow 2).add continuous_const)
      (fun _ ↦ by positivity)
  have hSlo : NullMeasurableSet S_lo P := hlam0_meas.nullMeasurable measurableSet_Iic
  have hBim : NullMeasurableSet B_im P :=
    (him_cont.measurable.comp_aemeasurable hX).nullMeasurable measurableSet_Ioi
  have hShi : NullMeasurableSet S_hi P := hlam0_meas.nullMeasurable measurableSet_Iic
  have hBhi : NullMeasurableSet B_hi P := hlam0_meas.nullMeasurable measurableSet_Ioi
  have h_ind_ae : ∀ {S T : Set Ω}, S =ᵐ[P] T →
      S.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] T.indicator (fun _ ↦ (1 : ℝ)) := fun {S T} hST ↦ by
    have ⟨h1, h2⟩ := ae_eq_set.mp hST
    have hiff : ∀ᵐ ω ∂P, ω ∈ S ↔ ω ∈ T := by
      rw [ae_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null h1 h2)
      by_cases hS : ω ∈ S
      · exact Or.inl ⟨hS, fun hT ↦ hω ⟨fun _ ↦ hT, fun _ ↦ hS⟩⟩
      · by_cases hT : ω ∈ T
        · exact Or.inr ⟨hT, hS⟩
        · exact absurd ⟨fun h ↦ absurd h hS, fun h ↦ absurd h hT⟩ hω
    exact hiff.mono fun ω hω ↦ by
      by_cases hS : ω ∈ S
      · simp only [Set.indicator_of_mem hS, Set.indicator_of_mem (hω.mp hS)]
      · simp only [Set.indicator_of_notMem hS, Set.indicator_of_notMem (mt hω.mpr hS)]
  have h_ind_int : ∀ {S : Set Ω}, NullMeasurableSet S P →
      Integrable (S.indicator (fun _ ↦ (1 : ℝ))) P := fun {S} hS ↦ by
    obtain ⟨T, hTm, hST⟩ := hS
    exact ((integrable_const (1 : ℝ)).indicator hTm).congr (h_ind_ae hST.symm)
  have h_ind_eq : ∀ {S : Set Ω}, NullMeasurableSet S P →
      ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real S := fun {S} hS ↦ by
    obtain ⟨T, hTm, hST⟩ := hS
    rw [integral_congr_ae (h_ind_ae hST)]
    change ∫ ω, T.indicator (1 : Ω → ℝ) ω ∂P = P.real S
    rw [integral_indicator_one hTm, Measure.real, Measure.real, measure_congr hST]
  constructor
  · have h1 := integral_mono (h_ind_int (hSlo.diff hBim)) hf_int hpt_lo
    rw [h_ind_eq (hSlo.diff hBim)] at h1
    have hsub : P.real S_lo ≤ P.real (S_lo \ B_im) + P.real B_im := by
      have hinc : S_lo ⊆ (S_lo \ B_im) ∪ B_im := fun ω hω ↦ by
        by_cases hb : ω ∈ B_im
        · exact Or.inr hb
        · exact Or.inl ⟨hω, hb⟩
      exact (measureReal_mono hinc).trans (measureReal_union_le _ _)
    linarith
  · have h2 := integral_mono hf_int (h_ind_int (hShi.union hBhi)) hpt_hi
    rw [h_ind_eq (hShi.union hBhi)] at h2
    exact h2.trans (measureReal_union_le S_hi B_hi)

/-- **Unspiked Tracy--Widom CDF squeezing**: if `X_n` and `G_n` both satisfy upper edge rigidity
at `a_+(p_n/n) + n^{-2/3 + 1/120}` and local `Im Tr G₁(E₁ + i ℓ)` control at `ℓ = n^{-2/3 - 1/120}`,
their smooth edge-cutoff expectations agree asymptotically, and `G_n` converges in distribution to a
continuous CDF `F_lim`, then `X_n` converges in distribution to `F_lim`. -/
theorem tendsto_unspiked_bbpRescaled_of_edgeCutoff_comparison
    {ΩX ΩG : ℕ → Type*} [∀ n, MeasurableSpace (ΩX n)] [∀ n, MeasurableSpace (ΩG n)]
    (PX : ∀ n, Measure (ΩX n)) [∀ n, IsProbabilityMeasure (PX n)]
    (PG : ∀ n, Measure (ΩG n)) [∀ n, IsProbabilityMeasure (PG n)]
    {pDim : ℕ → ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / n) atTop (nhds γ))
    (X : ∀ n, ΩX n → Matrix (Fin (pDim n)) (Fin n) ℂ) (hXm : ∀ n ≥ 1, AEMeasurable (X n) (PX n))
    (G : ∀ n, ΩG n → Matrix (Fin (pDim n)) (Fin n) ℂ) (hGm : ∀ n ≥ 1, AEMeasurable (G n) (PG n))
    {F_lim : ℝ → ℝ} (hF_cont : Continuous F_lim)
    (hG_lim : ∀ s : ℝ, Tendsto (fun n : ℕ ↦ (PG n).real {ω |
        ((n : ℝ) ^ ((2 : ℝ) / 3) / marchenkoPasturEdgeScale ((pDim n : ℝ) / n)) *
          ((if hp : 0 < pDim n then
            (Matrix.isHermitian_mul_conjTranspose_self (G n ω)).eigenvalues₀
              ⟨0, by simpa using hp⟩ else 0) -
            marchenkoPasturUpperEdge ((pDim n : ℝ) / n)) ≤ s}) atTop (nhds (F_lim s)))
    (hX_rigid : Tendsto (fun n : ℕ ↦ (PX n).real {ω | ∃ hp : 0 < pDim n,
        marchenkoPasturUpperEdge ((pDim n : ℝ) / n) + (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) / 2 <
          (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
            ⟨0, by simpa using hp⟩}) atTop (nhds 0))
    (hG_rigid : Tendsto (fun n : ℕ ↦ (PG n).real {ω | ∃ hp : 0 < pDim n,
        marchenkoPasturUpperEdge ((pDim n : ℝ) / n) + (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) / 2 <
          (Matrix.isHermitian_mul_conjTranspose_self (G n ω)).eigenvalues₀
            ⟨0, by simpa using hp⟩}) atTop (nhds 0))
    (hX_im : ∀ s : ℝ,
      let E₁ : ℕ → ℝ := fun n ↦ marchenkoPasturUpperEdge ((pDim n : ℝ) / n) +
        s * marchenkoPasturEdgeScale ((pDim n : ℝ) / n) * (n : ℝ) ^ (-(2 : ℝ) / 3)
      let E₂ : ℕ → ℝ := fun n ↦ marchenkoPasturUpperEdge ((pDim n : ℝ) / n) +
        (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120)
      let ℓ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 120)
      let η : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(2 : ℝ) / 3 - (5 : ℝ) / 120)
      Tendsto (fun n : ℕ ↦ (PX n).real {ω | (1 : ℝ) / 3 <
        (2 / Real.pi) * (η n / ℓ n) * (E₂ n - E₁ n) *
          ((Matrix.sampleCovResolvent (X n ω) ((E₁ n : ℂ) + (ℓ n : ℂ) * I)).trace).im})
        atTop (nhds 0))
    (hG_im : ∀ s : ℝ,
      let E₁ : ℕ → ℝ := fun n ↦ marchenkoPasturUpperEdge ((pDim n : ℝ) / n) +
        s * marchenkoPasturEdgeScale ((pDim n : ℝ) / n) * (n : ℝ) ^ (-(2 : ℝ) / 3)
      let E₂ : ℕ → ℝ := fun n ↦ marchenkoPasturUpperEdge ((pDim n : ℝ) / n) +
        (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120)
      let ℓ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 120)
      let η : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(2 : ℝ) / 3 - (5 : ℝ) / 120)
      Tendsto (fun n : ℕ ↦ (PG n).real {ω | (1 : ℝ) / 3 <
        (2 / Real.pi) * (η n / ℓ n) * (E₂ n - E₁ n) *
          ((Matrix.sampleCovResolvent (G n ω) ((E₁ n : ℂ) + (ℓ n : ℂ) * I)).trace).im})
        atTop (nhds 0))
    (hcomp : ∀ s : ℝ,
      let E₁ : ℕ → ℝ := fun n ↦ marchenkoPasturUpperEdge ((pDim n : ℝ) / n) +
        s * marchenkoPasturEdgeScale ((pDim n : ℝ) / n) * (n : ℝ) ^ (-(2 : ℝ) / 3)
      let E₂ : ℕ → ℝ := fun n ↦ marchenkoPasturUpperEdge ((pDim n : ℝ) / n) +
        (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120)
      let η : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(2 : ℝ) / 3 - (5 : ℝ) / 120)
      Tendsto (fun n : ℕ ↦
        |∫ ω, bbpECutoff (Matrix.resolventEdgeIntegral (X n ω) (E₁ n) (E₂ n) (η n)) ∂(PX n) -
          ∫ ω, bbpECutoff (Matrix.resolventEdgeIntegral (G n ω) (E₁ n) (E₂ n) (η n)) ∂(PG n)|)
        atTop (nhds 0))
    (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (PX n).real {ω |
        ((n : ℝ) ^ ((2 : ℝ) / 3) / marchenkoPasturEdgeScale ((pDim n : ℝ) / n)) *
          ((if hp : 0 < pDim n then
            (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
              ⟨0, by simpa using hp⟩ else 0) -
            marchenkoPasturUpperEdge ((pDim n : ℝ) / n)) ≤ s})
      atTop (nhds (F_lim s)) := by
  set aU : ℕ → ℝ := fun n ↦ marchenkoPasturUpperEdge ((pDim n : ℝ) / n)
  set σn : ℕ → ℝ := fun n ↦ marchenkoPasturEdgeScale ((pDim n : ℝ) / n)
  set E₂ : ℕ → ℝ := fun n ↦ aU n + (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120)
  set ℓ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 120)
  set η : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(2 : ℝ) / 3 - (5 : ℝ) / 120)
  set FX : ℝ → ℕ → ℝ := fun t n ↦ (PX n).real {ω |
    ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) *
      ((if hp : 0 < pDim n then
        (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
          ⟨0, by simpa using hp⟩ else 0) - aU n) ≤ t}
  set FG : ℝ → ℕ → ℝ := fun t n ↦ (PG n).real {ω |
    ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) *
      ((if hp : 0 < pDim n then
        (Matrix.isHermitian_mul_conjTranspose_self (G n ω)).eigenvalues₀
          ⟨0, by simpa using hp⟩ else 0) - aU n) ≤ t}
  have hp_pos : ∀ᶠ n : ℕ in atTop, 0 < pDim n := by
    filter_upwards [eventually_ge_atTop 1,
      hratio.eventually (Ioi_mem_nhds (by linarith : γ / 2 < γ))] with n hn1 hr
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hp0 : (0 : ℝ) < pDim n := by
      have := (lt_div_iff₀ hn0).mp hr; nlinarith
    exact_mod_cast hp0
  have hγn_pos : ∀ᶠ n : ℕ in atTop, 0 < (pDim n : ℝ) / n :=
    hratio.eventually (Ioi_mem_nhds hγ)
  have hσ_lim : Tendsto σn atTop (nhds (marchenkoPasturEdgeScale γ)) :=
    (continuousOn_marchenkoPasturEdgeScale.continuousAt (Ioi_mem_nhds hγ)).tendsto.comp hratio
  have hσ_pos : 0 < marchenkoPasturEdgeScale γ := marchenkoPasturEdgeScale_pos hγ
  have hinv : ∀ {n : ℕ}, 1 ≤ n → 0 < σn n → ∀ (t lam : ℝ),
      ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) * (lam - aU n) ≤ t ↔
        lam ≤ aU n + t * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3) := fun {n} hn1 hσp t lam ↦ by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hrp : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (-(2 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hn0, show (2 : ℝ) / 3 + -(2 : ℝ) / 3 = 0 by ring, Real.rpow_zero]
    have hfac : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) / σn n := div_pos (Real.rpow_pos_of_pos hn0 _) hσp
    have heq : ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) * (t * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3)) = t := by
      calc ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) * (t * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3))
          = t * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (-(2 : ℝ) / 3)) * (σn n / σn n) := by ring
        _ = t := by rw [hrp, div_self hσp.ne', mul_one, mul_one]
    constructor
    · intro h
      have h1 : lam - aU n ≤ t * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
        have h2 : ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) * (lam - aU n) ≤
            ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) * (t * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3)) := by
          rwa [heq]
        exact le_of_mul_le_mul_left h2 hfac
      linarith
    · intro h
      have h1 : lam - aU n ≤ t * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hfac.le
      rwa [heq] at h2
  -- Core ε-shift comparison: for any `t : ℝ` and `δ > 0`, eventually
  -- `FX t n ≤ FG (t + δ) n + err_hi n` and `FG (t - δ) n - err_lo n ≤ FX t n`.
  have hgeom : ∀ t : ℝ, ∀ δ > 0,
      ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 0 < pDim n ∧ 0 < σn n ∧ 2 * η n ≤ ℓ n ∧
        aU n + t * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3) + ℓ n ≤ E₂ n - ℓ n ∧
        ℓ n ≤ (δ / 2) * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3) ∧
        (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) / 2 ≤
          (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) - ℓ n := by
    intro t δ hδ
    have hr1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(4 : ℝ) / 120)) atTop (nhds 0) :=
      tendsto_natCast_rpow_of_neg' (by norm_num)
    have hr2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / 120)) atTop (nhds 0) :=
      tendsto_natCast_rpow_of_neg' (by norm_num)
    have hr3 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ) / 120)) atTop (nhds 0) :=
      tendsto_natCast_rpow_of_neg' (by norm_num)
    have hσ_shift : Tendsto (fun n : ℕ ↦ |t| * σn n * (n : ℝ) ^ (-(1 : ℝ) / 120))
        atTop (nhds 0) := by
      simpa using ((hσ_lim.const_mul |t|).mul hr2)
    have hσ_lo : ∀ᶠ n : ℕ in atTop, marchenkoPasturEdgeScale γ / 2 < σn n :=
      hσ_lim.eventually (Ioi_mem_nhds (by linarith : marchenkoPasturEdgeScale γ / 2 <
        marchenkoPasturEdgeScale γ))
    filter_upwards [eventually_ge_atTop 1, hp_pos, hγn_pos, hσ_lo,
      hr1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hr2.eventually (Iio_mem_nhds (show 0 < (δ / 2) * (marchenkoPasturEdgeScale γ / 2) by
        positivity)),
      hr3.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      hσ_shift.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
      with n hn1 hp hγnp hσl h1 h2 h3 h4
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hσp : 0 < σn n := marchenkoPasturEdgeScale_pos hγnp
    have hℓp : 0 < ℓ n := Real.rpow_pos_of_pos hn0 _
    have hE₂p : 0 < (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) := Real.rpow_pos_of_pos hn0 _
    have hη_le : 2 * η n ≤ ℓ n := by
      have hdiv : η n = (n : ℝ) ^ (-(4 : ℝ) / 120) * ℓ n := by
        dsimp only [η, ℓ]; rw [← Real.rpow_add hn0]; congr 1; ring
      rw [hdiv]; nlinarith
    have hℓ_le_δ : ℓ n ≤ (δ / 2) * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
      have hdiv : ℓ n = (n : ℝ) ^ (-(1 : ℝ) / 120) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
        dsimp only [ℓ]; rw [← Real.rpow_add hn0]; congr 1; ring
      rw [hdiv]
      have hcoef : (n : ℝ) ^ (-(1 : ℝ) / 120) ≤ (δ / 2) * σn n := by nlinarith
      exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_pos_of_pos hn0 _).le
    have hℓ_le_E₂ : ℓ n ≤ (1 / 4) * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) := by
      have hdiv : ℓ n = (n : ℝ) ^ (-(2 : ℝ) / 120) * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) := by
        dsimp only [ℓ]; rw [← Real.rpow_add hn0]; congr 1; ring
      rw [hdiv]
      exact mul_le_mul_of_nonneg_right h3.le hE₂p.le
    have ht_le : t * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤
        (1 / 4) * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) := by
      have hdiv : (n : ℝ) ^ (-(2 : ℝ) / 3) =
          (n : ℝ) ^ (-(1 : ℝ) / 120) * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) := by
        rw [← Real.rpow_add hn0]; congr 1; ring
      rw [hdiv]
      have hle : t * σn n * (n : ℝ) ^ (-(1 : ℝ) / 120) ≤
          |t| * σn n * (n : ℝ) ^ (-(1 : ℝ) / 120) := by
        have hnn : 0 ≤ σn n * (n : ℝ) ^ (-(1 : ℝ) / 120) := by positivity
        nlinarith [le_abs_self t]
      have hcoef : t * σn n * (n : ℝ) ^ (-(1 : ℝ) / 120) ≤ 1 / 4 := hle.trans h4.le
      calc t * σn n * ((n : ℝ) ^ (-(1 : ℝ) / 120) * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120))
          = (t * σn n * (n : ℝ) ^ (-(1 : ℝ) / 120)) * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) := by
            ring
        _ ≤ (1 / 4) * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) :=
            mul_le_mul_of_nonneg_right hcoef hE₂p.le
    exact ⟨hn1, hp, hσp, hη_le, by dsimp only [E₂]; linarith, hℓ_le_δ, by linarith⟩
  -- Prove convergence via `Metric.tendsto_atTop`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := s)) (ε / 2)
    (half_pos hε)
  set δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  have hδ'_lt : δ' < δ := by dsimp only [δ']; linarith
  have hF_up : F_lim (s + δ') < F_lim s + ε / 2 := by
    have h := hFδ (show dist (s + δ') s < δ by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ']; exact hδ'_lt)
    rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
  have hF_dn : F_lim s - ε / 2 < F_lim (s - δ') := by
    have h := hFδ (show dist (s - δ') s < δ by
      rw [Real.dist_eq, show s - δ' - s = -δ' by ring, abs_neg, abs_of_pos hδ']; exact hδ'_lt)
    rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).1]
  -- Upper comparison: `FX s n ≤ FG (s + δ') n + err_up n` with `err_up → 0`.
  have hup_ev : ∀ᶠ n : ℕ in atTop, FX s n < F_lim s + ε := by
    set s₁ := s + δ' / 2
    set E₁u : ℕ → ℝ := fun n ↦ aU n + s₁ * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3)
    have hFG_up := (hG_lim (s + δ')).eventually (Iio_mem_nhds hF_up)
    have herr_lim : Tendsto (fun n : ℕ ↦
        (PX n).real {ω | (1 : ℝ) / 3 < (2 / Real.pi) * (η n / ℓ n) * (E₂ n - E₁u n) *
          ((Matrix.sampleCovResolvent (X n ω) ((E₁u n : ℂ) + (ℓ n : ℂ) * I)).trace).im} +
        |∫ ω, bbpECutoff (Matrix.resolventEdgeIntegral (X n ω) (E₁u n) (E₂ n) (η n)) ∂(PX n) -
          ∫ ω, bbpECutoff (Matrix.resolventEdgeIntegral (G n ω) (E₁u n) (E₂ n) (η n)) ∂(PG n)| +
        (PG n).real {ω | ∃ hp : 0 < pDim n,
          aU n + (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) / 2 <
            (Matrix.isHermitian_mul_conjTranspose_self (G n ω)).eigenvalues₀
              ⟨0, by simpa using hp⟩}) atTop (nhds 0) := by
      have h0 : (0 : ℝ) + 0 + 0 = 0 := by ring
      rw [← h0]
      exact ((hX_im s₁).add (hcomp s₁)).add hG_rigid
    filter_upwards [hgeom s₁ δ' hδ', hFG_up, herr_lim.eventually (Iio_mem_nhds (half_pos hε))]
      with n ⟨hn1, hp, hσp, hηℓ, hE12, hℓδ, hE₂half⟩ hFGn herrn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hηp : 0 < η n := Real.rpow_pos_of_pos hn0 _
    have hE12' : E₁u n + ℓ n ≤ E₂ n - ℓ n := hE12
    have hsX := edgeCutoff_integral_sandwich (PX n) hp (X n) (hXm n hn1) hηp hηℓ hE12'
    have hsG := edgeCutoff_integral_sandwich (PG n) hp (G n) (hGm n hn1) hηp hηℓ hE12'
    have hsubX : FX s n ≤ (PX n).real {ω |
        (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
          ⟨0, by simpa using hp⟩ ≤ E₁u n - ℓ n} := by
      refine measureReal_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq, hp, ↓reduceDIte] at hω ⊢
      have hle := (hinv hn1 hσp s _).mp hω
      dsimp only [E₁u, s₁]
      linarith
    have hsubG : (PG n).real {ω |
        (Matrix.isHermitian_mul_conjTranspose_self (G n ω)).eigenvalues₀
          ⟨0, by simpa using hp⟩ ≤ E₁u n + ℓ n} ≤ FG (s + δ') n := by
      refine measureReal_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq, hp, ↓reduceDIte] at hω ⊢
      refine (hinv hn1 hσp (s + δ') _).mpr ?_
      dsimp only [E₁u, s₁] at hω
      linarith
    have hrigG : (PG n).real {ω | E₂ n - ℓ n <
        (Matrix.isHermitian_mul_conjTranspose_self (G n ω)).eigenvalues₀
          ⟨0, by simpa using hp⟩} ≤
        (PG n).real {ω | ∃ hp' : 0 < pDim n,
          aU n + (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) / 2 <
            (Matrix.isHermitian_mul_conjTranspose_self (G n ω)).eigenvalues₀
              ⟨0, by simpa using hp'⟩} :=
      measureReal_mono fun ω hω ↦ ⟨hp, by
        simp only [Set.mem_ofPred_eq] at hω; dsimp only [E₂] at hω ⊢; linarith⟩
    have habs := (abs_le.mp (le_refl |∫ ω, bbpECutoff (Matrix.resolventEdgeIntegral (X n ω)
        (E₁u n) (E₂ n) (η n)) ∂(PX n) -
      ∫ ω, bbpECutoff (Matrix.resolventEdgeIntegral (G n ω) (E₁u n) (E₂ n) (η n)) ∂(PG n)|)).2
    have hFGn' : FG (s + δ') n < F_lim s + ε / 2 := hFGn
    linarith [hsX.1, hsG.2]
  -- Lower comparison: `F_lim s - ε < FX s n`.
  have hdn_ev : ∀ᶠ n : ℕ in atTop, F_lim s - ε < FX s n := by
    set s₂ := s - δ' / 2
    set E₁d : ℕ → ℝ := fun n ↦ aU n + s₂ * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3)
    have hFG_dn := (hG_lim (s - δ')).eventually (Ioi_mem_nhds hF_dn)
    have herr_lim : Tendsto (fun n : ℕ ↦
        (PG n).real {ω | (1 : ℝ) / 3 < (2 / Real.pi) * (η n / ℓ n) * (E₂ n - E₁d n) *
          ((Matrix.sampleCovResolvent (G n ω) ((E₁d n : ℂ) + (ℓ n : ℂ) * I)).trace).im} +
        |∫ ω, bbpECutoff (Matrix.resolventEdgeIntegral (X n ω) (E₁d n) (E₂ n) (η n)) ∂(PX n) -
          ∫ ω, bbpECutoff (Matrix.resolventEdgeIntegral (G n ω) (E₁d n) (E₂ n) (η n)) ∂(PG n)| +
        (PX n).real {ω | ∃ hp : 0 < pDim n,
          aU n + (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) / 2 <
            (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
              ⟨0, by simpa using hp⟩}) atTop (nhds 0) := by
      have h0 : (0 : ℝ) + 0 + 0 = 0 := by ring
      rw [← h0]
      exact ((hG_im s₂).add (hcomp s₂)).add hX_rigid
    filter_upwards [hgeom s₂ δ' hδ', hFG_dn, herr_lim.eventually (Iio_mem_nhds (half_pos hε))]
      with n ⟨hn1, hp, hσp, hηℓ, hE12, hℓδ, hE₂half⟩ hFGn herrn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hηp : 0 < η n := Real.rpow_pos_of_pos hn0 _
    have hE12' : E₁d n + ℓ n ≤ E₂ n - ℓ n := hE12
    have hsX := edgeCutoff_integral_sandwich (PX n) hp (X n) (hXm n hn1) hηp hηℓ hE12'
    have hsG := edgeCutoff_integral_sandwich (PG n) hp (G n) (hGm n hn1) hηp hηℓ hE12'
    have hsubG : FG (s - δ') n ≤ (PG n).real {ω |
        (Matrix.isHermitian_mul_conjTranspose_self (G n ω)).eigenvalues₀
          ⟨0, by simpa using hp⟩ ≤ E₁d n - ℓ n} := by
      refine measureReal_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq, hp, ↓reduceDIte] at hω ⊢
      have hle := (hinv hn1 hσp (s - δ') _).mp hω
      dsimp only [E₁d, s₂]
      linarith
    have hsubX : (PX n).real {ω |
        (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
          ⟨0, by simpa using hp⟩ ≤ E₁d n + ℓ n} ≤ FX s n := by
      refine measureReal_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq, hp, ↓reduceDIte] at hω ⊢
      refine (hinv hn1 hσp s _).mpr ?_
      dsimp only [E₁d, s₂] at hω
      linarith
    have hrigX : (PX n).real {ω | E₂ n - ℓ n <
        (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
          ⟨0, by simpa using hp⟩} ≤
        (PX n).real {ω | ∃ hp' : 0 < pDim n,
          aU n + (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) / 2 <
            (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
              ⟨0, by simpa using hp'⟩} :=
      measureReal_mono fun ω hω ↦ ⟨hp, by
        simp only [Set.mem_ofPred_eq] at hω; dsimp only [E₂] at hω ⊢; linarith⟩
    have habs := (abs_le.mp (le_refl |∫ ω, bbpECutoff (Matrix.resolventEdgeIntegral (X n ω)
        (E₁d n) (E₂ n) (η n)) ∂(PX n) -
      ∫ ω, bbpECutoff (Matrix.resolventEdgeIntegral (G n ω) (E₁d n) (E₂ n) (η n)) ∂(PG n)|)).1
    have hFGn' : F_lim s - ε / 2 < FG (s - δ') n := hFGn
    linarith [hsG.1, hsX.2]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hup_ev.and hdn_ev)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(hN n hn).2], by linarith [(hN n hn).1]⟩

end CDFSqueezing

end PaperLib.ProbabilityTheory
