/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.Polygamma

import PaperLib.Analysis.SpecialFunctions.GammaMultiplication

/-!
# Gauss Triplication Formula for Gamma and Polygamma

This module proves the Gauss triplication formula for `Real.Gamma` on `(0, ∞)` via the
Bohr–Mollerup characterization `Real.eq_Gamma_of_log_convex`, and derives the corresponding
triplication formulas for `Real.digamma` and `Real.polygamma` of order `m ≥ 1`.

## Main declarations

* `Real.triplicationGamma`, `Real.triplicationGamma_def`, `Real.triplicationGamma_one`,
  `Real.triplicationGamma_add_one`, `Real.triplicationGamma_eq_Gamma`: auxiliary log-convex
  Gamma-triplication kernel and its Bohr–Mollerup identification with `Real.Gamma`.
* `Real.Gamma_mul_Gamma_add_one_third_mul_add_two_thirds_of_pos`: Gauss triplication formula
  `Γ(x) * Γ(x + 1 / 3) * Γ(x + 2 / 3) = 2 * π * 3 ^ (1 / 2 - 3 * x) * Γ(3 * x)` for `0 < x`.
* `Real.digamma_three_mul_of_pos`: Gauss triplication formula for `Real.digamma` on `(0, ∞)`.
* `Real.three_pow_mul_polygamma_three_mul_of_pos`: Gauss triplication formula
  `3 ^ (m + 1) * ψ^(m)(3 * x) = ψ^(m)(x) + ψ^(m)(x + 1 / 3) + ψ^(m)(x + 2 / 3)` for `m ≥ 1`
  and `0 < x`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

/-- Auxiliary Bohr–Mollerup kernel for the Gauss triplication formula:
`triplicationGamma y = 3 ^ (y - 1 / 2) / (2 * π) * Γ(y / 3) * Γ((y + 1) / 3) * Γ((y + 2) / 3)`. -/
noncomputable def triplicationGamma (y : ℝ) : ℝ :=
  (3 : ℝ) ^ (y - 1 / 2) / (2 * Real.pi) *
    Gamma (y / 3) * Gamma ((y + 1) / 3) * Gamma ((y + 2) / 3)

/-- Definitional unfolding of `Real.triplicationGamma`. -/
theorem triplicationGamma_def (y : ℝ) :
    triplicationGamma y =
      (3 : ℝ) ^ (y - 1 / 2) / (2 * Real.pi) *
        Gamma (y / 3) * Gamma ((y + 1) / 3) * Gamma ((y + 2) / 3) :=
  rfl

/-- Normalization at `y = 1`: `Real.triplicationGamma 1 = 1`. -/
theorem triplicationGamma_one : triplicationGamma 1 = 1 := by
  rw [triplicationGamma_def]
  have hpow : (3 : ℝ) ^ ((1 : ℝ) - 1 / 2) = Real.sqrt 3 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [show ((1 : ℝ) + 1) / 3 = 2 / 3 by norm_num, show ((1 : ℝ) + 2) / 3 = 1 by norm_num,
    Gamma_one, mul_one, mul_assoc _ (Gamma (1 / 3)) (Gamma (2 / 3)),
    Gamma_one_third_mul_Gamma_two_thirds, hpow]
  have hsq : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [Real.pi_ne_zero, hsq]

/-- Shift recurrence for `Real.triplicationGamma`: for `y ≠ 0`,
`triplicationGamma (y + 1) = y * triplicationGamma y`. -/
theorem triplicationGamma_add_one {y : ℝ} (hy : y ≠ 0) :
    triplicationGamma (y + 1) = y * triplicationGamma y := by
  rw [triplicationGamma_def, triplicationGamma_def]
  have hpow : (3 : ℝ) ^ (y + 1 - 1 / 2) = (3 : ℝ) ^ (y - 1 / 2) * 3 := by
    rw [show y + 1 - 1 / 2 = (y - 1 / 2) + 1 by ring, Real.rpow_add (by norm_num), Real.rpow_one]
  have hgam : Gamma ((y + 1 + 2) / 3) = (y / 3) * Gamma (y / 3) := by
    rw [show (y + 1 + 2) / 3 = y / 3 + 1 by ring]
    exact Gamma_add_one (div_ne_zero hy (by norm_num))
  rw [hpow, hgam, show (y + 1 + 1) / 3 = (y + 2) / 3 by ring]
  ring

private lemma triplicationGamma_pos {y : ℝ} (hy : 0 < y) : 0 < triplicationGamma y := by
  rw [triplicationGamma_def]
  have h1 : 0 < Gamma (y / 3) := Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Gamma ((y + 1) / 3) := Gamma_pos_of_pos (by positivity)
  have h3 : 0 < Gamma ((y + 2) / 3) := Gamma_pos_of_pos (by positivity)
  positivity

private lemma log_triplicationGamma_eq :
    EqOn (Real.log ∘ triplicationGamma)
      (fun y : ℝ ↦
        Real.log (Gamma (y / 3)) + Real.log (Gamma ((y + 1) / 3)) +
          Real.log (Gamma ((y + 2) / 3)) + y * Real.log 3 -
          Real.log (2 * Real.pi * Real.sqrt 3))
      (Ioi 0) := by
  intro y hy
  have hy' : 0 < y := hy
  have h1 : Gamma (y / 3) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have h2 : Gamma ((y + 1) / 3) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have h3 : Gamma ((y + 2) / 3) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hpow : (3 : ℝ) ^ (y - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hden : 2 * Real.pi ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [Function.comp_apply, triplicationGamma_def,
    Real.log_mul (by positivity) h3, Real.log_mul (by positivity) h2,
    Real.log_mul (by positivity) h1, Real.log_div hpow hden,
    Real.log_rpow (by norm_num), Real.log_mul hden hsq,
    show Real.log (Real.sqrt 3) = 1 / 2 * Real.log 3 by
      rw [Real.log_sqrt (by norm_num)]; ring]
  ring

private lemma convexOn_log_Gamma_add_div_three {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun y : ℝ ↦ Real.log (Gamma ((y + c) / 3))) := by
  refine convexOn_iff_forall_pos.mpr ⟨convex_Ioi _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hconv := convexOn_log_Gamma.2 (mem_Ioi.mpr (by positivity : 0 < (x + c) / 3))
    (mem_Ioi.mpr (by positivity : 0 < (y + c) / 3)) ha.le hb.le hab
  simp only [smul_eq_mul, Function.comp_apply] at hconv ⊢
  rw [show (a * x + b * y + c) / 3 = a * ((x + c) / 3) + b * ((y + c) / 3) by
    calc (a * x + b * y + c) / 3 = (a * x + b * y + (a + b) * c) / 3 := by rw [hab, one_mul]
      _ = a * ((x + c) / 3) + b * ((y + c) / 3) := by ring]
  exact hconv

private lemma triplicationGamma_log_convex_Ioi :
    ConvexOn ℝ (Ioi (0 : ℝ)) (Real.log ∘ triplicationGamma) := by
  have h0 : ConvexOn ℝ (Ioi (0 : ℝ)) (fun y : ℝ ↦ Real.log (Gamma (y / 3))) := by
    simpa only [add_zero] using convexOn_log_Gamma_add_div_three le_rfl
  have h1 := convexOn_log_Gamma_add_div_three (c := 1) zero_le_one
  have h2 := convexOn_log_Gamma_add_div_three (c := 2) (by norm_num)
  have hlin : ConvexOn ℝ (Ioi (0 : ℝ)) (fun y : ℝ ↦ y * Real.log 3) := by
    refine convexOn_iff_forall_pos.mpr ⟨convex_Ioi _, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith
  have hconst : ConvexOn ℝ (Ioi (0 : ℝ)) (fun _ : ℝ ↦ -Real.log (2 * Real.pi * Real.sqrt 3)) :=
    convexOn_const _ (convex_Ioi _)
  have hsum := (((h0.add h1).add h2).add hlin).add hconst
  refine hsum.congr fun y hy ↦ ?_
  dsimp only [Pi.add_apply]
  rw [log_triplicationGamma_eq hy]
  ring

/-- Bohr–Mollerup identification: `Real.triplicationGamma y = Real.Gamma y` for all `y > 0`. -/
theorem triplicationGamma_eq_Gamma {y : ℝ} (hy : 0 < y) :
    triplicationGamma y = Gamma y :=
  Real.eq_Gamma_of_log_convex triplicationGamma_log_convex_Ioi
    (fun hy' ↦ triplicationGamma_add_one hy'.ne') (fun hy' ↦ triplicationGamma_pos hy')
    triplicationGamma_one hy

/-- **Gauss triplication formula for `Real.Gamma`** on `(0, ∞)`:
`Γ(x) * Γ(x + 1 / 3) * Γ(x + 2 / 3) = 2 * π * 3 ^ (1 / 2 - 3 * x) * Γ(3 * x)`. -/
theorem Gamma_mul_Gamma_add_one_third_mul_add_two_thirds_of_pos {x : ℝ} (hx : 0 < x) :
    Gamma x * Gamma (x + 1 / 3) * Gamma (x + 2 / 3) =
      2 * Real.pi * (3 : ℝ) ^ (1 / 2 - 3 * x) * Gamma (3 * x) := by
  have htri := triplicationGamma_eq_Gamma (by positivity : 0 < 3 * x)
  rw [triplicationGamma_def, show 3 * x / 3 = x by ring,
    show (3 * x + 1) / 3 = x + 1 / 3 by ring,
    show (3 * x + 2) / 3 = x + 2 / 3 by ring] at htri
  have h3pow : (3 : ℝ) ^ (3 * x - 1 / 2) * (3 : ℝ) ^ (1 / 2 - 3 * x) = 1 := by
    rw [← Real.rpow_add (by norm_num), show (3 * x - 1 / 2) + (1 / 2 - 3 * x) = 0 by ring,
      Real.rpow_zero]
  have hmul := congrArg (· * (2 * Real.pi * (3 : ℝ) ^ (1 / 2 - 3 * x))) htri
  calc Gamma x * Gamma (x + 1 / 3) * Gamma (x + 2 / 3)
      = ((3 : ℝ) ^ (3 * x - 1 / 2) * (3 : ℝ) ^ (1 / 2 - 3 * x)) *
          (Gamma x * Gamma (x + 1 / 3) * Gamma (x + 2 / 3)) := by rw [h3pow, one_mul]
    _ = ((3 : ℝ) ^ (3 * x - 1 / 2) / (2 * Real.pi) *
          Gamma x * Gamma (x + 1 / 3) * Gamma (x + 2 / 3)) *
          (2 * Real.pi * (3 : ℝ) ^ (1 / 2 - 3 * x)) := by
        field_simp [Real.pi_ne_zero]
    _ = Gamma (3 * x) * (2 * Real.pi * (3 : ℝ) ^ (1 / 2 - 3 * x)) := hmul
    _ = 2 * Real.pi * (3 : ℝ) ^ (1 / 2 - 3 * x) * Gamma (3 * x) := by ring

private lemma nonpole_of_pos {y : ℝ} (hy : 0 < y) (k : ℕ) : y ≠ -(k : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma hasDerivAt_log_Gamma_add_const {x c : ℝ} (hxc : 0 < x + c) :
    HasDerivAt (fun t : ℝ ↦ Real.log (Gamma (t + c))) (digamma (x + c)) x := by
  simpa [Function.comp_def] using
    (hasDerivAt_log_Gamma (nonpole_of_pos hxc)).comp x ((hasDerivAt_id x).add_const c)

/-- **Gauss triplication formula for `Real.digamma`** on `(0, ∞)`:
`3 * ψ(3 * x) = ψ(x) + ψ(x + 1 / 3) + ψ(x + 2 / 3) + 3 * log 3`. -/
theorem digamma_three_mul_of_pos {x : ℝ} (hx : 0 < x) :
    3 * digamma (3 * x) =
      digamma x + digamma (x + 1 / 3) + digamma (x + 2 / 3) + 3 * Real.log 3 := by
  let L : ℝ → ℝ := fun t ↦
    Real.log (Gamma t) + Real.log (Gamma (t + 1 / 3)) + Real.log (Gamma (t + 2 / 3))
  let R : ℝ → ℝ := fun t ↦
    Real.log (2 * Real.pi) + (1 / 2 - 3 * t) * Real.log 3 + Real.log (Gamma (3 * t))
  have hev : L =ᶠ[𝓝 x] R := by
    filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
    have htri := congrArg Real.log (Gamma_mul_Gamma_add_one_third_mul_add_two_thirds_of_pos ht)
    have h1 : Gamma t ≠ 0 := (Gamma_pos_of_pos ht).ne'
    have h2 : Gamma (t + 1 / 3) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
    have h3 : Gamma (t + 2 / 3) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
    have h3t : Gamma (3 * t) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
    have hpow : (3 : ℝ) ^ (1 / 2 - 3 * t) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    dsimp only [L, R]
    rw [Real.log_mul (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2,
      Real.log_mul (mul_ne_zero h2pi hpow) h3t, Real.log_mul h2pi hpow,
      Real.log_rpow (by norm_num)] at htri
    exact htri
  have hdL : HasDerivAt L (digamma x + digamma (x + 1 / 3) + digamma (x + 2 / 3)) x := by
    have h0 := hasDerivAt_log_Gamma (nonpole_of_pos hx)
    have h1 := hasDerivAt_log_Gamma_add_const (c := 1 / 3) (by positivity)
    have h2 := hasDerivAt_log_Gamma_add_const (c := 2 / 3) (by positivity)
    exact (h0.add h1).add h2
  have hdR : HasDerivAt R (-3 * Real.log 3 + 3 * digamma (3 * x)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.log (2 * Real.pi) + (1 / 2 - 3 * t) * Real.log 3)
        (-3 * Real.log 3) x := by
      have hd := ((hasDerivAt_id x).const_mul (3 : ℝ)).const_sub (1 / 2 : ℝ)
      exact ((hd.mul_const (Real.log 3)).const_add (Real.log (2 * Real.pi))).congr_deriv (by ring)
    have hgam : HasDerivAt (fun t : ℝ ↦ Real.log (Gamma (3 * t))) (3 * digamma (3 * x)) x := by
      have hg := (hasDerivAt_log_Gamma (nonpole_of_pos (by positivity : 0 < 3 * x))).comp x
        ((hasDerivAt_id x).const_mul 3)
      simpa [Function.comp_def, mul_comm] using hg
    exact hlin.add hgam
  have heq := (hdL.congr_of_eventuallyEq hev.symm).unique hdR
  linarith

private lemma hasDerivAt_polygamma_of_pos (m : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (polygamma m) (polygamma (m + 1) y) y := by
  have hx : ∀ k : ℕ, y + k ≠ 0 := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact (differentiableAt_polygamma m hx).hasDerivAt.congr_deriv (polygamma_succ m y).symm

/-- **Gauss triplication formula for `Real.polygamma`** (`m ≥ 1`, `x > 0`):
`3 ^ (m + 1) * ψ^(m)(3 * x) = ψ^(m)(x) + ψ^(m)(x + 1 / 3) + ψ^(m)(x + 2 / 3)`. -/
theorem three_pow_mul_polygamma_three_mul_of_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    (3 : ℝ) ^ (m + 1) * polygamma m (3 * x) =
      polygamma m x + polygamma m (x + 1 / 3) + polygamma m (x + 2 / 3) := by
  induction m, hm using Nat.le_induction generalizing x with
  | base =>
    have hev : (fun t : ℝ ↦ 3 * polygamma 0 (3 * t)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ polygamma 0 t + polygamma 0 (t + 1 / 3) + polygamma 0 (t + 2 / 3) +
          3 * Real.log 3 := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      simpa only [polygamma_zero] using digamma_three_mul_of_pos ht
    have hdL : HasDerivAt (fun t : ℝ ↦ 3 * polygamma 0 (3 * t))
        ((3 : ℝ) ^ (1 + 1) * polygamma 1 (3 * x)) x := by
      have h0 := (hasDerivAt_polygamma_of_pos 0 (by positivity : 0 < 3 * x)).comp x
        ((hasDerivAt_id x).const_mul 3)
      exact (h0.const_mul 3).congr_deriv (by ring)
    have hdR : HasDerivAt (fun t : ℝ ↦
        polygamma 0 t + polygamma 0 (t + 1 / 3) + polygamma 0 (t + 2 / 3) + 3 * Real.log 3)
        (polygamma 1 x + polygamma 1 (x + 1 / 3) + polygamma 1 (x + 2 / 3)) x := by
      have h0 := hasDerivAt_polygamma_of_pos 0 hx
      have h1 := (hasDerivAt_polygamma_of_pos 0 (by positivity : 0 < x + 1 / 3)).comp x
        ((hasDerivAt_id x).add_const (1 / 3))
      have h2 := (hasDerivAt_polygamma_of_pos 0 (by positivity : 0 < x + 2 / 3)).comp x
        ((hasDerivAt_id x).add_const (2 / 3))
      exact (((h0.add (h1.congr_deriv (by simp))).add (h2.congr_deriv (by simp))).add_const
        (3 * Real.log 3))
    exact (hdL.congr_of_eventuallyEq hev.symm).unique hdR
  | succ m hm ih =>
    have hev : (fun t : ℝ ↦ (3 : ℝ) ^ (m + 1) * polygamma m (3 * t)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ polygamma m t + polygamma m (t + 1 / 3) + polygamma m (t + 2 / 3) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht using ih ht
    have hdL : HasDerivAt (fun t : ℝ ↦ (3 : ℝ) ^ (m + 1) * polygamma m (3 * t))
        ((3 : ℝ) ^ (m + 1 + 1) * polygamma (m + 1) (3 * x)) x := by
      have h0 := (hasDerivAt_polygamma_of_pos m (by positivity : 0 < 3 * x)).comp x
        ((hasDerivAt_id x).const_mul 3)
      exact (h0.const_mul ((3 : ℝ) ^ (m + 1))).congr_deriv (by rw [pow_succ]; ring)
    have hdR : HasDerivAt (fun t : ℝ ↦
        polygamma m t + polygamma m (t + 1 / 3) + polygamma m (t + 2 / 3))
        (polygamma (m + 1) x + polygamma (m + 1) (x + 1 / 3) +
          polygamma (m + 1) (x + 2 / 3)) x := by
      have h0 := hasDerivAt_polygamma_of_pos m hx
      have h1 := (hasDerivAt_polygamma_of_pos m (by positivity : 0 < x + 1 / 3)).comp x
        ((hasDerivAt_id x).add_const (1 / 3))
      have h2 := (hasDerivAt_polygamma_of_pos m (by positivity : 0 < x + 2 / 3)).comp x
        ((hasDerivAt_id x).add_const (2 / 3))
      exact (h0.add (h1.congr_deriv (by simp))).add (h2.congr_deriv (by simp))
    exact (hdL.congr_of_eventuallyEq hev.symm).unique hdR

end Real
