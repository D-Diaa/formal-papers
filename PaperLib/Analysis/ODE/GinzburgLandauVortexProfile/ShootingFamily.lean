/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.ODE.GlobalLipschitzODE
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Basic.Real.Basic

/-!
# Local Power Series and Clamped Shooting Family for Ginzburg--Landau Vortex Profiles

This module defines solutions and global profiles of the radial degree-one Ginzburg--Landau
vortex ODE
$$u''(r) + \frac{1}{r} u'(r) - \frac{1}{r^2} u(r) + \bigl(1 - u(r)^2\bigr) u(r) = 0,$$
constructs the even-variable local power series $g_a(s) = \sum_{n=0}^\infty c_n(a) s^n$,
establishes coefficient bounds, analyticity on $(-1/25, 1/25)$, and local ODE satisfaction
for $\rho_{\mathrm{loc}, a}(r) = r g_a(r^2)$, and glues it smoothly at $r_0 = 1/10$ with the
globally Lipschitz clamped forward Picard--Lindelöf flow to form the odd `C¹(ℝ) ∩ C²((0, +∞))`
shooting family `PaperLib.ODE.glShootingProfile`.

## Main definitions

* `PaperLib.ODE.IsGinzburgLandauVortexODE`, `PaperLib.ODE.IsGinzburgLandauVortexProfile`:
  solution and global profile predicates.
* `PaperLib.ODE.glSeriesCoeff`, `PaperLib.ODE.glSeries`, `PaperLib.ODE.glLocalProfile`:
  Frobenius local power series and odd local profile.
* `PaperLib.ODE.glMatchRadius`, `PaperLib.ODE.glClampCubic`, `PaperLib.ODE.glClampedRadius`,
  `PaperLib.ODE.glClampedField`, `PaperLib.ODE.glInitPair`, `PaperLib.ODE.glForwardPair`,
  `PaperLib.ODE.glShootingProfile`: clamped forward system and odd shooting family.

## Main results

* `PaperLib.ODE.abs_glSeriesCoeff_le`, `PaperLib.ODE.abs_glSeriesCoeff_sub_le`:
  coefficient growth and Lipschitz estimates for `a, b ∈ [-5, 5]`.
* `PaperLib.ODE.contDiffOn_glSeries`, `PaperLib.ODE.glSeries_ode`,
  `PaperLib.ODE.exists_glSeries_lipschitz`, `PaperLib.ODE.glSeries_match_bound`:
  analyticity, even-variable ODE, and uniform Lipschitz dependence.
* `PaperLib.ODE.contDiffOn_glLocalProfile`, `PaperLib.ODE.isGinzburgLandauVortexODE_glLocalProfile`:
  smoothness and local ODE verification on `(-1/5, 1/5)`.
* `PaperLib.ODE.lipschitzWith_glClampedField`, `PaperLib.ODE.existsUnique_glForwardPair`,
  `PaperLib.ODE.contDiff_one_glShootingProfile`, `PaperLib.ODE.contDiffOn_two_glShootingProfile`,
  `PaperLib.ODE.glShootingProfile_clamped_ode`,
  `PaperLib.ODE.isGinzburgLandauVortexODE_glShootingProfile_of_abs_le_two`,
  `PaperLib.ODE.exists_glShootingProfile_lipschitz`: global forward flow, gluing, and Grönwall
  continuous dependence on `a ∈ [0, 5]`.

## References

* R.-M. Hervé and M. Hervé, *Étude qualitative des solutions réelles d'une équation différentielle
  liée à l'équation de Ginzburg-Landau*, Ann. Inst. H. Poincaré Anal. Non Linéaire **11** (1994),
  427–440.
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics **140**, American Mathematical Society, 2012.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace PaperLib.ODE

open Filter Metric Set Topology
open scoped ContDiff NNReal ENNReal

section Definitions

/-- A function `u : ℝ → ℝ` solves the radial degree-one Ginzburg--Landau ODE on `I` if at every
`r ∈ I` with `r ≠ 0`, `u` is twice differentiable and satisfies
`u''(r) + (1 / r) * u'(r) - (1 / r^2) * u(r) + (1 - u(r)^2) * u(r) = 0`. -/
def IsGinzburgLandauVortexODE (u : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ r ∈ I, r ≠ 0 ∧ DifferentiableAt ℝ u r ∧ DifferentiableAt ℝ (deriv u) r ∧
    deriv (deriv u) r + (1 / r) * deriv u r - (1 / r ^ 2) * u r + (1 - u r ^ 2) * u r = 0

lemma isGinzburgLandauVortexODE_iff (u : ℝ → ℝ) (I : Set ℝ) :
    IsGinzburgLandauVortexODE u I ↔
      ∀ r ∈ I, r ≠ 0 ∧ DifferentiableAt ℝ u r ∧ DifferentiableAt ℝ (deriv u) r ∧
        deriv (deriv u) r + (1 / r) * deriv u r - (1 / r ^ 2) * u r +
          (1 - u r ^ 2) * u r = 0 :=
  Iff.rfl

/-- Restriction of a radial degree-one Ginzburg--Landau ODE solution to a subset. -/
lemma IsGinzburgLandauVortexODE.mono {u : ℝ → ℝ} {I J : Set ℝ}
    (hu : IsGinzburgLandauVortexODE u J) (hIJ : I ⊆ J) :
    IsGinzburgLandauVortexODE u I :=
  fun r hr ↦ hu r (hIJ hr)

/-- A function `u : ℝ → ℝ` is a radial degree-one Ginzburg--Landau vortex profile if it is
continuous on `[0, +∞)`, vanishes at `0`, solves the radial degree-one Ginzburg--Landau ODE on
`(0, +∞)`, and tends to `1` as `r → +∞`. -/
def IsGinzburgLandauVortexProfile (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Ici 0) ∧ u 0 = 0 ∧ IsGinzburgLandauVortexODE u (Ioi 0) ∧
    Tendsto u atTop (𝓝 1)

lemma isGinzburgLandauVortexProfile_iff (u : ℝ → ℝ) :
    IsGinzburgLandauVortexProfile u ↔
      ContinuousOn u (Ici 0) ∧ u 0 = 0 ∧ IsGinzburgLandauVortexODE u (Ioi 0) ∧
        Tendsto u atTop (𝓝 1) :=
  Iff.rfl

private noncomputable def glSeriesCoeffStep (a : ℝ) (n : ℕ) (f : ∀ m, m < n → ℝ) : ℝ :=
  match n with
  | 0 => a
  | 1 => -a / 8
  | m + 2 =>
    let trp := ∑ p ∈ Finset.antidiagonal m,
      if hp : p.1 < m + 2 ∧ p.2 < m + 2 then
        (∑ q ∈ Finset.antidiagonal p.1,
          if hq : q.1 < m + 2 ∧ q.2 < m + 2 then f q.1 hq.1 * f q.2 hq.2 else 0) *
          f p.2 hp.2
      else 0
    (-f (m + 1) (Nat.lt_succ_self (m + 1)) + trp) / (4 * ((m + 2 : ℝ) * (m + 3 : ℝ)))

/-- Recursive power-series coefficients `cₙ(a)` of the even-variable function
`gₐ(s) = ∑' n, cₙ(a) * s^n`. -/
noncomputable def glSeriesCoeff (a : ℝ) : ℕ → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf (glSeriesCoeffStep a)

/-- Base coefficient `c₀(a) = a`. -/
@[simp]
theorem glSeriesCoeff_zero (a : ℝ) : glSeriesCoeff a 0 = a := by
  rw [glSeriesCoeff, WellFounded.fix_eq]; rfl

/-- First coefficient `c₁(a) = -a / 8`. -/
@[simp]
theorem glSeriesCoeff_one (a : ℝ) : glSeriesCoeff a 1 = -a / 8 := by
  rw [glSeriesCoeff, WellFounded.fix_eq]; rfl

private noncomputable def glTripleSum (f g h : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ Finset.antidiagonal m, (∑ q ∈ Finset.antidiagonal p.1, f q.1 * g q.2) * h p.2

private noncomputable def glCoeffSq (a : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.antidiagonal n, glSeriesCoeff a p.1 * glSeriesCoeff a p.2

private noncomputable def glCoeffCube (a : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ Finset.antidiagonal m, glCoeffSq a p.1 * glSeriesCoeff a p.2

/-- Higher-order recurrence for `c_{m+2}(a)` (`m ≥ 0`, corresponding to `n = m + 1 ≥ 1`). -/
theorem glSeriesCoeff_succ_succ (a : ℝ) (m : ℕ) :
    glSeriesCoeff a (m + 2) =
      (-glSeriesCoeff a (m + 1) +
        ∑ p ∈ Finset.antidiagonal m,
          (∑ q ∈ Finset.antidiagonal p.1, glSeriesCoeff a q.1 * glSeriesCoeff a q.2) *
            glSeriesCoeff a p.2) /
        (4 * ((m + 2 : ℝ) * (m + 3 : ℝ))) := by
  rw [glSeriesCoeff, WellFounded.fix_eq]
  change (-glSeriesCoeff a (m + 1) +
    ∑ p ∈ Finset.antidiagonal m,
      if _ : p.1 < m + 2 ∧ p.2 < m + 2 then
        (∑ q ∈ Finset.antidiagonal p.1,
          if _ : q.1 < m + 2 ∧ q.2 < m + 2 then
            glSeriesCoeff a q.1 * glSeriesCoeff a q.2
          else 0) * glSeriesCoeff a p.2
      else 0) / (4 * ((m + 2 : ℝ) * (m + 3 : ℝ))) = _
  congr 2; refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  split_ifs with h
  · congr 1; refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_antidiagonal] at hq
    split_ifs with hq' <;> [rfl; exact absurd (by omega) hq']
  · exact absurd (by omega) h

/-- Even-variable local power series `gₐ(s) = ∑' n, cₙ(a) * s^n`. -/
noncomputable def glSeries (a s : ℝ) : ℝ :=
  ∑' n : ℕ, glSeriesCoeff a n * s ^ n

/-- Defining series expansion of `glSeries`. -/
theorem glSeries_eq (a s : ℝ) : glSeries a s = ∑' n : ℕ, glSeriesCoeff a n * s ^ n := by rfl

/-- Local odd profile `ρ_{loc,a}(r) = r * gₐ(r^2)`. -/
noncomputable def glLocalProfile (a r : ℝ) : ℝ :=
  r * glSeries a (r ^ 2)

/-- Defining formula of `glLocalProfile`. -/
theorem glLocalProfile_eq (a r : ℝ) : glLocalProfile a r = r * glSeries a (r ^ 2) := by rfl

/-- Odd symmetry of `glLocalProfile`. -/
@[simp]
theorem glLocalProfile_neg (a r : ℝ) : glLocalProfile a (-r) = -glLocalProfile a r := by
  simp only [glLocalProfile, neg_sq, neg_mul]

/-- Value of `glLocalProfile` at `0`. -/
@[simp]
theorem glLocalProfile_zero (a : ℝ) : glLocalProfile a 0 = 0 := by
  simp only [glLocalProfile, zero_mul]

end Definitions

section CoefficientBounds

private lemma sum_inv_sq_le_two (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have h : ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℝ) ^ 2)⁻¹ ≤ 2 - ((m + 1 : ℝ))⁻¹ := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]; push_cast at ih ⊢
      have hdiff : ((m + 1 : ℝ))⁻¹ - ((m + 2 : ℝ))⁻¹ = ((m + 1 : ℝ) * (m + 2 : ℝ))⁻¹ := by
        field_simp; ring
      have hstep : ((m + 2 : ℝ) ^ 2)⁻¹ ≤ ((m + 1 : ℝ))⁻¹ - ((m + 2 : ℝ))⁻¹ :=
        hdiff ▸ inv_anti₀ (by positivity) (by nlinarith)
      rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]; linarith
  linarith [show (0 : ℝ) ≤ ((m + 1 : ℝ))⁻¹ by positivity]

private lemma sum_antidiagonal_inv_sq_le (m : ℕ) :
    ∑ p ∈ Finset.antidiagonal m,
      ((p.1 + 1 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹ ≤ 16 / ((m + 2 : ℝ) ^ 2) := by
  have inv_half : ∀ a b : ℕ, m + 2 ≤ 2 * (a + 1) →
      ((a + 1 : ℝ) ^ 2)⁻¹ * ((b + 1 : ℝ) ^ 2)⁻¹ ≤
        4 * ((m + 2 : ℝ) ^ 2)⁻¹ * ((b + 1 : ℝ) ^ 2)⁻¹ := fun a b hle ↦ by
    have hr : (m + 2 : ℝ) ≤ 2 * (a + 1 : ℝ) := by exact_mod_cast hle
    have hinv : ((a + 1 : ℝ) ^ 2)⁻¹ ≤ 4 * ((m + 2 : ℝ) ^ 2)⁻¹ := by
      rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact mul_le_mul_of_nonneg_right hinv (by positivity)
  have hpt : ∀ p ∈ Finset.antidiagonal m,
      ((p.1 + 1 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹ ≤
        4 * ((m + 2 : ℝ) ^ 2)⁻¹ * (((p.2 + 1 : ℝ) ^ 2)⁻¹ + ((p.1 + 1 : ℝ) ^ 2)⁻¹) := by
    intro p hp; rw [Finset.mem_antidiagonal] at hp
    have hM : (0 : ℝ) ≤ 4 * ((m + 2 : ℝ) ^ 2)⁻¹ := by positivity
    rcases le_or_gt (m + 2) (2 * (p.1 + 1)) with h1 | h1
    · linarith [inv_half p.1 p.2 h1,
        mul_nonneg hM (by positivity : (0 : ℝ) ≤ ((p.1 + 1 : ℝ) ^ 2)⁻¹)]
    · rw [mul_comm (((p.1 + 1 : ℝ) ^ 2)⁻¹)]
      linarith [inv_half p.2 p.1 (by omega),
        mul_nonneg hM (by positivity : (0 : ℝ) ≤ ((p.2 + 1 : ℝ) ^ 2)⁻¹)]
  have hsum1 : (∑ p ∈ Finset.antidiagonal m, ((p.1 + 1 : ℝ) ^ 2)⁻¹) =
      ∑ i ∈ Finset.range (m + 1), ((i + 1 : ℝ) ^ 2)⁻¹ :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ ↦ ((i + 1 : ℝ) ^ 2)⁻¹) m
  have hsum2 : (∑ p ∈ Finset.antidiagonal m, ((p.2 + 1 : ℝ) ^ 2)⁻¹) =
      ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℝ) ^ 2)⁻¹ := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun _ j ↦ ((j + 1 : ℝ) ^ 2)⁻¹) m,
      ← Finset.sum_range_reflect (fun j ↦ ((j + 1 : ℝ) ^ 2)⁻¹) (m + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; rw [show m - i = m + 1 - 1 - i by omega]
  calc _ ≤ ∑ p ∈ Finset.antidiagonal m,
          4 * ((m + 2 : ℝ) ^ 2)⁻¹ * (((p.2 + 1 : ℝ) ^ 2)⁻¹ + ((p.1 + 1 : ℝ) ^ 2)⁻¹) :=
        Finset.sum_le_sum hpt
    _ = 4 * ((m + 2 : ℝ) ^ 2)⁻¹ *
          ((∑ p ∈ Finset.antidiagonal m, ((p.2 + 1 : ℝ) ^ 2)⁻¹) +
           (∑ p ∈ Finset.antidiagonal m, ((p.1 + 1 : ℝ) ^ 2)⁻¹)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 4 * ((m + 2 : ℝ) ^ 2)⁻¹ * (2 + 2) := by
        rw [hsum1, hsum2]; have := sum_inv_sq_le_two m; gcongr
    _ = 16 / ((m + 2 : ℝ) ^ 2) := by ring

private lemma sum_triple_antidiagonal_inv_sq_le (m : ℕ) :
    ∑ p ∈ Finset.antidiagonal m,
      (∑ q ∈ Finset.antidiagonal p.1,
        ((q.1 + 1 : ℝ) ^ 2)⁻¹ * ((q.2 + 1 : ℝ) ^ 2)⁻¹) * ((p.2 + 1 : ℝ) ^ 2)⁻¹ ≤
      256 / ((m + 2 : ℝ) ^ 2) := by
  calc _ ≤ ∑ p ∈ Finset.antidiagonal m,
          16 * (((p.1 + 1 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hinv : ((p.1 + 2 : ℝ) ^ 2)⁻¹ ≤ ((p.1 + 1 : ℝ) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (by nlinarith [(Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1)])
        have h1 : (∑ q ∈ Finset.antidiagonal p.1,
            ((q.1 + 1 : ℝ) ^ 2)⁻¹ * ((q.2 + 1 : ℝ) ^ 2)⁻¹) ≤ 16 * ((p.1 + 1 : ℝ) ^ 2)⁻¹ :=
          (sum_antidiagonal_inv_sq_le p.1).trans (by rw [div_eq_mul_inv]; gcongr)
        exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
    _ = 16 * ∑ p ∈ Finset.antidiagonal m, ((p.1 + 1 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 16 * (16 / ((m + 2 : ℝ) ^ 2)) := by gcongr; exact sum_antidiagonal_inv_sq_le m
    _ = 256 / ((m + 2 : ℝ) ^ 2) := by ring

private lemma abs_glTripleSum_le {f g h : ℕ → ℝ} {Cf Cg Ch R : ℝ}
    (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg) (hCh : 0 ≤ Ch) (hR : 0 ≤ R) {m : ℕ}
    (hf : ∀ k ≤ m, |f k| ≤ Cf * R ^ k / ((k + 1 : ℝ) ^ 2))
    (hg : ∀ k ≤ m, |g k| ≤ Cg * R ^ k / ((k + 1 : ℝ) ^ 2))
    (hh : ∀ k ≤ m, |h k| ≤ Ch * R ^ k / ((k + 1 : ℝ) ^ 2)) :
    |glTripleSum f g h m| ≤ Cf * Cg * Ch * R ^ m * (256 / ((m + 2 : ℝ) ^ 2)) := by
  calc |glTripleSum f g h m|
      ≤ ∑ p ∈ Finset.antidiagonal m,
          (∑ q ∈ Finset.antidiagonal p.1, |f q.1| * |g q.2|) * |h p.2| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun q _ ↦ abs_mul _ _)) (abs_nonneg _)
    _ ≤ ∑ p ∈ Finset.antidiagonal m,
          (∑ q ∈ Finset.antidiagonal p.1,
            (Cf * R ^ q.1 / ((q.1 + 1 : ℝ) ^ 2)) * (Cg * R ^ q.2 / ((q.2 + 1 : ℝ) ^ 2))) *
            (Ch * R ^ p.2 / ((p.2 + 1 : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
        refine mul_le_mul (Finset.sum_le_sum fun q hq ↦ ?_) (hh p.2 (by omega))
          (abs_nonneg _) (by positivity)
        rw [Finset.mem_antidiagonal] at hq
        exact mul_le_mul (hf q.1 (by omega)) (hg q.2 (by omega)) (abs_nonneg _) (by positivity)
    _ = Cf * Cg * Ch * R ^ m * ∑ p ∈ Finset.antidiagonal m,
          (∑ q ∈ Finset.antidiagonal p.1,
            ((q.1 + 1 : ℝ) ^ 2)⁻¹ * ((q.2 + 1 : ℝ) ^ 2)⁻¹) * ((p.2 + 1 : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        rw [Finset.sum_mul, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq ↦ ?_; rw [Finset.mem_antidiagonal] at hq
        have hpow : R ^ q.1 * R ^ q.2 * R ^ p.2 = R ^ m := by rw [← pow_add, ← pow_add, hq, hp]
        simp only [div_eq_mul_inv]
        linear_combination (Cf * Cg * Ch * ((q.1 + 1 : ℝ) ^ 2)⁻¹ * ((q.2 + 1 : ℝ) ^ 2)⁻¹ *
          ((p.2 + 1 : ℝ) ^ 2)⁻¹) * hpow
    _ ≤ Cf * Cg * Ch * R ^ m * (256 / ((m + 2 : ℝ) ^ 2)) := by
        gcongr; exact sum_triple_antidiagonal_inv_sq_le m

private lemma step_ratio_le (m : ℕ) : ((m + 3 : ℝ)) / (4 * (m + 2 : ℝ) ^ 3) ≤ 3 / 32 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm3 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Coefficient growth bound for `a ∈ [-5, 5]`. -/
theorem abs_glSeriesCoeff_le {a : ℝ} (ha : |a| ≤ 5) (n : ℕ) :
    |glSeriesCoeff a n| ≤ |a| * (25 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp only [zero_add, glSeriesCoeff_one, abs_div, abs_neg,
        show |(8 : ℝ)| = 8 by norm_num, pow_one, Nat.cast_one]
      nlinarith [abs_nonneg a]
    · rw [glSeriesCoeff_succ_succ]
      have hm_le : ∀ k ≤ m, |glSeriesCoeff a k| ≤ |a| * (25 : ℝ) ^ k / ((k + 1 : ℝ) ^ 2) :=
        fun k hk ↦ ih k (by omega)
      have hc1 : |glSeriesCoeff a (m + 1)| ≤ |a| * (25 : ℝ) ^ (m + 1) / ((m + 2 : ℝ) ^ 2) := by
        rw [show (m + 2 : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
        exact ih (m + 1) (by omega)
      have ha3 : |a| ^ 3 ≤ 25 * |a| := by
        have h2 : |a| ^ 2 ≤ 25 := by nlinarith [abs_nonneg a, ha]
        calc |a| ^ 3 = |a| * |a| ^ 2 := by ring
          _ ≤ |a| * 25 := mul_le_mul_of_nonneg_left h2 (abs_nonneg a)
          _ = 25 * |a| := by ring
      have htrp : |glTripleSum (glSeriesCoeff a) (glSeriesCoeff a) (glSeriesCoeff a) m| ≤
          (25 * |a|) * (25 : ℝ) ^ m * (256 / ((m + 2 : ℝ) ^ 2)) := by
        have h0 := abs_glTripleSum_le (abs_nonneg a) (abs_nonneg a) (abs_nonneg a) (by norm_num)
          hm_le hm_le hm_le
        rw [show |a| * |a| * |a| = |a| ^ 3 by ring] at h0; exact h0.trans (by gcongr)
      have hnum : |-glSeriesCoeff a (m + 1) +
          glTripleSum (glSeriesCoeff a) (glSeriesCoeff a) (glSeriesCoeff a) m| ≤
          |a| * (25 : ℝ) ^ m / ((m + 2 : ℝ) ^ 2) * 6425 := calc
        _ ≤ |-glSeriesCoeff a (m + 1)| +
            |glTripleSum (glSeriesCoeff a) (glSeriesCoeff a) (glSeriesCoeff a) m| := abs_add_le _ _
        _ ≤ |a| * (25 : ℝ) ^ (m + 1) / ((m + 2 : ℝ) ^ 2) +
            (25 * |a|) * (25 : ℝ) ^ m * (256 / ((m + 2 : ℝ) ^ 2)) := by rw [abs_neg]; gcongr
        _ = |a| * (25 : ℝ) ^ m / ((m + 2 : ℝ) ^ 2) * 6425 := by rw [pow_succ]; ring
      have hden_pos : (0 : ℝ) < 4 * ((m + 2 : ℝ) * (m + 3 : ℝ)) := by positivity
      change |(-glSeriesCoeff a (m + 1) +
        glTripleSum (glSeriesCoeff a) (glSeriesCoeff a) (glSeriesCoeff a) m) /
        (4 * ((m + 2 : ℝ) * (m + 3 : ℝ)))| ≤ _
      rw [abs_div, abs_of_pos hden_pos, show ((m + 2 : ℕ) : ℝ) + 1 = (m + 3 : ℝ) by push_cast; ring]
      have hstep := step_ratio_le m
      calc _ ≤ (|a| * (25 : ℝ) ^ m / ((m + 2 : ℝ) ^ 2) * 6425) /
              (4 * ((m + 2 : ℝ) * (m + 3 : ℝ))) := div_le_div_of_nonneg_right hnum hden_pos.le
        _ = |a| * (25 : ℝ) ^ m * ((m + 3 : ℝ) / (4 * (m + 2 : ℝ) ^ 3)) * 6425 /
              ((m + 3 : ℝ) ^ 2) := by
            field_simp [(by positivity : (m + 2 : ℝ) ≠ 0), (by positivity : (m + 3 : ℝ) ≠ 0)]
        _ ≤ |a| * (25 : ℝ) ^ m * (3 / 32) * 6425 / ((m + 3 : ℝ) ^ 2) := by gcongr
        _ ≤ |a| * (25 : ℝ) ^ (m + 2) / ((m + 3 : ℝ) ^ 2) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            rw [pow_add]; nlinarith [abs_nonneg a, (by positivity : (0 : ℝ) ≤ (25 : ℝ) ^ m)]

/-- Lipschitz difference bound for coefficients with `a, b ∈ [-5, 5]`. -/
theorem abs_glSeriesCoeff_sub_le {a b : ℝ} (ha : |a| ≤ 5) (hb : |b| ≤ 5) (n : ℕ) :
    |glSeriesCoeff a n - glSeriesCoeff b n| ≤ |a - b| * (50 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp only [zero_add, glSeriesCoeff_one, pow_one, Nat.cast_one]
      rw [show -a / 8 - -b / 8 = -(a - b) / 8 by ring, abs_div, abs_neg,
        show |(8 : ℝ)| = 8 by norm_num]; nlinarith [abs_nonneg (a - b)]
    · rw [glSeriesCoeff_succ_succ, glSeriesCoeff_succ_succ, ← sub_div]
      have hc1 : |glSeriesCoeff a (m + 1) - glSeriesCoeff b (m + 1)| ≤
          |a - b| * (50 : ℝ) ^ (m + 1) / ((m + 2 : ℝ) ^ 2) := by
        rw [show (m + 2 : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
        exact ih (m + 1) (by omega)
      have h_bd : ∀ {x : ℝ}, |x| ≤ 5 → ∀ k ≤ m,
          |glSeriesCoeff x k| ≤ 5 * (50 : ℝ) ^ k / ((k + 1 : ℝ) ^ 2) := fun hx k _ ↦ by
        have hpow : (25 : ℝ) ^ k ≤ (50 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
        exact (abs_glSeriesCoeff_le hx k).trans (by gcongr)
      have hdiff_le : ∀ k ≤ m, |(glSeriesCoeff a - glSeriesCoeff b) k| ≤
          |a - b| * (50 : ℝ) ^ k / ((k + 1 : ℝ) ^ 2) := fun k hk ↦ ih k (by omega)
      have hdecomp : glTripleSum (glSeriesCoeff a) (glSeriesCoeff a) (glSeriesCoeff a) m -
          glTripleSum (glSeriesCoeff b) (glSeriesCoeff b) (glSeriesCoeff b) m =
          glTripleSum (glSeriesCoeff a - glSeriesCoeff b) (glSeriesCoeff a) (glSeriesCoeff a) m +
          glTripleSum (glSeriesCoeff b) (glSeriesCoeff a - glSeriesCoeff b) (glSeriesCoeff a) m +
          glTripleSum (glSeriesCoeff b) (glSeriesCoeff b)
            (glSeriesCoeff a - glSeriesCoeff b) m := by
        simp only [glTripleSum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_; simp only [Pi.sub_apply]; ring
      have ht1 := abs_glTripleSum_le (abs_nonneg (a - b)) (by norm_num) (by norm_num)
        (by norm_num) hdiff_le (h_bd ha) (h_bd ha)
      have ht2 := abs_glTripleSum_le (by norm_num) (abs_nonneg (a - b)) (by norm_num)
        (by norm_num) (h_bd hb) hdiff_le (h_bd ha)
      have ht3 := abs_glTripleSum_le (by norm_num) (by norm_num) (abs_nonneg (a - b))
        (by norm_num) (h_bd hb) (h_bd hb) hdiff_le
      have htrp : |glTripleSum (glSeriesCoeff a) (glSeriesCoeff a) (glSeriesCoeff a) m -
          glTripleSum (glSeriesCoeff b) (glSeriesCoeff b) (glSeriesCoeff b) m| ≤
          75 * |a - b| * (50 : ℝ) ^ m * (256 / ((m + 2 : ℝ) ^ 2)) := by
        rw [hdecomp]
        have ha1 := abs_add_le
          (glTripleSum (glSeriesCoeff a - glSeriesCoeff b) (glSeriesCoeff a) (glSeriesCoeff a) m)
          (glTripleSum (glSeriesCoeff b) (glSeriesCoeff a - glSeriesCoeff b) (glSeriesCoeff a) m)
        have ha2 := abs_add_le
          (glTripleSum (glSeriesCoeff a - glSeriesCoeff b) (glSeriesCoeff a) (glSeriesCoeff a) m +
            glTripleSum (glSeriesCoeff b) (glSeriesCoeff a - glSeriesCoeff b) (glSeriesCoeff a) m)
          (glTripleSum (glSeriesCoeff b) (glSeriesCoeff b) (glSeriesCoeff a - glSeriesCoeff b) m)
        linarith
      have hnum : |(-glSeriesCoeff a (m + 1) +
            glTripleSum (glSeriesCoeff a) (glSeriesCoeff a) (glSeriesCoeff a) m) -
          (-glSeriesCoeff b (m + 1) +
            glTripleSum (glSeriesCoeff b) (glSeriesCoeff b) (glSeriesCoeff b) m)| ≤
          |a - b| * (50 : ℝ) ^ m / ((m + 2 : ℝ) ^ 2) * 19250 := by
        rw [show (-glSeriesCoeff a (m + 1) +
            glTripleSum (glSeriesCoeff a) (glSeriesCoeff a) (glSeriesCoeff a) m) -
            (-glSeriesCoeff b (m + 1) +
            glTripleSum (glSeriesCoeff b) (glSeriesCoeff b) (glSeriesCoeff b) m) =
            -(glSeriesCoeff a (m + 1) - glSeriesCoeff b (m + 1)) +
            (glTripleSum (glSeriesCoeff a) (glSeriesCoeff a) (glSeriesCoeff a) m -
            glTripleSum (glSeriesCoeff b) (glSeriesCoeff b) (glSeriesCoeff b) m) by ring]
        calc _ ≤ |-(glSeriesCoeff a (m + 1) - glSeriesCoeff b (m + 1))| +
                |glTripleSum (glSeriesCoeff a) (glSeriesCoeff a) (glSeriesCoeff a) m -
                  glTripleSum (glSeriesCoeff b) (glSeriesCoeff b) (glSeriesCoeff b) m| :=
              abs_add_le _ _
          _ ≤ |a - b| * (50 : ℝ) ^ (m + 1) / ((m + 2 : ℝ) ^ 2) +
                75 * |a - b| * (50 : ℝ) ^ m * (256 / ((m + 2 : ℝ) ^ 2)) := by
              rw [abs_neg]; gcongr
          _ = |a - b| * (50 : ℝ) ^ m / ((m + 2 : ℝ) ^ 2) * 19250 := by rw [pow_succ]; ring
      have hden_pos : (0 : ℝ) < 4 * ((m + 2 : ℝ) * (m + 3 : ℝ)) := by positivity
      change |((-glSeriesCoeff a (m + 1) +
        glTripleSum (glSeriesCoeff a) (glSeriesCoeff a) (glSeriesCoeff a) m) -
        (-glSeriesCoeff b (m + 1) +
        glTripleSum (glSeriesCoeff b) (glSeriesCoeff b) (glSeriesCoeff b) m)) /
        (4 * ((m + 2 : ℝ) * (m + 3 : ℝ)))| ≤ _
      rw [abs_div, abs_of_pos hden_pos, show ((m + 2 : ℕ) : ℝ) + 1 = (m + 3 : ℝ) by push_cast; ring]
      have hstep := step_ratio_le m
      calc _ ≤ (|a - b| * (50 : ℝ) ^ m / ((m + 2 : ℝ) ^ 2) * 19250) /
              (4 * ((m + 2 : ℝ) * (m + 3 : ℝ))) := div_le_div_of_nonneg_right hnum hden_pos.le
        _ = |a - b| * (50 : ℝ) ^ m * ((m + 3 : ℝ) / (4 * (m + 2 : ℝ) ^ 3)) * 19250 /
              ((m + 3 : ℝ) ^ 2) := by
            field_simp [(by positivity : (m + 2 : ℝ) ≠ 0), (by positivity : (m + 3 : ℝ) ≠ 0)]
        _ ≤ |a - b| * (50 : ℝ) ^ m * (3 / 32) * 19250 / ((m + 3 : ℝ) ^ 2) := by gcongr
        _ ≤ |a - b| * (50 : ℝ) ^ (m + 2) / ((m + 3 : ℝ) ^ 2) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            rw [pow_add]; nlinarith [abs_nonneg (a - b), (by positivity : (0 : ℝ) ≤ (50 : ℝ) ^ m)]

end CoefficientBounds

section SeriesAnalyticity

private lemma abs_glSeriesCoeff_le_five_mul {a : ℝ} (ha : |a| ≤ 5) (n : ℕ) :
    |glSeriesCoeff a n| ≤ 5 * (25 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2) :=
  (abs_glSeriesCoeff_le ha n).trans (by gcongr)

private lemma abs_glSeriesCoeff_le_five_pow {a : ℝ} (ha : |a| ≤ 5) (n : ℕ) :
    |glSeriesCoeff a n| ≤ 5 * (25 : ℝ) ^ n :=
  (abs_glSeriesCoeff_le_five_mul ha n).trans
    (div_le_self (by positivity) (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))

private lemma abs_glCoeffSq_le {a : ℝ} (ha : |a| ≤ 5) (n : ℕ) :
    |glCoeffSq a n| ≤ 400 * (25 : ℝ) ^ n / ((n + 2 : ℝ) ^ 2) := by
  calc |glCoeffSq a n|
      ≤ ∑ p ∈ Finset.antidiagonal n, |glSeriesCoeff a p.1| * |glSeriesCoeff a p.2| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ abs_mul _ _)
    _ ≤ ∑ p ∈ Finset.antidiagonal n,
          (5 * (25 : ℝ) ^ p.1 / ((p.1 + 1 : ℝ) ^ 2)) *
          (5 * (25 : ℝ) ^ p.2 / ((p.2 + 1 : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul (abs_glSeriesCoeff_le_five_mul ha p.1)
          (abs_glSeriesCoeff_le_five_mul ha p.2) (abs_nonneg _) (by positivity)
    _ = 25 * (25 : ℝ) ^ n *
          ∑ p ∈ Finset.antidiagonal n, ((p.1 + 1 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        have hpow : (25 : ℝ) ^ p.1 * (25 : ℝ) ^ p.2 = (25 : ℝ) ^ n := by rw [← pow_add, hp]
        simp only [div_eq_mul_inv]
        linear_combination (25 * ((p.1 + 1 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹) * hpow
    _ ≤ 25 * (25 : ℝ) ^ n * (16 / ((n + 2 : ℝ) ^ 2)) := by
        gcongr; exact sum_antidiagonal_inv_sq_le n
    _ = 400 * (25 : ℝ) ^ n / ((n + 2 : ℝ) ^ 2) := by ring

private lemma abs_glCoeffCube_le {a : ℝ} (ha : |a| ≤ 5) (m : ℕ) :
    |glCoeffCube a m| ≤ 32000 * (25 : ℝ) ^ m / ((m + 2 : ℝ) ^ 2) := by
  calc |glCoeffCube a m|
      ≤ ∑ p ∈ Finset.antidiagonal m, |glCoeffSq a p.1| * |glSeriesCoeff a p.2| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ abs_mul _ _)
    _ ≤ ∑ p ∈ Finset.antidiagonal m,
          2000 * (25 : ℝ) ^ m * (((p.1 + 1 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        have hpow : (25 : ℝ) ^ p.1 * (25 : ℝ) ^ p.2 = (25 : ℝ) ^ m := by rw [← pow_add, hp]
        have hinv : ((p.1 + 2 : ℝ) ^ 2)⁻¹ ≤ ((p.1 + 1 : ℝ) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (by nlinarith [(Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1)])
        calc _ ≤ (400 * (25 : ℝ) ^ p.1 / ((p.1 + 2 : ℝ) ^ 2)) *
              (5 * (25 : ℝ) ^ p.2 / ((p.2 + 1 : ℝ) ^ 2)) :=
              mul_le_mul (abs_glCoeffSq_le ha p.1) (abs_glSeriesCoeff_le_five_mul ha p.2)
                (abs_nonneg _) (by positivity)
          _ = 2000 * ((25 : ℝ) ^ p.1 * (25 : ℝ) ^ p.2) *
                (((p.1 + 2 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹) := by
              simp only [div_eq_mul_inv]; ring
          _ ≤ 2000 * (25 : ℝ) ^ m * (((p.1 + 1 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹) := by
              rw [hpow]; gcongr
    _ = 2000 * (25 : ℝ) ^ m *
          ∑ p ∈ Finset.antidiagonal m, ((p.1 + 1 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2000 * (25 : ℝ) ^ m * (16 / ((m + 2 : ℝ) ^ 2)) := by
        gcongr; exact sum_antidiagonal_inv_sq_le m
    _ = 32000 * (25 : ℝ) ^ m / ((m + 2 : ℝ) ^ 2) := by ring

private lemma summable_norm_of_le_pow {f : ℕ → ℝ} {C s : ℝ} (_hC : 0 ≤ C) (hs : |s| < 1 / 25)
    (hf : ∀ n : ℕ, |f n| ≤ C * (25 : ℝ) ^ n) :
    Summable fun n : ℕ ↦ ‖f n * s ^ n‖ := by
  have hgeom :=
    (summable_geometric_of_lt_one (by positivity : 0 ≤ 25 * |s|) (by linarith)).mul_left C
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |f n| * |s| ^ n ≤ (C * (25 : ℝ) ^ n) * |s| ^ n := by gcongr; exact hf n
    _ = C * (25 * |s|) ^ n := by rw [mul_pow]; ring

private lemma summable_norm_glSeries {a s : ℝ} (ha : |a| ≤ 5) (hs : |s| < 1 / 25) :
    Summable fun n : ℕ ↦ ‖glSeriesCoeff a n * s ^ n‖ :=
  summable_norm_of_le_pow (by norm_num) hs (abs_glSeriesCoeff_le_five_pow ha)

private lemma summable_norm_glCoeffSq {a s : ℝ} (ha : |a| ≤ 5) (hs : |s| < 1 / 25) :
    Summable fun n : ℕ ↦ ‖glCoeffSq a n * s ^ n‖ :=
  summable_norm_of_le_pow (by norm_num) hs fun n ↦ (abs_glCoeffSq_le ha n).trans
    (div_le_self (by positivity) (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))

private lemma summable_glCoeffCube {a s : ℝ} (ha : |a| ≤ 5) (hs : |s| < 1 / 25) :
    Summable fun n : ℕ ↦ glCoeffCube a n * s ^ n :=
  (summable_norm_of_le_pow (by norm_num) hs fun n ↦ (abs_glCoeffCube_le ha n).trans
    (div_le_self (by positivity) (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))).of_norm

private noncomputable def glSeriesFMS (a : ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (glSeriesCoeff a)

private lemma le_radius_glSeriesFMS {a : ℝ} (ha : |a| ≤ 5) :
    ((1 / 25 : ℝ≥0) : ℝ≥0∞) ≤ (glSeriesFMS a).radius := by
  refine FormalMultilinearSeries.le_radius_of_bound (glSeriesFMS a) 5 fun n ↦ ?_
  rw [glSeriesFMS, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
    show ((1 / 25 : ℝ≥0) : ℝ) = (1 / 25 : ℝ) by norm_num]
  calc |glSeriesCoeff a n| * (1 / 25 : ℝ) ^ n
      ≤ (5 * (25 : ℝ) ^ n) * (1 / 25 : ℝ) ^ n := by gcongr; exact abs_glSeriesCoeff_le_five_pow ha n
    _ = 5 * ((25 : ℝ) * (1 / 25 : ℝ)) ^ n := by rw [mul_pow]; ring
    _ = 5 := by norm_num

private lemma glSeriesFMS_sum_eq (a s : ℝ) : (glSeriesFMS a).sum s = glSeries a s := by
  change FormalMultilinearSeries.ofScalarsSum (glSeriesCoeff a) s = glSeries a s
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  exact tsum_congr fun n ↦ by rw [smul_eq_mul, mul_comm]

/-- `glSeries a` is real-analytic and hence `C^∞` on `(-1/25, 1/25)` for `a ∈ [-5, 5]`. -/
theorem contDiffOn_glSeries {a : ℝ} (ha : |a| ≤ 5) :
    ContDiffOn ℝ ∞ (glSeries a) (Ioo (-(1 / 25 : ℝ)) (1 / 25)) := by
  have hpos : (0 : ℝ≥0∞) < ((1 / 25 : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (by norm_num : (0 : ℝ≥0) < 1 / 25)
  have hfps : HasFPowerSeriesOnBall (glSeries a) (glSeriesFMS a) 0 ((1 / 25 : ℝ≥0) : ℝ≥0∞) := by
    have h := ((glSeriesFMS a).hasFPowerSeriesOnBall
      (hpos.trans_le (le_radius_glSeriesFMS ha))).mono hpos (le_radius_glSeriesFMS ha)
    simpa [funext (glSeriesFMS_sum_eq a)] using h
  have hball : Metric.eball (0 : ℝ) ((1 / 25 : ℝ≥0) : ℝ≥0∞) =
      Ioo (-(1 / 25 : ℝ)) (1 / 25) := by
    ext s; simp only [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, mem_Ioo]
    rw [ENNReal.ofReal_lt_coe_iff (by norm_num), abs_lt]; norm_num
  exact (hball ▸ hfps.analyticOnNhd).contDiffOn_of_completeSpace

/-- Value at `0`: `gₐ(0) = a`. -/
@[simp]
theorem glSeries_zero (a : ℝ) : glSeries a 0 = a := by
  rw [glSeries, tsum_eq_single 0] <;> simp +contextual

private lemma glSeries_eq_a_add {a s : ℝ} (ha : |a| ≤ 5) (hs : |s| < 1 / 25) :
    glSeries a s = a + ∑' m : ℕ, glSeriesCoeff a (m + 1) * s ^ (m + 1) := by
  rw [glSeries, (summable_norm_glSeries ha hs).of_norm.tsum_eq_zero_add,
    glSeriesCoeff_zero, pow_zero, mul_one]

private lemma norm_succ_glSeriesCoeff_mul_pow_le {a y R : ℝ} (ha : |a| ≤ 5)
    (hy : |y| ≤ R) (m : ℕ) :
    ‖((m + 1 : ℕ) : ℝ) * glSeriesCoeff a (m + 1) * y ^ m‖ ≤ 125 * (25 * R) ^ m := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
  have hR : 0 ≤ R := (abs_nonneg y).trans hy
  have hc : |glSeriesCoeff a (m + 1)| ≤ 5 * (25 : ℝ) ^ (m + 1) / ((m + 2 : ℝ) ^ 2) := by
    rw [show (m + 2 : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
    exact abs_glSeriesCoeff_le_five_mul ha (m + 1)
  have hfac : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; push_cast; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  calc _ ≤ ((m + 1 : ℕ) : ℝ) * (5 * (25 : ℝ) ^ (m + 1) / ((m + 2 : ℝ) ^ 2)) * R ^ m := by gcongr
    _ = 125 * (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℝ) ^ 2)) * ((25 : ℝ) ^ m * R ^ m) := by
        rw [pow_succ]; ring
    _ ≤ 125 * 1 * (25 * R) ^ m := by rw [← mul_pow]; gcongr
    _ = 125 * (25 * R) ^ m := by ring

private lemma norm_succ_succ_glSeriesCoeff_mul_pow_le {a y R : ℝ} (ha : |a| ≤ 5)
    (hy : |y| ≤ R) (m : ℕ) :
    ‖((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * glSeriesCoeff a (m + 2) * y ^ m‖ ≤
      3125 * (25 * R) ^ m := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  have hR : 0 ≤ R := (abs_nonneg y).trans hy
  have hc : |glSeriesCoeff a (m + 2)| ≤ 5 * (25 : ℝ) ^ (m + 2) / ((m + 3 : ℝ) ^ 2) := by
    rw [show (m + 3 : ℝ) = ((m + 2 : ℕ) : ℝ) + 1 by push_cast; ring]
    exact abs_glSeriesCoeff_le_five_mul ha (m + 2)
  have hfac : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / ((m + 3 : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; push_cast; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  calc _ ≤ ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          (5 * (25 : ℝ) ^ (m + 2) / ((m + 3 : ℝ) ^ 2)) * R ^ m := by gcongr
    _ = 3125 * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / ((m + 3 : ℝ) ^ 2)) *
          ((25 : ℝ) ^ m * R ^ m) := by rw [pow_add]; ring
    _ ≤ 3125 * 1 * (25 * R) ^ m := by rw [← mul_pow]; gcongr
    _ = 3125 * (25 * R) ^ m := by ring

private lemma summable_deriv_glSeries {a s : ℝ} (ha : |a| ≤ 5) (hs : |s| < 1 / 25) :
    Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * glSeriesCoeff a (m + 1) * s ^ m :=
  ((summable_geometric_of_lt_one (by positivity : 0 ≤ 25 * |s|) (by linarith)).mul_left
    125).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_succ_glSeriesCoeff_mul_pow_le ha le_rfl) |>.of_norm

/-- Termwise first derivative of `glSeries a` on `(-1/25, 1/25)`. -/
lemma hasDerivAt_glSeries {a s : ℝ} (ha : |a| ≤ 5) (hs : |s| < 1 / 25) :
    HasDerivAt (glSeries a)
      (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * glSeriesCoeff a (m + 1) * s ^ m) s := by
  let R : ℝ := (|s| + 1 / 25) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith [abs_nonneg s]
  have htsum := hasDerivAt_tsum_of_isPreconnected
    ((summable_geometric_of_lt_one (by positivity : 0 ≤ 25 * R)
      (by dsimp [R]; linarith)).mul_left 125)
    isOpen_Ioo isPreconnected_Ioo
    (fun m y _ ↦ ((hasDerivAt_pow (m + 1) y).const_mul (glSeriesCoeff a (m + 1))).congr_deriv
      (by push_cast; ring))
    (fun m y hy ↦ norm_succ_glSeriesCoeff_mul_pow_le ha (abs_lt.mpr hy).le m)
    ⟨neg_lt_zero.mpr hR_pos, hR_pos⟩
    (by simp only [zero_pow (Nat.succ_ne_zero _), mul_zero]; exact summable_zero)
    (abs_lt.mp (show |s| < R by dsimp [R]; linarith))
  refine (htsum.const_add a).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hs)] with z hz
  exact glSeries_eq_a_add ha (abs_lt.mpr hz)

/-- First derivative at `0`: `gₐ'(0) = -a / 8`. -/
theorem hasDerivAt_glSeries_zero {a : ℝ} (ha : |a| ≤ 5) :
    HasDerivAt (glSeries a) (-a / 8) 0 := by
  refine (hasDerivAt_glSeries ha (by norm_num : |(0 : ℝ)| < 1 / 25)).congr_deriv ?_
  rw [tsum_eq_single 0] <;> simp +contextual

private lemma deriv_glSeries_eq {a s : ℝ} (ha : |a| ≤ 5) (hs : |s| < 1 / 25) :
    deriv (glSeries a) s =
      ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * glSeriesCoeff a (m + 1) * s ^ m :=
  (hasDerivAt_glSeries ha hs).deriv

private lemma hasDerivAt_deriv_glSeries {a s : ℝ} (ha : |a| ≤ 5) (hs : |s| < 1 / 25) :
    HasDerivAt (deriv (glSeries a))
      (∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * glSeriesCoeff a (m + 2) * s ^ m) s := by
  let R : ℝ := (|s| + 1 / 25) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith [abs_nonneg s]
  have htsum := hasDerivAt_tsum_of_isPreconnected
    ((summable_geometric_of_lt_one (by positivity : 0 ≤ 25 * R)
      (by dsimp [R]; linarith)).mul_left 3125)
    isOpen_Ioo isPreconnected_Ioo
    (fun m y _ ↦ ((hasDerivAt_pow (m + 1) y).const_mul
      (((m + 2 : ℕ) : ℝ) * glSeriesCoeff a (m + 2))).congr_deriv (by push_cast; ring))
    (fun m y hy ↦ norm_succ_succ_glSeriesCoeff_mul_pow_le ha (abs_lt.mpr hy).le m)
    ⟨neg_lt_zero.mpr hR_pos, hR_pos⟩
    (by simp only [zero_pow (Nat.succ_ne_zero _), mul_zero]; exact summable_zero)
    (abs_lt.mp (show |s| < R by dsimp [R]; linarith))
  refine (htsum.const_add (glSeriesCoeff a 1)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hs)] with z hz
  rw [deriv_glSeries_eq ha (abs_lt.mpr hz),
    (summable_deriv_glSeries ha (abs_lt.mpr hz)).tsum_eq_zero_add]
  simp only [zero_add, Nat.cast_one, one_mul, pow_zero, mul_one]

private lemma glSeries_sq_eq {a s : ℝ} (ha : |a| ≤ 5) (hs : |s| < 1 / 25) :
    glSeries a s ^ 2 = ∑' n : ℕ, glCoeffSq a n * s ^ n := by
  have hsum := summable_norm_glSeries ha hs
  rw [sq, glSeries, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum hsum]
  refine tsum_congr fun n ↦ ?_
  rw [glCoeffSq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
  have hpow : s ^ p.1 * s ^ p.2 = s ^ n := by rw [← pow_add, hp]
  linear_combination glSeriesCoeff a p.1 * glSeriesCoeff a p.2 * hpow

private lemma glSeries_cube_eq {a s : ℝ} (ha : |a| ≤ 5) (hs : |s| < 1 / 25) :
    glSeries a s ^ 3 = ∑' n : ℕ, glCoeffCube a n * s ^ n := by
  rw [show glSeries a s ^ 3 = glSeries a s ^ 2 * glSeries a s by ring,
    glSeries_sq_eq ha hs, glSeries,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_glCoeffSq ha hs) (summable_norm_glSeries ha hs)]
  refine tsum_congr fun n ↦ ?_
  rw [glCoeffCube, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
  have hpow : s ^ p.1 * s ^ p.2 = s ^ n := by rw [← pow_add, hp]
  linear_combination glCoeffSq a p.1 * glSeriesCoeff a p.2 * hpow

/-- Even-variable ODE `4 s gₐ''(s) + 8 gₐ'(s) + (1 - s gₐ(s)^2) gₐ(s) = 0` on `(-1/25, 1/25)`. -/
theorem glSeries_ode {a s : ℝ} (ha : |a| ≤ 5) (hs : |s| < 1 / 25) :
    4 * s * deriv (deriv (glSeries a)) s + 8 * deriv (glSeries a) s +
      (1 - s * glSeries a s ^ 2) * glSeries a s = 0 := by
  rw [(hasDerivAt_deriv_glSeries ha hs).deriv, deriv_glSeries_eq ha hs]
  have hsum_d := summable_deriv_glSeries ha hs
  have hsum_dd : Summable fun m : ℕ ↦
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * glSeriesCoeff a (m + 2) * s ^ m :=
    ((summable_geometric_of_lt_one (by positivity : 0 ≤ 25 * |s|) (by linarith)).mul_left
      3125).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (norm_succ_succ_glSeriesCoeff_mul_pow_le ha le_rfl) |>.of_norm
  have hsum_c_shift : Summable fun m : ℕ ↦ glSeriesCoeff a (m + 1) * s ^ (m + 1) :=
    (summable_nat_add_iff 1).mpr (summable_norm_glSeries ha hs).of_norm
  have hsum_cube := summable_glCoeffCube ha hs
  have h1 :
      4 * s * ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * glSeriesCoeff a (m + 2) * s ^ m =
        ∑' m : ℕ, 4 * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * glSeriesCoeff a (m + 2) *
          s ^ (m + 1) := by rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by ring
  have h2 :
      8 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * glSeriesCoeff a (m + 1) * s ^ m =
        -a + ∑' m : ℕ, 8 * ((m + 2 : ℕ) : ℝ) * glSeriesCoeff a (m + 2) * s ^ (m + 1) := by
    rw [hsum_d.tsum_eq_zero_add, mul_add, ← tsum_mul_left]
    simp only [zero_add, Nat.cast_one, one_mul, pow_zero, mul_one, glSeriesCoeff_one]
    rw [show 8 * (-a / 8) = -a by ring]; congr 1; exact tsum_congr fun m ↦ by push_cast; ring
  have hcomb :
      ∑' m : ℕ, 4 * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * glSeriesCoeff a (m + 2) * s ^ (m + 1) +
        ∑' m : ℕ, 8 * ((m + 2 : ℕ) : ℝ) * glSeriesCoeff a (m + 2) * s ^ (m + 1) =
        ∑' m : ℕ, (-glSeriesCoeff a (m + 1) * s ^ (m + 1) + glCoeffCube a m * s ^ (m + 1)) := by
    rw [← ((hsum_dd.mul_left (4 * s)).congr fun m ↦ by push_cast; ring).tsum_add
      ((((summable_nat_add_iff 1).mpr hsum_d).mul_left 8).congr fun m ↦ by push_cast; ring)]
    refine tsum_congr fun m ↦ ?_
    have hrec : 4 * ((m + 2 : ℝ) * (m + 3 : ℝ)) * glSeriesCoeff a (m + 2) =
        -glSeriesCoeff a (m + 1) + glCoeffCube a m := by
      rw [glSeriesCoeff_succ_succ]
      change 4 * ((m + 2 : ℝ) * (m + 3 : ℝ)) *
        ((-glSeriesCoeff a (m + 1) + glCoeffCube a m) / (4 * ((m + 2 : ℝ) * (m + 3 : ℝ)))) = _
      field_simp [(by positivity : (4 * ((m + 2 : ℝ) * (m + 3 : ℝ))) ≠ 0)]
    push_cast; linear_combination s ^ (m + 1) * hrec
  have hsplit :
      ∑' m : ℕ, (-glSeriesCoeff a (m + 1) * s ^ (m + 1) + glCoeffCube a m * s ^ (m + 1)) =
        -(∑' m : ℕ, glSeriesCoeff a (m + 1) * s ^ (m + 1)) +
          s * ∑' m : ℕ, glCoeffCube a m * s ^ m := by
    have ht1 : ∑' m : ℕ, -glSeriesCoeff a (m + 1) * s ^ (m + 1) =
        -(∑' m : ℕ, glSeriesCoeff a (m + 1) * s ^ (m + 1)) := by
      rw [← tsum_neg]; exact tsum_congr fun m ↦ by ring
    have ht2 : ∑' m : ℕ, glCoeffCube a m * s ^ (m + 1) = s * ∑' m : ℕ, glCoeffCube a m * s ^ m := by
      rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by ring
    rw [(show Summable fun m : ℕ ↦ -glSeriesCoeff a (m + 1) * s ^ (m + 1) from by
          simpa [neg_mul] using hsum_c_shift.neg).tsum_add
        (show Summable fun m : ℕ ↦ glCoeffCube a m * s ^ (m + 1) from by
          simpa [pow_succ', mul_left_comm, mul_assoc] using hsum_cube.mul_left s),
      ht1, ht2]
  have hgl : -a - ∑' m : ℕ, glSeriesCoeff a (m + 1) * s ^ (m + 1) = -glSeries a s := by
    rw [glSeries_eq_a_add ha hs]; ring
  linear_combination h1 + h2 + hcomb + hsplit + hgl - s * glSeries_cube_eq ha hs

end SeriesAnalyticity

section MatchingAndLocalProfile

private lemma abs_tsum_le_geom {f : ℕ → ℝ} {C r : ℝ} (_hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbd : ∀ n : ℕ, ‖f n‖ ≤ C * r ^ n) : |∑' n : ℕ, f n| ≤ C / (1 - r) := by
  have hgeom : Summable fun n : ℕ ↦ C * r ^ n := (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hnorm : Summable fun n : ℕ ↦ ‖f n‖ := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  have h1 : |∑' n : ℕ, f n| ≤ ∑' n : ℕ, ‖f n‖ := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
  have h2 := hnorm.tsum_le_tsum hbd hgeom
  have h3 : ∑' n : ℕ, C * r ^ n = C / (1 - r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  linarith

private lemma abs_glSeries_le_twenty_thirds {a s : ℝ} (ha : |a| ≤ 5) (hs : |s| ≤ 1 / 100) :
    |glSeries a s| ≤ 20 / 3 := by
  rw [glSeries_eq]
  refine (abs_tsum_le_geom (by norm_num : (0 : ℝ) ≤ 5) (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)
    fun n ↦ ?_).trans (by norm_num)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |glSeriesCoeff a n| * |s| ^ n ≤ (5 * (25 : ℝ) ^ n) * |s| ^ n := by
        gcongr; exact abs_glSeriesCoeff_le_five_pow ha n
    _ = 5 * (25 * |s|) ^ n := by rw [mul_pow]; ring
    _ ≤ 5 * (1 / 4 : ℝ) ^ n := by gcongr; linarith

/-- Uniform Lipschitz bound on `[-1/100, 1/100]` for `gₐ` and `gₐ'` with respect to
`a ∈ [-5, 5]`. -/
theorem exists_glSeries_lipschitz :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {a b : ℝ}, |a| ≤ 5 → |b| ≤ 5 → ∀ {s : ℝ}, |s| ≤ 1 / 100 →
      |glSeries a s - glSeries b s| + |deriv (glSeries a) s - deriv (glSeries b) s| ≤
        C₀ * |a - b| := by
  refine ⟨202, by norm_num, fun {a b} ha hb {s} hs ↦ ?_⟩
  have hs25 : |s| < 1 / 25 := by linarith
  have h50s : 50 * |s| ≤ 1 / 2 := by linarith
  have hg_diff : |glSeries a s - glSeries b s| ≤ 2 * |a - b| := by
    rw [glSeries, glSeries,
      ← (summable_norm_glSeries ha hs25).of_norm.tsum_sub (summable_norm_glSeries hb hs25).of_norm,
      show (∑' n : ℕ, (glSeriesCoeff a n * s ^ n - glSeriesCoeff b n * s ^ n)) =
        ∑' n : ℕ, (glSeriesCoeff a n - glSeriesCoeff b n) * s ^ n from
        tsum_congr fun n ↦ by ring]
    refine (abs_tsum_le_geom (C := |a - b|) (abs_nonneg _) (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1) fun n ↦ ?_).trans_eq (by ring)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hc := (abs_glSeriesCoeff_sub_le ha hb n).trans
      (div_le_self (by positivity) (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
    calc _ ≤ (|a - b| * (50 : ℝ) ^ n) * |s| ^ n := by gcongr
      _ = |a - b| * (50 * |s|) ^ n := by rw [mul_pow]; ring
      _ ≤ |a - b| * (1 / 2 : ℝ) ^ n := by gcongr
  have hdg_diff : |deriv (glSeries a) s - deriv (glSeries b) s| ≤ 200 * |a - b| := by
    rw [deriv_glSeries_eq ha hs25, deriv_glSeries_eq hb hs25,
      ← (summable_deriv_glSeries ha hs25).tsum_sub (summable_deriv_glSeries hb hs25),
      show (∑' m : ℕ, (((m + 1 : ℕ) : ℝ) * glSeriesCoeff a (m + 1) * s ^ m -
          ((m + 1 : ℕ) : ℝ) * glSeriesCoeff b (m + 1) * s ^ m)) =
        ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (glSeriesCoeff a (m + 1) - glSeriesCoeff b (m + 1)) * s ^ m
        from tsum_congr fun m ↦ by ring]
    refine (abs_tsum_le_geom (C := 50 * |a - b|) (by positivity) (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1) fun m ↦ ?_).trans
      (by rw [show 50 * |a - b| / (1 - 1 / 2 : ℝ) = 100 * |a - b| by ring]
          nlinarith [abs_nonneg (a - b)])
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (m + 1))]
    have hc : |glSeriesCoeff a (m + 1) - glSeriesCoeff b (m + 1)| ≤
        |a - b| * (50 : ℝ) ^ (m + 1) / ((m + 2 : ℝ) ^ 2) := by
      rw [show (m + 2 : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
      exact abs_glSeriesCoeff_sub_le ha hb (m + 1)
    have hfac : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    calc _ ≤ ((m + 1 : ℕ) : ℝ) * (|a - b| * (50 : ℝ) ^ (m + 1) / ((m + 2 : ℝ) ^ 2)) * |s| ^ m := by
          gcongr
      _ = 50 * |a - b| * (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℝ) ^ 2)) * (50 * |s|) ^ m := by
          rw [pow_succ, mul_pow]; ring
      _ ≤ 50 * |a - b| * 1 * (1 / 2 : ℝ) ^ m := by gcongr
      _ = 50 * |a - b| * (1 / 2 : ℝ) ^ m := by ring
  linarith

/-- Matching-radius bound `(1/10) * |gₐ(1/100)| < 1` for `a ∈ [-5, 5]`. -/
theorem glSeries_match_bound {a : ℝ} (ha : |a| ≤ 5) :
    (1 / 10 : ℝ) * |glSeries a (1 / 100)| < 1 := by
  linarith [abs_glSeries_le_twenty_thirds ha (by norm_num : |(1 / 100 : ℝ)| ≤ 1 / 100)]

/-- `glLocalProfile a` is `C^∞` on `(-1/5, 1/5)` for `a ∈ [-5, 5]`. -/
theorem contDiffOn_glLocalProfile {a : ℝ} (ha : |a| ≤ 5) :
    ContDiffOn ℝ ∞ (glLocalProfile a) (Ioo (-(1 / 5 : ℝ)) (1 / 5)) := by
  have hmaps : MapsTo (fun r : ℝ ↦ r ^ 2) (Ioo (-(1 / 5 : ℝ)) (1 / 5))
      (Ioo (-(1 / 25 : ℝ)) (1 / 25)) := fun r hr ↦ by
    have ha_r : |r| < 1 / 5 := abs_lt.mpr hr
    exact ⟨by nlinarith [sq_nonneg r], by nlinarith [abs_nonneg r, sq_abs r]⟩
  exact contDiffOn_id.mul ((contDiffOn_glSeries ha).comp (contDiff_id.pow 2).contDiffOn hmaps)

/-- First derivative formula for `glLocalProfile a` on `(-1/5, 1/5)`. -/
theorem hasDerivAt_glLocalProfile {a r : ℝ} (ha : |a| ≤ 5) (hr : |r| < 1 / 5) :
    HasDerivAt (glLocalProfile a)
      (glSeries a (r ^ 2) + 2 * r ^ 2 * deriv (glSeries a) (r ^ 2)) r := by
  have hs : |r ^ 2| < 1 / 25 := by rw [abs_pow]; nlinarith [abs_nonneg r]
  have hgs : HasDerivAt (glSeries a) (deriv (glSeries a) (r ^ 2)) (r ^ 2) := by
    have h := hasDerivAt_glSeries ha hs; rwa [← h.deriv] at h
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * r) r :=
    (hasDerivAt_pow 2 r).congr_deriv (by norm_num)
  have hcomp : HasDerivAt (fun u : ℝ ↦ glSeries a (u ^ 2))
      (deriv (glSeries a) (r ^ 2) * (2 * r)) r :=
    HasDerivAt.comp (h := fun u : ℝ ↦ u ^ 2) r hgs hsq
  refine ((hasDerivAt_id r).mul hcomp).congr_deriv ?_
  dsimp only [id_eq]; ring

/-- Derivative at `0`: `ρ_{loc,a}'(0) = a`. -/
theorem hasDerivAt_glLocalProfile_zero {a : ℝ} (ha : |a| ≤ 5) :
    HasDerivAt (glLocalProfile a) a 0 := by
  simpa using hasDerivAt_glLocalProfile ha (by norm_num : |(0 : ℝ)| < 1 / 5)

/-- Second derivative formula for `glLocalProfile a` on `(-1/5, 1/5)`. -/
theorem hasDerivAt_deriv_glLocalProfile {a r : ℝ} (ha : |a| ≤ 5) (hr : |r| < 1 / 5) :
    HasDerivAt (deriv (glLocalProfile a))
      (6 * r * deriv (glSeries a) (r ^ 2) + 4 * r ^ 3 * deriv (deriv (glSeries a)) (r ^ 2)) r := by
  have hs : |r ^ 2| < 1 / 25 := by rw [abs_pow]; nlinarith [abs_nonneg r]
  have hg1 : HasDerivAt (glSeries a) (deriv (glSeries a) (r ^ 2)) (r ^ 2) := by
    have h := hasDerivAt_glSeries ha hs; rwa [← h.deriv] at h
  have hg2 : HasDerivAt (deriv (glSeries a)) (deriv (deriv (glSeries a)) (r ^ 2)) (r ^ 2) := by
    have h := hasDerivAt_deriv_glSeries ha hs; rwa [← h.deriv] at h
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * r) r :=
    (hasDerivAt_pow 2 r).congr_deriv (by norm_num)
  have h2sq : HasDerivAt (fun u : ℝ ↦ 2 * u ^ 2) (4 * r) r :=
    (hsq.const_mul 2).congr_deriv (by ring)
  have hc1 : HasDerivAt (fun u : ℝ ↦ glSeries a (u ^ 2))
      (deriv (glSeries a) (r ^ 2) * (2 * r)) r :=
    HasDerivAt.comp (h := fun u : ℝ ↦ u ^ 2) r hg1 hsq
  have hc2 : HasDerivAt (fun u : ℝ ↦ deriv (glSeries a) (u ^ 2))
      (deriv (deriv (glSeries a)) (r ^ 2) * (2 * r)) r :=
    HasDerivAt.comp (h := fun u : ℝ ↦ u ^ 2) r hg2 hsq
  have hev : deriv (glLocalProfile a) =ᶠ[𝓝 r]
      fun u : ℝ ↦ glSeries a (u ^ 2) + 2 * u ^ 2 * deriv (glSeries a) (u ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hr)] with u hu
    exact (hasDerivAt_glLocalProfile ha (abs_lt.mpr hu)).deriv
  refine ((hc1.add (h2sq.mul hc2)).congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- `glLocalProfile a` solves the radial degree-one Ginzburg--Landau ODE on
`(-1/5, 0) ∪ (0, 1/5)`. -/
theorem isGinzburgLandauVortexODE_glLocalProfile {a : ℝ} (ha : |a| ≤ 5) :
    IsGinzburgLandauVortexODE (glLocalProfile a) (Ioo (-(1 / 5 : ℝ)) 0 ∪ Ioo 0 (1 / 5)) := by
  intro r hr
  have hr_abs : |r| < 1 / 5 := by
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hr_ne : r ≠ 0 := hr.elim (fun h ↦ h.2.ne) (fun h ↦ h.1.ne')
  have hd1 := hasDerivAt_glLocalProfile ha hr_abs
  have hd2 := hasDerivAt_deriv_glLocalProfile ha hr_abs
  refine ⟨hr_ne, hd1.differentiableAt, hd2.differentiableAt, ?_⟩
  rw [hd1.deriv, hd2.deriv]
  have hs : |r ^ 2| < 1 / 25 := by rw [abs_pow]; nlinarith [abs_nonneg r]
  have hode := glSeries_ode ha hs
  dsimp only [glLocalProfile]
  have hcalc :
      (6 * r * deriv (glSeries a) (r ^ 2) + 4 * r ^ 3 * deriv (deriv (glSeries a)) (r ^ 2)) +
          1 / r * (glSeries a (r ^ 2) + 2 * r ^ 2 * deriv (glSeries a) (r ^ 2)) -
          1 / r ^ 2 * (r * glSeries a (r ^ 2)) +
          (1 - (r * glSeries a (r ^ 2)) ^ 2) * (r * glSeries a (r ^ 2)) =
        r * (4 * r ^ 2 * deriv (deriv (glSeries a)) (r ^ 2) + 8 * deriv (glSeries a) (r ^ 2) +
          (1 - r ^ 2 * glSeries a (r ^ 2) ^ 2) * glSeries a (r ^ 2)) := by
    field_simp [hr_ne]; ring
  rw [hcalc, hode, mul_zero]

end MatchingAndLocalProfile

section ClampedFlow

/-- Matching radius `r₀ = 1/10` between the local power series and clamped forward flow. -/
noncomputable def glMatchRadius : ℝ := 1 / 10

/-- Clamped cubic nonlinearity `Φ(u) = (min 2 (max (-2) u))^3`. -/
noncomputable def glClampCubic (u : ℝ) : ℝ := (min 2 (max (-2) u)) ^ 3

/-- Clamped radius `τ(r) = max r r₀`. -/
noncomputable def glClampedRadius (r : ℝ) : ℝ := max r glMatchRadius

/-- Time-dependent clamped vector field `F(r, (u, v))` on `ℝ × ℝ`. -/
noncomputable def glClampedField (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, -(1 / glClampedRadius r) * p.2 + (1 / glClampedRadius r ^ 2) * p.1 - p.1 +
    glClampCubic p.1)

/-- Initial pair `(u_a(r₀), v_a(r₀)) = (ρ_{loc,a}(r₀), ρ_{loc,a}'(r₀))` at `r₀ = 1/10`. -/
noncomputable def glInitPair (a : ℝ) : ℝ × ℝ :=
  (glMatchRadius * glSeries a (glMatchRadius ^ 2),
    glSeries a (glMatchRadius ^ 2) +
      2 * glMatchRadius ^ 2 * deriv (glSeries a) (glMatchRadius ^ 2))

/-- Unique global solution `(u_a, v_a) : ℝ → ℝ × ℝ` of `(u', v') = F(r, (u, v))` starting at
`glInitPair a` at `r = glMatchRadius`. -/
noncomputable def glForwardPair (a r : ℝ) : ℝ × ℝ :=
  _root_.ODE.timeDependentFlow glClampedField glMatchRadius r (glInitPair a)

/-- Odd global shooting family `ρ̃_a : ℝ → ℝ` obtained by gluing `glLocalProfile a` on
`[-r₀, r₀]` with `glForwardPair a` on `(r₀, +∞)` and odd reflection on `(-∞, -r₀)`. -/
noncomputable def glShootingProfile (a r : ℝ) : ℝ :=
  if |r| ≤ glMatchRadius then glLocalProfile a r
  else if glMatchRadius < r then (glForwardPair a r).1
  else -((glForwardPair a (-r)).1)

/-- Value of `glMatchRadius`. -/
theorem glMatchRadius_eq : glMatchRadius = 1 / 10 := by rfl

private lemma glMatchRadius_pos : (0 : ℝ) < glMatchRadius := by dsimp [glMatchRadius]; norm_num
private lemma glMatchRadius_lt_fifth : glMatchRadius < 1 / 5 := by dsimp [glMatchRadius]; norm_num
private lemma glClampedRadius_ge (r : ℝ) : (1 / 10 : ℝ) ≤ glClampedRadius r :=
  le_max_right r glMatchRadius
private lemma glClampedRadius_pos (r : ℝ) : (0 : ℝ) < glClampedRadius r :=
  lt_of_lt_of_le (by norm_num) (glClampedRadius_ge r)
private lemma glClampedRadius_eq_self {r : ℝ} (hr : glMatchRadius ≤ r) : glClampedRadius r = r :=
  max_eq_left hr

/-- When `|u| ≤ 2`, clamping is inactive: `glClampCubic u = u ^ 3`. -/
theorem glClampCubic_eq_pow {u : ℝ} (hu : |u| ≤ 2) : glClampCubic u = u ^ 3 := by
  dsimp [glClampCubic]; rw [max_eq_right (abs_le.mp hu).1, min_eq_right (abs_le.mp hu).2]

private lemma abs_glClampCubic_sub_le (u₁ u₂ : ℝ) :
    |glClampCubic u₁ - glClampCubic u₂| ≤ 12 * |u₁ - u₂| := by
  let c₁ : ℝ := min 2 (max (-2) u₁)
  let c₂ : ℝ := min 2 (max (-2) u₂)
  have hc₁ : |c₁| ≤ 2 := abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have hc₂ : |c₂| ≤ 2 := abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have hmax : |max (-2) u₁ - max (-2) u₂| ≤ |u₁ - u₂| := by
    rcases le_total (-2) u₁ with h1 | h1 <;> rcases le_total (-2) u₂ with h2 | h2
    · simp only [max_eq_right h1, max_eq_right h2, le_refl]
    · simp only [max_eq_right h1, max_eq_left h2]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · simp only [max_eq_left h1, max_eq_right h2]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · simp only [max_eq_left h1, max_eq_left h2, sub_self, abs_zero, abs_nonneg]
  have hc_lip : |c₁ - c₂| ≤ |u₁ - u₂| := by
    dsimp [c₁, c₂]
    rcases le_total (max (-2) u₁) 2 with h1 | h1 <;>
        rcases le_total (max (-2) u₂) 2 with h2 | h2
    · simpa only [min_eq_right h1, min_eq_right h2] using hmax
    · simp only [min_eq_right h1, min_eq_left h2]
      calc |max (-2) u₁ - 2| = 2 - max (-2) u₁ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        _ ≤ max (-2) u₂ - max (-2) u₁ := by linarith
        _ ≤ |max (-2) u₁ - max (-2) u₂| := by rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ |u₁ - u₂| := hmax
    · simp only [min_eq_left h1, min_eq_right h2]
      calc |2 - max (-2) u₂| = 2 - max (-2) u₂ := abs_of_nonneg (by linarith)
        _ ≤ max (-2) u₁ - max (-2) u₂ := by linarith
        _ ≤ |max (-2) u₁ - max (-2) u₂| := le_abs_self _
        _ ≤ |u₁ - u₂| := hmax
    · simp only [min_eq_left h1, min_eq_left h2, sub_self, abs_zero, abs_nonneg]
  have hquad : |c₁ ^ 2 + c₁ * c₂ + c₂ ^ 2| ≤ 12 := by
    have h1 := abs_le.mp hc₁; have h2 := abs_le.mp hc₂
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [show glClampCubic u₁ - glClampCubic u₂ = (c₁ - c₂) * (c₁ ^ 2 + c₁ * c₂ + c₂ ^ 2) by
    dsimp [glClampCubic, c₁, c₂]; ring, abs_mul]
  calc |c₁ - c₂| * |c₁ ^ 2 + c₁ * c₂ + c₂ ^ 2| ≤ |u₁ - u₂| * 12 := by gcongr
    _ = 12 * |u₁ - u₂| := by ring

/-- `glClampedField r` is globally `123`-Lipschitz uniformly in `r : ℝ`. -/
theorem lipschitzWith_glClampedField (r : ℝ) : LipschitzWith 123 (glClampedField r) := by
  refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
  have hτ_ge : (1 / 10 : ℝ) ≤ glClampedRadius r := glClampedRadius_ge r
  have hτ_pos : 0 < glClampedRadius r := glClampedRadius_pos r
  have hinv1 : 1 / glClampedRadius r ≤ 10 := by rw [div_le_iff₀ hτ_pos]; linarith
  have hinv2 : 1 / glClampedRadius r ^ 2 ≤ 100 := by
    rw [div_le_iff₀ (sq_pos_of_pos hτ_pos)]; nlinarith
  have h1 : dist p₁.1 p₂.1 ≤ dist p₁ p₂ := le_max_left _ _
  have h2 : dist p₁.2 p₂.2 ≤ dist p₁ p₂ := le_max_right _ _
  rw [Real.dist_eq] at h1 h2
  have hfst : dist (glClampedField r p₁).1 (glClampedField r p₂).1 ≤ 123 * dist p₁ p₂ := by
    rw [Real.dist_eq]; exact h2.trans (by nlinarith [dist_nonneg (x := p₁) (y := p₂)])
  refine max_le hfst ?_
  rw [Real.dist_eq]; dsimp [glClampedField]
  rw [show (-(1 / glClampedRadius r) * p₁.2 + (1 / glClampedRadius r ^ 2) * p₁.1 - p₁.1 +
        glClampCubic p₁.1) -
      (-(1 / glClampedRadius r) * p₂.2 + (1 / glClampedRadius r ^ 2) * p₂.1 - p₂.1 +
        glClampCubic p₂.1) =
      -(1 / glClampedRadius r) * (p₁.2 - p₂.2) +
        (1 / glClampedRadius r ^ 2 - 1) * (p₁.1 - p₂.1) +
        (glClampCubic p₁.1 - glClampCubic p₂.1) by ring]
  have hc1 : |1 / glClampedRadius r| ≤ 10 := by rw [abs_of_nonneg (by positivity)]; exact hinv1
  have hc2 : |1 / glClampedRadius r ^ 2 - 1| ≤ 101 := by
    rw [abs_le]; constructor <;> linarith [(by positivity : 0 ≤ 1 / glClampedRadius r ^ 2)]
  have hc3 := abs_glClampCubic_sub_le p₁.1 p₂.1
  calc _ ≤ |-(1 / glClampedRadius r) * (p₁.2 - p₂.2) +
            (1 / glClampedRadius r ^ 2 - 1) * (p₁.1 - p₂.1)| +
          |glClampCubic p₁.1 - glClampCubic p₂.1| := abs_add_le _ _
    _ ≤ |1 / glClampedRadius r| * |p₁.2 - p₂.2| + |1 / glClampedRadius r ^ 2 - 1| * |p₁.1 - p₂.1| +
          |glClampCubic p₁.1 - glClampCubic p₂.1| := by
        have := abs_add_le (-(1 / glClampedRadius r) * (p₁.2 - p₂.2))
          ((1 / glClampedRadius r ^ 2 - 1) * (p₁.1 - p₂.1))
        rw [abs_mul, abs_neg, abs_mul] at this; linarith
    _ ≤ 10 * dist p₁ p₂ + 101 * dist p₁ p₂ + 12 * dist p₁ p₂ := by
        gcongr; exact hc3.trans (by gcongr)
    _ = 123 * dist p₁ p₂ := by ring

/-- `r ↦ glClampedField r p` is continuous for every `p : ℝ × ℝ`. -/
theorem continuous_glClampedField (p : ℝ × ℝ) : Continuous (fun r ↦ glClampedField r p) := by
  dsimp [glClampedField, glClampedRadius]
  refine Continuous.prodMk continuous_const ?_
  have hτ_ne : ∀ r : ℝ, max r glMatchRadius ≠ 0 := fun r ↦ (glClampedRadius_pos r).ne'
  have h1 : Continuous fun r : ℝ ↦ -(1 / max r glMatchRadius) * p.2 := by
    fun_prop (disch := exact hτ_ne)
  have h2 : Continuous fun r : ℝ ↦ (1 / max r glMatchRadius ^ 2) * p.1 :=
    (continuous_const.div (Continuous.pow (by fun_prop) 2)
      fun r ↦ pow_ne_zero 2 (hτ_ne r)).mul continuous_const
  exact ((h1.add h2).sub continuous_const).add continuous_const

/-- Global existence and uniqueness for the clamped forward ODE system `(u', v') = F(r, (u, v))`
passing through `glInitPair a` at `r = glMatchRadius`. -/
theorem existsUnique_glForwardPair (a : ℝ) :
    ∃! α : ℝ → ℝ × ℝ, α glMatchRadius = glInitPair a ∧
      ∀ r : ℝ, HasDerivAt α (glClampedField r (α r)) r :=
  _root_.ODE.existsUnique_hasDerivAt_of_lipschitzWith
    lipschitzWith_glClampedField continuous_glClampedField glMatchRadius (glInitPair a)

/-- Initial condition at `r₀`: `glForwardPair a glMatchRadius = glInitPair a`. -/
@[simp]
theorem glForwardPair_init (a : ℝ) : glForwardPair a glMatchRadius = glInitPair a :=
  _root_.ODE.timeDependentFlow_self glClampedField glMatchRadius (glInitPair a)

/-- `glForwardPair a` solves the clamped ODE everywhere on `ℝ`. -/
theorem hasDerivAt_glForwardPair (a r : ℝ) :
    HasDerivAt (glForwardPair a) (glClampedField r (glForwardPair a r)) r :=
  _root_.ODE.hasDerivAt_timeDependentFlow
    lipschitzWith_glClampedField continuous_glClampedField glMatchRadius (glInitPair a) r

private lemma hasDerivAt_glForwardPair_fst (a r : ℝ) :
    HasDerivAt (fun t ↦ (glForwardPair a t).1) (glForwardPair a r).2 r :=
  (hasDerivAt_glForwardPair a r).fst

private lemma hasDerivAt_glForwardPair_snd (a r : ℝ) :
    HasDerivAt (fun t ↦ (glForwardPair a t).2) (glClampedField r (glForwardPair a r)).2 r :=
  (hasDerivAt_glForwardPair a r).snd

/-- Value of `glShootingProfile` at `0`: `ρ̃_a(0) = 0`. -/
@[simp]
theorem glShootingProfile_zero (a : ℝ) : glShootingProfile a 0 = 0 := by
  simp [glShootingProfile, abs_zero, glMatchRadius_pos.le]

/-- Oddness of `glShootingProfile`: `ρ̃_a(-r) = -ρ̃_a(r)` for all `r : ℝ`. -/
@[simp]
theorem glShootingProfile_neg (a r : ℝ) :
    glShootingProfile a (-r) = -glShootingProfile a r := by
  by_cases hr : |r| ≤ glMatchRadius
  · simp [glShootingProfile, hr, glLocalProfile_neg]
  · simp only [glShootingProfile, abs_neg, hr, ↓reduceIte]
    rcases abs_cases r with ⟨_, _⟩ | ⟨_, _⟩
    · simp [show glMatchRadius < r by linarith,
        show ¬ (glMatchRadius < -r) by linarith [glMatchRadius_pos], neg_neg]
    · simp [show glMatchRadius < -r by linarith,
        show ¬ (glMatchRadius < r) by linarith [glMatchRadius_pos]]

/-- Agreement of `glShootingProfile a` with `glLocalProfile a` on `[-r₀, r₀]`. -/
theorem glShootingProfile_eqOn_loc (a : ℝ) :
    EqOn (glShootingProfile a) (glLocalProfile a) (Icc (-glMatchRadius) glMatchRadius) := by
  intro r hr; simp [glShootingProfile, abs_le.mpr hr]

private lemma glShootingProfile_eq_forward {a r : ℝ} (hr : glMatchRadius ≤ r) :
    glShootingProfile a r = (glForwardPair a r).1 := by
  rcases eq_or_lt_of_le hr with rfl | hgt
  · have habs : |glMatchRadius| ≤ glMatchRadius := by rw [abs_of_pos glMatchRadius_pos]
    simp only [glShootingProfile, habs, ↓reduceIte, glForwardPair_init, glInitPair,
      glLocalProfile_eq]
  · have habs : ¬ (|r| ≤ glMatchRadius) := by
      rw [not_le, abs_of_pos (glMatchRadius_pos.trans hgt)]; exact hgt
    simp [glShootingProfile, habs, hgt]

private lemma abs_glLocalProfile_lt_two {a r : ℝ} (ha : |a| ≤ 5) (hr : |r| ≤ glMatchRadius) :
    |glLocalProfile a r| < 2 := by
  have hs : |r ^ 2| ≤ 1 / 100 := by
    rw [abs_pow]; dsimp [glMatchRadius] at hr; nlinarith [abs_nonneg r]
  have hgs := abs_glSeries_le_twenty_thirds ha hs
  rw [glLocalProfile_eq, abs_mul]
  dsimp [glMatchRadius] at hr
  nlinarith [abs_nonneg (glSeries a (r ^ 2)), abs_nonneg r]

private lemma hasDerivAt_glShootingProfile_nonneg {a r : ℝ} (ha : |a| ≤ 5) (hr : 0 ≤ r) :
    HasDerivAt (glShootingProfile a)
      (if r ≤ glMatchRadius then
          glSeries a (r ^ 2) + 2 * r ^ 2 * deriv (glSeries a) (r ^ 2)
        else (glForwardPair a r).2) r := by
  rcases lt_trichotomy r glMatchRadius with hlt | rfl | hgt
  · have hr_abs : |r| < 1 / 5 := by
      rw [abs_of_nonneg hr]; exact hlt.trans glMatchRadius_lt_fifth
    have hnr : -glMatchRadius < r := by linarith [glMatchRadius_pos]
    have hev : glShootingProfile a =ᶠ[𝓝 r] glLocalProfile a := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hnr, hlt⟩] with u hu
      exact glShootingProfile_eqOn_loc a ⟨hu.1.le, hu.2.le⟩
    simpa [hlt.le] using (hasDerivAt_glLocalProfile ha hr_abs).congr_of_eventuallyEq hev
  · have hr_abs : |glMatchRadius| < 1 / 5 := by
      rw [abs_of_pos glMatchRadius_pos]; exact glMatchRadius_lt_fifth
    have hdL : HasDerivWithinAt (glShootingProfile a) (glInitPair a).2
        (Iic glMatchRadius) glMatchRadius := by
      have hd0 := (hasDerivAt_glLocalProfile ha hr_abs).hasDerivWithinAt.mono
        (subset_univ (Icc (-glMatchRadius) glMatchRadius))
      have hd1 := hd0.congr (glShootingProfile_eqOn_loc a)
        (glShootingProfile_eqOn_loc a ⟨by linarith [glMatchRadius_pos], le_rfl⟩)
      exact hd1.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Ioi (-glMatchRadius), isOpen_Ioi,
        show -glMatchRadius < glMatchRadius by linarith [glMatchRadius_pos],
        fun _ hu ↦ ⟨hu.1.le, hu.2⟩⟩)
    have hdR : HasDerivWithinAt (glShootingProfile a) (glInitPair a).2
        (Ici glMatchRadius) glMatchRadius := by
      have hd0 : HasDerivWithinAt (fun t ↦ (glForwardPair a t).1)
          (glForwardPair a glMatchRadius).2 (Ici glMatchRadius) glMatchRadius :=
        (hasDerivAt_glForwardPair_fst a glMatchRadius).hasDerivWithinAt
      simpa [glForwardPair_init] using hd0.congr (fun _ hu ↦ glShootingProfile_eq_forward hu)
        (glShootingProfile_eq_forward le_rfl)
    have hdU := hdL.union hdR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hdU
    simpa [le_rfl, glInitPair] using hdU
  · have hev : glShootingProfile a =ᶠ[𝓝 r] (fun u ↦ (glForwardPair a u).1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with u hu
      exact glShootingProfile_eq_forward hu.le
    simpa [not_le.mpr hgt] using (hasDerivAt_glForwardPair_fst a r).congr_of_eventuallyEq hev

/-- For `|a| ≤ 5`, `glShootingProfile a` is differentiable everywhere with piecewise-defined
derivative matching `glLocalProfile a` on `[-r₀, r₀]` and `(glForwardPair a ·).2` beyond `r₀`. -/
theorem hasDerivAt_glShootingProfile {a : ℝ} (ha : |a| ≤ 5) (r : ℝ) :
    HasDerivAt (glShootingProfile a)
      (if |r| ≤ glMatchRadius then
          glSeries a (r ^ 2) + 2 * r ^ 2 * deriv (glSeries a) (r ^ 2)
        else if glMatchRadius < r then (glForwardPair a r).2
        else (glForwardPair a (-r)).2) r := by
  rcases le_or_gt 0 r with hr | hr
  · have h := hasDerivAt_glShootingProfile_nonneg ha hr
    have habs : (|r| ≤ glMatchRadius) ↔ (r ≤ glMatchRadius) := by rw [abs_of_nonneg hr]
    by_cases hle : r ≤ glMatchRadius
    · simp only [habs.mpr hle, ↓reduceIte]; simpa [hle] using h
    · have hgt : glMatchRadius < r := lt_of_not_ge hle
      have hna : ¬ (|r| ≤ glMatchRadius) := fun hc ↦ hle (habs.mp hc)
      simp only [hna, ↓reduceIte, hgt]; simpa [hle] using h
  · have hcomp := ((hasDerivAt_glShootingProfile_nonneg ha (by linarith : 0 ≤ -r)).comp r
      (hasDerivAt_neg r)).neg
    have heq : (-glShootingProfile a ∘ Neg.neg) = glShootingProfile a :=
      funext fun u ↦ by simp [Function.comp_def]
    rw [heq] at hcomp
    refine hcomp.congr_deriv ?_
    have habs : (|r| ≤ glMatchRadius) ↔ (-r ≤ glMatchRadius) := by rw [abs_of_neg hr]
    by_cases hle : -r ≤ glMatchRadius
    · simp only [habs.mpr hle, ↓reduceIte, hle, neg_sq]; ring
    · have hna : ¬ (|r| ≤ glMatchRadius) := fun hc ↦ hle (habs.mp hc)
      have hngr : ¬ (glMatchRadius < r) := by linarith [glMatchRadius_pos]
      simp only [hna, ↓reduceIte, hngr, hle]; ring

/-- At `r = 0`, `HasDerivAt (glShootingProfile a) a 0` for `|a| ≤ 5`. -/
theorem hasDerivAt_glShootingProfile_zero {a : ℝ} (ha : |a| ≤ 5) :
    HasDerivAt (glShootingProfile a) a 0 := by
  simpa [abs_zero, glMatchRadius_pos.le, glSeries_zero] using hasDerivAt_glShootingProfile ha 0

/-- For `r ≥ r₀` and `|a| ≤ 5`, `deriv (glShootingProfile a) r = (glForwardPair a r).2`. -/
theorem deriv_glShootingProfile_eq_snd {a r : ℝ} (ha : |a| ≤ 5) (hr : glMatchRadius ≤ r) :
    deriv (glShootingProfile a) r = (glForwardPair a r).2 := by
  rw [(hasDerivAt_glShootingProfile ha r).deriv]
  rcases eq_or_lt_of_le hr with rfl | hgt
  · simp [abs_of_pos glMatchRadius_pos, glForwardPair_init, glInitPair]
  · have habs : ¬ (|r| ≤ glMatchRadius) := by
      rw [not_le, abs_of_pos (glMatchRadius_pos.trans hgt)]; exact hgt
    simp [habs, hgt]

/-- `glShootingProfile a` is `C¹` on `ℝ` for `|a| ≤ 5`. -/
theorem contDiff_one_glShootingProfile {a : ℝ} (ha : |a| ≤ 5) :
    ContDiff ℝ 1 (glShootingProfile a) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_glShootingProfile ha r).differentiableAt, ?_⟩
  let dloc : ℝ → ℝ := fun u ↦ glSeries a (u ^ 2) + 2 * u ^ 2 * deriv (glSeries a) (u ^ 2)
  have heq : deriv (glShootingProfile a) = fun r : ℝ ↦
      if |r| ≤ glMatchRadius then dloc r
      else if glMatchRadius < r then (glForwardPair a r).2
      else (glForwardPair a (-r)).2 := funext fun r ↦ (hasDerivAt_glShootingProfile ha r).deriv
  rw [heq, continuous_iff_continuousAt]; intro r
  have hcont_at_loc : ∀ y : ℝ, |y| < 1 / 5 → ContinuousAt dloc y := fun y hy ↦ by
    have hc1 : ContinuousOn (deriv (glLocalProfile a)) (Ioo (-(1 / 5 : ℝ)) (1 / 5)) :=
      ((contDiffOn_glLocalProfile ha).continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn
        (by simp)).congr fun u hu ↦ (derivWithin_of_isOpen isOpen_Ioo hu).symm
    refine (hc1.continuousAt (isOpen_Ioo.mem_nhds (abs_lt.mp hy))).congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hy)] with u hu
    exact (hasDerivAt_glLocalProfile ha (abs_lt.mpr hu)).deriv
  rcases lt_trichotomy |r| glMatchRadius with hlt | heq_abs | hgt
  · refine (hcont_at_loc r (hlt.trans glMatchRadius_lt_fifth)).congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hlt)] with u hu; simp [(abs_lt.mpr hu).le]
  · have hcont_loc := hcont_at_loc r (heq_abs ▸ glMatchRadius_lt_fifth)
    have hcont_pos : ContinuousAt (fun u : ℝ ↦ (glForwardPair a u).2) r :=
      (hasDerivAt_glForwardPair_snd a r).continuousAt
    have hcont_neg : ContinuousAt (fun u : ℝ ↦ (glForwardPair a (-u)).2) r :=
      (hasDerivAt_glForwardPair_snd a (-r)).continuousAt.comp continuous_neg.continuousAt
    rcases abs_cases r with ⟨habs, _⟩ | ⟨habs, _⟩
    · have hr_eq : r = glMatchRadius := habs ▸ heq_abs
      rw [hr_eq, continuousAt_iff_continuous_left'_right']
      refine ⟨ContinuousWithinAt.congr_of_eventuallyEq
          (by simpa [hr_eq] using hcont_loc.continuousWithinAt) ?_
          (by simp [abs_of_pos glMatchRadius_pos]),
        ContinuousWithinAt.congr_of_eventuallyEq
          (by simpa [hr_eq] using hcont_pos.continuousWithinAt) ?_
          (by simp [abs_of_pos glMatchRadius_pos, glForwardPair_init, glInitPair, dloc])⟩
      · filter_upwards [Ioc_mem_nhdsLT (by linarith [glMatchRadius_pos] :
            -glMatchRadius < glMatchRadius)] with u hu; simp [abs_le.mpr ⟨hu.1.le, hu.2⟩]
      · filter_upwards [Ioo_mem_nhdsGT (by dsimp [glMatchRadius]; norm_num :
            glMatchRadius < 1)] with u hu
        simp [show ¬ (|u| ≤ glMatchRadius) by
          rw [not_le, abs_of_pos (glMatchRadius_pos.trans hu.1)]; exact hu.1, hu.1]
    · have hr_eq : r = -glMatchRadius := by linarith
      rw [hr_eq, continuousAt_iff_continuous_left'_right']
      refine ⟨ContinuousWithinAt.congr_of_eventuallyEq
          (by simpa [hr_eq] using hcont_neg.continuousWithinAt) ?_
          (by simp [abs_neg, abs_of_pos glMatchRadius_pos, glForwardPair_init, glInitPair, dloc]),
        ContinuousWithinAt.congr_of_eventuallyEq
          (by simpa [hr_eq] using hcont_loc.continuousWithinAt) ?_
          (by simp [abs_neg, abs_of_pos glMatchRadius_pos])⟩
      · filter_upwards [Ioo_mem_nhdsLT (by dsimp [glMatchRadius]; norm_num :
            -1 < -glMatchRadius)] with u hu
        have hu' : u < -glMatchRadius := hu.2
        have hua : ¬ (|u| ≤ glMatchRadius) := by
          rw [not_le, abs_of_neg (by linarith [glMatchRadius_pos])]; linarith
        simp [hua, show ¬ (glMatchRadius < u) by linarith [glMatchRadius_pos]]
      · filter_upwards [Ico_mem_nhdsGT (by linarith [glMatchRadius_pos] :
            -glMatchRadius < glMatchRadius)] with u hu; simp [abs_le.mpr ⟨hu.1, hu.2.le⟩]
  · rcases abs_cases r with ⟨_, _⟩ | ⟨_, _⟩
    · refine (hasDerivAt_glForwardPair_snd a r).continuousAt.congr ?_
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith : glMatchRadius < r)] with u hu
      have hu' : glMatchRadius < u := hu
      have hua : ¬ (|u| ≤ glMatchRadius) := by
        rw [not_le, abs_of_pos (glMatchRadius_pos.trans hu')]; exact hu'
      simp only [hua, ↓reduceIte, hu']
    · refine ((hasDerivAt_glForwardPair_snd a (-r)).continuousAt.comp
        continuous_neg.continuousAt).congr ?_
      filter_upwards [isOpen_Iio.mem_nhds (by linarith : r < -glMatchRadius)] with u hu
      have hu' : u < -glMatchRadius := hu
      have hua : ¬ (|u| ≤ glMatchRadius) := by
        rw [not_le, abs_of_neg (by linarith [glMatchRadius_pos])]; linarith
      simp only [Function.comp_def, hua, ↓reduceIte,
        show ¬ (glMatchRadius < u) by linarith [glMatchRadius_pos]]

/-- Second derivative and clamped ODE for `glShootingProfile a` on `(0, +∞)`. -/
theorem hasDerivAt_deriv_glShootingProfile_pos {a r : ℝ} (ha : |a| ≤ 5) (hr : 0 < r) :
    HasDerivAt (deriv (glShootingProfile a))
      (-(1 / r) * deriv (glShootingProfile a) r + (1 / r ^ 2) * glShootingProfile a r -
        glShootingProfile a r + glClampCubic (glShootingProfile a r)) r := by
  rcases lt_trichotomy r glMatchRadius with hlt | rfl | hgt
  · have hr_abs : |r| < 1 / 5 := by rw [abs_of_pos hr]; exact hlt.trans glMatchRadius_lt_fifth
    have hev : deriv (glShootingProfile a) =ᶠ[𝓝 r] deriv (glLocalProfile a) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hr, hlt⟩] with u hu
      have hua : |u| ≤ glMatchRadius := by rw [abs_of_pos hu.1]; exact hu.2.le
      rw [(hasDerivAt_glShootingProfile ha u).deriv,
        (hasDerivAt_glLocalProfile ha (hua.trans_lt glMatchRadius_lt_fifth)).deriv]; simp [hua]
    have hloc_ode := (isGinzburgLandauVortexODE_iff _ _).mp
      (isGinzburgLandauVortexODE_glLocalProfile ha) r
      (Or.inr ⟨hr, hlt.trans glMatchRadius_lt_fifth⟩)
    refine ((hasDerivAt_deriv_glLocalProfile ha hr_abs).congr_of_eventuallyEq hev).congr_deriv ?_
    have hρ : glShootingProfile a r = glLocalProfile a r :=
      glShootingProfile_eqOn_loc a ⟨by linarith [glMatchRadius_pos], hlt.le⟩
    have hloc2 := abs_glLocalProfile_lt_two ha (by rw [abs_of_pos hr]; exact hlt.le)
    have hdd := (hasDerivAt_deriv_glLocalProfile ha hr_abs).deriv
    rw [hρ, hev.eq_of_nhds, glClampCubic_eq_pow hloc2.le]; linarith [hloc_ode.2.2.2]
  · have hr_abs : |glMatchRadius| < 1 / 5 := by
      rw [abs_of_pos glMatchRadius_pos]; exact glMatchRadius_lt_fifth
    have hloc2 := abs_glLocalProfile_lt_two ha (by rw [abs_of_pos glMatchRadius_pos])
    have hloc_ode := (isGinzburgLandauVortexODE_iff _ _).mp
      (isGinzburgLandauVortexODE_glLocalProfile ha) glMatchRadius
      (Or.inr ⟨glMatchRadius_pos, glMatchRadius_lt_fifth⟩)
    have hdd_val :
        6 * glMatchRadius * deriv (glSeries a) (glMatchRadius ^ 2) +
          4 * glMatchRadius ^ 3 * deriv (deriv (glSeries a)) (glMatchRadius ^ 2) =
        -(1 / glMatchRadius) * (glInitPair a).2 + (1 / glMatchRadius ^ 2) * (glInitPair a).1 -
          (glInitPair a).1 + glClampCubic (glInitPair a).1 := by
      have h1 := (hasDerivAt_deriv_glLocalProfile ha hr_abs).deriv
      have h2 : deriv (glLocalProfile a) glMatchRadius = (glInitPair a).2 :=
        (hasDerivAt_glLocalProfile ha hr_abs).deriv
      have h3 : glLocalProfile a glMatchRadius = (glInitPair a).1 := by
        rw [glLocalProfile_eq]; rfl
      rw [h1, h2, h3] at hloc_ode
      rw [← h3, glClampCubic_eq_pow hloc2.le, h3]; linarith [hloc_ode.2.2.2]
    have hdL : HasDerivWithinAt (deriv (glShootingProfile a))
        (-(1 / glMatchRadius) * (glInitPair a).2 + (1 / glMatchRadius ^ 2) * (glInitPair a).1 -
          (glInitPair a).1 + glClampCubic (glInitPair a).1)
        (Iic glMatchRadius) glMatchRadius := by
      have hev : EqOn (deriv (glShootingProfile a)) (deriv (glLocalProfile a))
          (Ioc (-glMatchRadius) glMatchRadius) := fun u hu ↦ by
        have hua : |u| ≤ glMatchRadius := abs_le.mpr ⟨hu.1.le, hu.2⟩
        rw [(hasDerivAt_glShootingProfile ha u).deriv,
          (hasDerivAt_glLocalProfile ha (hua.trans_lt glMatchRadius_lt_fifth)).deriv]; simp [hua]
      have hd0 := (hasDerivAt_deriv_glLocalProfile ha hr_abs).hasDerivWithinAt.mono
        (subset_univ (Ioc (-glMatchRadius) glMatchRadius))
      exact ((hd0.congr hev (hev ⟨by linarith [glMatchRadius_pos], le_rfl⟩)).mono_of_mem_nhdsWithin
        (Ioc_mem_nhdsLE (by linarith [glMatchRadius_pos]))).congr_deriv hdd_val
    have hdR : HasDerivWithinAt (deriv (glShootingProfile a))
        (-(1 / glMatchRadius) * (glInitPair a).2 + (1 / glMatchRadius ^ 2) * (glInitPair a).1 -
          (glInitPair a).1 + glClampCubic (glInitPair a).1)
        (Ici glMatchRadius) glMatchRadius := by
      have hd1 := ((hasDerivAt_glForwardPair_snd a glMatchRadius).hasDerivWithinAt
        (s := Ici glMatchRadius)).congr (fun _ hu ↦ deriv_glShootingProfile_eq_snd ha hu)
        (deriv_glShootingProfile_eq_snd ha le_rfl)
      refine hd1.congr_deriv ?_
      dsimp [glClampedField]; rw [glForwardPair_init, glClampedRadius_eq_self le_rfl]
    have hdU := hdL.union hdR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hdU
    refine hdU.congr_deriv ?_
    rw [deriv_glShootingProfile_eq_snd ha le_rfl, glShootingProfile_eq_forward le_rfl,
      glForwardPair_init]
  · have hev : deriv (glShootingProfile a) =ᶠ[𝓝 r] (fun u ↦ (glForwardPair a u).2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with u hu
      exact deriv_glShootingProfile_eq_snd ha hu.le
    refine ((hasDerivAt_glForwardPair_snd a r).congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp [glClampedField]; rw [glClampedRadius_eq_self hgt.le,
      deriv_glShootingProfile_eq_snd ha hgt.le, glShootingProfile_eq_forward hgt.le]

/-- `glShootingProfile a` is `C²` on `(0, +∞)` for `|a| ≤ 5`. -/
theorem contDiffOn_two_glShootingProfile {a : ℝ} (ha : |a| ≤ 5) :
    ContDiffOn ℝ 2 (glShootingProfile a) (Ioi 0) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun r _ ↦ (hasDerivAt_glShootingProfile ha r).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [show ((1 : ℕ∞) : WithTop ℕ∞) = (0 : ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun r hr ↦
    (hasDerivAt_deriv_glShootingProfile_pos ha hr).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [show ((0 : ℕ∞) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
  refine ContinuousOn.congr ?_ (fun r hr ↦ (hasDerivAt_deriv_glShootingProfile_pos ha hr).deriv)
  have hc0 : ContinuousOn (glShootingProfile a) (Ioi 0) :=
    (contDiff_one_glShootingProfile ha).continuous.continuousOn
  have hc1 : ContinuousOn (deriv (glShootingProfile a)) (Ioi 0) :=
    ((contDiff_one_glShootingProfile ha).continuous_deriv (by norm_num)).continuousOn
  exact ((((continuousOn_const.div continuousOn_id fun _ hr ↦ ne_of_gt hr).neg.mul hc1).add
    ((continuousOn_const.div (continuousOn_id.pow 2) fun _ hr ↦
      pow_ne_zero 2 (ne_of_gt hr)).mul hc0)).sub hc0).add
    ((by unfold glClampCubic; fun_prop : Continuous glClampCubic).comp_continuousOn hc0)

/-- Clamped ODE identity for `glShootingProfile a` on `(0, +∞)`. -/
theorem glShootingProfile_clamped_ode {a r : ℝ} (ha : |a| ≤ 5) (hr : 0 < r) :
    deriv (deriv (glShootingProfile a)) r + (1 / r) * deriv (glShootingProfile a) r -
      (1 / r ^ 2) * glShootingProfile a r + glShootingProfile a r -
      glClampCubic (glShootingProfile a r) = 0 := by
  rw [(hasDerivAt_deriv_glShootingProfile_pos ha hr).deriv]; ring

/-- If `|glShootingProfile a r| ≤ 2` on `I ⊆ (0, +∞)`, clamping is inactive and
`glShootingProfile a` solves the unclamped radial degree-one Ginzburg--Landau ODE on `I`. -/
theorem isGinzburgLandauVortexODE_glShootingProfile_of_abs_le_two {a : ℝ} (ha : |a| ≤ 5)
    {I : Set ℝ} (hI : I ⊆ Ioi 0) (hle : ∀ r ∈ I, |glShootingProfile a r| ≤ 2) :
    IsGinzburgLandauVortexODE (glShootingProfile a) I := by
  intro r hr; have hr_pos : 0 < r := hI hr
  refine ⟨hr_pos.ne', (hasDerivAt_glShootingProfile ha r).differentiableAt,
    (hasDerivAt_deriv_glShootingProfile_pos ha hr_pos).differentiableAt, ?_⟩
  have hode := glShootingProfile_clamped_ode ha hr_pos
  rw [glClampCubic_eq_pow (hle r hr)] at hode; linarith

/-- Uniform Grönwall continuous dependence on `a ∈ [0, 5]` over `[0, R]`. -/
theorem exists_glShootingProfile_lipschitz {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a b : ℝ}, a ∈ Icc 0 5 → b ∈ Icc 0 5 → ∀ r ∈ Icc 0 R,
      |glShootingProfile a r - glShootingProfile b r| +
        |deriv (glShootingProfile a) r - deriv (glShootingProfile b) r| ≤ K * |a - b| := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_glSeries_lipschitz
  refine ⟨2 * C₀ * Real.exp (123 * R), by positivity, fun {a b} ha hb r hr ↦ ?_⟩
  have ha5 : |a| ≤ 5 := abs_le.mpr ⟨by linarith [ha.1], ha.2⟩
  have hb5 : |b| ≤ 5 := abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
  have hloc : ∀ s ∈ Icc (0 : ℝ) glMatchRadius,
      |glShootingProfile a s - glShootingProfile b s| ≤ glMatchRadius * C₀ * |a - b| ∧
      |deriv (glShootingProfile a) s - deriv (glShootingProfile b) s| ≤ C₀ * |a - b| := by
    intro s hs
    have hs_abs : |s| ≤ glMatchRadius := abs_le.mpr ⟨by linarith [hs.1, glMatchRadius_pos], hs.2⟩
    have hs2 : |s ^ 2| ≤ 1 / 100 := by
      rw [abs_pow]; dsimp [glMatchRadius] at hs_abs; nlinarith [abs_nonneg s]
    have hgs := hC₀ ha5 hb5 hs2
    have ha_s := glShootingProfile_eqOn_loc a ⟨by linarith [hs.1, glMatchRadius_pos], hs.2⟩
    have hb_s := glShootingProfile_eqOn_loc b ⟨by linarith [hs.1, glMatchRadius_pos], hs.2⟩
    have hda_s : deriv (glShootingProfile a) s =
        glSeries a (s ^ 2) + 2 * s ^ 2 * deriv (glSeries a) (s ^ 2) := by
      rw [(hasDerivAt_glShootingProfile ha5 s).deriv]; simp [hs_abs]
    have hdb_s : deriv (glShootingProfile b) s =
        glSeries b (s ^ 2) + 2 * s ^ 2 * deriv (glSeries b) (s ^ 2) := by
      rw [(hasDerivAt_glShootingProfile hb5 s).deriv]; simp [hs_abs]
    constructor
    · rw [ha_s, hb_s, glLocalProfile_eq, glLocalProfile_eq, ← mul_sub, abs_mul, abs_of_nonneg hs.1]
      have hgs1 : |glSeries a (s ^ 2) - glSeries b (s ^ 2)| ≤ C₀ * |a - b| := by
        linarith [abs_nonneg (deriv (glSeries a) (s ^ 2) - deriv (glSeries b) (s ^ 2))]
      calc s * |glSeries a (s ^ 2) - glSeries b (s ^ 2)|
          ≤ glMatchRadius * (C₀ * |a - b|) :=
            mul_le_mul hs.2 hgs1 (abs_nonneg _) glMatchRadius_pos.le
        _ = glMatchRadius * C₀ * |a - b| := by ring
    · rw [hda_s, hdb_s]
      have h2s : 2 * s ^ 2 ≤ 1 := by dsimp [glMatchRadius] at hs; nlinarith [hs.1, hs.2]
      rw [show (glSeries a (s ^ 2) + 2 * s ^ 2 * deriv (glSeries a) (s ^ 2)) -
            (glSeries b (s ^ 2) + 2 * s ^ 2 * deriv (glSeries b) (s ^ 2)) =
            (glSeries a (s ^ 2) - glSeries b (s ^ 2)) +
            2 * s ^ 2 * (deriv (glSeries a) (s ^ 2) - deriv (glSeries b) (s ^ 2)) by ring]
      have htri := abs_add_le (glSeries a (s ^ 2) - glSeries b (s ^ 2))
        (2 * s ^ 2 * (deriv (glSeries a) (s ^ 2) - deriv (glSeries b) (s ^ 2)))
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * s ^ 2)] at htri
      linarith [mul_le_mul_of_nonneg_right h2s
        (abs_nonneg (deriv (glSeries a) (s ^ 2) - deriv (glSeries b) (s ^ 2)))]
  have h1R : 1 ≤ Real.exp (123 * R) := Real.one_le_exp (by positivity)
  rcases le_or_gt r glMatchRadius with hr_le | hr_gt
  · have hpair := hloc r ⟨hr.1, hr_le⟩
    have h0 : 1 + glMatchRadius ≤ 2 * Real.exp (123 * R) := by dsimp [glMatchRadius]; linarith
    calc _ ≤ (1 + glMatchRadius) * (C₀ * |a - b|) := by linarith [hpair.1, hpair.2]
      _ ≤ (2 * Real.exp (123 * R)) * (C₀ * |a - b|) := by gcongr
      _ = 2 * C₀ * Real.exp (123 * R) * |a - b| := by ring
  · have hinit := hloc glMatchRadius ⟨glMatchRadius_pos.le, le_rfl⟩
    let ψ : ℝ → ℝ × ℝ := fun t ↦ glForwardPair a t - glForwardPair b t
    have hψ_init : ‖ψ glMatchRadius‖ ≤ C₀ * |a - b| := by
      refine max_le ?_ ?_
      · change ‖(glForwardPair a glMatchRadius).1 - (glForwardPair b glMatchRadius).1‖ ≤
            C₀ * |a - b|
        rw [Real.norm_eq_abs, ← glShootingProfile_eq_forward le_rfl,
          ← glShootingProfile_eq_forward le_rfl]
        exact hinit.1.trans (by dsimp [glMatchRadius]; nlinarith [abs_nonneg (a - b), hC₀_pos])
      · change ‖(glForwardPair a glMatchRadius).2 - (glForwardPair b glMatchRadius).2‖ ≤
            C₀ * |a - b|
        rw [Real.norm_eq_abs, ← deriv_glShootingProfile_eq_snd ha5 le_rfl,
          ← deriv_glShootingProfile_eq_snd hb5 le_rfl]; exact hinit.2
    have hψ_lip : ∀ t ∈ Ico glMatchRadius R,
        ‖glClampedField t (glForwardPair a t) - glClampedField t (glForwardPair b t)‖ ≤
          (123 : ℝ) * ‖ψ t‖ + 0 := fun t _ ↦ by
      rw [add_zero]; change ‖glClampedField t (glForwardPair a t) -
        glClampedField t (glForwardPair b t)‖ ≤ (123 : ℝ) * ‖glForwardPair a t - glForwardPair b t‖
      rw [← dist_eq_norm, ← dist_eq_norm]
      simpa using (lipschitzWith_glClampedField t).dist_le_mul
        (glForwardPair a t) (glForwardPair b t)
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      (fun t _ ↦ ((hasDerivAt_glForwardPair a t).sub
        (hasDerivAt_glForwardPair b t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hasDerivAt_glForwardPair a t).sub
        (hasDerivAt_glForwardPair b t)).hasDerivWithinAt)
      hψ_init hψ_lip r ⟨hr_gt.le, hr.2⟩
    rw [gronwallBound_ε0] at hgron
    have hexp_le : Real.exp (123 * (r - glMatchRadius)) ≤ Real.exp (123 * R) :=
      Real.exp_le_exp.mpr (by nlinarith [hr.2, glMatchRadius_pos])
    have hbd : ‖ψ r‖ ≤ C₀ * Real.exp (123 * R) * |a - b| :=
      (hgron.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))).trans_eq (by ring)
    have h1 : |glShootingProfile a r - glShootingProfile b r| ≤
        C₀ * Real.exp (123 * R) * |a - b| := by
      rw [glShootingProfile_eq_forward hr_gt.le, glShootingProfile_eq_forward hr_gt.le]
      exact (le_max_left _ _ : ‖(ψ r).1‖ ≤ ‖ψ r‖).trans hbd
    have h2 : |deriv (glShootingProfile a) r - deriv (glShootingProfile b) r| ≤
        C₀ * Real.exp (123 * R) * |a - b| := by
      rw [deriv_glShootingProfile_eq_snd ha5 hr_gt.le, deriv_glShootingProfile_eq_snd hb5 hr_gt.le]
      exact (le_max_right _ _ : ‖(ψ r).2‖ ≤ ‖ψ r‖).trans hbd
    linarith

end ClampedFlow

end PaperLib.ODE
