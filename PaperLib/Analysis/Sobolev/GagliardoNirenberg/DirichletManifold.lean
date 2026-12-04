/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.GagliardoNirenberg
public import PaperLib.Analysis.Sobolev.SharpSobolev.StereoPullback
public import PaperLib.Geometry.Diffeomorphism.Basic
public import PaperLib.Geometry.Riemannian.ClosedBallMetric
public import PaperLib.Geometry.Riemannian.DirichletBuckling
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import TauCeti.Analysis.Normed.Lp.GraphDomain
public import TauCeti.Analysis.PDE.Yamabe.Bubble.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Geometry.Riemannian.BoundaryGreenSobolev
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dirichlet Gagliardo--Nirenberg (Weinstein) Functional on Compact Manifolds with Boundary

Canonical Dirichlet Gagliardo--Nirenberg (Weinstein) variational framework under standard Lean
axioms on smooth Riemannian manifolds with boundary `(M, g)` modeled on `𝓡∂ (n + 1)`, flat
Euclidean space `ℝ^d`, and the flat half-space `ℝ^d_+`.
-/

public section

noncomputable section

open Bundle MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.Manifold TauCeti.Yamabe
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace GagliardoNirenberg

/-! ### Section 1: Admissible Exponents, Scaling Identities, and Lebesgue Interpolation -/

/-- Subcritical nonlinearity exponent (including the Sobolev critical endpoint when `d ≥ 3`). -/
def IsSubcriticalExp (d : ℕ) (p : ℝ) : Prop :=
  1 < p ∧ (3 ≤ d → p ≤ ((d : ℝ) + 2) / ((d : ℝ) - 2))

/-- Definitional unfolding of `IsSubcriticalExp`. -/
theorem isSubcriticalExp_def (d : ℕ) (p : ℝ) :
    IsSubcriticalExp d p = (1 < p ∧ (3 ≤ d → p ≤ ((d : ℝ) + 2) / ((d : ℝ) - 2))) := by
  rw [IsSubcriticalExp]

/-- Characterization of `IsSubcriticalExp`. -/
@[simp] theorem isSubcriticalExp_iff (d : ℕ) (p : ℝ) :
    IsSubcriticalExp d p ↔ 1 < p ∧ (3 ≤ d → p ≤ ((d : ℝ) + 2) / ((d : ℝ) - 2)) := by
  rw [IsSubcriticalExp]

/-- Strictly subcritical nonlinearity exponent in dimension `d`. -/
def IsStrictlySubcriticalExp (d : ℕ) (p : ℝ) : Prop :=
  1 < p ∧ (3 ≤ d → p < ((d : ℝ) + 2) / ((d : ℝ) - 2))

/-- Definitional unfolding of `IsStrictlySubcriticalExp`. -/
theorem isStrictlySubcriticalExp_def (d : ℕ) (p : ℝ) :
    IsStrictlySubcriticalExp d p = (1 < p ∧ (3 ≤ d → p < ((d : ℝ) + 2) / ((d : ℝ) - 2))) := by
  rw [IsStrictlySubcriticalExp]

/-- Characterization of `IsStrictlySubcriticalExp`. -/
@[simp] theorem isStrictlySubcriticalExp_iff (d : ℕ) (p : ℝ) :
    IsStrictlySubcriticalExp d p ↔ 1 < p ∧ (3 ≤ d → p < ((d : ℝ) + 2) / ((d : ℝ) - 2)) := by
  rw [IsStrictlySubcriticalExp]

/-- Strict subcriticality implies subcriticality. -/
theorem IsStrictlySubcriticalExp.isSubcriticalExp {d : ℕ} {p : ℝ}
    (hp : IsStrictlySubcriticalExp d p) : IsSubcriticalExp d p := by
  rw [isSubcriticalExp_iff]; rw [isStrictlySubcriticalExp_iff] at hp
  exact ⟨hp.1, fun hd ↦ (hp.2 hd).le⟩

/-- The `L²`-mass Weinstein exponent `α(d, p) = 2 - (d - 2)(p - 1) / 2`. -/
def gnAlpha (d : ℕ) (p : ℝ) : ℝ := 2 - ((d : ℝ) - 2) * (p - 1) / 2

/-- Definitional unfolding of `gnAlpha`. -/
theorem gnAlpha_def (d : ℕ) (p : ℝ) :
    gnAlpha d p = 2 - ((d : ℝ) - 2) * (p - 1) / 2 := by rw [gnAlpha]

/-- The gradient Weinstein exponent `β(d, p) = d(p - 1) / 2`. -/
def gnBeta (d : ℕ) (p : ℝ) : ℝ := (d : ℝ) * (p - 1) / 2

/-- Definitional unfolding of `gnBeta`. -/
theorem gnBeta_def (d : ℕ) (p : ℝ) : gnBeta d p = (d : ℝ) * (p - 1) / 2 := by rw [gnBeta]

/-- The Gagliardo--Nirenberg interpolation parameter `θ(d, p) = β(d, p) / (p + 1)`. -/
def gnTheta (d : ℕ) (p : ℝ) : ℝ := gnBeta d p / (p + 1)

/-- Definitional unfolding of `gnTheta`. -/
theorem gnTheta_def (d : ℕ) (p : ℝ) : gnTheta d p = gnBeta d p / (p + 1) := by rw [gnTheta]

/-- Homogeneity balance: `α(d, p) + β(d, p) = p + 1`. -/
theorem gnAlpha_add_gnBeta (d : ℕ) (p : ℝ) : gnAlpha d p + gnBeta d p = p + 1 := by
  rw [gnAlpha_def, gnBeta_def]; ring

/-- Positivity of `β(d, p)` for `d ≥ 1` and `p > 1`. -/
theorem gnBeta_pos {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 1 < p) : 0 < gnBeta d p := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  rw [gnBeta_def]; positivity

private lemma cast_sub_two_pos {d : ℕ} (hd : 3 ≤ d) : (0 : ℝ) < (d : ℝ) - 2 := by
  linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd]

private lemma cast_sub_two_nonpos {d : ℕ} (hd : ¬ 3 ≤ d) : (d : ℝ) - 2 ≤ 0 := by
  linarith [show (d : ℝ) ≤ 2 by exact_mod_cast (show d ≤ 2 by omega)]

/-- Nonnegativity of `α(d, p)` for every subcritical exponent `p`. -/
theorem gnAlpha_nonneg {d : ℕ} {p : ℝ} (hp : IsSubcriticalExp d p) : 0 ≤ gnAlpha d p := by
  rw [isSubcriticalExp_iff] at hp; rw [gnAlpha_def]
  by_cases hd : 3 ≤ d
  · linarith [(le_div_iff₀ (cast_sub_two_pos hd)).mp (hp.2 hd)]
  · linarith [mul_nonpos_of_nonpos_of_nonneg (cast_sub_two_nonpos hd) (show 0 ≤ p - 1 by linarith)]

/-- Strict positivity of `α(d, p)` for every strictly subcritical exponent `p`. -/
theorem gnAlpha_pos {d : ℕ} {p : ℝ} (hp : IsStrictlySubcriticalExp d p) : 0 < gnAlpha d p := by
  rw [isStrictlySubcriticalExp_iff] at hp; rw [gnAlpha_def]
  by_cases hd : 3 ≤ d
  · linarith [(lt_div_iff₀ (cast_sub_two_pos hd)).mp (hp.2 hd)]
  · linarith [mul_nonpos_of_nonpos_of_nonneg (cast_sub_two_nonpos hd) (show 0 ≤ p - 1 by linarith)]

/-- At the critical exponent `p = (d + 2) / (d - 2)` (`d ≥ 3`), `α(d, p) = 0`. -/
theorem gnAlpha_critical {d : ℕ} (hd : 3 ≤ d) :
    gnAlpha d (((d : ℝ) + 2) / ((d : ℝ) - 2)) = 0 := by
  rw [gnAlpha_def]; field_simp [(cast_sub_two_pos hd).ne']; ring

/-- At the critical exponent `p = (d + 2) / (d - 2)` (`d ≥ 3`), `β(d, p) = 2d / (d - 2)`. -/
theorem gnBeta_critical {d : ℕ} (hd : 3 ≤ d) :
    gnBeta d (((d : ℝ) + 2) / ((d : ℝ) - 2)) = criticalExponent d := by
  rw [gnBeta_def, criticalExponent_def]; field_simp [(cast_sub_two_pos hd).ne']; ring

/-- At the critical exponent `p = (d + 2) / (d - 2)` (`d ≥ 3`), `p + 1 = 2d / (d - 2)`. -/
theorem critical_add_one {d : ℕ} (hd : 3 ≤ d) :
    ((d : ℝ) + 2) / ((d : ℝ) - 2) + 1 = criticalExponent d := by
  rw [criticalExponent_def]; field_simp [(cast_sub_two_pos hd).ne']; ring

/-- Relation `θ(d, p) * (p + 1) = β(d, p)`. -/
theorem gnTheta_mul_add_one {d : ℕ} {p : ℝ} (hp : p + 1 ≠ 0) :
    gnTheta d p * (p + 1) = gnBeta d p := by rw [gnTheta_def, div_mul_cancel₀ _ hp]

/-- Relation `(1 - θ(d, p)) * (p + 1) = α(d, p)`. -/
theorem one_sub_gnTheta_mul_add_one {d : ℕ} {p : ℝ} (hp : p + 1 ≠ 0) :
    (1 - gnTheta d p) * (p + 1) = gnAlpha d p := by
  linarith [gnAlpha_add_gnBeta d p, gnTheta_mul_add_one (d := d) hp]

/-- Positivity of `θ(d, p)` for `d ≥ 1` and `p > 1`. -/
theorem gnTheta_pos {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 1 < p) : 0 < gnTheta d p := by
  rw [gnTheta_def]; exact div_pos (gnBeta_pos hd hp) (by linarith)

/-- Upper bound `θ(d, p) ≤ 1` for subcritical exponents. -/
theorem gnTheta_le_one {d : ℕ} {p : ℝ} (hp : IsSubcriticalExp d p) : gnTheta d p ≤ 1 := by
  have hp1 : 0 < p + 1 := by rw [isSubcriticalExp_iff] at hp; linarith [hp.1]
  rw [gnTheta_def, div_le_one hp1]; linarith [gnAlpha_nonneg hp, gnAlpha_add_gnBeta d p]

/-- Strict upper bound `θ(d, p) < 1` for strictly subcritical exponents. -/
theorem gnTheta_lt_one {d : ℕ} {p : ℝ} (hp : IsStrictlySubcriticalExp d p) : gnTheta d p < 1 := by
  have hp1 : 0 < p + 1 := by rw [isStrictlySubcriticalExp_iff] at hp; linarith [hp.1]
  rw [gnTheta_def, div_lt_one hp1]; linarith [gnAlpha_pos hp, gnAlpha_add_gnBeta d p]

/-- At the critical exponent (`d ≥ 3`), `θ(d, (d + 2) / (d - 2)) = 1`. -/
theorem gnTheta_critical {d : ℕ} (hd : 3 ≤ d) :
    gnTheta d (((d : ℝ) + 2) / ((d : ℝ) - 2)) = 1 := by
  rw [gnTheta_def, gnBeta_critical hd, critical_add_one hd]
  exact div_self (criticalExponent_pos (by omega)).ne'

/-- Coincidence of `gnTheta d p` with `MeasureTheory.gagliardoNirenbergExponent d (p + 1) 2 2`. -/
theorem gnTheta_eq_gagliardoNirenbergExponent {d : ℕ} {p : ℝ} (hp : p + 1 ≠ 0) :
    gnTheta d p = MeasureTheory.gagliardoNirenbergExponent d (p + 1) 2 2 := by
  have hden : (d : ℝ) * 2 - 2 * ((d : ℝ) - 2) ≠ 0 := by ring_nf; norm_num
  rw [gnTheta_def, gnBeta_def, MeasureTheory.gagliardoNirenbergExponent_of_ne hp two_ne_zero hden]
  field_simp [hp]; ring

/-- Reciprocal interpolation identity between `L²` and `L^{2*}` (`d ≥ 3`):
`1 / (p + 1) = (1 - θ(d, p)) / 2 + θ(d, p) / 2*`. -/
theorem inv_add_one_eq_gnTheta_interp {d : ℕ} {p : ℝ} (hd : 3 ≤ d) (hp : p + 1 ≠ 0) :
    1 / (p + 1) = (1 - gnTheta d p) / 2 + gnTheta d p / criticalExponent d := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd2 := (cast_sub_two_pos hd).ne'
  rw [gnTheta_def, gnBeta_def, criticalExponent_def]; field_simp [hp, hd0, hd2]; ring

private lemma memLp_abs_rpow_of_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (hu : AEStronglyMeasurable u μ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hur : Integrable (fun x ↦ |u x| ^ r) μ) :
    MemLp (fun x ↦ |u x| ^ a) (ENNReal.ofReal (r / a)) μ := by
  have hs : 0 < r / a := div_pos hr ha
  refine (integrable_norm_rpow_iff (hu.norm.aemeasurable.pow_const a).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top).mp ?_
  have hfun : (fun x ↦ ‖‖u x‖ ^ a‖ ^ (ENNReal.ofReal (r / a)).toReal) = fun x ↦ |u x| ^ r := by
    ext x; simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) a),
      ENNReal.toReal_ofReal hs.le, ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ ha.ne']
  rwa [hfun]

/-- General Hölder--Lebesgue interpolation inequality on any measure space `(X, μ)`:
`∫ |u|^q ≤ (∫ |u|^2)^((1 - θ) * q / 2) * (∫ |u|^r)^(θ * q / r)`. -/
theorem integral_abs_rpow_le_interp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (hu : AEStronglyMeasurable u μ) {q r θ : ℝ}
    (hq : 2 ≤ q) (hqr : q ≤ r) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hinterp : 1 / q = (1 - θ) / 2 + θ / r)
    (hu2 : Integrable (fun x ↦ |u x| ^ (2 : ℝ)) μ) (hur : Integrable (fun x ↦ |u x| ^ r) μ) :
    ∫ x, |u x| ^ q ∂μ ≤
      (∫ x, |u x| ^ (2 : ℝ) ∂μ) ^ ((1 - θ) * q / 2) * (∫ x, |u x| ^ r ∂μ) ^ (θ * q / r) := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  by_cases hθz : θ = 0
  · subst hθz; have h1 : 1 / q = 1 / 2 := by simpa using hinterp
    have hq2 : q = 2 := by field_simp [hq0.ne'] at h1; linarith
    subst hq2; simp
  · by_cases hθo : θ = 1
    · subst hθo; have h1 : 1 / q = 1 / r := by simpa using hinterp
      have hqeq : q = r := by field_simp [hq0.ne', hr0.ne'] at h1; linarith
      subst hqeq; simp [div_self hq0.ne']
    · set a : ℝ := (1 - θ) * q; set b : ℝ := θ * q
      have ha : 0 < a := mul_pos (sub_pos.mpr (lt_of_le_of_ne hθ1 hθo)) hq0
      have hb : 0 < b := mul_pos (lt_of_le_of_ne hθ0 (Ne.symm hθz)) hq0
      have hsum_inv : (2 / a)⁻¹ + (r / b)⁻¹ = 1 := by
        have h1 := congrArg (q * ·) hinterp; rw [mul_one_div_cancel hq0.ne'] at h1
        have h2 : a / 2 + b / r = q * ((1 - θ) / 2 + θ / r) := by dsimp only [a, b]; ring
        simpa [inv_div] using h2.trans h1.symm
      have hs₁_gt : 1 < 2 / a := (inv_lt_one_iff₀.mp
        (by linarith [inv_pos.mpr (div_pos hr0 hb)])).resolve_left (not_le.mpr (div_pos two_pos ha))
      have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
        (Real.holderConjugate_iff.mpr ⟨hs₁_gt, hsum_inv⟩)
        (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg (u x)) a)
        (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg (u x)) b)
        (memLp_abs_rpow_of_integrable hu ha two_pos hu2)
        (memLp_abs_rpow_of_integrable hu hb hr0 hur)
      have hfg : ∀ x, |u x| ^ a * |u x| ^ b = |u x| ^ q := fun x ↦ by
        by_cases hux : |u x| = 0
        · rw [hux, Real.zero_rpow ha.ne', Real.zero_rpow hb.ne', Real.zero_rpow hq0.ne', mul_zero]
        · rw [← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hux))]
          congr 1; dsimp only [a, b]; ring
      simpa only [hfg, ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ ha.ne',
        mul_div_cancel₀ _ hb.ne', one_div_div] using hholder

/-- Norm form of Hölder--Lebesgue interpolation:
`(∫ |u|^q)^(1 / q) ≤ (∫ |u|^2)^((1 - θ) / 2) * (∫ |u|^r)^(θ / r)`. -/
theorem integral_abs_rpow_rpow_le_interp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (hu : AEStronglyMeasurable u μ) {q r θ : ℝ}
    (hq : 2 ≤ q) (hqr : q ≤ r) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hinterp : 1 / q = (1 - θ) / 2 + θ / r)
    (hu2 : Integrable (fun x ↦ |u x| ^ (2 : ℝ)) μ) (hur : Integrable (fun x ↦ |u x| ^ r) μ) :
    (∫ x, |u x| ^ q ∂μ) ^ (1 / q) ≤
      (∫ x, |u x| ^ (2 : ℝ) ∂μ) ^ ((1 - θ) / 2) * (∫ x, |u x| ^ r ∂μ) ^ (θ / r) := by
  have hq0 : 0 < q := by linarith
  have h2_nn : 0 ≤ ∫ x, |u x| ^ (2 : ℝ) ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) (2 : ℝ)
  have hr_nn : 0 ≤ ∫ x, |u x| ^ r ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r
  have hpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
    (integral_abs_rpow_le_interp hu hq hqr hθ0 hθ1 hinterp hu2 hur)
    (by positivity : (0 : ℝ) ≤ 1 / q)
  rw [Real.mul_rpow (Real.rpow_nonneg h2_nn _) (Real.rpow_nonneg hr_nn _),
    ← Real.rpow_mul h2_nn, ← Real.rpow_mul hr_nn] at hpow
  rwa [show (1 - θ) * q / 2 * (1 / q) = (1 - θ) / 2 by field_simp [hq0.ne'],
    show θ * q / r * (1 / q) = θ / r by field_simp [hq0.ne']] at hpow

/-- Specialization to Weinstein exponents between `2` and `2* = criticalExponent d` (`d ≥ 3`). -/
theorem integral_abs_rpow_add_one_le_critical {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (hu : AEStronglyMeasurable u μ) {d : ℕ} {p : ℝ}
    (hd : 3 ≤ d) (hp : IsSubcriticalExp d p) (hu2 : Integrable (fun x ↦ |u x| ^ (2 : ℝ)) μ)
    (huc : Integrable (fun x ↦ |u x| ^ criticalExponent d) μ) :
    ∫ x, |u x| ^ (p + 1) ∂μ ≤
      (∫ x, |u x| ^ (2 : ℝ) ∂μ) ^ (gnAlpha d p / 2) *
        (∫ x, |u x| ^ criticalExponent d ∂μ) ^ (gnBeta d p / criticalExponent d) := by
  have hp' := (isSubcriticalExp_iff d p).mp hp
  have hp1_pos : 0 < p + 1 := by linarith [hp'.1]
  have hqr : p + 1 ≤ criticalExponent d := by rw [← critical_add_one hd]; linarith [hp'.2 hd]
  have h := integral_abs_rpow_le_interp hu (by linarith [hp'.1]) hqr
    (gnTheta_pos (by omega) hp'.1).le (gnTheta_le_one hp)
    (inv_add_one_eq_gnTheta_interp hd hp1_pos.ne') hu2 huc
  rwa [one_sub_gnTheta_mul_add_one hp1_pos.ne', gnTheta_mul_add_one hp1_pos.ne'] at h

private lemma div_mul_rpow_cancel {d : ℕ} {p c N M D : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    (c ^ (p + 1) * N) / ((c * M) ^ gnAlpha d p * (c * D) ^ gnBeta d p) =
      N / (M ^ gnAlpha d p * D ^ gnBeta d p) := by
  rw [Real.mul_rpow hc.le hM, Real.mul_rpow hc.le hD]
  have h : (c ^ gnAlpha d p * M ^ gnAlpha d p) * (c ^ gnBeta d p * D ^ gnBeta d p) =
      c ^ (p + 1) * (M ^ gnAlpha d p * D ^ gnBeta d p) := by
    rw [← gnAlpha_add_gnBeta d p, Real.rpow_add hc]; ring
  rw [h, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc _).ne']

private lemma div_mul_rpow_half_cancel {d : ℕ} {p c N M D : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hD : 0 ≤ D) :
    (c ^ (p + 1) * N) /
      ((c ^ (2 : ℝ) * M) ^ (gnAlpha d p / 2) * (c ^ (2 : ℝ) * D) ^ (gnBeta d p / 2)) =
    N / (M ^ (gnAlpha d p / 2) * D ^ (gnBeta d p / 2)) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hc.le _) hM, Real.mul_rpow (Real.rpow_nonneg hc.le _) hD,
    ← Real.rpow_mul hc.le, ← Real.rpow_mul hc.le,
    show (2 : ℝ) * (gnAlpha d p / 2) = gnAlpha d p by ring,
    show (2 : ℝ) * (gnBeta d p / 2) = gnBeta d p by ring]
  have h : (c ^ gnAlpha d p * M ^ (gnAlpha d p / 2)) * (c ^ gnBeta d p * D ^ (gnBeta d p / 2)) =
      c ^ (p + 1) * (M ^ (gnAlpha d p / 2) * D ^ (gnBeta d p / 2)) := by
    rw [← gnAlpha_add_gnBeta d p, Real.rpow_add hc]; ring
  rw [h, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc _).ne']

private lemma weinstein_w1p_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Ω : Opens E} {d : ℕ} {c : ℝ} (hc : c ≠ 0) (p : ℝ) (w : W1p mu Ω 2) :
    (∫ x in (Ω : Set E), |W1p.value (c • w) x| ^ (p + 1) ∂mu) /
        (‖W1p.value (c • w)‖ ^ gnAlpha d p * ‖W1p.gradient (c • w)‖ ^ gnBeta d p) =
      (∫ x in (Ω : Set E), |W1p.value w x| ^ (p + 1) ∂mu) /
        (‖W1p.value w‖ ^ gnAlpha d p * ‖W1p.gradient w‖ ^ gnBeta d p) := by
  have hnum : (∫ x in (Ω : Set E), |W1p.value (c • w) x| ^ (p + 1) ∂mu) =
      |c| ^ (p + 1) * (∫ x in (Ω : Set E), |W1p.value w x| ^ (p + 1) ∂mu) := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [W1p.value_smul_ae c w] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
  have hv : ‖W1p.value (c • w)‖ = |c| * ‖W1p.value w‖ := by
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply, norm_smul, Real.norm_eq_abs]
  have hg : ‖W1p.gradient (c • w)‖ = |c| * ‖W1p.gradient w‖ := by
    rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply, norm_smul, Real.norm_eq_abs]
  rw [hnum, hv, hg]; exact div_mul_rpow_cancel (abs_pos.mpr hc) (norm_nonneg _) (norm_nonneg _)

/-! ### Section 2: Dirichlet Weinstein Functional on Manifolds with Boundary -/

section ManifoldWeinstein

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

section
variable (p : ℝ)
  (u : SobolevH10 (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).interiorOpens M one_ne_zero))

/-- Dirichlet Weinstein (Gagliardo--Nirenberg) functional on `H¹₀(M)` for `(M, g)`. -/
def weinsteinFunctional : ℝ :=
  (∫ x, |SobolevH10.toLp u x| ^ (p + 1) ∂riemannianVolume (𝓡∂ (n + 1)) M) /
    ((SobolevH10.massForm u u) ^ (gnAlpha (n + 1) p / 2) *
      (SobolevH10.dirichletForm u u) ^ (gnBeta (n + 1) p / 2))

/-- Definitional unfolding of `weinsteinFunctional`. -/
theorem weinsteinFunctional_def :
    weinsteinFunctional p u =
      (∫ x, |SobolevH10.toLp u x| ^ (p + 1) ∂riemannianVolume (𝓡∂ (n + 1)) M) /
        ((SobolevH10.massForm u u) ^ (gnAlpha (n + 1) p / 2) *
          (SobolevH10.dirichletForm u u) ^ (gnBeta (n + 1) p / 2)) := by rw [weinsteinFunctional]

/-- The Dirichlet Weinstein functional is nonnegative. -/
theorem weinsteinFunctional_nonneg : 0 ≤ weinsteinFunctional p u := by
  rw [weinsteinFunctional_def]
  exact div_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (mul_nonneg (Real.rpow_nonneg (SobolevH10.massForm_self_nonneg u) _)
      (Real.rpow_nonneg (SobolevH10.dirichletForm_self_nonneg u) _))
end

/-- Exact scale invariance of `weinsteinFunctional`: `W_M(c • u) = W_M(u)` for `c ≠ 0`. -/
theorem weinsteinFunctional_smul {c : ℝ} (hc : c ≠ 0) (p : ℝ)
    (u : SobolevH10 (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).interiorOpens M one_ne_zero)) :
    weinsteinFunctional p (c • u) = weinsteinFunctional p u := by
  have hnum : (∫ x, |SobolevH10.toLp (c • u) x| ^ (p + 1) ∂riemannianVolume (𝓡∂ (n + 1)) M) =
      |c| ^ (p + 1) * (∫ x, |SobolevH10.toLp u x| ^ (p + 1) ∂riemannianVolume (𝓡∂ (n + 1)) M) := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    have hsmul : SobolevH10.toLp (c • u) = c • SobolevH10.toLp u := map_smul _ c u
    filter_upwards [Lp.coeFn_smul c (SobolevH10.toLp u)] with x hx
    rw [hsmul, hx, Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
  have hmass : SobolevH10.massForm (c • u) (c • u) = |c| ^ (2 : ℝ) * SobolevH10.massForm u u := by
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Real.rpow_two, sq_abs]; ring
  have hdir : SobolevH10.dirichletForm (c • u) (c • u) =
      |c| ^ (2 : ℝ) * SobolevH10.dirichletForm u u := by
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Real.rpow_two, sq_abs]; ring
  rw [weinsteinFunctional_def, weinsteinFunctional_def, hnum, hmass, hdir]
  exact div_mul_rpow_half_cancel (abs_pos.mpr hc)
    (SobolevH10.massForm_self_nonneg u) (SobolevH10.dirichletForm_self_nonneg u)

/-- Evaluation of `weinsteinFunctional` on a smooth compactly supported interior test function. -/
theorem weinsteinFunctional_ofSmoothCompact (p : ℝ)
    (u : SmoothCompactSupport (𝓡∂ (n + 1))
      ((𝓡∂ (n + 1)).interiorOpens M one_ne_zero)) :
    weinsteinFunctional p (SobolevH10.ofSmoothCompact u) =
      (∫ x, |u x| ^ (p + 1) ∂riemannianVolume (𝓡∂ (n + 1)) M) /
        ((massBilinForm (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).interiorOpens M one_ne_zero)
            u u) ^ (gnAlpha (n + 1) p / 2) *
          (dirichletBilinForm (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).interiorOpens M one_ne_zero)
            u u) ^ (gnBeta (n + 1) p / 2)) := by
  rw [weinsteinFunctional_def, SobolevH10.massForm_ofSmoothCompact,
    SobolevH10.dirichletForm_ofSmoothCompact]
  congr 1; exact integral_congr_ae ((SobolevH10.toLp_ofSmoothCompact_ae_eq u).mono fun _ hx ↦ by
    simp only [hx])

private lemma dirichletForm_ofSmoothCompact_pos [CompactSpace M] [ConnectedSpace M]
    (hbdy : ((𝓡∂ (n + 1)).boundary M).Nonempty)
    (u : SmoothCompactSupport (𝓡∂ (n + 1))
      ((𝓡∂ (n + 1)).interiorOpens M one_ne_zero)) (hu : u ≠ 0) :
    0 < SobolevH10.dirichletForm (SobolevH10.ofSmoothCompact u) (SobolevH10.ofSmoothCompact u) := by
  obtain ⟨CP, hCP_pos, hCP⟩ := exists_poincare_dirichlet_of_boundary_nonempty (n := n) (M := M) hbdy
  have hu_bdy : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, u x = 0 := fun x hx ↦ u.eq_zero_of_notMem fun hi ↦ by
    rw [ModelWithCorners.coe_interiorOpens] at hi
    simp only [ModelWithCorners.interior, ModelWithCorners.boundary, Set.mem_ofPred_eq,
      ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hi hx
    exact hi hx
  have hpoinc := hCP (u : M → ℝ) (u.contMDiff.of_le (by simp)) hu_bdy
  have hmass_pos : 0 < ∫ x, u x ^ 2 ∂riemannianVolume (𝓡∂ (n + 1)) M := by
    simpa only [massBilinForm_apply, sq] using massBilinForm_isPosDefOn _ u trivial hu
  have hdir_eq : (∫ x, ‖mgradient (𝓡∂ (n + 1)) (u : M → ℝ) x‖ ^ 2 ∂riemannianVolume (𝓡∂ (n + 1)) M)
      = SobolevH10.dirichletForm (SobolevH10.ofSmoothCompact u) (SobolevH10.ofSmoothCompact u) := by
    rw [SobolevH10.dirichletForm_ofSmoothCompact, dirichletBilinForm_apply]
    simp_rw [real_inner_self_eq_norm_sq]
  rw [hdir_eq] at hpoinc; nlinarith

end ManifoldWeinstein

/-! ### Section 3: Euclidean and Half-Space Weinstein Functionals, Sharp Constants, and Threshold -/

section
variable (d : ℕ) (p : ℝ) (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2)

/-- The Euclidean Weinstein (Gagliardo--Nirenberg) functional on `W^{1,2}(ℝ^d)`. -/
def weinsteinEuclidean : ℝ :=
  (∫ x, |W1p.value u x| ^ (p + 1)) /
    (‖W1p.value u‖ ^ gnAlpha d p * ‖W1p.gradient u‖ ^ gnBeta d p)

/-- Definitional unfolding of `weinsteinEuclidean`. -/
theorem weinsteinEuclidean_def :
    weinsteinEuclidean d p u =
      (∫ x, |W1p.value u x| ^ (p + 1)) /
        (‖W1p.value u‖ ^ gnAlpha d p * ‖W1p.gradient u‖ ^ gnBeta d p) := by rw [weinsteinEuclidean]

/-- Integral form of `weinsteinEuclidean` rewriting `‖u‖^α * ‖∇u‖^β` via `L²` integrals. -/
theorem weinsteinEuclidean_eq_integrals :
    weinsteinEuclidean d p u =
      (∫ x, |W1p.value u x| ^ (p + 1)) /
        ((∫ x, (W1p.value u x) ^ 2) ^ (gnAlpha d p / 2) *
          (∫ x, ‖W1p.gradient u x‖ ^ 2) ^ (gnBeta d p / 2)) := by
  have h1 : ∫ x, (W1p.value u x) ^ 2 = ‖W1p.value u‖ ^ 2 := by
    simpa [Measure.restrict_univ] using W1p.integral_value_sq_eq_norm_value_sq u
  have h2 : ∫ x, ‖W1p.gradient u x‖ ^ 2 = ‖W1p.gradient u‖ ^ 2 := by
    simpa [Measure.restrict_univ] using W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u
  rw [weinsteinEuclidean_def, h1, h2, ← Real.rpow_two ‖W1p.value u‖,
    ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_two ‖W1p.gradient u‖,
    ← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (gnAlpha d p / 2) = gnAlpha d p by ring,
    show (2 : ℝ) * (gnBeta d p / 2) = gnBeta d p by ring]

/-- The Euclidean Weinstein functional is nonnegative. -/
theorem weinsteinEuclidean_nonneg : 0 ≤ weinsteinEuclidean d p u := by
  rw [weinsteinEuclidean_def]
  exact div_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
end

/-- Exact scale invariance of `weinsteinEuclidean`: `W_{ℝ^d}(c • u) = W_{ℝ^d}(u)` for `c ≠ 0`. -/
theorem weinsteinEuclidean_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (p : ℝ)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2) :
    weinsteinEuclidean d p (c • u) = weinsteinEuclidean d p u := by
  rw [weinsteinEuclidean_def d p (c • u), weinsteinEuclidean_def d p u]
  simpa only [Opens.coe_top, Measure.restrict_univ] using weinstein_w1p_smul (d := d) hc p u

/-- Exact dilation invariance of `weinsteinEuclidean`: if `v(x) = u(t • x)` and
`∇v(x) = t • (∇u)(t • x)` a.e. for `t > 0`, then `W_{ℝ^d}(v) = W_{ℝ^d}(u)`. -/
theorem weinsteinEuclidean_dilate {d : ℕ} {t : ℝ} (ht : 0 < t) (p : ℝ)
    {u v : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2}
    (hv : ∀ᵐ x, W1p.value v x = W1p.value u (t • x))
    (hg : ∀ᵐ x, W1p.gradient v x = t • W1p.gradient u (t • x)) :
    weinsteinEuclidean d p v = weinsteinEuclidean d p u := by
  have habs : |(t ^ d)⁻¹| = t ^ (-(d : ℝ)) := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos ht d)), ← Real.rpow_natCast, Real.rpow_neg ht.le]
  have hscale : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
      (∫ x, f (t • x)) = t ^ (-(d : ℝ)) * ∫ x, f x := fun f ↦ by
    rw [Measure.integral_comp_smul volume f t, finrank_euclideanSpace_fin, smul_eq_mul, habs]
  have hnum : (∫ x, |W1p.value v x| ^ (p + 1)) = t ^ (-(d : ℝ)) * ∫ x, |W1p.value u x| ^ (p + 1) :=
    (integral_congr_ae (hv.mono fun _ hx ↦ by rw [hx])).trans (hscale _)
  have hm : (∫ x, (W1p.value v x) ^ 2) = t ^ (-(d : ℝ)) * ∫ x, (W1p.value u x) ^ 2 :=
    (integral_congr_ae (hv.mono fun _ hx ↦ by rw [hx])).trans (hscale _)
  have hd_int : (∫ x, ‖W1p.gradient v x‖ ^ 2) =
      t ^ (2 - (d : ℝ)) * ∫ x, ‖W1p.gradient u x‖ ^ 2 := by
    calc ∫ x, ‖W1p.gradient v x‖ ^ 2
        = ∫ x, t ^ 2 * ‖W1p.gradient u (t • x)‖ ^ 2 := integral_congr_ae (hg.mono fun _ hx ↦ by
            dsimp only; rw [hx, norm_smul, Real.norm_of_nonneg ht.le, mul_pow])
      _ = t ^ 2 * (t ^ (-(d : ℝ)) * ∫ x, ‖W1p.gradient u x‖ ^ 2) := by
          rw [integral_const_mul, hscale fun x ↦ ‖W1p.gradient u x‖ ^ 2]
      _ = t ^ (2 - (d : ℝ)) * ∫ x, ‖W1p.gradient u x‖ ^ 2 := by
          rw [← mul_assoc, ← Real.rpow_two, ← Real.rpow_add ht, sub_eq_add_neg]
  rw [weinsteinEuclidean_eq_integrals, weinsteinEuclidean_eq_integrals, hnum, hm, hd_int,
    Real.mul_rpow (Real.rpow_nonneg ht.le _) (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.mul_rpow (Real.rpow_nonneg ht.le _) (integral_nonneg fun _ ↦ sq_nonneg _),
    ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le]
  have hfac : t ^ (-(d : ℝ) * (gnAlpha d p / 2)) * t ^ ((2 - (d : ℝ)) * (gnBeta d p / 2)) =
      t ^ (-(d : ℝ)) := by rw [← Real.rpow_add ht]; congr 1; rw [gnAlpha_def, gnBeta_def]; ring
  rw [show (t ^ (-(d : ℝ) * (gnAlpha d p / 2)) * (∫ x, (W1p.value u x) ^ 2) ^ (gnAlpha d p / 2)) *
      (t ^ ((2 - (d : ℝ)) * (gnBeta d p / 2)) * (∫ x, ‖W1p.gradient u x‖ ^ 2) ^ (gnBeta d p / 2)) =
      t ^ (-(d : ℝ)) * ((∫ x, (W1p.value u x) ^ 2) ^ (gnAlpha d p / 2) *
        (∫ x, ‖W1p.gradient u x‖ ^ 2) ^ (gnBeta d p / 2)) by rw [← hfac]; ring,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht _).ne']

/-- The sharp Euclidean Gagliardo--Nirenberg constant `C_*(d, p)`. -/
def sharpEuclideanConst (d : ℕ) (p : ℝ) : ℝ :=
  sSup {y | ∃ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2,
    ‖W1p.value u‖ ≠ 0 ∧ ‖W1p.gradient u‖ ≠ 0 ∧ y = weinsteinEuclidean d p u}

/-- Definitional unfolding of `sharpEuclideanConst`. -/
theorem sharpEuclideanConst_def (d : ℕ) (p : ℝ) :
    sharpEuclideanConst d p = sSup {y | ∃ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2,
      ‖W1p.value u‖ ≠ 0 ∧ ‖W1p.gradient u‖ ≠ 0 ∧ y = weinsteinEuclidean d p u} := by
  rw [sharpEuclideanConst]

/-- Nonnegativity of `sharpEuclideanConst`. -/
theorem sharpEuclideanConst_nonneg (d : ℕ) (p : ℝ) : 0 ≤ sharpEuclideanConst d p := by
  rw [sharpEuclideanConst_def]
  exact Real.sSup_nonneg fun _ ⟨u, _, _, hy⟩ ↦ hy ▸ weinsteinEuclidean_nonneg d p u

section HalfSpace

variable (n : ℕ) (p : ℝ)
  (u : W1p0 (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))) (normalHalfSpace 0) 2)

/-- The half-space Dirichlet Weinstein functional on `W^{1,2}_0(ℝ^{n+1}_+)`. -/
def weinsteinHalfSpace : ℝ :=
  (∫ x in (normalHalfSpace (E := EuclideanSpace ℝ (Fin n)) 0 : Set _),
      |W1p.value u.1 x| ^ (p + 1)) /
    (‖W1p.value u.1‖ ^ gnAlpha (n + 1) p * ‖W1p.gradient u.1‖ ^ gnBeta (n + 1) p)

/-- Definitional unfolding of `weinsteinHalfSpace`. -/
theorem weinsteinHalfSpace_def :
    weinsteinHalfSpace n p u =
      (∫ x in (normalHalfSpace (E := EuclideanSpace ℝ (Fin n)) 0 : Set _),
          |W1p.value u.1 x| ^ (p + 1)) /
        (‖W1p.value u.1‖ ^ gnAlpha (n + 1) p * ‖W1p.gradient u.1‖ ^ gnBeta (n + 1) p) := by
  rw [weinsteinHalfSpace]

/-- The half-space Weinstein functional is nonnegative. -/
theorem weinsteinHalfSpace_nonneg : 0 ≤ weinsteinHalfSpace n p u := by
  rw [weinsteinHalfSpace_def]
  exact div_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))

end HalfSpace

/-- Exact scale invariance of `weinsteinHalfSpace`: `W_{ℝ^{n+1}_+}(c • u) = W_{ℝ^{n+1}_+}(u)`. -/
theorem weinsteinHalfSpace_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (p : ℝ)
    (u : W1p0 (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))))
      (normalHalfSpace 0) 2) :
    weinsteinHalfSpace n p (c • u) = weinsteinHalfSpace n p u :=
  (weinsteinHalfSpace_def n p (c • u)).trans <|
    (weinstein_w1p_smul (d := n + 1) hc p u.1).trans (weinsteinHalfSpace_def n p u).symm

/-- The sharp half-space Dirichlet Gagliardo--Nirenberg constant `C_*^+(n + 1, p)`. -/
def sharpHalfSpaceConst (n : ℕ) (p : ℝ) : ℝ :=
  sSup {y | ∃ u : W1p0 (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))))
      (normalHalfSpace 0) 2,
    ‖W1p.value u.1‖ ≠ 0 ∧ ‖W1p.gradient u.1‖ ≠ 0 ∧ y = weinsteinHalfSpace n p u}

/-- Definitional unfolding of `sharpHalfSpaceConst`. -/
theorem sharpHalfSpaceConst_def (n : ℕ) (p : ℝ) :
    sharpHalfSpaceConst n p =
      sSup {y | ∃ u : W1p0 (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))))
          (normalHalfSpace 0) 2,
        ‖W1p.value u.1‖ ≠ 0 ∧ ‖W1p.gradient u.1‖ ≠ 0 ∧ y = weinsteinHalfSpace n p u} := by
  rw [sharpHalfSpaceConst]

/-- Nonnegativity of `sharpHalfSpaceConst`. -/
theorem sharpHalfSpaceConst_nonneg (n : ℕ) (p : ℝ) : 0 ≤ sharpHalfSpaceConst n p := by
  rw [sharpHalfSpaceConst_def]
  exact Real.sSup_nonneg fun _ hy ↦ by
    rcases hy with ⟨u, _, _, rfl⟩; exact weinsteinHalfSpace_nonneg n p u

section ManifoldSupAndThreshold

variable (n : ℕ) (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- Dirichlet Gagliardo--Nirenberg (Weinstein) supremum `C_{GN}(M, g; p)` on `H¹₀(M)`. -/
def weinsteinSup (p : ℝ) : ℝ :=
  sSup {y | ∃ u : SobolevH10 (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).interiorOpens M one_ne_zero),
    SobolevH10.massForm u u ≠ 0 ∧ SobolevH10.dirichletForm u u ≠ 0 ∧ y = weinsteinFunctional p u}

/-- Definitional unfolding of `weinsteinSup`. -/
theorem weinsteinSup_def (p : ℝ) :
    weinsteinSup n M p = sSup {y | ∃ u : SobolevH10 (𝓡∂ (n + 1))
        ((𝓡∂ (n + 1)).interiorOpens M one_ne_zero),
      SobolevH10.massForm u u ≠ 0 ∧ SobolevH10.dirichletForm u u ≠ 0 ∧
      y = weinsteinFunctional p u} := by rw [weinsteinSup]

/-- Nonnegativity of `weinsteinSup`. -/
theorem weinsteinSup_nonneg (p : ℝ) : 0 ≤ weinsteinSup n M p := by
  rw [weinsteinSup_def]
  exact Real.sSup_nonneg fun _ hy ↦ by
    rcases hy with ⟨u, _, _, rfl⟩; exact weinsteinFunctional_nonneg p u

/-- Dimensionless Gagliardo--Nirenberg--Yamabe ratio `C_{GN}(M, g; p) / C_*(n + 1, p)`. -/
def gnYamabeThreshold (p : ℝ) : ℝ := weinsteinSup n M p / sharpEuclideanConst (n + 1) p

/-- Definitional unfolding of `gnYamabeThreshold`. -/
theorem gnYamabeThreshold_def (p : ℝ) :
    gnYamabeThreshold n M p = weinsteinSup n M p / sharpEuclideanConst (n + 1) p := by
  rw [gnYamabeThreshold]

/-- Nonnegativity of `gnYamabeThreshold`. -/
theorem gnYamabeThreshold_nonneg (p : ℝ) : 0 ≤ gnYamabeThreshold n M p := by
  rw [gnYamabeThreshold_def]
  exact div_nonneg (weinsteinSup_nonneg n M p) (sharpEuclideanConst_nonneg (n + 1) p)

end ManifoldSupAndThreshold

/-- Upper bound for `weinsteinEuclidean` via Hölder interpolation and any Sobolev constant `S > 0`:
if `‖u‖_{2*}^2 ≤ S ‖∇u‖_2^2`, then `W_{ℝ^d}(u) ≤ S^(β(d, p) / 2)`. -/
theorem weinsteinEuclidean_le_rpow_of_sobolev {d : ℕ} {p S : ℝ}
    (hd : 3 ≤ d) (hp : IsSubcriticalExp d p) (hS : 0 < S)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2)
    (huc : Integrable (fun x ↦ |W1p.value u x| ^ criticalExponent d))
    (hSob : (∫ x, |W1p.value u x| ^ criticalExponent d) ^ (2 / criticalExponent d) ≤
      S * ‖W1p.gradient u‖ ^ 2) :
    weinsteinEuclidean d p u ≤ S ^ (gnBeta d p / 2) := by
  have hp' := (isSubcriticalExp_iff d p).mp hp
  have hβ_pos : 0 < gnBeta d p := gnBeta_pos (by omega) hp'.1
  have hc_pos : 0 < criticalExponent d := criticalExponent_pos (by omega)
  have hu2 : Integrable (fun x ↦ |W1p.value u x| ^ (2 : ℝ)) volume := by
    simpa [Real.rpow_two, sq_abs] using (W1p.memLp_value u).integrable_sq
  have hinterp := integral_abs_rpow_add_one_le_critical
    (W1p.memLp_value u).aestronglyMeasurable hd hp hu2 huc
  have hu2_eq : (∫ x, |W1p.value u x| ^ (2 : ℝ)) = ‖W1p.value u‖ ^ 2 := by
    simpa [Opens.coe_top, Measure.restrict_univ, Real.rpow_two, sq_abs] using
      W1p.integral_value_sq_eq_norm_value_sq u
  have huc_nn : 0 ≤ ∫ x, |W1p.value u x| ^ criticalExponent d :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hsob_pow :=
    Real.rpow_le_rpow (Real.rpow_nonneg huc_nn _) hSob (by positivity : 0 ≤ gnBeta d p / 2)
  rw [← Real.rpow_mul huc_nn, Real.mul_rpow hS.le (sq_nonneg _), ← Real.rpow_two ‖W1p.gradient u‖,
    ← Real.rpow_mul (norm_nonneg _), show 2 / criticalExponent d * (gnBeta d p / 2) =
      gnBeta d p / criticalExponent d by field_simp [hc_pos.ne'],
    show (2 : ℝ) * (gnBeta d p / 2) = gnBeta d p by ring] at hsob_pow
  rw [hu2_eq, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
    show (2 : ℝ) * (gnAlpha d p / 2) = gnAlpha d p by ring] at hinterp
  rw [weinsteinEuclidean_def]
  set D : ℝ := ‖W1p.value u‖ ^ gnAlpha d p * ‖W1p.gradient u‖ ^ gnBeta d p
  have hbound : ∫ x, |W1p.value u x| ^ (p + 1) ≤ S ^ (gnBeta d p / 2) * D := by
    have hnn : 0 ≤ ‖W1p.value u‖ ^ gnAlpha d p := Real.rpow_nonneg (norm_nonneg _) _
    exact (hinterp.trans (mul_le_mul_of_nonneg_left hsob_pow hnn)).trans_eq (by dsimp [D]; ring)
  have hD_nn : 0 ≤ D :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  by_cases hD0 : D = 0
  · rw [hD0, div_zero]; exact Real.rpow_nonneg hS.le _
  · exact (div_le_iff₀ (lt_of_le_of_ne hD_nn (Ne.symm hD0))).mpr hbound

/-- Specialization to `TauCeti.Yamabe.sharpSobolevConst d`. -/
theorem weinsteinEuclidean_le_inv_sharpSobolevConst_rpow {d : ℕ} {p : ℝ}
    (hd : 3 ≤ d) (hp : IsSubcriticalExp d p)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2)
    (huc : Integrable (fun x ↦ |W1p.value u x| ^ criticalExponent d))
    (hSob : sharpSobolevConst d *
        (∫ x, |W1p.value u x| ^ criticalExponent d) ^ (2 / criticalExponent d) ≤
      ‖W1p.gradient u‖ ^ 2) :
    weinsteinEuclidean d p u ≤ (sharpSobolevConst d)⁻¹ ^ (gnBeta d p / 2) := by
  have hSpos : 0 < sharpSobolevConst d := sharpSobolevConst_pos (by omega)
  refine weinsteinEuclidean_le_rpow_of_sobolev hd hp (inv_pos.mpr hSpos) u huc ?_
  simpa only [← mul_assoc, inv_mul_cancel₀ hSpos.ne', one_mul] using
    mul_le_mul_of_nonneg_left hSob (inv_pos.mpr hSpos).le

/-- At the critical endpoint `p = (d + 2) / (d - 2)` (`d ≥ 3`), `weinsteinEuclidean` reduces to
`(∫ |u|^{2*}) / (∫ |∇u|^2)^(d / (d - 2))`. -/
theorem weinsteinEuclidean_critical {d : ℕ} (hd : 3 ≤ d)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2) :
    weinsteinEuclidean d (((d : ℝ) + 2) / ((d : ℝ) - 2)) u =
      (∫ x, |W1p.value u x| ^ criticalExponent d) /
        (∫ x, ‖W1p.gradient u x‖ ^ 2) ^ ((d : ℝ) / ((d : ℝ) - 2)) := by
  rw [weinsteinEuclidean_eq_integrals, critical_add_one hd, gnAlpha_critical hd,
    gnBeta_critical hd, criticalExponent_def, zero_div, Real.rpow_zero, one_mul,
    show 2 * (d : ℝ) / ((d : ℝ) - 2) / 2 = (d : ℝ) / ((d : ℝ) - 2) by ring]

/-! ### Section 4: Constructive Non-Vacuity Witness on the Flat Closed Unit Ball -/

section FlatClosedBallWitness

private def flatBallRadialBump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
  { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

private def flatClosedBallBumpMap (n : ℕ) : C^∞⟮𝓡∂ (n + 1), FlatClosedBall n; ℝ⟯ :=
  ⟨(flatBallRadialBump n : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ∘ flatClosedBallVal n,
    contMDiff_comp_flatClosedBallVal (flatBallRadialBump n).contDiff⟩

private lemma tsupport_flatBallRadialBump_comp_subset (n : ℕ) :
    tsupport (flatClosedBallBumpMap n : FlatClosedBall n → ℝ) ⊆
      ((𝓡∂ (n + 1)).interiorOpens (FlatClosedBall n) (by simp : (1 : ℕ∞ω) ≠ 0) :
        Set (FlatClosedBall n)) := by
  have hK : IsClosed {x : FlatClosedBall n | ‖flatClosedBallVal n x‖ ≤ 1 / 2} :=
    isClosed_le ((contMDiff_flatClosedBallVal n (k := 0)).continuous.norm) continuous_const
  have hsub : Function.support (flatClosedBallBumpMap n : FlatClosedBall n → ℝ) ⊆
      {x : FlatClosedBall n | ‖flatClosedBallVal n x‖ ≤ 1 / 2} := fun x hx ↦ by
    have hm : flatClosedBallVal n x ∈ Function.support (flatBallRadialBump n) := hx
    rw [(flatBallRadialBump n).support_eq] at hm
    exact (show ‖flatClosedBallVal n x‖ < 1 / 2 by
      simpa [flatBallRadialBump, Metric.mem_ball, dist_zero_right] using hm).le
  refine (closure_minimal hsub hK).trans fun x hx ↦ ?_
  rw [ModelWithCorners.coe_interiorOpens, mem_interior_flatClosedBall_iff]
  exact lt_of_le_of_lt hx (by norm_num)

/-- Explicit nonzero smooth compactly supported radial bump function supported in the interior of
`FlatClosedBall n` (`rIn = 1/4`, `rOut = 1/2`). -/
def flatClosedBallBumpSmooth (n : ℕ) :
    SmoothCompactSupport (𝓡∂ (n + 1))
      ((𝓡∂ (n + 1)).interiorOpens (FlatClosedBall n) (by simp : (1 : ℕ∞ω) ≠ 0)) :=
  SmoothCompactSupport.mk (flatClosedBallBumpMap n) (HasCompactSupport.of_compactSpace _)
    (tsupport_flatBallRadialBump_comp_subset n)

/-- Pointwise evaluation of `flatClosedBallBumpSmooth n`. -/
theorem flatClosedBallBumpSmooth_apply (n : ℕ) (x : FlatClosedBall n) :
    flatClosedBallBumpSmooth n x =
      ({ rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num :
        ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) }) (flatClosedBallVal n x) := by
  have hcoe : (flatClosedBallBumpSmooth n : FlatClosedBall n → ℝ) =
      (flatClosedBallBumpMap n : FlatClosedBall n → ℝ) := by
    rw [flatClosedBallBumpSmooth, SmoothCompactSupport.coe_mk]
  rw [hcoe]; rfl

/-- Canonical `H¹₀` image of `flatClosedBallBumpSmooth n` on `FlatClosedBall n`. -/
def flatClosedBallBumpH10 (n : ℕ) :
    SobolevH10 (𝓡∂ (n + 1))
      ((𝓡∂ (n + 1)).interiorOpens (FlatClosedBall n) (by simp : (1 : ℕ∞ω) ≠ 0)) :=
  SobolevH10.ofSmoothCompact (flatClosedBallBumpSmooth n)

/-- Definitional unfolding of `flatClosedBallBumpH10`. -/
theorem flatClosedBallBumpH10_def (n : ℕ) :
    flatClosedBallBumpH10 n = SobolevH10.ofSmoothCompact (flatClosedBallBumpSmooth n) := by
  rw [flatClosedBallBumpH10]

/-- The bump witness takes value `1` at the center of `FlatClosedBall n`. -/
theorem flatClosedBallBumpSmooth_origin (n : ℕ) :
    flatClosedBallBumpSmooth n (WithMetric.toWithMetric (flatClosedBallMetric n)
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩) = 1 := by
  rw [flatClosedBallBumpSmooth_apply, flatClosedBallVal_toWithMetric]
  exact (flatBallRadialBump n).one_of_mem_closedBall
    (Metric.mem_closedBall_self (flatBallRadialBump n).rIn_pos.le)

/-- The radial bump witness `flatClosedBallBumpSmooth n` is nonzero. -/
theorem flatClosedBallBumpSmooth_ne_zero (n : ℕ) : flatClosedBallBumpSmooth n ≠ 0 := fun h0 ↦ by
  have h1 := flatClosedBallBumpSmooth_origin n
  rw [h0, SmoothCompactSupport.coe_zero, Pi.zero_apply] at h1; exact zero_ne_one h1

/-- The `L²` mass of `flatClosedBallBumpH10 n` is strictly positive. -/
theorem massForm_flatClosedBallBumpH10_pos (n : ℕ) :
    0 < SobolevH10.massForm (flatClosedBallBumpH10 n) (flatClosedBallBumpH10 n) := by
  rw [flatClosedBallBumpH10_def, SobolevH10.massForm_ofSmoothCompact]
  exact massBilinForm_isPosDefOn _ (flatClosedBallBumpSmooth n) trivial
    (flatClosedBallBumpSmooth_ne_zero n)

/-- The Dirichlet energy of `flatClosedBallBumpH10 n` is strictly positive. -/
theorem dirichletForm_flatClosedBallBumpH10_pos (n : ℕ) :
    0 < SobolevH10.dirichletForm (flatClosedBallBumpH10 n) (flatClosedBallBumpH10 n) := by
  rw [flatClosedBallBumpH10_def]
  exact dirichletForm_ofSmoothCompact_pos (boundary_flatClosedBall_nonempty n)
    (flatClosedBallBumpSmooth n) (flatClosedBallBumpSmooth_ne_zero n)

/-- Non-vacuity witness: on `FlatClosedBall n`, the Dirichlet Weinstein functional at
`flatClosedBallBumpH10 n` is strictly positive for every `p > 1`. -/
theorem weinsteinFunctional_flatClosedBallBumpH10_pos (n : ℕ) {p : ℝ} (hp : 1 < p) :
    0 < weinsteinFunctional p (flatClosedBallBumpH10 n) := by
  rw [flatClosedBallBumpH10_def, weinsteinFunctional_ofSmoothCompact]
  have hm := massForm_flatClosedBallBumpH10_pos n
  have hd := dirichletForm_flatClosedBallBumpH10_pos n
  rw [flatClosedBallBumpH10_def, SobolevH10.massForm_ofSmoothCompact] at hm
  rw [flatClosedBallBumpH10_def, SobolevH10.dirichletForm_ofSmoothCompact] at hd
  refine div_pos ?_ (mul_pos (Real.rpow_pos_of_pos hm _) (Real.rpow_pos_of_pos hd _))
  have hcont : Continuous (fun x : FlatClosedBall n ↦ |flatClosedBallBumpSmooth n x| ^ (p + 1)) :=
    (flatClosedBallBumpSmooth n).continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)
  have hint := hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n))
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun h0 ↦ ?_)
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x ↦ Real.rpow_nonneg (abs_nonneg (flatClosedBallBumpSmooth n x)) (p + 1)) hint).mp h0.symm
  have hval := congrFun ((hcont.ae_eq_iff_eq (riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n))
    continuous_const).mp hae) (WithMetric.toWithMetric (flatClosedBallMetric n)
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  rw [flatClosedBallBumpSmooth_origin n, abs_one, Real.one_rpow] at hval; exact one_ne_zero hval

end FlatClosedBallWitness

end GagliardoNirenberg
