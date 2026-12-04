/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.WarpedClosedBall
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean

import PaperLib.Analysis.Calculus.EvenSmoothFactorization
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Calculus.DSlope.Integral
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Riemannian.Section

/-!
# Global Smooth Riemannian Model Manifolds `(M, g, ψ)`

This module constructs genuine global smooth rotationally symmetric Riemannian model manifolds
`(ℝ^{m+1}, dr² + ψ(r)² g_{S^m})` under standard Lean axioms, via the Whitney odd-factorization
theorem for smooth radial profiles `ψ : [0, ∞) → ℝ` and `TauCeti.WithMetric`.

## Main declarations

* `Geometry.Riemannian.IsRiemannianModelProfile`,
  `Geometry.Riemannian.isRiemannianModelProfile_def`,
  `Geometry.Riemannian.isRiemannianModelProfile_iff`,
  `Geometry.Riemannian.isRiemannianModelProfile_iff_exists_evenFactor`,
  `Geometry.Riemannian.IsRiemannianModelProfile.evenFactor` and its calculus API:
  the exact textbook profile condition (`ψ ∈ C^∞([0, ∞))`, `ψ > 0` on `(0, ∞)`, `ψ'(0) = 1`,
  `ψ^{(2k)}(0) = 0`) and its equivalence with `ψ(r) = r * φ(r²)` for a global `φ ∈ C^∞(ℝ)` with
  `φ(0) = 1` and `φ > 0` on `[0, ∞)`.
* `Geometry.Riemannian.isRiemannianModelProfile_id`,
  `Geometry.Riemannian.isRiemannianModelProfile_sinh`,
  `Geometry.Riemannian.isRiemannianModelProfile_add_cube`,
  `Geometry.Riemannian.not_isRiemannianModelProfile_sq`,
  `Geometry.Riemannian.not_isRiemannianModelProfile_add_sq`:
  flat, hyperbolic, and cubic positive profile witnesses, plus negative sharpness witnesses.
* `Geometry.Riemannian.riemannianModelMetric`, `Geometry.Riemannian.riemannianModelMetric_inner`,
  `Geometry.Riemannian.RiemannianModel`:
  the smooth global Riemannian metric across the pole `0` on `EuclideanSpace ℝ (Fin (m + 1))`
  modeled on `𝓡 (m + 1)` and its `TauCeti.WithMetric` carrier with standard topological,
  manifold, and Riemannian bundle instances.
* `Geometry.Riemannian.modelPole`, `Geometry.Riemannian.modelRadius`,
  `Geometry.Riemannian.modelBall`, `Geometry.Riemannian.modelPolar`,
  `Geometry.Riemannian.modelPolarDir`:
  pole, radial coordinate, extended-radius open balls, smooth polar parametrization, and polar
  direction away from the pole.
* `Geometry.Riemannian.riemannianModelFlatIsometry`:
  canonical global `Isom (𝓡 (m + 1))` identification of
  `RiemannianModel m isRiemannianModelProfile_id` with `EuclideanSpace ℝ (Fin (m + 1))`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace Geometry.Riemannian

/-! ### Part 1: Smooth Riemannian Model Profiles and Whitney Factorization -/

/-- A function `ψ : ℝ → ℝ` is a **smooth Riemannian model profile** if its restriction to `[0, ∞)`
is `C^∞`, strictly positive on `(0, ∞)`, satisfies `ψ'(0) = 1` (within `[0, ∞)`), and has
vanishing even-order derivatives `ψ^{(2k)}(0) = 0` for all `k : ℕ`. -/
@[expose]
def IsRiemannianModelProfile (ψ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ ψ (Ici 0) ∧
    (∀ r ∈ Ioi (0 : ℝ), 0 < ψ r) ∧
    derivWithin ψ (Ici 0) 0 = 1 ∧
    ∀ k : ℕ, iteratedDerivWithin (2 * k) ψ (Ici 0) 0 = 0

/-- Definitional unfolding of `IsRiemannianModelProfile ψ`. -/
theorem isRiemannianModelProfile_def (ψ : ℝ → ℝ) :
    IsRiemannianModelProfile ψ =
      (ContDiffOn ℝ ∞ ψ (Ici 0) ∧
        (∀ r ∈ Ioi (0 : ℝ), 0 < ψ r) ∧
        derivWithin ψ (Ici 0) 0 = 1 ∧
        ∀ k : ℕ, iteratedDerivWithin (2 * k) ψ (Ici 0) 0 = 0) :=
  rfl

/-- Characterization of `IsRiemannianModelProfile ψ`. -/
@[simp, grind =]
theorem isRiemannianModelProfile_iff {ψ : ℝ → ℝ} :
    IsRiemannianModelProfile ψ ↔
      ContDiffOn ℝ ∞ ψ (Ici 0) ∧
        (∀ r ∈ Ioi (0 : ℝ), 0 < ψ r) ∧
        derivWithin ψ (Ici 0) 0 = 1 ∧
        ∀ k : ℕ, iteratedDerivWithin (2 * k) ψ (Ici 0) 0 = 0 :=
  Iff.rfl

section WhitneyFactorization

private def symmExt (s : ℝ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 ≤ r then ψ r else s * ψ (-r)

private lemma symmExt_of_nonneg (s : ℝ) (ψ : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    symmExt s ψ r = ψ r :=
  ite_eq_left_iff.mpr fun h ↦ absurd hr h

private lemma symmExt_of_lt (s : ℝ) (ψ : ℝ → ℝ) {r : ℝ} (hr : r < 0) :
    symmExt s ψ r = s * ψ (-r) :=
  ite_eq_right_iff.mpr fun h ↦ absurd hr (not_lt.mpr h)

private lemma symmExt_of_nonpos (s : ℝ) (ψ : ℝ → ℝ) (h0 : s * ψ 0 = ψ 0) {r : ℝ} (hr : r ≤ 0) :
    symmExt s ψ r = s * ψ (-r) := by
  rcases hr.eq_or_lt with rfl | hlt
  · rw [symmExt_of_nonneg s ψ le_rfl, neg_zero, h0]
  · exact symmExt_of_lt s ψ hlt

private lemma symmExt_hasDerivAt (s : ℝ) {ψ : ℝ → ℝ} (hcd : ContDiffOn ℝ 1 ψ (Ici 0))
    (h0 : s * ψ 0 = ψ 0) (hd0 : s = -1 ∨ derivWithin ψ (Ici 0) 0 = 0) (r : ℝ) :
    HasDerivAt (symmExt s ψ) (symmExt (-s) (derivWithin ψ (Ici 0)) r) r := by
  have hd_on : DifferentiableOn ℝ ψ (Ici 0) := hcd.differentiableOn one_ne_zero
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · have hψ : HasDerivWithinAt ψ (derivWithin ψ (Ici 0) (-r)) (Ici 0) (-r) :=
      (hd_on (-r) (mem_Ici.mpr (by linarith))).hasDerivWithinAt
    have hneg : HasDerivWithinAt (fun x : ℝ ↦ -x) (-1) (Iic 0) r :=
      (hasDerivAt_neg r).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun x : ℝ ↦ s * ψ (-x))
        (-s * derivWithin ψ (Ici 0) (-r)) (Iic 0) r := by
      have hc := (hψ.comp r hneg (fun x hx ↦ neg_nonneg.mpr hx)).const_mul s
      simpa [Function.comp_def, mul_comm, mul_assoc, mul_left_comm] using hc
    have hd_open : HasDerivAt (fun x : ℝ ↦ s * ψ (-x)) (-s * derivWithin ψ (Ici 0) (-r)) r :=
      hcomp.hasDerivAt (Iic_mem_nhds hlt)
    rw [symmExt_of_lt (-s) _ hlt]
    exact hd_open.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx ↦ symmExt_of_lt s ψ hx)
  · rw [symmExt_of_nonneg (-s) _ le_rfl]
    have hR : HasDerivWithinAt (symmExt s ψ) (derivWithin ψ (Ici 0) 0) (Ici 0) 0 :=
      (hd_on 0 le_rfl).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ symmExt_of_nonneg s ψ hx)
        (symmExt_of_nonneg s ψ le_rfl)
    have hL : HasDerivWithinAt (symmExt s ψ) (derivWithin ψ (Ici 0) 0) (Iic 0) 0 := by
      have hψ : HasDerivWithinAt ψ (derivWithin ψ (Ici 0) 0) (Ici 0) 0 :=
        (hd_on 0 le_rfl).hasDerivWithinAt
      have hneg : HasDerivWithinAt (fun x : ℝ ↦ -x) (-1) (Iic 0) 0 :=
        (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
      have hcomp : HasDerivWithinAt (fun x : ℝ ↦ s * ψ (-x))
          (-s * derivWithin ψ (Ici 0) 0) (Iic 0) 0 := by
        have hc := (hψ.comp_of_eq 0 hneg (fun x hx ↦ neg_nonneg.mpr hx) neg_zero.symm).const_mul s
        simpa [Function.comp_def, mul_comm, mul_assoc, mul_left_comm] using hc
      have hval : -s * derivWithin ψ (Ici 0) 0 = derivWithin ψ (Ici 0) 0 := by
        rcases hd0 with rfl | hdz
        · ring
        · rw [hdz, mul_zero]
      exact (hval ▸ hcomp).congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ symmExt_of_nonpos s ψ h0 hx)
        (symmExt_of_nonpos s ψ h0 le_rfl)
    exact (hL.union hR).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · have hψ : HasDerivWithinAt ψ (derivWithin ψ (Ici 0) r) (Ici 0) r :=
      (hd_on r hgt.le).hasDerivWithinAt
    have hd_open : HasDerivAt ψ (derivWithin ψ (Ici 0) r) r := hψ.hasDerivAt (Ici_mem_nhds hgt)
    rw [symmExt_of_nonneg (-s) _ hgt.le]
    exact hd_open.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x hx ↦ symmExt_of_nonneg s ψ hx.le)

private lemma symmExt_continuous {s : ℝ} {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Ici 0))
    (h0 : s * ψ 0 = ψ 0) : Continuous (symmExt s ψ) := by
  have h1 : ContinuousOn (symmExt s ψ) (Ici 0) :=
    hcont.congr fun r hr ↦ symmExt_of_nonneg s ψ hr
  have h2 : ContinuousOn (symmExt s ψ) (Iic 0) :=
    (continuousOn_const.mul
      (hcont.comp continuous_neg.continuousOn fun _ hx ↦ neg_nonneg.mpr hx)).congr
      fun r hr ↦ symmExt_of_nonpos s ψ h0 hr
  have hu : ContinuousOn (symmExt s ψ) (Ici 0 ∪ Iic 0) :=
    h1.union_of_isClosed h2 isClosed_Ici isClosed_Iic
  rw [Ici_union_Iic] at hu
  exact continuousOn_univ.mp hu

private lemma contDiff_symmExt (n : ℕ) :
    ∀ (b : Bool) {ψ : ℝ → ℝ}, ContDiffOn ℝ n ψ (Ici 0) →
      (∀ k : ℕ, 2 * k + b.toNat ≤ n →
        iteratedDerivWithin (2 * k + b.toNat) ψ (Ici 0) 0 = 0) →
      ContDiff ℝ n (symmExt (if b then 1 else -1) ψ) := by
  induction n with
  | zero =>
    intro b ψ hcd hzero
    rw [Nat.cast_zero, contDiff_zero]
    have hcont : ContinuousOn ψ (Ici 0) := contDiffOn_zero.mp hcd
    cases b with
    | true => exact symmExt_continuous hcont (by simp)
    | false =>
      have h0 : ψ 0 = 0 := by simpa [iteratedDerivWithin_zero] using hzero 0 (by simp)
      exact symmExt_continuous hcont (by simp [h0])
  | succ n ih =>
    intro b ψ hcd hzero
    have hcd1 : ContDiffOn ℝ 1 ψ (Ici 0) := hcd.of_le (by norm_cast; omega)
    have hψ_deriv : ContDiffOn ℝ n (derivWithin ψ (Ici 0)) (Ici 0) :=
      hcd.derivWithin (uniqueDiffOn_Ici 0) (by norm_cast)
    have h0 : (if b then (1 : ℝ) else -1) * ψ 0 = ψ 0 := by
      cases b with
      | true => simp
      | false =>
        have hz : ψ 0 = 0 := by simpa [iteratedDerivWithin_zero] using hzero 0 (by simp)
        simp [hz]
    have hd0 : (if b then (1 : ℝ) else -1) = -1 ∨ derivWithin ψ (Ici 0) 0 = 0 := by
      cases b with
      | true =>
        right
        have hz := hzero 0 (by simp)
        simpa [iteratedDerivWithin_one] using hz
      | false => left; simp
    have hhas : ∀ r : ℝ,
        HasDerivAt (symmExt (if b then 1 else -1) ψ)
          (symmExt (-(if b then 1 else -1)) (derivWithin ψ (Ici 0)) r) r :=
      symmExt_hasDerivAt (if b then 1 else -1) hcd1 h0 hd0
    have hdiff : Differentiable ℝ (symmExt (if b then 1 else -1) ψ) :=
      fun r ↦ (hhas r).differentiableAt
    have hderiv_eq :
        deriv (symmExt (if b then 1 else -1) ψ) =
          symmExt (if (!b) then 1 else -1) (derivWithin ψ (Ici 0)) := by
      funext r
      rw [(hhas r).deriv]
      cases b <;> simp
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 from by push_cast; rfl,
      contDiff_succ_iff_deriv]
    refine ⟨hdiff, by simp, ?_⟩
    rw [hderiv_eq]
    refine ih (!b) hψ_deriv fun k hk ↦ ?_
    rw [← iteratedDerivWithin_succ']
    cases b with
    | true =>
      simpa [show 2 * k + 0 + 1 = 2 * k + 1 by omega] using hzero k (by simp at hk ⊢; omega)
    | false =>
      simpa [show 2 * k + 1 + 1 = 2 * (k + 1) + 0 by omega] using
        hzero (k + 1) (by simp at hk ⊢; omega)

private lemma contDiff_oddExt_infty {ψ : ℝ → ℝ} (hcd : ContDiffOn ℝ ∞ ψ (Ici 0))
    (hzero : ∀ k : ℕ, iteratedDerivWithin (2 * k) ψ (Ici 0) 0 = 0) :
    ContDiff ℝ ∞ (symmExt (-1) ψ) :=
  contDiff_infty.mpr fun n ↦ by
    simpa using contDiff_symmExt n false (hcd.of_le (by simp)) fun k _ ↦ by
      simpa using hzero k

/-- **Whitney odd-factorization equivalence for smooth Riemannian model profiles.**
A function `ψ : ℝ → ℝ` satisfies `IsRiemannianModelProfile ψ` if and only if there exists a global
`C^∞` function `φ : ℝ → ℝ` with `φ 0 = 1`, `φ s > 0` for all `s ≥ 0`, and `ψ r = r * φ (r ^ 2)`
for all `r ≥ 0`. -/
theorem isRiemannianModelProfile_iff_exists_evenFactor {ψ : ℝ → ℝ} :
    IsRiemannianModelProfile ψ ↔
      ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ φ 0 = 1 ∧ (∀ s ∈ Ici (0 : ℝ), 0 < φ s) ∧
        ∀ r ∈ Ici (0 : ℝ), ψ r = r * φ (r ^ 2) := by
  constructor
  · rintro ⟨hcd, hpos, hd1, heven⟩
    let ψo : ℝ → ℝ := symmExt (-1) ψ
    have hψo_cd : ContDiff ℝ ∞ ψo := contDiff_oddExt_infty hcd heven
    have hψo0 : ψo 0 = 0 := by
      have h0 := heven 0
      simp only [mul_zero, iteratedDerivWithin_zero] at h0
      change symmExt (-1) ψ 0 = 0
      rw [symmExt_of_nonneg (-1) ψ le_rfl, h0]
    have hψo_neg : ∀ r : ℝ, ψo (-r) = -ψo r := fun r ↦ by
      change symmExt (-1) ψ (-r) = -symmExt (-1) ψ r
      rcases lt_trichotomy r 0 with hlt | rfl | hgt
      · rw [symmExt_of_nonneg (-1) ψ (by linarith), symmExt_of_lt (-1) ψ hlt]
        ring
      · simp [symmExt_of_nonneg (-1) ψ le_rfl,
          show ψ 0 = 0 by simpa [iteratedDerivWithin_zero] using heven 0]
      · rw [symmExt_of_lt (-1) ψ (by linarith), neg_neg, symmExt_of_nonneg (-1) ψ hgt.le]
        ring
    let q : ℝ → ℝ := dslope ψo 0
    have hq_cd : ContDiff ℝ ∞ q := by
      let H : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..1, deriv ψo (t * r)
      have hH_cd : ContDiff ℝ ∞ H :=
        ((contDiff_infty_iff_deriv.mp hψo_cd).2.comp
          (contDiff_snd.mul contDiff_fst)).parametric_intervalIntegral
      have hH_eq : q = H := by
        funext r
        have hd_on : ContDiffOn ℝ 1 ψo univ := (hψo_cd.of_le (by simp)).contDiffOn
        have hds := TauCeti.dslope_eq_integral_deriv isOpen_univ hd_on (c := 0) (w := r)
          (subset_univ _)
        simpa [q, H, zero_add, smul_eq_mul] using hds
      rwa [hH_eq]
    have hq_even : ∀ r : ℝ, q (-r) = q r := fun r ↦ by
      by_cases hr : r = 0
      · subst hr; simp
      · dsimp only [q]
        rw [dslope_of_ne _ (neg_ne_zero.mpr hr), dslope_of_ne _ hr, slope_def_field,
          slope_def_field, sub_zero, sub_zero, hψo0, sub_zero, sub_zero, hψo_neg, neg_div_neg_eq]
    obtain ⟨φ₀, hφ₀_cd, hφ₀_eq⟩ := ContDiff.exists_contDiff_comp_sq_of_even hq_cd hq_even
    have hψo_mul : ∀ r : ℝ, ψo r = r * φ₀ (r ^ 2) := fun r ↦ by
      have h1 : (r - 0) • q r = ψo r - ψo 0 := sub_smul_dslope ψo 0 r
      rw [sub_zero, hψo0, sub_zero, smul_eq_mul, hφ₀_eq r] at h1
      exact h1.symm
    have hφ₀_0 : φ₀ 0 = 1 := by
      have h1 : φ₀ 0 = deriv ψo 0 := by
        simpa [q] using (hφ₀_eq 0).symm.trans (dslope_same ψo 0)
      have hhas := symmExt_hasDerivAt (-1) (hcd.of_le (by simp))
        (by
          have hz := heven 0
          simp only [mul_zero, iteratedDerivWithin_zero] at hz
          rw [hz, mul_zero])
        (Or.inl rfl) 0
      rw [h1, hhas.deriv, symmExt_of_nonneg (-(-1)) _ le_rfl, hd1]
    have hφ₀_pos : ∀ s ∈ Ici (0 : ℝ), 0 < φ₀ s := by
      intro s (hs : 0 ≤ s)
      rcases hs.eq_or_lt with rfl | hsq_pos
      · linarith [hφ₀_0]
      · have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hsq_pos.le
        have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hsq_pos
        have hmul : ψ (Real.sqrt s) = Real.sqrt s * φ₀ s := by
          have h1 := hψo_mul (Real.sqrt s)
          rw [hsq] at h1
          change symmExt (-1) ψ (Real.sqrt s) = Real.sqrt s * φ₀ s at h1
          rwa [symmExt_of_nonneg (-1) ψ hsqrt_pos.le] at h1
        have hψpos : 0 < ψ (Real.sqrt s) := hpos (Real.sqrt s) hsqrt_pos
        rw [hmul] at hψpos
        exact pos_of_mul_pos_right hψpos hsqrt_pos.le
    refine ⟨φ₀, hφ₀_cd, hφ₀_0, hφ₀_pos, fun r (hr : 0 ≤ r) ↦ ?_⟩
    have h1 := hψo_mul r
    change symmExt (-1) ψ r = r * φ₀ (r ^ 2) at h1
    rwa [symmExt_of_nonneg (-1) ψ hr] at h1
  · rintro ⟨φ, hφ_cd, hφ0, hφ_pos, hψ_eq⟩
    let ψtilde : ℝ → ℝ := fun r ↦ r * φ (r ^ 2)
    have hψtilde_cd : ContDiff ℝ ∞ ψtilde :=
      contDiff_id.mul (hφ_cd.comp (contDiff_id.pow 2))
    have heqOn : EqOn ψ ψtilde (Ici 0) := fun r hr ↦ hψ_eq r hr
    have hcd : ContDiffOn ℝ ∞ ψ (Ici 0) := hψtilde_cd.contDiffOn.congr heqOn
    have hpos : ∀ r ∈ Ioi (0 : ℝ), 0 < ψ r := fun r (hr : 0 < r) ↦ by
      rw [hψ_eq r hr.le]
      exact mul_pos hr (hφ_pos (r ^ 2) (sq_nonneg r))
    have hderiv_at0 : deriv ψtilde 0 = 1 := by
      have h1 : HasDerivAt (fun r : ℝ ↦ φ (r ^ 2)) (deriv φ (0 ^ 2) * (2 * 0)) 0 :=
        ((hφ_cd.differentiable (by simp) (0 ^ 2)).hasDerivAt).comp (0 : ℝ)
          (by simpa using hasDerivAt_pow 2 (0 : ℝ))
      have h2 : HasDerivAt ψtilde (1 * φ (0 ^ 2) + 0 * (deriv φ (0 ^ 2) * (2 * 0))) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul h1
      simpa [hφ0] using h2.deriv
    have hd1 : derivWithin ψ (Ici 0) 0 = 1 := by
      rw [derivWithin_congr heqOn (heqOn self_mem_Ici),
        (hψtilde_cd.differentiable (by simp) 0).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffWithinAt_Ici 0),
        hderiv_at0]
    have hodd : ∀ r : ℝ, ψtilde (-r) = -ψtilde r := fun r ↦ by
      simp [ψtilde]
    have heven : ∀ k : ℕ, iteratedDerivWithin (2 * k) ψ (Ici 0) 0 = 0 := fun k ↦ by
      rw [iteratedDerivWithin_congr heqOn self_mem_Ici,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
          (hψtilde_cd.contDiffAt.of_le (by
            change (((2 * k : ℕ) : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
            exact WithTop.coe_le_coe.mpr le_top)) self_mem_Ici]
      have hneg := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv (2 * k) f 0)
        (funext hodd : (fun r ↦ ψtilde (-r)) = fun r ↦ -ψtilde r)
      rw [iteratedDeriv_comp_neg, iteratedDeriv_fun_neg, neg_zero,
        Even.neg_one_pow (even_two_mul k), one_smul] at hneg
      linarith
    exact ⟨hcd, hpos, hd1, heven⟩

/-- Smooth even factor `φ : ℝ → ℝ` extracted from `hψ : IsRiemannianModelProfile ψ` via
`isRiemannianModelProfile_iff_exists_evenFactor`: `φ` is `C^∞` everywhere on `ℝ`, satisfies
`φ 0 = 1` and `φ s > 0` for all `s ≥ 0`, and represents `ψ r = r * φ (r ^ 2)` for all `r ≥ 0`. -/
def IsRiemannianModelProfile.evenFactor {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ) : ℝ → ℝ :=
  (isRiemannianModelProfile_iff_exists_evenFactor.mp hψ).choose

theorem IsRiemannianModelProfile.contDiff_evenFactor {ψ : ℝ → ℝ}
    (hψ : IsRiemannianModelProfile ψ) :
    ContDiff ℝ ∞ hψ.evenFactor :=
  (isRiemannianModelProfile_iff_exists_evenFactor.mp hψ).choose_spec.1

@[simp]
theorem IsRiemannianModelProfile.evenFactor_zero {ψ : ℝ → ℝ}
    (hψ : IsRiemannianModelProfile ψ) :
    hψ.evenFactor 0 = 1 :=
  (isRiemannianModelProfile_iff_exists_evenFactor.mp hψ).choose_spec.2.1

theorem IsRiemannianModelProfile.evenFactor_pos {ψ : ℝ → ℝ}
    (hψ : IsRiemannianModelProfile ψ) {s : ℝ} (hs : 0 ≤ s) :
    0 < hψ.evenFactor s :=
  (isRiemannianModelProfile_iff_exists_evenFactor.mp hψ).choose_spec.2.2.1 s hs

theorem IsRiemannianModelProfile.eq_mul_evenFactor {ψ : ℝ → ℝ}
    (hψ : IsRiemannianModelProfile ψ) {r : ℝ} (hr : 0 ≤ r) :
    ψ r = r * hψ.evenFactor (r ^ 2) :=
  (isRiemannianModelProfile_iff_exists_evenFactor.mp hψ).choose_spec.2.2.2 r hr

/-- Every `IsRiemannianModelProfile ψ` restricts on every compact interval `[0, R]` (`0 < R`) to a
`IsSmoothWarpedBallProfile R (fun r ↦ r * hψ.evenFactor (r ^ 2))`. -/
theorem IsRiemannianModelProfile.isSmoothWarpedBallProfile {ψ : ℝ → ℝ}
    (hψ : IsRiemannianModelProfile ψ) {R : ℝ} (hR : 0 < R) :
    IsSmoothWarpedBallProfile R (fun r ↦ r * hψ.evenFactor (r ^ 2)) :=
  isSmoothWarpedBallProfile_iff.mpr
    ⟨hR, hψ.evenFactor, hψ.contDiff_evenFactor, hψ.evenFactor_zero,
      fun _ hs ↦ hψ.evenFactor_pos hs.1, fun _ ↦ rfl⟩

/-- On `[0, ∞)`, `IsRiemannianModelProfile.evenFactor` agrees with `ψ r / r` for `r > 0`. -/
theorem IsRiemannianModelProfile.evenFactor_sq_eq_div {ψ : ℝ → ℝ}
    (hψ : IsRiemannianModelProfile ψ) {r : ℝ} (hr : 0 < r) :
    hψ.evenFactor (r ^ 2) = ψ r / r := by
  rw [hψ.eq_mul_evenFactor hr.le, mul_div_cancel_left₀ _ hr.ne']

/-- For `r > 0`, `ψ'(r) = φ(r²) + 2 r² φ'(r²)` in terms of `hψ.evenFactor`. -/
theorem IsRiemannianModelProfile.deriv_eq_evenFactor {ψ : ℝ → ℝ}
    (hψ : IsRiemannianModelProfile ψ) {r : ℝ} (hr : 0 < r) :
    deriv ψ r = hψ.evenFactor (r ^ 2) + 2 * r ^ 2 * deriv hψ.evenFactor (r ^ 2) := by
  have hcont_φ := hψ.contDiff_evenFactor
  let g : ℝ → ℝ := fun t ↦ t * hψ.evenFactor (t ^ 2)
  have heq : ψ =ᶠ[𝓝 r] g :=
    Filter.eventually_of_mem (Ioi_mem_nhds hr) fun t ht ↦ hψ.eq_mul_evenFactor (le_of_lt ht)
  rw [heq.deriv_eq]
  have h1 : HasDerivAt (fun t : ℝ ↦ hψ.evenFactor (t ^ 2))
      (deriv hψ.evenFactor (r ^ 2) * (2 * r)) r :=
    ((hcont_φ.differentiable (by simp) (r ^ 2)).hasDerivAt).comp r
      (by simpa using hasDerivAt_pow 2 r)
  have h2 : HasDerivAt g
      (1 * hψ.evenFactor (r ^ 2) + r * (deriv hψ.evenFactor (r ^ 2) * (2 * r))) r :=
    (hasDerivAt_id r).mul h1
  rw [h2.deriv]
  ring

/-- For `r > 0`, `ψ''(r) = 6 r φ'(r²) + 4 r³ φ''(r²)` in terms of `hψ.evenFactor`. -/
theorem IsRiemannianModelProfile.deriv_deriv_eq_evenFactor {ψ : ℝ → ℝ}
    (hψ : IsRiemannianModelProfile ψ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv ψ) r =
      6 * r * deriv hψ.evenFactor (r ^ 2) +
        4 * r ^ 3 * deriv (deriv hψ.evenFactor) (r ^ 2) := by
  have hφ := hψ.contDiff_evenFactor
  have hφ' : ContDiff ℝ ∞ (deriv hψ.evenFactor) := (contDiff_infty_iff_deriv.mp hφ).2
  have hev : deriv ψ =ᶠ[𝓝 r]
      fun t : ℝ ↦ hψ.evenFactor (t ^ 2) + 2 * t ^ 2 * deriv hψ.evenFactor (t ^ 2) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hr) fun t ht ↦ hψ.deriv_eq_evenFactor ht
  rw [hev.deriv_eq]
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h1 : HasDerivAt (fun t : ℝ ↦ hψ.evenFactor (t ^ 2))
      (deriv hψ.evenFactor (r ^ 2) * (2 * r)) r :=
    ((hφ.differentiable (by simp) (r ^ 2)).hasDerivAt).comp r hsq
  have h2a : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * r) r :=
    (hsq.const_mul 2).congr_deriv (by ring)
  have h2b : HasDerivAt (fun t : ℝ ↦ deriv hψ.evenFactor (t ^ 2))
      (deriv (deriv hψ.evenFactor) (r ^ 2) * (2 * r)) r := by
    change HasDerivAt (deriv hψ.evenFactor ∘ fun t : ℝ ↦ t ^ 2) _ r
    exact ((hφ'.differentiable (by simp) (r ^ 2)).hasDerivAt).comp r hsq
  have hsum : HasDerivAt
      (fun t : ℝ ↦ hψ.evenFactor (t ^ 2) + 2 * t ^ 2 * deriv hψ.evenFactor (t ^ 2))
      (deriv hψ.evenFactor (r ^ 2) * (2 * r) +
        (4 * r * deriv hψ.evenFactor (r ^ 2) +
          2 * r ^ 2 * (deriv (deriv hψ.evenFactor) (r ^ 2) * (2 * r)))) r := by
    convert h1.add (h2a.mul h2b) using 1
  rw [hsum.deriv]
  ring

end WhitneyFactorization

/-! ### Part 2: Positive and Negative Profile Witnesses -/

section ProfileWitnesses

/-- Flat Euclidean radial profile `ψ(r) = r` satisfies `IsRiemannianModelProfile`. -/
theorem isRiemannianModelProfile_id : IsRiemannianModelProfile id :=
  isRiemannianModelProfile_iff_exists_evenFactor.mpr
    ⟨fun _ ↦ 1, contDiff_const, rfl, fun _ _ ↦ zero_lt_one, fun r _ ↦ (mul_one r).symm⟩

private lemma radius_ofScalars_sinhEven :
    (FormalMultilinearSeries.ofScalars ℝ (fun k : ℕ ↦ (Nat.factorial (2 * k + 1) : ℝ)⁻¹)).radius =
      ⊤ := by
  let c : ℕ → ℝ := fun k ↦ (Nat.factorial (2 * k + 1) : ℝ)⁻¹
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ c
    (Eventually.of_forall fun k ↦
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) ?_
  have hupper : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) hupper
  have hfac : (Nat.factorial (2 * k.succ + 1) : ℝ) =
      (((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ)) * (Nat.factorial (2 * k + 1) : ℝ) := by
    have hnat :
        Nat.factorial (2 * k.succ + 1) = (2 * k + 3) * (2 * k + 2) * Nat.factorial (2 * k + 1) := by
      rw [show 2 * k.succ + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ, mul_assoc]
    exact_mod_cast hnat
  have heq : ‖c k.succ‖ / ‖c k‖ =
      1 / (((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ)) := by
    dsimp [c]
    simp only [abs_inv, Nat.abs_cast]
    rw [hfac]
    have hf1 : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h23 : ((2 * k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    have h22 : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hf1, h23, h22]
  rw [heq]
  have hle : ((k + 1 : ℕ) : ℝ) ≤ ((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) := by
    push_cast; nlinarith
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) hle

private def sinhEvenFactor (s : ℝ) : ℝ :=
  ∑' k : ℕ, (Nat.factorial (2 * k + 1) : ℝ)⁻¹ * s ^ k

private lemma contDiff_sinhEvenFactor : ContDiff ℝ ∞ sinhEvenFactor := by
  let c : ℕ → ℝ := fun k ↦ (Nat.factorial (2 * k + 1) : ℝ)⁻¹
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hfun : sinhEvenFactor = p.sum := by
    ext s
    simp only [sinhEvenFactor, p, c, FormalMultilinearSeries.sum,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  have hfps : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
    rw [← radius_ofScalars_sinhEven]
    exact p.hasFPowerSeriesOnBall (by rw [radius_ofScalars_sinhEven]; simp)
  have han : AnalyticOnNhd ℝ p.sum univ := by
    rw [show (univ : Set ℝ) = Metric.eball (0 : ℝ) (⊤ : ENNReal) from by ext x; simp]
    exact hfps.analyticOnNhd
  rw [hfun]
  exact han.contDiff

private lemma sinh_eq_mul_sinhEvenFactor (r : ℝ) : Real.sinh r = r * sinhEvenFactor (r ^ 2) := by
  rw [Real.sinh_eq_tsum, sinhEvenFactor]
  have hsumm : Summable fun k : ℕ ↦ (Nat.factorial (2 * k + 1) : ℝ)⁻¹ * (r ^ 2) ^ k := by
    let p := FormalMultilinearSeries.ofScalars ℝ (fun k : ℕ ↦ (Nat.factorial (2 * k + 1) : ℝ)⁻¹)
    have hmem : r ^ 2 ∈ Metric.eball (0 : ℝ) p.radius := by
      rw [radius_ofScalars_sinhEven]; simp
    have hs := p.summable hmem
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs
  rw [← hsumm.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [← pow_mul, div_eq_inv_mul]; ring

/-- Hyperbolic radial profile `Real.sinh` satisfies `IsRiemannianModelProfile`. -/
theorem isRiemannianModelProfile_sinh : IsRiemannianModelProfile Real.sinh := by
  refine isRiemannianModelProfile_iff_exists_evenFactor.mpr
    ⟨sinhEvenFactor, contDiff_sinhEvenFactor, ?_, ?_, fun r _ ↦ sinh_eq_mul_sinhEvenFactor r⟩
  · have h0 : sinhEvenFactor 0 = ∑' k : ℕ, if k = 0 then (1 : ℝ) else 0 := by
      refine tsum_congr fun k ↦ ?_
      cases k with
      | zero => simp
      | succ k => simp
    rw [h0, tsum_ite_eq]
  · intro s (hs : 0 ≤ s)
    rcases hs.eq_or_lt with rfl | hs_pos
    · have h0 : sinhEvenFactor 0 = ∑' k : ℕ, if k = 0 then (1 : ℝ) else 0 := by
        refine tsum_congr fun k ↦ ?_
        cases k with
        | zero => simp
        | succ k => simp
      rw [h0, tsum_ite_eq]; norm_num
    · have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
      have hmul : Real.sinh (Real.sqrt s) = Real.sqrt s * sinhEvenFactor s := by
        simpa [Real.sq_sqrt hs] using sinh_eq_mul_sinhEvenFactor (Real.sqrt s)
      have hsp : 0 < Real.sinh (Real.sqrt s) := Real.sinh_pos_iff.mpr hsqrt
      rw [hmul] at hsp
      exact pos_of_mul_pos_right hsp hsqrt.le

/-- Nonnegative cubic radial profile `r ↦ r + c * r ^ 3` (`0 ≤ c`) satisfies
`IsRiemannianModelProfile`. -/
theorem isRiemannianModelProfile_add_cube {c : ℝ} (hc : 0 ≤ c) :
    IsRiemannianModelProfile (fun r ↦ r + c * r ^ 3) := by
  refine isRiemannianModelProfile_iff_exists_evenFactor.mpr
    ⟨fun s ↦ 1 + c * s, contDiff_const.add (contDiff_const.mul contDiff_id),
      by ring, fun s (hs : 0 ≤ s) ↦ by nlinarith, fun r _ ↦ by ring⟩

/-- Negative sharpness witness: `r ↦ r ^ 2` fails `IsRiemannianModelProfile` because
`ψ'(0) = 0 ≠ 1`. -/
theorem not_isRiemannianModelProfile_sq : ¬ IsRiemannianModelProfile (fun r : ℝ ↦ r ^ 2) := by
  rintro ⟨_, _, hd, _⟩
  have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (0 : ℝ) 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  rw [h1.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)] at hd
  norm_num at hd

/-- Negative sharpness witness: `r ↦ r + r ^ 2` satisfies `ψ > 0` on `(0, ∞)` and `ψ'(0) = 1`,
yet fails `IsRiemannianModelProfile` because `ψ''(0) = 2 ≠ 0`. -/
theorem not_isRiemannianModelProfile_add_sq :
    ¬ IsRiemannianModelProfile (fun r : ℝ ↦ r + r ^ 2) := by
  rintro ⟨_, _, _, heven⟩
  have h2 := heven 1
  simp only [mul_one] at h2
  have hcd : ContDiffAt ℝ 2 (fun r : ℝ ↦ r + r ^ 2) 0 :=
    (contDiff_id.add (contDiff_id.pow 2)).contDiffAt
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcd self_mem_Ici] at h2
  have hderiv : deriv (fun r : ℝ ↦ r + r ^ 2) = fun r : ℝ ↦ 1 + 2 * r := by
    funext r
    have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 r := hasDerivAt_id r
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact (h1.add h2).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv] at h2
  have hd2 : HasDerivAt (fun r : ℝ ↦ 1 + 2 * r) (2 : ℝ) 0 := by
    have hc : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
    have hl : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    have hsum : HasDerivAt (fun r : ℝ ↦ (1 : ℝ) + 2 * r) (0 + 2) 0 := hc.add hl
    simpa only [zero_add] using hsum
  rw [hd2.deriv] at h2
  norm_num at h2

end ProfileWitnesses

/-! ### Part 3: Global Smooth Riemannian Model Metric and Carrier `RiemannianModel m hψ` -/

section ModelMetricAndCarrier

local notation "ESp " m:arg => EuclideanSpace ℝ (Fin (m + 1))

private def modelAmbientBilin (m : ℕ) (φ : ℝ → ℝ) (y : ESp m) :
    TangentSpace 𝓘(ℝ, ESp m) y →L[ℝ] TangentSpace 𝓘(ℝ, ESp m) y →L[ℝ] ℝ :=
  let τ : TangentSpace 𝓘(ℝ, ESp m) y →L[ℝ] ESp m :=
    (NormedSpace.fromTangentSpace y).toContinuousLinearMap
  let l : TangentSpace 𝓘(ℝ, ESp m) y →L[ℝ] ℝ := (innerSL ℝ y).comp τ
  (φ (‖y‖ ^ 2) ^ 2) • (riemannianMetricVectorSpace (ESp m)).inner y +
    (warpedProfileAuxPsi φ (‖y‖ ^ 2)) • (l.smulRight l)

private lemma modelAmbientBilin_apply (m : ℕ) (φ : ℝ → ℝ) (y : ESp m)
    (v w : TangentSpace 𝓘(ℝ, ESp m) y) :
    modelAmbientBilin m φ y v w =
      φ (‖y‖ ^ 2) ^ 2 *
          inner ℝ (NormedSpace.fromTangentSpace y v) (NormedSpace.fromTangentSpace y w) +
        warpedProfileAuxPsi φ (‖y‖ ^ 2) *
          inner ℝ y (NormedSpace.fromTangentSpace y v) *
          inner ℝ y (NormedSpace.fromTangentSpace y w) := by
  simp only [modelAmbientBilin, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul,
    ContinuousLinearEquiv.coe_coe]
  change φ (‖y‖ ^ 2) ^ 2 *
      inner ℝ (NormedSpace.fromTangentSpace y v) (NormedSpace.fromTangentSpace y w) + _ = _
  ring

private lemma modelAmbientBilin_symm (m : ℕ) (φ : ℝ → ℝ) (y : ESp m)
    (v w : TangentSpace 𝓘(ℝ, ESp m) y) :
    modelAmbientBilin m φ y v w = modelAmbientBilin m φ y w v := by
  simp only [modelAmbientBilin_apply, real_inner_comm]
  ring

private lemma contMDiffAt_modelAmbientBilin (m : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (y₀ : ESp m) :
    ContMDiffAt 𝓘(ℝ, ESp m)
      (𝓘(ℝ, ESp m).prod 𝓘(ℝ, ESp m →L[ℝ] ESp m →L[ℝ] ℝ)) ∞
      (fun y : ESp m ↦ TotalSpace.mk' (ESp m →L[ℝ] ESp m →L[ℝ] ℝ)
        (E := fun y : ESp m ↦
          TangentSpace 𝓘(ℝ, ESp m) y →L[ℝ] TangentSpace 𝓘(ℝ, ESp m) y →L[ℝ] ℝ)
        y (modelAmbientBilin m φ y)) y₀ := by
  rw [contMDiffAt_section_iff y₀]
  have hs : ContDiff ℝ ∞ (fun y : ESp m ↦ ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  have hc1 : ContDiff ℝ ∞ (fun y : ESp m ↦ φ (‖y‖ ^ 2) ^ 2) := (hφ.comp hs).pow 2
  have hc2 : ContDiff ℝ ∞ (fun y : ESp m ↦ warpedProfileAuxPsi φ (‖y‖ ^ 2)) :=
    (contDiff_warpedProfileAuxPsi hφ).comp hs
  let innerBL : ESp m →L[ℝ] ESp m →L[ℝ] ℝ :=
    { toFun := fun v ↦ innerSL ℝ v
      map_add' := fun u v ↦ by ext w; simp
      map_smul' := fun c u ↦ by ext w; simp
      cont := (innerSL ℝ).continuous }
  have hbil : IsBoundedBilinearMap ℝ
      (fun p : (ESp m →L[ℝ] ℝ) × (ESp m →L[ℝ] ℝ) ↦ p.1.smulRight p.2) :=
    { add_left := fun _ _ _ ↦ by ext v; simp [add_smul]
      smul_left := fun _ _ _ ↦ by ext v; simp [smul_smul]
      add_right := fun _ _ _ ↦ by ext v; simp [smul_add]
      smul_right := fun a c l ↦ by
        ext v; simp [ContinuousLinearMap.smulRight_apply, smul_comm (c v) a]
      bound := ⟨1, zero_lt_one, fun c l ↦ by
        rw [one_mul, ContinuousLinearMap.opNorm_le_iff (mul_nonneg (norm_nonneg c) (norm_nonneg l))]
        intro v; rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
        calc |c v| * ‖l‖ ≤ (‖c‖ * ‖v‖) * ‖l‖ :=
            mul_le_mul_of_nonneg_right (c.le_opNorm v) (norm_nonneg l)
          _ = ‖c‖ * ‖l‖ * ‖v‖ := by ring⟩ }
  have hsmul : ContDiff ℝ ∞ (fun y : ESp m ↦ (innerSL ℝ y).smulRight (innerSL ℝ y)) :=
    hbil.contDiff.comp ((innerSL ℝ (E := ESp m)).contDiff.prodMk
      (innerSL ℝ (E := ESp m)).contDiff)
  have hcd : ContDiff ℝ ∞ (fun y : ESp m ↦
      (φ (‖y‖ ^ 2) ^ 2) • innerBL +
        (warpedProfileAuxPsi φ (‖y‖ ^ 2)) • ((innerSL ℝ y).smulRight (innerSL ℝ y))) :=
    (hc1.smul contDiff_const).add (hc2.smul hsmul)
  refine hcd.contDiffAt.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards with y
  ext v w
  rw [Bundle.trivializationAt_bilinearForm_apply (by simp : y ∈ (chartAt (ESp m) y₀).source)]
  have htc : ∀ u : ESp m, tangentCoordChange 𝓘(ℝ, ESp m) y₀ y y u = u := fun _ ↦ by simp
  simp only [htc]
  change modelAmbientBilin m φ y
      ((NormedSpace.fromTangentSpace y).symm v) ((NormedSpace.fromTangentSpace y).symm w) = _
  rw [modelAmbientBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    innerSL_apply_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, innerBL]
  ring

private def modelBilinSection (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ) :
    BilinearSection (𝓡 (m + 1)) (ESp m)
      (fun x : ESp m ↦ TangentSpace (𝓡 (m + 1)) x) ℝ ∞ where
  toFun x := modelAmbientBilin m hψ.evenFactor x
  contMDiff_toFun x₀ := contMDiffAt_modelAmbientBilin m hψ.contDiff_evenFactor x₀

private lemma modelBilinSection_mem (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ) :
    modelBilinSection m hψ ∈
      positiveDefiniteBilinearSections (𝓡 (m + 1)) ∞ (ESp m)
        (fun x : ESp m ↦ TangentSpace (𝓡 (m + 1)) x) := by
  rw [mem_positiveDefiniteBilinearSections]
  refine ⟨(mem_symmetricBilinearSections _).2 fun x v w ↦
    modelAmbientBilin_symm m hψ.evenFactor x v w, fun x v hv ↦ ?_⟩
  let u : ESp m := NormedSpace.fromTangentSpace x v
  have hu : u ≠ 0 := fun h0 ↦ hv ((NormedSpace.fromTangentSpace x).map_eq_zero_iff.mp h0)
  have hphi : 0 < hψ.evenFactor (‖x‖ ^ 2) := hψ.evenFactor_pos (sq_nonneg ‖x‖)
  change 0 < modelAmbientBilin m hψ.evenFactor x v v
  rw [modelAmbientBilin_apply]
  change 0 < hψ.evenFactor (‖x‖ ^ 2) ^ 2 * inner ℝ u u +
    warpedProfileAuxPsi hψ.evenFactor (‖x‖ ^ 2) * inner ℝ x u * inner ℝ x u
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      hψ.evenFactor_zero, one_pow, one_mul, inner_zero_left]
    simpa using real_inner_self_pos.mpr hu
  · have hnx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    let uPerp : ESp m := u - (inner ℝ x u / ‖x‖ ^ 2) • x
    have hnorm : inner ℝ u u = inner ℝ x u ^ 2 / ‖x‖ ^ 2 + inner ℝ uPerp uPerp := by
      dsimp only [uPerp]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm u x, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      field_simp [hnx0]; ring
    have hpsi := sq_add_mul_warpedProfileAuxPsi_eq_one hψ.contDiff_evenFactor hψ.evenFactor_zero
      (‖x‖ ^ 2)
    have hval : hψ.evenFactor (‖x‖ ^ 2) ^ 2 * inner ℝ u u +
          warpedProfileAuxPsi hψ.evenFactor (‖x‖ ^ 2) * inner ℝ x u * inner ℝ x u =
        hψ.evenFactor (‖x‖ ^ 2) ^ 2 * inner ℝ uPerp uPerp + inner ℝ x u ^ 2 / ‖x‖ ^ 2 := by
      rw [hnorm]
      field_simp [hnx0]
      linear_combination inner ℝ x u ^ 2 * hpsi
    rw [hval]
    have hc : 0 < min (hψ.evenFactor (‖x‖ ^ 2) ^ 2) 1 := lt_min (sq_pos_of_pos hphi) one_pos
    have h1 := mul_le_mul_of_nonneg_right
      (min_le_left (hψ.evenFactor (‖x‖ ^ 2) ^ 2) 1)
      (real_inner_self_nonneg (x := uPerp))
    have h2 := mul_le_mul_of_nonneg_right
      (min_le_right (hψ.evenFactor (‖x‖ ^ 2) ^ 2) 1)
      (div_nonneg (sq_nonneg (inner ℝ x u)) (sq_nonneg ‖x‖))
    have hge : min (hψ.evenFactor (‖x‖ ^ 2) ^ 2) 1 * inner ℝ u u ≤
        hψ.evenFactor (‖x‖ ^ 2) ^ 2 * inner ℝ uPerp uPerp + inner ℝ x u ^ 2 / ‖x‖ ^ 2 := by
      rw [hnorm, mul_add]; linarith [h1, h2]
    linarith [mul_pos hc (real_inner_self_pos.mpr hu)]

/-- The global smooth rotationally symmetric Riemannian metric `dr² + ψ(r)² g_{S^m}` on
`EuclideanSpace ℝ (Fin (m + 1))` associated to a smooth Riemannian model profile `ψ`. -/
def riemannianModelMetric (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ) :
    ContMDiffRiemannianMetric (𝓡 (m + 1)) ∞ (ESp m)
      (fun x : ESp m ↦ TangentSpace (𝓡 (m + 1)) x) :=
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    (modelBilinSection m hψ) (modelBilinSection_mem m hψ)

/-- Explicit inner-product formula for `riemannianModelMetric m hψ` on
`EuclideanSpace ℝ (Fin (m + 1))`. -/
@[simp]
theorem riemannianModelMetric_inner (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ)
    (x : ESp m) (v w : TangentSpace (𝓡 (m + 1)) x) :
    (riemannianModelMetric m hψ).inner x v w =
      hψ.evenFactor (‖x‖ ^ 2) ^ 2 *
          inner ℝ (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w) +
        warpedProfileAuxPsi hψ.evenFactor (‖x‖ ^ 2) *
          inner ℝ x (NormedSpace.fromTangentSpace x v) *
          inner ℝ x (NormedSpace.fromTangentSpace x w) := by
  rw [riemannianModelMetric, ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
  exact modelAmbientBilin_apply m hψ.evenFactor x v w

/-- Global smooth `(m + 1)`-dimensional rotationally symmetric Riemannian model manifold
`(ℝ^{m+1}, dr² + ψ(r)² g_{S^m})` built via `TauCeti.WithMetric`. -/
abbrev RiemannianModel (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ) :=
  TauCeti.WithMetric (riemannianModelMetric m hψ)

instance instT2SpaceRiemannianModel (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ) :
    T2Space (RiemannianModel m hψ) :=
  (WithMetric.homeomorph (riemannianModelMetric m hψ)).isEmbedding.t2Space

instance instT3SpaceRiemannianModel (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ) :
    T3Space (RiemannianModel m hψ) :=
  (WithMetric.homeomorph (riemannianModelMetric m hψ)).symm.t3Space

instance instSecondCountableTopologyRiemannianModel (m : ℕ) {ψ : ℝ → ℝ}
    (hψ : IsRiemannianModelProfile ψ) : SecondCountableTopology (RiemannianModel m hψ) :=
  (WithMetric.homeomorph (riemannianModelMetric m hψ)).isInducing.secondCountableTopology

instance instConnectedSpaceRiemannianModel (m : ℕ) {ψ : ℝ → ℝ}
    (hψ : IsRiemannianModelProfile ψ) : ConnectedSpace (RiemannianModel m hψ) :=
  (WithMetric.homeomorph (riemannianModelMetric m hψ)).symm.surjective.connectedSpace
    (WithMetric.homeomorph (riemannianModelMetric m hψ)).symm.continuous

instance instBoundarylessManifoldRiemannianModel (m : ℕ) {ψ : ℝ → ℝ}
    (hψ : IsRiemannianModelProfile ψ) : BoundarylessManifold (𝓡 (m + 1)) (RiemannianModel m hψ) :=
  inferInstance

instance instIsManifoldOneRiemannianModel (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ) :
    IsManifold (𝓡 (m + 1)) 1 (RiemannianModel m hψ) :=
  IsManifold.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)

instance instIsManifoldTwoRiemannianModel (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ) :
    IsManifold (𝓡 (m + 1)) 2 (RiemannianModel m hψ) :=
  IsManifold.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)

instance instIsManifoldOneAddOneRiemannianModel (m : ℕ) {ψ : ℝ → ℝ}
    (hψ : IsRiemannianModelProfile ψ) :
    IsManifold (𝓡 (m + 1)) (1 + 1) (RiemannianModel m hψ) :=
  IsManifold.of_le (show (1 + 1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)

instance instIsContMDiffRiemannianBundleOneRiemannianModel (m : ℕ) {ψ : ℝ → ℝ}
    (hψ : IsRiemannianModelProfile ψ) :
    IsContMDiffRiemannianBundle (𝓡 (m + 1)) 1 (ESp m)
      (fun x : RiemannianModel m hψ ↦ TangentSpace (𝓡 (m + 1)) x) :=
  IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)

instance instIsContMDiffRiemannianBundleTwoRiemannianModel (m : ℕ) {ψ : ℝ → ℝ}
    (hψ : IsRiemannianModelProfile ψ) :
    IsContMDiffRiemannianBundle (𝓡 (m + 1)) 2 (ESp m)
      (fun x : RiemannianModel m hψ ↦ TangentSpace (𝓡 (m + 1)) x) :=
  IsContMDiffRiemannianBundle.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)

end ModelMetricAndCarrier

/-! ### Part 4: Pole, Radial Coordinate, Geodesic Balls, Polar Coordinates, and Flat Isometry -/

section PolarAndFlat

local notation "ESp " m:arg => EuclideanSpace ℝ (Fin (m + 1))

/-- The pole `0` of the Riemannian model manifold `RiemannianModel m hψ`. -/
def modelPole (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ) : RiemannianModel m hψ :=
  WithMetric.toWithMetric (riemannianModelMetric m hψ) 0

/-- Definitional unfolding of `modelPole m hψ`. -/
theorem modelPole_def (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ) :
    modelPole m hψ = WithMetric.toWithMetric (riemannianModelMetric m hψ) 0 := by
  rw [modelPole]

@[simp]
theorem ofWithMetric_modelPole (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ) :
    (modelPole m hψ).ofWithMetric = 0 := by
  rw [modelPole_def, WithMetric.ofWithMetric_toWithMetric]

/-- The geodesic radial coordinate `r(x) = ‖x.ofWithMetric‖` from the pole `modelPole m hψ`. -/
def modelRadius {m : ℕ} {ψ : ℝ → ℝ} {hψ : IsRiemannianModelProfile ψ}
    (x : RiemannianModel m hψ) : ℝ :=
  ‖x.ofWithMetric‖

/-- Definitional unfolding of `modelRadius x`. -/
theorem modelRadius_def {m : ℕ} {ψ : ℝ → ℝ} {hψ : IsRiemannianModelProfile ψ}
    (x : RiemannianModel m hψ) :
    modelRadius x = ‖x.ofWithMetric‖ := by
  rw [modelRadius]

@[simp]
theorem modelRadius_toWithMetric {m : ℕ} {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ)
    (v : ESp m) :
    modelRadius (WithMetric.toWithMetric (riemannianModelMetric m hψ) v) = ‖v‖ := by
  rw [modelRadius_def, WithMetric.ofWithMetric_toWithMetric]

@[simp]
theorem modelRadius_modelPole (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ) :
    modelRadius (modelPole m hψ) = 0 := by
  simp [modelRadius_def]

theorem modelRadius_nonneg {m : ℕ} {ψ : ℝ → ℝ} {hψ : IsRiemannianModelProfile ψ}
    (x : RiemannianModel m hψ) :
    0 ≤ modelRadius x :=
  norm_nonneg _

@[simp]
theorem modelRadius_eq_zero_iff {m : ℕ} {ψ : ℝ → ℝ} {hψ : IsRiemannianModelProfile ψ}
    {x : RiemannianModel m hψ} :
    modelRadius x = 0 ↔ x = modelPole m hψ := by
  rw [modelRadius_def, norm_eq_zero, ← ofWithMetric_modelPole m hψ, WithMetric.ofWithMetric_inj]

theorem modelRadius_pos_of_ne {m : ℕ} {ψ : ℝ → ℝ} {hψ : IsRiemannianModelProfile ψ}
    {x : RiemannianModel m hψ} (hx : x ≠ modelPole m hψ) :
    0 < modelRadius x :=
  lt_of_le_of_ne (modelRadius_nonneg x) (fun h ↦ hx (modelRadius_eq_zero_iff.mp h.symm))

/-- Extended-radius open ball `B(o, R)` centered at `modelPole m hψ`. -/
def modelBall (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ) (R : ℝ≥0∞) :
    Set (RiemannianModel m hψ) :=
  {x : RiemannianModel m hψ | ENNReal.ofReal (modelRadius x) < R}

@[simp]
theorem mem_modelBall_iff {m : ℕ} {ψ : ℝ → ℝ} {hψ : IsRiemannianModelProfile ψ}
    (x : RiemannianModel m hψ) (R : ℝ≥0∞) :
    x ∈ modelBall m hψ R ↔ ENNReal.ofReal (modelRadius x) < R :=
  Iff.rfl

@[simp]
theorem modelBall_top (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ) :
    modelBall m hψ ⊤ = Set.univ := by
  ext x; simp [ENNReal.ofReal_lt_top]

@[simp]
theorem modelBall_zero (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ) :
    modelBall m hψ 0 = ∅ := by
  ext x; simp

theorem modelBall_ofReal (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ)
    {R : ℝ} (hR : 0 ≤ R) :
    modelBall m hψ (ENNReal.ofReal R) = {x : RiemannianModel m hψ | modelRadius x < R} := by
  ext x
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp [modelRadius_nonneg x]
  · simp [ENNReal.ofReal_lt_ofReal_iff hRpos]

theorem isOpen_modelBall (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ) (R : ℝ≥0∞) :
    IsOpen (modelBall m hψ R) :=
  (ENNReal.continuous_ofReal.comp
    (continuous_norm.comp WithMetric.continuous_ofWithMetric)).isOpen_preimage _ isOpen_Iio

/-- Polar parametrization `(r, θ) ↦ r • θ` into `RiemannianModel m hψ`. -/
def modelPolar (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ)
    (r : ℝ) (θ : Metric.sphere (0 : ESp m) 1) : RiemannianModel m hψ :=
  WithMetric.toWithMetric (riemannianModelMetric m hψ) (r • (θ : ESp m))

theorem modelPolar_def (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ)
    (r : ℝ) (θ : Metric.sphere (0 : ESp m) 1) :
    modelPolar m hψ r θ =
      WithMetric.toWithMetric (riemannianModelMetric m hψ) (r • (θ : ESp m)) := by
  rw [modelPolar]

@[simp]
theorem ofWithMetric_modelPolar (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ)
    (r : ℝ) (θ : Metric.sphere (0 : ESp m) 1) :
    (modelPolar m hψ r θ).ofWithMetric = r • (θ : ESp m) := by
  rw [modelPolar_def, WithMetric.ofWithMetric_toWithMetric]

@[simp]
theorem modelPolar_zero (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ)
    (θ : Metric.sphere (0 : ESp m) 1) :
    modelPolar m hψ 0 θ = modelPole m hψ := by
  apply WithMetric.ofWithMetric_injective
  simp

@[simp]
theorem modelRadius_modelPolar {m : ℕ} {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ)
    {r : ℝ} (hr : 0 ≤ r) (θ : Metric.sphere (0 : ESp m) 1) :
    modelRadius (modelPolar m hψ r θ) = r := by
  rw [modelRadius_def, ofWithMetric_modelPolar, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    norm_eq_of_mem_sphere θ, mul_one]

/-- Smoothness of `modelPolar m hψ` on `ℝ × S^m`. -/
theorem contMDiff_modelPolar (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsRiemannianModelProfile ψ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞
      (fun p : ℝ × Metric.sphere (0 : ESp m) 1 ↦ modelPolar m hψ p.1 p.2) :=
  let _ : Fact (Module.finrank ℝ (ESp m) = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  WithMetric.contMDiff_toWithMetric.comp
    (contMDiff_fst.smul ((contMDiff_coe_sphere (m := ∞)).comp contMDiff_snd))

/-- Radial unit direction `x / ‖x‖ ∈ S^m` of `x : RiemannianModel m hψ` (defaulting to `e₀` at the
pole). -/
def modelPolarDir {m : ℕ} {ψ : ℝ → ℝ} {hψ : IsRiemannianModelProfile ψ}
    (x : RiemannianModel m hψ) : Metric.sphere (0 : ESp m) 1 :=
  if hx : x.ofWithMetric = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖x.ofWithMetric‖⁻¹ • x.ofWithMetric, by
    have hpos : 0 < ‖x.ofWithMetric‖ := norm_pos_iff.mpr hx
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']⟩

theorem modelPolarDir_of_ne {m : ℕ} {ψ : ℝ → ℝ} {hψ : IsRiemannianModelProfile ψ}
    {x : RiemannianModel m hψ} (hx : x ≠ modelPole m hψ) :
    (modelPolarDir x : ESp m) = (modelRadius x)⁻¹ • x.ofWithMetric := by
  have hx0 : x.ofWithMetric ≠ 0 := fun h0 ↦ hx (WithMetric.ofWithMetric_injective
    (h0.trans (ofWithMetric_modelPole m hψ).symm))
  simp only [modelPolarDir, hx0, ↓reduceDIte, modelRadius_def]

@[simp]
theorem modelPolar_modelRadius_modelPolarDir {m : ℕ} {ψ : ℝ → ℝ}
    {hψ : IsRiemannianModelProfile ψ} {x : RiemannianModel m hψ} (hx : x ≠ modelPole m hψ) :
    modelPolar m hψ (modelRadius x) (modelPolarDir x) = x := by
  apply WithMetric.ofWithMetric_injective
  have hr : modelRadius x ≠ 0 := (modelRadius_pos_of_ne hx).ne'
  rw [ofWithMetric_modelPolar, modelPolarDir_of_ne hx, smul_smul, mul_inv_cancel₀ hr, one_smul]

theorem modelPolar_eq_iff {m : ℕ} {ψ : ℝ → ℝ} {hψ : IsRiemannianModelProfile ψ}
    {x : RiemannianModel m hψ} {r : ℝ} (hr : 0 < r) {θ : Metric.sphere (0 : ESp m) 1} :
    modelPolar m hψ r θ = x ↔ r = modelRadius x ∧ θ = modelPolarDir x := by
  refine ⟨fun h ↦ ?_, fun ⟨hr_eq, hθ_eq⟩ ↦ ?_⟩
  · subst h
    have hrad : modelRadius (modelPolar m hψ r θ) = r := modelRadius_modelPolar hψ hr.le θ
    have hx : modelPolar m hψ r θ ≠ modelPole m hψ := by
      intro h0
      rw [h0, modelRadius_modelPole] at hrad
      linarith
    refine ⟨hrad.symm, Subtype.ext ?_⟩
    rw [modelPolarDir_of_ne hx, hrad, ofWithMetric_modelPolar, smul_smul, inv_mul_cancel₀ hr.ne',
      one_smul]
  · rw [hr_eq, hθ_eq]
    exact modelPolar_modelRadius_modelPolarDir
      (fun h0 ↦ by rw [h0, modelRadius_modelPole] at hr_eq; linarith)

theorem existsUnique_modelPolar {m : ℕ} {ψ : ℝ → ℝ} {hψ : IsRiemannianModelProfile ψ}
    {x : RiemannianModel m hψ} (hx : x ≠ modelPole m hψ) :
    ∃! θ : Metric.sphere (0 : ESp m) 1, modelPolar m hψ (modelRadius x) θ = x :=
  ⟨modelPolarDir x, modelPolar_modelRadius_modelPolarDir hx, fun _ hθ ↦
    ((modelPolar_eq_iff (modelRadius_pos_of_ne hx)).mp hθ).2⟩

/-- For the flat profile `ψ = id`, `riemannianModelMetric m isRiemannianModelProfile_id` equals the
standard Euclidean Riemannian metric `riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin (m + 1)))`.
-/
theorem riemannianModelMetric_id_eq (m : ℕ) :
    riemannianModelMetric m isRiemannianModelProfile_id =
      (riemannianMetricVectorSpace (ESp m)).ofLE le_top := by
  ext x v w
  rw [riemannianModelMetric_inner, ContMDiffRiemannianMetric.ofLE_inner]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      IsRiemannianModelProfile.evenFactor_zero, one_pow, one_mul, inner_zero_left]
    simp only [mul_zero, add_zero]
    rfl
  · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hphi : isRiemannianModelProfile_id.evenFactor (‖x‖ ^ 2) = 1 := by
      rw [isRiemannianModelProfile_id.evenFactor_sq_eq_div hnx_pos, id_eq, div_self hnx_pos.ne']
    have hpsi := sq_add_mul_warpedProfileAuxPsi_eq_one
      isRiemannianModelProfile_id.contDiff_evenFactor
      isRiemannianModelProfile_id.evenFactor_zero (‖x‖ ^ 2)
    rw [hphi, one_pow] at hpsi
    have hpsi0 : warpedProfileAuxPsi isRiemannianModelProfile_id.evenFactor (‖x‖ ^ 2) = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left (sq_pos_of_pos hnx_pos).ne'
    rw [hphi, hpsi0, one_pow, one_mul, zero_mul, zero_mul, add_zero]
    rfl

/-- Canonical global `RiemannianIsometry` between `RiemannianModel m isRiemannianModelProfile_id`
and flat `EuclideanSpace ℝ (Fin (m + 1))`. -/
def riemannianModelFlatIsometry (m : ℕ) :
    RiemannianIsometry (𝓡 (m + 1)) (𝓡 (m + 1))
      (RiemannianModel m isRiemannianModelProfile_id) (ESp m) where
  toDiffeomorph := WithMetric.diffeomorph (riemannianModelMetric m isRiemannianModelProfile_id) ∞
  inner_mfderiv' x v w := by
    rw [WithMetric.inner_def]
    have hmeq := congrArg (fun g ↦ g.inner x.ofWithMetric
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) WithMetric.ofWithMetric x v)
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) WithMetric.ofWithMetric x w))
      (riemannianModelMetric_id_eq m)
    rw [ContMDiffRiemannianMetric.ofLE_inner] at hmeq
    have hmf : mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
        (WithMetric.diffeomorph (riemannianModelMetric m isRiemannianModelProfile_id) ∞) x =
        mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) WithMetric.ofWithMetric x := by
      congr 1
      funext y
      exact WithMetric.coe_diffeomorph
        (g := riemannianModelMetric m isRiemannianModelProfile_id) ∞ ▸ rfl
    rw [hmf]
    exact hmeq.symm

@[simp]
theorem riemannianModelFlatIsometry_apply (m : ℕ)
    (x : RiemannianModel m isRiemannianModelProfile_id) :
    riemannianModelFlatIsometry m x = x.ofWithMetric :=
  WithMetric.coe_diffeomorph (g := riemannianModelMetric m isRiemannianModelProfile_id) ∞ ▸ rfl

@[simp]
theorem riemannianModelFlatIsometry_symm_apply (m : ℕ) (x : ESp m) :
    (riemannianModelFlatIsometry m).symm x =
      WithMetric.toWithMetric (riemannianModelMetric m isRiemannianModelProfile_id) x := by
  apply (riemannianModelFlatIsometry m).toDiffeomorph.injective
  change riemannianModelFlatIsometry m ((riemannianModelFlatIsometry m).symm x) =
    riemannianModelFlatIsometry m
      (WithMetric.toWithMetric (riemannianModelMetric m isRiemannianModelProfile_id) x)
  rw [RiemannianIsometry.apply_symm_apply, riemannianModelFlatIsometry_apply,
    WithMetric.ofWithMetric_toWithMetric]

end PolarAndFlat

end Geometry.Riemannian

end
