/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# 1D Radial Poisson Exit-Time Hierarchies and Asymptotic Bounds

standard Lean axioms 1D integral hierarchies, global smooth `z`-coordinate profiles, ODEs, and
high-dimensional
asymptotic bounds for equatorial tubes and polar geodesic balls on unit spheres `S^n`:

1. **Radial exit-time hierarchies**: `sphereTubeExitTime δ n k s` on `[0, δ]` and
   `sphereBallExitTime δ n k t` on `[0, π / 2 - δ]`, together with smooth `z`-profiles
   `sphereTubeProfile δ n k` on `(-1, 1)` and `sphereBallProfile δ n k` on `(-1, ∞)`,
   nonnegativity, monotonicity, `C²` regularity, and 1D Sturm–Liouville ODEs.
2. **Asymptotic concentration bounds**: `sphereTubeExitLower`, `sphereTubeMomentLower`
   (diverging to `+∞` as `n → ∞` on `(0, δ)`), and `sphereBallExitUpper` /
   `k! * (v₁(0)) ^ k` (converging to `0` as `n → ∞` on `[0, π / 2 - δ]`).

## Main declarations

* `TauCeti.Manifold.sphereTubeExitTime`, `TauCeti.Manifold.sphereBallExitTime`,
  `TauCeti.Manifold.sphereTubeProfile`, `TauCeti.Manifold.sphereBallProfile`.
* `TauCeti.Manifold.sphereTubeExitLower`, `TauCeti.Manifold.sphereTubeMomentLower`,
  `TauCeti.Manifold.sphereBallExitUpper`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

noncomputable section

namespace TauCeti.Manifold

/-! ### Section 1: Explicit Radial Poisson Hierarchy on `[0, δ]` and `[0, π / 2 - δ]` -/

section PoissonHierarchy

variable {n : ℕ}

/-- Iterated radial exit-time hierarchy `u_{δ,k,n}(s)` on `[0, δ]`. -/
@[expose] def sphereTubeExitTime (δ : ℝ) (n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, s => ((k : ℝ) + 1) * ∫ τ in s..δ,
      (∫ l in (0 : ℝ)..τ, (Real.cos l) ^ (n - 1) * sphereTubeExitTime δ n k l) /
        (Real.cos τ) ^ (n - 1)

/-- Base case `k = 0` of `TauCeti.Manifold.sphereTubeExitTime`. -/
@[simp] theorem sphereTubeExitTime_zero (δ : ℝ) (n : ℕ) (s : ℝ) :
    sphereTubeExitTime δ n 0 s = 1 := rfl

/-- Inductive step of `TauCeti.Manifold.sphereTubeExitTime`. -/
theorem sphereTubeExitTime_succ (δ : ℝ) (n k : ℕ) (s : ℝ) :
    sphereTubeExitTime δ n (k + 1) s = ((k : ℝ) + 1) * ∫ τ in s..δ,
      (∫ l in (0 : ℝ)..τ, (Real.cos l) ^ (n - 1) * sphereTubeExitTime δ n k l) /
        (Real.cos τ) ^ (n - 1) := rfl

/-- Boundary vanishing of `TauCeti.Manifold.sphereTubeExitTime` at `s = δ`. -/
@[simp] theorem sphereTubeExitTime_at_endpoint (δ : ℝ) (n k : ℕ) :
    sphereTubeExitTime δ n (k + 1) δ = 0 := by simp [sphereTubeExitTime_succ]

/-- Iterated radial exit-time hierarchy `v_{δ,k,n}(t)` on `[0, π / 2 - δ]`. -/
@[expose] def sphereBallExitTime (δ : ℝ) (n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, t => ((k : ℝ) + 1) * ∫ τ in t..(Real.pi / 2 - δ),
      (∫ l in (0 : ℝ)..τ, (Real.sin l) ^ (n - 1) * sphereBallExitTime δ n k l) /
        (Real.sin τ) ^ (n - 1)

/-- Base case `k = 0` of `TauCeti.Manifold.sphereBallExitTime`. -/
@[simp] theorem sphereBallExitTime_zero (δ : ℝ) (n : ℕ) (t : ℝ) :
    sphereBallExitTime δ n 0 t = 1 := rfl

/-- Inductive step of `TauCeti.Manifold.sphereBallExitTime`. -/
theorem sphereBallExitTime_succ (δ : ℝ) (n k : ℕ) (t : ℝ) :
    sphereBallExitTime δ n (k + 1) t = ((k : ℝ) + 1) * ∫ τ in t..(Real.pi / 2 - δ),
      (∫ l in (0 : ℝ)..τ, (Real.sin l) ^ (n - 1) * sphereBallExitTime δ n k l) /
        (Real.sin τ) ^ (n - 1) := rfl

/-- Boundary vanishing of `TauCeti.Manifold.sphereBallExitTime` at `t = π / 2 - δ`. -/
@[simp] theorem sphereBallExitTime_at_endpoint (δ : ℝ) (n k : ℕ) :
    sphereBallExitTime δ n (k + 1) (Real.pi / 2 - δ) = 0 := by simp [sphereBallExitTime_succ]

private def tubeFlux (n : ℕ) (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (1 - ξ ^ 2) ^ (-(n : ℝ) / 2) *
    ∫ η in (0 : ℝ)..ξ, (1 - η ^ 2) ^ (((n : ℝ) - 2) / 2) * f η

/-- Smooth `z`-coordinate profile (`z = ⟪pN, x⟫`) on `(-1, 1)` corresponding to
`sphereTubeExitTime δ n k`. -/
@[expose] def sphereTubeProfile (δ : ℝ) (n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, z => ((k : ℝ) + 1) * ∫ ξ in z..(Real.sin δ),
      (1 - ξ ^ 2) ^ (-(n : ℝ) / 2) * ∫ η in (0 : ℝ)..ξ,
        (1 - η ^ 2) ^ (((n : ℝ) - 2) / 2) * sphereTubeProfile δ n k η

/-- Base case `k = 0` of `TauCeti.Manifold.sphereTubeProfile`. -/
@[simp] theorem sphereTubeProfile_zero (δ : ℝ) (n : ℕ) (z : ℝ) :
    sphereTubeProfile δ n 0 z = 1 := rfl

/-- Inductive step of `TauCeti.Manifold.sphereTubeProfile`. -/
theorem sphereTubeProfile_succ (δ : ℝ) (n k : ℕ) (z : ℝ) :
    sphereTubeProfile δ n (k + 1) z = ((k : ℝ) + 1) *
      ∫ ξ in z..(Real.sin δ), (1 - ξ ^ 2) ^ (-(n : ℝ) / 2) *
        ∫ η in (0 : ℝ)..ξ, (1 - η ^ 2) ^ (((n : ℝ) - 2) / 2) *
          sphereTubeProfile δ n k η := rfl

private lemma sphereTubeProfile_succ_flux (δ : ℝ) (n k : ℕ) (z : ℝ) :
    sphereTubeProfile δ n (k + 1) z = ((k : ℝ) + 1) *
      ∫ ξ in z..(Real.sin δ), tubeFlux n (sphereTubeProfile δ n k) ξ := rfl

private def ballFlux (n : ℕ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1 + y) ^ (-(n : ℝ) / 2) * ∫ θ in (0 : ℝ)..1,
    θ ^ (((n : ℝ) - 2) / 2) * (2 - θ * (1 - y)) ^ (((n : ℝ) - 2) / 2) * f (1 - θ * (1 - y))

/-- Smooth `z`-coordinate profile (`z = ⟪pN, x⟫`) on `(-1, ∞)` corresponding to
`sphereBallExitTime δ n k`, using the singularity-free substitution `η = 1 - θ (1 - y)`. -/
@[expose] def sphereBallProfile (δ : ℝ) (n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, z => ((k : ℝ) + 1) * ∫ y in (Real.sin δ)..z,
      (1 + y) ^ (-(n : ℝ) / 2) * ∫ θ in (0 : ℝ)..1,
        θ ^ (((n : ℝ) - 2) / 2) * (2 - θ * (1 - y)) ^ (((n : ℝ) - 2) / 2) *
          sphereBallProfile δ n k (1 - θ * (1 - y))

/-- Base case `k = 0` of `TauCeti.Manifold.sphereBallProfile`. -/
@[simp] theorem sphereBallProfile_zero (δ : ℝ) (n : ℕ) (z : ℝ) :
    sphereBallProfile δ n 0 z = 1 := rfl

/-- Inductive step of `TauCeti.Manifold.sphereBallProfile`. -/
theorem sphereBallProfile_succ (δ : ℝ) (n k : ℕ) (z : ℝ) :
    sphereBallProfile δ n (k + 1) z = ((k : ℝ) + 1) *
      ∫ y in (Real.sin δ)..z, (1 + y) ^ (-(n : ℝ) / 2) *
        ∫ θ in (0 : ℝ)..1, θ ^ (((n : ℝ) - 2) / 2) *
          (2 - θ * (1 - y)) ^ (((n : ℝ) - 2) / 2) *
          sphereBallProfile δ n k (1 - θ * (1 - y)) := rfl

private lemma sphereBallProfile_succ_flux (δ : ℝ) (n k : ℕ) (z : ℝ) :
    sphereBallProfile δ n (k + 1) z = ((k : ℝ) + 1) *
      ∫ y in (Real.sin δ)..z, ballFlux n (sphereBallProfile δ n k) y := rfl

private lemma uIcc_subset_Ioo_of_mem {a b c d : ℝ} (ha : a ∈ Ioo c d) (hb : b ∈ Ioo c d) :
    [[a, b]] ⊆ Ioo c d :=
  fun _ hx ↦ ⟨lt_of_lt_of_le (lt_min ha.1 hb.1) hx.1, lt_of_le_of_lt hx.2 (max_lt ha.2 hb.2)⟩

private lemma uIcc_subset_Ioi_neg_one {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    [[a, b]] ⊆ Ioi (-1 : ℝ) := fun _ hx ↦ lt_of_lt_of_le (lt_min ha hb) hx.1

private lemma one_sub_sq_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < 1 - x ^ 2 := by
  nlinarith [hx.1, hx.2]

private lemma contDiffOn_one_sub_sq_rpow (p : ℝ) :
    ContDiffOn ℝ 2 (fun x : ℝ ↦ (1 - x ^ 2) ^ p) (Ioo (-1 : ℝ) 1) :=
  (contDiffOn_const.sub (contDiffOn_id.pow 2)).rpow_const_of_ne
    fun _ hx ↦ (one_sub_sq_pos_of_mem_Ioo hx).ne'

private lemma zero_mem_Ioo_unit : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

private lemma contDiffOn_tubeFlux {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo (-1 : ℝ) 1))
    (n : ℕ) :
    ContDiffOn ℝ 1 (tubeFlux n f) (Ioo (-1 : ℝ) 1) := by
  have hg : ContinuousOn (fun η : ℝ ↦ (1 - η ^ 2) ^ (((n : ℝ) - 2) / 2) * f η)
      (Ioo (-1 : ℝ) 1) := ((contDiffOn_one_sub_sq_rpow _).continuousOn).mul hf
  have hH : ContDiffOn ℝ 1 (fun ξ : ℝ ↦ ∫ η in (0 : ℝ)..ξ,
      (1 - η ^ 2) ^ (((n : ℝ) - 2) / 2) * f η) (Ioo (-1 : ℝ) 1) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    have hd : ∀ ξ ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ ∫ η in (0 : ℝ)..t,
        (1 - η ^ 2) ^ (((n : ℝ) - 2) / 2) * f η)
        ((1 - ξ ^ 2) ^ (((n : ℝ) - 2) / 2) * f ξ) ξ := fun ξ hξ ↦
      intervalIntegral.integral_hasDerivAt_right
        ((hg.mono (uIcc_subset_Ioo_of_mem zero_mem_Ioo_unit hξ)).intervalIntegrable)
        (hg.stronglyMeasurableAtFilter isOpen_Ioo ξ hξ)
        (hg.continuousAt (isOpen_Ioo.mem_nhds hξ))
    refine ⟨fun ξ hξ ↦ (hd ξ hξ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]; exact hg.congr fun ξ hξ ↦ (hd ξ hξ).deriv
  exact ((contDiffOn_one_sub_sq_rpow _).of_le (by norm_num)).mul hH

/-- `TauCeti.Manifold.sphereTubeProfile δ n k` is `C²` on `(-1, 1)` whenever `|sin δ| < 1`. -/
theorem contDiffOn_sphereTubeProfile {δ : ℝ} (hδ : |Real.sin δ| < 1) (n k : ℕ) :
    ContDiffOn ℝ 2 (sphereTubeProfile δ n k) (Ioo (-1 : ℝ) 1) := by
  induction k with
  | zero => exact contDiffOn_const.congr fun z _ ↦ sphereTubeProfile_zero δ n z
  | succ k ih =>
    have hA := contDiffOn_tubeFlux ih.continuousOn n
    have hI : ContDiffOn ℝ 2 (fun z : ℝ ↦
        ∫ ξ in z..(Real.sin δ), tubeFlux n (sphereTubeProfile δ n k) ξ)
        (Ioo (-1 : ℝ) 1) := by
      rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      have hd : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun t : ℝ ↦
          ∫ ξ in t..(Real.sin δ), tubeFlux n (sphereTubeProfile δ n k) ξ)
          (-tubeFlux n (sphereTubeProfile δ n k) z) z := fun z hz ↦
        intervalIntegral.integral_hasDerivAt_left
          ((hA.continuousOn.mono (uIcc_subset_Ioo_of_mem hz (abs_lt.mp hδ))).intervalIntegrable)
          (hA.continuousOn.stronglyMeasurableAtFilter isOpen_Ioo z hz)
          (hA.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hz))
      refine ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact hA.neg.congr fun z hz ↦ (hd z hz).deriv
    exact (contDiffOn_const.mul hI).congr fun z _ ↦ sphereTubeProfile_succ_flux δ n k z

/-- Evenness of `TauCeti.Manifold.sphereTubeProfile δ n k` on `(-1, 1)`. -/
theorem sphereTubeProfile_neg {δ : ℝ} (hδ : |Real.sin δ| < 1) (n k : ℕ)
    {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    sphereTubeProfile δ n k (-z) = sphereTubeProfile δ n k z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hsin : Real.sin δ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hδ
    have hA_odd : ∀ ξ ∈ Ioo (-1 : ℝ) 1,
        tubeFlux n (sphereTubeProfile δ n k) (-ξ) =
          -tubeFlux n (sphereTubeProfile δ n k) ξ := fun ξ hξ ↦ by
      simp only [tubeFlux, neg_sq]; rw [← mul_neg]; congr 1
      have hcomp : ∫ η in (-ξ)..(0 : ℝ),
          (1 - η ^ 2) ^ (((n : ℝ) - 2) / 2) * sphereTubeProfile δ n k η =
          ∫ η in (0 : ℝ)..ξ,
            (1 - η ^ 2) ^ (((n : ℝ) - 2) / 2) * sphereTubeProfile δ n k (-η) := by
        conv_lhs => arg 3; rw [← neg_zero]
        rw [← intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := ξ)
          (f := fun η ↦ (1 - η ^ 2) ^ (((n : ℝ) - 2) / 2) * sphereTubeProfile δ n k η)]
        simp only [neg_sq]
      rw [intervalIntegral.integral_symm (-ξ) 0, hcomp]; congr 1
      exact intervalIntegral.integral_congr fun η hη ↦ by
        rw [ih (uIcc_subset_Ioo_of_mem zero_mem_Ioo_unit hξ hη)]
    have hA_cont : ContinuousOn (tubeFlux n (sphereTubeProfile δ n k)) (Ioo (-1 : ℝ) 1) :=
      (contDiffOn_tubeFlux (contDiffOn_sphereTubeProfile hδ n k).continuousOn n).continuousOn
    have hz_neg : -z ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    simp only [sphereTubeProfile_succ_flux]; congr 1
    rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hA_cont.mono (uIcc_subset_Ioo_of_mem hz_neg zero_mem_Ioo_unit)).intervalIntegrable)
        ((hA_cont.mono (uIcc_subset_Ioo_of_mem zero_mem_Ioo_unit hsin)).intervalIntegrable),
      ← intervalIntegral.integral_add_adjacent_intervals
        ((hA_cont.mono (uIcc_subset_Ioo_of_mem hz zero_mem_Ioo_unit)).intervalIntegrable)
        ((hA_cont.mono (uIcc_subset_Ioo_of_mem zero_mem_Ioo_unit hsin)).intervalIntegrable)]
    congr 1
    rw [show ∫ ξ in (-z)..(0 : ℝ), tubeFlux n (sphereTubeProfile δ n k) ξ =
        ∫ ξ in (0 : ℝ)..z, tubeFlux n (sphereTubeProfile δ n k) (-ξ) by
      simp [intervalIntegral.integral_comp_neg],
      intervalIntegral.integral_symm z 0, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun ξ hξ ↦ by
      rw [hA_odd ξ (uIcc_subset_Ioo_of_mem hz zero_mem_Ioo_unit hξ), neg_neg]

/-- `sphereTubeProfile δ n k |z| = sphereTubeProfile δ n k z` for `z ∈ (-1, 1)`. -/
theorem sphereTubeProfile_abs {δ : ℝ} (hδ : |Real.sin δ| < 1) (n k : ℕ)
    {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    sphereTubeProfile δ n k |z| = sphereTubeProfile δ n k z := by
  rcases le_or_gt 0 z with hz0 | hz0
  · rw [abs_of_nonneg hz0]
  · rw [abs_of_neg hz0, sphereTubeProfile_neg hδ n k hz]

private lemma sin_mem_Ioo_of_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.sin s ∈ Ioo (-1 : ℝ) 1 :=
  abs_lt.mp (by rw [← sq_lt_one_iff_abs_lt_one]
                linarith [Real.sin_sq_add_cos_sq s, sq_pos_of_pos (Real.cos_pos_of_mem_Ioo hs)])

private lemma rpow_one_sub_sin_sq_mul_cos {l : ℝ} (hl : 0 < Real.cos l) (hn : 1 ≤ n) :
    (1 - Real.sin l ^ 2) ^ (((n : ℝ) - 2) / 2) * Real.cos l = (Real.cos l) ^ (n - 1) := by
  rw [show 1 - Real.sin l ^ 2 = Real.cos l ^ (2 : ℕ) by linarith [Real.sin_sq_add_cos_sq l],
    ← Real.rpow_natCast (Real.cos l) 2, ← Real.rpow_mul hl.le,
    show ((2 : ℕ) : ℝ) * (((n : ℝ) - 2) / 2) = (n : ℝ) - 2 by push_cast; ring]
  conv_lhs => arg 2; rw [← Real.rpow_one (Real.cos l)]
  rw [← Real.rpow_add hl, show ((n : ℝ) - 2) + 1 = ((n - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring, Real.rpow_natCast]

private lemma rpow_one_sub_sin_sq_neg_mul_cos {τ : ℝ} (hτ : 0 < Real.cos τ) (hn : 1 ≤ n) :
    (1 - Real.sin τ ^ 2) ^ (-(n : ℝ) / 2) * Real.cos τ = ((Real.cos τ) ^ (n - 1))⁻¹ := by
  rw [show 1 - Real.sin τ ^ 2 = Real.cos τ ^ (2 : ℕ) by linarith [Real.sin_sq_add_cos_sq τ],
    ← Real.rpow_natCast (Real.cos τ) 2, ← Real.rpow_mul hτ.le,
    show ((2 : ℕ) : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by push_cast; ring]
  conv_lhs => arg 2; rw [← Real.rpow_one (Real.cos τ)]
  rw [← Real.rpow_add hτ, show -(n : ℝ) + 1 = -((n - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring, Real.rpow_neg hτ.le, Real.rpow_natCast]

/-- Agreement between `sphereTubeProfile δ n k (sin s)` and `sphereTubeExitTime δ n k s` for
`δ, s ∈ (-π / 2, π / 2)`. -/
theorem sphereTubeProfile_sin_eq (hn : 1 ≤ n) {δ : ℝ} (hδ0 : -(Real.pi / 2) < δ)
    (hδpi : δ < Real.pi / 2) (k : ℕ) {s : ℝ} (hs : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    sphereTubeProfile δ n k (Real.sin s) = sphereTubeExitTime δ n k s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    have hcos_nonneg : ∀ a b : ℝ, a ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) →
        b ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) →
        ∀ x ∈ Ioo (min a b) (max a b), 0 ≤ Real.cos x := fun a b ha hb x hx ↦
      (Real.cos_pos_of_mem_Ioo (Ioo_subset_Ioo (le_min ha.1.le hb.1.le)
        (max_le ha.2.le hb.2.le) hx)).le
    have hδmem : δ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨hδ0, hδpi⟩
    have h0mem : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by positivity⟩
    simp only [sphereTubeProfile_succ_flux, sphereTubeExitTime_succ]; congr 1
    rw [← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (f := Real.sin)
      (f' := Real.cos) (a := s) (b := δ) Real.continuous_sin.continuousOn
      (fun x _ ↦ Real.hasDerivAt_sin x) (hcos_nonneg s δ hs hδmem)]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ' : τ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := uIcc_subset_Ioo_of_mem hs hδmem hτ
    dsimp only [tubeFlux, Function.comp_apply]
    have hsubτ := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := Real.sin) (f' := Real.cos) (a := (0 : ℝ)) (b := τ)
      Real.continuous_sin.continuousOn (fun x _ ↦ Real.hasDerivAt_sin x)
      (hcos_nonneg 0 τ h0mem hτ')
      (g := fun η ↦ (1 - η ^ 2) ^ (((n : ℝ) - 2) / 2) * sphereTubeProfile δ n k η)
    rw [Real.sin_zero] at hsubτ; rw [← hsubτ]
    have hin : ∫ l in (0 : ℝ)..τ, ((1 - Real.sin l ^ 2) ^ (((n : ℝ) - 2) / 2) *
          sphereTubeProfile δ n k (Real.sin l)) * Real.cos l =
        ∫ l in (0 : ℝ)..τ, (Real.cos l) ^ (n - 1) * sphereTubeExitTime δ n k l := by
      refine intervalIntegral.integral_congr fun l hl ↦ ?_
      have hl' := uIcc_subset_Ioo_of_mem h0mem hτ' hl
      rw [ih hl', mul_right_comm, rpow_one_sub_sin_sq_mul_cos (Real.cos_pos_of_mem_Ioo hl') hn]
    dsimp only [Function.comp_apply] at hin ⊢
    rw [hin, mul_right_comm, rpow_one_sub_sin_sq_neg_mul_cos (Real.cos_pos_of_mem_Ioo hτ') hn,
      div_eq_inv_mul]

/-- Nonnegativity of `TauCeti.Manifold.sphereTubeExitTime` on `[0, δ]`. -/
theorem sphereTubeExitTime_nonneg {δ : ℝ} (hδpi : δ < Real.pi / 2)
    (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hsδ : s ≤ δ) : 0 ≤ sphereTubeExitTime δ n k s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [sphereTubeExitTime_succ]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hsδ fun τ hτ ↦ ?_)
    refine div_nonneg (intervalIntegral.integral_nonneg (hs0.trans hτ.1) fun l hl ↦ ?_)
      (pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hs0, hτ.1],
        hτ.2.trans hδpi.le⟩) _)
    exact mul_nonneg (pow_nonneg (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, hl.1], (hl.2.trans hτ.2).trans hδpi.le⟩) _)
      (ih hl.1 (hl.2.trans hτ.2))

private lemma continuousOn_tubeMul (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδpi : δ < Real.pi / 2) (k : ℕ) :
    ContinuousOn (fun l ↦ (Real.cos l) ^ (n - 1) * sphereTubeExitTime δ n k l)
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  have hδabs : |Real.sin δ| < 1 :=
    abs_lt.mpr (sin_mem_Ioo_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδpi⟩)
  have hu : ContinuousOn (sphereTubeExitTime δ n k) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    (((contDiffOn_sphereTubeProfile hδabs n k).continuousOn.comp Real.continuous_sin.continuousOn
      fun _ ht ↦ sin_mem_Ioo_of_mem_Ioo ht).congr fun _ ht ↦
        (sphereTubeProfile_sin_eq hn (by linarith [Real.pi_pos, hδ0]) hδpi k ht).symm)
  exact ((Real.continuous_cos.pow _).continuousOn).mul hu

private lemma continuousOn_tubeIntegrand (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδpi : δ < Real.pi / 2) (k : ℕ) :
    ContinuousOn (fun τ ↦ (∫ l in (0 : ℝ)..τ,
        (Real.cos l) ^ (n - 1) * sphereTubeExitTime δ n k l) / (Real.cos τ) ^ (n - 1))
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  have hg := continuousOn_tubeMul hn hδ0 hδpi k
  have h0mem : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by positivity⟩
  exact ContinuousOn.div (fun τ hτ ↦ (intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (uIcc_subset_Ioo_of_mem h0mem hτ)).intervalIntegrable)
    (hg.stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
    (hg.continuousAt (isOpen_Ioo.mem_nhds hτ))).continuousAt.continuousWithinAt)
    ((Real.continuous_cos.pow _).continuousOn)
    fun τ hτ ↦ pow_ne_zero _ (Real.cos_pos_of_mem_Ioo hτ).ne'

/-- On `[0, δ]`, `deriv (sphereTubeExitTime δ n (k + 1)) s ≤ 0`. -/
theorem deriv_sphereTubeExitTime_nonpos (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδpi : δ < Real.pi / 2) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hsδ : s ≤ δ) :
    deriv (sphereTubeExitTime δ n (k + 1)) s ≤ 0 := by
  have hcos_pos : ∀ τ ∈ Icc (0 : ℝ) δ, 0 < Real.cos τ := fun τ hτ ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hτ.1], hτ.2.trans_lt hδpi⟩
  have hF_cont := continuousOn_tubeIntegrand hn hδ0 hδpi k
  have hsmem : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hsδ.trans_lt hδpi⟩
  have hδmem : δ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hδ0], hδpi⟩
  have hd : HasDerivAt (sphereTubeExitTime δ n (k + 1)) (-(((k : ℝ) + 1) *
      ((∫ l in (0 : ℝ)..s, (Real.cos l) ^ (n - 1) * sphereTubeExitTime δ n k l) /
        (Real.cos s) ^ (n - 1)))) s := by
    have hd1 := (intervalIntegral.integral_hasDerivAt_left
      ((hF_cont.mono (uIcc_subset_Ioo_of_mem hsmem hδmem)).intervalIntegrable)
      (hF_cont.stronglyMeasurableAtFilter isOpen_Ioo s hsmem)
      (hF_cont.continuousAt (isOpen_Ioo.mem_nhds hsmem))).const_mul ((k : ℝ) + 1)
    convert hd1 using 1
    · ext u; exact sphereTubeExitTime_succ δ n k u
    · ring
  rw [hd.deriv]
  refine neg_nonpos.mpr (mul_nonneg (by positivity) (div_nonneg
    (intervalIntegral.integral_nonneg hs0 fun l hl ↦
      mul_nonneg (pow_nonneg (hcos_pos l ⟨hl.1, hl.2.trans hsδ⟩).le _)
        (sphereTubeExitTime_nonneg hδpi k hl.1 (hl.2.trans hsδ)))
    (pow_nonneg (hcos_pos s ⟨hs0, hsδ⟩).le _)))

/-- `TauCeti.Manifold.sphereTubeExitTime δ n k` is antitone on `[0, δ]`. -/
theorem antitoneOn_sphereTubeExitTime (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδpi : δ < Real.pi / 2) (k : ℕ) :
    AntitoneOn (sphereTubeExitTime δ n k) (Icc 0 δ) := by
  cases k with
  | zero => intro _ _ _ _ _; simp
  | succ k =>
    have hδabs : |Real.sin δ| < 1 :=
      abs_lt.mpr (sin_mem_Ioo_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδpi⟩)
    have hsub : Icc (0 : ℝ) δ ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun _ hs ↦
      ⟨by linarith [Real.pi_pos, hs.1], hs.2.trans_lt hδpi⟩
    have hcomp : ContDiffOn ℝ 2 (fun t ↦ sphereTubeProfile δ n (k + 1) (Real.sin t))
        (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
      (contDiffOn_sphereTubeProfile hδabs n (k + 1)).comp Real.contDiff_sin.contDiffOn
        fun _ ht ↦ sin_mem_Ioo_of_mem_Ioo ht
    have hcongr : EqOn (sphereTubeExitTime δ n (k + 1))
        (fun t ↦ sphereTubeProfile δ n (k + 1) (Real.sin t))
        (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
      fun _ ht ↦
        (sphereTubeProfile_sin_eq hn (by linarith [Real.pi_pos, hδ0]) hδpi (k + 1) ht).symm
    exact antitoneOn_of_deriv_nonpos (convex_Icc 0 δ)
      ((hcomp.continuousOn.congr hcongr).mono hsub)
      (((hcomp.differentiableOn (by norm_num)).congr hcongr).mono (interior_subset.trans hsub))
      fun s hs ↦ deriv_sphereTubeExitTime_nonpos hn hδ0 hδpi k
        (interior_subset hs).1 (interior_subset hs).2

/-- 1D `z`-ODE for `TauCeti.Manifold.sphereTubeProfile`:
`(1 - z^2) P_{k+1}''(z) - n z P_{k+1}'(z) = -(k + 1) P_k(z)` on `(-1, 1)`. -/
theorem sphereTubeProfile_ode {δ : ℝ} (hδ : |Real.sin δ| < 1) (n k : ℕ)
    {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    (1 - z ^ 2) * deriv (deriv (sphereTubeProfile δ n (k + 1))) z -
        (n : ℝ) * z * deriv (sphereTubeProfile δ n (k + 1)) z =
      -((k : ℝ) + 1) * sphereTubeProfile δ n k z := by
  have hPcont := (contDiffOn_sphereTubeProfile hδ n k).continuousOn
  have hA := contDiffOn_tubeFlux hPcont n
  have hderiv1 : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (sphereTubeProfile δ n (k + 1))
      (-((k : ℝ) + 1) * tubeFlux n (sphereTubeProfile δ n k) t) t := fun t ht ↦ by
    have hd := (intervalIntegral.integral_hasDerivAt_left
      ((hA.continuousOn.mono (uIcc_subset_Ioo_of_mem ht (abs_lt.mp hδ))).intervalIntegrable)
      (hA.continuousOn.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hA.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht))).const_mul ((k : ℝ) + 1)
    convert hd using 1
    · ext u; exact sphereTubeProfile_succ_flux δ n k u
    · ring
  have hderiv1_eq : deriv (sphereTubeProfile δ n (k + 1)) =ᶠ[𝓝 z]
      fun t ↦ -((k : ℝ) + 1) * tubeFlux n (sphereTubeProfile δ n k) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht; exact (hderiv1 t ht).deriv
  let H : ℝ → ℝ := fun t ↦ ∫ η in (0 : ℝ)..t,
    (1 - η ^ 2) ^ (((n : ℝ) - 2) / 2) * sphereTubeProfile δ n k η
  have hg : ContinuousOn (fun η ↦ (1 - η ^ 2) ^ (((n : ℝ) - 2) / 2) *
      sphereTubeProfile δ n k η) (Ioo (-1 : ℝ) 1) :=
    ((contDiffOn_one_sub_sq_rpow _).continuousOn).mul hPcont
  have hH_deriv : HasDerivAt H
      ((1 - z ^ 2) ^ (((n : ℝ) - 2) / 2) * sphereTubeProfile δ n k z) z :=
    intervalIntegral.integral_hasDerivAt_right
      ((hg.mono (uIcc_subset_Ioo_of_mem zero_mem_Ioo_unit hz)).intervalIntegrable)
      (hg.stronglyMeasurableAtFilter isOpen_Ioo z hz) (hg.continuousAt (isOpen_Ioo.mem_nhds hz))
  have hz_pos : 0 < 1 - z ^ 2 := one_sub_sq_pos_of_mem_Ioo hz
  have hpow_deriv : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (-(n : ℝ) / 2))
      (((n : ℝ) * z) * (1 - z ^ 2) ^ (-(n : ℝ) / 2 - 1)) z := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * z) z := by
      simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub ((hasDerivAt_id z).fun_pow 2)
    convert h1.rpow_const (Or.inl hz_pos.ne') using 1; ring
  have hderiv2 : deriv (fun t ↦ -((k : ℝ) + 1) * tubeFlux n (sphereTubeProfile δ n k) t) z =
      -((k : ℝ) + 1) * (((n : ℝ) * z * (1 - z ^ 2) ^ (-(n : ℝ) / 2 - 1)) * H z +
        (1 - z ^ 2) ^ (-(n : ℝ) / 2) *
          ((1 - z ^ 2) ^ (((n : ℝ) - 2) / 2) * sphereTubeProfile δ n k z)) :=
    ((hpow_deriv.mul hH_deriv).const_mul (-((k : ℝ) + 1))).deriv
  rw [hderiv1_eq.deriv_eq, (hderiv1 z hz).deriv, hderiv2]
  have hrpow1 :
      (1 - z ^ 2) * (1 - z ^ 2) ^ (-(n : ℝ) / 2 - 1) = (1 - z ^ 2) ^ (-(n : ℝ) / 2) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (1 - z ^ 2)]
    rw [← Real.rpow_add hz_pos]; congr 1; ring
  have hrpow2 : (1 - z ^ 2) * ((1 - z ^ 2) ^ (-(n : ℝ) / 2) *
      (1 - z ^ 2) ^ (((n : ℝ) - 2) / 2)) = 1 := by
    rw [← Real.rpow_add hz_pos, show -(n : ℝ) / 2 + (((n : ℝ) - 2) / 2) = -1 by ring,
      Real.rpow_neg_one, mul_inv_cancel₀ hz_pos.ne']
  dsimp only [tubeFlux, H]
  linear_combination -((k : ℝ) + 1) * (n : ℝ) * z * H z * hrpow1 -
    ((k : ℝ) + 1) * sphereTubeProfile δ n k z * hrpow2

/-- 1D angular ODE for `TauCeti.Manifold.sphereTubeExitTime` on `(-π / 2, δ]`:
`u''(s) - (n - 1) tan s * u'(s) = -(k + 1) u_k(s)`. -/
theorem sphereTubeExitTime_ode (hn : 1 ≤ n) {δ : ℝ} (hδ0 : -(Real.pi / 2) < δ)
    (hδpi : δ < Real.pi / 2) (k : ℕ) {s : ℝ} (hs0 : -(Real.pi / 2) < s) (hsδ : s ≤ δ) :
    deriv (deriv (sphereTubeExitTime δ n (k + 1))) s -
        ((n : ℝ) - 1) * Real.tan s * deriv (sphereTubeExitTime δ n (k + 1)) s =
      -((k : ℝ) + 1) * sphereTubeExitTime δ n k s := by
  have hsmem : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨hs0, hsδ.trans_lt hδpi⟩
  have hδabs : |Real.sin δ| < 1 := abs_lt.mpr (sin_mem_Ioo_of_mem_Ioo ⟨hδ0, hδpi⟩)
  have hsin_mem : Real.sin s ∈ Ioo (-1 : ℝ) 1 := sin_mem_Ioo_of_mem_Ioo hsmem
  have heq : sphereTubeExitTime δ n (k + 1) =ᶠ[𝓝 s]
      fun t ↦ sphereTubeProfile δ n (k + 1) (Real.sin t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hsmem] with t ht
    exact (sphereTubeProfile_sin_eq hn hδ0 hδpi (k + 1) ht).symm
  have hP1 := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
    (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) (sphereTubeProfile δ n (k + 1)) (Ioo (-1 : ℝ) 1)
      from contDiffOn_sphereTubeProfile hδabs n (k + 1))
  have hP2 := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
    (show ContDiffOn ℝ ((0 : ℕ∞ω) + 1) (deriv (sphereTubeProfile δ n (k + 1)))
      (Ioo (-1 : ℝ) 1) from hP1.2.2)
  have hP_diff2 : DifferentiableAt ℝ (deriv (sphereTubeProfile δ n (k + 1))) (Real.sin s) :=
    hP2.1.differentiableAt (isOpen_Ioo.mem_nhds hsin_mem)
  have hd1_ev : deriv (sphereTubeExitTime δ n (k + 1)) =ᶠ[𝓝 s]
      fun t ↦ deriv (sphereTubeProfile δ n (k + 1)) (Real.sin t) * Real.cos t := by
    filter_upwards [eventually_eventually_nhds.mpr heq, isOpen_Ioo.mem_nhds hsmem] with t ht htm
    have hPt : DifferentiableAt ℝ (sphereTubeProfile δ n (k + 1)) (Real.sin t) :=
      hP1.1.differentiableAt (isOpen_Ioo.mem_nhds (sin_mem_Ioo_of_mem_Ioo htm))
    rw [Filter.EventuallyEq.deriv_eq ht]
    exact (hPt.hasDerivAt.comp t (Real.hasDerivAt_sin t)).deriv
  have hd2_s : deriv (deriv (sphereTubeExitTime δ n (k + 1))) s =
      deriv (deriv (sphereTubeProfile δ n (k + 1))) (Real.sin s) * Real.cos s ^ 2 -
        deriv (sphereTubeProfile δ n (k + 1)) (Real.sin s) * Real.sin s := by
    rw [hd1_ev.deriv_eq]
    simpa [sq, sub_eq_add_neg, mul_assoc] using
      ((hP_diff2.hasDerivAt.comp s (Real.hasDerivAt_sin s)).fun_mul (Real.hasDerivAt_cos s)).deriv
  have hcos_ne : Real.cos s ≠ 0 := (Real.cos_pos_of_mem_Ioo hsmem).ne'
  rw [hd2_s, hd1_ev.self_of_nhds, Real.tan_eq_sin_div_cos,
    ← sphereTubeProfile_sin_eq hn hδ0 hδpi k hsmem,
    ← sphereTubeProfile_ode hδabs n k hsin_mem]
  have hcs : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
  rw [hcs]; field_simp [hcos_ne]; ring

/-! #### Ball profile and exit time on `[0, π / 2 - δ]` -/

private lemma convex_comb_mem_Ioi {y θ : ℝ} (hy : -1 < y) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    1 - θ * (1 - y) ∈ Ioi (-1 : ℝ) := by
  change -1 < 1 - θ * (1 - y)
  rcases eq_or_lt_of_le hθ1 with rfl | hlt <;> nlinarith

private lemma contDiffOn_ballFlux (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi (-1 : ℝ))) :
    ContDiffOn ℝ 1 (ballFlux n f) (Ioi (-1 : ℝ)) := by
  let G : ℝ → ℝ := fun u ↦ (1 + u) ^ (((n : ℝ) - 2) / 2) * f u
  have hG : ContDiffOn ℝ 1 G (Ioi (-1 : ℝ)) :=
    ((contDiffOn_const.add contDiffOn_id).rpow_const_of_ne
      fun u hu ↦ by dsimp; linarith [mem_Ioi.mp hu]).mul hf
  have hGd : ContinuousOn (deriv G) (Ioi (-1 : ℝ)) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp
      (show ContDiffOn ℝ ((0 : ℕ∞ω) + 1) G (Ioi (-1 : ℝ)) from hG)).2.2.continuousOn
  let F : ℝ → ℝ → ℝ := fun y θ ↦ θ ^ (((n : ℝ) - 2) / 2) * G (1 - θ * (1 - y))
  let F' : ℝ → ℝ → ℝ := fun y θ ↦ θ ^ ((n : ℝ) / 2) * deriv G (1 - θ * (1 - y))
  have hint_F : ∀ y ∈ Ioi (-1 : ℝ), IntervalIntegrable (F y) volume 0 1 := fun y hy ↦
    (intervalIntegral.intervalIntegrable_rpow'
      (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith)).mul_continuousOn
      (hG.continuousOn.comp (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn
        fun θ hθ ↦ convex_comb_mem_Ioi hy
          ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hθ).1)
          ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hθ).2))
  have hderiv_I : ∀ y₀ ∈ Ioi (-1 : ℝ), HasDerivAt (fun y ↦ ∫ θ in (0 : ℝ)..1, F y θ)
      (∫ θ in (0 : ℝ)..1, F' y₀ θ) y₀ := by
    intro y₀ hy₀
    let a := (y₀ - 1) / 2
    let b := y₀ + 1
    have ha : -1 < a := by dsimp [a]; linarith [mem_Ioi.mp hy₀]
    have hmem_ab : y₀ ∈ Ioo a b :=
      ⟨by dsimp [a]; linarith [mem_Ioi.mp hy₀], by dsimp [b]; linarith⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hGd.mono fun u (hu : u ∈ Icc (min a 1) (max b 1)) ↦
        show -1 < u from lt_of_lt_of_le (lt_min ha (by norm_num)) hu.1)
    have hF_meas : ∀ᶠ y in 𝓝 y₀,
        AEStronglyMeasurable (F y) (volume.restrict (Ι 0 1)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy₀] with y hy
      rw [uIoc_of_le zero_le_one]; exact (hint_F y hy).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' y₀) (volume.restrict (Ι 0 1)) :=
      (((ContinuousOn.mul
        ((continuous_id.rpow_const (fun _ ↦ Or.inr (by positivity))).continuousOn)
        (hGd.comp (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn
          fun θ hθ ↦ convex_comb_mem_Ioi hy₀
            ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hθ).1)
            ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hθ).2))).aestronglyMeasurable
        measurableSet_uIcc).mono_measure (Measure.restrict_mono uIoc_subset_uIcc le_rfl))
    have h_bound : ∀ᵐ θ ∂volume,
        θ ∈ Ι (0 : ℝ) 1 → ∀ y ∈ Ioo a b, ‖F' y θ‖ ≤ max M 0 := by
      refine ae_of_all _ fun θ hθ y hy ↦ ?_
      rw [uIoc_of_le zero_le_one] at hθ
      have hu : 1 - θ * (1 - y) ∈ Icc (min a 1) (max b 1) := by
        rw [show 1 - θ * (1 - y) = (1 - θ) * 1 + θ * y by ring]
        exact ⟨by nlinarith [hθ.1, hθ.2, hy.1, min_le_left a 1, min_le_right a 1],
          by nlinarith [hθ.1, hθ.2, hy.2, le_max_left b 1, le_max_right b 1]⟩
      have hθ_pow : |θ ^ ((n : ℝ) / 2)| ≤ 1 := by
        rw [abs_of_nonneg (Real.rpow_nonneg hθ.1.le _)]
        exact Real.rpow_le_one hθ.1.le hθ.2 (by positivity)
      calc ‖F' y θ‖ = |θ ^ ((n : ℝ) / 2)| * ‖deriv G (1 - θ * (1 - y))‖ := by
            simp [F', Real.norm_eq_abs]
        _ ≤ 1 * max M 0 := mul_le_mul hθ_pow ((hM _ hu).trans (le_max_left M 0))
            (norm_nonneg _) zero_le_one
        _ = max M 0 := one_mul _
    have h_diff : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) 1 →
        ∀ y ∈ Ioo a b, HasDerivAt (fun x ↦ F x θ) (F' y θ) y := by
      refine ae_of_all _ fun θ hθ y hy ↦ ?_
      rw [uIoc_of_le zero_le_one] at hθ
      have hGu : HasDerivAt G (deriv G (1 - θ * (1 - y))) (1 - θ * (1 - y)) :=
        ((hG.contDiffAt (isOpen_Ioi.mem_nhds
          (convex_comb_mem_Ioi (lt_trans ha hy.1) hθ.1.le hθ.2))).differentiableAt
            one_ne_zero).hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 - θ * (1 - x)) θ y :=
        ((hasDerivAt_const y (1 : ℝ)).fun_sub
          (((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)).const_mul θ)).congr_deriv
          (by ring)
      refine ((hGu.comp y hlin).const_mul (θ ^ (((n : ℝ) - 2) / 2))).congr_deriv ?_
      have hθp : θ ^ (((n : ℝ) - 2) / 2) * θ = θ ^ ((n : ℝ) / 2) := by
        conv_lhs => arg 2; rw [← Real.rpow_one θ]
        rw [← Real.rpow_add hθ.1]; congr 1; ring
      dsimp only [F']; rw [← mul_assoc, mul_comm (θ ^ _) (deriv G _), mul_assoc, hθp, mul_comm]
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (isOpen_Ioo.mem_nhds hmem_ab) hF_meas (hint_F y₀ hy₀) hF'_meas h_bound
      intervalIntegrable_const h_diff).2
  have hI_c1 :
      ContDiffOn ℝ 1 (fun y : ℝ ↦ ∫ θ in (0 : ℝ)..1, F y θ) (Ioi (-1 : ℝ)) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun y hy ↦ (hderiv_I y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2)
        (Ioi (-1 : ℝ) ×ˢ [[(0 : ℝ), 1]]) :=
      (((continuous_id.comp continuous_snd).rpow_const
        (fun _ ↦ Or.inr (by positivity))).continuousOn).mul
        (hGd.comp ((continuous_const.sub (continuous_snd.mul
          (continuous_const.sub continuous_fst))).continuousOn) fun p hp ↦
          convex_comb_mem_Ioi hp.1 ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hp.2).1)
            ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hp.2).2))
    rw [contDiffOn_zero]
    exact (contDiffOn_zero.mp ((contDiffOn_zero.mpr hF'_cont).parametric_intervalIntegral
      isOpen_Ioi)).congr fun y hy ↦ (hderiv_I y hy).deriv
  have hpow_c1 : ContDiffOn ℝ 1 (fun y : ℝ ↦ (1 + y) ^ (-(n : ℝ) / 2)) (Ioi (-1 : ℝ)) :=
    (contDiffOn_const.add contDiffOn_id).rpow_const_of_ne fun y hy ↦ by
      dsimp; linarith [mem_Ioi.mp hy]
  refine (hpow_c1.mul hI_c1).congr fun y _ ↦ ?_
  simp only [ballFlux, F, G, mul_assoc]; congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦
    by rw [show 2 - θ * (1 - y) = 1 + (1 - θ * (1 - y)) by ring]

/-- `TauCeti.Manifold.sphereBallProfile δ n k` is `C²` on `(-1, ∞)` for `1 ≤ n` and
`-1 < sin δ`. -/
theorem contDiffOn_sphereBallProfile (hn : 1 ≤ n) {δ : ℝ} (hδ : -1 < Real.sin δ) (k : ℕ) :
    ContDiffOn ℝ 2 (sphereBallProfile δ n k) (Ioi (-1 : ℝ)) := by
  induction k with
  | zero => exact contDiffOn_const.congr fun z _ ↦ sphereBallProfile_zero δ n z
  | succ k ih =>
    have hB := contDiffOn_ballFlux hn (ih.of_le (by norm_num))
    have hI : ContDiffOn ℝ 2 (fun z : ℝ ↦
        ∫ y in (Real.sin δ)..z, ballFlux n (sphereBallProfile δ n k) y) (Ioi (-1 : ℝ)) := by
      rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      have hd : ∀ z ∈ Ioi (-1 : ℝ), HasDerivAt (fun t : ℝ ↦
          ∫ y in (Real.sin δ)..t, ballFlux n (sphereBallProfile δ n k) y)
          (ballFlux n (sphereBallProfile δ n k) z) z := fun z hz ↦
        intervalIntegral.integral_hasDerivAt_right
          ((hB.continuousOn.mono (uIcc_subset_Ioi_neg_one hδ hz)).intervalIntegrable)
          (hB.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi z hz)
          (hB.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hz))
      refine ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact hB.congr fun z hz ↦ (hd z hz).deriv
    exact (contDiffOn_const.mul hI).congr fun z _ ↦ sphereBallProfile_succ_flux δ n k z

private lemma rpow_one_sub_cos_mul_rpow_one_add_cos {l τ : ℝ} (hl : l ∈ Ioo 0 (Real.pi / 2))
    (hτ : τ ∈ Ioo 0 (Real.pi / 2)) (hn : 1 ≤ n) :
    ((1 - Real.cos l) / (1 - Real.cos τ)) ^ (((n : ℝ) - 2) / 2) *
        (1 + Real.cos l) ^ (((n : ℝ) - 2) / 2) * (Real.sin l / (1 - Real.cos τ)) =
      (1 - Real.cos τ) ^ (-(n : ℝ) / 2) * (Real.sin l) ^ (n - 1) := by
  have hd1 : 0 < 1 - Real.cos l := sub_pos.mpr (by
    simpa [Real.cos_zero] using (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hl.1.le, hl.2.le.trans (by linarith [Real.pi_pos])⟩ hl.1))
  have hdτ : 0 < 1 - Real.cos τ := sub_pos.mpr (by
    simpa [Real.cos_zero] using (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hτ.1.le, hτ.2.le.trans (by linarith [Real.pi_pos])⟩ hτ.1))
  have hsinl : 0 < Real.sin l := Real.sin_pos_of_pos_of_lt_pi hl.1 (by linarith [Real.pi_pos, hl.2])
  have ha1 : 0 < 1 + Real.cos l := by
    linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hl.1], hl.2⟩]
  rw [Real.div_rpow hd1.le hdτ.le, div_mul_eq_mul_div, div_mul_div_comm,
    ← Real.mul_rpow hd1.le ha1.le,
    show (1 - Real.cos l) * (1 + Real.cos l) = Real.sin l ^ (2 : ℕ) by
      linarith [Real.sin_sq_add_cos_sq l],
    ← Real.rpow_natCast (Real.sin l) 2, ← Real.rpow_mul hsinl.le,
    show ((2 : ℕ) : ℝ) * (((n : ℝ) - 2) / 2) = (n : ℝ) - 2 by norm_num; ring]
  conv_lhs => arg 1; arg 2; rw [← Real.rpow_one (Real.sin l)]
  rw [← Real.rpow_add hsinl, show ((n : ℝ) - 2) + 1 = ((n - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring, Real.rpow_natCast,
    show (1 - Real.cos τ) ^ (((n : ℝ) - 2) / 2) * (1 - Real.cos τ) =
      (1 - Real.cos τ) ^ ((n : ℝ) / 2) by
      conv_rhs => rw [show (n : ℝ) / 2 = ((n : ℝ) - 2) / 2 + 1 by ring]
      rw [Real.rpow_add hdτ, Real.rpow_one],
    div_eq_inv_mul, ← Real.rpow_neg hdτ.le, show -((n : ℝ) / 2) = -(n : ℝ) / 2 by ring]

private lemma ballFlux_cos_mul_sin (hn : 1 ≤ n) {f : ℝ → ℝ} {τ : ℝ}
    (hτ : τ ∈ Ioo 0 (Real.pi / 2)) :
    ballFlux n f (Real.cos τ) * Real.sin τ =
      (∫ l in (0 : ℝ)..τ, (Real.sin l) ^ (n - 1) * f (Real.cos l)) /
        (Real.sin τ) ^ (n - 1) := by
  have hcosτ1 : Real.cos τ < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hτ.1.le, hτ.2.le.trans (by linarith [Real.pi_pos])⟩ hτ.1
  have hsinτ : 0 < Real.sin τ :=
    Real.sin_pos_of_pos_of_lt_pi hτ.1 (by linarith [Real.pi_pos, hτ.2])
  have hdτ : 0 < 1 - Real.cos τ := sub_pos.mpr hcosτ1
  let φ : ℝ → ℝ := fun l ↦ (1 - Real.cos l) / (1 - Real.cos τ)
  have hφ_deriv : ∀ l ∈ Ioo (min 0 τ) (max 0 τ),
      HasDerivAt φ (Real.sin l / (1 - Real.cos τ)) l := fun l _ ↦ by
    simpa [φ] using ((hasDerivAt_const l (1 : ℝ)).sub (Real.hasDerivAt_cos l)).div_const _
  have hφ_nonneg : ∀ l ∈ Ioo (min 0 τ) (max 0 τ), 0 ≤ Real.sin l / (1 - Real.cos τ) :=
    fun l hl ↦ div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (min_eq_left hτ.1.le ▸ hl.1.le)
      ((max_eq_right hτ.1.le ▸ hl.2.le).trans (hτ.2.le.trans (by linarith [Real.pi_pos]))))
      hdτ.le
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    ((continuous_const.sub Real.continuous_cos).div_const _).continuousOn hφ_deriv hφ_nonneg
    (g := fun θ ↦ θ ^ (((n : ℝ) - 2) / 2) *
      (2 - θ * (1 - Real.cos τ)) ^ (((n : ℝ) - 2) / 2) * f (1 - θ * (1 - Real.cos τ)))
  rw [show ((fun _ : ℝ ↦ (1 : ℝ)) - Real.cos) 0 / (1 - Real.cos τ) = 0 by simp,
    show ((fun _ : ℝ ↦ (1 : ℝ)) - Real.cos) τ / (1 - Real.cos τ) = 1 by
      simp [hdτ.ne'] ] at hsub
  have hI_eq : ∫ θ in (0 : ℝ)..1, θ ^ (((n : ℝ) - 2) / 2) *
      (2 - θ * (1 - Real.cos τ)) ^ (((n : ℝ) - 2) / 2) * f (1 - θ * (1 - Real.cos τ)) =
      (1 - Real.cos τ) ^ (-(n : ℝ) / 2) *
        ∫ l in (0 : ℝ)..τ, (Real.sin l) ^ (n - 1) * f (Real.cos l) := by
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun l hl ↦ ?_)
    rw [uIoc_of_le hτ.1.le] at hl
    have h1 : 1 - φ l * (1 - Real.cos τ) = Real.cos l := by
      dsimp [φ]; field_simp [hdτ.ne']; ring
    have h2 : 2 - φ l * (1 - Real.cos τ) = 1 + Real.cos l := by linarith
    change (φ l) ^ (((n : ℝ) - 2) / 2) * (2 - φ l * (1 - Real.cos τ)) ^ (((n : ℝ) - 2) / 2) *
        f (1 - φ l * (1 - Real.cos τ)) * (Real.sin l / (1 - Real.cos τ)) = _
    rw [h1, h2, mul_right_comm _ (f (Real.cos l)),
      rpow_one_sub_cos_mul_rpow_one_add_cos ⟨hl.1, hl.2.trans_lt hτ.2⟩ hτ hn]; ring
  have hcosτ0 : 0 < Real.cos τ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hτ.1], hτ.2⟩
  dsimp only [ballFlux]
  rw [hI_eq, show (1 + Real.cos τ) ^ (-(n : ℝ) / 2) * ((1 - Real.cos τ) ^ (-(n : ℝ) / 2) *
      ∫ l in (0 : ℝ)..τ, (Real.sin l) ^ (n - 1) * f (Real.cos l)) * Real.sin τ =
      ((1 + Real.cos τ) ^ (-(n : ℝ) / 2) * (1 - Real.cos τ) ^ (-(n : ℝ) / 2) * Real.sin τ) *
        ∫ l in (0 : ℝ)..τ, (Real.sin l) ^ (n - 1) * f (Real.cos l) by ring,
    ← Real.mul_rpow (by linarith) hdτ.le,
    show (1 + Real.cos τ) * (1 - Real.cos τ) = Real.sin τ ^ (2 : ℕ) by
      linarith [Real.sin_sq_add_cos_sq τ],
    ← Real.rpow_natCast (Real.sin τ) 2, ← Real.rpow_mul hsinτ.le,
    show ((2 : ℕ) : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by norm_num; ring]
  conv_lhs => arg 1; arg 2; rw [← Real.rpow_one (Real.sin τ)]
  rw [← Real.rpow_add hsinτ, show -(n : ℝ) + 1 = -((n - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring,
    Real.rpow_neg hsinτ.le, Real.rpow_natCast, inv_mul_eq_div]

/-- Agreement between `sphereBallProfile δ n k (cos t)` and `sphereBallExitTime δ n k t` for
`t ∈ [0, π / 2)`. -/
theorem sphereBallProfile_cos_eq (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi / 2) (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htpi : t < Real.pi / 2) :
    sphereBallProfile δ n k (Real.cos t) = sphereBallExitTime δ n k t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    simp only [sphereBallProfile_succ_flux, sphereBallExitTime_succ]; congr 1
    have hcos_nonpos : ∀ τ ∈ Ioo (min t (Real.pi / 2 - δ)) (max t (Real.pi / 2 - δ)),
        -Real.sin τ ≤ 0 := fun τ hτ ↦ by
      have hτ0 : 0 < τ := lt_of_le_of_lt (le_min ht0 (by linarith)) hτ.1
      have hτpi : τ < Real.pi :=
        lt_of_lt_of_le hτ.2
          (max_le (htpi.le.trans (by linarith [Real.pi_pos])) (by linarith [Real.pi_pos, hδ0]))
      exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi hτ0 hτpi).le
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      (f := Real.cos) (f' := fun τ ↦ -Real.sin τ) (a := t) (b := Real.pi / 2 - δ)
      Real.continuous_cos.continuousOn (fun τ _ ↦ Real.hasDerivAt_cos τ) hcos_nonpos
      (g := ballFlux n (sphereBallProfile δ n k))
    rw [Real.cos_pi_div_two_sub, intervalIntegral.integral_symm (Real.sin δ) (Real.cos t)] at hsub
    rw [← neg_eq_iff_eq_neg.mpr hsub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ ↦ ?_)
    have hτ' : τ ∈ Ioo 0 (Real.pi / 2) := by
      rcases le_or_gt t (Real.pi / 2 - δ) with hle | hlt
      · rw [uIoc_of_le hle] at hτ
        exact ⟨lt_of_le_of_lt ht0 hτ.1, lt_of_le_of_lt hτ.2 (by linarith)⟩
      · rw [uIoc_of_ge hlt.le] at hτ
        exact ⟨lt_trans (by linarith [Real.pi_pos, hδpi, hδ0] : (0 : ℝ) < Real.pi / 2 - δ)
          hτ.1, hτ.2.trans_lt htpi⟩
    dsimp only [Function.comp_apply]; rw [mul_neg, neg_neg, ballFlux_cos_mul_sin hn hτ']
    congr 1; refine intervalIntegral.integral_congr fun l hl ↦ ?_
    rw [uIcc_of_le hτ'.1.le] at hl; rw [ih hl.1 (hl.2.trans_lt hτ'.2)]

/-- Nonnegativity of `TauCeti.Manifold.sphereBallExitTime` on `[0, π / 2 - δ]`. -/
theorem sphereBallExitTime_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) (hδpi : δ < Real.pi / 2)
    (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htδ : t ≤ Real.pi / 2 - δ) :
    0 ≤ sphereBallExitTime δ n k t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [sphereBallExitTime_succ]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg htδ fun τ hτ ↦ ?_)
    have hτ_pi : τ ≤ Real.pi :=
      hτ.2.trans (by linarith [Real.pi_pos] : Real.pi / 2 - δ ≤ Real.pi)
    refine div_nonneg (intervalIntegral.integral_nonneg (ht0.trans hτ.1) fun l hl ↦ ?_)
      (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (ht0.trans hτ.1) hτ_pi) _)
    exact mul_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hl.1
      (hl.2.trans hτ_pi)) _) (ih hl.1 (hl.2.trans hτ.2))

private lemma intervalIntegrable_ballIntegrand (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi / 2) (k : ℕ) {a b : ℝ} (ha : a ∈ Icc 0 (Real.pi / 2 - δ))
    (hb : b ∈ Icc 0 (Real.pi / 2 - δ)) (hab : a ≤ b) :
    IntervalIntegrable (fun τ ↦ (∫ l in (0 : ℝ)..τ, (Real.sin l) ^ (n - 1) *
      sphereBallExitTime δ n k l) / (Real.sin τ) ^ (n - 1)) volume a b := by
  have hδsin : -1 < Real.sin δ := by linarith [Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)]
  have hB_cont := (contDiffOn_ballFlux hn ((contDiffOn_sphereBallProfile hn hδsin k).of_le
    (by norm_num))).continuousOn
  have h1 : IntervalIntegrable (fun τ ↦ ballFlux n (sphereBallProfile δ n k) (Real.cos τ) *
      Real.sin τ) volume a b :=
    (((hB_cont.comp Real.continuous_cos.continuousOn fun τ hτ ↦ by
      rw [uIcc_of_le hab] at hτ
      have := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, ha.1, hτ.1], (hτ.2.trans hb.2).trans (by linarith)⟩
      change -1 < Real.cos τ; linarith).mul Real.continuous_sin.continuousOn).intervalIntegrable)
  refine h1.congr fun τ hτ ↦ ?_
  rw [uIoc_of_le hab] at hτ
  have hτ' : τ ∈ Ioo 0 (Real.pi / 2) :=
    ⟨lt_of_le_of_lt ha.1 hτ.1, lt_of_le_of_lt hτ.2 (hb.2.trans_lt (by linarith [hδ0]))⟩
  rw [ballFlux_cos_mul_sin hn hτ']; congr 1
  refine intervalIntegral.integral_congr fun l hl ↦ ?_
  rw [uIcc_of_le hτ'.1.le] at hl
  rw [sphereBallProfile_cos_eq hn hδ0 hδpi k hl.1 (hl.2.trans_lt hτ'.2)]

/-- `TauCeti.Manifold.sphereBallExitTime δ n k` is antitone on `[0, π / 2 - δ]`. -/
theorem antitoneOn_sphereBallExitTime (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi / 2) (k : ℕ) :
    AntitoneOn (sphereBallExitTime δ n k) (Icc 0 (Real.pi / 2 - δ)) := by
  cases k with
  | zero => intro _ _ _ _ _; simp
  | succ k =>
    intro t₁ ht₁ t₂ ht₂ hle; simp only [sphereBallExitTime_succ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_ballIntegrand hn hδ0 hδpi k ht₁ ht₂ hle)
      (intervalIntegrable_ballIntegrand hn hδ0 hδpi k ht₂ ⟨by linarith, le_rfl⟩ ht₂.2)]
    refine le_add_of_nonneg_left (intervalIntegral.integral_nonneg hle fun τ hτ ↦ ?_)
    have hτpi : τ ≤ Real.pi := (hτ.2.trans ht₂.2).trans (by linarith [Real.pi_pos])
    refine div_nonneg (intervalIntegral.integral_nonneg (ht₁.1.trans hτ.1) fun l hl ↦ ?_)
      (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (ht₁.1.trans hτ.1) hτpi) _)
    exact mul_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hl.1 (hl.2.trans hτpi)) _)
      (sphereBallExitTime_nonneg hδ0.le hδpi k hl.1 ((hl.2.trans hτ.2).trans ht₂.2))

/-- 1D `z`-ODE for `TauCeti.Manifold.sphereBallProfile` on `(-1, 1]`:
`(1 - z^2) Q_{k+1}''(z) - n z Q_{k+1}'(z) = -(k + 1) Q_k(z)`. -/
theorem sphereBallProfile_ode (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    (k : ℕ) {z : ℝ} (hz : z ∈ Ioc (-1 : ℝ) 1) :
    (1 - z ^ 2) * deriv (deriv (sphereBallProfile δ n (k + 1))) z -
        (n : ℝ) * z * deriv (sphereBallProfile δ n (k + 1)) z =
      -((k : ℝ) + 1) * sphereBallProfile δ n k z := by
  have hδsin : -1 < Real.sin δ := by linarith [Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)]
  have hQ_c2 := contDiffOn_sphereBallProfile hn hδsin (k + 1)
  have hQ_c0 := (contDiffOn_sphereBallProfile hn hδsin k).continuousOn
  have hB_c1 := contDiffOn_ballFlux hn
    ((contDiffOn_sphereBallProfile hn hδsin k).of_le (by norm_num))
  have hIoo : ∀ y ∈ Ioo (-1 : ℝ) 1,
      (1 - y ^ 2) * deriv (deriv (sphereBallProfile δ n (k + 1))) y -
          (n : ℝ) * y * deriv (sphereBallProfile δ n (k + 1)) y =
        -((k : ℝ) + 1) * sphereBallProfile δ n k y := fun y hy ↦ by
    have hderiv1 : ∀ t ∈ Ioi (-1 : ℝ), HasDerivAt (sphereBallProfile δ n (k + 1))
        (((k : ℝ) + 1) * ballFlux n (sphereBallProfile δ n k) t) t := fun t ht ↦ by
      have hd := (intervalIntegral.integral_hasDerivAt_right
        ((hB_c1.continuousOn.mono (uIcc_subset_Ioi_neg_one hδsin ht)).intervalIntegrable)
        (hB_c1.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi t ht)
        (hB_c1.continuousOn.continuousAt (isOpen_Ioi.mem_nhds ht))).const_mul ((k : ℝ) + 1)
      convert hd using 1; ext u; exact sphereBallProfile_succ_flux δ n k u
    have hderiv1_eq : deriv (sphereBallProfile δ n (k + 1)) =ᶠ[𝓝 y]
        fun t ↦ ((k : ℝ) + 1) * ballFlux n (sphereBallProfile δ n k) t := by
      filter_upwards [isOpen_Ioi.mem_nhds hy.1] with t ht; exact (hderiv1 t ht).deriv
    let G : ℝ → ℝ := fun u ↦ (1 + u) ^ (((n : ℝ) - 2) / 2) * sphereBallProfile δ n k u
    have hG_cont : ContinuousOn G (Ioi (-1 : ℝ)) :=
      (((contDiffOn_const.add contDiffOn_id : ContDiffOn ℝ 1 _ _).rpow_const_of_ne
        fun u hu ↦ by dsimp; linarith [mem_Ioi.mp hu]).continuousOn).mul hQ_c0
    have hint_J : ∀ t ∈ Ioo (-1 : ℝ) 1,
        IntervalIntegrable (fun η : ℝ ↦ (1 - η) ^ (((n : ℝ) - 2) / 2) * G η) volume t 1 :=
      fun t ht ↦ by
        have hr : IntervalIntegrable (fun u : ℝ ↦ u ^ (((n : ℝ) - 2) / 2)) volume 0 (1 - t) :=
          intervalIntegral.intervalIntegrable_rpow'
            (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith)
        exact (by simpa [sub_sub_cancel] using (hr.comp_sub_left 1).symm :
          IntervalIntegrable
            (fun η : ℝ ↦ (1 - η) ^ (((n : ℝ) - 2) / 2)) volume t 1).mul_continuousOn
          (hG_cont.mono (uIcc_subset_Ioi_neg_one ht.1 (by norm_num)))
    let J : ℝ → ℝ := fun t ↦ ∫ η in t..1, (1 - η) ^ (((n : ℝ) - 2) / 2) * G η
    have hB_eq_Ioo : ballFlux n (sphereBallProfile δ n k) =ᶠ[𝓝 y]
        fun t ↦ (1 - t ^ 2) ^ (-(n : ℝ) / 2) * J t := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
      have h1mt : 0 < 1 - t := sub_pos.mpr ht.2
      have h1pt : 0 < 1 + t := by linarith [ht.1]
      let ψ : ℝ → ℝ := fun θ ↦ 1 - θ * (1 - t)
      have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
        (f := ψ) (f' := fun _ ↦ -(1 - t)) (a := (0 : ℝ)) (b := 1)
        (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn
        (fun θ _ ↦ by simpa [ψ] using
          (hasDerivAt_const θ (1 : ℝ)).fun_sub ((hasDerivAt_id' θ).mul_const (1 - t)))
        (fun _ _ ↦ neg_nonpos.mpr h1mt.le)
        (g := fun η ↦ (1 - η) ^ (((n : ℝ) - 2) / 2) * G η)
      rw [show ψ 0 = 1 by simp [ψ], show ψ 1 = t by simp [ψ],
        intervalIntegral.integral_symm t 1] at hsub
      have hI_eq : ∫ θ in (0 : ℝ)..1, θ ^ (((n : ℝ) - 2) / 2) *
          (2 - θ * (1 - t)) ^ (((n : ℝ) - 2) / 2) * sphereBallProfile δ n k (1 - θ * (1 - t)) =
          (1 - t) ^ (-(n : ℝ) / 2) * J t := by
        have hlhs : ∫ θ in (0 : ℝ)..1, θ ^ (((n : ℝ) - 2) / 2) *
            (2 - θ * (1 - t)) ^ (((n : ℝ) - 2) / 2) *
              sphereBallProfile δ n k (1 - θ * (1 - t)) =
            (1 - t) ^ (-(n : ℝ) / 2) * -(∫ θ in (0 : ℝ)..1,
              (1 - ψ θ) ^ (((n : ℝ) - 2) / 2) * G (ψ θ) * -(1 - t)) := by
          rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hθ ↦ ?_)
          rw [uIoc_of_le zero_le_one] at hθ
          dsimp only [G]; rw [show 1 - ψ θ = θ * (1 - t) by dsimp [ψ]; ring,
            show 1 + ψ θ = 2 - θ * (1 - t) by dsimp [ψ]; ring]
          have hrpow : (1 - t) ^ (-(n : ℝ) / 2) * ((1 - t) ^ (((n : ℝ) - 2) / 2) * (1 - t)) =
              1 := by
            conv_lhs => arg 2; arg 2; rw [← Real.rpow_one (1 - t)]
            rw [← Real.rpow_add h1mt, ← Real.rpow_add h1mt,
              show -(n : ℝ) / 2 + (((n : ℝ) - 2) / 2 + 1) = 0 by ring, Real.rpow_zero]
          calc θ ^ (((n : ℝ) - 2) / 2) * (2 - θ * (1 - t)) ^ (((n : ℝ) - 2) / 2) *
                sphereBallProfile δ n k (1 - θ * (1 - t))
              = (θ ^ (((n : ℝ) - 2) / 2) * (2 - θ * (1 - t)) ^ (((n : ℝ) - 2) / 2) *
                  sphereBallProfile δ n k (1 - θ * (1 - t))) *
                  ((1 - t) ^ (-(n : ℝ) / 2) * ((1 - t) ^ (((n : ℝ) - 2) / 2) * (1 - t))) := by
                rw [hrpow, mul_one]
            _ = (1 - t) ^ (-(n : ℝ) / 2) * -((θ * (1 - t)) ^ (((n : ℝ) - 2) / 2) *
                  ((2 - θ * (1 - t)) ^ (((n : ℝ) - 2) / 2) * sphereBallProfile δ n k (ψ θ)) *
                  -(1 - t)) := by rw [Real.mul_rpow hθ.1.le h1mt.le]; dsimp only [ψ]; ring
        rw [hlhs,
          show (fun θ ↦ (1 - ψ θ) ^ (((n : ℝ) - 2) / 2) * G (ψ θ) * -(1 - t)) =
            fun θ ↦
              ((fun η ↦ (1 - η) ^ (((n : ℝ) - 2) / 2) * G η) ∘ ψ) θ * -(1 - t) from rfl,
          hsub, neg_neg]
      dsimp only [ballFlux]; rw [hI_eq, ← mul_assoc, ← Real.mul_rpow h1pt.le h1mt.le,
        show (1 + t) * (1 - t) = 1 - t ^ 2 by ring]
    have hy_pos : 0 < 1 - y ^ 2 := one_sub_sq_pos_of_mem_Ioo hy
    have hpow_deriv : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (-(n : ℝ) / 2))
        (((n : ℝ) * y) * (1 - y ^ 2) ^ (-(n : ℝ) / 2 - 1)) y := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * y) y := by
        simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub ((hasDerivAt_id y).fun_pow 2)
      convert h1.rpow_const (Or.inl hy_pos.ne') using 1; ring
    have hJ_cont_on : ContinuousOn (fun η : ℝ ↦ (1 - η) ^ (((n : ℝ) - 2) / 2) * G η)
        (Ioo (-1 : ℝ) 1) :=
      ((((contDiffOn_const.sub contDiffOn_id : ContDiffOn ℝ 1 _ _).rpow_const_of_ne
        fun u hu ↦ by dsimp; exact (sub_pos.mpr hu.2).ne').continuousOn)).mul
        (hG_cont.mono fun _ hu ↦ hu.1)
    have hJ_deriv : HasDerivAt J (-((1 - y) ^ (((n : ℝ) - 2) / 2) * G y)) y :=
      intervalIntegral.integral_hasDerivAt_left (hint_J y hy)
        (hJ_cont_on.stronglyMeasurableAtFilter isOpen_Ioo y hy)
        (hJ_cont_on.continuousAt (isOpen_Ioo.mem_nhds hy))
    have hB_deriv := (hpow_deriv.mul hJ_deriv).congr_of_eventuallyEq hB_eq_Ioo
    have hrpow1 : (1 - y ^ 2) * (1 - y ^ 2) ^ (-(n : ℝ) / 2 - 1) =
        (1 - y ^ 2) ^ (-(n : ℝ) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (1 - y ^ 2)]
      rw [← Real.rpow_add hy_pos]; congr 1; ring
    have hrpow2 : (1 - y ^ 2) * ((1 - y ^ 2) ^ (-(n : ℝ) / 2) *
        ((1 - y) ^ (((n : ℝ) - 2) / 2) * (1 + y) ^ (((n : ℝ) - 2) / 2))) = 1 := by
      rw [← Real.mul_rpow (sub_pos.mpr hy.2).le (by linarith [hy.1]),
        show (1 - y) * (1 + y) = 1 - y ^ 2 by ring, ← Real.rpow_add hy_pos,
        show -(n : ℝ) / 2 + (((n : ℝ) - 2) / 2) = -1 by ring,
        Real.rpow_neg_one, mul_inv_cancel₀ hy_pos.ne']
    rw [hderiv1_eq.deriv_eq, (hderiv1 y hy.1).deriv,
      (hB_deriv.const_mul ((k : ℝ) + 1)).deriv, hB_eq_Ioo.self_of_nhds]
    dsimp only [G]
    linear_combination ((k : ℝ) + 1) * (n : ℝ) * y * J y * hrpow1 -
      ((k : ℝ) + 1) * sphereBallProfile δ n k y * hrpow2
  rcases lt_or_eq_of_le hz.2 with hz_lt | rfl
  · exact hIoo z ⟨hz.1, hz_lt⟩
  · have hQ1 := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp
      (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) (sphereBallProfile δ n (k + 1)) (Ioi (-1 : ℝ))
        from hQ_c2)
    have hQ2 := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp
      (show ContDiffOn ℝ ((0 : ℕ∞ω) + 1) (deriv (sphereBallProfile δ n (k + 1)))
        (Ioi (-1 : ℝ)) from hQ1.2.2)
    have h1_mem : (1 : ℝ) ∈ Ioi (-1 : ℝ) := by norm_num
    have hcont_lhs : ContinuousWithinAt (fun y : ℝ ↦
        (1 - y ^ 2) * deriv (deriv (sphereBallProfile δ n (k + 1))) y -
          (n : ℝ) * y * deriv (sphereBallProfile δ n (k + 1)) y) (Ioo (-1 : ℝ) 1) 1 :=
      (((continuous_const.sub (continuous_id.pow 2)).continuousWithinAt.mul
        ((hQ2.2.2.continuousOn.continuousAt
          (isOpen_Ioi.mem_nhds h1_mem)).continuousWithinAt)).sub
        ((continuousWithinAt_const.mul continuousAt_id.continuousWithinAt).mul
          ((hQ1.2.2.continuousOn.continuousAt
            (isOpen_Ioi.mem_nhds h1_mem)).continuousWithinAt)))
    have hcont_rhs : ContinuousWithinAt
        (fun y : ℝ ↦ -((k : ℝ) + 1) * sphereBallProfile δ n k y) (Ioo (-1 : ℝ) 1) 1 :=
      continuousWithinAt_const.mul
        ((hQ_c0.continuousAt (isOpen_Ioi.mem_nhds h1_mem)).continuousWithinAt)
    have hne : NeBot (𝓝[Ioo (-1 : ℝ) 1] 1) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by norm_num)]; norm_num)
    exact tendsto_nhds_unique (hcont_lhs.tendsto.congr'
      (eventually_nhdsWithin_of_forall fun y hy ↦ hIoo y hy)) hcont_rhs.tendsto

end PoissonHierarchy

/-! ### Section 4: Asymptotic Concentration Bounds -/

section Asymptotics

variable {n : ℕ}

/-- Explicit high-dimensional lower bound for the mean exit time `u_{δ,1,n}(r)` on `[0, δ]`. -/
@[expose] def sphereTubeExitLower (δ : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ((δ - r) / Real.sin δ) * ((1 - (Real.cos r) ^ n) / ((n : ℝ) * (Real.cos r) ^ (n - 1)))

/-- Definitional unfolding of `TauCeti.Manifold.sphereTubeExitLower`. -/
theorem sphereTubeExitLower_def (δ : ℝ) (n : ℕ) (r : ℝ) :
    sphereTubeExitLower δ n r =
      ((δ - r) / Real.sin δ) * ((1 - (Real.cos r) ^ n) / ((n : ℝ) * (Real.cos r) ^ (n - 1))) :=
  rfl

/-- Evaluation formula for `TauCeti.Manifold.sphereTubeExitLower`. -/
@[simp] theorem sphereTubeExitLower_apply (δ : ℝ) (n : ℕ) (r : ℝ) :
    sphereTubeExitLower δ n r =
      ((δ - r) / Real.sin δ) * ((1 - (Real.cos r) ^ n) / ((n : ℝ) * (Real.cos r) ^ (n - 1))) :=
  rfl

/-- Explicit high-dimensional lower bound hierarchy `F_{δ,k,n}(r)` for `u_{δ,k,n}(r)`. -/
@[expose] def sphereTubeMomentLower (δ : ℝ) (n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, r => sphereTubeExitLower δ n r
  | k + 2, r => ((k : ℝ) + 2) * sphereTubeMomentLower δ n (k + 1) ((r + δ) / 2) *
      (((δ - r) / (2 * (Real.cos r) ^ (n - 1) * Real.sin ((r + δ) / 2))) *
        ((1 - (Real.cos r) ^ n) / (n : ℝ)))

/-- Base case `k = 0` of `TauCeti.Manifold.sphereTubeMomentLower`. -/
@[simp] theorem sphereTubeMomentLower_zero (δ : ℝ) (n : ℕ) (r : ℝ) :
    sphereTubeMomentLower δ n 0 r = 1 := rfl

/-- First moment `k = 1` of `TauCeti.Manifold.sphereTubeMomentLower`. -/
@[simp] theorem sphereTubeMomentLower_one (δ : ℝ) (n : ℕ) (r : ℝ) :
    sphereTubeMomentLower δ n 1 r = sphereTubeExitLower δ n r := rfl

/-- Inductive step `k + 2` of `TauCeti.Manifold.sphereTubeMomentLower`. -/
theorem sphereTubeMomentLower_succ_succ (δ : ℝ) (n k : ℕ) (r : ℝ) :
    sphereTubeMomentLower δ n (k + 2) r =
      ((k : ℝ) + 2) * sphereTubeMomentLower δ n (k + 1) ((r + δ) / 2) *
        (((δ - r) / (2 * (Real.cos r) ^ (n - 1) * Real.sin ((r + δ) / 2))) *
          ((1 - (Real.cos r) ^ n) / (n : ℝ))) := rfl

/-- Explicit uniform upper bound `G_{δ,n}` for the polar ball mean exit time `v_{δ,1,n}`. -/
@[expose] def sphereBallExitUpper (δ : ℝ) (n : ℕ) : ℝ :=
  (1 - Real.cos (Real.pi / 2 - δ)) / ((n : ℝ) * Real.cos (Real.pi / 2 - δ))

/-- Definitional unfolding of `TauCeti.Manifold.sphereBallExitUpper`. -/
theorem sphereBallExitUpper_def (δ : ℝ) (n : ℕ) : sphereBallExitUpper δ n =
    (1 - Real.cos (Real.pi / 2 - δ)) / ((n : ℝ) * Real.cos (Real.pi / 2 - δ)) := rfl

/-- Evaluation formula for `TauCeti.Manifold.sphereBallExitUpper`. -/
@[simp] theorem sphereBallExitUpper_apply (δ : ℝ) (n : ℕ) : sphereBallExitUpper δ n =
    (1 - Real.cos (Real.pi / 2 - δ)) / ((n : ℝ) * Real.cos (Real.pi / 2 - δ)) := rfl

private lemma integral_cos_pow_mul_sin (hn : 1 ≤ n) (τ : ℝ) :
    ∫ l in (0 : ℝ)..τ, (Real.cos l) ^ (n - 1) * Real.sin l =
      (1 - (Real.cos τ) ^ n) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : ∀ l ∈ uIcc (0 : ℝ) τ,
      HasDerivAt (fun x : ℝ ↦ -((Real.cos x) ^ n) / (n : ℝ))
        ((Real.cos l) ^ (n - 1) * Real.sin l) l := fun l _ ↦
    (((Real.hasDerivAt_cos l).fun_pow n).neg.div_const (n : ℝ)).congr_deriv
      (by field_simp [hn0])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((Real.continuous_cos.pow _).mul Real.continuous_sin).intervalIntegrable 0 τ),
    Real.cos_zero, one_pow]; ring

private lemma integral_sin_pow_mul_cos (hn : 1 ≤ n) (τ : ℝ) :
    ∫ l in (0 : ℝ)..τ, (Real.sin l) ^ (n - 1) * Real.cos l =
      (Real.sin τ) ^ n / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : ∀ l ∈ uIcc (0 : ℝ) τ, HasDerivAt (fun x : ℝ ↦ (Real.sin x) ^ n / (n : ℝ))
      ((Real.sin l) ^ (n - 1) * Real.cos l) l := fun l _ ↦
    (((Real.hasDerivAt_sin l).fun_pow n).div_const (n : ℝ)).congr_deriv (by field_simp [hn0])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((Real.continuous_sin.pow _).mul Real.continuous_cos).intervalIntegrable 0 τ),
    Real.sin_zero, zero_pow (by omega : n ≠ 0), zero_div, sub_zero]

private lemma intervalIntegrable_tubeIntegrand (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi / 2) (k : ℕ) {a b : ℝ} (ha : a ∈ Icc 0 δ) (hb : b ∈ Icc 0 δ) :
    IntervalIntegrable (fun τ ↦ (∫ l in (0 : ℝ)..τ, (Real.cos l) ^ (n - 1) *
      sphereTubeExitTime δ n k l) / (Real.cos τ) ^ (n - 1)) volume a b :=
  ((continuousOn_tubeIntegrand hn hδ0.le hδpi k).mono (uIcc_subset_Ioo_of_mem
    ⟨by linarith [Real.pi_pos, ha.1], ha.2.trans_lt hδpi⟩
    ⟨by linarith [Real.pi_pos, hb.1], hb.2.trans_lt hδpi⟩)).intervalIntegrable

/-- Lower bound `sphereTubeExitLower δ n s ≤ sphereTubeExitTime δ n 1 s` for `s ∈ [0, δ]`. -/
theorem sphereTubeExitLower_le_sphereTubeExitTime (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi / 2) {s : ℝ} (hs0 : 0 ≤ s) (hsδ : s ≤ δ) :
    sphereTubeExitLower δ n s ≤ sphereTubeExitTime δ n 1 s := by
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  have hcs_pos : 0 < Real.cos s :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hsδ.trans_lt hδpi⟩
  rw [sphereTubeExitTime_succ, Nat.cast_zero, zero_add, one_mul]
  simp only [sphereTubeExitTime_zero, mul_one]
  have hint_bd : ∀ τ ∈ Icc s δ,
      ((1 - (Real.cos s) ^ n) / ((n : ℝ) * (Real.cos s) ^ (n - 1) * Real.sin δ)) ≤
        (∫ l in (0 : ℝ)..τ, (Real.cos l) ^ (n - 1)) / (Real.cos τ) ^ (n - 1) := by
    intro τ hτ
    have hcτ_pos : 0 < Real.cos τ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, hs0, hτ.1], hτ.2.trans_lt hδpi⟩
    have hcτ_le : Real.cos τ ≤ Real.cos s :=
      Real.strictAntiOn_cos.antitoneOn ⟨hs0, hsδ.trans (by linarith)⟩
        ⟨hs0.trans hτ.1, hτ.2.trans (by linarith)⟩ hτ.1
    have hnum : (1 - (Real.cos s) ^ n) / ((n : ℝ) * Real.sin δ) ≤
        ∫ l in (0 : ℝ)..τ, (Real.cos l) ^ (n - 1) := by
      have h1 : (1 - (Real.cos s) ^ n) / (n : ℝ) ≤ (1 - (Real.cos τ) ^ n) / (n : ℝ) := by
        gcongr
      have h2 : ∫ l in (0 : ℝ)..τ, (Real.cos l) ^ (n - 1) * (Real.sin l / Real.sin δ) ≤
          ∫ l in (0 : ℝ)..τ, (Real.cos l) ^ (n - 1) := by
        refine intervalIntegral.integral_mono_on (hs0.trans hτ.1)
          (((Real.continuous_cos.pow _).mul
            (Real.continuous_sin.div_const _)).intervalIntegrable _ _)
          ((Real.continuous_cos.pow _).intervalIntegrable _ _) fun l hl ↦ ?_
        have hcosl : 0 ≤ (Real.cos l) ^ (n - 1) := pow_nonneg (Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [Real.pi_pos, hl.1], (hl.2.trans hτ.2).trans hδpi.le⟩) _
        have hsin_le : Real.sin l / Real.sin δ ≤ 1 := (div_le_one hsinδ).mpr
          (Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos, hl.1], (hl.2.trans hτ.2).trans hδpi.le⟩
            ⟨by linarith [Real.pi_pos], hδpi.le⟩ (hl.2.trans hτ.2))
        simpa using mul_le_mul_of_nonneg_left hsin_le hcosl
      simp_rw [← mul_div_assoc, intervalIntegral.integral_div, integral_cos_pow_mul_sin hn τ,
        div_div] at h2
      rw [← div_div]
      exact (div_le_div_of_nonneg_right h1 hsinδ.le).trans (by rw [div_div]; exact h2)
    calc (1 - (Real.cos s) ^ n) / ((n : ℝ) * (Real.cos s) ^ (n - 1) * Real.sin δ)
        = ((1 - (Real.cos s) ^ n) / ((n : ℝ) * Real.sin δ)) / (Real.cos s) ^ (n - 1) := by ring
      _ ≤ (∫ l in (0 : ℝ)..τ, (Real.cos l) ^ (n - 1)) / (Real.cos s) ^ (n - 1) :=
          div_le_div_of_nonneg_right hnum (pow_nonneg hcs_pos.le _)
      _ ≤ (∫ l in (0 : ℝ)..τ, (Real.cos l) ^ (n - 1)) / (Real.cos τ) ^ (n - 1) :=
          div_le_div_of_nonneg_left (intervalIntegral.integral_nonneg (hs0.trans hτ.1) fun l hl ↦
            pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hl.1],
              (hl.2.trans hτ.2).trans hδpi.le⟩) _) (pow_pos hcτ_pos _)
            (pow_le_pow_left₀ hcτ_pos.le hcτ_le _)
  have hmono := intervalIntegral.integral_mono_on hsδ intervalIntegrable_const
    (by simpa only [sphereTubeExitTime_zero, mul_one] using
      intervalIntegrable_tubeIntegrand hn hδ0 hδpi 0 ⟨hs0, hsδ⟩ ⟨hδ0.le, le_rfl⟩)
    hint_bd
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  refine le_trans (le_of_eq ?_) hmono
  rw [sphereTubeExitLower_apply]; ring

private lemma sphereTubeMomentLower_nonneg (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi / 2) (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hrδ : r ≤ δ) :
    0 ≤ sphereTubeMomentLower δ n k r := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      rw [sphereTubeMomentLower_one, sphereTubeExitLower_apply]
      have hc : 0 < Real.cos r :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hrδ.trans_lt hδpi⟩
      exact mul_nonneg
        (div_nonneg (sub_nonneg.mpr hrδ) (Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)).le)
        (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hc.le (Real.cos_le_one r)))
          (mul_nonneg (by positivity) (pow_nonneg hc.le _)))
    | succ k =>
      rw [sphereTubeMomentLower_succ_succ]
      have hc : 0 < Real.cos r :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hrδ.trans_lt hδpi⟩
      have hsinm : 0 < Real.sin ((r + δ) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      exact mul_nonneg (mul_nonneg (by positivity) (ih (by linarith) (by linarith))) (mul_nonneg
        (div_nonneg (sub_nonneg.mpr hrδ)
          (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc.le _)) hsinm.le))
        (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hc.le (Real.cos_le_one r))) (by positivity)))

/-- Higher-moment lower bound `sphereTubeMomentLower δ n k s ≤ sphereTubeExitTime δ n k s` for
`1 ≤ k` and `s ∈ [0, δ]`. -/
theorem sphereTubeMomentLower_le_sphereTubeExitTime (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi / 2) {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs0 : 0 ≤ s)
    (hsδ : s ≤ δ) :
    sphereTubeMomentLower δ n k s ≤ sphereTubeExitTime δ n k s := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact sphereTubeExitLower_le_sphereTubeExitTime hn hδ0 hδpi hs0 hsδ
    | succ k =>
      let m := (s + δ) / 2
      have hsm : s ≤ m := by dsimp [m]; linarith
      have hmδ : m ≤ δ := by dsimp [m]; linarith
      have hsinm : 0 < Real.sin m := Real.sin_pos_of_pos_of_lt_pi (by dsimp [m]; linarith)
        (by dsimp [m]; linarith)
      have hcs_pos : 0 < Real.cos s :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hsδ.trans_lt hδpi⟩
      have hu_ih := ih (Nat.succ_pos k) (by dsimp [m]; linarith) hmδ
      have hF_nonneg :=
        sphereTubeMomentLower_nonneg hn hδ0 hδpi (k + 1) (by dsimp [m]; linarith) hmδ
      have hsplit : ∫ τ in s..m, (∫ l in (0 : ℝ)..τ, (Real.cos l) ^ (n - 1) *
            sphereTubeExitTime δ n (k + 1) l) / (Real.cos τ) ^ (n - 1) ≤
          ∫ τ in s..δ, (∫ l in (0 : ℝ)..τ, (Real.cos l) ^ (n - 1) *
            sphereTubeExitTime δ n (k + 1) l) / (Real.cos τ) ^ (n - 1) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_tubeIntegrand hn hδ0 hδpi (k + 1) ⟨hs0, hsδ⟩
            ⟨by dsimp [m]; linarith, hmδ⟩)
          (intervalIntegrable_tubeIntegrand hn hδ0 hδpi (k + 1) ⟨by dsimp [m]; linarith, hmδ⟩
            ⟨hδ0.le, le_rfl⟩)]
        exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hmδ fun τ hτ ↦
          div_nonneg (intervalIntegral.integral_nonneg (by linarith [hτ.1, hs0, hsm])
            fun l hl ↦ mul_nonneg (pow_nonneg (Real.cos_nonneg_of_mem_Icc
              ⟨by linarith [Real.pi_pos, hl.1], (hl.2.trans hτ.2).trans hδpi.le⟩) _)
              (sphereTubeExitTime_nonneg hδpi (k + 1) hl.1 (hl.2.trans hτ.2)))
            (pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hτ.1],
              hτ.2.trans hδpi.le⟩) _))
      have h_tau : ∀ τ ∈ Icc s m, sphereTubeMomentLower δ n (k + 1) m *
          ((1 - (Real.cos s) ^ n) / ((n : ℝ) * (Real.cos s) ^ (n - 1) * Real.sin m)) ≤
          (∫ l in (0 : ℝ)..τ, (Real.cos l) ^ (n - 1) *
            sphereTubeExitTime δ n (k + 1) l) / (Real.cos τ) ^ (n - 1) := by
        intro τ hτ
        have hcτ_pos : 0 < Real.cos τ := Real.cos_pos_of_mem_Ioo
          ⟨by linarith [Real.pi_pos, hs0, hτ.1], (hτ.2.trans hmδ).trans_lt hδpi⟩
        have hcτ_le : Real.cos τ ≤ Real.cos s := Real.strictAntiOn_cos.antitoneOn
          ⟨hs0, hsδ.trans (by linarith)⟩
          ⟨hs0.trans hτ.1, (hτ.2.trans hmδ).trans (by linarith)⟩ hτ.1
        have hu_cont := continuousOn_tubeMul hn hδ0.le hδpi (k + 1)
        have hsplit_in : ∫ l in (0 : ℝ)..s, (Real.cos l) ^ (n - 1) *
              sphereTubeExitTime δ n (k + 1) l ≤
            ∫ l in (0 : ℝ)..τ, (Real.cos l) ^ (n - 1) * sphereTubeExitTime δ n (k + 1) l := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            ((hu_cont.mono (uIcc_subset_Ioo_of_mem ⟨by linarith [Real.pi_pos], by positivity⟩
              ⟨by linarith [Real.pi_pos], hsδ.trans_lt hδpi⟩)).intervalIntegrable)
            ((hu_cont.mono (uIcc_subset_Ioo_of_mem ⟨by linarith [Real.pi_pos, hs0],
              hsδ.trans_lt hδpi⟩ ⟨by linarith [Real.pi_pos, hs0, hτ.1],
              (hτ.2.trans hmδ).trans_lt hδpi⟩)).intervalIntegrable)]
          exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hτ.1 fun l hl ↦
            mul_nonneg (pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hl.1],
              ((hl.2.trans hτ.2).trans hmδ).trans hδpi.le⟩) _)
              (sphereTubeExitTime_nonneg hδpi (k + 1) (hs0.trans hl.1)
                ((hl.2.trans hτ.2).trans hmδ)))
        have hlow_in : sphereTubeMomentLower δ n (k + 1) m * ((1 - (Real.cos s) ^ n) /
              ((n : ℝ) * Real.sin m)) ≤
            ∫ l in (0 : ℝ)..s,
              (Real.cos l) ^ (n - 1) * sphereTubeExitTime δ n (k + 1) l := by
          have hI : ∫ l in (0 : ℝ)..s, (Real.cos l) ^ (n - 1) *
              (sphereTubeMomentLower δ n (k + 1) m * (Real.sin l / Real.sin m)) ≤
              ∫ l in (0 : ℝ)..s,
                (Real.cos l) ^ (n - 1) * sphereTubeExitTime δ n (k + 1) l := by
            refine intervalIntegral.integral_mono_on hs0
              (((Real.continuous_cos.pow _).mul (continuous_const.mul
                (Real.continuous_sin.div_const _))).intervalIntegrable _ _)
              ((hu_cont.mono (uIcc_subset_Ioo_of_mem ⟨by linarith [Real.pi_pos], by positivity⟩
                ⟨by linarith [Real.pi_pos], hsδ.trans_lt hδpi⟩)).intervalIntegrable)
              fun l hl ↦ ?_
            have hcosl : 0 ≤ (Real.cos l) ^ (n - 1) := pow_nonneg (Real.cos_nonneg_of_mem_Icc
              ⟨by linarith [Real.pi_pos, hl.1], (hl.2.trans hsδ).trans hδpi.le⟩) _
            have hsin_le : Real.sin l / Real.sin m ≤ 1 := (div_le_one hsinm).mpr
              (Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith [Real.pi_pos, hl.1], (hl.2.trans hsδ).trans hδpi.le⟩
                ⟨by linarith [Real.pi_pos], hmδ.trans hδpi.le⟩ (hl.2.trans hsm))
            have hu_ge := hu_ih.trans (antitoneOn_sphereTubeExitTime hn hδ0.le hδpi (k + 1)
              ⟨hl.1, hl.2.trans hsδ⟩ ⟨by dsimp [m]; linarith, hmδ⟩ (hl.2.trans hsm))
            exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hsin_le hF_nonneg).trans
              (by simpa using hu_ge)) hcosl
          have heq_I : ∫ l in (0 : ℝ)..s, (Real.cos l) ^ (n - 1) *
                (sphereTubeMomentLower δ n (k + 1) m * (Real.sin l / Real.sin m)) =
              sphereTubeMomentLower δ n (k + 1) m * ((1 - (Real.cos s) ^ n) /
                ((n : ℝ) * Real.sin m)) := by
            simp_rw [show ∀ l : ℝ, (Real.cos l) ^ (n - 1) *
                (sphereTubeMomentLower δ n (k + 1) m * (Real.sin l / Real.sin m)) =
              ((Real.cos l) ^ (n - 1) * Real.sin l) *
                (sphereTubeMomentLower δ n (k + 1) m / Real.sin m) from fun l ↦ by ring]
            rw [intervalIntegral.integral_mul_const, integral_cos_pow_mul_sin hn s]; ring
          exact heq_I ▸ hI
        calc sphereTubeMomentLower δ n (k + 1) m *
              ((1 - (Real.cos s) ^ n) / ((n : ℝ) * (Real.cos s) ^ (n - 1) * Real.sin m))
            = (sphereTubeMomentLower δ n (k + 1) m * ((1 - (Real.cos s) ^ n) /
                ((n : ℝ) * Real.sin m))) / (Real.cos s) ^ (n - 1) := by ring
          _ ≤ (∫ l in (0 : ℝ)..τ,
                (Real.cos l) ^ (n - 1) * sphereTubeExitTime δ n (k + 1) l) /
                (Real.cos s) ^ (n - 1) :=
              div_le_div_of_nonneg_right (hlow_in.trans hsplit_in) (pow_nonneg hcs_pos.le _)
          _ ≤ (∫ l in (0 : ℝ)..τ,
                (Real.cos l) ^ (n - 1) * sphereTubeExitTime δ n (k + 1) l) /
                (Real.cos τ) ^ (n - 1) :=
              div_le_div_of_nonneg_left (intervalIntegral.integral_nonneg (hs0.trans hτ.1)
                fun l hl ↦ mul_nonneg (pow_nonneg (Real.cos_nonneg_of_mem_Icc
                  ⟨by linarith [Real.pi_pos, hl.1],
                    ((hl.2.trans hτ.2).trans hmδ).trans hδpi.le⟩) _)
                  (sphereTubeExitTime_nonneg hδpi (k + 1) hl.1 ((hl.2.trans hτ.2).trans hmδ)))
                (pow_pos hcτ_pos _) (pow_le_pow_left₀ hcτ_pos.le hcτ_le _)
      have hmono := intervalIntegral.integral_mono_on hsm intervalIntegrable_const
        (intervalIntegrable_tubeIntegrand hn hδ0 hδpi (k + 1) ⟨hs0, hsδ⟩
          ⟨by dsimp [m]; linarith, hmδ⟩) h_tau
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      rw [sphereTubeExitTime_succ, sphereTubeMomentLower_succ_succ]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hmono.trans hsplit) (by positivity))
      dsimp only [m]; push_cast; ring

private lemma tendsto_inv_nat_mul_pow_atTop {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) * c ^ n)⁻¹) atTop atTop :=
  (tendsto_nhdsWithin_iff.mpr ⟨tendsto_self_mul_const_pow_of_lt_one hc0.le hc1,
    by filter_upwards [eventually_ge_atTop 1] with n hn
       exact mul_pos (Nat.cast_pos.mpr hn) (pow_pos hc0 n)⟩).inv_tendsto_nhdsGT_zero

/-- For `r ∈ (0, δ)` and `1 ≤ k`, `sphereTubeMomentLower δ n k r → +∞` as `n → ∞`. -/
theorem tendsto_sphereTubeMomentLower_atTop {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 < r) (hrδ : r < δ) :
    Tendsto (fun n ↦ sphereTubeMomentLower δ n k r) atTop atTop := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    have hcos_pos : 0 < Real.cos r :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hrδ.trans hδpi⟩
    have hcos_lt : Real.cos r < 1 := by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hr0.le, hrδ.le.trans (by linarith [Real.pi_pos])⟩ hr0
    have hinv := tendsto_inv_nat_mul_pow_atTop hcos_pos hcos_lt
    have h1m : Tendsto (fun n : ℕ ↦ 1 - (Real.cos r) ^ n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hcos_pos.le hcos_lt)
    cases k with
    | zero =>
      have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
      have hc_pos : 0 < ((δ - r) / Real.sin δ) * Real.cos r := by positivity
      have h_mul := (tendsto_const_nhds (x := ((δ - r) / Real.sin δ) * Real.cos r)).mul h1m
      rw [mul_one] at h_mul
      refine (h_mul.pos_mul_atTop hc_pos hinv).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Nat.zero_add]; simp only [sphereTubeMomentLower_one, sphereTubeExitLower_apply]
      have hpow : (Real.cos r) ^ (n - 1) * Real.cos r = (Real.cos r) ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      field_simp [hcos_pos.ne']; linear_combination (1 - Real.cos r ^ n) * hpow
    | succ k =>
      let m := (r + δ) / 2
      have hm_ih := ih (Nat.succ_pos k) (r := m) (by dsimp [m]; linarith) (by dsimp [m]; linarith)
      have hsinm : 0 < Real.sin m := Real.sin_pos_of_pos_of_lt_pi (by dsimp [m]; linarith)
        (by dsimp [m]; linarith)
      have hc_pos : 0 < ((k : ℝ) + 2) * ((δ - r) / (2 * Real.sin m)) * Real.cos r := by
        have : 0 < δ - r := sub_pos.mpr hrδ; positivity
      have h_mul := (tendsto_const_nhds (x := ((k : ℝ) + 2) *
        ((δ - r) / (2 * Real.sin m)) * Real.cos r)).mul h1m; rw [mul_one] at h_mul
      refine (hm_ih.atTop_mul_atTop₀ (h_mul.pos_mul_atTop hc_pos hinv)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [sphereTubeMomentLower_succ_succ]
      have hpow : (Real.cos r) ^ (n - 1) * Real.cos r = (Real.cos r) ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      dsimp only [m]; field_simp [hcos_pos.ne']
      linear_combination (sphereTubeMomentLower δ n (k + 1) ((r + δ) / 2) *
        (1 - Real.cos r ^ n) / Real.sin ((r + δ) / 2)) * hpow

/-- Uniform upper bound `sphereBallExitTime δ n 1 t ≤ sphereBallExitUpper δ n`. -/
theorem sphereBallExitTime_one_le_sphereBallExitUpper (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi / 2) {t : ℝ} (ht0 : 0 ≤ t) (htδ : t ≤ Real.pi / 2 - δ) :
    sphereBallExitTime δ n 1 t ≤ sphereBallExitUpper δ n := by
  have hcos_edge : 0 < Real.cos (Real.pi / 2 - δ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have h_pt : ∀ τ ∈ Icc t (Real.pi / 2 - δ),
      (∫ l in (0 : ℝ)..τ, (Real.sin l) ^ (n - 1)) / (Real.sin τ) ^ (n - 1) ≤
        Real.sin τ / ((n : ℝ) * Real.cos (Real.pi / 2 - δ)) := by
    intro τ hτ
    have hnum : ∫ l in (0 : ℝ)..τ, (Real.sin l) ^ (n - 1) ≤
        ((Real.sin τ) ^ n) / ((n : ℝ) * Real.cos (Real.pi / 2 - δ)) := by
      have h1 : ∫ l in (0 : ℝ)..τ, (Real.sin l) ^ (n - 1) ≤
          ∫ l in (0 : ℝ)..τ, ((Real.sin l) ^ (n - 1) * Real.cos l) /
            Real.cos (Real.pi / 2 - δ) := by
        refine intervalIntegral.integral_mono_on (ht0.trans hτ.1)
          ((Real.continuous_sin.pow _).intervalIntegrable _ _)
          ((((Real.continuous_sin.pow _).mul Real.continuous_cos).div_const _).intervalIntegrable
            _ _) fun l hl ↦ ?_
        have hsinl : 0 ≤ (Real.sin l) ^ (n - 1) := pow_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi hl.1
            (hl.2.trans (by linarith [Real.pi_pos, hδ0, hτ.2]))) _
        have hcos_ge : 1 ≤ Real.cos l / Real.cos (Real.pi / 2 - δ) := (one_le_div hcos_edge).mpr
          (Real.strictAntiOn_cos.antitoneOn
            ⟨hl.1, (hl.2.trans hτ.2).trans (by linarith [Real.pi_pos])⟩
            ⟨by linarith, by linarith [Real.pi_pos]⟩ (hl.2.trans hτ.2))
        simpa [div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_left hcos_ge hsinl
      rw [intervalIntegral.integral_div, integral_sin_pow_mul_cos hn τ, div_div] at h1; exact h1
    rcases eq_or_lt_of_le (ht0.trans hτ.1) with rfl | hτ_pos
    · simp
    · have hsinτ : 0 < Real.sin τ :=
        Real.sin_pos_of_pos_of_lt_pi hτ_pos (by linarith [Real.pi_pos, hδ0, hτ.2])
      calc (∫ l in (0 : ℝ)..τ, (Real.sin l) ^ (n - 1)) / (Real.sin τ) ^ (n - 1)
          ≤ ((Real.sin τ) ^ n / ((n : ℝ) * Real.cos (Real.pi / 2 - δ))) /
              (Real.sin τ) ^ (n - 1) :=
            div_le_div_of_nonneg_right hnum (pow_nonneg hsinτ.le _)
        _ = Real.sin τ / ((n : ℝ) * Real.cos (Real.pi / 2 - δ)) := by
            rw [show (Real.sin τ) ^ n = (Real.sin τ) ^ (n - 1) * Real.sin τ by
              rw [← pow_succ, Nat.sub_add_cancel hn] ]
            field_simp [hsinτ.ne']
  have hmono := intervalIntegral.integral_mono_on htδ
    (by simpa only [sphereBallExitTime_zero, mul_one] using
      (intervalIntegrable_ballIntegrand hn hδ0 hδpi 0
        ⟨ht0, htδ⟩ ⟨by linarith, le_rfl⟩ htδ))
    ((Real.continuous_sin.div_const _).intervalIntegrable _ _) h_pt
  rw [sphereBallExitTime_succ, Nat.cast_zero, zero_add, one_mul]
  simp only [sphereBallExitTime_zero, mul_one]
  rw [intervalIntegral.integral_div, integral_sin] at hmono
  exact hmono.trans (div_le_div_of_nonneg_right (sub_le_sub_right (Real.cos_le_one t) _)
    (by positivity))

/-- `sphereBallExitUpper δ n → 0` as `n → ∞`. -/
theorem tendsto_sphereBallExitUpper_atTop (δ : ℝ) :
    Tendsto (sphereBallExitUpper δ) atTop (𝓝 0) := by
  have h : (fun n : ℕ ↦ sphereBallExitUpper δ n) = fun n : ℕ ↦
      ((1 - Real.cos (Real.pi / 2 - δ)) / Real.cos (Real.pi / 2 - δ)) / (n : ℝ) := by
    ext n; simp [sphereBallExitUpper_apply]; ring
  rw [show sphereBallExitUpper δ = _ from h]
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- `sphereBallExitTime δ n 1 t → 0` as `n → ∞` for `t ∈ [0, π / 2 - δ]`. -/
theorem tendsto_sphereBallExitTime_one_atTop {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    {t : ℝ} (ht0 : 0 ≤ t) (htδ : t ≤ Real.pi / 2 - δ) :
    Tendsto (fun n ↦ sphereBallExitTime δ n 1 t) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_sphereBallExitUpper_atTop δ) (Eventually.of_forall fun _ ↦
      sphereBallExitTime_nonneg hδ0.le hδpi 1 ht0 htδ)
    (by filter_upwards [eventually_ge_atTop 1] with n hn
        exact sphereBallExitTime_one_le_sphereBallExitUpper hn hδ0 hδpi ht0 htδ)

/-- Factorial upper bound `v_{δ,k,n}(t) ≤ k! * (v_{δ,1,n}(0)) ^ k` for `1 ≤ k` and
`t ∈ [0, π / 2 - δ]`. -/
theorem sphereBallExitTime_le_factorial_mul_pow (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi / 2) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht0 : 0 ≤ t)
    (htδ : t ≤ Real.pi / 2 - δ) :
    sphereBallExitTime δ n k t ≤ (k.factorial : ℝ) * (sphereBallExitTime δ n 1 0) ^ k := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simpa using
        antitoneOn_sphereBallExitTime hn hδ0 hδpi 1 ⟨le_rfl, by linarith⟩ ⟨ht0, htδ⟩ ht0
    | succ k =>
      have hk_ih := ih (Nat.succ_pos k) le_rfl (by linarith)
      have hδsin : -1 < Real.sin δ :=
        by linarith [Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)]
      have hv_cont : ContinuousOn (sphereBallExitTime δ n (k + 1)) (Icc 0 (Real.pi / 2 - δ)) :=
        (((contDiffOn_sphereBallProfile hn hδsin (k + 1)).continuousOn.comp
          Real.continuous_cos.continuousOn fun l hl ↦ by
            have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hl.1],
              hl.2.trans_lt (by linarith)⟩
            change -1 < Real.cos l; linarith).congr fun l hl ↦
              (sphereBallProfile_cos_eq hn hδ0 hδpi (k + 1) hl.1
                (hl.2.trans_lt (by linarith))).symm)
      have h_pt : ∀ τ ∈ Icc t (Real.pi / 2 - δ),
          (∫ l in (0 : ℝ)..τ, (Real.sin l) ^ (n - 1) * sphereBallExitTime δ n (k + 1) l) /
              (Real.sin τ) ^ (n - 1) ≤
            sphereBallExitTime δ n (k + 1) 0 *
              ((∫ l in (0 : ℝ)..τ, (Real.sin l) ^ (n - 1)) / (Real.sin τ) ^ (n - 1)) := by
        intro τ hτ
        have hτ0 : 0 ≤ τ := ht0.trans hτ.1
        have hτpi : τ ≤ Real.pi := hτ.2.trans (by linarith [Real.pi_pos])
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_
          (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hτ0 hτpi) _)
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hτ0
          (((Real.continuous_sin.pow _).continuousOn.mul (hv_cont.mono fun l hl ↦
            ⟨(uIcc_of_le hτ0 ▸ hl).1,
              (uIcc_of_le hτ0 ▸ hl).2.trans hτ.2⟩)).intervalIntegrable)
          ((continuousOn_const.mul (Real.continuous_sin.pow _).continuousOn).intervalIntegrable)
          fun l hl ↦ ?_
        have hsinl : 0 ≤ (Real.sin l) ^ (n - 1) :=
          pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hl.1 (hl.2.trans hτpi)) _
        have hv_le := antitoneOn_sphereBallExitTime hn hδ0 hδpi (k + 1)
          ⟨le_rfl, by linarith⟩ ⟨hl.1, hl.2.trans hτ.2⟩ hl.1
        rw [mul_comm (sphereBallExitTime δ n (k + 1) 0)]
        exact mul_le_mul_of_nonneg_left hv_le hsinl
      have hmono := intervalIntegral.integral_mono_on htδ
        (intervalIntegrable_ballIntegrand hn hδ0 hδpi (k + 1)
          ⟨ht0, htδ⟩ ⟨by linarith, le_rfl⟩ htδ)
        (by simpa only [sphereBallExitTime_zero, mul_one] using
          (intervalIntegrable_ballIntegrand hn hδ0 hδpi 0
            ⟨ht0, htδ⟩ ⟨by linarith, le_rfl⟩ htδ).const_mul
              (sphereBallExitTime δ n (k + 1) 0)) h_pt
      rw [intervalIntegral.integral_const_mul] at hmono
      have hv1_t : sphereBallExitTime δ n 1 t ≤ sphereBallExitTime δ n 1 0 :=
        antitoneOn_sphereBallExitTime hn hδ0 hδpi 1 ⟨le_rfl, by linarith⟩ ⟨ht0, htδ⟩ ht0
      have hv1_eq : sphereBallExitTime δ n 1 t = ∫ τ in t..(Real.pi / 2 - δ),
          (∫ l in (0 : ℝ)..τ, (Real.sin l) ^ (n - 1)) / (Real.sin τ) ^ (n - 1) := by
        rw [show sphereBallExitTime δ n 1 t = sphereBallExitTime δ n (0 + 1) t from rfl,
          sphereBallExitTime_succ]
        simp only [Nat.cast_zero, zero_add, one_mul, sphereBallExitTime_zero, mul_one]
      have hv1_nonneg : 0 ≤ sphereBallExitTime δ n 1 0 :=
        sphereBallExitTime_nonneg hδ0.le hδpi 1 le_rfl (by linarith)
      calc sphereBallExitTime δ n (k + 2) t
          = ((k : ℝ) + 2) * ∫ τ in t..(Real.pi / 2 - δ),
              (∫ l in (0 : ℝ)..τ, (Real.sin l) ^ (n - 1) * sphereBallExitTime δ n (k + 1) l) /
                (Real.sin τ) ^ (n - 1) := by rw [sphereBallExitTime_succ]; push_cast; ring
        _ ≤ ((k : ℝ) + 2) *
              (sphereBallExitTime δ n (k + 1) 0 * sphereBallExitTime δ n 1 t) := by
            rw [hv1_eq]; exact mul_le_mul_of_nonneg_left hmono (by positivity)
        _ ≤ ((k : ℝ) + 2) *
              (((k + 1).factorial : ℝ) * (sphereBallExitTime δ n 1 0) ^ (k + 1) *
                sphereBallExitTime δ n 1 0) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hk_ih hv1_t
              (sphereBallExitTime_nonneg hδ0.le hδpi 1 ht0 htδ) (by positivity)) (by positivity)
        _ = ((k + 2).factorial : ℝ) * (sphereBallExitTime δ n 1 0) ^ (k + 2) := by
            rw [show (k + 2).factorial = (k + 2) * (k + 1).factorial from
                Nat.factorial_succ (k + 1), Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, pow_succ]
            ring

/-- `sphereBallExitTime δ n k t → 0` as `n → ∞` for `1 ≤ k` and
`t ∈ [0, π / 2 - δ]`. -/
theorem tendsto_sphereBallExitTime_atTop {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (htδ : t ≤ Real.pi / 2 - δ) :
    Tendsto (fun n ↦ sphereBallExitTime δ n k t) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n ↦ (k.factorial : ℝ) * (sphereBallExitTime δ n 1 0) ^ k)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ (k.factorial : ℝ) * (sphereBallExitTime δ n 1 0) ^ k)
        atTop (𝓝 ((k.factorial : ℝ) * (0 : ℝ) ^ k)) :=
      tendsto_const_nhds.mul ((tendsto_sphereBallExitTime_one_atTop hδ0 hδpi le_rfl
        (by linarith)).pow k)
    simpa [zero_pow (by omega : k ≠ 0)] using h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ sphereBallExitTime_nonneg hδ0.le hδpi k ht0 htδ)
    (by filter_upwards [eventually_ge_atTop 1] with n hn
        exact sphereBallExitTime_le_factorial_mul_pow hn hδ0 hδpi hk ht0 htδ)

end Asymptotics

end TauCeti.Manifold

end
