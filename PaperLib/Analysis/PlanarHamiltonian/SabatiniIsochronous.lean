/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PlanarHamiltonian.ChiconePeriod

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sabatini's Integral Invariant and Polar Isochronicity for Liénard Systems

Reusable theory of classical planar Liénard systems
$$x'(t) = y(t), \qquad y'(t) = -g(x(t)) - f(x(t))\,y(t),$$
centers and isochronous centers at the origin, Sabatini's integral invariant
$$\Phi_{f,g}(z) = \left(\int_0^z s\,f(s)\,ds\right)^2 - z^3\bigl(g(z) - g'(0)\,z\bigr)$$
(Sabatini 1999, *J. Differential Equations* 152, 467–487), and polar-coordinate isochronicity for
linear-damping cubic-restoring systems on the Sabatini zero-invariant locus, proved under standard
Lean axioms.

## Main declarations

* **Liénard solutions, centers, and isochronous centers**: `ODE.IsLienardSystemSol`,
  `ODE.isLienardSystemSol_def`, `ODE.isLienardSystemSol_iff`,
  `ODE.IsLienardSystemSol.hasDerivAt_x`, `ODE.IsLienardSystemSol.hasDerivAt_y`,
  `ODE.IsLienardSystemSol.continuous_x`, `ODE.IsLienardSystemSol.continuous_y`,
  `ODE.IsLienardCenter`, `ODE.isLienardCenter_def`, `ODE.isLienardCenter_iff`,
  `ODE.IsLienardIsochronousCenter`, `ODE.isLienardIsochronousCenter_def`,
  `ODE.isLienardIsochronousCenter_iff`, `ODE.IsLienardIsochronousCenter.isLienardCenter`.
* **Sabatini's integral invariant**: `ODE.sabatiniInvariant`, `ODE.sabatiniInvariant_def`,
  `ODE.sabatiniInvariant_apply`, `ODE.sabatiniInvariant_zero`,
  `ODE.sabatiniInvariant_of_f_zero`.
* **Polar-coordinate isochronicity**:
  `ODE.isLienardIsochronousCenter_linearDamping_cubicRestoring`.
* **Base case and hypothesis-sharpness witnesses**:
  `ODE.isLienardIsochronousCenter_harmonic_witness`,
  `ODE.sabatiniInvariant_nonOdd_focus_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ODE

/-! ### Section 1: Planar Liénard systems, centers, and isochronous centers -/

/-- Classical global solution predicate for the first-order planar Liénard system
`x'(t) = y(t)`, `y'(t) = -g(x(t)) - f(x(t)) * y(t)`. -/
def IsLienardSystemSol (f g x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (y t) t ∧ HasDerivAt y (-g (x t) - f (x t) * y t) t

theorem isLienardSystemSol_def (f g x y : ℝ → ℝ) :
    IsLienardSystemSol f g x y =
      (∀ t : ℝ, HasDerivAt x (y t) t ∧ HasDerivAt y (-g (x t) - f (x t) * y t) t) :=
  rfl

@[simp, grind =]
theorem isLienardSystemSol_iff (f g x y : ℝ → ℝ) :
    IsLienardSystemSol f g x y ↔
      ∀ t : ℝ, HasDerivAt x (y t) t ∧ HasDerivAt y (-g (x t) - f (x t) * y t) t :=
  Iff.rfl

theorem IsLienardSystemSol.hasDerivAt_x {f g x y : ℝ → ℝ}
    (h : IsLienardSystemSol f g x y) (t : ℝ) : HasDerivAt x (y t) t :=
  (h t).1

theorem IsLienardSystemSol.hasDerivAt_y {f g x y : ℝ → ℝ}
    (h : IsLienardSystemSol f g x y) (t : ℝ) : HasDerivAt y (-g (x t) - f (x t) * y t) t :=
  (h t).2

theorem IsLienardSystemSol.continuous_x {f g x y : ℝ → ℝ}
    (h : IsLienardSystemSol f g x y) : Continuous x :=
  continuous_iff_continuousAt.mpr fun t ↦ (h t).1.continuousAt

theorem IsLienardSystemSol.continuous_y {f g x y : ℝ → ℝ}
    (h : IsLienardSystemSol f g x y) : Continuous y :=
  continuous_iff_continuousAt.mpr fun t ↦ (h t).2.continuousAt

/-- Center predicate at the origin `(0, 0)` for the planar Liénard system with damping `f` and
restoring force `g`: there exists an open neighborhood `U` of `(0, 0)` every punctured point of
which lies on a non-constant periodic orbit. -/
def IsLienardCenter (f g : ℝ → ℝ) : Prop :=
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0, 0) ∈ U ∧
    ∀ p ∈ U, p ≠ (0, 0) → ∃ x y : ℝ → ℝ, ∃ T > 0,
      IsLienardSystemSol f g x y ∧ x 0 = p.1 ∧ y 0 = p.2 ∧
        Function.Periodic x T ∧ Function.Periodic y T ∧ ¬ (∀ t, x t = p.1 ∧ y t = p.2)

theorem isLienardCenter_def (f g : ℝ → ℝ) :
    IsLienardCenter f g =
      (∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0, 0) ∈ U ∧
        ∀ p ∈ U, p ≠ (0, 0) → ∃ x y : ℝ → ℝ, ∃ T > 0,
          IsLienardSystemSol f g x y ∧ x 0 = p.1 ∧ y 0 = p.2 ∧
            Function.Periodic x T ∧ Function.Periodic y T ∧ ¬ (∀ t, x t = p.1 ∧ y t = p.2)) :=
  rfl

@[simp, grind =]
theorem isLienardCenter_iff (f g : ℝ → ℝ) :
    IsLienardCenter f g ↔
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0, 0) ∈ U ∧
        ∀ p ∈ U, p ≠ (0, 0) → ∃ x y : ℝ → ℝ, ∃ T > 0,
          IsLienardSystemSol f g x y ∧ x 0 = p.1 ∧ y 0 = p.2 ∧
            Function.Periodic x T ∧ Function.Periodic y T ∧ ¬ (∀ t, x t = p.1 ∧ y t = p.2) :=
  Iff.rfl

/-- Isochronous center predicate of period `T > 0` at the origin `(0, 0)` for the planar Liénard
system with damping `f` and restoring force `g`: every point in an open neighborhood `U` of
`(0, 0)` lies on a `T`-periodic orbit (non-constant whenever `p ≠ (0, 0)`). -/
def IsLienardIsochronousCenter (f g : ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0, 0) ∈ U ∧
    ∀ p ∈ U, ∃ x y : ℝ → ℝ,
      IsLienardSystemSol f g x y ∧ x 0 = p.1 ∧ y 0 = p.2 ∧
        Function.Periodic x T ∧ Function.Periodic y T ∧
        (p ≠ (0, 0) → ¬ (∀ t, x t = p.1 ∧ y t = p.2))

theorem isLienardIsochronousCenter_def (f g : ℝ → ℝ) (T : ℝ) :
    IsLienardIsochronousCenter f g T =
      (0 < T ∧ ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0, 0) ∈ U ∧
        ∀ p ∈ U, ∃ x y : ℝ → ℝ,
          IsLienardSystemSol f g x y ∧ x 0 = p.1 ∧ y 0 = p.2 ∧
            Function.Periodic x T ∧ Function.Periodic y T ∧
            (p ≠ (0, 0) → ¬ (∀ t, x t = p.1 ∧ y t = p.2))) :=
  rfl

@[simp, grind =]
theorem isLienardIsochronousCenter_iff (f g : ℝ → ℝ) (T : ℝ) :
    IsLienardIsochronousCenter f g T ↔
      0 < T ∧ ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0, 0) ∈ U ∧
        ∀ p ∈ U, ∃ x y : ℝ → ℝ,
          IsLienardSystemSol f g x y ∧ x 0 = p.1 ∧ y 0 = p.2 ∧
            Function.Periodic x T ∧ Function.Periodic y T ∧
            (p ≠ (0, 0) → ¬ (∀ t, x t = p.1 ∧ y t = p.2)) :=
  Iff.rfl

/-- Every isochronous center of positive period `T` is in particular a center. -/
theorem IsLienardIsochronousCenter.isLienardCenter {f g : ℝ → ℝ} {T : ℝ}
    (h : IsLienardIsochronousCenter f g T) : IsLienardCenter f g := by
  obtain ⟨hT, U, hU, h0, hfor⟩ := h
  refine ⟨U, hU, h0, fun p hp hp0 ↦ ?_⟩
  obtain ⟨x, y, hsol, hx0, hy0, hpx, hpy, hnc⟩ := hfor p hp
  exact ⟨x, y, T, hT, hsol, hx0, hy0, hpx, hpy, hnc hp0⟩

/-! ### Section 2: Sabatini's integral invariant -/

/-- Sabatini's integral invariant `(∫ s in 0..z, s * f s) ^ 2 - z ^ 3 * (g z - deriv g 0 * z)`
obstructing isochronicity of a planar Liénard center at the origin. -/
noncomputable def sabatiniInvariant (f g : ℝ → ℝ) (z : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..z, s * f s) ^ 2 - z ^ 3 * (g z - deriv g 0 * z)

theorem sabatiniInvariant_def (f g : ℝ → ℝ) :
    sabatiniInvariant f g =
      fun z ↦ (∫ s in (0 : ℝ)..z, s * f s) ^ 2 - z ^ 3 * (g z - deriv g 0 * z) :=
  rfl

@[simp, grind =]
theorem sabatiniInvariant_apply (f g : ℝ → ℝ) (z : ℝ) :
    sabatiniInvariant f g z =
      (∫ s in (0 : ℝ)..z, s * f s) ^ 2 - z ^ 3 * (g z - deriv g 0 * z) :=
  rfl

theorem sabatiniInvariant_zero (f g : ℝ → ℝ) : sabatiniInvariant f g 0 = 0 := by
  simp [sabatiniInvariant_apply]

/-- Specialization of `sabatiniInvariant` to conservative systems `f = 0`. -/
theorem sabatiniInvariant_of_f_zero (g : ℝ → ℝ) (z : ℝ) :
    sabatiniInvariant (fun _ ↦ 0) g z = -z ^ 3 * (g z - deriv g 0 * z) := by
  simp [sabatiniInvariant_apply]

/-! ### Section 3: Polar-coordinate isochronicity on the cubic zero-invariant locus -/

/-- Explicit polar-coordinate isochronicity for linear-damping cubic-restoring Liénard systems
`x' = y`, `y' = -(ω ^ 2 * x + (α ^ 2 / 9) * x ^ 3) - (α * x) * y` (`ω > 0`, `α : ℝ`), where
Sabatini's integral invariant vanishes identically: every trajectory in the open neighborhood
`|α / 3| * √(x₀² + ((y₀ + (α / 3) x₀²) / ω)²) < ω / 3` is `(2 * π / ω)`-periodic. -/
theorem isLienardIsochronousCenter_linearDamping_cubicRestoring {ω : ℝ} (hω : 0 < ω) (α : ℝ) :
    IsLienardIsochronousCenter (fun z ↦ α * z) (fun z ↦ ω ^ 2 * z + (α ^ 2 / 9) * z ^ 3)
      (2 * Real.pi / ω) := by
  let β : ℝ := α / 3
  let U : Set (ℝ × ℝ) :=
    { p : ℝ × ℝ | |β| * Real.sqrt (p.1 ^ 2 + ((p.2 + β * p.1 ^ 2) / ω) ^ 2) < ω / 3 }
  refine ⟨by positivity, U, isOpen_lt (by fun_prop) continuous_const, ?_, fun p hp ↦ ?_⟩
  · change |β| * Real.sqrt (0 ^ 2 + ((0 + β * 0 ^ 2) / ω) ^ 2) < ω / 3
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      zero_div, Real.sqrt_zero]
    positivity
  · by_cases hp0 : p = (0, 0)
    · subst hp0
      refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun t ↦ ⟨?_, ?_⟩, rfl, rfl,
        fun _ ↦ rfl, fun _ ↦ rfl, fun h ↦ absurd rfl h⟩
      · simpa using hasDerivAt_const t (0 : ℝ)
      · simpa using hasDerivAt_const t (0 : ℝ)
    · let Y₀ : ℝ := p.2 + β * p.1 ^ 2
      let c₀ : ℂ := ⟨p.1, -Y₀ / ω⟩
      let r₀ : ℝ := ‖c₀‖
      have hc₀_ne : c₀ ≠ 0 := by
        intro h0
        have hre : p.1 = 0 := congrArg Complex.re h0
        have him : -Y₀ / ω = 0 := congrArg Complex.im h0
        have hY0 : Y₀ = 0 := by
          have := (div_eq_zero_iff.mp him).resolve_right hω.ne'
          linarith
        have hp2 : p.2 = 0 := by dsimp only [Y₀] at hY0; rw [hre] at hY0; linarith
        exact hp0 (Prod.ext hre hp2)
      have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr hc₀_ne
      have hr₀_eq : r₀ = Real.sqrt (p.1 ^ 2 + (Y₀ / ω) ^ 2) := by
        dsimp only [r₀]
        rw [Complex.norm_def, Complex.normSq_apply]
        congr 1
        dsimp only [c₀]
        ring
      let θ₀ : ℝ := Complex.arg c₀
      have hθ₀_cos : r₀ * Real.cos θ₀ = p.1 := by
        have hc := Complex.cos_arg hc₀_ne
        change Real.cos θ₀ = p.1 / r₀ at hc
        rw [hc]
        exact mul_div_cancel₀ _ hr₀_pos.ne'
      have hθ₀_sin : -ω * r₀ * Real.sin θ₀ = Y₀ := by
        have hs := Complex.sin_arg c₀
        change Real.sin θ₀ = (-Y₀ / ω) / r₀ at hs
        rw [hs]
        field_simp [hr₀_pos.ne', hω.ne']
      have hβr₀_lt : |β| * r₀ < ω / 3 := by
        simpa [U, Y₀, hr₀_eq] using hp
      let D : ℝ → ℝ := fun t ↦ 1 + (β / ω) * r₀ * (Real.sin (ω * t + θ₀) - Real.sin θ₀)
      have hD_pos : ∀ t : ℝ, 0 < D t := fun t ↦ by
        dsimp only [D]
        have hsin_bd : |Real.sin (ω * t + θ₀) - Real.sin θ₀| ≤ 2 :=
          (abs_sub _ _).trans (by
            have h1 := Real.abs_sin_le_one (ω * t + θ₀)
            have h2 := Real.abs_sin_le_one θ₀
            linarith)
        have hterm : |(β / ω) * r₀ * (Real.sin (ω * t + θ₀) - Real.sin θ₀)| ≤ 2 / 3 := by
          rw [abs_mul, abs_mul, abs_div, abs_of_pos hω, abs_of_pos hr₀_pos]
          calc |β| / ω * r₀ * |Real.sin (ω * t + θ₀) - Real.sin θ₀|
              ≤ (|β| * r₀ / ω) * 2 := by
                rw [div_mul_eq_mul_div]
                exact mul_le_mul_of_nonneg_left hsin_bd (by positivity)
            _ ≤ ((ω / 3) / ω) * 2 := by
                gcongr
            _ = 2 / 3 := by field_simp [hω.ne']
        linarith [(abs_le.mp hterm).1]
      let r : ℝ → ℝ := fun t ↦ r₀ / D t
      let x : ℝ → ℝ := fun t ↦ r t * Real.cos (ω * t + θ₀)
      let Y : ℝ → ℝ := fun t ↦ -ω * r t * Real.sin (ω * t + θ₀)
      let y : ℝ → ℝ := fun t ↦ Y t - β * x t ^ 2
      have hD_deriv : ∀ t : ℝ, HasDerivAt D (β * r₀ * Real.cos (ω * t + θ₀)) t := fun t ↦ by
        have hlin : HasDerivAt (fun s ↦ ω * s + θ₀) ω t := by
          simpa using ((hasDerivAt_id t).const_mul ω).add_const θ₀
        have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s + θ₀)) (Real.cos (ω * t + θ₀) * ω) t := by
          simpa [Function.comp_def] using (Real.hasDerivAt_sin (ω * t + θ₀)).comp t hlin
        refine (((hsin.sub_const (Real.sin θ₀)).const_mul ((β / ω) * r₀)).const_add 1).congr_deriv
          (by field_simp [hω.ne'])
      have hr_deriv : ∀ t : ℝ, HasDerivAt r (-β * x t * r t) t := fun t ↦ by
        have hd := ((hasDerivAt_const t r₀).div (hD_deriv t) (hD_pos t).ne')
        refine hd.congr_deriv ?_
        dsimp only [r, x]
        field_simp [(hD_pos t).ne']
        ring
      have hx_deriv : ∀ t : ℝ, HasDerivAt x (y t) t := fun t ↦ by
        have hlin : HasDerivAt (fun s ↦ ω * s + θ₀) ω t := by
          simpa using ((hasDerivAt_id t).const_mul ω).add_const θ₀
        have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s + θ₀)) (-Real.sin (ω * t + θ₀) * ω) t := by
          simpa [Function.comp_def] using (Real.hasDerivAt_cos (ω * t + θ₀)).comp t hlin
        refine ((hr_deriv t).mul hcos).congr_deriv ?_
        dsimp only [x, y, Y]
        ring
      have hY_deriv : ∀ t : ℝ, HasDerivAt Y (-β * x t * Y t - ω ^ 2 * x t) t := fun t ↦ by
        have hlin : HasDerivAt (fun s ↦ ω * s + θ₀) ω t := by
          simpa using ((hasDerivAt_id t).const_mul ω).add_const θ₀
        have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s + θ₀)) (Real.cos (ω * t + θ₀) * ω) t := by
          simpa [Function.comp_def] using (Real.hasDerivAt_sin (ω * t + θ₀)).comp t hlin
        refine (((hr_deriv t).const_mul (-ω)).mul hsin).congr_deriv ?_
        dsimp only [x, Y]
        ring
      have hy_deriv : ∀ t : ℝ,
          HasDerivAt y (-(ω ^ 2 * x t + (α ^ 2 / 9) * x t ^ 3) - (α * x t) * y t) t := fun t ↦ by
        refine ((hY_deriv t).sub (((hx_deriv t).fun_pow 2).const_mul β)).congr_deriv ?_
        dsimp only [y, β]
        ring
      have hD_per : ∀ t : ℝ, D (t + 2 * Real.pi / ω) = D t := fun t ↦ by
        dsimp only [D]
        have harg : ω * (t + 2 * Real.pi / ω) + θ₀ = (ω * t + θ₀) + 2 * Real.pi := by
          field_simp [hω.ne']
          ring
        rw [harg, Real.sin_add_two_pi]
      have hx_per : Function.Periodic x (2 * Real.pi / ω) := fun t ↦ by
        dsimp only [x, r]
        have harg : ω * (t + 2 * Real.pi / ω) + θ₀ = (ω * t + θ₀) + 2 * Real.pi := by
          field_simp [hω.ne']
          ring
        rw [hD_per t, harg, Real.cos_add_two_pi]
      have hy_per : Function.Periodic y (2 * Real.pi / ω) := fun t ↦ by
        dsimp only [y, Y, r]
        have harg : ω * (t + 2 * Real.pi / ω) + θ₀ = (ω * t + θ₀) + 2 * Real.pi := by
          field_simp [hω.ne']
          ring
        rw [hD_per t, harg, Real.sin_add_two_pi, hx_per t]
      have hD0 : D 0 = 1 := by simp [D]
      have hx0 : x 0 = p.1 := by
        dsimp only [x, r]; rw [hD0, div_one]; simp only [mul_zero, zero_add]; exact hθ₀_cos
      have hy0 : y 0 = p.2 := by
        have hY_0 : Y 0 = Y₀ := by
          dsimp only [Y, r]; rw [hD0, div_one]; simp only [mul_zero, zero_add]; exact hθ₀_sin
        dsimp only [y]
        rw [hY_0, hx0]
        dsimp only [Y₀]
        ring
      refine ⟨x, y, fun t ↦ ⟨hx_deriv t, hy_deriv t⟩, hx0, hy0, hx_per, hy_per, fun _ hall ↦ ?_⟩
      obtain ⟨hx_half, hy_half⟩ := hall (Real.pi / ω)
      have harg_half : ω * (Real.pi / ω) + θ₀ = θ₀ + Real.pi := by
        rw [mul_div_cancel₀ _ hω.ne', add_comm]
      have hr_half_pos : 0 < r (Real.pi / ω) := div_pos hr₀_pos (hD_pos _)
      have hcos_eq : (r (Real.pi / ω) + r₀) * Real.cos θ₀ = 0 := by
        have h1 : x (Real.pi / ω) = -r (Real.pi / ω) * Real.cos θ₀ := by
          dsimp only [x]; rw [harg_half, Real.cos_add_pi]; ring
        linarith [hx_half, hθ₀_cos]
      have hsin_eq : (r (Real.pi / ω) + r₀) * Real.sin θ₀ = 0 := by
        have hY_half : Y (Real.pi / ω) = Y₀ := by
          dsimp only [y] at hy_half; rw [hx_half] at hy_half; dsimp only [Y₀]; linarith
        have h2 : Y (Real.pi / ω) = ω * r (Real.pi / ω) * Real.sin θ₀ := by
          dsimp only [Y]; rw [harg_half, Real.sin_add_pi]; ring
        have h3 : ω * ((r (Real.pi / ω) + r₀) * Real.sin θ₀) = 0 := by
          linarith [hY_half, h2, hθ₀_sin]
        exact (mul_eq_zero.mp h3).resolve_left hω.ne'
      have hsum_ne : r (Real.pi / ω) + r₀ ≠ 0 := by linarith
      have hc0 : Real.cos θ₀ = 0 := (mul_eq_zero.mp hcos_eq).resolve_left hsum_ne
      have hs0 : Real.sin θ₀ = 0 := (mul_eq_zero.mp hsin_eq).resolve_left hsum_ne
      have h1 := Real.cos_sq_add_sin_sq θ₀
      rw [hc0, hs0] at h1
      norm_num at h1

/-! ### Section 4: Base case and hypothesis-sharpness witnesses -/

/-- Base-case witness (`α = 0`, `ω = 1`): the linear harmonic oscillator `x' = y`, `y' = -x` has an
isochronous center of period `2 * π` at the origin with identically vanishing Sabatini invariant. -/
theorem isLienardIsochronousCenter_harmonic_witness :
    IsLienardIsochronousCenter (fun _ ↦ 0) (fun z ↦ z) (2 * Real.pi) ∧
      ∀ z : ℝ, sabatiniInvariant (fun _ ↦ 0) (fun z ↦ z) z = 0 := by
  refine ⟨?_, fun z ↦ ?_⟩
  · simpa using isLienardIsochronousCenter_linearDamping_cubicRestoring zero_lt_one 0
  · rw [sabatiniInvariant_of_f_zero]
    have hd : deriv (fun u : ℝ ↦ u) 0 = 1 := (hasDerivAt_id (0 : ℝ)).deriv
    rw [hd]
    ring

/-- Sharpness witness for oddness of `f`: for the constant-damping oscillator `f(z) = 1`,
`g(z) = z`, Sabatini's invariant equals `z ^ 4 / 4 > 0` for every `z ≠ 0`. -/
theorem sabatiniInvariant_nonOdd_focus_witness {z : ℝ} (hz : z ≠ 0) :
    0 < sabatiniInvariant (fun _ ↦ 1) (fun u ↦ u) z := by
  rw [sabatiniInvariant_apply]
  have hd : deriv (fun u : ℝ ↦ u) 0 = 1 := (hasDerivAt_id (0 : ℝ)).deriv
  have hint : ∫ s in (0 : ℝ)..z, s * (1 : ℝ) = z ^ 2 / 2 := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ s ^ 2 / 2) (f' := fun s : ℝ ↦ s * (1 : ℝ)) (a := 0) (b := z)
      (fun s _ ↦ ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring))
      ((continuous_id.mul continuous_const).intervalIntegrable 0 z)
    rw [hsub]
    ring
  rw [hd, hint]
  have hz4 : 0 < z ^ 4 := by
    have hsq : 0 < z ^ 2 := sq_pos_of_ne_zero hz
    calc 0 < z ^ 2 * z ^ 2 := mul_pos hsq hsq
      _ = z ^ 4 := by ring
  linarith [show (z ^ 2 / 2) ^ 2 - z ^ 3 * (z - 1 * z) = z ^ 4 / 4 by ring]

end ODE
