/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nonlinear Wolff ODE for $p$-Harmonic Plane Waves

Theory for the second-order nonlinear Wolff ordinary differential equation
`w''(t) + V_p(w(t), w'(t)) * w(t) = 0` with potential
`V_p(a, b) = ((2p - 3) b^2 + (p - 1) a^2) / ((p - 1) b^2 + a^2)` for `1 < p < ∞`.
This ODE governs $p$-harmonic plane-wave solutions `h(x) = exp (-⟨ρ, x⟩) * w ⟨ρ⊥, x⟩` introduced
by Wolff and unified for all `1 < p < ∞` by Salo–Zhong.

## Main declarations

* `PaperLib.PDE.wolffPotential`, `PaperLib.PDE.wolffPotential_def`,
  `PaperLib.PDE.wolffPotential_denom_pos`, `PaperLib.PDE.wolffPotential_two`,
  `PaperLib.PDE.wolffPotential_neg_left`, `PaperLib.PDE.wolffPotential_neg_right`,
  `PaperLib.PDE.wolffPotential_mul`, `PaperLib.PDE.IsWolffSolution`,
  `PaperLib.PDE.isWolffSolution_def`, `PaperLib.PDE.isWolffSolution_iff`,
  `PaperLib.PDE.isWolffSolution_two_sin`, `PaperLib.PDE.isWolffSolution_two_cos`.
* `PaperLib.PDE.wolffPeriod`, `PaperLib.PDE.wolffPeriod_def`, `PaperLib.PDE.wolffPeriod_pos`,
  `PaperLib.PDE.wolffPeriod_two`, `PaperLib.PDE.wolffTimeMap`, `PaperLib.PDE.wolffTimeMap_def`,
  `PaperLib.PDE.wolffTimeMap_two`, `PaperLib.PDE.wolffTimeMap_zero`,
  `PaperLib.PDE.wolffTimeMap_neg`, `PaperLib.PDE.wolffTimeMap_add_pi`,
  `PaperLib.PDE.wolffTimeMap_add_two_pi`, `PaperLib.PDE.hasDerivAt_wolffTimeMap`,
  `PaperLib.PDE.strictMono_wolffTimeMap`, `PaperLib.PDE.surjective_wolffTimeMap`,
  `PaperLib.PDE.wolffTimeOrderIso`, `PaperLib.PDE.wolffTimeOrderIso_apply`,
  `PaperLib.PDE.wolffTimeOrderIso_symm_apply`, `PaperLib.PDE.wolffAngleMap`,
  `PaperLib.PDE.wolffTimeMap_wolffAngleMap`, `PaperLib.PDE.wolffAngleMap_wolffTimeMap`,
  `PaperLib.PDE.wolffAngleMap_two`, `PaperLib.PDE.wolffAngleMap_zero`,
  `PaperLib.PDE.wolffAngleMap_neg`, `PaperLib.PDE.wolffAngleMap_add_half_period`,
  `PaperLib.PDE.wolffAngleMap_add_period`, `PaperLib.PDE.hasDerivAt_wolffAngleMap`,
  `PaperLib.PDE.contDiff_wolffAngleMap`.
* `PaperLib.PDE.wolffInitAngle`, `PaperLib.PDE.wolffInitAngle_def`, `PaperLib.PDE.wolffInitAmp`,
  `PaperLib.PDE.wolffInitAmp_def`, `PaperLib.PDE.wolffSolution`, `PaperLib.PDE.wolffSolution_def`,
  `PaperLib.PDE.contDiff_wolffSolution`, `PaperLib.PDE.hasDerivAt_wolffSolution`,
  `PaperLib.PDE.isWolffSolution_wolffSolution`, `PaperLib.PDE.wolffSolution_zero`,
  `PaperLib.PDE.deriv_wolffSolution_zero`, `PaperLib.PDE.wolffSolution_add_half_period`,
  `PaperLib.PDE.periodic_wolffSolution`, `PaperLib.PDE.integral_wolffSolution_eq_zero`,
  `PaperLib.PDE.wolffSolution_phase_bounds`, `PaperLib.PDE.wolffSolution_two`,
  `PaperLib.PDE.eq_wolffSolution_of_isWolffSolution`, `PaperLib.PDE.existsUnique_wolffSolution`,
  `PaperLib.PDE.exists_wolffSolution`.
* `PaperLib.PDE.isWolffSolution_witness_two`, `PaperLib.PDE.isWolffSolution_witness_three`,
  `PaperLib.PDE.not_isWolffSolution_zero`.
-/

public section

open scoped ContDiff

namespace PaperLib.PDE

noncomputable section

/-! ### 1. Wolff Potential and Solution Predicate -/

/-- The nonlinear potential `V_p(a, b) = ((2p - 3) b^2 + (p - 1) a^2) / ((p - 1) b^2 + a^2)`
appearing in the Wolff ordinary differential equation `w'' + V_p(w, w') w = 0`. -/
def wolffPotential (p a b : ℝ) : ℝ :=
  ((2 * p - 3) * b ^ 2 + (p - 1) * a ^ 2) / ((p - 1) * b ^ 2 + a ^ 2)

/-- Explicit defining formula for `PaperLib.PDE.wolffPotential`. -/
theorem wolffPotential_def (p a b : ℝ) :
    wolffPotential p a b =
      ((2 * p - 3) * b ^ 2 + (p - 1) * a ^ 2) / ((p - 1) * b ^ 2 + a ^ 2) := by
  rfl

/-- For `1 < p` and `(a, b) ≠ (0, 0)`, the denominator `(p - 1) b^2 + a^2` of
`PaperLib.PDE.wolffPotential` is strictly positive. -/
theorem wolffPotential_denom_pos {p a b : ℝ} (hp : 1 < p) (hab : (a, b) ≠ (0, 0)) :
    0 < (p - 1) * b ^ 2 + a ^ 2 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have ha : 0 ≤ a ^ 2 := sq_nonneg a
  have hb : 0 ≤ (p - 1) * b ^ 2 := mul_nonneg hp1.le (sq_nonneg b)
  rcases ne_or_eq a 0 with ha0 | rfl
  · exact add_pos_of_nonneg_of_pos hb (sq_pos_of_ne_zero ha0)
  · have hb0 : b ≠ 0 := fun hb0 ↦ hab (Prod.ext rfl hb0)
    exact add_pos_of_pos_of_nonneg (mul_pos hp1 (sq_pos_of_ne_zero hb0)) ha

/-- At `p = 2`, the Wolff potential reduces identically to `1` away from `(0, 0)`. -/
@[simp]
theorem wolffPotential_two {a b : ℝ} (hab : (a, b) ≠ (0, 0)) :
    wolffPotential 2 a b = 1 := by
  have hden : (2 - 1 : ℝ) * b ^ 2 + a ^ 2 ≠ 0 :=
    (wolffPotential_denom_pos (by norm_num) hab).ne'
  rw [wolffPotential_def, div_eq_one_iff_eq hden]
  ring

/-- The Wolff potential is even in its first phase-space coordinate `a`. -/
@[simp]
theorem wolffPotential_neg_left (p a b : ℝ) :
    wolffPotential p (-a) b = wolffPotential p a b := by
  simp [wolffPotential_def]

/-- The Wolff potential is even in its second phase-space coordinate `b`. -/
@[simp]
theorem wolffPotential_neg_right (p a b : ℝ) :
    wolffPotential p a (-b) = wolffPotential p a b := by
  simp [wolffPotential_def]

/-- The Wolff potential is homogeneous of degree `0` in `(a, b)` for nonzero scalings `c ≠ 0`. -/
theorem wolffPotential_mul (p : ℝ) {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    wolffPotential p (c * a) (c * b) = wolffPotential p a b := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  rw [wolffPotential_def, wolffPotential_def]
  have hnum : (2 * p - 3) * (c * b) ^ 2 + (p - 1) * (c * a) ^ 2 =
      c ^ 2 * ((2 * p - 3) * b ^ 2 + (p - 1) * a ^ 2) := by ring
  have hden : (p - 1) * (c * b) ^ 2 + (c * a) ^ 2 =
      c ^ 2 * ((p - 1) * b ^ 2 + a ^ 2) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hc2]

/-- A real function `w : ℝ → ℝ` is a global Wolff solution for exponent `p` if it is twice
differentiable everywhere, satisfies `w''(t) = -wolffPotential p (w t) (deriv w t) * w t`, and
never vanishes simultaneously with its derivative. -/
def IsWolffSolution (p : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt w (deriv w t) t ∧
    HasDerivAt (deriv w) (-wolffPotential p (w t) (deriv w t) * w t) t ∧
    (w t, deriv w t) ≠ (0, 0)

/-- Explicit defining formula for `PaperLib.PDE.IsWolffSolution`. -/
theorem isWolffSolution_def (p : ℝ) (w : ℝ → ℝ) :
    IsWolffSolution p w =
      (∀ t, HasDerivAt w (deriv w t) t ∧
        HasDerivAt (deriv w) (-wolffPotential p (w t) (deriv w t) * w t) t ∧
        (w t, deriv w t) ≠ (0, 0)) := by
  rfl

/-- Pointwise characterization of `PaperLib.PDE.IsWolffSolution`. -/
@[grind =]
theorem isWolffSolution_iff (p : ℝ) (w : ℝ → ℝ) :
    IsWolffSolution p w ↔
      ∀ t, HasDerivAt w (deriv w t) t ∧
        HasDerivAt (deriv w) (-wolffPotential p (w t) (deriv w t) * w t) t ∧
        (w t, deriv w t) ≠ (0, 0) := by
  rfl

private lemma cos_sin_ne_zero (φ : ℝ) : (Real.cos φ, Real.sin φ) ≠ (0, 0) := by
  intro h
  have h0 := Real.sin_sq_add_cos_sq φ
  rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] at h0
  norm_num at h0

/-- `Real.sin` is a Wolff solution for `p = 2`. -/
theorem isWolffSolution_two_sin : IsWolffSolution 2 Real.sin := by
  intro t
  have h1 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
  have hderiv : deriv Real.sin = Real.cos := funext fun s ↦ (Real.hasDerivAt_sin s).deriv
  have hne : (Real.sin t, Real.cos t) ≠ (0, 0) := by
    intro h
    exact cos_sin_ne_zero t (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hderiv] using h1
  · rw [hderiv, wolffPotential_two hne]
    simpa only [neg_mul, one_mul] using Real.hasDerivAt_cos t
  · simpa only [hderiv] using hne

/-- `Real.cos` is a Wolff solution for `p = 2`. -/
theorem isWolffSolution_two_cos : IsWolffSolution 2 Real.cos := by
  intro t
  have h1 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
  have hderiv : deriv Real.cos = -Real.sin :=
    funext fun s ↦ (Real.hasDerivAt_cos s).deriv
  have hne : (Real.cos t, (-Real.sin) t) ≠ (0, 0) := by
    intro h
    exact cos_sin_ne_zero t (Prod.ext (Prod.mk.inj h).1 (neg_eq_zero.mp (Prod.mk.inj h).2))
  refine ⟨?_, ?_, ?_⟩
  · rw [hderiv]
    exact h1
  · rw [hderiv, wolffPotential_two hne]
    simpa only [neg_mul, one_mul] using (Real.hasDerivAt_sin t).neg
  · simpa only [hderiv] using hne

/-! ### 2. Exact Phase-Time Parametrization and Smooth Inverse -/

/-- The fundamental period `λ_p = π p / (p - 1)` of Wolff solutions for exponent `p > 1`. -/
def wolffPeriod (p : ℝ) : ℝ :=
  Real.pi * p / (p - 1)

/-- Explicit defining formula for `PaperLib.PDE.wolffPeriod`. -/
theorem wolffPeriod_def (p : ℝ) : wolffPeriod p = Real.pi * p / (p - 1) := by
  rfl

/-- For `1 < p`, the Wolff period `PaperLib.PDE.wolffPeriod p` is strictly positive. -/
theorem wolffPeriod_pos {p : ℝ} (hp : 1 < p) : 0 < wolffPeriod p := by
  rw [wolffPeriod_def]
  exact div_pos (mul_pos Real.pi_pos (by linarith)) (sub_pos.mpr hp)

/-- At `p = 2`, the Wolff period equals `2 * π`. -/
@[simp]
theorem wolffPeriod_two : wolffPeriod 2 = 2 * Real.pi := by
  rw [wolffPeriod_def]
  ring

/-- The strictly increasing phase-time map
`T_p(φ) = (p / (2 (p - 1))) φ - ((p - 2) / (4 (p - 1))) sin (2 φ)`
whose inverse yields the phase angle of Wolff solutions. -/
def wolffTimeMap (p φ : ℝ) : ℝ :=
  p / (2 * (p - 1)) * φ - (p - 2) / (4 * (p - 1)) * Real.sin (2 * φ)

/-- Explicit defining formula for `PaperLib.PDE.wolffTimeMap`. -/
theorem wolffTimeMap_def (p φ : ℝ) :
    wolffTimeMap p φ = p / (2 * (p - 1)) * φ - (p - 2) / (4 * (p - 1)) * Real.sin (2 * φ) := by
  rfl

/-- At `p = 2`, `PaperLib.PDE.wolffTimeMap 2` is the identity map. -/
@[simp]
theorem wolffTimeMap_two (φ : ℝ) : wolffTimeMap 2 φ = φ := by
  rw [wolffTimeMap_def]
  ring

/-- `PaperLib.PDE.wolffTimeMap p` maps `0` to `0`. -/
@[simp]
theorem wolffTimeMap_zero (p : ℝ) : wolffTimeMap p 0 = 0 := by
  simp [wolffTimeMap_def]

/-- `PaperLib.PDE.wolffTimeMap p` is odd in the phase variable `φ`. -/
@[simp]
theorem wolffTimeMap_neg (p φ : ℝ) : wolffTimeMap p (-φ) = -wolffTimeMap p φ := by
  rw [wolffTimeMap_def, wolffTimeMap_def, show 2 * -φ = -(2 * φ) by ring, Real.sin_neg]
  ring

/-- Advancing the phase angle by `π` advances `PaperLib.PDE.wolffTimeMap p` by half a period. -/
theorem wolffTimeMap_add_pi (p φ : ℝ) :
    wolffTimeMap p (φ + Real.pi) = wolffTimeMap p φ + wolffPeriod p / 2 := by
  rw [wolffTimeMap_def, wolffTimeMap_def, wolffPeriod_def]
  have hsin : Real.sin (2 * (φ + Real.pi)) = Real.sin (2 * φ) := by
    rw [show 2 * (φ + Real.pi) = 2 * φ + 2 * Real.pi by ring, Real.sin_add_two_pi]
  rw [hsin]
  have hpi : p / (2 * (p - 1)) * Real.pi = Real.pi * p / (p - 1) / 2 := by
    rw [div_div, mul_comm (p - 1) 2]
    ring
  calc
    p / (2 * (p - 1)) * (φ + Real.pi) - (p - 2) / (4 * (p - 1)) * Real.sin (2 * φ)
      = p / (2 * (p - 1)) * φ - (p - 2) / (4 * (p - 1)) * Real.sin (2 * φ) +
          p / (2 * (p - 1)) * Real.pi := by ring
    _ = p / (2 * (p - 1)) * φ - (p - 2) / (4 * (p - 1)) * Real.sin (2 * φ) +
          Real.pi * p / (p - 1) / 2 := by rw [hpi]

/-- Advancing the phase angle by `2 * π` advances `PaperLib.PDE.wolffTimeMap p` by one full
period. -/
theorem wolffTimeMap_add_two_pi (p φ : ℝ) :
    wolffTimeMap p (φ + 2 * Real.pi) = wolffTimeMap p φ + wolffPeriod p := by
  rw [show φ + 2 * Real.pi = (φ + Real.pi) + Real.pi by ring,
    wolffTimeMap_add_pi, wolffTimeMap_add_pi]
  ring

/-- The derivative of `PaperLib.PDE.wolffTimeMap p` is
`((p - 1) sin^2 φ + cos^2 φ) / (p - 1)`. -/
theorem hasDerivAt_wolffTimeMap {p : ℝ} (hp : 1 < p) (φ : ℝ) :
    HasDerivAt (wolffTimeMap p)
      (((p - 1) * Real.sin φ ^ 2 + Real.cos φ ^ 2) / (p - 1)) φ := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ p / (2 * (p - 1)) * x) (p / (2 * (p - 1)) * 1) φ :=
    (hasDerivAt_id φ).const_mul (p / (2 * (p - 1)))
  have hmul : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) * x) (2 * 1) φ := (hasDerivAt_id φ).const_mul 2
  have hcomp : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x)) (Real.cos (2 * φ) * (2 * 1)) φ :=
    (Real.hasDerivAt_sin (2 * φ)).comp φ hmul
  have h2 := hcomp.const_mul ((p - 2) / (4 * (p - 1)))
  have hsub : HasDerivAt (wolffTimeMap p)
      (p / (2 * (p - 1)) * 1 - (p - 2) / (4 * (p - 1)) * (Real.cos (2 * φ) * (2 * 1))) φ :=
    h1.sub h2
  convert hsub using 1
  have hcos : Real.cos (2 * φ) = Real.cos φ ^ 2 - Real.sin φ ^ 2 := Real.cos_two_mul' φ
  have hpyth : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  rw [hcos]
  field_simp [hp1]
  nlinarith [hpyth]

private lemma wolffTimeMap_deriv_pos {p : ℝ} (hp : 1 < p) (φ : ℝ) :
    0 < ((p - 1) * Real.sin φ ^ 2 + Real.cos φ ^ 2) / (p - 1) :=
  div_pos (wolffPotential_denom_pos hp (cos_sin_ne_zero φ)) (sub_pos.mpr hp)

/-- For `1 < p`, `PaperLib.PDE.wolffTimeMap p` is strictly increasing on `ℝ`. -/
theorem strictMono_wolffTimeMap {p : ℝ} (hp : 1 < p) : StrictMono (wolffTimeMap p) :=
  strictMono_of_deriv_pos fun φ ↦ by
    rw [(hasDerivAt_wolffTimeMap hp φ).deriv]
    exact wolffTimeMap_deriv_pos hp φ

/-- For `1 < p`, `PaperLib.PDE.wolffTimeMap p` is surjective onto `ℝ`. -/
theorem surjective_wolffTimeMap {p : ℝ} (hp : 1 < p) : Function.Surjective (wolffTimeMap p) := by
  have hcont : Continuous (wolffTimeMap p) :=
    continuous_iff_continuousAt.mpr fun φ ↦ (hasDerivAt_wolffTimeMap hp φ).continuousAt
  have hslope_pos : 0 < p / (2 * (p - 1)) := div_pos (by linarith) (by linarith)
  set c : ℝ := |(p - 2) / (4 * (p - 1))|
  set m : ℝ := p / (2 * (p - 1))
  have hbound : ∀ φ : ℝ, |wolffTimeMap p φ - m * φ| ≤ c := by
    intro φ
    rw [wolffTimeMap_def]
    have hsub : m * φ - (p - 2) / (4 * (p - 1)) * Real.sin (2 * φ) - m * φ =
        -((p - 2) / (4 * (p - 1)) * Real.sin (2 * φ)) := by ring
    rw [hsub, abs_neg, abs_mul]
    calc
      c * |Real.sin (2 * φ)| ≤ c * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ = c := mul_one c
  intro t
  set φ₁ : ℝ := (-|t| - c - 1) / m
  set φ₂ : ℝ := (|t| + c + 1) / m
  have hle₁ : wolffTimeMap p φ₁ ≤ t := by
    have h1 := (abs_sub_le_iff.mp (hbound φ₁)).1
    have hmul : m * φ₁ = -|t| - c - 1 := by
      dsimp [φ₁]
      field_simp [hslope_pos.ne']
    linarith [neg_abs_le t]
  have hle₂ : t ≤ wolffTimeMap p φ₂ := by
    have h2 := (abs_sub_le_iff.mp (hbound φ₂)).2
    have hmul : m * φ₂ = |t| + c + 1 := by
      dsimp [φ₂]
      field_simp [hslope_pos.ne']
    linarith [le_abs_self t]
  exact intermediate_value_univ φ₁ φ₂ hcont ⟨hle₁, hle₂⟩

/-- Order isomorphism `ℝ ≃o ℝ` realized by `PaperLib.PDE.wolffTimeMap p` for `1 < p`. -/
def wolffTimeOrderIso {p : ℝ} (hp : 1 < p) : ℝ ≃o ℝ :=
  (strictMono_wolffTimeMap hp).orderIsoOfSurjective (wolffTimeMap p) (surjective_wolffTimeMap hp)

/-- Forward evaluation of `PaperLib.PDE.wolffTimeOrderIso`. -/
@[simp]
theorem wolffTimeOrderIso_apply {p : ℝ} (hp : 1 < p) (φ : ℝ) :
    wolffTimeOrderIso hp φ = wolffTimeMap p φ := by
  rfl

/-- The smooth inverse `φ(t)` of `PaperLib.PDE.wolffTimeMap p`, defined via the order isomorphism
for `1 < p` and equal to `0` outside that range. -/
def wolffAngleMap (p t : ℝ) : ℝ :=
  if hp : 1 < p then (wolffTimeOrderIso hp).symm t else 0

/-- Inverse evaluation of `PaperLib.PDE.wolffTimeOrderIso`. -/
@[simp]
theorem wolffTimeOrderIso_symm_apply {p : ℝ} (hp : 1 < p) (t : ℝ) :
    (wolffTimeOrderIso hp).symm t = wolffAngleMap p t := by
  simp [wolffAngleMap, hp]

/-- Right inverse identity `wolffTimeMap p (wolffAngleMap p t) = t` for `1 < p`. -/
@[simp]
theorem wolffTimeMap_wolffAngleMap {p : ℝ} (hp : 1 < p) (t : ℝ) :
    wolffTimeMap p (wolffAngleMap p t) = t := by
  simp only [wolffAngleMap, dite_eq_left, hp]
  exact (wolffTimeOrderIso hp).apply_symm_apply t

/-- Left inverse identity `wolffAngleMap p (wolffTimeMap p φ) = φ` for `1 < p`. -/
@[simp]
theorem wolffAngleMap_wolffTimeMap {p : ℝ} (hp : 1 < p) (φ : ℝ) :
    wolffAngleMap p (wolffTimeMap p φ) = φ := by
  simp only [wolffAngleMap, dite_eq_left, hp]
  exact (wolffTimeOrderIso hp).symm_apply_apply φ

/-- At `p = 2`, `PaperLib.PDE.wolffAngleMap 2` is the identity map. -/
@[simp]
theorem wolffAngleMap_two (t : ℝ) : wolffAngleMap 2 t = t := by
  have hp : (1 : ℝ) < 2 := by norm_num
  have h := wolffAngleMap_wolffTimeMap hp t
  simpa only [wolffTimeMap_two] using h

/-- `PaperLib.PDE.wolffAngleMap p` maps `0` to `0` for `1 < p`. -/
@[simp]
theorem wolffAngleMap_zero {p : ℝ} (hp : 1 < p) : wolffAngleMap p 0 = 0 := by
  have h := wolffAngleMap_wolffTimeMap hp 0
  simpa only [wolffTimeMap_zero] using h

/-- `PaperLib.PDE.wolffAngleMap p` is odd for `1 < p`. -/
@[simp]
theorem wolffAngleMap_neg {p : ℝ} (hp : 1 < p) (t : ℝ) :
    wolffAngleMap p (-t) = -wolffAngleMap p t := by
  apply (strictMono_wolffTimeMap hp).injective
  rw [wolffTimeMap_wolffAngleMap hp, wolffTimeMap_neg, wolffTimeMap_wolffAngleMap hp]

/-- Advancing time by half a period advances `PaperLib.PDE.wolffAngleMap p` by `π`. -/
theorem wolffAngleMap_add_half_period {p : ℝ} (hp : 1 < p) (t : ℝ) :
    wolffAngleMap p (t + wolffPeriod p / 2) = wolffAngleMap p t + Real.pi := by
  apply (strictMono_wolffTimeMap hp).injective
  rw [wolffTimeMap_wolffAngleMap hp, wolffTimeMap_add_pi, wolffTimeMap_wolffAngleMap hp]

/-- Advancing time by one full period advances `PaperLib.PDE.wolffAngleMap p` by `2 * π`. -/
theorem wolffAngleMap_add_period {p : ℝ} (hp : 1 < p) (t : ℝ) :
    wolffAngleMap p (t + wolffPeriod p) = wolffAngleMap p t + 2 * Real.pi := by
  apply (strictMono_wolffTimeMap hp).injective
  rw [wolffTimeMap_wolffAngleMap hp, wolffTimeMap_add_two_pi, wolffTimeMap_wolffAngleMap hp]

private lemma continuous_wolffAngleMap {p : ℝ} (hp : 1 < p) :
    Continuous (wolffAngleMap p) := by
  have hfun : wolffAngleMap p = (wolffTimeOrderIso hp).symm :=
    funext fun t ↦ (wolffTimeOrderIso_symm_apply hp t).symm
  rw [hfun]
  exact (wolffTimeOrderIso hp).symm.continuous

/-- The exact derivative of `PaperLib.PDE.wolffAngleMap p` for `1 < p`. -/
theorem hasDerivAt_wolffAngleMap {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (wolffAngleMap p)
      ((p - 1) / ((p - 1) * Real.sin (wolffAngleMap p t) ^ 2 +
        Real.cos (wolffAngleMap p t) ^ 2)) t := by
  have hcont : ContinuousAt (wolffAngleMap p) t := (continuous_wolffAngleMap hp).continuousAt
  have hf := hasDerivAt_wolffTimeMap hp (wolffAngleMap p t)
  have hf' : (((p - 1) * Real.sin (wolffAngleMap p t) ^ 2 +
      Real.cos (wolffAngleMap p t) ^ 2) / (p - 1)) ≠ 0 :=
    (wolffTimeMap_deriv_pos hp (wolffAngleMap p t)).ne'
  have hfg : ∀ᶠ s in nhds t, wolffTimeMap p (wolffAngleMap p s) = s :=
    Filter.Eventually.of_forall (wolffTimeMap_wolffAngleMap hp)
  have hinv := hf.of_local_left_inverse hcont hf' hfg
  simpa only [inv_div] using hinv

private lemma contDiff_wolffAngleMap_nat {p : ℝ} (hp : 1 < p) :
    ∀ n : ℕ, ContDiff ℝ n (wolffAngleMap p)
  | 0 => contDiff_zero.mpr (continuous_wolffAngleMap hp)
  | n + 1 => by
    have ih : ContDiff ℝ n (wolffAngleMap p) := contDiff_wolffAngleMap_nat hp n
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_wolffAngleMap hp t).differentiableAt, ?_, ?_⟩
    · intro h
      exact absurd h (by simp)
    · have hderiv : deriv (wolffAngleMap p) = fun t ↦
          (p - 1) / ((p - 1) * Real.sin (wolffAngleMap p t) ^ 2 +
            Real.cos (wolffAngleMap p t) ^ 2) :=
        funext fun t ↦ (hasDerivAt_wolffAngleMap hp t).deriv
      rw [hderiv]
      have hsin : ContDiff ℝ n (fun t ↦ Real.sin (wolffAngleMap p t)) :=
        (Real.contDiff_sin.of_le le_top).comp ih
      have hcos : ContDiff ℝ n (fun t ↦ Real.cos (wolffAngleMap p t)) :=
        (Real.contDiff_cos.of_le le_top).comp ih
      have hden : ContDiff ℝ n (fun t ↦
          (p - 1) * Real.sin (wolffAngleMap p t) ^ 2 + Real.cos (wolffAngleMap p t) ^ 2) :=
        (contDiff_const.mul (hsin.pow 2)).add (hcos.pow 2)
      refine contDiff_const.div hden fun t ↦ ?_
      exact (wolffPotential_denom_pos hp (cos_sin_ne_zero (wolffAngleMap p t))).ne'

/-- For `1 < p`, `PaperLib.PDE.wolffAngleMap p` is `C^∞`-smooth on `ℝ`. -/
theorem contDiff_wolffAngleMap {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ ∞ (wolffAngleMap p) :=
  contDiff_infty.mpr (contDiff_wolffAngleMap_nat hp)

/-! ### 3. Explicit Wolff Solutions and Global Qualitative Properties -/

/-- The initial phase angle `θ₀ ∈ (-π, π]` associated with initial data `(a₀, b₀) ∈ ℝ²`,
computed via the complex argument of `a₀ + b₀ i`. -/
def wolffInitAngle (a₀ b₀ : ℝ) : ℝ :=
  Complex.arg ((a₀ : ℂ) + (b₀ : ℂ) * Complex.I)

/-- Explicit defining formula for `PaperLib.PDE.wolffInitAngle`. -/
theorem wolffInitAngle_def (a₀ b₀ : ℝ) :
    wolffInitAngle a₀ b₀ = Complex.arg ((a₀ : ℂ) + (b₀ : ℂ) * Complex.I) := by
  rfl

/-- The initial amplitude normalization `C = √(a₀^2 + b₀^2) * exp (-(p - 2) / (2 (p - 1)) sin^2 θ₀)`
matching initial conditions `(w(0), w'(0)) = (a₀, b₀)`. -/
def wolffInitAmp (p a₀ b₀ : ℝ) : ℝ :=
  Real.sqrt (a₀ ^ 2 + b₀ ^ 2) *
    Real.exp (-((p - 2) / (2 * (p - 1))) * Real.sin (wolffInitAngle a₀ b₀) ^ 2)

/-- Explicit defining formula for `PaperLib.PDE.wolffInitAmp`. -/
theorem wolffInitAmp_def (p a₀ b₀ : ℝ) :
    wolffInitAmp p a₀ b₀ =
      Real.sqrt (a₀ ^ 2 + b₀ ^ 2) *
        Real.exp (-((p - 2) / (2 * (p - 1))) * Real.sin (wolffInitAngle a₀ b₀) ^ 2) := by
  rfl

/-- The explicit smooth periodic Wolff solution with initial data `(w(0), w'(0)) = (a₀, b₀)`
for exponent `1 < p < ∞`, parametrized by the decreasing phase angle
`θ(t) = -wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀))`. -/
def wolffSolution (p a₀ b₀ t : ℝ) : ℝ :=
  let θ := -wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀))
  wolffInitAmp p a₀ b₀ * Real.exp ((p - 2) / (2 * (p - 1)) * Real.sin θ ^ 2) * Real.cos θ

/-- Explicit defining formula for `PaperLib.PDE.wolffSolution`. -/
theorem wolffSolution_def (p a₀ b₀ t : ℝ) :
    wolffSolution p a₀ b₀ t =
      wolffInitAmp p a₀ b₀ *
        Real.exp ((p - 2) / (2 * (p - 1)) *
          Real.sin (-wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀))) ^ 2) *
        Real.cos (-wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀))) := by
  rfl

private lemma wolffInitAngle_cos_sin {a₀ b₀ : ℝ} (hab : (a₀, b₀) ≠ (0, 0)) :
    Real.sqrt (a₀ ^ 2 + b₀ ^ 2) * Real.cos (wolffInitAngle a₀ b₀) = a₀ ∧
      Real.sqrt (a₀ ^ 2 + b₀ ^ 2) * Real.sin (wolffInitAngle a₀ b₀) = b₀ := by
  set z : ℂ := (a₀ : ℂ) + (b₀ : ℂ) * Complex.I
  have hzre : z.re = a₀ := by simp [z]
  have hzim : z.im = b₀ := by simp [z]
  have hz0 : z ≠ 0 := by
    intro h
    apply hab
    apply Prod.ext
    · rw [← hzre, h, Complex.zero_re]
    · rw [← hzim, h, Complex.zero_im]
  have hnorm : ‖z‖ = Real.sqrt (a₀ ^ 2 + b₀ ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, hzre, hzim, sq, sq]
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hcos : Real.cos (wolffInitAngle a₀ b₀) = a₀ / ‖z‖ := by
    rw [wolffInitAngle_def, Complex.cos_arg hz0, hzre]
  have hsin : Real.sin (wolffInitAngle a₀ b₀) = b₀ / ‖z‖ := by
    rw [wolffInitAngle_def, Complex.sin_arg, hzim]
  constructor
  · rw [← hnorm, hcos, mul_div_cancel₀ _ hnorm_pos.ne']
  · rw [← hnorm, hsin, mul_div_cancel₀ _ hnorm_pos.ne']

private lemma wolffInitAmp_pos {p a₀ b₀ : ℝ} (hab : (a₀, b₀) ≠ (0, 0)) :
    0 < wolffInitAmp p a₀ b₀ := by
  have hsq : 0 < a₀ ^ 2 + b₀ ^ 2 := by
    rcases ne_or_eq a₀ 0 with ha | rfl
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b₀)
    · have hb : b₀ ≠ 0 := fun hb ↦ hab (Prod.ext rfl hb)
      exact add_pos_of_nonneg_of_pos (sq_nonneg 0) (sq_pos_of_ne_zero hb)
  rw [wolffInitAmp_def]
  exact mul_pos (Real.sqrt_pos.mpr hsq) (Real.exp_pos _)

private lemma hasDerivAt_wolffPhase {p a₀ b₀ : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun s ↦ -wolffAngleMap p (s - wolffTimeMap p (wolffInitAngle a₀ b₀)))
      (-((p - 1) / ((p - 1) *
          Real.sin (-wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀))) ^ 2 +
        Real.cos (-wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀))) ^ 2))) t := by
  have hshift : HasDerivAt (fun s : ℝ ↦ s - wolffTimeMap p (wolffInitAngle a₀ b₀)) 1 t :=
    (hasDerivAt_id t).sub_const _
  have hcomp :=
    (hasDerivAt_wolffAngleMap hp (t - wolffTimeMap p (wolffInitAngle a₀ b₀))).comp t hshift
  have hneg : HasDerivAt
      (fun s ↦ -wolffAngleMap p (s - wolffTimeMap p (wolffInitAngle a₀ b₀)))
      (-((p - 1) / ((p - 1) *
          Real.sin (wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀))) ^ 2 +
        Real.cos (wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀))) ^ 2) * 1)) t :=
    hcomp.neg
  convert hneg using 1
  rw [Real.sin_neg, Real.cos_neg, neg_sq, mul_one]

/-- For `1 < p`, `PaperLib.PDE.wolffSolution p a₀ b₀` is `C^∞`-smooth on `ℝ`. -/
theorem contDiff_wolffSolution {p : ℝ} (hp : 1 < p) (a₀ b₀ : ℝ) :
    ContDiff ℝ ∞ (wolffSolution p a₀ b₀) := by
  have hθ : ContDiff ℝ ∞
      (fun s ↦ -wolffAngleMap p (s - wolffTimeMap p (wolffInitAngle a₀ b₀))) :=
    ((contDiff_wolffAngleMap hp).comp (contDiff_id.sub contDiff_const)).neg
  have hsin : ContDiff ℝ ∞ (fun s ↦
      Real.sin (-wolffAngleMap p (s - wolffTimeMap p (wolffInitAngle a₀ b₀)))) :=
    Real.contDiff_sin.comp hθ
  have hcos : ContDiff ℝ ∞ (fun s ↦
      Real.cos (-wolffAngleMap p (s - wolffTimeMap p (wolffInitAngle a₀ b₀)))) :=
    Real.contDiff_cos.comp hθ
  have hexp : ContDiff ℝ ∞ (fun s ↦
      Real.exp ((p - 2) / (2 * (p - 1)) *
        Real.sin (-wolffAngleMap p (s - wolffTimeMap p (wolffInitAngle a₀ b₀))) ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (hsin.pow 2))
  exact (contDiff_const.mul hexp).mul hcos

private lemma hasDerivAt_wolffEnvelope {p : ℝ} (hp : 1 < p) (a₀ b₀ t : ℝ) :
    HasDerivAt
      (fun s ↦ wolffInitAmp p a₀ b₀ *
        Real.exp ((p - 2) / (2 * (p - 1)) *
          Real.sin (-wolffAngleMap p (s - wolffTimeMap p (wolffInitAngle a₀ b₀))) ^ 2))
      (wolffInitAmp p a₀ b₀ *
        (Real.exp ((p - 2) / (2 * (p - 1)) *
            Real.sin (-wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀))) ^ 2) *
          ((p - 2) / (2 * (p - 1)) *
            (2 * Real.sin (-wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀))) ^
                (2 - 1) *
              (Real.cos (-wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀))) *
                (-((p - 1) / ((p - 1) *
                    Real.sin (-wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀))) ^ 2 +
                  Real.cos (-wolffAngleMap p
                    (t - wolffTimeMap p (wolffInitAngle a₀ b₀))) ^ 2))))))))
      t := by
  have hθ := hasDerivAt_wolffPhase (a₀ := a₀) (b₀ := b₀) hp t
  have hsin := hθ.sin
  have hsin2 := hsin.pow 2
  have hexp_arg := hsin2.const_mul ((p - 2) / (2 * (p - 1)))
  have hexp := hexp_arg.exp
  exact hexp.const_mul (wolffInitAmp p a₀ b₀)

/-- Exact first derivative of `PaperLib.PDE.wolffSolution p a₀ b₀` for `1 < p`. -/
theorem hasDerivAt_wolffSolution {p : ℝ} (hp : 1 < p) (a₀ b₀ t : ℝ) :
    HasDerivAt (wolffSolution p a₀ b₀)
      (wolffInitAmp p a₀ b₀ *
        Real.exp ((p - 2) / (2 * (p - 1)) *
          Real.sin (-wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀))) ^ 2) *
        Real.sin (-wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀)))) t := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  set θ : ℝ := -wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀))
  set D : ℝ := (p - 1) * Real.sin θ ^ 2 + Real.cos θ ^ 2
  have hD : D ≠ 0 := (wolffPotential_denom_pos hp (cos_sin_ne_zero θ)).ne'
  have hθ := hasDerivAt_wolffPhase (a₀ := a₀) (b₀ := b₀) hp t
  have hcos := hθ.cos
  have henv := hasDerivAt_wolffEnvelope hp a₀ b₀ t
  have hprod : HasDerivAt (wolffSolution p a₀ b₀) _ t := henv.mul hcos
  convert hprod using 1
  change wolffInitAmp p a₀ b₀ * Real.exp ((p - 2) / (2 * (p - 1)) * Real.sin θ ^ 2) * Real.sin θ =
    wolffInitAmp p a₀ b₀ * (Real.exp ((p - 2) / (2 * (p - 1)) * Real.sin θ ^ 2) *
      ((p - 2) / (2 * (p - 1)) *
        (2 * Real.sin θ ^ (2 - 1) * (Real.cos θ * -((p - 1) / D))))) * Real.cos θ +
    wolffInitAmp p a₀ b₀ * Real.exp ((p - 2) / (2 * (p - 1)) * Real.sin θ ^ 2) *
      (-Real.sin θ * -((p - 1) / D))
  have hD_def : D = (p - 1) * Real.sin θ ^ 2 + Real.cos θ ^ 2 := rfl
  have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq' θ
  simp only [Nat.reduceSub, pow_one]
  field_simp [hp1, hD]
  rw [hD_def, hcos2]
  ring

private lemma hasDerivAt_deriv_wolffSolution {p : ℝ} (hp : 1 < p) (a₀ b₀ t : ℝ) :
    HasDerivAt (deriv (wolffSolution p a₀ b₀))
      (-wolffPotential p
          (Real.cos (-wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀))))
          (Real.sin (-wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀)))) *
        wolffSolution p a₀ b₀ t) t := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  set θ : ℝ := -wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀))
  set D : ℝ := (p - 1) * Real.sin θ ^ 2 + Real.cos θ ^ 2
  have hD : D ≠ 0 := (wolffPotential_denom_pos hp (cos_sin_ne_zero θ)).ne'
  have hderiv_eq : deriv (wolffSolution p a₀ b₀) = fun s ↦
      wolffInitAmp p a₀ b₀ *
        Real.exp ((p - 2) / (2 * (p - 1)) *
          Real.sin (-wolffAngleMap p (s - wolffTimeMap p (wolffInitAngle a₀ b₀))) ^ 2) *
        Real.sin (-wolffAngleMap p (s - wolffTimeMap p (wolffInitAngle a₀ b₀))) :=
    funext fun s ↦ (hasDerivAt_wolffSolution hp a₀ b₀ s).deriv
  rw [hderiv_eq]
  have hθ := hasDerivAt_wolffPhase (a₀ := a₀) (b₀ := b₀) hp t
  have hsin := hθ.sin
  have henv := hasDerivAt_wolffEnvelope hp a₀ b₀ t
  have hprod := henv.mul hsin
  convert hprod using 1
  rw [wolffPotential_def, wolffSolution_def]
  change -(((2 * p - 3) * Real.sin θ ^ 2 + (p - 1) * Real.cos θ ^ 2) / D) *
      (wolffInitAmp p a₀ b₀ * Real.exp ((p - 2) / (2 * (p - 1)) * Real.sin θ ^ 2) * Real.cos θ) =
    wolffInitAmp p a₀ b₀ * (Real.exp ((p - 2) / (2 * (p - 1)) * Real.sin θ ^ 2) *
      ((p - 2) / (2 * (p - 1)) *
        (2 * Real.sin θ ^ (2 - 1) * (Real.cos θ * -((p - 1) / D))))) * Real.sin θ +
    wolffInitAmp p a₀ b₀ * Real.exp ((p - 2) / (2 * (p - 1)) * Real.sin θ ^ 2) *
      (Real.cos θ * -((p - 1) / D))
  have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq' θ
  simp only [Nat.reduceSub, pow_one]
  have hfac : ∀ E : ℝ,
      -(((2 * p - 3) * Real.sin θ ^ 2 + (p - 1) * Real.cos θ ^ 2) / D) * (E * Real.cos θ) =
      E * ((p - 2) / (2 * (p - 1)) * (2 * Real.sin θ * (Real.cos θ * -((p - 1) / D)))) *
        Real.sin θ +
      E * (Real.cos θ * -((p - 1) / D)) := by
    intro E
    field_simp [hp1, hD]
    rw [hcos2]
    ring
  have hpyth := hfac (wolffInitAmp p a₀ b₀ * Real.exp ((p - 2) / (2 * (p - 1)) * Real.sin θ ^ 2))
  simpa only [mul_assoc] using hpyth

/-- For `1 < p` and `(a₀, b₀) ≠ (0, 0)`, `PaperLib.PDE.wolffSolution p a₀ b₀` satisfies the global
Wolff ODE `PaperLib.PDE.IsWolffSolution p`. -/
theorem isWolffSolution_wolffSolution {p a₀ b₀ : ℝ} (hp : 1 < p) (hab : (a₀, b₀) ≠ (0, 0)) :
    IsWolffSolution p (wolffSolution p a₀ b₀) := by
  intro t
  set θ : ℝ := -wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀))
  set R : ℝ := wolffInitAmp p a₀ b₀ * Real.exp ((p - 2) / (2 * (p - 1)) * Real.sin θ ^ 2)
  have hR_pos : 0 < R := mul_pos (wolffInitAmp_pos hab) (Real.exp_pos _)
  have hw : wolffSolution p a₀ b₀ t = R * Real.cos θ := rfl
  have hdw : deriv (wolffSolution p a₀ b₀) t = R * Real.sin θ :=
    (hasDerivAt_wolffSolution hp a₀ b₀ t).deriv
  have hne : (wolffSolution p a₀ b₀ t, deriv (wolffSolution p a₀ b₀) t) ≠ (0, 0) := by
    rw [hw, hdw]
    intro h
    have hcos : Real.cos θ = 0 := (mul_eq_zero.mp (Prod.mk.inj h).1).resolve_left hR_pos.ne'
    have hsin : Real.sin θ = 0 := (mul_eq_zero.mp (Prod.mk.inj h).2).resolve_left hR_pos.ne'
    exact cos_sin_ne_zero θ (Prod.ext hcos hsin)
  refine ⟨?_, ?_, hne⟩
  · rw [hdw]
    exact hasDerivAt_wolffSolution hp a₀ b₀ t
  · have hpot : wolffPotential p (wolffSolution p a₀ b₀ t) (deriv (wolffSolution p a₀ b₀) t) =
        wolffPotential p (Real.cos θ) (Real.sin θ) := by
      rw [hw, hdw, wolffPotential_mul p hR_pos.ne']
    rw [hpot]
    exact hasDerivAt_deriv_wolffSolution hp a₀ b₀ t

/-- Initial value `wolffSolution p a₀ b₀ 0 = a₀` for `1 < p` and `(a₀, b₀) ≠ (0, 0)`. -/
theorem wolffSolution_zero {p a₀ b₀ : ℝ} (hp : 1 < p) (hab : (a₀, b₀) ≠ (0, 0)) :
    wolffSolution p a₀ b₀ 0 = a₀ := by
  rw [wolffSolution_def, zero_sub, wolffAngleMap_neg hp, neg_neg, wolffAngleMap_wolffTimeMap hp,
    wolffInitAmp_def]
  have hexp : Real.exp (-((p - 2) / (2 * (p - 1))) * Real.sin (wolffInitAngle a₀ b₀) ^ 2) *
      Real.exp ((p - 2) / (2 * (p - 1)) * Real.sin (wolffInitAngle a₀ b₀) ^ 2) = 1 := by
    rw [← Real.exp_add]
    have h0 : -((p - 2) / (2 * (p - 1))) * Real.sin (wolffInitAngle a₀ b₀) ^ 2 +
        (p - 2) / (2 * (p - 1)) * Real.sin (wolffInitAngle a₀ b₀) ^ 2 = 0 := by ring
    rw [h0, Real.exp_zero]
  rw [mul_assoc (Real.sqrt (a₀ ^ 2 + b₀ ^ 2)), hexp, mul_one]
  exact (wolffInitAngle_cos_sin hab).1

/-- Initial derivative `deriv (wolffSolution p a₀ b₀) 0 = b₀` for `1 < p` and
`(a₀, b₀) ≠ (0, 0)`. -/
theorem deriv_wolffSolution_zero {p a₀ b₀ : ℝ} (hp : 1 < p) (hab : (a₀, b₀) ≠ (0, 0)) :
    deriv (wolffSolution p a₀ b₀) 0 = b₀ := by
  rw [(hasDerivAt_wolffSolution hp a₀ b₀ 0).deriv, zero_sub, wolffAngleMap_neg hp, neg_neg,
    wolffAngleMap_wolffTimeMap hp, wolffInitAmp_def]
  have hexp : Real.exp (-((p - 2) / (2 * (p - 1))) * Real.sin (wolffInitAngle a₀ b₀) ^ 2) *
      Real.exp ((p - 2) / (2 * (p - 1)) * Real.sin (wolffInitAngle a₀ b₀) ^ 2) = 1 := by
    rw [← Real.exp_add]
    have h0 : -((p - 2) / (2 * (p - 1))) * Real.sin (wolffInitAngle a₀ b₀) ^ 2 +
        (p - 2) / (2 * (p - 1)) * Real.sin (wolffInitAngle a₀ b₀) ^ 2 = 0 := by ring
    rw [h0, Real.exp_zero]
  rw [mul_assoc (Real.sqrt (a₀ ^ 2 + b₀ ^ 2)), hexp, mul_one]
  exact (wolffInitAngle_cos_sin hab).2

/-- Half-period antiperiodicity `w(t + λ_p / 2) = -w(t)` for `1 < p`. -/
theorem wolffSolution_add_half_period {p : ℝ} (hp : 1 < p) (a₀ b₀ t : ℝ) :
    wolffSolution p a₀ b₀ (t + wolffPeriod p / 2) = -wolffSolution p a₀ b₀ t := by
  rw [wolffSolution_def, wolffSolution_def]
  have harg : t + wolffPeriod p / 2 - wolffTimeMap p (wolffInitAngle a₀ b₀) =
      (t - wolffTimeMap p (wolffInitAngle a₀ b₀)) + wolffPeriod p / 2 := by ring
  rw [harg, wolffAngleMap_add_half_period hp]
  set φ : ℝ := wolffAngleMap p (t - wolffTimeMap p (wolffInitAngle a₀ b₀))
  have hsin : Real.sin (-(φ + Real.pi)) ^ 2 = Real.sin (-φ) ^ 2 := by
    rw [show -(φ + Real.pi) = -φ - Real.pi by ring, Real.sin_sub_pi, neg_sq]
  have hcos : Real.cos (-(φ + Real.pi)) = -Real.cos (-φ) := by
    rw [show -(φ + Real.pi) = -φ - Real.pi by ring, Real.cos_sub_pi]
  rw [hsin, hcos, mul_neg]

/-- Full-period periodicity of `PaperLib.PDE.wolffSolution p a₀ b₀` with period `wolffPeriod p`. -/
theorem periodic_wolffSolution {p : ℝ} (hp : 1 < p) (a₀ b₀ : ℝ) :
    Function.Periodic (wolffSolution p a₀ b₀) (wolffPeriod p) := by
  intro t
  rw [show t + wolffPeriod p = (t + wolffPeriod p / 2) + wolffPeriod p / 2 by ring,
    wolffSolution_add_half_period hp, wolffSolution_add_half_period hp, neg_neg]

/-- Every Wolff solution has zero mean over one full period `[0, λ_p]`. -/
theorem integral_wolffSolution_eq_zero {p : ℝ} (hp : 1 < p) (a₀ b₀ : ℝ) :
    ∫ s in (0 : ℝ)..wolffPeriod p, wolffSolution p a₀ b₀ s = 0 := by
  have hcont : Continuous (wolffSolution p a₀ b₀) := (contDiff_wolffSolution hp a₀ b₀).continuous
  set h : ℝ := wolffPeriod p / 2
  have h1 : IntervalIntegrable (wolffSolution p a₀ b₀) MeasureTheory.volume 0 h :=
    hcont.intervalIntegrable 0 h
  have h2 : IntervalIntegrable (wolffSolution p a₀ b₀) MeasureTheory.volume h (wolffPeriod p) :=
    hcont.intervalIntegrable h (wolffPeriod p)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hshift : ∫ s in h..wolffPeriod p, wolffSolution p a₀ b₀ s =
      ∫ s in (0 : ℝ)..h, wolffSolution p a₀ b₀ (s + h) := by
    rw [intervalIntegral.integral_comp_add_right]
    have h0h : (0 : ℝ) + h = h := zero_add h
    have h2h : h + h = wolffPeriod p := add_halves (wolffPeriod p)
    rw [h0h, h2h]
  rw [hshift]
  have hneg : ∫ s in (0 : ℝ)..h, wolffSolution p a₀ b₀ (s + h) =
      -(∫ s in (0 : ℝ)..h, wolffSolution p a₀ b₀ s) := by
    have hfun : (fun s ↦ wolffSolution p a₀ b₀ (s + h)) = fun s ↦ -wolffSolution p a₀ b₀ s :=
      funext fun s ↦ wolffSolution_add_half_period hp a₀ b₀ s
    rw [hfun, intervalIntegral.integral_neg]
  rw [hneg, add_neg_cancel]

/-- Uniform strict positive lower and finite upper phase-plane bounds
`0 < c < w(s)^2 + w'(s)^2 < C` for all `s ∈ ℝ`, `1 < p`, and `(a₀, b₀) ≠ (0, 0)`. -/
theorem wolffSolution_phase_bounds {p a₀ b₀ : ℝ} (hp : 1 < p) (hab : (a₀, b₀) ≠ (0, 0)) :
    ∃ c C : ℝ, 0 < c ∧
      ∀ s, c < wolffSolution p a₀ b₀ s ^ 2 + deriv (wolffSolution p a₀ b₀) s ^ 2 ∧
        wolffSolution p a₀ b₀ s ^ 2 + deriv (wolffSolution p a₀ b₀) s ^ 2 < C := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  set α : ℝ := |(p - 2) / (p - 1)|
  set A : ℝ := wolffInitAmp p a₀ b₀ ^ 2
  have hA_pos : 0 < A := sq_pos_of_pos (wolffInitAmp_pos hab)
  refine ⟨A * Real.exp (-α) / 2, 2 * (A * Real.exp α),
    by positivity, fun s ↦ ?_⟩
  set θ : ℝ := -wolffAngleMap p (s - wolffTimeMap p (wolffInitAngle a₀ b₀))
  have hw : wolffSolution p a₀ b₀ s =
      wolffInitAmp p a₀ b₀ * Real.exp ((p - 2) / (2 * (p - 1)) * Real.sin θ ^ 2) *
        Real.cos θ := rfl
  have hdw : deriv (wolffSolution p a₀ b₀) s =
      wolffInitAmp p a₀ b₀ * Real.exp ((p - 2) / (2 * (p - 1)) * Real.sin θ ^ 2) *
        Real.sin θ :=
    (hasDerivAt_wolffSolution hp a₀ b₀ s).deriv
  have hsum : wolffSolution p a₀ b₀ s ^ 2 + deriv (wolffSolution p a₀ b₀) s ^ 2 =
      A * Real.exp ((p - 2) / (p - 1) * Real.sin θ ^ 2) := by
    rw [hw, hdw]
    have hpyth : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hexp2 : Real.exp ((p - 2) / (2 * (p - 1)) * Real.sin θ ^ 2) ^ 2 =
        Real.exp ((p - 2) / (p - 1) * Real.sin θ ^ 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      field_simp [hp1]
      ring
    calc
      (wolffInitAmp p a₀ b₀ * Real.exp ((p - 2) / (2 * (p - 1)) * Real.sin θ ^ 2) *
          Real.cos θ) ^ 2 +
        (wolffInitAmp p a₀ b₀ * Real.exp ((p - 2) / (2 * (p - 1)) * Real.sin θ ^ 2) *
          Real.sin θ) ^ 2
        = A * Real.exp ((p - 2) / (2 * (p - 1)) * Real.sin θ ^ 2) ^ 2 *
            (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = A * Real.exp ((p - 2) / (p - 1) * Real.sin θ ^ 2) := by
          rw [hpyth, mul_one, hexp2]
  rw [hsum]
  have hsin_le : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hsin_nn : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
  have habs_le : |(p - 2) / (p - 1) * Real.sin θ ^ 2| ≤ α := by
    rw [abs_mul, abs_of_nonneg hsin_nn]
    calc
      α * Real.sin θ ^ 2 ≤ α * 1 := by gcongr
      _ = α := mul_one α
  have hlo : -α ≤ (p - 2) / (p - 1) * Real.sin θ ^ 2 := (abs_le.mp habs_le).1
  have hhi : (p - 2) / (p - 1) * Real.sin θ ^ 2 ≤ α := (abs_le.mp habs_le).2
  have hexp_lo : Real.exp (-α) ≤ Real.exp ((p - 2) / (p - 1) * Real.sin θ ^ 2) :=
    Real.exp_le_exp.mpr hlo
  have hexp_hi : Real.exp ((p - 2) / (p - 1) * Real.sin θ ^ 2) ≤ Real.exp α :=
    Real.exp_le_exp.mpr hhi
  have hAexp_lo : 0 < A * Real.exp (-α) := mul_pos hA_pos (Real.exp_pos _)
  have hAexp_hi : 0 < A * Real.exp α := mul_pos hA_pos (Real.exp_pos _)
  constructor
  · have hmul : A * Real.exp (-α) ≤ A * Real.exp ((p - 2) / (p - 1) * Real.sin θ ^ 2) :=
      mul_le_mul_of_nonneg_left hexp_lo hA_pos.le
    linarith
  · have hmul : A * Real.exp ((p - 2) / (p - 1) * Real.sin θ ^ 2) ≤ A * Real.exp α :=
      mul_le_mul_of_nonneg_left hexp_hi hA_pos.le
    linarith

/-- At `p = 2`, the explicit Wolff solution reduces to `a₀ * cos t + b₀ * sin t`. -/
theorem wolffSolution_two {a₀ b₀ : ℝ} (hab : (a₀, b₀) ≠ (0, 0)) (t : ℝ) :
    wolffSolution 2 a₀ b₀ t = a₀ * Real.cos t + b₀ * Real.sin t := by
  rw [wolffSolution_def, wolffInitAmp_def, wolffTimeMap_two, wolffAngleMap_two]
  have hzero1 : -((2 - 2 : ℝ) / (2 * (2 - 1))) * Real.sin (wolffInitAngle a₀ b₀) ^ 2 = 0 := by ring
  have hzero2 : ((2 - 2 : ℝ) / (2 * (2 - 1))) *
      Real.sin (-(t - wolffInitAngle a₀ b₀)) ^ 2 = 0 := by ring
  rw [hzero1, hzero2, Real.exp_zero, mul_one, mul_one]
  have hcos : Real.cos (-(t - wolffInitAngle a₀ b₀)) =
      Real.cos (wolffInitAngle a₀ b₀) * Real.cos t +
        Real.sin (wolffInitAngle a₀ b₀) * Real.sin t := by
    rw [show -(t - wolffInitAngle a₀ b₀) = wolffInitAngle a₀ b₀ - t by ring, Real.cos_sub]
  rw [hcos, mul_add, ← mul_assoc, ← mul_assoc,
    (wolffInitAngle_cos_sin hab).1, (wolffInitAngle_cos_sin hab).2]

private lemma wolffField_lipschitzOn_annulus {p r R : ℝ} (hp : 1 < p) (hr : 0 < r) :
    ∃ K : NNReal, LipschitzOnWith K
      (fun z : ℝ × ℝ ↦ (z.2, -wolffPotential p z.1 z.2 * z.1))
      {z : ℝ × ℝ | r ≤ z.1 ^ 2 + z.2 ^ 2 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ R} := by
  set α : ℝ := min 1 (p - 1)
  have hα_pos : 0 < α := lt_min zero_lt_one (sub_pos.mpr hp)
  have hden_ge : ∀ z : ℝ × ℝ, r ≤ z.1 ^ 2 + z.2 ^ 2 →
      α * r ≤ (p - 1) * z.2 ^ 2 + z.1 ^ 2 := fun z hz ↦ by
    have h1 : α * z.1 ^ 2 ≤ z.1 ^ 2 := by nlinarith [min_le_left 1 (p - 1), sq_nonneg z.1]
    have h2 : α * z.2 ^ 2 ≤ (p - 1) * z.2 ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right 1 (p - 1)) (sq_nonneg z.2)
    nlinarith
  set M₀ : ℝ := max (|2 * p - 3| + |p - 1|) (p - 1 + 1)
  have hM₀_ge1 : 1 ≤ M₀ := le_trans (by linarith) (le_max_right _ _)
  have hM₀_nn : 0 ≤ M₀ := zero_le_one.trans hM₀_ge1
  set R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  set K₀ : ℝ := max 1 (5 * M₀ ^ 2 * R' ^ 2 / (α * r) ^ 2)
  have hK₀_nn : 0 ≤ K₀ := le_trans zero_le_one (le_max_left _ _)
  refine ⟨⟨K₀, hK₀_nn⟩, LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hsq1 : z₁.1 ^ 2 + z₁.2 ^ 2 ≤ R' := hz₁.2.trans (le_max_left R 0)
  have hsq2 : z₂.1 ^ 2 + z₂.2 ^ 2 ≤ R' := hz₂.2.trans (le_max_left R 0)
  have ha1 : |z₁.1| ≤ Real.sqrt R' := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z₁.2])
  have ha2 : |z₂.1| ≤ Real.sqrt R' := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z₂.2])
  have hb1 : |z₁.2| ≤ Real.sqrt R' := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z₁.1])
  have hb2 : |z₂.2| ≤ Real.sqrt R' := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z₂.1])
  have hda : |z₁.1 - z₂.1| ≤ dist z₁ z₂ := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have hdb : |z₁.2 - z₂.2| ≤ dist z₁ z₂ := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  have hd1 : α * r ≤ (p - 1) * z₁.2 ^ 2 + z₁.1 ^ 2 := hden_ge z₁ hz₁.1
  have hd2 : α * r ≤ (p - 1) * z₂.2 ^ 2 + z₂.1 ^ 2 := hden_ge z₂ hz₂.1
  have hd1_pos : 0 < (p - 1) * z₁.2 ^ 2 + z₁.1 ^ 2 := lt_of_lt_of_le (mul_pos hα_pos hr) hd1
  have hd2_pos : 0 < (p - 1) * z₂.2 ^ 2 + z₂.1 ^ 2 := lt_of_lt_of_le (mul_pos hα_pos hr) hd2
  set N₁ : ℝ := ((2 * p - 3) * z₁.2 ^ 2 + (p - 1) * z₁.1 ^ 2) * z₁.1
  set N₂ : ℝ := ((2 * p - 3) * z₂.2 ^ 2 + (p - 1) * z₂.1 ^ 2) * z₂.1
  set D₁ : ℝ := (p - 1) * z₁.2 ^ 2 + z₁.1 ^ 2
  set D₂ : ℝ := (p - 1) * z₂.2 ^ 2 + z₂.1 ^ 2
  have hdiff_eq : (-wolffPotential p z₁.1 z₁.2 * z₁.1) - (-wolffPotential p z₂.1 z₂.2 * z₂.1) =
      -((N₁ * D₂ - N₂ * D₁) / (D₁ * D₂)) := by
    have h1 : -wolffPotential p z₁.1 z₁.2 * z₁.1 = -(N₁ / D₁) := by
      simp only [wolffPotential_def, N₁, D₁]; ring
    have h2 : -wolffPotential p z₂.1 z₂.2 * z₂.1 = -(N₂ / D₂) := by
      simp only [wolffPotential_def, N₂, D₂]; ring
    rw [h1, h2, neg_sub_neg, div_sub_div _ _ hd2_pos.ne' hd1_pos.ne']
    ring
  have hD₂_le : D₂ ≤ M₀ * R' := by
    have h1 : p - 1 ≤ M₀ := le_trans (by linarith) (le_max_right _ _)
    have hm1 : (p - 1) * z₂.2 ^ 2 ≤ M₀ * z₂.2 ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg z₂.2)
    have hm2 : z₂.1 ^ 2 ≤ M₀ * z₂.1 ^ 2 := le_mul_of_one_le_left (sq_nonneg z₂.1) hM₀_ge1
    have hsum : (p - 1) * z₂.2 ^ 2 + z₂.1 ^ 2 ≤ M₀ * (z₂.1 ^ 2 + z₂.2 ^ 2) := by linarith
    exact hsum.trans (mul_le_mul_of_nonneg_left hsq2 hM₀_nn)
  have hQ₁_le : |(2 * p - 3) * z₁.2 ^ 2 + (p - 1) * z₁.1 ^ 2| ≤ M₀ * R' := by
    have hm1 : |2 * p - 3| ≤ M₀ :=
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) (le_max_left _ _)
    have hm2 : |p - 1| ≤ M₀ :=
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_max_left _ _)
    have htri := abs_add_le ((2 * p - 3) * z₁.2 ^ 2) ((p - 1) * z₁.1 ^ 2)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg z₁.2), abs_of_nonneg (sq_nonneg z₁.1)] at htri
    have h1 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg z₁.2)
    have h2 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg z₁.1)
    have h3 : |2 * p - 3| * z₁.2 ^ 2 + |p - 1| * z₁.1 ^ 2 ≤ M₀ * (z₁.1 ^ 2 + z₁.2 ^ 2) := by
      linarith
    exact htri.trans (h3.trans (mul_le_mul_of_nonneg_left hsq1 hM₀_nn))
  have hN₁_abs : |N₁| ≤ M₀ * R' * Real.sqrt R' := by
    rw [show |N₁| = |(2 * p - 3) * z₁.2 ^ 2 + (p - 1) * z₁.1 ^ 2| * |z₁.1| from abs_mul _ _]
    exact mul_le_mul hQ₁_le ha1 (abs_nonneg _) (by positivity)
  have hsq_diff_a : |z₁.1 ^ 2 - z₂.1 ^ 2| ≤ 2 * Real.sqrt R' * dist z₁ z₂ := by
    rw [show z₁.1 ^ 2 - z₂.1 ^ 2 = (z₁.1 + z₂.1) * (z₁.1 - z₂.1) by ring, abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) hda (abs_nonneg _) (by positivity)
  have hsq_diff_b : |z₁.2 ^ 2 - z₂.2 ^ 2| ≤ 2 * Real.sqrt R' * dist z₁ z₂ := by
    rw [show z₁.2 ^ 2 - z₂.2 ^ 2 = (z₁.2 + z₂.2) * (z₁.2 - z₂.2) by ring, abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) hdb (abs_nonneg _) (by positivity)
  have hD_diff : |D₁ - D₂| ≤ 2 * M₀ * Real.sqrt R' * dist z₁ z₂ := by
    rw [show D₁ - D₂ = (p - 1) * (z₁.2 ^ 2 - z₂.2 ^ 2) + (z₁.1 ^ 2 - z₂.1 ^ 2) by
      dsimp only [D₁, D₂]; ring]
    have htri := abs_add_le ((p - 1) * (z₁.2 ^ 2 - z₂.2 ^ 2)) (z₁.1 ^ 2 - z₂.1 ^ 2)
    rw [abs_mul, abs_of_pos (sub_pos.mpr hp)] at htri
    have h1 := mul_le_mul_of_nonneg_left hsq_diff_b (sub_pos.mpr hp).le
    have h2 : (p - 1) * |z₁.2 ^ 2 - z₂.2 ^ 2| + |z₁.1 ^ 2 - z₂.1 ^ 2| ≤
        (p - 1 + 1) * (2 * Real.sqrt R' * dist z₁ z₂) := by linarith
    have h3 := mul_le_mul_of_nonneg_right (le_max_right (|2 * p - 3| + |p - 1|) (p - 1 + 1))
      (show 0 ≤ 2 * Real.sqrt R' * dist z₁ z₂ by positivity)
    exact (htri.trans (h2.trans h3)).trans_eq (by ring)
  have hN_diff : |N₁ - N₂| ≤ 3 * M₀ * R' * dist z₁ z₂ := by
    set Q₁ := (2 * p - 3) * z₁.2 ^ 2 + (p - 1) * z₁.1 ^ 2
    set Q₂ := (2 * p - 3) * z₂.2 ^ 2 + (p - 1) * z₂.1 ^ 2
    have hQ_diff : |Q₁ - Q₂| ≤ 2 * M₀ * Real.sqrt R' * dist z₁ z₂ := by
      rw [show Q₁ - Q₂ = (2 * p - 3) * (z₁.2 ^ 2 - z₂.2 ^ 2) + (p - 1) * (z₁.1 ^ 2 - z₂.1 ^ 2) by
        dsimp only [Q₁, Q₂]; ring]
      have htri := abs_add_le ((2 * p - 3) * (z₁.2 ^ 2 - z₂.2 ^ 2))
        ((p - 1) * (z₁.1 ^ 2 - z₂.1 ^ 2))
      rw [abs_mul, abs_mul] at htri
      have h1 := mul_le_mul_of_nonneg_left hsq_diff_b (abs_nonneg (2 * p - 3))
      have h2 := mul_le_mul_of_nonneg_left hsq_diff_a (abs_nonneg (p - 1))
      have h3 : |2 * p - 3| * |z₁.2 ^ 2 - z₂.2 ^ 2| + |p - 1| * |z₁.1 ^ 2 - z₂.1 ^ 2| ≤
          (|2 * p - 3| + |p - 1|) * (2 * Real.sqrt R' * dist z₁ z₂) := by linarith
      have h4 := mul_le_mul_of_nonneg_right (le_max_left (|2 * p - 3| + |p - 1|) (p - 1 + 1))
        (show 0 ≤ 2 * Real.sqrt R' * dist z₁ z₂ by positivity)
      exact (htri.trans (h3.trans h4)).trans_eq (by ring)
    rw [show N₁ - N₂ = Q₁ * (z₁.1 - z₂.1) + (Q₁ - Q₂) * z₂.1 by dsimp only [N₁, N₂, Q₁, Q₂]; ring]
    have htri := abs_add_le (Q₁ * (z₁.1 - z₂.1)) ((Q₁ - Q₂) * z₂.1)
    rw [abs_mul, abs_mul] at htri
    have h1 := mul_le_mul hQ₁_le hda (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul hQ_diff ha2 (abs_nonneg _) (by positivity)
    have hsq : Real.sqrt R' * Real.sqrt R' = R' := Real.mul_self_sqrt hR'_nn
    linarith [show (M₀ * R') * dist z₁ z₂ + (2 * M₀ * Real.sqrt R' * dist z₁ z₂) * Real.sqrt R' =
        3 * M₀ * R' * dist z₁ z₂ by
      calc (M₀ * R') * dist z₁ z₂ + (2 * M₀ * Real.sqrt R' * dist z₁ z₂) * Real.sqrt R'
          = M₀ * R' * dist z₁ z₂ + 2 * M₀ * (Real.sqrt R' * Real.sqrt R') * dist z₁ z₂ := by ring
        _ = 3 * M₀ * R' * dist z₁ z₂ := by rw [hsq]; ring]
  have hD₁_le : D₁ ≤ M₀ * R' := by
    have h1 : p - 1 ≤ M₀ := le_trans (by linarith) (le_max_right _ _)
    have hm1 : (p - 1) * z₁.2 ^ 2 ≤ M₀ * z₁.2 ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg z₁.2)
    have hm2 : z₁.1 ^ 2 ≤ M₀ * z₁.1 ^ 2 := le_mul_of_one_le_left (sq_nonneg z₁.1) hM₀_ge1
    have hsum : (p - 1) * z₁.2 ^ 2 + z₁.1 ^ 2 ≤ M₀ * (z₁.1 ^ 2 + z₁.2 ^ 2) := by linarith
    exact hsum.trans (mul_le_mul_of_nonneg_left hsq1 hM₀_nn)
  have hnum_le : |N₁ * D₂ - N₂ * D₁| ≤ 5 * M₀ ^ 2 * R' ^ 2 * dist z₁ z₂ := by
    rw [show N₁ * D₂ - N₂ * D₁ = (N₁ - N₂) * D₁ + N₁ * (D₂ - D₁) by ring]
    have htri := abs_add_le ((N₁ - N₂) * D₁) (N₁ * (D₂ - D₁))
    rw [abs_mul, abs_mul, abs_of_pos hd1_pos, abs_sub_comm D₂ D₁] at htri
    have h1 := mul_le_mul hN_diff hD₁_le hd1_pos.le (by positivity)
    have h2 := mul_le_mul hN₁_abs hD_diff (abs_nonneg _) (by positivity)
    have hsq : Real.sqrt R' * Real.sqrt R' = R' := Real.mul_self_sqrt hR'_nn
    linarith [show (3 * M₀ * R' * dist z₁ z₂) * (M₀ * R') +
        (M₀ * R' * Real.sqrt R') * (2 * M₀ * Real.sqrt R' * dist z₁ z₂) =
        5 * M₀ ^ 2 * R' ^ 2 * dist z₁ z₂ by
      calc (3 * M₀ * R' * dist z₁ z₂) * (M₀ * R') +
            (M₀ * R' * Real.sqrt R') * (2 * M₀ * Real.sqrt R' * dist z₁ z₂)
          = 3 * M₀ ^ 2 * R' ^ 2 * dist z₁ z₂ +
              2 * M₀ ^ 2 * R' * (Real.sqrt R' * Real.sqrt R') * dist z₁ z₂ := by ring
        _ = 5 * M₀ ^ 2 * R' ^ 2 * dist z₁ z₂ := by rw [hsq]; ring]
  have hden_prod : (α * r) ^ 2 ≤ D₁ * D₂ := by
    rw [sq]; exact mul_le_mul hd1 hd2 (mul_pos hα_pos hr).le hd1_pos.le
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨?_, ?_⟩
  · exact hdb.trans (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))
  · rw [Real.dist_eq, hdiff_eq, abs_neg, abs_div, abs_of_pos (mul_pos hd1_pos hd2_pos)]
    have hdiv_le : |N₁ * D₂ - N₂ * D₁| / (D₁ * D₂) ≤
        (5 * M₀ ^ 2 * R' ^ 2 / (α * r) ^ 2) * dist z₁ z₂ := by
      rw [← mul_div_right_comm]
      exact div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos (mul_pos hα_pos hr)) hden_prod
    exact hdiv_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

private lemma eq_on_Icc_of_isWolffSolution {p : ℝ} (hp : 1 < p) {w₁ w₂ : ℝ → ℝ}
    (hw₁ : IsWolffSolution p w₁) (hw₂ : IsWolffSolution p w₂) {a b : ℝ} (hab : a ≤ b)
    (h0 : w₁ a = w₂ a ∧ deriv w₁ a = deriv w₂ a) :
    ∀ t ∈ Set.Icc a b, w₁ t = w₂ t ∧ deriv w₁ t = deriv w₂ t := by
  let z₁ : ℝ → ℝ × ℝ := fun t ↦ (w₁ t, deriv w₁ t)
  let z₂ : ℝ → ℝ × ℝ := fun t ↦ (w₂ t, deriv w₂ t)
  have hz₁_deriv : ∀ t, HasDerivAt z₁ (z₁ t |>.2, -wolffPotential p (z₁ t).1 (z₁ t).2 * (z₁ t).1)
      t := fun t ↦ (hw₁ t).1.prodMk (hw₁ t).2.1
  have hz₂_deriv : ∀ t, HasDerivAt z₂ (z₂ t |>.2, -wolffPotential p (z₂ t).1 (z₂ t).2 * (z₂ t).1)
      t := fun t ↦ (hw₂ t).1.prodMk (hw₂ t).2.1
  have hz₁_cont : Continuous z₁ := continuous_iff_continuousAt.mpr fun t ↦
    (hz₁_deriv t).continuousAt
  have hz₂_cont : Continuous z₂ := continuous_iff_continuousAt.mpr fun t ↦
    (hz₂_deriv t).continuousAt
  let φ : ℝ × ℝ → ℝ := fun z ↦ z.1 ^ 2 + z.2 ^ 2
  have hφ_cont : Continuous φ := (continuous_fst.pow 2).add (continuous_snd.pow 2)
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
  obtain ⟨t₁, ht₁, hmin₁⟩ := isCompact_Icc.exists_isMinOn hne (hφ_cont.comp hz₁_cont).continuousOn
  obtain ⟨t₂, ht₂, hmin₂⟩ := isCompact_Icc.exists_isMinOn hne (hφ_cont.comp hz₂_cont).continuousOn
  obtain ⟨s₁, hs₁, hmax₁⟩ := isCompact_Icc.exists_isMaxOn hne (hφ_cont.comp hz₁_cont).continuousOn
  obtain ⟨s₂, hs₂, hmax₂⟩ := isCompact_Icc.exists_isMaxOn hne (hφ_cont.comp hz₂_cont).continuousOn
  have hpos_φ : ∀ z : ℝ × ℝ, z ≠ (0, 0) → 0 < φ z := fun z hz ↦ by
    rcases ne_or_eq z.1 0 with h1 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero fun h2 ↦ hz (Prod.ext h1 h2))
  set r := min (φ (z₁ t₁)) (φ (z₂ t₂))
  set R := max (φ (z₁ s₁)) (φ (z₂ s₂))
  have hr_pos : 0 < r := lt_min (hpos_φ (z₁ t₁) (hw₁ t₁).2.2) (hpos_φ (z₂ t₂) (hw₂ t₂).2.2)
  obtain ⟨K, hK⟩ := wolffField_lipschitzOn_annulus (R := R) hp hr_pos
  have hdist := dist_le_of_trajectories_ODE_of_mem
    (s := fun _ ↦ {z : ℝ × ℝ | r ≤ z.1 ^ 2 + z.2 ^ 2 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ R})
    (fun _ _ ↦ hK) hz₁_cont.continuousOn (fun t _ ↦ (hz₁_deriv t).hasDerivWithinAt)
    (fun t ht ↦ ⟨(min_le_left _ _).trans (hmin₁ (Set.Ico_subset_Icc_self ht)),
      (hmax₁ (Set.Ico_subset_Icc_self ht)).trans (le_max_left _ _)⟩)
    hz₂_cont.continuousOn (fun t _ ↦ (hz₂_deriv t).hasDerivWithinAt)
    (fun t ht ↦ ⟨(min_le_right _ _).trans (hmin₂ (Set.Ico_subset_Icc_self ht)),
      (hmax₂ (Set.Ico_subset_Icc_self ht)).trans (le_max_right _ _)⟩)
    (show dist (z₁ a) (z₂ a) ≤ 0 by rw [show z₁ a = z₂ a from Prod.ext h0.1 h0.2, dist_self])
  intro t ht
  have hd0 : dist (z₁ t) (z₂ t) = 0 := le_antisymm (by simpa using hdist t ht) dist_nonneg
  have heq : z₁ t = z₂ t := dist_eq_zero.mp hd0
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

private lemma isWolffSolution_comp_neg {p : ℝ} {u : ℝ → ℝ} (hu : IsWolffSolution p u) :
    IsWolffSolution p (fun s ↦ u (-s)) := by
  have hdu : ∀ s, HasDerivAt (fun r ↦ u (-r)) (-deriv u (-s)) s := fun s ↦ by
    have hcomp := (hu (-s)).1.comp s (hasDerivAt_neg s)
    simpa [Function.comp_def] using hcomp
  have hderiv_fun : deriv (fun r ↦ u (-r)) = fun r ↦ -deriv u (-r) :=
    funext fun r ↦ (hdu r).deriv
  intro s
  refine ⟨hderiv_fun ▸ hdu s, ?_, ?_⟩
  · rw [hderiv_fun, wolffPotential_neg_right]
    have hcomp := ((hu (-s)).2.1.comp s (hasDerivAt_neg s)).neg
    have heq_fun : (fun r ↦ -deriv u (-r)) = -(deriv u ∘ Neg.neg) := rfl
    rw [heq_fun]
    convert hcomp using 1; ring
  · rw [hderiv_fun]; intro hzero
    rcases Prod.mk.inj hzero with ⟨h1, h2⟩
    exact (hu (-s)).2.2 (Prod.ext h1 (neg_eq_zero.mp h2))

/-- **Global uniqueness for the nonlinear Wolff ODE (`1 < p`).**
Any global `IsWolffSolution p w` with initial data `(w 0, deriv w 0) = (a₀, b₀)` coincides
everywhere on `ℝ` with `wolffSolution p a₀ b₀`. -/
theorem eq_wolffSolution_of_isWolffSolution {p a₀ b₀ : ℝ} (hp : 1 < p) {w : ℝ → ℝ}
    (hw : IsWolffSolution p w) (h0 : w 0 = a₀) (h1 : deriv w 0 = b₀) :
    w = wolffSolution p a₀ b₀ := by
  have hab : (a₀, b₀) ≠ (0, 0) := by rw [← h0, ← h1]; exact (hw 0).2.2
  have hw₀ : IsWolffSolution p (wolffSolution p a₀ b₀) := isWolffSolution_wolffSolution hp hab
  have hinit : w 0 = wolffSolution p a₀ b₀ 0 ∧ deriv w 0 = deriv (wolffSolution p a₀ b₀) 0 :=
    ⟨h0.trans (wolffSolution_zero hp hab).symm, h1.trans (deriv_wolffSolution_zero hp hab).symm⟩
  ext t
  rcases le_or_gt 0 t with ht | ht
  · exact (eq_on_Icc_of_isWolffSolution hp hw hw₀ ht hinit t ⟨ht, le_rfl⟩).1
  · have hinit_rev : (fun s ↦ w (-s)) 0 = (fun s ↦ wolffSolution p a₀ b₀ (-s)) 0 ∧
        deriv (fun s ↦ w (-s)) 0 = deriv (fun s ↦ wolffSolution p a₀ b₀ (-s)) 0 := by
      have hd1 : deriv (fun s ↦ w (-s)) 0 = -deriv w 0 := by
        have hc := ((hw (-0)).1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).deriv
        simpa [Function.comp_def] using hc
      have hd2 : deriv (fun s ↦ wolffSolution p a₀ b₀ (-s)) 0 =
          -deriv (wolffSolution p a₀ b₀) 0 := by
        have hc := ((hw₀ (-0)).1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).deriv
        simpa [Function.comp_def] using hc
      exact ⟨by simpa using hinit.1, by rw [hd1, hd2, hinit.2]⟩
    have hneg := (eq_on_Icc_of_isWolffSolution hp (isWolffSolution_comp_neg hw)
      (isWolffSolution_comp_neg hw₀) (neg_nonneg.mpr ht.le)
      hinit_rev (-t) ⟨neg_nonneg.mpr ht.le, le_rfl⟩).1
    simpa using hneg

/-- Consolidated existence and uniqueness theorem for Wolff solutions (Wolff / Salo–Zhong):
for any `1 < p` and nonzero initial data `(a₀, b₀) ≠ (0, 0)`, there exists a unique global Wolff
solution `w` with `(w(0), w'(0)) = (a₀, b₀)`, and it is smooth, `λ_p`-periodic, zero-mean, with
uniform positive phase-plane bounds. -/
theorem existsUnique_wolffSolution {p a₀ b₀ : ℝ} (hp : 1 < p) (hab : (a₀, b₀) ≠ (0, 0)) :
    ∃! w : ℝ → ℝ, IsWolffSolution p w ∧ w 0 = a₀ ∧ deriv w 0 = b₀ :=
  ⟨wolffSolution p a₀ b₀,
    ⟨isWolffSolution_wolffSolution hp hab, wolffSolution_zero hp hab,
      deriv_wolffSolution_zero hp hab⟩,
    fun _ ⟨hw, h0, h1⟩ ↦ eq_wolffSolution_of_isWolffSolution hp hw h0 h1⟩

/-- Consolidated existence theorem for Wolff solutions (Wolff / Salo–Zhong): for any `1 < p` and
nonzero initial data `(a₀, b₀) ≠ (0, 0)`, there exists a smooth `λ_p`-periodic zero-mean solution
`w` of the Wolff ODE with `(w(0), w'(0)) = (a₀, b₀)` and uniform positive phase-plane bounds. -/
theorem exists_wolffSolution {p a₀ b₀ : ℝ} (hp : 1 < p) (hab : (a₀, b₀) ≠ (0, 0)) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ IsWolffSolution p w ∧
      Function.Periodic w (wolffPeriod p) ∧
      w 0 = a₀ ∧ deriv w 0 = b₀ ∧
      (∫ s in (0 : ℝ)..wolffPeriod p, w s = 0) ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ s, c < w s ^ 2 + deriv w s ^ 2 ∧ w s ^ 2 + deriv w s ^ 2 < C) :=
  ⟨wolffSolution p a₀ b₀, contDiff_wolffSolution hp a₀ b₀, isWolffSolution_wolffSolution hp hab,
    periodic_wolffSolution hp a₀ b₀, wolffSolution_zero hp hab, deriv_wolffSolution_zero hp hab,
    integral_wolffSolution_eq_zero hp a₀ b₀, wolffSolution_phase_bounds hp hab⟩

/-! ### 4. Non-Vacuity and Negative Witnesses -/

/-- Concrete positive witness at `p = 2`: `wolffSolution 2 1 0` is a global Wolff solution
matching `Real.cos`. -/
theorem isWolffSolution_witness_two :
    IsWolffSolution 2 (wolffSolution 2 1 0) ∧ wolffSolution 2 1 0 0 = 1 :=
  ⟨isWolffSolution_wolffSolution (by norm_num) (by simp),
    wolffSolution_zero (by norm_num) (by simp)⟩

/-- Concrete positive witness at `p = 3`: `wolffSolution 3 1 0` is a nonlinear Wolff solution
with initial data `(1, 0)`. -/
theorem isWolffSolution_witness_three :
    IsWolffSolution 3 (wolffSolution 3 1 0) ∧ wolffSolution 3 1 0 0 = 1 ∧
      deriv (wolffSolution 3 1 0) 0 = 0 :=
  ⟨isWolffSolution_wolffSolution (by norm_num) (by simp),
    wolffSolution_zero (by norm_num) (by simp),
    deriv_wolffSolution_zero (by norm_num) (by simp)⟩

/-- Negative witness: the identically zero function is never a Wolff solution for any `p : ℝ`. -/
theorem not_isWolffSolution_zero (p : ℝ) : ¬ IsWolffSolution p 0 := by
  intro h
  have hne := (h 0).2.2
  apply hne
  simp

end

end PaperLib.PDE
