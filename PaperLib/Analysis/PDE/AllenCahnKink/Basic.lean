/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# One-Dimensional Standing Allen–Cahn Kink Profile, Uniqueness, and Spectral Orthogonality

Theory of the canonical one-dimensional standing Allen–Cahn kink profile
`allenCahnKink ξ = Real.tanh (ξ / Real.sqrt 2)` solving the autonomous Euler–Lagrange equation
`-φ'' + φ^3 - φ = 0` with heteroclinic boundary conditions `φ(-∞) = -1`, `φ(+∞) = 1`, and
normalization `φ(0) = 0`.

## Main declarations

* **Canonical kink profile**: `allenCahnKink`, `allenCahnKink_def`, `allenCahnKink_apply`,
  `allenCahnKink_zero`, `allenCahnKink_neg`, `allenCahnKink_mem_Ioo`,
  `abs_allenCahnKink_lt_one`, `strictMono_allenCahnKink`, `contDiff_allenCahnKink`.
* **Derivatives, ODE & equipartition**: `hasDerivAt_allenCahnKink`, `deriv_allenCahnKink`,
  `deriv_allenCahnKink_eq_one_div`, `deriv_allenCahnKink_pos`, `deriv_allenCahnKink_zero`,
  `hasDerivAt_deriv_allenCahnKink`, `secondDeriv_allenCahnKink`, `allenCahnKink_equipartition`.
* **Asymptotics & exponential decay**: `tendsto_allenCahnKink_atTop`,
  `tendsto_allenCahnKink_atBot`, `tendsto_deriv_allenCahnKink_atTop`,
  `tendsto_deriv_allenCahnKink_atBot`, `one_sub_allenCahnKink_le`, `one_add_allenCahnKink_le`,
  `abs_deriv_allenCahnKink_le`, `abs_allenCahnKink_cube_sub_le`,
  `abs_secondDeriv_allenCahnKink_le`.
* **Standing profile, equipartition & uniqueness**: `IsAllenCahnStandingProfile`,
  `isAllenCahnStandingProfile_def`, `isAllenCahnStandingProfile_iff`,
  `isAllenCahnStandingProfile_allenCahnKink`, `equipartition_eq_of_allenCahnODE`,
  `equipartition_const_of_allenCahnODE`, `equipartition_of_allenCahnODE`,
  `equipartition_of_allenCahnODE_atTop`, `tendsto_deriv_atBot_of_allenCahnODE`,
  `tendsto_deriv_atTop_of_allenCahnODE`, `eq_allenCahnKink_of_isAllenCahnStandingProfile`.
* **Surface tension & Fredholm orthogonality**: `allenCahnSurfaceTension`,
  `allenCahnSurfaceTension_def`, `allenCahnSurfaceTension_pos`,
  `integrable_deriv_allenCahnKink`, `integrable_deriv_allenCahnKink_sq`,
  `integrable_secondDeriv_allenCahnKink`, `integral_deriv_allenCahnKink_sq`,
  `allenCahnEnergy_allenCahnKink`, `intervalIntegral_linearizedAllenCahn_mul_deriv`,
  `tendsto_intervalIntegral_linearizedAllenCahn_mul_deriv`,
  `integrable_linearizedAllenCahn_mul_deriv`,
  `integral_linearizedAllenCahn_mul_deriv_eq_zero`,
  `integral_neg_linearizedAllenCahn_mul_deriv_eq_zero`,
  `integral_linearizedAllenCahn_mul_deriv_eq_zero_of_bounded`,
  `integral_neg_linearizedAllenCahn_mul_deriv_eq_zero_of_bounded`.
* **Witnesses**: `not_isAllenCahnStandingProfile_neg_allenCahnKink`,
  `not_equipartition_nonzero_const`, `not_isAllenCahnStandingProfile_zero`,
  `allenCahnKink_fredholm_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Topology

noncomputable section

namespace TauCeti.PDE

/-! ### 1. Standing Allen–Cahn Kink Profile and Exact Calculus -/

section KinkProfile

/-- The canonical 1D standing Allen–Cahn kink profile `ξ ↦ Real.tanh (ξ / Real.sqrt 2)`. -/
def allenCahnKink (ξ : ℝ) : ℝ := Real.tanh (ξ / Real.sqrt 2)

/-- Function-level defining equation for `TauCeti.PDE.allenCahnKink`. -/
theorem allenCahnKink_def : allenCahnKink = fun ξ ↦ Real.tanh (ξ / Real.sqrt 2) := rfl

/-- Evaluation formula for `TauCeti.PDE.allenCahnKink`. -/
@[simp, grind =]
theorem allenCahnKink_apply (ξ : ℝ) : allenCahnKink ξ = Real.tanh (ξ / Real.sqrt 2) := rfl

/-- The standing kink is centered at the origin: `allenCahnKink 0 = 0`. -/
theorem allenCahnKink_zero : allenCahnKink 0 = 0 := by
  simp [Real.tanh_zero]

/-- The standing kink is odd: `allenCahnKink (-ξ) = -allenCahnKink ξ`. -/
theorem allenCahnKink_neg (ξ : ℝ) : allenCahnKink (-ξ) = -allenCahnKink ξ := by
  simp [neg_div, Real.tanh_neg]

/-- The standing kink takes values strictly inside `(-1, 1)`. -/
theorem allenCahnKink_mem_Ioo (ξ : ℝ) : allenCahnKink ξ ∈ Ioo (-1 : ℝ) 1 :=
  ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- Pointwise strict bound `|allenCahnKink ξ| < 1`. -/
theorem abs_allenCahnKink_lt_one (ξ : ℝ) : |allenCahnKink ξ| < 1 :=
  abs_lt.mpr (allenCahnKink_mem_Ioo ξ)

/-- The standing kink is strictly increasing on `ℝ`. -/
theorem strictMono_allenCahnKink : StrictMono allenCahnKink := fun _ _ hab ↦
  Real.tanh_strictMono (div_lt_div_of_pos_right hab (Real.sqrt_pos.mpr two_pos))

/-- The standing kink is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_allenCahnKink : ContDiff ℝ ⊤ allenCahnKink := by
  rw [allenCahnKink_def]
  exact Real.contDiff_tanh.comp (contDiff_id.div_const _)

/-- Exact derivative of `allenCahnKink` written in polynomial form `(1 - φ ^ 2) / √2`. -/
theorem hasDerivAt_allenCahnKink (ξ : ℝ) :
    HasDerivAt allenCahnKink ((1 - allenCahnKink ξ ^ 2) / Real.sqrt 2) ξ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x / Real.sqrt 2) (1 / Real.sqrt 2) ξ :=
    (hasDerivAt_id ξ).div_const (Real.sqrt 2)
  have hcomp := (Real.hasDerivAt_tanh (ξ / Real.sqrt 2)).comp ξ hlin
  refine hcomp.congr_deriv ?_
  rw [← Real.one_sub_tanh_sq (ξ / Real.sqrt 2), allenCahnKink_apply]
  ring

/-- Pointwise first derivative formula `deriv allenCahnKink ξ = (1 - allenCahnKink ξ ^ 2) / √2`. -/
theorem deriv_allenCahnKink (ξ : ℝ) :
    deriv allenCahnKink ξ = (1 - allenCahnKink ξ ^ 2) / Real.sqrt 2 :=
  (hasDerivAt_allenCahnKink ξ).deriv

/-- Hyperbolic-secant formula `deriv allenCahnKink ξ = 1 / (√2 * cosh (ξ / √2) ^ 2)`. -/
theorem deriv_allenCahnKink_eq_one_div (ξ : ℝ) :
    deriv allenCahnKink ξ = 1 / (Real.sqrt 2 * Real.cosh (ξ / Real.sqrt 2) ^ 2) := by
  rw [deriv_allenCahnKink, allenCahnKink_apply, Real.one_sub_tanh_sq]
  ring

/-- The derivative of `allenCahnKink` is strictly positive everywhere. -/
theorem deriv_allenCahnKink_pos (ξ : ℝ) : 0 < deriv allenCahnKink ξ := by
  rw [deriv_allenCahnKink_eq_one_div]
  positivity

/-- At the origin, `deriv allenCahnKink 0 = 1 / √2`. -/
theorem deriv_allenCahnKink_zero : deriv allenCahnKink 0 = 1 / Real.sqrt 2 := by
  simp [deriv_allenCahnKink]

/-- Exact derivative of `deriv allenCahnKink`: `φ'' = φ^3 - φ`. -/
theorem hasDerivAt_deriv_allenCahnKink (ξ : ℝ) :
    HasDerivAt (deriv allenCahnKink) (allenCahnKink ξ ^ 3 - allenCahnKink ξ) ξ := by
  rw [show deriv allenCahnKink = fun x ↦ (1 - allenCahnKink x ^ 2) / Real.sqrt 2 from
    funext deriv_allenCahnKink]
  have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hpow := (hasDerivAt_allenCahnKink ξ).pow 2
  refine (((hpow.const_sub 1).div_const (Real.sqrt 2))).congr_deriv ?_
  simp only [Nat.cast_ofNat]
  field_simp [hsq]
  rw [hsq2]
  ring

/-- Pointwise second derivative of `allenCahnKink`: `φ'' = φ^3 - φ`. -/
theorem secondDeriv_allenCahnKink (ξ : ℝ) :
    deriv (deriv allenCahnKink) ξ = allenCahnKink ξ ^ 3 - allenCahnKink ξ :=
  (hasDerivAt_deriv_allenCahnKink ξ).deriv

/-- Modica–Mortola equipartition identity for `allenCahnKink`. -/
theorem allenCahnKink_equipartition (ξ : ℝ) :
    deriv allenCahnKink ξ ^ 2 / 2 = (allenCahnKink ξ ^ 2 - 1) ^ 2 / 4 := by
  rw [deriv_allenCahnKink]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  rw [div_pow, hsq2]
  ring

end KinkProfile

/-! ### 2. Asymptotic Limits and Exponential Decay -/

section Asymptotics

/-- As `ξ → +∞`, `allenCahnKink ξ → 1`. -/
theorem tendsto_allenCahnKink_atTop : Tendsto allenCahnKink atTop (𝓝 1) := by
  have hdiv : Tendsto (fun ξ : ℝ ↦ ξ / Real.sqrt 2) atTop atTop :=
    tendsto_id.atTop_div_const (Real.sqrt_pos.mpr two_pos)
  exact Real.tendsto_tanh_atTop.comp hdiv

/-- As `ξ → -∞`, `allenCahnKink ξ → -1`. -/
theorem tendsto_allenCahnKink_atBot : Tendsto allenCahnKink atBot (𝓝 (-1)) := by
  have hdiv : Tendsto (fun ξ : ℝ ↦ ξ / Real.sqrt 2) atBot atBot :=
    tendsto_id.atBot_div_const (Real.sqrt_pos.mpr two_pos)
  exact Real.tendsto_tanh_atBot.comp hdiv

/-- As `ξ → +∞`, `deriv allenCahnKink ξ → 0`. -/
theorem tendsto_deriv_allenCahnKink_atTop : Tendsto (deriv allenCahnKink) atTop (𝓝 0) := by
  rw [show deriv allenCahnKink = fun ξ ↦ (1 - allenCahnKink ξ ^ 2) / Real.sqrt 2 from
    funext deriv_allenCahnKink]
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_allenCahnKink_atTop.pow 2)).div_const
    (Real.sqrt 2)
  simpa using h

/-- As `ξ → -∞`, `deriv allenCahnKink ξ → 0`. -/
theorem tendsto_deriv_allenCahnKink_atBot : Tendsto (deriv allenCahnKink) atBot (𝓝 0) := by
  rw [show deriv allenCahnKink = fun ξ ↦ (1 - allenCahnKink ξ ^ 2) / Real.sqrt 2 from
    funext deriv_allenCahnKink]
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_allenCahnKink_atBot.pow 2)).div_const
    (Real.sqrt 2)
  simpa using h

private lemma two_div_sqrt_two : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
  rw [div_eq_iff (Real.sqrt_pos.mpr two_pos).ne', Real.mul_self_sqrt two_pos.le]

private lemma four_div_sqrt_two : (4 : ℝ) / Real.sqrt 2 = 2 * Real.sqrt 2 := by
  rw [div_eq_iff (Real.sqrt_pos.mpr two_pos).ne',
    show 2 * Real.sqrt 2 * Real.sqrt 2 = 2 * (Real.sqrt 2 * Real.sqrt 2) by ring,
    Real.mul_self_sqrt two_pos.le]
  norm_num

/-- Exponential upper-tail bound `1 - allenCahnKink ξ ≤ 2 * exp (-(√2 * ξ))`. -/
theorem one_sub_allenCahnKink_le (ξ : ℝ) :
    1 - allenCahnKink ξ ≤ 2 * Real.exp (-(Real.sqrt 2 * ξ)) := by
  have harg : -(2 * (ξ / Real.sqrt 2)) = -(Real.sqrt 2 * ξ) := by
    rw [show 2 * (ξ / Real.sqrt 2) = (2 / Real.sqrt 2) * ξ by ring, two_div_sqrt_two]
  simpa [allenCahnKink_apply, harg] using Real.one_sub_tanh_le (ξ / Real.sqrt 2)

/-- Exponential lower-tail bound `1 + allenCahnKink ξ ≤ 2 * exp (√2 * ξ)`. -/
theorem one_add_allenCahnKink_le (ξ : ℝ) :
    1 + allenCahnKink ξ ≤ 2 * Real.exp (Real.sqrt 2 * ξ) := by
  have h := one_sub_allenCahnKink_le (-ξ)
  rw [allenCahnKink_neg, sub_neg_eq_add, mul_neg, neg_neg] at h
  exact h

/-- Explicit two-sided exponential decay bound on `|deriv allenCahnKink ξ|`:
`|φ'(ξ)| ≤ 2 * √2 * exp (-√2 * |ξ|)`. -/
theorem abs_deriv_allenCahnKink_le (ξ : ℝ) :
    |deriv allenCahnKink ξ| ≤ 2 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * |ξ|) := by
  have hpos : 0 < deriv allenCahnKink ξ := deriv_allenCahnKink_pos ξ
  rw [abs_of_pos hpos, deriv_allenCahnKink_eq_one_div]
  have hcosh : Real.exp |ξ / Real.sqrt 2| / 2 ≤ Real.cosh (ξ / Real.sqrt 2) := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_pos (-|ξ / Real.sqrt 2|)]
  have hexp_pos : 0 < Real.exp |ξ / Real.sqrt 2| / 2 := by positivity
  have hle : 1 / (Real.sqrt 2 * Real.cosh (ξ / Real.sqrt 2) ^ 2) ≤
      1 / (Real.sqrt 2 * (Real.exp |ξ / Real.sqrt 2| / 2) ^ 2) := by
    gcongr
  refine hle.trans_eq ?_
  have h2 : (2 : ℝ) * |ξ / Real.sqrt 2| = Real.sqrt 2 * |ξ| := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr two_pos),
      show 2 * (|ξ| / Real.sqrt 2) = (2 / Real.sqrt 2) * |ξ| by ring, two_div_sqrt_two]
  have hpow : (Real.exp |ξ / Real.sqrt 2| / 2) ^ 2 = Real.exp (Real.sqrt 2 * |ξ|) / 4 := by
    rw [div_pow, ← Real.exp_nat_mul]
    rw [show ((2 : ℕ) : ℝ) * |ξ / Real.sqrt 2| = Real.sqrt 2 * |ξ| by simpa using h2]
    norm_num
  rw [hpow, show -Real.sqrt 2 * |ξ| = -(Real.sqrt 2 * |ξ|) by ring, Real.exp_neg,
    show 1 / (Real.sqrt 2 * (Real.exp (Real.sqrt 2 * |ξ|) / 4)) =
      (4 / Real.sqrt 2) * (Real.exp (Real.sqrt 2 * |ξ|))⁻¹ by ring,
    four_div_sqrt_two]

/-- Explicit two-sided exponential decay bound on `|allenCahnKink ξ ^ 3 - allenCahnKink ξ|`. -/
theorem abs_allenCahnKink_cube_sub_le (ξ : ℝ) :
    |allenCahnKink ξ ^ 3 - allenCahnKink ξ| ≤ 4 * Real.exp (-Real.sqrt 2 * |ξ|) := by
  have hfac : allenCahnKink ξ ^ 3 - allenCahnKink ξ =
      -allenCahnKink ξ * (Real.sqrt 2 * deriv allenCahnKink ξ) := by
    rw [deriv_allenCahnKink]
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hsq]
    ring
  rw [hfac, abs_mul, abs_neg, abs_mul, abs_of_pos (Real.sqrt_pos.mpr two_pos)]
  have hmul : |allenCahnKink ξ| * (Real.sqrt 2 * |deriv allenCahnKink ξ|) ≤
      1 * (Real.sqrt 2 * (2 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * |ξ|))) :=
    mul_le_mul (abs_allenCahnKink_lt_one ξ).le
      (mul_le_mul_of_nonneg_left (abs_deriv_allenCahnKink_le ξ) (Real.sqrt_pos.mpr two_pos).le)
      (by positivity) zero_le_one
  refine hmul.trans_eq ?_
  calc 1 * (Real.sqrt 2 * (2 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * |ξ|)))
      = 2 * (Real.sqrt 2 * Real.sqrt 2) * Real.exp (-Real.sqrt 2 * |ξ|) := by ring
    _ = 4 * Real.exp (-Real.sqrt 2 * |ξ|) := by
      rw [Real.mul_self_sqrt two_pos.le]
      norm_num

/-- Explicit two-sided exponential decay bound on `|deriv (deriv allenCahnKink) ξ|`. -/
theorem abs_secondDeriv_allenCahnKink_le (ξ : ℝ) :
    |deriv (deriv allenCahnKink) ξ| ≤ 4 * Real.exp (-Real.sqrt 2 * |ξ|) := by
  rw [secondDeriv_allenCahnKink]
  exact abs_allenCahnKink_cube_sub_le ξ

end Asymptotics

/-! ### 3. Standing Profile Predicate, Equipartition, and Uniqueness -/

section EquipartitionAndUniqueness

/-- A function `φ : ℝ → ℝ` is a **1D Allen–Cahn standing profile** if it belongs to `C²(ℝ)`,
connects `-1` at `-∞` to `1` at `+∞`, is centered at `φ 0 = 0`, and satisfies the standing
Allen–Cahn ODE `-φ'' + φ^3 - φ = 0` everywhere on `ℝ`. -/
def IsAllenCahnStandingProfile (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ Tendsto φ atBot (𝓝 (-1)) ∧ Tendsto φ atTop (𝓝 1) ∧ φ 0 = 0 ∧
    ∀ ξ, -deriv (deriv φ) ξ + φ ξ ^ 3 - φ ξ = 0

/-- Defining equality for `TauCeti.PDE.IsAllenCahnStandingProfile`. -/
theorem isAllenCahnStandingProfile_def (φ : ℝ → ℝ) :
    IsAllenCahnStandingProfile φ =
      (ContDiff ℝ 2 φ ∧ Tendsto φ atBot (𝓝 (-1)) ∧ Tendsto φ atTop (𝓝 1) ∧ φ 0 = 0 ∧
        ∀ ξ, -deriv (deriv φ) ξ + φ ξ ^ 3 - φ ξ = 0) := rfl

/-- Characterization equivalence for `TauCeti.PDE.IsAllenCahnStandingProfile`. -/
@[simp, grind =]
theorem isAllenCahnStandingProfile_iff {φ : ℝ → ℝ} :
    IsAllenCahnStandingProfile φ ↔
      ContDiff ℝ 2 φ ∧ Tendsto φ atBot (𝓝 (-1)) ∧ Tendsto φ atTop (𝓝 1) ∧ φ 0 = 0 ∧
        ∀ ξ, -deriv (deriv φ) ξ + φ ξ ^ 3 - φ ξ = 0 := Iff.rfl

namespace IsAllenCahnStandingProfile

variable {φ : ℝ → ℝ}

/-- A standing profile is `C²(ℝ)`. -/
theorem contDiff (hφ : IsAllenCahnStandingProfile φ) : ContDiff ℝ 2 φ := hφ.1

/-- A standing profile tends to `-1` at `-∞`. -/
theorem tendsto_atBot (hφ : IsAllenCahnStandingProfile φ) : Tendsto φ atBot (𝓝 (-1)) := hφ.2.1

/-- A standing profile tends to `1` at `+∞`. -/
theorem tendsto_atTop (hφ : IsAllenCahnStandingProfile φ) : Tendsto φ atTop (𝓝 1) := hφ.2.2.1

/-- A standing profile is centered at `φ 0 = 0`. -/
theorem eval_zero (hφ : IsAllenCahnStandingProfile φ) : φ 0 = 0 := hφ.2.2.2.1

/-- A standing profile solves `-φ'' + φ^3 - φ = 0` everywhere on `ℝ`. -/
theorem ode (hφ : IsAllenCahnStandingProfile φ) (ξ : ℝ) :
    -deriv (deriv φ) ξ + φ ξ ^ 3 - φ ξ = 0 := hφ.2.2.2.2 ξ

/-- Second-derivative form `φ'' = φ^3 - φ` for a standing profile. -/
theorem secondDeriv (hφ : IsAllenCahnStandingProfile φ) (ξ : ℝ) :
    deriv (deriv φ) ξ = φ ξ ^ 3 - φ ξ := by linarith [hφ.ode ξ]

end IsAllenCahnStandingProfile

private lemma contDiff_two_parts {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧ Continuous (deriv (deriv φ)) := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv] at hφ
  obtain ⟨hd, _, hc1⟩ := hφ
  rw [show ((1 : ℕ∞) : WithTop ℕ∞) = 1 from rfl, contDiff_one_iff_deriv] at hc1
  exact ⟨hd, hc1.1, hc1.2⟩

/-- `allenCahnKink` satisfies `IsAllenCahnStandingProfile`. -/
theorem isAllenCahnStandingProfile_allenCahnKink :
    IsAllenCahnStandingProfile allenCahnKink := by
  refine ⟨contDiff_allenCahnKink.of_le le_top, tendsto_allenCahnKink_atBot,
    tendsto_allenCahnKink_atTop, allenCahnKink_zero, fun ξ ↦ ?_⟩
  rw [secondDeriv_allenCahnKink]
  ring

/-- Along any `C²` solution of `-φ'' + φ^3 - φ = 0`, the equipartition defect
`ξ ↦ (φ'(ξ))² / 2 - (φ(ξ)² - 1)² / 4` takes the same value at any two points `ξ₁, ξ₂ ∈ ℝ`. -/
theorem equipartition_eq_of_allenCahnODE {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hode : ∀ ξ, -deriv (deriv φ) ξ + φ ξ ^ 3 - φ ξ = 0) (ξ₁ ξ₂ : ℝ) :
    deriv φ ξ₁ ^ 2 / 2 - (φ ξ₁ ^ 2 - 1) ^ 2 / 4 =
      deriv φ ξ₂ ^ 2 / 2 - (φ ξ₂ ^ 2 - 1) ^ 2 / 4 := by
  obtain ⟨hd1, hd2, _⟩ := contDiff_two_parts hφ
  let E : ℝ → ℝ := fun ξ ↦ deriv φ ξ ^ 2 / 2 - (φ ξ ^ 2 - 1) ^ 2 / 4
  have hE : ∀ ξ : ℝ, HasDerivAt E 0 ξ := fun ξ ↦ by
    have hkin : HasDerivAt (fun x ↦ deriv φ x ^ 2 / 2)
        (deriv φ ξ * deriv (deriv φ) ξ) ξ := by
      convert (((hd2 ξ).hasDerivAt.pow 2).div_const 2) using 1
      simp [Nat.cast_ofNat]
      ring
    have hpot : HasDerivAt (fun x ↦ (φ x ^ 2 - 1) ^ 2 / 4)
        ((φ ξ ^ 2 - 1) * φ ξ * deriv φ ξ) ξ := by
      convert (((((hd1 ξ).hasDerivAt.pow 2).sub_const 1).pow 2).div_const 4) using 1
      simp [Nat.cast_ofNat]
      ring
    refine (hkin.sub hpot).congr_deriv ?_
    have h2 : deriv (deriv φ) ξ = φ ξ ^ 3 - φ ξ := by linarith [hode ξ]
    rw [h2]
    ring
  exact is_const_of_deriv_eq_zero (fun ξ ↦ (hE ξ).differentiableAt) (fun ξ ↦ (hE ξ).deriv) ξ₁ ξ₂

/-- Along any `C²` solution of `-φ'' + φ^3 - φ = 0`, the equipartition defect
`(φ')² / 2 - (φ² - 1)² / 4` is constant on `ℝ`. -/
theorem equipartition_const_of_allenCahnODE {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hode : ∀ ξ, -deriv (deriv φ) ξ + φ ξ ^ 3 - φ ξ = 0) :
    ∃ c : ℝ, ∀ ξ : ℝ, deriv φ ξ ^ 2 / 2 - (φ ξ ^ 2 - 1) ^ 2 / 4 = c :=
  ⟨deriv φ 0 ^ 2 / 2 - (φ 0 ^ 2 - 1) ^ 2 / 4,
    fun ξ ↦ equipartition_eq_of_allenCahnODE hφ hode ξ 0⟩

private lemma exists_seq_deriv_tendsto_zero_of_atBot {u : ℝ → ℝ} {L : ℝ}
    (hu : Differentiable ℝ u) (hlim : Tendsto u atBot (𝓝 L)) :
    ∃ ξ : ℕ → ℝ, Tendsto ξ atTop atBot ∧ Tendsto (fun n ↦ deriv u (ξ n)) atTop (𝓝 0) := by
  have ha : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hb : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hseq : ∀ n : ℕ, ∃ ξ ∈ Ioo (-((n : ℝ) + 1)) (-(n : ℝ)),
      deriv u ξ = u (-(n : ℝ)) - u (-((n : ℝ) + 1)) := fun n ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u (by linarith : -((n : ℝ) + 1) < -(n : ℝ))
      hu.continuous.continuousOn hu.differentiableOn
    refine ⟨ξ, hξ, ?_⟩
    simpa [show -(n : ℝ) - -((n : ℝ) + 1) = 1 by ring] using hslope
  choose ξ hξ_mem hξ_deriv using hseq
  refine ⟨ξ, tendsto_atBot_mono (fun n ↦ (hξ_mem n).2.le) hb, ?_⟩
  simpa using ((hlim.comp hb).sub (hlim.comp ha)).congr fun n ↦ (hξ_deriv n).symm

private lemma exists_seq_deriv_tendsto_zero_of_atTop {u : ℝ → ℝ} {L : ℝ}
    (hu : Differentiable ℝ u) (hlim : Tendsto u atTop (𝓝 L)) :
    ∃ ξ : ℕ → ℝ, Tendsto ξ atTop atTop ∧ Tendsto (fun n ↦ deriv u (ξ n)) atTop (𝓝 0) := by
  have ha : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hseq : ∀ n : ℕ, ∃ ξ ∈ Ioo ((n : ℝ)) ((n : ℝ) + 1),
      deriv u ξ = u ((n : ℝ) + 1) - u (n : ℝ) := fun n ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u (by linarith : (n : ℝ) < (n : ℝ) + 1)
      hu.continuous.continuousOn hu.differentiableOn
    refine ⟨ξ, hξ, ?_⟩
    simpa [show (n : ℝ) + 1 - (n : ℝ) = 1 by ring] using hslope
  choose ξ hξ_mem hξ_deriv using hseq
  refine ⟨ξ, tendsto_atTop_mono (fun n ↦ (hξ_mem n).1.le) ha, ?_⟩
  simpa using ((hlim.comp hb).sub (hlim.comp ha)).congr fun n ↦ (hξ_deriv n).symm

private lemma equipartition_of_allenCahnODE_aux {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hode : ∀ ξ, -deriv (deriv φ) ξ + φ ξ ^ 3 - φ ξ = 0)
    {seq : ℕ → ℝ} {L : ℝ} (hL : L ^ 2 = 1)
    (hφ_seq : Tendsto (fun n ↦ φ (seq n)) atTop (𝓝 L))
    (hd_seq : Tendsto (fun n ↦ deriv φ (seq n)) atTop (𝓝 0)) (ξ : ℝ) :
    deriv φ ξ ^ 2 / 2 = (φ ξ ^ 2 - 1) ^ 2 / 4 := by
  obtain ⟨c, hc⟩ := equipartition_const_of_allenCahnODE hφ hode
  have hlim_E : Tendsto (fun n ↦ deriv φ (seq n) ^ 2 / 2 - (φ (seq n) ^ 2 - 1) ^ 2 / 4)
      atTop (𝓝 0) := by
    have hkin := (hd_seq.pow 2).div_const 2
    have hpot := (((hφ_seq.pow 2).sub_const 1).pow 2).div_const 4
    have hsub := hkin.sub hpot
    have h0 : (0 : ℝ) ^ 2 / 2 - (L ^ 2 - 1) ^ 2 / 4 = 0 := by rw [hL]; norm_num
    rwa [h0] at hsub
  have hc0 : c = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hc (seq n)).symm)
    hlim_E
  have heq := hc ξ
  linarith

/-- Any `C²` solution of `-φ'' + φ^3 - φ = 0` satisfying `φ(ξ) → -1` as `ξ → -∞` satisfies
pointwise equipartition `φ'(ξ)² / 2 = (φ(ξ)² - 1)² / 4` everywhere on `ℝ`. -/
theorem equipartition_of_allenCahnODE {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hode : ∀ ξ, -deriv (deriv φ) ξ + φ ξ ^ 3 - φ ξ = 0)
    (hbot : Tendsto φ atBot (𝓝 (-1))) (ξ : ℝ) :
    deriv φ ξ ^ 2 / 2 = (φ ξ ^ 2 - 1) ^ 2 / 4 := by
  obtain ⟨hd1, _, _⟩ := contDiff_two_parts hφ
  obtain ⟨seq, hseq_bot, hd_seq⟩ := exists_seq_deriv_tendsto_zero_of_atBot hd1 hbot
  exact equipartition_of_allenCahnODE_aux hφ hode (by norm_num) (hbot.comp hseq_bot) hd_seq ξ

/-- Any `C²` solution of `-φ'' + φ^3 - φ = 0` satisfying `φ(ξ) → 1` as `ξ → +∞` satisfies
pointwise equipartition `φ'(ξ)² / 2 = (φ(ξ)² - 1)² / 4` everywhere on `ℝ`. -/
theorem equipartition_of_allenCahnODE_atTop {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hode : ∀ ξ, -deriv (deriv φ) ξ + φ ξ ^ 3 - φ ξ = 0)
    (htop : Tendsto φ atTop (𝓝 1)) (ξ : ℝ) :
    deriv φ ξ ^ 2 / 2 = (φ ξ ^ 2 - 1) ^ 2 / 4 := by
  obtain ⟨hd1, _, _⟩ := contDiff_two_parts hφ
  obtain ⟨seq, hseq_top, hd_seq⟩ := exists_seq_deriv_tendsto_zero_of_atTop hd1 htop
  exact equipartition_of_allenCahnODE_aux hφ hode (by norm_num) (htop.comp hseq_top) hd_seq ξ

private lemma tendsto_deriv_eq_zero_of_equipartition {φ : ℝ → ℝ} {F : Filter ℝ} {L : ℝ}
    (hL : L ^ 2 = 1) (hφ_lim : Tendsto φ F (𝓝 L))
    (heq : ∀ ξ, deriv φ ξ ^ 2 / 2 = (φ ξ ^ 2 - 1) ^ 2 / 4) :
    Tendsto (deriv φ) F (𝓝 0) := by
  have hsq : Tendsto (fun ξ ↦ deriv φ ξ ^ 2) F (𝓝 0) := by
    have hpot : Tendsto (fun ξ ↦ (φ ξ ^ 2 - 1) ^ 2 / 2) F (𝓝 0) := by
      have h0 : (L ^ 2 - 1) ^ 2 / 2 = (0 : ℝ) := by rw [hL]; norm_num
      simpa [h0] using (((hφ_lim.pow 2).sub_const 1).pow 2).div_const 2
    exact hpot.congr fun ξ ↦ by linarith [heq ξ]
  have hnorm : Tendsto (fun ξ ↦ ‖deriv φ ξ‖) F (𝓝 0) := by
    have hsqrt : Tendsto (fun ξ ↦ Real.sqrt (deriv φ ξ ^ 2)) F (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq
    exact hsqrt.congr fun ξ ↦ by rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Under `ContDiff ℝ 2 φ`, the Allen–Cahn ODE, and `φ → -1` at `-∞`, the derivative satisfies
`deriv φ → 0` at `-∞`. -/
theorem tendsto_deriv_atBot_of_allenCahnODE {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hode : ∀ ξ, -deriv (deriv φ) ξ + φ ξ ^ 3 - φ ξ = 0)
    (hbot : Tendsto φ atBot (𝓝 (-1))) :
    Tendsto (deriv φ) atBot (𝓝 0) :=
  tendsto_deriv_eq_zero_of_equipartition (by norm_num) hbot
    (equipartition_of_allenCahnODE hφ hode hbot)

/-- Under `ContDiff ℝ 2 φ`, the Allen–Cahn ODE, and `φ → 1` at `+∞`, the derivative satisfies
`deriv φ → 0` at `+∞`. -/
theorem tendsto_deriv_atTop_of_allenCahnODE {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hode : ∀ ξ, -deriv (deriv φ) ξ + φ ξ ^ 3 - φ ξ = 0)
    (htop : Tendsto φ atTop (𝓝 1)) :
    Tendsto (deriv φ) atTop (𝓝 0) :=
  tendsto_deriv_eq_zero_of_equipartition (by norm_num) htop
    (equipartition_of_allenCahnODE_atTop hφ hode htop)

private lemma eq_of_allenCahnODE {u v : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hode_u : ∀ ξ, -deriv (deriv u) ξ + u ξ ^ 3 - u ξ = 0)
    (hode_v : ∀ ξ, -deriv (deriv v) ξ + v ξ ^ 3 - v ξ = 0)
    (h0 : u 0 = v 0) (h1 : deriv u 0 = deriv v 0) : u = v := by
  obtain ⟨hu1, hu2, _⟩ := contDiff_two_parts hu
  obtain ⟨hv1, hv2, _⟩ := contDiff_two_parts hv
  ext ξ
  let a : ℝ := min 0 ξ; let b : ℝ := max 0 ξ
  have h0_mem : (0 : ℝ) ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hξ_mem : ξ ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu1.continuous.continuousOn
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv1.continuous.continuousOn
  let M : ℝ := max (max Mu Mv) 0; let K : ℝ := max 1 (3 * M ^ 2 + 1)
  let γ : ℝ → ℝ × ℝ := fun s ↦ (u s - v s, deriv u s - deriv v s)
  let γ' : ℝ → ℝ × ℝ := fun s ↦ (deriv u s - deriv v s, (u s ^ 3 - u s) - (v s ^ 3 - v s))
  have hderiv : ∀ s ∈ Icc a b, HasDerivWithinAt γ (γ' s) (Icc a b) s := fun s _ ↦ by
    have hd2u : HasDerivAt (deriv u) (u s ^ 3 - u s) s := by
      have h2eq : deriv (deriv u) s = u s ^ 3 - u s := by linarith [hode_u s]
      simpa [h2eq] using (hu2 s).hasDerivAt
    have hd2v : HasDerivAt (deriv v) (v s ^ 3 - v s) s := by
      have h2eq : deriv (deriv v) s = v s ^ 3 - v s := by linarith [hode_v s]
      simpa [h2eq] using (hv2 s).hasDerivAt
    exact (((hu1 s).hasDerivAt.sub (hv1 s).hasDerivAt).hasDerivWithinAt).prodMk
      (hd2u.sub hd2v).hasDerivWithinAt
  have hbound : ∀ s ∈ Icc a b, ‖γ' s‖ ≤ K * ‖γ s‖ + 0 := fun s hs ↦ by
    have hus : |u s| ≤ M :=
      (by simpa [Real.norm_eq_abs] using hMu s hs : |u s| ≤ Mu).trans
        ((le_max_left Mu Mv).trans (le_max_left _ _))
    have hvs : |v s| ≤ M :=
      (by simpa [Real.norm_eq_abs] using hMv s hs : |v s| ≤ Mv).trans
        ((le_max_right Mu Mv).trans (le_max_left _ _))
    have hMnn : 0 ≤ M := le_max_right _ _; have hgnn : 0 ≤ ‖γ s‖ := norm_nonneg _
    rw [add_zero, Prod.norm_def]; apply max_le
    · calc ‖(γ' s).1‖ = |deriv u s - deriv v s| := Real.norm_eq_abs _
        _ ≤ 1 * ‖γ s‖ := by rw [one_mul]; exact le_max_right _ _
        _ ≤ K * ‖γ s‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) hgnn
    · change |(u s ^ 3 - u s) - (v s ^ 3 - v s)| ≤ K * ‖γ s‖
      have hfac : (u s ^ 3 - u s) - (v s ^ 3 - v s) =
          (u s - v s) * (u s ^ 2 + u s * v s + v s ^ 2 - 1) := by ring
      have hpoly : |u s ^ 2 + u s * v s + v s ^ 2 - 1| ≤ 3 * M ^ 2 + 1 := by
        calc |u s ^ 2 + u s * v s + v s ^ 2 - 1|
            ≤ |u s ^ 2 + u s * v s + v s ^ 2| + 1 := by
              simpa using abs_sub (u s ^ 2 + u s * v s + v s ^ 2) 1
          _ ≤ (|u s ^ 2| + |u s * v s|) + |v s ^ 2| + 1 :=
              add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl
          _ = |u s| ^ 2 + |u s| * |v s| + |v s| ^ 2 + 1 := by simp only [abs_pow, abs_mul]
          _ ≤ M ^ 2 + M * M + M ^ 2 + 1 := by gcongr
          _ = 3 * M ^ 2 + 1 := by ring
      calc |(u s ^ 3 - u s) - (v s ^ 3 - v s)|
          = |u s - v s| * |u s ^ 2 + u s * v s + v s ^ 2 - 1| := by rw [hfac, abs_mul]
        _ ≤ ‖γ s‖ * (3 * M ^ 2 + 1) := mul_le_mul (le_max_left _ _) hpoly (abs_nonneg _) hgnn
        _ = (3 * M ^ 2 + 1) * ‖γ s‖ := mul_comm _ _
        _ ≤ K * ‖γ s‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hgnn
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (δ := 0) h0_mem hderiv
    (by simp [γ, h0, h1]) hbound ξ hξ_mem
  have hnorm0 : ‖γ ξ‖ = 0 := le_antisymm (by simpa [gronwallBound_ε0] using hgr) (norm_nonneg _)
  have hfst : |u ξ - v ξ| = 0 := le_antisymm
    ((le_max_left |u ξ - v ξ| |deriv u ξ - deriv v ξ|).trans_eq
      (by simpa [γ, Prod.norm_def] using hnorm0)) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hfst)

/-- **Uniqueness of the 1D standing Allen–Cahn profile.** Every `IsAllenCahnStandingProfile φ`
coincides pointwise on `ℝ` with `allenCahnKink`. -/
theorem eq_allenCahnKink_of_isAllenCahnStandingProfile {φ : ℝ → ℝ}
    (hφ : IsAllenCahnStandingProfile φ) : φ = allenCahnKink := by
  have heq0 := equipartition_of_allenCahnODE hφ.contDiff hφ.ode hφ.tendsto_atBot 0
  rw [hφ.eval_zero] at heq0
  have hd_sq : deriv φ 0 ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    rw [div_pow, one_pow, hsq2]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd_sq with hpos | hneg
  · exact eq_of_allenCahnODE hφ.contDiff (contDiff_allenCahnKink.of_le le_top) hφ.ode
      isAllenCahnStandingProfile_allenCahnKink.ode (hφ.eval_zero.trans allenCahnKink_zero.symm)
      (hpos.trans deriv_allenCahnKink_zero.symm)
  · let ψ : ℝ → ℝ := fun ξ ↦ -allenCahnKink ξ
    have hψ_deriv : deriv ψ = fun ξ ↦ -deriv allenCahnKink ξ := funext fun ξ ↦ by
      have hd := (hasDerivAt_allenCahnKink ξ).neg.deriv; rw [← deriv_allenCahnKink] at hd; exact hd
    have hψ_ode : ∀ ξ, -deriv (deriv ψ) ξ + ψ ξ ^ 3 - ψ ξ = 0 := fun ξ ↦ by
      have h2 : deriv (deriv ψ) ξ = -deriv (deriv allenCahnKink) ξ := by
        rw [hψ_deriv]
        have hd := (hasDerivAt_deriv_allenCahnKink ξ).neg.deriv
        rw [← secondDeriv_allenCahnKink] at hd; exact hd
      rw [h2, secondDeriv_allenCahnKink]; simp only [ψ]; ring
    have hφψ : φ = ψ := eq_of_allenCahnODE hφ.contDiff (contDiff_allenCahnKink.of_le le_top).neg
      hφ.ode hψ_ode (by simp [ψ, hφ.eval_zero])
      (by rw [hψ_deriv]; simp only [deriv_allenCahnKink_zero]; exact hneg)
    have h1 : (1 : ℝ) = -1 := tendsto_nhds_unique hφ.tendsto_atTop
      (hφψ ▸ by simpa [ψ] using tendsto_allenCahnKink_atTop.neg)
    norm_num at h1

end EquipartitionAndUniqueness

/-! ### 4. Surface Tension and Linearized Fredholm Orthogonality -/

section SurfaceTensionAndFredholm

/-- The 1D Allen–Cahn surface tension `2 * √2 / 3 = ∫_{-∞}^∞ (φ'(ξ))² dξ`. -/
def allenCahnSurfaceTension : ℝ := 2 * Real.sqrt 2 / 3

/-- Defining equation for `TauCeti.PDE.allenCahnSurfaceTension`. -/
theorem allenCahnSurfaceTension_def : allenCahnSurfaceTension = 2 * Real.sqrt 2 / 3 := rfl

/-- The Allen–Cahn surface tension `2 * √2 / 3` is strictly positive. -/
theorem allenCahnSurfaceTension_pos : 0 < allenCahnSurfaceTension := by
  rw [allenCahnSurfaceTension_def]
  positivity

/-- The derivative `deriv allenCahnKink` is integrable on `ℝ`. -/
theorem integrable_deriv_allenCahnKink : Integrable (deriv allenCahnKink) := by
  refine ((TauCeti.integrable_exp_neg_mul_abs (Real.sqrt_pos.mpr two_pos)).const_mul
      (2 * Real.sqrt 2)).mono' ?_ (.of_forall fun ξ ↦ ?_)
  · rw [show deriv allenCahnKink = fun x ↦ (1 - allenCahnKink x ^ 2) / Real.sqrt 2 from
      funext deriv_allenCahnKink]
    exact ((continuous_const.sub (contDiff_allenCahnKink.continuous.pow 2)).div_const
      _).aestronglyMeasurable
  · simpa [Real.norm_eq_abs, neg_mul] using abs_deriv_allenCahnKink_le ξ

/-- The squared derivative `(deriv allenCahnKink) ^ 2` is integrable on `ℝ`. -/
theorem integrable_deriv_allenCahnKink_sq : Integrable (fun ξ ↦ deriv allenCahnKink ξ ^ 2) := by
  refine ((TauCeti.integrable_exp_neg_mul_abs (Real.sqrt_pos.mpr two_pos)).const_mul 2).mono'
      ?_ (.of_forall fun ξ ↦ ?_)
  · rw [show (fun x ↦ deriv allenCahnKink x ^ 2) =
        fun x ↦ ((1 - allenCahnKink x ^ 2) / Real.sqrt 2) ^ 2 from
      funext fun x ↦ by rw [deriv_allenCahnKink]]
    exact (((continuous_const.sub (contDiff_allenCahnKink.continuous.pow 2)).div_const
      _).pow 2).aestronglyMeasurable
  · have hpos := deriv_allenCahnKink_pos ξ
    have hupper : deriv allenCahnKink ξ ≤ 1 / Real.sqrt 2 := by
      rw [deriv_allenCahnKink]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (sq_nonneg _))
        (Real.sqrt_pos.mpr two_pos).le
    have hdecay : deriv allenCahnKink ξ ≤ 2 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * |ξ|) := by
      simpa [abs_of_pos hpos] using abs_deriv_allenCahnKink_le ξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hmul : deriv allenCahnKink ξ ^ 2 ≤
        (1 / Real.sqrt 2) * (2 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * |ξ|)) := by
      rw [sq]
      exact mul_le_mul hupper hdecay hpos.le (by positivity)
    refine hmul.trans_eq ?_
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hsq]

/-- The second derivative `deriv (deriv allenCahnKink)` is integrable on `ℝ`. -/
theorem integrable_secondDeriv_allenCahnKink :
    Integrable (fun ξ ↦ deriv (deriv allenCahnKink) ξ) := by
  refine ((TauCeti.integrable_exp_neg_mul_abs (Real.sqrt_pos.mpr two_pos)).const_mul 4).mono'
      ?_ (.of_forall fun ξ ↦ ?_)
  · rw [show (fun x ↦ deriv (deriv allenCahnKink) x) =
        fun x ↦ allenCahnKink x ^ 3 - allenCahnKink x from funext secondDeriv_allenCahnKink]
    exact ((contDiff_allenCahnKink.continuous.pow 3).sub
      contDiff_allenCahnKink.continuous).aestronglyMeasurable
  · simpa [Real.norm_eq_abs, neg_mul] using abs_secondDeriv_allenCahnKink_le ξ

/-- **Exact surface tension integral:** `∫ ξ : ℝ, deriv allenCahnKink ξ ^ 2 = 2 * √2 / 3`. -/
theorem integral_deriv_allenCahnKink_sq :
    ∫ ξ : ℝ, deriv allenCahnKink ξ ^ 2 = allenCahnSurfaceTension := by
  let F : ℝ → ℝ := fun ξ ↦ (allenCahnKink ξ - allenCahnKink ξ ^ 3 / 3) / Real.sqrt 2
  have hF : ∀ ξ : ℝ, HasDerivAt F (deriv allenCahnKink ξ ^ 2) ξ := fun ξ ↦ by
    have h1 := hasDerivAt_allenCahnKink ξ
    refine ((h1.sub ((h1.pow 3).div_const 3)).div_const (Real.sqrt 2)).congr_deriv ?_
    rw [deriv_allenCahnKink]; simp only [Nat.cast_ofNat]; ring
  have hbot : Tendsto F atBot (𝓝 (-((2 / 3 : ℝ) / Real.sqrt 2))) := by
    convert ((tendsto_allenCahnKink_atBot.sub
      ((tendsto_allenCahnKink_atBot.pow 3).div_const 3)).div_const (Real.sqrt 2)) using 2
    ring
  have htop : Tendsto F atTop (𝓝 ((2 / 3 : ℝ) / Real.sqrt 2)) := by
    convert ((tendsto_allenCahnKink_atTop.sub
      ((tendsto_allenCahnKink_atTop.pow 3).div_const 3)).div_const (Real.sqrt 2)) using 2
    ring
  rw [integral_of_hasDerivAt_of_tendsto hF integrable_deriv_allenCahnKink_sq hbot htop,
    allenCahnSurfaceTension_def,
    show (2 / 3 : ℝ) / Real.sqrt 2 - -((2 / 3 : ℝ) / Real.sqrt 2) =
      ((4 : ℝ) / Real.sqrt 2) / 3 by ring, four_div_sqrt_two]

/-- Total Modica–Mortola / Ginzburg–Landau energy of the standing Allen–Cahn kink equals
`allenCahnSurfaceTension`. -/
theorem allenCahnEnergy_allenCahnKink :
    ∫ ξ : ℝ, (deriv allenCahnKink ξ ^ 2 / 2 + (allenCahnKink ξ ^ 2 - 1) ^ 2 / 4) =
      allenCahnSurfaceTension := by
  have heq : (fun ξ : ℝ ↦ deriv allenCahnKink ξ ^ 2 / 2 + (allenCahnKink ξ ^ 2 - 1) ^ 2 / 4) =
      fun ξ ↦ deriv allenCahnKink ξ ^ 2 := funext fun ξ ↦ by
    linarith [allenCahnKink_equipartition ξ]
  rw [heq, integral_deriv_allenCahnKink_sq]

private lemma hasDerivAt_linearizedAllenCahn_primitive {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (ξ : ℝ) :
    HasDerivAt
      (fun x ↦ deriv ψ x * deriv allenCahnKink x - ψ x * (allenCahnKink x ^ 3 - allenCahnKink x))
      ((deriv (deriv ψ) ξ - (3 * allenCahnKink ξ ^ 2 - 1) * ψ ξ) * deriv allenCahnKink ξ) ξ := by
  obtain ⟨hd1, hd2, _⟩ := contDiff_two_parts hψ
  have hd_phi : HasDerivAt allenCahnKink (deriv allenCahnKink ξ) ξ := by
    rw [deriv_allenCahnKink]; exact hasDerivAt_allenCahnKink ξ
  have hd_phi2 : HasDerivAt (deriv allenCahnKink) (allenCahnKink ξ ^ 3 - allenCahnKink ξ) ξ :=
    hasDerivAt_deriv_allenCahnKink ξ
  have hd_rhs : HasDerivAt (fun x ↦ allenCahnKink x ^ 3 - allenCahnKink x)
      ((3 * allenCahnKink ξ ^ 2 - 1) * deriv allenCahnKink ξ) ξ := by
    convert ((hd_phi.pow 3).sub hd_phi).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have ht1 := (hd2 ξ).hasDerivAt.mul hd_phi2
  have ht2 := (hd1 ξ).hasDerivAt.mul hd_rhs
  refine (ht1.sub ht2).congr_deriv ?_
  ring

/-- Exact finite-interval integration-by-parts identity for the linearized Allen–Cahn operator
tested against `deriv allenCahnKink`. -/
theorem intervalIntegral_linearizedAllenCahn_mul_deriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (a b : ℝ) :
    ∫ ξ in a..b,
        (deriv (deriv ψ) ξ - (3 * allenCahnKink ξ ^ 2 - 1) * ψ ξ) * deriv allenCahnKink ξ =
      (deriv ψ b * deriv allenCahnKink b - ψ b * (allenCahnKink b ^ 3 - allenCahnKink b)) -
        (deriv ψ a * deriv allenCahnKink a - ψ a * (allenCahnKink a ^ 3 - allenCahnKink a)) := by
  obtain ⟨_, _, hc2⟩ := contDiff_two_parts hψ
  have hcont_kink : Continuous allenCahnKink := contDiff_allenCahnKink.continuous
  have hcont_dkink : Continuous (deriv allenCahnKink) := by
    rw [show deriv allenCahnKink = fun x ↦ (1 - allenCahnKink x ^ 2) / Real.sqrt 2 from
      funext deriv_allenCahnKink]
    exact (continuous_const.sub (hcont_kink.pow 2)).div_const _
  have hcont_int : Continuous fun ξ ↦
      (deriv (deriv ψ) ξ - (3 * allenCahnKink ξ ^ 2 - 1) * ψ ξ) * deriv allenCahnKink ξ :=
    (hc2.sub ((continuous_const.mul (hcont_kink.pow 2) |>.sub continuous_const).mul
      hψ.continuous)).mul hcont_dkink
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ξ _ ↦ hasDerivAt_linearizedAllenCahn_primitive hψ ξ) (hcont_int.intervalIntegrable a b)

/-- Improper-integral Fredholm orthogonality: under vanishing of the boundary terms at `±∞`,
the interval integrals `∫_a^b (ψ'' - (3 φ² - 1) ψ) φ' dξ` converge to `0` as `a → -∞, b → +∞`. -/
theorem tendsto_intervalIntegral_linearizedAllenCahn_mul_deriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (htop₁ : Tendsto (fun ξ ↦ deriv ψ ξ * deriv allenCahnKink ξ) atTop (𝓝 0))
    (hbot₁ : Tendsto (fun ξ ↦ deriv ψ ξ * deriv allenCahnKink ξ) atBot (𝓝 0))
    (htop₂ : Tendsto (fun ξ ↦ ψ ξ * (allenCahnKink ξ ^ 3 - allenCahnKink ξ)) atTop (𝓝 0))
    (hbot₂ : Tendsto (fun ξ ↦ ψ ξ * (allenCahnKink ξ ^ 3 - allenCahnKink ξ)) atBot (𝓝 0)) :
    Tendsto
      (fun p : ℝ × ℝ ↦ ∫ ξ in p.1..p.2,
        (deriv (deriv ψ) ξ - (3 * allenCahnKink ξ ^ 2 - 1) * ψ ξ) * deriv allenCahnKink ξ)
      (atBot ×ˢ atTop) (𝓝 0) := by
  have heq : (fun p : ℝ × ℝ ↦ ∫ ξ in p.1..p.2,
        (deriv (deriv ψ) ξ - (3 * allenCahnKink ξ ^ 2 - 1) * ψ ξ) * deriv allenCahnKink ξ) =
      fun p : ℝ × ℝ ↦
        (deriv ψ p.2 * deriv allenCahnKink p.2 -
          ψ p.2 * (allenCahnKink p.2 ^ 3 - allenCahnKink p.2)) -
        (deriv ψ p.1 * deriv allenCahnKink p.1 -
          ψ p.1 * (allenCahnKink p.1 ^ 3 - allenCahnKink p.1)) :=
    funext fun p ↦ intervalIntegral_linearizedAllenCahn_mul_deriv hψ p.1 p.2
  rw [heq]
  have hGtop : Tendsto
      (fun p : ℝ × ℝ ↦ deriv ψ p.2 * deriv allenCahnKink p.2 -
        ψ p.2 * (allenCahnKink p.2 ^ 3 - allenCahnKink p.2))
      (atBot ×ˢ atTop) (𝓝 0) := by
    simpa using (htop₁.comp tendsto_snd).sub (htop₂.comp tendsto_snd)
  have hGbot : Tendsto
      (fun p : ℝ × ℝ ↦ deriv ψ p.1 * deriv allenCahnKink p.1 -
        ψ p.1 * (allenCahnKink p.1 ^ 3 - allenCahnKink p.1))
      (atBot ×ˢ atTop) (𝓝 0) := by
    simpa using (hbot₁.comp tendsto_fst).sub (hbot₂.comp tendsto_fst)
  simpa using hGtop.sub hGbot

/-- Integrability of `(ψ'' - (3 φ² - 1) ψ) φ'` when `ψ` is `C²` with bounded `ψ` and `ψ''`. -/
theorem integrable_linearizedAllenCahn_mul_deriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hbdd : ∃ C, ∀ ξ, |ψ ξ| ≤ C ∧ |deriv (deriv ψ) ξ| ≤ C) :
    Integrable fun ξ ↦
      (deriv (deriv ψ) ξ - (3 * allenCahnKink ξ ^ 2 - 1) * ψ ξ) * deriv allenCahnKink ξ := by
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨_, _, hc2⟩ := contDiff_two_parts hψ
  have hCnn : 0 ≤ C := (abs_nonneg (ψ 0)).trans (hC 0).1
  have hcont_dkink : Continuous (deriv allenCahnKink) := by
    rw [show deriv allenCahnKink = fun x ↦ (1 - allenCahnKink x ^ 2) / Real.sqrt 2 from
      funext deriv_allenCahnKink]
    exact (continuous_const.sub (contDiff_allenCahnKink.continuous.pow 2)).div_const _
  have hcont_int : Continuous fun ξ ↦
      (deriv (deriv ψ) ξ - (3 * allenCahnKink ξ ^ 2 - 1) * ψ ξ) * deriv allenCahnKink ξ :=
    (hc2.sub ((continuous_const.mul (contDiff_allenCahnKink.continuous.pow 2) |>.sub
      continuous_const).mul hψ.continuous)).mul hcont_dkink
  refine ((TauCeti.integrable_exp_neg_mul_abs (Real.sqrt_pos.mpr two_pos)).const_mul
      (3 * C * (2 * Real.sqrt 2))).mono' hcont_int.aestronglyMeasurable
      (.of_forall fun ξ ↦ ?_)
  have hcoef : |deriv (deriv ψ) ξ - (3 * allenCahnKink ξ ^ 2 - 1) * ψ ξ| ≤ 3 * C := by
    have h3phi : |3 * allenCahnKink ξ ^ 2 - 1| ≤ 2 := by
      have hsq1 : allenCahnKink ξ ^ 2 ≤ 1 := by nlinarith [abs_lt.mp (abs_allenCahnKink_lt_one ξ)]
      have hsq0 : 0 ≤ allenCahnKink ξ ^ 2 := sq_nonneg _
      rw [abs_le]; constructor <;> linarith
    calc |deriv (deriv ψ) ξ - (3 * allenCahnKink ξ ^ 2 - 1) * ψ ξ|
        ≤ |deriv (deriv ψ) ξ| + |3 * allenCahnKink ξ ^ 2 - 1| * |ψ ξ| :=
          (abs_sub _ _).trans_eq (by rw [abs_mul])
      _ ≤ C + 2 * C := add_le_add (hC ξ).2 (mul_le_mul h3phi (hC ξ).1 (abs_nonneg _) zero_le_two)
      _ = 3 * C := by ring
  rw [Real.norm_eq_abs, abs_mul]
  simpa [neg_mul, mul_assoc] using
    mul_le_mul hcoef (abs_deriv_allenCahnKink_le ξ) (abs_nonneg _) (by positivity)

/-- **Linearized Allen–Cahn Fredholm orthogonality:** for any `ψ ∈ C²(ℝ)` whose boundary terms
`ψ' φ'` and `ψ (φ³ - φ)` vanish at `±∞`, the linearized operator `L ψ = ψ'' - (3 φ² - 1) ψ`
is orthogonal to the translation mode `φ'` on `ℝ`. -/
theorem integral_linearizedAllenCahn_mul_deriv_eq_zero {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (htop₁ : Tendsto (fun ξ ↦ deriv ψ ξ * deriv allenCahnKink ξ) atTop (𝓝 0))
    (hbot₁ : Tendsto (fun ξ ↦ deriv ψ ξ * deriv allenCahnKink ξ) atBot (𝓝 0))
    (htop₂ : Tendsto (fun ξ ↦ ψ ξ * (allenCahnKink ξ ^ 3 - allenCahnKink ξ)) atTop (𝓝 0))
    (hbot₂ : Tendsto (fun ξ ↦ ψ ξ * (allenCahnKink ξ ^ 3 - allenCahnKink ξ)) atBot (𝓝 0)) :
    ∫ ξ : ℝ,
      (deriv (deriv ψ) ξ - (3 * allenCahnKink ξ ^ 2 - 1) * ψ ξ) * deriv allenCahnKink ξ = 0 := by
  by_cases hint : Integrable fun ξ ↦
      (deriv (deriv ψ) ξ - (3 * allenCahnKink ξ ^ 2 - 1) * ψ ξ) * deriv allenCahnKink ξ
  · have hbotG : Tendsto
        (fun ξ ↦ deriv ψ ξ * deriv allenCahnKink ξ - ψ ξ * (allenCahnKink ξ ^ 3 - allenCahnKink ξ))
        atBot (𝓝 0) := by
      simpa using hbot₁.sub hbot₂
    have htopG : Tendsto
        (fun ξ ↦ deriv ψ ξ * deriv allenCahnKink ξ - ψ ξ * (allenCahnKink ξ ^ 3 - allenCahnKink ξ))
        atTop (𝓝 0) := by
      simpa using htop₁.sub htop₂
    rw [integral_of_hasDerivAt_of_tendsto
      (hasDerivAt_linearizedAllenCahn_primitive hψ) hint hbotG htopG, sub_self]
  · exact integral_undef hint

/-- Linearized Allen–Cahn Fredholm orthogonality in the sign convention
`-ψ'' + (3 φ² - 1) ψ`. -/
theorem integral_neg_linearizedAllenCahn_mul_deriv_eq_zero {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (htop₁ : Tendsto (fun ξ ↦ deriv ψ ξ * deriv allenCahnKink ξ) atTop (𝓝 0))
    (hbot₁ : Tendsto (fun ξ ↦ deriv ψ ξ * deriv allenCahnKink ξ) atBot (𝓝 0))
    (htop₂ : Tendsto (fun ξ ↦ ψ ξ * (allenCahnKink ξ ^ 3 - allenCahnKink ξ)) atTop (𝓝 0))
    (hbot₂ : Tendsto (fun ξ ↦ ψ ξ * (allenCahnKink ξ ^ 3 - allenCahnKink ξ)) atBot (𝓝 0)) :
    ∫ ξ : ℝ,
      (-(deriv (deriv ψ) ξ) + (3 * allenCahnKink ξ ^ 2 - 1) * ψ ξ) * deriv allenCahnKink ξ =
      0 := by
  have heq : (fun ξ : ℝ ↦
        (-(deriv (deriv ψ) ξ) + (3 * allenCahnKink ξ ^ 2 - 1) * ψ ξ) * deriv allenCahnKink ξ) =
      fun ξ ↦ -((deriv (deriv ψ) ξ - (3 * allenCahnKink ξ ^ 2 - 1) * ψ ξ) *
        deriv allenCahnKink ξ) := funext fun ξ ↦ by ring
  rw [heq, integral_neg,
    integral_linearizedAllenCahn_mul_deriv_eq_zero hψ htop₁ hbot₁ htop₂ hbot₂, neg_zero]

private lemma tendsto_mul_zero_of_abs_le {f g : ℝ → ℝ} {F : Filter ℝ} {C : ℝ}
    (hf : ∀ ξ, |f ξ| ≤ C) (hg : Tendsto g F (𝓝 0)) :
    Tendsto (fun ξ ↦ f ξ * g ξ) F (𝓝 0) := by
  have hC : 0 ≤ C := (abs_nonneg (f 0)).trans (hf 0)
  have hnorm : Tendsto (fun ξ ↦ ‖f ξ * g ξ‖) F (𝓝 0) := by
    have hg' : Tendsto (fun ξ ↦ C * |g ξ|) F (𝓝 0) := by
      simpa using hg.abs.const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg'
      (fun _ ↦ norm_nonneg _) fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hf ξ) (abs_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

private lemma tendsto_allenCahnKink_cube_sub_atTop :
    Tendsto (fun ξ ↦ allenCahnKink ξ ^ 3 - allenCahnKink ξ) atTop (𝓝 0) := by
  simpa using (tendsto_allenCahnKink_atTop.pow 3).sub tendsto_allenCahnKink_atTop

private lemma tendsto_allenCahnKink_cube_sub_atBot :
    Tendsto (fun ξ ↦ allenCahnKink ξ ^ 3 - allenCahnKink ξ) atBot (𝓝 0) := by
  have h0 : ((-1 : ℝ) ^ 3 - (-1 : ℝ)) = 0 := by norm_num
  simpa [h0] using (tendsto_allenCahnKink_atBot.pow 3).sub tendsto_allenCahnKink_atBot

/-- Fredholm orthogonality for any `C²` function `ψ` with globally bounded `ψ` and `deriv ψ`. -/
theorem integral_linearizedAllenCahn_mul_deriv_eq_zero_of_bounded {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hbdd : ∃ C, ∀ ξ, |ψ ξ| ≤ C ∧ |deriv ψ ξ| ≤ C) :
    ∫ ξ : ℝ,
      (deriv (deriv ψ) ξ - (3 * allenCahnKink ξ ^ 2 - 1) * ψ ξ) * deriv allenCahnKink ξ = 0 := by
  obtain ⟨C, hC⟩ := hbdd
  exact integral_linearizedAllenCahn_mul_deriv_eq_zero hψ
    (tendsto_mul_zero_of_abs_le (fun ξ ↦ (hC ξ).2) tendsto_deriv_allenCahnKink_atTop)
    (tendsto_mul_zero_of_abs_le (fun ξ ↦ (hC ξ).2) tendsto_deriv_allenCahnKink_atBot)
    (tendsto_mul_zero_of_abs_le (fun ξ ↦ (hC ξ).1) tendsto_allenCahnKink_cube_sub_atTop)
    (tendsto_mul_zero_of_abs_le (fun ξ ↦ (hC ξ).1) tendsto_allenCahnKink_cube_sub_atBot)

/-- Fredholm orthogonality in the sign convention `-ψ'' + (3 φ² - 1) ψ` for any `C²` function `ψ`
with globally bounded `ψ` and `deriv ψ`. -/
theorem integral_neg_linearizedAllenCahn_mul_deriv_eq_zero_of_bounded {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hbdd : ∃ C, ∀ ξ, |ψ ξ| ≤ C ∧ |deriv ψ ξ| ≤ C) :
    ∫ ξ : ℝ,
      (-(deriv (deriv ψ) ξ) + (3 * allenCahnKink ξ ^ 2 - 1) * ψ ξ) * deriv allenCahnKink ξ =
      0 := by
  obtain ⟨C, hC⟩ := hbdd
  exact integral_neg_linearizedAllenCahn_mul_deriv_eq_zero hψ
    (tendsto_mul_zero_of_abs_le (fun ξ ↦ (hC ξ).2) tendsto_deriv_allenCahnKink_atTop)
    (tendsto_mul_zero_of_abs_le (fun ξ ↦ (hC ξ).2) tendsto_deriv_allenCahnKink_atBot)
    (tendsto_mul_zero_of_abs_le (fun ξ ↦ (hC ξ).1) tendsto_allenCahnKink_cube_sub_atTop)
    (tendsto_mul_zero_of_abs_le (fun ξ ↦ (hC ξ).1) tendsto_allenCahnKink_cube_sub_atBot)

end SurfaceTensionAndFredholm

/-! ### 5. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Negative sharpness witness: `-allenCahnKink` satisfies `C²`, `φ(0) = 0`, and the standing
Allen–Cahn ODE, yet fails `IsAllenCahnStandingProfile` because its boundary limits are inverted. -/
theorem not_isAllenCahnStandingProfile_neg_allenCahnKink :
    ¬ IsAllenCahnStandingProfile (fun ξ ↦ -allenCahnKink ξ) := by
  intro h
  have hlim : Tendsto (fun ξ ↦ -allenCahnKink ξ) atTop (𝓝 (-1)) := by
    simpa using tendsto_allenCahnKink_atTop.neg
  have h1 : (1 : ℝ) = -1 := tendsto_nhds_unique h.tendsto_atTop hlim
  norm_num at h1

/-- Negative sharpness witness: the constant zero profile `φ ≡ 0` is a smooth solution of the
standing Allen–Cahn ODE with `φ(0) = 0` whose conserved equipartition defect equals the nonzero
constant `-1 / 4`, so it violates equipartition. -/
theorem not_equipartition_nonzero_const :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ φ 0 = 0 ∧
      (∀ ξ, -deriv (deriv φ) ξ + φ ξ ^ 3 - φ ξ = 0) ∧
      (∀ ξ, deriv φ ξ ^ 2 / 2 - (φ ξ ^ 2 - 1) ^ 2 / 4 = -(1 / 4)) ∧
      ¬ (∀ ξ, deriv φ ξ ^ 2 / 2 = (φ ξ ^ 2 - 1) ^ 2 / 4) := by
  refine ⟨fun _ ↦ 0, contDiff_const, rfl, fun ξ ↦ ?_, fun ξ ↦ ?_, fun heq ↦ ?_⟩
  · simp [show (fun _ : ℝ ↦ (0 : ℝ)) = Function.const ℝ (0 : ℝ) from rfl]
  · rw [deriv_const]; norm_num
  · have h0 := heq 0
    rw [deriv_const] at h0
    norm_num at h0

/-- Negative witness: the constant zero solution `φ ≡ 0` is not a standing profile. -/
theorem not_isAllenCahnStandingProfile_zero :
    ¬ IsAllenCahnStandingProfile (fun _ ↦ 0) := by
  intro h
  have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique h.tendsto_atTop tendsto_const_nhds
  norm_num at h1

/-- Non-vacuity witness for linearized Fredholm orthogonality: `ψ(ξ) = allenCahnKink ξ + cos ξ` is
`C²` with globally bounded `ψ`, `ψ'`, and `ψ''`, yields an integrable integrand, and satisfies
both `Integrable` and the vanishing Fredholm inner product. -/
theorem allenCahnKink_fredholm_witness :
    let ψ : ℝ → ℝ := fun ξ ↦ allenCahnKink ξ + Real.cos ξ
    ContDiff ℝ 2 ψ ∧
      Integrable (fun ξ ↦
        (deriv (deriv ψ) ξ - (3 * allenCahnKink ξ ^ 2 - 1) * ψ ξ) * deriv allenCahnKink ξ) ∧
      ∫ ξ : ℝ,
        (deriv (deriv ψ) ξ - (3 * allenCahnKink ξ ^ 2 - 1) * ψ ξ) * deriv allenCahnKink ξ = 0 := by
  let ψ : ℝ → ℝ := fun ξ ↦ allenCahnKink ξ + Real.cos ξ
  have hψ_c2 : ContDiff ℝ 2 ψ :=
    (contDiff_allenCahnKink.of_le le_top).add (Real.contDiff_cos.of_le le_top)
  have hψ_d1 : ∀ ξ, deriv ψ ξ = deriv allenCahnKink ξ - Real.sin ξ := fun ξ ↦ by
    have hd := ((hasDerivAt_allenCahnKink ξ).fun_add (Real.hasDerivAt_cos ξ)).deriv
    rw [← deriv_allenCahnKink] at hd
    simpa [ψ, sub_eq_add_neg] using hd
  have hψ_d2 : ∀ ξ, deriv (deriv ψ) ξ = (allenCahnKink ξ ^ 3 - allenCahnKink ξ) - Real.cos ξ :=
    fun ξ ↦ by
      rw [show deriv ψ = fun x ↦ deriv allenCahnKink x - Real.sin x from funext hψ_d1]
      exact ((hasDerivAt_deriv_allenCahnKink ξ).sub (Real.hasDerivAt_sin ξ)).deriv
  have hψ_abs : ∀ ξ, |ψ ξ| ≤ 2 := fun ξ ↦
    (abs_add_le _ _).trans
      ((add_le_add (abs_allenCahnKink_lt_one ξ).le (Real.abs_cos_le_one ξ)).trans_eq
        (by norm_num))
  have hbdd01 : ∃ C, ∀ ξ, |ψ ξ| ≤ C ∧ |deriv ψ ξ| ≤ C := ⟨2, fun ξ ↦ ⟨hψ_abs ξ, by
    have hdk : |deriv allenCahnKink ξ| ≤ 1 := by
      rw [abs_of_pos (deriv_allenCahnKink_pos ξ), deriv_allenCahnKink]
      have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact (div_le_one (Real.sqrt_pos.mpr two_pos)).mpr ((sub_le_self 1 (sq_nonneg _)).trans hsqrt)
    rw [hψ_d1]
    exact (abs_sub _ _).trans ((add_le_add hdk (Real.abs_sin_le_one ξ)).trans_eq (by norm_num))⟩⟩
  have hbdd02 : ∃ C, ∀ ξ, |ψ ξ| ≤ C ∧ |deriv (deriv ψ) ξ| ≤ C :=
    ⟨3, fun ξ ↦ ⟨(hψ_abs ξ).trans (by norm_num), by
      have hcube : |allenCahnKink ξ ^ 3 - allenCahnKink ξ| ≤ 2 := by
        calc |allenCahnKink ξ ^ 3 - allenCahnKink ξ|
            ≤ |allenCahnKink ξ| ^ 3 + |allenCahnKink ξ| :=
              (abs_sub _ _).trans_eq (by rw [abs_pow])
          _ ≤ 1 + 1 := add_le_add (pow_le_one₀ (abs_nonneg _) (abs_allenCahnKink_lt_one ξ).le)
              (abs_allenCahnKink_lt_one ξ).le
          _ = 2 := by norm_num
      rw [hψ_d2]
      exact (abs_sub _ _).trans
        ((add_le_add hcube (Real.abs_cos_le_one ξ)).trans_eq (by norm_num))⟩⟩
  exact ⟨hψ_c2, integrable_linearizedAllenCahn_mul_deriv hψ_c2 hbdd02,
    integral_linearizedAllenCahn_mul_deriv_eq_zero_of_bounded hψ_c2 hbdd01⟩

end Witnesses

end TauCeti.PDE

end
