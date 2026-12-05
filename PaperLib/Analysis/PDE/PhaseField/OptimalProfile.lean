/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.MeasureTheory.Integral.Cosh
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Optimal Heteroclinic Profile and Linearized Allen–Cahn Operator

Standard quartic double-well potential `W(r) = (r ^ 2 - 1) ^ 2 / 4`, its exact polynomial Taylor
identities and third-order asymptotic expansions as `ε → 0⁺`, the optimal heteroclinic profile
`q(z) = tanh (z / √2)` solving `q'' = W'(q)`, its equipartition and exact integrals (surface
tension `σ = ∫ (q') ^ 2 = 2 √2 / 3` and the Willmore weight integral), ODE uniqueness via energy
conservation and Grönwall comparison, and kernel rigidity for `L u = -u'' + W''(q) u` and
`L (L u)`.

## Main declarations

* Double-well potential and Taylor expansions: `PhaseField.doubleWell`,
  `PhaseField.doubleWellDeriv`, `PhaseField.doubleWellDeriv2`, `PhaseField.doubleWellDeriv3`,
  `PhaseField.doubleWellDeriv4`, `PhaseField.doubleWell_nonneg`,
  `PhaseField.doubleWell_eq_zero_iff`, `PhaseField.hasDerivAt_doubleWell`,
  `PhaseField.contDiff_doubleWell`, `PhaseField.doubleWell_add`,
  `PhaseField.doubleWellDeriv_add`, `PhaseField.doubleWellDeriv2_add`,
  `PhaseField.doubleWell_expansion_isBigO`, `PhaseField.doubleWellDeriv_expansion_isBigO`,
  `PhaseField.doubleWellDeriv2_expansion_isBigO`.
* Optimal profile and ODEs: `PhaseField.optimalProfile`, `PhaseField.optimalProfileDeriv`,
  `PhaseField.optimalProfileDeriv2`, `PhaseField.optimalProfileDeriv3`,
  `PhaseField.abs_optimalProfile_lt_one`, `PhaseField.tendsto_optimalProfile_atTop`,
  `PhaseField.tendsto_optimalProfile_atBot`, `PhaseField.optimalProfileDeriv_pos`,
  `PhaseField.optimalProfileDeriv_eq_inv_cosh_sq`, `PhaseField.optimalProfile_ode`,
  `PhaseField.optimalProfile_deriv_ode`, `PhaseField.half_optimalProfileDeriv_sq_eq_doubleWell`,
  `PhaseField.ginzburgLandauProfile_eq_deriv_sq`.
* Decay, integrability, and exact integrals: `PhaseField.optimalProfileDeriv_le_exp`,
  `PhaseField.optimalProfileDeriv_sq_mul_decay`,
  `PhaseField.mul_optimalProfileDeriv2_deriv_decay`, `PhaseField.integrable_optimalProfileDeriv_sq`,
  `PhaseField.integrable_mul_optimalProfileDeriv2_deriv`, `PhaseField.integrable_willmoreWeight`,
  `PhaseField.surfaceTensionConst`, `PhaseField.surfaceTensionConst_eq`,
  `PhaseField.surfaceTensionConst_pos`, `PhaseField.integral_mul_optimalProfileDeriv2_deriv`,
  `PhaseField.integral_willmoreWeight`.
* ODE uniqueness and linearized operator: `PhaseField.linearizedAllenCahnOp`,
  `PhaseField.linearizedAllenCahnOp_optimalProfileDeriv`, `PhaseField.wangProfile`,
  `PhaseField.linearizedAllenCahnOp_wangProfile`,
  `PhaseField.deriv_eq_zero_of_second_deriv_eq_zero_of_bdd`,
  `PhaseField.eq_zero_of_second_deriv_eq_zero_of_tendsto`,
  `PhaseField.deriv_eq_zero_of_weighted_deriv_zero`, `PhaseField.eq_zero_of_weighted_deriv_zero`,
  `PhaseField.eq_optimalProfile_of_ode`,
  `PhaseField.eq_const_mul_optimalProfileDeriv_of_linearized_eq_zero`,
  `PhaseField.eq_zero_of_linearized_eq_zero_of_zero`,
  `PhaseField.eq_zero_of_iterated_linearized_eq_zero`.
* Witnesses: `PhaseField.optimalProfile_witness`, `PhaseField.wangProfile_witness`,
  `PhaseField.optimalProfileDeriv_linearized_sharpness`,
  `PhaseField.doubleWell_optimalProfile_zero_ne_deriv_sq`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set Topology

namespace PhaseField

/-! ### Section 1: Standard quartic double-well potential and Taylor identities -/

/-- The standard symmetric quartic double-well potential `W(r) = (r ^ 2 - 1) ^ 2 / 4`. -/
noncomputable def doubleWell (r : ℝ) : ℝ := (r ^ 2 - 1) ^ 2 / 4

theorem doubleWell_def (r : ℝ) : doubleWell r = (r ^ 2 - 1) ^ 2 / 4 := rfl

/-- The quartic double-well potential is everywhere nonnegative. -/
theorem doubleWell_nonneg (r : ℝ) : 0 ≤ doubleWell r := by rw [doubleWell_def]; positivity

/-- The quartic double-well potential vanishes precisely at `r = ±1`. -/
@[simp, grind =]
theorem doubleWell_eq_zero_iff (r : ℝ) : doubleWell r = 0 ↔ r = 1 ∨ r = -1 := by
  rw [doubleWell_def, div_eq_zero_iff]
  refine ⟨fun h ↦ h.elim (fun h1 ↦ sq_eq_one_iff.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp h1)))
    (by norm_num), ?_⟩
  rintro (rfl | rfl) <;> norm_num

@[simp, grind =] theorem doubleWell_neg (r : ℝ) : doubleWell (-r) = doubleWell r := by
  rw [doubleWell_def, doubleWell_def]; ring

/-- First derivative `W'(r) = r * (r ^ 2 - 1)` of `PhaseField.doubleWell`. -/
noncomputable def doubleWellDeriv (r : ℝ) : ℝ := r * (r ^ 2 - 1)

theorem doubleWellDeriv_def (r : ℝ) : doubleWellDeriv r = r * (r ^ 2 - 1) := rfl

@[simp, grind =] theorem doubleWellDeriv_neg (r : ℝ) :
    doubleWellDeriv (-r) = -doubleWellDeriv r := by
  rw [doubleWellDeriv_def, doubleWellDeriv_def]; ring

/-- Second derivative `W''(r) = 3 * r ^ 2 - 1` of `PhaseField.doubleWell`. -/
noncomputable def doubleWellDeriv2 (r : ℝ) : ℝ := 3 * r ^ 2 - 1

theorem doubleWellDeriv2_def (r : ℝ) : doubleWellDeriv2 r = 3 * r ^ 2 - 1 := rfl

@[simp, grind =] theorem doubleWellDeriv2_neg (r : ℝ) :
    doubleWellDeriv2 (-r) = doubleWellDeriv2 r := by
  rw [doubleWellDeriv2_def, doubleWellDeriv2_def]; ring

/-- Third derivative `W'''(r) = 6 * r` of `PhaseField.doubleWell`. -/
noncomputable def doubleWellDeriv3 (r : ℝ) : ℝ := 6 * r

theorem doubleWellDeriv3_def (r : ℝ) : doubleWellDeriv3 r = 6 * r := rfl

/-- Fourth derivative `W''''(r) = 6` of `PhaseField.doubleWell`. -/
noncomputable def doubleWellDeriv4 (_ : ℝ) : ℝ := 6

theorem doubleWellDeriv4_def (r : ℝ) : doubleWellDeriv4 r = 6 := rfl

/-- `PhaseField.doubleWell` has derivative `doubleWellDeriv r` at every `r : ℝ`. -/
theorem hasDerivAt_doubleWell (r : ℝ) : HasDerivAt doubleWell (doubleWellDeriv r) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).sub_const (1 : ℝ)
  exact ((h1.fun_pow 2).div_const 4).congr_deriv (by rw [doubleWellDeriv_def]; ring)

/-- `PhaseField.doubleWellDeriv` has derivative `doubleWellDeriv2 r` at every `r : ℝ`. -/
theorem hasDerivAt_doubleWellDeriv (r : ℝ) :
    HasDerivAt doubleWellDeriv (doubleWellDeriv2 r) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).sub_const (1 : ℝ)
  exact ((hasDerivAt_id' r).fun_mul h1).congr_deriv (by rw [doubleWellDeriv2_def]; ring)

/-- `PhaseField.doubleWellDeriv2` has derivative `doubleWellDeriv3 r` at every `r : ℝ`. -/
theorem hasDerivAt_doubleWellDeriv2 (r : ℝ) :
    HasDerivAt doubleWellDeriv2 (doubleWellDeriv3 r) r :=
  (((hasDerivAt_pow 2 r).const_mul (3 : ℝ)).sub_const (1 : ℝ)).congr_deriv
    (by rw [doubleWellDeriv3_def]; norm_num; ring)

/-- `PhaseField.doubleWellDeriv3` has derivative `doubleWellDeriv4 r` at every `r : ℝ`. -/
theorem hasDerivAt_doubleWellDeriv3 (r : ℝ) :
    HasDerivAt doubleWellDeriv3 (doubleWellDeriv4 r) r :=
  ((hasDerivAt_id' r).const_mul (6 : ℝ)).congr_deriv (by rw [doubleWellDeriv4_def]; ring)

/-- `PhaseField.doubleWellDeriv4` has derivative `0` at every `r : ℝ`. -/
theorem hasDerivAt_doubleWellDeriv4 (r : ℝ) : HasDerivAt doubleWellDeriv4 0 r :=
  hasDerivAt_const r (6 : ℝ)

@[simp, grind =] theorem deriv_doubleWell (r : ℝ) : deriv doubleWell r = doubleWellDeriv r :=
  (hasDerivAt_doubleWell r).deriv

@[simp, grind =] theorem deriv_doubleWellDeriv (r : ℝ) :
    deriv doubleWellDeriv r = doubleWellDeriv2 r := (hasDerivAt_doubleWellDeriv r).deriv

@[simp, grind =] theorem deriv_doubleWellDeriv2 (r : ℝ) :
    deriv doubleWellDeriv2 r = doubleWellDeriv3 r := (hasDerivAt_doubleWellDeriv2 r).deriv

@[simp, grind =] theorem deriv_doubleWellDeriv3 (r : ℝ) :
    deriv doubleWellDeriv3 r = doubleWellDeriv4 r := (hasDerivAt_doubleWellDeriv3 r).deriv

@[simp, grind =] theorem deriv_doubleWellDeriv4 (r : ℝ) : deriv doubleWellDeriv4 r = 0 :=
  (hasDerivAt_doubleWellDeriv4 r).deriv

/-- `PhaseField.doubleWell` is smooth of arbitrary order. -/
@[fun_prop] theorem contDiff_doubleWell {n : WithTop ℕ∞} : ContDiff ℝ n doubleWell := by
  rw [show doubleWell = fun r : ℝ ↦ (r ^ 2 - 1) ^ 2 / 4 from funext doubleWell_def]; fun_prop

@[fun_prop] theorem contDiff_doubleWellDeriv {n : WithTop ℕ∞} : ContDiff ℝ n doubleWellDeriv := by
  rw [show doubleWellDeriv = fun r : ℝ ↦ r * (r ^ 2 - 1) from funext doubleWellDeriv_def]
  fun_prop

@[fun_prop] theorem contDiff_doubleWellDeriv2 {n : WithTop ℕ∞} : ContDiff ℝ n doubleWellDeriv2 := by
  rw [show doubleWellDeriv2 = fun r : ℝ ↦ 3 * r ^ 2 - 1 from funext doubleWellDeriv2_def]
  fun_prop

/-- Exact fourth-order polynomial Taylor identity for `PhaseField.doubleWell`. -/
theorem doubleWell_add (r h : ℝ) :
    doubleWell (r + h) =
      doubleWell r + doubleWellDeriv r * h + (1 / 2) * doubleWellDeriv2 r * h ^ 2 +
        (1 / 6) * doubleWellDeriv3 r * h ^ 3 + (1 / 24) * doubleWellDeriv4 r * h ^ 4 := by
  rw [doubleWell_def, doubleWell_def, doubleWellDeriv_def, doubleWellDeriv2_def,
    doubleWellDeriv3_def, doubleWellDeriv4_def]; ring

/-- Exact third-order polynomial Taylor identity for `PhaseField.doubleWellDeriv`. -/
theorem doubleWellDeriv_add (r h : ℝ) :
    doubleWellDeriv (r + h) =
      doubleWellDeriv r + doubleWellDeriv2 r * h + (1 / 2) * doubleWellDeriv3 r * h ^ 2 +
        (1 / 6) * doubleWellDeriv4 r * h ^ 3 := by
  rw [doubleWellDeriv_def, doubleWellDeriv_def, doubleWellDeriv2_def, doubleWellDeriv3_def,
    doubleWellDeriv4_def]; ring

/-- Exact second-order polynomial Taylor identity for `PhaseField.doubleWellDeriv2`. -/
theorem doubleWellDeriv2_add (r h : ℝ) :
    doubleWellDeriv2 (r + h) =
      doubleWellDeriv2 r + doubleWellDeriv3 r * h + (1 / 2) * doubleWellDeriv4 r * h ^ 2 := by
  rw [doubleWellDeriv2_def, doubleWellDeriv2_def, doubleWellDeriv3_def, doubleWellDeriv4_def]; ring

private lemma isBigO_pow_le_nhdsGT_zero {m n : ℕ} (hmn : m ≤ n) :
    (fun ε : ℝ ↦ ε ^ n) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ m) := by
  rw [isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hε.1 n),
    abs_of_pos (pow_pos hε.1 m)]
  exact pow_le_pow_of_le_one hε.1.le hε.2.le hmn

private lemma poly_expansion_isBigO {u f : ℝ → ℝ} {r₀ r₁ r₂ c₀ c₁ c₂ c₃ c₄ : ℝ}
    (hu : (fun ε ↦ u ε - (r₀ + ε * r₁ + ε ^ 2 * r₂)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3))
    (hpoly : ∀ h, f (r₀ + h) = c₀ + c₁ * h + (1 / 2) * c₂ * h ^ 2 +
      (1 / 6) * c₃ * h ^ 3 + (1 / 24) * c₄ * h ^ 4) :
    (fun ε ↦ f (u ε) - (c₀ + ε * (c₁ * r₁) + ε ^ 2 * (c₁ * r₂ + (1 / 2) * c₂ * r₁ ^ 2)))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) := by
  set rem : ℝ → ℝ := fun ε ↦ u ε - (r₀ + ε * r₁ + ε ^ 2 * r₂)
  have h_eq : ∀ ε, u ε - r₀ = r₁ * ε + (r₂ * ε ^ 2 + rem ε) := fun ε ↦ by dsimp only [rem]; ring
  have h1 : (fun ε : ℝ ↦ ε ^ 1) = fun ε ↦ ε := funext pow_one
  have htail : (fun ε ↦ r₂ * ε ^ 2 + rem ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
    ((isBigO_refl _ _).const_mul_left r₂).add
      (hu.trans (isBigO_pow_le_nhdsGT_zero (by decide : 2 ≤ 3)))
  have hh1 : (fun ε ↦ u ε - r₀) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
    (((isBigO_refl _ _).const_mul_left r₁).add
      (htail.trans (h1 ▸ isBigO_pow_le_nhdsGT_zero (by decide : 1 ≤ 2)))).congr'
      (Eventually.of_forall fun ε ↦ (h_eq ε).symm) EventuallyEq.rfl
  have hsq : (fun ε ↦ (u ε - r₀) ^ 2 - ε ^ 2 * r₁ ^ 2) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) := by
    have hcross : (fun ε ↦ (2 * r₁ * ε) * (r₂ * ε ^ 2 + rem ε)) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε ^ 3) := by
      simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using
        ((isBigO_refl _ _).const_mul_left (2 * r₁)).mul htail
    have htsq : (fun ε ↦ (r₂ * ε ^ 2 + rem ε) ^ 2) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) :=
      (by simpa [sq, pow_succ, mul_assoc] using htail.mul htail :
        (fun ε ↦ (r₂ * ε ^ 2 + rem ε) ^ 2) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 4)).trans
        (isBigO_pow_le_nhdsGT_zero (by decide : 3 ≤ 4))
    exact (hcross.add htsq).congr' (Eventually.of_forall fun ε ↦ by dsimp only; rw [h_eq ε]; ring)
      EventuallyEq.rfl
  have hcube : (fun ε ↦ (u ε - r₀) ^ 3) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) := by
    simpa [pow_succ, mul_assoc] using (hh1.mul hh1).mul hh1
  have hfour : (fun ε ↦ (u ε - r₀) ^ 4) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) :=
    (by simpa [pow_succ, mul_assoc] using hcube.mul hh1 :
      (fun ε ↦ (u ε - r₀) ^ 4) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 4)).trans
      (isBigO_pow_le_nhdsGT_zero (by decide : 3 ≤ 4))
  refine ((((hu.const_mul_left c₁).add (hsq.const_mul_left ((1 / 2) * c₂))).add
    (hcube.const_mul_left ((1 / 6) * c₃))).add (hfour.const_mul_left ((1 / 24) * c₄))).congr'
    (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only; have h := hpoly (u ε - r₀); rw [add_sub_cancel] at h; rw [h]; ring

/-- Third-order asymptotic Taylor expansion of `PhaseField.doubleWell` as `ε → 0⁺`. -/
theorem doubleWell_expansion_isBigO {u : ℝ → ℝ} {r₀ r₁ r₂ : ℝ}
    (hu : (fun ε ↦ u ε - (r₀ + ε * r₁ + ε ^ 2 * r₂)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3)) :
    (fun ε ↦ doubleWell (u ε) - (doubleWell r₀ + ε * (doubleWellDeriv r₀ * r₁) +
        ε ^ 2 * (doubleWellDeriv r₀ * r₂ + (1 / 2) * doubleWellDeriv2 r₀ * r₁ ^ 2)))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) :=
  poly_expansion_isBigO hu (doubleWell_add r₀)

/-- Third-order asymptotic Taylor expansion of `PhaseField.doubleWellDeriv` as `ε → 0⁺`. -/
theorem doubleWellDeriv_expansion_isBigO {u : ℝ → ℝ} {r₀ r₁ r₂ : ℝ}
    (hu : (fun ε ↦ u ε - (r₀ + ε * r₁ + ε ^ 2 * r₂)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3)) :
    (fun ε ↦ doubleWellDeriv (u ε) - (doubleWellDeriv r₀ + ε * (doubleWellDeriv2 r₀ * r₁) +
        ε ^ 2 * (doubleWellDeriv2 r₀ * r₂ + (1 / 2) * doubleWellDeriv3 r₀ * r₁ ^ 2)))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) :=
  poly_expansion_isBigO (c₃ := doubleWellDeriv4 r₀) (c₄ := 0) hu fun h ↦ by
    rw [doubleWellDeriv_add]; ring

/-- Third-order asymptotic Taylor expansion of `PhaseField.doubleWellDeriv2` as `ε → 0⁺`. -/
theorem doubleWellDeriv2_expansion_isBigO {u : ℝ → ℝ} {r₀ r₁ r₂ : ℝ}
    (hu : (fun ε ↦ u ε - (r₀ + ε * r₁ + ε ^ 2 * r₂)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3)) :
    (fun ε ↦ doubleWellDeriv2 (u ε) - (doubleWellDeriv2 r₀ + ε * (doubleWellDeriv3 r₀ * r₁) +
        ε ^ 2 * (doubleWellDeriv3 r₀ * r₂ + (1 / 2) * doubleWellDeriv4 r₀ * r₁ ^ 2)))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) :=
  poly_expansion_isBigO (c₃ := 0) (c₄ := 0) hu fun h ↦ by rw [doubleWellDeriv2_add]; ring

/-! ### Section 2: Optimal heteroclinic profile, derivatives, ODEs, and equipartition -/

/-- The optimal heteroclinic profile `q(z) = tanh (z / √2)` connecting `-1` to `1`. -/
noncomputable def optimalProfile (z : ℝ) : ℝ := Real.tanh (z / Real.sqrt 2)

theorem optimalProfile_def (z : ℝ) : optimalProfile z = Real.tanh (z / Real.sqrt 2) := rfl

@[simp, grind =] theorem optimalProfile_zero : optimalProfile 0 = 0 := by
  rw [optimalProfile_def, zero_div, Real.tanh_zero]

@[simp, grind =] theorem optimalProfile_neg (z : ℝ) : optimalProfile (-z) = -optimalProfile z := by
  rw [optimalProfile_def, optimalProfile_def, neg_div, Real.tanh_neg]

/-- `PhaseField.optimalProfile` takes values strictly inside `(-1, 1)`. -/
theorem abs_optimalProfile_lt_one (z : ℝ) : |optimalProfile z| < 1 :=
  abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- `PhaseField.optimalProfile` is smooth of arbitrary order. -/
@[fun_prop] theorem contDiff_optimalProfile {n : WithTop ℕ∞} : ContDiff ℝ n optimalProfile := by
  rw [show optimalProfile = fun z : ℝ ↦ Real.tanh (z / Real.sqrt 2) from funext optimalProfile_def]
  exact Real.contDiff_tanh.comp (contDiff_id.div_const _)

/-- `PhaseField.optimalProfile` tends to `1` as `z → +∞`. -/
theorem tendsto_optimalProfile_atTop : Tendsto optimalProfile atTop (𝓝 1) :=
  Real.tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const (Real.sqrt_pos.mpr zero_lt_two))

/-- `PhaseField.optimalProfile` tends to `-1` as `z → -∞`. -/
theorem tendsto_optimalProfile_atBot : Tendsto optimalProfile atBot (𝓝 (-1)) :=
  ((tendsto_optimalProfile_atTop.comp tendsto_neg_atBot_atTop).neg).congr fun z ↦ by
    simp [optimalProfile_neg]

/-- First derivative `q'(z) = (1 - q(z) ^ 2) / √2` of `PhaseField.optimalProfile`. -/
noncomputable def optimalProfileDeriv (z : ℝ) : ℝ := (1 - optimalProfile z ^ 2) / Real.sqrt 2

theorem optimalProfileDeriv_def (z : ℝ) :
    optimalProfileDeriv z = (1 - optimalProfile z ^ 2) / Real.sqrt 2 := rfl

/-- Hyperbolic-secant expression `q'(z) = 1 / (√2 * cosh (z / √2) ^ 2)`. -/
theorem optimalProfileDeriv_eq_inv_cosh_sq (z : ℝ) :
    optimalProfileDeriv z = 1 / (Real.sqrt 2 * Real.cosh (z / Real.sqrt 2) ^ 2) := by
  rw [optimalProfileDeriv_def, optimalProfile_def, Real.one_sub_tanh_sq, div_div, mul_comm]

/-- `PhaseField.optimalProfileDeriv` is strictly positive everywhere. -/
theorem optimalProfileDeriv_pos (z : ℝ) : 0 < optimalProfileDeriv z := by
  rw [optimalProfileDeriv_eq_inv_cosh_sq]
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have : 0 < Real.cosh (z / Real.sqrt 2) ^ 2 := sq_pos_of_pos (Real.cosh_pos _)
  positivity

@[simp, grind =] theorem optimalProfileDeriv_zero : optimalProfileDeriv 0 = 1 / Real.sqrt 2 := by
  simp [optimalProfileDeriv_def]

@[simp, grind =] theorem optimalProfileDeriv_neg (z : ℝ) :
    optimalProfileDeriv (-z) = optimalProfileDeriv z := by simp [optimalProfileDeriv_def]

@[fun_prop] theorem contDiff_optimalProfileDeriv {n : WithTop ℕ∞} :
    ContDiff ℝ n optimalProfileDeriv := by
  rw [show optimalProfileDeriv = fun z ↦ (1 - optimalProfile z ^ 2) / Real.sqrt 2 from
    funext optimalProfileDeriv_def]
  exact (contDiff_const.sub (contDiff_optimalProfile.pow 2)).div_const _

/-- Second derivative `q''(z) = -(q(z) * (1 - q(z) ^ 2))` of `PhaseField.optimalProfile`. -/
noncomputable def optimalProfileDeriv2 (z : ℝ) : ℝ :=
  -(optimalProfile z * (1 - optimalProfile z ^ 2))

theorem optimalProfileDeriv2_def (z : ℝ) :
    optimalProfileDeriv2 z = -(optimalProfile z * (1 - optimalProfile z ^ 2)) := rfl

@[simp, grind =] theorem optimalProfileDeriv2_zero : optimalProfileDeriv2 0 = 0 := by
  simp [optimalProfileDeriv2_def]

@[simp, grind =] theorem optimalProfileDeriv2_neg (z : ℝ) :
    optimalProfileDeriv2 (-z) = -optimalProfileDeriv2 z := by
  rw [optimalProfileDeriv2_def, optimalProfileDeriv2_def, optimalProfile_neg]; ring

@[fun_prop] theorem contDiff_optimalProfileDeriv2 {n : WithTop ℕ∞} :
    ContDiff ℝ n optimalProfileDeriv2 := by
  rw [show optimalProfileDeriv2 = fun z ↦ -(optimalProfile z * (1 - optimalProfile z ^ 2)) from
    funext optimalProfileDeriv2_def]
  exact (contDiff_optimalProfile.mul (contDiff_const.sub (contDiff_optimalProfile.pow 2))).neg

/-- Third derivative `q'''(z) = W''(q(z)) * q'(z)` of `PhaseField.optimalProfile`. -/
noncomputable def optimalProfileDeriv3 (z : ℝ) : ℝ :=
  doubleWellDeriv2 (optimalProfile z) * optimalProfileDeriv z

theorem optimalProfileDeriv3_def (z : ℝ) :
    optimalProfileDeriv3 z = doubleWellDeriv2 (optimalProfile z) * optimalProfileDeriv z := rfl

@[fun_prop] theorem contDiff_optimalProfileDeriv3 {n : WithTop ℕ∞} :
    ContDiff ℝ n optimalProfileDeriv3 := by
  rw [show optimalProfileDeriv3 =
    fun z ↦ doubleWellDeriv2 (optimalProfile z) * optimalProfileDeriv z from
    funext optimalProfileDeriv3_def]
  exact (contDiff_doubleWellDeriv2.comp contDiff_optimalProfile).mul contDiff_optimalProfileDeriv

/-- `PhaseField.optimalProfile` has derivative `optimalProfileDeriv z` at every `z : ℝ`. -/
theorem hasDerivAt_optimalProfile (z : ℝ) :
    HasDerivAt optimalProfile (optimalProfileDeriv z) z :=
  ((Real.hasDerivAt_tanh (z / Real.sqrt 2)).comp z
    ((hasDerivAt_id' z).div_const (Real.sqrt 2))).congr_deriv
    (by rw [optimalProfileDeriv_eq_inv_cosh_sq]; ring)

@[simp, grind =] theorem deriv_optimalProfile (z : ℝ) :
    deriv optimalProfile z = optimalProfileDeriv z := (hasDerivAt_optimalProfile z).deriv

/-- `PhaseField.optimalProfileDeriv` has derivative `optimalProfileDeriv2 z` at every `z : ℝ`. -/
theorem hasDerivAt_optimalProfileDeriv (z : ℝ) :
    HasDerivAt optimalProfileDeriv (optimalProfileDeriv2 z) z := by
  have hsq : HasDerivAt (fun t : ℝ ↦ 1 - optimalProfile t ^ 2)
      (-(2 * optimalProfile z * optimalProfileDeriv z)) z :=
    (((hasDerivAt_optimalProfile z).fun_pow 2).const_sub (1 : ℝ)).congr_deriv (by ring)
  refine (hsq.div_const (Real.sqrt 2)).congr_deriv ?_
  rw [optimalProfileDeriv_def, optimalProfileDeriv2_def]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; rw [Real.sq_sqrt zero_le_two]; ring

@[simp, grind =] theorem deriv_optimalProfileDeriv (z : ℝ) :
    deriv optimalProfileDeriv z = optimalProfileDeriv2 z := (hasDerivAt_optimalProfileDeriv z).deriv

/-- The optimal profile solves the Allen–Cahn profile ODE `q''(z) = W'(q(z))`. -/
theorem optimalProfile_ode (z : ℝ) :
    optimalProfileDeriv2 z = doubleWellDeriv (optimalProfile z) := by
  rw [optimalProfileDeriv2_def, doubleWellDeriv_def]; ring

/-- `PhaseField.optimalProfileDeriv2` has derivative `optimalProfileDeriv3 z` at every `z : ℝ`. -/
theorem hasDerivAt_optimalProfileDeriv2 (z : ℝ) :
    HasDerivAt optimalProfileDeriv2 (optimalProfileDeriv3 z) z := by
  rw [show optimalProfileDeriv2 = fun t ↦ doubleWellDeriv (optimalProfile t) from
    funext optimalProfile_ode, optimalProfileDeriv3_def]
  exact (hasDerivAt_doubleWellDeriv (optimalProfile z)).comp z (hasDerivAt_optimalProfile z)

@[simp, grind =] theorem deriv_optimalProfileDeriv2 (z : ℝ) :
    deriv optimalProfileDeriv2 z = optimalProfileDeriv3 z :=
  (hasDerivAt_optimalProfileDeriv2 z).deriv

/-- Differentiated profile ODE `q'''(z) = W''(q(z)) * q'(z)`. -/
theorem optimalProfile_deriv_ode (z : ℝ) :
    optimalProfileDeriv3 z = doubleWellDeriv2 (optimalProfile z) * optimalProfileDeriv z := rfl

/-- Pointwise equipartition of kinetic and potential energies: `(q'(z)) ^ 2 / 2 = W(q(z))`. -/
theorem half_optimalProfileDeriv_sq_eq_doubleWell (z : ℝ) :
    optimalProfileDeriv z ^ 2 / 2 = doubleWell (optimalProfile z) := by
  rw [optimalProfileDeriv_def, doubleWell_def, div_pow, Real.sq_sqrt zero_le_two]; ring

/-- The 1D Ginzburg–Landau energy density of `PhaseField.optimalProfile` equals `(q'(z)) ^ 2`. -/
theorem ginzburgLandauProfile_eq_deriv_sq (z : ℝ) :
    optimalProfileDeriv z ^ 2 / 2 + doubleWell (optimalProfile z) = optimalProfileDeriv z ^ 2 := by
  rw [← half_optimalProfileDeriv_sq_eq_doubleWell]; ring

/-! ### Section 3: Decay, integrability, and exact integrals -/

/-- Exponential decay bound `q'(z) ≤ 2 √2 * exp (-(√2 * |z|))`. -/
theorem optimalProfileDeriv_le_exp (z : ℝ) :
    optimalProfileDeriv z ≤ 2 * Real.sqrt 2 * Real.exp (-(Real.sqrt 2 * |z|)) := by
  rw [optimalProfileDeriv_eq_inv_cosh_sq]
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hc : Real.exp (|z| / Real.sqrt 2) / 2 ≤ Real.cosh (z / Real.sqrt 2) := by
    rw [← Real.cosh_abs, abs_div, abs_of_pos hsq, Real.cosh_eq]
    linarith [Real.exp_pos (-(|z| / Real.sqrt 2))]
  have hexp : Real.exp (|z| / Real.sqrt 2) ^ 2 = Real.exp (Real.sqrt 2 * |z|) := by
    rw [← Real.exp_nat_mul]; congr 1
    field_simp [hsq.ne']; rw [Real.sq_sqrt zero_le_two]; norm_num; ring
  calc
    1 / (Real.sqrt 2 * Real.cosh (z / Real.sqrt 2) ^ 2)
        ≤ 1 / (Real.sqrt 2 * (Real.exp (|z| / Real.sqrt 2) / 2) ^ 2) := by gcongr
    _ = 2 * Real.sqrt 2 * Real.exp (-(Real.sqrt 2 * |z|)) := by
          rw [div_pow, hexp, Real.exp_neg]
          field_simp [hsq.ne', (Real.exp_pos (Real.sqrt 2 * |z|)).ne']
          rw [Real.sq_sqrt zero_le_two]

/-- Exponential decay bound `|q''(z)| ≤ 4 * exp (-(√2 * |z|))`. -/
theorem abs_optimalProfileDeriv2_le_exp (z : ℝ) :
    |optimalProfileDeriv2 z| ≤ 4 * Real.exp (-(Real.sqrt 2 * |z|)) := by
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hrel : optimalProfileDeriv2 z =
      -(Real.sqrt 2 * optimalProfile z * optimalProfileDeriv z) := by
    rw [optimalProfileDeriv2_def, optimalProfileDeriv_def]; field_simp [hsq.ne']
  rw [hrel, abs_neg, abs_mul, abs_mul, abs_of_pos hsq, abs_of_pos (optimalProfileDeriv_pos z)]
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (abs_optimalProfile_lt_one z).le hsq.le)
    (optimalProfileDeriv_le_exp z) (optimalProfileDeriv_pos z).le (by positivity)
  nlinarith [Real.mul_self_sqrt zero_le_two, Real.exp_pos (-(Real.sqrt 2 * |z|))]

private lemma tendsto_of_norm_le_pow_mul_exp {f : ℝ → ℝ} (k : ℕ) {C : ℝ}
    (hf : ∀ z : ℝ, ‖f z‖ ≤ C * (|z| ^ k * Real.exp (-(Real.sqrt 2 * |z|)))) :
    Tendsto f atTop (𝓝 0) := by
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hpow : Tendsto (fun z : ℝ ↦ |z| ^ k * Real.exp (-(Real.sqrt 2 * |z|))) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun z : ℝ ↦
        (Real.sqrt 2 ^ k)⁻¹ * ((Real.sqrt 2 * z) ^ k * Real.exp (-(Real.sqrt 2 * z))))
        atTop (𝓝 0) := by
      simpa [mul_zero] using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (Tendsto.const_mul_atTop hsq tendsto_id)).const_mul (Real.sqrt 2 ^ k)⁻¹
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    rw [abs_of_nonneg hz, mul_pow, ← mul_assoc, inv_mul_cancel_left₀ (pow_pos hsq k).ne']
  exact squeeze_zero_norm hf (by simpa [mul_zero] using hpow.const_mul C)

/-- `PhaseField.optimalProfileDeriv` tends to `0` as `z → +∞`. -/
theorem tendsto_optimalProfileDeriv_atTop : Tendsto optimalProfileDeriv atTop (𝓝 0) :=
  tendsto_of_norm_le_pow_mul_exp 0 fun z ↦ by
    simpa [Real.norm_eq_abs, abs_of_pos (optimalProfileDeriv_pos z)] using
      optimalProfileDeriv_le_exp z

/-- `PhaseField.optimalProfileDeriv` tends to `0` as `z → -∞`. -/
theorem tendsto_optimalProfileDeriv_atBot : Tendsto optimalProfileDeriv atBot (𝓝 0) := by
  simpa [Function.comp_def, optimalProfileDeriv_neg] using
    tendsto_optimalProfileDeriv_atTop.comp tendsto_neg_atBot_atTop

/-- `PhaseField.optimalProfileDeriv2` tends to `0` as `z → +∞`. -/
theorem tendsto_optimalProfileDeriv2_atTop : Tendsto optimalProfileDeriv2 atTop (𝓝 0) :=
  tendsto_of_norm_le_pow_mul_exp 0 fun z ↦ by
    simpa [Real.norm_eq_abs] using abs_optimalProfileDeriv2_le_exp z

/-- `PhaseField.optimalProfileDeriv2` tends to `0` as `z → -∞`. -/
theorem tendsto_optimalProfileDeriv2_atBot : Tendsto optimalProfileDeriv2 atBot (𝓝 0) := by
  simpa [Function.comp_def, optimalProfileDeriv2_neg] using
    (tendsto_optimalProfileDeriv2_atTop.comp tendsto_neg_atBot_atTop).neg

/-- `z ↦ z * optimalProfileDeriv z` tends to `0` as `z → +∞`. -/
theorem tendsto_mul_optimalProfileDeriv_atTop :
    Tendsto (fun z : ℝ ↦ z * optimalProfileDeriv z) atTop (𝓝 0) :=
  tendsto_of_norm_le_pow_mul_exp 1 fun z ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (optimalProfileDeriv_pos z), pow_one]
    nlinarith [optimalProfileDeriv_le_exp z, abs_nonneg z]

/-- `z ↦ z * optimalProfileDeriv z` tends to `0` as `z → -∞`. -/
theorem tendsto_mul_optimalProfileDeriv_atBot :
    Tendsto (fun z : ℝ ↦ z * optimalProfileDeriv z) atBot (𝓝 0) := by
  have h := (tendsto_mul_optimalProfileDeriv_atTop.comp tendsto_neg_atBot_atTop).neg
  rw [neg_zero] at h; exact h.congr fun z ↦ by simp [optimalProfileDeriv_neg]

private lemma decay_of_abs_le_mul_exp {f : ℝ → ℝ} {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (hf : ∀ t : ℝ, |f t| ≤ A * (|t| * Real.exp (-(a * |t|)))) (m : ℕ) :
    ∃ C ≥ 0, ∀ s > 0, ∀ t : ℝ, s < |t| → |f t| ≤ C / s ^ m := by
  refine ⟨A * (((m + 1).factorial : ℝ) / a ^ (m + 1)), by positivity, fun s hs t hst ↦ ?_⟩
  have ht : 0 < |t| := lt_trans hs hst
  have hmul : a ^ (m + 1) * |t| ^ (m + 1) ≤ Real.exp (a * |t|) * ((m + 1).factorial : ℝ) := by
    rw [← mul_pow]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < ((m + 1).factorial : ℝ))).mp
      (Real.pow_div_factorial_le_exp (a * |t|) (mul_nonneg ha.le ht.le) (m + 1))
  have h1 : |t| * Real.exp (-(a * |t|)) ≤ ((m + 1).factorial : ℝ) / a ^ (m + 1) / |t| ^ m := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), div_div,
      div_mul_eq_mul_div, le_div_iff₀ (mul_pos (pow_pos ha (m + 1)) (pow_pos ht m))]
    linarith [show |t| * (a ^ (m + 1) * |t| ^ m) = a ^ (m + 1) * |t| ^ (m + 1) by
      rw [pow_succ]; ring, show ((m + 1).factorial : ℝ) * Real.exp (a * |t|) =
      Real.exp (a * |t|) * ((m + 1).factorial : ℝ) by ring]
  have h2 := h1.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hs m)
    (pow_le_pow_left₀ hs.le hst.le m))
  calc
    |f t| ≤ A * (|t| * Real.exp (-(a * |t|))) := hf t
    _ ≤ A * (((m + 1).factorial : ℝ) / a ^ (m + 1) / s ^ m) := by gcongr
    _ = A * (((m + 1).factorial : ℝ) / a ^ (m + 1)) / s ^ m := by ring

/-- Rapid polynomial decay of `(q'(t)) ^ 2 * t` in the tails `|t| > s`. -/
theorem optimalProfileDeriv_sq_mul_decay (m : ℕ) :
    ∃ C ≥ 0, ∀ s > 0, ∀ t : ℝ, s < |t| → |optimalProfileDeriv t ^ 2 * t| ≤ C / s ^ m :=
  decay_of_abs_le_mul_exp (by positivity : (0 : ℝ) ≤ 8) (by positivity : 0 < 2 * Real.sqrt 2)
    (fun t ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have h1 := pow_le_pow_left₀ (optimalProfileDeriv_pos t).le (optimalProfileDeriv_le_exp t) 2
      have hexp : Real.exp (-(Real.sqrt 2 * |t|)) ^ 2 = Real.exp (-(2 * Real.sqrt 2 * |t|)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h2 : (2 * Real.sqrt 2 * Real.exp (-(Real.sqrt 2 * |t|))) ^ 2 =
          8 * Real.exp (-(2 * Real.sqrt 2 * |t|)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, hexp]; ring
      nlinarith [abs_nonneg t]) m

/-- Rapid polynomial decay of `t * q''(t) * q'(t)` in the tails `|t| > s`. -/
theorem mul_optimalProfileDeriv2_deriv_decay (m : ℕ) :
    ∃ C ≥ 0, ∀ s > 0, ∀ t : ℝ, s < |t| →
      |t * optimalProfileDeriv2 t * optimalProfileDeriv t| ≤ C / s ^ m :=
  decay_of_abs_le_mul_exp (by positivity : 0 ≤ 8 * Real.sqrt 2)
    (by positivity : 0 < 2 * Real.sqrt 2) (fun t ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (optimalProfileDeriv_pos t)]
      have h1 := mul_le_mul (abs_optimalProfileDeriv2_le_exp t) (optimalProfileDeriv_le_exp t)
        (optimalProfileDeriv_pos t).le (by positivity)
      have h2 : 4 * Real.exp (-(Real.sqrt 2 * |t|)) *
          (2 * Real.sqrt 2 * Real.exp (-(Real.sqrt 2 * |t|))) =
          8 * Real.sqrt 2 * Real.exp (-(2 * Real.sqrt 2 * |t|)) := by
        rw [← show Real.exp (-(Real.sqrt 2 * |t|)) * Real.exp (-(Real.sqrt 2 * |t|)) =
          Real.exp (-(2 * Real.sqrt 2 * |t|)) by rw [← Real.exp_add]; congr 1; ring]; ring
      nlinarith [abs_nonneg t]) m

/-- `(q') ^ 2` is Lebesgue integrable on `ℝ` (dominated by `(1 / 2) * (1 / cosh (z / √2) ^ 2)`). -/
theorem integrable_optimalProfileDeriv_sq :
    Integrable (fun z : ℝ ↦ optimalProfileDeriv z ^ 2) := by
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  refine ((TauCeti.integrable_one_div_cosh_sq.comp_div hsq.ne').const_mul (1 / 2 : ℝ)).mono'
    ((contDiff_optimalProfileDeriv (n := ⊤)).continuous.pow 2).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), optimalProfileDeriv_eq_inv_cosh_sq, div_pow, one_pow,
    mul_pow, Real.sq_sqrt zero_le_two]
  have hc1 : (1 : ℝ) ≤ Real.cosh (z / Real.sqrt 2) ^ 2 := by
    nlinarith [Real.one_le_cosh (z / Real.sqrt 2)]
  have hc4 : Real.cosh (z / Real.sqrt 2) ^ 2 ≤ (Real.cosh (z / Real.sqrt 2) ^ 2) ^ 2 := by nlinarith
  calc
    1 / (2 * (Real.cosh (z / Real.sqrt 2) ^ 2) ^ 2)
        ≤ 1 / (2 * Real.cosh (z / Real.sqrt 2) ^ 2) := by gcongr
    _ = (1 / 2 : ℝ) * (1 / Real.cosh (z / Real.sqrt 2) ^ 2) := by ring

/-- `z ↦ z * q''(z) * q'(z)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_mul_optimalProfileDeriv2_deriv :
    Integrable (fun z : ℝ ↦ z * optimalProfileDeriv2 z * optimalProfileDeriv z) := by
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hcont : Continuous (fun z : ℝ ↦ z * optimalProfileDeriv2 z * optimalProfileDeriv z) :=
    (continuous_id.mul (contDiff_optimalProfileDeriv2 (n := ⊤)).continuous).mul
      (contDiff_optimalProfileDeriv (n := ⊤)).continuous
  refine ((TauCeti.integrable_exp_neg_mul_abs hsq).const_mul (8 : ℝ)).mono'
    hcont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (optimalProfileDeriv_pos z)]
  have hlin : Real.sqrt 2 * |z| ≤ Real.exp (Real.sqrt 2 * |z|) :=
    le_trans (by linarith) (Real.add_one_le_exp (Real.sqrt 2 * |z|))
  have hze : Real.sqrt 2 * |z| * Real.exp (-(Real.sqrt 2 * |z|)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hprod := mul_le_mul
    (mul_le_mul_of_nonneg_left (abs_optimalProfileDeriv2_le_exp z) (abs_nonneg z))
    (optimalProfileDeriv_le_exp z) (optimalProfileDeriv_pos z).le (by positivity)
  nlinarith [Real.exp_pos (-(Real.sqrt 2 * |z|))]

/-- The Willmore weight integrand `z * q''(z) * q'(z) + (q'(z)) ^ 2` is integrable on `ℝ`. -/
theorem integrable_willmoreWeight :
    Integrable (fun z : ℝ ↦
      z * optimalProfileDeriv2 z * optimalProfileDeriv z + optimalProfileDeriv z ^ 2) :=
  integrable_mul_optimalProfileDeriv2_deriv.add integrable_optimalProfileDeriv_sq

/-- The surface tension constant `σ = ∫ (q'(z)) ^ 2 dz` for the standard quartic double well. -/
noncomputable def surfaceTensionConst : ℝ := ∫ z : ℝ, optimalProfileDeriv z ^ 2

theorem surfaceTensionConst_def : surfaceTensionConst = ∫ z : ℝ, optimalProfileDeriv z ^ 2 := rfl

/-- Exact evaluation of the surface tension constant: `σ = 2 √2 / 3`. -/
theorem surfaceTensionConst_eq : surfaceTensionConst = 2 * Real.sqrt 2 / 3 := by
  rw [surfaceTensionConst_def]
  set F : ℝ → ℝ := fun z ↦ (optimalProfile z - optimalProfile z ^ 3 / 3) / Real.sqrt 2
  have hF : ∀ z : ℝ, HasDerivAt F (optimalProfileDeriv z ^ 2) z := fun z ↦
    (((hasDerivAt_optimalProfile z).fun_sub
      (((hasDerivAt_optimalProfile z).fun_pow 3).div_const 3)).div_const (Real.sqrt 2)).congr_deriv
      (by rw [optimalProfileDeriv_def]; norm_num; ring)
  rw [integral_of_hasDerivAt_of_tendsto hF integrable_optimalProfileDeriv_sq
    ((tendsto_optimalProfile_atBot.sub ((tendsto_optimalProfile_atBot.pow 3).div_const 3)).div_const
      (Real.sqrt 2))
    ((tendsto_optimalProfile_atTop.sub ((tendsto_optimalProfile_atTop.pow 3).div_const 3)).div_const
      (Real.sqrt 2))]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; rw [Real.sq_sqrt zero_le_two]; ring

/-- The surface tension constant `PhaseField.surfaceTensionConst` is strictly positive. -/
theorem surfaceTensionConst_pos : 0 < surfaceTensionConst := by
  rw [surfaceTensionConst_eq]; positivity

/-- Integration-by-parts identity `∫ z * q''(z) * q'(z) dz = -(σ / 2)`. -/
theorem integral_mul_optimalProfileDeriv2_deriv :
    ∫ z : ℝ, z * optimalProfileDeriv2 z * optimalProfileDeriv z = -(surfaceTensionConst / 2) := by
  set G : ℝ → ℝ := fun z ↦ z * optimalProfileDeriv z ^ 2 / 2
  have hG : ∀ z : ℝ,
      HasDerivAt G
        (z * optimalProfileDeriv2 z * optimalProfileDeriv z + optimalProfileDeriv z ^ 2 / 2) z :=
    fun z ↦ (((hasDerivAt_id' z).fun_mul ((hasDerivAt_optimalProfileDeriv z).fun_pow 2)).div_const
      2).congr_deriv (by norm_num; ring)
  have hint2 := integrable_optimalProfileDeriv_sq.div_const (2 : ℝ)
  have hzero : ∫ z : ℝ,
      (z * optimalProfileDeriv2 z * optimalProfileDeriv z + optimalProfileDeriv z ^ 2 / 2) = 0 := by
    rw [integral_of_hasDerivAt_of_tendsto hG (integrable_mul_optimalProfileDeriv2_deriv.add hint2)
      ((by simpa using (tendsto_mul_optimalProfileDeriv_atBot.mul
        tendsto_optimalProfileDeriv_atBot).div_const 2 :
        Tendsto (fun z ↦ z * optimalProfileDeriv z * optimalProfileDeriv z / 2) atBot (𝓝 0)).congr
        fun z ↦ by dsimp only [G]; ring)
      ((by simpa using (tendsto_mul_optimalProfileDeriv_atTop.mul
        tendsto_optimalProfileDeriv_atTop).div_const 2 :
        Tendsto (fun z ↦ z * optimalProfileDeriv z * optimalProfileDeriv z / 2) atTop (𝓝 0)).congr
        fun z ↦ by dsimp only [G]; ring), sub_self]
  rw [integral_add integrable_mul_optimalProfileDeriv2_deriv hint2, integral_div,
    ← surfaceTensionConst_def] at hzero
  linarith

/-- Exact value of the Willmore weight integral:
`∫ (z * q''(z) * q'(z) + (q'(z)) ^ 2) dz = σ / 2`. -/
theorem integral_willmoreWeight :
    ∫ z : ℝ, (z * optimalProfileDeriv2 z * optimalProfileDeriv z + optimalProfileDeriv z ^ 2) =
      surfaceTensionConst / 2 := by
  rw [integral_add integrable_mul_optimalProfileDeriv2_deriv integrable_optimalProfileDeriv_sq,
    integral_mul_optimalProfileDeriv2_deriv, ← surfaceTensionConst_def]; ring

/-! ### Section 4: ODE uniqueness and linearized Allen–Cahn operator -/

/-- The linearized Allen–Cahn operator `L u (z) = -u''(z) + W''(q(z)) * u(z)`. -/
noncomputable def linearizedAllenCahnOp (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  -deriv (deriv u) z + doubleWellDeriv2 (optimalProfile z) * u z

theorem linearizedAllenCahnOp_def (u : ℝ → ℝ) (z : ℝ) :
    linearizedAllenCahnOp u z = -deriv (deriv u) z + doubleWellDeriv2 (optimalProfile z) * u z :=
  rfl

/-- Translation invariance: `q'` lies in the kernel of `PhaseField.linearizedAllenCahnOp`. -/
theorem linearizedAllenCahnOp_optimalProfileDeriv (z : ℝ) :
    linearizedAllenCahnOp optimalProfileDeriv z = 0 := by
  rw [linearizedAllenCahnOp_def, funext deriv_optimalProfileDeriv, deriv_optimalProfileDeriv2,
    optimalProfile_deriv_ode]; ring

/-- The Wang dilation profile `w(z) = z * q'(z) / 2`. -/
noncomputable def wangProfile (z : ℝ) : ℝ := z * optimalProfileDeriv z / 2

theorem wangProfile_def (z : ℝ) : wangProfile z = z * optimalProfileDeriv z / 2 := rfl

@[simp, grind =] theorem wangProfile_zero : wangProfile 0 = 0 := by simp [wangProfile_def]

@[simp, grind =] theorem wangProfile_neg (z : ℝ) : wangProfile (-z) = -wangProfile z := by
  rw [wangProfile_def, wangProfile_def, optimalProfileDeriv_neg]; ring

@[fun_prop] theorem contDiff_wangProfile {n : WithTop ℕ∞} : ContDiff ℝ n wangProfile := by
  rw [show wangProfile = fun z ↦ z * optimalProfileDeriv z / 2 from funext wangProfile_def]
  exact (contDiff_id.mul contDiff_optimalProfileDeriv).div_const 2

/-- Action of `PhaseField.linearizedAllenCahnOp` on `PhaseField.wangProfile`: `L w = -q''`. -/
theorem linearizedAllenCahnOp_wangProfile (z : ℝ) :
    linearizedAllenCahnOp wangProfile z = -optimalProfileDeriv2 z := by
  have hd1 : deriv wangProfile =
      fun t ↦ (optimalProfileDeriv t + t * optimalProfileDeriv2 t) / 2 := funext fun t ↦
    ((((hasDerivAt_id' t).fun_mul (hasDerivAt_optimalProfileDeriv t)).div_const 2).congr_deriv
      (by ring)).deriv
  have hd2 : HasDerivAt (deriv wangProfile)
      ((optimalProfileDeriv2 z + (optimalProfileDeriv2 z + z * optimalProfileDeriv3 z)) / 2) z := by
    rw [hd1]
    exact (((hasDerivAt_optimalProfileDeriv z).fun_add
      ((hasDerivAt_id' z).fun_mul (hasDerivAt_optimalProfileDeriv2 z))).div_const 2).congr_deriv
      (by ring)
  rw [linearizedAllenCahnOp_def, hd2.deriv, wangProfile_def, optimalProfile_deriv_ode]; ring

private lemma eq_add_mul_of_second_deriv_eq_zero {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (h2 : ∀ z, deriv (deriv g) z = 0) (t : ℝ) :
    g t = g 0 + deriv g 0 * t := by
  have hzero : ∀ s, deriv (fun s ↦ g s - deriv g 0 * s) s = 0 := fun s ↦ by
    rw [((hg s).hasDerivAt.fun_sub ((hasDerivAt_id' s).const_mul (deriv g 0))).deriv,
      mul_one, is_const_of_deriv_eq_zero hg' h2 s 0, sub_self]
  have heq := is_const_of_deriv_eq_zero (hg.sub (differentiable_id.const_mul _)) hzero t 0
  simp only [Pi.sub_apply, mul_zero, sub_zero] at heq; linarith

/-- A bounded twice-differentiable function with vanishing second derivative has zero derivative. -/
theorem deriv_eq_zero_of_second_deriv_eq_zero_of_bdd {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (h2 : ∀ z, deriv (deriv g) z = 0)
    (hbdd : ∃ M, ∀ z, |g z| ≤ M) (z : ℝ) : deriv g z = 0 := by
  rcases hbdd with ⟨M, hM⟩
  rw [is_const_of_deriv_eq_zero hg' h2 z 0]; by_contra hc
  have haff := eq_add_mul_of_second_deriv_eq_zero hg hg' h2 ((M + |g 0| + 1) / deriv g 0)
  rw [mul_div_cancel₀ _ hc] at haff
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (g 0)) (hM 0)
  have hge : M + 1 ≤ g ((M + |g 0| + 1) / deriv g 0) := by linarith [neg_abs_le (g 0)]
  linarith [hM ((M + |g 0| + 1) / deriv g 0), show M + 1 ≤ |g ((M + |g 0| + 1) / deriv g 0)| by
    rw [abs_of_nonneg (by linarith)]; exact hge]

/-- A twice-differentiable function with vanishing second derivative tending to `0` at `+∞`
vanishes identically. -/
theorem eq_zero_of_second_deriv_eq_zero_of_tendsto {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (h2 : ∀ z, deriv (deriv g) z = 0)
    (htop : Tendsto g atTop (𝓝 0)) (z : ℝ) : g z = 0 := by
  have haff := eq_add_mul_of_second_deriv_eq_zero hg hg' h2
  have hshift : Tendsto (fun t : ℝ ↦ g (t + 1) - g t) atTop (𝓝 0) := by
    simpa [sub_self] using
      (htop.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).sub htop
  rw [show (fun t : ℝ ↦ g (t + 1) - g t) = fun _ ↦ deriv g 0 from
    funext fun t ↦ by rw [haff (t + 1), haff t]; ring] at hshift
  have hc0 : deriv g 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hshift
  rw [show g = fun _ ↦ g 0 from funext fun t ↦ by rw [haff t, hc0, zero_mul, add_zero]] at htop
  rw [haff z, hc0, tendsto_nhds_unique tendsto_const_nhds htop]; ring

/-- If `((q') ^ 2 * u')' = 0` everywhere and `u'` is bounded, then `u' = 0` everywhere. -/
theorem deriv_eq_zero_of_weighted_deriv_zero {u : ℝ → ℝ} (hu' : Differentiable ℝ (deriv u))
    (hw : ∀ t, deriv (fun s ↦ optimalProfileDeriv s ^ 2 * deriv u s) t = 0)
    (hbdd : ∃ M, ∀ t, |deriv u t| ≤ M) (t : ℝ) : deriv u t = 0 := by
  rcases hbdd with ⟨M, hM⟩
  have hdiff : Differentiable ℝ (fun s ↦ optimalProfileDeriv s ^ 2 * deriv u s) :=
    (((contDiff_optimalProfileDeriv (n := ⊤)).differentiable (by simp)).pow 2).mul hu'
  have hdom : Tendsto (fun s : ℝ ↦ optimalProfileDeriv s ^ 2 * M) atTop (𝓝 0) := by
    simpa [zero_pow two_ne_zero, zero_mul] using
      (tendsto_optimalProfileDeriv_atTop.pow 2).mul_const M
  have hlim : Tendsto (fun s : ℝ ↦ optimalProfileDeriv s ^ 2 * deriv u s) atTop (𝓝 0) :=
    squeeze_zero_norm (fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hM s) (sq_nonneg _)) hdom
  have hprod0 : optimalProfileDeriv t ^ 2 * deriv u t = 0 :=
    tendsto_nhds_unique tendsto_const_nhds
      (hlim.congr fun s ↦ is_const_of_deriv_eq_zero hdiff hw s t)
  exact (mul_eq_zero.mp hprod0).resolve_left (pow_pos (optimalProfileDeriv_pos t) 2).ne'

/-- If `((q') ^ 2 * u')' = 0` everywhere, `u'` is bounded, and `u → 0` at `+∞`, then `u = 0`. -/
theorem eq_zero_of_weighted_deriv_zero {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu' : Differentiable ℝ (deriv u))
    (hw : ∀ t, deriv (fun s ↦ optimalProfileDeriv s ^ 2 * deriv u s) t = 0)
    (hbdd : ∃ M, ∀ t, |deriv u t| ≤ M) (htop : Tendsto u atTop (𝓝 0)) (t : ℝ) : u t = 0 :=
  tendsto_nhds_unique tendsto_const_nhds
    (htop.congr fun s ↦ is_const_of_deriv_eq_zero hu
      (deriv_eq_zero_of_weighted_deriv_zero hu' hw hbdd) s t)

private lemma contDiff_two_diff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) :=
  ⟨hf.differentiable (by norm_num),
    (hf.of_le (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).deriv'.differentiable (by norm_num)⟩

private lemma deriv_comp_neg_eq {y : ℝ → ℝ} (hy : Differentiable ℝ y) (t : ℝ) :
    deriv (fun s ↦ y (-s)) t = -deriv y (-t) := by
  have h : HasDerivAt (fun s ↦ y (-s)) (deriv y (-t) * -1) t :=
    (hy (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
  simpa using h.deriv

private lemma deriv2_comp_neg_eq {y : ℝ → ℝ} (hy : Differentiable ℝ y)
    (hy' : Differentiable ℝ (deriv y)) (t : ℝ) :
    deriv (deriv (fun s ↦ y (-s))) t = deriv (deriv y) (-t) := by
  rw [funext (deriv_comp_neg_eq hy)]
  have h : HasDerivAt (fun s ↦ -deriv y (-s)) (-(deriv (deriv y) (-t) * -1)) t :=
    ((hy' (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).neg
  simpa using h.deriv

private lemma abs_deriv_le_of_mvt {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (z : ℝ) :
    ∃ ξ ∈ Ioo z (z + 1), |deriv f z| ≤ |f (z + 1) - f z| + |deriv (deriv f) ξ| := by
  obtain ⟨η, hη, hη_eq⟩ := exists_deriv_eq_slope f (by linarith : z < z + 1)
    hf.continuous.continuousOn hf.differentiableOn
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (deriv f) hη.1
    hf'.continuous.continuousOn hf'.differentiableOn
  have hη_s : deriv f η = f (z + 1) - f z := by rw [hη_eq]; ring
  have hξ_s : deriv f z = (f (z + 1) - f z) - deriv (deriv f) ξ * (η - z) := by
    linarith [(eq_div_iff (sub_ne_zero.mpr (ne_of_gt hη.1))).mp hξ_eq]
  have hlen : |η - z| ≤ 1 := by rw [abs_of_pos (sub_pos.mpr hη.1)]; linarith [hη.2]
  refine ⟨ξ, ⟨hξ.1, lt_trans hξ.2 hη.2⟩, ?_⟩
  calc
    |deriv f z| ≤ |f (z + 1) - f z| + |deriv (deriv f) ξ| * |η - z| := by
      rw [hξ_s, ← abs_mul]; exact abs_sub _ _
    _ ≤ |f (z + 1) - f z| + |deriv (deriv f) ξ| * 1 := by gcongr
    _ = |f (z + 1) - f z| + |deriv (deriv f) ξ| := by rw [mul_one]

private lemma tendsto_deriv_atTop_zero_of_tendsto {f : ℝ → ℝ} {c : ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (htop : Tendsto f atTop (𝓝 c)) (hd2 : Tendsto (deriv (deriv f)) atTop (𝓝 0)) :
    Tendsto (deriv f) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hdiff_top : Tendsto (fun z : ℝ ↦ f (z + 1) - f z) atTop (𝓝 0) := by
    simpa [sub_self] using
      (htop.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).sub htop
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hdiff_top) (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp hd2) (ε / 2) (half_pos hε)
  refine ⟨max M₁ M₂, fun z hz ↦ ?_⟩
  obtain ⟨ξ, hξ, hle⟩ := abs_deriv_le_of_mvt hf hf' z
  have h1 : |f (z + 1) - f z| < ε / 2 := by
    simpa [Real.dist_eq, sub_zero] using hM₁ z (le_trans (le_max_left _ _) hz)
  have h2 : |deriv (deriv f) ξ| < ε / 2 := by
    simpa [Real.dist_eq, sub_zero] using hM₂ ξ (le_trans (le_trans (le_max_right _ _) hz) hξ.1.le)
  rw [Real.dist_eq, sub_zero]; linarith

private lemma eq_of_doubleWell_ode_ivp {y₁ y₂ : ℝ → ℝ}
    (h₁ : ContDiff ℝ 2 y₁) (h₂ : ContDiff ℝ 2 y₂)
    (hode₁ : ∀ z, deriv (deriv y₁) z = doubleWellDeriv (y₁ z))
    (hode₂ : ∀ z, deriv (deriv y₂) z = doubleWellDeriv (y₂ z))
    (h0 : y₁ 0 = y₂ 0) (hd0 : deriv y₁ 0 = deriv y₂ 0) (z : ℝ) : y₁ z = y₂ z := by
  obtain ⟨hy₁_d, hy₁'_d⟩ := contDiff_two_diff h₁
  obtain ⟨hy₂_d, hy₂'_d⟩ := contDiff_two_diff h₂
  set R : ℝ := |z| + 1
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hy₁_d.continuous.continuousOn (s := Icc (-R) R))
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hy₂_d.continuous.continuousOn (s := Icc (-R) R))
  set M : ℝ := max (max M₁ M₂) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  set K : NNReal := ⟨3 * M ^ 2 + 1, by positivity⟩
  set s : Set (ℝ × ℝ) := {p | |p.1| ≤ M}
  have hlip : LipschitzOnWith K (fun p : ℝ × ℝ ↦ (p.2, doubleWellDeriv p.1)) s := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro p hp q hq
    have hp' : |p.1| ≤ M := hp
    have hq' : |q.1| ≤ M := hq
    simp only [Prod.dist_eq, Real.dist_eq, K]
    change max |p.2 - q.2| |doubleWellDeriv p.1 - doubleWellDeriv q.1| ≤
      (3 * M ^ 2 + 1) * max |p.1 - q.1| |p.2 - q.2|
    refine max_le ?_ ?_
    · nlinarith [le_max_right |p.1 - q.1| |p.2 - q.2|, abs_nonneg (p.2 - q.2), sq_nonneg M]
    rw [show doubleWellDeriv p.1 - doubleWellDeriv q.1 =
      (p.1 - q.1) * (p.1 ^ 2 + p.1 * q.1 + q.1 ^ 2 - 1) by
      rw [doubleWellDeriv_def, doubleWellDeriv_def]; ring, abs_mul, mul_comm]
    have hbd : |p.1 ^ 2 + p.1 * q.1 + q.1 ^ 2 - 1| ≤ 3 * M ^ 2 + 1 := by
      have hp2 : |p.1 ^ 2| ≤ M ^ 2 := by rw [abs_pow]; nlinarith [abs_nonneg p.1]
      have hq2 : |q.1 ^ 2| ≤ M ^ 2 := by rw [abs_pow]; nlinarith [abs_nonneg q.1]
      have hpq : |p.1 * q.1| ≤ M ^ 2 := by
        rw [abs_mul]; nlinarith [mul_le_mul hp' hq' (abs_nonneg q.1) hM_nn]
      linarith [abs_sub (p.1 ^ 2 + p.1 * q.1 + q.1 ^ 2) 1,
        abs_add_le (p.1 ^ 2 + p.1 * q.1) (q.1 ^ 2), abs_add_le (p.1 ^ 2) (p.1 * q.1),
        abs_one (α := ℝ)]
    exact mul_le_mul hbd (le_max_left _ _) (abs_nonneg _) (by positivity)
  have heq := ODE_solution_unique_of_mem_Icc (a := -R) (b := R) (t₀ := 0)
    (v := fun (_ : ℝ) (p : ℝ × ℝ) ↦ (p.2, doubleWellDeriv p.1))
    (s := fun _ ↦ s) (fun _ _ ↦ hlip)
    ⟨by linarith [abs_nonneg z], by linarith [abs_nonneg z]⟩
    (hy₁_d.continuous.prodMk hy₁'_d.continuous).continuousOn
    (fun t _ ↦ HasDerivAt.prodMk (hy₁_d t).hasDerivAt (hode₁ t ▸ (hy₁'_d t).hasDerivAt))
    (fun t ht ↦ le_trans (by simpa [Real.norm_eq_abs] using hM₁ t (Ioo_subset_Icc_self ht))
      (le_trans (le_max_left M₁ M₂) (le_max_left _ 0)))
    (hy₂_d.continuous.prodMk hy₂'_d.continuous).continuousOn
    (fun t _ ↦ HasDerivAt.prodMk (hy₂_d t).hasDerivAt (hode₂ t ▸ (hy₂'_d t).hasDerivAt))
    (fun t ht ↦ le_trans (by simpa [Real.norm_eq_abs] using hM₂ t (Ioo_subset_Icc_self ht))
      (le_trans (le_max_right M₁ M₂) (le_max_left _ 0)))
    (Prod.ext h0 hd0)
  exact congrArg Prod.fst (heq ⟨by linarith [neg_abs_le z], by linarith [le_abs_self z]⟩)

/-- Uniqueness of the optimal heteroclinic profile: every `C²` solution of `f'' = W'(f)` with
`f(0) = 0` and `f(z) → 1` as `z → +∞` coincides with `PhaseField.optimalProfile`. -/
theorem eq_optimalProfile_of_ode {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hode : ∀ z, deriv (deriv f) z = doubleWellDeriv (f z)) (h0 : f 0 = 0)
    (htop : Tendsto f atTop (𝓝 1)) (z : ℝ) : f z = optimalProfile z := by
  obtain ⟨hf_d, hf'_d⟩ := contDiff_two_diff hf
  have hd2_top : Tendsto (deriv (deriv f)) atTop (𝓝 0) := by
    have hc := ((contDiff_doubleWellDeriv (n := ⊤)).continuous.continuousAt (x := 1)).tendsto
    rw [show doubleWellDeriv 1 = 0 by rw [doubleWellDeriv_def]; norm_num] at hc
    exact (hc.comp htop).congr fun t ↦ (hode t).symm
  have hd_top := tendsto_deriv_atTop_zero_of_tendsto hf_d hf'_d htop hd2_top
  set E : ℝ → ℝ := fun t ↦ deriv f t ^ 2 / 2 - doubleWell (f t)
  have hE_d : ∀ t, HasDerivAt E 0 t := fun t ↦
    ((((hf'_d t).hasDerivAt.fun_pow 2).div_const 2).fun_sub
      ((hasDerivAt_doubleWell (f t)).comp t (hf_d t).hasDerivAt)).congr_deriv
      (by rw [hode t]; norm_num; ring)
  have hE_top : Tendsto E atTop (𝓝 0) := by
    have hc := ((contDiff_doubleWell (n := ⊤)).continuous.continuousAt (x := 1)).tendsto
    rw [(doubleWell_eq_zero_iff 1).mpr (Or.inl rfl)] at hc
    simpa [sub_self] using ((hd_top.pow 2).div_const 2).sub (hc.comp htop)
  have hE0 : E 0 = 0 := tendsto_nhds_unique tendsto_const_nhds
    (hE_top.congr fun t ↦ is_const_of_deriv_eq_zero
      (fun s ↦ (hE_d s).differentiableAt) (fun s ↦ (hE_d s).deriv) t 0)
  have hsq0 : deriv f 0 ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    dsimp only [E] at hE0; rw [h0, doubleWell_def] at hE0
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; linarith
  have hq_ode : ∀ t, deriv (deriv optimalProfile) t = doubleWellDeriv (optimalProfile t) :=
    fun t ↦ by rw [funext deriv_optimalProfile, deriv_optimalProfileDeriv, optimalProfile_ode]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq0 with hpos | hneg
  · exact eq_of_doubleWell_ode_ivp hf contDiff_optimalProfile hode hq_ode
      (by rw [h0, optimalProfile_zero])
      (by rw [hpos, deriv_optimalProfile, optimalProfileDeriv_zero]) z
  · have hneg_d1 : deriv (fun s ↦ -optimalProfile s) = fun s ↦ -optimalProfileDeriv s :=
      funext fun s ↦ ((hasDerivAt_optimalProfile s).fun_neg).deriv
    have hneg_ode : ∀ t, deriv (deriv (fun s ↦ -optimalProfile s)) t =
        doubleWellDeriv (-optimalProfile t) := fun t ↦ by
      rw [hneg_d1, ((hasDerivAt_optimalProfileDeriv t).fun_neg).deriv, optimalProfile_ode,
        doubleWellDeriv_neg]
    have hfeq := eq_of_doubleWell_ode_ivp hf contDiff_optimalProfile.neg hode hneg_ode
      (by simp [h0]) (by rw [hneg, hneg_d1]; dsimp only; rw [optimalProfileDeriv_zero])
    have hcontr : (1 : ℝ) = -1 := tendsto_nhds_unique htop
      ((tendsto_optimalProfile_atTop.neg).congr fun t ↦ (hfeq t).symm)
    norm_num at hcontr

/-- Kernel characterization for `PhaseField.linearizedAllenCahnOp`: every solution of `L u = 0`
bounded on `[0, ∞)` is a constant multiple of `PhaseField.optimalProfileDeriv`. -/
theorem eq_const_mul_optimalProfileDeriv_of_linearized_eq_zero {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hL : ∀ z, linearizedAllenCahnOp u z = 0) (hbdd : ∃ M, ∀ z ≥ 0, |u z| ≤ M) :
    ∃ c : ℝ, ∀ z, u z = c * optimalProfileDeriv z := by
  rcases hbdd with ⟨M, hM⟩
  set W : ℝ → ℝ := fun z ↦ deriv u z * optimalProfileDeriv z - u z * optimalProfileDeriv2 z
  have hW_d : ∀ z, HasDerivAt W 0 z := fun z ↦
    (((hu' z).hasDerivAt.fun_mul (hasDerivAt_optimalProfileDeriv z)).fun_sub
      ((hu z).hasDerivAt.fun_mul (hasDerivAt_optimalProfileDeriv2 z))).congr_deriv (by
        have hLu := hL z; rw [linearizedAllenCahnOp_def] at hLu
        rw [show deriv (deriv u) z = doubleWellDeriv2 (optimalProfile z) * u z by linarith,
          optimalProfile_deriv_ode]; ring)
  have hW_const := fun z ↦ is_const_of_deriv_eq_zero (fun t ↦ (hW_d t).differentiableAt)
    (fun t ↦ (hW_d t).deriv) z 0
  have hW_top : Tendsto W atTop (𝓝 0) := by
    have hdom : Tendsto (fun z : ℝ ↦
        4 * M * optimalProfileDeriv z + M * |optimalProfileDeriv2 z|) atTop (𝓝 0) := by
      simpa [mul_zero, add_zero, abs_zero] using
        (tendsto_optimalProfileDeriv_atTop.const_mul (4 * M)).add
          ((tendsto_optimalProfileDeriv2_atTop.abs).const_mul M)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    obtain ⟨ξ, hξ, hdu_le⟩ := abs_deriv_le_of_mvt hu hu' z
    have hW2_le : |doubleWellDeriv2 (optimalProfile ξ)| ≤ 2 := by
      rw [doubleWellDeriv2_def, abs_le]
      have hq : optimalProfile ξ ^ 2 ≤ 1 := by
        nlinarith [sq_abs (optimalProfile ξ), abs_nonneg (optimalProfile ξ),
          (abs_optimalProfile_lt_one ξ).le]
      constructor <;> nlinarith [sq_nonneg (optimalProfile ξ)]
    have hd2_le : |deriv (deriv u) ξ| ≤ 2 * M := by
      have hLu := hL ξ; rw [linearizedAllenCahnOp_def] at hLu
      rw [show deriv (deriv u) ξ = doubleWellDeriv2 (optimalProfile ξ) * u ξ by linarith, abs_mul]
      exact mul_le_mul hW2_le (hM ξ (le_trans hz hξ.1.le)) (abs_nonneg _) zero_le_two
    have hdiff : |u (z + 1) - u z| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hM (z + 1) (by linarith), hM z hz])
    have hdu : |deriv u z| ≤ 4 * M := by linarith
    rw [Real.norm_eq_abs]
    calc
      |W z| ≤ |deriv u z| * optimalProfileDeriv z + |u z| * |optimalProfileDeriv2 z| := by
            simpa [abs_mul, abs_of_pos (optimalProfileDeriv_pos z)] using
              abs_sub (deriv u z * optimalProfileDeriv z) (u z * optimalProfileDeriv2 z)
      _ ≤ 4 * M * optimalProfileDeriv z + M * |optimalProfileDeriv2 z| :=
            add_le_add (mul_le_mul_of_nonneg_right hdu (optimalProfileDeriv_pos z).le)
              (mul_le_mul_of_nonneg_right (hM z hz) (abs_nonneg _))
  have hW0 : ∀ z, W z = 0 := fun z ↦
    (hW_const z).trans (tendsto_nhds_unique tendsto_const_nhds (hW_top.congr hW_const))
  have hrat_d : ∀ z, HasDerivAt (fun s ↦ u s / optimalProfileDeriv s) 0 z := fun z ↦
    ((hu z).hasDerivAt.fun_div (hasDerivAt_optimalProfileDeriv z)
      (optimalProfileDeriv_pos z).ne').congr_deriv (by
        rw [show deriv u z * optimalProfileDeriv z - u z * optimalProfileDeriv2 z = W z from rfl,
          hW0 z, zero_div])
  exact ⟨u 0 / optimalProfileDeriv 0, fun z ↦ (div_eq_iff (optimalProfileDeriv_pos z).ne').mp
    (is_const_of_deriv_eq_zero (fun s ↦ (hrat_d s).differentiableAt)
      (fun s ↦ (hrat_d s).deriv) z 0)⟩

/-- Kernel rigidity for `PhaseField.linearizedAllenCahnOp`: every solution of `L u = 0` bounded on
`[0, ∞)` with `u(0) = 0` vanishes identically. -/
theorem eq_zero_of_linearized_eq_zero_of_zero {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hL : ∀ z, linearizedAllenCahnOp u z = 0) (h0 : u 0 = 0)
    (hbdd : ∃ M, ∀ z ≥ 0, |u z| ≤ M) (z : ℝ) : u z = 0 := by
  obtain ⟨c, hc⟩ := eq_const_mul_optimalProfileDeriv_of_linearized_eq_zero hu hu' hL hbdd
  have hc0 : c = 0 := by
    have h := hc 0; rw [h0] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (optimalProfileDeriv_pos 0).ne'
  rw [hc z, hc0, zero_mul]

private lemma tendsto_doubleWellDeriv2_optimalProfile_atTop :
    Tendsto (fun t ↦ doubleWellDeriv2 (optimalProfile t)) atTop (𝓝 2) := by
  have hc := ((contDiff_doubleWellDeriv2 (n := ⊤)).continuous.continuousAt (x := 1)).tendsto
  rw [show doubleWellDeriv2 1 = 2 by rw [doubleWellDeriv2_def]; norm_num] at hc
  exact hc.comp tendsto_optimalProfile_atTop

private lemma not_isLocalMax_of_second_deriv_pos {v : ℝ → ℝ} {c : ℝ}
    (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v))
    (hmax : IsLocalMax v c) (hpos : 0 < deriv (deriv v) c) : False := by
  have hd0 : deriv v c = 0 := hmax.deriv_eq_zero
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] c, 0 < deriv v t := by
    have hslope : Tendsto (slope (deriv v) c) (𝓝[>] c) (𝓝 (deriv (deriv v) c)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hv' c).hasDerivAt).mono_left
        (nhdsWithin_mono c fun _ ht ↦ ne_of_gt ht)
    filter_upwards [hslope.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with t hst ht
    rw [slope_def_field, hd0, sub_zero] at hst
    exact (div_pos_iff_of_pos_right (sub_pos.mpr ht)).mp hst
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hev_pos.and (hmax.filter_mono nhdsWithin_le_nhds)))
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope v (by linarith : c < c + δ / 2)
    hv.continuous.continuousOn hv.differentiableOn
  have hv_le : v (c + δ / 2) ≤ v c := (hδ_prop
    (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)
    (show c < c + δ / 2 by linarith)).2
  have hdv_pos : 0 < deriv v ξ := (hδ_prop
    (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]; linarith [hξ.2]) hξ.1).1
  have hdv_nonpos : deriv v ξ ≤ 0 := by
    rw [hξ_eq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

private lemma not_tendsto_zero_of_second_deriv_le_neg_one {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (h0 : Tendsto u atTop (𝓝 0)) (h2 : ∀ᶠ z : ℝ in atTop, deriv (deriv u) z ≤ -1) : False := by
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp h2
  have hstep : ∀ {f : ℝ → ℝ} {a : ℝ}, Differentiable ℝ f → (∀ z ≥ a, deriv f z ≤ -1) →
      ∀ z ≥ a, f z ≤ f a - (z - a) := fun {f a} hf hle z hz ↦ by
    have hanti : AntitoneOn (fun t ↦ f t + t) (Ici a) :=
      antitoneOn_of_deriv_nonpos (convex_Ici a) (hf.continuous.add continuous_id).continuousOn
        (fun t _ ↦ ((hf t).add differentiableAt_id).differentiableWithinAt) (fun t ht ↦ by
          rw [((hf t).hasDerivAt.fun_add (hasDerivAt_id' t)).deriv]
          linarith [hle t (interior_subset ht)])
    linarith [hanti self_mem_Ici hz hz]
  set Z₁ : ℝ := max Z₀ (Z₀ + deriv u Z₀ + 1)
  have hu_le := hstep hu (a := Z₁) fun z hz ↦ by
    linarith [hstep hu' hZ₀ z (le_trans (le_max_left _ _) hz),
      le_max_right Z₀ (Z₀ + deriv u Z₀ + 1)]
  obtain ⟨Z₂, hZ₂⟩ := eventually_atTop.mp
    (h0.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)))
  set z : ℝ := max Z₁ (max Z₂ (Z₁ + u Z₁ + 2))
  linarith [hu_le z (le_max_left _ _), (hZ₂ z (le_trans (le_max_left _ _) (le_max_right _ _))).1,
    le_trans (le_max_right _ _) (le_max_right Z₁ (max Z₂ (Z₁ + u Z₁ + 2)))]

private lemma linearized_le_of_iterated_eq_zero {w : ℝ → ℝ} {Z₀ : ℝ}
    (hw : Differentiable ℝ w) (hw' : Differentiable ℝ (deriv w))
    (hLv : Differentiable ℝ (linearizedAllenCahnOp w))
    (hLv' : Differentiable ℝ (deriv (linearizedAllenCahnOp w)))
    (hLL : ∀ z, linearizedAllenCahnOp (linearizedAllenCahnOp w) z = 0)
    (hwtop : Tendsto w atTop (𝓝 0))
    (hZ₀ : ∀ z ≥ Z₀, 1 ≤ doubleWellDeriv2 (optimalProfile z)) :
    ∀ z ≥ Z₀, linearizedAllenCahnOp w z ≤ max (linearizedAllenCahnOp w Z₀) 2 := by
  intro z₂ hz₂; by_contra hgt; push Not at hgt
  have hge2 : ∀ b ≥ z₂, 2 ≤ linearizedAllenCahnOp w b := fun b hb ↦ by
    rcases eq_or_lt_of_le hb with rfl | hlt
    · exact le_trans (le_max_right _ _) hgt.le
    · obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.mpr (le_trans hz₂ hb)) hLv.continuous.continuousOn
      have hvc : max (linearizedAllenCahnOp w Z₀) 2 < linearizedAllenCahnOp w c :=
        lt_of_lt_of_le hgt (hc_max ⟨hz₂, hb⟩)
      have hc_gt : Z₀ < c := lt_of_le_of_ne hc_mem.1 fun h ↦ by
        rw [← h] at hvc; linarith [le_max_left (linearizedAllenCahnOp w Z₀) 2]
      have hc_eq : c = b := by
        by_contra hne
        have hloc : IsLocalMax (linearizedAllenCahnOp w) c :=
          Filter.eventually_of_mem (Ioo_mem_nhds hc_gt (lt_of_le_of_ne hc_mem.2 hne))
            fun t ht ↦ hc_max ⟨ht.1.le, ht.2.le⟩
        have hpos : 0 < deriv (deriv (linearizedAllenCahnOp w)) c := by
          have h := hLL c; rw [linearizedAllenCahnOp_def] at h
          rw [show deriv (deriv (linearizedAllenCahnOp w)) c =
            doubleWellDeriv2 (optimalProfile c) * linearizedAllenCahnOp w c by linarith]
          nlinarith [hZ₀ c hc_mem.1, le_max_right (linearizedAllenCahnOp w Z₀) 2]
        exact not_isLocalMax_of_second_deriv_pos hLv hLv' hloc hpos
      rw [← hc_eq]; exact le_trans (le_max_right _ _) hvc.le
  have hW_top : Tendsto (fun t ↦ doubleWellDeriv2 (optimalProfile t) * w t) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_doubleWellDeriv2_optimalProfile_atTop.mul hwtop
  refine not_tendsto_zero_of_second_deriv_le_neg_one hw hw' hwtop ?_
  filter_upwards [eventually_ge_atTop z₂, hW_top.eventually
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht hwt
  linarith [linearizedAllenCahnOp_def w t, hge2 t ht, hwt.2]

private lemma bdd_nonneg_of_continuous_tendsto {u : ℝ → ℝ} (hu : Continuous u)
    (htop : Tendsto u atTop (𝓝 0)) : ∃ M, ∀ z ≥ 0, |u z| ≤ M := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one))
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuousOn (s := Icc 0 (max R 0)))
  refine ⟨max M₀ 1, fun z hz ↦ ?_⟩
  rcases le_total z (max R 0) with hle | hge
  · exact le_trans (by simpa [Real.norm_eq_abs] using hM₀ z ⟨hz, hle⟩) (le_max_left _ _)
  · have hb := hR z (le_trans (le_max_left R 0) hge); rw [Real.dist_eq, sub_zero] at hb
    exact le_trans hb.le (le_max_right _ _)

/-- Kernel rigidity for the iterated linearized Allen–Cahn operator `L (L u)`: every `C⁴` solution
of `L (L u) = 0` with `u(0) = 0` that vanishes at `±∞` vanishes identically. -/
theorem eq_zero_of_iterated_linearized_eq_zero {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    (hLL : ∀ z, linearizedAllenCahnOp (linearizedAllenCahnOp u) z = 0) (h0 : u 0 = 0)
    (htop : Tendsto u atTop (𝓝 0)) (hbot : Tendsto u atBot (𝓝 0)) (z : ℝ) : u z = 0 := by
  set v : ℝ → ℝ := linearizedAllenCahnOp u
  have hu_cd2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hv_cd : ContDiff ℝ 2 v := by
    have hu3 : ContDiff ℝ 3 (deriv u) := (hu.of_le (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)).deriv'
    have hu2 : ContDiff ℝ 2 (deriv (deriv u)) :=
      (hu3.of_le (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).deriv'
    rw [show v = fun t ↦ -deriv (deriv u) t + doubleWellDeriv2 (optimalProfile t) * u t from
      funext (linearizedAllenCahnOp_def u)]
    exact hu2.neg.add ((contDiff_doubleWellDeriv2.comp contDiff_optimalProfile).mul hu_cd2)
  obtain ⟨hu_d, hu'_d⟩ := contDiff_two_diff hu_cd2
  obtain ⟨hv_d, hv'_d⟩ := contDiff_two_diff hv_cd
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp
    (tendsto_doubleWellDeriv2_optimalProfile_atTop.eventually
      (Ici_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  have hv_bdd : ∃ M, ∀ t ≥ 0, |v t| ≤ M := by
    have hdneg : deriv (fun s ↦ -u s) = fun s ↦ -deriv u s :=
      funext fun s ↦ ((hu_d s).hasDerivAt.fun_neg).deriv
    have hLneg : linearizedAllenCahnOp (fun s ↦ -u s) = fun s ↦ -v s := funext fun t ↦ by
      rw [linearizedAllenCahnOp_def, hdneg, ((hu'_d t).hasDerivAt.fun_neg).deriv]
      dsimp only [v]; rw [linearizedAllenCahnOp_def]; ring
    have hdv_neg : deriv (fun s ↦ -v s) = fun s ↦ -deriv v s :=
      funext fun s ↦ ((hv_d s).hasDerivAt.fun_neg).deriv
    have hLLneg : ∀ t, linearizedAllenCahnOp (linearizedAllenCahnOp (fun s ↦ -u s)) t = 0 := by
      intro t; rw [hLneg, linearizedAllenCahnOp_def, hdv_neg, ((hv'_d t).hasDerivAt.fun_neg).deriv]
      have h := hLL t; rw [linearizedAllenCahnOp_def] at h; linarith
    have hpos := linearized_le_of_iterated_eq_zero hu_d hu'_d hv_d hv'_d hLL htop hZ₀
    have hneg := linearized_le_of_iterated_eq_zero (w := fun s ↦ -u s) hu_d.neg (hdneg ▸ hu'_d.neg)
      (hLneg ▸ hv_d.neg) (by rw [hLneg, hdv_neg]; exact hv'_d.neg) hLLneg
      (by simpa using htop.neg) hZ₀
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hv_d.continuous.continuousOn (s := Icc 0 (max Z₀ 0)))
    refine ⟨max M₀ (max |v Z₀| 2), fun t ht ↦ ?_⟩
    rcases le_total t (max Z₀ 0) with hle | hge
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM₀ t ⟨ht, hle⟩) (le_max_left _ _)
    · have htZ : Z₀ ≤ t := le_trans (le_max_left Z₀ 0) hge
      have h1 : v t ≤ max (v Z₀) 2 := hpos t htZ
      have h2 : -v t ≤ max (-v Z₀) 2 := by simpa [hLneg] using hneg t htZ
      exact le_trans (abs_le.mpr ⟨by linarith [max_le_max_right 2 (neg_le_abs (v Z₀))],
        by linarith [max_le_max_right 2 (le_abs_self (v Z₀))]⟩) (le_max_right _ _)
  obtain ⟨c₁, hv_eq⟩ := eq_const_mul_optimalProfileDeriv_of_linearized_eq_zero hv_d hv'_d hLL hv_bdd
  have hdv_eq : ∀ t, deriv v t = c₁ * optimalProfileDeriv2 t := fun t ↦ by
    rw [funext hv_eq, ((hasDerivAt_optimalProfileDeriv t).const_mul c₁).deriv]
  set F : ℝ → ℝ := fun t ↦ -(v t * deriv u t) + deriv v t * u t
  have hF_lim : ∀ {l : Filter ℝ}, Tendsto u l (𝓝 0) →
      Tendsto (fun t ↦ doubleWellDeriv2 (optimalProfile t)) l (𝓝 2) →
      Tendsto optimalProfileDeriv l (𝓝 0) → Tendsto optimalProfileDeriv2 l (𝓝 0) →
      (Tendsto (deriv (deriv u)) l (𝓝 0) → Tendsto (deriv u) l (𝓝 0)) → Tendsto F l (𝓝 0) := by
    intro l hul hWl hq1 hq2 hdu_imp
    have hvl : Tendsto v l (𝓝 0) := by
      simpa [mul_zero] using (hq1.const_mul c₁).congr fun t ↦ (hv_eq t).symm
    have hdvl : Tendsto (deriv v) l (𝓝 0) := by
      simpa [mul_zero] using (hq2.const_mul c₁).congr fun t ↦ (hdv_eq t).symm
    have hd2l : Tendsto (deriv (deriv u)) l (𝓝 0) :=
      (by simpa using (hWl.mul hul).sub hvl :
        Tendsto (fun t ↦ doubleWellDeriv2 (optimalProfile t) * u t - v t) l (𝓝 0)).congr
        fun t ↦ by dsimp only [v]; rw [linearizedAllenCahnOp_def]; ring
    simpa [mul_zero, neg_zero, add_zero] using ((hvl.mul (hdu_imp hd2l)).neg).add (hdvl.mul hul)
  have hW_bot : Tendsto (fun t ↦ doubleWellDeriv2 (optimalProfile t)) atBot (𝓝 2) := by
    simpa [Function.comp_def, optimalProfile_neg, doubleWellDeriv2_neg] using
      tendsto_doubleWellDeriv2_optimalProfile_atTop.comp tendsto_neg_atBot_atTop
  have hdu_bot_imp : Tendsto (deriv (deriv u)) atBot (𝓝 0) → Tendsto (deriv u) atBot (𝓝 0) := by
    intro hd2_bot
    have hneg_top := tendsto_deriv_atTop_zero_of_tendsto (hu_d.comp differentiable_neg)
      (by rw [show u ∘ Neg.neg = fun s ↦ u (-s) from rfl, funext (deriv_comp_neg_eq hu_d)]
          exact (hu'_d.comp differentiable_neg).neg)
      (hbot.comp tendsto_neg_atTop_atBot)
      (by rw [show u ∘ Neg.neg = fun s ↦ u (-s) from rfl,
            funext (deriv2_comp_neg_eq hu_d hu'_d)]
          exact hd2_bot.comp tendsto_neg_atTop_atBot)
    rw [show u ∘ Neg.neg = fun s ↦ u (-s) from rfl, funext (deriv_comp_neg_eq hu_d)] at hneg_top
    simpa [Function.comp_def] using (hneg_top.comp tendsto_neg_atBot_atTop).neg
  have hF_d : ∀ t, HasDerivAt F (v t ^ 2) t := fun t ↦
    (((hv_d t).hasDerivAt.fun_mul (hu'_d t).hasDerivAt).fun_neg.fun_add
      ((hv'_d t).hasDerivAt.fun_mul (hu_d t).hasDerivAt)).congr_deriv (by
        have hLLt := hLL t; rw [linearizedAllenCahnOp_def] at hLLt
        have hvt : v t = -deriv (deriv u) t + doubleWellDeriv2 (optimalProfile t) * u t := rfl
        rw [show deriv (deriv v) t = doubleWellDeriv2 (optimalProfile t) * v t by linarith, hvt]
        ring)
  have hv_sq_eq : (fun t ↦ v t ^ 2) = fun t ↦ c₁ ^ 2 * optimalProfileDeriv t ^ 2 :=
    funext fun t ↦ by rw [hv_eq t, mul_pow]
  have hint0 : ∫ t : ℝ, v t ^ 2 = 0 := by
    rw [integral_of_hasDerivAt_of_tendsto hF_d
      (by rw [hv_sq_eq]; exact integrable_optimalProfileDeriv_sq.const_mul (c₁ ^ 2))
      (hF_lim hbot hW_bot tendsto_optimalProfileDeriv_atBot tendsto_optimalProfileDeriv2_atBot
        hdu_bot_imp)
      (hF_lim htop tendsto_doubleWellDeriv2_optimalProfile_atTop tendsto_optimalProfileDeriv_atTop
        tendsto_optimalProfileDeriv2_atTop (tendsto_deriv_atTop_zero_of_tendsto hu_d hu'_d htop)),
      sub_self]
  rw [hv_sq_eq, integral_const_mul, ← surfaceTensionConst_def] at hint0
  have hc1_zero : c₁ = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hint0).resolve_right surfaceTensionConst_pos.ne')
  exact eq_zero_of_linearized_eq_zero_of_zero hu_d hu'_d
    (fun t ↦ by change v t = 0; rw [hv_eq t, hc1_zero, zero_mul]) h0
    (bdd_nonneg_of_continuous_tendsto hu_d.continuous htop) z

/-! ### Section 5: Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness for `PhaseField.eq_optimalProfile_of_ode`: `PhaseField.optimalProfile` is
`C²`, solves `q'' = W'(q)`, vanishes at `0`, tends to `±1` at `±∞`, and stays in `(-1, 1)`. -/
theorem optimalProfile_witness :
    ContDiff ℝ 2 optimalProfile ∧
      (∀ z, deriv (deriv optimalProfile) z = doubleWellDeriv (optimalProfile z)) ∧
      optimalProfile 0 = 0 ∧ Tendsto optimalProfile atTop (𝓝 1) ∧
      Tendsto optimalProfile atBot (𝓝 (-1)) ∧ (∀ z, |optimalProfile z| < 1) :=
  ⟨contDiff_optimalProfile, fun z ↦ by
      rw [funext deriv_optimalProfile, deriv_optimalProfileDeriv, optimalProfile_ode],
    optimalProfile_zero, tendsto_optimalProfile_atTop, tendsto_optimalProfile_atBot,
    abs_optimalProfile_lt_one⟩

/-- Non-vacuity witness for `PhaseField.wangProfile`: it is `C²`, vanishes at `0` and `±∞`, and
satisfies `L w = -q''`. -/
theorem wangProfile_witness :
    ContDiff ℝ 2 wangProfile ∧ wangProfile 0 = 0 ∧
      (∀ z, linearizedAllenCahnOp wangProfile z = -optimalProfileDeriv2 z) ∧
      Tendsto wangProfile atTop (𝓝 0) ∧ Tendsto wangProfile atBot (𝓝 0) := by
  refine ⟨contDiff_wangProfile, wangProfile_zero, linearizedAllenCahnOp_wangProfile, ?_, ?_⟩
  · rw [show wangProfile = fun a ↦ a * optimalProfileDeriv a / 2 from funext wangProfile_def]
    simpa [zero_div] using tendsto_mul_optimalProfileDeriv_atTop.div_const 2
  · rw [show wangProfile = fun a ↦ a * optimalProfileDeriv a / 2 from funext wangProfile_def]
    simpa [zero_div] using tendsto_mul_optimalProfileDeriv_atBot.div_const 2

/-- Sharpness witness for `u(0) = 0` in `PhaseField.eq_zero_of_linearized_eq_zero_of_zero` and
`PhaseField.eq_zero_of_iterated_linearized_eq_zero`: `PhaseField.optimalProfileDeriv` is a smooth,
decaying, nonzero solution of both `L u = 0` and `L (L u) = 0`. -/
theorem optimalProfileDeriv_linearized_sharpness :
    ContDiff ℝ 4 optimalProfileDeriv ∧
      (∀ z, linearizedAllenCahnOp optimalProfileDeriv z = 0) ∧
      (∀ z, linearizedAllenCahnOp (linearizedAllenCahnOp optimalProfileDeriv) z = 0) ∧
      Tendsto optimalProfileDeriv atTop (𝓝 0) ∧ Tendsto optimalProfileDeriv atBot (𝓝 0) ∧
      optimalProfileDeriv 0 ≠ 0 := by
  refine ⟨contDiff_optimalProfileDeriv, linearizedAllenCahnOp_optimalProfileDeriv, fun z ↦ ?_,
    tendsto_optimalProfileDeriv_atTop, tendsto_optimalProfileDeriv_atBot,
    (optimalProfileDeriv_pos 0).ne'⟩
  rw [linearizedAllenCahnOp_def, show linearizedAllenCahnOp optimalProfileDeriv = fun _ ↦ 0 from
    funext linearizedAllenCahnOp_optimalProfileDeriv]
  simp

/-- Sharpness witness for the factor `1 / 2` in
`PhaseField.half_optimalProfileDeriv_sq_eq_doubleWell`: at `z = 0`, `W(q(0)) = 1 / 4 ≠ 1 / 2`. -/
theorem doubleWell_optimalProfile_zero_ne_deriv_sq :
    doubleWell (optimalProfile 0) ≠ optimalProfileDeriv 0 ^ 2 := by
  rw [optimalProfile_zero, doubleWell_def, optimalProfileDeriv_zero, div_pow, one_pow,
    Real.sq_sqrt zero_le_two]
  norm_num

end PhaseField
