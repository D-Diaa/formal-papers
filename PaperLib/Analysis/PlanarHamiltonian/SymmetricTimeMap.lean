/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PlanarHamiltonian.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Symmetric Time Map and Huentutripay–Jazar–Véron Regime Analysis

Canonical turning-point, rescaled quarter-period integral, Beta-integral endpoint evaluation,
Huentutripay–Jazar–Véron strict monotonicity, continuity, exact asymptotic limits, and exact range
theorems across all six sign-changing regimes of the planar Hamiltonian system
`x' = y`, `y' = -μ x + ε x |x|^{q - 1}`. Turning-point inversion, velocity-parametrized period
corollaries (`signChangingPeriodByVelocity`), and integer-mode `2π / k` classifications live in
`PaperLib.Analysis.PlanarHamiltonian.SymmetricModes`.

## Main declarations

- **Canonical definitions**: `ODE.IsSignChangingTurningPoint`, `ODE.signChangingTurningPoint`,
  `ODE.signChangingKernel`, `ODE.signChangingIntegrand`, `ODE.signChangingTimeMap`,
  `ODE.signChangingPeriodByVelocity`, `ODE.signChangingTimeMap_eq_rescaled`,
  `ODE.signChangingTimeMap_eq_kernel_integral`.
- **Beta integral anchors**: `ODE.intervalIntegrable_inv_sqrt_one_sub_sq`,
  `ODE.four_mul_integral_inv_sqrt_one_sub_sq`, `ODE.signChangingKernel_planarZeroIntercept_pos_one`,
  `ODE.intervalIntegrable_inv_sqrt_signChangingKernel_zeroIntercept`,
  `ODE.signChangingTimeMap_planarZeroIntercept`.
- **Huentutripay–Jazar–Véron monotonicity & core theory**:
  `ODE.intervalIntegrable_inv_sqrt_kernel_of_lowerBound`,
  `ODE.intervalIntegrable_signChangingIntegrand_of_lowerBound`,
  `ODE.signChangingTimeMap_pos_of_lowerBound`, `ODE.signChangingTimeMap_le_of_lowerBound`,
  `ODE.signChangingTimeMap_lt_of_mul_sub_one_neg`, `ODE.signChangingTimeMap_lt_of_mul_sub_one_pos`,
  `ODE.continuousOn_signChangingTimeMap_of_local_lowerBound`,
  `ODE.signChangingTimeMap_zero_neg_one_scaling`.
- **Six sign-changing regimes** (integrability, `StrictMonoOn`/`StrictAntiOn`, `ContinuousOn`,
  both endpoint limits, and exact image of `signChangingTimeMap`):
  (1) `ε = -1, 1 < q, 0 ≤ μ`; (2) `ε = -1, 1 < q, μ < 0`; (3) `ε = 1, 1 < q, 0 < μ`;
  (4) `ε = -1, -1 < q < 1, 0 ≤ μ`; (5) `ε = -1, 0 < q < 1, μ < 0`; (6) `ε = 1, -1 < q < 1, 0 < μ`.
- **Witnesses**: `ODE.exists_isSignChangingTurningPoint_witnesses`.
-/

@[expose] public section

namespace ODE

open Filter MeasureTheory Set Topology

/-! ### 1. Canonical Turning-Point and Time-Map Definitions -/

/-- Predicate characterizing the first positive turning point `X > 0` of the sign-changing orbit
crossing `(0, s)`: `U(X) = s ^ 2` and `U(x) < s ^ 2` for all `x ∈ [0, X)`. -/
def IsSignChangingTurningPoint (μ ε q X s : ℝ) : Prop :=
  0 < X ∧ planarPotentialU μ ε q X = s ^ 2 ∧ ∀ x ∈ Ico 0 X, planarPotentialU μ ε q x < s ^ 2

theorem isSignChangingTurningPoint_def (μ ε q X s : ℝ) :
    IsSignChangingTurningPoint μ ε q X s = (0 < X ∧ planarPotentialU μ ε q X = s ^ 2 ∧
      ∀ x ∈ Ico 0 X, planarPotentialU μ ε q x < s ^ 2) := rfl

@[simp, grind =] theorem isSignChangingTurningPoint_iff (μ ε q X s : ℝ) :
    IsSignChangingTurningPoint μ ε q X s ↔ 0 < X ∧ planarPotentialU μ ε q X = s ^ 2 ∧
      ∀ x ∈ Ico 0 X, planarPotentialU μ ε q x < s ^ 2 := Iff.rfl

/-- Unconditional uniqueness of the first positive turning point across all real parameters. -/
theorem IsSignChangingTurningPoint.unique {μ ε q s X₁ X₂ : ℝ}
    (h₁ : IsSignChangingTurningPoint μ ε q X₁ s) (h₂ : IsSignChangingTurningPoint μ ε q X₂ s) :
    X₁ = X₂ := by
  rcases lt_trichotomy X₁ X₂ with hlt | rfl | hgt
  · exact absurd h₁.2.1 (ne_of_lt (h₂.2.2 X₁ ⟨h₁.1.le, hlt⟩))
  · rfl
  · exact absurd h₂.2.1 (ne_of_lt (h₁.2.2 X₂ ⟨h₂.1.le, hgt⟩))

theorem existsUnique_isSignChangingTurningPoint_iff (μ ε q s : ℝ) :
    (∃! X : ℝ, IsSignChangingTurningPoint μ ε q X s) ↔
      ∃ X : ℝ, IsSignChangingTurningPoint μ ε q X s :=
  ⟨fun h ↦ h.exists, fun ⟨X, hX⟩ ↦ ⟨X, hX, fun _ hY ↦ hY.unique hX⟩⟩

/-- Canonical first positive turning point `sInf {X > 0 | U(X) = s ^ 2}`. Equals `X` whenever
`IsSignChangingTurningPoint μ ε q X s` holds. -/
noncomputable def signChangingTurningPoint (μ ε q s : ℝ) : ℝ :=
  sInf {X : ℝ | 0 < X ∧ planarPotentialU μ ε q X = s ^ 2}

theorem signChangingTurningPoint_def (μ ε q : ℝ) :
    signChangingTurningPoint μ ε q =
      fun s ↦ sInf {X : ℝ | 0 < X ∧ planarPotentialU μ ε q X = s ^ 2} := rfl

@[simp, grind =] theorem signChangingTurningPoint_apply (μ ε q s : ℝ) :
    signChangingTurningPoint μ ε q s =
      sInf {X : ℝ | 0 < X ∧ planarPotentialU μ ε q X = s ^ 2} := rfl

theorem IsSignChangingTurningPoint.eq_signChangingTurningPoint {μ ε q X s : ℝ}
    (h : IsSignChangingTurningPoint μ ε q X s) : signChangingTurningPoint μ ε q s = X := by
  refine IsLeast.csInf_eq ⟨⟨h.1, h.2.1⟩, fun Y hY ↦ ?_⟩
  by_contra hlt; exact absurd hY.2 (ne_of_lt (h.2.2 Y ⟨hY.1.le, not_le.mp hlt⟩))

theorem signChangingTurningPoint_spec {μ ε q s : ℝ}
    (h : ∃ X : ℝ, IsSignChangingTurningPoint μ ε q X s) :
    IsSignChangingTurningPoint μ ε q (signChangingTurningPoint μ ε q s) s := by
  obtain ⟨X, hX⟩ := h; rwa [hX.eq_signChangingTurningPoint]

/-- Rescaled potential difference kernel `D(τ) = (U(X) - U(X * τ)) / X ^ 2`. -/
noncomputable def signChangingKernel (μ ε q X τ : ℝ) : ℝ :=
  μ * (1 - τ ^ 2) - 2 * ε / (q + 1) * X ^ (q - 1) * (1 - τ ^ (q + 1))

theorem signChangingKernel_def (μ ε q X : ℝ) : signChangingKernel μ ε q X =
    fun τ ↦ μ * (1 - τ ^ 2) - 2 * ε / (q + 1) * X ^ (q - 1) * (1 - τ ^ (q + 1)) := rfl

@[simp, grind =] theorem signChangingKernel_apply (μ ε q X τ : ℝ) : signChangingKernel μ ε q X τ =
    μ * (1 - τ ^ 2) - 2 * ε / (q + 1) * X ^ (q - 1) * (1 - τ ^ (q + 1)) := rfl

/-- Rescaled time-map integrand `(√(U(X) - U(X * τ)))⁻¹`. -/
noncomputable def signChangingIntegrand (μ ε q X τ : ℝ) : ℝ :=
  (Real.sqrt (planarPotentialU μ ε q X - planarPotentialU μ ε q (X * τ)))⁻¹

theorem signChangingIntegrand_def (μ ε q X : ℝ) : signChangingIntegrand μ ε q X =
    fun τ ↦ (Real.sqrt (planarPotentialU μ ε q X - planarPotentialU μ ε q (X * τ)))⁻¹ := rfl

@[simp, grind =] theorem signChangingIntegrand_apply (μ ε q X τ : ℝ) :
    signChangingIntegrand μ ε q X τ =
      (Real.sqrt (planarPotentialU μ ε q X - planarPotentialU μ ε q (X * τ)))⁻¹ := rfl

/-- Quarter-period time map `T(X) = 4 ∫_0^X (√(U(X) - U(x)))⁻¹ dx` for sign-changing orbits. -/
noncomputable def signChangingTimeMap (μ ε q X : ℝ) : ℝ :=
  4 * ∫ x in (0 : ℝ)..X, (Real.sqrt (planarPotentialU μ ε q X - planarPotentialU μ ε q x))⁻¹

theorem signChangingTimeMap_def (μ ε q : ℝ) : signChangingTimeMap μ ε q =
    fun X ↦ 4 * ∫ x in (0 : ℝ)..X,
      (Real.sqrt (planarPotentialU μ ε q X - planarPotentialU μ ε q x))⁻¹ := rfl

@[simp, grind =] theorem signChangingTimeMap_apply (μ ε q X : ℝ) : signChangingTimeMap μ ε q X =
    4 * ∫ x in (0 : ℝ)..X,
      (Real.sqrt (planarPotentialU μ ε q X - planarPotentialU μ ε q x))⁻¹ := rfl

/-- Sign-changing period function parametrized by initial velocity `s` on the `y`-axis. -/
noncomputable def signChangingPeriodByVelocity (μ ε q s : ℝ) : ℝ :=
  signChangingTimeMap μ ε q (signChangingTurningPoint μ ε q s)

theorem signChangingPeriodByVelocity_def (μ ε q : ℝ) : signChangingPeriodByVelocity μ ε q =
    fun s ↦ signChangingTimeMap μ ε q (signChangingTurningPoint μ ε q s) := rfl

@[simp, grind =] theorem signChangingPeriodByVelocity_apply (μ ε q s : ℝ) :
    signChangingPeriodByVelocity μ ε q s =
      signChangingTimeMap μ ε q (signChangingTurningPoint μ ε q s) := rfl

/-- Algebraic factorization `U(X) - U(X * τ) = X ^ 2 * signChangingKernel μ ε q X τ`. -/
theorem planarPotentialU_sub_mul_eq {μ ε q X τ : ℝ} (hX : 0 < X) (hτ : 0 ≤ τ) :
    planarPotentialU μ ε q X - planarPotentialU μ ε q (X * τ) =
      X ^ 2 * signChangingKernel μ ε q X τ := by
  have hpow : X ^ (q + 1) = X ^ 2 * X ^ (q - 1) := by
    calc X ^ (q + 1) = X ^ ((2 : ℝ) + (q - 1)) := by ring_nf
      _ = X ^ (2 : ℝ) * X ^ (q - 1) := Real.rpow_add hX 2 (q - 1)
      _ = X ^ 2 * X ^ (q - 1) := by rw [Real.rpow_two]
  rw [planarPotentialU_apply, planarPotentialU_apply, signChangingKernel_apply,
    abs_of_pos hX, abs_of_nonneg (mul_nonneg hX.le hτ), Real.mul_rpow hX.le hτ, hpow]; ring

theorem mul_signChangingIntegrand_eq_inv_sqrt_kernel {μ ε q X τ : ℝ} (hX : 0 < X) (hτ : 0 ≤ τ) :
    X * signChangingIntegrand μ ε q X τ = (Real.sqrt (signChangingKernel μ ε q X τ))⁻¹ := by
  rw [signChangingIntegrand_apply, planarPotentialU_sub_mul_eq hX hτ,
    Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX.le, mul_inv, mul_inv_cancel_left₀ hX.ne']

/-- Rescaling substitution `x = X * τ` turning `0..X` into `0..1`. -/
theorem signChangingTimeMap_eq_rescaled (μ ε q : ℝ) {X : ℝ} (hX : 0 < X) :
    signChangingTimeMap μ ε q X = 4 * ∫ τ in (0 : ℝ)..1, X * signChangingIntegrand μ ε q X τ := by
  rw [signChangingTimeMap_apply]; congr 1
  have h := intervalIntegral.integral_comp_mul_left
    (fun x ↦ (Real.sqrt (planarPotentialU μ ε q X - planarPotentialU μ ε q x))⁻¹)
    (a := (0 : ℝ)) (b := 1) hX.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  rw [intervalIntegral.integral_const_mul, signChangingIntegrand_def, h,
    mul_inv_cancel_left₀ hX.ne']

/-- Kernel integral form `signChangingTimeMap μ ε q X = 4 ∫_0^1 (√(signChangingKernel ...))⁻¹`. -/
theorem signChangingTimeMap_eq_kernel_integral (μ ε q : ℝ) {X : ℝ} (hX : 0 < X) :
    signChangingTimeMap μ ε q X =
      4 * ∫ τ in (0 : ℝ)..1, (Real.sqrt (signChangingKernel μ ε q X τ))⁻¹ := by
  rw [signChangingTimeMap_eq_rescaled μ ε q hX]; congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le zero_le_one] at hτ
  exact mul_signChangingIntegrand_eq_inv_sqrt_kernel hX hτ.1

/-! ### 2. Half-Period Beta Integral Anchors -/

private lemma beta_one_half_one_half : ProbabilityTheory.beta (1 / 2) (1 / 2) = Real.pi := by
  rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq]
  norm_num [Real.Gamma_one, Real.mul_self_sqrt Real.pi_pos.le]

private lemma image_rpow_Ioo_unit {p : ℝ} (hp : 0 < p) :
    (fun τ : ℝ ↦ τ ^ p) '' Ioo 0 1 = Ioo 0 1 := by
  ext u; constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨Real.rpow_pos_of_pos hτ.1 _, Real.rpow_lt_one hτ.1.le hτ.2 hp⟩
  · intro hu
    refine ⟨u ^ p⁻¹, ⟨Real.rpow_pos_of_pos hu.1 _,
      Real.rpow_lt_one hu.1.le hu.2 (inv_pos.mpr hp)⟩, ?_⟩
    dsimp only; rw [← Real.rpow_mul hu.1.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- Interval integrability of `(√(1 - τ ^ 2))⁻¹` on `[0, 1]`. -/
theorem intervalIntegrable_inv_sqrt_one_sub_sq :
    IntervalIntegrable (fun τ : ℝ ↦ (Real.sqrt (1 - τ ^ 2))⁻¹) volume 0 1 := by
  have h := TauCeti.intervalIntegrable_one_sub_rpow_rpow (p := (2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  refine h.congr_uIoo fun τ hτ ↦ ?_
  rw [uIoo_of_le zero_le_one] at hτ
  have hpos : 0 < 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
  dsimp only
  rw [Real.rpow_two, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le,
    Real.sqrt_eq_rpow]

/-- Half-period Beta integral anchor: `4 * ∫ τ in 0..1, (√(1 - τ ^ 2))⁻¹ = 2 * π`. -/
theorem four_mul_integral_inv_sqrt_one_sub_sq :
    4 * ∫ τ in (0 : ℝ)..1, (Real.sqrt (1 - τ ^ 2))⁻¹ = 2 * Real.pi := by
  have h := TauCeti.integral_one_sub_rpow_rpow (p := (2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  have hcongr : (∫ τ in (0 : ℝ)..1, (Real.sqrt (1 - τ ^ 2))⁻¹) =
      ∫ τ in (0 : ℝ)..1, (1 - τ ^ (2 : ℝ)) ^ ((1 / 2 : ℝ) - 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with τ hτ
    rw [uIoc_of_le zero_le_one] at hτ
    by_cases h1 : τ = 1
    · subst h1; norm_num
    · have hpos : 0 < 1 - τ ^ 2 := by nlinarith [hτ.1, lt_of_le_of_ne hτ.2 h1]
      rw [Real.rpow_two, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg hpos.le, Real.sqrt_eq_rpow]
  rw [hcongr, h, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, beta_one_half_one_half]; ring

/-- Kernel factorization at the homoclinic zero intercept `x_* = planarZeroIntercept μ q` for
`ε = 1, 0 < μ, -1 < q < 1`. -/
theorem signChangingKernel_planarZeroIntercept_pos_one {μ q τ : ℝ} (hμ : 0 < μ) (hq0 : -1 < q)
    (hq1 : q < 1) (hτ : 0 ≤ τ) :
    signChangingKernel μ 1 q (planarZeroIntercept μ q) τ =
      μ * τ ^ (q + 1) * (1 - τ ^ (1 - q)) := by
  have hq1_pos : 0 < q + 1 := by linarith
  rw [signChangingKernel_apply, planarZeroIntercept_rpow_sub_one μ hq0 hq1.ne, abs_of_pos hμ,
    show 2 * 1 / (q + 1) * ((q + 1) * μ / 2) = μ by field_simp [hq1_pos.ne']]
  rcases hτ.eq_or_lt with rfl | hτpos
  · simp [Real.zero_rpow hq1_pos.ne']
  · have hmul : τ ^ (q + 1) * τ ^ (1 - q) = τ ^ 2 := by
      rw [← Real.rpow_add hτpos, show (q + 1) + (1 - q) = (2 : ℝ) by ring, Real.rpow_two]
    linarith [mul_sub (μ * τ ^ (q + 1)) 1 (τ ^ (1 - q)),
      show μ * τ ^ (q + 1) * τ ^ (1 - q) = μ * τ ^ 2 by rw [mul_assoc, hmul]]

private lemma abs_deriv_homoclinic_sub {q τ : ℝ} (hq1 : q < 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    |(1 - q) * τ ^ ((1 - q) - 1)| •
      ((τ ^ (1 - q)) ^ ((1 / 2 : ℝ) - 1) * (1 - τ ^ (1 - q)) ^ ((1 / 2 : ℝ) - 1)) =
      (1 - q) * (Real.sqrt (τ ^ (q + 1) * (1 - τ ^ (1 - q))))⁻¹ := by
  have hp : 0 < 1 - q := sub_pos.mpr hq1
  have hτ0 : 0 < τ := hτ.1
  have h1τ : 0 < 1 - τ ^ (1 - q) := sub_pos.mpr (Real.rpow_lt_one hτ0.le hτ.2 hp)
  rw [smul_eq_mul, abs_of_nonneg (by positivity), ← Real.rpow_mul hτ0.le]
  have he1 : τ ^ ((1 - q) - 1) * τ ^ ((1 - q) * ((1 / 2 : ℝ) - 1)) =
      (Real.sqrt (τ ^ (q + 1)))⁻¹ := by
    rw [← Real.rpow_add hτ0, Real.sqrt_eq_rpow, ← Real.rpow_mul hτ0.le, ← Real.rpow_neg hτ0.le]
    congr 1; ring
  have he2 : (1 - τ ^ (1 - q)) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (1 - τ ^ (1 - q)))⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1τ.le, Real.sqrt_eq_rpow]
  rw [Real.sqrt_mul (Real.rpow_nonneg hτ0.le _), mul_inv, ← he1, ← he2]; ring

/-- Interval integrability of the homoclinic-endpoint integrand at `x_* = planarZeroIntercept μ q`
for `ε = 1, 0 < μ, -1 < q < 1`. -/
theorem intervalIntegrable_inv_sqrt_signChangingKernel_zeroIntercept {μ q : ℝ} (hμ : 0 < μ)
    (hq0 : -1 < q) (hq1 : q < 1) :
    IntervalIntegrable
      (fun τ : ℝ ↦ (Real.sqrt (signChangingKernel μ 1 q (planarZeroIntercept μ q) τ))⁻¹)
      volume 0 1 := by
  have hp : 0 < 1 - q := sub_pos.mpr hq1
  have hbeta : IntegrableOn
      (fun u : ℝ ↦ u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1)) (Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsub := (integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    measurableSet_Ioo
    (fun τ hτ ↦ (Real.hasDerivAt_rpow_const (p := 1 - q) (Or.inl hτ.1.ne')).hasDerivWithinAt)
    ((Real.rpow_left_injOn hp.ne').mono fun _ hτ ↦ hτ.1.le)
    (fun u : ℝ ↦ u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1))).mp
      (by rwa [image_rpow_Ioo_unit hp])
  have h1 : IntegrableOn (fun τ : ℝ ↦ (1 - q) * (Real.sqrt (τ ^ (q + 1) * (1 - τ ^ (1 - q))))⁻¹)
      (Ioo 0 1) := hsub.congr_fun (fun _ hτ ↦ abs_deriv_homoclinic_sub hq1 hτ) measurableSet_Ioo
  have h2 : IntegrableOn (fun τ : ℝ ↦ ((1 - q) * Real.sqrt μ)⁻¹ *
      ((1 - q) * (Real.sqrt (τ ^ (q + 1) * (1 - τ ^ (1 - q))))⁻¹)) (Ioo 0 1) :=
    h1.const_mul _
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (h2.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioo)
  dsimp only
  rw [signChangingKernel_planarZeroIntercept_pos_one hμ hq0 hq1 hτ.1.le, mul_assoc,
    Real.sqrt_mul hμ.le, mul_inv]
  field_simp [hp.ne', (Real.sqrt_pos.mpr hμ).ne']

/-- Exact homoclinic endpoint time map value in the sublinear focusing regime (`ε = 1, -1 < q < 1,
0 < μ`): `T(x_*) = 4π / ((1 - q) √μ)`. -/
theorem signChangingTimeMap_planarZeroIntercept {μ q : ℝ} (hμ : 0 < μ) (hq0 : -1 < q)
    (hq1 : q < 1) :
    signChangingTimeMap μ 1 q (planarZeroIntercept μ q) =
      4 * Real.pi / ((1 - q) * Real.sqrt μ) := by
  have hp : 0 < 1 - q := sub_pos.mpr hq1
  have hjac := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (fun τ hτ ↦ (Real.hasDerivAt_rpow_const (p := 1 - q) (Or.inl hτ.1.ne')).hasDerivWithinAt)
    ((Real.rpow_left_injOn hp.ne').mono fun _ hτ ↦ hτ.1.le)
    (fun u : ℝ ↦ u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1))
  rw [image_rpow_Ioo_unit hp,
    setIntegral_congr_fun measurableSet_Ioo (fun _ hτ ↦ abs_deriv_homoclinic_sub hq1 hτ),
    integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) (by norm_num),
    beta_one_half_one_half] at hjac
  rw [signChangingTimeMap_eq_kernel_integral μ 1 q (planarZeroIntercept_pos hμ.ne' hq0),
    intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hrew : (∫ τ in Ioo (0 : ℝ) 1,
        (Real.sqrt (signChangingKernel μ 1 q (planarZeroIntercept μ q) τ))⁻¹) =
      (Real.sqrt μ)⁻¹ * ∫ τ in Ioo (0 : ℝ) 1, (Real.sqrt (τ ^ (q + 1) * (1 - τ ^ (1 - q))))⁻¹ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    rw [signChangingKernel_planarZeroIntercept_pos_one hμ hq0 hq1 hτ.1.le, mul_assoc,
      Real.sqrt_mul hμ.le, mul_inv]
  rw [hrew, show ∫ τ in Ioo (0 : ℝ) 1, (Real.sqrt (τ ^ (q + 1) * (1 - τ ^ (1 - q))))⁻¹ =
      Real.pi / (1 - q) by rw [eq_div_iff hp.ne', mul_comm, hjac]]
  field_simp [hp.ne', (Real.sqrt_pos.mpr hμ).ne']

/-! ### 3. Unified Kernel Bounds, Integrability, HJV Monotonicity, Continuity & Limits -/

private lemma one_sub_sq_le_one_sub_rpow_of_one_lt {q τ : ℝ} (hq : 1 < q)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : 1 - τ ^ 2 ≤ 1 - τ ^ (q + 1) := by
  have : τ ^ (q + 1) ≤ τ ^ 2 := Real.rpow_two τ ▸
    Real.rpow_le_rpow_of_exponent_ge' hτ.1 hτ.2 (by norm_num) (by linarith)
  linarith

private lemma one_sub_rpow_le_one_sub_sq_of_lt_one {q τ : ℝ} (hq0 : -1 < q) (hq1 : q < 1)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : 1 - τ ^ (q + 1) ≤ 1 - τ ^ 2 := by
  have : τ ^ 2 ≤ τ ^ (q + 1) := Real.rpow_two τ ▸
    Real.rpow_le_rpow_of_exponent_ge' hτ.1 hτ.2 (by linarith) (by linarith)
  linarith

private lemma one_sub_rpow_chord_eq {q τ : ℝ} (hq : -1 < q) (hτ : τ ∈ Ico (0 : ℝ) 1) :
    ∃ ξ ∈ Ioo (τ ^ 2) 1, 1 - τ ^ (q + 1) = (q + 1) / 2 * ξ ^ ((q + 1) / 2 - 1) * (1 - τ ^ 2) := by
  have hu : τ ^ 2 < 1 := by nlinarith [hτ.1, hτ.2]
  have hp : 0 < (q + 1) / 2 := by linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ ((q + 1) / 2))
    (fun t ↦ (q + 1) / 2 * t ^ ((q + 1) / 2 - 1)) hu
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp.le)
    (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt (sq_nonneg τ) ht.1).ne'))
  have h1 := (eq_div_iff (sub_pos.mpr hu).ne').mp hslope
  have hpow : (τ ^ 2) ^ ((q + 1) / 2) = τ ^ (q + 1) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hτ.1]; congr 1; ring
  rw [Real.one_rpow, hpow] at h1; exact ⟨ξ, hξ, by linarith⟩

private lemma one_sub_rpow_le_mul_one_sub_sq_of_one_lt {q τ : ℝ} (hq : 1 < q)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : 1 - τ ^ (q + 1) ≤ (q + 1) / 2 * (1 - τ ^ 2) := by
  rcases eq_or_lt_of_le hτ.2 with rfl | hlt
  · simp [Real.one_rpow]
  · obtain ⟨ξ, hξ, heq⟩ := one_sub_rpow_chord_eq (q := q) (by linarith) ⟨hτ.1, hlt⟩
    have hξp : ξ ^ ((q + 1) / 2 - 1) ≤ 1 :=
      Real.rpow_le_one ((sq_nonneg τ).trans hξ.1.le) hξ.2.le (by linarith)
    rw [heq]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by nlinarith [hτ.1, hlt])

private lemma mul_one_sub_sq_le_one_sub_rpow_of_lt_one {q τ : ℝ} (hq0 : -1 < q) (hq1 : q < 1)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : (q + 1) / 2 * (1 - τ ^ 2) ≤ 1 - τ ^ (q + 1) := by
  rcases eq_or_lt_of_le hτ.2 with rfl | hlt
  · simp [Real.one_rpow]
  · obtain ⟨ξ, hξ, heq⟩ := one_sub_rpow_chord_eq hq0 ⟨hτ.1, hlt⟩
    have hξpos : 0 < ξ := lt_of_le_of_lt (sq_nonneg τ) hξ.1
    have hξp : 1 ≤ ξ ^ ((q + 1) / 2 - 1) := by
      rw [show (q + 1) / 2 - 1 = -(1 - (q + 1) / 2) by ring, Real.rpow_neg hξpos.le]
      exact one_le_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hξpos _,
        Real.rpow_le_one hξpos.le hξ.2.le (by linarith)⟩
    rw [heq]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by nlinarith [hτ.1, hlt])

private lemma nonneg_on_unit_of_second_deriv {h g g' : ℝ → ℝ}
    (hhc : ContinuousOn h (Icc 0 1)) (hgc : ContinuousOn g (Icc 0 1))
    (hh1 : h 1 = 0) (hg1 : g 1 = 0)
    (hhd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (g t) t)
    (hgd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hg'_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ g' t) : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ h τ := by
  have hg_mono : MonotoneOn g (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hgc
    (fun t ht ↦ (hgd t (by simpa using ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; rw [(hgd t ht).deriv]; exact hg'_nonneg t ht)
  have hh_anti : AntitoneOn h (Icc 0 1) := antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hhc
    (fun t ht ↦ (hhd t (by simpa using ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hhd t ht).deriv]
      linarith [hg_mono ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2.le])
  intro τ hτ; linarith [hh_anti hτ ⟨zero_le_one, le_rfl⟩ hτ.2]

private lemma quad_sub_bound_of_sign {q s τ : ℝ} (hq0 : 0 < q) (hs : ∀ t ∈ Ioo (0 : ℝ) 1,
    0 ≤ s * (1 - t ^ (q - 1))) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    s * (1 - τ ^ 2 - 2 / (q + 1) * (1 - τ ^ (q + 1))) ≤ s * (q - 1) * (1 - τ) ^ 2 := by
  have hq1 : 0 < q + 1 := by linarith
  have hge := nonneg_on_unit_of_second_deriv
    (h := fun t ↦ s * ((q - 1) * (1 - t) ^ 2 - (1 - t ^ 2 - 2 / (q + 1) * (1 - t ^ (q + 1)))))
    (g := fun t ↦ s * (-2 * (q - 1) * (1 - t) + 2 * t - 2 * t ^ q))
    (g' := fun t ↦ 2 * q * (s * (1 - t ^ (q - 1))))
    (continuousOn_const.mul ((((continuousOn_const.sub continuousOn_id).pow 2).const_mul _).sub
      ((continuousOn_const.sub (continuousOn_id.pow 2)).sub
        ((continuousOn_const.sub
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq1.le)).const_mul _))))
    (continuousOn_const.mul ((((continuousOn_const.sub continuousOn_id).const_mul _).add
      (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le))))
    (by simp [Real.one_rpow]) (by simp [Real.one_rpow])
    (fun t ht ↦ by
      refine ((((((hasDerivAt_const t 1).sub (hasDerivAt_id t)).pow 2).const_mul (q - 1)).sub
        (((hasDerivAt_const t 1).sub (hasDerivAt_pow 2 t)).sub
          (((hasDerivAt_const t 1).sub (Real.hasDerivAt_rpow_const (p := q + 1)
            (Or.inl ht.1.ne'))).const_mul (2 / (q + 1))))).const_mul s).congr_deriv ?_
      simp only [Pi.sub_apply, id_eq, add_sub_cancel_right]; field_simp [hq1.ne']; ring)
    (fun t ht ↦ by
      refine ((((((hasDerivAt_const t 1).sub (hasDerivAt_id t)).const_mul (-2 * (q - 1))).add
        ((hasDerivAt_id t).const_mul 2)).sub
        ((Real.hasDerivAt_rpow_const (p := q) (Or.inl ht.1.ne')).const_mul 2)).const_mul
          s).congr_deriv ?_; ring)
    (fun t ht ↦ mul_nonneg (by positivity) (hs t ht)) τ hτ
  linarith

private lemma one_sub_sq_sub_div_le_sq_of_one_lt {q τ : ℝ} (hq : 1 < q)
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    1 - τ ^ 2 - 2 / (q + 1) * (1 - τ ^ (q + 1)) ≤ (q - 1) * (1 - τ) ^ 2 := by
  simpa using quad_sub_bound_of_sign (s := 1) (by linarith) (fun t ht ↦ by
    have := Real.rpow_le_one ht.1.le ht.2.le (by linarith : 0 ≤ q - 1); linarith) hτ

private lemma div_sub_one_sub_sq_le_sq_of_lt_one {q τ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    2 / (q + 1) * (1 - τ ^ (q + 1)) - (1 - τ ^ 2) ≤ (1 - q) * (1 - τ) ^ 2 := by
  have h := quad_sub_bound_of_sign (s := -1) hq0 (fun t ht ↦ by
    have hle : 1 ≤ t ^ (q - 1) := by
      rw [show q - 1 = -(1 - q) by ring, Real.rpow_neg ht.1.le]
      exact one_le_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos ht.1 _,
        Real.rpow_le_one ht.1.le ht.2.le (by linarith)⟩
    linarith) hτ
  linarith

private lemma ae_mem_Ioo_or_not_mem_uIoc :
    ∀ᵐ τ : ℝ ∂volume, τ ∈ Ioo (0 : ℝ) 1 ∨ τ ∉ uIoc (0 : ℝ) 1 := by
  rw [uIoc_of_le zero_le_one]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with τ hτ
  by_cases hm : τ ∈ Ioc (0 : ℝ) 1
  · exact Or.inl ⟨hm.1, lt_of_le_of_ne hm.2 hτ⟩
  · exact Or.inr hm

/-- Core integrability criterion: if `signChangingKernel μ ε q X τ ≥ C * (1 - τ ^ 2)` on `[0, 1)`
with `0 < C` and `-1 < q`, then `(√(signChangingKernel μ ε q X τ))⁻¹` is interval integrable on
`[0, 1]`. -/
theorem intervalIntegrable_inv_sqrt_kernel_of_lowerBound {μ ε q X C : ℝ} (hq : -1 < q)
    (hC : 0 < C) (hlb : ∀ τ ∈ Ico (0 : ℝ) 1, C * (1 - τ ^ 2) ≤ signChangingKernel μ ε q X τ) :
    IntervalIntegrable (fun τ : ℝ ↦ (Real.sqrt (signChangingKernel μ ε q X τ))⁻¹) volume 0 1 := by
  have hdom : IntegrableOn (fun τ : ℝ ↦ (Real.sqrt C)⁻¹ * (Real.sqrt (1 - τ ^ 2))⁻¹) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_inv_sqrt_one_sub_sq.const_mul _)
  have hcont : ContinuousOn (fun τ : ℝ ↦ (Real.sqrt (signChangingKernel μ ε q X τ))⁻¹) (Ioo 0 1) :=
    ContinuousOn.inv₀ (ContinuousOn.sqrt <|
      (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2))).sub
        (continuousOn_const.mul (continuousOn_const.sub
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))))) fun τ hτ ↦
      (Real.sqrt_pos.mpr ((mul_pos hC (by nlinarith [hτ.1, hτ.2])).trans_le
        (hlb τ ⟨hτ.1.le, hτ.2⟩))).ne'
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    ← mul_inv, ← Real.sqrt_mul hC.le]
  exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hC (by nlinarith [hτ.1, hτ.2])))
    (Real.sqrt_le_sqrt (hlb τ ⟨hτ.1.le, hτ.2⟩))

/-- Physical-coordinate integrability of `(√(U(X) - U(x)))⁻¹` on `[0, X]` from a kernel lower
bound. -/
theorem intervalIntegrable_signChangingIntegrand_of_lowerBound {μ ε q X C : ℝ} (hq : -1 < q)
    (hX : 0 < X) (hC : 0 < C)
    (hlb : ∀ τ ∈ Ico (0 : ℝ) 1, C * (1 - τ ^ 2) ≤ signChangingKernel μ ε q X τ) :
    IntervalIntegrable (fun x : ℝ ↦
      (Real.sqrt (planarPotentialU μ ε q X - planarPotentialU μ ε q x))⁻¹) volume 0 X := by
  have hmul : IntervalIntegrable (fun τ : ℝ ↦ signChangingIntegrand μ ε q X τ) volume 0 1 := by
    refine ((intervalIntegrable_inv_sqrt_kernel_of_lowerBound hq hC hlb).const_mul X⁻¹).congr_uIoo
      fun τ hτ ↦ by
        rw [uIoo_of_le zero_le_one] at hτ; dsimp only
        rw [← mul_signChangingIntegrand_eq_inv_sqrt_kernel hX hτ.1.le, inv_mul_cancel_left₀ hX.ne']
  have hcomp := hmul.comp_mul_left (c := X⁻¹)
  simp only [zero_div, one_div, inv_inv] at hcomp
  exact hcomp.congr_uIoo fun x _ ↦ by
    simp only [signChangingIntegrand_apply, mul_inv_cancel_left₀ hX.ne']

/-- Strict positivity of `signChangingTimeMap` under a positive kernel lower bound. -/
theorem signChangingTimeMap_pos_of_lowerBound {μ ε q X C : ℝ} (hq : -1 < q) (hX : 0 < X)
    (hC : 0 < C) (hlb : ∀ τ ∈ Ico (0 : ℝ) 1, C * (1 - τ ^ 2) ≤ signChangingKernel μ ε q X τ) :
    0 < signChangingTimeMap μ ε q X := by
  rw [signChangingTimeMap_eq_kernel_integral μ ε q hX]
  exact mul_pos (by norm_num) (intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_inv_sqrt_kernel_of_lowerBound hq hC hlb)
    (fun τ hτ ↦ inv_pos.mpr (Real.sqrt_pos.mpr
      ((mul_pos hC (by nlinarith [hτ.1, hτ.2])).trans_le (hlb τ ⟨hτ.1.le, hτ.2⟩)))) zero_lt_one)

/-- Quantitative upper bound `T(X) ≤ 2π / √C` under a positive kernel lower bound
`C * (1 - τ ^ 2)`. -/
theorem signChangingTimeMap_le_of_lowerBound {μ ε q X C : ℝ} (hq : -1 < q) (hX : 0 < X)
    (hC : 0 < C) (hlb : ∀ τ ∈ Ico (0 : ℝ) 1, C * (1 - τ ^ 2) ≤ signChangingKernel μ ε q X τ) :
    signChangingTimeMap μ ε q X ≤ 2 * Real.pi / Real.sqrt C := by
  rw [signChangingTimeMap_eq_kernel_integral μ ε q hX]
  have hdom : IntervalIntegrable
      (fun τ : ℝ ↦ (Real.sqrt C)⁻¹ * (Real.sqrt (1 - τ ^ 2))⁻¹) volume 0 1 :=
    intervalIntegrable_inv_sqrt_one_sub_sq.const_mul _
  have hle : (∫ τ in (0 : ℝ)..1, (Real.sqrt (signChangingKernel μ ε q X τ))⁻¹) ≤
      ∫ τ in (0 : ℝ)..1, (Real.sqrt C)⁻¹ * (Real.sqrt (1 - τ ^ 2))⁻¹ := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one
      (intervalIntegrable_inv_sqrt_kernel_of_lowerBound hq hC hlb) hdom ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with τ hτ hmem
    have hlt : τ < 1 := lt_of_le_of_ne hmem.2 hτ
    have h1 : 0 < 1 - τ ^ 2 := by nlinarith [hmem.1, hlt]
    rw [← mul_inv, ← Real.sqrt_mul hC.le]
    exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hC h1))
      (Real.sqrt_le_sqrt (hlb τ ⟨hmem.1, hlt⟩))
  calc 4 * ∫ τ in (0 : ℝ)..1, (Real.sqrt (signChangingKernel μ ε q X τ))⁻¹
    _ ≤ 4 * ∫ τ in (0 : ℝ)..1, (Real.sqrt C)⁻¹ * (Real.sqrt (1 - τ ^ 2))⁻¹ :=
      mul_le_mul_of_nonneg_left hle (by norm_num)
    _ = (Real.sqrt C)⁻¹ * (4 * ∫ τ in (0 : ℝ)..1, (Real.sqrt (1 - τ ^ 2))⁻¹) := by
      rw [intervalIntegral.integral_const_mul]; ring
    _ = 2 * Real.pi / Real.sqrt C := by
      rw [four_mul_integral_inv_sqrt_one_sub_sq, div_eq_mul_inv, mul_comm]

private lemma signChangingTimeMap_lt_of_kernel_lt {μ ε q X₁ X₂ C₁ C₂ : ℝ} (hq : -1 < q)
    (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hlb₁ : ∀ τ ∈ Ico (0 : ℝ) 1, C₁ * (1 - τ ^ 2) ≤ signChangingKernel μ ε q X₁ τ)
    (hlb₂ : ∀ τ ∈ Ico (0 : ℝ) 1, C₂ * (1 - τ ^ 2) ≤ signChangingKernel μ ε q X₂ τ)
    (hk : ∀ τ ∈ Ioo (0 : ℝ) 1, signChangingKernel μ ε q X₂ τ < signChangingKernel μ ε q X₁ τ) :
    signChangingTimeMap μ ε q X₁ < signChangingTimeMap μ ε q X₂ := by
  rw [signChangingTimeMap_eq_kernel_integral μ ε q hX₁,
    signChangingTimeMap_eq_kernel_integral μ ε q hX₂]
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  have hi₁ := intervalIntegrable_inv_sqrt_kernel_of_lowerBound hq hC₁ hlb₁
  have hi₂ := intervalIntegrable_inv_sqrt_kernel_of_lowerBound hq hC₂ hlb₂
  rw [← sub_pos, ← intervalIntegral.integral_sub hi₂ hi₁]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi₂.sub hi₁) (fun τ hτ ↦ ?_) zero_lt_one
  have hK₂ : 0 < signChangingKernel μ ε q X₂ τ :=
    (mul_pos hC₂ (by nlinarith [hτ.1, hτ.2])).trans_le (hlb₂ τ ⟨hτ.1.le, hτ.2⟩)
  exact sub_pos.mpr (inv_strictAnti₀ (Real.sqrt_pos.mpr hK₂)
    (Real.sqrt_lt_sqrt hK₂.le (hk τ hτ)))

private lemma kernel_sub_eq {μ ε q X₁ X₂ τ : ℝ} :
    signChangingKernel μ ε q X₂ τ - signChangingKernel μ ε q X₁ τ =
      2 / (q + 1) * (-(ε * (X₂ ^ (q - 1) - X₁ ^ (q - 1)))) * (1 - τ ^ (q + 1)) := by
  rw [signChangingKernel_apply, signChangingKernel_apply]; ring

private lemma rpow_sub_one_lt_of_lt {q X₁ X₂ : ℝ} (hX₁ : 0 < X₁) (hlt : X₁ < X₂) :
    (1 < q → X₁ ^ (q - 1) < X₂ ^ (q - 1)) ∧ (q < 1 → X₂ ^ (q - 1) < X₁ ^ (q - 1)) := by
  refine ⟨fun hq ↦ Real.rpow_lt_rpow hX₁.le hlt (by linarith), fun hq ↦ ?_⟩
  rw [show q - 1 = -(1 - q) by ring, Real.rpow_neg (hX₁.trans hlt).le, Real.rpow_neg hX₁.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hX₁ _) (Real.rpow_lt_rpow hX₁.le hlt (by linarith))

private lemma kernel_diff_sign {ε q X₁ X₂ : ℝ} (hX₁ : 0 < X₁) (hlt : X₁ < X₂) :
    (ε * (q - 1) < 0 → ε * (X₂ ^ (q - 1) - X₁ ^ (q - 1)) < 0) ∧
      (0 < ε * (q - 1) → 0 < ε * (X₂ ^ (q - 1) - X₁ ^ (q - 1))) := by
  constructor <;> intro hsign <;>
    rcases lt_or_gt_of_ne (show q ≠ 1 from fun h ↦ by simp [h] at hsign) with hql | hqg
  · have := (rpow_sub_one_lt_of_lt hX₁ hlt).2 hql; nlinarith
  · have := (rpow_sub_one_lt_of_lt hX₁ hlt).1 hqg; nlinarith
  · have := (rpow_sub_one_lt_of_lt hX₁ hlt).2 hql; nlinarith
  · have := (rpow_sub_one_lt_of_lt hX₁ hlt).1 hqg; nlinarith

/-- **Huentutripay–Jazar–Véron strict decrease**: when `ε * (q - 1) < 0`
(`ε < 0, 1 < q` or `0 < ε, -1 < q < 1`), `signChangingTimeMap μ ε q` is strictly decreasing
between valid turning points `X₁ < X₂`. -/
theorem signChangingTimeMap_lt_of_mul_sub_one_neg {μ ε q X₁ X₂ C₁ C₂ : ℝ} (hq : -1 < q)
    (hsign : ε * (q - 1) < 0) (hX₁ : 0 < X₁) (hlt : X₁ < X₂) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hlb₁ : ∀ τ ∈ Ico (0 : ℝ) 1, C₁ * (1 - τ ^ 2) ≤ signChangingKernel μ ε q X₁ τ)
    (hlb₂ : ∀ τ ∈ Ico (0 : ℝ) 1, C₂ * (1 - τ ^ 2) ≤ signChangingKernel μ ε q X₂ τ) :
    signChangingTimeMap μ ε q X₂ < signChangingTimeMap μ ε q X₁ := by
  refine signChangingTimeMap_lt_of_kernel_lt hq (hX₁.trans hlt) hX₁ hC₂ hC₁ hlb₂ hlb₁ fun τ hτ ↦ ?_
  rw [← sub_pos, kernel_sub_eq]
  have h1q : 0 < 1 - τ ^ (q + 1) := sub_pos.mpr (Real.rpow_lt_one hτ.1.le hτ.2 (by linarith))
  nlinarith [mul_pos (div_pos (show (0 : ℝ) < 2 by norm_num) (by linarith : 0 < q + 1))
    (neg_pos.mpr ((kernel_diff_sign hX₁ hlt).1 hsign))]

/-- **Huentutripay–Jazar–Véron strict increase**: when `0 < ε * (q - 1)`
(`0 < ε, 1 < q` or `ε < 0, -1 < q < 1`), `signChangingTimeMap μ ε q` is strictly increasing
between valid turning points `X₁ < X₂`. -/
theorem signChangingTimeMap_lt_of_mul_sub_one_pos {μ ε q X₁ X₂ C₁ C₂ : ℝ} (hq : -1 < q)
    (hsign : 0 < ε * (q - 1)) (hX₁ : 0 < X₁) (hlt : X₁ < X₂) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hlb₁ : ∀ τ ∈ Ico (0 : ℝ) 1, C₁ * (1 - τ ^ 2) ≤ signChangingKernel μ ε q X₁ τ)
    (hlb₂ : ∀ τ ∈ Ico (0 : ℝ) 1, C₂ * (1 - τ ^ 2) ≤ signChangingKernel μ ε q X₂ τ) :
    signChangingTimeMap μ ε q X₁ < signChangingTimeMap μ ε q X₂ := by
  refine signChangingTimeMap_lt_of_kernel_lt hq hX₁ (hX₁.trans hlt) hC₁ hC₂ hlb₁ hlb₂ fun τ hτ ↦ ?_
  rw [← sub_neg, kernel_sub_eq]
  have h1q : 0 < 1 - τ ^ (q + 1) := sub_pos.mpr (Real.rpow_lt_one hτ.1.le hτ.2 (by linarith))
  nlinarith [mul_pos (div_pos (show (0 : ℝ) < 2 by norm_num) (by linarith : 0 < q + 1))
    ((kernel_diff_sign hX₁ hlt).2 hsign)]

private lemma tendsto_timeMap_of_dominated {μ ε q : ℝ} {l : Filter ℝ} [l.IsCountablyGenerated]
    {bound f : ℝ → ℝ} (hpos : ∀ᶠ X in l, 0 < X)
    (hmeas : ∀ᶠ X in l,
      AEStronglyMeasurable (fun τ : ℝ ↦ (Real.sqrt (signChangingKernel μ ε q X τ))⁻¹)
        (volume.restrict (Ioc 0 1)))
    (hbint : IntervalIntegrable bound volume 0 1)
    (hbound : ∀ᶠ X in l, ∀ τ ∈ Ioo (0 : ℝ) 1,
      (Real.sqrt (signChangingKernel μ ε q X τ))⁻¹ ≤ bound τ)
    (hlim : ∀ τ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun X ↦ (Real.sqrt (signChangingKernel μ ε q X τ))⁻¹) l (𝓝 (f τ))) :
    Tendsto (signChangingTimeMap μ ε q) l (𝓝 (4 * ∫ τ in (0 : ℝ)..1, f τ)) := by
  have h := tendsto_const_nhds (x := (4 : ℝ)).mul
    (intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
      (hmeas.mono fun _ h ↦ by rwa [uIoc_of_le zero_le_one])
      (hbound.mono fun X hX ↦ by
        filter_upwards [ae_mem_Ioo_or_not_mem_uIoc] with τ hτ hmem
        have hτoo : τ ∈ Ioo (0 : ℝ) 1 := hτ.resolve_right (not_not.mpr hmem)
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact hX τ hτoo)
      hbint
      (by
        filter_upwards [ae_mem_Ioo_or_not_mem_uIoc] with τ hτ hmem
        exact hlim τ (hτ.resolve_right (not_not.mpr hmem))))
  exact h.congr' (hpos.mono fun _ hX ↦ (signChangingTimeMap_eq_kernel_integral μ ε q hX).symm)

/-- Unified continuity criterion via dominated convergence. -/
theorem continuousOn_signChangingTimeMap_of_local_lowerBound {μ ε q : ℝ} (hq : -1 < q)
    {S : Set ℝ} (hS : S ⊆ Ioi 0)
    (hlb : ∀ X₀ ∈ S, ∃ C > 0, ∀ᶠ X in 𝓝[S] X₀,
      ∀ τ ∈ Ico (0 : ℝ) 1, C * (1 - τ ^ 2) ≤ signChangingKernel μ ε q X τ) :
    ContinuousOn (signChangingTimeMap μ ε q) S := by
  intro X₀ hX₀
  obtain ⟨C, hC, hev⟩ := hlb X₀ hX₀
  have hX₀_pos : 0 < X₀ := hS hX₀
  rw [ContinuousWithinAt, signChangingTimeMap_eq_kernel_integral μ ε q hX₀_pos]
  refine tendsto_timeMap_of_dominated
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hX ↦ hS hX)
    (hev.mono fun _ hX ↦
      (intervalIntegrable_inv_sqrt_kernel_of_lowerBound hq hC hX).aestronglyMeasurable)
    (intervalIntegrable_inv_sqrt_one_sub_sq.const_mul (Real.sqrt C)⁻¹)
    (hev.mono fun _ hX τ hτ ↦ by
      rw [← mul_inv, ← Real.sqrt_mul hC.le]
      exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hC (by nlinarith [hτ.1, hτ.2])))
        (Real.sqrt_le_sqrt (hX τ ⟨hτ.1.le, hτ.2⟩)))
    fun τ hτ ↦ ?_
  have hK0 : 0 < signChangingKernel μ ε q X₀ τ :=
    (mul_pos hC (by nlinarith [hτ.1, hτ.2])).trans_le
      (hev.self_of_nhdsWithin hX₀ τ ⟨hτ.1.le, hτ.2⟩)
  have hcontK : ContinuousAt (fun X : ℝ ↦ signChangingKernel μ ε q X τ) X₀ :=
    continuousAt_const.sub ((continuousAt_const.mul
      (Real.continuousAt_rpow_const X₀ (q - 1) (Or.inl hX₀_pos.ne'))).mul continuousAt_const)
  exact (hcontK.sqrt.inv₀ (Real.sqrt_pos.mpr hK0).ne').tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_timeMap_two_pi_div_sqrt {μ ε q : ℝ} (hμ : 0 < μ) (hq : -1 < q)
    {l : Filter ℝ} [l.IsCountablyGenerated]
    (hpos : ∀ᶠ X in l, 0 < X) (hpow : Tendsto (fun X : ℝ ↦ X ^ (q - 1)) l (𝓝 0))
    (hlb : ∀ᶠ X in l, ∀ τ ∈ Ico (0 : ℝ) 1,
      (μ / 2) * (1 - τ ^ 2) ≤ signChangingKernel μ ε q X τ) :
    Tendsto (signChangingTimeMap μ ε q) l (𝓝 (2 * Real.pi / Real.sqrt μ)) := by
  have hC : 0 < μ / 2 := half_pos hμ
  have hval : 4 * ∫ τ in (0 : ℝ)..1, (Real.sqrt (μ * (1 - τ ^ 2)))⁻¹ =
      2 * Real.pi / Real.sqrt μ := by
    have heq : (∫ τ in (0 : ℝ)..1, (Real.sqrt (μ * (1 - τ ^ 2)))⁻¹) =
        (Real.sqrt μ)⁻¹ * ∫ τ in (0 : ℝ)..1, (Real.sqrt (1 - τ ^ 2))⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ by rw [Real.sqrt_mul hμ.le, mul_inv]
    rw [heq, ← mul_assoc, mul_comm 4, mul_assoc, four_mul_integral_inv_sqrt_one_sub_sq,
      div_eq_mul_inv, mul_comm]
  rw [← hval]
  refine tendsto_timeMap_of_dominated hpos
    (hlb.mono fun _ hX ↦
      (intervalIntegrable_inv_sqrt_kernel_of_lowerBound hq hC hX).aestronglyMeasurable)
    (intervalIntegrable_inv_sqrt_one_sub_sq.const_mul (Real.sqrt (μ / 2))⁻¹)
    (hlb.mono fun _ hX τ hτ ↦ by
      rw [← mul_inv, ← Real.sqrt_mul hC.le]
      exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hC (by nlinarith [hτ.1, hτ.2])))
        (Real.sqrt_le_sqrt (hX τ ⟨hτ.1.le, hτ.2⟩)))
    fun τ hτ ↦ ?_
  have hK : Tendsto (fun X ↦ signChangingKernel μ ε q X τ) l (𝓝 (μ * (1 - τ ^ 2))) := by
    simpa [signChangingKernel_apply] using
      tendsto_const_nhds.sub ((tendsto_const_nhds.mul hpow).mul tendsto_const_nhds)
  exact (hK.sqrt).inv₀ (Real.sqrt_pos.mpr (mul_pos hμ (by nlinarith [hτ.1, hτ.2]))).ne'

private lemma tendsto_timeMap_zero_of_lowerBound {μ ε q : ℝ} (hq : -1 < q) {l : Filter ℝ}
    {C : ℝ → ℝ} (hpos : ∀ᶠ X in l, 0 < X) (hCt : Tendsto C l atTop)
    (hlb : ∀ᶠ X in l, ∀ τ ∈ Ico (0 : ℝ) 1,
      C X * (1 - τ ^ 2) ≤ signChangingKernel μ ε q X τ) :
    Tendsto (signChangingTimeMap μ ε q) l (𝓝 0) := by
  have hupper : Tendsto (fun X ↦ 2 * Real.pi / Real.sqrt (C X)) l (𝓝 0) := by
    have hsq : Tendsto (fun X ↦ Real.sqrt (C X)) l atTop :=
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦
        (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)⟩).comp hCt
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := 2 * Real.pi)).mul (tendsto_inv_atTop_zero.comp hsq)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hpos, hlb, hCt.eventually_gt_atTop 0] with X hX hXlb hXC
    exact (signChangingTimeMap_pos_of_lowerBound hq hX hXC hXlb).le
  · filter_upwards [hpos, hlb, hCt.eventually_gt_atTop 0] with X hX hXlb hXC
    exact signChangingTimeMap_le_of_lowerBound hq hX hXC hXlb

private lemma tendsto_integral_atTop_of_quad {A : ℝ} (hA : 0 < A) {l : Filter ℝ}
    {g : ℝ → ℝ → ℝ} {δ : ℝ → ℝ}
    (hint : ∀ᶠ X in l, IntervalIntegrable (fun τ : ℝ ↦ (Real.sqrt (g X τ))⁻¹) volume 0 1)
    (hδ : Tendsto δ l (𝓝 0))
    (hub : ∀ᶠ X in l, ∀ τ ∈ Ioo (0 : ℝ) 1, 0 < g X τ ∧ g X τ ≤ δ X + A * τ ^ 2) :
    Tendsto (fun X ↦ 4 * ∫ τ in (0 : ℝ)..1, (Real.sqrt (g X τ))⁻¹) l atTop := by
  rw [tendsto_atTop]; intro M
  let α : ℝ := 4 / Real.sqrt (2 * A)
  have hα : 0 < α := div_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  let r : ℝ := Real.exp (-(max M 0 / α + 1))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hlog : M ≤ α * (-Real.log r) := by
    rw [show -Real.log r = max M 0 / α + 1 by simp [r]]
    field_simp [hα.ne']; linarith [le_max_left M 0]
  filter_upwards [hint, hub, hδ.eventually (gt_mem_nhds (mul_pos hA (sq_pos_of_pos hr_pos)))]
    with X hXi hXub hXδ
  have hr_mem : r ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact ⟨hr_pos.le, hr_lt.le⟩
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hXi.mono_set (uIcc_subset_uIcc left_mem_uIcc hr_mem))
    (hXi.mono_set (uIcc_subset_uIcc hr_mem right_mem_uIcc))).symm
  have hnonneg : 0 ≤ ∫ τ in (0 : ℝ)..r, (Real.sqrt (g X τ))⁻¹ :=
    intervalIntegral.integral_nonneg hr_pos.le fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hi_inv : IntervalIntegrable (fun τ : ℝ ↦ (Real.sqrt (2 * A))⁻¹ * τ⁻¹) volume r 1 :=
    (intervalIntegral.intervalIntegrable_inv (fun τ hτ ↦ by
      rw [uIcc_of_le hr_lt.le] at hτ; exact (hr_pos.trans_le hτ.1).ne') continuousOn_id).const_mul _
  have hmono : (∫ τ in r..1, (Real.sqrt (2 * A))⁻¹ * τ⁻¹) ≤ ∫ τ in r..1, (Real.sqrt (g X τ))⁻¹ := by
    refine intervalIntegral.integral_mono_ae_restrict hr_lt.le hi_inv
      (hXi.mono_set (uIcc_subset_uIcc hr_mem right_mem_uIcc)) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with τ hτ hmem
    have hτoo : τ ∈ Ioo (0 : ℝ) 1 := ⟨hr_pos.trans_le hmem.1, lt_of_le_of_ne hmem.2 hτ⟩
    have ⟨hKp, hKu⟩ := hXub τ hτoo
    have hsr : Real.sqrt (2 * A * τ ^ 2) = Real.sqrt (2 * A) * τ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hτoo.1.le]
    rw [← mul_inv, ← hsr]
    exact inv_anti₀ (Real.sqrt_pos.mpr hKp) (Real.sqrt_le_sqrt <| by
      linarith [mul_le_mul_of_nonneg_left (show r ^ 2 ≤ τ ^ 2 by nlinarith [hmem.1]) hA.le])
  have heval : ∫ τ in r..1, (Real.sqrt (2 * A))⁻¹ * τ⁻¹ =
      (Real.sqrt (2 * A))⁻¹ * (-Real.log r) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr_pos zero_lt_one, one_div,
      Real.log_inv]
  calc M ≤ α * (-Real.log r) := hlog
    _ = 4 * ∫ τ in r..1, (Real.sqrt (2 * A))⁻¹ * τ⁻¹ := by rw [heval]; dsimp [α]; ring
    _ ≤ 4 * ∫ τ in r..1, (Real.sqrt (g X τ))⁻¹ := mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ ≤ 4 * ∫ τ in (0 : ℝ)..1, (Real.sqrt (g X τ))⁻¹ := by rw [hsplit]; linarith

private lemma tendsto_timeMap_atTop_of_quad_zero {μ ε q A : ℝ} (hA : 0 < A) {l : Filter ℝ}
    {δ : ℝ → ℝ} (hpos : ∀ᶠ X in l, 0 < X)
    (hint : ∀ᶠ X in l,
      IntervalIntegrable (fun τ : ℝ ↦ (Real.sqrt (signChangingKernel μ ε q X τ))⁻¹) volume 0 1)
    (hδ : Tendsto δ l (𝓝 0))
    (hub : ∀ᶠ X in l, ∀ τ ∈ Ioo (0 : ℝ) 1,
      0 < signChangingKernel μ ε q X τ ∧ signChangingKernel μ ε q X τ ≤ δ X + A * τ ^ 2) :
    Tendsto (signChangingTimeMap μ ε q) l atTop :=
  (tendsto_integral_atTop_of_quad hA hint hδ hub).congr'
    (hpos.mono fun _ hX ↦ (signChangingTimeMap_eq_kernel_integral μ ε q hX).symm)

private lemma tendsto_timeMap_atTop_of_quad_one {μ ε q A : ℝ} (hA : 0 < A) {l : Filter ℝ}
    {δ : ℝ → ℝ} (hpos : ∀ᶠ X in l, 0 < X)
    (hint : ∀ᶠ X in l,
      IntervalIntegrable (fun τ : ℝ ↦ (Real.sqrt (signChangingKernel μ ε q X τ))⁻¹) volume 0 1)
    (hδ : Tendsto δ l (𝓝 0))
    (hub : ∀ᶠ X in l, ∀ τ ∈ Ioo (0 : ℝ) 1,
      0 < signChangingKernel μ ε q X τ ∧ signChangingKernel μ ε q X τ ≤ δ X + A * (1 - τ) ^ 2) :
    Tendsto (signChangingTimeMap μ ε q) l atTop := by
  refine (tendsto_integral_atTop_of_quad hA
    (hint.mono fun _ hXi ↦ by simpa using (hXi.comp_sub_left (1 : ℝ)).symm) hδ
    (hub.mono fun _ hX τ hτ ↦ by
      have := hX (1 - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      rwa [sub_sub_cancel] at this)).congr' ?_
  filter_upwards [hpos] with X hX
  rw [signChangingTimeMap_eq_kernel_integral μ ε q hX]; congr 1
  simpa using intervalIntegral.integral_comp_sub_left
    (fun τ : ℝ ↦ (Real.sqrt (signChangingKernel μ ε q X τ))⁻¹) (1 : ℝ) (a := (0 : ℝ)) (b := 1)

/-! ### 4. Open-Interval Image Helpers and Algebraic Kernel Bounds -/

private lemma mem_image_of_convex {f : ℝ → ℝ} {S : Set ℝ} {y : ℝ} (hS : Convex ℝ S)
    (hc : ContinuousOn f S) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (hlo : f x₁ ≤ y) (hhi : y ≤ f x₂) : y ∈ f '' S := by
  rcases le_total x₁ x₂ with hle | hle
  · obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hle
      (hc.mono (hS.ordConnected.out hx₁ hx₂)) ⟨hlo, hhi⟩
    exact ⟨x, hS.ordConnected.out hx₁ hx₂ hx, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc' hle
      (hc.mono (hS.ordConnected.out hx₂ hx₁)) ⟨hlo, hhi⟩
    exact ⟨x, hS.ordConnected.out hx₂ hx₁ hx, rfl⟩

private lemma image_Ioi_of_strictMono_atTop {f : ℝ → ℝ} {a L : ℝ}
    (hc : ContinuousOn f (Ioi a)) (hm : StrictMonoOn f (Ioi a))
    (hL : Tendsto f (𝓝[>] a) (𝓝 L)) (htop : Tendsto f atTop atTop) : f '' Ioi a = Ioi L := by
  ext y; refine ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ ?_, fun hy ↦ ?_⟩
  · have hm' : a < (a + x) / 2 := by linarith [mem_Ioi.mp hx]
    have hle : L ≤ f ((a + x) / 2) := le_of_tendsto hL <| eventually_nhdsWithin_iff.mpr <|
      (eventually_lt_nhds hm').mono fun _ ht hta ↦ (hm hta hm' ht).le
    exact hle.trans_lt (hm hm' hx (by linarith [mem_Ioi.mp hx]))
  · obtain ⟨x₁, hx₁, hx₁a⟩ := ((hL.eventually (gt_mem_nhds hy)).and self_mem_nhdsWithin).exists
    obtain ⟨x₂, hx₂, hx₂a⟩ :=
      ((htop.eventually (eventually_gt_atTop y)).and (eventually_gt_atTop a)).exists
    exact mem_image_of_convex (convex_Ioi a) hc hx₁a hx₂a hx₁.le hx₂.le

private lemma image_Ioi_of_strictMono_nhds {f : ℝ → ℝ} {a L₁ L₂ : ℝ}
    (hc : ContinuousOn f (Ioi a)) (hm : StrictMonoOn f (Ioi a))
    (h1 : Tendsto f (𝓝[>] a) (𝓝 L₁)) (h2 : Tendsto f atTop (𝓝 L₂)) : f '' Ioi a = Ioo L₁ L₂ := by
  ext y; refine ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ ?_, fun ⟨hy1, hy2⟩ ↦ ?_⟩
  · have hm1 : a < (a + x) / 2 := by linarith [mem_Ioi.mp hx]
    have hx1 : a < x + 1 := by linarith [mem_Ioi.mp hx]
    have hlo : L₁ ≤ f ((a + x) / 2) := le_of_tendsto h1 <| eventually_nhdsWithin_iff.mpr <|
      (eventually_lt_nhds hm1).mono fun _ ht hta ↦ (hm hta hm1 ht).le
    have hhi : f (x + 1) ≤ L₂ := ge_of_tendsto h2 <|
      (eventually_gt_atTop (x + 1)).mono fun _ ht ↦ (hm hx1 (hx1.trans ht) ht).le
    exact ⟨hlo.trans_lt (hm hm1 hx (by linarith [mem_Ioi.mp hx])),
      (hm hx hx1 (by linarith)).trans_le hhi⟩
  · obtain ⟨x₁, hx₁, hx₁a⟩ := ((h1.eventually (gt_mem_nhds hy1)).and self_mem_nhdsWithin).exists
    obtain ⟨x₂, hx₂, hx₂a⟩ :=
      ((h2.eventually (lt_mem_nhds hy2)).and (eventually_gt_atTop a)).exists
    exact mem_image_of_convex (convex_Ioi a) hc hx₁a hx₂a hx₁.le hx₂.le

private lemma image_Ioi_of_strictAnti_nhds {f : ℝ → ℝ} {a L₁ L₂ : ℝ}
    (hc : ContinuousOn f (Ioi a)) (hm : StrictAntiOn f (Ioi a))
    (hhi : Tendsto f (𝓝[>] a) (𝓝 L₂)) (hlo : Tendsto f atTop (𝓝 L₁)) :
    f '' Ioi a = Ioo L₁ L₂ := by
  have hneg := image_Ioi_of_strictMono_nhds hc.neg hm.neg hhi.neg hlo.neg
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    have h : -f x ∈ Ioo (-L₂) (-L₁) := hneg ▸ ⟨x, hx, rfl⟩
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · rintro ⟨hy1, hy2⟩
    obtain ⟨x, hx, hfx⟩ : -y ∈ (fun x ↦ -f x) '' Ioi a := hneg.symm ▸ ⟨by linarith, by linarith⟩
    exact ⟨x, hx, by linarith⟩

private lemma image_Ioi_of_strictAnti_atTop {f : ℝ → ℝ} {a L : ℝ}
    (hc : ContinuousOn f (Ioi a)) (hm : StrictAntiOn f (Ioi a))
    (htop : Tendsto f (𝓝[>] a) atTop) (hL : Tendsto f atTop (𝓝 L)) : f '' Ioi a = Ioi L := by
  ext y; refine ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ ?_, fun hy ↦ ?_⟩
  · have hx1 : a < x + 1 := by linarith [mem_Ioi.mp hx]
    have hhi : L ≤ f (x + 1) := le_of_tendsto hL <|
      (eventually_gt_atTop (x + 1)).mono fun _ ht ↦ (hm hx1 (hx1.trans ht) ht).le
    exact hhi.trans_lt (hm hx hx1 (by linarith))
  · obtain ⟨x₁, hx₁, hx₁a⟩ := ((hL.eventually (gt_mem_nhds hy)).and (eventually_gt_atTop a)).exists
    obtain ⟨x₂, hx₂, hx₂a⟩ :=
      ((htop.eventually (eventually_gt_atTop y)).and self_mem_nhdsWithin).exists
    exact mem_image_of_convex (convex_Ioi a) hc hx₁a hx₂a hx₁.le hx₂.le

private lemma image_Ioo_of_strictMono_atTop {f : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Ioo a b)) (hm : StrictMonoOn f (Ioo a b))
    (hL : Tendsto f (𝓝[>] a) (𝓝 L)) (htop : Tendsto f (𝓝[<] b) atTop) :
    f '' Ioo a b = Ioi L := by
  ext y; refine ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ ?_, fun hy ↦ ?_⟩
  · have hm1 : (a + x) / 2 ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hlo : L ≤ f ((a + x) / 2) := le_of_tendsto hL <| eventually_nhdsWithin_iff.mpr <|
      (eventually_lt_nhds hm1.1).mono fun _ ht hta ↦ (hm ⟨hta, ht.trans hm1.2⟩ hm1 ht).le
    exact hlo.trans_lt (hm hm1 hx (by linarith [hx.1]))
  · have h1 : ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a b := eventually_nhdsWithin_iff.mpr <|
      (eventually_lt_nhds hab).mono fun _ hb ha ↦ ⟨ha, hb⟩
    have h2 : ∀ᶠ x in 𝓝[<] b, x ∈ Ioo a b := eventually_nhdsWithin_iff.mpr <|
      (eventually_gt_nhds hab).mono fun _ ha hb ↦ ⟨ha, hb⟩
    obtain ⟨x₁, hx₁, hf₁⟩ := (h1.and (hL.eventually (gt_mem_nhds hy))).exists
    obtain ⟨x₂, hx₂, hf₂⟩ := (h2.and (htop.eventually (eventually_gt_atTop y))).exists
    exact mem_image_of_convex (convex_Ioo a b) hc hx₁ hx₂ hf₁.le hf₂.le

private lemma continuousOn_timeMap_of_cont_lb {μ ε q : ℝ} (hq : -1 < q) {S : Set ℝ} {C : ℝ → ℝ}
    (hS : S ⊆ Ioi 0) (hC_cont : ContinuousOn C S) (hC_pos : ∀ X ∈ S, 0 < C X)
    (hlb : ∀ X ∈ S, ∀ τ ∈ Ico (0 : ℝ) 1, C X * (1 - τ ^ 2) ≤ signChangingKernel μ ε q X τ) :
    ContinuousOn (signChangingTimeMap μ ε q) S :=
  continuousOn_signChangingTimeMap_of_local_lowerBound hq hS fun X₀ hX₀ ↦
    ⟨C X₀ / 2, half_pos (hC_pos X₀ hX₀),
      (((hC_cont X₀ hX₀).eventually (lt_mem_nhds (half_lt_self (hC_pos X₀ hX₀)))).and
        self_mem_nhdsWithin).mono fun X ⟨hClt, hXS⟩ τ hτ ↦
          (mul_le_mul_of_nonneg_right hClt.le (by nlinarith [hτ.1, hτ.2])).trans (hlb X hXS τ hτ)⟩

private lemma kernel_lb_neg_one_gt_one {μ q X τ : ℝ} (hq : 1 < q) (hX : 0 < X)
    (hτ : τ ∈ Ico (0 : ℝ) 1) :
    (μ + 2 / (q + 1) * X ^ (q - 1)) * (1 - τ ^ 2) ≤ signChangingKernel μ (-1) q X τ := by
  have hq1 : 0 < q + 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left (one_sub_sq_le_one_sub_rpow_of_one_lt hq ⟨hτ.1, hτ.2.le⟩)
    (show 0 ≤ 2 / (q + 1) * X ^ (q - 1) by positivity)
  rw [signChangingKernel_apply, show (2 : ℝ) * -1 / (q + 1) = -(2 / (q + 1)) by ring]; linarith

private lemma kernel_lb_pos_one_gt_one {μ q X τ : ℝ} (hq : 1 < q) (hX : 0 < X)
    (hτ : τ ∈ Ico (0 : ℝ) 1) :
    (μ - X ^ (q - 1)) * (1 - τ ^ 2) ≤ signChangingKernel μ 1 q X τ := by
  have hq1 : 0 < q + 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left
    (one_sub_rpow_le_mul_one_sub_sq_of_one_lt hq ⟨hτ.1, hτ.2.le⟩)
    (show 0 ≤ 2 / (q + 1) * X ^ (q - 1) by positivity)
  have heq : 2 / (q + 1) * X ^ (q - 1) * ((q + 1) / 2 * (1 - τ ^ 2)) =
      X ^ (q - 1) * (1 - τ ^ 2) := by field_simp [hq1.ne']
  rw [signChangingKernel_apply]; linarith

private lemma kernel_lb_neg_one_lt_one {μ q X τ : ℝ} (hq0 : -1 < q) (hq1 : q < 1) (hX : 0 < X)
    (hτ : τ ∈ Ico (0 : ℝ) 1) :
    (μ + X ^ (q - 1)) * (1 - τ ^ 2) ≤ signChangingKernel μ (-1) q X τ := by
  have hqp : 0 < q + 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left
    (mul_one_sub_sq_le_one_sub_rpow_of_lt_one hq0 hq1 ⟨hτ.1, hτ.2.le⟩)
    (show 0 ≤ 2 / (q + 1) * X ^ (q - 1) by positivity)
  have heq : 2 / (q + 1) * X ^ (q - 1) * ((q + 1) / 2 * (1 - τ ^ 2)) =
      X ^ (q - 1) * (1 - τ ^ 2) := by field_simp [hqp.ne']
  rw [signChangingKernel_apply, show (2 : ℝ) * -1 / (q + 1) = -(2 / (q + 1)) by ring]; linarith

private lemma kernel_lb_pos_one_lt_one {μ q X τ : ℝ} (hq0 : -1 < q) (hq1 : q < 1) (hX : 0 < X)
    (hτ : τ ∈ Ico (0 : ℝ) 1) :
    (μ - 2 / (q + 1) * X ^ (q - 1)) * (1 - τ ^ 2) ≤ signChangingKernel μ 1 q X τ := by
  have hqp : 0 < q + 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left
    (one_sub_rpow_le_one_sub_sq_of_lt_one hq0 hq1 ⟨hτ.1, hτ.2.le⟩)
    (show 0 ≤ 2 / (q + 1) * X ^ (q - 1) by positivity)
  rw [signChangingKernel_apply]; linarith

private lemma tendsto_rpow_neg_zero {p : ℝ} (hp : p < 0) :
    Tendsto (fun x : ℝ ↦ x ^ p) atTop (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (neg_pos.mpr hp))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, ← Real.rpow_neg hx.le, neg_neg]

private lemma tendsto_rpow_pos_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow hp.ne'] using
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_rpow_neg_nhdsGT_zero {p : ℝ} (hp : p < 0) :
    Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) atTop := by
  have h0 : Tendsto (fun x : ℝ ↦ x ^ (-p)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_rpow_pos_nhdsGT_zero (neg_pos.mpr hp))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ Real.rpow_pos_of_pos hx _)
  refine (tendsto_inv_nhdsGT_zero.comp h0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [Function.comp_apply, ← Real.rpow_neg (mem_Ioi.mp hx).le, neg_neg]

private lemma tendsto_inv_sqrt_rpow_atTop {p : ℝ} {l : Filter ℝ}
    (hpos : ∀ᶠ x in l, 0 < x) (hlim : Tendsto (fun x : ℝ ↦ x ^ p) l (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ (Real.sqrt (x ^ p))⁻¹) l atTop :=
  tendsto_inv_nhdsGT_zero.comp <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using hlim.sqrt) (hpos.mono fun _ hx ↦ Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hx _))

/-- Exact scaling identity for the `μ = 0` defocusing time map (`ε = -1`, `X > 0`). -/
theorem signChangingTimeMap_zero_neg_one_scaling {q X : ℝ} (hX : 0 < X) :
    signChangingTimeMap 0 (-1) q X =
      (Real.sqrt (X ^ (q - 1)))⁻¹ * signChangingTimeMap 0 (-1) q 1 := by
  rw [signChangingTimeMap_eq_kernel_integral 0 (-1) q hX,
    signChangingTimeMap_eq_kernel_integral 0 (-1) q zero_lt_one]
  have hker : ∀ τ : ℝ, signChangingKernel 0 (-1) q X τ =
      X ^ (q - 1) * signChangingKernel 0 (-1) q 1 τ := fun τ ↦ by
    simp only [signChangingKernel_apply, zero_mul, Real.one_rpow]; ring
  have hrew : (∫ τ in (0 : ℝ)..1, (Real.sqrt (signChangingKernel 0 (-1) q X τ))⁻¹) =
      (Real.sqrt (X ^ (q - 1)))⁻¹ *
        ∫ τ in (0 : ℝ)..1, (Real.sqrt (signChangingKernel 0 (-1) q 1 τ))⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [hker τ, Real.sqrt_mul (Real.rpow_nonneg hX.le _), mul_inv]
  rw [hrew]; ring

/-! ### 5. Six-Regime Time-Map Classification (`signChangingTimeMap`) -/

/-! #### Regime 1: `ε = -1`, `1 < q`, `0 ≤ μ` on `Ioi 0` -/

private lemma coef_r1_pos {μ q X : ℝ} (hμ : 0 ≤ μ) (hq : 1 < q) (hX : 0 < X) :
    0 < μ + 2 / (q + 1) * X ^ (q - 1) := by
  have : 0 < q + 1 := by linarith
  linarith [show (0 : ℝ) < 2 / (q + 1) * X ^ (q - 1) by positivity]

/-- Kernel integrability in Regime 1 (`ε = -1, 1 < q, 0 ≤ μ`, `0 < X`). -/
theorem intervalIntegrable_inv_sqrt_kernel_neg_one_of_one_lt_nonneg {μ q X : ℝ} (hμ : 0 ≤ μ)
    (hq : 1 < q) (hX : 0 < X) :
    IntervalIntegrable (fun τ : ℝ ↦ (Real.sqrt (signChangingKernel μ (-1) q X τ))⁻¹)
      volume 0 1 :=
  intervalIntegrable_inv_sqrt_kernel_of_lowerBound (by linarith) (coef_r1_pos hμ hq hX)
    fun _ hτ ↦ kernel_lb_neg_one_gt_one hq hX hτ

/-- Regime 1 (`ε = -1, 1 < q, 0 ≤ μ`): `signChangingTimeMap` is strictly decreasing on `Ioi 0`. -/
theorem strictAntiOn_signChangingTimeMap_neg_one_of_one_lt_nonneg {μ q : ℝ} (hμ : 0 ≤ μ)
    (hq : 1 < q) : StrictAntiOn (signChangingTimeMap μ (-1) q) (Ioi 0) :=
  fun _ hX₁ _ hX₂ hlt ↦ signChangingTimeMap_lt_of_mul_sub_one_neg (by linarith) (by linarith)
    hX₁ hlt (coef_r1_pos hμ hq hX₁) (coef_r1_pos hμ hq hX₂)
    (fun _ hτ ↦ kernel_lb_neg_one_gt_one hq hX₁ hτ)
    (fun _ hτ ↦ kernel_lb_neg_one_gt_one hq hX₂ hτ)

/-- Regime 1 (`ε = -1, 1 < q, 0 ≤ μ`): `signChangingTimeMap` is continuous on `Ioi 0`. -/
theorem continuousOn_signChangingTimeMap_neg_one_of_one_lt_nonneg {μ q : ℝ} (hμ : 0 ≤ μ)
    (hq : 1 < q) : ContinuousOn (signChangingTimeMap μ (-1) q) (Ioi 0) :=
  continuousOn_timeMap_of_cont_lb (by linarith) Subset.rfl
    (C := fun X ↦ μ + 2 / (q + 1) * X ^ (q - 1))
    (continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (mem_Ioi.mp hx).ne')))
    (fun _ hX ↦ coef_r1_pos hμ hq hX) fun _ hX _ hτ ↦ kernel_lb_neg_one_gt_one hq hX hτ

/-- Regimes 1 & 2 (`ε = -1, 1 < q`, any `μ : ℝ`): `T(X) → 0` as `X → +∞`. -/
theorem tendsto_signChangingTimeMap_neg_one_atTop_of_one_lt {μ q : ℝ} (hq : 1 < q) :
    Tendsto (signChangingTimeMap μ (-1) q) atTop (𝓝 0) :=
  tendsto_timeMap_zero_of_lowerBound (by linarith) (eventually_gt_atTop 0)
    (C := fun X ↦ μ + 2 / (q + 1) * X ^ (q - 1))
    (tendsto_atTop_add_const_left _ μ <|
      (tendsto_rpow_atTop (by linarith)).const_mul_atTop (div_pos (by norm_num) (by linarith)))
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hX _ hτ ↦ kernel_lb_neg_one_gt_one hq hX hτ)

/-- Regime 1 (`ε = -1, 1 < q, 0 < μ`): `T(X) → 2π / √μ` as `X → 0⁺`. -/
theorem tendsto_signChangingTimeMap_neg_one_nhdsGT_zero_of_one_lt_pos {μ q : ℝ} (hμ : 0 < μ)
    (hq : 1 < q) :
    Tendsto (signChangingTimeMap μ (-1) q) (𝓝[>] 0) (𝓝 (2 * Real.pi / Real.sqrt μ)) := by
  refine tendsto_timeMap_two_pi_div_sqrt hμ (by linarith) self_mem_nhdsWithin
    (tendsto_rpow_pos_nhdsGT_zero (by linarith)) ?_
  filter_upwards [self_mem_nhdsWithin] with X hX τ hτ
  have h1 : 0 ≤ 2 / (q + 1) * X ^ (q - 1) := by
    have : 0 < q + 1 := by linarith
    have : 0 < X := hX; positivity
  exact (mul_le_mul_of_nonneg_right (by linarith) (by nlinarith [hτ.1, hτ.2])).trans
    (kernel_lb_neg_one_gt_one hq hX hτ)

/-- Regime 1 (`ε = -1, 1 < q, μ = 0`): `T(X) → +∞` as `X → 0⁺`. -/
theorem tendsto_signChangingTimeMap_zero_neg_one_nhdsGT_zero_of_one_lt {q : ℝ} (hq : 1 < q) :
    Tendsto (signChangingTimeMap 0 (-1) q) (𝓝[>] 0) atTop := by
  have hT1 : 0 < signChangingTimeMap 0 (-1) q 1 :=
    signChangingTimeMap_pos_of_lowerBound (by linarith) zero_lt_one
      (coef_r1_pos le_rfl hq zero_lt_one) fun _ hτ ↦ kernel_lb_neg_one_gt_one hq zero_lt_one hτ
  exact ((tendsto_inv_sqrt_rpow_atTop self_mem_nhdsWithin
    (tendsto_rpow_pos_nhdsGT_zero (p := q - 1) (by linarith))).atTop_mul_const hT1).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin
      fun _ hX ↦ (signChangingTimeMap_zero_neg_one_scaling hX).symm)

/-- Regime 1 (`ε = -1, 1 < q, 0 < μ`): exact image `Ioo 0 (2π / √μ)`. -/
theorem image_signChangingTimeMap_neg_one_of_one_lt_pos {μ q : ℝ} (hμ : 0 < μ) (hq : 1 < q) :
    signChangingTimeMap μ (-1) q '' Ioi 0 = Ioo 0 (2 * Real.pi / Real.sqrt μ) :=
  image_Ioi_of_strictAnti_nhds
    (continuousOn_signChangingTimeMap_neg_one_of_one_lt_nonneg hμ.le hq)
    (strictAntiOn_signChangingTimeMap_neg_one_of_one_lt_nonneg hμ.le hq)
    (tendsto_signChangingTimeMap_neg_one_nhdsGT_zero_of_one_lt_pos hμ hq)
    (tendsto_signChangingTimeMap_neg_one_atTop_of_one_lt hq)

/-- Regime 1 (`ε = -1, 1 < q, μ = 0`): exact image `Ioi 0`. -/
theorem image_signChangingTimeMap_zero_neg_one_of_one_lt {q : ℝ} (hq : 1 < q) :
    signChangingTimeMap 0 (-1) q '' Ioi 0 = Ioi 0 :=
  image_Ioi_of_strictAnti_atTop
    (continuousOn_signChangingTimeMap_neg_one_of_one_lt_nonneg le_rfl hq)
    (strictAntiOn_signChangingTimeMap_neg_one_of_one_lt_nonneg le_rfl hq)
    (tendsto_signChangingTimeMap_zero_neg_one_nhdsGT_zero_of_one_lt hq)
    (tendsto_signChangingTimeMap_neg_one_atTop_of_one_lt hq)

/-! #### Regime 2: `ε = -1`, `1 < q`, `μ < 0` on `Ioi (planarZeroIntercept μ q)` -/

private lemma coef_r2_zero {μ q : ℝ} (hμ : μ < 0) (hq : 1 < q) :
    μ + 2 / (q + 1) * planarZeroIntercept μ q ^ (q - 1) = 0 := by
  have hq1 : 0 < q + 1 := by linarith
  rw [planarZeroIntercept_rpow_sub_one μ (by linarith) hq.ne', abs_of_neg hμ]
  field_simp [hq1.ne']; ring

private lemma coef_r2_pos {μ q X : ℝ} (hμ : μ < 0) (hq : 1 < q)
    (hX : planarZeroIntercept μ q < X) : 0 < μ + 2 / (q + 1) * X ^ (q - 1) := by
  have hxs := planarZeroIntercept_pos hμ.ne (by linarith : -1 < q)
  have hlt := Real.rpow_lt_rpow hxs.le hX (by linarith : 0 < q - 1)
  have hq1 : 0 < (2 : ℝ) / (q + 1) := div_pos (by norm_num) (by linarith)
  linarith [coef_r2_zero hμ hq, mul_lt_mul_of_pos_left hlt hq1]

/-- Kernel integrability in Regime 2 (`ε = -1, 1 < q, μ < 0`, `x_* < X`). -/
theorem intervalIntegrable_inv_sqrt_kernel_neg_one_of_one_lt_neg {μ q X : ℝ} (hμ : μ < 0)
    (hq : 1 < q) (hX : planarZeroIntercept μ q < X) :
    IntervalIntegrable (fun τ : ℝ ↦ (Real.sqrt (signChangingKernel μ (-1) q X τ))⁻¹)
      volume 0 1 :=
  intervalIntegrable_inv_sqrt_kernel_of_lowerBound (by linarith) (coef_r2_pos hμ hq hX)
    fun _ hτ ↦ kernel_lb_neg_one_gt_one hq ((planarZeroIntercept_pos hμ.ne (by linarith)).trans hX)
      hτ

/-- Regime 2 (`ε = -1, 1 < q, μ < 0`): `signChangingTimeMap` is strictly decreasing on `Ioi x_*`. -/
theorem strictAntiOn_signChangingTimeMap_neg_one_of_one_lt_neg {μ q : ℝ} (hμ : μ < 0)
    (hq : 1 < q) :
    StrictAntiOn (signChangingTimeMap μ (-1) q) (Ioi (planarZeroIntercept μ q)) := by
  have hxs := planarZeroIntercept_pos hμ.ne (by linarith : -1 < q)
  exact fun _ hX₁ _ hX₂ hlt ↦ signChangingTimeMap_lt_of_mul_sub_one_neg (by linarith) (by linarith)
    (hxs.trans hX₁) hlt (coef_r2_pos hμ hq hX₁) (coef_r2_pos hμ hq hX₂)
    (fun _ hτ ↦ kernel_lb_neg_one_gt_one hq (hxs.trans hX₁) hτ)
    (fun _ hτ ↦ kernel_lb_neg_one_gt_one hq (hxs.trans hX₂) hτ)

/-- Regime 2 (`ε = -1, 1 < q, μ < 0`): `signChangingTimeMap` is continuous on `Ioi x_*`. -/
theorem continuousOn_signChangingTimeMap_neg_one_of_one_lt_neg {μ q : ℝ} (hμ : μ < 0)
    (hq : 1 < q) :
    ContinuousOn (signChangingTimeMap μ (-1) q) (Ioi (planarZeroIntercept μ q)) := by
  have hxs := planarZeroIntercept_pos hμ.ne (by linarith : -1 < q)
  exact continuousOn_timeMap_of_cont_lb (by linarith) (fun _ hX ↦ hxs.trans hX)
    (C := fun X ↦ μ + 2 / (q + 1) * X ^ (q - 1))
    (continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (hxs.trans hx).ne')))
    (fun _ hX ↦ coef_r2_pos hμ hq hX) fun _ hX _ hτ ↦ kernel_lb_neg_one_gt_one hq (hxs.trans hX) hτ

/-- Regime 2 (`ε = -1, 1 < q, μ < 0`): `T(X) → +∞` as `X → x_*⁺`. -/
theorem tendsto_signChangingTimeMap_neg_one_nhdsGT_zeroIntercept_of_one_lt {μ q : ℝ} (hμ : μ < 0)
    (hq : 1 < q) :
    Tendsto (signChangingTimeMap μ (-1) q) (𝓝[>] (planarZeroIntercept μ q)) atTop := by
  have hxs := planarZeroIntercept_pos hμ.ne (by linarith : -1 < q)
  refine tendsto_timeMap_atTop_of_quad_zero (A := -μ) (neg_pos.mpr hμ)
    (δ := fun X ↦ μ + 2 / (q + 1) * X ^ (q - 1))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hX ↦ hxs.trans hX)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hX ↦
      intervalIntegrable_inv_sqrt_kernel_neg_one_of_one_lt_neg hμ hq hX) ?_ ?_
  · rw [← coef_r2_zero hμ hq]
    exact (continuousAt_const.add (continuousAt_const.mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hxs.ne')))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with X hX τ hτ
    have hXp : 0 < X := hxs.trans hX
    refine ⟨(mul_pos (coef_r2_pos hμ hq hX) (by nlinarith [hτ.1, hτ.2])).trans_le
      (kernel_lb_neg_one_gt_one hq hXp ⟨hτ.1.le, hτ.2⟩), ?_⟩
    rw [signChangingKernel_apply]
    have hq1 : 0 < q + 1 := by linarith
    have hcoef : 0 ≤ 2 / (q + 1) * X ^ (q - 1) := by positivity
    have heq : μ * (1 - τ ^ 2) - 2 * (-1) / (q + 1) * X ^ (q - 1) * (1 - τ ^ (q + 1)) =
        (μ + 2 / (q + 1) * X ^ (q - 1)) + (-μ) * τ ^ 2 -
          2 / (q + 1) * X ^ (q - 1) * τ ^ (q + 1) := by ring
    linarith [mul_nonneg hcoef (Real.rpow_nonneg hτ.1.le (q + 1))]

/-- Regime 2 (`ε = -1, 1 < q, μ < 0`): exact image `Ioi 0`. -/
theorem image_signChangingTimeMap_neg_one_of_one_lt_neg {μ q : ℝ} (hμ : μ < 0) (hq : 1 < q) :
    signChangingTimeMap μ (-1) q '' Ioi (planarZeroIntercept μ q) = Ioi 0 :=
  image_Ioi_of_strictAnti_atTop
    (continuousOn_signChangingTimeMap_neg_one_of_one_lt_neg hμ hq)
    (strictAntiOn_signChangingTimeMap_neg_one_of_one_lt_neg hμ hq)
    (tendsto_signChangingTimeMap_neg_one_nhdsGT_zeroIntercept_of_one_lt hμ hq)
    (tendsto_signChangingTimeMap_neg_one_atTop_of_one_lt hq)

/-! #### Regime 3: `ε = 1`, `1 < q`, `0 < μ` on `Ioo 0 (planarCriticalPoint μ q)` -/

private lemma coef_r3_pos {μ q X : ℝ} (hμ : 0 < μ) (hq : 1 < q)
    (hX : X ∈ Ioo 0 (planarCriticalPoint μ q)) : 0 < μ - X ^ (q - 1) := by
  have hlt := Real.rpow_lt_rpow hX.1.le hX.2 (by linarith : 0 < q - 1)
  rw [planarCriticalPoint_rpow_sub_one μ hq.ne', abs_of_pos hμ] at hlt; linarith

/-- Kernel integrability in Regime 3 (`ε = 1, 1 < q, 0 < μ`, `0 < X < c`). -/
theorem intervalIntegrable_inv_sqrt_kernel_pos_one_of_one_lt {μ q X : ℝ} (hμ : 0 < μ) (hq : 1 < q)
    (hX : X ∈ Ioo 0 (planarCriticalPoint μ q)) :
    IntervalIntegrable (fun τ : ℝ ↦ (Real.sqrt (signChangingKernel μ 1 q X τ))⁻¹) volume 0 1 :=
  intervalIntegrable_inv_sqrt_kernel_of_lowerBound (by linarith) (coef_r3_pos hμ hq hX)
    fun _ hτ ↦ kernel_lb_pos_one_gt_one hq hX.1 hτ

/-- Regime 3 (`ε = 1, 1 < q, 0 < μ`): `signChangingTimeMap` is strictly increasing on `Ioo 0 c`. -/
theorem strictMonoOn_signChangingTimeMap_pos_one_of_one_lt {μ q : ℝ} (hμ : 0 < μ) (hq : 1 < q) :
    StrictMonoOn (signChangingTimeMap μ 1 q) (Ioo 0 (planarCriticalPoint μ q)) :=
  fun _ hX₁ _ hX₂ hlt ↦ signChangingTimeMap_lt_of_mul_sub_one_pos (by linarith) (by linarith)
    hX₁.1 hlt (coef_r3_pos hμ hq hX₁) (coef_r3_pos hμ hq hX₂)
    (fun _ hτ ↦ kernel_lb_pos_one_gt_one hq hX₁.1 hτ)
    (fun _ hτ ↦ kernel_lb_pos_one_gt_one hq hX₂.1 hτ)

/-- Regime 3 (`ε = 1, 1 < q, 0 < μ`): `signChangingTimeMap` is continuous on `Ioo 0 c`. -/
theorem continuousOn_signChangingTimeMap_pos_one_of_one_lt {μ q : ℝ} (hμ : 0 < μ) (hq : 1 < q) :
    ContinuousOn (signChangingTimeMap μ 1 q) (Ioo 0 (planarCriticalPoint μ q)) :=
  continuousOn_timeMap_of_cont_lb (by linarith) (fun _ h ↦ h.1) (C := fun X ↦ μ - X ^ (q - 1))
    (continuousOn_const.sub (continuousOn_id.rpow_const fun _ hx ↦ Or.inl hx.1.ne'))
    (fun _ hX ↦ coef_r3_pos hμ hq hX) fun _ hX _ hτ ↦ kernel_lb_pos_one_gt_one hq hX.1 hτ

/-- Regime 3 (`ε = 1, 1 < q, 0 < μ`): `T(X) → 2π / √μ` as `X → 0⁺`. -/
theorem tendsto_signChangingTimeMap_pos_one_nhdsGT_zero_of_one_lt {μ q : ℝ} (hμ : 0 < μ)
    (hq : 1 < q) :
    Tendsto (signChangingTimeMap μ 1 q) (𝓝[>] 0) (𝓝 (2 * Real.pi / Real.sqrt μ)) := by
  have hpow := tendsto_rpow_pos_nhdsGT_zero (p := q - 1) (by linarith)
  refine tendsto_timeMap_two_pi_div_sqrt hμ (by linarith) self_mem_nhdsWithin hpow ?_
  filter_upwards [self_mem_nhdsWithin, hpow.eventually (gt_mem_nhds (half_pos hμ))]
    with X hX hXlt τ hτ
  exact (mul_le_mul_of_nonneg_right (by linarith) (by nlinarith [hτ.1, hτ.2])).trans
    (kernel_lb_pos_one_gt_one hq hX hτ)

/-- Regime 3 (`ε = 1, 1 < q, 0 < μ`): `T(X) → +∞` as `X → c⁻`. -/
theorem tendsto_signChangingTimeMap_pos_one_nhdsLT_criticalPoint_of_one_lt {μ q : ℝ} (hμ : 0 < μ)
    (hq : 1 < q) :
    Tendsto (signChangingTimeMap μ 1 q) (𝓝[<] (planarCriticalPoint μ q)) atTop := by
  have hc := planarCriticalPoint_pos (q := q) hμ.ne'
  have hmem : ∀ᶠ X in 𝓝[<] (planarCriticalPoint μ q), X ∈ Ioo 0 (planarCriticalPoint μ q) :=
    eventually_nhdsWithin_iff.mpr <| (eventually_gt_nhds hc).mono fun _ h1 h2 ↦ ⟨h1, h2⟩
  refine tendsto_timeMap_atTop_of_quad_one (A := μ * (q - 1)) (mul_pos hμ (by linarith))
    (δ := fun X ↦ 2 / (q + 1) * (μ - X ^ (q - 1))) (hmem.mono fun _ h ↦ h.1)
    (hmem.mono fun _ h ↦ intervalIntegrable_inv_sqrt_kernel_pos_one_of_one_lt hμ hq h) ?_ ?_
  · have h0 : 2 / (q + 1) * (μ - planarCriticalPoint μ q ^ (q - 1)) = 0 := by
      rw [planarCriticalPoint_rpow_sub_one μ hq.ne', abs_of_pos hμ]; ring
    rw [← h0]
    exact (continuousAt_const.mul (continuousAt_const.sub
      (Real.continuousAt_rpow_const _ _ (Or.inl hc.ne')))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [hmem] with X hX τ hτ
    have hcoef := coef_r3_pos hμ hq hX
    refine ⟨(mul_pos hcoef (by nlinarith [hτ.1, hτ.2])).trans_le
      (kernel_lb_pos_one_gt_one hq hX.1 ⟨hτ.1.le, hτ.2⟩), ?_⟩
    rw [signChangingKernel_apply]
    have hquad := one_sub_sq_sub_div_le_sq_of_one_lt hq ⟨hτ.1.le, hτ.2.le⟩
    have h1q : 1 - τ ^ (q + 1) ≤ 1 := sub_le_self _ (Real.rpow_nonneg hτ.1.le _)
    have hmul : 2 / (q + 1) * (μ - X ^ (q - 1)) * (1 - τ ^ (q + 1)) ≤
        2 / (q + 1) * (μ - X ^ (q - 1)) := by
      simpa using mul_le_mul_of_nonneg_left h1q
        (mul_nonneg (div_nonneg (by norm_num) (by linarith)) hcoef.le)
    have heq : μ * (1 - τ ^ 2) - 2 * 1 / (q + 1) * X ^ (q - 1) * (1 - τ ^ (q + 1)) =
        μ * (1 - τ ^ 2 - 2 / (q + 1) * (1 - τ ^ (q + 1))) +
          2 / (q + 1) * (μ - X ^ (q - 1)) * (1 - τ ^ (q + 1)) := by ring
    rw [heq]; nlinarith [mul_le_mul_of_nonneg_left hquad hμ.le]

/-- Regime 3 (`ε = 1, 1 < q, 0 < μ`): exact image `Ioi (2π / √μ)`. -/
theorem image_signChangingTimeMap_pos_one_of_one_lt {μ q : ℝ} (hμ : 0 < μ) (hq : 1 < q) :
    signChangingTimeMap μ 1 q '' Ioo 0 (planarCriticalPoint μ q) =
      Ioi (2 * Real.pi / Real.sqrt μ) :=
  image_Ioo_of_strictMono_atTop (planarCriticalPoint_pos hμ.ne')
    (continuousOn_signChangingTimeMap_pos_one_of_one_lt hμ hq)
    (strictMonoOn_signChangingTimeMap_pos_one_of_one_lt hμ hq)
    (tendsto_signChangingTimeMap_pos_one_nhdsGT_zero_of_one_lt hμ hq)
    (tendsto_signChangingTimeMap_pos_one_nhdsLT_criticalPoint_of_one_lt hμ hq)

/-! #### Regime 4: `ε = -1`, `-1 < q < 1`, `0 ≤ μ` on `Ioi 0` -/

private lemma coef_r4_pos {μ q X : ℝ} (hμ : 0 ≤ μ) (hX : 0 < X) : 0 < μ + X ^ (q - 1) := by
  linarith [Real.rpow_pos_of_pos hX (q - 1)]

/-- Kernel integrability in Regime 4 (`ε = -1, -1 < q < 1, 0 ≤ μ`, `0 < X`). -/
theorem intervalIntegrable_inv_sqrt_kernel_neg_one_of_lt_one_nonneg {μ q X : ℝ} (hμ : 0 ≤ μ)
    (hq0 : -1 < q) (hq1 : q < 1) (hX : 0 < X) :
    IntervalIntegrable (fun τ : ℝ ↦ (Real.sqrt (signChangingKernel μ (-1) q X τ))⁻¹)
      volume 0 1 :=
  intervalIntegrable_inv_sqrt_kernel_of_lowerBound hq0 (coef_r4_pos hμ hX)
    fun _ hτ ↦ kernel_lb_neg_one_lt_one hq0 hq1 hX hτ

/-- Regime 4 (`ε = -1, -1 < q < 1, 0 ≤ μ`): `signChangingTimeMap` is strictly increasing on
`Ioi 0`. -/
theorem strictMonoOn_signChangingTimeMap_neg_one_of_lt_one_nonneg {μ q : ℝ} (hμ : 0 ≤ μ)
    (hq0 : -1 < q) (hq1 : q < 1) : StrictMonoOn (signChangingTimeMap μ (-1) q) (Ioi 0) :=
  fun _ hX₁ _ hX₂ hlt ↦ signChangingTimeMap_lt_of_mul_sub_one_pos hq0 (by linarith)
    hX₁ hlt (coef_r4_pos hμ hX₁) (coef_r4_pos hμ hX₂)
    (fun _ hτ ↦ kernel_lb_neg_one_lt_one hq0 hq1 hX₁ hτ)
    (fun _ hτ ↦ kernel_lb_neg_one_lt_one hq0 hq1 hX₂ hτ)

/-- Regime 4 (`ε = -1, -1 < q < 1, 0 ≤ μ`): `signChangingTimeMap` is continuous on `Ioi 0`. -/
theorem continuousOn_signChangingTimeMap_neg_one_of_lt_one_nonneg {μ q : ℝ} (hμ : 0 ≤ μ)
    (hq0 : -1 < q) (hq1 : q < 1) : ContinuousOn (signChangingTimeMap μ (-1) q) (Ioi 0) :=
  continuousOn_timeMap_of_cont_lb hq0 Subset.rfl (C := fun X ↦ μ + X ^ (q - 1))
    (continuousOn_const.add (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (mem_Ioi.mp hx).ne'))
    (fun _ hX ↦ coef_r4_pos hμ hX) fun _ hX _ hτ ↦ kernel_lb_neg_one_lt_one hq0 hq1 hX hτ

/-- Regimes 4 & 5 (`ε = -1, -1 < q < 1`, any `μ : ℝ`): `T(X) → 0` as `X → 0⁺`. -/
theorem tendsto_signChangingTimeMap_neg_one_nhdsGT_zero_of_lt_one {μ q : ℝ} (hq0 : -1 < q)
    (hq1 : q < 1) : Tendsto (signChangingTimeMap μ (-1) q) (𝓝[>] 0) (𝓝 0) :=
  tendsto_timeMap_zero_of_lowerBound hq0 self_mem_nhdsWithin (C := fun X ↦ μ + X ^ (q - 1))
    (tendsto_atTop_add_const_left _ μ (tendsto_rpow_neg_nhdsGT_zero (by linarith)))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hX _ hτ ↦
      kernel_lb_neg_one_lt_one hq0 hq1 hX hτ)

/-- Regime 4 (`ε = -1, -1 < q < 1, 0 < μ`): `T(X) → 2π / √μ` as `X → +∞`. -/
theorem tendsto_signChangingTimeMap_neg_one_atTop_of_lt_one_pos {μ q : ℝ} (hμ : 0 < μ)
    (hq0 : -1 < q) (hq1 : q < 1) :
    Tendsto (signChangingTimeMap μ (-1) q) atTop (𝓝 (2 * Real.pi / Real.sqrt μ)) := by
  refine tendsto_timeMap_two_pi_div_sqrt hμ hq0 (eventually_gt_atTop 0)
    (tendsto_rpow_neg_zero (by linarith)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX τ hτ
  have : 0 < X ^ (q - 1) := Real.rpow_pos_of_pos hX _
  exact (mul_le_mul_of_nonneg_right (by linarith) (by nlinarith [hτ.1, hτ.2])).trans
    (kernel_lb_neg_one_lt_one hq0 hq1 hX hτ)

/-- Regime 4 (`ε = -1, -1 < q < 1, μ = 0`): `T(X) → +∞` as `X → +∞`. -/
theorem tendsto_signChangingTimeMap_zero_neg_one_atTop_of_lt_one {q : ℝ} (hq0 : -1 < q)
    (hq1 : q < 1) : Tendsto (signChangingTimeMap 0 (-1) q) atTop atTop := by
  have hT1 : 0 < signChangingTimeMap 0 (-1) q 1 :=
    signChangingTimeMap_pos_of_lowerBound hq0 zero_lt_one (coef_r4_pos le_rfl zero_lt_one)
      fun _ hτ ↦ kernel_lb_neg_one_lt_one hq0 hq1 zero_lt_one hτ
  exact ((tendsto_inv_sqrt_rpow_atTop (eventually_gt_atTop 0)
    (tendsto_rpow_neg_zero (p := q - 1) (by linarith))).atTop_mul_const hT1).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hX ↦
      (signChangingTimeMap_zero_neg_one_scaling hX).symm)

/-- Regime 4 (`ε = -1, -1 < q < 1, 0 < μ`): exact image `Ioo 0 (2π / √μ)`. -/
theorem image_signChangingTimeMap_neg_one_of_lt_one_pos {μ q : ℝ} (hμ : 0 < μ) (hq0 : -1 < q)
    (hq1 : q < 1) :
    signChangingTimeMap μ (-1) q '' Ioi 0 = Ioo 0 (2 * Real.pi / Real.sqrt μ) :=
  image_Ioi_of_strictMono_nhds
    (continuousOn_signChangingTimeMap_neg_one_of_lt_one_nonneg hμ.le hq0 hq1)
    (strictMonoOn_signChangingTimeMap_neg_one_of_lt_one_nonneg hμ.le hq0 hq1)
    (tendsto_signChangingTimeMap_neg_one_nhdsGT_zero_of_lt_one hq0 hq1)
    (tendsto_signChangingTimeMap_neg_one_atTop_of_lt_one_pos hμ hq0 hq1)

/-- Regime 4 (`ε = -1, -1 < q < 1, μ = 0`): exact image `Ioi 0`. -/
theorem image_signChangingTimeMap_zero_neg_one_of_lt_one {q : ℝ} (hq0 : -1 < q) (hq1 : q < 1) :
    signChangingTimeMap 0 (-1) q '' Ioi 0 = Ioi 0 :=
  image_Ioi_of_strictMono_atTop
    (continuousOn_signChangingTimeMap_neg_one_of_lt_one_nonneg le_rfl hq0 hq1)
    (strictMonoOn_signChangingTimeMap_neg_one_of_lt_one_nonneg le_rfl hq0 hq1)
    (tendsto_signChangingTimeMap_neg_one_nhdsGT_zero_of_lt_one hq0 hq1)
    (tendsto_signChangingTimeMap_zero_neg_one_atTop_of_lt_one hq0 hq1)

/-! #### Regime 5: `ε = -1`, `0 < q < 1`, `μ < 0` on `Ioo 0 (planarCriticalPoint μ q)` -/

private lemma coef_r5_pos {μ q X : ℝ} (hμ : μ < 0) (hq1 : q < 1)
    (hX : X ∈ Ioo 0 (planarCriticalPoint μ q)) : 0 < μ + X ^ (q - 1) := by
  have hlt := (rpow_sub_one_lt_of_lt hX.1 hX.2).2 hq1
  rw [planarCriticalPoint_rpow_sub_one μ hq1.ne, abs_of_neg hμ] at hlt; linarith

/-- Kernel integrability in Regime 5 (`ε = -1, -1 < q < 1, μ < 0`, `0 < X < c`). -/
theorem intervalIntegrable_inv_sqrt_kernel_neg_one_of_lt_one_neg {μ q X : ℝ} (hμ : μ < 0)
    (hq0 : -1 < q) (hq1 : q < 1) (hX : X ∈ Ioo 0 (planarCriticalPoint μ q)) :
    IntervalIntegrable (fun τ : ℝ ↦ (Real.sqrt (signChangingKernel μ (-1) q X τ))⁻¹)
      volume 0 1 :=
  intervalIntegrable_inv_sqrt_kernel_of_lowerBound hq0 (coef_r5_pos hμ hq1 hX)
    fun _ hτ ↦ kernel_lb_neg_one_lt_one hq0 hq1 hX.1 hτ

/-- Regime 5 (`ε = -1, -1 < q < 1, μ < 0`): `signChangingTimeMap` is strictly increasing on
`Ioo 0 c`. -/
theorem strictMonoOn_signChangingTimeMap_neg_one_of_lt_one_neg {μ q : ℝ} (hμ : μ < 0)
    (hq0 : -1 < q) (hq1 : q < 1) :
    StrictMonoOn (signChangingTimeMap μ (-1) q) (Ioo 0 (planarCriticalPoint μ q)) :=
  fun _ hX₁ _ hX₂ hlt ↦ signChangingTimeMap_lt_of_mul_sub_one_pos hq0 (by linarith)
    hX₁.1 hlt (coef_r5_pos hμ hq1 hX₁) (coef_r5_pos hμ hq1 hX₂)
    (fun _ hτ ↦ kernel_lb_neg_one_lt_one hq0 hq1 hX₁.1 hτ)
    (fun _ hτ ↦ kernel_lb_neg_one_lt_one hq0 hq1 hX₂.1 hτ)

/-- Regime 5 (`ε = -1, -1 < q < 1, μ < 0`): `signChangingTimeMap` is continuous on `Ioo 0 c`. -/
theorem continuousOn_signChangingTimeMap_neg_one_of_lt_one_neg {μ q : ℝ} (hμ : μ < 0)
    (hq0 : -1 < q) (hq1 : q < 1) :
    ContinuousOn (signChangingTimeMap μ (-1) q) (Ioo 0 (planarCriticalPoint μ q)) :=
  continuousOn_timeMap_of_cont_lb hq0 (fun _ h ↦ h.1) (C := fun X ↦ μ + X ^ (q - 1))
    (continuousOn_const.add (continuousOn_id.rpow_const fun _ hx ↦ Or.inl hx.1.ne'))
    (fun _ hX ↦ coef_r5_pos hμ hq1 hX) fun _ hX _ hτ ↦ kernel_lb_neg_one_lt_one hq0 hq1 hX.1 hτ

/-- Regime 5 (`ε = -1, 0 < q < 1, μ < 0`): `T(X) → +∞` as `X → c⁻`. -/
theorem tendsto_signChangingTimeMap_neg_one_nhdsLT_criticalPoint_of_lt_one {μ q : ℝ} (hμ : μ < 0)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (signChangingTimeMap μ (-1) q) (𝓝[<] (planarCriticalPoint μ q)) atTop := by
  have hc := planarCriticalPoint_pos (q := q) hμ.ne
  have hmem : ∀ᶠ X in 𝓝[<] (planarCriticalPoint μ q), X ∈ Ioo 0 (planarCriticalPoint μ q) :=
    eventually_nhdsWithin_iff.mpr <| (eventually_gt_nhds hc).mono fun _ h1 h2 ↦ ⟨h1, h2⟩
  refine tendsto_timeMap_atTop_of_quad_one (A := (-μ) * (1 - q))
    (mul_pos (neg_pos.mpr hμ) (by linarith)) (δ := fun X ↦ 2 / (q + 1) * (X ^ (q - 1) + μ))
    (hmem.mono fun _ h ↦ h.1)
    (hmem.mono fun _ h ↦
      intervalIntegrable_inv_sqrt_kernel_neg_one_of_lt_one_neg hμ (by linarith) hq1 h) ?_ ?_
  · have h0 : 2 / (q + 1) * (planarCriticalPoint μ q ^ (q - 1) + μ) = 0 := by
      rw [planarCriticalPoint_rpow_sub_one μ hq1.ne, abs_of_neg hμ]; ring
    rw [← h0]
    exact (continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (Or.inl hc.ne')).add
      continuousAt_const)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [hmem] with X hX τ hτ
    have hcoef := coef_r5_pos hμ hq1 hX
    refine ⟨(mul_pos hcoef (by nlinarith [hτ.1, hτ.2])).trans_le
      (kernel_lb_neg_one_lt_one (by linarith) hq1 hX.1 ⟨hτ.1.le, hτ.2⟩), ?_⟩
    rw [signChangingKernel_apply]
    have hquad := div_sub_one_sub_sq_le_sq_of_lt_one hq0 hq1 ⟨hτ.1.le, hτ.2.le⟩
    have h1q : 1 - τ ^ (q + 1) ≤ 1 := sub_le_self _ (Real.rpow_nonneg hτ.1.le _)
    have hmul : 2 / (q + 1) * (X ^ (q - 1) + μ) * (1 - τ ^ (q + 1)) ≤
        2 / (q + 1) * (X ^ (q - 1) + μ) := by
      simpa using mul_le_mul_of_nonneg_left h1q
        (mul_nonneg (div_nonneg (by norm_num) (by linarith)) (by linarith))
    have heq : μ * (1 - τ ^ 2) - 2 * (-1) / (q + 1) * X ^ (q - 1) * (1 - τ ^ (q + 1)) =
        (-μ) * (2 / (q + 1) * (1 - τ ^ (q + 1)) - (1 - τ ^ 2)) +
          2 / (q + 1) * (X ^ (q - 1) + μ) * (1 - τ ^ (q + 1)) := by ring
    rw [heq]; nlinarith [mul_le_mul_of_nonneg_left hquad (neg_pos.mpr hμ).le]

/-- Regime 5 (`ε = -1, 0 < q < 1, μ < 0`): exact image `Ioi 0`. -/
theorem image_signChangingTimeMap_neg_one_of_lt_one_neg {μ q : ℝ} (hμ : μ < 0) (hq0 : 0 < q)
    (hq1 : q < 1) :
    signChangingTimeMap μ (-1) q '' Ioo 0 (planarCriticalPoint μ q) = Ioi 0 :=
  image_Ioo_of_strictMono_atTop (planarCriticalPoint_pos hμ.ne)
    (continuousOn_signChangingTimeMap_neg_one_of_lt_one_neg hμ (by linarith) hq1)
    (strictMonoOn_signChangingTimeMap_neg_one_of_lt_one_neg hμ (by linarith) hq1)
    (tendsto_signChangingTimeMap_neg_one_nhdsGT_zero_of_lt_one (by linarith) hq1)
    (tendsto_signChangingTimeMap_neg_one_nhdsLT_criticalPoint_of_lt_one hμ hq0 hq1)

/-! #### Regime 6: `ε = 1`, `-1 < q < 1`, `0 < μ` on `Ioi (planarZeroIntercept μ q)` -/

private lemma coef_r6_pos {μ q X : ℝ} (hμ : 0 < μ) (hq0 : -1 < q) (hq1 : q < 1)
    (hX : planarZeroIntercept μ q < X) : 0 < μ - 2 / (q + 1) * X ^ (q - 1) := by
  have hxs := planarZeroIntercept_pos hμ.ne' hq0
  have hlt := (rpow_sub_one_lt_of_lt hxs hX).2 hq1
  rw [planarZeroIntercept_rpow_sub_one μ hq0 hq1.ne, abs_of_pos hμ] at hlt
  have hq1p : 0 < q + 1 := by linarith
  have heq : 2 / (q + 1) * ((q + 1) * μ / 2) = μ := by field_simp [hq1p.ne']
  linarith [mul_lt_mul_of_pos_left hlt (div_pos (show (0 : ℝ) < 2 by norm_num) hq1p)]

/-- Kernel integrability in Regime 6 (`ε = 1, -1 < q < 1, 0 < μ`, `x_* < X`). -/
theorem intervalIntegrable_inv_sqrt_kernel_pos_one_of_lt_one {μ q X : ℝ} (hμ : 0 < μ)
    (hq0 : -1 < q) (hq1 : q < 1) (hX : planarZeroIntercept μ q < X) :
    IntervalIntegrable (fun τ : ℝ ↦ (Real.sqrt (signChangingKernel μ 1 q X τ))⁻¹) volume 0 1 :=
  intervalIntegrable_inv_sqrt_kernel_of_lowerBound hq0 (coef_r6_pos hμ hq0 hq1 hX)
    fun _ hτ ↦ kernel_lb_pos_one_lt_one hq0 hq1 ((planarZeroIntercept_pos hμ.ne' hq0).trans hX) hτ

/-- Regime 6 (`ε = 1, -1 < q < 1, 0 < μ`): `signChangingTimeMap` is strictly decreasing on
`Ioi x_*`. -/
theorem strictAntiOn_signChangingTimeMap_pos_one_of_lt_one {μ q : ℝ} (hμ : 0 < μ)
    (hq0 : -1 < q) (hq1 : q < 1) :
    StrictAntiOn (signChangingTimeMap μ 1 q) (Ioi (planarZeroIntercept μ q)) := by
  have hxs := planarZeroIntercept_pos hμ.ne' hq0
  exact fun _ hX₁ _ hX₂ hlt ↦ signChangingTimeMap_lt_of_mul_sub_one_neg hq0 (by linarith)
    (hxs.trans hX₁) hlt (coef_r6_pos hμ hq0 hq1 hX₁) (coef_r6_pos hμ hq0 hq1 hX₂)
    (fun _ hτ ↦ kernel_lb_pos_one_lt_one hq0 hq1 (hxs.trans hX₁) hτ)
    (fun _ hτ ↦ kernel_lb_pos_one_lt_one hq0 hq1 (hxs.trans hX₂) hτ)

/-- Regime 6 (`ε = 1, -1 < q < 1, 0 < μ`): `signChangingTimeMap` is continuous on `Ioi x_*`. -/
theorem continuousOn_signChangingTimeMap_pos_one_of_lt_one {μ q : ℝ} (hμ : 0 < μ) (hq0 : -1 < q)
    (hq1 : q < 1) :
    ContinuousOn (signChangingTimeMap μ 1 q) (Ioi (planarZeroIntercept μ q)) := by
  have hxs := planarZeroIntercept_pos hμ.ne' hq0
  exact continuousOn_timeMap_of_cont_lb hq0 (fun _ hX ↦ hxs.trans hX)
    (C := fun X ↦ μ - 2 / (q + 1) * X ^ (q - 1))
    (continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (hxs.trans hx).ne')))
    (fun _ hX ↦ coef_r6_pos hμ hq0 hq1 hX)
    fun _ hX _ hτ ↦ kernel_lb_pos_one_lt_one hq0 hq1 (hxs.trans hX) hτ

/-- Regime 6 (`ε = 1, -1 < q < 1, 0 < μ`): `T(X) → 4π / ((1 - q) √μ)` as `X → x_*⁺`. -/
theorem tendsto_signChangingTimeMap_pos_one_nhdsGT_zeroIntercept_of_lt_one {μ q : ℝ} (hμ : 0 < μ)
    (hq0 : -1 < q) (hq1 : q < 1) :
    Tendsto (signChangingTimeMap μ 1 q) (𝓝[>] (planarZeroIntercept μ q))
      (𝓝 (4 * Real.pi / ((1 - q) * Real.sqrt μ))) := by
  have hxs := planarZeroIntercept_pos hμ.ne' hq0
  have hKpos : ∀ {τ : ℝ}, τ ∈ Ioo (0 : ℝ) 1 →
      0 < signChangingKernel μ 1 q (planarZeroIntercept μ q) τ := fun hτ ↦ by
    rw [signChangingKernel_planarZeroIntercept_pos_one hμ hq0 hq1 hτ.1.le]
    exact mul_pos (mul_pos hμ (Real.rpow_pos_of_pos hτ.1 _))
      (sub_pos.mpr (Real.rpow_lt_one hτ.1.le hτ.2 (sub_pos.mpr hq1)))
  rw [← signChangingTimeMap_planarZeroIntercept hμ hq0 hq1,
    signChangingTimeMap_eq_kernel_integral μ 1 q hxs]
  refine tendsto_timeMap_of_dominated
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hX ↦ hxs.trans hX)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hX ↦
      (intervalIntegrable_inv_sqrt_kernel_pos_one_of_lt_one hμ hq0 hq1 hX).aestronglyMeasurable)
    (intervalIntegrable_inv_sqrt_signChangingKernel_zeroIntercept hμ hq0 hq1) ?_ fun τ hτ ↦ ?_
  · filter_upwards [self_mem_nhdsWithin] with X hX τ hτ
    have hpow := ((rpow_sub_one_lt_of_lt hxs hX).2 hq1).le
    have h1q : 0 ≤ 1 - τ ^ (q + 1) :=
      sub_nonneg.mpr (Real.rpow_le_one hτ.1.le hτ.2.le (by linarith))
    have hc : 0 ≤ 2 * 1 / (q + 1) := div_nonneg (by norm_num) (by linarith)
    refine inv_anti₀ (Real.sqrt_pos.mpr (hKpos hτ)) (Real.sqrt_le_sqrt ?_)
    rw [signChangingKernel_apply, signChangingKernel_apply]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc) h1q]
  · have hcont : ContinuousAt (fun X : ℝ ↦ signChangingKernel μ 1 q X τ)
        (planarZeroIntercept μ q) :=
      continuousAt_const.sub ((continuousAt_const.mul
        (Real.continuousAt_rpow_const _ _ (Or.inl hxs.ne'))).mul continuousAt_const)
    exact (hcont.sqrt.inv₀ (Real.sqrt_pos.mpr (hKpos hτ)).ne').tendsto.mono_left nhdsWithin_le_nhds

/-- Regime 6 (`ε = 1, -1 < q < 1, 0 < μ`): `T(X) → 2π / √μ` as `X → +∞`. -/
theorem tendsto_signChangingTimeMap_pos_one_atTop_of_lt_one {μ q : ℝ} (hμ : 0 < μ) (hq0 : -1 < q)
    (hq1 : q < 1) :
    Tendsto (signChangingTimeMap μ 1 q) atTop (𝓝 (2 * Real.pi / Real.sqrt μ)) := by
  have hpow := tendsto_rpow_neg_zero (p := q - 1) (by linarith)
  refine tendsto_timeMap_two_pi_div_sqrt hμ hq0 (eventually_gt_atTop 0) hpow ?_
  have hlim : Tendsto (fun X : ℝ ↦ 2 / (q + 1) * X ^ (q - 1)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 / (q + 1))).mul hpow
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (gt_mem_nhds (half_pos hμ))]
    with X hX hXlt τ hτ
  exact (mul_le_mul_of_nonneg_right (by linarith) (by nlinarith [hτ.1, hτ.2])).trans
    (kernel_lb_pos_one_lt_one hq0 hq1 hX hτ)

/-- Regime 6 (`ε = 1, -1 < q < 1, 0 < μ`): exact image `Ioo (2π / √μ) (4π / ((1 - q) √μ))`. -/
theorem image_signChangingTimeMap_pos_one_of_lt_one {μ q : ℝ} (hμ : 0 < μ) (hq0 : -1 < q)
    (hq1 : q < 1) :
    signChangingTimeMap μ 1 q '' Ioi (planarZeroIntercept μ q) =
      Ioo (2 * Real.pi / Real.sqrt μ) (4 * Real.pi / ((1 - q) * Real.sqrt μ)) :=
  image_Ioi_of_strictAnti_nhds
    (continuousOn_signChangingTimeMap_pos_one_of_lt_one hμ hq0 hq1)
    (strictAntiOn_signChangingTimeMap_pos_one_of_lt_one hμ hq0 hq1)
    (tendsto_signChangingTimeMap_pos_one_nhdsGT_zeroIntercept_of_lt_one hμ hq0 hq1)
    (tendsto_signChangingTimeMap_pos_one_atTop_of_lt_one hμ hq0 hq1)

/-! ### 6. Non-Vacuity and Non-Tautology Witnesses -/

/-- Non-vacuity and non-tautology witnesses for `ODE.IsSignChangingTurningPoint`:
a positive turning-point witness `(μ, ε, q, X, s) = (1, -1, 3, 1, √(3 / 2))`, together with
negative witnesses showing that `0 < X`, `U(X) = s ^ 2`, and the `[0, X)` strict minimality clause
are independently nontrivial (`X = √2` satisfies `0 < X ∧ U(X) = 0 ^ 2` yet fails minimality). -/
theorem exists_isSignChangingTurningPoint_witnesses :
    IsSignChangingTurningPoint 1 (-1) 3 1 (Real.sqrt (3 / 2)) ∧
      ¬ IsSignChangingTurningPoint 1 (-1) 3 0 0 ∧
      ¬ IsSignChangingTurningPoint 1 (-1) 3 2 1 ∧
      (0 < Real.sqrt 2 ∧ planarPotentialU 1 1 3 (Real.sqrt 2) = 0 ^ 2 ∧
        ¬ IsSignChangingTurningPoint 1 1 3 (Real.sqrt 2) 0) := by
  have hrpow4 : ∀ x : ℝ, x ^ ((3 : ℝ) + 1) = x ^ 4 := fun x ↦ by
    rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]
  refine ⟨⟨zero_lt_one, ?_, ?_⟩, fun h ↦ lt_irrefl 0 h.1, fun h ↦ ?_,
    Real.sqrt_pos.mpr two_pos, ?_, fun h ↦ ?_⟩
  · rw [planarPotentialU_apply, abs_of_pos zero_lt_one, Real.one_rpow,
      Real.sq_sqrt (by norm_num)]; norm_num
  · intro x hx
    rw [planarPotentialU_apply, abs_of_nonneg hx.1, hrpow4, Real.sq_sqrt (by norm_num)]
    have : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    nlinarith [sq_nonneg x, hx.1, hx.2]
  · have hU := h.2.1
    rw [planarPotentialU_apply, abs_of_pos (by norm_num : (0 : ℝ) < 2), hrpow4] at hU
    norm_num at hU
  · rw [planarPotentialU_apply, abs_of_pos (Real.sqrt_pos.mpr two_pos), hrpow4,
      show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, Real.sq_sqrt two_pos.le]; norm_num
  · have h0 := h.2.2 0 ⟨le_rfl, Real.sqrt_pos.mpr two_pos⟩
    rw [planarPotentialU_zero (by norm_num)] at h0; norm_num at h0

end ODE
