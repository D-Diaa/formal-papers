/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.SymmetricCriticality
public import PaperLib.Analysis.SemilinearEllipticSplitting.KwongUniqueProof
public import TauCeti.Analysis.Sobolev.W1p.Density

import PaperLib.Analysis.SemilinearEllipticSplitting.KwongFreqScale
import PaperLib.Analysis.SemilinearEllipticSplitting.PohozaevVirial
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

/-!
# Weinstein's Sharp Gagliardo--Nirenberg Inequality in Every Dimension

For every spatial dimension $N \ge 1$ and energy-subcritical exponent $p \in \mathbb{R}$ satisfying
`TauCeti.IsEnergySubcritical N p` ($2 < p$, and $p < 2 N / (N - 2)$ when $N \ge 3$), this module
constructs Weinstein's normalized ground state $W_{N,p} \in W^{1,2}(\mathbb{R}^N)$ from Kwong's
unique positive radial unit-frequency ground state $Q_{N,p}$, proves its Euler--Lagrange equation,
orbital and radial uniqueness, and exact Pohozaev--Nehari norm balances, and establishes Weinstein's
sharp Gagliardo--Nirenberg inequality on `TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
2` with attainment and variational infimum characterization.

## Main declarations

* `GagliardoNirenberg.interpExp`: interpolation exponent $\delta(N, p) = \frac{N(p - 2)}{2 p}$, with
  `interpExp_pos`, `interpExp_lt_one`, and `one_sub_interpExp_pos`.
* `GagliardoNirenberg.unitGroundState`, `GagliardoNirenberg.unitGroundStateRadialFun`: positive
  radial $C^2$ ground state $Q_{N,p} \in H_0^1(\mathbb{R}^N)$ of $-\Delta Q + Q = |Q|^{p - 2} Q$ and
  Pohozaev--Nehari identities `norm_gradient_unitGroundState_sq`,
  `integral_abs_value_unitGroundState_rpow`, and `autonomousAction_unitGroundState`.
* `GagliardoNirenberg.translate`, `GagliardoNirenberg.weinsteinScaleBeta`,
  `GagliardoNirenberg.weinsteinScaleAlpha`, `GagliardoNirenberg.weinsteinProfile`,
  `GagliardoNirenberg.weinsteinRadialFun`, `GagliardoNirenberg.IsWeakWeinsteinSol`: whole-space
  translation on $W^{1,2}(\mathbb{R}^N)$, Weinstein's normalized radial ground state $W_{N,p}$, its
  weak PDE, norm identities, orbital uniqueness `exists_eq_translate_weinsteinProfile`, and radial
  uniqueness `eq_weinsteinProfile_of_radial`.
* `GagliardoNirenberg.sharpConst`, `GagliardoNirenberg.memLp_value_of_isEnergySubcritical`,
  `GagliardoNirenberg.integrable_abs_value_rpow_of_isEnergySubcritical`,
  `GagliardoNirenberg.integral_abs_value_rpow_le_sharpConst`,
  `GagliardoNirenberg.rpow_integral_abs_value_le_sharpConst`,
  `GagliardoNirenberg.eLpNorm_toReal_le_sharpConst`,
  `GagliardoNirenberg.integral_abs_value_weinsteinProfile_eq_sharpConst`,
  `GagliardoNirenberg.isLeast_weinsteinQuotient_image`, `GagliardoNirenberg.inv_sharpConst_eq_sInf`:
  sharp Gagliardo--Nirenberg constant, inequalities, attainment, and variational infimum.
-/

public section
noncomputable section

namespace GagliardoNirenberg

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => TauCeti.W1p0 volume Ω 2
local notation "H¹(" Ω ")" => TauCeti.W1p volume Ω 2

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup

/-! ### Interpolation exponent -/

section InterpExp

/-- The Gagliardo--Nirenberg gradient interpolation exponent
$\delta(N, p) = \frac{N(p - 2)}{2p}$. -/
def interpExp (N : ℕ) (p : ℝ) : ℝ := (N : ℝ) * (p - 2) / (2 * p)

/-- Definitional formula for `GagliardoNirenberg.interpExp`. -/
theorem interpExp_def (N : ℕ) (p : ℝ) : interpExp N p = (N : ℝ) * (p - 2) / (2 * p) := by rfl

@[simp, grind =] theorem interpExp_zero_left (p : ℝ) : interpExp 0 p = 0 := by simp [interpExp]

@[simp, grind =] theorem interpExp_two_right (N : ℕ) : interpExp N 2 = 0 := by simp [interpExp]

/-- For every energy-subcritical pair $(N, p)$, $\delta(N, p) > 0$. -/
theorem interpExp_pos {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    0 < interpExp N p := by
  obtain ⟨hN, hp2, -⟩ := TauCeti.isEnergySubcritical_iff.mp hp
  exact div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (sub_pos.mpr hp2)) (by linarith)

/-- For every energy-subcritical pair $(N, p)$, $\delta(N, p) < 1$. -/
theorem interpExp_lt_one {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    interpExp N p < 1 := by
  obtain ⟨hN, hp2, hpstar⟩ := TauCeti.isEnergySubcritical_iff.mp hp
  rw [interpExp_def, div_lt_one (by linarith : 0 < 2 * p)]
  by_cases hN3 : 3 ≤ N
  · have hlt := hpstar hN3; rw [TauCeti.sobolevCriticalExp_def] at hlt
    have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith [show (3 : ℝ) ≤ N from Nat.cast_le.mpr hN3]
    linarith [(lt_div_iff₀ hN2).mp hlt]
  · nlinarith [show (N : ℝ) ≤ 2 from by exact_mod_cast (show N ≤ 2 by omega)]

/-- For every energy-subcritical pair $(N, p)$, $1 - \delta(N, p) > 0$. -/
theorem one_sub_interpExp_pos {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    0 < 1 - interpExp N p := sub_pos.mpr (interpExp_lt_one hp)

end InterpExp

/-! ### Unit-frequency Kwong ground state and Pohozaev--Nehari identities -/

section UnitGroundState

/-- Canonical positive radial ground state $Q_{N,p} \in H_0^1(\mathbb{R}^N)$ solving
$-\Delta Q + Q = |Q|^{p - 2} Q$ weakly on $\mathbb{R}^N$. -/
def unitGroundState {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) : H₀¹(⊤Ω[N]) :=
  (TauCeti.kwong_fixedFreq_uniqueness_proof hp one_pos).choose

/-- Definitional equality for `GagliardoNirenberg.unitGroundState`. -/
theorem unitGroundState_def {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    unitGroundState hp = (TauCeti.kwong_fixedFreq_uniqueness_proof hp one_pos).choose := by rfl

/-- Canonical positive strictly decreasing $C^2$ radial profile $q_{N,p} : \mathbb{R} \to
\mathbb{R}$ representing `unitGroundState hp` via $Q_{N,p}(x) = q_{N,p}(\|x\|)$ a.e. -/
def unitGroundStateRadialFun {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) : ℝ → ℝ :=
  (TauCeti.kwong_fixedFreq_uniqueness_proof hp one_pos).choose_spec.choose

/-- Definitional equality for `GagliardoNirenberg.unitGroundStateRadialFun`. -/
theorem unitGroundStateRadialFun_def {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    unitGroundStateRadialFun hp =
      (TauCeti.kwong_fixedFreq_uniqueness_proof hp one_pos).choose_spec.choose := by rfl

private lemma unitGroundState_spec {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    unitGroundState hp ≠ 0 ∧
    ContDiff ℝ 2 (unitGroundStateRadialFun hp) ∧
    TauCeti.IsAutonomousLimitSol p 1 (unitGroundState hp) ∧
    (∀ r : ℝ, 0 ≤ r → 0 < unitGroundStateRadialFun hp r) ∧
    StrictAntiOn (unitGroundStateRadialFun hp) (Ici 0) ∧
    ((TauCeti.W1p.value (unitGroundState hp : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ unitGroundStateRadialFun hp ‖x‖) ∧
    (∀ v : H₀¹(⊤Ω[N]), v ≠ 0 →
      (∀ᵐ x : ℝ^[N], 0 ≤ TauCeti.W1p.value (v : H¹(⊤Ω[N])) x) →
      TauCeti.IsAutonomousLimitSol p 1 v →
      ∃ y : ℝ^[N], v = TauCeti.W1p0.translateUniv y (unitGroundState hp)) ∧
    (∀ v : H₀¹(⊤Ω[N]), TauCeti.IsMassNehariMember ⊤Ω[N] p 1 0 v →
      TauCeti.autonomousAction ⊤Ω[N] p 1 (unitGroundState hp) ≤
        TauCeti.autonomousAction ⊤Ω[N] p 1 v ∧
      (TauCeti.autonomousAction ⊤Ω[N] p 1 v =
          TauCeti.autonomousAction ⊤Ω[N] p 1 (unitGroundState hp) ↔
        ∃ y : ℝ^[N], v = TauCeti.W1p0.translateUniv y (unitGroundState hp) ∨
          v = -TauCeti.W1p0.translateUniv y (unitGroundState hp))) :=
  (TauCeti.kwong_fixedFreq_uniqueness_proof hp one_pos).choose_spec.choose_spec

/-- `unitGroundState hp` is nonzero. -/
theorem unitGroundState_ne_zero {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    unitGroundState hp ≠ 0 := (unitGroundState_spec hp).1

/-- `unitGroundStateRadialFun hp` is of class $C^2(\mathbb{R})$. -/
theorem contDiff_unitGroundStateRadialFun {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    ContDiff ℝ 2 (unitGroundStateRadialFun hp) := (unitGroundState_spec hp).2.1

/-- `unitGroundStateRadialFun hp` is strictly positive on $[0, \infty)$. -/
theorem unitGroundStateRadialFun_pos {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p)
    {r : ℝ} (hr : 0 ≤ r) : 0 < unitGroundStateRadialFun hp r :=
  (unitGroundState_spec hp).2.2.2.1 r hr

/-- `unitGroundStateRadialFun hp` is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_unitGroundStateRadialFun {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) : StrictAntiOn (unitGroundStateRadialFun hp) (Ici 0) :=
  (unitGroundState_spec hp).2.2.2.2.1

/-- Almost-everywhere radial representation $Q_{N,p}(x) = q_{N,p}(\|x\|)$ on $\mathbb{R}^N$. -/
theorem value_unitGroundState_ae {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    (TauCeti.W1p.value (unitGroundState hp : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ unitGroundStateRadialFun hp ‖x‖ := (unitGroundState_spec hp).2.2.2.2.2.1

/-- `unitGroundState hp` solves $-\Delta Q + Q = |Q|^{p - 2} Q$ weakly on $\mathbb{R}^N$. -/
theorem unitGroundState_isAutonomousLimitSol {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) :
    TauCeti.IsAutonomousLimitSol p 1 (unitGroundState hp) :=
  (unitGroundState_spec hp).2.2.1

/-- `unitGroundState hp` belongs to the $\lambda = 1$ Nehari manifold. -/
theorem unitGroundState_isMassNehariMember {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) :
    TauCeti.IsMassNehariMember ⊤Ω[N] p 1 0 (unitGroundState hp) :=
  (TauCeti.isAutonomousLimitSol_iff.mp (unitGroundState_isAutonomousLimitSol hp)).isMassNehariMember
    (TauCeti.isEnergySubcritical_iff.mp hp).2.1 (unitGroundState_ne_zero hp)

/-- Strict positivity of the $L^2(\mathbb{R}^N)$ norm of `unitGroundState hp`. -/
theorem norm_value_unitGroundState_pos {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    0 < ‖TauCeti.W1p.value (unitGroundState hp : H¹(⊤Ω[N]))‖ :=
  norm_pos_iff.mpr fun h0 ↦ unitGroundState_ne_zero hp <|
    TauCeti.W1p0.ext_value (p := 2) (by rwa [Submodule.coe_zero, TauCeti.W1p.value_zero])

/-- Exact Pohozaev--Nehari gradient norm identity
$\|\nabla Q_{N,p}\|_2^2 = \frac{\delta}{1 - \delta} \|Q_{N,p}\|_2^2$. -/
theorem norm_gradient_unitGroundState_sq {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    ‖TauCeti.W1p.gradient (unitGroundState hp : H¹(⊤Ω[N]))‖ ^ 2 =
      interpExp N p / (1 - interpExp N p) *
        ‖TauCeti.W1p.value (unitGroundState hp : H¹(⊤Ω[N]))‖ ^ 2 := by
  have hp0 : p ≠ 0 := by linarith [(TauCeti.isEnergySubcritical_iff.mp hp).2.1]
  have h1δ : 1 - interpExp N p ≠ 0 := (one_sub_interpExp_pos hp).ne'
  have hneh := (TauCeti.isMassNehariMember_iff.mp (unitGroundState_isMassNehariMember hp)).2.2.2
  simp only [one_mul, Pi.zero_apply, zero_mul, integral_zero, add_zero,
    Opens.coe_top, setIntegral_univ] at hneh
  have hpoh := TauCeti.pohozaev_wholeSpace_identity_proof hp
    (unitGroundState_isAutonomousLimitSol hp)
  rw [mul_one, ← hneh] at hpoh
  have hrel : (1 - interpExp N p) * ‖TauCeti.W1p.gradient (unitGroundState hp : H¹(⊤Ω[N]))‖ ^ 2 =
      interpExp N p * ‖TauCeti.W1p.value (unitGroundState hp : H¹(⊤Ω[N]))‖ ^ 2 := by
    rw [interpExp_def]; field_simp [hp0] at hpoh ⊢; linarith
  exact (eq_div_iff h1δ).mpr (by linarith) |>.trans (div_mul_eq_mul_div _ _ _).symm

/-- Exact Pohozaev--Nehari potential integral identity
$\int_{\mathbb{R}^N} |Q_{N,p}(x)|^p \, dx = \frac{1}{1 - \delta} \|Q_{N,p}\|_2^2$. -/
theorem integral_abs_value_unitGroundState_rpow {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) :
    (∫ x : ℝ^[N], |TauCeti.W1p.value (unitGroundState hp : H¹(⊤Ω[N])) x| ^ p) =
      1 / (1 - interpExp N p) * ‖TauCeti.W1p.value (unitGroundState hp : H¹(⊤Ω[N]))‖ ^ 2 := by
  have h1δ : 1 - interpExp N p ≠ 0 := (one_sub_interpExp_pos hp).ne'
  have hneh := (TauCeti.isMassNehariMember_iff.mp (unitGroundState_isMassNehariMember hp)).2.2.2
  simp only [one_mul, Pi.zero_apply, zero_mul, integral_zero, add_zero,
    Opens.coe_top, setIntegral_univ] at hneh
  rw [← hneh, norm_gradient_unitGroundState_sq hp]; field_simp [h1δ]; ring

/-- Exact ground-state autonomous action identity
$E_{1,\infty}(Q_{N,p}) = \frac{p - 2}{2 p (1 - \delta)} \|Q_{N,p}\|_2^2$. -/
theorem autonomousAction_unitGroundState {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    TauCeti.autonomousAction ⊤Ω[N] p 1 (unitGroundState hp) =
      (p - 2) / (2 * p * (1 - interpExp N p)) *
        ‖TauCeti.W1p.value (unitGroundState hp : H¹(⊤Ω[N]))‖ ^ 2 := by
  have hp0 : p ≠ 0 := by linarith [(TauCeti.isEnergySubcritical_iff.mp hp).2.1]
  have h1δ : 1 - interpExp N p ≠ 0 := (one_sub_interpExp_pos hp).ne'
  rw [TauCeti.autonomousAction_def, TauCeti.autonomousEnergy_def]
  simp only [Opens.coe_top, setIntegral_univ]
  rw [norm_gradient_unitGroundState_sq hp, integral_abs_value_unitGroundState_rpow hp]
  field_simp [hp0, h1δ]; ring

end UnitGroundState

/-! ### Whole-space `W^{1,2}` translation and Weinstein's normalized ground state -/

section WeinsteinProfile

private def toW1p0Equiv (N : ℕ) : H¹(⊤Ω[N]) ≃ₗᵢ[ℝ] H₀¹(⊤Ω[N]) where
  toFun u := ⟨u, TauCeti.W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top u⟩
  invFun u := (u : H¹(⊤Ω[N]))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

private lemma w1p0_value_smul {N : ℕ} (c : ℝ) (u : H₀¹(⊤Ω[N])) :
    TauCeti.W1p.value ((c • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
      c • TauCeti.W1p.value (u : H¹(⊤Ω[N])) :=
  TauCeti.W1p.value_smul c (u : H¹(⊤Ω[N]))

private lemma w1p0_gradient_smul {N : ℕ} (c : ℝ) (u : H₀¹(⊤Ω[N])) :
    TauCeti.W1p.gradient ((c • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
      c • TauCeti.W1p.gradient (u : H¹(⊤Ω[N])) :=
  TauCeti.W1p.gradient_smul c (u : H¹(⊤Ω[N]))

private lemma w1p0_norm_value_smul {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (u : H₀¹(⊤Ω[N])) :
    ‖TauCeti.W1p.value ((c • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ =
      c * ‖TauCeti.W1p.value (u : H¹(⊤Ω[N]))‖ :=
  (congrArg norm (w1p0_value_smul c u)).trans
    ((norm_smul c _).trans (congrArg (· * _) (Real.norm_of_nonneg hc)))

private lemma w1p0_norm_gradient_smul {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (u : H₀¹(⊤Ω[N])) :
    ‖TauCeti.W1p.gradient ((c • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ =
      c * ‖TauCeti.W1p.gradient (u : H¹(⊤Ω[N]))‖ :=
  (congrArg norm (w1p0_gradient_smul c u)).trans
    ((norm_smul c _).trans (congrArg (· * _) (Real.norm_of_nonneg hc)))

private lemma w1p0_inner_value_smul_left {N : ℕ} (c : ℝ) (u : H₀¹(⊤Ω[N])) (φ : H¹(⊤Ω[N])) :
    ⟪TauCeti.W1p.value ((c • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])), TauCeti.W1p.value φ⟫_ℝ =
      c * ⟪TauCeti.W1p.value (u : H¹(⊤Ω[N])), TauCeti.W1p.value φ⟫_ℝ :=
  (congrArg (⟪·, TauCeti.W1p.value φ⟫_ℝ) (w1p0_value_smul c u)).trans (real_inner_smul_left _ _ c)

private lemma w1p0_inner_gradient_smul_left {N : ℕ} (c : ℝ) (u : H₀¹(⊤Ω[N])) (φ : H¹(⊤Ω[N])) :
    ⟪TauCeti.W1p.gradient ((c • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])), TauCeti.W1p.gradient φ⟫_ℝ =
      c * ⟪TauCeti.W1p.gradient (u : H¹(⊤Ω[N])), TauCeti.W1p.gradient φ⟫_ℝ :=
  (congrArg (⟪·, TauCeti.W1p.gradient φ⟫_ℝ) (w1p0_gradient_smul c u)).trans
    (real_inner_smul_left _ _ c)

private lemma w1p0_value_smul_ae {N : ℕ} (c : ℝ) (u : H₀¹(⊤Ω[N])) :
    (TauCeti.W1p.value ((c • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ c * TauCeti.W1p.value (u : H¹(⊤Ω[N])) x := by
  have h1 := TauCeti.W1p.value_smul_ae (mu := volume) (Omega := ⊤Ω[N]) (p := 2) c (u : H¹(⊤Ω[N]))
  simp only [Opens.coe_top, Measure.restrict_univ] at h1
  exact h1.mono fun x hx ↦ by
    change TauCeti.W1p.value (c • (u : H¹(⊤Ω[N]))) x = _
    rw [hx, Pi.smul_apply, smul_eq_mul]

private lemma w1p0_integral_abs_rpow_smul {N : ℕ} {c : ℝ} (hc : 0 < c) (p : ℝ) (u : H₀¹(⊤Ω[N])) :
    (∫ x : ℝ^[N], |TauCeti.W1p.value ((c • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p) =
      c ^ p * ∫ x : ℝ^[N], |TauCeti.W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by
  rw [← integral_const_mul]
  exact integral_congr_ae ((w1p0_value_smul_ae c u).mono fun _ hx ↦ by
    dsimp only; rw [hx, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)])

private lemma ae_comp_smul_pos {N : ℕ} {P : ℝ^[N] → Prop} {t : ℝ} (ht : 0 < t)
    (h : ∀ᵐ x : ℝ^[N], P x) : ∀ᵐ x : ℝ^[N], P (t • x) := by
  rw [ae_iff] at h ⊢
  change (volume : Measure ℝ^[N]) ((fun x : ℝ^[N] ↦ t • x) ⁻¹' {z : ℝ^[N] | ¬ P z}) = 0
  rw [Measure.addHaar_preimage_smul volume ht.ne', h, mul_zero]

/-- Whole-space spatial translation linear isometry $T_y : W^{1,2}(\mathbb{R}^N) \simeq_{\ell i}
W^{1,2}(\mathbb{R}^N)$ sending $u$ to $x \mapsto u(x - y)$. -/
def translate {N : ℕ} (y : ℝ^[N]) : H¹(⊤Ω[N]) ≃ₗᵢ[ℝ] H¹(⊤Ω[N]) :=
  (toW1p0Equiv N).trans ((TauCeti.W1p0.translateUniv y).trans (toW1p0Equiv N).symm)

/-- Definitional action of `GagliardoNirenberg.translate` via `TauCeti.W1p0.translateUniv`. -/
theorem translate_def {N : ℕ} (y : ℝ^[N]) (u : H¹(⊤Ω[N])) :
    translate y u =
      (TauCeti.W1p0.translateUniv y
        ⟨u, TauCeti.W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top u⟩ : H¹(⊤Ω[N])) := by rfl

/-- Almost-everywhere value formula `(translate y u)(x) = u(x - y)` on $\mathbb{R}^N$. -/
theorem value_translate_ae {N : ℕ} (y : ℝ^[N]) (u : H¹(⊤Ω[N])) :
    (TauCeti.W1p.value (translate y u) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ TauCeti.W1p.value u (x - y) :=
  TauCeti.W1p0.value_translateUniv_ae y
    ⟨u, TauCeti.W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top u⟩

/-- Almost-everywhere weak-gradient formula `∇(translate y u)(x) = ∇u(x - y)` on $\mathbb{R}^N$. -/
theorem gradient_translate_ae {N : ℕ} (y : ℝ^[N]) (u : H¹(⊤Ω[N])) :
    (TauCeti.W1p.gradient (translate y u) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ TauCeti.W1p.gradient u (x - y) :=
  TauCeti.W1p0.gradient_translateUniv_ae y
    ⟨u, TauCeti.W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top u⟩

@[simp] theorem translate_zero {N : ℕ} :
    translate (0 : ℝ^[N]) = LinearIsometryEquiv.refl ℝ H¹(⊤Ω[N]) :=
  LinearIsometryEquiv.ext fun u ↦
    congrArg (fun f : H₀¹(⊤Ω[N]) ≃ₗᵢ[ℝ] H₀¹(⊤Ω[N]) ↦ (f (toW1p0Equiv N u) : H¹(⊤Ω[N])))
      (TauCeti.W1p0.translateUniv_zero (N := N))

@[simp] theorem translate_symm {N : ℕ} (y : ℝ^[N]) :
    (translate y).symm = translate (-y) :=
  LinearIsometryEquiv.ext fun u ↦
    congrArg (fun f : H₀¹(⊤Ω[N]) ≃ₗᵢ[ℝ] H₀¹(⊤Ω[N]) ↦ (f (toW1p0Equiv N u) : H¹(⊤Ω[N])))
      (TauCeti.W1p0.translateUniv_symm y)

/-- Group law `translate y₁ (translate y₂ u) = translate (y₁ + y₂) u` on $W^{1,2}(\mathbb{R}^N)$. -/
theorem translate_add {N : ℕ} (y₁ y₂ : ℝ^[N]) (u : H¹(⊤Ω[N])) :
    translate y₁ (translate y₂ u) = translate (y₁ + y₂) u :=
  congrArg Subtype.val (TauCeti.W1p0.translateUniv_translateUniv y₁ y₂ (toW1p0Equiv N u))

/-- Spatial dilation factor $\beta(N, p) = \sqrt{(1 - \delta) / \delta}$ normalizing
$\|\nabla W_{N,p}\|_2 = \|W_{N,p}\|_2$. -/
def weinsteinScaleBeta (N : ℕ) (p : ℝ) : ℝ := √((1 - interpExp N p) / interpExp N p)

/-- Definitional formula for `GagliardoNirenberg.weinsteinScaleBeta`. -/
theorem weinsteinScaleBeta_def (N : ℕ) (p : ℝ) :
    weinsteinScaleBeta N p = √((1 - interpExp N p) / interpExp N p) := by rfl

/-- Positivity of `weinsteinScaleBeta N p` in the energy-subcritical regime. -/
theorem weinsteinScaleBeta_pos {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    0 < weinsteinScaleBeta N p :=
  Real.sqrt_pos.mpr (div_pos (one_sub_interpExp_pos hp) (interpExp_pos hp))

/-- Exact square identity $\beta(N, p)^2 = \frac{1 - \delta}{\delta}$. -/
theorem weinsteinScaleBeta_sq {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    weinsteinScaleBeta N p ^ 2 = (1 - interpExp N p) / interpExp N p :=
  Real.sq_sqrt (div_nonneg (one_sub_interpExp_pos hp).le (interpExp_pos hp).le)

/-- Amplitude factor $\alpha(N, p) = \bigl(\frac{p(1 - \delta)}{2}\bigr)^{1 / (p - 2)}$ normalizing
$\int_{\mathbb{R}^N} |W_{N,p}|^p = \frac{p}{2} \|W_{N,p}\|_2^2$. -/
def weinsteinScaleAlpha (N : ℕ) (p : ℝ) : ℝ := (p * (1 - interpExp N p) / 2) ^ (1 / (p - 2))

/-- Definitional formula for `GagliardoNirenberg.weinsteinScaleAlpha`. -/
theorem weinsteinScaleAlpha_def (N : ℕ) (p : ℝ) :
    weinsteinScaleAlpha N p = (p * (1 - interpExp N p) / 2) ^ (1 / (p - 2)) := by rfl

/-- Positivity of `weinsteinScaleAlpha N p` in the energy-subcritical regime. -/
theorem weinsteinScaleAlpha_pos {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    0 < weinsteinScaleAlpha N p := by
  have hp2 : 2 < p := (TauCeti.isEnergySubcritical_iff.mp hp).2.1
  exact Real.rpow_pos_of_pos
    (div_pos (mul_pos (by linarith) (one_sub_interpExp_pos hp)) zero_lt_two) _

/-- Exact power identity $\alpha(N, p)^{p - 2} = \frac{p(1 - \delta)}{2}$. -/
theorem weinsteinScaleAlpha_rpow_sub_two {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    weinsteinScaleAlpha N p ^ (p - 2) = p * (1 - interpExp N p) / 2 := by
  have hp2 : 2 < p := (TauCeti.isEnergySubcritical_iff.mp hp).2.1
  rw [weinsteinScaleAlpha_def,
    ← Real.rpow_mul (div_nonneg (mul_nonneg (by linarith) (one_sub_interpExp_pos hp).le)
      zero_le_two),
    one_div_mul_cancel (sub_pos.mpr hp2).ne', Real.rpow_one]

private def weinsteinProfile0 {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    H₀¹(⊤Ω[N]) :=
  weinsteinScaleAlpha N p •
    TauCeti.W1p0.dilateUniv (N := N) (weinsteinScaleBeta N p) (weinsteinScaleBeta_pos hp)
      (unitGroundState hp)

/-- **Weinstein's normalized ground state** $W_{N,p} \in W^{1,2}(\mathbb{R}^N)$ defined by
$W_{N,p}(x) = \alpha(N, p) \, Q_{N,p}(\beta(N, p) x)$. -/
def weinsteinProfile {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) : H¹(⊤Ω[N]) :=
  (weinsteinProfile0 hp : H¹(⊤Ω[N]))

/-- Definitional formula for `GagliardoNirenberg.weinsteinProfile`. -/
theorem weinsteinProfile_def {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    weinsteinProfile hp =
      ((weinsteinScaleAlpha N p •
        TauCeti.W1p0.dilateUniv (N := N) (weinsteinScaleBeta N p) (weinsteinScaleBeta_pos hp)
          (unitGroundState hp) : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) := by rfl

/-- Radial profile $w_{N,p} : \mathbb{R} \to \mathbb{R}$ representing `weinsteinProfile hp` via
$W_{N,p}(x) = w_{N,p}(\|x\|)$ a.e. on $\mathbb{R}^N$. -/
def weinsteinRadialFun {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) (r : ℝ) : ℝ :=
  weinsteinScaleAlpha N p * unitGroundStateRadialFun hp (weinsteinScaleBeta N p * r)

/-- Definitional formula for `GagliardoNirenberg.weinsteinRadialFun`. -/
theorem weinsteinRadialFun_def {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) (r : ℝ) :
    weinsteinRadialFun hp r =
      weinsteinScaleAlpha N p * unitGroundStateRadialFun hp (weinsteinScaleBeta N p * r) := by rfl

/-- `weinsteinProfile hp` is nonzero in $W^{1,2}(\mathbb{R}^N)$. -/
theorem weinsteinProfile_ne_zero {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    weinsteinProfile hp ≠ 0 := by
  intro h0
  have hdil : TauCeti.W1p0.dilateUniv (N := N) (weinsteinScaleBeta N p) (weinsteinScaleBeta_pos hp)
      (unitGroundState hp) = 0 :=
    (smul_eq_zero.mp (Subtype.ext h0 : weinsteinProfile0 hp = 0)).resolve_left
      (weinsteinScaleAlpha_pos hp).ne'
  exact unitGroundState_ne_zero hp
    ((TauCeti.W1p0.dilateUniv (N := N) (weinsteinScaleBeta N p)
      (weinsteinScaleBeta_pos hp)).injective (hdil.trans (map_zero _).symm))

/-- `weinsteinRadialFun hp` is of class $C^2(\mathbb{R})$. -/
theorem contDiff_weinsteinRadialFun {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    ContDiff ℝ 2 (weinsteinRadialFun hp) :=
  contDiff_const.mul
    ((contDiff_unitGroundStateRadialFun hp).comp (contDiff_const.mul contDiff_id))

/-- `weinsteinRadialFun hp` is strictly positive on $[0, \infty)$. -/
theorem weinsteinRadialFun_pos {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p)
    {r : ℝ} (hr : 0 ≤ r) : 0 < weinsteinRadialFun hp r :=
  mul_pos (weinsteinScaleAlpha_pos hp)
    (unitGroundStateRadialFun_pos hp (mul_nonneg (weinsteinScaleBeta_pos hp).le hr))

/-- `weinsteinRadialFun hp` is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_weinsteinRadialFun {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    StrictAntiOn (weinsteinRadialFun hp) (Ici 0) := fun _ hr₁ _ hr₂ hlt ↦
  have hβ := weinsteinScaleBeta_pos hp
  mul_lt_mul_of_pos_left
    (strictAntiOn_unitGroundStateRadialFun hp (mul_nonneg hβ.le hr₁) (mul_nonneg hβ.le hr₂)
      (mul_lt_mul_of_pos_left hlt hβ))
    (weinsteinScaleAlpha_pos hp)

/-- Almost-everywhere radial formula $W_{N,p}(x) = w_{N,p}(\|x\|)$ on $\mathbb{R}^N$. -/
theorem value_weinsteinProfile_ae {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    (TauCeti.W1p.value (weinsteinProfile hp) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ weinsteinRadialFun hp ‖x‖ := by
  have hβ := weinsteinScaleBeta_pos hp
  have h1 := w1p0_value_smul_ae (weinsteinScaleAlpha N p)
    (TauCeti.W1p0.dilateUniv (N := N) (weinsteinScaleBeta N p) hβ (unitGroundState hp))
  have h2 := TauCeti.W1p0.value_dilateUniv_ae (N := N) (weinsteinScaleBeta N p) hβ
    (unitGroundState hp)
  have h3 := ae_comp_smul_pos hβ (value_unitGroundState_ae hp)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change TauCeti.W1p.value (weinsteinProfile0 hp : H¹(⊤Ω[N])) x = _
  rw [weinsteinProfile0, hx1, hx2, hx3, norm_smul, Real.norm_of_nonneg hβ.le, weinsteinRadialFun]

/-- `weinsteinProfile hp` belongs to `TauCeti.w1pRadialSubspace (EuclideanSpace ℝ (Fin N))`. -/
theorem weinsteinProfile_mem_w1pRadialSubspace {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) :
    weinsteinProfile hp ∈ TauCeti.w1pRadialSubspace ℝ^[N] := by
  rw [TauCeti.mem_w1pRadialSubspace_iff_value_ae]; intro Q
  have h1 := value_weinsteinProfile_ae hp
  have h2 := Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp h1
  filter_upwards [h1, h2] with x hx1 hx2
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2, Q.norm_map]

/-- Strict positivity of the $L^2(\mathbb{R}^N)$ norm of `weinsteinProfile hp`. -/
theorem norm_value_weinsteinProfile_pos {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    0 < ‖TauCeti.W1p.value (weinsteinProfile hp)‖ :=
  norm_pos_iff.mpr fun h0 ↦ weinsteinProfile_ne_zero hp <|
    TauCeti.W1p.ext_value (by rwa [TauCeti.W1p.value_zero])

/-- Exact Weinstein gradient-mass balance $\|\nabla W_{N,p}\|_2 = \|W_{N,p}\|_2$. -/
theorem norm_gradient_weinsteinProfile {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    ‖TauCeti.W1p.gradient (weinsteinProfile hp)‖ = ‖TauCeti.W1p.value (weinsteinProfile hp)‖ := by
  have hα := weinsteinScaleAlpha_pos hp; have hβ := weinsteinScaleBeta_pos hp
  have hδ := interpExp_pos hp; have h1δ := one_sub_interpExp_pos hp
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  set Q_dil := TauCeti.W1p0.dilateUniv (N := N) (weinsteinScaleBeta N p) hβ (unitGroundState hp)
  have hv : ‖TauCeti.W1p.value (weinsteinProfile hp)‖ =
      weinsteinScaleAlpha N p * ((weinsteinScaleBeta N p) ^ (-(N : ℝ) / 2) *
        ‖TauCeti.W1p.value (unitGroundState hp : H¹(⊤Ω[N]))‖) :=
    (w1p0_norm_value_smul hα.le Q_dil).trans <|
      congrArg (weinsteinScaleAlpha N p * ·)
        (TauCeti.W1p0.norm_value_dilateUniv (N := N) (weinsteinScaleBeta N p) hβ
          (unitGroundState hp))
  have hg : ‖TauCeti.W1p.gradient (weinsteinProfile hp)‖ =
      weinsteinScaleAlpha N p * ((weinsteinScaleBeta N p) ^ (1 - (N : ℝ) / 2) *
        ‖TauCeti.W1p.gradient (unitGroundState hp : H¹(⊤Ω[N]))‖) :=
    (w1p0_norm_gradient_smul hα.le Q_dil).trans <|
      congrArg (weinsteinScaleAlpha N p * ·)
        (TauCeti.W1p0.norm_gradient_dilateUniv (N := N) (weinsteinScaleBeta N p) hβ
          (unitGroundState hp))
  have hβpow : ((weinsteinScaleBeta N p) ^ (1 - (N : ℝ) / 2)) ^ 2 =
      weinsteinScaleBeta N p ^ 2 * ((weinsteinScaleBeta N p) ^ (-(N : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_two ((weinsteinScaleBeta N p) ^ _), ← Real.rpow_mul hβ.le,
      ← Real.rpow_two ((weinsteinScaleBeta N p) ^ _), ← Real.rpow_mul hβ.le,
      ← Real.rpow_two (weinsteinScaleBeta N p), ← Real.rpow_add hβ]
    congr 1; ring
  rw [hg, hv, mul_pow, mul_pow, mul_pow, mul_pow, hβpow, weinsteinScaleBeta_sq hp,
    norm_gradient_unitGroundState_sq hp]
  field_simp [hδ.ne', h1δ.ne']

/-- Strict positivity of the weak-gradient $L^2(\mathbb{R}^N)$ norm of `weinsteinProfile hp`. -/
theorem norm_gradient_weinsteinProfile_pos {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    0 < ‖TauCeti.W1p.gradient (weinsteinProfile hp)‖ :=
  (norm_gradient_weinsteinProfile hp).symm ▸ norm_value_weinsteinProfile_pos hp

/-- Exact Weinstein potential-mass balance
$\int_{\mathbb{R}^N} |W_{N,p}(x)|^p \, dx = \frac{p}{2} \|W_{N,p}\|_2^2$. -/
theorem integral_abs_value_weinsteinProfile_rpow {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) :
    (∫ x : ℝ^[N], |TauCeti.W1p.value (weinsteinProfile hp) x| ^ p) =
      (p / 2) * ‖TauCeti.W1p.value (weinsteinProfile hp)‖ ^ 2 := by
  have hα := weinsteinScaleAlpha_pos hp; have hβ := weinsteinScaleBeta_pos hp
  have h1δ := one_sub_interpExp_pos hp
  have hαp : weinsteinScaleAlpha N p ^ p =
      weinsteinScaleAlpha N p ^ 2 * (p * (1 - interpExp N p) / 2) :=
    (congrArg (weinsteinScaleAlpha N p ^ ·) (show p = 2 + (p - 2) by ring)).trans
      (by rw [Real.rpow_add hα 2 (p - 2), Real.rpow_two, weinsteinScaleAlpha_rpow_sub_two hp])
  have hβN : ((weinsteinScaleBeta N p) ^ (-(N : ℝ) / 2)) ^ 2 =
      (weinsteinScaleBeta N p) ^ (-(N : ℝ)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hβ.le]; congr 1; ring
  set Q_dil := TauCeti.W1p0.dilateUniv (N := N) (weinsteinScaleBeta N p) hβ (unitGroundState hp)
  have hv : ‖TauCeti.W1p.value (weinsteinProfile hp)‖ ^ 2 =
      weinsteinScaleAlpha N p ^ 2 * ((weinsteinScaleBeta N p) ^ (-(N : ℝ)) *
        ‖TauCeti.W1p.value (unitGroundState hp : H¹(⊤Ω[N]))‖ ^ 2) :=
    (congrArg (· ^ 2) <| (w1p0_norm_value_smul hα.le Q_dil).trans <|
      congrArg (weinsteinScaleAlpha N p * ·)
        (TauCeti.W1p0.norm_value_dilateUniv (N := N) (weinsteinScaleBeta N p) hβ
          (unitGroundState hp))).trans
      (by rw [mul_pow, mul_pow, hβN])
  have hint : (∫ x : ℝ^[N], |TauCeti.W1p.value (weinsteinProfile hp) x| ^ p) =
      weinsteinScaleAlpha N p ^ p * ((weinsteinScaleBeta N p) ^ (-(N : ℝ)) *
        (1 / (1 - interpExp N p) *
          ‖TauCeti.W1p.value (unitGroundState hp : H¹(⊤Ω[N]))‖ ^ 2)) :=
    (w1p0_integral_abs_rpow_smul hα p Q_dil).trans <|
      congrArg (weinsteinScaleAlpha N p ^ p * ·) <|
        (TauCeti.W1p0.integral_abs_rpow_dilateUniv (N := N) (weinsteinScaleBeta N p) hβ p
          (unitGroundState hp)).trans <|
          congrArg ((weinsteinScaleBeta N p) ^ (-(N : ℝ)) * ·)
            (integral_abs_value_unitGroundState_rpow hp)
  rw [hint, hαp, hv]
  field_simp [h1δ.ne']

/-- Weak formulation on $W^{1,2}(\mathbb{R}^N)$ of Weinstein's normalized ground-state equation
$-\Delta v + (\delta^{-1} - 1) v = \frac{2}{p \delta} |v|^{p - 2} v$. -/
def IsWeakWeinsteinSol {N : ℕ} (p : ℝ) (v : H¹(⊤Ω[N])) : Prop :=
  ∀ φ : H¹(⊤Ω[N]),
    Integrable (fun x : ℝ^[N] ↦ |TauCeti.W1p.value v x| ^ (p - 2) *
      TauCeti.W1p.value v x * TauCeti.W1p.value φ x) volume ∧
    (∫ x : ℝ^[N], ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient φ x⟫_ℝ) +
        (1 / interpExp N p - 1) *
          (∫ x : ℝ^[N], TauCeti.W1p.value v x * TauCeti.W1p.value φ x) =
      (2 / (p * interpExp N p)) *
        ∫ x : ℝ^[N], |TauCeti.W1p.value v x| ^ (p - 2) *
          TauCeti.W1p.value v x * TauCeti.W1p.value φ x

/-- Definitional formula for `GagliardoNirenberg.IsWeakWeinsteinSol`. -/
theorem isWeakWeinsteinSol_def {N : ℕ} (p : ℝ) (v : H¹(⊤Ω[N])) :
    IsWeakWeinsteinSol p v = ∀ φ : H¹(⊤Ω[N]),
      Integrable (fun x : ℝ^[N] ↦ |TauCeti.W1p.value v x| ^ (p - 2) *
        TauCeti.W1p.value v x * TauCeti.W1p.value φ x) volume ∧
      (∫ x : ℝ^[N], ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient φ x⟫_ℝ) +
          (1 / interpExp N p - 1) *
            (∫ x : ℝ^[N], TauCeti.W1p.value v x * TauCeti.W1p.value φ x) =
        (2 / (p * interpExp N p)) *
          ∫ x : ℝ^[N], |TauCeti.W1p.value v x| ^ (p - 2) *
            TauCeti.W1p.value v x * TauCeti.W1p.value φ x := by rfl

@[simp, grind =] theorem isWeakWeinsteinSol_iff {N : ℕ} {p : ℝ} {v : H¹(⊤Ω[N])} :
    IsWeakWeinsteinSol p v ↔ ∀ φ : H¹(⊤Ω[N]),
      Integrable (fun x : ℝ^[N] ↦ |TauCeti.W1p.value v x| ^ (p - 2) *
        TauCeti.W1p.value v x * TauCeti.W1p.value φ x) volume ∧
      (∫ x : ℝ^[N], ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient φ x⟫_ℝ) +
          (1 / interpExp N p - 1) *
            (∫ x : ℝ^[N], TauCeti.W1p.value v x * TauCeti.W1p.value φ x) =
        (2 / (p * interpExp N p)) *
          ∫ x : ℝ^[N], |TauCeti.W1p.value v x| ^ (p - 2) *
            TauCeti.W1p.value v x * TauCeti.W1p.value φ x := Iff.rfl

/-- In the energy-subcritical regime, `IsWeakWeinsteinSol p v` is equivalent to the pure weak
Euler--Lagrange integral identity. -/
theorem isWeakWeinsteinSol_iff_forall_integral_eq {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) {v : H¹(⊤Ω[N])} :
    IsWeakWeinsteinSol p v ↔ ∀ φ : H¹(⊤Ω[N]),
      (∫ x : ℝ^[N], ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient φ x⟫_ℝ) +
          (1 / interpExp N p - 1) *
            (∫ x : ℝ^[N], TauCeti.W1p.value v x * TauCeti.W1p.value φ x) =
        (2 / (p * interpExp N p)) *
          ∫ x : ℝ^[N], |TauCeti.W1p.value v x| ^ (p - 2) *
            TauCeti.W1p.value v x * TauCeti.W1p.value φ x :=
  ⟨fun h φ ↦ (h φ).2, fun h φ ↦
    ⟨(PaperLib.Analysis.PDE.hasDerivAt_integral_abs_rpow hp
      (toW1p0Equiv N v) (toW1p0Equiv N φ)).1, h φ⟩⟩

private def weinsteinAmpKappa (N : ℕ) (p : ℝ) : ℝ := (p * interpExp N p / 2) ^ (1 / (p - 2))

private lemma weinsteinAmpKappa_pos {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    0 < weinsteinAmpKappa N p :=
  Real.rpow_pos_of_pos
    (div_pos (mul_pos (by linarith [(TauCeti.isEnergySubcritical_iff.mp hp).2.1])
      (interpExp_pos hp)) zero_lt_two) _

private lemma weinsteinAmpKappa_rpow_sub_two {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) :
    weinsteinAmpKappa N p ^ (p - 2) = p * interpExp N p / 2 := by
  have hp2 : 2 < p := (TauCeti.isEnergySubcritical_iff.mp hp).2.1
  rw [weinsteinAmpKappa,
    ← Real.rpow_mul (div_nonneg (mul_nonneg (by linarith) (interpExp_pos hp).le) zero_le_two),
    one_div_mul_cancel (sub_pos.mpr hp2).ne', Real.rpow_one]

private lemma one_div_interpExp_sub_one_pos {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) : 0 < 1 / interpExp N p - 1 := by
  have hδ := interpExp_pos hp
  rw [show 1 / interpExp N p - 1 = (1 - interpExp N p) / interpExp N p by field_simp [hδ.ne']]
  exact div_pos (one_sub_interpExp_pos hp) hδ

private lemma weinsteinProfile0_eq_kappa_smul_scaleSol {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) :
    weinsteinProfile0 hp =
      weinsteinAmpKappa N p •
        TauCeti.kwongScaleSol p (1 / interpExp N p - 1) (one_div_interpExp_sub_one_pos hp)
          (unitGroundState hp) := by
  have hδ := interpExp_pos hp
  have hlam := one_div_interpExp_sub_one_pos hp
  have ht : 0 < √(1 / interpExp N p - 1) := Real.sqrt_pos.mpr hlam
  have hβ_eq : weinsteinScaleBeta N p = √(1 / interpExp N p - 1) := by
    rw [weinsteinScaleBeta_def]; congr 1; field_simp [hδ.ne']
  have hα_eq : weinsteinScaleAlpha N p =
      weinsteinAmpKappa N p * (1 / interpExp N p - 1) ^ (1 / (p - 2)) := by
    have hp2 : 2 < p := (TauCeti.isEnergySubcritical_iff.mp hp).2.1
    rw [weinsteinAmpKappa,
      ← Real.mul_rpow (div_nonneg (mul_nonneg (by linarith) hδ.le) zero_le_two) hlam.le,
      weinsteinScaleAlpha_def]
    congr 1; field_simp [hδ.ne']
  refine TauCeti.W1p0.ext_value (p := 2) (Lp.ext ?_)
  have h1 := value_weinsteinProfile_ae hp
  have h2 := w1p0_value_smul_ae (weinsteinAmpKappa N p)
    (TauCeti.kwongScaleSol p (1 / interpExp N p - 1) hlam (unitGroundState hp))
  have h3 := TauCeti.kwong_value_scaleSol_ae (p := p) hlam (unitGroundState hp)
  have h4 := ae_comp_smul_pos ht (value_unitGroundState_ae hp)
  have hall : (TauCeti.W1p.value (weinsteinProfile0 hp : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      TauCeti.W1p.value ((weinsteinAmpKappa N p •
        TauCeti.kwongScaleSol p (1 / interpExp N p - 1) hlam
          (unitGroundState hp) : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) := by
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    change TauCeti.W1p.value (weinsteinProfile hp) x = _
    rw [hx1, hx2, hx3, hx4, norm_smul, Real.norm_of_nonneg ht.le, weinsteinRadialFun, hα_eq,
      hβ_eq, mul_assoc]
  exact hall.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))

private lemma isWeakWeinsteinSol_iff_isAutonomousLimitSol {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) (v : H¹(⊤Ω[N])) :
    IsWeakWeinsteinSol p v ↔
      TauCeti.IsAutonomousLimitSol p (1 / interpExp N p - 1)
        ((weinsteinAmpKappa N p)⁻¹ • toW1p0Equiv N v) := by
  have hp0 : p ≠ 0 := by linarith [(TauCeti.isEnergySubcritical_iff.mp hp).2.1]
  have hδ := interpExp_pos hp; have hκ := weinsteinAmpKappa_pos hp
  set κ := weinsteinAmpKappa N p
  set z : H₀¹(⊤Ω[N]) := κ⁻¹ • toW1p0Equiv N v
  have hv_coe : ((κ • z : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) = v :=
    congrArg Subtype.val (smul_inv_smul₀ hκ.ne' (toW1p0Equiv N v))
  rw [isWeakWeinsteinSol_iff_forall_integral_eq hp, TauCeti.isAutonomousLimitSol_iff,
      TauCeti.isWeakSchrodingerSol_iff]
  have hterm : ∀ φ₀ : H₀¹(⊤Ω[N]),
      ((∫ x : ℝ^[N], ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient (φ₀ : H¹(⊤Ω[N])) x⟫_ℝ) +
          (1 / interpExp N p - 1) *
            (∫ x : ℝ^[N], TauCeti.W1p.value v x * TauCeti.W1p.value (φ₀ : H¹(⊤Ω[N])) x) =
        (2 / (p * interpExp N p)) *
          ∫ x : ℝ^[N], |TauCeti.W1p.value v x| ^ (p - 2) *
            TauCeti.W1p.value v x * TauCeti.W1p.value (φ₀ : H¹(⊤Ω[N])) x) ↔
      ⟪TauCeti.W1p.gradient (z : H¹(⊤Ω[N])), TauCeti.W1p.gradient (φ₀ : H¹(⊤Ω[N]))⟫_ℝ +
          (1 / interpExp N p - 1) *
            ⟪TauCeti.W1p.value (z : H¹(⊤Ω[N])), TauCeti.W1p.value (φ₀ : H¹(⊤Ω[N]))⟫_ℝ +
          (∫ x in (⊤Ω[N] : Set ℝ^[N]), (0 : ℝ^[N] → ℝ) x * TauCeti.W1p.value (z : H¹(⊤Ω[N])) x *
            TauCeti.W1p.value (φ₀ : H¹(⊤Ω[N])) x) =
        ∫ x in (⊤Ω[N] : Set ℝ^[N]), |TauCeti.W1p.value (z : H¹(⊤Ω[N])) x| ^ (p - 2) *
          TauCeti.W1p.value (z : H¹(⊤Ω[N])) x * TauCeti.W1p.value (φ₀ : H¹(⊤Ω[N])) x := by
    intro φ₀
    simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, Opens.coe_top, setIntegral_univ]
    have hg : (∫ x : ℝ^[N], ⟪TauCeti.W1p.gradient v x,
          TauCeti.W1p.gradient (φ₀ : H¹(⊤Ω[N])) x⟫_ℝ) =
        κ * ⟪TauCeti.W1p.gradient (z : H¹(⊤Ω[N])), TauCeti.W1p.gradient (φ₀ : H¹(⊤Ω[N]))⟫_ℝ := by
      have h1 := TauCeti.W1p.inner_gradient_eq_setIntegral v (φ₀ : H¹(⊤Ω[N]))
      simp only [Opens.coe_top, setIntegral_univ] at h1
      exact h1.symm.trans <|
        (congrArg (⟪TauCeti.W1p.gradient ·, TauCeti.W1p.gradient (φ₀ : H¹(⊤Ω[N]))⟫_ℝ)
          hv_coe.symm).trans (w1p0_inner_gradient_smul_left κ z (φ₀ : H¹(⊤Ω[N])))
    have hval : (∫ x : ℝ^[N], TauCeti.W1p.value v x * TauCeti.W1p.value (φ₀ : H¹(⊤Ω[N])) x) =
        κ * ⟪TauCeti.W1p.value (z : H¹(⊤Ω[N])), TauCeti.W1p.value (φ₀ : H¹(⊤Ω[N]))⟫_ℝ := by
      have h1 := TauCeti.W1p.inner_value_eq_setIntegral v (φ₀ : H¹(⊤Ω[N]))
      simp only [Opens.coe_top, setIntegral_univ] at h1
      exact h1.symm.trans <|
        (congrArg (⟪TauCeti.W1p.value ·, TauCeti.W1p.value (φ₀ : H¹(⊤Ω[N]))⟫_ℝ)
          hv_coe.symm).trans (w1p0_inner_value_smul_left κ z (φ₀ : H¹(⊤Ω[N])))
    have hrhs : (2 / (p * interpExp N p)) *
          (∫ x : ℝ^[N], |TauCeti.W1p.value v x| ^ (p - 2) *
            TauCeti.W1p.value v x * TauCeti.W1p.value (φ₀ : H¹(⊤Ω[N])) x) =
        κ * ∫ x : ℝ^[N], |TauCeti.W1p.value (z : H¹(⊤Ω[N])) x| ^ (p - 2) *
          TauCeti.W1p.value (z : H¹(⊤Ω[N])) x * TauCeti.W1p.value (φ₀ : H¹(⊤Ω[N])) x := by
      have hv_ae : (TauCeti.W1p.value v : ℝ^[N] → ℝ) =ᵐ[volume]
          fun x ↦ κ * TauCeti.W1p.value (z : H¹(⊤Ω[N])) x :=
        hv_coe ▸ w1p0_value_smul_ae κ z
      have hpow_alg : ∀ {a b a' : ℝ}, a = κ * a' →
          |a| ^ (p - 2) * a * b = (κ ^ (p - 2) * κ) * (|a'| ^ (p - 2) * a' * b) := by
        intro a b a' ha
        rw [ha, abs_mul, abs_of_pos hκ, Real.mul_rpow hκ.le (abs_nonneg _)]; ring
      have hae : (fun x : ℝ^[N] ↦ |TauCeti.W1p.value v x| ^ (p - 2) *
            TauCeti.W1p.value v x * TauCeti.W1p.value (φ₀ : H¹(⊤Ω[N])) x) =ᵐ[volume]
          fun x ↦ (κ ^ (p - 2) * κ) *
            (|TauCeti.W1p.value (z : H¹(⊤Ω[N])) x| ^ (p - 2) *
              TauCeti.W1p.value (z : H¹(⊤Ω[N])) x * TauCeti.W1p.value (φ₀ : H¹(⊤Ω[N])) x) :=
        hv_ae.mono fun _ hx ↦ hpow_alg hx
      have hI := (integral_congr_ae hae).trans (integral_const_mul _ _)
      have hcoef : (2 / (p * interpExp N p)) * (κ ^ (p - 2) * κ) = κ := by
        have hκp : κ ^ (p - 2) = p * interpExp N p / 2 := weinsteinAmpKappa_rpow_sub_two hp
        rw [hκp]; field_simp [hp0, hδ.ne']
      exact (congrArg ((2 / (p * interpExp N p)) * ·) hI).trans
        ((mul_assoc _ _ _).symm.trans (congrArg (· * _) hcoef))
    have hmul : ∀ {A B C A' B' C' : ℝ}, A = κ * A' → B = κ * B' → C = κ * C' →
        (A + (1 / interpExp N p - 1) * B = C ↔ A' + (1 / interpExp N p - 1) * B' = C') := by
      intro A B C A' B' C' hA hB hC
      rw [hA, hB, hC, show κ * A' + (1 / interpExp N p - 1) * (κ * B') =
        κ * (A' + (1 / interpExp N p - 1) * B') by ring]
      exact mul_right_inj' hκ.ne'
    exact hmul hg hval hrhs
  exact ⟨fun hv φ₀ ↦ ⟨by simp, by simpa only [Opens.coe_top, Measure.restrict_univ] using
      (PaperLib.Analysis.PDE.hasDerivAt_integral_abs_rpow hp z φ₀).1,
      (hterm φ₀).mp (hv (φ₀ : H¹(⊤Ω[N])))⟩,
    fun hz φ ↦ (hterm (toW1p0Equiv N φ)).mpr (hz (toW1p0Equiv N φ)).2.2⟩

private lemma eq_subst_pred {α : Type*} {P : α → Prop} {a b : α} (h : a = b) (hb : P b) : P a :=
  h ▸ hb

/-- `weinsteinProfile hp` is a weak solution of Weinstein's normalized ground-state equation. -/
theorem weinsteinProfile_isWeakWeinsteinSol {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) : IsWeakWeinsteinSol p (weinsteinProfile hp) := by
  rw [isWeakWeinsteinSol_iff_isAutonomousLimitSol hp]
  have heq : (weinsteinAmpKappa N p)⁻¹ • toW1p0Equiv N (weinsteinProfile hp) =
      TauCeti.kwongScaleSol p (1 / interpExp N p - 1) (one_div_interpExp_sub_one_pos hp)
        (unitGroundState hp) :=
    (congrArg ((weinsteinAmpKappa N p)⁻¹ • ·) (weinsteinProfile0_eq_kappa_smul_scaleSol hp)).trans
      (inv_smul_smul₀ (weinsteinAmpKappa_pos hp).ne' _)
  exact eq_subst_pred (P := TauCeti.IsAutonomousLimitSol p (1 / interpExp N p - 1)) heq
    ((TauCeti.kwong_scaleSol_isAutonomousLimitSol_iff hp (one_div_interpExp_sub_one_pos hp)
      (unitGroundState hp)).mpr (unitGroundState_isAutonomousLimitSol hp))

/-- Weak Euler--Lagrange identity for `weinsteinProfile hp` against all $\varphi \in
W^{1,2}(\mathbb{R}^N)$. -/
theorem weinsteinProfile_weak_pde {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p)
    (φ : H¹(⊤Ω[N])) :
    (∫ x : ℝ^[N], ⟪TauCeti.W1p.gradient (weinsteinProfile hp) x, TauCeti.W1p.gradient φ x⟫_ℝ) +
      (1 / interpExp N p - 1) *
        (∫ x : ℝ^[N], TauCeti.W1p.value (weinsteinProfile hp) x * TauCeti.W1p.value φ x) =
      (2 / (p * interpExp N p)) *
        ∫ x : ℝ^[N], |TauCeti.W1p.value (weinsteinProfile hp) x| ^ (p - 2) *
          TauCeti.W1p.value (weinsteinProfile hp) x * TauCeti.W1p.value φ x :=
  (weinsteinProfile_isWeakWeinsteinSol hp φ).2

private lemma kwongScaleSol_inv_apply {N : ℕ} {p lam : ℝ} (hlam : 0 < lam) (z : H₀¹(⊤Ω[N])) :
    TauCeti.kwongScaleSol p lam hlam
      (TauCeti.kwongScaleSol p lam⁻¹ (inv_pos.mpr hlam) z) = z := by
  have hcongr : ∀ (μ₁ μ₂ : ℝ) (h₁ : 0 < μ₁) (h₂ : 0 < μ₂), μ₁ = μ₂ →
      ∀ u : H₀¹(⊤Ω[N]), TauCeti.kwongScaleSol p μ₁ h₁ u = TauCeti.kwongScaleSol p μ₂ h₂ u := by
    rintro μ _ h₁ h₂ rfl u; rfl
  exact (hcongr lam (lam⁻¹⁻¹) hlam _ (inv_inv lam).symm _).trans
    (TauCeti.kwong_scaleSol_inv (p := p) (inv_pos.mpr hlam) z)

private lemma exists_translate_scaleSol_unitGroundState {N : ℕ} {p lam : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) (hlam : 0 < lam) {z : H₀¹(⊤Ω[N])}
    (hz_ne : z ≠ 0) (hz_nn : ∀ᵐ x : ℝ^[N], 0 ≤ TauCeti.W1p.value (z : H¹(⊤Ω[N])) x)
    (hz_sol : TauCeti.IsAutonomousLimitSol p lam z) :
    ∃ y₀ : ℝ^[N], z = TauCeti.W1p0.translateUniv ((√lam)⁻¹ • y₀)
      (TauCeti.kwongScaleSol p lam hlam (unitGroundState hp)) :=
  let z₁ : H₀¹(⊤Ω[N]) := TauCeti.kwongScaleSol p lam⁻¹ (inv_pos.mpr hlam) z
  have hz_inv : TauCeti.kwongScaleSol p lam hlam z₁ = z := kwongScaleSol_inv_apply hlam z
  have hz₁_ne : z₁ ≠ 0 :=
    (TauCeti.kwong_scaleSol_ne_zero_iff (p := p) hlam z₁).mp
      (eq_subst_pred (P := (· ≠ 0)) hz_inv hz_ne)
  have hz₁_nn : ∀ᵐ x : ℝ^[N], 0 ≤ TauCeti.W1p.value (z₁ : H¹(⊤Ω[N])) x :=
    (TauCeti.kwong_scaleSol_ae_nonneg_iff (p := p) hlam z₁).mp
      (eq_subst_pred
        (P := fun q : H₀¹(⊤Ω[N]) ↦ ∀ᵐ x : ℝ^[N], 0 ≤ TauCeti.W1p.value (q : H¹(⊤Ω[N])) x)
        hz_inv hz_nn)
  have hz₁_sol : TauCeti.IsAutonomousLimitSol p 1 z₁ :=
    (TauCeti.kwong_scaleSol_isAutonomousLimitSol_iff hp hlam z₁).mp
      (eq_subst_pred (P := TauCeti.IsAutonomousLimitSol p lam) hz_inv hz_sol)
  ((unitGroundState_spec hp).2.2.2.2.2.2.1 z₁ hz₁_ne hz₁_nn hz₁_sol).elim fun y₀ hy₀ ↦
    ⟨y₀, hz_inv.symm.trans ((congrArg (TauCeti.kwongScaleSol p lam hlam) hy₀).trans
      (TauCeti.kwong_scaleSol_translateUniv (p := p) hlam y₀ (unitGroundState hp)))⟩

/-- **Orbital uniqueness**: every nonzero a.e.-nonnegative weak solution $v \in
W^{1,2}(\mathbb{R}^N)$ of Weinstein's equation is a spatial translate of `weinsteinProfile hp`. -/
theorem exists_eq_translate_weinsteinProfile {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) {v : H¹(⊤Ω[N])} (hv_ne : v ≠ 0)
    (hv_nn : ∀ᵐ x : ℝ^[N], 0 ≤ TauCeti.W1p.value v x) (hv_sol : IsWeakWeinsteinSol p v) :
    ∃ y : ℝ^[N], v = translate y (weinsteinProfile hp) := by
  have hlam := one_div_interpExp_sub_one_pos hp; have hκ := weinsteinAmpKappa_pos hp
  let z : H₀¹(⊤Ω[N]) := (weinsteinAmpKappa N p)⁻¹ • toW1p0Equiv N v
  have hz_sol : TauCeti.IsAutonomousLimitSol p (1 / interpExp N p - 1) z :=
    (isWeakWeinsteinSol_iff_isAutonomousLimitSol hp v).mp hv_sol
  have hz_ne : z ≠ 0 :=
    smul_ne_zero (inv_pos.mpr hκ).ne' fun h1 ↦ hv_ne (congrArg Subtype.val h1)
  have hz_nn : ∀ᵐ x : ℝ^[N], 0 ≤ TauCeti.W1p.value (z : H¹(⊤Ω[N])) x := by
    filter_upwards [w1p0_value_smul_ae (weinsteinAmpKappa N p)⁻¹ (toW1p0Equiv N v), hv_nn] with
      x hx1 hx2
    exact hx1.symm ▸ mul_nonneg (inv_nonneg.mpr hκ.le) hx2
  obtain ⟨y₀, hy₀⟩ := exists_translate_scaleSol_unitGroundState hp hlam hz_ne hz_nn hz_sol
  have hv_z : toW1p0Equiv N v = weinsteinAmpKappa N p • z :=
    (smul_inv_smul₀ hκ.ne' (toW1p0Equiv N v)).symm
  have heq0 : toW1p0Equiv N v =
      TauCeti.W1p0.translateUniv ((√(1 / interpExp N p - 1))⁻¹ • y₀) (weinsteinProfile0 hp) :=
    hv_z.trans <| (congrArg (weinsteinAmpKappa N p • ·) hy₀).trans <|
      ((TauCeti.W1p0.translateUniv ((√(1 / interpExp N p - 1))⁻¹ • y₀)).map_smul
        (weinsteinAmpKappa N p)
        (TauCeti.kwongScaleSol p (1 / interpExp N p - 1) hlam (unitGroundState hp))).symm.trans
        (congrArg _ (weinsteinProfile0_eq_kappa_smul_scaleSol hp).symm)
  exact ⟨(√(1 / interpExp N p - 1))⁻¹ • y₀, congrArg Subtype.val heq0⟩

private lemma eq_of_continuous_ae_eq {N : ℕ} {f g : ℝ^[N] → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hae : f =ᵐ[volume] g) (x : ℝ^[N]) : f x = g x := by
  by_contra hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hf hg) x hne
  have h0 : (volume : Measure ℝ^[N]) {z : ℝ^[N] | f z ≠ g z} = 0 := ae_iff.mp hae
  exact (Metric.measure_ball_pos volume x hr).not_ge (h0 ▸ measure_mono hsub)

/-- **Strict radial uniqueness**: `weinsteinProfile hp` is the unique nonzero radial
a.e.-nonnegative weak solution of Weinstein's equation in $W^{1,2}(\mathbb{R}^N)$. -/
theorem eq_weinsteinProfile_of_radial {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) {v : H¹(⊤Ω[N])} (hv_ne : v ≠ 0)
    (hv_rad : v ∈ TauCeti.w1pRadialSubspace ℝ^[N])
    (hv_nn : ∀ᵐ x : ℝ^[N], 0 ≤ TauCeti.W1p.value v x) (hv_sol : IsWeakWeinsteinSol p v) :
    v = weinsteinProfile hp := by
  obtain ⟨y, rfl⟩ := exists_eq_translate_weinsteinProfile hp hv_ne hv_nn hv_sol
  have hv_ae : (TauCeti.W1p.value (translate y (weinsteinProfile hp)) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ weinsteinRadialFun hp ‖x - y‖ :=
    (value_translate_ae y (weinsteinProfile hp)).trans <|
      (measurePreserving_sub_right (volume : Measure ℝ^[N]) y).quasiMeasurePreserving.ae_eq_comp
        (value_weinsteinProfile_ae hp)
  let Qneg : ℝ^[N] ≃ₗᵢ[ℝ] ℝ^[N] := LinearIsometryEquiv.neg ℝ
  have hrad_neg := (TauCeti.mem_w1pRadialSubspace_iff_value_ae.mp hv_rad) Qneg
  have hv_neg_ae : (fun x : ℝ^[N] ↦ TauCeti.W1p.value (translate y (weinsteinProfile hp))
      (Qneg x)) =ᵐ[volume] fun x ↦ weinsteinRadialFun hp ‖Qneg x - y‖ :=
    Qneg.measurePreserving.quasiMeasurePreserving.ae_eq_comp hv_ae
  have hcont_w : Continuous (weinsteinRadialFun hp) := (contDiff_weinsteinRadialFun hp).continuous
  have hpt : weinsteinRadialFun hp ‖y - y‖ = weinsteinRadialFun hp ‖-y - y‖ :=
    eq_of_continuous_ae_eq (f := fun x ↦ weinsteinRadialFun hp ‖x - y‖)
      (g := fun x ↦ weinsteinRadialFun hp ‖Qneg x - y‖)
      (hcont_w.comp (continuous_id.sub continuous_const).norm)
      (hcont_w.comp (Qneg.continuous.sub continuous_const).norm)
      (hv_ae.symm.trans (hrad_neg.trans hv_neg_ae)) y
  rw [sub_self, norm_zero, show -y - y = -((2 : ℝ) • y) by module, norm_neg, norm_smul,
    Real.norm_of_nonneg zero_le_two] at hpt
  have hy0 : 0 = 2 * ‖y‖ :=
    (strictAntiOn_weinsteinRadialFun hp).injOn (le_refl (0 : ℝ))
      (mul_nonneg zero_le_two (norm_nonneg y) : (0 : ℝ) ≤ 2 * ‖y‖) hpt
  rw [norm_eq_zero.mp (by linarith : ‖y‖ = 0), translate_zero]
  rfl

end WeinsteinProfile

/-! ### Sharp Gagliardo--Nirenberg constant, inequality, attainment, and variational infimum -/

section SharpInequality

/-- Optimal constant $C_{\mathrm{GN}}(N, p) =
\bigl(\frac{p}{2 \|W_{N,p}\|_2^{p - 2}}\bigr)^{1 / p}$ in Weinstein's sharp Gagliardo--Nirenberg
inequality on $W^{1,2}(\mathbb{R}^N)$. -/
def sharpConst {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) : ℝ :=
  (p / (2 * ‖TauCeti.W1p.value (weinsteinProfile hp)‖ ^ (p - 2))) ^ (1 / p)

/-- Definitional formula for `GagliardoNirenberg.sharpConst`. -/
theorem sharpConst_def {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    sharpConst hp =
      (p / (2 * ‖TauCeti.W1p.value (weinsteinProfile hp)‖ ^ (p - 2))) ^ (1 / p) := by rfl

/-- Positivity of `GagliardoNirenberg.sharpConst hp`. -/
theorem sharpConst_pos {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    0 < sharpConst hp :=
  Real.rpow_pos_of_pos
    (div_pos (by linarith [(TauCeti.isEnergySubcritical_iff.mp hp).2.1])
      (mul_pos zero_lt_two (Real.rpow_pos_of_pos (norm_value_weinsteinProfile_pos hp) _))) _

/-- Exact $p$-th power formula $\mathrm{sharpConst}\ hp ^ p =
\frac{p}{2 \|W_{N,p}\|_2^{p - 2}}$. -/
theorem sharpConst_rpow_p {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    sharpConst hp ^ p = p / (2 * ‖TauCeti.W1p.value (weinsteinProfile hp)‖ ^ (p - 2)) := by
  have hp0 : p ≠ 0 := by linarith [(TauCeti.isEnergySubcritical_iff.mp hp).2.1]
  rw [sharpConst_def,
    ← Real.rpow_mul (div_nonneg (by linarith [(TauCeti.isEnergySubcritical_iff.mp hp).2.1])
      (mul_nonneg zero_le_two (Real.rpow_nonneg (norm_nonneg _) _))),
    one_div_mul_cancel hp0, Real.rpow_one]

/-- Whole-space Sobolev $L^p$ membership for $u \in W^{1,2}(\mathbb{R}^N)$. -/
theorem memLp_value_of_isEnergySubcritical {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) (u : H¹(⊤Ω[N])) :
    MemLp (TauCeti.W1p.value u) (ENNReal.ofReal p) volume := by
  obtain ⟨hN, hp2, hpstar⟩ := TauCeti.isEnergySubcritical_iff.mp hp
  exact ((TauCeti.kwong_memLp_of_le_sobolevCritical hN hp2.le
    (fun h3 ↦ (hpstar h3).le)).choose_spec.2 (toW1p0Equiv N u)).1

/-- Whole-space $|u|^p$ integrability for $u \in W^{1,2}(\mathbb{R}^N)$. -/
theorem integrable_abs_value_rpow_of_isEnergySubcritical {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) (u : H¹(⊤Ω[N])) :
    Integrable (fun x : ℝ^[N] ↦ |TauCeti.W1p.value u x| ^ p) volume := by
  obtain ⟨hN, hp2, hpstar⟩ := TauCeti.isEnergySubcritical_iff.mp hp
  exact ((TauCeti.kwong_memLp_of_le_sobolevCritical hN hp2.le
    (fun h3 ↦ (hpstar h3).le)).choose_spec.2 (toW1p0Equiv N u)).2.1

/-- Identity `(eLpNorm u (ENNReal.ofReal p) volume).toReal = (∫ x, |u x| ^ p) ^ (1 / p)` for
$u \in W^{1,2}(\mathbb{R}^N)$. -/
theorem eLpNorm_value_toReal_eq {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p)
    (u : H¹(⊤Ω[N])) :
    (eLpNorm (TauCeti.W1p.value u) (ENNReal.ofReal p) volume).toReal =
      (∫ x : ℝ^[N], |TauCeti.W1p.value u x| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith [(TauCeti.isEnergySubcritical_iff.mp hp).2.1]
  have hint := integrable_abs_value_rpow_of_isEnergySubcritical hp u
  have hf_aesm : AEStronglyMeasurable (TauCeti.W1p.value u : ℝ^[N] → ℝ) volume :=
    (Lp.aestronglyMeasurable (TauCeti.W1p.value u)).mono_measure (by simp)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top hf_aesm,
    ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.toReal_rpow,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
      hint.aestronglyMeasurable]
  congr 2; refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le, ← Real.norm_eq_abs, ofReal_norm]

private lemma eq_zero_of_gradient_eq_zero_top {N : ℕ} (hN : 1 ≤ N) {u : H¹(⊤Ω[N])}
    (hg : TauCeti.W1p.gradient u = 0) : u = 0 := by
  obtain ⟨c, hc⟩ := TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    (Omega := ⊤Ω[N]) (by simp [isPreconnected_univ]) hg
  simp only [Opens.coe_top, Measure.restrict_univ] at hc
  have hc0 : c = 0 := by
    by_contra hne
    have hmem := ((Lp.memLp (TauCeti.W1p.value u)).mono_measure (by simp)).ae_eq hc
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have hinf := measure_univ_of_isAddLeftInvariant (volume : Measure ℝ^[N])
    have hlt := hmem.eLpNorm_lt_top
    rw [eLpNorm_const c (by norm_num) (by intro h0; simp [h0] at hinf), hinf,
      ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (eNorm_ne_zero.mpr hne)] at hlt
    exact lt_irrefl ∞ hlt
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  have hc_ae : (TauCeti.W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume.restrict ⊤Ω[N]] 0 := by
    simp only [Opens.coe_top, Measure.restrict_univ]; exact hc.mono fun _ hx ↦ hx.trans hc0
  rw [TauCeti.W1p.value_zero]
  exact hc_ae.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))).symm

private lemma integral_abs_value_rpow_pos {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) {u : H¹(⊤Ω[N])} (hu : u ≠ 0) :
    0 < ∫ x : ℝ^[N], |TauCeti.W1p.value u x| ^ p := by
  have hp_pos : 0 < p := by linarith [(TauCeti.isEnergySubcritical_iff.mp hp).2.1]
  have hint := integrable_abs_value_rpow_of_isEnergySubcritical hp u
  by_contra hle; push Not at hle
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint).mp
    (le_antisymm hle (integral_nonneg fun _ ↦ by positivity))
  refine hu (TauCeti.W1p.ext_value (Lp.ext ?_))
  rw [TauCeti.W1p.value_zero]
  filter_upwards [hae0.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ])),
    Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))] with x hx hz
  rw [hz, Pi.zero_apply]; exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp_pos.ne').mp hx)

private def invWeinsteinRescale {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p)
    (w : H₀¹(⊤Ω[N])) : H₀¹(⊤Ω[N]) :=
  (weinsteinScaleAlpha N p)⁻¹ •
    TauCeti.W1p0.dilateUniv (N := N) (weinsteinScaleBeta N p)⁻¹
      (inv_pos.mpr (weinsteinScaleBeta_pos hp)) w

private def invWeinsteinFactor (N : ℕ) (p : ℝ) : ℝ :=
  (weinsteinScaleAlpha N p)⁻¹ ^ 2 * (weinsteinScaleBeta N p)⁻¹ ^ (-(N : ℝ))

private lemma invWeinsteinRescale_norm_identities {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) (w : H₀¹(⊤Ω[N])) :
    ‖TauCeti.W1p.value (invWeinsteinRescale hp w : H¹(⊤Ω[N]))‖ ^ 2 =
      invWeinsteinFactor N p * ‖TauCeti.W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 ∧
    ‖TauCeti.W1p.gradient (invWeinsteinRescale hp w : H¹(⊤Ω[N]))‖ ^ 2 =
      (interpExp N p / (1 - interpExp N p)) * invWeinsteinFactor N p *
        ‖TauCeti.W1p.gradient (w : H¹(⊤Ω[N]))‖ ^ 2 ∧
    (∫ x : ℝ^[N], |TauCeti.W1p.value (invWeinsteinRescale hp w : H¹(⊤Ω[N])) x| ^ p) =
      (2 / (p * (1 - interpExp N p))) * invWeinsteinFactor N p *
        ∫ x : ℝ^[N], |TauCeti.W1p.value (w : H¹(⊤Ω[N])) x| ^ p := by
  have hα := weinsteinScaleAlpha_pos hp; have hβ := weinsteinScaleBeta_pos hp
  have hαi : 0 < (weinsteinScaleAlpha N p)⁻¹ := inv_pos.mpr hα
  have hβi : 0 < (weinsteinScaleBeta N p)⁻¹ := inv_pos.mpr hβ
  have hβi_N : ((weinsteinScaleBeta N p)⁻¹ ^ (-(N : ℝ) / 2)) ^ 2 =
      (weinsteinScaleBeta N p)⁻¹ ^ (-(N : ℝ)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hβi.le]; congr 1; ring
  have hβi_grad : ((weinsteinScaleBeta N p)⁻¹ ^ (1 - (N : ℝ) / 2)) ^ 2 =
      (interpExp N p / (1 - interpExp N p)) * (weinsteinScaleBeta N p)⁻¹ ^ (-(N : ℝ)) := by
    have hsq : (weinsteinScaleBeta N p)⁻¹ ^ 2 = interpExp N p / (1 - interpExp N p) := by
      rw [inv_pow, weinsteinScaleBeta_sq hp, inv_div]
    rw [← Real.rpow_two ((weinsteinScaleBeta N p)⁻¹ ^ _), ← Real.rpow_mul hβi.le, ← hsq,
      ← Real.rpow_two (weinsteinScaleBeta N p)⁻¹, ← Real.rpow_add hβi]
    congr 1; ring
  have hαip : (weinsteinScaleAlpha N p)⁻¹ ^ p =
      (weinsteinScaleAlpha N p)⁻¹ ^ 2 * (2 / (p * (1 - interpExp N p))) :=
    (congrArg ((weinsteinScaleAlpha N p)⁻¹ ^ ·) (show p = 2 + (p - 2) by ring)).trans
      (by rw [Real.rpow_add hαi 2 (p - 2), Real.rpow_two, Real.inv_rpow hα.le,
        weinsteinScaleAlpha_rpow_sub_two hp, inv_div])
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ‖TauCeti.W1p.value (invWeinsteinRescale hp w : H¹(⊤Ω[N]))‖ =
        (weinsteinScaleAlpha N p)⁻¹ *
          ((weinsteinScaleBeta N p)⁻¹ ^ (-(N : ℝ) / 2) *
            ‖TauCeti.W1p.value (w : H¹(⊤Ω[N]))‖) :=
      (w1p0_norm_value_smul hαi.le
        (TauCeti.W1p0.dilateUniv (N := N) (weinsteinScaleBeta N p)⁻¹ hβi w)).trans <|
        congrArg ((weinsteinScaleAlpha N p)⁻¹ * ·)
          (TauCeti.W1p0.norm_value_dilateUniv (N := N) (weinsteinScaleBeta N p)⁻¹ hβi w)
    exact (congrArg (· ^ 2) h1).trans
      (by rw [mul_pow, mul_pow, hβi_N, invWeinsteinFactor, mul_assoc])
  · have h2 : ‖TauCeti.W1p.gradient (invWeinsteinRescale hp w : H¹(⊤Ω[N]))‖ =
        (weinsteinScaleAlpha N p)⁻¹ *
          ((weinsteinScaleBeta N p)⁻¹ ^ (1 - (N : ℝ) / 2) *
            ‖TauCeti.W1p.gradient (w : H¹(⊤Ω[N]))‖) :=
      (w1p0_norm_gradient_smul hαi.le
        (TauCeti.W1p0.dilateUniv (N := N) (weinsteinScaleBeta N p)⁻¹ hβi w)).trans <|
        congrArg ((weinsteinScaleAlpha N p)⁻¹ * ·)
          (TauCeti.W1p0.norm_gradient_dilateUniv (N := N) (weinsteinScaleBeta N p)⁻¹ hβi w)
    exact (congrArg (· ^ 2) h2).trans <| by
      rw [mul_pow, mul_pow, hβi_grad, invWeinsteinFactor]
      generalize ‖TauCeti.W1p.gradient (w : H¹(⊤Ω[N]))‖ = G
      ring
  · have h3 : (∫ x : ℝ^[N], |TauCeti.W1p.value (invWeinsteinRescale hp w : H¹(⊤Ω[N])) x| ^ p) =
        (weinsteinScaleAlpha N p)⁻¹ ^ p *
          ((weinsteinScaleBeta N p)⁻¹ ^ (-(N : ℝ)) *
            ∫ x : ℝ^[N], |TauCeti.W1p.value (w : H¹(⊤Ω[N])) x| ^ p) :=
      (w1p0_integral_abs_rpow_smul hαi p
        (TauCeti.W1p0.dilateUniv (N := N) (weinsteinScaleBeta N p)⁻¹ hβi w)).trans <|
        congrArg ((weinsteinScaleAlpha N p)⁻¹ ^ p * ·)
          (TauCeti.W1p0.integral_abs_rpow_dilateUniv (N := N) (weinsteinScaleBeta N p)⁻¹ hβi p w)
    exact h3.trans <| by
      rw [hαip, invWeinsteinFactor]
      generalize (∫ x : ℝ^[N], |TauCeti.W1p.value (w : H¹(⊤Ω[N])) x| ^ p) = I
      ring

private lemma isMassNehariMember_top_zero_of_eq {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) {z : H₀¹(⊤Ω[N])} (hz_ne : z ≠ 0)
    (heq : ‖TauCeti.W1p.gradient (z : H¹(⊤Ω[N]))‖ ^ 2 +
        ‖TauCeti.W1p.value (z : H¹(⊤Ω[N]))‖ ^ 2 =
      ∫ x : ℝ^[N], |TauCeti.W1p.value (z : H¹(⊤Ω[N])) x| ^ p) :
    TauCeti.IsMassNehariMember ⊤Ω[N] p 1 0 z :=
  TauCeti.isMassNehariMember_iff.mpr ⟨hz_ne, by simp,
    by simpa only [Opens.coe_top, Measure.restrict_univ] using
      integrable_abs_value_rpow_of_isEnergySubcritical hp (z : H¹(⊤Ω[N])),
    by simp only [one_mul, Pi.zero_apply, zero_mul, integral_zero, add_zero,
         Opens.coe_top, setIntegral_univ]; exact heq⟩

private lemma autonomousAction_top_one_eq_of_parts {N : ℕ} {p gSq vSq I target : ℝ}
    {z : H₀¹(⊤Ω[N])}
    (hg : ‖TauCeti.W1p.gradient (z : H¹(⊤Ω[N]))‖ ^ 2 = gSq)
    (hv : ‖TauCeti.W1p.value (z : H¹(⊤Ω[N]))‖ ^ 2 = vSq)
    (hI : (∫ x : ℝ^[N], |TauCeti.W1p.value (z : H¹(⊤Ω[N])) x| ^ p) = I)
    (halg : ((1 / 2 : ℝ) * gSq - (1 / p) * I) + (1 / 2 : ℝ) * vSq = target) :
    TauCeti.autonomousAction ⊤Ω[N] p 1 z = target := by
  rw [TauCeti.autonomousAction_def, TauCeti.autonomousEnergy_def]
  simp only [Opens.coe_top, setIntegral_univ]
  exact (congrArg₂ (· + ·)
    (congrArg₂ (· - ·) (congrArg ((1 / 2 : ℝ) * ·) hg) (congrArg ((1 / p) * ·) hI))
    (congrArg ((1 / 2 : ℝ) * ·) hv)).trans halg

private lemma norm_value_weinsteinProfile_le_of_normalized {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) {w : H₀¹(⊤Ω[N])} (hw_ne : w ≠ 0)
    (hw_grad : ‖TauCeti.W1p.gradient (w : H¹(⊤Ω[N]))‖ = ‖TauCeti.W1p.value (w : H¹(⊤Ω[N]))‖)
    (hw_int : (∫ x : ℝ^[N], |TauCeti.W1p.value (w : H¹(⊤Ω[N])) x| ^ p) =
      (p / 2) * ‖TauCeti.W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2) :
    ‖TauCeti.W1p.value (weinsteinProfile hp)‖ ≤ ‖TauCeti.W1p.value (w : H¹(⊤Ω[N]))‖ := by
  have hp2 : 2 < p := (TauCeti.isEnergySubcritical_iff.mp hp).2.1
  have hp0 : p ≠ 0 := by linarith
  have h1δ := one_sub_interpExp_pos hp
  have hα := weinsteinScaleAlpha_pos hp; have hβ := weinsteinScaleBeta_pos hp
  have hK_pos : 0 < invWeinsteinFactor N p :=
    mul_pos (sq_pos_of_pos (inv_pos.mpr hα)) (Real.rpow_pos_of_pos (inv_pos.mpr hβ) _)
  obtain ⟨hz_val, hz_grad0, hz_int0⟩ := invWeinsteinRescale_norm_identities hp w
  have hz_grad : ‖TauCeti.W1p.gradient (invWeinsteinRescale hp w : H¹(⊤Ω[N]))‖ ^ 2 =
      (interpExp N p / (1 - interpExp N p)) * invWeinsteinFactor N p *
        ‖TauCeti.W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 :=
    hz_grad0.trans (congrArg (_ * ·) (congrArg (· ^ 2) hw_grad))
  have hz_int :
      (∫ x : ℝ^[N], |TauCeti.W1p.value (invWeinsteinRescale hp w : H¹(⊤Ω[N])) x| ^ p) =
      (1 / (1 - interpExp N p)) * invWeinsteinFactor N p *
        ‖TauCeti.W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 :=
    (hz_int0.trans (congrArg (_ * ·) hw_int)).trans <| by
      generalize invWeinsteinFactor N p = K, ‖TauCeti.W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 = M2
      field_simp [hp0, h1δ.ne']
  have hz_ne : invWeinsteinRescale hp w ≠ 0 :=
    smul_ne_zero (inv_pos.mpr hα).ne' fun h0 ↦ hw_ne <|
      (TauCeti.W1p0.dilateUniv (N := N) (weinsteinScaleBeta N p)⁻¹
        (inv_pos.mpr hβ)).injective (h0.trans (map_zero _).symm)
  have halg_neh : ∀ K M2 : ℝ,
      (interpExp N p / (1 - interpExp N p)) * K * M2 + K * M2 =
        (1 / (1 - interpExp N p)) * K * M2 := fun K M2 ↦ by field_simp [h1δ.ne']; ring
  have hz_neh := isMassNehariMember_top_zero_of_eq hp hz_ne
    ((congrArg₂ (· + ·) hz_grad hz_val).trans ((halg_neh _ _).trans hz_int.symm))
  have halg_act : ∀ K M2 : ℝ,
      ((1 / 2 : ℝ) * ((interpExp N p / (1 - interpExp N p)) * K * M2) -
          (1 / p) * ((1 / (1 - interpExp N p)) * K * M2)) + (1 / 2 : ℝ) * (K * M2) =
        ((p - 2) / (2 * p * (1 - interpExp N p))) * K * M2 := fun K M2 ↦ by
    field_simp [hp0, h1δ.ne']; ring
  have hz_act := autonomousAction_top_one_eq_of_parts hz_grad hz_val hz_int (halg_act _ _)
  have hdil_inv : ∀ u : H₀¹(⊤Ω[N]),
      TauCeti.W1p0.dilateUniv (N := N) (weinsteinScaleBeta N p)⁻¹ (inv_pos.mpr hβ)
        (TauCeti.W1p0.dilateUniv (N := N) (weinsteinScaleBeta N p) hβ u) = u := fun u ↦
    (congrArg (fun e : H₀¹(⊤Ω[N]) ≃L[ℝ] H₀¹(⊤Ω[N]) ↦
      e (TauCeti.W1p0.dilateUniv (N := N) (weinsteinScaleBeta N p) hβ u))
      (TauCeti.W1p0.dilateUniv_symm (N := N) (weinsteinScaleBeta N p) hβ).symm).trans
      ((TauCeti.W1p0.dilateUniv (N := N) (weinsteinScaleBeta N p) hβ).symm_apply_apply u)
  have hQ_eq : invWeinsteinRescale hp (weinsteinProfile0 hp) = unitGroundState hp :=
    (congrArg ((weinsteinScaleAlpha N p)⁻¹ • ·)
      ((TauCeti.W1p0.dilateUniv (N := N) (weinsteinScaleBeta N p)⁻¹ (inv_pos.mpr hβ)).map_smul
        (weinsteinScaleAlpha N p) _)).trans
      ((inv_smul_smul₀ hα.ne' _).trans (hdil_inv (unitGroundState hp)))
  have hQ_val : ‖TauCeti.W1p.value (unitGroundState hp : H¹(⊤Ω[N]))‖ ^ 2 =
      invWeinsteinFactor N p * ‖TauCeti.W1p.value (weinsteinProfile hp)‖ ^ 2 :=
    (congrArg (fun q : H₀¹(⊤Ω[N]) ↦ ‖TauCeti.W1p.value (q : H¹(⊤Ω[N]))‖ ^ 2) hQ_eq.symm).trans
      (invWeinsteinRescale_norm_identities hp (weinsteinProfile0 hp)).1
  have hQ_act : TauCeti.autonomousAction ⊤Ω[N] p 1 (unitGroundState hp) =
      ((p - 2) / (2 * p * (1 - interpExp N p))) * invWeinsteinFactor N p *
        ‖TauCeti.W1p.value (weinsteinProfile hp)‖ ^ 2 :=
    (autonomousAction_unitGroundState hp).trans
      ((congrArg (_ * ·) hQ_val).trans (mul_assoc _ _ _).symm)
  have hmin := hQ_act.symm.trans_le
    (((unitGroundState_spec hp).2.2.2.2.2.2.2 _ hz_neh).1.trans_eq hz_act)
  have hcoef : 0 < ((p - 2) / (2 * p * (1 - interpExp N p))) * invWeinsteinFactor N p :=
    mul_pos (div_pos (sub_pos.mpr hp2) (mul_pos (by linarith) h1δ)) hK_pos
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_mul_le_mul_left hmin hcoef)

private lemma integral_abs_rpow_fiberDilateUniv {N : ℕ} {p t : ℝ} (hp0 : p ≠ 0) (ht : 0 < t)
    (u : H₀¹(⊤Ω[N])) :
    (∫ x : ℝ^[N], |TauCeti.W1p.value (TauCeti.W1p0.fiberDilateUniv t ht u : H¹(⊤Ω[N])) x| ^ p) =
      t ^ (p * interpExp N p) * ∫ x : ℝ^[N], |TauCeti.W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by
  have h1 := (w1p0_integral_abs_rpow_smul (Real.rpow_pos_of_pos ht ((N : ℝ) / 2)) p
    (TauCeti.W1p0.dilateUniv (N := N) t ht u)).trans
    (congrArg ((t ^ ((N : ℝ) / 2)) ^ p * ·)
      (TauCeti.W1p0.integral_abs_rpow_dilateUniv (N := N) t ht p u))
  rw [TauCeti.W1p0.fiberDilateUniv_def, h1, ← mul_assoc, ← Real.rpow_mul ht.le,
    ← Real.rpow_add ht]
  congr 2; rw [interpExp_def]; field_simp [hp0]; ring

private lemma gn_scaling_algebra {p δ W C M G I : ℝ} (hp2 : 2 < p) (hW : 0 < W)
    (hM : 0 < M) (hG : 0 < G) (hI : 0 < I)
    (hC : C = p / (2 * W ^ (p - 2))) :
    ∃ a : ℝ, 0 < a ∧
      a ^ p * ((M / G) ^ (p * δ) * I) = (p / 2) * (a * M) ^ 2 ∧
      (W ≤ a * M → I ≤ C * G ^ (p * δ) * M ^ (p * (1 - δ))) := by
  have hp_pos : 0 < p := by linarith
  have ht : 0 < M / G := div_pos hM hG
  set I₁ : ℝ := (M / G) ^ (p * δ) * I
  have hI₁ : 0 < I₁ := mul_pos (Real.rpow_pos_of_pos ht _) hI
  set a : ℝ := (p * M ^ 2 / (2 * I₁)) ^ (1 / (p - 2))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos
    (div_pos (mul_pos hp_pos (sq_pos_of_pos hM)) (mul_pos zero_lt_two hI₁)) _
  have ha_rpow : a ^ (p - 2) = p * M ^ 2 / (2 * I₁) := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (sub_pos.mpr hp2).ne', Real.rpow_one]
  refine ⟨a, ha_pos, ?_, fun hW_le ↦ ?_⟩
  · have hap : a ^ p = a ^ 2 * (p * M ^ 2 / (2 * I₁)) :=
      (congrArg (a ^ ·) (show p = 2 + (p - 2) by ring)).trans
        (by rw [Real.rpow_add ha_pos 2 (p - 2), Real.rpow_two, ha_rpow])
    rw [hap]; field_simp [hI₁.ne']
  · have hle := Real.rpow_le_rpow hW.le hW_le (sub_pos.mpr hp2).le
    have hM_alg : M ^ 2 * M ^ (p - 2) / M ^ (p * δ) = M ^ (p * (1 - δ)) := by
      rw [← Real.rpow_two M, ← Real.rpow_add hM, ← Real.rpow_sub hM]; congr 1; ring
    have hG_p : 0 < G ^ (p * δ) := Real.rpow_pos_of_pos hG _
    have hM_p : 0 < M ^ (p * δ) := Real.rpow_pos_of_pos hM _
    have hW_p : 0 < W ^ (p - 2) := Real.rpow_pos_of_pos hW _
    have hrpow : W ^ (p - 2) ≤ p * G ^ (p * δ) * M ^ (p * (1 - δ)) / (2 * I) := by
      refine hle.trans_eq ?_
      rw [Real.mul_rpow ha_pos.le hM.le, ha_rpow]
      dsimp only [I₁]; rw [Real.div_rpow hM.le hG.le]
      calc p * M ^ 2 / (2 * (M ^ (p * δ) / G ^ (p * δ) * I)) * M ^ (p - 2)
          = p * G ^ (p * δ) * (M ^ 2 * M ^ (p - 2) / M ^ (p * δ)) / (2 * I) := by
              field_simp [hG_p.ne', hM_p.ne', hI.ne']
        _ = p * G ^ (p * δ) * M ^ (p * (1 - δ)) / (2 * I) := by rw [hM_alg]
    have hmul := (le_div_iff₀ (mul_pos zero_lt_two hI)).mp hrpow
    calc I ≤ p * G ^ (p * δ) * M ^ (p * (1 - δ)) / (2 * W ^ (p - 2)) :=
            (le_div_iff₀ (mul_pos zero_lt_two hW_p)).mpr (by linarith)
      _ = C * G ^ (p * δ) * M ^ (p * (1 - δ)) := by rw [hC]; field_simp [hW_p.ne']

/-- **Weinstein's sharp Gagliardo--Nirenberg inequality** (integral form) on
$W^{1,2}(\mathbb{R}^N)$. -/
theorem integral_abs_value_rpow_le_sharpConst {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) (u : H¹(⊤Ω[N])) :
    (∫ x : ℝ^[N], |TauCeti.W1p.value u x| ^ p) ≤
      sharpConst hp ^ p * ‖TauCeti.W1p.gradient u‖ ^ (p * interpExp N p) *
        ‖TauCeti.W1p.value u‖ ^ (p * (1 - interpExp N p)) := by
  obtain ⟨hN, hp2, -⟩ := TauCeti.isEnergySubcritical_iff.mp hp
  have hp_pos : 0 < p := by linarith
  by_cases hu0 : u = 0
  · subst hu0
    have hz := Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
    simp only [Opens.coe_top, Measure.restrict_univ] at hz
    have hae0 : (fun x : ℝ^[N] ↦ |TauCeti.W1p.value (0 : H¹(⊤Ω[N])) x| ^ p) =ᵐ[volume] 0 :=
      hz.mono fun x hx ↦ by
        rw [TauCeti.W1p.value_zero]; change |((0 : Lp ℝ 2 _) : ℝ^[N] → ℝ) x| ^ p = 0
        rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hp_pos.ne']
    rw [integral_congr_ae hae0, Pi.zero_def, integral_zero]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (sharpConst_pos hp).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (norm_nonneg _) _)
  have hM : 0 < ‖TauCeti.W1p.value u‖ := norm_pos_iff.mpr fun h0 ↦
    hu0 (TauCeti.W1p.ext_value (by rwa [TauCeti.W1p.value_zero]))
  have hG : 0 < ‖TauCeti.W1p.gradient u‖ := norm_pos_iff.mpr fun h0 ↦
    hu0 (eq_zero_of_gradient_eq_zero_top hN h0)
  have hI : 0 < ∫ x : ℝ^[N], |TauCeti.W1p.value u x| ^ p := integral_abs_value_rpow_pos hp hu0
  have ht : 0 < ‖TauCeti.W1p.value u‖ / ‖TauCeti.W1p.gradient u‖ := div_pos hM hG
  obtain ⟨a, ha_pos, halg_int, halg_end⟩ :=
    gn_scaling_algebra (δ := interpExp N p) hp2 (norm_value_weinsteinProfile_pos hp)
      hM hG hI (sharpConst_rpow_p hp)
  obtain ⟨u₁, hu₁_def⟩ : ∃ u₁ : H₀¹(⊤Ω[N]),
      u₁ = TauCeti.W1p0.fiberDilateUniv _ ht (toW1p0Equiv N u) := ⟨_, rfl⟩
  have hu₁_val : ‖TauCeti.W1p.value (u₁ : H¹(⊤Ω[N]))‖ = ‖TauCeti.W1p.value u‖ :=
    hu₁_def ▸ TauCeti.W1p0.norm_value_fiberDilateUniv _ ht (toW1p0Equiv N u)
  have hu₁_grad : ‖TauCeti.W1p.gradient (u₁ : H¹(⊤Ω[N]))‖ = ‖TauCeti.W1p.value u‖ :=
    (hu₁_def ▸ TauCeti.W1p0.norm_gradient_fiberDilateUniv _ ht (toW1p0Equiv N u)).trans
      (div_mul_cancel₀ _ hG.ne')
  have hu₁_int : (∫ x : ℝ^[N], |TauCeti.W1p.value (u₁ : H¹(⊤Ω[N])) x| ^ p) =
      (‖TauCeti.W1p.value u‖ / ‖TauCeti.W1p.gradient u‖) ^ (p * interpExp N p) *
        ∫ x : ℝ^[N], |TauCeti.W1p.value u x| ^ p :=
    hu₁_def ▸ integral_abs_rpow_fiberDilateUniv hp_pos.ne' ht (toW1p0Equiv N u)
  obtain ⟨w, hw_def⟩ : ∃ w : H₀¹(⊤Ω[N]), w = a • u₁ := ⟨_, rfl⟩
  have hw_ne : w ≠ 0 := by
    rw [hw_def]; exact smul_ne_zero ha_pos.ne' fun h0 ↦ by
      have hpos : 0 < ‖TauCeti.W1p.value (u₁ : H¹(⊤Ω[N]))‖ := hu₁_val.symm ▸ hM
      rw [h0, Submodule.coe_zero, TauCeti.W1p.value_zero, norm_zero] at hpos; exact lt_irrefl 0 hpos
  have hw_val : ‖TauCeti.W1p.value (w : H¹(⊤Ω[N]))‖ = a * ‖TauCeti.W1p.value u‖ :=
    (hw_def ▸ w1p0_norm_value_smul ha_pos.le u₁).trans (congrArg (a * ·) hu₁_val)
  have hw_grad : ‖TauCeti.W1p.gradient (w : H¹(⊤Ω[N]))‖ =
      ‖TauCeti.W1p.value (w : H¹(⊤Ω[N]))‖ :=
    ((hw_def ▸ w1p0_norm_gradient_smul ha_pos.le u₁).trans
      (congrArg (a * ·) hu₁_grad)).trans hw_val.symm
  have hw_int : (∫ x : ℝ^[N], |TauCeti.W1p.value (w : H¹(⊤Ω[N])) x| ^ p) =
      (p / 2) * ‖TauCeti.W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 :=
    ((hw_def ▸ w1p0_integral_abs_rpow_smul ha_pos p u₁).trans
      (congrArg (a ^ p * ·) hu₁_int)).trans
      (halg_int.trans (congrArg ((p / 2) * ·) (congrArg (· ^ 2) hw_val.symm)))
  exact halg_end ((norm_value_weinsteinProfile_le_of_normalized hp hw_ne hw_grad hw_int).trans_eq
    hw_val)

private lemma rpow_one_div_rhs {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p)
    (g v : ℝ) (hg : 0 ≤ g) (hv : 0 ≤ v) :
    (sharpConst hp ^ p * g ^ (p * interpExp N p) * v ^ (p * (1 - interpExp N p))) ^ (1 / p) =
      sharpConst hp * g ^ interpExp N p * v ^ (1 - interpExp N p) := by
  have hp_pos : 0 < p := by linarith [(TauCeti.isEnergySubcritical_iff.mp hp).2.1]
  rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (sharpConst_pos hp).le _)
      (Real.rpow_nonneg hg _)) (Real.rpow_nonneg hv _),
    Real.mul_rpow (Real.rpow_nonneg (sharpConst_pos hp).le _) (Real.rpow_nonneg hg _),
    ← Real.rpow_mul (sharpConst_pos hp).le, ← Real.rpow_mul hg, ← Real.rpow_mul hv,
    mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    show p * interpExp N p * (1 / p) = interpExp N p by field_simp [hp_pos.ne'],
    show p * (1 - interpExp N p) * (1 / p) = 1 - interpExp N p by field_simp [hp_pos.ne']]

/-- **Weinstein's sharp Gagliardo--Nirenberg inequality** ($L^p$-integral root form) on
$W^{1,2}(\mathbb{R}^N)$. -/
theorem rpow_integral_abs_value_le_sharpConst {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) (u : H¹(⊤Ω[N])) :
    (∫ x : ℝ^[N], |TauCeti.W1p.value u x| ^ p) ^ (1 / p) ≤
      sharpConst hp * ‖TauCeti.W1p.gradient u‖ ^ interpExp N p *
        ‖TauCeti.W1p.value u‖ ^ (1 - interpExp N p) := by
  have hp_pos : 0 < p := by linarith [(TauCeti.isEnergySubcritical_iff.mp hp).2.1]
  exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
    (integral_abs_value_rpow_le_sharpConst hp u) (one_div_nonneg.mpr hp_pos.le)).trans_eq
    (rpow_one_div_rhs hp _ _ (norm_nonneg _) (norm_nonneg _))

/-- **Weinstein's sharp Gagliardo--Nirenberg inequality** (`eLpNorm` form) on
$W^{1,2}(\mathbb{R}^N)$. -/
theorem eLpNorm_toReal_le_sharpConst {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) (u : H¹(⊤Ω[N])) :
    (eLpNorm (TauCeti.W1p.value u) (ENNReal.ofReal p) volume).toReal ≤
      sharpConst hp * ‖TauCeti.W1p.gradient u‖ ^ interpExp N p *
        ‖TauCeti.W1p.value u‖ ^ (1 - interpExp N p) :=
  (eLpNorm_value_toReal_eq hp u).trans_le (rpow_integral_abs_value_le_sharpConst hp u)

/-- Exact equality attainment in `integral_abs_value_rpow_le_sharpConst` at
`weinsteinProfile hp`. -/
theorem integral_abs_value_weinsteinProfile_eq_sharpConst {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) :
    (∫ x : ℝ^[N], |TauCeti.W1p.value (weinsteinProfile hp) x| ^ p) =
      sharpConst hp ^ p *
        ‖TauCeti.W1p.gradient (weinsteinProfile hp)‖ ^ (p * interpExp N p) *
        ‖TauCeti.W1p.value (weinsteinProfile hp)‖ ^ (p * (1 - interpExp N p)) := by
  have hW := norm_value_weinsteinProfile_pos hp
  have hW_p2 : 0 < ‖TauCeti.W1p.value (weinsteinProfile hp)‖ ^ (p - 2) :=
    Real.rpow_pos_of_pos hW _
  rw [integral_abs_value_weinsteinProfile_rpow hp, norm_gradient_weinsteinProfile hp,
    sharpConst_rpow_p hp, mul_assoc, ← Real.rpow_add hW,
    show p * interpExp N p + p * (1 - interpExp N p) = 2 + (p - 2) by ring,
    Real.rpow_add hW 2 (p - 2), Real.rpow_two]
  field_simp [hW_p2.ne']

/-- Exact equality attainment in `rpow_integral_abs_value_le_sharpConst` at
`weinsteinProfile hp`. -/
theorem rpow_integral_abs_value_weinsteinProfile_eq_sharpConst {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) :
    (∫ x : ℝ^[N], |TauCeti.W1p.value (weinsteinProfile hp) x| ^ p) ^ (1 / p) =
      sharpConst hp *
        ‖TauCeti.W1p.gradient (weinsteinProfile hp)‖ ^ interpExp N p *
        ‖TauCeti.W1p.value (weinsteinProfile hp)‖ ^ (1 - interpExp N p) := by
  rw [integral_abs_value_weinsteinProfile_eq_sharpConst hp,
    rpow_one_div_rhs hp _ _ (norm_nonneg _) (norm_nonneg _)]

/-- Exact equality attainment in `eLpNorm_toReal_le_sharpConst` at `weinsteinProfile hp`. -/
theorem eLpNorm_weinsteinProfile_toReal_eq_sharpConst {N : ℕ} {p : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p) :
    (eLpNorm (TauCeti.W1p.value (weinsteinProfile hp)) (ENNReal.ofReal p) volume).toReal =
      sharpConst hp *
        ‖TauCeti.W1p.gradient (weinsteinProfile hp)‖ ^ interpExp N p *
        ‖TauCeti.W1p.value (weinsteinProfile hp)‖ ^ (1 - interpExp N p) := by
  rw [eLpNorm_value_toReal_eq hp, rpow_integral_abs_value_weinsteinProfile_eq_sharpConst hp]

/-- `(sharpConst hp)⁻¹` is the least element of the Weinstein quotient over all nonzero
$u \in W^{1,2}(\mathbb{R}^N)$ (certifying both `Set.Nonempty` and `BddBelow`, with attainment at
`weinsteinProfile hp`). -/
theorem isLeast_weinsteinQuotient_image {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    IsLeast ((fun u : H¹(⊤Ω[N]) ↦
        ‖TauCeti.W1p.gradient u‖ ^ interpExp N p *
          ‖TauCeti.W1p.value u‖ ^ (1 - interpExp N p) /
          (∫ x : ℝ^[N], |TauCeti.W1p.value u x| ^ p) ^ (1 / p)) ''
      {u : H¹(⊤Ω[N]) | u ≠ 0}) (sharpConst hp)⁻¹ := by
  have hC := sharpConst_pos hp
  refine ⟨⟨weinsteinProfile hp, weinsteinProfile_ne_zero hp, ?_⟩, ?_⟩
  · have hI_pos : 0 < (∫ x : ℝ^[N], |TauCeti.W1p.value (weinsteinProfile hp) x| ^ p) ^ (1 / p) :=
      Real.rpow_pos_of_pos (integral_abs_value_rpow_pos hp (weinsteinProfile_ne_zero hp)) _
    rw [div_eq_iff hI_pos.ne', rpow_integral_abs_value_weinsteinProfile_eq_sharpConst hp]
    field_simp [hC.ne']
  · rintro _ ⟨u, hu_ne, rfl⟩
    have hI_pos : 0 < (∫ x : ℝ^[N], |TauCeti.W1p.value u x| ^ p) ^ (1 / p) :=
      Real.rpow_pos_of_pos (integral_abs_value_rpow_pos hp hu_ne) _
    have hle := rpow_integral_abs_value_le_sharpConst hp u
    rw [inv_eq_one_div, div_le_div_iff₀ hC hI_pos]; linarith

/-- Variational infimum characterization of `(sharpConst hp)⁻¹` over all nonzero
$u \in W^{1,2}(\mathbb{R}^N)$. -/
theorem inv_sharpConst_eq_sInf {N : ℕ} {p : ℝ} (hp : TauCeti.IsEnergySubcritical N p) :
    (sharpConst hp)⁻¹ = sInf ((fun u : H¹(⊤Ω[N]) ↦
        ‖TauCeti.W1p.gradient u‖ ^ interpExp N p *
          ‖TauCeti.W1p.value u‖ ^ (1 - interpExp N p) /
          (∫ x : ℝ^[N], |TauCeti.W1p.value u x| ^ p) ^ (1 / p)) ''
      {u : H¹(⊤Ω[N]) | u ≠ 0}) :=
  (isLeast_weinsteinQuotient_image hp).csInf_eq.symm

end SharpInequality

end GagliardoNirenberg
