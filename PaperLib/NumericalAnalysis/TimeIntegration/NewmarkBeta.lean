/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Newmark-Beta Time-Integration Schemes, Algebraic Equivalence, and Energy Balance

Reusable module-space and inner-product-space infrastructure for the two-parameter Newmark-$\beta$
time-stepping family advancing displacement $x_0$, velocity $v_0$, and acceleration $a_0$ across
step size $\Delta t$ via
$$v_1 = v_0 + \Delta t\bigl((1 - \gamma) a_0 + \gamma a_1\bigr), \qquad
  x_1 = x_0 + \Delta t\, v_0 + \Delta t^2\bigl((\tfrac{1}{2} - \beta) a_0 + \beta a_1\bigr).$$

## Main definitions

* `NumericalAnalysis.newmarkDeltaT`, `NumericalAnalysis.newmarkDeltaTT`: first- and second-order
  Newmark displacement transfer factors $\gamma / (\beta \Delta t)$ and $1 / (\beta \Delta t^2)$.
* `NumericalAnalysis.newmarkVelocityStep`, `NumericalAnalysis.newmarkDisplacementStep`: kinematic
  Newmark velocity and displacement step formulas over a real vector space.
* `NumericalAnalysis.newmarkAccelUpdate`, `NumericalAnalysis.newmarkVelocityUpdate`:
  displacement-form Newmark acceleration and velocity update formulas.
* `NumericalAnalysis.newmarkMechanicalEnergy`, `NumericalAnalysis.newmarkModifiedEnergy`:
  discrete mechanical energy and modified algorithmic Newmark energy for bilinear forms $M, K$.
* `NumericalAnalysis.innerOperatorForm`: bilinear form $(u, w) \mapsto \langle A u, w \rangle$
  induced by a linear operator $A$ on a real inner product space.

## Main results

* `NumericalAnalysis.newmark_displacementStep_iff_accelUpdate`,
  `NumericalAnalysis.newmark_velocityStep_accelUpdate`,
  `NumericalAnalysis.newmark_step_iff_updates`,
  `NumericalAnalysis.newmark_averageAccel_relations`: exact equivalence between the kinematic
  Newmark step equations and displacement-form updates for $\beta \ne 0$, $\Delta t \ne 0$, and
  trapezoidal divided-difference identities at $(\gamma, \beta) = (1/2, 1/4)$.
* `NumericalAnalysis.newmark_mechanicalEnergy_diff_identity`,
  `NumericalAnalysis.newmark_energy_diff_identity`,
  `NumericalAnalysis.newmark_mechanicalEnergy_diff_of_beta_eq`,
  `NumericalAnalysis.newmark_averageAccel_energy_eq`,
  `NumericalAnalysis.newmark_modifiedEnergy_le`,
  `NumericalAnalysis.newmark_mechanicalEnergy_le_of_beta_eq`,
  `NumericalAnalysis.newmark_mechanicalEnergy_le_initial_modifiedEnergy`,
  `NumericalAnalysis.newmark_averageAccel_trajectory_energy_eq`,
  `NumericalAnalysis.newmark_modifiedEnergy_trajectory_le`,
  `NumericalAnalysis.newmark_hilbert_averageAccel_energy_eq`,
  `NumericalAnalysis.newmark_hilbert_modifiedEnergy_le`: exact one-step and multi-step mechanical
  and modified energy balance identities, exact conservation at $(\gamma, \beta) = (1/2, 1/4)$,
  unconditional dissipation for $\gamma \ge 1/2$ and $\beta \ge \gamma / 2$, and Hilbert-space
  operator realizations.
* `NumericalAnalysis.newmark_harmonicOscillator_energy_eq`,
  `NumericalAnalysis.exists_newmark_harmonicOscillator_witness`,
  `NumericalAnalysis.exists_newmark_nonConservation_counterexample`,
  `NumericalAnalysis.exists_newmark_mechanicalEnergy_growth_witness`,
  `NumericalAnalysis.exists_newmark_strictDissipation_witness`: concrete scalar harmonic-oscillator
  conservation, non-conservation, mechanical-energy growth, and strict-dissipation witnesses.

## References

* N. M. Newmark, *A method of computation for structural dynamics*, J. Eng. Mech. Div. **85**(3)
  (1959), 67–94.
* W. L. Wood, M. Bossak, and O. C. Zienkiewicz, *An alpha modification of Newmark's method*,
  Internat. J. Numer. Methods Engrg. **15**(10) (1980), 1562–1566,
  doi:10.1002/nme.1620151011.
* C. Kane, J. E. Marsden, M. Ortiz, and M. West, *Variational integrators and the Newmark
  algorithm for conservative and dissipative mechanical systems*, Internat. J. Numer. Methods
  Engrg. **49**(10) (2000), 1295–1325,
  doi:10.1002/1097-0207(20001210)49:10<1295::aid-nme993>3.0.co;2-w.
* E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration: Structure-Preserving
  Algorithms for Ordinary Differential Equations*, Springer Series in Computational Mathematics
  **31**, Springer-Verlag, Berlin, 2002, doi:10.1007/978-3-662-05018-7.
* B. Leimkuhler and S. Reich, *Simulating Hamiltonian Dynamics*, Cambridge Monographs on Applied
  and Computational Mathematics, Cambridge University Press, 2005,
  doi:10.1017/cbo9780511614118.
* S. Krenk, *Energy conservation in Newmark based time integration algorithms*, Comput. Methods
  Appl. Mech. Engrg. **195**(44–47) (2006), 6110–6124, doi:10.1016/j.cma.2005.12.001.

## Tags

Newmark-beta, time integration, structural dynamics, energy conservation, algorithmic dissipation
-/

public section

open scoped InnerProductSpace

namespace NumericalAnalysis

/-! ### Newmark Parameters and Step Equations -/

section NewmarkParameters

/-- First-order Newmark displacement-to-velocity transfer factor $\gamma / (\beta \Delta t)$. -/
@[expose]
noncomputable def newmarkDeltaT (γNB βNB dt : ℝ) : ℝ := γNB / (βNB * dt)

lemma newmarkDeltaT_def (γNB βNB dt : ℝ) :
    newmarkDeltaT γNB βNB dt = γNB / (βNB * dt) := rfl

lemma newmarkDeltaT_half_quarter (dt : ℝ) :
    newmarkDeltaT (1 / 2) (1 / 4) dt = 2 / dt := by
  rw [newmarkDeltaT_def, div_eq_mul_inv, mul_inv, div_eq_mul_inv]; norm_num; ring

@[simp, grind =] lemma newmarkDeltaT_inv_two_inv_four (dt : ℝ) :
    newmarkDeltaT 2⁻¹ 4⁻¹ dt = 2 / dt := by
  simpa only [one_div] using newmarkDeltaT_half_quarter dt

@[simp, grind =] lemma newmarkDeltaT_zero_dt (γNB βNB : ℝ) : newmarkDeltaT γNB βNB 0 = 0 := by
  rw [newmarkDeltaT_def, mul_zero, div_zero]

/-- Second-order Newmark displacement-to-acceleration transfer factor $1 / (\beta \Delta t^2)$. -/
@[expose]
noncomputable def newmarkDeltaTT (βNB dt : ℝ) : ℝ := 1 / (βNB * dt ^ 2)

lemma newmarkDeltaTT_def (βNB dt : ℝ) :
    newmarkDeltaTT βNB dt = 1 / (βNB * dt ^ 2) := rfl

lemma newmarkDeltaTT_half_quarter (dt : ℝ) :
    newmarkDeltaTT (1 / 4) dt = 4 / dt ^ 2 := by
  rw [newmarkDeltaTT_def, div_eq_mul_inv, mul_inv, div_eq_mul_inv]; norm_num; ring

@[simp, grind =] lemma newmarkDeltaTT_inv_four (dt : ℝ) :
    newmarkDeltaTT 4⁻¹ dt = 4 / dt ^ 2 := by
  simpa only [one_div] using newmarkDeltaTT_half_quarter dt

@[simp, grind =] lemma newmarkDeltaTT_zero_dt (βNB : ℝ) : newmarkDeltaTT βNB 0 = 0 := by
  rw [newmarkDeltaTT_def, sq, mul_zero, mul_zero, div_zero]

end NewmarkParameters

section NewmarkSteps

/-- Newmark velocity kinematic update
$v_1 = v_0 + \Delta t\bigl((1 - \gamma) a_0 + \gamma a_1\bigr)$. -/
@[expose]
noncomputable def newmarkVelocityStep {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (γNB dt : ℝ) (v₀ a₀ a₁ : E) : E :=
  v₀ + dt • ((1 - γNB) • a₀ + γNB • a₁)

lemma newmarkVelocityStep_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (γNB dt : ℝ) (v₀ a₀ a₁ : E) :
    newmarkVelocityStep γNB dt v₀ a₀ a₁ = v₀ + dt • ((1 - γNB) • a₀ + γNB • a₁) := rfl

@[simp, grind =] lemma newmarkVelocityStep_zero_dt {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (γNB : ℝ) (v₀ a₀ a₁ : E) :
    newmarkVelocityStep γNB 0 v₀ a₀ a₁ = v₀ := by
  rw [newmarkVelocityStep_def, zero_smul, add_zero]

lemma newmarkVelocityStep_half {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (v₀ a₀ a₁ : E) :
    newmarkVelocityStep (1 / 2) dt v₀ a₀ a₁ = v₀ + (dt / 2) • (a₀ + a₁) := by
  rw [newmarkVelocityStep_def]
  module

lemma map_newmarkVelocityStep {E E' F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid E'] [Module ℝ E'] [FunLike F E E'] [LinearMapClass F ℝ E E']
    (f : F) (γNB dt : ℝ) (v₀ a₀ a₁ : E) :
    f (newmarkVelocityStep γNB dt v₀ a₀ a₁) =
      newmarkVelocityStep γNB dt (f v₀) (f a₀) (f a₁) := by
  simp only [newmarkVelocityStep_def, map_add, map_smul]

/-- Newmark displacement kinematic update
$x_1 = x_0 + \Delta t\, v_0 + \Delta t^2\bigl((\tfrac{1}{2} - \beta) a_0 + \beta a_1\bigr)$. -/
@[expose]
noncomputable def newmarkDisplacementStep {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (βNB dt : ℝ) (x₀ v₀ a₀ a₁ : E) : E :=
  x₀ + dt • v₀ + dt ^ 2 • ((1 / 2 - βNB) • a₀ + βNB • a₁)

lemma newmarkDisplacementStep_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (βNB dt : ℝ) (x₀ v₀ a₀ a₁ : E) :
    newmarkDisplacementStep βNB dt x₀ v₀ a₀ a₁ =
      x₀ + dt • v₀ + dt ^ 2 • ((1 / 2 - βNB) • a₀ + βNB • a₁) := rfl

@[simp, grind =] lemma newmarkDisplacementStep_zero_dt {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (βNB : ℝ) (x₀ v₀ a₀ a₁ : E) :
    newmarkDisplacementStep βNB 0 x₀ v₀ a₀ a₁ = x₀ := by
  simp [newmarkDisplacementStep_def]

lemma newmarkDisplacementStep_quarter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (x₀ v₀ a₀ a₁ : E) :
    newmarkDisplacementStep (1 / 4) dt x₀ v₀ a₀ a₁ =
      x₀ + dt • v₀ + (dt ^ 2 / 4) • (a₀ + a₁) := by
  rw [newmarkDisplacementStep_def]
  module

lemma map_newmarkDisplacementStep {E E' F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid E'] [Module ℝ E'] [FunLike F E E'] [LinearMapClass F ℝ E E']
    (f : F) (βNB dt : ℝ) (x₀ v₀ a₀ a₁ : E) :
    f (newmarkDisplacementStep βNB dt x₀ v₀ a₀ a₁) =
      newmarkDisplacementStep βNB dt (f x₀) (f v₀) (f a₀) (f a₁) := by
  simp only [newmarkDisplacementStep_def, map_add, map_smul]

/-- Displacement-form Newmark acceleration update
$a_1 = \frac{1}{\beta \Delta t^2}(x_1 - x_0) - \frac{1}{\beta \Delta t} v_0 -
\frac{1 - 2\beta}{2\beta} a_0$. -/
@[expose]
noncomputable def newmarkAccelUpdate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (βNB dt : ℝ) (x₀ v₀ a₀ x₁ : E) : E :=
  newmarkDeltaTT βNB dt • (x₁ - x₀) - (1 / (βNB * dt)) • v₀ -
    ((1 - 2 * βNB) / (2 * βNB)) • a₀

lemma newmarkAccelUpdate_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (βNB dt : ℝ) (x₀ v₀ a₀ x₁ : E) :
    newmarkAccelUpdate βNB dt x₀ v₀ a₀ x₁ =
      newmarkDeltaTT βNB dt • (x₁ - x₀) - (1 / (βNB * dt)) • v₀ -
        ((1 - 2 * βNB) / (2 * βNB)) • a₀ := rfl

lemma newmarkAccelUpdate_half_quarter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (x₀ v₀ a₀ x₁ : E) :
    newmarkAccelUpdate (1 / 4) dt x₀ v₀ a₀ x₁ =
      (4 / dt ^ 2) • (x₁ - x₀) - (4 / dt) • v₀ - a₀ := by
  rw [newmarkAccelUpdate_def, newmarkDeltaTT_half_quarter]
  have h1 : (1 : ℝ) / ((1 / 4 : ℝ) * dt) = 4 / dt := by
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    norm_num; ring
  have h2 : (1 - 2 * (1 / 4 : ℝ)) / (2 * (1 / 4 : ℝ)) = 1 := by norm_num
  rw [h1, h2, one_smul]

@[simp, grind =] lemma newmarkAccelUpdate_inv_four {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (x₀ v₀ a₀ x₁ : E) :
    newmarkAccelUpdate 4⁻¹ dt x₀ v₀ a₀ x₁ =
      (4 / dt ^ 2) • (x₁ - x₀) - (4 / dt) • v₀ - a₀ := by
  simpa only [one_div] using newmarkAccelUpdate_half_quarter dt x₀ v₀ a₀ x₁

/-- Displacement-form Newmark velocity update
$v_1 = \frac{\gamma}{\beta \Delta t}(x_1 - x_0) + \frac{\beta - \gamma}{\beta} v_0 +
\frac{\Delta t(2\beta - \gamma)}{2\beta} a_0$. -/
@[expose]
noncomputable def newmarkVelocityUpdate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (γNB βNB dt : ℝ) (x₀ v₀ a₀ x₁ : E) : E :=
  newmarkDeltaT γNB βNB dt • (x₁ - x₀) + ((βNB - γNB) / βNB) • v₀ +
    (dt * (2 * βNB - γNB) / (2 * βNB)) • a₀

lemma newmarkVelocityUpdate_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (γNB βNB dt : ℝ) (x₀ v₀ a₀ x₁ : E) :
    newmarkVelocityUpdate γNB βNB dt x₀ v₀ a₀ x₁ =
      newmarkDeltaT γNB βNB dt • (x₁ - x₀) + ((βNB - γNB) / βNB) • v₀ +
        (dt * (2 * βNB - γNB) / (2 * βNB)) • a₀ := rfl

lemma newmarkVelocityUpdate_half_quarter {E : Type*} [AddCommGroup E]
    [Module ℝ E] (dt : ℝ) (x₀ v₀ a₀ x₁ : E) :
    newmarkVelocityUpdate (1 / 2) (1 / 4) dt x₀ v₀ a₀ x₁ =
      (2 / dt) • (x₁ - x₀) - v₀ := by
  rw [newmarkVelocityUpdate_def, newmarkDeltaT_half_quarter]
  have h1 : ((1 / 4 : ℝ) - 1 / 2) / (1 / 4 : ℝ) = -1 := by norm_num
  have h2 : dt * (2 * (1 / 4 : ℝ) - 1 / 2) / (2 * (1 / 4 : ℝ)) = 0 := by ring
  rw [h1, h2, zero_smul, add_zero, neg_one_smul]; abel

@[simp, grind =] lemma newmarkVelocityUpdate_inv_two_inv_four {E : Type*} [AddCommGroup E]
    [Module ℝ E] (dt : ℝ) (x₀ v₀ a₀ x₁ : E) :
    newmarkVelocityUpdate 2⁻¹ 4⁻¹ dt x₀ v₀ a₀ x₁ =
      (2 / dt) • (x₁ - x₀) - v₀ := by
  simpa only [one_div] using newmarkVelocityUpdate_half_quarter dt x₀ v₀ a₀ x₁

end NewmarkSteps

/-! ### Exact Algebraic Equivalence and Trapezoidal Kinematics -/

section AlgebraicEquivalence

/-- Equivalence between the Newmark displacement step and the displacement-form acceleration update
whenever `βNB ≠ 0` and `dt ≠ 0`. -/
theorem newmark_displacementStep_iff_accelUpdate {E : Type*} [AddCommGroup E] [Module ℝ E]
    {βNB dt : ℝ} (hβ : βNB ≠ 0) (hdt : dt ≠ 0) (x₀ v₀ a₀ x₁ a₁ : E) :
    x₁ = newmarkDisplacementStep βNB dt x₀ v₀ a₀ a₁ ↔
      a₁ = newmarkAccelUpdate βNB dt x₀ v₀ a₀ x₁ := by
  have hc₁ : newmarkDeltaTT βNB dt * (βNB * dt ^ 2) = 1 := by
    rw [newmarkDeltaTT_def]; field_simp [hβ, hdt]
  have hc₂ : newmarkDeltaTT βNB dt * dt = 1 / (βNB * dt) := by
    rw [newmarkDeltaTT_def]; field_simp [hβ, hdt]
  have hc₃ : newmarkDeltaTT βNB dt * (dt ^ 2 * (1 / 2 - βNB)) = (1 - 2 * βNB) / (2 * βNB) := by
    rw [newmarkDeltaTT_def]; field_simp [hβ, hdt]
  have hd₁ : (βNB * dt ^ 2) * newmarkDeltaTT βNB dt = 1 := by
    rw [newmarkDeltaTT_def]; field_simp [hβ, hdt]
  have hd₂ : (βNB * dt ^ 2) * (1 / (βNB * dt)) = dt := by
    field_simp [hβ, hdt]
  have hd₃ : (βNB * dt ^ 2) * ((1 - 2 * βNB) / (2 * βNB)) = dt ^ 2 * (1 / 2 - βNB) := by
    field_simp [hβ, hdt]
  constructor
  · intro hx
    rw [hx, newmarkDisplacementStep_def, newmarkAccelUpdate_def]
    have hvec : newmarkDeltaTT βNB dt •
        (x₀ + dt • v₀ + dt ^ 2 • ((1 / 2 - βNB) • a₀ + βNB • a₁) - x₀) -
        (1 / (βNB * dt)) • v₀ - ((1 - 2 * βNB) / (2 * βNB)) • a₀ =
        (newmarkDeltaTT βNB dt * (βNB * dt ^ 2)) • a₁ +
          (newmarkDeltaTT βNB dt * dt - 1 / (βNB * dt)) • v₀ +
          (newmarkDeltaTT βNB dt * (dt ^ 2 * (1 / 2 - βNB)) -
            (1 - 2 * βNB) / (2 * βNB)) • a₀ := by
      module
    rw [hvec, hc₁, hc₂, hc₃, sub_self, sub_self, zero_smul, zero_smul, one_smul, add_zero,
      add_zero]
  · intro ha
    rw [ha, newmarkAccelUpdate_def, newmarkDisplacementStep_def]
    have hvec : x₀ + dt • v₀ + dt ^ 2 • ((1 / 2 - βNB) • a₀ +
        βNB • (newmarkDeltaTT βNB dt • (x₁ - x₀) - (1 / (βNB * dt)) • v₀ -
          ((1 - 2 * βNB) / (2 * βNB)) • a₀)) =
        x₀ + ((βNB * dt ^ 2) * newmarkDeltaTT βNB dt) • (x₁ - x₀) +
          (dt - (βNB * dt ^ 2) * (1 / (βNB * dt))) • v₀ +
          (dt ^ 2 * (1 / 2 - βNB) - (βNB * dt ^ 2) * ((1 - 2 * βNB) / (2 * βNB))) • a₀ := by
      module
    rw [hvec, hd₁, hd₂, hd₃, sub_self, sub_self, zero_smul, zero_smul, one_smul, add_zero,
      add_zero, add_sub_cancel]

/-- Substituting `newmarkAccelUpdate` into `newmarkVelocityStep` yields `newmarkVelocityUpdate`
whenever `βNB ≠ 0` and `dt ≠ 0`. -/
theorem newmark_velocityStep_accelUpdate {E : Type*} [AddCommGroup E] [Module ℝ E]
    {γNB βNB dt : ℝ} (hβ : βNB ≠ 0) (hdt : dt ≠ 0) (x₀ v₀ a₀ x₁ : E) :
    newmarkVelocityStep γNB dt v₀ a₀ (newmarkAccelUpdate βNB dt x₀ v₀ a₀ x₁) =
      newmarkVelocityUpdate γNB βNB dt x₀ v₀ a₀ x₁ := by
  have hc₁ : dt * (γNB * newmarkDeltaTT βNB dt) = newmarkDeltaT γNB βNB dt := by
    rw [newmarkDeltaTT_def, newmarkDeltaT_def]; field_simp [hβ, hdt]
  have hc₂ : 1 - dt * (γNB * (1 / (βNB * dt))) = (βNB - γNB) / βNB := by
    field_simp [hβ, hdt]
  have hc₃ : dt * (1 - γNB) - dt * (γNB * ((1 - 2 * βNB) / (2 * βNB))) =
      dt * (2 * βNB - γNB) / (2 * βNB) := by
    field_simp [hβ, hdt]; ring
  rw [newmarkVelocityStep_def, newmarkAccelUpdate_def, newmarkVelocityUpdate_def]
  have hlhs : v₀ + dt • ((1 - γNB) • a₀ + γNB • (newmarkDeltaTT βNB dt • (x₁ - x₀) -
      (1 / (βNB * dt)) • v₀ - ((1 - 2 * βNB) / (2 * βNB)) • a₀)) =
      (dt * (γNB * newmarkDeltaTT βNB dt)) • (x₁ - x₀) +
        (1 - dt * (γNB * (1 / (βNB * dt)))) • v₀ +
        (dt * (1 - γNB) - dt * (γNB * ((1 - 2 * βNB) / (2 * βNB)))) • a₀ := by
    module
  rw [hlhs, hc₁, hc₂, hc₃]

/-- Exact equivalence between the kinematic Newmark step equations and the displacement-form
acceleration and velocity updates whenever `βNB ≠ 0` and `dt ≠ 0`. -/
theorem newmark_step_iff_updates {E : Type*} [AddCommGroup E] [Module ℝ E]
    {γNB βNB dt : ℝ} (hβ : βNB ≠ 0) (hdt : dt ≠ 0) (x₀ v₀ a₀ x₁ v₁ a₁ : E) :
    (v₁ = newmarkVelocityStep γNB dt v₀ a₀ a₁ ∧
      x₁ = newmarkDisplacementStep βNB dt x₀ v₀ a₀ a₁) ↔
    (a₁ = newmarkAccelUpdate βNB dt x₀ v₀ a₀ x₁ ∧
      v₁ = newmarkVelocityUpdate γNB βNB dt x₀ v₀ a₀ x₁) := by
  rw [and_comm (a := v₁ = _), newmark_displacementStep_iff_accelUpdate hβ hdt]
  exact and_congr_right fun ha ↦ by rw [ha, newmark_velocityStep_accelUpdate hβ hdt]

/-- Undivided displacement increment identity for constant-average-acceleration Newmark
`(γNB, βNB) = (1 / 2, 1 / 4)`. -/
lemma newmark_averageAccel_sub_disp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (x₀ v₀ a₀ x₁ v₁ a₁ : E)
    (hv₁ : v₁ = newmarkVelocityStep (1 / 2) dt v₀ a₀ a₁)
    (hx₁ : x₁ = newmarkDisplacementStep (1 / 4) dt x₀ v₀ a₀ a₁) :
    x₁ - x₀ = (dt / 2) • (v₀ + v₁) := by
  rw [hx₁, hv₁, newmarkDisplacementStep_quarter, newmarkVelocityStep_half]
  module

/-- Undivided velocity increment identity for constant-average-acceleration Newmark
`(γNB, βNB) = (1 / 2, 1 / 4)`. -/
lemma newmark_averageAccel_sub_vel {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (v₀ a₀ v₁ a₁ : E)
    (hv₁ : v₁ = newmarkVelocityStep (1 / 2) dt v₀ a₀ a₁) :
    v₁ - v₀ = (dt / 2) • (a₀ + a₁) := by
  rw [hv₁, newmarkVelocityStep_half]
  module

/-- Trapezoidal kinematic divided-difference identities for constant-average-acceleration Newmark
`(γNB, βNB) = (1 / 2, 1 / 4)` when `dt ≠ 0`:
`(1 / 2 : ℝ) • (v₀ + v₁) = dt⁻¹ • (x₁ - x₀)` and `(1 / 2 : ℝ) • (a₀ + a₁) = dt⁻¹ • (v₁ - v₀)`. -/
theorem newmark_averageAccel_relations {E : Type*} [AddCommGroup E] [Module ℝ E]
    {dt : ℝ} (hdt : dt ≠ 0) (x₀ v₀ a₀ x₁ v₁ a₁ : E)
    (hv₁ : v₁ = newmarkVelocityStep (1 / 2) dt v₀ a₀ a₁)
    (hx₁ : x₁ = newmarkDisplacementStep (1 / 4) dt x₀ v₀ a₀ a₁) :
    (1 / 2 : ℝ) • (v₀ + v₁) = dt⁻¹ • (x₁ - x₀) ∧
      (1 / 2 : ℝ) • (a₀ + a₁) = dt⁻¹ • (v₁ - v₀) := by
  have hcoeff : dt⁻¹ * (dt / 2) = 1 / 2 := by field_simp [hdt]
  constructor
  · rw [newmark_averageAccel_sub_disp dt x₀ v₀ a₀ x₁ v₁ a₁ hv₁ hx₁, smul_smul, hcoeff]
  · rw [newmark_averageAccel_sub_vel dt v₀ a₀ v₁ a₁ hv₁, smul_smul, hcoeff]

end AlgebraicEquivalence

/-! ### Mechanical Energy Conservation and Algorithmic Newmark Dissipation -/

section EnergyBalance

/-- Discrete mechanical energy $\frac{1}{2} M(v, v) + \frac{1}{2} K(x, x)$ associated with
bilinear mass and stiffness forms `M` and `K`. -/
@[expose]
noncomputable def newmarkMechanicalEnergy {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x v : E) : ℝ :=
  (1 / 2 : ℝ) * M v v + (1 / 2 : ℝ) * K x x

lemma newmarkMechanicalEnergy_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x v : E) :
    newmarkMechanicalEnergy M K x v = (1 / 2 : ℝ) * M v v + (1 / 2 : ℝ) * K x x := rfl

@[simp, grind =] lemma newmarkMechanicalEnergy_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    newmarkMechanicalEnergy M K 0 0 = 0 := by
  simp [newmarkMechanicalEnergy_def]

@[simp, grind =] lemma newmarkMechanicalEnergy_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x v : E) :
    newmarkMechanicalEnergy M K (-x) (-v) = newmarkMechanicalEnergy M K x v := by
  simp [newmarkMechanicalEnergy_def]

/-- Non-negativity of `newmarkMechanicalEnergy` when `M` and `K` are positive semidefinite. -/
lemma newmarkMechanicalEnergy_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hM : ∀ u, 0 ≤ M u u) (hK : ∀ u, 0 ≤ K u u) (x v : E) :
    0 ≤ newmarkMechanicalEnergy M K x v := by
  rw [newmarkMechanicalEnergy_def]
  linarith [hM v, hK x]

/-- Modified (algorithmic) Newmark energy
$\frac{1}{2} M(v, v) + \frac{1}{2} K(x, x) +
\frac{\Delta t^2}{2}(\beta - \frac{\gamma}{2}) M(a, a)$,
which coincides with `newmarkMechanicalEnergy` along the family $\beta = \gamma / 2$. -/
@[expose]
noncomputable def newmarkModifiedEnergy {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (γNB βNB dt : ℝ) (x v a : E) : ℝ :=
  newmarkMechanicalEnergy M K x v + (dt ^ 2 / 2) * (βNB - γNB / 2) * M a a

lemma newmarkModifiedEnergy_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (γNB βNB dt : ℝ) (x v a : E) :
    newmarkModifiedEnergy M K γNB βNB dt x v a =
      newmarkMechanicalEnergy M K x v + (dt ^ 2 / 2) * (βNB - γNB / 2) * M a a := rfl

@[simp, grind =] lemma newmarkModifiedEnergy_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (γNB βNB dt : ℝ) :
    newmarkModifiedEnergy M K γNB βNB dt 0 0 0 = 0 := by
  simp [newmarkModifiedEnergy_def]

@[simp, grind =] lemma newmarkModifiedEnergy_half_gamma {E : Type*} [AddCommGroup E]
    [Module ℝ E] (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (γNB dt : ℝ) (x v a : E) :
    newmarkModifiedEnergy M K γNB (γNB / 2) dt x v a = newmarkMechanicalEnergy M K x v := by
  simp [newmarkModifiedEnergy_def]

@[simp, grind =] lemma newmarkModifiedEnergy_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (γNB βNB dt : ℝ) (x v a : E) :
    newmarkModifiedEnergy M K γNB βNB dt (-x) (-v) (-a) =
      newmarkModifiedEnergy M K γNB βNB dt x v a := by
  simp [newmarkModifiedEnergy_def]

private lemma stiffness_diff_sq_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hKsymm : ∀ u w, K u w = K w u)
    (x₀ a₀ x₁ a₁ : E) (heom₀ : ∀ w, M a₀ w + K x₀ w = 0)
    (heom₁ : ∀ w, M a₁ w + K x₁ w = 0) :
    K x₁ x₁ - K x₀ x₀ = -M (a₀ + a₁) (x₁ - x₀) := by
  have h0 : K x₀ (x₁ - x₀) = -M a₀ (x₁ - x₀) := eq_neg_of_add_eq_zero_right (heom₀ (x₁ - x₀))
  have h1 : K x₁ (x₁ - x₀) = -M a₁ (x₁ - x₀) := eq_neg_of_add_eq_zero_right (heom₁ (x₁ - x₀))
  have hpol : K x₁ x₁ - K x₀ x₀ = K x₀ (x₁ - x₀) + K x₁ (x₁ - x₀) := by
    rw [map_sub, map_sub, hKsymm x₀ x₁]; ring
  rw [hpol, h0, h1, map_add, LinearMap.add_apply]; ring

private lemma stiffness_sub_self_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x₀ a₀ x₁ a₁ : E)
    (heom₀ : ∀ w, M a₀ w + K x₀ w = 0) (heom₁ : ∀ w, M a₁ w + K x₁ w = 0) :
    K (x₁ - x₀) (x₁ - x₀) = -M (a₁ - a₀) (x₁ - x₀) := by
  have h0 : K x₀ (x₁ - x₀) = -M a₀ (x₁ - x₀) := eq_neg_of_add_eq_zero_right (heom₀ (x₁ - x₀))
  have h1 : K x₁ (x₁ - x₀) = -M a₁ (x₁ - x₀) := eq_neg_of_add_eq_zero_right (heom₁ (x₁ - x₀))
  have hK : K (x₁ - x₀) = K x₁ - K x₀ := map_sub K x₁ x₀
  have hM : M (a₁ - a₀) = M a₁ - M a₀ := map_sub M a₁ a₀
  rw [hK, hM, LinearMap.sub_apply, LinearMap.sub_apply, h0, h1]; ring

/-- Exact one-step mechanical energy balance for general Newmark parameters `(γNB, βNB)` along a
second-order linear evolution `M a + K x = 0`. -/
theorem newmark_mechanicalEnergy_diff_identity {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hMsymm : ∀ u w, M u w = M w u) (hKsymm : ∀ u w, K u w = K w u)
    (γNB βNB dt : ℝ) (x₀ v₀ a₀ x₁ v₁ a₁ : E)
    (hv₁ : v₁ = newmarkVelocityStep γNB dt v₀ a₀ a₁)
    (hx₁ : x₁ = newmarkDisplacementStep βNB dt x₀ v₀ a₀ a₁)
    (heom₀ : ∀ w, M a₀ w + K x₀ w = 0)
    (heom₁ : ∀ w, M a₁ w + K x₁ w = 0) :
    newmarkMechanicalEnergy M K x₁ v₁ - newmarkMechanicalEnergy M K x₀ v₀ =
      -(dt ^ 2 / 2) * (βNB - γNB / 2) * (M a₁ a₁ - M a₀ a₀) -
        (γNB - 1 / 2) *
          (K (x₁ - x₀) (x₁ - x₀) + (dt ^ 2 * (βNB - γNB / 2)) * M (a₁ - a₀) (a₁ - a₀)) := by
  rw [newmarkMechanicalEnergy_def, newmarkMechanicalEnergy_def]
  have hKdiff := stiffness_diff_sq_eq M K hKsymm x₀ a₀ x₁ a₁ heom₀ heom₁
  have hKhalf : (1 / 2 : ℝ) * K x₁ x₁ - (1 / 2 : ℝ) * K x₀ x₀ =
      -(1 / 2 : ℝ) * M (a₀ + a₁) (x₁ - x₀) := by
    rw [← mul_sub, hKdiff]; ring
  have hsplit : (1 / 2 : ℝ) * M v₁ v₁ + (1 / 2 : ℝ) * K x₁ x₁ -
      ((1 / 2 : ℝ) * M v₀ v₀ + (1 / 2 : ℝ) * K x₀ x₀) =
      (1 / 2 : ℝ) * M v₁ v₁ - (1 / 2 : ℝ) * M v₀ v₀ - (1 / 2 : ℝ) * M (a₀ + a₁) (x₁ - x₀) := by
    linarith [hKhalf]
  have hKsub := stiffness_sub_self_eq M K x₀ a₀ x₁ a₁ heom₀ heom₁
  have hdx : x₁ - x₀ = dt • v₀ + dt ^ 2 • ((1 / 2 - βNB) • a₀ + βNB • a₁) := by
    rw [hx₁, newmarkDisplacementStep_def]; abel
  rw [hsplit, hKsub, hdx, hv₁, newmarkVelocityStep_def]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hMsymm a₀ v₀, hMsymm a₁ v₀, hMsymm a₁ a₀]
  ring

/-- Exact one-step modified (algorithmic) Newmark energy balance for general parameters
`(γNB, βNB)` along a second-order linear evolution `M a + K x = 0`:
$$\mathcal{E}_{\mathrm{mod}}(x_1, v_1, a_1) - \mathcal{E}_{\mathrm{mod}}(x_0, v_0, a_0) =
-\bigl(\gamma - \tfrac{1}{2}\bigr)\bigl(K(\Delta x, \Delta x) +
\Delta t^2(\beta - \tfrac{\gamma}{2}) M(\Delta a, \Delta a)\bigr).$$ -/
theorem newmark_energy_diff_identity {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hMsymm : ∀ u w, M u w = M w u) (hKsymm : ∀ u w, K u w = K w u)
    (γNB βNB dt : ℝ) (x₀ v₀ a₀ x₁ v₁ a₁ : E)
    (hv₁ : v₁ = newmarkVelocityStep γNB dt v₀ a₀ a₁)
    (hx₁ : x₁ = newmarkDisplacementStep βNB dt x₀ v₀ a₀ a₁)
    (heom₀ : ∀ w, M a₀ w + K x₀ w = 0)
    (heom₁ : ∀ w, M a₁ w + K x₁ w = 0) :
    newmarkModifiedEnergy M K γNB βNB dt x₁ v₁ a₁ -
        newmarkModifiedEnergy M K γNB βNB dt x₀ v₀ a₀ =
      -(γNB - 1 / 2) *
        (K (x₁ - x₀) (x₁ - x₀) + (dt ^ 2 * (βNB - γNB / 2)) * M (a₁ - a₀) (a₁ - a₀)) := by
  have hmech := newmark_mechanicalEnergy_diff_identity M K hMsymm hKsymm γNB βNB dt
    x₀ v₀ a₀ x₁ v₁ a₁ hv₁ hx₁ heom₀ heom₁
  rw [newmarkModifiedEnergy_def, newmarkModifiedEnergy_def]
  linarith

/-- Exact one-step mechanical energy balance whenever `βNB = γNB / 2`. -/
theorem newmark_mechanicalEnergy_diff_of_beta_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hMsymm : ∀ u w, M u w = M w u) (hKsymm : ∀ u w, K u w = K w u)
    {γNB βNB : ℝ} (hβ : βNB = γNB / 2) (dt : ℝ) (x₀ v₀ a₀ x₁ v₁ a₁ : E)
    (hv₁ : v₁ = newmarkVelocityStep γNB dt v₀ a₀ a₁)
    (hx₁ : x₁ = newmarkDisplacementStep βNB dt x₀ v₀ a₀ a₁)
    (heom₀ : ∀ w, M a₀ w + K x₀ w = 0)
    (heom₁ : ∀ w, M a₁ w + K x₁ w = 0) :
    newmarkMechanicalEnergy M K x₁ v₁ - newmarkMechanicalEnergy M K x₀ v₀ =
      -(γNB - 1 / 2) * K (x₁ - x₀) (x₁ - x₀) := by
  have hmech := newmark_mechanicalEnergy_diff_identity M K hMsymm hKsymm γNB βNB dt
    x₀ v₀ a₀ x₁ v₁ a₁ hv₁ hx₁ heom₀ heom₁
  rw [hβ, sub_self] at hmech
  linarith

/-- Exact discrete mechanical energy conservation for the constant-average-acceleration Newmark
scheme `(γNB, βNB) = (1 / 2, 1 / 4)` for any step size `dt : ℝ`. -/
theorem newmark_averageAccel_energy_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hMsymm : ∀ u w, M u w = M w u) (hKsymm : ∀ u w, K u w = K w u)
    (dt : ℝ) (x₀ v₀ a₀ x₁ v₁ a₁ : E)
    (hv₁ : v₁ = newmarkVelocityStep (1 / 2) dt v₀ a₀ a₁)
    (hx₁ : x₁ = newmarkDisplacementStep (1 / 4) dt x₀ v₀ a₀ a₁)
    (heom₀ : ∀ w, M a₀ w + K x₀ w = 0)
    (heom₁ : ∀ w, M a₁ w + K x₁ w = 0) :
    newmarkMechanicalEnergy M K x₁ v₁ = newmarkMechanicalEnergy M K x₀ v₀ := by
  have hdiff := newmark_mechanicalEnergy_diff_of_beta_eq M K hMsymm hKsymm
    (γNB := 1 / 2) (βNB := 1 / 4) (by norm_num) dt x₀ v₀ a₀ x₁ v₁ a₁ hv₁ hx₁ heom₀ heom₁
  linarith

/-- Unconditional monotonicity of the modified Newmark energy whenever `1 / 2 ≤ γNB`,
`γNB / 2 ≤ βNB`, and `M`, `K` are positive semidefinite. -/
theorem newmark_modifiedEnergy_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hMsymm : ∀ u w, M u w = M w u) (hKsymm : ∀ u w, K u w = K w u)
    {γNB βNB : ℝ} (hγ : 1 / 2 ≤ γNB) (hβ : γNB / 2 ≤ βNB)
    (hMpos : ∀ u, 0 ≤ M u u) (hKpos : ∀ u, 0 ≤ K u u)
    (dt : ℝ) (x₀ v₀ a₀ x₁ v₁ a₁ : E)
    (hv₁ : v₁ = newmarkVelocityStep γNB dt v₀ a₀ a₁)
    (hx₁ : x₁ = newmarkDisplacementStep βNB dt x₀ v₀ a₀ a₁)
    (heom₀ : ∀ w, M a₀ w + K x₀ w = 0)
    (heom₁ : ∀ w, M a₁ w + K x₁ w = 0) :
    newmarkModifiedEnergy M K γNB βNB dt x₁ v₁ a₁ ≤
      newmarkModifiedEnergy M K γNB βNB dt x₀ v₀ a₀ := by
  have hdiff := newmark_energy_diff_identity M K hMsymm hKsymm γNB βNB dt
    x₀ v₀ a₀ x₁ v₁ a₁ hv₁ hx₁ heom₀ heom₁
  have h2 : 0 ≤ dt ^ 2 * (βNB - γNB / 2) := mul_nonneg (sq_nonneg dt) (sub_nonneg.2 hβ)
  have hquad : 0 ≤ K (x₁ - x₀) (x₁ - x₀) + (dt ^ 2 * (βNB - γNB / 2)) * M (a₁ - a₀) (a₁ - a₀) :=
    add_nonneg (hKpos (x₁ - x₀)) (mul_nonneg h2 (hMpos (a₁ - a₀)))
  linarith [mul_nonneg (sub_nonneg.2 hγ) hquad]

/-- Unconditional mechanical energy dissipation whenever `1 / 2 ≤ γNB`, `βNB = γNB / 2`, and `K`
is positive semidefinite. -/
theorem newmark_mechanicalEnergy_le_of_beta_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hMsymm : ∀ u w, M u w = M w u) (hKsymm : ∀ u w, K u w = K w u)
    {γNB βNB : ℝ} (hγ : 1 / 2 ≤ γNB) (hβ : βNB = γNB / 2)
    (hKpos : ∀ u, 0 ≤ K u u)
    (dt : ℝ) (x₀ v₀ a₀ x₁ v₁ a₁ : E)
    (hv₁ : v₁ = newmarkVelocityStep γNB dt v₀ a₀ a₁)
    (hx₁ : x₁ = newmarkDisplacementStep βNB dt x₀ v₀ a₀ a₁)
    (heom₀ : ∀ w, M a₀ w + K x₀ w = 0)
    (heom₁ : ∀ w, M a₁ w + K x₁ w = 0) :
    newmarkMechanicalEnergy M K x₁ v₁ ≤ newmarkMechanicalEnergy M K x₀ v₀ := by
  have hdiff := newmark_mechanicalEnergy_diff_of_beta_eq M K hMsymm hKsymm hβ dt
    x₀ v₀ a₀ x₁ v₁ a₁ hv₁ hx₁ heom₀ heom₁
  linarith [mul_nonneg (sub_nonneg.2 hγ) (hKpos (x₁ - x₀))]

/-- Mechanical energy at step `1` is bounded above by the initial modified Newmark energy whenever
`1 / 2 ≤ γNB`, `γNB / 2 ≤ βNB`, and `M`, `K` are positive semidefinite. -/
theorem newmark_mechanicalEnergy_le_initial_modifiedEnergy
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hMsymm : ∀ u w, M u w = M w u) (hKsymm : ∀ u w, K u w = K w u)
    {γNB βNB : ℝ} (hγ : 1 / 2 ≤ γNB) (hβ : γNB / 2 ≤ βNB)
    (hMpos : ∀ u, 0 ≤ M u u) (hKpos : ∀ u, 0 ≤ K u u)
    (dt : ℝ) (x₀ v₀ a₀ x₁ v₁ a₁ : E)
    (hv₁ : v₁ = newmarkVelocityStep γNB dt v₀ a₀ a₁)
    (hx₁ : x₁ = newmarkDisplacementStep βNB dt x₀ v₀ a₀ a₁)
    (heom₀ : ∀ w, M a₀ w + K x₀ w = 0)
    (heom₁ : ∀ w, M a₁ w + K x₁ w = 0) :
    newmarkMechanicalEnergy M K x₁ v₁ ≤
      newmarkModifiedEnergy M K γNB βNB dt x₀ v₀ a₀ := by
  have hmod := newmark_modifiedEnergy_le M K hMsymm hKsymm hγ hβ hMpos hKpos dt
    x₀ v₀ a₀ x₁ v₁ a₁ hv₁ hx₁ heom₀ heom₁
  have hcorr : 0 ≤ (dt ^ 2 / 2) * (βNB - γNB / 2) * M a₁ a₁ :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hβ)) (hMpos a₁)
  rw [newmarkModifiedEnergy_def] at hmod
  linarith

/-- Multi-step discrete mechanical energy conservation along any trajectory `(x, v, a) : ℕ → E` of
the constant-average-acceleration Newmark scheme `(γNB, βNB) = (1 / 2, 1 / 4)`. -/
theorem newmark_averageAccel_trajectory_energy_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hMsymm : ∀ u w, M u w = M w u) (hKsymm : ∀ u w, K u w = K w u)
    (dt : ℝ) (x v a : ℕ → E)
    (hv : ∀ n, v (n + 1) = newmarkVelocityStep (1 / 2) dt (v n) (a n) (a (n + 1)))
    (hx : ∀ n, x (n + 1) = newmarkDisplacementStep (1 / 4) dt (x n) (v n) (a n) (a (n + 1)))
    (heom : ∀ n w, M (a n) w + K (x n) w = 0) (n : ℕ) :
    newmarkMechanicalEnergy M K (x n) (v n) = newmarkMechanicalEnergy M K (x 0) (v 0) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [newmark_averageAccel_energy_eq M K hMsymm hKsymm dt
        (x k) (v k) (a k) (x (k + 1)) (v (k + 1)) (a (k + 1)) (hv k) (hx k) (heom k) (heom (k + 1)),
        ih]

/-- Multi-step unconditional modified-energy dissipation along any Newmark trajectory
`(x, v, a) : ℕ → E` whenever `1 / 2 ≤ γNB`, `γNB / 2 ≤ βNB`, and `M`, `K` are PSD. -/
theorem newmark_modifiedEnergy_trajectory_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hMsymm : ∀ u w, M u w = M w u) (hKsymm : ∀ u w, K u w = K w u)
    {γNB βNB : ℝ} (hγ : 1 / 2 ≤ γNB) (hβ : γNB / 2 ≤ βNB)
    (hMpos : ∀ u, 0 ≤ M u u) (hKpos : ∀ u, 0 ≤ K u u)
    (dt : ℝ) (x v a : ℕ → E)
    (hv : ∀ n, v (n + 1) = newmarkVelocityStep γNB dt (v n) (a n) (a (n + 1)))
    (hx : ∀ n, x (n + 1) = newmarkDisplacementStep βNB dt (x n) (v n) (a n) (a (n + 1)))
    (heom : ∀ n w, M (a n) w + K (x n) w = 0) (n : ℕ) :
    newmarkModifiedEnergy M K γNB βNB dt (x n) (v n) (a n) ≤
      newmarkModifiedEnergy M K γNB βNB dt (x 0) (v 0) (a 0) := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
      exact le_trans (newmark_modifiedEnergy_le M K hMsymm hKsymm hγ hβ hMpos hKpos dt
        (x k) (v k) (a k) (x (k + 1)) (v (k + 1)) (a (k + 1))
        (hv k) (hx k) (heom k) (heom (k + 1))) ih

/-- Non-negativity of `newmarkModifiedEnergy` when `γNB / 2 ≤ βNB` and `M`, `K` are PSD. -/
lemma newmarkModifiedEnergy_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {γNB βNB : ℝ} (hβ : γNB / 2 ≤ βNB)
    (hM : ∀ u, 0 ≤ M u u) (hK : ∀ u, 0 ≤ K u u) (dt : ℝ) (x v a : E) :
    0 ≤ newmarkModifiedEnergy M K γNB βNB dt x v a := by
  rw [newmarkModifiedEnergy_def]
  have h1 := newmarkMechanicalEnergy_nonneg M K hM hK x v
  have h2 : 0 ≤ (dt ^ 2 / 2) * (βNB - γNB / 2) * M a a :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hβ)) (hM a)
  linarith

/-- Symmetric bilinear form `(u, w) ↦ ⟪A u, w⟫_ℝ` induced by a linear operator `A` on a real
inner product space `H`. -/
@[expose]
noncomputable def innerOperatorForm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →ₗ[ℝ] H) : H →ₗ[ℝ] H →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u w ↦ ⟪A u, w⟫_ℝ)
    (fun u₁ u₂ w ↦ by rw [map_add, inner_add_left])
    (fun c u w ↦ by rw [map_smul, inner_smul_left, RCLike.conj_to_real, smul_eq_mul])
    (fun u w₁ w₂ ↦ inner_add_right _ _ _)
    (fun c u w ↦ by rw [inner_smul_right, smul_eq_mul])

@[simp, grind =] lemma innerOperatorForm_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : H →ₗ[ℝ] H) (u w : H) :
    innerOperatorForm A u w = ⟪A u, w⟫_ℝ := rfl

private lemma innerOperatorForm_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →ₗ[ℝ] H} (hA : ∀ u w, ⟪A u, w⟫_ℝ = ⟪u, A w⟫_ℝ) (u w : H) :
    innerOperatorForm A u w = innerOperatorForm A w u := by
  rw [innerOperatorForm_apply, innerOperatorForm_apply, hA, real_inner_comm]

private lemma innerOperatorForm_eom {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M_op K_op : H →ₗ[ℝ] H} {a x : H} (heom : M_op a + K_op x = 0) (w : H) :
    innerOperatorForm M_op a w + innerOperatorForm K_op x w = 0 := by
  simp only [innerOperatorForm_apply, ← inner_add_left, heom, inner_zero_left]

/-- Hilbert-space energy conservation for constant-average-acceleration Newmark
`(γNB, βNB) = (1 / 2, 1 / 4)` with symmetric operators `M_op, K_op : H →ₗ[ℝ] H` solving
`M_op a + K_op x = 0`. -/
theorem newmark_hilbert_averageAccel_energy_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (M_op K_op : H →ₗ[ℝ] H)
    (hMsymm : ∀ u w, ⟪M_op u, w⟫_ℝ = ⟪u, M_op w⟫_ℝ)
    (hKsymm : ∀ u w, ⟪K_op u, w⟫_ℝ = ⟪u, K_op w⟫_ℝ)
    (dt : ℝ) (x₀ v₀ a₀ x₁ v₁ a₁ : H)
    (hv₁ : v₁ = newmarkVelocityStep (1 / 2) dt v₀ a₀ a₁)
    (hx₁ : x₁ = newmarkDisplacementStep (1 / 4) dt x₀ v₀ a₀ a₁)
    (heom₀ : M_op a₀ + K_op x₀ = 0) (heom₁ : M_op a₁ + K_op x₁ = 0) :
    (1 / 2 : ℝ) * ⟪M_op v₁, v₁⟫_ℝ + (1 / 2 : ℝ) * ⟪K_op x₁, x₁⟫_ℝ =
      (1 / 2 : ℝ) * ⟪M_op v₀, v₀⟫_ℝ + (1 / 2 : ℝ) * ⟪K_op x₀, x₀⟫_ℝ := by
  simpa only [newmarkMechanicalEnergy_def, innerOperatorForm_apply] using
    newmark_averageAccel_energy_eq (innerOperatorForm M_op) (innerOperatorForm K_op)
      (innerOperatorForm_symm hMsymm) (innerOperatorForm_symm hKsymm)
      dt x₀ v₀ a₀ x₁ v₁ a₁ hv₁ hx₁ (innerOperatorForm_eom heom₀) (innerOperatorForm_eom heom₁)

/-- Hilbert-space unconditional modified-energy dissipation for Newmark parameters `1 / 2 ≤ γNB`
and `γNB / 2 ≤ βNB` with symmetric positive semidefinite operators `M_op, K_op : H →ₗ[ℝ] H`. -/
theorem newmark_hilbert_modifiedEnergy_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (M_op K_op : H →ₗ[ℝ] H)
    (hMsymm : ∀ u w, ⟪M_op u, w⟫_ℝ = ⟪u, M_op w⟫_ℝ)
    (hKsymm : ∀ u w, ⟪K_op u, w⟫_ℝ = ⟪u, K_op w⟫_ℝ)
    {γNB βNB : ℝ} (hγ : 1 / 2 ≤ γNB) (hβ : γNB / 2 ≤ βNB)
    (hMpos : ∀ u, 0 ≤ ⟪M_op u, u⟫_ℝ) (hKpos : ∀ u, 0 ≤ ⟪K_op u, u⟫_ℝ)
    (dt : ℝ) (x₀ v₀ a₀ x₁ v₁ a₁ : H)
    (hv₁ : v₁ = newmarkVelocityStep γNB dt v₀ a₀ a₁)
    (hx₁ : x₁ = newmarkDisplacementStep βNB dt x₀ v₀ a₀ a₁)
    (heom₀ : M_op a₀ + K_op x₀ = 0) (heom₁ : M_op a₁ + K_op x₁ = 0) :
    (1 / 2 : ℝ) * ⟪M_op v₁, v₁⟫_ℝ + (1 / 2 : ℝ) * ⟪K_op x₁, x₁⟫_ℝ +
        (dt ^ 2 / 2) * (βNB - γNB / 2) * ⟪M_op a₁, a₁⟫_ℝ ≤
      (1 / 2 : ℝ) * ⟪M_op v₀, v₀⟫_ℝ + (1 / 2 : ℝ) * ⟪K_op x₀, x₀⟫_ℝ +
        (dt ^ 2 / 2) * (βNB - γNB / 2) * ⟪M_op a₀, a₀⟫_ℝ := by
  simpa only [newmarkModifiedEnergy_def, newmarkMechanicalEnergy_def, innerOperatorForm_apply] using
    newmark_modifiedEnergy_le (innerOperatorForm M_op) (innerOperatorForm K_op)
      (innerOperatorForm_symm hMsymm) (innerOperatorForm_symm hKsymm)
      hγ hβ hMpos hKpos dt x₀ v₀ a₀ x₁ v₁ a₁ hv₁ hx₁
      (innerOperatorForm_eom heom₀) (innerOperatorForm_eom heom₁)

end EnergyBalance

/-! ### Harmonic Oscillator Witness and Non-Conservation Sharpness -/

section OscillatorWitnesses

private lemma real_mul_apply (x y : ℝ) : (LinearMap.mul ℝ ℝ x) y = x * y := rfl

private lemma real_mul_eom (x w : ℝ) :
    LinearMap.mul ℝ ℝ (-x) w + LinearMap.mul ℝ ℝ x w = 0 := by
  simp only [real_mul_apply]; ring

/-- General step-size harmonic oscillator conservation witness on `E = ℝ` with `M = K = mul`:
for any `(x₀, v₀) : ℝ × ℝ` and any `dt : ℝ`, the rational Cayley-type average-acceleration step
satisfies both Newmark step equations, both equations of motion, and exact energy conservation. -/
theorem newmark_harmonicOscillator_energy_eq (dt x₀ v₀ : ℝ) :
    let M : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ
    let denom : ℝ := 1 + dt ^ 2 / 4
    let a₀ : ℝ := -x₀
    let x₁ : ℝ := ((1 - dt ^ 2 / 4) * x₀ + dt * v₀) / denom
    let v₁ : ℝ := (-dt * x₀ + (1 - dt ^ 2 / 4) * v₀) / denom
    let a₁ : ℝ := -x₁
    v₁ = newmarkVelocityStep (1 / 2) dt v₀ a₀ a₁ ∧
      x₁ = newmarkDisplacementStep (1 / 4) dt x₀ v₀ a₀ a₁ ∧
      (∀ w, M a₀ w + M x₀ w = 0) ∧
      (∀ w, M a₁ w + M x₁ w = 0) ∧
      newmarkMechanicalEnergy M M x₁ v₁ = newmarkMechanicalEnergy M M x₀ v₀ := by
  intro M denom a₀ x₁ v₁ a₁
  have hdenom : denom ≠ 0 := by dsimp only [denom]; positivity
  have hv₁ : v₁ = newmarkVelocityStep (1 / 2) dt v₀ a₀ a₁ := by
    rw [newmarkVelocityStep_def, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    dsimp only [v₁, a₁, x₁, a₀, denom]; field_simp [hdenom]; ring
  have hx₁ : x₁ = newmarkDisplacementStep (1 / 4) dt x₀ v₀ a₀ a₁ := by
    rw [newmarkDisplacementStep_def, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    dsimp only [x₁, a₁, a₀, denom]; field_simp [hdenom]; ring
  have heom₀ : ∀ w, M a₀ w + M x₀ w = 0 := real_mul_eom x₀
  have heom₁ : ∀ w, M a₁ w + M x₁ w = 0 := real_mul_eom x₁
  have hMsymm : ∀ u w, M u w = M w u := fun u w ↦ by simp only [M, real_mul_apply, mul_comm]
  exact ⟨hv₁, hx₁, heom₀, heom₁,
    newmark_averageAccel_energy_eq M M hMsymm hMsymm dt x₀ v₀ a₀ x₁ v₁ a₁
      hv₁ hx₁ heom₀ heom₁⟩

/-- Non-stationary concrete unit-circle witness `(x₀, v₀) = (1, 0) ↦ (3/5, -4/5)` at `dt = 1`
for constant-average-acceleration Newmark `(γNB, βNB) = (1 / 2, 1 / 4)` on `E = ℝ`. -/
theorem exists_newmark_harmonicOscillator_witness :
    ∃ (x₀ v₀ a₀ x₁ v₁ a₁ : ℝ),
      (x₁, v₁) ≠ (x₀, v₀) ∧
      v₁ = newmarkVelocityStep (1 / 2) 1 v₀ a₀ a₁ ∧
      x₁ = newmarkDisplacementStep (1 / 4) 1 x₀ v₀ a₀ a₁ ∧
      (∀ w, LinearMap.mul ℝ ℝ a₀ w + LinearMap.mul ℝ ℝ x₀ w = 0) ∧
      (∀ w, LinearMap.mul ℝ ℝ a₁ w + LinearMap.mul ℝ ℝ x₁ w = 0) ∧
      newmarkMechanicalEnergy (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ) x₁ v₁ =
        newmarkMechanicalEnergy (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ) x₀ v₀ := by
  refine ⟨1, 0, -1, 3 / 5, -4 / 5, -(3 / 5), by norm_num, ?_, ?_, real_mul_eom 1,
    real_mul_eom (3 / 5), ?_⟩
  · rw [newmarkVelocityStep_def]; norm_num
  · rw [newmarkDisplacementStep_def]; norm_num
  · simp only [newmarkMechanicalEnergy_def, real_mul_apply]; norm_num

/-- Sharp non-conservation counterexample at `(γNB, βNB) = (0, 1 / 4)`: on `E = ℝ` with
`M = K = LinearMap.mul ℝ ℝ` and `dt = 1`, the mechanical energy strictly increases from `1 / 2` to
`17 / 25`, so neither exact energy conservation nor mechanical energy dissipation holds. -/
theorem exists_newmark_nonConservation_counterexample :
    ∃ (x₀ v₀ a₀ x₁ v₁ a₁ : ℝ),
      v₁ = newmarkVelocityStep 0 1 v₀ a₀ a₁ ∧
      x₁ = newmarkDisplacementStep (1 / 4) 1 x₀ v₀ a₀ a₁ ∧
      (∀ w, LinearMap.mul ℝ ℝ a₀ w + LinearMap.mul ℝ ℝ x₀ w = 0) ∧
      (∀ w, LinearMap.mul ℝ ℝ a₁ w + LinearMap.mul ℝ ℝ x₁ w = 0) ∧
      newmarkMechanicalEnergy (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ) x₀ v₀ <
        newmarkMechanicalEnergy (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ) x₁ v₁ ∧
      newmarkMechanicalEnergy (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ) x₁ v₁ ≠
        newmarkMechanicalEnergy (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ) x₀ v₀ := by
  refine ⟨1, 0, -1, 3 / 5, -1, -(3 / 5), ?_, ?_, real_mul_eom 1, real_mul_eom (3 / 5), ?_, ?_⟩
  · rw [newmarkVelocityStep_def]; norm_num
  · rw [newmarkDisplacementStep_def]; norm_num
  · simp only [newmarkMechanicalEnergy_def, real_mul_apply]; norm_num
  · simp only [newmarkMechanicalEnergy_def, real_mul_apply]; norm_num

/-- Sharpness witness for `newmarkModifiedEnergy` vs `newmarkMechanicalEnergy` at
`(γNB, βNB) = (1 / 2, 1 / 3)`: even though `1 / 2 ≤ γNB` and `γNB / 2 ≤ βNB`,
`newmarkMechanicalEnergy` strictly increases from `1 / 2` to `269 / 512`, while
`newmarkModifiedEnergy` is conserved at `13 / 24`. -/
theorem exists_newmark_mechanicalEnergy_growth_witness :
    ∃ (x₀ v₀ a₀ x₁ v₁ a₁ : ℝ),
      v₁ = newmarkVelocityStep (1 / 2) 1 v₀ a₀ a₁ ∧
      x₁ = newmarkDisplacementStep (1 / 3) 1 x₀ v₀ a₀ a₁ ∧
      (∀ w, LinearMap.mul ℝ ℝ a₀ w + LinearMap.mul ℝ ℝ x₀ w = 0) ∧
      (∀ w, LinearMap.mul ℝ ℝ a₁ w + LinearMap.mul ℝ ℝ x₁ w = 0) ∧
      newmarkMechanicalEnergy (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ) x₀ v₀ <
        newmarkMechanicalEnergy (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ) x₁ v₁ ∧
      newmarkModifiedEnergy (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ) (1 / 2) (1 / 3) 1 x₁ v₁ a₁ =
        newmarkModifiedEnergy (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ) (1 / 2) (1 / 3) 1
          x₀ v₀ a₀ := by
  refine ⟨1, 0, -1, 5 / 8, -13 / 16, -(5 / 8), ?_, ?_, real_mul_eom 1, real_mul_eom (5 / 8),
    ?_, ?_⟩
  · rw [newmarkVelocityStep_def]; norm_num
  · rw [newmarkDisplacementStep_def]; norm_num
  · simp only [newmarkMechanicalEnergy_def, real_mul_apply]; norm_num
  · simp only [newmarkModifiedEnergy_def, newmarkMechanicalEnergy_def, real_mul_apply]; norm_num

/-- Strict algorithmic energy dissipation witness at `(γNB, βNB) = (1, 1 / 2)`: on `E = ℝ` with
`M = K = LinearMap.mul ℝ ℝ` and `dt = 1`, `newmarkMechanicalEnergy` strictly decreases from `1 / 2`
to `4 / 9`. -/
theorem exists_newmark_strictDissipation_witness :
    ∃ (x₀ v₀ a₀ x₁ v₁ a₁ : ℝ),
      v₁ = newmarkVelocityStep 1 1 v₀ a₀ a₁ ∧
      x₁ = newmarkDisplacementStep (1 / 2) 1 x₀ v₀ a₀ a₁ ∧
      (∀ w, LinearMap.mul ℝ ℝ a₀ w + LinearMap.mul ℝ ℝ x₀ w = 0) ∧
      (∀ w, LinearMap.mul ℝ ℝ a₁ w + LinearMap.mul ℝ ℝ x₁ w = 0) ∧
      newmarkMechanicalEnergy (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ) x₁ v₁ <
        newmarkMechanicalEnergy (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ) x₀ v₀ := by
  refine ⟨1, 0, -1, 2 / 3, -2 / 3, -(2 / 3), ?_, ?_, real_mul_eom 1, real_mul_eom (2 / 3), ?_⟩
  · rw [newmarkVelocityStep_def]; norm_num
  · rw [newmarkDisplacementStep_def]; norm_num
  · simp only [newmarkMechanicalEnergy_def, real_mul_apply]; norm_num

end OscillatorWitnesses

end NumericalAnalysis
