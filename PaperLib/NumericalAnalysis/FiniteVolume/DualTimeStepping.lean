module

public import PaperLib.NumericalAnalysis.FiniteVolume.MayBergerStep

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Dual Time Stepping for Flux-Bounded Finite-Volume Schemes

Implicit finite-volume residuals, semi-implicit local pseudo-time stepping, two-part flux-bounded
conservation restoration on stationary and moving meshes, and unconditional pseudo-time geometric
convergence for small-cell upwind advection (A. Jameson, AIAA Paper 91-1596 (1991); S. May and
M. J. Berger, *J. Sci. Comput.* 71 (2017), 919–943).

## Main declarations

- `NumericalAnalysis.FiniteVolume`: `implicitFVResidual`, `implicitFVResidual_eq_zero_iff`,
  `movingImplicitFVResidual`, `movingImplicitFVResidual_eq_zero_iff`, `localDualTimeStep`,
  `localDualTimeStep_eq_iff_semiImplicit`, `one_add_div_smul_localDualTimeStep_sub`,
  `localDualTimeStep_eq_self_iff_residual`, `localDualTimeStep_eq_self_iff_nonuniformUpdate`,
  `movingLocalDualTimeStep`, `one_add_div_smul_movingLocalDualTimeStep_sub`,
  `movingLocalDualTimeStep_eq_self_iff_residual`,
  `movingLocalDualTimeStep_eq_self_iff_movingGridUpdate`, `dualTimeNeighborhoodStep`,
  `movingDualTimeNeighborhoodStep`, `dualTimeFluxBoundedStep`, `movingDualTimeFluxBoundedStep`,
  `sum_Icc_smul_dualTimeFluxBoundedStep`, `sum_Icc_smul_movingDualTimeFluxBoundedStep`,
  `dualTimeFluxBoundedStep_eq_of_fixedPoint`, `exists_part1_dualTime_nonconservative`,
  `advectionDualTimeStep`, `advectionDualTimeStep_iterate_maxError_le_of_cfl`,
  `advectionDualTimeStep_iterate_weightedError_le_of_nonneg`,
  `tendsto_advectionDualTimeStep_of_nonneg`, `tendsto_dualTimeNeighborhoodStep_mayBerger`,
  `one_add_div_inv_lt_of_lt`, `local_damping_factor_lt_smallCell`.
-/

public section

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. Implicit Finite-Volume Residuals and Local Dual-Time Steps -/

section ResidualAndStep

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Stationary-grid implicit first-order finite-volume residual on cell `j`. -/
noncomputable def implicitFVResidual (dt : ℝ) (h : ℤ → ℝ) (u : ℤ → E) (F : (ℤ → E) → ℤ → E)
    (w : ℤ → E) (j : ℤ) : E :=
  dt⁻¹ • (-w j + u j) - (h j)⁻¹ • (F w j - F w (j - 1))

theorem implicitFVResidual_def (dt : ℝ) (h : ℤ → ℝ) (u : ℤ → E) (F : (ℤ → E) → ℤ → E) (w : ℤ → E)
    (j : ℤ) : implicitFVResidual dt h u F w j =
      dt⁻¹ • (-w j + u j) - (h j)⁻¹ • (F w j - F w (j - 1)) := by rfl

private lemma mul_smul_implicitFVResidual {dt : ℝ} {h : ℤ → ℝ} (u : ℤ → E) (F : (ℤ → E) → ℤ → E)
    (w : ℤ → E) {j : ℤ} (hdt : dt ≠ 0) (hj : h j ≠ 0) :
    (dt * h j) • implicitFVResidual dt h u F w j = h j • (nonuniformUpdate dt h u (F w) j - w j) :=
  by
  rw [implicitFVResidual_def, smul_sub, smul_smul, smul_smul,
    show (dt * h j) * dt⁻¹ = h j by field_simp, show (dt * h j) * (h j)⁻¹ = dt by field_simp,
    smul_sub (h j) (nonuniformUpdate dt h u (F w) j), smul_nonuniformUpdate dt u (F w) hj,
    smul_add, smul_neg]; abel

/-- Vanishing of `implicitFVResidual` (`dt ≠ 0`, `h j ≠ 0`) characterizes `nonuniformUpdate`. -/
theorem implicitFVResidual_eq_zero_iff {dt : ℝ} {h : ℤ → ℝ} (u : ℤ → E) (F : (ℤ → E) → ℤ → E)
    (w : ℤ → E) {j : ℤ} (hdt : dt ≠ 0) (hj : h j ≠ 0) :
    implicitFVResidual dt h u F w j = 0 ↔ w j = nonuniformUpdate dt h u (F w) j := by
  rw [← smul_eq_zero_iff_right (mul_ne_zero hdt hj), mul_smul_implicitFVResidual u F w hdt hj,
    smul_eq_zero_iff_right hj, sub_eq_zero, eq_comm]

/-- Moving-grid implicit first-order finite-volume residual from width `hOld j` to `hNew j`. -/
noncomputable def movingImplicitFVResidual (dt : ℝ) (hOld hNew : ℤ → ℝ) (u : ℤ → E)
    (F : (ℤ → E) → ℤ → E) (w : ℤ → E) (j : ℤ) : E :=
  dt⁻¹ • (-w j + (hOld j / hNew j) • u j) - (hNew j)⁻¹ • (F w j - F w (j - 1))

theorem movingImplicitFVResidual_def (dt : ℝ) (hOld hNew : ℤ → ℝ) (u : ℤ → E)
    (F : (ℤ → E) → ℤ → E) (w : ℤ → E) (j : ℤ) :
    movingImplicitFVResidual dt hOld hNew u F w j =
      dt⁻¹ • (-w j + (hOld j / hNew j) • u j) - (hNew j)⁻¹ • (F w j - F w (j - 1)) := by rfl

/-- Stationary-cell reduction (`hNew j = hOld j ≠ 0`) of `movingImplicitFVResidual`. -/
theorem movingImplicitFVResidual_same_grid_eq (dt : ℝ) {hOld hNew : ℤ → ℝ} (u : ℤ → E)
    (F : (ℤ → E) → ℤ → E) (w : ℤ → E) {j : ℤ} (hEq : hNew j = hOld j) (hne : hNew j ≠ 0) :
    movingImplicitFVResidual dt hOld hNew u F w j = implicitFVResidual dt hNew u F w j := by
  rw [movingImplicitFVResidual_def, implicitFVResidual_def, ← hEq, div_self hne, one_smul]

private lemma mul_smul_movingImplicitFVResidual {dt : ℝ} (hOld : ℤ → ℝ) {hNew : ℤ → ℝ} (u : ℤ → E)
    (F : (ℤ → E) → ℤ → E) (w : ℤ → E) {j : ℤ} (hdt : dt ≠ 0) (hj : hNew j ≠ 0) :
    (dt * hNew j) • movingImplicitFVResidual dt hOld hNew u F w j =
      hNew j • (movingGridUpdate dt hOld hNew u (F w) j - w j) := by
  rw [movingImplicitFVResidual_def, smul_sub, smul_smul, smul_smul,
    show (dt * hNew j) * dt⁻¹ = hNew j by field_simp,
    show (dt * hNew j) * (hNew j)⁻¹ = dt by field_simp,
    smul_sub (hNew j) (movingGridUpdate dt hOld hNew u (F w) j),
    smul_movingGridUpdate dt hOld u (F w) hj, smul_add, smul_neg, smul_smul,
    mul_div_cancel₀ _ hj]; abel

/-- Vanishing of `movingImplicitFVResidual` (`dt ≠ 0`, `hNew j ≠ 0`) characterizes
`movingGridUpdate`. -/
theorem movingImplicitFVResidual_eq_zero_iff {dt : ℝ} (hOld : ℤ → ℝ) {hNew : ℤ → ℝ} (u : ℤ → E)
    (F : (ℤ → E) → ℤ → E) (w : ℤ → E) {j : ℤ} (hdt : dt ≠ 0) (hj : hNew j ≠ 0) :
    movingImplicitFVResidual dt hOld hNew u F w j = 0 ↔
      w j = movingGridUpdate dt hOld hNew u (F w) j := by
  rw [← smul_eq_zero_iff_right (mul_ne_zero hdt hj),
    mul_smul_movingImplicitFVResidual hOld u F w hdt hj,
    smul_eq_zero_iff_right hj, sub_eq_zero, eq_comm]

/-- Stationary-grid local pseudo-time step on cell `j` with physical step `dt` and `dtau j`. -/
noncomputable def localDualTimeStep (dt : ℝ) (dtau h : ℤ → ℝ) (u : ℤ → E) (F : (ℤ → E) → ℤ → E)
    (w : ℤ → E) (j : ℤ) : E :=
  (1 + dtau j / dt)⁻¹ • (w j + (dtau j / dt) • u j - (dtau j / h j) • (F w j - F w (j - 1)))

theorem localDualTimeStep_def (dt : ℝ) (dtau h : ℤ → ℝ) (u : ℤ → E) (F : (ℤ → E) → ℤ → E)
    (w : ℤ → E) (j : ℤ) : localDualTimeStep dt dtau h u F w j = (1 + dtau j / dt)⁻¹ •
      (w j + (dtau j / dt) • u j - (dtau j / h j) • (F w j - F w (j - 1))) := by rfl

/-- At zero local pseudo-time step `dtau j = 0`, `localDualTimeStep` leaves `w j` unchanged. -/
@[simp, grind =] theorem localDualTimeStep_zero_dtau (dt : ℝ) {dtau : ℤ → ℝ} (h : ℤ → ℝ)
    (u : ℤ → E) (F : (ℤ → E) → ℤ → E) (w : ℤ → E) {j : ℤ} (h0 : dtau j = 0) :
    localDualTimeStep dt dtau h u F w j = w j := by rw [localDualTimeStep_def, h0]; simp

/-- Semi-implicit pseudo-time characterization of `localDualTimeStep` (`0 < dt`, `0 ≤ dtau j`). -/
theorem localDualTimeStep_eq_iff_semiImplicit {dt : ℝ} {dtau : ℤ → ℝ} (h : ℤ → ℝ) (u : ℤ → E)
    (F : (ℤ → E) → ℤ → E) (w : ℤ → E) {j : ℤ} (wNext : E) (hdt : 0 < dt) (hdtau : 0 ≤ dtau j) :
    wNext = localDualTimeStep dt dtau h u F w j ↔
      wNext = w j + (dtau j / dt) • (-wNext + u j) - (dtau j / h j) • (F w j - F w (j - 1)) := by
  have hden : 1 + dtau j / dt ≠ 0 := by linarith [div_nonneg hdtau hdt.le]
  rw [localDualTimeStep_def]; constructor <;> intro hEq
  · have hsmul := congrArg ((1 + dtau j / dt) • ·) hEq
    rw [smul_inv_smul₀ hden, add_smul, one_smul] at hsmul
    calc wNext = (wNext + (dtau j / dt) • wNext) - (dtau j / dt) • wNext := by abel
      _ = w j + (dtau j / dt) • (-wNext + u j) - (dtau j / h j) • (F w j - F w (j - 1)) := by
          rw [hsmul, smul_add, smul_neg]; abel
  · have hsmul : (1 + dtau j / dt) • wNext =
        w j + (dtau j / dt) • u j - (dtau j / h j) • (F w j - F w (j - 1)) := by
      rw [add_smul, one_smul]; nth_rw 1 [hEq]; rw [smul_add, smul_neg]; abel
    simpa [inv_smul_smul₀ hden] using congrArg ((1 + dtau j / dt)⁻¹ • ·) hsmul

/-- Scaled pseudo-time increment identity when `1 + dtau j / dt ≠ 0`. -/
theorem one_add_div_smul_localDualTimeStep_sub {dt : ℝ} {dtau : ℤ → ℝ} (h : ℤ → ℝ) (u : ℤ → E)
    (F : (ℤ → E) → ℤ → E) (w : ℤ → E) {j : ℤ} (hden : 1 + dtau j / dt ≠ 0) :
    (1 + dtau j / dt) • (localDualTimeStep dt dtau h u F w j - w j) =
      dtau j • implicitFVResidual dt h u F w j := by
  rw [localDualTimeStep_def, implicitFVResidual_def, smul_sub (1 + dtau j / dt),
    smul_inv_smul₀ hden, add_smul, one_smul, smul_sub (dtau j), smul_smul, smul_smul,
    ← div_eq_mul_inv, ← div_eq_mul_inv, smul_add, smul_neg]; abel

/-- Pseudo-time steady-state residual equivalence (`0 < dt`, `0 < dtau j`). -/
theorem localDualTimeStep_eq_self_iff_residual {dt : ℝ} {dtau : ℤ → ℝ} (h : ℤ → ℝ) (u : ℤ → E)
    (F : (ℤ → E) → ℤ → E) (w : ℤ → E) {j : ℤ} (hdt : 0 < dt) (hdtau : 0 < dtau j) :
    localDualTimeStep dt dtau h u F w j = w j ↔ implicitFVResidual dt h u F w j = 0 := by
  have hden : 1 + dtau j / dt ≠ 0 := by positivity
  rw [← sub_eq_zero, ← smul_eq_zero_iff_right hden,
    one_add_div_smul_localDualTimeStep_sub h u F w hden, smul_eq_zero_iff_right hdtau.ne']

/-- Pseudo-time steady-state fixed-point equivalence (`0 < dt`, `0 < dtau j`, `h j ≠ 0`). -/
theorem localDualTimeStep_eq_self_iff_nonuniformUpdate {dt : ℝ} {dtau h : ℤ → ℝ} (u : ℤ → E)
    (F : (ℤ → E) → ℤ → E) (w : ℤ → E) {j : ℤ} (hdt : 0 < dt) (hdtau : 0 < dtau j) (hj : h j ≠ 0) :
    localDualTimeStep dt dtau h u F w j = w j ↔ w j = nonuniformUpdate dt h u (F w) j := by
  rw [localDualTimeStep_eq_self_iff_residual h u F w hdt hdtau,
    implicitFVResidual_eq_zero_iff u F w hdt.ne' hj]

/-- Moving-grid local pseudo-time step on cell `j` from width `hOld j` to width `hNew j`. -/
noncomputable def movingLocalDualTimeStep (dt : ℝ) (dtau hOld hNew : ℤ → ℝ) (u : ℤ → E)
    (F : (ℤ → E) → ℤ → E) (w : ℤ → E) (j : ℤ) : E :=
  (1 + dtau j / dt)⁻¹ •
    (w j + (dtau j / dt) • ((hOld j / hNew j) • u j - (dt / hNew j) • (F w j - F w (j - 1))))

theorem movingLocalDualTimeStep_def (dt : ℝ) (dtau hOld hNew : ℤ → ℝ) (u : ℤ → E)
    (F : (ℤ → E) → ℤ → E) (w : ℤ → E) (j : ℤ) :
    movingLocalDualTimeStep dt dtau hOld hNew u F w j = (1 + dtau j / dt)⁻¹ •
      (w j + (dtau j / dt) • ((hOld j / hNew j) • u j - (dt / hNew j) • (F w j - F w (j - 1)))) :=
  by rfl

/-- Stationary-cell reduction (`dt ≠ 0`, `hNew j = hOld j ≠ 0`) of `movingLocalDualTimeStep`. -/
theorem movingLocalDualTimeStep_same_grid_eq {dt : ℝ} (dtau : ℤ → ℝ) {hOld hNew : ℤ → ℝ}
    (u : ℤ → E) (F : (ℤ → E) → ℤ → E) (w : ℤ → E) {j : ℤ} (hdt : dt ≠ 0) (hEq : hNew j = hOld j)
    (hne : hNew j ≠ 0) :
    movingLocalDualTimeStep dt dtau hOld hNew u F w j = localDualTimeStep dt dtau hNew u F w j := by
  rw [movingLocalDualTimeStep_def, localDualTimeStep_def, ← hEq, div_self hne, one_smul, smul_sub,
    smul_smul, show (dtau j / dt) * (dt / hNew j) = dtau j / hNew j by field_simp, add_sub_assoc]

/-- Scaled increment identity for `movingLocalDualTimeStep` (`dt ≠ 0`, `1 + dtau j / dt ≠ 0`). -/
theorem one_add_div_smul_movingLocalDualTimeStep_sub {dt : ℝ} {dtau : ℤ → ℝ} (hOld hNew : ℤ → ℝ)
    (u : ℤ → E) (F : (ℤ → E) → ℤ → E) (w : ℤ → E) {j : ℤ} (hdt : dt ≠ 0)
    (hden : 1 + dtau j / dt ≠ 0) :
    (1 + dtau j / dt) • (movingLocalDualTimeStep dt dtau hOld hNew u F w j - w j) =
      dtau j • movingImplicitFVResidual dt hOld hNew u F w j := by
  rw [movingLocalDualTimeStep_def, movingImplicitFVResidual_def, smul_sub (1 + dtau j / dt),
    smul_inv_smul₀ hden, add_smul, one_smul, smul_sub (dtau j / dt),
    smul_smul (dtau j / dt) (dt / hNew j),
    show (dtau j / dt) * (dt / hNew j) = dtau j / hNew j by field_simp,
    smul_sub (dtau j), smul_smul (dtau j) dt⁻¹, smul_smul (dtau j) (hNew j)⁻¹,
    ← div_eq_mul_inv, ← div_eq_mul_inv, smul_add, smul_neg]; abel

/-- Steady-state residual equivalence for `movingLocalDualTimeStep` (`0 < dt`, `0 < dtau j`). -/
theorem movingLocalDualTimeStep_eq_self_iff_residual {dt : ℝ} {dtau : ℤ → ℝ} (hOld hNew : ℤ → ℝ)
    (u : ℤ → E) (F : (ℤ → E) → ℤ → E) (w : ℤ → E) {j : ℤ} (hdt : 0 < dt) (hdtau : 0 < dtau j) :
    movingLocalDualTimeStep dt dtau hOld hNew u F w j = w j ↔
      movingImplicitFVResidual dt hOld hNew u F w j = 0 := by
  have hden : 1 + dtau j / dt ≠ 0 := by positivity
  rw [← sub_eq_zero, ← smul_eq_zero_iff_right hden,
    one_add_div_smul_movingLocalDualTimeStep_sub hOld hNew u F w hdt.ne' hden,
    smul_eq_zero_iff_right hdtau.ne']

/-- Steady-state fixed-point equivalence for `movingLocalDualTimeStep` (`0 < dt`, `0 < dtau j`,
`hNew j ≠ 0`). -/
theorem movingLocalDualTimeStep_eq_self_iff_movingGridUpdate {dt : ℝ} {dtau hOld hNew : ℤ → ℝ}
    (u : ℤ → E) (F : (ℤ → E) → ℤ → E) (w : ℤ → E) {j : ℤ} (hdt : 0 < dt) (hdtau : 0 < dtau j)
    (hj : hNew j ≠ 0) :
    movingLocalDualTimeStep dt dtau hOld hNew u F w j = w j ↔
      w j = movingGridUpdate dt hOld hNew u (F w) j := by
  rw [movingLocalDualTimeStep_eq_self_iff_residual hOld hNew u F w hdt hdtau,
    movingImplicitFVResidual_eq_zero_iff hOld u F w hdt.ne' hj]

end ResidualAndStep

/-! ### 2. Two-Part Flux-Bounded Dual-Time Solver and Conservation Restoration -/

section TwoPartConservation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Stationary-grid local pseudo-time neighborhood operator on `{k - 1, k, k + 1}`. -/
noncomputable def dualTimeNeighborhoodStep (dt : ℝ) (dtau h : ℤ → ℝ) (k : ℤ) (u : ℤ → E)
    (F : (ℤ → E) → ℤ → E) (w : ℤ → E) (j : ℤ) : E :=
  if j = k - 1 ∨ j = k ∨ j = k + 1 then localDualTimeStep dt dtau h u F w j else w j

theorem dualTimeNeighborhoodStep_def (dt : ℝ) (dtau h : ℤ → ℝ) (k : ℤ) (u : ℤ → E)
    (F : (ℤ → E) → ℤ → E) (w : ℤ → E) (j : ℤ) : dualTimeNeighborhoodStep dt dtau h k u F w j =
      if j = k - 1 ∨ j = k ∨ j = k + 1 then localDualTimeStep dt dtau h u F w j else w j := by rfl

@[simp, grind =] theorem dualTimeNeighborhoodStep_pred (dt : ℝ) (dtau h : ℤ → ℝ) (k : ℤ)
    (u : ℤ → E) (F : (ℤ → E) → ℤ → E) (w : ℤ → E) :
    dualTimeNeighborhoodStep dt dtau h k u F w (k - 1) =
      localDualTimeStep dt dtau h u F w (k - 1) := by simp [dualTimeNeighborhoodStep_def]

@[simp, grind =] theorem dualTimeNeighborhoodStep_center (dt : ℝ) (dtau h : ℤ → ℝ) (k : ℤ)
    (u : ℤ → E) (F : (ℤ → E) → ℤ → E) (w : ℤ → E) :
    dualTimeNeighborhoodStep dt dtau h k u F w k = localDualTimeStep dt dtau h u F w k := by
  simp [dualTimeNeighborhoodStep_def]

@[simp, grind =] theorem dualTimeNeighborhoodStep_succ (dt : ℝ) (dtau h : ℤ → ℝ) (k : ℤ)
    (u : ℤ → E) (F : (ℤ → E) → ℤ → E) (w : ℤ → E) :
    dualTimeNeighborhoodStep dt dtau h k u F w (k + 1) =
      localDualTimeStep dt dtau h u F w (k + 1) := by simp [dualTimeNeighborhoodStep_def]

@[grind =] theorem dualTimeNeighborhoodStep_outer (dt : ℝ) (dtau h : ℤ → ℝ) {k j : ℤ} (u : ℤ → E)
    (F : (ℤ → E) → ℤ → E) (w : ℤ → E) (hj1 : j ≠ k - 1) (hj2 : j ≠ k) (hj3 : j ≠ k + 1) :
    dualTimeNeighborhoodStep dt dtau h k u F w j = w j := by
  rw [dualTimeNeighborhoodStep_def, ite_eq_right_iff.mpr]; rintro (h1 | h2 | h3) <;> contradiction

/-- Moving-grid local pseudo-time neighborhood operator on `{k - 1, k, k + 1}`. -/
noncomputable def movingDualTimeNeighborhoodStep (dt : ℝ) (dtau hOld hNew : ℤ → ℝ) (k : ℤ)
    (u : ℤ → E) (F : (ℤ → E) → ℤ → E) (w : ℤ → E) (j : ℤ) : E :=
  if j = k - 1 ∨ j = k ∨ j = k + 1 then movingLocalDualTimeStep dt dtau hOld hNew u F w j else w j

theorem movingDualTimeNeighborhoodStep_def (dt : ℝ) (dtau hOld hNew : ℤ → ℝ) (k : ℤ) (u : ℤ → E)
    (F : (ℤ → E) → ℤ → E) (w : ℤ → E) (j : ℤ) :
    movingDualTimeNeighborhoodStep dt dtau hOld hNew k u F w j =
      if j = k - 1 ∨ j = k ∨ j = k + 1 then movingLocalDualTimeStep dt dtau hOld hNew u F w j
      else w j := by rfl

@[simp, grind =] theorem movingDualTimeNeighborhoodStep_pred (dt : ℝ) (dtau hOld hNew : ℤ → ℝ)
    (k : ℤ) (u : ℤ → E) (F : (ℤ → E) → ℤ → E) (w : ℤ → E) :
    movingDualTimeNeighborhoodStep dt dtau hOld hNew k u F w (k - 1) =
      movingLocalDualTimeStep dt dtau hOld hNew u F w (k - 1) := by
  simp [movingDualTimeNeighborhoodStep_def]

@[simp, grind =] theorem movingDualTimeNeighborhoodStep_center (dt : ℝ) (dtau hOld hNew : ℤ → ℝ)
    (k : ℤ) (u : ℤ → E) (F : (ℤ → E) → ℤ → E) (w : ℤ → E) :
    movingDualTimeNeighborhoodStep dt dtau hOld hNew k u F w k =
      movingLocalDualTimeStep dt dtau hOld hNew u F w k := by
  simp [movingDualTimeNeighborhoodStep_def]

@[simp, grind =] theorem movingDualTimeNeighborhoodStep_succ (dt : ℝ) (dtau hOld hNew : ℤ → ℝ)
    (k : ℤ) (u : ℤ → E) (F : (ℤ → E) → ℤ → E) (w : ℤ → E) :
    movingDualTimeNeighborhoodStep dt dtau hOld hNew k u F w (k + 1) =
      movingLocalDualTimeStep dt dtau hOld hNew u F w (k + 1) := by
  simp [movingDualTimeNeighborhoodStep_def]

@[grind =] theorem movingDualTimeNeighborhoodStep_outer (dt : ℝ) (dtau hOld hNew : ℤ → ℝ) {k j : ℤ}
    (u : ℤ → E) (F : (ℤ → E) → ℤ → E) (w : ℤ → E) (hj1 : j ≠ k - 1) (hj2 : j ≠ k)
    (hj3 : j ≠ k + 1) : movingDualTimeNeighborhoodStep dt dtau hOld hNew k u F w j = w j := by
  rw [movingDualTimeNeighborhoodStep_def, ite_eq_right_iff.mpr]
  rintro (h1 | h2 | h3) <;> contradiction

/-- Conservative flux-bounded reconstruction step on stationary cell widths `h`. -/
noncomputable def dualTimeFluxBoundedStep (dt : ℝ) (h : ℤ → ℝ) (k : ℤ) (fHat : ℤ → E → E → E)
    (uExp wStar : ℤ → E) (j : ℤ) : E :=
  nonuniformUpdate dt h uExp (fluxBoundedIndexedFlux k fHat uExp wStar) j

theorem dualTimeFluxBoundedStep_def (dt : ℝ) (h : ℤ → ℝ) (k : ℤ) (fHat : ℤ → E → E → E)
    (uExp wStar : ℤ → E) (j : ℤ) : dualTimeFluxBoundedStep dt h k fHat uExp wStar j =
      nonuniformUpdate dt h uExp (fluxBoundedIndexedFlux k fHat uExp wStar) j := by rfl

/-- Conservative flux-bounded reconstruction step on moving cell widths `hOld` to `hNew`. -/
noncomputable def movingDualTimeFluxBoundedStep (dt : ℝ) (hOld hNew : ℤ → ℝ) (k : ℤ)
    (fHat : ℤ → E → E → E) (uExp wStar : ℤ → E) (j : ℤ) : E :=
  movingGridUpdate dt hOld hNew uExp (fluxBoundedIndexedFlux k fHat uExp wStar) j

theorem movingDualTimeFluxBoundedStep_def (dt : ℝ) (hOld hNew : ℤ → ℝ) (k : ℤ)
    (fHat : ℤ → E → E → E) (uExp wStar : ℤ → E) (j : ℤ) :
    movingDualTimeFluxBoundedStep dt hOld hNew k fHat uExp wStar j =
      movingGridUpdate dt hOld hNew uExp (fluxBoundedIndexedFlux k fHat uExp wStar) j := by rfl

/-- Exact discrete conservation for `dualTimeFluxBoundedStep` over `[jMin, jMax]` enclosing
`[k - 1, k + 1]`, valid for any converged or finitely truncated `wStar : ℤ → E`. -/
theorem sum_Icc_smul_dualTimeFluxBoundedStep (dt : ℝ) {h : ℤ → ℝ} (k : ℤ) (fHat : ℤ → E → E → E)
    (uExp wStar : ℤ → E) {jMin jMax : ℤ} (hLo : jMin ≤ k - 1) (hHi : k + 1 ≤ jMax)
    (hh : ∀ j ∈ Finset.Icc jMin jMax, h j ≠ 0) :
    ∑ j ∈ Finset.Icc jMin jMax, h j • dualTimeFluxBoundedStep dt h k fHat uExp wStar j =
      (∑ j ∈ Finset.Icc jMin jMax, h j • uExp j) -
        dt • (fHat jMax (uExp jMax) (uExp (jMax + 1)) -
          fHat (jMin - 1) (uExp (jMin - 1)) (uExp jMin)) :=
  sum_Icc_smul_nonuniformUpdate_fluxBoundedIndexed dt k fHat uExp wStar (by omega) hLo hHi hh

/-- Exact discrete conservation for `movingDualTimeFluxBoundedStep` on moving or newly
created cells (`hOld k = 0`) over `[jMin, jMax]` enclosing `[k - 1, k + 1]`. -/
theorem sum_Icc_smul_movingDualTimeFluxBoundedStep (dt : ℝ) (hOld : ℤ → ℝ) {hNew : ℤ → ℝ} (k : ℤ)
    (fHat : ℤ → E → E → E) (uExp wStar : ℤ → E) {jMin jMax : ℤ} (hLo : jMin ≤ k - 1)
    (hHi : k + 1 ≤ jMax) (hh : ∀ j ∈ Finset.Icc jMin jMax, hNew j ≠ 0) :
    ∑ j ∈ Finset.Icc jMin jMax,
        hNew j • movingDualTimeFluxBoundedStep dt hOld hNew k fHat uExp wStar j =
      (∑ j ∈ Finset.Icc jMin jMax, hOld j • uExp j) -
        dt • (fHat jMax (uExp jMax) (uExp (jMax + 1)) -
          fHat (jMin - 1) (uExp (jMin - 1)) (uExp jMin)) :=
  sum_Icc_smul_movingGridUpdate_fluxBoundedIndexed dt hOld k fHat uExp wStar (by omega) hLo hHi hh

/-- Steady-state exactness: at a fixed point `wStar` of `dualTimeNeighborhoodStep`,
`dualTimeFluxBoundedStep` recovers `wStar` on `{k - 1, k, k + 1}` and explicit outer updates. -/
theorem dualTimeFluxBoundedStep_eq_of_fixedPoint {dt : ℝ} {dtau h : ℤ → ℝ} {k : ℤ}
    (fHat : ℤ → E → E → E) (uExp wStar : ℤ → E) (hdt : 0 < dt) (hdtau1 : 0 < dtau (k - 1))
    (hdtau2 : 0 < dtau k) (hdtau3 : 0 < dtau (k + 1)) (hh : ∀ j, h j ≠ 0)
    (hfp : dualTimeNeighborhoodStep dt dtau h k uExp (fluxBoundedIndexedFlux k fHat uExp) wStar =
      wStar) (j : ℤ) :
    dualTimeFluxBoundedStep dt h k fHat uExp wStar j =
      if j = k - 1 ∨ j = k ∨ j = k + 1 then wStar j
      else nonuniformUpdate dt h uExp (fun m ↦ fHat m (uExp m) (uExp (m + 1))) j := by
  rw [dualTimeFluxBoundedStep_def]; by_cases hj : j = k - 1 ∨ j = k ∨ j = k + 1
  · simp only [hj, ↓reduceIte]; have hstep := congrFun hfp j; rcases hj with rfl | rfl | rfl
    · exact ((localDualTimeStep_eq_self_iff_nonuniformUpdate uExp _ wStar hdt hdtau1
        (hh _)).mp (by rwa [dualTimeNeighborhoodStep_pred] at hstep)).symm
    · exact ((localDualTimeStep_eq_self_iff_nonuniformUpdate uExp _ wStar hdt hdtau2
        (hh _)).mp (by rwa [dualTimeNeighborhoodStep_center] at hstep)).symm
    · exact ((localDualTimeStep_eq_self_iff_nonuniformUpdate uExp _ wStar hdt hdtau3
        (hh _)).mp (by rwa [dualTimeNeighborhoodStep_succ] at hstep)).symm
  · simp only [hj, ↓reduceIte]; rw [nonuniformUpdate_def, nonuniformUpdate_def,
      fluxBoundedIndexedFlux_explicit_far fHat uExp wStar (by omega) (by omega),
      fluxBoundedIndexedFlux_explicit_far fHat uExp wStar (by omega) (by omega)]

/-- Separation witness: under local CFL-scaled pseudo-time steps on `singleSmallCellWidth`, one
`dualTimeNeighborhoodStep` violates mass conservation across `[-1, 1]`, whereas
`dualTimeFluxBoundedStep` restores exact conservation. -/
theorem exists_part1_dualTime_nonconservative :
    ∃ (dt h α : ℝ) (dtau : ℤ → ℝ) (fHat : ℝ → ℝ → ℝ) (uExp : ℤ → ℝ),
      0 < dt ∧ 0 < h ∧ 0 < α ∧ α < 1 ∧ (∀ j, 0 < dtau j) ∧
      let hGrid := singleSmallCellWidth h α 0
      let w1 := dualTimeNeighborhoodStep dt dtau hGrid 0 uExp
        (fluxBoundedInterfaceFlux 0 fHat uExp) uExp
      (∑ j ∈ Finset.Icc (-1 : ℤ) 1, hGrid j * w1 j) ≠
        (∑ j ∈ Finset.Icc (-1 : ℤ) 1, hGrid j * uExp j) -
          dt * (fHat (uExp 1) (uExp 2) - fHat (uExp (-2)) (uExp (-1))) ∧
      (∑ j ∈ Finset.Icc (-1 : ℤ) 1,
          hGrid j * dualTimeFluxBoundedStep dt hGrid 0 (fun _ ↦ fHat) uExp w1 j) =
        (∑ j ∈ Finset.Icc (-1 : ℤ) 1, hGrid j * uExp j) -
          dt * (fHat (uExp 1) (uExp 2) - fHat (uExp (-2)) (uExp (-1))) := by
  let h0 := singleSmallCellWidth 1 (1 / 2) 0
  let u0 : ℤ → ℝ := fun j ↦ if j = 0 then 1 else 0
  let w1 := dualTimeNeighborhoodStep 1 h0 h0 0 u0
    (fluxBoundedInterfaceFlux 0 (upwindAdvectionFlux 1) u0) u0
  refine ⟨1, 1, 1 / 2, h0, upwindAdvectionFlux 1, u0, one_pos, one_pos, by norm_num, by norm_num,
    fun j ↦ singleSmallCellWidth_pos one_pos (by norm_num) 0 j, ?_, ?_⟩
  · rw [show (Finset.Icc (-1 : ℤ) 1) = {-1, 0, 1} by decide]
    norm_num [h0, u0, w1, singleSmallCellWidth_def, dualTimeNeighborhoodStep_def,
      localDualTimeStep_def, fluxBoundedInterfaceFlux_def, upwindAdvectionFlux_def]
  · simpa only [smul_eq_mul, show (1 : ℤ) + 1 = 2 from rfl, show (-1 : ℤ) - 1 = -2 from rfl] using
      sum_Icc_smul_dualTimeFluxBoundedStep (E := ℝ) 1 (h := h0) 0 (fun _ ↦ upwindAdvectionFlux 1)
        u0 w1 (by decide : (-1 : ℤ) ≤ 0 - 1) (by decide : (0 : ℤ) + 1 ≤ 1)
        (fun j _ ↦ (singleSmallCellWidth_pos one_pos (by norm_num) 0 j).ne')

end TwoPartConservation

/-! ### 3. Pseudo-Time Contraction and Convergence on Small-Cell Linear Advection -/

section AdvectionConvergence

/-- Local dual-time iteration operator for small-cell flux-bounded upwind advection. -/
noncomputable def advectionDualTimeStep (c dt h α : ℝ) (dtau : ℤ → ℝ) (k : ℤ) (u w : ℤ → ℝ)
    (j : ℤ) : ℝ :=
  dualTimeNeighborhoodStep dt dtau (singleSmallCellWidth h α k) k u
    (fluxBoundedInterfaceFlux k (upwindAdvectionFlux c) u) w j

theorem advectionDualTimeStep_def (c dt h α : ℝ) (dtau : ℤ → ℝ) (k : ℤ) (u w : ℤ → ℝ) :
    advectionDualTimeStep c dt h α dtau k u w =
      dualTimeNeighborhoodStep dt dtau (singleSmallCellWidth h α k) k u
        (fluxBoundedInterfaceFlux k (upwindAdvectionFlux c) u) w := by rfl

private lemma localDualTimeStep_mayBerger_eq {c dt h α : ℝ} {dtau : ℤ → ℝ} (hh : 0 < h)
    (hα : 0 < α) (hdt : 0 < dt) {k j : ℤ} (hj : 0 ≤ dtau j) (u : ℤ → ℝ) :
    localDualTimeStep dt dtau (singleSmallCellWidth h α k) u
      (fluxBoundedInterfaceFlux k (upwindAdvectionFlux c) u)
      (mayBergerAdvectionStep c dt h α k u) j = mayBergerAdvectionStep c dt h α k u j := by
  rcases hj.eq_or_lt with h0 | hpos
  · exact localDualTimeStep_zero_dtau dt _ u _ _ h0.symm
  · exact (localDualTimeStep_eq_self_iff_nonuniformUpdate u _ _ hdt hpos
      (singleSmallCellWidth_pos hh hα k j).ne').mpr
      (mayBergerAdvectionStep_fixedPoint hh hα hdt.le k u j)

/-- `mayBergerAdvectionStep c dt h α k u` is fixed by `advectionDualTimeStep`. -/
theorem advectionDualTimeStep_mayBergerAdvectionStep {c dt h α : ℝ} {dtau : ℤ → ℝ} (hh : 0 < h)
    (hα : 0 < α) (hdt : 0 < dt) (k : ℤ) (u : ℤ → ℝ) (hdtau1 : 0 ≤ dtau (k - 1))
    (hdtau2 : 0 ≤ dtau k) (hdtau3 : 0 ≤ dtau (k + 1)) :
    advectionDualTimeStep c dt h α dtau k u (mayBergerAdvectionStep c dt h α k u) =
      mayBergerAdvectionStep c dt h α k u := by
  funext j; rw [advectionDualTimeStep_def]; by_cases hj : j = k - 1 ∨ j = k ∨ j = k + 1
  · rcases hj with rfl | rfl | rfl
    · rw [dualTimeNeighborhoodStep_pred]; exact localDualTimeStep_mayBerger_eq hh hα hdt hdtau1 u
    · rw [dualTimeNeighborhoodStep_center]; exact localDualTimeStep_mayBerger_eq hh hα hdt hdtau2 u
    · rw [dualTimeNeighborhoodStep_succ]; exact localDualTimeStep_mayBerger_eq hh hα hdt hdtau3 u
  · exact dualTimeNeighborhoodStep_outer dt dtau _ u _ _ (by omega) (by omega) (by omega)

private lemma sub_pred_step {c dt h α : ℝ} {dtau : ℤ → ℝ} (hc : 0 ≤ c) (hh : 0 < h) (hα : 0 < α)
    (hdt : 0 < dt) (k : ℤ) (hdtau1 : 0 ≤ dtau (k - 1)) (u w : ℤ → ℝ) :
    advectionDualTimeStep c dt h α dtau k u w (k - 1) -
        mayBergerAdvectionStep c dt h α k u (k - 1) =
      ((1 - c * dtau (k - 1) / h) / (1 + dtau (k - 1) / dt)) *
        (w (k - 1) - mayBergerAdvectionStep c dt h α k u (k - 1)) := by
  rw [advectionDualTimeStep_def, dualTimeNeighborhoodStep_pred]
  nth_rw 1 [← localDualTimeStep_mayBerger_eq hh hα hdt hdtau1 u]
  simp only [localDualTimeStep_def, smul_eq_mul, singleSmallCellWidth_ne h α (by omega : k - 1 ≠ k),
    fluxBoundedInterfaceFlux_inner_left, show k - 1 - 1 = k - 2 by omega,
    fluxBoundedInterfaceFlux_explicit_left, upwindAdvectionFlux_of_nonneg hc]; ring

private lemma sub_center_step {c dt h α : ℝ} {dtau : ℤ → ℝ} (hc : 0 ≤ c) (hh : 0 < h) (hα : 0 < α)
    (hdt : 0 < dt) (k : ℤ) (hdtau2 : 0 ≤ dtau k) (u w : ℤ → ℝ) :
    advectionDualTimeStep c dt h α dtau k u w k - mayBergerAdvectionStep c dt h α k u k =
      ((1 - c * dtau k / (α * h)) * (w k - mayBergerAdvectionStep c dt h α k u k) +
        (c * dtau k / (α * h)) * (w (k - 1) - mayBergerAdvectionStep c dt h α k u (k - 1))) /
        (1 + dtau k / dt) := by
  rw [advectionDualTimeStep_def, dualTimeNeighborhoodStep_center]
  nth_rw 1 [← localDualTimeStep_mayBerger_eq hh hα hdt hdtau2 u]
  simp only [localDualTimeStep_def, smul_eq_mul, singleSmallCellWidth_self,
    fluxBoundedInterfaceFlux_inner_right, fluxBoundedInterfaceFlux_inner_left,
    upwindAdvectionFlux_of_nonneg hc]; ring

private lemma sub_succ_step {c dt h α : ℝ} {dtau : ℤ → ℝ} (hc : 0 ≤ c) (hh : 0 < h) (hα : 0 < α)
    (hdt : 0 < dt) (k : ℤ) (hdtau3 : 0 ≤ dtau (k + 1)) (u w : ℤ → ℝ) :
    advectionDualTimeStep c dt h α dtau k u w (k + 1) -
        mayBergerAdvectionStep c dt h α k u (k + 1) =
      ((w (k + 1) - mayBergerAdvectionStep c dt h α k u (k + 1)) +
        (c * dtau (k + 1) / h) * (w k - mayBergerAdvectionStep c dt h α k u k)) /
        (1 + dtau (k + 1) / dt) := by
  rw [advectionDualTimeStep_def, dualTimeNeighborhoodStep_succ]
  nth_rw 1 [← localDualTimeStep_mayBerger_eq hh hα hdt hdtau3 u]
  simp only [localDualTimeStep_def, smul_eq_mul, singleSmallCellWidth_ne h α (by omega : k + 1 ≠ k),
    fluxBoundedInterfaceFlux_explicit_right, add_sub_cancel_right,
    fluxBoundedInterfaceFlux_inner_right, upwindAdvectionFlux_of_nonneg hc]; ring

/-- Iterate error recurrence at upstream neighbor `k - 1` when `0 ≤ c`. -/
theorem advectionDualTimeStep_iterate_sub_pred_of_nonneg {c dt h α : ℝ} {dtau : ℤ → ℝ}
    (hc : 0 ≤ c) (hh : 0 < h) (hα : 0 < α) (hdt : 0 < dt) (k : ℤ) (hdtau1 : 0 ≤ dtau (k - 1))
    (u w0 : ℤ → ℝ) (l : ℕ) :
    ((advectionDualTimeStep c dt h α dtau k u)^[l + 1] w0) (k - 1) -
        mayBergerAdvectionStep c dt h α k u (k - 1) =
      ((1 - c * dtau (k - 1) / h) / (1 + dtau (k - 1) / dt)) *
        (((advectionDualTimeStep c dt h α dtau k u)^[l] w0) (k - 1) -
          mayBergerAdvectionStep c dt h α k u (k - 1)) := by
  rw [Function.iterate_succ_apply']; exact sub_pred_step hc hh hα hdt k hdtau1 u _

/-- Iterate error recurrence at small cell `k` when `0 ≤ c`. -/
theorem advectionDualTimeStep_iterate_sub_center_of_nonneg {c dt h α : ℝ} {dtau : ℤ → ℝ}
    (hc : 0 ≤ c) (hh : 0 < h) (hα : 0 < α) (hdt : 0 < dt) (k : ℤ) (hdtau2 : 0 ≤ dtau k)
    (u w0 : ℤ → ℝ) (l : ℕ) :
    ((advectionDualTimeStep c dt h α dtau k u)^[l + 1] w0) k -
        mayBergerAdvectionStep c dt h α k u k =
      ((1 - c * dtau k / (α * h)) * (((advectionDualTimeStep c dt h α dtau k u)^[l] w0) k -
          mayBergerAdvectionStep c dt h α k u k) +
        (c * dtau k / (α * h)) * (((advectionDualTimeStep c dt h α dtau k u)^[l] w0) (k - 1) -
          mayBergerAdvectionStep c dt h α k u (k - 1))) / (1 + dtau k / dt) := by
  rw [Function.iterate_succ_apply']; exact sub_center_step hc hh hα hdt k hdtau2 u _

/-- Iterate error recurrence at downstream neighbor `k + 1` when `0 ≤ c`: face `k + 1` uses the
explicit flux `c * u (k + 1)`, giving diagonal factor `(1 + dtau (k + 1) / dt)⁻¹`. -/
theorem advectionDualTimeStep_iterate_sub_succ_of_nonneg {c dt h α : ℝ} {dtau : ℤ → ℝ}
    (hc : 0 ≤ c) (hh : 0 < h) (hα : 0 < α) (hdt : 0 < dt) (k : ℤ) (hdtau3 : 0 ≤ dtau (k + 1))
    (u w0 : ℤ → ℝ) (l : ℕ) :
    ((advectionDualTimeStep c dt h α dtau k u)^[l + 1] w0) (k + 1) -
        mayBergerAdvectionStep c dt h α k u (k + 1) =
      ((((advectionDualTimeStep c dt h α dtau k u)^[l] w0) (k + 1) -
          mayBergerAdvectionStep c dt h α k u (k + 1)) +
        (c * dtau (k + 1) / h) * (((advectionDualTimeStep c dt h α dtau k u)^[l] w0) k -
          mayBergerAdvectionStep c dt h α k u k)) / (1 + dtau (k + 1) / dt) := by
  rw [Function.iterate_succ_apply']; exact sub_succ_step hc hh hα hdt k hdtau3 u _

private lemma abs_pred_center_bounds {c dt h α B : ℝ} {dtau : ℤ → ℝ} {k : ℤ} (hc : 0 ≤ c)
    (hh : 0 < h) (hα : 0 < α) (hdt : 0 < dt) (hdtau1 : 0 < dtau (k - 1))
    (hq1 : c * dtau (k - 1) ≤ h) (hdtau2 : 0 < dtau k) (hq2 : c * dtau k ≤ α * h) {u w : ℤ → ℝ}
    (hB1 : |w (k - 1) - mayBergerAdvectionStep c dt h α k u (k - 1)| ≤ B)
    (hB2 : |w k - mayBergerAdvectionStep c dt h α k u k| ≤ B) :
    |advectionDualTimeStep c dt h α dtau k u w (k - 1) -
        mayBergerAdvectionStep c dt h α k u (k - 1)| ≤ (1 + dtau (k - 1) / dt)⁻¹ * B ∧
      |advectionDualTimeStep c dt h α dtau k u w k -
        mayBergerAdvectionStep c dt h α k u k| ≤ (1 + dtau k / dt)⁻¹ * B := by
  have hμ1 := div_pos hdtau1 hdt; have hμ2 := div_pos hdtau2 hdt
  have hq1_0 := div_nonneg (mul_nonneg hc hdtau1.le) hh.le; have hq1_1 := (div_le_one hh).mpr hq1
  have hq2_0 := div_nonneg (mul_nonneg hc hdtau2.le) (mul_pos hα hh).le
  have hq2_1 := (div_le_one (mul_pos hα hh)).mpr hq2
  refine ⟨?_, ?_⟩
  · rw [sub_pred_step hc hh hα hdt k hdtau1.le u w, abs_mul,
      abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
    have hle : (1 - c * dtau (k - 1) / h) / (1 + dtau (k - 1) / dt) ≤ (1 + dtau (k - 1) / dt)⁻¹ :=
      by rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr (by linarith : 0 < 1 + dtau (k - 1) / dt)]
    exact mul_le_mul hle hB1 (abs_nonneg _) (inv_nonneg.mpr (by linarith))
  · rw [sub_center_step hc hh hα hdt k hdtau2.le u w, abs_div,
      abs_of_pos (by linarith : 0 < 1 + dtau k / dt)]
    let uMB := mayBergerAdvectionStep c dt h α k u
    have hnum : |(1 - c * dtau k / (α * h)) * (w k - uMB k) +
        (c * dtau k / (α * h)) * (w (k - 1) - uMB (k - 1))| ≤ B :=
      calc _ ≤ |(1 - c * dtau k / (α * h)) * (w k - uMB k)| +
              |(c * dtau k / (α * h)) * (w (k - 1) - uMB (k - 1))| := abs_add_le _ _
        _ = (1 - c * dtau k / (α * h)) * |w k - uMB k| +
              (c * dtau k / (α * h)) * |w (k - 1) - uMB (k - 1)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hq2_0]
        _ ≤ B := by nlinarith
    simpa [div_eq_inv_mul] using div_le_div_of_nonneg_right hnum (by linarith : 0 ≤ 1 + dtau k / dt)

/-- Sub-unit background Courant (`c * dt < h`) unweighted three-cell max-norm contraction. -/
theorem advectionDualTimeStep_iterate_maxError_le_of_cfl {c dt h α : ℝ} {dtau : ℤ → ℝ} {k : ℤ}
    (hc : 0 ≤ c) (hh : 0 < h) (hα : 0 < α) (hdt : 0 < dt) (hcfl : c * dt < h)
    (hdtau1 : 0 < dtau (k - 1)) (hq1 : c * dtau (k - 1) ≤ h) (hdtau2 : 0 < dtau k)
    (hq2 : c * dtau k ≤ α * h) (hdtau3 : 0 < dtau (k + 1)) (u w0 : ℤ → ℝ) (l : ℕ) :
    let uMB := mayBergerAdvectionStep c dt h α k u
    let wl := (advectionDualTimeStep c dt h α dtau k u)^[l] w0
    let wl1 := (advectionDualTimeStep c dt h α dtau k u)^[l + 1] w0
    let r := max (1 + dtau (k - 1) / dt)⁻¹
      (max (1 + dtau k / dt)⁻¹ ((1 + c * dtau (k + 1) / h) / (1 + dtau (k + 1) / dt)))
    0 ≤ r ∧ r < 1 ∧
      max |wl1 (k - 1) - uMB (k - 1)| (max |wl1 k - uMB k| |wl1 (k + 1) - uMB (k + 1)|) ≤
        r * max |wl (k - 1) - uMB (k - 1)| (max |wl k - uMB k| |wl (k + 1) - uMB (k + 1)|) := by
  intro uMB w wl1 r
  rw [show wl1 = advectionDualTimeStep c dt h α dtau k u w from Function.iterate_succ_apply' _ l w0]
  have hμ1 := div_pos hdtau1 hdt; have hμ2 := div_pos hdtau2 hdt; have hμ3 := div_pos hdtau3 hdt
  have hq3_lt : c * dtau (k + 1) / h < dtau (k + 1) / dt :=
    (div_lt_div_iff₀ hh hdt).mpr (by nlinarith [mul_lt_mul_of_pos_right hcfl hdtau3])
  have hr0 : 0 ≤ r := le_trans (inv_nonneg.mpr (by linarith)) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (inv_lt_one_of_one_lt₀ (by linarith))
    (max_lt (inv_lt_one_of_one_lt₀ (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith)))
  let M := max |w (k - 1) - uMB (k - 1)| (max |w k - uMB k| |w (k + 1) - uMB (k + 1)|)
  have hM1 : |w (k - 1) - uMB (k - 1)| ≤ M := le_max_left _ _
  have hM2 : |w k - uMB k| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM3 : |w (k + 1) - uMB (k + 1)| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hM1
  obtain ⟨hb1, hb2⟩ := abs_pred_center_bounds hc hh hα hdt hdtau1 hq1 hdtau2 hq2 hM1 hM2
  refine ⟨hr0, hr1, max_le (le_trans hb1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0))
    (max_le (le_trans hb2 (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_max_right _ _)) hM0)) ?_)⟩
  have hq3_0 := div_nonneg (mul_nonneg hc hdtau3.le) hh.le
  rw [sub_succ_step hc hh hα hdt k hdtau3.le u w, abs_div,
    abs_of_pos (by linarith : 0 < 1 + dtau (k + 1) / dt)]
  have hnum : |(w (k + 1) - uMB (k + 1)) + (c * dtau (k + 1) / h) * (w k - uMB k)| ≤
      (1 + c * dtau (k + 1) / h) * M := by
    have := abs_add_le (w (k + 1) - uMB (k + 1)) ((c * dtau (k + 1) / h) * (w k - uMB k))
    rw [abs_mul, abs_of_nonneg hq3_0] at this; nlinarith
  calc _ ≤ ((1 + c * dtau (k + 1) / h) * M) / (1 + dtau (k + 1) / dt) :=
        div_le_div_of_nonneg_right hnum (by linarith)
    _ = ((1 + c * dtau (k + 1) / h) / (1 + dtau (k + 1) / dt)) * M := by ring
    _ ≤ r * M := mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hM0

private lemma weightedError_step_le {c dt h α : ℝ} {dtau : ℤ → ℝ} {k : ℤ} (hc : 0 ≤ c) (hh : 0 < h)
    (hα : 0 < α) (hdt : 0 < dt) (hdtau1 : 0 < dtau (k - 1)) (hq1 : c * dtau (k - 1) ≤ h)
    (hdtau2 : 0 < dtau k) (hq2 : c * dtau k ≤ α * h) (hdtau3 : 0 < dtau (k + 1)) (u w : ℤ → ℝ) :
    let uMB := mayBergerAdvectionStep c dt h α k u
    let wNext := advectionDualTimeStep c dt h α dtau k u w
    let η := (dtau (k + 1) / dt) / (2 * (1 + c * dtau (k + 1) / h))
    let rW := max (1 + dtau (k - 1) / dt)⁻¹
      (max (1 + dtau k / dt)⁻¹ ((1 + dtau (k + 1) / (2 * dt)) / (1 + dtau (k + 1) / dt)))
    0 < η ∧ 0 < rW ∧ rW < 1 ∧
      max |wNext (k - 1) - uMB (k - 1)|
          (max |wNext k - uMB k| (η * |wNext (k + 1) - uMB (k + 1)|)) ≤
        rW * max |w (k - 1) - uMB (k - 1)| (max |w k - uMB k| (η * |w (k + 1) - uMB (k + 1)|)) := by
  intro uMB wNext η rW
  have hμ1 := div_pos hdtau1 hdt; have hμ2 := div_pos hdtau2 hdt; have hμ3 := div_pos hdtau3 hdt
  have hq3_0 := div_nonneg (mul_nonneg hc hdtau3.le) hh.le
  have hη : 0 < η := div_pos hμ3 (by linarith)
  have hr0 : 0 < rW := lt_of_lt_of_le (inv_pos.mpr (by linarith)) (le_max_left _ _)
  have hhalf : dtau (k + 1) / (2 * dt) < dtau (k + 1) / dt := by
    have : dtau (k + 1) / (2 * dt) = (dtau (k + 1) / dt) / 2 := by ring
    linarith
  have hr1 : rW < 1 := max_lt (inv_lt_one_of_one_lt₀ (by linarith))
    (max_lt (inv_lt_one_of_one_lt₀ (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith)))
  let N := max |w (k - 1) - uMB (k - 1)| (max |w k - uMB k| (η * |w (k + 1) - uMB (k + 1)|))
  have hN1 : |w (k - 1) - uMB (k - 1)| ≤ N := le_max_left _ _
  have hN2 : |w k - uMB k| ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN3 : η * |w (k + 1) - uMB (k + 1)| ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hN0 : 0 ≤ N := le_trans (abs_nonneg _) hN1
  obtain ⟨hb1, hb2⟩ := abs_pred_center_bounds hc hh hα hdt hdtau1 hq1 hdtau2 hq2 hN1 hN2
  refine ⟨hη, hr0, hr1, max_le (le_trans hb1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0))
    (max_le (le_trans hb2 (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_max_right _ _)) hN0)) ?_)⟩
  rw [sub_succ_step hc hh hα hdt k hdtau3.le u w, abs_div,
    abs_of_pos (by linarith : 0 < 1 + dtau (k + 1) / dt), mul_div_assoc']
  have hηq : η * (c * dtau (k + 1) / h) ≤ dtau (k + 1) / (2 * dt) := by
    have hden3 : 1 + c * dtau (k + 1) / h ≠ 0 := by linarith
    have heq : η * (c * dtau (k + 1) / h) =
        (dtau (k + 1) / (2 * dt)) * ((c * dtau (k + 1) / h) / (1 + c * dtau (k + 1) / h)) := by
      dsimp only [η]; field_simp [hdt.ne', hh.ne', hden3]
    rw [heq]; exact mul_le_of_le_one_right (div_nonneg hdtau3.le (by positivity))
      ((div_le_one (by linarith)).mpr (by linarith))
  have hnum : η * |(w (k + 1) - uMB (k + 1)) + (c * dtau (k + 1) / h) * (w k - uMB k)| ≤
      (1 + dtau (k + 1) / (2 * dt)) * N := by
    have htri := mul_le_mul_of_nonneg_left
      (abs_add_le (w (k + 1) - uMB (k + 1)) ((c * dtau (k + 1) / h) * (w k - uMB k))) hη.le
    rw [abs_mul, abs_of_nonneg hq3_0] at htri
    nlinarith [mul_le_mul hηq hN2 (abs_nonneg _) (div_nonneg hdtau3.le (by positivity))]
  calc _ ≤ ((1 + dtau (k + 1) / (2 * dt)) * N) / (1 + dtau (k + 1) / dt) :=
        div_le_div_of_nonneg_right hnum (by linarith)
    _ = ((1 + dtau (k + 1) / (2 * dt)) / (1 + dtau (k + 1) / dt)) * N := by ring
    _ ≤ rW * N := mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hN0

/-- Unconditional `dt > 0` geometric contraction of the weighted three-cell error norm over `l`
pseudo-time iterations for `0 ≤ c`. -/
theorem advectionDualTimeStep_iterate_weightedError_le_of_nonneg {c dt h α : ℝ} {dtau : ℤ → ℝ}
    {k : ℤ} (hc : 0 ≤ c) (hh : 0 < h) (hα : 0 < α) (hdt : 0 < dt) (hdtau1 : 0 < dtau (k - 1))
    (hq1 : c * dtau (k - 1) ≤ h) (hdtau2 : 0 < dtau k) (hq2 : c * dtau k ≤ α * h)
    (hdtau3 : 0 < dtau (k + 1)) (u w0 : ℤ → ℝ) (l : ℕ) :
    let uMB := mayBergerAdvectionStep c dt h α k u
    let wl := (advectionDualTimeStep c dt h α dtau k u)^[l] w0
    let η := (dtau (k + 1) / dt) / (2 * (1 + c * dtau (k + 1) / h))
    let rW := max (1 + dtau (k - 1) / dt)⁻¹
      (max (1 + dtau k / dt)⁻¹ ((1 + dtau (k + 1) / (2 * dt)) / (1 + dtau (k + 1) / dt)))
    0 < η ∧ 0 < rW ∧ rW < 1 ∧
      max |wl (k - 1) - uMB (k - 1)| (max |wl k - uMB k| (η * |wl (k + 1) - uMB (k + 1)|)) ≤
        rW ^ l * max |w0 (k - 1) - uMB (k - 1)|
          (max |w0 k - uMB k| (η * |w0 (k + 1) - uMB (k + 1)|)) := by
  dsimp only
  obtain ⟨hη, hr0, hr1, _⟩ := weightedError_step_le hc hh hα hdt hdtau1 hq1 hdtau2 hq2 hdtau3 u w0
  refine ⟨hη, hr0, hr1, ?_⟩
  induction l with
  | zero => simp
  | succ l ih =>
    obtain ⟨_, _, _, hle⟩ := weightedError_step_le hc hh hα hdt hdtau1 hq1 hdtau2 hq2 hdtau3 u
      ((advectionDualTimeStep c dt h α dtau k u)^[l] w0)
    rw [Function.iterate_succ_apply']; refine le_trans hle ?_
    simpa only [pow_succ', mul_assoc] using mul_le_mul_of_nonneg_left ih hr0.le

/-- Unconditional `dt > 0` pseudo-time convergence on `{k - 1, k, k + 1}` for `0 ≤ c` from an
arbitrary initial guess `w0 : ℤ → ℝ`. -/
theorem tendsto_advectionDualTimeStep_of_nonneg {c dt h α : ℝ} {dtau : ℤ → ℝ} {k j : ℤ}
    (hc : 0 ≤ c) (hh : 0 < h) (hα : 0 < α) (hdt : 0 < dt) (hdtau1 : 0 < dtau (k - 1))
    (hq1 : c * dtau (k - 1) ≤ h) (hdtau2 : 0 < dtau k) (hq2 : c * dtau k ≤ α * h)
    (hdtau3 : 0 < dtau (k + 1)) (hj : j = k - 1 ∨ j = k ∨ j = k + 1) (u w0 : ℤ → ℝ) :
    Filter.Tendsto (fun l ↦ ((advectionDualTimeStep c dt h α dtau k u)^[l] w0) j)
      Filter.atTop (nhds (mayBergerAdvectionStep c dt h α k u j)) := by
  let uMB := mayBergerAdvectionStep c dt h α k u
  let η := (dtau (k + 1) / dt) / (2 * (1 + c * dtau (k + 1) / h))
  let rW := max (1 + dtau (k - 1) / dt)⁻¹
    (max (1 + dtau k / dt)⁻¹ ((1 + dtau (k + 1) / (2 * dt)) / (1 + dtau (k + 1) / dt)))
  let N0 := max |w0 (k - 1) - uMB (k - 1)| (max |w0 k - uMB k| (η * |w0 (k + 1) - uMB (k + 1)|))
  have hiter := fun l ↦ (advectionDualTimeStep_iterate_weightedError_le_of_nonneg hc hh hα hdt
    hdtau1 hq1 hdtau2 hq2 hdtau3 u w0 l).2.2.2
  obtain ⟨hη, hr0, hr1, _⟩ := weightedError_step_le hc hh hα hdt hdtau1 hq1 hdtau2 hq2 hdtau3 u w0
  have hpow : ∀ C : ℝ, Filter.Tendsto (fun l : ℕ ↦ rW ^ l * C) Filter.atTop (nhds 0) := fun C ↦ by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const C
  rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [Real.norm_eq_abs]
  rcases hj with rfl | rfl | rfl
  · exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun l ↦ le_trans (le_max_left _ _) (hiter l))
      (hpow N0)
  · exact squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun l ↦ le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hiter l)) (hpow N0)
  · refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun l ↦ ?_) (hpow (N0 / η))
    have hdiv := div_le_div_of_nonneg_right
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hiter l)) hη.le
    rwa [mul_div_cancel_left₀ _ hη.ne', mul_div_assoc] at hdiv

/-- Direct `dualTimeNeighborhoodStep` form of unconditional `dt > 0` pseudo-time convergence. -/
theorem tendsto_dualTimeNeighborhoodStep_mayBerger {c dt h α : ℝ} {dtau : ℤ → ℝ} {k j : ℤ}
    (hc : 0 ≤ c) (hh : 0 < h) (hα : 0 < α) (hdt : 0 < dt) (hdtau1 : 0 < dtau (k - 1))
    (hq1 : c * dtau (k - 1) ≤ h) (hdtau2 : 0 < dtau k) (hq2 : c * dtau k ≤ α * h)
    (hdtau3 : 0 < dtau (k + 1)) (hj : j = k - 1 ∨ j = k ∨ j = k + 1) (u w0 : ℤ → ℝ) :
    Filter.Tendsto
      (fun l ↦ ((dualTimeNeighborhoodStep dt dtau (singleSmallCellWidth h α k) k u
        (fluxBoundedInterfaceFlux k (upwindAdvectionFlux c) u))^[l] w0) j)
      Filter.atTop (nhds (mayBergerAdvectionStep c dt h α k u j)) :=
  tendsto_advectionDualTimeStep_of_nonneg hc hh hα hdt hdtau1 hq1 hdtau2 hq2 hdtau3 hj u w0

/-- Strict monotonicity of the pseudo-time damping factor `(1 + dtau / dt)⁻¹` (`0 < dt`,
`0 ≤ dtau₁ < dtau₂`). -/
theorem one_add_div_inv_lt_of_lt {dt dtau₁ dtau₂ : ℝ} (hdt : 0 < dt) (h1 : 0 ≤ dtau₁)
    (h12 : dtau₁ < dtau₂) : (1 + dtau₂ / dt)⁻¹ < (1 + dtau₁ / dt)⁻¹ :=
  inv_strictAnti₀ (by linarith [div_nonneg h1 hdt.le])
    (by linarith [div_lt_div_of_pos_right h12 hdt])

/-- Neighbor-cell damping comparison: for `0 < dt` and `0 ≤ α < 9 / 10`, local ratio `(9 / 10) * dt`
gives damping factor `10 / 19 < (1 + α)⁻¹`. -/
theorem local_damping_factor_lt_smallCell {dt α : ℝ} (hdt : 0 < dt) (hα0 : 0 ≤ α)
    (hα : α < 9 / 10) :
    (1 + ((9 / 10 : ℝ) * dt) / dt)⁻¹ = 10 / 19 ∧ (1 + (α * dt) / dt)⁻¹ = (1 + α)⁻¹ ∧
      (1 + ((9 / 10 : ℝ) * dt) / dt)⁻¹ < (1 + (α * dt) / dt)⁻¹ :=
  ⟨by field_simp [hdt.ne']; norm_num, by rw [mul_div_cancel_right₀ α hdt.ne'],
    one_add_div_inv_lt_of_lt hdt (mul_nonneg hα0 hdt.le) (mul_lt_mul_of_pos_right hα hdt)⟩

end AdvectionConvergence

end NumericalAnalysis.FiniteVolume
