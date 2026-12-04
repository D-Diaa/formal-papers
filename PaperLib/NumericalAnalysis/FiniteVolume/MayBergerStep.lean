module

public import PaperLib.NumericalAnalysis.FiniteVolume.NonuniformGrid

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flux-Bounded Explicit-Implicit Upwind Advection Solver

Closed-form triangular solver, fixed-point existence and uniqueness, exact weighted discrete mass
conservation, and small-cell-independent invariant-domain range preservation for the May–Berger
mixed explicit-implicit first-order upwind advection scheme on `singleSmallCellWidth` under
standard Lean axioms (S. May and M. J. Berger, *J. Sci. Comput.* 71 (2017), 919–943):

1. **First-order upwind advection flux** (`\label{def:fv-mbstep-upwind-flux}`,
   `\label{prop:fv-mbstep-upwind-properties}`): `upwindAdvectionFlux`, sign-branch evaluations,
   diagonal consistency, zero-speed vanishing, orientation reversal `upwindAdvectionFlux_neg`, and
   numerical-viscosity decomposition `upwindAdvectionFlux_eq_central_sub_viscosity`.
2. **May–Berger advection step** (`\label{def:fv-mbstep-solver}`,
   `\label{prop:fv-mbstep-cell-formulas}`): decoupled triangular solver `mayBergerAdvectionStep`
   at `c ≥ 0` and index-reflected extension `σ_k(j) = 2 * k - j` at `c < 0`, cell evaluations on
   `k - 1`, `k`, `k + 1`, and outer cells, zero-step identity, and constant-state preservation.
3. **Fixed-point existence, uniqueness, and discrete conservation**
   (`\label{thm:fv-mbstep-fixed-point-conservation}`): `mayBergerAdvectionStep_fixedPoint`,
   `eq_mayBergerAdvectionStep_of_fixedPoint`, `fixedPoint_iff_eq_mayBergerAdvectionStep`, and
   exact weighted conservation `sum_Icc_smul_mayBergerAdvectionStep` over `[jMin, jMax]`.
4. **Invariant-domain range preservation and sharpness**
   (`\label{thm:fv-mbstep-range-preservation}`): `mayBergerAdvectionStep_mem_Icc` under
   `dt * |c| ≤ h` for all `α > 0`, tiny-cell (`α = 10⁻⁷`) separation from explicit upwind
   `mayBergerAdvectionStep_smallCell_range_witness`, and Courant-bound necessity
   `exists_mayBergerAdvectionStep_not_mem_Icc_of_cfl_violated`.

## Main declarations

- `NumericalAnalysis.FiniteVolume`: `upwindAdvectionFlux`, `upwindAdvectionFlux_neg`,
  `upwindAdvectionFlux_eq_central_sub_viscosity`, `mayBergerAdvectionStep`,
  `mayBergerAdvectionStep_pred`, `mayBergerAdvectionStep_center`, `mayBergerAdvectionStep_succ`,
  `mayBergerAdvectionStep_outer`, `mayBergerAdvectionStep_zero_dt`,
  `mayBergerAdvectionStep_const`, `mayBergerAdvectionStep_fixedPoint`,
  `eq_mayBergerAdvectionStep_of_fixedPoint`, `fixedPoint_iff_eq_mayBergerAdvectionStep`,
  `sum_Icc_smul_mayBergerAdvectionStep`, `sum_Icc_smul_mayBergerAdvectionStep_eq_of_flux_eq`,
  `mayBergerAdvectionStep_mem_Icc`, `mayBergerAdvectionStep_smallCell_range_witness`,
  `exists_mayBergerAdvectionStep_not_mem_Icc_of_cfl_violated`.
-/

public section

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. First-Order Linear Advection Upwind Numerical Flux -/

section UpwindFlux

/-- First-order upwind numerical flux for scalar linear advection $u_t + c u_x = 0$:
returns $c u_L$ when $c \ge 0$ and $c u_R$ when $c < 0$. -/
noncomputable def upwindAdvectionFlux (c uL uR : ℝ) : ℝ :=
  if 0 ≤ c then c * uL else c * uR

theorem upwindAdvectionFlux_def (c uL uR : ℝ) :
    upwindAdvectionFlux c uL uR = if 0 ≤ c then c * uL else c * uR := by rfl

@[simp, grind =] theorem upwindAdvectionFlux_of_nonneg {c : ℝ} (hc : 0 ≤ c) (uL uR : ℝ) :
    upwindAdvectionFlux c uL uR = c * uL := by
  rw [upwindAdvectionFlux_def, ite_eq_left_iff.mpr fun h ↦ absurd hc h]

@[simp, grind =] theorem upwindAdvectionFlux_of_neg {c : ℝ} (hc : c < 0) (uL uR : ℝ) :
    upwindAdvectionFlux c uL uR = c * uR := by
  rw [upwindAdvectionFlux_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hc)]

@[simp, grind =] theorem upwindAdvectionFlux_self (c u : ℝ) :
    upwindAdvectionFlux c u u = c * u := by rw [upwindAdvectionFlux_def, ite_self]

/-- At zero advection speed $c = 0$, `upwindAdvectionFlux` vanishes identically. -/
theorem upwindAdvectionFlux_zero (uL uR : ℝ) : upwindAdvectionFlux 0 uL uR = 0 := by
  rw [upwindAdvectionFlux_of_nonneg le_rfl, zero_mul]

/-- Orientation-reversal symmetry: negating the wave speed swaps left and right states up to a
minus sign. -/
theorem upwindAdvectionFlux_neg (c uL uR : ℝ) :
    upwindAdvectionFlux (-c) uL uR = -upwindAdvectionFlux c uR uL := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [upwindAdvectionFlux_of_neg hc, upwindAdvectionFlux_of_nonneg (by linarith)]; ring
  · rw [neg_zero, upwindAdvectionFlux_zero, upwindAdvectionFlux_zero, neg_zero]
  · rw [upwindAdvectionFlux_of_nonneg hc.le, upwindAdvectionFlux_of_neg (by linarith)]; ring

/-- Numerical-viscosity decomposition of `upwindAdvectionFlux` into the central flux minus
upwind dissipation $\frac{1}{2}|c|(u_R - u_L)$. -/
theorem upwindAdvectionFlux_eq_central_sub_viscosity (c uL uR : ℝ) :
    upwindAdvectionFlux c uL uR = c * (uL + uR) / 2 - |c| * (uR - uL) / 2 := by
  by_cases hc : 0 ≤ c
  · rw [upwindAdvectionFlux_of_nonneg hc, abs_of_nonneg hc]; ring
  · have hlt : c < 0 := not_le.mp hc
    rw [upwindAdvectionFlux_of_neg hlt, abs_of_neg hlt]; ring

end UpwindFlux

/-! ### 2. May–Berger Mixed Explicit-Implicit Advection Step -/

section MayBergerStep

/-- Explicitly solved May–Berger mixed explicit-implicit upwind advection step on the
single-small-cell mesh centered at `k` with small-cell ratio `α` and background width `h`. For
`0 ≤ c`, cells `k - 1`, `k`, `k + 1` are evaluated in decoupled lower-triangular order while outer
cells use the explicit upwind formula; for `c < 0`, the update is defined by index reflection
`σ_k(j) = 2 * k - j` reducing to nonnegative speed `-c > 0`. -/
noncomputable def mayBergerAdvectionStep (c dt h α : ℝ) (k : ℤ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  if 0 ≤ c then
    let ν : ℝ := c * dt / h
    let uPred : ℝ := (u (k - 1) + ν * u (k - 2)) / (1 + ν)
    let uCenter : ℝ := (α * u k + ν * uPred) / (α + ν)
    if j = k - 1 then uPred
    else if j = k then uCenter
    else if j = k + 1 then (1 - ν) * u (k + 1) + ν * uCenter
    else (1 - ν) * u j + ν * u (j - 1)
  else
    let ν : ℝ := (-c) * dt / h
    let v : ℤ → ℝ := fun m ↦ u (2 * k - m)
    let vPred : ℝ := (v (k - 1) + ν * v (k - 2)) / (1 + ν)
    let vCenter : ℝ := (α * v k + ν * vPred) / (α + ν)
    let jRef : ℤ := 2 * k - j
    if jRef = k - 1 then vPred
    else if jRef = k then vCenter
    else if jRef = k + 1 then (1 - ν) * v (k + 1) + ν * vCenter
    else (1 - ν) * v jRef + ν * v (jRef - 1)

theorem mayBergerAdvectionStep_def (c dt h α : ℝ) (k : ℤ) (u : ℤ → ℝ) (j : ℤ) :
    mayBergerAdvectionStep c dt h α k u j =
      if 0 ≤ c then
        let ν : ℝ := c * dt / h
        let uPred : ℝ := (u (k - 1) + ν * u (k - 2)) / (1 + ν)
        let uCenter : ℝ := (α * u k + ν * uPred) / (α + ν)
        if j = k - 1 then uPred
        else if j = k then uCenter
        else if j = k + 1 then (1 - ν) * u (k + 1) + ν * uCenter
        else (1 - ν) * u j + ν * u (j - 1)
      else
        let ν : ℝ := (-c) * dt / h
        let v : ℤ → ℝ := fun m ↦ u (2 * k - m)
        let vPred : ℝ := (v (k - 1) + ν * v (k - 2)) / (1 + ν)
        let vCenter : ℝ := (α * v k + ν * vPred) / (α + ν)
        let jRef : ℤ := 2 * k - j
        if jRef = k - 1 then vPred
        else if jRef = k then vCenter
        else if jRef = k + 1 then (1 - ν) * v (k + 1) + ν * vCenter
        else (1 - ν) * v jRef + ν * v (jRef - 1) := by rfl

/-- Branch formula for `mayBergerAdvectionStep` when `0 ≤ c`. -/
theorem mayBergerAdvectionStep_of_nonneg {c : ℝ} (hc : 0 ≤ c) (dt h α : ℝ) (k : ℤ) (u : ℤ → ℝ)
    (j : ℤ) : mayBergerAdvectionStep c dt h α k u j =
      let ν : ℝ := c * dt / h
      let uPred : ℝ := (u (k - 1) + ν * u (k - 2)) / (1 + ν)
      let uCenter : ℝ := (α * u k + ν * uPred) / (α + ν)
      if j = k - 1 then uPred
      else if j = k then uCenter
      else if j = k + 1 then (1 - ν) * u (k + 1) + ν * uCenter
      else (1 - ν) * u j + ν * u (j - 1) := by
  rw [mayBergerAdvectionStep_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hc hnot]

/-- Index-reflection formula for `mayBergerAdvectionStep` when `c < 0`. -/
theorem mayBergerAdvectionStep_of_neg {c : ℝ} (hc : c < 0) (dt h α : ℝ) (k : ℤ) (u : ℤ → ℝ)
    (j : ℤ) : mayBergerAdvectionStep c dt h α k u j =
      mayBergerAdvectionStep (-c) dt h α k (fun m ↦ u (2 * k - m)) (2 * k - j) := by
  rw [mayBergerAdvectionStep_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (not_le.mpr hc),
    mayBergerAdvectionStep_of_nonneg (neg_pos.mpr hc).le]

/-- Closed-form evaluation at upstream neighbor `k - 1` when `0 ≤ c`. -/
theorem mayBergerAdvectionStep_pred_of_nonneg {c : ℝ} (hc : 0 ≤ c) (dt h α : ℝ) (k : ℤ)
    (u : ℤ → ℝ) : mayBergerAdvectionStep c dt h α k u (k - 1) =
      (u (k - 1) + (c * dt / h) * u (k - 2)) / (1 + c * dt / h) := by
  rw [mayBergerAdvectionStep_of_nonneg hc]; simp only [↓reduceIte]

/-- Closed-form evaluation at small cell `k` when `0 ≤ c`. -/
theorem mayBergerAdvectionStep_center_of_nonneg {c : ℝ} (hc : 0 ≤ c) (dt h α : ℝ) (k : ℤ)
    (u : ℤ → ℝ) : mayBergerAdvectionStep c dt h α k u k =
      (α * u k + (c * dt / h) * mayBergerAdvectionStep c dt h α k u (k - 1)) /
        (α + c * dt / h) := by
  rw [mayBergerAdvectionStep_pred_of_nonneg hc, mayBergerAdvectionStep_of_nonneg hc]
  simp only [show k ≠ k - 1 by omega, ↓reduceIte]

/-- Closed-form evaluation at downstream neighbor `k + 1` when `0 ≤ c`. -/
theorem mayBergerAdvectionStep_succ_of_nonneg {c : ℝ} (hc : 0 ≤ c) (dt h α : ℝ) (k : ℤ)
    (u : ℤ → ℝ) : mayBergerAdvectionStep c dt h α k u (k + 1) =
      (1 - c * dt / h) * u (k + 1) + (c * dt / h) * mayBergerAdvectionStep c dt h α k u k := by
  rw [mayBergerAdvectionStep_center_of_nonneg hc, mayBergerAdvectionStep_pred_of_nonneg hc,
    mayBergerAdvectionStep_of_nonneg hc]
  simp only [show k + 1 ≠ k - 1 by omega, show k + 1 ≠ k by omega, ↓reduceIte]

/-- Closed-form evaluation at outer explicit cells `j ≤ k - 2 ∨ k + 2 ≤ j` when `0 ≤ c`. -/
theorem mayBergerAdvectionStep_outer_of_nonneg {c : ℝ} (hc : 0 ≤ c) (dt h α : ℝ) {k j : ℤ}
    (hj : j ≤ k - 2 ∨ k + 2 ≤ j) (u : ℤ → ℝ) :
    mayBergerAdvectionStep c dt h α k u j = (1 - c * dt / h) * u j + (c * dt / h) * u (j - 1) := by
  rw [mayBergerAdvectionStep_of_nonneg hc]
  simp only [show j ≠ k - 1 by omega, show j ≠ k by omega, show j ≠ k + 1 by omega, ↓reduceIte]

/-- Closed-form evaluation at upstream neighbor `k + 1` when `c < 0`. -/
theorem mayBergerAdvectionStep_succ_of_neg {c : ℝ} (hc : c < 0) (dt h α : ℝ) (k : ℤ)
    (u : ℤ → ℝ) : mayBergerAdvectionStep c dt h α k u (k + 1) =
      (u (k + 1) + ((-c) * dt / h) * u (k + 2)) / (1 + (-c) * dt / h) := by
  rw [mayBergerAdvectionStep_of_neg hc, show 2 * k - (k + 1) = k - 1 by omega,
    mayBergerAdvectionStep_pred_of_nonneg (neg_pos.mpr hc).le,
    show 2 * k - (k - 1) = k + 1 by omega, show 2 * k - (k - 2) = k + 2 by omega]

/-- Closed-form evaluation at small cell `k` when `c < 0`. -/
theorem mayBergerAdvectionStep_center_of_neg {c : ℝ} (hc : c < 0) (dt h α : ℝ) (k : ℤ)
    (u : ℤ → ℝ) : mayBergerAdvectionStep c dt h α k u k =
      (α * u k + ((-c) * dt / h) * mayBergerAdvectionStep c dt h α k u (k + 1)) /
        (α + (-c) * dt / h) := by
  rw [mayBergerAdvectionStep_of_neg hc, mayBergerAdvectionStep_of_neg hc,
    show 2 * k - k = k by omega, show 2 * k - (k + 1) = k - 1 by omega,
    mayBergerAdvectionStep_center_of_nonneg (neg_pos.mpr hc).le, show 2 * k - k = k by omega]

/-- Closed-form evaluation at downstream neighbor `k - 1` when `c < 0`. -/
theorem mayBergerAdvectionStep_pred_of_neg {c : ℝ} (hc : c < 0) (dt h α : ℝ) (k : ℤ)
    (u : ℤ → ℝ) : mayBergerAdvectionStep c dt h α k u (k - 1) =
      (1 - (-c) * dt / h) * u (k - 1) +
        ((-c) * dt / h) * mayBergerAdvectionStep c dt h α k u k := by
  rw [mayBergerAdvectionStep_of_neg hc, mayBergerAdvectionStep_of_neg hc,
    show 2 * k - (k - 1) = k + 1 by omega, show 2 * k - k = k by omega,
    mayBergerAdvectionStep_succ_of_nonneg (neg_pos.mpr hc).le,
    show 2 * k - (k + 1) = k - 1 by omega]

/-- Closed-form evaluation at outer explicit cells `j ≤ k - 2 ∨ k + 2 ≤ j` when `c < 0`. -/
theorem mayBergerAdvectionStep_outer_of_neg {c : ℝ} (hc : c < 0) (dt h α : ℝ) {k j : ℤ}
    (hj : j ≤ k - 2 ∨ k + 2 ≤ j) (u : ℤ → ℝ) : mayBergerAdvectionStep c dt h α k u j =
      (1 - (-c) * dt / h) * u j + ((-c) * dt / h) * u (j + 1) := by
  rw [mayBergerAdvectionStep_of_neg hc,
    mayBergerAdvectionStep_outer_of_nonneg (neg_pos.mpr hc).le dt h α (by omega),
    show 2 * k - (2 * k - j) = j by omega, show 2 * k - (2 * k - j - 1) = j + 1 by omega]

/-- General closed-form evaluation at cell `k - 1` for arbitrary wave speed `c : ℝ`. -/
theorem mayBergerAdvectionStep_pred (c dt h α : ℝ) (k : ℤ) (u : ℤ → ℝ) :
    mayBergerAdvectionStep c dt h α k u (k - 1) =
      if 0 ≤ c then (u (k - 1) + (c * dt / h) * u (k - 2)) / (1 + c * dt / h)
      else (1 - (-c) * dt / h) * u (k - 1) +
        ((-c) * dt / h) * mayBergerAdvectionStep c dt h α k u k := by
  by_cases hc : 0 ≤ c
  · simp only [hc, ↓reduceIte, mayBergerAdvectionStep_pred_of_nonneg hc]
  · simp only [hc, ↓reduceIte, mayBergerAdvectionStep_pred_of_neg (not_le.mp hc)]

/-- General closed-form evaluation at small cell `k` for arbitrary wave speed `c : ℝ`. -/
theorem mayBergerAdvectionStep_center (c dt h α : ℝ) (k : ℤ) (u : ℤ → ℝ) :
    mayBergerAdvectionStep c dt h α k u k =
      (α * u k + (|c| * dt / h) * (if 0 ≤ c then mayBergerAdvectionStep c dt h α k u (k - 1)
         else mayBergerAdvectionStep c dt h α k u (k + 1))) / (α + |c| * dt / h) := by
  by_cases hc : 0 ≤ c
  · simp only [hc, ↓reduceIte, abs_of_nonneg hc, mayBergerAdvectionStep_center_of_nonneg hc]
  · have hlt : c < 0 := not_le.mp hc
    simp only [hc, ↓reduceIte, abs_of_neg hlt, mayBergerAdvectionStep_center_of_neg hlt]

/-- General closed-form evaluation at cell `k + 1` for arbitrary wave speed `c : ℝ`. -/
theorem mayBergerAdvectionStep_succ (c dt h α : ℝ) (k : ℤ) (u : ℤ → ℝ) :
    mayBergerAdvectionStep c dt h α k u (k + 1) =
      if 0 ≤ c then
        (1 - c * dt / h) * u (k + 1) + (c * dt / h) * mayBergerAdvectionStep c dt h α k u k
      else (u (k + 1) + ((-c) * dt / h) * u (k + 2)) / (1 + (-c) * dt / h) := by
  by_cases hc : 0 ≤ c
  · simp only [hc, ↓reduceIte, mayBergerAdvectionStep_succ_of_nonneg hc]
  · simp only [hc, ↓reduceIte, mayBergerAdvectionStep_succ_of_neg (not_le.mp hc)]

/-- Closed-form evaluation at outer cells `j ≤ k - 2 ∨ k + 2 ≤ j` via `upwindAdvectionFlux`. -/
theorem mayBergerAdvectionStep_outer (c dt h α : ℝ) {k j : ℤ} (hj : j ≤ k - 2 ∨ k + 2 ≤ j)
    (u : ℤ → ℝ) : mayBergerAdvectionStep c dt h α k u j =
      u j - (dt / h) *
        (upwindAdvectionFlux c (u j) (u (j + 1)) - upwindAdvectionFlux c (u (j - 1)) (u j)) := by
  by_cases hc : 0 ≤ c
  · rw [mayBergerAdvectionStep_outer_of_nonneg hc dt h α hj,
      upwindAdvectionFlux_of_nonneg hc, upwindAdvectionFlux_of_nonneg hc]; ring
  · have hlt : c < 0 := not_le.mp hc
    rw [mayBergerAdvectionStep_outer_of_neg hlt dt h α hj,
      upwindAdvectionFlux_of_neg hlt, upwindAdvectionFlux_of_neg hlt]; ring

private lemma mayBergerAdvectionStep_zero_dt_of_nonneg {c : ℝ} (hc : 0 ≤ c) (h : ℝ) {α : ℝ}
    (hα : α ≠ 0) (k : ℤ) (u : ℤ → ℝ) (j : ℤ) : mayBergerAdvectionStep c 0 h α k u j = u j := by
  rcases (by omega : j = k - 1 ∨ j = k ∨ j = k + 1 ∨ (j ≤ k - 2 ∨ k + 2 ≤ j)) with
    rfl | rfl | rfl | hj
  · rw [mayBergerAdvectionStep_pred_of_nonneg hc]; simp
  · rw [mayBergerAdvectionStep_center_of_nonneg hc]; simp [mul_div_cancel_left₀ _ hα]
  · rw [mayBergerAdvectionStep_succ_of_nonneg hc]; simp
  · rw [mayBergerAdvectionStep_outer_of_nonneg hc 0 h α hj]; simp

/-- At zero time step `dt = 0` (with `α ≠ 0`), `mayBergerAdvectionStep` leaves `u` unchanged. -/
@[simp, grind =] theorem mayBergerAdvectionStep_zero_dt (c h : ℝ) {α : ℝ} (hα : α ≠ 0) (k : ℤ)
    (u : ℤ → ℝ) (j : ℤ) : mayBergerAdvectionStep c 0 h α k u j = u j := by
  by_cases hc : 0 ≤ c
  · exact mayBergerAdvectionStep_zero_dt_of_nonneg hc h hα k u j
  · have hlt : c < 0 := not_le.mp hc
    rw [mayBergerAdvectionStep_of_neg hlt,
      mayBergerAdvectionStep_zero_dt_of_nonneg (neg_pos.mpr hlt).le h hα]; congr 1; omega

private lemma mayBergerAdvectionStep_const_of_nonneg {c dt h α : ℝ} (hc : 0 ≤ c) (hh : 0 < h)
    (hα : 0 < α) (hdt : 0 ≤ dt) (k : ℤ) (u0 : ℝ) (j : ℤ) :
    mayBergerAdvectionStep c dt h α k (fun _ ↦ u0) j = u0 := by
  have hν : 0 ≤ c * dt / h := div_nonneg (mul_nonneg hc hdt) hh.le
  have hden1 : 1 + c * dt / h ≠ 0 := by positivity
  have hden2 : α + c * dt / h ≠ 0 := by positivity
  rcases (by omega : j = k - 1 ∨ j = k ∨ j = k + 1 ∨ (j ≤ k - 2 ∨ k + 2 ≤ j)) with
    rfl | rfl | rfl | hj
  · rw [mayBergerAdvectionStep_pred_of_nonneg hc]; field_simp
  · rw [mayBergerAdvectionStep_center_of_nonneg hc, mayBergerAdvectionStep_pred_of_nonneg hc]
    field_simp
  · rw [mayBergerAdvectionStep_succ_of_nonneg hc, mayBergerAdvectionStep_center_of_nonneg hc,
      mayBergerAdvectionStep_pred_of_nonneg hc]; field_simp; ring
  · rw [mayBergerAdvectionStep_outer_of_nonneg hc dt h α hj]; ring

/-- Constant profiles are preserved by `mayBergerAdvectionStep` when `0 < h`, `0 < α`, `0 ≤ dt`. -/
theorem mayBergerAdvectionStep_const {c dt h α : ℝ} (hh : 0 < h) (hα : 0 < α) (hdt : 0 ≤ dt)
    (k : ℤ) (u0 : ℝ) (j : ℤ) : mayBergerAdvectionStep c dt h α k (fun _ ↦ u0) j = u0 := by
  by_cases hc : 0 ≤ c
  · exact mayBergerAdvectionStep_const_of_nonneg hc hh hα hdt k u0 j
  · have hlt : c < 0 := not_le.mp hc
    rw [mayBergerAdvectionStep_of_neg hlt]
    exact mayBergerAdvectionStep_const_of_nonneg (neg_pos.mpr hlt).le hh hα hdt k u0 (2 * k - j)

end MayBergerStep

/-! ### 3. Fixed-Point Existence, Uniqueness, and Exact Discrete Conservation -/

section FixedPoint

private lemma fluxBoundedInterfaceFlux_upwind_reflect (c : ℝ) (k : ℤ) (u v : ℤ → ℝ) (m : ℤ) :
    fluxBoundedInterfaceFlux k (upwindAdvectionFlux (-c)) (fun i ↦ u (2 * k - i))
        (fun i ↦ v (2 * k - i)) (2 * k - m - 1) =
      -fluxBoundedInterfaceFlux k (upwindAdvectionFlux c) u v m := by
  rw [fluxBoundedInterfaceFlux_def, fluxBoundedInterfaceFlux_def]
  have hm1 : 2 * k - (2 * k - m - 1) = m + 1 := by omega
  have hm2 : 2 * k - (2 * k - m - 1 + 1) = m := by omega
  by_cases hm : m = k - 1 ∨ m = k
  · have hcond : 2 * k - m - 1 = k - 1 ∨ 2 * k - m - 1 = k := by omega
    simp only [hm, hcond, ↓reduceIte, upwindAdvectionFlux_neg, hm1, hm2]
  · have hcond : ¬ (2 * k - m - 1 = k - 1 ∨ 2 * k - m - 1 = k) := by omega
    simp only [hm, hcond, ↓reduceIte, upwindAdvectionFlux_neg, hm1, hm2]

private lemma nonuniformUpdate_fluxBounded_upwind_reflect (c dt h α : ℝ) (k : ℤ) (u v : ℤ → ℝ)
    (j : ℤ) : nonuniformUpdate dt (singleSmallCellWidth h α k) (fun i ↦ u (2 * k - i))
        (fluxBoundedInterfaceFlux k (upwindAdvectionFlux (-c))
          (fun i ↦ u (2 * k - i)) (fun i ↦ v (2 * k - i))) (2 * k - j) =
      nonuniformUpdate dt (singleSmallCellWidth h α k) u
        (fluxBoundedInterfaceFlux k (upwindAdvectionFlux c) u v) j := by
  rw [nonuniformUpdate_def, nonuniformUpdate_def, smul_eq_mul, smul_eq_mul]
  have hw : singleSmallCellWidth h α k (2 * k - j) = singleSmallCellWidth h α k j := by
    rw [singleSmallCellWidth_def, singleSmallCellWidth_def]; exact if_congr (by omega) rfl rfl
  have hf1 : fluxBoundedInterfaceFlux k (upwindAdvectionFlux (-c))
      (fun i ↦ u (2 * k - i)) (fun i ↦ v (2 * k - i)) (2 * k - j) =
      -fluxBoundedInterfaceFlux k (upwindAdvectionFlux c) u v (j - 1) := by
    have h := fluxBoundedInterfaceFlux_upwind_reflect c k u v (j - 1)
    rwa [show 2 * k - (j - 1) - 1 = 2 * k - j by omega] at h
  rw [hw, hf1, fluxBoundedInterfaceFlux_upwind_reflect c k u v j,
    show 2 * k - (2 * k - j) = j by omega]; ring

private lemma mayBergerAdvectionStep_fixedPoint_of_nonneg {c dt h α : ℝ} (hc : 0 ≤ c) (hh : 0 < h)
    (hα : 0 < α) (hdt : 0 ≤ dt) (k : ℤ) (u : ℤ → ℝ) (j : ℤ) :
    mayBergerAdvectionStep c dt h α k u j =
      nonuniformUpdate dt (singleSmallCellWidth h α k) u
        (fluxBoundedInterfaceFlux k (upwindAdvectionFlux c) u
          (mayBergerAdvectionStep c dt h α k u)) j := by
  have hν : 0 ≤ c * dt / h := div_nonneg (mul_nonneg hc hdt) hh.le
  have hden1 : 1 + c * dt / h ≠ 0 := by positivity
  have hden2 : α + c * dt / h ≠ 0 := by positivity
  rcases (by omega : j = k - 1 ∨ j = k ∨ j = k + 1 ∨ (j ≤ k - 2 ∨ k + 2 ≤ j)) with
    rfl | rfl | rfl | hj
  · rw [nonuniformUpdate_fluxBounded_pred, smul_eq_mul,
      singleSmallCellWidth_ne h α (by omega : k - 1 ≠ k),
      upwindAdvectionFlux_of_nonneg hc, upwindAdvectionFlux_of_nonneg hc,
      mayBergerAdvectionStep_pred_of_nonneg hc]; field_simp [hh.ne']; ring
  · rw [nonuniformUpdate_fluxBounded_center, smul_eq_mul, singleSmallCellWidth_self,
      upwindAdvectionFlux_of_nonneg hc, upwindAdvectionFlux_of_nonneg hc,
      mayBergerAdvectionStep_center_of_nonneg hc]; field_simp [hh.ne', hα.ne']; ring
  · rw [nonuniformUpdate_fluxBounded_succ, smul_eq_mul,
      singleSmallCellWidth_ne h α (by omega : k + 1 ≠ k),
      upwindAdvectionFlux_of_nonneg hc, upwindAdvectionFlux_of_nonneg hc,
      mayBergerAdvectionStep_succ_of_nonneg hc]; field_simp [hh.ne']; ring
  · rw [nonuniformUpdate_def, smul_eq_mul, singleSmallCellWidth_ne h α (by omega),
      fluxBoundedInterfaceFlux_explicit_far _ _ _ (by omega) (by omega),
      fluxBoundedInterfaceFlux_explicit_far _ _ _ (by omega) (by omega),
      upwindAdvectionFlux_of_nonneg hc, upwindAdvectionFlux_of_nonneg hc,
      mayBergerAdvectionStep_outer_of_nonneg hc dt h α hj]; ring

/-- Fixed-point existence: for `h > 0`, `α > 0`, and `dt ≥ 0`, `mayBergerAdvectionStep` solves the
flux-bounded mixed explicit-implicit upwind finite-volume system on `singleSmallCellWidth h α k`. -/
theorem mayBergerAdvectionStep_fixedPoint {c dt h α : ℝ} (hh : 0 < h) (hα : 0 < α) (hdt : 0 ≤ dt)
    (k : ℤ) (u : ℤ → ℝ) (j : ℤ) : mayBergerAdvectionStep c dt h α k u j =
      nonuniformUpdate dt (singleSmallCellWidth h α k) u
        (fluxBoundedInterfaceFlux k (upwindAdvectionFlux c) u
          (mayBergerAdvectionStep c dt h α k u)) j := by
  by_cases hc : 0 ≤ c
  · exact mayBergerAdvectionStep_fixedPoint_of_nonneg hc hh hα hdt k u j
  · have hlt : c < 0 := not_le.mp hc
    have href : (fun i ↦ mayBergerAdvectionStep c dt h α k u (2 * k - i)) =
        mayBergerAdvectionStep (-c) dt h α k (fun m ↦ u (2 * k - m)) := by
      funext i; rw [mayBergerAdvectionStep_of_neg hlt, show 2 * k - (2 * k - i) = i by omega]
    rw [mayBergerAdvectionStep_of_neg hlt,
      mayBergerAdvectionStep_fixedPoint_of_nonneg (neg_pos.mpr hlt).le hh hα hdt k
        (fun m ↦ u (2 * k - m)) (2 * k - j), ← href]
    exact nonuniformUpdate_fluxBounded_upwind_reflect c dt h α k u
      (mayBergerAdvectionStep c dt h α k u) j

private lemma eq_mayBergerAdvectionStep_of_fixedPoint_of_nonneg {c dt h α : ℝ} (hc : 0 ≤ c)
    (hh : 0 < h) (hα : 0 < α) (hdt : 0 ≤ dt) {k : ℤ} {u v : ℤ → ℝ}
    (hv : ∀ j : ℤ, v j = nonuniformUpdate dt (singleSmallCellWidth h α k) u
      (fluxBoundedInterfaceFlux k (upwindAdvectionFlux c) u v) j) :
    v = mayBergerAdvectionStep c dt h α k u := by
  have hν : 0 ≤ c * dt / h := div_nonneg (mul_nonneg hc hdt) hh.le
  have hden1 : 1 + c * dt / h ≠ 0 := by positivity
  have hden2 : α + c * dt / h ≠ 0 := by positivity
  have hpred : v (k - 1) = mayBergerAdvectionStep c dt h α k u (k - 1) := by
    have hEq := hv (k - 1)
    rw [nonuniformUpdate_fluxBounded_pred, smul_eq_mul,
      singleSmallCellWidth_ne h α (by omega : k - 1 ≠ k),
      upwindAdvectionFlux_of_nonneg hc, upwindAdvectionFlux_of_nonneg hc] at hEq
    rw [mayBergerAdvectionStep_pred_of_nonneg hc]; apply mul_left_cancel₀ hden1
    calc (1 + c * dt / h) * v (k - 1) = v (k - 1) + (c * dt / h) * v (k - 1) := by ring
      _ = (u (k - 1) - (dt / h) * (c * v (k - 1) - c * u (k - 2))) +
            (c * dt / h) * v (k - 1) := by nth_rw 1 [hEq]
      _ = u (k - 1) + (c * dt / h) * u (k - 2) := by ring
      _ = (1 + c * dt / h) * ((u (k - 1) + (c * dt / h) * u (k - 2)) / (1 + c * dt / h)) := by
          field_simp
  have hcenter : v k = mayBergerAdvectionStep c dt h α k u k := by
    have hEq := hv k
    rw [nonuniformUpdate_fluxBounded_center, smul_eq_mul, singleSmallCellWidth_self,
      upwindAdvectionFlux_of_nonneg hc, upwindAdvectionFlux_of_nonneg hc, hpred] at hEq
    rw [mayBergerAdvectionStep_center_of_nonneg hc]; apply mul_left_cancel₀ hden2
    calc (α + c * dt / h) * v k = α * v k + (c * dt / h) * v k := by ring
      _ = α * (u k - (dt / (α * h)) *
            (c * v k - c * mayBergerAdvectionStep c dt h α k u (k - 1))) +
            (c * dt / h) * v k := by nth_rw 1 [hEq]
      _ = α * u k + (c * dt / h) * mayBergerAdvectionStep c dt h α k u (k - 1) := by
          field_simp [hα.ne', hh.ne']; ring
      _ = (α + c * dt / h) * ((α * u k +
            (c * dt / h) * mayBergerAdvectionStep c dt h α k u (k - 1)) / (α + c * dt / h)) := by
          field_simp
  funext j
  rcases (by omega : j = k - 1 ∨ j = k ∨ j = k + 1 ∨ (j ≤ k - 2 ∨ k + 2 ≤ j)) with
    rfl | rfl | rfl | hj
  · exact hpred
  · exact hcenter
  · have hEq := hv (k + 1)
    rw [nonuniformUpdate_fluxBounded_succ, smul_eq_mul,
      singleSmallCellWidth_ne h α (by omega : k + 1 ≠ k),
      upwindAdvectionFlux_of_nonneg hc, upwindAdvectionFlux_of_nonneg hc, hcenter] at hEq
    rw [mayBergerAdvectionStep_succ_of_nonneg hc, hEq]; ring
  · have hEq := hv j
    rw [nonuniformUpdate_def, smul_eq_mul, singleSmallCellWidth_ne h α (by omega),
      fluxBoundedInterfaceFlux_explicit_far _ _ _ (by omega) (by omega),
      fluxBoundedInterfaceFlux_explicit_far _ _ _ (by omega) (by omega),
      upwindAdvectionFlux_of_nonneg hc, upwindAdvectionFlux_of_nonneg hc] at hEq
    rw [mayBergerAdvectionStep_outer_of_nonneg hc dt h α hj, hEq]; ring

/-- Fixed-point uniqueness: for `h > 0`, `α > 0`, and `dt ≥ 0`, any solution `v` to the
flux-bounded mixed explicit-implicit upwind system coincides with `mayBergerAdvectionStep`. -/
theorem eq_mayBergerAdvectionStep_of_fixedPoint {c dt h α : ℝ} (hh : 0 < h) (hα : 0 < α)
    (hdt : 0 ≤ dt) {k : ℤ} {u v : ℤ → ℝ}
    (hv : ∀ j : ℤ, v j = nonuniformUpdate dt (singleSmallCellWidth h α k) u
      (fluxBoundedInterfaceFlux k (upwindAdvectionFlux c) u v) j) :
    v = mayBergerAdvectionStep c dt h α k u := by
  by_cases hc : 0 ≤ c
  · exact eq_mayBergerAdvectionStep_of_fixedPoint_of_nonneg hc hh hα hdt hv
  · have hlt : c < 0 := not_le.mp hc
    let v' : ℤ → ℝ := fun m ↦ v (2 * k - m)
    let u' : ℤ → ℝ := fun m ↦ u (2 * k - m)
    have hv' : ∀ m : ℤ, v' m = nonuniformUpdate dt (singleSmallCellWidth h α k) u'
        (fluxBoundedInterfaceFlux k (upwindAdvectionFlux (-c)) u' v') m := fun m ↦ by
      have hsub : (fun i ↦ v' (2 * k - i)) = v := by
        funext i; dsimp only [v']; rw [show 2 * k - (2 * k - i) = i by omega]
      have hsubu : (fun i ↦ u' (2 * k - i)) = u := by
        funext i; dsimp only [u']; rw [show 2 * k - (2 * k - i) = i by omega]
      have hrefl := nonuniformUpdate_fluxBounded_upwind_reflect (-c) dt h α k u' v' m
      simp only [neg_neg, hsub, hsubu] at hrefl; rw [← hrefl]; exact hv (2 * k - m)
    have heq :=
      eq_mayBergerAdvectionStep_of_fixedPoint_of_nonneg (neg_pos.mpr hlt).le hh hα hdt hv'
    funext j; have hval := congrFun heq (2 * k - j); dsimp only [v', u'] at hval
    rw [show 2 * k - (2 * k - j) = j by omega] at hval; rw [hval, mayBergerAdvectionStep_of_neg hlt]

/-- Complete characterization of the flux-bounded implicit upwind fixed-point equation for
`h > 0`, `α > 0`, and `dt ≥ 0`. -/
theorem fixedPoint_iff_eq_mayBergerAdvectionStep {c dt h α : ℝ} (hh : 0 < h) (hα : 0 < α)
    (hdt : 0 ≤ dt) {k : ℤ} {u v : ℤ → ℝ} :
    (∀ j : ℤ, v j = nonuniformUpdate dt (singleSmallCellWidth h α k) u
        (fluxBoundedInterfaceFlux k (upwindAdvectionFlux c) u v) j) ↔
      v = mayBergerAdvectionStep c dt h α k u :=
  ⟨eq_mayBergerAdvectionStep_of_fixedPoint hh hα hdt,
    fun h j ↦ h ▸ mayBergerAdvectionStep_fixedPoint hh hα hdt k u j⟩

/-- Exact weighted discrete mass conservation for `mayBergerAdvectionStep` over any integer
interval `[jMin, jMax]` enclosing `[k - 1, k + 1]` for `0 < h`, `0 < α`, and `0 ≤ dt`. -/
theorem sum_Icc_smul_mayBergerAdvectionStep {c dt h α : ℝ} (hh : 0 < h) (hα : 0 < α) (hdt : 0 ≤ dt)
    (k : ℤ) (u : ℤ → ℝ) {jMin jMax : ℤ} (hLo : jMin ≤ k - 1) (hHi : k + 1 ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax,
        singleSmallCellWidth h α k j • mayBergerAdvectionStep c dt h α k u j =
      (∑ j ∈ Finset.Icc jMin jMax, singleSmallCellWidth h α k j • u j) -
        dt • (upwindAdvectionFlux c (u jMax) (u (jMax + 1)) -
          upwindAdvectionFlux c (u (jMin - 1)) (u jMin)) := by
  have hne : ∀ j ∈ Finset.Icc jMin jMax, singleSmallCellWidth h α k j ≠ 0 :=
    fun j _ ↦ (singleSmallCellWidth_pos hh hα k j).ne'
  calc ∑ j ∈ Finset.Icc jMin jMax,
        singleSmallCellWidth h α k j • mayBergerAdvectionStep c dt h α k u j
      = ∑ j ∈ Finset.Icc jMin jMax, singleSmallCellWidth h α k j •
          nonuniformUpdate dt (singleSmallCellWidth h α k) u
            (fluxBoundedInterfaceFlux k (upwindAdvectionFlux c) u
              (mayBergerAdvectionStep c dt h α k u)) j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← mayBergerAdvectionStep_fixedPoint hh hα hdt k u j]
    _ = (∑ j ∈ Finset.Icc jMin jMax, singleSmallCellWidth h α k j • u j) -
          dt • (upwindAdvectionFlux c (u jMax) (u (jMax + 1)) -
            upwindAdvectionFlux c (u (jMin - 1)) (u jMin)) :=
        sum_Icc_smul_nonuniformUpdate_fluxBounded dt k (upwindAdvectionFlux c) u
          (mayBergerAdvectionStep c dt h α k u) (by omega) hLo hHi hne

/-- Total weighted discrete mass is conserved identically by `mayBergerAdvectionStep` over
`[jMin, jMax]` enclosing `[k - 1, k + 1]` whenever the explicit boundary upwind fluxes agree. -/
theorem sum_Icc_smul_mayBergerAdvectionStep_eq_of_flux_eq {c dt h α : ℝ} (hh : 0 < h) (hα : 0 < α)
    (hdt : 0 ≤ dt) (k : ℤ) (u : ℤ → ℝ) {jMin jMax : ℤ} (hLo : jMin ≤ k - 1) (hHi : k + 1 ≤ jMax)
    (hF : upwindAdvectionFlux c (u jMax) (u (jMax + 1)) =
      upwindAdvectionFlux c (u (jMin - 1)) (u jMin)) :
    ∑ j ∈ Finset.Icc jMin jMax,
        singleSmallCellWidth h α k j • mayBergerAdvectionStep c dt h α k u j =
      ∑ j ∈ Finset.Icc jMin jMax, singleSmallCellWidth h α k j • u j := by
  rw [sum_Icc_smul_mayBergerAdvectionStep hh hα hdt k u hLo hHi, hF, sub_self, smul_zero, sub_zero]

end FixedPoint

/-! ### 4. Invariant-Domain Range Preservation and Non-Vacuity -/

section RangePreservation

private lemma cfl_courant_bounds {c dt h : ℝ} (hc : 0 ≤ c) (hh : 0 < h) (hdt : 0 ≤ dt)
    (hcfl : dt * |c| ≤ h) : 0 ≤ c * dt / h ∧ c * dt / h ≤ 1 :=
  ⟨div_nonneg (mul_nonneg hc hdt) hh.le,
    (div_le_one hh).mpr (by rwa [mul_comm c dt, ← abs_of_nonneg hc])⟩

private lemma mem_Icc_convex_comb {a b w m M : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (ha : a ∈ Set.Icc m M) (hb : b ∈ Set.Icc m M) : (1 - w) * a + w * b ∈ Set.Icc m M :=
  ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.2, hb.2]⟩

private lemma mem_Icc_weighted_div {a b p q m M : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (ha : a ∈ Set.Icc m M) (hb : b ∈ Set.Icc m M) : (p * a + q * b) / (p + q) ∈ Set.Icc m M :=
  ⟨(le_div_iff₀ (by linarith)).mpr (by nlinarith [ha.1, hb.1]),
    (div_le_iff₀ (by linarith)).mpr (by nlinarith [ha.2, hb.2])⟩

private lemma mayBergerAdvectionStep_mem_Icc_of_nonneg {c dt h α m M : ℝ} (hc : 0 ≤ c) (hh : 0 < h)
    (hα : 0 < α) (hdt : 0 ≤ dt) (hcfl : dt * |c| ≤ h) {k : ℤ} {u : ℤ → ℝ}
    (hu : ∀ j : ℤ, u j ∈ Set.Icc m M) (j : ℤ) :
    mayBergerAdvectionStep c dt h α k u j ∈ Set.Icc m M := by
  obtain ⟨hν0, hν1⟩ := cfl_courant_bounds hc hh hdt hcfl
  have hpred : mayBergerAdvectionStep c dt h α k u (k - 1) ∈ Set.Icc m M := by
    rw [mayBergerAdvectionStep_pred_of_nonneg hc, show u (k - 1) + (c * dt / h) * u (k - 2) =
      1 * u (k - 1) + (c * dt / h) * u (k - 2) by ring]
    exact mem_Icc_weighted_div one_pos hν0 (hu (k - 1)) (hu (k - 2))
  have hcenter : mayBergerAdvectionStep c dt h α k u k ∈ Set.Icc m M := by
    rw [mayBergerAdvectionStep_center_of_nonneg hc]
    exact mem_Icc_weighted_div hα hν0 (hu k) hpred
  rcases (by omega : j = k - 1 ∨ j = k ∨ j = k + 1 ∨ (j ≤ k - 2 ∨ k + 2 ≤ j)) with
    rfl | rfl | rfl | hj
  · exact hpred
  · exact hcenter
  · rw [mayBergerAdvectionStep_succ_of_nonneg hc]; exact mem_Icc_convex_comb hν0 hν1 (hu _) hcenter
  · rw [mayBergerAdvectionStep_outer_of_nonneg hc dt h α hj]
    exact mem_Icc_convex_comb hν0 hν1 (hu j) (hu (j - 1))

/-- Invariant-domain range preservation: under `h > 0`, `α > 0`, `dt ≥ 0`, and the background CFL
condition `dt * |c| ≤ h` (independent of `α > 0`), every cell value of `mayBergerAdvectionStep`
remains in `[m, M]` whenever `u` takes values in `[m, M]`. -/
theorem mayBergerAdvectionStep_mem_Icc {c dt h α m M : ℝ} (hh : 0 < h) (hα : 0 < α) (hdt : 0 ≤ dt)
    (hcfl : dt * |c| ≤ h) {k : ℤ} {u : ℤ → ℝ} (hu : ∀ j : ℤ, u j ∈ Set.Icc m M) (j : ℤ) :
    mayBergerAdvectionStep c dt h α k u j ∈ Set.Icc m M := by
  by_cases hc : 0 ≤ c
  · exact mayBergerAdvectionStep_mem_Icc_of_nonneg hc hh hα hdt hcfl hu j
  · have hlt : c < 0 := not_le.mp hc
    rw [mayBergerAdvectionStep_of_neg hlt]
    exact mayBergerAdvectionStep_mem_Icc_of_nonneg (neg_pos.mpr hlt).le hh hα hdt
      (by rwa [abs_neg]) (fun i ↦ hu (2 * k - i)) (2 * k - j)

/-- Concrete tiny-cell sharpness witness (`α = 10⁻⁷`, `h = 1`, `c = 1`, `dt = 1`, `k = 0`) on unit
Heaviside data `u j = 1` for `j ≥ 0` and `0` for `j < 0`: `mayBergerAdvectionStep` solves the
flux-bounded implicit fixed-point system uniquely and keeps every updated value inside `[0, 1]`,
whereas the uncoupled explicit upwind update on the small cell `k = 0` evaluates to
`-(10 ^ 7 - 1)` and exits `[0, 1]` by `10 ^ 7 - 1`. -/
theorem mayBergerAdvectionStep_smallCell_range_witness :
    let α : ℝ := (10 : ℝ) ^ (-7 : ℤ)
    let u : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
    (∀ j : ℤ, mayBergerAdvectionStep 1 1 1 α 0 u j =
        nonuniformUpdate 1 (singleSmallCellWidth 1 α 0) u
          (fluxBoundedInterfaceFlux 0 (upwindAdvectionFlux 1) u
            (mayBergerAdvectionStep 1 1 1 α 0 u)) j) ∧
      (∀ v : ℤ → ℝ, (∀ j : ℤ, v j = nonuniformUpdate 1 (singleSmallCellWidth 1 α 0) u
            (fluxBoundedInterfaceFlux 0 (upwindAdvectionFlux 1) u v) j) →
          v = mayBergerAdvectionStep 1 1 1 α 0 u) ∧
      (∀ j : ℤ, mayBergerAdvectionStep 1 1 1 α 0 u j ∈ Set.Icc (0 : ℝ) 1) ∧
      u 0 - (1 / (α * 1)) * (1 * u 0 - 1 * u (-1)) = -((10 : ℝ) ^ 7 - 1) ∧
      nonuniformUpdate 1 (singleSmallCellWidth 1 α 0) u
          (fun m ↦ upwindAdvectionFlux 1 (u m) (u (m + 1))) 0 = -((10 : ℝ) ^ 7 - 1) ∧
      -((10 : ℝ) ^ 7 - 1) ∉ Set.Icc (0 : ℝ) 1 := by
  intro α u
  have hα : 0 < α := by norm_num [α]
  have hu : ∀ j : ℤ, u j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by dsimp only [u]; split_ifs <;> norm_num
  refine ⟨fun j ↦ mayBergerAdvectionStep_fixedPoint one_pos hα zero_le_one 0 u j,
    fun v hv ↦ eq_mayBergerAdvectionStep_of_fixedPoint one_pos hα zero_le_one hv,
    fun j ↦ mayBergerAdvectionStep_mem_Icc one_pos hα zero_le_one (by norm_num) hu j,
    by norm_num [α, u], ?_, by norm_num [Set.mem_Icc]⟩
  rw [nonuniformUpdate_def, smul_eq_mul, singleSmallCellWidth_self]
  norm_num [α, u, upwindAdvectionFlux_def]

/-- Necessity of the background Courant condition `dt * |c| ≤ h`: whenever `0 < h` and
`h < dt * |c|`, for any small-cell ratio `α : ℝ` and center `k : ℤ` there exist `{0, 1}`-valued
initial data `u : ℤ → ℝ` and a cell `j` such that
`mayBergerAdvectionStep c dt h α k u j ∉ Set.Icc 0 1`. -/
theorem exists_mayBergerAdvectionStep_not_mem_Icc_of_cfl_violated {c dt h : ℝ} (α : ℝ)
    (hh : 0 < h) (hviol : h < dt * |c|) (k : ℤ) :
    ∃ (u : ℤ → ℝ) (j : ℤ), (∀ i : ℤ, u i ∈ Set.Icc (0 : ℝ) 1) ∧
        mayBergerAdvectionStep c dt h α k u j ∉ Set.Icc (0 : ℝ) 1 := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · refine ⟨fun i ↦ if i = k + 2 then 1 else 0, k + 2,
      fun i ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [mayBergerAdvectionStep_outer_of_neg hc dt h α (Or.inr le_rfl)]
    simp only [↓reduceIte, show k + 2 + 1 ≠ k + 2 by omega, mul_one, mul_zero, add_zero,
      Set.mem_Icc, not_and_or]; left; push Not
    have hgt : 1 < (-c) * dt / h := by
      rw [lt_div_iff₀ hh, one_mul, mul_comm (-c) dt, ← abs_of_neg hc]; exact hviol
    linarith
  · exfalso; simp only [abs_zero, mul_zero] at hviol; linarith
  · refine ⟨fun i ↦ if i = k - 2 then 1 else 0, k - 2,
      fun i ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [mayBergerAdvectionStep_outer_of_nonneg hc.le dt h α (Or.inl le_rfl)]
    simp only [↓reduceIte, show k - 2 - 1 ≠ k - 2 by omega, mul_one, mul_zero, add_zero,
      Set.mem_Icc, not_and_or]; left; push Not
    have hgt : 1 < c * dt / h := by
      rw [lt_div_iff₀ hh, one_mul, mul_comm c dt, ← abs_of_pos hc]; exact hviol
    linarith

end RangePreservation

end NumericalAnalysis.FiniteVolume
