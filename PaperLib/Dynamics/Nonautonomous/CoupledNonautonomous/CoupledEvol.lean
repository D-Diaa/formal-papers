module

public import PaperLib.Dynamics.Nonautonomous.CoupledNonautonomous.PerturbedStep
public import PaperLib.Dynamics.Nonautonomous.CoupledNonautonomous.TwoSidedDiscrete

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Sided Coupled Discrete Evolution and Cocycle

This module develops reusable infrastructure for two-sided $\mathbb{Z}$-indexed coupled
nonautonomous discrete dynamical systems $x_{k+1} = A_k x_k + f_k(x_k, y_k)$,
$y_{k+1} = g_k(y_k)$ on a real Banach space $X$ over a base homeomorphism flow on $Y$:

- Trajectory predicates `PaperLib.Dynamics.IsCoupledDiscreteTrajectory` and
  `PaperLib.Dynamics.IsUncoupledDiscreteTrajectory`.
- The two-sided coupled evolution map `PaperLib.Dynamics.coupledDiscreteEvol`
  ($x_2(k, n, \xi, \eta)$) defined forward via `A_j x + f_j(x, y)` and backward via the canonical
  global inverse step `PaperLib.Dynamics.perturbedLinearStepInv` of `PerturbedStep`.
- Forward and backward step equations, full $\mathbb{Z}$-trajectory uniqueness, and the
  unrestricted two-sided cocycle law `PaperLib.Dynamics.coupledDiscreteEvol_comp`.
- Joint continuity `PaperLib.Dynamics.continuous_coupledDiscreteEvol` on $X \times Y$ under
  fiberwise continuity in $y$, plus fiberwise and joint $C^r$-regularity (`1 ≤ r`)
  `PaperLib.Dynamics.contDiff_coupledDiscreteEvol_fst` and
  `PaperLib.Dynamics.contDiff_coupledDiscreteEvol`.

## Main declarations

- `PaperLib.Dynamics.IsCoupledDiscreteTrajectory`,
  `PaperLib.Dynamics.isCoupledDiscreteTrajectory_def`,
  `PaperLib.Dynamics.isCoupledDiscreteTrajectory_iff`,
  `PaperLib.Dynamics.IsUncoupledDiscreteTrajectory`,
  `PaperLib.Dynamics.isUncoupledDiscreteTrajectory_def`,
  `PaperLib.Dynamics.isUncoupledDiscreteTrajectory_iff`,
  `PaperLib.Dynamics.isUncoupledDiscreteTrajectory_iff_coupled_zero`.
- `PaperLib.Dynamics.coupledDiscreteEvolFwd`, `PaperLib.Dynamics.coupledDiscreteEvolBwd`,
  `PaperLib.Dynamics.coupledDiscreteEvol`, `PaperLib.Dynamics.coupledDiscreteEvol_def`,
  `PaperLib.Dynamics.coupledDiscreteEvol_self`, `PaperLib.Dynamics.coupledDiscreteEvol_of_le`,
  `PaperLib.Dynamics.coupledDiscreteEvol_of_lt`,
  `PaperLib.Dynamics.coupledDiscreteEvol_apply_succ_left`,
  `PaperLib.Dynamics.coupledDiscreteEvol_apply_pred_left`,
  `PaperLib.Dynamics.coupledDiscreteEvol_eq_inv_step`,
  `PaperLib.Dynamics.isCoupledDiscreteTrajectory_coupledDiscreteEvol`.
- `PaperLib.Dynamics.eq_twoSidedDiscreteEvol_of_isUncoupledDiscreteTrajectory`,
  `PaperLib.Dynamics.eq_twoSidedHomeomorphEvol_of_isCoupledDiscreteTrajectory`,
  `PaperLib.Dynamics.eq_coupledDiscreteEvol_of_isCoupledDiscreteTrajectory`,
  `PaperLib.Dynamics.coupledDiscreteEvol_comp`,
  `PaperLib.Dynamics.continuous_coupledDiscreteEvol`,
  `PaperLib.Dynamics.contDiff_coupledDiscreteEvol_fst`,
  `PaperLib.Dynamics.contDiff_coupledDiscreteEvol`.
- `PaperLib.Dynamics.noncommCoupledForce`, `PaperLib.Dynamics.noncommCoupledForce_def`,
  `PaperLib.Dynamics.noncommCoupledForce_apply`, `PaperLib.Dynamics.noncommBaseTranslate`,
  `PaperLib.Dynamics.noncommBaseTranslate_apply`,
  `PaperLib.Dynamics.noncommBaseTranslate_symm_apply`.
-/

public section

open scoped ContDiff Topology

namespace PaperLib.Dynamics

/-! ### Coupled and uncoupled discrete trajectory predicates -/

section Trajectories

variable {X Y : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
  [TopologicalSpace Y]

/-- A bi-infinite sequence `(x, y) : ℤ → X × Y` is a coupled discrete trajectory of
`(A, f, g)` if `x (k + 1) = A k (x k) + f k (x k, y k)` and `y (k + 1) = g k (y k)` for all
`k : ℤ`. -/
def IsCoupledDiscreteTrajectory
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (x : ℤ → X) (y : ℤ → Y) : Prop :=
  ∀ k : ℤ, x (k + 1) = A k (x k) + f k (x k, y k) ∧ y (k + 1) = g k (y k)

/-- Definitional formula for `IsCoupledDiscreteTrajectory`. -/
lemma isCoupledDiscreteTrajectory_def
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (x : ℤ → X) (y : ℤ → Y) :
    IsCoupledDiscreteTrajectory A f g x y =
      ∀ k : ℤ, x (k + 1) = A k (x k) + f k (x k, y k) ∧ y (k + 1) = g k (y k) := by rfl

@[grind =]
lemma isCoupledDiscreteTrajectory_iff
    {A : ℤ → X ≃L[ℝ] X} {f : ℤ → X × Y → X} {g : ℤ → Y ≃ₜ Y}
    {x : ℤ → X} {y : ℤ → Y} :
    IsCoupledDiscreteTrajectory A f g x y ↔
      ∀ k : ℤ, x (k + 1) = A k (x k) + f k (x k, y k) ∧ y (k + 1) = g k (y k) := by exact Iff.rfl

/-- A bi-infinite sequence `(x, y) : ℤ → X × Y` is an uncoupled linear trajectory of `(A, g)`
if `x (k + 1) = A k (x k)` and `y (k + 1) = g k (y k)` for all `k : ℤ`. -/
def IsUncoupledDiscreteTrajectory
    (A : ℤ → X ≃L[ℝ] X) (g : ℤ → Y ≃ₜ Y) (x : ℤ → X) (y : ℤ → Y) : Prop :=
  ∀ k : ℤ, x (k + 1) = A k (x k) ∧ y (k + 1) = g k (y k)

/-- Definitional formula for `IsUncoupledDiscreteTrajectory`. -/
lemma isUncoupledDiscreteTrajectory_def
    (A : ℤ → X ≃L[ℝ] X) (g : ℤ → Y ≃ₜ Y) (x : ℤ → X) (y : ℤ → Y) :
    IsUncoupledDiscreteTrajectory A g x y =
      ∀ k : ℤ, x (k + 1) = A k (x k) ∧ y (k + 1) = g k (y k) := by rfl

@[grind =]
lemma isUncoupledDiscreteTrajectory_iff
    {A : ℤ → X ≃L[ℝ] X} {g : ℤ → Y ≃ₜ Y} {x : ℤ → X} {y : ℤ → Y} :
    IsUncoupledDiscreteTrajectory A g x y ↔
      ∀ k : ℤ, x (k + 1) = A k (x k) ∧ y (k + 1) = g k (y k) := by exact Iff.rfl

/-- Uncoupled trajectories coincide with coupled trajectories at zero nonlinearity `f = 0`. -/
lemma isUncoupledDiscreteTrajectory_iff_coupled_zero
    {A : ℤ → X ≃L[ℝ] X} {g : ℤ → Y ≃ₜ Y} {x : ℤ → X} {y : ℤ → Y} :
    IsUncoupledDiscreteTrajectory A g x y ↔
      IsCoupledDiscreteTrajectory A (fun _ _ ↦ 0) g x y := by
  simp [isUncoupledDiscreteTrajectory_iff, isCoupledDiscreteTrajectory_iff]

end Trajectories

/-! ### Two-sided coupled evolution construction -/

section EvolutionDefs

variable {X Y : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
  [TopologicalSpace Y]

/-- Forward recursion computing `x_2(n + d, n, ξ, η)` for `d : ℕ`. -/
def coupledDiscreteEvolFwd
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (ξ : X) (η : Y) : ℕ → X
  | 0 => ξ
  | d + 1 =>
    let xPrev := coupledDiscreteEvolFwd A f g n ξ η d
    A (n + d) xPrev + f (n + d) (xPrev, twoSidedHomeomorphEvol g (n + d) n η)

@[simp]
lemma coupledDiscreteEvolFwd_zero
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (ξ : X) (η : Y) :
    coupledDiscreteEvolFwd A f g n ξ η 0 = ξ := by rfl

@[simp]
lemma coupledDiscreteEvolFwd_succ
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (ξ : X) (η : Y) (d : ℕ) :
    coupledDiscreteEvolFwd A f g n ξ η (d + 1) =
      A (n + d) (coupledDiscreteEvolFwd A f g n ξ η d) +
        f (n + d) (coupledDiscreteEvolFwd A f g n ξ η d,
          twoSidedHomeomorphEvol g (n + d) n η) := by rfl

/-- Backward recursion computing `x_2(n - d, n, ξ, η)` for `d : ℕ` via
`perturbedLinearStepInv`. -/
noncomputable def coupledDiscreteEvolBwd
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (ξ : X) (η : Y) : ℕ → X
  | 0 => ξ
  | d + 1 =>
    perturbedLinearStepInv (A (n - d - 1)) (f (n - d - 1))
      (coupledDiscreteEvolBwd A f g n ξ η d)
      (twoSidedHomeomorphEvol g (n - d - 1) n η)

@[simp]
lemma coupledDiscreteEvolBwd_zero
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (ξ : X) (η : Y) :
    coupledDiscreteEvolBwd A f g n ξ η 0 = ξ := by rfl

@[simp]
lemma coupledDiscreteEvolBwd_succ
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (ξ : X) (η : Y) (d : ℕ) :
    coupledDiscreteEvolBwd A f g n ξ η (d + 1) =
      perturbedLinearStepInv (A (n - d - 1)) (f (n - d - 1))
        (coupledDiscreteEvolBwd A f g n ξ η d)
        (twoSidedHomeomorphEvol g (n - d - 1) n η) := by rfl

/-- Two-sided coupled discrete evolution `x_2(k, n, ξ, η)` equal to `ξ` at `k = n`. -/
noncomputable def coupledDiscreteEvol
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (k n : ℤ) (ξ : X) (η : Y) : X :=
  if n ≤ k then coupledDiscreteEvolFwd A f g n ξ η (k - n).toNat
  else coupledDiscreteEvolBwd A f g n ξ η (n - k).toNat

/-- Definitional formula for `coupledDiscreteEvol`. -/
lemma coupledDiscreteEvol_def
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (k n : ℤ) (ξ : X) (η : Y) :
    coupledDiscreteEvol A f g k n ξ η =
      if n ≤ k then coupledDiscreteEvolFwd A f g n ξ η (k - n).toNat
      else coupledDiscreteEvolBwd A f g n ξ η (n - k).toNat := by rfl

lemma coupledDiscreteEvol_of_le
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    {k n : ℤ} (hnk : n ≤ k) (ξ : X) (η : Y) :
    coupledDiscreteEvol A f g k n ξ η =
      coupledDiscreteEvolFwd A f g n ξ η (k - n).toNat := by
  simp [coupledDiscreteEvol_def, hnk]

lemma coupledDiscreteEvol_of_lt
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    {k n : ℤ} (hkn : k < n) (ξ : X) (η : Y) :
    coupledDiscreteEvol A f g k n ξ η =
      coupledDiscreteEvolBwd A f g n ξ η (n - k).toNat := by
  simp [coupledDiscreteEvol_def, not_le.mpr hkn]

@[simp, grind =]
lemma coupledDiscreteEvol_self
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (ξ : X) (η : Y) :
    coupledDiscreteEvol A f g n n ξ η = ξ := by
  simp [coupledDiscreteEvol_def]

@[simp]
lemma coupledDiscreteEvol_add_one
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (ξ : X) (η : Y) :
    coupledDiscreteEvol A f g (n + 1) n ξ η = A n ξ + f n (ξ, η) := by
  rw [coupledDiscreteEvol_of_le A f g (by omega), show (n + 1 - n).toNat = 1 by omega]
  simp

end EvolutionDefs

/-! ### Step equations, trajectory uniqueness, cocycle law, and continuity -/

section CocycleAndContinuity

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [TopologicalSpace Y]

/-- Forward step equation `x_2(k + 1, n, ξ, η) = A_k x_2(k, n, ξ, η) + f_k(x_2(k, n, ξ, η),
Ψ_g(k, n, η))` valid for all `k, n : ℤ`. -/
theorem coupledDiscreteEvol_apply_succ_left
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y) {γ : ℤ → ℝ}
    (hf : ∀ j y x₁ x₂, ‖f j (x₁, y) - f j (x₂, y)‖ ≤ γ j * ‖x₁ - x₂‖)
    (hγ₀ : ∀ j, 0 ≤ γ j) (hinv : ∀ j, ‖((A j).symm : X →L[ℝ] X)‖ * γ j < 1)
    (k n : ℤ) (ξ : X) (η : Y) :
    coupledDiscreteEvol A f g (k + 1) n ξ η =
      A k (coupledDiscreteEvol A f g k n ξ η) +
        f k (coupledDiscreteEvol A f g k n ξ η, twoSidedHomeomorphEvol g k n η) := by
  by_cases hnk : n ≤ k
  · have hnk1 : n ≤ k + 1 := by omega
    have htoNat : (k + 1 - n).toNat = (k - n).toNat + 1 := by omega
    have hadd : n + ↑(k - n).toNat = k := by omega
    rw [coupledDiscreteEvol_of_le A f g hnk1, coupledDiscreteEvol_of_le A f g hnk,
      htoNat, coupledDiscreteEvolFwd_succ, hadd]
  · have hkn : k < n := not_le.mp hnk
    have htoNat : (n - k).toNat = (n - (k + 1)).toNat + 1 := by omega
    have hsub : n - ↑(n - (k + 1)).toNat - 1 = k := by omega
    have hprev :
        coupledDiscreteEvolBwd A f g n ξ η (n - (k + 1)).toNat =
          coupledDiscreteEvol A f g (k + 1) n ξ η := by
      rcases eq_or_lt_of_le (show k + 1 ≤ n by omega) with hEq | hLt
      · rw [hEq, coupledDiscreteEvol_self]
        simp
      · rw [coupledDiscreteEvol_of_lt A f g hLt]
    rw [coupledDiscreteEvol_of_lt A f g hkn, htoNat, coupledDiscreteEvolBwd_succ, hsub, hprev]
    have hstep := perturbedLinearStep_inv_apply (A k) (f k) (hf k) (hγ₀ k) (hinv k)
      (coupledDiscreteEvol A f g (k + 1) n ξ η) (twoSidedHomeomorphEvol g k n η)
    simpa only [perturbedLinearStep_apply] using hstep.symm

/-- Backward step identity `x_2(k, n, ξ, η) = T_{A_k, f_k}(x_2(k + 1, n, ξ, η), Ψ_g(k, n, η))`
for all `k, n : ℤ`. -/
theorem coupledDiscreteEvol_eq_inv_step
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y) {γ : ℤ → ℝ}
    (hf : ∀ j y x₁ x₂, ‖f j (x₁, y) - f j (x₂, y)‖ ≤ γ j * ‖x₁ - x₂‖)
    (hγ₀ : ∀ j, 0 ≤ γ j) (hinv : ∀ j, ‖((A j).symm : X →L[ℝ] X)‖ * γ j < 1)
    (k n : ℤ) (ξ : X) (η : Y) :
    coupledDiscreteEvol A f g k n ξ η =
      perturbedLinearStepInv (A k) (f k)
        (coupledDiscreteEvol A f g (k + 1) n ξ η) (twoSidedHomeomorphEvol g k n η) := by
  rw [coupledDiscreteEvol_apply_succ_left A f g hf hγ₀ hinv k n ξ η]
  simpa only [perturbedLinearStep_apply] using
    (inv_perturbedLinearStep_apply (A k) (f k) (hf k) (hγ₀ k) (hinv k)
      (coupledDiscreteEvol A f g k n ξ η) (twoSidedHomeomorphEvol g k n η)).symm

/-- Backward step relation at `k - 1`: `x_2(k - 1, n, ξ, η) = T_{A_{k-1}, f_{k-1}}(x_2(k, n, ξ,
η), Ψ_g(k - 1, n, η))`. -/
lemma coupledDiscreteEvol_apply_pred_left
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y) {γ : ℤ → ℝ}
    (hf : ∀ j y x₁ x₂, ‖f j (x₁, y) - f j (x₂, y)‖ ≤ γ j * ‖x₁ - x₂‖)
    (hγ₀ : ∀ j, 0 ≤ γ j) (hinv : ∀ j, ‖((A j).symm : X →L[ℝ] X)‖ * γ j < 1)
    (k n : ℤ) (ξ : X) (η : Y) :
    coupledDiscreteEvol A f g (k - 1) n ξ η =
      perturbedLinearStepInv (A (k - 1)) (f (k - 1))
        (coupledDiscreteEvol A f g k n ξ η) (twoSidedHomeomorphEvol g (k - 1) n η) := by
  simpa only [sub_add_cancel] using
    coupledDiscreteEvol_eq_inv_step A f g hf hγ₀ hinv (k - 1) n ξ η

/-- For every `(n, ξ, η)`, `k ↦ (coupledDiscreteEvol A f g k n ξ η, twoSidedHomeomorphEvol g k n η)`
is a coupled discrete trajectory of `(A, f, g)`. -/
theorem isCoupledDiscreteTrajectory_coupledDiscreteEvol
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y) {γ : ℤ → ℝ}
    (hf : ∀ j y x₁ x₂, ‖f j (x₁, y) - f j (x₂, y)‖ ≤ γ j * ‖x₁ - x₂‖)
    (hγ₀ : ∀ j, 0 ≤ γ j) (hinv : ∀ j, ‖((A j).symm : X →L[ℝ] X)‖ * γ j < 1)
    (n : ℤ) (ξ : X) (η : Y) :
    IsCoupledDiscreteTrajectory A f g
      (fun k ↦ coupledDiscreteEvol A f g k n ξ η)
      (fun k ↦ twoSidedHomeomorphEvol g k n η) := by
  intro k
  exact ⟨coupledDiscreteEvol_apply_succ_left A f g hf hγ₀ hinv k n ξ η,
    twoSidedHomeomorphEvol_apply_succ_left g k n η⟩

/-- Uniqueness of the linear component of an uncoupled trajectory: `x k = Φ_A(k, n) (x n)`. -/
theorem eq_twoSidedDiscreteEvol_of_isUncoupledDiscreteTrajectory
    {X₀ Y₀ : Type*} [TopologicalSpace X₀] [AddCommMonoid X₀] [Module ℝ X₀]
    [TopologicalSpace Y₀]
    {A : ℤ → X₀ ≃L[ℝ] X₀} {g : ℤ → Y₀ ≃ₜ Y₀} {x : ℤ → X₀} {y : ℤ → Y₀}
    (htraj : IsUncoupledDiscreteTrajectory A g x y) (k n : ℤ) :
    x k = twoSidedDiscreteEvol A k n (x n) := by
  suffices h : ∀ d : ℤ, x (n + d) = twoSidedDiscreteEvol A (n + d) n (x n) by
    simpa only [add_sub_cancel] using h (k - n)
  intro d
  induction d using Int.induction_on with
  | zero => simp
  | succ d ih =>
    rw [show n + (↑d + 1) = (n + ↑d) + 1 by omega, (htraj (n + ↑d)).1, ih,
      twoSidedDiscreteEvol_apply_succ_left]
  | pred d ih =>
    have hstep := (htraj (n + -(↑d : ℤ) - 1)).1
    rw [show (n + -(↑d : ℤ) - 1) + 1 = n + -(↑d : ℤ) by omega] at hstep
    rw [show n + (-(↑d : ℤ) - 1) = n + -(↑d : ℤ) - 1 by omega,
      twoSidedDiscreteEvol_apply_pred_left, ← ih, hstep, ContinuousLinearEquiv.symm_apply_apply]

/-- Uniqueness of the base component `y k = Ψ_g(k, n, y n)` for any sequence satisfying
`y (k + 1) = g k (y k)`. -/
theorem eq_twoSidedHomeomorphEvol_of_step
    {Y₀ : Type*} [TopologicalSpace Y₀]
    {g : ℤ → Y₀ ≃ₜ Y₀} {y : ℤ → Y₀} (hy : ∀ k : ℤ, y (k + 1) = g k (y k)) (k n : ℤ) :
    y k = twoSidedHomeomorphEvol g k n (y n) := by
  suffices h : ∀ d : ℤ, y (n + d) = twoSidedHomeomorphEvol g (n + d) n (y n) by
    simpa only [add_sub_cancel] using h (k - n)
  intro d
  induction d using Int.induction_on with
  | zero => simp
  | succ d ih =>
    rw [show n + (↑d + 1) = (n + ↑d) + 1 by omega, hy (n + ↑d), ih,
      twoSidedHomeomorphEvol_apply_succ_left]
  | pred d ih =>
    have hstep := hy (n + -(↑d : ℤ) - 1)
    rw [show (n + -(↑d : ℤ) - 1) + 1 = n + -(↑d : ℤ) by omega] at hstep
    rw [show n + (-(↑d : ℤ) - 1) = n + -(↑d : ℤ) - 1 by omega,
      twoSidedHomeomorphEvol_apply_pred_left, ← ih, hstep, Homeomorph.symm_apply_apply]

omit [CompleteSpace X] in
/-- Uniqueness of the base component `y k = Ψ_g(k, n, y n)` for any coupled trajectory. -/
lemma eq_twoSidedHomeomorphEvol_of_isCoupledDiscreteTrajectory
    {A : ℤ → X ≃L[ℝ] X} {f : ℤ → X × Y → X} {g : ℤ → Y ≃ₜ Y} {x : ℤ → X} {y : ℤ → Y}
    (htraj : IsCoupledDiscreteTrajectory A f g x y) (k n : ℤ) :
    y k = twoSidedHomeomorphEvol g k n (y n) :=
  eq_twoSidedHomeomorphEvol_of_step (fun j ↦ (htraj j).2) k n

/-- Uniqueness of coupled trajectories: any coupled trajectory `(x, y)` satisfies
`x k = coupledDiscreteEvol A f g k n (x n) (y n)` for all `k, n : ℤ`. -/
theorem eq_coupledDiscreteEvol_of_isCoupledDiscreteTrajectory
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y) {γ : ℤ → ℝ}
    (hf : ∀ j y x₁ x₂, ‖f j (x₁, y) - f j (x₂, y)‖ ≤ γ j * ‖x₁ - x₂‖)
    (hγ₀ : ∀ j, 0 ≤ γ j) (hinv : ∀ j, ‖((A j).symm : X →L[ℝ] X)‖ * γ j < 1)
    {x : ℤ → X} {y : ℤ → Y} (htraj : IsCoupledDiscreteTrajectory A f g x y) (k n : ℤ) :
    x k = coupledDiscreteEvol A f g k n (x n) (y n) := by
  have hy := eq_twoSidedHomeomorphEvol_of_isCoupledDiscreteTrajectory htraj
  by_cases hnk : n ≤ k
  · rw [coupledDiscreteEvol_of_le A f g hnk]
    have hfwd : ∀ d : ℕ, x (n + d) = coupledDiscreteEvolFwd A f g n (x n) (y n) d := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show n + ↑(d + 1) = (n + ↑d) + 1 by omega, (htraj (n + ↑d)).1, ih,
          coupledDiscreteEvolFwd_succ, hy (n + ↑d) n]
    simpa only [show n + ↑(k - n).toNat = k by omega] using hfwd (k - n).toNat
  · have hkn : k < n := not_le.mp hnk
    rw [coupledDiscreteEvol_of_lt A f g hkn]
    have hbwd : ∀ d : ℕ, x (n - d) = coupledDiscreteEvolBwd A f g n (x n) (y n) d := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        let j : ℤ := n - ↑d - 1
        have hstep : perturbedLinearStep (A j) (f j) (x j) (y j) = x (n - ↑d) := by
          rw [perturbedLinearStep_apply]
          have h1 := (htraj j).1
          rw [show j + 1 = n - ↑d by dsimp [j]; omega] at h1
          exact h1.symm
        have hinv_step := inv_perturbedLinearStep_apply (A j) (f j) (γ := γ j)
          (hf j) (hγ₀ j) (hinv j) (x j) (y j)
        rw [hstep, ih, hy j n] at hinv_step
        rw [show n - ↑(d + 1) = j by dsimp [j]; omega, coupledDiscreteEvolBwd_succ]
        exact hinv_step.symm
    simpa only [show n - ↑(n - k).toNat = k by omega] using hbwd (n - k).toNat

/-- Unrestricted $\mathbb{Z}$-cocycle law for the coupled evolution:
`x_2(k, m, x_2(m, n, ξ, η), Ψ_g(m, n, η)) = x_2(k, n, ξ, η)` for all `k, m, n : ℤ`. -/
theorem coupledDiscreteEvol_comp
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y) {γ : ℤ → ℝ}
    (hf : ∀ j y x₁ x₂, ‖f j (x₁, y) - f j (x₂, y)‖ ≤ γ j * ‖x₁ - x₂‖)
    (hγ₀ : ∀ j, 0 ≤ γ j) (hinv : ∀ j, ‖((A j).symm : X →L[ℝ] X)‖ * γ j < 1)
    (k m n : ℤ) (ξ : X) (η : Y) :
    coupledDiscreteEvol A f g k m
        (coupledDiscreteEvol A f g m n ξ η) (twoSidedHomeomorphEvol g m n η) =
      coupledDiscreteEvol A f g k n ξ η := by
  have htraj := isCoupledDiscreteTrajectory_coupledDiscreteEvol A f g hf hγ₀ hinv n ξ η
  exact (eq_coupledDiscreteEvol_of_isCoupledDiscreteTrajectory A f g hf hγ₀ hinv htraj k m).symm

/-- Joint continuity of `(ξ, η) ↦ coupledDiscreteEvol A f g k n ξ η` on `X × Y` when `y ↦ f j
(x, y)` is continuous for every `j : ℤ` and `x : X`. -/
theorem continuous_coupledDiscreteEvol
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y) {γ : ℤ → ℝ}
    (hf : ∀ j y x₁ x₂, ‖f j (x₁, y) - f j (x₂, y)‖ ≤ γ j * ‖x₁ - x₂‖)
    (hγ₀ : ∀ j, 0 ≤ γ j) (hinv : ∀ j, ‖((A j).symm : X →L[ℝ] X)‖ * γ j < 1)
    (hf_cont : ∀ j x, Continuous (fun y ↦ f j (x, y))) (k n : ℤ) :
    Continuous (fun p : X × Y ↦ coupledDiscreteEvol A f g k n p.1 p.2) := by
  have hf_joint : ∀ j : ℤ, Continuous (f j) := by
    intro j
    refine continuous_iff_continuousAt.mpr fun p₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    have hx_ev : ∀ᶠ p : X × Y in 𝓝 p₀, γ j * ‖p.1 - p₀.1‖ < ε / 2 := by
      rcases eq_or_lt_of_le (hγ₀ j) with h0 | hpos
      · refine Filter.Eventually.of_forall fun p ↦ ?_
        rw [← h0, zero_mul]
        exact hε2
      · have hball : Metric.ball p₀.1 (ε / (2 * γ j)) ∈ 𝓝 p₀.1 :=
          Metric.ball_mem_nhds _ (div_pos hε (mul_pos two_pos hpos))
        filter_upwards [continuousAt_fst.preimage_mem_nhds hball] with p hp
        rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hp
        calc
          γ j * ‖p.1 - p₀.1‖ < γ j * (ε / (2 * γ j)) := mul_lt_mul_of_pos_left hp hpos
          _ = ε / 2 := by field_simp
    have hy_ev : ∀ᶠ p : X × Y in 𝓝 p₀, ‖f j (p₀.1, p.2) - f j (p₀.1, p₀.2)‖ < ε / 2 := by
      have hc : ContinuousAt (fun p : X × Y ↦ f j (p₀.1, p.2)) p₀ :=
        (hf_cont j p₀.1).continuousAt.comp continuousAt_snd
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hc _ hε2
    filter_upwards [hx_ev.and hy_ev] with p ⟨hx, hy⟩
    rw [dist_eq_norm]
    calc
      ‖f j p - f j p₀‖
        ≤ ‖f j (p.1, p.2) - f j (p₀.1, p.2)‖ + ‖f j (p₀.1, p.2) - f j (p₀.1, p₀.2)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ γ j * ‖p.1 - p₀.1‖ + ‖f j (p₀.1, p.2) - f j (p₀.1, p₀.2)‖ :=
          add_le_add (hf j p.2 p.1 p₀.1) le_rfl
      _ < ε / 2 + ε / 2 := add_lt_add hx hy
      _ = ε := add_halves ε
  have hfwd : ∀ d : ℕ, Continuous (fun p : X × Y ↦ coupledDiscreteEvolFwd A f g n p.1 p.2 d) := by
    intro d
    induction d with
    | zero => simpa only [coupledDiscreteEvolFwd_zero] using continuous_fst
    | succ d ih =>
      simp only [coupledDiscreteEvolFwd_succ]
      refine ((A (n + d) : X →L[ℝ] X).continuous.comp ih).add ?_
      refine (hf_joint (n + d)).comp (ih.prodMk ?_)
      exact (twoSidedHomeomorphEvol g (n + d) n).continuous.comp continuous_snd
  have hbwd : ∀ d : ℕ, Continuous (fun p : X × Y ↦ coupledDiscreteEvolBwd A f g n p.1 p.2 d) := by
    intro d
    induction d with
    | zero => simpa only [coupledDiscreteEvolBwd_zero] using continuous_fst
    | succ d ih =>
      simp only [coupledDiscreteEvolBwd_succ]
      have hT := continuous_perturbedLinearStepInv (A (n - d - 1)) (f (n - d - 1))
        (hf (n - d - 1)) (hγ₀ (n - d - 1)) (hinv (n - d - 1)) (hf_cont (n - d - 1))
      refine hT.comp (ih.prodMk ?_)
      exact (twoSidedHomeomorphEvol g (n - d - 1) n).continuous.comp continuous_snd
  by_cases hnk : n ≤ k
  · simpa only [coupledDiscreteEvol_of_le A f g hnk] using hfwd (k - n).toNat
  · simpa only [coupledDiscreteEvol_of_lt A f g (not_le.mp hnk)] using hbwd (n - k).toNat

end CocycleAndContinuity

/-! ### Fiberwise and joint `C^r`-regularity of coupled evolution -/

section Smoothness

/-- Fiberwise `C^r`-regularity (`1 ≤ r`) of `ξ ↦ coupledDiscreteEvol A f g k n ξ η` under
fiberwise `C^r`-smoothness of `x ↦ f j (x, y)` (requiring no smoothness on `Y`). -/
theorem contDiff_coupledDiscreteEvol_fst
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace Y]
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y) {γ : ℤ → ℝ}
    (hf : ∀ j y x₁ x₂, ‖f j (x₁, y) - f j (x₂, y)‖ ≤ γ j * ‖x₁ - x₂‖)
    (hγ₀ : ∀ j, 0 ≤ γ j) (hinv : ∀ j, ‖((A j).symm : X →L[ℝ] X)‖ * γ j < 1)
    {r : ℕ∞ω} (hr : 1 ≤ r) (hfr : ∀ j y, ContDiff ℝ r (fun x ↦ f j (x, y)))
    (k n : ℤ) (η : Y) :
    ContDiff ℝ r (fun ξ ↦ coupledDiscreteEvol A f g k n ξ η) := by
  have hfwd : ∀ d : ℕ, ContDiff ℝ r (fun ξ ↦ coupledDiscreteEvolFwd A f g n ξ η d) := by
    intro d
    induction d with
    | zero =>
      have hid : (fun ξ : X ↦ coupledDiscreteEvolFwd A f g n ξ η 0) = id :=
        funext fun _ ↦ coupledDiscreteEvolFwd_zero A f g n _ η
      rw [hid]
      exact contDiff_id
    | succ d ih =>
      simp only [coupledDiscreteEvolFwd_succ]
      refine ((A (n + d) : X →L[ℝ] X).contDiff.comp ih).add ?_
      exact (hfr (n + d) (twoSidedHomeomorphEvol g (n + d) n η)).comp ih
  have hbwd : ∀ d : ℕ, ContDiff ℝ r (fun ξ ↦ coupledDiscreteEvolBwd A f g n ξ η d) := by
    intro d
    induction d with
    | zero =>
      have hid : (fun ξ : X ↦ coupledDiscreteEvolBwd A f g n ξ η 0) = id :=
        funext fun _ ↦ coupledDiscreteEvolBwd_zero A f g n _ η
      rw [hid]
      exact contDiff_id
    | succ d ih =>
      simp only [coupledDiscreteEvolBwd_succ]
      have hT := contDiff_perturbedLinearStepInv_fst (A (n - d - 1)) (f (n - d - 1))
        (hf (n - d - 1)) (hγ₀ (n - d - 1)) (hinv (n - d - 1))
        (twoSidedHomeomorphEvol g (n - d - 1) n η) hr
        (hfr (n - d - 1) (twoSidedHomeomorphEvol g (n - d - 1) n η))
      exact hT.comp ih
  by_cases hnk : n ≤ k
  · simpa only [coupledDiscreteEvol_of_le A f g hnk] using hfwd (k - n).toNat
  · simpa only [coupledDiscreteEvol_of_lt A f g (not_le.mp hnk)] using hbwd (n - k).toNat

/-- Joint `C^r`-regularity (`1 ≤ r`) of `(ξ, η) ↦ coupledDiscreteEvol A f g k n ξ η` on `X × Y`
for real Banach spaces `X, Y`, when `f j` is jointly `C^r` and `g j, (g j).symm` are `C^r`. -/
theorem contDiff_coupledDiscreteEvol
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : ℤ → X ≃L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y) {γ : ℤ → ℝ}
    (hf : ∀ j y x₁ x₂, ‖f j (x₁, y) - f j (x₂, y)‖ ≤ γ j * ‖x₁ - x₂‖)
    (hγ₀ : ∀ j, 0 ≤ γ j) (hinv : ∀ j, ‖((A j).symm : X →L[ℝ] X)‖ * γ j < 1)
    {r : ℕ∞ω} (hr : 1 ≤ r) (hfr : ∀ j, ContDiff ℝ r (f j))
    (hgr : ∀ j, ContDiff ℝ r (g j)) (hgr_symm : ∀ j, ContDiff ℝ r (g j).symm)
    (k n : ℤ) :
    ContDiff ℝ r (fun p : X × Y ↦ coupledDiscreteEvol A f g k n p.1 p.2) := by
  have hPsi : ∀ m : ℤ, ContDiff ℝ r (twoSidedHomeomorphEvol g m n) :=
    fun m ↦ contDiff_twoSidedHomeomorphEvol hgr hgr_symm m n
  have hfwd : ∀ d : ℕ, ContDiff ℝ r
      (fun p : X × Y ↦ coupledDiscreteEvolFwd A f g n p.1 p.2 d) := by
    intro d
    induction d with
    | zero => simpa only [coupledDiscreteEvolFwd_zero] using contDiff_fst
    | succ d ih =>
      simp only [coupledDiscreteEvolFwd_succ]
      refine ((A (n + d) : X →L[ℝ] X).contDiff.comp ih).add ?_
      exact (hfr (n + d)).comp (ih.prodMk ((hPsi (n + d)).comp contDiff_snd))
  have hbwd : ∀ d : ℕ, ContDiff ℝ r
      (fun p : X × Y ↦ coupledDiscreteEvolBwd A f g n p.1 p.2 d) := by
    intro d
    induction d with
    | zero => simpa only [coupledDiscreteEvolBwd_zero] using contDiff_fst
    | succ d ih =>
      simp only [coupledDiscreteEvolBwd_succ]
      have hT := contDiff_perturbedLinearStepInv (A (n - d - 1)) (f (n - d - 1))
        (hf (n - d - 1)) (hγ₀ (n - d - 1)) (hinv (n - d - 1)) hr (hfr (n - d - 1))
      exact hT.comp (ih.prodMk ((hPsi (n - d - 1)).comp contDiff_snd))
  by_cases hnk : n ≤ k
  · simpa only [coupledDiscreteEvol_of_le A f g hnk] using hfwd (k - n).toNat
  · simpa only [coupledDiscreteEvol_of_lt A f g (not_le.mp hnk)] using hbwd (n - k).toNat

end Smoothness

/-! ### Non-commuting coupled trajectory witness -/

section Witness

/-- Smooth coupling map `((x₀, x₁), y) ↦ (1 / 4) * 2^(-|k|) * (sin (x₀ + y), 0)` on
`EuclideanSpace ℝ (Fin 2) × ℝ`. -/
noncomputable def noncommCoupledForce (k : ℤ)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 4 : ℝ) * (2 : ℝ) ^ (-|k|)) •
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.sin (p.1 0 + p.2), 0]

/-- Unit shift homeomorphism `y ↦ y + 1` on `ℝ`. -/
def noncommBaseTranslate : ℝ ≃ₜ ℝ where
  toFun y := y + 1
  invFun y := y - 1
  left_inv y := by ring
  right_inv y := by ring
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.sub continuous_const

/-- Definitional formula for `noncommCoupledForce`. -/
lemma noncommCoupledForce_def (k : ℤ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    noncommCoupledForce k p =
      ((1 / 4 : ℝ) * (2 : ℝ) ^ (-|k|)) •
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.sin (p.1 0 + p.2), 0] := by rfl

@[simp]
lemma noncommBaseTranslate_apply (y : ℝ) : noncommBaseTranslate y = y + 1 := by rfl

@[simp]
lemma noncommBaseTranslate_symm_apply (y : ℝ) : noncommBaseTranslate.symm y = y - 1 := by rfl

/-- Pointwise evaluation formula for `noncommCoupledForce`. -/
lemma noncommCoupledForce_apply (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    noncommCoupledForce k (x, y) =
      ((1 / 4 : ℝ) * (2 : ℝ) ^ (-|k|)) •
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.sin (x 0 + y), 0] := by rfl

private lemma norm_noncommStepFamily_symm_le (j : ℤ) :
    ‖((noncommStepFamily j).symm :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  have h1 : ‖(noncommStepFamily j).symm x‖ ≤ 2 * ‖x‖ := by
    have hsq : ‖(noncommStepFamily j).symm x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      have hx0 : ((noncommStepFamily j).symm x) 0 =
          if Even j then x 0 - x 1 else x 1 := by
        by_cases hj : Even j
        · simp [hj, noncommShearEquiv_symm_apply]
        · simp [hj, noncommSwapEquiv_symm_apply]
      have hx1 : ((noncommStepFamily j).symm x) 1 =
          if Even j then x 1 else x 0 := by
        by_cases hj : Even j
        · simp [hj, noncommShearEquiv_symm_apply]
        · simp [hj, noncommSwapEquiv_symm_apply]
      by_cases hj : Even j
      · simp only [hj, ↓reduceIte, hx0, hx1, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (x 0 + x 1)]
      · simp only [hj, ↓reduceIte, hx0, hx1, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hnonneg : 0 ≤ 2 * ‖x‖ := mul_nonneg (by norm_num) (norm_nonneg _)
    nlinarith [norm_nonneg ((noncommStepFamily j).symm x)]
  exact h1

/-- Non-commuting witness verifying trajectory generation, unrestricted cocycle law, and
joint `C^∞`-regularity of `coupledDiscreteEvol` on `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
private theorem coupledDiscreteEvol_noncomm_witness
    (ξ : EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    let g : ℤ → ℝ ≃ₜ ℝ := fun _ ↦ noncommBaseTranslate
    let x := fun k ↦ coupledDiscreteEvol noncommStepFamily noncommCoupledForce g k 0 ξ η
    let y := fun k ↦ twoSidedHomeomorphEvol g k 0 η
    IsCoupledDiscreteTrajectory noncommStepFamily noncommCoupledForce g x y ∧
      coupledDiscreteEvol noncommStepFamily noncommCoupledForce g (-1) 1
        (coupledDiscreteEvol noncommStepFamily noncommCoupledForce g 1 0 ξ η)
        (twoSidedHomeomorphEvol g 1 0 η) =
      coupledDiscreteEvol noncommStepFamily noncommCoupledForce g (-1) 0 ξ η ∧
      ContDiff ℝ ⊤
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          coupledDiscreteEvol noncommStepFamily noncommCoupledForce g (-1) 0 p.1 p.2) := by
  intro g x y
  let γ : ℤ → ℝ := fun k ↦ (1 / 4 : ℝ) * (2 : ℝ) ^ (-|k|)
  have hγ₀ : ∀ k : ℤ, 0 ≤ γ k := fun k ↦ by dsimp [γ]; positivity
  have hlip : ∀ j y x₁ x₂,
      ‖noncommCoupledForce j (x₁, y) - noncommCoupledForce j (x₂, y)‖ ≤ γ j * ‖x₁ - x₂‖ := by
    intro j y₀ x₁ x₂
    rw [noncommCoupledForce_apply, noncommCoupledForce_apply, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (hγ₀ j)]
    refine mul_le_mul_of_nonneg_left ?_ (hγ₀ j)
    have hdiff : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.sin (x₁ 0 + y₀), 0]) -
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.sin (x₂ 0 + y₀), 0]) =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![Real.sin (x₁ 0 + y₀) - Real.sin (x₂ 0 + y₀), 0] := by
      ext i
      fin_cases i <;> simp
    have hnorm_single : ∀ a : ℝ,
        ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, 0]‖ = |a| := fun a ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.sqrt_sq_eq_abs]
    rw [hdiff, hnorm_single]
    calc
      |Real.sin (x₁ 0 + y₀) - Real.sin (x₂ 0 + y₀)|
        ≤ |(x₁ 0 + y₀) - (x₂ 0 + y₀)| := Real.abs_sin_sub_sin_le _ _
      _ = |x₁ 0 - x₂ 0| := by ring_nf
      _ ≤ ‖x₁ - x₂‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) (0 : Fin 2)
  have hinv : ∀ j : ℤ,
      ‖((noncommStepFamily j).symm :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ * γ j < 1 := by
    intro j
    have hpow : (2 : ℝ) ^ (-|j|) ≤ 1 := by
      have hneg : -|j| ≤ 0 := neg_nonpos.mpr (abs_nonneg j)
      exact zpow_le_one_of_nonpos₀ (by norm_num) hneg
    calc
      ‖((noncommStepFamily j).symm :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ * γ j
        ≤ 2 * ((1 / 4 : ℝ) * (2 : ℝ) ^ (-|j|)) :=
          mul_le_mul_of_nonneg_right (norm_noncommStepFamily_symm_le j) (hγ₀ j)
      _ ≤ 2 * ((1 / 4 : ℝ) * 1) := by gcongr
      _ < 1 := by norm_num
  have hfr : ∀ j : ℤ, ContDiff ℝ (⊤ : ℕ∞ω) (noncommCoupledForce j) := by
    intro j
    let coord0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (0 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))
    have hsin : ContDiff ℝ (⊤ : ℕ∞ω) (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        Real.sin (p.1 0 + p.2)) :=
      Real.contDiff_sin.comp ((coord0.contDiff.comp contDiff_fst).add contDiff_snd)
    let e0 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    have heq : noncommCoupledForce j = fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (γ j * Real.sin (p.1 0 + p.2)) • e0 := by
      ext p i
      fin_cases i
      · simp [noncommCoupledForce, γ, e0, smul_eq_mul]
      · simp [noncommCoupledForce, γ, e0]
    rw [heq]
    exact (contDiff_const.mul hsin).smul contDiff_const
  have hgr : ∀ j : ℤ, ContDiff ℝ (⊤ : ℕ∞ω) (g j) := fun _ ↦
    contDiff_id.add contDiff_const
  have hgr_symm : ∀ j : ℤ, ContDiff ℝ (⊤ : ℕ∞ω) (g j).symm := fun _ ↦
    contDiff_id.sub contDiff_const
  refine ⟨isCoupledDiscreteTrajectory_coupledDiscreteEvol
    noncommStepFamily noncommCoupledForce g hlip hγ₀ hinv 0 ξ η, ?_, ?_⟩
  · exact coupledDiscreteEvol_comp noncommStepFamily noncommCoupledForce g
      hlip hγ₀ hinv (-1) 1 0 ξ η
  · exact contDiff_coupledDiscreteEvol noncommStepFamily noncommCoupledForce g
      hlip hγ₀ hinv (by simp) hfr hgr hgr_symm (-1) 0

end Witness

end PaperLib.Dynamics
