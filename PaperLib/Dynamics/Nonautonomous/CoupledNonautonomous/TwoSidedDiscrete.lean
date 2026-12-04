module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Two-Sided Discrete Nonautonomous Evolution, Flows, and Green Kernels

This module develops reusable infrastructure for $\mathbb{Z}$-indexed discrete
nonautonomous dynamical systems on topological vector spaces, Banach spaces, and topological or
smooth manifolds:

- Two-sided invertible linear discrete evolution `PaperLib.Dynamics.twoSidedDiscreteEvol` associated
  to `A : ℤ → X ≃L[ℝ] X`, satisfying the full $\mathbb{Z}$-indexed groupoid cocycle, step,
  inversion, pointwise evaluation, and coerced `ContinuousLinearMap` identities.
- Two-sided discrete homeomorphism and $C^r$-diffeomorphism flows
  `PaperLib.Dynamics.twoSidedHomeomorphEvol` associated to `g : ℤ → Y ≃ₜ Y`, with the full
  $\mathbb{Z}$-indexed cocycle and step API plus $C^r$ smoothness preservation
  `PaperLib.Dynamics.contDiff_twoSidedHomeomorphEvol`.
- The general non-projection Green kernel `PaperLib.Dynamics.twoSidedGreenKernel` for an arbitrary
  operator family `P : ℤ → X →L[ℝ] X` (without assuming idempotency $P_n^2 = P_n$ or intertwining
  $A_n P_n = P_{n+1} A_n$), satisfying the exact difference equation
  `PaperLib.Dynamics.twoSidedGreenKernel_succ_sub_comp` and the unconditionally convergent series
  difference-equation solution identity `PaperLib.Dynamics.twoSidedGreenKernel_tsum_sub_apply`.
- Concrete non-projection (`P _ = 2 • ContinuousLinearMap.id ℝ X`) and non-commuting
  `EuclideanSpace ℝ (Fin 2)` witnesses verifying non-vacuity.

## Main declarations

- `PaperLib.Dynamics.twoSidedDiscreteEvolAux`, `PaperLib.Dynamics.twoSidedDiscreteEvol`,
  `PaperLib.Dynamics.twoSidedDiscreteEvol_def`, `PaperLib.Dynamics.twoSidedDiscreteEvol_self`,
  `PaperLib.Dynamics.twoSidedDiscreteEvol_symm`,
  `PaperLib.Dynamics.twoSidedDiscreteEvol_succ_self`,
  `PaperLib.Dynamics.twoSidedDiscreteEvol_pred_self`,
  `PaperLib.Dynamics.twoSidedDiscreteEvol_succ_left`,
  `PaperLib.Dynamics.twoSidedDiscreteEvol_succ_right`,
  `PaperLib.Dynamics.twoSidedDiscreteEvol_pred_left`,
  `PaperLib.Dynamics.twoSidedDiscreteEvol_pred_right`,
  `PaperLib.Dynamics.twoSidedDiscreteEvol_comp`,
  `PaperLib.Dynamics.coe_twoSidedDiscreteEvol_comp`,
  `PaperLib.Dynamics.coe_twoSidedDiscreteEvol_succ_left`,
  `PaperLib.Dynamics.coe_twoSidedDiscreteEvol_succ_right`,
  `PaperLib.Dynamics.coe_twoSidedDiscreteEvol_pred_left`,
  `PaperLib.Dynamics.coe_twoSidedDiscreteEvol_pred_right`.
- `PaperLib.Dynamics.twoSidedHomeomorphEvolAux`, `PaperLib.Dynamics.twoSidedHomeomorphEvol`,
  `PaperLib.Dynamics.twoSidedHomeomorphEvol_def`, `PaperLib.Dynamics.twoSidedHomeomorphEvol_self`,
  `PaperLib.Dynamics.twoSidedHomeomorphEvol_symm`,
  `PaperLib.Dynamics.twoSidedHomeomorphEvol_succ_self`,
  `PaperLib.Dynamics.twoSidedHomeomorphEvol_pred_self`,
  `PaperLib.Dynamics.twoSidedHomeomorphEvol_succ_left`,
  `PaperLib.Dynamics.twoSidedHomeomorphEvol_succ_right`,
  `PaperLib.Dynamics.twoSidedHomeomorphEvol_pred_left`,
  `PaperLib.Dynamics.twoSidedHomeomorphEvol_pred_right`,
  `PaperLib.Dynamics.twoSidedHomeomorphEvol_comp`,
  `PaperLib.Dynamics.twoSidedHomeomorphEvol_apply_succ_left`,
  `PaperLib.Dynamics.twoSidedHomeomorphEvol_apply_pred_left`,
  `PaperLib.Dynamics.twoSidedDiscreteEvol_toHomeomorph`,
  `PaperLib.Dynamics.contDiff_twoSidedHomeomorphEvol`.
- `PaperLib.Dynamics.twoSidedGreenKernel`, `PaperLib.Dynamics.twoSidedGreenKernel_def`,
  `PaperLib.Dynamics.twoSidedGreenKernel_of_le`, `PaperLib.Dynamics.twoSidedGreenKernel_of_lt`,
  `PaperLib.Dynamics.twoSidedGreenKernel_self`,
  `PaperLib.Dynamics.twoSidedGreenKernel_succ_sub_comp`,
  `PaperLib.Dynamics.twoSidedGreenKernel_succ_sub_apply`,
  `PaperLib.Dynamics.twoSidedGreenKernel_tsum_sub_apply`.
- `PaperLib.Dynamics.not_isIdempotentElem_two_smul_id`,
  `PaperLib.Dynamics.nonIdempotent_twoSidedGreenKernel_succ_sub_comp`,
  `PaperLib.Dynamics.noncommShearEquiv`, `PaperLib.Dynamics.noncommSwapEquiv`,
  `PaperLib.Dynamics.noncommStepFamily`, `PaperLib.Dynamics.noncommProj`,
  `PaperLib.Dynamics.noncommShearEquiv_trans_swap_ne`,
  `PaperLib.Dynamics.twoSidedDiscreteEvol_noncommStepFamily_eval`,
  `PaperLib.Dynamics.twoSidedGreenKernel_noncommStepFamily_eval`,
  `PaperLib.Dynamics.twoSidedGreenKernel_noncommStepFamily_tsum`.
-/

public section

namespace PaperLib.Dynamics

/-! ### Two-sided `ℤ`-indexed linear evolution -/

section LinearEvolution

variable {X : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]

/-- Forward step recursion defining `A_{n+d-1} ∘ ⋯ ∘ A_n` on `X ≃L[ℝ] X` by induction on the
step count `d : ℕ`. -/
def twoSidedDiscreteEvolAux (A : ℤ → X ≃L[ℝ] X) (n : ℤ) : ℕ → X ≃L[ℝ] X
  | 0 => ContinuousLinearEquiv.refl ℝ X
  | d + 1 => (twoSidedDiscreteEvolAux A n d).trans (A (n + d))

@[simp]
lemma twoSidedDiscreteEvolAux_zero (A : ℤ → X ≃L[ℝ] X) (n : ℤ) :
    twoSidedDiscreteEvolAux A n 0 = ContinuousLinearEquiv.refl ℝ X := by rfl

@[simp]
lemma twoSidedDiscreteEvolAux_succ (A : ℤ → X ≃L[ℝ] X) (n : ℤ) (d : ℕ) :
    twoSidedDiscreteEvolAux A n (d + 1) =
      (twoSidedDiscreteEvolAux A n d).trans (A (n + d)) := by rfl

private lemma twoSidedDiscreteEvolAux_succ_shift (A : ℤ → X ≃L[ℝ] X) (n : ℤ) (d : ℕ) :
    twoSidedDiscreteEvolAux A n (d + 1) = (A n).trans (twoSidedDiscreteEvolAux A (n + 1) d) := by
  induction d with
  | zero =>
    ext x
    simp
  | succ d ih =>
    rw [twoSidedDiscreteEvolAux_succ, ih]
    ext x
    have hidx : n + (↑(d + 1) : ℤ) = n + 1 + ↑d := by omega
    simp only [ContinuousLinearEquiv.trans_apply]
    rw [hidx, twoSidedDiscreteEvolAux_succ, ContinuousLinearEquiv.trans_apply]

/-- The two-sided `ℤ`-indexed discrete linear evolution operator `Φ_A(m, n) : X ≃L[ℝ] X`
associated to a bi-infinite sequence of invertible operators `A : ℤ → X ≃L[ℝ] X`, satisfying
`Φ_A(m, n) = A_{m-1} ∘ ⋯ ∘ A_n` for `n ≤ m` and `Φ_A(m, n) = Φ_A(n, m)⁻¹` for `m < n`. -/
def twoSidedDiscreteEvol (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) : X ≃L[ℝ] X :=
  if n ≤ m then twoSidedDiscreteEvolAux A n (m - n).toNat
  else (twoSidedDiscreteEvolAux A m (n - m).toNat).symm

/-- Definitional formula for `twoSidedDiscreteEvol`. -/
lemma twoSidedDiscreteEvol_def (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) :
    twoSidedDiscreteEvol A m n =
      if n ≤ m then twoSidedDiscreteEvolAux A n (m - n).toNat
      else (twoSidedDiscreteEvolAux A m (n - m).toNat).symm := by rfl

lemma twoSidedDiscreteEvol_of_le (A : ℤ → X ≃L[ℝ] X) {m n : ℤ} (hnm : n ≤ m) :
    twoSidedDiscreteEvol A m n = twoSidedDiscreteEvolAux A n (m - n).toNat := by
  simp [twoSidedDiscreteEvol_def, hnm]

lemma twoSidedDiscreteEvol_of_lt (A : ℤ → X ≃L[ℝ] X) {m n : ℤ} (hmn : m < n) :
    twoSidedDiscreteEvol A m n = (twoSidedDiscreteEvolAux A m (n - m).toNat).symm := by
  simp [twoSidedDiscreteEvol_def, not_le.mpr hmn]

@[simp, grind =]
lemma twoSidedDiscreteEvol_self (A : ℤ → X ≃L[ℝ] X) (n : ℤ) :
    twoSidedDiscreteEvol A n n = ContinuousLinearEquiv.refl ℝ X := by
  simp [twoSidedDiscreteEvol_def]

/-- Inversion swaps the source and target indices of `twoSidedDiscreteEvol`. -/
theorem twoSidedDiscreteEvol_symm (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) :
    (twoSidedDiscreteEvol A m n).symm = twoSidedDiscreteEvol A n m := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [twoSidedDiscreteEvol_of_lt A hlt, twoSidedDiscreteEvol_of_le A hlt.le,
      ContinuousLinearEquiv.symm_symm]
  · simp
  · rw [twoSidedDiscreteEvol_of_le A hgt.le, twoSidedDiscreteEvol_of_lt A hgt]

@[simp, grind =]
lemma twoSidedDiscreteEvol_succ_self (A : ℤ → X ≃L[ℝ] X) (n : ℤ) :
    twoSidedDiscreteEvol A (n + 1) n = A n := by
  rw [twoSidedDiscreteEvol_of_le A (by omega)]
  have h1 : (n + 1 - n).toNat = 1 := by omega
  rw [h1, twoSidedDiscreteEvolAux_succ, twoSidedDiscreteEvolAux_zero]
  ext x
  simp

/-- One-step backward value: `Φ_A(n - 1, n) = A_{n-1}⁻¹`. -/
lemma twoSidedDiscreteEvol_pred_self (A : ℤ → X ≃L[ℝ] X) (n : ℤ) :
    twoSidedDiscreteEvol A (n - 1) n = (A (n - 1)).symm := by
  have h : twoSidedDiscreteEvol A n (n - 1) = A (n - 1) := by
    simpa only [sub_add_cancel] using twoSidedDiscreteEvol_succ_self A (n - 1)
  rw [← twoSidedDiscreteEvol_symm, h]

lemma twoSidedDiscreteEvol_self_succ (A : ℤ → X ≃L[ℝ] X) (n : ℤ) :
    twoSidedDiscreteEvol A n (n + 1) = (A n).symm := by
  rw [← twoSidedDiscreteEvol_symm, twoSidedDiscreteEvol_succ_self]

/-- Left-hand forward step relation: `A_m ∘ Φ_A(m, n) = Φ_A(m + 1, n)` for all `m, n : ℤ`. -/
theorem twoSidedDiscreteEvol_succ_left (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) :
    (twoSidedDiscreteEvol A m n).trans (A m) = twoSidedDiscreteEvol A (m + 1) n := by
  by_cases hnm : n ≤ m
  · have hnm1 : n ≤ m + 1 := by omega
    have htoNat : (m + 1 - n).toNat = (m - n).toNat + 1 := by omega
    have hadd : n + ↑(m - n).toNat = m := by omega
    rw [twoSidedDiscreteEvol_of_le A hnm, twoSidedDiscreteEvol_of_le A hnm1, htoNat,
      twoSidedDiscreteEvolAux_succ, hadd]
  · have hmn : m < n := not_le.mp hnm
    have hm1n : m + 1 ≤ n := by omega
    have htoNat : (n - m).toNat = (n - (m + 1)).toNat + 1 := by omega
    rw [twoSidedDiscreteEvol_of_lt A hmn, htoNat, twoSidedDiscreteEvolAux_succ_shift]
    rcases eq_or_lt_of_le hm1n with hEq | hLt
    · subst hEq
      ext x
      simp [twoSidedDiscreteEvolAux_zero]
    · rw [twoSidedDiscreteEvol_of_lt A hLt]
      ext x
      simp [ContinuousLinearEquiv.trans_apply]

/-- Right-hand forward step relation: `Φ_A(m, n + 1) ∘ A_n = Φ_A(m, n)` for all `m, n : ℤ`. -/
theorem twoSidedDiscreteEvol_succ_right (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) :
    (A n).trans (twoSidedDiscreteEvol A m (n + 1)) = twoSidedDiscreteEvol A m n := by
  ext x
  have h := DFunLike.congr_fun (twoSidedDiscreteEvol_succ_left A n m)
    (twoSidedDiscreteEvol A m n x)
  rw [ContinuousLinearEquiv.trans_apply, ← twoSidedDiscreteEvol_symm A m n,
    ContinuousLinearEquiv.symm_apply_apply] at h
  have h2 := congrArg (twoSidedDiscreteEvol A (n + 1) m).symm h.symm
  rw [ContinuousLinearEquiv.symm_apply_apply, twoSidedDiscreteEvol_symm] at h2
  exact h2.symm

/-- Left-hand backward step relation: `A_{m-1}⁻¹ ∘ Φ_A(m, n) = Φ_A(m - 1, n)` for `m, n : ℤ`. -/
theorem twoSidedDiscreteEvol_pred_left (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) :
    (twoSidedDiscreteEvol A m n).trans (A (m - 1)).symm = twoSidedDiscreteEvol A (m - 1) n := by
  have h := twoSidedDiscreteEvol_succ_left A (m - 1) n
  rw [show m - 1 + 1 = m by omega] at h
  rw [← h]
  ext x
  simp

/-- Right-hand backward step relation: `Φ_A(m, n) ∘ A_{n-1} = Φ_A(m, n - 1)` for `m, n : ℤ`. -/
theorem twoSidedDiscreteEvol_pred_right (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) :
    (A (n - 1)).trans (twoSidedDiscreteEvol A m n) = twoSidedDiscreteEvol A m (n - 1) := by
  simpa only [show n - 1 + 1 = n by omega] using twoSidedDiscreteEvol_succ_right A m (n - 1)

/-- Full $\mathbb{Z}$-indexed cocycle law: `Φ_A(m, k) ∘ Φ_A(k, n) = Φ_A(m, n)` for all
`m, k, n : ℤ`. -/
theorem twoSidedDiscreteEvol_comp (A : ℤ → X ≃L[ℝ] X) (m k n : ℤ) :
    (twoSidedDiscreteEvol A k n).trans (twoSidedDiscreteEvol A m k) =
      twoSidedDiscreteEvol A m n := by
  suffices h : ∀ d : ℤ,
      (twoSidedDiscreteEvol A k n).trans (twoSidedDiscreteEvol A (k + d) k) =
        twoSidedDiscreteEvol A (k + d) n by
    simpa only [add_sub_cancel] using h (m - k)
  intro d
  induction d using Int.induction_on with
  | zero =>
    ext x
    simp
  | succ d ih =>
    rw [show k + (↑d + 1) = k + ↑d + 1 by omega, ← twoSidedDiscreteEvol_succ_left A (k + ↑d) k,
      ← twoSidedDiscreteEvol_succ_left A (k + ↑d) n, ← ih]
    ext x
    simp
  | pred d ih =>
    rw [show k + (-(↑d : ℤ) - 1) = k + -(↑d : ℤ) - 1 by omega,
      ← twoSidedDiscreteEvol_pred_left A (k + -(↑d : ℤ)) k,
      ← twoSidedDiscreteEvol_pred_left A (k + -(↑d : ℤ)) n, ← ih]
    ext x
    simp

lemma twoSidedDiscreteEvol_apply_succ_left (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) (x : X) :
    twoSidedDiscreteEvol A (m + 1) n x = A m (twoSidedDiscreteEvol A m n x) := by
  rw [← twoSidedDiscreteEvol_succ_left, ContinuousLinearEquiv.trans_apply]

lemma twoSidedDiscreteEvol_apply_pred_left (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) (x : X) :
    twoSidedDiscreteEvol A (m - 1) n x = (A (m - 1)).symm (twoSidedDiscreteEvol A m n x) := by
  rw [← twoSidedDiscreteEvol_pred_left, ContinuousLinearEquiv.trans_apply]

lemma twoSidedDiscreteEvol_apply_succ_right (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) (x : X) :
    twoSidedDiscreteEvol A m (n + 1) (A n x) = twoSidedDiscreteEvol A m n x := by
  rw [← twoSidedDiscreteEvol_succ_right A m n, ContinuousLinearEquiv.trans_apply]

lemma twoSidedDiscreteEvol_apply_pred_right (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) (x : X) :
    twoSidedDiscreteEvol A m n (A (n - 1) x) = twoSidedDiscreteEvol A m (n - 1) x := by
  rw [← twoSidedDiscreteEvol_pred_right A m n, ContinuousLinearEquiv.trans_apply]

lemma twoSidedDiscreteEvol_apply_comp (A : ℤ → X ≃L[ℝ] X) (m k n : ℤ) (x : X) :
    twoSidedDiscreteEvol A m k (twoSidedDiscreteEvol A k n x) =
      twoSidedDiscreteEvol A m n x := by
  rw [← twoSidedDiscreteEvol_comp A m k n, ContinuousLinearEquiv.trans_apply]

lemma twoSidedDiscreteEvol_apply_symm_apply (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) (x : X) :
    twoSidedDiscreteEvol A m n (twoSidedDiscreteEvol A n m x) = x := by
  rw [twoSidedDiscreteEvol_apply_comp, twoSidedDiscreteEvol_self, ContinuousLinearEquiv.refl_apply]

/-- Coerced `ContinuousLinearMap` cocycle identity for `twoSidedDiscreteEvol`. -/
theorem coe_twoSidedDiscreteEvol_comp (A : ℤ → X ≃L[ℝ] X) (m k n : ℤ) :
    ((twoSidedDiscreteEvol A m k : X →L[ℝ] X).comp
      (twoSidedDiscreteEvol A k n : X →L[ℝ] X)) =
      (twoSidedDiscreteEvol A m n : X →L[ℝ] X) := by
  rw [ContinuousLinearEquiv.comp_coe, twoSidedDiscreteEvol_comp]

lemma coe_twoSidedDiscreteEvol_comp_symm (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) :
    ((twoSidedDiscreteEvol A m n : X →L[ℝ] X).comp
      (twoSidedDiscreteEvol A n m : X →L[ℝ] X)) = ContinuousLinearMap.id ℝ X := by
  rw [coe_twoSidedDiscreteEvol_comp, twoSidedDiscreteEvol_self, ContinuousLinearEquiv.coe_refl]

lemma coe_twoSidedDiscreteEvol_succ_left (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) :
    (A m : X →L[ℝ] X).comp (twoSidedDiscreteEvol A m n : X →L[ℝ] X) =
      (twoSidedDiscreteEvol A (m + 1) n : X →L[ℝ] X) := by
  rw [ContinuousLinearEquiv.comp_coe, twoSidedDiscreteEvol_succ_left]

lemma coe_twoSidedDiscreteEvol_succ_right (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) :
    (twoSidedDiscreteEvol A m (n + 1) : X →L[ℝ] X).comp (A n : X →L[ℝ] X) =
      (twoSidedDiscreteEvol A m n : X →L[ℝ] X) := by
  rw [ContinuousLinearEquiv.comp_coe, twoSidedDiscreteEvol_succ_right]

lemma coe_twoSidedDiscreteEvol_pred_left (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) :
    ((A (m - 1)).symm : X →L[ℝ] X).comp (twoSidedDiscreteEvol A m n : X →L[ℝ] X) =
      (twoSidedDiscreteEvol A (m - 1) n : X →L[ℝ] X) := by
  rw [ContinuousLinearEquiv.comp_coe, twoSidedDiscreteEvol_pred_left]

lemma coe_twoSidedDiscreteEvol_pred_right (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) :
    (twoSidedDiscreteEvol A m n : X →L[ℝ] X).comp (A (n - 1) : X →L[ℝ] X) =
      (twoSidedDiscreteEvol A m (n - 1) : X →L[ℝ] X) := by
  rw [ContinuousLinearEquiv.comp_coe, twoSidedDiscreteEvol_pred_right]

end LinearEvolution

/-! ### Two-sided `ℤ`-indexed homeomorphism and $C^r$-diffeomorphism flows -/

section HomeomorphEvolution

variable {Y : Type*} [TopologicalSpace Y]

/-- Forward step recursion defining `g_{n+d-1} ∘ ⋯ ∘ g_n` on `Y ≃ₜ Y` by induction on `d : ℕ`. -/
def twoSidedHomeomorphEvolAux (g : ℤ → Y ≃ₜ Y) (n : ℤ) : ℕ → Y ≃ₜ Y
  | 0 => Homeomorph.refl Y
  | d + 1 => (twoSidedHomeomorphEvolAux g n d).trans (g (n + d))

@[simp]
lemma twoSidedHomeomorphEvolAux_zero (g : ℤ → Y ≃ₜ Y) (n : ℤ) :
    twoSidedHomeomorphEvolAux g n 0 = Homeomorph.refl Y := by rfl

@[simp]
lemma twoSidedHomeomorphEvolAux_succ (g : ℤ → Y ≃ₜ Y) (n : ℤ) (d : ℕ) :
    twoSidedHomeomorphEvolAux g n (d + 1) =
      (twoSidedHomeomorphEvolAux g n d).trans (g (n + d)) := by rfl

private lemma twoSidedHomeomorphEvolAux_succ_shift (g : ℤ → Y ≃ₜ Y) (n : ℤ) (d : ℕ) :
    twoSidedHomeomorphEvolAux g n (d + 1) =
      (g n).trans (twoSidedHomeomorphEvolAux g (n + 1) d) := by
  induction d with
  | zero =>
    ext y
    simp
  | succ d ih =>
    rw [twoSidedHomeomorphEvolAux_succ, ih]
    ext y
    have hidx : n + (↑(d + 1) : ℤ) = n + 1 + ↑d := by omega
    simp only [Homeomorph.trans_apply]
    rw [hidx, twoSidedHomeomorphEvolAux_succ, Homeomorph.trans_apply]

/-- The two-sided `ℤ`-indexed discrete topological evolution flow `Ψ_g(m, n) : Y ≃ₜ Y`
associated to a bi-infinite sequence of self-homeomorphisms `g : ℤ → Y ≃ₜ Y`, satisfying
`Ψ_g(m, n) = g_{m-1} ∘ ⋯ ∘ g_n` for `n ≤ m` and `Ψ_g(m, n) = Ψ_g(n, m)⁻¹` for `m < n`. -/
def twoSidedHomeomorphEvol (g : ℤ → Y ≃ₜ Y) (m n : ℤ) : Y ≃ₜ Y :=
  if n ≤ m then twoSidedHomeomorphEvolAux g n (m - n).toNat
  else (twoSidedHomeomorphEvolAux g m (n - m).toNat).symm

/-- Definitional formula for `twoSidedHomeomorphEvol`. -/
lemma twoSidedHomeomorphEvol_def (g : ℤ → Y ≃ₜ Y) (m n : ℤ) :
    twoSidedHomeomorphEvol g m n =
      if n ≤ m then twoSidedHomeomorphEvolAux g n (m - n).toNat
      else (twoSidedHomeomorphEvolAux g m (n - m).toNat).symm := by rfl

lemma twoSidedHomeomorphEvol_of_le (g : ℤ → Y ≃ₜ Y) {m n : ℤ} (hnm : n ≤ m) :
    twoSidedHomeomorphEvol g m n = twoSidedHomeomorphEvolAux g n (m - n).toNat := by
  simp [twoSidedHomeomorphEvol_def, hnm]

lemma twoSidedHomeomorphEvol_of_lt (g : ℤ → Y ≃ₜ Y) {m n : ℤ} (hmn : m < n) :
    twoSidedHomeomorphEvol g m n = (twoSidedHomeomorphEvolAux g m (n - m).toNat).symm := by
  simp [twoSidedHomeomorphEvol_def, not_le.mpr hmn]

@[simp, grind =]
lemma twoSidedHomeomorphEvol_self (g : ℤ → Y ≃ₜ Y) (n : ℤ) :
    twoSidedHomeomorphEvol g n n = Homeomorph.refl Y := by
  simp [twoSidedHomeomorphEvol_def]

/-- Inversion swaps the source and target indices of `twoSidedHomeomorphEvol`. -/
theorem twoSidedHomeomorphEvol_symm (g : ℤ → Y ≃ₜ Y) (m n : ℤ) :
    (twoSidedHomeomorphEvol g m n).symm = twoSidedHomeomorphEvol g n m := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [twoSidedHomeomorphEvol_of_lt g hlt, twoSidedHomeomorphEvol_of_le g hlt.le,
      Homeomorph.symm_symm]
  · simp
  · rw [twoSidedHomeomorphEvol_of_le g hgt.le, twoSidedHomeomorphEvol_of_lt g hgt]

@[simp, grind =]
lemma twoSidedHomeomorphEvol_succ_self (g : ℤ → Y ≃ₜ Y) (n : ℤ) :
    twoSidedHomeomorphEvol g (n + 1) n = g n := by
  rw [twoSidedHomeomorphEvol_of_le g (by omega)]
  have h1 : (n + 1 - n).toNat = 1 := by omega
  rw [h1, twoSidedHomeomorphEvolAux_succ, twoSidedHomeomorphEvolAux_zero]
  ext y
  simp

/-- One-step backward value: `Ψ_g(n - 1, n) = g_{n-1}⁻¹`. -/
lemma twoSidedHomeomorphEvol_pred_self (g : ℤ → Y ≃ₜ Y) (n : ℤ) :
    twoSidedHomeomorphEvol g (n - 1) n = (g (n - 1)).symm := by
  have h : twoSidedHomeomorphEvol g n (n - 1) = g (n - 1) := by
    simpa only [sub_add_cancel] using twoSidedHomeomorphEvol_succ_self g (n - 1)
  rw [← twoSidedHomeomorphEvol_symm, h]

lemma twoSidedHomeomorphEvol_self_succ (g : ℤ → Y ≃ₜ Y) (n : ℤ) :
    twoSidedHomeomorphEvol g n (n + 1) = (g n).symm := by
  rw [← twoSidedHomeomorphEvol_symm, twoSidedHomeomorphEvol_succ_self]

/-- Left-hand forward step relation: `g_m ∘ Ψ_g(m, n) = Ψ_g(m + 1, n)` for all `m, n : ℤ`. -/
theorem twoSidedHomeomorphEvol_succ_left (g : ℤ → Y ≃ₜ Y) (m n : ℤ) :
    (twoSidedHomeomorphEvol g m n).trans (g m) = twoSidedHomeomorphEvol g (m + 1) n := by
  by_cases hnm : n ≤ m
  · have hnm1 : n ≤ m + 1 := by omega
    have htoNat : (m + 1 - n).toNat = (m - n).toNat + 1 := by omega
    have hadd : n + ↑(m - n).toNat = m := by omega
    rw [twoSidedHomeomorphEvol_of_le g hnm, twoSidedHomeomorphEvol_of_le g hnm1, htoNat,
      twoSidedHomeomorphEvolAux_succ, hadd]
  · have hmn : m < n := not_le.mp hnm
    have hm1n : m + 1 ≤ n := by omega
    have htoNat : (n - m).toNat = (n - (m + 1)).toNat + 1 := by omega
    rw [twoSidedHomeomorphEvol_of_lt g hmn, htoNat, twoSidedHomeomorphEvolAux_succ_shift]
    rcases eq_or_lt_of_le hm1n with hEq | hLt
    · subst hEq
      ext y
      simp [twoSidedHomeomorphEvolAux_zero]
    · rw [twoSidedHomeomorphEvol_of_lt g hLt]
      ext y
      simp [Homeomorph.trans_apply]

/-- Right-hand forward step relation: `Ψ_g(m, n + 1) ∘ g_n = Ψ_g(m, n)` for all `m, n : ℤ`. -/
theorem twoSidedHomeomorphEvol_succ_right (g : ℤ → Y ≃ₜ Y) (m n : ℤ) :
    (g n).trans (twoSidedHomeomorphEvol g m (n + 1)) = twoSidedHomeomorphEvol g m n := by
  ext y
  have h := DFunLike.congr_fun (twoSidedHomeomorphEvol_succ_left g n m)
    (twoSidedHomeomorphEvol g m n y)
  rw [Homeomorph.trans_apply, ← twoSidedHomeomorphEvol_symm g m n,
    Homeomorph.symm_apply_apply] at h
  have h2 := congrArg (twoSidedHomeomorphEvol g (n + 1) m).symm h.symm
  rw [Homeomorph.symm_apply_apply, twoSidedHomeomorphEvol_symm] at h2
  exact h2.symm

/-- Left-hand backward step relation: `g_{m-1}⁻¹ ∘ Ψ_g(m, n) = Ψ_g(m - 1, n)`. -/
theorem twoSidedHomeomorphEvol_pred_left (g : ℤ → Y ≃ₜ Y) (m n : ℤ) :
    (twoSidedHomeomorphEvol g m n).trans (g (m - 1)).symm =
      twoSidedHomeomorphEvol g (m - 1) n := by
  have h := twoSidedHomeomorphEvol_succ_left g (m - 1) n
  rw [show m - 1 + 1 = m by omega] at h
  rw [← h]
  ext y
  simp

/-- Right-hand backward step relation: `Ψ_g(m, n) ∘ g_{n-1} = Ψ_g(m, n - 1)`. -/
theorem twoSidedHomeomorphEvol_pred_right (g : ℤ → Y ≃ₜ Y) (m n : ℤ) :
    (g (n - 1)).trans (twoSidedHomeomorphEvol g m n) = twoSidedHomeomorphEvol g m (n - 1) := by
  simpa only [show n - 1 + 1 = n by omega] using twoSidedHomeomorphEvol_succ_right g m (n - 1)

/-- Full $\mathbb{Z}$-indexed cocycle law for topological evolutions:
`Ψ_g(m, k) ∘ Ψ_g(k, n) = Ψ_g(m, n)` for all `m, k, n : ℤ`. -/
theorem twoSidedHomeomorphEvol_comp (g : ℤ → Y ≃ₜ Y) (m k n : ℤ) :
    (twoSidedHomeomorphEvol g k n).trans (twoSidedHomeomorphEvol g m k) =
      twoSidedHomeomorphEvol g m n := by
  suffices h : ∀ d : ℤ,
      (twoSidedHomeomorphEvol g k n).trans (twoSidedHomeomorphEvol g (k + d) k) =
        twoSidedHomeomorphEvol g (k + d) n by
    simpa only [add_sub_cancel] using h (m - k)
  intro d
  induction d using Int.induction_on with
  | zero =>
    ext y
    simp
  | succ d ih =>
    rw [show k + (↑d + 1) = k + ↑d + 1 by omega,
      ← twoSidedHomeomorphEvol_succ_left g (k + ↑d) k,
      ← twoSidedHomeomorphEvol_succ_left g (k + ↑d) n, ← ih]
    ext y
    simp
  | pred d ih =>
    rw [show k + (-(↑d : ℤ) - 1) = k + -(↑d : ℤ) - 1 by omega,
      ← twoSidedHomeomorphEvol_pred_left g (k + -(↑d : ℤ)) k,
      ← twoSidedHomeomorphEvol_pred_left g (k + -(↑d : ℤ)) n, ← ih]
    ext y
    simp

lemma twoSidedHomeomorphEvol_apply_succ_left (g : ℤ → Y ≃ₜ Y) (m n : ℤ) (y : Y) :
    twoSidedHomeomorphEvol g (m + 1) n y = g m (twoSidedHomeomorphEvol g m n y) := by
  rw [← twoSidedHomeomorphEvol_succ_left, Homeomorph.trans_apply]

lemma twoSidedHomeomorphEvol_apply_pred_left (g : ℤ → Y ≃ₜ Y) (m n : ℤ) (y : Y) :
    twoSidedHomeomorphEvol g (m - 1) n y = (g (m - 1)).symm (twoSidedHomeomorphEvol g m n y) := by
  rw [← twoSidedHomeomorphEvol_pred_left, Homeomorph.trans_apply]

lemma twoSidedHomeomorphEvol_apply_succ_right (g : ℤ → Y ≃ₜ Y) (m n : ℤ) (y : Y) :
    twoSidedHomeomorphEvol g m (n + 1) (g n y) = twoSidedHomeomorphEvol g m n y := by
  rw [← twoSidedHomeomorphEvol_succ_right g m n, Homeomorph.trans_apply]

lemma twoSidedHomeomorphEvol_apply_pred_right (g : ℤ → Y ≃ₜ Y) (m n : ℤ) (y : Y) :
    twoSidedHomeomorphEvol g m n (g (n - 1) y) = twoSidedHomeomorphEvol g m (n - 1) y := by
  rw [← twoSidedHomeomorphEvol_pred_right g m n, Homeomorph.trans_apply]

lemma twoSidedHomeomorphEvol_apply_comp (g : ℤ → Y ≃ₜ Y) (m k n : ℤ) (y : Y) :
    twoSidedHomeomorphEvol g m k (twoSidedHomeomorphEvol g k n y) =
      twoSidedHomeomorphEvol g m n y := by
  rw [← twoSidedHomeomorphEvol_comp g m k n, Homeomorph.trans_apply]

lemma twoSidedHomeomorphEvol_apply_symm_apply (g : ℤ → Y ≃ₜ Y) (m n : ℤ) (y : Y) :
    twoSidedHomeomorphEvol g m n (twoSidedHomeomorphEvol g n m y) = y := by
  rw [twoSidedHomeomorphEvol_apply_comp, twoSidedHomeomorphEvol_self]
  rfl

end HomeomorphEvolution

section SmoothHomeomorphEvolution

/-- The underlying homeomorphism of a linear two-sided discrete evolution agrees with the
homeomorphism evolution of the induced self-homeomorphisms. -/
theorem twoSidedDiscreteEvol_toHomeomorph
    {X : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) :
    (twoSidedDiscreteEvol A m n).toHomeomorph =
      twoSidedHomeomorphEvol (fun j ↦ (A j).toHomeomorph) m n := by
  have haux : ∀ k : ℤ, ∀ d : ℕ,
      (twoSidedDiscreteEvolAux A k d).toHomeomorph =
        twoSidedHomeomorphEvolAux (fun j ↦ (A j).toHomeomorph) k d := by
    intro k d
    induction d with
    | zero =>
      ext x
      simp
    | succ d ih =>
      ext x
      have hih : twoSidedDiscreteEvolAux A k d x =
          twoSidedHomeomorphEvolAux (fun j ↦ (A j).toHomeomorph) k d x :=
        DFunLike.congr_fun ih x
      simp [twoSidedDiscreteEvolAux_succ, twoSidedHomeomorphEvolAux_succ, hih]
  by_cases hnm : n ≤ m
  · rw [twoSidedDiscreteEvol_of_le A hnm, twoSidedHomeomorphEvol_of_le _ hnm, haux]
  · have hmn : m < n := not_le.mp hnm
    rw [twoSidedDiscreteEvol_of_lt A hmn, twoSidedHomeomorphEvol_of_lt _ hmn]
    ext x
    simp [← haux]

private lemma contDiff_twoSidedHomeomorphEvolAux
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : WithTop ℕ∞} {g : ℤ → Y ≃ₜ Y} (hg : ∀ j : ℤ, ContDiff ℝ r (g j))
    (n : ℤ) (d : ℕ) : ContDiff ℝ r (twoSidedHomeomorphEvolAux g n d) := by
  induction d with
  | zero =>
    have hcoe : (⇑(twoSidedHomeomorphEvolAux g n 0) : Y → Y) = id := rfl
    rw [hcoe]
    exact contDiff_id
  | succ d ih =>
    have hcoe : (⇑(twoSidedHomeomorphEvolAux g n (d + 1)) : Y → Y) =
        g (n + d) ∘ twoSidedHomeomorphEvolAux g n d := rfl
    rw [hcoe]
    exact (hg (n + d)).comp ih

private lemma contDiff_twoSidedHomeomorphEvolAux_symm
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : WithTop ℕ∞} {g : ℤ → Y ≃ₜ Y} (hgsymm : ∀ j : ℤ, ContDiff ℝ r (g j).symm)
    (n : ℤ) (d : ℕ) : ContDiff ℝ r (twoSidedHomeomorphEvolAux g n d).symm := by
  induction d with
  | zero =>
    have hcoe : (⇑(twoSidedHomeomorphEvolAux g n 0).symm : Y → Y) = id := rfl
    rw [hcoe]
    exact contDiff_id
  | succ d ih =>
    have hcomp : ((twoSidedHomeomorphEvolAux g n (d + 1)).symm : Y → Y) =
        (twoSidedHomeomorphEvolAux g n d).symm ∘ (g (n + d)).symm := by
      ext y
      simp [twoSidedHomeomorphEvolAux_succ]
    rw [hcomp]
    exact ih.comp (hgsymm (n + d))

/-- If every step `g j` and its inverse `(g j).symm` are `C^r`, then `twoSidedHomeomorphEvol g m n`
is `C^r` for all `m, n : ℤ`. -/
theorem contDiff_twoSidedHomeomorphEvol
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : WithTop ℕ∞} {g : ℤ → Y ≃ₜ Y}
    (hg : ∀ j : ℤ, ContDiff ℝ r (g j)) (hgsymm : ∀ j : ℤ, ContDiff ℝ r (g j).symm) :
    ∀ m n : ℤ, ContDiff ℝ r (twoSidedHomeomorphEvol g m n) := by
  intro m n
  by_cases hnm : n ≤ m
  · rw [twoSidedHomeomorphEvol_of_le g hnm]
    exact contDiff_twoSidedHomeomorphEvolAux hg n (m - n).toNat
  · rw [twoSidedHomeomorphEvol_of_lt g (not_le.mp hnm)]
    exact contDiff_twoSidedHomeomorphEvolAux_symm hgsymm m (n - m).toNat

end SmoothHomeomorphEvolution

/-! ### Non-projection discrete Green kernel -/

section GreenKernel

variable {X : Type*} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X] [Module ℝ X]

/-- The two-sided discrete Green kernel associated to `A : ℤ → X ≃L[ℝ] X` and an arbitrary
operator family `P : ℤ → X →L[ℝ] X` (requiring neither idempotency nor invariance):
`Φ_A(m, n) ∘ P_n` for `n ≤ m` and `-Φ_A(m, n) ∘ (Id - P_n)` for `m < n`. -/
def twoSidedGreenKernel (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (m n : ℤ) : X →L[ℝ] X :=
  if n ≤ m then (twoSidedDiscreteEvol A m n : X →L[ℝ] X).comp (P n)
  else -((twoSidedDiscreteEvol A m n : X →L[ℝ] X).comp (ContinuousLinearMap.id ℝ X - P n))

/-- Definitional formula for `twoSidedGreenKernel`. -/
lemma twoSidedGreenKernel_def (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (m n : ℤ) :
    twoSidedGreenKernel A P m n =
      if n ≤ m then (twoSidedDiscreteEvol A m n : X →L[ℝ] X).comp (P n)
      else -((twoSidedDiscreteEvol A m n : X →L[ℝ] X).comp
        (ContinuousLinearMap.id ℝ X - P n)) := by
  rfl

/-- Forward branch of `twoSidedGreenKernel`: for `n ≤ m`, `G(m, n) = Φ_A(m, n) ∘ P_n`. -/
lemma twoSidedGreenKernel_of_le (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    {m n : ℤ} (hnm : n ≤ m) :
    twoSidedGreenKernel A P m n = (twoSidedDiscreteEvol A m n : X →L[ℝ] X).comp (P n) := by
  simp [twoSidedGreenKernel_def, hnm]

/-- Backward branch of `twoSidedGreenKernel`: for `m < n`, `G(m, n) = -Φ_A(m, n) ∘ (Id - P_n)`. -/
lemma twoSidedGreenKernel_of_lt (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    {m n : ℤ} (hmn : m < n) :
    twoSidedGreenKernel A P m n =
      -((twoSidedDiscreteEvol A m n : X →L[ℝ] X).comp (ContinuousLinearMap.id ℝ X - P n)) := by
  simp [twoSidedGreenKernel_def, not_le.mpr hmn]

@[simp, grind =]
lemma twoSidedGreenKernel_self (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (n : ℤ) :
    twoSidedGreenKernel A P n n = P n := by
  rw [twoSidedGreenKernel_of_le A P le_rfl, twoSidedDiscreteEvol_self,
    ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_comp]

/-- Discrete Green difference-equation identity without idempotency or commutation assumptions on
`P`: for all `n, k : ℤ`, `G(n + 1, k + 1) - A_n ∘ G(n, k + 1) = δ_{n,k} Id`. -/
theorem twoSidedGreenKernel_succ_sub_comp (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (n k : ℤ) :
    twoSidedGreenKernel A P (n + 1) (k + 1) -
      (A n : X →L[ℝ] X).comp (twoSidedGreenKernel A P n (k + 1)) =
      if n = k then ContinuousLinearMap.id ℝ X else 0 := by
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · have hk1 : k + 1 ≤ n := by omega
    have hk2 : k + 1 ≤ n + 1 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hlt.ne'), twoSidedGreenKernel_of_le A P hk2,
      twoSidedGreenKernel_of_le A P hk1, ← ContinuousLinearMap.comp_assoc,
      coe_twoSidedDiscreteEvol_succ_left, sub_self]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), twoSidedGreenKernel_self,
      twoSidedGreenKernel_of_lt A P (by omega), twoSidedDiscreteEvol_self_succ,
      ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc,
      ContinuousLinearEquiv.comp_coe, ContinuousLinearEquiv.symm_trans_self _,
      ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_comp]
    abel
  · have hn1 : n < k + 1 := by omega
    have hn2 : n + 1 < k + 1 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hgt.ne), twoSidedGreenKernel_of_lt A P hn2,
      twoSidedGreenKernel_of_lt A P hn1, ContinuousLinearMap.comp_neg,
      ← ContinuousLinearMap.comp_assoc, coe_twoSidedDiscreteEvol_succ_left, sub_self]

/-- Pointwise Green difference identity: `G(n + 1, k + 1) x - A_n (G(n, k + 1) x) = δ_{n,k} x`. -/
lemma twoSidedGreenKernel_succ_sub_apply (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (n k : ℤ) (x : X) :
    twoSidedGreenKernel A P (n + 1) (k + 1) x - A n (twoSidedGreenKernel A P n (k + 1) x) =
      if n = k then x else 0 := by
  have h := DFunLike.congr_fun (twoSidedGreenKernel_succ_sub_comp A P n k) x
  by_cases hnk : n = k
  · subst hnk
    simpa using h
  · simpa [hnk] using h

/-- For any summable forcing series `f : ℤ → X`, the Green series
`x_n = ∑' k, G(n, k + 1) (f k)` solves the inhomogeneous linear equation `x_{n+1} - A_n x_n = f_n`
without requiring `P` to be idempotent or invariant. -/
theorem twoSidedGreenKernel_tsum_sub_apply [T2Space X]
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X) (n : ℤ)
    (hf₀ : Summable (fun k : ℤ ↦ twoSidedGreenKernel A P n (k + 1) (f k)))
    (hf₁ : Summable (fun k : ℤ ↦ twoSidedGreenKernel A P (n + 1) (k + 1) (f k))) :
    (∑' k : ℤ, twoSidedGreenKernel A P (n + 1) (k + 1) (f k)) -
      A n (∑' k : ℤ, twoSidedGreenKernel A P n (k + 1) (f k)) = f n := by
  have hmap : A n (∑' k : ℤ, twoSidedGreenKernel A P n (k + 1) (f k)) =
      ∑' k : ℤ, A n (twoSidedGreenKernel A P n (k + 1) (f k)) :=
    (A n : X →L[ℝ] X).map_tsum hf₀
  have hsumA : Summable (fun k : ℤ ↦ A n (twoSidedGreenKernel A P n (k + 1) (f k))) :=
    hf₀.map (A n : X →L[ℝ] X) (A n : X →L[ℝ] X).continuous
  rw [hmap, ← hf₁.tsum_sub hsumA]
  have hterm :
      (fun k : ℤ ↦
        twoSidedGreenKernel A P (n + 1) (k + 1) (f k) -
          A n (twoSidedGreenKernel A P n (k + 1) (f k))) =
        fun k : ℤ ↦ if k = n then f k else 0 := by
    funext k
    rw [twoSidedGreenKernel_succ_sub_apply]
    simp only [eq_comm]
  rw [hterm, tsum_ite_eq]

end GreenKernel

/-! ### Non-vacuity and non-projection witnesses -/

section Witnesses

/-- On any nontrivial real topological vector space `X`, the operator `2 • Id` fails to be
idempotent (`IsIdempotentElem`). -/
theorem not_isIdempotentElem_two_smul_id
    {X : Type*} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X] [Module ℝ X]
    [Nontrivial X] :
    ¬ IsIdempotentElem (2 • ContinuousLinearMap.id ℝ X) := by
  intro hidem
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have h1 := DFunLike.congr_fun hidem x
  change (2 • ContinuousLinearMap.id ℝ X) ((2 • ContinuousLinearMap.id ℝ X) x) =
    (2 • ContinuousLinearMap.id ℝ X) x at h1
  have h2 : 2 • x = 0 := by simpa [two_smul] using h1
  have h3 : (2 : ℝ) • x = 0 := by simpa [two_smul, add_smul] using h2
  exact hx (smul_eq_zero.mp h3 |>.resolve_left (by norm_num))

/-- Non-projection witness: for any nontrivial topological vector space `X` and invertible family
`A : ℤ → X ≃L[ℝ] X`, taking `P _ = 2 • Id` fails idempotency at every time step while still
satisfying the exact Green difference equation `twoSidedGreenKernel_succ_sub_comp`. -/
theorem nonIdempotent_twoSidedGreenKernel_succ_sub_comp
    {X : Type*} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X] [Module ℝ X]
    [Nontrivial X] (A : ℤ → X ≃L[ℝ] X) :
    (∀ j : ℤ, ¬ IsIdempotentElem ((fun _ : ℤ ↦ 2 • ContinuousLinearMap.id ℝ X) j)) ∧
      (∀ n k : ℤ,
        twoSidedGreenKernel A (fun _ : ℤ ↦ 2 • ContinuousLinearMap.id ℝ X) (n + 1) (k + 1) -
          (A n : X →L[ℝ] X).comp
            (twoSidedGreenKernel A (fun _ : ℤ ↦ 2 • ContinuousLinearMap.id ℝ X) n (k + 1)) =
          if n = k then ContinuousLinearMap.id ℝ X else 0) :=
  ⟨fun _ ↦ not_isIdempotentElem_two_smul_id,
    fun n k ↦ twoSidedGreenKernel_succ_sub_comp A _ n k⟩

/-- Concrete shear automorphism `(x₀, x₁) ↦ (x₀ + x₁, x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def noncommShearEquiv :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![v 0 + v 1, v 1]
      invFun := fun v ↦ ![v 0 - v 1, v 1]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp; ring }
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    (e.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm)

/-- Concrete coordinate-swap automorphism `(x₀, x₁) ↦ (x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def noncommSwapEquiv :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![v 1, v 0]
      invFun := fun v ↦ ![v 1, v 0]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    (e.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm)

/-- Alternating non-commuting step family on `EuclideanSpace ℝ (Fin 2)`, equal to
`noncommShearEquiv` at even times and `noncommSwapEquiv` at odd times. -/
noncomputable def noncommStepFamily (n : ℤ) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  if Even n then noncommShearEquiv else noncommSwapEquiv

/-- Definitional formula for `noncommStepFamily`. -/
lemma noncommStepFamily_def (n : ℤ) :
    noncommStepFamily n = if Even n then noncommShearEquiv else noncommSwapEquiv := by rfl

@[simp]
lemma noncommStepFamily_of_even {n : ℤ} (hn : Even n) :
    noncommStepFamily n = noncommShearEquiv := by
  simp [noncommStepFamily_def, hn]

@[simp]
lemma noncommStepFamily_of_odd {n : ℤ} (hn : ¬ Even n) :
    noncommStepFamily n = noncommSwapEquiv := by
  simp [noncommStepFamily_def, hn]

/-- First-coordinate projection `(x₀, x₁) ↦ (x₀, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def noncommProj :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![v 0, 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
    (L.toContinuousLinearMap.comp (EuclideanSpace.equiv (Fin 2) ℝ :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ)))

/-- Evaluation formula for `noncommShearEquiv`. -/
lemma noncommShearEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    noncommShearEquiv x = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 0 + x 1, x 1] := by
  ext i
  fin_cases i <;> simp [noncommShearEquiv]

/-- Inverse evaluation formula for `noncommShearEquiv`. -/
lemma noncommShearEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    noncommShearEquiv.symm x = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 0 - x 1, x 1] := by
  ext i
  fin_cases i <;> simp [noncommShearEquiv]

/-- Evaluation formula for `noncommSwapEquiv`. -/
lemma noncommSwapEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    noncommSwapEquiv x = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1, x 0] := by
  ext i
  fin_cases i <;> simp [noncommSwapEquiv]

/-- Inverse evaluation formula for `noncommSwapEquiv`. -/
lemma noncommSwapEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    noncommSwapEquiv.symm x = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1, x 0] := by
  ext i
  fin_cases i <;> simp [noncommSwapEquiv]

/-- Evaluation formula for `noncommProj`. -/
lemma noncommProj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    noncommProj x = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 0, 0] := by
  ext i
  fin_cases i <;> simp [noncommProj]

/-- The shear and coordinate-swap automorphisms on `EuclideanSpace ℝ (Fin 2)` do not commute. -/
theorem noncommShearEquiv_trans_swap_ne :
    noncommShearEquiv.trans noncommSwapEquiv ≠ noncommSwapEquiv.trans noncommShearEquiv := by
  intro heq
  let e0 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  have h := congrArg (fun T ↦ T e0 0) heq
  simp [e0, noncommShearEquiv_apply, noncommSwapEquiv_apply] at h

/-- Explicit forward and backward evaluation of `twoSidedDiscreteEvol` for the non-commuting
`EuclideanSpace ℝ (Fin 2)` family `noncommStepFamily`. -/
theorem twoSidedDiscreteEvol_noncommStepFamily_eval :
    let e0 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let e1 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    let e11 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    twoSidedDiscreteEvol noncommStepFamily 2 0 = noncommShearEquiv.trans noncommSwapEquiv ∧
      twoSidedDiscreteEvol noncommStepFamily 3 1 = noncommSwapEquiv.trans noncommShearEquiv ∧
      twoSidedDiscreteEvol noncommStepFamily 2 0 e0 = e1 ∧
      twoSidedDiscreteEvol noncommStepFamily 3 1 e0 = e11 ∧
      twoSidedDiscreteEvol noncommStepFamily 0 2 e1 = e0 := by
  have h20 : twoSidedDiscreteEvol noncommStepFamily 2 0 =
      noncommShearEquiv.trans noncommSwapEquiv := by
    rw [show (2 : ℤ) = 0 + 1 + 1 by norm_num, ← twoSidedDiscreteEvol_succ_left,
      twoSidedDiscreteEvol_succ_self]
    simp [noncommStepFamily]
  have h31 : twoSidedDiscreteEvol noncommStepFamily 3 1 =
      noncommSwapEquiv.trans noncommShearEquiv := by
    rw [show (3 : ℤ) = 1 + 1 + 1 by norm_num, ← twoSidedDiscreteEvol_succ_left,
      twoSidedDiscreteEvol_succ_self]
    have hnot1 : ¬ Even (1 : ℤ) := by decide
    have hev2 : Even (2 : ℤ) := by decide
    simp [noncommStepFamily, hnot1, hev2]
  have h02 : twoSidedDiscreteEvol noncommStepFamily 0 2 =
      noncommSwapEquiv.symm.trans noncommShearEquiv.symm := by
    rw [← twoSidedDiscreteEvol_symm, h20]
    ext x
    simp
  refine ⟨h20, h31, ?_, ?_, ?_⟩
  · rw [h20]
    ext i
    fin_cases i <;> simp [noncommShearEquiv_apply, noncommSwapEquiv_apply]
  · rw [h31]
    ext i
    fin_cases i <;> simp [noncommShearEquiv_apply, noncommSwapEquiv_apply]
  · rw [h02]
    ext i
    fin_cases i <;> simp [noncommShearEquiv_symm_apply, noncommSwapEquiv_symm_apply]

/-- Explicit forward and backward Green-kernel evaluation on `EuclideanSpace ℝ (Fin 2)` for the
non-commuting system `(noncommStepFamily, fun _ ↦ noncommProj)`. -/
theorem twoSidedGreenKernel_noncommStepFamily_eval :
    let e0 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let e1 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    let e11 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    let P : ℤ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦ noncommProj
    twoSidedGreenKernel noncommStepFamily P 2 0 e0 = e1 ∧
      twoSidedGreenKernel noncommStepFamily P 2 0 e1 = 0 ∧
      twoSidedGreenKernel noncommStepFamily P 0 2 e11 = -e0 := by
  have heval := twoSidedDiscreteEvol_noncommStepFamily_eval
  have h20 := heval.1
  have h02 : twoSidedDiscreteEvol noncommStepFamily 0 2 =
      noncommSwapEquiv.symm.trans noncommShearEquiv.symm := by
    rw [← twoSidedDiscreteEvol_symm, h20]
    ext x
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [twoSidedGreenKernel_of_le _ _ (by norm_num), ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, h20]
    ext i
    fin_cases i <;> simp [noncommProj_apply, noncommShearEquiv_apply, noncommSwapEquiv_apply]
  · rw [twoSidedGreenKernel_of_le _ _ (by norm_num), ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, h20]
    ext i
    fin_cases i <;> simp [noncommProj_apply, noncommShearEquiv_apply, noncommSwapEquiv_apply]
  · rw [twoSidedGreenKernel_of_lt _ _ (by norm_num), neg_apply,
      ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, h02]
    ext i
    fin_cases i <;> simp [noncommProj_apply, noncommShearEquiv_symm_apply,
      noncommSwapEquiv_symm_apply]

/-- Concrete `EuclideanSpace ℝ (Fin 2)` series witness showing `twoSidedGreenKernel_tsum_sub_apply`
holds for the non-commuting system `(noncommStepFamily, fun _ ↦ 2 • ContinuousLinearMap.id ℝ _)`
driven by a point-supported forcing `Pi.single 0 v`. -/
theorem twoSidedGreenKernel_noncommStepFamily_tsum
    (v : EuclideanSpace ℝ (Fin 2)) (n : ℤ) :
    let P : ℤ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ 2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let f : ℤ → EuclideanSpace ℝ (Fin 2) := Pi.single 0 v
    (∑' k : ℤ, twoSidedGreenKernel noncommStepFamily P (n + 1) (k + 1) (f k)) -
      noncommStepFamily n
        (∑' k : ℤ, twoSidedGreenKernel noncommStepFamily P n (k + 1) (f k)) = f n := by
  classical
  intro P f
  have hsum (m : ℤ) :
      Summable (fun k : ℤ ↦ twoSidedGreenKernel noncommStepFamily P m (k + 1) (f k)) := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [f, Pi.single_eq_of_ne hk0]
  exact twoSidedGreenKernel_tsum_sub_apply noncommStepFamily P f n (hsum n) (hsum (n + 1))

end Witnesses

end PaperLib.Dynamics
