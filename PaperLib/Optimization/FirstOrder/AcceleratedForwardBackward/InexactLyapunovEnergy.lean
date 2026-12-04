/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal

import PaperLib.Optimization.FirstOrder.AcceleratedForwardBackward.QuasiFejerOpial

/-!
# Perturbed Forward-Backward Descent and Error-Compensated Lyapunov Energy

Building on `PaperLib.Optimization.FirstOrder.AcceleratedProximal` and
`PaperLib.Optimization.FirstOrder.AcceleratedForwardBackward.QuasiFejerOpial`, this module
develops the perturbed three-point descent inequality and the discrete affine-anchor Lyapunov
energy theory for exact and inexact accelerated forward-backward splitting:

1. **Inexact forward-backward operators, trajectories, anchors, and Lyapunov energy**:
   `PaperLib.Optimization.inexactProxGradStep`, `PaperLib.Optimization.inexactGradMapping`,
   `PaperLib.Optimization.IsInexactAFBSeq`, canonical trajectory generators
   `PaperLib.Optimization.inexactAFBState`, `PaperLib.Optimization.inexactAFBX`,
   `PaperLib.Optimization.inexactAFBY`, the affine anchor sequence
   `PaperLib.Optimization.afbAnchor`, and the Lyapunov energy
   `PaperLib.Optimization.afbLyapunovEnergy`, together with exact equivalence to
   `TauCeti.IsAcceleratedProxGradSeq` when `e = 0` and `3 ≤ α`.
2. **Perturbed three-point inequality and one-step Lyapunov dissipation**:
   `PaperLib.Optimization.compositeObj_inexactProxGradStep_le`,
   `PaperLib.Optimization.afbAnchor_succ_eq_sub`,
   `PaperLib.Optimization.afbLyapunovEnergy_one_le`, and
   `PaperLib.Optimization.afbLyapunovEnergy_succ_add_le`.
3. **Exact and summable-moment error-compensated energy bounds**:
   `PaperLib.Optimization.antitone_afbLyapunovEnergy_succ_exact`,
   `PaperLib.Optimization.compositeObj_sub_le_afb_exact`,
   `PaperLib.Optimization.tsum_mul_compositeObj_sub_le_afb_exact`, Gronwall anchor boundedness
   `PaperLib.Optimization.norm_afbAnchor_sub_le_tsum`, tail error series
   `PaperLib.Optimization.afbErrorTail`, compensated energy
   `PaperLib.Optimization.afbCompensatedEnergy`, convergence of both energies, inverse-square
   value decay, and `∑ k * (Θ(x_k) - Θ(xStar)) < ∞` for `α > 3`.

## Main definitions

* `PaperLib.Optimization.inexactProxGradStep`, `PaperLib.Optimization.inexactGradMapping`,
  `PaperLib.Optimization.IsInexactAFBSeq`, `PaperLib.Optimization.inexactAFBState`,
  `PaperLib.Optimization.inexactAFBX`, `PaperLib.Optimization.inexactAFBY`,
  `PaperLib.Optimization.afbAnchor`, `PaperLib.Optimization.afbLyapunovEnergy`,
  `PaperLib.Optimization.afbErrorTail`, `PaperLib.Optimization.afbCompensatedEnergy`.

## Main results

* `PaperLib.Optimization.compositeObj_inexactProxGradStep_le`,
  `PaperLib.Optimization.afbAnchor_succ_eq_sub`,
  `PaperLib.Optimization.afbLyapunovEnergy_one_le`,
  `PaperLib.Optimization.afbLyapunovEnergy_succ_add_le`.
* `PaperLib.Optimization.compositeObj_sub_le_afb_exact`,
  `PaperLib.Optimization.tsum_mul_compositeObj_sub_le_afb_exact`,
  `PaperLib.Optimization.norm_afbAnchor_sub_le_tsum`,
  `PaperLib.Optimization.summable_mul_compositeObj_sub_inexact`.

## References

* A. Beck and M. Teboulle, *A Fast Iterative Shrinkage-Thresholding Algorithm for Linear Inverse
  Problems*, SIAM J. Imaging Sci. 2 (2009), 183–202, DOI `10.1137/080716542`.
* A. Chambolle and Ch. Dossal, *On the convergence of the iterates of the "Fast Iterative
  Shrinkage/Thresholding Algorithm"*, J. Optim. Theory Appl. 166 (2015), 968–982,
  DOI `10.1007/s10957-015-0746-4`.
* H. Attouch and J. Peypouquet, *The rate of convergence of Nesterov's accelerated
  forward-backward method is actually faster than `1/k^2`*, SIAM J. Optim. 26 (2016), 1824–1834,
  DOI `10.1137/15M1046095`.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, DOI `10.1007/978-3-319-48311-5`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped BigOperators InnerProductSpace NNReal

namespace PaperLib.Optimization

/-! ### 1. Perturbed Forward-Backward Operators, Trajectories, Anchors, and Lyapunov Energy -/

section TrajectoryDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Perturbed forward-backward proximal-gradient step
`T_{s, e}(y) = prox_{s ψ}(y - s • (g y - e))`. -/
def inexactProxGradStep (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (y e : H) : H :=
  TauCeti.proximalMap ψ s (y - (s : ℝ) • (g y - e))

/-- Defining formula for `PaperLib.Optimization.inexactProxGradStep`. -/
theorem inexactProxGradStep_def (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (y e : H) :
    inexactProxGradStep g ψ s y e = TauCeti.proximalMap ψ s (y - (s : ℝ) • (g y - e)) := by
  rw [inexactProxGradStep]

/-- Reduction of `inexactProxGradStep` to `TauCeti.proxGradStep` with shifted gradient `g - e`. -/
theorem inexactProxGradStep_eq_proxGradStep (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (y e : H) :
    inexactProxGradStep g ψ s y e = TauCeti.proxGradStep (fun u ↦ g u - e) ψ s y := by
  rw [inexactProxGradStep, TauCeti.proxGradStep_def]

/-- At zero error `e = 0`, `inexactProxGradStep` reduces to `TauCeti.proxGradStep`. -/
@[simp, grind =] theorem inexactProxGradStep_zero_err (g : H → H) (ψ : H → EReal) (s : ℝ≥0)
    (y : H) : inexactProxGradStep g ψ s y 0 = TauCeti.proxGradStep g ψ s y := by
  simp [inexactProxGradStep_def, TauCeti.proxGradStep_def]

/-- Effective gradient mapping `G̃_{s, e}(y) = s⁻¹ • (y - inexactProxGradStep g ψ s y e)`
(or `0` when `s = 0`). -/
def inexactGradMapping (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (y e : H) : H :=
  if s = 0 then 0 else (s : ℝ)⁻¹ • (y - inexactProxGradStep g ψ s y e)

/-- Defining formula for `PaperLib.Optimization.inexactGradMapping`. -/
theorem inexactGradMapping_def (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (y e : H) :
    inexactGradMapping g ψ s y e =
      if s = 0 then 0 else (s : ℝ)⁻¹ • (y - inexactProxGradStep g ψ s y e) := by
  rw [inexactGradMapping]

/-- Reduction of `inexactGradMapping` to `TauCeti.gradMapping` with shifted gradient `g - e`. -/
theorem inexactGradMapping_eq_gradMapping (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (y e : H) :
    inexactGradMapping g ψ s y e = TauCeti.gradMapping (fun u ↦ g u - e) ψ s y := by
  rw [inexactGradMapping, inexactProxGradStep_eq_proxGradStep, TauCeti.gradMapping_def]

/-- Formula `inexactGradMapping g ψ s y e = (s : ℝ)⁻¹ • (y - inexactProxGradStep g ψ s y e)`
whenever `0 < s`. -/
theorem inexactGradMapping_of_pos (g : H → H) (ψ : H → EReal) {s : ℝ≥0} (hs : 0 < s) (y e : H) :
    inexactGradMapping g ψ s y e = (s : ℝ)⁻¹ • (y - inexactProxGradStep g ψ s y e) :=
  TauCeti.gradMapping_of_pos (fun u ↦ g u - e) ψ hs y

/-- At zero error `e = 0`, `inexactGradMapping` reduces to `TauCeti.gradMapping`. -/
@[simp, grind =] theorem inexactGradMapping_zero_err (g : H → H) (ψ : H → EReal) (s : ℝ≥0)
    (y : H) : inexactGradMapping g ψ s y 0 = TauCeti.gradMapping g ψ s y := by
  simp [inexactGradMapping_def, TauCeti.gradMapping_def]

/-- Step reconstruction `inexactProxGradStep g ψ s y e = y - s • inexactGradMapping g ψ s y e`
for `0 < s`. -/
theorem inexactProxGradStep_eq_sub_smul (g : H → H) (ψ : H → EReal) {s : ℝ≥0} (hs : 0 < s)
    (y e : H) :
    inexactProxGradStep g ψ s y e = y - (s : ℝ) • inexactGradMapping g ψ s y e :=
  TauCeti.proxGradStep_eq_sub_smul_gradMapping (fun u ↦ g u - e) ψ hs y

/-- **Inexact accelerated forward-backward trajectory** `(x, y)` with step size `s`, friction
parameter `α`, and additive forward-step errors `e : ℕ → H`:
`y 0 = x 0`, `x (k + 1) = inexactProxGradStep g ψ s (y k) (e k)`, and
`y (k + 1) = x (k + 1) + (k / (k + α)) • (x (k + 1) - x k)` for all `k : ℕ`. -/
def IsInexactAFBSeq (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (α : ℝ) (x y e : ℕ → H) : Prop :=
  y 0 = x 0 ∧
    ∀ k : ℕ, x (k + 1) = inexactProxGradStep g ψ s (y k) (e k) ∧
      y (k + 1) = x (k + 1) + ((k : ℝ) / ((k : ℝ) + α)) • (x (k + 1) - x k)

/-- Defining formula for `PaperLib.Optimization.IsInexactAFBSeq`. -/
theorem isInexactAFBSeq_def (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (α : ℝ) (x y e : ℕ → H) :
    IsInexactAFBSeq g ψ s α x y e =
      (y 0 = x 0 ∧
        ∀ k : ℕ, x (k + 1) = inexactProxGradStep g ψ s (y k) (e k) ∧
          y (k + 1) = x (k + 1) + ((k : ℝ) / ((k : ℝ) + α)) • (x (k + 1) - x k)) := by
  rw [IsInexactAFBSeq]

namespace IsInexactAFBSeq

/-- Initial extrapolation equality `y 0 = x 0`. -/
theorem y_zero {g : H → H} {ψ : H → EReal} {s : ℝ≥0} {α : ℝ} {x y e : ℕ → H}
    (h : IsInexactAFBSeq g ψ s α x y e) : y 0 = x 0 := h.1

/-- Primal perturbed proximal-gradient step `x (k + 1) = inexactProxGradStep g ψ s (y k) (e k)`. -/
theorem x_succ {g : H → H} {ψ : H → EReal} {s : ℝ≥0} {α : ℝ} {x y e : ℕ → H}
    (h : IsInexactAFBSeq g ψ s α x y e) (k : ℕ) :
    x (k + 1) = inexactProxGradStep g ψ s (y k) (e k) := (h.2 k).1

/-- Inertial extrapolation step `y (k + 1) = x (k + 1) + (k / (k + α)) • (x (k + 1) - x k)`. -/
theorem y_succ {g : H → H} {ψ : H → EReal} {s : ℝ≥0} {α : ℝ} {x y e : ℕ → H}
    (h : IsInexactAFBSeq g ψ s α x y e) (k : ℕ) :
    y (k + 1) = x (k + 1) + ((k : ℝ) / ((k : ℝ) + α)) • (x (k + 1) - x k) := (h.2 k).2

/-- Because the `k = 0` momentum coefficient vanishes, `y 1 = x 1`. -/
theorem y_one {g : H → H} {ψ : H → EReal} {s : ℝ≥0} {α : ℝ} {x y e : ℕ → H}
    (h : IsInexactAFBSeq g ψ s α x y e) : y 1 = x 1 := by
  rw [h.y_succ 0, Nat.cast_zero, zero_div, zero_smul, add_zero]

end IsInexactAFBSeq

/-- Exact equivalence between error-free `IsInexactAFBSeq` (`e = 0`) and
`TauCeti.IsAcceleratedProxGradSeq` with Chambolle–Dossal weight `chambolleDossalWeight (α - 1)`
whenever `3 ≤ α`. -/
theorem isInexactAFBSeq_zero_iff_isAcceleratedProxGradSeq {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {α : ℝ} (hα : 3 ≤ α) {x y : ℕ → H} :
    IsInexactAFBSeq g ψ s α x y 0 ↔
      TauCeti.IsAcceleratedProxGradSeq g ψ s x y (TauCeti.chambolleDossalWeight (α - 1)) := by
  have hα2 : 2 ≤ α - 1 := by linarith
  have hα1_ne : α - 1 ≠ 0 := by linarith
  have hwt : TauCeti.IsNesterovWeightSeq (TauCeti.chambolleDossalWeight (α - 1)) :=
    TauCeti.isNesterovWeightSeq_chambolleDossalWeight hα2
  have hcoeff : ∀ k : ℕ,
      (TauCeti.chambolleDossalWeight (α - 1) k - 1) /
          TauCeti.chambolleDossalWeight (α - 1) (k + 1) =
        (k : ℝ) / ((k : ℝ) + α) := fun k ↦ by
    have hden_pos : 0 < (k : ℝ) + α := by linarith [Nat.cast_nonneg (α := ℝ) k]
    simp only [TauCeti.chambolleDossalWeight_def, Nat.cast_add, Nat.cast_one]
    have h1 : ((k : ℝ) + (α - 1)) / (α - 1) - 1 = (k : ℝ) / (α - 1) := by
      field_simp [hα1_ne]; ring
    have h2 : (k : ℝ) + 1 + (α - 1) = (k : ℝ) + α := by ring
    rw [h1, h2]
    field_simp [hα1_ne, hden_pos.ne']
  constructor
  · intro h
    refine ⟨h.y_zero, hwt, fun k ↦ ⟨?_, ?_⟩⟩
    · simpa using h.x_succ k
    · rw [hcoeff k]; exact h.y_succ k
  · intro h
    refine ⟨h.y_zero, fun k ↦ ⟨?_, ?_⟩⟩
    · simpa using h.x_succ k
    · rw [← hcoeff k]; exact h.y_succ k

/-- Canonical coupled state recursion `(x_k, y_k)` for inexact accelerated forward-backward
splitting from `(x₀, x₀)`. -/
def inexactAFBState (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (α : ℝ) (e : ℕ → H) (x₀ : H) :
    ℕ → H × H
  | 0 => (x₀, x₀)
  | k + 1 =>
    let p := inexactAFBState g ψ s α e x₀ k
    let xNext := inexactProxGradStep g ψ s p.2 (e k)
    (xNext, xNext + ((k : ℝ) / ((k : ℝ) + α)) • (xNext - p.1))

/-- Recursive characterization of `PaperLib.Optimization.inexactAFBState`. -/
theorem inexactAFBState_def (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (α : ℝ) (e : ℕ → H)
    (x₀ : H) (k : ℕ) :
    inexactAFBState g ψ s α e x₀ k =
      Nat.casesOn k (x₀, x₀) fun m ↦
        let p := inexactAFBState g ψ s α e x₀ m
        let xNext := inexactProxGradStep g ψ s p.2 (e m)
        (xNext, xNext + ((m : ℝ) / ((m : ℝ) + α)) • (xNext - p.1)) := by
  cases k <;> rfl

/-- Primal iterate sequence `x_k` of the canonical inexact accelerated forward-backward run. -/
def inexactAFBX (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (α : ℝ) (e : ℕ → H) (x₀ : H) (k : ℕ) :
    H :=
  (inexactAFBState g ψ s α e x₀ k).1

/-- Defining formula for `PaperLib.Optimization.inexactAFBX`. -/
theorem inexactAFBX_def (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (α : ℝ) (e : ℕ → H) (x₀ : H)
    (k : ℕ) : inexactAFBX g ψ s α e x₀ k = (inexactAFBState g ψ s α e x₀ k).1 := by
  rw [inexactAFBX]

/-- Extrapolated sequence `y_k` of the canonical inexact accelerated forward-backward run. -/
def inexactAFBY (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (α : ℝ) (e : ℕ → H) (x₀ : H) (k : ℕ) :
    H :=
  (inexactAFBState g ψ s α e x₀ k).2

/-- Defining formula for `PaperLib.Optimization.inexactAFBY`. -/
theorem inexactAFBY_def (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (α : ℝ) (e : ℕ → H) (x₀ : H)
    (k : ℕ) : inexactAFBY g ψ s α e x₀ k = (inexactAFBState g ψ s α e x₀ k).2 := by
  rw [inexactAFBY]

/-- Initial iterate `inexactAFBX g ψ s α e x₀ 0 = x₀`. -/
@[simp, grind =] theorem inexactAFBX_zero (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (α : ℝ)
    (e : ℕ → H) (x₀ : H) : inexactAFBX g ψ s α e x₀ 0 = x₀ := by
  rw [inexactAFBX, inexactAFBState]

/-- Initial extrapolated iterate `inexactAFBY g ψ s α e x₀ 0 = x₀`. -/
@[simp, grind =] theorem inexactAFBY_zero (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (α : ℝ)
    (e : ℕ → H) (x₀ : H) : inexactAFBY g ψ s α e x₀ 0 = x₀ := by
  rw [inexactAFBY, inexactAFBState]

/-- Primal successor formula for `inexactAFBX`. -/
@[simp, grind =] theorem inexactAFBX_succ (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (α : ℝ)
    (e : ℕ → H) (x₀ : H) (k : ℕ) :
    inexactAFBX g ψ s α e x₀ (k + 1) =
      inexactProxGradStep g ψ s (inexactAFBY g ψ s α e x₀ k) (e k) := by
  rw [inexactAFBX, inexactAFBY, inexactAFBState]

/-- Extrapolated successor formula for `inexactAFBY`. -/
@[simp, grind =] theorem inexactAFBY_succ (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (α : ℝ)
    (e : ℕ → H) (x₀ : H) (k : ℕ) :
    inexactAFBY g ψ s α e x₀ (k + 1) =
      inexactAFBX g ψ s α e x₀ (k + 1) +
        ((k : ℝ) / ((k : ℝ) + α)) •
          (inexactAFBX g ψ s α e x₀ (k + 1) - inexactAFBX g ψ s α e x₀ k) := by
  simp only [inexactAFBY, inexactAFBX, inexactAFBState]

/-- The canonical pair `(inexactAFBX, inexactAFBY)` satisfies `IsInexactAFBSeq`. -/
theorem isInexactAFBSeq_inexactAFB (g : H → H) (ψ : H → EReal) (s : ℝ≥0) (α : ℝ)
    (e : ℕ → H) (x₀ : H) :
    IsInexactAFBSeq g ψ s α (inexactAFBX g ψ s α e x₀) (inexactAFBY g ψ s α e x₀) e :=
  ⟨rfl, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- Affine anchor sequence for accelerated forward-backward splitting:
`afbAnchor α x 0 = x 0` and `afbAnchor α x (k + 1) = x (k + 1) + (k / (α - 1)) • (x (k + 1) - x k)`.
-/
def afbAnchor (α : ℝ) (x : ℕ → H) : ℕ → H
  | 0 => x 0
  | k + 1 => x (k + 1) + ((k : ℝ) / (α - 1)) • (x (k + 1) - x k)

/-- Initial anchor `afbAnchor α x 0 = x 0`. -/
@[simp, grind =] theorem afbAnchor_zero (α : ℝ) (x : ℕ → H) : afbAnchor α x 0 = x 0 := by
  rw [afbAnchor]

/-- Successor formula `afbAnchor α x (k + 1) = x (k + 1) + (k / (α - 1)) • (x (k + 1) - x k)`. -/
@[simp, grind =] theorem afbAnchor_succ (α : ℝ) (x : ℕ → H) (k : ℕ) :
    afbAnchor α x (k + 1) = x (k + 1) + ((k : ℝ) / (α - 1)) • (x (k + 1) - x k) := by
  rw [afbAnchor]

/-- Recursive characterization of `PaperLib.Optimization.afbAnchor`. -/
theorem afbAnchor_def (α : ℝ) (x : ℕ → H) (k : ℕ) :
    afbAnchor α x k =
      Nat.casesOn k (x 0) fun m ↦ x (m + 1) + ((m : ℝ) / (α - 1)) • (x (m + 1) - x m) := by
  cases k <;> rfl

/-- At `k = 1`, `afbAnchor α x 1 = x 1`. -/
theorem afbAnchor_one (α : ℝ) (x : ℕ → H) : afbAnchor α x 1 = x 1 := by
  rw [afbAnchor_succ, Nat.cast_zero, zero_div, zero_smul, add_zero]

/-- Whenever `1 < α`, `afbAnchor α x` coincides with `TauCeti.nesterovAnchor x` for weight
`TauCeti.chambolleDossalWeight (α - 1)`. -/
theorem afbAnchor_eq_nesterovAnchor {α : ℝ} (hα : 1 < α) (x : ℕ → H) (k : ℕ) :
    afbAnchor α x k = TauCeti.nesterovAnchor x (TauCeti.chambolleDossalWeight (α - 1)) k := by
  cases k with
  | zero => rfl
  | succ m =>
    have hne : α - 1 ≠ 0 := by linarith
    rw [afbAnchor_succ, TauCeti.nesterovAnchor_succ, TauCeti.chambolleDossalWeight_def]
    have hid : ((m : ℝ) + (α - 1)) / (α - 1) = 1 + (m : ℝ) / (α - 1) := by
      field_simp [hne]; ring
    rw [hid, add_smul, one_smul]
    abel

/-- Along any `IsInexactAFBSeq` with `1 < α`,
`afbAnchor α x k = ((k + α - 1) / (α - 1)) • y k - (k / (α - 1)) • x k` for all `k : ℕ`. -/
theorem afbAnchor_eq_linear_comb {g : H → H} {ψ : H → EReal} {s : ℝ≥0} {α : ℝ} (hα : 1 < α)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) (k : ℕ) :
    afbAnchor α x k =
      (((k : ℝ) + α - 1) / (α - 1)) • y k - ((k : ℝ) / (α - 1)) • x k := by
  have hne : α - 1 ≠ 0 := by linarith
  cases k with
  | zero =>
    rw [afbAnchor_zero, htraj.y_zero, Nat.cast_zero, zero_add, zero_div, zero_smul, sub_zero,
      div_self hne, one_smul]
  | succ m =>
    have hmα : (m : ℝ) + α ≠ 0 := by
      have : 0 < (m : ℝ) + α := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact this.ne'
    rw [afbAnchor_succ, htraj.y_succ m]
    simp only [Nat.cast_add, Nat.cast_one]
    have hc1 : ((m : ℝ) + 1 + α - 1) / (α - 1) = ((m : ℝ) + α) / (α - 1) := by ring
    have hc2 : (((m : ℝ) + α) / (α - 1)) * ((m : ℝ) / ((m : ℝ) + α)) =
        (m : ℝ) / (α - 1) := by field_simp [hne, hmα]
    have hc3 : ((m : ℝ) + α) / (α - 1) - ((m : ℝ) + 1) / (α - 1) = 1 := by
      field_simp [hne]; ring
    rw [hc1, smul_add, smul_smul, hc2]
    have hx_sub : (((m : ℝ) + α) / (α - 1)) • x (m + 1) -
        (((m : ℝ) + 1) / (α - 1)) • x (m + 1) = x (m + 1) := by
      rw [← sub_smul, hc3, one_smul]
    exact (calc (((m : ℝ) + α) / (α - 1)) • x (m + 1) +
            ((m : ℝ) / (α - 1)) • (x (m + 1) - x m) -
            (((m : ℝ) + 1) / (α - 1)) • x (m + 1)
        = ((((m : ℝ) + α) / (α - 1)) • x (m + 1) -
            (((m : ℝ) + 1) / (α - 1)) • x (m + 1)) +
            ((m : ℝ) / (α - 1)) • (x (m + 1) - x m) := by abel
      _ = x (m + 1) + ((m : ℝ) / (α - 1)) • (x (m + 1) - x m) := by rw [hx_sub]).symm

/-- **Exact anchor step identity**: for `1 < α` and `0 < s`,
`afbAnchor α x (k + 1) = afbAnchor α x k - (s * (k + α - 1) / (α - 1)) • G̃_k` for all `k : ℕ`. -/
theorem afbAnchor_succ_eq_sub {g : H → H} {ψ : H → EReal} {s : ℝ≥0} {α : ℝ}
    (hs : 0 < s) (hα : 1 < α) {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) (k : ℕ) :
    afbAnchor α x (k + 1) =
      afbAnchor α x k -
        ((s : ℝ) * ((k : ℝ) + α - 1) / (α - 1)) • inexactGradMapping g ψ s (y k) (e k) := by
  have hne : α - 1 ≠ 0 := by linarith
  rw [afbAnchor_eq_linear_comb hα htraj k, afbAnchor_succ]
  have hx : x (k + 1) = y k - (s : ℝ) • inexactGradMapping g ψ s (y k) (e k) := by
    rw [htraj.x_succ k, inexactProxGradStep_eq_sub_smul g ψ hs (y k) (e k)]
  have hcomb : x (k + 1) + ((k : ℝ) / (α - 1)) • (x (k + 1) - x k) =
      (((k : ℝ) + α - 1) / (α - 1)) • x (k + 1) - ((k : ℝ) / (α - 1)) • x k := by
    have h1 : 1 + (k : ℝ) / (α - 1) = ((k : ℝ) + α - 1) / (α - 1) := by
      field_simp [hne]; ring
    calc x (k + 1) + ((k : ℝ) / (α - 1)) • (x (k + 1) - x k)
        = (1 + (k : ℝ) / (α - 1)) • x (k + 1) - ((k : ℝ) / (α - 1)) • x k := by module
      _ = (((k : ℝ) + α - 1) / (α - 1)) • x (k + 1) - ((k : ℝ) / (α - 1)) • x k := by rw [h1]
  rw [hcomb, hx, smul_sub, smul_smul]
  have hmul : (((k : ℝ) + α - 1) / (α - 1)) * (s : ℝ) =
      (s : ℝ) * ((k : ℝ) + α - 1) / (α - 1) := by ring
  rw [hmul]
  abel

/-- Equivalence of the error summability conditions `∑ (j + α - 1) * ‖e_j‖ < ∞` and
`∑ k * ‖e_k‖ < ∞` for `1 < α`. -/
theorem summable_add_sub_one_mul_norm_iff {E : Type*} [SeminormedAddCommGroup E]
    {α : ℝ} (hα : 1 < α) {e : ℕ → E} :
    Summable (fun j : ℕ ↦ ((j : ℝ) + α - 1) * ‖e j‖) ↔
      Summable (fun k : ℕ ↦ (k : ℝ) * ‖e k‖) := by
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) h
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (e j))
  · intro h
    have hshift : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) + α - 1) * ‖e (m + 1)‖ := by
      refine Summable.of_nonneg_of_le (fun m ↦ by
          exact mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]) (norm_nonneg _))
        (fun m ↦ ?_) (((summable_nat_add_iff 1).2 h).mul_left α)
      have hle : ((m + 1 : ℕ) : ℝ) + α - 1 ≤ α * ((m + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      calc (((m + 1 : ℕ) : ℝ) + α - 1) * ‖e (m + 1)‖
          ≤ (α * ((m + 1 : ℕ) : ℝ)) * ‖e (m + 1)‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ = α * (((m + 1 : ℕ) : ℝ) * ‖e (m + 1)‖) := by ring
    exact (summable_nat_add_iff 1).1 hshift

/-- **Discrete affine-anchor Lyapunov energy**:
`afbLyapunovEnergy f ψ s α x xStar k =
  (2 * s / (α - 1)) * (k + α - 2)^2 * (compositeObj f ψ (x k) - compositeObj f ψ xStar) +
    (α - 1) * ‖afbAnchor α x k - xStar‖^2`. -/
def afbLyapunovEnergy (f : H → ℝ) (ψ : H → EReal) (s : ℝ≥0) (α : ℝ)
    (x : ℕ → H) (xStar : H) (k : ℕ) : ℝ :=
  (2 * (s : ℝ) / (α - 1)) * ((k : ℝ) + α - 2) ^ 2 *
      (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar) +
    (α - 1) * ‖afbAnchor α x k - xStar‖ ^ 2

/-- Defining formula for `PaperLib.Optimization.afbLyapunovEnergy`. -/
theorem afbLyapunovEnergy_def (f : H → ℝ) (ψ : H → EReal) (s : ℝ≥0) (α : ℝ)
    (x : ℕ → H) (xStar : H) (k : ℕ) :
    afbLyapunovEnergy f ψ s α x xStar k =
      (2 * (s : ℝ) / (α - 1)) * ((k : ℝ) + α - 2) ^ 2 *
          (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar) +
        (α - 1) * ‖afbAnchor α x k - xStar‖ ^ 2 := by
  rw [afbLyapunovEnergy]

end TrajectoryDefs

/-! ### 2. Perturbed Three-Point Descent and One-Step Lyapunov Dissipation -/

section PerturbedDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every perturbed proximal-gradient step lands in `{w | ψ w ≠ ⊤}` (`0 < s`). -/
theorem apply_inexactProxGradStep_ne_top (g : H → H) {ψ : H → EReal} {s : ℝ≥0}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (y e : H) :
    ψ (inexactProxGradStep g ψ s y e) ≠ ⊤ :=
  TauCeti.apply_proxGradStep_ne_top (fun u ↦ g u - e) hψ hlsc hconv hs y

/-- Every iterate `x (m + 1)` (`m : ℕ`) of an `IsInexactAFBSeq` trajectory lies in `dom ψ`. -/
theorem apply_x_succ_ne_top_of_isInexactAFBSeq {g : H → H} {ψ : H → EReal} {s : ℝ≥0} {α : ℝ}
    {x y e : ℕ → H} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s)
    (htraj : IsInexactAFBSeq g ψ s α x y e) (m : ℕ) :
    ψ (x (m + 1)) ≠ ⊤ := by
  rw [htraj.x_succ m]
  exact apply_inexactProxGradStep_ne_top g hψ hlsc hconv hs (y m) (e m)

/-- Subdifferential optimality for the perturbed forward-backward step:
`inexactGradMapping g ψ s y e - g y + e ∈ subdifferential (innerₗ H) ψ (inexactProxGradStep ...)`.
-/
theorem inexactGradMapping_sub_add_mem_subdifferential (g : H → H) {ψ : H → EReal} {s : ℝ≥0}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (y e : H) :
    inexactGradMapping g ψ s y e - g y + e ∈
      TauCeti.subdifferential (innerₗ H) ψ (inexactProxGradStep g ψ s y e) := by
  have hsub := TauCeti.gradMapping_sub_mem_subdifferential (fun u ↦ g u - e) hψ hlsc hconv hs y
  rwa [← inexactGradMapping_eq_gradMapping, ← inexactProxGradStep_eq_proxGradStep,
    sub_sub_eq_add_sub, add_sub_right_comm] at hsub

/-- Norm-contraction form of the perturbed three-point inequality (`s * L ≤ 1`, `0 < s`):
`2 * s * (Θ(T_{s, e}(y)) - Θ(u)) ≤ ‖y - u‖^2 - ‖T_{s, e}(y) - u‖^2 + 2 * s * ⟪e, T_{s, e}(y) - u⟫`.
-/
theorem two_mul_compositeObj_inexactProxGradStep_sub_le {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    (y e : H) {u : H} (hu : ψ u ≠ ⊤) :
    2 * (s : ℝ) *
        (TauCeti.compositeObj f ψ (inexactProxGradStep g ψ s y e) -
          TauCeti.compositeObj f ψ u) ≤
      ‖y - u‖ ^ 2 - ‖inexactProxGradStep g ψ s y e - u‖ ^ 2 +
        2 * (s : ℝ) * ⟪e, inexactProxGradStep g ψ s y e - u⟫_ℝ := by
  let f' : H → ℝ := fun w ↦ f w - ⟪e, w⟫_ℝ
  let g' : H → H := fun w ↦ g w - e
  have hsm' : ∀ x w : H, f' w ≤ f' x + ⟪g' x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2 := fun x w ↦ by
    dsimp only [f', g']
    rw [inner_sub_left, inner_sub_right e w x]
    linarith [hsmooth x w]
  have hcv' : ∀ x z : H, f' x + ⟪g' x, z - x⟫_ℝ ≤ f' z := fun x z ↦ by
    dsimp only [f', g']
    rw [inner_sub_left, inner_sub_right e z x]
    linarith [hf_conv x z]
  have hbase := TauCeti.two_mul_compositeObj_proxGradStep_sub_le hψ hlsc hconv hs hsm' hcv'
    hsL y hu
  rw [← inexactProxGradStep_eq_proxGradStep] at hbase
  simp only [TauCeti.compositeObj_def, f'] at hbase ⊢
  rw [inner_sub_right]
  linarith

/-- **Perturbed three-point descent inequality**: for `0 < s`, `s * L ≤ 1`, and `ψ u ≠ ⊤`,
`Θ(T_{s, e}(y)) ≤ Θ(u) + ⟪G̃_{s, e}(y), y - u⟫ - (s / 2) * ‖G̃_{s, e}(y)‖^2 + ⟪e, T_{s, e}(y) - u⟫`.
-/
theorem compositeObj_inexactProxGradStep_le {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    (y e : H) {u : H} (hu : ψ u ≠ ⊤) :
    TauCeti.compositeObj f ψ (inexactProxGradStep g ψ s y e) ≤
      TauCeti.compositeObj f ψ u + ⟪inexactGradMapping g ψ s y e, y - u⟫_ℝ -
        ((s : ℝ) / 2) * ‖inexactGradMapping g ψ s y e‖ ^ 2 +
        ⟪e, inexactProxGradStep g ψ s y e - u⟫_ℝ := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have h2s : 0 < 2 * (s : ℝ) := by positivity
  set xPlus := inexactProxGradStep g ψ s y e
  set G := inexactGradMapping g ψ s y e
  have hnorm := two_mul_compositeObj_inexactProxGradStep_sub_le hψ hlsc hconv hs hsmooth
    hf_conv hsL y e hu
  have hsub_eq : xPlus - u = (y - u) - (s : ℝ) • G := by
    dsimp only [xPlus, G]
    rw [inexactProxGradStep_eq_sub_smul g ψ hs y e]; abel
  have hsq : ‖y - u‖ ^ 2 - ‖xPlus - u‖ ^ 2 =
      2 * (s : ℝ) * ⟪G, y - u⟫_ℝ - (s : ℝ) ^ 2 * ‖G‖ ^ 2 := by
    rw [hsub_eq, norm_sub_sq_real (y - u) ((s : ℝ) • G), real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hs'.le, mul_pow, real_inner_comm (y - u) G]
    ring
  rw [hsq] at hnorm
  have hdiv := (le_div_iff₀ h2s).2 (by linarith :
    (TauCeti.compositeObj f ψ xPlus - TauCeti.compositeObj f ψ u) * (2 * (s : ℝ)) ≤
      2 * (s : ℝ) * ⟪G, y - u⟫_ℝ - (s : ℝ) ^ 2 * ‖G‖ ^ 2 + 2 * (s : ℝ) * ⟪e, xPlus - u⟫_ℝ)
  have hrhs : (2 * (s : ℝ) * ⟪G, y - u⟫_ℝ - (s : ℝ) ^ 2 * ‖G‖ ^ 2 +
      2 * (s : ℝ) * ⟪e, xPlus - u⟫_ℝ) / (2 * (s : ℝ)) =
      ⟪G, y - u⟫_ℝ - ((s : ℝ) / 2) * ‖G‖ ^ 2 + ⟪e, xPlus - u⟫_ℝ := by
    field_simp [hs'.ne']
  linarith

/-- **Initial perturbed Lyapunov bound (`k = 0 → 1`)**: holds for ALL `x 0 : H` without requiring
`ψ (x 0) ≠ ⊤`:
`afbLyapunovEnergy f ψ s α x xStar 1 ≤
  (α - 1) * ‖x 0 - xStar‖^2 + 2 * s * (α - 1) * ⟪e 0, afbAnchor α x 1 - xStar⟫`. -/
theorem afbLyapunovEnergy_one_le {f : H → ℝ} {g : H → H} {ψ : H → EReal} {s : ℝ≥0} {L α : ℝ}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 1 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤) :
    afbLyapunovEnergy f ψ s α x xStar 1 ≤
      (α - 1) * ‖x 0 - xStar‖ ^ 2 +
        2 * (s : ℝ) * (α - 1) * ⟪e 0, afbAnchor α x 1 - xStar⟫_ℝ := by
  have hne : α - 1 ≠ 0 := by linarith
  have hpos : 0 < α - 1 := by linarith
  have hstep := two_mul_compositeObj_inexactProxGradStep_sub_le hψ hlsc hconv hs hsmooth hf_conv
    hsL (y 0) (e 0) hxStar
  rw [← htraj.x_succ 0, htraj.y_zero] at hstep
  have hm := mul_le_mul_of_nonneg_left hstep hpos.le
  rw [afbLyapunovEnergy_def, Nat.cast_one, afbAnchor_one]
  have hc : (2 * (s : ℝ) / (α - 1)) * (1 + α - 2) ^ 2 = (α - 1) * (2 * (s : ℝ)) := by
    field_simp [hne]; ring
  rw [hc]
  linarith

/-- Initial perturbed Lyapunov bound from `k = 0` when `ψ (x 0) ≠ ⊤` and `xStar` minimizes
`compositeObj f ψ` on `dom ψ`. -/
theorem afbLyapunovEnergy_one_le_zero {f : H → ℝ} {g : H → H} {ψ : H → EReal} {s : ℝ≥0}
    {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 1 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (hx0 : ψ (x 0) ≠ ⊤) :
    afbLyapunovEnergy f ψ s α x xStar 1 ≤
      afbLyapunovEnergy f ψ s α x xStar 0 +
        2 * (s : ℝ) * (α - 1) * ⟪e 0, afbAnchor α x 1 - xStar⟫_ℝ := by
  have h1 := afbLyapunovEnergy_one_le hψ hlsc hconv hs hα hsmooth hf_conv hsL htraj hxStar
  rw [afbLyapunovEnergy_def f ψ s α x xStar 0, afbAnchor_zero]
  have hpos : 0 ≤ (2 * (s : ℝ) / (α - 1)) * ((0 : ℝ) + α - 2) ^ 2 *
      (TauCeti.compositeObj f ψ (x 0) - TauCeti.compositeObj f ψ xStar) :=
    mul_nonneg (mul_nonneg (div_nonneg (by positivity) (by linarith)) (sq_nonneg _))
      (sub_nonneg.2 (hxStar_min (x 0) hx0))
  linarith

/-- **One-step perturbed Lyapunov dissipation inequality** (`k ≥ 1`): for every reference point
`xStar ∈ dom ψ` and every `k ≥ 1`,
`𝓔_α(k + 1) + (2 * s * (α - 3) / (α - 1)) * k * (Θ(x_k) - Θ(xStar)) +
  (2 * s * (α - 2)^2 / (α - 1)) * (Θ(x_k) - Θ(xStar)) ≤
    𝓔_α(k) + 2 * s * (k + α - 1) * ⟪e_k, z_{k + 1} - xStar⟫`. -/
theorem afbLyapunovEnergy_succ_add_le {f : H → ℝ} {g : H → H} {ψ : H → EReal} {s : ℝ≥0}
    {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 1 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    {k : ℕ} (hk : 1 ≤ k) :
    afbLyapunovEnergy f ψ s α x xStar (k + 1) +
        (2 * (s : ℝ) * (α - 3) / (α - 1)) * (k : ℝ) *
          (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar) +
        (2 * (s : ℝ) * (α - 2) ^ 2 / (α - 1)) *
          (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar) ≤
      afbLyapunovEnergy f ψ s α x xStar k +
        2 * (s : ℝ) * ((k : ℝ) + α - 1) * ⟪e k, afbAnchor α x (k + 1) - xStar⟫_ℝ := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hα_pos : 0 < α - 1 := by linarith
  have hα_ne : α - 1 ≠ 0 := hα_pos.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  set kR : ℝ := ((m + 1 : ℕ) : ℝ)
  have hkR_nn : 0 ≤ kR := Nat.cast_nonneg (m + 1)
  have hxk_dom : ψ (x (m + 1)) ≠ ⊤ :=
    apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m
  have h1 := compositeObj_inexactProxGradStep_le hψ hlsc hconv hs hsmooth hf_conv hsL
    (y (m + 1)) (e (m + 1)) hxk_dom
  have h2 := compositeObj_inexactProxGradStep_le hψ hlsc hconv hs hsmooth hf_conv hsL
    (y (m + 1)) (e (m + 1)) hxStar
  rw [← htraj.x_succ (m + 1)] at h1 h2
  set G := inexactGradMapping g ψ s (y (m + 1)) (e (m + 1))
  set zk := afbAnchor α x (m + 1)
  set zk1 := afbAnchor α x (m + 2)
  have hcomb_y : kR • (y (m + 1) - x (m + 1)) + (α - 1) • (y (m + 1) - xStar) =
      (α - 1) • (zk - xStar) := by
    have hzk := afbAnchor_eq_linear_comb hα htraj (m + 1)
    change zk = ((kR + α - 1) / (α - 1)) • y (m + 1) - (kR / (α - 1)) • x (m + 1) at hzk
    have hsm := congrArg ((α - 1) • ·) hzk
    simp only [smul_sub, smul_smul, mul_div_cancel₀ _ hα_ne] at hsm
    rw [smul_sub (α - 1) zk xStar, hsm]; module
  have hcomb_x : kR • (x (m + 2) - x (m + 1)) + (α - 1) • (x (m + 2) - xStar) =
      (α - 1) • (zk1 - xStar) := by
    have hzk1 : zk1 = x (m + 2) + (kR / (α - 1)) • (x (m + 2) - x (m + 1)) :=
      afbAnchor_succ α x (m + 1)
    have hsm := congrArg ((α - 1) • ·) hzk1
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hα_ne] at hsm
    rw [smul_sub (α - 1) zk1 xStar, hsm]; module
  have hin_G : kR * ⟪G, y (m + 1) - x (m + 1)⟫_ℝ + (α - 1) * ⟪G, y (m + 1) - xStar⟫_ℝ =
      (α - 1) * ⟪G, zk - xStar⟫_ℝ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb_y,
      real_inner_smul_right]
  have hin_e : kR * ⟪e (m + 1), x (m + 2) - x (m + 1)⟫_ℝ +
      (α - 1) * ⟪e (m + 1), x (m + 2) - xStar⟫_ℝ =
      (α - 1) * ⟪e (m + 1), zk1 - xStar⟫_ℝ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb_x,
      real_inner_smul_right]
  have hw_sum := add_le_add (mul_le_mul_of_nonneg_left h1 hkR_nn)
    (mul_le_mul_of_nonneg_left h2 hα_pos.le)
  have hstep_z : zk1 - xStar = (zk - xStar) - ((s : ℝ) * (kR + α - 1) / (α - 1)) • G := by
    have hz := afbAnchor_succ_eq_sub hs hα htraj (m + 1)
    change zk1 = zk - ((s : ℝ) * (kR + α - 1) / (α - 1)) • G at hz
    rw [hz]; abel
  have hnorm_diff : (α - 1) * ‖zk - xStar‖ ^ 2 - (α - 1) * ‖zk1 - xStar‖ ^ 2 =
      2 * (s : ℝ) * (kR + α - 1) * ⟪G, zk - xStar⟫_ℝ -
        ((s : ℝ) ^ 2 * (kR + α - 1) ^ 2 / (α - 1)) * ‖G‖ ^ 2 := by
    rw [hstep_z, norm_sub_sq_real (zk - xStar) (((s : ℝ) * (kR + α - 1) / (α - 1)) • G),
      real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (div_nonneg (mul_nonneg hs'.le (by linarith)) hα_pos.le), mul_pow,
      real_inner_comm (zk - xStar) G]
    field_simp [hα_ne]; ring
  have hscale_pos : 0 ≤ 2 * (s : ℝ) * (kR + α - 1) / (α - 1) :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) hα_pos.le
  have hscaled := mul_le_mul_of_nonneg_left hw_sum hscale_pos
  rw [afbLyapunovEnergy_def, afbLyapunovEnergy_def]
  change (2 * (s : ℝ) / (α - 1)) * (((m + 1 + 1 : ℕ) : ℝ) + α - 2) ^ 2 *
        (TauCeti.compositeObj f ψ (x (m + 2)) - TauCeti.compositeObj f ψ xStar) +
      (α - 1) * ‖zk1 - xStar‖ ^ 2 +
      (2 * (s : ℝ) * (α - 3) / (α - 1)) * kR *
        (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) +
      (2 * (s : ℝ) * (α - 2) ^ 2 / (α - 1)) *
        (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) ≤
    (2 * (s : ℝ) / (α - 1)) * (kR + α - 2) ^ 2 *
        (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) +
      (α - 1) * ‖zk - xStar‖ ^ 2 +
      2 * (s : ℝ) * (kR + α - 1) * ⟪e (m + 1), zk1 - xStar⟫_ℝ
  have hcast : ((m + 1 + 1 : ℕ) : ℝ) + α - 2 = kR + α - 1 := by
    simp only [kR, Nat.cast_add, Nat.cast_one]; ring
  rw [hcast]
  set θk := TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar
  set θk1 := TauCeti.compositeObj f ψ (x (m + 2)) - TauCeti.compositeObj f ψ xStar
  have hcomb_val : kR * (TauCeti.compositeObj f ψ (x (m + 2)) -
        TauCeti.compositeObj f ψ (x (m + 1))) + (α - 1) * θk1 =
      (kR + α - 1) * θk1 - kR * θk := by simp only [θk, θk1]; ring
  have hrhs_alg : (2 * (s : ℝ) * (kR + α - 1) / (α - 1)) *
      ((α - 1) * ⟪G, zk - xStar⟫_ℝ - (kR + α - 1) * ((s : ℝ) / 2) * ‖G‖ ^ 2 +
        (α - 1) * ⟪e (m + 1), zk1 - xStar⟫_ℝ) =
      2 * (s : ℝ) * (kR + α - 1) * ⟪G, zk - xStar⟫_ℝ -
        ((s : ℝ) ^ 2 * (kR + α - 1) ^ 2 / (α - 1)) * ‖G‖ ^ 2 +
        2 * (s : ℝ) * (kR + α - 1) * ⟪e (m + 1), zk1 - xStar⟫_ℝ := by
    field_simp [hα_ne]
  have hlhs_alg : (2 * (s : ℝ) * (kR + α - 1) / (α - 1)) * ((kR + α - 1) * θk1 - kR * θk) =
      (2 * (s : ℝ) / (α - 1)) * (kR + α - 1) ^ 2 * θk1 -
        ((2 * (s : ℝ) / (α - 1)) * (kR + α - 2) ^ 2 -
          (2 * (s : ℝ) * (α - 3) / (α - 1)) * kR -
          (2 * (s : ℝ) * (α - 2) ^ 2 / (α - 1))) * θk := by
    field_simp [hα_ne]; ring
  have hw_clean : (kR + α - 1) * θk1 - kR * θk ≤
      (α - 1) * ⟪G, zk - xStar⟫_ℝ - (kR + α - 1) * ((s : ℝ) / 2) * ‖G‖ ^ 2 +
        (α - 1) * ⟪e (m + 1), zk1 - xStar⟫_ℝ := by
    linarith [hw_sum, hin_G, hin_e, hcomb_val]
  have hsc_clean := mul_le_mul_of_nonneg_left hw_clean hscale_pos
  rw [hlhs_alg, hrhs_alg] at hsc_clean
  linarith [hnorm_diff]

end PerturbedDescent

/-! ### 3. Exact Bounds and Error-Compensated Lyapunov Convergence -/

section LyapunovBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Nonnegativity of `afbLyapunovEnergy` at `k ≥ 1` against any minimizer `xStar` (`1 < α`). -/
theorem afbLyapunovEnergy_nonneg {f : H → ℝ} {g : H → H} {ψ : H → EReal} {s : ℝ≥0} {α : ℝ}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 1 < α)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H}
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ afbLyapunovEnergy f ψ s α x xStar k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hdom := apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m
  have hsub : 0 ≤ TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar :=
    sub_nonneg.2 (hxStar_min (x (m + 1)) hdom)
  rw [afbLyapunovEnergy_def]
  exact add_nonneg
    (mul_nonneg (mul_nonneg (div_nonneg (by positivity) (by linarith)) (sq_nonneg _)) hsub)
    (mul_nonneg (by linarith) (sq_nonneg _))

/-- **Exact regime (`e = 0`, `3 ≤ α`)**: `(afbLyapunovEnergy ... (m + 1))_{m ≥ 0}` is antitone
and converges to a nonnegative finite limit without any domain assumption on `x 0`. -/
theorem antitone_afbLyapunovEnergy_succ_exact {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 ≤ α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y 0) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w) :
    Antitone (fun m : ℕ ↦ afbLyapunovEnergy f ψ s α x xStar (m + 1)) ∧
      ∃ EInf : ℝ, 0 ≤ EInf ∧ Tendsto (afbLyapunovEnergy f ψ s α x xStar) atTop (𝓝 EInf) := by
  have hα1 : 1 < α := by linarith
  have hanti : Antitone (fun m : ℕ ↦ afbLyapunovEnergy f ψ s α x xStar (m + 1)) :=
    antitone_nat_of_succ_le fun m ↦ by
      have hstep := afbLyapunovEnergy_succ_add_le hψ hlsc hconv hs hα1 hsmooth hf_conv hsL
        htraj hxStar (Nat.succ_le_succ (Nat.zero_le m))
      simp only [Pi.zero_apply, inner_zero_left, mul_zero, add_zero] at hstep
      have hdom := apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m
      have hθ : 0 ≤ TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar :=
        sub_nonneg.2 (hxStar_min (x (m + 1)) hdom)
      have hd1 : 0 ≤ (2 * (s : ℝ) * (α - 3) / (α - 1)) * ((m + 1 : ℕ) : ℝ) *
          (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) :=
        mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith))
          (by linarith)) (Nat.cast_nonneg _)) hθ
      have hd2 : 0 ≤ (2 * (s : ℝ) * (α - 2) ^ 2 / (α - 1)) *
          (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) :=
        mul_nonneg (div_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by linarith)) hθ
      linarith
  have hnn : ∀ m : ℕ, 0 ≤ afbLyapunovEnergy f ψ s α x xStar (m + 1) := fun m ↦
    afbLyapunovEnergy_nonneg hψ hlsc hconv hs hα1 htraj hxStar_min
      (Nat.succ_le_succ (Nat.zero_le m))
  have hbdd : BddBelow (range fun m : ℕ ↦ afbLyapunovEnergy f ψ s α x xStar (m + 1)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨m, rfl⟩; exact hnn m
  have htend1 := tendsto_atTop_ciInf hanti hbdd
  exact ⟨hanti, ⨅ m : ℕ, afbLyapunovEnergy f ψ s α x xStar (m + 1),
    ge_of_tendsto' htend1 hnn, (tendsto_add_atTop_iff_nat 1).1 htend1⟩

/-- When `ψ (x 0) ≠ ⊤` in the exact regime (`e = 0`, `3 ≤ α`), `afbLyapunovEnergy` is antitone
across ALL `k ≥ 0`. -/
theorem antitone_afbLyapunovEnergy_exact_of_x_zero_ne_top {f : H → ℝ} {g : H → H}
    {ψ : H → EReal} {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 ≤ α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y 0) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (hx0 : ψ (x 0) ≠ ⊤) :
    Antitone (afbLyapunovEnergy f ψ s α x xStar) :=
  antitone_nat_of_succ_le fun k ↦ by
    cases k with
    | zero =>
      have h0 := afbLyapunovEnergy_one_le_zero hψ hlsc hconv hs (by linarith) hsmooth hf_conv hsL
        htraj hxStar hxStar_min hx0
      simpa using h0
    | succ m =>
      exact (antitone_afbLyapunovEnergy_succ_exact hψ hlsc hconv hs hα hsmooth hf_conv hsL
        htraj hxStar hxStar_min).1 (Nat.le_succ m)

/-- **Exact inverse-square objective rate and anchor bound**: for `e = 0`, `3 ≤ α`, and `k ≥ 1`,
both `Θ(x_k) - Θ(xStar)` and `‖z_k - xStar‖^2` are bounded explicitly in terms of `𝓔_α(1)` and
`‖x 0 - xStar‖^2`. -/
theorem compositeObj_sub_le_afb_exact {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 ≤ α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y 0) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar ≤
        ((α - 1) * afbLyapunovEnergy f ψ s α x xStar 1) /
          (2 * (s : ℝ) * ((k : ℝ) + α - 2) ^ 2) ∧
      ((α - 1) * afbLyapunovEnergy f ψ s α x xStar 1) /
          (2 * (s : ℝ) * ((k : ℝ) + α - 2) ^ 2) ≤
        ((α - 1) ^ 2 * ‖x 0 - xStar‖ ^ 2) / (2 * (s : ℝ) * ((k : ℝ) + α - 2) ^ 2) ∧
      ‖afbAnchor α x k - xStar‖ ^ 2 ≤ afbLyapunovEnergy f ψ s α x xStar 1 / (α - 1) ∧
      afbLyapunovEnergy f ψ s α x xStar 1 / (α - 1) ≤ ‖x 0 - xStar‖ ^ 2 := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hα1 : 0 < α - 1 := by linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hE1_le : afbLyapunovEnergy f ψ s α x xStar 1 ≤ (α - 1) * ‖x 0 - xStar‖ ^ 2 := by
    simpa using afbLyapunovEnergy_one_le hψ hlsc hconv hs (by linarith) hsmooth hf_conv hsL
      htraj hxStar
  have hEk_le : afbLyapunovEnergy f ψ s α x xStar (m + 1) ≤
      afbLyapunovEnergy f ψ s α x xStar 1 :=
    (antitone_afbLyapunovEnergy_succ_exact hψ hlsc hconv hs hα hsmooth hf_conv hsL htraj
      hxStar hxStar_min).1 (Nat.zero_le m)
  have hdom := apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m
  have hθ_nn : 0 ≤ TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar :=
    sub_nonneg.2 (hxStar_min (x (m + 1)) hdom)
  have hden_pos : 0 < 2 * (s : ℝ) * (((m + 1 : ℕ) : ℝ) + α - 2) ^ 2 := by
    have : 0 < ((m + 1 : ℕ) : ℝ) + α - 2 := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
      linarith
    positivity
  rw [afbLyapunovEnergy_def] at hEk_le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hden_pos]
    have hdrop : (2 * (s : ℝ) / (α - 1)) * (((m + 1 : ℕ) : ℝ) + α - 2) ^ 2 *
        (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) ≤
        afbLyapunovEnergy f ψ s α x xStar 1 := by
      linarith [mul_nonneg hα1.le (sq_nonneg ‖afbAnchor α x (m + 1) - xStar‖)]
    have hm := mul_le_mul_of_nonneg_left hdrop hα1.le
    have hid : (α - 1) * ((2 * (s : ℝ) / (α - 1)) * (((m + 1 : ℕ) : ℝ) + α - 2) ^ 2 *
        (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar)) =
        (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) *
          (2 * (s : ℝ) * (((m + 1 : ℕ) : ℝ) + α - 2) ^ 2) := by
      field_simp [hα1.ne']
    linarith
  · refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hm := mul_le_mul_of_nonneg_left hE1_le hα1.le
    have hid : (α - 1) * ((α - 1) * ‖x 0 - xStar‖ ^ 2) = (α - 1) ^ 2 * ‖x 0 - xStar‖ ^ 2 := by
      ring
    linarith
  · rw [le_div_iff₀ hα1]
    have h1 : 0 ≤ (2 * (s : ℝ) / (α - 1)) * (((m + 1 : ℕ) : ℝ) + α - 2) ^ 2 *
        (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) :=
      mul_nonneg (mul_nonneg (div_nonneg (by positivity) hα1.le) (sq_nonneg _)) hθ_nn
    linarith
  · rw [div_le_iff₀ hα1]; linarith

/-- **Exact weighted objective summability (`α > 3`)**: when `e = 0` and `3 < α`,
`∑_{k=0}^∞ k * (Θ(x_k) - Θ(xStar)) ≤ (α - 1) * 𝓔_α(1) / (2 * s * (α - 3)) ≤
  (α - 1)^2 * ‖x 0 - xStar‖^2 / (2 * s * (α - 3))`. -/
theorem tsum_mul_compositeObj_sub_le_afb_exact {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y 0) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w) :
    Summable (fun k : ℕ ↦ (k : ℝ) *
        (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar)) ∧
      (∑' k : ℕ, (k : ℝ) *
          (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar)) ≤
        ((α - 1) * afbLyapunovEnergy f ψ s α x xStar 1) / (2 * (s : ℝ) * (α - 3)) ∧
      ((α - 1) * afbLyapunovEnergy f ψ s α x xStar 1) / (2 * (s : ℝ) * (α - 3)) ≤
        ((α - 1) ^ 2 * ‖x 0 - xStar‖ ^ 2) / (2 * (s : ℝ) * (α - 3)) := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hα1 : 0 < α - 1 := by linarith
  have hα3 : 0 < α - 3 := by linarith
  set term : ℕ → ℝ := fun k ↦ (k : ℝ) *
    (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar)
  have hterm_nn : ∀ k : ℕ, 0 ≤ term k := fun k ↦ by
    cases k with
    | zero => simp [term]
    | succ m =>
      exact mul_nonneg (Nat.cast_nonneg _)
        (sub_nonneg.2 (hxStar_min (x (m + 1))
          (apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m)))
  set c : ℝ := 2 * (s : ℝ) * (α - 3) / (α - 1)
  have hc_pos : 0 < c := div_pos (mul_pos (by positivity) hα3) hα1
  have hstep_m : ∀ m : ℕ, c * term (m + 1) ≤
      afbLyapunovEnergy f ψ s α x xStar (m + 1) - afbLyapunovEnergy f ψ s α x xStar (m + 2) := by
    intro m
    have hst := afbLyapunovEnergy_succ_add_le hψ hlsc hconv hs (by linarith) hsmooth hf_conv hsL
      htraj hxStar (Nat.succ_le_succ (Nat.zero_le m))
    simp only [Pi.zero_apply, inner_zero_left, mul_zero, add_zero] at hst
    have hdom := apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m
    have hd2 : 0 ≤ (2 * (s : ℝ) * (α - 2) ^ 2 / (α - 1)) *
        (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) :=
      mul_nonneg (div_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hα1.le)
        (sub_nonneg.2 (hxStar_min (x (m + 1)) hdom))
    dsimp only [c, term]
    linarith
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, term k ≤
      ((α - 1) * afbLyapunovEnergy f ψ s α x xStar 1) / (2 * (s : ℝ) * (α - 3)) := fun N ↦ by
    cases N with
    | zero =>
      rw [Finset.sum_range_zero]
      exact div_nonneg (mul_nonneg hα1.le (afbLyapunovEnergy_nonneg hψ hlsc hconv hs
        (by linarith) htraj hxStar_min le_rfl)) (by positivity)
    | succ M =>
      rw [Finset.sum_range_succ']
      have ht0 : term 0 = 0 := by simp [term]
      rw [ht0, add_zero]
      have htel : c * ∑ m ∈ Finset.range M, term (m + 1) ≤
          afbLyapunovEnergy f ψ s α x xStar 1 := by
        have hind : c * ∑ m ∈ Finset.range M, term (m + 1) ≤
            afbLyapunovEnergy f ψ s α x xStar 1 -
              afbLyapunovEnergy f ψ s α x xStar (M + 1) := by
          induction M with
          | zero => simp
          | succ K ih =>
            rw [Finset.sum_range_succ, mul_add]
            linarith [hstep_m K]
        linarith [afbLyapunovEnergy_nonneg hψ hlsc hconv hs (by linarith) htraj hxStar_min
          (Nat.succ_le_succ (Nat.zero_le M))]
      rw [le_div_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left htel hα1.le
      have hid : (α - 1) * (c * ∑ m ∈ Finset.range M, term (m + 1)) =
          (∑ m ∈ Finset.range M, term (m + 1)) * (2 * (s : ℝ) * (α - 3)) := by
        dsimp only [c]; field_simp [hα1.ne']
      linarith
  have hsum : Summable term := summable_of_sum_range_le hterm_nn hpart
  have hE1_le : afbLyapunovEnergy f ψ s α x xStar 1 ≤ (α - 1) * ‖x 0 - xStar‖ ^ 2 := by
    simpa using afbLyapunovEnergy_one_le hψ hlsc hconv hs (by linarith) hsmooth hf_conv hsL
      htraj hxStar
  refine ⟨hsum, hsum.tsum_le_of_sum_range_le hpart, ?_⟩
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith [mul_le_mul_of_nonneg_left hE1_le hα1.le,
    show (α - 1) * ((α - 1) * ‖x 0 - xStar‖ ^ 2) = (α - 1) ^ 2 * ‖x 0 - xStar‖ ^ 2 by ring]

/-- **Gronwall anchor boundedness under first-moment summable errors** (`3 ≤ α`):
if `∑ k * ‖e_k‖ < ∞`, then for all `k : ℕ`,
`‖afbAnchor α x k - xStar‖ ≤ ‖x 0 - xStar‖ + ∑' j, (2 * s / (α - 1)) * (j + α - 1) * ‖e j‖`. -/
theorem norm_afbAnchor_sub_le_tsum {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 ≤ α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (herr : Summable fun k : ℕ ↦ (k : ℝ) * ‖e k‖) (k : ℕ) :
    ‖afbAnchor α x k - xStar‖ ≤
      ‖x 0 - xStar‖ + ∑' j : ℕ, (2 * (s : ℝ) / (α - 1)) * ((j : ℝ) + α - 1) * ‖e j‖ := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hα1 : 0 < α - 1 := by linarith
  let μ : ℕ → ℝ := fun i ↦ (2 * (s : ℝ) / (α - 1)) * ((i : ℝ) + α - 1) * ‖e i‖
  have hμ_nn : ∀ i : ℕ, 0 ≤ μ i := fun i ↦
    mul_nonneg (mul_nonneg (div_nonneg (by positivity) hα1.le)
      (by linarith [Nat.cast_nonneg (α := ℝ) i])) (norm_nonneg _)
  have hμ_sum : Summable μ := by
    have hs1 := ((summable_add_sub_one_mul_norm_iff (by linarith : 1 < α)).2 herr).mul_left
      (2 * (s : ℝ) / (α - 1))
    exact hs1.congr fun i ↦ by dsimp only [μ]; ring
  let lam : ℕ → ℝ
    | 0 => 0
    | i + 1 => μ i
  have hlam_nn : ∀ j : ℕ, 0 ≤ lam j := fun j ↦ by
    cases j with | zero => simp [lam] | succ i => exact hμ_nn i
  have hlam_sum : Summable lam := (summable_nat_add_iff 1).1 hμ_sum
  have htsum_eq : ∑' j : ℕ, lam j = ∑' i : ℕ, μ i := by
    rw [hlam_sum.tsum_eq_zero_add]; simp [lam]
  have hE_ind : ∀ m : ℕ, afbLyapunovEnergy f ψ s α x xStar (m + 1) ≤
      (α - 1) * ‖x 0 - xStar‖ ^ 2 +
        ∑ i ∈ Finset.range (m + 1),
          2 * (s : ℝ) * ((i : ℝ) + α - 1) * ‖e i‖ * ‖afbAnchor α x (i + 1) - xStar‖ := by
    intro m
    induction m with
    | zero =>
      rw [Finset.sum_range_one, Nat.cast_zero, zero_add]
      have h1 := afbLyapunovEnergy_one_le hψ hlsc hconv hs (by linarith) hsmooth hf_conv hsL
        htraj hxStar
      have hcs := real_inner_le_norm (e 0) (afbAnchor α x 1 - xStar)
      have hm := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 2 * (s : ℝ) * (α - 1))
      linarith
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hst := afbLyapunovEnergy_succ_add_le hψ hlsc hconv hs (by linarith) hsmooth hf_conv hsL
        htraj hxStar (Nat.succ_le_succ (Nat.zero_le m))
      have hdom := apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m
      have hθ : 0 ≤ TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar :=
        sub_nonneg.2 (hxStar_min (x (m + 1)) hdom)
      have hd1 : 0 ≤ (2 * (s : ℝ) * (α - 3) / (α - 1)) * ((m + 1 : ℕ) : ℝ) *
          (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) :=
        mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) hα1.le)
          (Nat.cast_nonneg _)) hθ
      have hd2 : 0 ≤ (2 * (s : ℝ) * (α - 2) ^ 2 / (α - 1)) *
          (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) :=
        mul_nonneg (div_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hα1.le) hθ
      have hcs := real_inner_le_norm (e (m + 1)) (afbAnchor α x (m + 2) - xStar)
      have hm := mul_le_mul_of_nonneg_left hcs
        (mul_nonneg (mul_nonneg zero_le_two hs'.le)
          (by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)] :
            0 ≤ ((m + 1 : ℕ) : ℝ) + α - 1))
      have hm_eq : 2 * (s : ℝ) * (((m + 1 : ℕ) : ℝ) + α - 1) *
          (‖e (m + 1)‖ * ‖afbAnchor α x (m + 2) - xStar‖) =
          2 * (s : ℝ) * (((m + 1 : ℕ) : ℝ) + α - 1) * ‖e (m + 1)‖ *
            ‖afbAnchor α x (m + 2) - xStar‖ := by ring
      linarith
  have hsq : ∀ j : ℕ, 1 ≤ j → ‖afbAnchor α x j - xStar‖ ^ 2 ≤
      ‖x 0 - xStar‖ ^ 2 + ∑ r ∈ Finset.Icc 1 j, lam r * ‖afbAnchor α x r - xStar‖ := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have hE := hE_ind m
    rw [afbLyapunovEnergy_def] at hE
    have hdom := apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m
    have hval_nn : 0 ≤ (2 * (s : ℝ) / (α - 1)) * (((m + 1 : ℕ) : ℝ) + α - 2) ^ 2 *
        (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) :=
      mul_nonneg (mul_nonneg (div_nonneg (by positivity) hα1.le) (sq_nonneg _))
        (sub_nonneg.2 (hxStar_min (x (m + 1)) hdom))
    have hdiv := (div_le_div_iff_of_pos_right hα1).2 (by linarith :
      (α - 1) * ‖afbAnchor α x (m + 1) - xStar‖ ^ 2 ≤
        (α - 1) * ‖x 0 - xStar‖ ^ 2 +
          ∑ i ∈ Finset.range (m + 1),
            2 * (s : ℝ) * ((i : ℝ) + α - 1) * ‖e i‖ * ‖afbAnchor α x (i + 1) - xStar‖)
    rw [mul_div_cancel_left₀ _ hα1.ne', add_div, mul_div_cancel_left₀ _ hα1.ne',
      Finset.sum_div] at hdiv
    have hsum_eq : ∑ i ∈ Finset.range (m + 1),
        (2 * (s : ℝ) * ((i : ℝ) + α - 1) * ‖e i‖ * ‖afbAnchor α x (i + 1) - xStar‖) / (α - 1) =
        ∑ r ∈ Finset.Icc 1 (m + 1), lam r * ‖afbAnchor α x r - xStar‖ := by
      have hIco : Finset.Icc 1 (m + 1) = Finset.Ico (0 + 1) (m + 1 + 1) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIco, ← Finset.sum_Ico_add' (fun r ↦ lam r * ‖afbAnchor α x r - xStar‖) 0 (m + 1) 1,
        ← Finset.range_eq_Ico]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [lam, μ]
      field_simp [hα1.ne']
    rwa [hsum_eq] at hdiv
  rw [← htsum_eq]
  exact quad_gronwall_le_tsum_of_sq_le_add_sum (norm_nonneg _) (fun _ ↦ norm_nonneg _) hlam_nn
    hlam_sum (by simp) hsq k

end LyapunovBounds

section CompensatedDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Tail perturbation series
`R_k = ∑'_{j=0}^∞ 2 * s * (j + k + α - 1) * ⟪e_{j+k}, z_{j+k+1} - xStar⟫`. -/
def afbErrorTail (s : ℝ≥0) (α : ℝ) (x e : ℕ → H) (xStar : H) (k : ℕ) : ℝ :=
  ∑' j : ℕ, 2 * (s : ℝ) * (((j + k : ℕ) : ℝ) + α - 1) *
    ⟪e (j + k), afbAnchor α x (j + k + 1) - xStar⟫_ℝ

/-- Defining formula for `PaperLib.Optimization.afbErrorTail`. -/
theorem afbErrorTail_def (s : ℝ≥0) (α : ℝ) (x e : ℕ → H) (xStar : H) (k : ℕ) :
    afbErrorTail s α x e xStar k =
      ∑' j : ℕ, 2 * (s : ℝ) * (((j + k : ℕ) : ℝ) + α - 1) *
        ⟪e (j + k), afbAnchor α x (j + k + 1) - xStar⟫_ℝ := by
  rw [afbErrorTail]

/-- Error-compensated Lyapunov energy `𝓕_α(k) = 𝓔_α(k) + R_k`. -/
def afbCompensatedEnergy (f : H → ℝ) (ψ : H → EReal) (s : ℝ≥0) (α : ℝ)
    (x e : ℕ → H) (xStar : H) (k : ℕ) : ℝ :=
  afbLyapunovEnergy f ψ s α x xStar k + afbErrorTail s α x e xStar k

/-- Defining formula for `PaperLib.Optimization.afbCompensatedEnergy`. -/
theorem afbCompensatedEnergy_def (f : H → ℝ) (ψ : H → EReal) (s : ℝ≥0) (α : ℝ)
    (x e : ℕ → H) (xStar : H) (k : ℕ) :
    afbCompensatedEnergy f ψ s α x e xStar k =
      afbLyapunovEnergy f ψ s α x xStar k + afbErrorTail s α x e xStar k := by
  rw [afbCompensatedEnergy]

end CompensatedDefs

section CompensatedBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Absolute summability, step difference `R_k - R_{k+1}`, and vanishing `R_k → 0` of
`afbErrorTail` under `∑ k * ‖e_k‖ < ∞` (`3 ≤ α`). -/
theorem summable_and_tendsto_afbErrorTail {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 ≤ α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (herr : Summable fun k : ℕ ↦ (k : ℝ) * ‖e k‖) :
    Summable (fun j : ℕ ↦ |2 * (s : ℝ) * ((j : ℝ) + α - 1) *
        ⟪e j, afbAnchor α x (j + 1) - xStar⟫_ℝ|) ∧
      (∀ k : ℕ, afbErrorTail s α x e xStar k - afbErrorTail s α x e xStar (k + 1) =
        2 * (s : ℝ) * ((k : ℝ) + α - 1) * ⟪e k, afbAnchor α x (k + 1) - xStar⟫_ℝ) ∧
      Tendsto (afbErrorTail s α x e xStar) atTop (𝓝 0) := by
  set B := ‖x 0 - xStar‖ + ∑' j : ℕ, (2 * (s : ℝ) / (α - 1)) * ((j : ℝ) + α - 1) * ‖e j‖
  have hB_ge : ∀ m : ℕ, ‖afbAnchor α x m - xStar‖ ≤ B :=
    norm_afbAnchor_sub_le_tsum hψ hlsc hconv hs hα hsmooth hf_conv hsL htraj hxStar hxStar_min herr
  have hB_nn : 0 ≤ B := (norm_nonneg _).trans (hB_ge 0)
  let q : ℕ → ℝ := fun j ↦ 2 * (s : ℝ) * ((j : ℝ) + α - 1) *
    ⟪e j, afbAnchor α x (j + 1) - xStar⟫_ℝ
  have hmaj : Summable fun j : ℕ ↦ (2 * (s : ℝ) * B) * (((j : ℝ) + α - 1) * ‖e j‖) :=
    ((summable_add_sub_one_mul_norm_iff (by linarith : 1 < α)).2 herr).mul_left (2 * (s : ℝ) * B)
  have hq_abs : Summable fun j : ℕ ↦ |q j| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_) hmaj
    dsimp only [q]
    have hc_nn : 0 ≤ 2 * (s : ℝ) * ((j : ℝ) + α - 1) :=
      mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    rw [abs_mul, abs_of_nonneg hc_nn]
    have hin : |⟪e j, afbAnchor α x (j + 1) - xStar⟫_ℝ| ≤ ‖e j‖ * B :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hB_ge (j + 1)) (norm_nonneg _))
    calc 2 * (s : ℝ) * ((j : ℝ) + α - 1) * |⟪e j, afbAnchor α x (j + 1) - xStar⟫_ℝ|
        ≤ 2 * (s : ℝ) * ((j : ℝ) + α - 1) * (‖e j‖ * B) :=
          mul_le_mul_of_nonneg_left hin hc_nn
      _ = (2 * (s : ℝ) * B) * (((j : ℝ) + α - 1) * ‖e j‖) := by ring
  have hq_sum : Summable q := hq_abs.of_abs
  have htail_eq : ∀ k : ℕ, afbErrorTail s α x e xStar k =
      (∑' m : ℕ, q m) - ∑ m ∈ Finset.range k, q m := fun k ↦ by
    have hsplit := hq_sum.sum_add_tsum_nat_add k
    dsimp only [afbErrorTail, q] at hsplit ⊢
    linarith
  refine ⟨hq_abs, fun k ↦ ?_, ?_⟩
  · rw [htail_eq k, htail_eq (k + 1), Finset.sum_range_succ]; ring
  · have htend :=
      (tendsto_const_nhds (x := ∑' m : ℕ, q m)).sub hq_sum.hasSum.tendsto_sum_nat
    rw [sub_self] at htend
    exact htend.congr fun k ↦ (htail_eq k).symm

/-- **Error-compensated Lyapunov dissipation, convergence, and `O(1 / k^2)` value decay**: for
`3 ≤ α` and `∑ k * ‖e_k‖ < ∞`,
`𝓕_α(k + 1) + (2 * s * (α - 3) / (α - 1)) * k * (Θ(x_k) - Θ(xStar)) ≤ 𝓕_α(k)` (`k ≥ 1`), both
`𝓕_α` and `𝓔_α` converge to a common nonnegative limit `EInf`, and `k^2 * (Θ(x_k) - Θ(xStar))` is
bounded above for all `k ≥ 1`. -/
theorem compensated_lyapunov_convergence_and_rate {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 ≤ α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (herr : Summable fun k : ℕ ↦ (k : ℝ) * ‖e k‖) :
    (∀ k : ℕ, 1 ≤ k →
        afbCompensatedEnergy f ψ s α x e xStar (k + 1) +
            (2 * (s : ℝ) * (α - 3) / (α - 1)) * (k : ℝ) *
              (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar) ≤
          afbCompensatedEnergy f ψ s α x e xStar k) ∧
      Antitone (fun m : ℕ ↦ afbCompensatedEnergy f ψ s α x e xStar (m + 1)) ∧
      (∃ EInf : ℝ, 0 ≤ EInf ∧
        Tendsto (afbCompensatedEnergy f ψ s α x e xStar) atTop (𝓝 EInf) ∧
        Tendsto (afbLyapunovEnergy f ψ s α x xStar) atTop (𝓝 EInf)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
        (k : ℝ) ^ 2 * (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar) ≤ C := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hα1 : 0 < α - 1 := by linarith
  obtain ⟨hq_abs, hR_diff, hR_tend⟩ := summable_and_tendsto_afbErrorTail hψ hlsc hconv hs hα
    hsmooth hf_conv hsL htraj hxStar hxStar_min herr
  have hdiss : ∀ k : ℕ, 1 ≤ k →
      afbCompensatedEnergy f ψ s α x e xStar (k + 1) +
          (2 * (s : ℝ) * (α - 3) / (α - 1)) * (k : ℝ) *
            (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar) ≤
        afbCompensatedEnergy f ψ s α x e xStar k := fun k hk ↦ by
    have hst := afbLyapunovEnergy_succ_add_le hψ hlsc hconv hs (by linarith) hsmooth hf_conv hsL
      htraj hxStar hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hd2 : 0 ≤ (2 * (s : ℝ) * (α - 2) ^ 2 / (α - 1)) *
        (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) :=
      mul_nonneg (div_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hα1.le)
        (sub_nonneg.2 (hxStar_min (x (m + 1))
          (apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m)))
    simp only [afbCompensatedEnergy_def]
    linarith [hR_diff (m + 1)]
  have hanti : Antitone (fun m : ℕ ↦ afbCompensatedEnergy f ψ s α x e xStar (m + 1)) :=
    antitone_nat_of_succ_le fun m ↦ by
      have hd := hdiss (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
      have hθ : 0 ≤ (2 * (s : ℝ) * (α - 3) / (α - 1)) * ((m + 1 : ℕ) : ℝ) *
          (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) :=
        mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) hα1.le)
          (Nat.cast_nonneg _))
          (sub_nonneg.2 (hxStar_min (x (m + 1))
            (apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m)))
      linarith
  set M_abs := ∑' j : ℕ, |2 * (s : ℝ) * ((j : ℝ) + α - 1) *
    ⟪e j, afbAnchor α x (j + 1) - xStar⟫_ℝ|
  have hR_abs : ∀ k : ℕ, |afbErrorTail s α x e xStar k| ≤ M_abs := fun k ↦ by
    rw [afbErrorTail_def]
    have hsh : Summable fun j : ℕ ↦ |2 * (s : ℝ) * (((j + k : ℕ) : ℝ) + α - 1) *
        ⟪e (j + k), afbAnchor α x (j + k + 1) - xStar⟫_ℝ| := (summable_nat_add_iff k).2 hq_abs
    calc |∑' j : ℕ, 2 * (s : ℝ) * (((j + k : ℕ) : ℝ) + α - 1) *
            ⟪e (j + k), afbAnchor α x (j + k + 1) - xStar⟫_ℝ|
        ≤ ∑' j : ℕ, |2 * (s : ℝ) * (((j + k : ℕ) : ℝ) + α - 1) *
            ⟪e (j + k), afbAnchor α x (j + k + 1) - xStar⟫_ℝ| := by
          have hn := norm_tsum_le_tsum_norm (f := fun j : ℕ ↦
            2 * (s : ℝ) * (((j + k : ℕ) : ℝ) + α - 1) *
              ⟪e (j + k), afbAnchor α x (j + k + 1) - xStar⟫_ℝ) (by
            simpa only [Real.norm_eq_abs] using hsh)
          simpa only [Real.norm_eq_abs] using hn
      _ ≤ M_abs := by
          have hsplit := hq_abs.sum_add_tsum_nat_add k
          have hnn : 0 ≤ ∑ i ∈ Finset.range k, |2 * (s : ℝ) * ((i : ℝ) + α - 1) *
              ⟪e i, afbAnchor α x (i + 1) - xStar⟫_ℝ| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          dsimp only [M_abs]
          linarith
  have hbdd : BddBelow (range fun m : ℕ ↦ afbCompensatedEnergy f ψ s α x e xStar (m + 1)) := by
    refine ⟨-M_abs, ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    rw [afbCompensatedEnergy_def]
    have hE_nn := afbLyapunovEnergy_nonneg hψ hlsc hconv hs (by linarith) htraj hxStar_min
      (Nat.succ_le_succ (Nat.zero_le m))
    linarith [(abs_le.1 (hR_abs (m + 1))).1]
  have hF_tend1 := tendsto_atTop_ciInf hanti hbdd
  set EInf := ⨅ m : ℕ, afbCompensatedEnergy f ψ s α x e xStar (m + 1)
  have hF_tend : Tendsto (afbCompensatedEnergy f ψ s α x e xStar) atTop (𝓝 EInf) :=
    (tendsto_add_atTop_iff_nat 1).1 hF_tend1
  have hE_tend : Tendsto (afbLyapunovEnergy f ψ s α x xStar) atTop (𝓝 EInf) := by
    have hsub := hF_tend.sub hR_tend
    rw [sub_zero] at hsub
    exact hsub.congr fun k ↦ by simp [afbCompensatedEnergy_def]
  have hEInf_nn : 0 ≤ EInf :=
    ge_of_tendsto' (hE_tend.comp (tendsto_add_atTop_nat 1)) fun m ↦
      afbLyapunovEnergy_nonneg hψ hlsc hconv hs (by linarith) htraj hxStar_min
        (Nat.succ_le_succ (Nat.zero_le m))
  set C_top := max 0 (afbCompensatedEnergy f ψ s α x e xStar 1 + M_abs)
  refine ⟨hdiss, hanti, ⟨EInf, hEInf_nn, hF_tend, hE_tend⟩,
    (α - 1) * C_top / (2 * (s : ℝ)), div_nonneg (mul_nonneg hα1.le (le_max_left _ _))
      (by positivity), fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hFk_le : afbCompensatedEnergy f ψ s α x e xStar (m + 1) ≤
      afbCompensatedEnergy f ψ s α x e xStar 1 := hanti (Nat.zero_le m)
  have hEk_le : afbLyapunovEnergy f ψ s α x xStar (m + 1) ≤ C_top := by
    have h1 : afbLyapunovEnergy f ψ s α x xStar (m + 1) =
        afbCompensatedEnergy f ψ s α x e xStar (m + 1) - afbErrorTail s α x e xStar (m + 1) := by
      simp [afbCompensatedEnergy_def]
    linarith [hFk_le, (abs_le.1 (hR_abs (m + 1))).1,
      le_max_right 0 (afbCompensatedEnergy f ψ s α x e xStar 1 + M_abs)]
  have hdom := apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m
  have hθ_nn : 0 ≤ TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar :=
    sub_nonneg.2 (hxStar_min (x (m + 1)) hdom)
  have hksq_le : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (((m + 1 : ℕ) : ℝ) + α - 2) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
  rw [afbLyapunovEnergy_def] at hEk_le
  have h1 : (2 * (s : ℝ) / (α - 1)) * ((m + 1 : ℕ) : ℝ) ^ 2 *
      (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar) ≤ C_top := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hksq_le (div_nonneg (mul_nonneg zero_le_two hs'.le) hα1.le))
      hθ_nn
    linarith [mul_nonneg hα1.le (sq_nonneg ‖afbAnchor α x (m + 1) - xStar‖)]
  rw [le_div_iff₀ (by positivity)]
  have hm2 := mul_le_mul_of_nonneg_left h1 hα1.le
  have hid : (α - 1) * ((2 * (s : ℝ) / (α - 1)) * ((m + 1 : ℕ) : ℝ) ^ 2 *
      (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar)) =
      (((m + 1 : ℕ) : ℝ) ^ 2 *
        (TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar)) *
        (2 * (s : ℝ)) := by field_simp [hα1.ne']
  linarith

/-- **Inexact weighted objective summability (`α > 3`)**: under `∑ k * ‖e_k‖ < ∞` and `3 < α`,
`Summable (fun k ↦ k * (Θ(x_k) - Θ(xStar)))`. -/
theorem summable_mul_compositeObj_sub_inexact {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {s : ℝ≥0} {L α : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hs : 0 < s) (hα : 3 < α)
    (hsmooth : ∀ x w : H, f w ≤ f x + ⟪g x, w - x⟫_ℝ + L / 2 * ‖w - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫_ℝ ≤ f z) (hsL : (s : ℝ) * L ≤ 1)
    {x y e : ℕ → H} (htraj : IsInexactAFBSeq g ψ s α x y e) {xStar : H} (hxStar : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w)
    (herr : Summable fun k : ℕ ↦ (k : ℝ) * ‖e k‖) :
    Summable fun k : ℕ ↦ (k : ℝ) *
      (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar) := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hα1 : 0 < α - 1 := by linarith
  have hα3 : 0 < α - 3 := by linarith
  obtain ⟨hdiss, hanti, ⟨EInf, _, hF_tend, _⟩, _⟩ := compensated_lyapunov_convergence_and_rate hψ
    hlsc hconv hs (by linarith) hsmooth hf_conv hsL htraj hxStar hxStar_min herr
  have hF_ge : ∀ m : ℕ, EInf ≤ afbCompensatedEnergy f ψ s α x e xStar (m + 1) := fun m ↦
    le_of_tendsto (hF_tend.comp (tendsto_add_atTop_nat 1))
      (eventually_atTop.2 ⟨m, fun n hmn ↦ hanti hmn⟩)
  set c : ℝ := 2 * (s : ℝ) * (α - 3) / (α - 1)
  have hc_pos : 0 < c := div_pos (mul_pos (by positivity) hα3) hα1
  set term : ℕ → ℝ := fun k ↦ (k : ℝ) *
    (TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ xStar)
  have hterm_nn : ∀ k : ℕ, 0 ≤ term k := fun k ↦ by
    cases k with
    | zero => simp [term]
    | succ m =>
      exact mul_nonneg (Nat.cast_nonneg _)
        (sub_nonneg.2 (hxStar_min (x (m + 1))
          (apply_x_succ_ne_top_of_isInexactAFBSeq hψ hlsc hconv hs htraj m)))
  refine summable_of_sum_range_le hterm_nn (c :=
      (afbCompensatedEnergy f ψ s α x e xStar 1 - EInf) / c) fun N ↦ ?_
  cases N with
  | zero =>
    rw [Finset.sum_range_zero]
    exact div_nonneg (sub_nonneg.2 (hF_ge 0)) hc_pos.le
  | succ M =>
    rw [Finset.sum_range_succ']
    have ht0 : term 0 = 0 := by simp [term]
    rw [ht0, add_zero, le_div_iff₀ hc_pos]
    have hind : (∑ m ∈ Finset.range M, term (m + 1)) * c ≤
        afbCompensatedEnergy f ψ s α x e xStar 1 -
          afbCompensatedEnergy f ψ s α x e xStar (M + 1) := by
      induction M with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, add_mul]
        have hd := hdiss (K + 1) (Nat.succ_le_succ (Nat.zero_le K))
        dsimp only [c, term] at hd ih ⊢
        linarith
    linarith [hF_ge M]

end CompensatedBounds

/-- Existence of a nonzero initial condition on any nontrivial complete real Hilbert space whose
accelerated forward-backward trajectory has summable weighted objective values. -/
theorem exists_ne_zero_summable_mul_compositeObj_sub {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (x₀ : H) (x y : ℕ → H), x₀ ≠ 0 ∧
      IsInexactAFBSeq 0 0 1 4 x y 0 ∧
      Summable fun k : ℕ ↦ (k : ℝ) *
        (TauCeti.compositeObj 0 0 (x k) - TauCeti.compositeObj 0 0 (0 : H)) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let x := inexactAFBX (0 : H → H) 0 1 4 0 x₀
  let y := inexactAFBY (0 : H → H) 0 1 4 0 x₀
  have htraj : IsInexactAFBSeq 0 0 1 4 x y 0 := isInexactAFBSeq_inexactAFB 0 0 1 4 0 x₀
  have hψ : TauCeti.IsProper (0 : H → EReal) :=
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, 0, EReal.zero_ne_top⟩
  have hlsc : LowerSemicontinuous (0 : H → EReal) := lowerSemicontinuous_const
  have hconv : Convex ℝ {p : H × ℝ | (0 : EReal) ≤ p.2} := by
    have heq : {p : H × ℝ | (0 : EReal) ≤ p.2} = univ ×ˢ Ici (0 : ℝ) := by
      ext ⟨u, r⟩; simp
    rw [heq]; exact convex_univ.prod (convex_Ici 0)
  have hsum := (tsum_mul_compositeObj_sub_le_afb_exact (f := 0) (L := 0) (xStar := (0 : H))
    hψ hlsc hconv zero_lt_one (by norm_num) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (by norm_num)
    htraj EReal.zero_ne_top (fun _ _ ↦ by simp)).1
  exact ⟨x₀, x, y, hx₀, htraj, hsum⟩

end PaperLib.Optimization

end
