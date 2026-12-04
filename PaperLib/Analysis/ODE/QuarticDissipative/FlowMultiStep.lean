/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.QuarticDissipative.FlowHessian
public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# Quartic Dissipative Flow: Multi-Step Trajectory Regularity, Causality, and Uniform Hessian Bounds

Multi-step discrete-time trajectory recursion, forward invariant trapping, `C^∞` smoothness,
first-order operator-norm bounds, causal lower-triangular Jacobian structure, uniform sharp
second-order Hessian bounds `ODE.quarticSharpUniformHessianBound` (`C_Δ^sharp`), and
domain-restricted `PaperLib.Optimization.IsLipschitzGradOn` smoothness for
`ODE.quarticDissipativeFlow`, all proved under standard Lean axioms.

## Main declarations

* `ODE.quarticStepRec`, `ODE.quarticTrajectoryAt`: multi-step recursive trajectory map.
* `ODE.quarticPosInputSet`, `ODE.quarticTrappedInputSet`: open positive-forcing domain and
  forward-invariant trapped input set.
* `ODE.contDiffOn_quarticTrajectoryAt`, `ODE.norm_fderiv_quarticTrajectoryAt_le`,
  `ODE.gradient_quarticTrajectoryAt_eq_zero_of_lt`, `ODE.gradient_quarticTrajectoryAt_diag_pos`:
  `C^∞` regularity, `r / K₁` first-order gradient bound, and causal lower-triangular Jacobian.
* `ODE.norm_fderiv_fderiv_quarticTrajectoryAt_le_of_trapped`,
  `ODE.isLipschitzGradOn_quarticTrajectoryAt_trapped`: uniform sharp Hessian bound `C_Δ^sharp`
  and `PaperLib.Optimization.IsLipschitzGradOn` smoothness.
* `ODE.quarticMultiStep_nonvacuity_witness`: explicit 2-period trapped non-vacuity witness.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff RealInnerProductSpace Topology

namespace ODE

/-! ### 1. Multi-Step Recursion, Trajectory Evaluation, and Admissible Input Sets -/

section MultiStepDefs

/-- Multi-step quartic dissipative ODE recursion `T_t` starting from `T_0 = T₀` under period
input sequence `u : ℕ → ℝ`. -/
@[expose] def quarticStepRec (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => T₀
  | t + 1, u =>
    quarticDissipativeFlow K₄ K₁ (K₀' t) r Δ (quarticStepRec K₄ K₁ r Δ K₀' T₀ t u) (u t)

/-- Base case `t = 0` of `ODE.quarticStepRec`. -/
@[simp] theorem quarticStepRec_zero (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ : ℝ) (u : ℕ → ℝ) :
    quarticStepRec K₄ K₁ r Δ K₀' T₀ 0 u = T₀ := rfl

/-- Recursive step `t + 1` of `ODE.quarticStepRec`. -/
@[simp] theorem quarticStepRec_succ (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ : ℝ) (t : ℕ)
    (u : ℕ → ℝ) :
    quarticStepRec K₄ K₁ r Δ K₀' T₀ (t + 1) u =
      quarticDissipativeFlow K₄ K₁ (K₀' t) r Δ (quarticStepRec K₄ K₁ r Δ K₀' T₀ t u) (u t) := rfl

/-- Causal dependence of `ODE.quarticStepRec`: `T_t` depends only on inputs `u j` with `j < t`. -/
theorem quarticStepRec_congr_lt (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ : ℝ) {t : ℕ}
    {u v : ℕ → ℝ} (huv : ∀ j < t, u j = v j) :
    quarticStepRec K₄ K₁ r Δ K₀' T₀ t u = quarticStepRec K₄ K₁ r Δ K₀' T₀ t v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [quarticStepRec_succ, quarticStepRec_succ,
      ih (fun j hj ↦ huv j (Nat.lt_succ_of_lt hj)), huv t (Nat.lt_succ_self t)]

/-- Multi-step trajectory evaluation `Φ_t(ι) = T_{t + 1}(ι)` on finite horizon `M`, mapping
`ι : EuclideanSpace ℝ (Fin M)` and period `t : Fin M` to the end-of-period state. -/
@[expose] def quarticTrajectoryAt (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ : ℝ) {M : ℕ} (t : Fin M)
    (ι : EuclideanSpace ℝ (Fin M)) : ℝ :=
  quarticStepRec K₄ K₁ r Δ K₀' T₀ (t.1 + 1) (fun k ↦ if h : k < M then ι ⟨k, h⟩ else 0)

/-- Definitional unfolding of `ODE.quarticTrajectoryAt`. -/
@[simp] theorem quarticTrajectoryAt_def (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ : ℝ) {M : ℕ}
    (t : Fin M) (ι : EuclideanSpace ℝ (Fin M)) :
    quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t ι =
      quarticStepRec K₄ K₁ r Δ K₀' T₀ (t.1 + 1)
        (fun k ↦ if h : k < M then ι ⟨k, h⟩ else 0) := rfl

/-- Initial-period evaluation `Φ_0(ι) = flow(T₀, ι 0)` of `ODE.quarticTrajectoryAt`. -/
theorem quarticTrajectoryAt_zero (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ : ℝ) {M : ℕ} [NeZero M]
    (ι : EuclideanSpace ℝ (Fin M)) :
    quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ 0 ι =
      quarticDissipativeFlow K₄ K₁ (K₀' 0) r Δ T₀ (ι 0) := by simp [NeZero.pos M]

/-- Successor-period evaluation `Φ_{t+1}(ι) = flow(Φ_t(ι), ι_{t+1})` of
`ODE.quarticTrajectoryAt`. -/
theorem quarticTrajectoryAt_succ (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ : ℝ) {M : ℕ}
    (t : Fin M) (ι : EuclideanSpace ℝ (Fin (M + 1))) :
    quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t.succ ι =
      quarticDissipativeFlow K₄ K₁ (K₀' (t.1 + 1)) r Δ
        (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t.castSucc ι) (ι t.succ) := by
  simp only [quarticTrajectoryAt_def, Fin.val_succ, Fin.val_castSucc, quarticStepRec_succ]
  rw [dite_eq_left (Nat.succ_lt_succ t.isLt)]; rfl

/-- Period-zero evaluation of `ODE.quarticTrajectoryAt` at any `t : Fin M` with `t.1 = 0`. -/
theorem quarticTrajectoryAt_of_eq_zero (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ : ℝ) {M : ℕ}
    {t : Fin M} (ht : t.1 = 0) (ι : EuclideanSpace ℝ (Fin M)) :
    quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t ι =
      quarticDissipativeFlow K₄ K₁ (K₀' 0) r Δ T₀ (ι t) := by
  simp only [quarticTrajectoryAt_def, ht, zero_add, quarticStepRec_succ, quarticStepRec_zero]
  rw [dite_eq_left (by omega), show (⟨0, by omega⟩ : Fin M) = t from Fin.ext ht.symm]

/-- Positive-index recursive evaluation of `ODE.quarticTrajectoryAt` at `t : Fin M` with
`0 < t.1`. -/
theorem quarticTrajectoryAt_of_pos (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ : ℝ) {M : ℕ}
    {t : Fin M} (ht : 0 < t.1) (ι : EuclideanSpace ℝ (Fin M)) :
    quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t ι =
      quarticDissipativeFlow K₄ K₁ (K₀' t.1) r Δ
        (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀
          ⟨t.1 - 1, (Nat.sub_lt ht zero_lt_one).trans t.isLt⟩ ι)
        (ι t) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [Nat.succ_eq_add_one] at hk
  simp only [quarticTrajectoryAt_def, hk, Nat.add_sub_cancel, quarticStepRec_succ]
  have hkM : k + 1 < M := by omega
  rw [dite_eq_left hkM, show (⟨k + 1, hkM⟩ : Fin M) = t from Fin.ext hk.symm]

/-- Open convex set of horizon input profiles `ι ∈ ℝ^M` ensuring positive affine forcing
`K₀' t + r * ι t > 0` at every period `t : Fin M`. -/
@[expose] def quarticPosInputSet (K₀' : ℕ → ℝ) (r : ℝ) (M : ℕ) :
    Set (EuclideanSpace ℝ (Fin M)) :=
  {ι | ∀ t : Fin M, 0 < K₀' t + r * ι t}

/-- Membership characterization for `ODE.quarticPosInputSet`. -/
@[simp] theorem mem_quarticPosInputSet_iff (K₀' : ℕ → ℝ) (r : ℝ) (M : ℕ)
    (ι : EuclideanSpace ℝ (Fin M)) :
    ι ∈ quarticPosInputSet K₀' r M ↔ ∀ t : Fin M, 0 < K₀' t + r * ι t := Iff.rfl

/-- `ODE.quarticPosInputSet K₀' r M` is open in `EuclideanSpace ℝ (Fin M)`. -/
theorem isOpen_quarticPosInputSet (K₀' : ℕ → ℝ) (r : ℝ) (M : ℕ) :
    IsOpen (quarticPosInputSet K₀' r M) := by
  rw [show quarticPosInputSet K₀' r M =
      ⋂ t : Fin M, (fun ι : EuclideanSpace ℝ (Fin M) ↦ K₀' t + r * ι t) ⁻¹' Ioi 0 by ext ι; simp]
  exact isOpen_iInter_of_finite fun t ↦ isOpen_Ioi.preimage
    (continuous_const.add (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) t).continuous))

private lemma affine_forcing_comb (K₀' r a b : ℝ) {M : ℕ} (ι₁ ι₂ : EuclideanSpace ℝ (Fin M))
    (hab : a + b = 1) (t : Fin M) :
    K₀' + r * (a • ι₁ + b • ι₂) t = a * (K₀' + r * ι₁ t) + b * (K₀' + r * ι₂ t) := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc K₀' + r * (a * ι₁ t + b * ι₂ t)
      = (a + b) * K₀' + r * (a * ι₁ t + b * ι₂ t) := by rw [hab, one_mul]
    _ = a * (K₀' + r * ι₁ t) + b * (K₀' + r * ι₂ t) := by ring

/-- `ODE.quarticPosInputSet K₀' r M` is convex in `EuclideanSpace ℝ (Fin M)`. -/
theorem convex_quarticPosInputSet (K₀' : ℕ → ℝ) (r : ℝ) (M : ℕ) :
    Convex ℝ (quarticPosInputSet K₀' r M) := by
  intro ι₁ hι₁ ι₂ hι₂ a b ha hb hab t
  rw [affine_forcing_comb (K₀' t) r a b ι₁ ι₂ hab t]
  have h1 := hι₁ t; have h2 := hι₂ t
  rcases eq_or_lt_of_le ha with rfl | _
  · have : 0 < b := by linarith
    positivity
  · positivity

/-- Convex set of horizon input profiles `ι ∈ ℝ^M` ensuring positive forcing
`0 < K₀' t + r * ι t` and invariant upper trapping `K₀' t + r * ι t ≤ K₄ * Tmax^4 + K₁ * Tmax`
at every period `t : Fin M`. -/
@[expose] def quarticTrappedInputSet (K₄ K₁ r Tmax : ℝ) (K₀' : ℕ → ℝ) (M : ℕ) :
    Set (EuclideanSpace ℝ (Fin M)) :=
  {ι | ∀ t : Fin M,
    0 < K₀' t + r * ι t ∧ K₀' t + r * ι t ≤ K₄ * Tmax ^ 4 + K₁ * Tmax}

/-- Membership characterization for `ODE.quarticTrappedInputSet`. -/
@[simp] theorem mem_quarticTrappedInputSet_iff (K₄ K₁ r Tmax : ℝ) (K₀' : ℕ → ℝ) (M : ℕ)
    (ι : EuclideanSpace ℝ (Fin M)) :
    ι ∈ quarticTrappedInputSet K₄ K₁ r Tmax K₀' M ↔
      ∀ t : Fin M,
        0 < K₀' t + r * ι t ∧ K₀' t + r * ι t ≤ K₄ * Tmax ^ 4 + K₁ * Tmax := Iff.rfl

/-- `ODE.quarticTrappedInputSet` is contained in `ODE.quarticPosInputSet`. -/
theorem quarticTrappedInputSet_subset_pos (K₄ K₁ r Tmax : ℝ) (K₀' : ℕ → ℝ) (M : ℕ) :
    quarticTrappedInputSet K₄ K₁ r Tmax K₀' M ⊆ quarticPosInputSet K₀' r M :=
  fun _ hι t ↦ (hι t).1

/-- `ODE.quarticTrappedInputSet` is convex in `EuclideanSpace ℝ (Fin M)`. -/
theorem convex_quarticTrappedInputSet (K₄ K₁ r Tmax : ℝ) (K₀' : ℕ → ℝ) (M : ℕ) :
    Convex ℝ (quarticTrappedInputSet K₄ K₁ r Tmax K₀' M) := by
  intro ι₁ hι₁ ι₂ hι₂ a b ha hb hab t
  refine ⟨convex_quarticPosInputSet K₀' r M (quarticTrappedInputSet_subset_pos _ _ _ _ _ _ hι₁)
    (quarticTrappedInputSet_subset_pos _ _ _ _ _ _ hι₂) ha hb hab t, ?_⟩
  rw [affine_forcing_comb (K₀' t) r a b ι₁ ι₂ hab t]
  have h1 := (hι₁ t).2; have h2 := (hι₂ t).2
  nlinarith [show a * (K₄ * Tmax ^ 4 + K₁ * Tmax) + b * (K₄ * Tmax ^ 4 + K₁ * Tmax) =
      K₄ * Tmax ^ 4 + K₁ * Tmax by rw [← add_mul, hab, one_mul]]

end MultiStepDefs

/-! ### 2. Forward Invariant Trapping and `C^∞` Smoothness -/

section TrappingAndSmoothness

private lemma flow_nonneg_of_nonneg {K₄ K₁ K₀' r τ T₀ ι : ℝ} (hK₄ : 0 < K₄)
    (hK₀ : 0 < K₀' + r * ι) (hT₀ : 0 ≤ T₀) (hτ : 0 ≤ τ) :
    0 ≤ quarticDissipativeFlow K₄ K₁ K₀' r τ T₀ ι := by
  rw [quarticDissipativeFlow_def]
  exact (le_min hT₀ (quarticDissipativePosRoot_pos hK₄ hK₀ K₁).le).trans
    (quarticDissipativeSol_between hK₄ hK₀ K₁
      (quarticDissipativeNegRoot_lt_of_nonneg hK₄ hK₀ hT₀ K₁) hτ).1

/-- Nonnegativity of `ODE.quarticStepRec` for `0 < K₄`, `0 ≤ T₀`, `0 ≤ Δ`, and positive
step forcing `0 < K₀' j + r * u j` for `j < t`. -/
theorem quarticStepRec_nonneg {K₄ K₁ r Δ T₀ : ℝ} {K₀' : ℕ → ℝ} {t : ℕ} {u : ℕ → ℝ}
    (hK₄ : 0 < K₄) (hT₀ : 0 ≤ T₀) (hΔ : 0 ≤ Δ) (hu : ∀ j < t, 0 < K₀' j + r * u j) :
    0 ≤ quarticStepRec K₄ K₁ r Δ K₀' T₀ t u := by
  induction t with
  | zero => exact hT₀
  | succ t ih =>
    rw [quarticStepRec_succ]
    exact flow_nonneg_of_nonneg hK₄ (hu t (Nat.lt_succ_self t))
      (ih fun j hj ↦ hu j (Nat.lt_succ_of_lt hj)) hΔ

/-- Forward invariant trapping of `ODE.quarticStepRec` in `[0, Tmax]`. -/
theorem quarticStepRec_mem_Icc {K₄ K₁ r Δ T₀ Tmax : ℝ} {K₀' : ℕ → ℝ} {t : ℕ} {u : ℕ → ℝ}
    (hK₄ : 0 < K₄) (hT₀_nonneg : 0 ≤ T₀) (hT₀_le : T₀ ≤ Tmax) (hΔ : 0 ≤ Δ)
    (hu : ∀ j < t, 0 < K₀' j + r * u j ∧ K₀' j + r * u j ≤ K₄ * Tmax ^ 4 + K₁ * Tmax) :
    quarticStepRec K₄ K₁ r Δ K₀' T₀ t u ∈ Icc 0 Tmax := by
  induction t with
  | zero => exact ⟨hT₀_nonneg, hT₀_le⟩
  | succ t ih =>
    obtain ⟨h0, hle⟩ := ih fun j hj ↦ hu j (Nat.lt_succ_of_lt hj)
    obtain ⟨hK₀, hrhs⟩ := hu t (Nat.lt_succ_self t)
    rw [quarticStepRec_succ]
    exact ⟨flow_nonneg_of_nonneg hK₄ hK₀ h0 hΔ,
      quarticDissipativeFlow_le_of_le_of_rhs_le hK₄ hK₀ K₁ (hT₀_nonneg.trans hT₀_le)
        (quarticDissipativeNegRoot_lt_of_nonneg hK₄ hK₀ h0 K₁) hΔ hle hrhs⟩

/-- Forward invariant trapping of intermediate within-period flow values `s ∈ [0, Δ]` in
`[0, Tmax]`. -/
theorem quarticStepRec_flow_mem_Icc {K₄ K₁ r Δ s T₀ Tmax : ℝ} {K₀' : ℕ → ℝ} {t : ℕ}
    {u : ℕ → ℝ} (hK₄ : 0 < K₄) (hT₀_nonneg : 0 ≤ T₀) (hT₀_le : T₀ ≤ Tmax) (hΔ : 0 ≤ Δ)
    (hs : s ∈ Icc 0 Δ)
    (hu : ∀ j ≤ t, 0 < K₀' j + r * u j ∧ K₀' j + r * u j ≤ K₄ * Tmax ^ 4 + K₁ * Tmax) :
    quarticDissipativeFlow K₄ K₁ (K₀' t) r s
      (quarticStepRec K₄ K₁ r Δ K₀' T₀ t u) (u t) ∈ Icc 0 Tmax := by
  obtain ⟨h0, hle⟩ := quarticStepRec_mem_Icc hK₄ hT₀_nonneg hT₀_le hΔ fun j hj ↦ hu j hj.le
  obtain ⟨hK₀, hrhs⟩ := hu t le_rfl
  exact ⟨flow_nonneg_of_nonneg hK₄ hK₀ h0 hs.1,
    quarticDissipativeFlow_le_of_le_of_rhs_le hK₄ hK₀ K₁ (hT₀_nonneg.trans hT₀_le)
      (quarticDissipativeNegRoot_lt_of_nonneg hK₄ hK₀ h0 K₁) hs.1 hle hrhs⟩

/-- Forward invariant trapping of `ODE.quarticTrajectoryAt` in `[0, Tmax]` on
`ODE.quarticTrappedInputSet`. -/
theorem quarticTrajectoryAt_mem_Icc {K₄ K₁ r Δ T₀ Tmax : ℝ} {K₀' : ℕ → ℝ} {M : ℕ}
    (t : Fin M) {ι : EuclideanSpace ℝ (Fin M)} (hK₄ : 0 < K₄) (hT₀_nonneg : 0 ≤ T₀)
    (hT₀_le : T₀ ≤ Tmax) (hΔ : 0 ≤ Δ)
    (hι : ι ∈ quarticTrappedInputSet K₄ K₁ r Tmax K₀' M) :
    quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t ι ∈ Icc 0 Tmax := by
  rw [quarticTrajectoryAt_def]
  refine quarticStepRec_mem_Icc hK₄ hT₀_nonneg hT₀_le hΔ fun j hj ↦ ?_
  have hjM : j < M := hj.trans_le t.isLt
  simpa [hjM] using hι ⟨j, hjM⟩

/-- Forward invariant trapping of intermediate within-period trajectory flow values `s ∈ [0, Δ]`
in `[0, Tmax]` on `ODE.quarticTrappedInputSet`. -/
theorem quarticTrajectoryAt_flow_mem_Icc {K₄ K₁ r Δ s T₀ Tmax : ℝ} {K₀' : ℕ → ℝ} {M : ℕ}
    (t : Fin M) {ι : EuclideanSpace ℝ (Fin M)} (hK₄ : 0 < K₄) (hT₀_nonneg : 0 ≤ T₀)
    (hT₀_le : T₀ ≤ Tmax) (hΔ : 0 ≤ Δ) (hs : s ∈ Icc 0 Δ)
    (hι : ι ∈ quarticTrappedInputSet K₄ K₁ r Tmax K₀' M) :
    quarticDissipativeFlow K₄ K₁ (K₀' t) r s
      (quarticStepRec K₄ K₁ r Δ K₀' T₀ t.1 (fun k ↦ if h : k < M then ι ⟨k, h⟩ else 0))
      (ι t) ∈ Icc 0 Tmax := by
  simpa [t.isLt] using quarticStepRec_flow_mem_Icc (t := t.1)
    (u := fun k ↦ if h : k < M then ι ⟨k, h⟩ else 0)
    hK₄ hT₀_nonneg hT₀_le hΔ hs fun j hj ↦ by
      have hjM : j < M := hj.trans_lt t.isLt
      simpa [hjM] using hι ⟨j, hjM⟩

private noncomputable def padInput {M : ℕ} (ι : EuclideanSpace ℝ (Fin M)) (k : ℕ) : ℝ :=
  if h : k < M then ι ⟨k, h⟩ else 0

private noncomputable def stepRecFn (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ : ℝ) (M k : ℕ)
    (ι : EuclideanSpace ℝ (Fin M)) : ℝ :=
  quarticStepRec K₄ K₁ r Δ K₀' T₀ k (padInput ι)

private lemma stepRecFn_succ (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ : ℝ) {M k : ℕ} (hk : k < M)
    (ι : EuclideanSpace ℝ (Fin M)) :
    stepRecFn K₄ K₁ r Δ K₀' T₀ M (k + 1) ι =
      quarticDissipativeFlow K₄ K₁ (K₀' k) r Δ (stepRecFn K₄ K₁ r Δ K₀' T₀ M k ι) (ι ⟨k, hk⟩) := by
  simp [stepRecFn, padInput, dite_eq_left hk]

private noncomputable def stepPair {M : ℕ} (f : EuclideanSpace ℝ (Fin M) → ℝ) (t_k : Fin M)
    (y : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin 2) :=
  f y • EuclideanSpace.single 0 1 + y t_k • EuclideanSpace.single 1 1

@[simp] private lemma stepPair_zero {M : ℕ} (f : EuclideanSpace ℝ (Fin M) → ℝ) (t_k : Fin M)
    (y : EuclideanSpace ℝ (Fin M)) : stepPair f t_k y 0 = f y := by simp [stepPair]

@[simp] private lemma stepPair_one {M : ℕ} (f : EuclideanSpace ℝ (Fin M) → ℝ) (t_k : Fin M)
    (y : EuclideanSpace ℝ (Fin M)) : stepPair f t_k y 1 = y t_k := by simp [stepPair]

private lemma stepRecFn_nonneg {K₄ : ℝ} (K₁ : ℝ) {r Δ T₀ : ℝ} {K₀' : ℕ → ℝ} {M k : ℕ}
    (hk : k < M) {ι : EuclideanSpace ℝ (Fin M)} (hK₄ : 0 < K₄) (hΔ : 0 ≤ Δ) (hT₀ : 0 ≤ T₀)
    (hι : ∀ j : Fin M, j.1 ≤ k → 0 < K₀' j + r * ι j) :
    0 ≤ stepRecFn K₄ K₁ r Δ K₀' T₀ M k ι := by
  refine quarticStepRec_nonneg hK₄ hT₀ hΔ fun j hj ↦ ?_
  have hjM : j < M := hj.trans hk
  simpa [padInput, dite_eq_left hjM] using hι ⟨j, hjM⟩ hj.le

private lemma stepPair_adm {K₄ : ℝ} (K₁ : ℝ) {r Δ T₀ : ℝ} {K₀' : ℕ → ℝ} {M k : ℕ}
    (hk : k < M) {ι : EuclideanSpace ℝ (Fin M)} (hK₄ : 0 < K₄) (hΔ : 0 ≤ Δ) (hT₀ : 0 ≤ T₀)
    (hι : ∀ j : Fin M, j.1 ≤ k → 0 < K₀' j + r * ι j) :
    let x₀ := stepPair (stepRecFn K₄ K₁ r Δ K₀' T₀ M k) ⟨k, hk⟩ ι
    0 < K₀' k + r * x₀ 1 ∧ quarticDissipativeNegRoot K₄ K₁ (K₀' k + r * x₀ 1) < x₀ 0 := by
  intro x₀
  have hK₀ : 0 < K₀' k + r * x₀ 1 := by simpa [x₀] using hι ⟨k, hk⟩ le_rfl
  exact ⟨hK₀, by simpa [x₀] using
    quarticDissipativeNegRoot_lt_of_nonneg hK₄ hK₀ (stepRecFn_nonneg K₁ hk hK₄ hΔ hT₀ hι) K₁⟩

private lemma contDiffAt_stepFlow {K₄ K₁ K₀' r Δ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (hΔ : 0 ≤ Δ) :
    ContDiffAt ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ quarticDissipativeFlow K₄ K₁ K₀' r Δ (z 0) (z 1)) x₀ :=
  (contDiffOn_quarticDissipativeFlow_stateInput hK₄ hΔ).contDiffAt
    ((isOpen_quarticStateInputDomain hK₄).mem_nhds ⟨hK₀, hT₀⟩)

private lemma contDiffAt_stepRecFn {K₄ : ℝ} (K₁ : ℝ) {r Δ T₀ : ℝ} {K₀' : ℕ → ℝ} {M : ℕ} (k : ℕ)
    (hkM : k ≤ M) {ι : EuclideanSpace ℝ (Fin M)} (hK₄ : 0 < K₄) (hΔ : 0 ≤ Δ) (hT₀ : 0 ≤ T₀)
    (hι : ∀ j : Fin M, j.1 < k → 0 < K₀' j + r * ι j) :
    ContDiffAt ℝ ∞ (stepRecFn K₄ K₁ r Δ K₀' T₀ M k) ι := by
  induction k with
  | zero => exact contDiffAt_const
  | succ k ih =>
    have hk : k < M := Nat.lt_of_succ_le hkM
    have ih' := ih hk.le fun j hj ↦ hι j (Nat.lt_succ_of_lt hj)
    obtain ⟨hK₀, hT_neg⟩ := stepPair_adm K₁ hk hK₄ hΔ hT₀ fun j hj ↦ hι j (Nat.lt_succ_iff.mpr hj)
    let ψ := stepPair (stepRecFn K₄ K₁ r Δ K₀' T₀ M k) ⟨k, hk⟩
    have hψ_diff : ContDiffAt ℝ ∞ ψ ι := (ih'.smul contDiffAt_const).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (⟨k, hk⟩ : Fin M)).contDiff.contDiffAt.smul contDiffAt_const)
    have hcomp : stepRecFn K₄ K₁ r Δ K₀' T₀ M (k + 1) =
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          quarticDissipativeFlow K₄ K₁ (K₀' k) r Δ (z 0) (z 1)) ∘ ψ := by
      ext y; rw [stepRecFn_succ K₄ K₁ r Δ K₀' T₀ hk y, Function.comp_apply, stepPair_zero,
        stepPair_one]
    rw [hcomp]; exact (contDiffAt_stepFlow hK₄ hK₀ hT_neg hΔ).comp ι hψ_diff

/-- Pointwise `C^∞` smoothness of `ι ↦ ODE.quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t ι` whenever
`0 < K₄`, `0 ≤ Δ`, `0 ≤ T₀`, and `0 < K₀' j + r * ι j` for all `j ≤ t`. -/
theorem contDiffAt_quarticTrajectoryAt {K₄ K₁ r Δ T₀ : ℝ} {K₀' : ℕ → ℝ} {M : ℕ}
    (t : Fin M) {ι : EuclideanSpace ℝ (Fin M)} (hK₄ : 0 < K₄) (hΔ : 0 ≤ Δ) (hT₀ : 0 ≤ T₀)
    (hι : ∀ j : Fin M, j ≤ t → 0 < K₀' j + r * ι j) :
    ContDiffAt ℝ ∞ (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) ι :=
  contDiffAt_stepRecFn K₁ (t.1 + 1) t.isLt hK₄ hΔ hT₀ fun j hj ↦ hι j (Nat.lt_succ_iff.mp hj)

/-- Domain-wide `C^∞` smoothness of `ODE.quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t` on the open
admissible input set `ODE.quarticPosInputSet K₀' r M`. -/
theorem contDiffOn_quarticTrajectoryAt {K₄ K₁ r Δ T₀ : ℝ} {K₀' : ℕ → ℝ} {M : ℕ}
    (t : Fin M) (hK₄ : 0 < K₄) (hΔ : 0 ≤ Δ) (hT₀ : 0 ≤ T₀) :
    ContDiffOn ℝ ∞ (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) (quarticPosInputSet K₀' r M) :=
  fun _ hι ↦ (contDiffAt_quarticTrajectoryAt t hK₄ hΔ hT₀ fun j _ ↦ hι j).contDiffWithinAt

end TrappingAndSmoothness

/-! ### 3. First-Order Sensitivity Bounds and Causal LICQ Structure -/

section FirstOrderAndCausality

private lemma norm_proj_le_one {M : ℕ} (j : Fin M) : ‖EuclideanSpace.proj (𝕜 := ℝ) j‖ ≤ (1 : ℝ) :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]; exact PiLp.norm_apply_le v j

private lemma fderiv_stepRecFn_succ {K₄ : ℝ} (K₁ : ℝ) {r Δ T₀ : ℝ} {K₀' : ℕ → ℝ} {M k : ℕ}
    (hk : k < M) {ι : EuclideanSpace ℝ (Fin M)} (hK₄ : 0 < K₄) (hΔ : 0 ≤ Δ) (hT₀ : 0 ≤ T₀)
    (hι : ∀ j : Fin M, j.1 ≤ k → 0 < K₀' j + r * ι j) :
    let t_k : Fin M := ⟨k, hk⟩
    let x₀ := stepPair (stepRecFn K₄ K₁ r Δ K₀' T₀ M k) t_k ι
    let stepFlow : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ quarticDissipativeFlow K₄ K₁ (K₀' k) r Δ (z 0) (z 1)
    fderiv ℝ (stepRecFn K₄ K₁ r Δ K₀' T₀ M (k + 1)) ι =
      (fderiv ℝ stepFlow x₀ (EuclideanSpace.single 0 1)) •
          fderiv ℝ (stepRecFn K₄ K₁ r Δ K₀' T₀ M k) ι +
        (fderiv ℝ stepFlow x₀ (EuclideanSpace.single 1 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) t_k := by
  intro t_k x₀ stepFlow
  have hFk_diff :=
    (contDiffAt_stepRecFn K₁ k hk.le hK₄ hΔ hT₀ fun j hj ↦ hι j hj.le).differentiableAt (by simp)
  obtain ⟨hK₀, hT_neg⟩ := stepPair_adm K₁ hk hK₄ hΔ hT₀ hι
  have hflow_diff := (contDiffAt_stepFlow hK₄ hK₀ hT_neg hΔ).differentiableAt (by simp)
  have hψ_deriv : HasFDerivAt (stepPair (stepRecFn K₄ K₁ r Δ K₀' T₀ M k) t_k)
      ((fderiv ℝ (stepRecFn K₄ K₁ r Δ K₀' T₀ M k) ι).smulRight (EuclideanSpace.single 0 1) +
        (EuclideanSpace.proj (𝕜 := ℝ) t_k).smulRight (EuclideanSpace.single 1 1)) ι :=
    (hFk_diff.hasFDerivAt.smul_const _).add ((EuclideanSpace.proj (𝕜 :=
      ℝ) t_k).hasFDerivAt.smul_const _)
  have hcomp_fn : stepRecFn K₄ K₁ r Δ K₀' T₀ M (k + 1) =
      stepFlow ∘ stepPair (stepRecFn K₄ K₁ r Δ K₀' T₀ M k) t_k := by
    ext y; rw [stepRecFn_succ K₄ K₁ r Δ K₀' T₀ hk y]
    dsimp only [Function.comp_apply, stepFlow]; rw [stepPair_zero, stepPair_one]
  rw [hcomp_fn, (hflow_diff.hasFDerivAt.comp ι hψ_deriv).fderiv]
  ext v; simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, map_add, map_smul]; ring

private lemma norm_fderiv_stepRecFn_le {K₄ K₁ r Δ T₀ : ℝ} {K₀' : ℕ → ℝ} {M : ℕ} (k : ℕ)
    (hkM : k ≤ M) {ι : EuclideanSpace ℝ (Fin M)} (hK₄ : 0 < K₄) (hK₁ : 0 < K₁) (hr : 0 ≤ r)
    (hΔ : 0 ≤ Δ) (hT₀ : 0 ≤ T₀) (hι : ∀ j : Fin M, j.1 < k → 0 < K₀' j + r * ι j) :
    ‖fderiv ℝ (stepRecFn K₄ K₁ r Δ K₀' T₀ M k) ι‖ ≤ r / K₁ := by
  induction k with
  | zero =>
    have hfn : stepRecFn K₄ K₁ r Δ K₀' T₀ M 0 = fun _ ↦ T₀ := rfl
    rw [hfn]; simp only [fderiv_const_apply, norm_zero]; positivity
  | succ k ih =>
    have hk : k < M := Nat.lt_of_succ_le hkM
    have hι' : ∀ j : Fin M, j.1 ≤ k → 0 < K₀' j + r * ι j :=
      fun j hj ↦ hι j (Nat.lt_succ_iff.mpr hj)
    have hfd := fderiv_stepRecFn_succ K₁ hk hK₄ hΔ hT₀ hι'; dsimp only at hfd
    set t_k : Fin M := ⟨k, hk⟩; set x₀ := stepPair (stepRecFn K₄ K₁ r Δ K₀' T₀ M k) t_k ι
    obtain ⟨hK₀, hT_neg⟩ := stepPair_adm K₁ hk hK₄ hΔ hT₀ hι'
    have hnonneg : ∀ u ∈ Icc 0 Δ, 0 ≤ quarticDissipativeFlow K₄ K₁ (K₀' k) r u (x₀ 0) (x₀ 1) :=
      fun u hu ↦ by
        simpa [x₀] using flow_nonneg_of_nonneg (K₁ := K₁) hK₄ (hι' t_k le_rfl)
          (stepRecFn_nonneg K₁ hk hK₄ hΔ hT₀ hι') hu.1
    have hJ₁_pos := fderiv_quarticDissipativeFlow_single_zero_pos hK₄ hK₀ hT_neg hΔ
    have hJ₁_le := fderiv_quarticDissipativeFlow_single_zero_le_exp hK₄ hK₀ hT_neg hΔ hnonneg
    have hJ₂_nn := fderiv_quarticDissipativeFlow_single_one_nonneg hK₄ hK₀ hT_neg hr hΔ
    have hJ₂_le := fderiv_quarticDissipativeFlow_single_one_le hK₄ hK₁ hK₀ hT_neg hr hΔ hnonneg
    rw [hfd]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hJ₁_pos.le, Real.norm_of_nonneg hJ₂_nn]
    have h1 := mul_le_mul hJ₁_le (ih hk.le fun j hj ↦ hι j (Nat.lt_succ_of_lt hj))
      (norm_nonneg _) (Real.exp_nonneg _)
    have h1m : 0 ≤ 1 - Real.exp (-K₁ * Δ) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have h2 := mul_le_mul hJ₂_le (norm_proj_le_one t_k) (norm_nonneg _) (by positivity)
    linarith

/-- Uniform first-order operator-norm bound `‖∇ Φ_t(ι)‖ ≤ r / K₁` on the open positive-forcing
domain (requiring no upper bound `Tmax`). -/
theorem norm_fderiv_quarticTrajectoryAt_le {K₄ K₁ r Δ T₀ : ℝ} {K₀' : ℕ → ℝ} {M : ℕ}
    (t : Fin M) {ι : EuclideanSpace ℝ (Fin M)} (hK₄ : 0 < K₄) (hK₁ : 0 < K₁) (hr : 0 ≤ r)
    (hΔ : 0 ≤ Δ) (hT₀ : 0 ≤ T₀) (hι : ∀ j : Fin M, j ≤ t → 0 < K₀' j + r * ι j) :
    ‖fderiv ℝ (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) ι‖ ≤ r / K₁ :=
  norm_fderiv_stepRecFn_le (t.1 +
    1) t.isLt hK₄ hK₁ hr hΔ hT₀ fun j hj ↦ hι j (Nat.lt_succ_iff.mp hj)

/-- Uniform Euclidean gradient-norm bound `‖gradient Φ_t(ι)‖ ≤ r / K₁` on the open
positive-forcing domain. -/
theorem norm_gradient_quarticTrajectoryAt_le {K₄ K₁ r Δ T₀ : ℝ} {K₀' : ℕ → ℝ} {M : ℕ}
    (t : Fin M) {ι : EuclideanSpace ℝ (Fin M)} (hK₄ : 0 < K₄) (hK₁ : 0 < K₁) (hr : 0 ≤ r)
    (hΔ : 0 ≤ Δ) (hT₀ : 0 ≤ T₀) (hι : ∀ j : Fin M, j ≤ t → 0 < K₀' j + r * ι j) :
    ‖gradient (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) ι‖ ≤ r / K₁ := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  exact norm_fderiv_quarticTrajectoryAt_le t hK₄ hK₁ hr hΔ hT₀ hι

private lemma fderiv_stepRecFn_single_eq_zero_of_lt (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ : ℝ)
    {M : ℕ} (k : ℕ) {j : Fin M} (hkj : k ≤ j.1) (ι : EuclideanSpace ℝ (Fin M)) :
    fderiv ℝ (stepRecFn K₄ K₁ r Δ K₀' T₀ M k) ι (EuclideanSpace.single j (1 : ℝ)) = 0 := by
  let f := stepRecFn K₄ K₁ r Δ K₀' T₀ M k; let v := EuclideanSpace.single j (1 : ℝ)
  have hconst : ∀ s : ℝ, f (ι + s • v) = f ι := fun s ↦ by
    refine quarticStepRec_congr_lt K₄ K₁ r Δ K₀' T₀ fun m hm ↦ ?_
    by_cases hmM : m < M
    · have hne : (⟨m, hmM⟩ : Fin M) ≠ j := fun heq ↦ by
        have : m = j.1 := congrArg Fin.val heq; omega
      simp [padInput, dite_eq_left hmM, v, hne]
    · simp [padInput, hmM]
  by_cases hdiff : DifferentiableAt ℝ f ι
  · have haff : HasDerivAt (fun s : ℝ ↦ ι + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ι
    have hfd : HasFDerivAt f (fderiv ℝ f ι) (ι + (0 : ℝ) • v) := by simpa using hdiff.hasFDerivAt
    have h1 : HasDerivAt (f ∘ fun s : ℝ ↦ ι + s • v) (fderiv ℝ f ι v) 0 :=
      hfd.comp_hasDerivAt 0 haff
    have h2 : HasDerivAt (f ∘ fun s : ℝ ↦ ι + s • v) 0 0 :=
      (hasDerivAt_const 0 (f ι)).congr_of_eventuallyEq (Eventually.of_forall hconst)
    exact h1.unique h2
  · rw [fderiv_zero_of_not_differentiableAt hdiff, zero_apply]

/-- **Causal lower-triangular Jacobian structure (`fderiv` form)**: for `t < j`,
`∂_{ι_j} Φ_t(ι) = 0`. -/
theorem fderiv_quarticTrajectoryAt_single_eq_zero_of_lt (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ)
    (T₀ : ℝ) {M : ℕ} {t j : Fin M} (htj : t < j) (ι : EuclideanSpace ℝ (Fin M)) :
    fderiv ℝ (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) ι
      (EuclideanSpace.single j (1 : ℝ)) = 0 :=
  fderiv_stepRecFn_single_eq_zero_of_lt K₄ K₁ r Δ K₀' T₀ (t.1 + 1) htj ι

/-- **Strict diagonal Jacobian positivity (`fderiv` form)**: for `0 < r`, `0 < Δ`, `0 < K₄`,
`0 ≤ T₀`, and `ι ∈ quarticPosInputSet K₀' r M`, `0 < ∂_{ι_t} Φ_t(ι)`. -/
theorem fderiv_quarticTrajectoryAt_single_diag_pos {K₄ K₁ r Δ T₀ : ℝ} {K₀' : ℕ → ℝ}
    {M : ℕ} (t : Fin M) {ι : EuclideanSpace ℝ (Fin M)} (hr : 0 < r) (hΔ : 0 < Δ)
    (hK₄ : 0 < K₄) (hT₀ : 0 ≤ T₀) (hι : ι ∈ quarticPosInputSet K₀' r M) :
    0 < fderiv ℝ (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) ι
      (EuclideanSpace.single t (1 : ℝ)) := by
  have hfd := fderiv_stepRecFn_succ K₁ t.isLt hK₄ hΔ.le hT₀ fun j _ ↦ hι j; dsimp only at hfd
  change 0 < fderiv ℝ (stepRecFn K₄ K₁ r Δ K₀' T₀ M (t.1 + 1)) ι _; rw [hfd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hcausal := fderiv_stepRecFn_single_eq_zero_of_lt K₄ K₁ r Δ K₀' T₀ t.1 le_rfl ι
  have hproj : EuclideanSpace.proj (𝕜 := ℝ) (⟨t.1, t.isLt⟩ : Fin M)
      (EuclideanSpace.single t (1 : ℝ)) = 1 := by
        change (EuclideanSpace.single t (1 : ℝ)) t = 1; simp
  rw [hcausal, hproj, mul_zero, zero_add, mul_one]
  obtain ⟨hK₀, hT_neg⟩ := stepPair_adm K₁ t.isLt hK₄ hΔ.le hT₀ fun j _ ↦ hι j
  exact fderiv_quarticDissipativeFlow_single_one_pos hK₄ hK₀ hT_neg hr hΔ

private lemma gradient_apply_eq_fderiv_single {M : ℕ} (f : EuclideanSpace ℝ (Fin M) → ℝ)
    (ι : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    gradient f ι j = fderiv ℝ f ι (EuclideanSpace.single j (1 : ℝ)) := by
  have hinner_single : ⟪gradient f ι, EuclideanSpace.single j (1 : ℝ)⟫ = gradient f ι j := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [← hinner_single]
  by_cases hdiff : DifferentiableAt ℝ f ι
  · rw [← hdiff.hasGradientAt.hasFDerivAt.unique hdiff.hasFDerivAt]; rfl
  · have hg0 : gradient f ι = 0 := by
      rw [← norm_eq_zero, TauCeti.norm_gradient_eq_norm_fderiv,
        fderiv_zero_of_not_differentiableAt hdiff, norm_zero]
    rw [hg0, fderiv_zero_of_not_differentiableAt hdiff, inner_zero_left, zero_apply]

/-- **Causal lower-triangular gradient structure**: for `t < j`, `gradient Φ_t(ι) j = 0`. -/
theorem gradient_quarticTrajectoryAt_eq_zero_of_lt (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ)
    (T₀ : ℝ) {M : ℕ} {t j : Fin M} (htj : t < j) (ι : EuclideanSpace ℝ (Fin M)) :
    gradient (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) ι j = 0 := by
  rw [gradient_apply_eq_fderiv_single]
  exact fderiv_quarticTrajectoryAt_single_eq_zero_of_lt K₄ K₁ r Δ K₀' T₀ htj ι

/-- **Strict diagonal gradient positivity (LICQ)**: for `0 < r`, `0 < Δ`, `0 < K₄`, `0 ≤ T₀`,
and `ι ∈ quarticPosInputSet K₀' r M`, `0 < gradient Φ_t(ι) t`. -/
theorem gradient_quarticTrajectoryAt_diag_pos {K₄ K₁ r Δ T₀ : ℝ} {K₀' : ℕ → ℝ}
    {M : ℕ} (t : Fin M) {ι : EuclideanSpace ℝ (Fin M)} (hr : 0 < r) (hΔ : 0 < Δ)
    (hK₄ : 0 < K₄) (hT₀ : 0 ≤ T₀) (hι : ι ∈ quarticPosInputSet K₀' r M) :
    0 < gradient (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) ι t := by
  rw [gradient_apply_eq_fderiv_single]
  exact fderiv_quarticTrajectoryAt_single_diag_pos t hr hΔ hK₄ hT₀ hι

end FirstOrderAndCausality

/-! ### 4. Uniform Sharp Multi-Step Hessian Bound and `PaperLib.Optimization.IsLipschitzGradOn` -/

section UniformHessianAndSmoothness

private lemma stepRecFn_zero_horizon_eq {K₄ K₁ r : ℝ} {K₀' : ℕ → ℝ} {T₀ : ℝ} {M : ℕ}
    (k : ℕ) (hkM : k ≤ M) {y : EuclideanSpace ℝ (Fin M)} (hK₄ : 0 < K₄) (hT₀ : 0 ≤ T₀)
    (hy : ∀ j : Fin M, j.1 < k → 0 < K₀' j + r * y j) :
    stepRecFn K₄ K₁ r 0 K₀' T₀ M k y = T₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : k < M := Nat.lt_of_succ_le hkM
    rw [stepRecFn_succ K₄ K₁ r 0 K₀' T₀ hk y, ih hk.le fun j hj ↦ hy j (Nat.lt_succ_of_lt hj)]
    have hK₀ : 0 < K₀' k + r * y ⟨k, hk⟩ := hy ⟨k, hk⟩ (Nat.lt_succ_self k)
    exact quarticDissipativeFlow_zero hK₄ hK₀ K₁
      (quarticDissipativeNegRoot_lt_of_nonneg hK₄ hK₀ hT₀ K₁)

private lemma norm_fderiv_stepPair_le {M : ℕ} {f : EuclideanSpace ℝ (Fin M) → ℝ} (t_k : Fin M)
    {ι : EuclideanSpace ℝ (Fin M)} {C : ℝ} (hf : DifferentiableAt ℝ f ι)
    (hC : ‖fderiv ℝ f ι‖ ≤ C) : ‖fderiv ℝ (stepPair f t_k) ι‖ ≤ 1 + C := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hderiv : HasFDerivAt (stepPair f t_k)
      ((fderiv ℝ f ι).smulRight e₀ + (EuclideanSpace.proj (𝕜 := ℝ) t_k).smulRight e₁) ι :=
    (hf.hasFDerivAt.smul_const e₀).add ((EuclideanSpace.proj (𝕜 :=
      ℝ) t_k).hasFDerivAt.smul_const e₁)
  rw [hderiv.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [norm_nonneg (fderiv ℝ f ι)]) fun v ↦ ?_
  simp only [add_apply, ContinuousLinearMap.smulRight_apply]
  have h1 : ‖(fderiv ℝ f ι v) • e₀‖ ≤ C * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, show ‖e₀‖ = 1 by simp [e₀], mul_one]
    exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg v))
  have h2 : ‖(EuclideanSpace.proj (𝕜 := ℝ) t_k v) • e₁‖ ≤ 1 * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, show ‖e₁‖ = 1 by simp [e₁], mul_one]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v t_k
  linarith [norm_add_le ((fderiv ℝ f ι v) • e₀) ((EuclideanSpace.proj (𝕜 := ℝ) t_k v) • e₁)]

private lemma fderiv_fderiv_stepPair_apply {M : ℕ} {f : EuclideanSpace ℝ (Fin M) → ℝ} (t_k : Fin M)
    {ι : EuclideanSpace ℝ (Fin M)} (hf : ContDiffAt ℝ ∞ f ι)
    (hev : ∀ᶠ y in 𝓝 ι, DifferentiableAt ℝ f y) (v w : EuclideanSpace ℝ (Fin M)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (stepPair f t_k) y) ι v w =
      (fderiv ℝ (fun y ↦ fderiv ℝ f y) ι v w) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let postSmul : (EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin M)) (EuclideanSpace ℝ (Fin 2))).flip e₀
  have hsmul : HasFDerivAt
      (fun y ↦ (fderiv ℝ f y).smulRight e₀ + (EuclideanSpace.proj (𝕜 := ℝ) t_k).smulRight e₁)
      (postSmul.comp (fderiv ℝ (fun y ↦ fderiv ℝ f y) ι)) ι :=
    (postSmul.hasFDerivAt.comp ι (ContDiffAt.hasFDerivAt_fderiv hf (by simp))).add_const _
  have hev_eq : ∀ᶠ y in 𝓝 ι, fderiv ℝ (stepPair f t_k) y =
      (fderiv ℝ f y).smulRight e₀ + (EuclideanSpace.proj (𝕜 := ℝ) t_k).smulRight e₁ := by
    filter_upwards [hev] with y hy
    exact ((hy.hasFDerivAt.smul_const e₀).add
      ((EuclideanSpace.proj (𝕜 := ℝ) t_k).hasFDerivAt.smul_const e₁)).fderiv
  rw [(hsmul.congr_of_eventuallyEq hev_eq).fderiv]; rfl

private lemma abs_bilinear_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) : |B v w| ≤ ‖B‖ * (‖v‖ * ‖w‖) := by
  rw [← Real.norm_eq_abs, ← mul_assoc]
  exact ((B v).le_opNorm w).trans (mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg w))

private lemma norm_fderiv_fderiv_stepRecFn_le_of_pos {K₄ K₁ r Δ T₀ Tmax : ℝ} {K₀' : ℕ → ℝ}
    {M : ℕ} (k : ℕ) (hkM : k ≤ M) {ι : EuclideanSpace ℝ (Fin M)}
    (hK₄ : 0 < K₄) (hK₁ : 0 < K₁) (hr : 0 ≤ r) (hΔ : 0 < Δ) (hT₀ : 0 ≤ T₀)
    (hι : ι ∈ quarticPosInputSet K₀' r M)
    (hle : ∀ j : Fin M, j.1 < k → ∀ u ∈ Icc 0 Δ,
      quarticDissipativeFlow K₄ K₁ (K₀' j) r u (stepRecFn K₄ K₁ r Δ K₀' T₀ M j.1 ι) (ι j) ≤ Tmax) :
    let α := Real.exp (-K₁ * Δ)
    let B := quarticSharpHessianBound K₄ K₁ r Δ Tmax * (1 + r / K₁) ^ 2
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin M) ↦ fderiv ℝ (stepRecFn K₄ K₁ r Δ K₀' T₀ M k) y) ι‖ ≤
      B * (1 - α ^ k) / (1 - α) := by
  intro α B
  have hα_pos : 0 < α := Real.exp_pos _
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hMΔ_nn : 0 ≤ quarticSharpHessianBound K₄ K₁ r Δ Tmax :=
    quarticSharpHessianBound_nonneg hK₄.le hK₁ hΔ.le
  induction k with
  | zero =>
    have hfn : (fun y : EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (stepRecFn K₄ K₁ r Δ K₀' T₀ M 0) y) = fun _ ↦ 0 := by
      ext y v; have h0 : stepRecFn K₄ K₁ r Δ K₀' T₀ M 0 = fun _ ↦ T₀ := rfl; rw [h0]; simp
    rw [hfn]; simp
  | succ k ih =>
    have hk : k < M := Nat.lt_of_succ_le hkM
    set t_k : Fin M := ⟨k, hk⟩; set ψ := stepPair (stepRecFn K₄ K₁ r Δ K₀' T₀ M k) t_k
    set x₀ := ψ ι
    set stepFlow : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ quarticDissipativeFlow K₄ K₁ (K₀' k) r Δ (z 0) (z 1)
    have hcomp_fn : stepRecFn K₄ K₁ r Δ K₀' T₀ M (k + 1) = stepFlow ∘ ψ := by
      ext y; rw [stepRecFn_succ K₄ K₁ r Δ K₀' T₀ hk y]
      dsimp only [Function.comp_apply, stepFlow]; rw [stepPair_zero, stepPair_one]
    obtain ⟨hK₀, hT_neg⟩ := stepPair_adm K₁ hk hK₄ hΔ.le hT₀ fun j _ ↦ hι j
    have hrec_nn := stepRecFn_nonneg K₁ hk hK₄ hΔ.le hT₀ fun j _ ↦ hι j
    have hflow_cd : ContDiffAt ℝ 2 stepFlow x₀ :=
      (contDiffAt_stepFlow hK₄ hK₀ hT_neg hΔ.le).of_le (by simp)
    have hFk_cd := contDiffAt_stepRecFn K₁ k hk.le hK₄ hΔ.le hT₀ fun j _ ↦ hι j
    have hψ_cd : ContDiffAt ℝ 2 ψ ι := ((hFk_cd.smul contDiffAt_const).add
      ((EuclideanSpace.proj (𝕜 :=
        ℝ) t_k).contDiff.contDiffAt.smul contDiffAt_const)).of_le (by simp)
    have hDψ_norm := norm_fderiv_stepPair_le t_k (hFk_cd.differentiableAt (by simp))
      (norm_fderiv_stepRecFn_le k hk.le hK₄ hK₁ hr hΔ.le hT₀ fun j _ ↦ hι j)
    have hHflow_norm : ‖fderiv ℝ (fun y ↦ fderiv ℝ stepFlow y) x₀‖ ≤
        quarticSharpHessianBound K₄ K₁ r Δ Tmax :=
      norm_fderiv_fderiv_quarticDissipativeFlow_le hK₄ hK₁ hK₀ hT_neg hr hΔ.le fun u hu ↦
        ⟨by simpa [x₀, ψ] using flow_nonneg_of_nonneg hK₄ (hι t_k) hrec_nn hu.1,
         by simpa [x₀, ψ] using hle t_k (Nat.lt_succ_self k) u hu⟩
    have hJ₁_pos := fderiv_quarticDissipativeFlow_single_zero_pos hK₄ hK₀ hT_neg hΔ.le
    have hJ₁_le : fderiv ℝ stepFlow x₀ (EuclideanSpace.single 0 1) ≤ α :=
      fderiv_quarticDissipativeFlow_single_zero_le_exp hK₄ hK₀ hT_neg hΔ.le fun u hu ↦ by
        simpa [x₀, ψ] using flow_nonneg_of_nonneg hK₄ (hι t_k) hrec_nn hu.1
    set Hk := fderiv ℝ (fun y ↦ fderiv ℝ (stepRecFn K₄ K₁ r Δ K₀' T₀ M k) y) ι
    have hev_Fk : ∀ᶠ y in 𝓝 ι, DifferentiableAt ℝ (stepRecFn K₄ K₁ r Δ K₀' T₀ M k) y :=
      ((isOpen_quarticPosInputSet K₀' r M).eventually_mem hι).mono fun y hy ↦
        (contDiffAt_stepRecFn K₁ k hk.le hK₄ hΔ.le hT₀ fun j _ ↦ hy j).differentiableAt (by simp)
    have hstep_norm : ‖fderiv ℝ (fun y ↦
        fderiv ℝ (stepRecFn K₄ K₁ r Δ K₀' T₀ M (k + 1)) y) ι‖ ≤ α * ‖Hk‖ + B := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      rw [hcomp_fn, TauCeti.fderiv_fderiv_comp_apply (f := stepFlow) (φ := ψ) hflow_cd hψ_cd v w,
        fderiv_fderiv_stepPair_apply t_k hFk_cd hev_Fk v w, map_smul, smul_eq_mul]
      have hv := ((fderiv ℝ ψ ι).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hDψ_norm (norm_nonneg v))
      have hw := ((fderiv ℝ ψ ι).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right hDψ_norm (norm_nonneg w))
      have hterm1 : |fderiv ℝ (fun y ↦ fderiv ℝ stepFlow y) x₀
          (fderiv ℝ ψ ι v) (fderiv ℝ ψ ι w)| ≤ B * (‖v‖ * ‖w‖) :=
        (abs_bilinear_apply_le _ _ _).trans <|
          (mul_le_mul hHflow_norm (mul_le_mul hv hw (norm_nonneg _) (by positivity))
            (by positivity) hMΔ_nn).trans_eq (by dsimp [B]; ring)
      have hterm2 : |Hk v w * fderiv ℝ stepFlow x₀ (EuclideanSpace.single 0 1)| ≤
          α * ‖Hk‖ * (‖v‖ * ‖w‖) := by
        rw [abs_mul, abs_of_nonneg hJ₁_pos.le]
        exact (mul_le_mul (abs_bilinear_apply_le Hk v w) hJ₁_le hJ₁_pos.le (by positivity)).trans_eq
          (by ring)
      rw [Real.norm_eq_abs]
      linarith [abs_add_le
        (fderiv ℝ (fun y ↦ fderiv ℝ stepFlow y) x₀ (fderiv ℝ ψ ι v) (fderiv ℝ ψ ι w))
        (Hk v w * fderiv ℝ stepFlow x₀ (EuclideanSpace.single 0 1))]
    have hgeom : α * (B * (1 - α ^ k) / (1 - α)) + B = B * (1 - α ^ (k + 1)) / (1 - α) := by
      field_simp [h1mα_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left (ih hk.le fun j hj u hu ↦ hle j (Nat.lt_succ_of_lt hj) u hu)
      hα_pos.le]

/-- **Uniform sharp multi-step Hessian operator-norm bound (`C_Δ^sharp`)**:
for `0 < K₄`, `0 < K₁`, `0 ≤ r`, `0 ≤ Δ`, `0 ≤ T₀`, `ι ∈ quarticPosInputSet K₀' r M`, and
upper trapping `T_j(u) ≤ Tmax` along `[0, Δ]` for all `j ≤ t`,
`‖∇² quarticTrajectoryAt(t)(ι)‖ ≤ ODE.quarticSharpUniformHessianBound K₄ K₁ r Δ Tmax`. -/
theorem norm_fderiv_fderiv_quarticTrajectoryAt_le {K₄ K₁ r Δ T₀ Tmax : ℝ} {K₀' : ℕ → ℝ}
    {M : ℕ} (t : Fin M) {ι : EuclideanSpace ℝ (Fin M)}
    (hK₄ : 0 < K₄) (hK₁ : 0 < K₁) (hr : 0 ≤ r) (hΔ : 0 ≤ Δ) (hT₀ : 0 ≤ T₀)
    (hι : ι ∈ quarticPosInputSet K₀' r M)
    (hle : ∀ j : Fin M, j ≤ t → ∀ u ∈ Icc 0 Δ,
      quarticDissipativeFlow K₄ K₁ (K₀' j) r u
        (quarticStepRec K₄ K₁ r Δ K₀' T₀ j.1 (fun k ↦ if h : k < M then ι ⟨k, h⟩ else 0))
        (ι j) ≤ Tmax) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin M) ↦
      fderiv ℝ (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) y) ι‖ ≤
      quarticSharpUniformHessianBound K₄ K₁ r Δ Tmax := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔ_pos
  · have hev : quarticTrajectoryAt K₄ K₁ r 0 K₀' T₀ t =ᶠ[𝓝 ι] fun _ ↦ T₀ :=
      ((isOpen_quarticPosInputSet K₀' r M).eventually_mem hι).mono fun y hy ↦
        stepRecFn_zero_horizon_eq (t.1 + 1) t.isLt hK₄ hT₀ fun j _ ↦ hy j
    have hev_df : (fun y : EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (quarticTrajectoryAt K₄ K₁ r 0 K₀' T₀ t) y) =ᶠ[𝓝 ι] fun _ ↦ 0 :=
      (hev.fderiv (𝕜 := ℝ)).mono fun y hy ↦ by dsimp only; rw [hy]; ext v; simp
    rw [hev_df.fderiv_eq]; simp only [fderiv_const_apply, norm_zero]
    exact quarticSharpUniformHessianBound_nonneg hK₄.le hK₁ le_rfl
  · have hrec := norm_fderiv_fderiv_stepRecFn_le_of_pos (t.1 + 1) t.isLt hK₄ hK₁ hr hΔ_pos
      hT₀ hι fun j hj u hu ↦ hle j (Nat.lt_succ_iff.mp hj) u hu
    dsimp only at hrec
    set α := Real.exp (-K₁ * Δ); set MΔ := quarticSharpHessianBound K₄ K₁ r Δ Tmax
    set B := MΔ * (1 + r / K₁) ^ 2
    have hα_pos : 0 < α := Real.exp_pos _
    have h1mα_pos : 0 < 1 - α := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have hMΔ_nn : 0 ≤ MΔ := quarticSharpHessianBound_nonneg hK₄.le hK₁ hΔ_pos.le
    have hB_nn : 0 ≤ B := mul_nonneg hMΔ_nn (sq_nonneg _)
    have hpow_nn : 0 ≤ α ^ (t.1 + 1) := pow_nonneg hα_pos.le _
    have hnum_le : B * (1 - α ^ (t.1 + 1)) ≤ B := by nlinarith
    rw [quarticSharpUniformHessianBound_def]
    exact hrec.trans
      ((div_le_div_of_nonneg_right hnum_le h1mα_pos.le).trans (le_add_of_nonneg_left hMΔ_nn))

/-- Corollary of `ODE.norm_fderiv_fderiv_quarticTrajectoryAt_le` on `ODE.quarticTrappedInputSet`
when `0 ≤ T₀ ≤ Tmax`. -/
theorem norm_fderiv_fderiv_quarticTrajectoryAt_le_of_trapped {K₄ K₁ r Δ T₀ Tmax : ℝ}
    {K₀' : ℕ → ℝ} {M : ℕ} (t : Fin M) {ι : EuclideanSpace ℝ (Fin M)}
    (hK₄ : 0 < K₄) (hK₁ : 0 < K₁) (hr : 0 ≤ r) (hΔ : 0 ≤ Δ)
    (hT₀_nonneg : 0 ≤ T₀) (hT₀_le : T₀ ≤ Tmax)
    (hι : ι ∈ quarticTrappedInputSet K₄ K₁ r Tmax K₀' M) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin M) ↦
      fderiv ℝ (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) y) ι‖ ≤
      quarticSharpUniformHessianBound K₄ K₁ r Δ Tmax :=
  norm_fderiv_fderiv_quarticTrajectoryAt_le t hK₄ hK₁ hr hΔ hT₀_nonneg
    (quarticTrappedInputSet_subset_pos _ _ _ _ _ _ hι) fun j _ u hu ↦
      (quarticTrajectoryAt_flow_mem_Icc (s := u) j hK₄ hT₀_nonneg hT₀_le hΔ hu hι).2

private lemma isLipschitzGradOn_quarticTrajectoryAt_of_convex {K₄ K₁ r Δ T₀ L : ℝ}
    {K₀' : ℕ → ℝ} {M : ℕ} (t : Fin M) {C : Set (EuclideanSpace ℝ (Fin M))}
    (hK₄ : 0 < K₄) (hΔ : 0 ≤ Δ) (hT₀ : 0 ≤ T₀) (hL : 0 ≤ L) (hC : Convex ℝ C)
    (hC_pos : C ⊆ quarticPosInputSet K₀' r M)
    (hH : ∀ x ∈ C, ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin M) ↦
      fderiv ℝ (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) y) x‖ ≤ L) :
    PaperLib.Optimization.IsLipschitzGradOn L
      (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t)
      (fun ι ↦ gradient (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) ι) C := by
  let f := quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t
  have hcd : ∀ x ∈ C, ContDiffAt ℝ ∞ f x := fun x hx ↦
    contDiffAt_quarticTrajectoryAt t hK₄ hΔ hT₀ fun j _ ↦ hC_pos hx j
  refine PaperLib.Optimization.isLipschitzGradOn_iff.2
    ⟨hL, fun x hx ↦ (hcd x hx).differentiableAt (by simp) |>.hasGradientAt.hasFDerivAt,
    fun x hx y hy ↦ ?_⟩
  rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]
  exact hC.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ (ContDiffAt.hasFDerivAt_fderiv (hcd z hz) (by simp)).hasFDerivWithinAt) hH hy hx

/-- Segment quadratic smoothness for `ODE.quarticTrajectoryAt`: on any segment `[y, z]` contained
in `ODE.quarticPosInputSet` whose points keep intermediate trajectories `≤ Tmax`,
`|Φ_t(z) - Φ_t(y) - ⟪gradient Φ_t(y), z - y⟫| ≤ (C_Δ^sharp / 2) * ‖z - y‖^2`. -/
theorem abs_sub_sub_inner_quarticTrajectoryAt_le_of_segment {K₄ K₁ r Δ T₀ Tmax : ℝ}
    {K₀' : ℕ → ℝ} {M : ℕ} (t : Fin M) {y z : EuclideanSpace ℝ (Fin M)}
    (hK₄ : 0 < K₄) (hK₁ : 0 < K₁) (hr : 0 ≤ r) (hΔ : 0 ≤ Δ) (hT₀ : 0 ≤ T₀)
    (hseg_pos : segment ℝ y z ⊆ quarticPosInputSet K₀' r M)
    (hseg_le : ∀ x ∈ segment ℝ y z, ∀ j : Fin M, j ≤ t → ∀ u ∈ Icc 0 Δ,
      quarticDissipativeFlow K₄ K₁ (K₀' j) r u
        (quarticStepRec K₄ K₁ r Δ K₀' T₀ j.1 (fun k ↦ if h : k < M then x ⟨k, h⟩ else 0))
        (x j) ≤ Tmax) :
    |quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t z -
        quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t y -
        ⟪gradient (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) y, z - y⟫| ≤
      quarticSharpUniformHessianBound K₄ K₁ r Δ Tmax / 2 * ‖z - y‖ ^ 2 :=
  (isLipschitzGradOn_quarticTrajectoryAt_of_convex t hK₄ hΔ hT₀
    (quarticSharpUniformHessianBound_nonneg hK₄.le hK₁ hΔ) (convex_segment y z) hseg_pos
    fun x hx ↦ norm_fderiv_fderiv_quarticTrajectoryAt_le t hK₄ hK₁ hr hΔ hT₀
      (hseg_pos hx) (hseg_le x hx)).abs_sub_sub_inner_le
    (convex_segment y z) (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)

/-- Domain-restricted `PaperLib.Optimization.IsLipschitzGradOn` smoothness of
`ODE.quarticTrajectoryAt` on the convex invariant input set `ODE.quarticTrappedInputSet` with
constant `ODE.quarticSharpUniformHessianBound K₄ K₁ r Δ Tmax`. -/
theorem isLipschitzGradOn_quarticTrajectoryAt_trapped {K₄ K₁ r Δ T₀ Tmax : ℝ}
    {K₀' : ℕ → ℝ} {M : ℕ} (t : Fin M)
    (hK₄ : 0 < K₄) (hK₁ : 0 < K₁) (hr : 0 ≤ r) (hΔ : 0 ≤ Δ)
    (hT₀_nonneg : 0 ≤ T₀) (hT₀_le : T₀ ≤ Tmax) :
    PaperLib.Optimization.IsLipschitzGradOn (quarticSharpUniformHessianBound K₄ K₁ r Δ Tmax)
      (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t)
      (fun ι ↦ gradient (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) ι)
      (quarticTrappedInputSet K₄ K₁ r Tmax K₀' M) :=
  isLipschitzGradOn_quarticTrajectoryAt_of_convex t hK₄ hΔ hT₀_nonneg
    (quarticSharpUniformHessianBound_nonneg hK₄.le hK₁ hΔ)
    (convex_quarticTrappedInputSet K₄ K₁ r Tmax K₀' M)
    (quarticTrappedInputSet_subset_pos K₄ K₁ r Tmax K₀' M)
    fun _ hι ↦ norm_fderiv_fderiv_quarticTrajectoryAt_le_of_trapped t hK₄ hK₁ hr hΔ
      hT₀_nonneg hT₀_le hι

/-- Quadratic smoothness sandwich on `ODE.quarticTrappedInputSet` with constant
`ODE.quarticSharpUniformHessianBound K₄ K₁ r Δ Tmax`. -/
theorem abs_sub_sub_inner_quarticTrajectoryAt_trapped_le {K₄ K₁ r Δ T₀ Tmax : ℝ}
    {K₀' : ℕ → ℝ} {M : ℕ} (t : Fin M) {y z : EuclideanSpace ℝ (Fin M)}
    (hK₄ : 0 < K₄) (hK₁ : 0 < K₁) (hr : 0 ≤ r) (hΔ : 0 ≤ Δ)
    (hT₀_nonneg : 0 ≤ T₀) (hT₀_le : T₀ ≤ Tmax)
    (hy : y ∈ quarticTrappedInputSet K₄ K₁ r Tmax K₀' M)
    (hz : z ∈ quarticTrappedInputSet K₄ K₁ r Tmax K₀' M) :
    |quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t z -
        quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t y -
        ⟪gradient (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) y, z - y⟫| ≤
      quarticSharpUniformHessianBound K₄ K₁ r Δ Tmax / 2 * ‖z - y‖ ^ 2 :=
  (isLipschitzGradOn_quarticTrajectoryAt_trapped
    t hK₄ hK₁ hr hΔ hT₀_nonneg hT₀_le).abs_sub_sub_inner_le
    (convex_quarticTrappedInputSet K₄ K₁ r Tmax K₀' M) hy hz

end UniformHessianAndSmoothness

/-! ### 5. Non-Vacuity Witness -/

section Witness

/-- Concrete 2-period non-vacuity witness `(K₄, K₁, K₀', r, Δ, T₀, Tmax) = (1, 4, 1, 4, 1, 1, 2)`
at steady-state input `ι = (1, 1)` verifying trapping, causal lower-triangular LICQ positivity,
first-order gradient bounds, `PaperLib.Optimization.IsLipschitzGradOn`, and positivity of
`ODE.quarticSharpUniformHessianBound`. -/
theorem quarticMultiStep_nonvacuity_witness :
    ∃ (K₄ K₁ r Δ T₀ Tmax : ℝ) (K₀' : ℕ → ℝ) (ι : EuclideanSpace ℝ (Fin 2)),
      0 < K₄ ∧ 0 < K₁ ∧ 0 < r ∧ 0 < Δ ∧ 0 ≤ T₀ ∧ T₀ ≤ Tmax ∧
      ι ∈ quarticTrappedInputSet K₄ K₁ r Tmax K₀' 2 ∧
      (∀ t : Fin 2, quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t ι ∈ Icc 0 Tmax) ∧
      gradient (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ 0) ι 1 = 0 ∧
      (∀ t : Fin 2, 0 < gradient (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) ι t) ∧
      (∀ t : Fin 2, ‖gradient (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) ι‖ ≤ r / K₁) ∧
      (∀ t : Fin 2,
        ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          fderiv ℝ (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) y) ι‖ ≤
          quarticSharpUniformHessianBound K₄ K₁ r Δ Tmax) ∧
      (∀ t : Fin 2, PaperLib.Optimization.IsLipschitzGradOn
        (quarticSharpUniformHessianBound K₄ K₁ r Δ Tmax)
        (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t)
        (fun y ↦ gradient (quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) y)
        (quarticTrappedInputSet K₄ K₁ r Tmax K₀' 2)) ∧
      0 < quarticSharpUniformHessianBound K₄ K₁ r Δ Tmax := by
  let K₀' : ℕ → ℝ := fun _ ↦ 1; let ι : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hι_mem : ι ∈ quarticTrappedInputSet 1 4 4 2 K₀' 2 := fun t ↦ by
    fin_cases t <;> simp [ι, K₀'] <;> norm_num
  have hι_pos := quarticTrappedInputSet_subset_pos _ _ _ _ _ _ hι_mem
  have hsub : 0 < 1 - Real.exp (-(4 : ℝ) * 1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hM_pos : 0 < quarticSharpHessianBound 1 4 4 1 2 := by
    rw [quarticSharpHessianBound_def]; positivity
  have hC_pos : 0 < quarticSharpUniformHessianBound 1 4 4 1 2 := by
    rw [quarticSharpUniformHessianBound_def]; positivity
  exact ⟨1, 4, 4, 1, 1, 2, K₀', ι, zero_lt_one, by norm_num, by norm_num, zero_lt_one,
    zero_le_one, by norm_num, hι_mem,
    fun t ↦ quarticTrajectoryAt_mem_Icc t zero_lt_one zero_le_one (by norm_num) zero_le_one hι_mem,
    gradient_quarticTrajectoryAt_eq_zero_of_lt 1 4 4 1 K₀' 1 (by decide : (0 : Fin 2) < 1) ι,
    fun t ↦ gradient_quarticTrajectoryAt_diag_pos t (by norm_num) zero_lt_one zero_lt_one
      zero_le_one hι_pos,
    fun t ↦ norm_gradient_quarticTrajectoryAt_le t zero_lt_one (by norm_num) (by norm_num)
      zero_le_one zero_le_one fun j _ ↦ hι_pos j,
    fun t ↦ norm_fderiv_fderiv_quarticTrajectoryAt_le_of_trapped t zero_lt_one (by norm_num)
      (by norm_num) zero_le_one zero_le_one (by norm_num) hι_mem,
    fun t ↦ isLipschitzGradOn_quarticTrajectoryAt_trapped t zero_lt_one (by norm_num) (by norm_num)
      zero_le_one zero_le_one (by norm_num),
    hC_pos⟩

end Witness

end ODE

end
