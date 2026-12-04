/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.AutonomousJet
public import PaperLib.LinearAlgebra.StructuredTensor.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.ODE.LocalFlow

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Variational Equations and State Transition Tensors for Autonomous ODEs

Variational calculus along flows of autonomous ODEs `x'(t) = F(x(t))` and higher-order state
transition tensors:

1. **Local dynamics tensors, Jacobians, and state transition tensors** (`ODE.jacobian`,
   `ODE.localDynamicsTensor`, `ODE.stateTransitionMatrix`, `ODE.stateTransitionTensor`).
2. **First- and second-order variational equations and local flow bridge**
   (`ODE.hasDerivAt_fderiv_flow`, `ODE.hasDerivAt_stateTransitionMatrix`,
   `ODE.hasDerivAt_sndFDeriv_flow`, `ODE.hasDerivAt_stateTransitionTensor2_apply`, and
   `TauCeti.ODE.exists_contDiffAt_localFlow` bridges).

## Main declarations

* `ODE.jacobian`, `ODE.jacobian_def`, `ODE.jacobian_apply`, `ODE.jacobian_apply_eq_fderiv`,
  `ODE.jacobian_mulVec`, `ODE.jacobian_id`, `ODE.jacobian_comp`.
* `ODE.localDynamicsTensor`, `ODE.localDynamicsTensor_def`, `ODE.localDynamicsTensor_apply`,
  `ODE.localDynamicsTensor_zero_apply`, `ODE.localDynamicsTensor_one_apply`,
  `ODE.localDynamicsTensor_one_eq_coordDeriv`, `ODE.localDynamicsTensor_two_apply`,
  `ODE.isSymmetric_localDynamicsTensor`.
* `ODE.stateTransitionMatrix`, `ODE.stateTransitionMatrix_def`, `ODE.stateTransitionMatrix_apply`,
  `ODE.stateTransitionMatrix_self`, `ODE.stateTransitionMatrix_mulVec`.
* `ODE.stateTransitionTensor`, `ODE.stateTransitionTensor_def`, `ODE.stateTransitionTensor_apply`,
  `ODE.stateTransitionTensor_one_toMatrix`, `ODE.stateTransitionTensor_one_apply`,
  `ODE.stateTransitionTensor_two_apply`, `ODE.isSymmetric_stateTransitionTensor`,
  `ODE.stateTransitionTensor_self`.
* `ODE.hasDerivAt_fderiv_flow`, `ODE.hasDerivAt_stateTransitionMatrix_apply`,
  `ODE.hasDerivAt_stateTransitionMatrix`, `ODE.hasDerivAt_sndFDeriv_flow`,
  `ODE.hasDerivAt_sndFDeriv_flow_apply`, `ODE.hasDerivAt_stateTransitionTensor2_apply`,
  `ODE.exists_localFlow_hasDerivAt_fderiv`, `ODE.exists_localFlow_hasDerivAt_sndFDeriv`,
  `ODE.exists_localFlow_variational_fin`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MultiIndex Set Topology
open scoped ContDiff Nat

namespace ODE

/-! ### 1. Local Dynamics Tensors, Jacobians, and State Transition Tensors -/

section LocalDynamicsAndTransition

private lemma iteratedFDeriv_swap_zero_one_at {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : E → F} {x : E} (hf : ContDiffAt ℝ ((n + 2 : ℕ) : ℕ∞ω) f x)
    (u v : E) (m : Fin n → E) :
    iteratedFDeriv ℝ (n + 2) f x (Fin.cons u (Fin.cons v m)) =
      iteratedFDeriv ℝ (n + 2) f x (Fin.cons v (Fin.cons u m)) := by
  let g : E → F := fun y ↦ iteratedFDeriv ℝ n f y m
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) F m
  have hg : ContDiffAt ℝ 2 g x :=
    ev.contDiff.contDiffAt.comp x (hf.iteratedFDeriv_right (by norm_cast; omega))
  have hn_top : ((n + 2 : ℕ) : ℕ∞ω) ≠ ∞ :=
    fun h ↦ ENat.natCast_ne_top (n + 2) (WithTop.coe_injective h)
  obtain ⟨U, hUx, hU⟩ := hf.contDiffOn le_rfl (fun h ↦ absurd h hn_top)
  obtain ⟨V, hVU, hVopen, hVx⟩ := mem_nhds_iff.mp hUx
  have hstep : ∀ a b : E,
      fderiv ℝ (fderiv ℝ g) x a b =
        iteratedFDeriv ℝ (n + 2) f x (Fin.cons a (Fin.cons b m)) := fun a b ↦ by
    have hdg : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hg.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
    let evb : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F b
    have hcomp1 : HasFDerivAt (fun y ↦ evb (fderiv ℝ g y))
        (evb.comp (fderiv ℝ (fderiv ℝ g) x)) x := evb.hasFDerivAt.comp x hdg.hasFDerivAt
    have hev : (fun y ↦ fderiv ℝ g y b) =ᶠ[𝓝 x]
        fun y ↦ iteratedFDeriv ℝ (n + 1) f y (Fin.cons b m) := by
      filter_upwards [hVopen.mem_nhds hVx] with y hy
      have hdiff_n : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) y :=
        ((hU y (hVU hy)).contDiffAt
          (Filter.mem_of_superset (hVopen.mem_nhds hy) hVU)).differentiableAt_iteratedFDeriv
          (by norm_cast; omega)
      have h1 : fderiv ℝ g y b = fderiv ℝ (iteratedFDeriv ℝ n f) y b m :=
        congrArg (fun L : E →L[ℝ] F ↦ L b) (ev.hasFDerivAt.comp y hdiff_n.hasFDerivAt).fderiv
      rw [h1, iteratedFDeriv_succ_apply_left]; simp
    have hdiff_n1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (n + 1) f) x :=
      hf.differentiableAt_iteratedFDeriv (by norm_cast; omega)
    let ev2 := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) ↦ E) F (Fin.cons b m)
    have hcomp2 : HasFDerivAt (fun y ↦ ev2 (iteratedFDeriv ℝ (n + 1) f y))
        (ev2.comp (fderiv ℝ (iteratedFDeriv ℝ (n + 1) f) x)) x :=
      ev2.hasFDerivAt.comp x hdiff_n1.hasFDerivAt
    have h1 : fderiv ℝ (fderiv ℝ g) x a b = fderiv ℝ (fun y ↦ evb (fderiv ℝ g y)) x a := by
      rw [hcomp1.fderiv]; rfl
    rw [h1]; change fderiv ℝ (fun y ↦ fderiv ℝ g y b) x a = _; rw [hev.fderiv_eq]
    change fderiv ℝ (fun y ↦ ev2 (iteratedFDeriv ℝ (n + 1) f y)) x a = _
    rw [hcomp2.fderiv, iteratedFDeriv_succ_apply_left]; rfl
  rw [← hstep u v, ← hstep v u, hg.isSymmSndFDerivAt (by simp) u v]

private lemma iteratedFDeriv_comp_perm_on {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (k : ℕ) (f : E → F) (U : Set E), IsOpen U →
      (∀ y ∈ U, ContDiffAt ℝ (k : ℕ∞ω) f y) →
      ∀ y ∈ U, ∀ (σ : Equiv.Perm (Fin k)) (m : Fin k → E),
        iteratedFDeriv ℝ k f y (m ∘ σ) = iteratedFDeriv ℝ k f y m
  | 0, _, _, _, _, _, _, _, _ => by congr 1; ext i; exact Fin.elim0 i
  | 1, _, _, _, _, _, _, σ, _ => by congr 1; ext i; fin_cases i; simp [Fin.eq_zero (σ 0)]
  | n + 2, f, U, hU, hf, y, hy, σ, m => by
      have hfix0 : ∀ (τ : Equiv.Perm (Fin (n + 2))), τ 0 = 0 → ∀ g : Fin (n + 2) → E,
          iteratedFDeriv ℝ (n + 2) f y (g ∘ τ) = iteratedFDeriv ℝ (n + 2) f y g := by
        intro τ hτ0 g
        have hnz : ∀ i : Fin (n + 1), τ i.succ ≠ 0 := fun i h ↦
          Fin.succ_ne_zero i (τ.injective (h.trans hτ0.symm))
        have hsnz : ∀ i : Fin (n + 1), τ.symm i.succ ≠ 0 := fun i h ↦
          Fin.succ_ne_zero i (τ.symm.injective (h.trans (τ.symm_apply_eq.mpr hτ0.symm).symm))
        let fτ : Fin (n + 1) → Fin (n + 1) := fun i ↦
          ⟨(τ i.succ).1 - 1, by have := Nat.pos_of_ne_zero (Fin.val_ne_of_ne (hnz i)); omega⟩
        let gτ : Fin (n + 1) → Fin (n + 1) := fun i ↦
          ⟨(τ.symm i.succ).1 - 1, by
            have := Nat.pos_of_ne_zero (Fin.val_ne_of_ne (hsnz i)); omega⟩
        have hfτ : ∀ i, (fτ i).succ = τ i.succ := fun i ↦ Fin.ext (by
          have := Nat.pos_of_ne_zero (Fin.val_ne_of_ne (hnz i)); simp [fτ]; omega)
        have hgτ : ∀ i, (gτ i).succ = τ.symm i.succ := fun i ↦ Fin.ext (by
          have := Nat.pos_of_ne_zero (Fin.val_ne_of_ne (hsnz i)); simp [gτ]; omega)
        let τ' : Equiv.Perm (Fin (n + 1)) :=
          { toFun := fτ, invFun := gτ
            left_inv := fun i ↦ Fin.succ_injective (n + 1)
              ((hgτ (fτ i)).trans ((congrArg τ.symm (hfτ i)).trans (τ.symm_apply_apply i.succ)))
            right_inv := fun i ↦ Fin.succ_injective (n + 1)
              ((hfτ (gτ i)).trans ((congrArg τ (hgτ i)).trans (τ.apply_symm_apply i.succ))) }
        have htail : Fin.tail (g ∘ τ) = (Fin.tail g) ∘ τ' :=
          funext fun i ↦ by simp [Fin.tail, τ', hfτ]
        rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
        simp only [Function.comp_apply, hτ0, htail]
        have hev : (fun z ↦ iteratedFDeriv ℝ (n + 1) f z ((Fin.tail g) ∘ τ')) =ᶠ[𝓝 y]
            fun z ↦ iteratedFDeriv ℝ (n + 1) f z (Fin.tail g) :=
          Filter.eventuallyEq_of_mem (hU.mem_nhds hy) fun z hz ↦
            iteratedFDeriv_comp_perm_on (n + 1) f U hU
              (fun w hw ↦ (hf w hw).of_le (by norm_cast; omega)) z hz τ' (Fin.tail g)
        have hdiff1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (n + 1) f) y :=
          (hf y hy).differentiableAt_iteratedFDeriv (by norm_cast; omega)
        let evL := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) ↦ E) F ((Fin.tail g) ∘ τ')
        let evR := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) ↦ E) F (Fin.tail g)
        have hL' : HasFDerivAt (fun z ↦ evL (iteratedFDeriv ℝ (n + 1) f z))
            (evL.comp (fderiv ℝ (iteratedFDeriv ℝ (n + 1) f) y)) y :=
          evL.hasFDerivAt.comp y hdiff1.hasFDerivAt
        have hR' : HasFDerivAt (fun z ↦ evR (iteratedFDeriv ℝ (n + 1) f z))
            (evR.comp (fderiv ℝ (iteratedFDeriv ℝ (n + 1) f) y)) y :=
          evR.hasFDerivAt.comp y hdiff1.hasFDerivAt
        have hL : fderiv ℝ (fun z ↦ evL (iteratedFDeriv ℝ (n + 1) f z)) y (g 0) =
            fderiv ℝ (iteratedFDeriv ℝ (n + 1) f) y (g 0) ((Fin.tail g) ∘ τ') := by
          rw [hL'.fderiv]; rfl
        have hR : fderiv ℝ (fun z ↦ evR (iteratedFDeriv ℝ (n + 1) f z)) y (g 0) =
            fderiv ℝ (iteratedFDeriv ℝ (n + 1) f) y (g 0) (Fin.tail g) := by
          rw [hR'.fderiv]; rfl
        rw [← hL, ← hR]; exact congrArg (fun L : E →L[ℝ] F ↦ L (g 0)) hev.fderiv_eq
      have hswap01 : ∀ g : Fin (n + 2) → E,
          iteratedFDeriv ℝ (n + 2) f y (g ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (n + 2) f y g := by
        intro g
        have h1 : g ∘ Equiv.swap (0 : Fin (n + 2)) 1 =
            Fin.cons (g 1) (Fin.cons (g 0) (fun r : Fin n ↦ g r.succ.succ)) := by
          funext i
          refine Fin.cases (by simp) (fun i' ↦ Fin.cases (by simp) (fun i'' ↦ ?_) i') i
          have h0 : i''.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
          have h1' : i''.succ.succ ≠ (1 : Fin (n + 2)) := fun h ↦ by
            have := congrArg Fin.val h; simp at this
          simp [Equiv.swap_apply_of_ne_of_ne h0 h1']
        have h2 : g = Fin.cons (g 0) (Fin.cons (g 1) (fun r : Fin n ↦ g r.succ.succ)) := by
          funext i; refine Fin.cases (by simp) (fun i' ↦ Fin.cases (by simp) (fun _ ↦ by simp) i') i
        rw [h1]; conv_rhs => rw [h2]
        exact iteratedFDeriv_swap_zero_one_at (hf y hy) (g 1) (g 0) _
      have hswap0 : ∀ (j : Fin (n + 2)) (g : Fin (n + 2) → E),
          iteratedFDeriv ℝ (n + 2) f y (g ∘ Equiv.swap 0 j) = iteratedFDeriv ℝ (n + 2) f y g := by
        intro j g
        rcases eq_or_ne j 0 with rfl | hj0
        · simp
        rcases eq_or_ne j 1 with rfl | hj1
        · exact hswap01 g
        have hdecomp : Equiv.swap (0 : Fin (n + 2)) j =
            Equiv.swap 1 j * Equiv.swap 0 1 * Equiv.swap 1 j := by
          ext i; simp only [Equiv.Perm.mul_apply]
          rcases eq_or_ne i 0 with rfl | hi0
          · simp [Equiv.swap_apply_of_ne_of_ne zero_ne_one hj0.symm]
          rcases eq_or_ne i j with rfl | hij
          · simp [Equiv.swap_apply_of_ne_of_ne zero_ne_one hj0.symm]
          rcases eq_or_ne i 1 with rfl | hi1
          · simp [Equiv.swap_apply_of_ne_of_ne one_ne_zero hij,
              Equiv.swap_apply_of_ne_of_ne hj0 hj1]
          · simp [Equiv.swap_apply_of_ne_of_ne hi0 hij, Equiv.swap_apply_of_ne_of_ne hi1 hij,
              Equiv.swap_apply_of_ne_of_ne hi0 hi1]
        have h1j0 : (Equiv.swap (1 : Fin (n + 2)) j) 0 = 0 :=
          Equiv.swap_apply_of_ne_of_ne zero_ne_one hj0.symm
        have hmul : ∀ (α β : Equiv.Perm (Fin (n + 2))) (h : Fin (n + 2) → E),
            h ∘ ⇑(α * β) = (h ∘ ⇑α) ∘ ⇑β := fun _ _ _ ↦ rfl
        rw [hdecomp, hmul, hmul, hfix0 _ h1j0, hswap01, hfix0 _ h1j0]
      let τ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 (σ 0) * σ
      have hτ0 : τ 0 = 0 := by simp [τ, Equiv.swap_apply_right]
      have hmul : m ∘ ⇑σ = (m ∘ ⇑(Equiv.swap 0 (σ 0))) ∘ ⇑τ := by ext i; simp [τ]
      rw [hmul, hfix0 τ hτ0, hswap0 (σ 0)]

private lemma iteratedFDeriv_comp_perm_at {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f : E → F} {x : E} (hf : ContDiffAt ℝ (k : ℕ∞ω) f x)
    (σ : Equiv.Perm (Fin k)) (m : Fin k → E) :
    iteratedFDeriv ℝ k f x (m ∘ σ) = iteratedFDeriv ℝ k f x m := by
  obtain ⟨u, hux, hu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUu, hUopen, hUx⟩ := mem_nhds_iff.mp hux
  exact iteratedFDeriv_comp_perm_on k f U hUopen
    (fun y hy ↦ (hu y (hUu hy)).contDiffAt (Filter.mem_of_superset (hUopen.mem_nhds hy) hUu))
    x hUx σ m

private lemma iteratedFDeriv_two_basis_eq_coordDeriv {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hg : ContDiffAt ℝ 2 g x) (j k : Fin n) :
    iteratedFDeriv ℝ 2 g x ![(Pi.single j (1 : ℝ) : Fin n → ℝ), Pi.single k 1] =
      MultiIndex.coordDeriv ℝ j (MultiIndex.coordDeriv ℝ k g) x := by
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain ⟨u, hux, _⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨U, _, hUopen, hUx⟩ := mem_nhds_iff.mp hux
  let ev := ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ) : Fin n → ℝ)
  have hev : MultiIndex.coordDeriv ℝ k g =ᶠ[𝓝 x] fun y ↦ ev (fderiv ℝ g y) :=
    Filter.eventuallyEq_of_mem (hUopen.mem_nhds hUx) fun y _ ↦ by
      simp [ev, MultiIndex.coordDeriv_apply]
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hev_fd : fderiv ℝ (fun y ↦ ev (fderiv ℝ g y)) x = ev.comp (fderiv ℝ (fderiv ℝ g) x) :=
    (ev.hasFDerivAt.comp x hdg.hasFDerivAt).fderiv
  rw [MultiIndex.coordDeriv_apply, hev.fderiv_eq, hev_fd]
  simp [ev]

private lemma iteratedFDeriv_proj_comp {n k : ℕ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hg : ContDiffAt ℝ (k : ℕ∞ω) g x) (i : Fin n) (v : Fin k → Fin n → ℝ) :
    iteratedFDeriv ℝ k (fun y ↦ g y i) x v = (iteratedFDeriv ℝ k g x v) i :=
  congrArg (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin n → ℝ) ℝ ↦ m v)
    ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).iteratedFDeriv_comp_left
      hg le_rfl)

/-- Coordinate Jacobian matrix of `F : (Fin n → ℝ) → (Fin n → ℝ)` at `x`. -/
def jacobian {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ MultiIndex.coordDeriv ℝ j (fun y ↦ F y i) x

/-- Defining formula for `ODE.jacobian`. -/
theorem jacobian_def {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    jacobian F x = Matrix.of fun i j ↦ MultiIndex.coordDeriv ℝ j (fun y ↦ F y i) x := rfl

/-- Entrywise evaluation of `ODE.jacobian`. -/
@[simp, grind =]
theorem jacobian_apply {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (i j : Fin n) :
    jacobian F x i j = MultiIndex.coordDeriv ℝ j (fun y ↦ F y i) x := rfl

/-- When `F` is differentiable at `x`, `jacobian F x i j = fderiv ℝ F x (Pi.single j 1) i`. -/
theorem jacobian_apply_eq_fderiv {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F x) (i j : Fin n) :
    jacobian F x i j = fderiv ℝ F x (Pi.single j 1) i := by
  let p : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  rw [jacobian_apply, MultiIndex.coordDeriv_apply]
  exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1))
    (p.hasFDerivAt.comp x hF.hasFDerivAt).fderiv

/-- Matrix-vector action of `ODE.jacobian F x` equals `fderiv ℝ F x v` when `F` is
differentiable. -/
theorem jacobian_mulVec {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F x) (v : Fin n → ℝ) :
    jacobian F x *ᵥ v = fderiv ℝ F x v := by
  ext i
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [Matrix.mulVec, dotProduct, jacobian_apply_eq_fderiv hF, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The coordinate Jacobian of the identity map is `1`. -/
theorem jacobian_id {n : ℕ} (x : Fin n → ℝ) : jacobian (fun y : Fin n → ℝ ↦ y) x = 1 := by
  ext i j; rw [jacobian_apply, coordDeriv_proj, Matrix.one_apply]

/-- Chain rule for `ODE.jacobian`: `jacobian (G ∘ F) x = jacobian G (F x) * jacobian F x`. -/
theorem jacobian_comp {n : ℕ} {G F : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hG : DifferentiableAt ℝ G (F x)) (hF : DifferentiableAt ℝ F x) :
    jacobian (G ∘ F) x = jacobian G (F x) * jacobian F x := by
  ext i j
  rw [jacobian_apply_eq_fderiv (hG.comp x hF), fderiv_comp x hG hF,
    ContinuousLinearMap.comp_apply, ← jacobian_mulVec hG, Matrix.mulVec, dotProduct,
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [jacobian_apply_eq_fderiv hF]

/-- Order-`m` local dynamics tensor of `F : (Fin n → ℝ) → (Fin n → ℝ)` at `xStar`. -/
def localDynamicsTensor {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (m : ℕ)
    (xStar : Fin n → ℝ) : Fin n → CubicTensor m n ℝ :=
  fun i idx ↦ iteratedFDeriv ℝ m (fun x ↦ F x i) xStar (fun k ↦ Pi.single (idx k) 1)

/-- Defining formula for `ODE.localDynamicsTensor`. -/
theorem localDynamicsTensor_def {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (m : ℕ)
    (xStar : Fin n → ℝ) :
    localDynamicsTensor F m xStar =
      fun i idx ↦ iteratedFDeriv ℝ m (fun x ↦ F x i) xStar (fun k ↦ Pi.single (idx k) 1) := rfl

/-- Entrywise evaluation of `ODE.localDynamicsTensor`. -/
@[simp, grind =]
theorem localDynamicsTensor_apply {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (m : ℕ)
    (xStar : Fin n → ℝ) (i : Fin n) (idx : Fin m → Fin n) :
    localDynamicsTensor F m xStar i idx =
      iteratedFDeriv ℝ m (fun x ↦ F x i) xStar (fun k ↦ Pi.single (idx k) 1) := rfl

/-- Zero-order evaluation: `localDynamicsTensor F 0 xStar i idx = F xStar i`. -/
theorem localDynamicsTensor_zero_apply {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (xStar : Fin n → ℝ) (i : Fin n) (idx : Fin 0 → Fin n) :
    localDynamicsTensor F 0 xStar i idx = F xStar i := by
  simp [iteratedFDeriv_zero_apply]

/-- First-order evaluation of `ODE.localDynamicsTensor` via `MultiIndex.coordDeriv`. -/
theorem localDynamicsTensor_one_apply {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (xStar : Fin n → ℝ) (i j : Fin n) :
    localDynamicsTensor F 1 xStar i ![j] =
      MultiIndex.coordDeriv ℝ j (fun x ↦ F x i) xStar := by
  simp [iteratedFDeriv_one_apply, MultiIndex.coordDeriv_apply]

/-- General multi-index first-order evaluation of `ODE.localDynamicsTensor`. -/
theorem localDynamicsTensor_one_eq_coordDeriv {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (xStar : Fin n → ℝ) (i : Fin n) (idx : Fin 1 → Fin n) :
    localDynamicsTensor F 1 xStar i idx =
      MultiIndex.coordDeriv ℝ (idx 0) (fun x ↦ F x i) xStar := by
  rw [show idx = ![idx 0] from funext fun k ↦ by fin_cases k; rfl]
  exact localDynamicsTensor_one_apply F xStar i (idx 0)

/-- Second-order evaluation of `ODE.localDynamicsTensor` when `F` is `C^2` at `xStar`. -/
theorem localDynamicsTensor_two_apply {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {xStar : Fin n → ℝ} (hF : ContDiffAt ℝ 2 F xStar) (i j k : Fin n) :
    localDynamicsTensor F 2 xStar i ![j, k] =
      MultiIndex.coordDeriv ℝ j (MultiIndex.coordDeriv ℝ k (fun x ↦ F x i)) xStar := by
  have hFi : ContDiffAt ℝ 2 (fun x ↦ F x i) xStar :=
    (ContinuousLinearMap.proj (R := ℝ) i : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp
      xStar hF
  rw [localDynamicsTensor_apply, ← iteratedFDeriv_two_basis_eq_coordDeriv hFi j k]
  congr 1; ext a; fin_cases a <;> rfl

/-- Every component of `ODE.localDynamicsTensor F m xStar` is symmetric when `F` is `C^m`. -/
theorem isSymmetric_localDynamicsTensor {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {m : ℕ} {xStar : Fin n → ℝ} (hF : ContDiffAt ℝ (m : ℕ∞ω) F xStar) (i : Fin n) :
    (localDynamicsTensor F m xStar i).IsSymmetric := by
  rw [CubicTensor.isSymmetric_iff]
  intro π idx
  have hFi : ContDiffAt ℝ (m : ℕ∞ω) (fun x ↦ F x i) xStar :=
    (ContinuousLinearMap.proj (R := ℝ) i : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp
      xStar hF
  simpa [localDynamicsTensor_apply, Function.comp_def] using
    iteratedFDeriv_comp_perm_at hFi π (fun k ↦ Pi.single (idx k) 1)

/-- First-order state transition matrix `Φ(t_f, t_0) = D_{x₀} flow(x₀, t_f - t_0)` of `flow`. -/
def stateTransitionMatrix {n : ℕ} (flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (t_f t_0 : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ MultiIndex.coordDeriv ℝ j (fun x ↦ flow x (t_f - t_0) i) x₀

/-- Defining formula for `ODE.stateTransitionMatrix`. -/
theorem stateTransitionMatrix_def {n : ℕ} (flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (t_f t_0 : ℝ) :
    stateTransitionMatrix flow x₀ t_f t_0 =
      Matrix.of fun i j ↦ MultiIndex.coordDeriv ℝ j (fun x ↦ flow x (t_f - t_0) i) x₀ := rfl

/-- Entrywise evaluation of `ODE.stateTransitionMatrix`. -/
@[simp, grind =]
theorem stateTransitionMatrix_apply {n : ℕ} (flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (t_f t_0 : ℝ) (i j : Fin n) :
    stateTransitionMatrix flow x₀ t_f t_0 i j =
      MultiIndex.coordDeriv ℝ j (fun x ↦ flow x (t_f - t_0) i) x₀ := rfl

/-- At `t_f = t₀`, the state transition matrix of a flow satisfying `flow x 0 = x` is `1`. -/
theorem stateTransitionMatrix_self {n : ℕ} {flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    (h0 : ∀ x, flow x 0 = x) (x₀ : Fin n → ℝ) (t₀ : ℝ) :
    stateTransitionMatrix flow x₀ t₀ t₀ = 1 := by
  ext i j
  have hfun : (fun x ↦ flow x (t₀ - t₀) i) = fun x ↦ x i := by ext x; simp [h0 x]
  rw [stateTransitionMatrix_apply, hfun, coordDeriv_proj, Matrix.one_apply]

/-- Matrix-vector action of `ODE.stateTransitionMatrix` equals
`fderiv ℝ (fun x ↦ flow x (t_f - t_0)) x₀ v`. -/
theorem stateTransitionMatrix_mulVec {n : ℕ} {flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} {t_f t_0 : ℝ}
    (hflow : DifferentiableAt ℝ (fun x ↦ flow x (t_f - t_0)) x₀) (v : Fin n → ℝ) :
    stateTransitionMatrix flow x₀ t_f t_0 *ᵥ v =
      fderiv ℝ (fun x ↦ flow x (t_f - t_0)) x₀ v :=
  jacobian_mulVec hflow v

/-- Order-`m` state transition tensor `Ψ_m(t_f, t_0)` of `flow` at initial state `x₀`. -/
def stateTransitionTensor {n : ℕ} (flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (m : ℕ)
    (x₀ : Fin n → ℝ) (t_f t_0 : ℝ) : Fin n → CubicTensor m n ℝ :=
  fun i idx ↦
    iteratedFDeriv ℝ m (fun x ↦ flow x (t_f - t_0) i) x₀ (fun k ↦ Pi.single (idx k) 1)

/-- Defining formula for `ODE.stateTransitionTensor`. -/
theorem stateTransitionTensor_def {n : ℕ} (flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (m : ℕ)
    (x₀ : Fin n → ℝ) (t_f t_0 : ℝ) :
    stateTransitionTensor flow m x₀ t_f t_0 =
      fun i idx ↦
        iteratedFDeriv ℝ m (fun x ↦ flow x (t_f - t_0) i) x₀ (fun k ↦ Pi.single (idx k) 1) :=
  rfl

/-- Entrywise evaluation of `ODE.stateTransitionTensor`. -/
@[simp, grind =]
theorem stateTransitionTensor_apply {n : ℕ} (flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (m : ℕ)
    (x₀ : Fin n → ℝ) (t_f t_0 : ℝ) (i : Fin n) (idx : Fin m → Fin n) :
    stateTransitionTensor flow m x₀ t_f t_0 i idx =
      iteratedFDeriv ℝ m (fun x ↦ flow x (t_f - t_0) i) x₀ (fun k ↦ Pi.single (idx k) 1) :=
  rfl

/-- Assembling `stateTransitionTensor flow 1 x₀ t_f t_0` into a matrix yields
`ODE.stateTransitionMatrix`. -/
theorem stateTransitionTensor_one_toMatrix {n : ℕ} (flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (t_f t_0 : ℝ) :
    Matrix.of (fun i j ↦ stateTransitionTensor flow 1 x₀ t_f t_0 i ![j]) =
      stateTransitionMatrix flow x₀ t_f t_0 := by
  ext i j; exact localDynamicsTensor_one_apply (fun x ↦ flow x (t_f - t_0)) x₀ i j

/-- Entrywise identification of `stateTransitionTensor flow 1` with `ODE.stateTransitionMatrix`. -/
theorem stateTransitionTensor_one_apply {n : ℕ} (flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (t_f t_0 : ℝ) (i j : Fin n) :
    stateTransitionTensor flow 1 x₀ t_f t_0 i ![j] =
      stateTransitionMatrix flow x₀ t_f t_0 i j :=
  localDynamicsTensor_one_apply (fun x ↦ flow x (t_f - t_0)) x₀ i j

/-- Second-order evaluation of `ODE.stateTransitionTensor` when `x ↦ flow x (t_f - t_0)` is
`C^2`. -/
theorem stateTransitionTensor_two_apply {n : ℕ} {flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} {t_f t_0 : ℝ}
    (hflow : ContDiffAt ℝ 2 (fun x ↦ flow x (t_f - t_0)) x₀) (i j k : Fin n) :
    stateTransitionTensor flow 2 x₀ t_f t_0 i ![j, k] =
      MultiIndex.coordDeriv ℝ j
        (MultiIndex.coordDeriv ℝ k (fun x ↦ flow x (t_f - t_0) i)) x₀ :=
  localDynamicsTensor_two_apply hflow i j k

/-- Symmetry of every component of `ODE.stateTransitionTensor flow m x₀ t_f t_0` when `C^m`. -/
theorem isSymmetric_stateTransitionTensor {n : ℕ} {flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {m : ℕ} {x₀ : Fin n → ℝ} {t_f t_0 : ℝ}
    (hflow : ContDiffAt ℝ (m : ℕ∞ω) (fun x ↦ flow x (t_f - t_0)) x₀) (i : Fin n) :
    (stateTransitionTensor flow m x₀ t_f t_0 i).IsSymmetric :=
  isSymmetric_localDynamicsTensor hflow i

/-- At `t_f = t₀`, every state transition tensor of order `m ≥ 2` vanishes when
`∀ x, flow x 0 = x`. -/
theorem stateTransitionTensor_self {n : ℕ} {flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    (h0 : ∀ x, flow x 0 = x) {m : ℕ} (hm : 2 ≤ m) (x₀ : Fin n → ℝ) (t₀ : ℝ) :
    stateTransitionTensor flow m x₀ t₀ t₀ = 0 := by
  ext i idx
  let p : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hfun : (fun x ↦ flow x (t₀ - t₀) i) = fun x ↦ p x := by ext x; simp [p, h0 x]
  rw [stateTransitionTensor_apply, hfun]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [iteratedFDeriv_succ_apply_right,
    show fderiv ℝ (fun x : Fin n → ℝ ↦ p x) = fun _ ↦ p from
      funext fun _ ↦ ContinuousLinearMap.fderiv p,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  simp

end LocalDynamicsAndTransition

/-! ### 2. First-Order and Second-Order Variational Equations & Local Flow Bridge -/

section VariationalEquations

private lemma fderiv_sndFDeriv_flow_time_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {flow : E → ℝ → E} {F : E → E} {x : E} {t : ℝ}
    (hflow : ContDiffAt ℝ 2 (fun p : E × ℝ ↦ flow p.1 p.2) (x, t))
    (hode : ∀ᶠ p : E × ℝ in 𝓝 (x, t), HasDerivAt (flow p.1) (F (flow p.1 p.2)) p.2)
    (hF : DifferentiableAt ℝ F (flow x t)) :
    (ContinuousLinearMap.compL ℝ E (E × ℝ) E).flip
        ((ContinuousLinearMap.id ℝ E).prod 0)
        (fderiv ℝ (fderiv ℝ (fun p : E × ℝ ↦ flow p.1 p.2)) (x, t) (0, 1)) =
      (fderiv ℝ F (flow x t)).comp (fderiv ℝ (fun y ↦ flow y t) x) := by
  let Φ : E × ℝ → E := fun p ↦ flow p.1 p.2
  let ι₁ : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod 0
  have hdiff_Φ : ∀ᶠ p : E × ℝ in 𝓝 (x, t), DifferentiableAt ℝ Φ p :=
    (hflow.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by simp)
  have hdiff_F : ∀ᶠ p : E × ℝ in 𝓝 (x, t), fderiv ℝ Φ p (0, 1) = F (flow p.1 p.2) := by
    filter_upwards [hdiff_Φ, hode] with p hp_diff hp_ode
    have hΦ : HasFDerivAt (fun q : E × ℝ ↦ flow q.1 q.2) (fderiv ℝ Φ p) p := hp_diff.hasFDerivAt
    have hcurve : HasDerivAt (fun s : ℝ ↦ (p.1, s)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hΦ.comp_hasDerivAt (f := fun s : ℝ ↦ (p.1, s)) p.2 hcurve).unique hp_ode
  ext v
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    zero_apply]
  rw [hflow.isSymmSndFDerivAt (by simp) (0, 1) (v, 0)]
  have hdΦ : DifferentiableAt ℝ (fderiv ℝ Φ) (x, t) :=
    (hflow.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  let ev : ((E × ℝ) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (0, 1)
  have hx_curve : HasFDerivAt (fun y : E ↦ (y, t)) ι₁ x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hev_deriv : HasFDerivAt (fun y : E ↦ ev (fderiv ℝ Φ (y, t)))
      (ev.comp ((fderiv ℝ (fderiv ℝ Φ) (x, t)).comp ι₁)) x :=
    ev.hasFDerivAt.comp x (hdΦ.hasFDerivAt.comp x hx_curve)
  have hev_x : (fun y : E ↦ fderiv ℝ Φ (y, t) (0, 1)) =ᶠ[𝓝 x] fun y : E ↦ F (flow y t) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hdiff_F
  have hflow_x : HasFDerivAt (fun y : E ↦ flow y t) ((fderiv ℝ Φ (x, t)).comp ι₁) x := by
    simpa [Φ, Function.comp_def] using
      (hflow.differentiableAt (by simp)).hasFDerivAt.comp x hx_curve
  have hcompF : HasFDerivAt (fun y : E ↦ F (flow y t))
      ((fderiv ℝ F (flow x t)).comp ((fderiv ℝ Φ (x, t)).comp ι₁)) x :=
    hF.hasFDerivAt.comp x hflow_x
  have h1 : fderiv ℝ (fderiv ℝ Φ) (x, t) (v, 0) (0, 1) =
      fderiv ℝ (fun y ↦ ev (fderiv ℝ Φ (y, t))) x v := by rw [hev_deriv.fderiv]; rfl
  rw [h1]; change fderiv ℝ (fun y ↦ fderiv ℝ Φ (y, t) (0, 1)) x v = _
  rw [hev_x.fderiv_eq, hcompF.fderiv, hflow_x.fderiv, ContinuousLinearMap.comp_apply]

/-- **Coordinate-free first-order variational equation** on a normed space `E`. -/
theorem hasDerivAt_fderiv_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {flow : E → ℝ → E} {F : E → E} {x₀ : E} {t : ℝ}
    (hflow : ContDiffAt ℝ 2 (fun p : E × ℝ ↦ flow p.1 p.2) (x₀, t))
    (hode : ∀ᶠ p : E × ℝ in 𝓝 (x₀, t), HasDerivAt (flow p.1) (F (flow p.1 p.2)) p.2)
    (hF : DifferentiableAt ℝ F (flow x₀ t)) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun x ↦ flow x s) x₀)
      ((fderiv ℝ F (flow x₀ t)).comp (fderiv ℝ (fun x ↦ flow x t) x₀)) t := by
  let Φ : E × ℝ → E := fun p ↦ flow p.1 p.2
  let ι₁ : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod 0
  let pre₁ : ((E × ℝ) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) E).flip ι₁
  have hdiff_Φ : ∀ᶠ p : E × ℝ in 𝓝 (x₀, t), DifferentiableAt ℝ Φ p :=
    (hflow.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by simp)
  have hev_s : (fun s ↦ fderiv ℝ (fun x ↦ flow x s) x₀) =ᶠ[𝓝 t]
      fun s ↦ pre₁ (fderiv ℝ Φ (x₀, s)) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hdiff_Φ] with s hs
    have hΦ : HasFDerivAt (fun q : E × ℝ ↦ flow q.1 q.2) (fderiv ℝ Φ (x₀, s)) (x₀, s) :=
      hs.hasFDerivAt
    have hcurve : HasFDerivAt (fun y : E ↦ (y, s)) ι₁ x₀ :=
      (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const s x₀)
    simpa [Φ, pre₁, Function.comp_def] using
      (hΦ.comp (f := fun y : E ↦ (y, s)) x₀ hcurve).fderiv
  have hdΦ : DifferentiableAt ℝ (fderiv ℝ Φ) (x₀, t) :=
    (hflow.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hderiv : HasDerivAt (fun s ↦ pre₁ (fderiv ℝ Φ (x₀, s)))
      (pre₁ (fderiv ℝ (fderiv ℝ Φ) (x₀, t) (0, 1))) t :=
    pre₁.hasFDerivAt.comp_hasDerivAt t
      (hdΦ.hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_const t x₀) (hasDerivAt_id t)))
  rw [fderiv_sndFDeriv_flow_time_eq hflow hode hF] at hderiv
  exact hderiv.congr_of_eventuallyEq hev_s

/-- **Componentwise first-order variational ODE**: each entry `(i, j)` of `stateTransitionMatrix`
satisfies `(d/dt_f) Φ_{i,j}(t_f, t_0) = ∑ l, (DF)_{i,l} Φ_{l,j}`. -/
theorem hasDerivAt_stateTransitionMatrix_apply {n : ℕ}
    {flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} {t_f t_0 : ℝ}
    (hflow : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ flow p.1 p.2) (x₀, t_f - t_0))
    (hode : ∀ᶠ p : (Fin n → ℝ) × ℝ in 𝓝 (x₀, t_f - t_0),
      HasDerivAt (flow p.1) (F (flow p.1 p.2)) p.2)
    (hF : DifferentiableAt ℝ F (flow x₀ (t_f - t_0))) (i j : Fin n) :
    HasDerivAt (fun s ↦ stateTransitionMatrix flow x₀ s t_0 i j)
      ((jacobian F (flow x₀ (t_f - t_0)) * stateTransitionMatrix flow x₀ t_f t_0) i j) t_f := by
  let τ : ℝ := t_f - t_0
  have hsub : HasDerivAt (fun s : ℝ ↦ s - t_0) 1 t_f := (hasDerivAt_id t_f).sub_const t_0
  have hfl : HasDerivAt (fun s ↦ fderiv ℝ (fun x ↦ flow x (s - t_0)) x₀)
      ((fderiv ℝ F (flow x₀ τ)).comp (fderiv ℝ (fun x ↦ flow x τ) x₀)) t_f := by
    simpa [Function.comp_def] using (hasDerivAt_fderiv_flow hflow hode hF).scomp t_f hsub
  let ev : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single j 1))
  have hcomp := ev.hasFDerivAt.comp_hasDerivAt t_f hfl
  have hcont_s : ContinuousAt (fun s : ℝ ↦ (x₀, s - t_0)) t_f :=
    continuousAt_const.prodMk (continuousAt_id.sub continuousAt_const)
  have hev : (fun s ↦ stateTransitionMatrix flow x₀ s t_0 i j) =ᶠ[𝓝 t_f]
      fun s ↦ fderiv ℝ (fun x ↦ flow x (s - t_0)) x₀ (Pi.single j 1) i := by
    filter_upwards [hcont_s.eventually (hflow.eventually (by simp))] with s hs
    have hcurve : HasFDerivAt (fun x : Fin n → ℝ ↦ (x, s - t_0))
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0) x₀ :=
      (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const (s - t_0) x₀)
    have hs' : HasFDerivAt (fun p : (Fin n → ℝ) × ℝ ↦ flow p.1 p.2) _ (x₀, s - t_0) :=
      (hs.differentiableAt (by simp)).hasFDerivAt
    have hd : DifferentiableAt ℝ (fun x ↦ flow x (s - t_0)) x₀ :=
      (hs'.comp (f := fun x : Fin n → ℝ ↦ (x, s - t_0)) x₀ hcurve).differentiableAt
    exact jacobian_apply_eq_fderiv hd i j
  have hcurve_τ : HasFDerivAt (fun x : Fin n → ℝ ↦ (x, τ))
      ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0) x₀ :=
    (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const τ x₀)
  have hflow' : HasFDerivAt (fun p : (Fin n → ℝ) × ℝ ↦ flow p.1 p.2) _ (x₀, τ) :=
    (hflow.differentiableAt (by simp)).hasFDerivAt
  have hdiff_τ : DifferentiableAt ℝ (fun x ↦ flow x τ) x₀ :=
    (hflow'.comp (f := fun x : Fin n → ℝ ↦ (x, τ)) x₀ hcurve_τ).differentiableAt
  have hrhs : ev ((fderiv ℝ F (flow x₀ τ)).comp (fderiv ℝ (fun x ↦ flow x τ) x₀)) =
      (jacobian F (flow x₀ τ) * stateTransitionMatrix flow x₀ t_f t_0) i j := by
    change fderiv ℝ F (flow x₀ τ) (fderiv ℝ (fun x ↦ flow x τ) x₀ (Pi.single j 1)) i = _
    rw [← jacobian_mulVec hF, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [stateTransitionMatrix_apply, ← jacobian_apply (fun x ↦ flow x τ) x₀ l j,
      jacobian_apply_eq_fderiv hdiff_τ]
  rw [hrhs] at hcomp; exact hcomp.congr_of_eventuallyEq hev

open scoped Matrix.Norms.Elementwise in
/-- **Matrix first-order variational ODE**:
`HasDerivAt (fun t_f ↦ stateTransitionMatrix flow x₀ t_f t_0)
  (jacobian F (flow x₀ (t_f - t_0)) * stateTransitionMatrix flow x₀ t_f t_0) t_f`. -/
theorem hasDerivAt_stateTransitionMatrix {n : ℕ}
    {flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} {t_f t_0 : ℝ}
    (hflow : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ flow p.1 p.2) (x₀, t_f - t_0))
    (hode : ∀ᶠ p : (Fin n → ℝ) × ℝ in 𝓝 (x₀, t_f - t_0),
      HasDerivAt (flow p.1) (F (flow p.1 p.2)) p.2)
    (hF : DifferentiableAt ℝ F (flow x₀ (t_f - t_0))) :
    HasDerivAt (fun t_f ↦ stateTransitionMatrix flow x₀ t_f t_0)
      (jacobian F (flow x₀ (t_f - t_0)) * stateTransitionMatrix flow x₀ t_f t_0) t_f := by
  have hsum : HasDerivAt
      (fun s ↦ ∑ i : Fin n, ∑ j : Fin n,
        stateTransitionMatrix flow x₀ s t_0 i j • Matrix.single i j (1 : ℝ))
      (∑ i : Fin n, ∑ j : Fin n,
        (jacobian F (flow x₀ (t_f - t_0)) * stateTransitionMatrix flow x₀ t_f t_0) i j •
          Matrix.single i j (1 : ℝ)) t_f :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_stateTransitionMatrix_apply hflow hode hF i j).smul_const
        (Matrix.single i j (1 : ℝ))
  have hdecomp : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      (∑ i : Fin n, ∑ j : Fin n, A i j • Matrix.single i j (1 : ℝ)) = A := by
    intro A
    simp_rw [Matrix.smul_single, smul_eq_mul, mul_one]
    exact (Matrix.matrix_eq_sum_single A).symm
  simpa only [hdecomp] using hsum

/-- **Coordinate-free second-order variational equation** on a normed space `E`. -/
theorem hasDerivAt_sndFDeriv_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {flow : E → ℝ → E} {F : E → E} {x₀ : E} {t : ℝ}
    (hflow : ContDiffAt ℝ 3 (fun p : E × ℝ ↦ flow p.1 p.2) (x₀, t))
    (hode : ∀ᶠ p : E × ℝ in 𝓝 (x₀, t), HasDerivAt (flow p.1) (F (flow p.1 p.2)) p.2)
    (hF : ContDiffAt ℝ 2 F (flow x₀ t)) :
    HasDerivAt (fun s ↦ fderiv ℝ (fderiv ℝ (fun x ↦ flow x s)) x₀)
      ((fderiv ℝ (fderiv ℝ F) (flow x₀ t)).bilinearComp
          (fderiv ℝ (fun x ↦ flow x t) x₀) (fderiv ℝ (fun x ↦ flow x t) x₀) +
        (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ F (flow x₀ t))).comp
          (fderiv ℝ (fderiv ℝ (fun x ↦ flow x t)) x₀)) t := by
  let Φ : E × ℝ → E := fun p ↦ flow p.1 p.2
  let ι₁ : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod 0
  let pre₁ : ((E × ℝ) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) E).flip ι₁
  let pre₂ : ((E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] E) →L[ℝ] (E →L[ℝ] (E × ℝ) →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) ((E × ℝ) →L[ℝ] E)).flip ι₁
  let bi₁ : ((E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E ((E × ℝ) →L[ℝ] E) (E →L[ℝ] E) pre₁).comp pre₂
  obtain ⟨u, hux, hu⟩ := hflow.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUu, hUopen, hUx⟩ := mem_nhds_iff.mp hux
  have hU3 : ∀ p ∈ U, ContDiffAt ℝ 3 Φ p := fun p hp ↦
    (hu p (hUu hp)).contDiffAt (Filter.mem_of_superset (hUopen.mem_nhds hp) hUu)
  have hsnd_eq : ∀ p ∈ U,
      fderiv ℝ (fderiv ℝ (fun y ↦ flow y p.2)) p.1 = bi₁ (fderiv ℝ (fderiv ℝ Φ) p) := fun p hp ↦ by
    have hev_y : (fun y : E ↦ fderiv ℝ (fun z ↦ flow z p.2) y) =ᶠ[𝓝 p.1]
        fun y : E ↦ pre₁ (fderiv ℝ Φ (y, p.2)) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually (hUopen.mem_nhds hp)]
        with y hy
      have hΦ : HasFDerivAt (fun q : E × ℝ ↦ flow q.1 q.2) (fderiv ℝ Φ (y, p.2)) (y, p.2) :=
        ((hU3 (y, p.2) hy).differentiableAt (by simp)).hasFDerivAt
      have hcurve : HasFDerivAt (fun z : E ↦ (z, p.2)) ι₁ y :=
        (hasFDerivAt_id y).prodMk (hasFDerivAt_const p.2 y)
      simpa [Φ, pre₁, Function.comp_def] using
        (hΦ.comp (f := fun z : E ↦ (z, p.2)) y hcurve).fderiv
    have hd2 : DifferentiableAt ℝ (fderiv ℝ Φ) p :=
      ((hU3 p hp).fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun y : E ↦ pre₁ (fderiv ℝ Φ (y, p.2)))
        (bi₁ (fderiv ℝ (fderiv ℝ Φ) p)) p.1 := by
      simpa [bi₁, pre₂, Φ, Function.comp_def] using pre₁.hasFDerivAt.comp p.1
        (hd2.hasFDerivAt.comp p.1 ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)))
    rw [hev_y.fderiv_eq, hcomp.fderiv]
  have hev_s : (fun s ↦ fderiv ℝ (fderiv ℝ (fun x ↦ flow x s)) x₀) =ᶠ[𝓝 t]
      fun s ↦ bi₁ (fderiv ℝ (fderiv ℝ Φ) (x₀, s)) :=
    ((continuousAt_const.prodMk continuousAt_id).eventually (hUopen.mem_nhds hUx)).mono
      fun s hs ↦ hsnd_eq (x₀, s) hs
  have hd3 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ Φ)) (x₀, t) :=
    ((hflow.fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).fderiv_right
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hderiv : HasDerivAt (fun s ↦ bi₁ (fderiv ℝ (fderiv ℝ Φ) (x₀, s)))
      (bi₁ (fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) (x₀, t) (0, 1))) t :=
    bi₁.hasFDerivAt.comp_hasDerivAt t
      (hd3.hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_const t x₀) (hasDerivAt_id t)))
  refine (hderiv.congr_of_eventuallyEq hev_s).congr_deriv ?_
  ext v w
  change fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) (x₀, t) (0, 1) (v, 0) (w, 0) = _
  let G : E × ℝ → E := fun p ↦ fderiv ℝ Φ p (w, 0)
  let evw : ((E × ℝ) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (w, 0)
  have hG : ContDiffAt ℝ 2 G (x₀, t) :=
    evw.contDiff.contDiffAt.comp (x₀, t) (hflow.fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3))
  have hG_near : ∀ p ∈ U, fderiv ℝ G p = evw.comp (fderiv ℝ (fderiv ℝ Φ) p) := fun p hp ↦
    (evw.hasFDerivAt.comp p
      (((hU3 p hp).fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).differentiableAt
        (by simp)).hasFDerivAt).fderiv
  have hG_lhs : fderiv ℝ (fderiv ℝ G) (x₀, t) (0, 1) (v, 0) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) (x₀, t) (0, 1) (v, 0) (w, 0) := by
    let post_evw := ContinuousLinearMap.compL ℝ (E × ℝ) ((E × ℝ) →L[ℝ] E) E evw
    have hcomp : HasFDerivAt (fun p ↦ post_evw (fderiv ℝ (fderiv ℝ Φ) p))
        (post_evw.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) (x₀, t))) (x₀, t) :=
      post_evw.hasFDerivAt.comp (x₀, t) hd3.hasFDerivAt
    rw [(Filter.eventuallyEq_of_mem (hUopen.mem_nhds hUx) hG_near).fderiv_eq]
    simpa [post_evw, evw] using
      congrArg (fun L : (E × ℝ) →L[ℝ] ((E × ℝ) →L[ℝ] E) ↦ L (0, 1) (v, 0)) hcomp.fderiv
  rw [← hG_lhs, hG.isSymmSndFDerivAt (by simp) (0, 1) (v, 0)]
  have hdG : DifferentiableAt ℝ (fderiv ℝ G) (x₀, t) :=
    (hG.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  let ev01 : ((E × ℝ) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (0, 1)
  have hG_rhs : fderiv ℝ (fderiv ℝ G) (x₀, t) (v, 0) (0, 1) =
      fderiv ℝ (fun x : E ↦ ev01 (fderiv ℝ G (x, t))) x₀ v := by
    have hcomp : HasFDerivAt (fun x : E ↦ ev01 (fderiv ℝ G (x, t)))
        (ev01.comp ((fderiv ℝ (fderiv ℝ G) (x₀, t)).comp ι₁)) x₀ :=
      ev01.hasFDerivAt.comp x₀
        (hdG.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const t x₀)))
    rw [hcomp.fderiv]; rfl
  have hev_Gx : (fun x : E ↦ ev01 (fderiv ℝ G (x, t))) =ᶠ[𝓝 x₀]
      fun x : E ↦ fderiv ℝ F (flow x t) (fderiv ℝ (fun y ↦ flow y t) x w) := by
    have hcont : ContinuousAt (fun x : E ↦ (x, t)) x₀ :=
      continuousAt_id.prodMk continuousAt_const
    have hF_nhds : ∀ᶠ y in 𝓝 (flow x₀ t), DifferentiableAt ℝ F y :=
      (hF.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
    have hcont_flow : ContinuousAt (fun x : E ↦ flow x t) x₀ :=
      hflow.continuousAt.comp (f := fun x : E ↦ (x, t)) hcont
    filter_upwards [hcont.eventually (hUopen.mem_nhds hUx),
      hcont.eventually (eventually_eventually_nhds.mpr hode),
      hcont_flow.eventually hF_nhds] with x hxU hxode hxF
    have htime := congrArg (fun L : E →L[ℝ] E ↦ L w)
      (fderiv_sndFDeriv_flow_time_eq ((hU3 (x, t) hxU).of_le (by norm_num)) hxode hxF)
    simp only [ev01, ContinuousLinearMap.apply_apply, hG_near (x, t) hxU]
    simpa [evw, ι₁] using htime
  have hflow_x0 : ContDiffAt ℝ 2 (fun y : E ↦ flow y t) x₀ :=
    (hflow.of_le (by norm_num)).comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
  have hA : HasFDerivAt (fun x : E ↦ fderiv ℝ F (flow x t))
      ((fderiv ℝ (fderiv ℝ F) (flow x₀ t)).comp (fderiv ℝ (fun y ↦ flow y t) x₀)) x₀ :=
    ((hF.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
      one_ne_zero).hasFDerivAt.comp x₀ (hflow_x0.differentiableAt (by simp)).hasFDerivAt
  have hu_x : HasFDerivAt (fun x : E ↦ fderiv ℝ (fun y ↦ flow y t) x w)
      ((ContinuousLinearMap.apply ℝ E w).comp (fderiv ℝ (fderiv ℝ (fun y ↦ flow y t)) x₀)) x₀ :=
    (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp x₀
      ((hflow_x0.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
        one_ne_zero).hasFDerivAt
  rw [hG_rhs, hev_Gx.fderiv_eq, (hA.clm_apply hu_x).fderiv]; simp [add_comm]

/-- Applied form of `ODE.hasDerivAt_sndFDeriv_flow` evaluated on vectors `v, w : E`. -/
theorem hasDerivAt_sndFDeriv_flow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {flow : E → ℝ → E} {F : E → E} {x₀ : E} {t : ℝ}
    (hflow : ContDiffAt ℝ 3 (fun p : E × ℝ ↦ flow p.1 p.2) (x₀, t))
    (hode : ∀ᶠ p : E × ℝ in 𝓝 (x₀, t), HasDerivAt (flow p.1) (F (flow p.1 p.2)) p.2)
    (hF : ContDiffAt ℝ 2 F (flow x₀ t)) (v w : E) :
    HasDerivAt (fun s ↦ fderiv ℝ (fderiv ℝ (fun x ↦ flow x s)) x₀ v w)
      (fderiv ℝ (fderiv ℝ F) (flow x₀ t)
          (fderiv ℝ (fun x ↦ flow x t) x₀ v) (fderiv ℝ (fun x ↦ flow x t) x₀ w) +
        fderiv ℝ F (flow x₀ t) (fderiv ℝ (fderiv ℝ (fun x ↦ flow x t)) x₀ v w)) t := by
  let ev : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] E :=
    (ContinuousLinearMap.apply ℝ E w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) v)
  exact (ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sndFDeriv_flow hflow hode hF) :
    HasDerivAt (fun s ↦ fderiv ℝ (fderiv ℝ (fun x ↦ flow x s)) x₀ v w) _ t)

private lemma sndFDeriv_proj_apply {n : ℕ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hg : ContDiffAt ℝ 2 g x) (i : Fin n) (u v : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ g) x u v i =
      ∑ l : Fin n, ∑ q : Fin n,
        localDynamicsTensor g 2 x i ![l, q] * u l * v q := by
  let p : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hcomp : p (fderiv ℝ (fderiv ℝ g) x u v) =
      iteratedFDeriv ℝ 2 (fun y ↦ g y i) x ![u, v] := by
    rw [iteratedFDeriv_two_apply]
    obtain ⟨U, hUx, hU⟩ := hg.contDiffOn le_rfl (by simp)
    obtain ⟨V, hVU, hVopen, hVx⟩ := mem_nhds_iff.mp hUx
    have hev : fderiv ℝ (fun y ↦ g y i) =ᶠ[𝓝 x] fun y ↦ p.comp (fderiv ℝ g y) :=
      Filter.eventuallyEq_of_mem (hVopen.mem_nhds hVx) fun y hy ↦
        (p.hasFDerivAt.comp y
          (((hU y (hVU hy)).contDiffAt
            (Filter.mem_of_superset (hVopen.mem_nhds hy) hVU)).differentiableAt
            (by simp)).hasFDerivAt).fderiv
    have hdg : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hg.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
    let post_p := ContinuousLinearMap.compL ℝ (Fin n → ℝ) (Fin n → ℝ) ℝ p
    have hfd : HasFDerivAt (fun y ↦ post_p (fderiv ℝ g y))
        (post_p.comp (fderiv ℝ (fderiv ℝ g) x)) x :=
      post_p.hasFDerivAt.comp x hdg.hasFDerivAt
    rw [hev.fderiv_eq]
    have hpost : fderiv ℝ (fun y ↦ post_p (fderiv ℝ g y)) x u v =
        p (fderiv ℝ (fderiv ℝ g) x u v) := by rw [hfd.fderiv]; rfl
    exact hpost.symm
  change p (fderiv ℝ (fderiv ℝ g) x u v) = _; rw [hcomp]
  let B := iteratedFDeriv ℝ 2 (fun y ↦ g y i) x
  have huv : ![u, v] = fun a : Fin 2 ↦
      ∑ k : Fin n, (![u, v] a k) • Pi.single k (1 : ℝ) := by
    ext a b; fin_cases a <;> simp [Finset.sum_apply, Pi.single_apply]
  change B ![u, v] = _
  rw [huv, B.map_sum_finset, Fintype.piFinset_univ,
    ← Equiv.sum_comp (_root_.finTwoArrowEquiv (Fin n)).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [B.map_smul_univ, smul_eq_mul, Fin.prod_univ_two]
  have hidx : (fun a : Fin 2 ↦
      Pi.single ((_root_.finTwoArrowEquiv (Fin n)).symm (l, q) a) (1 : ℝ)) =
      ![Pi.single l 1, Pi.single q 1] := by ext a; fin_cases a <;> rfl
  have hidx2 : (fun k : Fin 2 ↦ Pi.single (![l, q] k) (1 : ℝ)) =
      ![Pi.single l 1, Pi.single q 1] := by ext a; fin_cases a <;> rfl
  rw [localDynamicsTensor_apply, hidx, hidx2]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Componentwise second-order variational ODE**. -/
theorem hasDerivAt_stateTransitionTensor2_apply {n : ℕ}
    {flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} {t_f t_0 : ℝ}
    (hflow : ContDiffAt ℝ 3 (fun p : (Fin n → ℝ) × ℝ ↦ flow p.1 p.2) (x₀, t_f - t_0))
    (hode : ∀ᶠ p : (Fin n → ℝ) × ℝ in 𝓝 (x₀, t_f - t_0),
      HasDerivAt (flow p.1) (F (flow p.1 p.2)) p.2)
    (hF : ContDiffAt ℝ 2 F (flow x₀ (t_f - t_0))) (i j k : Fin n) :
    HasDerivAt (fun t_f ↦ stateTransitionTensor flow 2 x₀ t_f t_0 i ![j, k])
      ((∑ l, ∑ q, localDynamicsTensor F 2 (flow x₀ (t_f - t_0)) i ![l, q] *
          stateTransitionMatrix flow x₀ t_f t_0 l j *
          stateTransitionMatrix flow x₀ t_f t_0 q k) +
        ∑ l, localDynamicsTensor F 1 (flow x₀ (t_f - t_0)) i ![l] *
          stateTransitionTensor flow 2 x₀ t_f t_0 l ![j, k]) t_f := by
  let τ : ℝ := t_f - t_0
  let ej : Fin n → ℝ := Pi.single j 1
  let ek : Fin n → ℝ := Pi.single k 1
  have hsub : HasDerivAt (fun s : ℝ ↦ s - t_0) 1 t_f := (hasDerivAt_id t_f).sub_const t_0
  have hfl : HasDerivAt (fun s ↦ fderiv ℝ (fderiv ℝ (fun x ↦ flow x (s - t_0))) x₀ ej ek)
      (fderiv ℝ (fderiv ℝ F) (flow x₀ τ)
          (fderiv ℝ (fun x ↦ flow x τ) x₀ ej) (fderiv ℝ (fun x ↦ flow x τ) x₀ ek) +
        fderiv ℝ F (flow x₀ τ) (fderiv ℝ (fderiv ℝ (fun x ↦ flow x τ)) x₀ ej ek)) t_f := by
    simpa [Function.comp_def] using
      (hasDerivAt_sndFDeriv_flow_apply hflow hode hF ej ek).scomp t_f hsub
  let pi : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hcomp := pi.hasFDerivAt.comp_hasDerivAt t_f hfl
  have hcont_s : ContinuousAt (fun s : ℝ ↦ (x₀, s - t_0)) t_f :=
    continuousAt_const.prodMk (continuousAt_id.sub continuousAt_const)
  have hsnd_at : ∀ {s : ℝ}, ContDiffAt ℝ 2 (fun x ↦ flow x (s - t_0)) x₀ → ∀ a : Fin n,
      stateTransitionTensor flow 2 x₀ s t_0 a ![j, k] =
        fderiv ℝ (fderiv ℝ (fun x ↦ flow x (s - t_0))) x₀ ej ek a := fun hxs a ↦ by
    have hidx : (fun b : Fin 2 ↦ Pi.single (![j, k] b) (1 : ℝ)) = ![ej, ek] := by
      ext b; fin_cases b <;> rfl
    rw [stateTransitionTensor_apply, hidx, iteratedFDeriv_proj_comp hxs a ![ej, ek],
      iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hev : (fun s ↦ stateTransitionTensor flow 2 x₀ s t_0 i ![j, k]) =ᶠ[𝓝 t_f]
      fun s ↦ fderiv ℝ (fderiv ℝ (fun x ↦ flow x (s - t_0))) x₀ ej ek i :=
    (hcont_s.eventually (hflow.eventually (by simp))).mono fun s hs ↦
      hsnd_at ((hs.of_le (by norm_num)).comp x₀ (contDiffAt_id.prodMk contDiffAt_const)) i
  have hxτ : ContDiffAt ℝ 2 (fun x ↦ flow x τ) x₀ :=
    (hflow.of_le (by norm_num)).comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
  have hdiff_τ : DifferentiableAt ℝ (fun x ↦ flow x τ) x₀ := hxτ.differentiableAt (by simp)
  have hdiff_F : DifferentiableAt ℝ F (flow x₀ τ) := hF.differentiableAt (by simp)
  have hterm1 : fderiv ℝ (fderiv ℝ F) (flow x₀ τ)
      (fderiv ℝ (fun x ↦ flow x τ) x₀ ej) (fderiv ℝ (fun x ↦ flow x τ) x₀ ek) i =
      ∑ l, ∑ q, localDynamicsTensor F 2 (flow x₀ τ) i ![l, q] *
        stateTransitionMatrix flow x₀ t_f t_0 l j *
        stateTransitionMatrix flow x₀ t_f t_0 q k := by
    rw [sndFDeriv_proj_apply hF i]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [stateTransitionMatrix_apply]
    rw [← jacobian_apply (fun x ↦ flow x τ) x₀ l j,
      ← jacobian_apply (fun x ↦ flow x τ) x₀ q k,
      jacobian_apply_eq_fderiv hdiff_τ, jacobian_apply_eq_fderiv hdiff_τ]
  have hterm2 : fderiv ℝ F (flow x₀ τ) (fderiv ℝ (fderiv ℝ (fun x ↦ flow x τ)) x₀ ej ek) i =
      ∑ l, localDynamicsTensor F 1 (flow x₀ τ) i ![l] *
        stateTransitionTensor flow 2 x₀ t_f t_0 l ![j, k] := by
    rw [← jacobian_mulVec hdiff_F, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [localDynamicsTensor_one_apply, jacobian_apply, hsnd_at hxτ l]
  have hrhs : pi (fderiv ℝ (fderiv ℝ F) (flow x₀ τ)
        (fderiv ℝ (fun x ↦ flow x τ) x₀ ej) (fderiv ℝ (fun x ↦ flow x τ) x₀ ek) +
      fderiv ℝ F (flow x₀ τ) (fderiv ℝ (fderiv ℝ (fun x ↦ flow x τ)) x₀ ej ek)) =
      (∑ l, ∑ q, localDynamicsTensor F 2 (flow x₀ τ) i ![l, q] *
          stateTransitionMatrix flow x₀ t_f t_0 l j *
          stateTransitionMatrix flow x₀ t_f t_0 q k) +
        ∑ l, localDynamicsTensor F 1 (flow x₀ τ) i ![l] *
          stateTransitionTensor flow 2 x₀ t_f t_0 l ![j, k] := by
    change (fderiv ℝ (fderiv ℝ F) (flow x₀ τ)
        (fderiv ℝ (fun x ↦ flow x τ) x₀ ej) (fderiv ℝ (fun x ↦ flow x τ) x₀ ek) +
      fderiv ℝ F (flow x₀ τ) (fderiv ℝ (fderiv ℝ (fun x ↦ flow x τ)) x₀ ej ek)) i = _
    rw [Pi.add_apply, hterm1, hterm2]
  rw [hrhs] at hcomp; exact hcomp.congr_of_eventuallyEq hev

private lemma eventually_localFlow_contDiffAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {flow : E → ℝ → E} {F : E → E} {x₀ : E} {k : ℕ}
    (hflow : ContDiffAt ℝ (k : ℕ∞ω) (fun p : E × ℝ ↦ flow p.1 p.2) (x₀, 0))
    (h0 : flow x₀ 0 = x₀)
    (hode : ∀ᶠ p : E × ℝ in 𝓝 (x₀, 0), HasDerivAt (flow p.1) (F (flow p.1 p.2)) p.2)
    (hF : ContDiffAt ℝ (k : ℕ∞ω) F x₀) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      ContDiffAt ℝ (k : ℕ∞ω) (fun p : E × ℝ ↦ flow p.1 p.2) (x₀, t) ∧
      (∀ᶠ p : E × ℝ in 𝓝 (x₀, t), HasDerivAt (flow p.1) (F (flow p.1 p.2)) p.2) ∧
      ContDiffAt ℝ (k : ℕ∞ω) F (flow x₀ t) := by
  have hk_top : ((k : ℕ) : ℕ∞ω) ≠ ∞ :=
    fun h ↦ ENat.natCast_ne_top k (WithTop.coe_injective h)
  have hcont_t : ContinuousAt (fun t : ℝ ↦ (x₀, t)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hcont_flow : ContinuousAt (fun t : ℝ ↦ flow x₀ t) 0 :=
    hflow.continuousAt.comp (f := fun t : ℝ ↦ (x₀, t)) hcont_t
  have hF_nhds : ∀ᶠ y in 𝓝 (flow x₀ 0), ContDiffAt ℝ (k : ℕ∞ω) F y := by
    simpa [h0] using hF.eventually hk_top
  filter_upwards [hcont_t.eventually (hflow.eventually hk_top),
    hcont_t.eventually (eventually_eventually_nhds.mpr hode),
    hcont_flow.eventually hF_nhds] with t ht1 ht2 ht3
  exact ⟨ht1, ht2, ht3⟩

/-- **Local flow first-order variational bridge** via `TauCeti.ODE.exists_contDiffAt_localFlow`. -/
theorem exists_localFlow_hasDerivAt_fderiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) {x₀ : E} {m : ℕ} (hm : 1 ≤ m)
    (hF : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) F x₀) :
    ∃ flow : E → ℝ → E,
      ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) (fun p : E × ℝ ↦ flow p.1 p.2) (x₀, 0) ∧
      (∀ x, flow x 0 = x) ∧
      (∀ x t u, flow x (t + u) = flow (flow x t) u) ∧
      (∀ᶠ p : E × ℝ in 𝓝 (x₀, 0), HasDerivAt (flow p.1) (F (flow p.1 p.2)) p.2) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        HasDerivAt (fun s ↦ fderiv ℝ (fun x ↦ flow x s) x₀)
          ((fderiv ℝ F (flow x₀ t)).comp (fderiv ℝ (fun x ↦ flow x t) x₀)) t := by
  have hm_top : ((m + 1 : ℕ) : ℕ∞ω) ≠ ∞ :=
    fun h ↦ ENat.natCast_ne_top (m + 1) (WithTop.coe_injective h)
  obtain ⟨s, hs, hFs⟩ := hF.contDiffOn le_rfl (fun h ↦ absurd h hm_top)
  have hFs' : ContDiffOn ℝ ((m : ℕ∞) + 1) F s := by exact_mod_cast hFs
  obtain ⟨flow, hflow, h0, hadd, hode⟩ := exists_contDiffAt_localFlow F hFs' hs
  have hflow' : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) (fun p : E × ℝ ↦ flow p.1 p.2) (x₀, 0) := by
    exact_mod_cast hflow
  refine ⟨flow, hflow', h0, hadd, hode, ?_⟩
  exact (eventually_localFlow_contDiffAt (k := 2)
    (hflow'.of_le (by norm_cast; omega)) (h0 x₀) hode (hF.of_le (by norm_cast; omega))).mono
    fun t ⟨ht1, ht2, ht3⟩ ↦ hasDerivAt_fderiv_flow ht1 ht2 (ht3.differentiableAt (by simp))

/-- **Local flow second-order variational bridge** via `TauCeti.ODE.exists_contDiffAt_localFlow`. -/
theorem exists_localFlow_hasDerivAt_sndFDeriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) {x₀ : E} {m : ℕ} (hm : 2 ≤ m)
    (hF : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) F x₀) :
    ∃ flow : E → ℝ → E,
      ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) (fun p : E × ℝ ↦ flow p.1 p.2) (x₀, 0) ∧
      (∀ x, flow x 0 = x) ∧
      (∀ x t u, flow x (t + u) = flow (flow x t) u) ∧
      (∀ᶠ p : E × ℝ in 𝓝 (x₀, 0), HasDerivAt (flow p.1) (F (flow p.1 p.2)) p.2) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        HasDerivAt (fun s ↦ fderiv ℝ (fun x ↦ flow x s) x₀)
          ((fderiv ℝ F (flow x₀ t)).comp (fderiv ℝ (fun x ↦ flow x t) x₀)) t) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        HasDerivAt (fun s ↦ fderiv ℝ (fderiv ℝ (fun x ↦ flow x s)) x₀)
          ((fderiv ℝ (fderiv ℝ F) (flow x₀ t)).bilinearComp
              (fderiv ℝ (fun x ↦ flow x t) x₀) (fderiv ℝ (fun x ↦ flow x t) x₀) +
            (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ F (flow x₀ t))).comp
              (fderiv ℝ (fderiv ℝ (fun x ↦ flow x t)) x₀)) t := by
  obtain ⟨flow, hflow', h0, hadd, hode, hvar1⟩ :=
    exists_localFlow_hasDerivAt_fderiv F (by omega : 1 ≤ m) hF
  refine ⟨flow, hflow', h0, hadd, hode, hvar1, ?_⟩
  exact (eventually_localFlow_contDiffAt (k := 3)
    (hflow'.of_le (by norm_cast; omega)) (h0 x₀) hode (hF.of_le (by norm_cast; omega))).mono
    fun t ⟨ht1, ht2, ht3⟩ ↦ hasDerivAt_sndFDeriv_flow ht1 ht2 (ht3.of_le (by norm_num))

open scoped Matrix.Norms.Elementwise in
/-- **Coordinate local flow bridge for state transition matrices and tensors**. -/
theorem exists_localFlow_variational_fin {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ)) {x₀ : Fin n → ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hF : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) F x₀) :
    ∃ flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ),
      ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) (fun p : (Fin n → ℝ) × ℝ ↦ flow p.1 p.2) (x₀, 0) ∧
      (∀ x, flow x 0 = x) ∧
      stateTransitionMatrix flow x₀ 0 0 = 1 ∧
      stateTransitionTensor flow 2 x₀ 0 0 = 0 ∧
      (∀ᶠ t_f in 𝓝 (0 : ℝ),
        HasDerivAt (fun s ↦ stateTransitionMatrix flow x₀ s 0)
          (jacobian F (flow x₀ (t_f - 0)) * stateTransitionMatrix flow x₀ t_f 0) t_f) ∧
      ∀ᶠ t_f in 𝓝 (0 : ℝ), ∀ i j k : Fin n,
        HasDerivAt (fun s ↦ stateTransitionTensor flow 2 x₀ s 0 i ![j, k])
          ((∑ l, ∑ q, localDynamicsTensor F 2 (flow x₀ (t_f - 0)) i ![l, q] *
              stateTransitionMatrix flow x₀ t_f 0 l j *
              stateTransitionMatrix flow x₀ t_f 0 q k) +
            ∑ l, localDynamicsTensor F 1 (flow x₀ (t_f - 0)) i ![l] *
              stateTransitionTensor flow 2 x₀ t_f 0 l ![j, k]) t_f := by
  obtain ⟨flow, hflow', h0, _, hode, _⟩ := exists_localFlow_hasDerivAt_sndFDeriv F hm hF
  have hev := eventually_localFlow_contDiffAt (k := 3)
    (hflow'.of_le (by norm_cast; omega)) (h0 x₀) hode (hF.of_le (by norm_cast; omega))
  refine ⟨flow, hflow', h0, stateTransitionMatrix_self h0 x₀ 0,
    stateTransitionTensor_self h0 (le_refl 2) x₀ 0, ?_, ?_⟩
  · filter_upwards [hev] with t_f ⟨ht1, ht2, ht3⟩
    exact hasDerivAt_stateTransitionMatrix (by simpa using ht1.of_le (by norm_num))
      (by simpa using ht2) (by simpa using ht3.differentiableAt (by simp))
  · filter_upwards [hev] with t_f ⟨ht1, ht2, ht3⟩ i j k
    exact hasDerivAt_stateTransitionTensor2_apply (by simpa using ht1)
      (by simpa using ht2) (by simpa using ht3.of_le (by norm_num)) i j k

end VariationalEquations

end ODE
