/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.SplitSDC

import Mathlib.Tactic.FinCases

/-!
# Multilevel PFASST V-Cycle and Lagrange Stage-Space Transfers

This module formalizes stage-space and global $P$-step Lagrange polynomial transfer operators
across collocation grids, inter-step shift coupling and preconditioned fixed-point formulations,
the recursive multilevel parallel full approximation scheme in space and time (PFASST) V-cycle for
arbitrary level counts `L = levels + 1`, exact fixed-point consistency for fine collocation
solutions, and concrete two-level Radau IIA transfer and degree-sharpness examples.

## Main definitions

* `SpectralDeferredCorrection.lagrangeTransfer`: linear stage-space Lagrange transfer preserving
  the step initial value (`index 0`) and interpolating the `m₁ + 1` stage values onto `cDst`.
* `SpectralDeferredCorrection.globalTransfer`: global $P$-step lifting of `lagrangeTransfer`.
* `SpectralDeferredCorrection.stepShiftOp`, `SpectralDeferredCorrection.stepShiftLinearMap`:
  inter-step shift coupling operator `(E ⊗ H)` and its `ℝ`-linear map bundling.
* `SpectralDeferredCorrection.globalInitRHS`: global initial-value right-hand side `b`.
* `SpectralDeferredCorrection.globalOp`, `SpectralDeferredCorrection.globalPrecondSeq`,
  `SpectralDeferredCorrection.globalPrecondPar`: global collocation operator and sequential /
  parallel preconditioners.
* `SpectralDeferredCorrection.pfasstCoarseSweep`, `SpectralDeferredCorrection.pfasstVCycle`:
  recursive multilevel FAS coarse sweep and multilevel PFASST V-cycle on `L = levels + 1` levels.

## Main results

* `SpectralDeferredCorrection.lagrangeTransfer_const`,
  `SpectralDeferredCorrection.lagrangeTransfer_self`,
  `SpectralDeferredCorrection.lagrangeTransfer_last_eq_of_end`,
  `SpectralDeferredCorrection.lagrangeTransfer_comp_eq_of_le`,
  `SpectralDeferredCorrection.lagrangeTransfer_comp_eq_id`,
  `SpectralDeferredCorrection.lagrangeTransfer_eval_poly`,
  `SpectralDeferredCorrection.norm_lagrangeTransfer_succ_le`: constant, identity, endpoint,
  polynomial, round-trip exactness (`m₂ ≤ m₁`), and Lebesgue-sum stability bounds for stage-space
  Lagrange transfers.
* `SpectralDeferredCorrection.globalTransfer_globalInitRHS`,
  `SpectralDeferredCorrection.globalOp_eq_globalInitRHS_iff`,
  `SpectralDeferredCorrection.globalPicard_fixedPoint`,
  `SpectralDeferredCorrection.globalPicard_fixedPoint_iff`,
  `SpectralDeferredCorrection.globalPicard_fixedPoint_iff_of_inv`: initial-RHS preservation and
  preconditioned defect-correction fixed-point equivalence.
* `SpectralDeferredCorrection.pfasstCoarseSweep_fixedPoint_of_tau_eq`,
  `SpectralDeferredCorrection.pfasstVCycle_fixedPoint_of_sol`,
  `SpectralDeferredCorrection.pfasstVCycle_eq_self_iff_of_levels_zero`: exact FAS fixed-point
  consistency for multilevel PFASST V-cycles and single-level equivalence.
* `SpectralDeferredCorrection.lagrangeTransfer_radau1_radau2_comp_eq_id`,
  `SpectralDeferredCorrection.lagrangeTransfer_radau2_radau1_comp_ne`: two-level Radau IIA
  round-trip exactness and negative degree sharpness when `mCoarse > mFine`.

## References

* M. Emmett and M. Minion, *Toward an efficient parallel in time method for partial differential
  equations*, Commun. Appl. Math. Comput. Sci. **7** (2012), no. 1, 105–132,
  `doi:10.2140/camcos.2012.7.105`.
* A. Dutt, L. Greengard, and V. Rokhlin, *Spectral Deferred Correction Methods for Ordinary
  Differential Equations*, BIT Numer. Math. **40** (2000), no. 2, 241–266,
  `doi:10.1023/a:1022338906936`.
* M. J. Gander, *50 Years of Time Parallel Time Integration*, in *Multiple Shooting and Time Domain
  Decomposition Methods*, Springer, 2015, `doi:10.1007/978-3-319-23321-5_3`.
* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd rev. ed., Springer Series in Computational Mathematics
  **14**, Springer-Verlag, Berlin, 1996, ISBN 978-3-540-60452-5, `doi:10.1007/978-3-642-05221-7`.
* U. M. Ascher and L. R. Petzold, *Computer Methods for Ordinary Differential Equations and
  Differential-Algebraic Equations*, SIAM, 1998, `doi:10.1137/1.9781611971392`.

## Tags

PFASST, parallel-in-time, spectral deferred correction, Lagrange interpolation,
full approximation scheme
-/

public section

open scoped Polynomial

namespace SpectralDeferredCorrection

/-! ### Stage-space Lagrange transfer operators -/

section StageTransfer

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Stage-space Lagrange transfer from `m₁ + 1` source collocation nodes `cSrc` to `m₂ + 1`
target collocation nodes `cDst`, keeping the step initial value at index `0` unchanged and
evaluating `Lagrange.nodalReconstruct` on the `m₁ + 1` stage values at each target node
`cDst i`. -/
@[expose]
noncomputable def lagrangeTransfer {m₁ m₂ : ℕ} (cSrc : Fin (m₁ + 1) → ℝ)
    (cDst : Fin (m₂ + 1) → ℝ) : (Fin (m₁ + 2) → E) →ₗ[ℝ] (Fin (m₂ + 2) → E) where
  toFun y := Fin.cons (y 0) (fun i ↦ Lagrange.nodalReconstruct cSrc (fun j ↦ y j.succ) (cDst i))
  map_add' y z := by
    ext k
    refine Fin.cases ?_ ?_ k
    · simp only [Fin.cons_zero, Pi.add_apply]
    · intro i
      simp only [Fin.cons_succ, Pi.add_apply, Lagrange.nodalReconstruct_apply, smul_add,
        Finset.sum_add_distrib]
  map_smul' a y := by
    ext k
    refine Fin.cases ?_ ?_ k
    · simp only [Fin.cons_zero, RingHom.id_apply, Pi.smul_apply]
    · intro i
      simp only [Fin.cons_succ, RingHom.id_apply, Pi.smul_apply, Lagrange.nodalReconstruct_apply,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- Definitional equation for `lagrangeTransfer`. -/
theorem lagrangeTransfer_def {m₁ m₂ : ℕ} (cSrc : Fin (m₁ + 1) → ℝ) (cDst : Fin (m₂ + 1) → ℝ)
    (y : Fin (m₁ + 2) → E) :
    lagrangeTransfer cSrc cDst y =
      Fin.cons (y 0) (fun i ↦ Lagrange.nodalReconstruct cSrc (fun j ↦ y j.succ) (cDst i)) :=
  rfl

/-- `lagrangeTransfer` preserves the initial step state at index `0`. -/
@[simp, grind =]
theorem lagrangeTransfer_zero {m₁ m₂ : ℕ} (cSrc : Fin (m₁ + 1) → ℝ) (cDst : Fin (m₂ + 1) → ℝ)
    (y : Fin (m₁ + 2) → E) :
    lagrangeTransfer cSrc cDst y 0 = y 0 :=
  rfl

/-- At stage index `i.succ`, `lagrangeTransfer` evaluates the nodal Lagrange reconstruction at
`cDst i`. -/
@[simp, grind =]
theorem lagrangeTransfer_succ {m₁ m₂ : ℕ} (cSrc : Fin (m₁ + 1) → ℝ) (cDst : Fin (m₂ + 1) → ℝ)
    (y : Fin (m₁ + 2) → E) (i : Fin (m₂ + 1)) :
    lagrangeTransfer cSrc cDst y i.succ =
      Lagrange.nodalReconstruct cSrc (fun j ↦ y j.succ) (cDst i) :=
  rfl

/-- For injective source nodes `cSrc`, `lagrangeTransfer` preserves constant stage vectors. -/
theorem lagrangeTransfer_const {m₁ m₂ : ℕ} {cSrc : Fin (m₁ + 1) → ℝ}
    (hcSrc : Function.Injective cSrc) (cDst : Fin (m₂ + 1) → ℝ) (v : E) :
    lagrangeTransfer cSrc cDst (fun _ ↦ v) = fun _ ↦ v := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp only [lagrangeTransfer_zero]
  · intro i
    rw [lagrangeTransfer_succ, Lagrange.nodalReconstruct_const hcSrc]

/-- For injective nodes `c`, transferring from `c` to itself is the identity map. -/
theorem lagrangeTransfer_self {m : ℕ} {c : Fin (m + 1) → ℝ} (hc : Function.Injective c)
    (y : Fin (m + 2) → E) :
    lagrangeTransfer c c y = y := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp only [lagrangeTransfer_zero]
  · intro i
    rw [lagrangeTransfer_succ, Lagrange.nodalReconstruct_node hc]

/-- When source and target grids share their final collocation node and `cSrc` is injective,
`lagrangeTransfer` preserves the terminal stage value at `Fin.last`. -/
theorem lagrangeTransfer_last_eq_of_end {m₁ m₂ : ℕ} {cSrc : Fin (m₁ + 1) → ℝ}
    (hcSrc : Function.Injective cSrc) {cDst : Fin (m₂ + 1) → ℝ}
    (hend : cDst (Fin.last m₂) = cSrc (Fin.last m₁)) (y : Fin (m₁ + 2) → E) :
    lagrangeTransfer cSrc cDst y (Fin.last (m₂ + 1)) = y (Fin.last (m₁ + 1)) := by
  rw [show (Fin.last (m₂ + 1) : Fin (m₂ + 2)) = (Fin.last m₂).succ by rfl,
    lagrangeTransfer_succ, hend, Lagrange.nodalReconstruct_node hcSrc]
  rfl

private theorem nodalReconstruct_comp_eq_of_le {m₁ m₂ : ℕ} (hm : m₂ ≤ m₁)
    {cCoarse : Fin (m₂ + 1) → ℝ} (hcCoarse : Function.Injective cCoarse)
    {cFine : Fin (m₁ + 1) → ℝ} (hcFine : Function.Injective cFine)
    (v : Fin (m₂ + 1) → E) (t : ℝ) :
    Lagrange.nodalReconstruct cFine
        (fun k ↦ Lagrange.nodalReconstruct cCoarse v (cFine k)) t =
      Lagrange.nodalReconstruct cCoarse v t := by
  simp only [Lagrange.nodalReconstruct_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdeg : (Lagrange.basis Finset.univ cCoarse j).natDegree ≤ m₁ := by
    have hd := Lagrange.natDegree_basis hcCoarse.injOn (Finset.mem_univ j)
    simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd
    exact hd.le.trans hm
  have hpoly := Lagrange.nodalReconstruct_eval_poly hcFine hdeg t
  simp only [Lagrange.nodalReconstruct_apply, smul_eq_mul] at hpoly
  simp_rw [smul_smul, ← Finset.sum_smul]
  rw [hpoly]

/-- Exact composition through an intermediate grid of degree `m₁ ≥ m₂`: transferring from
`cCoarse` to `cFine` and then to `cDst` equals transferring directly from `cCoarse` to `cDst`. -/
theorem lagrangeTransfer_comp_eq_of_le {m₁ m₂ m₃ : ℕ} (hm : m₂ ≤ m₁)
    {cCoarse : Fin (m₂ + 1) → ℝ} (hcCoarse : Function.Injective cCoarse)
    {cFine : Fin (m₁ + 1) → ℝ} (hcFine : Function.Injective cFine)
    (cDst : Fin (m₃ + 1) → ℝ) (y : Fin (m₂ + 2) → E) :
    lagrangeTransfer cFine cDst (lagrangeTransfer cCoarse cFine y) =
      lagrangeTransfer cCoarse cDst y := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp only [lagrangeTransfer_zero]
  · intro i
    simp only [lagrangeTransfer_succ]
    exact nodalReconstruct_comp_eq_of_le hm hcCoarse hcFine (fun j ↦ y j.succ) (cDst i)

/-- **Exact round-trip polynomial projection**: whenever `m₂ ≤ m₁` and both grids are
injective, transferring from the coarse grid `cCoarse` to the fine grid `cFine` and back
recovers every coarse stage vector identically. -/
theorem lagrangeTransfer_comp_eq_id {m₁ m₂ : ℕ} (hm : m₂ ≤ m₁)
    {cCoarse : Fin (m₂ + 1) → ℝ} {cFine : Fin (m₁ + 1) → ℝ}
    (hcCoarse : Function.Injective cCoarse) (hcFine : Function.Injective cFine)
    (y : Fin (m₂ + 2) → E) :
    lagrangeTransfer cFine cCoarse (lagrangeTransfer cCoarse cFine y) = y := by
  rw [lagrangeTransfer_comp_eq_of_le hm hcCoarse hcFine cCoarse y,
    lagrangeTransfer_self hcCoarse y]

/-- Exact transfer of polynomial stage data `p.eval (cSrc j) • v` of degree at most `m₁` onto
arbitrary target nodes `cDst`. -/
theorem lagrangeTransfer_eval_poly {m₁ m₂ : ℕ} {cSrc : Fin (m₁ + 1) → ℝ}
    (hcSrc : Function.Injective cSrc) (cDst : Fin (m₂ + 1) → ℝ) {p : ℝ[X]}
    (hp : p.natDegree ≤ m₁) (y₀ : E) (v : E) :
    lagrangeTransfer cSrc cDst (Fin.cons y₀ (fun j ↦ p.eval (cSrc j) • v)) =
      Fin.cons y₀ (fun i ↦ p.eval (cDst i) • v) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp only [lagrangeTransfer_zero, Fin.cons_zero]
  · intro i
    simp only [lagrangeTransfer_succ, Fin.cons_succ]
    have hpoly := Lagrange.nodalReconstruct_eval_poly hcSrc hp (cDst i)
    simp only [Lagrange.nodalReconstruct_apply, smul_eq_mul] at hpoly
    calc ∑ j : Fin (m₁ + 1), (Lagrange.basis Finset.univ cSrc j).eval (cDst i) •
            (p.eval (cSrc j) • v)
        = (∑ j : Fin (m₁ + 1), (Lagrange.basis Finset.univ cSrc j).eval (cDst i) *
            p.eval (cSrc j)) • v := by
          simp_rw [smul_smul, ← Finset.sum_smul]
      _ = p.eval (cDst i) • v := by rw [hpoly]

end StageTransfer

section StageTransferNorm

/-- Pointwise Lebesgue-sum stability bound for the stage components of `lagrangeTransfer`. -/
theorem norm_lagrangeTransfer_succ_le {m₁ m₂ : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (cSrc : Fin (m₁ + 1) → ℝ) (cDst : Fin (m₂ + 1) → ℝ)
    (y : Fin (m₁ + 2) → E) (i : Fin (m₂ + 1)) :
    ‖lagrangeTransfer cSrc cDst y i.succ‖ ≤
      Lagrange.lebesgueSum cSrc (cDst i) * ‖fun j : Fin (m₁ + 1) ↦ y j.succ‖ := by
  rw [lagrangeTransfer_succ]
  exact Lagrange.norm_nodalReconstruct_le cSrc (fun j ↦ y j.succ) (cDst i)

end StageTransferNorm

/-! ### Global P-step space, inter-step shift, and preconditioned operators -/

section GlobalTransfer

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Global `P`-step stage-space Lagrange transfer applying `lagrangeTransfer cSrc cDst`
independently on each time step `p : Fin P`. -/
@[expose]
noncomputable def globalTransfer (P : ℕ) {m₁ m₂ : ℕ} (cSrc : Fin (m₁ + 1) → ℝ)
    (cDst : Fin (m₂ + 1) → ℝ) :
    (Fin P → Fin (m₁ + 2) → E) →ₗ[ℝ] (Fin P → Fin (m₂ + 2) → E) where
  toFun z p := lagrangeTransfer cSrc cDst (z p)
  map_add' z₁ z₂ := by ext p k; simp only [Pi.add_apply, map_add]
  map_smul' a z := by ext p k; simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

/-- Definitional equation for `globalTransfer`. -/
theorem globalTransfer_def (P : ℕ) {m₁ m₂ : ℕ} (cSrc : Fin (m₁ + 1) → ℝ)
    (cDst : Fin (m₂ + 1) → ℝ) (z : Fin P → Fin (m₁ + 2) → E) :
    globalTransfer (E := E) P cSrc cDst z = fun p ↦ lagrangeTransfer cSrc cDst (z p) := rfl

/-- Stepwise evaluation of `globalTransfer`. -/
@[simp, grind =]
theorem globalTransfer_apply (P : ℕ) {m₁ m₂ : ℕ} (cSrc : Fin (m₁ + 1) → ℝ)
    (cDst : Fin (m₂ + 1) → ℝ) (z : Fin P → Fin (m₁ + 2) → E) (p : Fin P) :
    globalTransfer P cSrc cDst z p = lagrangeTransfer cSrc cDst (z p) := rfl

/-- For injective source nodes `cSrc`, `globalTransfer` preserves globally constant vectors. -/
theorem globalTransfer_const (P : ℕ) {m₁ m₂ : ℕ} {cSrc : Fin (m₁ + 1) → ℝ}
    (hcSrc : Function.Injective cSrc) (cDst : Fin (m₂ + 1) → ℝ) (v : E) :
    globalTransfer P cSrc cDst (fun _ _ ↦ v) = fun _ _ ↦ v := by
  ext p k
  rw [globalTransfer_apply, lagrangeTransfer_const hcSrc]

/-- For injective source nodes `cSrc`, `globalTransfer` preserves stage-constant trajectories. -/
theorem globalTransfer_stageConst (P : ℕ) {m₁ m₂ : ℕ} {cSrc : Fin (m₁ + 1) → ℝ}
    (hcSrc : Function.Injective cSrc) (cDst : Fin (m₂ + 1) → ℝ) (v : Fin P → E) :
    globalTransfer P cSrc cDst (fun p _ ↦ v p) = fun p _ ↦ v p := by
  ext p k
  rw [globalTransfer_apply, lagrangeTransfer_const hcSrc]

/-- For injective nodes `c`, `globalTransfer P c c` is the identity map. -/
theorem globalTransfer_self (P : ℕ) {m : ℕ} {c : Fin (m + 1) → ℝ} (hc : Function.Injective c)
    (z : Fin P → Fin (m + 2) → E) :
    globalTransfer P c c z = z := by
  funext p
  exact lagrangeTransfer_self hc (z p)

/-- Global composition through an intermediate grid of degree `m₁ ≥ m₂`. -/
theorem globalTransfer_comp_eq_of_le (P : ℕ) {m₁ m₂ m₃ : ℕ} (hm : m₂ ≤ m₁)
    {cCoarse : Fin (m₂ + 1) → ℝ} (hcCoarse : Function.Injective cCoarse)
    {cFine : Fin (m₁ + 1) → ℝ} (hcFine : Function.Injective cFine)
    (cDst : Fin (m₃ + 1) → ℝ) (z : Fin P → Fin (m₂ + 2) → E) :
    globalTransfer P cFine cDst (globalTransfer P cCoarse cFine z) =
      globalTransfer P cCoarse cDst z := by
  funext p
  simp only [globalTransfer_apply]
  exact lagrangeTransfer_comp_eq_of_le hm hcCoarse hcFine cDst (z p)

/-- **Global round-trip transfer identity**: when `m₂ ≤ m₁` and both grids are injective,
transferring from coarse to fine and back recovers `z`. -/
theorem globalTransfer_comp_eq_id (P : ℕ) {m₁ m₂ : ℕ} (hm : m₂ ≤ m₁)
    {cCoarse : Fin (m₂ + 1) → ℝ} {cFine : Fin (m₁ + 1) → ℝ}
    (hcCoarse : Function.Injective cCoarse) (hcFine : Function.Injective cFine)
    (z : Fin P → Fin (m₂ + 2) → E) :
    globalTransfer P cFine cCoarse (globalTransfer P cCoarse cFine z) = z := by
  funext p
  exact lagrangeTransfer_comp_eq_id hm hcCoarse hcFine (z p)

end GlobalTransfer

section GlobalShiftInit

/-- Global inter-step shift operator `(E ⊗ H)(z)` propagating the terminal stage `Fin.last (m + 1)`
of step `p - 1` constantly across all stages of step `p`, and `0` at step `0`. -/
@[expose]
def stepShiftOp {E : Type*} [Zero E] {P m : ℕ} (z : Fin P → Fin (m + 2) → E) (p : Fin P) :
    Fin (m + 2) → E :=
  if hp : p.1 = 0 then 0
  else fun _ ↦ z ⟨p.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hp) Nat.one_pos).trans p.isLt⟩
    (Fin.last (m + 1))

/-- Definitional equation for `stepShiftOp`. -/
theorem stepShiftOp_def {E : Type*} [Zero E] {P m : ℕ} (z : Fin P → Fin (m + 2) → E) :
    stepShiftOp z = fun p : Fin P ↦
      if _hp : p.1 = 0 then (0 : Fin (m + 2) → E)
      else fun _ ↦ z ⟨p.1 - 1, by omega⟩ (Fin.last (m + 1)) :=
  rfl

/-- Pointwise evaluation formula for `stepShiftOp`. -/
theorem stepShiftOp_apply {E : Type*} [Zero E] {P m : ℕ} (z : Fin P → Fin (m + 2) → E)
    (p : Fin P) :
    stepShiftOp z p =
      if _hp : p.1 = 0 then (0 : Fin (m + 2) → E)
      else fun _ ↦ z ⟨p.1 - 1, by omega⟩ (Fin.last (m + 1)) :=
  rfl

/-- At step `0`, `stepShiftOp` vanishes identically. -/
@[simp, grind =]
theorem stepShiftOp_zero {E : Type*} [Zero E] {P m : ℕ}
    (z : Fin (P + 1) → Fin (m + 2) → E) :
    stepShiftOp z 0 = 0 := by
  simp only [stepShiftOp_apply, Fin.val_zero, ↓reduceDIte]

/-- At successor step `p.succ`, `stepShiftOp` replicates the terminal stage of step `p.castSucc`
across every stage slot. -/
@[simp, grind =]
theorem stepShiftOp_succ {E : Type*} [Zero E] {P m : ℕ}
    (z : Fin (P + 1) → Fin (m + 2) → E) (p : Fin P) :
    stepShiftOp z p.succ = fun _ ↦ z p.castSucc (Fin.last (m + 1)) := by
  rw [stepShiftOp_apply]
  simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
    Nat.add_sub_cancel]
  rfl

/-- `stepShiftOp` vanishes on `0`. -/
@[simp]
theorem stepShiftOp_zero_vec {E : Type*} [Zero E] {P m : ℕ} :
    stepShiftOp (0 : Fin P → Fin (m + 2) → E) = 0 := by
  ext p k
  by_cases hp : p.1 = 0 <;> simp [stepShiftOp_apply, hp]

/-- Additivity of `stepShiftOp`. -/
theorem stepShiftOp_add {E : Type*} [AddMonoid E] {P m : ℕ}
    (z₁ z₂ : Fin P → Fin (m + 2) → E) :
    stepShiftOp (z₁ + z₂) = stepShiftOp z₁ + stepShiftOp z₂ := by
  ext p k
  by_cases hp : p.1 = 0 <;> simp [stepShiftOp_apply, hp]

/-- Scalar homogeneity of `stepShiftOp`. -/
theorem stepShiftOp_smul {E : Type*} [Zero E] [SMulZeroClass ℝ E] {P m : ℕ} (a : ℝ)
    (z : Fin P → Fin (m + 2) → E) :
    stepShiftOp (a • z) = a • stepShiftOp z := by
  ext p k
  by_cases hp : p.1 = 0 <;> simp [stepShiftOp_apply, hp]

/-- Subtraction law for `stepShiftOp`. -/
theorem stepShiftOp_sub {E : Type*} [AddCommGroup E] {P m : ℕ}
    (z₁ z₂ : Fin P → Fin (m + 2) → E) :
    stepShiftOp (z₁ - z₂) = stepShiftOp z₁ - stepShiftOp z₂ := by
  ext p k
  by_cases hp : p.1 = 0 <;> simp [stepShiftOp_apply, hp]

/-- The inter-step shift operator `stepShiftOp` bundled as an `ℝ`-linear map. -/
@[expose]
def stepShiftLinearMap {E : Type*} [AddCommMonoid E] [Module ℝ E] {P m : ℕ} :
    (Fin P → Fin (m + 2) → E) →ₗ[ℝ] (Fin P → Fin (m + 2) → E) where
  toFun := stepShiftOp
  map_add' := stepShiftOp_add
  map_smul' a z := stepShiftOp_smul a z

/-- Evaluation of `stepShiftLinearMap` agrees with `stepShiftOp`. -/
@[simp, grind =]
theorem stepShiftLinearMap_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] {P m : ℕ}
    (z : Fin P → Fin (m + 2) → E) :
    stepShiftLinearMap z = stepShiftOp z :=
  rfl

/-- Global initial-value right-hand side `b`, placing `y₀` constantly across all stages of step
`0` and `0` on subsequent steps. -/
@[expose]
def globalInitRHS {E : Type*} [Zero E] (P m : ℕ) (y₀ : E) (p : Fin P) : Fin (m + 2) → E :=
  if p.1 = 0 then (fun _ : Fin (m + 2) ↦ y₀) else 0

/-- Definitional equation for `globalInitRHS`. -/
theorem globalInitRHS_def {E : Type*} [Zero E] (P m : ℕ) (y₀ : E) :
    globalInitRHS P m y₀ =
      fun p : Fin P ↦ if p.1 = 0 then (fun _ : Fin (m + 2) ↦ y₀) else 0 := rfl

/-- Stepwise formula for `globalInitRHS`. -/
theorem globalInitRHS_apply {E : Type*} [Zero E] (P m : ℕ) (y₀ : E) (p : Fin P) :
    globalInitRHS P m y₀ p = if p.1 = 0 then (fun _ : Fin (m + 2) ↦ y₀) else 0 := rfl

/-- At step `0`, `globalInitRHS` equals `fun _ ↦ y₀`. -/
@[simp, grind =]
theorem globalInitRHS_zero {E : Type*} [Zero E] {P m : ℕ} (y₀ : E) :
    globalInitRHS (P + 1) m y₀ 0 = fun _ ↦ y₀ := by
  simp only [globalInitRHS_apply, Fin.val_zero, ↓reduceIte]

/-- At successor steps `p.succ`, `globalInitRHS` vanishes identically. -/
@[simp, grind =]
theorem globalInitRHS_succ {E : Type*} [Zero E] {P m : ℕ} (y₀ : E) (p : Fin P) :
    globalInitRHS (P + 1) m y₀ p.succ = 0 := by
  simp only [globalInitRHS_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte]

/-- For injective source nodes `cSrc`, `globalTransfer` maps `globalInitRHS P m₁ y₀` exactly to
`globalInitRHS P m₂ y₀`. -/
theorem globalTransfer_globalInitRHS {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {P m₁ m₂ : ℕ} {cSrc : Fin (m₁ + 1) → ℝ} (hcSrc : Function.Injective cSrc)
    (cDst : Fin (m₂ + 1) → ℝ) (y₀ : E) :
    globalTransfer P cSrc cDst (globalInitRHS P m₁ y₀) = globalInitRHS P m₂ y₀ := by
  ext p k
  rw [globalTransfer_apply]
  by_cases hp : p.1 = 0
  · simp [globalInitRHS_apply, hp, lagrangeTransfer_const hcSrc]
  · simp [globalInitRHS_apply, hp]

end GlobalShiftInit

section GlobalOps

variable {E : Type*} [AddCommGroup E]

/-- Global `P`-step system operator `D(z)_p = stepOp p (z p) - stepShiftOp z p`. -/
@[expose]
def globalOp {P m : ℕ} (stepOp : Fin P → (Fin (m + 2) → E) → (Fin (m + 2) → E))
    (z : Fin P → Fin (m + 2) → E) : Fin P → Fin (m + 2) → E :=
  fun p ↦ stepOp p (z p) - stepShiftOp z p

/-- Definitional equation for `globalOp`. -/
theorem globalOp_def {P m : ℕ} (stepOp : Fin P → (Fin (m + 2) → E) → (Fin (m + 2) → E))
    (z : Fin P → Fin (m + 2) → E) :
    globalOp stepOp z = fun p ↦ stepOp p (z p) - stepShiftOp z p := rfl

/-- Stepwise evaluation of `globalOp`. -/
@[simp, grind =]
theorem globalOp_apply {P m : ℕ} (stepOp : Fin P → (Fin (m + 2) → E) → (Fin (m + 2) → E))
    (z : Fin P → Fin (m + 2) → E) (p : Fin P) :
    globalOp stepOp z p = stepOp p (z p) - stepShiftOp z p := rfl

/-- Equivalence between the global system `globalOp stepOp z = globalInitRHS P m y₀` and the
step-by-step recurrence with initial state `y₀` at step `0` and terminal-stage carryover
`z (p - 1) (Fin.last (m + 1))` at each subsequent step. -/
theorem globalOp_eq_globalInitRHS_iff {P m : ℕ}
    (stepOp : Fin P → (Fin (m + 2) → E) → (Fin (m + 2) → E))
    (z : Fin P → Fin (m + 2) → E) (y₀ : E) :
    globalOp stepOp z = globalInitRHS P m y₀ ↔
      ∀ p : Fin P, stepOp p (z p) =
        fun _ ↦ if _hp : p.1 = 0 then y₀ else z ⟨p.1 - 1, by omega⟩ (Fin.last (m + 1)) := by
  rw [funext_iff]
  refine forall_congr' fun p ↦ ?_
  rw [globalOp_apply, sub_eq_iff_eq_add]
  by_cases hp : p.1 = 0 <;> simp [globalInitRHS_apply, stepShiftOp_apply, hp]

/-- Step-zero and successor specialization of `globalOp_eq_globalInitRHS_iff` on `Fin (P + 1)`. -/
theorem globalOp_eq_globalInitRHS_iff_zero_succ {P m : ℕ}
    (stepOp : Fin (P + 1) → (Fin (m + 2) → E) → (Fin (m + 2) → E))
    (z : Fin (P + 1) → Fin (m + 2) → E) (y₀ : E) :
    globalOp stepOp z = globalInitRHS (P + 1) m y₀ ↔
      stepOp 0 (z 0) = (fun _ ↦ y₀) ∧
        ∀ p : Fin P, stepOp p.succ (z p.succ) = fun _ ↦ z p.castSucc (Fin.last (m + 1)) := by
  rw [globalOp_eq_globalInitRHS_iff, Fin.forall_fin_succ]
  simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, Nat.add_sub_cancel]
  rfl

/-- Global sequential preconditioner `Q^{seq}(z)_p = precOp p (z p) - stepShiftOp z p`, matching
`globalOp precOp`. -/
@[expose]
def globalPrecondSeq {P m : ℕ} (precOp : Fin P → (Fin (m + 2) → E) → (Fin (m + 2) → E))
    (z : Fin P → Fin (m + 2) → E) : Fin P → Fin (m + 2) → E :=
  globalOp precOp z

/-- Definitional equation for `globalPrecondSeq`. -/
theorem globalPrecondSeq_def {P m : ℕ}
    (precOp : Fin P → (Fin (m + 2) → E) → (Fin (m + 2) → E)) :
    globalPrecondSeq precOp = globalOp precOp := rfl

/-- Stepwise evaluation of `globalPrecondSeq`. -/
@[simp, grind =]
theorem globalPrecondSeq_apply {P m : ℕ}
    (precOp : Fin P → (Fin (m + 2) → E) → (Fin (m + 2) → E))
    (z : Fin P → Fin (m + 2) → E) (p : Fin P) :
    globalPrecondSeq precOp z p = precOp p (z p) - stepShiftOp z p := rfl

/-- Identity relating `globalPrecondSeq precOp z` and `globalOp precOp z`. -/
theorem globalPrecondSeq_eq_globalOp {P m : ℕ}
    (precOp : Fin P → (Fin (m + 2) → E) → (Fin (m + 2) → E))
    (z : Fin P → Fin (m + 2) → E) :
    globalPrecondSeq precOp z = globalOp precOp z := rfl

end GlobalOps

section GlobalPrecondPar

/-- Global parallel preconditioner `Q^{par}(z)_p = precOp p (z p)` decoupling all `P` time
steps. -/
@[expose]
def globalPrecondPar {E : Type*} {P m : ℕ}
    (precOp : Fin P → (Fin (m + 2) → E) → (Fin (m + 2) → E))
    (z : Fin P → Fin (m + 2) → E) (p : Fin P) : Fin (m + 2) → E :=
  precOp p (z p)

/-- Definitional equation for `globalPrecondPar`. -/
theorem globalPrecondPar_def {E : Type*} {P m : ℕ}
    (precOp : Fin P → (Fin (m + 2) → E) → (Fin (m + 2) → E))
    (z : Fin P → Fin (m + 2) → E) :
    globalPrecondPar precOp z = fun p ↦ precOp p (z p) := rfl

/-- Stepwise evaluation of `globalPrecondPar`. -/
@[simp, grind =]
theorem globalPrecondPar_apply {E : Type*} {P m : ℕ}
    (precOp : Fin P → (Fin (m + 2) → E) → (Fin (m + 2) → E))
    (z : Fin P → Fin (m + 2) → E) (p : Fin P) :
    globalPrecondPar precOp z p = precOp p (z p) := rfl

/-- Fixed-point consistency of the abstract preconditioned defect correction equation
`Q z_next = Q z - D z + b`: any fixed point `z_next = z` solves `D z = b`. -/
theorem globalPicard_fixedPoint {V : Type*} [AddCommGroup V] {Q D : V → V} {b z z_next : V}
    (hstep : Q z_next = Q z - D z + b) (hfix : z_next = z) : D z = b := by
  rw [hfix] at hstep
  have hzero : 0 = -D z + b := by
    apply add_left_cancel (a := Q z)
    simpa [sub_eq_add_neg, add_assoc] using hstep
  rw [← sub_eq_zero]
  calc D z - b = -(-D z + b) := by abel
    _ = -0 := by rw [← hzero]
    _ = 0 := neg_zero

/-- Fixed-point equivalence for `Q z_next = Q z - D z + b` when `Q` is injective. -/
theorem globalPicard_fixedPoint_iff {V : Type*} [AddCommGroup V] {Q D : V → V}
    (hQ : Function.Injective Q) {b z z_next : V} (hstep : Q z_next = Q z - D z + b) :
    z_next = z ↔ D z = b := by
  refine ⟨globalPicard_fixedPoint hstep, fun hDb ↦ hQ ?_⟩
  rw [hstep, hDb, sub_add_cancel]

/-- Fixed-point equivalence for explicit solver `solve (Q z - D z + b)` when `solve` is a
two-sided inverse of `Q`. -/
theorem globalPicard_fixedPoint_iff_of_inv {V : Type*} [AddCommGroup V]
    {solve Q D : V → V} (hL : ∀ z, solve (Q z) = z) (hR : ∀ w, Q (solve w) = w) (b z : V) :
    solve (Q z - D z + b) = z ↔ D z = b := by
  refine ⟨fun hfix ↦ ?_, fun hDb ↦ by rw [hDb, sub_add_cancel, hL z]⟩
  exact globalPicard_fixedPoint (hR _) hfix

end GlobalPrecondPar

/-! ### Multilevel PFASST V-cycle and fixed-point consistency -/

section MultilevelPFASST

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Recursive coarse-level PFASST FAS V-cycle sweep starting at level `l` with `r` remaining
coarser levels (`l.1 + r = levels`). At `r = 0` (`l = Fin.last levels`) it applies the sequential
coarsest preconditioner solve `solveSeq`; at `r + 1` it executes a downward parallel sweep on level
`l`, restricts and forms the FAS `τ`-correction for `l + 1`, recurses to `r`, prolongates the
coarse correction, and executes an upward parallel sweep on level `l`. -/
@[expose]
noncomputable def pfasstCoarseSweep (levels P : ℕ) (m : Fin (levels + 1) → ℕ)
    (c : ∀ l : Fin (levels + 1), Fin (m l + 1) → ℝ)
    (stepD stepP : ∀ l : Fin (levels + 1),
      Fin P → (Fin (m l + 2) → E) → (Fin (m l + 2) → E))
    (solvePar : ∀ l : Fin (levels + 1),
      (Fin P → Fin (m l + 2) → E) → (Fin P → Fin (m l + 2) → E))
    (solveSeq : (Fin P → Fin (m (Fin.last levels) + 2) → E) →
      (Fin P → Fin (m (Fin.last levels) + 2) → E))
    (y₀ : E) :
    ∀ (r : ℕ) (l : Fin (levels + 1)), l.1 + r = levels →
      (Fin P → Fin (m l + 2) → E) → (Fin P → Fin (m l + 2) → E) →
        (Fin P → Fin (m l + 2) → E)
  | 0, l, hl, z, tau =>
      let hlast : l = Fin.last levels := Fin.ext (by rw [Fin.val_last]; omega)
      hlast.symm ▸ solveSeq
        (globalPrecondSeq (stepP (Fin.last levels)) (hlast ▸ z) -
          globalOp (stepD (Fin.last levels)) (hlast ▸ z) +
          globalInitRHS P (m (Fin.last levels)) y₀ + (hlast ▸ tau))
  | r + 1, l, hl, z, tau =>
      let lNext : Fin (levels + 1) := ⟨l.1 + 1, by omega⟩
      let b_l := globalInitRHS P (m l) y₀
      let zHalf := solvePar l
        (globalPrecondPar (stepP l) z - globalOp (stepD l) z + b_l + tau)
      let S := globalTransfer P (c l) (c lNext)
      let U := globalTransfer P (c lNext) (c l)
      let zNextInit := S zHalf
      let tauNext := globalOp (stepD lNext) zNextInit - S (globalOp (stepD l) zHalf) + S tau
      let zNextNew := pfasstCoarseSweep levels P m c stepD stepP solvePar solveSeq y₀
        r lNext (by dsimp only [lNext]; omega) zNextInit tauNext
      let corr := U (zNextNew - zNextInit)
      solvePar l
        (globalPrecondPar (stepP l) (zHalf + corr) - globalOp (stepD l) (zHalf + corr) +
          b_l + tau)

/-- Base equation for `pfasstCoarseSweep` at the coarsest level (`r = 0`, `l = Fin.last levels`). -/
@[simp, grind =]
theorem pfasstCoarseSweep_zero (levels P : ℕ) (m : Fin (levels + 1) → ℕ)
    (c : ∀ l : Fin (levels + 1), Fin (m l + 1) → ℝ)
    (stepD stepP : ∀ l : Fin (levels + 1),
      Fin P → (Fin (m l + 2) → E) → (Fin (m l + 2) → E))
    (solvePar : ∀ l : Fin (levels + 1),
      (Fin P → Fin (m l + 2) → E) → (Fin P → Fin (m l + 2) → E))
    (solveSeq : (Fin P → Fin (m (Fin.last levels) + 2) → E) →
      (Fin P → Fin (m (Fin.last levels) + 2) → E))
    (y₀ : E) (hl : (Fin.last levels).1 + 0 = levels)
    (z tau : Fin P → Fin (m (Fin.last levels) + 2) → E) :
    pfasstCoarseSweep levels P m c stepD stepP solvePar solveSeq y₀
        0 (Fin.last levels) hl z tau =
      solveSeq (globalPrecondSeq (stepP (Fin.last levels)) z -
        globalOp (stepD (Fin.last levels)) z +
        globalInitRHS P (m (Fin.last levels)) y₀ + tau) :=
  rfl

/-- Recursive step equation for `pfasstCoarseSweep` at `r + 1`. -/
@[simp, grind =]
theorem pfasstCoarseSweep_succ (levels P : ℕ) (m : Fin (levels + 1) → ℕ)
    (c : ∀ l : Fin (levels + 1), Fin (m l + 1) → ℝ)
    (stepD stepP : ∀ l : Fin (levels + 1),
      Fin P → (Fin (m l + 2) → E) → (Fin (m l + 2) → E))
    (solvePar : ∀ l : Fin (levels + 1),
      (Fin P → Fin (m l + 2) → E) → (Fin P → Fin (m l + 2) → E))
    (solveSeq : (Fin P → Fin (m (Fin.last levels) + 2) → E) →
      (Fin P → Fin (m (Fin.last levels) + 2) → E))
    (y₀ : E) (r : ℕ) (l : Fin (levels + 1)) (hl : l.1 + (r + 1) = levels)
    (z tau : Fin P → Fin (m l + 2) → E) :
    pfasstCoarseSweep levels P m c stepD stepP solvePar solveSeq y₀ (r + 1) l hl z tau =
      let lNext : Fin (levels + 1) := ⟨l.1 + 1, by omega⟩
      let b_l := globalInitRHS P (m l) y₀
      let zHalf := solvePar l
        (globalPrecondPar (stepP l) z - globalOp (stepD l) z + b_l + tau)
      let S := globalTransfer P (c l) (c lNext)
      let U := globalTransfer P (c lNext) (c l)
      let zNextInit := S zHalf
      let tauNext := globalOp (stepD lNext) zNextInit - S (globalOp (stepD l) zHalf) + S tau
      let zNextNew := pfasstCoarseSweep levels P m c stepD stepP solvePar solveSeq y₀
        r lNext (by dsimp only [lNext]; omega) zNextInit tauNext
      let corr := U (zNextNew - zNextInit)
      solvePar l
        (globalPrecondPar (stepP l) (zHalf + corr) - globalOp (stepD l) (zHalf + corr) +
          b_l + tau) :=
  rfl

/-- Multilevel PFASST V-cycle on `L = levels + 1` levels: for `levels = 0` it applies a single
sequential preconditioned solve `solveSeq`, and for `levels = k + 1` it restricts to level `1`
with FAS defect `τ₁`, calls `pfasstCoarseSweep` down to level `k + 1` and back, prolongates the
coarse correction `c₀ = U₁⁰ (z₁_new - S₀¹ z₀)`, and applies a fine parallel sweep `solvePar 0`. -/
@[expose]
noncomputable def pfasstVCycle : ∀ (levels P : ℕ) (m : Fin (levels + 1) → ℕ),
    (∀ l : Fin (levels + 1), Fin (m l + 1) → ℝ) →
    (∀ l : Fin (levels + 1), Fin P → (Fin (m l + 2) → E) → (Fin (m l + 2) → E)) →
    (∀ l : Fin (levels + 1), Fin P → (Fin (m l + 2) → E) → (Fin (m l + 2) → E)) →
    (∀ l : Fin (levels + 1),
      (Fin P → Fin (m l + 2) → E) → (Fin P → Fin (m l + 2) → E)) →
    ((Fin P → Fin (m (Fin.last levels) + 2) → E) →
      (Fin P → Fin (m (Fin.last levels) + 2) → E)) →
    E → (Fin P → Fin (m 0 + 2) → E) → (Fin P → Fin (m 0 + 2) → E)
  | 0, P, m, _, stepD, stepP, _, solveSeq, y₀, z₀ =>
      solveSeq (globalPrecondSeq (stepP 0) z₀ - globalOp (stepD 0) z₀ +
        globalInitRHS P (m 0) y₀)
  | k + 1, P, m, c, stepD, stepP, solvePar, solveSeq, y₀, z₀ =>
      let b₀ := globalInitRHS P (m 0) y₀
      let S01 := globalTransfer P (c 0) (c 1)
      let U10 := globalTransfer P (c 1) (c 0)
      let z₁Init := S01 z₀
      let τ₁ := globalOp (stepD 1) z₁Init - S01 (globalOp (stepD 0) z₀)
      let z₁New := pfasstCoarseSweep (k + 1) P m c stepD stepP solvePar solveSeq y₀
        k 1 (by rw [Fin.val_one]; omega) z₁Init τ₁
      let c₀ := U10 (z₁New - z₁Init)
      solvePar 0
        (globalPrecondPar (stepP 0) (z₀ + c₀) - globalOp (stepD 0) (z₀ + c₀) + b₀)

/-- Definitional equation for `pfasstVCycle` in the single-level case `levels = 0`. -/
@[simp, grind =]
theorem pfasstVCycle_zero (P : ℕ) (m : Fin 1 → ℕ) (c : ∀ l : Fin 1, Fin (m l + 1) → ℝ)
    (stepD stepP : ∀ l : Fin 1, Fin P → (Fin (m l + 2) → E) → (Fin (m l + 2) → E))
    (solvePar : ∀ l : Fin 1, (Fin P → Fin (m l + 2) → E) → (Fin P → Fin (m l + 2) → E))
    (solveSeq : (Fin P → Fin (m (Fin.last 0) + 2) → E) →
      (Fin P → Fin (m (Fin.last 0) + 2) → E))
    (y₀ : E) (z₀ : Fin P → Fin (m 0 + 2) → E) :
    pfasstVCycle 0 P m c stepD stepP solvePar solveSeq y₀ z₀ =
      solveSeq (globalPrecondSeq (stepP 0) z₀ - globalOp (stepD 0) z₀ +
        globalInitRHS P (m 0) y₀) :=
  rfl

/-- Definitional equation for `pfasstVCycle` in the multilevel case `levels = k + 1`. -/
@[simp, grind =]
theorem pfasstVCycle_succ (k P : ℕ) (m : Fin (k + 2) → ℕ)
    (c : ∀ l : Fin (k + 2), Fin (m l + 1) → ℝ)
    (stepD stepP : ∀ l : Fin (k + 2),
      Fin P → (Fin (m l + 2) → E) → (Fin (m l + 2) → E))
    (solvePar : ∀ l : Fin (k + 2),
      (Fin P → Fin (m l + 2) → E) → (Fin P → Fin (m l + 2) → E))
    (solveSeq : (Fin P → Fin (m (Fin.last (k + 1)) + 2) → E) →
      (Fin P → Fin (m (Fin.last (k + 1)) + 2) → E))
    (y₀ : E) (z₀ : Fin P → Fin (m 0 + 2) → E) :
    pfasstVCycle (k + 1) P m c stepD stepP solvePar solveSeq y₀ z₀ =
      let b₀ := globalInitRHS P (m 0) y₀
      let S01 := globalTransfer P (c 0) (c 1)
      let U10 := globalTransfer P (c 1) (c 0)
      let z₁Init := S01 z₀
      let τ₁ := globalOp (stepD 1) z₁Init - S01 (globalOp (stepD 0) z₀)
      let z₁New := pfasstCoarseSweep (k + 1) P m c stepD stepP solvePar solveSeq y₀
        k 1 (by rw [Fin.val_one]; omega) z₁Init τ₁
      let c₀ := U10 (z₁New - z₁Init)
      solvePar 0
        (globalPrecondPar (stepP 0) (z₀ + c₀) - globalOp (stepD 0) (z₀ + c₀) + b₀) :=
  rfl

/-- Fixed-point invariance of `pfasstCoarseSweep`: whenever the FAS defect `tau` equals
`globalOp (stepD l) z - globalInitRHS P (m l) y₀`, `pfasstCoarseSweep` returns `z` unchanged. -/
theorem pfasstCoarseSweep_fixedPoint_of_tau_eq (levels P : ℕ) (m : Fin (levels + 1) → ℕ)
    {c : ∀ l : Fin (levels + 1), Fin (m l + 1) → ℝ}
    (hc : ∀ l, Function.Injective (c l))
    (stepD stepP : ∀ l : Fin (levels + 1),
      Fin P → (Fin (m l + 2) → E) → (Fin (m l + 2) → E))
    {solvePar : ∀ l : Fin (levels + 1),
      (Fin P → Fin (m l + 2) → E) → (Fin P → Fin (m l + 2) → E)}
    {solveSeq : (Fin P → Fin (m (Fin.last levels) + 2) → E) →
      (Fin P → Fin (m (Fin.last levels) + 2) → E)}
    (hPar : ∀ l z, solvePar l (globalPrecondPar (stepP l) z) = z)
    (hSeq : ∀ z, solveSeq (globalPrecondSeq (stepP (Fin.last levels)) z) = z)
    (y₀ : E) :
    ∀ (r : ℕ) (l : Fin (levels + 1)) (hl : l.1 + r = levels)
      (z tau : Fin P → Fin (m l + 2) → E),
      tau = globalOp (stepD l) z - globalInitRHS P (m l) y₀ →
      pfasstCoarseSweep levels P m c stepD stepP solvePar solveSeq y₀ r l hl z tau = z := by
  intro r
  induction r with
  | zero =>
    -- Base case: coarsest level `l = Fin.last levels` cancels `D` against `tau` in `solveSeq`.
    intro l hl z tau htau
    obtain rfl : l = Fin.last levels := Fin.ext (by rw [Fin.val_last]; omega)
    rw [pfasstCoarseSweep_zero, htau]
    have harg :
        globalPrecondSeq (stepP (Fin.last levels)) z - globalOp (stepD (Fin.last levels)) z +
            globalInitRHS P (m (Fin.last levels)) y₀ +
            (globalOp (stepD (Fin.last levels)) z - globalInitRHS P (m (Fin.last levels)) y₀) =
          globalPrecondSeq (stepP (Fin.last levels)) z := by
      abel
    rw [harg, hSeq z]
  | succ r ih =>
    -- Inductive step: downward sweep leaves `z` invariant, coarse sweep fixes `S z`, and upward
    -- sweep cancels the zero prolongation correction.
    intro l hl z tau htau
    rw [pfasstCoarseSweep_succ]
    dsimp only
    have harg :
        globalPrecondPar (stepP l) z - globalOp (stepD l) z + globalInitRHS P (m l) y₀ + tau =
          globalPrecondPar (stepP l) z := by
      rw [htau]; abel
    have hzHalf :
        solvePar l (globalPrecondPar (stepP l) z - globalOp (stepD l) z +
          globalInitRHS P (m l) y₀ + tau) = z := by
      rw [harg, hPar l z]
    rw [hzHalf]
    let lNext : Fin (levels + 1) := ⟨l.1 + 1, by omega⟩
    let S := globalTransfer (E := E) P (c l) (c lNext)
    have htauNext :
        globalOp (stepD lNext) (S z) - S (globalOp (stepD l) z) + S tau =
          globalOp (stepD lNext) (S z) - globalInitRHS P (m lNext) y₀ := by
      rw [htau, map_sub, globalTransfer_globalInitRHS (hc l)]
      abel
    have hzNext := ih lNext (by dsimp only [lNext]; omega) (S z)
      (globalOp (stepD lNext) (S z) - S (globalOp (stepD l) z) + S tau) htauNext
    rw [hzNext, sub_self, LinearMap.map_zero, add_zero, harg, hPar l z]

/-- **Multilevel PFASST fixed-point consistency**: for any level count `L = levels + 1`, if all
collocation grids are injective, `solvePar` and `solveSeq` are left inverses of their respective
preconditioners, and `z₀` solves the fine global system `globalOp (stepD 0) z₀ = b₀`, then `z₀` is
a fixed point of `pfasstVCycle`. -/
theorem pfasstVCycle_fixedPoint_of_sol (levels P : ℕ) (m : Fin (levels + 1) → ℕ)
    {c : ∀ l : Fin (levels + 1), Fin (m l + 1) → ℝ}
    (hc : ∀ l, Function.Injective (c l))
    (stepD stepP : ∀ l : Fin (levels + 1),
      Fin P → (Fin (m l + 2) → E) → (Fin (m l + 2) → E))
    {solvePar : ∀ l : Fin (levels + 1),
      (Fin P → Fin (m l + 2) → E) → (Fin P → Fin (m l + 2) → E)}
    {solveSeq : (Fin P → Fin (m (Fin.last levels) + 2) → E) →
      (Fin P → Fin (m (Fin.last levels) + 2) → E)}
    (hPar : ∀ l z, solvePar l (globalPrecondPar (stepP l) z) = z)
    (hSeq : ∀ z, solveSeq (globalPrecondSeq (stepP (Fin.last levels)) z) = z)
    (y₀ : E) {z₀ : Fin P → Fin (m 0 + 2) → E}
    (hSol : globalOp (stepD 0) z₀ = globalInitRHS P (m 0) y₀) :
    pfasstVCycle levels P m c stepD stepP solvePar solveSeq y₀ z₀ = z₀ := by
  cases levels with
  | zero =>
    rw [pfasstVCycle_zero, hSol, sub_add_cancel]
    exact hSeq z₀
  | succ k =>
    rw [pfasstVCycle_succ]
    dsimp only
    let S01 := globalTransfer (E := E) P (c 0) (c 1)
    have htau1 :
        globalOp (stepD 1) (S01 z₀) - S01 (globalOp (stepD 0) z₀) =
          globalOp (stepD 1) (S01 z₀) - globalInitRHS P (m 1) y₀ := by
      rw [hSol, globalTransfer_globalInitRHS (hc 0)]
    have hz1New := pfasstCoarseSweep_fixedPoint_of_tau_eq (k + 1) P m hc stepD stepP hPar hSeq
      y₀ k 1 (by rw [Fin.val_one]; omega) (S01 z₀)
      (globalOp (stepD 1) (S01 z₀) - S01 (globalOp (stepD 0) z₀)) htau1
    rw [hz1New, sub_self, LinearMap.map_zero, add_zero, hSol, sub_add_cancel, hPar 0 z₀]

/-- When `levels = 0` and `solveSeq` inverts `globalPrecondSeq (stepP 0)`, fixed points of
`pfasstVCycle` coincide with solutions of `globalOp (stepD 0) z₀ = globalInitRHS P (m 0) y₀`. -/
theorem pfasstVCycle_eq_self_iff_of_levels_zero (P : ℕ) (m : Fin 1 → ℕ)
    (c : ∀ l : Fin 1, Fin (m l + 1) → ℝ)
    (stepD stepP : ∀ l : Fin 1, Fin P → (Fin (m l + 2) → E) → (Fin (m l + 2) → E))
    (solvePar : ∀ l : Fin 1, (Fin P → Fin (m l + 2) → E) → (Fin P → Fin (m l + 2) → E))
    {solveSeq : (Fin P → Fin (m (Fin.last 0) + 2) → E) →
      (Fin P → Fin (m (Fin.last 0) + 2) → E)}
    (hSeqL : ∀ z, solveSeq (globalPrecondSeq (stepP (Fin.last 0)) z) = z)
    (hSeqR : ∀ w, globalPrecondSeq (stepP (Fin.last 0)) (solveSeq w) = w)
    (y₀ : E) (z₀ : Fin P → Fin (m 0 + 2) → E) :
    pfasstVCycle 0 P m c stepD stepP solvePar solveSeq y₀ z₀ = z₀ ↔
      globalOp (stepD 0) z₀ = globalInitRHS P (m 0) y₀ := by
  refine ⟨fun hfix ↦ ?_, fun hsol ↦ ?_⟩
  · rw [pfasstVCycle_zero] at hfix
    have hstep :
        globalPrecondSeq (stepP 0) (pfasstVCycle 0 P m c stepD stepP solvePar solveSeq y₀ z₀) =
          globalPrecondSeq (stepP 0) z₀ - globalOp (stepD 0) z₀ + globalInitRHS P (m 0) y₀ := by
      rw [pfasstVCycle_zero]
      exact hSeqR _
    exact globalPicard_fixedPoint hstep hfix
  · rw [pfasstVCycle_zero, hsol, sub_add_cancel]
    exact hSeqL z₀

end MultilevelPFASST

/-! ### Concrete two-level Radau IIA transfer examples and degree sharpness -/

section RadauExamples

/-- Concrete instance of `lagrangeTransfer_comp_eq_id` (`mCoarse = 0 ≤ 1 = mFine`): transferring
any 1-stage Radau IIA vector (`gaussRadauRightUnitNodes 0`) to the 2-stage Radau IIA grid
(`gaussRadauRightUnitNodes 1`) and back is the identity. -/
theorem lagrangeTransfer_radau1_radau2_comp_eq_id {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (y : Fin 2 → E) :
    lagrangeTransfer (Quadrature.gaussRadauRightUnitNodes 1)
        (Quadrature.gaussRadauRightUnitNodes 0)
        (lagrangeTransfer (Quadrature.gaussRadauRightUnitNodes 0)
          (Quadrature.gaussRadauRightUnitNodes 1) y) = y :=
  lagrangeTransfer_comp_eq_id (Nat.zero_le 1)
    (Quadrature.injective_gaussRadauRightUnitNodes 0)
    (Quadrature.injective_gaussRadauRightUnitNodes 1) y

/-- **Negative degree sharpness** (`mCoarse = 1 > 0 = mFine`): transferring the nonconstant
2-stage vector `![0, 1, 2]` from `gaussRadauRightUnitNodes 1` down to `gaussRadauRightUnitNodes 0`
loses the interior stage value, so transferring back does not recover `![0, 1, 2]`. -/
theorem lagrangeTransfer_radau2_radau1_comp_ne :
    lagrangeTransfer (Quadrature.gaussRadauRightUnitNodes 0)
        (Quadrature.gaussRadauRightUnitNodes 1)
        (lagrangeTransfer (Quadrature.gaussRadauRightUnitNodes 1)
          (Quadrature.gaussRadauRightUnitNodes 0) ![(0 : ℝ), 1, 2]) ≠
      ![0, 1, 2] := by
  intro hEq
  have h1 := congrFun hEq 1
  have hend :
      Quadrature.gaussRadauRightUnitNodes 0 0 =
        Quadrature.gaussRadauRightUnitNodes 1 (Fin.last 1) := by
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Quadrature.gaussRadauRightUnitNodes_last,
      Quadrature.gaussRadauRightUnitNodes_last]
  have hdown :
      lagrangeTransfer (Quadrature.gaussRadauRightUnitNodes 1)
          (Quadrature.gaussRadauRightUnitNodes 0) ![(0 : ℝ), 1, 2] (0 : Fin 1).succ = 2 := by
    rw [lagrangeTransfer_succ, hend,
      Lagrange.nodalReconstruct_node (Quadrature.injective_gaussRadauRightUnitNodes 1)]
    rfl
  have hup :
      lagrangeTransfer (Quadrature.gaussRadauRightUnitNodes 0)
          (Quadrature.gaussRadauRightUnitNodes 1)
          (lagrangeTransfer (Quadrature.gaussRadauRightUnitNodes 1)
            (Quadrature.gaussRadauRightUnitNodes 0) ![(0 : ℝ), 1, 2]) (0 : Fin 2).succ = 2 := by
    rw [lagrangeTransfer_succ]
    have hvec :
        (fun j : Fin 1 ↦
            lagrangeTransfer (Quadrature.gaussRadauRightUnitNodes 1)
              (Quadrature.gaussRadauRightUnitNodes 0) ![(0 : ℝ), 1, 2] j.succ) =
          fun _ ↦ (2 : ℝ) := by
      ext j; fin_cases j; exact hdown
    rw [hvec, Lagrange.nodalReconstruct_const (Quadrature.injective_gaussRadauRightUnitNodes 0)]
  change lagrangeTransfer (Quadrature.gaussRadauRightUnitNodes 0)
      (Quadrature.gaussRadauRightUnitNodes 1)
      (lagrangeTransfer (Quadrature.gaussRadauRightUnitNodes 1)
        (Quadrature.gaussRadauRightUnitNodes 0) ![(0 : ℝ), 1, 2]) (0 : Fin 2).succ =
    ![(0 : ℝ), 1, 2] 1 at h1
  rw [hup] at h1
  norm_num at h1

end RadauExamples

end SpectralDeferredCorrection
