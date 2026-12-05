/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.QuantumInvariant.DottedCobordism.Universal
public import TauCeti.KnotTheory.Grid.Filtered.AssociatedGraded
public import TauCeti.KnotTheory.Grid.Filtered.Complex
public import TauCeti.KnotTheory.Grid.Grading.Unblocked.Complex
public import TauCeti.KnotTheory.Grid.SmallGrid.Homology

import PaperLib.LowDimTopology.QuantumInvariant.DottedCobordism.Category
import PaperLib.LowDimTopology.QuantumInvariant.DottedCobordism.Gluing
import PaperLib.LowDimTopology.QuantumInvariant.DottedCobordism.Monoidal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.Grid.CyclicInterval
import TauCeti.KnotTheory.Grid.Filtered.Alexander
import TauCeti.KnotTheory.Grid.Filtered.Basic
import TauCeti.KnotTheory.Grid.Grading.Parity
import TauCeti.KnotTheory.Grid.Grading.SimplyBlocked
import TauCeti.KnotTheory.Grid.Grading.Unblocked.Chain
import TauCeti.KnotTheory.Grid.Grading.Unblocked.Maslov
import TauCeti.KnotTheory.Grid.Homology.Basic
import TauCeti.KnotTheory.Grid.Rectangle.Basic
import TauCeti.KnotTheory.Grid.Rectangle.Swap
import TauCeti.KnotTheory.Grid.SimplyBlocked.Basic
import TauCeti.KnotTheory.Grid.SmallGrid.Differential
import TauCeti.KnotTheory.Grid.SmallGrid.Gradings
import TauCeti.KnotTheory.Grid.SmallGrid.SimplyBlocked.Differential
import TauCeti.KnotTheory.Grid.StateCardinality
import TauCeti.KnotTheory.Grid.Unblocked
import TauCeti.KnotTheory.Grid.Unknot.Basic
import TauCeti.KnotTheory.Grid.Unknot.Homology

/-!
# Filtered Grid Complex, Associated Graded, and Dotted One-Cobordism Arc Bridge

Bridge between dotted 1-cobordisms (`PaperLib.DottedCobordism.CobOne`, `PowerSeriesEval`),
Alexander-filtered and unblocked grid complexes, one-variable `V_i = 0` specializations, and
dotted `U`-actions under standard Lean axioms.
-/

public section
noncomputable section
open CategoryTheory PaperLib PaperLib.DottedCobordism MvPolynomial TauCeti
namespace LowDimTopology.FilteredGridPlumbingInterop
universe u

/-! ### 1. Dotted 1-cobordism arc involutions, parity, and neck-cutting dot shifts -/
section CobOneArcInvolution

/-- Fixed-point-free arc involutions on `CobOne n m` have no 1-arc endpoints. -/
theorem cobOne_arcInvolution_fixedPointFree_simp {n m : ℕ} (M : CobOne n m) :
    (∀ x : CobBoundary n m, M.arc x ≠ x) ↔ ∀ x, ¬ M.isOneArc x :=
  forall_congr' fun x ↦ (M.isOneArc_def x).not.symm

@[scoped simp] theorem cobOne_isTwoArc_iff_not_isOneArc {n m : ℕ} (M : CobOne n m)
    (x : CobBoundary n m) : M.isTwoArc x ↔ ¬ M.isOneArc x := Iff.rfl

theorem cobOne_arc_inv_apply {n m : ℕ} (M : CobOne n m) (x : CobBoundary n m) :
    M.arc⁻¹ x = M.arc x := by rw [CobOne.arc_inv]

/-- **Boundary parity theorem**: fixed-point-free arc involutions force `Even (n + m)`. -/
theorem cobOne_even_add_of_forall_not_isOneArc {n m : ℕ} (M : CobOne n m)
    (h : ∀ x : CobBoundary n m, ¬ M.isOneArc x) : Even (n + m) := by
  have hsum : (∑ _x : CobBoundary n m, (1 : ZMod 2)) = 0 :=
    Finset.sum_involution (fun x _ ↦ M.arc x) (fun _ _ ↦ by decide)
      (fun x _ _ hx ↦ h x ((M.isOneArc_def x).mpr hx)) (fun _ _ ↦ Finset.mem_univ _)
      (fun x _ ↦ M.arc_apply_arc x)
  have hcard : (∑ _x : CobBoundary n m, (1 : ZMod 2)) = ((n + m : ℕ) : ZMod 2) := by
    simp [Finset.sum_const, Fintype.card_sum]
  rw [hcard] at hsum
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff (n + m) 2).mp hsum)

/-- **Odd-boundary 1-arc existence**: odd `n + m` forces a 1-arc endpoint. -/
theorem cobOne_exists_isOneArc_of_odd {n m : ℕ} (M : CobOne n m) (hodd : Odd (n + m)) :
    ∃ x : CobBoundary n m, M.isOneArc x := by
  by_contra hnone; push Not at hnone
  exact (Nat.not_even_iff_odd.mpr hodd) (cobOne_even_add_of_forall_not_isOneArc M hnone)

theorem cobOne_id_not_isOneArc (n : ℕ) (x : CobBoundary n n) : ¬ (CobOne.id n).isOneArc x := by
  rcases x with i | i <;> simp [CobOne.isOneArc_def]

theorem cobOne_id_isTwoArc (n : ℕ) (x : CobBoundary n n) : (CobOne.id n).isTwoArc x :=
  (cobOne_isTwoArc_iff_not_isOneArc (CobOne.id n) x).mpr (cobOne_id_not_isOneArc n x)

theorem cobOne_id_fixedPointFree (n : ℕ) : ∀ x : CobBoundary n n, (CobOne.id n).arc x ≠ x :=
  (cobOne_arcInvolution_fixedPointFree_simp (CobOne.id n)).mpr (cobOne_id_not_isOneArc n)

theorem cobOne_oneArc_isOneArc (k : ℕ) (x : CobBoundary 0 1) : (CobOne.oneArc k).isOneArc x := by
  rw [CobOne.isOneArc_def, CobOne.oneArc_arc, Equiv.Perm.one_apply]

@[scoped simp] theorem cobOne_refl_isOneArc_iff {n m : ℕ} (M : CobOne n m) (x : CobBoundary m n) :
    (CobOne.refl M).isOneArc x ↔ M.isOneArc (Equiv.sumComm (Fin m) (Fin n) x) := by
  rw [CobOne.isOneArc_def, CobOne.isOneArc_def, CobOne.refl_arc_apply]
  exact ⟨fun h ↦ by simpa using congrArg (Equiv.sumComm (Fin m) (Fin n)) h,
    fun h ↦ by rw [h]; rcases x with _ | _ <;> rfl⟩

theorem cobOne_refl_isTwoArc_iff {n m : ℕ} (M : CobOne n m) (x : CobBoundary m n) :
    (CobOne.refl M).isTwoArc x ↔ M.isTwoArc (Equiv.sumComm (Fin m) (Fin n) x) := by
  rw [cobOne_isTwoArc_iff_not_isOneArc, cobOne_isTwoArc_iff_not_isOneArc,
    cobOne_refl_isOneArc_iff]

theorem cobOne_refl_fixedPointFree_iff {n m : ℕ} (M : CobOne n m) :
    (∀ x : CobBoundary m n, ¬ (CobOne.refl M).isOneArc x) ↔
      ∀ y : CobBoundary n m, ¬ M.isOneArc y :=
  ⟨fun h y ↦ by simpa using h (Equiv.sumComm (Fin n) (Fin m) y),
    fun h x ↦ by simpa using h (Equiv.sumComm (Fin m) (Fin n) x)⟩

/-- Shift dot multiplicity on the arc component of `x₀` in `M : CobOne n m` by `k` dots. -/
@[expose] def cobOneAddArcDots {n m : ℕ} (M : CobOne n m) (x₀ : CobBoundary n m) (k : ℕ) :
    CobOne n m where
  arc := M.arc; arc_involutive := M.arc_involutive
  dots x := if x = x₀ ∨ x = M.arc x₀ then M.dots x + k else M.dots x
  dots_arc x := by
    have hor : (M.arc x = x₀ ∨ M.arc x = M.arc x₀) ↔ (x = x₀ ∨ x = M.arc x₀) :=
      ⟨fun h ↦ h.elim (fun e ↦ Or.inr (by rw [← e, M.arc_apply_arc]))
        (fun e ↦ Or.inl (M.arc.injective e)),
        fun h ↦ h.elim (fun e ↦ Or.inr (by rw [e])) (fun e ↦ Or.inl (by rw [e, M.arc_apply_arc]))⟩
    by_cases h : x = x₀ ∨ x = M.arc x₀ <;> simp only [hor, h, ↓reduceIte, M.dots_arc_apply]
  closedIntervals := M.closedIntervals; closedCircles := M.closedCircles

theorem cobOneAddArcDots_def {n m : ℕ} (M : CobOne n m) (x₀ : CobBoundary n m) (k : ℕ) :
    cobOneAddArcDots M x₀ k = ⟨M.arc, M.arc_involutive,
      fun x ↦ if x = x₀ ∨ x = M.arc x₀ then M.dots x + k else M.dots x,
      (cobOneAddArcDots M x₀ k).dots_arc, M.closedIntervals, M.closedCircles⟩ := (rfl)

@[simp] theorem cobOneAddArcDots_arc {n m : ℕ} (M : CobOne n m) (x₀ : CobBoundary n m) (k : ℕ) :
    (cobOneAddArcDots M x₀ k).arc = M.arc := (rfl)

@[simp] theorem cobOneAddArcDots_closedIntervals {n m : ℕ} (M : CobOne n m)
    (x₀ : CobBoundary n m) (k : ℕ) :
    (cobOneAddArcDots M x₀ k).closedIntervals = M.closedIntervals := (rfl)

@[simp] theorem cobOneAddArcDots_closedCircles {n m : ℕ} (M : CobOne n m)
    (x₀ : CobBoundary n m) (k : ℕ) :
    (cobOneAddArcDots M x₀ k).closedCircles = M.closedCircles := (rfl)

@[simp] theorem cobOneAddArcDots_dots_apply {n m : ℕ} (M : CobOne n m)
    (x₀ x : CobBoundary n m) (k : ℕ) :
    (cobOneAddArcDots M x₀ k).dots x =
      if x = x₀ ∨ x = M.arc x₀ then M.dots x + k else M.dots x := (rfl)

theorem cobOneAddArcDots_dots_self {n m : ℕ} (M : CobOne n m) (x₀ : CobBoundary n m) (k : ℕ) :
    (cobOneAddArcDots M x₀ k).dots x₀ = M.dots x₀ + k := by simp

theorem cobOneAddArcDots_dots_arc {n m : ℕ} (M : CobOne n m) (x₀ : CobBoundary n m) (k : ℕ) :
    (cobOneAddArcDots M x₀ k).dots (M.arc x₀) = M.dots x₀ + k := by simp [M.dots_arc_apply]

theorem cobOneAddArcDots_arc_eq {n m : ℕ} (M : CobOne n m) (x₀ : CobBoundary n m) (k : ℕ) :
    cobOneAddArcDots M (M.arc x₀) k = cobOneAddArcDots M x₀ k := by
  ext x <;> simp only [cobOneAddArcDots_arc, cobOneAddArcDots_dots_apply, M.arc_apply_arc,
    cobOneAddArcDots_closedIntervals, cobOneAddArcDots_closedCircles, or_comm]

@[simp] theorem cobOneAddArcDots_zero {n m : ℕ} (M : CobOne n m) (x₀ : CobBoundary n m) :
    cobOneAddArcDots M x₀ 0 = M := by ext x <;> simp

@[simp] theorem cobOneAddArcDots_add {n m : ℕ} (M : CobOne n m) (x₀ : CobBoundary n m)
    (k₁ k₂ : ℕ) :
    cobOneAddArcDots (cobOneAddArcDots M x₀ k₁) x₀ k₂ = cobOneAddArcDots M x₀ (k₁ + k₂) := by
  ext x <;> simp only [cobOneAddArcDots_arc, cobOneAddArcDots_dots_apply,
    cobOneAddArcDots_closedIntervals, cobOneAddArcDots_closedCircles]
  split_ifs <;> ring

theorem cobOne_refl_addArcDots {n m : ℕ} (M : CobOne n m) (x₀ : CobBoundary n m) (k : ℕ) :
    CobOne.refl (cobOneAddArcDots M x₀ k) =
      cobOneAddArcDots (CobOne.refl M) (Equiv.sumComm (Fin n) (Fin m) x₀) k := by
  ext x <;> [rfl; skip; rfl; rfl]
  simp only [CobOne.refl_dots_apply, cobOneAddArcDots_dots_apply, CobOne.refl_arc_apply]
  have hback : Equiv.sumComm (Fin m) (Fin n) (Equiv.sumComm (Fin n) (Fin m) x₀) = x₀ := by
    rcases x₀ with _ | _ <;> rfl
  have hiff (a : CobBoundary n m) :
      Equiv.sumComm (Fin m) (Fin n) x = a ↔ x = Equiv.sumComm (Fin n) (Fin m) a := by
    rcases x with _ | _ <;> rcases a with _ | _ <;> simp [Equiv.sumComm_apply]
  exact if_congr (by rw [hback, hiff x₀, hiff (M.arc x₀)]) rfl rfl

@[simp] theorem cobOneAddArcDots_oneArc (d k : ℕ) :
    cobOneAddArcDots (CobOne.oneArc d) (Sum.inr 0) k = CobOne.oneArc (d + k) := by
  ext x <;>
    [rfl; (cases x with | inl z => exact Fin.elim0 z | inr j => fin_cases j; simp); rfl; rfl]

@[simp] theorem cobOneAddArcDots_twoOneArcs_zero (a₁ a₂ k : ℕ) :
    cobOneAddArcDots (CobOne.twoOneArcs a₁ a₂) (Sum.inr 0) k = CobOne.twoOneArcs (a₁ + k) a₂ := by
  ext x <;>
    [rfl; (cases x with | inl z => exact Fin.elim0 z | inr j => fin_cases j <;> simp); rfl; rfl]

@[simp] theorem cobOneAddArcDots_twoOneArcs_one (a₁ a₂ k : ℕ) :
    cobOneAddArcDots (CobOne.twoOneArcs a₁ a₂) (Sum.inr 1) k = CobOne.twoOneArcs a₁ (a₂ + k) := by
  ext x <;>
    [rfl; (cases x with | inl z => exact Fin.elim0 z | inr j => fin_cases j <;> simp); rfl; rfl]

@[simp] theorem cobOneAddArcDots_dottedCup (b k : ℕ) (x₀ : CobBoundary 0 2) :
    cobOneAddArcDots (CobOne.dottedCup b) x₀ k = CobOne.dottedCup (b + k) := by
  ext x <;> [rfl; (cases x₀ with | inl z => exact Fin.elim0 z | inr j₀ =>
    cases x with | inl z => exact Fin.elim0 z | inr j => fin_cases j₀ <;> fin_cases j <;> simp);
    rfl; rfl]

private lemma trace_zero_two_eq_of_equiv (f g : CobOne 0 2)
    (hci : f.closedIntervals = 0 ∧ g.closedIntervals = 0)
    (hcc : f.closedCircles = 0 ∧ g.closedCircles = 0) (S₁ : TwoInvGluing (Bool ⊕ Bool))
    (e : (Bool ⊕ Bool) ≃ ((Fin 0 ⊕ Fin 2) ⊕ (Fin 0 ⊕ Fin 2)))
    (ha : ∀ v, (CobOne.traceGluing f g).arc (e v) = e (S₁.arc v))
    (hg : ∀ v, (CobOne.traceGluing f g).glue (e v) = e (S₁.glue v))
    (hd : ∀ v, (CobOne.traceGluing f g).dots (e v) = S₁.dots v) :
    CobOne.trace f g = ⟨1, fun _ ↦ rfl, 0, fun _ ↦ rfl, S₁.newIntervals, S₁.newCircles⟩ := by
  apply CobOne.ext_zero
  · dsimp only [CobOne.trace_closedIntervals]
    rw [← TwoInvGluing.newIntervals_eq_of_equiv e ha hg hd, hci.1, hci.2, zero_add, zero_add]
  · dsimp only [CobOne.trace_closedCircles]
    rw [← TwoInvGluing.newCircles_eq_of_equiv e ha hg hd, hcc.1, hcc.2, zero_add, zero_add]

theorem cobOne_trace_dottedCup_dottedCup (b₁ b₂ : ℕ) :
    CobOne.trace (CobOne.dottedCup b₁) (CobOne.dottedCup b₂) =
      ⟨1, fun _ ↦ rfl, 0, fun _ ↦ rfl, 0, Finsupp.single (b₁ + b₂) 1⟩ := by
  let e : (Bool ⊕ Bool) ≃ ((Fin 0 ⊕ Fin 2) ⊕ (Fin 0 ⊕ Fin 2)) :=
    { toFun := Sum.elim (fun b ↦ Sum.inl (Sum.inr (if b then 1 else 0)))
        (fun b ↦ Sum.inr (Sum.inr (if b then 1 else 0)))
      invFun := Sum.elim (Sum.elim Fin.elim0 fun j ↦ Sum.inl (j == 1))
        (Sum.elim Fin.elim0 fun j ↦ Sum.inr (j == 1))
      left_inv := by rintro (c | c) <;> cases c <;> rfl
      right_inv := by rintro ((k | j) | (k | j)) <;>
        [exact Fin.elim0 k; fin_cases j <;> rfl; exact Fin.elim0 k; fin_cases j <;> rfl] }
  simpa using trace_zero_two_eq_of_equiv _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (TwoInvGluing.gluedTwoArcs b₁ b₂) e (by rintro (c | c) <;> cases c <;> rfl)
    (by rintro (c | c) <;> cases c <;> rfl) (by rintro (c | c) <;> cases c <;> rfl)

theorem cobOne_trace_twoOneArcs_twoOneArcs (a₁ a₂ c₁ c₂ : ℕ) :
    CobOne.trace (CobOne.twoOneArcs a₁ a₂) (CobOne.twoOneArcs c₁ c₂) =
      ⟨1, fun _ ↦ rfl, 0, fun _ ↦ rfl,
        Finsupp.single (a₁ + c₁) 1 + Finsupp.single (a₂ + c₂) 1, 0⟩ := by
  let S₀ := TwoInvGluing.sum (TwoInvGluing.gluedOneArcs a₁ c₁) (TwoInvGluing.gluedOneArcs a₂ c₂)
  let e : (Bool ⊕ Bool) ≃ ((Fin 0 ⊕ Fin 2) ⊕ (Fin 0 ⊕ Fin 2)) :=
    { toFun := Sum.elim (fun b ↦ if b then Sum.inr (Sum.inr 0) else Sum.inl (Sum.inr 0))
        (fun b ↦ if b then Sum.inr (Sum.inr 1) else Sum.inl (Sum.inr 1))
      invFun := Sum.elim
        (Sum.elim Fin.elim0 fun j ↦ if j == 0 then Sum.inl false else Sum.inr false)
        (Sum.elim Fin.elim0 fun j ↦ if j == 0 then Sum.inl true else Sum.inr true)
      left_inv := by rintro (c | c) <;> cases c <;> rfl
      right_inv := by rintro ((k | j) | (k | j)) <;>
        [exact Fin.elim0 k; fin_cases j <;> rfl; exact Fin.elim0 k; fin_cases j <;> rfl] }
  simpa [S₀] using trace_zero_two_eq_of_equiv _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ S₀ e
    (by rintro (c | c) <;> cases c <;> rfl) (by rintro (c | c) <;> cases c <;> rfl)
    (by rintro (c | c) <;> cases c <;> rfl)

private theorem evalClosed_prod_add {R : Type*} [CommRing R] (a : ℕ → R) (f₁ f₂ : ℕ →₀ ℕ) :
    (∏ k ∈ (f₁ + f₂).support, (a k) ^ (f₁ + f₂) k) =
      (∏ k ∈ f₁.support, (a k) ^ f₁ k) * (∏ k ∈ f₂.support, (a k) ^ f₂ k) := by
  classical
  have hsub (f : ℕ →₀ ℕ) {s : Finset ℕ} (hs : f.support ⊆ s) :
      (∏ k ∈ f.support, (a k) ^ f k) = ∏ k ∈ s, (a k) ^ f k :=
    Finset.prod_subset hs fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.mp hk, pow_zero]
  rw [hsub (f₁ + f₂) Finsupp.support_add, hsub f₁ Finset.subset_union_left,
    hsub f₂ Finset.subset_union_right, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [Finsupp.add_apply, pow_add]

theorem powerSeriesEval_trace_oneArc_addArcDots {R : Type*} [CommRing R]
    (α : PowerSeriesEval R) (i j k : ℕ) :
    α.evalClosed (CobOne.trace (cobOneAddArcDots (CobOne.oneArc i) (Sum.inr 0) k)
      (CobOne.oneArc j)) = PowerSeries.coeff (i + k + j) α.intervals := by
  rw [cobOneAddArcDots_oneArc, PowerSeriesEval.evalClosed_trace_oneArc]

@[scoped simp] theorem powerSeriesEval_trace_twoOneArcs_dottedCup {R : Type*} [CommRing R]
    (α : PowerSeriesEval R) (a₁ a₂ b : ℕ) :
    α.evalClosed (CobOne.trace (CobOne.twoOneArcs a₁ a₂) (CobOne.dottedCup b)) =
      PowerSeries.coeff (a₁ + a₂ + b) α.intervals := by
  rw [CobOne.trace_twoOneArcs_dottedCup, PowerSeriesEval.evalClosed_def]; simp

@[scoped simp] theorem powerSeriesEval_trace_dottedCup_dottedCup {R : Type*} [CommRing R]
    (α : PowerSeriesEval R) (b₁ b₂ : ℕ) :
    α.evalClosed (CobOne.trace (CobOne.dottedCup b₁) (CobOne.dottedCup b₂)) =
      PowerSeries.coeff (b₁ + b₂) α.circles := by
  rw [cobOne_trace_dottedCup_dottedCup, PowerSeriesEval.evalClosed_def]; simp

@[scoped simp] theorem powerSeriesEval_trace_twoOneArcs_twoOneArcs {R : Type*} [CommRing R]
    (α : PowerSeriesEval R) (a₁ a₂ c₁ c₂ : ℕ) :
    α.evalClosed (CobOne.trace (CobOne.twoOneArcs a₁ a₂) (CobOne.twoOneArcs c₁ c₂)) =
      PowerSeries.coeff (a₁ + c₁) α.intervals * PowerSeries.coeff (a₂ + c₂) α.intervals := by
  rw [cobOne_trace_twoOneArcs_twoOneArcs, PowerSeriesEval.evalClosed_def, evalClosed_prod_add]; simp

/-- Classification of open dotted 1-cobordisms in `CobOne 0 2`. -/
theorem cobOne_zero_two_open_cases (W : CobOne 0 2) (hci : W.closedIntervals = 0)
    (hcc : W.closedCircles = 0) :
    W = CobOne.dottedCup (W.dots (Sum.inr 0)) ∨
      W = CobOne.twoOneArcs (W.dots (Sum.inr 0)) (W.dots (Sum.inr 1)) := by
  rcases h0 : W.arc (Sum.inr 0) with z | j₀; · exact Fin.elim0 z
  fin_cases j₀ <;> dsimp at h0
  · right
    have h1 : W.arc (Sum.inr 1) = Sum.inr 1 := by
      rcases h1' : W.arc (Sum.inr 1) with z | j₁; · exact Fin.elim0 z
      fin_cases j₁
      · exact absurd (W.arc.injective ((by simpa using h1' : W.arc (Sum.inr 1) = Sum.inr 0).trans
          h0.symm)) (by decide)
      · simp
    ext x <;>
      [(cases x with | inl z => exact Fin.elim0 z | inr j => fin_cases j <;> simp [h0, h1]);
       (cases x with | inl z => exact Fin.elim0 z | inr j => fin_cases j <;> rfl);
       exact DFunLike.congr_fun hci x; exact DFunLike.congr_fun hcc x]
  · left
    have h1 : W.arc (Sum.inr 1) = Sum.inr 0 := by rw [← h0, W.arc_apply_arc]
    ext x <;>
      [(cases x with | inl z => exact Fin.elim0 z | inr j => fin_cases j <;> simp [h0, h1]);
       (cases x with | inl z => exact Fin.elim0 z | inr j =>
          fin_cases j <;> [rfl; simpa [h0] using W.dots_arc_apply (Sum.inr 0)]);
       exact DFunLike.congr_fun hci x; exact DFunLike.congr_fun hcc x]

private lemma trace_eq_tensor_closedPart_right {n m : ℕ} (M W : CobOne n m) :
    CobOne.trace M W = CobOne.tensor W.closedPart (CobOne.trace M W.openPart) := by
  rw [CobOne.trace_symm M W, CobOne.trace_symm M W.openPart]
  exact CobOne.ext_zero
    (by change W.closedIntervals + M.closedIntervals +
      (CobOne.traceGluing W.openPart M).newIntervals =
        W.closedIntervals + (0 + M.closedIntervals + (CobOne.traceGluing W.openPart M).newIntervals)
        simp [add_assoc])
    (by change W.closedCircles + M.closedCircles + (CobOne.traceGluing W.openPart M).newCircles =
        W.closedCircles + (0 + M.closedCircles + (CobOne.traceGluing W.openPart M).newCircles)
        simp [add_assoc])

/-- **Neck-cutting relation in `CobAlpha`** under `γ_c = 2 β_{c+1}` and
`β_{c₁+c₂} = β_{c₁+1} β_{c₂} + β_{c₁} β_{c₂+1}`. -/
theorem cobAlpha_neckCutting_zero {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    (hcirc : ∀ c : ℕ, PowerSeries.coeff c α.circles = 2 * PowerSeries.coeff (c + 1) α.intervals)
    (hint : ∀ c₁ c₂ : ℕ, PowerSeries.coeff (c₁ + c₂) α.intervals =
      PowerSeries.coeff (c₁ + 1) α.intervals * PowerSeries.coeff c₂ α.intervals +
        PowerSeries.coeff c₁ α.intervals * PowerSeries.coeff (c₂ + 1) α.intervals) :
    CobAlpha.mk α (CobOne.dottedCup 0) =
      CobAlpha.mk α (CobOne.twoOneArcs 1 0) + CobAlpha.mk α (CobOne.twoOneArcs 0 1) := by
  rw [eq_comm, CobAlpha.mk_def, CobAlpha.mk_def, CobAlpha.mk_def,
    ← Submodule.Quotient.mk_add, Submodule.Quotient.eq, mem_homTraceRadical_iff_single]
  intro W; simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
    homTracePairing_single_single, one_mul]
  rw [trace_eq_tensor_closedPart_right (CobOne.twoOneArcs 1 0) W,
    trace_eq_tensor_closedPart_right (CobOne.twoOneArcs 0 1) W,
    trace_eq_tensor_closedPart_right (CobOne.dottedCup 0) W,
    α.evalClosed_tensor, α.evalClosed_tensor, α.evalClosed_tensor]
  rcases cobOne_zero_two_open_cases W.openPart rfl rfl with hW | hW
  · rw [hW]; simp only [powerSeriesEval_trace_twoOneArcs_dottedCup,
      powerSeriesEval_trace_dottedCup_dottedCup, zero_add, add_zero]
    rw [add_comm 1 (W.openPart.dots (Sum.inr 0)), hcirc (W.openPart.dots (Sum.inr 0))]; ring
  · rw [hW, CobOne.trace_symm (CobOne.dottedCup 0)]
    simp only [powerSeriesEval_trace_twoOneArcs_twoOneArcs,
      powerSeriesEval_trace_twoOneArcs_dottedCup, zero_add, add_zero]
    have ha₀ : 1 + W.openPart.dots (Sum.inr 0) = W.openPart.dots (Sum.inr 0) + 1 := by omega
    have ha₁ : 1 + W.openPart.dots (Sum.inr 1) = W.openPart.dots (Sum.inr 1) + 1 := by omega
    rw [ha₀, ha₁, hint (W.openPart.dots (Sum.inr 0)) (W.openPart.dots (Sum.inr 1))]; ring

/-- Neck-cutting specialization at `PowerSeriesEval.linear 0 1 2 0`. -/
theorem cobAlpha_neckCutting_linear {R : Type*} [CommRing R] :
    let α := PowerSeriesEval.linear (R := R) 0 1 2 0
    CobAlpha.mk α (CobOne.dottedCup 0) =
      CobAlpha.mk α (CobOne.twoOneArcs 1 0) + CobAlpha.mk α (CobOne.twoOneArcs 0 1) ∧
    CobAlpha.mk α (CobOne.dottedCup 1) = CobAlpha.mk α (CobOne.twoOneArcs 1 1) := by
  intro α
  have hβ₀ : PowerSeries.coeff 0 α.intervals = 0 :=
    PowerSeriesEval.linear_intervals_coeff_zero 0 1 2 0
  have hβ₁ : PowerSeries.coeff 1 α.intervals = 1 :=
    PowerSeriesEval.linear_intervals_coeff_one 0 1 2 0
  have hβ : ∀ t ≥ 2, PowerSeries.coeff t α.intervals = 0 :=
    fun _ ht ↦ PowerSeriesEval.linear_intervals_coeff_of_two_le 0 1 2 0 ht
  have hγ : ∀ t ≥ 2, PowerSeries.coeff t α.circles = 0 :=
    fun _ ht ↦ PowerSeriesEval.linear_circles_coeff_of_two_le 0 1 2 0 ht
  refine ⟨cobAlpha_neckCutting_zero α ?_ ?_, ?_⟩
  · rintro (_ | _ | c)
    · simp [α, PowerSeriesEval.linear_circles_coeff_zero, hβ₁]
    · simp [α, PowerSeriesEval.linear_circles_coeff_one, hβ 2 le_rfl]
    · rw [hγ (c + 2) (by omega), hβ (c + 2 + 1) (by omega), mul_zero]
  · rintro (_ | c₁) (_ | c₂)
    · simp [hβ₀, hβ₁]
    · simp [hβ₀, hβ₁, hβ (c₂ + 2) (by omega)]
    · simp [hβ₀, hβ₁, hβ (c₁ + 2) (by omega)]
    · rw [hβ (c₁ + 1 + (c₂ + 1)) (by omega), hβ (c₁ + 1 + 1) (by omega),
        hβ (c₂ + 1 + 1) (by omega)]; ring
  · rw [CobAlpha.mk_def, CobAlpha.mk_def, Submodule.Quotient.eq, mem_homTraceRadical_iff_single]
    intro W; simp only [map_sub, LinearMap.sub_apply, homTracePairing_single_single, one_mul]
    rw [trace_eq_tensor_closedPart_right (CobOne.dottedCup 1) W,
      trace_eq_tensor_closedPart_right (CobOne.twoOneArcs 1 1) W,
      α.evalClosed_tensor, α.evalClosed_tensor]
    rcases cobOne_zero_two_open_cases W.openPart rfl rfl with hW | hW
    · rw [hW]; simp only [powerSeriesEval_trace_dottedCup_dottedCup,
        powerSeriesEval_trace_twoOneArcs_dottedCup]
      rcases W.openPart.dots (Sum.inr 0) with _ | k
      · rw [add_zero, PowerSeriesEval.linear_circles_coeff_one, hβ 2 le_rfl]; ring
      · rw [hγ (1 + (k + 1)) (by omega), hβ (1 + 1 + (k + 1)) (by omega)]; ring
    · rw [hW, CobOne.trace_symm (CobOne.dottedCup 1)]
      simp only [powerSeriesEval_trace_twoOneArcs_dottedCup,
        powerSeriesEval_trace_twoOneArcs_twoOneArcs]
      rcases W.openPart.dots (Sum.inr 0) with _ | k₀ <;>
        rcases W.openPart.dots (Sum.inr 1) with _ | k₁
      · simp [hβ₁]
      · rw [hβ₁, hβ (1 + (k₁ + 1)) (by omega), hβ (0 + (k₁ + 1) + 1) (by omega)]; ring
      · rw [hβ₁, hβ (1 + (k₀ + 1)) (by omega), hβ (k₀ + 1 + 0 + 1) (by omega)]; ring
      · rw [hβ (k₀ + 1 + (k₁ + 1) + 1) (by omega), hβ (1 + (k₀ + 1)) (by omega)]; ring

end CobOneArcInvolution

/-! ### 2. Filtered grid complex and Maslov-graded associated graded complex -/
section FilteredAndAssociatedGraded

private lemma toLinearEquiv_eqToIso_comp {R : Type*} [CommRing R]
    {A₁ B₁ A₂ B₂ : ModuleCat R} (e₁ : A₁ = B₁) (e₂ : A₂ = B₂) (f : B₁ ⟶ B₂) (c : A₁) :
    (eqToIso e₂).toLinearEquiv ((eqToHom e₁ ≫ f ≫ eqToHom e₂.symm) c) =
      f ((eqToIso e₁).toLinearEquiv c) := by subst e₁; subst e₂; rfl

private lemma toLinearEquiv_eqToIso_inclusion {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] {P Q : Submodule R M} (h : P ≤ Q)
    {A B : ModuleCat R} (e₁ : A = ModuleCat.of R P) (e₂ : B = ModuleCat.of R Q) (c : A) :
    ((eqToIso e₂).toLinearEquiv
      ((eqToHom e₁ ≫ ModuleCat.ofHom (Submodule.inclusion h) ≫ eqToHom e₂.symm) c) : M) =
      ((eqToIso e₁).toLinearEquiv c : M) := by subst e₁; subst e₂; rfl

private lemma toLinearEquiv_eqToIso_comp_two {R : Type*} [CommRing R]
    {A A' B₁ B₂ C₁ C₂ : ModuleCat R} (e₁ : A = A') (e₂ : B₁ = B₂) (e₃ : C₁ = C₂)
    (f : A' ⟶ B₂) (g : B₂ ⟶ C₂) (q : A') :
    (eqToIso e₃).toLinearEquiv ((eqToHom e₂ ≫ g ≫ eqToHom e₃.symm)
      ((eqToHom e₁ ≫ f ≫ eqToHom e₂.symm) ((eqToIso e₁).symm.hom q))) = g (f q) := by
  subst e₁; subst e₂; subst e₃; rfl

private lemma square_eqToIso_hom {R : Type*} [CommRing R]
    {X₁ X₂ Y₁ Y₂ B₁ B₂ C₁ C₂ : ModuleCat R}
    (e₁ : X₁ = B₁) (e₂ : X₂ = B₂) (e₃ : Y₁ = C₁) (e₄ : Y₂ = C₂)
    (f : B₁ ⟶ B₂) (g : C₁ ⟶ C₂) (φ₁ : B₁ ≅ C₁) (φ₂ : B₂ ≅ C₂)
    (hsq : f ≫ φ₂.hom = φ₁.hom ≫ g) :
    (eqToHom e₁ ≫ f ≫ eqToHom e₂.symm) ≫ (eqToIso e₂ ≪≫ φ₂ ≪≫ (eqToIso e₄).symm).hom =
      (eqToIso e₁ ≪≫ φ₁ ≪≫ (eqToIso e₃).symm).hom ≫ (eqToHom e₃ ≫ g ≫ eqToHom e₄.symm) := by
  subst e₁; subst e₂; subst e₃; subst e₄; simpa using hsq

theorem gradedFilteredComplex_d_sq_eq_zero {n : ℕ} (G : GridDiagram n) (R : Type*)
    [CommRing R] [CharP R 2] (m : ℤ) :
    (G.gradedFilteredComplex R).d (m + 2) (m + 1) ≫ (G.gradedFilteredComplex R).d (m + 1) m = 0 :=
  HomologicalComplex.d_comp_d (G.gradedFilteredComplex R) (m + 2) (m + 1) m

theorem alexanderFiltrationComplex_d_sq_eq_zero {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] (a m : ℤ) :
    (G.alexanderFiltrationComplex R a).d (m + 2) (m + 1) ≫
      (G.alexanderFiltrationComplex R a).d (m + 1) m = 0 :=
  HomologicalComplex.d_comp_d (G.alexanderFiltrationComplex R a) (m + 2) (m + 1) m

theorem alexanderFiltrationComplexMap_comm_d {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] {a b : ℤ} (hab : a ≤ b) (m : ℤ) :
    (G.alexanderFiltrationComplexMap R hab).f (m + 1) ≫
        (G.alexanderFiltrationComplex R b).d (m + 1) m =
      (G.alexanderFiltrationComplex R a).d (m + 1) m ≫
        (G.alexanderFiltrationComplexMap R hab).f m :=
  (G.alexanderFiltrationComplexMap R hab).comm (m + 1) m

theorem alexanderFiltrationComplexι_comm_d {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] (a m : ℤ) :
    (G.alexanderFiltrationComplexι R a).f (m + 1) ≫ (G.1.gradedFilteredComplex R).d (m + 1) m =
      (G.alexanderFiltrationComplex R a).d (m + 1) m ≫ (G.alexanderFiltrationComplexι R a).f m :=
  (G.alexanderFiltrationComplexι R a).comm (m + 1) m

theorem alexanderFiltrationComplexMap_homologyMap_comp {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (m : ℤ) :
    HomologicalComplex.homologyMap (G.alexanderFiltrationComplexMap R hab) m ≫
        HomologicalComplex.homologyMap (G.alexanderFiltrationComplexMap R hbc) m =
      HomologicalComplex.homologyMap (G.alexanderFiltrationComplexMap R (hab.trans hbc)) m := by
  rw [← HomologicalComplex.homologyMap_comp, G.alexanderFiltrationComplexMap_comp]

/-- Linear equivalence from `(G.gradedFilteredComplex R).X m` to `G.maslovChainMinusPiece R m`. -/
def gradedFilteredChainEquiv {n : ℕ} (G : GridDiagram n) (R : Type*) [CommRing R] [CharP R 2]
    (m : ℤ) : (G.gradedFilteredComplex R).X m ≃ₗ[R] G.maslovChainMinusPiece R m :=
  (eqToIso (G.gradedFilteredComplex_X R m)).toLinearEquiv

theorem gradedFilteredChainEquiv_def {n : ℕ} (G : GridDiagram n) (R : Type*)
    [CommRing R] [CharP R 2] (m : ℤ) :
    gradedFilteredChainEquiv G R m = (eqToIso (G.gradedFilteredComplex_X R m)).toLinearEquiv :=
      (rfl)

theorem gradedFilteredChainEquiv_d {n : ℕ} (G : GridDiagram n) (R : Type*) [CommRing R] [CharP R 2]
    (m : ℤ) (c : (G.gradedFilteredComplex R).X (m + 1)) :
    gradedFilteredChainEquiv G R m ((G.gradedFilteredComplex R).d (m + 1) m c) =
      G.gradedFilteredDifferential R m (gradedFilteredChainEquiv G R (m + 1) c) := by
  rw [gradedFilteredChainEquiv_def, gradedFilteredChainEquiv_def, G.gradedFilteredComplex_d]
  exact toLinearEquiv_eqToIso_comp _ _ _ c

/-- Equivalence between `(G.alexanderFiltrationComplex R a).X m` and the filtered piece. -/
def alexanderFiltrationChainEquiv {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*)
    [CommRing R] [CharP R 2] (a m : ℤ) :
    (G.alexanderFiltrationComplex R a).X m ≃ₗ[R] G.alexanderFilteredChainPiece R a m :=
  (eqToIso (G.alexanderFiltrationComplex_X R a m)).toLinearEquiv

theorem alexanderFiltrationChainEquiv_def {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*)
    [CommRing R] [CharP R 2] (a m : ℤ) :
    alexanderFiltrationChainEquiv G R a m =
      (eqToIso (G.alexanderFiltrationComplex_X R a m)).toLinearEquiv := (rfl)

theorem alexanderFiltrationChainEquiv_d {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*)
    [CommRing R] [CharP R 2] (a m : ℤ) (c : (G.alexanderFiltrationComplex R a).X (m + 1)) :
    alexanderFiltrationChainEquiv G R a m ((G.alexanderFiltrationComplex R a).d (m + 1) m c) =
      G.alexanderFilteredDifferential R a m (alexanderFiltrationChainEquiv G R a (m + 1) c) := by
  rw [alexanderFiltrationChainEquiv_def, alexanderFiltrationChainEquiv_def,
    G.alexanderFiltrationComplex_d]
  exact toLinearEquiv_eqToIso_comp _ _ _ c

theorem coe_gradedFilteredChainEquiv_ι {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*)
    [CommRing R] [CharP R 2] (a m : ℤ) (c : (G.alexanderFiltrationComplex R a).X m) :
    (gradedFilteredChainEquiv G.1 R m ((G.alexanderFiltrationComplexι R a).f m c) :
        GridChainMinus R n) =
      (alexanderFiltrationChainEquiv G R a m c : GridChainMinus R n) := by
  rw [gradedFilteredChainEquiv_def, alexanderFiltrationChainEquiv_def,
    G.alexanderFiltrationComplexι_f]
  exact toLinearEquiv_eqToIso_inclusion _ _ _ c

theorem unblockedDifferential_mem_maslovChainMinusPiece {n : ℕ} (G : GridDiagram n) (R : Type*)
    [CommSemiring R] {m : ℤ} {c : GridChainMinus R n} (hc : c ∈ G.maslovChainMinusPiece R m) :
    G.unblockedDifferential R c ∈ G.maslovChainMinusPiece R (m - 1) := by
  rw [GridDiagram.mem_maslovChainMinusPiece] at hc ⊢
  intro y; rw [GridDiagram.unblockedDifferential_apply_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun x _ ↦ ?_
  convert (hc x).mul (G.isWeightedHomogeneous_unblockedCoefficient R x y) using 1; ring

/-- Maslov-degree `m`, Alexander-degree `a` associated graded piece `F_{a,m} / F_{a-1,m}`. -/
abbrev maslovAlexanderGradedPiece {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*) [CommRing R]
    (a m : ℤ) : Type _ :=
  G.alexanderFilteredChainPiece R a m ⧸
    (G.alexanderFilteredChainPiece R (a - 1) m).comap
      (G.alexanderFilteredChainPiece R a m).subtype

theorem bigraded_le_alexanderFilteredChainPiece {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] (a m : ℤ) :
    G.bigradedChainMinusPiece R (m, a) ≤ G.alexanderFilteredChainPiece R a m := fun _ hx ↦
  G.mem_alexanderFilteredChainPiece.mpr
    ⟨G.bigradedChainMinusPiece_le_maslovChainMinusPiece R (m, a) hx,
      G.alexanderChainMinusPiece_le_alexanderFiltration R a
        (G.bigradedChainMinusPiece_le_alexanderChainMinusPiece R m a hx)⟩

private theorem decompose_alexander_mem_bigraded {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] {a m : ℤ} (c : G.alexanderFilteredChainPiece R a m) :
    (DirectSum.decompose (G.alexanderChainMinusGrading R).piece (c : GridChainMinus R n) a :
      GridChainMinus R n) ∈ G.bigradedChainMinusPiece R (m, a) := by
  rw [OddComponentGridDiagram.mem_bigradedChainMinusPiece]
  intro x e he
  have hcoeff := MvPolynomial.mem_support_iff.mp he
  rw [OddComponentGridDiagram.coeff_decompose_alexanderChainMinusGrading] at hcoeff
  by_cases ha : G.alexanderℤ x - (e.degree : ℤ) = a
  · simp only [ha, ↓reduceIte] at hcoeff
    have hm := (GridDiagram.mem_maslovChainMinusPiece_iff_forall_mem_support.mp
      (G.mem_alexanderFilteredChainPiece.mp c.property).1) x e
      (MvPolynomial.mem_support_iff.mpr hcoeff)
    exact Prod.ext (by simp only [OddComponentGridDiagram.monomialBidegree_fst, hm])
      (by simp only [OddComponentGridDiagram.monomialBidegree_snd, ha])
  · simp [ha] at hcoeff

private theorem sub_decompose_alexander_mem_filtered {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] {a m : ℤ} (c : G.alexanderFilteredChainPiece R a m) :
    (c : GridChainMinus R n) -
      DirectSum.decompose (G.alexanderChainMinusGrading R).piece (c : GridChainMinus R n) a ∈
        G.alexanderFilteredChainPiece R (a - 1) m := by
  rw [G.mem_alexanderFilteredChainPiece]
  refine ⟨(G.1.maslovChainMinusPiece R m).sub_mem
    (G.mem_alexanderFilteredChainPiece.mp c.property).1
    (G.bigradedChainMinusPiece_le_maslovChainMinusPiece R (m, a)
      (decompose_alexander_mem_bigraded G R c)), ?_⟩
  rw [OddComponentGridDiagram.mem_alexanderFiltration]; intro x e he
  rw [Finsupp.sub_apply, MvPolynomial.mem_support_iff, coeff_sub,
    OddComponentGridDiagram.coeff_decompose_alexanderChainMinusGrading] at he
  by_cases ha : G.alexanderℤ x - (e.degree : ℤ) = a
  · simp [ha] at he
  · have hc := (OddComponentGridDiagram.mem_alexanderFiltration.mp
      (G.mem_alexanderFilteredChainPiece.mp c.property).2) x e
      (MvPolynomial.mem_support_iff.mpr (by simpa [ha] using he))
    omega

private def maslovHomogeneousToGraded {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*)
    [CommRing R] (a m : ℤ) :
    G.bigradedChainMinusPiece R (m, a) →ₗ[R] maslovAlexanderGradedPiece G R a m :=
  ((G.alexanderFilteredChainPiece R (a - 1) m).comap
      (G.alexanderFilteredChainPiece R a m).subtype).mkQ ∘ₗ
    Submodule.inclusion (bigraded_le_alexanderFilteredChainPiece G R a m)

private theorem maslovHomogeneousToGraded_bijective {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] (a m : ℤ) :
    Function.Bijective (maslovHomogeneousToGraded G R a m) := by
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
    rw [LinearMap.mem_ker] at hc
    change Submodule.Quotient.mk _ = (0 : maslovAlexanderGradedPiece G R a m) at hc
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hc
    apply Subtype.ext; ext x e
    simp only [ZeroMemClass.coe_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_zero]
    by_contra hne
    have he := MvPolynomial.mem_support_iff.mpr hne
    have h₁ := congrArg Prod.snd (G.mem_bigradedChainMinusPiece.mp c.property x e he)
    simp only [OddComponentGridDiagram.monomialBidegree_snd] at h₁
    have h₂ := (OddComponentGridDiagram.mem_alexanderFiltration.mp
      (G.mem_alexanderFilteredChainPiece.mp hc).2) x e he
    omega
  · intro q; induction q using Submodule.Quotient.induction_on with
    | H c =>
      refine ⟨⟨DirectSum.decompose (G.alexanderChainMinusGrading R).piece c a,
        decompose_alexander_mem_bigraded G R c⟩, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk c
      rw [Submodule.Quotient.eq, Submodule.mem_comap]
      simpa only [Submodule.coe_sub, Submodule.coe_subtype, Submodule.coe_inclusion, neg_sub] using
        (G.alexanderFilteredChainPiece R (a - 1) m).neg_mem
          (sub_decompose_alexander_mem_filtered G R c)

/-- Isomorphism identifying `F_{a,m} / F_{a-1,m}` with `G.bigradedChainMinusPiece R (m, a)`. -/
def maslovAlexanderGradedEquiv {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*) [CommRing R]
    (a m : ℤ) : maslovAlexanderGradedPiece G R a m ≃ₗ[R] G.bigradedChainMinusPiece R (m, a) :=
  (LinearEquiv.ofBijective (maslovHomogeneousToGraded G R a m)
    (maslovHomogeneousToGraded_bijective G R a m)).symm

@[simp] theorem maslovAlexanderGradedEquiv_symm_apply {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] (a m : ℤ) (c : G.bigradedChainMinusPiece R (m, a)) :
    (maslovAlexanderGradedEquiv G R a m).symm c =
      Submodule.Quotient.mk ⟨c, bigraded_le_alexanderFilteredChainPiece G R a m c.property⟩ :=
  (rfl)

@[simp] theorem maslovAlexanderGradedEquiv_apply_mk {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] (a m : ℤ) (c : G.bigradedChainMinusPiece R (m, a)) :
    maslovAlexanderGradedEquiv G R a m
      (Submodule.Quotient.mk ⟨c, bigraded_le_alexanderFilteredChainPiece G R a m c.property⟩) = c :=
  (maslovAlexanderGradedEquiv G R a m).apply_symm_apply c

theorem coe_maslovAlexanderGradedEquiv_mk {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] (a m : ℤ) (c : G.alexanderFilteredChainPiece R a m) :
    (maslovAlexanderGradedEquiv G R a m (Submodule.Quotient.mk c) : GridChainMinus R n) =
      DirectSum.decompose (G.alexanderChainMinusGrading R).piece (c : GridChainMinus R n) a := by
  have h : maslovAlexanderGradedEquiv G R a m (Submodule.Quotient.mk c) =
      ⟨DirectSum.decompose (G.alexanderChainMinusGrading R).piece (c : GridChainMinus R n) a,
        decompose_alexander_mem_bigraded G R c⟩ := by
    apply (maslovAlexanderGradedEquiv G R a m).symm.injective
    rw [LinearEquiv.symm_apply_apply, maslovAlexanderGradedEquiv_symm_apply, Submodule.Quotient.eq,
      Submodule.mem_comap]
    simpa only [Submodule.coe_sub, Submodule.coe_subtype] using
      sub_decompose_alexander_mem_filtered G R c
  rw [h]

/-- Induced differential from `maslovAlexanderGradedPiece (m + 1)` to degree `m`. -/
def maslovAlexanderGradedDifferential {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*)
    [CommRing R] (a m : ℤ) :
    maslovAlexanderGradedPiece G R a (m + 1) →ₗ[R] maslovAlexanderGradedPiece G R a m :=
  Submodule.mapQ
    ((G.alexanderFilteredChainPiece R (a - 1) (m + 1)).comap
      (G.alexanderFilteredChainPiece R a (m + 1)).subtype)
    ((G.alexanderFilteredChainPiece R (a - 1) m).comap
      (G.alexanderFilteredChainPiece R a m).subtype)
    (G.alexanderFilteredDifferential R a m) fun c hc ↦ by
      simp only [Submodule.mem_comap, Submodule.coe_subtype, G.mem_alexanderFilteredChainPiece,
        G.coe_alexanderFilteredDifferential] at hc ⊢
      exact ⟨by simpa using G.1.filteredDifferential_mem_maslovChainMinusPiece R hc.1,
        G.filteredDifferential_mem_alexanderFiltration R hc.2⟩

@[simp] theorem maslovAlexanderGradedDifferential_mk {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] (a m : ℤ) (c : G.alexanderFilteredChainPiece R a (m + 1)) :
    maslovAlexanderGradedDifferential G R a m (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (G.alexanderFilteredDifferential R a m c) := (rfl)

private lemma filteredDiff_sub_unblockedDiff_mem_piece {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] {a m : ℤ} {c : GridChainMinus R n}
    (hc : c ∈ G.1.maslovChainMinusPiece R (m + 1) ∧ c ∈ G.alexanderFiltration R a) :
    G.1.filteredDifferential R c - G.1.unblockedDifferential R c ∈
      G.alexanderFilteredChainPiece R (a - 1) m :=
  G.mem_alexanderFilteredChainPiece.mpr
    ⟨(G.1.maslovChainMinusPiece R m).sub_mem
      (by simpa using G.1.filteredDifferential_mem_maslovChainMinusPiece R hc.1)
      (by simpa using unblockedDifferential_mem_maslovChainMinusPiece G.1 R hc.1),
      G.filteredDifferential_sub_unblockedDifferential_mem_alexanderFiltration R hc.2⟩

@[simp] theorem maslovAlexanderGradedEquiv_differential {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] (a m : ℤ) (q : maslovAlexanderGradedPiece G R a (m + 1)) :
    maslovAlexanderGradedEquiv G R a m (maslovAlexanderGradedDifferential G R a m q) =
      G.gradedUnblockedDifferential R a m (maslovAlexanderGradedEquiv G R a (m + 1) q) := by
  obtain ⟨c, rfl⟩ := (maslovAlexanderGradedEquiv G R a (m + 1)).symm.surjective q
  apply (maslovAlexanderGradedEquiv G R a m).symm.injective
  simp only [LinearEquiv.symm_apply_apply, maslovAlexanderGradedEquiv_symm_apply,
    maslovAlexanderGradedDifferential_mk, maslovAlexanderGradedEquiv_apply_mk]
  rw [Submodule.Quotient.eq, Submodule.mem_comap]
  simp only [Submodule.coe_sub, Submodule.coe_subtype, G.coe_alexanderFilteredDifferential,
    G.coe_gradedUnblockedDifferential]
  exact filteredDiff_sub_unblockedDiff_mem_piece G R
    ⟨G.bigradedChainMinusPiece_le_maslovChainMinusPiece R (m + 1, a) c.property,
      G.alexanderChainMinusPiece_le_alexanderFiltration R a
        (G.bigradedChainMinusPiece_le_alexanderChainMinusPiece R (m + 1) a c.property)⟩

theorem maslovAlexanderGradedDifferential_comp_eq_zero {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] (a m : ℤ) :
    (maslovAlexanderGradedDifferential G R a m).comp
      (maslovAlexanderGradedDifferential G R a (m + 1)) = 0 := by
  ext q; apply (maslovAlexanderGradedEquiv G R a m).injective
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
    maslovAlexanderGradedEquiv_differential]
  exact LinearMap.congr_fun (G.gradedUnblockedDifferential_comp_eq_zero R a m) _

/-- The Maslov-graded associated graded chain complex `F_a / F_{a-1}` at Alexander level `a`. -/
def alexanderAssociatedGradedComplex {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*)
    [CommRing R] [CharP R 2] (a : ℤ) : ChainComplex (ModuleCat R) ℤ :=
  ChainComplex.of (fun m ↦ ModuleCat.of R (maslovAlexanderGradedPiece G R a m))
    (fun m ↦ ModuleCat.ofHom (maslovAlexanderGradedDifferential G R a m)) fun m ↦ by
      rw [← ModuleCat.ofHom_comp, maslovAlexanderGradedDifferential_comp_eq_zero,
        ModuleCat.ofHom_zero]

@[simp] theorem alexanderAssociatedGradedComplex_X {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] (a m : ℤ) :
    (alexanderAssociatedGradedComplex G R a).X m =
      ModuleCat.of R (maslovAlexanderGradedPiece G R a m) := (rfl)

@[simp] theorem alexanderAssociatedGradedComplex_d {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] (a m : ℤ) :
    (alexanderAssociatedGradedComplex G R a).d (m + 1) m =
      eqToHom (alexanderAssociatedGradedComplex_X G R a (m + 1)) ≫
        ModuleCat.ofHom (maslovAlexanderGradedDifferential G R a m) ≫
          eqToHom (alexanderAssociatedGradedComplex_X G R a m).symm := by
  simp only [alexanderAssociatedGradedComplex, ChainComplex.of_d]; rfl

/-- Canonical `ChainComplex` isomorphism `alexanderAssociatedGradedComplex G R a ≅
G.gradedUnblockedComplex R a`. -/
def alexanderAssociatedGradedComplexIso {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*)
    [CommRing R] [CharP R 2] (a : ℤ) :
    alexanderAssociatedGradedComplex G R a ≅ G.gradedUnblockedComplex R a :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m ↦ (eqToIso (alexanderAssociatedGradedComplex_X G R a m)) ≪≫
      (maslovAlexanderGradedEquiv G R a m).toModuleIso ≪≫
      (eqToIso (G.gradedUnblockedComplex_X R a m)).symm)
    fun _ n hmn ↦ by
      cases hmn; rw [alexanderAssociatedGradedComplex_d, G.gradedUnblockedComplex_d]
      exact (square_eqToIso_hom (alexanderAssociatedGradedComplex_X G R a (n + 1))
        (alexanderAssociatedGradedComplex_X G R a n) (G.gradedUnblockedComplex_X R a (n + 1))
        (G.gradedUnblockedComplex_X R a n)
        (ModuleCat.ofHom (maslovAlexanderGradedDifferential G R a n))
        (ModuleCat.ofHom (G.gradedUnblockedDifferential R a n))
        (maslovAlexanderGradedEquiv G R a (n + 1)).toModuleIso
        (maslovAlexanderGradedEquiv G R a n).toModuleIso
        (ModuleCat.hom_ext (LinearMap.ext fun q ↦ by
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
            LinearEquiv.toModuleIso_hom, LinearEquiv.coe_coe]
          exact maslovAlexanderGradedEquiv_differential G R a n q))).symm

theorem alexanderAssociatedGradedComplexIso_hom_f {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] (a m : ℤ) :
    (alexanderAssociatedGradedComplexIso G R a).hom.f m =
      eqToHom (alexanderAssociatedGradedComplex_X G R a m) ≫
        (maslovAlexanderGradedEquiv G R a m).toModuleIso.hom ≫
        eqToHom (G.gradedUnblockedComplex_X R a m).symm := (rfl)

/-- Canonical map from `maslovAlexanderGradedPiece G R a m` to `alexanderFiltrationGradedPiece`. -/
def maslovAlexanderGradedToTotal {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*)
    [CommRing R] (a m : ℤ) :
    maslovAlexanderGradedPiece G R a m →ₗ[R] G.alexanderFiltrationGradedPiece R a :=
  let incl : G.alexanderFilteredChainPiece R a m →ₗ[R] G.alexanderFiltration R a :=
    { toFun := fun c ↦ ⟨(c : GridChainMinus R n), (G.mem_alexanderFilteredChainPiece.mp c.2).2⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  ((G.alexanderFilteredChainPiece R (a - 1) m).comap
    (G.alexanderFilteredChainPiece R a m).subtype).liftQ
    ((((G.alexanderFiltration R (a - 1)).comap
        (G.alexanderFiltration R a).subtype).mkQ.restrictScalars R) ∘ₗ incl)
    fun c hc ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      exact (G.mem_alexanderFilteredChainPiece.mp (Submodule.mem_comap.mp hc)).2

@[simp] theorem maslovAlexanderGradedToTotal_mk {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*)
    [CommRing R] (a m : ℤ) (c : G.alexanderFilteredChainPiece R a m) :
    maslovAlexanderGradedToTotal G R a m (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk
        ⟨(c : GridChainMinus R n), (G.mem_alexanderFilteredChainPiece.mp c.property).2⟩ := by
  rw [maslovAlexanderGradedToTotal, Submodule.liftQ_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, Submodule.mkQ_apply]; rfl

theorem maslovAlexanderGradedToTotal_differential {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] (a m : ℤ) (q : maslovAlexanderGradedPiece G R a (m + 1)) :
    maslovAlexanderGradedToTotal G R a m (maslovAlexanderGradedDifferential G R a m q) =
      G.alexanderFiltrationGradedDifferential R a
        (maslovAlexanderGradedToTotal G R a (m + 1) q) := by
  induction q using Submodule.Quotient.induction_on with
  | H c =>
    rw [maslovAlexanderGradedDifferential_mk, maslovAlexanderGradedToTotal_mk,
      maslovAlexanderGradedToTotal_mk, G.alexanderFiltrationGradedDifferential_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (G.coe_alexanderFilteredDifferential R a m c))

theorem coe_alexanderFiltrationGradedEquiv_maslovToTotal {n : ℕ}
    (G : OddComponentGridDiagram n) (R : Type*) [CommRing R] (a m : ℤ)
    (q : maslovAlexanderGradedPiece G R a m) :
    (G.alexanderFiltrationGradedEquiv R a (maslovAlexanderGradedToTotal G R a m q) :
        GridChainMinus R n) =
      (maslovAlexanderGradedEquiv G R a m q : GridChainMinus R n) := by
  induction q using Submodule.Quotient.induction_on with
  | H c => rw [maslovAlexanderGradedToTotal_mk, G.coe_alexanderFiltrationGradedEquiv_mk,
      coe_maslovAlexanderGradedEquiv_mk]

/-- **Main filtered-to-associated-graded differential bridge**: identifies the induced differential
on `F_{a,m+1}/F_{a-1,m+1}` with `G.1.unblockedDifferential R`, modulo
`G.alexanderFilteredChainPiece R (a - 1) m`. -/
theorem gradedFilteredComplex_associatedGraded_diff {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] (a m : ℤ)
    (c : (G.alexanderFiltrationComplex R a).X (m + 1)) :
    let c₀ : G.alexanderFilteredChainPiece R a (m + 1) :=
      alexanderFiltrationChainEquiv G R a (m + 1) c
    let dFilt : GridChainMinus R n :=
      (gradedFilteredChainEquiv G.1 R m ((G.1.gradedFilteredComplex R).d (m + 1) m
        ((G.alexanderFiltrationComplexι R a).f (m + 1) c)) : GridChainMinus R n)
    let cGr : G.bigradedChainMinusPiece R (m + 1, a) :=
      maslovAlexanderGradedEquiv G R a (m + 1) (Submodule.Quotient.mk c₀)
    (maslovAlexanderGradedEquiv G R a m
      (maslovAlexanderGradedDifferential G R a m (Submodule.Quotient.mk c₀)) :
        GridChainMinus R n) = G.1.unblockedDifferential R (cGr : GridChainMinus R n) ∧
    dFilt - G.1.unblockedDifferential R (c₀ : GridChainMinus R n) ∈
      G.alexanderFilteredChainPiece R (a - 1) m := by
  intro c₀ dFilt cGr; refine ⟨?_, ?_⟩
  · simpa only [OddComponentGridDiagram.coe_gradedUnblockedDifferential] using congrArg Subtype.val
      (maslovAlexanderGradedEquiv_differential G R a m (Submodule.Quotient.mk c₀))
  · have hdFilt : dFilt = G.1.filteredDifferential R (c₀ : GridChainMinus R n) := by
      change (gradedFilteredChainEquiv G.1 R m ((G.1.gradedFilteredComplex R).d (m + 1) m
        ((G.alexanderFiltrationComplexι R a).f (m + 1) c)) : GridChainMinus R n) = _
      rw [gradedFilteredChainEquiv_d, GridDiagram.coe_gradedFilteredDifferential,
        coe_gradedFilteredChainEquiv_ι]
    rw [hdFilt]
    exact filteredDiff_sub_unblockedDiff_mem_piece G R
      (G.mem_alexanderFilteredChainPiece.mp c₀.property)

/-- Quotient chain map `F_a ⟶ F_a / F_{a-1}`. -/
def alexanderFiltrationQuotientMap {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*)
    [CommRing R] [CharP R 2] (a : ℤ) :
    G.alexanderFiltrationComplex R a ⟶ alexanderAssociatedGradedComplex G R a :=
  ChainComplex.ofHom
    (fun m ↦ eqToHom (G.alexanderFiltrationComplex_X R a m) ≫
      ModuleCat.ofHom (((G.alexanderFilteredChainPiece R (a - 1) m).comap
        (G.alexanderFilteredChainPiece R a m).subtype).mkQ) ≫
      eqToHom (alexanderAssociatedGradedComplex_X G R a m).symm)
    fun m ↦ by
      simp only [G.alexanderFiltrationComplex_d, alexanderAssociatedGradedComplex_d,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]; congr 1

theorem alexanderFiltrationQuotientMap_f {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*)
    [CommRing R] [CharP R 2] (a m : ℤ) :
    (alexanderFiltrationQuotientMap G R a).f m =
      eqToHom (G.alexanderFiltrationComplex_X R a m) ≫
        ModuleCat.ofHom (((G.alexanderFilteredChainPiece R (a - 1) m).comap
          (G.alexanderFilteredChainPiece R a m).subtype).mkQ) ≫
        eqToHom (alexanderAssociatedGradedComplex_X G R a m).symm := (rfl)

private lemma quotient_comp_inclusion_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {P Q : Submodule R M} (h : P ≤ Q) {A B B' : ModuleCat R}
    (e₁ : A = ModuleCat.of R P) (e₂ : B = ModuleCat.of R Q)
    (e₃ : B' = ModuleCat.of R (Q ⧸ P.comap Q.subtype)) (x : A) :
    (eqToIso e₃).toLinearEquiv
      ((eqToHom e₂ ≫ ModuleCat.ofHom ((P.comap Q.subtype).mkQ) ≫ eqToHom e₃.symm)
        ((eqToHom e₁ ≫ ModuleCat.ofHom (Submodule.inclusion h) ≫ eqToHom e₂.symm) x)) = 0 := by
  subst e₁; subst e₂; subst e₃
  change Submodule.Quotient.mk (Submodule.inclusion h x) = 0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]; exact x.2

private lemma inclusion_preimage_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {P Q : Submodule R M} (h : P ≤ Q) {A B : ModuleCat R} (e₁ : A = ModuleCat.of R P)
    (e₂ : B = ModuleCat.of R Q) (y : B) (hy : ((eqToIso e₂).toLinearEquiv y : M) ∈ P) :
    (eqToHom e₁ ≫ ModuleCat.ofHom (Submodule.inclusion h) ≫ eqToHom e₂.symm)
      ((eqToIso e₁).symm.hom ⟨((eqToIso e₂).toLinearEquiv y : M), hy⟩) = y := by
  subst e₁; subst e₂; exact Subtype.ext rfl

/-- Degreewise short exactness of `0 ⟶ F_{a-1} ⟶ F_a ⟶ F_a / F_{a-1} ⟶ 0`. -/
theorem alexanderFiltration_shortExact {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*)
    [CommRing R] [CharP R 2] (a : ℤ) :
    (ShortComplex.mk (G.alexanderFiltrationComplexMap R (show a - 1 ≤ a by omega))
      (alexanderFiltrationQuotientMap G R a) (by
        ext m c; simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f,
          ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
        rw [G.alexanderFiltrationComplexMap_f, alexanderFiltrationQuotientMap_f]
        exact (eqToIso (alexanderAssociatedGradedComplex_X G R a m)).toLinearEquiv.injective
          (by rw [map_zero]; exact quotient_comp_inclusion_eq_zero _ _ _ _ c))).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (HomologicalComplex.mono_of_mono_f _ fun _ ↦ inferInstance)
    (HomologicalComplex.epi_of_epi_f _ fun m ↦ ?_)
  · refine HomologicalComplex.exact_of_degreewise_exact _ fun m ↦ ?_
    rw [ShortComplex.moduleCat_exact_iff]; intro c hc
    have h0 := congrArg (eqToIso (alexanderAssociatedGradedComplex_X G R a m)).toLinearEquiv hc
    rw [map_zero] at h0
    change (eqToIso (alexanderAssociatedGradedComplex_X G R a m)).toLinearEquiv
      ((alexanderFiltrationQuotientMap G R a).f m c) = 0 at h0
    rw [alexanderFiltrationQuotientMap_f, toLinearEquiv_eqToIso_comp] at h0
    have hc' : ((eqToIso (G.alexanderFiltrationComplex_X R a m)).toLinearEquiv c :
        GridChainMinus R n) ∈ G.alexanderFilteredChainPiece R (a - 1) m := by
      have hmk : Submodule.Quotient.mk
          ((eqToIso (G.alexanderFiltrationComplex_X R a m)).toLinearEquiv c) =
          (0 : maslovAlexanderGradedPiece G R a m) := h0
      rwa [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hmk
    refine ⟨(eqToIso (G.alexanderFiltrationComplex_X R (a - 1) m)).symm.hom ⟨_, hc'⟩, ?_⟩
    change (G.alexanderFiltrationComplexMap R _).f m _ = c; rw [G.alexanderFiltrationComplexMap_f]
    exact inclusion_preimage_eq (G.alexanderFilteredChainPiece_mono R m (by omega)) _ _ c hc'
  · change Epi (eqToHom _ ≫ ModuleCat.ofHom (((G.alexanderFilteredChainPiece R (a - 1) m).comap
      (G.alexanderFilteredChainPiece R a m).subtype).mkQ) ≫ eqToHom _)
    have : Epi (ModuleCat.ofHom (((G.alexanderFilteredChainPiece R (a - 1) m).comap
        (G.alexanderFilteredChainPiece R a m).subtype).mkQ)) :=
      (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
    infer_instance

end FilteredAndAssociatedGraded

/-! ### 3. One-variable specialization (`V_i = 0`) and constant-coefficient reduction -/
section SimplyBlockedSpecializationBridge

private lemma killCompl_unblockedCoefficient_eq {n : ℕ} (G : GridDiagram n) (R : Type*)
    [CommSemiring R] (i : Fin n) (x y : GridState n) :
    MvPolynomial.killCompl (R := R) (f := (Subtype.val : {c : Fin n // c ≠ i} → Fin n))
        Subtype.val_injective (G.unblockedCoefficient R x y) =
      G.simplyBlockedCoefficient R i x y := by
  have h := congrArg (fun c ↦ c y)
    (G.simplyBlockedSpecialization_unblockedDifferentialOnGenerator (R := R) i x)
  simpa only [simplyBlockedSpecialization_apply, GridDiagram.unblockedDifferentialOnGenerator_apply,
    GridDiagram.simplyBlockedDifferentialOnGenerator_apply] using h

/-- **One-variable specialization of the filtered differential matrix coefficient** (`V_i = 0`). -/
@[scoped simp]
theorem filteredCoefficient_unblockedModU_simp {n : ℕ} (G : GridDiagram n) (R : Type*)
    [CommSemiring R] (i : Fin n) (x y : GridState n) :
    MvPolynomial.killCompl (R := R) (f := (Subtype.val : {c : Fin n // c ≠ i} → Fin n))
        Subtype.val_injective (G.filteredCoefficient R x y) =
      G.simplyBlockedCoefficient R i x y +
        ∑ r ∈ (GridRectangleBetween.emptyRectangles x y).filter
            (fun r ↦ ¬ Disjoint r.toGridRectangle.coveredSquares G.XSet ∧
              i ∉ G.OColumns r.toGridRectangle),
          ∏ c ∈ (G.OColumns r.toGridRectangle).subtype (· ≠ i), MvPolynomial.X c := by
  classical
  rw [G.filteredCoefficient_eq_unblockedCoefficient_add R x y, map_add,
    killCompl_unblockedCoefficient_eq, map_sum]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not
    ((GridRectangleBetween.emptyRectangles x y).filter
      fun r ↦ ¬ Disjoint r.toGridRectangle.coveredSquares G.XSet)
    fun r ↦ i ∉ G.OColumns r.toGridRectangle]
  have hzero : ∑ r ∈ ((GridRectangleBetween.emptyRectangles x y).filter
        fun r ↦ ¬ Disjoint r.toGridRectangle.coveredSquares G.XSet).filter
        (fun r ↦ ¬ i ∉ G.OColumns r.toGridRectangle),
      MvPolynomial.killCompl (R := R) (f := Subtype.val) Subtype.val_injective
        (G.OMonomial R r.toGridRectangle) = 0 :=
    Finset.sum_eq_zero fun r hr ↦
      G.killCompl_OMonomial_eq_zero_of_mem R (i := i) (not_not.mp (Finset.mem_filter.mp hr).2)
  rw [hzero, add_zero, Finset.filter_filter]
  exact Finset.sum_congr rfl fun r hr ↦
    G.killCompl_OMonomial_eq_prod_of_notMem R (Finset.mem_filter.mp hr).2.2

theorem simplyBlockedRingHom_filteredCoefficient {n : ℕ} (G : GridDiagram n) (R : Type*)
    [CommSemiring R] (i : Fin n) (x y : GridState n) :
    simplyBlockedRingHom R i (G.filteredCoefficient R x y) =
      G.simplyBlockedCoefficient R i x y +
        ∑ r ∈ (GridRectangleBetween.emptyRectangles x y).filter
            (fun r ↦ ¬ Disjoint r.toGridRectangle.coveredSquares G.XSet ∧
              i ∉ G.OColumns r.toGridRectangle),
          ∏ c ∈ (G.OColumns r.toGridRectangle).subtype (· ≠ i), MvPolynomial.X c := by
  rw [simplyBlockedRingHom_apply, filteredCoefficient_unblockedModU_simp]

theorem killCompl_filteredCoefficient_eq_simplyBlockedCoefficient_of_disjoint {n : ℕ}
    (G : GridDiagram n) (R : Type*) [CommSemiring R] (i : Fin n) {x y : GridState n}
    (hX : ∀ r ∈ GridRectangleBetween.emptyRectangles x y,
      Disjoint r.toGridRectangle.coveredSquares G.XSet) :
    MvPolynomial.killCompl (R := R) (f := (Subtype.val : {c : Fin n // c ≠ i} → Fin n))
        Subtype.val_injective (G.filteredCoefficient R x y) =
      G.simplyBlockedCoefficient R i x y := by
  rw [filteredCoefficient_unblockedModU_simp, Finset.filter_eq_empty_iff.mpr
    fun r hr hc ↦ hc.1 (hX r hr), Finset.sum_empty, add_zero]

theorem killCompl_filteredCoefficient_eq_simplyBlockedCoefficient_of_mem_OColumns {n : ℕ}
    (G : GridDiagram n) (R : Type*) [CommSemiring R] (i : Fin n) {x y : GridState n}
    (hO : ∀ r ∈ GridRectangleBetween.emptyRectangles x y,
      ¬ Disjoint r.toGridRectangle.coveredSquares G.XSet → i ∈ G.OColumns r.toGridRectangle) :
    MvPolynomial.killCompl (R := R) (f := (Subtype.val : {c : Fin n // c ≠ i} → Fin n))
        Subtype.val_injective (G.filteredCoefficient R x y) =
      G.simplyBlockedCoefficient R i x y := by
  rw [filteredCoefficient_unblockedModU_simp, Finset.filter_eq_empty_iff.mpr
    fun r hr hc ↦ hc.2 (hO r hr hc.1), Finset.sum_empty, add_zero]

theorem simplyBlockedSpecialization_alexanderFiltrationGradedEquiv_diff {n : ℕ}
    (G : OddComponentGridDiagram n) (R : Type*) [CommRing R] (i : Fin n) (a : ℤ)
    (q : G.alexanderFiltrationGradedPiece R a) :
    simplyBlockedSpecialization R i ((G.alexanderFiltrationGradedEquiv R a
          (G.alexanderFiltrationGradedDifferential R a q) : G.alexanderChainMinusPiece R a) :
          GridChainMinus R n) =
      G.1.simplyBlockedDifferential R i (simplyBlockedSpecialization R i
        ((G.alexanderFiltrationGradedEquiv R a q : G.alexanderChainMinusPiece R a) :
          GridChainMinus R n)) := by
  rw [G.alexanderFiltrationGradedEquiv_differential]
  exact G.1.simplyBlockedSpecialization_unblockedDifferential R i _

theorem gradedSimplyBlockedSpecialization_maslovAlexanderGradedEquiv_diff {n : ℕ}
    (G : OddComponentGridDiagram n) (R : Type*) [CommRing R] (i : Fin n) (a m : ℤ)
    (q : maslovAlexanderGradedPiece G R a (m + 1)) :
    G.gradedSimplyBlockedSpecialization R i (m, a)
        (maslovAlexanderGradedEquiv G R a m (maslovAlexanderGradedDifferential G R a m q)) =
      G.gradedSimplyBlockedDifferential R i a m (G.gradedSimplyBlockedSpecialization R i (m + 1, a)
          (maslovAlexanderGradedEquiv G R a (m + 1) q)) := by
  rw [maslovAlexanderGradedEquiv_differential]; apply Subtype.ext
  simp only [G.coe_gradedSimplyBlockedSpecialization, G.coe_gradedUnblockedDifferential,
    G.coe_gradedSimplyBlockedDifferential]
  exact G.1.simplyBlockedSpecialization_unblockedDifferential R i _

/-- Epimorphic chain map from `alexanderAssociatedGradedComplex G R a` to
`G.gradedSimplyBlockedComplex R i a`. -/
def alexanderAssociatedGradedToSimplyBlockedMap {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] (i : Fin n) (a : ℤ) :
    alexanderAssociatedGradedComplex G R a ⟶ G.gradedSimplyBlockedComplex R i a :=
  (alexanderAssociatedGradedComplexIso G R a).hom ≫ G.gradedSimplyBlockedSpecializationMap R i a

/-- Componentwise epimorphism of associated-graded to simply-blocked chain maps. -/
instance epi_alexanderAssociatedGradedToSimplyBlockedMap_f {n : ℕ}
    (G : OddComponentGridDiagram n) (R : Type*) [CommRing R] [CharP R 2] (i : Fin n) (a m : ℤ) :
    Epi ((alexanderAssociatedGradedToSimplyBlockedMap G R i a).f m) := by
  rw [alexanderAssociatedGradedToSimplyBlockedMap, HomologicalComplex.comp_f]; infer_instance

theorem alexanderAssociatedGradedToSimplyBlockedMap_f_apply {n : ℕ}
    (G : OddComponentGridDiagram n) (R : Type*) [CommRing R] [CharP R 2] (i : Fin n) (a m : ℤ)
    (q : maslovAlexanderGradedPiece G R a m) :
    (((eqToIso (G.gradedSimplyBlockedComplex_X R i a m)).toLinearEquiv
        ((alexanderAssociatedGradedToSimplyBlockedMap G R i a).f m
          ((eqToIso (alexanderAssociatedGradedComplex_X G R a m)).symm.hom q)) :
      G.bigradedChainHatPiece R i (m, a)) : GridChainHat R n i) =
      simplyBlockedSpecialization R i
        (maslovAlexanderGradedEquiv G R a m q : GridChainMinus R n) := by
  rw [alexanderAssociatedGradedToSimplyBlockedMap, HomologicalComplex.comp_f]
  change ((eqToIso (G.gradedSimplyBlockedComplex_X R i a m)).toLinearEquiv
      ((G.gradedSimplyBlockedSpecializationMap R i a).f m
        ((alexanderAssociatedGradedComplexIso G R a).hom.f m
          ((eqToIso (alexanderAssociatedGradedComplex_X G R a m)).symm.hom q))) :
      GridChainHat R n i) = _
  rw [alexanderAssociatedGradedComplexIso_hom_f, G.gradedSimplyBlockedSpecializationMap_f,
    toLinearEquiv_eqToIso_comp_two _ (G.gradedUnblockedComplex_X R a m) _]
  exact G.coe_gradedSimplyBlockedSpecialization R i (m, a) (maslovAlexanderGradedEquiv G R a m q)

private theorem constantCoeff_killCompl_eq {n : ℕ} {R : Type*} [CommSemiring R] (i : Fin n)
    (p : MvPolynomial (Fin n) R) :
    MvPolynomial.constantCoeff
        (MvPolynomial.killCompl (f := (Subtype.val : {c : Fin n // c ≠ i} → Fin n))
          Subtype.val_injective p) =
      MvPolynomial.constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p c hp =>
    rw [map_mul, map_mul, map_mul, hp]
    by_cases hci : c = i
    · rw [MvPolynomial.killCompl_X_of_notMem_range Subtype.val_injective (by simpa using hci),
        map_zero, MvPolynomial.constantCoeff_X, mul_zero]
    · have hX : (MvPolynomial.X c : MvPolynomial (Fin n) R) =
          MvPolynomial.rename Subtype.val (MvPolynomial.X (⟨c, hci⟩ : {d : Fin n // d ≠ i})) := by
        simp
      rw [hX, MvPolynomial.killCompl_rename_app, MvPolynomial.constantCoeff_X,
        MvPolynomial.constantCoeff_rename, MvPolynomial.constantCoeff_X]

@[scoped simp]
theorem constantCoeff_simplyBlockedCoefficient_eq_fullyBlockedRectangleCount {n : ℕ}
    (G : GridDiagram n) (i : Fin n) (x y : GridState n) :
    MvPolynomial.constantCoeff (G.simplyBlockedCoefficient (ZMod 2) i x y) =
      G.fullyBlockedRectangleCount x y := by
  rw [← killCompl_unblockedCoefficient_eq G (ZMod 2) i x y, constantCoeff_killCompl_eq,
    ← G.fullyBlockedRectangleCount_eq_constantCoeff]

theorem constantCoeff_filteredCoefficient_eq_card {n : ℕ} (G : GridDiagram n) (R : Type*)
    [CommSemiring R] (x y : GridState n) :
    MvPolynomial.constantCoeff (G.filteredCoefficient R x y) =
      ((G.fullyBlockedRectangles x y).card : R) +
        (((GridRectangleBetween.emptyRectangles x y).filter fun r ↦
            ¬ Disjoint r.toGridRectangle.coveredSquares G.XSet ∧
              G.OColumns r.toGridRectangle = ∅).card : R) := by
  classical
  rw [G.filteredCoefficient_eq_unblockedCoefficient_add R x y, map_add,
    G.constantCoeff_unblockedCoefficient_eq_card_fullyBlockedRectangles R x y,
    G.constantCoeff_sum_OMonomial R, Finset.filter_filter]

theorem constantCoeff_filteredCoefficient_eq_fullyBlockedRectangleCount {n : ℕ}
    (G : GridDiagram n) {x y : GridState n}
    (hX : ∀ r ∈ GridRectangleBetween.emptyRectangles x y,
      G.OColumns r.toGridRectangle = ∅ → Disjoint r.toGridRectangle.coveredSquares G.XSet) :
    MvPolynomial.constantCoeff (G.filteredCoefficient (ZMod 2) x y) =
      G.fullyBlockedRectangleCount x y := by
  rw [constantCoeff_filteredCoefficient_eq_card, Finset.filter_eq_empty_iff.mpr
    fun r hr hc ↦ hc.1 (hX r hr hc.2), Finset.card_empty, Nat.cast_zero, add_zero,
    GridDiagram.fullyBlockedRectangleCount_def]

end SimplyBlockedSpecializationBridge

/-! ### 4. Dotted-cobordism `U`-action, dot parity filtration drop, and witnesses -/
section DotActionAndWitnesses

/-- The `U`-action induced on `GridChainMinus R k` by an endpoint `x` of `M : CobOne n m`. -/
def cobOneDotAction {n m k : ℕ} (M : CobOne n m) (x : CobBoundary n m) (R : Type*)
    [CommSemiring R] (i : Fin k) :
    GridChainMinus R k →ₗ[MvPolynomial (Fin k) R] GridChainMinus R k :=
  LinearMap.lsmul (MvPolynomial (Fin k) R) (GridChainMinus R k)
    ((MvPolynomial.X i : MvPolynomial (Fin k) R) ^ M.dots x)

theorem cobOneDotAction_def {n m k : ℕ} (M : CobOne n m) (x : CobBoundary n m) (R : Type*)
    [CommSemiring R] (i : Fin k) :
    cobOneDotAction M x R i = LinearMap.lsmul (MvPolynomial (Fin k) R) (GridChainMinus R k)
      ((MvPolynomial.X i : MvPolynomial (Fin k) R) ^ M.dots x) := (rfl)

@[simp] theorem cobOneDotAction_apply {n m k : ℕ} (M : CobOne n m) (x : CobBoundary n m)
    (R : Type*) [CommSemiring R] (i : Fin k) (c : GridChainMinus R k) :
    cobOneDotAction M x R i c = (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ M.dots x • c := (rfl)

@[simp] theorem cobOneDotAction_arc {n m k : ℕ} (M : CobOne n m) (x : CobBoundary n m)
    (R : Type*) [CommSemiring R] (i : Fin k) :
    cobOneDotAction M (M.arc x) R i = cobOneDotAction M x R i := by
  ext c y; simp [M.dots_arc_apply x]

@[simp] theorem cobOneDotAction_id {n k : ℕ} (x : CobBoundary n n) (R : Type*) [CommSemiring R]
    (i : Fin k) : cobOneDotAction (CobOne.id n) x R i = LinearMap.id := by ext c y; simp

theorem cobOneDotAction_addArcDots {n m k : ℕ} (M : CobOne n m) (x : CobBoundary n m)
    (d : ℕ) (R : Type*) [CommSemiring R] (i : Fin k) (c : GridChainMinus R k) :
    cobOneDotAction (cobOneAddArcDots M x d) x R i c =
      (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ d • cobOneDotAction M x R i c := by
  simp [pow_add, mul_comm, mul_smul]

theorem cobOneDotAction_refl {n m k : ℕ} (M : CobOne n m) (x : CobBoundary m n) (R : Type*)
    [CommSemiring R] (i : Fin k) :
    cobOneDotAction (CobOne.refl M) x R i =
      cobOneDotAction M (Equiv.sumComm (Fin m) (Fin n) x) R i := by
  ext c y; simp [CobOne.refl_dots_apply]

theorem cobOneDotAction_injective {n m k : ℕ} (M : CobOne n m) (x : CobBoundary n m)
    (R : Type*) [CommSemiring R] (i : Fin k) : Function.Injective (cobOneDotAction M x R i) := by
  suffices h : ∀ t : ℕ, Function.Injective fun c : GridChainMinus R k ↦
      (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ t • c from h (M.dots x)
  intro t; induction t with
  | zero => intro c₁ c₂ h; simpa using h
  | succ t ih =>
    intro c₁ c₂ h; dsimp only at h; rw [pow_succ', mul_smul, mul_smul] at h
    exact ih (X_smul_gridChainMinus_injective R i h)

theorem cobOneDotAction_mem_maslovChainMinusPiece {n m k : ℕ} (G : GridDiagram k)
    (M : CobOne n m) (x : CobBoundary n m) (R : Type*) [CommSemiring R] (i : Fin k)
    {d : ℤ} {c : GridChainMinus R k} (hc : c ∈ G.maslovChainMinusPiece R d) :
    cobOneDotAction M x R i c ∈ G.maslovChainMinusPiece R (d - 2 * (M.dots x : ℤ)) := by
  suffices h : ∀ t : ℕ, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ t • c ∈
      G.maslovChainMinusPiece R (d - 2 * (t : ℤ)) from h (M.dots x)
  intro t; induction t with
  | zero => simpa using hc
  | succ t ih =>
    rw [pow_succ', mul_smul]
    convert G.X_smul_mem_maslovChainMinusPiece i ih using 2; push_cast; ring

theorem cobOneDotAction_mem_bigradedChainMinusPiece {n m k : ℕ}
    (G : OddComponentGridDiagram k) (M : CobOne n m) (x : CobBoundary n m) (R : Type*)
    [CommSemiring R] (i : Fin k) {g : ℤ × ℤ} {c : GridChainMinus R k}
    (hc : c ∈ G.bigradedChainMinusPiece R g) :
    cobOneDotAction M x R i c ∈
      G.bigradedChainMinusPiece R (g - (2 * (M.dots x : ℤ), (M.dots x : ℤ))) := by
  suffices h : ∀ t : ℕ, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ t • c ∈
      G.bigradedChainMinusPiece R (g - (2 * (t : ℤ), (t : ℤ))) from h (M.dots x)
  intro t; induction t with
  | zero => simpa only [pow_zero, one_smul, Nat.cast_zero, mul_zero, Prod.mk_zero_zero, sub_zero]
      using hc
  | succ t ih =>
    rw [pow_succ', mul_smul]
    convert G.X_smul_mem_bigradedChainMinusPiece i ih using 2; apply Prod.ext <;> simp <;> ring

theorem cobOneDotAction_mem_alexanderFiltration {n m k : ℕ} (G : OddComponentGridDiagram k)
    (M : CobOne n m) (x : CobBoundary n m) (R : Type*) [CommSemiring R] (i : Fin k)
    {a : ℤ} {c : GridChainMinus R k} (hc : c ∈ G.alexanderFiltration R a) :
    cobOneDotAction M x R i c ∈ G.alexanderFiltration R (a - (M.dots x : ℤ)) := by
  suffices h : ∀ t : ℕ, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ t • c ∈
      G.alexanderFiltration R (a - (t : ℤ)) from h (M.dots x)
  intro t; induction t with
  | zero => simpa using hc
  | succ t ih =>
    rw [pow_succ', mul_smul]
    convert G.X_smul_mem_alexanderFiltration R i ih using 2; push_cast; ring

theorem cobOneDotAction_mem_alexanderFilteredChainPiece {n m k : ℕ}
    (G : OddComponentGridDiagram k) (M : CobOne n m) (x : CobBoundary n m) (R : Type*)
    [CommSemiring R] (i : Fin k) {a d : ℤ} {c : GridChainMinus R k}
    (hc : c ∈ G.alexanderFilteredChainPiece R a d) :
    cobOneDotAction M x R i c ∈
      G.alexanderFilteredChainPiece R (a - (M.dots x : ℤ)) (d - 2 * (M.dots x : ℤ)) :=
  G.mem_alexanderFilteredChainPiece.mpr
    ⟨cobOneDotAction_mem_maslovChainMinusPiece G.1 M x R i
      (G.mem_alexanderFilteredChainPiece.mp hc).1,
      cobOneDotAction_mem_alexanderFiltration G M x R i
        (G.mem_alexanderFilteredChainPiece.mp hc).2⟩

theorem cobOneDotAction_comm_filteredDifferential {n m k : ℕ} (G : GridDiagram k)
    (M : CobOne n m) (x : CobBoundary n m) (R : Type*) [CommSemiring R] (i : Fin k)
    (c : GridChainMinus R k) :
    G.filteredDifferential R (cobOneDotAction M x R i c) =
      cobOneDotAction M x R i (G.filteredDifferential R c) := by
  simp only [cobOneDotAction_apply, map_smul]

theorem filteredDifferential_comp_cobOneDotAction {n m k : ℕ} (G : GridDiagram k)
    (M : CobOne n m) (x : CobBoundary n m) (R : Type*) [CommSemiring R] (i : Fin k) :
    (G.filteredDifferential R).comp (cobOneDotAction M x R i) =
      (cobOneDotAction M x R i).comp (G.filteredDifferential R) :=
  LinearMap.ext (cobOneDotAction_comm_filteredDifferential G M x R i)

/-- **Dot-parity filtration drop theorem**: links `M.dots (M.arc x)` and
`2 * (M.dots x / 2) + M.dots x % 2` to Alexander filtration drop and odd-dot vanishing in
`F_a / F_{a - 1}`. -/
theorem dottedCobOne_dotParity_filtrationDrop {n m k : ℕ} (G : OddComponentGridDiagram k)
    (M : CobOne n m) (x : CobBoundary n m) (R : Type*) [CommRing R] (i : Fin k)
    {a : ℤ} {c : GridChainMinus R k} (hc : c ∈ G.alexanderFiltration R a) :
    M.dots (M.arc x) = M.dots x ∧ 2 * (M.dots x / 2) + M.dots x % 2 = M.dots x ∧
    cobOneDotAction M (M.arc x) R i c = cobOneDotAction M x R i c ∧
    cobOneDotAction M x R i c ∈
      G.alexanderFiltration R (a - (2 * (M.dots x / 2 : ℤ) + (M.dots x % 2 : ℤ))) ∧
    (Odd (M.dots x) → cobOneDotAction M x R i c ∈ G.alexanderFiltration R (a - 1) ∧
      (Submodule.Quotient.mk ⟨cobOneDotAction M x R i c, G.alexanderFiltration_mono R (b := a)
        (by omega) (cobOneDotAction_mem_alexanderFiltration G M x R i hc)⟩ :
        G.alexanderFiltrationGradedPiece R a) = 0) := by
  have hfilt := cobOneDotAction_mem_alexanderFiltration G M x R i hc
  refine ⟨M.dots_arc_apply x, Nat.div_add_mod _ 2, by rw [cobOneDotAction_arc],
    by simpa only [show 2 * (M.dots x / 2 : ℤ) + (M.dots x % 2 : ℤ) = (M.dots x : ℤ) by omega]
      using hfilt, fun hodd ↦ ?_⟩
  have hpos : 1 ≤ M.dots x := Nat.pos_of_ne_zero fun h0 ↦ Nat.not_odd_zero (h0 ▸ hodd)
  have hlow := G.alexanderFiltration_mono R (b := a - 1) (by omega) hfilt
  exact ⟨hlow, by rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]; exact hlow⟩

theorem cobOneDotAction_odd_eq_zero_in_maslovAlexanderGradedPiece {n m k : ℕ}
    (G : OddComponentGridDiagram k) (M : CobOne n m) (x : CobBoundary n m) (R : Type*)
    [CommRing R] (i : Fin k) {a d : ℤ} {c : GridChainMinus R k}
    (hc : c ∈ G.alexanderFilteredChainPiece R a d) (hodd : Odd (M.dots x)) :
    let d' : ℤ := d - 2 * (M.dots x : ℤ)
    (Submodule.Quotient.mk ⟨cobOneDotAction M x R i c,
      G.alexanderFilteredChainPiece_mono R d' (b := a) (by
        have hpos : 1 ≤ M.dots x := Nat.pos_of_ne_zero fun h0 ↦ Nat.not_odd_zero (h0 ▸ hodd)
        omega) (cobOneDotAction_mem_alexanderFilteredChainPiece G M x R i hc)⟩ :
      maslovAlexanderGradedPiece G R a d') = 0 := by
  intro d'
  have hpos : 1 ≤ M.dots x := Nat.pos_of_ne_zero fun h0 ↦ Nat.not_odd_zero (h0 ▸ hodd)
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  exact G.alexanderFilteredChainPiece_mono R d' (b := a - 1) (by omega)
    (cobOneDotAction_mem_alexanderFilteredChainPiece G M x R i hc)

private def twoByTwoRectIdSwap :
    GridRectangleBetween GridState.twoByTwoId GridState.twoByTwoSwap :=
  GridRectangleBetween.ofSwapColumns _ _ 0 1 (by decide) (by ext c; fin_cases c <;> decide)

private def twoByTwoRectSwapId :
    GridRectangleBetween GridState.twoByTwoSwap GridState.twoByTwoId :=
  GridRectangleBetween.ofSwapColumns _ _ 0 1 (by decide) (by ext c; fin_cases c <;> decide)

private lemma twoByTwo_squares_and_empty :
    (twoByTwoRectIdSwap.toGridRectangle.coveredSquares = {(0, 0)} ∧
      twoByTwoRectIdSwap.swapSides.toGridRectangle.coveredSquares = {(1, 1)}) ∧
    (twoByTwoRectSwapId.toGridRectangle.coveredSquares = {(0, 1)} ∧
      twoByTwoRectSwapId.swapSides.toGridRectangle.coveredSquares = {(1, 0)}) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (ext ⟨c, r⟩; fin_cases c <;> fin_cases r <;> simp
    [twoByTwoRectIdSwap, twoByTwoRectSwapId, GridRectangleBetween.swapSides_toGridRectangle,
      GridRectangle.mem_coveredSquares, Grid.mem_cIco])

private lemma twoByTwo_filtered_sum {R : Type*} [CommRing R] {x y : GridState 2}
    (r₀ : GridRectangleBetween x y) :
    GridDiagram.twoByTwo.filteredCoefficient R x y =
      GridDiagram.twoByTwo.OMonomial R r₀.toGridRectangle +
        GridDiagram.twoByTwo.OMonomial R r₀.swapSides.toGridRectangle := by
  have huniv : (Finset.univ : Finset (GridRectangleBetween x y)) = {r₀, r₀.swapSides} := by
    ext r; simp [r₀.eq_or_eq_swapSides r]
  have hemp : GridRectangleBetween.emptyRectangles x y = Finset.univ := by
    ext r; simp [GridRectangleBetween.isEmpty_of_le_two (n := 2) le_rfl]
  rw [GridDiagram.filteredCoefficient_def, hemp, huniv, Finset.sum_pair r₀.swapSides_ne_self.symm]

private theorem twoByTwo_filteredCoefficient_id_swap (R : Type*) [CommRing R] :
    GridDiagram.twoByTwo.filteredCoefficient R GridState.twoByTwoId GridState.twoByTwoSwap =
      MvPolynomial.X 0 + MvPolynomial.X 1 := by
  rw [twoByTwo_filtered_sum twoByTwoRectIdSwap, GridDiagram.OMonomial_eq_prod_OColumns,
    GridDiagram.OMonomial_eq_prod_OColumns]
  have hO₁ : GridDiagram.twoByTwo.OColumns twoByTwoRectIdSwap.toGridRectangle = {0} := by
    ext c; rw [GridDiagram.mem_OColumns, twoByTwo_squares_and_empty.1.1]; fin_cases c <;> simp
  have hO₂ : GridDiagram.twoByTwo.OColumns twoByTwoRectIdSwap.swapSides.toGridRectangle = {1} := by
    ext c; rw [GridDiagram.mem_OColumns, twoByTwo_squares_and_empty.1.2]; fin_cases c <;> simp
  rw [hO₁, hO₂]; simp

private theorem twoByTwo_filteredCoefficient_swap_id (R : Type*) [CommRing R] :
    GridDiagram.twoByTwo.filteredCoefficient R GridState.twoByTwoSwap GridState.twoByTwoId = 2 := by
  rw [twoByTwo_filtered_sum twoByTwoRectSwapId, GridDiagram.OMonomial_eq_prod_OColumns,
    GridDiagram.OMonomial_eq_prod_OColumns]
  have hO₁ : GridDiagram.twoByTwo.OColumns twoByTwoRectSwapId.toGridRectangle = ∅ := by
    ext c; rw [GridDiagram.mem_OColumns, twoByTwo_squares_and_empty.2.1]; fin_cases c <;> simp
  have hO₂ : GridDiagram.twoByTwo.OColumns twoByTwoRectSwapId.swapSides.toGridRectangle = ∅ := by
    ext c; rw [GridDiagram.mem_OColumns, twoByTwo_squares_and_empty.2.2]; fin_cases c <;> simp
  rw [hO₁, hO₂]; norm_num

private theorem twoByTwo_unblockedCoefficient_swap_id (R : Type*) [CommRing R] :
    GridDiagram.twoByTwo.unblockedCoefficient R GridState.twoByTwoSwap GridState.twoByTwoId =
      0 := by
  have hempty : GridDiagram.twoByTwo.unblockedRectangles
      GridState.twoByTwoSwap GridState.twoByTwoId = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro r hr
    have hdis := GridDiagram.twoByTwo.disjoint_XSet_of_mem_unblockedRectangles hr
    rcases twoByTwoRectSwapId.eq_or_eq_swapSides r with rfl | rfl
    · exact Finset.disjoint_left.mp hdis
        (show (0, 1) ∈ _ by rw [twoByTwo_squares_and_empty.2.1]; simp)
        (by simp [GridDiagram.twoByTwo_XSet])
    · exact Finset.disjoint_left.mp hdis
        (show (1, 0) ∈ _ by rw [twoByTwo_squares_and_empty.2.2]; simp)
        (by simp [GridDiagram.twoByTwo_XSet])
  rw [GridDiagram.unblockedCoefficient_def, hempty, Finset.sum_empty]

/-- **Concrete witness on `GridDiagram.unknot 0` (`GridDiagram.twoByTwo`)**. -/
theorem unknotZero_twoByTwo_filtered_witness (R : Type*) [CommRing R] :
    GridDiagram.unknot 0 = GridDiagram.twoByTwo ∧
    GridDiagram.twoByTwo.filteredCoefficient R GridState.twoByTwoId GridState.twoByTwoSwap =
      MvPolynomial.X 0 + MvPolynomial.X 1 ∧
    GridDiagram.twoByTwo.filteredCoefficient R GridState.twoByTwoSwap GridState.twoByTwoId = 2 ∧
    GridDiagram.twoByTwo.unblockedCoefficient R GridState.twoByTwoSwap GridState.twoByTwoId = 0 ∧
    GridDiagram.twoByTwo.filteredCoefficient ℤ GridState.twoByTwoSwap GridState.twoByTwoId ≠
      GridDiagram.twoByTwo.unblockedCoefficient ℤ GridState.twoByTwoSwap GridState.twoByTwoId ∧
    MvPolynomial.killCompl (R := R) (f := (Subtype.val : {c : Fin 2 // c ≠ 0} → Fin 2))
        Subtype.val_injective
        (GridDiagram.twoByTwo.filteredCoefficient R GridState.twoByTwoId GridState.twoByTwoSwap) =
      GridDiagram.twoByTwo.simplyBlockedCoefficient R 0
        GridState.twoByTwoId GridState.twoByTwoSwap ∧
    MvPolynomial.constantCoeff (GridDiagram.twoByTwo.simplyBlockedCoefficient (ZMod 2) 0
          GridState.twoByTwoId GridState.twoByTwoSwap) =
      GridDiagram.twoByTwo.fullyBlockedRectangleCount
        GridState.twoByTwoId GridState.twoByTwoSwap ∧
    Module.finrank (ZMod 2) GridDiagram.twoByTwo.fullyBlockedHomology = 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨GridDiagram.unknot_zero, twoByTwo_filteredCoefficient_id_swap R,
    twoByTwo_filteredCoefficient_swap_id R, twoByTwo_unblockedCoefficient_swap_id R, ?_, ?_,
    constantCoeff_simplyBlockedCoefficient_eq_fullyBlockedRectangleCount GridDiagram.twoByTwo 0 _ _,
    GridDiagram.finrank_fullyBlockedHomology_of_two GridDiagram.twoByTwo⟩
  · rw [twoByTwo_filteredCoefficient_swap_id ℤ, twoByTwo_unblockedCoefficient_swap_id ℤ]; norm_num
  · rw [twoByTwo_filteredCoefficient_id_swap R, map_add,
      MvPolynomial.killCompl_X_of_notMem_range Subtype.val_injective (by simp)]
    have hX : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) =
        MvPolynomial.rename Subtype.val (MvPolynomial.X (⟨1, by decide⟩ : {c : Fin 2 // c ≠ 0})) :=
      by simp
    rw [hX, MvPolynomial.killCompl_rename_app, zero_add,
      GridDiagram.twoByTwo_simplyBlockedCoefficient_id_swap]

/-- **Concrete witness on `GridDiagram.unknot 1`**. -/
theorem unknotOne_cobOne_separation_witness (R : Type*) [CommRing R] :
    let G₁ := (GridDiagram.isKnot_unknot 1).toOddComponentGridDiagram
    let x := GridState.subdiagonal 3
    let y := x.swapColumns 0 1
    (GridDiagram.unknot 1).fullyBlockedRectangleCount x y = 1 ∧
    (GridDiagram.unknot 1).fullyBlockedRectangleCount x y ≠
      (GridDiagram.unknot 0).fullyBlockedRectangleCount
        GridState.twoByTwoId GridState.twoByTwoSwap ∧
    MvPolynomial.constantCoeff ((GridDiagram.unknot 1).simplyBlockedCoefficient (ZMod 2) 0 x y) =
      1 ∧ (GridDiagram.unknot 1).fullyBlockedDifferential ≠ 0 ∧
    Module.finrank (ZMod 2) (GridDiagram.unknot 1).fullyBlockedHomology = 4 ∧
    (Finsupp.single x (1 : MvPolynomial (Fin 3) R) : GridChainMinus R 3) ∈
      G₁.alexanderFiltration R (G₁.alexanderℤ x) ∧
    cobOneDotAction (CobOne.twoOneArcs 1 0) (Sum.inr 0) R 0
        (Finsupp.single x (1 : MvPolynomial (Fin 3) R)) ∈
      G₁.alexanderFiltration R (G₁.alexanderℤ x - 1) ∧
    cobOneDotAction (CobOne.twoOneArcs 1 0) (Sum.inr 1) R 0
        (Finsupp.single x (1 : MvPolynomial (Fin 3) R)) =
      Finsupp.single x (1 : MvPolynomial (Fin 3) R) := by
  intro G₁ x y
  have hcnt : (GridDiagram.unknot 1).fullyBlockedRectangleCount x y = 1 := by
    simpa [x, y, show (0 : Fin 3) + 1 = 1 by decide] using
      GridDiagram.fullyBlockedRectangleCount_unknot_one_subdiagonal (0 : Fin 3)
  have hxmem : (Finsupp.single x (1 : MvPolynomial (Fin 3) R) : GridChainMinus R 3) ∈
      G₁.alexanderFiltration R (G₁.alexanderℤ x) :=
    G₁.alexanderChainMinusPiece_le_alexanderFiltration R (G₁.alexanderℤ x)
      (G₁.bigradedChainMinusPiece_le_alexanderChainMinusPiece R (G₁.1.maslovOℤ x) (G₁.alexanderℤ x)
        (by
          rw [← G₁.bidegree_fst, ← G₁.bidegree_snd, Prod.mk.eta]
          exact G₁.single_one_mem_bigradedChainMinusPiece R x))
  refine ⟨hcnt, ?_, ?_, GridDiagram.fullyBlockedDifferential_unknot_one_ne_zero,
    GridDiagram.finrank_fullyBlockedHomology_unknot_one, hxmem,
    (dottedCobOne_dotParity_filtrationDrop G₁ (CobOne.twoOneArcs 1 0) (Sum.inr 0)
      R 0 hxmem).2.2.2.2 (by simp [odd_one]) |>.1, by simp⟩
  · rw [hcnt, GridDiagram.unknot_zero, GridDiagram.fullyBlockedRectangleCount_eq_zero_of_two]
    decide
  · rw [constantCoeff_simplyBlockedCoefficient_eq_fullyBlockedRectangleCount, hcnt]

/-- **Concrete cobordism witnesses on `CobOne.id 2`, `CobOne.oneArc 1`, and
`CobOne.twoOneArcs 1 0`**. -/
theorem cobOne_concrete_separation_witnesses {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    {k : ℕ} (G : OddComponentGridDiagram k) (i : Fin k) {a : ℤ} {c : GridChainMinus R k}
    (hc : c ∈ G.alexanderFiltration R a) :
    (∀ p : CobBoundary 2 2, ¬ (CobOne.id 2).isOneArc p) ∧ Even (2 + 2) ∧
    (∀ p : CobBoundary 2 2, cobOneDotAction (CobOne.id 2) p R i c = c) ∧
    (CobOne.oneArc 1).isOneArc (Sum.inr 0) ∧ Odd (0 + 1) ∧
    Odd ((CobOne.oneArc 1).dots (Sum.inr 0)) ∧
    (Submodule.Quotient.mk ⟨cobOneDotAction (CobOne.oneArc 1) (Sum.inr 0) R i c,
      G.alexanderFiltration_mono R (b := a) (by omega)
        (cobOneDotAction_mem_alexanderFiltration G (CobOne.oneArc 1) (Sum.inr 0) R i hc)⟩ :
      G.alexanderFiltrationGradedPiece R a) = 0 ∧
    (CobOne.twoOneArcs 1 0).isOneArc (Sum.inr 0) ∧
    (CobOne.twoOneArcs 1 0).isOneArc (Sum.inr 1) ∧
    (Submodule.Quotient.mk ⟨cobOneDotAction (CobOne.twoOneArcs 1 0) (Sum.inr 0) R i c,
      G.alexanderFiltration_mono R (b := a) (by omega)
        (cobOneDotAction_mem_alexanderFiltration G (CobOne.twoOneArcs 1 0) (Sum.inr 0) R i hc)⟩ :
      G.alexanderFiltrationGradedPiece R a) = 0 ∧
    cobOneDotAction (CobOne.twoOneArcs 1 0) (Sum.inr 1) R i c = c ∧
    α.evalClosed (CobOne.trace (CobOne.oneArc 1) (CobOne.oneArc 0)) =
      PowerSeries.coeff 1 α.intervals ∧
    α.evalClosed (CobOne.trace (CobOne.twoOneArcs 1 0) (CobOne.dottedCup 0)) =
      PowerSeries.coeff 1 α.intervals := by
  have hid := cobOne_id_not_isOneArc 2
  refine ⟨hid, cobOne_even_add_of_forall_not_isOneArc (CobOne.id 2) hid, fun p ↦ by simp,
    cobOne_oneArc_isOneArc 1 (Sum.inr 0), by decide, by simp [odd_one],
    (dottedCobOne_dotParity_filtrationDrop G (CobOne.oneArc 1) (Sum.inr 0) R i hc).2.2.2.2
      (by simp [odd_one]) |>.2,
    by simp [CobOne.isOneArc_def], by simp [CobOne.isOneArc_def],
    (dottedCobOne_dotParity_filtrationDrop G (CobOne.twoOneArcs 1 0) (Sum.inr 0) R i hc).2.2.2.2
      (by simp [odd_one]) |>.2,
    by simp, by simp [PowerSeriesEval.evalClosed_trace_oneArc], by simp⟩
end DotActionAndWitnesses
end LowDimTopology.FilteredGridPlumbingInterop
