/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.QuantumLTCPPADCore.LeftRightCayley
public import PaperLib.InformationTheory.QuantumCode.CSS
public import PaperLib.InformationTheory.Coding.LocallyTestable
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Quantum Tanner CSS Codes on Left-Right Cayley Square Complexes

This module develops the Quantum Tanner CSS code construction on left-right Cayley square
complexes, establishing CSS orthogonality, exact LDPC weights, logical-dimension lower bounds,
local testability, and explicit non-abelian $S_3$ examples.

## Main definitions

* `PaperLib.InformationTheory.leftRightTannerCheckX` and
  `PaperLib.InformationTheory.leftRightTannerCheckZ`: $X$- and $Z$-parity-check matrices placing
  local tensor-product checks $H_A \otimes H_B$ on $V_{00} \sqcup V_{11}$ and $G_A \otimes G_B$
  on $V_{10} \sqcup V_{01}$ in symmetric local link coordinates.
* `PaperLib.InformationTheory.leftRightTannerCSSCode` and
  `PaperLib.InformationTheory.leverrierZemorTannerCSSCode`: the Quantum Tanner CSS codes and their
  Leverrier--Zémor convention.
* `PaperLib.InformationTheory.permThreeTranspositions`,
  `PaperLib.InformationTheory.permThreeThreeCycles`,
  `PaperLib.InformationTheory.permThreeLeftRightCayleySquare`, and
  `PaperLib.InformationTheory.permThreeLeftRightTannerCSSCode`: explicit 36-qubit $S_3$
  realization.

## Main results

* `PaperLib.InformationTheory.leftRightTannerCheckX_mul_transpose_checkZ`: unconditional CSS
  orthogonality from local orthogonality $H_A G_A^{\top} = 0$ and $H_B G_B^{\top} = 0$.
* `PaperLib.InformationTheory.hammingNorm_leftRightTannerCheckX_row`,
  `PaperLib.InformationTheory.hammingNorm_leftRightTannerCheckZ_row`,
  `PaperLib.InformationTheory.hammingNorm_leftRightTannerCheckX_col_le`, and
  `PaperLib.InformationTheory.hammingNorm_leftRightTannerCheckZ_col_le`: exact row weights and
  LDPC column bounds.
* `PaperLib.InformationTheory.logicalQubits_leftRightTannerCSSCode_ge`,
  `PaperLib.InformationTheory.logicalQubits_leftRightTannerCSSCode_pos`, and
  `PaperLib.InformationTheory.logicalQubits_leverrierZemor_pos`: logical-qubit dimension lower
  bounds and positivity.
* `PaperLib.InformationTheory.isLocallyTestableCSSCode_leftRightTannerCSSCode`: $(|A| \cdot |B|)$-
  query CSS local testability.
* `PaperLib.InformationTheory.permThreeLeftRightTannerCSSCode_logicalQubits_ge`,
  `PaperLib.InformationTheory.permThreeLeftRightTannerCSSCode_pos`,
  `PaperLib.InformationTheory.isLocallyTestableCSSCode_permThreeLeftRightTannerCSSCode`,
  `PaperLib.InformationTheory.not_isTotalNoConjugacy_permThree_swaps`, and
  `PaperLib.InformationTheory.not_leftRightTannerCSS_without_local_orth`: explicit $S_3$
  examples and counterexamples.

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, 2022 IEEE 63rd Annual Symposium on
  Foundations of Computer Science (FOCS), pp. 872–883, `doi:10.1109/focs54457.2022.00117`.
* I. Dinur, S. Evra, R. Livne, A. Lubotzky, and S. Mozes, *Locally testable codes with constant
  rate, distance, and locality*, STOC 2022, `doi:10.1145/3519935.3520024`.
* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniversary
  ed., Cambridge University Press, 2010, `doi:10.1017/cbo9780511976667`, `ISBN 978-1-107-00217-3`.
-/

public section

noncomputable section

open Finset Function Matrix Set InformationTheory
open scoped BigOperators ENNReal

namespace PaperLib.InformationTheory

/-! ### 1. Quantum Tanner CSS Code (`leftRightTannerCSSCode`) -/

section QuantumTanner

open LeftRightCayleySquare

/-- X-parity-check matrix of the Quantum Tanner CSS code on `C : LeftRightCayleySquare G`. -/
def leftRightTannerCheckX {G rA rB : Type*} [Group G] [DecidableEq G]
    (C : LeftRightCayleySquare G)
    (HA : Matrix rA C.A (ZMod 2)) (HB : Matrix rB C.B (ZMod 2)) :
    Matrix ((G ⊕ G) × (rA × rB)) (G × C.A × C.B) (ZMod 2) :=
  Matrix.of fun row sq ↦ match row.1 with
    | Sum.inl v => if sq.1 = v then HA row.2.1 sq.2.1 * HB row.2.2 sq.2.2 else 0
    | Sum.inr v =>
        if sq.2.1.1 * sq.1 * sq.2.2.1 = v then
          HA row.2.1 (C.invA sq.2.1) * HB row.2.2 (C.invB sq.2.2)
        else 0

/-- Definitional expansion of `leftRightTannerCheckX`. -/
theorem leftRightTannerCheckX_def {G rA rB : Type*} [Group G] [DecidableEq G]
    (C : LeftRightCayleySquare G) (HA : Matrix rA C.A (ZMod 2)) (HB : Matrix rB C.B (ZMod 2)) :
    leftRightTannerCheckX C HA HB =
      Matrix.of fun row sq ↦ match row.1 with
        | Sum.inl v => if sq.1 = v then HA row.2.1 sq.2.1 * HB row.2.2 sq.2.2 else 0
        | Sum.inr v =>
            if sq.2.1.1 * sq.1 * sq.2.2.1 = v then
              HA row.2.1 (C.invA sq.2.1) * HB row.2.2 (C.invB sq.2.2)
            else 0 := by rfl

/-- Z-parity-check matrix of the Quantum Tanner CSS code on `C : LeftRightCayleySquare G`. -/
def leftRightTannerCheckZ {G sA sB : Type*} [Group G] [DecidableEq G]
    (C : LeftRightCayleySquare G)
    (GA : Matrix sA C.A (ZMod 2)) (GB : Matrix sB C.B (ZMod 2)) :
    Matrix ((G ⊕ G) × (sA × sB)) (G × C.A × C.B) (ZMod 2) :=
  Matrix.of fun row sq ↦ match row.1 with
    | Sum.inl u =>
        if sq.2.1.1 * sq.1 = u then GA row.2.1 (C.invA sq.2.1) * GB row.2.2 sq.2.2 else 0
    | Sum.inr u =>
        if sq.1 * sq.2.2.1 = u then GA row.2.1 sq.2.1 * GB row.2.2 (C.invB sq.2.2) else 0

/-- Definitional expansion of `leftRightTannerCheckZ`. -/
theorem leftRightTannerCheckZ_def {G sA sB : Type*} [Group G] [DecidableEq G]
    (C : LeftRightCayleySquare G) (GA : Matrix sA C.A (ZMod 2)) (GB : Matrix sB C.B (ZMod 2)) :
    leftRightTannerCheckZ C GA GB =
      Matrix.of fun row sq ↦ match row.1 with
        | Sum.inl u =>
            if sq.2.1.1 * sq.1 = u then GA row.2.1 (C.invA sq.2.1) * GB row.2.2 sq.2.2 else 0
        | Sum.inr u =>
            if sq.1 * sq.2.2.1 = u then GA row.2.1 sq.2.1 * GB row.2.2 (C.invB sq.2.2) else 0 := by
  rfl

@[simp] theorem leftRightTannerCheckX_inl {G rA rB : Type*} [Group G] [DecidableEq G]
    (C : LeftRightCayleySquare G) (HA : Matrix rA C.A (ZMod 2)) (HB : Matrix rB C.B (ZMod 2))
    (v : G) (i : rA) (j : rB) (g : G) (a : C.A) (b : C.B) :
    leftRightTannerCheckX C HA HB (Sum.inl v, (i, j)) (g, a, b) =
      if g = v then HA i a * HB j b else 0 := by rfl

@[simp] theorem leftRightTannerCheckX_inr {G rA rB : Type*} [Group G] [DecidableEq G]
    (C : LeftRightCayleySquare G) (HA : Matrix rA C.A (ZMod 2)) (HB : Matrix rB C.B (ZMod 2))
    (v : G) (i : rA) (j : rB) (g : G) (a : C.A) (b : C.B) :
    leftRightTannerCheckX C HA HB (Sum.inr v, (i, j)) (g, a, b) =
      if a.1 * g * b.1 = v then HA i (C.invA a) * HB j (C.invB b) else 0 := by rfl

@[simp] theorem leftRightTannerCheckZ_inl {G sA sB : Type*} [Group G] [DecidableEq G]
    (C : LeftRightCayleySquare G) (GA : Matrix sA C.A (ZMod 2)) (GB : Matrix sB C.B (ZMod 2))
    (u : G) (i' : sA) (j' : sB) (g : G) (a : C.A) (b : C.B) :
    leftRightTannerCheckZ C GA GB (Sum.inl u, (i', j')) (g, a, b) =
      if a.1 * g = u then GA i' (C.invA a) * GB j' b else 0 := by rfl

@[simp] theorem leftRightTannerCheckZ_inr {G sA sB : Type*} [Group G] [DecidableEq G]
    (C : LeftRightCayleySquare G) (GA : Matrix sA C.A (ZMod 2)) (GB : Matrix sB C.B (ZMod 2))
    (u : G) (i' : sA) (j' : sB) (g : G) (a : C.A) (b : C.B) :
    leftRightTannerCheckZ C GA GB (Sum.inr u, (i', j')) (g, a, b) =
      if g * b.1 = u then GA i' a * GB j' (C.invB b) else 0 := by rfl

private theorem dotProduct_invA_eq_zero {G rA sA : Type*} [Group G]
    {C : LeftRightCayleySquare G} {HA : Matrix rA C.A (ZMod 2)} {GA : Matrix sA C.A (ZMod 2)}
    (hA : HA * GAᵀ = 0) (i : rA) (i' : sA) :
    (∑ a : C.A, HA i (C.invA a) * GA i' (C.invA a)) = 0 := by
  have h0 : (∑ a : C.A, HA i a * GA i' a) = 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hA i) i'
  rw [Fintype.sum_equiv C.invAEquiv (fun a ↦ HA i (C.invA a) * GA i' (C.invA a))
    (fun a ↦ HA i a * GA i' a) (fun a ↦ by simp), h0]

private theorem dotProduct_invB_eq_zero {G rB sB : Type*} [Group G]
    {C : LeftRightCayleySquare G} {HB : Matrix rB C.B (ZMod 2)} {GB : Matrix sB C.B (ZMod 2)}
    (hB : HB * GBᵀ = 0) (j : rB) (j' : sB) :
    (∑ b : C.B, HB j (C.invB b) * GB j' (C.invB b)) = 0 := by
  have h0 : (∑ b : C.B, HB j b * GB j' b) = 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hB j) j'
  rw [Fintype.sum_equiv C.invBEquiv (fun b ↦ HB j (C.invB b) * GB j' (C.invB b))
    (fun b ↦ HB j b * GB j' b) (fun b ↦ by simp), h0]

/-- Unconditional CSS orthogonality `checkX * checkZᵀ = 0` for the Quantum Tanner Code. -/
theorem leftRightTannerCheckX_mul_transpose_checkZ {G rA sA rB sB : Type*}
    [Group G] [Fintype G] [DecidableEq G]
    (C : LeftRightCayleySquare G)
    (HA : Matrix rA C.A (ZMod 2)) (GA : Matrix sA C.A (ZMod 2))
    (HB : Matrix rB C.B (ZMod 2)) (GB : Matrix sB C.B (ZMod 2))
    (hA_orth : HA * GAᵀ = 0) (hB_orth : HB * GBᵀ = 0) :
    leftRightTannerCheckX C HA HB * (leftRightTannerCheckZ C GA GB)ᵀ = 0 := by
  ext ⟨vSide, i, j⟩ ⟨uSide, i', j'⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  have hsq : ∀ f : G × C.A × C.B → ZMod 2,
      (∑ sq : G × C.A × C.B, f sq) = ∑ a : C.A, ∑ b : C.B, ∑ g : G, f (g, a, b) := fun f ↦ by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_comm).trans (Fintype.sum_prod_type _)
  rw [hsq]
  have hA0 : (∑ a : C.A, HA i a * GA i' a) = 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hA_orth i) i'
  have hB0 : (∑ b : C.B, HB j b * GB j' b) = 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hB_orth j) j'
  rcases vSide with v | v <;> rcases uSide with u | u
  · simp only [leftRightTannerCheckX_inl, leftRightTannerCheckZ_inl]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hg : ∀ b : C.B, (∑ g : G, (if g = v then HA i a * HB j b else 0) *
        (if a.1 * g = u then GA i' (C.invA a) * GB j' b else 0)) =
        if a.1 * v = u then HA i a * GA i' (C.invA a) * (HB j b * GB j' b) else 0 := fun b ↦ by
      rw [Finset.sum_eq_single v (fun _ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]; split_ifs <;> ring
    simp_rw [hg]; split_ifs <;> [rw [← Finset.mul_sum, hB0, mul_zero]; simp]
  · simp only [leftRightTannerCheckX_inl, leftRightTannerCheckZ_inr]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hg : ∀ a : C.A, (∑ g : G, (if g = v then HA i a * HB j b else 0) *
        (if g * b.1 = u then GA i' a * GB j' (C.invB b) else 0)) =
        if v * b.1 = u then HB j b * GB j' (C.invB b) * (HA i a * GA i' a) else 0 := fun a ↦ by
      rw [Finset.sum_eq_single v (fun _ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]; split_ifs <;> ring
    simp_rw [hg]; split_ifs <;> [rw [← Finset.mul_sum, hA0, mul_zero]; simp]
  · simp only [leftRightTannerCheckX_inr, leftRightTannerCheckZ_inl]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hg : ∀ a : C.A, (∑ g : G,
        (if a.1 * g * b.1 = v then HA i (C.invA a) * HB j (C.invB b) else 0) *
        (if a.1 * g = u then GA i' (C.invA a) * GB j' b else 0)) =
        if u * b.1 = v then
          HB j (C.invB b) * GB j' b * (HA i (C.invA a) * GA i' (C.invA a)) else 0 := fun a ↦ by
      rw [Finset.sum_eq_single (a.1⁻¹ * u)
        (fun g _ hne ↦ by have h : a.1 * g ≠ u := fun h0 ↦ hne (eq_inv_mul_of_mul_eq h0); simp [h])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [mul_inv_cancel_left, ↓reduceIte]; split_ifs <;> ring
    simp_rw [hg]; split_ifs <;> [rw [← Finset.mul_sum, dotProduct_invA_eq_zero hA_orth,
      mul_zero]; simp]
  · simp only [leftRightTannerCheckX_inr, leftRightTannerCheckZ_inr]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hg : ∀ b : C.B, (∑ g : G,
        (if a.1 * g * b.1 = v then HA i (C.invA a) * HB j (C.invB b) else 0) *
        (if g * b.1 = u then GA i' a * GB j' (C.invB b) else 0)) =
        if a.1 * u = v then
          HA i (C.invA a) * GA i' a * (HB j (C.invB b) * GB j' (C.invB b)) else 0 := fun b ↦ by
      rw [Finset.sum_eq_single (u * b.1⁻¹)
        (fun g _ hne ↦ by have h : g * b.1 ≠ u := fun h0 ↦ hne (eq_mul_inv_of_mul_eq h0); simp [h])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [mul_assoc, inv_mul_cancel, mul_one, ↓reduceIte]; split_ifs <;> ring
    simp_rw [hg]; split_ifs <;> [rw [← Finset.mul_sum, dotProduct_invB_eq_zero hB_orth,
      mul_zero]; simp]

/-- The Quantum Tanner CSS code on `C : LeftRightCayleySquare G`. -/
def leftRightTannerCSSCode {G rA sA rB sB : Type*}
    [Group G] [Fintype G] [DecidableEq G]
    [Fintype rA] [Fintype sA] [Fintype rB] [Fintype sB]
    (C : LeftRightCayleySquare G)
    (HA : Matrix rA C.A (ZMod 2)) (GA : Matrix sA C.A (ZMod 2))
    (HB : Matrix rB C.B (ZMod 2)) (GB : Matrix sB C.B (ZMod 2))
    (hA_orth : HA * GAᵀ = 0) (hB_orth : HB * GBᵀ = 0) :
    TauCeti.CSSCode (ZMod 2) (G × C.A × C.B) ((G ⊕ G) × (rA × rB)) ((G ⊕ G) × (sA × sB)) where
  checkX := leftRightTannerCheckX C HA HB
  checkZ := leftRightTannerCheckZ C GA GB
  comm := leftRightTannerCheckX_mul_transpose_checkZ C HA GA HB GB hA_orth hB_orth

/-- Definitional expansion of `leftRightTannerCSSCode`. -/
theorem leftRightTannerCSSCode_def {G rA sA rB sB : Type*}
    [Group G] [Fintype G] [DecidableEq G]
    [Fintype rA] [Fintype sA] [Fintype rB] [Fintype sB]
    (C : LeftRightCayleySquare G)
    (HA : Matrix rA C.A (ZMod 2)) (GA : Matrix sA C.A (ZMod 2))
    (HB : Matrix rB C.B (ZMod 2)) (GB : Matrix sB C.B (ZMod 2))
    (hA_orth : HA * GAᵀ = 0) (hB_orth : HB * GBᵀ = 0) :
    leftRightTannerCSSCode C HA GA HB GB hA_orth hB_orth =
      { checkX := leftRightTannerCheckX C HA HB
        checkZ := leftRightTannerCheckZ C GA GB
        comm := leftRightTannerCheckX_mul_transpose_checkZ C HA GA HB GB hA_orth hB_orth } := by
  rfl

@[simp, grind =] theorem leftRightTannerCSSCode_checkX {G rA sA rB sB : Type*}
    [Group G] [Fintype G] [DecidableEq G] [Fintype rA] [Fintype sA] [Fintype rB] [Fintype sB]
    (C : LeftRightCayleySquare G) (HA : Matrix rA C.A (ZMod 2)) (GA : Matrix sA C.A (ZMod 2))
    (HB : Matrix rB C.B (ZMod 2)) (GB : Matrix sB C.B (ZMod 2))
    (hA_orth : HA * GAᵀ = 0) (hB_orth : HB * GBᵀ = 0) :
    (leftRightTannerCSSCode C HA GA HB GB hA_orth hB_orth).checkX =
      leftRightTannerCheckX C HA HB := by rfl

@[simp, grind =] theorem leftRightTannerCSSCode_checkZ {G rA sA rB sB : Type*}
    [Group G] [Fintype G] [DecidableEq G] [Fintype rA] [Fintype sA] [Fintype rB] [Fintype sB]
    (C : LeftRightCayleySquare G) (HA : Matrix rA C.A (ZMod 2)) (GA : Matrix sA C.A (ZMod 2))
    (HB : Matrix rB C.B (ZMod 2)) (GB : Matrix sB C.B (ZMod 2))
    (hA_orth : HA * GAᵀ = 0) (hB_orth : HB * GBᵀ = 0) :
    (leftRightTannerCSSCode C HA GA HB GB hA_orth hB_orth).checkZ =
      leftRightTannerCheckZ C GA GB := by rfl

/-- The Leverrier--Zémor Quantum Tanner CSS code convention (`GA ⊗ HB` for X-checks on
$V_{00} \sqcup V_{11}$ and `HA ⊗ GB` for Z-checks on $V_{10} \sqcup V_{01}$). -/
def leverrierZemorTannerCSSCode {G rA sA rB sB : Type*}
    [Group G] [Fintype G] [DecidableEq G] [Fintype rA] [Fintype sA] [Fintype rB] [Fintype sB]
    (C : LeftRightCayleySquare G) (HA : Matrix rA C.A (ZMod 2)) (GA : Matrix sA C.A (ZMod 2))
    (HB : Matrix rB C.B (ZMod 2)) (GB : Matrix sB C.B (ZMod 2))
    (hA_orth : HA * GAᵀ = 0) (hB_orth : HB * GBᵀ = 0) :
    TauCeti.CSSCode (ZMod 2) (G × C.A × C.B) ((G ⊕ G) × (sA × rB)) ((G ⊕ G) × (rA × sB)) :=
  leftRightTannerCSSCode C GA HA HB GB
    (by simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hA_orth)
    hB_orth

/-- Definitional expansion of `leverrierZemorTannerCSSCode`. -/
theorem leverrierZemorTannerCSSCode_def {G rA sA rB sB : Type*}
    [Group G] [Fintype G] [DecidableEq G] [Fintype rA] [Fintype sA] [Fintype rB] [Fintype sB]
    (C : LeftRightCayleySquare G) (HA : Matrix rA C.A (ZMod 2)) (GA : Matrix sA C.A (ZMod 2))
    (HB : Matrix rB C.B (ZMod 2)) (GB : Matrix sB C.B (ZMod 2))
    (hA_orth : HA * GAᵀ = 0) (hB_orth : HB * GBᵀ = 0) :
    leverrierZemorTannerCSSCode C HA GA HB GB hA_orth hB_orth =
      leftRightTannerCSSCode C GA HA HB GB
        (by simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero]
          using congrArg Matrix.transpose hA_orth)
        hB_orth := by rfl

@[simp, grind =] theorem leverrierZemorTannerCSSCode_checkX {G rA sA rB sB : Type*}
    [Group G] [Fintype G] [DecidableEq G] [Fintype rA] [Fintype sA] [Fintype rB] [Fintype sB]
    (C : LeftRightCayleySquare G) (HA : Matrix rA C.A (ZMod 2)) (GA : Matrix sA C.A (ZMod 2))
    (HB : Matrix rB C.B (ZMod 2)) (GB : Matrix sB C.B (ZMod 2))
    (hA_orth : HA * GAᵀ = 0) (hB_orth : HB * GBᵀ = 0) :
    (leverrierZemorTannerCSSCode C HA GA HB GB hA_orth hB_orth).checkX =
      leftRightTannerCheckX C GA HB := by rfl

@[simp, grind =] theorem leverrierZemorTannerCSSCode_checkZ {G rA sA rB sB : Type*}
    [Group G] [Fintype G] [DecidableEq G] [Fintype rA] [Fintype sA] [Fintype rB] [Fintype sB]
    (C : LeftRightCayleySquare G) (HA : Matrix rA C.A (ZMod 2)) (GA : Matrix sA C.A (ZMod 2))
    (HB : Matrix rB C.B (ZMod 2)) (GB : Matrix sB C.B (ZMod 2))
    (hA_orth : HA * GAᵀ = 0) (hB_orth : HB * GBᵀ = 0) :
    (leverrierZemorTannerCSSCode C HA GA HB GB hA_orth hB_orth).checkZ =
      leftRightTannerCheckZ C HA GB := by rfl

section WeightsAndRate

variable {G rA sA rB sB : Type*} [Group G] [Fintype G] [DecidableEq G]

private theorem hammingNorm_eq_card_subtype {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    hammingNorm x = Fintype.card { i : ι // x i ≠ 0 } := by simp [hammingNorm, Fintype.card_subtype]

/-- Exact Hamming weight of row `(vSide, (i, j))` of `leftRightTannerCheckX C HA HB`. -/
theorem hammingNorm_leftRightTannerCheckX_row (C : LeftRightCayleySquare G)
    (HA : Matrix rA C.A (ZMod 2)) (HB : Matrix rB C.B (ZMod 2))
    (vSide : G ⊕ G) (i : rA) (j : rB) :
    hammingNorm (leftRightTannerCheckX C HA HB (vSide, (i, j))) =
      hammingNorm (HA i) * hammingNorm (HB j) := by
  rw [hammingNorm_eq_card_subtype, hammingNorm_eq_card_subtype, hammingNorm_eq_card_subtype,
    ← Fintype.card_prod]
  rcases vSide with v | v
  · exact Fintype.card_congr
      { toFun := fun ⟨⟨g, a, b⟩, hne⟩ ↦
          ⟨⟨a, fun ha ↦ hne (by simp [ha])⟩, ⟨b, fun hb ↦ hne (by simp [hb])⟩⟩
        invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
          ⟨⟨v, a, b⟩, by simp only [leftRightTannerCheckX_inl, ↓reduceIte]; exact mul_ne_zero ha hb⟩
        left_inv := by
          rintro ⟨⟨g, a, b⟩, hne⟩
          have hg : g = v := by by_contra h; exact hne (by simp [h])
          subst hg; rfl
        right_inv := by rintro ⟨⟨a, _⟩, ⟨b, _⟩⟩; rfl }
  · exact Fintype.card_congr
      { toFun := fun ⟨⟨g, a, b⟩, hne⟩ ↦
          ⟨⟨C.invA a, fun ha ↦ hne (by simp [ha])⟩, ⟨C.invB b, fun hb ↦ hne (by simp [hb])⟩⟩
        invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
          ⟨⟨(C.invA a).1⁻¹ * v * (C.invB b).1⁻¹, C.invA a, C.invB b⟩, by
            have heq : (C.invA a).1 * ((C.invA a).1⁻¹ * v * (C.invB b).1⁻¹) *
                (C.invB b).1 = v := by simp [mul_assoc]
            simp only [leftRightTannerCheckX_inr, heq, ↓reduceIte, invA_invA, invB_invB]
            exact mul_ne_zero ha hb⟩
        left_inv := by
          rintro ⟨⟨g, a, b⟩, hne⟩
          have hg : a.1 * g * b.1 = v := by by_contra h; exact hne (by simp [h])
          ext <;> simp [← hg, mul_assoc]
        right_inv := by rintro ⟨⟨a, _⟩, ⟨b, _⟩⟩; ext <;> simp }

/-- Exact Hamming weight of row `(uSide, (i', j'))` of `leftRightTannerCheckZ C GA GB`. -/
theorem hammingNorm_leftRightTannerCheckZ_row (C : LeftRightCayleySquare G)
    (GA : Matrix sA C.A (ZMod 2)) (GB : Matrix sB C.B (ZMod 2))
    (uSide : G ⊕ G) (i' : sA) (j' : sB) :
    hammingNorm (leftRightTannerCheckZ C GA GB (uSide, (i', j'))) =
      hammingNorm (GA i') * hammingNorm (GB j') := by
  rw [hammingNorm_eq_card_subtype, hammingNorm_eq_card_subtype, hammingNorm_eq_card_subtype,
    ← Fintype.card_prod]
  rcases uSide with u | u
  · exact Fintype.card_congr
      { toFun := fun ⟨⟨g, a, b⟩, hne⟩ ↦
          ⟨⟨C.invA a, fun ha ↦ hne (by simp [ha])⟩, ⟨b, fun hb ↦ hne (by simp [hb])⟩⟩
        invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
          ⟨⟨(C.invA a).1⁻¹ * u, C.invA a, b⟩, by
            simp only [leftRightTannerCheckZ_inl, mul_inv_cancel_left, ↓reduceIte, invA_invA]
            exact mul_ne_zero ha hb⟩
        left_inv := by
          rintro ⟨⟨g, a, b⟩, hne⟩
          have hg : a.1 * g = u := by by_contra h; exact hne (by simp [h])
          ext <;> simp [← hg]
        right_inv := by rintro ⟨⟨a, _⟩, ⟨b, _⟩⟩; ext <;> simp }
  · exact Fintype.card_congr
      { toFun := fun ⟨⟨g, a, b⟩, hne⟩ ↦
          ⟨⟨a, fun ha ↦ hne (by simp [ha])⟩, ⟨C.invB b, fun hb ↦ hne (by simp [hb])⟩⟩
        invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
          ⟨⟨u * (C.invB b).1⁻¹, a, C.invB b⟩, by
            simp only [leftRightTannerCheckZ_inr, inv_mul_cancel_right, ↓reduceIte, invB_invB]
            exact mul_ne_zero ha hb⟩
        left_inv := by
          rintro ⟨⟨g, a, b⟩, hne⟩
          have hg : g * b.1 = u := by by_contra h; exact hne (by simp [h])
          ext <;> simp [← hg]
        right_inv := by rintro ⟨⟨a, _⟩, ⟨b, _⟩⟩; ext <;> simp }

/-- Upper bound `|C.A| * |C.B|` on the row weight of `leftRightTannerCheckX`. -/
theorem hammingNorm_leftRightTannerCheckX_row_le (C : LeftRightCayleySquare G)
    (HA : Matrix rA C.A (ZMod 2)) (HB : Matrix rB C.B (ZMod 2))
    (row : (G ⊕ G) × (rA × rB)) :
    hammingNorm (leftRightTannerCheckX C HA HB row) ≤ Fintype.card C.A * Fintype.card C.B := by
  rcases row with ⟨vSide, i, j⟩; rw [hammingNorm_leftRightTannerCheckX_row]
  exact Nat.mul_le_mul hammingNorm_le_card_fintype hammingNorm_le_card_fintype

/-- Upper bound `|C.A| * |C.B|` on the row weight of `leftRightTannerCheckZ`. -/
theorem hammingNorm_leftRightTannerCheckZ_row_le (C : LeftRightCayleySquare G)
    (GA : Matrix sA C.A (ZMod 2)) (GB : Matrix sB C.B (ZMod 2))
    (row : (G ⊕ G) × (sA × sB)) :
    hammingNorm (leftRightTannerCheckZ C GA GB row) ≤ Fintype.card C.A * Fintype.card C.B := by
  rcases row with ⟨uSide, i', j'⟩; rw [hammingNorm_leftRightTannerCheckZ_row]
  exact Nat.mul_le_mul hammingNorm_le_card_fintype hammingNorm_le_card_fintype

/-- Column-weight LDPC bound `2 * |rA| * |rB|` for `leftRightTannerCheckX`. -/
theorem hammingNorm_leftRightTannerCheckX_col_le [Fintype rA] [Fintype rB]
    (C : LeftRightCayleySquare G) (HA : Matrix rA C.A (ZMod 2)) (HB : Matrix rB C.B (ZMod 2))
    (sq : G × C.A × C.B) :
    hammingNorm (fun row ↦ leftRightTannerCheckX C HA HB row sq) ≤
      2 * (Fintype.card rA * Fintype.card rB) := by
  rcases sq with ⟨g, a, b⟩
  rw [hammingNorm_eq_card_subtype]
  have hle : Fintype.card { row : (G ⊕ G) × (rA × rB) //
        leftRightTannerCheckX C HA HB row (g, a, b) ≠ 0 } ≤
      Fintype.card ((Unit ⊕ Unit) × (rA × rB)) := by
    refine Fintype.card_le_of_injective
      (fun ⟨row, _⟩ ↦ (row.1.elim (fun _ ↦ Sum.inl ()) (fun _ ↦ Sum.inr ()), row.2)) ?_
    rintro ⟨⟨v₁ | v₁, i₁, j₁⟩, h₁⟩ ⟨⟨v₂ | v₂, i₂, j₂⟩, h₂⟩ hEq
    · simp only [Sum.elim_inl, Prod.mk.injEq, true_and] at hEq
      have hv₁ : g = v₁ := by by_contra h; exact h₁ (by simp [h])
      have hv₂ : g = v₂ := by by_contra h; exact h₂ (by simp [h])
      subst hv₁; subst hv₂; rcases hEq with ⟨rfl, rfl⟩; rfl
    · simp at hEq
    · simp at hEq
    · simp only [Sum.elim_inr, Prod.mk.injEq, true_and] at hEq
      have hv₁ : a.1 * g * b.1 = v₁ := by by_contra h; exact h₁ (by simp [h])
      have hv₂ : a.1 * g * b.1 = v₂ := by by_contra h; exact h₂ (by simp [h])
      subst hv₁; subst hv₂; rcases hEq with ⟨rfl, rfl⟩; rfl
  simpa [Fintype.card_prod, Fintype.card_sum] using hle

/-- Column-weight LDPC bound `2 * |sA| * |sB|` for `leftRightTannerCheckZ`. -/
theorem hammingNorm_leftRightTannerCheckZ_col_le [Fintype sA] [Fintype sB]
    (C : LeftRightCayleySquare G) (GA : Matrix sA C.A (ZMod 2)) (GB : Matrix sB C.B (ZMod 2))
    (sq : G × C.A × C.B) :
    hammingNorm (fun row ↦ leftRightTannerCheckZ C GA GB row sq) ≤
      2 * (Fintype.card sA * Fintype.card sB) := by
  rcases sq with ⟨g, a, b⟩
  rw [hammingNorm_eq_card_subtype]
  have hle : Fintype.card { row : (G ⊕ G) × (sA × sB) //
        leftRightTannerCheckZ C GA GB row (g, a, b) ≠ 0 } ≤
      Fintype.card ((Unit ⊕ Unit) × (sA × sB)) := by
    refine Fintype.card_le_of_injective
      (fun ⟨row, _⟩ ↦ (row.1.elim (fun _ ↦ Sum.inl ()) (fun _ ↦ Sum.inr ()), row.2)) ?_
    rintro ⟨⟨u₁ | u₁, i₁, j₁⟩, h₁⟩ ⟨⟨u₂ | u₂, i₂, j₂⟩, h₂⟩ hEq
    · simp only [Sum.elim_inl, Prod.mk.injEq, true_and] at hEq
      have hu₁ : a.1 * g = u₁ := by by_contra h; exact h₁ (by simp [h])
      have hu₂ : a.1 * g = u₂ := by by_contra h; exact h₂ (by simp [h])
      subst hu₁; subst hu₂; rcases hEq with ⟨rfl, rfl⟩; rfl
    · simp at hEq
    · simp at hEq
    · simp only [Sum.elim_inr, Prod.mk.injEq, true_and] at hEq
      have hu₁ : g * b.1 = u₁ := by by_contra h; exact h₁ (by simp [h])
      have hu₂ : g * b.1 = u₂ := by by_contra h; exact h₂ (by simp [h])
      subst hu₁; subst hu₂; rcases hEq with ⟨rfl, rfl⟩; rfl
  simpa [Fintype.card_prod, Fintype.card_sum] using hle

/-- Lower bound on the logical qubit dimension `logicalQubits` of `leftRightTannerCSSCode`. -/
theorem logicalQubits_leftRightTannerCSSCode_ge [Fintype rA] [Fintype sA] [Fintype rB] [Fintype sB]
    (C : LeftRightCayleySquare G) (HA : Matrix rA C.A (ZMod 2)) (GA : Matrix sA C.A (ZMod 2))
    (HB : Matrix rB C.B (ZMod 2)) (GB : Matrix sB C.B (ZMod 2))
    (hA_orth : HA * GAᵀ = 0) (hB_orth : HB * GBᵀ = 0) :
    Fintype.card G * (Fintype.card C.A * Fintype.card C.B) -
        2 * Fintype.card G * (Fintype.card rA * Fintype.card rB +
          Fintype.card sA * Fintype.card sB) ≤
      (leftRightTannerCSSCode C HA GA HB GB hA_orth hB_orth).logicalQubits := by
  let Q := leftRightTannerCSSCode C HA GA HB GB hA_orth hB_orth
  have hrX : Q.checkX.rank ≤ 2 * Fintype.card G * (Fintype.card rA * Fintype.card rB) := by
    refine (Matrix.rank_le_card_height _).trans_eq ?_
    simp only [Fintype.card_prod, Fintype.card_sum]; ring
  have hrZ : Q.checkZ.rank ≤ 2 * Fintype.card G * (Fintype.card sA * Fintype.card sB) := by
    refine (Matrix.rank_le_card_height _).trans_eq ?_
    simp only [Fintype.card_prod, Fintype.card_sum]; ring
  have hdim : Q.logicalQubits =
      Fintype.card G * (Fintype.card C.A * Fintype.card C.B) - Q.checkX.rank - Q.checkZ.rank := by
    rw [TauCeti.CSSCode.logicalQubits_def, Fintype.card_prod, Fintype.card_prod]
  rw [hdim]
  have hmul : 2 * Fintype.card G *
        (Fintype.card rA * Fintype.card rB + Fintype.card sA * Fintype.card sB) =
      2 * Fintype.card G * (Fintype.card rA * Fintype.card rB) +
        2 * Fintype.card G * (Fintype.card sA * Fintype.card sB) := by ring
  omega

/-- Positivity of `logicalQubits` under `2 * (|rA| * |rB| + |sA| * |sB|) < |C.A| * |C.B|`. -/
theorem logicalQubits_leftRightTannerCSSCode_pos
    [Fintype rA] [Fintype sA] [Fintype rB] [Fintype sB]
    (C : LeftRightCayleySquare G)
    (HA : Matrix rA C.A (ZMod 2)) (GA : Matrix sA C.A (ZMod 2))
    (HB : Matrix rB C.B (ZMod 2)) (GB : Matrix sB C.B (ZMod 2))
    (hA_orth : HA * GAᵀ = 0) (hB_orth : HB * GBᵀ = 0)
    (hrate : 2 * (Fintype.card rA * Fintype.card rB + Fintype.card sA * Fintype.card sB) <
      Fintype.card C.A * Fintype.card C.B) :
    0 < (leftRightTannerCSSCode C HA GA HB GB hA_orth hB_orth).logicalQubits := by
  have hge := logicalQubits_leftRightTannerCSSCode_ge C HA GA HB GB hA_orth hB_orth
  have hlt : 2 * Fintype.card G *
      (Fintype.card rA * Fintype.card rB + Fintype.card sA * Fintype.card sB) <
      Fintype.card G * (Fintype.card C.A * Fintype.card C.B) := by
    calc 2 * Fintype.card G *
          (Fintype.card rA * Fintype.card rB + Fintype.card sA * Fintype.card sB)
      _ = Fintype.card G *
            (2 * (Fintype.card rA * Fintype.card rB + Fintype.card sA * Fintype.card sB)) := by
          ring
      _ < Fintype.card G * (Fintype.card C.A * Fintype.card C.B) :=
          Nat.mul_lt_mul_of_pos_left hrate Fintype.card_pos
  omega

/-- Logical dimension lower bound `(2 kA - |C.A|) * (2 kB - |C.B|) * |G|` and positivity for
`leverrierZemorTannerCSSCode` when `|C.A| < 2 * kA` and `|C.B| < 2 * kB`. -/
theorem logicalQubits_leverrierZemor_pos (C : LeftRightCayleySquare G) {kA kB : ℕ}
    (hkA_le : kA ≤ Fintype.card C.A) (hkB_le : kB ≤ Fintype.card C.B)
    (hkA : Fintype.card C.A < 2 * kA) (hkB : Fintype.card C.B < 2 * kB)
    (HA : Matrix (Fin (Fintype.card C.A - kA)) C.A (ZMod 2))
    (GA : Matrix (Fin kA) C.A (ZMod 2))
    (HB : Matrix (Fin (Fintype.card C.B - kB)) C.B (ZMod 2))
    (GB : Matrix (Fin kB) C.B (ZMod 2))
    (hA_orth : HA * GAᵀ = 0) (hB_orth : HB * GBᵀ = 0) :
    (2 * kA - Fintype.card C.A) * (2 * kB - Fintype.card C.B) * Fintype.card G ≤
      (leverrierZemorTannerCSSCode C HA GA HB GB hA_orth hB_orth).logicalQubits ∧
    0 < (leverrierZemorTannerCSSCode C HA GA HB GB hA_orth hB_orth).logicalQubits := by
  have hge := logicalQubits_leftRightTannerCSSCode_ge C GA HA HB GB
    (by simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hA_orth)
    hB_orth
  simp only [Fintype.card_fin] at hge
  have h1 : 2 * (kA * (Fintype.card C.B - kB) + (Fintype.card C.A - kA) * kB) ≤
      Fintype.card C.A * Fintype.card C.B := by
    zify [hkA_le, hkB_le]; nlinarith
  have h2 : 2 * Fintype.card G * (kA * (Fintype.card C.B - kB) + (Fintype.card C.A - kA) * kB) ≤
      Fintype.card G * (Fintype.card C.A * Fintype.card C.B) := by
    calc 2 * Fintype.card G * (kA * (Fintype.card C.B - kB) + (Fintype.card C.A - kA) * kB)
      _ = Fintype.card G *
            (2 * (kA * (Fintype.card C.B - kB) + (Fintype.card C.A - kA) * kB)) := by ring
      _ ≤ Fintype.card G * (Fintype.card C.A * Fintype.card C.B) := Nat.mul_le_mul_left _ h1
  have hid : (((2 * kA - Fintype.card C.A) * (2 * kB - Fintype.card C.B) *
        Fintype.card G : ℕ) : ℤ) =
      ((Fintype.card G * (Fintype.card C.A * Fintype.card C.B) -
        2 * Fintype.card G * (kA * (Fintype.card C.B - kB) +
          (Fintype.card C.A - kA) * kB) : ℕ) : ℤ) := by
    zify [hkA_le, hkB_le, hkA.le, hkB.le, h2]; ring
  have hpos : 0 < (2 * kA - Fintype.card C.A) * (2 * kB - Fintype.card C.B) * Fintype.card G :=
    Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt hkA) (Nat.sub_pos_of_lt hkB)) Fintype.card_pos
  have hbound : (2 * kA - Fintype.card C.A) * (2 * kB - Fintype.card C.B) * Fintype.card G ≤
      (leverrierZemorTannerCSSCode C HA GA HB GB hA_orth hB_orth).logicalQubits := by
    rw [Nat.cast_inj.mp hid]; exact hge
  exact ⟨hbound, lt_of_lt_of_le hpos hbound⟩

private lemma isLocallyTestableCode_checkedBy_of_link {ι ρ : Type*} [Fintype ι]
    [Fintype ρ] [Nonempty ρ] (H : Matrix ρ ι (ZMod 2)) {q : ℕ}
    (pos : ρ → Fin q → ι) (hpos_inj : ∀ r, Function.Injective (pos r))
    (hsupp : ∀ r j, H r j ≠ 0 → j ∈ Set.range (pos r))
    {ρs : ℝ} (hρs : ρs ≤ (1 : ℝ) / Fintype.card ρ) :
    IsLocallyTestableCode (H.checkedBy : Set (ι → ZMod 2)) q ρs := by
  classical
  let rule : ρ → LocalQueryRule (ZMod 2) ι q := fun r ↦
    { queries := pos r
      decideView := fun v ↦ decide ((∑ k : Fin q, H r (pos r k) * v k) = 0) }
  have hrule : ∀ r (w : ι → ZMod 2), (rule r).accepts w = decide ((H *ᵥ w) r = 0) := by
    intro r w
    simp only [LocalQueryRule.accepts_apply, rule, Function.comp_apply]
    have hsum : (∑ k : Fin q, H r (pos r k) * w (pos r k)) = (H *ᵥ w) r := by
      rw [Matrix.mulVec, dotProduct,
        ← Finset.sum_image (f := fun j ↦ H r j * w j) (fun a _ b _ h ↦ hpos_inj r h)]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have h0 : H r j = 0 := by
        by_contra hne
        obtain ⟨k, hk⟩ := hsupp r j hne
        exact hj (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
      simp [h0]
    rw [hsum]
  let uni : PMF ρ := PMF.ofFintype (fun _ ↦ (Fintype.card ρ : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))
  let T : LocalTester (ZMod 2) ι q := ⟨uni.map rule⟩
  rw [isLocallyTestableCode_iff]
  refine ⟨T, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  -- Completeness
  · rw [LocalTester.acceptProb_eq_one_iff]
    intro R hR
    rw [PMF.support_map] at hR
    obtain ⟨r, _, rfl⟩ := hR
    rw [hrule, Matrix.mem_checkedBy_iff.mp hw, Pi.zero_apply]
    rfl
  -- Soundness
  · obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp fun h0 ↦ hw (Matrix.mem_checkedBy_iff.mpr h0)
    simp only [Pi.zero_apply] at hr₀
    have hcomp : T.dist.map (fun R ↦ R.accepts w) = uni.map (fun r ↦ decide ((H *ᵥ w) r = 0)) := by
      change (uni.map rule).map (fun R ↦ R.accepts w) = _
      rw [PMF.map_comp]
      exact congrArg (uni.map ·) (funext fun r ↦ hrule r w)
    have huni_apply : ∀ r : ρ, uni r = (Fintype.card ρ : ℝ≥0∞)⁻¹ := fun r ↦
      PMF.ofFintype_apply _ r
    have hrej_ge : (1 : ℝ) / Fintype.card ρ ≤ T.rejectProb w := by
      rw [LocalTester.rejectProb_def, hcomp, PMF.map_apply, tsum_fintype]
      have hterm : uni r₀ ≤ ∑ r : ρ, if false = decide ((H *ᵥ w) r = 0) then uni r else 0 := by
        calc uni r₀
          _ = if false = decide ((H *ᵥ w) r₀ = 0) then uni r₀ else 0 := by simp [hr₀]
          _ ≤ ∑ r : ρ, if false = decide ((H *ᵥ w) r = 0) then uni r else 0 :=
              Finset.single_le_sum
                (f := fun r : ρ ↦ if false = decide ((H *ᵥ w) r = 0) then uni r else 0)
                (fun _ _ ↦ by positivity) (Finset.mem_univ r₀)
      have hne_top : (∑ r : ρ, if false = decide ((H *ᵥ w) r = 0) then uni r else 0) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun r _ ↦ by
          split_ifs
          · rw [huni_apply]
            exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          · exact ENNReal.zero_ne_top
      simpa [huni_apply, ENNReal.toReal_inv, one_div] using ENNReal.toReal_mono hne_top hterm
    rcases eq_or_ne (Fintype.card ι) 0 with hcard0 | hcard_pos
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
      exact absurd (Matrix.mem_checkedBy_iff.mpr (by ext r; simp [Matrix.mulVec, dotProduct])) hw
    · have hcard_gt : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard_pos)
      have hfrac_le :
          (TauCeti.hammingDistInf w (H.checkedBy : Set (ι → ZMod 2)) : ℝ) / Fintype.card ι ≤ 1 :=
        (div_le_one hcard_gt).mpr (by exact_mod_cast TauCeti.hammingDistInf_le_card w _)
      have hfrac_nonneg :
          0 ≤ (TauCeti.hammingDistInf w (H.checkedBy : Set (ι → ZMod 2)) : ℝ) / Fintype.card ι :=
        by positivity
      by_cases hρ_neg : 0 ≤ ρs
      · calc ρs * (TauCeti.hammingDistInf w (H.checkedBy : Set (ι → ZMod 2)) : ℝ) / Fintype.card ι
          _ = ρs * ((TauCeti.hammingDistInf w _ : ℝ) / Fintype.card ι) := mul_div_assoc _ _ _
          _ ≤ ρs * 1 := mul_le_mul_of_nonneg_left hfrac_le hρ_neg
          _ ≤ T.rejectProb w := (mul_one ρs).symm ▸ hρs.trans hrej_ge
      · rw [mul_div_assoc]
        exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hρ_neg) hfrac_nonneg).trans
          (LocalTester.rejectProb_nonneg T w)

/-- Every Quantum Tanner CSS code with nonempty local check spaces is `(|C.A| * |C.B|)`-query
locally testable as a CSS code with soundness `(2 * |G| * max (|rA| * |rB|) (|sA| * |sB|))⁻¹`. -/
theorem isLocallyTestableCSSCode_leftRightTannerCSSCode
    [Fintype rA] [Fintype sA] [Fintype rB] [Fintype sB]
    (C : LeftRightCayleySquare G) [Nonempty rA] [Nonempty sA] [Nonempty rB] [Nonempty sB]
    (HA : Matrix rA C.A (ZMod 2)) (GA : Matrix sA C.A (ZMod 2))
    (HB : Matrix rB C.B (ZMod 2)) (GB : Matrix sB C.B (ZMod 2))
    (hA_orth : HA * GAᵀ = 0) (hB_orth : HB * GBᵀ = 0) :
    IsLocallyTestableCSSCode (leftRightTannerCSSCode C HA GA HB GB hA_orth hB_orth)
      (Fintype.card C.A * Fintype.card C.B)
      (1 / ((2 * Fintype.card G * max (Fintype.card rA * Fintype.card rB)
        (Fintype.card sA * Fintype.card sB) : ℕ) : ℝ)) := by
  let Q := leftRightTannerCSSCode C HA GA HB GB hA_orth hB_orth
  let q : ℕ := Fintype.card C.A * Fintype.card C.B
  let eAB : Fin q ≃ C.A × C.B := (Fintype.equivFinOfCardEq (Fintype.card_prod C.A C.B)).symm
  let posX : (G ⊕ G) × (rA × rB) → Fin q → G × C.A × C.B := fun row k ↦ match row.1 with
    | Sum.inl v => (C.localLinkEquiv (v, false, false) (eAB k)).1
    | Sum.inr v => (C.localLinkEquiv (v, true, true) (eAB k)).1
  let posZ : (G ⊕ G) × (sA × sB) → Fin q → G × C.A × C.B := fun row k ↦ match row.1 with
    | Sum.inl u => (C.localLinkEquiv (u, true, false) (eAB k)).1
    | Sum.inr u => (C.localLinkEquiv (u, false, true) (eAB k)).1
  have hposX_inj : ∀ row, Function.Injective (posX row) := by
    rintro ⟨v | v, i, j⟩ k₁ k₂ hEq
    · exact eAB.injective ((C.localLinkEquiv (v, false, false)).injective (Subtype.ext hEq))
    · exact eAB.injective ((C.localLinkEquiv (v, true, true)).injective (Subtype.ext hEq))
  have hposZ_inj : ∀ row, Function.Injective (posZ row) := by
    rintro ⟨u | u, i', j'⟩ k₁ k₂ hEq
    · exact eAB.injective ((C.localLinkEquiv (u, true, false)).injective (Subtype.ext hEq))
    · exact eAB.injective ((C.localLinkEquiv (u, false, true)).injective (Subtype.ext hEq))
  have hsuppX : ∀ row sq, Q.checkX row sq ≠ 0 → sq ∈ Set.range (posX row) := by
    rintro ⟨v | v, i, j⟩ ⟨g, a, b⟩ hne
    · have hg : g = v := by by_contra h; exact hne (by simp [Q, h])
      subst hg; exact ⟨eAB.symm (a, b), by simp [posX]⟩
    · have hg : a.1 * g * b.1 = v := by by_contra h; exact hne (by simp [Q, h])
      exact ⟨eAB.symm (C.invA a, C.invB b), by simp [posX, ← hg, mul_assoc]⟩
  have hsuppZ : ∀ row sq, Q.checkZ row sq ≠ 0 → sq ∈ Set.range (posZ row) := by
    rintro ⟨u | u, i', j'⟩ ⟨g, a, b⟩ hne
    · have hu : a.1 * g = u := by by_contra h; exact hne (by simp [Q, h])
      exact ⟨eAB.symm (C.invA a, b), by simp [posZ, ← hu]⟩
    · have hu : g * b.1 = u := by by_contra h; exact hne (by simp [Q, h])
      exact ⟨eAB.symm (a, C.invB b), by simp [posZ, ← hu]⟩
  have hcardX_pos : (0 : ℝ) < Fintype.card ((G ⊕ G) × (rA × rB)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcardZ_pos : (0 : ℝ) < Fintype.card ((G ⊕ G) × (sA × sB)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hleX : (Fintype.card ((G ⊕ G) × (rA × rB)) : ℝ) ≤
      ((2 * Fintype.card G * max (Fintype.card rA * Fintype.card rB)
        (Fintype.card sA * Fintype.card sB) : ℕ) : ℝ) := by
    exact_mod_cast (by
      simp only [Fintype.card_prod, Fintype.card_sum, ← two_mul]
      exact Nat.mul_le_mul_left (2 * Fintype.card G) (le_max_left _ _))
  have hleZ : (Fintype.card ((G ⊕ G) × (sA × sB)) : ℝ) ≤
      ((2 * Fintype.card G * max (Fintype.card rA * Fintype.card rB)
        (Fintype.card sA * Fintype.card sB) : ℕ) : ℝ) := by
    exact_mod_cast (by
      simp only [Fintype.card_prod, Fintype.card_sum, ← two_mul]
      exact Nat.mul_le_mul_left (2 * Fintype.card G) (le_max_right _ _))
  rw [isLocallyTestableCSSCode_iff, TauCeti.CSSCode.codeX_def, TauCeti.CSSCode.codeZ_def]
  exact ⟨isLocallyTestableCode_checkedBy_of_link Q.checkZ posZ hposZ_inj hsuppZ
      (one_div_le_one_div_of_le hcardZ_pos hleZ),
    isLocallyTestableCode_checkedBy_of_link Q.checkX posX hposX_inj hsuppX
      (one_div_le_one_div_of_le hcardX_pos hleX)⟩

end WeightsAndRate

end QuantumTanner

/-! ### 2. Concrete Examples in `Equiv.Perm (Fin 3)` -/

section Examples

/-- All three transpositions in `Equiv.Perm (Fin 3)`. -/
def permThreeTranspositions : Finset (Equiv.Perm (Fin 3)) :=
  {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2}

/-- Definitional expansion of `permThreeTranspositions`. -/
theorem permThreeTranspositions_def :
    permThreeTranspositions = {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by rfl

/-- Both nontrivial 3-cycles in `Equiv.Perm (Fin 3)`. -/
def permThreeThreeCycles : Finset (Equiv.Perm (Fin 3)) :=
  {Equiv.swap 0 1 * Equiv.swap 1 2, (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹}

/-- Definitional expansion of `permThreeThreeCycles`. -/
theorem permThreeThreeCycles_def :
    permThreeThreeCycles =
      {Equiv.swap 0 1 * Equiv.swap 1 2, (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹} := by rfl

/-- `permThreeTranspositions` has cardinality `3`. -/
theorem card_permThreeTranspositions : permThreeTranspositions.card = 3 := by decide

/-- `permThreeThreeCycles` has cardinality `2`. -/
theorem card_permThreeThreeCycles : permThreeThreeCycles.card = 2 := by decide

/-- `permThreeTranspositions` is a symmetric generating set in `Equiv.Perm (Fin 3)`. -/
theorem isSymmetricGenSet_permThreeTranspositions :
    IsSymmetricGenSet permThreeTranspositions := by rw [isSymmetricGenSet_iff]; decide

/-- `permThreeThreeCycles` is a symmetric generating set in `Equiv.Perm (Fin 3)`. -/
theorem isSymmetricGenSet_permThreeThreeCycles :
    IsSymmetricGenSet permThreeThreeCycles := by rw [isSymmetricGenSet_iff]; decide

/-- Transpositions and 3-cycles in `Equiv.Perm (Fin 3)` satisfy Total No-Conjugacy. -/
theorem isTotalNoConjugacy_permThreeTranspositions_threeCycles :
    IsTotalNoConjugacy permThreeTranspositions permThreeThreeCycles := by
  rw [isTotalNoConjugacy_iff]
  intro a ha b hb g hag
  have hsa : Equiv.Perm.sign a = -1 := by
    simp only [permThreeTranspositions, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp
  have hsb : Equiv.Perm.sign b = 1 := by
    simp only [permThreeThreeCycles, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp
  have hsign := congrArg Equiv.Perm.sign hag
  simp only [map_mul, hsa, hsb, mul_one, neg_one_mul] at hsign
  have hunit := congrArg (fun u : ℤˣ ↦ (u : ℤ)) hsign
  simp only [Units.val_neg] at hunit
  have hnz : (Equiv.Perm.sign g : ℤ) ≠ 0 := Units.ne_zero _
  omega

/-- Concrete non-abelian Left-Right Cayley square complex on `Equiv.Perm (Fin 3)`. -/
def permThreeLeftRightCayleySquare : LeftRightCayleySquare (Equiv.Perm (Fin 3)) where
  A := permThreeTranspositions
  B := permThreeThreeCycles
  hA := isSymmetricGenSet_permThreeTranspositions
  hB := isSymmetricGenSet_permThreeThreeCycles
  noConj := isTotalNoConjugacy_permThreeTranspositions_threeCycles

/-- Definitional expansion of `permThreeLeftRightCayleySquare`. -/
theorem permThreeLeftRightCayleySquare_def :
    permThreeLeftRightCayleySquare =
      { A := permThreeTranspositions
        B := permThreeThreeCycles
        hA := isSymmetricGenSet_permThreeTranspositions
        hB := isSymmetricGenSet_permThreeThreeCycles
        noConj := isTotalNoConjugacy_permThreeTranspositions_threeCycles } := by rfl

@[simp] theorem permThreeLeftRightCayleySquare_A :
    permThreeLeftRightCayleySquare.A = permThreeTranspositions := by rfl

@[simp] theorem permThreeLeftRightCayleySquare_B :
    permThreeLeftRightCayleySquare.B = permThreeThreeCycles := by rfl

/-- Local `[3, 2, 2]` single-parity-check matrix `[1, 1, 1]` on `permThreeTranspositions`. -/
def permThreeLocalHA : Matrix (Fin 1) permThreeLeftRightCayleySquare.A (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `permThreeLocalHA`. -/
theorem permThreeLocalHA_def :
    permThreeLocalHA = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Weight-2 dual generator matrix `[1, 1, 0]` on `permThreeTranspositions`. -/
def permThreeLocalGA : Matrix (Fin 1) permThreeLeftRightCayleySquare.A (ZMod 2) :=
  Matrix.of fun _ a ↦ if a.1 = Equiv.swap 1 2 then 0 else 1

/-- Definitional expansion of `permThreeLocalGA`. -/
theorem permThreeLocalGA_def :
    permThreeLocalGA = Matrix.of fun _ a ↦ if a.1 = Equiv.swap 1 2 then 0 else 1 := by rfl

/-- Local `[2, 1, 2]` parity-check matrix `[1, 1]` on `permThreeThreeCycles`. -/
def permThreeLocalHB : Matrix (Fin 1) permThreeLeftRightCayleySquare.B (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `permThreeLocalHB`. -/
theorem permThreeLocalHB_def :
    permThreeLocalHB = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Local `[2, 1, 2]` generator matrix `[1, 1]` on `permThreeThreeCycles`. -/
def permThreeLocalGB : Matrix (Fin 1) permThreeLeftRightCayleySquare.B (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `permThreeLocalGB`. -/
theorem permThreeLocalGB_def :
    permThreeLocalGB = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Local `A`-code matrices satisfy `permThreeLocalHA * permThreeLocalGAᵀ = 0`. -/
theorem permThreeLocalHA_mul_GA_transpose :
    permThreeLocalHA * permThreeLocalGAᵀ = 0 := by decide

/-- Local `B`-code matrices satisfy `permThreeLocalHB * permThreeLocalGBᵀ = 0`. -/
theorem permThreeLocalHB_mul_GB_transpose :
    permThreeLocalHB * permThreeLocalGBᵀ = 0 := by decide

/-- Concrete 36-qubit Quantum Tanner CSS code on `Equiv.Perm (Fin 3)`. -/
def permThreeLeftRightTannerCSSCode :
    TauCeti.CSSCode (ZMod 2) (Equiv.Perm (Fin 3) ×
        permThreeLeftRightCayleySquare.A × permThreeLeftRightCayleySquare.B)
      ((Equiv.Perm (Fin 3) ⊕ Equiv.Perm (Fin 3)) × (Fin 1 × Fin 1))
      ((Equiv.Perm (Fin 3) ⊕ Equiv.Perm (Fin 3)) × (Fin 1 × Fin 1)) :=
  leftRightTannerCSSCode permThreeLeftRightCayleySquare
    permThreeLocalHA permThreeLocalGA permThreeLocalHB permThreeLocalGB
    permThreeLocalHA_mul_GA_transpose permThreeLocalHB_mul_GB_transpose

/-- Definitional expansion of `permThreeLeftRightTannerCSSCode`. -/
theorem permThreeLeftRightTannerCSSCode_def :
    permThreeLeftRightTannerCSSCode =
      leftRightTannerCSSCode permThreeLeftRightCayleySquare
        permThreeLocalHA permThreeLocalGA permThreeLocalHB permThreeLocalGB
        permThreeLocalHA_mul_GA_transpose permThreeLocalHB_mul_GB_transpose := by rfl

@[simp] theorem permThreeLeftRightTannerCSSCode_checkX :
    permThreeLeftRightTannerCSSCode.checkX =
      leftRightTannerCheckX permThreeLeftRightCayleySquare
        permThreeLocalHA permThreeLocalHB := by rfl

@[simp] theorem permThreeLeftRightTannerCSSCode_checkZ :
    permThreeLeftRightTannerCSSCode.checkZ =
      leftRightTannerCheckZ permThreeLeftRightCayleySquare
        permThreeLocalGA permThreeLocalGB := by rfl

private lemma card_permThree : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide

private lemma card_permThreeLeftRightCayleySquare_A :
    Fintype.card permThreeLeftRightCayleySquare.A = 3 := by
  rw [Fintype.card_coe, permThreeLeftRightCayleySquare_A, card_permThreeTranspositions]

private lemma card_permThreeLeftRightCayleySquare_B :
    Fintype.card permThreeLeftRightCayleySquare.B = 2 := by
  rw [Fintype.card_coe, permThreeLeftRightCayleySquare_B, card_permThreeThreeCycles]

/-- The 36-qubit $S_3$ Quantum Tanner CSS code encodes at least `12` logical qubits. -/
theorem permThreeLeftRightTannerCSSCode_logicalQubits_ge :
    12 ≤ permThreeLeftRightTannerCSSCode.logicalQubits := by
  have hge := logicalQubits_leftRightTannerCSSCode_ge permThreeLeftRightCayleySquare
    permThreeLocalHA permThreeLocalGA permThreeLocalHB permThreeLocalGB
    permThreeLocalHA_mul_GA_transpose permThreeLocalHB_mul_GB_transpose
  simp only [card_permThree, card_permThreeLeftRightCayleySquare_A,
    card_permThreeLeftRightCayleySquare_B, Fintype.card_fin] at hge
  exact le_trans (by norm_num) hge

/-- The 36-qubit $S_3$ Quantum Tanner CSS code has strictly positive logical dimension and
minimum distance. -/
theorem permThreeLeftRightTannerCSSCode_pos :
    0 < permThreeLeftRightTannerCSSCode.logicalQubits ∧
    0 < permThreeLeftRightTannerCSSCode.minDist := by
  have hk : 0 < permThreeLeftRightTannerCSSCode.logicalQubits :=
    lt_of_lt_of_le (by norm_num) permThreeLeftRightTannerCSSCode_logicalQubits_ge
  exact ⟨hk, permThreeLeftRightTannerCSSCode.minDist_pos hk⟩

/-- Both global parity-check matrices `checkX` and `checkZ` of `permThreeLeftRightTannerCSSCode`
are nonzero. -/
theorem permThreeLeftRightTannerCSSCode_checks_ne_zero :
    permThreeLeftRightTannerCSSCode.checkX ≠ 0 ∧ permThreeLeftRightTannerCSSCode.checkZ ≠ 0 := by
  have hX : permThreeLeftRightTannerCSSCode.checkX ≠ 0 := by
    intro h0
    have hentry := congrFun (congrFun h0 (Sum.inl 1, (0, 0)))
      (1, ⟨Equiv.swap 0 1, by decide⟩, ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide⟩)
    simp [permThreeLeftRightTannerCSSCode_checkX, permThreeLocalHA, permThreeLocalHB] at hentry
  have hZ : permThreeLeftRightTannerCSSCode.checkZ ≠ 0 := by
    intro h0
    have hentry := congrFun (congrFun h0 (Sum.inr 1, (0, 0)))
      ((Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹,
        ⟨Equiv.swap 0 1, by decide⟩, ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide⟩)
    have hval : permThreeLeftRightTannerCSSCode.checkZ (Sum.inr 1, (0, 0))
        ((Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹,
          ⟨Equiv.swap 0 1, by decide⟩, ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide⟩) = 1 := by
      rw [permThreeLeftRightTannerCSSCode_checkZ, leftRightTannerCheckZ_inr]
      simp only [permThreeLocalGA, permThreeLocalGB, Matrix.of_apply, mul_one, inv_mul_cancel,
        ↓reduceIte]
      decide
    exact absurd (hval.symm.trans hentry) (by decide)
  exact ⟨hX, hZ⟩

/-- `permThreeLeftRightTannerCSSCode` is `6`-query locally testable as a CSS code with soundness
`1 / 12`. -/
theorem isLocallyTestableCSSCode_permThreeLeftRightTannerCSSCode :
    IsLocallyTestableCSSCode permThreeLeftRightTannerCSSCode 6 (1 / 12) := by
  have hltc := isLocallyTestableCSSCode_leftRightTannerCSSCode permThreeLeftRightCayleySquare
    permThreeLocalHA permThreeLocalGA permThreeLocalHB permThreeLocalGB
    permThreeLocalHA_mul_GA_transpose permThreeLocalHB_mul_GB_transpose
  rw [card_permThree, card_permThreeLeftRightCayleySquare_A,
    card_permThreeLeftRightCayleySquare_B, Fintype.card_fin] at hltc
  norm_num at hltc
  exact hltc

/-- Example in `Equiv.Perm (Fin 3)`: disjoint symmetric generating sets `{swap 0 1}` and
`{swap 1 2}` fail `IsTotalNoConjugacy`. -/
theorem not_isTotalNoConjugacy_permThree_swaps :
    let A : Finset (Equiv.Perm (Fin 3)) := {Equiv.swap 0 1}
    let B : Finset (Equiv.Perm (Fin 3)) := {Equiv.swap 1 2}
    IsSymmetricGenSet A ∧ IsSymmetricGenSet B ∧ Disjoint A B ∧ ¬ IsTotalNoConjugacy A B := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · rw [isSymmetricGenSet_iff]; decide
  · rw [isSymmetricGenSet_iff]; decide
  · rw [isTotalNoConjugacy_iff]; decide

/-- Counterexample showing that CSS orthogonality can fail without local orthogonality. -/
theorem not_leftRightTannerCSS_without_local_orth :
    let HA : Matrix (Fin 1) permThreeLeftRightCayleySquare.A (ZMod 2) := Matrix.of fun _ _ ↦ 1
    let GA : Matrix (Fin 1) permThreeLeftRightCayleySquare.A (ZMod 2) := Matrix.of fun _ _ ↦ 1
    let HB : Matrix (Fin 1) permThreeLeftRightCayleySquare.B (ZMod 2) := Matrix.of fun _ _ ↦ 1
    let GB : Matrix (Fin 1) permThreeLeftRightCayleySquare.B (ZMod 2) := Matrix.of fun _ _ ↦ 1
    leftRightTannerCheckX permThreeLeftRightCayleySquare HA HB *
      (leftRightTannerCheckZ permThreeLeftRightCayleySquare GA GB)ᵀ ≠ 0 := by
  intro HA GA HB GB h0
  let c₃ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hc₃ : c₃ ∈ permThreeLeftRightCayleySquare.B := by decide
  have h := congrFun (congrFun h0 (Sum.inl 1, (0, 0))) (Sum.inr c₃, (0, 0))
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_prod_type,
    leftRightTannerCheckX_inl, leftRightTannerCheckZ_inr] at h
  have hsum : (∑ g : Equiv.Perm (Fin 3), ∑ a : permThreeLeftRightCayleySquare.A,
      ∑ b : permThreeLeftRightCayleySquare.B,
        (if g = 1 then HA 0 a * HB 0 b else 0) *
        (if g * b.1 = c₃ then GA 0 a * GB 0 (permThreeLeftRightCayleySquare.invB b) else 0)) =
      (1 : ZMod 2) := by
    rw [Finset.sum_eq_single 1 (fun g _ hg ↦ by simp [hg]) (fun h1 ↦ absurd (Finset.mem_univ _) h1)]
    simp only [↓reduceIte, one_mul, HA, GA, HB, GB, Matrix.of_apply, mul_one]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single ⟨c₃, hc₃⟩
      (fun b _ hb ↦ by have hne : b.1 ≠ c₃ := fun hEq ↦ hb (Subtype.ext hEq); simp [hne])
      (fun h1 ↦ absurd (Finset.mem_univ _) h1)]
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      permThreeLeftRightCayleySquare_A, card_permThreeTranspositions]
    decide
  have h10 : (1 : ZMod 2) = 0 := by simpa [Fintype.sum_prod_type] using hsum.symm.trans h
  exact absurd h10 (by decide)

end Examples

end PaperLib.InformationTheory
