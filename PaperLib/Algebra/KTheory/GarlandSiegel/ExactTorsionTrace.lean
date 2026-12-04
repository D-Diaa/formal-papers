/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Alternating Cyclic Matrix Traces and Abelian Torsion Exactness

This module establishes two families of algebraic lemmas under standard Lean axioms:

1. **Cyclic shift invariance and even-degree alternating trace vanishing**:
   over any commutative semiring `R`, cyclically rotating the factors of an `(n + 1)`-fold
   `N × N` matrix product preserves its trace (`trace_prod_ofFn_finRotate`). Over any ring `R`,
   the alternating cyclic matrix trace `cyclicAltTrace N m X` vanishes whenever an odd permutation
   preserves all factor-product traces (`cyclicAltTrace_eq_zero_of_sign_neg_one`), which implies
   unconditional vanishing `cyclicAltTrace N (2 * m) X = 0` for all `1 ≤ m` over every commutative
   ring `R` (including characteristic `2`).
2. **Exact-sequence torsion propagation and rational base change**:
   exactness of `A →+ B →+ C` propagates torsionness from `A` and `C` to `B` across arbitrary
   universes (`isAddTorsion_of_exact`, `mem_addTorsionSubgroup_of_exact`), every torsion abelian
   group `A` has trivial rational base change `ℚ ⊗[ℤ] A` (`subsingleton_ratTensor_of_isAddTorsion`,
   `subsingleton_ratTensor`), and every finitely generated torsion abelian group is both finite and
   rationally trivial (`finite_and_subsingleton_of_fg_torsion`).

## Main definitions

* `PaperLib.Algebra.KTheory.GarlandSiegel.ExactTorsionTrace.cyclicAltTrace`: the alternating
  cyclic trace `∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • tr(X_{σ 0} ⋯ X_{σ (m - 1)})`
  on `m`-tuples of `N × N` matrices over a ring `R`.

## Main results

* `PaperLib.Algebra.KTheory.GarlandSiegel.ExactTorsionTrace.trace_prod_ofFn_finRotate`:
  cyclic shift invariance of `Matrix.trace` on `(n + 1)`-fold matrix products.
* `PaperLib.Algebra.KTheory.GarlandSiegel.ExactTorsionTrace.cyclicAltTrace_eq_zero_of_sign_neg_one`:
  vanishing of `cyclicAltTrace` in the presence of a trace-preserving odd permutation.
* `PaperLib.Algebra.KTheory.GarlandSiegel.ExactTorsionTrace.cyclicAltTrace_even_eq_zero`:
  unconditional vanishing of even-degree alternating cyclic matrix traces over any commutative ring.
* `PaperLib.Algebra.KTheory.GarlandSiegel.ExactTorsionTrace.isAddTorsion_of_exact`,
  `PaperLib.Algebra.KTheory.GarlandSiegel.ExactTorsionTrace.mem_addTorsionSubgroup_of_exact`:
  propagation of additive torsion across an exact sequence `A →+ B →+ C`.
* `PaperLib.Algebra.KTheory.GarlandSiegel.ExactTorsionTrace.subsingleton_ratTensor_of_isAddTorsion`,
  `PaperLib.Algebra.KTheory.GarlandSiegel.ExactTorsionTrace.subsingleton_ratTensor`,
  `PaperLib.Algebra.KTheory.GarlandSiegel.ExactTorsionTrace.finite_and_subsingleton_of_fg_torsion`:
  triviality of `ℚ ⊗[ℤ] A` for torsion abelian groups and finiteness for finitely generated ones.

## References

* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics 211, Springer, New York, 2002,
  doi:10.1007/978-1-4613-0041-0.
* J.-L. Loday, *Cyclic Homology*, 2nd ed., Grundlehren der mathematischen Wissenschaften 301,
  Springer, Berlin, 1998, doi:10.1007/978-3-662-11389-9.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, doi:10.1017/cbo9781139644136.

## Tags

matrix trace, alternating sum, cyclic permutation, exact sequence, torsion abelian group,
rational tensor product
-/

public noncomputable section

open Matrix
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open scoped BigOperators TensorProduct

namespace PaperLib.Algebra.KTheory.GarlandSiegel.ExactTorsionTrace

universe u v w

/-! ### 1. Cyclic Matrix Product Shift and Even-Degree Alternating Trace Vanishing -/

/-- Alternating cyclic matrix trace `∑_{σ ∈ S_m} sgn(σ) • tr(X_{σ(0)} ⋯ X_{σ(m-1)})` on `m`-tuples
of `N × N` matrices over a ring `R`. -/
@[expose]
def cyclicAltTrace {R : Type u} [Ring R] (N m : ℕ) (X : Fin m → Matrix (Fin N) (Fin N) R) : R :=
  ∑ σ : Equiv.Perm (Fin m),
    (Equiv.Perm.sign σ : ℤ) • ((List.ofFn fun k : Fin m ↦ X (σ k)).prod).trace

/-- In degree `0`, the alternating cyclic trace of the empty tuple of `N × N` matrices equals
`(N : R)`, the trace of the `N × N` identity matrix. -/
@[scoped simp]
theorem cyclicAltTrace_zero {R : Type u} [Ring R] (N : ℕ)
    (X : Fin 0 → Matrix (Fin N) (Fin N) R) :
    cyclicAltTrace N 0 X = (N : R) := by
  simp [cyclicAltTrace, Matrix.trace_one]

/-- In degree `1`, the alternating cyclic trace of a single `N × N` matrix is its trace. -/
@[scoped simp]
theorem cyclicAltTrace_one {R : Type u} [Ring R] (N : ℕ)
    (X : Fin 1 → Matrix (Fin N) (Fin N) R) :
    cyclicAltTrace N 1 X = (X 0).trace := by
  simp [cyclicAltTrace]

/-- Rotating the factors of an `(n + 1)`-fold matrix product over a commutative semiring `R` by
`finRotate (n + 1)` preserves `Matrix.trace`. -/
theorem trace_prod_ofFn_finRotate {R : Type u} [CommSemiring R] (N n : ℕ)
    (Y : Fin (n + 1) → Matrix (Fin N) (Fin N) R) :
    ((List.ofFn fun i : Fin (n + 1) ↦ Y (finRotate (n + 1) i)).prod).trace =
      ((List.ofFn Y).prod).trace := by
  have hcast : ∀ j : Fin n, finRotate (n + 1) j.castSucc = j.succ := by
    intro j
    apply Fin.ext
    have hne : j.castSucc ≠ Fin.last n := ne_of_lt (Fin.castSucc_lt_last j)
    rw [coe_finRotate_of_ne_last hne, Fin.val_castSucc, Fin.val_succ]
  have hrot : List.ofFn (fun i : Fin (n + 1) ↦ Y (finRotate (n + 1) i)) =
      (List.ofFn fun j : Fin n ↦ Y j.succ) ++ [Y 0] := by
    rw [List.ofFn_succ', List.concat_eq_append, finRotate_last]
    congr 2
    funext j
    rw [hcast j]
  rw [hrot, List.prod_append, List.prod_cons, List.prod_nil, mul_one, List.ofFn_succ,
    List.prod_cons]
  exact Matrix.trace_mul_comm _ (Y 0)

/-- Over any ring `R`, `cyclicAltTrace N m X` vanishes whenever an odd permutation `τ` preserves
every permuted factor-product trace `tr(X_{σ(0)} ⋯ X_{σ(m-1)})`. -/
theorem cyclicAltTrace_eq_zero_of_sign_neg_one {R : Type u} [Ring R] (N m : ℕ)
    (X : Fin m → Matrix (Fin N) (Fin N) R) (τ : Equiv.Perm (Fin m))
    (hsign : Equiv.Perm.sign τ = -1)
    (htr : ∀ σ : Equiv.Perm (Fin m),
      ((List.ofFn fun k : Fin m ↦ X ((σ * τ) k)).prod).trace =
        ((List.ofFn fun k : Fin m ↦ X (σ k)).prod).trace) :
    cyclicAltTrace N m X = 0 := by
  classical
  let f : Equiv.Perm (Fin m) → R := fun σ ↦
    ((List.ofFn fun k : Fin m ↦ X (σ k)).prod).trace
  let evenPerms : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter fun σ ↦ Equiv.Perm.sign σ = 1
  let oddPerms : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter fun σ ↦ ¬ Equiv.Perm.sign σ = 1
  have hsplit : cyclicAltTrace N m X =
      (∑ σ ∈ evenPerms, (Equiv.Perm.sign σ : ℤ) • f σ) +
        (∑ σ ∈ oddPerms, (Equiv.Perm.sign σ : ℤ) • f σ) := by
    unfold cyclicAltTrace
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun σ : Equiv.Perm (Fin m) ↦ Equiv.Perm.sign σ = 1)
      (fun σ ↦ (Equiv.Perm.sign σ : ℤ) • f σ)).symm
  have heven : ∑ σ ∈ evenPerms, (Equiv.Perm.sign σ : ℤ) • f σ = ∑ σ ∈ evenPerms, f σ := by
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hs : Equiv.Perm.sign σ = 1 := (Finset.mem_filter.mp hσ).right
    rw [hs, Units.val_one, one_zsmul]
  have hodd : ∑ σ ∈ oddPerms, (Equiv.Perm.sign σ : ℤ) • f σ = -(∑ σ ∈ evenPerms, f σ) := by
    have hneg : ∑ σ ∈ oddPerms, (Equiv.Perm.sign σ : ℤ) • f σ = -(∑ σ ∈ oddPerms, f σ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      have hne : Equiv.Perm.sign σ ≠ 1 := (Finset.mem_filter.mp hσ).right
      have hs : Equiv.Perm.sign σ = -1 := (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_left hne
      rw [hs, Units.val_neg, Units.val_one, neg_one_zsmul]
    rw [hneg]
    congr 1
    refine (Finset.sum_nbij' (fun σ ↦ σ * τ) (fun σ ↦ σ * τ⁻¹) ?_ ?_ ?_ ?_ ?_).symm
    · intro σ hσ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hs : Equiv.Perm.sign σ = 1 := (Finset.mem_filter.mp hσ).right
      rw [map_mul, hs, hsign, one_mul]
      decide
    · intro σ hσ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hne : Equiv.Perm.sign σ ≠ 1 := (Finset.mem_filter.mp hσ).right
      have hs : Equiv.Perm.sign σ = -1 := (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_left hne
      have hinv : Equiv.Perm.sign τ⁻¹ = -1 := by
        rw [map_inv, hsign, inv_neg, inv_one]
      rw [map_mul, hs, hinv, neg_mul_neg, one_mul]
    · intro σ _
      exact mul_inv_cancel_right σ τ
    · intro σ _
      exact inv_mul_cancel_right σ τ
    · intro σ _
      exact (htr σ).symm
  rw [hsplit, heven, hodd, add_neg_cancel]

/-- Every even-degree alternating cyclic matrix trace `cyclicAltTrace N (2 * m) X` over any
commutative ring `R` vanishes identically whenever `1 ≤ m`. -/
theorem cyclicAltTrace_even_eq_zero {R : Type u} [CommRing R] (N : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (X : Fin (2 * m) → Matrix (Fin N) (Fin N) R) :
    cyclicAltTrace N (2 * m) X = 0 := by
  cases m with
  | zero => omega
  | succ d =>
    have hc_sign : Equiv.Perm.sign (finRotate (2 * d + 2)) = -1 := by
      rw [sign_finRotate]
      change (-1 : ℤˣ) ^ (2 * d + 1) = -1
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    exact cyclicAltTrace_eq_zero_of_sign_neg_one N (2 * d + 2) X (finRotate (2 * d + 2)) hc_sign
      fun σ ↦ trace_prod_ofFn_finRotate N (2 * d + 1) (fun k ↦ X (σ k))

/-! ### 2. Exact-Sequence Torsion Propagation and Rational Tensor Triviality -/

/-- Membership in `addTorsionSubgroup A` is equivalent to Mathlib's `IsOfFinAddOrder`. -/
theorem mem_addTorsionSubgroup_iff_isOfFinAddOrder {A : Type u} [AddCommGroup A] {a : A} :
    a ∈ addTorsionSubgroup A ↔ IsOfFinAddOrder a :=
  isOfFinAddOrder_iff_nsmul_eq_zero.symm

/-- Every element of `A` lies in `addTorsionSubgroup A` if and only if `IsAddTorsion A`. -/
theorem forall_mem_addTorsionSubgroup_iff_isAddTorsion {A : Type u} [AddCommGroup A] :
    (∀ a : A, a ∈ addTorsionSubgroup A) ↔ IsAddTorsion A :=
  forall_congr' fun _ ↦ mem_addTorsionSubgroup_iff_isOfFinAddOrder

/-- Exactness `Function.Exact f g` of additive monoid homomorphisms `A →+ B →+ C` propagates
`IsAddTorsion` from `A` and `C` to `B` across independent universes. -/
theorem isAddTorsion_of_exact {A : Type u} {B : Type v} {C : Type w}
    [AddMonoid A] [AddMonoid B] [AddMonoid C] (f : A →+ B) (g : B →+ C)
    (hEx : Function.Exact f g) (hA : IsAddTorsion A) (hC : IsAddTorsion C) :
    IsAddTorsion B := by
  intro b
  obtain ⟨n, hn, hgb⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hC (g b))
  have hgn : g (n • b) = 0 := by
    rw [map_nsmul, hgb]
  obtain ⟨a, ha⟩ := (hEx (n • b)).mp hgn
  obtain ⟨m, hm, hma⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hA a)
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_nsmul', ← ha, ← map_nsmul, hma, map_zero]

/-- Exactness `Function.Exact f g` of additive homomorphisms `A →+ B →+ C` between abelian groups
propagates membership in `addTorsionSubgroup` from `A` and `C` to `B` across independent
universes. -/
theorem mem_addTorsionSubgroup_of_exact {A : Type u} {B : Type v} {C : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C)
    (hEx : Function.Exact f g) (hA : ∀ a : A, a ∈ addTorsionSubgroup A)
    (hC : ∀ c : C, c ∈ addTorsionSubgroup C) (b : B) :
    b ∈ addTorsionSubgroup B :=
  (mem_addTorsionSubgroup_iff_isOfFinAddOrder).mpr <|
    isAddTorsion_of_exact f g hEx
      (forall_mem_addTorsionSubgroup_iff_isAddTorsion.mp hA)
      (forall_mem_addTorsionSubgroup_iff_isAddTorsion.mp hC) b

/-- Rational base change `ℚ ⊗[ℤ] A` is a subsingleton whenever `A` is an additive torsion abelian
group (`IsAddTorsion A`). -/
theorem subsingleton_ratTensor_of_isAddTorsion (A : Type u) [AddCommGroup A]
    (hA : IsAddTorsion A) :
    Subsingleton (ℚ ⊗[ℤ] A) := by
  have hzero : ∀ z : ℚ ⊗[ℤ] A, z = 0 := by
    intro z
    refine TensorProduct.inductionOn (motive := fun w ↦ w = 0) z
      (fun q a ↦ ?_) (fun x y hx hy ↦ ?_)
    · obtain ⟨n, hn, hna⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hA a)
      have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hq : ((n : ℤ) • (q / (n : ℚ))) = q := by
        rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ q hn0]
      have ha0 : (n : ℤ) • a = 0 := by
        rw [natCast_zsmul, hna]
      rw [← hq, TensorProduct.smul_tmul, ha0, TensorProduct.tmul_zero]
    · rw [hx, hy, add_zero]
  exact ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩

/-- Rational base change `ℚ ⊗[ℤ] A` is a subsingleton whenever every element of the abelian group
`A` belongs to `addTorsionSubgroup A`. -/
theorem subsingleton_ratTensor (A : Type u) [AddCommGroup A]
    (hA : ∀ a : A, a ∈ addTorsionSubgroup A) :
    Subsingleton (ℚ ⊗[ℤ] A) :=
  subsingleton_ratTensor_of_isAddTorsion A
    (forall_mem_addTorsionSubgroup_iff_isAddTorsion.mp hA)

/-- Every finitely generated abelian group `A` whose elements all belong to `addTorsionSubgroup A`
is finite and has subsingleton rational base change `ℚ ⊗[ℤ] A`. -/
theorem finite_and_subsingleton_of_fg_torsion (A : Type u) [AddCommGroup A] (hFG : AddGroup.FG A)
    (hA : ∀ a : A, a ∈ addTorsionSubgroup A) :
    Finite A ∧ Subsingleton (ℚ ⊗[ℤ] A) := by
  have hTor : IsAddTorsion A := forall_mem_addTorsionSubgroup_iff_isAddTorsion.mp hA
  exact ⟨@AddCommGroup.finite_of_fg_isAddTorsion A _ hFG hTor,
    subsingleton_ratTensor_of_isAddTorsion A hTor⟩

/-! ### Non-vacuity and sharpness checks -/

private example :
    cyclicAltTrace 2 (2 * 1) (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) = 0 :=
  cyclicAltTrace_even_eq_zero 2 (le_refl 1) _

private example :
    cyclicAltTrace 1 1 (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℤ)) = 1 := by
  simp [cyclicAltTrace_one]

private example :
    cyclicAltTrace 1 0 (fun i : Fin 0 ↦ (Fin.elim0 i : Matrix (Fin 1) (Fin 1) ℤ)) = 1 := by
  simp [cyclicAltTrace_zero]

private example : Finite (ZMod 2) ∧ Subsingleton (ℚ ⊗[ℤ] ZMod 2) :=
  finite_and_subsingleton_of_fg_torsion (ZMod 2) inferInstance fun a ↦ by
    rw [mem_addTorsionSubgroup_iff]
    exact ⟨2, by decide, by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.ExactTorsionTrace

end

