/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Non-Additive Leibniz Operators, the Entropy Map, and Open-Set $C^k$ Differentiation

This file develops the algebraic and analytic foundations of **non-additive Leibniz maps**
`T : A → M` satisfying the product identity `T (a * b) = a • T b + b • T a` without any additivity
or linearity assumption on `T`. Alongside the general algebraic calculus of
`PaperLib.Algebra.IsLeibnizMap` and its exact equivalence with `Derivation`s upon adjoining
additivity, we construct the two fundamental continuous Leibniz operators governing König–Milman's
classification theorem on open subsets of `ℝ`:
1. the continuous entropy map `PaperLib.RCLike.mulLogNorm` (`z ↦ z * log ‖z‖` for `z ≠ 0`, `0` at
   `0`) over any `RCLike` scalar field `𝕂`, together with its pointwise lift
   `PaperLib.ContinuousMap.mulLogNorm` on `C(X, 𝕂)`; and
2. the open-set differentiation operator `PaperLib.ContMDiffMap.openDeriv` mapping `C^k` functions
   on an open subset `I : TopologicalSpace.Opens ℝ` (`1 ≤ k`) continuously into `C(↥I, ℝ)`.

## Main definitions

* `PaperLib.Algebra.IsLeibnizMap`: predicate for maps `T : A → M` satisfying
  `T (a * b) = a • T b + b • T a`.
* `PaperLib.Algebra.leibnizMapSubmodule`: the `R`-submodule of Leibniz maps inside `A → M` when the
  scalar actions of `R` and `A` on `M` commute.
* `PaperLib.Derivation.mkOfIsLeibnizMap`, `PaperLib.Derivation.equivIsLeibnizMapAndAdd`: bridge
  identifying `Derivation ℤ A M` with additive Leibniz maps `A → M`.
* `PaperLib.RCLike.mulLogNorm`, `PaperLib.ContinuousMap.mulLogNorm`: the continuous non-additive
  entropy Leibniz map over `RCLike` fields and continuous function algebras.
* `PaperLib.ContMDiffMap.instModuleContinuousMap`,
  `PaperLib.ContMDiffMap.instSMulCommClassContinuousMap`: scoped `C^n`-module and
  `SMulCommClass` instances on `C(N, R)` (`open scoped PaperLib.ContMDiffMap`).
* `PaperLib.ContMDiffMap.subtypeVal`, `PaperLib.ContMDiffMap.openDeriv`,
  `PaperLib.ContMDiffMap.openDerivLinearMap`: the coordinate inclusion and continuous first-order
  differentiation operator `C^k(I, ℝ) → C(I, ℝ)` on open subsets `I ⊆ ℝ` for `1 ≤ k`.

## Main results

* `PaperLib.Algebra.isLeibnizMap_def`, `PaperLib.Algebra.isLeibnizMap_iff`,
  `PaperLib.Algebra.isLeibnizMap_iff_mul`, `PaperLib.Algebra.isLeibnizMap_zero`: characterization
  and commutative semiring specialization of `PaperLib.Algebra.IsLeibnizMap`.
* `PaperLib.Algebra.IsLeibnizMap.map_one`, `PaperLib.Algebra.IsLeibnizMap.map_zero`,
  `PaperLib.Algebra.IsLeibnizMap.map_neg_one`, `PaperLib.Algebra.IsLeibnizMap.map_neg`,
  `PaperLib.Algebra.IsLeibnizMap.map_sq`, `PaperLib.Algebra.IsLeibnizMap.map_pow`,
  `PaperLib.Algebra.IsLeibnizMap.map_list_prod`,
  `PaperLib.Algebra.IsLeibnizMap.map_multiset_prod`, `PaperLib.Algebra.IsLeibnizMap.map_prod`:
  general algebraic identities for non-additive Leibniz maps.
* `PaperLib.Derivation.isLeibnizMap`, `PaperLib.Derivation.exists_derivation_int_coe_eq_iff`:
  characterization of `ℤ`-derivations via `PaperLib.Algebra.IsLeibnizMap` and additivity.
* `PaperLib.RCLike.mulLogNorm_eq_mul_log_norm`, `PaperLib.RCLike.mulLogNorm_mul`,
  `PaperLib.RCLike.isLeibnizMap_mulLogNorm`, `PaperLib.RCLike.continuous_mulLogNorm`,
  `PaperLib.ContinuousMap.mulLogNorm_mul`, `PaperLib.ContinuousMap.isLeibnizMap_mulLogNorm`:
  continuity and Leibniz identities for the entropy map.
* `PaperLib.ContMDiffMap.contDiffAt_extend`, `PaperLib.ContMDiffMap.contDiffOn_extend`,
  `PaperLib.ContMDiffMap.openDeriv_eq_deriv_of_eventuallyEq`,
  `PaperLib.ContMDiffMap.openDeriv_mul`, `PaperLib.ContMDiffMap.isLeibnizMap_openDeriv`:
  locality, product rule, and Leibniz property for `PaperLib.ContMDiffMap.openDeriv`.

## References

* J. Aczél and J. Dhombres, *Functional Equations in Several Variables*, Cambridge University
  Press, 1989. DOI: `10.1017/cbo9781139086578`.
* A. A. Járai, *Regularity Properties of Functional Equations in Several Variables*, Springer,
  2005. DOI: `10.1007/b105379`.
* H. König and V. Milman, *Characterizing the derivative and the entropy function by the Leibniz
  rule*, Journal of Functional Analysis **261** (2011), no. 5, 1325–1344.
  DOI: `10.1016/j.jfa.2011.05.003`.
* J. Peetre, *Une caractérisation abstraite des opérateurs différentiels*, Mathematica Scandinavica
  **7** (1959), 211–218. DOI: `10.7146/math.scand.a-10574`.
-/

public section

open Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

/-! ### 1. Algebraic calculus of non-additive Leibniz maps -/

namespace PaperLib.Algebra

/-- A map `T : A → M` satisfies the *Leibniz rule* if `T (a * b) = a • T b + b • T a` for all
`a b : A`, without assuming additivity or linearity of `T`. -/
def IsLeibnizMap {A M : Type*} [Mul A] [Add M] [SMul A M] (T : A → M) : Prop :=
  ∀ a b : A, T (a * b) = a • T b + b • T a

theorem isLeibnizMap_def {A M : Type*} [Mul A] [Add M] [SMul A M] (T : A → M) :
    IsLeibnizMap T ↔ ∀ a b : A, T (a * b) = a • T b + b • T a :=
  Iff.rfl

@[grind =]
theorem isLeibnizMap_iff {A M : Type*} [Mul A] [Add M] [SMul A M] {T : A → M} :
    IsLeibnizMap T ↔ ∀ a b : A, T (a * b) = a • T b + b • T a :=
  Iff.rfl

/-- On a commutative semiring `A` acting on itself by multiplication, `IsLeibnizMap T` is
equivalent to the classical symmetric product rule `T (a * b) = T a * b + a * T b`. -/
theorem isLeibnizMap_iff_mul {A : Type*} [CommSemiring A] {T : A → A} :
    IsLeibnizMap T ↔ ∀ a b : A, T (a * b) = T a * b + a * T b := by
  simp only [isLeibnizMap_iff, smul_eq_mul]
  refine forall₂_congr fun a b ↦ ?_
  rw [mul_comm b (T a), add_comm]

/-- The zero map `0 : A → M` satisfies the Leibniz rule. -/
theorem isLeibnizMap_zero {A M : Type*} [Mul A] [AddZeroClass M] [SMulZeroClass A M] :
    IsLeibnizMap (0 : A → M) := fun a b ↦ by
  simp

namespace IsLeibnizMap

/-- Applying the Leibniz product identity to `a * b`. -/
theorem map_mul {A M : Type*} [Mul A] [Add M] [SMul A M] {T : A → M} (hT : IsLeibnizMap T)
    (a b : A) : T (a * b) = a • T b + b • T a :=
  hT a b

/-- Pointwise sums of Leibniz maps satisfy the Leibniz rule. -/
theorem add {A M : Type*} [Mul A] [AddCommMonoid M] [DistribSMul A M] {T₁ T₂ : A → M}
    (h₁ : IsLeibnizMap T₁) (h₂ : IsLeibnizMap T₂) : IsLeibnizMap (T₁ + T₂) := fun a b ↦ by
  simp only [Pi.add_apply, h₁ a b, h₂ a b, smul_add]
  abel

/-- Pointwise scalar multiples of a Leibniz map by scalars commuting with the `A`-action satisfy
the Leibniz rule. -/
theorem smul {R A M : Type*} [Mul A] [AddCommMonoid M] [DistribSMul R M] [SMul A M]
    [SMulCommClass R A M] (c : R) {T : A → M} (hT : IsLeibnizMap T) :
    IsLeibnizMap (c • T) := fun a b ↦ by
  simp only [Pi.smul_apply, hT a b, smul_add, smul_comm c]

/-- Pointwise negation of a Leibniz map satisfies the Leibniz rule. -/
theorem neg {A M : Type*} [Mul A] [AddCommGroup M] [DistribSMul A M] {T : A → M}
    (hT : IsLeibnizMap T) : IsLeibnizMap (-T) := fun a b ↦ by
  simp only [Pi.neg_apply, hT a b, smul_neg]
  abel

/-- Pointwise differences of Leibniz maps satisfy the Leibniz rule. -/
theorem sub {A M : Type*} [Mul A] [AddCommGroup M] [DistribSMul A M] {T₁ T₂ : A → M}
    (h₁ : IsLeibnizMap T₁) (h₂ : IsLeibnizMap T₂) : IsLeibnizMap (T₁ - T₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Every Leibniz map from a monoid into a left-cancellative additive monoid sends `1` to `0`. -/
theorem map_one {A M : Type*} [Monoid A] [AddLeftCancelMonoid M] [MulAction A M] {T : A → M}
    (hT : IsLeibnizMap T) : T 1 = 0 := by
  have h1 : T 1 + 0 = T 1 + T 1 := by
    rw [add_zero]
    conv_lhs => rw [← mul_one (1 : A), hT 1 1, one_smul]
  exact (add_left_cancel h1).symm

/-- Every Leibniz map preserving zero scalar multiplication sends `0` to `0`. -/
theorem map_zero {A M : Type*} [MulZeroClass A] [AddZeroClass M] [SMulWithZero A M] {T : A → M}
    (hT : IsLeibnizMap T) : T 0 = 0 := by
  rw [← mul_zero (0 : A), hT 0 0, zero_smul, add_zero]

/-- Over a ring `A` and an additive-torsion-free `A`-module `M`, any Leibniz map sends `-1` to
`0`. -/
theorem map_neg_one {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] [IsAddTorsionFree M]
    {T : A → M} (hT : IsLeibnizMap T) : T (-1) = 0 := by
  have hsq : (-1 : A) * (-1 : A) = 1 := by simp
  have h2 : (2 : ℕ) • T (-1) = 0 := by
    have h := hT (-1) (-1)
    rw [hsq, hT.map_one, neg_one_smul, ← neg_add, ← two_nsmul, eq_comm, neg_eq_zero] at h
    exact h
  exact (nsmul_eq_zero_iff_right (by decide : (2 : ℕ) ≠ 0)).mp h2

/-- Over a ring `A` and an additive-torsion-free `A`-module `M`, every Leibniz map is odd:
`T (-a) = -T a`, even when `T` is non-additive. -/
theorem map_neg {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] [IsAddTorsionFree M]
    {T : A → M} (hT : IsLeibnizMap T) (a : A) : T (-a) = -T a := by
  rw [← neg_one_mul, hT (-1) a, neg_one_smul, hT.map_neg_one, smul_zero, add_zero]

/-- Squaring identity `T (a ^ 2) = 2 • (a • T a)` for a Leibniz map. -/
theorem map_sq {A M : Type*} [Monoid A] [AddMonoid M] [SMul A M] {T : A → M}
    (hT : IsLeibnizMap T) (a : A) : T (a ^ 2) = (2 : ℕ) • (a • T a) := by
  rw [sq, hT a a, two_nsmul]

/-- Commutative semiring specialization `T (a ^ 2) = 2 * a * T a` of `map_sq`. -/
theorem map_sq_mul {A : Type*} [CommSemiring A] {T : A → A} (hT : IsLeibnizMap T) (a : A) :
    T (a ^ 2) = 2 * a * T a := by
  rw [hT.map_sq, smul_eq_mul, nsmul_eq_mul, Nat.cast_two, mul_assoc]

/-- Power rule `T (a ^ n) = n • a ^ (n - 1) • T a` for non-additive Leibniz maps (`n : ℕ`, with
both sides equal to `0` at `n = 0`). -/
theorem map_pow {A M : Type*} [Monoid A] [AddCancelCommMonoid M] [DistribMulAction A M]
    {T : A → M} (hT : IsLeibnizMap T) (a : A) (n : ℕ) :
    T (a ^ n) = n • a ^ (n - 1) • T a := by
  induction n with
  | zero => simp [hT.map_one]
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [pow_succ' a (k + 1), hT a (a ^ (k + 1)), ih, Nat.add_sub_cancel, Nat.add_sub_cancel,
        smul_comm a (k + 1), smul_smul, ← pow_succ' a k, ← succ_nsmul]

/-- Index-based product rule `T l.prod = ∑ i : Fin l.length, (l.eraseIdx i).prod • T l[i]` for a
list of elements in a commutative monoid, requiring no decidable equality. -/
theorem map_list_prod_eraseIdx {A M : Type*} [CommMonoid A] [AddCancelCommMonoid M]
    [DistribMulAction A M] {T : A → M} (hT : IsLeibnizMap T) (l : List A) :
    T l.prod = ∑ i : Fin l.length, (l.eraseIdx i).prod • T l[i] := by
  induction l with
  | nil => simp [hT.map_one]
  | cons a tl ih =>
    rw [List.prod_cons, hT a tl.prod, ih, Finset.smul_sum]
    symm
    refine (Fin.sum_univ_succ (fun i : Fin (tl.length + 1) ↦
      ((a :: tl).eraseIdx i.1).prod • T (a :: tl)[i.1])).trans ?_
    simp only [Fin.val_zero, List.eraseIdx_zero, List.tail_cons, List.getElem_cons_zero,
      Fin.val_succ, List.eraseIdx_cons_succ, List.prod_cons, List.getElem_cons_succ, mul_smul]
    rw [add_comm]
    rfl

/-- List product rule `T (l.map f).prod = (l.map fun i ↦ ((l.erase i).map f).prod • T (f i)).sum`
for non-additive Leibniz maps. -/
theorem map_list_prod {ι A M : Type*} [DecidableEq ι] [CommMonoid A] [AddCancelCommMonoid M]
    [DistribMulAction A M] {T : A → M} (hT : IsLeibnizMap T) (l : List ι) (f : ι → A) :
    T (l.map f).prod = (l.map fun i ↦ ((l.erase i).map f).prod • T (f i)).sum := by
  rw [hT.map_list_prod_eraseIdx (l.map f)]
  conv_rhs => rw [← List.ofFn_getElem (xs := l), List.map_ofFn, List.sum_ofFn]
  have hlen : (l.map f).length = l.length := List.length_map f
  refine Finset.sum_bij (fun (i : Fin (l.map f).length) _ ↦ i.cast hlen)
    (fun _ _ ↦ Finset.mem_univ _) (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ ↦ ⟨j.cast hlen.symm, Finset.mem_univ _, by ext; rfl⟩) fun i _ ↦ ?_
  have hi : i.1 < l.length := hlen ▸ i.2
  have hperm : ((l.erase l[i.1]).map f).prod = ((l.map f).eraseIdx i.1).prod := by
    rw [List.eraseIdx_map]
    exact ((List.erase_getElem (l := l) (i := i.1) (hi := hi)).map f).prod_eq
  simp [hperm]

/-- Multiset product rule for non-additive Leibniz maps. -/
theorem map_multiset_prod {ι A M : Type*} [DecidableEq ι] [CommMonoid A] [AddCancelCommMonoid M]
    [DistribMulAction A M] {T : A → M} (hT : IsLeibnizMap T) (u : Multiset ι) (f : ι → A) :
    T (u.map f).prod = (u.map fun i ↦ ((u.erase i).map f).prod • T (f i)).sum := by
  refine u.inductionOn fun l ↦ ?_
  simpa using hT.map_list_prod l f

/-- Finite product rule `T (∏ i ∈ s, f i) = ∑ j ∈ s, (∏ i ∈ s.erase j, f i) • T (f j)` for
non-additive Leibniz maps. -/
theorem map_prod {ι A M : Type*} [DecidableEq ι] [CommMonoid A] [AddCancelCommMonoid M]
    [DistribMulAction A M] {T : A → M} (hT : IsLeibnizMap T) (s : Finset ι) (f : ι → A) :
    T (∏ i ∈ s, f i) = ∑ j ∈ s, (∏ i ∈ s.erase j, f i) • T (f j) := by
  simp only [Finset.prod_eq_multiset_prod, Finset.sum_eq_multiset_sum]
  exact hT.map_multiset_prod s.val f

end IsLeibnizMap

/-- The `R`-submodule of maps `T : A → M` satisfying `IsLeibnizMap T`, whenever the scalar actions
of `R` and `A` on `M` commute. -/
def leibnizMapSubmodule (R A M : Type*) [Semiring R] [Mul A] [AddCommMonoid M] [Module R M]
    [DistribSMul A M] [SMulCommClass R A M] : Submodule R (A → M) where
  carrier := { T | IsLeibnizMap T }
  zero_mem' := isLeibnizMap_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ hT := hT.smul c

theorem mem_leibnizMapSubmodule {R A M : Type*} [Semiring R] [Mul A] [AddCommMonoid M]
    [Module R M] [DistribSMul A M] [SMulCommClass R A M] {T : A → M} :
    T ∈ leibnizMapSubmodule R A M ↔ IsLeibnizMap T :=
  Iff.rfl

end PaperLib.Algebra

/-! ### 2. Bridge between `PaperLib.Algebra.IsLeibnizMap` and `Derivation` -/

namespace PaperLib.Derivation

open _root_.Derivation

/-- Every `R`-derivation `D : Derivation R A M` satisfies `PaperLib.Algebra.IsLeibnizMap D`. -/
theorem isLeibnizMap {R A M : Type*} [CommSemiring R] [CommSemiring A] [AddCommMonoid M]
    [Algebra R A] [Module A M] [Module R M] (D : _root_.Derivation R A M) :
    PaperLib.Algebra.IsLeibnizMap (D : A → M) :=
  D.leibniz

/-- Construct a `ℤ`-derivation `Derivation ℤ A M` from a map `T : A → M` satisfying the Leibniz
rule and additivity (`T 0 = 0`, `T 1 = 0`, and `ℤ`-linearity follow automatically). -/
def mkOfIsLeibnizMap {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] (T : A → M)
    (hT : PaperLib.Algebra.IsLeibnizMap T) (hadd : ∀ a b : A, T (a + b) = T a + T b) :
    _root_.Derivation ℤ A M :=
  _root_.Derivation.mk' (AddMonoidHom.mk' T hadd).toIntLinearMap hT

@[simp, grind =]
theorem mkOfIsLeibnizMap_apply {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (T : A → M) (hT : PaperLib.Algebra.IsLeibnizMap T) (hadd : ∀ a b : A, T (a + b) = T a + T b)
    (a : A) :
    mkOfIsLeibnizMap T hT hadd a = T a :=
  (rfl)

@[simp]
theorem coe_mkOfIsLeibnizMap {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (T : A → M) (hT : PaperLib.Algebra.IsLeibnizMap T) (hadd : ∀ a b : A, T (a + b) = T a + T b) :
    (mkOfIsLeibnizMap T hT hadd : A → M) = T :=
  (rfl)

/-- A map `T : A → M` from a commutative ring `A` to an `A`-module `M` is the underlying function
of a `ℤ`-derivation `Derivation ℤ A M` if and only if `T` satisfies both the Leibniz rule and
additivity. -/
theorem exists_derivation_int_coe_eq_iff {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {T : A → M} :
    (∃ D : _root_.Derivation ℤ A M, (D : A → M) = T) ↔
      PaperLib.Algebra.IsLeibnizMap T ∧ ∀ a b : A, T (a + b) = T a + T b := by
  refine ⟨?_, fun ⟨hT, hadd⟩ ↦ ⟨mkOfIsLeibnizMap T hT hadd, rfl⟩⟩
  rintro ⟨D, rfl⟩
  exact ⟨isLeibnizMap D, D.map_add⟩

/-- Canonical bijection between `Derivation ℤ A M` and maps `T : A → M` satisfying both
`PaperLib.Algebra.IsLeibnizMap T` and `∀ a b, T (a + b) = T a + T b`. -/
def equivIsLeibnizMapAndAdd (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M] :
    _root_.Derivation ℤ A M ≃
      { T : A → M // PaperLib.Algebra.IsLeibnizMap T ∧ ∀ a b : A, T (a + b) = T a + T b } where
  toFun D := ⟨D, isLeibnizMap D, D.map_add⟩
  invFun T := mkOfIsLeibnizMap T.1 T.2.1 T.2.2
  left_inv D := by ext a; rfl
  right_inv T := by ext a; rfl

@[simp]
theorem equivIsLeibnizMapAndAdd_apply {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (D : _root_.Derivation ℤ A M) (a : A) :
    (equivIsLeibnizMapAndAdd A M D).1 a = D a :=
  (rfl)

@[simp]
theorem equivIsLeibnizMapAndAdd_symm_apply {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M]
    (T : { T : A → M // PaperLib.Algebra.IsLeibnizMap T ∧ ∀ a b : A, T (a + b) = T a + T b })
    (a : A) :
    (equivIsLeibnizMapAndAdd A M).symm T a = T.1 a :=
  (rfl)

end PaperLib.Derivation

/-! ### 3. The continuous entropy Leibniz map `mulLogNorm` -/

namespace PaperLib.RCLike

/-- The continuous non-additive entropy Leibniz map on an `RCLike` scalar field `𝕂` (`ℝ` or `ℂ`),
defined by `z ↦ z * log ‖z‖` for `z ≠ 0` and `0` at `z = 0`. -/
noncomputable def mulLogNorm {𝕂 : Type*} [_root_.RCLike 𝕂] (z : 𝕂) : 𝕂 :=
  if z = 0 then 0 else z * (Real.log ‖z‖ : 𝕂)

theorem mulLogNorm_def {𝕂 : Type*} [_root_.RCLike 𝕂] (z : 𝕂) :
    mulLogNorm z = if z = 0 then 0 else z * (Real.log ‖z‖ : 𝕂) :=
  (rfl)

/-- Unconditional algebraic equality `mulLogNorm z = z * (Real.log ‖z‖ : 𝕂)` (at `z = 0`, the left
factor `z = 0` annihilates the right factor). -/
theorem mulLogNorm_eq_mul_log_norm {𝕂 : Type*} [_root_.RCLike 𝕂] (z : 𝕂) :
    mulLogNorm z = z * (Real.log ‖z‖ : 𝕂) := by
  rw [mulLogNorm_def]
  split_ifs with hz
  · simp [hz]
  · rfl

/-- Away from `z = 0`, `PaperLib.RCLike.mulLogNorm z` evaluates to `z * (Real.log ‖z‖ : 𝕂)`. -/
theorem mulLogNorm_of_ne_zero {𝕂 : Type*} [_root_.RCLike 𝕂] {z : 𝕂} (hz : z ≠ 0) :
    mulLogNorm z = z * (Real.log ‖z‖ : 𝕂) := by
  simp [mulLogNorm_def, hz]

@[simp, grind =]
theorem mulLogNorm_zero {𝕂 : Type*} [_root_.RCLike 𝕂] : mulLogNorm (0 : 𝕂) = 0 := by
  simp [mulLogNorm_def]

@[simp, grind =]
theorem mulLogNorm_one {𝕂 : Type*} [_root_.RCLike 𝕂] : mulLogNorm (1 : 𝕂) = 0 := by
  simp [mulLogNorm_def]

@[simp, grind =]
theorem mulLogNorm_neg {𝕂 : Type*} [_root_.RCLike 𝕂] (z : 𝕂) :
    mulLogNorm (-z) = -mulLogNorm z := by
  rw [mulLogNorm_eq_mul_log_norm, mulLogNorm_eq_mul_log_norm, norm_neg, neg_mul]

/-- Specialization of `PaperLib.RCLike.mulLogNorm` to `ℝ`: `x ↦ x * log |x|` for `x ≠ 0` and
`0` at `0`. -/
theorem mulLogNorm_real (x : ℝ) :
    mulLogNorm x = if x = 0 then 0 else x * Real.log |x| := by
  simp [mulLogNorm_def, Real.norm_eq_abs]

/-- The norm of `PaperLib.RCLike.mulLogNorm z` equals `|‖z‖ * Real.log ‖z‖|`. -/
theorem norm_mulLogNorm {𝕂 : Type*} [_root_.RCLike 𝕂] (z : 𝕂) :
    ‖mulLogNorm z‖ = |‖z‖ * Real.log ‖z‖| := by
  rw [mulLogNorm_eq_mul_log_norm, norm_mul, _root_.RCLike.norm_ofReal, abs_mul, abs_norm]

/-- Multiplicative Leibniz identity `mulLogNorm (w * z) = mulLogNorm w * z + w * mulLogNorm z` on
any `RCLike` field `𝕂`. -/
theorem mulLogNorm_mul {𝕂 : Type*} [_root_.RCLike 𝕂] (w z : 𝕂) :
    mulLogNorm (w * z) = mulLogNorm w * z + w * mulLogNorm z := by
  by_cases hw : w = 0
  · simp [hw]
  by_cases hz : z = 0
  · simp [hz]
  have hwz : w * z ≠ 0 := mul_ne_zero hw hz
  rw [mulLogNorm_of_ne_zero hwz, mulLogNorm_of_ne_zero hw, mulLogNorm_of_ne_zero hz, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hz)]
  push_cast
  ring

/-- `PaperLib.RCLike.mulLogNorm` is a Leibniz map `𝕂 → 𝕂`. -/
theorem isLeibnizMap_mulLogNorm {𝕂 : Type*} [_root_.RCLike 𝕂] :
    PaperLib.Algebra.IsLeibnizMap (mulLogNorm (𝕂 := 𝕂)) :=
  PaperLib.Algebra.isLeibnizMap_iff_mul.mpr mulLogNorm_mul

/-- `PaperLib.RCLike.mulLogNorm` is globally continuous on `𝕂` (including across the singularity
of `log` at `0`). -/
@[fun_prop]
theorem continuous_mulLogNorm {𝕂 : Type*} [_root_.RCLike 𝕂] :
    Continuous (mulLogNorm (𝕂 := 𝕂)) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [ContinuousAt, mulLogNorm_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : Continuous (fun w : 𝕂 ↦ ‖mulLogNorm w‖) := by
      simp_rw [norm_mulLogNorm]
      exact (Real.continuous_mul_log.comp continuous_norm).abs
    simpa using (hcont.continuousAt : ContinuousAt _ (0 : 𝕂)).tendsto
  · have hfun : (mulLogNorm : 𝕂 → 𝕂) = fun w ↦ w * (Real.log ‖w‖ : 𝕂) :=
      funext mulLogNorm_eq_mul_log_norm
    rw [hfun]
    exact continuousAt_id.mul (_root_.RCLike.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_log (norm_ne_zero_iff.mpr hz)).comp continuous_norm.continuousAt))

end PaperLib.RCLike

namespace PaperLib.ContinuousMap

/-- Pointwise composition of `f : C(X, 𝕂)` with `PaperLib.RCLike.mulLogNorm`, yielding a
continuous map in `C(X, 𝕂)`. -/
noncomputable def mulLogNorm {X 𝕂 : Type*} [TopologicalSpace X] [_root_.RCLike 𝕂]
    (f : C(X, 𝕂)) : C(X, 𝕂) :=
  ⟨fun x ↦ PaperLib.RCLike.mulLogNorm (f x),
    PaperLib.RCLike.continuous_mulLogNorm.comp f.continuous⟩

theorem mulLogNorm_def {X 𝕂 : Type*} [TopologicalSpace X] [_root_.RCLike 𝕂] (f : C(X, 𝕂)) :
    mulLogNorm f =
      ⟨fun x ↦ PaperLib.RCLike.mulLogNorm (f x),
        PaperLib.RCLike.continuous_mulLogNorm.comp f.continuous⟩ :=
  (rfl)

@[simp, grind =]
theorem mulLogNorm_apply {X 𝕂 : Type*} [TopologicalSpace X] [_root_.RCLike 𝕂]
    (f : C(X, 𝕂)) (x : X) :
    mulLogNorm f x = PaperLib.RCLike.mulLogNorm (f x) :=
  (rfl)

@[simp]
theorem coe_mulLogNorm {X 𝕂 : Type*} [TopologicalSpace X] [_root_.RCLike 𝕂] (f : C(X, 𝕂)) :
    ⇑(mulLogNorm f) = PaperLib.RCLike.mulLogNorm ∘ f :=
  (rfl)

@[simp]
theorem mulLogNorm_zero {X 𝕂 : Type*} [TopologicalSpace X] [_root_.RCLike 𝕂] :
    mulLogNorm (0 : C(X, 𝕂)) = 0 := by
  ext x
  simp

@[simp]
theorem mulLogNorm_one {X 𝕂 : Type*} [TopologicalSpace X] [_root_.RCLike 𝕂] :
    mulLogNorm (1 : C(X, 𝕂)) = 0 := by
  ext x
  simp

@[simp]
theorem mulLogNorm_neg {X 𝕂 : Type*} [TopologicalSpace X] [_root_.RCLike 𝕂] (f : C(X, 𝕂)) :
    mulLogNorm (-f) = -mulLogNorm f := by
  ext x
  simp

/-- Pointwise Leibniz identity `mulLogNorm (f * g) = mulLogNorm f * g + f * mulLogNorm g` in
`C(X, 𝕂)`. -/
theorem mulLogNorm_mul {X 𝕂 : Type*} [TopologicalSpace X] [_root_.RCLike 𝕂] (f g : C(X, 𝕂)) :
    mulLogNorm (f * g) = mulLogNorm f * g + f * mulLogNorm g := by
  ext x
  exact PaperLib.RCLike.mulLogNorm_mul (f x) (g x)

/-- `PaperLib.ContinuousMap.mulLogNorm` is a non-additive Leibniz operator on `C(X, 𝕂)`. -/
theorem isLeibnizMap_mulLogNorm {X 𝕂 : Type*} [TopologicalSpace X] [_root_.RCLike 𝕂] :
    PaperLib.Algebra.IsLeibnizMap (mulLogNorm (X := X) (𝕂 := 𝕂)) :=
  PaperLib.Algebra.isLeibnizMap_iff_mul.mpr mulLogNorm_mul

/-- `PaperLib.ContinuousMap.mulLogNorm` commutes with precomposition by continuous maps
`g : C(X, Y)`. -/
theorem mulLogNorm_comp {X Y 𝕂 : Type*} [TopologicalSpace X] [TopologicalSpace Y] [_root_.RCLike 𝕂]
    (f : C(Y, 𝕂)) (g : C(X, Y)) :
    mulLogNorm (f.comp g) = (mulLogNorm f).comp g := by
  ext x
  simp

end PaperLib.ContinuousMap

/-! ### 4. Module action of `C^n` maps on `C(N, R)` and open-set $C^k$ differentiation -/

namespace PaperLib.ContMDiffMap

section ModuleContinuousMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {n : ℕ∞ω}

/-- Pointwise multiplication by the underlying continuous map makes `C(N, R)` a module over the
semiring `C^n⟮I, N; I', R⟯` of `C^n` functions. -/
scoped instance instModuleContinuousMap {R : Type*} [Semiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] [ChartedSpace H' R] [ContMDiffRing I' n R] :
    Module C^n⟮I, N; I', R⟯ C(N, R) where
  smul f g := (f : C(N, R)) * g
  one_smul g := by ext x; exact one_mul (g x)
  mul_smul f₁ f₂ g := by ext x; exact mul_assoc (f₁ x) (f₂ x) (g x)
  smul_zero f := by ext x; exact mul_zero (f x)
  smul_add f g₁ g₂ := by ext x; exact mul_add (f x) (g₁ x) (g₂ x)
  add_smul f₁ f₂ g := by ext x; exact add_mul (f₁ x) (f₂ x) (g x)
  zero_smul g := by ext x; exact zero_mul (g x)

theorem smul_continuousMap_def {R : Type*} [Semiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] [ChartedSpace H' R] [ContMDiffRing I' n R]
    (f : C^n⟮I, N; I', R⟯) (g : C(N, R)) :
    f • g = (f : C(N, R)) * g :=
  (rfl)

/-- Scalar multiplication on `C(N, R)` by `C(N, R)` and by `C^n⟮I, N; I', R⟯` commute over any
topological commutative semiring `R`. -/
scoped instance instSMulCommClassContinuousMap {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] [ChartedSpace H' R] [ContMDiffRing I' n R] :
    SMulCommClass C(N, R) C^n⟮I, N; I', R⟯ C(N, R) where
  smul_comm c f g := by
    ext x
    exact mul_left_comm (c x) (f x) (g x)

end ModuleContinuousMap

section OpenDeriv

/-- Extending `f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯` outside `I : Opens ℝ` by `0` yields a
function `ℝ → ℝ` that is `ContDiffAt ℝ k` at every point `(x : ℝ)` of `I`. -/
theorem contDiffAt_extend {I : Opens ℝ} {k : ℕ}
    (f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) (x : ↥I) :
    ContDiffAt ℝ k (extend (Subtype.val : ↥I → ℝ) f 0) (x : ℝ) := by
  have hcomp : (fun y : ↥I ↦ extend (Subtype.val : ↥I → ℝ) f 0 (y : ℝ)) = f := by
    ext y
    exact Subtype.val_injective.extend_apply f 0 y
  have hmd : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (k : ℕ∞ω)
      (fun y : ↥I ↦ extend (Subtype.val : ↥I → ℝ) f 0 (y : ℝ)) x := by
    rw [hcomp]
    exact f.contMDiff x
  exact contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp hmd)

/-- Extending `f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯` outside `I : Opens ℝ` by `0` yields a
`ContDiffOn ℝ k` function on `(I : Set ℝ)`. -/
theorem contDiffOn_extend {I : Opens ℝ} {k : ℕ}
    (f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) :
    ContDiffOn ℝ k (extend (Subtype.val : ↥I → ℝ) f 0) (I : Set ℝ) := fun z hz ↦
  (contDiffAt_extend f ⟨z, hz⟩).contDiffWithinAt

/-- Whenever `F : ℝ → ℝ` agrees with `f : ↥I → ℝ` near `x : ↥I`, `F` agrees with
`extend Subtype.val f 0` on a `ℝ`-neighborhood of `(x : ℝ)`. -/
theorem eventuallyEq_extend_of_eventuallyEq {I : Opens ℝ} {α : Type*} (f : ↥I → α) (d : ℝ → α)
    {F : ℝ → α} {x : ↥I} (hF : (fun y : ↥I ↦ F (y : ℝ)) =ᶠ[𝓝 x] f) :
    F =ᶠ[𝓝 (x : ℝ)] extend (Subtype.val : ↥I → ℝ) f d := by
  rw [I.isOpen.isOpenEmbedding_subtypeVal.nhds_eq_comap] at hF
  filter_upwards [Filter.eventually_comap.mp hF, I.isOpen.mem_nhds x.2] with z hz hzI
  exact (hz ⟨z, hzI⟩ rfl).trans (Subtype.val_injective.extend_apply f d ⟨z, hzI⟩).symm

/-- The continuous differentiation operator `C^k(I, ℝ) → C(I, ℝ)` on an open subset
`I : TopologicalSpace.Opens ℝ` for `1 ≤ k`, defined at `x : ↥I` as the `ℝ`-derivative of the
zero-extension of `f` at `(x : ℝ)`. -/
noncomputable def openDeriv {I : Opens ℝ} {k : ℕ} (hk : 1 ≤ k)
    (f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) : C(↥I, ℝ) where
  toFun x := deriv (extend (Subtype.val : ↥I → ℝ) f 0) (x : ℝ)
  continuous_toFun :=
    (((contDiffOn_extend f).continuousOn_deriv_of_isOpen I.isOpen
      (by exact_mod_cast hk)).comp_continuous continuous_subtype_val Subtype.prop)

theorem openDeriv_def {I : Opens ℝ} {k : ℕ} (hk : 1 ≤ k)
    (f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) (x : ↥I) :
    openDeriv hk f x = deriv (extend (Subtype.val : ↥I → ℝ) f 0) (x : ℝ) :=
  (rfl)

@[simp, grind =]
theorem openDeriv_apply {I : Opens ℝ} {k : ℕ} (hk : 1 ≤ k)
    (f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) (x : ↥I) :
    openDeriv hk f x = deriv (extend (Subtype.val : ↥I → ℝ) f 0) (x : ℝ) :=
  (rfl)

/-- Locality of `openDeriv`: if `F : ℝ → ℝ` agrees with `f` in a neighborhood of `x : ↥I`, then
`openDeriv hk f x = deriv F (x : ℝ)`. -/
theorem openDeriv_eq_deriv_of_eventuallyEq {I : Opens ℝ} {k : ℕ} (hk : 1 ≤ k)
    {f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯} {F : ℝ → ℝ} {x : ↥I}
    (hF : (fun y : ↥I ↦ F (y : ℝ)) =ᶠ[𝓝 x] f) :
    openDeriv hk f x = deriv F (x : ℝ) :=
  ((eventuallyEq_extend_of_eventuallyEq f 0 hF).deriv_eq).symm

/-- `openDeriv` of the restriction to `I` of a global `C^k` function `F : ℝ → ℝ` agrees with
`deriv F` on `I`. -/
@[simp]
theorem openDeriv_restrict_apply {I : Opens ℝ} {k : ℕ} (hk : 1 ≤ k)
    (F : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ↥I) :
    openDeriv hk ⟨fun y : ↥I ↦ F (y : ℝ), F.contMDiff.comp contMDiff_subtype_val⟩ x =
      deriv F (x : ℝ) :=
  openDeriv_eq_deriv_of_eventuallyEq hk EventuallyEq.rfl

/-- `openDeriv` vanishes on constant maps. -/
@[simp]
theorem openDeriv_const {I : Opens ℝ} {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    openDeriv (I := I) hk (_root_.ContMDiffMap.const c) = 0 := by
  ext x
  rw [openDeriv_eq_deriv_of_eventuallyEq hk (F := fun _ ↦ c) EventuallyEq.rfl]
  simp

@[simp]
theorem openDeriv_zero {I : Opens ℝ} {k : ℕ} (hk : 1 ≤ k) :
    openDeriv (I := I) hk 0 = 0 :=
  openDeriv_const hk 0

@[simp]
theorem openDeriv_one {I : Opens ℝ} {k : ℕ} (hk : 1 ≤ k) :
    openDeriv (I := I) hk 1 = 0 :=
  openDeriv_const hk 1

/-- The coordinate inclusion `Subtype.val : ↥I → ℝ` as a `C^n` map on `I : Opens ℝ`. -/
def subtypeVal (I : Opens ℝ) (n : ℕ∞ω) : C^n⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨Subtype.val, contMDiff_subtype_val⟩

@[simp]
theorem subtypeVal_apply {I : Opens ℝ} {n : ℕ∞ω} (x : ↥I) :
    subtypeVal I n x = (x : ℝ) :=
  (rfl)

/-- `openDeriv` sends the coordinate inclusion `PaperLib.ContMDiffMap.subtypeVal` to the constant
map `1`. -/
@[simp]
theorem openDeriv_subtypeVal {I : Opens ℝ} {k : ℕ} (hk : 1 ≤ k) :
    openDeriv hk (subtypeVal I (k : ℕ∞ω)) = 1 := by
  ext x
  rw [openDeriv_eq_deriv_of_eventuallyEq hk (F := _root_.id) (Eventually.of_forall fun _ ↦ rfl)]
  simp

/-- Additivity of `openDeriv`. -/
@[simp]
theorem openDeriv_add {I : Opens ℝ} {k : ℕ} (hk : 1 ≤ k)
    (f g : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) :
    openDeriv hk (f + g) = openDeriv hk f + openDeriv hk g := by
  ext x
  let F := extend (Subtype.val : ↥I → ℝ) f 0
  let G := extend (Subtype.val : ↥I → ℝ) g 0
  have hFG :
      (fun y : ↥I ↦ (F + G) (y : ℝ)) =ᶠ[𝓝 x] (f + g : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) :=
    Filter.Eventually.of_forall fun y ↦ by simp [F, G]
  have hf' : DifferentiableAt ℝ F (x : ℝ) :=
    (contDiffAt_extend f x).differentiableAt (by norm_cast; omega)
  have hg' : DifferentiableAt ℝ G (x : ℝ) :=
    (contDiffAt_extend g x).differentiableAt (by norm_cast; omega)
  rw [openDeriv_eq_deriv_of_eventuallyEq hk hFG, _root_.ContinuousMap.add_apply, openDeriv_apply,
    openDeriv_apply, deriv_add hf' hg']

/-- Homogeneity of `openDeriv` under real scalar multiplication. -/
@[simp]
theorem openDeriv_smul {I : Opens ℝ} {k : ℕ} (hk : 1 ≤ k) (c : ℝ)
    (f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) :
    openDeriv hk (c • f) = c • openDeriv hk f := by
  ext x
  let F := extend (Subtype.val : ↥I → ℝ) f 0
  have hcF :
      (fun y : ↥I ↦ (c • F) (y : ℝ)) =ᶠ[𝓝 x] (c • f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) :=
    Filter.Eventually.of_forall fun y ↦ by simp [F]
  have hf' : DifferentiableAt ℝ F (x : ℝ) :=
    (contDiffAt_extend f x).differentiableAt (by norm_cast; omega)
  rw [openDeriv_eq_deriv_of_eventuallyEq hk hcF, _root_.ContinuousMap.smul_apply, openDeriv_apply,
    deriv_const_smul c hf', smul_eq_mul]

@[simp]
theorem openDeriv_neg {I : Opens ℝ} {k : ℕ} (hk : 1 ≤ k)
    (f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) :
    openDeriv hk (-f) = -openDeriv hk f := by
  simpa using openDeriv_smul hk (-1 : ℝ) f

@[simp]
theorem openDeriv_sub {I : Opens ℝ} {k : ℕ} (hk : 1 ≤ k)
    (f g : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) :
    openDeriv hk (f - g) = openDeriv hk f - openDeriv hk g := by
  rw [sub_eq_add_neg, openDeriv_add, openDeriv_neg, sub_eq_add_neg]

/-- `openDeriv` bundled as an `ℝ`-linear map `C^k(I, ℝ) →ₗ[ℝ] C(I, ℝ)`. -/
noncomputable def openDerivLinearMap (I : Opens ℝ) {k : ℕ} (hk : 1 ≤ k) :
    C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ] C(↥I, ℝ) where
  toFun := openDeriv hk
  map_add' := openDeriv_add hk
  map_smul' := openDeriv_smul hk

@[simp]
theorem openDerivLinearMap_apply {I : Opens ℝ} {k : ℕ} (hk : 1 ≤ k)
    (f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) :
    openDerivLinearMap I hk f = openDeriv hk f :=
  (rfl)

/-- Product rule for `openDeriv`:
`openDeriv hk (f * g) = openDeriv hk f * (g : C(↥I, ℝ)) + (f : C(↥I, ℝ)) * openDeriv hk g`. -/
theorem openDeriv_mul {I : Opens ℝ} {k : ℕ} (hk : 1 ≤ k)
    (f g : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) :
    openDeriv hk (f * g) =
      openDeriv hk f * (g : C(↥I, ℝ)) + (f : C(↥I, ℝ)) * openDeriv hk g := by
  ext x
  let F := extend (Subtype.val : ↥I → ℝ) f 0
  let G := extend (Subtype.val : ↥I → ℝ) g 0
  have hFG :
      (fun y : ↥I ↦ (F * G) (y : ℝ)) =ᶠ[𝓝 x] (f * g : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) :=
    Filter.Eventually.of_forall fun y ↦ by simp [F, G]
  have hf' : DifferentiableAt ℝ F (x : ℝ) :=
    (contDiffAt_extend f x).differentiableAt (by norm_cast; omega)
  have hg' : DifferentiableAt ℝ G (x : ℝ) :=
    (contDiffAt_extend g x).differentiableAt (by norm_cast; omega)
  have hFx : F (x : ℝ) = f x := Subtype.val_injective.extend_apply f 0 x
  have hGx : G (x : ℝ) = g x := Subtype.val_injective.extend_apply g 0 x
  rw [openDeriv_eq_deriv_of_eventuallyEq hk hFG, _root_.ContinuousMap.add_apply,
    _root_.ContinuousMap.mul_apply, _root_.ContinuousMap.mul_apply, openDeriv_apply,
    openDeriv_apply, deriv_mul hf' hg', hFx, hGx]
  rfl

/-- `PaperLib.ContMDiffMap.openDeriv` satisfies `PaperLib.Algebra.IsLeibnizMap` with respect to the
`C^k(I, ℝ)`-module structure on `C(I, ℝ)`. -/
theorem isLeibnizMap_openDeriv {I : Opens ℝ} {k : ℕ} (hk : 1 ≤ k) :
    PaperLib.Algebra.IsLeibnizMap (openDeriv (I := I) hk) := fun f g ↦ by
  rw [openDeriv_mul, smul_continuousMap_def, smul_continuousMap_def, mul_comm (openDeriv hk f),
    add_comm]

end OpenDeriv

end PaperLib.ContMDiffMap
