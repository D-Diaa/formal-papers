/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Fintype.BigOperators

/-!
# Finite-Horizon Tuple Flattening and Sequence Truncation-Extension

This module develops operations, bijections, additive equivalences, big-operator identities,
idempotent finite-horizon projections, and $R$-linear equivalences for truncating discrete-time
trajectories $\mathbb{N} \to \iota \to \alpha$ to $N$-step product-indexed windows, extending
finite-horizon families by zero, and flattening product-indexed or curried block families along
`finProdFinEquiv`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Fin.concatNatZero`, `PaperLib.Fin.concatNatSucc`: initial and unit-shifted $N$-step
  horizon truncations of sequences $\mathbb{N} \to \iota \to \alpha$ into
  $\mathrm{Fin}\,N \times \iota \to \alpha$.
* `PaperLib.Fin.flattenEquiv`, `PaperLib.Fin.flattenHorizonEquiv`: type-level flattening
  bijections onto $\mathrm{Fin}\,(N \cdot d) \to \alpha$ via `finProdFinEquiv` and `Equiv.curry`.
* `PaperLib.Fin.extendFinZero`: zero-padded sequence extension forming a right inverse to
  `PaperLib.Fin.concatNatZero`.
* `PaperLib.Fin.flattenAddEquiv`, `PaperLib.Fin.flattenHorizonAddEquiv`: additive flattening
  equivalences over any type with `Add`.
* `PaperLib.Fin.concatNatZeroLinearMap`, `PaperLib.Fin.concatNatSuccLinearMap`,
  `PaperLib.Fin.extendFinZeroLinearMap`, `PaperLib.Fin.horizonProjLinearMap`: $R$-linear
  truncation, zero-extension, and idempotent finite-horizon projection homomorphisms.
* `PaperLib.Fin.flattenLinearEquiv`, `PaperLib.Fin.flattenHorizonLinearEquiv`: $R$-linear
  flattening equivalences over any semiring $R$ and $R$-module $M$.

## Main results

* `PaperLib.Fin.concatNatZero_extendFinZero`,
  `PaperLib.Fin.leftInverse_concatNatZero_extendFinZero`, `PaperLib.Fin.extendFinZero_injective`:
  split retraction and injectivity laws for zero-padded extension.
* `PaperLib.Fin.prod_flattenEquiv`, `PaperLib.Fin.sum_flattenEquiv`,
  `PaperLib.Fin.prod_flattenHorizonEquiv`, `PaperLib.Fin.sum_flattenHorizonEquiv`: finite product
  and sum invariance under flattening.
* `PaperLib.Fin.concatNatZeroLinearMap_comp_extendFinZeroLinearMap`,
  `PaperLib.Fin.horizonProjLinearMap_comp_self`: $R$-linear retraction and idempotence of the
  finite-horizon projection on $\mathbb{N} \to \iota \to M$.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1-3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  Ch. I, Sections 1-2 & Ch. II, Sections 1-2, ISBN 3-540-64243-9, Zbl 0904.00001.

## Tags

Fin, finite horizon, flattening, truncation, zero extension, projection, linear equivalence
-/

public section

namespace PaperLib.Fin

section HorizonTruncationAndFlattening

variable {N d : ℕ} {ι α : Type*}

variable (N) in
/-- Truncates an infinite discrete-time family $v : \mathbb{N} \to \iota \to \alpha$ to its first
$N$ steps, packaged as a function on $\mathrm{Fin}\,N \times \iota$. -/
def concatNatZero (v : ℕ → ι → α) : Fin N × ι → α :=
  fun p ↦ v p.1.val p.2

/-- Evaluates `PaperLib.Fin.concatNatZero` at step $k \in \mathrm{Fin}\,N$ and coordinate
$i \in \iota$. -/
@[simp, grind =]
lemma concatNatZero_apply (v : ℕ → ι → α) (k : Fin N) (i : ι) :
    concatNatZero N v (k, i) = v k.val i := by
  rfl

/-- Currying `PaperLib.Fin.concatNatZero` via `Function.curry` at step $k \in \mathrm{Fin}\,N$
recovers $v(k)$. -/
@[simp, grind =]
lemma curry_concatNatZero (v : ℕ → ι → α) (k : Fin N) :
    Function.curry (concatNatZero N v) k = v k.val := by
  rfl

variable (N) in
/-- Truncates the unit-shifted steps $x(1), x(2), \dots, x(N)$ of a discrete-time family
$x : \mathbb{N} \to \iota \to \alpha$ into a function on $\mathrm{Fin}\,N \times \iota$. -/
def concatNatSucc (x : ℕ → ι → α) : Fin N × ι → α :=
  fun p ↦ x (p.1.val + 1) p.2

/-- Evaluates `PaperLib.Fin.concatNatSucc` at step $k \in \mathrm{Fin}\,N$ and coordinate
$i \in \iota$. -/
@[simp, grind =]
lemma concatNatSucc_apply (x : ℕ → ι → α) (k : Fin N) (i : ι) :
    concatNatSucc N x (k, i) = x (k.val + 1) i := by
  rfl

/-- Currying `PaperLib.Fin.concatNatSucc` via `Function.curry` at step $k \in \mathrm{Fin}\,N$
recovers $x(k + 1)$. -/
@[simp, grind =]
lemma curry_concatNatSucc (x : ℕ → ι → α) (k : Fin N) :
    Function.curry (concatNatSucc N x) k = x (k.val + 1) := by
  rfl

/-- `PaperLib.Fin.concatNatSucc` agrees with `PaperLib.Fin.concatNatZero` applied to the
unit-shifted sequence $k \mapsto x(k + 1)$. -/
@[grind =]
lemma concatNatSucc_eq_concatNatZero_shift (x : ℕ → ι → α) :
    concatNatSucc N x = concatNatZero N (fun k ↦ x (k + 1)) := by
  rfl

variable (N d α) in
/-- Canonical flattening bijection from product-indexed tuples on
$\mathrm{Fin}\,N \times \mathrm{Fin}\,d$ to flat tuples on $\mathrm{Fin}\,(N \cdot d)$ via
`finProdFinEquiv`. -/
def flattenEquiv : (Fin N × Fin d → α) ≃ (Fin (N * d) → α) :=
  Equiv.arrowCongr finProdFinEquiv (Equiv.refl α)

/-- Evaluates `PaperLib.Fin.flattenEquiv` at flat index $m \in \mathrm{Fin}\,(N \cdot d)$. -/
@[simp, grind =]
lemma flattenEquiv_apply (V : Fin N × Fin d → α) (m : Fin (N * d)) :
    flattenEquiv N d α V m = V (finProdFinEquiv.symm m) := by
  rfl

/-- Evaluates the inverse of `PaperLib.Fin.flattenEquiv` at block-coordinate pair
$p \in \mathrm{Fin}\,N \times \mathrm{Fin}\,d$. -/
@[simp, grind =]
lemma flattenEquiv_symm_apply (w : Fin (N * d) → α) (p : Fin N × Fin d) :
    (flattenEquiv N d α).symm w p = w (finProdFinEquiv p) := by
  rfl

variable (N d α) in
/-- Canonical flattening bijection from curried $N$-step block families
$\mathrm{Fin}\,N \to \mathrm{Fin}\,d \to \alpha$ to flat tuples on $\mathrm{Fin}\,(N \cdot d)$,
composing the inverse of `Equiv.curry` with `PaperLib.Fin.flattenEquiv`. -/
def flattenHorizonEquiv : (Fin N → Fin d → α) ≃ (Fin (N * d) → α) :=
  (Equiv.curry (Fin N) (Fin d) α).symm.trans (flattenEquiv N d α)

/-- Evaluates `PaperLib.Fin.flattenHorizonEquiv` at flat index $m \in \mathrm{Fin}\,(N \cdot d)$.
-/
@[simp, grind =]
lemma flattenHorizonEquiv_apply (v : Fin N → Fin d → α) (m : Fin (N * d)) :
    flattenHorizonEquiv N d α v m = Function.uncurry v (finProdFinEquiv.symm m) := by
  rfl

/-- Evaluates the inverse of `PaperLib.Fin.flattenHorizonEquiv` at step $k \in \mathrm{Fin}\,N$
and coordinate $i \in \mathrm{Fin}\,d$. -/
@[simp, grind =]
lemma flattenHorizonEquiv_symm_apply (w : Fin (N * d) → α) (k : Fin N) (i : Fin d) :
    (flattenHorizonEquiv N d α).symm w k i = w (finProdFinEquiv (k, i)) := by
  rfl

end HorizonTruncationAndFlattening

section ZeroExtension

variable {N : ℕ} {ι α : Type*} [Zero α]

/-- Extends a finite-horizon family $V : \mathrm{Fin}\,N \times \iota \to \alpha$ into a
discrete-time sequence $\mathbb{N} \to \iota \to \alpha$ by padding with $0$ for $k \ge N$. -/
def extendFinZero (V : Fin N × ι → α) : ℕ → ι → α :=
  fun k i ↦ if h : k < N then V (⟨k, h⟩, i) else 0

/-- At any step $k < N$, `PaperLib.Fin.extendFinZero` agrees with $V(\langle k, hk\rangle, i)$.
-/
@[simp, grind =]
lemma extendFinZero_lt (V : Fin N × ι → α) {k : ℕ} (hk : k < N) (i : ι) :
    extendFinZero V k i = V (⟨k, hk⟩, i) := by
  simp [extendFinZero, hk]

/-- For $k \in \mathrm{Fin}\,N$, `PaperLib.Fin.extendFinZero` at $k$ agrees with `Function.curry`
of $V$ at $k$. -/
@[simp, grind =]
lemma extendFinZero_val (V : Fin N × ι → α) (k : Fin N) :
    extendFinZero V k.val = Function.curry V k := by
  ext i
  simp [k.isLt]

/-- At any step $k \ge N$, `PaperLib.Fin.extendFinZero` vanishes identically on $\iota$. -/
@[simp, grind =]
lemma extendFinZero_of_le (V : Fin N × ι → α) {k : ℕ} (hk : N ≤ k) :
    extendFinZero V k = 0 := by
  ext i
  have hnot : ¬ k < N := not_lt_of_ge hk
  simp [extendFinZero, hnot]

/-- At any step $k \ge N$ and coordinate $i \in \iota$, `PaperLib.Fin.extendFinZero` evaluates to
$0$. -/
@[grind =]
lemma extendFinZero_apply_of_le (V : Fin N × ι → α) {k : ℕ} (hk : N ≤ k) (i : ι) :
    extendFinZero V k i = 0 := by
  simp [extendFinZero_of_le V hk]

/-- Zero-padding the identically zero finite-horizon family yields the zero sequence. -/
@[simp, grind =]
lemma extendFinZero_zero : extendFinZero (0 : Fin N × ι → α) = 0 := by
  ext k i
  rcases lt_or_ge k N with hk | hk <;> simp [hk]

/-- Truncating `PaperLib.Fin.extendFinZero` to its first $N$ steps via
`PaperLib.Fin.concatNatZero` recovers $V$. -/
@[simp, grind =]
lemma concatNatZero_extendFinZero (V : Fin N × ι → α) :
    concatNatZero N (extendFinZero V) = V := by
  ext ⟨k, i⟩
  simp

/-- Initial $N$-step truncation `PaperLib.Fin.concatNatZero` is a left inverse to
`PaperLib.Fin.extendFinZero`. -/
theorem leftInverse_concatNatZero_extendFinZero :
    Function.LeftInverse (concatNatZero (ι := ι) (α := α) N) extendFinZero :=
  concatNatZero_extendFinZero

/-- Zero-padded sequence extension `PaperLib.Fin.extendFinZero` is injective. -/
theorem extendFinZero_injective :
    Function.Injective (extendFinZero (N := N) (ι := ι) (α := α)) :=
  leftInverse_concatNatZero_extendFinZero.injective

end ZeroExtension

section ZeroExtensionAlgebra

variable {N : ℕ} {ι : Type*}

/-- Zero-padded sequence extension preserves pointwise addition of finite-horizon families. -/
lemma extendFinZero_add {M : Type*} [AddZeroClass M] (U V : Fin N × ι → M) :
    extendFinZero (U + V) = extendFinZero U + extendFinZero V := by
  ext k i
  rcases lt_or_ge k N with hk | hk <;> simp [hk]

/-- Zero-padded sequence extension commutes with pointwise scalar multiplication. -/
lemma extendFinZero_smul {R M : Type*} [Zero M] [SMulZeroClass R M] (c : R)
    (V : Fin N × ι → M) :
    extendFinZero (c • V) = c • extendFinZero V := by
  ext k i
  rcases lt_or_ge k N with hk | hk <;> simp [hk]

end ZeroExtensionAlgebra

section BigOperatorInvariance

variable {N d : ℕ} {M : Type*} [CommMonoid M]

/-- Multiplying a flattened family `PaperLib.Fin.flattenEquiv` over $\mathrm{Fin}\,(N \cdot d)$
equals multiplying over $\mathrm{Fin}\,N \times \mathrm{Fin}\,d$. -/
@[to_additive
/-- Summing a flattened family `PaperLib.Fin.flattenEquiv` over $\mathrm{Fin}\,(N \cdot d)$
equals summing over $\mathrm{Fin}\,N \times \mathrm{Fin}\,d$. -/]
theorem prod_flattenEquiv (V : Fin N × Fin d → M) :
    (∏ m : Fin (N * d), flattenEquiv N d M V m) = ∏ p : Fin N × Fin d, V p :=
  finProdFinEquiv.symm.prod_comp V

/-- Multiplying a flattened curried family `PaperLib.Fin.flattenHorizonEquiv` over
$\mathrm{Fin}\,(N \cdot d)$ equals the iterated double product over $\mathrm{Fin}\,N$ and
$\mathrm{Fin}\,d$. -/
@[to_additive
/-- Summing a flattened curried family `PaperLib.Fin.flattenHorizonEquiv` over
$\mathrm{Fin}\,(N \cdot d)$ equals the iterated double sum over $\mathrm{Fin}\,N$ and
$\mathrm{Fin}\,d$. -/]
theorem prod_flattenHorizonEquiv (v : Fin N → Fin d → M) :
    (∏ m : Fin (N * d), flattenHorizonEquiv N d M v m) = ∏ k : Fin N, ∏ i : Fin d, v k i :=
  (prod_flattenEquiv (Function.uncurry v)).trans (Fintype.prod_prod_type (Function.uncurry v))

end BigOperatorInvariance

section AdditiveEquivalences

variable {N d : ℕ} {M : Type*} [Add M]

variable (N d M) in
/-- Canonical additive equivalence flattening product-indexed tuples
$\mathrm{Fin}\,N \times \mathrm{Fin}\,d \to M$ onto $\mathrm{Fin}\,(N \cdot d) \to M$ via
`finProdFinEquiv`. -/
def flattenAddEquiv : (Fin N × Fin d → M) ≃+ (Fin (N * d) → M) where
  toEquiv := flattenEquiv N d M
  map_add' _ _ := rfl

variable (N d M) in
/-- The underlying equivalence of `PaperLib.Fin.flattenAddEquiv` is `PaperLib.Fin.flattenEquiv`.
-/
@[simp]
lemma toEquiv_flattenAddEquiv :
    (flattenAddEquiv N d M : (Fin N × Fin d → M) ≃ (Fin (N * d) → M)) = flattenEquiv N d M := by
  rfl

/-- Evaluates `PaperLib.Fin.flattenAddEquiv` at flat index $m \in \mathrm{Fin}\,(N \cdot d)$. -/
@[simp, grind =]
lemma flattenAddEquiv_apply (V : Fin N × Fin d → M) (m : Fin (N * d)) :
    flattenAddEquiv N d M V m = V (finProdFinEquiv.symm m) := by
  rfl

/-- Evaluates the inverse of `PaperLib.Fin.flattenAddEquiv` at block-coordinate pair
$p \in \mathrm{Fin}\,N \times \mathrm{Fin}\,d$. -/
@[simp, grind =]
lemma flattenAddEquiv_symm_apply (w : Fin (N * d) → M) (p : Fin N × Fin d) :
    (flattenAddEquiv N d M).symm w p = w (finProdFinEquiv p) := by
  rfl

variable (N d M) in
/-- Canonical additive equivalence flattening curried $N$-step block families
$\mathrm{Fin}\,N \to \mathrm{Fin}\,d \to M$ onto $\mathrm{Fin}\,(N \cdot d) \to M$. -/
def flattenHorizonAddEquiv : (Fin N → Fin d → M) ≃+ (Fin (N * d) → M) where
  toEquiv := flattenHorizonEquiv N d M
  map_add' _ _ := rfl

variable (N d M) in
/-- The underlying equivalence of `PaperLib.Fin.flattenHorizonAddEquiv` is
`PaperLib.Fin.flattenHorizonEquiv`. -/
@[simp]
lemma toEquiv_flattenHorizonAddEquiv :
    (flattenHorizonAddEquiv N d M : (Fin N → Fin d → M) ≃ (Fin (N * d) → M)) =
      flattenHorizonEquiv N d M := by
  rfl

/-- Evaluates `PaperLib.Fin.flattenHorizonAddEquiv` at flat index $m \in \mathrm{Fin}\,(N \cdot d)$.
-/
@[simp, grind =]
lemma flattenHorizonAddEquiv_apply (v : Fin N → Fin d → M) (m : Fin (N * d)) :
    flattenHorizonAddEquiv N d M v m = Function.uncurry v (finProdFinEquiv.symm m) := by
  rfl

/-- Evaluates the inverse of `PaperLib.Fin.flattenHorizonAddEquiv` at step $k \in \mathrm{Fin}\,N$
and coordinate $i \in \mathrm{Fin}\,d$. -/
@[simp, grind =]
lemma flattenHorizonAddEquiv_symm_apply (w : Fin (N * d) → M) (k : Fin N) (i : Fin d) :
    (flattenHorizonAddEquiv N d M).symm w k i = w (finProdFinEquiv (k, i)) := by
  rfl

end AdditiveEquivalences

section ModuleLinearMapsAndEquivalences

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {N d : ℕ}

variable (R M ι N) in
/-- Initial $N$-step sequence truncation bundled as an $R$-linear map. -/
def concatNatZeroLinearMap : (ℕ → ι → M) →ₗ[R] (Fin N × ι → M) where
  toFun := concatNatZero N
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (R M ι N) in
/-- The underlying function of `PaperLib.Fin.concatNatZeroLinearMap` is
`PaperLib.Fin.concatNatZero`. -/
lemma coe_concatNatZeroLinearMap :
    ⇑(concatNatZeroLinearMap R M ι N) = concatNatZero N := by
  rfl

/-- Evaluates `PaperLib.Fin.concatNatZeroLinearMap` via `PaperLib.Fin.concatNatZero`. -/
@[simp, grind =]
lemma concatNatZeroLinearMap_apply (v : ℕ → ι → M) :
    concatNatZeroLinearMap R M ι N v = concatNatZero N v := by
  rfl

variable (R M ι N) in
/-- Unit-shifted $N$-step sequence truncation bundled as an $R$-linear map. -/
def concatNatSuccLinearMap : (ℕ → ι → M) →ₗ[R] (Fin N × ι → M) where
  toFun := concatNatSucc N
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (R M ι N) in
/-- The underlying function of `PaperLib.Fin.concatNatSuccLinearMap` is
`PaperLib.Fin.concatNatSucc`. -/
lemma coe_concatNatSuccLinearMap :
    ⇑(concatNatSuccLinearMap R M ι N) = concatNatSucc N := by
  rfl

/-- Evaluates `PaperLib.Fin.concatNatSuccLinearMap` via `PaperLib.Fin.concatNatSucc`. -/
@[simp, grind =]
lemma concatNatSuccLinearMap_apply (x : ℕ → ι → M) :
    concatNatSuccLinearMap R M ι N x = concatNatSucc N x := by
  rfl

variable (R M ι N) in
/-- Zero-padded sequence extension bundled as an $R$-linear map. -/
def extendFinZeroLinearMap : (Fin N × ι → M) →ₗ[R] (ℕ → ι → M) where
  toFun := extendFinZero
  map_add' := extendFinZero_add
  map_smul' := extendFinZero_smul

variable (R M ι N) in
/-- The underlying function of `PaperLib.Fin.extendFinZeroLinearMap` is
`PaperLib.Fin.extendFinZero`. -/
lemma coe_extendFinZeroLinearMap :
    ⇑(extendFinZeroLinearMap R M ι N) = extendFinZero := by
  rfl

/-- Evaluates `PaperLib.Fin.extendFinZeroLinearMap` via `PaperLib.Fin.extendFinZero`. -/
@[simp, grind =]
lemma extendFinZeroLinearMap_apply (V : Fin N × ι → M) :
    extendFinZeroLinearMap R M ι N V = extendFinZero V := by
  rfl

/-- `PaperLib.Fin.concatNatZeroLinearMap` is an $R$-linear retraction of
`PaperLib.Fin.extendFinZeroLinearMap`. -/
@[simp, grind =]
theorem concatNatZeroLinearMap_comp_extendFinZeroLinearMap :
    (concatNatZeroLinearMap R M ι N).comp (extendFinZeroLinearMap R M ι N) = LinearMap.id := by
  ext V ⟨k, i⟩
  simp

variable (R M ι N) in
/-- Idempotent $R$-linear finite-horizon projection on sequences $\mathbb{N} \to \iota \to M$,
truncating to the first $N$ steps via `PaperLib.Fin.concatNatZeroLinearMap` and extending by zero
via `PaperLib.Fin.extendFinZeroLinearMap`. -/
def horizonProjLinearMap : (ℕ → ι → M) →ₗ[R] (ℕ → ι → M) :=
  (extendFinZeroLinearMap R M ι N).comp (concatNatZeroLinearMap R M ι N)

variable (R M ι N) in
/-- Factorization of `PaperLib.Fin.horizonProjLinearMap` as zero-extension after initial
truncation. -/
lemma horizonProjLinearMap_eq_comp :
    horizonProjLinearMap R M ι N =
      (extendFinZeroLinearMap R M ι N).comp (concatNatZeroLinearMap R M ι N) := by
  rfl

/-- Evaluates `PaperLib.Fin.horizonProjLinearMap` on a sequence $v : \mathbb{N} \to \iota \to M$.
-/
@[simp, grind =]
lemma horizonProjLinearMap_apply (v : ℕ → ι → M) :
    horizonProjLinearMap R M ι N v = extendFinZero (concatNatZero N v) := by
  rfl

/-- At any step $k < N$, `PaperLib.Fin.horizonProjLinearMap` leaves $v(k)$ unchanged. -/
lemma horizonProjLinearMap_lt (v : ℕ → ι → M) {k : ℕ} (hk : k < N) :
    horizonProjLinearMap R M ι N v k = v k := by
  ext i
  simp [hk]

/-- At any step $k \ge N$, `PaperLib.Fin.horizonProjLinearMap` vanishes identically on $\iota$. -/
lemma horizonProjLinearMap_of_le (v : ℕ → ι → M) {k : ℕ} (hk : N ≤ k) :
    horizonProjLinearMap R M ι N v k = 0 := by
  simp [hk]

/-- `PaperLib.Fin.horizonProjLinearMap` is idempotent as an $R$-linear endomorphism of
$\mathbb{N} \to \iota \to M$. -/
@[simp, grind =]
theorem horizonProjLinearMap_comp_self :
    (horizonProjLinearMap R M ι N).comp (horizonProjLinearMap R M ι N) =
      horizonProjLinearMap R M ι N := by
  rw [horizonProjLinearMap_eq_comp, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc (concatNatZeroLinearMap R M ι N),
    concatNatZeroLinearMap_comp_extendFinZeroLinearMap, LinearMap.id_comp]

/-- Pointwise idempotence of `PaperLib.Fin.horizonProjLinearMap`. -/
theorem horizonProjLinearMap_horizonProjLinearMap (v : ℕ → ι → M) :
    horizonProjLinearMap R M ι N (horizonProjLinearMap R M ι N v) =
      horizonProjLinearMap R M ι N v :=
  DFunLike.congr_fun (horizonProjLinearMap_comp_self (R := R) (M := M) (ι := ι) (N := N)) v

variable (R M N d) in
/-- Canonical $R$-linear equivalence flattening product-indexed tuples
$\mathrm{Fin}\,N \times \mathrm{Fin}\,d \to M$ onto $\mathrm{Fin}\,(N \cdot d) \to M$ via
`finProdFinEquiv`. -/
def flattenLinearEquiv : (Fin N × Fin d → M) ≃ₗ[R] (Fin (N * d) → M) :=
  LinearEquiv.funCongrLeft R M finProdFinEquiv.symm

variable (R M N d) in
/-- The underlying equivalence of `PaperLib.Fin.flattenLinearEquiv` is
`PaperLib.Fin.flattenEquiv`. -/
@[simp]
lemma toEquiv_flattenLinearEquiv :
    (flattenLinearEquiv R M N d).toEquiv = flattenEquiv N d M := by
  rfl

variable (R M N d) in
/-- The underlying additive equivalence of `PaperLib.Fin.flattenLinearEquiv` is
`PaperLib.Fin.flattenAddEquiv`. -/
@[simp]
lemma toAddEquiv_flattenLinearEquiv :
    (flattenLinearEquiv R M N d).toAddEquiv = flattenAddEquiv N d M := by
  rfl

/-- Evaluates `PaperLib.Fin.flattenLinearEquiv` at flat index $m \in \mathrm{Fin}\,(N \cdot d)$.
-/
@[simp, grind =]
lemma flattenLinearEquiv_apply (V : Fin N × Fin d → M) (m : Fin (N * d)) :
    flattenLinearEquiv R M N d V m = V (finProdFinEquiv.symm m) := by
  rfl

/-- Evaluates the inverse of `PaperLib.Fin.flattenLinearEquiv` at block-coordinate pair
$p \in \mathrm{Fin}\,N \times \mathrm{Fin}\,d$. -/
@[simp, grind =]
lemma flattenLinearEquiv_symm_apply (w : Fin (N * d) → M) (p : Fin N × Fin d) :
    (flattenLinearEquiv R M N d).symm w p = w (finProdFinEquiv p) := by
  rfl

variable (R M N d) in
/-- Canonical $R$-linear equivalence flattening curried $N$-step block families
$\mathrm{Fin}\,N \to \mathrm{Fin}\,d \to M$ onto $\mathrm{Fin}\,(N \cdot d) \to M$, composing the
inverse of `LinearEquiv.curry` with `PaperLib.Fin.flattenLinearEquiv`. -/
def flattenHorizonLinearEquiv : (Fin N → Fin d → M) ≃ₗ[R] (Fin (N * d) → M) :=
  (LinearEquiv.curry R M (Fin N) (Fin d)).symm.trans (flattenLinearEquiv R M N d)

variable (R M N d) in
/-- The underlying equivalence of `PaperLib.Fin.flattenHorizonLinearEquiv` is
`PaperLib.Fin.flattenHorizonEquiv`. -/
@[simp]
lemma toEquiv_flattenHorizonLinearEquiv :
    (flattenHorizonLinearEquiv R M N d).toEquiv = flattenHorizonEquiv N d M := by
  rfl

variable (R M N d) in
/-- The underlying additive equivalence of `PaperLib.Fin.flattenHorizonLinearEquiv` is
`PaperLib.Fin.flattenHorizonAddEquiv`. -/
@[simp]
lemma toAddEquiv_flattenHorizonLinearEquiv :
    (flattenHorizonLinearEquiv R M N d).toAddEquiv = flattenHorizonAddEquiv N d M := by
  rfl

/-- Evaluates `PaperLib.Fin.flattenHorizonLinearEquiv` at flat index
$m \in \mathrm{Fin}\,(N \cdot d)$. -/
@[simp, grind =]
lemma flattenHorizonLinearEquiv_apply (v : Fin N → Fin d → M) (m : Fin (N * d)) :
    flattenHorizonLinearEquiv R M N d v m = Function.uncurry v (finProdFinEquiv.symm m) := by
  rfl

/-- Evaluates the inverse of `PaperLib.Fin.flattenHorizonLinearEquiv` at step
$k \in \mathrm{Fin}\,N$ and coordinate $i \in \mathrm{Fin}\,d$. -/
@[simp, grind =]
lemma flattenHorizonLinearEquiv_symm_apply (w : Fin (N * d) → M) (k : Fin N) (i : Fin d) :
    (flattenHorizonLinearEquiv R M N d).symm w k i = w (finProdFinEquiv (k, i)) := by
  rfl

end ModuleLinearMapsAndEquivalences

section Examples

-- Non-vacuity witness on the nontrivial carrier `ℤ`: flattening the 2-step, 3-coordinate family
-- `v(0, i) = i + 1`, `v(1, i) = -(i + 10)` yields `(1, 2, 3, -10, -11, -12)`.
example :
    flattenHorizonEquiv 2 3 ℤ
        (fun (k : Fin 2) (i : Fin 3) ↦ if k = 0 then (i : ℤ) + 1 else -((i : ℤ) + 10)) =
      ![(1 : ℤ), 2, 3, -10, -11, -12] := by
  ext m
  revert m
  decide

end Examples

end PaperLib.Fin
