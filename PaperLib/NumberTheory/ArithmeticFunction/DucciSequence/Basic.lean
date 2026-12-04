module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Ducci Operators, Cycles, Tail Lengths, and Periods

This module develops the foundational theory of the modular Ducci operator on `n`-tuples over
commutative additive monoids, semirings, and residue rings `ZMod m`.

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Ducci.shift`, `PaperLib.Ducci.shiftLinearMap`: cyclic left shift operator on
  `Fin n → R` as an additive monoid homomorphism and an `R`-linear map.
* `PaperLib.Ducci.step`, `PaperLib.Ducci.stepLinearMap`: modular Ducci step operator
  `x ↦ (i ↦ x i + x (finRotate n i))` as an additive monoid homomorphism and an `R`-linear map.
* `PaperLib.Ducci.basicTuple`: the standard basic tuple `(0, ..., 0, 1) ∈ R^n`.
* `PaperLib.Ducci.cycle`: the set of tuples visited periodically along the Ducci sequence of `u`.
* `PaperLib.Ducci.len`, `PaperLib.Ducci.per`: tail length and minimal period of a Ducci sequence
  over `ZMod m`.
* `PaperLib.Ducci.maxLen`, `PaperLib.Ducci.maxPer`: maximal tail length `L_m(n)` and maximal
  period `P_m(n)` on `(ZMod m)^n`.
* `PaperLib.Ducci.cycleSet`, `PaperLib.Ducci.cycleSubgroup`: the set and additive subgroup of all
  tuples lying in some Ducci cycle.

## Main results

* `PaperLib.Ducci.commute_step_shift`, `PaperLib.Ducci.iterate_step_shift`,
  `PaperLib.Ducci.sum_step`, `PaperLib.Ducci.sum_iterate_step`, `PaperLib.Ducci.map_shift`,
  `PaperLib.Ducci.map_step`, `PaperLib.Ducci.iterate_map_step`: commutation, coordinate-sum
  doubling, and homomorphism functoriality.
* `PaperLib.Ducci.basicTuple_eq_single`, `PaperLib.Ducci.map_basicTuple`,
  `PaperLib.Ducci.eq_sum_iterate_shift_basicTuple`,
  `PaperLib.Ducci.iterate_step_eq_sum_shift_basicTuple`: cyclic-shift basis decomposition of
  arbitrary tuples and iterated Ducci steps.
* `PaperLib.Ducci.exists_iterate_add_eq`, `PaperLib.Ducci.len_spec`, `PaperLib.Ducci.len_le`,
  `PaperLib.Ducci.iterate_mem_cycleSet_iff`, `PaperLib.Ducci.mem_cycleSet_iff_periodicPts`,
  `PaperLib.Ducci.len_eq_zero_iff`, `PaperLib.Ducci.per_pos`, `PaperLib.Ducci.per_spec`,
  `PaperLib.Ducci.per_le`, `PaperLib.Ducci.iterate_len_add_per`,
  `PaperLib.Ducci.per_eq_minimalPeriod`, `PaperLib.Ducci.per_dvd_iff`,
  `PaperLib.Ducci.per_dvd_of_iterate_eq`, `PaperLib.Ducci.iterate_eq_of_len_le_of_per_dvd`:
  pigeonhole periodicity and least-tail-length / minimal-period characterizations.
* `PaperLib.Ducci.len_step_of_notMem_cycleSet`, `PaperLib.Ducci.len_step_of_mem_cycleSet`,
  `PaperLib.Ducci.per_step`, `PaperLib.Ducci.step_mem_cycleSet`,
  `PaperLib.Ducci.shift_mem_cycleSet`, `PaperLib.Ducci.step_injOn_cycleSet`: cycle-set invariance
  and one-step transitions.
* `PaperLib.Ducci.len_le_maxLen`, `PaperLib.Ducci.per_dvd_maxPer`: Breuer's universality bounds.
* `PaperLib.Ducci.maxLen_le_of_dvd`, `PaperLib.Ducci.maxPer_dvd_of_dvd`: Dular's divisibility
  monotonicity in the modulus.
* `PaperLib.Ducci.maxLen_three_four`, `PaperLib.Ducci.maxPer_three_four`: concrete evaluations on
  `(ZMod 4)^3`.

## References

* A. Ehrlich, *Periods in Ducci's n-Number Game of Differences*, The Fibonacci Quarterly **28**
  (1990), no. 4, 302–305, `doi:10.1080/00150517.1990.12429467`.
* N. J. Calkin, J. G. Stevens, and D. M. Thomas, *A Characterization for the Length of Cycles of
  the N-Number Ducci Game*, The Fibonacci Quarterly **43** (2005), no. 1, 53–59,
  `doi:10.1080/00150517.2005.12428392`.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*,
  Mathematical Surveys and Monographs **104**, American Mathematical Society, Providence, RI,
  2003, `doi:10.1090/surv/104`.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications **20**, Cambridge University Press, Cambridge, 1997,
  `doi:10.1017/cbo9780511525926`.
-/

public section

namespace PaperLib.Ducci

/-! ### Cyclic Shift and Ducci Step Operators -/

/-- Cyclic left shift operator on `Fin n → R`, sending `x` to `i ↦ x (finRotate n i)`. -/
def shift (n : ℕ) (R : Type*) [AddCommMonoid R] : (Fin n → R) →+ (Fin n → R) where
  toFun x i := x (finRotate n i)
  map_zero' := by rfl
  map_add' _ _ := by rfl

/-- Definitional unfolding of `PaperLib.Ducci.shift`. -/
theorem shift_def (n : ℕ) (R : Type*) [AddCommMonoid R] (x : Fin n → R) :
    shift n R x = fun i ↦ x (finRotate n i) := by
  rfl

/-- Coordinate evaluation of `PaperLib.Ducci.shift`. -/
@[simp, grind =]
theorem shift_apply {n : ℕ} {R : Type*} [AddCommMonoid R] (x : Fin n → R) (i : Fin n) :
    shift n R x i = x (finRotate n i) := by
  rfl

/-- `R`-linear cyclic left shift operator on `Fin n → R`. -/
def shiftLinearMap (n : ℕ) (R : Type*) [Semiring R] : (Fin n → R) →ₗ[R] (Fin n → R) where
  toFun x i := x (finRotate n i)
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- Coordinate evaluation of `PaperLib.Ducci.shiftLinearMap`. -/
@[simp, grind =]
theorem shiftLinearMap_apply {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) (i : Fin n) :
    shiftLinearMap n R x i = x (finRotate n i) := by
  rfl

/-- Coordinate evaluation of iterated `PaperLib.Ducci.shift`. -/
@[simp, grind =]
theorem iterate_shift_apply {n : ℕ} {R : Type*} [AddCommMonoid R] (k : ℕ)
    (x : Fin n → R) (i : Fin n) :
    (shift n R)^[k] x i = x ((finRotate n)^[k] i) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, shift_apply]
    exact congrArg x (Function.iterate_succ_apply' (finRotate n) k i).symm

/-- The Ducci step operator on `Fin n → R`, sending `x` to `i ↦ x i + x (finRotate n i)`. -/
def step (n : ℕ) (R : Type*) [AddCommMonoid R] : (Fin n → R) →+ (Fin n → R) where
  toFun x i := x i + x (finRotate n i)
  map_zero' := by
    ext i
    simp
  map_add' x y := by
    ext i
    simp [add_add_add_comm]

/-- Definitional unfolding of `PaperLib.Ducci.step`. -/
theorem step_def (n : ℕ) (R : Type*) [AddCommMonoid R] (x : Fin n → R) :
    step n R x = fun i ↦ x i + x (finRotate n i) := by
  rfl

/-- Coordinate evaluation of `PaperLib.Ducci.step`. -/
@[simp, grind =]
theorem step_apply {n : ℕ} {R : Type*} [AddCommMonoid R] (x : Fin n → R) (i : Fin n) :
    step n R x i = x i + x (finRotate n i) := by
  rfl

/-- Decomposition of `PaperLib.Ducci.step` as `id + shift`. -/
theorem step_eq_add_shift {n : ℕ} {R : Type*} [AddCommMonoid R] (x : Fin n → R) :
    step n R x = x + shift n R x := by
  rfl

/-- `R`-linear Ducci step operator on `Fin n → R`. -/
def stepLinearMap (n : ℕ) (R : Type*) [Semiring R] : (Fin n → R) →ₗ[R] (Fin n → R) where
  toFun x i := x i + x (finRotate n i)
  map_add' x y := by
    ext i
    simp [add_add_add_comm]
  map_smul' r x := by
    ext i
    simp [mul_add]

/-- Coordinate evaluation of `PaperLib.Ducci.stepLinearMap`. -/
@[simp, grind =]
theorem stepLinearMap_apply {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) (i : Fin n) :
    stepLinearMap n R x i = x i + x (finRotate n i) := by
  rfl

/-- The Ducci step operator commutes with the cyclic left shift. -/
theorem commute_step_shift (n : ℕ) (R : Type*) [AddCommMonoid R] :
    Function.Commute (step n R) (shift n R) :=
  fun _ ↦ rfl

/-- Iterated Ducci steps commute with the cyclic left shift. -/
theorem iterate_step_shift {n : ℕ} {R : Type*} [AddCommMonoid R] (r : ℕ) (x : Fin n → R) :
    (step n R)^[r] (shift n R x) = shift n R ((step n R)^[r] x) :=
  (commute_step_shift n R).iterate_left r x

private theorem iterate_step_zero {n : ℕ} {R : Type*} [AddCommMonoid R] (k : ℕ) :
    (step n R)^[k] (0 : Fin n → R) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

private theorem iterate_step_add {n : ℕ} {R : Type*} [AddCommMonoid R] (k : ℕ)
    (x y : Fin n → R) :
    (step n R)^[k] (x + y) = (step n R)^[k] x + (step n R)^[k] y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, map_add, ih]

private theorem iterate_step_neg {n : ℕ} {R : Type*} [AddCommGroup R] (k : ℕ)
    (x : Fin n → R) :
    (step n R)^[k] (-x) = -(step n R)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, map_neg, ih]

private theorem iterate_step_sum {n : ℕ} {R : Type*} [AddCommMonoid R] {ι : Type*}
    (s : Finset ι) (f : ι → Fin n → R) (k : ℕ) :
    (step n R)^[k] (∑ j ∈ s, f j) = ∑ j ∈ s, (step n R)^[k] (f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, iterate_step_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, iterate_step_add, ih]

/-- One Ducci step doubles the sum of all coordinates. -/
theorem sum_step {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) :
    ∑ i : Fin n, step n R x i = 2 * ∑ i : Fin n, x i := by
  simp only [step_apply, Finset.sum_add_distrib]
  have hrot : ∑ i : Fin n, x (finRotate n i) = ∑ i : Fin n, x i :=
    Fintype.sum_equiv (finRotate n) _ x (fun _ ↦ rfl)
  rw [hrot, two_mul]

/-- After `r` Ducci steps, the coordinate sum is multiplied by `2 ^ r`. -/
theorem sum_iterate_step {n : ℕ} {R : Type*} [Semiring R] (r : ℕ) (x : Fin n → R) :
    ∑ i : Fin n, (step n R)^[r] x i = 2 ^ r * ∑ i : Fin n, x i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', sum_step, ih, ← mul_assoc, ← pow_succ']

/-- Any map between additive commutative monoids commutes with `PaperLib.Ducci.shift`. -/
theorem map_shift {n : ℕ} {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
    (φ : R → S) (x : Fin n → R) :
    shift n S (φ ∘ x) = φ ∘ shift n R x := by
  rfl

/-- Additive monoid homomorphisms commute with `PaperLib.Ducci.step`. -/
theorem map_step {n : ℕ} {R S F : Type*} [AddCommMonoid R] [AddCommMonoid S]
    [FunLike F R S] [AddMonoidHomClass F R S] (φ : F) (x : Fin n → R) :
    step n S (φ ∘ x) = φ ∘ step n R x := by
  ext i
  simp

/-- Additive monoid homomorphisms commute with iterated `PaperLib.Ducci.step`. -/
theorem iterate_map_step {n : ℕ} {R S F : Type*} [AddCommMonoid R] [AddCommMonoid S]
    [FunLike F R S] [AddMonoidHomClass F R S] (φ : F) (r : ℕ) (x : Fin n → R) :
    (step n S)^[r] (φ ∘ x) = φ ∘ (step n R)^[r] x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply, map_step, ih]

/-! ### Basic Tuple and Cyclic-Shift Basis Decomposition -/

/-- The basic Ducci tuple `(0, ..., 0, 1) ∈ R^n` with `1` in the last coordinate. -/
def basicTuple (n : ℕ) (R : Type*) [Zero R] [One R] : Fin n → R :=
  fun (i : Fin n) ↦ if (i : ℕ) + 1 = n then 1 else 0

/-- Definitional unfolding of `PaperLib.Ducci.basicTuple`. -/
theorem basicTuple_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    basicTuple n R = fun (i : Fin n) ↦ if (i : ℕ) + 1 = n then 1 else 0 := by
  rfl

/-- Coordinate evaluation of `PaperLib.Ducci.basicTuple`. -/
@[simp, grind =]
theorem basicTuple_apply {n : ℕ} {R : Type*} [Zero R] [One R] (i : Fin n) :
    basicTuple n R i = if (i : ℕ) + 1 = n then 1 else 0 := by
  rfl

/-- Identification of `PaperLib.Ducci.basicTuple` with `Pi.single (-1) 1` when `n ≠ 0`. -/
theorem basicTuple_eq_single (n : ℕ) (R : Type*) [NeZero n] [Zero R] [One R] :
    basicTuple n R = Pi.single (-1 : Fin n) (1 : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hlast : (-1 : Fin (k + 1)) = Fin.last k := by
    rw [← neg_inj, neg_neg, Fin.neg_last]
  ext i
  rw [basicTuple_apply, Pi.single_apply, hlast]
  have hiff : (i : ℕ) + 1 = k + 1 ↔ i = Fin.last k := by
    rw [Fin.ext_iff, Fin.val_last]
    omega
  by_cases h1 : (i : ℕ) + 1 = k + 1
  · have h2 : i = Fin.last k := hiff.mp h1
    simp [h2]
  · have h2 : i ≠ Fin.last k := fun h ↦ h1 (hiff.mpr h)
    simp only [h2, ↓reduceIte, Nat.succ_eq_add_one, Nat.add_right_cancel_iff]
    rw [ite_eq_right_iff]
    intro hik
    exact absurd (Fin.ext hik) h2

/-- Zero- and one-preserving homomorphisms send `PaperLib.Ducci.basicTuple n R` to
`PaperLib.Ducci.basicTuple n S`. -/
theorem map_basicTuple (n : ℕ) {R S F : Type*} [Zero R] [One R] [Zero S] [One S]
    [FunLike F R S] [ZeroHomClass F R S] [OneHomClass F R S] (φ : F) :
    φ ∘ basicTuple n R = basicTuple n S := by
  ext i
  simp only [Function.comp_apply, basicTuple_apply]
  split_ifs <;> simp

private theorem val_finRotate_iterate {m : ℕ} (k : ℕ) (i : Fin (m + 1)) :
    ((finRotate (m + 1))^[k] i : ℕ) = (i + k) % (m + 1) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', coe_finRotate, ih]
    have hmod : (i + (k + 1)) % (m + 1) = ((i + k) % (m + 1) + 1) % (m + 1) := by
      rw [← add_assoc, Nat.mod_add_mod]
    split_ifs with h
    · have hval : (i + k) % (m + 1) = m := by rw [← ih, h, Fin.val_last]
      rw [hmod, hval, Nat.mod_self]
    · have hlt : (i + k) % (m + 1) < m := by
        rw [← ih]
        exact Fin.val_lt_last h
      have hlt2 : (i + k) % (m + 1) + 1 < m + 1 := by omega
      rw [hmod, Nat.mod_eq_of_lt hlt2]

private theorem finRotate_iterate_eq_add {m : ℕ} (i j : Fin (m + 1)) :
    (finRotate (m + 1))^[j.val] i = i + j :=
  Fin.ext (by rw [val_finRotate_iterate, Fin.val_add])

/-- Every tuple `u : Fin n → R` (`n ≠ 0`) is a linear combination of cyclic shifts of
`PaperLib.Ducci.basicTuple`. -/
theorem eq_sum_iterate_shift_basicTuple {n : ℕ} {R : Type*} [NeZero n] [Semiring R]
    (u : Fin n → R) :
    u = ∑ j : Fin n, u (-1 - j) • (shift n R)^[j.val] (basicTuple n R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  ext i
  rw [basicTuple_eq_single]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, iterate_shift_apply,
    finRotate_iterate_eq_add, Pi.single_apply]
  rw [Finset.sum_eq_single (-1 - i)]
  · simp
  · intro j _ hj
    have hne : i + j ≠ -1 := fun h ↦ hj (eq_sub_of_add_eq' h)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ (-1 - i)) hmem

/-- Iterated Ducci steps on `u : Fin n → R` (`n ≠ 0`) expand as a linear combination of cyclic
shifts of the iterated Ducci steps on `PaperLib.Ducci.basicTuple`. -/
theorem iterate_step_eq_sum_shift_basicTuple {n : ℕ} {R : Type*} [NeZero n] [CommSemiring R]
    (r : ℕ) (u : Fin n → R) :
    (step n R)^[r] u =
      ∑ j : Fin n, u (-1 - j) • (shift n R)^[j.val] ((step n R)^[r] (basicTuple n R)) := by
  have hlin : ∀ (k : ℕ) (c : R) (x : Fin n → R),
      (step n R)^[k] (c • x) = c • (step n R)^[k] x := by
    intro k c x
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have h1 : step n R (c • x) = c • step n R x := by
        ext i
        simp [mul_add]
      rw [h1, ih]
  conv_lhs => rw [eq_sum_iterate_shift_basicTuple u]
  rw [iterate_step_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hlin, (commute_step_shift n R).iterate_iterate r j.val]

/-! ### Cycles, Tail Lengths, Periods, and Cycle Subgroup -/

/-- The Ducci cycle of `u : Fin n → ZMod m`: the set of tuples visited periodically along the
Ducci sequence of `u`. -/
def cycle (n m : ℕ) (u : Fin n → ZMod m) : Set (Fin n → ZMod m) :=
  {v | ∃ α β : ℕ, 0 < β ∧ (step n (ZMod m))^[α + β] u = v ∧ (step n (ZMod m))^[α] u = v}

/-- Definitional unfolding of `PaperLib.Ducci.cycle`. -/
theorem cycle_def (n m : ℕ) (u : Fin n → ZMod m) :
    cycle n m u =
      {v | ∃ α β : ℕ, 0 < β ∧ (step n (ZMod m))^[α + β] u = v ∧ (step n (ZMod m))^[α] u = v} := by
  rfl

/-- Membership characterization for `PaperLib.Ducci.cycle`. -/
theorem mem_cycle_iff {n m : ℕ} (u v : Fin n → ZMod m) :
    v ∈ cycle n m u ↔
      ∃ α β : ℕ, 0 < β ∧ (step n (ZMod m))^[α + β] u = v ∧ (step n (ZMod m))^[α] u = v := by
  rfl

/-- The tail length `Len(u)` of the Ducci sequence of `u : Fin n → ZMod m`. -/
noncomputable def len (n m : ℕ) (u : Fin n → ZMod m) : ℕ :=
  sInf {α : ℕ | ∃ β : ℕ, 0 < β ∧ (step n (ZMod m))^[α + β] u = (step n (ZMod m))^[α] u}

/-- Definitional unfolding of `PaperLib.Ducci.len`. -/
theorem len_def (n m : ℕ) (u : Fin n → ZMod m) :
    len n m u =
      sInf {α : ℕ | ∃ β : ℕ, 0 < β ∧ (step n (ZMod m))^[α + β] u = (step n (ZMod m))^[α] u} := by
  rfl

/-- The period `Per(u)` of the Ducci sequence of `u : Fin n → ZMod m`. -/
noncomputable def per (n m : ℕ) (u : Fin n → ZMod m) : ℕ :=
  sInf {β : ℕ | 0 < β ∧ ∃ α : ℕ, (step n (ZMod m))^[α + β] u = (step n (ZMod m))^[α] u}

/-- Definitional unfolding of `PaperLib.Ducci.per`. -/
theorem per_def (n m : ℕ) (u : Fin n → ZMod m) :
    per n m u =
      sInf {β : ℕ | 0 < β ∧ ∃ α : ℕ, (step n (ZMod m))^[α + β] u = (step n (ZMod m))^[α] u} := by
  rfl

/-- The maximum Ducci tail length `L_m(n)` on `(ZMod m)^n`. -/
noncomputable def maxLen (n m : ℕ) : ℕ :=
  len n m (basicTuple n (ZMod m))

/-- The maximum Ducci period `P_m(n)` on `(ZMod m)^n`. -/
noncomputable def maxPer (n m : ℕ) : ℕ :=
  per n m (basicTuple n (ZMod m))

/-- Definitional unfolding of `PaperLib.Ducci.maxLen`. -/
theorem maxLen_def (n m : ℕ) : maxLen n m = len n m (basicTuple n (ZMod m)) := by
  rfl

/-- Definitional unfolding of `PaperLib.Ducci.maxPer`. -/
theorem maxPer_def (n m : ℕ) : maxPer n m = per n m (basicTuple n (ZMod m)) := by
  rfl

/-- The set `K((ZMod m)^n)` of all tuples lying in some Ducci cycle. -/
def cycleSet (n m : ℕ) : Set (Fin n → ZMod m) :=
  {u | ∃ v : Fin n → ZMod m, u ∈ cycle n m v}

/-- Definitional unfolding of `PaperLib.Ducci.cycleSet`. -/
theorem cycleSet_def (n m : ℕ) :
    cycleSet n m = {u | ∃ v : Fin n → ZMod m, u ∈ cycle n m v} := by
  rfl

/-- Membership characterization for `PaperLib.Ducci.cycleSet`. -/
theorem mem_cycleSet_iff {n m : ℕ} (u : Fin n → ZMod m) :
    u ∈ cycleSet n m ↔ ∃ v : Fin n → ZMod m, u ∈ cycle n m v := by
  rfl

/-- Characterization of `PaperLib.Ducci.cycleSet` as the periodic points of
`PaperLib.Ducci.step`. -/
theorem mem_cycleSet_iff_periodicPts {n m : ℕ} (u : Fin n → ZMod m) :
    u ∈ cycleSet n m ↔ u ∈ Function.periodicPts (step n (ZMod m)) := by
  constructor
  · rintro ⟨v, α, β, hβ, h1, h2⟩
    refine ⟨β, hβ, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt]
    conv_lhs => rw [← h2, ← Function.iterate_add_apply, add_comm β α, h1]
  · rintro ⟨β, hβ, h⟩
    exact ⟨u, 0, β, hβ, by simpa using h.eq, rfl⟩

/-- The additive subgroup `K((ZMod m)^n)` of tuples lying in some Ducci cycle. -/
def cycleSubgroup (n m : ℕ) : AddSubgroup (Fin n → ZMod m) where
  carrier := cycleSet n m
  zero_mem' := ⟨0, 0, 1, Nat.one_pos, by simp, rfl⟩
  add_mem' {x y} hx hy := by
    rw [mem_cycleSet_iff_periodicPts] at hx hy ⊢
    obtain ⟨β₁, hβ₁, hx1⟩ := hx
    obtain ⟨β₂, hβ₂, hy1⟩ := hy
    refine ⟨β₁ * β₂, Nat.mul_pos hβ₁ hβ₂, ?_⟩
    have hx' : (step n (ZMod m))^[β₁ * β₂] x = x := hx1.mul_const β₂
    have hy' : (step n (ZMod m))^[β₁ * β₂] y = y := hy1.const_mul β₁
    rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_step_add, hx', hy']
  neg_mem' {x} hx := by
    rw [mem_cycleSet_iff_periodicPts] at hx ⊢
    obtain ⟨β, hβ, hx1⟩ := hx
    refine ⟨β, hβ, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_step_neg, hx1.eq]

/-- Membership in `PaperLib.Ducci.cycleSubgroup` coincides with membership in
`PaperLib.Ducci.cycleSet`. -/
@[simp, grind =]
theorem mem_cycleSubgroup_iff {n m : ℕ} (u : Fin n → ZMod m) :
    u ∈ cycleSubgroup n m ↔ u ∈ cycleSet n m := by
  rfl

/-! ### Dynamical API for Positive Moduli -/

/-- Every Ducci sequence over `ZMod m` (`m ≠ 0`) eventually enters a cycle by the pigeonhole
principle. -/
theorem exists_iterate_add_eq {n m : ℕ} [NeZero m] (u : Fin n → ZMod m) :
    ∃ α β : ℕ, 0 < β ∧ (step n (ZMod m))^[α + β] u = (step n (ZMod m))^[α] u := by
  obtain ⟨i, j, hne, hij⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (step n (ZMod m))^[k] u)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨i, j - i, Nat.sub_pos_of_lt hlt, ?_⟩
    rw [Nat.add_sub_cancel' hlt.le, hij]
  · refine ⟨j, i - j, Nat.sub_pos_of_lt hlt, ?_⟩
    rw [Nat.add_sub_cancel' hlt.le, hij]

/-- Witness property for `PaperLib.Ducci.len`: at `len n m u` steps, the sequence repeats after some
positive period `β`. -/
theorem len_spec {n m : ℕ} [NeZero m] (u : Fin n → ZMod m) :
    ∃ β : ℕ, 0 < β ∧
      (step n (ZMod m))^[len n m u + β] u = (step n (ZMod m))^[len n m u] u :=
  Nat.sInf_mem
    (s := {α : ℕ | ∃ β : ℕ, 0 < β ∧ (step n (ZMod m))^[α + β] u = (step n (ZMod m))^[α] u})
    (exists_iterate_add_eq u)

/-- Minimality of `PaperLib.Ducci.len`: any `α` witnessing a positive-period repetition bounds
`len n m u` from above. -/
theorem len_le {n m : ℕ} {u : Fin n → ZMod m} {α β : ℕ} (hβ : 0 < β)
    (h : (step n (ZMod m))^[α + β] u = (step n (ZMod m))^[α] u) :
    len n m u ≤ α :=
  Nat.sInf_le ⟨β, hβ, h⟩

/-- The `k`-th iterate of `u` lies in `PaperLib.Ducci.cycleSet` if and only if `len n m u ≤ k`. -/
theorem iterate_mem_cycleSet_iff {n m : ℕ} [NeZero m] (u : Fin n → ZMod m) (k : ℕ) :
    (step n (ZMod m))^[k] u ∈ cycleSet n m ↔ len n m u ≤ k := by
  rw [mem_cycleSet_iff_periodicPts]
  constructor
  · rintro ⟨β, hβ, hk⟩
    refine len_le hβ ?_
    rw [add_comm, Function.iterate_add_apply]
    exact hk
  · intro hk
    obtain ⟨β, hβ, hlen⟩ := len_spec u
    refine ⟨β, hβ, ?_⟩
    have h1 : β + k = (k - len n m u) + (len n m u + β) := by omega
    have h2 : (k - len n m u) + len n m u = k := by omega
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, h1,
      Function.iterate_add_apply, hlen, ← Function.iterate_add_apply, h2]

/-- The iterate at `len n m u` lies in `PaperLib.Ducci.cycleSet`. -/
theorem iterate_len_mem_cycleSet {n m : ℕ} [NeZero m] (u : Fin n → ZMod m) :
    (step n (ZMod m))^[len n m u] u ∈ cycleSet n m :=
  (iterate_mem_cycleSet_iff u (len n m u)).mpr le_rfl

/-- The iterate at `len n m u` is a periodic point of `PaperLib.Ducci.step`. -/
theorem iterate_len_mem_periodicPts {n m : ℕ} [NeZero m] (u : Fin n → ZMod m) :
    (step n (ZMod m))^[len n m u] u ∈ Function.periodicPts (step n (ZMod m)) :=
  (mem_cycleSet_iff_periodicPts _).mp (iterate_len_mem_cycleSet u)

/-- A tuple has tail length `0` if and only if it belongs to `PaperLib.Ducci.cycleSet`. -/
theorem len_eq_zero_iff {n m : ℕ} [NeZero m] (u : Fin n → ZMod m) :
    len n m u = 0 ↔ u ∈ cycleSet n m := by
  simpa [Nat.le_zero] using (iterate_mem_cycleSet_iff u 0).symm

private theorem exists_per_witness {n m : ℕ} [NeZero m] (u : Fin n → ZMod m) :
    Set.Nonempty {β : ℕ | 0 < β ∧ ∃ α : ℕ, (step n (ZMod m))^[α + β] u = (step n (ZMod m))^[α] u}
    := by
  obtain ⟨α, β, hβ, h⟩ := exists_iterate_add_eq u
  exact ⟨β, hβ, α, h⟩

/-- Positivity of `PaperLib.Ducci.per` for positive modulus `m`. -/
theorem per_pos {n m : ℕ} [NeZero m] (u : Fin n → ZMod m) : 0 < per n m u :=
  (Nat.sInf_mem (exists_per_witness u)).1

/-- Witness property for `PaperLib.Ducci.per`: there exists `α` where the sequence repeats with
period `per n m u`. -/
theorem per_spec {n m : ℕ} [NeZero m] (u : Fin n → ZMod m) :
    ∃ α : ℕ, (step n (ZMod m))^[α + per n m u] u = (step n (ZMod m))^[α] u :=
  (Nat.sInf_mem (exists_per_witness u)).2

/-- Minimality of `PaperLib.Ducci.per`: any positive `β` witnessing a repetition bounds
`per n m u` from above. -/
theorem per_le {n m : ℕ} {u : Fin n → ZMod m} {α β : ℕ} (hβ : 0 < β)
    (h : (step n (ZMod m))^[α + β] u = (step n (ZMod m))^[α] u) :
    per n m u ≤ β :=
  Nat.sInf_le ⟨hβ, α, h⟩

private theorem isPeriodicPt_iterate_len_of_le {n m : ℕ} [NeZero m] {u : Fin n → ZMod m}
    {α β : ℕ} (hα : len n m u ≤ α)
    (h : (step n (ZMod m))^[α + β] u = (step n (ZMod m))^[α] u) :
    Function.IsPeriodicPt (step n (ZMod m)) β ((step n (ZMod m))^[len n m u] u) := by
  have h1 : β + (α - len n m u) + len n m u = α + β := by omega
  have h2 : α - len n m u + len n m u = α := by omega
  have hper : Function.IsPeriodicPt (step n (ZMod m)) β
      ((step n (ZMod m))^[α - len n m u] ((step n (ZMod m))^[len n m u] u)) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply, ← Function.iterate_add_apply, h1, h2, h]
  exact Function.isPeriodicPt_of_mem_periodicPts_of_isPeriodicPt_iterate
    (iterate_len_mem_periodicPts u) hper

/-- The Ducci sequence of `u` enters its cycle at step `len n m u` and repeats after `per n m u`
steps. -/
theorem iterate_len_add_per {n m : ℕ} [NeZero m] (u : Fin n → ZMod m) :
    (step n (ZMod m))^[len n m u + per n m u] u = (step n (ZMod m))^[len n m u] u := by
  obtain ⟨α, hα⟩ := per_spec u
  have hres := isPeriodicPt_iterate_len_of_le (len_le (per_pos u) hα) hα
  rwa [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply,
    add_comm (per n m u)] at hres

/-- Identification of `PaperLib.Ducci.per u` with the minimal period of
`(step n (ZMod m))^[len n m u] u`. -/
theorem per_eq_minimalPeriod {n m : ℕ} [NeZero m] (u : Fin n → ZMod m) :
    per n m u = Function.minimalPeriod (step n (ZMod m)) ((step n (ZMod m))^[len n m u] u) := by
  apply le_antisymm
  · refine per_le (α := len n m u)
      (Function.minimalPeriod_pos_of_mem_periodicPts (iterate_len_mem_periodicPts u)) ?_
    rw [add_comm, Function.iterate_add_apply, Function.iterate_minimalPeriod]
  · refine Function.IsPeriodicPt.minimalPeriod_le (per_pos u) ?_
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply,
      add_comm (per n m u)]
    exact iterate_len_add_per u

/-- Divisibility characterization of `PaperLib.Ducci.per`: `per n m u ∣ β` if and only if the
sequence at step `len n m u + β` agrees with step `len n m u`. -/
theorem per_dvd_iff {n m : ℕ} [NeZero m] (u : Fin n → ZMod m) (β : ℕ) :
    per n m u ∣ β ↔
      (step n (ZMod m))^[len n m u + β] u = (step n (ZMod m))^[len n m u] u := by
  rw [per_eq_minimalPeriod, ← Function.isPeriodicPt_iff_minimalPeriod_dvd,
    Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply,
    add_comm β (len n m u)]

/-- Any repetition offset `β` at an index `α ≥ len n m u` is divisible by `per n m u`. -/
theorem per_dvd_of_iterate_eq {n m : ℕ} [NeZero m] {u : Fin n → ZMod m} {α β : ℕ}
    (hα : len n m u ≤ α)
    (h : (step n (ZMod m))^[α + β] u = (step n (ZMod m))^[α] u) :
    per n m u ∣ β := by
  rw [per_dvd_iff]
  have hres := isPeriodicPt_iterate_len_of_le hα h
  rwa [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply,
    add_comm β] at hres

/-- If `len n m u ≤ α` and `per n m u ∣ β`, then `(step n (ZMod m))^[α + β] u` equals
`(step n (ZMod m))^[α] u`. -/
theorem iterate_eq_of_len_le_of_per_dvd {n m : ℕ} [NeZero m] {u : Fin n → ZMod m} {α β : ℕ}
    (hα : len n m u ≤ α) (hβ : per n m u ∣ β) :
    (step n (ZMod m))^[α + β] u = (step n (ZMod m))^[α] u := by
  have hlen : (step n (ZMod m))^[len n m u + β] u = (step n (ZMod m))^[len n m u] u :=
    (per_dvd_iff u β).mp hβ
  have h1 : α + β = (α - len n m u) + (len n m u + β) := by omega
  have h2 : (α - len n m u) + len n m u = α := by omega
  rw [h1, Function.iterate_add_apply, hlen, ← Function.iterate_add_apply, h2]

/-! ### Cycle Invariance, One-Step Transitions, Breuer's Lemma 1, and Dular Monotonicity -/

/-- `PaperLib.Ducci.cycleSet` is forward-invariant under `PaperLib.Ducci.step`. -/
theorem step_mem_cycleSet {n m : ℕ} {u : Fin n → ZMod m} (hu : u ∈ cycleSet n m) :
    step n (ZMod m) u ∈ cycleSet n m := by
  rw [mem_cycleSet_iff_periodicPts] at hu ⊢
  exact (Function.bijOn_periodicPts (step n (ZMod m))).mapsTo hu

/-- `PaperLib.Ducci.cycleSet` is invariant under `PaperLib.Ducci.shift`. -/
theorem shift_mem_cycleSet {n m : ℕ} {u : Fin n → ZMod m} (hu : u ∈ cycleSet n m) :
    shift n (ZMod m) u ∈ cycleSet n m := by
  rw [mem_cycleSet_iff_periodicPts] at hu ⊢
  exact (commute_step_shift n (ZMod m)).symm.semiconj.mapsTo_periodicPts hu

/-- `PaperLib.Ducci.step` is injective on `PaperLib.Ducci.cycleSet`. -/
theorem step_injOn_cycleSet (n m : ℕ) :
    Set.InjOn (step n (ZMod m)) (cycleSet n m) := by
  intro x hx y hy hxy
  rw [mem_cycleSet_iff_periodicPts] at hx hy
  exact (Function.bijOn_periodicPts (step n (ZMod m))).injOn hx hy hxy

/-- Outside `PaperLib.Ducci.cycleSet`, applying `PaperLib.Ducci.step` decreases
`PaperLib.Ducci.len` by `1`. -/
theorem len_step_of_notMem_cycleSet {n m : ℕ} [NeZero m] {u : Fin n → ZMod m}
    (hu : u ∉ cycleSet n m) :
    len n m (step n (ZMod m) u) = len n m u - 1 := by
  have hpos : 0 < len n m u := Nat.pos_of_ne_zero fun h0 ↦ hu ((len_eq_zero_iff u).mp h0)
  have hiter : (step n (ZMod m))^[len n m u - 1] (step n (ZMod m) u) =
      (step n (ZMod m))^[len n m u] u := by
    rw [← Function.iterate_succ_apply]
    congr 1
    omega
  apply le_antisymm
  · rw [← iterate_mem_cycleSet_iff, hiter]
    exact iterate_len_mem_cycleSet u
  · refine Nat.sub_le_of_le_add ?_
    rw [← iterate_mem_cycleSet_iff, Function.iterate_add_apply, Function.iterate_one]
    exact iterate_len_mem_cycleSet (step n (ZMod m) u)

/-- Inside `PaperLib.Ducci.cycleSet`, applying `PaperLib.Ducci.step` preserves
`PaperLib.Ducci.len = 0`. -/
theorem len_step_of_mem_cycleSet {n m : ℕ} [NeZero m] {u : Fin n → ZMod m}
    (hu : u ∈ cycleSet n m) :
    len n m (step n (ZMod m) u) = 0 :=
  (len_eq_zero_iff _).mpr (step_mem_cycleSet hu)

/-- Applying `PaperLib.Ducci.step` preserves `PaperLib.Ducci.per`. -/
theorem per_step {n m : ℕ} [NeZero m] (u : Fin n → ZMod m) :
    per n m (step n (ZMod m) u) = per n m u := by
  rw [per_eq_minimalPeriod, per_eq_minimalPeriod]
  by_cases hu : u ∈ cycleSet n m
  · have h0 : len n m u = 0 := (len_eq_zero_iff u).mpr hu
    have h1 : len n m (step n (ZMod m) u) = 0 := len_step_of_mem_cycleSet hu
    rw [h0, h1, Function.iterate_zero_apply, Function.iterate_zero_apply]
    exact Function.minimalPeriod_apply ((mem_cycleSet_iff_periodicPts u).mp hu)
  · have hpos : 0 < len n m u := Nat.pos_of_ne_zero fun h0 ↦ hu ((len_eq_zero_iff u).mp h0)
    have hiter : (step n (ZMod m))^[len n m u - 1] (step n (ZMod m) u) =
        (step n (ZMod m))^[len n m u] u := by
      rw [← Function.iterate_succ_apply]
      congr 1
      omega
    rw [len_step_of_notMem_cycleSet hu, hiter]

private theorem iterate_maxLen_add_maxPer_eq (n m : ℕ) [NeZero n] [NeZero m]
    (u : Fin n → ZMod m) :
    (step n (ZMod m))^[maxLen n m + maxPer n m] u =
      (step n (ZMod m))^[maxLen n m] u := by
  rw [iterate_step_eq_sum_shift_basicTuple (maxLen n m + maxPer n m) u,
    iterate_step_eq_sum_shift_basicTuple (maxLen n m) u]
  rw [maxLen_def, maxPer_def, iterate_len_add_per (basicTuple n (ZMod m))]

/-- Breuer's universality bound on tail length: for `n ≠ 0` and `m ≠ 0`, every tuple `u` has
`len n m u ≤ maxLen n m`. -/
theorem len_le_maxLen {n m : ℕ} [NeZero n] [NeZero m] (u : Fin n → ZMod m) :
    len n m u ≤ maxLen n m :=
  len_le (per_pos (basicTuple n (ZMod m))) (iterate_maxLen_add_maxPer_eq n m u)

/-- Breuer's universality bound on period: for `n ≠ 0` and `m ≠ 0`, every tuple `u` has
`per n m u ∣ maxPer n m`. -/
theorem per_dvd_maxPer {n m : ℕ} [NeZero n] [NeZero m] (u : Fin n → ZMod m) :
    per n m u ∣ maxPer n m :=
  per_dvd_of_iterate_eq (len_le_maxLen u) (iterate_maxLen_add_maxPer_eq n m u)

private theorem iterate_cast_basicTuple_eq (n : ℕ) {m m' : ℕ} [NeZero m] (h : m' ∣ m) :
    (step n (ZMod m'))^[maxLen n m + maxPer n m] (basicTuple n (ZMod m')) =
      (step n (ZMod m'))^[maxLen n m] (basicTuple n (ZMod m')) := by
  let φ : ZMod m →+* ZMod m' := ZMod.castHom h (ZMod m')
  have hbase :
      (step n (ZMod m))^[maxLen n m + maxPer n m] (basicTuple n (ZMod m)) =
        (step n (ZMod m))^[maxLen n m] (basicTuple n (ZMod m)) :=
    iterate_len_add_per (basicTuple n (ZMod m))
  have hmap := congrArg (fun x ↦ φ ∘ x) hbase
  rw [← iterate_map_step φ (maxLen n m + maxPer n m),
    ← iterate_map_step φ (maxLen n m), map_basicTuple n φ] at hmap
  exact hmap

/-- Dular's divisibility monotonicity for tail length: if `m' ∣ m` with `m ≠ 0`, then
`maxLen n m' ≤ maxLen n m`. -/
theorem maxLen_le_of_dvd (n : ℕ) {m m' : ℕ} [NeZero m] (h : m' ∣ m) :
    maxLen n m' ≤ maxLen n m :=
  len_le (per_pos (basicTuple n (ZMod m))) (iterate_cast_basicTuple_eq n h)

/-- Dular's divisibility monotonicity for period: if `m' ∣ m` with `m, m' ≠ 0`, then
`maxPer n m' ∣ maxPer n m`. -/
theorem maxPer_dvd_of_dvd (n : ℕ) {m m' : ℕ} [NeZero m] [NeZero m'] (h : m' ∣ m) :
    maxPer n m' ∣ maxPer n m :=
  per_dvd_of_iterate_eq (maxLen_le_of_dvd n h) (iterate_cast_basicTuple_eq n h)

/-! ### Concrete Witnesses on `Fin 3 → ZMod 4` -/

/-- The basic tuple `(0, 0, 1) ∈ (ZMod 4)^3` has tail length `maxLen 3 4 = 2`. -/
theorem maxLen_three_four : maxLen 3 4 = 2 := by
  apply le_antisymm
  · refine len_le (β := 6) (by decide) ?_
    decide
  · by_contra! hlt
    have hle : len 3 4 (basicTuple 3 (ZMod 4)) ≤ 1 := Nat.lt_succ_iff.mp hlt
    have hmem := (iterate_mem_cycleSet_iff (basicTuple 3 (ZMod 4)) 1).mpr hle
    rw [mem_cycleSet_iff_periodicPts] at hmem
    obtain ⟨β, hβ, hrep⟩ := hmem
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply] at hrep
    have hsum := congrArg (fun x : Fin 3 → ZMod 4 ↦ ∑ i : Fin 3, x i) hrep
    rw [sum_iterate_step, sum_iterate_step] at hsum
    have h1 : ∑ i : Fin 3, basicTuple 3 (ZMod 4) i = 1 := by decide
    rw [h1, mul_one, mul_one, pow_one] at hsum
    have hpow : (2 : ZMod 4) ^ (β + 1) = 0 := by
      have hdvd : 4 ∣ 2 ^ (β + 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hβ.ne'
        refine ⟨2 ^ k, ?_⟩
        rw [Nat.succ_eq_add_one]
        ring
      rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact hdvd
    rw [hpow] at hsum
    exact absurd hsum (by decide)

/-- The basic tuple `(0, 0, 1) ∈ (ZMod 4)^3` has period `maxPer 3 4 = 6`. -/
theorem maxPer_three_four : maxPer 3 4 = 6 := by
  have hdvd : maxPer 3 4 ∣ 6 := by
    refine per_dvd_of_iterate_eq (α := 2) (by rw [← maxLen_def, maxLen_three_four]) ?_
    decide
  have hpos : 0 < maxPer 3 4 := per_pos (basicTuple 3 (ZMod 4))
  have hle : maxPer 3 4 ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : maxPer 3 4
  · have h1 := (per_dvd_iff (basicTuple 3 (ZMod 4)) 1).mp (by rw [← maxPer_def, h])
    rw [← maxLen_def, maxLen_three_four] at h1
    exact absurd h1 (by decide)
  · have h2 := (per_dvd_iff (basicTuple 3 (ZMod 4)) 2).mp (by rw [← maxPer_def, h])
    rw [← maxLen_def, maxLen_three_four] at h2
    exact absurd h2 (by decide)
  · have h3 := (per_dvd_iff (basicTuple 3 (ZMod 4)) 3).mp (by rw [← maxPer_def, h])
    rw [← maxLen_def, maxLen_three_four] at h3
    exact absurd h3 (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · rfl

/-- The tuple `(3, 0, 3) ∈ (ZMod 4)^3` has tail length `len 3 4 ![3, 0, 3] = 1`. -/
private theorem len_three_four_witness : len 3 4 ![3, 0, 3] = 1 := by
  apply le_antisymm
  · refine len_le (β := 6) (by decide) ?_
    decide
  · refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hmem := (len_eq_zero_iff ![3, 0, 3]).mp h0
    rw [mem_cycleSet_iff_periodicPts] at hmem
    obtain ⟨β, hβ, hrep⟩ := hmem
    rw [Function.IsPeriodicPt, Function.IsFixedPt] at hrep
    have hsum := congrArg (fun x : Fin 3 → ZMod 4 ↦ ∑ i : Fin 3, x i) hrep
    rw [sum_iterate_step] at hsum
    have hs : ∑ i : Fin 3, (![3, 0, 3] : Fin 3 → ZMod 4) i = 2 := by decide
    rw [hs] at hsum
    have hpow : (2 : ZMod 4) ^ β * 2 = 0 := by
      have hdvd : 4 ∣ 2 ^ (β + 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hβ.ne'
        refine ⟨2 ^ k, ?_⟩
        rw [Nat.succ_eq_add_one]
        ring
      rw [← pow_succ, ← Nat.cast_ofNat (n := 2), ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact hdvd
    rw [hpow] at hsum
    exact absurd hsum (by decide)

/-- The tuple `(3, 0, 3) ∈ (ZMod 4)^3` has period `per 3 4 ![3, 0, 3] = 6`. -/
private theorem per_three_four_witness : per 3 4 ![3, 0, 3] = 6 := by
  have hdvd : per 3 4 ![3, 0, 3] ∣ 6 := by
    refine per_dvd_of_iterate_eq (α := 1) (by rw [len_three_four_witness]) ?_
    decide
  have hpos : 0 < per 3 4 ![3, 0, 3] := per_pos ![3, 0, 3]
  have hle : per 3 4 ![3, 0, 3] ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : per 3 4 ![3, 0, 3]
  · have h1 := (per_dvd_iff ![3, 0, 3] 1).mp (by rw [h])
    rw [len_three_four_witness] at h1
    exact absurd h1 (by decide)
  · have h2 := (per_dvd_iff ![3, 0, 3] 2).mp (by rw [h])
    rw [len_three_four_witness] at h2
    exact absurd h2 (by decide)
  · have h3 := (per_dvd_iff ![3, 0, 3] 3).mp (by rw [h])
    rw [len_three_four_witness] at h3
    exact absurd h3 (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · rfl

end PaperLib.Ducci
