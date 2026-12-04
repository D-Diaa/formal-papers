/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.FaltingsMordell.CallSilverman
public import PaperLib.NumberTheory.Height.PolyEval

import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Polynomial Sequence Dynamics and Kawaguchi Sequence Canonical Heights

This file develops non-autonomous polynomial sequence dynamics (forward sequence iterates, coherent
iterates, shift and prefix-reversal operators, sequence orbits, and sequence preperiodicity) and
constructs Kawaguchi's canonical height function associated to sequences of univariate polynomials
of degree at least `2` over a number field `K`, across arbitrary characteristic-zero field
extensions `L / K` and `ℚ`-algebraic points.

## Main declarations

* `Polynomial.seqShift`, `Polynomial.revPrefix`, `Polynomial.seqIter`, `Polynomial.coherentIter`:
  sequence shift/reversal operators, forward iterates, and coherent (reversed-order) iterates.
* `Polynomial.seqOrbit`, `Polynomial.coherentOrbit`, `Polynomial.IsSeqPreperiodic`,
  `Polynomial.pairSeqOrbit`, `Polynomial.IsPairSeqPreperiodic`: sequence orbits and preperiodicity.
* `NumberField.seqDegProd`, `NumberField.seqHeightApprox`, `NumberField.seqCanonicalHeight`,
  `NumberField.pairSeqCanonicalHeight`: degree products and Kawaguchi sequence canonical heights.
* `NumberField.tendsto_seqHeightApprox`, `NumberField.abs_seqCanonicalHeight_sub_absLogHeight₁_le`,
  `NumberField.seqCanonicalHeight_seqShift_aeval`, `NumberField.seqCanonicalHeight_eq_zero_iff`,
  `NumberField.eq_seqCanonicalHeight_of_bdd`: convergence, naive-height comparison, shift laws,
  Northcott preperiodic vanishing, and uniqueness.
* `NumberField.pairSeqCanonicalHeight_seqShift_aeval_eq_add`,
  `NumberField.pairSeqCanonicalHeight_seqShift_aeval`,
  `NumberField.eq_pairSeqCanonicalHeight_of_bdd`,
  `NumberField.tendsto_seqHeightApprox_of_isAlgebraic`,
  `NumberField.pairSeqCanonicalHeight_seqShift_aeval_eq_add_of_isAlgebraic`,
  `NumberField.pairSeqCanonicalHeight_eq_zero_iff_of_isAlgebraic`: unequal/equal-degree planar
  shift equations, planar uniqueness, and `ℚ`-algebraic base-field theorems (including `ℚ̄`).
* `NumberField.seqCanonicalHeight_const_eq_dynamicalHeight`,
  `NumberField.rat_seqCanonicalHeight_sq_witness`,
  `NumberField.rat_seqHeightApprox_add_one_tendsto_atTop`: Call–Silverman bridge and `ℚ` witnesses.
-/

public section

open Filter Topology Polynomial

/-! ### Part 1: Sequence operators, iterates, and orbits -/

namespace Polynomial

section SequenceOperators

variable {α : Type*}

/-- Unilateral left shift sending a sequence `Φ : ℕ → α` to `i ↦ Φ (i + 1)`. -/
def seqShift (Φ : ℕ → α) : ℕ → α := fun i ↦ Φ (i + 1)

/-- Unfolding formula for `Polynomial.seqShift`. -/
theorem seqShift_def (Φ : ℕ → α) : seqShift Φ = fun i ↦ Φ (i + 1) := by rfl

@[simp, grind =]
theorem seqShift_apply (Φ : ℕ → α) (i : ℕ) : seqShift Φ i = Φ (i + 1) := by rfl

@[simp]
theorem seqShift_iterate (k : ℕ) (Φ : ℕ → α) (i : ℕ) : seqShift^[k] Φ i = Φ (i + k) := by
  induction k generalizing Φ with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, seqShift_apply]; ring_nf

@[simp]
theorem seqShift_const (a : α) : seqShift (fun _ : ℕ ↦ a) = fun _ ↦ a := by rfl

/-- Reverse the initial prefix of length `n` of a sequence `Φ : ℕ → α`, leaving indices `≥ n`
unchanged. -/
def revPrefix (Φ : ℕ → α) (n : ℕ) : ℕ → α :=
  fun i ↦ if i < n then Φ (n - 1 - i) else Φ i

/-- Unfolding formula for `Polynomial.revPrefix`. -/
theorem revPrefix_def (Φ : ℕ → α) (n : ℕ) :
    revPrefix Φ n = fun i ↦ if i < n then Φ (n - 1 - i) else Φ i := by rfl

@[simp]
theorem revPrefix_apply_of_lt {Φ : ℕ → α} {n i : ℕ} (hi : i < n) :
    revPrefix Φ n i = Φ (n - 1 - i) := by
  rw [revPrefix_def]; exact ite_eq_left hi

@[simp]
theorem revPrefix_apply_of_le {Φ : ℕ → α} {n i : ℕ} (hi : n ≤ i) :
    revPrefix Φ n i = Φ i := by
  rw [revPrefix_def]; exact ite_eq_right (Nat.not_lt.mpr hi)

/-- Reversing an initial prefix preserves membership in any target set `s`. -/
theorem revPrefix_mem_of_forall_mem {Φ : ℕ → α} {s : Set α} (hΦ : ∀ i, Φ i ∈ s) (n i : ℕ) :
    revPrefix Φ n i ∈ s := by
  by_cases hi : i < n
  · rw [revPrefix_apply_of_lt hi]; exact hΦ _
  · rw [revPrefix_apply_of_le (Nat.not_lt.mp hi)]; exact hΦ _

end SequenceOperators

section SemiringIterates

variable {R : Type*} [Semiring R]

/-- Forward polynomial sequence iterate `Φ(n - 1) ∘ ⋯ ∘ Φ(0)` with `seqIter Φ 0 = X`. -/
noncomputable def seqIter (Φ : ℕ → R[X]) : ℕ → R[X]
  | 0 => X
  | n + 1 => (Φ n).comp (seqIter Φ n)

@[simp, grind =]
theorem seqIter_zero (Φ : ℕ → R[X]) : seqIter Φ 0 = X := by rfl

@[simp, grind =]
theorem seqIter_succ (Φ : ℕ → R[X]) (n : ℕ) :
    seqIter Φ (n + 1) = (Φ n).comp (seqIter Φ n) := by rfl

theorem seqIter_one (Φ : ℕ → R[X]) : seqIter Φ 1 = Φ 0 := by simp

/-- For a constant sequence `fun _ ↦ f`, `seqIter` reduces to iterated polynomial composition
`f.comp^[n] X`. -/
theorem seqIter_const (f : R[X]) (n : ℕ) : seqIter (fun _ ↦ f) n = f.comp^[n] X := by
  induction n with
  | zero => simp
  | succ n ih => rw [seqIter_succ, ih, Function.iterate_succ_apply']

/-- Coherent (reversed-order) polynomial sequence iterate `Φ(0) ∘ ⋯ ∘ Φ(n - 1)` with
`coherentIter Φ 0 = X`. -/
noncomputable def coherentIter (Φ : ℕ → R[X]) : ℕ → R[X]
  | 0 => X
  | n + 1 => (coherentIter Φ n).comp (Φ n)

@[simp, grind =]
theorem coherentIter_zero (Φ : ℕ → R[X]) : coherentIter Φ 0 = X := by rfl

@[simp, grind =]
theorem coherentIter_succ (Φ : ℕ → R[X]) (n : ℕ) :
    coherentIter Φ (n + 1) = (coherentIter Φ n).comp (Φ n) := by rfl

theorem coherentIter_one (Φ : ℕ → R[X]) : coherentIter Φ 1 = Φ 0 := by simp

/-- Degree product formula for `seqIter` over a nontrivial semiring without zero divisors. -/
theorem natDegree_seqIter [NoZeroDivisors R] [Nontrivial R] (Φ : ℕ → R[X]) (n : ℕ) :
    (seqIter Φ n).natDegree = ∏ i ∈ Finset.range n, (Φ i).natDegree := by
  induction n with
  | zero => simp
  | succ n ih => rw [seqIter_succ, natDegree_comp, ih, Finset.prod_range_succ, Nat.mul_comm]

/-- Degree product formula for `coherentIter` over a nontrivial semiring without zero divisors. -/
theorem natDegree_coherentIter [NoZeroDivisors R] [Nontrivial R] (Φ : ℕ → R[X]) (n : ℕ) :
    (coherentIter Φ n).natDegree = ∏ i ∈ Finset.range n, (Φ i).natDegree := by
  induction n with
  | zero => simp
  | succ n ih => rw [coherentIter_succ, natDegree_comp, ih, Finset.prod_range_succ]

end SemiringIterates

section CommSemiringIterates

variable {R : Type*} [CommSemiring R]

/-- Composition cocycle law for `seqIter`: `Φ^{(m + n)} = (S^n Φ)^{(m)} ∘ Φ^{(n)}`. -/
theorem seqIter_add (Φ : ℕ → R[X]) (m n : ℕ) :
    seqIter Φ (m + n) = (seqIter (seqShift^[n] Φ) m).comp (seqIter Φ n) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, seqIter_succ, seqIter_succ, seqShift_iterate, comp_assoc, ← ih]

/-- Shift-composition identity `Φ^{(n + 1)} = (S Φ)^{(n)} ∘ Φ(0)`. -/
theorem seqIter_shift_comp (Φ : ℕ → R[X]) (n : ℕ) :
    seqIter Φ (n + 1) = (seqIter (seqShift Φ) n).comp (Φ 0) := by
  simpa using seqIter_add Φ n 1

/-- Composition cocycle law for `coherentIter`: `Φ_c^{(m + n)} = Φ_c^{(m)} ∘ (S^m Φ)_c^{(n)}`. -/
theorem coherentIter_add (Φ : ℕ → R[X]) (m n : ℕ) :
    coherentIter Φ (m + n) = (coherentIter Φ m).comp (coherentIter (seqShift^[m] Φ) n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, coherentIter_succ, coherentIter_succ, seqShift_iterate, ih, comp_assoc,
      Nat.add_comm m n]

/-- Shift-composition identity for `coherentIter`: `Φ_c^{(n + 1)} = Φ(0) ∘ (S Φ)_c^{(n)}`. -/
theorem coherentIter_shift_comp (Φ : ℕ → R[X]) (n : ℕ) :
    coherentIter Φ (n + 1) = (Φ 0).comp (coherentIter (seqShift Φ) n) := by
  simpa [Nat.add_comm] using coherentIter_add Φ 1 n

/-- For a constant sequence `fun _ ↦ f`, `coherentIter` agrees with `f.comp^[n] X`. -/
theorem coherentIter_const (f : R[X]) (n : ℕ) :
    coherentIter (fun _ ↦ f) n = f.comp^[n] X := by
  induction n with
  | zero => simp
  | succ n ih => rw [coherentIter_shift_comp, seqShift_const, ih, Function.iterate_succ_apply']

/-- Reversing the first `n` terms of `Φ` converts `coherentIter` into `seqIter`. -/
theorem coherentIter_revPrefix_eq_seqIter (Φ : ℕ → R[X]) (n : ℕ) :
    coherentIter (revPrefix Φ n) n = seqIter Φ n := by
  induction n generalizing Φ with
  | zero => simp
  | succ n ih =>
    rw [coherentIter_shift_comp, revPrefix_apply_of_lt (Nat.zero_lt_succ n),
      show n + 1 - 1 - 0 = n by omega, seqIter_succ]
    congr 1
    have hcongr : ∀ k ≤ n, coherentIter (seqShift (revPrefix Φ (n + 1))) k =
        coherentIter (revPrefix Φ n) k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
        have hklt : k < n := Nat.lt_of_succ_le hk
        rw [coherentIter_succ, coherentIter_succ, ihk (Nat.le_of_succ_le hk), seqShift_apply,
          revPrefix_apply_of_lt (Nat.add_lt_add_right hklt 1), revPrefix_apply_of_lt hklt]
        congr 2
        omega
    rw [hcongr n le_rfl, ih]

/-- Reversing the first `n` terms of `Φ` converts `seqIter` into `coherentIter`. -/
theorem seqIter_revPrefix_eq_coherentIter (Φ : ℕ → R[X]) (n : ℕ) :
    seqIter (revPrefix Φ n) n = coherentIter Φ n := by
  have hinv : ∀ k ≤ n, coherentIter (revPrefix (revPrefix Φ n) n) k = coherentIter Φ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ihk =>
      have hlt : k < n := Nat.lt_of_succ_le hk
      rw [coherentIter_succ, coherentIter_succ, ihk (Nat.le_of_succ_le hk),
        revPrefix_apply_of_lt hlt, revPrefix_apply_of_lt (by omega)]
      congr 2
      omega
  rw [← coherentIter_revPrefix_eq_seqIter, hinv n le_rfl]

/-- For a pairwise-commuting polynomial sequence `Φ`, `coherentIter Φ n = seqIter Φ n`. -/
theorem coherentIter_eq_seqIter_of_comm {Φ : ℕ → R[X]}
    (hcomm : ∀ i j, (Φ i).comp (Φ j) = (Φ j).comp (Φ i)) (n : ℕ) :
    coherentIter Φ n = seqIter Φ n := by
  have hcommIter : ∀ k j, (seqIter Φ k).comp (Φ j) = (Φ j).comp (seqIter Φ k) := by
    intro k j
    induction k with
    | zero => simp
    | succ k ih =>
      rw [seqIter_succ, comp_assoc, ih, ← comp_assoc, hcomm k j, comp_assoc]
  induction n with
  | zero => simp
  | succ n ih => rw [coherentIter_succ, ih, hcommIter n n, seqIter_succ]

end CommSemiringIterates

section EvalAndOrbits

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- Evaluating the zero-th forward iterate at `x` returns `x`. -/
theorem seqIter_eval_zero (Φ : ℕ → R[X]) (x : R) : (seqIter Φ 0).eval x = x := by simp

/-- Evaluating the `(n + 1)`-th forward iterate applies `Φ n` to the `n`-th iterate. -/
theorem seqIter_eval_succ (Φ : ℕ → R[X]) (n : ℕ) (x : R) :
    (seqIter Φ (n + 1)).eval x = (Φ n).eval ((seqIter Φ n).eval x) := by simp [eval_comp]

/-- Evaluation cocycle law for `seqIter` over the base ring `R`. -/
theorem seqIter_eval_add (Φ : ℕ → R[X]) (m n : ℕ) (x : R) :
    (seqIter Φ (m + n)).eval x = (seqIter (seqShift^[n] Φ) m).eval ((seqIter Φ n).eval x) := by
  rw [seqIter_add, eval_comp]

@[simp]
theorem seqIter_const_eval (f : R[X]) (n : ℕ) (x : R) :
    (seqIter (fun _ ↦ f) n).eval x = f.eval^[n] x := by
  induction n with
  | zero => simp
  | succ n ih => rw [seqIter_eval_succ, ih, Function.iterate_succ_apply']

/-- Algebra evaluation of the zero-th forward iterate at `x` returns `x`. -/
theorem seqIter_aeval_zero (Φ : ℕ → R[X]) (x : S) : aeval x (seqIter Φ 0) = x := by simp

/-- Algebra evaluation of the `(n + 1)`-th forward iterate applies `Φ n` to the `n`-th iterate. -/
theorem seqIter_aeval_succ (Φ : ℕ → R[X]) (n : ℕ) (x : S) :
    aeval x (seqIter Φ (n + 1)) = aeval (aeval x (seqIter Φ n)) (Φ n) := by simp [aeval_comp]

/-- Algebra evaluation cocycle law for `seqIter`. -/
theorem seqIter_aeval_add (Φ : ℕ → R[X]) (m n : ℕ) (x : S) :
    aeval x (seqIter Φ (m + n)) = aeval (aeval x (seqIter Φ n)) (seqIter (seqShift^[n] Φ) m) := by
  rw [seqIter_add, aeval_comp]

@[simp]
theorem seqIter_const_aeval (f : R[X]) (n : ℕ) (x : S) :
    aeval x (seqIter (fun _ ↦ f) n) = (fun y : S ↦ aeval y f)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih => rw [seqIter_aeval_succ, ih, Function.iterate_succ_apply']

/-- Evaluating the zero-th coherent iterate at `x` returns `x`. -/
theorem coherentIter_eval_zero (Φ : ℕ → R[X]) (x : R) : (coherentIter Φ 0).eval x = x := by simp

/-- Evaluating the `(n + 1)`-th coherent iterate evaluates `coherentIter Φ n` at `(Φ n).eval x`. -/
theorem coherentIter_eval_succ (Φ : ℕ → R[X]) (n : ℕ) (x : R) :
    (coherentIter Φ (n + 1)).eval x = (coherentIter Φ n).eval ((Φ n).eval x) := by simp [eval_comp]

/-- Algebra evaluation of the zero-th coherent iterate at `x` returns `x`. -/
theorem coherentIter_aeval_zero (Φ : ℕ → R[X]) (x : S) : aeval x (coherentIter Φ 0) = x := by simp

/-- Algebra evaluation of the `(n + 1)`-th coherent iterate. -/
theorem coherentIter_aeval_succ (Φ : ℕ → R[X]) (n : ℕ) (x : S) :
    aeval x (coherentIter Φ (n + 1)) = aeval (aeval x (Φ n)) (coherentIter Φ n) := by
  simp [aeval_comp]

/-- Forward orbit `{aeval x (seqIter Φ n) | n : ℕ}` of `x : S` under a polynomial sequence `Φ`. -/
noncomputable def seqOrbit (Φ : ℕ → R[X]) (x : S) : Set S :=
  Set.range fun n ↦ aeval x (seqIter Φ n)

/-- Unfolding formula for `Polynomial.seqOrbit`. -/
theorem seqOrbit_def (Φ : ℕ → R[X]) (x : S) :
    seqOrbit Φ x = Set.range fun n ↦ aeval x (seqIter Φ n) := by rfl

@[simp, grind =]
theorem mem_seqOrbit_iff {Φ : ℕ → R[X]} {x y : S} :
    y ∈ seqOrbit Φ x ↔ ∃ n : ℕ, aeval x (seqIter Φ n) = y := Iff.rfl

/-- Every point `x` lies in its own forward sequence orbit `seqOrbit Φ x`. -/
theorem mem_seqOrbit_self (Φ : ℕ → R[X]) (x : S) : x ∈ seqOrbit Φ x := ⟨0, seqIter_aeval_zero Φ x⟩

/-- Every iterate `aeval x (seqIter Φ n)` belongs to `seqOrbit Φ x`. -/
theorem aeval_seqIter_mem_seqOrbit (Φ : ℕ → R[X]) (n : ℕ) (x : S) :
    aeval x (seqIter Φ n) ∈ seqOrbit Φ x := ⟨n, rfl⟩

/-- Specialization of `seqOrbit` to points in the base ring `R`. -/
theorem seqOrbit_eq_range_eval (Φ : ℕ → R[X]) (x : R) :
    seqOrbit Φ x = Set.range fun n ↦ (seqIter Φ n).eval x := by ext y; simp [seqOrbit_def]

/-- One-step shift decomposition of `seqOrbit`. -/
theorem seqOrbit_eq_insert_seqShift (Φ : ℕ → R[X]) (x : S) :
    seqOrbit Φ x = insert x (seqOrbit (seqShift Φ) (aeval x (Φ 0))) := by
  ext y; simp only [mem_seqOrbit_iff, Set.mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_ | n, rfl⟩
    · exact Or.inl (seqIter_aeval_zero Φ x)
    · exact Or.inr ⟨n, by rw [seqIter_shift_comp, aeval_comp]⟩
  · rintro (rfl | ⟨n, rfl⟩)
    · exact ⟨0, seqIter_aeval_zero Φ y⟩
    · exact ⟨n + 1, by rw [seqIter_shift_comp, aeval_comp]⟩

/-- Coherent orbit `{aeval x (coherentIter Φ n) | n : ℕ}` of `x : S` under `Φ : ℕ → R[X]`. -/
noncomputable def coherentOrbit (Φ : ℕ → R[X]) (x : S) : Set S :=
  Set.range fun n ↦ aeval x (coherentIter Φ n)

/-- Unfolding formula for `Polynomial.coherentOrbit`. -/
theorem coherentOrbit_def (Φ : ℕ → R[X]) (x : S) :
    coherentOrbit Φ x = Set.range fun n ↦ aeval x (coherentIter Φ n) := by rfl

@[simp, grind =]
theorem mem_coherentOrbit_iff {Φ : ℕ → R[X]} {x y : S} :
    y ∈ coherentOrbit Φ x ↔ ∃ n : ℕ, aeval x (coherentIter Φ n) = y := Iff.rfl

/-- Every point `x` lies in its own coherent orbit `coherentOrbit Φ x`. -/
theorem mem_coherentOrbit_self (Φ : ℕ → R[X]) (x : S) : x ∈ coherentOrbit Φ x :=
  ⟨0, coherentIter_aeval_zero Φ x⟩

/-- Specialization of `coherentOrbit` to points in the base ring `R`. -/
theorem coherentOrbit_eq_range_eval (Φ : ℕ → R[X]) (x : R) :
    coherentOrbit Φ x = Set.range fun n ↦ (coherentIter Φ n).eval x := by
  ext y; simp [coherentOrbit_def]

/-- For a pairwise-commuting polynomial sequence, the coherent orbit equals the forward orbit. -/
theorem coherentOrbit_eq_seqOrbit_of_comm {Φ : ℕ → R[X]}
    (hcomm : ∀ i j, (Φ i).comp (Φ j) = (Φ j).comp (Φ i)) (x : S) :
    coherentOrbit Φ x = seqOrbit Φ x := by ext y; simp [coherentIter_eq_seqIter_of_comm hcomm]

/-- A point `x : S` is `Φ`-preperiodic if its forward `Φ`-orbit `seqOrbit Φ x` is finite. -/
def IsSeqPreperiodic (Φ : ℕ → R[X]) (x : S) : Prop := (seqOrbit Φ x).Finite

/-- Characterization of `Polynomial.IsSeqPreperiodic`. -/
@[grind =]
theorem isSeqPreperiodic_iff (Φ : ℕ → R[X]) (x : S) :
    IsSeqPreperiodic Φ x ↔ (seqOrbit Φ x).Finite := Iff.rfl

/-- Sequence preperiodicity is invariant under one step of the shift map. -/
theorem isSeqPreperiodic_seqShift_iff (Φ : ℕ → R[X]) (x : S) :
    IsSeqPreperiodic (seqShift Φ) (aeval x (Φ 0)) ↔ IsSeqPreperiodic Φ x := by
  rw [isSeqPreperiodic_iff, isSeqPreperiodic_iff, seqOrbit_eq_insert_seqShift Φ x,
    Set.finite_insert]

/-- Sequence preperiodicity is invariant under `n` steps of the shift map. -/
theorem isSeqPreperiodic_iterate_seqShift_iff (Φ : ℕ → R[X]) (n : ℕ) (x : S) :
    IsSeqPreperiodic (seqShift^[n] Φ) (aeval x (seqIter Φ n)) ↔ IsSeqPreperiodic Φ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih, Function.iterate_succ_apply', seqIter_aeval_succ,
      show Φ n = seqShift^[n] Φ 0 by simp, isSeqPreperiodic_seqShift_iff]

/-- For a constant sequence `fun _ ↦ f`, `IsSeqPreperiodic` coincides with classical
preperiodicity `∃ r s, r < s ∧ f^[r](x) = f^[s](x)`. -/
theorem isSeqPreperiodic_const_iff (f : R[X]) (x : S) :
    IsSeqPreperiodic (fun _ ↦ f) x ↔
      ∃ r s : ℕ, r < s ∧ (fun y : S ↦ aeval y f)^[r] x = (fun y : S ↦ aeval y f)^[s] x := by
  let g : S → S := fun y ↦ aeval y f
  have hrange : seqOrbit (fun _ ↦ f) x = Set.range fun n ↦ g^[n] x := by
    ext y; simp [seqOrbit_def, g]
  rw [isSeqPreperiodic_iff, hrange]
  constructor
  · intro hfin
    have : Finite (Set.range fun n ↦ g^[n] x) := hfin.to_subtype
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (Set.rangeFactorization fun n ↦ g^[n] x)
    rcases hab.lt_or_gt with hlt | hgt
    · exact ⟨a, b, hlt, congrArg Subtype.val heq⟩
    · exact ⟨b, a, hgt, (congrArg Subtype.val heq).symm⟩
  · rintro ⟨r, s, hrs, heq⟩
    have hper : ∀ m : ℕ, ∃ k < s, g^[m] x = g^[k] x := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        by_cases hm : m < s
        · exact ⟨m, hm, rfl⟩
        · obtain ⟨k, hks, hk⟩ := ih (m - s + r) (by omega)
          refine ⟨k, hks, ?_⟩
          rw [show m = (m - s) + s by omega, Function.iterate_add_apply, ← heq,
            ← Function.iterate_add_apply, hk]
    refine ((Set.finite_lt_nat s).image fun k ↦ g^[k] x).subset ?_
    rintro y ⟨m, rfl⟩; obtain ⟨k, hks, hk⟩ := hper m; exact ⟨k, hks, hk.symm⟩

/-- Specialization of `isSeqPreperiodic_const_iff` to `Polynomial.eval` over `R`. -/
theorem isSeqPreperiodic_const_eval_iff (f : R[X]) (x : R) :
    IsSeqPreperiodic (fun _ ↦ f) x ↔ ∃ r s : ℕ, r < s ∧ f.eval^[r] x = f.eval^[s] x := by
  simpa using isSeqPreperiodic_const_iff (S := R) f x

/-- Product forward orbit `{(aeval x (seqIter F n), aeval y (seqIter G n)) | n : ℕ}` of `(x, y)`. -/
noncomputable def pairSeqOrbit (F G : ℕ → R[X]) (x y : S) : Set (S × S) :=
  Set.range fun n ↦ (aeval x (seqIter F n), aeval y (seqIter G n))

/-- Unfolding formula for `Polynomial.pairSeqOrbit`. -/
theorem pairSeqOrbit_def (F G : ℕ → R[X]) (x y : S) :
    pairSeqOrbit F G x y = Set.range fun n ↦ (aeval x (seqIter F n), aeval y (seqIter G n)) := by
  rfl

@[simp, grind =]
theorem mem_pairSeqOrbit_iff {F G : ℕ → R[X]} {x y : S} {p : S × S} :
    p ∈ pairSeqOrbit F G x y ↔ ∃ n : ℕ, (aeval x (seqIter F n), aeval y (seqIter G n)) = p :=
  Iff.rfl

/-- A pair `(x, y) : S × S` is `(F, G)`-preperiodic if `pairSeqOrbit F G x y` is finite. -/
def IsPairSeqPreperiodic (F G : ℕ → R[X]) (x y : S) : Prop := (pairSeqOrbit F G x y).Finite

/-- Product preperiodicity is equivalent to coordinatewise sequence preperiodicity. -/
@[grind =]
theorem isPairSeqPreperiodic_iff (F G : ℕ → R[X]) (x y : S) :
    IsPairSeqPreperiodic F G x y ↔ IsSeqPreperiodic F x ∧ IsSeqPreperiodic G y := by
  rw [IsPairSeqPreperiodic, isSeqPreperiodic_iff, isSeqPreperiodic_iff]
  refine ⟨fun hfin ↦ ⟨(hfin.image Prod.fst).subset ?_, (hfin.image Prod.snd).subset ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact ⟨(aeval x (seqIter F n), aeval y (seqIter G n)), ⟨n, rfl⟩, rfl⟩
  · rintro _ ⟨n, rfl⟩; exact ⟨(aeval x (seqIter F n), aeval y (seqIter G n)), ⟨n, rfl⟩, rfl⟩
  · rintro ⟨hF, hG⟩
    refine (hF.prod hG).subset ?_; rintro _ ⟨n, rfl⟩; exact ⟨⟨n, rfl⟩, ⟨n, rfl⟩⟩

end EvalAndOrbits

end Polynomial

/-! ### Part 2: Kawaguchi sequence canonical heights -/

namespace NumberField

section DegreeProduct

variable {R : Type*} [Semiring R]

/-- Cumulative degree product `∏_{i < n} deg(Φ i)` associated to a polynomial sequence `Φ`. -/
def seqDegProd (Φ : ℕ → R[X]) (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, (Φ i).natDegree

/-- Unfolding formula for `NumberField.seqDegProd`. -/
theorem seqDegProd_def (Φ : ℕ → R[X]) (n : ℕ) :
    seqDegProd Φ n = ∏ i ∈ Finset.range n, (Φ i).natDegree := by rfl

@[simp, grind =]
theorem seqDegProd_zero (Φ : ℕ → R[X]) : seqDegProd Φ 0 = 1 := by simp [seqDegProd_def]

@[simp, grind =]
theorem seqDegProd_succ (Φ : ℕ → R[X]) (n : ℕ) :
    seqDegProd Φ (n + 1) = seqDegProd Φ n * (Φ n).natDegree := by
  rw [seqDegProd_def, Finset.prod_range_succ, seqDegProd_def]

theorem seqDegProd_one (Φ : ℕ → R[X]) : seqDegProd Φ 1 = (Φ 0).natDegree := by simp

/-- Multiplicativity of `seqDegProd` under addition of iterate lengths. -/
theorem seqDegProd_add (Φ : ℕ → R[X]) (m n : ℕ) :
    seqDegProd Φ (m + n) = seqDegProd Φ n * seqDegProd (Polynomial.seqShift^[n] Φ) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, seqDegProd_succ, ih, seqDegProd_succ, Polynomial.seqShift_iterate,
      Nat.mul_assoc]

/-- Shift relation `seqDegProd Φ (n + 1) = (Φ 0).natDegree * seqDegProd (seqShift Φ) n`. -/
theorem seqDegProd_succ_eq_mul_shift (Φ : ℕ → R[X]) (n : ℕ) :
    seqDegProd Φ (n + 1) = (Φ 0).natDegree * seqDegProd (Polynomial.seqShift Φ) n := by
  simpa using seqDegProd_add Φ n 1

@[simp]
theorem seqDegProd_const (f : R[X]) (n : ℕ) : seqDegProd (fun _ ↦ f) n = f.natDegree ^ n := by
  simp [seqDegProd_def]

/-- The degree of `Polynomial.seqIter Φ n` equals `seqDegProd Φ n`. -/
theorem natDegree_seqIter_eq_seqDegProd [NoZeroDivisors R] [Nontrivial R]
    (Φ : ℕ → R[X]) (n : ℕ) : (Polynomial.seqIter Φ n).natDegree = seqDegProd Φ n :=
  Polynomial.natDegree_seqIter Φ n

/-- The degree of `Polynomial.coherentIter Φ n` equals `seqDegProd Φ n`. -/
theorem natDegree_coherentIter_eq_seqDegProd [NoZeroDivisors R] [Nontrivial R]
    (Φ : ℕ → R[X]) (n : ℕ) : (Polynomial.coherentIter Φ n).natDegree = seqDegProd Φ n :=
  Polynomial.natDegree_coherentIter Φ n

/-- Exponential lower bound `2 ^ n ≤ seqDegProd Φ n` when every term has degree at least `2`. -/
theorem two_pow_le_seqDegProd {Φ : ℕ → R[X]} (hdeg : ∀ i, 2 ≤ (Φ i).natDegree) (n : ℕ) :
    2 ^ n ≤ seqDegProd Φ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, seqDegProd_succ]; exact Nat.mul_le_mul ih (hdeg n)

/-- Positivity of `seqDegProd Φ n` when every term has degree at least `1`. -/
theorem seqDegProd_pos {Φ : ℕ → R[X]} (hdeg : ∀ i, 1 ≤ (Φ i).natDegree) (n : ℕ) :
    0 < seqDegProd Φ n := Finset.prod_pos fun i _ ↦ hdeg i

/-- Nonvanishing of `seqDegProd Φ n` when every term has degree at least `1`. -/
theorem seqDegProd_ne_zero {Φ : ℕ → R[X]} (hdeg : ∀ i, 1 ≤ (Φ i).natDegree) (n : ℕ) :
    seqDegProd Φ n ≠ 0 := (seqDegProd_pos hdeg n).ne'

end DegreeProduct

section SequenceCanonicalHeight

section Definitions

variable {K L : Type*} [CommSemiring K] [Field L] [CharZero L] [Algebra K L]

/-- The `n`-th normalized Weil height approximant `h(Φ^{(n)}(x)) / ∏_{i < n} deg(Φ i)`. -/
noncomputable def seqHeightApprox (Φ : ℕ → K[X]) (n : ℕ) (x : L) : ℝ :=
  absLogHeight₁ (Polynomial.aeval x (Polynomial.seqIter Φ n)) / (seqDegProd Φ n : ℝ)

/-- Unfolding formula for `NumberField.seqHeightApprox`. -/
theorem seqHeightApprox_def (Φ : ℕ → K[X]) (n : ℕ) (x : L) :
    seqHeightApprox Φ n x =
      absLogHeight₁ (Polynomial.aeval x (Polynomial.seqIter Φ n)) / (seqDegProd Φ n : ℝ) := by rfl

@[simp]
theorem seqHeightApprox_zero (Φ : ℕ → K[X]) (x : L) : seqHeightApprox Φ 0 x = absLogHeight₁ x := by
  simp [seqHeightApprox_def]

/-- Every normalized height approximant `seqHeightApprox Φ n x` is nonnegative. -/
theorem seqHeightApprox_nonneg (Φ : ℕ → K[X]) (n : ℕ) (x : L) : 0 ≤ seqHeightApprox Φ n x :=
  div_nonneg (zero_le_absLogHeight₁ _) (Nat.cast_nonneg _)

/-- Kawaguchi's canonical height `lim_{n → ∞} h(Φ^{(n)}(x)) / ∏_{i < n} deg(Φ i)`. -/
noncomputable def seqCanonicalHeight (Φ : ℕ → K[X]) (x : L) : ℝ :=
  limUnder atTop fun n ↦ seqHeightApprox Φ n x

/-- Unfolding formula for `NumberField.seqCanonicalHeight`. -/
theorem seqCanonicalHeight_def (Φ : ℕ → K[X]) (x : L) :
    seqCanonicalHeight Φ x = limUnder atTop fun n ↦ seqHeightApprox Φ n x := by rfl

/-- Pair canonical height `(x, y) ↦ ĥ_F(x) + ĥ_G(y)` on `L × L`. -/
noncomputable def pairSeqCanonicalHeight (F G : ℕ → K[X]) (p : L × L) : ℝ :=
  seqCanonicalHeight F p.1 + seqCanonicalHeight G p.2

/-- Unfolding formula for `NumberField.pairSeqCanonicalHeight`. -/
theorem pairSeqCanonicalHeight_def (F G : ℕ → K[X]) (p : L × L) :
    pairSeqCanonicalHeight F G p = seqCanonicalHeight F p.1 + seqCanonicalHeight G p.2 := by rfl

end Definitions

section ConvergenceAndProperties

variable {K L : Type*} [Field K] [NumberField K] [Field L] [CharZero L] [Algebra K L]

private lemma isScalarTower_rat_K_L : IsScalarTower ℚ K L :=
  IsScalarTower.of_algebraMap_eq fun q ↦ (map_ratCast (algebraMap K L) q).symm

private lemma isAlgebraic_and_natDegree_minpoly_aeval_le {x : L} (hx : IsAlgebraic ℚ x)
    (p : K[X]) :
    IsAlgebraic ℚ (Polynomial.aeval x p) ∧
      (minpoly ℚ (Polynomial.aeval x p)).natDegree ≤
        Module.finrank ℚ (IntermediateField.adjoin K ({x} : Set L)) := by
  have : IsScalarTower ℚ K L := isScalarTower_rat_K_L
  have hxK : IsIntegral K x := hx.isIntegral.tower_top
  have : FiniteDimensional K (IntermediateField.adjoin K ({x} : Set L)) :=
    IntermediateField.adjoin.finiteDimensional hxK
  have : FiniteDimensional ℚ (IntermediateField.adjoin K ({x} : Set L)) :=
    Module.Finite.trans K (IntermediateField.adjoin K ({x} : Set L))
  let E := IntermediateField.adjoin K ({x} : Set L)
  let xE : E := ⟨x, IntermediateField.subset_adjoin K {x} rfl⟩
  let z : E := Polynomial.aeval xE p
  have hz_eq : (z : L) = Polynomial.aeval x p := (Polynomial.aeval_algHom_apply E.val xE p).symm
  have hzInt : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  have hmin : minpoly ℚ (Polynomial.aeval x p) = minpoly ℚ z := by
    rw [← hz_eq]
    exact minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ E L) E.val.injective z
  refine ⟨?_, ?_⟩
  · rw [← hz_eq]; exact (hzInt.map (IsScalarTower.toAlgHom ℚ E L)).isAlgebraic
  · rw [hmin]; exact minpoly.natDegree_le z

private lemma isAlgebraic_aeval_of_isAlgebraic {x : L} (hx : IsAlgebraic ℚ x) (p : K[X]) :
    IsAlgebraic ℚ (Polynomial.aeval x p) :=
  (isAlgebraic_and_natDegree_minpoly_aeval_le hx p).1

section UniformBound

variable {Φ : ℕ → K[X]} {C : ℝ}
variable (hdeg : ∀ i, 2 ≤ (Φ i).natDegree)
variable (hC : ∀ i (y : L), IsAlgebraic ℚ y →
  |absLogHeight₁ (Polynomial.aeval y (Φ i)) - (Φ i).natDegree * absLogHeight₁ y| ≤ C)

include hdeg hC in
/-- Telescoping step bound between consecutive normalized height approximants. -/
theorem abs_seqHeightApprox_succ_sub_le {x : L} (hx : IsAlgebraic ℚ x) (n : ℕ) :
    |seqHeightApprox Φ (n + 1) x - seqHeightApprox Φ n x| ≤ C / 2 ^ (n + 1) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0 isAlgebraic_zero)
  have hdeg1 : ∀ i, 1 ≤ (Φ i).natDegree := fun i ↦ le_trans (by decide) (hdeg i)
  have hDn : (0 : ℝ) < (seqDegProd Φ n : ℝ) := Nat.cast_pos.mpr (seqDegProd_pos hdeg1 n)
  have hd : (0 : ℝ) < ((Φ n).natDegree : ℝ) := Nat.cast_pos.mpr (hdeg1 n)
  have hDsucc : (0 : ℝ) < (seqDegProd Φ (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (seqDegProd_pos hdeg1 (n + 1))
  set y : L := Polynomial.aeval x (Polynomial.seqIter Φ n)
  have hy : IsAlgebraic ℚ y := isAlgebraic_aeval_of_isAlgebraic hx (Polynomial.seqIter Φ n)
  have hdiff : seqHeightApprox Φ (n + 1) x - seqHeightApprox Φ n x =
      (absLogHeight₁ (Polynomial.aeval y (Φ n)) - (Φ n).natDegree * absLogHeight₁ y) /
        (seqDegProd Φ (n + 1) : ℝ) := by
    rw [seqHeightApprox_def, seqHeightApprox_def, Polynomial.seqIter_aeval_succ, seqDegProd_succ,
      Nat.cast_mul]
    have hDn' : (seqDegProd Φ n : ℝ) ≠ 0 := hDn.ne'
    have hd' : ((Φ n).natDegree : ℝ) ≠ 0 := hd.ne'
    field_simp
    rfl
  rw [hdiff, abs_div, abs_of_pos hDsucc]
  have h2pow : (2 : ℝ) ^ (n + 1) ≤ (seqDegProd Φ (n + 1) : ℝ) := by
    exact_mod_cast two_pow_le_seqDegProd hdeg (n + 1)
  calc
    |absLogHeight₁ (Polynomial.aeval y (Φ n)) - (Φ n).natDegree * absLogHeight₁ y| /
        (seqDegProd Φ (n + 1) : ℝ)
      ≤ C / (seqDegProd Φ (n + 1) : ℝ) := div_le_div_of_nonneg_right (hC n y hy) hDsucc.le
    _ ≤ C / 2 ^ (n + 1) := div_le_div_of_nonneg_left hC0 (by positivity) h2pow

include hdeg hC in
private lemma dist_seqHeightApprox_succ_le {x : L} (hx : IsAlgebraic ℚ x) (n : ℕ) :
    dist (seqHeightApprox Φ n x) (seqHeightApprox Φ (n + 1) x) ≤ C / 2 / 2 ^ n := by
  rw [Real.dist_eq, abs_sub_comm]
  have h := abs_seqHeightApprox_succ_sub_le hdeg hC hx n
  rwa [pow_succ', ← div_div] at h

include hdeg hC in
/-- The normalized height approximants form a Cauchy sequence. -/
theorem cauchySeq_seqHeightApprox {x : L} (hx : IsAlgebraic ℚ x) :
    CauchySeq fun n ↦ seqHeightApprox Φ n x :=
  cauchySeq_of_le_geometric_two (dist_seqHeightApprox_succ_le hdeg hC hx)

include hdeg hC in
/-- The normalized height approximants converge to `seqCanonicalHeight Φ x`. -/
theorem tendsto_seqHeightApprox {x : L} (hx : IsAlgebraic ℚ x) :
    Tendsto (fun n ↦ seqHeightApprox Φ n x) atTop (𝓝 (seqCanonicalHeight Φ x)) := by
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_seqHeightApprox hdeg hC hx)
  rwa [seqCanonicalHeight_def, ha.limUnder_eq]

include hdeg hC in
/-- Quantitative tail error bound `|seqCanonicalHeight Φ x - seqHeightApprox Φ n x| ≤ C / 2 ^ n`. -/
theorem abs_seqCanonicalHeight_sub_seqHeightApprox_le {x : L} (hx : IsAlgebraic ℚ x) (n : ℕ) :
    |seqCanonicalHeight Φ x - seqHeightApprox Φ n x| ≤ C / 2 ^ n := by
  have h := dist_le_of_le_geometric_two_of_tendsto (dist_seqHeightApprox_succ_le hdeg hC hx)
    (tendsto_seqHeightApprox hdeg hC hx) n
  rwa [Real.dist_eq, abs_sub_comm] at h

include hdeg hC in
/-- Uniform comparison between the sequence canonical height and the naive Weil height:
`|seqCanonicalHeight Φ x - absLogHeight₁ x| ≤ C`. -/
theorem abs_seqCanonicalHeight_sub_absLogHeight₁_le {x : L} (hx : IsAlgebraic ℚ x) :
    |seqCanonicalHeight Φ x - absLogHeight₁ x| ≤ C := by
  simpa using abs_seqCanonicalHeight_sub_seqHeightApprox_le hdeg hC hx 0

include hdeg hC in
/-- One-step shift functional equation `ĥ_{S Φ}(Φ_0(x)) = deg(Φ_0) · ĥ_Φ(x)`. -/
theorem seqCanonicalHeight_seqShift_aeval {x : L} (hx : IsAlgebraic ℚ x) :
    seqCanonicalHeight (Polynomial.seqShift Φ) (Polynomial.aeval x (Φ 0)) =
      (Φ 0).natDegree * seqCanonicalHeight Φ x := by
  have hdegS : ∀ i, 2 ≤ (Polynomial.seqShift Φ i).natDegree := fun i ↦ hdeg (i + 1)
  have hCS : ∀ i (y : L), IsAlgebraic ℚ y →
      |absLogHeight₁ (Polynomial.aeval y (Polynomial.seqShift Φ i)) -
        (Polynomial.seqShift Φ i).natDegree * absLogHeight₁ y| ≤ C := fun i ↦ hC (i + 1)
  have hx0 : IsAlgebraic ℚ (Polynomial.aeval x (Φ 0)) := isAlgebraic_aeval_of_isAlgebraic hx (Φ 0)
  have hlim1 := tendsto_seqHeightApprox hdegS hCS hx0
  have hlim2 : Tendsto (fun n ↦ ((Φ 0).natDegree : ℝ) * seqHeightApprox Φ (n + 1) x) atTop
      (𝓝 (((Φ 0).natDegree : ℝ) * seqCanonicalHeight Φ x)) :=
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_seqHeightApprox hdeg hC hx)).const_mul _
  have heq : (fun n ↦ seqHeightApprox (Polynomial.seqShift Φ) n (Polynomial.aeval x (Φ 0))) =
      fun n ↦ ((Φ 0).natDegree : ℝ) * seqHeightApprox Φ (n + 1) x := by
    funext n
    rw [seqHeightApprox_def, seqHeightApprox_def, seqDegProd_succ_eq_mul_shift,
      Polynomial.seqIter_shift_comp, Polynomial.aeval_comp, Nat.cast_mul]
    have hd0 : ((Φ 0).natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdeg 0; omega)
    field_simp
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

include hdeg hC in
/-- Iterated shift functional equation `ĥ_{S^n Φ}(Φ^{(n)}(x)) = (∏_{i < n} deg(Φ_i)) · ĥ_Φ(x)`. -/
theorem seqCanonicalHeight_iterate_seqShift_aeval {x : L} (hx : IsAlgebraic ℚ x) (n : ℕ) :
    seqCanonicalHeight (Polynomial.seqShift^[n] Φ) (Polynomial.aeval x (Polynomial.seqIter Φ n)) =
      (seqDegProd Φ n : ℝ) * seqCanonicalHeight Φ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdeg_n : ∀ i, 2 ≤ ((Polynomial.seqShift^[n] Φ) i).natDegree := fun i ↦ by
      rw [Polynomial.seqShift_iterate]; exact hdeg (i + n)
    have hC_n : ∀ i (y : L), IsAlgebraic ℚ y →
        |absLogHeight₁ (Polynomial.aeval y ((Polynomial.seqShift^[n] Φ) i)) -
          ((Polynomial.seqShift^[n] Φ) i).natDegree * absLogHeight₁ y| ≤ C := fun i y hy ↦ by
      rw [Polynomial.seqShift_iterate]; exact hC (i + n) y hy
    have hxn : IsAlgebraic ℚ (Polynomial.aeval x (Polynomial.seqIter Φ n)) :=
      isAlgebraic_aeval_of_isAlgebraic hx (Polynomial.seqIter Φ n)
    rw [Function.iterate_succ_apply', Polynomial.seqIter_aeval_succ,
      show Φ n = (Polynomial.seqShift^[n] Φ) 0 by simp,
      seqCanonicalHeight_seqShift_aeval hdeg_n hC_n hxn, ih, seqDegProd_succ, Nat.cast_mul,
      Polynomial.seqShift_iterate, zero_add]
    ring

include hdeg hC in
/-- Nonnegativity of Kawaguchi's sequence canonical height. -/
theorem seqCanonicalHeight_nonneg {x : L} (hx : IsAlgebraic ℚ x) :
    0 ≤ seqCanonicalHeight Φ x :=
  ge_of_tendsto' (tendsto_seqHeightApprox hdeg hC hx) fun n ↦ seqHeightApprox_nonneg Φ n x

include hdeg hC in
/-- Uniform comparison between naive iterate heights and scaled canonical height:
`|h(Φ^{(n)}(x)) - seqDegProd Φ n * ĥ_Φ(x)| ≤ C`. -/
theorem abs_absLogHeight₁_aeval_seqIter_sub_le {x : L} (hx : IsAlgebraic ℚ x) (n : ℕ) :
    |absLogHeight₁ (Polynomial.aeval x (Polynomial.seqIter Φ n)) -
      (seqDegProd Φ n : ℝ) * seqCanonicalHeight Φ x| ≤ C := by
  have hdeg_n : ∀ i, 2 ≤ ((Polynomial.seqShift^[n] Φ) i).natDegree := fun i ↦ by
    rw [Polynomial.seqShift_iterate]; exact hdeg (i + n)
  have hC_n : ∀ i (y : L), IsAlgebraic ℚ y →
      |absLogHeight₁ (Polynomial.aeval y ((Polynomial.seqShift^[n] Φ) i)) -
        ((Polynomial.seqShift^[n] Φ) i).natDegree * absLogHeight₁ y| ≤ C := fun i y hy ↦ by
    rw [Polynomial.seqShift_iterate]; exact hC (i + n) y hy
  have hxn : IsAlgebraic ℚ (Polynomial.aeval x (Polynomial.seqIter Φ n)) :=
    isAlgebraic_aeval_of_isAlgebraic hx (Polynomial.seqIter Φ n)
  have h := abs_seqCanonicalHeight_sub_absLogHeight₁_le hdeg_n hC_n hxn
  rw [seqCanonicalHeight_iterate_seqShift_aeval hdeg hC hx n, abs_sub_comm] at h
  exact h

include hdeg hC in
/-- **Preperiodic vanishing theorem (Northcott characterization)**: for a `ℚ`-algebraic point `x`
in an arbitrary characteristic-zero extension `L / K`, `seqCanonicalHeight Φ x = 0` if and only if
`x` is `Φ`-preperiodic. -/
theorem seqCanonicalHeight_eq_zero_iff {x : L} (hx : IsAlgebraic ℚ x) :
    seqCanonicalHeight Φ x = 0 ↔ Polynomial.IsSeqPreperiodic Φ x := by
  constructor
  · intro hzero
    rw [Polynomial.isSeqPreperiodic_iff]
    let d : ℕ := Module.finrank ℚ (IntermediateField.adjoin K ({x} : Set L))
    refine (TauCeti.finite_setOf_absMulHeight₁_le (F := L) d (Real.exp C)).subset ?_
    rintro y ⟨n, rfl⟩
    obtain ⟨hyAlg, hyDeg⟩ := isAlgebraic_and_natDegree_minpoly_aeval_le hx (Polynomial.seqIter Φ n)
    refine ⟨hyAlg, hyDeg, ?_⟩
    have hlog : absLogHeight₁ (Polynomial.aeval x (Polynomial.seqIter Φ n)) ≤ C := by
      have h := abs_absLogHeight₁_aeval_seqIter_sub_le hdeg hC hx n
      rw [hzero, mul_zero, sub_zero, abs_of_nonneg (zero_le_absLogHeight₁ _)] at h
      exact h
    have hpos : 0 < absMulHeight₁ (Polynomial.aeval x (Polynomial.seqIter Φ n)) :=
      zero_lt_one.trans_le (one_le_absMulHeight₁ _)
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hlog
  · intro hpre
    rw [Polynomial.isSeqPreperiodic_iff] at hpre
    obtain ⟨M, hM⟩ := (hpre.image absLogHeight₁).bddAbove
    have hM0 : 0 ≤ M := (zero_le_absLogHeight₁ x).trans
      (hM ⟨x, Polynomial.mem_seqOrbit_self Φ x, rfl⟩)
    have hlim0 : Tendsto (fun n : ℕ ↦ M / (2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have hsq : Tendsto (fun n ↦ seqHeightApprox Φ n x) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ seqHeightApprox_nonneg Φ n x) (fun n ↦ ?_) hlim0
      rw [seqHeightApprox_def]
      have h2pow : (2 : ℝ) ^ n ≤ (seqDegProd Φ n : ℝ) := by
        exact_mod_cast two_pow_le_seqDegProd hdeg n
      have hDpos : (0 : ℝ) < (seqDegProd Φ n : ℝ) := lt_of_lt_of_le (by positivity) h2pow
      have hyn : absLogHeight₁ (Polynomial.aeval x (Polynomial.seqIter Φ n)) ≤ M :=
        hM ⟨Polynomial.aeval x (Polynomial.seqIter Φ n),
          Polynomial.aeval_seqIter_mem_seqOrbit Φ n x, rfl⟩
      exact (div_le_div_of_nonneg_right hyn hDpos.le).trans
        (div_le_div_of_nonneg_left hM0 (by positivity) h2pow)
    exact tendsto_nhds_unique (tendsto_seqHeightApprox hdeg hC hx) hsq

include hdeg hC in
/-- Positivity characterization: `0 < seqCanonicalHeight Φ x` if and only if `x` is not
`Φ`-preperiodic. -/
theorem seqCanonicalHeight_pos_iff {x : L} (hx : IsAlgebraic ℚ x) :
    0 < seqCanonicalHeight Φ x ↔ ¬ Polynomial.IsSeqPreperiodic Φ x := by
  rw [← seqCanonicalHeight_eq_zero_iff hdeg hC hx]
  exact ⟨fun h ↦ h.ne', fun h ↦ (seqCanonicalHeight_nonneg hdeg hC hx).lt_of_ne' h⟩

end UniformBound

end ConvergenceAndProperties

section UniquenessGeneral

variable {K L : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [Field L] [CharZero L] [Algebra K L]

private lemma isAlgebraic_aeval_of_isAlgebraic_base {x : L} (hx : IsAlgebraic ℚ x) (p : K[X]) :
    IsAlgebraic ℚ (Polynomial.aeval x p) := by
  have : IsScalarTower ℚ K L :=
    IsScalarTower.of_algebraMap_eq fun q ↦ (map_ratCast (algebraMap K L) q).symm
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ K L)
      (Algebra.IsAlgebraic.isAlgebraic a)).mul (hx.pow n)

/-- **Uniqueness of Kawaguchi's sequence canonical height**: any height family `H` satisfying the
shift functional equation along the shifts of `Φ` and staying at uniformly bounded distance from
`absLogHeight₁` agrees with `seqCanonicalHeight Φ`. -/
theorem eq_seqCanonicalHeight_of_bdd {Φ : ℕ → K[X]} (hdeg : ∀ i, 2 ≤ (Φ i).natDegree)
    {H : (ℕ → K[X]) → L → ℝ}
    (hbdd : ∃ M : ℝ, ∀ (k : ℕ) (y : L), IsAlgebraic ℚ y →
      |H (Polynomial.seqShift^[k] Φ) y - absLogHeight₁ y| ≤ M)
    (hshift : ∀ (k : ℕ) (y : L), IsAlgebraic ℚ y →
      H (Polynomial.seqShift^[k + 1] Φ) (Polynomial.aeval y (Φ k)) =
        (Φ k).natDegree * H (Polynomial.seqShift^[k] Φ) y)
    {x : L} (hx : IsAlgebraic ℚ x) :
    H Φ x = seqCanonicalHeight Φ x := by
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 isAlgebraic_zero)
  have hiter : ∀ n : ℕ,
      H (Polynomial.seqShift^[n] Φ) (Polynomial.aeval x (Polynomial.seqIter Φ n)) =
        (seqDegProd Φ n : ℝ) * H Φ x := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Polynomial.seqIter_aeval_succ,
        hshift n _ (isAlgebraic_aeval_of_isAlgebraic_base hx (Polynomial.seqIter Φ n)),
        ih, seqDegProd_succ, Nat.cast_mul]
      ring
  have hlim0 : Tendsto (fun n : ℕ ↦ M / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hdiff : Tendsto (fun n ↦ seqHeightApprox Φ n x - H Φ x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) hlim0
    have h2pow : (2 : ℝ) ^ n ≤ (seqDegProd Φ n : ℝ) := by
      exact_mod_cast two_pow_le_seqDegProd hdeg n
    have hDpos : (0 : ℝ) < (seqDegProd Φ n : ℝ) := lt_of_lt_of_le (by positivity) h2pow
    have hxn := isAlgebraic_aeval_of_isAlgebraic_base hx (Polynomial.seqIter Φ n)
    have hrew : seqHeightApprox Φ n x - H Φ x =
        (absLogHeight₁ (Polynomial.aeval x (Polynomial.seqIter Φ n)) -
          H (Polynomial.seqShift^[n] Φ) (Polynomial.aeval x (Polynomial.seqIter Φ n))) /
          (seqDegProd Φ n : ℝ) := by
      rw [seqHeightApprox_def, hiter n, sub_div, mul_div_cancel_left₀ _ hDpos.ne']
    rw [Real.norm_eq_abs, hrew, abs_div, abs_of_pos hDpos, abs_sub_comm]
    exact (div_le_div_of_nonneg_right (hM n _ hxn) hDpos.le).trans
      (div_le_div_of_nonneg_left hM0 (by positivity) h2pow)
  have hlim : Tendsto (fun n ↦ seqHeightApprox Φ n x) atTop (𝓝 (H Φ x)) := by
    simpa using hdiff.add_const (H Φ x)
  rw [seqCanonicalHeight_def, hlim.limUnder_eq]

private lemma eq_pairSeqCanonicalHeight_of_tendsto {F G : ℕ → K[X]}
    (hdegF : ∀ i, 2 ≤ (F i).natDegree) (hdegEq : ∀ i, (F i).natDegree = (G i).natDegree)
    {p : L × L} (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2)
    (htF : Tendsto (fun n ↦ seqHeightApprox F n p.1) atTop (𝓝 (seqCanonicalHeight F p.1)))
    (htG : Tendsto (fun n ↦ seqHeightApprox G n p.2) atTop (𝓝 (seqCanonicalHeight G p.2)))
    {H : (ℕ → K[X]) → (ℕ → K[X]) → L × L → ℝ}
    (hbdd : ∃ M : ℝ, ∀ (k : ℕ) (q : L × L), IsAlgebraic ℚ q.1 → IsAlgebraic ℚ q.2 →
      |H (Polynomial.seqShift^[k] F) (Polynomial.seqShift^[k] G) q -
        (absLogHeight₁ q.1 + absLogHeight₁ q.2)| ≤ M)
    (hshift : ∀ (k : ℕ) (q : L × L), IsAlgebraic ℚ q.1 → IsAlgebraic ℚ q.2 →
      H (Polynomial.seqShift^[k + 1] F) (Polynomial.seqShift^[k + 1] G)
          (Polynomial.aeval q.1 (F k), Polynomial.aeval q.2 (G k)) =
        (F k).natDegree * H (Polynomial.seqShift^[k] F) (Polynomial.seqShift^[k] G) q) :
    H F G p = pairSeqCanonicalHeight F G p := by
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := by
    simpa using (abs_nonneg _).trans (hM 0 (0, 0) isAlgebraic_zero isAlgebraic_zero)
  have hprod : ∀ n, seqDegProd F n = seqDegProd G n := fun n ↦
    Finset.prod_congr rfl fun i _ ↦ hdegEq i
  have hiter : ∀ n : ℕ,
      H (Polynomial.seqShift^[n] F) (Polynomial.seqShift^[n] G)
          (Polynomial.aeval p.1 (Polynomial.seqIter F n),
            Polynomial.aeval p.2 (Polynomial.seqIter G n)) =
        (seqDegProd F n : ℝ) * H F G p := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      let qn : L × L := (Polynomial.aeval p.1 (Polynomial.seqIter F n),
        Polynomial.aeval p.2 (Polynomial.seqIter G n))
      rw [Polynomial.seqIter_aeval_succ, Polynomial.seqIter_aeval_succ,
        hshift n qn (isAlgebraic_aeval_of_isAlgebraic_base hp1 _)
          (isAlgebraic_aeval_of_isAlgebraic_base hp2 _), ih, seqDegProd_succ, Nat.cast_mul]; ring
  have hlim0 : Tendsto (fun n : ℕ ↦ M / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hdiff : Tendsto
      (fun n ↦ (seqHeightApprox F n p.1 + seqHeightApprox G n p.2) - H F G p) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) hlim0
    have h2pow : (2 : ℝ) ^ n ≤ (seqDegProd F n : ℝ) := by
      exact_mod_cast two_pow_le_seqDegProd hdegF n
    have hDpos : (0 : ℝ) < (seqDegProd F n : ℝ) := lt_of_lt_of_le (by positivity) h2pow
    let qn : L × L := (Polynomial.aeval p.1 (Polynomial.seqIter F n),
      Polynomial.aeval p.2 (Polynomial.seqIter G n))
    have hrew : (seqHeightApprox F n p.1 + seqHeightApprox G n p.2) - H F G p =
        ((absLogHeight₁ qn.1 + absLogHeight₁ qn.2) -
          H (Polynomial.seqShift^[n] F) (Polynomial.seqShift^[n] G) qn) /
          (seqDegProd F n : ℝ) := by
      rw [seqHeightApprox_def, seqHeightApprox_def, ← hprod n, ← add_div, hiter n, sub_div,
        mul_div_cancel_left₀ _ hDpos.ne']
    rw [Real.norm_eq_abs, hrew, abs_div, abs_of_pos hDpos, abs_sub_comm]
    exact (div_le_div_of_nonneg_right
        (hM n qn (isAlgebraic_aeval_of_isAlgebraic_base hp1 _)
          (isAlgebraic_aeval_of_isAlgebraic_base hp2 _)) hDpos.le).trans
      (div_le_div_of_nonneg_left hM0 (by positivity) h2pow)
  have hlim1 : Tendsto (fun n ↦ seqHeightApprox F n p.1 + seqHeightApprox G n p.2) atTop
      (𝓝 (H F G p)) := by simpa using hdiff.add_const (H F G p)
  rw [tendsto_nhds_unique hlim1 (htF.add htG), pairSeqCanonicalHeight_def]

end UniquenessGeneral

section FiniteFamily

variable {K L : Type*} [Field K] [NumberField K] [Field L] [CharZero L] [Algebra K L]
variable {ℱ : Finset K[X]} {Φ : ℕ → K[X]}
variable (hmem : ∀ i, Φ i ∈ ℱ) (hdeg : ∀ f ∈ ℱ, 2 ≤ f.natDegree)

include hmem hdeg in
private lemma finset_deg_and_bound :
    (∀ i, 2 ≤ (Φ i).natDegree) ∧ ∀ i (y : L), IsAlgebraic ℚ y →
      |absLogHeight₁ (Polynomial.aeval y (Φ i)) - (Φ i).natDegree * absLogHeight₁ y| ≤
        finsetPolyHeightConst ℱ :=
  ⟨fun i ↦ hdeg (Φ i) (hmem i),
    fun i _ hy ↦ abs_absLogHeight₁_aeval_sub_le_finsetPolyHeightConst (hmem i) hy⟩

include hmem hdeg in
/-- Convergence of normalized iterate heights for a sequence drawn from a finite family `ℱ`. -/
theorem tendsto_seqHeightApprox_of_mem_finset {x : L} (hx : IsAlgebraic ℚ x) :
    Tendsto (fun n ↦ seqHeightApprox Φ n x) atTop (𝓝 (seqCanonicalHeight Φ x)) :=
  let ⟨hd, hC⟩ := finset_deg_and_bound (L := L) hmem hdeg; tendsto_seqHeightApprox hd hC hx

include hmem hdeg in
/-- Uniform naive-height comparison for a sequence drawn from a finite family `ℱ`. -/
theorem abs_seqCanonicalHeight_sub_absLogHeight₁_le_of_mem_finset {x : L} (hx : IsAlgebraic ℚ x) :
    |seqCanonicalHeight Φ x - absLogHeight₁ x| ≤ finsetPolyHeightConst ℱ :=
  let ⟨hd, hC⟩ := finset_deg_and_bound (L := L) hmem hdeg
  abs_seqCanonicalHeight_sub_absLogHeight₁_le hd hC hx

include hmem hdeg in
/-- Uniform iterate naive-height comparison for a sequence drawn from a finite family `ℱ`. -/
theorem abs_absLogHeight₁_aeval_seqIter_sub_le_of_mem_finset {x : L} (hx : IsAlgebraic ℚ x)
    (n : ℕ) :
    |absLogHeight₁ (Polynomial.aeval x (Polynomial.seqIter Φ n)) -
      (seqDegProd Φ n : ℝ) * seqCanonicalHeight Φ x| ≤ finsetPolyHeightConst ℱ :=
  let ⟨hd, hC⟩ := finset_deg_and_bound (L := L) hmem hdeg
  abs_absLogHeight₁_aeval_seqIter_sub_le hd hC hx n

include hmem hdeg in
/-- One-step shift functional equation for a sequence drawn from a finite family `ℱ`. -/
theorem seqCanonicalHeight_seqShift_aeval_of_mem_finset {x : L} (hx : IsAlgebraic ℚ x) :
    seqCanonicalHeight (Polynomial.seqShift Φ) (Polynomial.aeval x (Φ 0)) =
      (Φ 0).natDegree * seqCanonicalHeight Φ x :=
  let ⟨hd, hC⟩ := finset_deg_and_bound (L := L) hmem hdeg
  seqCanonicalHeight_seqShift_aeval hd hC hx

include hmem hdeg in
/-- Iterated shift functional equation for a sequence drawn from a finite family `ℱ`. -/
theorem seqCanonicalHeight_iterate_seqShift_aeval_of_mem_finset {x : L} (hx : IsAlgebraic ℚ x)
    (n : ℕ) :
    seqCanonicalHeight (Polynomial.seqShift^[n] Φ) (Polynomial.aeval x (Polynomial.seqIter Φ n)) =
      (seqDegProd Φ n : ℝ) * seqCanonicalHeight Φ x :=
  let ⟨hd, hC⟩ := finset_deg_and_bound (L := L) hmem hdeg
  seqCanonicalHeight_iterate_seqShift_aeval hd hC hx n

include hmem hdeg in
/-- Nonnegativity of `seqCanonicalHeight` for a sequence drawn from a finite family `ℱ`. -/
theorem seqCanonicalHeight_nonneg_of_mem_finset {x : L} (hx : IsAlgebraic ℚ x) :
    0 ≤ seqCanonicalHeight Φ x :=
  let ⟨hd, hC⟩ := finset_deg_and_bound (L := L) hmem hdeg; seqCanonicalHeight_nonneg hd hC hx

include hmem hdeg in
/-- Preperiodic vanishing characterization for a sequence drawn from a finite family `ℱ`. -/
theorem seqCanonicalHeight_eq_zero_iff_of_mem_finset {x : L} (hx : IsAlgebraic ℚ x) :
    seqCanonicalHeight Φ x = 0 ↔ Polynomial.IsSeqPreperiodic Φ x :=
  let ⟨hd, hC⟩ := finset_deg_and_bound (L := L) hmem hdeg; seqCanonicalHeight_eq_zero_iff hd hC hx

include hmem hdeg in
/-- Positivity characterization for a sequence drawn from a finite family `ℱ`. -/
theorem seqCanonicalHeight_pos_iff_of_mem_finset {x : L} (hx : IsAlgebraic ℚ x) :
    0 < seqCanonicalHeight Φ x ↔ ¬ Polynomial.IsSeqPreperiodic Φ x :=
  let ⟨hd, hC⟩ := finset_deg_and_bound (L := L) hmem hdeg; seqCanonicalHeight_pos_iff hd hC hx

end FiniteFamily

section BaseFieldEval

variable {K : Type*} [Field K] [NumberField K] {ℱ : Finset K[X]} {Φ : ℕ → K[X]}
variable (hmem : ∀ i, Φ i ∈ ℱ) (hdeg : ∀ f ∈ ℱ, 2 ≤ f.natDegree)

include hmem hdeg in
/-- One-step shift functional equation over the base number field `K` using `Polynomial.eval`. -/
theorem seqCanonicalHeight_seqShift_eval_of_mem_finset (x : K) :
    seqCanonicalHeight (Polynomial.seqShift Φ) ((Φ 0).eval x) =
      (Φ 0).natDegree * seqCanonicalHeight Φ x := by
  simpa using seqCanonicalHeight_seqShift_aeval_of_mem_finset (L := K) hmem hdeg
    (Algebra.IsAlgebraic.isAlgebraic x)

include hmem hdeg in
/-- Uniform iterate naive-height comparison over the base number field `K`. -/
theorem abs_absLogHeight₁_eval_seqIter_sub_le_of_mem_finset (x : K) (n : ℕ) :
    |absLogHeight₁ ((Polynomial.seqIter Φ n).eval x) -
      (seqDegProd Φ n : ℝ) * seqCanonicalHeight Φ x| ≤ finsetPolyHeightConst ℱ := by
  simpa using abs_absLogHeight₁_aeval_seqIter_sub_le_of_mem_finset (L := K) hmem hdeg
    (Algebra.IsAlgebraic.isAlgebraic x) n

include hmem hdeg in
/-- Preperiodic vanishing characterization over the base number field `K`. -/
theorem seqCanonicalHeight_eq_zero_iff_eval_of_mem_finset (x : K) :
    seqCanonicalHeight Φ x = 0 ↔ Polynomial.IsSeqPreperiodic Φ x :=
  seqCanonicalHeight_eq_zero_iff_of_mem_finset (L := K) hmem hdeg
    (Algebra.IsAlgebraic.isAlgebraic x)

end BaseFieldEval

section PairHeight

variable {K L : Type*} [Field K] [NumberField K] [Field L] [CharZero L] [Algebra K L]

section PairUniform

variable {F G : ℕ → K[X]} {CF CG : ℝ}
variable (hdegF : ∀ i, 2 ≤ (F i).natDegree)
variable (hCF : ∀ i (y : L), IsAlgebraic ℚ y →
  |absLogHeight₁ (Polynomial.aeval y (F i)) - (F i).natDegree * absLogHeight₁ y| ≤ CF)
variable (hdegG : ∀ i, 2 ≤ (G i).natDegree)
variable (hCG : ∀ i (y : L), IsAlgebraic ℚ y →
  |absLogHeight₁ (Polynomial.aeval y (G i)) - (G i).natDegree * absLogHeight₁ y| ≤ CG)

include hdegF hCF hdegG hCG in
/-- Nonnegativity of `pairSeqCanonicalHeight`. -/
theorem pairSeqCanonicalHeight_nonneg {p : L × L}
    (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) : 0 ≤ pairSeqCanonicalHeight F G p :=
  add_nonneg (seqCanonicalHeight_nonneg hdegF hCF hp1) (seqCanonicalHeight_nonneg hdegG hCG hp2)

include hdegF hCF hdegG hCG in
/-- Uniform comparison between `pairSeqCanonicalHeight` and the sum of coordinate naive heights. -/
theorem abs_pairSeqCanonicalHeight_sub_le {p : L × L}
    (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) :
    |pairSeqCanonicalHeight F G p - (absLogHeight₁ p.1 + absLogHeight₁ p.2)| ≤ CF + CG := by
  rw [pairSeqCanonicalHeight_def]
  calc |seqCanonicalHeight F p.1 + seqCanonicalHeight G p.2 -
          (absLogHeight₁ p.1 + absLogHeight₁ p.2)|
      = |(seqCanonicalHeight F p.1 - absLogHeight₁ p.1) +
          (seqCanonicalHeight G p.2 - absLogHeight₁ p.2)| := by ring_nf
    _ ≤ |seqCanonicalHeight F p.1 - absLogHeight₁ p.1| +
          |seqCanonicalHeight G p.2 - absLogHeight₁ p.2| := abs_add_le _ _
    _ ≤ CF + CG := add_le_add (abs_seqCanonicalHeight_sub_absLogHeight₁_le hdegF hCF hp1)
          (abs_seqCanonicalHeight_sub_absLogHeight₁_le hdegG hCG hp2)

include hdegF hCF hdegG hCG in
/-- General planar one-step shift functional equation for `pairSeqCanonicalHeight` without assuming
equal coordinate degrees. -/
theorem pairSeqCanonicalHeight_seqShift_aeval_eq_add
    {p : L × L} (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) :
    pairSeqCanonicalHeight (Polynomial.seqShift F) (Polynomial.seqShift G)
        (Polynomial.aeval p.1 (F 0), Polynomial.aeval p.2 (G 0)) =
      (F 0).natDegree * seqCanonicalHeight F p.1 +
        (G 0).natDegree * seqCanonicalHeight G p.2 := by
  rw [pairSeqCanonicalHeight_def, seqCanonicalHeight_seqShift_aeval hdegF hCF hp1,
    seqCanonicalHeight_seqShift_aeval hdegG hCG hp2]

include hdegF hCF hdegG hCG in
/-- General planar `n`-step shift functional equation for `pairSeqCanonicalHeight` without assuming
equal coordinate degrees. -/
theorem pairSeqCanonicalHeight_iterate_seqShift_aeval_eq_add
    {p : L × L} (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) (n : ℕ) :
    pairSeqCanonicalHeight (Polynomial.seqShift^[n] F) (Polynomial.seqShift^[n] G)
        (Polynomial.aeval p.1 (Polynomial.seqIter F n),
          Polynomial.aeval p.2 (Polynomial.seqIter G n)) =
      (seqDegProd F n : ℝ) * seqCanonicalHeight F p.1 +
        (seqDegProd G n : ℝ) * seqCanonicalHeight G p.2 := by
  rw [pairSeqCanonicalHeight_def, seqCanonicalHeight_iterate_seqShift_aeval hdegF hCF hp1 n,
    seqCanonicalHeight_iterate_seqShift_aeval hdegG hCG hp2 n]

include hdegF hCF hdegG hCG in
/-- Shift functional equation for `pairSeqCanonicalHeight` when `(F 0)` and `(G 0)` share degree. -/
theorem pairSeqCanonicalHeight_seqShift_aeval (hdegEq : (F 0).natDegree = (G 0).natDegree)
    {p : L × L} (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) :
    pairSeqCanonicalHeight (Polynomial.seqShift F) (Polynomial.seqShift G)
        (Polynomial.aeval p.1 (F 0), Polynomial.aeval p.2 (G 0)) =
      (F 0).natDegree * pairSeqCanonicalHeight F G p := by
  rw [pairSeqCanonicalHeight_seqShift_aeval_eq_add hdegF hCF hdegG hCG hp1 hp2,
    pairSeqCanonicalHeight_def, ← hdegEq]; ring

include hdegF hCF hdegG hCG in
/-- Iterated shift functional equation for `pairSeqCanonicalHeight` under matching step degrees. -/
theorem pairSeqCanonicalHeight_iterate_seqShift_aeval
    (hdegEq : ∀ i, (F i).natDegree = (G i).natDegree)
    {p : L × L} (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) (n : ℕ) :
    pairSeqCanonicalHeight (Polynomial.seqShift^[n] F) (Polynomial.seqShift^[n] G)
        (Polynomial.aeval p.1 (Polynomial.seqIter F n),
          Polynomial.aeval p.2 (Polynomial.seqIter G n)) =
      (seqDegProd F n : ℝ) * pairSeqCanonicalHeight F G p := by
  have hprod : seqDegProd F n = seqDegProd G n := Finset.prod_congr rfl fun i _ ↦ hdegEq i
  rw [pairSeqCanonicalHeight_iterate_seqShift_aeval_eq_add hdegF hCF hdegG hCG hp1 hp2 n,
    pairSeqCanonicalHeight_def, ← hprod]; ring

include hdegF hCF hdegG hCG in
/-- Preperiodic vanishing characterization for `pairSeqCanonicalHeight` on `L × L`. -/
theorem pairSeqCanonicalHeight_eq_zero_iff {p : L × L}
    (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) :
    pairSeqCanonicalHeight F G p = 0 ↔ Polynomial.IsPairSeqPreperiodic F G p.1 p.2 := by
  rw [pairSeqCanonicalHeight_def,
    add_eq_zero_iff_of_nonneg (seqCanonicalHeight_nonneg hdegF hCF hp1)
      (seqCanonicalHeight_nonneg hdegG hCG hp2),
    seqCanonicalHeight_eq_zero_iff hdegF hCF hp1, seqCanonicalHeight_eq_zero_iff hdegG hCG hp2,
    Polynomial.isPairSeqPreperiodic_iff]

include hdegF hCF hdegG hCG in
/-- Uniqueness of `pairSeqCanonicalHeight` on `L × L` for equal-degree planar sequences. -/
theorem eq_pairSeqCanonicalHeight_of_bdd (hdegEq : ∀ i, (F i).natDegree = (G i).natDegree)
    {H : (ℕ → K[X]) → (ℕ → K[X]) → L × L → ℝ}
    (hbdd : ∃ M : ℝ, ∀ (k : ℕ) (q : L × L), IsAlgebraic ℚ q.1 → IsAlgebraic ℚ q.2 →
      |H (Polynomial.seqShift^[k] F) (Polynomial.seqShift^[k] G) q -
        (absLogHeight₁ q.1 + absLogHeight₁ q.2)| ≤ M)
    (hshift : ∀ (k : ℕ) (q : L × L), IsAlgebraic ℚ q.1 → IsAlgebraic ℚ q.2 →
      H (Polynomial.seqShift^[k + 1] F) (Polynomial.seqShift^[k + 1] G)
          (Polynomial.aeval q.1 (F k), Polynomial.aeval q.2 (G k)) =
        (F k).natDegree * H (Polynomial.seqShift^[k] F) (Polynomial.seqShift^[k] G) q)
    {p : L × L} (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) :
    H F G p = pairSeqCanonicalHeight F G p :=
  eq_pairSeqCanonicalHeight_of_tendsto hdegF hdegEq hp1 hp2
    (tendsto_seqHeightApprox hdegF hCF hp1) (tendsto_seqHeightApprox hdegG hCG hp2) hbdd hshift

end PairUniform

/-- Finite-family specialization of `pairSeqCanonicalHeight_eq_zero_iff`. -/
theorem pairSeqCanonicalHeight_eq_zero_iff_of_mem_finset {ℱ₁ ℱ₂ : Finset K[X]} {F G : ℕ → K[X]}
    (hmemF : ∀ i, F i ∈ ℱ₁) (hdegF : ∀ f ∈ ℱ₁, 2 ≤ f.natDegree)
    (hmemG : ∀ i, G i ∈ ℱ₂) (hdegG : ∀ g ∈ ℱ₂, 2 ≤ g.natDegree)
    {p : L × L} (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) :
    pairSeqCanonicalHeight F G p = 0 ↔ Polynomial.IsPairSeqPreperiodic F G p.1 p.2 :=
  let ⟨hdF, hCF⟩ := finset_deg_and_bound (L := L) hmemF hdegF
  let ⟨hdG, hCG⟩ := finset_deg_and_bound (L := L) hmemG hdegG
  pairSeqCanonicalHeight_eq_zero_iff hdF hCF hdG hCG hp1 hp2

end PairHeight

section AlgebraicBaseField

section MapBridge

variable {E K L : Type*} [Field E] [Field K] [Algebra E K]
  [Field L] [CharZero L] [Algebra E L] [Algebra K L] [IsScalarTower E K L]

private lemma map_seqIter_algebraMap (Φ₀ : ℕ → E[X]) (n : ℕ) :
    Polynomial.seqIter (fun i ↦ (Φ₀ i).map (algebraMap E K)) n =
      (Polynomial.seqIter Φ₀ n).map (algebraMap E K) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Polynomial.seqIter_succ, Polynomial.seqIter_succ, ih, Polynomial.map_comp]

private lemma seqDegProd_map_algebraMap (Φ₀ : ℕ → E[X]) (n : ℕ) :
    seqDegProd (fun i ↦ (Φ₀ i).map (algebraMap E K)) n = seqDegProd Φ₀ n := by
  simp only [seqDegProd_def, Polynomial.natDegree_map_eq_of_injective (algebraMap E K).injective]

private lemma seqHeightApprox_map_algebraMap (Φ₀ : ℕ → E[X]) (n : ℕ) (x : L) :
    seqHeightApprox (fun i ↦ (Φ₀ i).map (algebraMap E K)) n x = seqHeightApprox Φ₀ n x := by
  rw [seqHeightApprox_def, seqHeightApprox_def, map_seqIter_algebraMap,
    Polynomial.aeval_map_algebraMap, seqDegProd_map_algebraMap]

private lemma seqCanonicalHeight_map_algebraMap (Φ₀ : ℕ → E[X]) (x : L) :
    seqCanonicalHeight (fun i ↦ (Φ₀ i).map (algebraMap E K)) x = seqCanonicalHeight Φ₀ x := by
  simp_rw [seqCanonicalHeight_def, seqHeightApprox_map_algebraMap]

omit [CharZero L] in
private lemma isSeqPreperiodic_map_algebraMap_iff (Φ₀ : ℕ → E[X]) (x : L) :
    Polynomial.IsSeqPreperiodic (fun i ↦ (Φ₀ i).map (algebraMap E K)) x ↔
      Polynomial.IsSeqPreperiodic Φ₀ x := by
  have horb : Polynomial.seqOrbit (fun i ↦ (Φ₀ i).map (algebraMap E K)) x =
      Polynomial.seqOrbit Φ₀ x := by
    ext y
    simp only [Polynomial.mem_seqOrbit_iff, map_seqIter_algebraMap, Polynomial.aeval_map_algebraMap]
  rw [Polynomial.isSeqPreperiodic_iff, Polynomial.isSeqPreperiodic_iff, horb]

end MapBridge

variable {K L : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [Field L] [CharZero L] [Algebra K L]

private noncomputable def liftPolySubfield (E : IntermediateField ℚ K) (P : K[X])
    (hP : ∀ n, P.coeff n ∈ E) : E[X] :=
  ∑ n ∈ P.support, Polynomial.monomial n ⟨P.coeff n, hP n⟩

omit [Algebra.IsAlgebraic ℚ K] in
private lemma map_liftPolySubfield (E : IntermediateField ℚ K) (P : K[X])
    (hP : ∀ n, P.coeff n ∈ E) : (liftPolySubfield E P hP).map (algebraMap E K) = P := by
  rw [liftPolySubfield, Polynomial.map_sum]
  exact (Finset.sum_congr rfl fun n _ ↦ by simp).trans P.as_sum_support.symm

private lemma exists_seq_lift_of_mem_finset {ℱ : Finset K[X]} {Φ : ℕ → K[X]}
    (hmem : ∀ i, Φ i ∈ ℱ) (hdeg : ∀ f ∈ ℱ, 2 ≤ f.natDegree) :
    ∃ (E : IntermediateField ℚ K) (_ : NumberField E) (ℱ₀ : Finset E[X]) (Φ₀ : ℕ → E[X]),
      (∀ i, Φ₀ i ∈ ℱ₀) ∧ (∀ Q ∈ ℱ₀, 2 ≤ Q.natDegree) ∧
      Φ = fun i ↦ (Φ₀ i).map (algebraMap E K) := by
  classical
  let S : Finset K := ℱ.biUnion fun P ↦ P.support.image P.coeff
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ (S : Set K)
  have hfd : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin fun c _ ↦
    (Algebra.IsAlgebraic.isAlgebraic c).isIntegral
  have hnf : NumberField E := {}
  have hcoeff : ∀ P ∈ ℱ, ∀ n, P.coeff n ∈ E := fun P hP n ↦ by
    rcases eq_or_ne (P.coeff n) 0 with h0 | hne
    · rw [h0]; exact E.zero_mem
    · exact IntermediateField.subset_adjoin ℚ (S : Set K)
        (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨P, hP, Finset.mem_image.mpr ⟨n, Polynomial.mem_support_iff.mpr hne, rfl⟩⟩))
  let g : K[X] → E[X] := fun P ↦ if hP : P ∈ ℱ then liftPolySubfield E P (hcoeff P hP) else 0
  have hg : ∀ P ∈ ℱ, (g P).map (algebraMap E K) = P ∧ (g P).natDegree = P.natDegree := fun P hP ↦ by
    have hmap : (g P).map (algebraMap E K) = P := by
      rw [show g P = liftPolySubfield E P (hcoeff P hP) from dite_eq_left hP]
      exact map_liftPolySubfield E P (hcoeff P hP)
    refine ⟨hmap, ?_⟩
    conv_rhs => rw [← hmap, Polynomial.natDegree_map_eq_of_injective (algebraMap E K).injective]
  refine ⟨E, hnf, ℱ.image g, fun i ↦ g (Φ i), fun i ↦ Finset.mem_image_of_mem g (hmem i),
    fun Q hQ ↦ ?_, funext fun i ↦ ((hg (Φ i) (hmem i)).1).symm⟩
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ; rw [(hg P hP).2]; exact hdeg P hP

section UnivariateAlgebraic

variable {ℱ : Finset K[X]} {Φ : ℕ → K[X]}
variable (hmem : ∀ i, Φ i ∈ ℱ) (hdeg : ∀ f ∈ ℱ, 2 ≤ f.natDegree)

include hmem hdeg in
/-- Convergence of normalized iterate heights for a sequence in a finite family over any
characteristic-zero `ℚ`-algebraic field `K`. -/
theorem tendsto_seqHeightApprox_of_isAlgebraic {x : L} (hx : IsAlgebraic ℚ x) :
    Tendsto (fun n ↦ seqHeightApprox Φ n x) atTop (𝓝 (seqCanonicalHeight Φ x)) := by
  obtain ⟨E, _, ℱ₀, Φ₀, hmem₀, hdeg₀, rfl⟩ := exists_seq_lift_of_mem_finset hmem hdeg
  simp_rw [seqHeightApprox_map_algebraMap, seqCanonicalHeight_map_algebraMap]
  exact tendsto_seqHeightApprox_of_mem_finset hmem₀ hdeg₀ hx

include hmem hdeg in
/-- Uniform naive-height bound `|ĥ_Φ(x) - h(x)| ≤ C` over any `ℚ`-algebraic field `K`. -/
theorem exists_abs_seqCanonicalHeight_sub_le_of_isAlgebraic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : L}, IsAlgebraic ℚ x →
      |seqCanonicalHeight Φ x - absLogHeight₁ x| ≤ C := by
  obtain ⟨E, _, ℱ₀, Φ₀, hmem₀, hdeg₀, rfl⟩ := exists_seq_lift_of_mem_finset hmem hdeg
  refine ⟨finsetPolyHeightConst ℱ₀, finsetPolyHeightConst_nonneg ℱ₀, fun {x} hx ↦ ?_⟩
  rw [seqCanonicalHeight_map_algebraMap]
  exact abs_seqCanonicalHeight_sub_absLogHeight₁_le_of_mem_finset hmem₀ hdeg₀ hx

include hmem hdeg in
/-- One-step shift functional equation for `seqCanonicalHeight` over any `ℚ`-algebraic field `K`. -/
theorem seqCanonicalHeight_seqShift_aeval_of_isAlgebraic {x : L} (hx : IsAlgebraic ℚ x) :
    seqCanonicalHeight (Polynomial.seqShift Φ) (Polynomial.aeval x (Φ 0)) =
      (Φ 0).natDegree * seqCanonicalHeight Φ x := by
  obtain ⟨E, _, ℱ₀, Φ₀, hmem₀, hdeg₀, rfl⟩ := exists_seq_lift_of_mem_finset hmem hdeg
  have hS : Polynomial.seqShift (fun i ↦ (Φ₀ i).map (algebraMap E K)) =
      fun i ↦ (Polynomial.seqShift Φ₀ i).map (algebraMap E K) := rfl
  rw [hS, seqCanonicalHeight_map_algebraMap, seqCanonicalHeight_map_algebraMap,
    Polynomial.aeval_map_algebraMap,
    Polynomial.natDegree_map_eq_of_injective (algebraMap E K).injective]
  exact seqCanonicalHeight_seqShift_aeval_of_mem_finset hmem₀ hdeg₀ hx

include hmem hdeg in
/-- Iterated shift functional equation for `seqCanonicalHeight` over any `ℚ`-algebraic field `K`. -/
theorem seqCanonicalHeight_iterate_seqShift_aeval_of_isAlgebraic {x : L} (hx : IsAlgebraic ℚ x)
    (n : ℕ) :
    seqCanonicalHeight (Polynomial.seqShift^[n] Φ) (Polynomial.aeval x (Polynomial.seqIter Φ n)) =
      (seqDegProd Φ n : ℝ) * seqCanonicalHeight Φ x := by
  obtain ⟨E, _, ℱ₀, Φ₀, hmem₀, hdeg₀, rfl⟩ := exists_seq_lift_of_mem_finset hmem hdeg
  have hSn : Polynomial.seqShift^[n] (fun i ↦ (Φ₀ i).map (algebraMap E K)) =
      fun i ↦ ((Polynomial.seqShift^[n] Φ₀) i).map (algebraMap E K) := by
    funext i; rw [Polynomial.seqShift_iterate, Polynomial.seqShift_iterate]
  rw [hSn, seqCanonicalHeight_map_algebraMap, map_seqIter_algebraMap,
    Polynomial.aeval_map_algebraMap, seqDegProd_map_algebraMap, seqCanonicalHeight_map_algebraMap]
  exact seqCanonicalHeight_iterate_seqShift_aeval_of_mem_finset hmem₀ hdeg₀ hx n

include hmem hdeg in
/-- Nonnegativity of `seqCanonicalHeight` over any characteristic-zero `ℚ`-algebraic field `K`. -/
theorem seqCanonicalHeight_nonneg_of_isAlgebraic {x : L} (hx : IsAlgebraic ℚ x) :
    0 ≤ seqCanonicalHeight Φ x := by
  obtain ⟨E, _, ℱ₀, Φ₀, hmem₀, hdeg₀, rfl⟩ := exists_seq_lift_of_mem_finset hmem hdeg
  rw [seqCanonicalHeight_map_algebraMap]
  exact seqCanonicalHeight_nonneg_of_mem_finset hmem₀ hdeg₀ hx

include hmem hdeg in
/-- Northcott preperiodic vanishing for `seqCanonicalHeight` over any `ℚ`-algebraic field `K`. -/
theorem seqCanonicalHeight_eq_zero_iff_of_isAlgebraic {x : L} (hx : IsAlgebraic ℚ x) :
    seqCanonicalHeight Φ x = 0 ↔ Polynomial.IsSeqPreperiodic Φ x := by
  obtain ⟨E, _, ℱ₀, Φ₀, hmem₀, hdeg₀, rfl⟩ := exists_seq_lift_of_mem_finset hmem hdeg
  rw [seqCanonicalHeight_map_algebraMap, isSeqPreperiodic_map_algebraMap_iff]
  exact seqCanonicalHeight_eq_zero_iff_of_mem_finset hmem₀ hdeg₀ hx

end UnivariateAlgebraic

section PlanarAlgebraic

variable {ℱ₁ ℱ₂ : Finset K[X]} {F G : ℕ → K[X]}
variable (hmemF : ∀ i, F i ∈ ℱ₁) (hdegF : ∀ f ∈ ℱ₁, 2 ≤ f.natDegree)
variable (hmemG : ∀ i, G i ∈ ℱ₂) (hdegG : ∀ g ∈ ℱ₂, 2 ≤ g.natDegree)

include hmemF hdegF hmemG hdegG in
/-- Uniform naive-height comparison for `pairSeqCanonicalHeight` over `K`. -/
theorem exists_abs_pairSeqCanonicalHeight_sub_le_of_isAlgebraic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : L × L}, IsAlgebraic ℚ p.1 → IsAlgebraic ℚ p.2 →
      |pairSeqCanonicalHeight F G p - (absLogHeight₁ p.1 + absLogHeight₁ p.2)| ≤ C := by
  obtain ⟨CF, hCF0, hCF⟩ := exists_abs_seqCanonicalHeight_sub_le_of_isAlgebraic (L := L) hmemF hdegF
  obtain ⟨CG, hCG0, hCG⟩ := exists_abs_seqCanonicalHeight_sub_le_of_isAlgebraic (L := L) hmemG hdegG
  refine ⟨CF + CG, add_nonneg hCF0 hCG0, fun {p} hp1 hp2 ↦ ?_⟩
  rw [pairSeqCanonicalHeight_def]
  calc |seqCanonicalHeight F p.1 + seqCanonicalHeight G p.2 -
          (absLogHeight₁ p.1 + absLogHeight₁ p.2)|
      = |(seqCanonicalHeight F p.1 - absLogHeight₁ p.1) +
          (seqCanonicalHeight G p.2 - absLogHeight₁ p.2)| := by ring_nf
    _ ≤ |seqCanonicalHeight F p.1 - absLogHeight₁ p.1| +
          |seqCanonicalHeight G p.2 - absLogHeight₁ p.2| := abs_add_le _ _
    _ ≤ CF + CG := add_le_add (hCF hp1) (hCG hp2)

include hmemF hdegF hmemG hdegG in
/-- General unequal-degree planar shift equation for `pairSeqCanonicalHeight` over `K`. -/
theorem pairSeqCanonicalHeight_seqShift_aeval_eq_add_of_isAlgebraic
    {p : L × L} (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) :
    pairSeqCanonicalHeight (Polynomial.seqShift F) (Polynomial.seqShift G)
        (Polynomial.aeval p.1 (F 0), Polynomial.aeval p.2 (G 0)) =
      (F 0).natDegree * seqCanonicalHeight F p.1 +
        (G 0).natDegree * seqCanonicalHeight G p.2 := by
  rw [pairSeqCanonicalHeight_def, seqCanonicalHeight_seqShift_aeval_of_isAlgebraic hmemF hdegF hp1,
    seqCanonicalHeight_seqShift_aeval_of_isAlgebraic hmemG hdegG hp2]

include hmemF hdegF hmemG hdegG in
/-- Equal-degree planar shift equation for `pairSeqCanonicalHeight` over `K`. -/
theorem pairSeqCanonicalHeight_seqShift_aeval_of_isAlgebraic
    (hdegEq : (F 0).natDegree = (G 0).natDegree)
    {p : L × L} (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) :
    pairSeqCanonicalHeight (Polynomial.seqShift F) (Polynomial.seqShift G)
        (Polynomial.aeval p.1 (F 0), Polynomial.aeval p.2 (G 0)) =
      (F 0).natDegree * pairSeqCanonicalHeight F G p := by
  rw [pairSeqCanonicalHeight_seqShift_aeval_eq_add_of_isAlgebraic hmemF hdegF hmemG hdegG hp1 hp2,
    pairSeqCanonicalHeight_def, ← hdegEq]; ring

include hmemF hdegF hmemG hdegG in
/-- Nonnegativity of `pairSeqCanonicalHeight` over any `ℚ`-algebraic field `K`. -/
theorem pairSeqCanonicalHeight_nonneg_of_isAlgebraic
    {p : L × L} (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) :
    0 ≤ pairSeqCanonicalHeight F G p :=
  add_nonneg (seqCanonicalHeight_nonneg_of_isAlgebraic hmemF hdegF hp1)
    (seqCanonicalHeight_nonneg_of_isAlgebraic hmemG hdegG hp2)

include hmemF hdegF hmemG hdegG in
/-- Northcott preperiodic vanishing for `pairSeqCanonicalHeight` over `K`. -/
theorem pairSeqCanonicalHeight_eq_zero_iff_of_isAlgebraic
    {p : L × L} (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) :
    pairSeqCanonicalHeight F G p = 0 ↔ Polynomial.IsPairSeqPreperiodic F G p.1 p.2 := by
  rw [pairSeqCanonicalHeight_def,
    add_eq_zero_iff_of_nonneg (seqCanonicalHeight_nonneg_of_isAlgebraic hmemF hdegF hp1)
      (seqCanonicalHeight_nonneg_of_isAlgebraic hmemG hdegG hp2),
    seqCanonicalHeight_eq_zero_iff_of_isAlgebraic hmemF hdegF hp1,
    seqCanonicalHeight_eq_zero_iff_of_isAlgebraic hmemG hdegG hp2,
    Polynomial.isPairSeqPreperiodic_iff]

include hmemF hdegF hmemG hdegG in
/-- Uniqueness of `pairSeqCanonicalHeight` on `L × L` over any `ℚ`-algebraic field `K`. -/
theorem eq_pairSeqCanonicalHeight_of_bdd_of_isAlgebraic
    (hdegEq : ∀ i, (F i).natDegree = (G i).natDegree)
    {H : (ℕ → K[X]) → (ℕ → K[X]) → L × L → ℝ}
    (hbdd : ∃ M : ℝ, ∀ (k : ℕ) (q : L × L), IsAlgebraic ℚ q.1 → IsAlgebraic ℚ q.2 →
      |H (Polynomial.seqShift^[k] F) (Polynomial.seqShift^[k] G) q -
        (absLogHeight₁ q.1 + absLogHeight₁ q.2)| ≤ M)
    (hshift : ∀ (k : ℕ) (q : L × L), IsAlgebraic ℚ q.1 → IsAlgebraic ℚ q.2 →
      H (Polynomial.seqShift^[k + 1] F) (Polynomial.seqShift^[k + 1] G)
          (Polynomial.aeval q.1 (F k), Polynomial.aeval q.2 (G k)) =
        (F k).natDegree * H (Polynomial.seqShift^[k] F) (Polynomial.seqShift^[k] G) q)
    {p : L × L} (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) :
    H F G p = pairSeqCanonicalHeight F G p :=
  eq_pairSeqCanonicalHeight_of_tendsto (fun i ↦ hdegF _ (hmemF i)) hdegEq hp1 hp2
    (tendsto_seqHeightApprox_of_isAlgebraic hmemF hdegF hp1)
    (tendsto_seqHeightApprox_of_isAlgebraic hmemG hdegG hp2) hbdd hshift

end PlanarAlgebraic

end AlgebraicBaseField

section DynamicalHeightBridge

variable {K : Type*} [Field K] [NumberField K]

/-- For a constant polynomial sequence `fun _ ↦ f` of degree at least `2` over a number field `K`,
`seqCanonicalHeight` agrees with the Call–Silverman `Height.dynamicalHeight`. -/
theorem seqCanonicalHeight_const_eq_dynamicalHeight {f : K[X]} (hf : 2 ≤ f.natDegree) (x : K) :
    seqCanonicalHeight (fun _ ↦ f) x =
      Height.dynamicalHeight (fun y : K ↦ f.eval y) f.natDegree absLogHeight₁ x := by
  have hqs : Height.IsQuasiScalingHeight (fun y : K ↦ f.eval y) f.natDegree absLogHeight₁ :=
    (Height.isQuasiScalingHeight_iff _ _ _).mpr
      ⟨by exact_mod_cast (Nat.lt_of_lt_of_le one_lt_two hf), polyHeightConst f,
        abs_absLogHeight₁_eval_sub_le f⟩
  have hlim := Height.tendsto_dynamicalHeight hqs x
  have heq : (fun n ↦ seqHeightApprox (fun _ ↦ f) n x) =
      fun n ↦ absLogHeight₁ ((fun y : K ↦ f.eval y)^[n] x) / (f.natDegree : ℝ) ^ n := by
    funext n; rw [seqHeightApprox_def, seqDegProd_const, Nat.cast_pow]; simp
  rw [seqCanonicalHeight_def, heq, hlim.limUnder_eq]

end DynamicalHeightBridge

/-! ### Non-vacuity and sharpness witnesses over `ℚ` -/

section RatWitnesses

private lemma seqIter_rat_sq (n : ℕ) :
    Polynomial.seqIter (fun _ : ℕ ↦ (Polynomial.X ^ 2 : ℚ[X])) n = Polynomial.X ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Polynomial.seqIter_succ, ih, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, pow_succ]

private lemma seqCanonicalHeight_rat_sq (q : ℚ) :
    seqCanonicalHeight (fun _ : ℕ ↦ (Polynomial.X ^ 2 : ℚ[X])) q = absLogHeight₁ q := by
  have hdeg : (Polynomial.X ^ 2 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hconst : (fun n ↦ seqHeightApprox (fun _ : ℕ ↦ (Polynomial.X ^ 2 : ℚ[X])) n q) =
      fun _ ↦ absLogHeight₁ q := funext fun n ↦ by
    rw [seqHeightApprox_def, seqIter_rat_sq, seqDegProd_const, hdeg, map_pow, Polynomial.aeval_X,
      absLogHeight₁_pow, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero; field_simp
  rw [seqCanonicalHeight_def, hconst, tendsto_const_nhds.limUnder_eq]

/-- Concrete `[Nontrivial]` non-vacuity witness over `ℚ`: for `Φ _ = X ^ 2`, `2` has positive
canonical height `log 2` and is not preperiodic, whereas `1` has canonical height `0`. -/
theorem rat_seqCanonicalHeight_sq_witness :
    let Φ : ℕ → ℚ[X] := fun _ ↦ Polynomial.X ^ 2
    seqCanonicalHeight Φ (2 : ℚ) = Real.log 2 ∧ 0 < seqCanonicalHeight Φ (2 : ℚ) ∧
      ¬ Polynomial.IsSeqPreperiodic Φ (2 : ℚ) ∧ seqCanonicalHeight Φ (1 : ℚ) = 0 ∧
      Polynomial.IsSeqPreperiodic Φ (1 : ℚ) := by
  intro Φ
  have hdeg : ∀ i, 2 ≤ (Φ i).natDegree := fun _ ↦ by dsimp [Φ]; rw [Polynomial.natDegree_X_pow]
  have hC : ∀ i (y : ℚ), IsAlgebraic ℚ y →
      |absLogHeight₁ (Polynomial.aeval y (Φ i)) - (Φ i).natDegree * absLogHeight₁ y| ≤
        polyHeightConst (Polynomial.X ^ 2 : ℚ[X]) := fun _ _ hy ↦
    abs_absLogHeight₁_aeval_sub_le (Polynomial.X ^ 2 : ℚ[X]) hy
  have h2 : seqCanonicalHeight Φ (2 : ℚ) = Real.log 2 := by
    rw [seqCanonicalHeight_rat_sq]; simpa using absLogHeight₁_natCast (F := ℚ) 2
  have h1 : seqCanonicalHeight Φ (1 : ℚ) = 0 := by rw [seqCanonicalHeight_rat_sq, absLogHeight₁_one]
  refine ⟨h2, h2.symm ▸ Real.log_pos one_lt_two, ?_, h1, ?_⟩
  · exact (seqCanonicalHeight_pos_iff hdeg hC (Algebra.IsAlgebraic.isAlgebraic (2 : ℚ))).mp
      (h2.symm ▸ Real.log_pos one_lt_two)
  · exact (seqCanonicalHeight_eq_zero_iff hdeg hC (Algebra.IsAlgebraic.isAlgebraic (1 : ℚ))).mp h1

private lemma seqIter_rat_add_one (n : ℕ) :
    Polynomial.seqIter (fun _ : ℕ ↦ (Polynomial.X + 1 : ℚ[X])) n =
      Polynomial.X + Polynomial.C (n : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Polynomial.seqIter_succ, ih, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
      Nat.cast_add, Nat.cast_one, map_add, map_one, add_assoc]

/-- Sharpness witness over `ℚ`: the degree-`1` translation sequence `Φ _ = X + 1` has
`seqHeightApprox Φ n 0 = log n → +∞`, showing `2 ≤ (Φ i).natDegree` is sharp. -/
theorem rat_seqHeightApprox_add_one_tendsto_atTop :
    let Φ : ℕ → ℚ[X] := fun _ ↦ Polynomial.X + 1
    (∀ i, (Φ i).natDegree = 1) ∧ (∀ n : ℕ, seqHeightApprox Φ n (0 : ℚ) = Real.log n) ∧
      Tendsto (fun n ↦ seqHeightApprox Φ n (0 : ℚ)) atTop atTop ∧
      ¬ ∃ a : ℝ, Tendsto (fun n ↦ seqHeightApprox Φ n (0 : ℚ)) atTop (𝓝 a) := by
  intro Φ
  have hdeg : ∀ i, (Φ i).natDegree = 1 := fun _ ↦ by dsimp [Φ]; compute_degree!
  have hval : ∀ n : ℕ, seqHeightApprox Φ n (0 : ℚ) = Real.log n := fun n ↦ by
    rw [seqHeightApprox_def, seqIter_rat_add_one, seqDegProd_const, hdeg 0, one_pow, Nat.cast_one,
      div_one, map_add, Polynomial.aeval_X, Polynomial.aeval_C, zero_add, eq_ratCast, Rat.cast_id,
      absLogHeight₁_natCast]
  have htend : Tendsto (fun n ↦ seqHeightApprox Φ n (0 : ℚ)) atTop atTop := by
    simp_rw [hval]; exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨hdeg, hval, htend, fun ⟨a, ha⟩ ↦ not_tendsto_nhds_of_tendsto_atTop htend a ha⟩

end RatWitnesses

end SequenceCanonicalHeight

end NumberField
