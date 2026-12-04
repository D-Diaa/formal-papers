/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PaperLib.AlgebraicTopology.RationalHomotopy.PoincareSeries

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Truncated Euler–Poincaré Characteristics and Concentration of Graded Tensor Products

This module defines the truncated Euler–Poincaré characteristic of an `ℕ`-graded vector space over
an arbitrary field and establishes concentration formulas for both the truncated Euler–Poincaré
characteristic and the degreewise dimensions of graded tensor products `TauCeti.GradedTensor`.
Every result in this module is proved under standard Lean axioms.

## Main definitions

* `PaperLib.Algebra.eulerPoincareChar`: the truncated Euler–Poincaré characteristic
  `∑ q ∈ Finset.range (N + 1), (-1 : ℤ) ^ q * (Module.finrank k (H q) : ℤ)` of an `ℕ`-graded
  `k`-vector space `H` up to degree `N`.

## Main results

* `PaperLib.Algebra.eulerPoincareChar_zero`, `PaperLib.Algebra.eulerPoincareChar_succ`: base case
  and one-step recurrence for `eulerPoincareChar`.
* `PaperLib.Algebra.eulerPoincareChar_concentrated`,
  `PaperLib.Algebra.signed_eulerPoincareChar_concentrated`: when `H` is concentrated in a single
  degree `m ≤ N`, `eulerPoincareChar k H N = (-1) ^ m * finrank k (H m)` and
  `(-1) ^ m * eulerPoincareChar k H N = finrank k (H m)`.
* `PaperLib.Algebra.finrank_gradedTensor_eq_mul_of_left_concentrated`,
  `PaperLib.Algebra.finrank_gradedTensor_concentrated`: dimension of `TauCeti.GradedTensor k A B`
  when the left factor `A` is concentrated in degree `m`.
* `PaperLib.Algebra.finrank_gradedTensor_eq_zero_of_concentrated_add`,
  `PaperLib.Algebra.finrank_gradedTensor_eq_zero_of_concentrated`: vanishing of
  `TauCeti.GradedTensor k A B q` outside the sum of concentration degrees of `A` and `B`.
* `PaperLib.Algebra.signed_eulerPoincareChar_gradedTensor_concentrated`: signed truncated
  Euler–Poincaré characteristic of `TauCeti.GradedTensor k A B` when `A` is concentrated in
  degree `m ≤ N` and `B` is concentrated in degree `0`.

## References

* Y. Félix, S. Halperin, and J.-C. Thomas, *Rational Homotopy Theory*, Graduate Texts in
  Mathematics, vol. 205, Springer, 2001. DOI: `10.1007/978-1-4613-0105-9`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics, vol. 38, Cambridge University Press, 1994. ISBN: `0-521-43500-5`,
  DOI: `10.1017/cbo9781139644136`.
-/

public section

namespace PaperLib.Algebra

section TruncatedEulerChar

/-- The truncated Euler–Poincaré characteristic
`∑ q ∈ Finset.range (N + 1), (-1 : ℤ) ^ q * (Module.finrank k (H q) : ℤ)` of an `ℕ`-graded
vector space `H` over a field `k` up to degree `N` (intended for degreewise finite-dimensional
spaces; infinite-dimensional components have totalized `Module.finrank = 0`). -/
noncomputable def eulerPoincareChar (k : Type*) [Field k] (H : ℕ → Type*)
    [∀ q, AddCommGroup (H q)] [∀ q, Module k (H q)] (N : ℕ) : ℤ :=
  ∑ q ∈ Finset.range (N + 1), (-1 : ℤ) ^ q * (Module.finrank k (H q) : ℤ)

/-- At truncation degree `0`, `eulerPoincareChar k H 0` equals `(Module.finrank k (H 0) : ℤ)`. -/
@[simp]
theorem eulerPoincareChar_zero (k : Type*) [Field k] (H : ℕ → Type*)
    [∀ q, AddCommGroup (H q)] [∀ q, Module k (H q)] :
    eulerPoincareChar k H 0 = (Module.finrank k (H 0) : ℤ) := by
  rw [eulerPoincareChar]
  simp

/-- One-step recurrence for `eulerPoincareChar` upon incrementing the truncation degree. -/
theorem eulerPoincareChar_succ (k : Type*) [Field k] (H : ℕ → Type*)
    [∀ q, AddCommGroup (H q)] [∀ q, Module k (H q)] (N : ℕ) :
    eulerPoincareChar k H (N + 1) =
      eulerPoincareChar k H N + (-1 : ℤ) ^ (N + 1) * (Module.finrank k (H (N + 1)) : ℤ) := by
  rw [eulerPoincareChar, eulerPoincareChar, Finset.sum_range_succ]

/-- If `H` is degreewise finite-dimensional, `m ≤ N`, and `H` has zero `k`-dimension in every
degree `q ≤ N` with `q ≠ m`, then
`eulerPoincareChar k H N = (-1 : ℤ) ^ m * (Module.finrank k (H m) : ℤ)`. -/
theorem eulerPoincareChar_concentrated {k : Type*} [Field k] {H : ℕ → Type*}
    [∀ q, AddCommGroup (H q)] [∀ q, Module k (H q)] [∀ q, Module.Finite k (H q)] {N m : ℕ}
    (hm : m ≤ N) (hH : ∀ q ≤ N, q ≠ m → Module.finrank k (H q) = 0) :
    eulerPoincareChar k H N = (-1 : ℤ) ^ m * (Module.finrank k (H m) : ℤ) := by
  rw [eulerPoincareChar, Finset.sum_eq_single m]
  · intro q hq hqm
    have hqN : q ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have : Subsingleton (H q) := Module.finrank_zero_iff.mp (hH q hqN hqm)
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  · intro hm'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hm'

/-- Signed concentration formula for the truncated Euler–Poincaré characteristic: if `H` is
degreewise finite-dimensional, `m ≤ N`, and `Module.finrank k (H q) = 0` for every `q ≤ N` with
`q ≠ m`, then `(-1 : ℤ) ^ m * eulerPoincareChar k H N = (Module.finrank k (H m) : ℤ)`. -/
theorem signed_eulerPoincareChar_concentrated {k : Type*} [Field k] {H : ℕ → Type*}
    [∀ q, AddCommGroup (H q)] [∀ q, Module k (H q)] [∀ q, Module.Finite k (H q)] {N m : ℕ}
    (hm : m ≤ N) (hH : ∀ q ≤ N, q ≠ m → Module.finrank k (H q) = 0) :
    (-1 : ℤ) ^ m * eulerPoincareChar k H N = (Module.finrank k (H m) : ℤ) := by
  rw [eulerPoincareChar_concentrated hm hH, ← mul_assoc, ← mul_pow]
  norm_num

end TruncatedEulerChar

section GradedTensorConcentration

variable {k : Type*} [Field k] {A B : ℕ → Type*}
  [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)] [∀ q, Module.Finite k (A q)]
  [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)] [∀ q, Module.Finite k (B q)]

/-- If the left factor `A` is concentrated in degree `m` and `m ≤ q`, then the degree-`q`
dimension of `TauCeti.GradedTensor k A B` equals
`Module.finrank k (A m) * Module.finrank k (B (q - m))`. -/
theorem finrank_gradedTensor_eq_mul_of_left_concentrated {m q : ℕ}
    (hA : ∀ p ≠ m, Module.finrank k (A p) = 0) (hmq : m ≤ q) :
    Module.finrank k (TauCeti.GradedTensor k A B q) =
      Module.finrank k (A m) * Module.finrank k (B (q - m)) := by
  rw [TauCeti.finrank_gradedTensor, TauCeti.kunnethConv_def, Finset.sum_eq_single m]
  · intro p _ hpm
    simp [hA p hpm]
  · intro hm'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmq)) hm'

/-- If the left factor `A` is concentrated in degree `m`, then the degree-`m` dimension of
`TauCeti.GradedTensor k A B` is `Module.finrank k (A m) * Module.finrank k (B 0)`. -/
theorem finrank_gradedTensor_concentrated {m : ℕ}
    (hA : ∀ p ≠ m, Module.finrank k (A p) = 0) :
    Module.finrank k (TauCeti.GradedTensor k A B m) =
      Module.finrank k (A m) * Module.finrank k (B 0) := by
  have h := finrank_gradedTensor_eq_mul_of_left_concentrated (B := B) hA le_rfl
  rwa [Nat.sub_self] at h

/-- If `A` is concentrated in degree `m` and `B` is concentrated in degree `r`, then
`TauCeti.GradedTensor k A B q` has zero `k`-dimension for every `q ≠ m + r`. -/
theorem finrank_gradedTensor_eq_zero_of_concentrated_add {m r q : ℕ}
    (hA : ∀ j ≠ m, Module.finrank k (A j) = 0)
    (hB : ∀ j ≠ r, Module.finrank k (B j) = 0)
    (hq : q ≠ m + r) :
    Module.finrank k (TauCeti.GradedTensor k A B q) = 0 := by
  rw [TauCeti.finrank_gradedTensor, TauCeti.kunnethConv_eq_sum_antidiagonal]
  apply Finset.sum_eq_zero
  intro pq hpq
  rcases pq with ⟨p, s⟩
  have hps : p + s = q := Finset.mem_antidiagonal.mp hpq
  by_cases hp : p = m
  · have hs : s ≠ r := by
      intro hsr
      apply hq
      linarith
    simp [hB s hs]
  · simp [hA p hp]

/-- If `A` is concentrated in degree `m` and `B` is concentrated in degree `0`, then
`TauCeti.GradedTensor k A B q` has zero `k`-dimension for every `q ≠ m`. -/
theorem finrank_gradedTensor_eq_zero_of_concentrated {m q : ℕ}
    (hA : ∀ j ≠ m, Module.finrank k (A j) = 0)
    (hB : ∀ j ≠ 0, Module.finrank k (B j) = 0)
    (hq : q ≠ m) :
    Module.finrank k (TauCeti.GradedTensor k A B q) = 0 :=
  finrank_gradedTensor_eq_zero_of_concentrated_add hA hB (by simpa only [Nat.add_zero] using hq)

/-- If `A` is concentrated in degree `m ≤ N` and `B` is concentrated in degree `0`, then the
signed truncated Euler–Poincaré characteristic of `TauCeti.GradedTensor k A B` up to degree `N`
equals `(Module.finrank k (A m) * Module.finrank k (B 0) : ℤ)`. -/
theorem signed_eulerPoincareChar_gradedTensor_concentrated {N m : ℕ}
    (hA : ∀ j ≠ m, Module.finrank k (A j) = 0)
    (hB : ∀ j ≠ 0, Module.finrank k (B j) = 0)
    (hm : m ≤ N) :
    (-1 : ℤ) ^ m * eulerPoincareChar k (TauCeti.GradedTensor k A B) N =
      (Module.finrank k (A m) * Module.finrank k (B 0) : ℤ) := by
  rw [signed_eulerPoincareChar_concentrated hm
      (fun q _ hq ↦ finrank_gradedTensor_eq_zero_of_concentrated hA hB hq),
    finrank_gradedTensor_concentrated hA, Nat.cast_mul]

end GradedTensorConcentration

section NonVacuity

example (k : Type*) [Field k] :
    (-1 : ℤ) ^ (3 : ℕ) *
        eulerPoincareChar k
          (TauCeti.GradedTensor k
            (TauCeti.SingleDegreeSpace k 3 2)
            (TauCeti.SingleDegreeSpace k 0 5)) 5 =
      10 := by
  have _ : ∀ q, Module.Finite k (TauCeti.SingleDegreeSpace k 3 2 q) := fun q ↦
    Module.Finite.equiv (TauCeti.singleDegreeSpaceLinearEquiv k 3 2 q).symm
  have _ : ∀ q, Module.Finite k (TauCeti.SingleDegreeSpace k 0 5 q) := fun q ↦
    Module.Finite.equiv (TauCeti.singleDegreeSpaceLinearEquiv k 0 5 q).symm
  have hA : ∀ j ≠ 3, Module.finrank k (TauCeti.SingleDegreeSpace k 3 2 j) = 0 := fun j hj ↦ by
    simp [hj]
  have hB : ∀ j ≠ 0, Module.finrank k (TauCeti.SingleDegreeSpace k 0 5 j) = 0 := fun j hj ↦ by
    simp [hj]
  rw [signed_eulerPoincareChar_gradedTensor_concentrated hA hB (by decide)]
  simp

end NonVacuity

end PaperLib.Algebra
