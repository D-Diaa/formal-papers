/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import PaperLib.Algebra.Homology.ReductionExtension

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded Graded Vector Spaces, Truncated Euler Characteristics, and Long Exact Sequences

Let `k` be a field. This module develops general homological and linear-algebraic infrastructure for
bounded `ℕ`-graded `k`-vector spaces under standard Lean axioms:

1. **Bounded cohomology and truncated Euler characteristic**:
   `PaperLib.Algebra.Homology.IsBoundedCohomology` packages degreewise finite-dimensionality for
   `i ≤ d` and vanishing (`Subsingleton`) for `i > d`. `PaperLib.Algebra.Homology.cohomologyDim`
   and `PaperLib.Algebra.Homology.eulerChar` define the graded dimensions `dim_k(H^i)` and the
   integer alternating sum `∑_{i=0}^d (-1)^i dim_k(H^i)`, together with closed forms for small
   degrees, monotonicity of the bound, and stabilization of `eulerChar` when increasing the upper
   bound.
2. **Long exact cohomology sequences and Euler-characteristic additivity**:
   `PaperLib.Algebra.Homology.LongExactCohomologySeq` packages an `ℕ`-indexed long exact sequence
   `0 → H₁⁰ → H₂⁰ → H₃⁰ → H₁¹ → ⋯` of `k`-linear maps. Degreewise rank--nullity and telescoping
   prove `PaperLib.Algebra.Homology.eulerChar_add_of_longExactSeq` and its generalized-bound form
   `PaperLib.Algebra.Homology.eulerChar_add_of_longExactSeq_of_le`, as well as surjectivity criteria
   from adjacent vanishing terms.
3. **Bounded cochain complex Euler conservation**:
   For an `ℕ`-indexed cochain complex `(V, d)` of finite-dimensional `k`-vector spaces with
   `d (n + 1) ∘ d n = 0` and vanishing differential `d m = 0`, rank--nullity and telescoping prove
   `PaperLib.Algebra.Homology.eulerChar_cohomology_eq`, equating the truncated Euler characteristic
   of cohomology `TauCeti.ModuleCochain.Cohomology d hd` with that of `V`.
4. **Dual-equivalence bilinear pairings**:
   For finite-dimensional `k`-vector spaces `V₁, V₂` equipped with an equivalence
   `V₁ ≃ₗ[k] Module.Dual k V₂`, one-sided nondegeneracy (left or right separating) of a bilinear
   pairing `V₁ →ₗ[k] V₂ →ₗ[k] k` is equivalent to two-sided nondegeneracy.

## Main definitions

* `PaperLib.Algebra.Homology.IsBoundedCohomology`: bounded finite-dimensionality up to degree `d`.
* `PaperLib.Algebra.Homology.cohomologyDim`: `Module.finrank k (H i)`.
* `PaperLib.Algebra.Homology.eulerChar`: truncated Euler characteristic up to degree `d`.
* `PaperLib.Algebra.Homology.LongExactCohomologySeq`: long exact sequence of `k`-vector spaces.

## Main results

* `PaperLib.Algebra.Homology.eulerChar_eq_of_le`: stabilization of `eulerChar` above the bound.
* `PaperLib.Algebra.Homology.longExact_sum_altSum`: telescoping boundary-rank remainder formula.
* `PaperLib.Algebra.Homology.eulerChar_add_of_longExactSeq`,
  `PaperLib.Algebra.Homology.eulerChar_add_of_longExactSeq_of_le`: additivity of `eulerChar` along
  bounded long exact sequences.
* `PaperLib.Algebra.Homology.LongExactCohomologySeq.f_surjective_of_subsingleton`,
  `PaperLib.Algebra.Homology.LongExactCohomologySeq.g_surjective_of_subsingleton`: surjectivity from
  adjacent vanishing degrees.
* `PaperLib.Algebra.Homology.eulerChar_cohomology_eq`: truncated Euler characteristic conservation
  between a bounded cochain complex and its cohomology.
* `PaperLib.Algebra.Homology.pairing_left_nondegenerate_iff_of_equiv_dual`,
  `PaperLib.Algebra.Homology.pairing_right_nondegenerate_iff_of_equiv_dual`: nondegeneracy
  equivalences for pairings between spaces linked by a dual equivalence.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced Mathematics
  38, Cambridge University Press, 1994, Chapter 1 (§1.3), ISBN 0-521-43500-5,
  DOI `10.1017/CBO9781139644136`.

## Tags

Euler characteristic, long exact sequence, bounded cohomology, rank-nullity, nondegenerate pairing
-/

public section

namespace PaperLib.Algebra.Homology

universe u v w

/-! ### Bounded Graded Vector Spaces and Truncated Euler Characteristics -/

section BoundedCohomology

/-- An `ℕ`-graded family `H` of `k`-vector spaces has *bounded cohomology* up to degree `d` if
each `H i` for `i ≤ d` is finite-dimensional over `k` and each `H i` for `i > d` is a
subsingleton. -/
structure IsBoundedCohomology (k : Type u) [Field k] (d : ℕ) (H : ℕ → Type v)
    [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)] : Prop where
  /-- Cohomology is finite-dimensional in every degree `i ≤ d`. -/
  finite_le : ∀ i ≤ d, Module.Finite k (H i)
  /-- Cohomology vanishes above degree `d`. -/
  vanishing_gt : ∀ i > d, Subsingleton (H i)

/-- The `k`-vector space dimension `dim_k(H i)` of the degree-`i` piece of a graded family. -/
@[expose]
noncomputable def cohomologyDim (k : Type u) [Field k] (H : ℕ → Type v)
    [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)] (i : ℕ) : ℕ :=
  Module.finrank k (H i)

/-- Definitional expansion of `PaperLib.Algebra.Homology.cohomologyDim`. -/
lemma cohomologyDim_def (k : Type u) [Field k] (H : ℕ → Type v)
    [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)] (i : ℕ) :
    cohomologyDim k H i = Module.finrank k (H i) :=
  rfl

/-- The truncated Euler characteristic `∑_{i=0}^d (-1)^i dim_k(H i)` of an `ℕ`-graded family of
`k`-vector spaces up to degree `d`. -/
@[expose]
noncomputable def eulerChar (k : Type u) [Field k] (d : ℕ) (H : ℕ → Type v)
    [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)] : ℤ :=
  ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * (Module.finrank k (H i) : ℤ)

/-- Definitional expansion of `PaperLib.Algebra.Homology.eulerChar`. -/
lemma eulerChar_def (k : Type u) [Field k] (d : ℕ) (H : ℕ → Type v)
    [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)] :
    eulerChar k d H =
      ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * (Module.finrank k (H i) : ℤ) :=
  rfl

/-- At truncation degree `0`, `eulerChar k 0 H` equals `dim_k(H 0)`. -/
@[simp, grind =]
lemma eulerChar_zero (k : Type u) [Field k] (H : ℕ → Type v)
    [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)] :
    eulerChar k 0 H = (Module.finrank k (H 0) : ℤ) := by
  simp [eulerChar]

/-- At truncation degree `1`, `eulerChar k 1 H` equals `dim_k(H 0) - dim_k(H 1)`. -/
lemma eulerChar_one (k : Type u) [Field k] (H : ℕ → Type v)
    [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)] :
    eulerChar k 1 H = (Module.finrank k (H 0) : ℤ) - (Module.finrank k (H 1) : ℤ) := by
  simp [eulerChar, Finset.sum_range_succ, sub_eq_add_neg]

/-- At truncation degree `2`, `eulerChar k 2 H` equals `dim_k(H 0) - dim_k(H 1) + dim_k(H 2)`. -/
lemma eulerChar_two (k : Type u) [Field k] (H : ℕ → Type v)
    [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)] :
    eulerChar k 2 H =
      (Module.finrank k (H 0) : ℤ) - (Module.finrank k (H 1) : ℤ) +
        (Module.finrank k (H 2) : ℤ) := by
  simp [eulerChar, Finset.sum_range_succ, sub_eq_add_neg]

/-- Step recurrence splitting off the degree-`(d + 1)` term of `eulerChar k (d + 1) H`. -/
lemma eulerChar_succ (k : Type u) [Field k] (d : ℕ) (H : ℕ → Type v)
    [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)] :
    eulerChar k (d + 1) H =
      eulerChar k d H + (-1 : ℤ) ^ (d + 1) * (Module.finrank k (H (d + 1)) : ℤ) :=
  Finset.sum_range_succ _ (d + 1)

/-- Bounded cohomology up to degree `d` implies finite-dimensionality in every degree `i : ℕ`. -/
lemma IsBoundedCohomology.finite_all {k : Type u} [Field k] {d : ℕ} {H : ℕ → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)]
    (hH : IsBoundedCohomology k d H) (i : ℕ) :
    Module.Finite k (H i) := by
  by_cases hi : i ≤ d
  · exact hH.finite_le i hi
  · have := hH.vanishing_gt i (lt_of_not_ge hi)
    infer_instance

/-- Above the bound `d`, every cohomology piece of a bounded family has dimension zero. -/
theorem finrank_cohomology_eq_zero_of_gt {k : Type u} [Field k] {d : ℕ} {H : ℕ → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)]
    (hH : IsBoundedCohomology k d H) {i : ℕ} (hi : d < i) :
    Module.finrank k (H i) = 0 := by
  have := hH.vanishing_gt i hi
  exact Module.finrank_zero_of_subsingleton

/-- Increasing the truncation degree past `d` does not change `eulerChar` for a `d`-bounded
family. -/
lemma eulerChar_eq_of_le {k : Type u} [Field k] {d d' : ℕ} {H : ℕ → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)]
    (hH : IsBoundedCohomology k d H) (hdd' : d ≤ d') :
    eulerChar k d' H = eulerChar k d H := by
  induction d', hdd' using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [eulerChar_succ, finrank_cohomology_eq_zero_of_gt hH (Nat.lt_succ_of_le hm)]
    simp [ih]

/-- Boundedness of cohomology is monotone in the upper degree bound `d`. -/
lemma IsBoundedCohomology.mono {k : Type u} [Field k] {d d' : ℕ} {H : ℕ → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)]
    (hH : IsBoundedCohomology k d H) (hdd' : d ≤ d') :
    IsBoundedCohomology k d' H where
  finite_le i _ := hH.finite_all i
  vanishing_gt i hi := hH.vanishing_gt i (lt_of_le_of_lt hdd' hi)

end BoundedCohomology

/-! ### Long Exact Cohomology Sequences and Euler Characteristic Additivity -/

section LongExactSeq

/-- A long exact cohomology sequence `0 → H₁ 0 → H₂ 0 → H₃ 0 → H₁ 1 → ⋯` of `k`-vector
spaces. -/
structure LongExactCohomologySeq (k : Type u) [Field k]
    (H₁ H₂ H₃ : ℕ → Type v)
    [∀ i, AddCommGroup (H₁ i)] [∀ i, Module k (H₁ i)]
    [∀ i, AddCommGroup (H₂ i)] [∀ i, Module k (H₂ i)]
    [∀ i, AddCommGroup (H₃ i)] [∀ i, Module k (H₃ i)] where
  /-- The maps `H₁ i → H₂ i`. -/
  f : ∀ i : ℕ, H₁ i →ₗ[k] H₂ i
  /-- The maps `H₂ i → H₃ i`. -/
  g : ∀ i : ℕ, H₂ i →ₗ[k] H₃ i
  /-- The connecting maps `H₃ i → H₁ (i + 1)`. -/
  δ : ∀ i : ℕ, H₃ i →ₗ[k] H₁ (i + 1)
  /-- Exactness at `H₁ 0`: `f 0` is injective. -/
  exact_zero : Function.Injective (f 0)
  /-- Exactness at `H₂ i`. -/
  exact_f_g : ∀ i : ℕ, Function.Exact (f i) (g i)
  /-- Exactness at `H₃ i`. -/
  exact_g_δ : ∀ i : ℕ, Function.Exact (g i) (δ i)
  /-- Exactness at `H₁ (i + 1)`. -/
  exact_δ_f : ∀ i : ℕ, Function.Exact (δ i) (f (i + 1))

private lemma finrank_eq_finrank_ker_add_finrank_range_int {k : Type u} [Field k]
    {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    [Module.Finite k V₁] (φ : V₁ →ₗ[k] V₂) :
    (Module.finrank k V₁ : ℤ) =
      (Module.finrank k (LinearMap.ker φ) : ℤ) + (Module.finrank k (LinearMap.range φ) : ℤ) := by
  have h := LinearMap.finrank_range_add_finrank_ker φ
  omega

/-- Degree-`0` alternating dimension sum along a long exact sequence equals `dim_k(range (δ 0))`. -/
lemma longExact_altSum_zero {k : Type u} [Field k] {H₁ H₂ H₃ : ℕ → Type v}
    [∀ i, AddCommGroup (H₁ i)] [∀ i, Module k (H₁ i)]
    [∀ i, AddCommGroup (H₂ i)] [∀ i, Module k (H₂ i)]
    [∀ i, AddCommGroup (H₃ i)] [∀ i, Module k (H₃ i)]
    (les : LongExactCohomologySeq k H₁ H₂ H₃)
    [Module.Finite k (H₂ 0)] [Module.Finite k (H₃ 0)] :
    (Module.finrank k (H₁ 0) : ℤ) - (Module.finrank k (H₂ 0) : ℤ) +
        (Module.finrank k (H₃ 0) : ℤ) =
      (Module.finrank k (LinearMap.range (les.δ 0)) : ℤ) := by
  have hf : (Module.finrank k (H₁ 0) : ℤ) =
      (Module.finrank k (LinearMap.ker (les.g 0)) : ℤ) := by
    rw [LinearMap.exact_iff.mp (les.exact_f_g 0), LinearMap.finrank_range_of_inj les.exact_zero]
  have hg := finrank_eq_finrank_ker_add_finrank_range_int (les.g 0)
  have hδ := finrank_eq_finrank_ker_add_finrank_range_int (les.δ 0)
  have hkg : Module.finrank k (LinearMap.ker (les.δ 0)) =
      Module.finrank k (LinearMap.range (les.g 0)) := by
    rw [LinearMap.exact_iff.mp (les.exact_g_δ 0)]
  linarith

/-- Degree-`(n + 1)` alternating dimension sum along a long exact sequence equals
`dim_k(range (δ n)) + dim_k(range (δ (n + 1)))`. -/
lemma longExact_altSum_succ {k : Type u} [Field k] {H₁ H₂ H₃ : ℕ → Type v}
    [∀ i, AddCommGroup (H₁ i)] [∀ i, Module k (H₁ i)]
    [∀ i, AddCommGroup (H₂ i)] [∀ i, Module k (H₂ i)]
    [∀ i, AddCommGroup (H₃ i)] [∀ i, Module k (H₃ i)]
    (les : LongExactCohomologySeq k H₁ H₂ H₃) (n : ℕ)
    [Module.Finite k (H₁ (n + 1))] [Module.Finite k (H₂ (n + 1))]
    [Module.Finite k (H₃ (n + 1))] :
    (Module.finrank k (H₁ (n + 1)) : ℤ) - (Module.finrank k (H₂ (n + 1)) : ℤ) +
        (Module.finrank k (H₃ (n + 1)) : ℤ) =
      (Module.finrank k (LinearMap.range (les.δ n)) : ℤ) +
        (Module.finrank k (LinearMap.range (les.δ (n + 1))) : ℤ) := by
  have hf := finrank_eq_finrank_ker_add_finrank_range_int (les.f (n + 1))
  have hg := finrank_eq_finrank_ker_add_finrank_range_int (les.g (n + 1))
  have hδ := finrank_eq_finrank_ker_add_finrank_range_int (les.δ (n + 1))
  have hk₁ : Module.finrank k (LinearMap.ker (les.f (n + 1))) =
      Module.finrank k (LinearMap.range (les.δ n)) := by
    rw [LinearMap.exact_iff.mp (les.exact_δ_f n)]
  have hk₂ : Module.finrank k (LinearMap.ker (les.g (n + 1))) =
      Module.finrank k (LinearMap.range (les.f (n + 1))) := by
    rw [LinearMap.exact_iff.mp (les.exact_f_g (n + 1))]
  have hk₃ : Module.finrank k (LinearMap.ker (les.δ (n + 1))) =
      Module.finrank k (LinearMap.range (les.g (n + 1))) := by
    rw [LinearMap.exact_iff.mp (les.exact_g_δ (n + 1))]
  linarith

/-- Telescoping identity for truncated Euler characteristics along a long exact sequence up to
degree `d`: `χ_{≤ d}(H₁) - χ_{≤ d}(H₂) + χ_{≤ d}(H₃) = (-1)^d dim_k(range (δ d))`. -/
lemma longExact_sum_altSum {k : Type u} [Field k] {H₁ H₂ H₃ : ℕ → Type v}
    [∀ i, AddCommGroup (H₁ i)] [∀ i, Module k (H₁ i)]
    [∀ i, AddCommGroup (H₂ i)] [∀ i, Module k (H₂ i)]
    [∀ i, AddCommGroup (H₃ i)] [∀ i, Module k (H₃ i)]
    (les : LongExactCohomologySeq k H₁ H₂ H₃) (d : ℕ)
    (h₁ : ∀ i ≤ d, Module.Finite k (H₁ i))
    (h₂ : ∀ i ≤ d, Module.Finite k (H₂ i))
    (h₃ : ∀ i ≤ d, Module.Finite k (H₃ i)) :
    eulerChar k d H₁ - eulerChar k d H₂ + eulerChar k d H₃ =
      (-1 : ℤ) ^ d * (Module.finrank k (LinearMap.range (les.δ d)) : ℤ) := by
  induction d with
  | zero =>
    have := h₂ 0 (le_refl 0)
    have := h₃ 0 (le_refl 0)
    simpa [eulerChar_zero] using longExact_altSum_zero les
  | succ m ih =>
    have ih' := ih
      (fun i hi ↦ h₁ i (Nat.le_succ_of_le hi))
      (fun i hi ↦ h₂ i (Nat.le_succ_of_le hi))
      (fun i hi ↦ h₃ i (Nat.le_succ_of_le hi))
    have := h₁ (m + 1) (le_refl (m + 1))
    have := h₂ (m + 1) (le_refl (m + 1))
    have := h₃ (m + 1) (le_refl (m + 1))
    have hstep := longExact_altSum_succ les m
    rw [eulerChar_succ, eulerChar_succ, eulerChar_succ]
    have hpow : (-1 : ℤ) ^ (m + 1) = -(-1 : ℤ) ^ m := by ring
    calc
      (eulerChar k m H₁ + (-1 : ℤ) ^ (m + 1) * (Module.finrank k (H₁ (m + 1)) : ℤ)) -
          (eulerChar k m H₂ + (-1 : ℤ) ^ (m + 1) * (Module.finrank k (H₂ (m + 1)) : ℤ)) +
          (eulerChar k m H₃ + (-1 : ℤ) ^ (m + 1) * (Module.finrank k (H₃ (m + 1)) : ℤ))
        = (eulerChar k m H₁ - eulerChar k m H₂ + eulerChar k m H₃) +
            (-1 : ℤ) ^ (m + 1) * ((Module.finrank k (H₁ (m + 1)) : ℤ) -
              (Module.finrank k (H₂ (m + 1)) : ℤ) + (Module.finrank k (H₃ (m + 1)) : ℤ)) := by
          ring
      _ = (-1 : ℤ) ^ m * (Module.finrank k (LinearMap.range (les.δ m)) : ℤ) +
            (-1 : ℤ) ^ (m + 1) * ((Module.finrank k (LinearMap.range (les.δ m)) : ℤ) +
              (Module.finrank k (LinearMap.range (les.δ (m + 1))) : ℤ)) := by
          rw [ih', hstep]
      _ = (-1 : ℤ) ^ (m + 1) * (Module.finrank k (LinearMap.range (les.δ (m + 1))) : ℤ) := by
          rw [hpow]; ring

/-- **Additivity of the truncated Euler characteristic along a long exact sequence.**
If `H₁, H₂, H₃` are all bounded up to degree `d`, then
`eulerChar k d H₂ = eulerChar k d H₁ + eulerChar k d H₃`. -/
theorem eulerChar_add_of_longExactSeq {k : Type u} [Field k] {d : ℕ} {H₁ H₂ H₃ : ℕ → Type v}
    [∀ i, AddCommGroup (H₁ i)] [∀ i, Module k (H₁ i)]
    [∀ i, AddCommGroup (H₂ i)] [∀ i, Module k (H₂ i)]
    [∀ i, AddCommGroup (H₃ i)] [∀ i, Module k (H₃ i)]
    (les : LongExactCohomologySeq k H₁ H₂ H₃)
    (h₁ : IsBoundedCohomology k d H₁)
    (h₂ : IsBoundedCohomology k d H₂)
    (h₃ : IsBoundedCohomology k d H₃) :
    eulerChar k d H₂ = eulerChar k d H₁ + eulerChar k d H₃ := by
  have hsum := longExact_sum_altSum les d h₁.finite_le h₂.finite_le h₃.finite_le
  have hsub : Subsingleton (H₁ (d + 1)) := h₁.vanishing_gt (d + 1) (Nat.lt_succ_self d)
  have hvan : Module.finrank k (LinearMap.range (les.δ d)) = 0 := by
    have : Subsingleton (LinearMap.range (les.δ d)) := inferInstance
    exact Module.finrank_zero_of_subsingleton
  rw [hvan, Nat.cast_zero, mul_zero] at hsum
  linarith

/-- **Additivity of the truncated Euler characteristic with independent bounds.** If `H₁, H₂, H₃`
have bounded cohomology up to degrees `d₁, d₂, d₃ ≤ d` respectively, then
`eulerChar k d₂ H₂ = eulerChar k d₁ H₁ + eulerChar k d₃ H₃`. -/
theorem eulerChar_add_of_longExactSeq_of_le {k : Type u} [Field k] {d d₁ d₂ d₃ : ℕ}
    {H₁ H₂ H₃ : ℕ → Type v}
    [∀ i, AddCommGroup (H₁ i)] [∀ i, Module k (H₁ i)]
    [∀ i, AddCommGroup (H₂ i)] [∀ i, Module k (H₂ i)]
    [∀ i, AddCommGroup (H₃ i)] [∀ i, Module k (H₃ i)]
    (les : LongExactCohomologySeq k H₁ H₂ H₃)
    (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d) (hd₃ : d₃ ≤ d)
    (h₁ : IsBoundedCohomology k d₁ H₁)
    (h₂ : IsBoundedCohomology k d₂ H₂)
    (h₃ : IsBoundedCohomology k d₃ H₃) :
    eulerChar k d₂ H₂ = eulerChar k d₁ H₁ + eulerChar k d₃ H₃ := by
  rw [← eulerChar_eq_of_le h₁ hd₁, ← eulerChar_eq_of_le h₂ hd₂,
    ← eulerChar_eq_of_le h₃ hd₃]
  exact eulerChar_add_of_longExactSeq les (h₁.mono hd₁) (h₂.mono hd₂) (h₃.mono hd₃)

/-- If `H₃ i` vanishes (is a subsingleton), then `les.f i : H₁ i →ₗ[k] H₂ i` is surjective. -/
lemma LongExactCohomologySeq.f_surjective_of_subsingleton {k : Type u} [Field k]
    {H₁ H₂ H₃ : ℕ → Type v}
    [∀ i, AddCommGroup (H₁ i)] [∀ i, Module k (H₁ i)]
    [∀ i, AddCommGroup (H₂ i)] [∀ i, Module k (H₂ i)]
    [∀ i, AddCommGroup (H₃ i)] [∀ i, Module k (H₃ i)]
    (les : LongExactCohomologySeq k H₁ H₂ H₃) {i : ℕ} [Subsingleton (H₃ i)] :
    Function.Surjective (les.f i) := by
  intro y
  exact (les.exact_f_g i y).mp (Subsingleton.elim (les.g i y) 0)

/-- If `H₁ (i + 1)` vanishes (is a subsingleton), then `les.g i : H₂ i →ₗ[k] H₃ i` is
surjective. -/
lemma LongExactCohomologySeq.g_surjective_of_subsingleton {k : Type u} [Field k]
    {H₁ H₂ H₃ : ℕ → Type v}
    [∀ i, AddCommGroup (H₁ i)] [∀ i, Module k (H₁ i)]
    [∀ i, AddCommGroup (H₂ i)] [∀ i, Module k (H₂ i)]
    [∀ i, AddCommGroup (H₃ i)] [∀ i, Module k (H₃ i)]
    (les : LongExactCohomologySeq k H₁ H₂ H₃) {i : ℕ} [Subsingleton (H₁ (i + 1))] :
    Function.Surjective (les.g i) := by
  intro z
  exact (les.exact_g_δ i z).mp (Subsingleton.elim (les.δ i z) 0)

end LongExactSeq

/-! ### Bounded Cochain Complex Euler Conservation -/

section CochainEulerChar

private lemma finrank_cohomology_int {k : Type u} [Field k]
    {V : ℕ → Type v} [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
    [∀ n, Module.Finite k (V n)]
    (d : ∀ n : ℕ, V n →ₗ[k] V (n + 1))
    (hd : ∀ n : ℕ, (d (n + 1)).comp (d n) = 0) (n : ℕ) :
    (Module.finrank k (TauCeti.ModuleCochain.Cohomology d hd n) : ℤ) =
      (Module.finrank k (V n) : ℤ) - (Module.finrank k (LinearMap.range (d n)) : ℤ) -
        (Module.finrank k (TauCeti.ModuleCochain.coboundaries d n) : ℤ) := by
  have hquot :
      Module.finrank k (TauCeti.ModuleCochain.Cohomology d hd n) +
        Module.finrank k (TauCeti.ModuleCochain.coboundariesSub d hd n) =
      Module.finrank k (TauCeti.ModuleCochain.cocycles d n) :=
    Submodule.finrank_quotient_add_finrank (TauCeti.ModuleCochain.coboundariesSub d hd n)
  have hcob :
      Module.finrank k (TauCeti.ModuleCochain.coboundariesSub d hd n) =
        Module.finrank k (TauCeti.ModuleCochain.coboundaries d n) := by
    rw [TauCeti.ModuleCochain.coboundariesSub_def]
    exact LinearMap.finrank_range_of_inj
      (Submodule.inclusion_injective (TauCeti.ModuleCochain.coboundaries_le_cocycles d hd n))
  have hcoc :
      Module.finrank k (TauCeti.ModuleCochain.cocycles d n) =
        Module.finrank k (LinearMap.ker (d n)) := by
    rw [TauCeti.ModuleCochain.cocycles_def]
  have hrn := LinearMap.finrank_range_add_finrank_ker (d n)
  omega

private lemma eulerChar_cohomology_telescope {k : Type u} [Field k]
    {V : ℕ → Type v} [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
    [∀ n, Module.Finite k (V n)]
    (d : ∀ n : ℕ, V n →ₗ[k] V (n + 1))
    (hd : ∀ n : ℕ, (d (n + 1)).comp (d n) = 0) (r : ℕ) :
    eulerChar k r (TauCeti.ModuleCochain.Cohomology d hd) =
      eulerChar k r V - (-1 : ℤ) ^ r * (Module.finrank k (LinearMap.range (d r)) : ℤ) := by
  induction r with
  | zero =>
    have h0 := finrank_cohomology_int d hd 0
    rw [TauCeti.ModuleCochain.coboundaries_zero, finrank_bot] at h0
    simp only [eulerChar_zero, pow_zero, one_mul]
    omega
  | succ r ih =>
    have hr := finrank_cohomology_int d hd (r + 1)
    rw [TauCeti.ModuleCochain.coboundaries_succ] at hr
    rw [eulerChar_succ, eulerChar_succ, ih, hr]
    have hpow : (-1 : ℤ) ^ (r + 1) = -(-1 : ℤ) ^ r := by ring
    rw [hpow]
    ring

/-- **Bounded Cochain Complex Euler Conservation**: for any `ℕ`-indexed cochain complex `(V, d)`
over a field `k` with `d (n + 1) ∘ d n = 0`, finite-dimensional degreewise spaces `V n`, and
vanishing differential `d m = 0` at degree `m`, the truncated Euler characteristic of cohomology
`TauCeti.ModuleCochain.Cohomology d hd` up to degree `m` equals that of `V`. -/
theorem eulerChar_cohomology_eq {k : Type u} [Field k] (m : ℕ)
    {V : ℕ → Type v} [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
    [∀ n, Module.Finite k (V n)]
    (d : ∀ n : ℕ, V n →ₗ[k] V (n + 1))
    (hd : ∀ n : ℕ, (d (n + 1)).comp (d n) = 0)
    (hbound : d m = 0) :
    eulerChar k m (TauCeti.ModuleCochain.Cohomology d hd) = eulerChar k m V := by
  rw [eulerChar_cohomology_telescope d hd m, hbound, LinearMap.range_zero, finrank_bot]
  simp

end CochainEulerChar

/-! ### Nondegenerate Dual-Equivalence Bilinear Pairings -/

section DualPairing

/-- For finite-dimensional `k`-vector spaces `V₁, V₂` with an equivalence
`e : V₁ ≃ₗ[k] Module.Dual k V₂`, a bilinear pairing `B : V₁ →ₗ[k] V₂ →ₗ[k] k` is left
nondegenerate (`B.SeparatingLeft`) if and only if it is nondegenerate (`B.Nondegenerate`). -/
lemma pairing_left_nondegenerate_iff_of_equiv_dual {k : Type u} [Field k]
    {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    [Module.Finite k V₁] [Module.Finite k V₂]
    (e : V₁ ≃ₗ[k] Module.Dual k V₂) (B : V₁ →ₗ[k] V₂ →ₗ[k] k) :
    B.SeparatingLeft ↔ B.Nondegenerate := by
  refine ⟨fun hL ↦ ⟨hL, ?_⟩, fun h ↦ h.1⟩
  have hinj : Function.Injective B :=
    LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hL)
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq).mp hinj
  intro y hy
  refine (Module.forall_dual_apply_eq_zero_iff k y).mp fun φ ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj φ
  exact hy x

/-- For finite-dimensional `k`-vector spaces `V₁, V₂` with an equivalence
`e : V₁ ≃ₗ[k] Module.Dual k V₂`, a bilinear pairing `B : V₁ →ₗ[k] V₂ →ₗ[k] k` is right
nondegenerate (`B.SeparatingRight`) if and only if it is nondegenerate (`B.Nondegenerate`). -/
lemma pairing_right_nondegenerate_iff_of_equiv_dual {k : Type u} [Field k]
    {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    [Module.Finite k V₁] [Module.Finite k V₂]
    (e : V₁ ≃ₗ[k] Module.Dual k V₂) (B : V₁ →ₗ[k] V₂ →ₗ[k] k) :
    B.SeparatingRight ↔ B.Nondegenerate := by
  refine ⟨fun hR ↦ ⟨?_, hR⟩, fun h ↦ h.2⟩
  have hfin : Module.finrank k V₂ = Module.finrank k (Module.Dual k V₁) := by
    rw [Subspace.dual_finrank_eq, e.finrank_eq, Subspace.dual_finrank_eq]
  have hinj : Function.Injective B.flip :=
    LinearMap.ker_eq_bot.mp
      (LinearMap.separatingLeft_iff_ker_eq_bot.mp (LinearMap.flip_separatingLeft.mpr hR))
  have hsurj : Function.Surjective B.flip :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  intro x hx
  refine (Module.forall_dual_apply_eq_zero_iff k x).mp fun ψ ↦ ?_
  obtain ⟨y, rfl⟩ := hsurj ψ
  exact hx y

end DualPairing

/-! ### Non-Vacuity Witness -/

section Witness

private def witnessH1 : ℕ → Type
  | 0 => ℚ
  | 1 => ℚ × ℚ
  | _ => PUnit

private def witnessH2 : ℕ → Type
  | 0 => ℚ × ℚ
  | 1 => ℚ
  | _ => PUnit

private def witnessH3 : ℕ → Type
  | 0 => ℚ × ℚ
  | 1 => PUnit
  | _ => PUnit

private instance instWitnessH1AddCommGroup (i : ℕ) : AddCommGroup (witnessH1 i) :=
  match i with
  | 0 => inferInstanceAs (AddCommGroup ℚ)
  | 1 => inferInstanceAs (AddCommGroup (ℚ × ℚ))
  | _ + 2 => inferInstanceAs (AddCommGroup PUnit)

private instance instWitnessH1Module (i : ℕ) : Module ℚ (witnessH1 i) :=
  match i with
  | 0 => inferInstanceAs (Module ℚ ℚ)
  | 1 => inferInstanceAs (Module ℚ (ℚ × ℚ))
  | _ + 2 => inferInstanceAs (Module ℚ PUnit)

private instance instWitnessH2AddCommGroup (i : ℕ) : AddCommGroup (witnessH2 i) :=
  match i with
  | 0 => inferInstanceAs (AddCommGroup (ℚ × ℚ))
  | 1 => inferInstanceAs (AddCommGroup ℚ)
  | _ + 2 => inferInstanceAs (AddCommGroup PUnit)

private instance instWitnessH2Module (i : ℕ) : Module ℚ (witnessH2 i) :=
  match i with
  | 0 => inferInstanceAs (Module ℚ (ℚ × ℚ))
  | 1 => inferInstanceAs (Module ℚ ℚ)
  | _ + 2 => inferInstanceAs (Module ℚ PUnit)

private instance instWitnessH3AddCommGroup (i : ℕ) : AddCommGroup (witnessH3 i) :=
  match i with
  | 0 => inferInstanceAs (AddCommGroup (ℚ × ℚ))
  | 1 => inferInstanceAs (AddCommGroup PUnit)
  | _ + 2 => inferInstanceAs (AddCommGroup PUnit)

private instance instWitnessH3Module (i : ℕ) : Module ℚ (witnessH3 i) :=
  match i with
  | 0 => inferInstanceAs (Module ℚ (ℚ × ℚ))
  | 1 => inferInstanceAs (Module ℚ PUnit)
  | _ + 2 => inferInstanceAs (Module ℚ PUnit)

/-- Non-degenerate boundedness and long-exact additivity witness:
`0 → ℚ → ℚ × ℚ → ℚ × ℚ → ℚ × ℚ → ℚ → 0` (exact at every term with nontrivial `δ 0`),
giving `χ_{≤ 1}(H₂) = 2 - 1 = 1`, `χ_{≤ 1}(H₁) = 1 - 2 = -1`, `χ_{≤ 1}(H₃) = 2 - 0 = 2`,
while `χ_{≤ 0}` fails additivity because `range (δ 0)` has dimension `1`. -/
example :
    IsBoundedCohomology ℚ 1 witnessH1 ∧
      IsBoundedCohomology ℚ 1 witnessH2 ∧
      IsBoundedCohomology ℚ 1 witnessH3 ∧
      eulerChar ℚ 1 witnessH2 = eulerChar ℚ 1 witnessH1 + eulerChar ℚ 1 witnessH3 ∧
      eulerChar ℚ 0 witnessH2 ≠ eulerChar ℚ 0 witnessH1 + eulerChar ℚ 0 witnessH3 := by
  let f : ∀ i : ℕ, witnessH1 i →ₗ[ℚ] witnessH2 i
    | 0 => LinearMap.inl ℚ ℚ ℚ
    | 1 => LinearMap.snd ℚ ℚ ℚ
    | _ + 2 => 0
  let g : ∀ i : ℕ, witnessH2 i →ₗ[ℚ] witnessH3 i
    | 0 => (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)
    | 1 => 0
    | _ + 2 => 0
  let δ : ∀ i : ℕ, witnessH3 i →ₗ[ℚ] witnessH1 (i + 1)
    | 0 => (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)
    | 1 => 0
    | _ + 2 => 0
  let les : LongExactCohomologySeq ℚ witnessH1 witnessH2 witnessH3 :=
    { f := f
      g := g
      δ := δ
      exact_zero := fun _ _ h ↦ congrArg Prod.fst h
      exact_f_g := fun i ↦ by
        match i with
        | 0 =>
          rintro ⟨a, b⟩
          refine ⟨fun h ↦ ⟨a, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
          · have hb : b = 0 := congrArg Prod.fst h
            subst hb; rfl
          · rw [← hc]; rfl
        | 1 =>
          intro y
          exact ⟨fun _ ↦ ⟨(0, y), rfl⟩, fun _ ↦ rfl⟩
        | _ + 2 =>
          rintro ⟨⟩
          exact ⟨fun _ ↦ ⟨PUnit.unit, rfl⟩, fun _ ↦ rfl⟩
      exact_g_δ := fun i ↦ by
        match i with
        | 0 =>
          rintro ⟨a, b⟩
          refine ⟨fun h ↦ ⟨(0, a), ?_⟩, fun ⟨⟨c, d⟩, hc⟩ ↦ ?_⟩
          · have hb : b = 0 := congrArg Prod.fst h
            subst hb; rfl
          · rw [← hc]; rfl
        | 1 =>
          rintro ⟨⟩
          exact ⟨fun _ ↦ ⟨(0 : ℚ), rfl⟩, fun _ ↦ rfl⟩
        | _ + 2 =>
          rintro ⟨⟩
          exact ⟨fun _ ↦ ⟨PUnit.unit, rfl⟩, fun _ ↦ rfl⟩
      exact_δ_f := fun i ↦ by
        match i with
        | 0 =>
          rintro ⟨a, b⟩
          refine ⟨fun h ↦ ⟨(0, a), ?_⟩, fun ⟨⟨c, d⟩, hc⟩ ↦ ?_⟩
          · change b = 0 at h
            subst h; rfl
          · rw [← hc]; rfl
        | 1 =>
          rintro ⟨⟩
          exact ⟨fun _ ↦ ⟨PUnit.unit, rfl⟩, fun _ ↦ rfl⟩
        | _ + 2 =>
          rintro ⟨⟩
          exact ⟨fun _ ↦ ⟨PUnit.unit, rfl⟩, fun _ ↦ rfl⟩ }
  have hb₁ : IsBoundedCohomology ℚ 1 witnessH1 :=
    { finite_le := fun i hi ↦ by
        match i with
        | 0 => exact inferInstanceAs (Module.Finite ℚ ℚ)
        | 1 => exact inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))
        | _ + 2 => omega
      vanishing_gt := fun i hi ↦ by
        match i with
        | 0 | 1 => omega
        | _ + 2 => exact inferInstanceAs (Subsingleton PUnit) }
  have hb₂ : IsBoundedCohomology ℚ 1 witnessH2 :=
    { finite_le := fun i hi ↦ by
        match i with
        | 0 => exact inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))
        | 1 => exact inferInstanceAs (Module.Finite ℚ ℚ)
        | _ + 2 => omega
      vanishing_gt := fun i hi ↦ by
        match i with
        | 0 | 1 => omega
        | _ + 2 => exact inferInstanceAs (Subsingleton PUnit) }
  have hb₃ : IsBoundedCohomology ℚ 1 witnessH3 :=
    { finite_le := fun i hi ↦ by
        match i with
        | 0 => exact inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))
        | 1 => exact inferInstanceAs (Module.Finite ℚ PUnit)
        | _ + 2 => omega
      vanishing_gt := fun i hi ↦ by
        match i with
        | 0 | 1 => omega
        | _ + 2 => exact inferInstanceAs (Subsingleton PUnit) }
  refine ⟨hb₁, hb₂, hb₃, eulerChar_add_of_longExactSeq les hb₁ hb₂ hb₃, ?_⟩
  have hd0₁ : Module.finrank ℚ (witnessH1 0) = 1 := Module.finrank_self ℚ
  have hd0₂ : Module.finrank ℚ (witnessH2 0) = 2 := by
    change Module.finrank ℚ (ℚ × ℚ) = 2
    rw [Module.finrank_prod, Module.finrank_self]
  have hd0₃ : Module.finrank ℚ (witnessH3 0) = 2 := by
    change Module.finrank ℚ (ℚ × ℚ) = 2
    rw [Module.finrank_prod, Module.finrank_self]
  simp only [eulerChar_zero, hd0₁, hd0₂, hd0₃]
  omega

/-- Non-vacuity check for `pairing_left_nondegenerate_iff_of_equiv_dual` and
`pairing_right_nondegenerate_iff_of_equiv_dual` on `ℚ`. -/
example :
    let B : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ := LinearMap.mul ℚ ℚ
    B.Nondegenerate := by
  intro B
  let e : ℚ ≃ₗ[ℚ] Module.Dual ℚ ℚ :=
    LinearEquiv.ofLinearMap B
      { toFun := fun φ ↦ φ 1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by
        change φ 1 * x = φ x
        have h : φ (x • (1 : ℚ)) = x • φ 1 := φ.map_smul x 1
        simpa [smul_eq_mul, mul_comm] using h.symm)
      (LinearMap.ext fun x ↦ by simp [B])
  exact (pairing_left_nondegenerate_iff_of_equiv_dual e B).mp fun x hx ↦ by
    simpa [B] using hx 1

/-- Non-degenerate witness for `eulerChar_cohomology_eq` on `0 → ℚ × ℚ → ℚ → 0` with nontrivial
differential `d 0 = snd` and `d 1 = 0`. -/
example :
    ∃ (d : ∀ n : ℕ, witnessH2 n →ₗ[ℚ] witnessH2 (n + 1))
      (hd : ∀ n : ℕ, (d (n + 1)).comp (d n) = 0),
      d 0 ≠ 0 ∧ d 1 = 0 ∧
        eulerChar ℚ 1 (TauCeti.ModuleCochain.Cohomology d hd) = eulerChar ℚ 1 witnessH2 := by
  have : ∀ n, Module.Finite ℚ (witnessH2 n) := fun n ↦ by
    match n with
    | 0 => exact inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))
    | 1 => exact inferInstanceAs (Module.Finite ℚ ℚ)
    | _ + 2 => exact inferInstanceAs (Module.Finite ℚ PUnit)
  let d : ∀ n : ℕ, witnessH2 n →ₗ[ℚ] witnessH2 (n + 1)
    | 0 => LinearMap.snd ℚ ℚ ℚ
    | _ + 1 => 0
  have hd : ∀ n : ℕ, (d (n + 1)).comp (d n) = 0 := fun _ ↦ LinearMap.zero_comp _
  refine ⟨d, hd, ?_, rfl, eulerChar_cohomology_eq 1 d hd rfl⟩
  intro h0
  have h := LinearMap.congr_fun h0 ((0 : ℚ), (1 : ℚ))
  change (1 : ℚ) = 0 at h
  exact one_ne_zero h

end Witness

end PaperLib.Algebra.Homology
