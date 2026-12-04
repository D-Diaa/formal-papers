module

public import PaperLib.Combinatorics.Enumerative.TypeBPartition.Extension
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangular Recurrence and Type-$B$ Falling Factorial Basis for $S^B(n, k)$

This module establishes the boundary identities and triangular recurrence for the type-$B$
Stirling numbers of the second kind $S^B(n, k)$ via the restriction-extension bijection on
`Combinatorics.TypeBPartition`, introduces the type-$B$ falling factorial polynomials
$(X)^B_k = \prod_{i=0}^{k-1} (X - (2i + 1))$ and scalars $(x)^B_k$, proves their scaling
relation with the classical falling factorial, and derives the monomial basis expansion
$X^n = \sum_{k=0}^{n} S^B(n, k) (X)^B_k$ (following Dowling, Reiner, Benoumhani, Wang, and
Bagno–Garber) under standard Lean axioms.

## Main declarations

- `Combinatorics.TypeBPartition.stirlingB_zero_right`,
  `Combinatorics.TypeBPartition.stirlingB_succ_succ`,
  `Combinatorics.TypeBPartition.stirlingB_self`,
  `Combinatorics.TypeBPartition.stirlingB_rec`: boundary evaluations and triangular recurrence
  $S^B(n + 1, k + 1) = S^B(n, k) + (2k + 3) S^B(n, k + 1)$.
- `Combinatorics.TypeBPartition.descPochhammerB`,
  `Combinatorics.TypeBPartition.descFactorialB`: polynomial and scalar type-$B$ falling
  factorials, monicity, degree, ring-homomorphism naturality, and shift identity
  $(X - 1) (X - 2)^B_k = (X)^B_{k + 1}$.
- `Combinatorics.TypeBPartition.two_pow_mul_descPochhammer_half_sub_one`,
  `Combinatorics.TypeBPartition.descPochhammer_eval_half_sub_one`: scaling relation between
  classical and type-$B$ falling factorials over fields of characteristic zero.
- `Combinatorics.TypeBPartition.X_pow_eq_sum_stirlingB_descPochhammerB`,
  `Combinatorics.TypeBPartition.pow_eq_sum_stirlingB_descFactorialB`: monomial expansion in the
  type-$B$ falling factorial basis, together with small-index evaluations and concrete witness
  `Combinatorics.TypeBPartition.stirlingB_witness_three`.
-/

public section

open scoped BigOperators Finset
open Polynomial

namespace Combinatorics

namespace TypeBPartition

/-! ### Boundary identities and triangular recurrence for $S^B(n, k)$ -/

section StirlingRecurrence

/-- Boundary evaluation $S^B(n, 0) = 1$ for every $n \in \mathbb{N}$: the unique type-$B$
partition with zero non-zero blocks places all of $[\pm n]$ into the zero block. -/
@[simp, grind =] theorem stirlingB_zero_right (n : ℕ) : stirlingB n 0 = 1 := by
  induction n with
  | zero => exact stirlingB_zero_zero
  | succ n ih =>
    rw [stirlingB_def]
    have hbij : #{P : TypeBPartition (n + 1) | P.numNonZeroBlocks = 0} =
        #{Q : TypeBPartition n | Q.numNonZeroBlocks = 0} := by
      refine Finset.card_bij (fun P _ ↦ restrictPred P) ?_ ?_ ?_
      · intro P hP
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
        have hrec := numNonZeroBlocks_extendChoice (restrictPred P) (extractChoice P)
        rw [extendChoice_extractChoice] at hrec
        cases h : extractChoice P <;> rw [h] at hrec <;> dsimp only at hrec <;> omega
      · intro P₁ hP₁ P₂ hP₂ hres
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP₁ hP₂
        have hc1 : extractChoice P₁ = .toZero := by
          have hrec := numNonZeroBlocks_extendChoice (restrictPred P₁) (extractChoice P₁)
          rw [extendChoice_extractChoice] at hrec
          cases h : extractChoice P₁ with
          | toZero => rfl
          | newSingleton => rw [h] at hrec; dsimp only at hrec; omega
          | toNonZero B =>
            rw [h] at hrec
            have hle : 0 < #(restrictPred P₁).nonZeroBlocks := Finset.card_pos.mpr ⟨B.1, B.2⟩
            rw [card_nonZeroBlocks_eq_two_mul_card_repBlocks, ← numNonZeroBlocks_def] at hle
            dsimp only at hrec
            omega
        have hc2 : extractChoice P₂ = .toZero := by
          have hrec := numNonZeroBlocks_extendChoice (restrictPred P₂) (extractChoice P₂)
          rw [extendChoice_extractChoice] at hrec
          cases h : extractChoice P₂ with
          | toZero => rfl
          | newSingleton => rw [h] at hrec; dsimp only at hrec; omega
          | toNonZero B =>
            rw [h] at hrec
            have hle : 0 < #(restrictPred P₂).nonZeroBlocks := Finset.card_pos.mpr ⟨B.1, B.2⟩
            rw [card_nonZeroBlocks_eq_two_mul_card_repBlocks, ← numNonZeroBlocks_def] at hle
            dsimp only at hrec
            omega
        rw [← extendChoice_extractChoice P₁, ← extendChoice_extractChoice P₂, hc1, hc2, hres]
      · intro Q hQ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
        refine ⟨extendChoice Q .toZero, ?_, restrictPred_extendChoice Q .toZero⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, numNonZeroBlocks_extendChoice]
        exact hQ
    rw [hbij, ← stirlingB_def, ih]

/-- Triangular recurrence for type-$B$ Stirling numbers of the second kind (Dowling, Benoumhani,
Wang):
\[
  S^B(n + 1, k + 1) = S^B(n, k) + (2k + 3)\, S^B(n, k + 1)
\]
for all $n, k \in \mathbb{N}$. -/
theorem stirlingB_succ_succ (n k : ℕ) :
    stirlingB (n + 1) (k + 1) = stirlingB n k + (2 * k + 3) * stirlingB n (k + 1) := by
  classical
  rw [stirlingB_def]
  set S := Finset.univ.filter (fun P : TypeBPartition (n + 1) ↦ P.numNonZeroBlocks = k + 1)
  set S_new := S.filter (fun P ↦ extractChoice P = .newSingleton)
  set S_keep := S.filter (fun P ↦ extractChoice P ≠ .newSingleton)
  have hsplit : #S = #S_new + #S_keep :=
    (Finset.card_filter_add_card_filter_not (s := S)
      (p := fun P ↦ extractChoice P = .newSingleton)).symm
  rw [hsplit]
  have hnew : #S_new = stirlingB n k := by
    rw [stirlingB_def]
    refine Finset.card_bij (fun P _ ↦ restrictPred P) ?_ ?_ ?_
    · intro P hP
      simp only [S_new, S, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      have hrec := numNonZeroBlocks_extendChoice (restrictPred P) (extractChoice P)
      rw [extendChoice_extractChoice, hP.2] at hrec
      dsimp only at hrec
      omega
    · intro P₁ hP₁ P₂ hP₂ hres
      simp only [S_new, S, Finset.mem_filter, Finset.mem_univ, true_and] at hP₁ hP₂
      rw [← extendChoice_extractChoice P₁, ← extendChoice_extractChoice P₂, hP₁.2, hP₂.2, hres]
    · intro Q hQ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      refine ⟨extendChoice Q .newSingleton, ?_, restrictPred_extendChoice Q .newSingleton⟩
      simp only [S_new, S, Finset.mem_filter, Finset.mem_univ, true_and,
        numNonZeroBlocks_extendChoice, hQ, extractChoice_eq_newSingleton_iff,
        part_succ_extendChoice_newSingleton]
  have hkeep : #S_keep = (2 * k + 3) * stirlingB n (k + 1) := by
    set T := Finset.univ.filter (fun Q : TypeBPartition n ↦ Q.numNonZeroBlocks = k + 1)
    have hmaps : ∀ P ∈ S_keep, restrictPred P ∈ T := by
      intro P hP
      simp only [S_keep, S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      have hrec := numNonZeroBlocks_extendChoice (restrictPred P) (extractChoice P)
      rw [extendChoice_extractChoice] at hrec
      cases h : extractChoice P with
      | newSingleton => exact absurd h hP.2
      | toZero => rw [h] at hrec; dsimp only at hrec; omega
      | toNonZero _ => rw [h] at hrec; dsimp only at hrec; omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ Q ∈ T, #{P ∈ S_keep | restrictPred P = Q} = 2 * k + 3 := by
      intro Q hQ
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      have hcard_opt :
          Fintype.card (Option {B : Finset ℤ // B ∈ Q.nonZeroBlocks}) =
            #{P ∈ S_keep | restrictPred P = Q} := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun o _ ↦ match o with
            | none => extendChoice Q .toZero
            | some B => extendChoice Q (.toNonZero B)) ?_ ?_ ?_
        · intro o _
          cases o with
          | none =>
            simp only [S_keep, S, Finset.mem_filter, Finset.mem_univ, true_and,
              numNonZeroBlocks_extendChoice, hQ, restrictPred_extendChoice,
              ne_eq, extractChoice_eq_newSingleton_iff, part_succ_extendChoice_toZero, and_true]
            intro h
            have hmem : -((n : ℤ) + 1) ∈ ({((n : ℤ) + 1)} : Finset ℤ) := by
              rw [← h]; simp
            rw [Finset.mem_singleton] at hmem
            omega
          | some B =>
            simp only [S_keep, S, Finset.mem_filter, Finset.mem_univ, true_and,
              numNonZeroBlocks_extendChoice, hQ, restrictPred_extendChoice,
              ne_eq, extractChoice_eq_newSingleton_iff, part_succ_extendChoice_toNonZero,
              and_true]
            intro h
            obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts ((mem_nonZeroBlocks_iff Q B.1).mp B.2).1
            have hx1 : x ∈ ({((n : ℤ) + 1)} : Finset ℤ) := by
              rw [← h]; exact Finset.mem_insert_of_mem hx
            rw [Finset.mem_singleton] at hx1
            exact succ_notMem_signedRange n
              (hx1 ▸ Q.partition.le ((mem_nonZeroBlocks_iff Q B.1).mp B.2).1 hx)
        · intro o₁ _ o₂ _ h
          cases o₁ <;> cases o₂
          · rfl
          · exfalso; have hc := extendChoice_injective Q h; cases hc
          · exfalso; have hc := extendChoice_injective Q h; cases hc
          · have hc := extendChoice_injective Q h
            cases hc
            rfl
        · intro P hP
          simp only [S_keep, S, Finset.mem_filter, Finset.mem_univ, true_and] at hP
          obtain ⟨⟨-, hne⟩, hres⟩ := hP
          cases hres
          cases hc : extractChoice P with
          | newSingleton => exact absurd hc hne
          | toZero =>
            refine ⟨none, Finset.mem_univ _, ?_⟩
            dsimp only
            rw [← hc]
            exact extendChoice_extractChoice P
          | toNonZero B =>
            refine ⟨some B, Finset.mem_univ _, ?_⟩
            dsimp only
            rw [← hc]
            exact extendChoice_extractChoice P
      rw [← hcard_opt, Fintype.card_option, Fintype.card_coe,
        card_nonZeroBlocks_eq_two_mul_card_repBlocks, ← numNonZeroBlocks_def, hQ]
      omega
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm, ← stirlingB_def]
  rw [hnew, hkeep]

/-- Diagonal identity $S^B(n, n) = 1$ for every $n \in \mathbb{N}$. -/
@[simp, grind =] theorem stirlingB_self (n : ℕ) : stirlingB n n = 1 := by
  induction n with
  | zero => exact stirlingB_zero_zero
  | succ n ih =>
    rw [stirlingB_succ_succ, ih, stirlingB_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero,
      add_zero]

/-- Shifted-index form of the triangular recurrence: for $1 \le n$ and $1 \le k$,
$S^B(n, k) = S^B(n - 1, k - 1) + (2k + 1)\, S^B(n - 1, k)$. -/
theorem stirlingB_rec {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    stirlingB n k = stirlingB (n - 1) (k - 1) + (2 * k + 1) * stirlingB (n - 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one, Nat.succ_sub_one, show 2 * (j + 1) + 1 = 2 * j + 3 by omega]
  exact stirlingB_succ_succ m j

/-- Small-index evaluation $S^B(2, 1) = 4$. -/
theorem stirlingB_two_one : stirlingB 2 1 = 4 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, show (1 : ℕ) = 0 + 1 from rfl, stirlingB_succ_succ,
    stirlingB_zero_right, stirlingB_self]

/-- Small-index evaluation $S^B(3, 1) = 13$. -/
theorem stirlingB_three_one : stirlingB 3 1 = 13 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, show (1 : ℕ) = 0 + 1 from rfl, stirlingB_succ_succ,
    stirlingB_zero_right, stirlingB_two_one]

/-- Small-index evaluation $S^B(3, 2) = 9$. -/
theorem stirlingB_three_two : stirlingB 3 2 = 9 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl, stirlingB_succ_succ,
    stirlingB_two_one, stirlingB_self]

end StirlingRecurrence

/-! ### Type-$B$ falling factorials and the monomial basis expansion -/

section FallingFactorialB

/-- The type-$B$ falling factorial polynomial $(X)^B_k = \prod_{i=0}^{k-1} (X - (2i + 1))$ in
`R[X]` over any ring `R`. -/
noncomputable def descPochhammerB (R : Type*) [Ring R] : ℕ → R[X]
  | 0 => 1
  | k + 1 => descPochhammerB R k * (X - C (2 * (k : R) + 1))

lemma descPochhammerB_def (R : Type*) [Ring R] (k : ℕ) :
    descPochhammerB R k =
      match k with
      | 0 => 1
      | k + 1 => descPochhammerB R k * (X - C (2 * (k : R) + 1)) := by
  cases k <;> rfl

@[simp, grind =] lemma descPochhammerB_zero (R : Type*) [Ring R] :
    descPochhammerB R 0 = 1 := by rfl

lemma descPochhammerB_succ (R : Type*) [Ring R] (k : ℕ) :
    descPochhammerB R (k + 1) = descPochhammerB R k * (X - C (2 * (k : R) + 1)) := by rfl

@[simp, grind =] lemma descPochhammerB_one (R : Type*) [Ring R] :
    descPochhammerB R 1 = X - 1 := by
  simp [descPochhammerB_succ]

/-- Product formula $(X)^B_k = \prod_{i=0}^{k-1} (X - (2i + 1))$ over any commutative ring `R`. -/
theorem descPochhammerB_eq_prod (R : Type*) [CommRing R] (k : ℕ) :
    descPochhammerB R k = ∏ i ∈ Finset.range k, (X - C (2 * (i : R) + 1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [descPochhammerB_succ, ih, Finset.prod_range_succ]

/-- Every type-$B$ falling factorial polynomial `descPochhammerB R k` is monic over any ring
`R`. -/
theorem monic_descPochhammerB (R : Type*) [Ring R] (k : ℕ) :
    (descPochhammerB R k).Monic := by
  induction k with
  | zero => exact monic_one
  | succ k ih =>
    rw [descPochhammerB_succ]
    exact ih.mul (monic_X_sub_C _)

/-- The degree of `descPochhammerB R k` equals `k` over any nontrivial ring `R`. -/
@[simp, grind =] theorem natDegree_descPochhammerB (R : Type*) [Ring R] [Nontrivial R]
    (k : ℕ) : (descPochhammerB R k).natDegree = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammerB_succ, (monic_descPochhammerB R k).natDegree_mul (monic_X_sub_C _),
      ih, natDegree_X_sub_C]

/-- Shift identity $(X - 1) \cdot (X - 2)^B_k = (X)^B_{k + 1}$ over any commutative ring `R`. -/
theorem X_sub_one_mul_descPochhammerB_comp_X_sub_two (R : Type*) [CommRing R] (k : ℕ) :
    (X - 1) * (descPochhammerB R k).comp (X - C (2 : R)) = descPochhammerB R (k + 1) := by
  induction k with
  | zero => simp [descPochhammerB_succ]
  | succ k ih =>
    rw [descPochhammerB_succ, mul_comp, ← mul_assoc, ih, descPochhammerB_succ, sub_comp, X_comp,
      C_comp]
    congr 1
    rw [sub_sub, ← map_add]
    congr 2
    push_cast
    ring

/-- Ring-homomorphism naturality for `descPochhammerB`. -/
@[simp, grind =] theorem descPochhammerB_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (k : ℕ) : (descPochhammerB R k).map f = descPochhammerB S k := by
  induction k with
  | zero => simp
  | succ k ih => simp [descPochhammerB_succ, ih, map_ofNat]

/-- The type-$B$ falling factorial scalar $(x)^B_k = \prod_{i=0}^{k-1} (x - (2i + 1))$ in any
commutative ring `R`. -/
def descFactorialB {R : Type*} [CommRing R] (x : R) (k : ℕ) : R :=
  ∏ i ∈ Finset.range k, (x - (2 * (i : R) + 1))

lemma descFactorialB_def {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    descFactorialB x k = ∏ i ∈ Finset.range k, (x - (2 * (i : R) + 1)) := by rfl

@[simp, grind =] lemma descFactorialB_zero {R : Type*} [CommRing R] (x : R) :
    descFactorialB x 0 = 1 := by
  simp [descFactorialB_def]

lemma descFactorialB_succ {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    descFactorialB x (k + 1) = descFactorialB x k * (x - (2 * (k : R) + 1)) := by
  simp [descFactorialB_def, Finset.prod_range_succ]

@[simp, grind =] lemma descFactorialB_one {R : Type*} [CommRing R] (x : R) :
    descFactorialB x 1 = x - 1 := by
  simp [descFactorialB_succ]

/-- Evaluating `descPochhammerB R k` at `x : R` yields `descFactorialB x k`. -/
@[simp, grind =] theorem eval_descPochhammerB {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    (descPochhammerB R k).eval x = descFactorialB x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammerB_succ, eval_mul, ih, eval_sub, eval_X, eval_C, descFactorialB_succ]

/-- Polynomial scaling relation between classical and type-$B$ falling factorials over any field
`K` of characteristic zero:
\[
  2^n \left(\frac{X - 1}{2}\right)_n = (X)^B_n.
\] -/
theorem two_pow_mul_descPochhammer_half_sub_one {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    C ((2 : K) ^ n) * (descPochhammer K n).comp (C (2 : K)⁻¹ * (X - 1)) =
      descPochhammerB K n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (C (2 : K) : K[X]) * C (2 : K)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
    have hfac :
        C (2 : K) * (X - (n : K[X])).comp (C (2 : K)⁻¹ * (X - 1)) =
          X - C (2 * (n : K) + 1) := by
      rw [sub_comp, X_comp, natCast_comp, mul_sub, ← mul_assoc, h2, one_mul, ← C_eq_natCast,
        ← map_mul, map_add, map_one]
      ring
    calc
      C ((2 : K) ^ (n + 1)) * (descPochhammer K (n + 1)).comp (C (2 : K)⁻¹ * (X - 1))
          = (C ((2 : K) ^ n) * (descPochhammer K n).comp (C (2 : K)⁻¹ * (X - 1))) *
              (C (2 : K) * (X - (n : K[X])).comp (C (2 : K)⁻¹ * (X - 1))) := by
            rw [pow_succ, map_mul, descPochhammer_succ_right, mul_comp]
            ring
      _ = descPochhammerB K (n + 1) := by
            rw [ih, hfac, descPochhammerB_succ]

/-- Scalar scaling relation between classical and type-$B$ falling factorials over any field `K`
of characteristic zero:
\[
  \left(\frac{x - 1}{2}\right)_n = \frac{1}{2^n} (x)^B_n.
\] -/
theorem descPochhammer_eval_half_sub_one {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K) :
    (descPochhammer K n).eval ((x - 1) / 2) = descFactorialB x n / (2 : K) ^ n := by
  have h := congrArg (Polynomial.eval x) (two_pow_mul_descPochhammer_half_sub_one (K := K) n)
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_one, eval_descPochhammerB] at h
  have h2pow : (2 : K) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [eq_div_iff h2pow, mul_comm, show (x - 1) / 2 = (2 : K)⁻¹ * (x - 1) by ring]
  exact h

/-- Polynomial monomial expansion in the type-$B$ falling factorial basis over any commutative
ring `R`:
\[
  X^n = \sum_{k=0}^{n} S^B(n, k)\, (X)^B_k.
\] -/
theorem X_pow_eq_sum_stirlingB_descPochhammerB (R : Type*) [CommRing R] (n : ℕ) :
    (X : R[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1), (stirlingB n k : R[X]) * descPochhammerB R k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    have hstep : ∀ k : ℕ,
        descPochhammerB R k * X =
          descPochhammerB R (k + 1) + C (2 * (k : R) + 1) * descPochhammerB R k := by
      intro k
      rw [descPochhammerB_succ]
      ring
    have hlhs :
        ∑ k ∈ Finset.range (n + 1), (stirlingB n k : R[X]) * descPochhammerB R k * X =
          ∑ k ∈ Finset.range (n + 1), (stirlingB n k : R[X]) * descPochhammerB R (k + 1) +
            ∑ k ∈ Finset.range (n + 1),
              (stirlingB n k : R[X]) * C (2 * (k : R) + 1) * descPochhammerB R k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, hstep k, mul_add]
      ring
    rw [hlhs]
    have hrhs_split :
        ∑ k ∈ Finset.range (n + 2), (stirlingB (n + 1) k : R[X]) * descPochhammerB R k =
          (stirlingB (n + 1) 0 : R[X]) * descPochhammerB R 0 +
            ∑ k ∈ Finset.range (n + 1),
              (stirlingB (n + 1) (k + 1) : R[X]) * descPochhammerB R (k + 1) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hrhs_split]
    simp_rw [stirlingB_succ_succ, Nat.cast_add, Nat.cast_mul, add_mul]
    rw [Finset.sum_add_distrib]
    have h2split :
        ∑ k ∈ Finset.range (n + 1),
            (stirlingB n k : R[X]) * C (2 * (k : R) + 1) * descPochhammerB R k =
          (stirlingB (n + 1) 0 : R[X]) * descPochhammerB R 0 +
            ∑ k ∈ Finset.range n,
              (stirlingB n (k + 1) : R[X]) * C (2 * ((k + 1 : ℕ) : R) + 1) *
                descPochhammerB R (k + 1) := by
      rw [Finset.sum_range_succ']
      simp [stirlingB_zero_right, add_comm]
    have h2rhs :
        ∑ k ∈ Finset.range (n + 1),
            ((2 * k + 3 : ℕ) : R[X]) * (stirlingB n (k + 1) : R[X]) *
              descPochhammerB R (k + 1) =
          ∑ k ∈ Finset.range n,
            (stirlingB n (k + 1) : R[X]) * C (2 * ((k + 1 : ℕ) : R) + 1) *
              descPochhammerB R (k + 1) := by
      rw [Finset.sum_range_succ, stirlingB_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero,
        mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hC : ((2 * k + 3 : ℕ) : R[X]) = C (2 * ((k + 1 : ℕ) : R) + 1) := by
        rw [← C_eq_natCast]
        congr 1
        push_cast
        ring
      rw [hC]
      ring
    rw [h2split, h2rhs]
    ring

/-- Scalar monomial expansion (Dowling, Bagno–Garber): for any commutative ring `R`, $x \in R$,
and $n \in \mathbb{N}$,
\[
  x^n = \sum_{k=0}^{n} S^B(n, k)\, (x)^B_k.
\] -/
theorem pow_eq_sum_stirlingB_descFactorialB {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    x ^ n = ∑ k ∈ Finset.range (n + 1), (stirlingB n k : R) * descFactorialB x k := by
  have h := congrArg (Polynomial.evalRingHom x) (X_pow_eq_sum_stirlingB_descPochhammerB R n)
  simp only [map_pow, map_sum, map_mul, coe_evalRingHom, eval_X, eval_natCast,
    eval_descPochhammerB] at h
  exact h

/-- Concrete third-row evaluation and basis-expansion witness at $n = 3$:
$S^B(3, 0, 1, 2, 3) = (1, 13, 9, 1)$, $X^3 = \sum_{k=0}^{3} S^B(3, k) (X)^B_k$ in $\mathbb{Z}[X]$,
and $5^3 = \sum_{k=0}^{3} S^B(3, k) (5)^B_k = 125$. -/
theorem stirlingB_witness_three :
    stirlingB 3 0 = 1 ∧ stirlingB 3 1 = 13 ∧ stirlingB 3 2 = 9 ∧ stirlingB 3 3 = 1 ∧
      (X : ℤ[X]) ^ 3 =
        ∑ k ∈ Finset.range 4, (stirlingB 3 k : ℤ[X]) * descPochhammerB ℤ k ∧
      (5 : ℤ) ^ 3 = ∑ k ∈ Finset.range 4, (stirlingB 3 k : ℤ) * descFactorialB (5 : ℤ) k :=
  ⟨stirlingB_zero_right 3, stirlingB_three_one, stirlingB_three_two, stirlingB_self 3,
    X_pow_eq_sum_stirlingB_descPochhammerB ℤ 3, pow_eq_sum_stirlingB_descFactorialB (5 : ℤ) 3⟩

end FallingFactorialB

end TypeBPartition

end Combinatorics
