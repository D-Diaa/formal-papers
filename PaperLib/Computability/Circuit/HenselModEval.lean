/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import PaperLib.Computability.Circuit.ArithmeticCircuitComplexity
public import PaperLib.Computability.Circuit.BivarSeriesCircuit
public import PaperLib.Computability.Circuit.HenselFactorPrep
public import PaperLib.Computability.Circuit.PolyMulTransfer

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modular Arithmetic Circuit Evaluation in `(R[t]/(t^M))[Y] / (B)`

This module establishes the bivariate modular congruence relation $A_1 \equiv A_2 \pmod{(t^M, B)}$
in $(R[t])[Y]$, monic uniqueness and cancellation lemmas modulo $(t^M, B)$, the first-order
binomial expansion $(g + \delta)^e \equiv g^e + e g^{e-1}\delta \pmod{t^{2r}}$ for
$\delta \equiv 0 \pmod{t^r}$, and straight-line evaluation of an arbitrary arithmetic circuit
modulo $(t^M, B)$ using fast truncated bivariate multiplication and Barrett division.

## Main definitions

* `PaperLib.Computability.BivarModEq`: congruence modulo the ideal $(t^M, B)$ in $(A[t])[Y]$.

## Main results

* `PaperLib.Computability.bivarModEq_zero_of_deg_lt`: if $B$ is monic of $Y$-degree $D$ modulo
  $t^M$, $X$ has $Y$-degree $< D$ modulo $t^M$, and $X \equiv 0 \pmod{(t^M, B)}$, then
  $X \equiv 0 \pmod{t^M}$.
* `PaperLib.Computability.coeff_eq_zero_of_mul_monic_eq_zero`: monic right-cancellation modulo
  $t^M$.
* `PaperLib.Computability.pow_add_mod_two_mul`: first-order binomial expansion modulo $t^{2r}$.
* `PaperLib.Computability.evalCircuitMod_inSLP`: modular evaluation of `bivarHomLift α β f`
  modulo $(t^M, B)$ along a straight-line program of length $s$ in
  $O((s + m) \cdot M(D) \cdot M(M))$ arithmetic operations.

## References

* E. Kaltofen (1987), *Single-factor Hensel lifting and its application to the straight-line
  complexity of certain polynomials*, in Proceedings of the Nineteenth Annual ACM Symposium on
  Theory of Computing (STOC '87), pp. 443–452, `doi:10.1145/28395.28443`.
* P. Bürgisser (2000), *Completeness and Reduction in Algebraic Complexity Theory*, Algorithms and
  Computation in Mathematics, vol. 7, Springer, Theorem 7.12, `doi:10.1007/978-3-662-04179-6`.
-/

public section

namespace PaperLib.Computability

open Cslib.Circuits
open scoped BigOperators

/-! ### Congruence modulo `(t^M, B)` in `(R[t])[Y]` and monic uniqueness -/

/-- Congruence `A₁ ≡ A₂ (mod (t^M, B))` in `Polynomial (Polynomial A)`. -/
@[expose] def BivarModEq {A : Type*} [Ring A] (M : ℕ)
    (B A₁ A₂ : Polynomial (Polynomial A)) : Prop :=
  ∃ Q : Polynomial (Polynomial A),
    ∀ j i, i < M → ((A₁ - A₂ - Q * B).coeff j).coeff i = 0

/-- Reflexivity of `BivarModEq`. -/
lemma bivarModEq_refl {A : Type*} [Ring A] (M : ℕ)
    (B P : Polynomial (Polynomial A)) : BivarModEq M B P P :=
  ⟨0, fun j i _ ↦ by simp⟩

/-- Symmetry of `BivarModEq`. -/
lemma bivarModEq_symm {A : Type*} [Ring A] {M : ℕ}
    {B P Q : Polynomial (Polynomial A)} (h : BivarModEq M B P Q) : BivarModEq M B Q P := by
  obtain ⟨W, hW⟩ := h
  refine ⟨-W, fun j i hi ↦ ?_⟩
  have h1 : Q - P - (-W) * B = -(P - Q - W * B) := by rw [neg_mul]; abel
  rw [h1, Polynomial.coeff_neg, Polynomial.coeff_neg, hW j i hi, neg_zero]

/-- Transitivity of `BivarModEq`. -/
lemma bivarModEq_trans {A : Type*} [Ring A] {M : ℕ}
    {B P Q R : Polynomial (Polynomial A)}
    (h1 : BivarModEq M B P Q) (h2 : BivarModEq M B Q R) : BivarModEq M B P R := by
  obtain ⟨W₁, hW₁⟩ := h1
  obtain ⟨W₂, hW₂⟩ := h2
  refine ⟨W₁ + W₂, fun j i hi ↦ ?_⟩
  have heq : P - R - (W₁ + W₂) * B = (P - Q - W₁ * B) + (Q - R - W₂ * B) := by rw [add_mul]; abel
  rw [heq, Polynomial.coeff_add, Polynomial.coeff_add, hW₁ j i hi, hW₂ j i hi, add_zero]

/-- Agreement modulo `t^M` implies `BivarModEq M B`. -/
lemma bivarModEq_of_t_eq {A : Type*} [Ring A] {M : ℕ}
    {B P Q : Polynomial (Polynomial A)}
    (h : ∀ j i, i < M → (P.coeff j).coeff i = (Q.coeff j).coeff i) : BivarModEq M B P Q :=
  ⟨0, fun j i hi ↦ by simp [h j i hi]⟩

/-- Monotonicity of `BivarModEq` in the `t`-adic precision `M`. -/
lemma bivarModEq_mono_M {A : Type*} [Ring A] {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    {B P Q : Polynomial (Polynomial A)} (h : BivarModEq M₂ B P Q) : BivarModEq M₁ B P Q :=
  let ⟨W, hW⟩ := h; ⟨W, fun j i hi ↦ hW j i (lt_of_lt_of_le hi hM)⟩

/-- Compatibility of `BivarModEq` with addition. -/
lemma bivarModEq_add {A : Type*} [Ring A] {M : ℕ}
    {B P₁ P₂ Q₁ Q₂ : Polynomial (Polynomial A)}
    (h1 : BivarModEq M B P₁ Q₁) (h2 : BivarModEq M B P₂ Q₂) :
    BivarModEq M B (P₁ + P₂) (Q₁ + Q₂) := by
  obtain ⟨W₁, hW₁⟩ := h1; obtain ⟨W₂, hW₂⟩ := h2
  refine ⟨W₁ + W₂, fun j i hi ↦ ?_⟩
  have heq : P₁ + P₂ - (Q₁ + Q₂) - (W₁ + W₂) * B =
      (P₁ - Q₁ - W₁ * B) + (P₂ - Q₂ - W₂ * B) := by rw [add_mul]; abel
  rw [heq, Polynomial.coeff_add, Polynomial.coeff_add, hW₁ j i hi, hW₂ j i hi, add_zero]

/-- Product of polynomials vanishing modulo `t^{M₁}` and `t^{M₂}` vanishes modulo `t^{M₁ + M₂}`. -/
lemma coeff_mul_t_eq_zero_add {A : Type*} [Semiring A] {M₁ M₂ : ℕ}
    {P Q : Polynomial (Polynomial A)}
    (hP : ∀ j i, i < M₁ → (P.coeff j).coeff i = 0)
    (hQ : ∀ j i, i < M₂ → (Q.coeff j).coeff i = 0)
    (j i : ℕ) (hi : i < M₁ + M₂) : ((P * Q).coeff j).coeff i = 0 := by
  rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun pq _ ↦ ?_
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  have hs := Finset.mem_antidiagonal.mp hab
  by_cases h1 : ab.1 < M₁
  · rw [hP pq.1 ab.1 h1, zero_mul]
  · rw [hQ pq.2 ab.2 (by omega), mul_zero]

/-- Left vanishing modulo `t^M` is preserved under multiplication. -/
lemma coeff_mul_t_eq_zero_of_left {A : Type*} [Semiring A] {M : ℕ}
    {P Q : Polynomial (Polynomial A)} (hP : ∀ j i, i < M → (P.coeff j).coeff i = 0)
    (j i : ℕ) (hi : i < M) : ((P * Q).coeff j).coeff i = 0 :=
  coeff_mul_t_eq_zero_add hP (fun _ _ h ↦ absurd h (Nat.not_lt_zero _)) j i (by simpa using hi)

/-- Right vanishing modulo `t^M` is preserved under multiplication. -/
lemma coeff_mul_t_eq_zero_of_right {A : Type*} [Semiring A] {M : ℕ}
    {P Q : Polynomial (Polynomial A)} (hQ : ∀ j i, i < M → (Q.coeff j).coeff i = 0)
    (j i : ℕ) (hi : i < M) : ((P * Q).coeff j).coeff i = 0 :=
  coeff_mul_t_eq_zero_add (fun _ _ h ↦ absurd h (Nat.not_lt_zero _)) hQ j i (by simpa using hi)

/-- Compatibility of `BivarModEq` with multiplication. -/
lemma bivarModEq_mul {A : Type*} [CommRing A] {M : ℕ}
    {B P₁ P₂ Q₁ Q₂ : Polynomial (Polynomial A)}
    (h1 : BivarModEq M B P₁ Q₁) (h2 : BivarModEq M B P₂ Q₂) :
    BivarModEq M B (P₁ * P₂) (Q₁ * Q₂) := by
  obtain ⟨W₁, hW₁⟩ := h1; obtain ⟨W₂, hW₂⟩ := h2
  refine ⟨W₁ * P₂ + Q₁ * W₂, fun j i hi ↦ ?_⟩
  have heq : P₁ * P₂ - Q₁ * Q₂ - (W₁ * P₂ + Q₁ * W₂) * B =
      (P₁ - Q₁ - W₁ * B) * P₂ + Q₁ * (P₂ - Q₂ - W₂ * B) := by ring
  rw [heq, Polynomial.coeff_add, Polynomial.coeff_add,
    coeff_mul_t_eq_zero_of_left hW₁ j i hi, coeff_mul_t_eq_zero_of_right hW₂ j i hi, add_zero]

/-- If `B` is monic of `Y`-degree `D` mod `t^M`, `X` has `Y`-degree `< D` mod `t^M`, and
`X ≡ 0 (mod (t^M, B))`, then `X ≡ 0 (mod t^M)`. -/
theorem bivarModEq_zero_of_deg_lt {A : Type*} [CommRing A] {M D : ℕ}
    {B X : Polynomial (Polynomial A)}
    (hB_deg : ∀ j > D, B.coeff j = 0)
    (hB_mon : ∀ i < M, (B.coeff D).coeff i = if i = 0 then 1 else 0)
    (hX_deg : ∀ j ≥ D, ∀ i < M, (X.coeff j).coeff i = 0)
    (hmod : BivarModEq M B X 0) :
    ∀ j i, i < M → (X.coeff j).coeff i = 0 := by
  classical
  obtain ⟨Q, hQ⟩ := hmod
  have hQ_zero : ∀ i < M, ∀ j, (Q.coeff j).coeff i = 0 := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_contra hne
      push Not at hne
      let S : Finset ℕ :=
        (Finset.range (Q.natDegree + 1)).filter fun j ↦ (Q.coeff j).coeff i ≠ 0
      have hSne : S.Nonempty := by
        obtain ⟨j, hj⟩ := hne
        have hj_le : j ≤ Q.natDegree := by
          by_contra hgt
          have hQj : Q.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          exact hj (by rw [hQj, Polynomial.coeff_zero])
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩⟩
      obtain ⟨j₀, hj₀_def⟩ : ∃ j₀, j₀ = S.max' hSne := ⟨S.max' hSne, rfl⟩
      have hj₀_mem := Finset.mem_filter.mp (hj₀_def ▸ Finset.max'_mem S hSne)
      have hj₀_ne : (Q.coeff j₀).coeff i ≠ 0 := hj₀_mem.2
      have hj₀_max : ∀ j > j₀, (Q.coeff j).coeff i = 0 := by
        intro j hj
        by_contra hnz
        have hj_le : j ≤ Q.natDegree := by
          by_contra hgt
          have hQj : Q.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          exact hnz (by rw [hQj, Polynomial.coeff_zero])
        have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz⟩
        have hle := Finset.le_max' S j hmem
        omega
      have h0 := hQ (j₀ + D) i hi
      simp only [sub_zero, Polynomial.coeff_sub, hX_deg (j₀ + D) (by omega) i hi, zero_sub,
        neg_eq_zero] at h0
      have hQB : ((Q * B).coeff (j₀ + D)).coeff i = (Q.coeff j₀).coeff i := by
        rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff,
          Finset.sum_eq_single (j₀, D)]
        · rw [Polynomial.coeff_mul, Finset.sum_eq_single (i, 0)]
          · rw [hB_mon 0 (by omega)]; simp
          · intro uv huv hne_uv
            have hs := Finset.mem_antidiagonal.mp huv
            have hu_lt : uv.1 < i := by
              by_contra hge
              apply hne_uv; ext <;> dsimp only <;> omega
            rw [ih uv.1 hu_lt (by omega) j₀, zero_mul]
          · intro hnot
            exact absurd (Finset.mem_antidiagonal.mpr (by simp)) hnot
        · intro pq hpq hne_pq
          have hspq := Finset.mem_antidiagonal.mp hpq
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun uv huv ↦ ?_
          have hsuv := Finset.mem_antidiagonal.mp huv
          by_cases hu : uv.1 < i
          · rw [ih uv.1 hu (by omega) pq.1, zero_mul]
          · have hu_eq : uv.1 = i := by omega
            rw [hu_eq]
            by_cases hb : pq.2 > D
            · rw [hB_deg pq.2 hb, Polynomial.coeff_zero, mul_zero]
            · have ha_gt : pq.1 > j₀ := by
                by_contra hle
                apply hne_pq; ext <;> dsimp only <;> omega
              rw [hj₀_max pq.1 ha_gt, zero_mul]
        · simp
      rw [hQB] at h0
      exact hj₀_ne h0
  intro j i hi
  have h0 := hQ j i hi
  simp only [sub_zero, Polynomial.coeff_sub] at h0
  have hQB0 : ((Q * B).coeff j).coeff i = 0 :=
    coeff_mul_t_eq_zero_of_left (fun j' i' hi' ↦ hQ_zero i' hi' j') j i hi
  rw [hQB0, sub_zero] at h0
  exact h0

/-- Monic right-cancellation modulo `t^M`: if `B` is monic of `Y`-degree `D` mod `t^M` and
`X * B ≡ 0 (mod t^M)`, then `X ≡ 0 (mod t^M)`. -/
theorem coeff_eq_zero_of_mul_monic_eq_zero {A : Type*} [CommRing A] {M D : ℕ}
    {B X : Polynomial (Polynomial A)}
    (hB_deg : ∀ j > D, B.coeff j = 0)
    (hB_mon : ∀ i < M, (B.coeff D).coeff i = if i = 0 then 1 else 0)
    (hXB : ∀ j i, i < M → ((X * B).coeff j).coeff i = 0) :
    ∀ j i, i < M → (X.coeff j).coeff i = 0 := by
  classical
  have hQ_zero : ∀ i < M, ∀ j, (X.coeff j).coeff i = 0 := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_contra hne
      push Not at hne
      let S : Finset ℕ :=
        (Finset.range (X.natDegree + 1)).filter fun j ↦ (X.coeff j).coeff i ≠ 0
      have hSne : S.Nonempty := by
        obtain ⟨j, hj⟩ := hne
        have hj_le : j ≤ X.natDegree := by
          by_contra hgt
          have hXj : X.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          exact hj (by rw [hXj, Polynomial.coeff_zero])
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩⟩
      obtain ⟨j₀, hj₀_def⟩ : ∃ j₀, j₀ = S.max' hSne := ⟨S.max' hSne, rfl⟩
      have hj₀_mem : j₀ ∈ S := hj₀_def ▸ Finset.max'_mem S hSne
      have hj₀_ne : (X.coeff j₀).coeff i ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
      have hj₀_max : ∀ j > j₀, (X.coeff j).coeff i = 0 := by
        intro j hj
        by_contra hnz
        have hj_le : j ≤ X.natDegree := by
          by_contra hgt
          have hXj : X.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          exact hnz (by rw [hXj, Polynomial.coeff_zero])
        have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz⟩
        have hle := Finset.le_max' S j hmem
        omega
      have h0 := hXB (j₀ + D) i hi
      have hXB_eq : ((X * B).coeff (j₀ + D)).coeff i = (X.coeff j₀).coeff i := by
        rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff, Finset.sum_eq_single (j₀, D)]
        · rw [Polynomial.coeff_mul, Finset.sum_eq_single (i, 0)]
          · rw [hB_mon 0 (by omega)]; simp
          · intro uv huv hne_uv
            have hs := Finset.mem_antidiagonal.mp huv
            have hu_lt : uv.1 < i := by
              by_contra hge; apply hne_uv; ext <;> dsimp only <;> omega
            rw [ih uv.1 hu_lt (by omega) j₀, zero_mul]
          · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by simp)) hnot
        · intro pq hpq hne_pq
          have hspq := Finset.mem_antidiagonal.mp hpq
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun uv huv ↦ ?_
          have hsuv := Finset.mem_antidiagonal.mp huv
          by_cases hu : uv.1 < i
          · rw [ih uv.1 hu (by omega) pq.1, zero_mul]
          · have hu_eq : uv.1 = i := by omega
            rw [hu_eq]
            by_cases hb : pq.2 > D
            · rw [hB_deg pq.2 hb, Polynomial.coeff_zero, mul_zero]
            · have ha_gt : pq.1 > j₀ := by
                by_contra hle; apply hne_pq; ext <;> dsimp only <;> omega
              rw [hj₀_max pq.1 ha_gt, zero_mul]
        · simp
      rw [hXB_eq] at h0
      exact hj₀_ne h0
  exact fun j i hi ↦ hQ_zero i hi j

/-- First-order binomial expansion modulo `t^{2r}`: if `δ` vanishes modulo `t^r`, then for every
`e ≥ 1`, `(g + δ)^e ≡ g^e + e * g^{e-1} * δ (mod t^{2r})`. -/
theorem pow_add_mod_two_mul {A : Type*} [CommRing A] {r : ℕ}
    (g δ : Polynomial (Polynomial A))
    (hδ : ∀ j i, i < r → (δ.coeff j).coeff i = 0) :
    ∀ e ≥ 1, ∀ j i, i < 2 * r →
      (((g + δ) ^ e -
        (g ^ e + (e : Polynomial (Polynomial A)) * g ^ (e - 1) * δ)).coeff j).coeff i = 0 := by
  intro e he
  induction e with
  | zero => omega
  | succ k ih =>
    intro j i hi
    cases k with
    | zero =>
      have h0 :
          (g + δ) ^ 1 - (g ^ 1 + ((1 : ℕ) : Polynomial (Polynomial A)) * g ^ 0 * δ) = 0 := by
        simp
      rw [h0, Polynomial.coeff_zero, Polynomial.coeff_zero]
    | succ k =>
      have ih' := ih (by omega)
      simp only [Nat.add_sub_cancel] at ih'
      set E := (g + δ) ^ (k + 1) -
        (g ^ (k + 1) + ((k + 1 : ℕ) : Polynomial (Polynomial A)) * g ^ k * δ)
      have hexp :
          (g + δ) ^ (k + 2) -
            (g ^ (k + 2) + ((k + 2 : ℕ) : Polynomial (Polynomial A)) * g ^ (k + 1) * δ) =
          E * (g + δ) + ((k + 1 : ℕ) : Polynomial (Polynomial A)) * g ^ k * (δ * δ) := by
        dsimp only [E]
        push_cast
        ring
      simp only [Nat.add_sub_cancel]
      rw [show k + 1 + 1 = k + 2 from rfl, hexp, Polynomial.coeff_add, Polynomial.coeff_add,
        coeff_mul_t_eq_zero_of_left ih' j i hi,
        coeff_mul_t_eq_zero_of_right (fun j' i' hi' ↦
          coeff_mul_t_eq_zero_add hδ hδ j' i' (by omega)) j i hi,
        add_zero]

/-! ### Modular evaluation of an arithmetic circuit in `(R[t]/(t^M))[Y] / (B)` -/

/-- Evaluate `bivarHomLift α β f` modulo `(t^M, B)` along a `ComputedWithin f s` straight-line
program, where `B` has `Y`-degree `≤ D` (`1 ≤ D`) with precomputed reciprocal `W` of `revPoly D B`
modulo `(t^M, Y^D)`. -/
theorem evalCircuitMod_inSLP {F : Type*} [Field F] [CharZero F] {m M D s : ℕ}
    {L : List (MvPolynomial (Fin m) F)} (hL : IsArithSLPFrom m id L)
    (hD : 1 ≤ D) (hM : 1 ≤ M) (α β : Fin m → F)
    {B W : Polynomial (Polynomial (MvPolynomial (Fin m) F))}
    (hB_deg : ∀ j > D, B.coeff j = 0)
    (hB : BivarInSLP M (D + 1) L B) (hW : BivarInSLP M D L W)
    (hW_inv : truncBivar M D (W * revPoly D B) = truncBivar M D 1)
    {f : MvPolynomial (Fin (m + 1)) F} (hf : Arithmetic.ComputedWithin f s) :
    ∃ (Rem : Polynomial (Polynomial (MvPolynomial (Fin m) F)))
      (L' : List (MvPolynomial (Fin m) F)),
      IsArithSLPFrom m id L' ∧ L <+: L' ∧
      L'.length ≤ L.length +
        (s + m + 2) *
          (6 + 4 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) +
            8 * (M * (D + 1))) ∧
      BivarInSLP M D L' Rem ∧
      truncBivar M D Rem = Rem ∧
      BivarModEq M B (bivarHomLift α β f) Rem := by
  classical
  let R := MvPolynomial (Fin m) F
  let RT := Polynomial R
  let stepCost := 6 + 4 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) +
    8 * (M * (D + 1))
  -- Step 1: Reduce `Y = Polynomial.X` modulo `(t^M, B)` once via Barrett division (`K = D`).
  obtain ⟨L₀, hL₀, hp₀, hl₀, h0⟩ := hL.extend_const (0 : F)
  have h0' : (0 : R) ∈ L₀ := by simpa using h0
  obtain ⟨L₁, hL₁, hp₁, hl₁, h1⟩ := hL₀.extend_const (1 : F)
  have hY_mem : BivarInSLP M (D + D) L₁ (Polynomial.X : Polynomial RT) := by
    intro j _ i _
    by_cases hj1 : j = 1
    · subst hj1
      by_cases hi0 : i = 0
      · subst hi0; simpa using h1
      · simp only [Polynomial.coeff_X_one, Polynomial.coeff_one, hi0, ↓reduceIte]
        exact hp₁.subset h0'
    · rw [Polynomial.coeff_X_of_ne_one hj1, Polynomial.coeff_zero]
      exact hp₁.subset h0'
  have hY_deg : ∀ j ≥ D + D, (Polynomial.X : Polynomial RT).coeff j = 0 := fun j hj ↦ by
    rw [Polynomial.coeff_X]; simp [show 1 ≠ j by omega]
  obtain ⟨QY, Ymod, L₂, hL₂, hp₂, hl₂, _, hYmod_mem, hQY_tr, hYmod_tr, hY_div⟩ :=
    barrettDivRem_inSLP (D := D) (K := D) hL₁ hD hB_deg
      (hB.mono_list (hp₀.trans hp₁)) (hW.mono_list (hp₀.trans hp₁)) hY_mem hW_inv
  have hY_mod : BivarModEq M B (Polynomial.X : Polynomial RT) Ymod := by
    refine ⟨QY, fun j i hi ↦ ?_⟩
    by_cases hj : j < D + D
    · have hEq := congrArg (fun Z ↦ (Z.coeff j).coeff i) hY_div
      simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi, Polynomial.coeff_add] at hEq
      simp only [Polynomial.coeff_sub]
      rw [← hEq]; ring
    · have h1' : (Polynomial.X : Polynomial RT).coeff j = 0 := hY_deg j (by omega)
      have h2' : Ymod.coeff j = 0 := by
        rw [← hYmod_tr, coeff_truncBivar]; simp [show ¬ j < D by omega]
      have h3' : (QY * B).coeff j = 0 := by
        rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun pq hpq ↦ ?_
        have hs := Finset.mem_antidiagonal.mp hpq
        by_cases hp1' : pq.1 < D
        · rw [hB_deg pq.2 (by omega), mul_zero]
        · have : QY.coeff pq.1 = 0 := by rw [← hQY_tr, coeff_truncBivar]; simp [hp1']
          rw [this, zero_mul]
      simp [h1', h2', h3']
  -- Step 2: Build reduced affine images of all `m + 1` variables (`X 0` and `X k.succ`).
  have hvars : ∀ r (hr : r ≤ m), ∃ (L_v : List R) (V : Fin r → Polynomial RT),
      IsArithSLPFrom m id L_v ∧ L₂ <+: L_v ∧
      L_v.length ≤ L₂.length + r * stepCost ∧
      ∀ k : Fin r,
        BivarInSLP M D L_v (V k) ∧ truncBivar M D (V k) = V k ∧
        BivarModEq M B (bivarHomLift α β (MvPolynomial.X ⟨k.val + 1, by omega⟩)) (V k) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨L₂, Fin.elim0, hL₂, List.prefix_refl L₂, by simp, fun k ↦ k.elim0⟩
    | succ r ih =>
      intro hr
      obtain ⟨La, Va, hLa, hpa, hla, hVa⟩ := ih (by omega)
      let iFin : Fin m := ⟨r, by omega⟩
      obtain ⟨Lb, hLb, hpb, hlb, hSc⟩ :=
        bivarScale_inSLP (D := D) hLa (α iFin) (hYmod_mem.mono_list hpa)
      let linT : Polynomial RT :=
        Polynomial.C (Polynomial.C (MvPolynomial.C (β iFin)) +
          Polynomial.monomial 1 (MvPolynomial.X iFin))
      obtain ⟨Lc, hLc, hpc, hlc, hβ⟩ := hLb.extend_const (β iFin)
      have hlinT_mem : BivarInSLP M D Lc linT := by
        intro j _ i _
        by_cases hj0 : j = 0
        · subst hj0
          by_cases hi0 : i = 0
          · subst hi0; simpa [linT] using hβ
          · by_cases hi1 : i = 1
            · subst hi1
              have hX := mem_of_isArithSLPFrom_input hLc iFin
              simpa [linT] using hX
            · dsimp only [linT]
              rw [Polynomial.coeff_C_zero, Polynomial.coeff_add]
              simp only [Polynomial.coeff_C, hi0, ↓reduceIte, Polynomial.coeff_monomial,
                Finsupp.single_apply, show 1 ≠ i by omega, zero_add]
              exact hpc.subset (hpb.subset (hpa.subset (hp₂.subset (hp₁.subset h0'))))
        · simp only [linT, Polynomial.coeff_C, hj0, ↓reduceIte, Polynomial.coeff_zero]
          exact hpc.subset (hpb.subset (hpa.subset (hp₂.subset (hp₁.subset h0'))))
      obtain ⟨Ld, hLd, hpd, hld, hSum⟩ :=
        bivarAdd_inSLP (D := D) hLc hlinT_mem (hSc.mono_list hpc)
      let vNew : Polynomial RT :=
        truncBivar M D (linT + Polynomial.C (Polynomial.C (MvPolynomial.C (α iFin))) * Ymod)
      have hvNew_tr : truncBivar M D vNew = vNew := by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦
          AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_))
        change ((truncBivar M D vNew).coeff j).coeff i = (vNew.coeff j).coeff i
        dsimp only [vNew, RT, R]
        by_cases hj : j < D <;> by_cases hi : i < M <;> simp [hj, hi]
      have hvNew_mem : BivarInSLP M D Ld vNew :=
        hSum.of_truncBivar_eq (by
          refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦
            AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_))
          change ((truncBivar M D _).coeff j).coeff i = ((truncBivar M D vNew).coeff j).coeff i
          dsimp only [vNew, RT, R]
          by_cases hj : j < D <;> by_cases hi : i < M <;> simp [hj, hi])
      have hvNew_mod :
          BivarModEq M B (bivarHomLift α β (MvPolynomial.X ⟨r + 1, by omega⟩)) vNew := by
        have hlift : bivarHomLift α β (MvPolynomial.X ⟨r + 1, by omega⟩) =
            linT + Polynomial.C (Polynomial.C (MvPolynomial.C (α iFin))) * Polynomial.X := by
          have : (⟨r + 1, by omega⟩ : Fin (m + 1)) = iFin.succ := Fin.ext rfl
          rw [this, bivarHomLift_X_succ]
        rw [hlift]
        have h1' : BivarModEq M B
            (linT + Polynomial.C (Polynomial.C (MvPolynomial.C (α iFin))) * Polynomial.X)
            (linT + Polynomial.C (Polynomial.C (MvPolynomial.C (α iFin))) * Ymod) :=
          bivarModEq_add (bivarModEq_refl M B _)
            (bivarModEq_mul (bivarModEq_refl M B _) hY_mod)
        refine bivarModEq_trans h1' (bivarModEq_of_t_eq fun j i hi ↦ ?_)
        by_cases hj : j < D
        · simp [vNew, hj, hi]
        · have hY0 : Ymod.coeff j = 0 := by rw [← hYmod_tr, coeff_truncBivar]; simp [hj]
          have hL0 : linT.coeff j = 0 := by
            dsimp only [linT]; rw [Polynomial.coeff_C]; simp [show j ≠ 0 by omega]
          simp [vNew, hj, hL0, hY0]
      let V' : Fin (r + 1) → Polynomial RT := fun k ↦
        if hk : k.val < r then Va ⟨k.val, hk⟩ else vNew
      refine ⟨Ld, V', hLd, hpa.trans (hpb.trans (hpc.trans hpd)), ?_, fun k ↦ ?_⟩
      · have hstep : 1 + 2 * (M * D) + 1 + M * D ≤ stepCost := by
          dsimp only [stepCost]
          have : M * D ≤ M * (D + 1) := Nat.mul_le_mul_left M (by omega)
          omega
        rw [Nat.succ_mul]; omega
      · by_cases hk : k.val < r
        · simp only [V', hk, ↓reduceDIte]
          have hk' := hVa ⟨k.val, hk⟩
          exact ⟨hk'.1.mono_list (hpb.trans (hpc.trans hpd)), hk'.2.1, hk'.2.2⟩
        · have hkr : k.val = r := by omega
          simp only [V', hk, ↓reduceDIte]
          refine ⟨hvNew_mem, hvNew_tr, ?_⟩
          simpa [hkr] using hvNew_mod
  obtain ⟨L₃, Vsucc, hL₃, hp₃, hl₃, hVsucc⟩ := hvars m le_rfl
  let Vvar : Fin (m + 1) → Polynomial RT := Fin.cases Ymod Vsucc
  have hVvar : ∀ k : Fin (m + 1),
      BivarInSLP M D L₃ (Vvar k) ∧ truncBivar M D (Vvar k) = Vvar k ∧
      BivarModEq M B (bivarHomLift α β (MvPolynomial.X k)) (Vvar k) := by
    intro k
    refine Fin.cases ?_ ?_ k
    · exact ⟨hYmod_mem.mono_list hp₃, hYmod_tr, by simpa [Vvar] using hY_mod⟩
    · intro j
      have hxj : (⟨j.val + 1, by omega⟩ : Fin (m + 1)) = j.succ := Fin.ext rfl
      dsimp only [Vvar]
      rw [← hxj]
      exact hVsucc j
  -- Step 3: Follow `hf.exists_steps` along `s` arithmetic steps modulo `(t^M, B)`.
  obtain ⟨l, hl_steps, k₀, hk₀, hlk₀⟩ := hf.exists_steps
  have hsim : ∀ t ≤ s, ∃ (Lt : List R) (P : Fin t → Polynomial RT),
      IsArithSLPFrom m id Lt ∧ L₃ <+: Lt ∧
      Lt.length ≤ L₃.length + t * stepCost ∧
      ∀ k : Fin t,
        BivarInSLP M D Lt (P k) ∧ truncBivar M D (P k) = P k ∧
        BivarModEq M B (bivarHomLift α β (l k.val)) (P k) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨L₃, Fin.elim0, hL₃, List.prefix_refl L₃, by simp, fun k ↦ k.elim0⟩
    | succ t ih =>
      intro ht
      obtain ⟨La, Pa, hLa, hpa, hla, hPa⟩ := ih (by omega)
      have hstep_t : ∃ (Lb : List R) (pNew : Polynomial RT),
          IsArithSLPFrom m id Lb ∧ La <+: Lb ∧ Lb.length ≤ La.length + stepCost ∧
          BivarInSLP M D Lb pNew ∧ truncBivar M D pNew = pNew ∧
          BivarModEq M B (bivarHomLift α β (l t)) pNew := by
        rcases hl_steps t (by omega) with ⟨idx, hidx⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ |
            ⟨i, hi, j, hj, hij⟩
        · refine ⟨La, Vvar idx, hLa, List.prefix_refl La, by omega,
            (hVvar idx).1.mono_list hpa, (hVvar idx).2.1, by rw [hidx]; exact (hVvar idx).2.2⟩
        · obtain ⟨Lb, hLb, hpb, hlb, ha_mem⟩ := hLa.extend_const a
          let cPoly : Polynomial RT := Polynomial.C (Polynomial.C (MvPolynomial.C a))
          have hc_tr : truncBivar M D cPoly = cPoly := by
            refine AddMonoidAlgebra.ext (Finsupp.ext fun j' ↦
              AddMonoidAlgebra.ext (Finsupp.ext fun i' ↦ ?_))
            change ((truncBivar M D cPoly).coeff j').coeff i' = (cPoly.coeff j').coeff i'
            dsimp only [cPoly, RT, R]
            by_cases hj0 : j' = 0
            · subst hj0
              by_cases hi0 : i' = 0
              · subst hi0; simp [show 0 < D by omega, show 0 < M by omega]
              · by_cases hi' : i' < M <;>
                  simp [show 0 < D by omega, hi', Polynomial.coeff_C, hi0]
            · by_cases hj' : j' < D <;> by_cases hi' : i' < M <;>
                simp [hj', hi', Polynomial.coeff_C, hj0]
          have hc_mem : BivarInSLP M D Lb cPoly := fun j' _ i' _ ↦ by
            by_cases hj0 : j' = 0
            · subst hj0
              by_cases hi0 : i' = 0
              · subst hi0; simpa [cPoly] using ha_mem
              · simp only [cPoly, Polynomial.coeff_C, hi0, ↓reduceIte]
                exact hpb.subset (hpa.subset (hp₃.subset (hp₂.subset (hp₁.subset h0'))))
            · simp only [cPoly, Polynomial.coeff_C, hj0, ↓reduceIte, Polynomial.coeff_zero]
              exact hpb.subset (hpa.subset (hp₃.subset (hp₂.subset (hp₁.subset h0'))))
          refine ⟨Lb, cPoly, hLb, hpb, by dsimp only [stepCost]; omega, hc_mem, hc_tr, ?_⟩
          rw [ha, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
          change BivarModEq M B (Polynomial.C (Polynomial.C (MvPolynomial.C a))) cPoly
          exact bivarModEq_refl M B _
        · obtain ⟨Lb, hLb, hpb, hlb, hsum⟩ :=
            bivarAdd_inSLP (D := D) hLa (hPa ⟨i, hi⟩).1 (hPa ⟨j, hj⟩).1
          let pNew := truncBivar M D (Pa ⟨i, hi⟩ + Pa ⟨j, hj⟩)
          have hp_eq : pNew = Pa ⟨i, hi⟩ + Pa ⟨j, hj⟩ := by
            rw [← (hPa ⟨i, hi⟩).2.1, ← (hPa ⟨j, hj⟩).2.1, ← truncBivar_add]
          have hcost : M * D ≤ stepCost := by
            dsimp only [stepCost]
            have := Nat.mul_le_mul_left M (show D ≤ D + 1 by omega)
            omega
          have hp_tr : truncBivar M D pNew = pNew := by
            refine AddMonoidAlgebra.ext (Finsupp.ext fun j' ↦
              AddMonoidAlgebra.ext (Finsupp.ext fun i' ↦ ?_))
            change ((truncBivar M D pNew).coeff j').coeff i' = (pNew.coeff j').coeff i'
            dsimp only [pNew, RT, R]
            by_cases hj' : j' < D <;> by_cases hi' : i' < M <;> simp [hj', hi']
          refine ⟨Lb, pNew, hLb, hpb, by omega, by rw [hp_eq]; exact hsum, hp_tr, ?_⟩
          rw [hij, map_add, hp_eq]
          exact bivarModEq_add (hPa ⟨i, hi⟩).2.2 (hPa ⟨j, hj⟩).2.2
        · obtain ⟨Lb, hLb, hpb, hlb, hprod_mem⟩ :=
            bivarMul_inSLP (D := D) hLa (hPa ⟨i, hi⟩).1 (hPa ⟨j, hj⟩).1
          let prod := truncBivar M D (Pa ⟨i, hi⟩) * truncBivar M D (Pa ⟨j, hj⟩)
          have hprod_eq : prod = Pa ⟨i, hi⟩ * Pa ⟨j, hj⟩ := by
            simp [prod, (hPa ⟨i, hi⟩).2.1, (hPa ⟨j, hj⟩).2.1]
          have hprod_deg : ∀ j' ≥ D + D, prod.coeff j' = 0 := fun j' hj' ↦ by
            rw [Polynomial.coeff_mul]
            refine Finset.sum_eq_zero fun pq hpq ↦ ?_
            have hs := Finset.mem_antidiagonal.mp hpq
            by_cases hp1' : pq.1 < D
            · simp [show ¬ pq.2 < D by omega]
            · simp [hp1']
          obtain ⟨Qmul, RemMul, Lc, hLc, hpc, hlc, _, hRem_mem, hQmul_tr, hRem_tr, hdiv⟩ :=
            barrettDivRem_inSLP (D := D) (K := D) hLb hD hB_deg
              (hB.mono_list (hp₀.trans (hp₁.trans (hp₂.trans (hp₃.trans (hpa.trans hpb))))))
              (hW.mono_list (hp₀.trans (hp₁.trans (hp₂.trans (hp₃.trans (hpa.trans hpb))))))
              (hprod_mem.mono_deg le_rfl (by omega)) hW_inv
          have hprod_mod : BivarModEq M B prod RemMul := by
            refine ⟨Qmul, fun j' i' hi' ↦ ?_⟩
            by_cases hj' : j' < D + D
            · have hEq := congrArg (fun Z ↦ (Z.coeff j').coeff i') hdiv
              simp only [coeff_truncBivar, hj', ↓reduceIte, coeff_truncPoly, hi',
                Polynomial.coeff_add] at hEq
              simp only [Polynomial.coeff_sub]
              rw [← hEq]; ring
            · have h1' : prod.coeff j' = 0 := hprod_deg j' (by omega)
              have h2' : RemMul.coeff j' = 0 := by
                rw [← hRem_tr, coeff_truncBivar]; simp [show ¬ j' < D by omega]
              have h3' : (Qmul * B).coeff j' = 0 := by
                rw [Polynomial.coeff_mul]
                refine Finset.sum_eq_zero fun pq hpq ↦ ?_
                have hs := Finset.mem_antidiagonal.mp hpq
                by_cases hp1' : pq.1 < D
                · rw [hB_deg pq.2 (by omega), mul_zero]
                · have : Qmul.coeff pq.1 = 0 := by rw [← hQmul_tr, coeff_truncBivar]; simp [hp1']
                  rw [this, zero_mul]
              simp [h1', h2', h3']
          have hMD_le : polyMulComplexity F D ≤ polyMulComplexity F (D + 1) + 1 :=
            polyMulComplexity_le_add_one F (by omega)
          have hmax : max (D + 1) D = D + 1 := max_eq_left (by omega)
          rw [hmax] at hlc
          have h2D : 3 * (M * (D + D)) ≤ 6 * (M * (D + 1)) := by nlinarith
          have hcost : 1 + polyMulComplexity F D * (1 + polyMulComplexity F M) +
              (3 + 2 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) +
                3 * (M * (D + D))) ≤ stepCost := by
            dsimp only [stepCost]
            have h1D : 1 ≤ polyMulComplexity F (D + 1) := one_le_polyMulComplexity F (D + 1)
            have hstep1 : polyMulComplexity F D * (1 + polyMulComplexity F M) ≤
                polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) +
                  (1 + polyMulComplexity F M) := by nlinarith
            have h1M_le : 1 + polyMulComplexity F M ≤
                polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) := by nlinarith
            have h4eq : 4 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) =
                2 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) +
                polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) +
                polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) := by ring
            omega
          refine ⟨Lc, RemMul, hLc, hpb.trans hpc, by omega, hRem_mem, hRem_tr, ?_⟩
          rw [hij, map_mul]
          exact bivarModEq_trans (bivarModEq_mul (hPa ⟨i, hi⟩).2.2 (hPa ⟨j, hj⟩).2.2)
            (hprod_eq ▸ hprod_mod)
      obtain ⟨Lb, pNew, hLb, hpb, hlb, hmNew, htrNew, hmodNew⟩ := hstep_t
      let P' : Fin (t + 1) → Polynomial RT := fun k ↦
        if hk : k.val < t then Pa ⟨k.val, hk⟩ else pNew
      refine ⟨Lb, P', hLb, hpa.trans hpb, by rw [Nat.succ_mul]; omega, fun k ↦ ?_⟩
      by_cases hk : k.val < t
      · simp only [P', hk, ↓reduceDIte]
        have hk' := hPa ⟨k.val, hk⟩
        exact ⟨hk'.1.mono_list hpb, hk'.2.1, hk'.2.2⟩
      · have hkt : k.val = t := by omega
        simp only [P', hk, ↓reduceDIte]
        refine ⟨hmNew, htrNew, ?_⟩
        rw [hkt]; exact hmodNew
  obtain ⟨L₄, P, hL₄, hp₄, hl₄, hP⟩ := hsim s le_rfl
  have hL₂_le : L₂.length ≤ L.length + stepCost := by
    have hmax : max (D + 1) D = D + 1 := max_eq_left (by omega)
    rw [hmax] at hl₂
    dsimp only [stepCost]
    have : 3 * (M * (D + D)) ≤ 6 * (M * (D + 1)) := by nlinarith
    have h4eq : 4 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) =
        2 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) +
        2 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) := by ring
    omega
  refine ⟨P ⟨k₀, hk₀⟩, L₄, hL₄, hp₀.trans (hp₁.trans (hp₂.trans (hp₃.trans hp₄))), ?_,
    (hP ⟨k₀, hk₀⟩).1, (hP ⟨k₀, hk₀⟩).2.1, hlk₀ ▸ (hP ⟨k₀, hk₀⟩).2.2⟩
  have hmul : (s + m + 2) * stepCost =
      stepCost + m * stepCost + s * stepCost + stepCost := by ring
  dsimp only [stepCost] at hl₃ hl₄ hL₂_le hmul ⊢
  omega

end PaperLib.Computability
