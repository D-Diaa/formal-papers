/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.KazhdanLusztig.WeightPartition
public import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module

import TauCeti.RepresentationTheory.Symmetric.Specht.Dominance

/-!
# Dipper–James Quantum Characteristic and Specht Homomorphism Spaces

This module develops Gaussian quantum integers, the Dipper–James quantum characteristic of a Hecke
parameter, right-multiplication homomorphisms on parabolic Hecke permutation modules, and the
Carter–Lusztig / Dipper–James dominance triangularity and diagonal homomorphism-splitting theory for
Specht modules in `PaperLib.RepresentationTheory.KazhdanLusztig`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Quantum integers and Dipper–James quantum characteristic**: Gaussian integers
   `[k]_q = ∑ i < k, q^i` (`quantumNat`), additive and multiplicative recurrences, the cyclotomic
   identity `(q - 1) [k]_q = q^k - 1`, minimal vanishing order `quantumChar`, equivalence with
   `IsQuantumRootOfUnity`, the finite Hecke semisimplicity bound, and explicit evaluations at
   `q = ± 1 ∈ ℤ`.
2. **Parabolic Hecke permutation module homomorphisms**: canonical left Hecke-linear surjection
   `x ↦ x C_J(q)` (`rightMulToPermutationModule`) onto `TauCeti.TypeAHeckeAlgebra.permutationModule`
   and induced intertwiners `M^{J₁} → M^{J₂}` (`permutationModuleRightMulHom`) via right
   multiplication.
3. **Dominance triangularity, pairwise non-isomorphism, and diagonal Hom splitting**: vanishing of
   `S^λ →ₗ[A] M^μ` outside dominance `λ ⊵ μ` (`IsDominanceTriangularHomFamily`), pairwise
   non-isomorphism of nontrivial Specht modules embedding into permutation modules
   (`eq_of_specht_iso`), diagonal `R`-linear identification
   `(S^λ →ₗ[A] S^λ) ≃ₗ[R] (S^λ →ₗ[A] M^λ)` under kernel vanishing (`homEquivSelfHom`), direct
   bridge to `TauCeti.dominates_of_intertwiningMap_ne_zero`, and `[Nontrivial]` positive and
   negative realizations (`SpechtIdempModule`, `UpperDomPermModule`).

## Main definitions

Inside `PaperLib.RepresentationTheory.KazhdanLusztig`:

* `quantumNat`: Gaussian quantum integers `[k]_q`.
* `IsQuantumRootOfUnity`, `quantumChar`: quantum root-of-unity order and the Dipper–James quantum
  characteristic `e(q)`.
* `rightMulToPermutationModule`, `permutationModuleRightMulHom`: right-multiplication intertwiners
  for parabolic Hecke permutation modules.
* `IsDominanceTriangularHomFamily`, `homEquivSelfHom`, `homEquivRingOfScalarEnd`:
  dominance-triangular homomorphism families and diagonal Hom-space equivalences.
* `SpechtIdempModule`, `UpperDomPermModule`: coordinate-idempotent and upper-dominance witness
  modules over `WeightPart n → R`.

## Main results

Inside `PaperLib.RepresentationTheory.KazhdanLusztig`:

* `quantumNat_add`, `quantumNat_mul`, `mul_sub_one_quantumNat`: additive, multiplicative, and
  telescoping identities for Gaussian quantum integers.
* `quantumChar_eq_zero_iff`, `quantumNat_quantumChar_eq_zero`,
  `quantumNat_ne_zero_of_lt_quantumChar`, `isQuantumRootOfUnity_iff_quantumChar_eq`,
  `quantumChar_eq_zero_or_lt_of_forall_isUnit`, `forall_isUnit_quantumNat_iff`: characterization of
  the Dipper–James quantum characteristic and semisimplicity unit criterion.
* `rightMulToPermutationModule_Tw_eq_basis`, `surjective_rightMulToPermutationModule`,
  `rightMulToPermutationModule_ne_zero`, `permutationModuleRightMulHom_one`: surjectivity, basis
  correspondence, nonvanishing, and identity law for parabolic Hecke intertwiners.
* `dominates_of_hom_ne_zero`, `eq_of_specht_iso`,
  `dominates_of_symmetricSpecht_intertwiningMap_ne_zero`, `hom_eq_zero_of_sub_quot_hom_eq_zero`:
  dominance triangularity, pairwise non-isomorphism, rational symmetric-group Specht bridge, and
  filtration Hom-vanishing.
* `isDominanceTriangularHomFamily_spechtIdempModule`, `spechtIdempHomEquiv`,
  `not_isDominanceTriangularHomFamily_constFull`: positive diagonal-splitting realization and
  sharpness counterexample.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*, Proc.
  London Math. Soc. (3) **52** (1986), 20–52, Sections 2–4.
* A. Mathas, *Iwahori-Hecke Algebras and Schur Algebras of the Symmetric Group*, University
  Lecture Series **15**, American Mathematical Society (1999), Chapters 2–4.
* [C. Kassel, *Quantum groups*][Kassel1995] (1995), Graduate Texts in Mathematics **155**,
  Springer-Verlag, New York, Chapter IV (§IV.2), ISBN 0-387-94370-6, MR1321145,
  doi:10.1007/978-1-4612-0783-2.
* [A. Björner and F. Brenti, *Combinatorics of Coxeter groups*][bjorner2005] (2005), Graduate
  Texts in Mathematics **231**, Springer, New York, Chapters 1–2, ISBN 3-540-44238-3, MR2133266.
* C. W. Curtis and I. Reiner, *Methods of Representation Theory, With Applications to Finite Groups
  and Orders, Vol. I* (1981), Wiley, Sections 11 and 67, ISBN 0-471-18994-4.
* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions* (2001), 2nd ed., Graduate Texts in Mathematics **203**, Springer-Verlag, New York,
  Section 2.4, ISBN 978-0-387-95067-9.

## Tags

Iwahori–Hecke algebra, quantum characteristic, Gaussian quantum integer, parabolic permutation
module, Specht module, dominance order
-/

public section

namespace PaperLib.RepresentationTheory.KazhdanLusztig

section QuantumIntegers

section Semiring

variable {R : Type*} [Semiring R]

/-- The Gaussian quantum integer $[k]_q = \sum_{i = 0}^{k - 1} q^i$ associated to a parameter
`q : R` and a natural number `k : ℕ`. -/
def quantumNat (q : R) (k : ℕ) : R :=
  ∑ i ∈ Finset.range k, q ^ i

/-- Definitional formula for `quantumNat q k`. -/
theorem quantumNat_def (q : R) (k : ℕ) : quantumNat q k = ∑ i ∈ Finset.range k, q ^ i := by rfl

/-- The zero-th Gaussian quantum integer $[0]_q$ vanishes. -/
@[simp, grind =]
theorem quantumNat_zero (q : R) : quantumNat q 0 = 0 :=
  geom_sum_zero q

/-- The first Gaussian quantum integer $[1]_q$ equals `1`. -/
@[simp, grind =]
theorem quantumNat_one (q : R) : quantumNat q 1 = 1 :=
  geom_sum_one q

/-- The second Gaussian quantum integer $[2]_q$ equals `1 + q`. -/
@[simp, grind =]
theorem quantumNat_two (q : R) : quantumNat q 2 = 1 + q :=
  geom_sum_two.trans (add_comm q 1)

/-- Right-step recurrence $[k + 1]_q = [k]_q + q^k$ for Gaussian quantum integers. -/
theorem quantumNat_succ (q : R) (k : ℕ) : quantumNat q (k + 1) = quantumNat q k + q ^ k :=
  Finset.sum_range_succ (q ^ ·) k

/-- Left-step Horner recurrence $[k + 1]_q = 1 + q [k]_q$ for Gaussian quantum integers. -/
theorem quantumNat_succ' (q : R) (k : ℕ) : quantumNat q (k + 1) = 1 + q * quantumNat q k :=
  geom_sum_succ.trans (add_comm _ 1)

/-- Addition law $[m + n]_q = [m]_q + q^m [n]_q$ for Gaussian quantum integers. -/
theorem quantumNat_add (q : R) (m n : ℕ) :
    quantumNat q (m + n) = quantumNat q m + q ^ m * quantumNat q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, quantumNat_succ, ih, quantumNat_succ, mul_add, ← pow_add, add_assoc]

private lemma commute_quantumNat_pow (q : R) (m k : ℕ) :
    Commute (quantumNat q m) (q ^ k) :=
  Commute.sum_left _ _ _ fun i _ ↦ (Commute.pow_self q i).pow_right k

/-- Multiplicative tower law $[m n]_q = [m]_q [n]_{q^m}$ for Gaussian quantum integers. -/
theorem quantumNat_mul (q : R) (m n : ℕ) :
    quantumNat q (m * n) = quantumNat q m * quantumNat (q ^ m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, quantumNat_add, ih, quantumNat_succ, mul_add, ← pow_mul,
      (commute_quantumNat_pow q m (m * n)).eq]

/-- At `q = 1`, the `k`-th Gaussian quantum integer reduces to `(k : R)`. -/
@[simp, grind =]
theorem quantumNat_one_param (k : ℕ) : quantumNat (1 : R) k = (k : R) :=
  one_geom_sum k

/-- At `q = 0`, every positive Gaussian quantum integer $[k + 1]_0$ equals `1`. -/
@[simp, grind =]
theorem quantumNat_zero_param_succ (k : ℕ) : quantumNat (0 : R) (k + 1) = 1 :=
  (zero_geom_sum (n := k + 1)).trans (ite_eq_right k.succ_ne_zero)

/-- Semiring homomorphisms preserve Gaussian quantum integers. -/
theorem map_quantumNat {S : Type*} [Semiring S] (φ : R →+* S) (q : R) (k : ℕ) :
    φ (quantumNat q k) = quantumNat (φ q) k :=
  RingHom.map_geom_sum q k φ

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Right telescoping identity $[k]_q (q - 1) = q^k - 1$ over any ring `R`. -/
theorem quantumNat_mul_sub_one (q : R) (k : ℕ) : quantumNat q k * (q - 1) = q ^ k - 1 :=
  geom_sum_mul q k

/-- Left telescoping identity $(q - 1) [k]_q = q^k - 1$ over any ring `R`. -/
theorem mul_sub_one_quantumNat (q : R) (k : ℕ) : (q - 1) * quantumNat q k = q ^ k - 1 :=
  mul_geom_sum q k

/-- At `q = -1`, every even Gaussian quantum integer $[2m]_{-1}$ vanishes. -/
@[simp]
theorem quantumNat_neg_one_two_mul (m : ℕ) : quantumNat (-1 : R) (2 * m) = 0 :=
  (neg_one_geom_sum (n := 2 * m)).trans (ite_eq_left (even_two_mul m))

/-- At `q = -1`, every odd Gaussian quantum integer $[2m + 1]_{-1}$ equals `1`. -/
@[simp]
theorem quantumNat_neg_one_two_mul_add_one (m : ℕ) :
    quantumNat (-1 : R) (2 * m + 1) = 1 :=
  (neg_one_geom_sum (n := 2 * m + 1)).trans
    (ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)))

end Ring

end QuantumIntegers

section QuantumCharacteristic

section Semiring

variable {R : Type*} [Semiring R]

/-- Predicate asserting that `e : ℕ` is the minimal positive vanishing order of the Gaussian quantum
integers $[k]_q$ at `q : R`: `0 < e`, `[e]_q = 0`, and `[k]_q ≠ 0` for all `0 < k < e`. -/
def IsQuantumRootOfUnity (q : R) (e : ℕ) : Prop :=
  0 < e ∧ quantumNat q e = 0 ∧ ∀ k : ℕ, 0 < k → k < e → quantumNat q k ≠ 0

/-- Definitional characterization of `IsQuantumRootOfUnity q e`. -/
theorem isQuantumRootOfUnity_iff (q : R) (e : ℕ) :
    IsQuantumRootOfUnity q e ↔
      0 < e ∧ quantumNat q e = 0 ∧ ∀ k : ℕ, 0 < k → k < e → quantumNat q k ≠ 0 :=
  Iff.rfl

/-- Positivity of the quantum root-of-unity order `e`. -/
theorem IsQuantumRootOfUnity.pos {q : R} {e : ℕ} (h : IsQuantumRootOfUnity q e) : 0 < e :=
  h.1

/-- Vanishing of `[e]_q` at the quantum root-of-unity order `e`. -/
theorem IsQuantumRootOfUnity.quantumNat_eq_zero {q : R} {e : ℕ} (h : IsQuantumRootOfUnity q e) :
    quantumNat q e = 0 :=
  h.2.1

/-- Non-vanishing of `[k]_q` for `0 < k < e`. -/
theorem IsQuantumRootOfUnity.quantumNat_ne_zero {q : R} {e k : ℕ} (h : IsQuantumRootOfUnity q e)
    (hk0 : 0 < k) (hke : k < e) : quantumNat q k ≠ 0 :=
  h.2.2 k hk0 hke

/-- Every multiple `e * m` of a quantum root-of-unity order `e` has vanishing quantum integer. -/
theorem IsQuantumRootOfUnity.quantumNat_mul_eq_zero {q : R} {e : ℕ}
    (h : IsQuantumRootOfUnity q e) (m : ℕ) : quantumNat q (e * m) = 0 := by
  rw [quantumNat_mul, h.quantumNat_eq_zero, zero_mul]

/-- The minimal positive quantum vanishing order `e` of `q`, when it exists, is unique. -/
theorem IsQuantumRootOfUnity.unique {q : R} {e₁ e₂ : ℕ}
    (h₁ : IsQuantumRootOfUnity q e₁) (h₂ : IsQuantumRootOfUnity q e₂) : e₁ = e₂ := by
  rcases lt_trichotomy e₁ e₂ with hlt | rfl | hgt
  · exact absurd h₁.quantumNat_eq_zero (h₂.quantumNat_ne_zero h₁.pos hlt)
  · rfl
  · exact absurd h₂.quantumNat_eq_zero (h₁.quantumNat_ne_zero h₂.pos hgt)

/-- Over a nontrivial semiring, any quantum root-of-unity order satisfies `2 ≤ e`. -/
theorem IsQuantumRootOfUnity.two_le [Nontrivial R] {q : R} {e : ℕ}
    (h : IsQuantumRootOfUnity q e) : 2 ≤ e := by
  have he0 : 0 < e := h.pos
  have he1 : e ≠ 1 := by
    rintro rfl
    have h1 := h.quantumNat_eq_zero
    rw [quantumNat_one] at h1
    exact one_ne_zero h1
  omega

/-- The Dipper–James quantum characteristic $e(q) \in \mathbb{N}$ of `q : R`, defined as the least
positive integer `e` with `[e]_q = 0`, or `0` if no positive quantum integer vanishes. -/
noncomputable def quantumChar (q : R) : ℕ :=
  sInf {e : ℕ | 0 < e ∧ quantumNat q e = 0}

/-- Definitional formula for `quantumChar q`. -/
theorem quantumChar_def (q : R) :
    quantumChar q = sInf {d : ℕ | 0 < d ∧ quantumNat q d = 0} := by
  rfl

/-- The Dipper–James quantum characteristic `quantumChar q` equals `0` if and only if `[e]_q ≠ 0`
for every positive integer `e`. -/
theorem quantumChar_eq_zero_iff (q : R) :
    quantumChar q = 0 ↔ ∀ e > 0, quantumNat q e ≠ 0 := by
  rw [quantumChar, Nat.sInf_eq_zero]
  constructor
  · rintro (⟨h0, _⟩ | hemp)
    · omega
    · intro e he hqe
      have hmem : e ∈ ({d : ℕ | 0 < d ∧ quantumNat q d = 0} : Set ℕ) := ⟨he, hqe⟩
      rw [hemp] at hmem
      exact hmem
  · intro hall
    right
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact hall e

/-- The Dipper–James quantum characteristic `quantumChar q` is strictly positive if and only if some
positive Gaussian quantum integer `[e]_q` vanishes. -/
theorem quantumChar_pos_iff (q : R) :
    0 < quantumChar q ↔ ∃ e > 0, quantumNat q e = 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, quantumChar_eq_zero_iff]
  push Not
  rfl

/-- Whenever `0 < quantumChar q`, the Gaussian quantum integer at `quantumChar q` vanishes. -/
theorem quantumNat_quantumChar_eq_zero {q : R} (hq : 0 < quantumChar q) :
    quantumNat q (quantumChar q) = 0 := by
  obtain ⟨e, he0, he⟩ := (quantumChar_pos_iff q).mp hq
  have hne : ({d : ℕ | 0 < d ∧ quantumNat q d = 0} : Set ℕ).Nonempty := ⟨e, he0, he⟩
  exact (Nat.sInf_mem hne).2

/-- Any positive vanishing index `e` of `quantumNat q` bounds `quantumChar q` from above. -/
theorem quantumChar_le_of_quantumNat_eq_zero {q : R} {e : ℕ} (he0 : 0 < e)
    (he : quantumNat q e = 0) : quantumChar q ≤ e :=
  Nat.sInf_le ⟨he0, he⟩

/-- For every `0 < k < quantumChar q`, the Gaussian quantum integer `[k]_q` is non-zero. -/
theorem quantumNat_ne_zero_of_lt_quantumChar {q : R} {k : ℕ} (hk0 : 0 < k)
    (hk : k < quantumChar q) : quantumNat q k ≠ 0 := by
  intro hqk
  exact not_le_of_gt hk (quantumChar_le_of_quantumNat_eq_zero hk0 hqk)

/-- Whenever `0 < quantumChar q`, the parameter `q` has quantum root-of-unity order
`quantumChar q`. -/
theorem isQuantumRootOfUnity_quantumChar {q : R} (hq : 0 < quantumChar q) :
    IsQuantumRootOfUnity q (quantumChar q) :=
  ⟨hq, quantumNat_quantumChar_eq_zero hq,
    fun _ hk0 hk ↦ quantumNat_ne_zero_of_lt_quantumChar hk0 hk⟩

/-- Over a nontrivial semiring, `0 < quantumChar q` implies `2 ≤ quantumChar q`. -/
theorem two_le_quantumChar_of_pos [Nontrivial R] {q : R} (hq : 0 < quantumChar q) :
    2 ≤ quantumChar q :=
  (isQuantumRootOfUnity_quantumChar hq).two_le

/-- Equivalence between `IsQuantumRootOfUnity q e` and `quantumChar q = e ∧ 0 < e`. -/
theorem isQuantumRootOfUnity_iff_quantumChar_eq (q : R) (e : ℕ) :
    IsQuantumRootOfUnity q e ↔ quantumChar q = e ∧ 0 < e := by
  constructor
  · intro h
    have hpos : 0 < quantumChar q :=
      (quantumChar_pos_iff q).mpr ⟨e, h.pos, h.quantumNat_eq_zero⟩
    exact ⟨(isQuantumRootOfUnity_quantumChar hpos).unique h, h.pos⟩
  · rintro ⟨rfl, hpos⟩
    exact isQuantumRootOfUnity_quantumChar hpos

/-- Dipper–James semisimplicity bound: over a nontrivial semiring `R`, if `[k]_q` is a unit in `R`
for every `1 ≤ k ≤ n`, then either `quantumChar q = 0` or `n < quantumChar q`. -/
theorem quantumChar_eq_zero_or_lt_of_forall_isUnit [Nontrivial R] (q : R) (n : ℕ)
    (h : ∀ k : ℕ, 0 < k → k ≤ n → IsUnit (quantumNat q k)) :
    quantumChar q = 0 ∨ n < quantumChar q := by
  rcases Nat.eq_zero_or_pos (quantumChar q) with h0 | hpos
  · exact Or.inl h0
  · right
    by_contra hle
    have hle' : quantumChar q ≤ n := Nat.not_lt.mp hle
    have hu := h (quantumChar q) hpos hle'
    rw [quantumNat_quantumChar_eq_zero hpos] at hu
    exact not_isUnit_zero hu

/-- Over a characteristic-zero semiring, `quantumChar (1 : R) = 0`. -/
@[simp]
theorem quantumChar_one_of_charZero [CharZero R] : quantumChar (1 : R) = 0 := by
  rw [quantumChar_eq_zero_iff]
  intro e he
  rw [quantumNat_one_param]
  exact Nat.cast_ne_zero.mpr he.ne'

end Semiring

section DivisionRing

/-- Over a division ring `K`, invertibility of `[k]_q` for all `1 ≤ k ≤ n` is equivalent to
`quantumChar q = 0 ∨ n < quantumChar q`. -/
theorem forall_isUnit_quantumNat_iff {K : Type*} [DivisionRing K] (q : K) (n : ℕ) :
    (∀ k : ℕ, 0 < k → k ≤ n → IsUnit (quantumNat q k)) ↔
      (quantumChar q = 0 ∨ n < quantumChar q) := by
  refine ⟨quantumChar_eq_zero_or_lt_of_forall_isUnit q n, ?_⟩
  rintro (h0 | hlt) k hk0 hkn
  · exact ((quantumChar_eq_zero_iff q).mp h0 k hk0).isUnit
  · exact (quantumNat_ne_zero_of_lt_quantumChar hk0 (lt_of_le_of_lt hkn hlt)).isUnit

end DivisionRing

section ConcreteWitnesses

/-- At `q = 1 ∈ ℤ`, the Dipper–James quantum characteristic vanishes. -/
theorem quantumChar_one_int : quantumChar (1 : ℤ) = 0 :=
  quantumChar_one_of_charZero

/-- Positive witness: `-1 ∈ ℤ` has quantum root-of-unity order `2`. -/
theorem isQuantumRootOfUnity_neg_one_int : IsQuantumRootOfUnity (-1 : ℤ) 2 := by
  refine ⟨by decide, ?_, fun k hk0 hk2 ↦ ?_⟩
  · exact quantumNat_neg_one_two_mul 1
  · have hk1 : k = 1 := by omega
    subst hk1
    simp

/-- At `q = -1 ∈ ℤ`, the Dipper–James quantum characteristic equals `2`. -/
@[simp]
theorem quantumChar_neg_one_int : quantumChar (-1 : ℤ) = 2 :=
  ((isQuantumRootOfUnity_iff_quantumChar_eq (-1 : ℤ) 2).mp isQuantumRootOfUnity_neg_one_int).1

/-- Negative witness: `1 ∈ ℤ` does not have quantum root-of-unity order `2`. -/
theorem not_isQuantumRootOfUnity_one_int : ¬ IsQuantumRootOfUnity (1 : ℤ) 2 := by
  rw [isQuantumRootOfUnity_iff_quantumChar_eq, quantumChar_one_int]
  decide

end ConcreteWitnesses

end QuantumCharacteristic

section ParabolicPermutationHomomorphisms

open CoxeterSystem TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)

/-- Canonical left `TauCeti.TypeAHeckeAlgebra R q n`-linear homomorphism sending `x` to
`x * parabolicEigenSum cs J (q : R)` inside the parabolic Hecke permutation module
`TauCeti.TypeAHeckeAlgebra.permutationModule cs J`. -/
noncomputable def rightMulToPermutationModule (J : Set (Fin (n - 1)))
    [Finite (cs.parabolic J)] :
    TauCeti.TypeAHeckeAlgebra R q n →ₗ[TauCeti.TypeAHeckeAlgebra R q n]
      permutationModule (q := q) cs J where
  toFun x := ⟨x * parabolicEigenSum cs J (q : R), (mem_permutationModule_iff cs J _).mpr ⟨x, rfl⟩⟩
  map_add' x y := Subtype.ext (add_mul x y _)
  map_smul' h x := Subtype.ext (mul_assoc h x _)

/-- Coercion to `TauCeti.TypeAHeckeAlgebra R q n` of `rightMulToPermutationModule cs J x`. -/
@[simp, grind =]
theorem coe_rightMulToPermutationModule_apply (J : Set (Fin (n - 1))) [Finite (cs.parabolic J)]
    (x : TauCeti.TypeAHeckeAlgebra R q n) :
    (rightMulToPermutationModule (q := q) cs J x : TauCeti.TypeAHeckeAlgebra R q n) =
      x * parabolicEigenSum cs J (q : R) := by rfl

/-- At `1`, `rightMulToPermutationModule cs J` evaluates to `parabolicEigenSum cs J (q : R)`. -/
theorem coe_rightMulToPermutationModule_one (J : Set (Fin (n - 1))) [Finite (cs.parabolic J)] :
    (rightMulToPermutationModule (q := q) cs J 1 : TauCeti.TypeAHeckeAlgebra R q n) =
      parabolicEigenSum cs J (q : R) :=
  one_mul _

/-- Evaluating `rightMulToPermutationModule` on `Tw q cs d` for a minimal left coset representative
`d` recovers the standard coset basis vector `permutationModuleBasis cs J d`. -/
theorem rightMulToPermutationModule_Tw_eq_basis (J : Set (Fin (n - 1))) [Finite (cs.parabolic J)]
    (d : {d : W // cs.IsMinimalCosetRep J d}) :
    rightMulToPermutationModule (q := q) cs J (Tw q cs d) = permutationModuleBasis cs J d := by
  apply Subtype.ext
  rw [coe_rightMulToPermutationModule_apply, coe_permutationModuleBasis]

/-- The canonical right-multiplication map `rightMulToPermutationModule cs J` is surjective onto
`permutationModule cs J`. -/
theorem surjective_rightMulToPermutationModule (J : Set (Fin (n - 1))) [Finite (cs.parabolic J)] :
    Function.Surjective (rightMulToPermutationModule (q := q) cs J) := by
  rintro ⟨x, hx⟩
  obtain ⟨y, hy⟩ := (mem_permutationModule_iff cs J x).mp hx
  exact ⟨y, Subtype.ext hy⟩

/-- Over every nontrivial commutative ring `R`, `rightMulToPermutationModule cs J` is non-zero. -/
theorem rightMulToPermutationModule_ne_zero [Nontrivial R] (J : Set (Fin (n - 1)))
    [Finite (cs.parabolic J)] :
    rightMulToPermutationModule (q := q) cs J ≠ 0 := by
  intro h
  have h1 := congrArg (fun f ↦ (f 1 : TauCeti.TypeAHeckeAlgebra R q n)) h
  simp only [coe_rightMulToPermutationModule_one, LinearMap.zero_apply, ZeroMemClass.coe_zero] at h1
  exact parabolicEigenSum_ne_zero cs J (q : R) h1

/-- Right multiplication by an element `z : TauCeti.TypeAHeckeAlgebra R q n` satisfying
`parabolicEigenSum cs J₁ (q : R) * z ∈ permutationModule cs J₂` induces a left Hecke-module
homomorphism between the parabolic permutation modules `M^{J₁} → M^{J₂}`. -/
noncomputable def permutationModuleRightMulHom (J₁ J₂ : Set (Fin (n - 1)))
    [Finite (cs.parabolic J₁)] [Finite (cs.parabolic J₂)] (z : TauCeti.TypeAHeckeAlgebra R q n)
    (hz : parabolicEigenSum cs J₁ (q : R) * z ∈ permutationModule cs J₂) :
    permutationModule (q := q) cs J₁ →ₗ[TauCeti.TypeAHeckeAlgebra R q n]
      permutationModule (q := q) cs J₂ where
  toFun x := ⟨(x : TauCeti.TypeAHeckeAlgebra R q n) * z, by
    obtain ⟨y, hy⟩ := (mem_permutationModule_iff cs J₁ x.1).mp x.2
    obtain ⟨u, hu⟩ := (mem_permutationModule_iff cs J₂ _).mp hz
    exact (mem_permutationModule_iff cs J₂ _).mpr ⟨y * u, by rw [← hy, mul_assoc, hu, ← mul_assoc]⟩⟩
  map_add' x y := Subtype.ext (add_mul x.1 y.1 z)
  map_smul' h x := Subtype.ext (mul_assoc h x.1 z)

/-- Coercion to `TauCeti.TypeAHeckeAlgebra R q n` of
`permutationModuleRightMulHom cs J₁ J₂ z hz x`. -/
@[simp, grind =]
theorem coe_permutationModuleRightMulHom_apply (J₁ J₂ : Set (Fin (n - 1)))
    [Finite (cs.parabolic J₁)] [Finite (cs.parabolic J₂)] (z : TauCeti.TypeAHeckeAlgebra R q n)
    (hz : parabolicEigenSum cs J₁ (q : R) * z ∈ permutationModule cs J₂)
    (x : permutationModule (q := q) cs J₁) :
    (permutationModuleRightMulHom cs J₁ J₂ z hz x : TauCeti.TypeAHeckeAlgebra R q n) =
      (x : TauCeti.TypeAHeckeAlgebra R q n) * z := by rfl

/-- Right multiplication by `1` induces the identity endomorphism on `permutationModule cs J`. -/
@[simp]
theorem permutationModuleRightMulHom_one (J : Set (Fin (n - 1))) [Finite (cs.parabolic J)]
    (h1 : parabolicEigenSum cs J (q : R) * 1 ∈ permutationModule cs J) :
    permutationModuleRightMulHom cs J J 1 h1 = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext (mul_one x.1)

end ParabolicPermutationHomomorphisms

section SpechtDominanceTriangularity

section Semiring

variable {n : ℕ}

/-- Dominance triangularity of homomorphism spaces from a partition-indexed family `S` of Specht
modules into a partition-indexed family `M` of permutation modules over `A`: whenever `lam` does not
dominate `μ`, the homomorphism space `S lam →ₗ[A] M μ` is a subsingleton (hence vanishes). -/
def IsDominanceTriangularHomFamily (A : Type*) [Semiring A] (S M : WeightPart n → Type*)
    [∀ lam, AddCommMonoid (S lam)] [∀ lam, Module A (S lam)]
    [∀ μ, AddCommMonoid (M μ)] [∀ μ, Module A (M μ)] : Prop :=
  ∀ ⦃lam μ : WeightPart n⦄, ¬ lam.Dominates μ → Subsingleton (S lam →ₗ[A] M μ)

/-- Definitional characterization of `IsDominanceTriangularHomFamily`. -/
theorem isDominanceTriangularHomFamily_iff (A : Type*) [Semiring A] (S M : WeightPart n → Type*)
    [∀ lam, AddCommMonoid (S lam)] [∀ lam, Module A (S lam)]
    [∀ μ, AddCommMonoid (M μ)] [∀ μ, Module A (M μ)] :
    IsDominanceTriangularHomFamily A S M ↔
      ∀ ⦃lam μ : WeightPart n⦄, ¬ lam.Dominates μ → Subsingleton (S lam →ₗ[A] M μ) :=
  Iff.rfl

section FixedFamily

variable {A : Type*} [Semiring A] {S M : WeightPart n → Type*}
  [∀ lam, AddCommMonoid (S lam)] [∀ lam, Module A (S lam)]
  [∀ μ, AddCommMonoid (M μ)] [∀ μ, Module A (M μ)]

/-- Under `IsDominanceTriangularHomFamily A S M`, every `A`-linear map `S lam →ₗ[A] M μ` vanishes
when `¬ lam.Dominates μ`. -/
theorem IsDominanceTriangularHomFamily.hom_eq_zero_of_not_dominates
    (hDom : IsDominanceTriangularHomFamily A S M) {lam μ : WeightPart n}
    (hnot : ¬ lam.Dominates μ) (f : S lam →ₗ[A] M μ) : f = 0 :=
  have := hDom hnot
  Subsingleton.elim f 0

/-- Under `IsDominanceTriangularHomFamily A S M`, existence of a non-zero `A`-linear homomorphism
`f : S lam →ₗ[A] M μ` forces `lam.Dominates μ`. -/
theorem dominates_of_hom_ne_zero (hDom : IsDominanceTriangularHomFamily A S M)
    {lam μ : WeightPart n} {f : S lam →ₗ[A] M μ} (hf : f ≠ 0) : lam.Dominates μ := by
  by_contra hnot
  exact hf (hDom.hom_eq_zero_of_not_dominates hnot f)

/-- Dipper–James pairwise non-isomorphism theorem: if each `S μ` embeds `A`-linearly into `M μ`,
`IsDominanceTriangularHomFamily A S M` holds, and `S lam` is nontrivial, then any `A`-linear
isomorphism `S lam ≃ₗ[A] S μ` forces `lam = μ` via antisymmetry of partition dominance. -/
theorem eq_of_specht_iso (hDom : IsDominanceTriangularHomFamily A S M)
    (ι : ∀ μ, S μ →ₗ[A] M μ) (hι : ∀ μ, Function.Injective (ι μ))
    {lam μ : WeightPart n} [Nontrivial (S lam)] (e : S lam ≃ₗ[A] S μ) :
    lam = μ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : S lam)
  have hf₁ : (ι μ).comp e.toLinearMap ≠ 0 := by
    intro h0
    have hx0 : ι μ (e x) = 0 := LinearMap.congr_fun h0 x
    have hex0 : e x = 0 := hι μ (hx0.trans (map_zero (ι μ)).symm)
    exact hx (e.injective (hex0.trans (map_zero e).symm))
  have hf₂ : (ι lam).comp e.symm.toLinearMap ≠ 0 := by
    intro h0
    have hy0 : ι lam (e.symm (e x)) = 0 := LinearMap.congr_fun h0 (e x)
    rw [LinearEquiv.symm_apply_apply] at hy0
    exact hx (hι lam (hy0.trans (map_zero (ι lam)).symm))
  exact WeightPart.Dominates.antisymm
    (dominates_of_hom_ne_zero hDom hf₁)
    (dominates_of_hom_ne_zero hDom hf₂)

end FixedFamily

/-- Dominance triangularity transfers across componentwise `A`-linear equivalences. -/
theorem IsDominanceTriangularHomFamily.congr_equiv {A : Type*} [Semiring A]
    {S M S' M' : WeightPart n → Type*}
    [∀ lam, AddCommMonoid (S lam)] [∀ lam, Module A (S lam)]
    [∀ μ, AddCommMonoid (M μ)] [∀ μ, Module A (M μ)]
    [∀ lam, AddCommMonoid (S' lam)] [∀ lam, Module A (S' lam)]
    [∀ μ, AddCommMonoid (M' μ)] [∀ μ, Module A (M' μ)]
    (eS : ∀ lam, S lam ≃ₗ[A] S' lam) (eM : ∀ μ, M μ ≃ₗ[A] M' μ) :
    IsDominanceTriangularHomFamily A S M ↔ IsDominanceTriangularHomFamily A S' M' := by
  refine ⟨fun h lam μ hnot ↦ ⟨fun f g ↦ ?_⟩, fun h lam μ hnot ↦ ⟨fun f g ↦ ?_⟩⟩
  · have hfg : (eM μ).symm.toLinearMap.comp (f.comp (eS lam).toLinearMap) =
        (eM μ).symm.toLinearMap.comp (g.comp (eS lam).toLinearMap) :=
      @Subsingleton.elim _ (h hnot) _ _
    ext x
    exact (eM μ).symm.injective (by simpa using LinearMap.congr_fun hfg ((eS lam).symm x))
  · have hfg : (eM μ).toLinearMap.comp (f.comp (eS lam).symm.toLinearMap) =
        (eM μ).toLinearMap.comp (g.comp (eS lam).symm.toLinearMap) :=
      @Subsingleton.elim _ (h hnot) _ _
    ext x
    exact (eM μ).injective (by simpa using LinearMap.congr_fun hfg (eS lam x))

end Semiring

section DiagonalHomSplitting

section SubQuotVanishing

variable {A : Type*} [Ring A]

/-- Short-exact / filtration Hom-vanishing lemma: if a submodule `N ≤ P` and its quotient `P ⧸ N`
both admit no non-zero `A`-linear map from `S₀`, then `P` itself admits no non-zero `A`-linear map
from `S₀`. -/
theorem hom_eq_zero_of_sub_quot_hom_eq_zero {S₀ P : Type*}
    [AddCommGroup S₀] [Module A S₀] [AddCommGroup P] [Module A P] (N : Submodule A P)
    (hN : ∀ g : S₀ →ₗ[A] N, g = 0) (hQ : ∀ g : S₀ →ₗ[A] (P ⧸ N), g = 0) (f : S₀ →ₗ[A] P) :
    f = 0 := by
  have hcomp : N.mkQ.comp f = 0 := hQ (N.mkQ.comp f)
  have hmem : ∀ x : S₀, f x ∈ N := fun x ↦ by
    rw [← Submodule.ker_mkQ N, LinearMap.mem_ker]
    exact LinearMap.congr_fun hcomp x
  have hcod : f.codRestrict N hmem = 0 := hN (f.codRestrict N hmem)
  ext x
  exact congrArg Subtype.val (LinearMap.congr_fun hcod x)

end SubQuotVanishing

section FamilySplitting

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

variable {n : ℕ} {S M : WeightPart n → Type*}
  [∀ ξ, AddCommGroup (S ξ)] [∀ ξ, Module R (S ξ)] [∀ ξ, Module A (S ξ)]
  [∀ ξ, IsScalarTower R A (S ξ)]
  [∀ μ, AddCommGroup (M μ)] [∀ μ, Module R (M μ)] [∀ μ, Module A (M μ)]
  [∀ μ, IsScalarTower R A (M μ)]

/-- Dipper–James diagonal Hom-space isomorphism: if `ι : S lam →ₗ[A] M lam` and
`π : M lam →ₗ[A] S lam` satisfy `π ∘ₗ ι = id` and `ker π` admits no non-zero `A`-linear map from
`S lam`, then post-composition with `ι` and `π` defines mutually inverse `R`-linear equivalences
between `S lam →ₗ[A] S lam` and `S lam →ₗ[A] M lam`. -/
def homEquivSelfHom {lam : WeightPart n} (ι : S lam →ₗ[A] M lam) (π : M lam →ₗ[A] S lam)
    (hsplit : π.comp ι = LinearMap.id) (hker : ∀ g : S lam →ₗ[A] LinearMap.ker π, g = 0) :
    (S lam →ₗ[A] S lam) ≃ₗ[R] (S lam →ₗ[A] M lam) where
  toFun φ := ι.comp φ
  invFun ψ := π.comp ψ
  map_add' φ₁ φ₂ := by ext x; simp
  map_smul' r φ := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply]
    rw [← algebraMap_smul A r (φ x), ι.map_smul, algebraMap_smul]
  left_inv φ := by
    dsimp only
    rw [← LinearMap.comp_assoc, hsplit, LinearMap.id_comp]
  right_inv ψ := by
    let δ : S lam →ₗ[A] M lam := ψ - ι.comp (π.comp ψ)
    have hδ : ∀ x : S lam, δ x ∈ LinearMap.ker π := fun x ↦ by
      rw [LinearMap.mem_ker]
      have hπ : π (ι (π (ψ x))) = π (ψ x) := LinearMap.congr_fun hsplit (π (ψ x))
      simp [δ, hπ]
    have hzero : δ.codRestrict (LinearMap.ker π) hδ = 0 :=
      hker (δ.codRestrict (LinearMap.ker π) hδ)
    ext x
    have hx : δ x = 0 := congrArg Subtype.val (LinearMap.congr_fun hzero x)
    exact (sub_eq_zero.mp hx).symm

/-- Forward application of `homEquivSelfHom ι π hsplit hker` composes with `ι`. -/
@[simp, grind =]
theorem homEquivSelfHom_apply {lam : WeightPart n} (ι : S lam →ₗ[A] M lam) (π : M lam →ₗ[A] S lam)
    (hsplit : π.comp ι = LinearMap.id) (hker : ∀ g : S lam →ₗ[A] LinearMap.ker π, g = 0)
    (φ : S lam →ₗ[A] S lam) :
    homEquivSelfHom (R := R) ι π hsplit hker φ = ι.comp φ := by rfl

/-- Inverse application of `homEquivSelfHom ι π hsplit hker` composes with `π`. -/
@[simp, grind =]
theorem homEquivSelfHom_symm_apply {lam : WeightPart n} (ι : S lam →ₗ[A] M lam)
    (π : M lam →ₗ[A] S lam) (hsplit : π.comp ι = LinearMap.id)
    (hker : ∀ g : S lam →ₗ[A] LinearMap.ker π, g = 0) (ψ : S lam →ₗ[A] M lam) :
    (homEquivSelfHom (R := R) ι π hsplit hker).symm ψ = π.comp ψ := by rfl

/-- When the `A`-endomorphism ring of `S lam` is `R`-linearly isomorphic to `R` (scalar rigidity),
the diagonal homomorphism space `S lam →ₗ[A] M lam` is `R`-linearly isomorphic to `R`. -/
def homEquivRingOfScalarEnd {lam : WeightPart n} (eEnd : R ≃ₗ[R] (S lam →ₗ[A] S lam))
    (ι : S lam →ₗ[A] M lam) (π : M lam →ₗ[A] S lam) (hsplit : π.comp ι = LinearMap.id)
    (hker : ∀ g : S lam →ₗ[A] LinearMap.ker π, g = 0) :
    R ≃ₗ[R] (S lam →ₗ[A] M lam) :=
  eEnd.trans (homEquivSelfHom (R := R) ι π hsplit hker)

/-- Forward application of `homEquivRingOfScalarEnd eEnd ι π hsplit hker` sends `r` to
`ι.comp (eEnd r)`. -/
@[simp, grind =]
theorem homEquivRingOfScalarEnd_apply {lam : WeightPart n} (eEnd : R ≃ₗ[R] (S lam →ₗ[A] S lam))
    (ι : S lam →ₗ[A] M lam) (π : M lam →ₗ[A] S lam) (hsplit : π.comp ι = LinearMap.id)
    (hker : ∀ g : S lam →ₗ[A] LinearMap.ker π, g = 0) (r : R) :
    homEquivRingOfScalarEnd eEnd ι π hsplit hker r = ι.comp (eEnd r) := by rfl

/-- Inverse application of `homEquivRingOfScalarEnd eEnd ι π hsplit hker` sends `ψ` to
`eEnd.symm (π.comp ψ)`. -/
@[simp, grind =]
theorem homEquivRingOfScalarEnd_symm_apply {lam : WeightPart n}
    (eEnd : R ≃ₗ[R] (S lam →ₗ[A] S lam)) (ι : S lam →ₗ[A] M lam) (π : M lam →ₗ[A] S lam)
    (hsplit : π.comp ι = LinearMap.id) (hker : ∀ g : S lam →ₗ[A] LinearMap.ker π, g = 0)
    (ψ : S lam →ₗ[A] M lam) :
    (homEquivRingOfScalarEnd eEnd ι π hsplit hker).symm ψ = eEnd.symm (π.comp ψ) := by rfl

end FamilySplitting

end DiagonalHomSplitting

section SymmetricSpechtBridge

/-- `WeightPart.toPartition` of `WeightPart.ofYoungDiagram lam` coincides with
`TauCeti.shapePartition lam`. -/
@[simp]
theorem ofYoungDiagram_toPartition_eq_shapePartition (lam : YoungDiagram) :
    (WeightPart.ofYoungDiagram lam).toPartition = TauCeti.shapePartition lam := by
  ext
  simp

/-- Direct bridge to `TauCeti.dominates_of_intertwiningMap_ne_zero`: a non-zero symmetric-group
intertwiner from the rational Specht module of shape `lam` to the Young permutation module of a
weight partition `μ : WeightPart lam.card` forces `(WeightPart.ofYoungDiagram lam).Dominates μ`. -/
theorem dominates_of_symmetricSpecht_intertwiningMap_ne_zero (lam : YoungDiagram)
    (μ : WeightPart lam.card) {f : Representation.IntertwiningMap
      (TauCeti.spechtSubrepresentation (R := ℚ) lam).toRepresentation
      (TauCeti.permutationModule (R := ℚ) μ.toPartition).ρ} (hf : f ≠ 0) :
    (WeightPart.ofYoungDiagram lam).Dominates μ := by
  rw [← WeightPart.toPartition_dominates_iff, ofYoungDiagram_toPartition_eq_shapePartition]
  exact TauCeti.dominates_of_intertwiningMap_ne_zero μ.toPartition hf

/-- Direct bridge to `TauCeti.intertwiningMap_eq_zero_of_not_dominates`: when
`WeightPart.ofYoungDiagram lam` does not dominate `μ`, the intertwining space into
`TauCeti.permutationModule (R := ℚ) μ.toPartition` is a subsingleton. -/
theorem symmetricSpecht_intertwiningMap_subsingleton_of_not_dominates (lam : YoungDiagram)
    (μ : WeightPart lam.card) (hnot : ¬ (WeightPart.ofYoungDiagram lam).Dominates μ) :
    Subsingleton (Representation.IntertwiningMap
      (TauCeti.spechtSubrepresentation (R := ℚ) lam).toRepresentation
      (TauCeti.permutationModule (R := ℚ) μ.toPartition).ρ) := by
  have hnot' : ¬ (TauCeti.shapePartition lam).Dominates μ.toPartition := by
    rwa [← ofYoungDiagram_toPartition_eq_shapePartition, WeightPart.toPartition_dominates_iff]
  exact ⟨fun f g ↦ by
    rw [TauCeti.intertwiningMap_eq_zero_of_not_dominates μ.toPartition hnot' f,
      TauCeti.intertwiningMap_eq_zero_of_not_dominates μ.toPartition hnot' g]⟩

end SymmetricSpechtBridge

section DominanceTriangularWitnesses

/-- One-dimensional module `R` over the split product algebra `WeightPart n → R` on which `a` acts
through its `lam`-coordinate `a lam`. -/
structure SpechtIdempModule (n : ℕ) (R : Type*) (lam : WeightPart n) where
  /-- Underlying scalar coordinate in `R`. -/
  val : R

namespace SpechtIdempModule

/-- Extensionality for `SpechtIdempModule n R lam` by its scalar field `val`. -/
@[ext]
theorem ext {n : ℕ} {R : Type*} {lam : WeightPart n} {x y : SpechtIdempModule n R lam}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

variable {n : ℕ} {R : Type*} [CommRing R] {lam : WeightPart n}

/-- Additive group structure on `SpechtIdempModule n R lam`. -/
@[expose, instance_reducible, instance]
def instAddCommGroup : AddCommGroup (SpechtIdempModule n R lam) where
  zero := ⟨0⟩; add x y := ⟨x.val + y.val⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul k x := ⟨k • x.val⟩; zsmul k x := ⟨k • x.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _); add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _); sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_smul ℕ _); nsmul_succ k x := ext (succ_nsmul x.val k)
  zsmul_zero' _ := ext (zero_smul ℤ _)
  zsmul_succ' k x := ext (SubNegMonoid.zsmul_succ' k x.val)
  zsmul_neg' k x := ext (SubNegMonoid.zsmul_neg' k x.val)

/-- The `val` field of `0 : SpechtIdempModule n R lam` equals `0`. -/
@[simp, grind =]
theorem val_zero : (0 : SpechtIdempModule n R lam).val = 0 := by rfl

/-- The `val` field of `x + y : SpechtIdempModule n R lam` equals `x.val + y.val`. -/
@[simp, grind =]
theorem val_add (x y : SpechtIdempModule n R lam) : (x + y).val = x.val + y.val := by rfl

/-- Base `R`-module structure on `SpechtIdempModule n R lam`. -/
@[expose, instance_reducible, instance]
def instModuleBase : Module R (SpechtIdempModule n R lam) where
  smul r x := ⟨r * x.val⟩; one_smul x := ext (one_mul x.val)
  mul_smul r s x := ext (mul_assoc r s x.val); smul_zero r := ext (mul_zero r)
  smul_add r x y := ext (mul_add r x.val y.val); add_smul r s x := ext (add_mul r s x.val)
  zero_smul x := ext (zero_mul x.val)

/-- Module structure over `WeightPart n → R` via evaluation at `lam`. -/
@[expose, instance_reducible, instance]
def instModuleProd : Module (WeightPart n → R) (SpechtIdempModule n R lam) :=
  Module.compHom (SpechtIdempModule n R lam) (Pi.evalRingHom (fun _ : WeightPart n ↦ R) lam)

/-- The `val` field of `(a • x)` in `SpechtIdempModule n R lam` equals `a lam * x.val`. -/
@[simp, grind =]
theorem val_prodSmul (a : WeightPart n → R) (x : SpechtIdempModule n R lam) :
    (a • x).val = a lam * x.val := by rfl

/-- Scalar tower compatibility between `R` and `WeightPart n → R` on `SpechtIdempModule n R lam`. -/
@[expose]
instance instIsScalarTower : IsScalarTower R (WeightPart n → R) (SpechtIdempModule n R lam) where
  smul_assoc r a x := ext (mul_assoc r (a lam) x.val)

/-- Nontriviality of `SpechtIdempModule n R lam` over a nontrivial commutative ring `R`. -/
@[expose]
instance instNontrivial [Nontrivial R] : Nontrivial (SpechtIdempModule n R lam) :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg val h)⟩

end SpechtIdempModule

/-- Dominance-filtered module `{ξ : WeightPart n // ξ.Dominates μ} → R` over `WeightPart n → R` on
which `a` acts at coordinate `ξ` by multiplication with `a ξ.1`. -/
structure UpperDomPermModule (n : ℕ) (R : Type*) (μ : WeightPart n) where
  /-- Coordinate function on partitions dominating `μ`. -/
  coord : {ξ : WeightPart n // ξ.Dominates μ} → R

namespace UpperDomPermModule

/-- Extensionality for `UpperDomPermModule n R μ` by coordinatewise equality. -/
@[ext]
theorem ext {n : ℕ} {R : Type*} {μ : WeightPart n} {v w : UpperDomPermModule n R μ}
    (h : ∀ ξ, v.coord ξ = w.coord ξ) : v = w := by
  cases v; cases w; congr; exact funext h

section Instances

variable {n : ℕ} {R : Type*} [CommRing R] {μ : WeightPart n}

/-- Additive group structure on `UpperDomPermModule n R μ`. -/
@[expose, instance_reducible, instance]
def instAddCommGroup : AddCommGroup (UpperDomPermModule n R μ) where
  zero := ⟨0⟩; add v w := ⟨v.coord + w.coord⟩; neg v := ⟨-v.coord⟩; sub v w := ⟨v.coord - w.coord⟩
  nsmul k v := ⟨k • v.coord⟩; zsmul k v := ⟨k • v.coord⟩
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _; zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _; add_comm _ _ := ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  nsmul_zero _ := ext fun _ ↦ zero_smul ℕ _; nsmul_succ k v := ext fun ξ ↦ succ_nsmul (v.coord ξ) k
  zsmul_zero' _ := ext fun _ ↦ zero_smul ℤ _
  zsmul_succ' k v := ext fun ξ ↦ SubNegMonoid.zsmul_succ' k (v.coord ξ)
  zsmul_neg' k v := ext fun ξ ↦ SubNegMonoid.zsmul_neg' k (v.coord ξ)

/-- Every coordinate of `0 : UpperDomPermModule n R μ` equals `0`. -/
@[simp, grind =]
theorem coord_zero (ξ : {ξ : WeightPart n // ξ.Dominates μ}) :
    (0 : UpperDomPermModule n R μ).coord ξ = 0 := by rfl

/-- Coordinatewise addition in `UpperDomPermModule n R μ`. -/
@[simp, grind =]
theorem coord_add (v w : UpperDomPermModule n R μ) (ξ : {ξ : WeightPart n // ξ.Dominates μ}) :
    (v + w).coord ξ = v.coord ξ + w.coord ξ := by rfl

/-- Module structure over `WeightPart n → R` on `UpperDomPermModule n R μ`. -/
@[expose, instance_reducible, instance]
def instModuleProd : Module (WeightPart n → R) (UpperDomPermModule n R μ) where
  smul a v := ⟨fun ξ ↦ a ξ.1 * v.coord ξ⟩; one_smul v := ext fun ξ ↦ one_mul (v.coord ξ)
  mul_smul a b v := ext fun ξ ↦ mul_assoc (a ξ.1) (b ξ.1) (v.coord ξ)
  smul_zero a := ext fun ξ ↦ mul_zero (a ξ.1)
  smul_add a v w := ext fun ξ ↦ mul_add (a ξ.1) (v.coord ξ) (w.coord ξ)
  add_smul a b v := ext fun ξ ↦ add_mul (a ξ.1) (b ξ.1) (v.coord ξ)
  zero_smul v := ext fun ξ ↦ zero_mul (v.coord ξ)

/-- Coordinatewise action of `WeightPart n → R` on `UpperDomPermModule n R μ`. -/
@[simp, grind =]
theorem coord_prodSmul (a : WeightPart n → R) (v : UpperDomPermModule n R μ)
    (ξ : {ξ : WeightPart n // ξ.Dominates μ}) :
    (a • v).coord ξ = a ξ.1 * v.coord ξ := by rfl

/-- Base `R`-module structure on `UpperDomPermModule n R μ`. -/
@[expose, instance_reducible, instance]
def instModuleBase : Module R (UpperDomPermModule n R μ) :=
  Module.compHom (UpperDomPermModule n R μ) (algebraMap R (WeightPart n → R))

/-- Scalar tower compatibility between `R` and `WeightPart n → R` on `UpperDomPermModule n R μ`. -/
@[expose]
instance instIsScalarTower : IsScalarTower R (WeightPart n → R) (UpperDomPermModule n R μ) where
  smul_assoc r a v := ext fun ξ ↦ mul_assoc r (a ξ.1) (v.coord ξ)

end Instances

/-- Diagonal injective embedding of `SpechtIdempModule n R μ` into `UpperDomPermModule n R μ` at
coordinate `⟨μ, μ.dominates_refl⟩`. -/
def diagIncl {n : ℕ} (R : Type*) [CommRing R] (μ : WeightPart n) :
    SpechtIdempModule n R μ →ₗ[WeightPart n → R] UpperDomPermModule n R μ where
  toFun x := ⟨fun ξ ↦ if ξ.1 = μ then x.val else 0⟩
  map_add' x y := ext fun ξ ↦ by dsimp; split_ifs with h <;> simp [h]
  map_smul' a x := ext fun ξ ↦ by
    simp only [RingHom.id_apply, coord_prodSmul, SpechtIdempModule.val_prodSmul]
    split_ifs with h
    · rw [h]
    · exact (mul_zero _).symm

/-- Coordinatewise evaluation of `UpperDomPermModule.diagIncl R μ x`. -/
@[simp, grind =]
theorem coord_diagIncl {n : ℕ} (R : Type*) [CommRing R] (μ : WeightPart n)
    (x : SpechtIdempModule n R μ) (ξ : {ξ : WeightPart n // ξ.Dominates μ}) :
    (diagIncl R μ x).coord ξ = if ξ.1 = μ then x.val else 0 := by rfl

/-- Diagonal retraction `UpperDomPermModule n R μ →ₗ[WeightPart n → R] SpechtIdempModule n R μ`. -/
def diagProj {n : ℕ} (R : Type*) [CommRing R] (μ : WeightPart n) :
    UpperDomPermModule n R μ →ₗ[WeightPart n → R] SpechtIdempModule n R μ where
  toFun v := ⟨v.coord ⟨μ, μ.dominates_refl⟩⟩
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- Value of `UpperDomPermModule.diagProj R μ v` equals the diagonal coordinate `⟨μ, _⟩` of `v`. -/
@[simp, grind =]
theorem val_diagProj {n : ℕ} (R : Type*) [CommRing R] (μ : WeightPart n)
    (v : UpperDomPermModule n R μ) :
    (diagProj R μ v).val = v.coord ⟨μ, μ.dominates_refl⟩ := by rfl

/-- Retraction identity `(diagProj R μ).comp (diagIncl R μ) = LinearMap.id`. -/
theorem diagProj_comp_diagIncl {n : ℕ} (R : Type*) [CommRing R] (μ : WeightPart n) :
    (diagProj R μ).comp (diagIncl R μ) = LinearMap.id := by
  ext x
  simp

/-- Injectivity of the diagonal inclusion `diagIncl R μ`. -/
theorem injective_diagIncl {n : ℕ} (R : Type*) [CommRing R] (μ : WeightPart n) :
    Function.Injective (diagIncl R μ) :=
  Function.LeftInverse.injective (g := diagProj R μ) fun x ↦ by
    simpa using LinearMap.congr_fun (diagProj_comp_diagIncl R μ) x

private lemma hom_coord_eq_zero_of_ne {n : ℕ} {R : Type*} [CommRing R]
    {lam μ : WeightPart n}
    (f : SpechtIdempModule n R lam →ₗ[WeightPart n → R] UpperDomPermModule n R μ)
    (x : SpechtIdempModule n R lam) {ξ : {ξ : WeightPart n // ξ.Dominates μ}}
    (hξ : ξ.1 ≠ lam) : (f x).coord ξ = 0 := by
  let e : WeightPart n → R := Pi.single lam 1
  have hex : e • x = x := SpechtIdempModule.ext (by simp [e])
  have hmap : (f (e • x)).coord ξ = e ξ.1 * (f x).coord ξ := by
    rw [f.map_smul]
    rfl
  rw [hex] at hmap
  dsimp only [e] at hmap
  rwa [Pi.single_eq_of_ne hξ, zero_mul] at hmap

/-- Vanishing of homomorphisms from `SpechtIdempModule n R μ` into
`LinearMap.ker (diagProj R μ)`. -/
theorem ker_diagProj_hom_eq_zero {n : ℕ} (R : Type*) [CommRing R] (μ : WeightPart n)
    (g : SpechtIdempModule n R μ →ₗ[WeightPart n → R] LinearMap.ker (diagProj R μ)) : g = 0 := by
  ext x ξ
  by_cases hξ : ξ.1 = μ
  · have hmem := (g x).2
    rw [LinearMap.mem_ker] at hmem
    have hval := congrArg SpechtIdempModule.val hmem
    have hsub : ξ = ⟨μ, μ.dominates_refl⟩ := Subtype.ext hξ
    rw [hsub]
    exact hval
  · exact hom_coord_eq_zero_of_ne ((LinearMap.ker (diagProj R μ)).subtype.comp g) x hξ

end UpperDomPermModule

/-- `(SpechtIdempModule n R, UpperDomPermModule n R)` forms a dominance-triangular homomorphism
family over `WeightPart n → R` for every commutative ring `R`. -/
theorem isDominanceTriangularHomFamily_spechtIdempModule (n : ℕ) (R : Type*) [CommRing R] :
    IsDominanceTriangularHomFamily (WeightPart n → R)
      (SpechtIdempModule n R) (UpperDomPermModule n R) := by
  intro lam μ hnot
  refine ⟨fun f g ↦ ?_⟩
  have hzero : ∀ h : SpechtIdempModule n R lam →ₗ[WeightPart n → R] UpperDomPermModule n R μ,
      h = 0 := fun h ↦ by
    ext x ξ
    exact UpperDomPermModule.hom_coord_eq_zero_of_ne h x fun heq ↦ hnot (heq ▸ ξ.2)
  rw [hzero f, hzero g]

/-- Active realization of `homEquivSelfHom` on `(SpechtIdempModule n R, UpperDomPermModule n R)`. -/
def spechtIdempHomEquiv {n : ℕ} (R : Type*) [CommRing R] (lam : WeightPart n) :
    (SpechtIdempModule n R lam →ₗ[WeightPart n → R] SpechtIdempModule n R lam) ≃ₗ[R]
      (SpechtIdempModule n R lam →ₗ[WeightPart n → R] UpperDomPermModule n R lam) :=
  homEquivSelfHom (R := R) (S := SpechtIdempModule n R) (M := UpperDomPermModule n R)
    (UpperDomPermModule.diagIncl R lam)
    (UpperDomPermModule.diagProj R lam)
    (UpperDomPermModule.diagProj_comp_diagIncl R lam)
    (UpperDomPermModule.ker_diagProj_hom_eq_zero R lam)

/-- Forward application of `spechtIdempHomEquiv R lam` composes with `diagIncl R lam`. -/
@[simp, grind =]
theorem spechtIdempHomEquiv_apply {n : ℕ} (R : Type*) [CommRing R] (lam : WeightPart n)
    (φ : SpechtIdempModule n R lam →ₗ[WeightPart n → R] SpechtIdempModule n R lam) :
    spechtIdempHomEquiv R lam φ = (UpperDomPermModule.diagIncl R lam).comp φ := by rfl

/-- Inverse application of `spechtIdempHomEquiv R lam` composes with `diagProj R lam`. -/
@[simp, grind =]
theorem spechtIdempHomEquiv_symm_apply {n : ℕ} (R : Type*) [CommRing R] (lam : WeightPart n)
    (ψ : SpechtIdempModule n R lam →ₗ[WeightPart n → R] UpperDomPermModule n R lam) :
    (spechtIdempHomEquiv R lam).symm ψ = (UpperDomPermModule.diagProj R lam).comp ψ := by rfl

/-- Sharpness counterexample: over any nontrivial commutative ring `R`, replacing
`UpperDomPermModule` by the constant ambient module `fun _ ↦ (WeightPart (m + 2) → R)` violates
`IsDominanceTriangularHomFamily`. -/
theorem not_isDominanceTriangularHomFamily_constFull (m : ℕ) (R : Type*) [CommRing R]
    [Nontrivial R] :
    ¬ IsDominanceTriangularHomFamily (WeightPart (m + 2) → R)
      (SpechtIdempModule (m + 2) R) (fun _ ↦ WeightPart (m + 2) → R) := by
  intro hDom
  let lam := WeightPart.splitSucc m
  let μ := WeightPart.singleSucc m
  have hnot : ¬ lam.Dominates μ := WeightPart.not_dominates_splitSucc_singleSucc m
  let f : SpechtIdempModule (m + 2) R lam →ₗ[WeightPart (m + 2) → R] (WeightPart (m + 2) → R) :=
    { toFun := fun x ↦ Pi.single lam x.val
      map_add' := fun x y ↦ by rw [SpechtIdempModule.val_add, Pi.single_add]
      map_smul' := fun a x ↦ by
        ext ξ
        simp only [SpechtIdempModule.val_prodSmul, RingHom.id_apply]
        by_cases hξ : ξ = lam
        · subst hξ; simp
        · simp [Pi.single_eq_of_ne hξ] }
  have hf0 : f = 0 := hDom.hom_eq_zero_of_not_dominates hnot f
  have h1 := congrFun (LinearMap.congr_fun hf0 ⟨1⟩) lam
  simp [f] at h1

end DominanceTriangularWitnesses

end SpechtDominanceTriangularity

end PaperLib.RepresentationTheory.KazhdanLusztig
