/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.EuclideanDomain.DivisionChain
public import PaperLib.RingTheory.EuclideanDomain.Filtration
public import Mathlib.Algebra.QuadraticAlgebra.Defs

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Prime-Residue Motzkin Filtration and Semi-Euclidean Rings

This module develops the prime-residue Motzkin filtration `(primeMotzkinSet R n)_{n : ℕ}` and the
theory of semi-Euclidean functions and rings, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Prime-residue Motzkin filtration and structural permanence**: `EuclideanDomain.primeMotzkinSet`
   inductively stratifies `R` by requiring only coprime residue classes modulo `b` to admit
   representatives from the previous stage. We establish monotonicity, isomorphism and unit
   invariance, coincidence with `motzkinSet` at stages `0` and `1`, and stage-by-stage inclusion
   `motzkinSet R n ⊆ primeMotzkinSet R n`.
2. **Continued-fraction representation and Dedekind divisor closure**: every coprime fraction
   `a / b` with `b ∈ E'_k \ {0}` admits an Euler-continuant representation of length `≤ k` whose
   numerator and denominator are unit multiples of `a` and `b`
   (`EuclideanDomain.exists_continuant_eq_unit_mul_of_mem_primeMotzkinSet`). Moreover, every ideal
   containing a nonzero element of `motzkinSet R k` is principal
   (`EuclideanDomain.isPrincipal_of_mem_motzkinSet_of_mem`), and on any Dedekind domain
   `primeMotzkinSet R k` is closed under divisibility away from zero
   (`EuclideanDomain.mem_primeMotzkinSet_of_dvd`).
3. **Semi-Euclidean functions, minimal semi-Euclidean function, and PID equivalence**:
   `EuclideanDomain.IsSemiEuclideanFunction` requires `f a = 0 ↔ a = 0` together with Euclidean
   division on nonzero coprime pairs. We prove the exhaustion criterion
   `⋃ j, E'_j = R`, construct `EuclideanDomain.minimalSemiEuclideanFunction` and identify it with
   the first-entry index into `primeMotzkinSet`, establish equivalence with `1`-stage Euclidean
   functions for multiplicative maps on PIDs, and exhibit the strict stage-`2` separation witness
   `1 + √(-5) ∈ E'_2 \ E_2` on `ℤ[√(-5)]` (`QuadraticAlgebra ℤ (-5) 0`).

## Main definitions

* `EuclideanDomain.primeMotzkinSet`: prime-residue Motzkin filtration `ℕ → Set R`.
* `EuclideanDomain.IsSemiEuclideanFunction`: predicate that `f : R → ℕ` vanishes only at `0` and
  admits Euclidean division on nonzero coprime pairs.
* `EuclideanDomain.minimalSemiEuclideanFunction`: pointwise minimal semi-Euclidean function on `R`.

## Main results

* `EuclideanDomain.primeMotzkinSet_mono`, `EuclideanDomain.mem_primeMotzkinSet_ringEquiv_iff`,
  `EuclideanDomain.unit_mul_mem_primeMotzkinSet_iff`,
  `EuclideanDomain.primeMotzkinSet_one_eq_motzkinSet_one`,
  `EuclideanDomain.motzkinSet_subset_primeMotzkinSet`: monotonicity, symmetries, stage-`1`
  coincidence, and inclusion `E_n ⊆ E'_n`.
* `EuclideanDomain.exists_continuant_eq_unit_mul_of_mem_primeMotzkinSet`: continued-fraction
  representation of length `≤ k` for coprime pairs with denominator in `E'_k \ {0}`.
* `EuclideanDomain.isPrincipal_of_mem_motzkinSet_of_mem`,
  `EuclideanDomain.isPrincipal_of_mem_motzkinSet_of_dvd_span`: principality of ideals containing or
  dividing nonzero elements of `motzkinSet R k`.
* `EuclideanDomain.mem_primeMotzkinSet_of_dvd`: divisor closure of `primeMotzkinSet R k` away from
  zero on Dedekind domains.
* `EuclideanDomain.exists_isSemiEuclideanFunction_iff_iUnion_primeMotzkinSet_eq_univ`,
  `EuclideanDomain.isSemiEuclideanFunction_minimalSemiEuclideanFunction`,
  `EuclideanDomain.minimalSemiEuclideanFunction_eq_sInf_primeMotzkinSet`: exhaustion criterion and
  minimal semi-Euclidean function theorem.
* `EuclideanDomain.forall_coprime_lt_iff_forall_principal_span_lt`,
  `EuclideanDomain.isSemiEuclideanFunction_iff_isKStageEuclideanFunction_one_of_pid`: equivalence of
  semi-Euclidean and `1`-stage Euclidean functions for multiplicative maps on PIDs.
* `EuclideanDomain.mem_primeMotzkinSet_two_sqrtNegFive`,
  `EuclideanDomain.not_mem_motzkinSet_two_sqrtNegFive`: strict separation `E_2 ⊂neq E'_2` on
  `QuadraticAlgebra ℤ (-5) 0`.

## References

* [T. Motzkin, *The Euclidean algorithm*][MR32592] (1949), Bulletin of the American Mathematical
  Society 55, 1142--1146, doi:10.1090/s0002-9904-1949-09344-8, MR32592.
* [P. Samuel, *Théorie algébrique des nombres*][samuel1967] (1967), Hermann, Paris, MR215808.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Ch. I, Sections 3--8, doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.

## Tags

Euclidean domain, semi-Euclidean ring, Motzkin filtration, Dedekind domain, continued fraction
-/

public section

namespace EuclideanDomain

/-! ### Prime-Residue Motzkin Filtration -/

section PrimeMotzkin

/-- The **prime-residue Motzkin filtration** $(E'_n)_{n \in \mathbb{N}}$ of a commutative ring $R$,
defined by $E'_0 = \{0\}$ and
$E'_{n+1} = \{b \in R \mid b = 0 \lor \forall a \in R,\, \mathrm{IsCoprime}\, a\, b \to
\exists q \in R,\, \exists r \in E'_n,\, a = q b + r\}$. -/
@[expose] def primeMotzkinSet (R : Type*) [CommRing R] : ℕ → Set R
  | 0 => {0}
  | n + 1 =>
      {b : R | b = 0 ∨ ∀ a : R, IsCoprime a b → ∃ q : R, ∃ r ∈ primeMotzkinSet R n, a = q * b + r}

/-- Structural unfolding equation for `EuclideanDomain.primeMotzkinSet`. -/
lemma primeMotzkinSet_def (R : Type*) [CommRing R] (n : ℕ) :
    primeMotzkinSet R n =
      match n with
      | 0 => {0}
      | m + 1 =>
          {b : R | b = 0 ∨
            ∀ a : R, IsCoprime a b → ∃ q : R, ∃ r ∈ primeMotzkinSet R m, a = q * b + r} := by
  cases n <;> rfl

/-- Stage $0$ of `primeMotzkinSet` is `{0}`. -/
@[simp, grind =]
theorem primeMotzkinSet_zero (R : Type*) [CommRing R] : primeMotzkinSet R 0 = {0} :=
  rfl

/-- Recursive unfolding of `primeMotzkinSet R (n + 1)`. -/
theorem primeMotzkinSet_succ (R : Type*) [CommRing R] (n : ℕ) :
    primeMotzkinSet R (n + 1) =
      {b : R | b = 0 ∨
        ∀ a : R, IsCoprime a b → ∃ q : R, ∃ r ∈ primeMotzkinSet R n, a = q * b + r} :=
  rfl

/-- Membership in `primeMotzkinSet R 0` holds if and only if the element is zero. -/
@[grind =]
theorem mem_primeMotzkinSet_zero_iff {R : Type*} [CommRing R] {b : R} :
    b ∈ primeMotzkinSet R 0 ↔ b = 0 :=
  Iff.rfl

/-- Membership in `primeMotzkinSet R (n + 1)`. -/
@[simp, grind =]
theorem mem_primeMotzkinSet_succ_iff {R : Type*} [CommRing R] {n : ℕ} {b : R} :
    b ∈ primeMotzkinSet R (n + 1) ↔
      b = 0 ∨ ∀ a : R, IsCoprime a b → ∃ q : R, ∃ r ∈ primeMotzkinSet R n, a = q * b + r :=
  Iff.rfl

/-- Zero belongs to every stage of `primeMotzkinSet`. -/
@[simp high]
theorem zero_mem_primeMotzkinSet {R : Type*} [CommRing R] (n : ℕ) :
    (0 : R) ∈ primeMotzkinSet R n := by
  cases n with
  | zero => simp
  | succ m => exact Or.inl rfl

/-- Monotonicity of `primeMotzkinSet R`. -/
theorem primeMotzkinSet_mono (R : Type*) [CommRing R] : Monotone (primeMotzkinSet R) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero =>
    intro b hb
    rw [mem_primeMotzkinSet_zero_iff.mp hb]
    exact zero_mem_primeMotzkinSet 1
  | succ m ih =>
    intro b hb
    rw [mem_primeMotzkinSet_succ_iff] at hb ⊢
    rcases hb with rfl | hdiv
    · exact Or.inl rfl
    · refine Or.inr fun a hcop ↦ ?_
      obtain ⟨q, r, hr, ha⟩ := hdiv a hcop
      exact ⟨q, r, ih hr, ha⟩

/-- Stage $1$ of `primeMotzkinSet` coincides with `motzkinSet R 1 = {0} ∪ Rˣ`. -/
theorem primeMotzkinSet_one_eq_motzkinSet_one (R : Type*) [CommRing R] :
    primeMotzkinSet R 1 = motzkinSet R 1 := by
  ext b
  rw [mem_primeMotzkinSet_succ_iff, mem_motzkinSet_one_iff]
  refine or_congr_right ⟨fun hdiv ↦ ?_, fun hb a _ ↦ ?_⟩
  · obtain ⟨q, r, hr, h1⟩ := hdiv 1 isCoprime_one_left
    rw [mem_primeMotzkinSet_zero_iff] at hr
    rw [hr, add_zero, mul_comm] at h1
    exact isUnit_iff_exists_inv.mpr ⟨q, h1.symm⟩
  · rcases hb with ⟨u₀, rfl⟩
    refine ⟨a * ↑u₀⁻¹, 0, zero_mem_primeMotzkinSet 0, ?_⟩
    rw [add_zero, mul_assoc, Units.inv_mul, mul_one]

variable {R : Type*} [CommRing R]

/-- Membership in `primeMotzkinSet` is preserved on increasing the index. -/
theorem mem_primeMotzkinSet_of_le {m n : ℕ} {b : R} (hb : b ∈ primeMotzkinSet R m) (hmn : m ≤ n) :
    b ∈ primeMotzkinSet R n :=
  primeMotzkinSet_mono R hmn hb

private lemma map_mem_primeMotzkinSet_of_mem {S : Type*} [CommRing S] (e : R ≃+* S) :
    ∀ {n : ℕ} {b : R}, b ∈ primeMotzkinSet R n → e b ∈ primeMotzkinSet S n
  | 0, b, hb => by
    rw [mem_primeMotzkinSet_zero_iff] at hb ⊢
    rw [hb, map_zero]
  | n + 1, b, hb => by
    rw [mem_primeMotzkinSet_succ_iff] at hb ⊢
    rcases hb with rfl | hdiv
    · rw [map_zero]
      exact Or.inl rfl
    · refine Or.inr fun a' hcop' ↦ ?_
      have hcop : IsCoprime (e.symm a') b := by
        have hmap : IsCoprime (e.symm a') (e.symm (e b)) := hcop'.map (e.symm : S →+* R)
        rwa [e.symm_apply_apply] at hmap
      obtain ⟨q, r, hr, ha⟩ := hdiv (e.symm a') hcop
      refine ⟨e q, e r, map_mem_primeMotzkinSet_of_mem e hr, ?_⟩
      calc a' = e (e.symm a') := (e.apply_symm_apply a').symm
        _ = e (q * b + r) := by rw [ha]
        _ = e q * e b + e r := by rw [map_add, map_mul]

/-- Ring isomorphisms preserve and reflect membership in every stage of `primeMotzkinSet`. -/
theorem mem_primeMotzkinSet_ringEquiv_iff {S : Type*} [CommRing S] (e : R ≃+* S) {n : ℕ}
    {b : R} : e b ∈ primeMotzkinSet S n ↔ b ∈ primeMotzkinSet R n :=
  ⟨fun h ↦ e.symm_apply_apply b ▸ map_mem_primeMotzkinSet_of_mem e.symm h,
    map_mem_primeMotzkinSet_of_mem e⟩

private lemma unit_mul_mem_primeMotzkinSet_of_mem {n : ℕ} (u : Rˣ) {b : R}
    (hb : b ∈ primeMotzkinSet R n) : (u : R) * b ∈ primeMotzkinSet R n := by
  cases n with
  | zero =>
    rw [mem_primeMotzkinSet_zero_iff] at hb ⊢
    rw [hb, mul_zero]
  | succ m =>
    rw [mem_primeMotzkinSet_succ_iff] at hb ⊢
    rcases hb with rfl | hdiv
    · rw [mul_zero]
      exact Or.inl rfl
    · refine Or.inr fun a hcop ↦ ?_
      have hcop_b : IsCoprime a b := by
        obtain ⟨x, y, hxy⟩ := hcop
        exact ⟨x, y * (u : R), by linear_combination hxy⟩
      obtain ⟨q, r, hr, ha⟩ := hdiv a hcop_b
      refine ⟨q * ↑u⁻¹, r, hr, ?_⟩
      rw [mul_assoc q, ← mul_assoc (↑u⁻¹ : R), Units.inv_mul, one_mul, ha]

/-- Left multiplication by a unit preserves and reflects membership in `primeMotzkinSet R n`. -/
theorem unit_mul_mem_primeMotzkinSet_iff {n : ℕ} {u b : R} (hu : IsUnit u) :
    u * b ∈ primeMotzkinSet R n ↔ b ∈ primeMotzkinSet R n := by
  rcases hu with ⟨u₀, rfl⟩
  refine ⟨fun h ↦ ?_, unit_mul_mem_primeMotzkinSet_of_mem u₀⟩
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using
    unit_mul_mem_primeMotzkinSet_of_mem u₀⁻¹ h

/-- Right multiplication by a unit preserves and reflects membership in `primeMotzkinSet R n`. -/
theorem mul_unit_mem_primeMotzkinSet_iff {n : ℕ} {b u : R} (hu : IsUnit u) :
    b * u ∈ primeMotzkinSet R n ↔ b ∈ primeMotzkinSet R n := by
  rw [mul_comm, unit_mul_mem_primeMotzkinSet_iff hu]

/-- Negation preserves and reflects membership in `primeMotzkinSet R n`. -/
@[simp high]
theorem neg_mem_primeMotzkinSet_iff {n : ℕ} {b : R} :
    -b ∈ primeMotzkinSet R n ↔ b ∈ primeMotzkinSet R n := by
  rw [← neg_one_mul, unit_mul_mem_primeMotzkinSet_iff isUnit_one.neg]

/-- An element belongs to `primeMotzkinSet R 1` if and only if it is zero or a unit. -/
theorem mem_primeMotzkinSet_one_iff {b : R} : b ∈ primeMotzkinSet R 1 ↔ b = 0 ∨ IsUnit b := by
  rw [primeMotzkinSet_one_eq_motzkinSet_one, mem_motzkinSet_one_iff]

/-- A nonzero element belongs to `primeMotzkinSet R 1` if and only if it is a unit. -/
theorem mem_primeMotzkinSet_one_iff_isUnit {b : R} (hb : b ≠ 0) :
    b ∈ primeMotzkinSet R 1 ↔ IsUnit b :=
  mem_primeMotzkinSet_one_iff.trans (or_iff_right hb)

/-- Every unit belongs to `primeMotzkinSet R (n + 1)` for all $n \in \mathbb{N}$. -/
theorem _root_.IsUnit.mem_primeMotzkinSet_succ {b : R} (hb : IsUnit b) (n : ℕ) :
    b ∈ primeMotzkinSet R (n + 1) :=
  mem_primeMotzkinSet_of_le (mem_primeMotzkinSet_one_iff.mpr (Or.inr hb)) (Nat.succ_pos n)

/-- Every stage of `motzkinSet R` is contained in the corresponding stage of `primeMotzkinSet R`:
$E_n \subseteq E'_n$ for all $n \in \mathbb{N}$. -/
theorem motzkinSet_subset_primeMotzkinSet (n : ℕ) : motzkinSet R n ⊆ primeMotzkinSet R n := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ m ih =>
    intro b hb
    rw [mem_motzkinSet_succ_iff] at hb
    rw [mem_primeMotzkinSet_succ_iff]
    rcases hb with rfl | hdiv
    · exact Or.inl rfl
    · refine Or.inr fun a _ ↦ ?_
      obtain ⟨q, r, hr, ha⟩ := hdiv a
      exact ⟨q, r, ih hr, ha⟩

/-- **Continued-Fraction Representation Criterion**: if $a, b \in R \setminus \{0\}$ are coprime
and $b \in \mathrm{primeMotzkinSet}\, R\, k$, then there exist a quotient list $q_1 :: tl$ of
length $\le k$ and a unit $u \in R^\times$ such that $K(q_1 :: tl) = u a$, $K(tl) = u b$, and the
division chain starting from $(a, b)$ along $q_1 :: tl$ terminates with remainder $0$. -/
theorem exists_continuant_eq_unit_mul_of_mem_primeMotzkinSet {k : ℕ} {a b : R} (ha : a ≠ 0)
    (hb : b ≠ 0) (hbk : b ∈ primeMotzkinSet R k) (hcop : IsCoprime a b) :
    ∃ (q₁ : R) (tl : List R) (u : Rˣ),
      (q₁ :: tl).length ≤ k ∧
        GenContFract.continuant (q₁ :: tl) = (u : R) * a ∧
        GenContFract.continuant tl = (u : R) * b ∧
        divChainRem a b (q₁ :: tl) = 0 := by
  induction k generalizing a b with
  | zero =>
    exact absurd (mem_primeMotzkinSet_zero_iff.mp hbk) hb
  | succ m ih =>
    obtain ⟨q₁, e, he, ha_eq⟩ := (mem_primeMotzkinSet_succ_iff.mp hbk).resolve_left hb a hcop
    rcases eq_or_ne e 0 with rfl | he0
    · rw [add_zero] at ha_eq
      obtain ⟨x, y, hxy⟩ := hcop
      have hbu : IsUnit b :=
        isUnit_iff_exists_inv'.mpr ⟨x * q₁ + y, by linear_combination hxy - x * ha_eq⟩
      rcases hbu with ⟨u₀, rfl⟩
      refine ⟨a * ↑u₀⁻¹, [], u₀⁻¹, Nat.succ_pos m, ?_, ?_, ?_⟩
      · rw [GenContFract.continuant_singleton, mul_comm]
      · rw [GenContFract.continuant_nil, Units.inv_mul]
      · rw [divChainRem_singleton, mul_assoc, Units.inv_mul, mul_one, sub_self]
    · have hcop_be : IsCoprime b e := by
        obtain ⟨x, y, hxy⟩ := hcop
        exact ⟨x * q₁ + y, x, by linear_combination hxy - x * ha_eq⟩
      obtain ⟨q₂, tl, u, hlen, hnum, hden, hrem⟩ := ih hb he0 he hcop_be
      have hsub : a - q₁ * b = e := by linear_combination ha_eq
      refine ⟨q₁, q₂ :: tl, u, Nat.succ_le_succ hlen, ?_, hnum, ?_⟩
      · rw [GenContFract.continuant_cons_cons, hnum, hden]
        linear_combination -(u : R) * ha_eq
      · rw [divChainRem_cons, hsub, hrem]

end PrimeMotzkin

/-! ### Ideal Principality and Dedekind Divisor Closure -/

section DedekindDivisors

/-- **Motzkin Ideal Principality**: in any commutative ring $R$, if an ideal $I \subseteq R$
contains a nonzero element $a \in \mathrm{motzkinSet}\, R\, k$, then $I$ is principal. -/
theorem isPrincipal_of_mem_motzkinSet_of_mem {R : Type*} [CommRing R] :
    ∀ {k : ℕ} {a : R} {I : Ideal R},
      a ∈ motzkinSet R k → a ≠ 0 → a ∈ I → I.IsPrincipal
  | 0, a, _, hak, ha0, _ => absurd (mem_motzkinSet_zero_iff.mp hak) ha0
  | k + 1, a, I, hak, ha0, haI => by
    by_cases hsub : (I : Set R) ⊆ Ideal.span ({a} : Set R)
    · refine ⟨a, le_antisymm hsub ?_⟩
      rw [Ideal.submodule_span_eq, Ideal.span_singleton_le_iff_mem]
      exact haI
    · obtain ⟨b, hbI, hb_not⟩ := Set.not_subset.mp hsub
      obtain ⟨q, r, hrk, hba⟩ := (mem_motzkinSet_succ_iff.mp hak).resolve_left ha0 b
      have hr0 : r ≠ 0 := by
        rintro rfl
        apply hb_not
        rw [hba, add_zero]
        exact Ideal.mem_span_singleton.mpr ⟨q, mul_comm q a⟩
      have hrI : r ∈ I := by
        have hsub_r : r = b - q * a := by linear_combination -hba
        rw [hsub_r]
        exact I.sub_mem hbI (I.mul_mem_left q haI)
      exact isPrincipal_of_mem_motzkinSet_of_mem hrk hr0 hrI

/-- In any Dedekind domain $R$, every ideal dividing the principal ideal $(a)$ generated by a
nonzero element $a \in \mathrm{motzkinSet}\, R\, k$ is principal. -/
theorem isPrincipal_of_mem_motzkinSet_of_dvd_span {R : Type*} [CommRing R] [IsDedekindDomain R]
    {k : ℕ} {a : R} {I : Ideal R} (hak : a ∈ motzkinSet R k) (ha0 : a ≠ 0)
    (hdvd : I ∣ Ideal.span ({a} : Set R)) :
    I.IsPrincipal :=
  isPrincipal_of_mem_motzkinSet_of_mem hak ha0 (Ideal.dvd_span_singleton.mp hdvd)

private def IdealHasPrimeRep {R : Type*} [CommRing R] (S : Set R) (B : Ideal R) : Prop :=
  ∀ r : R, IsCoprime (Ideal.span ({r} : Set R)) B → ∃ e ∈ S, r - e ∈ B

private lemma idealHasPrimeRep_span_singleton_iff {R : Type*} [CommRing R] {n : ℕ} {b : R}
    (hb : b ≠ 0) :
    IdealHasPrimeRep (primeMotzkinSet R n) (Ideal.span ({b} : Set R)) ↔
      b ∈ primeMotzkinSet R (n + 1) := by
  rw [mem_primeMotzkinSet_succ_iff, or_iff_right hb]
  refine forall_congr' fun a ↦ ?_
  rw [Ideal.isCoprime_span_singleton_iff]
  refine imp_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨e, he, hmem⟩
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨q, e, he, by linear_combination hq⟩
  · rintro ⟨q, e, he, ha⟩
    refine ⟨e, he, Ideal.mem_span_singleton.mpr ⟨q, ?_⟩⟩
    linear_combination ha

private lemma maximal_isCoprime_or_le {R : Type*} [CommRing R] {P I : Ideal R}
    (hP : P.IsMaximal) : IsCoprime P I ∨ I ≤ P := by
  by_cases htop : P ⊔ I = ⊤
  · exact Or.inl (Ideal.isCoprime_iff_sup_eq.mpr htop)
  · have hPI : P = P ⊔ I := hP.eq_of_le htop le_sup_left
    exact Or.inr (hPI ▸ le_sup_right)

private lemma idealHasPrimeRep_of_mul_maximal {R : Type*} [CommRing R] {S : Set R}
    {B P : Ideal R} (hP : P.IsMaximal) (hBP : IdealHasPrimeRep S (B * P)) :
    IdealHasPrimeRep S B := by
  intro r hcop
  rcases maximal_isCoprime_or_le hP (I := B) with hcopPB | hBP_le
  -- Step 1: When `P` and `B` are coprime, lift `r` via CRT to `s ≡ r (mod B)` and `s ≡ 1 (mod P)`.
  · obtain ⟨u, huB, v, hvP, huv⟩ := Ideal.isCoprime_iff_exists.mp hcopPB.symm
    let s : R := u + v * r
    have hsr : s - r ∈ B := by
      have h1 : s - r = u * (1 - r) := by
        dsimp only [s]
        linear_combination r * huv
      rw [h1]
      exact B.mul_mem_right (1 - r) huB
    have hcop_sB : IsCoprime (Ideal.span ({s} : Set R)) B := by
      obtain ⟨x, hx, y, hyB, hxy⟩ := Ideal.isCoprime_iff_exists.mp hcop
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hx
      refine Ideal.isCoprime_iff_exists.mpr
        ⟨s * w, Ideal.mem_span_singleton.mpr ⟨w, rfl⟩, y - w * (s - r),
          B.sub_mem hyB (B.mul_mem_left w hsr), ?_⟩
      dsimp only [s]
      linear_combination hxy
    have hcop_sP : IsCoprime (Ideal.span ({s} : Set R)) P := by
      refine Ideal.isCoprime_iff_exists.mpr
        ⟨s * 1, Ideal.mem_span_singleton.mpr ⟨1, rfl⟩, v * (1 - r),
          P.mul_mem_right (1 - r) hvP, ?_⟩
      dsimp only [s]
      linear_combination huv
    obtain ⟨e, heS, hse⟩ := hBP s (hcop_sB.mul_right hcop_sP)
    have hBP_sub : B * P ≤ B := Ideal.mul_le_left
    refine ⟨e, heS, ?_⟩
    have hdiff : r - e = (s - e) - (s - r) := by ring
    rw [hdiff]
    exact B.sub_mem (hBP_sub hse) hsr
  -- Step 2: When `B ≤ P`, coprimality `(r) + B = ⊤` forces `r ∉ P`, so `(r) + B * P = ⊤`.
  · have hrP : ¬ Ideal.span ({r} : Set R) ≤ P := by
      intro hr_le
      have htop : (⊤ : Ideal R) ≤ P := by
        rw [← Ideal.isCoprime_iff_sup_eq.mp hcop]
        exact sup_le hr_le hBP_le
      exact hP.ne_top (top_unique htop)
    have hcop_rP : IsCoprime (Ideal.span ({r} : Set R)) P :=
      ((maximal_isCoprime_or_le hP (I := Ideal.span ({r} : Set R))).resolve_right hrP).symm
    obtain ⟨e, heS, hre⟩ := hBP r (hcop.mul_right hcop_rP)
    have hBP_sub : B * P ≤ B := Ideal.mul_le_left
    exact ⟨e, heS, hBP_sub hre⟩

/-- **Divisor Closure of the Prime-Residue Motzkin Filtration**: in any Dedekind domain $R$, if
$c \in \mathrm{primeMotzkinSet}\, R\, k$ is nonzero and $b \mid c$, then
$b \in \mathrm{primeMotzkinSet}\, R\, k$. -/
theorem mem_primeMotzkinSet_of_dvd {R : Type*} [CommRing R] [IsDedekindDomain R] {k : ℕ}
    {b c : R} (hck : c ∈ primeMotzkinSet R k) (hc0 : c ≠ 0) (hdvd : b ∣ c) :
    b ∈ primeMotzkinSet R k := by
  cases k with
  | zero => exact absurd (mem_primeMotzkinSet_zero_iff.mp hck) hc0
  | succ n =>
    obtain ⟨d, rfl⟩ := hdvd
    have hb0 : b ≠ 0 := left_ne_zero_of_mul hc0
    have hd0 : d ≠ 0 := right_ne_zero_of_mul hc0
    rw [← idealHasPrimeRep_span_singleton_iff hb0]
    have hc_rep : IdealHasPrimeRep (primeMotzkinSet R n)
        (Ideal.span ({b} : Set R) * Ideal.span ({d} : Set R)) := by
      rw [Ideal.span_singleton_mul_span_singleton]
      exact (idealHasPrimeRep_span_singleton_iff hc0).mpr hck
    have hd_ne_zero : (Ideal.span ({d} : Set R) : Ideal R) ≠ 0 :=
      mt Ideal.span_singleton_eq_bot.mp hd0
    revert hc_rep
    generalize (Ideal.span ({d} : Set R) : Ideal R) = J at hd_ne_zero
    generalize (Ideal.span ({b} : Set R) : Ideal R) = B
    induction J using UniqueFactorizationMonoid.induction_on_prime generalizing B with
    | h₁ => exact absurd rfl hd_ne_zero
    | h₂ J hJu =>
      intro hBJ
      have hJtop : J = ⊤ := Ideal.isUnit_iff.mp hJu
      rwa [hJtop, ← Ideal.one_eq_top, mul_one] at hBJ
    | h₃ J' P _ hP ih =>
      intro hBPJ'
      have hJ'0 : J' ≠ 0 := right_ne_zero_of_mul hd_ne_zero
      have hP0 : P ≠ ⊥ := hP.ne_zero
      have hPmax : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP0
      have hstep : IdealHasPrimeRep (primeMotzkinSet R n) ((B * J') * P) := by
        rwa [mul_comm P J', ← mul_assoc] at hBPJ'
      exact ih hJ'0 B (idealHasPrimeRep_of_mul_maximal hPmax hstep)

end DedekindDivisors

/-! ### Semi-Euclidean Functions and Minimal Semi-Euclidean Function -/

section SemiEuclidean

variable {R : Type*} [CommRing R]

/-- A function $f : R \to \mathbb{N}$ on a commutative ring $R$ is **semi-Euclidean** if
$f(a) = 0 \iff a = 0$ for all $a \in R$ and, for all nonzero coprime $a, b \in R$, there exists
$q \in R$ such that $f(a - b q) < f(b)$. -/
@[expose] def IsSemiEuclideanFunction (f : R → ℕ) : Prop :=
  (∀ a : R, f a = 0 ↔ a = 0) ∧
    ∀ a b : R, a ≠ 0 → b ≠ 0 → IsCoprime a b → ∃ q : R, f (a - b * q) < f b

/-- Definitional equality for `EuclideanDomain.IsSemiEuclideanFunction`. -/
lemma isSemiEuclideanFunction_def (f : R → ℕ) :
    IsSemiEuclideanFunction f =
      ((∀ a : R, f a = 0 ↔ a = 0) ∧
        ∀ a b : R, a ≠ 0 → b ≠ 0 → IsCoprime a b → ∃ q : R, f (a - b * q) < f b) :=
  rfl

/-- Unfolding equivalence characterizing `EuclideanDomain.IsSemiEuclideanFunction`. -/
@[simp, grind =]
theorem isSemiEuclideanFunction_iff {f : R → ℕ} :
    IsSemiEuclideanFunction f ↔
      (∀ a : R, f a = 0 ↔ a = 0) ∧
        ∀ a b : R, a ≠ 0 → b ≠ 0 → IsCoprime a b → ∃ q : R, f (a - b * q) < f b :=
  Iff.rfl

/-- Every semi-Euclidean function admits coprime division for arbitrary dividends $a \in R$
(including $a = 0$). -/
theorem IsSemiEuclideanFunction.exists_lt_of_isCoprime {f : R → ℕ} (hf : IsSemiEuclideanFunction f)
    (a : R) {b : R} (hb : b ≠ 0) (hcop : IsCoprime a b) :
    ∃ q : R, f (a - b * q) < f b := by
  rcases eq_or_ne a 0 with rfl | ha
  · refine ⟨0, ?_⟩
    rw [mul_zero, sub_zero, (hf.1 0).mpr rfl]
    exact Nat.pos_of_ne_zero ((hf.1 b).not.mpr hb)
  · exact hf.2 a b ha hb hcop

/-- For every semi-Euclidean function $f : R \to \mathbb{N}$ and every $x \in R$, we have
$x \in \mathrm{primeMotzkinSet}\, R\, (f(x))$. -/
theorem IsSemiEuclideanFunction.mem_primeMotzkinSet {f : R → ℕ} (hf : IsSemiEuclideanFunction f)
    (x : R) : x ∈ primeMotzkinSet R (f x) := by
  suffices ∀ n : ℕ, ∀ y : R, f y ≤ n → y ∈ primeMotzkinSet R n from this (f x) x le_rfl
  intro n
  induction n with
  | zero =>
    intro y hfy
    exact mem_primeMotzkinSet_zero_iff.mpr ((hf.1 y).mp (Nat.eq_zero_of_le_zero hfy))
  | succ m ih =>
    intro y hfy
    rcases eq_or_ne y 0 with rfl | hy
    · exact zero_mem_primeMotzkinSet (m + 1)
    · rw [mem_primeMotzkinSet_succ_iff]
      refine Or.inr fun a hcop ↦ ?_
      obtain ⟨q, hlt⟩ := hf.exists_lt_of_isCoprime a hy hcop
      exact ⟨q, a - y * q, ih _ (Nat.lt_succ_iff.mp (hlt.trans_le hfy)), by ring⟩

/-- If `primeMotzkinSet R` exhausts $R$, then the first-entry map
$x \mapsto \inf \{j \in \mathbb{N} \mid x \in \mathrm{primeMotzkinSet}\, R\, j\}$ is a
semi-Euclidean function on $R$. -/
theorem isSemiEuclideanFunction_sInf_primeMotzkinSet
    (h : ∀ x : R, ∃ j : ℕ, x ∈ primeMotzkinSet R j) :
    IsSemiEuclideanFunction (fun x : R ↦ sInf {j : ℕ | x ∈ primeMotzkinSet R j}) := by
  let f₀ : R → ℕ := fun x ↦ sInf {j : ℕ | x ∈ primeMotzkinSet R j}
  have hmem : ∀ x : R, x ∈ primeMotzkinSet R (f₀ x) := fun x ↦
    Nat.sInf_mem (s := {j : ℕ | x ∈ primeMotzkinSet R j}) (h x)
  refine ⟨fun a ↦ ?_, fun a b _ hb hcop ↦ ?_⟩
  · constructor
    · intro h0
      have ha0 : a ∈ primeMotzkinSet R 0 := h0 ▸ hmem a
      exact mem_primeMotzkinSet_zero_iff.mp ha0
    · rintro rfl
      exact Nat.eq_zero_of_le_zero (Nat.sInf_le (zero_mem_primeMotzkinSet 0))
  · cases hk : f₀ b with
    | zero =>
      have hb0 : b ∈ primeMotzkinSet R 0 := hk ▸ hmem b
      exact absurd (mem_primeMotzkinSet_zero_iff.mp hb0) hb
    | succ k =>
      have hbk : b ∈ primeMotzkinSet R (k + 1) := hk ▸ hmem b
      obtain ⟨q, r, hr, ha⟩ := (mem_primeMotzkinSet_succ_iff.mp hbk).resolve_left hb a hcop
      have hsub : a - b * q = r := by linear_combination ha
      refine ⟨q, ?_⟩
      change f₀ (a - b * q) < f₀ b
      rw [hsub, hk]
      exact Nat.lt_succ_of_le (Nat.sInf_le (s := {j : ℕ | r ∈ primeMotzkinSet R j}) hr)

/-- **Semi-Euclidean Exhaustion Criterion** (pointwise form): $R$ admits a semi-Euclidean function
if and only if every element of $R$ belongs to some stage of `primeMotzkinSet R`. -/
theorem exists_isSemiEuclideanFunction_iff_forall_exists_mem_primeMotzkinSet :
    (∃ f : R → ℕ, IsSemiEuclideanFunction f) ↔ ∀ x : R, ∃ j : ℕ, x ∈ primeMotzkinSet R j :=
  ⟨fun ⟨f, hf⟩ x ↦ ⟨f x, hf.mem_primeMotzkinSet x⟩,
    fun h ↦ ⟨_, isSemiEuclideanFunction_sInf_primeMotzkinSet h⟩⟩

/-- **Semi-Euclidean Exhaustion Criterion** (union form): $R$ admits a semi-Euclidean function if
and only if $\bigcup_{j \in \mathbb{N}} \mathrm{primeMotzkinSet}\, R\, j = R$. -/
theorem exists_isSemiEuclideanFunction_iff_iUnion_primeMotzkinSet_eq_univ :
    (∃ f : R → ℕ, IsSemiEuclideanFunction f) ↔ (⋃ j : ℕ, primeMotzkinSet R j) = Set.univ := by
  rw [exists_isSemiEuclideanFunction_iff_forall_exists_mem_primeMotzkinSet, Set.eq_univ_iff_forall]
  simp only [Set.mem_iUnion]

end SemiEuclidean

section MinimalSemiEuclideanDefs

/-- The **minimal semi-Euclidean function** on a commutative ring $R$, defined as the pointwise
infimum $f_m(a) = \inf \{f(a) \mid f \text{ is a semi-Euclidean function on } R\}$. -/
@[expose] noncomputable def minimalSemiEuclideanFunction (R : Type*) [CommRing R] (a : R) : ℕ :=
  sInf {n : ℕ | ∃ f : R → ℕ, IsSemiEuclideanFunction f ∧ f a = n}

/-- Definitional formula for `EuclideanDomain.minimalSemiEuclideanFunction`. -/
lemma minimalSemiEuclideanFunction_def (R : Type*) [CommRing R] (a : R) :
    minimalSemiEuclideanFunction R a =
      sInf {n : ℕ | ∃ f : R → ℕ, IsSemiEuclideanFunction f ∧ f a = n} :=
  rfl

end MinimalSemiEuclideanDefs

section MinimalSemiEuclideanProps

variable {R : Type*} [CommRing R]

/-- Pointwise lower bound `minimalSemiEuclideanFunction R a ≤ f a` for any semi-Euclidean function
`f` on `R`. -/
theorem minimalSemiEuclideanFunction_le {f : R → ℕ} (hf : IsSemiEuclideanFunction f) (a : R) :
    minimalSemiEuclideanFunction R a ≤ f a :=
  Nat.sInf_le ⟨f, hf, rfl⟩

/-- When $R$ admits a semi-Euclidean function, `minimalSemiEuclideanFunction R` coincides with the
first-entry map $a \mapsto \inf \{j \in \mathbb{N} \mid a \in \mathrm{primeMotzkinSet}\, R\, j\}$.
-/
theorem minimalSemiEuclideanFunction_eq_sInf_primeMotzkinSet
    (h : ∃ f : R → ℕ, IsSemiEuclideanFunction f) (a : R) :
    minimalSemiEuclideanFunction R a = sInf {j : ℕ | a ∈ primeMotzkinSet R j} := by
  have hall := exists_isSemiEuclideanFunction_iff_forall_exists_mem_primeMotzkinSet.mp h
  apply le_antisymm
  · exact minimalSemiEuclideanFunction_le (isSemiEuclideanFunction_sInf_primeMotzkinSet hall) a
  · rcases h with ⟨f₀, hf₀⟩
    have hne : {n : ℕ | ∃ f : R → ℕ, IsSemiEuclideanFunction f ∧ f a = n}.Nonempty :=
      ⟨f₀ a, f₀, hf₀, rfl⟩
    obtain ⟨f, hf, hfa⟩ := Nat.sInf_mem hne
    rw [minimalSemiEuclideanFunction_def, ← hfa]
    exact Nat.sInf_le (s := {j : ℕ | a ∈ primeMotzkinSet R j}) (hf.mem_primeMotzkinSet a)

/-- When $R$ admits a semi-Euclidean function, `minimalSemiEuclideanFunction R` is itself a
semi-Euclidean function on $R$. -/
theorem isSemiEuclideanFunction_minimalSemiEuclideanFunction
    (h : ∃ f : R → ℕ, IsSemiEuclideanFunction f) :
    IsSemiEuclideanFunction (minimalSemiEuclideanFunction R) := by
  have hall := exists_isSemiEuclideanFunction_iff_forall_exists_mem_primeMotzkinSet.mp h
  have hfun : minimalSemiEuclideanFunction R =
      fun x : R ↦ sInf {j : ℕ | x ∈ primeMotzkinSet R j} :=
    funext (minimalSemiEuclideanFunction_eq_sInf_primeMotzkinSet h)
  rw [hfun]
  exact isSemiEuclideanFunction_sInf_primeMotzkinSet hall

/-- **Multiplicative Principal-GCD Equivalence**: in an integral domain $R$, for any map
$f : R \to \mathbb{N}$ satisfying $f(a) = 0 \iff a = 0$ and $f(x y) = f(x) f(y)$, coprime division
holds if and only if division holds for every pair $(a, b)$ generating a principal ideal
`Ideal.span {a, b} = Ideal.span {d}`. -/
theorem forall_coprime_lt_iff_forall_principal_span_lt [IsDomain R] {f : R → ℕ}
    (hf0 : ∀ a : R, f a = 0 ↔ a = 0) (hfmul : ∀ x y : R, f (x * y) = f x * f y) :
    (∀ a b : R, a ≠ 0 → b ≠ 0 → IsCoprime a b → ∃ q : R, f (a - b * q) < f b) ↔
      ∀ a b d : R, a ≠ 0 → b ≠ 0 → Ideal.span ({a, b} : Set R) = Ideal.span ({d} : Set R) →
        ∃ q : R, f (a - b * q) < f b := by
  refine ⟨fun hcop_div a b d ha hb hspan ↦ ?_, fun hprin a b ha hb hcop ↦ ?_⟩
  · have ha_mem : a ∈ Ideal.span ({d} : Set R) := hspan ▸ Ideal.subset_span (by simp)
    have hb_mem : b ∈ Ideal.span ({d} : Set R) := hspan ▸ Ideal.subset_span (by simp)
    have hd_mem : d ∈ Ideal.span ({a, b} : Set R) := hspan.symm ▸ Ideal.subset_span (by simp)
    obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton.mp ha_mem
    obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton.mp hb_mem
    have hd0 : d ≠ 0 := left_ne_zero_of_mul (ha' ▸ ha)
    have ha'0 : a' ≠ 0 := right_ne_zero_of_mul (ha' ▸ ha)
    have hb'0 : b' ≠ 0 := right_ne_zero_of_mul (hb' ▸ hb)
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hd_mem
    have hcop' : IsCoprime a' b' := by
      refine ⟨u, v, mul_left_cancel₀ hd0 ?_⟩
      calc d * (u * a' + v * b') = u * (d * a') + v * (d * b') := by ring
        _ = u * a + v * b := by rw [← ha', ← hb']
        _ = d * 1 := by rw [huv, mul_one]
    obtain ⟨q, hlt⟩ := hcop_div a' b' ha'0 hb'0 hcop'
    have hfd_pos : 0 < f d := Nat.pos_of_ne_zero ((hf0 d).not.mpr hd0)
    refine ⟨q, ?_⟩
    have hsub : a - b * q = d * (a' - b' * q) := by
      rw [ha', hb']
      ring
    rw [hsub, hfmul, hb', hfmul]
    exact Nat.mul_lt_mul_of_pos_left hlt hfd_pos
  · have hspan : Ideal.span ({a, b} : Set R) = Ideal.span ({(1 : R)} : Set R) := by
      rw [Ideal.span_singleton_one]
      exact top_unique fun x _ ↦ by
        obtain ⟨u, v, huv⟩ := hcop
        exact Ideal.mem_span_pair.mpr ⟨x * u, x * v, by linear_combination x * huv⟩
    exact hprin a b 1 ha hb hspan

/-- On a principal ideal domain $R$, a multiplicative function $f : R \to \mathbb{N}$ is
semi-Euclidean if and only if it is a $1$-stage Euclidean function. -/
theorem isSemiEuclideanFunction_iff_isKStageEuclideanFunction_one_of_pid [IsDomain R]
    [IsPrincipalIdealRing R] {f : R → ℕ} (hfmul : ∀ x y : R, f (x * y) = f x * f y) :
    IsSemiEuclideanFunction f ↔ IsKStageEuclideanFunction 1 f := by
  rw [isSemiEuclideanFunction_iff, isKStageEuclideanFunction_one_iff, isEuclideanFunction_iff]
  refine and_congr_right fun hf0 ↦ ?_
  rw [forall_coprime_lt_iff_forall_principal_span_lt hf0 hfmul]
  constructor
  · intro hprin a b ha hb
    obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal (Ideal.span ({a, b} : Set R))
    rw [Ideal.submodule_span_eq] at hd
    obtain ⟨q, hlt⟩ := hprin a b d ha hb hd
    exact ⟨q, a - b * q, by ring, Or.inr hlt⟩
  · intro heuc a b _ ha hb _
    obtain ⟨q, r, hqr, rfl | hlt⟩ := heuc a b ha hb
    · refine ⟨q, ?_⟩
      have h0 : a - b * q = 0 := by linear_combination hqr
      rw [h0, (hf0 0).mpr rfl]
      exact Nat.pos_of_ne_zero ((hf0 b).not.mpr hb)
    · refine ⟨q, ?_⟩
      have hsub : a - b * q = r := by linear_combination hqr
      rwa [hsub]

end MinimalSemiEuclideanProps

/-! ### Separation Witness on $\mathbb{Z}[\sqrt{-5}]$ -/

section SqrtNegFiveWitness

private lemma unit_eq_one_or_neg_one_sqrtNegFive {u : QuadraticAlgebra ℤ (-5) 0} (hu : IsUnit u) :
    u = 1 ∨ u = -1 := by
  have hun : IsUnit u.norm := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hu
  have hdef : u.norm = u.re ^ 2 + 5 * u.im ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    ring
  have hpos : 0 ≤ u.norm := by
    rw [hdef]
    positivity
  have h1 : u.norm = 1 := by
    rcases Int.isUnit_iff.mp hun with h | h <;> linarith
  have him0 : u.im = 0 := by
    by_contra h
    rcases (by omega : u.im ≤ -1 ∨ 1 ≤ u.im) with hm | hp <;>
      nlinarith [sq_nonneg u.re]
  rw [him0] at hdef
  rcases sq_eq_one_iff.mp (by linarith : u.re ^ 2 = 1) with hre | hre
  · exact Or.inl (QuadraticAlgebra.ext hre him0)
  · exact Or.inr (QuadraticAlgebra.ext hre him0)

/-- In $\mathbb{Z}[\sqrt{-5}]$ (`QuadraticAlgebra ℤ (-5) 0`), the element $1 + \sqrt{-5}$ belongs
to `primeMotzkinSet _ 2`. -/
theorem mem_primeMotzkinSet_two_sqrtNegFive :
    (⟨1, 1⟩ : QuadraticAlgebra ℤ (-5) 0) ∈
      primeMotzkinSet (QuadraticAlgebra ℤ (-5) 0) 2 := by
  rw [mem_primeMotzkinSet_succ_iff]
  refine Or.inr fun a hcop ↦ ?_
  -- Step 1: Project Bézout coprimality modulo `(1 + √(-5))` onto `ℤ / 6ℤ` via `x + y√(-5) ↦ x - y`.
  obtain ⟨u, v, huv⟩ := hcop
  have hre : (u * a + v * ⟨1, 1⟩).re = 1 := congrArg QuadraticAlgebra.re huv
  have him : (u * a + v * ⟨1, 1⟩).im = 0 := congrArg QuadraticAlgebra.im huv
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hre him
  have hmod : (u.re - u.im) * (a.re - a.im) - 6 * (u.im * a.im + v.im) = 1 := by
    linear_combination hre - him
  let d : ℤ := a.re - a.im
  let r : ℤ := d % 6
  have hd_eq : d = 6 * (d / 6) + r := (Int.mul_ediv_add_emod d 6).symm
  have hr_bounds : 0 ≤ r ∧ r < 6 :=
    ⟨Int.emod_nonneg d (by decide), Int.emod_lt_of_pos d (by decide)⟩
  have hmod_r :
      (u.re - u.im) * r = 1 + 6 * (u.im * a.im + v.im - (u.re - u.im) * (d / 6)) := by
    linear_combination hmod - (u.re - u.im) * hd_eq
  -- Step 2: Only residues `1` and `5` mod `6` are invertible, giving remainders `±1 ∈ E'₁`.
  have hrem : r = 1 ∨ r = 5 := by
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases hr_cases with h0 | h1 | h2 | h3 | h4 | h5
    · rw [h0] at hmod_r; omega
    · exact Or.inl h1
    · rw [h2] at hmod_r; omega
    · rw [h3] at hmod_r; omega
    · rw [h4] at hmod_r; omega
    · exact Or.inr h5
  rcases hrem with h1 | h5
  · let k : ℤ := (d - 1) / 6
    have hk : a.re - a.im - 1 = 6 * k := by omega
    refine ⟨⟨a.im + k, -k⟩, 1, isUnit_one.mem_primeMotzkinSet_succ 0, ?_⟩
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
      linarith
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
      linarith
  · let k : ℤ := (d + 1) / 6
    have hk : a.re - a.im + 1 = 6 * k := by omega
    refine ⟨⟨a.im + k, -k⟩, -1, isUnit_one.neg.mem_primeMotzkinSet_succ 0, ?_⟩
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.re_one]
      linarith
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_neg,
        QuadraticAlgebra.im_one]
      linarith

/-- In $\mathbb{Z}[\sqrt{-5}]$ (`QuadraticAlgebra ℤ (-5) 0`), the element $1 + \sqrt{-5}$ does not
belong to `motzkinSet _ 2`, witnessing the strict inclusion $E_2 \subsetneq E'_2$. -/
theorem not_mem_motzkinSet_two_sqrtNegFive :
    (⟨1, 1⟩ : QuadraticAlgebra ℤ (-5) 0) ∉
      motzkinSet (QuadraticAlgebra ℤ (-5) 0) 2 := by
  intro hmem
  have hne0 : (⟨1, 1⟩ : QuadraticAlgebra ℤ (-5) 0) ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg QuadraticAlgebra.re h)
  obtain ⟨q, r, hr, h2⟩ := (mem_motzkinSet_succ_iff.mp hmem).resolve_left hne0 ⟨2, 0⟩
  have hre : (2 : ℤ) = (q * ⟨1, 1⟩ + r).re := congrArg QuadraticAlgebra.re h2
  have him : (0 : ℤ) = (q * ⟨1, 1⟩ + r).im := congrArg QuadraticAlgebra.im h2
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hre him
  rcases mem_motzkinSet_one_iff.mp hr with rfl | hru
  · simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] at hre him
    omega
  · rcases unit_eq_one_or_neg_one_sqrtNegFive hru with rfl | rfl <;>
      simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.im_neg] at hre him <;>
      omega

end SqrtNegFiveWitness

end EuclideanDomain
