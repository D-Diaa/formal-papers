module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import PaperLib.NumberTheory.Cyclotomic.FrobeniusRamanujan
import TauCeti.Data.ZMod.OrderOf
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Primitive Roots Modulo Primes, Divisor Rigidities of $X^k - 1$, and Artin's Conjecture

Building on `PaperLib.NumberTheory.Cyclotomic.FrobeniusRamanujan`, this module develops the
elementary and finite-field theory of primitive roots modulo primes, quotient-field realizations
and divisor rigidities of $X^k - 1$, and the canonical standard Lean axioms statement of Artin's
conjecture on
primitive roots:

1. **Primitive roots modulo primes (`Int.IsPrimitiveRootMod`, `Nat.IsPrimitiveRootMod`)**:
   an integer $m$ is a primitive root modulo $p$ if $(m \bmod p)$ lifts to a unit
   $u \in (\mathbb{Z}/p\mathbb{Z})^\times$ with $\mathrm{ord}(u) = p - 1$. Because unit orders in
   $\mathbb{Z}/0\mathbb{Z}$ and $\mathbb{Z}/1\mathbb{Z}$ lie in $\{1, 2\} \not\ni 0$, this
   predicate automatically forces $p \ge 2$ and $\gcd(m, p) = 1$, admits computable `Decidable`
   instances, and for prime $p$ is equivalent to $\mathrm{ord}_{\mathbb{Z}/p\mathbb{Z}}(m) = p - 1$,
   `IsPrimitiveRoot (m : ZMod p) (p - 1)`, and generation of $(\mathbb{Z}/p\mathbb{Z})^\times$.
2. **Prime-cyclotomic irreducibility, finite-field quotients, and divisor bounds**:
   when $k$ is prime and $\lvert F \rvert$ is a primitive root modulo $k$,
   $p_k(X) = \sum_{i = 0}^{k - 1} X^i \in F[X]$ is monic and irreducible, `AdjoinRoot p_k` is a
   finite field of cardinality $\lvert F \rvert^{k - 1}$ with an explicit $F$-linear
   remainder-coefficient equivalence to `Fin (k - 1) → F`, and the monic divisors of $X^k - 1$ in
   $F[X]$ are $\{1, X - 1, p_k(X), X^k - 1\}$. Whenever $s \ge 1$ and
   $\lvert F \rvert^s \equiv 1 \pmod{k}$, every irreducible divisor $r \mid X^k - 1$ satisfies
   $\deg r \mid s$ and $\deg r \le s$ (sharp at $s = 0$ over $\mathbb{F}_2$ for $X^2 + X + 1$).
3. **Artin's conjecture on primitive roots (standard Lean axioms, relative-prime-density form)**:
   we define positive relative prime density `Nat.HasPosPrimeDensity` (proving under standard Lean
   axioms from
   infinitude of primes that it implies infinitude), formulate
   `Int.ArtinPrimitiveRootDensityConjectureFor` and `Int.ArtinPrimitiveRootDensityConjecture` as
   `Prop` predicates, deduce conditional specializations for primes and odd-exponent prime powers,
   and prove unconditional sharpness obstructions for squares ($\subseteq \{2\}$) and $m = -1$
   ($= \{2, 3\}$), plus concrete witnesses.

## Main declarations

- `Int.IsPrimitiveRootMod`, `Nat.IsPrimitiveRootMod`, `Int.instDecidableIsPrimitiveRootMod`,
  `Nat.instDecidableIsPrimitiveRootMod`, `Int.IsPrimitiveRootMod.two_le`,
  `Int.IsPrimitiveRootMod.isCoprime`, `Nat.IsPrimitiveRootMod.coprime`,
  `Int.isPrimitiveRootMod_iff_orderOf`, `Int.isPrimitiveRootMod_iff_isPrimitiveRoot`,
  `Int.isPrimitiveRootMod_iff_zpowers_eq_top`, `Nat.isPrimitiveRootMod_iff_orderOf`,
  `Nat.isPrimitiveRootMod_iff_isPrimitiveRoot`, `Nat.isPrimitiveRootMod_iff_zpowers_eq_top`,
  `Nat.Prime.exists_isPrimitiveRootMod`.
- `Polynomial.monic_sum_range_X_pow`, `Polynomial.natDegree_sum_range_X_pow`,
  `Polynomial.irreducible_cyclotomic_prime_of_isPrimitiveRootMod`,
  `Polynomial.irreducible_sum_range_X_pow_of_isPrimitiveRootMod`,
  `Polynomial.irreducible_sum_range_X_pow_iff_isPrimitiveRootMod`,
  `AdjoinRoot.modByMonicCoeffEquiv`, `AdjoinRoot.sumRangeXPowCoeffEquiv`,
  `AdjoinRoot.finite_sum_range_X_pow`, `AdjoinRoot.natCard_sum_range_X_pow`,
  `AdjoinRoot.finrank_sum_range_X_pow`, `AdjoinRoot.isField_sum_range_X_pow`.
- `Polynomial.monic_dvd_X_pow_sub_one_iff_of_irreducible`,
  `Polynomial.monic_dvd_X_pow_sub_one_iff_of_isPrimitiveRootMod`,
  `Polynomial.natDegree_dvd_of_irreducible_of_dvd_X_pow_sub_one`,
  `Polynomial.natDegree_le_of_irreducible_of_dvd_X_pow_sub_one`,
  `Polynomial.irreducible_X_sq_add_X_add_one_zmod_two_dvd_X_cube_sub_one`,
  `Polynomial.exists_irreducible_dvd_X_pow_sub_one_natDegree_gt_zero`.
- `Nat.HasPosPrimeDensity`, `Nat.HasPosPrimeDensity.infinite`,
  `Nat.not_hasPosPrimeDensity_of_finite`, `Nat.hasPosPrimeDensity_univ`,
  `Nat.hasPosPrimeDensity_setOf_odd`, `Int.ArtinPrimitiveRootDensityConjectureFor`,
  `Int.ArtinPrimitiveRootDensityConjecture`, `Int.not_isSquare_natCast_prime_pow_odd`,
  `Int.not_isSquare_natCast_prime`, `Int.ArtinPrimitiveRootDensityConjecture.for_prime_pow_odd`,
  `Int.ArtinPrimitiveRootDensityConjecture.for_prime`,
  `Int.setOf_prime_isPrimitiveRootMod_subset_two_of_isSquare`,
  `Int.not_artinPrimitiveRootDensityConjectureFor_of_isSquare`,
  `Int.setOf_prime_isPrimitiveRootMod_neg_one_eq`,
  `Int.not_artinPrimitiveRootDensityConjectureFor_neg_one`, `Nat.isPrimitiveRootMod_two_eleven`,
  `Nat.isPrimitiveRootMod_two_thirteen`, `Nat.not_isPrimitiveRootMod_two_seven`.
-/

@[expose] public section

open Polynomial
open scoped Finset Topology

/-! ### Part 1: Primitive Roots Modulo Primes -/

namespace Int

/-- An integer $m$ is a **primitive root modulo $p$** if its residue class in
$\mathbb{Z}/p\mathbb{Z}$ lifts to a unit $u \in (\mathbb{Z}/p\mathbb{Z})^\times$ of multiplicative
order $p - 1$. At $p \in \{0, 1\}$, unit orders lie in $\{1, 2\} \not\ni 0$, so
`Int.IsPrimitiveRootMod m p` automatically forces $p \ge 2$. -/
def IsPrimitiveRootMod (m : ℤ) (p : ℕ) : Prop :=
  ∃ u : (ZMod p)ˣ, (u : ZMod p) = (m : ZMod p) ∧ orderOf u = p - 1

/-- Definitional equality for `Int.IsPrimitiveRootMod`. -/
lemma isPrimitiveRootMod_def (m : ℤ) (p : ℕ) :
    IsPrimitiveRootMod m p = (∃ u : (ZMod p)ˣ, (u : ZMod p) = (m : ZMod p) ∧ orderOf u = p - 1) :=
  rfl

theorem isPrimitiveRootMod_iff {m : ℤ} {p : ℕ} :
    IsPrimitiveRootMod m p ↔ ∃ u : (ZMod p)ˣ, (u : ZMod p) = (m : ZMod p) ∧ orderOf u = p - 1 :=
  Iff.rfl

/-- `Int.IsPrimitiveRootMod m p` automatically forces $2 \le p$. -/
theorem IsPrimitiveRootMod.two_le {m : ℤ} {p : ℕ} (h : IsPrimitiveRootMod m p) : 2 ≤ p := by
  match p, h with
  | 0, ⟨u, _, hord⟩ =>
    have hsq : u ^ 2 = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
    have hpos : 0 < orderOf u := (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, hsq⟩).orderOf_pos
    omega
  | 1, ⟨u, _, hord⟩ =>
    rw [Subsingleton.elim u 1, orderOf_one] at hord; omega
  | _ + 2, _ => omega

@[simp]
theorem not_isPrimitiveRootMod_zero (m : ℤ) : ¬ IsPrimitiveRootMod m 0 :=
  fun h ↦ by have := h.two_le; omega

@[simp]
theorem not_isPrimitiveRootMod_one (m : ℤ) : ¬ IsPrimitiveRootMod m 1 :=
  fun h ↦ by have := h.two_le; omega

/-- `Int.IsPrimitiveRootMod m p` holds iff $2 \le p$ and
$\mathrm{ord}_{\mathbb{Z}/p\mathbb{Z}}(m) = p - 1$. -/
theorem isPrimitiveRootMod_iff_two_le_and_orderOf {m : ℤ} {p : ℕ} :
    IsPrimitiveRootMod m p ↔ 2 ≤ p ∧ orderOf (m : ZMod p) = p - 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hp2, hord⟩ ↦ ?_⟩
  · have hp2 := h.two_le
    obtain ⟨u, hu, hordu⟩ := h
    rw [← hu, orderOf_units]; exact ⟨hp2, hordu⟩
  · have hpos : 0 < orderOf (m : ZMod p) := by omega
    have hu : IsUnit (m : ZMod p) := (orderOf_pos_iff.mp hpos).isUnit
    exact ⟨hu.unit, hu.unit_spec, by rw [← orderOf_units, hu.unit_spec, hord]⟩

/-- Finite-interval power characterization of `Int.IsPrimitiveRootMod`, enabling computable
decision without invoking noncomputable `orderOf`. -/
theorem isPrimitiveRootMod_iff_pow_eq_one_and_forall_lt {m : ℤ} {p : ℕ} :
    IsPrimitiveRootMod m p ↔
      2 ≤ p ∧ (m : ZMod p) ^ (p - 1) = 1 ∧ ∀ d ∈ Finset.Ico 1 (p - 1), (m : ZMod p) ^ d ≠ 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hp2, hpow, hmin⟩ ↦ ?_⟩
  · have hp2 := h.two_le
    obtain ⟨u, hu, hord⟩ := h
    refine ⟨hp2, ?_, fun d hd hd1 ↦ ?_⟩
    · rw [← hu, ← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
    · rw [Finset.mem_Ico] at hd
      have hud : u ^ d = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hu, hd1, Units.val_one])
      have hle := Nat.le_of_dvd hd.1 (hord ▸ orderOf_dvd_of_pow_eq_one hud); omega
  · have hmul : (m : ZMod p) * (m : ZMod p) ^ (p - 2) = 1 := by
      rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, hpow]
    let u : (ZMod p)ˣ := Units.mkOfMulEqOne (m : ZMod p) ((m : ZMod p) ^ (p - 2)) hmul
    have hu_coe : (u : ZMod p) = (m : ZMod p) := rfl
    have hu_pow : u ^ (p - 1) = 1 :=
      Units.ext (by rw [Units.val_pow_eq_pow_val, hu_coe, hpow, Units.val_one])
    have hpos : 0 < orderOf u :=
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, by omega, hu_pow⟩).orderOf_pos
    have hle : orderOf u ≤ p - 1 := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hu_pow)
    refine ⟨u, hu_coe, ?_⟩
    by_contra hne
    refine hmin (orderOf u) (Finset.mem_Ico.mpr ⟨hpos, by omega⟩) ?_
    rw [← hu_coe, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]

/-- Computable `Decidable` instance for `Int.IsPrimitiveRootMod m p`. -/
instance instDecidableIsPrimitiveRootMod (m : ℤ) (p : ℕ) : Decidable (IsPrimitiveRootMod m p) :=
  decidable_of_iff _ isPrimitiveRootMod_iff_pow_eq_one_and_forall_lt.symm

/-- `Int.IsPrimitiveRootMod` depends only on the residue class of $m$ modulo $p$. -/
theorem IsPrimitiveRootMod.congr {m₁ m₂ : ℤ} {p : ℕ} (h : m₁ ≡ m₂ [ZMOD p]) :
    IsPrimitiveRootMod m₁ p ↔ IsPrimitiveRootMod m₂ p := by
  simp [isPrimitiveRootMod_iff, (ZMod.intCast_eq_intCast_iff m₁ m₂ p).mpr h]

@[simp]
theorem isPrimitiveRootMod_emod_iff {m : ℤ} {p : ℕ} :
    IsPrimitiveRootMod (m % (p : ℤ)) p ↔ IsPrimitiveRootMod m p :=
  IsPrimitiveRootMod.congr (Int.mod_modEq m p)

/-- If $m$ is a primitive root modulo $p$, then $m$ and $p$ are coprime in $\mathbb{Z}$. -/
theorem IsPrimitiveRootMod.isCoprime {m : ℤ} {p : ℕ} (h : IsPrimitiveRootMod m p) :
    IsCoprime m (p : ℤ) := by
  have hp2 := h.two_le
  have : NeZero p := ⟨by omega⟩
  obtain ⟨u, hu, -⟩ := h
  let b : ℤ := (((u⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ)
  have hsub : ((1 - m * b : ℤ) : ZMod p) = 0 := by
    dsimp only [b]; push_cast; rw [← hu, ZMod.natCast_zmod_val, Units.mul_inv, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (1 - m * b) p).mp hsub
  exact ⟨b, k, by linarith⟩

/-- If $m$ is a primitive root modulo $p$, then $p \nmid m$. -/
theorem IsPrimitiveRootMod.not_dvd {m : ℤ} {p : ℕ} (h : IsPrimitiveRootMod m p) :
    ¬ (p : ℤ) ∣ m := by
  have hp2 := h.two_le
  intro hdvd
  rcases Int.isUnit_iff.mp (h.isCoprime.isUnit_of_dvd' hdvd dvd_rfl) with h1 | h1 <;> omega

/-- For prime $p$, `Int.IsPrimitiveRootMod m p` iff
$\mathrm{ord}_{\mathbb{Z}/p\mathbb{Z}}(m) = p - 1$. -/
theorem isPrimitiveRootMod_iff_orderOf {m : ℤ} {p : ℕ} (hp : p.Prime) :
    IsPrimitiveRootMod m p ↔ orderOf (m : ZMod p) = p - 1 := by
  rw [isPrimitiveRootMod_iff_two_le_and_orderOf, and_iff_right hp.two_le]

/-- For prime $p$, `Int.IsPrimitiveRootMod m p` iff `IsPrimitiveRoot (m : ZMod p) (p - 1)`. -/
theorem isPrimitiveRootMod_iff_isPrimitiveRoot {m : ℤ} {p : ℕ} (hp : p.Prime) :
    IsPrimitiveRootMod m p ↔ IsPrimitiveRoot (m : ZMod p) (p - 1) := by
  rw [isPrimitiveRootMod_iff_orderOf hp, IsPrimitiveRoot.iff_orderOf]

/-- For prime $p$, `Int.IsPrimitiveRootMod m p` iff $(m \bmod p)$ lifts to a generator of
$(\mathbb{Z}/p\mathbb{Z})^\times$. -/
theorem isPrimitiveRootMod_iff_zpowers_eq_top {m : ℤ} {p : ℕ} (hp : p.Prime) :
    IsPrimitiveRootMod m p ↔
      ∃ u : (ZMod p)ˣ, (u : ZMod p) = (m : ZMod p) ∧ Subgroup.zpowers u = ⊤ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime hp]

end Int

namespace Nat

/-- A natural number $n$ is a **primitive root modulo $p$** if $(n : \mathbb{Z})$ is a primitive
root modulo $p$. -/
def IsPrimitiveRootMod (n p : ℕ) : Prop := Int.IsPrimitiveRootMod (n : ℤ) p

/-- Definitional equality for `Nat.IsPrimitiveRootMod`. -/
lemma isPrimitiveRootMod_def (n p : ℕ) :
    IsPrimitiveRootMod n p = Int.IsPrimitiveRootMod (n : ℤ) p := rfl

@[simp, grind =]
theorem isPrimitiveRootMod_iff_int {n p : ℕ} :
    IsPrimitiveRootMod n p ↔ Int.IsPrimitiveRootMod (n : ℤ) p := Iff.rfl

theorem isPrimitiveRootMod_iff {n p : ℕ} :
    IsPrimitiveRootMod n p ↔ ∃ u : (ZMod p)ˣ, (u : ZMod p) = (n : ZMod p) ∧ orderOf u = p - 1 := by
  simp [Int.isPrimitiveRootMod_iff]

/-- Computable `Decidable` instance for `Nat.IsPrimitiveRootMod n p`. -/
instance instDecidableIsPrimitiveRootMod (n p : ℕ) : Decidable (IsPrimitiveRootMod n p) :=
  inferInstanceAs (Decidable (Int.IsPrimitiveRootMod (n : ℤ) p))

/-- `Nat.IsPrimitiveRootMod n p` automatically forces $2 \le p$. -/
theorem IsPrimitiveRootMod.two_le {n p : ℕ} (h : IsPrimitiveRootMod n p) : 2 ≤ p :=
  Int.IsPrimitiveRootMod.two_le h

/-- No natural number is a primitive root modulo `0`. -/
theorem not_isPrimitiveRootMod_zero (n : ℕ) : ¬ IsPrimitiveRootMod n 0 :=
  Int.not_isPrimitiveRootMod_zero (n : ℤ)

/-- No natural number is a primitive root modulo `1`. -/
theorem not_isPrimitiveRootMod_one (n : ℕ) : ¬ IsPrimitiveRootMod n 1 :=
  Int.not_isPrimitiveRootMod_one (n : ℤ)

/-- Automatic coprimality: if $n$ is a primitive root modulo $p$, then $\gcd(n, p) = 1$. -/
theorem IsPrimitiveRootMod.coprime {n p : ℕ} (h : IsPrimitiveRootMod n p) : n.Coprime p :=
  Nat.isCoprime_iff_coprime.mp (Int.IsPrimitiveRootMod.isCoprime h)

/-- If $n$ is a primitive root modulo $p$, then $p \nmid n$. -/
theorem IsPrimitiveRootMod.not_dvd {n p : ℕ} (h : IsPrimitiveRootMod n p) : ¬ p ∣ n :=
  fun hpn ↦ Int.IsPrimitiveRootMod.not_dvd h (Int.natCast_dvd_natCast.mpr hpn)

/-- `Nat.IsPrimitiveRootMod` depends only on the residue class of $n$ modulo $p$. -/
theorem IsPrimitiveRootMod.congr {n₁ n₂ p : ℕ} (h : n₁ ≡ n₂ [MOD p]) :
    IsPrimitiveRootMod n₁ p ↔ IsPrimitiveRootMod n₂ p :=
  Int.IsPrimitiveRootMod.congr (Int.natCast_modEq_iff.mpr h)

/-- For prime $p$, `Nat.IsPrimitiveRootMod n p` iff
$\mathrm{ord}_{\mathbb{Z}/p\mathbb{Z}}(n) = p - 1$. -/
theorem isPrimitiveRootMod_iff_orderOf {n p : ℕ} (hp : p.Prime) :
    IsPrimitiveRootMod n p ↔ orderOf (n : ZMod p) = p - 1 := by
  simpa using Int.isPrimitiveRootMod_iff_orderOf (m := (n : ℤ)) hp

/-- For prime $p$, `Nat.IsPrimitiveRootMod n p` iff `IsPrimitiveRoot (n : ZMod p) (p - 1)`. -/
theorem isPrimitiveRootMod_iff_isPrimitiveRoot {n p : ℕ} (hp : p.Prime) :
    IsPrimitiveRootMod n p ↔ IsPrimitiveRoot (n : ZMod p) (p - 1) := by
  simpa using Int.isPrimitiveRootMod_iff_isPrimitiveRoot (m := (n : ℤ)) hp

/-- For prime $p$, `Nat.IsPrimitiveRootMod n p` iff $(n \bmod p)$ lifts to a generator of
$(\mathbb{Z}/p\mathbb{Z})^\times$. -/
theorem isPrimitiveRootMod_iff_zpowers_eq_top {n p : ℕ} (hp : p.Prime) :
    IsPrimitiveRootMod n p ↔
      ∃ u : (ZMod p)ˣ, (u : ZMod p) = (n : ZMod p) ∧ Subgroup.zpowers u = ⊤ := by
  simpa using Int.isPrimitiveRootMod_iff_zpowers_eq_top (m := (n : ℤ)) hp

/-- Every prime $p$ admits at least one primitive root $g \in \mathbb{N}$ modulo $p$. -/
theorem Prime.exists_isPrimitiveRootMod {p : ℕ} (hp : p.Prime) :
    ∃ g : ℕ, IsPrimitiveRootMod g p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := ZMod.exists_orderOf_natCast_eq_totient (n := p)
  rw [Nat.totient_prime hp] at hg
  exact ⟨g, (isPrimitiveRootMod_iff_orderOf hp).mpr hg⟩

end Nat

/-! ### Part 2: Prime-Cyclotomic Irreducibility, Quotient Fields, and Divisor Rigidities -/

namespace Polynomial

section SumRangeXPow

private lemma degree_sum_range_X_pow_lt {R : Type*} [Semiring R] [Nontrivial R] (m : ℕ) :
    (∑ i ∈ Finset.range m, (X : R[X]) ^ i).degree < ((X : R[X]) ^ m).degree := by
  rw [degree_X_pow]
  refine (degree_sum_le (Finset.range m) (fun i ↦ (X : R[X]) ^ i)).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun i hi ↦ ?_
  rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)

/-- Over any nontrivial semiring $R$, for $1 \le k$,
$\sum_{i = 0}^{k - 1} X^i \in R[X]$ is monic. -/
theorem monic_sum_range_X_pow {R : Type*} [Semiring R] [Nontrivial R] {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range k, (X : R[X]) ^ i).Monic := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Finset.sum_range_succ, add_comm]
  exact (monic_X_pow m).add_of_left (degree_sum_range_X_pow_lt m)

/-- Over any nontrivial semiring $R$, $\deg(\sum_{i = 0}^{k - 1} X^i) = k - 1$. -/
theorem natDegree_sum_range_X_pow {R : Type*} [Semiring R] [Nontrivial R] (k : ℕ) :
    (∑ i ∈ Finset.range k, (X : R[X]) ^ i).natDegree = k - 1 := by
  rcases k with _ | m
  · simp
  · rw [Finset.sum_range_succ, add_comm, Nat.add_sub_cancel,
      natDegree_add_eq_left_of_degree_lt (degree_sum_range_X_pow_lt m), natDegree_X_pow]

/-- If $k$ is prime and $\lvert F \rvert$ is a primitive root modulo $k$, then $\Phi_k(X)$ is
irreducible over $F$. -/
theorem irreducible_cyclotomic_prime_of_isPrimitiveRootMod {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k) :
    Irreducible (cyclotomic k F) :=
  (PaperLib.Polynomial.irreducible_cyclotomic_prime_iff_orderOf_eq_sub_one F hk hprim.coprime).mpr
    ((Nat.isPrimitiveRootMod_iff_orderOf hk).mp hprim)

/-- **Prime-cyclotomic irreducibility from primitive roots**: for any finite field $F$ and prime $k$
such that $\lvert F \rvert$ is a primitive root modulo $k$, $\sum_{i = 0}^{k - 1} X^i \in F[X]$ is
irreducible over $F$ (with $\gcd(\lvert F \rvert, k) = 1$ derived automatically). -/
theorem irreducible_sum_range_X_pow_of_isPrimitiveRootMod {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k) :
    Irreducible (∑ i ∈ Finset.range k, (X : F[X]) ^ i) :=
  (PaperLib.Polynomial.irreducible_sum_range_X_pow_iff_orderOf_eq_sub_one F hk hprim.coprime).mpr
    ((Nat.isPrimitiveRootMod_iff_orderOf hk).mp hprim)

/-- For a finite field $F$ and a prime $k$ coprime to $\lvert F \rvert$,
$\sum_{i = 0}^{k - 1} X^i \in F[X]$ is irreducible over $F$ iff $\lvert F \rvert$ is a primitive
root modulo $k$. -/
theorem irreducible_sum_range_X_pow_iff_isPrimitiveRootMod (F : Type*) [Field F] [Fintype F]
    {k : ℕ} (hk : k.Prime) (hcop : (Fintype.card F).Coprime k) :
    Irreducible (∑ i ∈ Finset.range k, (X : F[X]) ^ i) ↔
      Nat.IsPrimitiveRootMod (Fintype.card F) k := by
  rw [PaperLib.Polynomial.irreducible_sum_range_X_pow_iff_orderOf_eq_sub_one F hk hcop,
    Nat.isPrimitiveRootMod_iff_orderOf hk]

end SumRangeXPow

end Polynomial

namespace AdjoinRoot

section CoeffEquiv

private lemma mk_sum_coeff_modByMonic_eq {R : Type*} [CommRing R] [Nontrivial R] {g : R[X]}
    (hg : g.Monic) (f : R[X]) :
    mk g (∑ j : Fin g.natDegree, C ((f %ₘ g).coeff j) * X ^ (j : ℕ)) = mk g f := by
  rcases eq_or_ne g.natDegree 0 with hd0 | hd0
  · have hg1 : g = 1 := by rw [hg.as_sum, hd0]; simp
    subst hg1; simp [mk_eq_zero.mpr (one_dvd _)]
  · have hsum : ∑ j : Fin g.natDegree, C ((f %ₘ g).coeff j) * X ^ (j : ℕ) = f %ₘ g := by
      ext n
      rw [← lcoeff_apply, map_sum]
      simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hn : n < g.natDegree
      · rw [Finset.sum_eq_single ⟨n, hn⟩]
        · simp
        · intro b _ hb; simp only [ite_eq_right_iff]; exact fun heq ↦ absurd (Fin.ext heq.symm) hb
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [Finset.sum_eq_zero fun b _ ↦ by have := b.isLt; simp [show n ≠ (b : ℕ) by omega]]
        have hdeg : (f %ₘ g).degree < (n : WithBot ℕ) :=
          (degree_modByMonic_lt f hg).trans_le
            (by rw [degree_eq_natDegree hg.ne_zero]; exact WithBot.coe_le_coe.mpr (not_lt.mp hn))
        exact (coeff_eq_zero_of_degree_lt hdeg).symm
    rw [hsum, mk_modByMonic]

/-- Explicit $R$-linear equivalence between `AdjoinRoot g` for a monic polynomial $g \in R[X]$
over a nontrivial commutative ring $R$ and `Fin g.natDegree → R`, sending `mk g f` to
`fun j ↦ (f %ₘ g).coeff j`. -/
noncomputable def modByMonicCoeffEquiv {R : Type*} [CommRing R] [Nontrivial R]
    {g : R[X]} (hg : g.Monic) : AdjoinRoot g ≃ₗ[R] (Fin g.natDegree → R) :=
  let π : R[X] →ₗ[R] AdjoinRoot g := (mkₐ g).toLinearMap
  have hsurj : Function.Surjective π := by rw [AlgHom.coe_toLinearMap, coe_mkₐ]; exact mk_surjective
  let toCoeff : R[X] →ₗ[R] (Fin g.natDegree → R) :=
    { toFun := fun f j ↦ (f %ₘ g).coeff j
      map_add' := fun f₁ f₂ ↦ by ext j; simp [add_modByMonic]
      map_smul' := fun c f ↦ by ext j; simp [smul_modByMonic] }
  have hker : LinearMap.ker π ≤ LinearMap.ker toCoeff := fun f hf ↦ by
    have hdvd : g ∣ f := mk_eq_zero.mp (by simpa [π] using hf)
    ext j; simp [toCoeff, (modByMonic_eq_zero_iff_dvd hg).mpr hdvd]
  have hquot : ∀ q : R[X],
      (π.quotKerEquivOfSurjective hsurj).symm (mk g q) = Submodule.Quotient.mk q := fun q ↦ by
    apply (π.quotKerEquivOfSurjective hsurj).injective
    rw [LinearEquiv.apply_symm_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]; rfl
  LinearEquiv.ofLinearMap
    (((LinearMap.ker π).liftQ toCoeff hker).comp
      (π.quotKerEquivOfSurjective hsurj).symm.toLinearMap)
    { toFun := fun v ↦ mk g (∑ j : Fin g.natDegree, C (v j) * X ^ (j : ℕ))
      map_add' := fun v₁ v₂ ↦ by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, Algebra.smul_def (r := c) (x := mk g _), algebraMap_eq, ← mk_C,
          ← map_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc] }
    (LinearMap.ext fun v ↦ by
      ext j
      set p : R[X] := ∑ i : Fin g.natDegree, C (v i) * X ^ (i : ℕ)
      have hp_deg : p.degree < g.degree := by
        rw [degree_eq_natDegree hg.ne_zero]
        refine (degree_sum_le Finset.univ
          (fun i : Fin g.natDegree ↦ C (v i) * X ^ (i : ℕ))).trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe g.natDegree)).mpr fun i _ ↦ ?_
        exact (degree_C_mul_X_pow_le (i : ℕ) (v i)).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)
      change ((LinearMap.ker π).liftQ toCoeff hker
        ((π.quotKerEquivOfSurjective hsurj).symm (mk g p))) j = v j
      rw [hquot p, Submodule.liftQ_apply]
      change (p %ₘ g).coeff j = v j
      rw [(modByMonic_eq_self_iff hg).mpr hp_deg]
      simp [p, coeff_C_mul, coeff_X_pow, ← Fin.ext_iff])
    (LinearMap.ext fun x ↦ by
      obtain ⟨f, rfl⟩ := mk_surjective x
      change mk g (∑ j : Fin g.natDegree, C (((LinearMap.ker π).liftQ toCoeff hker
        ((π.quotKerEquivOfSurjective hsurj).symm (mk g f))) j) * X ^ (j : ℕ)) = mk g f
      rw [hquot f, Submodule.liftQ_apply]
      exact mk_sum_coeff_modByMonic_eq hg f)

@[simp, grind =]
theorem modByMonicCoeffEquiv_symm_apply {R : Type*} [CommRing R] [Nontrivial R] {g : R[X]}
    (hg : g.Monic) (v : Fin g.natDegree → R) :
    (modByMonicCoeffEquiv hg).symm v = mk g (∑ j : Fin g.natDegree, C (v j) * X ^ (j : ℕ)) := rfl

@[simp, grind =]
theorem modByMonicCoeffEquiv_mk {R : Type*} [CommRing R] [Nontrivial R] {g : R[X]}
    (hg : g.Monic) (f : R[X]) (j : Fin g.natDegree) :
    modByMonicCoeffEquiv hg (mk g f) j = (f %ₘ g).coeff j := by
  have heq : modByMonicCoeffEquiv hg (mk g f) = fun i : Fin g.natDegree ↦ (f %ₘ g).coeff i :=
    (modByMonicCoeffEquiv hg).toEquiv.eq_symm_apply.mp
      ((mk_sum_coeff_modByMonic_eq hg f).symm.trans (modByMonicCoeffEquiv_symm_apply hg _).symm)
  exact congrFun heq j

/-- Explicit $F$-linear equivalence between `AdjoinRoot (∑ i ∈ Finset.range k, X ^ i)` ($1 \le k$)
and `Fin (k - 1) → F`, sending `mk _ f` to `fun j ↦ (f %ₘ ∑ i ∈ Finset.range k, X ^ i).coeff j`. -/
noncomputable def sumRangeXPowCoeffEquiv (F : Type*) [Field F] {k : ℕ} (hk : 1 ≤ k) :
    AdjoinRoot (∑ i ∈ Finset.range k, (X : F[X]) ^ i) ≃ₗ[F] (Fin (k - 1) → F) :=
  (modByMonicCoeffEquiv (monic_sum_range_X_pow (R := F) hk)).trans
    (LinearEquiv.funCongrLeft F F (finCongr (natDegree_sum_range_X_pow (R := F) k).symm))

@[simp, grind =]
theorem sumRangeXPowCoeffEquiv_mk (F : Type*) [Field F] {k : ℕ} (hk : 1 ≤ k)
    (f : F[X]) (j : Fin (k - 1)) :
    sumRangeXPowCoeffEquiv F hk (mk (∑ i ∈ Finset.range k, (X : F[X]) ^ i) f) j =
      (f %ₘ ∑ i ∈ Finset.range k, (X : F[X]) ^ i).coeff j := by
  simp [sumRangeXPowCoeffEquiv]

/-- On polynomials of degree strictly below $k - 1$, `AdjoinRoot.sumRangeXPowCoeffEquiv` reads off
`f.coeff j` directly without reduction. -/
theorem sumRangeXPowCoeffEquiv_apply_of_degree_lt (F : Type*) [Field F] {k : ℕ} (hk : 1 ≤ k)
    {f : F[X]} (hf : f.degree < ((k - 1 : ℕ) : WithBot ℕ)) (j : Fin (k - 1)) :
    sumRangeXPowCoeffEquiv F hk (mk (∑ i ∈ Finset.range k, (X : F[X]) ^ i) f) j = f.coeff j := by
  rw [sumRangeXPowCoeffEquiv_mk]
  have hmonic := monic_sum_range_X_pow (R := F) hk
  have hdeg : (∑ i ∈ Finset.range k, (X : F[X]) ^ i).degree = ((k - 1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hmonic.ne_zero, natDegree_sum_range_X_pow]
  rw [(modByMonic_eq_self_iff hmonic).mpr (hf.trans_eq hdeg.symm)]

@[simp, grind =]
theorem sumRangeXPowCoeffEquiv_symm_apply (F : Type*) [Field F] {k : ℕ} (hk : 1 ≤ k)
    (v : Fin (k - 1) → F) :
    (sumRangeXPowCoeffEquiv F hk).symm v =
      mk (∑ i ∈ Finset.range k, (X : F[X]) ^ i) (∑ j : Fin (k - 1), C (v j) * X ^ (j : ℕ)) := by
  simp only [sumRangeXPowCoeffEquiv, LinearEquiv.symm_trans_apply, modByMonicCoeffEquiv_symm_apply]
  congr 1
  exact Equiv.sum_comp (finCongr (natDegree_sum_range_X_pow (R := F) k))
    (fun j : Fin (k - 1) ↦ C (v j) * X ^ (j : ℕ))

/-- Over a finite field $F$, `AdjoinRoot (∑ i ∈ Finset.range k, X ^ i)` ($1 \le k$) is finite. -/
theorem finite_sum_range_X_pow (F : Type*) [Field F] [Finite F] {k : ℕ} (hk : 1 ≤ k) :
    Finite (AdjoinRoot (∑ i ∈ Finset.range k, (X : F[X]) ^ i)) :=
  Finite.of_equiv (Fin (k - 1) → F) (sumRangeXPowCoeffEquiv F hk).symm.toEquiv

/-- Over a finite field $F$, `AdjoinRoot (∑ i ∈ Finset.range k, X ^ i)` ($1 \le k$) has exact
cardinality $\lvert F \rvert^{k - 1}$. -/
theorem natCard_sum_range_X_pow (F : Type*) [Field F] [Fintype F] {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (AdjoinRoot (∑ i ∈ Finset.range k, (X : F[X]) ^ i)) = Fintype.card F ^ (k - 1) := by
  rw [Nat.card_congr (sumRangeXPowCoeffEquiv F hk).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

/-- Over any field $F$, `AdjoinRoot (∑ i ∈ Finset.range k, X ^ i)` ($1 \le k$) has $F$-dimension
$k - 1$. -/
theorem finrank_sum_range_X_pow (F : Type*) [Field F] {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank F (AdjoinRoot (∑ i ∈ Finset.range k, (X : F[X]) ^ i)) = k - 1 := by
  rw [(sumRangeXPowCoeffEquiv F hk).finrank_eq, Module.finrank_fin_fun]

/-- When $\sum_{i = 0}^{k - 1} X^i \in F[X]$ is irreducible over $F$, its quotient
`AdjoinRoot (∑ i ∈ Finset.range k, X ^ i)` is a field. -/
theorem isField_sum_range_X_pow {F : Type*} [Field F] {k : ℕ}
    (hirr : Irreducible (∑ i ∈ Finset.range k, (X : F[X]) ^ i)) :
    IsField (AdjoinRoot (∑ i ∈ Finset.range k, (X : F[X]) ^ i)) := by
  have : Fact (Irreducible (∑ i ∈ Finset.range k, (X : F[X]) ^ i)) := ⟨hirr⟩
  exact Field.toIsField (AdjoinRoot (∑ i ∈ Finset.range k, (X : F[X]) ^ i))

end CoeffEquiv

end AdjoinRoot

namespace Polynomial

section DivisorClassificationAndDegreeBound

private lemma eq_one_or_eq_of_monic_of_dvd_of_irreducible {F : Type*} [Field F] {p g : F[X]}
    (hp_monic : p.Monic) (hp_irr : Irreducible p) (hg_monic : g.Monic) (hdvd : g ∣ p) :
    g = 1 ∨ g = p := by
  obtain ⟨h, hp_eq⟩ := hdvd
  rcases hp_irr.isUnit_or_isUnit hp_eq with hu | hu
  · exact Or.inl (hg_monic.eq_one_of_isUnit hu)
  · have hh_monic : h.Monic := hg_monic.of_mul_monic_left (hp_eq ▸ hp_monic)
    rw [hh_monic.eq_one_of_isUnit hu, mul_one] at hp_eq; exact Or.inr hp_eq.symm

/-- Over any field $F$, if $\sum_{i = 0}^{k - 1} X^i \in F[X]$ is irreducible, then the monic
divisors of $X^k - 1$ in $F[X]$ are precisely $1$, $X - 1$, $\sum_{i = 0}^{k - 1} X^i$, and
$X^k - 1$. -/
theorem monic_dvd_X_pow_sub_one_iff_of_irreducible {F : Type*} [Field F] {k : ℕ}
    (hirr : Irreducible (∑ i ∈ Finset.range k, (X : F[X]) ^ i)) {g : F[X]} (hg : g.Monic) :
    g ∣ X ^ k - 1 ↔ g = 1 ∨ g = X - 1 ∨ g = (∑ i ∈ Finset.range k, X ^ i) ∨ g = X ^ k - 1 := by
  set pk : F[X] := ∑ i ∈ Finset.range k, X ^ i
  have hk1 : 1 ≤ k := by
    rcases eq_or_ne k 0 with rfl | hk0
    · exact absurd hirr (by simp [pk])
    · exact Nat.one_le_iff_ne_zero.mpr hk0
  have hpk_monic : pk.Monic := monic_sum_range_X_pow hk1
  have hX1_monic : (X - 1 : F[X]).Monic := by simpa using monic_X_sub_C (1 : F)
  have hX1_irr : Irreducible (X - 1 : F[X]) := by simpa using irreducible_X_sub_C (1 : F)
  have hfac : (X - 1 : F[X]) * pk = X ^ k - 1 := mul_comm pk (X - 1) ▸ geom_sum_mul X k
  refine ⟨fun hdvd ↦ ?_, ?_⟩
  · rw [← hfac] at hdvd
    by_cases hX1_dvd : X - 1 ∣ g
    · obtain ⟨h, rfl⟩ := hX1_dvd
      have hh_monic : h.Monic := hX1_monic.of_mul_monic_left hg
      have hh_dvd : h ∣ pk := (mul_dvd_mul_iff_left hX1_monic.ne_zero).mp hdvd
      rcases eq_one_or_eq_of_monic_of_dvd_of_irreducible hpk_monic hirr hh_monic hh_dvd with
        rfl | rfl
      · exact Or.inr (Or.inl (mul_one _))
      · exact Or.inr (Or.inr (Or.inr hfac))
    · have hcop : IsCoprime g (X - 1) := (hX1_irr.coprime_iff_not_dvd.mpr hX1_dvd).symm
      rcases eq_one_or_eq_of_monic_of_dvd_of_irreducible hpk_monic hirr hg
        (hcop.dvd_of_dvd_mul_left hdvd) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_dvd _
    · exact ⟨pk, hfac.symm⟩
    · exact ⟨X - 1, by rw [mul_comm, hfac]⟩
    · exact dvd_rfl

/-- **Monic divisor classification of $X^k - 1$**: over a finite field $F$, for a prime $k$ such
that $\lvert F \rvert$ is a primitive root modulo $k$, a monic polynomial $g \in F[X]$ divides
$X^k - 1$ iff $g \in \{1, X - 1, \sum_{i = 0}^{k - 1} X^i, X^k - 1\}$. -/
theorem monic_dvd_X_pow_sub_one_iff_of_isPrimitiveRootMod {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {g : F[X]} (hg : g.Monic) :
    g ∣ X ^ k - 1 ↔ g = 1 ∨ g = X - 1 ∨ g = (∑ i ∈ Finset.range k, X ^ i) ∨ g = X ^ k - 1 :=
  monic_dvd_X_pow_sub_one_iff_of_irreducible
    (irreducible_sum_range_X_pow_of_isPrimitiveRootMod hk hprim) hg

private lemma pow_sub_one_dvd_pow_sub_one_iff {q d s : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    q ^ d - 1 ∣ q ^ s - 1 ↔ d ∣ s := by
  have hqd1 : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
  refine ⟨fun hdvd ↦ ?_, ?_⟩
  · have hstep : ∀ m r : ℕ, r < d → q ^ d - 1 ∣ q ^ (d * m + r) - 1 → r = 0 := by
      intro m; induction m with
      | zero =>
        intro r hr hdvd0; rw [mul_zero, zero_add] at hdvd0; by_contra hr0
        have hpos : 0 < q ^ r - 1 := by
          have : 2 ≤ q ^ r := le_trans hq (Nat.le_self_pow hr0 q); omega
        have hlt : q ^ r - 1 < q ^ d - 1 := by
          have hpow_lt : q ^ r < q ^ d := Nat.pow_lt_pow_right (by omega : 1 < q) hr; omega
        exact absurd (Nat.le_of_dvd hpos hdvd0) (not_le.mpr hlt)
      | succ m ih =>
        intro r hr hdvd_succ; refine ih r hr (Int.natCast_dvd_natCast.mp ?_)
        have hdvdZ : ((q ^ d - 1 : ℕ) : ℤ) ∣ ((q ^ (d * (m + 1) + r) - 1 : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr hdvd_succ
        have hsub : ((q ^ (d * (m + 1) + r) - 1 : ℕ) : ℤ) - ((q ^ (d * m + r) - 1 : ℕ) : ℤ) =
            ((q ^ d - 1 : ℕ) : ℤ) * (q : ℤ) ^ (d * m + r) := by
          rw [Nat.cast_sub (Nat.one_le_pow _ q (by omega)),
            Nat.cast_sub (Nat.one_le_pow _ q (by omega)), Nat.cast_sub hqd1]
          push_cast; rw [show d * (m + 1) + r = d + (d * m + r) by ring, pow_add]; ring
        have hmul_dvd : ((q ^ d - 1 : ℕ) : ℤ) ∣
            ((q ^ (d * (m + 1) + r) - 1 : ℕ) : ℤ) - ((q ^ (d * m + r) - 1 : ℕ) : ℤ) :=
          hsub ▸ dvd_mul_right _ _
        simpa using dvd_sub hdvdZ hmul_dvd
    exact Nat.dvd_of_mod_eq_zero
      (hstep (s / d) (s % d) (Nat.mod_lt s hd) (by rwa [Nat.div_add_mod]))
  · rintro ⟨m, rfl⟩
    refine Int.natCast_dvd_natCast.mp ⟨∑ i ∈ Finset.range m, ((q ^ d : ℤ) ^ i), ?_⟩
    rw [Nat.cast_sub (Nat.one_le_pow _ q (by omega)), Nat.cast_sub hqd1]
    push_cast; rw [mul_comm ((q : ℤ) ^ d - 1), geom_sum_mul, ← pow_mul]

/-- **Finite-field order degree divisibility**: over a finite field $F$, if $1 \le s$,
$\lvert F \rvert^s \equiv 1 \pmod{k}$, and $r \in F[X]$ is an irreducible divisor of $X^k - 1$,
then $\deg r \mid s$. -/
theorem natDegree_dvd_of_irreducible_of_dvd_X_pow_sub_one {F : Type*} [Field F] [Fintype F]
    {k s : ℕ} (hs : 1 ≤ s) (hmod : Fintype.card F ^ s ≡ 1 [MOD k])
    {r : F[X]} (hr : Irreducible r) (hdvd : r ∣ X ^ k - 1) : r.natDegree ∣ s := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqs_gt : 1 < q ^ s := Nat.one_lt_pow (by omega) hq2
  obtain ⟨m, hm⟩ : k ∣ q ^ s - 1 := (Nat.modEq_iff_dvd' hqs_gt.le).mp hmod.symm
  have hXk_dvd : (X ^ k - 1 : F[X]) ∣ X ^ (q ^ s - 1) - 1 :=
    ⟨∑ i ∈ Finset.range m, (X ^ k : F[X]) ^ i, by rw [mul_comm, geom_sum_mul, ← pow_mul, ← hm]⟩
  have hr_dvd_qs : r ∣ X ^ (q ^ s) - X := by
    have hmul : (X ^ (q ^ s) - X : F[X]) = X * (X ^ (q ^ s - 1) - 1) := by
      calc (X ^ (q ^ s) - X : F[X])
          = X ^ (1 + (q ^ s - 1)) - X * 1 := by rw [show 1 + (q ^ s - 1) = q ^ s by omega, mul_one]
        _ = X * (X ^ (q ^ s - 1) - 1) := by rw [pow_add, pow_one, mul_sub]
    exact hmul ▸ (hdvd.trans hXk_dvd).trans (dvd_mul_left _ X)
  have : Fact (Irreducible r) := ⟨hr⟩
  let K := AdjoinRoot r
  set d := r.natDegree
  have hd_pos : 1 ≤ d := hr.natDegree_pos
  let hpb := AdjoinRoot.powerBasis hr.ne_zero
  have hcardK : Nat.card K = q ^ d := by
    rw [Nat.card_congr hpb.basis.equivFun.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin, AdjoinRoot.powerBasis_dim]
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hcardK]; positivity)
  obtain ⟨p, hcharF, f₀, hp, hq_eq⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  have hcharK : CharP K p :=
    (RingHom.charP_iff (algebraMap F K) (algebraMap F K).injective p).mp hcharF
  let ψ : K →+* K := (frobenius K p) ^ ((f₀ : ℕ) * s)
  have hψ_apply : ∀ x : K, ψ x = x ^ (q ^ s) := fun x ↦ by
    change ((frobenius K p)^[(f₀ : ℕ) * s]) x = x ^ (Fintype.card F ^ s)
    rw [iterate_frobenius, hq_eq, ← pow_mul]
  have hF_fix : ∀ (t : ℕ) (c : F), c ^ (q ^ t) = c := fun t c ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]
  have hψ_alg : ∀ c : F, ψ (algebraMap F K c) = algebraMap F K c := fun c ↦ by
    rw [hψ_apply, ← map_pow, hF_fix s c]
  have hψ_root : ψ (AdjoinRoot.root r) = AdjoinRoot.root r := by
    rw [hψ_apply, ← sub_eq_zero]
    simpa [map_sub, map_pow, AdjoinRoot.mk_X] using AdjoinRoot.mk_eq_zero.mpr hr_dvd_qs
  have hψ_id : ∀ x : K, x ^ (q ^ s) = x := fun x ↦ by
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← hψ_apply, ← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.hom_eval₂,
      show ψ.comp (algebraMap F K) = algebraMap F K from RingHom.ext hψ_alg, hψ_root]
  obtain ⟨u, hu_ord⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Kˣ)
  have hu_pow : u ^ (q ^ s - 1) = 1 := by
    apply Units.ext
    have hmul : (u : K) * (u : K) ^ (q ^ s - 1) = (u : K) * 1 := by
      rw [← pow_succ', show q ^ s - 1 + 1 = q ^ s by omega, hψ_id (u : K), mul_one]
    simpa using mul_left_cancel₀ u.ne_zero hmul
  have hcard_units : Nat.card Kˣ = q ^ d - 1 := by
    let : Fintype K := Fintype.ofFinite K
    have hcardF : Fintype.card K = q ^ d := by rwa [← Nat.card_eq_fintype_card]
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardF]
  have hdvd_pow : q ^ d - 1 ∣ q ^ s - 1 := by
    rw [← hcard_units, ← hu_ord]; exact orderOf_dvd_of_pow_eq_one hu_pow
  exact (pow_sub_one_dvd_pow_sub_one_iff hq2 hd_pos).mp hdvd_pow

/-- **Finite-field order degree bound**: over a finite field $F$, if $1 \le s$,
$\lvert F \rvert^s \equiv 1 \pmod{k}$, and $r \in F[X]$ is an irreducible divisor of $X^k - 1$,
then $\deg r \le s$. -/
theorem natDegree_le_of_irreducible_of_dvd_X_pow_sub_one {F : Type*} [Field F] [Fintype F]
    {k s : ℕ} (hs : 1 ≤ s) (hmod : Fintype.card F ^ s ≡ 1 [MOD k])
    {r : F[X]} (hr : Irreducible r) (hdvd : r ∣ X ^ k - 1) : r.natDegree ≤ s :=
  Nat.le_of_dvd hs (natDegree_dvd_of_irreducible_of_dvd_X_pow_sub_one hs hmod hr hdvd)

/-- Concrete sharpness witness at $s = 0$: over $\mathbb{F}_2$ at $k = 3$,
$r = X^2 + X + 1 \in \mathbb{F}_2[X]$ satisfies $\lvert \mathbb{F}_2 \rvert^0 \equiv 1 \pmod{3}$,
is irreducible over $\mathbb{F}_2$, divides $X^3 - 1$, and has $\deg r = 2 \nleq 0$. -/
theorem irreducible_X_sq_add_X_add_one_zmod_two_dvd_X_cube_sub_one :
    Fintype.card (ZMod 2) ^ 0 ≡ 1 [MOD 3] ∧ Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) ∧
      (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ X ^ 3 - 1 ∧
      ¬ (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree ≤ 0 := by
  have hsum : (∑ i ∈ Finset.range 3, (X : (ZMod 2)[X]) ^ i) = X ^ 2 + X + 1 := by
    simp [Finset.sum_range_succ]; ring
  have hprim : Nat.IsPrimitiveRootMod (Fintype.card (ZMod 2)) 3 := by rw [ZMod.card]; decide
  have hirr : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) :=
    hsum ▸ irreducible_sum_range_X_pow_of_isPrimitiveRootMod (by decide) hprim
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
    rw [← hsum, natDegree_sum_range_X_pow]
  exact ⟨rfl, hirr, ⟨X - 1, by ring⟩, by omega⟩

/-- Sharpness of `1 ≤ s` in `Polynomial.natDegree_le_of_irreducible_of_dvd_X_pow_sub_one`: at
$F = \mathbb{F}_2$, $k = 3$, $s = 0$, there exists an irreducible divisor $r \mid X^3 - 1$ over
$\mathbb{F}_2$ with $\lvert \mathbb{F}_2 \rvert^0 \equiv 1 \pmod{3}$ and $\deg r > 0$. -/
theorem exists_irreducible_dvd_X_pow_sub_one_natDegree_gt_zero :
    ∃ r : (ZMod 2)[X], Fintype.card (ZMod 2) ^ 0 ≡ 1 [MOD 3] ∧
      Irreducible r ∧ r ∣ X ^ 3 - 1 ∧ ¬ r.natDegree ≤ 0 :=
  ⟨X ^ 2 + X + 1, irreducible_X_sq_add_X_add_one_zmod_two_dvd_X_cube_sub_one⟩

end DivisorClassificationAndDegreeBound

end Polynomial

/-! ### Part 3: Relative Prime Density and Artin's Conjecture on Primitive Roots -/

namespace Nat

/-- A subset $S \subseteq \mathbb{N}$ has **positive relative asymptotic prime density** if the
proportion of primes $p \le N$ lying in $S$ converges as $N \to \infty$ to a strictly positive real
limit $\delta > 0$. -/
def HasPosPrimeDensity (S : Set ℕ) : Prop :=
  let _ : DecidablePred (· ∈ S) := Classical.decPred _
  ∃ δ > (0 : ℝ), Filter.Tendsto (fun N : ℕ ↦
    (#((Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ p ∈ S)) : ℝ) /
      (#((Finset.range (N + 1)).filter Nat.Prime) : ℝ)) Filter.atTop (nhds δ)

/-- Definitional equality for `Nat.HasPosPrimeDensity`. -/
lemma hasPosPrimeDensity_def (S : Set ℕ) :
    HasPosPrimeDensity S = (let _ : DecidablePred (· ∈ S) := Classical.decPred _
      ∃ δ > (0 : ℝ), Filter.Tendsto (fun N : ℕ ↦
        (#((Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ p ∈ S)) : ℝ) /
          (#((Finset.range (N + 1)).filter Nat.Prime) : ℝ)) Filter.atTop (nhds δ)) := rfl

@[simp, grind =]
theorem hasPosPrimeDensity_iff {S : Set ℕ} [DecidablePred (· ∈ S)] :
    HasPosPrimeDensity S ↔ ∃ δ > (0 : ℝ), Filter.Tendsto (fun N : ℕ ↦
      (#((Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ p ∈ S)) : ℝ) /
        (#((Finset.range (N + 1)).filter Nat.Prime) : ℝ)) Filter.atTop (nhds δ) := by
  rw [hasPosPrimeDensity_def]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  have hfun : (let _ : DecidablePred (· ∈ S) := Classical.decPred _
      fun N : ℕ ↦ (#((Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ p ∈ S)) : ℝ) /
        (#((Finset.range (N + 1)).filter Nat.Prime) : ℝ)) =
      (fun N : ℕ ↦ (#((Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ p ∈ S)) : ℝ) /
        (#((Finset.range (N + 1)).filter Nat.Prime) : ℝ)) := by
    ext N
    have hflt : (let _ : DecidablePred (· ∈ S) := Classical.decPred _
        (Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ p ∈ S)) =
        (Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ p ∈ S) := by
      ext p; simp only [Finset.mem_filter]
    rw [hflt]
  rw [hfun]

/-- Decidability-free characterization of `Nat.HasPosPrimeDensity` via `Set.ncard`. -/
theorem hasPosPrimeDensity_iff_ncard {S : Set ℕ} :
    HasPosPrimeDensity S ↔ ∃ δ > (0 : ℝ), Filter.Tendsto (fun N : ℕ ↦
      (Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ p ∈ S} : ℝ) /
        (Set.ncard {p : ℕ | p ≤ N ∧ p.Prime} : ℝ)) Filter.atTop (nhds δ) := by
  classical
  rw [hasPosPrimeDensity_iff (S := S)]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  have hc1 : ∀ N : ℕ, Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ p ∈ S} =
      #((Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ p ∈ S)) := fun N ↦ by
    rw [show {p : ℕ | p ≤ N ∧ p.Prime ∧ p ∈ S} =
      (((Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ p ∈ S) : Finset ℕ) : Set ℕ) by
        ext p; simp, Set.ncard_coe_finset]
  have hc2 : ∀ N : ℕ, Set.ncard {p : ℕ | p ≤ N ∧ p.Prime} =
      #((Finset.range (N + 1)).filter Nat.Prime) := fun N ↦ by
    rw [show {p : ℕ | p ≤ N ∧ p.Prime} =
      (((Finset.range (N + 1)).filter Nat.Prime : Finset ℕ) : Set ℕ) by ext p; simp,
      Set.ncard_coe_finset]
  simp only [hc1, hc2]

private lemma tendsto_card_filter_prime_atTop :
    Filter.Tendsto (fun N : ℕ ↦ #((Finset.range (N + 1)).filter Nat.Prime))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro B
  obtain ⟨T, hT_sub, hT_card⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq B
  refine ⟨T.sup id, fun N hN ↦ ?_⟩
  rw [← hT_card]; refine Finset.card_le_card fun p hp ↦ ?_
  have hp_le : p ≤ T.sup id := Finset.le_sup (f := id) hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hT_sub hp⟩

/-- **Positive prime density implies infinitude**: under standard Lean axioms, Euclid's
infinitude of primes forces every set $S \subseteq \mathbb{N}$ with `Nat.HasPosPrimeDensity S` to
contain infinitely many primes. -/
theorem HasPosPrimeDensity.infinite {S : Set ℕ} (h : HasPosPrimeDensity S) :
    {p : ℕ | p.Prime ∧ p ∈ S}.Infinite := by
  classical
  obtain ⟨δ, hδ_pos, htend⟩ := (hasPosPrimeDensity_iff (S := S)).mp h
  intro hfin; set F := hfin.toFinset
  have hle_num : ∀ N : ℕ,
      #((Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ p ∈ S)) ≤ #F := fun N ↦
    Finset.card_le_card fun p hp ↦ hfin.mem_toFinset.mpr (Finset.mem_filter.mp hp).2
  have hdenom_top : Filter.Tendsto (fun N : ℕ ↦ (#((Finset.range (N + 1)).filter Nat.Prime) : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_card_filter_prime_atTop
  have hub_zero := tendsto_const_nhds (x := (#F : ℝ)).div_atTop hdenom_top
  have hzero : Filter.Tendsto (fun N : ℕ ↦
      (#((Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ p ∈ S)) : ℝ) /
        (#((Finset.range (N + 1)).filter Nat.Prime) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub_zero (fun _ ↦ by positivity)
      (fun N ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (hle_num N)) (Nat.cast_nonneg _))
  linarith [tendsto_nhds_unique htend hzero]

/-- Any set $S \subseteq \mathbb{N}$ with positive relative prime density is itself infinite. -/
theorem HasPosPrimeDensity.infinite_set {S : Set ℕ} (h : HasPosPrimeDensity S) : S.Infinite :=
  h.infinite.mono fun _ hp ↦ (Set.mem_ofPred_eq.mp hp).2

/-- If $S$ contains only finitely many primes, then `Nat.HasPosPrimeDensity S` fails. -/
theorem not_hasPosPrimeDensity_of_finite {S : Set ℕ} (hfin : {p : ℕ | p.Prime ∧ p ∈ S}.Finite) :
    ¬ HasPosPrimeDensity S := fun h ↦ h.infinite hfin

/-- Positive witness: `Set.univ` has relative prime density $1 > 0$. -/
theorem hasPosPrimeDensity_univ : HasPosPrimeDensity Set.univ := by
  classical
  rw [hasPosPrimeDensity_iff (S := Set.univ)]
  refine ⟨1, one_pos, tendsto_const_nhds.congr' ?_⟩
  rw [Filter.EventuallyEq, Filter.eventually_atTop]; refine ⟨2, fun N hN ↦ ?_⟩
  have hpos : 0 < #((Finset.range (N + 1)).filter Nat.Prime) :=
    Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), prime_two⟩⟩
  have hne : (#((Finset.range (N + 1)).filter Nat.Prime) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp [div_self hne]

/-- Positive witness: the set of odd natural numbers has relative prime density $1 > 0$. -/
theorem hasPosPrimeDensity_setOf_odd : HasPosPrimeDensity {n : ℕ | Odd n} := by
  classical
  rw [hasPosPrimeDensity_iff (S := {n : ℕ | Odd n})]
  have hdenom_top : Filter.Tendsto (fun N : ℕ ↦ (#((Finset.range (N + 1)).filter Nat.Prime) : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_card_filter_prime_atTop
  have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hdenom_top
  have hsub_one : Filter.Tendsto
      (fun N : ℕ ↦ (1 : ℝ) - (1 : ℝ) / (#((Finset.range (N + 1)).filter Nat.Prime) : ℝ))
      Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  refine ⟨1, one_pos, hsub_one.congr' ?_⟩
  rw [Filter.EventuallyEq, Filter.eventually_atTop]; refine ⟨2, fun N hN ↦ ?_⟩
  set P := (Finset.range (N + 1)).filter Nat.Prime
  have h2P : 2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), prime_two⟩
  have hP_pos : 1 ≤ #P := Finset.one_le_card.mpr ⟨2, h2P⟩
  have hP_ne : (#P : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hflt :
      (Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ p ∈ {n : ℕ | Odd n}) = P.erase 2 := by
    ext p; simp only [P, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    refine ⟨fun ⟨hlt, hp, hodd⟩ ↦ ⟨?_, hlt, hp⟩,
      fun ⟨hne2, hlt, hp⟩ ↦ ⟨hlt, hp, hp.odd_of_ne_two hne2⟩⟩
    rintro rfl; exact absurd hodd (by decide)
  rw [hflt, Finset.card_erase_of_mem h2P, Nat.cast_sub hP_pos, Nat.cast_one, sub_div,
    div_self hP_ne]

end Nat

namespace Int

/-- **Artin's conjecture on primitive roots for an individual integer $m$** (density form): $m$ is
a primitive root modulo infinitely many primes $p$, and the set of such primes has positive relative
asymptotic density inside the set of all primes. -/
def ArtinPrimitiveRootDensityConjectureFor (m : ℤ) : Prop :=
  ({p : ℕ | p.Prime ∧ IsPrimitiveRootMod m p}).Infinite ∧
    Nat.HasPosPrimeDensity {p : ℕ | IsPrimitiveRootMod m p}

/-- Definitional equality for `Int.ArtinPrimitiveRootDensityConjectureFor`. -/
lemma artinPrimitiveRootDensityConjectureFor_def (m : ℤ) :
    ArtinPrimitiveRootDensityConjectureFor m =
      (({p : ℕ | p.Prime ∧ IsPrimitiveRootMod m p}).Infinite ∧
        Nat.HasPosPrimeDensity {p : ℕ | IsPrimitiveRootMod m p}) := rfl

theorem artinPrimitiveRootDensityConjectureFor_iff {m : ℤ} :
    ArtinPrimitiveRootDensityConjectureFor m ↔
      ({p : ℕ | p.Prime ∧ IsPrimitiveRootMod m p}).Infinite ∧
        Nat.HasPosPrimeDensity {p : ℕ | IsPrimitiveRootMod m p} := Iff.rfl

/-- Projection to infinitude of primes for which $m$ is a primitive root. -/
theorem ArtinPrimitiveRootDensityConjectureFor.infinite {m : ℤ}
    (h : ArtinPrimitiveRootDensityConjectureFor m) :
    ({p : ℕ | p.Prime ∧ IsPrimitiveRootMod m p}).Infinite := h.1

/-- Projection to positive relative prime density. -/
theorem ArtinPrimitiveRootDensityConjectureFor.hasPosPrimeDensity {m : ℤ}
    (h : ArtinPrimitiveRootDensityConjectureFor m) :
    Nat.HasPosPrimeDensity {p : ℕ | IsPrimitiveRootMod m p} := h.2

/-- Because positive relative prime density already implies infinitude under standard Lean axioms,
`Int.ArtinPrimitiveRootDensityConjectureFor m` is equivalent to
`Nat.HasPosPrimeDensity {p : ℕ | Int.IsPrimitiveRootMod m p}` alone. -/
theorem artinPrimitiveRootDensityConjectureFor_iff_hasPosPrimeDensity {m : ℤ} :
    ArtinPrimitiveRootDensityConjectureFor m ↔
      Nat.HasPosPrimeDensity {p : ℕ | IsPrimitiveRootMod m p} :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.infinite, h⟩⟩

/-- **Artin's Conjecture on Primitive Roots** (Emil Artin, 1927; relative-prime-density form):
every integer $m \in \mathbb{Z}$ that is neither a square nor $-1$ is a primitive root modulo
infinitely many primes $p$ and on a set of primes of positive relative asymptotic density. -/
def ArtinPrimitiveRootDensityConjecture : Prop :=
  ∀ m : ℤ, ¬ IsSquare m → m ≠ -1 → ArtinPrimitiveRootDensityConjectureFor m

/-- Definitional equality for `Int.ArtinPrimitiveRootDensityConjecture`. -/
lemma artinPrimitiveRootDensityConjecture_def :
    ArtinPrimitiveRootDensityConjecture =
      (∀ m : ℤ, ¬ IsSquare m → m ≠ -1 → ArtinPrimitiveRootDensityConjectureFor m) := rfl

theorem artinPrimitiveRootDensityConjecture_iff :
    ArtinPrimitiveRootDensityConjecture ↔
      ∀ m : ℤ, ¬ IsSquare m → m ≠ -1 → ArtinPrimitiveRootDensityConjectureFor m := Iff.rfl

private lemma not_isSquare_nat_prime_pow_odd {p : ℕ} (hp : p.Prime) :
    ∀ j : ℕ, ¬ IsSquare (p ^ (2 * j + 1))
  | 0 => by
    rintro ⟨k, hk⟩; rw [mul_zero, zero_add, pow_one] at hk
    obtain ⟨c, rfl⟩ : p ∣ k := (hp.dvd_mul.mp (hk ▸ dvd_rfl)).elim id id
    exact hp.not_dvd_one ⟨c * c, Nat.eq_of_mul_eq_mul_left hp.pos (by linear_combination hk)⟩
  | j + 1 => by
    rintro ⟨k, hk⟩
    have hsplit : p ^ (2 * (j + 1) + 1) = p ^ 2 * p ^ (2 * j + 1) := by
      rw [← pow_add]; congr 1; ring
    obtain ⟨c, rfl⟩ : p ∣ k :=
      (hp.dvd_mul.mp ⟨p * p ^ (2 * j + 1), by linear_combination -hk + hsplit⟩).elim id id
    have hc : p ^ (2 * j + 1) = c * c :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by linear_combination hk - hsplit)
    exact not_isSquare_nat_prime_pow_odd hp j ⟨c, hc⟩

/-- Every odd-exponent prime power $p^{2j + 1}$ ($p$ prime) is not a square in $\mathbb{Z}$. -/
theorem not_isSquare_natCast_prime_pow_odd {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ¬ IsSquare ((p ^ (2 * j + 1) : ℕ) : ℤ) := by
  rintro ⟨z, hz⟩
  refine not_isSquare_nat_prime_pow_odd hp j ⟨z.natAbs, ?_⟩
  have habs := congrArg Int.natAbs hz
  rwa [Int.natAbs_natCast, Int.natAbs_mul] at habs

/-- Every prime $q$ is not a square in $\mathbb{Z}$. -/
theorem not_isSquare_natCast_prime {q : ℕ} (hq : q.Prime) : ¬ IsSquare (q : ℤ) := by
  simpa using not_isSquare_natCast_prime_pow_odd hq 0

/-- standard Lean axioms conditional specialization of Artin's conjecture to any odd-exponent prime
  power
$q = p^{2j + 1}$ ($p$ prime). -/
theorem ArtinPrimitiveRootDensityConjecture.for_prime_pow_odd
    (h : ArtinPrimitiveRootDensityConjecture) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ArtinPrimitiveRootDensityConjectureFor ((p ^ (2 * j + 1) : ℕ) : ℤ) :=
  h _ (not_isSquare_natCast_prime_pow_odd hp j) (by omega)

/-- standard Lean axioms conditional specialization of Artin's conjecture to any prime $q$. -/
theorem ArtinPrimitiveRootDensityConjecture.for_prime (h : ArtinPrimitiveRootDensityConjecture)
    {q : ℕ} (hq : q.Prime) : ArtinPrimitiveRootDensityConjectureFor (q : ℤ) :=
  h _ (not_isSquare_natCast_prime hq) (by omega)

/-- Assuming `Int.ArtinPrimitiveRootDensityConjecture`, every odd-exponent prime power
$p^{2j + 1}$ is a primitive root modulo infinitely many primes $k$. -/
theorem ArtinPrimitiveRootDensityConjecture.infinite_prime_isPrimitiveRootMod_of_prime_pow_odd
    (h : ArtinPrimitiveRootDensityConjecture) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ({k : ℕ | k.Prime ∧ Nat.IsPrimitiveRootMod (p ^ (2 * j + 1)) k}).Infinite :=
  (h.for_prime_pow_odd hp j).infinite

/-- Assuming `Int.ArtinPrimitiveRootDensityConjecture`, every prime $q$ is a primitive root modulo
infinitely many primes $k$. -/
theorem ArtinPrimitiveRootDensityConjecture.infinite_prime_isPrimitiveRootMod_of_prime
    (h : ArtinPrimitiveRootDensityConjecture) {q : ℕ} (hq : q.Prime) :
    ({k : ℕ | k.Prime ∧ Nat.IsPrimitiveRootMod q k}).Infinite :=
  (h.for_prime hq).infinite

/-! ### Unconditional Obstructions and Concrete Witnesses -/

/-- **Square obstruction**: if $m \in \mathbb{Z}$ is a square, then $m$ cannot be a primitive root
modulo any odd prime, so
$\{p \in \mathbb{N} : p \text{ prime} \wedge \mathrm{IsPrimitiveRootMod}(m, p)\} \subseteq \{2\}$.
-/
theorem setOf_prime_isPrimitiveRootMod_subset_two_of_isSquare {m : ℤ} (hm : IsSquare m) :
    {p : ℕ | p.Prime ∧ IsPrimitiveRootMod m p} ⊆ {2} := by
  rintro p ⟨hp, u, hu, hord⟩
  rw [Set.mem_singleton_iff]; by_contra hp2
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, rfl⟩ := hm
  have ha0 : (a : ZMod p) ≠ 0 := fun h0 ↦ u.ne_zero (by rw [hu, Int.cast_mul, h0, zero_mul])
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have heven : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hpow : u ^ ((p - 1) / 2) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hu, Int.cast_mul, ← sq, ← pow_mul, heven,
      ZMod.pow_card_sub_one_eq_one ha0, Units.val_one]
  have hdvd : orderOf u ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one hpow
  rw [hord] at hdvd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hle := Nat.le_of_dvd (by omega) hdvd; omega

/-- For any square $m \in \mathbb{Z}$, `{p | p.Prime ∧ Int.IsPrimitiveRootMod m p}` is finite. -/
theorem finite_setOf_prime_isPrimitiveRootMod_of_isSquare {m : ℤ} (hm : IsSquare m) :
    {p : ℕ | p.Prime ∧ IsPrimitiveRootMod m p}.Finite :=
  (Set.finite_singleton 2).subset (setOf_prime_isPrimitiveRootMod_subset_two_of_isSquare hm)

/-- For any square $m \in \mathbb{Z}$, `{p | Int.IsPrimitiveRootMod m p}` lacks positive prime
density. -/
theorem not_hasPosPrimeDensity_isPrimitiveRootMod_of_isSquare {m : ℤ} (hm : IsSquare m) :
    ¬ Nat.HasPosPrimeDensity {p : ℕ | IsPrimitiveRootMod m p} :=
  Nat.not_hasPosPrimeDensity_of_finite (finite_setOf_prime_isPrimitiveRootMod_of_isSquare hm)

/-- **Necessity of `¬ IsSquare m` in Artin's conjecture**: for every square $m \in \mathbb{Z}$,
`Int.ArtinPrimitiveRootDensityConjectureFor m` is false. -/
theorem not_artinPrimitiveRootDensityConjectureFor_of_isSquare {m : ℤ} (hm : IsSquare m) :
    ¬ ArtinPrimitiveRootDensityConjectureFor m :=
  fun h ↦ h.infinite (finite_setOf_prime_isPrimitiveRootMod_of_isSquare hm)

/-- Sharpness of `{2}` for odd squares: `{p | p.Prime ∧ Int.IsPrimitiveRootMod 1 p} = {2}`. -/
theorem setOf_prime_isPrimitiveRootMod_one_eq :
    {p : ℕ | p.Prime ∧ IsPrimitiveRootMod 1 p} = {2} := by
  refine Set.Subset.antisymm (setOf_prime_isPrimitiveRootMod_subset_two_of_isSquare ⟨1, by ring⟩) ?_
  rintro p rfl; exact ⟨Nat.prime_two, by decide⟩

/-- At $m = 0$, `{p | p.Prime ∧ Int.IsPrimitiveRootMod 0 p} = ∅`. -/
theorem setOf_prime_isPrimitiveRootMod_zero_eq :
    {p : ℕ | p.Prime ∧ IsPrimitiveRootMod 0 p} = ∅ := by
  ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun _ h0 ↦ h0.not_dvd (dvd_zero (p : ℤ))

/-- **Exact obstruction at $m = -1$**: $-1$ is a primitive root modulo a prime $p$ iff
$p \in \{2, 3\}$. -/
theorem setOf_prime_isPrimitiveRootMod_neg_one_eq :
    {p : ℕ | p.Prime ∧ IsPrimitiveRootMod (-1) p} = {2, 3} := by
  ext p; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hp, u, hu, hord⟩ ↦ ?_, ?_⟩
  · have hu2 : u ^ 2 = 1 := Units.ext <| by
      rw [Units.val_pow_eq_pow_val, hu, Int.cast_neg, Int.cast_one, neg_one_sq, Units.val_one]
    have hdvd : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one hu2
    rw [hord] at hdvd
    have hle : p - 1 ≤ 2 := Nat.le_of_dvd two_pos hdvd
    have hp2 := hp.two_le; omega
  · rintro (rfl | rfl)
    · exact ⟨Nat.prime_two, by decide⟩
    · exact ⟨Nat.prime_three, by decide⟩

/-- The set of primes modulo which $-1$ is a primitive root is finite. -/
theorem finite_setOf_prime_isPrimitiveRootMod_neg_one :
    {p : ℕ | p.Prime ∧ IsPrimitiveRootMod (-1) p}.Finite := by
  rw [setOf_prime_isPrimitiveRootMod_neg_one_eq]; exact (Set.finite_singleton 3).insert 2

/-- `{p | Int.IsPrimitiveRootMod (-1) p}` does not have positive relative prime density. -/
theorem not_hasPosPrimeDensity_isPrimitiveRootMod_neg_one :
    ¬ Nat.HasPosPrimeDensity {p : ℕ | IsPrimitiveRootMod (-1) p} :=
  Nat.not_hasPosPrimeDensity_of_finite finite_setOf_prime_isPrimitiveRootMod_neg_one

/-- **Necessity of `m ≠ -1` in Artin's conjecture**:
`Int.ArtinPrimitiveRootDensityConjectureFor (-1)` is false. -/
theorem not_artinPrimitiveRootDensityConjectureFor_neg_one :
    ¬ ArtinPrimitiveRootDensityConjectureFor (-1) :=
  fun h ↦ h.infinite finite_setOf_prime_isPrimitiveRootMod_neg_one

end Int

namespace Nat

/-- Concrete positive witness: $2$ is a primitive root modulo $11$. -/
theorem isPrimitiveRootMod_two_eleven : IsPrimitiveRootMod 2 11 := by decide

/-- Concrete positive witness: $2$ is a primitive root modulo $13$. -/
theorem isPrimitiveRootMod_two_thirteen : IsPrimitiveRootMod 2 13 := by decide

/-- Concrete negative witness: $2$ is not a primitive root modulo $7$ ($\mathrm{ord}_7(2) = 3$). -/
theorem not_isPrimitiveRootMod_two_seven : ¬ IsPrimitiveRootMod 2 7 := by decide

end Nat

namespace Polynomial

/-- Concrete irreducibility witness: $\sum_{i = 0}^{10} X^i \in \mathbb{F}_2[X]$ is irreducible. -/
theorem irreducible_sum_range_X_pow_eleven_zmod_two :
    Irreducible (∑ i ∈ Finset.range 11, (X : (ZMod 2)[X]) ^ i) :=
  irreducible_sum_range_X_pow_of_isPrimitiveRootMod (by decide)
    (by rw [ZMod.card]; exact Nat.isPrimitiveRootMod_two_eleven)

/-- Concrete irreducibility witness: $\sum_{i = 0}^{12} X^i \in \mathbb{F}_2[X]$ is irreducible. -/
theorem irreducible_sum_range_X_pow_thirteen_zmod_two :
    Irreducible (∑ i ∈ Finset.range 13, (X : (ZMod 2)[X]) ^ i) :=
  irreducible_sum_range_X_pow_of_isPrimitiveRootMod (by decide)
    (by rw [ZMod.card]; exact Nat.isPrimitiveRootMod_two_thirteen)

/-- Concrete reducibility witness: $\sum_{i = 0}^6 X^i \in \mathbb{F}_2[X]$ is not irreducible. -/
theorem not_irreducible_sum_range_X_pow_seven_zmod_two :
    ¬ Irreducible (∑ i ∈ Finset.range 7, (X : (ZMod 2)[X]) ^ i) := by
  rw [irreducible_sum_range_X_pow_iff_isPrimitiveRootMod (ZMod 2) (by decide) (by decide),
    ZMod.card]
  exact Nat.not_isPrimitiveRootMod_two_seven

end Polynomial
