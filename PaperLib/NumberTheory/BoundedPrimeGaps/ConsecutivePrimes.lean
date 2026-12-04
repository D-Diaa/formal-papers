module

public import PaperLib.Combinatorics.IPSet.DeltaSet
public import PaperLib.NumberTheory.BoundedPrimeGaps.Basic
public import PaperLib.NumberTheory.Prime.GoldbachTwin

/-!
# Consecutive Primes, de Polignac Numbers, Kronecker Numbers, and Classical Conjectures

This module develops consecutive prime pairs and consecutive prime tuples in `ℕ`, defines the sets
of de Polignac numbers, Kronecker numbers, and Maillet numbers in `ℕ+`, establishes parity
obstructions and unconditional equivalences, and states the classical open conjectures as canonical
Lean `Prop` predicates:

1. **Consecutive primes and finite consecutive-prime clusters (`Nat`, `Finset`)**:
   `Nat.ConsecutivePrimes p q`, `Finset.IsConsecutivePrimes P`, interval-filter equivalence
   `Finset.isConsecutivePrimes_iff_filter_Icc`, two-element consecutive-prime extraction
   `Finset.IsConsecutivePrimes.exists_consecutivePrimes_of_two_le`, and parity of gaps between odd
   consecutive primes.
2. **de Polignac, Kronecker, and Maillet sets (`Nat`)**:
   `Nat.dePolignacSet` ($\mathbf{POL}$, positive differences occurring infinitely often between
   consecutive primes), `Nat.kroneckerSet` ($\mathcal{K}$, positive differences occurring infinitely
   often between primes), and `Nat.mailletSet` (positive differences of two primes), together with
   `Nat.dePolignacSet_subset_kroneckerSet`, `Nat.kroneckerSet_subset_mailletSet`, parity theorems
   `Nat.even_of_mem_dePolignacSet` and `Nat.even_of_mem_kroneckerSet`, separating witnesses
   `(1 : ℕ+) ∈ Nat.mailletSet \ Nat.kroneckerSet` and `(7 : ℕ+) ∉ Nat.mailletSet`, and the
   de Polignac extraction lemma `Nat.mem_dePolignacSet_of_consecutivePrimes_image`.
3. **Canonical open conjectures (`Nat`)**:
   `Nat.MailletConjecture` (Maillet 1905), `Nat.KroneckerConjecture` (Kronecker 1901),
   `Nat.DePolignacConjecture` (de Polignac 1849), and `Nat.DePolignacDeltaStarQuestion`
   (Goswami 2024), together with their formal implications to `PaperLib.Nat.TwinPrimeConjecture`
   (`PaperLib.NumberTheory.Prime.GoldbachTwin`) proved under standard Lean axioms.

## Main declarations

- `Nat.ConsecutivePrimes`, `Nat.consecutivePrimes_def`, `Nat.consecutivePrimes_iff`,
  `Nat.ConsecutivePrimes.even_sub_of_ne_two`, `Nat.ConsecutivePrimes.sub_eq_one_iff`.
- `Finset.IsConsecutivePrimes`, `Finset.isConsecutivePrimes_def`,
  `Finset.isConsecutivePrimes_iff`, `Finset.isConsecutivePrimes_pair_iff`,
  `Finset.isConsecutivePrimes_iff_filter_Icc`,
  `Finset.IsConsecutivePrimes.exists_consecutivePrimes_of_two_le`,
  `Finset.IsConsecutivePrimes.consecutivePrimes_of_card_eq_two`.
- `Nat.dePolignacSet`, `Nat.kroneckerSet`, `Nat.mailletSet`,
  `Nat.dePolignacSet_subset_kroneckerSet`, `Nat.kroneckerSet_subset_mailletSet`,
  `Nat.even_of_mem_dePolignacSet`, `Nat.even_of_mem_kroneckerSet`,
  `Nat.one_mem_mailletSet_notMem_kroneckerSet`, `Nat.seven_notMem_mailletSet`,
  `Nat.mem_dePolignacSet_of_consecutivePrimes_image`.
- `Nat.MailletConjecture`, `Nat.KroneckerConjecture`,
  `Nat.DePolignacConjecture`, `Nat.dePolignacConjecture_iff_forall`,
  `Nat.DePolignacDeltaStarQuestion`,
  `Nat.twinPrimeConjecture_iff_two_mem_dePolignacSet`,
  `Nat.dePolignacConjecture_imp_twinPrimeConjecture`,
  `Nat.dePolignacConjecture_imp_kroneckerConjecture`,
  `Nat.kroneckerConjecture_imp_mailletConjecture`,
  `Nat.dePolignacDeltaStarQuestion_imp_isIPStar`.
-/

public section

open scoped Finset Pointwise

/-! ### 1. Consecutive Primes and Consecutive-Prime Finite Sets -/

namespace Nat

/-- Two natural numbers `p` and `q` are *consecutive primes* if `p` and `q` are prime, `p < q`,
and no integer strictly between `p` and `q` is prime. -/
def ConsecutivePrimes (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime

/-- Definitional equality for `Nat.ConsecutivePrimes`. -/
theorem consecutivePrimes_def (p q : ℕ) :
    ConsecutivePrimes p q =
      (p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime) := by rfl

/-- Unfolding equivalence for `Nat.ConsecutivePrimes`. -/
@[simp, grind =] theorem consecutivePrimes_iff {p q : ℕ} :
    ConsecutivePrimes p q ↔
      p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime := Iff.rfl

/-- The smaller prime of a consecutive-prime pair. -/
theorem ConsecutivePrimes.left_prime {p q : ℕ} (h : ConsecutivePrimes p q) : p.Prime := h.1

/-- The larger prime of a consecutive-prime pair. -/
theorem ConsecutivePrimes.right_prime {p q : ℕ} (h : ConsecutivePrimes p q) : q.Prime := h.2.1

/-- Strict inequality `p < q` for a consecutive-prime pair. -/
theorem ConsecutivePrimes.lt {p q : ℕ} (h : ConsecutivePrimes p q) : p < q := h.2.2.1

/-- `2` and `3` are consecutive primes. -/
theorem consecutivePrimes_two_three : ConsecutivePrimes 2 3 :=
  ⟨Nat.prime_two, Nat.prime_three, by decide, fun r h1 h2 _ ↦ by omega⟩

/-- `3` and `5` are consecutive primes. -/
theorem consecutivePrimes_three_five : ConsecutivePrimes 3 5 := by
  refine ⟨Nat.prime_three, by decide, by decide, fun r h1 h2 hr ↦ ?_⟩
  have hr4 : r = 4 := by omega
  subst hr4
  exact absurd hr (by decide)

/-- `5` and `7` are consecutive primes. -/
theorem consecutivePrimes_five_seven : ConsecutivePrimes 5 7 := by
  refine ⟨by decide, by decide, by decide, fun r h1 h2 hr ↦ ?_⟩
  have hr6 : r = 6 := by omega
  subst hr6
  exact absurd hr (by decide)

/-- `3` and `7` are not consecutive primes because `5` lies strictly between them. -/
theorem not_consecutivePrimes_three_seven : ¬ ConsecutivePrimes 3 7 :=
  fun h ↦ h.2.2.2 5 (by decide) (by decide) (by decide)

/-- If `p` and `q` are consecutive primes with `p ≠ 2`, then `q - p` is even. -/
theorem ConsecutivePrimes.even_sub_of_ne_two {p q : ℕ} (hpq : ConsecutivePrimes p q)
    (hp2 : p ≠ 2) : Even (q - p) := by
  have hp_ge : 2 ≤ p := hpq.left_prime.two_le
  have hlt := hpq.lt
  have hne2 : q ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := Or.resolve_left hpq.left_prime.eq_two_or_odd hp2
  have hq_odd : q % 2 = 1 := Or.resolve_left hpq.right_prime.eq_two_or_odd hne2
  exact Nat.even_iff.mpr (by omega)

/-- For consecutive primes `p` and `q`, `q - p = 1` if and only if `p = 2` and `q = 3`. -/
theorem ConsecutivePrimes.sub_eq_one_iff {p q : ℕ} (hpq : ConsecutivePrimes p q) :
    q - p = 1 ↔ p = 2 ∧ q = 3 := by
  constructor
  · intro hsub
    have hp_ge : 2 ≤ p := hpq.left_prime.two_le
    have hlt := hpq.lt
    by_cases hp2 : p = 2
    · exact ⟨hp2, by omega⟩
    · have hev := hpq.even_sub_of_ne_two hp2
      rw [hsub] at hev
      exact False.elim ((by decide : ¬ Even 1) hev)
  · rintro ⟨rfl, rfl⟩
    rfl

end Nat

namespace Finset

/-- A finite set `P : Finset ℕ` *consists of consecutive primes* if every element of `P` is prime
and every prime strictly between two elements of `P` belongs to `P`. -/
def IsConsecutivePrimes (P : Finset ℕ) : Prop :=
  (∀ p ∈ P, p.Prime) ∧ ∀ p ∈ P, ∀ q ∈ P, ∀ r : ℕ, p < r → r < q → r.Prime → r ∈ P

/-- Definitional equality for `Finset.IsConsecutivePrimes`. -/
theorem isConsecutivePrimes_def (P : Finset ℕ) :
    P.IsConsecutivePrimes =
      ((∀ p ∈ P, p.Prime) ∧ ∀ p ∈ P, ∀ q ∈ P, ∀ r : ℕ, p < r → r < q → r.Prime → r ∈ P) := by
  rfl

/-- Unfolding equivalence for `Finset.IsConsecutivePrimes`. -/
@[grind =] theorem isConsecutivePrimes_iff {P : Finset ℕ} :
    P.IsConsecutivePrimes ↔
      (∀ p ∈ P, p.Prime) ∧ ∀ p ∈ P, ∀ q ∈ P, ∀ r : ℕ, p < r → r < q → r.Prime → r ∈ P :=
  Iff.rfl

/-- The empty set vacuously consists of consecutive primes. -/
@[simp] theorem isConsecutivePrimes_empty : (∅ : Finset ℕ).IsConsecutivePrimes :=
  ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h), fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

/-- A singleton `{p}` consists of consecutive primes if and only if `p` is prime. -/
@[simp] theorem isConsecutivePrimes_singleton {p : ℕ} :
    ({p} : Finset ℕ).IsConsecutivePrimes ↔ p.Prime := by
  simp only [isConsecutivePrimes_iff, Finset.mem_singleton, forall_eq]
  exact ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, fun r h1 h2 _ ↦ False.elim (lt_asymm h1 h2)⟩⟩

/-- For `p < q`, `{p, q}` consists of consecutive primes if and only if `Nat.ConsecutivePrimes p q`.
-/
theorem isConsecutivePrimes_pair_iff {p q : ℕ} (hpq : p < q) :
    ({p, q} : Finset ℕ).IsConsecutivePrimes ↔ Nat.ConsecutivePrimes p q := by
  rw [isConsecutivePrimes_iff, Nat.consecutivePrimes_iff]
  constructor
  · rintro ⟨hprime, hbetw⟩
    refine ⟨hprime p (Finset.mem_insert_self p {q}),
      hprime q (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)), hpq, fun r hpr hrq hr ↦ ?_⟩
    have hr_mem : r ∈ ({p, q} : Finset ℕ) :=
      hbetw p (Finset.mem_insert_self p {q})
        q (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)) r hpr hrq hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
    omega
  · rintro ⟨hp, hq, _, hno⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro x hx y hy r hxr hry hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (lt_asymm hxr hry)
      · exact False.elim (hno r hxr hry hr)
      · omega
      · exact False.elim (lt_asymm hxr hry)

/-- A nonempty finite set `P : Finset ℕ` consists of consecutive primes if and only if `P` equals
the set of all primes in `[P.min' hne, P.max' hne]`. -/
theorem isConsecutivePrimes_iff_filter_Icc {P : Finset ℕ} (hne : P.Nonempty) :
    P.IsConsecutivePrimes ↔ (Finset.Icc (P.min' hne) (P.max' hne)).filter Nat.Prime = P := by
  rw [isConsecutivePrimes_iff]
  constructor
  · rintro ⟨hprime, hbetw⟩
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hmin, hmax⟩, hr⟩
      rcases eq_or_lt_of_le hmin with rfl | hmin_lt
      · exact Finset.min'_mem P hne
      · rcases eq_or_lt_of_le hmax with rfl | hmax_lt
        · exact Finset.max'_mem P hne
        · exact hbetw (P.min' hne) (Finset.min'_mem P hne)
            (P.max' hne) (Finset.max'_mem P hne) r hmin_lt hmax_lt hr
    · intro hrP
      exact ⟨⟨P.min'_le r hrP, P.le_max' r hrP⟩, hprime r hrP⟩
  · intro hfilt
    refine ⟨fun p hp ↦ ?_, fun p hp q hq r hpr hrq hr ↦ ?_⟩
    · rw [← hfilt, Finset.mem_filter] at hp
      exact hp.2
    · rw [← hfilt, Finset.mem_filter]
      exact ⟨Finset.mem_Icc.mpr ⟨le_trans (P.min'_le p hp) hpr.le,
        le_trans hrq.le (P.le_max' q hq)⟩, hr⟩

/-- Any consecutive-prime set `P : Finset ℕ` with at least `2` elements contains a pair of
consecutive primes. -/
theorem IsConsecutivePrimes.exists_consecutivePrimes_of_two_le {P : Finset ℕ}
    (hP : P.IsConsecutivePrimes) (hcard : 2 ≤ P.card) :
    ∃ p ∈ P, ∃ q ∈ P, Nat.ConsecutivePrimes p q := by
  let f : Fin P.card ↪o ℕ := P.orderEmbOfFin rfl
  let i₀ : Fin P.card := ⟨0, Nat.lt_of_lt_of_le (by decide) hcard⟩
  let i₁ : Fin P.card := ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩
  let p := f i₀
  let q := f i₁
  have hpP : p ∈ P := Finset.orderEmbOfFin_mem P rfl i₀
  have hqP : q ∈ P := Finset.orderEmbOfFin_mem P rfl i₁
  refine ⟨p, hpP, q, hqP, hP.1 p hpP, hP.1 q hqP, f.strictMono Nat.zero_lt_one,
    fun r hpr hrq hr ↦ ?_⟩
  have hrP : r ∈ P := hP.2 p hpP q hqP r hpr hrq hr
  have hr_rng : r ∈ Set.range f := by
    rw [Finset.range_orderEmbOfFin]
    exact hrP
  obtain ⟨i, rfl⟩ := hr_rng
  have h0i : i₀ < i := f.strictMono.lt_iff_lt.mp hpr
  have hi1 : i < i₁ := f.strictMono.lt_iff_lt.mp hrq
  have hlt0 : 0 < i.1 := h0i
  have hlt1 : i.1 < 1 := hi1
  omega

/-- Any consecutive-prime set `P : Finset ℕ` of cardinality `2` has the form `{p, q}` with `p < q`
and `Nat.ConsecutivePrimes p q`. -/
theorem IsConsecutivePrimes.consecutivePrimes_of_card_eq_two {P : Finset ℕ}
    (hP : P.IsConsecutivePrimes) (hcard : P.card = 2) :
    ∃ p q : ℕ, p < q ∧ P = {p, q} ∧ Nat.ConsecutivePrimes p q := by
  obtain ⟨a, b, hab_ne, rfl⟩ := Finset.card_eq_two.mp hcard
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact ⟨a, b, hab, rfl, (isConsecutivePrimes_pair_iff hab).mp hP⟩
  · exact False.elim (hab_ne rfl)
  · have hswap : ({a, b} : Finset ℕ) = {b, a} := Finset.pair_comm a b
    rw [hswap] at hP ⊢
    exact ⟨b, a, hba, rfl, (isConsecutivePrimes_pair_iff hba).mp hP⟩

end Finset

/-! ### 2. de Polignac, Kronecker, and Maillet Sets -/

namespace Nat

/-- The set `Nat.dePolignacSet : Set ℕ+` ($\mathbf{POL}$) of *de Polignac numbers*: positive
integers `d : ℕ+` that occur infinitely often as the difference `q - p` of two consecutive primes
`p < q`. -/
def dePolignacSet : Set ℕ+ :=
  {d : ℕ+ | ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ Nat.ConsecutivePrimes p q ∧ q - p = (d : ℕ)}

/-- Definitional equality for `Nat.dePolignacSet`. -/
theorem dePolignacSet_def :
    dePolignacSet =
      {d : ℕ+ | ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ Nat.ConsecutivePrimes p q ∧ q - p = (d : ℕ)} := by
  rfl

/-- Membership characterization for `Nat.dePolignacSet`. -/
@[simp, grind =] theorem mem_dePolignacSet_iff {d : ℕ+} :
    d ∈ dePolignacSet ↔
      ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ Nat.ConsecutivePrimes p q ∧ q - p = (d : ℕ) := Iff.rfl

/-- The set `Nat.kroneckerSet : Set ℕ+` ($\mathcal{K}$) of *Kronecker numbers*: positive integers
`d : ℕ+` that occur infinitely often as the difference `q - p` of two primes `p < q`. -/
def kroneckerSet : Set ℕ+ :=
  {d : ℕ+ | ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p.Prime ∧ q.Prime ∧ q - p = (d : ℕ)}

/-- Definitional equality for `Nat.kroneckerSet`. -/
theorem kroneckerSet_def :
    kroneckerSet =
      {d : ℕ+ | ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p.Prime ∧ q.Prime ∧ q - p = (d : ℕ)} := by rfl

/-- Membership characterization for `Nat.kroneckerSet`. -/
@[simp, grind =] theorem mem_kroneckerSet_iff {d : ℕ+} :
    d ∈ kroneckerSet ↔
      ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p.Prime ∧ q.Prime ∧ q - p = (d : ℕ) := Iff.rfl

/-- The set `Nat.mailletSet : Set ℕ+` of *Maillet numbers*: positive integers `d : ℕ+` that can
be written as the difference `q - p` of two primes `p, q`. -/
def mailletSet : Set ℕ+ :=
  {d : ℕ+ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q - p = (d : ℕ)}

/-- Definitional equality for `Nat.mailletSet`. -/
theorem mailletSet_def :
    mailletSet = {d : ℕ+ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q - p = (d : ℕ)} := by rfl

/-- Membership characterization for `Nat.mailletSet`. -/
@[simp, grind =] theorem mem_mailletSet_iff {d : ℕ+} :
    d ∈ mailletSet ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q - p = (d : ℕ) := Iff.rfl

/-- Every de Polignac number is a Kronecker number. -/
theorem dePolignacSet_subset_kroneckerSet : dePolignacSet ⊆ kroneckerSet := by
  intro d hd N
  obtain ⟨p, q, hNp, hpq, hsub⟩ := hd N
  exact ⟨p, q, hNp, hpq.left_prime, hpq.right_prime, hsub⟩

/-- Every Kronecker number is a Maillet number. -/
theorem kroneckerSet_subset_mailletSet : kroneckerSet ⊆ mailletSet := by
  intro d hd
  obtain ⟨p, q, -, hp, hq, hsub⟩ := hd 0
  exact ⟨p, q, hp, hq, hsub⟩

/-- A positive integer `d : ℕ+` belongs to `Nat.mailletSet` if and only if `(d : ℤ)` belongs to
`Int.primeSet - Int.primeSet`. -/
theorem mem_mailletSet_iff_mem_primeSet_sub_self {d : ℕ+} :
    d ∈ mailletSet ↔ ((d : ℕ) : ℤ) ∈ Int.primeSet - Int.primeSet := by
  rw [mem_mailletSet_iff, Int.mem_primeSet_sub_self_iff]
  refine ⟨fun ⟨p, q, hp, hq, hsub⟩ ↦ ⟨q, p, hq, hp, by have hd : 0 < (d : ℕ) := d.2; omega⟩,
    fun ⟨q, p, hq, hp, hsub⟩ ↦ ⟨p, q, hp, hq, by have hd : 0 < (d : ℕ) := d.2; omega⟩⟩

/-- Every de Polignac number is even. -/
theorem even_of_mem_dePolignacSet {d : ℕ+} (hd : d ∈ dePolignacSet) : Even (d : ℕ) := by
  obtain ⟨p, q, hp3, hpq, hsub⟩ := hd 3
  exact hsub ▸ hpq.even_sub_of_ne_two (by omega)

/-- Every Kronecker number is even. -/
theorem even_of_mem_kroneckerSet {d : ℕ+} (hd : d ∈ kroneckerSet) : Even (d : ℕ) := by
  obtain ⟨p, q, hp3, hp, hq, hsub⟩ := hd 3
  have hlt : p < q := by have hdpos : 0 < (d : ℕ) := d.2; omega
  have hp_odd : p % 2 = 1 := Or.resolve_left hp.eq_two_or_odd (by omega)
  have hq_odd : q % 2 = 1 := Or.resolve_left hq.eq_two_or_odd (by omega)
  exact Nat.even_iff.mpr (by omega)

/-- `1` is a Maillet number (`3 - 2 = 1`) but not a Kronecker number. -/
theorem one_mem_mailletSet_notMem_kroneckerSet :
    (1 : ℕ+) ∈ mailletSet ∧ (1 : ℕ+) ∉ kroneckerSet := by
  refine ⟨⟨2, 3, Nat.prime_two, Nat.prime_three, rfl⟩, fun h ↦ ?_⟩
  exact absurd (even_of_mem_kroneckerSet h) (by decide)

/-- `7` is not a Maillet number (`7 ∉ Int.primeSet - Int.primeSet`). -/
theorem seven_notMem_mailletSet : (7 : ℕ+) ∉ mailletSet := by
  rw [mem_mailletSet_iff_mem_primeSet_sub_self]
  exact Int.seven_notMem_primeSet_sub_self

private lemma mem_dePolignacSet_of_consecutivePrimes_pair {u v : ℕ} (hlt : u < v)
    (hinf : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (({u, v} : Finset ℕ).image (n + ·)).IsConsecutivePrimes) :
    ∃ d : ℕ+, d ∈ dePolignacSet ∧ v - u = (d : ℕ) := by
  let d : ℕ+ := ⟨v - u, Nat.sub_pos_of_lt hlt⟩
  refine ⟨d, fun N ↦ ?_, rfl⟩
  obtain ⟨n, hnN, hn_cons⟩ := hinf N
  have himg : ({u, v} : Finset ℕ).image (n + ·) = {n + u, n + v} := by
    simp only [Finset.image_insert, Finset.image_singleton]
  rw [himg, Finset.isConsecutivePrimes_pair_iff (by omega)] at hn_cons
  exact ⟨n + u, n + v, by omega, hn_cons, by simp only [d, PNat.mk_coe]; omega⟩

/-- If a `2`-element set `H' : Finset ℕ` has the property that `n + H'` consists of consecutive
primes for arbitrarily large `n : ℕ`, then the difference of its two elements belongs to
`Nat.dePolignacSet`. -/
theorem mem_dePolignacSet_of_consecutivePrimes_image {H' : Finset ℕ} (hH' : H'.card = 2)
    (hinf : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (H'.image (n + ·)).IsConsecutivePrimes) :
    ∃ d : ℕ+, d ∈ dePolignacSet ∧ ∃ a b : ℕ, a ∈ H' ∧ b ∈ H' ∧ a < b ∧ b - a = (d : ℕ) := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hH'
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · obtain ⟨d, hd, hsub⟩ := mem_dePolignacSet_of_consecutivePrimes_pair hlt hinf
    exact ⟨d, hd, u, v, Finset.mem_insert_self u {v},
      Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hlt, hsub⟩
  · exact False.elim (huv rfl)
  · have hinf' : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (({v, u} : Finset ℕ).image (n + ·)).IsConsecutivePrimes := by
      simpa only [Finset.pair_comm u v] using hinf
    obtain ⟨d, hd, hsub⟩ := mem_dePolignacSet_of_consecutivePrimes_pair hgt hinf'
    exact ⟨d, hd, v, u, Finset.mem_insert_of_mem (Finset.mem_singleton_self v),
      Finset.mem_insert_self u {v}, hgt, hsub⟩

end Nat

/-! ### 3. Canonical Open Conjectures on Prime Gaps and Differences -/

namespace Nat

/-- **Maillet's Conjecture** (Maillet 1905, *L'intermédiaire des math.* 12, p. 108): every even
positive integer can be written as the difference of two primes. -/
def MailletConjecture : Prop :=
  ∀ d : ℕ+, Even (d : ℕ) → d ∈ mailletSet

/-- Definitional equality for `Nat.MailletConjecture`. -/
theorem mailletConjecture_def :
    MailletConjecture = (∀ d : ℕ+, Even (d : ℕ) → d ∈ mailletSet) := by rfl

/-- Unfolding equivalence for `Nat.MailletConjecture`. -/
@[simp, grind =] theorem mailletConjecture_iff :
    MailletConjecture ↔ ∀ d : ℕ+, Even (d : ℕ) → d ∈ mailletSet := Iff.rfl

/-- **Kronecker's Conjecture** (Kronecker 1901, *Vorlesungen über Zahlentheorie*, I, p. 68): every
even positive integer can be written in infinitely many ways as the difference of two primes. -/
def KroneckerConjecture : Prop :=
  ∀ d : ℕ+, Even (d : ℕ) → d ∈ kroneckerSet

/-- Definitional equality for `Nat.KroneckerConjecture`. -/
theorem kroneckerConjecture_def :
    KroneckerConjecture = (∀ d : ℕ+, Even (d : ℕ) → d ∈ kroneckerSet) := by rfl

/-- Unfolding equivalence for `Nat.KroneckerConjecture`. -/
@[simp, grind =] theorem kroneckerConjecture_iff :
    KroneckerConjecture ↔ ∀ d : ℕ+, Even (d : ℕ) → d ∈ kroneckerSet := Iff.rfl

/-- **de Polignac's Conjecture** (de Polignac 1849, *C. R. Acad. Sci. Paris* 29, pp. 397--401):
every even positive integer can be written in infinitely many ways as the difference of two
consecutive primes (`Nat.dePolignacSet = {d : ℕ+ | Even (d : ℕ)}`). -/
def DePolignacConjecture : Prop :=
  dePolignacSet = {d : ℕ+ | Even (d : ℕ)}

/-- Definitional equality for `Nat.DePolignacConjecture`. -/
theorem dePolignacConjecture_def :
    DePolignacConjecture = (dePolignacSet = {d : ℕ+ | Even (d : ℕ)}) := by rfl

/-- Unfolding equivalence for `Nat.DePolignacConjecture`. -/
@[simp, grind =] theorem dePolignacConjecture_iff :
    DePolignacConjecture ↔ dePolignacSet = {d : ℕ+ | Even (d : ℕ)} := Iff.rfl

/-- Pointwise characterization of `Nat.DePolignacConjecture`: every even positive integer belongs
to `Nat.dePolignacSet`. -/
theorem dePolignacConjecture_iff_forall :
    DePolignacConjecture ↔ ∀ d : ℕ+, Even (d : ℕ) → d ∈ dePolignacSet := by
  rw [dePolignacConjecture_iff]
  refine ⟨fun h d hd ↦ h ▸ hd, fun h ↦ Set.Subset.antisymm (fun _ hd ↦ ?_) h⟩
  exact even_of_mem_dePolignacSet hd

/-- **de Polignac `Δ_r*` Question** (Goswami 2024): does there exist `r : ℕ` such that
`Nat.dePolignacSet` is a `Δ_r*`-set? -/
def DePolignacDeltaStarQuestion : Prop :=
  ∃ r : ℕ, dePolignacSet.IsDeltaStar r

/-- Definitional equality for `Nat.DePolignacDeltaStarQuestion`. -/
theorem dePolignacDeltaStarQuestion_def :
    DePolignacDeltaStarQuestion = (∃ r : ℕ, dePolignacSet.IsDeltaStar r) := by rfl

/-- Unfolding equivalence for `Nat.DePolignacDeltaStarQuestion`. -/
@[simp, grind =] theorem dePolignacDeltaStarQuestion_iff :
    DePolignacDeltaStarQuestion ↔ ∃ r : ℕ, dePolignacSet.IsDeltaStar r := Iff.rfl

/-- `PaperLib.Nat.TwinPrimeConjecture` holds if and only if `2 ∈ Nat.dePolignacSet`. -/
theorem twinPrimeConjecture_iff_two_mem_dePolignacSet :
    PaperLib.Nat.TwinPrimeConjecture ↔ (2 : ℕ+) ∈ dePolignacSet := by
  rw [PaperLib.Nat.twinPrimeConjecture_iff_forall, mem_dePolignacSet_iff]
  constructor
  · intro h N
    obtain ⟨p, hNp, hp, hp2⟩ := h N
    refine ⟨p, p + 2, hNp, ⟨hp, hp2, by omega, fun r hpr hrp2 hr ↦ ?_⟩, by simp⟩
    have hr_eq : r = p + 1 := by omega
    subst hr_eq
    rcases hp.eq_two_or_odd with rfl | hp_odd
    · exact absurd hp2 (by decide)
    · have hmod : (p + 1) % 2 = 0 := by omega
      have hdvd : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero hmod
      have heq : p + 1 = 2 := (hr.dvd_iff_eq (by decide)).mp hdvd
      have hp2' := hp.two_le
      omega
  · intro h N
    obtain ⟨p, q, hNp, hpq, hsub⟩ := h N
    have hlt := hpq.lt
    have hsub' : q - p = 2 := hsub
    have hq_eq : q = p + 2 := by omega
    exact ⟨p, hNp, hpq.left_prime, hq_eq ▸ hpq.right_prime⟩

/-- de Polignac's conjecture implies the twin prime conjecture. -/
theorem dePolignacConjecture_imp_twinPrimeConjecture (h : DePolignacConjecture) :
    PaperLib.Nat.TwinPrimeConjecture := by
  rw [twinPrimeConjecture_iff_two_mem_dePolignacSet, dePolignacConjecture_iff.mp h]
  exact ⟨1, rfl⟩

/-- de Polignac's conjecture implies Kronecker's conjecture. -/
theorem dePolignacConjecture_imp_kroneckerConjecture (h : DePolignacConjecture) :
    KroneckerConjecture := by
  intro d hd
  apply dePolignacSet_subset_kroneckerSet
  rw [dePolignacConjecture_iff.mp h]
  exact hd

/-- Kronecker's conjecture implies Maillet's conjecture. -/
theorem kroneckerConjecture_imp_mailletConjecture (h : KroneckerConjecture) :
    MailletConjecture :=
  fun d hd ↦ kroneckerSet_subset_mailletSet (h d hd)

/-- An affirmative answer to `Nat.DePolignacDeltaStarQuestion` implies `Nat.dePolignacSet.IsIPStar`.
-/
theorem dePolignacDeltaStarQuestion_imp_isIPStar (h : DePolignacDeltaStarQuestion) :
    dePolignacSet.IsIPStar :=
  let ⟨_, hr⟩ := h
  hr.isIPStar

end Nat
