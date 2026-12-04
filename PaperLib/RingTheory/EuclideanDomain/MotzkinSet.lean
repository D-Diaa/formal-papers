module

public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Int.Defs

import Mathlib.Algebra.Ring.Units

/-!
# Motzkin's Filtration of a Commutative Ring

This module formalizes Motzkin's inductive filtration `(motzkinSet R n)_{n : ℕ}` of a commutative
ring `R`, which stratifies elements according to the minimum number of division-with-remainder
steps required to reach zero and underpins Motzkin's characterization of Euclidean domains and the
minimal Euclidean function:

- Inductive definition of `EuclideanDomain.motzkinSet R : ℕ → Set R` with `A₀ = {0}` and
  `A_{n+1} = {b ∈ R | b = 0 ∨ ∀ a : R, ∃ q : R, ∃ r ∈ A_n, a = q * b + r}`, together with its
  unfolding and zero-membership API (`motzkinSet_def`, `motzkinSet_zero`, `motzkinSet_succ`,
  `mem_motzkinSet_zero_iff`, `mem_motzkinSet_succ_iff`, `zero_mem_motzkinSet`).
- Monotonicity of the filtration `A_m ⊆ A_n` for `m ≤ n` (`motzkinSet_mono`,
  `mem_motzkinSet_of_le`).
- Invariance under ring isomorphisms (`mem_motzkinSet_ringEquiv_iff`), unit multiples
  (`unit_mul_mem_motzkinSet_iff`, `mul_unit_mem_motzkinSet_iff`), and negation
  (`neg_mem_motzkinSet_iff`).
- Identification of the first stage `A₁ = {0} ∪ Rˣ` (`mem_motzkinSet_one_iff`,
  `mem_motzkinSet_one_iff_isUnit`) and unit membership in all positive stages
  (`IsUnit.mem_motzkinSet_succ`, `one_mem_motzkinSet_succ`).
- Nontrivial separation witnesses in `ℤ` (`one_mem_motzkinSet_int_one`,
  `two_not_mem_motzkinSet_int_one`, `two_mem_motzkinSet_int_two`,
  `exists_nontrivial_mem_motzkinSet`, `exists_nontrivial_not_mem_motzkinSet`).

## Main declarations

- `EuclideanDomain.motzkinSet`: Motzkin's inductive filtration `ℕ → Set R` on a commutative ring.
- `EuclideanDomain.motzkinSet_mono`, `EuclideanDomain.mem_motzkinSet_of_le`: monotonicity of the
  Motzkin filtration.
- `EuclideanDomain.mem_motzkinSet_ringEquiv_iff`, `EuclideanDomain.unit_mul_mem_motzkinSet_iff`,
  `EuclideanDomain.mul_unit_mem_motzkinSet_iff`, `EuclideanDomain.neg_mem_motzkinSet_iff`:
  isomorphism and associate invariance.
- `EuclideanDomain.mem_motzkinSet_one_iff`, `EuclideanDomain.mem_motzkinSet_one_iff_isUnit`,
  `IsUnit.mem_motzkinSet_succ`, `EuclideanDomain.one_mem_motzkinSet_succ`: characterization of
  `motzkinSet R 1` via units.
- `EuclideanDomain.one_mem_motzkinSet_int_one`, `EuclideanDomain.two_not_mem_motzkinSet_int_one`,
  `EuclideanDomain.two_mem_motzkinSet_int_two`, `EuclideanDomain.exists_nontrivial_mem_motzkinSet`,
  `EuclideanDomain.exists_nontrivial_not_mem_motzkinSet`: strict filtration witnesses over `ℤ`.
-/

@[expose] public section

namespace EuclideanDomain

section CommRing

/-- Motzkin's inductive filtration $(A_n)_{n \in \mathbb{N}}$ of subsets of a commutative ring $R$,
defined by $A_0 = \{0\}$ and
$A_{n+1} = \{b \in R \mid b = 0 \lor \forall a \in R,\, \exists q \in R,\,
  \exists r \in A_n,\, a = q b + r\}$. -/
def motzkinSet (R : Type*) [CommRing R] : ℕ → Set R
  | 0 => {0}
  | n + 1 => {b : R | b = 0 ∨ ∀ a : R, ∃ q : R, ∃ r ∈ motzkinSet R n, a = q * b + r}

/-- Structural unfolding equation for `EuclideanDomain.motzkinSet`. -/
lemma motzkinSet_def (R : Type*) [CommRing R] (n : ℕ) :
    motzkinSet R n = match n with
      | 0 => {0}
      | m + 1 => {b : R | b = 0 ∨ ∀ a : R, ∃ q : R, ∃ r ∈ motzkinSet R m, a = q * b + r} := by
  cases n <;> rfl

/-- The zeroth Motzkin set of a commutative ring $R$ is $\{0\}$. -/
@[simp, grind =]
theorem motzkinSet_zero (R : Type*) [CommRing R] : motzkinSet R 0 = {0} :=
  rfl

/-- Recursive description of the $(n + 1)$-st Motzkin set of a commutative ring $R$. -/
theorem motzkinSet_succ (R : Type*) [CommRing R] (n : ℕ) :
    motzkinSet R (n + 1) =
      {b : R | b = 0 ∨ ∀ a : R, ∃ q : R, ∃ r ∈ motzkinSet R n, a = q * b + r} :=
  rfl

/-- An element belongs to the zeroth Motzkin set if and only if it is zero. -/
@[grind =]
theorem mem_motzkinSet_zero_iff {R : Type*} [CommRing R] {b : R} :
    b ∈ motzkinSet R 0 ↔ b = 0 :=
  Iff.rfl

/-- An element $b \in R$ belongs to the $(n + 1)$-st Motzkin set if and only if either $b = 0$ or
every $a \in R$ admits a division $a = q b + r$ with remainder $r \in \mathrm{motzkinSet}\, R\, n$.
-/
@[simp, grind =]
theorem mem_motzkinSet_succ_iff {R : Type*} [CommRing R] {n : ℕ} {b : R} :
    b ∈ motzkinSet R (n + 1) ↔
      b = 0 ∨ ∀ a : R, ∃ q : R, ∃ r ∈ motzkinSet R n, a = q * b + r :=
  Iff.rfl

/-- Zero belongs to `motzkinSet R n` for every $n \in \mathbb{N}$. -/
@[simp high]
theorem zero_mem_motzkinSet {R : Type*} [CommRing R] (n : ℕ) : (0 : R) ∈ motzkinSet R n := by
  cases n with
  | zero => simp
  | succ m => exact Or.inl rfl

/-- Motzkin's filtration is monotone with respect to inclusion:
$\mathrm{motzkinSet}\, R\, m \subseteq \mathrm{motzkinSet}\, R\, n$ whenever $m \le n$. -/
theorem motzkinSet_mono (R : Type*) [CommRing R] : Monotone (motzkinSet R) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero =>
    intro b hb
    rw [mem_motzkinSet_zero_iff.mp hb]
    exact zero_mem_motzkinSet 1
  | succ m ih =>
    intro b hb
    rw [mem_motzkinSet_succ_iff] at hb ⊢
    rcases hb with rfl | hdiv
    · exact Or.inl rfl
    · refine Or.inr fun a ↦ ?_
      obtain ⟨q, r, hr, ha⟩ := hdiv a
      exact ⟨q, r, ih hr, ha⟩

/-- Membership in `motzkinSet R` is preserved on increasing the filtration index. -/
theorem mem_motzkinSet_of_le {R : Type*} [CommRing R] {m n : ℕ} {b : R}
    (hb : b ∈ motzkinSet R m) (hmn : m ≤ n) : b ∈ motzkinSet R n :=
  motzkinSet_mono R hmn hb

private lemma map_mem_motzkinSet_of_mem {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    ∀ {n : ℕ} {b : R}, b ∈ motzkinSet R n → e b ∈ motzkinSet S n
  | 0, b, hb => by
    rw [mem_motzkinSet_zero_iff] at hb ⊢
    rw [hb, map_zero]
  | n + 1, b, hb => by
    rw [mem_motzkinSet_succ_iff] at hb ⊢
    rcases hb with rfl | hdiv
    · rw [map_zero]
      exact Or.inl rfl
    · refine Or.inr fun a' ↦ ?_
      obtain ⟨q, r, hr, ha⟩ := hdiv (e.symm a')
      refine ⟨e q, e r, map_mem_motzkinSet_of_mem e hr, ?_⟩
      calc
        a' = e (e.symm a') := (e.apply_symm_apply a').symm
        _ = e (q * b + r) := by rw [ha]
        _ = e q * e b + e r := by rw [map_add, map_mul]

/-- Ring isomorphisms preserve and reflect membership in every stage of Motzkin's filtration. -/
theorem mem_motzkinSet_ringEquiv_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {n : ℕ} {b : R} : e b ∈ motzkinSet S n ↔ b ∈ motzkinSet R n :=
  ⟨fun h ↦ e.symm_apply_apply b ▸ map_mem_motzkinSet_of_mem e.symm h,
    map_mem_motzkinSet_of_mem e⟩

private lemma unit_mul_mem_motzkinSet_of_mem {R : Type*} [CommRing R] {n : ℕ} (u : Rˣ) {b : R}
    (hb : b ∈ motzkinSet R n) : (u : R) * b ∈ motzkinSet R n := by
  cases n with
  | zero =>
    rw [mem_motzkinSet_zero_iff] at hb ⊢
    rw [hb, mul_zero]
  | succ m =>
    rw [mem_motzkinSet_succ_iff] at hb ⊢
    rcases hb with rfl | hdiv
    · rw [mul_zero]
      exact Or.inl rfl
    · refine Or.inr fun a ↦ ?_
      obtain ⟨q, r, hr, ha⟩ := hdiv a
      refine ⟨q * ↑u⁻¹, r, hr, ?_⟩
      rw [mul_assoc q, ← mul_assoc (↑u⁻¹ : R), Units.inv_mul, one_mul, ha]

/-- Left multiplication by a unit preserves and reflects membership in `motzkinSet R n`. -/
theorem unit_mul_mem_motzkinSet_iff {R : Type*} [CommRing R] {n : ℕ} {u b : R} (hu : IsUnit u) :
    u * b ∈ motzkinSet R n ↔ b ∈ motzkinSet R n := by
  rcases hu with ⟨u₀, rfl⟩
  refine ⟨fun h ↦ ?_, unit_mul_mem_motzkinSet_of_mem u₀⟩
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using
    unit_mul_mem_motzkinSet_of_mem u₀⁻¹ h

/-- Right multiplication by a unit preserves and reflects membership in `motzkinSet R n`. -/
theorem mul_unit_mem_motzkinSet_iff {R : Type*} [CommRing R] {n : ℕ} {b u : R} (hu : IsUnit u) :
    b * u ∈ motzkinSet R n ↔ b ∈ motzkinSet R n := by
  rw [mul_comm, unit_mul_mem_motzkinSet_iff hu]

/-- Negation preserves and reflects membership in `motzkinSet R n`. -/
@[simp high]
theorem neg_mem_motzkinSet_iff {R : Type*} [CommRing R] {n : ℕ} {b : R} :
    -b ∈ motzkinSet R n ↔ b ∈ motzkinSet R n := by
  rw [← neg_one_mul, unit_mul_mem_motzkinSet_iff isUnit_one.neg]

/-- An element of a commutative ring $R$ lies in the first Motzkin set `motzkinSet R 1` if and only
if it is zero or a unit of $R$. -/
theorem mem_motzkinSet_one_iff {R : Type*} [CommRing R] {b : R} :
    b ∈ motzkinSet R 1 ↔ b = 0 ∨ IsUnit b := by
  rw [mem_motzkinSet_succ_iff]
  refine or_congr_right ⟨fun hdiv ↦ ?_, fun hb a ↦ ?_⟩
  · obtain ⟨q, r, hr, h1⟩ := hdiv 1
    rw [mem_motzkinSet_zero_iff] at hr
    rw [hr, add_zero, mul_comm] at h1
    exact isUnit_iff_exists_inv.mpr ⟨q, h1.symm⟩
  · rcases hb with ⟨u₀, rfl⟩
    refine ⟨a * ↑u₀⁻¹, 0, zero_mem_motzkinSet 0, ?_⟩
    rw [add_zero, mul_assoc, Units.inv_mul, mul_one]

/-- A nonzero element of a commutative ring $R$ lies in `motzkinSet R 1` if and only if it is a
unit of $R$. -/
theorem mem_motzkinSet_one_iff_isUnit {R : Type*} [CommRing R] {b : R} (hb : b ≠ 0) :
    b ∈ motzkinSet R 1 ↔ IsUnit b :=
  mem_motzkinSet_one_iff.trans (or_iff_right hb)

/-- Every unit of a commutative ring $R$ belongs to `motzkinSet R (n + 1)` for all
$n \in \mathbb{N}$. -/
theorem _root_.IsUnit.mem_motzkinSet_succ {R : Type*} [CommRing R] {b : R} (hb : IsUnit b)
    (n : ℕ) : b ∈ motzkinSet R (n + 1) :=
  mem_motzkinSet_of_le (mem_motzkinSet_one_iff.mpr (Or.inr hb)) (Nat.succ_pos n)

/-- The multiplicative identity $1 \in R$ belongs to `motzkinSet R (n + 1)` for all
$n \in \mathbb{N}$. -/
@[simp high]
theorem one_mem_motzkinSet_succ {R : Type*} [CommRing R] (n : ℕ) :
    (1 : R) ∈ motzkinSet R (n + 1) :=
  isUnit_one.mem_motzkinSet_succ n

end CommRing

section IntWitnesses

/-- Positive witness at level $1$: $(1 : \mathbb{Z}) \in \mathrm{motzkinSet}\, \mathbb{Z}\, 1$. -/
theorem one_mem_motzkinSet_int_one : (1 : ℤ) ∈ motzkinSet ℤ 1 :=
  one_mem_motzkinSet_succ 0

/-- Negative witness at level $1$: $(2 : \mathbb{Z}) \notin \mathrm{motzkinSet}\, \mathbb{Z}\, 1$
since $2$ is nonzero and not a unit in $\mathbb{Z}$. -/
theorem two_not_mem_motzkinSet_int_one : (2 : ℤ) ∉ motzkinSet ℤ 1 := by
  intro h
  have hu : IsUnit (2 : ℤ) := (mem_motzkinSet_one_iff_isUnit (by decide)).mp h
  obtain ⟨q, hq⟩ := isUnit_iff_exists_inv.mp hu
  omega

/-- Positive witness at level $2$: $(2 : \mathbb{Z}) \in \mathrm{motzkinSet}\, \mathbb{Z}\, 2$,
since every integer is congruent to $0$ or $1 \in \mathrm{motzkinSet}\, \mathbb{Z}\, 1$ modulo $2$.
-/
theorem two_mem_motzkinSet_int_two : (2 : ℤ) ∈ motzkinSet ℤ 2 := by
  rw [mem_motzkinSet_succ_iff]
  refine Or.inr fun a ↦ ⟨a / 2, a % 2, ?_, by omega⟩
  have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · rw [h0]
    exact zero_mem_motzkinSet 1
  · rw [h1]
    exact one_mem_motzkinSet_int_one

/-- Nontrivial positive witness for `motzkinSet`: on the nontrivial ring $\mathbb{Z}$, there exists
a nonzero non-unit element belonging to `motzkinSet ℤ n`. -/
theorem exists_nontrivial_mem_motzkinSet :
    ∃ (n : ℕ) (b : ℤ), Nontrivial ℤ ∧ b ≠ 0 ∧ ¬ IsUnit b ∧ b ∈ motzkinSet ℤ n :=
  ⟨2, 2, inferInstance, by decide,
    fun hu ↦ two_not_mem_motzkinSet_int_one (hu.mem_motzkinSet_succ 0),
    two_mem_motzkinSet_int_two⟩

/-- Nontrivial negative witness for `motzkinSet`: on the nontrivial ring $\mathbb{Z}$, there exists
a positive filtration stage $n > 0$ and an element $b \in \mathbb{Z}$ outside `motzkinSet ℤ n`. -/
theorem exists_nontrivial_not_mem_motzkinSet :
    ∃ (n : ℕ) (b : ℤ), Nontrivial ℤ ∧ 0 < n ∧ b ∉ motzkinSet ℤ n :=
  ⟨1, 2, inferInstance, Nat.one_pos, two_not_mem_motzkinSet_int_one⟩

end IntWitnesses

end EuclideanDomain
