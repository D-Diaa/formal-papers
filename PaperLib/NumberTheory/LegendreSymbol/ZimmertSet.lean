module

public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Zimmert Sets for Bianchi Groups

For a negative discriminant $D = -d < 0$ ($d = |D| \in \mathbb{N}$) of an imaginary quadratic field
$\mathbb{Q}(\sqrt{D})$, Zimmert (1973) introduced the finite set $Z_d \subset \mathbb{N}$ of
positive integers $n \neq 2$ satisfying $4 n^2 + 3 \le d$, $\left(\frac{-d}{p}\right) = -1$ for
every odd prime $p \mid n$, and $n$ odd whenever $d \not\equiv 3 \pmod{8}$ (equivalently
$D = -d \not\equiv 5 \pmod{8}$, so that $2$ is not inert in $\mathbb{Q}(\sqrt{D})$). For a
squarefree integer $m > 0$, the field $\mathbb{Q}(\sqrt{-m})$ has $d = m$ when $m \equiv 3 \pmod{4}$
and $d = 4m$ when $m \equiv 1, 2 \pmod{4}$, and the cardinality of $Z_d$ yields a lower bound for
the first Betti number (and rank of the free quotient) of the Bianchi group
$\mathrm{PSL}_2(\mathcal{O}_{\mathbb{Q}(\sqrt{D})})$.

This module defines `Nat.zimmertSet` for arbitrary $d \in \mathbb{N}$ and establishes its structural
properties—finiteness, divisor closure (away from $2$), product closure under the quadratic bound,
and exact membership criteria for $1$, odd primes, $3$, and $4$—together with the complete
classification of $Z_d$ for all $d < 67$ (in particular $Z_d = \emptyset$ for $d < 7$ and
$Z_d = \{1\}$ for $7 \le d < 39$) and concrete witnesses at genuine negative fundamental
discriminants distinguishing all combinations of the congruence conditions at $p = 3$ and $p = 2$.

## Main declarations

- `Nat.zimmertSet`: the Zimmert set $Z_d$ attached to $d = |D| \in \mathbb{N}$.
- `Nat.zimmertSet_def`, `Nat.mem_zimmertSet_iff`: definitional and membership API.
- `Nat.zimmertSet_finite`: finiteness of $Z_d$ via $n \le \lfloor \sqrt{(d - 3)/4} \rfloor$.
- `Nat.mem_zimmertSet_of_dvd`, `Nat.mul_mem_zimmertSet`: divisor closure (excluding $2$) and
  multiplicative closure within the bound $4 (ab)^2 + 3 \le d$.
- `Nat.one_mem_zimmertSet_iff`, `Nat.prime_mem_zimmertSet_iff`, `Nat.three_mem_zimmertSet_iff`,
  `Nat.four_mem_zimmertSet_iff`: exact membership criteria for $1$, odd primes, $3$, and $4$.
- `Nat.zimmertSet_eq_empty_of_lt_seven`, `Nat.zimmertSet_eq_singleton_one`,
  `Nat.zimmertSet_eq_ite_of_lt_thirtyNine`, `Nat.zimmertSet_eq_pair_one_three`,
  `Nat.zimmertSet_eq_singleton_one_of_lt_sixtySeven`: exact classification of $Z_d$ for all
  $d < 67$.
- `Nat.zimmertSet_forty`, `Nat.zimmertSet_fortyThree`, `Nat.zimmertSet_fortySeven`,
  `Nat.zimmertSet_sixtySeven`, `Nat.zimmertSet_seventyOne`, `Nat.zimmertSet_seventyNine`,
  `Nat.zimmertSet_eightyThree`: concrete nontrivial witnesses at genuine negative fundamental
  discriminants separating the arithmetic congruence conditions at $p = 3$ and $p = 2$.
-/

public section

namespace Nat

/-- The Zimmert set $Z_d$ attached to $d = |D| \in \mathbb{N}$ (for a negative discriminant
$D = -d < 0$): the set of positive integers $n \neq 2$ with $4 n^2 + 3 \le d$ such that
$\left(\frac{-d}{p}\right) = -1$ for every odd prime $p \mid n$, and $n$ is odd whenever
$d \not\equiv 3 \pmod{8}$ (equivalently $-d \not\equiv 5 \pmod{8}$). -/
def zimmertSet (d : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ 4 * n ^ 2 + 3 ≤ d ∧ n ≠ 2 ∧
    (∀ (p : ℕ) [Fact p.Prime], Odd p → p ∣ n → legendreSym p (-(d : ℤ)) = -1) ∧
    (¬ d ≡ 3 [MOD 8] → Odd n)}

/-- Definitional expansion of `Nat.zimmertSet`. -/
theorem zimmertSet_def (d : ℕ) :
    zimmertSet d = {n : ℕ | 1 ≤ n ∧ 4 * n ^ 2 + 3 ≤ d ∧ n ≠ 2 ∧
      (∀ (p : ℕ) [Fact p.Prime], Odd p → p ∣ n → legendreSym p (-(d : ℤ)) = -1) ∧
      (¬ d ≡ 3 [MOD 8] → Odd n)} := by
  unfold zimmertSet
  rfl

/-- Membership characterization for `Nat.zimmertSet`. -/
theorem mem_zimmertSet_iff {d n : ℕ} :
    n ∈ zimmertSet d ↔ 1 ≤ n ∧ 4 * n ^ 2 + 3 ≤ d ∧ n ≠ 2 ∧
      (∀ (p : ℕ) [Fact p.Prime], Odd p → p ∣ n → legendreSym p (-(d : ℤ)) = -1) ∧
      (¬ d ≡ 3 [MOD 8] → Odd n) :=
  Iff.rfl

/-- Every element of a Zimmert set is positive. -/
theorem pos_of_mem_zimmertSet {d n : ℕ} (hn : n ∈ zimmertSet d) : 0 < n :=
  hn.1

/-- Every element $n \in Z_d$ satisfies the quadratic bound $4 n^2 + 3 \le d$. -/
theorem quad_le_of_mem_zimmertSet {d n : ℕ} (hn : n ∈ zimmertSet d) : 4 * n ^ 2 + 3 ≤ d :=
  hn.2.1

/-- Every element of a Zimmert set is distinct from $2$. -/
theorem ne_two_of_mem_zimmertSet {d n : ℕ} (hn : n ∈ zimmertSet d) : n ≠ 2 :=
  hn.2.2.1

/-- The integer $2$ never belongs to a Zimmert set. -/
theorem two_notMem_zimmertSet (d : ℕ) : 2 ∉ zimmertSet d :=
  fun h ↦ h.2.2.1 rfl

/-- Every odd prime divisor $p$ of $n \in Z_d$ satisfies $\left(\frac{-d}{p}\right) = -1$. -/
theorem legendreSym_eq_neg_one_of_mem_zimmertSet {d n p : ℕ} [Fact p.Prime]
    (hn : n ∈ zimmertSet d) (hp : Odd p) (hpn : p ∣ n) :
    legendreSym p (-(d : ℤ)) = -1 :=
  hn.2.2.2.1 p hp hpn

/-- If $d \not\equiv 3 \pmod{8}$ (equivalently $-d \not\equiv 5 \pmod{8}$), every element of $Z_d$
is odd. -/
theorem odd_of_mem_zimmertSet {d n : ℕ} (hn : n ∈ zimmertSet d) (hd : ¬ d ≡ 3 [MOD 8]) :
    Odd n :=
  hn.2.2.2.2 hd

/-- Every Zimmert set $Z_d$ is contained in the closed interval
$[1, \lfloor \sqrt{(d - 3)/4} \rfloor]$. -/
theorem zimmertSet_subset_Icc (d : ℕ) :
    zimmertSet d ⊆ Set.Icc 1 (Nat.sqrt ((d - 3) / 4)) := by
  intro n hn
  refine ⟨hn.1, ?_⟩
  rw [Nat.le_sqrt]
  have hq : 4 * n ^ 2 + 3 ≤ d := hn.2.1
  have hdiv : n * n ≤ (d - 3) / 4 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
    have : n * n * 4 = 4 * n ^ 2 := by ring
    omega
  exact hdiv

/-- Every Zimmert set is finite. -/
theorem zimmertSet_finite (d : ℕ) : (zimmertSet d).Finite :=
  (Set.finite_Icc 1 (Nat.sqrt ((d - 3) / 4))).subset (zimmertSet_subset_Icc d)

/-- Any divisor $m \neq 2$ of an element $n \in Z_d$ again belongs to $Z_d$. -/
theorem mem_zimmertSet_of_dvd {d m n : ℕ} (hn : n ∈ zimmertSet d) (hmn : m ∣ n) (hm2 : m ≠ 2) :
    m ∈ zimmertSet d := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmn hn.1
  have hm_le : m ≤ n := Nat.le_of_dvd hn.1 hmn
  refine ⟨hm_pos, ?_, hm2, ?_, ?_⟩
  · have hsq : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hm_le 2
    have hq := hn.2.1
    omega
  · intro p _ hp hpm
    exact hn.2.2.2.1 p hp (hpm.trans hmn)
  · intro hd
    exact Odd.of_dvd_nat (hn.2.2.2.2 hd) hmn

/-- The Zimmert set is closed under multiplication whenever the product satisfies the quadratic
bound $4 (a b)^2 + 3 \le d$. -/
theorem mul_mem_zimmertSet {d a b : ℕ} (ha : a ∈ zimmertSet d) (hb : b ∈ zimmertSet d)
    (hbound : 4 * (a * b) ^ 2 + 3 ≤ d) : a * b ∈ zimmertSet d := by
  refine ⟨Nat.mul_pos ha.1 hb.1, hbound, ?_, ?_, ?_⟩
  · intro hab
    have ha_le : a ≤ 2 := by
      have := Nat.le_mul_of_pos_right a hb.1
      omega
    have hb_le : b ≤ 2 := by
      have := Nat.le_mul_of_pos_left b ha.1
      omega
    have ha1 : 1 ≤ a := ha.1
    have hb1 : 1 ≤ b := hb.1
    have ha2 : a ≠ 2 := ha.2.2.1
    have hb2 : b ≠ 2 := hb.2.2.1
    have ha_eq : a = 1 := by omega
    have hb_eq : b = 1 := by omega
    rw [ha_eq, hb_eq] at hab
    omega
  · intro p hp hp_odd hpab
    rcases hp.out.dvd_mul.mp hpab with hpa | hpb
    · exact ha.2.2.2.1 p hp_odd hpa
    · exact hb.2.2.2.1 p hp_odd hpb
  · intro hd
    exact (ha.2.2.2.2 hd).mul (hb.2.2.2.2 hd)

/-- $1 \in Z_d$ if and only if $7 \le d$. -/
theorem one_mem_zimmertSet_iff {d : ℕ} : 1 ∈ zimmertSet d ↔ 7 ≤ d := by
  constructor
  · intro h
    have := h.2.1
    omega
  · intro hd
    refine ⟨le_rfl, by omega, by decide, ?_, fun _ ↦ odd_one⟩
    intro p hp _ hp1
    exact (hp.out.not_dvd_one hp1).elim

/-- An odd prime $p$ belongs to $Z_d$ if and only if $4 p^2 + 3 \le d$ and
$\left(\frac{-d}{p}\right) = -1$. -/
theorem prime_mem_zimmertSet_iff {d p : ℕ} [Fact p.Prime] (hp : Odd p) :
    p ∈ zimmertSet d ↔ 4 * p ^ 2 + 3 ≤ d ∧ legendreSym p (-(d : ℤ)) = -1 := by
  constructor
  · intro h
    exact ⟨h.2.1, h.2.2.2.1 p hp dvd_rfl⟩
  · rintro ⟨hbound, hleg⟩
    refine ⟨(Fact.out : p.Prime).pos, hbound, ?_, ?_, fun _ ↦ hp⟩
    · intro h2
      subst h2
      exact Nat.not_odd_iff_even.mpr even_two hp
    · intro q hq _ hqp
      have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hq.out Fact.out).mp hqp
      subst hqe
      exact hleg

private lemma legendreSym_three_neg_eq_neg_one_iff (d : ℕ) :
    legendreSym 3 (-(d : ℤ)) = -1 ↔ d ≡ 1 [MOD 3] := by
  have hmod : (-(d : ℤ)) % (3 : ℕ) = (-(d % 3 : ℕ) : ℤ) % (3 : ℕ) := by omega
  have hleg : legendreSym 3 (-(d : ℤ)) = legendreSym 3 (-(d % 3 : ℕ) : ℤ) :=
    legendreSym.mod 3 _ |>.trans <| by rw [hmod, ← legendreSym.mod]
  rw [hleg, Nat.ModEq]
  have hlt : d % 3 < 3 := Nat.mod_lt d (by decide)
  interval_cases h : d % 3 <;> norm_num

/-- $3 \in Z_d$ if and only if $39 \le d$ and $d \equiv 1 \pmod{3}$. -/
theorem three_mem_zimmertSet_iff {d : ℕ} :
    3 ∈ zimmertSet d ↔ 39 ≤ d ∧ d ≡ 1 [MOD 3] := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [prime_mem_zimmertSet_iff (by decide : Odd 3), legendreSym_three_neg_eq_neg_one_iff]
  norm_num

/-- $4 \in Z_d$ if and only if $67 \le d$ and $d \equiv 3 \pmod{8}$ (equivalently
$-d \equiv 5 \pmod{8}$, so that $2$ is inert in $\mathbb{Q}(\sqrt{-d})$). -/
theorem four_mem_zimmertSet_iff {d : ℕ} :
    4 ∈ zimmertSet d ↔ 67 ≤ d ∧ d ≡ 3 [MOD 8] := by
  constructor
  · intro h
    refine ⟨by have := h.2.1; omega, ?_⟩
    by_contra hmod
    have hodd : Odd 4 := h.2.2.2.2 hmod
    exact (Nat.not_odd_iff_even.mpr (by decide : Even 4)) hodd
  · rintro ⟨hd, hmod⟩
    refine ⟨by decide, by omega, by decide, ?_, fun h ↦ (h hmod).elim⟩
    intro p hp hp_odd hp4
    have h2 : p ∣ 2 ^ 2 := by simpa using hp4
    have hp2 : p ∣ 2 := hp.out.dvd_of_dvd_pow h2
    have hpe : p = 2 := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hp2
    subst hpe
    exact (Nat.not_odd_iff_even.mpr even_two hp_odd).elim

/-- The Zimmert set $Z_d$ is empty whenever $d < 7$. -/
theorem zimmertSet_eq_empty_of_lt_seven {d : ℕ} (hd : d < 7) : zimmertSet d = ∅ := by
  ext n
  simp only [mem_zimmertSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hn1, hn2, -⟩
  have hsq : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn1
  omega

/-- For $7 \le d < 39$, the Zimmert set is the singleton $\{1\}$. -/
theorem zimmertSet_eq_singleton_one {d : ℕ} (h7 : 7 ≤ d) (h39 : d < 39) :
    zimmertSet d = {1} := by
  ext n
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hn
    have h1 : 1 ≤ n := hn.1
    have hq : 4 * n ^ 2 + 3 ≤ d := hn.2.1
    have hne2 : n ≠ 2 := hn.2.2.1
    have hlt3 : n < 3 := by
      by_contra hge
      push Not at hge
      have hsq : 9 ≤ n ^ 2 := by nlinarith
      omega
    omega
  · rintro rfl
    exact one_mem_zimmertSet_iff.mpr h7

/-- Complete determination of $Z_d$ for $d < 39$: $Z_d = \emptyset$ if $d < 7$, and
$Z_d = \{1\}$ if $7 \le d < 39$. -/
theorem zimmertSet_eq_ite_of_lt_thirtyNine {d : ℕ} (hd : d < 39) :
    zimmertSet d = if d < 7 then ∅ else {1} := by
  split_ifs with h
  · exact zimmertSet_eq_empty_of_lt_seven h
  · exact zimmertSet_eq_singleton_one (Nat.le_of_not_lt h) hd

/-- For $39 \le d < 67$ with $d \equiv 1 \pmod{3}$, the Zimmert set is $\{1, 3\}$. -/
theorem zimmertSet_eq_pair_one_three {d : ℕ} (h39 : 39 ≤ d) (h67 : d < 67)
    (hmod : d ≡ 1 [MOD 3]) : zimmertSet d = {1, 3} := by
  ext n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hn
    have h1 : 1 ≤ n := hn.1
    have hq : 4 * n ^ 2 + 3 ≤ d := hn.2.1
    have hne2 : n ≠ 2 := hn.2.2.1
    have hlt4 : n < 4 := by
      by_contra hge
      push Not at hge
      have hsq : 16 ≤ n ^ 2 := by nlinarith
      omega
    omega
  · rintro (rfl | rfl)
    · exact one_mem_zimmertSet_iff.mpr (by omega)
    · exact three_mem_zimmertSet_iff.mpr ⟨h39, hmod⟩

/-- For $7 \le d < 67$ with $d \not\equiv 1 \pmod{3}$, the Zimmert set is $\{1\}$. -/
theorem zimmertSet_eq_singleton_one_of_lt_sixtySeven {d : ℕ} (h7 : 7 ≤ d) (h67 : d < 67)
    (hmod : ¬ d ≡ 1 [MOD 3]) : zimmertSet d = {1} := by
  ext n
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hn
    have h1 : 1 ≤ n := hn.1
    have hq : 4 * n ^ 2 + 3 ≤ d := hn.2.1
    have hne2 : n ≠ 2 := hn.2.2.1
    have hne3 : n ≠ 3 := fun h3 ↦ hmod (three_mem_zimmertSet_iff.mp (h3 ▸ hn)).2
    have hlt4 : n < 4 := by
      by_contra hge
      push Not at hge
      have hsq : 16 ≤ n ^ 2 := by nlinarith
      omega
    omega
  · rintro rfl
    exact one_mem_zimmertSet_iff.mpr h7

/-- Concrete fundamental-discriminant witness ($D = -40 = -4 \cdot 10$): $Z_{40} = \{1, 3\}$. -/
theorem zimmertSet_forty : zimmertSet 40 = {1, 3} :=
  zimmertSet_eq_pair_one_three (by decide) (by decide) (by decide)

/-- Concrete fundamental-discriminant witness ($D = -43$): $Z_{43} = \{1, 3\}$. -/
theorem zimmertSet_fortyThree : zimmertSet 43 = {1, 3} :=
  zimmertSet_eq_pair_one_three (by decide) (by decide) (by decide)

/-- Concrete fundamental-discriminant witness ($D = -47$): $Z_{47} = \{1\}$ (illustrating that
$Z_d$ is not monotone in $d$). -/
theorem zimmertSet_fortySeven : zimmertSet 47 = {1} :=
  zimmertSet_eq_singleton_one_of_lt_sixtySeven (by decide) (by decide) (by decide)

/-- Concrete fundamental-discriminant witness ($D = -67 \equiv 5 \pmod{8}$, $67 \equiv 1 \pmod{3}$)
where both $3$ and $4$ belong to $Z_d$: $Z_{67} = \{1, 3, 4\}$. -/
theorem zimmertSet_sixtySeven : zimmertSet 67 = {1, 3, 4} := by
  ext n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hn
    have h1 : 1 ≤ n := hn.1
    have hq : 4 * n ^ 2 + 3 ≤ 67 := hn.2.1
    have hne2 : n ≠ 2 := hn.2.2.1
    have hlt5 : n < 5 := by
      by_contra hge
      push Not at hge
      have hsq : 25 ≤ n ^ 2 := by nlinarith
      omega
    omega
  · rintro (rfl | rfl | rfl)
    · exact one_mem_zimmertSet_iff.mpr (by decide)
    · exact three_mem_zimmertSet_iff.mpr ⟨by decide, by decide⟩
    · exact four_mem_zimmertSet_iff.mpr ⟨by decide, by decide⟩

/-- Concrete fundamental-discriminant witness ($D = -71 \equiv 1 \pmod{8}$, $71 \equiv 2 \pmod{3}$)
where neither $3$ nor $4$ belongs to $Z_d$: $Z_{71} = \{1\}$. -/
theorem zimmertSet_seventyOne : zimmertSet 71 = {1} := by
  ext n
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hn
    have h1 : 1 ≤ n := hn.1
    have hq : 4 * n ^ 2 + 3 ≤ 71 := hn.2.1
    have hne2 : n ≠ 2 := hn.2.2.1
    have hne3 : n ≠ 3 := fun h3 ↦
      (by decide : ¬ 71 ≡ 1 [MOD 3]) (three_mem_zimmertSet_iff.mp (h3 ▸ hn)).2
    have hne4 : n ≠ 4 := fun h4 ↦
      (by decide : ¬ 71 ≡ 3 [MOD 8]) (four_mem_zimmertSet_iff.mp (h4 ▸ hn)).2
    have hlt5 : n < 5 := by
      by_contra hge
      push Not at hge
      have hsq : 25 ≤ n ^ 2 := by nlinarith
      omega
    omega
  · rintro rfl
    exact one_mem_zimmertSet_iff.mpr (by decide)

/-- Concrete fundamental-discriminant witness ($D = -79 \equiv 1 \pmod{8}$, $79 \equiv 1 \pmod{3}$)
where $3 \in Z_d$ and $4 \notin Z_d$: $Z_{79} = \{1, 3\}$. -/
theorem zimmertSet_seventyNine : zimmertSet 79 = {1, 3} := by
  ext n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hn
    have h1 : 1 ≤ n := hn.1
    have hq : 4 * n ^ 2 + 3 ≤ 79 := hn.2.1
    have hne2 : n ≠ 2 := hn.2.2.1
    have hne4 : n ≠ 4 := fun h4 ↦
      (by decide : ¬ 79 ≡ 3 [MOD 8]) (four_mem_zimmertSet_iff.mp (h4 ▸ hn)).2
    have hlt5 : n < 5 := by
      by_contra hge
      push Not at hge
      have hsq : 25 ≤ n ^ 2 := by nlinarith
      omega
    omega
  · rintro (rfl | rfl)
    · exact one_mem_zimmertSet_iff.mpr (by decide)
    · exact three_mem_zimmertSet_iff.mpr ⟨by decide, by decide⟩

/-- Concrete fundamental-discriminant witness ($D = -83 \equiv 5 \pmod{8}$, $83 \equiv 2 \pmod{3}$)
where $4 \in Z_d$ and $3 \notin Z_d$: $Z_{83} = \{1, 4\}$. -/
theorem zimmertSet_eightyThree : zimmertSet 83 = {1, 4} := by
  ext n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hn
    have h1 : 1 ≤ n := hn.1
    have hq : 4 * n ^ 2 + 3 ≤ 83 := hn.2.1
    have hne2 : n ≠ 2 := hn.2.2.1
    have hne3 : n ≠ 3 := fun h3 ↦
      (by decide : ¬ 83 ≡ 1 [MOD 3]) (three_mem_zimmertSet_iff.mp (h3 ▸ hn)).2
    have hlt5 : n < 5 := by
      by_contra hge
      push Not at hge
      have hsq : 25 ≤ n ^ 2 := by nlinarith
      omega
    omega
  · rintro (rfl | rfl)
    · exact one_mem_zimmertSet_iff.mpr (by decide)
    · exact four_mem_zimmertSet_iff.mpr ⟨by decide, by decide⟩

end Nat
