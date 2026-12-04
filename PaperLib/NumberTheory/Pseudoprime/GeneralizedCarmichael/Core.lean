module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael

/-!
# Generalized Carmichael Sets and Predicates

Core definitions and definitional APIs for generalized Carmichael sets $C_k$, strict generalized
Carmichael sets $N_k$, $k$-Carmichael numbers, coprime generalized Carmichael sets $C'_k$, and
$k$-Knödel numbers.

## Main declarations

- `Nat.generalizedCarmichaelSet`: the set $C_k$ of natural numbers $n > \max(k, 0)$ such that
  $a^{(n - k + 1).\mathrm{toNat}} \equiv a \pmod n$ for all integers $a \in \mathbb{Z}$.
- `Nat.carmichaelModulus`: the progression modulus $\lambda(k) / \gcd(\lambda(k), k)$ for $k \in
  \mathbb{N}$.
- `Nat.strictGeneralizedCarmichaelSet`: the set $N_k$ obtained from $C_k$ for squarefree $k > 0$
  by removing prime multiples $k p$ with $p \equiv 1 \pmod{\lambda(k) / \gcd(\lambda(k), k)}$.
- `Nat.IsKCarmichael`: predicate for positive squarefree $m$ satisfying $\lambda(m) \mid k (m - 1)$.
- `Nat.coprimeGeneralizedCarmichaelSet`: the set $C'_k$ of natural numbers $n > \max(k, 0)$ such
  that $a^{(n - k + 1).\mathrm{toNat}} \equiv a \pmod n$ for all integers $a \in \mathbb{Z}$
  coprime to $n$.
- `Nat.IsKnodelNumber`: predicate for composite $k$-Knödel numbers $n \in C'_k$ ($k > 0$).
-/

public section

namespace Nat

open ArithmeticFunction

/-- For an integer $k \in \mathbb{Z}$, $C_k$ (`Nat.generalizedCarmichaelSet k`) is the set of
natural numbers $n$ satisfying $(n : \mathbb{Z}) > \max(k, 0)$ and
$a^{(n - k + 1).\mathrm{toNat}} \equiv a \pmod n$ for all integers $a \in \mathbb{Z}$. -/
@[expose] def generalizedCarmichaelSet (k : ℤ) : Set ℕ :=
  {n : ℕ | max k 0 < (n : ℤ) ∧ ∀ a : ℤ, a ^ (n - k + 1).toNat ≡ a [ZMOD (n : ℤ)]}

/-- Definitional unfolding of `Nat.generalizedCarmichaelSet`. -/
theorem generalizedCarmichaelSet_def (k : ℤ) :
    generalizedCarmichaelSet k =
      {n : ℕ | max k 0 < (n : ℤ) ∧ ∀ a : ℤ, a ^ (n - k + 1).toNat ≡ a [ZMOD (n : ℤ)]} :=
  rfl

theorem mem_generalizedCarmichaelSet_iff {k : ℤ} {n : ℕ} :
    n ∈ generalizedCarmichaelSet k ↔
      max k 0 < (n : ℤ) ∧ ∀ a : ℤ, a ^ (n - k + 1).toNat ≡ a [ZMOD (n : ℤ)] :=
  Iff.rfl

/-- Every element $n \in C_k$ is strictly positive ($0 < n$). -/
theorem pos_of_mem_generalizedCarmichaelSet {k : ℤ} {n : ℕ}
    (hn : n ∈ generalizedCarmichaelSet k) : 0 < n := by
  have hlt : (0 : ℤ) < (n : ℤ) := lt_of_le_of_lt (le_max_right k 0) hn.1
  exact Int.ofNat_lt.mp hlt

/-- Every element $n \in C_k$ satisfies $k < (n : \mathbb{Z})$. -/
theorem lt_natCast_of_mem_generalizedCarmichaelSet {k : ℤ} {n : ℕ}
    (hn : n ∈ generalizedCarmichaelSet k) : k < (n : ℤ) :=
  lt_of_le_of_lt (le_max_left k 0) hn.1

/-- For $n \in C_k$, the exponent $((n : \mathbb{Z}) - k).\mathrm{toNat}$ is strictly positive. -/
theorem toNat_sub_pos_of_mem_generalizedCarmichaelSet {k : ℤ} {n : ℕ}
    (hn : n ∈ generalizedCarmichaelSet k) : 0 < ((n : ℤ) - k).toNat := by
  have hlt := lt_natCast_of_mem_generalizedCarmichaelSet hn
  omega

/-- The progression modulus $\lambda(k) / \gcd(\lambda(k), k)$ associated with a positive integer
$k$ in the characterization of prime multiples in $C_k$. -/
@[expose] def carmichaelModulus (k : ℕ) : ℕ :=
  carmichael k / Nat.gcd (carmichael k) k

/-- Definitional unfolding of `Nat.carmichaelModulus`. -/
theorem carmichaelModulus_def (k : ℕ) :
    carmichaelModulus k = carmichael k / Nat.gcd (carmichael k) k :=
  rfl

/-- For $k > 0$, `Nat.carmichaelModulus k` is strictly positive. -/
theorem carmichaelModulus_pos {k : ℕ} (hk : 0 < k) : 0 < carmichaelModulus k := by
  rw [carmichaelModulus_def]
  have hlam : 0 < carmichael k :=
    Nat.pos_of_dvd_of_pos (carmichael_dvd_totient k) (Nat.totient_pos.mpr hk)
  exact Nat.div_pos (Nat.le_of_dvd hlam (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left k hlam)

@[simp]
theorem carmichaelModulus_one : carmichaelModulus 1 = 1 := by
  simp [carmichaelModulus_def]

/-- Set of generalized Carmichael numbers $N_k$ (`Nat.strictGeneralizedCarmichaelSet k`):
when $k > 0$ and $k.\mathrm{toNat}$ is squarefree, $N_k$ removes from $C_k$ the prime multiples
$k p$ ($p$ prime) satisfying $p \equiv 1 \pmod{\lambda(k) / \gcd(\lambda(k), k)}$; for all other
integers $k$, $N_k = C_k$. -/
@[expose] def strictGeneralizedCarmichaelSet (k : ℤ) : Set ℕ :=
  if 0 < k ∧ Squarefree k.toNat then
    generalizedCarmichaelSet k \
      {n : ℕ | ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD carmichaelModulus k.toNat] ∧ n = k.toNat * p}
  else
    generalizedCarmichaelSet k

/-- Definitional unfolding of `Nat.strictGeneralizedCarmichaelSet`. -/
theorem strictGeneralizedCarmichaelSet_def (k : ℤ) :
    strictGeneralizedCarmichaelSet k =
      if 0 < k ∧ Squarefree k.toNat then
        generalizedCarmichaelSet k \
          {n : ℕ | ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD carmichaelModulus k.toNat] ∧ n = k.toNat * p}
      else
        generalizedCarmichaelSet k :=
  rfl

theorem mem_strictGeneralizedCarmichaelSet_iff {k : ℤ} {n : ℕ} :
    n ∈ strictGeneralizedCarmichaelSet k ↔
      n ∈ generalizedCarmichaelSet k ∧
        (0 < k → Squarefree k.toNat →
          ∀ p : ℕ, p.Prime → p ≡ 1 [MOD carmichaelModulus k.toNat] → n ≠ k.toNat * p) := by
  rw [strictGeneralizedCarmichaelSet_def]
  split_ifs with h
  · simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_exists, not_and]
    exact ⟨fun ⟨hn, hnot⟩ ↦ ⟨hn, fun _ _ p hp hmod heq ↦ hnot p hp hmod heq⟩,
      fun ⟨hn, hnot⟩ ↦ ⟨hn, fun p hp hmod heq ↦ hnot h.1 h.2 p hp hmod heq⟩⟩
  · refine ⟨fun hn ↦ ⟨hn, fun hk hsq ↦ (h ⟨hk, hsq⟩).elim⟩, fun ⟨hn, _⟩ ↦ hn⟩

/-- When $k \le 0$, $N_k = C_k$. -/
@[simp]
theorem strictGeneralizedCarmichaelSet_of_nonpos {k : ℤ} (hk : k ≤ 0) :
    strictGeneralizedCarmichaelSet k = generalizedCarmichaelSet k := by
  rw [strictGeneralizedCarmichaelSet_def, ite_eq_right_iff]
  rintro ⟨hpos, -⟩
  omega

/-- When $k.\mathrm{toNat}$ is not squarefree, $N_k = C_k$. -/
theorem strictGeneralizedCarmichaelSet_of_not_squarefree {k : ℤ} (hsq : ¬ Squarefree k.toNat) :
    strictGeneralizedCarmichaelSet k = generalizedCarmichaelSet k := by
  rw [strictGeneralizedCarmichaelSet_def, ite_eq_right_iff]
  rintro ⟨-, h⟩
  exact (hsq h).elim

/-- For every integer $k$, $N_k \subseteq C_k$. -/
theorem strictGeneralizedCarmichaelSet_subset (k : ℤ) :
    strictGeneralizedCarmichaelSet k ⊆ generalizedCarmichaelSet k := by
  intro n hn
  exact (mem_strictGeneralizedCarmichaelSet_iff.mp hn).1

/-- A natural number $m$ is a *$k$-Carmichael number* (`Nat.IsKCarmichael k m`) if $m$ is positive,
squarefree, and $\lambda(m) \mid k (m - 1)$. Note that $m = 1$ and primes are intentionally included
(and for $k = 0$ the divisibility holds trivially for all positive squarefree $m$). -/
@[expose] def IsKCarmichael (k m : ℕ) : Prop :=
  0 < m ∧ Squarefree m ∧ carmichael m ∣ k * (m - 1)

/-- Definitional unfolding of `Nat.IsKCarmichael`. -/
theorem isKCarmichael_def (k m : ℕ) :
    IsKCarmichael k m ↔ 0 < m ∧ Squarefree m ∧ carmichael m ∣ k * (m - 1) :=
  Iff.rfl

theorem isKCarmichael_iff {k m : ℕ} :
    IsKCarmichael k m ↔ 0 < m ∧ Squarefree m ∧ carmichael m ∣ k * (m - 1) :=
  Iff.rfl

/-- For an integer $k \in \mathbb{Z}$, $C'_k$ (`Nat.coprimeGeneralizedCarmichaelSet k`) is the set
of natural numbers $n$ satisfying $(n : \mathbb{Z}) > \max(k, 0)$ and
$a^{(n - k + 1).\mathrm{toNat}} \equiv a \pmod n$ for all integers $a \in \mathbb{Z}$ coprime to
$n$. -/
@[expose] def coprimeGeneralizedCarmichaelSet (k : ℤ) : Set ℕ :=
  {n : ℕ | max k 0 < (n : ℤ) ∧
    ∀ a : ℤ, IsCoprime a (n : ℤ) → a ^ (n - k + 1).toNat ≡ a [ZMOD (n : ℤ)]}

/-- Definitional unfolding of `Nat.coprimeGeneralizedCarmichaelSet`. -/
theorem coprimeGeneralizedCarmichaelSet_def (k : ℤ) :
    coprimeGeneralizedCarmichaelSet k =
      {n : ℕ | max k 0 < (n : ℤ) ∧
        ∀ a : ℤ, IsCoprime a (n : ℤ) → a ^ (n - k + 1).toNat ≡ a [ZMOD (n : ℤ)]} :=
  rfl

theorem mem_coprimeGeneralizedCarmichaelSet_iff {k : ℤ} {n : ℕ} :
    n ∈ coprimeGeneralizedCarmichaelSet k ↔
      max k 0 < (n : ℤ) ∧
        ∀ a : ℤ, IsCoprime a (n : ℤ) → a ^ (n - k + 1).toNat ≡ a [ZMOD (n : ℤ)] :=
  Iff.rfl

/-- Every element $n \in C'_k$ is strictly positive ($0 < n$). -/
theorem pos_of_mem_coprimeGeneralizedCarmichaelSet {k : ℤ} {n : ℕ}
    (hn : n ∈ coprimeGeneralizedCarmichaelSet k) : 0 < n := by
  have hlt : (0 : ℤ) < (n : ℤ) := lt_of_le_of_lt (le_max_right k 0) hn.1
  exact Int.ofNat_lt.mp hlt

/-- Inclusion $C_k \subseteq C'_k$ for all $k \in \mathbb{Z}$. -/
theorem generalizedCarmichaelSet_subset_coprimeGeneralizedCarmichaelSet (k : ℤ) :
    generalizedCarmichaelSet k ⊆ coprimeGeneralizedCarmichaelSet k :=
  fun _ ⟨hlt, hall⟩ ↦ ⟨hlt, fun a _ ↦ hall a⟩

/-- For $k > 0$, a natural number $n$ is a *$k$-Knödel number* (`Nat.IsKnodelNumber k n`)
if $1 < n$, $n$ is composite ($\neg n.\mathrm{Prime}$), and $n \in C'_{(k : \mathbb{Z})}$. -/
@[expose] def IsKnodelNumber (k n : ℕ) : Prop :=
  0 < k ∧ 1 < n ∧ ¬ n.Prime ∧ n ∈ coprimeGeneralizedCarmichaelSet (k : ℤ)

/-- Definitional unfolding of `Nat.IsKnodelNumber`. -/
theorem isKnodelNumber_def (k n : ℕ) :
    IsKnodelNumber k n ↔
      0 < k ∧ 1 < n ∧ ¬ n.Prime ∧ n ∈ coprimeGeneralizedCarmichaelSet (k : ℤ) :=
  Iff.rfl

theorem isKnodelNumber_iff {k n : ℕ} :
    IsKnodelNumber k n ↔
      0 < k ∧ 1 < n ∧ ¬ n.Prime ∧ n ∈ coprimeGeneralizedCarmichaelSet (k : ℤ) :=
  Iff.rfl

end Nat

end
