module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.Nat.GCD.Basic

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Abel

/-!
# Stern's Diatomic Series and Dijkstra's `fusc` Function

This module develops Dijkstra's `fusc` function (`PaperLib.Nat.fusc`, OEIS A002487) and the
algebraic mediant-insertion rows `PaperLib.sternMediantStep`, `PaperLib.sternRowGen`, and
`PaperLib.sternRow` over arbitrary additive commutative monoids and over $\mathbb{N}$.

## Main declarations

* `PaperLib.Nat.fusc`: Dijkstra's fusc (Stern diatomic) sequence satisfying `fusc 0 = 0`,
  `fusc 1 = 1`, `fusc (2 * n) = fusc n`, and `fusc (2 * n + 1) = fusc n + fusc (n + 1)`.
* `PaperLib.Nat.fusc_pos`, `PaperLib.Nat.fusc_eq_zero_iff`, `PaperLib.Nat.fusc_two_pow`,
  `PaperLib.Nat.fusc_coprime_succ`, `PaperLib.Nat.fusc_two_pow_add_eq`,
  `PaperLib.Nat.fusc_two_pow_succ_sub`, `PaperLib.Nat.fusc_two_pow_sub`: positivity, zero
  characterization, dyadic values, consecutive coprimality, and dyadic reflection identities.
* `PaperLib.sternMediantStep`: one-step mediant insertion between adjacent list entries in any
  `AddCommMonoid`.
* `PaperLib.sternRowGen`: the $n$-th generalized Stern row generated from endpoints $a, b$ in any
  `AddCommMonoid`, with length $2^n + 1$, endpoints $a, b$, even/odd index recursion, dyadic
  subdivision invariance, additive-homomorphism naturality, and reversal symmetry.
* `PaperLib.sternRow`: the canonical Stern diatomic row `PaperLib.sternRowGen (1 : ℕ) 1 n` (with
  `sternRow 0 = [1, 1]`, `sternRow 1 = [1, 2, 1]`, `sternRow 2 = [1, 3, 2, 3, 1]`, ...),
  positivity, adjacent coprimality, palindrome symmetry, and the `PaperLib.Nat.fusc` bridge
  `(PaperLib.sternRow n)[k] = PaperLib.Nat.fusc (2 ^ n + k)`.
* `PaperLib.sternRowGen_zero_one_getElem_eq_fusc`, `PaperLib.sternRowGen_zero_one_take_succ`:
  identification of `PaperLib.sternRowGen (0 : ℕ) 1 n` with
  `(PaperLib.Nat.fusc 0, ..., PaperLib.Nat.fusc (2 ^ n))` and prefix stabilization.

## References

* D. H. Lehmer, *On Stern's Diatomic Series*, Amer. Math. Monthly **36** (1929), 59–67,
  `doi:10.1080/00029890.1929.11986912`.
* D. A. Lind, *An extension of Stern's diatomic series*, Duke Math. J. **36** (1969), 55–60,
  `doi:10.1215/s0012-7094-69-03608-4`.
* N. Calkin and H. S. Wilf, *Recounting the Rationals*, Amer. Math. Monthly **107** (2000),
  360–363, `doi:10.1080/00029890.2000.12005205`.
* S. Northshield, *Stern's Diatomic Sequence 0, 1, 1, 2, 1, 3, 2, 3, 1, 4, ...*, Amer. Math.
  Monthly **117** (2010), 581–598, `doi:10.4169/000298910x496714`.
-/

public section

namespace PaperLib

section FuscSequence

namespace Nat

/-- Dijkstra's `fusc` function (Stern's diatomic sequence, OEIS A002487), defined recursively by
`fusc 0 = 0`, `fusc 1 = 1`, `fusc (2 * n) = fusc n`, and
`fusc (2 * n + 1) = fusc n + fusc (n + 1)`. -/
@[expose]
def fusc : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if (n + 2) % 2 = 0 then
      fusc ((n + 2) / 2)
    else
      fusc ((n + 2) / 2) + fusc ((n + 2) / 2 + 1)
termination_by n => n

@[simp, grind =]
theorem fusc_zero : fusc 0 = 0 := by simp [fusc]

@[simp, grind =]
theorem fusc_one : fusc 1 = 1 := by simp [fusc]

/-- Even-index recurrence $\mathrm{fusc}(2n) = \mathrm{fusc}(n)$ for all $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem fusc_two_mul (n : ℕ) : fusc (2 * n) = fusc n := by
  cases n with
  | zero => simp [fusc_zero]
  | succ k =>
    have h2 : 2 * (k + 1) = (2 * k) + 2 := by omega
    rw [h2, fusc]
    have hmod : (2 * k + 2) % 2 = 0 := by omega
    have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
    simp [hmod, hdiv]

/-- Odd-index recurrence $\mathrm{fusc}(2n + 1) = \mathrm{fusc}(n) + \mathrm{fusc}(n + 1)$ for
all $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem fusc_two_mul_add_one (n : ℕ) : fusc (2 * n + 1) = fusc n + fusc (n + 1) := by
  cases n with
  | zero => simp [fusc_zero, fusc_one]
  | succ k =>
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h2, fusc]
    have hdiv : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    simp [hdiv]

@[simp, grind =]
theorem fusc_two : fusc 2 = 1 := by
  simpa using fusc_two_mul 1

@[simp, grind =]
theorem fusc_three : fusc 3 = 2 := by
  simpa using fusc_two_mul_add_one 1

/-- Powers of two evaluate to $1$: $\mathrm{fusc}(2^k) = 1$ for all $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem fusc_two_pow (k : ℕ) : fusc (2 ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', fusc_two_mul, ih]

/-- For every $k, n \in \mathbb{N}$, $\mathrm{fusc}(2^k n) = \mathrm{fusc}(n)$. -/
theorem fusc_two_pow_mul (k n : ℕ) : fusc (2 ^ k * n) = fusc n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, fusc_two_mul, ih]

/-- Positivity of `Nat.fusc`: $\mathrm{fusc}(n) > 0$ for every $n \ge 1$. -/
theorem fusc_pos {n : ℕ} (hn : 0 < n) : 0 < fusc n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [fusc_two_mul]
      exact ih m (by omega) (by omega)
    · rw [fusc_two_mul_add_one]
      rcases m with _ | m
      · simp
      · have hpos : 0 < fusc (m + 1) := ih (m + 1) (by omega) (by omega)
        omega

/-- Zero characterization: $\mathrm{fusc}(n) = 0 \iff n = 0$. -/
@[simp, grind =]
theorem fusc_eq_zero_iff {n : ℕ} : fusc n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    exact Nat.ne_of_gt (fusc_pos (Nat.pos_of_ne_zero hn)) h
  · rintro rfl
    exact fusc_zero

/-- Consecutive values of `Nat.fusc` are coprime:
$\gcd(\mathrm{fusc}(n), \mathrm{fusc}(n + 1)) = 1$ for all $n \in \mathbb{N}$. -/
theorem fusc_coprime_succ (n : ℕ) : Nat.Coprime (fusc n) (fusc (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases m with _ | m
      · simp
      · have hih : Nat.Coprime (fusc (m + 1)) (fusc (m + 2)) := ih (m + 1) (by omega)
        rw [fusc_two_mul, fusc_two_mul_add_one]
        rw [Nat.Coprime, Nat.gcd_self_add_right]
        exact hih
    · have hih : Nat.Coprime (fusc m) (fusc (m + 1)) := ih m (by omega)
      have hsucc : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [fusc_two_mul_add_one, hsucc, fusc_two_mul]
      rw [Nat.Coprime, Nat.gcd_add_self_left]
      exact hih

/-- Dyadic reflection-addition identity: for every $k \in \mathbb{N}$ and $n \le 2^k$,
$\mathrm{fusc}(2^k + n) = \mathrm{fusc}(2^k - n) + \mathrm{fusc}(n)$. -/
theorem fusc_two_pow_add_eq {k n : ℕ} (hn : n ≤ 2 ^ k) :
    fusc (2 ^ k + n) = fusc (2 ^ k - n) + fusc n := by
  induction k generalizing n with
  | zero =>
    have hcases : n = 0 ∨ n = 1 := by simp at hn; omega
    rcases hcases with rfl | rfl <;> simp
  | succ k ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : m ≤ 2 ^ k := by rw [pow_succ'] at hn; omega
      have h1 : 2 ^ (k + 1) + 2 * m = 2 * (2 ^ k + m) := by rw [pow_succ']; omega
      have h2 : 2 ^ (k + 1) - 2 * m = 2 * (2 ^ k - m) := by rw [pow_succ']; omega
      rw [h1, h2, fusc_two_mul, fusc_two_mul, fusc_two_mul, ih hm]
    · have : m < 2 ^ k := by rw [pow_succ'] at hn; omega
      have h1 : 2 ^ (k + 1) + (2 * m + 1) = 2 * (2 ^ k + m) + 1 := by rw [pow_succ']; omega
      have h2 : 2 ^ (k + 1) - (2 * m + 1) = 2 * (2 ^ k - (m + 1)) + 1 := by
        rw [pow_succ']; omega
      have h3 : 2 ^ k + m + 1 = 2 ^ k + (m + 1) := by omega
      have h4 : 2 ^ k - (m + 1) + 1 = 2 ^ k - m := by omega
      rw [h1, h2, fusc_two_mul_add_one, fusc_two_mul_add_one, fusc_two_mul_add_one, h3, h4,
        ih (by omega), ih (by omega)]
      omega

/-- Reflection symmetry on the dyadic interval $[2^k, 2^{k+1}]$: for every $k \in \mathbb{N}$ and
$r \le 2^k$, $\mathrm{fusc}(2^{k+1} - r) = \mathrm{fusc}(2^k + r)$. -/
theorem fusc_two_pow_succ_sub {k r : ℕ} (hr : r ≤ 2 ^ k) :
    fusc (2 ^ (k + 1) - r) = fusc (2 ^ k + r) := by
  have h1 : 2 ^ (k + 1) - r = 2 ^ k + (2 ^ k - r) := by rw [pow_succ']; omega
  have h2 : 2 ^ k - (2 ^ k - r) = r := Nat.sub_sub_self hr
  rw [h1, fusc_two_pow_add_eq (Nat.sub_le _ _), h2, fusc_two_pow_add_eq hr, add_comm]

/-- Reflection symmetry around the midpoint of $[2^k, 2^{k+1}]$: for every $k \in \mathbb{N}$ and
$r \le 2^k$, $\mathrm{fusc}(2^k + (2^k - r)) = \mathrm{fusc}(2^k + r)$. -/
theorem fusc_two_pow_add_sub {k r : ℕ} (hr : r ≤ 2 ^ k) :
    fusc (2 ^ k + (2 ^ k - r)) = fusc (2 ^ k + r) := by
  have h1 : 2 ^ k + (2 ^ k - r) = 2 ^ (k + 1) - r := by rw [pow_succ']; omega
  rw [h1, fusc_two_pow_succ_sub hr]

/-- General dyadic complement identity: for every $k \in \mathbb{N}$ and $n \le 2^k$,
$\mathrm{fusc}(2^k - n) = \mathrm{fusc}(2^k + n) - \mathrm{fusc}(n)$. -/
theorem fusc_two_pow_sub {k n : ℕ} (hn : n ≤ 2 ^ k) :
    fusc (2 ^ k - n) = fusc (2 ^ k + n) - fusc n := by
  have h := fusc_two_pow_add_eq hn
  omega

end Nat

end FuscSequence

section SternMediantRows

variable {M : Type*} [AddCommMonoid M]

/-- One-step mediant insertion on a list in an additive commutative monoid: between every pair of
adjacent elements `a, b`, insert their sum `a + b`. -/
@[expose]
def sternMediantStep : List M → List M
  | [] => []
  | [a] => [a]
  | a :: b :: t => a :: (a + b) :: sternMediantStep (b :: t)

@[simp, grind =]
theorem sternMediantStep_nil : sternMediantStep ([] : List M) = [] := rfl

@[simp, grind =]
theorem sternMediantStep_singleton (a : M) : sternMediantStep [a] = [a] := rfl

@[simp, grind =]
theorem sternMediantStep_cons_cons (a b : M) (t : List M) :
    sternMediantStep (a :: b :: t) = a :: (a + b) :: sternMediantStep (b :: t) := rfl

/-- The $n$-th generalized Stern row generated from endpoints $a, b \in M$ by iterating
`sternMediantStep` $n$ times starting from `[a, b]`. -/
@[expose]
def sternRowGen (a b : M) : ℕ → List M
  | 0 => [a, b]
  | n + 1 => sternMediantStep (sternRowGen a b n)

@[simp, grind =]
theorem sternRowGen_zero (a b : M) : sternRowGen a b 0 = [a, b] := rfl

@[simp, grind =]
theorem sternRowGen_succ (a b : M) (n : ℕ) :
    sternRowGen a b (n + 1) = sternMediantStep (sternRowGen a b n) := rfl

/-- Length of `sternMediantStep l`: empty lists stay empty, and nonempty lists of length $m$ map
to lists of length $2 m - 1$. -/
@[simp, grind =]
theorem length_sternMediantStep (l : List M) :
    (sternMediantStep l).length = 2 * l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b rest =>
      simp only [sternMediantStep_cons_cons, List.length_cons] at ih ⊢
      omega

/-- Length of the $n$-th generalized Stern row: `(sternRowGen a b n).length = 2 ^ n + 1`. -/
@[simp, grind =]
theorem length_sternRowGen (a b : M) (n : ℕ) : (sternRowGen a b n).length = 2 ^ n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sternRowGen_succ, length_sternMediantStep, ih, pow_succ']
    omega

/-- Even-indexed entries of `sternMediantStep l` recover the original entries of `l`:
`(sternMediantStep l)[2 * i] = l[i]`. -/
theorem sternMediantStep_getElem_two_mul (l : List M) (i : ℕ) (hi : i < l.length)
    (hidx : 2 * i < (sternMediantStep l).length := by rw [length_sternMediantStep]; omega) :
    (sternMediantStep l)[2 * i]'hidx = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil =>
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      rfl
    | cons b rest =>
      cases i with
      | zero => rfl
      | succ j =>
        have hj : j < (b :: rest).length := by simpa using hi
        have h2 : 2 * (j + 1) = (2 * j) + 2 := by omega
        simp only [sternMediantStep_cons_cons, h2, List.getElem_cons_succ]
        exact ih j hj (by rw [length_sternMediantStep]; simp at hj ⊢; omega)

/-- Odd-indexed entries of `sternMediantStep l` are consecutive pairwise sums of `l`:
`(sternMediantStep l)[2 * i + 1] = l[i] + l[i + 1]`. -/
theorem sternMediantStep_getElem_two_mul_add_one (l : List M) (i : ℕ) (hi : i + 1 < l.length)
    (hidx : 2 * i + 1 < (sternMediantStep l).length := by rw [length_sternMediantStep]; omega) :
    (sternMediantStep l)[2 * i + 1]'hidx = l[i]'(by omega) + l[i + 1]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b rest =>
      cases i with
      | zero => rfl
      | succ j =>
        have hj : j + 1 < (b :: rest).length := by simpa using hi
        have h2 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
        simp only [sternMediantStep_cons_cons, h2, List.getElem_cons_succ]
        exact ih j hj (by rw [length_sternMediantStep]; simp at hj ⊢; omega)

/-- Even-indexed entries of `sternRowGen a b (n + 1)` agree with `sternRowGen a b n`. -/
theorem sternRowGen_getElem_two_mul (a b : M) (n k : ℕ) (hk : k ≤ 2 ^ n)
    (hidx : 2 * k < (sternRowGen a b (n + 1)).length := by
      rw [length_sternRowGen, pow_succ']; omega) :
    (sternRowGen a b (n + 1))[2 * k]'hidx =
      (sternRowGen a b n)[k]'(by rw [length_sternRowGen]; omega) := by
  simp only [sternRowGen_succ] at hidx ⊢
  exact sternMediantStep_getElem_two_mul (sternRowGen a b n) k
    (by rw [length_sternRowGen]; omega) hidx

/-- Odd-indexed entries of `sternRowGen a b (n + 1)` are adjacent sums of `sternRowGen a b n`. -/
theorem sternRowGen_getElem_two_mul_add_one (a b : M) (n k : ℕ) (hk : k < 2 ^ n)
    (hidx : 2 * k + 1 < (sternRowGen a b (n + 1)).length := by
      rw [length_sternRowGen, pow_succ']; omega) :
    (sternRowGen a b (n + 1))[2 * k + 1]'hidx =
      (sternRowGen a b n)[k]'(by rw [length_sternRowGen]; omega) +
        (sternRowGen a b n)[k + 1]'(by rw [length_sternRowGen]; omega) := by
  simp only [sternRowGen_succ] at hidx ⊢
  exact sternMediantStep_getElem_two_mul_add_one (sternRowGen a b n) k
    (by rw [length_sternRowGen]; omega) hidx

/-- The first entry of `sternRowGen a b n` is always `a`. -/
@[simp, grind =]
theorem sternRowGen_getElem_zero (a b : M) (n : ℕ)
    (hidx : 0 < (sternRowGen a b n).length := by rw [length_sternRowGen]; omega) :
    (sternRowGen a b n)[0]'hidx = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 : 2 * 0 < (sternRowGen a b (n + 1)).length := by
      rw [length_sternRowGen]; exact Nat.zero_lt_succ _
    simpa using (sternRowGen_getElem_two_mul a b n 0 (Nat.zero_le _) h0).trans (ih _)

/-- The last entry of `sternRowGen a b n` (at index $2^n$) is always `b`. -/
@[simp, grind =]
theorem sternRowGen_getElem_two_pow (a b : M) (n : ℕ)
    (hidx : 2 ^ n < (sternRowGen a b n).length := by rw [length_sternRowGen]; omega) :
    (sternRowGen a b n)[2 ^ n]'hidx = b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
    have hstep : (sternRowGen a b (n + 1))[2 ^ (n + 1)]'hidx =
        (sternRowGen a b n)[2 ^ n]'(by rw [length_sternRowGen]; omega) := by
      simp only [hpow]
      exact sternRowGen_getElem_two_mul a b n (2 ^ n) le_rfl
        (by rw [length_sternRowGen, pow_succ']; omega)
    exact hstep.trans (ih _)

/-- Dyadic subdivision invariance: `(sternRowGen a b (n + m))[2 ^ m * k] = (sternRowGen a b n)[k]`
for all $k \le 2^n$. -/
theorem sternRowGen_getElem_two_pow_mul (a b : M) (n m k : ℕ) (hk : k ≤ 2 ^ n)
    (hidx : 2 ^ m * k < (sternRowGen a b (n + m)).length := by
      rw [length_sternRowGen, Nat.add_comm n m, pow_add]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_left (2 ^ m) hk)) :
    (sternRowGen a b (n + m))[2 ^ m * k]'hidx =
      (sternRowGen a b n)[k]'(by rw [length_sternRowGen]; omega) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmk : 2 ^ m * k ≤ 2 ^ (n + m) := by
      rw [Nat.add_comm n m, pow_add]
      exact Nat.mul_le_mul_left (2 ^ m) hk
    have hmul : 2 ^ (m + 1) * k = 2 * (2 ^ m * k) := by rw [pow_succ', mul_assoc]
    have hstep :
        (sternRowGen a b (n + (m + 1)))[2 ^ (m + 1) * k]'hidx =
          (sternRowGen a b (n + m))[2 ^ m * k]'(by rw [length_sternRowGen]; omega) := by
      simp only [← Nat.add_assoc, hmul]
      exact sternRowGen_getElem_two_mul a b (n + m) (2 ^ m * k) hmk _
    exact hstep.trans (ih _)

/-- Naturality of `sternMediantStep` under any map preserving addition. -/
theorem map_sternMediantStep {N : Type*} [AddCommMonoid N] (f : M → N)
    (hf : ∀ x y : M, f (x + y) = f x + f y) (l : List M) :
    (sternMediantStep l).map f = sternMediantStep (l.map f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b rest =>
      simp only [sternMediantStep_cons_cons, List.map_cons, hf] at ih ⊢
      rw [ih]

/-- Naturality of `sternMediantStep` under an additive monoid homomorphism `f : M →+ N`. -/
@[simp, grind =]
theorem map_sternMediantStep_addMonoidHom {N : Type*} [AddCommMonoid N] (f : M →+ N) (l : List M) :
    (sternMediantStep l).map f = sternMediantStep (l.map f) :=
  map_sternMediantStep f f.map_add l

/-- Naturality of `sternRowGen` under any map preserving addition. -/
theorem map_sternRowGen {N : Type*} [AddCommMonoid N] (f : M → N)
    (hf : ∀ x y : M, f (x + y) = f x + f y) (a b : M) (n : ℕ) :
    (sternRowGen a b n).map f = sternRowGen (f a) (f b) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sternRowGen_succ, sternRowGen_succ, map_sternMediantStep f hf, ih]

/-- Naturality of `sternRowGen` under an additive monoid homomorphism `f : M →+ N`. -/
@[simp, grind =]
theorem map_sternRowGen_addMonoidHom {N : Type*} [AddCommMonoid N] (f : M →+ N) (a b : M)
    (n : ℕ) :
    (sternRowGen a b n).map f = sternRowGen (f a) (f b) n :=
  map_sternRowGen f f.map_add a b n

private theorem sternMediantStep_append_cons (l : List M) (a b : M) :
    sternMediantStep (l ++ [a, b]) = sternMediantStep (l ++ [a]) ++ [a + b, b] := by
  induction l with
  | nil => rfl
  | cons c rest ih =>
    cases rest with
    | nil => rfl
    | cons d tail =>
      simp only [List.cons_append, sternMediantStep_cons_cons] at ih ⊢
      rw [ih]

/-- Reversal equivariance of `sternMediantStep` in any `AddCommMonoid`:
`(sternMediantStep l).reverse = sternMediantStep l.reverse`. -/
theorem reverse_sternMediantStep (l : List M) :
    (sternMediantStep l).reverse = sternMediantStep l.reverse := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b rest =>
      have hrev : (a :: b :: rest).reverse = rest.reverse ++ [b, a] := by simp
      rw [sternMediantStep_cons_cons, List.reverse_cons, List.reverse_cons, ih, hrev,
        sternMediantStep_append_cons, add_comm a b]
      simp [List.append_assoc]

/-- Reversal equivariance of `sternRowGen`:
`(sternRowGen a b n).reverse = sternRowGen b a n`. -/
theorem reverse_sternRowGen (a b : M) (n : ℕ) :
    (sternRowGen a b n).reverse = sternRowGen b a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sternRowGen_succ, sternRowGen_succ, reverse_sternMediantStep, ih]

/-- Entrywise reflection formula for `sternRowGen`:
`(sternRowGen a b n)[2 ^ n - k] = (sternRowGen b a n)[k]` for all $k \le 2^n$. -/
theorem sternRowGen_getElem_two_pow_sub (a b : M) (n k : ℕ) (hk : k ≤ 2 ^ n)
    (hidx : 2 ^ n - k < (sternRowGen a b n).length := by rw [length_sternRowGen]; omega) :
    (sternRowGen a b n)[2 ^ n - k]'hidx =
      (sternRowGen b a n)[k]'(by rw [length_sternRowGen]; omega) := by
  have hk' : k < (sternRowGen a b n).reverse.length := by
    rw [List.length_reverse, length_sternRowGen]; omega
  have h1 : (sternRowGen a b n).reverse[k]'hk' = (sternRowGen b a n)[k]'(by
      rw [length_sternRowGen]; omega) := by
    congr 1
    exact reverse_sternRowGen a b n
  rw [← h1, List.getElem_reverse]
  congr 1
  rw [length_sternRowGen]
  omega

/-- Dyadic linear combination formula for generalized Stern rows over any `AddCommMonoid`:
`(sternRowGen a b n)[k] = Nat.fusc (2 ^ n - k) • a + Nat.fusc k • b` for every $k \le 2^n$. -/
theorem sternRowGen_getElem_linear (a b : M) (n k : ℕ) (hk : k ≤ 2 ^ n)
    (hidx : k < (sternRowGen a b n).length := by rw [length_sternRowGen]; omega) :
    (sternRowGen a b n)[k]'hidx = Nat.fusc (2 ^ n - k) • a + Nat.fusc k • b := by
  induction n generalizing k with
  | zero =>
    have hcases : k = 0 ∨ k = 1 := by simp at hk; omega
    rcases hcases with rfl | rfl
    · simp [one_nsmul]
    · simp [one_nsmul]
  | succ n ih =>
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hm : m ≤ 2 ^ n := by rw [pow_succ'] at hk; omega
      have hsub : 2 ^ (n + 1) - 2 * m = 2 * (2 ^ n - m) := by rw [pow_succ']; omega
      rw [sternRowGen_getElem_two_mul a b n m hm hidx, ih m hm, hsub, Nat.fusc_two_mul,
        Nat.fusc_two_mul]
    · have hm : m < 2 ^ n := by rw [pow_succ'] at hk; omega
      have hsub : 2 ^ (n + 1) - (2 * m + 1) = 2 * (2 ^ n - (m + 1)) + 1 := by
        rw [pow_succ']; omega
      have hadd : 2 ^ n - (m + 1) + 1 = 2 ^ n - m := by omega
      rw [sternRowGen_getElem_two_mul_add_one a b n m hm hidx, ih m (by omega),
        ih (m + 1) (by omega), hsub, Nat.fusc_two_mul_add_one, Nat.fusc_two_mul_add_one, hadd,
        add_nsmul, add_nsmul]
      abel

end SternMediantRows

section CanonicalSternRow

/-- The canonical $n$-th Stern diatomic row `sternRowGen 1 1 n` over $\mathbb{N}$:
`sternRow 0 = [1, 1]`, `sternRow 1 = [1, 2, 1]`, `sternRow 2 = [1, 3, 2, 3, 1]`,
`sternRow 3 = [1, 4, 3, 5, 2, 5, 3, 4, 1]`. -/
@[expose]
def sternRow (n : ℕ) : List ℕ :=
  sternRowGen (1 : ℕ) 1 n

/-- Definitional unfolding of `sternRow`. -/
theorem sternRow_def (n : ℕ) : sternRow n = sternRowGen (1 : ℕ) 1 n := rfl

@[simp, grind =]
theorem sternRow_zero : sternRow 0 = [1, 1] := rfl

@[simp, grind =]
theorem sternRow_succ (n : ℕ) : sternRow (n + 1) = sternMediantStep (sternRow n) := rfl

@[simp, grind =]
theorem sternRow_one : sternRow 1 = [1, 2, 1] := rfl

theorem sternRow_two : sternRow 2 = [1, 3, 2, 3, 1] := rfl

theorem sternRow_three : sternRow 3 = [1, 4, 3, 5, 2, 5, 3, 4, 1] := rfl

@[simp, grind =]
theorem length_sternRow (n : ℕ) : (sternRow n).length = 2 ^ n + 1 :=
  length_sternRowGen 1 1 n

/-- Palindrome symmetry of the canonical Stern row: `(sternRow n).reverse = sternRow n`. -/
@[simp, grind =]
theorem reverse_sternRow (n : ℕ) : (sternRow n).reverse = sternRow n :=
  reverse_sternRowGen 1 1 n

/-- Identification of the `(0, 1)`-generated Stern row with Dijkstra's `fusc` sequence:
`(sternRowGen (0 : ℕ) 1 n)[k] = Nat.fusc k` for all $k \le 2^n$. -/
theorem sternRowGen_zero_one_getElem_eq_fusc (n k : ℕ) (hk : k ≤ 2 ^ n)
    (hidx : k < (sternRowGen (0 : ℕ) 1 n).length := by rw [length_sternRowGen]; omega) :
    (sternRowGen (0 : ℕ) 1 n)[k]'hidx = Nat.fusc k := by
  simpa using sternRowGen_getElem_linear (0 : ℕ) 1 n k hk hidx

/-- List-level identification: `sternRowGen (0 : ℕ) 1 n = (List.range (2 ^ n + 1)).map Nat.fusc`. -/
theorem sternRowGen_zero_one_eq_map_range (n : ℕ) :
    sternRowGen (0 : ℕ) 1 n = (List.range (2 ^ n + 1)).map Nat.fusc := by
  apply List.ext_getElem
  · simp
  · intro k h₁ h₂
    rw [List.getElem_map, List.getElem_range]
    have hk : k ≤ 2 ^ n := by rw [length_sternRowGen] at h₁; omega
    exact sternRowGen_zero_one_getElem_eq_fusc n k hk h₁

/-- One-step prefix stabilization of the `(0, 1)`-generated Stern row:
`(sternRowGen (0 : ℕ) 1 (n + 1)).take (2 ^ n + 1) = sternRowGen (0 : ℕ) 1 n`. -/
theorem sternRowGen_zero_one_take_succ (n : ℕ) :
    (sternRowGen (0 : ℕ) 1 (n + 1)).take (2 ^ n + 1) = sternRowGen (0 : ℕ) 1 n := by
  rw [sternRowGen_zero_one_eq_map_range (n + 1), sternRowGen_zero_one_eq_map_range n,
    ← List.map_take, List.take_range, Nat.min_eq_left]
  rw [pow_succ']
  omega

/-- General prefix stabilization: for any $m \le n$, the prefix of length $2^m + 1$ of
`sternRowGen (0 : ℕ) 1 n` equals `sternRowGen (0 : ℕ) 1 m`. -/
theorem sternRowGen_zero_one_take_of_le {m n : ℕ} (hmn : m ≤ n) :
    (sternRowGen (0 : ℕ) 1 n).take (2 ^ m + 1) = sternRowGen (0 : ℕ) 1 m := by
  rw [sternRowGen_zero_one_eq_map_range n, sternRowGen_zero_one_eq_map_range m,
    ← List.map_take, List.take_range, Nat.min_eq_left]
  exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hmn) 1

/-- Bridge between the canonical Stern row `sternRow n` and Dijkstra's `fusc` sequence:
`(sternRow n)[k] = Nat.fusc (2 ^ n + k)` for every $k \le 2^n$. -/
theorem sternRow_getElem_eq_fusc (n k : ℕ) (hk : k ≤ 2 ^ n)
    (hidx : k < (sternRow n).length := by rw [length_sternRow]; omega) :
    (sternRow n)[k]'hidx = Nat.fusc (2 ^ n + k) := by
  induction n generalizing k with
  | zero =>
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl
    · simp
    · simp
  | succ n ih =>
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hm : m ≤ 2 ^ n := by rw [pow_succ'] at hk; omega
      have harg : 2 ^ (n + 1) + 2 * m = 2 * (2 ^ n + m) := by rw [pow_succ']; omega
      have hstep : (sternRow (n + 1))[2 * m]'hidx =
          (sternRow n)[m]'(by rw [length_sternRow]; omega) :=
        sternRowGen_getElem_two_mul (1 : ℕ) 1 n m hm hidx
      rw [hstep, ih m hm, harg, Nat.fusc_two_mul]
    · have hm : m < 2 ^ n := by rw [pow_succ'] at hk; omega
      have harg : 2 ^ (n + 1) + (2 * m + 1) = 2 * (2 ^ n + m) + 1 := by rw [pow_succ']; omega
      have harg' : 2 ^ n + m + 1 = 2 ^ n + (m + 1) := by omega
      have hstep : (sternRow (n + 1))[2 * m + 1]'hidx =
          (sternRow n)[m]'(by rw [length_sternRow]; omega) +
            (sternRow n)[m + 1]'(by rw [length_sternRow]; omega) :=
        sternRowGen_getElem_two_mul_add_one (1 : ℕ) 1 n m hm hidx
      rw [hstep, ih m (by omega), ih (m + 1) (by omega), harg, Nat.fusc_two_mul_add_one, harg']

/-- List-level identification:
`sternRow n = (List.range (2 ^ n + 1)).map (fun k ↦ Nat.fusc (2 ^ n + k))`. -/
theorem sternRow_eq_map_range (n : ℕ) :
    sternRow n = (List.range (2 ^ n + 1)).map (fun k ↦ Nat.fusc (2 ^ n + k)) := by
  apply List.ext_getElem
  · simp
  · intro k h₁ h₂
    rw [List.getElem_map, List.getElem_range]
    have hk : k ≤ 2 ^ n := by rw [length_sternRow] at h₁; omega
    exact sternRow_getElem_eq_fusc n k hk h₁

/-- Every entry of the canonical Stern row `sternRow n` is strictly positive. -/
theorem sternRow_getElem_pos (n k : ℕ) (hk : k ≤ 2 ^ n)
    (hidx : k < (sternRow n).length := by rw [length_sternRow]; omega) :
    0 < (sternRow n)[k]'hidx := by
  rw [sternRow_getElem_eq_fusc n k hk hidx]
  exact Nat.fusc_pos (by have := Nat.one_le_two_pow (n := n); omega)

/-- Adjacent entries of the canonical Stern row `sternRow n` are coprime. -/
theorem sternRow_getElem_coprime_succ (n i : ℕ) (hi : i < 2 ^ n)
    (hidx₁ : i < (sternRow n).length := by rw [length_sternRow]; omega)
    (hidx₂ : i + 1 < (sternRow n).length := by rw [length_sternRow]; omega) :
    Nat.Coprime ((sternRow n)[i]'hidx₁) ((sternRow n)[i + 1]'hidx₂) := by
  rw [sternRow_getElem_eq_fusc n i (by omega) hidx₁,
    sternRow_getElem_eq_fusc n (i + 1) (by omega) hidx₂]
  have harg : 2 ^ n + (i + 1) = (2 ^ n + i) + 1 := by omega
  rw [harg]
  exact Nat.fusc_coprime_succ (2 ^ n + i)

/-- Adjacent entries of `sternRowGen (0 : ℕ) 1 n` are coprime. -/
theorem sternRowGen_zero_one_getElem_coprime_succ (n i : ℕ) (hi : i < 2 ^ n)
    (hidx₁ : i < (sternRowGen (0 : ℕ) 1 n).length := by rw [length_sternRowGen]; omega)
    (hidx₂ : i + 1 < (sternRowGen (0 : ℕ) 1 n).length := by rw [length_sternRowGen]; omega) :
    Nat.Coprime ((sternRowGen (0 : ℕ) 1 n)[i]'hidx₁) ((sternRowGen (0 : ℕ) 1 n)[i + 1]'hidx₂) := by
  rw [sternRowGen_zero_one_getElem_eq_fusc n i (by omega) hidx₁,
    sternRowGen_zero_one_getElem_eq_fusc n (i + 1) (by omega) hidx₂]
  exact Nat.fusc_coprime_succ i

end CanonicalSternRow

end PaperLib
