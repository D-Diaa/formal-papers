module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Classification of Completely Multiplicative $\pm 1$ Functions with Short $+1$ Runs

Formalizes the classification by Klurman, Mangerel, and Teräväinen (*Proc. London Math. Soc.*
**133** (2026), no. 3, Theorem 2.4; resolving Hudson's 1974 conjecture) of all completely
multiplicative arithmetic functions taking values in $\{+1, -1\}$ on positive integers whose
longest consecutive run of $+1$ values has length $3$, together with unconditional length-$2$ run
attainment, concrete length-$3$ verification for the dyadic parity-sign function, a
bounded-modulus corollary, and hypothesis-sharpness counterexamples under standard Lean axioms.

## Main declarations

- **Unmarked theorems (under standard Lean axioms)**:
  - `PaperLib.ArithmeticFunction.exists_run_two_of_isCompletelyMultiplicative_pm_one`: every
    completely multiplicative $\pm 1$-valued function over a commutative ring with $2 \ne 0$ attains
    $+1$ on at least one pair among $\{1, 2\}$, $\{4, 5\}$, and $\{9, 10\}$ (no length-$1$ function
    exists).
  - `PaperLib.ArithmeticFunction.exists_dyadicParitySign_length_three`: the dyadic parity-sign
    function $g(n) = (-1)^{v_2(n)}$ ($n \ge 1$) on $\mathbb{Z}$ is completely multiplicative,
    $\pm 1$-valued, attains $+1$ on $\{3, 4, 5\}$, and omits $+1$ runs of length $4$.
  - `PaperLib.ArithmeticFunction.exists_no_run_four_not_hudson_of_no_run_three`: sharpness of the
    length-$3$ attainment hypothesis (Schur's modified Legendre function modulo $3$ omits $+1$ runs
    of length $4$ yet is none of Hudson's thirteen functions).
  - `PaperLib.ArithmeticFunction.exists_run_three_not_hudson_of_run_four`: sharpness of the
    length-$4$ omission hypothesis (`(ζ : ArithmeticFunction ℤ)` attains $+1$ runs of length $3$ yet
    is none of Hudson's thirteen functions).
- **Canonical `megatheorem` (`PaperLib.ArithmeticFunction`)**:
  - `PaperLib.ArithmeticFunction.eq_hudson_family_of_length_three`: Klurman–Mangerel–Teräväinen
    (*Proc. London Math. Soc.* **133** (2026), no. 3, Theorem 2.4), classifying all completely
    multiplicative $\pm 1$-valued length-$3$ functions over any commutative ring $R$ with $2 \ne 0$
    into thirteen prime-value profiles attached to $q \in \{2, 4, 5, 7, 11, 13, 53\}$.
- **`@[megatheorem_corollary]` consequences**:
  - `PaperLib.ArithmeticFunction.exists_modulus_mem_hudson_of_length_three`: every completely
    multiplicative $\pm 1$-valued length-$3$ function is periodic on unramified primes modulo some
    $q \in \{2, 4, 5, 7, 11, 13, 53\}$.

## References

- O. Klurman, A. P. Mangerel, and J. Teräväinen, *On Elliott's conjecture and applications*,
  *Proc. London Math. Soc.* **133** (2026), no. 3 (arXiv:2304.05344).
- R. H. Hudson, *Totally multiplicative sequences with values $\pm 1$ which exclude four
  consecutive values of $1$*, *J. Reine Angew. Math.* **271** (1974), 218–220.
-/

public section

open ArithmeticFunction
open scoped BigOperators

namespace PaperLib.ArithmeticFunction

open scoped zeta

/-! ### 1. Unconditional base cases under standard Lean axioms -/

/-- Every completely multiplicative arithmetic function valued in $\{+1, -1\}$ on positive integers
over a commutative ring `R` attains $+1$ on two consecutive positive integers (specifically on
`{1, 2}`, `{4, 5}`, or `{9, 10}`), so no length-$1$ function exists. -/
theorem exists_run_two_of_isCompletelyMultiplicative_pm_one {R : Type*} [CommRing R]
    {f : ArithmeticFunction R} (hcm : f.IsCompletelyMultiplicative)
    (hpm : ∀ n : ℕ, 1 ≤ n → f n = 1 ∨ f n = -1) :
    ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 2, f (n + j) = 1 := by
  by_contra hno
  have hpair : ∀ n : ℕ, ¬ (f (n + 1) = 1 ∧ f (n + 2) = 1) := fun n ⟨h1, h2⟩ ↦
    hno ⟨n, fun j hj ↦ by
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> assumption⟩
  have hf1 : f 1 = 1 := hcm.map_one
  have hf2 : f 2 = -1 := (hpm 2 (by decide)).resolve_left fun h ↦ hpair 0 ⟨hf1, h⟩
  have hf4 : f 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, hcm.map_mul, hf2, neg_mul_neg, one_mul]
  have hf5 : f 5 = -1 := (hpm 5 (by decide)).resolve_left fun h ↦ hpair 3 ⟨hf4, h⟩
  have hf9 : f 9 = 1 := by
    rw [show (9 : ℕ) = 3 * 3 by decide, hcm.map_mul]
    rcases hpm 3 (by decide) with h3 | h3 <;> rw [h3] <;> ring
  have hf10 : f 10 = 1 := by
    rw [show (10 : ℕ) = 2 * 5 by decide, hcm.map_mul, hf2, hf5, neg_mul_neg, one_mul]
  exact hpair 8 ⟨hf9, hf10⟩

private noncomputable def dyadicParitySign : ArithmeticFunction ℤ where
  toFun n := if n = 0 then 0 else (-1 : ℤ) ^ n.factorization 2
  map_zero' := rfl

private lemma isCompletelyMultiplicative_dyadicParitySign :
    dyadicParitySign.IsCompletelyMultiplicative := by
  refine IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨by simp [dyadicParitySign], ?_⟩
  intro m n hm hn
  simp only [dyadicParitySign, coe_mk, mul_ne_zero hm hn, hm, hn, ↓reduceIte,
    Nat.factorization_mul hm hn, Finsupp.add_apply, _root_.pow_add]

/-- Concrete unconditional verification of Hudson's dyadic function $g : \mathbb{N} \to \mathbb{Z}$
($g(2) = -1$, $g(p) = 1$ for odd primes $p$): $g$ is completely multiplicative, takes values in
$\{+1, -1\}$ on positive integers, attains $+1$ on $\{3, 4, 5\}$, and omits $+1$ runs of length
$4$. -/
theorem exists_dyadicParitySign_length_three :
    ∃ g : ArithmeticFunction ℤ,
      g.IsCompletelyMultiplicative ∧
      (∀ n : ℕ, 1 ≤ n → g n = 1 ∨ g n = -1) ∧
      (∀ p : ℕ, p.Prime → g p = if p = 2 then -1 else 1) ∧
      (∃ n : ℕ, ∀ j ∈ Finset.Icc 1 3, g (n + j) = 1) ∧
      ¬ ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 4, g (n + j) = 1 := by
  refine ⟨dyadicParitySign, isCompletelyMultiplicative_dyadicParitySign, ?_, ?_, ?_, ?_⟩
  · intro n hn
    simp only [dyadicParitySign, coe_mk, Nat.ne_of_gt hn, ↓reduceIte]
    rcases Nat.even_or_odd (n.factorization 2) with hev | hodd
    · exact Or.inl hev.neg_one_pow
    · exact Or.inr hodd.neg_one_pow
  · intro p hp
    simp only [dyadicParitySign, coe_mk, hp.ne_zero, ↓reduceIte]
    by_cases hp2 : p = 2
    · subst hp2; simp [Nat.prime_two.factorization_self]
    · rw [ite_eq_right hp2, Nat.factorization_eq_zero_of_not_dvd
        (mt (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Ne.symm hp2)), _root_.pow_zero]
  · refine ⟨2, fun j hj ↦ ?_⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j
    · have h0 : (3 : ℕ).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by decide)
      simp [dyadicParitySign, h0]
    · have h4 : (4 : ℕ).factorization 2 = 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow,
          Finsupp.single_eq_same]
      simp [dyadicParitySign, h4]
    · have h0 : (5 : ℕ).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by decide)
      simp [dyadicParitySign, h0]
  · rintro ⟨n, hn⟩
    have hmod : ∃ j ∈ Finset.Icc 1 4, (n + j) % 4 = 2 := by
      have : (n + 1) % 4 = 2 ∨ (n + 2) % 4 = 2 ∨ (n + 3) % 4 = 2 ∨ (n + 4) % 4 = 2 := by omega
      rcases this with h | h | h | h
      · exact ⟨1, by decide, h⟩
      · exact ⟨2, by decide, h⟩
      · exact ⟨3, by decide, h⟩
      · exact ⟨4, by decide, h⟩
    obtain ⟨j, hj, hm⟩ := hmod
    have hj_pos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hval := hn j hj
    have heven : 2 ∣ n + j := by omega
    have hodd : ¬ 2 ∣ (n + j) / 2 := by omega
    have hhalf_ne : (n + j) / 2 ≠ 0 := by omega
    have hfac1 : (n + j).factorization 2 = 1 := by
      conv_lhs => rw [← Nat.mul_div_cancel' heven]
      rw [Nat.factorization_mul (by decide) hhalf_ne, Finsupp.add_apply,
        Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hodd]
    have hnj_ne : n + j ≠ 0 := by omega
    change (if n + j = 0 then (0 : ℤ) else (-1 : ℤ) ^ (n + j).factorization 2) = 1 at hval
    rw [ite_eq_right hnj_ne, hfac1] at hval
    norm_num at hval

/-! ### 2. Klurman–Mangerel–Teräväinen classification of length-$3$ functions -/

/-- **Klurman–Mangerel–Teräväinen Classification of Length-$3$ Functions (Hudson's Conjecture)**
(O. Klurman, A. P. Mangerel, and J. Teräväinen, *On Elliott's conjecture and applications*,
*Proc. London Math. Soc.* **133** (2026), no. 3 (arXiv:2304.05344), Theorem 2.4; conjectured by
R. H. Hudson, *J. Reine Angew. Math.* **271** (1974), 218–220):

Over any commutative ring `R` with `2 ≠ 0`, every completely multiplicative arithmetic function
`f : ArithmeticFunction R` taking values in `{1, -1}` on positive integers that attains $+1$ on
three consecutive positive integers and omits $+1$ on four consecutive positive integers belongs to
one of thirteen prime-value families:
1. For some odd prime `q ∈ {5, 7, 11, 13, 53}` and `ε ∈ {1, -1}`, `f p = ε` at `p = q` and
   `f p = (jacobiSym p q : R)` for all primes `p ≠ q` ($10$ functions);
2. For some `ε ∈ {1, -1}`, `f 2 = ε` and `f p = (ZMod.χ₄ p : R)` for all odd primes `p` ($2$
   functions);
3. `f 2 = -1` and `f p = 1` for all odd primes `p` ($1$ function). -/
megatheorem eq_hudson_family_of_length_three {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hcm : f.IsCompletelyMultiplicative)
    (hpm : ∀ n : ℕ, 1 ≤ n → f n = 1 ∨ f n = -1)
    (hrun3 : ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 3, f (n + j) = 1)
    (hno4 : ¬ ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 4, f (n + j) = 1) :
    (∃ q ∈ ({5, 7, 11, 13, 53} : Finset ℕ), ∃ ε : R, (ε = 1 ∨ ε = -1) ∧
      ∀ p : ℕ, p.Prime → f p = if p = q then ε else (jacobiSym (p : ℤ) q : R)) ∨
    (∃ ε : R, (ε = 1 ∨ ε = -1) ∧
      ∀ p : ℕ, p.Prime → f p = if p = 2 then ε else (ZMod.χ₄ (p : ZMod 4) : R)) ∨
    (∀ p : ℕ, p.Prime → f p = if p = 2 then -1 else 1)

/-- Every completely multiplicative $\pm 1$-valued length-$3$ function `f : ArithmeticFunction R`
(`2 ≠ 0` in `R`) admits a modulus `q ∈ {2, 4, 5, 7, 11, 13, 53}` such that `f` is periodic modulo
`q` on all primes not dividing `q`. -/
@[megatheorem_corollary]
theorem exists_modulus_mem_hudson_of_length_three {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hcm : f.IsCompletelyMultiplicative)
    (hpm : ∀ n : ℕ, 1 ≤ n → f n = 1 ∨ f n = -1)
    (hrun3 : ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 3, f (n + j) = 1)
    (hno4 : ¬ ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 4, f (n + j) = 1) :
    ∃ q ∈ ({2, 4, 5, 7, 11, 13, 53} : Finset ℕ),
      ∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → ¬ p₁ ∣ q → ¬ p₂ ∣ q → p₁ ≡ p₂ [MOD q] →
        f p₁ = f p₂ := by
  rcases eq_hudson_family_of_length_three hcm hpm hrun3 hno4 with
    ⟨q, hq_mem, ε, _, hval⟩ | ⟨ε, _, hval⟩ | hval
  · refine ⟨q, ?_, fun p₁ p₂ hp₁ hp₂ hnd₁ hnd₂ hcong ↦ ?_⟩
    · fin_cases hq_mem <;> decide
    · have hne₁ : p₁ ≠ q := fun h ↦ hnd₁ (h ▸ dvd_refl q)
      have hne₂ : p₂ ≠ q := fun h ↦ hnd₂ (h ▸ dvd_refl q)
      rw [hval p₁ hp₁, hval p₂ hp₂, ite_eq_right hne₁, ite_eq_right hne₂]
      have hmod_z : (p₁ : ℤ) % (q : ℤ) = (p₂ : ℤ) % (q : ℤ) := by
        exact_mod_cast hcong
      have hjac : jacobiSym (p₁ : ℤ) q = jacobiSym (p₂ : ℤ) q := by
        rw [jacobiSym.mod_left (p₁ : ℤ) q, jacobiSym.mod_left (p₂ : ℤ) q, hmod_z]
      rw [hjac]
  · refine ⟨4, by decide, fun p₁ p₂ hp₁ hp₂ hnd₁ hnd₂ hcong ↦ ?_⟩
    have hne₁ : p₁ ≠ 2 := fun h ↦ hnd₁ (h ▸ by decide)
    have hne₂ : p₂ ≠ 2 := fun h ↦ hnd₂ (h ▸ by decide)
    rw [hval p₁ hp₁, hval p₂ hp₂, ite_eq_right hne₁, ite_eq_right hne₂]
    have hcast : (p₁ : ZMod 4) = (p₂ : ZMod 4) := (ZMod.natCast_eq_natCast_iff p₁ p₂ 4).mpr hcong
    rw [hcast]
  · refine ⟨2, by decide, fun p₁ p₂ hp₁ hp₂ hnd₁ hnd₂ _ ↦ ?_⟩
    have hne₁ : p₁ ≠ 2 := fun h ↦ hnd₁ (h ▸ dvd_refl p₁)
    have hne₂ : p₂ ≠ 2 := fun h ↦ hnd₂ (h ▸ dvd_refl p₂)
    rw [hval p₁ hp₁, hval p₂ hp₂, ite_eq_right hne₁, ite_eq_right hne₂]

/-! ### 3. Hypothesis-sharpness counterexamples under standard Lean axioms -/

private lemma jacobiSym_nat_eq_of_pow (q : ℕ) [Fact q.Prime] (h0 : (0 : ZMod q) ≠ -1)
    (h1 : (1 : ZMod q) ≠ -1) (a : ℕ) :
    ((a : ZMod q) ^ (q / 2) = 1 → jacobiSym (a : ℤ) q = 1) ∧
    ((a : ZMod q) ^ (q / 2) = -1 → jacobiSym (a : ℤ) q = -1) := by
  have heq : ((jacobiSym (a : ℤ) q : ℤ) : ZMod q) = (a : ZMod q) ^ (q / 2) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow, Int.cast_natCast]
  refine ⟨fun hp ↦ ?_, fun hm ↦ ?_⟩
  · rw [hp] at heq
    rcases jacobiSym.trichotomy (a : ℤ) q with h | h | h
    · rw [h, Int.cast_zero] at heq; exact absurd heq zero_ne_one
    · exact h
    · rw [h, Int.cast_neg, Int.cast_one] at heq; exact absurd heq.symm h1
  · rw [hm] at heq
    rcases jacobiSym.trichotomy (a : ℤ) q with h | h | h
    · rw [h, Int.cast_zero] at heq; exact absurd heq h0
    · rw [h, Int.cast_one] at heq; exact absurd heq h1
    · exact h

private noncomputable def modThreeSign : ArithmeticFunction ℤ where
  toFun n := if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, (if p = 3 then (1 : ℤ) else jacobiSym (p : ℤ) 3) ^ n.factorization p
  map_zero' := rfl

private lemma modThreeSign_prime {p : ℕ} (hp : p.Prime) :
    modThreeSign p = if p = 3 then 1 else jacobiSym (p : ℤ) 3 := by
  simp only [modThreeSign, coe_mk, hp.ne_zero, ↓reduceIte, hp.primeFactors, Finset.prod_singleton,
    hp.factorization_self, _root_.pow_one]

private lemma isCompletelyMultiplicative_modThreeSign :
    modThreeSign.IsCompletelyMultiplicative := by
  refine IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨by simp [modThreeSign], fun {m n} hm hn ↦ ?_⟩
  simp only [modThreeSign, coe_mk, mul_ne_zero hm hn, hm, hn, ↓reduceIte,
    Nat.primeFactors_mul hm hn]
  let g : ℕ → ℤ := fun p ↦ if p = 3 then 1 else jacobiSym (p : ℤ) 3
  have hm_eq : (∏ p ∈ m.primeFactors, g p ^ m.factorization p) =
      ∏ p ∈ m.primeFactors ∪ n.primeFactors, g p ^ m.factorization p :=
    Finset.prod_subset Finset.subset_union_left fun p _ hnot ↦ by
      have h0 : m.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
      simp [h0]
  have hn_eq : (∏ p ∈ n.primeFactors, g p ^ n.factorization p) =
      ∏ p ∈ m.primeFactors ∪ n.primeFactors, g p ^ n.factorization p :=
    Finset.prod_subset Finset.subset_union_right fun p _ hnot ↦ by
      have h0 : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
      simp [h0]
  change (∏ p ∈ m.primeFactors ∪ n.primeFactors, g p ^ (m * n).factorization p) =
    (∏ p ∈ m.primeFactors, g p ^ m.factorization p) *
      ∏ p ∈ n.primeFactors, g p ^ n.factorization p
  rw [hm_eq, hn_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Nat.factorization_mul hm hn, Finsupp.add_apply, _root_.pow_add]

private lemma modThreeSign_pm_one : ∀ n : ℕ, 1 ≤ n → modThreeSign n = 1 ∨ modThreeSign n = -1 := by
  intro n hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hfac : modThreeSign n = ∏ p ∈ n.primeFactors, modThreeSign p ^ n.factorization p := by
    conv_lhs => simp only [modThreeSign, coe_mk, hn0, ↓reduceIte]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [← modThreeSign_prime (Nat.prime_of_mem_primeFactors hp)]
  rw [hfac]
  have hprime_pm : ∀ p ∈ n.primeFactors, modThreeSign p = 1 ∨ modThreeSign p = -1 := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    rw [modThreeSign_prime hprime]
    by_cases hp3 : p = 3
    · simp [hp3]
    · rw [ite_eq_right hp3]
      rcases jacobiSym.trichotomy (p : ℤ) 3 with h0 | h1 | hneg1
      · exfalso
        rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast] at h0
        have hcop : p.Coprime 3 :=
          hprime.coprime_iff_not_dvd.mpr fun hdvd ↦
            hp3 ((Nat.prime_dvd_prime_iff_eq hprime (by decide)).mp hdvd)
        exact h0 hcop.gcd_eq_one
      · exact Or.inl h1
      · exact Or.inr hneg1
  suffices ∀ S : Finset ℕ, (∀ p ∈ S, modThreeSign p = 1 ∨ modThreeSign p = -1) →
      (∏ p ∈ S, modThreeSign p ^ n.factorization p) = 1 ∨
        (∏ p ∈ S, modThreeSign p ^ n.factorization p) = -1 from
    this n.primeFactors hprime_pm
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; exact Or.inl (by simp)
  | @insert a S ha ih =>
    intro hS
    rw [Finset.prod_insert ha]
    have ha_pow : modThreeSign a ^ n.factorization a = 1 ∨
        modThreeSign a ^ n.factorization a = -1 := by
      rcases hS a (Finset.mem_insert_self a S) with h1 | h2
      · exact Or.inl (by simp [h1])
      · rcases Nat.even_or_odd (n.factorization a) with hev | hodd
        · exact Or.inl (by rw [h2]; exact hev.neg_one_pow)
        · exact Or.inr (by rw [h2]; exact hodd.neg_one_pow)
    rcases ha_pow with h1 | h1 <;>
      rcases ih (fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)) with h2 | h2 <;>
      simp [h1, h2]

private lemma modThreeSign_eq_neg_one_of_mod_three_eq_two :
    ∀ m : ℕ, 1 ≤ m → m % 3 = 2 → modThreeSign m = -1 := by
  intro m hm hm2
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hjac_prod : ∀ S : Finset ℕ,
      jacobiSym ((∏ p ∈ S, p ^ m.factorization p : ℕ) : ℤ) 3 =
        ∏ p ∈ S, jacobiSym (p : ℤ) 3 ^ m.factorization p := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul, jacobiSym.mul_left, ih,
        Nat.cast_pow, jacobiSym.pow_left]
  have hcast : modThreeSign m = jacobiSym (m : ℤ) 3 := by
    have hprod : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      Nat.prod_primeFactors_pow_factorization hm0
    simp only [modThreeSign, coe_mk, hm0, ↓reduceIte]
    conv_rhs => rw [hprod]
    rw [hjac_prod]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp3 : p ≠ 3 := fun h ↦ by
      have hdvd : 3 ∣ m := h ▸ Nat.dvd_of_mem_primeFactors hp
      omega
    rw [ite_eq_right hp3]
  rw [hcast, jacobiSym.mod_left (m : ℤ) 3]
  have hm_z : (m : ℤ) % (3 : ℕ) = ((2 : ℕ) : ℤ) := by omega
  rw [hm_z]
  exact (@jacobiSym_nat_eq_of_pow 3 ⟨by decide⟩ (by decide) (by decide) 2).2 (by decide)

/-- **Sharpness of `hrun3`**: dropping the length-$3$ attainment hypothesis invalidates
`eq_hudson_family_of_length_three` — Schur's modified Legendre function modulo $3$ is completely
multiplicative, takes values in $\{+1, -1\}$ on positive integers, and omits $+1$ runs of length
$4$, yet disagrees with all thirteen Hudson functions. -/
theorem exists_no_run_four_not_hudson_of_no_run_three :
    ∃ f : ArithmeticFunction ℤ,
      f.IsCompletelyMultiplicative ∧
      (∀ n : ℕ, 1 ≤ n → f n = 1 ∨ f n = -1) ∧
      (¬ ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 4, f (n + j) = 1) ∧
      ¬ ((∃ q ∈ ({5, 7, 11, 13, 53} : Finset ℕ), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
            ∀ p : ℕ, p.Prime → f p = if p = q then ε else jacobiSym (p : ℤ) q) ∨
          (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
            ∀ p : ℕ, p.Prime → f p = if p = 2 then ε else ZMod.χ₄ (p : ZMod 4)) ∨
          (∀ p : ℕ, p.Prime → f p = if p = 2 then -1 else 1)) := by
  refine ⟨modThreeSign, isCompletelyMultiplicative_modThreeSign, modThreeSign_pm_one, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    have hmod : (n + 1) % 3 = 2 ∨ (n + 2) % 3 = 2 ∨ (n + 3) % 3 = 2 := by omega
    rcases hmod with hm | hm | hm
    · have h1 := hn 1 (by decide)
      rw [modThreeSign_eq_neg_one_of_mod_three_eq_two (n + 1) (by omega) hm] at h1
      omega
    · have h2 := hn 2 (by decide)
      rw [modThreeSign_eq_neg_one_of_mod_three_eq_two (n + 2) (by omega) hm] at h2
      omega
    · have h3 := hn 3 (by decide)
      rw [modThreeSign_eq_neg_one_of_mod_three_eq_two (n + 3) (by omega) hm] at h3
      omega
  · have hf2 : modThreeSign 2 = -1 := by
      rw [modThreeSign_prime Nat.prime_two, ite_eq_right (by decide)]
      exact (@jacobiSym_nat_eq_of_pow 3 ⟨by decide⟩ (by decide) (by decide) 2).2 (by decide)
    have hf5 : modThreeSign 5 = -1 := by
      rw [modThreeSign_prime (by decide), ite_eq_right (by decide)]
      exact (@jacobiSym_nat_eq_of_pow 3 ⟨by decide⟩ (by decide) (by decide) 5).2 (by decide)
    have hf11 : modThreeSign 11 = -1 := by
      rw [modThreeSign_prime (by decide), ite_eq_right (by decide)]
      exact (@jacobiSym_nat_eq_of_pow 3 ⟨by decide⟩ (by decide) (by decide) 11).2 (by decide)
    have hf17 : modThreeSign 17 = -1 := by
      rw [modThreeSign_prime (by decide), ite_eq_right (by decide)]
      exact (@jacobiSym_nat_eq_of_pow 3 ⟨by decide⟩ (by decide) (by decide) 17).2 (by decide)
    rintro (⟨q, hq, ε, _, hval⟩ | ⟨ε, _, hval⟩ | hval)
    · fin_cases hq
      · have h := hval 11 (by decide)
        rw [hf11, ite_eq_right (by decide),
          (@jacobiSym_nat_eq_of_pow 5 ⟨by decide⟩ (by decide) (by decide) 11).1 (by decide)] at h
        omega
      · have h := hval 2 Nat.prime_two
        rw [hf2, ite_eq_right (by decide),
          (@jacobiSym_nat_eq_of_pow 7 ⟨by decide⟩ (by decide) (by decide) 2).1 (by decide)] at h
        omega
      · have h := hval 5 (by decide)
        rw [hf5, ite_eq_right (by decide),
          (@jacobiSym_nat_eq_of_pow 11 ⟨by decide⟩ (by decide) (by decide) 5).1 (by decide)] at h
        omega
      · have h := hval 17 (by decide)
        rw [hf17, ite_eq_right (by decide),
          (@jacobiSym_nat_eq_of_pow 13 ⟨by decide⟩ (by decide) (by decide) 17).1 (by decide)] at h
        omega
      · have h := hval 17 (by decide)
        rw [hf17, ite_eq_right (by decide),
          (@jacobiSym_nat_eq_of_pow 53 ⟨by decide⟩ (by decide) (by decide) 17).1 (by decide)] at h
        omega
    · have h := hval 5 (by decide)
      rw [hf5, ite_eq_right (by decide), show ZMod.χ₄ ((5 : ℕ) : ZMod 4) = 1 by decide] at h
      omega
    · have h := hval 5 (by decide)
      rw [hf5, ite_eq_right (by decide)] at h
      omega

/-- **Sharpness of `hno4`**: dropping the length-$4$ omission hypothesis invalidates
`eq_hudson_family_of_length_three` — the constant-$1$ indicator `(ζ : ArithmeticFunction ℤ)` is
completely multiplicative, takes values in $\{+1, -1\}$ on positive integers, and attains $+1$ on
three consecutive integers, yet disagrees with all thirteen Hudson functions. -/
theorem exists_run_three_not_hudson_of_run_four :
    ∃ f : ArithmeticFunction ℤ,
      f.IsCompletelyMultiplicative ∧
      (∀ n : ℕ, 1 ≤ n → f n = 1 ∨ f n = -1) ∧
      (∃ n : ℕ, ∀ j ∈ Finset.Icc 1 3, f (n + j) = 1) ∧
      ¬ ((∃ q ∈ ({5, 7, 11, 13, 53} : Finset ℕ), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
            ∀ p : ℕ, p.Prime → f p = if p = q then ε else jacobiSym (p : ℤ) q) ∨
          (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
            ∀ p : ℕ, p.Prime → f p = if p = 2 then ε else ZMod.χ₄ (p : ZMod 4)) ∨
          (∀ p : ℕ, p.Prime → f p = if p = 2 then -1 else 1)) := by
  refine ⟨(ζ : ArithmeticFunction ℤ), isCompletelyMultiplicative_zeta.natCast,
    fun n hn ↦ Or.inl (by simp [Nat.ne_of_gt hn]),
    ⟨0, fun j hj ↦ by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      simp [Nat.ne_of_gt hj1]⟩, ?_⟩
  have hz2 : (ζ : ArithmeticFunction ℤ) 2 = 1 := by simp
  have hz3 : (ζ : ArithmeticFunction ℤ) 3 = 1 := by simp
  rintro (⟨q, hq, ε, _, hval⟩ | ⟨ε, _, hval⟩ | hval)
  · fin_cases hq
    · have h := hval 2 Nat.prime_two
      rw [hz2, ite_eq_right (by decide),
        (@jacobiSym_nat_eq_of_pow 5 ⟨by decide⟩ (by decide) (by decide) 2).2 (by decide)] at h
      omega
    · have h := hval 3 (by decide)
      rw [hz3, ite_eq_right (by decide),
        (@jacobiSym_nat_eq_of_pow 7 ⟨by decide⟩ (by decide) (by decide) 3).2 (by decide)] at h
      omega
    · have h := hval 2 Nat.prime_two
      rw [hz2, ite_eq_right (by decide),
        (@jacobiSym_nat_eq_of_pow 11 ⟨by decide⟩ (by decide) (by decide) 2).2 (by decide)] at h
      omega
    · have h := hval 2 Nat.prime_two
      rw [hz2, ite_eq_right (by decide),
        (@jacobiSym_nat_eq_of_pow 13 ⟨by decide⟩ (by decide) (by decide) 2).2 (by decide)] at h
      omega
    · have h := hval 2 Nat.prime_two
      rw [hz2, ite_eq_right (by decide),
        (@jacobiSym_nat_eq_of_pow 53 ⟨by decide⟩ (by decide) (by decide) 2).2 (by decide)] at h
      omega
  · have h := hval 3 (by decide)
    rw [hz3, ite_eq_right (by decide), show ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 by decide] at h
    omega
  · have h := hval 2 Nat.prime_two
    rw [hz2] at h
    simp at h

end PaperLib.ArithmeticFunction
