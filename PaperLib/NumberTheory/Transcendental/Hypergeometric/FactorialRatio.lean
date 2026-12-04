/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import TauCeti.RingTheory.PowerSeries.Log

import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Wilson

/-!
# Factorial Ratio Sequences, Legendre Integrality, and Bostan's Prime Congruence

This module develops the combinatorial, $p$-adic, and modular arithmetic foundations of factorial
ratio sequences
$$
  a_n(\mathbf{c}, \mathbf{d})
  := \frac{\prod_{i = 1}^\ell (c_i n)!}{\prod_{j = 1}^\kappa (d_j n)!} \in \mathbb{Q},
$$
their generating series $F_{\mathbf{c}, \mathbf{d}}(X) = \sum_{n = 0}^\infty a_n X^n \in
\mathbb{Q}\llbracket X \rrbracket$, and their Golyshev exponential companions
$G_{\mathbf{c}, \mathbf{d}}(X) = \exp\bigl(\sum_{n = 1}^\infty a_n X^n / n\bigr) \in
1 + X \mathbb{Q}\llbracket X \rrbracket$:

1. **Multinomial bounds on multiplied factorials**: $(n!)^m \le (m n)! \le m^{m n} (n!)^m$ for
   all $m, n \in \mathbb{N}$, together with tuple-product growth estimates for
   $a_n(\mathbf{c}, \mathbf{d})$.
2. **Landau–Legendre integrality criterion**: the Landau step function
   $u_{\mathbf{c}, \mathbf{d}}(x) = \sum_i \lfloor c_i x \rfloor - \sum_j \lfloor d_j x \rfloor$,
   the finite and infinite-series $p$-adic valuation identities, $1$-periodicity in the balanced
   case $\sum_i c_i = \sum_j d_j$, and verification on binomial families $\binom{c n}{d n}$ and the
   sporadic Bober–Rodriguez-Villegas ratios $(6, 1)/(3, 2, 2)$, $(10, 1)/(5, 4, 2)$, and
   $(30, 1)/(15, 10, 6)$.
3. **Wilson's prime-block identity and Bostan's universal congruences**: for every prime $p$ and
   $m \in \mathbb{N}$, $(m p)! = m! (-p)^m (1 + p \alpha_m)$ with $\alpha_m \in \mathbb{Z}$,
   yielding $a_{n p} \equiv a_n \pmod p$ for every balanced integral factorial ratio, all primes
   $p$, and all $n \in \mathbb{N}$.

## Main definitions

* `PaperLib.FactorialRatio.prodFactorial`, `PaperLib.FactorialRatio.term`,
  `PaperLib.FactorialRatio.IsBalanced`, `PaperLib.FactorialRatio.IsIntegral`,
  `PaperLib.FactorialRatio.natRatio`, `PaperLib.FactorialRatio.series`,
  `PaperLib.FactorialRatio.golyshevCompanion`, `PaperLib.FactorialRatio.landauStep`:
  factorial ratio products and terms, balance and integrality predicates, natural quotients,
  generating series, Golyshev exponential companions, and Landau step functions.

## Main results

* `PaperLib.FactorialRatio.factorial_pow_dvd_factorial_mul`,
  `PaperLib.FactorialRatio.factorial_pow_le_factorial_mul`,
  `PaperLib.FactorialRatio.factorial_mul_le_pow_mul_factorial_pow`: multinomial divisibility and
  two-sided bounds on $(m n)!$.
* `PaperLib.FactorialRatio.exists_factorial_mul_eq`,
  `PaperLib.FactorialRatio.factorial_mul_dvd_factorial_mul`,
  `PaperLib.FactorialRatio.factorial_mul_div_zmod_eq_one`: Wilson prime-block factorial identity.
* `PaperLib.FactorialRatio.X_mul_derivative_golyshevCompanion`: first-order differential equation
  $X G'(X) = (F(X) - 1) G(X)$ for the Golyshev companion.
* `PaperLib.FactorialRatio.sum_multiplicity_factorial_sub_eq_sum_landauStep`,
  `PaperLib.FactorialRatio.sum_multiplicity_factorial_sub_eq_tsum_landauStep`,
  `PaperLib.FactorialRatio.isIntegral_iff_forall_prime_multiplicity_le`,
  `PaperLib.FactorialRatio.isIntegral_of_landauStep_nonneg_Ico`: Landau–Legendre valuation formula
  and integrality criterion.
* `PaperLib.FactorialRatio.isIntegral_binomial`, `PaperLib.FactorialRatio.isIntegral_brv_six`,
  `PaperLib.FactorialRatio.isIntegral_brv_ten`, `PaperLib.FactorialRatio.isIntegral_brv_thirty`:
  balanced integrality of binomial and Bober–Rodriguez-Villegas families.
* `PaperLib.FactorialRatio.bostan_zmod_eq`, `PaperLib.FactorialRatio.bostan_modEq`,
  `PaperLib.FactorialRatio.bostan_int_dvd_sub`,
  `PaperLib.FactorialRatio.bostan_term_sub_eq_mul_int`: Bostan's universal prime congruence
  $a_{n p} \equiv a_n \pmod p$.

## References

* F. Beukers and G. Heckman, *Monodromy for the hypergeometric function ${}_n F_{n-1}$*,
  Invent. Math. 95 (1989), no. 2, 325–354. DOI: 10.1007/BF01393900.
* F. Rodriguez-Villegas, *Integral ratios of factorials and algebraic hypergeometric functions*,
  Oberwolfach Reports 2 (2005), 1814–1816; arXiv:math/0701362.
* J. W. Bober, *Factorial ratios, hypergeometric series, and a family of step functions*,
  J. Lond. Math. Soc. (2) 79 (2009), no. 2, 422–444. DOI: 10.1112/jlms/jdn078.
* A. Bostan, *On the algebraicity of hypergeometric series and Golyshev's conjecture* (2025).
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*,
  Cambridge University Press, 1999. DOI: 10.1017/CBO9781107325937.

## Tags

factorial ratio, Landau step function, Legendre formula, Wilson theorem, Bostan congruence,
Golyshev companion
-/

public section

namespace PaperLib.FactorialRatio

open Finset
open scoped Nat

/-! ### 1. Multinomial bounds on multiplied factorials -/

section MultinomialBounds

/-- Multinomial divisibility for equal blocks: `(n!)^m ∣ (m * n)!` for all `m, n : ℕ`. -/
theorem factorial_pow_dvd_factorial_mul (m n : ℕ) : (n !) ^ m ∣ (m * n)! := by
  have hdvd := Nat.prod_factorial_dvd_factorial_sum (Finset.univ : Finset (Fin m)) (fun _ ↦ n)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_const, smul_eq_mul] using hdvd

/-- Multinomial lower bound for multiplied factorials: `(n!)^m ≤ (m * n)!` for all `m, n : ℕ`. -/
theorem factorial_pow_le_factorial_mul (m n : ℕ) : (n !) ^ m ≤ (m * n)! :=
  Nat.le_of_dvd (Nat.factorial_pos _) (factorial_pow_dvd_factorial_mul m n)

/-- Multinomial upper bound for multiplied factorials: `(m * n)! ≤ m ^ (m * n) * (n!)^m` for all
`m, n : ℕ`. -/
theorem factorial_mul_le_pow_mul_factorial_pow (m n : ℕ) :
    (m * n)! ≤ m ^ (m * n) * (n !) ^ m := by
  let k₀ : Fin m → ℕ := fun _ ↦ n
  have hk₀_mem : k₀ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) (m * n) := by
    rw [Finset.mem_piAntidiag]
    exact ⟨by simp [k₀], fun i _ ↦ Finset.mem_univ i⟩
  have hpow := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin m))
    (fun _ ↦ (1 : ℕ)) (m * n)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    one_pow, Finset.prod_const_one] at hpow
  have hmult_le : Nat.multinomial Finset.univ k₀ ≤ m ^ (m * n) := by
    rw [hpow]
    exact Finset.single_le_sum (f := fun k ↦ Nat.multinomial Finset.univ k)
      (fun _ _ ↦ Nat.zero_le _) hk₀_mem
  have hspec := Nat.multinomial_spec Finset.univ k₀
  have hsum_k₀ : ∑ i : Fin m, k₀ i = m * n := by simp [k₀]
  have hprod_k₀ : ∏ i : Fin m, (k₀ i)! = (n !) ^ m := by simp [k₀]
  rw [hsum_k₀, hprod_k₀] at hspec
  calc
    (m * n)! = (n !) ^ m * Nat.multinomial Finset.univ k₀ := hspec.symm
    _ ≤ (n !) ^ m * m ^ (m * n) := Nat.mul_le_mul_left _ hmult_le
    _ = m ^ (m * n) * (n !) ^ m := Nat.mul_comm _ _

end MultinomialBounds

/-! ### 2. Wilson's prime-block factorial identity -/

section WilsonBlock

/-- Wilson prime-block factorial identity: for every prime `p` and `m : ℕ`, there exists
`α : ℤ` such that `((m * p)! : ℤ) = (m! : ℤ) * (-p : ℤ)^m * (1 + p * α)`. -/
theorem exists_factorial_mul_eq {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∃ α : ℤ, ((m * p)! : ℤ) = (m ! : ℤ) * (-(p : ℤ)) ^ m * (1 + (p : ℤ) * α) := by
  have : Fact p.Prime := ⟨hp⟩
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨α, hα⟩ := ih
    have h1 : 1 ≤ m * p + 1 := Nat.le_add_left 1 _
    have h2 : m * p + 1 ≤ (m + 1) * p := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add_left hp.pos _
    have h3 : m * p + 1 ≤ (m + 1) * p + 1 := h2.trans (Nat.le_succ _)
    have hprod_split :
        ((m + 1) * p)! =
          (m * p)! * (∏ r ∈ Finset.Ico 1 p, (m * p + r)) * ((m + 1) * p) := by
      calc
        ((m + 1) * p)! = ∏ x ∈ Finset.Ico 1 ((m + 1) * p + 1), x :=
          (Finset.prod_Ico_id_eq_factorial ((m + 1) * p)).symm
        _ = (∏ x ∈ Finset.Ico 1 (m * p + 1), x) *
              ∏ x ∈ Finset.Ico (m * p + 1) ((m + 1) * p + 1), x :=
          (Finset.prod_Ico_consecutive id h1 h3).symm
        _ = (m * p)! * ((∏ x ∈ Finset.Ico (m * p + 1) ((m + 1) * p), x) * ((m + 1) * p)) := by
          rw [Finset.prod_Ico_id_eq_factorial, Finset.prod_Ico_succ_top h2]
        _ = (m * p)! * (∏ r ∈ Finset.Ico 1 p, (m * p + r)) * ((m + 1) * p) := by
          rw [← mul_assoc]
          congr 2
          have heq : (m + 1) * p = p + m * p := by ring
          rw [heq, Nat.add_comm (m * p) 1, ← Finset.prod_Ico_add (fun x ↦ x) 1 p (m * p)]
    have hzmod : ((∏ r ∈ Finset.Ico 1 p, (m * p + r) : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_prod]
      have hcong : ∀ r ∈ Finset.Ico 1 p, ((m * p + r : ℕ) : ZMod p) = (r : ZMod p) := by
        intro r _
        simp
      rw [Finset.prod_congr rfl hcong, ZMod.prod_Ico_one_prime p]
    have hdvd : (p : ℤ) ∣ ((∏ r ∈ Finset.Ico 1 p, (m * p + r) : ℕ) : ℤ) - (-1 : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_neg,
        Int.cast_one, hzmod, sub_self]
    obtain ⟨β, hβ⟩ := hdvd
    have hblock : ((∏ r ∈ Finset.Ico 1 p, (m * p + r) : ℕ) : ℤ) = -1 + (p : ℤ) * β := by
      linarith
    refine ⟨α - β - (p : ℤ) * α * β, ?_⟩
    have hcast : (((m + 1) * p)! : ℤ) =
        ((m * p)! : ℤ) * ((∏ r ∈ Finset.Ico 1 p, (m * p + r) : ℕ) : ℤ) *
          (((m + 1) * p : ℕ) : ℤ) := by
      exact_mod_cast hprod_split
    rw [hcast, hα, hblock]
    push_cast [Nat.factorial_succ, pow_succ]
    ring

/-- Divisibility form of the Wilson prime-block identity: for every prime `p` and `m : ℕ`,
`(m! : ℤ) * (-p : ℤ)^m ∣ ((m * p)! : ℤ)`. -/
theorem factorial_mul_dvd_factorial_mul {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (m ! : ℤ) * (-(p : ℤ)) ^ m ∣ ((m * p)! : ℤ) := by
  obtain ⟨α, hα⟩ := exists_factorial_mul_eq hp m
  exact ⟨1 + (p : ℤ) * α, hα⟩

/-- Modular quotient form of the Wilson prime-block identity: for every prime `p` and `m : ℕ`,
the exact integer quotient `(m * p)! / (m! * (-p)^m)` is congruent to `1` modulo `p`. -/
theorem factorial_mul_div_zmod_eq_one {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (((m * p)! : ℤ) / ((m ! : ℤ) * (-(p : ℤ)) ^ m) : ZMod p) = 1 := by
  obtain ⟨α, hα⟩ := exists_factorial_mul_eq hp m
  have hden : (m ! : ℤ) * (-(p : ℤ)) ^ m ≠ 0 := by
    refine mul_ne_zero (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero m)) ?_
    exact pow_ne_zero m (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hp.ne_zero))
  rw [hα, Int.mul_ediv_cancel_left _ hden]
  simp

end WilsonBlock

/-! ### 3. Factorial ratio sequences, balance, integrality, and generating series -/

section Definitions

/-- Product of factorials `∏ i, (c i * n)!` associated with a parameter tuple `c : Fin ℓ → ℕ`. -/
def prodFactorial {ℓ : ℕ} (c : Fin ℓ → ℕ) (n : ℕ) : ℕ :=
  ∏ i : Fin ℓ, (c i * n)!

/-- Definitional formula for `PaperLib.FactorialRatio.prodFactorial`. -/
theorem prodFactorial_def {ℓ : ℕ} (c : Fin ℓ → ℕ) (n : ℕ) :
    prodFactorial c n = ∏ i : Fin ℓ, (c i * n)! := by
  rw [prodFactorial]

@[simp, grind =]
theorem prodFactorial_zero {ℓ : ℕ} (c : Fin ℓ → ℕ) : prodFactorial c 0 = 1 := by
  simp [prodFactorial_def]

@[simp, grind =]
theorem prodFactorial_empty (c : Fin 0 → ℕ) (n : ℕ) : prodFactorial c n = 1 := by
  simp [prodFactorial_def]

/-- `PaperLib.FactorialRatio.prodFactorial` is strictly positive for every parameter tuple and
index. -/
theorem prodFactorial_pos {ℓ : ℕ} (c : Fin ℓ → ℕ) (n : ℕ) : 0 < prodFactorial c n :=
  Finset.prod_pos fun i _ ↦ Nat.factorial_pos (c i * n)

/-- `PaperLib.FactorialRatio.prodFactorial` is nonzero for every parameter tuple and index. -/
theorem prodFactorial_ne_zero {ℓ : ℕ} (c : Fin ℓ → ℕ) (n : ℕ) : prodFactorial c n ≠ 0 :=
  (prodFactorial_pos c n).ne'

/-- `PaperLib.FactorialRatio.prodFactorial` is invariant under permuting the parameter tuple. -/
theorem prodFactorial_comp_perm {ℓ : ℕ} (c : Fin ℓ → ℕ) (σ : Equiv.Perm (Fin ℓ)) (n : ℕ) :
    prodFactorial (c ∘ σ) n = prodFactorial c n := by
  simp only [prodFactorial_def, Function.comp_apply]
  exact Equiv.prod_comp σ (fun i ↦ (c i * n)!)

/-- The `n`-th factorial ratio `a_n(c, d) = (∏ i, (c i * n)!) / (∏ j, (d j * n)!)` in `ℚ`. -/
def term {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) (n : ℕ) : ℚ :=
  (prodFactorial c n : ℚ) / (prodFactorial d n : ℚ)

/-- Definitional formula for `PaperLib.FactorialRatio.term`. -/
theorem term_def {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) (n : ℕ) :
    term c d n = (prodFactorial c n : ℚ) / (prodFactorial d n : ℚ) := by
  rw [term]

/-- Explicit product-quotient formula for `PaperLib.FactorialRatio.term`. -/
theorem term_eq_prod_div {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) (n : ℕ) :
    term c d n = (∏ i : Fin ℓ, ((c i * n)! : ℚ)) / (∏ j : Fin κ, ((d j * n)! : ℚ)) := by
  simp [term_def, prodFactorial_def]

@[simp, grind =]
theorem term_zero {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) : term c d 0 = 1 := by
  simp [term_def]

/-- Every factorial ratio `PaperLib.FactorialRatio.term c d n` is strictly positive in `ℚ`. -/
theorem term_pos {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) (n : ℕ) : 0 < term c d n :=
  div_pos (Nat.cast_pos.mpr (prodFactorial_pos c n)) (Nat.cast_pos.mpr (prodFactorial_pos d n))

/-- Every factorial ratio `PaperLib.FactorialRatio.term c d n` is nonzero in `ℚ`. -/
theorem term_ne_zero {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) (n : ℕ) : term c d n ≠ 0 :=
  (term_pos c d n).ne'

/-- `PaperLib.FactorialRatio.term` is invariant under permuting the numerator parameters `c`. -/
theorem term_comp_perm_left {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ)
    (σ : Equiv.Perm (Fin ℓ)) (n : ℕ) :
    term (c ∘ σ) d n = term c d n := by
  simp [term_def, prodFactorial_comp_perm]

/-- `PaperLib.FactorialRatio.term` is invariant under permuting the denominator parameters `d`. -/
theorem term_comp_perm_right {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ)
    (τ : Equiv.Perm (Fin κ)) (n : ℕ) :
    term c (d ∘ τ) n = term c d n := by
  simp [term_def, prodFactorial_comp_perm]

/-- A factorial ratio parameter pair `(c, d)` is *balanced* if `∑ i, c i = ∑ j, d j`. -/
def IsBalanced {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) : Prop :=
  ∑ i : Fin ℓ, c i = ∑ j : Fin κ, d j

@[simp, grind =]
theorem isBalanced_iff {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    IsBalanced c d ↔ ∑ i : Fin ℓ, c i = ∑ j : Fin κ, d j := by
  rw [IsBalanced]

/-- Symmetry of balance: `(c, d)` is balanced if and only if `(d, c)` is balanced. -/
theorem isBalanced_symm {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    IsBalanced c d ↔ IsBalanced d c := by
  rw [isBalanced_iff, isBalanced_iff, eq_comm]

/-- `PaperLib.FactorialRatio.IsBalanced` is invariant under permuting the numerator parameters
`c`. -/
theorem isBalanced_comp_perm_left_iff {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ)
    (σ : Equiv.Perm (Fin ℓ)) :
    IsBalanced (c ∘ σ) d ↔ IsBalanced c d := by
  simp only [isBalanced_iff, Function.comp_apply, Equiv.sum_comp σ c]

/-- `PaperLib.FactorialRatio.IsBalanced` is invariant under permuting the denominator parameters
`d`. -/
theorem isBalanced_comp_perm_right_iff {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ)
    (τ : Equiv.Perm (Fin κ)) :
    IsBalanced c (d ∘ τ) ↔ IsBalanced c d := by
  simp only [isBalanced_iff, Function.comp_apply, Equiv.sum_comp τ d]

/-- A factorial ratio parameter pair `(c, d)` is *integral* if `∏ j, (d j * n)!` divides
`∏ i, (c i * n)!` in `ℕ` for every `n : ℕ`. -/
def IsIntegral {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) : Prop :=
  ∀ n : ℕ, prodFactorial d n ∣ prodFactorial c n

@[grind =]
theorem isIntegral_iff {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    IsIntegral c d ↔ ∀ n : ℕ, prodFactorial d n ∣ prodFactorial c n := by
  rw [IsIntegral]

/-- `PaperLib.FactorialRatio.IsIntegral` is invariant under permuting the numerator parameters
`c`. -/
theorem isIntegral_comp_perm_left_iff {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ)
    (σ : Equiv.Perm (Fin ℓ)) :
    IsIntegral (c ∘ σ) d ↔ IsIntegral c d := by
  simp only [isIntegral_iff, prodFactorial_comp_perm]

/-- `PaperLib.FactorialRatio.IsIntegral` is invariant under permuting the denominator parameters
`d`. -/
theorem isIntegral_comp_perm_right_iff {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ)
    (τ : Equiv.Perm (Fin κ)) :
    IsIntegral c (d ∘ τ) ↔ IsIntegral c d := by
  simp only [isIntegral_iff, prodFactorial_comp_perm]

/-- Natural-number quotient `(∏ i, (c i * n)!) / (∏ j, (d j * n)!)` (exact when
`PaperLib.FactorialRatio.IsIntegral c d` holds). -/
def natRatio {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) (n : ℕ) : ℕ :=
  prodFactorial c n / prodFactorial d n

/-- Definitional formula for `PaperLib.FactorialRatio.natRatio`. -/
theorem natRatio_def {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) (n : ℕ) :
    natRatio c d n = prodFactorial c n / prodFactorial d n := by
  rw [natRatio]

@[simp, grind =]
theorem natRatio_zero {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) : natRatio c d 0 = 1 := by
  simp [natRatio_def]

/-- When `(c, d)` is integral, `natRatio c d n * prodFactorial d n = prodFactorial c n`. -/
theorem IsIntegral.natRatio_mul_prodFactorial {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hi : IsIntegral c d) (n : ℕ) :
    natRatio c d n * prodFactorial d n = prodFactorial c n := by
  rw [natRatio_def]
  exact Nat.div_mul_cancel ((isIntegral_iff c d).mp hi n)

/-- When `(c, d)` is integral, `term c d n` equals `(natRatio c d n : ℚ)`. -/
theorem IsIntegral.term_eq_natCast {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hi : IsIntegral c d) (n : ℕ) :
    term c d n = (natRatio c d n : ℚ) := by
  rw [term_def, div_eq_iff (Nat.cast_ne_zero.mpr (prodFactorial_ne_zero d n)),
    ← Nat.cast_mul, hi.natRatio_mul_prodFactorial n]

/-- When `(c, d)` is integral, `0 < natRatio c d n` for every `n : ℕ`. -/
theorem IsIntegral.natRatio_pos {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hi : IsIntegral c d) (n : ℕ) :
    0 < natRatio c d n := by
  rw [natRatio_def]
  exact Nat.div_pos (Nat.le_of_dvd (prodFactorial_pos c n) ((isIntegral_iff c d).mp hi n))
    (prodFactorial_pos d n)

/-- Equivalence between `PaperLib.FactorialRatio.IsIntegral c d` and every `term c d n` being a
natural number cast. -/
theorem isIntegral_iff_forall_exists_natCast_eq {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    IsIntegral c d ↔ ∀ n : ℕ, ∃ m : ℕ, term c d n = (m : ℚ) := by
  constructor
  · intro hi n
    exact ⟨natRatio c d n, hi.term_eq_natCast n⟩
  · intro hm
    rw [isIntegral_iff]
    intro n
    obtain ⟨m, hmn⟩ := hm n
    rw [term_def, div_eq_iff (Nat.cast_ne_zero.mpr (prodFactorial_ne_zero d n))] at hmn
    have hnat : prodFactorial c n = prodFactorial d n * m := by
      have h1 : prodFactorial c n = m * prodFactorial d n := by exact_mod_cast hmn
      rw [h1, mul_comm]
    exact ⟨m, hnat⟩

/-- Equivalence between `PaperLib.FactorialRatio.IsIntegral c d` and every `term c d n` being an
integer cast. -/
theorem isIntegral_iff_forall_exists_intCast_eq {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    IsIntegral c d ↔ ∀ n : ℕ, ∃ m : ℤ, term c d n = (m : ℚ) := by
  rw [isIntegral_iff_forall_exists_natCast_eq]
  constructor
  · intro hm n
    obtain ⟨m, hmn⟩ := hm n
    exact ⟨m, by simpa using hmn⟩
  · intro hm n
    obtain ⟨m, hmn⟩ := hm n
    have hm_nonneg : (0 : ℚ) ≤ m := hmn ▸ (term_pos c d n).le
    have hm_int : 0 ≤ m := by exact_mod_cast hm_nonneg
    refine ⟨m.toNat, ?_⟩
    rw [hmn]
    exact_mod_cast (Int.toNat_of_nonneg hm_int).symm

/-- Equivalence between `PaperLib.FactorialRatio.IsIntegral c d` and every rational ratio
`term c d n` having denominator `1`. -/
theorem isIntegral_iff_forall_den_eq_one {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    IsIntegral c d ↔ ∀ n : ℕ, (term c d n).den = 1 := by
  rw [isIntegral_iff_forall_exists_intCast_eq]
  refine forall_congr' fun n ↦ ?_
  constructor
  · rintro ⟨m, hm⟩
    rw [hm]
    simp
  · intro hden
    exact ⟨(term c d n).num, (Rat.intCast_num_of_den_eq_one hden).symm⟩

/-- The factorial ratio generating series `F_{c, d}(X) = ∑_{n ≥ 0} a_n(c, d) X^n ∈ ℚ⟦X⟧`. -/
def series {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (term c d)

/-- Definitional formula for `PaperLib.FactorialRatio.series`. -/
theorem series_def {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    series c d = PowerSeries.mk (term c d) := by
  rw [series]

@[simp, grind =]
theorem coeff_series {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) (n : ℕ) :
    PowerSeries.coeff n (series c d) = term c d n := by
  rw [series_def, PowerSeries.coeff_mk]

@[simp, grind =]
theorem constantCoeff_series {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    PowerSeries.constantCoeff (series c d) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_series, term_zero]

/-- `PaperLib.FactorialRatio.series c d` is a unit in `ℚ⟦X⟧` because its constant term is
`1`. -/
theorem isUnit_series {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) : IsUnit (series c d) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- `PaperLib.FactorialRatio.series` is invariant under permuting the numerator parameters `c`. -/
theorem series_comp_perm_left {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ)
    (σ : Equiv.Perm (Fin ℓ)) :
    series (c ∘ σ) d = series c d := by
  ext n
  simp [term_comp_perm_left]

/-- `PaperLib.FactorialRatio.series` is invariant under permuting the denominator parameters
`d`. -/
theorem series_comp_perm_right {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ)
    (τ : Equiv.Perm (Fin κ)) :
    series c (d ∘ τ) = series c d := by
  ext n
  simp [term_comp_perm_right]

/-- The Golyshev exponential companion
`G_{c, d}(X) = exp(∑_{n ≥ 1} a_n(c, d) X^n / n) ∈ 1 + X ℚ⟦X⟧`. -/
noncomputable def golyshevCompanion {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • term c d n)

/-- Definitional formula for `PaperLib.FactorialRatio.golyshevCompanion`. -/
theorem golyshevCompanion_def {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    golyshevCompanion c d =
      (PowerSeries.exp ℚ).subst (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • term c d n) := by
  rw [golyshevCompanion]

@[simp, grind =]
theorem constantCoeff_golyshevCompanion {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    PowerSeries.constantCoeff (golyshevCompanion c d) = 1 := by
  rw [golyshevCompanion_def]
  exact PowerSeries.constantCoeff_subst_exp (by simp)

/-- `PaperLib.FactorialRatio.golyshevCompanion c d` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_golyshevCompanion {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    IsUnit (golyshevCompanion c d) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Formal logarithm of the Golyshev companion:
`logOf (golyshevCompanion c d) = ∑_{n ≥ 1} (a_n(c, d) / n) X^n`. -/
theorem logOf_golyshevCompanion {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    PowerSeries.logOf (golyshevCompanion c d) =
      PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • term c d n := by
  rw [golyshevCompanion_def]
  exact PowerSeries.logOf_subst_exp (by simp)

/-- Coefficient formula for `logOf (golyshevCompanion c d)`. -/
@[simp, grind =]
theorem coeff_logOf_golyshevCompanion {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.logOf (golyshevCompanion c d)) =
      if n = 0 then 0 else term c d n / n := by
  rw [logOf_golyshevCompanion, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, smul_eq_mul, div_eq_inv_mul]

/-- Formal logarithmic derivative of `golyshevCompanion`:
`logDeriv (golyshevCompanion c d) = ∑_{n ≥ 0} a_{n + 1}(c, d) X^n`. -/
theorem logDeriv_golyshevCompanion {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    PowerSeries.logDeriv (golyshevCompanion c d) =
      PowerSeries.mk fun n ↦ term c d (n + 1) := by
  rw [PowerSeries.logDeriv_def, logOf_golyshevCompanion, PowerSeries.derivative_mk_inv_smul]

/-- Logarithmic-derivative link to the generating series:
`X * logDeriv (golyshevCompanion c d) = series c d - 1`. -/
theorem X_mul_logDeriv_golyshevCompanion {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    PowerSeries.X * PowerSeries.logDeriv (golyshevCompanion c d) = series c d - 1 := by
  rw [logDeriv_golyshevCompanion]
  ext (_ | n)
  · simp
  · simp [PowerSeries.coeff_succ_X_mul]

/-- First-order ODE satisfied by the Golyshev companion:
`X * d⁄dX (golyshevCompanion c d) = (series c d - 1) * golyshevCompanion c d`. -/
theorem X_mul_derivative_golyshevCompanion {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    PowerSeries.X * PowerSeries.derivative (R := ℚ) (golyshevCompanion c d) =
      (series c d - 1) * golyshevCompanion c d := by
  rw [← PowerSeries.logDeriv_mul (golyshevCompanion c d) (constantCoeff_golyshevCompanion c d),
    ← mul_assoc, X_mul_logDeriv_golyshevCompanion]

end Definitions

/-! ### 4. Tuple-level multinomial growth bounds -/

section GrowthBounds

/-- Lower bound on `prodFactorial c n` in terms of `(n!)^(∑ i, c i)`. -/
theorem pow_factorial_sum_le_prodFactorial {ℓ : ℕ} (c : Fin ℓ → ℕ) (n : ℕ) :
    (n !) ^ (∑ i : Fin ℓ, c i) ≤ prodFactorial c n := by
  rw [prodFactorial_def, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ ↦ factorial_pow_le_factorial_mul (c i) n

/-- Upper bound on `prodFactorial c n` in terms of `(∏ i, c i ^ c i)^n * (n!)^(∑ i, c i)`. -/
theorem prodFactorial_le_pow_mul_factorial_pow {ℓ : ℕ} (c : Fin ℓ → ℕ) (n : ℕ) :
    prodFactorial c n ≤ (∏ i : Fin ℓ, c i ^ c i) ^ n * (n !) ^ (∑ i : Fin ℓ, c i) := by
  rw [prodFactorial_def, ← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  rw [← pow_mul]
  exact factorial_mul_le_pow_mul_factorial_pow (c i) n

/-- Lower growth bound on `PaperLib.FactorialRatio.term c d n` when `∑ j, d j ≤ ∑ i, c i`:
`(n!)^(∑ i, c i - ∑ j, d j) ≤ term c d n * (∏ j, d j ^ d j)^n` in `ℚ`. -/
theorem factorial_pow_le_term_mul {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ)
    (hsum : ∑ j : Fin κ, d j ≤ ∑ i : Fin ℓ, c i) (n : ℕ) :
    ((n ! : ℚ) ^ (∑ i : Fin ℓ, c i - ∑ j : Fin κ, d j)) ≤
      term c d n * ((∏ j : Fin κ, (d j : ℚ) ^ d j) ^ n) := by
  have hlow : (n !) ^ (∑ i : Fin ℓ, c i) ≤ prodFactorial c n :=
    pow_factorial_sum_le_prodFactorial c n
  have hup : prodFactorial d n ≤ (∏ j : Fin κ, d j ^ d j) ^ n * (n !) ^ (∑ j : Fin κ, d j) :=
    prodFactorial_le_pow_mul_factorial_pow d n
  have hq_low : ((n ! : ℚ) ^ (∑ i : Fin ℓ, c i)) ≤ (prodFactorial c n : ℚ) := by
    exact_mod_cast hlow
  have hq_up : (prodFactorial d n : ℚ) ≤
      (∏ j : Fin κ, (d j : ℚ) ^ d j) ^ n * (n ! : ℚ) ^ (∑ j : Fin κ, d j) := by
    exact_mod_cast hup
  have hden_pos : (0 : ℚ) < (prodFactorial d n : ℚ) :=
    Nat.cast_pos.mpr (prodFactorial_pos d n)
  have hsplit : (n ! : ℚ) ^ (∑ i : Fin ℓ, c i) =
      (n ! : ℚ) ^ (∑ i : Fin ℓ, c i - ∑ j : Fin κ, d j) * (n ! : ℚ) ^ (∑ j : Fin κ, d j) := by
    rw [← pow_add, Nat.sub_add_cancel hsum]
  rw [term_def, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  calc
    (n ! : ℚ) ^ (∑ i : Fin ℓ, c i - ∑ j : Fin κ, d j) * (prodFactorial d n : ℚ)
      ≤ (n ! : ℚ) ^ (∑ i : Fin ℓ, c i - ∑ j : Fin κ, d j) *
          ((∏ j : Fin κ, (d j : ℚ) ^ d j) ^ n * (n ! : ℚ) ^ (∑ j : Fin κ, d j)) :=
        mul_le_mul_of_nonneg_left hq_up (by positivity)
    _ = (n ! : ℚ) ^ (∑ i : Fin ℓ, c i) * (∏ j : Fin κ, (d j : ℚ) ^ d j) ^ n := by
        rw [hsplit]
        ring
    _ ≤ (prodFactorial c n : ℚ) * (∏ j : Fin κ, (d j : ℚ) ^ d j) ^ n :=
        mul_le_mul_of_nonneg_right hq_low (by positivity)

/-- Upper growth bound on `PaperLib.FactorialRatio.term c d n` when `∑ i, c i ≤ ∑ j, d j`:
`term c d n * (n!)^(∑ j, d j - ∑ i, c i) ≤ (∏ i, c i ^ c i)^n` in `ℚ`. -/
theorem term_mul_factorial_pow_le {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ)
    (hsum : ∑ i : Fin ℓ, c i ≤ ∑ j : Fin κ, d j) (n : ℕ) :
    term c d n * ((n ! : ℚ) ^ (∑ j : Fin κ, d j - ∑ i : Fin ℓ, c i)) ≤
      (∏ i : Fin ℓ, (c i : ℚ) ^ c i) ^ n := by
  have hup : prodFactorial c n ≤ (∏ i : Fin ℓ, c i ^ c i) ^ n * (n !) ^ (∑ i : Fin ℓ, c i) :=
    prodFactorial_le_pow_mul_factorial_pow c n
  have hlow : (n !) ^ (∑ j : Fin κ, d j) ≤ prodFactorial d n :=
    pow_factorial_sum_le_prodFactorial d n
  have hq_up : (prodFactorial c n : ℚ) ≤
      (∏ i : Fin ℓ, (c i : ℚ) ^ c i) ^ n * (n ! : ℚ) ^ (∑ i : Fin ℓ, c i) := by
    exact_mod_cast hup
  have hq_low : ((n ! : ℚ) ^ (∑ j : Fin κ, d j)) ≤ (prodFactorial d n : ℚ) := by
    exact_mod_cast hlow
  have hden_pos : (0 : ℚ) < (prodFactorial d n : ℚ) :=
    Nat.cast_pos.mpr (prodFactorial_pos d n)
  have hsplit : (n ! : ℚ) ^ (∑ j : Fin κ, d j) =
      (n ! : ℚ) ^ (∑ j : Fin κ, d j - ∑ i : Fin ℓ, c i) * (n ! : ℚ) ^ (∑ i : Fin ℓ, c i) := by
    rw [← pow_add, Nat.sub_add_cancel hsum]
  rw [term_def, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  calc
    (prodFactorial c n : ℚ) * (n ! : ℚ) ^ (∑ j : Fin κ, d j - ∑ i : Fin ℓ, c i)
      ≤ ((∏ i : Fin ℓ, (c i : ℚ) ^ c i) ^ n * (n ! : ℚ) ^ (∑ i : Fin ℓ, c i)) *
          (n ! : ℚ) ^ (∑ j : Fin κ, d j - ∑ i : Fin ℓ, c i) :=
        mul_le_mul_of_nonneg_right hq_up (by positivity)
    _ = (∏ i : Fin ℓ, (c i : ℚ) ^ c i) ^ n * (n ! : ℚ) ^ (∑ j : Fin κ, d j) := by
        rw [hsplit]
        ring
    _ ≤ (∏ i : Fin ℓ, (c i : ℚ) ^ c i) ^ n * (prodFactorial d n : ℚ) :=
        mul_le_mul_of_nonneg_left hq_low (by positivity)

end GrowthBounds

/-! ### 5. Landau–Legendre integrality criterion and periodicity -/

section LandauLegendre

/-- The Landau step function
`u_{c, d}(x) = ∑ i, ⌊c i * x⌋ - ∑ j, ⌊d j * x⌋ : ℤ` on `ℝ`. -/
noncomputable def landauStep {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) (x : ℝ) : ℤ :=
  (∑ i : Fin ℓ, ⌊(c i : ℝ) * x⌋) - ∑ j : Fin κ, ⌊(d j : ℝ) * x⌋

/-- Definitional formula for `PaperLib.FactorialRatio.landauStep`. -/
theorem landauStep_def {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) (x : ℝ) :
    landauStep c d x = (∑ i : Fin ℓ, ⌊(c i : ℝ) * x⌋) - ∑ j : Fin κ, ⌊(d j : ℝ) * x⌋ := by
  rw [landauStep]

@[simp, grind =]
theorem landauStep_zero {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    landauStep c d 0 = 0 := by
  simp [landauStep_def]

/-- `PaperLib.FactorialRatio.landauStep` is invariant under permuting the numerator parameters
`c`. -/
theorem landauStep_comp_perm_left {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ)
    (σ : Equiv.Perm (Fin ℓ)) (x : ℝ) :
    landauStep (c ∘ σ) d x = landauStep c d x := by
  simp only [landauStep_def, Function.comp_apply, Equiv.sum_comp σ (fun i ↦ ⌊(c i : ℝ) * x⌋)]

/-- `PaperLib.FactorialRatio.landauStep` is invariant under permuting the denominator parameters
`d`. -/
theorem landauStep_comp_perm_right {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ)
    (τ : Equiv.Perm (Fin κ)) (x : ℝ) :
    landauStep c (d ∘ τ) x = landauStep c d x := by
  simp only [landauStep_def, Function.comp_apply, Equiv.sum_comp τ (fun j ↦ ⌊(d j : ℝ) * x⌋)]

/-- Exact natural-division evaluation of `landauStep` at rational points `n / m`:
`landauStep c d (n / m) = ∑ i, (c i * n / m : ℤ) - ∑ j, (d j * n / m : ℤ)`. -/
theorem landauStep_natCast_div {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) (n m : ℕ) :
    landauStep c d ((n : ℝ) / (m : ℝ)) =
      (∑ i : Fin ℓ, ((c i * n / m : ℕ) : ℤ)) - ∑ j : Fin κ, ((d j * n / m : ℕ) : ℤ) := by
  have hterm : ∀ r : ℕ, ⌊(r : ℝ) * ((n : ℝ) / (m : ℝ))⌋ = ((r * n / m : ℕ) : ℤ) := by
    intro r
    rw [← mul_div_assoc, ← Nat.cast_mul, Int.floor_div_natCast, Int.floor_natCast,
      ← Int.natCast_div]
  simp [landauStep_def, hterm]

/-- Integer-shift formula for `landauStep`:
`landauStep c d (x + z) = landauStep c d x + ((∑ i, (c i : ℤ)) - ∑ j, (d j : ℤ)) * z`. -/
theorem landauStep_add_intCast {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) (x : ℝ) (z : ℤ) :
    landauStep c d (x + z) =
      landauStep c d x + ((∑ i : Fin ℓ, (c i : ℤ)) - ∑ j : Fin κ, (d j : ℤ)) * z := by
  have hterm : ∀ r : ℕ, ⌊(r : ℝ) * (x + z)⌋ = ⌊(r : ℝ) * x⌋ + (r : ℤ) * z := by
    intro r
    have heq : (r : ℝ) * (x + z) = (r : ℝ) * x + (((r : ℤ) * z : ℤ) : ℝ) := by
      push_cast
      ring
    rw [heq, Int.floor_add_intCast]
  simp only [landauStep_def, hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- When `(c, d)` is balanced, `landauStep c d` is invariant under integer shifts `x ↦ x + z`. -/
theorem IsBalanced.landauStep_add_intCast {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hb : IsBalanced c d) (x : ℝ) (z : ℤ) :
    landauStep c d (x + z) = landauStep c d x := by
  rw [PaperLib.FactorialRatio.landauStep_add_intCast]
  have hbal : (∑ i : Fin ℓ, (c i : ℤ)) = ∑ j : Fin κ, (d j : ℤ) := by
    exact_mod_cast hb
  rw [hbal, sub_self, zero_mul, add_zero]

/-- When `(c, d)` is balanced, `landauStep c d` is `1`-periodic:
`landauStep c d (x + 1) = landauStep c d x` for all `x : ℝ`. -/
theorem IsBalanced.landauStep_add_one {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hb : IsBalanced c d) (x : ℝ) :
    landauStep c d (x + 1) = landauStep c d x := by
  simpa using hb.landauStep_add_intCast x 1

/-- When `(c, d)` is balanced, `landauStep c d x = landauStep c d (Int.fract x)` for all
`x : ℝ`. -/
theorem IsBalanced.landauStep_eq_fract {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hb : IsBalanced c d) (x : ℝ) :
    landauStep c d x = landauStep c d (Int.fract x) := by
  conv_lhs => rw [← Int.floor_add_fract x, add_comm]
  exact hb.landauStep_add_intCast (Int.fract x) ⌊x⌋

/-- Finite-sum Legendre identity for factorial ratios: for any prime `p`, index `n : ℕ`, and
bound `b` exceeding `Nat.log p (c i * n)` and `Nat.log p (d j * n)` for all `i, j`,
`∑ i, v_p((c i * n)!) - ∑ j, v_p((d j * n)!) = ∑ k ∈ Ico 1 b, landauStep c d (n / p^k)`. -/
theorem sum_multiplicity_factorial_sub_eq_sum_landauStep {ℓ κ : ℕ} (c : Fin ℓ → ℕ)
    (d : Fin κ → ℕ) {p : ℕ} (hp : p.Prime) (n b : ℕ)
    (hc : ∀ i : Fin ℓ, Nat.log p (c i * n) < b)
    (hd : ∀ j : Fin κ, Nat.log p (d j * n) < b) :
    (∑ i : Fin ℓ, (multiplicity p (c i * n)! : ℤ)) -
        ∑ j : Fin κ, (multiplicity p (d j * n)! : ℤ) =
      ∑ k ∈ Finset.Ico 1 b, landauStep c d ((n : ℝ) / (p : ℝ) ^ k) := by
  have hmul : ∀ r : ℕ, Nat.log p (r * n) < b →
      (multiplicity p (r * n)! : ℤ) =
        ∑ k ∈ Finset.Ico 1 b, ((r * n / p ^ k : ℕ) : ℤ) := by
    intro r hr
    have hnat : multiplicity p (r * n)! = ∑ k ∈ Finset.Ico 1 b, (r * n) / p ^ k :=
      multiplicity_eq_of_emultiplicity_eq_some (hp.emultiplicity_factorial hr)
    rw [hnat]
    push_cast
    rfl
  have hc_sum : (∑ i : Fin ℓ, (multiplicity p (c i * n)! : ℤ)) =
      ∑ k ∈ Finset.Ico 1 b, ∑ i : Fin ℓ, ((c i * n / p ^ k : ℕ) : ℤ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hmul (c i) (hc i)]
    exact Finset.sum_comm
  have hd_sum : (∑ j : Fin κ, (multiplicity p (d j * n)! : ℤ)) =
      ∑ k ∈ Finset.Ico 1 b, ∑ j : Fin κ, ((d j * n / p ^ k : ℕ) : ℤ) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hmul (d j) (hd j)]
    exact Finset.sum_comm
  rw [hc_sum, hd_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcast : ((n : ℝ) / (p : ℝ) ^ k) = ((n : ℝ) / ((p ^ k : ℕ) : ℝ)) := by
    push_cast
    rfl
  rw [hcast, landauStep_natCast_div]

private lemma exists_log_lt_bound {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) (p n : ℕ) :
    ∃ b : ℕ, 1 ≤ b ∧ (∀ i : Fin ℓ, Nat.log p (c i * n) < b) ∧
      (∀ j : Fin κ, Nat.log p (d j * n) < b) := by
  let b := 1 + Finset.univ.sup (fun i : Fin ℓ ↦ Nat.log p (c i * n)) +
    Finset.univ.sup (fun j : Fin κ ↦ Nat.log p (d j * n))
  refine ⟨b, by omega, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hle : Nat.log p (c i * n) ≤
        Finset.univ.sup (fun i : Fin ℓ ↦ Nat.log p (c i * n)) :=
      Finset.le_sup (f := fun i : Fin ℓ ↦ Nat.log p (c i * n)) (Finset.mem_univ i)
    omega
  · have hle : Nat.log p (d j * n) ≤
        Finset.univ.sup (fun j : Fin κ ↦ Nat.log p (d j * n)) :=
      Finset.le_sup (f := fun j : Fin κ ↦ Nat.log p (d j * n)) (Finset.mem_univ j)
    omega

private lemma lt_pow_of_log_lt {p y x : ℕ} (hp : 1 < p) (h : Nat.log p y < x) : y < p ^ x := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact pow_pos (by omega) x
  · exact (Nat.log_lt_iff_lt_pow hp hy).mp h

private lemma log_lt_of_lt_pow {p y x : ℕ} (hp : 1 < p) (hx : 0 < x) (h : y < p ^ x) :
    Nat.log p y < x := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa using hx
  · exact (Nat.log_lt_iff_lt_pow hp hy).mpr h

/-- Infinite-series Legendre identity for factorial ratios: for every prime `p` and `n : ℕ`,
`∑ i, v_p((c i * n)!) - ∑ j, v_p((d j * n)!) = ∑' k : ℕ, landauStep c d (n / p^(k + 1))`. -/
theorem sum_multiplicity_factorial_sub_eq_tsum_landauStep {ℓ κ : ℕ} (c : Fin ℓ → ℕ)
    (d : Fin κ → ℕ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (∑ i : Fin ℓ, (multiplicity p (c i * n)! : ℤ)) -
        ∑ j : Fin κ, (multiplicity p (d j * n)! : ℤ) =
      ∑' k : ℕ, landauStep c d ((n : ℝ) / (p : ℝ) ^ (k + 1)) := by
  obtain ⟨b, hb1, hc, hd⟩ := exists_log_lt_bound c d p n
  rw [sum_multiplicity_factorial_sub_eq_sum_landauStep c d hp n b hc hd]
  have hvan : ∀ k ∉ Finset.range (b - 1),
      landauStep c d ((n : ℝ) / (p : ℝ) ^ (k + 1)) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hkb : b ≤ k + 1 := by omega
    have hdiv_zero : ∀ r : ℕ, Nat.log p (r * n) < b → r * n / p ^ (k + 1) = 0 := by
      intro r hr
      exact Nat.div_eq_of_lt (lt_pow_of_log_lt hp.one_lt (lt_of_lt_of_le hr hkb))
    have hcast : (n : ℝ) / (p : ℝ) ^ (k + 1) = (n : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hcast, landauStep_natCast_div]
    have hs1 : ∑ i : Fin ℓ, ((c i * n / p ^ (k + 1) : ℕ) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hdiv_zero (c i) (hc i)]
      rfl
    have hs2 : ∑ j : Fin κ, ((d j * n / p ^ (k + 1) : ℕ) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hdiv_zero (d j) (hd j)]
      rfl
    rw [hs1, hs2, sub_zero]
  rw [tsum_eq_sum hvan]
  let f : ℕ ↪ ℕ := ⟨(· + 1), fun _ _ h ↦ Nat.add_right_cancel h⟩
  have hbij : Finset.Ico 1 b = (Finset.range (b - 1)).map f := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨hm1, hmb⟩
      refine ⟨m - 1, by omega, ?_⟩
      change (m - 1) + 1 = m
      omega
    · rintro ⟨k, hk, rfl⟩
      change 1 ≤ k + 1 ∧ k + 1 < b
      omega
  rw [hbij, Finset.sum_map]
  rfl

/-- Single-term simplification of the Legendre identity when `c i * n < p^2` and `d j * n < p^2`
for all `i, j`: `∑ i, v_p((c i * n)!) - ∑ j, v_p((d j * n)!) = landauStep c d (n / p)`. -/
theorem sum_multiplicity_factorial_sub_eq_landauStep_div {ℓ κ : ℕ} (c : Fin ℓ → ℕ)
    (d : Fin κ → ℕ) {p : ℕ} (hp : p.Prime) (n : ℕ)
    (hc : ∀ i : Fin ℓ, c i * n < p ^ 2)
    (hd : ∀ j : Fin κ, d j * n < p ^ 2) :
    (∑ i : Fin ℓ, (multiplicity p (c i * n)! : ℤ)) -
        ∑ j : Fin κ, (multiplicity p (d j * n)! : ℤ) =
      landauStep c d ((n : ℝ) / (p : ℝ)) := by
  have hlogc : ∀ i : Fin ℓ, Nat.log p (c i * n) < 2 := fun i ↦
    log_lt_of_lt_pow hp.one_lt (by decide) (hc i)
  have hlogd : ∀ j : Fin κ, Nat.log p (d j * n) < 2 := fun j ↦
    log_lt_of_lt_pow hp.one_lt (by decide) (hd j)
  rw [sum_multiplicity_factorial_sub_eq_sum_landauStep c d hp n 2 hlogc hlogd]
  have hico : Finset.Ico 1 2 = {1} := rfl
  simp [hico]

/-- Prime-valuation characterization of `PaperLib.FactorialRatio.IsIntegral`: `(c, d)` is integral
if and only if `∑ j, v_p((d j * n)!) ≤ ∑ i, v_p((c i * n)!)` for all primes `p` and all
`n : ℕ`. -/
theorem isIntegral_iff_forall_prime_multiplicity_le {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    IsIntegral c d ↔
      ∀ p : ℕ, p.Prime → ∀ n : ℕ,
        ∑ j : Fin κ, multiplicity p (d j * n)! ≤ ∑ i : Fin ℓ, multiplicity p (c i * n)! := by
  constructor
  · intro hi p hp n
    have hdvd := hi n
    have hle := (Nat.factorization_le_iff_dvd (prodFactorial_ne_zero d n)
      (prodFactorial_ne_zero c n)).mpr hdvd p
    rw [prodFactorial_def, prodFactorial_def,
      Nat.factorization_prod_apply fun i _ ↦ Nat.factorial_ne_zero _,
      Nat.factorization_prod_apply fun j _ ↦ Nat.factorial_ne_zero _] at hle
    simpa only [← Nat.multiplicity_eq_factorization hp] using hle
  · intro hval n
    rw [← Nat.factorization_le_iff_dvd (prodFactorial_ne_zero d n) (prodFactorial_ne_zero c n)]
    intro p
    by_cases hp : p.Prime
    · rw [prodFactorial_def, prodFactorial_def,
        Nat.factorization_prod_apply fun i _ ↦ Nat.factorial_ne_zero _,
        Nat.factorization_prod_apply fun j _ ↦ Nat.factorial_ne_zero _]
      simpa only [← Nat.multiplicity_eq_factorization hp] using hval p hp n
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Sufficient condition for integrality via the Landau step function on `[0, ∞)`: if
`0 ≤ landauStep c d x` for all `x ≥ 0`, then `(c, d)` is integral. -/
theorem isIntegral_of_landauStep_nonneg {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (h : ∀ x : ℝ, 0 ≤ x → 0 ≤ landauStep c d x) :
    IsIntegral c d := by
  rw [isIntegral_iff_forall_prime_multiplicity_le]
  intro p hp n
  obtain ⟨b, _, hc, hd⟩ := exists_log_lt_bound c d p n
  have hsum := sum_multiplicity_factorial_sub_eq_sum_landauStep c d hp n b hc hd
  have hnonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 b, landauStep c d ((n : ℝ) / (p : ℝ) ^ k) :=
    Finset.sum_nonneg fun k _ ↦ h _ (by positivity)
  rw [← hsum, sub_nonneg] at hnonneg
  exact_mod_cast hnonneg

/-- Balanced Landau criterion on `[0, 1)`: if `(c, d)` is balanced and `0 ≤ landauStep c d x`
for all `x ∈ [0, 1)`, then `(c, d)` is integral. -/
theorem isIntegral_of_landauStep_nonneg_Ico {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hb : IsBalanced c d) (h : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ landauStep c d x) :
    IsIntegral c d := by
  refine isIntegral_of_landauStep_nonneg fun x _ ↦ ?_
  rw [hb.landauStep_eq_fract]
  exact h (Int.fract x) ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩

end LandauLegendre

/-! ### 6. Binomial and Bober–Rodriguez-Villegas balanced integral families -/

section Examples

private lemma floor_natCast_mul_eq_div_of_dvd {M r k : ℕ} {x : ℝ} (hM : 0 < M) (hr : 1 ≤ r)
    (hrM : r ∣ M) (hk1 : (k : ℝ) ≤ (M : ℝ) * x) (hk2 : (M : ℝ) * x < ((k + 1 : ℕ) : ℝ)) :
    ⌊(r : ℝ) * x⌋ = ((k / (M / r) : ℕ) : ℤ) := by
  obtain ⟨q, hM_eq⟩ := hrM
  have hq : 0 < q := by
    rcases q with _ | q
    · simp only [mul_zero] at hM_eq
      omega
    · exact Nat.succ_pos q
  have hq_eq : M / r = q := by
    rw [hM_eq, Nat.mul_div_right q hr]
  rw [hq_eq, Int.floor_eq_iff]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h1_nat : M * (k / q) ≤ r * k := by
    rw [hM_eq, mul_assoc]
    exact Nat.mul_le_mul_left r (Nat.mul_div_le k q)
  have h2_nat : r * (k + 1) ≤ M * (k / q + 1) := by
    rw [hM_eq, mul_assoc]
    exact Nat.mul_le_mul_left r (Nat.lt_mul_div_succ k hq)
  have h1_real : (M : ℝ) * ((k / q : ℕ) : ℝ) ≤ (M : ℝ) * ((r : ℝ) * x) := by
    calc
      (M : ℝ) * ((k / q : ℕ) : ℝ) = ((M * (k / q) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((r * k : ℕ) : ℝ) := by exact_mod_cast h1_nat
      _ = (r : ℝ) * (k : ℝ) := by push_cast; rfl
      _ ≤ (r : ℝ) * ((M : ℝ) * x) := mul_le_mul_of_nonneg_left hk1 (by positivity)
      _ = (M : ℝ) * ((r : ℝ) * x) := by ring
  have h2_real : (M : ℝ) * ((r : ℝ) * x) < (M : ℝ) * (((k / q + 1 : ℕ) : ℝ)) := by
    calc
      (M : ℝ) * ((r : ℝ) * x) = (r : ℝ) * ((M : ℝ) * x) := by ring
      _ < (r : ℝ) * ((k + 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_left hk2 (by exact_mod_cast hr)
      _ = ((r * (k + 1) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((M * (k / q + 1) : ℕ) : ℝ) := by exact_mod_cast h2_nat
      _ = (M : ℝ) * (((k / q + 1 : ℕ) : ℝ)) := by push_cast; rfl
  constructor
  · exact le_of_mul_le_mul_left h1_real hM_pos
  · have hlt := lt_of_mul_lt_mul_left h2_real hM_pos.le
    push_cast at hlt ⊢
    exact hlt

private lemma landauStep_nonneg_Ico_of_dvd {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ)
    {M : ℕ} (hM : 0 < M)
    (hc1 : ∀ i : Fin ℓ, 1 ≤ c i) (hcM : ∀ i : Fin ℓ, c i ∣ M)
    (hd1 : ∀ j : Fin κ, 1 ≤ d j) (hdM : ∀ j : Fin κ, d j ∣ M)
    (hgrid : ∀ k ∈ Finset.range M,
      ∑ j : Fin κ, k / (M / d j) ≤ ∑ i : Fin ℓ, k / (M / c i)) :
    ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ landauStep c d x := by
  intro x hx
  set z := ⌊(M : ℝ) * x⌋
  have hz_nonneg : 0 ≤ z := Int.floor_nonneg.mpr (mul_nonneg (by positivity) hx.1)
  have hk_lt : z.toNat < M := by
    have hlt : (z : ℝ) < (M : ℝ) := by
      calc
        (z : ℝ) ≤ (M : ℝ) * x := Int.floor_le _
        _ < (M : ℝ) * 1 := mul_lt_mul_of_pos_left hx.2 (by exact_mod_cast hM)
        _ = (M : ℝ) := mul_one _
    have hz_lt : z < (M : ℤ) := by exact_mod_cast hlt
    omega
  have hk_eq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz_nonneg
  have hk_eq_real : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast hk_eq
  have hk1 : (z.toNat : ℝ) ≤ (M : ℝ) * x := by
    rw [hk_eq_real]
    exact Int.floor_le ((M : ℝ) * x)
  have hk2 : (M : ℝ) * x < ((z.toNat + 1 : ℕ) : ℝ) := by
    push_cast
    rw [hk_eq_real]
    exact Int.lt_floor_add_one ((M : ℝ) * x)
  have hlandau :
      landauStep c d x =
        (∑ i : Fin ℓ, ((z.toNat / (M / c i) : ℕ) : ℤ)) -
          ∑ j : Fin κ, ((z.toNat / (M / d j) : ℕ) : ℤ) := by
    rw [landauStep_def]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦
        floor_natCast_mul_eq_div_of_dvd hM (hc1 i) (hcM i) hk1 hk2
    · refine Finset.sum_congr rfl fun j _ ↦
        floor_natCast_mul_eq_div_of_dvd hM (hd1 j) (hdM j) hk1 hk2
  rw [hlandau]
  have hle : ∑ j : Fin κ, z.toNat / (M / d j) ≤ ∑ i : Fin ℓ, z.toNat / (M / c i) :=
    hgrid z.toNat (Finset.mem_range.mpr hk_lt)
  have hle_int : (∑ j : Fin κ, ((z.toNat / (M / d j) : ℕ) : ℤ)) ≤
      ∑ i : Fin ℓ, ((z.toNat / (M / c i) : ℕ) : ℤ) := by
    exact_mod_cast hle
  omega

/-- For `b ≤ a`, the binomial parameter pair `(![a], ![b, a - b])` has nonnegative Landau step
function everywhere on `ℝ`. -/
theorem landauStep_nonneg_binomial {a b : ℕ} (hab : b ≤ a) (x : ℝ) :
    0 ≤ landauStep ![a] ![b, a - b] x := by
  rw [landauStep_def, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hadd : (b : ℝ) * x + ((a - b : ℕ) : ℝ) * x = (a : ℝ) * x := by
    rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hab]
  have hfloor := Int.le_floor_add ((b : ℝ) * x) (((a - b : ℕ) : ℝ) * x)
  rw [hadd] at hfloor
  omega

/-- For `b ≤ a`, the binomial parameter pair `(![a], ![b, a - b])` is balanced. -/
theorem isBalanced_binomial {a b : ℕ} (hab : b ≤ a) :
    IsBalanced ![a] ![b, a - b] := by
  rw [isBalanced_iff, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact (Nat.add_sub_cancel' hab).symm

/-- For `b ≤ a`, the binomial parameter pair `(![a], ![b, a - b])` is integral. -/
theorem isIntegral_binomial {a b : ℕ} (hab : b ≤ a) :
    IsIntegral ![a] ![b, a - b] :=
  isIntegral_of_landauStep_nonneg fun x _ ↦ landauStep_nonneg_binomial hab x

/-- For `b ≤ a`, the `n`-th factorial ratio of `(![a], ![b, a - b])` is `((a * n).choose (b * n))`.
-/
theorem term_binomial {a b : ℕ} (hab : b ≤ a) (n : ℕ) :
    term ![a] ![b, a - b] n = (((a * n).choose (b * n) : ℕ) : ℚ) := by
  rw [term_eq_prod_div, Fin.prod_univ_one, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hle : b * n ≤ a * n := Nat.mul_le_mul_right n hab
  have hsub : (a - b) * n = a * n - b * n := Nat.sub_mul a b n
  have hmul : (a * n).choose (b * n) * ((b * n)! * ((a - b) * n)!) = (a * n)! := by
    rw [hsub, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial hle]
  have hden : (((b * n)! : ℚ) * (((a - b) * n)! : ℚ)) ≠ 0 := by positivity
  rw [div_eq_iff hden]
  exact_mod_cast hmul.symm

/-- The sporadic Bober–Rodriguez-Villegas tuple `(6, 1) / (3, 2, 2)` has nonnegative Landau step
function on `[0, 1)`. -/
theorem landauStep_nonneg_brv_six :
    ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ landauStep ![6, 1] ![3, 2, 2] x :=
  landauStep_nonneg_Ico_of_dvd ![6, 1] ![3, 2, 2] (M := 6) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The sporadic Bober–Rodriguez-Villegas tuple `(6, 1) / (3, 2, 2)` is balanced. -/
theorem isBalanced_brv_six : IsBalanced ![6, 1] ![3, 2, 2] := by
  rw [isBalanced_iff]
  decide

/-- The sporadic Bober–Rodriguez-Villegas tuple `(6, 1) / (3, 2, 2)` is integral. -/
theorem isIntegral_brv_six : IsIntegral ![6, 1] ![3, 2, 2] :=
  isIntegral_of_landauStep_nonneg_Ico isBalanced_brv_six landauStep_nonneg_brv_six

/-- Explicit factorial ratio evaluation for `(6, 1) / (3, 2, 2)`. -/
theorem term_brv_six (n : ℕ) :
    term ![6, 1] ![3, 2, 2] n =
      (((6 * n)! : ℚ) * (n ! : ℚ)) / (((3 * n)! : ℚ) * ((2 * n)! : ℚ) ^ 2) := by
  rw [term_eq_prod_div, Fin.prod_univ_two, Fin.prod_univ_three]
  change ((((6 * n)! : ℚ) * ((1 * n)! : ℚ)) /
      (((3 * n)! : ℚ) * ((2 * n)! : ℚ) * ((2 * n)! : ℚ))) = _
  rw [one_mul]
  ring

/-- The sporadic Bober–Rodriguez-Villegas tuple `(10, 1) / (5, 4, 2)` has nonnegative Landau step
function on `[0, 1)`. -/
theorem landauStep_nonneg_brv_ten :
    ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ landauStep ![10, 1] ![5, 4, 2] x :=
  landauStep_nonneg_Ico_of_dvd ![10, 1] ![5, 4, 2] (M := 20) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The sporadic Bober–Rodriguez-Villegas tuple `(10, 1) / (5, 4, 2)` is balanced. -/
theorem isBalanced_brv_ten : IsBalanced ![10, 1] ![5, 4, 2] := by
  rw [isBalanced_iff]
  decide

/-- The sporadic Bober–Rodriguez-Villegas tuple `(10, 1) / (5, 4, 2)` is integral. -/
theorem isIntegral_brv_ten : IsIntegral ![10, 1] ![5, 4, 2] :=
  isIntegral_of_landauStep_nonneg_Ico isBalanced_brv_ten landauStep_nonneg_brv_ten

/-- Explicit factorial ratio evaluation for `(10, 1) / (5, 4, 2)`. -/
theorem term_brv_ten (n : ℕ) :
    term ![10, 1] ![5, 4, 2] n =
      (((10 * n)! : ℚ) * (n ! : ℚ)) / (((5 * n)! : ℚ) * ((4 * n)! : ℚ) * ((2 * n)! : ℚ)) := by
  rw [term_eq_prod_div, Fin.prod_univ_two, Fin.prod_univ_three]
  change ((((10 * n)! : ℚ) * ((1 * n)! : ℚ)) /
      (((5 * n)! : ℚ) * ((4 * n)! : ℚ) * ((2 * n)! : ℚ))) = _
  rw [one_mul]

/-- The sporadic Bober–Rodriguez-Villegas tuple `(30, 1) / (15, 10, 6)` has nonnegative Landau step
function on `[0, 1)`. -/
theorem landauStep_nonneg_brv_thirty :
    ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ landauStep ![30, 1] ![15, 10, 6] x :=
  landauStep_nonneg_Ico_of_dvd ![30, 1] ![15, 10, 6] (M := 30) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The sporadic Bober–Rodriguez-Villegas tuple `(30, 1) / (15, 10, 6)` is balanced. -/
theorem isBalanced_brv_thirty : IsBalanced ![30, 1] ![15, 10, 6] := by
  rw [isBalanced_iff]
  decide

/-- The sporadic Bober–Rodriguez-Villegas tuple `(30, 1) / (15, 10, 6)` is integral. -/
theorem isIntegral_brv_thirty : IsIntegral ![30, 1] ![15, 10, 6] :=
  isIntegral_of_landauStep_nonneg_Ico isBalanced_brv_thirty landauStep_nonneg_brv_thirty

/-- Explicit factorial ratio evaluation for `(30, 1) / (15, 10, 6)`. -/
theorem term_brv_thirty (n : ℕ) :
    term ![30, 1] ![15, 10, 6] n =
      (((30 * n)! : ℚ) * (n ! : ℚ)) / (((15 * n)! : ℚ) * ((10 * n)! : ℚ) * ((6 * n)! : ℚ)) := by
  rw [term_eq_prod_div, Fin.prod_univ_two, Fin.prod_univ_three]
  change ((((30 * n)! : ℚ) * ((1 * n)! : ℚ)) /
      (((15 * n)! : ℚ) * ((10 * n)! : ℚ) * ((6 * n)! : ℚ))) = _
  rw [one_mul]

end Examples

/-! ### 7. Bostan's universal prime congruence -/

section Bostan

private lemma prodFactorial_mul_prime_eq {ℓ : ℕ} (c : Fin ℓ → ℕ) {p : ℕ} (hp : p.Prime)
    (n : ℕ) :
    ∃ α : Fin ℓ → ℤ,
      (prodFactorial c (n * p) : ℤ) =
        (prodFactorial c n : ℤ) * (-(p : ℤ)) ^ ((∑ i : Fin ℓ, c i) * n) *
          ∏ i : Fin ℓ, (1 + (p : ℤ) * α i) := by
  have hex : ∀ i : Fin ℓ, ∃ αi : ℤ,
      ((c i * (n * p))! : ℤ) =
        ((c i * n)! : ℤ) * (-(p : ℤ)) ^ (c i * n) * (1 + (p : ℤ) * αi) := by
    intro i
    rw [← mul_assoc]
    exact exists_factorial_mul_eq hp (c i * n)
  classical
  let α : Fin ℓ → ℤ := fun i ↦ Classical.choose (hex i)
  refine ⟨α, ?_⟩
  have hprod : (prodFactorial c (n * p) : ℤ) =
      ∏ i : Fin ℓ, (((c i * n)! : ℤ) * (-(p : ℤ)) ^ (c i * n) * (1 + (p : ℤ) * α i)) := by
    rw [prodFactorial_def, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ Classical.choose_spec (hex i)
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_mul_distrib, prodFactorial_def, Nat.cast_prod,
    Finset.prod_pow_eq_pow_sum, Finset.sum_mul]

/-- Exact integer identity behind Bostan's congruence: for a balanced integral factorial ratio
`(c, d)`, prime `p`, and `n : ℕ`, there exist integer tuples `α : Fin ℓ → ℤ` and `β : Fin κ → ℤ`
such that `a_{n p} ∏_j (1 + p β_j) = a_n ∏_i (1 + p α_i)` in `ℤ`. -/
theorem bostan_integer_identity {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hb : IsBalanced c d) (hi : IsIntegral c d) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∃ (α : Fin ℓ → ℤ) (β : Fin κ → ℤ),
      (natRatio c d (n * p) : ℤ) * (∏ j : Fin κ, (1 + (p : ℤ) * β j)) =
        (natRatio c d n : ℤ) * (∏ i : Fin ℓ, (1 + (p : ℤ) * α i)) := by
  obtain ⟨α, hα⟩ := prodFactorial_mul_prime_eq c hp n
  obtain ⟨β, hβ⟩ := prodFactorial_mul_prime_eq d hp n
  refine ⟨α, β, ?_⟩
  have hrel : (natRatio c d (n * p) : ℤ) * (prodFactorial d (n * p) : ℤ) =
      (prodFactorial c (n * p) : ℤ) := by
    exact_mod_cast hi.natRatio_mul_prodFactorial (n * p)
  have hrel₀ : (natRatio c d n : ℤ) * (prodFactorial d n : ℤ) = (prodFactorial c n : ℤ) := by
    exact_mod_cast hi.natRatio_mul_prodFactorial n
  rw [hα, hβ, ← hrel₀, show ∑ j : Fin κ, d j = ∑ i : Fin ℓ, c i from hb.symm] at hrel
  have hcommon : (prodFactorial d n : ℤ) * (-(p : ℤ)) ^ ((∑ i : Fin ℓ, c i) * n) ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr (prodFactorial_ne_zero d n))
      (pow_ne_zero _ (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hp.ne_zero)))
  have hgroup :
      (natRatio c d (n * p) : ℤ) * (∏ j : Fin κ, (1 + (p : ℤ) * β j)) *
          ((prodFactorial d n : ℤ) * (-(p : ℤ)) ^ ((∑ i : Fin ℓ, c i) * n)) =
        (natRatio c d n : ℤ) * (∏ i : Fin ℓ, (1 + (p : ℤ) * α i)) *
          ((prodFactorial d n : ℤ) * (-(p : ℤ)) ^ ((∑ i : Fin ℓ, c i) * n)) := by
    calc
      (natRatio c d (n * p) : ℤ) * (∏ j : Fin κ, (1 + (p : ℤ) * β j)) *
          ((prodFactorial d n : ℤ) * (-(p : ℤ)) ^ ((∑ i : Fin ℓ, c i) * n))
        = (natRatio c d (n * p) : ℤ) *
            ((prodFactorial d n : ℤ) * (-(p : ℤ)) ^ ((∑ i : Fin ℓ, c i) * n) *
              ∏ j : Fin κ, (1 + (p : ℤ) * β j)) := by ring
      _ = ((natRatio c d n : ℤ) * (prodFactorial d n : ℤ)) *
            (-(p : ℤ)) ^ ((∑ i : Fin ℓ, c i) * n) * ∏ i : Fin ℓ, (1 + (p : ℤ) * α i) := hrel
      _ = (natRatio c d n : ℤ) * (∏ i : Fin ℓ, (1 + (p : ℤ) * α i)) *
            ((prodFactorial d n : ℤ) * (-(p : ℤ)) ^ ((∑ i : Fin ℓ, c i) * n)) := by ring
  exact mul_right_cancel₀ hcommon hgroup

/-- Bostan's universal prime congruence in `ZMod p`: if `(c, d)` is balanced and integral, then
`(natRatio c d (n * p) : ZMod p) = (natRatio c d n : ZMod p)` for every prime `p` and `n : ℕ`. -/
theorem bostan_zmod_eq {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hb : IsBalanced c d) (hi : IsIntegral c d) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (natRatio c d (n * p) : ZMod p) = (natRatio c d n : ZMod p) := by
  obtain ⟨α, β, hid⟩ := bostan_integer_identity hb hi hp n
  have hcast := congrArg (Int.cast : ℤ → ZMod p) hid
  have hprod_one : ∀ {m : ℕ} (γ : Fin m → ℤ),
      ((∏ i : Fin m, (1 + (p : ℤ) * γ i) : ℤ) : ZMod p) = 1 := by
    intro m γ
    push_cast
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp
  rw [Int.cast_mul, Int.cast_mul, hprod_one β, hprod_one α, mul_one, mul_one] at hcast
  simpa using hcast

/-- Bostan's universal prime congruence as `Nat.ModEq`: if `(c, d)` is balanced and integral, then
`natRatio c d (n * p) ≡ natRatio c d n [MOD p]` for every prime `p` and `n : ℕ`. -/
theorem bostan_modEq {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hb : IsBalanced c d) (hi : IsIntegral c d) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    natRatio c d (n * p) ≡ natRatio c d n [MOD p] :=
  (ZMod.natCast_eq_natCast_iff _ _ p).mp (bostan_zmod_eq hb hi hp n)

/-- Bostan's universal prime congruence as integer divisibility: if `(c, d)` is balanced and
integral, then `(p : ℤ) ∣ (natRatio c d (n * p) : ℤ) - (natRatio c d n : ℤ)` for every prime `p`
and `n : ℕ`. -/
theorem bostan_int_dvd_sub {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hb : IsBalanced c d) (hi : IsIntegral c d) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p : ℤ) ∣ (natRatio c d (n * p) : ℤ) - (natRatio c d n : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  simpa using bostan_zmod_eq hb hi hp n

/-- Bostan's universal prime congruence directly on `PaperLib.FactorialRatio.term`: if `(c, d)`
is balanced and integral, then for every prime `p` and `n : ℕ` there exists `k : ℤ` such that
`term c d (n * p) - term c d n = (p : ℚ) * k`. -/
theorem bostan_term_sub_eq_mul_int {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hb : IsBalanced c d) (hi : IsIntegral c d) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∃ k : ℤ, term c d (n * p) - term c d n = (p : ℚ) * k := by
  obtain ⟨k, hk⟩ := bostan_int_dvd_sub hb hi hp n
  refine ⟨k, ?_⟩
  rw [hi.term_eq_natCast (n * p), hi.term_eq_natCast n]
  exact_mod_cast hk

end Bostan

/-! ### 8. Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Positive witness: the central binomial parameter pair `(![2], ![1, 1])` is balanced. -/
theorem isBalanced_centralBinom : IsBalanced ![2] ![1, 1] :=
  isBalanced_binomial (by decide)

/-- Positive witness: the central binomial parameter pair `(![2], ![1, 1])` is integral. -/
theorem isIntegral_centralBinom : IsIntegral ![2] ![1, 1] :=
  isIntegral_binomial (by decide)

/-- Explicit formula for the central binomial factorial ratio:
`term ![2] ![1, 1] n = (2 * n).choose n`. -/
theorem term_centralBinom (n : ℕ) :
    term ![2] ![1, 1] n = (((2 * n).choose n : ℕ) : ℚ) := by
  simpa using term_binomial (a := 2) (b := 1) (by decide) n

private theorem bostan_centralBinom_witness :
    term ![2] ![1, 1] (1 * 5) - term ![2] ![1, 1] 1 = 5 * 50 := by
  rw [term_centralBinom, term_centralBinom]
  norm_num [Nat.choose]

/-- Negative witness for `IsBalanced` (sharpness of balance in Bostan's congruence): `(![1], ![])`
gives `a_n = n!` and is not balanced. -/
theorem not_isBalanced_factorial : ¬ IsBalanced ![1] ![] := by
  rw [isBalanced_iff]
  decide

/-- Positive witness of an unbalanced integral factorial ratio: `(![1], ![])` is integral. -/
theorem isIntegral_factorial : IsIntegral ![1] ![] := by
  intro n
  simp [prodFactorial_def]

/-- Explicit formula for `(![1], ![])`: `term ![1] ![] n = n!`. -/
theorem term_factorial (n : ℕ) : term ![1] ![] n = (n ! : ℚ) := by
  simp [term_def, prodFactorial_def]

private theorem not_bostan_factorial_witness :
    ¬ ∃ k : ℤ, term ![1] ![] (1 * 2) - term ![1] ![] 1 = (2 : ℚ) * k := by
  rintro ⟨k, hk⟩
  rw [term_factorial, term_factorial] at hk
  have hq : ((1 : ℤ) : ℚ) = ((2 * k : ℤ) : ℚ) := by
    push_cast
    norm_num [Nat.factorial] at hk
    exact hk
  have h1 : (1 : ℤ) = 2 * k := Int.cast_injective hq
  omega

/-- Negative witness for `IsIntegral`: the balanced reciprocal central binomial pair
`(![1, 1], ![2])` is balanced (`1 + 1 = 2`) yet fails to be integral (`a_1 = 1 / 2`). -/
theorem isBalanced_inv_centralBinom : IsBalanced ![1, 1] ![2] := by
  rw [isBalanced_iff]
  decide

/-- Negative witness for `IsIntegral`: `(![1, 1], ![2])` is not integral since `2! ∤ 1! * 1!`. -/
theorem not_isIntegral_inv_centralBinom : ¬ IsIntegral ![1, 1] ![2] := by
  intro hi
  have hdvd := hi 1
  simp [prodFactorial_def] at hdvd

/-- Negative Landau step witness for `(![1, 1], ![2])`: `landauStep ![1, 1] ![2] (1 / 2) = -1`. -/
theorem landauStep_inv_centralBinom_half : landauStep ![1, 1] ![2] (1 / 2) = -1 := by
  rw [landauStep_def, Fin.sum_univ_two, Fin.sum_univ_one]
  norm_num

end Witnesses

end PaperLib.FactorialRatio
