module

public import PaperLib.Algebra.Polynomial.FiniteDifference
public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.HeterogeneousStirling
public import PaperLib.Combinatorics.Enumerative.UmbralCalculus.Sheffer

import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Generalized Chu–Vandermonde, Finite-Difference Biorthogonality, and Hsu–Shiue Stirling Numbers

This module extends the canonical degenerate rising/falling factorial carriers
(`degenerateDescFactorial`, `Combinatorics.degenerateAscFactorial`, `degenerateDescPochhammer`,
`Combinatorics.degenerateAscPochhammer`, and `PowerSeries.degExp` from `DegenerateStirling` and
`HeterogeneousStirling`) with bivariate/multivariate Chu–Vandermonde identities and backward
finite-difference biorthogonality over arbitrary commutative rings, together with Hsu–Shiue
generalized Stirling numbers $S(n, k; a, b, c)$ (Hsu and Shiue, *Adv. Appl. Math.* 20 (1998),
366–384), their basis connection theorem, classical and degenerate/heterogeneous Stirling bridges,
formal exponential generating series (`PowerSeries.degExp` and `Combinatorics.genLogBinomialEGF`),
partial Bell polynomial representation, parameter-shift convolution, and He's binomial expansion
(He, 2013).

## Main declarations

- `Combinatorics.degenerateDescFactorial_succ_left`,
  `Combinatorics.degenerateAscFactorial_add_nat`,
  `Combinatorics.degenerateDescFactorial_add_nat`,
  `Combinatorics.degenerateDescFactorial_neg_arg`,
  `Combinatorics.degenerateDescFactorial_one_succ_eq_neg_pow`,
  `Combinatorics.degenerateAscFactorial_one_natCast`,
  `Combinatorics.degenerateDescFactorial_one_natCast`: shift, exponent-addition, reflection, and
  natural-cast helpers for `degenerateDescFactorial` and `Combinatorics.degenerateAscFactorial`.
- `Combinatorics.sum_multinomial_mul_prod_degenerateAscFactorial`,
  `Combinatorics.backwardDiff_degenerateAscFactorial`,
  `Combinatorics.backwardDiff_iter_degenerateAscFactorial`,
  `Combinatorics.backwardDiff_iter_degenerateAscFactorial_neg`: `Finset` multivariate
  Chu–Vandermonde identity and finite-difference lowering/biorthogonality.
- `Combinatorics.hsuShiueStirling`, `Combinatorics.degenerateDescFactorial_eq_sum_hsuShiueStirling`,
  `Combinatorics.degenerateAscFactorial_one_eq_sum_hsuShiueStirling`: Hsu–Shiue generalized Stirling
  numbers $S(n, k; a, b, c)$, connection theorem, classical signed/unsigned Stirling and Lah
  specializations, and bridges to `degenerateStirlingFirst`, `degenerateStirlingSecond`,
  `Combinatorics.degUnsignedStirlingFirst`, and `Combinatorics.hetStirlingSecond`.
- `Combinatorics.genLogBinomialEGF`, `Combinatorics.genLogBinomialEGF_zero_eq_degLog`,
  `Combinatorics.genLogBinomialEGF_neg_one_neg_eq_negDegLogSub`,
  `Combinatorics.subst_degExp_neg_one`, `Combinatorics.factorial_mul_coeff_hsuShiueEGF`,
  `Combinatorics.hsuShiueStirling_zero_eq_partialBellPoly`,
  `Combinatorics.hsuShiueStirling_eq_sum_choose_mul_zero`,
  `Combinatorics.factorial_mul_neg_pow_mul_hsuShiueStirling`,
  `Combinatorics.factorial_mul_pow_mul_hsuShiueStirling_neg_one`: formal exponential generating
  series, bridges to `PowerSeries.degLog` and `PowerSeries.negDegLogSub`, compositional power
  identity, column EGF theorem, partial Bell polynomial bridge, parameter-shift convolution, and
  He's binomial expansion under standard Lean axioms.
-/

public section

open Finset Polynomial
open scoped PowerSeries

namespace Combinatorics

/-! ### 1. Missing Factorial Shift/Exponent Identities and Finite-Difference Biorthogonality -/

section GeneralizedFactorials

variable {R : Type*} [CommRing R]

/-- Left-factor shift identity for `degenerateDescFactorial`:
$(x)_{k + 1, \lambda} = x (x - \lambda)_{k, \lambda}$. -/
theorem degenerateDescFactorial_succ_left (lam x : R) (k : ℕ) :
    degenerateDescFactorial lam x (k + 1) = x * degenerateDescFactorial lam (x - lam) k := by
  have h := mul_degenerateAscFactorial_add_lam (-lam) x k
  rw [← sub_eq_add_neg, degenerateAscFactorial_eq_degenerateDescFactorial_neg,
    degenerateAscFactorial_eq_degenerateDescFactorial_neg, neg_neg] at h
  exact h.symm

/-- Addition of exponents for `degenerateAscFactorial`:
$\langle x \rangle_{k + m, \lambda} =
\langle x \rangle_{k, \lambda} \langle x + k \lambda \rangle_{m, \lambda}$. -/
theorem degenerateAscFactorial_add_nat (lam x : R) (k m : ℕ) :
    degenerateAscFactorial lam x (k + m) =
      degenerateAscFactorial lam x k * degenerateAscFactorial lam (x + (k : R) * lam) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, degenerateAscFactorial_succ, ih, degenerateAscFactorial_succ, mul_assoc]
    congr 2
    push_cast
    ring

/-- Addition of exponents for `degenerateDescFactorial`:
$(x)_{k + m, \lambda} = (x)_{k, \lambda} (x - k \lambda)_{m, \lambda}$. -/
theorem degenerateDescFactorial_add_nat (lam x : R) (k m : ℕ) :
    degenerateDescFactorial lam x (k + m) =
      degenerateDescFactorial lam x k * degenerateDescFactorial lam (x - (k : R) * lam) m := by
  have h := degenerateAscFactorial_add_nat (-lam) x k m
  rw [degenerateAscFactorial_eq_degenerateDescFactorial_neg,
    degenerateAscFactorial_eq_degenerateDescFactorial_neg,
    degenerateAscFactorial_eq_degenerateDescFactorial_neg, neg_neg] at h
  simpa only [mul_neg, ← sub_eq_add_neg] using h

/-- Base-negation reflection $(-x)_{k, \lambda} = (-1)^k \langle x \rangle_{k, \lambda}$. -/
theorem degenerateDescFactorial_neg_arg (lam x : R) (k : ℕ) :
    degenerateDescFactorial lam (-x) k = (-1 : R) ^ k * degenerateAscFactorial lam x k := by
  rw [degenerateAscFactorial_eq_neg_one_pow_mul_degenerateDescFactorial, ← mul_assoc, ← mul_pow]
  norm_num

/-- Unit-step reflection $(x)_{k + 1, 1} = (-1)^k x \langle 1 - x \rangle_{k, 1}$. -/
theorem degenerateDescFactorial_one_succ_eq_neg_pow (x : R) (k : ℕ) :
    degenerateDescFactorial (1 : R) x (k + 1) =
      (-1 : R) ^ k * x * degenerateAscFactorial 1 (1 - x) k := by
  rw [degenerateDescFactorial_succ_left, show x - 1 = -(1 - x) by ring,
    degenerateDescFactorial_neg_arg]
  ring

/-- Natural-number cast bridge $\langle (n : R) \rangle_{k, 1} = (n^{\overline{k}} : R)$. -/
theorem degenerateAscFactorial_one_natCast (n k : ℕ) :
    degenerateAscFactorial (1 : R) (n : R) k = (n.ascFactorial k : R) := by
  rw [degenerateAscFactorial_one_left, ascPochhammer_nat_eq_natCast_ascFactorial]

/-- Natural-number cast bridge $((n : R))_{k, 1} = (n^{\underline{k}} : R)$. -/
theorem degenerateDescFactorial_one_natCast (n k : ℕ) :
    degenerateDescFactorial (1 : R) (n : R) k = (n.descFactorial k : R) := by
  rw [degenerateDescFactorial_one_left, descPochhammer_eval_eq_descFactorial]

/-- Multivariate Chu–Vandermonde identity over any `Finset`:
$\sum_{q \in \mathrm{piAntidiag}(s, m)} \binom{m}{q} \prod_{i \in s}
\langle x_i \rangle_{q_i, a} = \langle \sum_{i \in s} x_i \rangle_{m, a}$. -/
theorem sum_multinomial_mul_prod_degenerateAscFactorial {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → R) (a : R) (m : ℕ) :
    (∑ q ∈ s.piAntidiag m,
        (Nat.multinomial s q : R) * ∏ i ∈ s, degenerateAscFactorial a (x i) (q i)) =
      degenerateAscFactorial a (∑ i ∈ s, x i) m := by
  induction s using Finset.cons_induction generalizing m with
  | empty =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Finset.piAntidiag_empty_of_ne_zero (Nat.succ_ne_zero m)]
      simp
  | cons i₀ s hi₀ ih =>
    rw [Finset.sum_cons, Finset.piAntidiag_cons, Finset.sum_disjiUnion]
    have hinner : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ q ∈ (s.piAntidiag p.2).map
            (addRightEmbedding fun t ↦ if t = i₀ then p.1 else 0),
          (Nat.multinomial (s.cons i₀ hi₀) q : R) *
            ∏ i ∈ s.cons i₀ hi₀, degenerateAscFactorial a (x i) (q i)) =
          (m.choose p.1 : R) * degenerateAscFactorial a (x i₀) p.1 *
            ∑ g ∈ s.piAntidiag p.2,
              (Nat.multinomial s g : R) * ∏ i ∈ s, degenerateAscFactorial a (x i) (g i) := by
      intro p hp
      rw [Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hg_mem := Finset.mem_piAntidiag.mp hg
      have hgi₀ : g i₀ = 0 := by
        by_contra hne
        exact hi₀ (hg_mem.2 i₀ hne)
      let g' : ι → ℕ := addRightEmbedding (fun t ↦ if t = i₀ then p.1 else 0) g
      have hg'_i₀ : g' i₀ = p.1 := by simp [g', hgi₀]
      have hg'_other : ∀ i ∈ s, g' i = g i := fun i hi ↦ by
        have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
        simp [g', hne]
      have hsum_s : ∑ i ∈ s, g' i = p.2 := by
        rw [Finset.sum_congr rfl hg'_other, hg_mem.1]
      have hmult : Nat.multinomial (s.cons i₀ hi₀) g' =
          m.choose p.1 * Nat.multinomial s g := by
        rw [Nat.multinomial_cons, hg'_i₀, hsum_s, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
        congr 1
        exact Nat.multinomial_congr hg'_other
      have hprod : (∏ i ∈ s.cons i₀ hi₀, degenerateAscFactorial a (x i) (g' i)) =
          degenerateAscFactorial a (x i₀) p.1 *
            ∏ i ∈ s, degenerateAscFactorial a (x i) (g i) := by
        rw [Finset.prod_cons, hg'_i₀]
        congr 1
        exact Finset.prod_congr rfl fun i hi ↦ by rw [hg'_other i hi]
      change (Nat.multinomial (s.cons i₀ hi₀) g' : R) *
          (∏ i ∈ s.cons i₀ hi₀, degenerateAscFactorial a (x i) (g' i)) = _
      rw [hmult, hprod, Nat.cast_mul]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [ih]
    exact (degenerateAscFactorial_add a (x i₀) (∑ i ∈ s, x i) m).symm

/-- Single-step backward finite-difference lowering for generalized rising factorials:
$\nabla_a (t \mapsto \langle t + c \rangle_{k, a})(x) = k a \langle x + c \rangle_{k - 1, a}$
for $k \ge 1$. -/
theorem backwardDiff_degenerateAscFactorial (a c : R) {k : ℕ} (hk : 1 ≤ k) (x : R) :
    backwardDiff a (fun t ↦ degenerateAscFactorial a (t + c) k) x =
      (k : R) * a * degenerateAscFactorial a (x + c) (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [backwardDiff_apply, Nat.add_sub_cancel]
  have h1 : degenerateAscFactorial a (x + c) (m + 1) =
      degenerateAscFactorial a (x + c) m * (x + c + (m : R) * a) :=
    degenerateAscFactorial_succ _ _ _
  have h2 : degenerateAscFactorial a (x - a + c) (m + 1) =
      (x - a + c) * degenerateAscFactorial a (x + c) m := by
    rw [← mul_degenerateAscFactorial_add_lam]
    congr 2
    ring
  rw [h1, h2]
  push_cast
  ring

/-- Iterated backward finite-difference lowering for generalized rising factorials:
$\nabla_a^j (t \mapsto \langle t + c \rangle_{i, a})(x) =
i^{\underline{j}} a^j \langle x + c \rangle_{i - j, a}$ if $j \le i$, and $0$ otherwise. -/
theorem backwardDiff_iter_degenerateAscFactorial (a c : R) (j i : ℕ) (x : R) :
    (backwardDiff a)^[j] (fun t ↦ degenerateAscFactorial a (t + c) i) x =
      if j ≤ i then
        (i.descFactorial j : R) * a ^ j * degenerateAscFactorial a (x + c) (i - j)
      else 0 := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hfun : (backwardDiff a)^[j] (fun t ↦ degenerateAscFactorial a (t + c) i) =
        fun t ↦ if j ≤ i then
          (i.descFactorial j : R) * a ^ j * degenerateAscFactorial a (t + c) (i - j)
        else 0 := funext ih
    rw [hfun]
    by_cases hji : j < i
    · have hjle : j ≤ i := hji.le
      have hj1le : j + 1 ≤ i := hji
      have hpos : 1 ≤ i - j := by omega
      simp only [hjle, ↓reduceIte, hj1le]
      have hsmul : (fun t ↦ (i.descFactorial j : R) * a ^ j *
            degenerateAscFactorial a (t + c) (i - j)) =
          ((i.descFactorial j : R) * a ^ j) •
            (fun t ↦ degenerateAscFactorial a (t + c) (i - j)) := rfl
      rw [hsmul, backwardDiff_smul, Pi.smul_apply, smul_eq_mul,
        backwardDiff_degenerateAscFactorial a c hpos x]
      have hsub : i - j - 1 = i - (j + 1) := by omega
      rw [hsub, Nat.descFactorial_succ, pow_succ]
      push_cast
      have hcast : ((i - j : ℕ) : R) = (i : R) - (j : R) := Nat.cast_sub hjle
      rw [hcast]
      ring
    · have hnot1 : ¬ j + 1 ≤ i := by omega
      simp only [hnot1, ↓reduceIte]
      by_cases heq : j = i
      · subst heq
        simp only [le_refl, ↓reduceIte, Nat.sub_self, degenerateAscFactorial_zero, mul_one]
        rw [backwardDiff_const, Pi.zero_apply]
      · have hnot : ¬ j ≤ i := by omega
        simp only [hnot, ↓reduceIte]
        exact congrFun (backwardDiff_zero a) x

/-- Finite-difference biorthogonality at $x = -c$:
$\nabla_a^j (t \mapsto \langle t + c \rangle_{i, a})(-c) = \delta_{j, i}\, i!\, a^i$. -/
theorem backwardDiff_iter_degenerateAscFactorial_neg (a c : R) (j i : ℕ) :
    (backwardDiff a)^[j] (fun t ↦ degenerateAscFactorial a (t + c) i) (-c) =
      if j = i then (i.factorial : R) * a ^ i else 0 := by
  rw [backwardDiff_iter_degenerateAscFactorial, neg_add_cancel]
  by_cases heq : j = i
  · subst heq
    simp [Nat.descFactorial_self]
  · simp only [heq, ↓reduceIte]
    split_ifs with hle
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i - j by omega)
      rw [hm, degenerateAscFactorial_zero_arg_succ, mul_zero]
    · rfl

end GeneralizedFactorials

/-! ### 2. Hsu–Shiue Generalized Stirling Numbers -/

section HsuShiueStirling

variable {R : Type*} [CommRing R]

/-- Hsu–Shiue generalized Stirling numbers $S(n, k; a, b, c)$ (Hsu and Shiue, 1998) over a
commutative ring $R$, defined by the triangular recurrence
$S(n + 1, k + 1; a, b, c) =
S(n, k; a, b, c) + ((k + 1) b + c - n a)\, S(n, k + 1; a, b, c)$. -/
def hsuShiueStirling (a b c : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (c - (n : R) * a) * hsuShiueStirling a b c n 0
  | n + 1, k + 1 =>
      hsuShiueStirling a b c n k +
        (((k + 1 : ℕ) : R) * b + c - (n : R) * a) * hsuShiueStirling a b c n (k + 1)

/-- Applied unfolding equation for `Combinatorics.hsuShiueStirling`. -/
theorem hsuShiueStirling_apply (a b c : R) (n k : ℕ) :
    hsuShiueStirling a b c n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 => (c - (n : R) * a) * hsuShiueStirling a b c n 0
      | n + 1, k + 1 =>
          hsuShiueStirling a b c n k +
            (((k + 1 : ℕ) : R) * b + c - (n : R) * a) * hsuShiueStirling a b c n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Unapplied unfolding equation for `Combinatorics.hsuShiueStirling`. -/
theorem hsuShiueStirling_def :
    hsuShiueStirling (R := R) =
      fun a b c n k ↦
        match n, k with
        | 0, 0 => 1
        | 0, _ + 1 => 0
        | n + 1, 0 => (c - (n : R) * a) * hsuShiueStirling a b c n 0
        | n + 1, k + 1 =>
            hsuShiueStirling a b c n k +
              (((k + 1 : ℕ) : R) * b + c - (n : R) * a) * hsuShiueStirling a b c n (k + 1) := by
  ext a b c n k; exact hsuShiueStirling_apply a b c n k

/-- Corner normalization $S(0, 0; a, b, c) = 1$. -/
@[grind =]
theorem hsuShiueStirling_zero_zero (a b c : R) : hsuShiueStirling a b c 0 0 = 1 := by rfl

/-- Top-row vanishing $S(0, k + 1; a, b, c) = 0$. -/
@[simp, grind =]
theorem hsuShiueStirling_zero_succ (a b c : R) (k : ℕ) :
    hsuShiueStirling a b c 0 (k + 1) = 0 := by rfl

/-- Zero-column recurrence $S(n + 1, 0; a, b, c) = (c - n a)\, S(n, 0; a, b, c)$. -/
@[simp, grind =]
theorem hsuShiueStirling_succ_zero (a b c : R) (n : ℕ) :
    hsuShiueStirling a b c (n + 1) 0 = (c - (n : R) * a) * hsuShiueStirling a b c n 0 := by rfl

/-- Triangular recurrence
$S(n + 1, k + 1; a, b, c) = S(n, k; a, b, c) + ((k + 1) b + c - n a)\, S(n, k + 1; a, b, c)$. -/
@[simp, grind =]
theorem hsuShiueStirling_succ_succ (a b c : R) (n k : ℕ) :
    hsuShiueStirling a b c (n + 1) (k + 1) =
      hsuShiueStirling a b c n k +
        (((k + 1 : ℕ) : R) * b + c - (n : R) * a) * hsuShiueStirling a b c n (k + 1) := by
  rfl

/-- `hsuShiueStirling a b c n k` vanishes strictly above the main diagonal ($n < k$). -/
theorem hsuShiueStirling_eq_zero_of_lt {a b c : R} {n k : ℕ} (h : n < k) :
    hsuShiueStirling a b c n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [hsuShiueStirling_succ_succ, ih (by omega), ih (by omega), mul_zero, add_zero]

/-- Diagonal normalization $S(n, n; a, b, c) = 1$. -/
@[simp, grind =]
theorem hsuShiueStirling_self (a b c : R) (n : ℕ) :
    hsuShiueStirling a b c n n = 1 := by
  induction n with
  | zero => exact hsuShiueStirling_zero_zero a b c
  | succ n ih =>
    rw [hsuShiueStirling_succ_succ, ih, hsuShiueStirling_eq_zero_of_lt (Nat.lt_succ_self n),
      mul_zero, add_zero]

/-- Zero-column closed form $S(n, 0; a, b, c) = (c)_{n, a}$. -/
theorem hsuShiueStirling_col_zero (a b c : R) (n : ℕ) :
    hsuShiueStirling a b c n 0 = degenerateDescFactorial a c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hsuShiueStirling_succ_zero, ih, degenerateDescFactorial_succ, mul_comm]

/-- Ring homomorphisms preserve `hsuShiueStirling`. -/
theorem map_hsuShiueStirling {S : Type*} [CommRing S] (f : R →+* S)
    (a b c : R) (n k : ℕ) :
    f (hsuShiueStirling a b c n k) = hsuShiueStirling (f a) (f b) (f c) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp [ih 0]
    | succ k => simp [ih k, ih (k + 1)]

/-- Hsu–Shiue Connection Theorem:
$(x)_{n, a} = \sum_{k=0}^{n} S(n, k; a, b, c)\, (x - c)_{k, b}$. -/
theorem degenerateDescFactorial_eq_sum_hsuShiueStirling (a b c x : R) (n : ℕ) :
    degenerateDescFactorial a x n =
      ∑ k ∈ Finset.range (n + 1),
        hsuShiueStirling a b c n k * degenerateDescFactorial b (x - c) k := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g := fun k ↦ degenerateDescFactorial b (x - c) k
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        hsuShiueStirling a b c n k * g k * (x - (n : R) * a) =
          hsuShiueStirling a b c n k * g (k + 1) +
            ((k : R) * b + c - (n : R) * a) * hsuShiueStirling a b c n k * g k := fun k _ ↦ by
      dsimp only [g]
      rw [degenerateDescFactorial_succ]
      ring
    rw [degenerateDescFactorial_succ, ih, Finset.sum_mul]
    change (∑ k ∈ Finset.range (n + 1),
        hsuShiueStirling a b c n k * g k * (x - (n : R) * a)) =
      ∑ k ∈ Finset.range (n + 2), hsuShiueStirling a b c (n + 1) k * g k
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      Finset.sum_range_succ' (fun k ↦
        ((k : R) * b + c - (n : R) * a) * hsuShiueStirling a b c n k * g k) n]
    have htop : ((((n + 1 : ℕ) : R) * b + c - (n : R) * a) *
        hsuShiueStirling a b c n (n + 1) * g (n + 1)) = 0 := by
      rw [hsuShiueStirling_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero, zero_mul]
    have hext : (∑ k ∈ Finset.range n,
          (((k + 1 : ℕ) : R) * b + c - (n : R) * a) *
            hsuShiueStirling a b c n (k + 1) * g (k + 1)) =
        ∑ k ∈ Finset.range (n + 1),
          (((k + 1 : ℕ) : R) * b + c - (n : R) * a) *
            hsuShiueStirling a b c n (k + 1) * g (k + 1) := by
      rw [Finset.sum_range_succ _ n, htop, add_zero]
    rw [show n + 2 = (n + 1) + 1 from rfl,
      Finset.sum_range_succ' (fun k ↦ hsuShiueStirling a b c (n + 1) k * g k) (n + 1)]
    simp only [Nat.cast_zero, zero_mul, zero_add, hsuShiueStirling_succ_zero,
      hsuShiueStirling_succ_succ, add_mul, Finset.sum_add_distrib]
    rw [hext]
    ring

/-- Rising-factorial basis transition
$\langle \theta \rangle_{n, 1} =
\sum_{l=0}^{n} S(n, l; -1, -\alpha, 0)\, \langle \theta \rangle_{l, \alpha}$. -/
theorem degenerateAscFactorial_one_eq_sum_hsuShiueStirling (θ α : R) (n : ℕ) :
    degenerateAscFactorial 1 θ n =
      ∑ l ∈ Finset.range (n + 1),
        hsuShiueStirling (-1) (-α) 0 n l * degenerateAscFactorial α θ l := by
  have h := degenerateDescFactorial_eq_sum_hsuShiueStirling (-1) (-α) 0 θ n
  simpa only [degenerateAscFactorial_eq_degenerateDescFactorial_neg, sub_zero] using h

/-- Specialization $S(n, k; 1, 0, 0) = s(n, k)$ to signed Stirling numbers of the first kind. -/
@[simp, grind =]
theorem hsuShiueStirling_one_zero_zero (n k : ℕ) :
    hsuShiueStirling (1 : R) 0 0 n k = (Nat.signedStirlingFirst n k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [hsuShiueStirling_succ_zero, ih 0]
      cases n <;> simp
    | succ k =>
      rw [hsuShiueStirling_succ_succ, Nat.signedStirlingFirst_succ_succ, ih k, ih (k + 1)]
      push_cast
      ring

/-- Specialization $S(n, k; -1, 0, 0) = \genfrac{[}{]}{0pt}{}{n}{k}$ to unsigned Stirling numbers
of the first kind. -/
@[simp, grind =]
theorem hsuShiueStirling_neg_one_zero_zero (n k : ℕ) :
    hsuShiueStirling (-1 : R) 0 0 n k = (Nat.stirlingFirst n k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [hsuShiueStirling_succ_zero, ih 0]
      cases n <;> simp
    | succ k =>
      rw [hsuShiueStirling_succ_succ, Nat.stirlingFirst_succ_succ, ih k, ih (k + 1)]
      push_cast
      ring

/-- Specialization $S(n, k; 0, 1, 0) = \genfrac{\{}{\}}{0pt}{}{n}{k}$ to Stirling numbers of the
second kind. -/
@[simp, grind =]
theorem hsuShiueStirling_zero_one_zero (n k : ℕ) :
    hsuShiueStirling (0 : R) 1 0 n k = (Nat.stirlingSecond n k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp [ih 0]
    | succ k =>
      rw [hsuShiueStirling_succ_succ, Nat.stirlingSecond_succ_succ, ih k, ih (k + 1)]
      push_cast
      ring

/-- Specialization $S(n, k; -1, 1, 0) = L(n, k)$ to unsigned Lah numbers. -/
@[simp, grind =]
theorem hsuShiueStirling_neg_one_one_zero (n k : ℕ) :
    hsuShiueStirling (-1 : R) 1 0 n k = (Nat.lahNumber n k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [hsuShiueStirling_succ_zero, ih 0]
      cases n <;> simp
    | succ k =>
      rw [hsuShiueStirling_succ_succ, Nat.lahNumber_succ_succ, ih k, ih (k + 1)]
      push_cast
      ring

/-- Bridge from Hsu–Shiue generalized Stirling numbers to degenerate Stirling numbers of the
first kind: $S(n, k; \lambda, 0, 0) = S_{1, \lambda}(n, k)$. -/
theorem hsuShiueStirling_zero_zero_eq_degenerateStirlingFirst (lam : R) (n k : ℕ) :
    hsuShiueStirling lam 0 0 n k = degenerateStirlingFirst lam n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [hsuShiueStirling_succ_zero, degenerateStirlingFirst_succ_zero, ih 0]
      cases n <;> simp
    | succ k =>
      rw [hsuShiueStirling_succ_succ, degenerateStirlingFirst_succ_succ, ih k, ih (k + 1)]
      push_cast
      ring

/-- Bridge from Hsu–Shiue generalized Stirling numbers to degenerate Stirling numbers of the
second kind: $S(n, k; \lambda, 1, 0) = S_{2, \lambda}(n, k)$. -/
theorem hsuShiueStirling_one_zero_eq_degenerateStirlingSecond (lam : R) (n k : ℕ) :
    hsuShiueStirling lam 1 0 n k = degenerateStirlingSecond lam n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [hsuShiueStirling_succ_zero, degenerateStirlingSecond_succ_zero, ih 0]
      cases n <;> simp
    | succ k =>
      rw [hsuShiueStirling_succ_succ, degenerateStirlingSecond_succ_succ, ih k, ih (k + 1)]
      push_cast
      ring

/-- Bridge from Hsu–Shiue generalized Stirling numbers to unsigned degenerate Stirling numbers of
the first kind: $S(n, k; -1, -\lambda, 0) = \genfrac{[}{]}{0pt}{}{n}{k}_\lambda$. -/
theorem hsuShiueStirling_neg_one_neg_zero_eq_degUnsignedStirlingFirst (lam : R) (n k : ℕ) :
    hsuShiueStirling (-1) (-lam) 0 n k = degUnsignedStirlingFirst lam n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [hsuShiueStirling_succ_zero, degUnsignedStirlingFirst_succ_zero, ih 0]
      cases n <;> simp
    | succ k =>
      rw [hsuShiueStirling_succ_succ, degUnsignedStirlingFirst_succ_succ, ih k, ih (k + 1)]
      push_cast
      ring

/-- Bridge from Hsu–Shiue generalized Stirling numbers to heterogeneous Stirling numbers of the
second kind: $S(n, k; -\lambda, 1, 0) = H_\lambda(n, k)$. -/
theorem hsuShiueStirling_neg_left_one_zero_eq_hetStirlingSecond (lam : R) (n k : ℕ) :
    hsuShiueStirling (-lam) 1 0 n k = hetStirlingSecond lam n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [hsuShiueStirling_succ_zero, hetStirlingSecond_succ_zero, ih 0]
      cases n <;> simp
    | succ k =>
      rw [hsuShiueStirling_succ_succ, hetStirlingSecond_succ_succ, ih k, ih (k + 1)]
      push_cast
      ring

end HsuShiueStirling

/-! ### 3. Exponential Generating Series, Partial Bell Polynomials, and He's Expansion -/

section GeneratingSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The generalized log-binomial formal delta series
$\frac{(1 + a X)^{b / a} - 1}{b} =
\sum_{n=1}^{\infty} (b - a)_{n - 1, a} \frac{X^n}{n!}$
in $R\llbracket X \rrbracket$, well-defined without inverting $a$ or $b$. -/
def genLogBinomialEGF (a b : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0
    else algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateDescFactorial a (b - a) (n - 1)

/-- Applied unfolding equation for `Combinatorics.genLogBinomialEGF`. -/
theorem genLogBinomialEGF_apply (a b : R) :
    genLogBinomialEGF a b =
      PowerSeries.mk fun n ↦
        if n = 0 then 0
        else algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          degenerateDescFactorial a (b - a) (n - 1) := by
  rfl

/-- Unapplied unfolding equation for `Combinatorics.genLogBinomialEGF`. -/
theorem genLogBinomialEGF_def :
    genLogBinomialEGF (R := R) =
      fun a b ↦
        PowerSeries.mk fun n ↦
          if n = 0 then 0
          else algebraMap ℚ R (1 / (n.factorial : ℚ)) *
            degenerateDescFactorial a (b - a) (n - 1) := by
  ext a b n; rw [genLogBinomialEGF_apply]

/-- Coefficient of $X^n$ in `genLogBinomialEGF a b`. -/
@[simp, grind =]
theorem coeff_genLogBinomialEGF (a b : R) (n : ℕ) :
    PowerSeries.coeff n (genLogBinomialEGF a b) =
      if n = 0 then 0
      else algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateDescFactorial a (b - a) (n - 1) := by
  rw [genLogBinomialEGF_apply, PowerSeries.coeff_mk]

/-- Constant term $[X^0] \mathrm{genLogBinomialEGF}(a, b) = 0$. -/
@[simp, grind =]
theorem constantCoeff_genLogBinomialEGF (a b : R) :
    PowerSeries.constantCoeff (genLogBinomialEGF a b) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genLogBinomialEGF]
  simp

/-- Linear coefficient $[X^1] \mathrm{genLogBinomialEGF}(a, b) = 1$. -/
@[grind =]
theorem coeff_one_genLogBinomialEGF (a b : R) :
    PowerSeries.coeff 1 (genLogBinomialEGF a b) = 1 := by
  simp

/-- Every `genLogBinomialEGF a b` is a formal delta series. -/
theorem isDeltaSeries_genLogBinomialEGF (a b : R) :
    PaperLib.PowerSeries.IsDeltaSeries (genLogBinomialEGF a b) := by
  simp [PaperLib.PowerSeries.isDeltaSeries_iff]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `genLogBinomialEGF`. -/
@[simp]
theorem map_genLogBinomialEGF {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (a b : R) :
    PowerSeries.map f (genLogBinomialEGF a b) = genLogBinomialEGF (f a) (f b) := by
  ext n
  cases n <;> simp [RingHom.map_rat_algebraMap, RingHom.map_degenerateDescFactorial]

omit [Algebra ℚ R] in
private lemma degenerateDescFactorial_neg_self (a : R) (n : ℕ) :
    degenerateDescFactorial a (-a) n = (-a) ^ n * (n.factorial : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescFactorial_succ, ih, pow_succ, Nat.factorial_succ]
    have hsub : -a - (n : R) * a = (-a) * ((n : R) + 1) := by ring
    rw [hsub]
    push_cast
    ring

/-- Bridge from `genLogBinomialEGF a 0` to `PowerSeries.degLog a` in `DegenerateStirling`. -/
theorem genLogBinomialEGF_zero_eq_degLog (a : R) :
    genLogBinomialEGF a 0 = PowerSeries.degLog a := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_genLogBinomialEGF, PowerSeries.coeff_degLog_succ]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      zero_sub, degenerateDescFactorial_neg_self]
    have hq : algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) * (m.factorial : R) =
        algebraMap ℚ R (1 / (m + 1 : ℚ)) := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hm0, hm1]
    calc
      algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) * ((-a) ^ m * (m.factorial : R))
        = (-a) ^ m * (algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) * (m.factorial : R)) := by ring
      _ = (-a) ^ m * algebraMap ℚ R (1 / (m + 1 : ℚ)) := by rw [hq]

/-- Bridge from `genLogBinomialEGF (-1) (-lam)` to `PowerSeries.negDegLogSub lam` in
`HeterogeneousStirling`. -/
theorem genLogBinomialEGF_neg_one_neg_eq_negDegLogSub (lam : R) :
    genLogBinomialEGF (-1) (-lam) = PowerSeries.negDegLogSub lam := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    simp only [coeff_genLogBinomialEGF, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, PowerSeries.coeff_negDegLogSub_succ, one_div]
    rw [show -lam - (-1 : R) = 1 - lam by ring,
      ← degenerateAscFactorial_eq_degenerateDescFactorial_neg 1 (1 - lam) m]

/-- Clearing the parameter $b$ recovers $b \cdot \mathrm{genLogBinomialEGF}(a, b) =
\mathrm{PowerSeries.degExp}(a, b) - 1$. -/
theorem C_mul_genLogBinomialEGF (a b : R) :
    PowerSeries.C b * genLogBinomialEGF a b = PowerSeries.degExp a b - 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [PowerSeries.coeff_C_mul, coeff_genLogBinomialEGF, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel, map_sub, PowerSeries.coeff_degExp,
      PowerSeries.coeff_one, Algebra.smul_def, ← one_div]
    rw [degenerateDescFactorial_succ_left]
    ring

private lemma inv_factorial_mul_inv_factorial_eq_choose {n k : ℕ} (hk : k ≤ n) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) * algebraMap ℚ R (1 / ((n - k).factorial : ℚ)) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.choose k : R) := by
  rw [← map_mul, ← map_natCast (algebraMap ℚ R) (n.choose k), ← map_mul]
  congr 1
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hk0, hnk0, hn0]
  linarith

private lemma natCast_factorial_mul_inv_factorial (n : ℕ) :
    (n.factorial : R) * algebraMap ℚ R (1 / (n.factorial : ℚ)) = 1 := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

private lemma inv_factorial_mul_natCast_succ (n : ℕ) :
    algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) * ((n : R) + 1) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
  have hcast : ((n : R) + 1) = algebraMap ℚ R ((n + 1 : ℕ) : ℚ) := by
    rw [map_natCast]; push_cast; ring
  rw [hcast, ← map_mul]
  congr 1
  rw [Nat.factorial_succ n]
  push_cast
  have hne : ((n + 1 : ℚ)) ≠ 0 := by positivity
  field_simp [hne]

private lemma degExp_natMul (a b : R) (j : ℕ) :
    PowerSeries.degExp a ((j : R) * b) = PowerSeries.degExp a b ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ, PowerSeries.degExp_add, ih]

private lemma one_add_C_mul_X_mul_derivative_degExp (a c : R) :
    (1 + PowerSeries.C a * PowerSeries.X) * d⁄dX (PowerSeries.degExp a c) =
      PowerSeries.C c * PowerSeries.degExp a c := by
  ext n
  cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, PowerSeries.coeff_derivative,
      PowerSeries.coeff_C_mul]
    simp [Algebra.smul_def]
  | succ n =>
    rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      PowerSeries.coeff_C_mul]
    simp only [PowerSeries.coeff_degExp, Algebra.smul_def, ← one_div]
    have h1 : algebraMap ℚ R (1 / ((n + 1 + 1).factorial : ℚ)) *
          degenerateDescFactorial a c (n + 1 + 1) * (↑(n + 1) + 1) =
        algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
          degenerateDescFactorial a c (n + 1 + 1) := by
      linear_combination degenerateDescFactorial a c (n + 1 + 1) *
        inv_factorial_mul_natCast_succ (R := R) (n + 1)
    rw [h1, show n + 1 + 1 = (n + 1) + 1 from rfl, degenerateDescFactorial_succ a c (n + 1)]
    push_cast
    ring

private lemma derivative_genLogBinomialEGF (a b : R) :
    d⁄dX (genLogBinomialEGF a b) = PowerSeries.degExp a (b - a) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_genLogBinomialEGF, PowerSeries.coeff_degExp,
    Algebra.smul_def, ← one_div]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  linear_combination degenerateDescFactorial a (b - a) n *
    inv_factorial_mul_natCast_succ (R := R) n

private lemma eq_of_one_add_C_mul_X_mul_derivative_eq {a γ : R} {F G : R⟦X⟧}
    (hF : (1 + PowerSeries.C a * PowerSeries.X) * d⁄dX F = PowerSeries.C γ * F)
    (hG : (1 + PowerSeries.C a * PowerSeries.X) * d⁄dX G = PowerSeries.C γ * G)
    (h0 : PowerSeries.constantCoeff F = PowerSeries.constantCoeff G) :
    F = G := by
  ext n
  induction n with
  | zero =>
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
  | succ n ih =>
    have hcF := congrArg (PowerSeries.coeff n) hF
    have hcG := congrArg (PowerSeries.coeff n) hG
    cases n with
    | zero =>
      simp only [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, PowerSeries.coeff_derivative,
        Nat.cast_zero, zero_add, mul_one] at hcF hcG
      rw [hcF, hcG, ih]
    | succ m =>
      simp only [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hcF hcG
      rw [ih] at hcF
      have hdiff : PowerSeries.coeff (m + 1 + 1) F * ((m + 1 : ℕ) + 1 : R) =
          PowerSeries.coeff (m + 1 + 1) G * ((m + 1 : ℕ) + 1 : R) := by
        linear_combination hcF - hcG
      have hinv : (((m + 1 : ℕ) + 1 : R)) *
          algebraMap ℚ R (1 / ((m + 2 : ℕ) : ℚ)) = 1 := by
        have hcast : (((m + 1 : ℕ) + 1 : R)) = algebraMap ℚ R ((m + 2 : ℕ) : ℚ) := by
          rw [map_natCast]; push_cast; ring
        rw [hcast, ← map_mul, mul_one_div_cancel (by positivity), map_one]
      calc PowerSeries.coeff (m + 1 + 1) F
          = PowerSeries.coeff (m + 1 + 1) F *
              ((((m + 1 : ℕ) + 1 : R)) * algebraMap ℚ R (1 / ((m + 2 : ℕ) : ℚ))) := by
            rw [hinv, mul_one]
        _ = (PowerSeries.coeff (m + 1 + 1) F * ((m + 1 : ℕ) + 1 : R)) *
              algebraMap ℚ R (1 / ((m + 2 : ℕ) : ℚ)) := by ring
        _ = (PowerSeries.coeff (m + 1 + 1) G * ((m + 1 : ℕ) + 1 : R)) *
              algebraMap ℚ R (1 / ((m + 2 : ℕ) : ℚ)) := by rw [hdiff]
        _ = PowerSeries.coeff (m + 1 + 1) G *
              ((((m + 1 : ℕ) + 1 : R)) * algebraMap ℚ R (1 / ((m + 2 : ℕ) : ℚ))) := by ring
        _ = PowerSeries.coeff (m + 1 + 1) G := by rw [hinv, mul_one]

private lemma degExp_self (a : R) :
    PowerSeries.degExp a a = 1 + PowerSeries.C a * PowerSeries.X := by
  ext m
  cases m with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp [Algebra.smul_def]
    | succ r =>
      have hdesc : degenerateDescFactorial a a (r + 2) = 0 := by
        rw [show r + 2 = (r + 1) + 1 from rfl, degenerateDescFactorial_succ_left, sub_self,
          degenerateDescFactorial_zero_arg_succ, mul_zero]
      simp [PowerSeries.coeff_degExp, hdesc]

/-- Compositional power identity
$\mathrm{PowerSeries.degExp}(-1, u)\!\left(\alpha \cdot
\mathrm{genLogBinomialEGF}(-1, -\alpha)\right) = \mathrm{PowerSeries.degExp}(-1, \alpha u)$,
formalizing $(1 - \alpha w)^{-u} = (1 - X)^{-\alpha u}$ for $w = (1 - (1 - X)^\alpha) / \alpha$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem subst_degExp_neg_one (u α : R) :
    (PowerSeries.degExp (-1) u).subst (PowerSeries.C α * genLogBinomialEGF (-1) (-α)) =
      PowerSeries.degExp (-1) (α * u) := by
  let s : R⟦X⟧ := PowerSeries.C α * genLogBinomialEGF (-1) (-α)
  have hs0 : PowerSeries.constantCoeff s = 0 := by simp [s]
  have hs : PowerSeries.HasSubst s := PowerSeries.HasSubst.of_constantCoeff_zero' hs0
  have h1_sub_s : 1 - s = PowerSeries.degExp (-1) (-α) := by
    have hmul := C_mul_genLogBinomialEGF (-1) (-α)
    rw [map_neg, neg_mul] at hmul
    dsimp only [s]; linear_combination hmul
  have hderiv_s : d⁄dX s = PowerSeries.C α * PowerSeries.degExp (-1) (1 - α) := by
    dsimp only [s]
    rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
      derivative_genLogBinomialEGF]
    congr 2; ring
  have hrel :
      (1 + PowerSeries.C (-1 : R) * PowerSeries.X) * PowerSeries.degExp (-1) (1 - α) =
        PowerSeries.degExp (-1) (-α) := by
    rw [← degExp_self, ← PowerSeries.degExp_add]
    congr 1; ring
  have hode_F : (1 + PowerSeries.C (-1 : R) * PowerSeries.X) *
        d⁄dX ((PowerSeries.degExp (-1) u).subst s) =
      PowerSeries.C (α * u) * (PowerSeries.degExp (-1) u).subst s := by
    have hode_u := one_add_C_mul_X_mul_derivative_degExp (-1) u
    have hsub_ode := congrArg (PowerSeries.subst s) hode_u
    have hone : (1 : R⟦X⟧) = PowerSeries.C 1 := (map_one PowerSeries.C).symm
    rw [PowerSeries.subst_mul hs, PowerSeries.subst_add hs, PowerSeries.subst_mul hs,
      hone, PowerSeries.subst_C, PowerSeries.subst_C, PowerSeries.subst_X hs,
      PowerSeries.subst_mul hs, PowerSeries.subst_C] at hsub_ode
    have h1s : MvPowerSeries.C (1 : R) + MvPowerSeries.C (-1 : R) * s =
        PowerSeries.degExp (-1) (-α) := by
      change (1 : R⟦X⟧) + PowerSeries.C (-1 : R) * s = PowerSeries.degExp (-1) (-α)
      rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]; exact h1_sub_s
    have hCu : (MvPowerSeries.C u : R⟦X⟧) = PowerSeries.C u := rfl
    rw [h1s, hCu] at hsub_ode
    rw [PowerSeries.derivative_subst hs, hderiv_s]
    calc (1 + PowerSeries.C (-1 : R) * PowerSeries.X) *
            ((d⁄dX (PowerSeries.degExp (-1) u)).subst s *
              (PowerSeries.C α * PowerSeries.degExp (-1) (1 - α)))
        = PowerSeries.C α *
            (((1 + PowerSeries.C (-1 : R) * PowerSeries.X) * PowerSeries.degExp (-1) (1 - α)) *
              (d⁄dX (PowerSeries.degExp (-1) u)).subst s) := by ring
      _ = PowerSeries.C α * (PowerSeries.C u * (PowerSeries.degExp (-1) u).subst s) := by
          rw [hrel, hsub_ode]
      _ = PowerSeries.C (α * u) * (PowerSeries.degExp (-1) u).subst s := by rw [map_mul, mul_assoc]
  refine eq_of_one_add_C_mul_X_mul_derivative_eq hode_F
    (one_add_C_mul_X_mul_derivative_degExp (-1) (α * u)) ?_
  have hs_mv : MvPowerSeries.constantCoeff s = 0 := by
    simpa only [PowerSeries.constantCoeff_eq] using hs0
  rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hs_mv,
    PowerSeries.constantCoeff_degExp, PowerSeries.constantCoeff_degExp]
  simp

private lemma one_add_C_mul_X_mul_derivative_hsuShiueEGF (a b c : R) (k : ℕ) :
    (1 + PowerSeries.C a * PowerSeries.X) *
        d⁄dX (PowerSeries.degExp a c *
          (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) • genLogBinomialEGF a b ^ (k + 1))) =
      PowerSeries.C (((k + 1 : ℕ) : R) * b + c) *
          (PowerSeries.degExp a c *
            (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) • genLogBinomialEGF a b ^ (k + 1))) +
        PowerSeries.degExp a c *
          (algebraMap ℚ R (1 / (k.factorial : ℚ)) • genLogBinomialEGF a b ^ k) := by
  let g := PowerSeries.degExp a c
  let h := genLogBinomialEGF a b
  have hg' : (1 + PowerSeries.C a * PowerSeries.X) * d⁄dX g = PowerSeries.C c * g :=
    one_add_C_mul_X_mul_derivative_degExp a c
  have hh' : (1 + PowerSeries.C a * PowerSeries.X) * d⁄dX h = 1 + PowerSeries.C b * h := by
    rw [derivative_genLogBinomialEGF, ← degExp_self, ← PowerSeries.degExp_add,
      show a + (b - a) = b by ring, C_mul_genLogBinomialEGF]
    ring
  have hpow' : d⁄dX (h ^ (k + 1)) = PowerSeries.C ((k + 1 : ℕ) : R) * (h ^ k * d⁄dX h) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ h (k + 1), Derivation.leibniz, ih]
      simp only [smul_eq_mul, map_natCast]
      push_cast
      rw [pow_succ h k]
      ring
  have hsmul1 : algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) • h ^ (k + 1) =
      PowerSeries.C (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ))) * h ^ (k + 1) :=
    PowerSeries.smul_eq_C_mul _ _
  have hsmul0 : algebraMap ℚ R (1 / (k.factorial : ℚ)) • h ^ k =
      PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) * h ^ k :=
    PowerSeries.smul_eq_C_mul _ _
  dsimp only [g, h] at *
  rw [hsmul1, hsmul0, Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_C,
    smul_zero, add_zero, hpow', smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hfac : PowerSeries.C (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ))) *
        PowerSeries.C ((k + 1 : ℕ) : R) =
      PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) := by
    rw [← map_mul]
    congr 1
    have h := inv_factorial_mul_natCast_succ (R := R) k
    simpa only [Nat.cast_add, Nat.cast_one] using h
  calc (1 + PowerSeries.C a * PowerSeries.X) *
          (PowerSeries.degExp a c *
              (PowerSeries.C (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ))) *
                (PowerSeries.C ((k + 1 : ℕ) : R) *
                  (genLogBinomialEGF a b ^ k * d⁄dX (genLogBinomialEGF a b)))) +
            PowerSeries.C (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ))) *
              genLogBinomialEGF a b ^ (k + 1) * d⁄dX (PowerSeries.degExp a c))
      = PowerSeries.degExp a c *
            (PowerSeries.C (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ))) *
              PowerSeries.C ((k + 1 : ℕ) : R)) *
            genLogBinomialEGF a b ^ k *
            ((1 + PowerSeries.C a * PowerSeries.X) * d⁄dX (genLogBinomialEGF a b)) +
          PowerSeries.C (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ))) *
            genLogBinomialEGF a b ^ (k + 1) *
            ((1 + PowerSeries.C a * PowerSeries.X) * d⁄dX (PowerSeries.degExp a c)) := by ring
    _ = PowerSeries.degExp a c * PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
            genLogBinomialEGF a b ^ k * (1 + PowerSeries.C b * genLogBinomialEGF a b) +
          PowerSeries.C (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ))) *
            genLogBinomialEGF a b ^ (k + 1) * (PowerSeries.C c * PowerSeries.degExp a c) := by
        rw [hfac, hh', hg']
    _ = PowerSeries.degExp a c * PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
            genLogBinomialEGF a b ^ k +
          PowerSeries.degExp a c *
            ((PowerSeries.C (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ))) *
                PowerSeries.C ((k + 1 : ℕ) : R)) *
              PowerSeries.C b * genLogBinomialEGF a b ^ (k + 1)) +
          PowerSeries.C c * PowerSeries.degExp a c *
            (PowerSeries.C (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ))) *
              genLogBinomialEGF a b ^ (k + 1)) := by
        rw [hfac, pow_succ]
        ring
    _ = PowerSeries.C (((k + 1 : ℕ) : R) * b + c) *
            (PowerSeries.degExp a c *
              (PowerSeries.C (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ))) *
                genLogBinomialEGF a b ^ (k + 1))) +
          PowerSeries.degExp a c *
            (PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
              genLogBinomialEGF a b ^ k) := by
        rw [map_add, map_mul]
        ring

/-- Column EGF Theorem (Hsu and Shiue, 1998):
$n!\, [X^n]\!\left((1 + a X)^{c / a}\, \frac{1}{k!}
\left(\frac{(1 + a X)^{b / a} - 1}{b}\right)^k\right) = S(n, k; a, b, c)$. -/
theorem factorial_mul_coeff_hsuShiueEGF (a b c : R) (n k : ℕ) :
    (n.factorial : R) *
        PowerSeries.coeff n
          (PowerSeries.degExp a c *
            (algebraMap ℚ R (1 / (k.factorial : ℚ)) • genLogBinomialEGF a b ^ k)) =
      hsuShiueStirling a b c n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [pow_succ]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero, map_one, pow_zero,
        mul_one, PowerSeries.coeff_degExp, Algebra.smul_def, ← one_div, hsuShiueStirling_col_zero]
      rw [← mul_assoc, natCast_factorial_mul_inv_factorial, one_mul]
    | succ k =>
      let G := fun m ↦ PowerSeries.degExp a c *
        (algebraMap ℚ R (1 / (m.factorial : ℚ)) • genLogBinomialEGF a b ^ m)
      have hode := congrArg (PowerSeries.coeff n)
        (one_add_C_mul_X_mul_derivative_hsuShiueEGF a b c k)
      change PowerSeries.coeff n ((1 + PowerSeries.C a * PowerSeries.X) * d⁄dX (G (k + 1))) =
        PowerSeries.coeff n
          (PowerSeries.C (((k + 1 : ℕ) : R) * b + c) * G (k + 1) + G k) at hode
      cases n with
      | zero =>
        simp only [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, PowerSeries.coeff_derivative,
          Nat.cast_zero, zero_add, mul_one, Nat.factorial_one, Nat.cast_one, one_mul] at hode ⊢
        have ih1 := ih (k + 1)
        have ih0 := ih k
        simp only [Nat.factorial_zero, Nat.cast_one, one_mul] at ih1 ih0
        rw [hode, ih1, ih0, hsuShiueStirling_succ_succ]
        push_cast
        ring
      | succ m =>
        simp only [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hode
        have ih1 : ((m + 1).factorial : R) * PowerSeries.coeff (m + 1) (G (k + 1)) =
            hsuShiueStirling a b c (m + 1) (k + 1) := ih (k + 1)
        have ih0 : ((m + 1).factorial : R) * PowerSeries.coeff (m + 1) (G k) =
            hsuShiueStirling a b c (m + 1) k := ih k
        have hfac_succ :
            ((m + 1 + 1).factorial : R) * PowerSeries.coeff (m + 1 + 1) (G (k + 1)) =
              ((m + 1).factorial : R) *
                (PowerSeries.coeff (m + 1 + 1) (G (k + 1)) * (↑(m + 1) + 1)) := by
          rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Nat.factorial_succ (m + 1)]
          push_cast
          ring
        have hcast_m : ((m : R) + 1) = ((m + 1 : ℕ) : R) := by push_cast; ring
        change ((m + 1 + 1).factorial : R) * PowerSeries.coeff (m + 1 + 1) (G (k + 1)) = _
        rw [hfac_succ, hsuShiueStirling_succ_succ a b c (m + 1) k]
        linear_combination ((m + 1).factorial : R) * hode + ih0 +
          (((k + 1 : ℕ) : R) * b + c - ((m + 1 : ℕ) : R) * a) * ih1 -
          a * (((m + 1).factorial : R) * PowerSeries.coeff (m + 1) (G (k + 1))) * hcast_m

/-- Partial Bell Polynomial Identity at $c = 0$:
$S(n, k; a, b, 0) =
B_{n, k}\bigl((b - a)_{0, a}, (b - a)_{1, a}, \dots\bigr)$. -/
theorem hsuShiueStirling_zero_eq_partialBellPoly (a b : R) (n k : ℕ) :
    hsuShiueStirling a b 0 n k =
      partialBellPoly n k (fun i ↦ degenerateDescFactorial a (b - a) (i - 1)) := by
  rw [← factorial_mul_coeff_hsuShiueEGF a b 0 n k, PowerSeries.degExp_zero_right, one_mul,
    genLogBinomialEGF_apply, PowerSeries.inv_factorial_smul_mk_pow_eq_mk_partialBellPoly,
    PowerSeries.coeff_mk, ← mul_assoc, natCast_factorial_mul_inv_factorial, one_mul]

/-- Parameter-shift convolution identity:
$S(m, l; a, b, c) = \sum_{r=0}^{m} \binom{m}{r} S(r, l; a, b, 0)\, (c)_{m - r, a}$. -/
theorem hsuShiueStirling_eq_sum_choose_mul_zero (a b c : R) (m l : ℕ) :
    hsuShiueStirling a b c m l =
      ∑ r ∈ Finset.range (m + 1),
        (m.choose r : R) * hsuShiueStirling a b 0 r l * degenerateDescFactorial a c (m - r) := by
  rw [← factorial_mul_coeff_hsuShiueEGF a b c m l, mul_comm (PowerSeries.degExp a c),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hr_egf := factorial_mul_coeff_hsuShiueEGF a b 0 r l
  rw [PowerSeries.degExp_zero_right, one_mul] at hr_egf
  have hc_coeff : PowerSeries.coeff r
        (algebraMap ℚ R (1 / (l.factorial : ℚ)) • genLogBinomialEGF a b ^ l) =
      algebraMap ℚ R (1 / (r.factorial : ℚ)) * hsuShiueStirling a b 0 r l := by
    rw [← hr_egf, ← mul_assoc, ← map_natCast (algebraMap ℚ R) r.factorial, ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), map_one, one_mul]
  rw [hc_coeff, PowerSeries.coeff_degExp, Algebra.smul_def, ← one_div]
  have hq := inv_factorial_mul_inv_factorial_eq_choose (R := R) hrm
  have hfac := natCast_factorial_mul_inv_factorial (R := R) m
  calc (m.factorial : R) *
          (algebraMap ℚ R (1 / (r.factorial : ℚ)) * hsuShiueStirling a b 0 r l *
            (algebraMap ℚ R (1 / ((m - r).factorial : ℚ)) * degenerateDescFactorial a c (m - r)))
      = (m.factorial : R) *
          ((algebraMap ℚ R (1 / (r.factorial : ℚ)) *
              algebraMap ℚ R (1 / ((m - r).factorial : ℚ))) *
            hsuShiueStirling a b 0 r l * degenerateDescFactorial a c (m - r)) := by ring
    _ = ((m.factorial : R) * algebraMap ℚ R (1 / (m.factorial : ℚ))) *
          ((m.choose r : R) * hsuShiueStirling a b 0 r l *
            degenerateDescFactorial a c (m - r)) := by
        rw [hq]
        ring
    _ = (m.choose r : R) * hsuShiueStirling a b 0 r l * degenerateDescFactorial a c (m - r) := by
        rw [hfac, one_mul]

/-- He's Binomial Expansion (He, 2013):
$k!\, (-b)^k\, S(n, k; a, b, c) =
\sum_{j=0}^{k} (-1)^j \binom{k}{j} (c + j b)_{n, a}$. -/
theorem factorial_mul_neg_pow_mul_hsuShiueStirling (a b c : R) (n k : ℕ) :
    (k.factorial : R) * (-b) ^ k * hsuShiueStirling a b c n k =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : R) ^ j * (k.choose j : R) * degenerateDescFactorial a (c + (j : R) * b) n := by
  rw [← factorial_mul_coeff_hsuShiueEGF a b c n k]
  have hpow : (k.factorial : R) * (-b) ^ k *
        PowerSeries.coeff n
          (PowerSeries.degExp a c *
            (algebraMap ℚ R (1 / (k.factorial : ℚ)) • genLogBinomialEGF a b ^ k)) =
      PowerSeries.coeff n (PowerSeries.degExp a c * (1 - PowerSeries.degExp a b) ^ k) := by
    rw [← PowerSeries.coeff_C_mul]
    congr 1
    rw [map_mul, map_pow, map_neg]
    have hsmul : algebraMap ℚ R (1 / (k.factorial : ℚ)) • genLogBinomialEGF a b ^ k =
        PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) * genLogBinomialEGF a b ^ k :=
      PowerSeries.smul_eq_C_mul _ _
    have hfac : PowerSeries.C (k.factorial : R) *
          PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) = 1 := by
      rw [← map_mul, natCast_factorial_mul_inv_factorial, map_one]
    have h1sub : (-PowerSeries.C b * genLogBinomialEGF a b) ^ k =
        (1 - PowerSeries.degExp a b) ^ k := by
      congr 1
      have hmul := C_mul_genLogBinomialEGF a b
      linear_combination -hmul
    calc PowerSeries.C (k.factorial : R) * (-PowerSeries.C b) ^ k *
            (PowerSeries.degExp a c *
              (algebraMap ℚ R (1 / (k.factorial : ℚ)) • genLogBinomialEGF a b ^ k))
        = (PowerSeries.C (k.factorial : R) *
              PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ)))) *
            PowerSeries.degExp a c * (-PowerSeries.C b * genLogBinomialEGF a b) ^ k := by
          rw [hsmul, mul_pow]
          ring
      _ = PowerSeries.degExp a c * (1 - PowerSeries.degExp a b) ^ k := by
          rw [hfac, one_mul, h1sub]
  have hlhs : (k.factorial : R) * (-b) ^ k *
        ((n.factorial : R) *
          PowerSeries.coeff n
            (PowerSeries.degExp a c *
              (algebraMap ℚ R (1 / (k.factorial : ℚ)) • genLogBinomialEGF a b ^ k))) =
      (n.factorial : R) *
        PowerSeries.coeff n (PowerSeries.degExp a c * (1 - PowerSeries.degExp a b) ^ k) := by
    rw [← hpow]
    ring
  rw [hlhs]
  have hexp : PowerSeries.degExp a c * (1 - PowerSeries.degExp a b) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        PowerSeries.C ((-1 : R) ^ j * (k.choose j : R)) *
          PowerSeries.degExp a (c + (j : R) * b) := by
    rw [sub_eq_add_neg, add_comm (1 : R⟦X⟧), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul (PowerSeries.degExp a b), mul_pow,
      ← degExp_natMul, PowerSeries.degExp_add, map_mul, map_pow, map_neg, map_one,
      map_natCast]
    ring
  rw [hexp, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_degExp, Algebra.smul_def, ← one_div]
  have hfac := natCast_factorial_mul_inv_factorial (R := R) n
  calc (n.factorial : R) *
          ((-1 : R) ^ j * (k.choose j : R) *
            (algebraMap ℚ R (1 / (n.factorial : ℚ)) *
              degenerateDescFactorial a (c + (j : R) * b) n))
      = ((n.factorial : R) * algebraMap ℚ R (1 / (n.factorial : ℚ))) *
          ((-1 : R) ^ j * (k.choose j : R) *
            degenerateDescFactorial a (c + (j : R) * b) n) := by ring
    _ = (-1 : R) ^ j * (k.choose j : R) * degenerateDescFactorial a (c + (j : R) * b) n := by
        rw [hfac, one_mul]

/-- Reversed-index corollary at $(a, b, c) = (-1, -\alpha, \theta + k \alpha)$:
$k!\, \alpha^k\, S(n, k; -1, -\alpha, \theta + k \alpha) =
\sum_{j=0}^{k} (-1)^{k - j} \binom{k}{j} \langle \theta + j \alpha \rangle_{n, 1}$. -/
theorem factorial_mul_pow_mul_hsuShiueStirling_neg_one (θ α : R) (n k : ℕ) :
    (k.factorial : R) * α ^ k * hsuShiueStirling (-1) (-α) (θ + (k : R) * α) n k =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - j) * (k.choose j : R) *
          degenerateAscFactorial 1 (θ + (j : R) * α) n := by
  have h := factorial_mul_neg_pow_mul_hsuShiueStirling (-1) (-α) (θ + (k : R) * α) n k
  rw [neg_neg] at h
  rw [h, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : k + 1 - 1 - j = k - j := by omega
  simp only [hsub, Nat.choose_symm hjk, ← degenerateAscFactorial_eq_degenerateDescFactorial_neg]
  congr 2
  have hcast : ((k - j : ℕ) : R) = (k : R) - (j : R) := Nat.cast_sub hjk
  rw [hcast]
  ring

/-! ### 4. Non-Vacuity and Separation Witnesses -/

/-- Non-vacuity and separation witness on `ℚ`: verifies concrete evaluations of
`Combinatorics.degenerateAscFactorial`, `degenerateDescFactorial`, and
`Combinatorics.hsuShiueStirling`, and confirms that distinct parameter triples $(a, b, c)$ produce
distinct triangular entries at $(n, k) = (3, 2)$. -/
theorem exists_hsuShiueStirling_witness :
    Nontrivial ℚ ∧ Nontrivial ℚ⟦X⟧ ∧
      degenerateAscFactorial (3 : ℚ) 2 3 = 80 ∧
      degenerateDescFactorial (2 : ℚ) 5 3 = 15 ∧
      hsuShiueStirling (1 : ℚ) 2 3 2 1 = 7 ∧
      hsuShiueStirling (1 : ℚ) 0 0 3 2 = -3 ∧
      hsuShiueStirling (-1 : ℚ) 1 0 3 2 = 6 ∧
      hsuShiueStirling (1 : ℚ) 0 0 3 2 ≠ hsuShiueStirling (-1 : ℚ) 1 0 3 2 := by
  have hasc : degenerateAscFactorial (3 : ℚ) 2 3 = 80 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, degenerateAscFactorial_succ,
      show (2 : ℕ) = 1 + 1 from rfl, degenerateAscFactorial_succ, degenerateAscFactorial_one]
    norm_num
  have hdesc : degenerateDescFactorial (2 : ℚ) 5 3 = 15 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, degenerateDescFactorial_succ,
      show (2 : ℕ) = 1 + 1 from rfl, degenerateDescFactorial_succ, degenerateDescFactorial_one]
    norm_num
  have hs123 : hsuShiueStirling (1 : ℚ) 2 3 2 1 = 7 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, show (1 : ℕ) = 0 + 1 from rfl,
      hsuShiueStirling_succ_succ, hsuShiueStirling_succ_zero, hsuShiueStirling_zero_zero,
      hsuShiueStirling_self]
    norm_num
  have hs1 : hsuShiueStirling (1 : ℚ) 0 0 3 2 = -3 := by
    rw [hsuShiueStirling_one_zero_zero]
    simp [Nat.signedStirlingFirst_def, Nat.stirlingFirst]
  have hlah : hsuShiueStirling (-1 : ℚ) 1 0 3 2 = 6 := by
    rw [hsuShiueStirling_neg_one_one_zero]
    have h32 := Nat.exists_stirling_inversion_witness_int.2.2.1
    exact_mod_cast h32
  refine ⟨inferInstance, inferInstance, hasc, hdesc, hs123, hs1, hlah, ?_⟩
  rw [hs1, hlah]
  norm_num

end GeneratingSeries

end Combinatorics
