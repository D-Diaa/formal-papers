/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.LinearAlgebra.Dimension.Constructions

import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dedekind Psi Index, Sturm Valence Threshold, and Finite-Prefix Determination

Arithmetic and linear-algebraic foundations for the Dedekind index function
$$\psi(N) = \frac{N}{\prod_{p \mid N} p} \prod_{p \mid N} (p + 1)
  = [\mathrm{SL}_2(\mathbb{Z}) : \Gamma_0(N)]$$
and Sturm's finite Fourier-prefix basis bound for modular forms of weight $\kappa$ and congruence
level $N$:

1. **Squarefree radical and Dedekind $\psi(N)$**: divisibility, positivity, coprime
   multiplicativity (`squarefreeRadical_coprime_mul`, `dedekindPsi_coprime_mul`), prime and
   prime-power evaluations (`dedekindPsi_prime`, `dedekindPsi_prime_pow`), unimodular bottom-row
   factorization $|\{(c, d) \in \{0, \dots, N - 1\}^2 : \gcd(\gcd(c, d), N) = 1\}| =
   \varphi(N)\,\psi(N)$ (`unimodularRowCount_eq_totient_mul_psi`), and sharp two-sided bounds
   $N \le \psi(N) \le N^2$ (`le_dedekindPsi`, `dedekindPsi_le_sq`).
2. **Sturm valence slope, prefix truncation, and dimension bound**: monotonicity and quadratic
   upper bounds (`sturmBasisDim_mono_left`, `sturmBasisDim_le_mul_sq_add_one`,
   `dedekindPsi_and_sturmBasisDim_le`), together with injectivity of `prefixTruncLinearMap` and
     finite
   dimensionality `Module.finrank K M ≤ sturmBasisDim κ N ≤ κ * (N ^ 2 + 1)` on any submodule
   satisfying the Sturm vanishing law (`sturm_submodule_finrank_bound`).
3. **Closed ground evaluations and hypothesis sharpness**: explicit evaluations at levels
   $N \in \{1, 2, 3, 4, 6, 12\}$ and weights $\kappa \in \{2, 4, 12\}$, plus sharpness witnesses
   for $1 \le \kappa$, coprimality in $\psi(m n) = \psi(m)\psi(n)$, and the $+ 1$ offset in
   `sturmBasisDim`.

## Main declarations

- `SturmBasisBound.squarefreeRadical`,
  `SturmBasisBound.dedekindPsi`,
  `SturmBasisBound.unimodularRowCount`.
- `SturmBasisBound.dedekindPsi_coprime_mul`,
  `SturmBasisBound.unimodularRowCount_eq_totient_mul_psi`,
  `SturmBasisBound.le_dedekindPsi`,
  `SturmBasisBound.dedekindPsi_le_sq`.
- `SturmBasisBound.sturmValenceSlope`,
  `SturmBasisBound.sturmBasisDim`,
  `SturmBasisBound.prefixTruncLinearMap`,
  `SturmBasisBound.sturmBasisSpike`.
-
  `SturmBasisBound.sturm_submodule_finrank_bound`,
  `SturmBasisBound.dedekindPsi_and_sturmBasisDim_le`.

## References

- J. Sturm, *On the congruence of modular forms*, Lecture Notes in Math. **1240** (1987), 275–280.
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Math. **228**,
  Springer, 2005, Section 1.2.
-/

public section

open Finset Complex
open scoped BigOperators Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.SturmBasisBound

/-! ### Section 1: Squarefree Radical, Dedekind $\psi(N)$, and Unimodular Rows -/

/-- The squarefree radical $\mathrm{rad}(N) = \prod_{p \in N.\mathrm{primeFactors}} p$ of a
natural number $N$. -/
@[expose] def squarefreeRadical (N : ℕ) : ℕ :=
  ∏ p ∈ N.primeFactors, p

/-- Dedekind's arithmetic function
$\psi(N) = (N / \mathrm{rad}(N)) \prod_{p \in N.\mathrm{primeFactors}} (p + 1)$, which equals the
projective congruence subgroup index $[\mathrm{SL}_2(\mathbb{Z}) : \Gamma_0(N)]$ for $N \ge 1$. -/
@[expose] def dedekindPsi (N : ℕ) : ℕ :=
  (N / squarefreeRadical N) * ∏ p ∈ N.primeFactors, (p + 1)

/-- Number of unimodular pairs $(c, d) \in \{0, \dots, N - 1\}^2$ satisfying
$\gcd(\gcd(c, d), N) = 1$, representing primitive bottom rows of matrices in
$\mathrm{SL}_2(\mathbb{Z} / N\mathbb{Z})$ before quotienting by
$(\mathbb{Z} / N\mathbb{Z})^\times$. -/
@[expose] def unimodularRowCount (N : ℕ) : ℕ :=
  ((Finset.range N ×ˢ Finset.range N).filter
    (fun v ↦ Nat.Coprime (Nat.gcd v.1 v.2) N)).card

/-- The squarefree radical $\mathrm{rad}(N)$ divides $N$ for every $N : \mathbb{N}$. -/
theorem squarefreeRadical_dvd (N : ℕ) : squarefreeRadical N ∣ N :=
  Nat.prod_primeFactors_dvd N

/-- For $1 \le N$, the squarefree radical satisfies $1 \le \mathrm{rad}(N) \le N$. -/
theorem squarefreeRadical_pos {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ squarefreeRadical N ∧ squarefreeRadical N ≤ N := by
  have hpos : 0 < squarefreeRadical N := by
    unfold squarefreeRadical
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).pos
  have hle : squarefreeRadical N ≤ N :=
    Nat.le_of_dvd (by omega) (squarefreeRadical_dvd N)
  exact ⟨by omega, hle⟩

private theorem disjoint_factors_coprime {m n : ℕ} (hmn : Nat.Coprime m n) :
    Disjoint m.primeFactors n.primeFactors := by
  rw [Finset.disjoint_left]
  intro p hpm hpn
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
  have hdm : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
  have hdn : p ∣ n := Nat.dvd_of_mem_primeFactors hpn
  have hdg : p ∣ Nat.gcd m n := Nat.dvd_gcd hdm hdn
  rw [hmn.gcd_eq_one] at hdg
  exact hp.not_dvd_one hdg

private theorem prod_factors_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : Nat.Coprime m n) (f : ℕ → ℕ) :
    (∏ p ∈ (m * n).primeFactors, f p) =
      (∏ p ∈ m.primeFactors, f p) * ∏ p ∈ n.primeFactors, f p := by
  have hunion : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
    Nat.primeFactors_mul hm hn
  rw [hunion]
  exact Finset.prod_union (disjoint_factors_coprime hmn)

/-- Multiplicativity of `squarefreeRadical` on nonzero coprime natural numbers. -/
theorem squarefreeRadical_coprime_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : Nat.Coprime m n) :
    squarefreeRadical (m * n) = squarefreeRadical m * squarefreeRadical n :=
  prod_factors_coprime hm hn hmn (fun p ↦ p)

/-- Evaluation of Dedekind's $\psi$ function at $N = 0$. -/
@[simp]
theorem dedekindPsi_zero : dedekindPsi 0 = 0 := by
  unfold dedekindPsi squarefreeRadical
  simp

/-- Evaluation of Dedekind's $\psi$ function at $N = 1$. -/
@[simp]
theorem dedekindPsi_one : dedekindPsi 1 = 1 := by
  unfold dedekindPsi squarefreeRadical
  simp

/-- At any prime $p$, Dedekind's $\psi(p)$ equals $p + 1 = |\mathbb{P}^1(\mathbb{F}_p)|$. -/
theorem dedekindPsi_prime {p : ℕ} (hp : p.Prime) :
    dedekindPsi p = p + 1 := by
  unfold dedekindPsi squarefreeRadical
  rw [hp.primeFactors]
  simp [Nat.div_self hp.pos]

/-- At any prime power $p^k$ with $1 \le k$, Dedekind's $\psi(p^k)$ equals $p^{k - 1}(p + 1)$. -/
theorem dedekindPsi_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    dedekindPsi (p ^ k) = p ^ (k - 1) * (p + 1) := by
  have hk0 : k ≠ 0 := by omega
  unfold dedekindPsi squarefreeRadical
  rw [Nat.primeFactors_pow p hk0, hp.primeFactors]
  simp only [Finset.prod_singleton]
  have hpow : p ^ k = p ^ (k - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [hpow, Nat.mul_div_cancel _ hp.pos]

private theorem psi_radical_eq (N : ℕ) :
    dedekindPsi N * squarefreeRadical N = N * ∏ p ∈ N.primeFactors, (p + 1) := by
  unfold dedekindPsi
  calc
    (N / squarefreeRadical N) * (∏ p ∈ N.primeFactors, (p + 1)) * squarefreeRadical N
        = ((N / squarefreeRadical N) * squarefreeRadical N) *
            ∏ p ∈ N.primeFactors, (p + 1) := by ring
    _ = N * ∏ p ∈ N.primeFactors, (p + 1) := by
        rw [Nat.div_mul_cancel (squarefreeRadical_dvd N)]

/-- Coprime multiplicativity of Dedekind's $\psi$ function: for $1 \le m$, $1 \le n$, and
$\gcd(m, n) = 1$, one has $\psi(m n) = \psi(m) \psi(n)$. -/
theorem dedekindPsi_coprime_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : Nat.Coprime m n) :
    dedekindPsi (m * n) = dedekindPsi m * dedekindPsi n := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hrm : 1 ≤ squarefreeRadical m := (squarefreeRadical_pos hm).1
  have hrn : 1 ≤ squarefreeRadical n := (squarefreeRadical_pos hn).1
  have hpos : 0 < squarefreeRadical m * squarefreeRadical n := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← squarefreeRadical_coprime_mul hm0 hn0 hmn]
  rw [psi_radical_eq (m * n)]
  rw [prod_factors_coprime hm0 hn0 hmn (fun p ↦ p + 1)]
  calc
    m * n * ((∏ p ∈ m.primeFactors, (p + 1)) * ∏ p ∈ n.primeFactors, (p + 1))
        = (m * ∏ p ∈ m.primeFactors, (p + 1)) *
            (n * ∏ p ∈ n.primeFactors, (p + 1)) := by ring
    _ = (dedekindPsi m * squarefreeRadical m) *
          (dedekindPsi n * squarefreeRadical n) := by
        rw [← psi_radical_eq m, ← psi_radical_eq n]
    _ = dedekindPsi m * dedekindPsi n *
          squarefreeRadical (m * n) := by
        rw [squarefreeRadical_coprime_mul hm0 hn0 hmn]
        ring

private theorem coprime_gcd_mod (x y d : ℕ) :
    Nat.Coprime (Nat.gcd (x % d) (y % d)) d ↔ Nat.Coprime (Nat.gcd x y) d := by
  rw [← not_iff_not]
  rw [Nat.Prime.not_coprime_iff_dvd, Nat.Prime.not_coprime_iff_dvd]
  constructor
  · rintro ⟨p, hp, hpg, hpd⟩
    rw [Nat.dvd_gcd_iff] at hpg
    have hpx : p ∣ x := by
      have hdiv : d * (x / d) + x % d = x := Nat.div_add_mod x d
      have h1 : p ∣ d * (x / d) + x % d :=
        dvd_add (dvd_mul_of_dvd_left hpd (x / d)) hpg.1
      rwa [hdiv] at h1
    have hpy : p ∣ y := by
      have hdiv : d * (y / d) + y % d = y := Nat.div_add_mod y d
      have h1 : p ∣ d * (y / d) + y % d :=
        dvd_add (dvd_mul_of_dvd_left hpd (y / d)) hpg.2
      rwa [hdiv] at h1
    exact ⟨p, hp, Nat.dvd_gcd hpx hpy, hpd⟩
  · rintro ⟨p, hp, hpg, hpd⟩
    rw [Nat.dvd_gcd_iff] at hpg
    have hpx : p ∣ x % d := (Nat.dvd_mod_iff hpd).mpr hpg.1
    have hpy : p ∣ y % d := (Nat.dvd_mod_iff hpd).mpr hpg.2
    exact ⟨p, hp, Nat.dvd_gcd hpx hpy, hpd⟩

private theorem coprime_mul_right_iff (a m n : ℕ) :
    Nat.Coprime a (m * n) ↔ Nat.Coprime a m ∧ Nat.Coprime a n := by
  constructor
  · intro h
    exact ⟨h.coprime_mul_right_right, h.coprime_mul_left_right⟩
  · rintro ⟨hm, hn⟩
    exact Nat.Coprime.mul_right hm hn

private theorem unimodular_one : unimodularRowCount 1 = 1 := by
  unfold unimodularRowCount
  have hr : Finset.range 1 ×ˢ Finset.range 1 = {(0, 0)} := by
    ext ⟨a, b⟩
    simp
  rw [hr]
  simp

private theorem unimodular_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    unimodularRowCount (p ^ k) = (p ^ k).totient * dedekindPsi (p ^ k) := by
  unfold unimodularRowCount
  let U : Finset (ℕ × ℕ) := Finset.range (p ^ k) ×ˢ Finset.range (p ^ k)
  have hpred :
      U.filter (fun v ↦ Nat.Coprime (Nat.gcd v.1 v.2) (p ^ k)) =
        U.filter (fun v ↦ ¬ (p ∣ v.1 ∧ p ∣ v.2)) := by
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hv, hcop⟩
      refine ⟨hv, ?_⟩
      rw [Nat.coprime_pow_right_iff hk, Nat.coprime_comm, hp.coprime_iff_not_dvd,
        Nat.dvd_gcd_iff] at hcop
      exact hcop
    · rintro ⟨hv, hnd⟩
      refine ⟨hv, ?_⟩
      rw [Nat.coprime_pow_right_iff hk, Nat.coprime_comm, hp.coprime_iff_not_dvd,
        Nat.dvd_gcd_iff]
      exact hnd
  rw [hpred]
  have hpart :
      (U.filter (fun v ↦ p ∣ v.1 ∧ p ∣ v.2)).card +
        (U.filter (fun v ↦ ¬ (p ∣ v.1 ∧ p ∣ v.2))).card = U.card :=
    Finset.card_filter_add_card_filter_not (fun v : ℕ × ℕ ↦ p ∣ v.1 ∧ p ∣ v.2)
  have hUcard : U.card = p ^ k * p ^ k := by
    simp [U]
  have hk1 : 1 ≤ k := hk
  have hpow : p * p ^ (k - 1) = p ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
  let W : Finset (ℕ × ℕ) := Finset.range (p ^ (k - 1)) ×ˢ Finset.range (p ^ (k - 1))
  have hbad : (U.filter (fun v ↦ p ∣ v.1 ∧ p ∣ v.2)).card = W.card := by
    symm
    apply Finset.card_bij (fun w _ ↦ (p * w.1, p * w.2))
    · intro w hw
      simp only [W, Finset.mem_product, Finset.mem_range] at hw
      simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      have h1 : p * w.1 < p ^ k := by
        rw [← hpow]
        exact Nat.mul_lt_mul_of_pos_left hw.1 hp.pos
      have h2 : p * w.2 < p ^ k := by
        rw [← hpow]
        exact Nat.mul_lt_mul_of_pos_left hw.2 hp.pos
      exact ⟨⟨h1, h2⟩, dvd_mul_right p w.1, dvd_mul_right p w.2⟩
    · intro w₁ _ w₂ _ heq
      simp only [Prod.mk.injEq] at heq
      ext
      · exact Nat.mul_left_cancel hp.pos heq.1
      · exact Nat.mul_left_cancel hp.pos heq.2
    · intro v hv
      simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hv
      rcases hv with ⟨⟨hv1, hv2⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨(a, b), ?_, ?_⟩
      · simp only [W, Finset.mem_product, Finset.mem_range]
        rw [ha, ← hpow] at hv1
        rw [hb, ← hpow] at hv2
        exact ⟨lt_of_mul_lt_mul_left hv1 (Nat.zero_le p),
          lt_of_mul_lt_mul_left hv2 (Nat.zero_le p)⟩
      · exact Prod.ext ha.symm hb.symm
  have hWcard : W.card = p ^ (k - 1) * p ^ (k - 1) := by
    simp [W]
  rw [Nat.totient_prime_pow hp hk, dedekindPsi_prime_pow hp hk1]
  have halg :
      (p ^ (k - 1) * (p - 1)) * (p ^ (k - 1) * (p + 1)) +
        p ^ (k - 1) * p ^ (k - 1) = p ^ k * p ^ k := by
    rw [← hpow]
    rcases p with _ | d
    · exact absurd rfl hp.ne_zero
    · have hd1 : d + 1 - 1 = d := by omega
      have hd2 : d + 1 + 1 = d + 2 := by omega
      rw [hd1, hd2]
      ring
  omega

private theorem unimodular_coprime_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : Nat.Coprime m n) :
    unimodularRowCount (m * n) = unimodularRowCount m * unimodularRowCount n := by
  unfold unimodularRowCount
  let S : ℕ → Finset (ℕ × ℕ) := fun d ↦
    (Finset.range d ×ˢ Finset.range d).filter (fun v ↦ Nat.Coprime (Nat.gcd v.1 v.2) d)
  change (S (m * n)).card = (S m).card * (S n).card
  rw [← Finset.card_product]
  have hm0 : 0 < m := hm
  have hn0 : 0 < n := hn
  apply Finset.card_bij (fun v _ ↦ ((v.1 % m, v.2 % m), (v.1 % n, v.2 % n)))
  · intro v hv
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hv ⊢
    rw [coprime_mul_right_iff] at hv
    refine ⟨⟨⟨Nat.mod_lt v.1 hm0, Nat.mod_lt v.2 hm0⟩, ?_⟩,
      ⟨⟨Nat.mod_lt v.1 hn0, Nat.mod_lt v.2 hn0⟩, ?_⟩⟩
    · exact (coprime_gcd_mod v.1 v.2 m).mpr hv.2.1
    · exact (coprime_gcd_mod v.1 v.2 n).mpr hv.2.2
  · intro v₁ hv₁ v₂ hv₂ heq
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hv₁ hv₂
    simp only [Prod.mk.injEq] at heq
    have h1m : v₁.1 ≡ v₂.1 [MOD m] := heq.1.1
    have h1n : v₁.1 ≡ v₂.1 [MOD n] := heq.2.1
    have h2m : v₁.2 ≡ v₂.2 [MOD m] := heq.1.2
    have h2n : v₁.2 ≡ v₂.2 [MOD n] := heq.2.2
    have h1mn : v₁.1 ≡ v₂.1 [MOD m * n] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hmn).mp ⟨h1m, h1n⟩
    have h2mn : v₁.2 ≡ v₂.2 [MOD m * n] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hmn).mp ⟨h2m, h2n⟩
    ext
    · rw [Nat.ModEq, Nat.mod_eq_of_lt hv₁.1.1, Nat.mod_eq_of_lt hv₂.1.1] at h1mn
      exact h1mn
    · rw [Nat.ModEq, Nat.mod_eq_of_lt hv₁.1.2, Nat.mod_eq_of_lt hv₂.1.2] at h2mn
      exact h2mn
  · intro w hw
    simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hw
    rcases hw with ⟨⟨⟨hu1, hu2⟩, hucop⟩, ⟨⟨hw1, hw2⟩, hwcop⟩⟩
    let c := Nat.chineseRemainder hmn w.1.1 w.2.1
    let d := Nat.chineseRemainder hmn w.1.2 w.2.2
    have hclt : c.val < m * n :=
      Nat.chineseRemainder_lt_mul hmn w.1.1 w.2.1 (by omega) (by omega)
    have hdlt : d.val < m * n :=
      Nat.chineseRemainder_lt_mul hmn w.1.2 w.2.2 (by omega) (by omega)
    have hcm : c.val % m = w.1.1 := by
      have hmod : c.val % m = w.1.1 % m := c.prop.1
      rwa [Nat.mod_eq_of_lt hu1] at hmod
    have hcn : c.val % n = w.2.1 := by
      have hmod : c.val % n = w.2.1 % n := c.prop.2
      rwa [Nat.mod_eq_of_lt hw1] at hmod
    have hdm : d.val % m = w.1.2 := by
      have hmod : d.val % m = w.1.2 % m := d.prop.1
      rwa [Nat.mod_eq_of_lt hu2] at hmod
    have hdn : d.val % n = w.2.2 := by
      have hmod : d.val % n = w.2.2 % n := d.prop.2
      rwa [Nat.mod_eq_of_lt hw2] at hmod
    refine ⟨(c.val, d.val), ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨hclt, hdlt⟩, ?_⟩
      rw [coprime_mul_right_iff]
      refine ⟨?_, ?_⟩
      · rw [← coprime_gcd_mod c.val d.val m, hcm, hdm]
        exact hucop
      · rw [← coprime_gcd_mod c.val d.val n, hcn, hdn]
        exact hwcop
    · apply Prod.ext
      · apply Prod.ext
        · exact hcm
        · exact hdm
      · apply Prod.ext
        · exact hcn
        · exact hdn

/-- Projective bottom-row factorization: for every $1 \le N$, the number of unimodular bottom
rows $(c, d) \in \{0, \dots, N - 1\}^2$ equals $\varphi(N)\,\psi(N)$, reflecting the free action
of $(\mathbb{Z} / N\mathbb{Z})^\times$ on unimodular rows with quotient
$\mathbb{P}^1(\mathbb{Z} / N\mathbb{Z}) \cong \mathrm{SL}_2(\mathbb{Z}) / \Gamma_0(N)$. -/
theorem unimodularRowCount_eq_totient_mul_psi {N : ℕ} (hN : 1 ≤ N) :
    unimodularRowCount N = N.totient * dedekindPsi N := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
      rw [unimodular_one, Nat.totient_one, dedekindPsi_one]
  | prime_pow p k hp hk =>
      exact unimodular_prime_pow hp hk
  | coprime a b ha hb hab iha ihb =>
      have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      rw [unimodular_coprime_mul ha1 hb1 hab, iha ha1, ihb hb1,
        Nat.totient_mul hab, dedekindPsi_coprime_mul ha1 hb1 hab]
      ring

/-- Euler's totient is bounded above by Dedekind's $\psi$ function for every $N : \mathbb{N}$. -/
theorem totient_le_dedekindPsi (N : ℕ) :
    N.totient ≤ dedekindPsi N := by
  rw [Nat.totient_eq_div_primeFactors_mul N]
  unfold dedekindPsi squarefreeRadical
  apply Nat.mul_le_mul_left
  apply Finset.prod_le_prod
  intro p _
  omega

/-- Lower bound on Dedekind's $\psi$ function: $N \le \psi(N)$ for every $N : \mathbb{N}$. -/
theorem le_dedekindPsi (N : ℕ) :
    N ≤ dedekindPsi N := by
  have hrad : squarefreeRadical N ≤ ∏ p ∈ N.primeFactors, (p + 1) := by
    unfold squarefreeRadical
    apply Finset.prod_le_prod
    intro p _
    omega
  calc
    N = (N / squarefreeRadical N) * squarefreeRadical N :=
      (Nat.div_mul_cancel (squarefreeRadical_dvd N)).symm
    _ ≤ (N / squarefreeRadical N) * ∏ p ∈ N.primeFactors, (p + 1) :=
      Nat.mul_le_mul_left _ hrad
    _ = dedekindPsi N := rfl

/-- Sharp quadratic upper bound on Dedekind's $\psi$ function: for every $1 \le N$,
$\psi(N) \le N^2$. -/
theorem dedekindPsi_le_sq {N : ℕ} (hN : 1 ≤ N) :
    dedekindPsi N ≤ N ^ 2 := by
  have hprod : (∏ p ∈ N.primeFactors, (p + 1)) ≤ squarefreeRadical N ^ 2 := by
    unfold squarefreeRadical
    rw [← Finset.prod_pow]
    apply Finset.prod_le_prod
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    nlinarith
  have hrad_le : squarefreeRadical N ≤ N := (squarefreeRadical_pos hN).2
  calc
    dedekindPsi N
        = (N / squarefreeRadical N) * ∏ p ∈ N.primeFactors, (p + 1) := rfl
    _ ≤ (N / squarefreeRadical N) * squarefreeRadical N ^ 2 :=
        Nat.mul_le_mul_left _ hprod
    _ = ((N / squarefreeRadical N) * squarefreeRadical N) * squarefreeRadical N := by
        ring
    _ = N * squarefreeRadical N := by
        rw [Nat.div_mul_cancel (squarefreeRadical_dvd N)]
    _ ≤ N * N := Nat.mul_le_mul_left N hrad_le
    _ = N ^ 2 := by ring

/-! ### Section 2: Sturm Valence Threshold, Prefix Truncation, and Dimension Bound -/

/-- Integer Sturm valence slope $\lfloor \kappa \psi(N) / 12 \rfloor$ bounding the cuspidal
order of vanishing of a nonzero modular form of weight $\kappa$ on $\Gamma_0(N)$. -/
@[expose] def sturmValenceSlope (κ N : ℕ) : ℕ :=
  (κ * dedekindPsi N) / 12

/-- Sturm Fourier-prefix basis bound $\lfloor \kappa \psi(N) / 12 \rfloor + 1$ at weight $\kappa$
and congruence level $N$. -/
@[expose] def sturmBasisDim (κ N : ℕ) : ℕ :=
  sturmValenceSlope κ N + 1

/-- $R$-linear truncation map restricting a formal $q$-expansion $f : \mathbb{N} \to R$ to its
first $B$ Fourier coefficients $(f(0), \dots, f(B - 1)) \in (\mathrm{Fin}\,B \to R)$. -/
@[expose] def prefixTruncLinearMap {R : Type*} [Semiring R] {B : ℕ} :
    (ℕ → R) →ₗ[R] (Fin B → R) where
  toFun f i := f i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Boundary spike series $e_B : \mathbb{N} \to R$ supported solely at index $B$, witnessing
that vanishing of the first $B$ coefficients $0, \dots, B - 1$ does not force $f(B) = 0$. -/
@[expose] def sturmBasisSpike {R : Type*} [Semiring R] (B : ℕ) : ℕ → R :=
  fun n ↦ if n = B then 1 else 0

/-- Coordinate evaluation of `prefixTruncLinearMap`. -/
@[simp]
theorem prefixTruncLinearMap_apply (R : Type*) [Semiring R] (B : ℕ)
    (f : ℕ → R) (i : Fin B) :
    prefixTruncLinearMap (R := R) (B := B) f i = f i.val := by
  rfl

/-- Finite-prefix vanishing criterion: on any submodule $M \subseteq (\mathbb{N} \to R)$ over a
ring $R$ whose elements are determined by their first $B$ coefficients, the restricted prefix
truncation map is injective. -/
theorem prefixTruncLinearMap_inj_of_vanishing
    (R : Type*) [Ring R] (B : ℕ) (M : Submodule R (ℕ → R))
    (hvan : ∀ f ∈ M, (∀ n < B, f n = 0) → f = 0) :
    Function.Injective ((prefixTruncLinearMap (R := R) (B := B)).comp M.subtype) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hcoeff : ∀ n < B, x.1 n = 0 := by
    intro n hn
    have hi : (prefixTruncLinearMap (R := R) (B := B)).comp M.subtype x ⟨n, hn⟩ = 0 :=
      congr_fun hx ⟨n, hn⟩
    exact hi
  have hx0 : x.1 = 0 := hvan x.1 x.2 hcoeff
  exact Subtype.ext hx0

/-- Weight monotonicity of `sturmValenceSlope` and `sturmBasisDim`. -/
theorem sturmBasisDim_mono_left {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) (N : ℕ) :
    sturmValenceSlope κ₁ N ≤ sturmValenceSlope κ₂ N ∧
      sturmBasisDim κ₁ N ≤ sturmBasisDim κ₂ N := by
  have hsl : sturmValenceSlope κ₁ N ≤ sturmValenceSlope κ₂ N := by
    unfold sturmValenceSlope
    exact Nat.div_le_div_right (Nat.mul_le_mul_right (dedekindPsi N) hκ)
  exact ⟨hsl, Nat.add_le_add_right hsl 1⟩

/-- Explicit quadratic level-weight upper bound
$\lfloor \kappa \psi(N) / 12 \rfloor + 1 \le \kappa (N^2 + 1)$ for $1 \le N$ and $1 \le \kappa$. -/
theorem sturmBasisDim_le_mul_sq_add_one {N κ : ℕ} (hN : 1 ≤ N) (hκ : 1 ≤ κ) :
    sturmBasisDim κ N ≤ κ * (N ^ 2 + 1) := by
  unfold sturmBasisDim sturmValenceSlope
  have hpsi : dedekindPsi N ≤ N ^ 2 := dedekindPsi_le_sq hN
  have hmul : κ * dedekindPsi N ≤ κ * N ^ 2 := Nat.mul_le_mul_left κ hpsi
  have hdiv : (κ * dedekindPsi N) / 12 ≤ κ * N ^ 2 :=
    le_trans (Nat.div_le_self _ 12) hmul
  nlinarith

/-- Explicit quadratic upper bounds on the $\Gamma_0(N)$ index product and the Sturm basis bound
at level $N \ge 1$ and weight $\kappa \ge 1$. -/
theorem dedekindPsi_and_sturmBasisDim_le
    {N κ : ℕ} (hN : 1 ≤ N) (hκ : 1 ≤ κ) :
    (N / ∏ p ∈ N.primeFactors, p) * (∏ p ∈ N.primeFactors, (p + 1)) ≤ 2 * N ^ 2 ∧
      (κ * ((N / ∏ p ∈ N.primeFactors, p) * ∏ p ∈ N.primeFactors, (p + 1))) / 12 + 1 ≤
        κ * (N ^ 2 + 1) := by
  have hpsi : dedekindPsi N ≤ N ^ 2 := dedekindPsi_le_sq hN
  have hsturm : sturmBasisDim κ N ≤ κ * (N ^ 2 + 1) :=
    sturmBasisDim_le_mul_sq_add_one hN hκ
  unfold dedekindPsi squarefreeRadical at hpsi
  unfold sturmBasisDim sturmValenceSlope dedekindPsi squarefreeRadical at hsturm
  refine ⟨?_, hsturm⟩
  nlinarith

/-- Sturm finite-prefix determination and submodule dimension bound: if a submodule
$M \subseteq (\mathbb{N} \to K)$ over a division ring $K$ satisfies the Sturm vanishing principle
at threshold $B = \mathrm{sturmBasisDim}(\kappa, N)$, then restriction to the first $B$
coefficients is injective on $M$, $M$ is finite-dimensional over $K$, and
$\dim_K M \le \mathrm{sturmBasisDim}(\kappa, N) \le \kappa (N^2 + 1)$. -/
theorem sturm_submodule_finrank_bound
    (K : Type*) [DivisionRing K] {κ N : ℕ} (hN : 1 ≤ N) (hκ : 1 ≤ κ)
    (M : Submodule K (ℕ → K))
    (hvan : ∀ f ∈ M, (∀ n < sturmBasisDim κ N, f n = 0) → f = 0) :
    Function.Injective
        ((prefixTruncLinearMap (R := K) (B := sturmBasisDim κ N)).comp M.subtype) ∧
      Module.Finite K M ∧
      Module.finrank K M ≤ sturmBasisDim κ N ∧
      Module.finrank K M ≤ κ * (N ^ 2 + 1) := by
  let B := sturmBasisDim κ N
  let φ : M →ₗ[K] (Fin B → K) := (prefixTruncLinearMap (R := K) (B := B)).comp M.subtype
  have hinj : Function.Injective φ :=
    prefixTruncLinearMap_inj_of_vanishing K B M hvan
  have hfin : Module.Finite K M := Module.Finite.of_injective φ hinj
  have hleB : Module.finrank K M ≤ B := by
    calc
      Module.finrank K M ≤ Module.finrank K (Fin B → K) :=
        LinearMap.finrank_le_finrank_of_injective hinj
      _ = B := Module.finrank_fin_fun K
  have hBquad : B ≤ κ * (N ^ 2 + 1) := sturmBasisDim_le_mul_sq_add_one hN hκ
  exact ⟨hinj, hfin, hleB, le_trans hleB hBquad⟩

/-! ### Section 3: Closed Ground Evaluations and Sharpness Witnesses -/

private theorem prime_two_three : Nat.Prime 2 ∧ Nat.Prime 3 :=
  ⟨Nat.prime_two, Nat.prime_three⟩

/-- Closed ground evaluations of `squarefreeRadical`, `dedekindPsi`, and `unimodularRowCount`
at composite congruence levels $N \in \{6, 12\}$. -/
theorem ground_eval_psi_and_unimodular :
    squarefreeRadical 12 = 6 ∧
      dedekindPsi 6 = 12 ∧
      dedekindPsi 12 = 24 ∧
      unimodularRowCount 6 = 24 := by
  have hp2 : Nat.Prime 2 := prime_two_three.1
  have hp3 : Nat.Prime 3 := prime_two_three.2
  have hcop23 : Nat.Coprime 2 3 := hp2.coprime_iff_not_dvd.mpr (by omega)
  have hcop43 : Nat.Coprime (2 ^ 2) 3 := hcop23.pow_left 2
  have hrad12 : squarefreeRadical 12 = 6 := by
    have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
    rw [h12, squarefreeRadical_coprime_mul (by omega) (by omega) hcop43]
    unfold squarefreeRadical
    rw [Nat.primeFactors_pow 2 (by omega), hp2.primeFactors, hp3.primeFactors]
    norm_num
  have hpsi6 : dedekindPsi 6 = 12 := by
    have h6 : (6 : ℕ) = 2 * 3 := by norm_num
    rw [h6, dedekindPsi_coprime_mul (by omega) (by omega) hcop23,
      dedekindPsi_prime hp2, dedekindPsi_prime hp3]
  have hpsi12 : dedekindPsi 12 = 24 := by
    have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
    rw [h12, dedekindPsi_coprime_mul (by omega) (by omega) hcop43,
      dedekindPsi_prime_pow hp2 (by omega), dedekindPsi_prime hp3]
    norm_num
  have huni6 : unimodularRowCount 6 = 24 := by
    rw [unimodularRowCount_eq_totient_mul_psi (by norm_num : 1 ≤ 6), hpsi6]
    have htot6 : Nat.totient 6 = 2 := by
      have h6 : (6 : ℕ) = 2 * 3 := by norm_num
      rw [h6, Nat.totient_mul hcop23, Nat.totient_prime hp2, Nat.totient_prime hp3]
    rw [htot6]
  exact ⟨hrad12, hpsi6, hpsi12, huni6⟩

/-- Closed ground evaluations of `sturmValenceSlope` and `sturmBasisDim` across weights
$\kappa \in \{2, 4, 12\}$ and levels $N \in \{1, 6, 12\}$. -/
theorem ground_eval_sturm_and_trunc :
    sturmValenceSlope 4 12 = 8 ∧
      sturmBasisDim 12 1 = 2 ∧
      sturmBasisDim 2 6 = 3 ∧
      sturmBasisDim 4 12 = 9 := by
  obtain ⟨_, hpsi6, hpsi12, _⟩ := ground_eval_psi_and_unimodular
  have hsl : sturmValenceSlope 4 12 = 8 := by
    unfold sturmValenceSlope
    rw [hpsi12]
  have hb1 : sturmBasisDim 12 1 = 2 := by
    unfold sturmBasisDim sturmValenceSlope
    rw [dedekindPsi_one]
  have hb6 : sturmBasisDim 2 6 = 3 := by
    unfold sturmBasisDim sturmValenceSlope
    rw [hpsi6]
  have hb12 : sturmBasisDim 4 12 = 9 := by
    unfold sturmBasisDim
    rw [hsl]
  exact ⟨hsl, hb1, hb6, hb12⟩

/-- Evaluation of `sturmBasisSpike` at its support index $B$. -/
@[simp]
theorem sturmBasisSpike_self (R : Type*) [Semiring R] (B : ℕ) :
    sturmBasisSpike (R := R) B B = 1 := by
  unfold sturmBasisSpike
  simp

/-- Closed ground evaluation of `prefixTruncLinearMap` and `sturmBasisSpike` over $\mathbb{Z}$
at prefix length $B = 3$. -/
theorem ground_eval_spike_trunc :
    prefixTruncLinearMap (R := ℤ) (B := 3) (fun n ↦ (n : ℤ) ^ 2 + 1) ⟨2, by omega⟩ = 5 ∧
      sturmBasisSpike (R := ℤ) 3 3 = 1 ∧
      prefixTruncLinearMap (R := ℤ) (B := 3) (sturmBasisSpike (R := ℤ) 3) = 0 := by
  refine ⟨?_, sturmBasisSpike_self ℤ 3, ?_⟩
  · simp only [prefixTruncLinearMap_apply]
    norm_num
  · ext ⟨i, hi⟩
    simp only [prefixTruncLinearMap_apply, Pi.zero_apply, sturmBasisSpike]
    have hne : i ≠ 3 := by omega
    simp [hne]

/-- Indispensability of $1 \le \kappa$ in `dedekindPsi_and_sturmBasisDim_le`: at weight $\kappa =
0$, the
Sturm bound expression equals $1$ whereas $\kappa (N^2 + 1) = 0$ for every level $N$. -/
theorem weight_pos_indispensable (N : ℕ) :
    0 * (N ^ 2 + 1) < sturmBasisDim 0 N ∧ sturmBasisDim 0 N = 1 := by
  unfold sturmBasisDim sturmValenceSlope
  simp

/-- Indispensability of `Nat.Coprime` in `dedekindPsi_coprime_mul`: for every prime $p$,
$\psi(p \cdot p) = p(p + 1) < (p + 1)^2 = \psi(p)\,\psi(p)$. -/
theorem coprime_indispensable_dedekindPsi {p : ℕ} (hp : p.Prime) :
    dedekindPsi (p * p) = p * (p + 1) ∧
      dedekindPsi (p * p) < dedekindPsi p * dedekindPsi p := by
  have hsq : p * p = p ^ 2 := by ring
  have hpp : dedekindPsi (p * p) = p * (p + 1) := by
    rw [hsq, dedekindPsi_prime_pow hp (by norm_num : 1 ≤ 2)]
    ring
  refine ⟨hpp, ?_⟩
  rw [hpp, dedekindPsi_prime hp]
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

/-- Sharpness of the $+ 1$ offset in `sturmBasisDim`: for every nontrivial semiring $R$ and
threshold $B$, the spike series `sturmBasisSpike R B` is nonzero, vanishes at all indices
$n \ge B + 1$, and lies in the kernel of `prefixTruncLinearMap`. -/
theorem plus_one_offset_indispensable
    (R : Type*) [Semiring R] [Nontrivial R] (B : ℕ) :
    sturmBasisSpike (R := R) B ≠ 0 ∧
      (∀ n, B + 1 ≤ n → sturmBasisSpike (R := R) B n = 0) ∧
      prefixTruncLinearMap (R := R) (B := B) (sturmBasisSpike (R := R) B) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    have h1 : sturmBasisSpike (R := R) B B = 0 := congr_fun hzero B
    rw [sturmBasisSpike_self] at h1
    exact one_ne_zero h1
  · intro n hn
    unfold sturmBasisSpike
    have hne : n ≠ B := by omega
    simp [hne]
  · ext ⟨i, hi⟩
    simp only [prefixTruncLinearMap_apply, Pi.zero_apply, sturmBasisSpike]
    have hne : i ≠ B := by omega
    simp [hne]

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.SturmBasisBound
