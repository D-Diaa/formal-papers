/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh

import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution

/-!
# Two-Sided Prime Progression Equidistribution Beyond $x^{1/2}$: Baker–Harman and Mikawa

Dyadic modulus shells $\mathcal{D}(Q) = (\lfloor Q \rfloor_+, \lfloor 2Q \rfloor_+]$ and coprime
modulus shells $\mathcal{D}_a(Q)$, the two-sided progression band exceptional set
$\mathcal{E}(x, Q; a, c_1, c_2)$ for `Nat.primeCountingMod` relative to
$\pi(\lfloor x \rfloor_+) / \varphi(m)$, unconditional base cases and hypothesis-sharpness
counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the
canonical Baker–Harman–Mikawa averaged Brun–Titchmarsh megatheorem
`PaperLib.NumberTheory.Sieve.bakerHarman_mikawa_brunTitchmarsh_on_average`, and its
`@[megatheorem_corollary]` consequences including
`PaperLib.NumberTheory.Sieve.mikawa_progression_equidistribution`.

## Main definitions

- `PaperLib.NumberTheory.Sieve.dyadicModuli`: finite dyadic modulus shell
  $\mathcal{D}(Q) = (\lfloor Q \rfloor_+, \lfloor 2Q \rfloor_+]$.
- `PaperLib.NumberTheory.Sieve.coprimeDyadicModuli`: coprime dyadic modulus shell
  $\mathcal{D}_a(Q) = \{m \in \mathcal{D}(Q) : \gcd(|a|, m) = 1\}$.
- `PaperLib.NumberTheory.Sieve.progressionBandExceptions`: two-sided progression band exceptional
  set $\mathcal{E}(x, Q; a, c_1, c_2) \subseteq \mathcal{D}_a(Q)$.

## Main results

- `PaperLib.NumberTheory.Sieve.exists_prime_progressionBandExceptions_card_le`,
  `PaperLib.NumberTheory.Sieve.exists_progressionBandExceptions_zero_upper_eq_empty`,
  `PaperLib.NumberTheory.Sieve.exists_structural_brunTitchmarsh_profile`,
  `PaperLib.NumberTheory.Sieve.primeCountingMod_four_eq_zero_of_even`,
  `PaperLib.NumberTheory.Sieve.card_dyadicModuli_filter_even_ge`,
  `PaperLib.NumberTheory.Sieve.progressionBandExceptions_eq_dyadicModuli_of_le`,
  `PaperLib.NumberTheory.Sieve.not_exists_pos_on_Ioo_and_apply_half_eq_one_sub`,
  `PaperLib.NumberTheory.Sieve.not_exists_monotone_apply_half_eq_three_integral_lt_half`:
  unconditional prime-modulus Bombieri–Vinogradov Markov base case below $\sqrt{x}$, universal
  Brun–Titchmarsh zero-exception upper bound, structural profile witness, and sharpness witnesses
  for coprimality, $Q < x$, $\varepsilon < 1$, and the averaged Brun–Titchmarsh integral bound
  under standard Lean axioms.
- `PaperLib.NumberTheory.Sieve.bakerHarman_mikawa_brunTitchmarsh_on_average`: canonical
  Bombieri–Vinogradov, Bombieri–Friedlander–Iwaniec (1986), Baker–Harman (1996), and Mikawa (2001)
  averaged Brun–Titchmarsh megatheorem on $(0, 1)$ with $\int_{1/2}^{677/1000} K_2(\theta)\,d\theta
  < 1 / 2$ and positive lower bounds on $(0, 17 / 32)$.
- `PaperLib.NumberTheory.Sieve.mikawa_progression_equidistribution`,
  `PaperLib.NumberTheory.Sieve.mikawa_progression_equidistribution_pointwise`,
  `PaperLib.NumberTheory.Sieve.mikawa_progression_equidistribution_congrOne`,
  `PaperLib.NumberTheory.Sieve.mikawa_progression_equidistribution_congrOne_pointwise`,
  `PaperLib.NumberTheory.Sieve.exists_mikawa_dyadic_lower_bound_congrOne`:
  `@[megatheorem_corollary]` consequences for two-sided progression equidistribution on
  $(0, 17 / 32)$, pointwise $Q = x^\theta$, congruence-to-$1$ moduli, and uniform dyadic lower
  bounds beyond $x^{1/2}$.

## References

- E. Bombieri, *On the large sieve*, Mathematika **12** (1965), 201–225,
  `doi:10.1112/s0025579300005313`.
- A. I. Vinogradov, *The density hypothesis for Dirichlet L-series*, Izv. Akad. Nauk SSSR Ser.
  Mat. **29** (1965), 903–934.
- E. Bombieri, J. B. Friedlander, and H. Iwaniec, *Primes in arithmetic progressions to large
  moduli*, Acta Math. **156** (1986), 203–251, `doi:10.1007/bf02399204`.
- R. C. Baker and G. Harman, *The Brun–Titchmarsh theorem on average*, in *Analytic Number
  Theory*, Vol. 1, Progr. Math. **138**, Birkhäuser Boston, 1996, 39–103,
  `doi:10.1007/978-1-4612-4086-0_4`.
- H. Mikawa, *On primes in arithmetic progressions*, Tsukuba J. Math. **25** (2001), 121–153,
  `doi:10.21099/tkbjm/1496164216`.
- J. B. Friedlander and A. Granville, *Limitations to the equi-distribution of primes I*, Ann. of
  Math. **129** (1989), 363–382, `doi:10.2307/1971450`.
- J. Friedlander and H. Iwaniec, *Opera de Cribro*, Amer. Math. Soc. Colloq. Publ. **57**,
  American Mathematical Society, 2010, `doi:10.1090/coll/057`.
- D. Koukoulopoulos, *The Distribution of Prime Numbers*, Grad. Stud. Math. **203**, American
  Mathematical Society, 2019, `doi:10.1090/gsm/203`.

## Tags

analytic number theory, sieve theory, primes in arithmetic progressions, Bombieri-Vinogradov,
Baker-Harman, Mikawa, Brun-Titchmarsh on average, dyadic moduli
-/

public section

open Finset

namespace PaperLib.NumberTheory.Sieve

/-! ### 1. Dyadic Coprime Moduli and Two-Sided Progression Band Exceptions -/

section Definitions

/-- Finite dyadic modulus shell $\mathcal{D}(Q) = (\lfloor Q \rfloor_+, \lfloor 2Q \rfloor_+]$. -/
noncomputable def dyadicModuli (Q : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊

/-- Definitional equation for `PaperLib.NumberTheory.Sieve.dyadicModuli`. -/
theorem dyadicModuli_def (Q : ℝ) : dyadicModuli Q = Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊ := by
  rfl

/-- Real-inequality characterization of `PaperLib.NumberTheory.Sieve.dyadicModuli` when
$0 \le Q$. -/
@[grind =]
theorem mem_dyadicModuli_iff {Q : ℝ} (hQ : 0 ≤ Q) {m : ℕ} :
    m ∈ dyadicModuli Q ↔ Q < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Q := by
  rw [dyadicModuli_def, Finset.mem_Ioc, Nat.floor_lt hQ, Nat.le_floor_iff (by linarith)]

/-- Every integer in `PaperLib.NumberTheory.Sieve.dyadicModuli Q` is strictly positive. -/
theorem pos_of_mem_dyadicModuli {Q : ℝ} {m : ℕ} (hm : m ∈ dyadicModuli Q) : 0 < m :=
  Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hm).1

/-- For $Q \le 0$, `PaperLib.NumberTheory.Sieve.dyadicModuli Q` is empty. -/
theorem dyadicModuli_eq_empty_of_nonpos {Q : ℝ} (hQ : Q ≤ 0) : dyadicModuli Q = ∅ := by
  rw [dyadicModuli_def, Nat.floor_of_nonpos hQ, Nat.floor_of_nonpos (by linarith)]
  exact Finset.Ioc_self 0

/-- Two dyadic shells `PaperLib.NumberTheory.Sieve.dyadicModuli Q₁` and `dyadicModuli Q₂` are
disjoint whenever $2 Q_1 \le Q_2$. -/
theorem disjoint_dyadicModuli {Q₁ Q₂ : ℝ} (h : 2 * Q₁ ≤ Q₂) :
    Disjoint (dyadicModuli Q₁) (dyadicModuli Q₂) := by
  rw [dyadicModuli_def, dyadicModuli_def, Finset.disjoint_left]
  intro m hm₁ hm₂
  have hle : ⌊2 * Q₁⌋₊ ≤ ⌊Q₂⌋₊ := Nat.floor_mono h
  have := (Finset.mem_Ioc.mp hm₁).2
  have := (Finset.mem_Ioc.mp hm₂).1
  omega

/-- Finite shell $\mathcal{D}_a(Q)$ of dyadic moduli $m \in \mathcal{D}(Q)$ coprime to $a$. -/
noncomputable def coprimeDyadicModuli (Q : ℝ) (a : ℤ) : Finset ℕ :=
  (dyadicModuli Q).filter (fun m : ℕ ↦ IsCoprime a (m : ℤ))

/-- Definitional equation for `PaperLib.NumberTheory.Sieve.coprimeDyadicModuli`. -/
theorem coprimeDyadicModuli_def (Q : ℝ) (a : ℤ) :
    coprimeDyadicModuli Q a = (dyadicModuli Q).filter (fun m : ℕ ↦ IsCoprime a (m : ℤ)) := by
  rfl

@[grind =]
theorem mem_coprimeDyadicModuli_iff {Q : ℝ} {a : ℤ} {m : ℕ} :
    m ∈ coprimeDyadicModuli Q a ↔ m ∈ dyadicModuli Q ∧ IsCoprime a (m : ℤ) :=
  Finset.mem_filter

theorem coprimeDyadicModuli_subset_dyadicModuli (Q : ℝ) (a : ℤ) :
    coprimeDyadicModuli Q a ⊆ dyadicModuli Q :=
  Finset.filter_subset _ _

/-- At residue $a = 1$, every modulus is coprime to $1$, so `coprimeDyadicModuli Q 1` coincides
with `dyadicModuli Q`. -/
@[simp, grind =]
theorem coprimeDyadicModuli_one (Q : ℝ) : coprimeDyadicModuli Q 1 = dyadicModuli Q := by
  ext m
  simp [coprimeDyadicModuli_def, isCoprime_one_left]

/-- Exceptional subset $\mathcal{E}(x, Q; a, c_1, c_2) \subseteq \mathcal{D}_a(Q)$ of coprime
moduli $m$ violating the two-sided progression band
$c_1 \pi(\lfloor x \rfloor_+) / \varphi(m) \le \pi(x; m, a) \le
  c_2 \pi(\lfloor x \rfloor_+) / \varphi(m)$. -/
noncomputable def progressionBandExceptions (x Q : ℝ) (a : ℤ) (c₁ c₂ : ℝ) : Finset ℕ :=
  (coprimeDyadicModuli Q a).filter fun m : ℕ ↦
    ¬ (c₁ * (Nat.primeCounting ⌊x⌋₊ : ℝ) / m.totient ≤ (Nat.primeCountingMod x m a : ℝ) ∧
        (Nat.primeCountingMod x m a : ℝ) ≤ c₂ * (Nat.primeCounting ⌊x⌋₊ : ℝ) / m.totient)

/-- Definitional equation for `PaperLib.NumberTheory.Sieve.progressionBandExceptions`. -/
theorem progressionBandExceptions_def (x Q : ℝ) (a : ℤ) (c₁ c₂ : ℝ) :
    progressionBandExceptions x Q a c₁ c₂ =
      (coprimeDyadicModuli Q a).filter fun m : ℕ ↦
        ¬ (c₁ * (Nat.primeCounting ⌊x⌋₊ : ℝ) / m.totient ≤ (Nat.primeCountingMod x m a : ℝ) ∧
            (Nat.primeCountingMod x m a : ℝ) ≤ c₂ * (Nat.primeCounting ⌊x⌋₊ : ℝ) / m.totient) := by
  rfl

@[grind =]
theorem mem_progressionBandExceptions_iff {x Q : ℝ} {a : ℤ} {c₁ c₂ : ℝ} {m : ℕ} :
    m ∈ progressionBandExceptions x Q a c₁ c₂ ↔
      m ∈ coprimeDyadicModuli Q a ∧
        ¬ (c₁ * (Nat.primeCounting ⌊x⌋₊ : ℝ) / m.totient ≤ (Nat.primeCountingMod x m a : ℝ) ∧
            (Nat.primeCountingMod x m a : ℝ) ≤ c₂ * (Nat.primeCounting ⌊x⌋₊ : ℝ) / m.totient) :=
  Finset.mem_filter

theorem progressionBandExceptions_subset_coprimeDyadicModuli (x Q : ℝ) (a : ℤ) (c₁ c₂ : ℝ) :
    progressionBandExceptions x Q a c₁ c₂ ⊆ coprimeDyadicModuli Q a :=
  Finset.filter_subset _ _

theorem progressionBandExceptions_subset_dyadicModuli (x Q : ℝ) (a : ℤ) (c₁ c₂ : ℝ) :
    progressionBandExceptions x Q a c₁ c₂ ⊆ dyadicModuli Q :=
  (progressionBandExceptions_subset_coprimeDyadicModuli x Q a c₁ c₂).trans
    (coprimeDyadicModuli_subset_dyadicModuli Q a)

/-- Non-membership in `PaperLib.NumberTheory.Sieve.progressionBandExceptions` for a coprime
dyadic modulus $m$ is equivalent to the two-sided progression inequality. -/
theorem notMem_progressionBandExceptions_iff {x Q : ℝ} {a : ℤ} {c₁ c₂ : ℝ} {m : ℕ}
    (hm : m ∈ coprimeDyadicModuli Q a) :
    m ∉ progressionBandExceptions x Q a c₁ c₂ ↔
      c₁ * (Nat.primeCounting ⌊x⌋₊ : ℝ) / m.totient ≤ (Nat.primeCountingMod x m a : ℝ) ∧
        (Nat.primeCountingMod x m a : ℝ) ≤ c₂ * (Nat.primeCounting ⌊x⌋₊ : ℝ) / m.totient := by
  rw [mem_progressionBandExceptions_iff, not_and, Classical.not_not]
  exact ⟨fun h ↦ h hm, fun h _ ↦ h⟩

/-- Widening the band $[c_1, c_2]$ to $[c_1', c_2']$ shrinks the exceptional set. -/
theorem progressionBandExceptions_mono_band {x Q : ℝ} {a : ℤ} {c₁ c₂ c₁' c₂' : ℝ}
    (hc₁ : c₁' ≤ c₁) (hc₂ : c₂ ≤ c₂') :
    progressionBandExceptions x Q a c₁' c₂' ⊆ progressionBandExceptions x Q a c₁ c₂ := by
  intro m hm
  rcases mem_progressionBandExceptions_iff.mp hm with ⟨hmc, hnot⟩
  refine mem_progressionBandExceptions_iff.mpr ⟨hmc, fun ⟨hlo, hhi⟩ ↦ hnot ⟨?_, ?_⟩⟩
  · exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc₁ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans hlo
  · exact hhi.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc₂ (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

end Definitions

/-! ### 2. Unconditional Base Cases and Sharpness Witnesses under standard Lean axioms -/

section StandardAxiomBaseAndSharpness

private lemma exists_half_div_log_le_primeCounting :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → x / (2 * Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  obtain ⟨C, _, herr⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  refine ⟨max 16 (Real.exp (max 2 (2 * C))), le_max_left _ _, fun x hx ↦ ?_⟩
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := by linarith
  have hexp : Real.exp (max 2 (2 * C)) ≤ x := (le_max_right _ _).trans hx
  have hlog_ge : max 2 (2 * C) ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h1
  have hlog_pos : 0 < Real.log x := by linarith [le_max_left 2 (2 * C)]
  have h2C_le : 2 * C ≤ Real.log x := (le_max_right 2 (2 * C)).trans hlog_ge
  have hsub := (abs_le.mp (herr x hx2)).1
  have hbd : C * x / (Real.log x) ^ 2 ≤ x / (2 * Real.log x) := by
    rw [sq, div_le_div_iff₀ (mul_pos hlog_pos hlog_pos) (mul_pos two_pos hlog_pos)]
    have hx_nn : 0 ≤ x := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h2C_le (mul_nonneg hx_nn hlog_pos.le)]
  have hrew : x / Real.log x - x / (2 * Real.log x) = x / (2 * Real.log x) := by ring
  linarith

/-- **Unconditional prime-modulus Bombieri–Vinogradov Markov base case below $x^{1/2}$**:
for every $A > 0$ and $\varepsilon > 0$, there exist $B > 0$, $C > 0$, and $X_0 \ge 16$
such that for all $x \ge X_0$, all $Q$ with $(\log x)^{B+1} \le Q \le \frac{1}{2}\sqrt{x} /
(\log x)^B$, and every $a \in \mathbb{Z}$, at most $C Q (\log Q)^{-A}$ primes in
`PaperLib.NumberTheory.Sieve.coprimeDyadicModuli Q a` fail the $(1 \pm \varepsilon)$ progression
band. -/
theorem exists_prime_progressionBandExceptions_card_le {A ε : ℝ} (hA : 0 < A) (hε0 : 0 < ε) :
    ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∃ X₀ ≥ (16 : ℝ), ∀ {x Q : ℝ}, X₀ ≤ x →
      (Real.log x) ^ (B + 1) ≤ Q → Q ≤ Real.sqrt x / (2 * (Real.log x) ^ B) →
      ∀ a : ℤ,
        (((progressionBandExceptions x Q a (1 - ε) (1 + ε)).filter Nat.Prime).card : ℝ) ≤
          C * Q * (Real.log Q) ^ (-A) := by
  obtain ⟨B, hB, C₁, hC₁, hbv⟩ :=
    Nat.exists_sum_prime_rpow_window_maxPrimeCountingModError_le (A + 2) (by linarith)
  obtain ⟨X₀, hX₀, hpi_lo⟩ := exists_half_div_log_le_primeCounting
  refine ⟨B, hB, 4 * C₁ / ε, by positivity, X₀, hX₀, fun {x Q} hx hQ_lo hQ_hi a ↦ ?_⟩
  have hx16 : 16 ≤ x := hX₀.trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_gt2 : 2 < Real.log x := by
    have he2 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) (he2.trans_le hx16))
  have hlogx_pos : 0 < Real.log x := by linarith
  have hpowB_pos : 0 < (Real.log x) ^ B := Real.rpow_pos_of_pos hlogx_pos B
  have hQ_gt_powB : (Real.log x) ^ B < Q := by
    have h1 : (Real.log x) ^ B * 2 < (Real.log x) ^ (B + 1) := by
      rw [Real.rpow_add hlogx_pos, Real.rpow_one]
      exact mul_lt_mul_of_pos_left hlogx_gt2 hpowB_pos
    linarith
  have hQ_gt2 : 2 < Q := by
    have h1 : (1 : ℝ) ≤ (Real.log x) ^ B := Real.one_le_rpow (by linarith) hB.le
    have h2 : 2 < (Real.log x) ^ (B + 1) := by
      rw [Real.rpow_add hlogx_pos, Real.rpow_one]
      nlinarith
    linarith
  have h2Q_le_win : 2 * Q ≤ Real.sqrt x / (Real.log x) ^ B := by
    rw [le_div_iff₀ (mul_pos two_pos hpowB_pos)] at hQ_hi
    rw [le_div_iff₀ hpowB_pos]
    linarith
  have h2Q_le_sqrt : 2 * Q ≤ Real.sqrt x := by
    have h1 : (1 : ℝ) ≤ (Real.log x) ^ B := Real.one_le_rpow (by linarith) hB.le
    exact h2Q_le_win.trans (_root_.div_le_self (Real.sqrt_nonneg x) h1)
  have hQ_le_x : Q ≤ x := by
    have hsq : Real.sqrt x ≤ x := by
      nlinarith [Real.mul_self_sqrt hx_pos.le, Real.sqrt_pos.mpr hx_pos]
    linarith
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlogQ_le : Real.log Q ≤ Real.log x := Real.log_le_log (by linarith) hQ_le_x
  let S := (progressionBandExceptions x Q a (1 - ε) (1 + ε)).filter Nat.Prime
  let W := (Finset.Ioc 0 ⌊x⌋₊).filter fun p : ℕ ↦
    p.Prime ∧ (Real.log x) ^ B < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B
  have hsub : S ⊆ W := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpE, hpr⟩
    rcases mem_progressionBandExceptions_iff.mp hpE with ⟨hpC, _⟩
    rcases mem_coprimeDyadicModuli_iff.mp hpC with ⟨hpD, _⟩
    rcases (mem_dyadicModuli_iff (by linarith)).mp hpD with ⟨hQp, hp2Q⟩
    have hpx : (p : ℝ) ≤ x := hp2Q.trans (h2Q_le_sqrt.trans (by
      nlinarith [Real.mul_self_sqrt hx_pos.le, Real.sqrt_pos.mpr hx_pos]))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpr.pos, Nat.le_floor hpx⟩,
      hpr, hQ_gt_powB.trans hQp, hp2Q.trans h2Q_le_win⟩
  have hpt : ∀ p ∈ S, ε * x / (4 * Q * Real.log x) ≤ Nat.maxPrimeCountingModError x p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpE, hpr⟩
    rcases mem_progressionBandExceptions_iff.mp hpE with ⟨hpC, hfail⟩
    rcases mem_coprimeDyadicModuli_iff.mp hpC with ⟨hpD, hcop⟩
    rcases (mem_dyadicModuli_iff (by linarith)).mp hpD with ⟨_, hp2Q⟩
    have htot_pos : (0 : ℝ) < (p.totient : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr hpr.pos)
    have htot_le : (p.totient : ℝ) ≤ 2 * Q := by
      have hle : p.totient ≤ p := Nat.totient_le p
      exact (Nat.cast_le.mpr hle).trans hp2Q
    have habs_ge : ε * (Nat.primeCounting ⌊x⌋₊ : ℝ) / p.totient ≤
        |(Nat.primeCountingMod x p a : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) / p.totient| := by
      by_contra hlt
      push Not at hlt
      rw [abs_lt] at hlt
      apply hfail
      constructor
      · have : (1 - ε) * (Nat.primeCounting ⌊x⌋₊ : ℝ) / p.totient =
            (Nat.primeCounting ⌊x⌋₊ : ℝ) / p.totient -
              ε * (Nat.primeCounting ⌊x⌋₊ : ℝ) / p.totient := by ring
        linarith [hlt.1]
      · have : (1 + ε) * (Nat.primeCounting ⌊x⌋₊ : ℝ) / p.totient =
            (Nat.primeCounting ⌊x⌋₊ : ℝ) / p.totient +
              ε * (Nat.primeCounting ⌊x⌋₊ : ℝ) / p.totient := by ring
        linarith [hlt.2]
    have hpi := hpi_lo x hx
    have hfrac_lo : ε * x / (4 * Q * Real.log x) ≤
        ε * (Nat.primeCounting ⌊x⌋₊ : ℝ) / p.totient := by
      calc ε * x / (4 * Q * Real.log x)
          = ε * (x / (2 * Real.log x)) / (2 * Q) := by ring
        _ ≤ ε * (Nat.primeCounting ⌊x⌋₊ : ℝ) / (2 * Q) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpi hε0.le) (by linarith)
        _ ≤ ε * (Nat.primeCounting ⌊x⌋₊ : ℝ) / p.totient :=
            div_le_div_of_nonneg_left (by positivity) htot_pos htot_le
    exact hfrac_lo.trans (habs_ge.trans
      (Nat.abs_primeCountingMod_sub_le_maxPrimeCountingModError x hpr.one_lt.le hcop))
  have hsum_lo : (S.card : ℝ) * (ε * x / (4 * Q * Real.log x)) ≤
      C₁ * x / (Real.log x) ^ (A + 2) := by
    calc (S.card : ℝ) * (ε * x / (4 * Q * Real.log x))
        = ∑ _p ∈ S, (ε * x / (4 * Q * Real.log x)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, Nat.maxPrimeCountingModError x p := Finset.sum_le_sum hpt
      _ ≤ ∑ p ∈ W, Nat.maxPrimeCountingModError x p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun p _ _ ↦ Nat.maxPrimeCountingModError_nonneg x p)
      _ ≤ C₁ * x / (Real.log x) ^ (A + 2) := hbv x (by linarith)
  have hfac_pos : 0 < ε * x / (4 * Q * Real.log x) := by positivity
  have hcard_le1 : (S.card : ℝ) ≤ (4 * C₁ / ε) * Q * (Real.log x) ^ (-(A + 1)) := by
    rw [← le_div_iff₀ hfac_pos] at hsum_lo
    refine hsum_lo.trans ?_
    have hpow_split : (Real.log x) ^ (A + 2) =
        (Real.log x) ^ (A + 1) * Real.log x := by
      rw [show A + 2 = (A + 1) + 1 by ring, Real.rpow_add hlogx_pos, Real.rpow_one]
    rw [hpow_split, Real.rpow_neg hlogx_pos.le]
    field_simp [hε0.ne', hx_pos.ne', hlogx_pos.ne', (by linarith : Q ≠ 0),
      (Real.rpow_pos_of_pos hlogx_pos (A + 1)).ne']
    exact le_rfl
  have hrpow1 : (Real.log x) ^ (-(A + 1)) ≤ (Real.log x) ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hrpow2 : (Real.log x) ^ (-A) ≤ (Real.log Q) ^ (-A) :=
    Real.rpow_le_rpow_of_nonpos hlogQ_pos hlogQ_le (by linarith)
  calc (S.card : ℝ)
      ≤ (4 * C₁ / ε) * Q * (Real.log x) ^ (-(A + 1)) := hcard_le1
    _ ≤ (4 * C₁ / ε) * Q * (Real.log Q) ^ (-A) :=
        mul_le_mul_of_nonneg_left (hrpow1.trans hrpow2) (by positivity)

/-- **Unconditional Brun–Titchmarsh zero-exception upper bound**: for every $\theta_1 < 1$,
there exists $X_0 \ge 4$ such that for all $x \ge X_0$, all $Q$ with $1 \le Q \le \frac{1}{2}
x^{\theta_1}$, and all $a \in \mathbb{Z}$, the band exceptional set
`PaperLib.NumberTheory.Sieve.progressionBandExceptions x Q a 0 (18 / (1 - θ₁))` is empty. -/
theorem exists_progressionBandExceptions_zero_upper_eq_empty {θ₁ : ℝ} (hθ1 : θ₁ < 1) :
    ∃ X₀ ≥ (4 : ℝ), ∀ {x Q : ℝ}, X₀ ≤ x → 1 ≤ Q → 2 * Q ≤ x ^ θ₁ → ∀ a : ℤ,
      progressionBandExceptions x Q a 0 (18 / (1 - θ₁)) = ∅ := by
  obtain ⟨X₀, hX₀, hpi_lo⟩ := exists_half_div_log_le_primeCounting
  refine ⟨X₀, by linarith, fun {x Q} hx hQ1 h2Q a ↦ ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro m hm
  rcases mem_progressionBandExceptions_iff.mp hm with ⟨hmC, hfail⟩
  rcases mem_coprimeDyadicModuli_iff.mp hmC with ⟨hmD, _⟩
  rcases (mem_dyadicModuli_iff (by linarith)).mp hmD with ⟨hQm, hm2Q⟩
  apply hfail
  have hx16 : 16 ≤ x := hX₀.trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := hQ1.trans_lt hQm
    exact_mod_cast this.le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have htot_pos : (0 : ℝ) < (m.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hm1)
  have hm_le_rpow : (m : ℝ) ≤ x ^ θ₁ := hm2Q.trans h2Q
  have hxθ_lt_x : x ^ θ₁ < x := by
    calc x ^ θ₁ < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hθ1
      _ = x := Real.rpow_one x
  have hm_lt_x : (m : ℝ) < x := hm_le_rpow.trans_lt hxθ_lt_x
  have hdiv_ge : x ^ (1 - θ₁) ≤ x / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    calc x ^ (1 - θ₁) * (m : ℝ)
        ≤ x ^ (1 - θ₁) * x ^ θ₁ :=
          mul_le_mul_of_nonneg_left hm_le_rpow (Real.rpow_nonneg hx_pos.le _)
      _ = x ^ ((1 - θ₁) + θ₁) := (Real.rpow_add hx_pos _ _).symm
      _ = x := by rw [sub_add_cancel, Real.rpow_one]
  have hlog_div : (1 - θ₁) * Real.log x ≤ Real.log (x / (m : ℝ)) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hdiv_ge
    rwa [Real.log_rpow hx_pos] at h1
  refine ⟨by simp, ?_⟩
  have hsub_pos : 0 < 1 - θ₁ := sub_pos.mpr hθ1
  calc (Nat.primeCountingMod x m a : ℝ)
      ≤ 9 * (x / ((m.totient : ℝ) * Real.log (x / (m : ℝ)))) :=
        Nat.primeCountingMod_le_nine_mul_div hm1 a hm_lt_x
    _ ≤ 9 * (x / ((m.totient : ℝ) * ((1 - θ₁) * Real.log x))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hx_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left hlog_div htot_pos.le))
          (by norm_num)
    _ = (18 / (1 - θ₁)) * (x / (2 * Real.log x)) / m.totient := by
        field_simp [htot_pos.ne', hsub_pos.ne', hlogx_pos.ne']; ring
    _ ≤ (18 / (1 - θ₁)) * (Nat.primeCounting ⌊x⌋₊ : ℝ) / m.totient :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpi_lo x hx) (by positivity)) htot_pos.le

/-- **Hypothesis-sharpness witness (necessity of coprimality)**: for every even modulus $m \ge 4$
and every real cutoff $x$, no prime satisfies $p \equiv 4 \pmod m$, so
`Nat.primeCountingMod x m 4 = 0`. -/
theorem primeCountingMod_four_eq_zero_of_even {m : ℕ} (hm4 : 4 ≤ m) (heven : Even m) (x : ℝ) :
    Nat.primeCountingMod x m 4 = 0 := by
  rw [Nat.primeCountingMod_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨_, hpr, hmod⟩
  rcases even_iff_two_dvd.mp heven with ⟨k, rfl⟩
  have hdvd_diff : ((2 * k : ℕ) : ℤ) ∣ (p : ℤ) - 4 := Int.modEq_iff_dvd.mp hmod.symm
  have h2_dvd_diff : (2 : ℤ) ∣ (p : ℤ) - 4 :=
    dvd_trans ⟨(k : ℤ), by push_cast; ring⟩ hdvd_diff
  have h2_dvd_p_int : (2 : ℤ) ∣ (p : ℤ) := by
    obtain ⟨t, ht⟩ := h2_dvd_diff
    exact ⟨t + 2, by linarith⟩
  have h2_dvd_p : 2 ∣ p := Int.natCast_dvd_natCast.mp h2_dvd_p_int
  have hp2 : p = 2 := ((hpr.eq_one_or_self_of_dvd 2 h2_dvd_p).resolve_left (by decide)).symm
  subst hp2
  have hm_dvd_2 : 2 * k ∣ 2 := by
    have : ((2 * k : ℕ) : ℤ) ∣ -(2 : ℤ) := by simpa using hdvd_diff
    exact Int.natCast_dvd_natCast.mp (dvd_neg.mp this)
  have : 2 * k ≤ 2 := Nat.le_of_dvd (by decide) hm_dvd_2
  omega

/-- **Hypothesis-sharpness witness (abundance of non-coprime moduli)**: for every $Q \ge 2$, at
least $\lfloor Q / 2 \rfloor_+$ integers in `PaperLib.NumberTheory.Sieve.dyadicModuli Q` are
even. -/
theorem card_dyadicModuli_filter_even_ge {Q : ℝ} (hQ : 2 ≤ Q) :
    ⌊Q / 2⌋₊ ≤ ((dyadicModuli Q).filter Even).card := by
  let I := Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b (h : 2 * a = 2 * b) ↦ by omega
  have hsub : I.image (fun k : ℕ ↦ 2 * k) ⊆ (dyadicModuli Q).filter Even := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    rcases Finset.mem_Ioc.mp hk with ⟨hk_lo, hk_hi⟩
    refine Finset.mem_filter.mpr ⟨(mem_dyadicModuli_iff (by linarith)).mpr ⟨?_, ?_⟩, ⟨k, by ring⟩⟩
    · have hgt : Q / 2 < (k : ℝ) := (Nat.floor_lt (by linarith)).mp hk_lo
      push_cast; linarith
    · have hle : (k : ℝ) ≤ Q := (Nat.le_floor_iff (by linarith)).mp hk_hi
      push_cast; linarith
  have hcard_I : I.card = ⌊Q⌋₊ - ⌊Q / 2⌋₊ := Nat.card_Ioc _ _
  have h2_floor : 2 * ⌊Q / 2⌋₊ ≤ ⌊Q⌋₊ := by
    refine Nat.le_floor ?_
    have hle : (⌊Q / 2⌋₊ : ℝ) ≤ Q / 2 := Nat.floor_le (by linarith)
    push_cast; linarith
  calc ⌊Q / 2⌋₊ ≤ ⌊Q⌋₊ - ⌊Q / 2⌋₊ := by omega
    _ = (I.image (fun k : ℕ ↦ 2 * k)).card := by
        rw [Finset.card_image_of_injective _ hinj, hcard_I]
    _ ≤ ((dyadicModuli Q).filter Even).card := Finset.card_le_card hsub

/-- **Hypothesis-sharpness counterexample (necessity of $Q < x$)**: whenever $2 \le x \le Q$ and
$0 < c_1$, every modulus in `dyadicModuli Q` fails the lower bound at $a = 1$, so
`progressionBandExceptions x Q 1 c₁ c₂ = dyadicModuli Q`. -/
theorem progressionBandExceptions_eq_dyadicModuli_of_le {x Q c₁ : ℝ} (hx : 2 ≤ x)
    (hQ : x ≤ Q) (hc₁ : 0 < c₁) (c₂ : ℝ) :
    progressionBandExceptions x Q 1 c₁ c₂ = dyadicModuli Q := by
  ext m
  rw [mem_progressionBandExceptions_iff, coprimeDyadicModuli_one]
  refine ⟨fun h ↦ h.1, fun hm ↦ ⟨hm, fun ⟨hlo, _⟩ ↦ ?_⟩⟩
  rcases (mem_dyadicModuli_iff (by linarith)).mp hm with ⟨hQm, _⟩
  have hm_pos : 0 < m := pos_of_mem_dyadicModuli hm
  have hpi_zero : Nat.primeCountingMod x m 1 = 0 := by
    rw [Nat.primeCountingMod_one_right,
      Nat.primesCongrOne_eq_empty_of_le (hQ.trans hQm.le), Finset.card_empty]
  have hpi_pos : 0 < (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    rw [Nat.cast_pos, ← Nat.primesLE_card_eq_primeCounting, Finset.card_pos]
    exact ⟨2, Nat.mem_primesLE.mpr ⟨Nat.le_floor hx, Nat.prime_two⟩⟩
  have htot_pos : 0 < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm_pos)
  have hpos_lhs : 0 < c₁ * (Nat.primeCounting ⌊x⌋₊ : ℝ) / m.totient := by positivity
  rw [hpi_zero, Nat.cast_zero] at hlo
  linarith

/-- **Hypothesis-sharpness counterexample (necessity of $\varepsilon < 1$)**: for $\varepsilon \ge
1$, no function $K_1 : \mathbb{R} \to \mathbb{R}$ can satisfy both $0 < K_1(\theta)$ on
$(0, 17 / 32)$ and $K_1(1 / 2) = 1 - \varepsilon$. -/
theorem not_exists_pos_on_Ioo_and_apply_half_eq_one_sub {ε : ℝ} (hε : 1 ≤ ε) :
    ¬ ∃ K₁ : ℝ → ℝ,
      (∀ θ ∈ Set.Ioo (0 : ℝ) (17 / 32), 0 < K₁ θ) ∧ K₁ (1 / 2) = 1 - ε := by
  rintro ⟨K₁, hpos, hhalf⟩
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) (17 / 32) := by constructor <;> norm_num
  have := hpos (1 / 2) hmem
  linarith

/-- **Structural base-case witness (non-vacuity of the averaged Brun–Titchmarsh profile)**: the
constant functions $K_1 \equiv 1$ and $K_2 \equiv 1$ satisfy all positivity, monotonicity,
normalization, and integral clauses of
`PaperLib.NumberTheory.Sieve.bakerHarman_mikawa_brunTitchmarsh_on_average` under standard Lean
axioms. -/
theorem exists_structural_brunTitchmarsh_profile :
    ∃ K₁ K₂ : ℝ → ℝ,
      (∀ θ ∈ Set.Ioo (0 : ℝ) (17 / 32), 0 < K₁ θ ∧ K₁ θ ≤ K₂ θ) ∧
      AntitoneOn K₁ (Set.Ioo (0 : ℝ) (17 / 32)) ∧
      MonotoneOn K₂ (Set.Ioo (0 : ℝ) 1) ∧
      K₁ (1 / 2) = 1 ∧
      K₂ (1 / 2) = 1 ∧
      (∫ θ in (1 / 2 : ℝ)..(677 / 1000 : ℝ), K₂ θ) < 1 / 2 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro _ _; exact ⟨zero_lt_one, le_rfl⟩
  · intro _ _ _ _ _; exact le_rfl
  · intro _ _ _ _ _; exact le_rfl
  · rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num

/-- **Hypothesis-sharpness counterexample (necessity of the averaged Brun–Titchmarsh bound
$\int_{1/2}^{677/1000} K_2(\theta)\,d\theta < 1/2$)**: no monotone function $K_2$ on $(0, 1)$
with $K_2(1/2) = 3$ can satisfy $\int_{1/2}^{677/1000} K_2(\theta)\,d\theta < 1/2$, since
monotonicity forces the integral to be at least $3 \cdot 177 / 1000 = 531 / 1000 > 1/2$. -/
theorem not_exists_monotone_apply_half_eq_three_integral_lt_half :
    ¬ ∃ K₂ : ℝ → ℝ,
      MonotoneOn K₂ (Set.Ioo (0 : ℝ) 1) ∧
      K₂ (1 / 2) = 3 ∧
      (∫ θ in (1 / 2 : ℝ)..(677 / 1000 : ℝ), K₂ θ) < 1 / 2 := by
  rintro ⟨K₂, hmono, hhalf, hint⟩
  have hsub : Set.uIcc (1 / 2 : ℝ) (677 / 1000) ⊆ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hK₂_int : IntervalIntegrable K₂ MeasureTheory.volume (1 / 2) (677 / 1000) :=
    (hmono.mono hsub).intervalIntegrable
  have hle : (∫ _ in (1 / 2 : ℝ)..(677 / 1000 : ℝ), (3 : ℝ)) ≤
      ∫ θ in (1 / 2 : ℝ)..(677 / 1000 : ℝ), K₂ θ := by
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hK₂_int ?_
    intro θ hθ
    rw [← hhalf]
    exact hmono ⟨by norm_num, by norm_num⟩ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ hθ.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  norm_num at hle
  linarith

end StandardAxiomBaseAndSharpness

/-! ### 3. Canonical Baker–Harman–Mikawa Megatheorem and Standard Corollaries -/

section MegatheoremAndCorollaries

/-- **Baker–Harman–Mikawa averaged Brun–Titchmarsh theorem**: there exist profile functions
$K_1, K_2 : \mathbb{R} \to \mathbb{R}$ with $0 < K_1(\theta) \le K_2(\theta)$ on $(0, 17 / 32)$,
$K_1$ antitone on $(0, 17 / 32)$, $K_2$ monotone on $(0, 1)$, $K_1(1 / 2) = K_2(1 / 2) = 1$,
and $\int_{1/2}^{677/1000} K_2(\theta)\,d\theta < 1 / 2$, such that for every
$\varepsilon \in (0, 1)$, every nonzero residue $a \in \mathbb{Z}$, every compact exponent
subinterval $[\theta_0, \theta_1] \subseteq (0, 1)$, and every $A > 0$, uniformly for
sufficiently large $x$ and all $Q \in [x^{\theta_0}, x^{\theta_1}]$, at most
$O(Q (\log Q)^{-A})$ coprime moduli $m \in \mathcal{D}_a(Q)$ violate the upper progression bound
with $(1 + \varepsilon) K_2(\log Q / \log x)$ (and, whenever $\theta_1 < 17 / 32$, also the lower
progression bound with $(1 - \varepsilon) K_1(\log Q / \log x)$).

Combines:
- E. Bombieri, *On the large sieve*, Mathematika **12** (1965), 201–225,
  `doi:10.1112/s0025579300005313`, and A. I. Vinogradov, *The density hypothesis for Dirichlet
  L-series*, Izv. Akad. Nauk SSSR Ser. Mat. **29** (1965), 903–934 (for $0 < \theta < 1 / 2$);
- E. Bombieri, J. B. Friedlander, and H. Iwaniec, *Primes in arithmetic progressions to large
  moduli*, Acta Math. **156** (1986), 203–251, `doi:10.1007/bf02399204`;
- R. C. Baker and G. Harman, *The Brun–Titchmarsh theorem on average*, in *Analytic Number
  Theory*, Vol. 1, Progr. Math. **138**, Birkhäuser Boston, 1996, pp. 39–103,
  `doi:10.1007/978-1-4612-4086-0_4`, Theorem 1 (supplying $K_1(1/2) = K_2(1/2) = 1$, positive
  lower bounds on $[1/2, 13/25]$, and the upper profile $K_2$ with
  $\int_{1/2}^{677/1000} K_2(\theta)\,d\theta < 1 / 2$, extended to $(677/1000, 1)$ by the
  unconditional Brun–Titchmarsh inequality);
- H. Mikawa, *On primes in arithmetic progressions*, Tsukuba J. Math. **25** (2001), 121–153,
  `doi:10.21099/tkbjm/1496164216`, Theorem 1 and Proposition 2 (extending $K_1(\theta) > 0$ to
  $13 / 25 \le \theta < 17 / 32$; see also W. D. Banks and I. E. Shparlinski, J. Aust. Math. Soc.
  **82** (2007), 133–147, Lemma 2.1, and J. Wu, Arch. Math. (Basel) **112** (2019), 387–393,
  Lemma 2.2). -/
megatheorem bakerHarman_mikawa_brunTitchmarsh_on_average :
    ∃ K₁ K₂ : ℝ → ℝ,
      (∀ θ ∈ Set.Ioo (0 : ℝ) (17 / 32), 0 < K₁ θ ∧ K₁ θ ≤ K₂ θ) ∧
      AntitoneOn K₁ (Set.Ioo (0 : ℝ) (17 / 32)) ∧
      MonotoneOn K₂ (Set.Ioo (0 : ℝ) 1) ∧
      K₁ (1 / 2) = 1 ∧
      K₂ (1 / 2) = 1 ∧
      (∫ θ in (1 / 2 : ℝ)..(677 / 1000 : ℝ), K₂ θ) < 1 / 2 ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∀ {a : ℤ}, a ≠ 0 →
          ∀ {θ₀ θ₁ A : ℝ}, 0 < θ₀ → θ₀ ≤ θ₁ → θ₁ < 1 → 0 < A →
            ∃ C > (0 : ℝ), ∃ X₀ ≥ (2 : ℝ), ∀ {x Q : ℝ}, X₀ ≤ x →
              x ^ θ₀ ≤ Q → Q ≤ x ^ θ₁ →
              ((progressionBandExceptions x Q a
                  (if θ₁ < 17 / 32 then (1 - ε) * K₁ (Real.log Q / Real.log x) else 0)
                  ((1 + ε) * K₂ (Real.log Q / Real.log x))).card : ℝ) ≤
                C * Q * (Real.log Q) ^ (-A)

/-- **Bombieri–Vinogradov, Baker–Harman (1996), and Mikawa (2001) two-sided prime progression
equidistribution** (corollary of
`PaperLib.NumberTheory.Sieve.bakerHarman_mikawa_brunTitchmarsh_on_average`): for every
$\varepsilon \in (0, 1)$, there exist functions $K_1, K_2 : \mathbb{R} \to \mathbb{R}$ with
$0 < K_1(\theta) < K_2(\theta)$ on $(0, 17 / 32)$, $K_1$ antitone and $K_2$ monotone on
$(0, 17 / 32)$, $K_1(1 / 2) = 1 - \varepsilon$, and $K_2(1 / 2) = 1 + \varepsilon$, such that for
every nonzero residue $a \in \mathbb{Z}$, every compact exponent subinterval
$[\theta_0, \theta_1] \subseteq (0, 17 / 32)$, and every $A > 0$, uniformly for sufficiently large
$x$ and all $Q \in [x^{\theta_0}, x^{\theta_1}]$, at most $O(Q (\log Q)^{-A})$ coprime moduli
$m \in \mathcal{D}_a(Q)$ fail the two-sided progression bound with constants
$K_1(\log Q / \log x)$ and $K_2(\log Q / \log x)$. -/
@[megatheorem_corollary]
theorem mikawa_progression_equidistribution {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K₁ K₂ : ℝ → ℝ,
      (∀ θ ∈ Set.Ioo (0 : ℝ) (17 / 32), 0 < K₁ θ ∧ K₁ θ < K₂ θ) ∧
      AntitoneOn K₁ (Set.Ioo (0 : ℝ) (17 / 32)) ∧
      MonotoneOn K₂ (Set.Ioo (0 : ℝ) (17 / 32)) ∧
      K₁ (1 / 2) = 1 - ε ∧
      K₂ (1 / 2) = 1 + ε ∧
      ∀ {a : ℤ}, a ≠ 0 →
        ∀ {θ₀ θ₁ A : ℝ}, 0 < θ₀ → θ₀ ≤ θ₁ → θ₁ < 17 / 32 → 0 < A →
          ∃ C > (0 : ℝ), ∃ X₀ ≥ (2 : ℝ), ∀ {x Q : ℝ}, X₀ ≤ x →
            x ^ θ₀ ≤ Q → Q ≤ x ^ θ₁ →
            ((progressionBandExceptions x Q a
                (K₁ (Real.log Q / Real.log x))
                (K₂ (Real.log Q / Real.log x))).card : ℝ) ≤
              C * Q * (Real.log Q) ^ (-A) := by
  obtain ⟨K₁, K₂, hpos, hanti, hmono, hK₁, hK₂, _, hbd⟩ :=
    bakerHarman_mikawa_brunTitchmarsh_on_average
  refine ⟨fun θ ↦ (1 - ε) * K₁ θ, fun θ ↦ (1 + ε) * K₂ θ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨h1, h12⟩ := hpos θ hθ
    exact ⟨mul_pos (by linarith) h1, by nlinarith⟩
  · intro θ₁ hθ₁ θ₂ hθ₂ hle
    exact mul_le_mul_of_nonneg_left (hanti hθ₁ hθ₂ hle) (by linarith)
  · intro θ₁ hθ₁ θ₂ hθ₂ hle
    have hsub : Set.Ioo (0 : ℝ) (17 / 32) ⊆ Set.Ioo (0 : ℝ) 1 :=
      Set.Ioo_subset_Ioo_right (by norm_num)
    exact mul_le_mul_of_nonneg_left (hmono (hsub hθ₁) (hsub hθ₂) hle) (by linarith)
  · dsimp only; rw [hK₁, mul_one]
  · dsimp only; rw [hK₂, mul_one]
  · intro a ha θ₀ θ₁ A hθ₀ hθ₀₁ hθ₁ hA
    obtain ⟨C, hC, X₀, hX₀, hX⟩ := hbd hε0 hε1 ha hθ₀ hθ₀₁ (by linarith) hA
    refine ⟨C, hC, X₀, hX₀, fun {x Q} hx hQ₀ hQ₁ ↦ ?_⟩
    simpa [hθ₁] using hX hx hQ₀ hQ₁

/-- Pointwise exponent specialization ($Q = x^\theta$, $\theta \in (0, 17 / 32)$) of
`PaperLib.NumberTheory.Sieve.mikawa_progression_equidistribution`. -/
@[megatheorem_corollary]
theorem mikawa_progression_equidistribution_pointwise {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K₁ K₂ : ℝ → ℝ,
      (∀ θ ∈ Set.Ioo (0 : ℝ) (17 / 32), 0 < K₁ θ ∧ K₁ θ < K₂ θ) ∧
      AntitoneOn K₁ (Set.Ioo (0 : ℝ) (17 / 32)) ∧
      MonotoneOn K₂ (Set.Ioo (0 : ℝ) (17 / 32)) ∧
      K₁ (1 / 2) = 1 - ε ∧
      K₂ (1 / 2) = 1 + ε ∧
      ∀ {a : ℤ}, a ≠ 0 →
        ∀ {θ A : ℝ}, 0 < θ → θ < 17 / 32 → 0 < A →
          ∃ C > (0 : ℝ), ∃ X₀ ≥ (2 : ℝ), ∀ {x : ℝ}, X₀ ≤ x →
            ((progressionBandExceptions x (x ^ θ) a (K₁ θ) (K₂ θ)).card : ℝ) ≤
              C * x ^ θ * (Real.log (x ^ θ)) ^ (-A) := by
  obtain ⟨K₁, K₂, hpos, hanti, hmono, hK₁, hK₂, hbd⟩ :=
    mikawa_progression_equidistribution hε0 hε1
  refine ⟨K₁, K₂, hpos, hanti, hmono, hK₁, hK₂, fun {a} ha {θ A} hθ0 hθ1 hA ↦ ?_⟩
  obtain ⟨C, hC, X₀, hX₀, hX⟩ := hbd ha hθ0 le_rfl hθ1 hA
  refine ⟨C, hC, X₀, hX₀, fun {x} hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith [hX₀.trans hx])
  have hratio : Real.log (x ^ θ) / Real.log x = θ := by
    rw [Real.log_rpow (by linarith [hX₀.trans hx]), mul_div_cancel_right₀ _ hlogx_pos.ne']
  simpa [hratio] using hX hx le_rfl le_rfl

/-- Specialization of `PaperLib.NumberTheory.Sieve.mikawa_progression_equidistribution` to
residue $a = 1$ across compact exponent subintervals $[\theta_0, \theta_1] \subseteq (0, 17 / 32)$.
-/
@[megatheorem_corollary]
theorem mikawa_progression_equidistribution_congrOne {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K₁ K₂ : ℝ → ℝ,
      (∀ θ ∈ Set.Ioo (0 : ℝ) (17 / 32), 0 < K₁ θ ∧ K₁ θ < K₂ θ) ∧
      AntitoneOn K₁ (Set.Ioo (0 : ℝ) (17 / 32)) ∧
      MonotoneOn K₂ (Set.Ioo (0 : ℝ) (17 / 32)) ∧
      K₁ (1 / 2) = 1 - ε ∧
      K₂ (1 / 2) = 1 + ε ∧
      ∀ {θ₀ θ₁ A : ℝ}, 0 < θ₀ → θ₀ ≤ θ₁ → θ₁ < 17 / 32 → 0 < A →
        ∃ C > (0 : ℝ), ∃ X₀ ≥ (2 : ℝ), ∀ {x Q : ℝ}, X₀ ≤ x →
          x ^ θ₀ ≤ Q → Q ≤ x ^ θ₁ →
          ((progressionBandExceptions x Q 1
              (K₁ (Real.log Q / Real.log x))
              (K₂ (Real.log Q / Real.log x))).card : ℝ) ≤
            C * Q * (Real.log Q) ^ (-A) := by
  obtain ⟨K₁, K₂, hpos, hanti, hmono, hK₁, hK₂, hbd⟩ :=
    mikawa_progression_equidistribution hε0 hε1
  exact ⟨K₁, K₂, hpos, hanti, hmono, hK₁, hK₂, fun hθ0 hθ01 hθ1 hA ↦
    hbd one_ne_zero hθ0 hθ01 hθ1 hA⟩

/-- Pointwise specialization ($Q = x^\theta$, $a = 1$) of
`PaperLib.NumberTheory.Sieve.mikawa_progression_equidistribution`. -/
@[megatheorem_corollary]
theorem mikawa_progression_equidistribution_congrOne_pointwise {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K₁ K₂ : ℝ → ℝ,
      (∀ θ ∈ Set.Ioo (0 : ℝ) (17 / 32), 0 < K₁ θ ∧ K₁ θ < K₂ θ) ∧
      AntitoneOn K₁ (Set.Ioo (0 : ℝ) (17 / 32)) ∧
      MonotoneOn K₂ (Set.Ioo (0 : ℝ) (17 / 32)) ∧
      K₁ (1 / 2) = 1 - ε ∧
      K₂ (1 / 2) = 1 + ε ∧
      ∀ {θ A : ℝ}, 0 < θ → θ < 17 / 32 → 0 < A →
        ∃ C > (0 : ℝ), ∃ X₀ ≥ (2 : ℝ), ∀ {x : ℝ}, X₀ ≤ x →
          ((progressionBandExceptions x (x ^ θ) 1 (K₁ θ) (K₂ θ)).card : ℝ) ≤
            C * x ^ θ * (Real.log (x ^ θ)) ^ (-A) := by
  obtain ⟨K₁, K₂, hpos, hanti, hmono, hK₁, hK₂, hbd⟩ :=
    mikawa_progression_equidistribution_pointwise hε0 hε1
  exact ⟨K₁, K₂, hpos, hanti, hmono, hK₁, hK₂, fun hθ0 hθ1 hA ↦
    hbd one_ne_zero hθ0 hθ1 hA⟩

/-- **Uniform dyadic progression lower bound beyond $x^{1/2}$**: for every $\theta_1 \in
[1 / 2, 17 / 32)$ and every $A > 0$, there exist constants $c_0 > 0$, $C > 0$, and $X_0 \ge 16$
such that for all $x \ge X_0$ and all $Q \in [x^{1/2}, x^{\theta_1}]$, at most
$C Q (\log x)^{-A}$ integers $m \in \mathcal{D}(Q)$ violate
$\pi(x; m, 1) > c_0 \frac{x}{\varphi(m) \log x}$. -/
@[megatheorem_corollary]
theorem exists_mikawa_dyadic_lower_bound_congrOne {θ₁ A : ℝ}
    (hθ_lo : 1 / 2 ≤ θ₁) (hθ_hi : θ₁ < 17 / 32) (hA : 0 < A) :
    ∃ c₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ X₀ ≥ (16 : ℝ), ∀ {x Q : ℝ}, X₀ ≤ x →
      x ^ (1 / 2 : ℝ) ≤ Q → Q ≤ x ^ θ₁ →
      (((dyadicModuli Q).filter fun m : ℕ ↦
          (Nat.primeCountingMod x m 1 : ℝ) ≤
            c₀ * x / ((m.totient : ℝ) * Real.log x)).card : ℝ) ≤
        C * Q * (Real.log x) ^ (-A) := by
  obtain ⟨K₁, K₂, hpos, hanti, _, _, _, hbd⟩ :=
    mikawa_progression_equidistribution_congrOne (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C₁, hC₁, X₁, _, hmik⟩ :=
    hbd (θ₀ := 1 / 2) (θ₁ := θ₁) (by norm_num) hθ_lo hθ_hi hA
  obtain ⟨C_pi, _, hpi_err⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  have hθ₁_mem : θ₁ ∈ Set.Ioo (0 : ℝ) (17 / 32) := ⟨by linarith, hθ_hi⟩
  have hK₁_pos : 0 < K₁ θ₁ := (hpos θ₁ hθ₁_mem).1
  let c₀ : ℝ := K₁ θ₁ / 2
  let X₀ : ℝ := max (max 16 X₁) (Real.exp (max 2 (4 * C_pi)))
  refine ⟨c₀, by dsimp [c₀]; positivity, C₁ * (2 : ℝ) ^ A, by positivity,
    X₀, le_trans (le_max_left 16 X₁) (le_max_left _ _), fun {x Q} hx hQ_lo hQ_hi ↦ ?_⟩
  have hx16 : 16 ≤ x := le_trans (le_max_left 16 X₁) ((le_max_left _ _).trans hx)
  have hxX₁ : X₁ ≤ x := le_trans (le_max_right 16 X₁) ((le_max_left _ _).trans hx)
  have hexp : Real.exp (max 2 (4 * C_pi)) ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : max 2 (4 * C_pi) ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h1
  have hlogx_pos : 0 < Real.log x := by linarith [le_max_left 2 (4 * C_pi)]
  have h4C_le : 4 * C_pi ≤ Real.log x := (le_max_right 2 (4 * C_pi)).trans hlogx_ge
  have hpi_gt : x / (2 * Real.log x) < (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    have hsub := (abs_le.mp (hpi_err x (by linarith))).1
    have hbd_c : C_pi * x / (Real.log x) ^ 2 ≤ x / (4 * Real.log x) := by
      rw [sq, div_le_div_iff₀ (mul_pos hlogx_pos hlogx_pos) (mul_pos (by norm_num) hlogx_pos)]
      nlinarith [mul_le_mul_of_nonneg_right h4C_le (mul_nonneg hx_pos.le hlogx_pos.le)]
    have hpos_q : 0 < x / (4 * Real.log x) := by positivity
    have hrew : x / Real.log x - x / (4 * Real.log x) =
        x / (2 * Real.log x) + x / (4 * Real.log x) := by ring
    linarith
  have hQ_gt1 : 1 < Q := by
    have : 1 < x ^ (1 / 2 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
    exact this.trans_le hQ_lo
  have hlogQ_ge : Real.log x / 2 ≤ Real.log Q := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hQ_lo
    rw [Real.log_rpow hx_pos] at h1
    linarith
  have hlogQ_le : Real.log Q ≤ θ₁ * Real.log x := by
    have h1 := Real.log_le_log (by linarith) hQ_hi
    rwa [Real.log_rpow hx_pos] at h1
  set θ := Real.log Q / Real.log x
  have hθ_ge_half : 1 / 2 ≤ θ := by
    dsimp [θ]; rw [le_div_iff₀ hlogx_pos]; linarith
  have hθ_le : θ ≤ θ₁ := by
    dsimp [θ]; rw [div_le_iff₀ hlogx_pos]; exact hlogQ_le
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) (17 / 32) := ⟨by linarith, hθ_le.trans_lt hθ_hi⟩
  have hK₁_mono : K₁ θ₁ ≤ K₁ θ := hanti hθ_mem hθ₁_mem hθ_le
  have hsub : ((dyadicModuli Q).filter fun m : ℕ ↦
        (Nat.primeCountingMod x m 1 : ℝ) ≤ c₀ * x / ((m.totient : ℝ) * Real.log x)) ⊆
      progressionBandExceptions x Q 1 (K₁ θ) (K₂ θ) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmD, hle⟩
    rw [mem_progressionBandExceptions_iff, coprimeDyadicModuli_one]
    refine ⟨hmD, fun ⟨hlo, _⟩ ↦ ?_⟩
    have hm_pos : 0 < m := pos_of_mem_dyadicModuli hmD
    have htot_pos : (0 : ℝ) < (m.totient : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr hm_pos)
    have hstrict : c₀ * x / ((m.totient : ℝ) * Real.log x) <
        K₁ θ * (Nat.primeCounting ⌊x⌋₊ : ℝ) / m.totient := by
      calc c₀ * x / ((m.totient : ℝ) * Real.log x)
          = K₁ θ₁ * (x / (2 * Real.log x)) / m.totient := by dsimp [c₀]; ring
        _ < K₁ θ₁ * (Nat.primeCounting ⌊x⌋₊ : ℝ) / m.totient :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hpi_gt hK₁_pos) htot_pos
        _ ≤ K₁ θ * (Nat.primeCounting ⌊x⌋₊ : ℝ) / m.totient :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK₁_mono (Nat.cast_nonneg _)) htot_pos.le
    exact (hle.trans_lt hstrict).not_ge hlo
  have hrpow_bd : (Real.log Q) ^ (-A) ≤ (2 : ℝ) ^ A * (Real.log x) ^ (-A) := by
    have hhalf_pos : 0 < Real.log x / 2 := by positivity
    calc (Real.log Q) ^ (-A)
        ≤ (Real.log x / 2) ^ (-A) :=
          Real.rpow_le_rpow_of_nonpos hhalf_pos hlogQ_ge (by linarith)
      _ = (Real.log x) ^ (-A) / (2 : ℝ) ^ (-A) :=
          Real.div_rpow hlogx_pos.le (by norm_num) (-A)
      _ = (2 : ℝ) ^ A * (Real.log x) ^ (-A) := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  calc (((dyadicModuli Q).filter fun m : ℕ ↦
          (Nat.primeCountingMod x m 1 : ℝ) ≤ c₀ * x / ((m.totient : ℝ) * Real.log x)).card : ℝ)
      ≤ ((progressionBandExceptions x Q 1 (K₁ θ) (K₂ θ)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ C₁ * Q * (Real.log Q) ^ (-A) := hmik hxX₁ hQ_lo hQ_hi
    _ ≤ C₁ * Q * ((2 : ℝ) ^ A * (Real.log x) ^ (-A)) :=
        mul_le_mul_of_nonneg_left hrpow_bd (by positivity)
    _ = C₁ * (2 : ℝ) ^ A * Q * (Real.log x) ^ (-A) := by ring

end MegatheoremAndCorollaries

end PaperLib.NumberTheory.Sieve
