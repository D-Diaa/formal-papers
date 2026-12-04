/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.NumberTheory.Transcendental.GelfondSchneider.Gelfond.Theorem

/-!
# Rational Trigonometric Values and the Gelfond–Schneider Dichotomy

This module formalizes Olmsted's / Niven's theorem classifying rational values of $\cos(\pi q)$ and
$\sin(\pi q)$ at rational arguments $q \in \mathbb{Q}$, together with the complete algebraicity
and Gelfond–Schneider transcendence dichotomy for $\cos(\pi b)$, $\sin(\pi b)$, and
$\frac{1}{\pi}\arcsin(r)$ at algebraic and rational inputs.

The integrality of $2\cos(\pi q)$ and $2\sin(\pi q)$ over $\mathbb{Z}$ is proved via the rescaled
Chebyshev polynomials `Polynomial.Chebyshev.C ℤ`, which are monic of degree $n$ for all $n \ge 1$
and satisfy $C_n(2\cos\theta) = 2\cos(n\theta)$. Combining this with the integral closure of
$\mathbb{Z}$ in $\mathbb{Q}$ yields Olmsted's classification
$\cos(\pi q), \sin(\pi q) \in \{-1, -1/2, 0, 1/2, 1\}$ whenever $q \in \mathbb{Q}$ and the value
is rational. For algebraic irrational $b$, applying the Gelfond–Schneider theorem
(`TauCeti.transcendental_exp_mul`) to $\lambda = i\pi$ shows that both $\sin(\pi b)$ and
$\cos(\pi b)$ are transcendental over $\mathbb{Q}$, which in turn forces
$\frac{1}{\pi}\arcsin(r)$ to be transcendental over $\mathbb{Q}$ for every rational
$r \in [-1, 1] \setminus \{-1, -1/2, 0, 1/2, 1\}$.

All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `Real.isIntegral_two_mul_cos_pi_mul_rat`, `Real.isIntegral_two_mul_sin_pi_mul_rat`:
  for every $q \in \mathbb{Q}$, both $2\cos(\pi q)$ and $2\sin(\pi q)$ are algebraic integers over
  $\mathbb{Z}$.
- `Real.cos_pi_mul_rat_mem_of_rat`, `Real.sin_pi_mul_rat_mem_of_rat`:
  Olmsted's / Niven's theorem: if $q, r \in \mathbb{Q}$ satisfy $\cos(\pi q) = r$ or
  $\sin(\pi q) = r$, then $r \in \{-1, -1/2, 0, 1/2, 1\}$.
- `Real.isAlgebraic_rat_cos_pi_mul_rat`, `Real.isAlgebraic_rat_sin_pi_mul_rat`:
  algebraicity of $\cos(\pi q)$ and $\sin(\pi q)$ over $\mathbb{Q}$ for every $q \in \mathbb{Q}$.
- `Real.transcendental_rat_sin_pi_mul_of_isAlgebraic`,
  `Real.transcendental_rat_cos_pi_mul_of_isAlgebraic`:
  transcendence over $\mathbb{Q}$ of $\sin(\pi b)$ and $\cos(\pi b)$ for every algebraic
  irrational real number $b$.
- `Real.transcendental_rat_arcsin_div_pi_of_rat`:
  transcendence over $\mathbb{Q}$ of $\frac{1}{\pi}\arcsin(r)$ for every rational
  $r \in [-1, 1] \setminus \{-1, -1/2, 0, 1/2, 1\}$.
- `Real.transcendental_rat_sin_pi_mul_sqrt_two`, `Real.transcendental_rat_arcsin_one_third_div_pi`,
  `Real.sin_pi_mul_one_sixth`, `Real.isAlgebraic_rat_arcsin_half_div_pi`:
  concrete transcendence witnesses and boundary sharpness witnesses.

## References

* D. H. Lehmer, *A note on trigonometric algebraic numbers* (1933), The American Mathematical
  Monthly 40.
* J. M. H. Olmsted, *Rational values of trigonometric functions* (1945), The American
  Mathematical Monthly 52.
* I. Niven, *Numbers: Rational and Irrational* (1961), Random House / Mathematical Association
  of America.
* A. O. Gelfond, *Sur le septième problème de Hilbert* (1934), Izv. Akad. Nauk SSSR;
  T. Schneider, *Transzendenzuntersuchungen periodischer Funktionen. I* (1934), J. Reine
  Angew. Math. 172.

## Tags

trigonometric values, Olmsted's theorem, Niven's theorem, Chebyshev polynomials,
Gelfond–Schneider theorem, transcendence
-/

public section

namespace Real

section PrivateHelpers

open _root_.Polynomial

/-- Degree and monicity of the rescaled Chebyshev polynomials `Polynomial.Chebyshev.C ℤ n` for
natural indices `n : ℕ`: `degree = n` for every `n`, and `Monic` for every `n ≥ 1`. -/
private lemma degree_and_monic_chebyshev_C_int :
    ∀ n : ℕ, (Polynomial.Chebyshev.C ℤ (n : ℤ)).degree = (n : WithBot ℕ) ∧
      (1 ≤ n → (Polynomial.Chebyshev.C ℤ (n : ℤ)).Monic)
  | 0 => by
    refine ⟨?_, fun h ↦ by omega⟩
    rw [Nat.cast_zero, Polynomial.Chebyshev.C_zero]
    have h2 : (2 : ℤ[X]) = Polynomial.C (2 : ℤ) := by norm_num
    rw [h2, Polynomial.degree_C (by norm_num)]
    rfl
  | 1 => by
    refine ⟨?_, fun _ ↦ ?_⟩
    · rw [Nat.cast_one, Polynomial.Chebyshev.C_one, Polynomial.degree_X]
      rfl
    · rw [Nat.cast_one, Polynomial.Chebyshev.C_one]
      exact Polynomial.monic_X
  | n + 2 => by
    have ih0 := degree_and_monic_chebyshev_C_int n
    have ih1 := degree_and_monic_chebyshev_C_int (n + 1)
    have hmon1 : (Polynomial.Chebyshev.C ℤ ((n + 1 : ℕ) : ℤ)).Monic :=
      ih1.2 (Nat.succ_le_succ (Nat.zero_le n))
    have hrec : Polynomial.Chebyshev.C ℤ ((n + 2 : ℕ) : ℤ) =
        X * Polynomial.Chebyshev.C ℤ ((n + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.C ℤ (n : ℤ) := by
      push_cast
      simpa only [add_assoc, one_add_one_eq_two] using Polynomial.Chebyshev.C_add_two ℤ (n : ℤ)
    have hXmul_mon : (X * Polynomial.Chebyshev.C ℤ ((n + 1 : ℕ) : ℤ)).Monic :=
      Polynomial.monic_X.mul hmon1
    have hXmul_deg : (X * Polynomial.Chebyshev.C ℤ ((n + 1 : ℕ) : ℤ)).degree =
        ((n + 2 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_mul, Polynomial.degree_X, ih1.1]
      exact_mod_cast (by omega : 1 + (n + 1) = n + 2)
    have hlt : (Polynomial.Chebyshev.C ℤ (n : ℤ)).degree <
        (X * Polynomial.Chebyshev.C ℤ ((n + 1 : ℕ) : ℤ)).degree := by
      rw [ih0.1, hXmul_deg]
      exact Nat.cast_lt.mpr (by omega)
    refine ⟨?_, fun _ ↦ ?_⟩
    · rw [hrec, Polynomial.degree_sub_eq_left_of_degree_lt hlt, hXmul_deg]
    · rw [hrec, Polynomial.Monic, Polynomial.leadingCoeff_sub_of_degree_lt hlt]
      exact hXmul_mon

/-- Complementary-angle reduction `sin (π q) = cos (π (1 / 2 - q))` at rational multiples. -/
private lemma sin_pi_mul_rat_eq_cos (q : ℚ) :
    Real.sin (Real.pi * (q : ℝ)) = Real.cos (Real.pi * ((1 / 2 - q : ℚ) : ℝ)) := by
  rw [← Real.cos_pi_div_two_sub]
  congr 1
  push_cast
  ring

/-- For every algebraic real number `b` that is irrational, `exp (i π b)` is transcendental over
`ℚ`. -/
private lemma transcendental_rat_exp_I_mul_pi_mul {b : ℝ} (hb : IsAlgebraic ℚ b)
    (hirr : Irrational b) :
    Transcendental ℚ (Complex.exp ((b : ℂ) * (Complex.I * (Real.pi : ℂ)))) := by
  have hl : Complex.I * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hα : IsAlgebraic ℚ (Complex.exp (Complex.I * (Real.pi : ℂ))) := by
    rw [mul_comm, Complex.exp_pi_mul_I]
    exact isAlgebraic_one.neg
  have hβ : IsAlgebraic ℚ (b : ℂ) := hb.algebraMap (A := ℂ)
  have hirrC : ∀ q : ℚ, (b : ℂ) ≠ (q : ℂ) := by
    intro q hq
    have hbq : b = (q : ℝ) := Complex.ofReal_injective (by simpa using hq)
    exact hirr ⟨q, hbq.symm⟩
  exact TauCeti.transcendental_exp_mul hl hα hβ hirrC

end PrivateHelpers

section RationalIntegrality

open _root_.Polynomial

/-- For every rational number `q`, `2 * Real.cos (Real.pi * q)` is integral over `ℤ`. -/
theorem isIntegral_two_mul_cos_pi_mul_rat (q : ℚ) :
    IsIntegral ℤ (2 * Real.cos (Real.pi * q)) := by
  let s : ℤ := if Even q.num then 1 else -1
  let p : ℤ[X] := Polynomial.Chebyshev.C ℤ (q.den : ℤ) - Polynomial.C (2 * s)
  have hdeg_mon := degree_and_monic_chebyshev_C_int q.den
  have hden1 : 1 ≤ q.den := q.den_pos
  have hlt : (Polynomial.C (2 * s)).degree < (Polynomial.Chebyshev.C ℤ (q.den : ℤ)).degree := by
    rw [hdeg_mon.1]
    exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr q.den_pos)
  refine ⟨p, ?_, ?_⟩
  · change (Polynomial.Chebyshev.C ℤ (q.den : ℤ) - Polynomial.C (2 * s)).Monic
    rw [Polynomial.Monic, Polynomial.leadingCoeff_sub_of_degree_lt hlt]
    exact hdeg_mon.2 hden1
  · have hmul : ((q.den : ℤ) : ℝ) * (Real.pi * (q : ℝ)) = (q.num : ℝ) * Real.pi := by
      have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
        simpa using (Rat.cast_def q : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ))
      have hden0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      rw [hq]
      push_cast
      field_simp [hden0]
    have hs : ((-1 : ℝ) ^ q.num) = (s : ℝ) := by
      rw [neg_one_zpow_eq_ite]
      dsimp only [s]
      split_ifs <;> norm_num
    change Polynomial.aeval (2 * Real.cos (Real.pi * q))
      (Polynomial.Chebyshev.C ℤ (q.den : ℤ) - Polynomial.C (2 * s)) = 0
    rw [map_sub, Polynomial.Chebyshev.aeval_C, Polynomial.aeval_C,
      Polynomial.Chebyshev.C_two_mul_real_cos, hmul, Real.cos_int_mul_pi, hs]
    simp

/-- For every rational number `q`, `2 * Real.sin (Real.pi * q)` is integral over `ℤ`. -/
theorem isIntegral_two_mul_sin_pi_mul_rat (q : ℚ) :
    IsIntegral ℤ (2 * Real.sin (Real.pi * q)) := by
  rw [sin_pi_mul_rat_eq_cos q]
  exact isIntegral_two_mul_cos_pi_mul_rat (1 / 2 - q)

/-- **Olmsted's theorem for cosine.** If `q` and `r` are rational numbers satisfying
`Real.cos (Real.pi * q) = r`, then `r ∈ {-1, -(1 / 2), 0, 1 / 2, 1}`. -/
theorem cos_pi_mul_rat_mem_of_rat {q r : ℚ} (h : Real.cos (Real.pi * q) = r) :
    r ∈ ({-1, -(1 / 2), 0, 1 / 2, 1} : Set ℚ) := by
  have hintR : IsIntegral ℤ (algebraMap ℚ ℝ (2 * r)) := by
    have heq : algebraMap ℚ ℝ (2 * r) = 2 * Real.cos (Real.pi * q) := by
      rw [h]
      simp
    rw [heq]
    exact isIntegral_two_mul_cos_pi_mul_rat q
  have hintQ : IsIntegral ℤ (2 * r) := isIntegral_algebraMap_iff.mp hintR
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
  have hk_eq : (k : ℚ) = 2 * r := by simpa using hk
  have hloR : (-1 : ℝ) ≤ (r : ℝ) := h ▸ Real.neg_one_le_cos (Real.pi * q)
  have hhiR : (r : ℝ) ≤ 1 := h ▸ Real.cos_le_one (Real.pi * q)
  have hloQ : (-1 : ℚ) ≤ r := by exact_mod_cast hloR
  have hhiQ : r ≤ (1 : ℚ) := by exact_mod_cast hhiR
  have hk_lo : (-2 : ℤ) ≤ k := by
    have h1 : (-2 : ℚ) ≤ (k : ℚ) := by linarith
    exact_mod_cast h1
  have hk_hi : k ≤ (2 : ℤ) := by
    have h1 : (k : ℚ) ≤ (2 : ℚ) := by linarith
    exact_mod_cast h1
  have hr_eq : r = (k : ℚ) / 2 := by linarith
  have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rw [hr_eq]
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- **Olmsted's theorem for sine.** If `q` and `r` are rational numbers satisfying
`Real.sin (Real.pi * q) = r`, then `r ∈ {-1, -(1 / 2), 0, 1 / 2, 1}`. -/
theorem sin_pi_mul_rat_mem_of_rat {q r : ℚ} (h : Real.sin (Real.pi * q) = r) :
    r ∈ ({-1, -(1 / 2), 0, 1 / 2, 1} : Set ℚ) := by
  have hcos : Real.cos (Real.pi * ((1 / 2 - q : ℚ) : ℝ)) = r := by
    rw [← sin_pi_mul_rat_eq_cos q, h]
  exact cos_pi_mul_rat_mem_of_rat hcos

end RationalIntegrality

section AlgebraicityAndTranscendence

/-- For every rational number `q`, `Real.cos (Real.pi * q)` is algebraic over `ℚ`. -/
theorem isAlgebraic_rat_cos_pi_mul_rat (q : ℚ) : IsAlgebraic ℚ (Real.cos (Real.pi * q)) := by
  have h2 : IsAlgebraic ℚ (2 * Real.cos (Real.pi * q)) :=
    ((isIntegral_two_mul_cos_pi_mul_rat q).tower_top (R := ℤ) (A := ℚ)).isAlgebraic
  have hhalf : IsAlgebraic ℚ ((1 / 2 : ℚ) : ℝ) := isAlgebraic_algebraMap (1 / 2 : ℚ)
  have heq : Real.cos (Real.pi * q) = ((1 / 2 : ℚ) : ℝ) * (2 * Real.cos (Real.pi * q)) := by
    push_cast
    ring
  rw [heq]
  exact hhalf.mul h2

/-- For every rational number `q`, `Real.sin (Real.pi * q)` is algebraic over `ℚ`. -/
theorem isAlgebraic_rat_sin_pi_mul_rat (q : ℚ) : IsAlgebraic ℚ (Real.sin (Real.pi * q)) := by
  rw [sin_pi_mul_rat_eq_cos q]
  exact isAlgebraic_rat_cos_pi_mul_rat (1 / 2 - q)

/-- For every algebraic irrational real number `b`, `Real.cos (Real.pi * b)` is transcendental over
`ℚ`. -/
theorem transcendental_rat_cos_pi_mul_of_isAlgebraic {b : ℝ} (hb : IsAlgebraic ℚ b)
    (hirr : Irrational b) : Transcendental ℚ (Real.cos (Real.pi * b)) := by
  intro hcos
  have hsin_sq : IsAlgebraic ℚ (Real.sin (Real.pi * b) ^ 2) := by
    have hsq : Real.sin (Real.pi * b) ^ 2 = 1 - Real.cos (Real.pi * b) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi * b)]
    rw [hsq]
    exact isAlgebraic_one.sub (hcos.pow 2)
  have hsin : IsAlgebraic ℚ (Real.sin (Real.pi * b)) := IsAlgebraic.of_pow two_pos hsin_sq
  have hexp_eq : Complex.exp ((b : ℂ) * (Complex.I * (Real.pi : ℂ))) =
      (Real.cos (Real.pi * b) : ℂ) + (Real.sin (Real.pi * b) : ℂ) * Complex.I := by
    have harg : (b : ℂ) * (Complex.I * (Real.pi : ℂ)) = ((Real.pi * b : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp_alg : IsAlgebraic ℚ (Complex.exp ((b : ℂ) * (Complex.I * (Real.pi : ℂ)))) := by
    rw [hexp_eq]
    exact (hcos.algebraMap (A := ℂ)).add
      ((hsin.algebraMap (A := ℂ)).mul (Complex.isIntegral_I ℚ).isAlgebraic)
  exact transcendental_rat_exp_I_mul_pi_mul hb hirr hexp_alg

/-- For every algebraic irrational real number `b`, `Real.sin (Real.pi * b)` is transcendental over
`ℚ`. -/
theorem transcendental_rat_sin_pi_mul_of_isAlgebraic {b : ℝ} (hb : IsAlgebraic ℚ b)
    (hirr : Irrational b) : Transcendental ℚ (Real.sin (Real.pi * b)) := by
  intro hsin
  have hcos_sq : IsAlgebraic ℚ (Real.cos (Real.pi * b) ^ 2) := by
    have hsq : Real.cos (Real.pi * b) ^ 2 = 1 - Real.sin (Real.pi * b) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi * b)]
    rw [hsq]
    exact isAlgebraic_one.sub (hsin.pow 2)
  have hcos : IsAlgebraic ℚ (Real.cos (Real.pi * b)) := IsAlgebraic.of_pow two_pos hcos_sq
  exact transcendental_rat_cos_pi_mul_of_isAlgebraic hb hirr hcos

/-- For every rational number `r ∈ [-1, 1]` outside `{-1, -(1 / 2), 0, 1 / 2, 1}`, the rescaled
arcsine `(1 / Real.pi) * Real.arcsin (r : ℝ)` is transcendental over `ℚ`. -/
theorem transcendental_rat_arcsin_div_pi_of_rat {r : ℚ} (hlo : -1 ≤ r) (hhi : r ≤ 1)
    (hr : r ∉ ({-1, -(1 / 2), 0, 1 / 2, 1} : Set ℚ)) :
    Transcendental ℚ ((1 / Real.pi) * Real.arcsin (r : ℝ)) := by
  intro hb
  set b : ℝ := (1 / Real.pi) * Real.arcsin (r : ℝ)
  have hsin_eq : Real.sin (Real.pi * b) = (r : ℝ) := by
    have harg : Real.pi * b = Real.arcsin (r : ℝ) := by
      dsimp only [b]
      field_simp [Real.pi_ne_zero]
    rw [harg]
    exact Real.sin_arcsin (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  by_cases hirr : Irrational b
  · have htrans := transcendental_rat_sin_pi_mul_of_isAlgebraic hb hirr
    rw [hsin_eq] at htrans
    exact htrans (isAlgebraic_algebraMap r)
  · rw [Irrational, Set.not_notMem] at hirr
    obtain ⟨q, hq⟩ := hirr
    have hsin_q : Real.sin (Real.pi * (q : ℝ)) = (r : ℝ) := by
      rw [hq, hsin_eq]
    exact hr (sin_pi_mul_rat_mem_of_rat hsin_q)

end AlgebraicityAndTranscendence

section Witnesses

/-- Concrete transcendence witness: `Real.sin (Real.pi * Real.sqrt 2)` is transcendental over `ℚ`.
-/
theorem transcendental_rat_sin_pi_mul_sqrt_two :
    Transcendental ℚ (Real.sin (Real.pi * Real.sqrt 2)) := by
  have hsq : IsAlgebraic ℚ (Real.sqrt 2 ^ 2) := by
    rw [Real.sq_sqrt (by norm_num)]
    exact isAlgebraic_algebraMap (2 : ℚ)
  exact transcendental_rat_sin_pi_mul_of_isAlgebraic
    (IsAlgebraic.of_pow two_pos hsq) irrational_sqrt_two

/-- Concrete transcendence witness: `(1 / Real.pi) * Real.arcsin (1 / 3)` is transcendental over
`ℚ`. -/
theorem transcendental_rat_arcsin_one_third_div_pi :
    Transcendental ℚ ((1 / Real.pi) * Real.arcsin (1 / 3)) := by
  have hcast : ((1 / 3 : ℚ) : ℝ) = (1 / 3 : ℝ) := by push_cast; rfl
  rw [← hcast]
  refine transcendental_rat_arcsin_div_pi_of_rat (r := 1 / 3) (by norm_num) (by norm_num) ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  norm_num

/-- Sharpness boundary witness: at the rational multiple `q = 1 / 6`, `Real.sin (Real.pi * q)`
takes the Olmsted value `1 / 2`. -/
theorem sin_pi_mul_one_sixth : Real.sin (Real.pi * (1 / 6 : ℚ)) = (1 / 2 : ℚ) := by
  push_cast
  rw [mul_one_div, Real.sin_pi_div_six]

/-- Sharpness boundary witness: at the Olmsted value `r = 1 / 2`,
`(1 / Real.pi) * Real.arcsin (1 / 2)` equals `1 / 6` and is algebraic over `ℚ`. -/
theorem isAlgebraic_rat_arcsin_half_div_pi :
    IsAlgebraic ℚ ((1 / Real.pi) * Real.arcsin (1 / 2)) := by
  have harcsin : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have heq : (1 / Real.pi) * Real.arcsin (1 / 2) = ((1 / 6 : ℚ) : ℝ) := by
    rw [harcsin]
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [heq]
  exact isAlgebraic_algebraMap (1 / 6 : ℚ)

end Witnesses

end Real
