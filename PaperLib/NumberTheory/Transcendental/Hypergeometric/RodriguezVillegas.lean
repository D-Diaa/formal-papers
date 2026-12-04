/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Basic
public import PaperLib.NumberTheory.Transcendental.Hypergeometric.FactorialRatio

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Polynomial
import PaperLib.NumberTheory.Transcendental.Hypergeometric.HypergeometricAlgebraic
import PaperLib.RingTheory.PowerSeries.DFinite
import PaperLib.RingTheory.PowerSeries.Eisenstein
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Rodriguez-Villegas's Algebraicity Theorem and Necessity Criteria for Factorial Ratios

This module develops the algebraicity theory of factorial ratio generating series
$$
  F_{\mathbf{c}, \mathbf{d}}(X)
  := \sum_{n = 0}^\infty \frac{\prod_{i = 1}^\ell (c_i n)!}{\prod_{j = 1}^\kappa (d_j n)!} X^n
  \in \mathbb{Q}\llbracket X \rrbracket
$$
and their Golyshev exponential companions $G_{\mathbf{c}, \mathbf{d}}(X)$, proving all results
unconditionally under standard Lean axioms:

1. **Necessity of balance and integrality**: if $F_{\mathbf{c}, \mathbf{d}}(X)$ is algebraic over
   $\mathbb{Q}[X]$, then $(\mathbf{c}, \mathbf{d})$ is balanced ($\sum_i c_i = \sum_j d_j$) and
   integral ($\prod_j (d_j n)! \mid \prod_i (c_i n)!$ for all $n \in \mathbb{N}$), proved via
   Eisenstein's theorem, multinomial factorial bounds, and Euclid's prime approximation of the
   Landau step function.
2. **Landau step characterization and zero-excess degeneracy**: for balanced
   $(\mathbf{c}, \mathbf{d})$, integrality is equivalent to $u_{\mathbf{c}, \mathbf{d}}(x) \ge 0$
   for all $x \in \mathbb{R}$, which forces $\#\{i \mid c_i > 0\} \le \#\{j \mid d_j > 0\}$; in
   the equality case $\#\{j \mid d_j > 0\} = \#\{i \mid c_i > 0\}$, every ratio satisfies
   $a_n(\mathbf{c}, \mathbf{d}) = 1$ and $F_{\mathbf{c}, \mathbf{d}}(X) = (1 - X)^{-1}$ is
   algebraic over $\mathbb{Q}[X]$.
3. **Explicit base case and hypothesis-sharpness witnesses**:
   - $(1 - 4 X) \bigl(\sum_{n \ge 0} \binom{2 n}{n} X^n\bigr)^2 = 1$ in
     $\mathbb{Q}\llbracket X \rrbracket$, establishing algebraicity of `series ![2] ![1, 1]`;
   - transcendence of $\sum_{n \ge 0} n! X^n$ and $\sum_{n \ge 0} ((3 n)! / (n!)^2) X^n$
     (balance cannot be dropped);
   - transcendence of $\sum_{n \ge 0} \binom{2 n}{n}^{-1} X^n$ and
     $\sum_{n \ge 0} ((3 n)!^2 / ((4 n)! (n!)^2)) X^n$ (integrality cannot be dropped);
   - transcendence of $\sum_{n \ge 0} \binom{2 n}{n}^2 X^n$ and its Golyshev companion for
     $\mathbf{c} = (2, 2, 0)$, $\mathbf{d} = (1, 1, 1, 1)$ via the logarithmic singularity at
     $X = 1 / 16$ (strict positivity / the zero-count condition
     $\#\{j \mid d_j > 0\} \le \#\{i \mid c_i > 0\} + 1$ cannot be dropped).
4. **Rodriguez-Villegas–Beukers–Heckman algebraicity theorem** and consequences: proved
   unconditionally via the interlacing reduction (`Interlacing`), the Beukers–Heckman finite
   monodromy criterion (`BeukersHeckman`), analytic continuation and Frobenius monodromy
   (`StarLinearODE`, `FrobeniusOperator`, `FrobeniusSolutions`, `FrobeniusAtOne`,
   `HypergeometricMonodromy`), and removable singularities / Liouville's theorem /
   $\mathbb{Q}$-descent (`HypergeometricAlgebraic`). This yields the full two-way characterization
   when $\#\{j \mid d_j > 0\} \le \#\{i \mid c_i > 0\} + 1$, plus algebraicity of all binomial
   families $\binom{a n}{b n}$ ($b \le a$) and the sporadic Bober–Rodriguez-Villegas families
   $(6, 1)/(3, 2, 2)$, $(10, 1)/(5, 4, 2)$, and $(30, 1)/(15, 10, 6)$.

## Main results

* `PaperLib.FactorialRatio.isBalanced_of_isAlgebraic_series`,
  `PaperLib.FactorialRatio.isIntegral_of_isAlgebraic_series`: necessity of balance and
  integrality for algebraic factorial ratio series.
* `PaperLib.FactorialRatio.landauStep_nonneg_of_isBalanced_of_isIntegral`,
  `PaperLib.FactorialRatio.isIntegral_iff_landauStep_nonneg`,
  `PaperLib.FactorialRatio.card_pos_le_card_pos_of_isBalanced_of_isIntegral`,
  `PaperLib.FactorialRatio.term_eq_one_of_card_pos_le`,
  `PaperLib.FactorialRatio.series_eq_inv_one_sub_X_of_card_pos_le`,
  `PaperLib.FactorialRatio.isAlgebraic_series_of_card_pos_le_card_pos`: Landau step nonnegativity
  and equality-case reduction to $(1 - X)^{-1}$.
* `PaperLib.FactorialRatio.one_sub_four_X_mul_series_centralBinom_sq`,
  `PaperLib.FactorialRatio.isAlgebraic_series_centralBinom`: explicit quadratic identity for
  $\sum \binom{2 n}{n} X^n$.
* `PaperLib.FactorialRatio.not_isAlgebraic_series_factorial`,
  `PaperLib.FactorialRatio.not_isAlgebraic_series_inv_centralBinom`,
  `PaperLib.FactorialRatio.isBalanced_centralBinomSq`,
  `PaperLib.FactorialRatio.isIntegral_centralBinomSq`,
  `PaperLib.FactorialRatio.term_centralBinomSq`,
  `PaperLib.FactorialRatio.not_isAlgebraic_series_centralBinomSq`,
  `PaperLib.FactorialRatio.not_isAlgebraic_golyshevCompanion_centralBinomSq`:
  hypothesis-sharpness transcendence witnesses.
* `PaperLib.FactorialRatio.isAlgebraic_series_of_pos_of_isBalanced_of_isIntegral`:
  Rodriguez-Villegas–Beukers–Heckman algebraicity theorem.
* `PaperLib.FactorialRatio.isAlgebraic_series_of_card_pos_le`,
  `PaperLib.FactorialRatio.isAlgebraic_series_iff_of_card_pos_le`,
  `PaperLib.FactorialRatio.isAlgebraic_series_of_pos_left`,
  `PaperLib.FactorialRatio.isAlgebraic_series_binomial`,
  `PaperLib.FactorialRatio.isAlgebraic_series_brv_six`,
  `PaperLib.FactorialRatio.isAlgebraic_series_brv_ten`,
  `PaperLib.FactorialRatio.isAlgebraic_series_brv_thirty`: two-way characterization and concrete
  algebraic families.

## References

* F. Beukers and G. Heckman, *Monodromy for the hypergeometric function ${}_n F_{n-1}$*,
  Invent. Math. 95 (1989), no. 2, 325–354, Theorem 4.8. DOI: 10.1007/BF01393900.
* J. W. Bober, *Factorial ratios, hypergeometric series, and a family of step functions*,
  J. Lond. Math. Soc. (2) 79 (2009), no. 2, 422–444, Theorem 1.1. DOI: 10.1112/jlms/jdn078.
* F. Rodriguez-Villegas, *Integral ratios of factorials and algebraic hypergeometric functions*,
  Oberwolfach Reports 2 (2005), 1814–1816; arXiv:math/0701362, Theorem 1.
* F. Beukers, *A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*,
  Bull. Lond. Math. Soc. 11 (1979), no. 3, 268–272. DOI: 10.1112/blms/11.3.268.
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*,
  Cambridge University Press, 1999. DOI: 10.1017/CBO9781107325937.
* Y. André, *G-Functions and Geometry*,
  Friedr. Vieweg & Sohn, Braunschweig, 1989. DOI: 10.1007/978-3-663-14108-2.

## Tags

factorial ratio, hypergeometric series, algebraic power series, Landau step function,
Rodriguez-Villegas, Beukers-Heckman
-/

public section

open Finset
open scoped Nat Polynomial PowerSeries

namespace PaperLib.FactorialRatio

private theorem algebraMap_poly_rat (p : ℚ[X]) :
    algebraMap ℚ[X] ℚ⟦X⟧ p = (p : ℚ⟦X⟧) := by
  rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]; rfl

/-! ### 1. necessity of balance and integrality (under standard Lean axioms)-/

section Necessity

private theorem exists_mul_pow_lt_factorial (A K : ℕ) : ∃ n : ℕ, A * K ^ n < n ! := by
  let M : ℕ := max A (max K 1)
  have hM1 : 1 ≤ M := le_trans (le_max_right K 1) (le_max_right A _)
  have hAM : A ≤ M := le_max_left _ _
  have hKM : K ≤ M := le_trans (le_max_left K 1) (le_max_right A _)
  have hstep : ∀ s : ℕ, (2 * M) ^ s ≤ (2 * M + s)! := by
    intro s
    induction s with
    | zero => simpa using Nat.succ_le_of_lt (Nat.factorial_pos (2 * M))
    | succ s ih =>
      rw [pow_succ', show 2 * M + (s + 1) = (2 * M + s) + 1 by omega, Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  let s : ℕ := M ^ (2 * M + 1)
  have hs : M ^ (2 * M + 1) < 2 ^ s := Nat.lt_two_pow_self
  refine ⟨2 * M + s, ?_⟩
  calc
    A * K ^ (2 * M + s) ≤ M * M ^ (2 * M + s) :=
      Nat.mul_le_mul hAM (Nat.pow_le_pow_left hKM _)
    _ = M ^ (2 * M + 1) * M ^ s := by
      rw [← pow_succ', ← pow_add, show 2 * M + 1 + s = 2 * M + s + 1 by omega]
    _ < 2 ^ s * M ^ s := Nat.mul_lt_mul_of_pos_right hs (pow_pos (by omega) s)
    _ = (2 * M) ^ s := (mul_pow 2 M s).symm
    _ ≤ (2 * M + s)! := hstep s

/-- Necessity of balance (under standard Lean axioms): if the factorial ratio generating series
`series c d` is algebraic over `ℚ[X]`, then `(c, d)` is balanced (`∑ i, c i = ∑ j, d j`). -/
theorem isBalanced_of_isAlgebraic_series {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (halg : IsAlgebraic ℚ[X] (series c d)) : IsBalanced c d := by
  rw [isBalanced_iff]
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨C, hC1, hCint⟩ :=
      PowerSeries.exists_pos_pow_mul_coeff_eq_intCast_of_constantCoeff halg ⟨1, by simp⟩
    let C₀ : ℕ := max 1 (∏ i : Fin ℓ, c i ^ c i)
    obtain ⟨n, hn⟩ := exists_mul_pow_lt_factorial 1 (C * C₀)
    obtain ⟨z, hz⟩ := hCint n
    rw [coeff_series] at hz
    have hpos : (0 : ℚ) < (z : ℚ) :=
      hz ▸ mul_pos (pow_pos (Nat.cast_pos.mpr (by omega)) n) (term_pos c d n)
    have hz1 : (1 : ℚ) ≤ (z : ℚ) := by
      have hzp : (0 : ℤ) < z := by exact_mod_cast hpos
      exact_mod_cast (by omega : (1 : ℤ) ≤ z)
    have hpow_ge : (n ! : ℚ) ≤ (n ! : ℚ) ^ (∑ j : Fin κ, d j - ∑ i : Fin ℓ, c i) := by
      have hfac1 : (1 : ℚ) ≤ (n ! : ℚ) := by exact_mod_cast Nat.factorial_pos n
      simpa only [pow_one] using pow_le_pow_right₀ hfac1 (by omega : 1 ≤ ∑ j, d j - ∑ i, c i)
    have hC₀_ge : (∏ i : Fin ℓ, (c i : ℚ) ^ c i) ≤ (C₀ : ℚ) := by
      exact_mod_cast (le_max_right 1 (∏ i : Fin ℓ, c i ^ c i) : _ ≤ C₀)
    have hbound : (n ! : ℚ) ≤ ((C * C₀ : ℕ) : ℚ) ^ n := by
      calc
        (n ! : ℚ) = 1 * (n ! : ℚ) := (one_mul _).symm
        _ ≤ (z : ℚ) * (n ! : ℚ) := mul_le_mul_of_nonneg_right hz1 (by positivity)
        _ = (C : ℚ) ^ n * (term c d n * (n ! : ℚ)) := by rw [← hz]; ring
        _ ≤ (C : ℚ) ^ n * (term c d n * (n ! : ℚ) ^ (∑ j : Fin κ, d j - ∑ i : Fin ℓ, c i)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow_ge (term_pos c d n).le) (by positivity)
        _ ≤ (C : ℚ) ^ n * (∏ i : Fin ℓ, (c i : ℚ) ^ c i) ^ n :=
          mul_le_mul_of_nonneg_left (term_mul_factorial_pow_le c d hlt.le n) (by positivity)
        _ ≤ (C : ℚ) ^ n * (C₀ : ℚ) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hC₀_ge n) (by positivity)
        _ = ((C * C₀ : ℕ) : ℚ) ^ n := by rw [← mul_pow, Nat.cast_mul]
    have hnat_bound : n ! ≤ (C * C₀) ^ n := by exact_mod_cast hbound
    rw [one_mul] at hn; omega
  · obtain ⟨A, B, _, _, hAB⟩ := PowerSeries.exists_abs_coeff_le_mul_pow_of_isAlgebraic halg
    let D₀ : ℕ := max 1 (∏ j : Fin κ, d j ^ d j)
    obtain ⟨n, hn⟩ := exists_mul_pow_lt_factorial A (B * D₀)
    have hpow_ge : (n ! : ℚ) ≤ (n ! : ℚ) ^ (∑ i : Fin ℓ, c i - ∑ j : Fin κ, d j) := by
      have hfac1 : (1 : ℚ) ≤ (n ! : ℚ) := by exact_mod_cast Nat.factorial_pos n
      simpa only [pow_one] using pow_le_pow_right₀ hfac1 (by omega : 1 ≤ ∑ i, c i - ∑ j, d j)
    have hterm_le : term c d n ≤ (A : ℚ) * (B : ℚ) ^ n := by
      simpa [coeff_series, abs_of_pos (term_pos c d n)] using hAB n
    have hD₀_ge : (∏ j : Fin κ, (d j : ℚ) ^ d j) ≤ (D₀ : ℚ) := by
      exact_mod_cast (le_max_right 1 (∏ j : Fin κ, d j ^ d j) : _ ≤ D₀)
    have hbound : (n ! : ℚ) ≤ (A : ℚ) * ((B * D₀ : ℕ) : ℚ) ^ n := by
      calc
        (n ! : ℚ) ≤ (n ! : ℚ) ^ (∑ i : Fin ℓ, c i - ∑ j : Fin κ, d j) := hpow_ge
        _ ≤ term c d n * (∏ j : Fin κ, (d j : ℚ) ^ d j) ^ n :=
          factorial_pow_le_term_mul c d hgt.le n
        _ ≤ ((A : ℚ) * (B : ℚ) ^ n) * (D₀ : ℚ) ^ n :=
          mul_le_mul hterm_le (pow_le_pow_left₀ (by positivity) hD₀_ge n)
            (by positivity) (by positivity)
        _ = (A : ℚ) * ((B * D₀ : ℕ) : ℚ) ^ n := by rw [Nat.cast_mul, mul_pow, mul_assoc]
    have hnat_bound : n ! ≤ A * (B * D₀) ^ n := by exact_mod_cast hbound
    omega

private lemma landauStep_right_constant {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) (x : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, x ≤ y → y < x + δ → landauStep c d y = landauStep c d x := by
  let M : ℕ := 1 + Finset.univ.sup c + Finset.univ.sup d
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let S : Finset ℕ := (Finset.univ.image c) ∪ (Finset.univ.image d) ∪ {0}
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_union_right _ (Finset.mem_singleton_self 0)⟩
  let g : ℕ → ℝ := fun r ↦ (((⌊(r : ℝ) * x⌋ + 1 : ℤ) : ℝ) - (r : ℝ) * x) / (M : ℝ)
  let δ : ℝ := S.inf' hS_ne g
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    exact fun r _ ↦ div_pos (by have hlt := Int.lt_floor_add_one ((r : ℝ) * x); push_cast; linarith)
      hM_pos
  have hfloor_eq : ∀ r ∈ S, r ≤ M → ∀ y : ℝ, x ≤ y → y < x + δ →
      ⌊(r : ℝ) * y⌋ = ⌊(r : ℝ) * x⌋ := fun r hrS hrM y hxy hyδ ↦ by
    rw [Int.floor_eq_iff]
    refine ⟨(Int.floor_le _).trans (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg r)), ?_⟩
    have hsub : (r : ℝ) * (y - x) < ((⌊(r : ℝ) * x⌋ + 1 : ℤ) : ℝ) - (r : ℝ) * x :=
      calc
        (r : ℝ) * (y - x) ≤ (M : ℝ) * (y - x) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hrM) (by linarith)
        _ < (M : ℝ) * δ := mul_lt_mul_of_pos_left (by linarith) hM_pos
        _ ≤ (M : ℝ) * g r := mul_le_mul_of_nonneg_left (Finset.inf'_le g hrS) hM_pos.le
        _ = ((⌊(r : ℝ) * x⌋ + 1 : ℤ) : ℝ) - (r : ℝ) * x := mul_div_cancel₀ _ hM_pos.ne'
    push_cast at hsub; linarith
  refine ⟨δ, hδ_pos, fun y hxy hyδ ↦ ?_⟩
  rw [landauStep_def, landauStep_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ hfloor_eq (c i)
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem c (mem_univ i))))
      (by have := Finset.le_sup (f := c) (mem_univ i); omega) y hxy hyδ
  · refine Finset.sum_congr rfl fun j _ ↦ hfloor_eq (d j)
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem d (mem_univ j))))
      (by have := Finset.le_sup (f := d) (mem_univ j); omega) y hxy hyδ

private lemma exists_prime_multiplicity_lt_of_landauStep_neg {ℓ κ : ℕ}
    {c : Fin ℓ → ℕ} {d : Fin κ → ℕ} (hb : IsBalanced c d) {x₀ : ℝ}
    (hx₀ : landauStep c d x₀ < 0) (C : ℕ) :
    ∃ p : ℕ, p.Prime ∧ C < p ∧ ∃ N : ℕ,
      ∑ i : Fin ℓ, multiplicity p (c i * N)! < ∑ j : Fin κ, multiplicity p (d j * N)! := by
  let x : ℝ := Int.fract x₀
  have hux : landauStep c d x < 0 := by rwa [← hb.landauStep_eq_fract x₀]
  obtain ⟨δ, hδ_pos, hconst⟩ := landauStep_right_constant c d x
  let M : ℕ := 1 + Finset.univ.sup c + Finset.univ.sup d
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (1 / δ)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (1 / (1 - x))
  let B : ℕ := max (C + 1) (max (M + 1) (max K₁ K₂))
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes B
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hC_lt_p : C < p := by have : C + 1 ≤ B := le_max_left _ _; omega
  have hM_lt_p : M < p := by
    have : M + 1 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hinv_lt_δ : (1 : ℝ) / (p : ℝ) < δ := by
    have hK₁p : (K₁ : ℝ) ≤ (p : ℝ) := by
      have : K₁ ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact_mod_cast le_trans this hp_ge
    rw [div_lt_iff₀ hp_real_pos, mul_comm]
    have h1 := hK₁.trans_le hK₁p
    rwa [div_lt_iff₀ hδ_pos] at h1
  have hinv_lt_one_sub : (1 : ℝ) / (p : ℝ) < 1 - x := by
    have hK₂p : (K₂ : ℝ) ≤ (p : ℝ) := by
      have : K₂ ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact_mod_cast le_trans this hp_ge
    have h1x : 0 < 1 - x := sub_pos.mpr (Int.fract_lt_one x₀)
    rw [div_lt_iff₀ hp_real_pos, mul_comm]
    have h2 := hK₂.trans_le hK₂p
    rwa [div_lt_iff₀ h1x] at h2
  let N : ℕ := ⌈(p : ℝ) * x⌉₊
  have hN_lt_add : (N : ℝ) < (p : ℝ) * x + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hp_real_pos.le (Int.fract_nonneg x₀))
  have hx_le_div : x ≤ (N : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hp_real_pos, mul_comm]; exact Nat.le_ceil ((p : ℝ) * x)
  have hdiv_lt_add : (N : ℝ) / (p : ℝ) < x + 1 / (p : ℝ) := by
    rw [div_lt_iff₀ hp_real_pos]
    have heq : (x + 1 / (p : ℝ)) * (p : ℝ) = (p : ℝ) * x + 1 := by
      field_simp [hp_real_pos.ne']
    rwa [heq]
  have hN_lt_p : N < p := by
    have hreal : (N : ℝ) < (p : ℝ) := (div_lt_one hp_real_pos).mp (by linarith)
    exact_mod_cast hreal
  have hval := sum_multiplicity_factorial_sub_eq_landauStep_div c d hp_prime N
    (fun i ↦ by
      have hi : c i < p := by have := Finset.le_sup (f := c) (mem_univ i); omega
      rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt hi hN_lt_p)
    (fun j ↦ by
      have hj : d j < p := by have := Finset.le_sup (f := d) (mem_univ j); omega
      rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt hj hN_lt_p)
  rw [hconst ((N : ℝ) / (p : ℝ)) hx_le_div (by linarith)] at hval
  refine ⟨p, hp_prime, hC_lt_p, N, ?_⟩
  have hlt_int : (∑ i : Fin ℓ, (multiplicity p (c i * N)! : ℤ)) <
      ∑ j : Fin κ, (multiplicity p (d j * N)! : ℤ) := sub_neg.mp (hval.symm ▸ hux)
  exact_mod_cast hlt_int

/-- Necessity of integrality (under standard Lean axioms): if the factorial ratio generating series
`series c d` is algebraic over `ℚ[X]`, then `(c, d)` is integral
(`∀ n, prodFactorial d n ∣ prodFactorial c n`). -/
theorem isIntegral_of_isAlgebraic_series {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (halg : IsAlgebraic ℚ[X] (series c d)) : IsIntegral c d := by
  have hb : IsBalanced c d := isBalanced_of_isAlgebraic_series halg
  obtain ⟨C, hC1, hCint⟩ :=
    PowerSeries.exists_pos_pow_mul_coeff_eq_intCast_of_constantCoeff halg ⟨1, by simp⟩
  by_contra hni
  rw [isIntegral_iff_forall_prime_multiplicity_le] at hni
  push Not at hni
  obtain ⟨q, hq_prime, n₀, hq_lt⟩ := hni
  have hneg_tsum : ∑' k : ℕ, landauStep c d ((n₀ : ℝ) / (q : ℝ) ^ (k + 1)) < 0 := by
    rw [← sum_multiplicity_factorial_sub_eq_tsum_landauStep c d hq_prime n₀, sub_neg]
    exact_mod_cast hq_lt
  have hex_neg : ∃ k : ℕ, landauStep c d ((n₀ : ℝ) / (q : ℝ) ^ (k + 1)) < 0 := by
    by_contra! hnn
    have htsum_nn : 0 ≤ ∑' k : ℕ, landauStep c d ((n₀ : ℝ) / (q : ℝ) ^ (k + 1)) := tsum_nonneg hnn
    omega
  obtain ⟨k₀, hk₀⟩ := hex_neg
  obtain ⟨p, hp_prime, hC_lt_p, N, hp_lt⟩ :=
    exists_prime_multiplicity_lt_of_landauStep_neg hb hk₀ C
  obtain ⟨z, hz⟩ := hCint N
  rw [coeff_series, term_def] at hz
  have hden_ne : (prodFactorial d N : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (prodFactorial_ne_zero d N)
  have hz_pos : (0 : ℚ) < (z : ℚ) :=
    hz ▸ mul_pos (pow_pos (Nat.cast_pos.mpr (by omega)) N)
      (div_pos (Nat.cast_pos.mpr (prodFactorial_pos c N))
        (Nat.cast_pos.mpr (prodFactorial_pos d N)))
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = (m : ℤ) :=
    ⟨z.toNat, (Int.toNat_of_nonneg (by exact_mod_cast hz_pos.le)).symm⟩
  have hmul_q : ((C ^ N * prodFactorial c N : ℕ) : ℚ) = ((m * prodFactorial d N : ℕ) : ℚ) := by
    push_cast
    have hmul := congrArg (· * (prodFactorial d N : ℚ)) hz
    rw [mul_assoc, div_mul_cancel₀ _ hden_ne] at hmul
    exact hmul
  have hmul_nat : C ^ N * prodFactorial c N = m * prodFactorial d N := by exact_mod_cast hmul_q
  have hdvd : prodFactorial d N ∣ C ^ N * prodFactorial c N := ⟨m, by rw [hmul_nat, mul_comm]⟩
  have hnot_dvd : ¬ p ∣ C ^ N := fun h ↦
    Nat.not_dvd_of_pos_of_lt (by omega) hC_lt_p (hp_prime.dvd_of_dvd_pow h)
  have hfact_le := (Nat.factorization_le_iff_dvd (prodFactorial_ne_zero d N)
    (mul_ne_zero (pow_ne_zero N (by omega)) (prodFactorial_ne_zero c N))).mpr hdvd p
  rw [Nat.factorization_mul (pow_ne_zero N (by omega)) (prodFactorial_ne_zero c N),
    Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot_dvd, zero_add,
    prodFactorial_def, prodFactorial_def,
    Nat.factorization_prod_apply fun j _ ↦ Nat.factorial_ne_zero _,
    Nat.factorization_prod_apply fun i _ ↦ Nat.factorial_ne_zero _] at hfact_le
  simp only [← Nat.multiplicity_eq_factorization hp_prime] at hfact_le
  omega

/-- Landau step nonnegativity (under standard Lean axioms): if `(c, d)` is balanced and integral,
then `0 ≤ landauStep c d x` for every real number `x : ℝ`. -/
theorem landauStep_nonneg_of_isBalanced_of_isIntegral {ℓ κ : ℕ}
    {c : Fin ℓ → ℕ} {d : Fin κ → ℕ} (hb : IsBalanced c d) (hi : IsIntegral c d) (x : ℝ) :
    0 ≤ landauStep c d x := by
  by_contra hneg
  push Not at hneg
  obtain ⟨p, hp_prime, _, N, hp_lt⟩ :=
    exists_prime_multiplicity_lt_of_landauStep_neg hb hneg 0
  have hle := (isIntegral_iff_forall_prime_multiplicity_le c d).mp hi p hp_prime N
  omega

/-- Landau equivalence for balanced factorial ratios (under standard Lean axioms): when `(c, d)` is
balanced, `(c, d)` is integral if and only if `0 ≤ landauStep c d x` for all `x : ℝ`. -/
theorem isIntegral_iff_landauStep_nonneg {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hb : IsBalanced c d) :
    IsIntegral c d ↔ ∀ x : ℝ, 0 ≤ landauStep c d x :=
  ⟨landauStep_nonneg_of_isBalanced_of_isIntegral hb,
    fun h ↦ isIntegral_of_landauStep_nonneg fun x _ ↦ h x⟩

private lemma floor_add_floor_neg_of_not_int {r : ℝ} (hr : ∀ z : ℤ, (z : ℝ) ≠ r) :
    ⌊r⌋ + ⌊-r⌋ = -1 := by
  have hgt : (⌊r⌋ : ℝ) < r := lt_of_le_of_ne (Int.floor_le r) (hr ⌊r⌋)
  have hlt : r < (⌊r⌋ : ℝ) + 1 := Int.lt_floor_add_one r
  have hneg : ⌊-r⌋ = -⌊r⌋ - 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  omega

private lemma sum_floor_add_floor_neg {m : ℕ} (a : Fin m → ℕ) {y : ℝ}
    (ha : ∀ i : Fin m, 0 < a i → ∀ z : ℤ, (z : ℝ) ≠ (a i : ℝ) * y) :
    (∑ i : Fin m, (⌊(a i : ℝ) * y⌋ + ⌊(a i : ℝ) * (-y)⌋)) =
      -((Finset.univ.filter fun i : Fin m ↦ 0 < a i).card : ℤ) := by
  have hsplit : ∀ i : Fin m,
      ⌊(a i : ℝ) * y⌋ + ⌊(a i : ℝ) * (-y)⌋ = if 0 < a i then -1 else 0 := fun i ↦ by
    by_cases hi : 0 < a i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, mul_neg]
      exact floor_add_floor_neg_of_not_int (ha i hi)
    · have hai0 : a i = 0 := by omega
      simp [hai0]
  rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  ring

private lemma landauStep_add_neg_of_not_int {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ)
    {y : ℝ}
    (hc : ∀ i : Fin ℓ, 0 < c i → ∀ z : ℤ, (z : ℝ) ≠ (c i : ℝ) * y)
    (hd : ∀ j : Fin κ, 0 < d j → ∀ z : ℤ, (z : ℝ) ≠ (d j : ℝ) * y) :
    landauStep c d y + landauStep c d (-y) =
      ((Finset.univ.filter fun j : Fin κ ↦ 0 < d j).card : ℤ) -
        ((Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card : ℤ) := by
  rw [landauStep_def, landauStep_def]
  have hrearr :
      ((∑ i : Fin ℓ, ⌊(c i : ℝ) * y⌋) - ∑ j : Fin κ, ⌊(d j : ℝ) * y⌋) +
        ((∑ i : Fin ℓ, ⌊(c i : ℝ) * (-y)⌋) - ∑ j : Fin κ, ⌊(d j : ℝ) * (-y)⌋) =
      (∑ i : Fin ℓ, (⌊(c i : ℝ) * y⌋ + ⌊(c i : ℝ) * (-y)⌋)) -
        ∑ j : Fin κ, (⌊(d j : ℝ) * y⌋ + ⌊(d j : ℝ) * (-y)⌋) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  rw [hrearr, sum_floor_add_floor_neg c hc, sum_floor_add_floor_neg d hd]
  ring

/-- For any balanced integral factorial ratio `(c, d)`, the number of positive numerator entries
never exceeds the number of positive denominator entries:
`#{i | c i > 0} ≤ #{j | d j > 0}`. -/
theorem card_pos_le_card_pos_of_isBalanced_of_isIntegral {ℓ κ : ℕ}
    {c : Fin ℓ → ℕ} {d : Fin κ → ℕ} (hb : IsBalanced c d) (hi : IsIntegral c d) :
    (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card ≤
      (Finset.univ.filter fun j : Fin κ ↦ 0 < d j).card := by
  let M : ℕ := 1 + Finset.univ.sup c + Finset.univ.sup d
  obtain ⟨P, hP_ge, hP_prime⟩ := Nat.exists_infinite_primes (M + 1)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_prime.pos
  have hnot_int : ∀ r : ℕ, 0 < r → r < P → ∀ z : ℤ, (z : ℝ) ≠ (r : ℝ) * (1 / (P : ℝ)) := by
    intro r hr_pos hr_lt z hz
    have h0 : (0 : ℝ) < (r : ℝ) * (1 / (P : ℝ)) := mul_pos (Nat.cast_pos.mpr hr_pos) (by positivity)
    have h1 : (r : ℝ) * (1 / (P : ℝ)) < 1 := by
      rw [mul_one_div, div_lt_one hP_pos]; exact_mod_cast hr_lt
    have hz0 : (0 : ℤ) < z := by exact_mod_cast (hz.symm ▸ h0)
    have hz1 : z < 1 := by exact_mod_cast (hz.symm ▸ h1)
    omega
  have hsum := landauStep_add_neg_of_not_int c d
    (fun i hi ↦ hnot_int (c i) hi (by have := Finset.le_sup (f := c) (mem_univ i); omega))
    (fun j hj ↦ hnot_int (d j) hj (by have := Finset.le_sup (f := d) (mem_univ j); omega))
  have h1 := landauStep_nonneg_of_isBalanced_of_isIntegral hb hi (1 / (P : ℝ))
  have h2 := landauStep_nonneg_of_isBalanced_of_isIntegral hb hi (-(1 / (P : ℝ)))
  omega

/-- Standard Lean axioms equality-case degeneracy: if `(c, d)` is balanced and integral and
`#{j | d j > 0} ≤ #{i | c i > 0}`, then every factorial ratio equals `1`. -/
theorem term_eq_one_of_card_pos_le {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hb : IsBalanced c d) (hi : IsIntegral c d)
    (hcard : (Finset.univ.filter fun j : Fin κ ↦ 0 < d j).card ≤
      (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card) (n : ℕ) :
    term c d n = 1 := by
  have hcard_eq : (Finset.univ.filter fun j : Fin κ ↦ 0 < d j).card =
      (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card :=
    le_antisymm hcard (card_pos_le_card_pos_of_isBalanced_of_isIntegral hb hi)
  have hlandau_rat : ∀ a b : ℕ, 0 < b → landauStep c d ((a : ℝ) / (b : ℝ)) = 0 := by
    intro a b hb_pos
    let x : ℝ := (a : ℝ) / (b : ℝ)
    obtain ⟨δ, hδ_pos, hconst⟩ := landauStep_right_constant c d x
    let M : ℕ := 1 + Finset.univ.sup c + Finset.univ.sup d
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (b * δ))
    obtain ⟨P, hP_ge, hP_prime⟩ := Nat.exists_infinite_primes (max (M + 1) (K + 1))
    have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_prime.pos
    have hb_real_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
    have hM_lt_P : M < P := by have : M + 1 ≤ max (M + 1) (K + 1) := le_max_left _ _; omega
    have hK_lt_P : (K : ℝ) < (P : ℝ) := by
      have : K + 1 ≤ max (M + 1) (K + 1) := le_max_right _ _
      exact_mod_cast (by omega : K < P)
    let y : ℝ := x + 1 / ((b : ℝ) * (P : ℝ))
    have hy_ge : x ≤ y := by
      dsimp only [y]; linarith [show (0 : ℝ) < 1 / ((b : ℝ) * (P : ℝ)) by positivity]
    have hy_lt : y < x + δ := by
      dsimp only [y]
      have h1 : 1 / ((b : ℝ) * (P : ℝ)) < δ := by
        rw [div_lt_iff₀ (mul_pos hb_real_pos hP_pos)]
        have h2 : 1 / ((b : ℝ) * δ) < (P : ℝ) := hK.trans hK_lt_P
        rw [div_lt_iff₀ (mul_pos hb_real_pos hδ_pos)] at h2
        linarith
      linarith
    have hnot_int : ∀ r : ℕ, 0 < r → r < P → ∀ z : ℤ, (z : ℝ) ≠ (r : ℝ) * y := by
      intro r hr_pos hr_lt z hz
      have hy_def : (r : ℝ) * y = ((r * a * P + r : ℕ) : ℝ) / ((b : ℝ) * (P : ℝ)) := by
        dsimp only [y, x]; push_cast; field_simp [hb_real_pos.ne', hP_pos.ne']
      have hmul_eq : (z : ℝ) * ((b : ℝ) * (P : ℝ)) = ((r * a * P + r : ℕ) : ℝ) := by
        rw [hz, hy_def, div_mul_cancel₀ _ (mul_pos hb_real_pos hP_pos).ne']
      have hmul_int : z * ((b : ℤ) * (P : ℤ)) = ((r * a * P + r : ℕ) : ℤ) := by
        exact_mod_cast hmul_eq
      have hP_dvd : (P : ℤ) ∣ (r : ℤ) := by
        have h1 : (P : ℤ) ∣ ((r * a * P + r : ℕ) : ℤ) :=
          ⟨z * (b : ℤ), by rw [← hmul_int]; ring⟩
        have h2 : (P : ℤ) ∣ ((r * a * P : ℕ) : ℤ) := ⟨(r * a : ℕ), by push_cast; ring⟩
        have h3 : ((r * a * P + r : ℕ) : ℤ) - ((r * a * P : ℕ) : ℤ) = (r : ℤ) := by
          push_cast; ring
        rw [← h3]; exact dvd_sub h1 h2
      have hle := Nat.le_of_dvd hr_pos (Int.ofNat_dvd.mp hP_dvd)
      omega
    have hsum := landauStep_add_neg_of_not_int c d
      (fun i hi ↦ hnot_int (c i) hi (by have := Finset.le_sup (f := c) (mem_univ i); omega))
      (fun j hj ↦ hnot_int (d j) hj (by have := Finset.le_sup (f := d) (mem_univ j); omega))
    rw [hcard_eq, sub_self] at hsum
    have h1 := landauStep_nonneg_of_isBalanced_of_isIntegral hb hi y
    have h2 := landauStep_nonneg_of_isBalanced_of_isIntegral hb hi (-y)
    have huy : landauStep c d y = 0 := by omega
    rw [← hconst y hy_ge hy_lt, huy]
  have hprod_eq : prodFactorial c n = prodFactorial d n := by
    apply Nat.eq_of_factorization_eq (prodFactorial_ne_zero c n) (prodFactorial_ne_zero d n)
    intro p
    by_cases hp : p.Prime
    · rw [prodFactorial_def, prodFactorial_def,
        Nat.factorization_prod_apply fun i _ ↦ Nat.factorial_ne_zero _,
        Nat.factorization_prod_apply fun j _ ↦ Nat.factorial_ne_zero _]
      simp only [← Nat.multiplicity_eq_factorization hp]
      have hsub := sum_multiplicity_factorial_sub_eq_tsum_landauStep c d hp n
      have hzero : ∑' k : ℕ, landauStep c d ((n : ℝ) / (p : ℝ) ^ (k + 1)) = 0 := by
        have hfn : (fun k : ℕ ↦ landauStep c d ((n : ℝ) / (p : ℝ) ^ (k + 1))) = fun _ ↦ 0 := by
          funext k
          have hcast : (n : ℝ) / (p : ℝ) ^ (k + 1) = (n : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) := by
            push_cast; rfl
          rw [hcast]
          exact hlandau_rat n (p ^ (k + 1)) (pow_pos hp.pos _)
        rw [hfn, tsum_zero]
      rw [hzero, sub_eq_zero] at hsub
      exact_mod_cast hsub
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [term_def, hprod_eq, div_self (Nat.cast_ne_zero.mpr (prodFactorial_ne_zero d n))]

/-- Equality-case generating series identity (under standard Lean axioms): if `(c, d)` is balanced
and integral and `#{j | d j > 0} ≤ #{i | c i > 0}`, then `series c d = (1 - X)⁻¹` in `ℚ⟦X⟧`. -/
theorem series_eq_inv_one_sub_X_of_card_pos_le {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hb : IsBalanced c d) (hi : IsIntegral c d)
    (hcard : (Finset.univ.filter fun j : Fin κ ↦ 0 < d j).card ≤
      (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card) :
    series c d = (1 - PowerSeries.X)⁻¹ := by
  have hmul : (1 - PowerSeries.X) * series c d = 1 := by
    ext (_ | n)
    · simp [sub_mul]
    · simp [sub_mul, PowerSeries.coeff_succ_X_mul, term_eq_one_of_card_pos_le hb hi hcard]
  have hunit : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℚ) ≠ 0 := by simp
  calc
    series c d = (1 - PowerSeries.X)⁻¹ * ((1 - PowerSeries.X) * series c d) := by
      rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hunit, one_mul]
    _ = (1 - PowerSeries.X)⁻¹ := by rw [hmul, mul_one]

/-- Equality-case algebraicity (under standard Lean axioms): if `(c, d)` is balanced and integral
and `#{j | d j > 0} ≤ #{i | c i > 0}`, then `series c d` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_series_of_card_pos_le_card_pos {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hb : IsBalanced c d) (hi : IsIntegral c d)
    (hcard : (Finset.univ.filter fun j : Fin κ ↦ 0 < d j).card ≤
      (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card) :
    IsAlgebraic ℚ[X] (series c d) := by
  rw [series_eq_inv_one_sub_X_of_card_pos_le hb hi hcard]
  have hpoly : (1 - PowerSeries.X : PowerSeries ℚ) = algebraMap ℚ[X] ℚ⟦X⟧ (1 - Polynomial.X) := by
    rw [algebraMap_poly_rat, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
  refine PowerSeries.isAlgebraic_inv_of_isAlgebraic (k := ℚ) (hpoly ▸ isAlgebraic_algebraMap _) ?_
  simp

end Necessity

/-! ### 2. Base case and hypothesis-sharpness witnesses (under standard Lean axioms) -/

section Witnesses

private theorem succ_mul_centralBinom_succ (n : ℕ) :
    (n + 1) * (2 * (n + 1)).choose (n + 1) = (4 * n + 2) * (2 * n).choose n := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * (n + 1) - (n + 1) = n + 1 by omega] at h1
  rw [show 2 * n - n = n by omega] at h2
  have hfac : (2 * (n + 1))! = (2 * n + 2) * (2 * n + 1) * (2 * n)! := by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (n + 1) * (n ! * n !))
  calc
    (n + 1) * (2 * (n + 1)).choose (n + 1) * ((n + 1) * (n ! * n !))
      = (2 * (n + 1)).choose (n + 1) * (n + 1)! * (n + 1)! := by rw [Nat.factorial_succ]; ring
    _ = (2 * (n + 1))! := h1
    _ = (2 * n + 2) * (2 * n + 1) * ((2 * n).choose n * n ! * n !) := by rw [hfac, h2]
    _ = (4 * n + 2) * (2 * n).choose n * ((n + 1) * (n ! * n !)) := by ring

/-- Unconditional quadratic identity for the central binomial generating series (under standard
Lean axioms): `(1 - C 4 * X) * (series ![2] ![1, 1]) ^ 2 = 1` in `ℚ⟦X⟧`. -/
theorem one_sub_four_X_mul_series_centralBinom_sq :
    (1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) * (series ![2] ![1, 1]) ^ 2 = 1 := by
  set F : PowerSeries ℚ := series ![2] ![1, 1] with hF_def
  have hode : (1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) * d⁄dX F = PowerSeries.C (2 : ℚ) * F := by
    ext n
    cases n with
    | zero =>
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul,
        mul_zero, zero_add, hF_def, coeff_series, term_centralBinom]
      norm_num [Nat.choose]
    | succ n =>
      rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
        PowerSeries.coeff_C_mul]
      simp only [hF_def, coeff_series, term_centralBinom]
      have hrec : (((n + 1 + 1 : ℕ) : ℚ) * (((2 * (n + 1 + 1)).choose (n + 1 + 1) : ℕ) : ℚ)) =
          ((4 * (n + 1) + 2 : ℕ) : ℚ) * (((2 * (n + 1)).choose (n + 1) : ℕ) : ℚ) := by
        exact_mod_cast succ_mul_centralBinom_succ (n + 1)
      push_cast at hrec ⊢
      linarith
  have hderiv_zero : d⁄dX ((1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) * F ^ 2) = 0 := by
    have hd1 : d⁄dX (1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) = -PowerSeries.C (4 : ℚ) := by
      simp [PowerSeries.derivative_C, PowerSeries.derivative_X]
    have hd2 : d⁄dX (F ^ 2) = PowerSeries.C (2 : ℚ) * F * d⁄dX F := by
      rw [sq, Derivation.leibniz, smul_eq_mul]
      have h2 : PowerSeries.C (2 : ℚ) = 2 := map_ofNat PowerSeries.C 2
      rw [h2]; ring
    rw [Derivation.leibniz, hd1, hd2, smul_eq_mul]
    have h4 : PowerSeries.C (2 : ℚ) * PowerSeries.C (2 : ℚ) = PowerSeries.C (4 : ℚ) := by
      rw [← map_mul]; norm_num
    calc
      (1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) * (PowerSeries.C (2 : ℚ) * F * d⁄dX F) +
          F ^ 2 * -PowerSeries.C (4 : ℚ)
        = PowerSeries.C (2 : ℚ) * F * ((1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) * d⁄dX F) -
            PowerSeries.C (4 : ℚ) * F ^ 2 := by ring
      _ = PowerSeries.C (2 : ℚ) * F * (PowerSeries.C (2 : ℚ) * F) -
            PowerSeries.C (4 : ℚ) * F ^ 2 := by rw [hode]
      _ = 0 := by linear_combination F ^ 2 * h4
  ext n
  cases n with
  | zero => simp [hF_def]
  | succ n =>
    have hc := congrArg (PowerSeries.coeff (R := ℚ) n) hderiv_zero
    rw [PowerSeries.coeff_derivative, map_zero] at hc
    have hne : (n : ℚ) + 1 ≠ 0 := by positivity
    have h0 := (mul_eq_zero.mp hc).resolve_right hne
    simpa using h0

/-- Unconditional algebraicity base case (under standard Lean axioms): the central binomial
generating series `series ![2] ![1, 1] = ∑ (2 n).choose n X^n` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_series_centralBinom : IsAlgebraic ℚ[X] (series ![2] ![1, 1]) := by
  let P : (ℚ[X])[X] := Polynomial.C (1 - Polynomial.C (4 : ℚ) * Polynomial.X) * Polynomial.X ^ 2 - 1
  refine ⟨P, ?_, ?_⟩
  · intro hP0
    have h0 := congrArg (fun Q : (ℚ[X])[X] ↦ Q.coeff 0) hP0
    simp [P] at h0
  · rw [show P = Polynomial.C (1 - Polynomial.C (4 : ℚ) * Polynomial.X) * Polynomial.X ^ 2 - 1 from
      rfl, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
    have hpoly : algebraMap ℚ[X] ℚ⟦X⟧ (1 - Polynomial.C (4 : ℚ) * Polynomial.X) =
        1 - PowerSeries.C (4 : ℚ) * PowerSeries.X := by
      rw [algebraMap_poly_rat, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_X]
    rw [hpoly, one_sub_four_X_mul_series_centralBinom_sq, sub_self]

/-- Hypothesis-sharpness witness 1 (balance cannot be dropped): `series ![1] ![] = ∑ n! X^n` is
integral yet transcendental over `ℚ[X]`. -/
theorem not_isAlgebraic_series_factorial : ¬ IsAlgebraic ℚ[X] (series ![1] ![]) :=
  fun h ↦ not_isBalanced_factorial (isBalanced_of_isAlgebraic_series h)

/-- Hypothesis-sharpness witness 2 (integrality cannot be dropped):
`series ![1, 1] ![2] = ∑ ((2 n).choose n)⁻¹ X^n` is balanced yet transcendental over `ℚ[X]`. -/
theorem not_isAlgebraic_series_inv_centralBinom : ¬ IsAlgebraic ℚ[X] (series ![1, 1] ![2]) :=
  fun h ↦ not_isIntegral_inv_centralBinom (isIntegral_of_isAlgebraic_series h)

/-- The parameter pair `(![2, 2, 0], ![1, 1, 1, 1])` giving `a_n = ((2 n).choose n)^2` is balanced.
-/
theorem isBalanced_centralBinomSq : IsBalanced ![2, 2, 0] ![1, 1, 1, 1] := by
  rw [isBalanced_iff]; decide

/-- Explicit formula for the squared central binomial factorial ratio:
`term ![2, 2, 0] ![1, 1, 1, 1] n = ((2 * n).choose n : ℚ) ^ 2`. -/
theorem term_centralBinomSq (n : ℕ) :
    term ![2, 2, 0] ![1, 1, 1, 1] n = (((2 * n).choose n : ℕ) : ℚ) ^ 2 := by
  rw [term_eq_prod_div, Fin.prod_univ_three, Fin.prod_univ_four]
  change ((((2 * n)! : ℚ) * ((2 * n)! : ℚ) * ((0 * n)! : ℚ)) /
      (((1 * n)! : ℚ) * ((1 * n)! : ℚ) * ((1 * n)! : ℚ) * ((1 * n)! : ℚ))) = _
  rw [zero_mul, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul]
  have hch : (((2 * n).choose n : ℕ) : ℚ) = ((2 * n)! : ℚ) / ((n ! : ℚ) * (n ! : ℚ)) := by
    have hmul := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega, mul_assoc] at hmul
    rw [eq_div_iff (by positivity : ((n ! : ℚ) * (n ! : ℚ)) ≠ 0)]
    exact_mod_cast hmul
  rw [hch, div_pow, mul_pow]; ring

/-- The parameter pair `(![2, 2, 0], ![1, 1, 1, 1])` is integral. -/
theorem isIntegral_centralBinomSq : IsIntegral ![2, 2, 0] ![1, 1, 1, 1] := by
  rw [isIntegral_iff_forall_exists_natCast_eq]
  exact fun n ↦ ⟨((2 * n).choose n) ^ 2, by rw [term_centralBinomSq, Nat.cast_pow]⟩

private theorem centralBinom_sq_step (m : ℕ) :
    (m + 1) ^ 2 * ((2 * (m + 1)).choose (m + 1)) ^ 2 =
      (4 * m + 2) ^ 2 * ((2 * m).choose m) ^ 2 := by
  calc
    (m + 1) ^ 2 * ((2 * (m + 1)).choose (m + 1)) ^ 2
      = ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 := by ring
    _ = ((4 * m + 2) * (2 * m).choose m) ^ 2 := by rw [succ_mul_centralBinom_succ m]
    _ = (4 * m + 2) ^ 2 * ((2 * m).choose m) ^ 2 := by ring

private theorem sixteen_pow_le_four_mul_centralBinom_sq :
    ∀ n : ℕ, 1 ≤ n → 16 ^ n ≤ 4 * n * ((2 * n).choose n) ^ 2 := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => norm_num [Nat.choose]
    | succ k =>
      set m := k + 1
      have hcmp : 16 * (m + 1) * m ≤ (4 * m + 2) ^ 2 := by nlinarith
      have hmul : (m + 1) * 16 ^ (m + 1) ≤
          (m + 1) * (4 * (m + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2) :=
        calc
          (m + 1) * 16 ^ (m + 1) = 16 * (m + 1) * 16 ^ m := by rw [pow_succ]; ring
          _ ≤ 16 * (m + 1) * (4 * m * ((2 * m).choose m) ^ 2) :=
            Nat.mul_le_mul_left _ (ih (Nat.succ_pos k))
          _ = 4 * (16 * (m + 1) * m) * ((2 * m).choose m) ^ 2 := by ring
          _ ≤ 4 * (4 * m + 2) ^ 2 * ((2 * m).choose m) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hcmp)
          _ = 4 * ((4 * m + 2) ^ 2 * ((2 * m).choose m) ^ 2) := by ring
          _ = 4 * ((m + 1) ^ 2 * ((2 * (m + 1)).choose (m + 1)) ^ 2) := by
            rw [← centralBinom_sq_step m]
          _ = (m + 1) * (4 * (m + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos m)

private theorem succ_mul_centralBinom_sq_le_sixteen_pow :
    ∀ n : ℕ, (n + 1) * ((2 * n).choose n) ^ 2 ≤ 16 ^ n := by
  intro n
  induction n with
  | zero => norm_num [Nat.choose]
  | succ m ih =>
    have hmul : (m + 1) ^ 2 * ((m + 2) * ((2 * (m + 1)).choose (m + 1)) ^ 2) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) :=
      calc
        (m + 1) ^ 2 * ((m + 2) * ((2 * (m + 1)).choose (m + 1)) ^ 2)
          = (m + 2) * ((m + 1) ^ 2 * ((2 * (m + 1)).choose (m + 1)) ^ 2) := by ring
        _ = (m + 2) * (4 * m + 2) ^ 2 * ((2 * m).choose m) ^ 2 := by
          rw [centralBinom_sq_step m]; ring
        _ ≤ 16 * (m + 1) ^ 3 * ((2 * m).choose m) ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
        _ = 16 * (m + 1) ^ 2 * ((m + 1) * ((2 * m).choose m) ^ 2) := by ring
        _ ≤ 16 * (m + 1) ^ 2 * 16 ^ m := Nat.mul_le_mul_left _ ih
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos (Nat.succ_pos m) 2)

private noncomputable def evalSeriesReal (f : PowerSeries ℚ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, ((PowerSeries.coeff (R := ℚ) n f : ℚ) : ℝ) * x ^ n

private lemma summable_norm_evalSeriesReal_centralBinomSq {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1 / 16) :
    Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff (R := ℚ) n (series ![2, 2, 0] ![1, 1, 1, 1]) : ℚ) : ℝ) * x ^ n‖ := by
  refine (summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ x * 16) (by linarith)
    ).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [coeff_series, term_centralBinomSq, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx0,
    mul_pow, mul_comm (x ^ n)]
  have hle_nat : ((2 * n).choose n) ^ 2 ≤ 16 ^ n :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)) (succ_mul_centralBinom_sq_le_sixteen_pow n)
  have hle_real : ((((2 * n).choose n : ℕ) : ℝ) ^ 2) ≤ (16 : ℝ) ^ n := by exact_mod_cast hle_nat
  have hnonneg : (0 : ℝ) ≤ ((((2 * n).choose n : ℕ) : ℝ) ^ 2) := by positivity
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 n)
  simpa [abs_of_nonneg hnonneg] using hle_real

private lemma summable_norm_evalSeriesReal_mul {f g : PowerSeries ℚ} {x : ℝ}
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff (R := ℚ) n f : ℚ) : ℝ) * x ^ n‖)
    (hg : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff (R := ℚ) n g : ℚ) : ℝ) * x ^ n‖) :
    Summable fun n : ℕ ↦ ‖((PowerSeries.coeff (R := ℚ) n (f * g) : ℚ) : ℝ) * x ^ n‖ := by
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).congr fun n ↦ ?_
  rw [PowerSeries.coeff_mul]; push_cast; rw [Finset.sum_mul]; congr 1
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  have hadd : kl.1 + kl.2 = n := by simpa using hkl
  rw [← hadd, pow_add]; ring

private lemma evalSeriesReal_mul {f g : PowerSeries ℚ} {x : ℝ}
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff (R := ℚ) n f : ℚ) : ℝ) * x ^ n‖)
    (hg : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff (R := ℚ) n g : ℚ) : ℝ) * x ^ n‖) :
    evalSeriesReal (f * g) x = evalSeriesReal f x * evalSeriesReal g x := by
  rw [evalSeriesReal, evalSeriesReal, evalSeriesReal,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  refine tsum_congr fun n ↦ ?_
  rw [PowerSeries.coeff_mul]; push_cast; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  have hadd : kl.1 + kl.2 = n := by simpa using hkl
  rw [← hadd, pow_add]; ring

private lemma summable_norm_evalSeriesReal_add {f g : PowerSeries ℚ} {x : ℝ}
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff (R := ℚ) n f : ℚ) : ℝ) * x ^ n‖)
    (hg : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff (R := ℚ) n g : ℚ) : ℝ) * x ^ n‖) :
    Summable fun n : ℕ ↦ ‖((PowerSeries.coeff (R := ℚ) n (f + g) : ℚ) : ℝ) * x ^ n‖ := by
  refine (hf.add hg).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [map_add, Rat.cast_add, add_mul]; exact norm_add_le _ _

private lemma evalSeriesReal_add {f g : PowerSeries ℚ} {x : ℝ}
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff (R := ℚ) n f : ℚ) : ℝ) * x ^ n‖)
    (hg : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff (R := ℚ) n g : ℚ) : ℝ) * x ^ n‖) :
    evalSeriesReal (f + g) x = evalSeriesReal f x + evalSeriesReal g x := by
  rw [evalSeriesReal, evalSeriesReal, evalSeriesReal, ← hf.of_norm.tsum_add hg.of_norm]
  exact tsum_congr fun n ↦ by simp [add_mul]

private lemma summable_norm_evalSeriesReal_poly (p : ℚ[X]) (x : ℝ) :
    Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff (R := ℚ) n (algebraMap ℚ[X] ℚ⟦X⟧ p) : ℚ) : ℝ) * x ^ n‖ := by
  refine summable_of_ne_finset_zero (s := Finset.range (p.natDegree + 1)) fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  rw [algebraMap_poly_rat, Polynomial.coeff_coe, p.coeff_eq_zero_of_natDegree_lt (by omega),
    Rat.cast_zero, zero_mul, norm_zero]

private lemma evalSeriesReal_poly (p : ℚ[X]) (x : ℝ) :
    evalSeriesReal (algebraMap ℚ[X] ℚ⟦X⟧ p) x = (p.map (Rat.castHom ℝ)).eval x := by
  rw [evalSeriesReal, tsum_eq_sum (s := Finset.range (p.natDegree + 1))]
  · rw [Polynomial.eval_eq_sum_range' (n := p.natDegree + 1)
      ((Polynomial.natDegree_map_le (f := Rat.castHom ℝ) (p := p)).trans_lt (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [algebraMap_poly_rat, Polynomial.coeff_coe, Polynomial.coeff_map, Rat.coe_castHom]
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [algebraMap_poly_rat, Polynomial.coeff_coe, p.coeff_eq_zero_of_natDegree_lt (by omega),
      Rat.cast_zero, zero_mul]

private lemma evalSeriesReal_pow {f : PowerSeries ℚ} {x : ℝ}
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff (R := ℚ) n f : ℚ) : ℝ) * x ^ n‖) (k : ℕ) :
    (Summable fun n : ℕ ↦ ‖((PowerSeries.coeff (R := ℚ) n (f ^ k) : ℚ) : ℝ) * x ^ n‖) ∧
      evalSeriesReal (f ^ k) x = (evalSeriesReal f x) ^ k := by
  induction k with
  | zero =>
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton] at hn; simp [hn]
    · rw [pow_zero, evalSeriesReal, tsum_eq_sum (s := {0})]
      · simp
      · intro n hn; rw [Finset.mem_singleton] at hn; simp [hn]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ⟨summable_norm_evalSeriesReal_mul ih.1 hf, by rw [evalSeriesReal_mul ih.1 hf, ih.2]⟩

private lemma evalSeriesReal_aeval_eq_zero {f : PowerSeries ℚ} {x : ℝ}
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff (R := ℚ) n f : ℚ) : ℝ) * x ^ n‖)
    {P : (ℚ[X])[X]} (hP : Polynomial.aeval f P = 0) :
    ∑ j ∈ Finset.range (P.natDegree + 1),
      ((P.coeff j).map (Rat.castHom ℝ)).eval x * (evalSeriesReal f x) ^ j = 0 := by
  have hsum : ∀ s : Finset ℕ,
      (Summable fun n : ℕ ↦
        ‖((PowerSeries.coeff (R := ℚ) n
          (∑ j ∈ s, algebraMap ℚ[X] ℚ⟦X⟧ (P.coeff j) * f ^ j) : ℚ) : ℝ) * x ^ n‖) ∧
      evalSeriesReal (∑ j ∈ s, algebraMap ℚ[X] ℚ⟦X⟧ (P.coeff j) * f ^ j) x =
        ∑ j ∈ s, ((P.coeff j).map (Rat.castHom ℝ)).eval x * (evalSeriesReal f x) ^ j := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp [evalSeriesReal]⟩
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hs := summable_norm_evalSeriesReal_mul (summable_norm_evalSeriesReal_poly (P.coeff a) x)
        (evalSeriesReal_pow hf a).1
      have hv : evalSeriesReal (algebraMap ℚ[X] ℚ⟦X⟧ (P.coeff a) * f ^ a) x =
          ((P.coeff a).map (Rat.castHom ℝ)).eval x * (evalSeriesReal f x) ^ a := by
        rw [evalSeriesReal_mul (summable_norm_evalSeriesReal_poly _ _)
          (evalSeriesReal_pow hf a).1, evalSeriesReal_poly, (evalSeriesReal_pow hf a).2]
      exact ⟨summable_norm_evalSeriesReal_add hs ih.1,
        by rw [evalSeriesReal_add hs ih.1, hv, ih.2]⟩
  have hP_eq : ∑ j ∈ Finset.range (P.natDegree + 1),
      algebraMap ℚ[X] ℚ⟦X⟧ (P.coeff j) * f ^ j = 0 := by
    simpa [Algebra.smul_def] using (Polynomial.aeval_eq_sum_range (p := P) (x := f)).symm.trans hP
  have hval := (hsum (Finset.range (P.natDegree + 1))).2
  rw [hP_eq] at hval
  simpa [evalSeriesReal] using hval.symm

private lemma centralBinomSq_eval_bounds {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    -(1 / 4 : ℝ) * Real.log (1 - u) ≤
      evalSeriesReal (series ![2, 2, 0] ![1, 1, 1, 1]) (u / 16) ∧
    evalSeriesReal (series ![2, 2, 0] ![1, 1, 1, 1]) (u / 16) ≤ 1 - Real.log (1 - u) := by
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (x := u) (by rwa [abs_of_pos hu0])
  have hf_sum := (summable_norm_evalSeriesReal_centralBinomSq (x := u / 16)
    (by positivity) (by linarith)).of_norm
  have hterm_eq : ∀ n : ℕ,
      ((PowerSeries.coeff (R := ℚ) n (series ![2, 2, 0] ![1, 1, 1, 1]) : ℚ) : ℝ) * (u / 16) ^ n =
        ((((2 * n).choose n : ℕ) : ℝ) ^ 2 / (16 : ℝ) ^ n) * u ^ n := fun n ↦ by
    rw [coeff_series, term_centralBinomSq, div_pow]; push_cast; ring
  have hF_split : evalSeriesReal (series ![2, 2, 0] ![1, 1, 1, 1]) (u / 16) =
      1 + ∑' n : ℕ, ((PowerSeries.coeff (R := ℚ) (n + 1)
        (series ![2, 2, 0] ![1, 1, 1, 1]) : ℚ) : ℝ) * (u / 16) ^ (n + 1) := by
    rw [evalSeriesReal, hf_sum.tsum_eq_zero_add]; simp
  have hshift_sum : Summable fun n : ℕ ↦
      ((PowerSeries.coeff (R := ℚ) (n + 1) (series ![2, 2, 0] ![1, 1, 1, 1]) : ℚ) : ℝ) *
        (u / 16) ^ (n + 1) := (summable_nat_add_iff 1).mpr hf_sum
  have hlow_sum := hlog.mul_left (1 / 4 : ℝ)
  constructor
  · have hle_tail : (1 / 4 : ℝ) * (-Real.log (1 - u)) ≤
        ∑' n : ℕ, ((PowerSeries.coeff (R := ℚ) (n + 1)
          (series ![2, 2, 0] ![1, 1, 1, 1]) : ℚ) : ℝ) * (u / 16) ^ (n + 1) := by
      rw [← hlow_sum.tsum_eq]
      refine hlow_sum.summable.tsum_le_tsum (fun n ↦ ?_) hshift_sum
      rw [hterm_eq (n + 1)]
      have hreal : (16 : ℝ) ^ (n + 1) ≤
          4 * ((n : ℝ) + 1) * (((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast sixteen_pow_le_four_mul_centralBinom_sq (n + 1) (Nat.succ_pos n)
      have hcoef : (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1)) ≤
          (((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) ^ 2 / (16 : ℝ) ^ (n + 1) := by
        rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc
        (1 / 4 : ℝ) * (u ^ (n + 1) / ((n : ℝ) + 1))
          = ((1 / 4 : ℝ) * (1 / ((n : ℝ) + 1))) * u ^ (n + 1) := by ring
        _ ≤ ((((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) ^ 2 / (16 : ℝ) ^ (n + 1)) * u ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hcoef (pow_nonneg hu0.le _)
    rw [hF_split]; linarith
  · have hle_tail : ∑' n : ℕ, ((PowerSeries.coeff (R := ℚ) (n + 1)
        (series ![2, 2, 0] ![1, 1, 1, 1]) : ℚ) : ℝ) * (u / 16) ^ (n + 1) ≤ -Real.log (1 - u) := by
      rw [← hlog.tsum_eq]
      refine hshift_sum.tsum_le_tsum (fun n ↦ ?_) hlog.summable
      rw [hterm_eq (n + 1)]
      have hreal : (((n + 1 : ℕ) : ℝ) + 1) * (((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) ^ 2 ≤
          (16 : ℝ) ^ (n + 1) := by
        exact_mod_cast succ_mul_centralBinom_sq_le_sixteen_pow (n + 1)
      have hsq_nn : (0 : ℝ) ≤ (((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) ^ 2 := by positivity
      have hcoef : (((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) ^ 2 / (16 : ℝ) ^ (n + 1) ≤
          1 / ((n : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast at hreal; nlinarith [hsq_nn]
      calc
        ((((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) ^ 2 / (16 : ℝ) ^ (n + 1)) * u ^ (n + 1)
          ≤ (1 / ((n : ℝ) + 1)) * u ^ (n + 1) :=
            mul_le_mul_of_nonneg_right hcoef (pow_nonneg hu0.le _)
        _ = u ^ (n + 1) / ((n : ℝ) + 1) := by ring
    rw [hF_split]; linarith

private lemma exists_poly_relation_not_all_vanish {f : PowerSeries ℚ} (hf : IsAlgebraic ℚ[X] f)
    (a : ℚ) :
    ∃ P : (ℚ[X])[X], P ≠ 0 ∧ Polynomial.aeval f P = 0 ∧
      ∃ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).eval a ≠ 0 := by
  classical
  obtain ⟨P₀, hP₀_ne, hP₀_ev⟩ := hf
  let S : Finset ℕ := (Finset.range (P₀.natDegree + 1)).filter fun j ↦ P₀.coeff j ≠ 0
  have hS_ne : S.Nonempty := ⟨P₀.natDegree, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), Polynomial.leadingCoeff_ne_zero.mpr hP₀_ne⟩⟩
  let m : ℕ := S.inf' hS_ne fun j ↦ (P₀.coeff j).rootMultiplicity a
  obtain ⟨j₀, hj₀S, hj₀m⟩ := Finset.exists_mem_eq_inf' hS_ne
    (fun j ↦ (P₀.coeff j).rootMultiplicity a)
  let q_lin : ℚ[X] := Polynomial.X - Polynomial.C a
  have hmonic : (q_lin ^ m).Monic := (Polynomial.monic_X_sub_C a).pow m
  have hdiv : ∀ j : ℕ, q_lin ^ m ∣ P₀.coeff j := fun j ↦ by
    by_cases hj : P₀.coeff j = 0
    · simp [hj]
    · have hjS : j ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hj)), hj⟩
      exact (Polynomial.le_rootMultiplicity_iff hj).mp (Finset.inf'_le _ hjS)
  let P : (ℚ[X])[X] := ∑ j ∈ Finset.range (P₀.natDegree + 1),
    Polynomial.monomial j (P₀.coeff j /ₘ q_lin ^ m)
  have hP_coeff : ∀ j : ℕ, P.coeff j = P₀.coeff j /ₘ q_lin ^ m := fun j ↦ by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    by_cases hj : j < P₀.natDegree + 1
    · rw [Finset.sum_eq_single j (fun b _ hbj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hbj)
        (fun h ↦ absurd (Finset.mem_range.mpr hj) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun h ↦ by
          have := Finset.mem_range.mp hb; omega,
        P₀.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.zero_divByMonic]
  have hP_mul : Polynomial.C (q_lin ^ m) * P = P₀ := by
    ext j : 2
    rw [Polynomial.coeff_C_mul, hP_coeff j]
    have hmod : P₀.coeff j %ₘ q_lin ^ m = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hmonic).mpr (hdiv j)
    have hsplit := Polynomial.modByMonic_add_div (P₀.coeff j) (q_lin ^ m)
    rw [hmod, zero_add] at hsplit
    exact hsplit
  have hj₀_ne_eval : (P.coeff j₀).eval a ≠ 0 := by
    intro hev0
    have hlin_dvd : q_lin ∣ P.coeff j₀ := Polynomial.dvd_iff_isRoot.mpr hev0
    have hj₀_ne : P₀.coeff j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
    have hmul_j₀ : q_lin ^ m * P.coeff j₀ = P₀.coeff j₀ := by
      have h := congrArg (fun R : (ℚ[X])[X] ↦ R.coeff j₀) hP_mul
      rwa [Polynomial.coeff_C_mul] at h
    obtain ⟨r, hr⟩ := hlin_dvd
    have hdvd_succ : q_lin ^ (m + 1) ∣ P₀.coeff j₀ := ⟨r, by rw [← hmul_j₀, hr, pow_succ]; ring⟩
    have hle_succ : m + 1 ≤ (P₀.coeff j₀).rootMultiplicity a :=
      (Polynomial.le_rootMultiplicity_iff hj₀_ne).mpr hdvd_succ
    omega
  have hj₀_ne : P.coeff j₀ ≠ 0 := fun h0 ↦ hj₀_ne_eval (by simp [h0])
  have hP_ev : Polynomial.aeval f P = 0 := by
    have hmul_ev := congrArg (Polynomial.aeval f) hP_mul
    rw [map_mul, Polynomial.aeval_C, hP₀_ev] at hmul_ev
    have hq_ne : algebraMap ℚ[X] ℚ⟦X⟧ (q_lin ^ m) ≠ 0 := fun h0 ↦
      hmonic.ne_zero (Polynomial.coe_injective ℚ (algebraMap_poly_rat (q_lin ^ m) ▸ h0))
    exact (mul_eq_zero.mp hmul_ev).resolve_left hq_ne
  exact ⟨P, fun h0 ↦ hj₀_ne (by simp [h0]), hP_ev, j₀,
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hj₀_ne)),
    hj₀_ne_eval⟩

private lemma tendsto_one_sub_nhdsGT_zero :
    Filter.Tendsto (fun u : ℝ ↦ 1 - u) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_nhdsWithin_of_forall fun u hu ↦ sub_pos.mpr hu⟩
  have hcont : Continuous (fun u : ℝ ↦ 1 - u) := continuous_const.sub continuous_id
  simpa only [sub_self] using
    (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_sub_one_mul_one_sub_log_pow_zero (m : ℕ) :
    Filter.Tendsto (fun u : ℝ ↦ (u - 1) * (1 - Real.log (1 - u)) ^ m)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have ht_atTop : Filter.Tendsto (fun u : ℝ ↦ (1 - u)⁻¹) (nhdsWithin 1 (Set.Iio 1))
      Filter.atTop := tendsto_inv_nhdsGT_zero.comp tendsto_one_sub_nhdsGT_zero
  have hbase : Filter.Tendsto (fun t : ℝ ↦ (1 + Real.log t) ^ m / t) Filter.atTop (nhds 0) := by
    have hexp : Filter.Tendsto (fun s : ℝ ↦ (1 + s) ^ m / Real.exp s) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun s : ℝ ↦ (s + 1) ^ m * Real.exp (-(s + 1)))
          Filter.atTop (nhds 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
          (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) Filter.tendsto_id)
      have h2 := h1.const_mul (Real.exp 1)
      rw [mul_zero] at h2
      refine h2.congr fun s ↦ ?_
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
      have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hs : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
      field_simp [he, hs]
      ring
    refine (hexp.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Function.comp_apply, Real.exp_log ht]
  have hcomp := (hbase.comp ht_atTop).neg
  rw [neg_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with u _
  simp only [Function.comp_apply, Real.log_inv, div_inv_eq_mul]
  ring

/-- Hypothesis-sharpness witness 3 (strict positivity / zero-count condition cannot be dropped):
for `c = ![2, 2, 0]` and `d = ![1, 1, 1, 1]`, the generating series
`series ![2, 2, 0] ![1, 1, 1, 1] = ∑ ((2 n).choose n)^2 X^n` is balanced and integral yet
transcendental over `ℚ[X]`. -/
theorem not_isAlgebraic_series_centralBinomSq :
    ¬ IsAlgebraic ℚ[X] (series ![2, 2, 0] ![1, 1, 1, 1]) := by
  intro halg
  obtain ⟨P, _, hP_ev, j₀, hj₀_mem, hj₀_eval⟩ :=
    exists_poly_relation_not_all_vanish halg (1 / 16 : ℚ)
  let T : Finset ℕ := (Finset.range (P.natDegree + 1)).filter fun j ↦
    (P.coeff j).eval (1 / 16 : ℚ) ≠ 0
  have hT_ne : T.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀_mem, hj₀_eval⟩⟩
  let k : ℕ := T.max' hT_ne
  have hkT : k ∈ T := Finset.max'_mem T hT_ne
  have hk_range : k ∈ Finset.range (P.natDegree + 1) := (Finset.mem_filter.mp hkT).1
  let qR : ℕ → ℝ[X] := fun j ↦ (P.coeff j).map (Rat.castHom ℝ)
  have hqR_eval_16 : ∀ j : ℕ, (qR j).eval (1 / 16 : ℝ) =
      (((P.coeff j).eval (1 / 16 : ℚ) : ℚ) : ℝ) := fun j ↦ by
    have h16 : (1 / 16 : ℝ) = (Rat.castHom ℝ) (1 / 16 : ℚ) := by norm_num
    rw [h16]
    exact Polynomial.eval_map_apply (f := Rat.castHom ℝ) (p := P.coeff j) (x := (1 / 16 : ℚ))
  have hk_eval : (qR k).eval (1 / 16 : ℝ) ≠ 0 := by
    rw [hqR_eval_16 k]; exact Rat.cast_ne_zero.mpr (Finset.mem_filter.mp hkT).2
  have hgt_eval : ∀ j ∈ Finset.range (P.natDegree + 1), k < j → (qR j).eval (1 / 16 : ℝ) = 0 := by
    intro j hj hkj
    have hj0 : (P.coeff j).eval (1 / 16 : ℚ) = 0 := by
      by_contra hne
      exact not_lt_of_ge (Finset.le_max' T j (Finset.mem_filter.mpr ⟨hj, hne⟩)) hkj
    rw [hqR_eval_16 j, hj0, Rat.cast_zero]
  let F : ℝ → ℝ := fun u ↦ evalSeriesReal (series ![2, 2, 0] ![1, 1, 1, 1]) (u / 16)
  have hrel_u : ∀ u : ℝ, 0 < u → u < 1 →
      ∑ j ∈ Finset.range (P.natDegree + 1), (qR j).eval (u / 16) * (F u) ^ j = 0 :=
    fun u hu0 hu1 ↦ evalSeriesReal_aeval_eq_zero
      (summable_norm_evalSeriesReal_centralBinomSq (by positivity) (by linarith)) hP_ev
  have hF_atTop : Filter.Tendsto F (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
    have hlog_atTop : Filter.Tendsto (fun u : ℝ ↦ -(1 / 4 : ℝ) * Real.log (1 - u))
        (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
      have hmul := Filter.Tendsto.const_mul_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
        (Filter.tendsto_neg_atBot_atTop.comp
          (Real.tendsto_log_nhdsGT_zero.comp tendsto_one_sub_nhdsGT_zero))
      exact hmul.congr fun u ↦ by dsimp only [Function.comp_apply]; ring
    exact Filter.tendsto_atTop_mono' _ (Filter.mem_of_superset
      (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))
      fun u hu ↦ (centralBinomSq_eval_bounds hu.1 hu.2).1) hlog_atTop
  have hpoly_tendsto : ∀ p : ℝ[X], Filter.Tendsto (fun u : ℝ ↦ p.eval (u / 16))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (p.eval (1 / 16))) := fun p ↦
    ((p.continuous.comp (continuous_id.div_const 16)).continuousAt (x := (1 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hpos_ev : ∀ᶠ u in nhdsWithin (1 : ℝ) (Set.Iio 1), 0 < F u :=
    hF_atTop.eventually (Filter.eventually_gt_atTop 0)
  have hdiv_tendsto_zero : ∀ j ∈ Finset.range (P.natDegree + 1), j ≠ k →
      Filter.Tendsto (fun u : ℝ ↦ (qR j).eval (u / 16) * (F u) ^ j / (F u) ^ k)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    intro j hj hjk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hprod := (hpoly_tendsto (qR j)).mul (tendsto_inv_atTop_zero.comp
        ((Filter.tendsto_pow_atTop (by omega : k - j ≠ 0)).comp hF_atTop))
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [hpos_ev] with u hu
      have hpow_eq : (F u) ^ k = (F u) ^ j * (F u) ^ (k - j) := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
      simp only [Function.comp_apply]
      rw [hpow_eq, div_eq_mul_inv]
      field_simp [pow_ne_zero j hu.ne', pow_ne_zero (k - j) hu.ne']
    · obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr (hgt_eval j hj hgt)
      have hfactor_zero : Filter.Tendsto (fun u : ℝ ↦ (u / 16 - 1 / 16) * (F u) ^ (j - k))
          (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
        have hbound_zero : Filter.Tendsto
            (fun u : ℝ ↦ (1 / 16 : ℝ) * ((1 - u) * (1 - Real.log (1 - u)) ^ (j - k)))
            (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
          have h := ((tendsto_sub_one_mul_one_sub_log_pow_zero (j - k)).neg).const_mul (1 / 16 : ℝ)
          rw [neg_zero, mul_zero] at h
          exact h.congr fun u ↦ by ring
        refine squeeze_zero_norm' ?_ hbound_zero
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with u hu
        have hF_nn : 0 ≤ F u := by
          have hlog_le : Real.log (1 - u) ≤ 0 :=
            Real.log_nonpos (by linarith [hu.2]) (by linarith [hu.1])
          linarith [(centralBinomSq_eval_bounds hu.1 hu.2).1]
        have h1u_nn : 0 ≤ 1 - u := by linarith [hu.2]
        rw [Real.norm_eq_abs, abs_mul, show u / 16 - 1 / 16 = -(1 / 16) * (1 - u) by ring,
          abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16), abs_of_nonneg h1u_nn,
          abs_pow, abs_of_nonneg hF_nn, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hF_nn (centralBinomSq_eval_bounds hu.1 hu.2).2 _) h1u_nn)
          (by norm_num)
      have hprod := (hpoly_tendsto r).mul hfactor_zero
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [hpos_ev] with u hu
      have hpow_eq : (F u) ^ j = (F u) ^ k * (F u) ^ (j - k) := by
        rw [← pow_add, Nat.add_sub_of_le hgt.le]
      have hq_ev : (qR j).eval (u / 16) = (u / 16 - 1 / 16) * r.eval (u / 16) := by
        rw [hr, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [hq_ev, hpow_eq]
      field_simp [pow_ne_zero k hu.ne']
  have hsum_tendsto : Filter.Tendsto
      (fun u : ℝ ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
        (qR j).eval (u / 16) * (F u) ^ j / (F u) ^ k)
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((qR k).eval (1 / 16))) := by
    have hcont_k : Filter.Tendsto (fun u : ℝ ↦ (qR k).eval (u / 16) * (F u) ^ k / (F u) ^ k)
        (nhdsWithin 1 (Set.Iio 1)) (nhds ((qR k).eval (1 / 16))) := by
      refine (hpoly_tendsto (qR k)).congr' ?_
      filter_upwards [hpos_ev] with u hu
      exact (mul_div_cancel_right₀ _ (pow_ne_zero k hu.ne')).symm
    have hsum_all := tendsto_finsetSum (Finset.range (P.natDegree + 1)) fun j hj ↦
      show Filter.Tendsto (fun u : ℝ ↦ (qR j).eval (u / 16) * (F u) ^ j / (F u) ^ k)
          (nhdsWithin 1 (Set.Iio 1)) (nhds (if j = k then (qR k).eval (1 / 16) else 0)) by
        split_ifs with hjk
        · subst hjk; exact hcont_k
        · exact hdiv_tendsto_zero j hj hjk
    simpa [hk_range] using hsum_all
  have hsum_zero : Filter.Tendsto
      (fun u : ℝ ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
        (qR j).eval (u / 16) * (F u) ^ j / (F u) ^ k)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with u hu
    have h := congrArg (· * ((F u) ^ k)⁻¹) (hrel_u u hu.1 hu.2)
    rw [Finset.sum_mul, zero_mul] at h
    simpa only [← div_eq_mul_inv] using h.symm
  exact hk_eval (tendsto_nhds_unique hsum_tendsto hsum_zero)

/-- Transcendence of the Golyshev companion for `(![2, 2, 0], ![1, 1, 1, 1])`:
`golyshevCompanion ![2, 2, 0] ![1, 1, 1, 1]` is not algebraic over `ℚ[X]`. -/
theorem not_isAlgebraic_golyshevCompanion_centralBinomSq :
    ¬ IsAlgebraic ℚ[X] (golyshevCompanion ![2, 2, 0] ![1, 1, 1, 1]) := by
  intro halg
  have hlog : IsAlgebraic ℚ[X]
      (PowerSeries.X * PowerSeries.logDeriv (golyshevCompanion ![2, 2, 0] ![1, 1, 1, 1])) :=
    PowerSeries.isAlgebraic_X_mul_logDeriv_of_isAlgebraic halg
      (constantCoeff_golyshevCompanion _ _)
  rw [X_mul_logDeriv_golyshevCompanion] at hlog
  have h1 : IsAlgebraic ℚ[X] (1 : PowerSeries ℚ) := by
    simpa using isAlgebraic_algebraMap (R := ℚ[X]) (A := ℚ⟦X⟧) (1 : ℚ[X])
  have hseries : IsAlgebraic ℚ[X] (series ![2, 2, 0] ![1, 1, 1, 1]) := by
    simpa using PowerSeries.isAlgebraic_add_of_isAlgebraic hlog h1
  exact not_isAlgebraic_series_centralBinomSq hseries

/-! #### Joint-hypothesis non-vacuity and exact-arity (`κ = ℓ + 1`) sharpness checks -/

-- Joint-hypothesis non-vacuity (rank 1): `(![2], ![1, 1])` satisfies all four hypotheses of
-- `isAlgebraic_series_of_pos_of_isBalanced_of_isIntegral` and is unconditionally algebraic.
example : (∀ i : Fin 1, 0 < (![2] : Fin 1 → ℕ) i) ∧
    (∀ j : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) j) ∧
    IsBalanced ![2] ![1, 1] ∧ IsIntegral ![2] ![1, 1] ∧
    IsAlgebraic ℚ[X] (series ![2] ![1, 1]) :=
  ⟨by decide, by decide, isBalanced_binomial (a := 2) (b := 1) (by omega),
    isIntegral_binomial (a := 2) (b := 1) (by omega), isAlgebraic_series_centralBinom⟩

-- Joint-hypothesis non-vacuity (rank 2, sporadic): `(![6, 1], ![3, 2, 2])` satisfies all four
-- hypotheses of `isAlgebraic_series_of_pos_of_isBalanced_of_isIntegral`.
example : (∀ i : Fin 2, 0 < (![6, 1] : Fin 2 → ℕ) i) ∧
    (∀ j : Fin 3, 0 < (![3, 2, 2] : Fin 3 → ℕ) j) ∧
    IsBalanced ![6, 1] ![3, 2, 2] ∧ IsIntegral ![6, 1] ![3, 2, 2] :=
  ⟨by decide, by decide, isBalanced_brv_six, isIntegral_brv_six⟩

-- Exact-arity (`κ = ℓ + 1`) sharpness of `hb`: `(![3], ![1, 1])` is strictly positive and
-- integral, yet unbalanced and transcendental over `ℚ[X]`.
example : (∀ i : Fin 1, 0 < (![3] : Fin 1 → ℕ) i) ∧
    (∀ j : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) j) ∧
    IsIntegral ![3] ![1, 1] ∧ ¬ IsBalanced ![3] ![1, 1] ∧
    ¬ IsAlgebraic ℚ[X] (series ![3] ![1, 1]) := by
  have hint : IsIntegral ![3] ![1, 1] := (isIntegral_iff _ _).mpr fun n ↦ by
    rw [prodFactorial_def, prodFactorial_def, Fin.prod_univ_one, Fin.prod_univ_two]
    change (1 * n)! * (1 * n)! ∣ (3 * n)!
    rw [one_mul]
    have hpow : (n !) ^ 3 ∣ (3 * n)! := factorial_pow_dvd_factorial_mul 3 n
    have hsq : n ! * n ! ∣ (n !) ^ 3 := ⟨n !, by ring⟩
    exact hsq.trans hpow
  have hnb : ¬ IsBalanced ![3] ![1, 1] := by
    rw [isBalanced_iff]
    decide
  exact ⟨by decide, by decide, hint, hnb, fun h ↦ hnb (isBalanced_of_isAlgebraic_series h)⟩

-- Exact-arity (`κ = ℓ + 1`) sharpness of `hi`: `(![3, 3], ![4, 1, 1])` is strictly positive and
-- balanced, yet non-integral (`24 ∤ 36` at `n = 1`) and transcendental over `ℚ[X]`.
example : (∀ i : Fin 2, 0 < (![3, 3] : Fin 2 → ℕ) i) ∧
    (∀ j : Fin 3, 0 < (![4, 1, 1] : Fin 3 → ℕ) j) ∧
    IsBalanced ![3, 3] ![4, 1, 1] ∧ ¬ IsIntegral ![3, 3] ![4, 1, 1] ∧
    ¬ IsAlgebraic ℚ[X] (series ![3, 3] ![4, 1, 1]) := by
  have hbal : IsBalanced ![3, 3] ![4, 1, 1] := by
    rw [isBalanced_iff]
    decide
  have hni : ¬ IsIntegral ![3, 3] ![4, 1, 1] := by
    intro hi
    have h1 := (isIntegral_iff _ _).mp hi 1
    rw [prodFactorial_def, prodFactorial_def] at h1
    revert h1
    decide
  exact ⟨by decide, by decide, hbal, hni, fun h ↦ hni (isIntegral_of_isAlgebraic_series h)⟩

-- Exact-arity (`κ = ℓ + 1`) sharpness of `hc`: `(![2, 2, 0], ![1, 1, 1, 1])` satisfies `hd`,
-- `hb`, and `hi`, fails `hc`, and is transcendental over `ℚ[X]`.
example : (∀ j : Fin 4, 0 < (![1, 1, 1, 1] : Fin 4 → ℕ) j) ∧
    IsBalanced ![2, 2, 0] ![1, 1, 1, 1] ∧ IsIntegral ![2, 2, 0] ![1, 1, 1, 1] ∧
    ¬ (∀ i : Fin 3, 0 < (![2, 2, 0] : Fin 3 → ℕ) i) ∧
    ¬ IsAlgebraic ℚ[X] (series ![2, 2, 0] ![1, 1, 1, 1]) :=
  ⟨by decide, isBalanced_centralBinomSq, isIntegral_centralBinomSq, by decide,
    not_isAlgebraic_series_centralBinomSq⟩

end Witnesses

/-! ### 3. Rodriguez-Villegas–Beukers–Heckman Algebraicity Theorem -/

/-- **Rodriguez-Villegas–Beukers–Heckman algebraicity theorem**: if `c : Fin ℓ → ℕ` and
`d : Fin (ℓ + 1) → ℕ` have strictly positive entries (`∀ i, 0 < c i` and `∀ j, 0 < d j`) and
`(c, d)` is balanced (`∑ i, c i = ∑ j, d j`) and integral
(`∀ n, prodFactorial d n ∣ prodFactorial c n`), then the factorial ratio generating series
`series c d = ∑ n, (∏ i, (c i * n)!) / (∏ j, (d j * n)!) X^n ∈ ℚ⟦X⟧` is algebraic over `ℚ[X]`.

When `ℓ = 0`, `hd` and `hb` are incompatible (`0 = d 0 > 0`), so the statement holds vacuously.
When `hd` is relaxed to allow zero denominator entries while keeping `hc`, `hb`, and `hi`,
algebraicity still follows via `isAlgebraic_series_of_pos_left` and the zero-excess reduction
`isAlgebraic_series_of_card_pos_le_card_pos`.

References:
* F. Beukers and G. Heckman, *Monodromy for the hypergeometric function ${}_n F_{n-1}$*,
  Invent. Math. 95 (1989), no. 2, 325–354, Theorem 4.8 (DOI: 10.1007/BF01393900).
* J. W. Bober, *Factorial ratios, hypergeometric series, and a family of step functions*,
  J. Lond. Math. Soc. (2) 79 (2009), no. 2, 422–444, Theorem 1.1 (DOI: 10.1112/jlms/jdn078).
* F. Rodriguez-Villegas, *Integral ratios of factorials and algebraic hypergeometric functions*,
  Oberwolfach Reports 2 (2005), 1814–1816, Theorem 1. -/
theorem isAlgebraic_series_of_pos_of_isBalanced_of_isIntegral {ℓ : ℕ}
    {c : Fin ℓ → ℕ} {d : Fin (ℓ + 1) → ℕ}
    (hc : ∀ i, 0 < c i) (hd : ∀ j, 0 < d j)
    (hb : IsBalanced c d) (hi : IsIntegral c d) :
    IsAlgebraic ℚ[X] (series c d) := by
  have hlandau := landauStep_nonneg_of_isBalanced_of_isIntegral hb hi
  obtain ⟨D, C, hC, hseries⟩ :=
    PaperLib.Hypergeometric.exists_interlacingPair_of_landauStep_nonneg hc hd hb hlandau
  rw [hseries]
  exact PowerSeries.isAlgebraic_rescale_of_ne_zero (ne_of_gt hC)
    (PaperLib.Hypergeometric.isAlgebraic_hypergeomSeries D)

/-! ### 4. Two-way characterization and concrete algebraic families -/

section Corollaries

private lemma prodFactorial_filter_pos {ℓ : ℕ} (c : Fin ℓ → ℕ) (n : ℕ) :
    let e : Fin (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card ≃
        { i : Fin ℓ // i ∈ Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i } :=
      (Finset.equivFin _).symm
    prodFactorial (fun k ↦ c (e k).1) n = prodFactorial c n := by
  intro e
  rw [prodFactorial_def, prodFactorial_def]
  have h1 : ∏ k : Fin (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card, (c (e k).1 * n)! =
      ∏ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ 0 < c i), (c i * n)! := by
    rw [Equiv.prod_comp e (fun x ↦ (c x.1 * n)!)]
    exact Finset.prod_coe_sort (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i) (fun i ↦ (c i * n)!)
  rw [h1]
  refine Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  have hci0 : c i = 0 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    omega
  simp [hci0]

private lemma sum_filter_pos {ℓ : ℕ} (c : Fin ℓ → ℕ) :
    let e : Fin (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card ≃
        { i : Fin ℓ // i ∈ Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i } :=
      (Finset.equivFin _).symm
    ∑ k, c (e k).1 = ∑ i : Fin ℓ, c i := by
  intro e
  have h1 : ∑ k : Fin (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card, c (e k).1 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ 0 < c i), c i := by
    rw [Equiv.sum_comp e (fun x ↦ c x.1)]
    exact Finset.sum_coe_sort (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i) c
  rw [h1]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
  omega

/-- Sufficient condition for algebraicity of a factorial ratio series under the positive-entry
count bound `#{j | d j > 0} ≤ #{i | c i > 0} + 1`: every balanced integral pair `(c, d)` satisfying
this count bound has `series c d` algebraic over `ℚ[X]`. -/
theorem isAlgebraic_series_of_card_pos_le {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hcard : (Finset.univ.filter fun j : Fin κ ↦ 0 < d j).card ≤
      (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card + 1)
    (hb : IsBalanced c d) (hi : IsIntegral c d) :
    IsAlgebraic ℚ[X] (series c d) := by
  rcases Nat.lt_or_eq_of_le hcard with hlt | heq
  · exact isAlgebraic_series_of_card_pos_le_card_pos hb hi (Nat.lt_succ_iff.mp hlt)
  · let ℓp := (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card
    let κp := (Finset.univ.filter fun j : Fin κ ↦ 0 < d j).card
    let ec : Fin ℓp ≃ { i : Fin ℓ // i ∈ Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i } :=
      (Finset.equivFin _).symm
    let ed : Fin κp ≃ { j : Fin κ // j ∈ Finset.univ.filter fun j : Fin κ ↦ 0 < d j } :=
      (Finset.equivFin _).symm
    let cp : Fin ℓp → ℕ := fun k ↦ c (ec k).1
    let dp : Fin (ℓp + 1) → ℕ := fun k ↦ d (ed (Fin.cast heq.symm k)).1
    have hprod_c : ∀ n, prodFactorial cp n = prodFactorial c n := prodFactorial_filter_pos c
    have hprod_d : ∀ n, prodFactorial dp n = prodFactorial d n := fun n ↦ by
      rw [prodFactorial_def]
      exact (Equiv.prod_comp (finCongr heq.symm) (fun k ↦ (d (ed k).1 * n)!)).trans
        ((prodFactorial_def _ n).symm.trans (prodFactorial_filter_pos d n))
    have hsum_d : ∑ k : Fin (ℓp + 1), dp k = ∑ j : Fin κ, d j :=
      (Equiv.sum_comp (finCongr heq.symm) (fun k ↦ d (ed k).1)).trans (sum_filter_pos d)
    have hbp : IsBalanced cp dp := by
      rw [isBalanced_iff, sum_filter_pos c, hsum_d]
      exact (isBalanced_iff c d).mp hb
    have hip : IsIntegral cp dp := (isIntegral_iff _ _).mpr fun n ↦ by
      rw [hprod_c n, hprod_d n]
      exact (isIntegral_iff c d).mp hi n
    have hseries_eq : series cp dp = series c d := by
      ext n; rw [coeff_series, coeff_series, term_def, term_def, hprod_c n, hprod_d n]
    rw [← hseries_eq]
    exact isAlgebraic_series_of_pos_of_isBalanced_of_isIntegral
      (fun k ↦ (Finset.mem_filter.mp (ec k).2).2)
      (fun k ↦ (Finset.mem_filter.mp (ed _).2).2) hbp hip

/-- **Two-way Rodriguez-Villegas algebraicity characterization**: whenever
`#{j | d j > 0} ≤ #{i | c i > 0} + 1`, the factorial ratio generating series `series c d` is
algebraic over `ℚ[X]` if and only if `(c, d)` is balanced and integral. -/
theorem isAlgebraic_series_iff_of_card_pos_le {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hcard : (Finset.univ.filter fun j : Fin κ ↦ 0 < d j).card ≤
      (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card + 1) :
    IsAlgebraic ℚ[X] (series c d) ↔ IsBalanced c d ∧ IsIntegral c d :=
  ⟨fun h ↦ ⟨isBalanced_of_isAlgebraic_series h, isIntegral_of_isAlgebraic_series h⟩,
    fun ⟨hb, hi⟩ ↦ isAlgebraic_series_of_card_pos_le hcard hb hi⟩

/-- Special case of `isAlgebraic_series_of_card_pos_le` when `κ = ℓ + 1` and all numerator
entries `c i` are strictly positive (allowing some denominator entries `d j` to vanish). -/
theorem isAlgebraic_series_of_pos_left {ℓ : ℕ} {c : Fin ℓ → ℕ} {d : Fin (ℓ + 1) → ℕ}
    (hc : ∀ i, 0 < c i) (hb : IsBalanced c d) (hi : IsIntegral c d) :
    IsAlgebraic ℚ[X] (series c d) := by
  refine isAlgebraic_series_of_card_pos_le ?_ hb hi
  have hc_card : (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card = ℓ := by
    rw [Finset.filter_true_of_mem fun i _ ↦ hc i, Finset.card_univ, Fintype.card_fin]
  rw [hc_card]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Algebraicity of all binomial factorial ratio generating series
`∑ ((a * n).choose (b * n)) X^n` for `b ≤ a`. -/
theorem isAlgebraic_series_binomial {a b : ℕ} (hab : b ≤ a) :
    IsAlgebraic ℚ[X] (series ![a] ![b, a - b]) := by
  by_cases ha : a = 0
  · subst ha
    have hb0 : b = 0 := Nat.eq_zero_of_le_zero hab
    subst hb0
    exact isAlgebraic_series_of_card_pos_le (by decide) (isBalanced_binomial le_rfl)
      (isIntegral_binomial le_rfl)
  · exact isAlgebraic_series_of_pos_left
      (fun i ↦ by fin_cases i; exact Nat.pos_of_ne_zero ha)
      (isBalanced_binomial hab) (isIntegral_binomial hab)

/-- Algebraicity of the sporadic Bober–Rodriguez-Villegas generating series for
`(6, 1) / (3, 2, 2)`. -/
theorem isAlgebraic_series_brv_six : IsAlgebraic ℚ[X] (series ![6, 1] ![3, 2, 2]) :=
  isAlgebraic_series_of_pos_of_isBalanced_of_isIntegral (by decide) (by decide)
    isBalanced_brv_six isIntegral_brv_six

/-- Algebraicity of the sporadic Bober–Rodriguez-Villegas generating series for
`(10, 1) / (5, 4, 2)`. -/
theorem isAlgebraic_series_brv_ten : IsAlgebraic ℚ[X] (series ![10, 1] ![5, 4, 2]) :=
  isAlgebraic_series_of_pos_of_isBalanced_of_isIntegral (by decide) (by decide)
    isBalanced_brv_ten isIntegral_brv_ten

/-- Algebraicity of the sporadic Bober–Rodriguez-Villegas generating series for
`(30, 1) / (15, 10, 6)`. -/
theorem isAlgebraic_series_brv_thirty : IsAlgebraic ℚ[X] (series ![30, 1] ![15, 10, 6]) :=
  isAlgebraic_series_of_pos_of_isBalanced_of_isIntegral (by decide) (by decide)
    isBalanced_brv_thirty isIntegral_brv_thirty

end Corollaries

end PaperLib.FactorialRatio
