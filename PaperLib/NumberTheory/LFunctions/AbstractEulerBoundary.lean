module

public import PaperLib.NumberTheory.LFunctions.TrigonometricKernelIdentity
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import TauCeti.Analysis.Contour.Residue.SimplePole

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Boundary Non-Vanishing for Unitary Matrix and Nonnegative Self-Rankin Euler Products

This module develops the axiomatic Mertens–Hadamard–de la Vallée Poussin boundary multiplicity and
non-vanishing theory on the vertical line $\mathrm{Re}(s) = 1$ for arbitrary-rank unitary matrix
Euler products and Dirichlet series with nonnegative logarithmic-derivative coefficients.

## Mathematical overview

1. **Matrix Euler logarithmic-derivative coefficients and convergence**: for any finite index type
   $\iota$ of rank $d = |\iota| \ge 1$ and prime-indexed Satake family $A : \mathbb{N} \to
   M_\iota(\mathbb{C})$, defines $\Lambda_A(n) = \Lambda(n)\,\mathrm{Tr}(A_{p(n)}^{e(n)})$ and its
   real self-Rankin counterpart $c_{A \times \overline{A}}(n) = \Lambda(n)\,
   \|\mathrm{Tr}(A_{p(n)}^{e(n)})\|^2 \ge 0$, identifies $\Lambda_{p \mapsto A_p \otimes
   \overline{A_p}}$ with $c_{A \times \overline{A}}$, and proves unconditional $L$-series
   summability on $\mathrm{Re}(s) > 1$ whenever $U_p^* U_p = I_\iota$ at every prime $p$.
2. **Real `3-4-1` Dirichlet-series positivity**: proves vertical-shift summability transfer, the
   exact termwise expansion $3\,\mathrm{Re}\,F_c(\sigma) + 4\,\mathrm{Re}\,F_c(\sigma + it) +
   \mathrm{Re}\,F_c(\sigma + 2it) = \sum_{n=0}^\infty c(n)\,n^{-\sigma}\,K(t\log n)$, global
   nonnegativity on $\mathrm{Re}(s) > 1$, and its specialization to higher-rank unitary self-Rankin
   Euler products.
3. **Meromorphic order bridge and boundary multiplicity inequalities**: proves that if $L$ is
   meromorphic at $s_0$ of integer order $k$, then $(s - s_0)(L'/L)(s) \to k$ near $s_0$,
   $\mathrm{Res}_{s = s_0}(L'/L) = k$, and $(\sigma - 1)(-\mathrm{Re}(L'/L)(\sigma + i\tau)) \to -k$
   as $\sigma \to 1^+$. Deduces pole nonnegativity $m_0 \ge 0$, non-vanishing $L(1) \ne 0$,
   the Mertens–Hadamard multiplicity bound $3 m_0 - 4 z_1 - z_2 \ge 0$, boundary non-vanishing
   $L(1 + it) \ne 0$ for at-most-simple-pole $L$-functions and unitary self-Rankin Euler products, a
   quantitative de la Vallée Poussin zero-free width bound, and a sharp double-pole zeta-quotient
   counterexample showing $m_0 \le 1$ cannot be relaxed to $m_0 = 2$.

## Main declarations

- `NumberTheory.LFunctions.eulerLogDerivCoeff`, `NumberTheory.LFunctions.selfRankinEulerCoeff`,
  `NumberTheory.LFunctions.eulerLogDerivCoeff_selfRankinKronecker`,
  `NumberTheory.LFunctions.lseriesSummable_eulerLogDerivCoeff_of_unitary`,
  `NumberTheory.LFunctions.lseriesSummable_selfRankinEulerCoeff_of_unitary`.
- `NumberTheory.LFunctions.threeFourOneRe`, `NumberTheory.LFunctions.mertensDirichletTerm`,
  `NumberTheory.LFunctions.threeFourOneRe_lseries_eq_tsum`,
  `NumberTheory.LFunctions.threeFourOneRe_lseries_nonneg`,
  `NumberTheory.LFunctions.threeFourOneRe_selfRankinEuler_nonneg`.
- `NumberTheory.LFunctions.tendsto_sub_mul_logDeriv_of_meromorphicOrderAt_eq_int`,
  `NumberTheory.LFunctions.residue_logDeriv_of_meromorphicOrderAt_eq_int`,
  `NumberTheory.LFunctions.tendsto_sub_one_mul_neg_re_logDeriv_nhdsGT`.
- `NumberTheory.LFunctions.pole_order_at_one_nonneg`,
  `NumberTheory.LFunctions.ne_zero_at_one_of_analyticAt`,
  `NumberTheory.LFunctions.three_mul_pole_sub_four_zero_sub_zero_nonneg`,
  `NumberTheory.LFunctions.boundary_ne_zero_of_at_most_simple_pole`,
  `NumberTheory.LFunctions.boundary_ne_zero_of_unitary_selfRankin`.
- `NumberTheory.LFunctions.deLaValleePoussin_zero_free_width`,
  `NumberTheory.LFunctions.doublePoleZetaQuotient`,
  `NumberTheory.LFunctions.doublePoleZetaQuotient_pole_at_one`,
  `NumberTheory.LFunctions.doublePoleZetaQuotient_halfplane_logDeriv`,
  `NumberTheory.LFunctions.doublePoleZetaQuotient_sharpness`.
-/

@[expose] public section

open Filter Set
open Real (log)
open scoped ComplexConjugate Kronecker Matrix Topology

namespace NumberTheory.LFunctions

/-! ### 1. Matrix Euler Logarithmic-Derivative Coefficients and Convergence -/

/-- The logarithmic-derivative Dirichlet coefficient `Λ_A(n) = Λ(n) * Tr(A_{minFac n} ^ e(n))`
attached to a prime-indexed family of local Satake matrices `A : ℕ → Matrix ι ι ℂ`. -/
noncomputable def eulerLogDerivCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ → Matrix ι ι ℂ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) *
    Matrix.trace (A n.minFac ^ (n.factorization n.minFac))

/-- At a prime power `p ^ k` (`p` prime, `k ≠ 0`), `eulerLogDerivCoeff A (p ^ k)` evaluates to
`(log p) * Tr(A p ^ k)`. -/
theorem eulerLogDerivCoeff_prime_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ → Matrix ι ι ℂ) {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    eulerLogDerivCoeff A (p ^ k) = (log (p : ℝ) : ℂ) * Matrix.trace (A p ^ k) := by
  dsimp only [eulerLogDerivCoeff]
  have hmin : (p ^ k).minFac = p := (Nat.pow_minFac hk).trans hp.minFac_eq
  have hfac : (p ^ k).factorization p = k := by
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp,
    hmin, hfac]

/-- Off prime powers (`¬ IsPrimePow n`), `eulerLogDerivCoeff A n = 0`. -/
theorem eulerLogDerivCoeff_of_not_isPrimePow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ → Matrix ι ι ℂ) {n : ℕ} (hn : ¬IsPrimePow n) :
    eulerLogDerivCoeff A n = 0 := by
  dsimp only [eulerLogDerivCoeff]
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn, Complex.ofReal_zero, zero_mul]

/-- The real self-Rankin Euler logarithmic-derivative coefficient
`c_{A × A̅}(n) = Λ(n) * ‖Tr(A_{minFac n} ^ e(n))‖ ^ 2`. -/
noncomputable def selfRankinEulerCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ → Matrix ι ι ℂ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * ‖Matrix.trace (A n.minFac ^ (n.factorization n.minFac))‖ ^ 2

/-- **Kronecker bridge**: the Euler logarithmic-derivative coefficient of the self-Rankin Kronecker
family `p ↦ A p ⊗ₖ (A p).map conj` equals `(selfRankinEulerCoeff A n : ℂ)`. -/
@[scoped simp]
theorem eulerLogDerivCoeff_selfRankinKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ → Matrix ι ι ℂ) (n : ℕ) :
    eulerLogDerivCoeff (fun p ↦ selfRankinKronecker (A p)) n =
      (selfRankinEulerCoeff A n : ℂ) := by
  dsimp only [eulerLogDerivCoeff, selfRankinEulerCoeff]
  rw [trace_selfRankinKronecker_pow_eq_norm_sq, Complex.ofReal_mul]

/-- Nonnegativity `0 ≤ selfRankinEulerCoeff A n` for all `n : ℕ` and any local matrix family `A`. -/
theorem selfRankinEulerCoeff_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ → Matrix ι ι ℂ) (n : ℕ) :
    0 ≤ selfRankinEulerCoeff A n := by
  dsimp only [selfRankinEulerCoeff]
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)

private lemma norm_eulerLogDerivCoeff_le_card_mul_vonMangoldt {ι : Type*} [Fintype ι]
    [DecidableEq ι] {U : ℕ → Matrix ι ι ℂ} (hU : ∀ p : ℕ, p.Prime → (U p)ᴴ * U p = 1) (n : ℕ) :
    ‖eulerLogDerivCoeff U n‖ ≤ (Fintype.card ι : ℝ) * ArithmeticFunction.vonMangoldt n := by
  by_cases hpp : IsPrimePow n
  · have hmin_prime : n.minFac.Prime := Nat.minFac_prime hpp.ne_one
    have htr : ‖Matrix.trace (U n.minFac ^ (n.factorization n.minFac))‖ ≤ Fintype.card ι :=
      norm_trace_pow_le_card_of_unitary (hU n.minFac hmin_prime) (n.factorization n.minFac)
    dsimp only [eulerLogDerivCoeff]
    rw [norm_mul, Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_comm]
    exact mul_le_mul_of_nonneg_right htr ArithmeticFunction.vonMangoldt_nonneg
  · rw [eulerLogDerivCoeff_of_not_isPrimePow U hpp,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, norm_zero, mul_zero]

/-- For any family of local unitary matrices `U_p` (`(U p)ᴴ * U p = 1` for every prime `p`),
`selfRankinEulerCoeff U n ≤ (card ι) ^ 2 * Λ(n)` for every `n : ℕ`. -/
theorem selfRankinEulerCoeff_le_card_sq_mul_vonMangoldt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : ℕ → Matrix ι ι ℂ} (hU : ∀ p : ℕ, p.Prime → (U p)ᴴ * U p = 1) (n : ℕ) :
    selfRankinEulerCoeff U n ≤ (Fintype.card ι : ℝ) ^ 2 * ArithmeticFunction.vonMangoldt n := by
  by_cases hpp : IsPrimePow n
  · have hmin_prime : n.minFac.Prime := Nat.minFac_prime hpp.ne_one
    have htr : ‖Matrix.trace (U n.minFac ^ (n.factorization n.minFac))‖ ≤ Fintype.card ι :=
      norm_trace_pow_le_card_of_unitary (hU n.minFac hmin_prime) (n.factorization n.minFac)
    have hsq : ‖Matrix.trace (U n.minFac ^ (n.factorization n.minFac))‖ ^ 2 ≤
        (Fintype.card ι : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htr 2
    dsimp only [selfRankinEulerCoeff]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hsq ArithmeticFunction.vonMangoldt_nonneg
  · dsimp only [selfRankinEulerCoeff]
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, zero_mul, mul_zero]

/-- **Absolute convergence of unitary Euler logarithmic derivatives**: if `(U p)ᴴ * U p = 1` for
all primes `p`, then `LSeriesSummable (eulerLogDerivCoeff U) s` holds on `1 < s.re`. -/
theorem lseriesSummable_eulerLogDerivCoeff_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : ℕ → Matrix ι ι ℂ} (hU : ∀ p : ℕ, p.Prime → (U p)ᴴ * U p = 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (eulerLogDerivCoeff U) s := by
  have hvm : Summable (fun n : ℕ ↦
      (Fintype.card ι : ℝ) * ‖LSeries.term (fun k : ℕ ↦ (ArithmeticFunction.vonMangoldt k : ℂ))
        s n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm.mul_left (Fintype.card ι : ℝ)
  refine Summable.of_norm (hvm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, norm_zero, mul_zero, le_refl]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
      Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (norm_eulerLogDerivCoeff_le_card_mul_vonMangoldt hU n)
      (norm_nonneg _)

/-- **Absolute convergence of unitary self-Rankin logarithmic derivatives**: if `(U p)ᴴ * U p = 1`
for all primes `p`, then `LSeriesSummable (fun n ↦ (selfRankinEulerCoeff U n : ℂ)) s` holds on
`1 < s.re`. -/
theorem lseriesSummable_selfRankinEulerCoeff_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : ℕ → Matrix ι ι ℂ} (hU : ∀ p : ℕ, p.Prime → (U p)ᴴ * U p = 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (selfRankinEulerCoeff U n : ℂ)) s := by
  have hunit_kron : ∀ p : ℕ, p.Prime →
      (selfRankinKronecker (U p))ᴴ * selfRankinKronecker (U p) = 1 :=
    fun p hp ↦ selfRankinKronecker_conjTranspose_mul_self (hU p hp)
  have hsumm := lseriesSummable_eulerLogDerivCoeff_of_unitary hunit_kron hs
  exact hsumm.congr fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [LSeries.term_zero]
    · simp only [LSeries.term_of_ne_zero hn, eulerLogDerivCoeff_selfRankinKronecker]

/-! ### 2. The Real `3-4-1` Dirichlet-Series Inequality on `Re(s) > 1` -/

/-- The real `3-4-1` vertical combination
`3 * Re F(σ) + 4 * Re F(σ + i t) + Re F(σ + 2 i t)`. -/
def threeFourOneRe (F : ℂ → ℂ) (σ t : ℝ) : ℝ :=
  3 * (F (σ : ℂ)).re + 4 * (F ((σ : ℂ) + (t : ℂ) * Complex.I)).re +
    (F ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re

/-- The `n`-th Mertens–Hadamard Dirichlet summand: `0` at `n = 0`, and
`c n * n ^ (-σ) * mertensKernel (t * log n)` for `n ≥ 1`. -/
noncomputable def mertensDirichletTerm (c : ℕ → ℝ) (σ t : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else c n * (n : ℝ) ^ (-σ) * mertensKernel (t * Real.log (n : ℝ))

/-- Vertical-shift invariance of `LSeriesSummable` for real Dirichlet coefficients `c : ℕ → ℝ`. -/
theorem lseriesSummable_ofReal_vertical_shift {c : ℕ → ℝ} {σ : ℝ}
    (hsumm : LSeriesSummable (fun n ↦ (c n : ℂ)) (σ : ℂ)) (y : ℝ) :
    LSeriesSummable (fun n ↦ (c n : ℂ)) ((σ : ℂ) + (y : ℂ) * Complex.I) := by
  refine Summable.of_norm (hsumm.norm.congr fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, norm_zero]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    have hre : ((σ : ℂ) + (y : ℂ) * Complex.I).re = (σ : ℂ).re := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    rw [hre]

private lemma re_lseries_term_ofReal_vertical_shift (c : ℕ → ℝ) (σ y : ℝ) (n : ℕ) :
    (LSeries.term (fun k ↦ (c k : ℂ)) ((σ : ℂ) + (y : ℂ) * Complex.I) n).re =
      if n = 0 then 0
      else c n * (n : ℝ) ^ (-σ) *
        (Complex.exp (-(Complex.I * ((y * Real.log (n : ℝ) : ℝ) : ℂ)))).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, Complex.zero_re, ↓reduceIte]
  · simp only [hn, ↓reduceIte]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
    have hexp_split : -((σ : ℂ) + (y : ℂ) * Complex.I) =
        ((-σ : ℝ) : ℂ) + (-(Complex.I * (y : ℂ))) := by
      push_cast
      ring
    rw [hexp_split, Complex.cpow_add _ _ hn_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow hn_pos.le]
    have him_pow : (((n : ℝ) : ℂ)) ^ (-(Complex.I * (y : ℂ))) =
        Complex.exp (-(Complex.I * ((y * Real.log (n : ℝ) : ℝ) : ℂ))) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
        ← Complex.ofReal_log hn_pos.le]
      congr 1
      push_cast
      ring
    rw [him_pow, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]

/-- **Exact Mertens–Hadamard `LSeries` expansion**: for any `c : ℕ → ℝ` summable at `σ : ℝ` and
any `t : ℝ`, `threeFourOneRe (LSeries c) σ t = ∑' n, mertensDirichletTerm c σ t n`. -/
theorem threeFourOneRe_lseries_eq_tsum {c : ℕ → ℝ} {σ : ℝ}
    (hsumm : LSeriesSummable (fun n ↦ (c n : ℂ)) (σ : ℂ)) (t : ℝ) :
    threeFourOneRe (LSeries (fun n ↦ (c n : ℂ))) σ t =
      ∑' n : ℕ, mertensDirichletTerm c σ t n := by
  have hs1 : LSeriesSummable (fun n ↦ (c n : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) :=
    lseriesSummable_ofReal_vertical_shift hsumm t
  have hs2 : LSeriesSummable (fun n ↦ (c n : ℂ)) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) :=
    lseriesSummable_ofReal_vertical_shift hsumm (2 * t)
  have hre0 : Summable (fun n : ℕ ↦ (LSeries.term (fun k ↦ (c k : ℂ)) (σ : ℂ) n).re) :=
    Complex.reCLM.summable hsumm
  have hre1 : Summable (fun n : ℕ ↦
      (LSeries.term (fun k ↦ (c k : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) n).re) :=
    Complex.reCLM.summable hs1
  have hre2 : Summable (fun n : ℕ ↦
      (LSeries.term (fun k ↦ (c k : ℂ)) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re) :=
    Complex.reCLM.summable hs2
  dsimp only [threeFourOneRe]
  rw [LSeries, LSeries, LSeries, Complex.re_tsum hsumm, Complex.re_tsum hs1,
    Complex.re_tsum hs2, ← tsum_mul_left, ← tsum_mul_left,
    ← (hre0.mul_left 3).tsum_add (hre1.mul_left 4),
    ← ((hre0.mul_left 3).add (hre1.mul_left 4)).tsum_add hre2]
  refine tsum_congr fun n ↦ ?_
  have h0_term : (LSeries.term (fun k ↦ (c k : ℂ)) (σ : ℂ) n).re =
      (LSeries.term (fun k ↦ (c k : ℂ)) ((σ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) n).re := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
  rw [h0_term, re_lseries_term_ofReal_vertical_shift c σ 0 n,
    re_lseries_term_ofReal_vertical_shift c σ t n,
    re_lseries_term_ofReal_vertical_shift c σ (2 * t) n]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [↓reduceIte, mertensDirichletTerm, mul_zero, add_zero]
  · simp only [hn, ↓reduceIte, mertensDirichletTerm, zero_mul, Complex.ofReal_zero, mul_zero,
      neg_zero, Complex.exp_zero, Complex.one_re, mul_one]
    have h2 : -(Complex.I * (((2 * t) * Real.log (n : ℝ) : ℝ) : ℂ)) =
        -(2 * Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [h2, ← re_exp_neg_mul_I_three_four_one_eq (t * Real.log (n : ℝ))]
    simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.im_ofNat, zero_mul,
      sub_zero]
    ring

/-- **`3-4-1` positivity for nonnegative `LSeries`**: if `0 ≤ c n` for all `n ≠ 0` and `LSeries c`
is summable at `σ : ℝ`, then `0 ≤ threeFourOneRe (LSeries c) σ t` for every `t : ℝ`. -/
theorem threeFourOneRe_lseries_nonneg {c : ℕ → ℝ} (hc : ∀ n : ℕ, n ≠ 0 → 0 ≤ c n) {σ : ℝ}
    (hsumm : LSeriesSummable (fun n ↦ (c n : ℂ)) (σ : ℂ)) (t : ℝ) :
    0 ≤ threeFourOneRe (LSeries (fun n ↦ (c n : ℂ))) σ t := by
  rw [threeFourOneRe_lseries_eq_tsum hsumm t]
  refine tsum_nonneg fun n ↦ ?_
  dsimp only [mertensDirichletTerm]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [↓reduceIte, le_refl]
  · simp only [hn, ↓reduceIte]
    exact mul_nonneg (mul_nonneg (hc n hn) (Real.rpow_nonneg (Nat.cast_nonneg n) (-σ)))
      (mertensKernel_nonneg (t * Real.log (n : ℝ)))

/-- Real-axis nonnegativity `0 ≤ (LSeries c σ).re` for nonnegative real Dirichlet series. -/
theorem re_lseries_real_nonneg {c : ℕ → ℝ} (hc : ∀ n : ℕ, n ≠ 0 → 0 ≤ c n) {σ : ℝ}
    (hsumm : LSeriesSummable (fun n ↦ (c n : ℂ)) (σ : ℂ)) :
    0 ≤ (LSeries (fun n ↦ (c n : ℂ)) (σ : ℂ)).re := by
  have h341 : 0 ≤ threeFourOneRe (LSeries (fun n ↦ (c n : ℂ))) σ 0 :=
    threeFourOneRe_lseries_nonneg hc hsumm 0
  dsimp only [threeFourOneRe] at h341
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at h341
  linarith

/-- **`3-4-1` positivity for arbitrary-rank unitary self-Rankin Euler products** on `1 < σ`. -/
theorem threeFourOneRe_selfRankinEuler_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : ℕ → Matrix ι ι ℂ} (hU : ∀ p : ℕ, p.Prime → (U p)ᴴ * U p = 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ threeFourOneRe (LSeries (fun n ↦ (selfRankinEulerCoeff U n : ℂ))) σ t := by
  have hsumm : LSeriesSummable (fun n ↦ (selfRankinEulerCoeff U n : ℂ)) (σ : ℂ) :=
    lseriesSummable_selfRankinEulerCoeff_of_unitary hU (by simpa using hσ)
  exact threeFourOneRe_lseries_nonneg (fun n _ ↦ selfRankinEulerCoeff_nonneg U n) hsumm t

/-! ### 3. Meromorphic Order Bridge and Boundary Multiplicity Inequalities -/

/-- **Logarithmic-derivative punctured limit from meromorphic order**: if `MeromorphicAt L s₀`
with finite integer order `meromorphicOrderAt L s₀ = k`, then `(s - s₀) * logDeriv L s → k` along
`𝓝[≠] s₀`. -/
theorem tendsto_sub_mul_logDeriv_of_meromorphicOrderAt_eq_int {L : ℂ → ℂ} {s₀ : ℂ} {k : ℤ}
    (hmero : MeromorphicAt L s₀) (hord : meromorphicOrderAt L s₀ = (k : WithTop ℤ)) :
    Filter.Tendsto (fun s : ℂ ↦ (s - s₀) * logDeriv L s) (𝓝[≠] s₀) (𝓝 (k : ℂ)) := by
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := (meromorphicOrderAt_eq_int_iff hmero).mp hord
  have hfg_mul : L =ᶠ[𝓝[≠] s₀] fun s : ℂ ↦ (s - s₀) ^ k * g s :=
    hfg.mono fun _ hs ↦ by simpa only [smul_eq_mul] using hs
  have hld_congr : logDeriv L =ᶠ[𝓝[≠] s₀] logDeriv (fun s : ℂ ↦ (s - s₀) ^ k * g s) :=
    logDeriv_congr_nhdsNE hfg_mul
  have hg_diff_ev : ∀ᶠ s : ℂ in 𝓝 s₀, DifferentiableAt ℂ g s :=
    hg_an.eventually_analyticAt.mono fun _ hs ↦ hs.differentiableAt
  have hg_ne_ev : ∀ᶠ s : ℂ in 𝓝 s₀, g s ≠ 0 :=
    hg_an.continuousAt.eventually_ne hg_ne
  have hdecomp : (fun s : ℂ ↦ (s - s₀) * logDeriv L s) =ᶠ[𝓝[≠] s₀]
      fun s : ℂ ↦ (k : ℂ) + (s - s₀) * logDeriv g s := by
    filter_upwards [hld_congr, self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds hg_diff_ev,
      eventually_nhdsWithin_of_eventually_nhds hg_ne_ev] with s hld hs_ne hgd hgn
    have hsub_ne : s - s₀ ≠ 0 := sub_ne_zero.mpr hs_ne
    have hzpow_ne : (s - s₀) ^ k ≠ 0 := zpow_ne_zero k hsub_ne
    have hsub_diff : DifferentiableAt ℂ (fun w : ℂ ↦ w - s₀) s :=
      differentiableAt_id.sub_const s₀
    have hzpow_diff : DifferentiableAt ℂ (fun w : ℂ ↦ (w - s₀) ^ k) s :=
      hsub_diff.zpow (Or.inl hsub_ne)
    rw [hld, logDeriv_fun_mul s hzpow_ne hgn hzpow_diff hgd, logDeriv_fun_zpow hsub_diff k]
    have hld_sub : logDeriv (fun w : ℂ ↦ w - s₀) s = 1 / (s - s₀) := by
      rw [logDeriv_apply, deriv_sub_const, deriv_id'']
    rw [hld_sub, mul_add]
    field_simp [hsub_ne]
  have hcont_ldg : ContinuousAt (logDeriv g) s₀ :=
    hg_an.deriv.continuousAt.div hg_an.continuousAt hg_ne
  have hsub_tend : Filter.Tendsto (fun s : ℂ ↦ s - s₀) (𝓝 s₀) (𝓝 0) := by
    simpa only [sub_self] using (continuous_sub_right s₀).tendsto s₀
  have hlim_nhds : Filter.Tendsto (fun s : ℂ ↦ (k : ℂ) + (s - s₀) * logDeriv g s)
      (𝓝 s₀) (𝓝 (k : ℂ)) := by
    simpa only [zero_mul, add_zero] using
      tendsto_const_nhds.add (hsub_tend.mul hcont_ldg.tendsto)
  exact (hlim_nhds.mono_left nhdsWithin_le_nhds).congr' hdecomp.symm

/-- **Residue of `logDeriv L` equals `meromorphicOrderAt L`**: when `MeromorphicAt L s₀` has
integer order `k`, `TauCeti.Contour.residue (logDeriv L) s₀ = k`. -/
theorem residue_logDeriv_of_meromorphicOrderAt_eq_int {L : ℂ → ℂ} {s₀ : ℂ} {k : ℤ}
    (hmero : MeromorphicAt L s₀) (hord : meromorphicOrderAt L s₀ = (k : WithTop ℤ)) :
    TauCeti.Contour.residue (logDeriv L) s₀ = (k : ℂ) :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero.logDeriv
    (tendsto_sub_mul_logDeriv_of_meromorphicOrderAt_eq_int hmero hord)

private lemma tendsto_horizontal_nhdsNE (τ : ℝ) :
    Filter.Tendsto (fun σ : ℝ ↦ (σ : ℂ) + (τ : ℂ) * Complex.I)
      (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 + (τ : ℂ) * Complex.I)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous (fun σ : ℝ ↦ (σ : ℂ) + (τ : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.add continuous_const
    have h1 : ((1 : ℝ) : ℂ) + (τ : ℂ) * Complex.I = 1 + (τ : ℂ) * Complex.I := by
      rw [Complex.ofReal_one]
    exact (h1 ▸ hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [mem_compl_singleton_iff]
    intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re] at hre
    exact (mem_Ioi.mp hσ).ne' hre

/-- **Horizontal boundary limit as `σ → 1⁺`**: if `MeromorphicAt L (1 + τ * I)` with integer order
`k`, then `(σ - 1) * (-(logDeriv L (σ + τ * I)).re) → -k` along `𝓝[>] 1`. -/
theorem tendsto_sub_one_mul_neg_re_logDeriv_nhdsGT {L : ℂ → ℂ} {τ : ℝ} {k : ℤ}
    (hmero : MeromorphicAt L (1 + (τ : ℂ) * Complex.I))
    (hord : meromorphicOrderAt L (1 + (τ : ℂ) * Complex.I) = (k : WithTop ℤ)) :
    Filter.Tendsto
      (fun σ : ℝ ↦ (σ - 1) * (-(logDeriv L ((σ : ℂ) + (τ : ℂ) * Complex.I)).re))
      (𝓝[>] 1) (𝓝 (-(k : ℝ))) := by
  have hcplx := (tendsto_sub_mul_logDeriv_of_meromorphicOrderAt_eq_int hmero hord).comp
    (tendsto_horizontal_nhdsNE τ)
  have hre_neg : (Complex.continuous_re.tendsto (-(k : ℂ))).comp hcplx.neg =
      Filter.Tendsto.comp (Complex.continuous_re.tendsto (-(k : ℂ))) hcplx.neg := rfl
  have htend := (Complex.continuous_re.tendsto (-(k : ℂ))).comp hcplx.neg
  have hval : (-(k : ℂ)).re = -(k : ℝ) := by
    simp only [Complex.neg_re, Complex.intCast_re]
  rw [hval] at htend
  refine htend.congr fun σ ↦ ?_
  dsimp only [Function.comp_apply]
  have hsub : ((σ : ℂ) + (τ : ℂ) * Complex.I) - (1 + (τ : ℂ) * Complex.I) =
      ((σ - 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsub, ← mul_neg, Complex.re_ofReal_mul, Complex.neg_re]

/-- Finiteness of boundary meromorphic order: if `L(s) ≠ 0` for all `1 < s.re`, then
`meromorphicOrderAt L (1 + τ * I) ≠ ⊤` for every `τ : ℝ`. -/
theorem meromorphicOrderAt_boundary_ne_top {L : ℂ → ℂ} (hL_ne : ∀ s : ℂ, 1 < s.re → L s ≠ 0)
    (τ : ℝ) :
    meromorphicOrderAt L (1 + (τ : ℂ) * Complex.I) ≠ ⊤ := by
  intro htop
  have hzero_ev : ∀ᶠ s : ℂ in 𝓝[≠] (1 + (τ : ℂ) * Complex.I), L s = 0 :=
    meromorphicOrderAt_eq_top_iff.mp htop
  have hzero_σ : ∀ᶠ σ : ℝ in 𝓝[>] 1, L ((σ : ℂ) + (τ : ℂ) * Complex.I) = 0 :=
    (tendsto_horizontal_nhdsNE τ).eventually hzero_ev
  have hcomb : ∀ᶠ σ : ℝ in 𝓝[>] 1,
      1 < σ ∧ L ((σ : ℂ) + (τ : ℂ) * Complex.I) = 0 :=
    eventually_mem_nhdsWithin.and hzero_σ
  obtain ⟨σ, hσ1, hL0⟩ := hcomb.exists
  have hs_re : 1 < ((σ : ℂ) + (τ : ℂ) * Complex.I).re := by
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] using hσ1
  exact hL_ne ((σ : ℂ) + (τ : ℂ) * Complex.I) hs_re hL0

/-- **Nonnegativity of the pole order at `s = 1`**: if `-logDeriv L σ = LSeries c σ` for `1 < σ`
with nonnegative summable coefficients `c` and `meromorphicOrderAt L 1 = -m₀`, then `0 ≤ m₀`. -/
theorem pole_order_at_one_nonneg {L : ℂ → ℂ} {c : ℕ → ℝ}
    (hc : ∀ n : ℕ, n ≠ 0 → 0 ≤ c n)
    (hsumm : ∀ σ : ℝ, 1 < σ → LSeriesSummable (fun n ↦ (c n : ℂ)) (σ : ℂ))
    (hlog : ∀ σ : ℝ, 1 < σ → -logDeriv L (σ : ℂ) = LSeries (fun n ↦ (c n : ℂ)) (σ : ℂ))
    (hmero : MeromorphicAt L 1) {m₀ : ℤ}
    (hord : meromorphicOrderAt L 1 = ((-m₀ : ℤ) : WithTop ℤ)) :
    0 ≤ m₀ := by
  have h1 : (1 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 1 := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
  have hmero0 : MeromorphicAt L (1 + ((0 : ℝ) : ℂ) * Complex.I) := by
    rwa [h1]
  have hord0 : meromorphicOrderAt L (1 + ((0 : ℝ) : ℂ) * Complex.I) =
      ((-m₀ : ℤ) : WithTop ℤ) := by
    rwa [h1]
  have htend := tendsto_sub_one_mul_neg_re_logDeriv_nhdsGT hmero0 hord0
  have hlim_val : -((-m₀ : ℤ) : ℝ) = (m₀ : ℝ) := by
    push_cast
    ring
  rw [hlim_val] at htend
  have hnn_ev : ∀ᶠ σ : ℝ in 𝓝[>] 1,
      0 ≤ (σ - 1) * (-(logDeriv L ((σ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).re) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ1 : 1 < σ := mem_Ioi.mp hσ
    have harg : (σ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = (σ : ℂ) := by
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
    rw [harg, ← Complex.neg_re, hlog σ hσ1]
    exact mul_nonneg (by linarith) (re_lseries_real_nonneg hc (hsumm σ hσ1))
  have hreal : (0 : ℝ) ≤ (m₀ : ℝ) := ge_of_tendsto htend hnn_ev
  exact_mod_cast hreal

/-- **Non-vanishing at `s = 1` under holomorphy**: if `-logDeriv L σ = LSeries c σ` for `1 < σ`
with `c n ≥ 0`, `L(s) ≠ 0` on `1 < s.re`, and `AnalyticAt ℂ L 1`, then `L 1 ≠ 0`. -/
theorem ne_zero_at_one_of_analyticAt {L : ℂ → ℂ} {c : ℕ → ℝ}
    (hc : ∀ n : ℕ, n ≠ 0 → 0 ≤ c n)
    (hsumm : ∀ σ : ℝ, 1 < σ → LSeriesSummable (fun n ↦ (c n : ℂ)) (σ : ℂ))
    (hlog : ∀ σ : ℝ, 1 < σ → -logDeriv L (σ : ℂ) = LSeries (fun n ↦ (c n : ℂ)) (σ : ℂ))
    (hL_ne : ∀ s : ℂ, 1 < s.re → L s ≠ 0) (hana : AnalyticAt ℂ L 1) :
    L 1 ≠ 0 := by
  have h1 : (1 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 1 := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
  have hne_top : meromorphicOrderAt L 1 ≠ ⊤ := by
    have h := meromorphicOrderAt_boundary_ne_top hL_ne 0
    rwa [h1] at h
  lift meromorphicOrderAt L 1 to ℤ using hne_top with z₀ hz₀
  have hz₀_nn : (0 : ℤ) ≤ z₀ := by
    have hge : (0 : WithTop ℤ) ≤ meromorphicOrderAt L 1 := hana.meromorphicOrderAt_nonneg
    rw [← hz₀] at hge
    exact_mod_cast hge
  have hm₀_nn : 0 ≤ -z₀ :=
    pole_order_at_one_nonneg hc hsumm hlog hana.meromorphicAt
      (m₀ := -z₀) (by rw [neg_neg, hz₀])
  have hz₀_zero : z₀ = 0 := by omega
  obtain ⟨g, hg_an, hg_ne, hfg⟩ :=
    (meromorphicOrderAt_eq_int_iff hana.meromorphicAt).mp (hz₀_zero ▸ hz₀.symm)
  have hfg_simp : L =ᶠ[𝓝[≠] (1 : ℂ)] g :=
    hfg.mono fun _ hs ↦ by simpa only [zpow_zero, one_smul] using hs
  have heq1 : L 1 = g 1 :=
    ((hana.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hg_an.continuousAt).mp
      hfg_simp).eq_of_nhds
  rw [heq1]
  exact hg_ne

/-- **Mertens–Hadamard–de la Vallée Poussin boundary multiplicity inequality**: if `-logDeriv L`
agrees on `1 < s.re` with a nonnegative summable Dirichlet series `LSeries c`, and `L` is
meromorphic at `1`, `1 + i t`, and `1 + 2 i t` with orders `-m₀`, `z₁`, and `z₂`, then
`0 ≤ 3 * m₀ - 4 * z₁ - z₂`. -/
theorem three_mul_pole_sub_four_zero_sub_zero_nonneg {L : ℂ → ℂ} {c : ℕ → ℝ}
    (hc : ∀ n : ℕ, n ≠ 0 → 0 ≤ c n)
    (hsumm : ∀ σ : ℝ, 1 < σ → LSeriesSummable (fun n ↦ (c n : ℂ)) (σ : ℂ))
    (hlog : ∀ s : ℂ, 1 < s.re → -logDeriv L s = LSeries (fun n ↦ (c n : ℂ)) s)
    {t : ℝ} {m₀ z₁ z₂ : ℤ}
    (hm₀ : MeromorphicAt L 1)
    (hord₀ : meromorphicOrderAt L 1 = ((-m₀ : ℤ) : WithTop ℤ))
    (hm₁ : MeromorphicAt L (1 + (t : ℂ) * Complex.I))
    (hord₁ : meromorphicOrderAt L (1 + (t : ℂ) * Complex.I) = (z₁ : WithTop ℤ))
    (hm₂ : MeromorphicAt L (1 + ((2 * t : ℝ) : ℂ) * Complex.I))
    (hord₂ : meromorphicOrderAt L (1 + ((2 * t : ℝ) : ℂ) * Complex.I) = (z₂ : WithTop ℤ)) :
    0 ≤ 3 * m₀ - 4 * z₁ - z₂ := by
  have h1 : (1 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 1 := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
  have ht0 := tendsto_sub_one_mul_neg_re_logDeriv_nhdsGT (τ := 0) (k := -m₀)
    (by rwa [h1]) (by rwa [h1])
  have ht1 := tendsto_sub_one_mul_neg_re_logDeriv_nhdsGT hm₁ hord₁
  have ht2 := tendsto_sub_one_mul_neg_re_logDeriv_nhdsGT hm₂ hord₂
  have ht_comb := ((ht0.const_mul 3).add (ht1.const_mul 4)).add ht2
  have hnn_ev : ∀ᶠ σ : ℝ in 𝓝[>] 1,
      0 ≤ 3 * ((σ - 1) * (-(logDeriv L ((σ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).re)) +
        4 * ((σ - 1) * (-(logDeriv L ((σ : ℂ) + (t : ℂ) * Complex.I)).re)) +
        (σ - 1) * (-(logDeriv L ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ1 : 1 < σ := mem_Ioi.mp hσ
    have hre0 : 1 < (σ : ℂ).re := by simpa only [Complex.ofReal_re] using hσ1
    have hre1 : 1 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
      simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] using hσ1
    have hre2 : 1 < ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I).re := by
      simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] using hσ1
    have harg0 : (σ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = (σ : ℂ) := by
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
    have h341 : 0 ≤ threeFourOneRe (LSeries (fun n ↦ (c n : ℂ))) σ t :=
      threeFourOneRe_lseries_nonneg hc (hsumm σ hσ1) t
    dsimp only [threeFourOneRe] at h341
    rw [← hlog (σ : ℂ) hre0, ← hlog _ hre1, ← hlog _ hre2] at h341
    simp only [Complex.neg_re] at h341
    rw [harg0]
    have hfactor : 3 * ((σ - 1) * -(logDeriv L (σ : ℂ)).re) +
        4 * ((σ - 1) * -(logDeriv L ((σ : ℂ) + (t : ℂ) * Complex.I)).re) +
        (σ - 1) * -(logDeriv L ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re =
        (σ - 1) * (3 * -(logDeriv L (σ : ℂ)).re +
          4 * -(logDeriv L ((σ : ℂ) + (t : ℂ) * Complex.I)).re +
          -(logDeriv L ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re) := by ring
    rw [hfactor]
    exact mul_nonneg (by linarith) h341
  have hreal_raw := ge_of_tendsto ht_comb hnn_ev
  have hreal : (0 : ℝ) ≤ ((3 * m₀ - 4 * z₁ - z₂ : ℤ) : ℝ) := by
    push_cast at hreal_raw ⊢
    linarith
  exact_mod_cast hreal

/-- **Boundary non-vanishing for at-most-simple-pole `L`-functions**: if `L` has nonnegative
summable logarithmic-derivative coefficients and `L(s) ≠ 0` on `1 < s.re`, at most a simple pole
at `s = 1` (`-1 ≤ meromorphicOrderAt L 1`), and is complex-analytic at `1 + i t` and `1 + 2 i t`,
then `L(1 + i t) ≠ 0`. -/
theorem boundary_ne_zero_of_at_most_simple_pole {L : ℂ → ℂ} {c : ℕ → ℝ}
    (hc : ∀ n : ℕ, n ≠ 0 → 0 ≤ c n)
    (hsumm : ∀ σ : ℝ, 1 < σ → LSeriesSummable (fun n ↦ (c n : ℂ)) (σ : ℂ))
    (hlog : ∀ s : ℂ, 1 < s.re → -logDeriv L s = LSeries (fun n ↦ (c n : ℂ)) s)
    (hL_ne : ∀ s : ℂ, 1 < s.re → L s ≠ 0)
    (hm₀ : MeromorphicAt L 1) (hpole : (-1 : WithTop ℤ) ≤ meromorphicOrderAt L 1)
    {t : ℝ} (hana₁ : AnalyticAt ℂ L (1 + (t : ℂ) * Complex.I))
    (hana₂ : AnalyticAt ℂ L (1 + ((2 * t : ℝ) : ℂ) * Complex.I)) :
    L (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  have h1 : (1 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 1 := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
  have htop₀ : meromorphicOrderAt L 1 ≠ ⊤ := by
    have h := meromorphicOrderAt_boundary_ne_top hL_ne 0
    rwa [h1] at h
  have htop₁ : meromorphicOrderAt L (1 + (t : ℂ) * Complex.I) ≠ ⊤ :=
    meromorphicOrderAt_boundary_ne_top hL_ne t
  have htop₂ : meromorphicOrderAt L (1 + ((2 * t : ℝ) : ℂ) * Complex.I) ≠ ⊤ :=
    meromorphicOrderAt_boundary_ne_top hL_ne (2 * t)
  lift meromorphicOrderAt L 1 to ℤ using htop₀ with ord₀ hord₀
  lift meromorphicOrderAt L (1 + (t : ℂ) * Complex.I) to ℤ using htop₁ with z₁ hz₁
  lift meromorphicOrderAt L (1 + ((2 * t : ℝ) : ℂ) * Complex.I) to ℤ using htop₂ with z₂ hz₂
  have hord₀_ge : (-1 : ℤ) ≤ ord₀ := by
    have hge : ((-1 : ℤ) : WithTop ℤ) ≤ (ord₀ : WithTop ℤ) := hpole
    exact WithTop.coe_le_coe.mp hge
  have hz₁_nn : (0 : ℤ) ≤ z₁ := by
    have hge : (0 : WithTop ℤ) ≤ meromorphicOrderAt L (1 + (t : ℂ) * Complex.I) :=
      hana₁.meromorphicOrderAt_nonneg
    rw [← hz₁] at hge
    exact_mod_cast hge
  have hz₂_nn : (0 : ℤ) ≤ z₂ := by
    have hge : (0 : WithTop ℤ) ≤ meromorphicOrderAt L (1 + ((2 * t : ℝ) : ℂ) * Complex.I) :=
      hana₂.meromorphicOrderAt_nonneg
    rw [← hz₂] at hge
    exact_mod_cast hge
  have hmult := three_mul_pole_sub_four_zero_sub_zero_nonneg hc hsumm hlog hm₀
    (m₀ := -ord₀) (by rw [neg_neg, hord₀]) hana₁.meromorphicAt hz₁.symm
    hana₂.meromorphicAt hz₂.symm
  have hz₁_zero : z₁ = 0 := by omega
  obtain ⟨g, hg_an, hg_ne, hfg⟩ :=
    (meromorphicOrderAt_eq_int_iff hana₁.meromorphicAt).mp (hz₁_zero ▸ hz₁.symm)
  have hfg_simp : L =ᶠ[𝓝[≠] (1 + (t : ℂ) * Complex.I)] g :=
    hfg.mono fun _ hs ↦ by simpa only [zpow_zero, one_smul] using hs
  have heq : L (1 + (t : ℂ) * Complex.I) = g (1 + (t : ℂ) * Complex.I) :=
    ((hana₁.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hg_an.continuousAt).mp
      hfg_simp).eq_of_nhds
  rw [heq]
  exact hg_ne

/-- **Boundary non-vanishing for arbitrary-rank unitary self-Rankin matrix Euler products**: if
`(U p)ᴴ * U p = 1` for every prime `p`, `-logDeriv L s = LSeries (eulerLogDerivCoeff (U ⊗ U̅)) s`
and `L(s) ≠ 0` on `1 < s.re`, `L` has at most a simple pole at `s = 1`, and `L` is analytic at
`1 + i t` and `1 + 2 i t`, then `L(1 + i t) ≠ 0`. -/
theorem boundary_ne_zero_of_unitary_selfRankin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : ℕ → Matrix ι ι ℂ} (hU : ∀ p : ℕ, p.Prime → (U p)ᴴ * U p = 1)
    {L : ℂ → ℂ}
    (hlog : ∀ s : ℂ, 1 < s.re →
      -logDeriv L s = LSeries (eulerLogDerivCoeff (fun p ↦ selfRankinKronecker (U p))) s)
    (hL_ne : ∀ s : ℂ, 1 < s.re → L s ≠ 0)
    (hm₀ : MeromorphicAt L 1) (hpole : (-1 : WithTop ℤ) ≤ meromorphicOrderAt L 1)
    {t : ℝ} (hana₁ : AnalyticAt ℂ L (1 + (t : ℂ) * Complex.I))
    (hana₂ : AnalyticAt ℂ L (1 + ((2 * t : ℝ) : ℂ) * Complex.I)) :
    L (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  have hlog' : ∀ s : ℂ, 1 < s.re →
      -logDeriv L s = LSeries (fun n ↦ (selfRankinEulerCoeff U n : ℂ)) s := by
    intro s hs
    rw [hlog s hs]
    exact congrArg (LSeries · s) (funext (eulerLogDerivCoeff_selfRankinKronecker U))
  exact boundary_ne_zero_of_at_most_simple_pole
    (fun n _ ↦ selfRankinEulerCoeff_nonneg U n)
    (fun σ hσ ↦ lseriesSummable_selfRankinEulerCoeff_of_unitary hU (by simpa using hσ))
    hlog' hL_ne hm₀ hpole hana₁ hana₂

/-! ### 4. Quantitative Zero-Free Width and Double-Pole Sharpness -/

/-- **Quantitative de la Vallée Poussin zero-free width inequality**: whenever `3 * m₀ < 4 * z₁`,
`M > 0`, and `β ≤ 1`, evaluating `0 ≤ threeFourOneRe F σ t` at `σ = 1 + (4 z₁ - 3 m₀) / (16 M)`
under polar/zero upper bounds yields the explicit zero-free margin
`(4 z₁ - 3 m₀) ^ 2 / (16 * (3 m₀ + 4 z₁) * M) ≤ 1 - β`. -/
theorem deLaValleePoussin_zero_free_width {F : ℂ → ℂ} (m₀ z₁ : ℕ) (hΔ : 3 * m₀ < 4 * z₁)
    {M : ℝ} (hM : 0 < M) (β t : ℝ) (hβ : β ≤ 1)
    (h341 : 0 ≤ threeFourOneRe F (1 + (4 * (z₁ : ℝ) - 3 * (m₀ : ℝ)) / (16 * M)) t)
    (hb₀ : (F ((1 + (4 * (z₁ : ℝ) - 3 * (m₀ : ℝ)) / (16 * M) : ℝ) : ℂ)).re ≤
      (m₀ : ℝ) / ((4 * (z₁ : ℝ) - 3 * (m₀ : ℝ)) / (16 * M)) + M)
    (hb₁ : (F (((1 + (4 * (z₁ : ℝ) - 3 * (m₀ : ℝ)) / (16 * M) : ℝ) : ℂ) +
        (t : ℂ) * Complex.I)).re ≤
      -(z₁ : ℝ) / (1 + (4 * (z₁ : ℝ) - 3 * (m₀ : ℝ)) / (16 * M) - β) + M)
    (hb₂ : (F (((1 + (4 * (z₁ : ℝ) - 3 * (m₀ : ℝ)) / (16 * M) : ℝ) : ℂ) +
        ((2 * t : ℝ) : ℂ) * Complex.I)).re ≤ M) :
    (4 * (z₁ : ℝ) - 3 * (m₀ : ℝ)) ^ 2 /
      (16 * (3 * (m₀ : ℝ) + 4 * (z₁ : ℝ)) * M) ≤ 1 - β := by
  set Δ : ℝ := 4 * (z₁ : ℝ) - 3 * (m₀ : ℝ)
  set δ : ℝ := Δ / (16 * M)
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ]
    have hlt : (3 : ℝ) * (m₀ : ℝ) < 4 * (z₁ : ℝ) := by exact_mod_cast hΔ
    linarith
  have hδ_pos : 0 < δ := div_pos hΔ_pos (by positivity)
  have hden_pos : 0 < 1 + δ - β := by linarith
  have hz₁_pos : 0 < z₁ := by omega
  have hsum_pos : 0 < 3 * (m₀ : ℝ) + 4 * (z₁ : ℝ) := by positivity
  dsimp only [threeFourOneRe] at h341
  have hcomb : 4 * (z₁ : ℝ) / (1 + δ - β) ≤ 3 * ((m₀ : ℝ) / δ) + 8 * M := by
    have h1 : 0 ≤ 3 * ((m₀ : ℝ) / δ + M) +
        4 * (-(z₁ : ℝ) / (1 + δ - β) + M) + M := by linarith
    have h2 : 3 * ((m₀ : ℝ) / δ + M) +
        4 * (-(z₁ : ℝ) / (1 + δ - β) + M) + M =
        (3 * ((m₀ : ℝ) / δ) + 8 * M) - 4 * (z₁ : ℝ) / (1 + δ - β) := by ring
    linarith
  have hrhs_eq : 3 * ((m₀ : ℝ) / δ) + 8 * M =
      8 * (3 * (m₀ : ℝ) + 4 * (z₁ : ℝ)) * M / Δ := by
    dsimp only [δ, Δ]
    have hΔ_ne : 4 * (z₁ : ℝ) - 3 * (m₀ : ℝ) ≠ 0 := hΔ_pos.ne'
    have hM_ne : M ≠ 0 := hM.ne'
    field_simp
    ring
  rw [hrhs_eq] at hcomb
  have hmul : 4 * (z₁ : ℝ) * Δ ≤
      (1 + δ - β) * (8 * (3 * (m₀ : ℝ) + 4 * (z₁ : ℝ)) * M) := by
    have hc := (div_le_div_iff₀ hden_pos hΔ_pos).mp hcomb
    linarith
  have htarget_eq : (1 + δ - β) * (16 * (3 * (m₀ : ℝ) + 4 * (z₁ : ℝ)) * M) -
      δ * (16 * (3 * (m₀ : ℝ) + 4 * (z₁ : ℝ)) * M) =
      (1 - β) * (16 * (3 * (m₀ : ℝ) + 4 * (z₁ : ℝ)) * M) := by ring
  have hδ_mul : δ * (16 * (3 * (m₀ : ℝ) + 4 * (z₁ : ℝ)) * M) =
      Δ * (3 * (m₀ : ℝ) + 4 * (z₁ : ℝ)) := by
    dsimp only [δ]
    have hM_ne : M ≠ 0 := hM.ne'
    field_simp
  have hnum_id : 2 * (4 * (z₁ : ℝ) * Δ) - Δ * (3 * (m₀ : ℝ) + 4 * (z₁ : ℝ)) = Δ ^ 2 := by
    dsimp only [Δ]
    ring
  have hprod_le : Δ ^ 2 ≤ (1 - β) * (16 * (3 * (m₀ : ℝ) + 4 * (z₁ : ℝ)) * M) := by
    linarith
  exact (div_le_iff₀ (by positivity)).mpr hprod_le

/-- The nonnegative Dirichlet logarithmic-derivative coefficient
`c_t^{dp}(n) = 2 * Λ(n) * (1 - cos (t * log n))` of the double-pole zeta quotient. -/
noncomputable def doublePoleQuotientCoeff (t : ℝ) (n : ℕ) : ℝ :=
  2 * ArithmeticFunction.vonMangoldt n * (1 - Real.cos (t * Real.log (n : ℝ)))

/-- Nonnegativity `0 ≤ doublePoleQuotientCoeff t n` for all `t : ℝ` and `n : ℕ`. -/
theorem doublePoleQuotientCoeff_nonneg (t : ℝ) (n : ℕ) :
    0 ≤ doublePoleQuotientCoeff t n := by
  dsimp only [doublePoleQuotientCoeff]
  have hcos : 0 ≤ 1 - Real.cos (t * Real.log (n : ℝ)) := by
    linarith [Real.cos_le_one (t * Real.log (n : ℝ))]
  exact mul_nonneg (mul_nonneg zero_le_two ArithmeticFunction.vonMangoldt_nonneg) hcos

/-- Double-pole boundary-zero zeta quotient `ζ(s)^2 / (ζ(s - i t) * ζ(s + i t))`, updated to take
its removable-singularity value `0` at `s = 1 + i t` and `s = 1 - i t`. -/
noncomputable def doublePoleZetaQuotient (t : ℝ) : ℂ → ℂ :=
  Function.update
    (Function.update
      (fun s : ℂ ↦
        riemannZeta s ^ 2 /
          (riemannZeta (s - (t : ℂ) * Complex.I) * riemannZeta (s + (t : ℂ) * Complex.I)))
      (1 + (t : ℂ) * Complex.I) 0)
    (1 - (t : ℂ) * Complex.I) 0

private lemma analyticAt_riemannZeta_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ riemannZeta s := by
  have hdiff : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun z hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt
  exact hdiff.analyticOnNhd isOpen_compl_singleton s hs

private noncomputable def zetaRegAtOne : ℂ → ℂ :=
  Function.update (fun s : ℂ ↦ (s - 1) * riemannZeta s) 1 1

private lemma analyticAt_zetaRegAtOne_one :
    AnalyticAt ℂ zetaRegAtOne 1 := by
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have heq : (fun w : ℂ ↦ (w - 1) * riemannZeta w) =ᶠ[𝓝 z] zetaRegAtOne := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      dsimp only [zetaRegAtOne]
      rw [Function.update_of_ne hw]
    exact ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta hz)).congr_of_eventuallyEq heq.symm
  · dsimp only [zetaRegAtOne]
    exact continuousAt_update_same.mpr riemannZeta_residue_one

private lemma analyticAt_shift_sub {f : ℂ → ℂ} {z c : ℂ} (hf : AnalyticAt ℂ f (z - c)) :
    AnalyticAt ℂ (fun s : ℂ ↦ f (s - c)) z :=
  AnalyticAt.comp (f := fun s : ℂ ↦ s - c) hf (analyticAt_id.sub analyticAt_const)

private lemma analyticAt_shift_add {f : ℂ → ℂ} {z c : ℂ} (hf : AnalyticAt ℂ f (z + c)) :
    AnalyticAt ℂ (fun s : ℂ ↦ f (s + c)) z :=
  AnalyticAt.comp (f := fun s : ℂ ↦ s + c) hf (analyticAt_id.add analyticAt_const)

private lemma meromorphicAt_and_order_riemannZeta_one :
    MeromorphicAt riemannZeta 1 ∧ meromorphicOrderAt riemannZeta 1 = (-1 : WithTop ℤ) := by
  have hg_an : AnalyticAt ℂ zetaRegAtOne 1 := analyticAt_zetaRegAtOne_one
  have hg_ne : zetaRegAtOne 1 ≠ 0 := by
    dsimp only [zetaRegAtOne]
    rw [Function.update_self]
    exact one_ne_zero
  have hfg : riemannZeta =ᶠ[𝓝[≠] (1 : ℂ)] fun z : ℂ ↦ (z - 1) ^ (-1 : ℤ) • zetaRegAtOne z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    dsimp only [zetaRegAtOne]
    rw [Function.update_of_ne hz, smul_eq_mul, zpow_neg_one, inv_mul_cancel_left₀ hsub_ne]
  have hmero : MeromorphicAt riemannZeta 1 :=
    MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨-1, zetaRegAtOne, hg_an, hfg⟩
  have hord : meromorphicOrderAt riemannZeta 1 = ((-1 : ℤ) : WithTop ℤ) :=
    (meromorphicOrderAt_eq_int_iff hmero).mpr ⟨zetaRegAtOne, hg_an, hg_ne, hfg⟩
  exact ⟨hmero, hord⟩

private lemma re_one_add_ofReal_mul_I (τ : ℝ) :
    (1 + (τ : ℂ) * Complex.I).re = 1 := by
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]

private lemma re_one_sub_ofReal_mul_I (τ : ℝ) :
    (1 - (τ : ℂ) * Complex.I).re = 1 := by
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero]

private lemma im_one_add_ofReal_mul_I (τ : ℝ) :
    (1 + (τ : ℂ) * Complex.I).im = τ := by
  simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add]

private lemma im_one_sub_ofReal_mul_I (τ : ℝ) :
    (1 - (τ : ℂ) * Complex.I).im = -τ := by
  simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_sub]

private noncomputable def doublePoleRaw (t : ℝ) (s : ℂ) : ℂ :=
  riemannZeta s ^ 2 /
    (riemannZeta (s - (t : ℂ) * Complex.I) * riemannZeta (s + (t : ℂ) * Complex.I))

private lemma doublePoleQuotient_eventuallyEq_raw (t : ℝ) {z : ℂ}
    (hz1 : z ≠ 1 + (t : ℂ) * Complex.I) (hz2 : z ≠ 1 - (t : ℂ) * Complex.I) :
    doublePoleZetaQuotient t =ᶠ[𝓝 z] doublePoleRaw t := by
  filter_upwards [isOpen_ne.mem_nhds hz1, isOpen_ne.mem_nhds hz2] with w hw1 hw2
  dsimp only [doublePoleZetaQuotient, doublePoleRaw]
  rw [Function.update_of_ne hw2, Function.update_of_ne hw1]

/-- For every nonzero real shift `t ≠ 0`, `doublePoleZetaQuotient t` is meromorphic at `s = 1`
with double pole `meromorphicOrderAt (doublePoleZetaQuotient t) 1 = -2`. -/
theorem doublePoleZetaQuotient_pole_at_one {t : ℝ} (ht : t ≠ 0) :
    MeromorphicAt (doublePoleZetaQuotient t) 1 ∧
      meromorphicOrderAt (doublePoleZetaQuotient t) 1 = (-2 : WithTop ℤ) := by
  have htI_ne : (t : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have h1_ne_s1 : (1 : ℂ) ≠ 1 + (t : ℂ) * Complex.I := fun h ↦ htI_ne (by linear_combination -h)
  have h1_ne_sneg : (1 : ℂ) ≠ 1 - (t : ℂ) * Complex.I := fun h ↦ htI_ne (by linear_combination h)
  obtain ⟨hζ_mero1, hζ_ord1⟩ := meromorphicAt_and_order_riemannZeta_one
  have hden_an1 : AnalyticAt ℂ (fun s : ℂ ↦
      riemannZeta (s - (t : ℂ) * Complex.I) * riemannZeta (s + (t : ℂ) * Complex.I)) 1 :=
    (analyticAt_shift_sub (analyticAt_riemannZeta_of_ne_one h1_ne_sneg.symm)).mul
      (analyticAt_shift_add (analyticAt_riemannZeta_of_ne_one h1_ne_s1.symm))
  have hden_ne1 : riemannZeta (1 - (t : ℂ) * Complex.I) *
      riemannZeta (1 + (t : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero
      (riemannZeta_ne_zero_of_one_le_re (by rw [re_one_sub_ofReal_mul_I]))
      (riemannZeta_ne_zero_of_one_le_re (by rw [re_one_add_ofReal_mul_I]))
  have hupd : doublePoleZetaQuotient t =ᶠ[𝓝[≠] (1 : ℂ)]
      (riemannZeta ^ 2) / (fun s : ℂ ↦
        riemannZeta (s - (t : ℂ) * Complex.I) * riemannZeta (s + (t : ℂ) * Complex.I)) :=
    eventually_nhdsWithin_of_eventually_nhds
      (doublePoleQuotient_eventuallyEq_raw t h1_ne_s1 h1_ne_sneg)
  have hmero1 : MeromorphicAt (doublePoleZetaQuotient t) 1 :=
    ((hζ_mero1.pow 2).div hden_an1.meromorphicAt).congr hupd.symm
  have hden_ord1 : meromorphicOrderAt (fun s : ℂ ↦
      riemannZeta (s - (t : ℂ) * Complex.I) * riemannZeta (s + (t : ℂ) * Complex.I)) 1 = 0 :=
    (meromorphicOrderAt_eq_int_iff hden_an1.meromorphicAt).mpr
      ⟨_, hden_an1, hden_ne1,
        Filter.Eventually.of_forall fun _ ↦ by simp only [zpow_zero, one_smul]⟩
  refine ⟨hmero1, ?_⟩
  rw [meromorphicOrderAt_congr hupd,
    meromorphicOrderAt_div (hζ_mero1.pow 2) hden_an1.meromorphicAt,
    meromorphicOrderAt_pow hζ_mero1, hζ_ord1, hden_ord1]
  rfl

private lemma doublePoleQuotient_analytic_two {t : ℝ} (ht : t ≠ 0) :
    AnalyticAt ℂ (doublePoleZetaQuotient t) (1 + ((2 * t : ℝ) : ℂ) * Complex.I) := by
  set s₂ : ℂ := 1 + ((2 * t : ℝ) : ℂ) * Complex.I
  have hs2_ne_1 : s₂ ≠ 1 := fun h ↦ ht (by
    have him := congrArg Complex.im h
    rw [im_one_add_ofReal_mul_I, Complex.one_im] at him
    linarith)
  have hs2_ne_s1 : s₂ ≠ 1 + (t : ℂ) * Complex.I := fun h ↦ ht (by
    have him := congrArg Complex.im h
    rw [im_one_add_ofReal_mul_I, im_one_add_ofReal_mul_I] at him
    linarith)
  have hs2_ne_sneg : s₂ ≠ 1 - (t : ℂ) * Complex.I := fun h ↦ ht (by
    have him := congrArg Complex.im h
    rw [im_one_add_ofReal_mul_I, im_one_sub_ofReal_mul_I] at him
    linarith)
  have hs2_sub_eq : s₂ - (t : ℂ) * Complex.I = 1 + (t : ℂ) * Complex.I := by
    dsimp only [s₂]
    push_cast
    ring
  have hs2_add_eq : s₂ + (t : ℂ) * Complex.I = 1 + ((3 * t : ℝ) : ℂ) * Complex.I := by
    dsimp only [s₂]
    push_cast
    ring
  have hs2_sub_ne1 : s₂ - (t : ℂ) * Complex.I ≠ 1 := fun h ↦ ht (by
    have him := congrArg Complex.im (hs2_sub_eq.symm.trans h)
    rw [im_one_add_ofReal_mul_I, Complex.one_im] at him
    linarith)
  have hs2_add_ne1 : s₂ + (t : ℂ) * Complex.I ≠ 1 := fun h ↦ ht (by
    have him := congrArg Complex.im (hs2_add_eq.symm.trans h)
    rw [im_one_add_ofReal_mul_I, Complex.one_im] at him
    linarith)
  have hden_ne : riemannZeta (s₂ - (t : ℂ) * Complex.I) *
      riemannZeta (s₂ + (t : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero
      (riemannZeta_ne_zero_of_one_le_re (by rw [hs2_sub_eq, re_one_add_ofReal_mul_I]))
      (riemannZeta_ne_zero_of_one_le_re (by rw [hs2_add_eq, re_one_add_ofReal_mul_I]))
  have hraw : AnalyticAt ℂ (doublePoleRaw t) s₂ :=
    ((analyticAt_riemannZeta_of_ne_one hs2_ne_1).pow 2).div
      ((analyticAt_shift_sub (analyticAt_riemannZeta_of_ne_one hs2_sub_ne1)).mul
        (analyticAt_shift_add (analyticAt_riemannZeta_of_ne_one hs2_add_ne1)))
      hden_ne
  exact hraw.congr (doublePoleQuotient_eventuallyEq_raw t hs2_ne_s1 hs2_ne_sneg).symm

private lemma doublePoleQuotient_analytic_and_order_shift {t : ℝ} (ht : t ≠ 0) :
    AnalyticAt ℂ (doublePoleZetaQuotient t) (1 + (t : ℂ) * Complex.I) ∧
      doublePoleZetaQuotient t (1 + (t : ℂ) * Complex.I) = 0 ∧
      meromorphicOrderAt (doublePoleZetaQuotient t) (1 + (t : ℂ) * Complex.I) =
        (1 : WithTop ℤ) := by
  set s₁ : ℂ := 1 + (t : ℂ) * Complex.I
  set s₂ : ℂ := 1 + ((2 * t : ℝ) : ℂ) * Complex.I
  have hs1_ne_1 : s₁ ≠ 1 := fun h ↦ ht (by
    have him := congrArg Complex.im h
    rw [im_one_add_ofReal_mul_I, Complex.one_im] at him
    linarith)
  have hs1_ne_sneg : s₁ ≠ 1 - (t : ℂ) * Complex.I := fun h ↦ ht (by
    have him := congrArg Complex.im h
    rw [im_one_add_ofReal_mul_I, im_one_sub_ofReal_mul_I] at him
    linarith)
  have hs2_ne_1 : s₂ ≠ 1 := fun h ↦ ht (by
    have him := congrArg Complex.im h
    rw [im_one_add_ofReal_mul_I, Complex.one_im] at him
    linarith)
  have hval_s1 : doublePoleZetaQuotient t s₁ = 0 := by
    dsimp only [doublePoleZetaQuotient]
    rw [Function.update_of_ne hs1_ne_sneg, Function.update_self]
  set H : ℂ → ℂ := fun s : ℂ ↦
    riemannZeta s ^ 2 /
      (zetaRegAtOne (s - (t : ℂ) * Complex.I) * riemannZeta (s + (t : ℂ) * Complex.I))
  have hs1_sub_eq : s₁ - (t : ℂ) * Complex.I = 1 := by
    dsimp only [s₁]
    ring
  have hs1_add_eq : s₁ + (t : ℂ) * Complex.I = s₂ := by
    dsimp only [s₁, s₂]
    push_cast
    ring
  have hreg1 : zetaRegAtOne 1 = 1 := by
    dsimp only [zetaRegAtOne]
    rw [Function.update_self]
  have hH_den_ne : zetaRegAtOne (s₁ - (t : ℂ) * Complex.I) *
      riemannZeta (s₁ + (t : ℂ) * Complex.I) ≠ 0 := by
    rw [hs1_sub_eq, hs1_add_eq, hreg1]
    exact mul_ne_zero one_ne_zero
      (riemannZeta_ne_zero_of_one_le_re (by rw [re_one_add_ofReal_mul_I]))
  have hH_an : AnalyticAt ℂ H s₁ :=
    ((analyticAt_riemannZeta_of_ne_one hs1_ne_1).pow 2).div
      ((analyticAt_shift_sub (hs1_sub_eq.symm ▸ analyticAt_zetaRegAtOne_one)).mul
        (analyticAt_shift_add (hs1_add_eq.symm ▸ analyticAt_riemannZeta_of_ne_one hs2_ne_1)))
      hH_den_ne
  have hH_ne : H s₁ ≠ 0 :=
    div_ne_zero
      (pow_ne_zero 2 (riemannZeta_ne_zero_of_one_le_re (by rw [re_one_add_ofReal_mul_I])))
      hH_den_ne
  have hquot_eq_s1 : doublePoleZetaQuotient t =ᶠ[𝓝 s₁] fun s : ℂ ↦ (s - s₁) * H s := by
    filter_upwards [isOpen_ne.mem_nhds hs1_ne_sneg] with s hs_neg
    rcases eq_or_ne s s₁ with rfl | hs_ne
    · rw [hval_s1, sub_self, zero_mul]
    · dsimp only [doublePoleZetaQuotient, H]
      rw [Function.update_of_ne hs_neg, Function.update_of_ne hs_ne]
      have hsub_ne1 : s - (t : ℂ) * Complex.I ≠ 1 := fun h ↦
        hs_ne (by
          dsimp only [s₁]
          linear_combination h)
      have hreg_val : zetaRegAtOne (s - (t : ℂ) * Complex.I) =
          (s - s₁) * riemannZeta (s - (t : ℂ) * Complex.I) := by
        dsimp only [zetaRegAtOne, s₁]
        rw [Function.update_of_ne hsub_ne1]
        ring
      rw [hreg_val, mul_div_assoc', mul_assoc, mul_div_mul_left _ _ (sub_ne_zero.mpr hs_ne)]
  have hana_s1 : AnalyticAt ℂ (doublePoleZetaQuotient t) s₁ :=
    ((analyticAt_id.sub analyticAt_const).mul hH_an).congr hquot_eq_s1.symm
  refine ⟨hana_s1, hval_s1, ?_⟩
  refine (meromorphicOrderAt_eq_int_iff hana_s1.meromorphicAt).mpr ⟨H, hH_an, hH_ne, ?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hquot_eq_s1] with s hs
  simpa only [zpow_one, smul_eq_mul] using hs

/-- On the open half-plane `1 < s.re`, `doublePoleZetaQuotient t` is nonvanishing and its negative
logarithmic derivative equals the nonnegative Dirichlet series of `doublePoleQuotientCoeff t`. -/
theorem doublePoleZetaQuotient_halfplane_logDeriv (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    doublePoleZetaQuotient t s ≠ 0 ∧
      -logDeriv (doublePoleZetaQuotient t) s =
        LSeries (fun n ↦ (doublePoleQuotientCoeff t n : ℂ)) s := by
  have hs_ne_s1 : s ≠ 1 + (t : ℂ) * Complex.I := fun h ↦ by
    have hre := congrArg Complex.re h
    rw [re_one_add_ofReal_mul_I] at hre
    linarith
  have hs_ne_sneg : s ≠ 1 - (t : ℂ) * Complex.I := fun h ↦ by
    have hre := congrArg Complex.re h
    rw [re_one_sub_ofReal_mul_I] at hre
    linarith
  have hs_ne1 : s ≠ 1 := fun h ↦ lt_irrefl 1 (h ▸ hs)
  have hsub_re : 1 < (s - (t : ℂ) * Complex.I).re := by
    simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero] using hs
  have hadd_re : 1 < (s + (t : ℂ) * Complex.I).re := by
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] using hs
  have hsub_ne1 : s - (t : ℂ) * Complex.I ≠ 1 := fun h ↦ lt_irrefl 1 (h ▸ hsub_re)
  have hadd_ne1 : s + (t : ℂ) * Complex.I ≠ 1 := fun h ↦ lt_irrefl 1 (h ▸ hadd_re)
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hζ_sub_ne : riemannZeta (s - (t : ℂ) * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re hsub_re.le
  have hζ_add_ne : riemannZeta (s + (t : ℂ) * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re hadd_re.le
  have hval_ne : doublePoleZetaQuotient t s ≠ 0 := by
    dsimp only [doublePoleZetaQuotient]
    rw [Function.update_of_ne hs_ne_sneg, Function.update_of_ne hs_ne_s1]
    exact div_ne_zero (pow_ne_zero 2 hζ_ne) (mul_ne_zero hζ_sub_ne hζ_add_ne)
  refine ⟨hval_ne, ?_⟩
  rw [(logDeriv_congr_nhds (doublePoleQuotient_eventuallyEq_raw t hs_ne_s1 hs_ne_sneg)).eq_of_nhds]
  have hd0 : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs_ne1
  have hd_sub : DifferentiableAt ℂ (fun w : ℂ ↦ riemannZeta (w - (t : ℂ) * Complex.I)) s :=
    (differentiableAt_riemannZeta hsub_ne1).comp s (differentiableAt_id.sub_const _)
  have hd_add : DifferentiableAt ℂ (fun w : ℂ ↦ riemannZeta (w + (t : ℂ) * Complex.I)) s :=
    (differentiableAt_riemannZeta hadd_ne1).comp s (differentiableAt_id.add_const _)
  have hld_div : logDeriv (doublePoleRaw t) s =
      logDeriv (riemannZeta ^ 2) s -
        logDeriv ((fun w : ℂ ↦ riemannZeta (w - (t : ℂ) * Complex.I)) *
          (fun w : ℂ ↦ riemannZeta (w + (t : ℂ) * Complex.I))) s :=
    logDeriv_div s (pow_ne_zero 2 hζ_ne) (mul_ne_zero hζ_sub_ne hζ_add_ne)
      (hd0.pow 2) (hd_sub.mul hd_add)
  have hld_pow : logDeriv (riemannZeta ^ 2) s = ↑(2 : ℕ) * logDeriv riemannZeta s :=
    logDeriv_fun_pow hd0 2
  have hld_mul : logDeriv ((fun w : ℂ ↦ riemannZeta (w - (t : ℂ) * Complex.I)) *
        (fun w : ℂ ↦ riemannZeta (w + (t : ℂ) * Complex.I))) s =
      logDeriv (fun w : ℂ ↦ riemannZeta (w - (t : ℂ) * Complex.I)) s +
        logDeriv (fun w : ℂ ↦ riemannZeta (w + (t : ℂ) * Complex.I)) s :=
    logDeriv_mul s hζ_sub_ne hζ_add_ne hd_sub hd_add
  have hld_sub : logDeriv (fun w : ℂ ↦ riemannZeta (w - (t : ℂ) * Complex.I)) s =
      logDeriv riemannZeta (s - (t : ℂ) * Complex.I) := by
    have hc := logDeriv_comp (f := riemannZeta) (g := fun w : ℂ ↦ w - (t : ℂ) * Complex.I)
      (differentiableAt_riemannZeta hsub_ne1) (differentiableAt_id.sub_const _)
    dsimp only [Function.comp_def] at hc
    rw [hc, deriv_sub_const, deriv_id'', mul_one]
  have hld_add : logDeriv (fun w : ℂ ↦ riemannZeta (w + (t : ℂ) * Complex.I)) s =
      logDeriv riemannZeta (s + (t : ℂ) * Complex.I) := by
    have hc := logDeriv_comp (f := riemannZeta) (g := fun w : ℂ ↦ w + (t : ℂ) * Complex.I)
      (differentiableAt_riemannZeta hadd_ne1) (differentiableAt_id.add_const _)
    dsimp only [Function.comp_def] at hc
    rw [hc, deriv_add_const, deriv_id'', mul_one]
  rw [hld_div, hld_pow, hld_mul, hld_sub, hld_add]
  have hL0 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have hL_sub := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hsub_re
  have hL_add := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hadd_re
  have hzeta_ld : ∀ z : ℂ, -deriv riemannZeta z / riemannZeta z = -logDeriv riemannZeta z := by
    intro z
    rw [logDeriv_apply]
    ring
  rw [hzeta_ld] at hL0 hL_sub hL_add
  have hexpr : -(↑(2 : ℕ) * logDeriv riemannZeta s -
      (logDeriv riemannZeta (s - (t : ℂ) * Complex.I) +
        logDeriv riemannZeta (s + (t : ℂ) * Complex.I))) =
      2 * (-logDeriv riemannZeta s) - (-logDeriv riemannZeta (s - (t : ℂ) * Complex.I)) -
        (-logDeriv riemannZeta (s + (t : ℂ) * Complex.I)) := by
    push_cast
    ring
  rw [hexpr, ← hL0, ← hL_sub, ← hL_add]
  have hsum0 := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hsum_sub := ArithmeticFunction.LSeriesSummable_vonMangoldt hsub_re
  have hsum_add := ArithmeticFunction.LSeriesSummable_vonMangoldt hadd_re
  rw [LSeries, LSeries, LSeries, LSeries, ← tsum_mul_left,
    ← (hsum0.mul_left 2).tsum_sub hsum_sub,
    ← ((hsum0.mul_left 2).sub hsum_sub).tsum_sub hsum_add]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, mul_zero, sub_zero]
  · simp only [LSeries.term_of_ne_zero hn, doublePoleQuotientCoeff]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    set θ : ℝ := t * Real.log (n : ℝ)
    have hpow_shift : ∀ ε : ℝ, (n : ℂ) ^ (s + ((ε * t : ℝ) : ℂ) * Complex.I) =
        (n : ℂ) ^ s * Complex.exp (((ε * θ : ℝ) : ℂ) * Complex.I) := by
      intro ε
      rw [Complex.cpow_add _ _ hn_ne]
      congr 1
      rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hn_pos.le]
      congr 1
      dsimp only [θ]
      push_cast
      ring
    have hsub_arg : s - (t : ℂ) * Complex.I = s + (((-1 : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have hadd_arg : s + (t : ℂ) * Complex.I = s + (((1 : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hsub_arg, hadd_arg, hpow_shift (-1), hpow_shift 1]
    have hexp_neg : (((-1 : ℝ) * θ : ℝ) : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) := by
      push_cast
      ring
    have hexp_pos : (((1 : ℝ) * θ : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp_neg, hexp_pos]
    have hexp_inv_pos : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
        Complex.exp (-((θ : ℂ) * Complex.I)) := (Complex.exp_neg _).symm
    have hexp_inv_neg : (Complex.exp (-((θ : ℂ) * Complex.I)))⁻¹ =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_neg, neg_neg]
    have hexp_sum : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
        2 * (Real.cos θ : ℂ) := by
      have hneg : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hneg, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      mul_inv, mul_inv, hexp_inv_neg, hexp_inv_pos]
    calc
      2 * ((ArithmeticFunction.vonMangoldt n : ℂ) * ((n : ℂ) ^ s)⁻¹) -
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            (((n : ℂ) ^ s)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)) -
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            (((n : ℂ) ^ s)⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I)))
        = (ArithmeticFunction.vonMangoldt n : ℂ) *
            (2 - (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)))) *
            ((n : ℂ) ^ s)⁻¹ := by ring
      _ = (ArithmeticFunction.vonMangoldt n : ℂ) * (2 - 2 * (Real.cos θ : ℂ)) *
            ((n : ℂ) ^ s)⁻¹ := by rw [hexp_sum]
      _ = ((2 * ArithmeticFunction.vonMangoldt n * (1 - Real.cos θ) : ℝ) : ℂ) *
            ((n : ℂ) ^ s)⁻¹ := by
          push_cast
          ring

/-- **Sharpness of `m₀ ≤ 1` in the boundary non-vanishing theorem**: for every `t ≠ 0`,
`doublePoleZetaQuotient t` (which has a double pole at `s = 1` by
`doublePoleZetaQuotient_pole_at_one` and nonnegative logarithmic-derivative `LSeries` on
`1 < s.re` by `doublePoleZetaQuotient_halfplane_logDeriv`) is analytic at `1 + i t` and `1 + 2 i t`
and vanishes at `1 + i t` with simple zero order `1`. -/
theorem doublePoleZetaQuotient_sharpness {t : ℝ} (ht : t ≠ 0) :
    AnalyticAt ℂ (doublePoleZetaQuotient t) (1 + (t : ℂ) * Complex.I) ∧
      AnalyticAt ℂ (doublePoleZetaQuotient t) (1 + ((2 * t : ℝ) : ℂ) * Complex.I) ∧
      doublePoleZetaQuotient t (1 + (t : ℂ) * Complex.I) = 0 ∧
      meromorphicOrderAt (doublePoleZetaQuotient t) (1 + (t : ℂ) * Complex.I) =
        (1 : WithTop ℤ) := by
  obtain ⟨ha1, hv1, ho1⟩ := doublePoleQuotient_analytic_and_order_shift ht
  exact ⟨ha1, doublePoleQuotient_analytic_two ht, hv1, ho1⟩

end NumberTheory.LFunctions
