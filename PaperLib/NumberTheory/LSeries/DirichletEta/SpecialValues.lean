module

public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
public import Mathlib.NumberTheory.Bernoulli

import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Negative-Integer Special Values and Derivatives of the Dirichlet Eta Function

This module develops special values at nonpositive integers and complex differentiation formulas
for the Dirichlet eta function $\eta(s) = (1 - 2^{1 - s})\zeta(s)$ ($s \neq 1$) and its negative
$\zeta_{\mathbb{Q}}(s, -1) := -\eta(s) = (2^{1 - s} - 1)\zeta(s)$:
* explicit rational values $\zeta(-1) = -1 / 12$, $\zeta(-3) = 1 / 120$, and the general
  negative-integer and negative-odd-integer formulas for $\eta(-n)$ and $\eta(-1 - 2m)$ via
  Bernoulli numbers $B'_{n + 1}$ and $B_{2m + 2}$, together with $\eta(-1) = 1 / 4$ and
  $\eta(-3) = -1 / 8$;
* the complex derivative formulas `hasDerivAt_one_sub_two_cpow`,
  `hasDerivAt_dirichletEta_of_ne_one`, and `deriv_dirichletEta_of_ne_one` away from $s = 1$,
  conjugation symmetry `deriv_dirichletEta_conj` and `deriv_riemannZeta_conj` (yielding realness of
  $\eta'(\sigma)$ and $\zeta'(\sigma)$ on $\mathbb{R}$), and specializations to $-n$ and $-1 - 2m$;
* explicit evaluations at $s = -1$ for $\eta'(-1)$, $(-\eta)'(-1)$, and the linear combination
  $2(-\eta)'(-1) + (-\eta)(-1)$ in both complex and real-part forms, together with parallel formulas
  for $(2^{1 - s} - 1)\zeta(s)$.

## Main declarations

- `riemannZeta_neg_one`, `riemannZeta_neg_one_re`, `riemannZeta_neg_three`, `dirichletEta_neg_nat`,
  `dirichletEta_neg_nat_eq_bernoulli`, `dirichletEta_neg_nat_re`, `dirichletEta_neg_nat_im`,
  `dirichletEta_neg_two_mul_sub_one`, `dirichletEta_neg_two_mul_sub_one_re`,
  `dirichletEta_neg_two_mul_sub_one_im`, `dirichletEta_neg_one`, `dirichletEta_neg_one_re`,
  `dirichletEta_neg_one_im`, `dirichletEta_neg_three`, `dirichletEta_neg_three_re`,
  `dirichletEta_neg_three_im`: negative-integer special values of $\zeta$ and $\eta$.
- `neg_dirichletEta_eq_of_ne_one`, `neg_dirichletEta_neg_nat`,
  `neg_dirichletEta_neg_two_mul_sub_one`, `neg_dirichletEta_neg_one`,
  `dirichletEta_neg_one_ne_zero`, `dirichletEta_neg_three_ne_zero`,
  `dirichletEta_neg_one_ne_neg_three`: formulas for $-\eta = (2^{1 - s} - 1)\zeta$ and
  non-vacuity separation witnesses.
- `hasDerivAt_one_sub_two_cpow`, `hasDerivAt_dirichletEta_of_ne_one`,
  `deriv_dirichletEta_of_ne_one`, `deriv_dirichletEta_conj`, `deriv_dirichletEta_ofReal_im`,
  `deriv_riemannZeta_conj`, `deriv_riemannZeta_ofReal_im`: complex derivatives and reflection
  symmetry for $\eta$ and $\zeta$.
- `deriv_dirichletEta_neg_nat`, `deriv_dirichletEta_neg_nat_re`,
  `deriv_dirichletEta_neg_two_mul_sub_one`, `deriv_dirichletEta_neg_two_mul_sub_one_re`,
  `deriv_dirichletEta_neg_one`, `deriv_dirichletEta_neg_one_eq`: derivatives of $\eta$ at $-n$,
  $-1 - 2m$, and $-1$.
- `hasDerivAt_neg_dirichletEta_of_ne_one`, `deriv_neg_dirichletEta_of_ne_one`,
  `hasDerivAt_two_cpow_sub_one_mul_riemannZeta`,
  `deriv_two_cpow_sub_one_mul_riemannZeta_eq_neg_dirichletEta`,
  `deriv_neg_dirichletEta_neg_one`, `deriv_neg_dirichletEta_neg_one_eq`,
  `two_mul_deriv_neg_dirichletEta_add_neg_dirichletEta_neg_one`,
  `two_mul_deriv_neg_dirichletEta_add_neg_dirichletEta_neg_one_re`: derivatives of $-\eta(s)$ and
  $(2^{1 - s} - 1)\zeta(s)$, and the $s = -1$ combination identity.
-/

public section

namespace PaperLib.DirichletEta

private lemma neg_natCast_ne_one (n : ℕ) : -(n : ℂ) ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.natCast_re, Complex.one_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

section NegativeIntegerValues

open Complex

/-- At $s = -1$, the Riemann zeta function takes the value $\zeta(-1) = -1 / 12$. -/
theorem riemannZeta_neg_one : riemannZeta (-1) = -1 / 12 := by
  have h := riemannZeta_neg_two_mul_sub_one 0
  rw [Nat.cast_zero, mul_zero, sub_zero, zero_add, bernoulli_two] at h
  rw [h]
  push_cast
  norm_num

/-- Real part of `riemannZeta` at $s = -1$: $\mathrm{Re}\,\zeta(-1) = -1 / 12$. -/
theorem riemannZeta_neg_one_re : (riemannZeta (-1 : ℂ)).re = -1 / 12 := by
  rw [riemannZeta_neg_one]
  norm_num

/-- At $s = -3$, the Riemann zeta function takes the value $\zeta(-3) = 1 / 120$. -/
theorem riemannZeta_neg_three : riemannZeta (-3) = 1 / 120 := by
  have h := riemannZeta_neg_two_mul_sub_one 1
  rw [Nat.cast_one, mul_one, show (-1 - 2 : ℂ) = -3 by norm_num,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 * 1 + 2 ≠ 1), bernoulli'_four] at h
  rw [h]
  push_cast
  norm_num

/-- At any nonpositive integer $-n$ ($n \in \mathbb{N}$), the Dirichlet eta function satisfies
$\eta(-n) = (1 - 2^{n + 1})\zeta(-n)$. -/
theorem dirichletEta_neg_nat (n : ℕ) :
    dirichletEta (-(n : ℂ)) = (1 - (2 : ℂ) ^ (n + 1)) * riemannZeta (-(n : ℂ)) := by
  have hpow : (2 : ℂ) ^ (1 - -(n : ℂ)) = (2 : ℂ) ^ (n + 1) := by
    rw [sub_neg_eq_add, add_comm, ← Nat.cast_add_one, cpow_natCast]
  rw [dirichletEta_eq_of_ne_one (neg_natCast_ne_one n), hpow]

/-- Special value of `dirichletEta` at any nonpositive integer $-n$ ($n \in \mathbb{N}$) in terms
of positive Bernoulli numbers: $\eta(-n) = (2^{n + 1} - 1)\frac{B'_{n + 1}}{n + 1}$. -/
theorem dirichletEta_neg_nat_eq_bernoulli (n : ℕ) :
    dirichletEta (-(n : ℂ)) =
      ((2 : ℂ) ^ (n + 1) - 1) * ((bernoulli' (n + 1) : ℂ) / (n + 1)) := by
  rw [dirichletEta_neg_nat, riemannZeta_neg_nat_eq_bernoulli']
  ring

/-- At every nonpositive integer $-n$ ($n \in \mathbb{N}$), $\eta(-n)$ has zero imaginary part. -/
@[simp, grind =]
theorem dirichletEta_neg_nat_im (n : ℕ) : (dirichletEta (-(n : ℂ))).im = 0 := by
  have hcast : -(n : ℂ) = ((-n : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  exact dirichletEta_ofReal_im (-n)

/-- Real part of `dirichletEta` at any nonpositive integer $-n$ ($n \in \mathbb{N}$):
$\mathrm{Re}\,\eta(-n) = (2^{n + 1} - 1)\frac{B'_{n + 1}}{n + 1}$. -/
theorem dirichletEta_neg_nat_re (n : ℕ) :
    (dirichletEta (-(n : ℂ))).re =
      ((2 : ℝ) ^ (n + 1) - 1) * ((bernoulli' (n + 1) : ℝ) / (n + 1)) := by
  have hcast :
      ((2 : ℂ) ^ (n + 1) - 1) * ((bernoulli' (n + 1) : ℂ) / (n + 1)) =
        ((((2 : ℝ) ^ (n + 1) - 1) * ((bernoulli' (n + 1) : ℝ) / (n + 1)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [dirichletEta_neg_nat_eq_bernoulli, hcast, ofReal_re]

/-- Special value of `dirichletEta` at negative odd integers $-1 - 2m$ ($m \in \mathbb{N}$):
$\eta(-1 - 2m) = (2^{2m + 2} - 1)\frac{B_{2m + 2}}{2m + 2}$. -/
theorem dirichletEta_neg_two_mul_sub_one (m : ℕ) :
    dirichletEta (-1 - 2 * (m : ℂ)) =
      ((2 : ℂ) ^ (2 * m + 2) - 1) * ((bernoulli (2 * m + 2) : ℂ) / (2 * m + 2)) := by
  have hne : -1 - 2 * (m : ℂ) ≠ 1 := by
    rw [show -1 - 2 * (m : ℂ) = -((2 * m + 1 : ℕ) : ℂ) by push_cast; ring]
    exact neg_natCast_ne_one (2 * m + 1)
  have hpow : (2 : ℂ) ^ (1 - (-1 - 2 * (m : ℂ))) = (2 : ℂ) ^ (2 * m + 2) := by
    rw [show 1 - (-1 - 2 * (m : ℂ)) = ((2 * m + 2 : ℕ) : ℂ) by push_cast; ring, cpow_natCast]
  rw [dirichletEta_eq_of_ne_one hne, hpow, riemannZeta_neg_two_mul_sub_one]
  ring

/-- At every negative odd integer $-1 - 2m$ ($m \in \mathbb{N}$), $\eta(-1 - 2m)$ has zero imaginary
part. -/
@[simp, grind =]
theorem dirichletEta_neg_two_mul_sub_one_im (m : ℕ) :
    (dirichletEta (-1 - 2 * (m : ℂ))).im = 0 := by
  rw [show -1 - 2 * (m : ℂ) = -((2 * m + 1 : ℕ) : ℂ) by push_cast; ring]
  exact dirichletEta_neg_nat_im (2 * m + 1)

/-- Real part of `dirichletEta` at negative odd integers $-1 - 2m$ ($m \in \mathbb{N}$):
$\mathrm{Re}\,\eta(-1 - 2m) = (2^{2m + 2} - 1)\frac{B_{2m + 2}}{2m + 2}$. -/
theorem dirichletEta_neg_two_mul_sub_one_re (m : ℕ) :
    (dirichletEta (-1 - 2 * (m : ℂ))).re =
      ((2 : ℝ) ^ (2 * m + 2) - 1) * ((bernoulli (2 * m + 2) : ℝ) / (2 * m + 2)) := by
  have hcast :
      ((2 : ℂ) ^ (2 * m + 2) - 1) * ((bernoulli (2 * m + 2) : ℂ) / (2 * m + 2)) =
        ((((2 : ℝ) ^ (2 * m + 2) - 1) *
          ((bernoulli (2 * m + 2) : ℝ) / (2 * m + 2)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [dirichletEta_neg_two_mul_sub_one, hcast, ofReal_re]

/-- At $s = -1$, the Dirichlet eta function takes the value $\eta(-1) = 1 / 4$. -/
theorem dirichletEta_neg_one : dirichletEta (-1) = 1 / 4 := by
  have h := dirichletEta_neg_nat 1
  rw [Nat.cast_one, one_add_one_eq_two, riemannZeta_neg_one] at h
  rw [h]
  norm_num

/-- The real part of $\eta(-1)$ equals $1 / 4$. -/
theorem dirichletEta_neg_one_re : (dirichletEta (-1)).re = 1 / 4 := by
  rw [dirichletEta_neg_one]; norm_num

/-- The imaginary part of $\eta(-1)$ is $0$. -/
theorem dirichletEta_neg_one_im : (dirichletEta (-1)).im = 0 := by
  rw [dirichletEta_neg_one]; norm_num

/-- At $s = -3$, the Dirichlet eta function takes the value $\eta(-3) = -1 / 8$. -/
theorem dirichletEta_neg_three : dirichletEta (-3) = -1 / 8 := by
  have h := dirichletEta_neg_nat 3
  rw [show (-(3 : ℕ) : ℂ) = -3 by norm_num, riemannZeta_neg_three] at h
  rw [h]
  norm_num

/-- The real part of $\eta(-3)$ equals $-1 / 8$. -/
theorem dirichletEta_neg_three_re : (dirichletEta (-3)).re = -1 / 8 := by
  rw [dirichletEta_neg_three]; norm_num

/-- The imaginary part of $\eta(-3)$ is $0$. -/
theorem dirichletEta_neg_three_im : (dirichletEta (-3)).im = 0 := by
  rw [dirichletEta_neg_three]; norm_num

/-- For any complex number $s \neq 1$, the negative of `dirichletEta` equals
$(2^{1 - s} - 1)\zeta(s)$. -/
theorem neg_dirichletEta_eq_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    -dirichletEta s = ((2 : ℂ) ^ (1 - s) - 1) * riemannZeta s := by
  rw [dirichletEta_eq_of_ne_one hs]; ring

/-- At any nonpositive integer $-n$ ($n \in \mathbb{N}$),
$-\eta(-n) = (1 - 2^{n + 1})\frac{B'_{n + 1}}{n + 1}$. -/
theorem neg_dirichletEta_neg_nat (n : ℕ) :
    -dirichletEta (-(n : ℂ)) =
      (1 - (2 : ℂ) ^ (n + 1)) * ((bernoulli' (n + 1) : ℂ) / (n + 1)) := by
  rw [dirichletEta_neg_nat_eq_bernoulli]; ring

/-- At any negative odd integer $-1 - 2m$ ($m \in \mathbb{N}$),
$-\eta(-1 - 2m) = (1 - 2^{2m + 2})\frac{B_{2m + 2}}{2m + 2}$. -/
theorem neg_dirichletEta_neg_two_mul_sub_one (m : ℕ) :
    -dirichletEta (-1 - 2 * (m : ℂ)) =
      (1 - (2 : ℂ) ^ (2 * m + 2)) * ((bernoulli (2 * m + 2) : ℂ) / (2 * m + 2)) := by
  rw [dirichletEta_neg_two_mul_sub_one]; ring

/-- At $s = -1$, $-\eta(-1) = -1 / 4$. -/
theorem neg_dirichletEta_neg_one : -dirichletEta (-1) = -1 / 4 := by
  rw [dirichletEta_neg_one]; norm_num

/-- Non-vacuity witness: $\eta(-1) = 1 / 4 \neq 0$. -/
theorem dirichletEta_neg_one_ne_zero : dirichletEta (-1) ≠ 0 := by
  rw [dirichletEta_neg_one]; norm_num

/-- Non-vacuity witness: $\eta(-3) = -1 / 8 \neq 0$. -/
theorem dirichletEta_neg_three_ne_zero : dirichletEta (-3) ≠ 0 := by
  rw [dirichletEta_neg_three]; norm_num

/-- Separation witness: $\eta(-1) \neq \eta(-3)$. -/
theorem dirichletEta_neg_one_ne_neg_three : dirichletEta (-1) ≠ dirichletEta (-3) := by
  rw [dirichletEta_neg_one, dirichletEta_neg_three]; norm_num

end NegativeIntegerValues

section ComplexDerivatives

open Complex Filter
open scoped ComplexConjugate Topology

/-- For every $s \in \mathbb{C}$, the entire factor $z \mapsto 1 - 2^{1 - z}$ has complex
derivative $(\log 2)\,2^{1 - s}$ at $z = s$. -/
theorem hasDerivAt_one_sub_two_cpow (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ 1 - (2 : ℂ) ^ (1 - z)) ((Real.log 2 : ℂ) * (2 : ℂ) ^ (1 - s)) s := by
  have h1 : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : ℂ)
  have h2 : HasDerivAt (fun z : ℂ ↦ (2 : ℂ) ^ (1 - z))
      (-((Real.log 2 : ℂ) * (2 : ℂ) ^ (1 - s))) s := by
    have hpow := h1.const_cpow (c := (2 : ℂ)) (.inl two_ne_zero)
    rw [← ofReal_ofNat, ← ofReal_log zero_le_two] at hpow
    simpa [mul_comm, mul_assoc] using hpow
  simpa using h2.const_sub (1 : ℂ)

/-- For every complex number $s \neq 1$, `dirichletEta` has complex derivative
$(\log 2)\,2^{1 - s}\zeta(s) + (1 - 2^{1 - s})\zeta'(s)$ at $s$. -/
theorem hasDerivAt_dirichletEta_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    HasDerivAt dirichletEta
      ((Real.log 2 : ℂ) * (2 : ℂ) ^ (1 - s) * riemannZeta s +
        (1 - (2 : ℂ) ^ (1 - s)) * deriv riemannZeta s) s := by
  have hprod :
      HasDerivAt (fun z : ℂ ↦ (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z)
        ((Real.log 2 : ℂ) * (2 : ℂ) ^ (1 - s) * riemannZeta s +
          (1 - (2 : ℂ) ^ (1 - s)) * deriv riemannZeta s) s :=
    (hasDerivAt_one_sub_two_cpow s).mul (differentiableAt_riemannZeta hs).hasDerivAt
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hs] with z hz using dirichletEta_eq_of_ne_one hz

/-- Derivative formula for `dirichletEta` away from $s = 1$:
$\eta'(s) = (\log 2)\,2^{1 - s}\zeta(s) + (1 - 2^{1 - s})\zeta'(s)$. -/
theorem deriv_dirichletEta_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    deriv dirichletEta s =
      (Real.log 2 : ℂ) * (2 : ℂ) ^ (1 - s) * riemannZeta s +
        (1 - (2 : ℂ) ^ (1 - s)) * deriv riemannZeta s :=
  (hasDerivAt_dirichletEta_of_ne_one hs).deriv

/-- Schwarz reflection symmetry for the derivative of the Dirichlet eta function:
$\eta'(\overline{s}) = \overline{\eta'(s)}$ for every $s \in \mathbb{C}$. -/
theorem deriv_dirichletEta_conj (s : ℂ) :
    deriv dirichletEta (starRingEnd ℂ s) = starRingEnd ℂ (deriv dirichletEta s) := by
  have hcomp : conj ∘ dirichletEta ∘ conj = dirichletEta := by
    ext z; simp [dirichletEta_conj]
  have h := congrArg (fun f : ℂ → ℂ ↦ f (conj s)) (deriv_conj_conj (f := dirichletEta))
  simpa [hcomp] using h

/-- For every real number $\sigma \in \mathbb{R}$, the derivative $\eta'(\sigma)$ has zero
imaginary part. -/
@[simp, grind =]
theorem deriv_dirichletEta_ofReal_im (σ : ℝ) : (deriv dirichletEta σ).im = 0 := by
  have h := deriv_dirichletEta_conj (σ : ℂ)
  rw [conj_ofReal] at h
  exact conj_eq_iff_im.mp h.symm

/-- Schwarz reflection symmetry for the derivative of the Riemann zeta function:
$\zeta'(\overline{s}) = \overline{\zeta'(s)}$ for every $s \in \mathbb{C}$. -/
theorem deriv_riemannZeta_conj (s : ℂ) :
    deriv riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (deriv riemannZeta s) := by
  have hcomp : conj ∘ riemannZeta ∘ conj = riemannZeta := by
    ext z; simp [riemannZeta_conj]
  have h := congrArg (fun f : ℂ → ℂ ↦ f (conj s)) (deriv_conj_conj (f := riemannZeta))
  simpa [hcomp] using h

/-- For every real number $\sigma \in \mathbb{R}$, the derivative $\zeta'(\sigma)$ has zero
imaginary part. -/
@[simp, grind =]
theorem deriv_riemannZeta_ofReal_im (σ : ℝ) : (deriv riemannZeta σ).im = 0 := by
  have h := deriv_riemannZeta_conj (σ : ℂ)
  rw [conj_ofReal] at h
  exact conj_eq_iff_im.mp h.symm

/-- Derivative of `dirichletEta` at any nonpositive integer $-n$ ($n \in \mathbb{N}$):
$\eta'(-n) = (\log 2)\,2^{n + 1}\zeta(-n) + (1 - 2^{n + 1})\zeta'(-n)$. -/
theorem deriv_dirichletEta_neg_nat (n : ℕ) :
    deriv dirichletEta (-(n : ℂ)) =
      (Real.log 2 : ℂ) * (2 : ℂ) ^ (n + 1) * riemannZeta (-(n : ℂ)) +
        (1 - (2 : ℂ) ^ (n + 1)) * deriv riemannZeta (-(n : ℂ)) := by
  have hpow : (2 : ℂ) ^ (1 - -(n : ℂ)) = (2 : ℂ) ^ (n + 1) := by
    rw [sub_neg_eq_add, add_comm, ← Nat.cast_add_one, cpow_natCast]
  rw [deriv_dirichletEta_of_ne_one (neg_natCast_ne_one n), hpow]

/-- Real part of the derivative of `dirichletEta` at any nonpositive integer $-n$
($n \in \mathbb{N}$):
$\mathrm{Re}\,\eta'(-n) = (\log 2)\,2^{n + 1}\mathrm{Re}\,\zeta(-n) +
(1 - 2^{n + 1})\mathrm{Re}\,\zeta'(-n)$. -/
theorem deriv_dirichletEta_neg_nat_re (n : ℕ) :
    (deriv dirichletEta (-(n : ℂ))).re =
      Real.log 2 * (2 : ℝ) ^ (n + 1) * (riemannZeta (-(n : ℂ))).re +
        (1 - (2 : ℝ) ^ (n + 1)) * (deriv riemannZeta (-(n : ℂ))).re := by
  have hc1 : (Real.log 2 : ℂ) * (2 : ℂ) ^ (n + 1) =
      ((Real.log 2 * (2 : ℝ) ^ (n + 1) : ℝ) : ℂ) := by push_cast; rfl
  have hc2 : (1 : ℂ) - (2 : ℂ) ^ (n + 1) = ((1 - (2 : ℝ) ^ (n + 1) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [deriv_dirichletEta_neg_nat, add_re, hc1, re_ofReal_mul, hc2, re_ofReal_mul]

/-- Derivative of `dirichletEta` at negative odd integers $-1 - 2m$ ($m \in \mathbb{N}$):
$\eta'(-1 - 2m) = (1 - 2^{2m + 2})\zeta'(-1 - 2m) -
(\log 2)\,2^{2m + 2}\frac{B_{2m + 2}}{2m + 2}$. -/
theorem deriv_dirichletEta_neg_two_mul_sub_one (m : ℕ) :
    deriv dirichletEta (-1 - 2 * (m : ℂ)) =
      (1 - (2 : ℂ) ^ (2 * m + 2)) * deriv riemannZeta (-1 - 2 * (m : ℂ)) -
        (Real.log 2 : ℂ) * (2 : ℂ) ^ (2 * m + 2) *
          ((bernoulli (2 * m + 2) : ℂ) / (2 * m + 2)) := by
  have hcast : -1 - 2 * (m : ℂ) = -((2 * m + 1 : ℕ) : ℂ) := by push_cast; ring
  have hpow : 2 * m + 1 + 1 = 2 * m + 2 := by omega
  rw [hcast, deriv_dirichletEta_neg_nat, hpow, ← hcast, riemannZeta_neg_two_mul_sub_one]
  ring

/-- Real part of the derivative of `dirichletEta` at negative odd integers $-1 - 2m$
($m \in \mathbb{N}$). -/
theorem deriv_dirichletEta_neg_two_mul_sub_one_re (m : ℕ) :
    (deriv dirichletEta (-1 - 2 * (m : ℂ))).re =
      (1 - (2 : ℝ) ^ (2 * m + 2)) * (deriv riemannZeta (-1 - 2 * (m : ℂ))).re -
        Real.log 2 * (2 : ℝ) ^ (2 * m + 2) * ((bernoulli (2 * m + 2) : ℝ) / (2 * m + 2)) := by
  have hc1 : (1 : ℂ) - (2 : ℂ) ^ (2 * m + 2) = ((1 - (2 : ℝ) ^ (2 * m + 2) : ℝ) : ℂ) := by
    push_cast; rfl
  have hc2 :
      (Real.log 2 : ℂ) * (2 : ℂ) ^ (2 * m + 2) * ((bernoulli (2 * m + 2) : ℂ) / (2 * m + 2)) =
        ((Real.log 2 * (2 : ℝ) ^ (2 * m + 2) *
          ((bernoulli (2 * m + 2) : ℝ) / (2 * m + 2)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [deriv_dirichletEta_neg_two_mul_sub_one, sub_re, hc1, re_ofReal_mul, hc2, ofReal_re]

/-- Derivative of `dirichletEta` at $s = -1$ in terms of $\zeta(-1)$ and $\zeta'(-1)$:
$\eta'(-1) = (\log 16)\zeta(-1) - 3\zeta'(-1)$. -/
theorem deriv_dirichletEta_neg_one :
    deriv dirichletEta (-1) =
      (Real.log 16 : ℂ) * riemannZeta (-1) - 3 * deriv riemannZeta (-1) := by
  have h := deriv_dirichletEta_neg_nat 1
  rw [Nat.cast_one, one_add_one_eq_two] at h
  have hlog : (Real.log 2 : ℂ) * (2 : ℂ) ^ 2 = (Real.log 16 : ℂ) := by
    have hr : Real.log 2 * (2 : ℝ) ^ 2 = Real.log 16 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; push_cast; ring
    exact_mod_cast hr
  rw [h, hlog]
  ring

/-- Explicit value form of $\eta'(-1)$:
$\eta'(-1) = -\frac{\log 16}{12} - 3\zeta'(-1)$. -/
theorem deriv_dirichletEta_neg_one_eq :
    deriv dirichletEta (-1) = -(Real.log 16 : ℂ) / 12 - 3 * deriv riemannZeta (-1) := by
  rw [deriv_dirichletEta_neg_one, riemannZeta_neg_one]; ring

/-- For any complex number $s \neq 1$, $z \mapsto -\eta(z)$ has complex derivative
$(2^{1 - s} - 1)\zeta'(s) - (\log 2)\,2^{1 - s}\zeta(s)$ at $s$. -/
theorem hasDerivAt_neg_dirichletEta_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    HasDerivAt (fun z : ℂ ↦ -dirichletEta z)
      (((2 : ℂ) ^ (1 - s) - 1) * deriv riemannZeta s -
        (Real.log 2 : ℂ) * (2 : ℂ) ^ (1 - s) * riemannZeta s) s := by
  have h := (hasDerivAt_dirichletEta_of_ne_one hs).fun_neg
  convert h using 1
  ring

/-- Derivative formula for $z \mapsto -\eta(z)$ away from $s = 1$:
$(-\eta)'(s) = (2^{1 - s} - 1)\zeta'(s) - (\log 2)\,2^{1 - s}\zeta(s)$. -/
theorem deriv_neg_dirichletEta_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    deriv (fun z : ℂ ↦ -dirichletEta z) s =
      ((2 : ℂ) ^ (1 - s) - 1) * deriv riemannZeta s -
        (Real.log 2 : ℂ) * (2 : ℂ) ^ (1 - s) * riemannZeta s :=
  (hasDerivAt_neg_dirichletEta_of_ne_one hs).deriv

/-- For any complex number $s \neq 1$, $z \mapsto (2^{1 - z} - 1)\zeta(z)$ has complex derivative
$(2^{1 - s} - 1)\zeta'(s) - (\log 2)\,2^{1 - s}\zeta(s)$ at $s$. -/
theorem hasDerivAt_two_cpow_sub_one_mul_riemannZeta {s : ℂ} (hs : s ≠ 1) :
    HasDerivAt (fun z : ℂ ↦ ((2 : ℂ) ^ (1 - z) - 1) * riemannZeta z)
      (((2 : ℂ) ^ (1 - s) - 1) * deriv riemannZeta s -
        (Real.log 2 : ℂ) * (2 : ℂ) ^ (1 - s) * riemannZeta s) s := by
  refine (hasDerivAt_neg_dirichletEta_of_ne_one hs).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hs] with z hz using (neg_dirichletEta_eq_of_ne_one hz).symm

/-- For every $s \neq 1$, the complex derivative of $z \mapsto (2^{1 - z} - 1)\zeta(z)$ at $s$
agrees with the derivative of $z \mapsto -\eta(z)$ at $s$. -/
theorem deriv_two_cpow_sub_one_mul_riemannZeta_eq_neg_dirichletEta {s : ℂ} (hs : s ≠ 1) :
    deriv (fun z : ℂ ↦ ((2 : ℂ) ^ (1 - z) - 1) * riemannZeta z) s =
      deriv (fun z : ℂ ↦ -dirichletEta z) s := by
  rw [(hasDerivAt_two_cpow_sub_one_mul_riemannZeta hs).deriv, deriv_neg_dirichletEta_of_ne_one hs]

/-- Derivative of $-\eta$ at $s = -1$ in terms of $\zeta'(-1)$ and $\zeta(-1)$:
$(-\eta)'(-1) = 3\zeta'(-1) - (\log 16)\zeta(-1)$. -/
theorem deriv_neg_dirichletEta_neg_one :
    deriv (fun z : ℂ ↦ -dirichletEta z) (-1) =
      3 * deriv riemannZeta (-1) - (Real.log 16 : ℂ) * riemannZeta (-1) := by
  rw [deriv.fun_neg, deriv_dirichletEta_neg_one]; ring

/-- Explicit value form of $(-\eta)'(-1)$:
$(-\eta)'(-1) = 3\zeta'(-1) + \frac{\log 16}{12}$. -/
theorem deriv_neg_dirichletEta_neg_one_eq :
    deriv (fun z : ℂ ↦ -dirichletEta z) (-1) =
      3 * deriv riemannZeta (-1) + (Real.log 16 : ℂ) / 12 := by
  rw [deriv_neg_dirichletEta_neg_one, riemannZeta_neg_one]; ring

/-- Köhler–Rössler / Gillet–Soulé linear combination for $-\eta$ at $s = -1$:
$2(-\eta)'(-1) + (-\eta)(-1) = 6\zeta'(-1) + (3 - 2\log 16)\zeta(-1)$. -/
theorem two_mul_deriv_neg_dirichletEta_add_neg_dirichletEta_neg_one :
    2 * deriv (fun z : ℂ ↦ -dirichletEta z) (-1) + (-dirichletEta (-1)) =
      6 * deriv riemannZeta (-1) + (3 - 2 * (Real.log 16 : ℂ)) * riemannZeta (-1) := by
  rw [deriv_neg_dirichletEta_neg_one, neg_dirichletEta_neg_one, riemannZeta_neg_one]; ring

/-- Real-part form of the $s = -1$ linear combination for $-\eta$:
$2\,\mathrm{Re}\,(-\eta)'(-1) + \mathrm{Re}\,(-\eta)(-1) =
6\,\mathrm{Re}\,\zeta'(-1) - \frac{1}{4} + \frac{2}{3}\log 2$. -/
theorem two_mul_deriv_neg_dirichletEta_add_neg_dirichletEta_neg_one_re :
    2 * (deriv (fun z : ℂ ↦ -dirichletEta z) (-1)).re + (-dirichletEta (-1)).re =
      6 * (deriv riemannZeta (-1)).re - 1 / 4 + 2 / 3 * Real.log 2 := by
  have hlog : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num
  have h := congrArg Complex.re two_mul_deriv_neg_dirichletEta_add_neg_dirichletEta_neg_one
  have hre : (riemannZeta (-1)).re = -1 / 12 := by rw [riemannZeta_neg_one]; norm_num
  have hc1 : (3 - 2 * (Real.log 16 : ℂ)) = ((3 - 2 * Real.log 16 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [add_re, add_re, hc1, re_ofReal_mul, hre, hlog,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, re_ofReal_mul,
    show (6 : ℂ) = ((6 : ℝ) : ℂ) by norm_num, re_ofReal_mul] at h
  linarith

end ComplexDerivatives

end PaperLib.DirichletEta
