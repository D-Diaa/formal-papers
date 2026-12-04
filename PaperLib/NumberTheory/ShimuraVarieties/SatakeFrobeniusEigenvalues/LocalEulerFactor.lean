module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unramified Local Euler Factors, Analytic-to-Motivic Shifts, and Rankin–Selberg Positivity

This module develops the analytic and algebraic theory of unramified degree-$n$ local Euler
denominators and local $L$-factors attached to complex Satake parameters $\alpha \in \mathbb{C}^n$
and geometric Frobenius eigenvalues $\beta \in \mathbb{C}^n$ at a prime-power residue cardinality
$q > 1$, together with tempered right half-plane bounds, contragredient conjugation symmetry,
Rankin–Selberg self-convolution positivity on the positive real axis, concrete rank-$1$ and
rank-$2$ witnesses, and sharpness of the temperedness hypothesis:

1. **Unramified Dirichlet uniformizer**: `qNegS q s = exp(-s log q)` defines an entire exponential
   uniformizer satisfying `qNegS q 0 = 1`, `qNegS q (s₁ + s₂) = qNegS q s₁ * qNegS q s₂`,
   `qNegS q (-s) = (qNegS q s)⁻¹`, `‖qNegS q s‖ = q ^ (-s.re)` for `0 < q`, conjugation covariance
   `star (qNegS q s) = qNegS q (star s)`, and `qNegS q s = (q : ℂ) ^ (-s)` for `0 < q`.
2. **Automorphic and motivic local $L$-factors and the Harris–Taylor shift**: `eulerDenom`,
   `localLFactor`, `geomFrobLFactor`, `reciprocalSatakePoly`, and `satakeCharPoly` connect Euler
   denominators to reciprocal and monic Satake characteristic polynomials and establish the
   analytic-to-motivic shift `s ↦ s + (n - 1) / 2` under `β i = q^{(n - 1) / 2} α i`.
3. **Temperedness (`IsUnitCircleTuple`) and pole-free half-plane bounds**: when `‖α i‖ = 1` for
   all `i`, `1 < q`, and `0 < s.re`, each linear factor satisfies
   `1 - q ^ (-s.re) ≤ ‖1 - α i * qNegS q s‖ ≤ 1 + q ^ (-s.re)` and admits a convergent geometric
   Dirichlet series, yielding `(1 - q ^ (-s.re)) ^ n ≤ ‖eulerDenom α q s‖ ≤ (1 + q ^ (-s.re)) ^ n`,
   non-vanishing and pole-freeness on `0 < s.re`, and motivic non-vanishing on
   `(n - 1) / 2 < s.re`.
4. **Contragredient symmetry and Rankin–Selberg self-convolution positivity**: under
   `IsUnitCircleTuple α`, contragredient inversion `(α i)⁻¹ = star (α i)` gives
   `eulerDenom (fun i ↦ (α i)⁻¹) q (star s) = star (eulerDenom α q s)`, while the degree-$n^2$
   Rankin–Selberg denominator `rankinSelbergDenom α q s` factors on the positive real axis
   `s = (σ : ℂ)` (`0 < σ`, `1 < q`) into positive diagonal factors `1 - q ^ (-σ)` and positive
   conjugate-pair squared norms, proving `.im = 0` and `0 < .re` for both `rankinSelbergDenom` and
   `rankinSelbergLFactor`.
5. **Unconditional producers, rank-$1$/rank-$2$ witnesses, and sharpness**: concrete tempered
   producers `trivialSatake`, `phaseSatake`, `conjugatePhasePair`, and `cmInertPair` instantiate
   Riemann/Dirichlet and quadratic/CM local factors, whereas the non-tempered pair
   `nonTemperedPair q = ![q^{1/2}, q^{-1/2}]` vanishes at `s = 1 / 2` inside `0 < s.re`.

## Main declarations

- Uniformizer: `ShimuraVarieties.LocalEulerFactor.qNegS`,
  `ShimuraVarieties.LocalEulerFactor.qNegS_eq_cpow`,
  `ShimuraVarieties.LocalEulerFactor.norm_qNegS`,
  `ShimuraVarieties.LocalEulerFactor.qNegS_add`.
- Local Euler factors and polynomial bridges:
  `ShimuraVarieties.LocalEulerFactor.eulerDenom`,
  `ShimuraVarieties.LocalEulerFactor.localLFactor`,
  `ShimuraVarieties.LocalEulerFactor.geomFrobLFactor`,
  `ShimuraVarieties.LocalEulerFactor.reciprocalSatakePoly`,
  `ShimuraVarieties.LocalEulerFactor.satakeCharPoly`,
  `ShimuraVarieties.LocalEulerFactor.eulerDenom_eq_eval_prod`,
  `ShimuraVarieties.LocalEulerFactor.qNegS_neg_pow_mul_eulerDenom_eq_eval`,
  `ShimuraVarieties.LocalEulerFactor.geomFrobLFactor_shift_eq_localLFactor`,
  `ShimuraVarieties.LocalEulerFactor.geomFrobLFactor_eq_localLFactor_sub_shift`.
- Tempered half-plane bounds: `ShimuraVarieties.LocalEulerFactor.IsUnitCircleTuple`,
  `ShimuraVarieties.LocalEulerFactor.lower_bound_norm_eulerDenom`,
  `ShimuraVarieties.LocalEulerFactor.upper_bound_norm_eulerDenom`,
  `ShimuraVarieties.LocalEulerFactor.eulerDenom_ne_zero_of_re_pos`,
  `ShimuraVarieties.LocalEulerFactor.localLFactor_ne_zero_of_re_pos`,
  `ShimuraVarieties.LocalEulerFactor.norm_localLFactor_le`,
  `ShimuraVarieties.LocalEulerFactor.geomFrobLFactor_ne_zero_of_re_gt`.
- Contragredient and Rankin–Selberg positivity:
  `ShimuraVarieties.LocalEulerFactor.eulerDenom_inv_star`,
  `ShimuraVarieties.LocalEulerFactor.localLFactor_inv_star`,
  `ShimuraVarieties.LocalEulerFactor.rankinSelbergDenom`,
  `ShimuraVarieties.LocalEulerFactor.rankinSelbergLFactor`,
  `ShimuraVarieties.LocalEulerFactor.rankinSelbergDenom_ofReal_im_and_re_pos`,
  `ShimuraVarieties.LocalEulerFactor.rankinSelbergLFactor_ofReal_im_and_re_pos`.
- Witnesses and sharpness: `ShimuraVarieties.LocalEulerFactor.trivialSatake`,
  `ShimuraVarieties.LocalEulerFactor.phaseSatake`,
  `ShimuraVarieties.LocalEulerFactor.conjugatePhasePair`,
  `ShimuraVarieties.LocalEulerFactor.cmInertPair`,
  `ShimuraVarieties.LocalEulerFactor.nonTemperedPair`,
  `ShimuraVarieties.LocalEulerFactor.eulerDenom_nonTemperedPair_half_eq_zero`.

## Source correspondence

- M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Annals
  of Mathematics Studies 151, Princeton University Press (2001), Ch. I §I.3, Ch. V §V.4, Ch. VII;
  H. Jacquet, I. I. Piatetski-Shapiro, and J. A. Shalika, *Rankin–Selberg convolutions*, Amer. J.
  Math. 105 (1983), 367–464.
-/

@[expose] public section

namespace ShimuraVarieties.LocalEulerFactor

open Finset Polynomial
open scoped ComplexConjugate

/-! ### 1. Unramified Dirichlet Uniformizer $q^{-s}$ -/

/-- The unramified complex Dirichlet uniformizer $q^{-s} = \exp(-s \log q)$ attached to a real base
$q$ and complex exponent $s \in \mathbb{C}$. Defining $q^{-s}$ via `Complex.exp` avoids branch-cut
discontinuities and gives an entire multiplicative function of $s$ for every real $q$. -/
noncomputable def qNegS (q : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-s * (Real.log q : ℂ))

/-- Simp unfolding of `qNegS` as `Complex.exp (-s * (Real.log q : ℂ))`. -/
@[simp]
theorem qNegS_def (q : ℝ) (s : ℂ) : qNegS q s = Complex.exp (-s * (Real.log q : ℂ)) := rfl

/-- At $s = 0$, the uniformizer `qNegS q 0` evaluates to $1$ for every $q \in \mathbb{R}$. -/
theorem qNegS_zero (q : ℝ) : qNegS q 0 = 1 := by simp

/-- At base $q = 1$, `qNegS 1 s = 1` for every $s \in \mathbb{C}$. -/
theorem qNegS_one_left (s : ℂ) : qNegS 1 s = 1 := by simp

/-- The exponential uniformizer `qNegS q s` never vanishes. -/
theorem qNegS_ne_zero (q : ℝ) (s : ℂ) : qNegS q s ≠ 0 := by
  rw [qNegS_def]
  exact Complex.exp_ne_zero (-s * (Real.log q : ℂ))

/-- Exact additive-to-multiplicative law `qNegS q (s₁ + s₂) = qNegS q s₁ * qNegS q s₂` for all
$q \in \mathbb{R}$ and $s_1, s_2 \in \mathbb{C}$. -/
theorem qNegS_add (q : ℝ) (s₁ s₂ : ℂ) : qNegS q (s₁ + s₂) = qNegS q s₁ * qNegS q s₂ := by
  rw [qNegS_def, qNegS_def, qNegS_def, ← Complex.exp_add]
  congr 1
  ring

/-- Negating the complex parameter inverts `qNegS`: `qNegS q (-s) = (qNegS q s)⁻¹`. -/
theorem qNegS_neg (q : ℝ) (s : ℂ) : qNegS q (-s) = (qNegS q s)⁻¹ := by
  rw [qNegS_def, qNegS_def, ← Complex.exp_neg]
  congr 1
  ring

/-- Product cancellation `qNegS q s * qNegS q (-s) = 1` for all $q \in \mathbb{R}$ and
$s \in \mathbb{C}$. -/
theorem qNegS_mul_neg (q : ℝ) (s : ℂ) : qNegS q s * qNegS q (-s) = 1 := by
  rw [qNegS_neg]
  exact mul_inv_cancel₀ (qNegS_ne_zero q s)

/-- Subtraction law `qNegS q (s₁ - s₂) = qNegS q s₁ / qNegS q s₂` for all $q \in \mathbb{R}$ and
$s_1, s_2 \in \mathbb{C}$. -/
theorem qNegS_sub (q : ℝ) (s₁ s₂ : ℂ) : qNegS q (s₁ - s₂) = qNegS q s₁ / qNegS q s₂ := by
  rw [sub_eq_add_neg, qNegS_add, qNegS_neg, div_eq_mul_inv]

/-- Natural-number multiple law `qNegS q (k * s) = (qNegS q s) ^ k` for every $k \in \mathbb{N}$. -/
theorem qNegS_natCast_mul (q : ℝ) (k : ℕ) (s : ℂ) : qNegS q ((k : ℂ) * s) = (qNegS q s) ^ k := by
  rw [qNegS_def, qNegS_def, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Doubling specialization `qNegS q (2 * s) = (qNegS q s) ^ 2`. -/
theorem qNegS_two_mul (q : ℝ) (s : ℂ) : qNegS q (2 * s) = (qNegS q s) ^ 2 := by
  have hcast : (2 : ℂ) * s = ((2 : ℕ) : ℂ) * s := by norm_num
  rw [hcast, qNegS_natCast_mul]

/-- Complex conjugation commutes with `qNegS`: `star (qNegS q s) = qNegS q (star s)`. -/
theorem star_qNegS (q : ℝ) (s : ℂ) : star (qNegS q s) = qNegS q (star s) := by
  rw [qNegS_def, qNegS_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal]

/-- For every strictly positive real base $0 < q$, `qNegS q s` coincides with the principal-branch
complex power `(q : ℂ) ^ (-s)`. -/
theorem qNegS_eq_cpow {q : ℝ} (hq : 0 < q) (s : ℂ) : qNegS q s = (q : ℂ) ^ (-s) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [qNegS_def, Complex.cpow_def_of_ne_zero hq_ne, ← Complex.ofReal_log hq.le]
  congr 1
  ring

/-- On the real axis $s = \sigma \in \mathbb{R}$ with $0 < q$, `qNegS q (σ : ℂ)` equals the cast of
the real power `q ^ (-σ)`. -/
theorem qNegS_ofReal_eq_rpow {q : ℝ} (hq : 0 < q) (σ : ℝ) :
    qNegS q (σ : ℂ) = ((q ^ (-σ) : ℝ) : ℂ) := by
  rw [qNegS_def, Real.rpow_def_of_pos hq (-σ)]
  have harg : -(σ : ℂ) * (Real.log q : ℂ) = ((Real.log q * (-σ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, Complex.ofReal_exp]

/-- On the real axis $s = \sigma \in \mathbb{R}$, `qNegS q (σ : ℂ)` has zero imaginary part for
every $q \in \mathbb{R}$. -/
theorem qNegS_ofReal_im (q σ : ℝ) : (qNegS q (σ : ℂ)).im = 0 := by
  rw [qNegS_def]
  have harg : -(σ : ℂ) * (Real.log q : ℂ) = ((-σ * Real.log q : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, ← Complex.ofReal_exp, Complex.ofReal_im]

/-- On the real axis $s = \sigma \in \mathbb{R}$ with $0 < q$, the real part of `qNegS q (σ : ℂ)`
is `q ^ (-σ)`. -/
theorem qNegS_ofReal_re {q : ℝ} (hq : 0 < q) (σ : ℝ) : (qNegS q (σ : ℂ)).re = q ^ (-σ) := by
  rw [qNegS_ofReal_eq_rpow hq σ, Complex.ofReal_re]

/-- Exact norm identity `‖qNegS q s‖ = q ^ (-s.re)` for every $0 < q$ and $s \in \mathbb{C}$. -/
theorem norm_qNegS {q : ℝ} (hq : 0 < q) (s : ℂ) : ‖qNegS q s‖ = q ^ (-s.re) := by
  rw [qNegS_def, Complex.norm_exp, Real.rpow_def_of_pos hq (-s.re)]
  congr 1
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- For $1 < q$ and $0 < \sigma$, the real power $q^{-\sigma}$ satisfies $q^{-\sigma} < 1$. -/
theorem rpow_neg_lt_one {q : ℝ} (hq : 1 < q) {σ : ℝ} (hσ : 0 < σ) : q ^ (-σ) < 1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [Real.rpow_def_of_pos hq0 (-σ), Real.exp_lt_one_iff]
  exact mul_neg_of_pos_of_neg (Real.log_pos hq) (neg_lt_zero.mpr hσ)

/-- Strict contraction `‖qNegS q s‖ < 1` on the open right half-plane `0 < s.re` when `1 < q`. -/
theorem norm_qNegS_lt_one {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) : ‖qNegS q s‖ < 1 := by
  rw [norm_qNegS (zero_lt_one.trans hq) s]
  exact rpow_neg_lt_one hq hs

/-! ### 2. Automorphic and Motivic Unramified Local $L$-Factors and the Analytic-to-Motivic Shift -/

/-- Unramified degree-$n$ Euler denominator
$D(\alpha, q, s) = \prod_{i=0}^{n-1} (1 - \alpha_i q^{-s})$ attached to a complex Satake tuple
`α : Fin n → ℂ`. -/
noncomputable def eulerDenom {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  ∏ i : Fin n, (1 - α i * qNegS q s)

/-- Simp unfolding of `eulerDenom`. -/
@[simp]
theorem eulerDenom_def {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    eulerDenom α q s = ∏ i : Fin n, (1 - α i * qNegS q s) := rfl

/-- Automorphic (analytic) unramified degree-$n$ local $L$-factor
$L(\alpha, q, s) = \bigl(\prod_{i=0}^{n-1} (1 - \alpha_i q^{-s})\bigr)^{-1}$. -/
noncomputable def localLFactor {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  (eulerDenom α q s)⁻¹

/-- Simp unfolding of `localLFactor` as `(eulerDenom α q s)⁻¹`. -/
@[simp]
theorem localLFactor_def {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    localLFactor α q s = (eulerDenom α q s)⁻¹ := rfl

/-- Motivic (geometric Frobenius) unramified degree-$n$ local $L$-factor
$L_{\mathrm{mot}}(\beta, q, s) = \bigl(\prod_{i=0}^{n-1} (1 - \beta_i q^{-s})\bigr)^{-1}$ attached
to geometric Frobenius eigenvalues `β : Fin n → ℂ`. -/
noncomputable def geomFrobLFactor {n : ℕ} (β : Fin n → ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  (∏ i : Fin n, (1 - β i * qNegS q s))⁻¹

/-- Simp unfolding of `geomFrobLFactor`. -/
@[simp]
theorem geomFrobLFactor_def {n : ℕ} (β : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    geomFrobLFactor β q s = (∏ i : Fin n, (1 - β i * qNegS q s))⁻¹ := rfl

/-- Reciprocal Satake polynomial $\prod_{i=0}^{n-1} (1 - \alpha_i X) \in \mathbb{C}[X]$ whose
evaluation at $X = q^{-s}$ recovers `eulerDenom α q s`. -/
noncomputable def reciprocalSatakePoly {n : ℕ} (α : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i : Fin n, (1 - Polynomial.C (α i) * Polynomial.X)

/-- Simp unfolding of `reciprocalSatakePoly`. -/
@[simp]
theorem reciprocalSatakePoly_def {n : ℕ} (α : Fin n → ℂ) :
    reciprocalSatakePoly α = ∏ i : Fin n, (1 - Polynomial.C (α i) * Polynomial.X) := rfl

/-- Monic Satake characteristic polynomial $\prod_{i=0}^{n-1} (X - \alpha_i) \in \mathbb{C}[X]$. -/
noncomputable def satakeCharPoly {n : ℕ} (α : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))

/-- Simp unfolding of `satakeCharPoly`. -/
@[simp]
theorem satakeCharPoly_def {n : ℕ} (α : Fin n → ℂ) :
    satakeCharPoly α = ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i)) := rfl

/-- Direct structural agreement `geomFrobLFactor β q s = localLFactor β q s` at identical
eigenvalue tuples. -/
theorem geomFrobLFactor_eq_localLFactor {n : ℕ} (β : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    geomFrobLFactor β q s = localLFactor β q s := by
  rw [geomFrobLFactor_def, localLFactor_def, eulerDenom_def]

/-- In rank zero, `eulerDenom α q s = 1`. -/
theorem eulerDenom_fin_zero (α : Fin 0 → ℂ) (q : ℝ) (s : ℂ) : eulerDenom α q s = 1 := by simp

/-- In rank zero, `localLFactor α q s = 1`. -/
theorem localLFactor_fin_zero (α : Fin 0 → ℂ) (q : ℝ) (s : ℂ) : localLFactor α q s = 1 := by simp

/-- Whenever `eulerDenom α q s ≠ 0`, `eulerDenom α q s * localLFactor α q s = 1`. -/
theorem eulerDenom_mul_localLFactor {n : ℕ} {α : Fin n → ℂ} {q : ℝ} {s : ℂ}
    (h : eulerDenom α q s ≠ 0) :
    eulerDenom α q s * localLFactor α q s = 1 := by
  rw [localLFactor_def]
  exact mul_inv_cancel₀ h

/-- Weyl-group permutation invariance of `eulerDenom` along any equivalence `Fin m ≃ Fin n`. -/
theorem eulerDenom_reindex {m n : ℕ} (e : Fin m ≃ Fin n) (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    eulerDenom (α ∘ e) q s = eulerDenom α q s := by
  rw [eulerDenom_def, eulerDenom_def]
  exact Fintype.prod_equiv e (fun i ↦ 1 - α (e i) * qNegS q s) (fun j ↦ 1 - α j * qNegS q s)
    (fun _ ↦ rfl)

/-- Weyl-group permutation invariance of `localLFactor` along any equivalence `Fin m ≃ Fin n`. -/
theorem localLFactor_reindex {m n : ℕ} (e : Fin m ≃ Fin n) (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    localLFactor (α ∘ e) q s = localLFactor α q s := by
  rw [localLFactor_def, localLFactor_def, eulerDenom_reindex e α q s]

/-- Multiplicativity of `eulerDenom` under concatenation `Fin.append` of Satake tuples
(isobaric/Langlands direct sum of unramified parameters). -/
theorem eulerDenom_append {m n : ℕ} (α₁ : Fin m → ℂ) (α₂ : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    eulerDenom (Fin.append α₁ α₂) q s = eulerDenom α₁ q s * eulerDenom α₂ q s := by
  rw [eulerDenom_def, eulerDenom_def, eulerDenom_def, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Multiplicativity of `localLFactor` under concatenation `Fin.append` of Satake tuples. -/
theorem localLFactor_append {m n : ℕ} (α₁ : Fin m → ℂ) (α₂ : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    localLFactor (Fin.append α₁ α₂) q s = localLFactor α₁ q s * localLFactor α₂ q s := by
  rw [localLFactor_def, localLFactor_def, localLFactor_def, eulerDenom_append, mul_inv]

/-- Complex translation $s \mapsto s + w$ absorbs $q^{-w}$ into the Satake parameters of
`eulerDenom`. -/
theorem eulerDenom_add_shift {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s w : ℂ) :
    eulerDenom α q (s + w) = eulerDenom (fun i ↦ α i * qNegS q w) q s := by
  rw [eulerDenom_def, eulerDenom_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [qNegS_add]
  ring

/-- Complex translation $s \mapsto s + w$ absorbs $q^{-w}$ into the Satake parameters of
`localLFactor`. -/
theorem localLFactor_add_shift {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s w : ℂ) :
    localLFactor α q (s + w) = localLFactor (fun i ↦ α i * qNegS q w) q s := by
  rw [localLFactor_def, localLFactor_def, eulerDenom_add_shift]

/-- `eulerDenom α q s` equals the evaluation of $\prod_i (1 - C(\alpha_i) X)$ at `qNegS q s`. -/
theorem eulerDenom_eq_eval_prod {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    eulerDenom α q s =
      Polynomial.eval (qNegS q s) (∏ i : Fin n, (1 - Polynomial.C (α i) * Polynomial.X)) := by
  rw [eulerDenom_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]

/-- `eulerDenom α q s` equals `Polynomial.eval (qNegS q s) (reciprocalSatakePoly α)`. -/
theorem eulerDenom_eq_eval_reciprocalSatakePoly {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    eulerDenom α q s = Polynomial.eval (qNegS q s) (reciprocalSatakePoly α) := by
  rw [reciprocalSatakePoly_def]
  exact eulerDenom_eq_eval_prod α q s

/-- Constant-term normalization `Polynomial.eval 0 (reciprocalSatakePoly α) = 1`. -/
theorem eval_zero_reciprocalSatakePoly {n : ℕ} (α : Fin n → ℂ) :
    Polynomial.eval 0 (reciprocalSatakePoly α) = 1 := by
  rw [reciprocalSatakePoly_def, Polynomial.eval_prod]
  simp

/-- Clearing $q^{-ns}$ turns `eulerDenom α q s` into the characteristic product
$\prod_{i=0}^{n-1} (q^s - \alpha_i)$ evaluated at $q^s = \mathrm{qNegS}\,q\,(-s)$. -/
theorem qNegS_neg_pow_mul_eulerDenom {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    (qNegS q (-s)) ^ n * eulerDenom α q s = ∏ i : Fin n, (qNegS q (-s) - α i) := by
  rw [eulerDenom_def]
  have hpow : (qNegS q (-s)) ^ n = ∏ _i : Fin n, qNegS q (-s) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  calc
    qNegS q (-s) * (1 - α i * qNegS q s) =
        qNegS q (-s) - α i * (qNegS q s * qNegS q (-s)) := by ring
    _ = qNegS q (-s) - α i := by rw [qNegS_mul_neg, mul_one]

/-- `(qNegS q (-s)) ^ n * eulerDenom α q s` equals evaluating $\prod_i (X - C(\alpha_i))$ at
`qNegS q (-s)`. -/
theorem qNegS_neg_pow_mul_eulerDenom_eq_eval {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    (qNegS q (-s)) ^ n * eulerDenom α q s =
      Polynomial.eval (qNegS q (-s)) (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))) := by
  rw [qNegS_neg_pow_mul_eulerDenom, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- `(qNegS q (-s)) ^ n * eulerDenom α q s` equals evaluating `satakeCharPoly α` at
`qNegS q (-s)`. -/
theorem qNegS_neg_pow_mul_eulerDenom_eq_eval_satakeCharPoly {n : ℕ} (α : Fin n → ℂ) (q : ℝ)
    (s : ℂ) :
    (qNegS q (-s)) ^ n * eulerDenom α q s =
      Polynomial.eval (qNegS q (-s)) (satakeCharPoly α) := by
  rw [satakeCharPoly_def]
  exact qNegS_neg_pow_mul_eulerDenom_eq_eval α q s

/-- Private cancellation helper for real half-integer Tate/motivic shifts $q^w \cdot q^{-w} = 1$. -/
private lemma ofReal_rpow_mul_qNegS_shift {q : ℝ} (hq : 0 < q) (w : ℝ) :
    ((q ^ w : ℝ) : ℂ) * qNegS q (w : ℂ) = 1 := by
  rw [qNegS_ofReal_eq_rpow hq w, ← Complex.ofReal_mul, ← Real.rpow_add hq, add_neg_cancel,
    Real.rpow_zero, Complex.ofReal_one]

/-- **Harris–Taylor Analytic-to-Motivic Denominator Shift** (`s ↦ s + (n - 1) / 2`): when
$\beta_i = q^{(n - 1) / 2} \alpha_i$ for $0 < q$, evaluating the motivic denominator at
$s + (n - 1) / 2$ recovers the automorphic denominator `eulerDenom α q s`. -/
theorem eulerDenom_motivic_shift {n : ℕ} {α β : Fin n → ℂ} {q : ℝ} (hq : 0 < q)
    (hβ : ∀ i : Fin n, β i = ((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * α i) (s : ℂ) :
    eulerDenom β q (s + (((n - 1 : ℕ) : ℂ) / 2)) = eulerDenom α q s := by
  rw [eulerDenom_def, eulerDenom_def]
  set w : ℝ := ((n - 1 : ℕ) : ℝ) / 2
  have hw_cast : (((n - 1 : ℕ) : ℂ) / 2) = (w : ℂ) := by simp [w]
  rw [hw_cast]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hβ i, qNegS_add]
  have hcancel : ((q ^ w : ℝ) : ℂ) * qNegS q (w : ℂ) = 1 := ofReal_rpow_mul_qNegS_shift hq w
  calc
    1 - ((q ^ w : ℝ) : ℂ) * α i * (qNegS q s * qNegS q (w : ℂ)) =
        1 - α i * qNegS q s * (((q ^ w : ℝ) : ℂ) * qNegS q (w : ℂ)) := by ring
    _ = 1 - α i * qNegS q s := by rw [hcancel, mul_one]

/-- **Harris–Taylor Analytic-to-Motivic Shift Identity** (`s ↦ s + (n - 1) / 2`): when
$\beta_i = q^{(n - 1) / 2} \alpha_i$ (`0 < q`), the motivic local $L$-factor evaluated at
$s + (n - 1) / 2$ equals the automorphic local $L$-factor `localLFactor α q s`. -/
theorem geomFrobLFactor_shift_eq_localLFactor {n : ℕ} {α β : Fin n → ℂ} {q : ℝ} (hq : 0 < q)
    (hβ : ∀ i : Fin n, β i = ((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * α i) (s : ℂ) :
    geomFrobLFactor β q (s + (((n - 1 : ℕ) : ℂ) / 2)) = localLFactor α q s := by
  rw [geomFrobLFactor_eq_localLFactor, localLFactor_def, localLFactor_def,
    eulerDenom_motivic_shift hq hβ s]

/-- **Inverse Motivic-to-Analytic Shift Identity** (`s ↦ s - (n - 1) / 2`): when
$\beta_i = q^{(n - 1) / 2} \alpha_i$ (`0 < q`), `geomFrobLFactor β q s` equals
`localLFactor α q (s - (n - 1) / 2)`. -/
theorem geomFrobLFactor_eq_localLFactor_sub_shift {n : ℕ} {α β : Fin n → ℂ} {q : ℝ} (hq : 0 < q)
    (hβ : ∀ i : Fin n, β i = ((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * α i) (s : ℂ) :
    geomFrobLFactor β q s = localLFactor α q (s - (((n - 1 : ℕ) : ℂ) / 2)) := by
  have h := geomFrobLFactor_shift_eq_localLFactor hq hβ (s - (((n - 1 : ℕ) : ℂ) / 2))
  rwa [sub_add_cancel] at h

/-- Signed-subtraction variant of `geomFrobLFactor_shift_eq_localLFactor` for positive rank
$1 \le n$, written with `((n : ℝ) - 1) / 2` and `((n : ℂ) - 1) / 2`. -/
theorem geomFrobLFactor_shift_eq_localLFactor_of_one_le {n : ℕ} (hn : 1 ≤ n) {α β : Fin n → ℂ}
    {q : ℝ} (hq : 0 < q)
    (hβ : ∀ i : Fin n, β i = ((q ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * α i) (s : ℂ) :
    geomFrobLFactor β q (s + (((n : ℂ) - 1) / 2)) = localLFactor α q s := by
  have hnat_r : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn]
  have hnat_c : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by simp [Nat.cast_sub hn]
  have hβ' : ∀ i : Fin n, β i = ((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * α i := by
    intro i
    rw [hnat_r]
    exact hβ i
  rw [← hnat_c]
  exact geomFrobLFactor_shift_eq_localLFactor hq hβ' s

/-! ### 3. Temperedness (`IsUnitCircleTuple`) and Zero-Free / Pole-Free Half-Plane Bounds -/

/-- Ramanujan–Petersson temperedness predicate asserting that every component of a degree-$n$
Satake tuple `α : Fin n → ℂ` lies on the complex unit circle `‖α i‖ = 1`. -/
def IsUnitCircleTuple {n : ℕ} (α : Fin n → ℂ) : Prop := ∀ i : Fin n, ‖α i‖ = 1

/-- Simp characterization of `IsUnitCircleTuple`. -/
@[simp]
theorem isUnitCircleTuple_iff {n : ℕ} (α : Fin n → ℂ) :
    IsUnitCircleTuple α ↔ ∀ i : Fin n, ‖α i‖ = 1 := Iff.rfl

/-- Every component of a unit-circle Satake tuple is nonzero. -/
theorem IsUnitCircleTuple.ne_zero {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α) (i : Fin n) :
    α i ≠ 0 := by
  intro h0
  have hnorm : ‖α i‖ = 1 := hα i
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- On the complex unit circle, `α i * star (α i) = 1`. -/
theorem IsUnitCircleTuple.mul_star_self {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α)
    (i : Fin n) : α i * star (α i) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', hα i]
  norm_num

/-- On the complex unit circle, the multiplicative inverse equals the complex conjugate:
`(α i)⁻¹ = star (α i)`. -/
theorem IsUnitCircleTuple.inv_eq_star {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α)
    (i : Fin n) : (α i)⁻¹ = star (α i) :=
  inv_eq_of_mul_eq_one_right (hα.mul_star_self i)

/-- Closure of `IsUnitCircleTuple` under componentwise complex conjugation. -/
theorem IsUnitCircleTuple.star_comp {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α) :
    IsUnitCircleTuple (fun i ↦ star (α i)) := by
  intro i
  rw [norm_star]
  exact hα i

/-- Closure of `IsUnitCircleTuple` under componentwise inversion. -/
theorem IsUnitCircleTuple.inv_comp {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α) :
    IsUnitCircleTuple (fun i ↦ (α i)⁻¹) := by
  intro i
  rw [norm_inv, hα i, inv_one]

/-- Closure of `IsUnitCircleTuple` under componentwise multiplication. -/
theorem IsUnitCircleTuple.mul {n : ℕ} {α₁ α₂ : Fin n → ℂ} (h₁ : IsUnitCircleTuple α₁)
    (h₂ : IsUnitCircleTuple α₂) : IsUnitCircleTuple (fun i ↦ α₁ i * α₂ i) := by
  intro i
  rw [norm_mul, h₁ i, h₂ i, mul_one]

/-- Closure of `IsUnitCircleTuple` under reindexing along `Fin m ≃ Fin n`. -/
theorem IsUnitCircleTuple.reindex {m n : ℕ} (e : Fin m ≃ Fin n) {α : Fin n → ℂ}
    (hα : IsUnitCircleTuple α) : IsUnitCircleTuple (α ∘ e) :=
  fun i ↦ hα (e i)

/-- Restriction of `IsUnitCircleTuple` along `Fin.succ : Fin m → Fin (m + 1)`. -/
theorem IsUnitCircleTuple.tail {m : ℕ} {α : Fin (m + 1) → ℂ} (hα : IsUnitCircleTuple α) :
    IsUnitCircleTuple (α ∘ Fin.succ) :=
  fun i ↦ hα i.succ

/-- Under `IsUnitCircleTuple α` and `0 < q`, every Dirichlet term `α i * qNegS q s` has norm
`q ^ (-s.re)`. -/
theorem norm_term_eq_rpow {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α) {q : ℝ} (hq : 0 < q)
    (s : ℂ) (i : Fin n) : ‖α i * qNegS q s‖ = q ^ (-s.re) := by
  rw [norm_mul, hα i, one_mul, norm_qNegS hq s]

/-- Under `IsUnitCircleTuple α`, `1 < q`, and `0 < s.re`, every Dirichlet term satisfies the
strict contraction bound `‖α i * qNegS q s‖ < 1`. -/
theorem norm_term_lt_one {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α) {q : ℝ} (hq : 1 < q)
    {s : ℂ} (hs : 0 < s.re) (i : Fin n) : ‖α i * qNegS q s‖ < 1 := by
  rw [norm_term_eq_rpow hα (zero_lt_one.trans hq) s i]
  exact rpow_neg_lt_one hq hs

/-- Positivity of the lower barrier `0 < 1 - q ^ (-s.re)` for `1 < q` and `0 < s.re`. -/
theorem sub_rpow_neg_re_pos {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    0 < 1 - q ^ (-s.re) :=
  sub_pos.mpr (rpow_neg_lt_one hq hs)

/-- Lower reverse-triangle bound `1 - q ^ (-s.re) ≤ ‖1 - α i * qNegS q s‖` for each linear Euler
factor under `IsUnitCircleTuple α` and `0 < q`. -/
theorem lower_bound_eulerFactor_term {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α) {q : ℝ}
    (hq : 0 < q) (s : ℂ) (i : Fin n) : 1 - q ^ (-s.re) ≤ ‖1 - α i * qNegS q s‖ := by
  have htri : ‖(1 : ℂ)‖ - ‖α i * qNegS q s‖ ≤ ‖1 - α i * qNegS q s‖ :=
    norm_sub_norm_le 1 (α i * qNegS q s)
  rwa [norm_one, norm_term_eq_rpow hα hq s i] at htri

/-- Upper triangle bound `‖1 - α i * qNegS q s‖ ≤ 1 + q ^ (-s.re)` for each linear Euler factor
under `IsUnitCircleTuple α` and `0 < q`. -/
theorem upper_bound_eulerFactor_term {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α) {q : ℝ}
    (hq : 0 < q) (s : ℂ) (i : Fin n) : ‖1 - α i * qNegS q s‖ ≤ 1 + q ^ (-s.re) := by
  have htri : ‖1 - α i * qNegS q s‖ ≤ ‖(1 : ℂ)‖ + ‖α i * qNegS q s‖ :=
    norm_sub_le 1 (α i * qNegS q s)
  rwa [norm_one, norm_term_eq_rpow hα hq s i] at htri

/-- Each linear factor `1 - α i * qNegS q s` is nonzero on `0 < s.re` under `IsUnitCircleTuple α`
and `1 < q`. -/
theorem eulerFactor_term_ne_zero {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α) {q : ℝ}
    (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) (i : Fin n) : 1 - α i * qNegS q s ≠ 0 := by
  have hlow := lower_bound_eulerFactor_term hα (zero_lt_one.trans hq) s i
  exact norm_pos_iff.mp ((sub_rpow_neg_re_pos hq hs).trans_le hlow)

/-- Convergent geometric Dirichlet series expansion
$\sum_{k=0}^\infty \alpha_i^k q^{-k s} = (1 - \alpha_i q^{-s})^{-1}$ of each inverse linear factor
on `0 < s.re` under `IsUnitCircleTuple α` and `1 < q`. -/
theorem hasSum_geometric_eulerFactor_term {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α)
    {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) (i : Fin n) :
    HasSum (fun k : ℕ ↦ (α i) ^ k * qNegS q ((k : ℂ) * s)) (1 - α i * qNegS q s)⁻¹ := by
  have hgeom := hasSum_geometric_of_norm_lt_one (norm_term_lt_one hα hq hs i)
  refine hgeom.congr_fun fun k ↦ ?_
  rw [mul_pow, qNegS_natCast_mul]

/-- Lower product norm bound `(1 - q ^ (-s.re)) ^ n ≤ ‖eulerDenom α q s‖` on `0 < s.re` for
`IsUnitCircleTuple α` and `1 < q`. -/
theorem lower_bound_norm_eulerDenom {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α) {q : ℝ}
    (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) : (1 - q ^ (-s.re)) ^ n ≤ ‖eulerDenom α q s‖ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hnonneg : 0 ≤ 1 - q ^ (-s.re) := (sub_rpow_neg_re_pos hq hs).le
  rw [eulerDenom_def, norm_prod]
  have hpow : (1 - q ^ (-s.re)) ^ n = ∏ _i : Fin n, (1 - q ^ (-s.re)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ hnonneg) fun i _ ↦
    lower_bound_eulerFactor_term hα hq0 s i

/-- Upper product norm bound `‖eulerDenom α q s‖ ≤ (1 + q ^ (-s.re)) ^ n` for `IsUnitCircleTuple α`
and `0 < q`. -/
theorem upper_bound_norm_eulerDenom {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α) {q : ℝ}
    (hq : 0 < q) (s : ℂ) : ‖eulerDenom α q s‖ ≤ (1 + q ^ (-s.re)) ^ n := by
  rw [eulerDenom_def, norm_prod]
  have hpow : (1 + q ^ (-s.re)) ^ n = ∏ _i : Fin n, (1 + q ^ (-s.re)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow]
  exact Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg (1 - α i * qNegS q s)) fun i _ ↦
    upper_bound_eulerFactor_term hα hq s i

/-- **Right Half-Plane Non-Vanishing of `eulerDenom`**: under `IsUnitCircleTuple α` and `1 < q`,
`eulerDenom α q s ≠ 0` throughout the open right half-plane `0 < s.re` (hence `localLFactor` has no
poles on `0 < s.re`). -/
theorem eulerDenom_ne_zero_of_re_pos {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α) {q : ℝ}
    (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) : eulerDenom α q s ≠ 0 := by
  have hpos : 0 < (1 - q ^ (-s.re)) ^ n := pow_pos (sub_rpow_neg_re_pos hq hs) n
  exact norm_pos_iff.mp (hpos.trans_le (lower_bound_norm_eulerDenom hα hq hs))

/-- **Right Half-Plane Non-Vanishing of `localLFactor`**: under `IsUnitCircleTuple α` and `1 < q`,
`localLFactor α q s ≠ 0` throughout the open right half-plane `0 < s.re`. -/
theorem localLFactor_ne_zero_of_re_pos {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α) {q : ℝ}
    (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) : localLFactor α q s ≠ 0 := by
  rw [localLFactor_def]
  exact inv_ne_zero (eulerDenom_ne_zero_of_re_pos hα hq hs)

/-- Upper norm bound `‖localLFactor α q s‖ ≤ ((1 - q ^ (-s.re)) ^ n)⁻¹` on `0 < s.re` under
`IsUnitCircleTuple α` and `1 < q`. -/
theorem norm_localLFactor_le {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α) {q : ℝ}
    (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    ‖localLFactor α q s‖ ≤ ((1 - q ^ (-s.re)) ^ n)⁻¹ := by
  rw [localLFactor_def, norm_inv]
  exact inv_anti₀ (pow_pos (sub_rpow_neg_re_pos hq hs) n) (lower_bound_norm_eulerDenom hα hq hs)

/-- Lower norm bound `((1 + q ^ (-s.re)) ^ n)⁻¹ ≤ ‖localLFactor α q s‖` on `0 < s.re` under
`IsUnitCircleTuple α` and `1 < q`. -/
theorem lower_bound_norm_localLFactor {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α) {q : ℝ}
    (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    ((1 + q ^ (-s.re)) ^ n)⁻¹ ≤ ‖localLFactor α q s‖ := by
  have hpos : 0 < ‖eulerDenom α q s‖ :=
    norm_pos_iff.mpr (eulerDenom_ne_zero_of_re_pos hα hq hs)
  rw [localLFactor_def, norm_inv]
  exact inv_anti₀ hpos (upper_bound_norm_eulerDenom hα (zero_lt_one.trans hq) s)

/-- **Motivic Half-Plane Denominator Non-Vanishing**: when $\beta_i = q^{(n - 1) / 2} \alpha_i$
with `IsUnitCircleTuple α` and `1 < q`, the motivic denominator $\prod_i (1 - \beta_i q^{-s})$ is
nonzero throughout the shifted open half-plane `(n - 1) / 2 < s.re`. -/
theorem motivic_eulerDenom_ne_zero_of_re_gt {n : ℕ} {α β : Fin n → ℂ} (hα : IsUnitCircleTuple α)
    {q : ℝ} (hq : 1 < q)
    (hβ : ∀ i : Fin n, β i = ((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * α i)
    {s : ℂ} (hs : ((n - 1 : ℕ) : ℝ) / 2 < s.re) :
    (∏ i : Fin n, (1 - β i * qNegS q s)) ≠ 0 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [← eulerDenom_def]
  have hshift := eulerDenom_motivic_shift hq0 hβ (s - (((n - 1 : ℕ) : ℂ) / 2))
  rw [sub_add_cancel] at hshift
  rw [hshift]
  refine eulerDenom_ne_zero_of_re_pos hα hq ?_
  have hre : (s - (((n - 1 : ℕ) : ℂ) / 2)).re = s.re - ((n - 1 : ℕ) : ℝ) / 2 := by simp
  rw [hre]
  exact sub_pos.mpr hs

/-- **Motivic Half-Plane Non-Vanishing Corollary**: when $\beta_i = q^{(n - 1) / 2} \alpha_i$ with
`IsUnitCircleTuple α` and `1 < q`, `geomFrobLFactor β q s ≠ 0` whenever
`((n - 1 : ℕ) : ℝ) / 2 < s.re`. -/
theorem geomFrobLFactor_ne_zero_of_re_gt {n : ℕ} {α β : Fin n → ℂ} (hα : IsUnitCircleTuple α)
    {q : ℝ} (hq : 1 < q)
    (hβ : ∀ i : Fin n, β i = ((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * α i)
    {s : ℂ} (hs : ((n - 1 : ℕ) : ℝ) / 2 < s.re) : geomFrobLFactor β q s ≠ 0 := by
  rw [geomFrobLFactor_def]
  exact inv_ne_zero (motivic_eulerDenom_ne_zero_of_re_gt hα hq hβ hs)

/-- Motivic half-plane upper norm bound on `geomFrobLFactor β q s` for
`((n - 1 : ℕ) : ℝ) / 2 < s.re`. -/
theorem norm_geomFrobLFactor_le_of_re_gt {n : ℕ} {α β : Fin n → ℂ} (hα : IsUnitCircleTuple α)
    {q : ℝ} (hq : 1 < q)
    (hβ : ∀ i : Fin n, β i = ((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * α i)
    {s : ℂ} (hs : ((n - 1 : ℕ) : ℝ) / 2 < s.re) :
    ‖geomFrobLFactor β q s‖ ≤ ((1 - q ^ (-(s.re - ((n - 1 : ℕ) : ℝ) / 2))) ^ n)⁻¹ := by
  rw [geomFrobLFactor_eq_localLFactor_sub_shift (zero_lt_one.trans hq) hβ s]
  have hre : (s - (((n - 1 : ℕ) : ℂ) / 2)).re = s.re - ((n - 1 : ℕ) : ℝ) / 2 := by simp
  have hpos : 0 < (s - (((n - 1 : ℕ) : ℂ) / 2)).re := by
    rw [hre]
    exact sub_pos.mpr hs
  have hbnd := norm_localLFactor_le hα hq hpos
  rwa [hre] at hbnd

/-! ### 4. Contragredient Conjugation Symmetry and Rankin–Selberg Self-Convolution Positivity -/

/-- General conjugation covariance `star (eulerDenom α q s) = eulerDenom (star ∘ α) q (star s)` for
any tuple `α : Fin n → ℂ`. -/
theorem star_eulerDenom {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    star (eulerDenom α q s) = eulerDenom (fun i ↦ star (α i)) q (star s) := by
  rw [eulerDenom_def, eulerDenom_def, star_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [star_sub, star_one, star_mul, star_qNegS]
  ring

/-- General conjugation covariance
`star (localLFactor α q s) = localLFactor (star ∘ α) q (star s)`. -/
theorem star_localLFactor {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    star (localLFactor α q s) = localLFactor (fun i ↦ star (α i)) q (star s) := by
  rw [localLFactor_def, localLFactor_def, star_inv₀, star_eulerDenom]

/-- **Contragredient Conjugation Symmetry for `eulerDenom`**: under `IsUnitCircleTuple α`,
replacing `α` by the contragredient tuple `i ↦ (α i)⁻¹` and `s` by `star s` conjugates
`eulerDenom α q s`. -/
theorem eulerDenom_inv_star {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α) (q : ℝ) (s : ℂ) :
    eulerDenom (fun i ↦ (α i)⁻¹) q (star s) = star (eulerDenom α q s) := by
  rw [star_eulerDenom]
  have hfun : (fun i ↦ (α i)⁻¹) = fun i ↦ star (α i) := funext fun i ↦ hα.inv_eq_star i
  rw [hfun]

/-- **Contragredient Conjugation Symmetry for `localLFactor`**: under `IsUnitCircleTuple α`,
`localLFactor (fun i ↦ (α i)⁻¹) q (star s) = star (localLFactor α q s)`. -/
theorem localLFactor_inv_star {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α) (q : ℝ) (s : ℂ) :
    localLFactor (fun i ↦ (α i)⁻¹) q (star s) = star (localLFactor α q s) := by
  rw [localLFactor_def, localLFactor_def, star_inv₀, eulerDenom_inv_star hα q s]

/-- **Rankin–Selberg Unramified Self-Convolution Denominator**
$D(\alpha \times \tilde{\alpha}, q, s) = \prod_{i=0}^{n-1} \prod_{j=0}^{n-1}
  (1 - \alpha_i \overline{\alpha_j} q^{-s})$ of degree $n^2$. -/
noncomputable def rankinSelbergDenom {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin n, (1 - α i * star (α j) * qNegS q s)

/-- Simp unfolding of `rankinSelbergDenom`. -/
@[simp]
theorem rankinSelbergDenom_def {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    rankinSelbergDenom α q s = ∏ i : Fin n, ∏ j : Fin n, (1 - α i * star (α j) * qNegS q s) := rfl

/-- **Rankin–Selberg Unramified Self-Convolution Local $L$-Factor**
$L(\alpha \times \tilde{\alpha}, q, s) = D(\alpha \times \tilde{\alpha}, q, s)^{-1}$. -/
noncomputable def rankinSelbergLFactor {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  (rankinSelbergDenom α q s)⁻¹

/-- Simp unfolding of `rankinSelbergLFactor`. -/
@[simp]
theorem rankinSelbergLFactor_def {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    rankinSelbergLFactor α q s = (rankinSelbergDenom α q s)⁻¹ := rfl

/-- Factorization of `rankinSelbergDenom α q s` into the product over `j : Fin n` of twisted
degree-$n$ Euler denominators `eulerDenom (fun i ↦ α i * star (α j)) q s`. -/
theorem rankinSelbergDenom_eq_prod_eulerDenom {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    rankinSelbergDenom α q s = ∏ j : Fin n, eulerDenom (fun i ↦ α i * star (α j)) q s := by
  rw [rankinSelbergDenom_def, Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [eulerDenom_def]

/-- Factorization of `rankinSelbergLFactor α q s` into twisted degree-$n$ local $L$-factors. -/
theorem rankinSelbergLFactor_eq_prod_localLFactor {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    rankinSelbergLFactor α q s = ∏ j : Fin n, localLFactor (fun i ↦ α i * star (α j)) q s := by
  rw [rankinSelbergLFactor_def, rankinSelbergDenom_eq_prod_eulerDenom, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [localLFactor_def]

/-- Under `IsUnitCircleTuple α`, each Rankin–Selberg slice `i ↦ α i * star (α j)` is a unit-circle
tuple. -/
theorem IsUnitCircleTuple.rankinSelberg_slice {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α)
    (j : Fin n) : IsUnitCircleTuple (fun i ↦ α i * star (α j)) := by
  intro i
  rw [norm_mul, norm_star, hα i, hα j, mul_one]

/-- Degree-$n^2$ lower norm bound `(1 - q ^ (-s.re)) ^ (n ^ 2) ≤ ‖rankinSelbergDenom α q s‖` on
`0 < s.re` under `IsUnitCircleTuple α` and `1 < q`. -/
theorem lower_bound_norm_rankinSelbergDenom {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α)
    {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    (1 - q ^ (-s.re)) ^ (n ^ 2) ≤ ‖rankinSelbergDenom α q s‖ := by
  rw [rankinSelbergDenom_eq_prod_eulerDenom, norm_prod]
  have hnonneg : 0 ≤ (1 - q ^ (-s.re)) ^ n := pow_nonneg (sub_rpow_neg_re_pos hq hs).le n
  have hpow : (1 - q ^ (-s.re)) ^ (n ^ 2) = ∏ _j : Fin n, (1 - q ^ (-s.re)) ^ n := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, sq]
  rw [hpow]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ hnonneg) fun j _ ↦
    lower_bound_norm_eulerDenom (hα.rankinSelberg_slice j) hq hs

/-- Degree-$n^2$ upper norm bound `‖rankinSelbergDenom α q s‖ ≤ (1 + q ^ (-s.re)) ^ (n ^ 2)` under
`IsUnitCircleTuple α` and `0 < q`. -/
theorem upper_bound_norm_rankinSelbergDenom {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α)
    {q : ℝ} (hq : 0 < q) (s : ℂ) :
    ‖rankinSelbergDenom α q s‖ ≤ (1 + q ^ (-s.re)) ^ (n ^ 2) := by
  rw [rankinSelbergDenom_eq_prod_eulerDenom, norm_prod]
  have hpow : (1 + q ^ (-s.re)) ^ (n ^ 2) = ∏ _j : Fin n, (1 + q ^ (-s.re)) ^ n := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, sq]
  rw [hpow]
  exact Finset.prod_le_prod₀
    (fun j _ ↦ norm_nonneg (eulerDenom (fun i ↦ α i * star (α j)) q s))
    fun j _ ↦ upper_bound_norm_eulerDenom (hα.rankinSelberg_slice j) hq s

/-- Non-vanishing of `rankinSelbergDenom α q s` throughout `0 < s.re` under `IsUnitCircleTuple α`
and `1 < q`. -/
theorem rankinSelbergDenom_ne_zero_of_re_pos {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α)
    {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) : rankinSelbergDenom α q s ≠ 0 := by
  have hpos : 0 < (1 - q ^ (-s.re)) ^ (n ^ 2) := pow_pos (sub_rpow_neg_re_pos hq hs) (n ^ 2)
  exact norm_pos_iff.mp (hpos.trans_le (lower_bound_norm_rankinSelbergDenom hα hq hs))

/-- Non-vanishing of `rankinSelbergLFactor α q s` throughout `0 < s.re` under `IsUnitCircleTuple α`
and `1 < q`. -/
theorem rankinSelbergLFactor_ne_zero_of_re_pos {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α)
    {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) : rankinSelbergLFactor α q s ≠ 0 := by
  rw [rankinSelbergLFactor_def]
  exact inv_ne_zero (rankinSelbergDenom_ne_zero_of_re_pos hα hq hs)

/-- Unconditional Hermitian conjugation symmetry
`star (rankinSelbergDenom α q s) = rankinSelbergDenom α q (star s)` for every `α : Fin n → ℂ`. -/
theorem star_rankinSelbergDenom {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    star (rankinSelbergDenom α q s) = rankinSelbergDenom α q (star s) := by
  rw [rankinSelbergDenom_def, rankinSelbergDenom_def]
  have hinner :
      star (∏ i : Fin n, ∏ j : Fin n, (1 - α i * star (α j) * qNegS q s)) =
        ∏ i : Fin n, ∏ j : Fin n, (1 - α j * star (α i) * qNegS q (star s)) := by
    rw [star_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [star_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [star_sub, star_one, star_mul, star_mul, star_star, star_qNegS]
    ring
  rw [hinner, Finset.prod_comm]

/-- Recursive induction step peeling index `0 : Fin (m + 1)` off `rankinSelbergDenom` into the
$(0, 0)$ diagonal factor, $m$ conjugate off-diagonal pairs $(0, k+1)$ and $(k+1, 0)$, and the
rank-$m$ principal minor `rankinSelbergDenom (α ∘ Fin.succ)`. -/
private lemma rankinSelbergDenom_succ {m : ℕ} (α : Fin (m + 1) → ℂ) (q : ℝ) (s : ℂ) :
    rankinSelbergDenom α q s =
      (1 - α 0 * star (α 0) * qNegS q s) *
        (∏ k : Fin m,
          ((1 - α 0 * star (α k.succ) * qNegS q s) *
            (1 - α k.succ * star (α 0) * qNegS q s))) *
        rankinSelbergDenom (α ∘ Fin.succ) q s := by
  rw [rankinSelbergDenom_def, rankinSelbergDenom_def, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have htail :
      (∏ i : Fin m, ∏ j : Fin (m + 1), (1 - α i.succ * star (α j) * qNegS q s)) =
        (∏ i : Fin m, (1 - α i.succ * star (α 0) * qNegS q s)) *
          ∏ i : Fin m, ∏ j : Fin m, (1 - α i.succ * star (α j.succ) * qNegS q s) := by
    calc
      (∏ i : Fin m, ∏ j : Fin (m + 1), (1 - α i.succ * star (α j) * qNegS q s)) =
          ∏ i : Fin m,
            ((1 - α i.succ * star (α 0) * qNegS q s) *
              ∏ j : Fin m, (1 - α i.succ * star (α j.succ) * qNegS q s)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        exact Fin.prod_univ_succ (fun j ↦ 1 - α i.succ * star (α j) * qNegS q s)
      _ = (∏ i : Fin m, (1 - α i.succ * star (α 0) * qNegS q s)) *
            ∏ i : Fin m, ∏ j : Fin m, (1 - α i.succ * star (α j.succ) * qNegS q s) :=
        Finset.prod_mul_distrib
  rw [htail]
  have hpair :
      (∏ k : Fin m, (1 - α 0 * star (α k.succ) * qNegS q s)) *
          (∏ k : Fin m, (1 - α k.succ * star (α 0) * qNegS q s)) =
        ∏ k : Fin m,
          ((1 - α 0 * star (α k.succ) * qNegS q s) *
            (1 - α k.succ * star (α 0) * qNegS q s)) :=
    Finset.prod_mul_distrib.symm
  calc
    (1 - α 0 * star (α 0) * qNegS q s) *
        (∏ j : Fin m, (1 - α 0 * star (α j.succ) * qNegS q s)) *
        ((∏ i : Fin m, (1 - α i.succ * star (α 0) * qNegS q s)) *
          ∏ i : Fin m, ∏ j : Fin m, (1 - α i.succ * star (α j.succ) * qNegS q s)) =
        (1 - α 0 * star (α 0) * qNegS q s) *
          ((∏ k : Fin m, (1 - α 0 * star (α k.succ) * qNegS q s)) *
            (∏ k : Fin m, (1 - α k.succ * star (α 0) * qNegS q s))) *
          ∏ i : Fin m, ∏ j : Fin m, (1 - α i.succ * star (α j.succ) * qNegS q s) := by ring
    _ = (1 - α 0 * star (α 0) * qNegS q s) *
          (∏ k : Fin m,
            ((1 - α 0 * star (α k.succ) * qNegS q s) *
              (1 - α k.succ * star (α 0) * qNegS q s))) *
          ∏ i : Fin m, ∏ j : Fin m,
            (1 - (α ∘ Fin.succ) i * star ((α ∘ Fin.succ) j) * qNegS q s) := by
      rw [hpair]
      rfl

/-- Each off-diagonal conjugate pair $(i, j)$ and $(j, i)$ on the real axis $s = \sigma$ multiplies
to the real squared norm `‖1 - α i * star (α j) * qNegS q (σ : ℂ)‖ ^ 2`. -/
theorem offDiag_pair_mul_ofReal {n : ℕ} (α : Fin n → ℂ) (q σ : ℝ) (i j : Fin n) :
    (1 - α i * star (α j) * qNegS q (σ : ℂ)) * (1 - α j * star (α i) * qNegS q (σ : ℂ)) =
      ((‖1 - α i * star (α j) * qNegS q (σ : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have hconj :
      1 - α j * star (α i) * qNegS q (σ : ℂ) =
        star (1 - α i * star (α j) * qNegS q (σ : ℂ)) := by
    rw [star_sub, star_one, star_mul, star_mul, star_star, star_qNegS, Complex.star_def,
      Complex.conj_ofReal, ← Complex.star_def]
    ring
  rw [hconj, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]

/-- Under `IsUnitCircleTuple α`, `1 < q`, and `0 < σ`, `rankinSelbergDenom α q (σ : ℂ)` is the
complex cast of a strictly positive real number. -/
private lemma exists_pos_real_eq_rankinSelbergDenom {n : ℕ} :
    ∀ {α : Fin n → ℂ}, IsUnitCircleTuple α → ∀ {q : ℝ}, 1 < q → ∀ {σ : ℝ}, 0 < σ →
      ∃ r : ℝ, 0 < r ∧ rankinSelbergDenom α q (σ : ℂ) = (r : ℂ) := by
  induction n with
  | zero =>
    intro α _ q _ σ _
    refine ⟨1, zero_lt_one, ?_⟩
    simp
  | succ m ih =>
    intro α hα q hq σ hσ
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hσ_re : 0 < ((σ : ℂ)).re := by simpa using hσ
    obtain ⟨r_tail, hr_tail_pos, hr_tail_eq⟩ := ih hα.tail hq hσ
    have hdiag_eq :
        1 - α 0 * star (α 0) * qNegS q (σ : ℂ) = ((1 - q ^ (-σ) : ℝ) : ℂ) := by
      rw [hα.mul_star_self 0, one_mul, qNegS_ofReal_eq_rpow hq0 σ]
      push_cast
      ring
    have hdiag_pos : 0 < 1 - q ^ (-σ) := by simpa using sub_rpow_neg_re_pos hq hσ_re
    have hoff_eq :
        (∏ k : Fin m,
            ((1 - α 0 * star (α k.succ) * qNegS q (σ : ℂ)) *
              (1 - α k.succ * star (α 0) * qNegS q (σ : ℂ)))) =
          ((∏ k : Fin m, ‖1 - α 0 * star (α k.succ) * qNegS q (σ : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      exact offDiag_pair_mul_ofReal α q σ 0 k.succ
    have hoff_pos :
        0 < (∏ k : Fin m, ‖1 - α 0 * star (α k.succ) * qNegS q (σ : ℂ)‖ ^ 2 : ℝ) := by
      refine Finset.prod_pos fun k _ ↦ ?_
      have hne : 1 - α 0 * star (α k.succ) * qNegS q (σ : ℂ) ≠ 0 :=
        eulerFactor_term_ne_zero (hα.rankinSelberg_slice k.succ) hq hσ_re 0
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    refine ⟨(1 - q ^ (-σ)) *
        (∏ k : Fin m, ‖1 - α 0 * star (α k.succ) * qNegS q (σ : ℂ)‖ ^ 2) * r_tail,
      mul_pos (mul_pos hdiag_pos hoff_pos) hr_tail_pos, ?_⟩
    rw [rankinSelbergDenom_succ α q (σ : ℂ), hdiag_eq, hoff_eq, hr_tail_eq]
    push_cast
    ring

/-- **Rankin–Selberg Denominator Real-Axis Positivity**: for any `IsUnitCircleTuple α`, `1 < q`,
and `0 < σ`, `rankinSelbergDenom α q (σ : ℂ)` lies on the open positive real ray:
`(rankinSelbergDenom α q (σ : ℂ)).im = 0 ∧ 0 < (rankinSelbergDenom α q (σ : ℂ)).re`. -/
theorem rankinSelbergDenom_ofReal_im_and_re_pos {n : ℕ} {α : Fin n → ℂ}
    (hα : IsUnitCircleTuple α) {q : ℝ} (hq : 1 < q) {σ : ℝ} (hσ : 0 < σ) :
    (rankinSelbergDenom α q (σ : ℂ)).im = 0 ∧
      0 < (rankinSelbergDenom α q (σ : ℂ)).re := by
  obtain ⟨r, hr_pos, hr_eq⟩ := exists_pos_real_eq_rankinSelbergDenom hα hq hσ
  rw [hr_eq]
  exact ⟨Complex.ofReal_im r, by simpa using hr_pos⟩

/-- Vanishing imaginary part of `rankinSelbergDenom α q (σ : ℂ)` for every tuple `α : Fin n → ℂ`
on the real axis $s = \sigma \in \mathbb{R}$. -/
theorem rankinSelbergDenom_ofReal_im {n : ℕ} (α : Fin n → ℂ) (q σ : ℝ) :
    (rankinSelbergDenom α q (σ : ℂ)).im = 0 := by
  have hstar := star_rankinSelbergDenom α q (σ : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal] at hstar
  exact Complex.conj_eq_iff_im.mp hstar

/-- Strict positivity `0 < (rankinSelbergDenom α q (σ : ℂ)).re` on the positive real axis under
`IsUnitCircleTuple α`, `1 < q`, and `0 < σ`. -/
theorem rankinSelbergDenom_ofReal_re_pos {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α)
    {q : ℝ} (hq : 1 < q) {σ : ℝ} (hσ : 0 < σ) :
    0 < (rankinSelbergDenom α q (σ : ℂ)).re :=
  (rankinSelbergDenom_ofReal_im_and_re_pos hα hq hσ).2

/-- **Rankin–Selberg Local $L$-Factor Real-Axis Positivity**: for any `IsUnitCircleTuple α`,
`1 < q`, and `0 < σ`, `rankinSelbergLFactor α q (σ : ℂ)` is real and strictly positive:
`(rankinSelbergLFactor α q (σ : ℂ)).im = 0 ∧ 0 < (rankinSelbergLFactor α q (σ : ℂ)).re`. -/
theorem rankinSelbergLFactor_ofReal_im_and_re_pos {n : ℕ} {α : Fin n → ℂ}
    (hα : IsUnitCircleTuple α) {q : ℝ} (hq : 1 < q) {σ : ℝ} (hσ : 0 < σ) :
    (rankinSelbergLFactor α q (σ : ℂ)).im = 0 ∧
      0 < (rankinSelbergLFactor α q (σ : ℂ)).re := by
  obtain ⟨r, hr_pos, hr_eq⟩ := exists_pos_real_eq_rankinSelbergDenom hα hq hσ
  rw [rankinSelbergLFactor_def, hr_eq, ← Complex.ofReal_inv]
  exact ⟨Complex.ofReal_im r⁻¹, by simpa using inv_pos.mpr hr_pos⟩

/-- Vanishing imaginary part of `rankinSelbergLFactor α q (σ : ℂ)` for every tuple `α : Fin n → ℂ`
on the real axis $s = \sigma \in \mathbb{R}$. -/
theorem rankinSelbergLFactor_ofReal_im {n : ℕ} (α : Fin n → ℂ) (q σ : ℝ) :
    (rankinSelbergLFactor α q (σ : ℂ)).im = 0 := by
  rw [rankinSelbergLFactor_def, Complex.inv_im, rankinSelbergDenom_ofReal_im]
  simp

/-- Strict positivity `0 < (rankinSelbergLFactor α q (σ : ℂ)).re` on the positive real axis under
`IsUnitCircleTuple α`, `1 < q`, and `0 < σ`. -/
theorem rankinSelbergLFactor_ofReal_re_pos {n : ℕ} {α : Fin n → ℂ} (hα : IsUnitCircleTuple α)
    {q : ℝ} (hq : 1 < q) {σ : ℝ} (hσ : 0 < σ) :
    0 < (rankinSelbergLFactor α q (σ : ℂ)).re :=
  (rankinSelbergLFactor_ofReal_im_and_re_pos hα hq hσ).2

/-! ### 5. Unconditional Producers, Rank-$1$/Rank-$2$ Witnesses, and Non-Tempered Pole Sharpness -/

/-- Constant trivial Satake parameter `i ↦ 1` of rank $n$. -/
def trivialSatake (n : ℕ) : Fin n → ℂ := fun _ ↦ 1

/-- Simp evaluation of `trivialSatake`. -/
@[simp]
theorem trivialSatake_apply (n : ℕ) (i : Fin n) : trivialSatake n i = 1 := rfl

/-- First unconditional producer: `trivialSatake n` satisfies `IsUnitCircleTuple` for all $n$. -/
theorem isUnitCircleTuple_trivialSatake (n : ℕ) : IsUnitCircleTuple (trivialSatake n) := by
  intro i
  simp

/-- Unitary phase Satake parameter `i ↦ exp(θ_i * I)` attached to real eigenangles
`θ : Fin n → ℝ`. -/
noncomputable def phaseSatake {n : ℕ} (θ : Fin n → ℝ) : Fin n → ℂ :=
  fun i ↦ Complex.exp ((θ i : ℂ) * Complex.I)

/-- Simp evaluation of `phaseSatake`. -/
@[simp]
theorem phaseSatake_apply {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) :
    phaseSatake θ i = Complex.exp ((θ i : ℂ) * Complex.I) := rfl

/-- Second unconditional producer: `phaseSatake θ` satisfies `IsUnitCircleTuple` for every real
angle family `θ : Fin n → ℝ`. -/
theorem isUnitCircleTuple_phaseSatake {n : ℕ} (θ : Fin n → ℝ) :
    IsUnitCircleTuple (phaseSatake θ) := by
  intro i
  rw [phaseSatake_apply]
  exact Complex.norm_exp_ofReal_mul_I (θ i)

/-- Rank-$2$ self-conjugate $\mathrm{SU}(2)$ Satake pair
`![exp(θ * I), exp(-θ * I)]` of trace $2 \cos\theta$ and determinant $1$. -/
noncomputable def conjugatePhasePair (θ : ℝ) : Fin 2 → ℂ :=
  ![Complex.exp ((θ : ℂ) * Complex.I), Complex.exp (-(θ : ℂ) * Complex.I)]

/-- Simp unfolding of `conjugatePhasePair`. -/
@[simp]
theorem conjugatePhasePair_def (θ : ℝ) :
    conjugatePhasePair θ =
      ![Complex.exp ((θ : ℂ) * Complex.I), Complex.exp (-(θ : ℂ) * Complex.I)] := rfl

/-- Third unconditional producer: `conjugatePhasePair θ` satisfies `IsUnitCircleTuple` for every
$\theta \in \mathbb{R}$. -/
theorem isUnitCircleTuple_conjugatePhasePair (θ : ℝ) :
    IsUnitCircleTuple (conjugatePhasePair θ) := by
  intro i
  fin_cases i
  · simp only [conjugatePhasePair_def, Fin.zero_eta, Matrix.cons_val_zero]
    exact Complex.norm_exp_ofReal_mul_I θ
  · simp only [conjugatePhasePair_def, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hneg : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hneg]
    exact Complex.norm_exp_ofReal_mul_I (-θ)

/-- Rank-$2$ CM Satake pair `![I, -I]` attached to an unramified dihedral CM automorphic
representation at an inert prime (trace $0$, determinant $1$). -/
def cmInertPair : Fin 2 → ℂ := ![Complex.I, -Complex.I]

/-- Simp unfolding of `cmInertPair`. -/
@[simp]
theorem cmInertPair_def : cmInertPair = ![Complex.I, -Complex.I] := rfl

/-- Fourth unconditional producer: `cmInertPair` satisfies `IsUnitCircleTuple`. -/
theorem isUnitCircleTuple_cmInertPair : IsUnitCircleTuple cmInertPair := by
  intro i
  fin_cases i
  · simp
  · simp

/-- Rank-$1$ Riemann zeta Euler denominator `eulerDenom (trivialSatake 1) q s = 1 - qNegS q s`. -/
theorem eulerDenom_trivial_rank_one (q : ℝ) (s : ℂ) :
    eulerDenom (trivialSatake 1) q s = 1 - qNegS q s := by simp

/-- Rank-$1$ Riemann zeta local factor
`localLFactor (trivialSatake 1) q s = (1 - qNegS q s)⁻¹`. -/
theorem localLFactor_trivial_rank_one (q : ℝ) (s : ℂ) :
    localLFactor (trivialSatake 1) q s = (1 - qNegS q s)⁻¹ := by simp

/-- At any rational prime $p$, the rank-$1$ trivial local factor reproduces the classical Riemann
local Euler factor $(1 - p^{-s})^{-1}$. -/
theorem localLFactor_prime_riemann {p : ℕ} (hp : Nat.Prime p) (s : ℂ) :
    localLFactor (trivialSatake 1) (p : ℝ) s = (1 - (p : ℂ) ^ (-s))⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [localLFactor_trivial_rank_one, qNegS_eq_cpow hp_pos s, Complex.ofReal_natCast]

/-- Non-vanishing of the rank-$1$ Riemann local factor at any prime $p$ on `0 < s.re`. -/
theorem localLFactor_prime_riemann_ne_zero {p : ℕ} (hp : Nat.Prime p) {s : ℂ} (hs : 0 < s.re) :
    localLFactor (trivialSatake 1) (p : ℝ) s ≠ 0 := by
  have hp_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  exact localLFactor_ne_zero_of_re_pos (isUnitCircleTuple_trivialSatake 1) hp_one hs

/-- Rank-$1$ unramified Dirichlet character local factor
`localLFactor (phaseSatake ![θ]) q s = (1 - exp(θ * I) * qNegS q s)⁻¹`. -/
theorem localLFactor_dirichlet_rank_one (θ q : ℝ) (s : ℂ) :
    localLFactor (phaseSatake ![θ]) q s =
      (1 - Complex.exp ((θ : ℂ) * Complex.I) * qNegS q s)⁻¹ := by simp

/-- Explicit quadratic expansion of any rank-$2$ Euler denominator:
`eulerDenom α q s = 1 - (α 0 + α 1) * qNegS q s + (α 0 * α 1) * qNegS q (2 * s)`. -/
theorem eulerDenom_fin_two (α : Fin 2 → ℂ) (q : ℝ) (s : ℂ) :
    eulerDenom α q s = 1 - (α 0 + α 1) * qNegS q s + (α 0 * α 1) * qNegS q (2 * s) := by
  rw [eulerDenom_def, Fin.prod_univ_two, qNegS_two_mul]
  ring

/-- Classical $\mathrm{GL}_2$ Hecke quadratic Euler denominator for `conjugatePhasePair θ`:
$1 - 2 \cos(\theta)\, q^{-s} + q^{-2s}$. -/
theorem eulerDenom_conjugatePhasePair (θ q : ℝ) (s : ℂ) :
    eulerDenom (conjugatePhasePair θ) q s =
      1 - 2 * (Real.cos θ : ℂ) * qNegS q s + qNegS q (2 * s) := by
  rw [eulerDenom_fin_two]
  simp only [conjugatePhasePair_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hprod :
      Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have hzero : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
    rw [hzero, Complex.exp_zero]
  have hsum :
      Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
        2 * (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have hneg : -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) := by ring
    rw [hneg]
    ring
  rw [hprod, hsum, one_mul]

/-- Classical $\mathrm{GL}_2$ Hecke local $L$-factor
$(1 - 2 \cos(\theta)\, q^{-s} + q^{-2s})^{-1}$ for `conjugatePhasePair θ`. -/
theorem localLFactor_conjugatePhasePair (θ q : ℝ) (s : ℂ) :
    localLFactor (conjugatePhasePair θ) q s =
      (1 - 2 * (Real.cos θ : ℂ) * qNegS q s + qNegS q (2 * s))⁻¹ := by
  rw [localLFactor_def, eulerDenom_conjugatePhasePair]

/-- Inert CM rank-$2$ Euler denominator: `eulerDenom cmInertPair q s = 1 + qNegS q (2 * s)`. -/
theorem eulerDenom_cmInertPair (q : ℝ) (s : ℂ) :
    eulerDenom cmInertPair q s = 1 + qNegS q (2 * s) := by
  rw [eulerDenom_fin_two]
  simp only [cmInertPair_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [add_neg_cancel, zero_mul, sub_zero, hI, one_mul]

/-- Inert CM rank-$2$ local $L$-factor: `localLFactor cmInertPair q s = (1 + qNegS q (2 * s))⁻¹`. -/
theorem localLFactor_cmInertPair (q : ℝ) (s : ℂ) :
    localLFactor cmInertPair q s = (1 + qNegS q (2 * s))⁻¹ := by
  rw [localLFactor_def, eulerDenom_cmInertPair]

/-- Inert CM Rankin–Selberg self-convolution factorization:
`rankinSelbergDenom cmInertPair q s = (1 - qNegS q (2 * s)) ^ 2`. -/
theorem rankinSelbergDenom_cmInertPair (q : ℝ) (s : ℂ) :
    rankinSelbergDenom cmInertPair q s = (1 - qNegS q (2 * s)) ^ 2 := by
  rw [rankinSelbergDenom_def, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
    qNegS_two_mul]
  simp only [cmInertPair_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.star_def, map_neg, Complex.conj_I, neg_neg]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    ((1 - Complex.I * -Complex.I * qNegS q s) * (1 - Complex.I * Complex.I * qNegS q s)) *
        ((1 - -Complex.I * -Complex.I * qNegS q s) * (1 - -Complex.I * Complex.I * qNegS q s)) =
        ((1 - -(Complex.I * Complex.I) * qNegS q s) * (1 - (Complex.I * Complex.I) * qNegS q s)) *
          ((1 - (Complex.I * Complex.I) * qNegS q s) *
            (1 - -(Complex.I * Complex.I) * qNegS q s)) := by ring
    _ = ((1 - -(-1) * qNegS q s) * (1 - (-1) * qNegS q s)) *
          ((1 - (-1) * qNegS q s) * (1 - -(-1) * qNegS q s)) := by rw [hI]
    _ = (1 - qNegS q s ^ 2) ^ 2 := by ring

/-- Non-tempered Satake pair `![q^{1/2}, q^{-1/2}]` of the trivial representation of
$\mathrm{GL}_2$, lying outside the unit circle for $1 < q$ while maintaining determinant $1$. -/
noncomputable def nonTemperedPair (q : ℝ) : Fin 2 → ℂ :=
  ![((q ^ (1 / 2 : ℝ) : ℝ) : ℂ), ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)]

/-- Simp unfolding of `nonTemperedPair`. -/
@[simp]
theorem nonTemperedPair_def (q : ℝ) :
    nonTemperedPair q = ![((q ^ (1 / 2 : ℝ) : ℝ) : ℂ), ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)] := rfl

/-- For `0 < q`, `nonTemperedPair q` still has unit Satake determinant
`nonTemperedPair q 0 * nonTemperedPair q 1 = 1`. -/
theorem det_nonTemperedPair {q : ℝ} (hq : 0 < q) :
    nonTemperedPair q 0 * nonTemperedPair q 1 = 1 := by
  simp only [nonTemperedPair_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [← Complex.ofReal_mul, ← Real.rpow_add hq, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]

/-- For `1 < q`, `nonTemperedPair q` violates `IsUnitCircleTuple`. -/
theorem not_isUnitCircleTuple_nonTemperedPair {q : ℝ} (hq : 1 < q) :
    ¬IsUnitCircleTuple (nonTemperedPair q) := by
  intro hunit
  have h0 : ‖nonTemperedPair q 0‖ = 1 := hunit 0
  simp only [nonTemperedPair_def, Matrix.cons_val_zero, Complex.norm_real] at h0
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hrpos : 0 < q ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hq0 (1 / 2 : ℝ)
  rw [Real.norm_of_nonneg hrpos.le] at h0
  have hgt : 1 < q ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hq0 (1 / 2 : ℝ), Real.one_lt_exp_iff]
    exact mul_pos (Real.log_pos hq) (by norm_num)
  linarith

/-- **Sharpness of Temperedness (`s = 1/2` Pole Witness)**: for `1 < q`, the non-tempered Satake
pair `nonTemperedPair q` satisfies `eulerDenom (nonTemperedPair q) q (1 / 2 : ℂ) = 0` at
`s = 1 / 2` inside `0 < s.re`, proving that `IsUnitCircleTuple` cannot be dropped from
`eulerDenom_ne_zero_of_re_pos`. -/
theorem eulerDenom_nonTemperedPair_half_eq_zero {q : ℝ} (hq : 1 < q) :
    eulerDenom (nonTemperedPair q) q (1 / 2 : ℂ) = 0 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [eulerDenom_def, Fin.prod_univ_two]
  simp only [nonTemperedPair_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hhalf_cast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf_cast]
  have hcancel : ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) * qNegS q ((1 / 2 : ℝ) : ℂ) = 1 :=
    ofReal_rpow_mul_qNegS_shift hq0 (1 / 2 : ℝ)
  rw [hcancel, sub_self, zero_mul]

/-- Direct inline matrix-literal form of `eulerDenom_nonTemperedPair_half_eq_zero` at `s = 1 / 2`
for `1 < q`. -/
theorem eulerDenom_nonTempered_tuple_half_eq_zero {q : ℝ} (hq : 1 < q) :
    eulerDenom ![((q ^ (1 / 2 : ℝ) : ℝ) : ℂ), ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)]
      q (1 / 2 : ℂ) = 0 := by
  rw [← nonTemperedPair_def]
  exact eulerDenom_nonTemperedPair_half_eq_zero hq

/-- Existential sharpness summary: for every `1 < q`, there exist a determinant-$1$ rank-$2$ Satake
pair `α` violating `IsUnitCircleTuple` and a point `s` in the open right half-plane `0 < s.re`
where `eulerDenom α q s = 0`. -/
theorem exists_nonTempered_zero_in_right_half_plane {q : ℝ} (hq : 1 < q) :
    ∃ (α : Fin 2 → ℂ) (s : ℂ),
      ¬IsUnitCircleTuple α ∧ α 0 * α 1 = 1 ∧ 0 < s.re ∧ eulerDenom α q s = 0 := by
  refine ⟨nonTemperedPair q, (1 / 2 : ℂ), not_isUnitCircleTuple_nonTemperedPair hq,
    det_nonTemperedPair (zero_lt_one.trans hq), ?_, eulerDenom_nonTemperedPair_half_eq_zero hq⟩
  norm_num

end ShimuraVarieties.LocalEulerFactor
