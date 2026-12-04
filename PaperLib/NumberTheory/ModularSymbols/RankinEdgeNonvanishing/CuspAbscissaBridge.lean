module

public import PaperLib.NumberTheory.ModularForms.DeligneBound
public import PaperLib.NumberTheory.ModularForms.RamanujanTau
public import PaperLib.NumberTheory.ModularForms.SymmetricPower
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.NumberTheory.ModularForms.Bounds
public import Mathlib.NumberTheory.ModularForms.LFunction
public import TauCeti.Analysis.Meromorphic.Conj
public import TauCeti.NumberTheory.LSeries.Conjugate
public import TauCeti.NumberTheory.LSeries.EulerProduct
public import TauCeti.NumberTheory.LSeries.Twist
public import TauCeti.NumberTheory.ModularForms.LFunction.Basic
public import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
public import TauCeti.NumberTheory.ModularForms.LFunction.Sign
public import TauCeti.NumberTheory.ModularForms.Newforms.AnalyticInvariants
public import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate
public import TauCeti.NumberTheory.ModularForms.Newforms.SelfDual

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries

/-!
# Cauchy–Schwarz Abscissa Bridge, Cuspidal Analytic Continuation, and Conjugation Reflection

This module develops the analytic bridge connecting the second-moment Dirichlet series of
unitarily normalized newform coefficients $\lambda_f(n) = a_n(f) n^{-(k-1)/2}$ to the first-moment
Dirichlet series $\sum_{n \ge 1} \lambda_f(n) n^{-s}$, the arithmetic $q$-expansion $L$-series
$\sum_{n \ge 1} a_n(f) n^{-s}$, and the entire completed-quotient $L$-function `ModularForm.L`
down to the edge $\mathrm{Re}(s) > (k + 1) / 2$, together with the unconditional global Schwarz
reflection law $L(\overline{s}, \overline{f}) = \overline{L(s, f)}$ across all of $\mathbb{C}$:

1. **Cauchy–Schwarz / AM–GM Second-Moment Abscissa Reduction**: for any arithmetic sequence
   `a : ℕ → ℂ`, elementary quadratic comparison against the Riemann zeta series proves the
   general abscissa interpolation $\sigma_a(a) \le (\sigma_0 + 1) / 2$ whenever
   $\sigma_a(\lVert a\rVert^2) \le \sigma_0$. At the Rankin–Selberg fixed point $\sigma_0 = 1$,
   convergence of $\sum_{n \ge 1} \lVert a(n)\rVert^2 n^{-(1 + 2\varepsilon)}$ for all
   $\varepsilon > 0$ forces absolute convergence of $\sum_{n \ge 1} a(n) n^{-s}$ on all of
   $\mathrm{Re}(s) > 1$. The inverse square-root witness $a(n) = n^{-1/2}$ ($n \ge 1$) shows that
   the interpolated bound $(\sigma_0 + 1) / 2$ is sharp and $\sigma_a(a) \le \sigma_0$ fails for
   $\sigma_0 < 1$.
2. **Unitary Shift Dictionary and Hecke's Initial Abscissa Bound**: scaling by the cuspidal weight
   shift $(k - 1) / 2$ identifies `LSeriesSummable` and `LSeries` of `f.symmPowerCoeff 1` at `s`
   with those of `(qExpansion 1 f.toCuspForm).coeff` at `s + (k - 1) / 2`. Combining this
   dictionary with Hecke's cusp-decay estimate `CuspFormClass.qExpansion_isBigO`
   ($a_n(f) = O(n^{k/2})$) yields $\lambda_f(n) = O(n^{1/2})$, $\lVert\lambda_f(n)\rVert^2 = O(n)$,
   and unconditional absolute convergence of $\sum_{n \ge 1} \lVert\lambda_f(n)\rVert^2 n^{-s}$ on
   $\mathrm{Re}(s) > 2$.
3. **Analytic Continuation of `ModularForm.L` Agreement Down to $\mathrm{Re}(s) > (k + 1) / 2$**:
   by identity of analytic functions on the convex half-plane $\{s \in \mathbb{C} \mid \sigma_0 <
   \mathrm{Re}(s)\}$, any upper bound $\sigma_a(a_f) \le \sigma_0$ extends the Dirichlet-series
   identity `ModularForm.L hk f.toCuspForm s = LSeries a_f s` and Euler-product nonvanishing from
   Hecke's half-plane $\mathrm{Re}(s) > k / 2 + 1$ down to $\mathrm{Re}(s) > \sigma_0$, and in
   particular to $\mathrm{Re}(s) > (k + 1) / 2$.
4. **Global Schwarz-Reflection Conjugation Law and Concrete Ramanujan $\Delta$ Instantiation**:
   for every newform $f$ of weight $k > 0$ and every $s \in \mathbb{C}$,
   `ModularForm.L hk f.conj.toCuspForm (starRingEnd ℂ s) = starRingEnd ℂ (ModularForm.L hk
   f.toCuspForm s)`, yielding vertical-line conjugate-zero symmetry and real-axis reality when
   `f.χ = 1`, alongside the trivial zero witness at $s = 0$ and concrete instantiations on
   Ramanujan's weight-$12$ level-$1$ discriminant newform $\Delta$.

## Main declarations

- `ModularSymbols.RankinEdge.CuspBridge.normSqSeq`,
  `ModularSymbols.RankinEdge.CuspBridge.two_mul_norm_term_le_norm_term_normSqSeq_add_one`,
  `ModularSymbols.RankinEdge.CuspBridge.LSeriesSummable_of_normSqSeq`,
  `ModularSymbols.RankinEdge.CuspBridge.LSeriesSummable_of_forall_pos_norm_sq`,
  `ModularSymbols.RankinEdge.CuspBridge.abscissaOfAbsConv_le_one_of_forall_pos_norm_sq`,
  `ModularSymbols.RankinEdge.CuspBridge.abscissaOfAbsConv_le_add_one_div_two_of_norm_sq`,
  `ModularSymbols.RankinEdge.CuspBridge.abscissaOfAbsConv_le_one_of_norm_sq_le_one`,
  `ModularSymbols.RankinEdge.CuspBridge.invSqrtSeq`,
  `ModularSymbols.RankinEdge.CuspBridge.abscissaOfAbsConv_normSqSeq_invSqrtSeq_le_zero`,
  `ModularSymbols.RankinEdge.CuspBridge.not_LSeriesSummable_invSqrtSeq_half`.
- `ModularSymbols.RankinEdge.CuspBridge.cuspShift`,
  `ModularSymbols.RankinEdge.CuspBridge.LSeriesSummable_symmPowerCoeff_one_iff_qExpansion`,
  `ModularSymbols.RankinEdge.CuspBridge.LSeries_symmPowerCoeff_one_eq_qExpansion`,
  `ModularSymbols.RankinEdge.CuspBridge.abscissaOfAbsConv_qExpansion_le_iff`,
  `ModularSymbols.RankinEdge.CuspBridge.symmPowerCoeff_one_isBigO_rpow_half`,
  `ModularSymbols.RankinEdge.CuspBridge.norm_sq_symmPowerCoeff_one_isBigO_rpow_one`,
  `ModularSymbols.RankinEdge.CuspBridge.abscissaOfAbsConv_norm_sq_symmPowerCoeff_one_le_two`,
  `ModularSymbols.RankinEdge.CuspBridge.LSeriesSummable_norm_sq_symmPowerCoeff_one_of_two_lt_re`.
- `ModularSymbols.RankinEdge.CuspBridge.L_eq_LSeries_qExpansion_of_abscissaOfAbsConv_le`,
  `ModularSymbols.RankinEdge.CuspBridge.L_ne_zero_of_abscissaOfAbsConv_le`,
  `ModularSymbols.RankinEdge.CuspBridge.L_eq_LSeries_qExpansion_of_symmPowerCoeff_one_le_one`,
  `ModularSymbols.RankinEdge.CuspBridge.L_ne_zero_of_symmPowerCoeff_one_le_one`,
  `ModularSymbols.RankinEdge.CuspBridge.LSeries_symmPowerCoeff_one_eq_L_shift_of_le_one`,
  `ModularSymbols.RankinEdge.CuspBridge.L_ne_zero_of_norm_sq_abscissa_le_one`,
  `ModularSymbols.RankinEdge.CuspBridge.L_ne_zero_of_deligne`,
  `ModularSymbols.RankinEdge.CuspBridge.L_eq_LSeries_qExpansion_of_half_add_lt_re`,
  `ModularSymbols.RankinEdge.CuspBridge.L_ne_zero_of_half_add_lt_re`.
- `ModularSymbols.RankinEdge.CuspBridge.schwarzReflect`,
  `ModularSymbols.RankinEdge.CuspBridge.differentiable_schwarzReflect`,
  `ModularSymbols.RankinEdge.CuspBridge.L_conj_starRingEnd`,
  `ModularSymbols.RankinEdge.CuspBridge.L_add_I_mul_eq_zero_iff_conj`,
  `ModularSymbols.RankinEdge.CuspBridge.im_L_ofReal_eq_zero_of_χ_eq_one`,
  `ModularSymbols.RankinEdge.CuspBridge.analyticRank_conj`,
  `ModularSymbols.RankinEdge.CuspBridge.L_zero_eq_zero`,
  `ModularSymbols.RankinEdge.CuspBridge.not_forall_L_ne_zero`,
  `ModularSymbols.RankinEdge.CuspBridge.discriminantNewform`.

## Blueprint anchors

- Subsection (`\label{subsec:ms-cusp-abscissa-bridge}`):
  - Definition (`\label{def:ms-cab-normsq-shift}`):
    `ModularSymbols.RankinEdge.CuspBridge.normSqSeq`,
    `ModularSymbols.RankinEdge.CuspBridge.cuspShift`,
    `ModularSymbols.RankinEdge.CuspBridge.schwarzReflect`,
    `ModularSymbols.RankinEdge.CuspBridge.invSqrtSeq`,
    `ModularSymbols.RankinEdge.CuspBridge.discriminantNewform`
  - Theorem (`\label{thm:ms-cab-cauchy-schwarz}`):
    `ModularSymbols.RankinEdge.CuspBridge.two_mul_norm_term_le_norm_term_normSqSeq_add_one`,
    `ModularSymbols.RankinEdge.CuspBridge.LSeriesSummable_of_normSqSeq`,
    `ModularSymbols.RankinEdge.CuspBridge.LSeriesSummable_of_forall_pos_norm_sq`,
    `ModularSymbols.RankinEdge.CuspBridge.abscissaOfAbsConv_le_one_of_forall_pos_norm_sq`,
    `ModularSymbols.RankinEdge.CuspBridge.abscissaOfAbsConv_le_add_one_div_two_of_norm_sq`,
    `ModularSymbols.RankinEdge.CuspBridge.abscissaOfAbsConv_le_one_of_norm_sq_le_one`,
    `ModularSymbols.RankinEdge.CuspBridge.LSeriesSummable_of_norm_sq_le_one`,
    `ModularSymbols.RankinEdge.CuspBridge.abscissaOfAbsConv_normSqSeq_invSqrtSeq_le_zero`,
    `ModularSymbols.RankinEdge.CuspBridge.not_LSeriesSummable_invSqrtSeq_half`
  - Lemma (`\label{lem:ms-cab-unitary-hecke}`):
    `ModularSymbols.RankinEdge.CuspBridge.qExpansion_coeff_eq_symmPowerCoeff_one_mul`,
    `ModularSymbols.RankinEdge.CuspBridge.term_symmPowerCoeff_one_eq_qExpansion`,
    `ModularSymbols.RankinEdge.CuspBridge.LSeriesSummable_symmPowerCoeff_one_iff_qExpansion`,
    `ModularSymbols.RankinEdge.CuspBridge.LSeries_symmPowerCoeff_one_eq_qExpansion`,
    `ModularSymbols.RankinEdge.CuspBridge.abscissaOfAbsConv_qExpansion_le_iff`,
    `ModularSymbols.RankinEdge.CuspBridge.symmPowerCoeff_one_isBigO_rpow_half`,
    `ModularSymbols.RankinEdge.CuspBridge.norm_sq_symmPowerCoeff_one_isBigO_rpow_one`,
    `ModularSymbols.RankinEdge.CuspBridge.abscissaOfAbsConv_norm_sq_symmPowerCoeff_one_le_two`,
    `ModularSymbols.RankinEdge.CuspBridge.LSeriesSummable_norm_sq_symmPowerCoeff_one_of_two_lt_re`
  - Theorem (`\label{thm:ms-cab-analytic-continuation}`):
    `ModularSymbols.RankinEdge.CuspBridge.L_eq_LSeries_qExpansion_of_abscissaOfAbsConv_le`,
    `ModularSymbols.RankinEdge.CuspBridge.L_ne_zero_of_abscissaOfAbsConv_le`,
    `ModularSymbols.RankinEdge.CuspBridge.L_eq_LSeries_qExpansion_of_symmPowerCoeff_one_le_one`,
    `ModularSymbols.RankinEdge.CuspBridge.L_ne_zero_of_symmPowerCoeff_one_le_one`,
    `ModularSymbols.RankinEdge.CuspBridge.LSeries_symmPowerCoeff_one_eq_L_shift_of_le_one`,
    `ModularSymbols.RankinEdge.CuspBridge.L_eq_LSeries_qExpansion_of_norm_sq_abscissa_le_one`,
    `ModularSymbols.RankinEdge.CuspBridge.L_ne_zero_of_norm_sq_abscissa_le_one`,
    `ModularSymbols.RankinEdge.CuspBridge.LSeries_symmPowerCoeff_one_eq_L_shift_of_norm_sq_le_one`,
    `ModularSymbols.RankinEdge.CuspBridge.L_eq_LSeries_qExpansion_of_deligne`,
    `ModularSymbols.RankinEdge.CuspBridge.L_ne_zero_of_deligne`,
    `ModularSymbols.RankinEdge.CuspBridge.LSeries_symmPowerCoeff_one_eq_L_shift_of_deligne`,
    `ModularSymbols.RankinEdge.CuspBridge.neg_logDeriv_L_shift_eq_of_deligne`,
    `ModularSymbols.RankinEdge.CuspBridge.L_eq_LSeries_qExpansion_of_half_add_lt_re`,
    `ModularSymbols.RankinEdge.CuspBridge.L_ne_zero_of_half_add_lt_re`
  - Theorem (`\label{thm:ms-cab-schwarz-reflection}`):
    `ModularSymbols.RankinEdge.CuspBridge.hasDerivAt_schwarzReflect`,
    `ModularSymbols.RankinEdge.CuspBridge.differentiable_schwarzReflect`,
    `ModularSymbols.RankinEdge.CuspBridge.deriv_schwarzReflect`,
    `ModularSymbols.RankinEdge.CuspBridge.L_conj_eq_schwarzReflect`,
    `ModularSymbols.RankinEdge.CuspBridge.L_conj_starRingEnd`,
    `ModularSymbols.RankinEdge.CuspBridge.L_conj_apply`,
    `ModularSymbols.RankinEdge.CuspBridge.L_conj_shift_starRingEnd`,
    `ModularSymbols.RankinEdge.CuspBridge.deriv_L_conj_starRingEnd`,
    `ModularSymbols.RankinEdge.CuspBridge.logDeriv_L_conj_starRingEnd`,
    `ModularSymbols.RankinEdge.CuspBridge.analyticOrderAt_L_conj_starRingEnd`,
    `ModularSymbols.RankinEdge.CuspBridge.analyticRank_conj`,
    `ModularSymbols.RankinEdge.CuspBridge.L_add_I_mul_eq_zero_iff_conj`,
    `ModularSymbols.RankinEdge.CuspBridge.im_L_ofReal_eq_zero_of_isSelfDual`,
    `ModularSymbols.RankinEdge.CuspBridge.im_L_ofReal_eq_zero_of_χ_eq_one`,
    `ModularSymbols.RankinEdge.CuspBridge.L_add_I_mul_eq_zero_iff_sub_of_χ_eq_one`
  - Corollary (`\label{cor:ms-cab-sharpness-ramanujan}`):
    `ModularSymbols.RankinEdge.CuspBridge.L_zero_eq_zero`,
    `ModularSymbols.RankinEdge.CuspBridge.not_forall_L_ne_zero`,
    `ModularSymbols.RankinEdge.CuspBridge.L_central_eq_zero_of_sign_ne_one`,
    `ModularSymbols.RankinEdge.CuspBridge.discriminantNewform_symmPowerCoeff_one`,
    `ModularSymbols.RankinEdge.CuspBridge.discriminantNewform_symmPowerCoeff_one_two`,
    `ModularSymbols.RankinEdge.CuspBridge.LSeriesSummable_ramanujanTau_sq_div_eleven_of_two_lt_re`,
    `ModularSymbols.RankinEdge.CuspBridge.discriminantNewform_L_ne_zero_of_thirteen_halves_lt_re`,
    `ModularSymbols.RankinEdge.CuspBridge.discriminantNewform_im_L_ofReal_eq_zero`,
    `ModularSymbols.RankinEdge.CuspBridge.discriminantNewform_L_zero_eq_zero`
-/

@[expose] public section

noncomputable section

open Asymptotics Complex ComplexConjugate CongruenceSubgroup Filter
open HeckeRing.GL2 LSeries Matrix.SpecialLinearGroup Topology UpperHalfPlane
open scoped MatrixGroups

namespace ModularSymbols.RankinEdge.CuspBridge

/-! ### 1. Second-Moment Sequences and Cauchy–Schwarz Abscissa Reduction -/

/-- The **second-moment Dirichlet coefficient sequence** $n \mapsto \lVert a(n)\rVert^2$
viewed in $\mathbb{C}$. -/
def normSqSeq (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((‖a n‖ ^ 2 : ℝ) : ℂ)

/-- Pointwise evaluation formula for `normSqSeq`. -/
@[simp]
theorem normSqSeq_apply (a : ℕ → ℂ) (n : ℕ) :
    normSqSeq a n = ((‖a n‖ ^ 2 : ℝ) : ℂ) :=
  rfl

/-- The second-moment sequence of the identically zero sequence vanishes. -/
theorem normSqSeq_zero (n : ℕ) :
    normSqSeq 0 n = 0 := by
  simp [normSqSeq]

/-- The second-moment sequence of the constant-one sequence is identically `1`. -/
theorem normSqSeq_one (n : ℕ) :
    normSqSeq 1 n = 1 := by
  simp [normSqSeq]

/-- Pointwise complex conjugation leaves `normSqSeq` invariant. -/
theorem normSqSeq_conj (a : ℕ → ℂ) (n : ℕ) :
    normSqSeq (fun m ↦ starRingEnd ℂ (a m)) n = normSqSeq a n := by
  simp [normSqSeq]

/-- Every value of `normSqSeq` has zero imaginary part. -/
theorem im_normSqSeq (a : ℕ → ℂ) (n : ℕ) :
    (normSqSeq a n).im = 0 := by
  rw [normSqSeq_apply, Complex.ofReal_im]

/-- Real part of `normSqSeq a n`. -/
theorem re_normSqSeq (a : ℕ → ℂ) (n : ℕ) :
    (normSqSeq a n).re = ‖a n‖ ^ 2 := by
  rw [normSqSeq_apply, Complex.ofReal_re]

/-- Every value of `normSqSeq` has nonnegative real part. -/
theorem re_normSqSeq_nonneg (a : ℕ → ℂ) (n : ℕ) :
    0 ≤ (normSqSeq a n).re := by
  rw [re_normSqSeq]
  exact sq_nonneg _

/-- Norm of `normSqSeq a n`. -/
theorem norm_normSqSeq (a : ℕ → ℂ) (n : ℕ) :
    ‖normSqSeq a n‖ = ‖a n‖ ^ 2 := by
  rw [normSqSeq_apply, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

/-- Coprime multiplicativity of `a` implies coprime multiplicativity of `normSqSeq a`. -/
theorem normSqSeq_mul_of_coprime {a : ℕ → ℂ}
    (hmul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    {m n : ℕ} (hcop : m.Coprime n) :
    normSqSeq a (m * n) = normSqSeq a m * normSqSeq a n := by
  simp only [normSqSeq_apply, hmul m n hcop, norm_mul, mul_pow, Complex.ofReal_mul]

/-- **Elementary AM–GM Dirichlet-term majorization**: for any sequence `a : ℕ → ℂ`, complex
parameter `s : ℂ`, real exponents `σ₁, σ₂ : ℝ` satisfying `σ₁ + σ₂ = 2 * s.re`, and index `n : ℕ`,
`2 * ‖LSeries.term a s n‖ ≤ ‖LSeries.term (normSqSeq a) σ₁ n‖ + ‖LSeries.term 1 σ₂ n‖`. -/
theorem two_mul_norm_term_le_norm_term_normSqSeq_add_one (a : ℕ → ℂ) (s : ℂ)
    {σ₁ σ₂ : ℝ} (hσ : σ₁ + σ₂ = 2 * s.re) (n : ℕ) :
    2 * ‖LSeries.term a s n‖ ≤
      ‖LSeries.term (normSqSeq a) (σ₁ : ℂ) n‖ + ‖LSeries.term 1 (σ₂ : ℂ) n‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, LSeries.norm_term_eq]
  simp only [hn, ↓reduceIte, norm_normSqSeq, Pi.one_apply, norm_one, Complex.ofReal_re]
  let x : ℝ := ‖a n‖ * (n : ℝ) ^ (-(σ₁ / 2))
  let y : ℝ := (n : ℝ) ^ (-(σ₂ / 2))
  have hx_sq : x ^ 2 = ‖a n‖ ^ 2 / (n : ℝ) ^ σ₁ := by
    dsimp [x]
    have hexp1 : -(σ₁ / 2) * ((2 : ℕ) : ℝ) = -σ₁ := by
      push_cast
      ring
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(σ₁ / 2))) 2,
      ← Real.rpow_mul hn_pos.le, hexp1, Real.rpow_neg hn_pos.le, div_eq_mul_inv]
  have hy_sq : y ^ 2 = 1 / (n : ℝ) ^ σ₂ := by
    dsimp [y]
    have hexp2 : -(σ₂ / 2) * ((2 : ℕ) : ℝ) = -σ₂ := by
      push_cast
      ring
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-(σ₂ / 2))) 2,
      ← Real.rpow_mul hn_pos.le, hexp2, Real.rpow_neg hn_pos.le, one_div]
  have hxy : x * y = ‖a n‖ / (n : ℝ) ^ s.re := by
    dsimp [x, y]
    rw [mul_assoc, ← Real.rpow_add hn_pos,
      show -(σ₁ / 2) + -(σ₂ / 2) = -((σ₁ + σ₂) / 2) by ring, hσ,
      mul_div_cancel_left₀ s.re two_ne_zero, Real.rpow_neg hn_pos.le, div_eq_mul_inv]
  rw [← hx_sq, ← hy_sq, ← hxy]
  linarith [sq_nonneg (x - y)]

/-- Equal-exponent specialization of `two_mul_norm_term_le_norm_term_normSqSeq_add_one` at
`σ₁ = σ₂ = s.re`. -/
theorem two_mul_norm_term_le_at_re (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    2 * ‖LSeries.term a s n‖ ≤
      ‖LSeries.term (normSqSeq a) (s.re : ℂ) n‖ + ‖LSeries.term 1 (s.re : ℂ) n‖ :=
  two_mul_norm_term_le_norm_term_normSqSeq_add_one a s (by ring) n

/-- **Pointwise Cauchy–Schwarz `L² -> L¹` summability**: if `1 < s.re` and `LSeriesSummable`
holds for `normSqSeq a` at `s`, then `LSeriesSummable a s`. -/
theorem LSeriesSummable_of_normSqSeq {a : ℕ → ℂ} {s : ℂ} (hs : 1 < s.re)
    (hsq : LSeriesSummable (normSqSeq a) s) :
    LSeriesSummable a s := by
  have hsq_re : LSeriesSummable (normSqSeq a) (s.re : ℂ) :=
    (LSeriesSummable_iff_of_re_eq_re (by simp)).mp hsq
  have hzeta_re : LSeriesSummable 1 (s.re : ℂ) :=
    LSeriesSummable_one_iff.mpr (by simpa using hs)
  have hmaj : Summable fun n : ℕ ↦
      (‖LSeries.term (normSqSeq a) (s.re : ℂ) n‖ + ‖LSeries.term 1 (s.re : ℂ) n‖) / 2 :=
    (hsq_re.norm.add hzeta_re.norm).div_const 2
  refine .of_norm (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  linarith [two_mul_norm_term_le_at_re a s n]

/-- **Cauchy–Schwarz Second-Moment Abscissa Bridge (ε-form)**: for any sequence `a : ℕ → ℂ`, if
`LSeriesSummable (fun n ↦ ((‖a n‖ ^ 2 : ℝ) : ℂ)) (1 + 2 * ε)` holds for every real `ε > 0`, then
`LSeriesSummable a s` holds for every `s : ℂ` with `1 < s.re`. -/
theorem LSeriesSummable_of_forall_pos_norm_sq {a : ℕ → ℂ}
    (hsq : ∀ ε : ℝ, 0 < ε →
      LSeriesSummable (fun n ↦ ((‖a n‖ ^ 2 : ℝ) : ℂ)) (1 + 2 * (ε : ℂ)))
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable a s := by
  let ε : ℝ := (s.re - 1) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  have hre : (1 + 2 * (ε : ℂ)).re = s.re := by
    simp only [ε, add_re, one_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero,
      sub_zero]
    ring
  have hsq_s : LSeriesSummable (normSqSeq a) s :=
    (LSeriesSummable_iff_of_re_eq_re hre).mp (hsq ε hε)
  exact LSeriesSummable_of_normSqSeq hs hsq_s

/-- Under `∀ ε > 0, LSeriesSummable (fun n ↦ ((‖a n‖ ^ 2 : ℝ) : ℂ)) (1 + 2 * ε)`, the abscissa
of absolute convergence of `a` satisfies `abscissaOfAbsConv a ≤ 1`. -/
theorem abscissaOfAbsConv_le_one_of_forall_pos_norm_sq {a : ℕ → ℂ}
    (hsq : ∀ ε : ℝ, 0 < ε →
      LSeriesSummable (fun n ↦ ((‖a n‖ ^ 2 : ℝ) : ℂ)) (1 + 2 * (ε : ℂ))) :
    LSeries.abscissaOfAbsConv a ≤ 1 := by
  refine (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) fun y hy ↦ ?_)
  exact LSeriesSummable_of_forall_pos_norm_sq hsq (by simpa using hy)

/-- **General Cauchy–Schwarz Abscissa Interpolation**: for any `a : ℕ → ℂ` and `σ₀ : ℝ`, if
`abscissaOfAbsConv (fun n ↦ ((‖a n‖ ^ 2 : ℝ) : ℂ)) ≤ σ₀`, then `LSeriesSummable a s` holds for
every `s : ℂ` with `(σ₀ + 1) / 2 < s.re`. -/
theorem LSeriesSummable_of_abscissaOfAbsConv_norm_sq_le {a : ℕ → ℂ} {σ₀ : ℝ}
    (hsq : LSeries.abscissaOfAbsConv (fun n ↦ ((‖a n‖ ^ 2 : ℝ) : ℂ)) ≤ (σ₀ : EReal))
    {s : ℂ} (hs : (σ₀ + 1) / 2 < s.re) :
    LSeriesSummable a s := by
  let σ₁ : ℝ := s.re + (σ₀ - 1) / 2
  let σ₂ : ℝ := s.re - (σ₀ - 1) / 2
  have hσ₁_gt : σ₀ < σ₁ := by
    dsimp [σ₁]
    linarith
  have hσ₂_gt : 1 < σ₂ := by
    dsimp [σ₂]
    linarith
  have hsum₁ : LSeriesSummable (normSqSeq a) (σ₁ : ℂ) := by
    refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
    change LSeries.abscissaOfAbsConv (fun n ↦ ((‖a n‖ ^ 2 : ℝ) : ℂ)) < ((σ₁ : ℂ).re : EReal)
    rw [Complex.ofReal_re]
    exact hsq.trans_lt (EReal.coe_lt_coe_iff.mpr hσ₁_gt)
  have hsum₂ : LSeriesSummable 1 (σ₂ : ℂ) :=
    LSeriesSummable_one_iff.mpr (by simpa using hσ₂_gt)
  have hmaj : Summable fun n : ℕ ↦
      (‖LSeries.term (normSqSeq a) (σ₁ : ℂ) n‖ + ‖LSeries.term 1 (σ₂ : ℂ) n‖) / 2 :=
    (hsum₁.norm.add hsum₂.norm).div_const 2
  refine .of_norm (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  have hsum_σ : σ₁ + σ₂ = 2 * s.re := by
    dsimp [σ₁, σ₂]
    ring
  have hbound := two_mul_norm_term_le_norm_term_normSqSeq_add_one a s hsum_σ n
  linarith

/-- **General Cauchy–Schwarz Abscissa Bound**: if the second-moment series of `a : ℕ → ℂ` has
abscissa of absolute convergence at most `σ₀ : ℝ`, then
`abscissaOfAbsConv a ≤ ((σ₀ + 1) / 2 : ℝ)`. -/
theorem abscissaOfAbsConv_le_add_one_div_two_of_norm_sq {a : ℕ → ℂ} {σ₀ : ℝ}
    (hsq : LSeries.abscissaOfAbsConv (fun n ↦ ((‖a n‖ ^ 2 : ℝ) : ℂ)) ≤ (σ₀ : EReal)) :
    LSeries.abscissaOfAbsConv a ≤ (((σ₀ + 1) / 2 : ℝ) : EReal) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    LSeriesSummable_of_abscissaOfAbsConv_norm_sq_le hsq (by simpa using hy)

/-- **Rankin Fixed-Point Abscissa Reduction**: if
`abscissaOfAbsConv (fun n ↦ ((‖a n‖ ^ 2 : ℝ) : ℂ)) ≤ 1`, then `abscissaOfAbsConv a ≤ 1`. -/
theorem abscissaOfAbsConv_le_one_of_norm_sq_le_one {a : ℕ → ℂ}
    (hsq : LSeries.abscissaOfAbsConv (fun n ↦ ((‖a n‖ ^ 2 : ℝ) : ℂ)) ≤ 1) :
    LSeries.abscissaOfAbsConv a ≤ 1 := by
  have h1 : (1 : EReal) = ((1 : ℝ) : EReal) := rfl
  have h := abscissaOfAbsConv_le_add_one_div_two_of_norm_sq (σ₀ := 1) (h1 ▸ hsq)
  exact h.trans_eq (by norm_num)

/-- If `abscissaOfAbsConv (fun n ↦ ((‖a n‖ ^ 2 : ℝ) : ℂ)) ≤ 1`, then `LSeriesSummable a s` holds
for every `s : ℂ` with `1 < s.re`. -/
theorem LSeriesSummable_of_norm_sq_le_one {a : ℕ → ℂ}
    (hsq : LSeries.abscissaOfAbsConv (fun n ↦ ((‖a n‖ ^ 2 : ℝ) : ℂ)) ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable a s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re
    ((abscissaOfAbsConv_le_one_of_norm_sq_le_one hsq).trans_lt (by exact_mod_cast hs))

/-- Concrete inverse square-root sequence $a(n) = n^{-1/2}$ ($n \ge 1$, $a(0) = 0$) witnessing
sharpness of the Cauchy–Schwarz abscissa interpolation $(\sigma_0 + 1) / 2$ at $\sigma_0 = 0$. -/
def invSqrtSeq (n : ℕ) : ℂ :=
  if n = 0 then 0 else (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

/-- At `n = 0`, `invSqrtSeq` vanishes. -/
@[simp]
theorem invSqrtSeq_zero : invSqrtSeq 0 = 0 :=
  rfl

/-- At `n = 1`, `invSqrtSeq 1 = 1`. -/
@[simp]
theorem invSqrtSeq_one : invSqrtSeq 1 = 1 := by
  simp [invSqrtSeq]

/-- Sharpness witness (second moment): the second-moment series of `invSqrtSeq` has
`abscissaOfAbsConv ≤ 0`, converging absolutely for all `0 < s.re`. -/
theorem abscissaOfAbsConv_normSqSeq_invSqrtSeq_le_zero :
    LSeries.abscissaOfAbsConv (fun n ↦ ((‖invSqrtSeq n‖ ^ 2 : ℝ) : ℂ)) ≤ ((0 : ℝ) : EReal) := by
  have hle : ∃ C : ℝ, ∀ n ≠ 0,
      ‖(((‖invSqrtSeq n‖ ^ 2 : ℝ) : ℂ))‖ ≤ C * (n : ℝ) ^ (-1 : ℝ) := by
    refine ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hnn : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hn_pos.le _
    simp only [invSqrtSeq, hn, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg hnn, one_mul]
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
    norm_num
  have habsc := LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow hle
  have hzero : ((-1 : ℝ) : EReal) + 1 = ((0 : ℝ) : EReal) := by
    rw [← EReal.coe_one, ← EReal.coe_add]
    norm_num
  exact habsc.trans_eq hzero

/-- Sharpness witness (first moment): despite `abscissaOfAbsConv (‖invSqrtSeq ·‖^2) ≤ 0`, the
series `LSeries invSqrtSeq` fails to converge absolutely at `s = 1 / 2 > 0`. -/
theorem not_LSeriesSummable_invSqrtSeq_half :
    ¬ LSeriesSummable invSqrtSeq (1 / 2 : ℂ) := by
  intro hsum
  have hnorm := hsum.norm
  have hharm : Summable fun n : ℕ ↦ ((n : ℝ))⁻¹ := by
    refine hnorm.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hnn : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hn_pos.le _
    rw [LSeries.norm_term_eq]
    simp only [invSqrtSeq, hn, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg hnn,
      div_ofNat_re, one_re]
    rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
    norm_num
    exact Real.rpow_neg_one (n : ℝ)
  exact Real.not_summable_natCast_inv hharm

/-! ### 2. Unitary Shift Dictionary and Hecke's Unconditional Initial Abscissa Bound -/

/-- The **cuspidal unitary coordinate shift** $(k - 1) / 2 \in \mathbb{C}$ translating the unitary
`Sym¹` parameter $w$ (`Re(w) > 1`) to the classical arithmetic parameter $s = w + (k - 1) / 2$
(`Re(s) > (k + 1) / 2`). -/
def cuspShift (k : ℤ) : ℂ :=
  (((k : ℝ) - 1) / 2 : ℂ)

/-- Defining formula for `cuspShift`. -/
theorem cuspShift_def (k : ℤ) :
    cuspShift k = (((k : ℝ) - 1) / 2 : ℂ) :=
  rfl

/-- Real part of `cuspShift k`. -/
@[simp]
theorem cuspShift_re (k : ℤ) :
    (cuspShift k).re = ((k : ℝ) - 1) / 2 := by
  simp [cuspShift]

/-- Imaginary part of `cuspShift k`. -/
@[simp]
theorem cuspShift_im (k : ℤ) :
    (cuspShift k).im = 0 := by
  simp [cuspShift]

/-- Complex conjugation fixes `cuspShift k`. -/
@[simp]
theorem conj_cuspShift (k : ℤ) :
    starRingEnd ℂ (cuspShift k) = cuspShift k :=
  Complex.conj_eq_iff_im.mpr (cuspShift_im k)

/-- In weight `k = 1`, the cuspidal unitary shift vanishes. -/
@[simp]
theorem cuspShift_one : cuspShift 1 = 0 := by
  simp [cuspShift]

/-- In weight `k = 12` (Ramanujan's discriminant weight), `cuspShift 12 = 11 / 2`. -/
@[simp]
theorem cuspShift_twelve : cuspShift 12 = (11 / 2 : ℂ) := by
  norm_num [cuspShift]

/-- Half-plane equivalence under `cuspShift k`: `((k : ℝ) + 1) / 2 < (w + cuspShift k).re` holds
if and only if `1 < w.re`. -/
theorem half_add_lt_add_cuspShift_re_iff (k : ℤ) (w : ℂ) :
    ((k : ℝ) + 1) / 2 < (w + cuspShift k).re ↔ 1 < w.re := by
  simp only [add_re, cuspShift_re]
  constructor
  · intro h
    linarith
  · intro h
    linarith

section NewformShift

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Arithmetic weight-scaling formula expressing the `n`-th `q`-expansion coefficient of a
newform `f` as `f.symmPowerCoeff 1 n * n ^ ((k - 1) / 2)` for every `n : ℕ`. -/
theorem qExpansion_coeff_eq_symmPowerCoeff_one_mul (f : Newform N k) (n : ℕ) :
    (qExpansion 1 f.toCuspForm).coeff n =
      f.symmPowerCoeff 1 n * (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have ha0 : (qExpansion 1 f.toCuspForm).coeff 0 = 0 :=
      CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map N)
    simp [ha0]
  · have hr_pos : 0 < (n : ℝ) ^ (((k : ℝ) - 1) / 2) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _
    have hc_ne : (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hr_pos.ne'
    rw [f.symmPowerCoeff_one_eq_unitary n, div_mul_cancel₀ _ hc_ne]

/-- Termwise Dirichlet-series identity relating `f.symmPowerCoeff 1` at `s` to
`(qExpansion 1 f.toCuspForm).coeff` at `s + ((k - 1) / 2)`. -/
theorem term_symmPowerCoeff_one_eq_qExpansion (f : Newform N k) (s : ℂ) (n : ℕ) :
    LSeries.term (f.symmPowerCoeff 1) s n =
      LSeries.term (fun m ↦ (qExpansion 1 f.toCuspForm).coeff m)
        (s + (((k : ℝ) - 1) / 2 : ℂ)) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hc : (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) =
      (n : ℂ) ^ ((((k : ℝ) - 1) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
  have hterm : f.symmPowerCoeff 1 n =
      (qExpansion 1 f.toCuspForm).coeff n *
        (n : ℂ) ^ (-((((k : ℝ) - 1) / 2 : ℝ) : ℂ)) := by
    rw [f.symmPowerCoeff_one_eq_unitary n, hc, Complex.cpow_neg, div_eq_mul_inv]
  have hshift : ((((k : ℝ) - 1) / 2 : ℝ) : ℂ) = (((k : ℝ) - 1) / 2 : ℂ) := by
    push_cast
    rfl
  simpa only [LSeries.term_of_ne_zero hn, hterm, hshift] using
    TauCeti.LSeries.term_mul_natCast_cpow_neg
      (fun m ↦ (qExpansion 1 f.toCuspForm).coeff m) ((((k : ℝ) - 1) / 2 : ℝ) : ℂ) s n

/-- **Unitary `Sym¹` Summability Dictionary**: `LSeriesSummable (f.symmPowerCoeff 1) s` holds if
and only if `LSeriesSummable` holds for `(qExpansion 1 f.toCuspForm).coeff` at
`s + (((k : ℝ) - 1) / 2 : ℂ)`. -/
theorem LSeriesSummable_symmPowerCoeff_one_iff_qExpansion (f : Newform N k) (s : ℂ) :
    LSeriesSummable (f.symmPowerCoeff 1) s ↔
      LSeriesSummable (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n)
        (s + (((k : ℝ) - 1) / 2 : ℂ)) := by
  simp only [LSeriesSummable, funext (term_symmPowerCoeff_one_eq_qExpansion f s)]

/-- **Unitary `Sym¹` `LSeries` Shift Identity**: for every `s : ℂ`,
`LSeries (f.symmPowerCoeff 1) s = LSeries a_f (s + (k - 1) / 2)`. -/
theorem LSeries_symmPowerCoeff_one_eq_qExpansion (f : Newform N k) (s : ℂ) :
    LSeries (f.symmPowerCoeff 1) s =
      LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n)
        (s + (((k : ℝ) - 1) / 2 : ℂ)) :=
  tsum_congr (term_symmPowerCoeff_one_eq_qExpansion f s)

/-- Equivalence of abscissa bounds between `(qExpansion 1 f.toCuspForm).coeff` at
`σ + (k - 1) / 2` and `f.symmPowerCoeff 1` at `σ`. -/
theorem abscissaOfAbsConv_qExpansion_le_iff (f : Newform N k) (σ : ℝ) :
    LSeries.abscissaOfAbsConv (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) ≤
        ((σ + ((k : ℝ) - 1) / 2 : ℝ) : EReal) ↔
      LSeries.abscissaOfAbsConv (f.symmPowerCoeff 1) ≤ (σ : EReal) := by
  constructor
  · intro habsc
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
    rw [LSeriesSummable_symmPowerCoeff_one_iff_qExpansion]
    refine LSeriesSummable_of_abscissaOfAbsConv_lt_re (habsc.trans_lt ?_)
    have hre : (y : ℂ) + (((k : ℝ) - 1) / 2 : ℂ) = ((y + ((k : ℝ) - 1) / 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hre, Complex.ofReal_re, EReal.coe_lt_coe_iff]
    linarith
  · intro habsc
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
    let w : ℂ := ((y - ((k : ℝ) - 1) / 2 : ℝ) : ℂ)
    have hw : LSeriesSummable (f.symmPowerCoeff 1) w := by
      refine LSeriesSummable_of_abscissaOfAbsConv_lt_re (habsc.trans_lt ?_)
      simp only [w, Complex.ofReal_re, EReal.coe_lt_coe_iff]
      linarith
    rw [LSeriesSummable_symmPowerCoeff_one_iff_qExpansion] at hw
    have hw_eq : w + (((k : ℝ) - 1) / 2 : ℂ) = (y : ℂ) := by
      dsimp [w]
      push_cast
      ring
    rwa [hw_eq] at hw

/-- Specialization at `σ = 1`: `abscissaOfAbsConv a_f ≤ (k + 1) / 2` iff
`abscissaOfAbsConv (f.symmPowerCoeff 1) ≤ 1`. -/
theorem abscissaOfAbsConv_qExpansion_le_half_add_iff_symmPowerCoeff_one_le_one
    (f : Newform N k) :
    LSeries.abscissaOfAbsConv (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) ≤
        ((((k : ℝ) + 1) / 2 : ℝ) : EReal) ↔
      LSeries.abscissaOfAbsConv (f.symmPowerCoeff 1) ≤ 1 := by
  have h := abscissaOfAbsConv_qExpansion_le_iff f 1
  have h1 : (1 : ℝ) + ((k : ℝ) - 1) / 2 = ((k : ℝ) + 1) / 2 := by ring
  simpa [h1] using h

/-- **Hecke's Cusp-Decay Asymptotic** on `Gamma1 N`: the Fourier coefficients of `f` satisfy
`a_n(f) = O(n ^ (k / 2))`. -/
theorem qExpansion_coeff_isBigO_rpow_half (f : Newform N k) :
    (fun n : ℕ ↦ (qExpansion 1 f.toCuspForm).coeff n) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((k : ℝ) / 2) := by
  simpa [CongruenceSubgroup.strictWidthInfty_Gamma1] using
    CuspFormClass.qExpansion_isBigO f.toCuspForm

/-- **Hecke's Unitary Coefficient Bound**: for any newform `f : Newform N k`,
`f.symmPowerCoeff 1 =O[atTop] fun n ↦ (n : ℝ) ^ (1 / 2 : ℝ)`. -/
theorem symmPowerCoeff_one_isBigO_rpow_half (f : Newform N k) :
    f.symmPowerCoeff 1 =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, _, hC⟩ := (qExpansion_coeff_isBigO_rpow_half f).exists_nonneg
  rw [Asymptotics.isBigOWith_iff] at hC
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC, eventually_ge_atTop 1] with n hn_bd hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < (n : ℝ) ^ (((k : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hn_pos _
  have h12_nonneg : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hn_pos.le _
  have hk_nonneg : 0 ≤ (n : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_nonneg hn_pos.le _
  rw [Real.norm_of_nonneg hk_nonneg] at hn_bd
  rw [f.symmPowerCoeff_one_eq_unitary n, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hr_pos.le, Real.norm_of_nonneg h12_nonneg, div_le_iff₀ hr_pos]
  calc
    ‖(qExpansion 1 f.toCuspForm).coeff n‖ ≤ C * (n : ℝ) ^ ((k : ℝ) / 2) := hn_bd
    _ = C * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (((k : ℝ) - 1) / 2)) := by
      rw [← Real.rpow_add hn_pos]
      congr 2
      ring
    _ = C * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by ring

/-- **Hecke's Second-Moment Coefficient Bound**:
`(fun n ↦ ‖f.symmPowerCoeff 1 n‖ ^ 2) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ)`. -/
theorem norm_sq_symmPowerCoeff_one_isBigO_rpow_one (f : Newform N k) :
    (fun n : ℕ ↦ ‖f.symmPowerCoeff 1 n‖ ^ 2) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
  have hsq := (symmPowerCoeff_one_isBigO_rpow_half f).norm_left.pow 2
  refine hsq.congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hn_nonneg]
  norm_num

/-- Complex-cast form of Hecke's second-moment bound:
`(fun n ↦ ((‖f.symmPowerCoeff 1 n‖ ^ 2 : ℝ) : ℂ)) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ)`. -/
theorem normSqSeq_symmPowerCoeff_one_isBigO_rpow_one (f : Newform N k) :
    (fun n : ℕ ↦ ((‖f.symmPowerCoeff 1 n‖ ^ 2 : ℝ) : ℂ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
  rw [← Asymptotics.isBigO_norm_left]
  refine (norm_sq_symmPowerCoeff_one_isBigO_rpow_one f).congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

private lemma ereal_coe_two : ((2 : ℝ) : EReal) = (2 : EReal) := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, EReal.coe_add, EReal.coe_one]
  exact one_add_one_eq_two

/-- **Hecke's Unconditional Initial Second-Moment Abscissa Bound**: for any newform
`f : Newform N k`, `abscissaOfAbsConv (fun n ↦ ((‖f.symmPowerCoeff 1 n‖ ^ 2 : ℝ) : ℂ)) ≤ 2`. -/
theorem abscissaOfAbsConv_norm_sq_symmPowerCoeff_one_le_two (f : Newform N k) :
    LSeries.abscissaOfAbsConv (fun n ↦ ((‖f.symmPowerCoeff 1 n‖ ^ 2 : ℝ) : ℂ)) ≤ 2 := by
  have h := LSeries.abscissaOfAbsConv_le_of_isBigO_rpow
    (normSqSeq_symmPowerCoeff_one_isBigO_rpow_one f)
  have htwo : ((1 : ℝ) : EReal) + 1 = (2 : EReal) := by
    rw [EReal.coe_one]
    exact one_add_one_eq_two
  exact h.trans_eq htwo

/-- **Hecke's Unconditional Initial Second-Moment Summability**: for any newform `f : Newform N k`,
`LSeriesSummable (fun n ↦ ((‖f.symmPowerCoeff 1 n‖ ^ 2 : ℝ) : ℂ)) s` holds unconditionally for
every `s : ℂ` with `2 < s.re`. -/
theorem LSeriesSummable_norm_sq_symmPowerCoeff_one_of_two_lt_re (f : Newform N k)
    {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun n ↦ ((‖f.symmPowerCoeff 1 n‖ ^ 2 : ℝ) : ℂ)) s := by
  refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
  exact (abscissaOfAbsConv_norm_sq_symmPowerCoeff_one_le_two f).trans_lt
    (ereal_coe_two ▸ EReal.coe_lt_coe_iff.mpr hs)

/-- Hecke's unconditional first-moment abscissa bound `abscissaOfAbsConv (f.symmPowerCoeff 1) ≤
3 / 2`, deduced from `abscissaOfAbsConv_norm_sq_symmPowerCoeff_one_le_two` and
`abscissaOfAbsConv_le_add_one_div_two_of_norm_sq`. -/
theorem abscissaOfAbsConv_symmPowerCoeff_one_le_three_halves (f : Newform N k) :
    LSeries.abscissaOfAbsConv (f.symmPowerCoeff 1) ≤ ((3 / 2 : ℝ) : EReal) := by
  have hle : LSeries.abscissaOfAbsConv (fun n ↦ ((‖f.symmPowerCoeff 1 n‖ ^ 2 : ℝ) : ℂ)) ≤
      ((2 : ℝ) : EReal) :=
    (abscissaOfAbsConv_norm_sq_symmPowerCoeff_one_le_two f).trans_eq ereal_coe_two.symm
  exact (abscissaOfAbsConv_le_add_one_div_two_of_norm_sq hle).trans_eq (by norm_num)

end NewformShift

/-! ### 3. Analytic Continuation of `ModularForm.L` Agreement Down to `Re(s) > (k + 1) / 2` -/

section AnalyticContinuation

variable {N : ℕ} [NeZero N] {k : ℤ}

private lemma newform_qExpansion_coeff_mul (f : Newform N k) {m n : ℕ} (hcop : m.Coprime n) :
    (qExpansion 1 f.toCuspForm).coeff (m * n) =
      (qExpansion 1 f.toCuspForm).coeff m * (qExpansion 1 f.toCuspForm).coeff n := by
  have h := f.toEigenform.qExpansion_coeff_mul f.toEigenform_qExpansion_coeff_one hcop
  rwa [Newform.toEigenform_toCuspForm] at h

private lemma newform_qExpansion_coeff_prime_pow_add_two (f : Newform N k) {p : ℕ}
    (hp : p.Prime) (r : ℕ) :
    (qExpansion 1 f.toCuspForm).coeff (p ^ (r + 2)) =
      (qExpansion 1 f.toCuspForm).coeff p * (qExpansion 1 f.toCuspForm).coeff (p ^ (r + 1)) -
        (f.dirichletLift p * (p : ℂ) ^ (k - 1)) *
          (qExpansion 1 f.toCuspForm).coeff (p ^ r) := by
  have h := f.toEigenform.qExpansion_coeff_prime_pow_add_two
    f.toEigenform_qExpansion_coeff_one hp r
  simpa only [Newform.toEigenform_toCuspForm, Newform.toEigenform_χ, Newform.dirichletLift_def,
    ← mul_assoc] using h

/-- **General Cuspidal Analytic Continuation Agreement**: for any cusp form `g` of positive weight
`0 < k` on `Gamma1 N` and any real abscissa bound `σ₀ : ℝ` with
`abscissaOfAbsConv (fun n ↦ (qExpansion 1 g).coeff n) ≤ σ₀`, Mathlib's entire `ModularForm.L hk g`
agrees with `LSeries (fun n ↦ (qExpansion 1 g).coeff n)` throughout `σ₀ < s.re`. -/
theorem cuspForm_L_eq_LSeries_qExpansion_of_abscissaOfAbsConv_le
    (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (hk : 0 < k) {σ₀ : ℝ}
    (habsc : LSeries.abscissaOfAbsConv (fun n ↦ (qExpansion 1 g).coeff n) ≤ (σ₀ : EReal))
    {s : ℂ} (hs : σ₀ < s.re) :
    ModularForm.L hk g s = LSeries (fun n ↦ (qExpansion 1 g).coeff n) s := by
  let U : Set ℂ := {z : ℂ | σ₀ < z.re}
  have hM_an : AnalyticOnNhd ℂ (ModularForm.L hk g) U := fun z _ ↦
    (CuspForm.differentiable_L hk g).analyticAt z
  have hL_an : AnalyticOnNhd ℂ (LSeries fun n ↦ (qExpansion 1 g).coeff n) U :=
    (LSeries_analyticOnNhd _).mono fun z (hz : σ₀ < z.re) ↦
      habsc.trans_lt (EReal.coe_lt_coe_iff.mpr hz)
  let w : ℂ := ((max σ₀ ((k : ℝ) / 2 + 1) + 1 : ℝ) : ℂ)
  have hw_mem : w ∈ U := by
    simp only [U, Set.mem_ofPred_eq, w, Complex.ofReal_re]
    linarith [le_max_left σ₀ ((k : ℝ) / 2 + 1)]
  have hw_hecke : (k : ℝ) / 2 + 1 < w.re := by
    simp only [w, Complex.ofReal_re]
    linarith [le_max_right σ₀ ((k : ℝ) / 2 + 1)]
  have hev : ModularForm.L hk g =ᶠ[𝓝 w] LSeries (fun n ↦ (qExpansion 1 g).coeff n) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw_hecke]
      with z hz
    symm
    simpa [CongruenceSubgroup.strictWidthInfty_Gamma1] using
      CuspForm.LSeries_qExpansion_coeff_eq hk g hz
  exact hM_an.eqOn_of_preconnected_of_eventuallyEq hL_an
    (convex_halfSpace_re_gt σ₀).isPreconnected hw_mem hev hs

/-- **Newform Analytic Continuation Agreement (`σ₀`-parameterized)**: for any newform
`f : Newform N k` (`hk : 0 < k`) and any `σ₀ : ℝ` with
`abscissaOfAbsConv (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) ≤ σ₀`,
`ModularForm.L hk f.toCuspForm s = LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s`
for every `s : ℂ` with `σ₀ < s.re`. -/
theorem L_eq_LSeries_qExpansion_of_abscissaOfAbsConv_le (f : Newform N k) (hk : 0 < k)
    {σ₀ : ℝ}
    (habsc : LSeries.abscissaOfAbsConv (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) ≤
      (σ₀ : EReal))
    {s : ℂ} (hs : σ₀ < s.re) :
    ModularForm.L hk f.toCuspForm s =
      LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s :=
  cuspForm_L_eq_LSeries_qExpansion_of_abscissaOfAbsConv_le f.toCuspForm hk habsc hs

/-- **Newform Euler-Product Nonvanishing (`σ₀`-parameterized)**: for any newform `f : Newform N k`
(`hk : 0 < k`) and any `σ₀ : ℝ` bounding `abscissaOfAbsConv a_f`, `ModularForm.L hk f.toCuspForm`
has no zeros on `σ₀ < s.re`. -/
theorem L_ne_zero_of_abscissaOfAbsConv_le (f : Newform N k) (hk : 0 < k) {σ₀ : ℝ}
    (habsc : LSeries.abscissaOfAbsConv (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) ≤
      (σ₀ : EReal))
    {s : ℂ} (hs : σ₀ < s.re) :
    ModularForm.L hk f.toCuspForm s ≠ 0 := by
  rw [L_eq_LSeries_qExpansion_of_abscissaOfAbsConv_le f hk habsc hs]
  have hsum : LSeriesSummable (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (habsc.trans_lt (EReal.coe_lt_coe_iff.mpr hs))
  exact TauCeti.LSeries.LSeries_ne_zero_of_recurrence
    (c := fun q ↦ f.dirichletLift q * (q : ℂ) ^ (k - 1)) f.isNorm
    (fun {_ _} _ _ hcop ↦ newform_qExpansion_coeff_mul f hcop)
    (fun _ hp r ↦ newform_qExpansion_coeff_prime_pow_add_two f hp r)
    hsum

/-- **Euler-product `HasProd` representation** of `ModularForm.L hk f.toCuspForm` throughout any
half-plane `σ₀ < s.re` where `abscissaOfAbsConv a_f ≤ σ₀`. -/
theorem L_eulerProduct_hasProd_of_abscissaOfAbsConv_le (f : Newform N k) (hk : 0 < k) {σ₀ : ℝ}
    (habsc : LSeries.abscissaOfAbsConv (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) ≤
      (σ₀ : EReal))
    {s : ℂ} (hs : σ₀ < s.re) :
    HasProd (fun p : Nat.Primes ↦
        (1 - (qExpansion 1 f.toCuspForm).coeff p.val * (p.val : ℂ) ^ (-s) +
          f.dirichletLift p.val * (p.val : ℂ) ^ (k - 1) * (p.val : ℂ) ^ (-2 * s))⁻¹)
      (ModularForm.L hk f.toCuspForm s) := by
  rw [L_eq_LSeries_qExpansion_of_abscissaOfAbsConv_le f hk habsc hs]
  have hsum : LSeriesSummable (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (habsc.trans_lt (EReal.coe_lt_coe_iff.mpr hs))
  let c : ℕ → ℂ := fun q ↦ f.dirichletLift q * (q : ℂ) ^ (k - 1)
  have hp_prod := TauCeti.LSeries.LSeries_eulerProduct_hasProd_of_recurrence
    (c := c) f.isNorm
    (fun {_ _} _ _ hcop ↦ newform_qExpansion_coeff_mul f hcop)
    (fun _ hp r ↦ newform_qExpansion_coeff_prime_pow_add_two f hp r)
    hsum
  exact hp_prod.congr_fun fun p ↦ rfl

/-- Specialization at `σ₀ = (k + 1) / 2` under `abscissaOfAbsConv (f.symmPowerCoeff 1) ≤ 1`:
`ModularForm.L hk f.toCuspForm s` equals `LSeries a_f s` for all `((k : ℝ) + 1) / 2 < s.re`. -/
theorem L_eq_LSeries_qExpansion_of_symmPowerCoeff_one_le_one (f : Newform N k) (hk : 0 < k)
    (habsc : LSeries.abscissaOfAbsConv (f.symmPowerCoeff 1) ≤ 1)
    {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    ModularForm.L hk f.toCuspForm s =
      LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s :=
  L_eq_LSeries_qExpansion_of_abscissaOfAbsConv_le f hk
    ((abscissaOfAbsConv_qExpansion_le_half_add_iff_symmPowerCoeff_one_le_one f).mpr habsc) hs

/-- Specialization at `σ₀ = (k + 1) / 2` under `abscissaOfAbsConv (f.symmPowerCoeff 1) ≤ 1`:
`ModularForm.L hk f.toCuspForm s ≠ 0` for all `((k : ℝ) + 1) / 2 < s.re`. -/
theorem L_ne_zero_of_symmPowerCoeff_one_le_one (f : Newform N k) (hk : 0 < k)
    (habsc : LSeries.abscissaOfAbsConv (f.symmPowerCoeff 1) ≤ 1)
    {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    ModularForm.L hk f.toCuspForm s ≠ 0 :=
  L_ne_zero_of_abscissaOfAbsConv_le f hk
    ((abscissaOfAbsConv_qExpansion_le_half_add_iff_symmPowerCoeff_one_le_one f).mpr habsc) hs

/-- Shifted unitary identification under `abscissaOfAbsConv (f.symmPowerCoeff 1) ≤ 1`: for all
`w : ℂ` with `1 < w.re`, `LSeries (f.symmPowerCoeff 1) w = ModularForm.L hk f.toCuspForm (w +
(((k : ℝ) - 1) / 2 : ℂ))`. -/
theorem LSeries_symmPowerCoeff_one_eq_L_shift_of_le_one (f : Newform N k) (hk : 0 < k)
    (habsc : LSeries.abscissaOfAbsConv (f.symmPowerCoeff 1) ≤ 1)
    {w : ℂ} (hw : 1 < w.re) :
    LSeries (f.symmPowerCoeff 1) w =
      ModularForm.L hk f.toCuspForm (w + (((k : ℝ) - 1) / 2 : ℂ)) := by
  have hs : ((k : ℝ) + 1) / 2 < (w + (((k : ℝ) - 1) / 2 : ℂ)).re := by
    simpa [cuspShift] using (half_add_lt_add_cuspShift_re_iff k w).mpr hw
  rw [LSeries_symmPowerCoeff_one_eq_qExpansion,
    L_eq_LSeries_qExpansion_of_symmPowerCoeff_one_le_one f hk habsc hs]

/-- Under Rankin's second-moment abscissa bound
`abscissaOfAbsConv (fun n ↦ ((‖f.symmPowerCoeff 1 n‖ ^ 2 : ℝ) : ℂ)) ≤ 1`,
`ModularForm.L hk f.toCuspForm s` agrees with `LSeries a_f s` on `((k : ℝ) + 1) / 2 < s.re`. -/
theorem L_eq_LSeries_qExpansion_of_norm_sq_abscissa_le_one (f : Newform N k) (hk : 0 < k)
    (hsq : LSeries.abscissaOfAbsConv (fun n ↦ ((‖f.symmPowerCoeff 1 n‖ ^ 2 : ℝ) : ℂ)) ≤ 1)
    {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    ModularForm.L hk f.toCuspForm s =
      LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s :=
  L_eq_LSeries_qExpansion_of_symmPowerCoeff_one_le_one f hk
    (abscissaOfAbsConv_le_one_of_norm_sq_le_one hsq) hs

/-- Under Rankin's second-moment abscissa bound
`abscissaOfAbsConv (fun n ↦ ((‖f.symmPowerCoeff 1 n‖ ^ 2 : ℝ) : ℂ)) ≤ 1`,
`ModularForm.L hk f.toCuspForm s ≠ 0` on `((k : ℝ) + 1) / 2 < s.re`. -/
theorem L_ne_zero_of_norm_sq_abscissa_le_one (f : Newform N k) (hk : 0 < k)
    (hsq : LSeries.abscissaOfAbsConv (fun n ↦ ((‖f.symmPowerCoeff 1 n‖ ^ 2 : ℝ) : ℂ)) ≤ 1)
    {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    ModularForm.L hk f.toCuspForm s ≠ 0 :=
  L_ne_zero_of_symmPowerCoeff_one_le_one f hk
    (abscissaOfAbsConv_le_one_of_norm_sq_le_one hsq) hs

/-- Under Rankin's second-moment abscissa bound, for all `1 < w.re`,
`LSeries (f.symmPowerCoeff 1) w = ModularForm.L hk f.toCuspForm (w + (((k : ℝ) - 1) / 2 : ℂ))`. -/
theorem LSeries_symmPowerCoeff_one_eq_L_shift_of_norm_sq_le_one (f : Newform N k) (hk : 0 < k)
    (hsq : LSeries.abscissaOfAbsConv (fun n ↦ ((‖f.symmPowerCoeff 1 n‖ ^ 2 : ℝ) : ℂ)) ≤ 1)
    {w : ℂ} (hw : 1 < w.re) :
    LSeries (f.symmPowerCoeff 1) w =
      ModularForm.L hk f.toCuspForm (w + (((k : ℝ) - 1) / 2 : ℂ)) :=
  LSeries_symmPowerCoeff_one_eq_L_shift_of_le_one f hk
    (abscissaOfAbsConv_le_one_of_norm_sq_le_one hsq) hw

/-- Under `ModularForm.HasDeligneGoodPrimeBound`, `abscissaOfAbsConv (f.symmPowerCoeff 1) ≤ 1`. -/
theorem abscissaOfAbsConv_symmPowerCoeff_one_le_one_of_deligne (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k) :
    LSeries.abscissaOfAbsConv (f.symmPowerCoeff 1) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    f.LSeriesSummable_symmPowerCoeff hD 1 (by simpa using hy)

/-- Under `ModularForm.HasDeligneGoodPrimeBound`, `ModularForm.L hk f.toCuspForm s` agrees with
`LSeries a_f s` on `((k : ℝ) + 1) / 2 < s.re`. -/
theorem L_eq_LSeries_qExpansion_of_deligne (f : Newform N k) (hk : 0 < k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    ModularForm.L hk f.toCuspForm s =
      LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s :=
  L_eq_LSeries_qExpansion_of_symmPowerCoeff_one_le_one f hk
    (abscissaOfAbsConv_symmPowerCoeff_one_le_one_of_deligne f hD) hs

/-- Under `ModularForm.HasDeligneGoodPrimeBound`, `ModularForm.L hk f.toCuspForm s ≠ 0` on
`((k : ℝ) + 1) / 2 < s.re`. -/
theorem L_ne_zero_of_deligne (f : Newform N k) (hk : 0 < k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    ModularForm.L hk f.toCuspForm s ≠ 0 :=
  L_ne_zero_of_symmPowerCoeff_one_le_one f hk
    (abscissaOfAbsConv_symmPowerCoeff_one_le_one_of_deligne f hD) hs

/-- Under `ModularForm.HasDeligneGoodPrimeBound`, `LSeries (f.symmPowerCoeff 1) w` equals
`ModularForm.L hk f.toCuspForm (w + (((k : ℝ) - 1) / 2 : ℂ))` for all `1 < w.re`. -/
theorem LSeries_symmPowerCoeff_one_eq_L_shift_of_deligne (f : Newform N k) (hk : 0 < k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    {w : ℂ} (hw : 1 < w.re) :
    LSeries (f.symmPowerCoeff 1) w =
      ModularForm.L hk f.toCuspForm (w + (((k : ℝ) - 1) / 2 : ℂ)) :=
  LSeries_symmPowerCoeff_one_eq_L_shift_of_le_one f hk
    (abscissaOfAbsConv_symmPowerCoeff_one_le_one_of_deligne f hD) hw

/-- Under `ModularForm.HasDeligneGoodPrimeBound`, the negative logarithmic derivative of the
shifted entire function `z ↦ ModularForm.L hk f.toCuspForm (z + (k - 1) / 2)` on `1 < w.re`
equals the von Mangoldt weighted `Sym¹` Dirichlet series. -/
theorem neg_logDeriv_L_shift_eq_of_deligne (f : Newform N k) (hk : 0 < k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    {w : ℂ} (hw : 1 < w.re) :
    -logDeriv (fun z : ℂ ↦ ModularForm.L hk f.toCuspForm (z + (((k : ℝ) - 1) / 2 : ℂ))) w =
      LSeries (fun n ↦ f.symmPowerLogDerivCoeff 1 n * ArithmeticFunction.vonMangoldt n) w := by
  have hev : (fun z : ℂ ↦ ModularForm.L hk f.toCuspForm (z + (((k : ℝ) - 1) / 2 : ℂ))) =ᶠ[𝓝 w]
      LSeries (f.symmPowerCoeff 1) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with z hz
    exact (LSeries_symmPowerCoeff_one_eq_L_shift_of_deligne f hk hD hz).symm
  rw [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, ← logDeriv_apply,
    f.neg_logDeriv_LSeries_symmPowerCoeff_eq hD 1 hw]

/-- **Unconditional Cuspidal Continuation Agreement** down to `((k : ℝ) + 1) / 2 < s.re`,
combining `L_eq_LSeries_qExpansion_of_abscissaOfAbsConv_le` with the mean-square cuspidal
abscissa bound. -/
theorem L_eq_LSeries_qExpansion_of_half_add_lt_re (f : Newform N k) (hk : 0 < k)
    {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    ModularForm.L hk f.toCuspForm s =
      LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s := by
  refine L_eq_LSeries_qExpansion_of_abscissaOfAbsConv_le f hk ?_ hs
  simpa [CongruenceSubgroup.strictWidthInfty_Gamma1] using
    CuspForm.abscissaOfAbsConv_qExpansion_coeff_le f.toCuspForm

/-- **Unconditional Nonvanishing of `ModularForm.L`** throughout the open half-plane
`((k : ℝ) + 1) / 2 < s.re`, extending `HeckeRing.GL2.Newform.L_ne_zero_of_lt_re` from
`(k : ℝ) / 2 + 1 < s.re` all the way to the edge `((k : ℝ) + 1) / 2 < s.re`. -/
theorem L_ne_zero_of_half_add_lt_re (f : Newform N k) (hk : 0 < k)
    {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    ModularForm.L hk f.toCuspForm s ≠ 0 := by
  refine L_ne_zero_of_abscissaOfAbsConv_le f hk ?_ hs
  simpa [CongruenceSubgroup.strictWidthInfty_Gamma1] using
    CuspForm.abscissaOfAbsConv_qExpansion_coeff_le f.toCuspForm

/-- Unconditional unitary shift agreement on `1 < w.re`:
`LSeries (f.symmPowerCoeff 1) w = ModularForm.L hk f.toCuspForm (w + (((k : ℝ) - 1) / 2 : ℂ))`. -/
theorem LSeries_symmPowerCoeff_one_eq_L_shift (f : Newform N k) (hk : 0 < k)
    {w : ℂ} (hw : 1 < w.re) :
    LSeries (f.symmPowerCoeff 1) w =
      ModularForm.L hk f.toCuspForm (w + (((k : ℝ) - 1) / 2 : ℂ)) := by
  have hs : ((k : ℝ) + 1) / 2 < (w + (((k : ℝ) - 1) / 2 : ℂ)).re := by
    simpa [cuspShift] using (half_add_lt_add_cuspShift_re_iff k w).mpr hw
  rw [LSeries_symmPowerCoeff_one_eq_qExpansion,
    L_eq_LSeries_qExpansion_of_half_add_lt_re f hk hs]

end AnalyticContinuation

/-! ### 4. Global Schwarz-Reflection Conjugation Law on All of `ℂ` -/

/-- The **Schwarz reflection** $s \mapsto \overline{F(\overline{s})}$ of a complex function
$F : \mathbb{C} \to \mathbb{C}$ across the real axis. -/
def schwarzReflect (F : ℂ → ℂ) (s : ℂ) : ℂ :=
  starRingEnd ℂ (F (starRingEnd ℂ s))

/-- Pointwise evaluation of `schwarzReflect`. -/
@[simp]
theorem schwarzReflect_apply (F : ℂ → ℂ) (s : ℂ) :
    schwarzReflect F s = starRingEnd ℂ (F (starRingEnd ℂ s)) :=
  rfl

/-- Applying `schwarzReflect` twice returns `F`. -/
@[simp]
theorem schwarzReflect_schwarzReflect (F : ℂ → ℂ) :
    schwarzReflect (schwarzReflect F) = F := by
  ext s
  simp [schwarzReflect]

/-- Complex differentiability at `s` of `schwarzReflect F` from `HasDerivAt` at `conj s`. -/
theorem hasDerivAt_schwarzReflect {F : ℂ → ℂ} {s f' : ℂ}
    (h : HasDerivAt F f' (starRingEnd ℂ s)) :
    HasDerivAt (schwarzReflect F) (starRingEnd ℂ f') s := by
  change HasDerivAt (starRingEnd ℂ ∘ F ∘ starRingEnd ℂ) (starRingEnd ℂ f') s
  rw [← Complex.conj_conj s]
  exact h.conj_conj

/-- If `F : ℂ → ℂ` is entire (`Differentiable ℂ F`), then `schwarzReflect F` is entire. -/
theorem differentiable_schwarzReflect {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (schwarzReflect F) := fun s ↦
  (hasDerivAt_schwarzReflect (hF (starRingEnd ℂ s)).hasDerivAt).differentiableAt

/-- Derivative commutation formula for `schwarzReflect F` at every `s : ℂ`. -/
@[simp]
theorem deriv_schwarzReflect (F : ℂ → ℂ) (s : ℂ) :
    deriv (schwarzReflect F) s = starRingEnd ℂ (deriv F (starRingEnd ℂ s)) :=
  congrFun (deriv_conj_conj (f := F)) s

/-- Logarithmic-derivative commutation formula for `schwarzReflect F` at every `s : ℂ`. -/
theorem logDeriv_schwarzReflect (F : ℂ → ℂ) (s : ℂ) :
    logDeriv (schwarzReflect F) s = starRingEnd ℂ (logDeriv F (starRingEnd ℂ s)) := by
  rw [logDeriv_apply, logDeriv_apply, deriv_schwarzReflect, schwarzReflect_apply, ← map_div₀]

section ConjugationLaw

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **Global Schwarz-Reflection Identity (functional form)**: for every positive-weight newform
`f : Newform N k` (`hk : 0 < k`), `ModularForm.L hk f.conj.toCuspForm` equals the Schwarz
reflection of `ModularForm.L hk f.toCuspForm` on all of `ℂ`. -/
theorem L_conj_eq_schwarzReflect (f : Newform N k) (hk : 0 < k) :
    ModularForm.L hk f.conj.toCuspForm = schwarzReflect (ModularForm.L hk f.toCuspForm) := by
  symm
  have hdiff : Differentiable ℂ (schwarzReflect (ModularForm.L hk f.toCuspForm)) :=
    differentiable_schwarzReflect (CuspForm.differentiable_L hk f.toCuspForm)
  have hEq := CuspForm.eq_strictWidthInfty_cpow_mul_L f.conj.toCuspForm hk hdiff ?_
  · simpa [CongruenceSubgroup.strictWidthInfty_Gamma1] using hEq
  · intro z hz
    have hz_conj : (k : ℝ) / 2 + 1 < (starRingEnd ℂ z).re := by
      simpa using hz
    have hLz : ModularForm.L hk f.toCuspForm (starRingEnd ℂ z) =
        LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) (starRingEnd ℂ z) := by
      symm
      simpa [CongruenceSubgroup.strictWidthInfty_Gamma1] using
        CuspForm.LSeries_qExpansion_coeff_eq hk f.toCuspForm hz_conj
    have hstar_seq : (fun n : ℕ ↦ (qExpansion 1 f.conj.toCuspForm).coeff n) =
        star (fun n : ℕ ↦ (qExpansion 1 f.toCuspForm).coeff n) := by
      ext n
      rw [f.qExpansion_conj, PowerSeries.coeff_map, Pi.star_apply, Complex.star_def]
    rw [CongruenceSubgroup.strictWidthInfty_Gamma1, schwarzReflect_apply, hLz, hstar_seq]
    have hLstar := TauCeti.LSeries.LSeries_star
      (fun n : ℕ ↦ (qExpansion 1 f.toCuspForm).coeff n) (starRingEnd ℂ z)
    rw [Complex.conj_conj] at hLstar
    simpa only [Complex.star_def] using hLstar.symm

/-- **Global Schwarz-Reflection Conjugation Law**: for every newform `f : Newform N k`
(`hk : 0 < k`) and every `s : ℂ` unconditionally on all of `ℂ`,
`ModularForm.L hk f.conj.toCuspForm (starRingEnd ℂ s) =
starRingEnd ℂ (ModularForm.L hk f.toCuspForm s)`. -/
theorem L_conj_starRingEnd (f : Newform N k) (hk : 0 < k) (s : ℂ) :
    ModularForm.L hk f.conj.toCuspForm (starRingEnd ℂ s) =
      starRingEnd ℂ (ModularForm.L hk f.toCuspForm s) := by
  rw [L_conj_eq_schwarzReflect f hk, schwarzReflect_apply, Complex.conj_conj]

/-- Unreflected-argument form of the global conjugation law: for every `s : ℂ`,
`ModularForm.L hk f.conj.toCuspForm s =
starRingEnd ℂ (ModularForm.L hk f.toCuspForm (starRingEnd ℂ s))`. -/
theorem L_conj_apply (f : Newform N k) (hk : 0 < k) (s : ℂ) :
    ModularForm.L hk f.conj.toCuspForm s =
      starRingEnd ℂ (ModularForm.L hk f.toCuspForm (starRingEnd ℂ s)) := by
  rw [L_conj_eq_schwarzReflect f hk, schwarzReflect_apply]

/-- Unitary-shifted global conjugation law: for every `w : ℂ`,
`ModularForm.L hk f.conj.toCuspForm (starRingEnd ℂ w + (((k : ℝ) - 1) / 2 : ℂ)) =
starRingEnd ℂ (ModularForm.L hk f.toCuspForm (w + (((k : ℝ) - 1) / 2 : ℂ)))`. -/
theorem L_conj_shift_starRingEnd (f : Newform N k) (hk : 0 < k) (w : ℂ) :
    ModularForm.L hk f.conj.toCuspForm (starRingEnd ℂ w + (((k : ℝ) - 1) / 2 : ℂ)) =
      starRingEnd ℂ (ModularForm.L hk f.toCuspForm (w + (((k : ℝ) - 1) / 2 : ℂ))) := by
  have hshift : starRingEnd ℂ (w + (((k : ℝ) - 1) / 2 : ℂ)) =
      starRingEnd ℂ w + (((k : ℝ) - 1) / 2 : ℂ) := by
    have hc : (((k : ℝ) - 1) / 2 : ℂ) = cuspShift k := rfl
    rw [hc, map_add, conj_cuspShift]
  rw [← hshift, L_conj_starRingEnd]

/-- Derivative conjugation law for `ModularForm.L` on all of `ℂ`. -/
theorem deriv_L_conj_starRingEnd (f : Newform N k) (hk : 0 < k) (s : ℂ) :
    deriv (ModularForm.L hk f.conj.toCuspForm) (starRingEnd ℂ s) =
      starRingEnd ℂ (deriv (ModularForm.L hk f.toCuspForm) s) := by
  rw [L_conj_eq_schwarzReflect f hk, deriv_schwarzReflect, Complex.conj_conj]

/-- Logarithmic-derivative conjugation law for `ModularForm.L` on all of `ℂ`. -/
theorem logDeriv_L_conj_starRingEnd (f : Newform N k) (hk : 0 < k) (s : ℂ) :
    logDeriv (ModularForm.L hk f.conj.toCuspForm) (starRingEnd ℂ s) =
      starRingEnd ℂ (logDeriv (ModularForm.L hk f.toCuspForm) s) := by
  rw [L_conj_eq_schwarzReflect f hk, logDeriv_schwarzReflect, Complex.conj_conj]

/-- **Zero-Multiplicity Preservation under Conjugation**: at every `s : ℂ`, the analytic order
of vanishing of `ModularForm.L hk f.conj.toCuspForm` at `conj s` equals that of
`ModularForm.L hk f.toCuspForm` at `s`. -/
theorem analyticOrderAt_L_conj_starRingEnd (f : Newform N k) (hk : 0 < k) (s : ℂ) :
    analyticOrderAt (ModularForm.L hk f.conj.toCuspForm) (starRingEnd ℂ s) =
      analyticOrderAt (ModularForm.L hk f.toCuspForm) s := by
  have han₁ : AnalyticAt ℂ (ModularForm.L hk f.conj.toCuspForm) (starRingEnd ℂ s) :=
    (CuspForm.differentiable_L hk f.conj.toCuspForm).analyticAt _
  have han₂ : AnalyticAt ℂ (ModularForm.L hk f.toCuspForm) s :=
    (CuspForm.differentiable_L hk f.toCuspForm).analyticAt s
  have hm := TauCeti.meromorphicOrderAt_conj_conj (f := ModularForm.L hk f.toCuspForm)
    (x := starRingEnd ℂ s)
  rw [Complex.conj_conj] at hm
  have hcomp : (starRingEnd ℂ ∘ ModularForm.L hk f.toCuspForm ∘ starRingEnd ℂ) =
      ModularForm.L hk f.conj.toCuspForm := (L_conj_eq_schwarzReflect f hk).symm
  rw [hcomp, han₁.meromorphicOrderAt_eq, han₂.meromorphicOrderAt_eq] at hm
  cases h1 : analyticOrderAt (ModularForm.L hk f.conj.toCuspForm) (starRingEnd ℂ s) with
  | top =>
    cases h2 : analyticOrderAt (ModularForm.L hk f.toCuspForm) s with
    | top => rfl
    | coe n₂ =>
      rw [h1, h2] at hm
      simp at hm
  | coe n₁ =>
    cases h2 : analyticOrderAt (ModularForm.L hk f.toCuspForm) s with
    | top =>
      rw [h1, h2] at hm
      simp at hm
    | coe n₂ =>
      rw [h1, h2] at hm
      simp only [ENat.map_natCast, WithTop.coe_inj, Nat.cast_inj] at hm
      exact congrArg Nat.cast hm

/-- Natural-valued analytic vanishing order preservation under conjugation. -/
theorem analyticOrderNatAt_L_conj_starRingEnd (f : Newform N k) (hk : 0 < k) (s : ℂ) :
    analyticOrderNatAt (ModularForm.L hk f.conj.toCuspForm) (starRingEnd ℂ s) =
      analyticOrderNatAt (ModularForm.L hk f.toCuspForm) s := by
  simp only [analyticOrderNatAt, analyticOrderAt_L_conj_starRingEnd]

/-- A newform and its conjugate newform always have the same central analytic rank. -/
@[scoped simp]
theorem analyticRank_conj (f : Newform N k) (hk : 0 < k) :
    f.conj.analyticRank hk = f.analyticRank hk := by
  have hcenter : starRingEnd ℂ ((k : ℂ) / 2) = (k : ℂ) / 2 := by
    simp [map_ofNat]
  rw [Newform.analyticRank_def, Newform.analyticRank_def, ← hcenter,
    analyticOrderNatAt_L_conj_starRingEnd, hcenter]

/-! ### 5. Edge Conjugate-Zero Symmetry and Real-Axis Reality -/

/-- Vertical-line conjugation identity: for any real coordinates `σ, t : ℝ`,
`ModularForm.L hk f.conj.toCuspForm (σ - I * t) = conj (ModularForm.L hk f.toCuspForm (σ + I * t))`.
-/
theorem L_conj_sub_I_mul (f : Newform N k) (hk : 0 < k) (σ t : ℝ) :
    ModularForm.L hk f.conj.toCuspForm ((σ : ℂ) - Complex.I * (t : ℂ)) =
      starRingEnd ℂ (ModularForm.L hk f.toCuspForm ((σ : ℂ) + Complex.I * (t : ℂ))) := by
  have hconj : starRingEnd ℂ ((σ : ℂ) + Complex.I * (t : ℂ)) =
      (σ : ℂ) - Complex.I * (t : ℂ) := by
    simp [sub_eq_add_neg]
  rw [← hconj, L_conj_starRingEnd]

/-- Norm invariance along conjugate points on any vertical line `Re(s) = σ`. -/
theorem norm_L_conj_sub_I_mul (f : Newform N k) (hk : 0 < k) (σ t : ℝ) :
    ‖ModularForm.L hk f.conj.toCuspForm ((σ : ℂ) - Complex.I * (t : ℂ))‖ =
      ‖ModularForm.L hk f.toCuspForm ((σ : ℂ) + Complex.I * (t : ℂ))‖ := by
  rw [L_conj_sub_I_mul, RingHomIsometric.norm_map]

/-- **Edge Conjugate-Zero Symmetry**: for every newform `f : Newform N k` (`hk : 0 < k`) and all
`σ, t : ℝ`, `L(σ + i t, f) = 0` if and only if `L(σ - i t, f_ρ) = 0`. -/
theorem L_add_I_mul_eq_zero_iff_conj (f : Newform N k) (hk : 0 < k) (σ t : ℝ) :
    ModularForm.L hk f.toCuspForm ((σ : ℂ) + Complex.I * (t : ℂ)) = 0 ↔
      ModularForm.L hk f.conj.toCuspForm ((σ : ℂ) - Complex.I * (t : ℂ)) = 0 := by
  rw [L_conj_sub_I_mul, map_eq_zero]

/-- For a self-dual newform (`f.IsSelfDual`), `ModularForm.L hk f.toCuspForm` commutes with
complex conjugation on all of `ℂ`. -/
theorem L_starRingEnd_of_isSelfDual {f : Newform N k} (hf : f.IsSelfDual) (hk : 0 < k) (s : ℂ) :
    ModularForm.L hk f.toCuspForm (starRingEnd ℂ s) =
      starRingEnd ℂ (ModularForm.L hk f.toCuspForm s) := by
  conv_lhs => rw [← f.isSelfDual_iff_conj_eq.mp hf]
  exact L_conj_starRingEnd f hk s

/-- Vertical-line conjugate-zero symmetry for a self-dual newform (`f.IsSelfDual`). -/
theorem L_add_I_mul_eq_zero_iff_sub_of_isSelfDual {f : Newform N k} (hf : f.IsSelfDual)
    (hk : 0 < k) (σ t : ℝ) :
    ModularForm.L hk f.toCuspForm ((σ : ℂ) + Complex.I * (t : ℂ)) = 0 ↔
      ModularForm.L hk f.toCuspForm ((σ : ℂ) - Complex.I * (t : ℂ)) = 0 := by
  conv_rhs => rw [← f.isSelfDual_iff_conj_eq.mp hf]
  exact L_add_I_mul_eq_zero_iff_conj f hk σ t

/-- **Real-Axis Reality for Self-Dual Newforms**: if `f.IsSelfDual`, then
`ModularForm.L hk f.toCuspForm (σ : ℂ)` is real (`im = 0`) for every `σ : ℝ`. -/
theorem im_L_ofReal_eq_zero_of_isSelfDual {f : Newform N k} (hf : f.IsSelfDual)
    (hk : 0 < k) (σ : ℝ) :
    (ModularForm.L hk f.toCuspForm (σ : ℂ)).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  have h := (L_starRingEnd_of_isSelfDual hf hk (σ : ℂ)).symm
  rwa [Complex.conj_ofReal] at h

/-- **Real-Axis Reality for Trivial Nebentypus**: when `f.χ = 1`,
`(ModularForm.L hk f.toCuspForm (σ : ℂ)).im = 0` for all `σ : ℝ`. -/
theorem im_L_ofReal_eq_zero_of_χ_eq_one (f : Newform N k) (hk : 0 < k) (hχ : f.χ = 1) (σ : ℝ) :
    (ModularForm.L hk f.toCuspForm (σ : ℂ)).im = 0 :=
  im_L_ofReal_eq_zero_of_isSelfDual (f.isSelfDual_of_χ_eq_one hχ) hk σ

/-- Vertical-line conjugate-zero symmetry for a newform of trivial nebentypus (`f.χ = 1`). -/
theorem L_add_I_mul_eq_zero_iff_sub_of_χ_eq_one (f : Newform N k) (hk : 0 < k) (hχ : f.χ = 1)
    (σ t : ℝ) :
    ModularForm.L hk f.toCuspForm ((σ : ℂ) + Complex.I * (t : ℂ)) = 0 ↔
      ModularForm.L hk f.toCuspForm ((σ : ℂ) - Complex.I * (t : ℂ)) = 0 :=
  L_add_I_mul_eq_zero_iff_sub_of_isSelfDual (f.isSelfDual_of_χ_eq_one hχ) hk σ t

/-! ### 6. Trivial/Central Zero Witnesses and Ramanujan Discriminant Instantiation -/

/-- **Trivial Zero at `s = 0`**: for every positive-weight newform `f : Newform N k` (`hk : 0 < k`),
`ModularForm.L hk f.toCuspForm 0 = 0` because `f.toCuspForm` vanishes at the cusp `∞`. -/
theorem L_zero_eq_zero (f : Newform N k) (hk : 0 < k) :
    ModularForm.L hk f.toCuspForm 0 = 0 := by
  rw [ModularForm.L_apply_zero, (CuspFormClass.zero_at_infty f.toCuspForm).valueAtInfty_eq_zero,
    neg_zero]

/-- **Global Nonvanishing Sharpness Witness**: `ModularForm.L hk f.toCuspForm` is never zero-free
on all of `ℂ` (vanishing at `s = 0` to the left of `((k : ℝ) + 1) / 2`), showing that a lower
abscissa restriction such as `((k : ℝ) + 1) / 2 < s.re` is essential. -/
theorem not_forall_L_ne_zero (f : Newform N k) (hk : 0 < k) :
    ¬ ∀ s : ℂ, ModularForm.L hk f.toCuspForm s ≠ 0 := fun h ↦
  h 0 (L_zero_eq_zero f hk)

/-- **Central Strip Zero Witness**: for a self-dual newform of root number `-1`
(`Complex.I ^ k * f.frickePseudoEigenvalue ≠ 1`), the central point `s = (k : ℂ) / 2` lies strictly
to the left of the Rankin edge (`(k : ℝ) / 2 < ((k : ℝ) + 1) / 2`) and is a genuine nontrivial zero
`ModularForm.L hk f.toCuspForm ((k : ℂ) / 2) = 0` inside the critical strip `0 < Re(s) < (k+1)/2`.
-/
theorem L_central_eq_zero_of_sign_ne_one {f : Newform N k} (hf : f.IsSelfDual) (hk : 0 < k)
    (hsign : Complex.I ^ k * f.frickePseudoEigenvalue ≠ 1) :
    0 < ((k : ℂ) / 2).re ∧
      ((k : ℂ) / 2).re < ((k : ℝ) + 1) / 2 ∧
      ModularForm.L hk f.toCuspForm ((k : ℂ) / 2) = 0 := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hre : ((k : ℂ) / 2).re = (k : ℝ) / 2 := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hre]
    linarith
  · rw [hre]
    linarith
  · exact CuspForm.L_eq_zero_of_normalizedFrickeOperatorCusp_eq_smul f.toCuspForm hk
      hf.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul hsign

end ConjugationLaw

/-! ### 7. Classical Instantiation: Ramanujan's Weight-`12` Discriminant Newform `Δ` -/

/-- **Ramanujan's modular discriminant `Δ`** bundled as a normalized holomorphic newform of level
`N = 1`, weight `k = 12`, and trivial nebentypus `χ = 1`. -/
def discriminantNewform : Newform 1 12 where
  toCuspForm := TauCeti.discriminantEigenform.toCuspForm
  χ := TauCeti.discriminantEigenform.χ
  mem_charSpace := TauCeti.discriminantEigenform.mem_charSpace
  eigenvalue n _ := TauCeti.discriminantEigenform.eigenvalue n
  isEigen n _ := TauCeti.discriminantEigenform.isEigen n
  ne_zero := TauCeti.discriminantEigenform.ne_zero
  isNew := by
    rw [TauCeti.cuspFormsNew_one]
    trivial
  isNorm := by
    simpa [TauCeti.coe_discriminantEigenform] using ModularForm.discriminant_qExpansion_coeff_one

/-- Underlying holomorphic function of `discriminantNewform` on the upper half-plane. -/
@[simp]
theorem coe_discriminantNewform :
    (discriminantNewform.toCuspForm : ℍ → ℂ) = ModularForm.discriminant :=
  TauCeti.coe_discriminantEigenform

/-- Nebentypus of `discriminantNewform` is trivial. -/
@[simp]
theorem discriminantNewform_χ :
    discriminantNewform.χ = 1 :=
  TauCeti.discriminantEigenform_χ

/-- `discriminantNewform` is self-conjugate (`Δ_ρ = Δ`). -/
@[simp]
theorem discriminantNewform_conj :
    discriminantNewform.conj = discriminantNewform :=
  discriminantNewform.conj_eq_self_of_χ_eq_one discriminantNewform_χ

/-- The `n`-th `q`-expansion coefficient of `discriminantNewform` is Ramanujan's `τ(n)`. -/
theorem discriminantNewform_qExpansion_coeff (n : ℕ) :
    (qExpansion 1 discriminantNewform.toCuspForm).coeff n = (ModularForm.ramanujanTau n : ℂ) := by
  rw [coe_discriminantNewform, ← ModularForm.coe_ramanujanTau]

/-- Unitary `Sym¹` Dirichlet coefficient of `discriminantNewform`:
`λ_Δ(n) = τ(n) / n ^ (11 / 2)`. -/
theorem discriminantNewform_symmPowerCoeff_one (n : ℕ) :
    discriminantNewform.symmPowerCoeff 1 n =
      (ModularForm.ramanujanTau n : ℂ) / (((n : ℝ) ^ (11 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [discriminantNewform.symmPowerCoeff_one_eq_unitary n, discriminantNewform_qExpansion_coeff]
  norm_num

/-- Explicit evaluation at `n = 2`: `λ_Δ(2) = -24 / 2 ^ (11 / 2) ≠ 0`. -/
theorem discriminantNewform_symmPowerCoeff_one_two :
    discriminantNewform.symmPowerCoeff 1 2 =
      (-24 : ℂ) / (((2 : ℝ) ^ (11 / 2 : ℝ) : ℝ) : ℂ) ∧
    discriminantNewform.symmPowerCoeff 1 2 ≠ 0 := by
  have hval : discriminantNewform.symmPowerCoeff 1 2 =
      (-24 : ℂ) / (((2 : ℝ) ^ (11 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [discriminantNewform_symmPowerCoeff_one 2, ModularForm.ramanujanTau_two]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  refine div_ne_zero (by norm_num) ?_
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne'

/-- **Rankin's Initial Second-Moment Series for `τ(n)`**: by Hecke's cusp-decay bound, the
normalized Ramanujan square series `∑ τ(n)^2 n^{-11} n^{-s}` converges absolutely for all
`2 < s.re`. -/
theorem LSeriesSummable_ramanujanTau_sq_div_eleven_of_two_lt_re {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable
      (fun n : ℕ ↦ (((ModularForm.ramanujanTau n : ℝ) ^ 2 / (n : ℝ) ^ (11 : ℝ) : ℝ) : ℂ)) s := by
  refine (LSeriesSummable_norm_sq_symmPowerCoeff_one_of_two_lt_re discriminantNewform hs).congr
    fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
  congr 1
  congr 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hr_nonneg : 0 ≤ (n : ℝ) ^ (11 / 2 : ℝ) := Real.rpow_nonneg hn_pos.le _
  rw [discriminantNewform_symmPowerCoeff_one n, norm_div, Complex.norm_intCast,
    Complex.norm_real, Real.norm_of_nonneg hr_nonneg, div_pow, sq_abs,
    ← Real.rpow_natCast ((n : ℝ) ^ (11 / 2 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
  norm_num

/-- **Edge Half-Plane Nonvanishing for `L(s, Δ)`**: Ramanujan's discriminant `L`-function satisfies
`ModularForm.L (by decide : (0 : ℤ) < 12) discriminantNewform.toCuspForm s ≠ 0` for all
`13 / 2 < s.re`. -/
theorem discriminantNewform_L_ne_zero_of_thirteen_halves_lt_re {s : ℂ}
    (hs : (13 / 2 : ℝ) < s.re) :
    ModularForm.L (by decide : (0 : ℤ) < 12) discriminantNewform.toCuspForm s ≠ 0 := by
  refine L_ne_zero_of_half_add_lt_re discriminantNewform (by decide) ?_
  norm_num
  exact hs

/-- **Real-Axis Reality for `L(s, Δ)`**: `L(σ, Δ)` is real for every `σ : ℝ`. -/
theorem discriminantNewform_im_L_ofReal_eq_zero (σ : ℝ) :
    (ModularForm.L (by decide : (0 : ℤ) < 12) discriminantNewform.toCuspForm (σ : ℂ)).im = 0 :=
  im_L_ofReal_eq_zero_of_χ_eq_one discriminantNewform (by decide) discriminantNewform_χ σ

/-- **Trivial Zero of `L(s, Δ)` at `s = 0`**: `L(0, Δ) = 0`. -/
theorem discriminantNewform_L_zero_eq_zero :
    ModularForm.L (by decide : (0 : ℤ) < 12) discriminantNewform.toCuspForm 0 = 0 :=
  L_zero_eq_zero discriminantNewform (by decide)

end ModularSymbols.RankinEdge.CuspBridge

end
