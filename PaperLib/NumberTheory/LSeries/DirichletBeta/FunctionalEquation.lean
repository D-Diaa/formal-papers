module

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.LSeries.DirichletBeta.Basic
public import PaperLib.NumberTheory.LSeries.DirichletBeta.Values
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate

/-!
# The Dirichlet Beta Function: Functional Equation, Negative Values, and Derivatives

This module extends `PaperLib.NumberTheory.LSeries.DirichletBeta.Basic` and
`PaperLib.NumberTheory.LSeries.DirichletBeta.Values` with the Hurwitz zeta decomposition,
derivative reflection symmetry, locally uniform convergence of the differentiated paired series on
$\mathrm{Re}(s) > 0$, the functional equation, nonpositive even Euler-number values, and
nonpositive even complex derivatives of the Dirichlet beta function $\beta(s) = L(s, \chi_4)$:

* **Hurwitz zeta decomposition and derivative reflection** (`\label{prop:beta-fe-hurwitz}`):
  $\beta(s) = 4^{-s}(\zeta(s, 1/4) - \zeta(s, 3/4))$, Schwarz reflection
  $\beta'(\overline{s}) = \overline{\beta'(s)}$, and reality $\mathrm{Im}\,\beta'(\sigma) = 0$.
* **Differentiated paired and ordered series on $\mathrm{Re}(s) > 0$**
  (`\label{prop:beta-fe-deriv-series}`): derivative of `dirichletBetaPairTerm`, locally uniform
  convergence of the paired and differentiated paired sums on $\mathrm{Re}(s) > 0$, and ordered
  convergence $\sum_{n=0}^{N-1} -(-1)^n \log(2n + 1) / (2n + 1)^s \to \beta'(s)$.
* **Functional equation and nonpositive even values/derivatives**
  (`\label{thm:beta-fe-functional-eq}`, `\label{cor:beta-fe-neg-even}`): discrete Fourier
  transform $(\mathcal{F}\chi_4)(k) = -2i\,\chi_4(k)$, functional equation
  $\beta(1 - s) = (2 / \pi)^s \sin(\pi s / 2)\,\Gamma(s)\,\beta(s)$, special values
  $\beta(-2n) = E_{2n} / 2$ ($\beta(0) = 1 / 2$, $\beta(-2) = -1 / 2$, $\beta(-4) = 5 / 2$), and
  derivatives $\beta'(-2n)$ and $\beta'(0)$.

## Main declarations

- `PaperLib.DirichletBeta.dirichletBeta_eq_hurwitzZeta`: Hurwitz zeta decomposition of $\beta(s)$.
- `PaperLib.DirichletBeta.deriv_dirichletBeta_conj`,
  `PaperLib.DirichletBeta.deriv_dirichletBeta_ofReal_im`: Schwarz reflection and real-axis reality
  for $\beta'$.
- `PaperLib.DirichletBeta.hasDerivAt_dirichletBetaPairTerm`,
  `PaperLib.DirichletBeta.deriv_dirichletBetaPairTerm`,
  `PaperLib.DirichletBeta.tendstoLocallyUniformlyOn_dirichletBetaPairTerm`,
  `PaperLib.DirichletBeta.tendstoLocallyUniformlyOn_deriv_dirichletBetaPairTerm`,
  `PaperLib.DirichletBeta.tendsto_sum_neg_log_dirichletBeta`: termwise differentiation on
  $\mathrm{Re}(s) > 0$.
- `PaperLib.DirichletBeta.dft_dirichletBetaChar`, `PaperLib.DirichletBeta.dirichletBeta_one_sub`:
  discrete Fourier transform of $\chi_4$ and the functional equation for $\beta(1 - s)$.
- `PaperLib.DirichletBeta.dirichletBeta_zero`,
  `PaperLib.DirichletBeta.dirichletBeta_neg_two_mul_nat`,
  `PaperLib.DirichletBeta.dirichletBeta_neg_two`, `PaperLib.DirichletBeta.dirichletBeta_neg_four`:
  Euler-number evaluations at nonpositive even integers.
- `PaperLib.DirichletBeta.deriv_dirichletBeta_neg_two_mul_nat`,
  `PaperLib.DirichletBeta.deriv_dirichletBeta_zero`: complex derivative formulas at $-2n$ and $0$.
-/

public section

namespace PaperLib.DirichletBeta

open Complex DirichletCharacter Filter HurwitzZeta ZMod
open scoped Nat Real Topology ComplexConjugate

section HurwitzAndReflection

/-- Hurwitz zeta decomposition of the Dirichlet beta function: for every $s \in \mathbb{C}$,
$\beta(s) = 4^{-s}\bigl(\zeta(s, 1 / 4) - \zeta(s, 3 / 4)\bigr)$. -/
theorem dirichletBeta_eq_hurwitzZeta (s : ℂ) :
    dirichletBeta s =
      (4 : ℂ) ^ (-s) *
        (HurwitzZeta.hurwitzZeta (1 / 4 : ℝ) s - HurwitzZeta.hurwitzZeta (3 / 4 : ℝ) s) := by
  rw [dirichletBeta_def, DirichletCharacter.LFunction, ZMod.LFunction,
    show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton,
    show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 2 by decide,
    show (0 : ZMod 4) ≠ 3 by decide, show (1 : ZMod 4) ≠ 2 by decide,
    show (1 : ZMod 4) ≠ 3 by decide, show (2 : ZMod 4) ≠ 3 by decide,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
    dirichletBetaChar_zero, dirichletBetaChar_one, dirichletBetaChar_two, dirichletBetaChar_three,
    zero_mul, one_mul, neg_one_mul, zero_add]
  have h1 : ZMod.toAddCircle (1 : ZMod 4) = ((1 / 4 : ℝ) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_apply, show (1 : ZMod 4).val = 1 from rfl]; norm_num
  have h3 : ZMod.toAddCircle (3 : ZMod 4) = ((3 / 4 : ℝ) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_apply, show (3 : ZMod 4).val = 3 from rfl]; norm_num
  rw [h1, h3, Nat.cast_ofNat, sub_eq_add_neg]

/-- Schwarz reflection symmetry for the complex derivative of the Dirichlet beta function:
$\beta'(\overline{s}) = \overline{\beta'(s)}$ for every $s \in \mathbb{C}$. -/
@[simp] theorem deriv_dirichletBeta_conj (s : ℂ) :
    deriv dirichletBeta (starRingEnd ℂ s) = starRingEnd ℂ (deriv dirichletBeta s) := by
  have heq : dirichletBeta = DirichletCharacter.LFunction dirichletBetaChar :=
    funext dirichletBeta_def
  rw [heq]
  exact deriv_LFunction_conj_of_isQuadratic dirichletBetaChar_isQuadratic s

/-- For every real number $\sigma \in \mathbb{R}$, $\beta'(\sigma)$ has zero imaginary part. -/
@[simp, grind =] theorem deriv_dirichletBeta_ofReal_im (σ : ℝ) :
    (deriv dirichletBeta σ).im = 0 := by
  have heq : dirichletBeta = DirichletCharacter.LFunction dirichletBetaChar :=
    funext dirichletBeta_def
  rw [heq]
  exact deriv_LFunction_im_eq_zero_of_isQuadratic dirichletBetaChar_isQuadratic σ

end HurwitzAndReflection

section DerivativeSeries

private lemma hasDerivAt_one_div_pos_cpow {c : ℝ} (hc : 0 < c) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ 1 / (c : ℂ) ^ z) (-((Real.log c : ℂ) / (c : ℂ) ^ s)) s := by
  have hp := (hasDerivAt_neg' s).const_cpow (c := (c : ℂ)) (.inl (ofReal_ne_zero.mpr hc.ne'))
  rw [← ofReal_log hc.le] at hp
  refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
  · dsimp only; rw [cpow_neg, one_div]
  · rw [cpow_neg]; ring

/-- Each paired term $s \mapsto (4k + 1)^{-s} - (4k + 3)^{-s}$ is complex differentiable on all of
$\mathbb{C}$, with complex derivative
$-(\log(4k + 1))/(4k + 1)^s + (\log(4k + 3))/(4k + 3)^s$. -/
theorem hasDerivAt_dirichletBetaPairTerm (k : ℕ) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ dirichletBetaPairTerm z k)
      (-((Real.log (4 * (k : ℝ) + 1) : ℂ) / (4 * (k : ℂ) + 1) ^ s) +
        (Real.log (4 * (k : ℝ) + 3) : ℂ) / (4 * (k : ℂ) + 3) ^ s) s := by
  have hd1 := hasDerivAt_one_div_pos_cpow (by positivity : 0 < 4 * (k : ℝ) + 1) s
  have hd3 := hasDerivAt_one_div_pos_cpow (by positivity : 0 < 4 * (k : ℝ) + 3) s
  rw [show ((4 * (k : ℝ) + 1 : ℝ) : ℂ) = 4 * (k : ℂ) + 1 by push_cast; rfl] at hd1
  rw [show ((4 * (k : ℝ) + 3 : ℝ) : ℂ) = 4 * (k : ℂ) + 3 by push_cast; rfl] at hd3
  simpa only [dirichletBetaPairTerm_def, sub_neg_eq_add] using hd1.fun_sub hd3

/-- Explicit formula for the complex derivative of the $k$-th paired term. -/
theorem deriv_dirichletBetaPairTerm (k : ℕ) (s : ℂ) :
    deriv (fun z : ℂ ↦ dirichletBetaPairTerm z k) s =
      -((Real.log (4 * (k : ℝ) + 1) : ℂ) / (4 * (k : ℂ) + 1) ^ s) +
        (Real.log (4 * (k : ℝ) + 3) : ℂ) / (4 * (k : ℂ) + 3) ^ s :=
  (hasDerivAt_dirichletBetaPairTerm k s).deriv

private lemma summable_one_div_four_mul_add_one_rpow {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun k : ℕ ↦ 1 / (4 * (k : ℝ) + 1) ^ (σ + 1)) := by
  have h1 : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ (σ + 1)) := by
    have h := (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < σ + 1)).comp_injective
      Nat.succ_injective
    simpa [Function.comp_def, one_div, Nat.cast_succ] using h
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) h1
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- On the open right half-plane $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$, the paired partial
sums $\sum_{k=0}^{K-1} \bigl((4k + 1)^{-s} - (4k + 3)^{-s}\bigr)$ converge locally uniformly to
`dirichletBeta s`. -/
theorem tendstoLocallyUniformlyOn_dirichletBetaPairTerm :
    TendstoLocallyUniformlyOn
      (fun K s ↦ ∑ k ∈ Finset.range K, dirichletBetaPairTerm s k)
      dirichletBeta atTop {s : ℂ | 0 < s.re} := by
  have htsum : TendstoLocallyUniformlyOn
      (fun K s ↦ ∑ k ∈ Finset.range K, dirichletBetaPairTerm s k)
      (fun s ↦ ∑' k : ℕ, dirichletBetaPairTerm s k)
      atTop {s : ℂ | 0 < s.re} := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_lt continuous_const continuous_re)]
    intro M hM hM_compact
    rcases M.eq_empty_or_nonempty with rfl | hM_ne
    · exact tendstoUniformlyOn_empty
    obtain ⟨z₁, hz₁M, hz₁_min⟩ := hM_compact.exists_isMinOn hM_ne continuous_re.continuousOn
    obtain ⟨z₂, _, hz₂_max⟩ := hM_compact.exists_isMaxOn hM_ne continuous_norm.continuousOn
    have hz₁_pos : 0 < z₁.re := hM hz₁M
    have hdom : Summable (fun k : ℕ ↦
        (2 * (‖z₂‖ + 1)) * (1 / (4 * (k : ℝ) + 1) ^ (z₁.re / 2 + 1))) :=
      (summable_one_div_four_mul_add_one_rpow (half_pos hz₁_pos)).mul_left (2 * (‖z₂‖ + 1))
    refine tendstoUniformlyOn_tsum_nat hdom fun k w hw ↦
      (norm_dirichletBetaPairTerm_le (hM hw) k).trans ?_
    have hσ_le : z₁.re / 2 ≤ w.re := (half_lt_self hz₁_pos).le.trans (hz₁_min hw)
    have hnorm_le : ‖w‖ ≤ ‖z₂‖ + 1 := (hz₂_max hw).trans (lt_add_one ‖z₂‖).le
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact htsum.congr_right fun _ hs ↦ tsum_dirichletBetaPairTerm_eq_dirichletBeta hs

/-- On the open right half-plane $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$, the termwise
differentiated paired partial sums converge locally uniformly to `deriv dirichletBeta s`. -/
theorem tendstoLocallyUniformlyOn_deriv_dirichletBetaPairTerm :
    TendstoLocallyUniformlyOn
      (fun K s ↦ ∑ k ∈ Finset.range K,
        (-((Real.log (4 * (k : ℝ) + 1) : ℂ) / (4 * (k : ℂ) + 1) ^ s) +
          (Real.log (4 * (k : ℝ) + 3) : ℂ) / (4 * (k : ℂ) + 3) ^ s))
      (deriv dirichletBeta) atTop {s : ℂ | 0 < s.re} := by
  have hd := tendstoLocallyUniformlyOn_dirichletBetaPairTerm.deriv
    (Eventually.of_forall fun _ ↦ DifferentiableOn.fun_sum fun k _ ↦
      (differentiable_dirichletBetaPairTerm k).differentiableOn)
    (isOpen_lt continuous_const continuous_re)
  refine hd.congr fun K s _ ↦ ?_
  simp only [Function.comp_apply]
  rw [deriv_fun_sum fun k _ ↦ differentiable_dirichletBetaPairTerm k s]
  exact Finset.sum_congr rfl fun k _ ↦ deriv_dirichletBetaPairTerm k s

private lemma sum_range_two_mul_eq_pair_sum {α : Type*} [AddCommMonoid α] (f g : ℕ → α)
    (hfg : ∀ k, g k = f (2 * k) + f (2 * k + 1)) (K : ℕ) :
    (∑ n ∈ Finset.range (2 * K), f n) = ∑ k ∈ Finset.range K, g k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      hfg, add_assoc]

private lemma sum_range_eq_pair_sum_add_rem {α : Type*} [AddCommMonoid α] (f g : ℕ → α)
    (hfg : ∀ k, g k = f (2 * k) + f (2 * k + 1)) (N : ℕ) :
    (∑ n ∈ Finset.range N, f n) =
      (∑ k ∈ Finset.range (N / 2), g k) + if N % 2 = 0 then 0 else f (2 * (N / 2)) := by
  have hN : N = 2 * (N / 2) + N % 2 := (Nat.div_add_mod N 2).symm
  rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
  · conv_lhs => rw [hN, hmod, add_zero]
    simp [hmod, sum_range_two_mul_eq_pair_sum f g hfg]
  · conv_lhs => rw [hN, hmod]
    simp [hmod, Finset.sum_range_succ, sum_range_two_mul_eq_pair_sum f g hfg]

private lemma tendsto_sum_range_of_pair_tendsto {f g : ℕ → ℂ} {L : ℂ}
    (hfg : ∀ k, g k = f (2 * k) + f (2 * k + 1))
    (hpair : Tendsto (fun K ↦ ∑ k ∈ Finset.range K, g k) atTop (𝓝 L))
    (hrem0 : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, f n) atTop (𝓝 L) := by
  simp_rw [sum_range_eq_pair_sum_add_rem f g hfg]
  rw [← add_zero L]
  refine Tendsto.add (hpair.comp (Nat.tendsto_div_const_atTop two_ne_zero)) ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdiv : Tendsto (fun N : ℕ ↦ 2 * (N / 2)) atTop atTop :=
    (tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k two_pos) tendsto_id).comp
      (Nat.tendsto_div_const_atTop two_ne_zero)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ by split_ifs <;> simp)
    ((tendsto_zero_iff_norm_tendsto_zero.mp hrem0).comp hdiv)

private lemma tendsto_log_mul_dirichletBetaTerm_nhds_zero {s : ℂ} (hs : 0 < s.re) :
    Tendsto
      (fun n : ℕ ↦ -((-1 : ℂ) ^ n * (Real.log (2 * (n : ℝ) + 1) : ℂ) / (2 * (n : ℂ) + 1) ^ s))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  refine ((isLittleO_log_rpow_atTop hs).tendsto_div_nhds_zero.comp h1).congr'
    (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  have hn_pos : 0 < 2 * (n : ℝ) + 1 := by positivity
  rw [norm_neg, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
    show (2 * (n : ℂ) + 1) = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos hn_pos]

/-- **Ordered derivative partial-sum convergence on $\mathrm{Re}(s) > 0$**: for every
$s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0$, the termwise differentiated partial sums
$\sum_{n=0}^{N-1} -(-1)^n \log(2n + 1) / (2n + 1)^s$ converge as $N \to \infty$ to
`deriv dirichletBeta s`. -/
theorem tendsto_sum_neg_log_dirichletBeta {s : ℂ} (hs : 0 < s.re) :
    Tendsto
      (fun N : ℕ ↦
        ∑ n ∈ Finset.range N,
          -((-1 : ℂ) ^ n * (Real.log (2 * (n : ℝ) + 1) : ℂ) / (2 * (n : ℂ) + 1) ^ s))
      atTop (𝓝 (deriv dirichletBeta s)) := by
  refine tendsto_sum_range_of_pair_tendsto
    (g := fun k ↦ -((Real.log (4 * (k : ℝ) + 1) : ℂ) / (4 * (k : ℂ) + 1) ^ s) +
      (Real.log (4 * (k : ℝ) + 3) : ℂ) / (4 * (k : ℂ) + 3) ^ s)
    (fun k ↦ ?_) (tendstoLocallyUniformlyOn_deriv_dirichletBetaPairTerm.tendsto_at hs)
    (tendsto_log_mul_dirichletBetaTerm_nhds_zero hs)
  rw [pow_mul, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, one_mul, neg_one_mul,
    neg_div, neg_neg]
  push_cast; ring_nf

end DerivativeSeries

section FunctionalEquationAndNegativeValues

/-- Explicit evaluation of the $4$-point discrete Fourier transform of `dirichletBetaChar` on
$\mathbb{Z}/4\mathbb{Z}$: $(\mathcal{F}\chi_4)(k) = -2i\,\chi_4(k)$ for every
$k \in \mathbb{Z}/4\mathbb{Z}$. -/
theorem dft_dirichletBetaChar (k : ZMod 4) :
    𝓕 (dirichletBetaChar ·) k = -2 * Complex.I * dirichletBetaChar k := by
  have hexp1 : ZMod.stdAddChar (-1 : ZMod 4) = -Complex.I := by
    rw [show (-1 : ZMod 4) = ((-1 : ℤ) : ZMod 4) by simp, ZMod.stdAddChar_coe (-1 : ℤ),
      Nat.cast_ofNat,
      show 2 * (π : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) / 4 = -((π / 2 : ℝ) * Complex.I) by
        push_cast; ring,
      Complex.exp_neg, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp [inv_I]
  have hexp3 : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
    rw [show (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) by simp, ZMod.stdAddChar_coe (1 : ℤ),
      Nat.cast_ofNat,
      show 2 * (π : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / 4 = (π / 2 : ℝ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [ZMod.dft_apply, show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton,
    show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 2 by decide,
    show (0 : ZMod 4) ≠ 3 by decide, show (1 : ZMod 4) ≠ 2 by decide,
    show (1 : ZMod 4) ≠ 3 by decide, show (2 : ZMod 4) ≠ 3 by decide,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
    smul_eq_mul, dirichletBetaChar_zero, dirichletBetaChar_one, dirichletBetaChar_two,
    dirichletBetaChar_three, mul_zero, mul_one, mul_neg, zero_add]
  fin_cases k
  · change ZMod.stdAddChar (-(1 * 0 : ZMod 4)) - ZMod.stdAddChar (-(3 * 0 : ZMod 4)) =
      -2 * Complex.I * dirichletBetaChar 0; simp
  · change ZMod.stdAddChar (-(1 * 1 : ZMod 4)) - ZMod.stdAddChar (-(3 * 1 : ZMod 4)) =
      -2 * Complex.I * dirichletBetaChar 1
    rw [mul_one, show -(3 * 1 : ZMod 4) = 1 by decide, hexp1, hexp3, dirichletBetaChar_one]; ring
  · change ZMod.stdAddChar (-(1 * 2 : ZMod 4)) - ZMod.stdAddChar (-(3 * 2 : ZMod 4)) =
      -2 * Complex.I * dirichletBetaChar 2
    rw [show -(1 * 2 : ZMod 4) = -(3 * 2 : ZMod 4) by decide, sub_self, dirichletBetaChar_two,
      mul_zero]
  · change ZMod.stdAddChar (-(1 * 3 : ZMod 4)) - ZMod.stdAddChar (-(3 * 3 : ZMod 4)) =
      -2 * Complex.I * dirichletBetaChar 3
    rw [show -(1 * 3 : ZMod 4) = 1 by decide, show -(3 * 3 : ZMod 4) = -1 by decide,
      hexp1, hexp3, dirichletBetaChar_three]; ring

/-- **Functional equation for the Dirichlet beta function**: for every complex number
$s \in \mathbb{C}$ away from the nonpositive integer poles of $\Gamma(s)$
($\forall n \in \mathbb{N},\; s \neq -n$),
$\beta(1 - s) = (2 / \pi)^s \sin(\pi s / 2)\,\Gamma(s)\,\beta(s)$. -/
theorem dirichletBeta_one_sub {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    dirichletBeta (1 - s) =
      (2 / (Real.pi : ℂ)) ^ s * Complex.sin (Real.pi * s / 2) *
        Complex.Gamma s * dirichletBeta s := by
  have hfe := ZMod.LFunction_one_sub (dirichletBetaChar ·) hs (.inl dirichletBetaChar_zero)
  have hdft1 : 𝓕 (dirichletBetaChar ·) = fun k ↦ (-2 * Complex.I) * dirichletBetaChar k :=
    funext dft_dirichletBetaChar
  have hdft2 : 𝓕 (fun x : ZMod 4 ↦ dirichletBetaChar (-x)) =
      fun k ↦ (2 * Complex.I) * dirichletBetaChar k := by
    ext k; rw [ZMod.dft_comp_neg]; dsimp only
    rw [dft_dirichletBetaChar (-k), dirichletBetaChar_odd.eval_neg]; ring
  have hL_mul (c : ℂ) :
      ZMod.LFunction (fun k : ZMod 4 ↦ c * dirichletBetaChar k) s = c * dirichletBeta s := by
    simp only [dirichletBeta_def, DirichletCharacter.LFunction, ZMod.LFunction, Nat.cast_ofNat]
    have hsum :
        (∑ j : ZMod 4, c * dirichletBetaChar j * hurwitzZeta (toAddCircle j) s) =
          c * ∑ j : ZMod 4, dirichletBetaChar j * hurwitzZeta (toAddCircle j) s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring
  rw [dirichletBeta_def, DirichletCharacter.LFunction, hfe, hdft1, hdft2,
    hL_mul (-2 * Complex.I), hL_mul (2 * Complex.I), Nat.cast_ofNat]
  have htrig :
      cexp (π * Complex.I * s / 2) * (-2 * Complex.I * dirichletBeta s) +
          cexp (-π * Complex.I * s / 2) * (2 * Complex.I * dirichletBeta s) =
        4 * Complex.sin (π * s / 2) * dirichletBeta s := by
    rw [Complex.sin, show -(π * s / 2) * Complex.I = -π * Complex.I * s / 2 by ring,
      show π * s / 2 * Complex.I = π * Complex.I * s / 2 by ring]; ring
  rw [htrig]
  have h4pow : (4 : ℂ) ^ (s - 1) * 4 = (4 : ℂ) ^ s := by
    calc
      (4 : ℂ) ^ (s - 1) * 4 = (4 : ℂ) ^ (s - 1) * (4 : ℂ) ^ (1 : ℂ) := by rw [cpow_one]
      _ = (4 : ℂ) ^ (s - 1 + 1) := (cpow_add _ _ (by norm_num : (4 : ℂ) ≠ 0)).symm
      _ = (4 : ℂ) ^ s := by ring_nf
  have hbase : (4 : ℂ) ^ s * (2 * (π : ℂ)) ^ (-s) = (2 / (π : ℂ)) ^ s := by
    rw [cpow_neg, ← div_eq_mul_inv, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
      ← div_cpow_ofReal_nonneg (by norm_num) (by positivity) s]
    congr 1; push_cast; field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]; ring
  calc
    (4 : ℂ) ^ (s - 1) * (2 * (π : ℂ)) ^ (-s) * Complex.Gamma s *
        (4 * Complex.sin (π * s / 2) * dirichletBeta s) =
        ((4 : ℂ) ^ (s - 1) * 4) * (2 * (π : ℂ)) ^ (-s) *
          Complex.sin (π * s / 2) * Complex.Gamma s * dirichletBeta s := by ring
    _ = ((4 : ℂ) ^ s * (2 * (π : ℂ)) ^ (-s)) *
          Complex.sin (π * s / 2) * Complex.Gamma s * dirichletBeta s := by rw [h4pow]
    _ = (2 / (π : ℂ)) ^ s * Complex.sin (π * s / 2) * Complex.Gamma s * dirichletBeta s := by
      rw [hbase]

/-- At $s = 0$, the Dirichlet beta function takes the value $\beta(0) = 1 / 2$. -/
@[simp, grind =] theorem dirichletBeta_zero : dirichletBeta 0 = 1 / 2 := by
  have hfe := dirichletBeta_one_sub (s := 1) fun n h ↦ by
    have hre := congrArg Complex.re h; simp only [one_re, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsin : Complex.sin ((π : ℂ) * 1 / 2) = 1 := by
    rw [mul_one, show ((π : ℂ) / 2) = ((π / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, Real.sin_pi_div_two, ofReal_one]
  rw [sub_self, cpow_one, hsin, mul_one, Complex.Gamma_one, mul_one, dirichletBeta_one] at hfe
  rw [hfe]; field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]; ring

/-- **Special values at nonpositive even integers**: for every natural number $n \in \mathbb{N}$,
$\beta(-2n) = E_{2n} / 2$, where $E_{2n} \in \mathbb{Q}$ is the $2n$-th classical Euler number. -/
theorem dirichletBeta_neg_two_mul_nat (n : ℕ) :
    dirichletBeta (-(2 * (n : ℂ))) = (eulerNumber (2 * n) : ℂ) / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [dirichletBeta_zero, eulerNumber_zero]
  · have h2n_ne : 2 * n ≠ 0 := by omega
    rw [dirichletBeta_eq_hurwitzZeta, neg_neg,
      show 2 * (n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; rfl, cpow_natCast,
      HurwitzZeta.hurwitzZeta_neg_nat h2n_ne (by constructor <;> norm_num),
      HurwitzZeta.hurwitzZeta_neg_nat h2n_ne (by constructor <;> norm_num)]
    have heval (x : ℝ) :
        ((Polynomial.bernoulli (2 * n + 1)).map (algebraMap ℚ ℂ)).eval (x : ℂ) =
          (bernoulliFun (2 * n + 1) x : ℂ) := by
      rw [Polynomial.eval_map_algebraMap, ← ofReal_bernoulliFun_eq_aeval]
    rw [heval (1 / 4), heval (3 / 4)]
    have hrefl : bernoulliFun (2 * n + 1) (3 / 4) = -bernoulliFun (2 * n + 1) (1 / 4) := by
      have h := bernoulliFun_eval_one_sub (k := 2 * n + 1) (x := 1 / 4)
      rwa [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, Odd.neg_one_pow ⟨n, rfl⟩, neg_one_mul] at h
    have hb_half : bernoulliFun (2 * n + 1) (1 / 2) = 0 := by
      have hdup := bernoulliFun_duplication (2 * n + 1) (1 / 2)
      rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num,
        show ((1 / 2 : ℝ) + 1) / 2 = 3 / 4 by norm_num, hrefl, add_neg_cancel, mul_zero] at hdup
      linarith
    have heuler : (eulerNumber (2 * n) : ℝ) / 2 =
        (4 : ℝ) ^ (2 * n) *
          (-1 / ((2 * n : ℝ) + 1) * bernoulliFun (2 * n + 1) (1 / 4) -
            -1 / ((2 * n : ℝ) + 1) * bernoulliFun (2 * n + 1) (3 / 4)) := by
      rw [eulerNumber_cast_real (2 * n), eulerFun_eq_bernoulliFun (2 * n) (1 / 2),
        show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, hb_half, hrefl,
        show (4 : ℝ) ^ (2 * n) = 2 ^ (2 * n) * 2 ^ (2 * n) by rw [← mul_pow]; norm_num,
        pow_succ' (2 : ℝ) (2 * n), Nat.cast_mul, Nat.cast_ofNat]
      field_simp [(by positivity : (2 * (n : ℝ) + 1) ≠ 0)]; ring
    rw [show ((eulerNumber (2 * n) : ℂ) / 2) = (((eulerNumber (2 * n) : ℝ) / 2 : ℝ) : ℂ) by
      push_cast; rfl, heuler]
    push_cast; ring

/-- At $s = -2$, the Dirichlet beta function takes the value $\beta(-2) = -1 / 2$. -/
@[simp, grind =] theorem dirichletBeta_neg_two : dirichletBeta (-2) = -1 / 2 := by
  have h := dirichletBeta_neg_two_mul_nat 1
  rw [Nat.cast_one, mul_one, eulerNumber_two] at h; rw [h]; norm_num

/-- At $s = -4$, the Dirichlet beta function takes the value $\beta(-4) = 5 / 2$. -/
@[simp, grind =] theorem dirichletBeta_neg_four : dirichletBeta (-4) = 5 / 2 := by
  have h := dirichletBeta_neg_two_mul_nat 2
  rw [show (-(2 * (2 : ℕ) : ℂ)) = -4 by norm_num, show 2 * 2 = 4 from rfl, eulerNumber_four] at h
  rw [h]; norm_num

private lemma sin_pi_mul_two_mul_add_one_div_two (n : ℕ) :
    Complex.sin ((π : ℂ) * (2 * (n : ℂ) + 1) / 2) = (-1 : ℂ) ^ n := by
  rw [show (π : ℂ) * (2 * (n : ℂ) + 1) / 2 = (((n : ℝ) * π + π / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sin, Real.sin_add_pi_div_two,
    show (n : ℝ) * π = (n : ℝ) * π - 0 by ring, Real.cos_nat_mul_pi_sub, Real.cos_zero, mul_one,
    ofReal_pow, ofReal_neg, ofReal_one]

/-- **Complex derivative of the Dirichlet beta function at nonpositive even integers**: for every
natural number $n \in \mathbb{N}$, differentiating the functional equation at $z = 2n + 1$ yields
$\beta'(-2n) = -\frac{E_{2n}}{2}\bigl(\log(2 / \pi) - \gamma + H_{2n}\bigr) -
(-1)^n \left(\frac{2}{\pi}\right)^{2n + 1} (2n)!\,\beta'(2n + 1)$,
where $\gamma$ is the Euler–Mascheroni constant and $H_{2n} = \sum_{k=1}^{2n} 1 / k$ is the
$2n$-th harmonic number. -/
theorem deriv_dirichletBeta_neg_two_mul_nat (n : ℕ) :
    deriv dirichletBeta (-(2 * (n : ℂ))) =
      -((eulerNumber (2 * n) : ℂ) / 2) *
          ((Real.log (2 / Real.pi) : ℂ) - (Real.eulerMascheroniConstant : ℂ) +
            (harmonic (2 * n) : ℂ)) -
        (-1 : ℂ) ^ n * (2 / (Real.pi : ℂ)) ^ (2 * n + 1) * ((2 * n)! : ℂ) *
          deriv dirichletBeta (2 * (n : ℂ) + 1) := by
  set z₀ : ℂ := 2 * (n : ℂ) + 1
  have hz₀_nat : z₀ = ((2 * n : ℕ) : ℂ) + 1 := by simp [z₀]
  have hz₀_re : 0 < z₀.re := by
    rw [show z₀ = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) by simp only [z₀]; push_cast; rfl, ofReal_re]
    positivity
  have hbase_pos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  have hbase_ne : (2 / (π : ℂ)) ≠ 0 := by
    rw [← ofReal_ofNat, ← ofReal_div]; exact ofReal_ne_zero.mpr hbase_pos.ne'
  have hval_pow : (2 / (π : ℂ)) ^ z₀ = (2 / (π : ℂ)) ^ (2 * n + 1) := by
    rw [show z₀ = ((2 * n + 1 : ℕ) : ℂ) by simp only [z₀]; push_cast; rfl, cpow_natCast]
  have hd_pow : HasDerivAt (fun z : ℂ ↦ (2 / (π : ℂ)) ^ z)
      ((2 / (π : ℂ)) ^ (2 * n + 1) * (Real.log (2 / Real.pi) : ℂ)) z₀ := by
    have hp := (hasDerivAt_id z₀).const_cpow (c := 2 / (π : ℂ)) (.inl hbase_ne)
    dsimp only [id] at hp
    rwa [show Complex.log (2 / (π : ℂ)) = (Real.log (2 / Real.pi) : ℂ) by
      rw [← ofReal_ofNat, ← ofReal_div, ofReal_log hbase_pos.le], hval_pow, mul_one] at hp
  have hd_sin : HasDerivAt (fun z : ℂ ↦ Complex.sin ((π : ℂ) * z / 2)) 0 z₀ := by
    have hlin : HasDerivAt (fun z : ℂ ↦ (π : ℂ) * z / 2) ((π : ℂ) / 2) z₀ := by
      simpa only [id, mul_one] using ((hasDerivAt_id z₀).const_mul (π : ℂ)).div_const 2
    have hcos0 : Complex.cos ((π : ℂ) * z₀ / 2) = 0 := by
      have harg : (π : ℂ) * z₀ / 2 = (((n : ℝ) * π + π / 2 : ℝ) : ℂ) := by
        simp only [z₀]; push_cast; ring
      rw [harg, ← Complex.ofReal_cos, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero,
        ofReal_zero]
    have hs := (Complex.hasDerivAt_sin ((π : ℂ) * z₀ / 2)).comp z₀ hlin
    rwa [hcos0, zero_mul] at hs
  have hd_Gamma : HasDerivAt Complex.Gamma
      (((2 * n)! : ℂ) * (-(Real.eulerMascheroniConstant : ℂ) + (harmonic (2 * n) : ℂ))) z₀ :=
    hz₀_nat ▸ Complex.hasDerivAt_Gamma_nat (2 * n)
  have hd_rhs := ((hd_pow.fun_mul hd_sin).fun_mul hd_Gamma).fun_mul
    (differentiable_dirichletBeta z₀).hasDerivAt
  rw [hval_pow, sin_pi_mul_two_mul_add_one_div_two n, hz₀_nat,
    Complex.Gamma_nat_eq_factorial, ← hz₀_nat] at hd_rhs
  have hd_lhs : HasDerivAt (fun z : ℂ ↦ dirichletBeta (1 - z))
      (-deriv dirichletBeta (-(2 * (n : ℂ)))) z₀ := by
    have hc : HasDerivAt (dirichletBeta ∘ fun z : ℂ ↦ 1 - z)
        (deriv dirichletBeta (1 - z₀) * -1) z₀ :=
      (differentiable_dirichletBeta (1 - z₀)).hasDerivAt.comp z₀ ((hasDerivAt_id z₀).const_sub 1)
    rw [show (1 : ℂ) - z₀ = -(2 * (n : ℂ)) by simp only [z₀]; ring] at hc
    exact hc.congr_deriv (by ring)
  have hev : (fun z : ℂ ↦ dirichletBeta (1 - z)) =ᶠ[𝓝 z₀]
      fun z : ℂ ↦ (2 / (π : ℂ)) ^ z * Complex.sin ((π : ℂ) * z / 2) *
        Complex.Gamma z * dirichletBeta z := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz₀_re] with z hz
    refine dirichletBeta_one_sub fun m hm ↦ ?_
    have hre := congrArg Complex.re hm
    simp only [neg_re, natCast_re] at hre
    linarith [(show 0 < z.re from hz), Nat.cast_nonneg (α := ℝ) m]
  have heq := (hd_rhs.congr_of_eventuallyEq hev).unique hd_lhs
  have hprod_beta :
      (-1 : ℂ) ^ n * (2 / (π : ℂ)) ^ (2 * n + 1) * ((2 * n)! : ℂ) * dirichletBeta z₀ =
        (eulerNumber (2 * n) : ℂ) / 2 := by
    have hpow22 : (2 : ℂ) ^ (2 * n + 2) = 2 * (2 : ℂ) ^ (2 * n + 1) := by
      rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_succ']
    rw [show dirichletBeta z₀ = _ from dirichletBeta_two_mul_add_one n, div_pow, hpow22]
    have hpi_ne : (π : ℂ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero)
    have h2_ne : (2 : ℂ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hfac_ne : ((2 * n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsign2 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow]
    field_simp [hpi_ne, h2_ne, hfac_ne]
    rw [hsign2, one_mul]
  have hlin :
      deriv dirichletBeta (-(2 * (n : ℂ))) =
        -((-1 : ℂ) ^ n * (2 / (π : ℂ)) ^ (2 * n + 1) * ((2 * n)! : ℂ) * dirichletBeta z₀) *
            ((Real.log (2 / Real.pi) : ℂ) - (Real.eulerMascheroniConstant : ℂ) +
              (harmonic (2 * n) : ℂ)) -
          (-1 : ℂ) ^ n * (2 / (π : ℂ)) ^ (2 * n + 1) * ((2 * n)! : ℂ) *
            deriv dirichletBeta z₀ := by linear_combination heq
  rwa [hprod_beta] at hlin

/-- Complex derivative at $s = 0$:
$\beta'(0) = -\frac{1}{2}\bigl(\log(2 / \pi) - \gamma\bigr) - \frac{2}{\pi}\beta'(1)$. -/
theorem deriv_dirichletBeta_zero :
    deriv dirichletBeta 0 =
      -(1 / 2 : ℂ) * ((Real.log (2 / Real.pi) : ℂ) - (Real.eulerMascheroniConstant : ℂ)) -
        (2 / (Real.pi : ℂ)) * deriv dirichletBeta 1 := by
  simpa only [Nat.cast_zero, mul_zero, neg_zero, eulerNumber_zero, Rat.cast_one, harmonic_zero,
    Rat.cast_zero, add_zero, pow_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one,
    one_mul, mul_one] using deriv_dirichletBeta_neg_two_mul_nat 0

end FunctionalEquationAndNegativeValues

end PaperLib.DirichletBeta
