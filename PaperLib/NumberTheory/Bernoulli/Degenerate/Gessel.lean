module

public import PaperLib.NumberTheory.Bernoulli.Degenerate.Defs

import PaperLib.Combinatorics.Enumerative.StirlingGenerating

/-!
# Classical Limit, Universal Polynomiality, and Gessel's Formula for Degenerate Bernoulli Numbers

This module establishes the classical $\lambda = 0$ limit, universal polynomiality in $\lambda$,
and Gessel's explicit closed-form formula for scaled degenerate Bernoulli numbers under standard
Lean axioms:

1. **Classical specialization, universal polynomiality, and real limit**: identification of
   `PaperLib.PowerSeries.degBernoulliSeries 0` with `bernoulliPowerSeries`, specialization
   `PaperLib.Ring.degBernoulli_zero_param` ($\beta_k(0) = B_k$), the canonical parameter polynomial
   `PaperLib.Polynomial.degBernoulliParamPoly` in $\mathbb{Q}[X]$ evaluating universally via
   `aeval` to `PaperLib.Ring.degBernoulli lam k` over every commutative $\mathbb{Q}$-algebra $R$,
   and continuous real convergence $\lim_{\lambda \to 0} \beta_k(\lambda) = B_k$ along both
   `nhds 0` and `nhdsWithin 0 {0}ᶜ`.
2. **Formal logarithmic Stirling expansion**: unsigned Stirling-first coefficient identity
   `PaperLib.PowerSeries.coeff_log_pow_eq_stirlingFirst` and its explicit alternating-series form
   `PaperLib.PowerSeries.coeff_mk_log_pow_eq_stirlingFirst` in $\mathbb{Q}\llbracket X \rrbracket$.
3. **Gessel's explicit formula, interpolating polynomial, reflection, and benchmarks**: Gessel's
   closed-form formula `PaperLib.Ring.scaledDegBernoulli_eq_gessel` expressing
   $\widetilde{\beta}_k(m)$ for $m \ne 0$ and $k \ge 2$ in terms of $B_j$,
   `Nat.stirlingFirst (k - 1) (j - 1)`, and $m^j - 1$, the interpolating polynomial
   `PaperLib.Polynomial.scaledDegBernoulliPoly`, negative-parameter reflection
   `PaperLib.Ring.scaledDegBernoulli_neg`, and explicit benchmark evaluations including
   $\widetilde{\beta}_5(3) = 0$.

## Main definitions

- `PaperLib.Polynomial.degBernoulliParamPoly`: universal parameter polynomial
  $P_k(T) = \beta_k(T) \in \mathbb{Q}[T]$ satisfying $P_k(\lambda) = \beta_k(\lambda)$ over every
  commutative $\mathbb{Q}$-algebra $R$.
- `PaperLib.Polynomial.scaledDegBernoulliPoly`: rational interpolating polynomial
  $\widetilde{P}_k(X) \in \mathbb{Q}[X]$ satisfying $\widetilde{P}_k(m) = \widetilde{\beta}_k(m)$
  for every nonzero integer $m \in \mathbb{Z}$.

## Main results

- `PaperLib.PowerSeries.degBernoulliSeries_zero`, `PaperLib.Ring.degBernoulli_zero_left`,
  `PaperLib.Ring.degBernoulli_zero_param`, `PaperLib.Polynomial.aeval_degBernoulliParamPoly`,
  `PaperLib.Polynomial.eval_degBernoulliParamPoly`,
  `PaperLib.Polynomial.eval_zero_degBernoulliParamPoly`, `PaperLib.Ring.exists_poly_degBernoulli`,
  `PaperLib.Real.tendsto_degBernoulli_zero`, `PaperLib.Real.tendsto_degBernoulli_nhdsWithin_zero`:
  classical $\lambda = 0$ specialization, universal polynomiality in $\lambda$, and real limits as
  $\lambda \to 0$.
- `PaperLib.PowerSeries.log_rat_eq_mk`, `PaperLib.PowerSeries.derivative_mk_log_mul_one_add_X`,
  `PaperLib.PowerSeries.coeff_log_pow_eq_stirlingFirst`,
  `PaperLib.PowerSeries.coeff_mk_log_pow_eq_stirlingFirst`: formal logarithmic derivative and
  unsigned Stirling-first power expansion in $\mathbb{Q}\llbracket X \rrbracket$.
- `PaperLib.Ring.pow_mul_degBernoulli_inv_eq_gessel`,
  `PaperLib.Ring.scaledDegBernoulli_eq_gessel`,
  `PaperLib.Polynomial.scaledDegBernoulliPoly_one`,
  `PaperLib.Polynomial.scaledDegBernoulliPoly_eq_gessel`,
  `PaperLib.Polynomial.eval_scaledDegBernoulliPoly`,
  `PaperLib.Polynomial.eval_one_scaledDegBernoulliPoly`,
  `PaperLib.Polynomial.coeff_scaledDegBernoulliPoly_self`: Gessel's explicit formula and
  interpolating polynomial.
- `PaperLib.Ring.scaledDegBernoulli_neg`, `PaperLib.Ring.scaledDegBernoulli_neg_one`,
  `PaperLib.Ring.scaledDegBernoulli_neg_of_ne_one`, `PaperLib.Ring.scaledDegBernoulli_two_one`,
  `PaperLib.Ring.scaledDegBernoulli_two_two`, `PaperLib.Ring.scaledDegBernoulli_three_two`,
  `PaperLib.Ring.scaledDegBernoulli_three_five`: negative-parameter reflection and explicit
  benchmark evaluations.

## References

- L. Carlitz, *A degenerate Staudt-Clausen theorem*, Archiv der Mathematik 7 (1956), 28–33.
- L. Comtet, *Advanced Combinatorics*, Springer, 1974, `doi:10.1007/978-94-010-2196-8`.
- I. M. Gessel (1997), explicit formula for degenerate Bernoulli numbers (see also F. T. Howard,
  1996, and P. T. Young, 2007).
- F. T. Howard, *Explicit formulas for degenerate Bernoulli numbers*, Discrete Mathematics 162
  (1996), 175–185, `doi:10.1016/0012-365x(95)00284-4`.
- R. P. Stanley, *Enumerative Combinatorics*, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
- P. T. Young, *Degenerate Bernoulli polynomials, generalized factorial sums, and their
  applications*, Journal of Number Theory (2007), `doi:10.1016/j.jnt.2007.02.007`.
-/

public section

open Finset _root_.Polynomial
open scoped Topology _root_.PowerSeries

/-! ### Classical specialization at $\lambda = 0$, universal polynomiality, and real limit -/

namespace PaperLib.PowerSeries

/-- At $\lambda = 0$, `PaperLib.PowerSeries.degBernoulliSeries` coincides with the classical
`bernoulliPowerSeries` over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degBernoulliSeries_zero (R : Type*) [CommRing R] [Algebra ℚ R] :
    degBernoulliSeries (0 : R) = bernoulliPowerSeries R := by
  have hmul :
      _root_.PowerSeries.X * (degBernoulliDenom (0 : R) * bernoulliPowerSeries R) =
        _root_.PowerSeries.X := by
    rw [← mul_assoc, X_mul_degBernoulliDenom, _root_.PowerSeries.degExp_zero_left,
      _root_.PowerSeries.rescale_one, RingHom.id_apply, mul_comm,
      bernoulliPowerSeries_mul_exp_sub_one]
  have h1 : degBernoulliDenom (0 : R) * bernoulliPowerSeries R = 1 := by
    ext k
    have hc := congr_arg (_root_.PowerSeries.coeff (k + 1)) hmul
    rw [_root_.PowerSeries.coeff_succ_X_mul] at hc
    cases k <;> simpa [_root_.PowerSeries.coeff_X, _root_.PowerSeries.coeff_one] using hc
  calc
    degBernoulliSeries (0 : R)
        = degBernoulliSeries (0 : R) * (degBernoulliDenom (0 : R) * bernoulliPowerSeries R) := by
          rw [h1, mul_one]
    _ = bernoulliPowerSeries R := by
          rw [← mul_assoc, degBernoulliSeries_mul_degBernoulliDenom, one_mul]

end PaperLib.PowerSeries

namespace PaperLib.Ring

@[simp, grind =]
theorem degBernoulli_zero_left {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    degBernoulli (0 : R) k = algebraMap ℚ R (bernoulli k) := by
  rw [degBernoulli_def, PaperLib.PowerSeries.degBernoulliSeries_zero, bernoulliPowerSeries,
    _root_.PowerSeries.coeff_mk, ← map_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- Classical $\lambda = 0$ specialization $\beta_k(0) = B_k$ in $\mathbb{Q}$. -/
@[grind =]
theorem degBernoulli_zero_param (k : ℕ) :
    degBernoulli (0 : ℚ) k = bernoulli k := by
  simp

end PaperLib.Ring

namespace PaperLib.Polynomial

/-- The universal parameter polynomial $P_k(T) = \beta_k(T) \in \mathbb{Q}[T]$ whose evaluation at
any $\lambda \in R$ in any commutative $\mathbb{Q}$-algebra $R$ recovers $\beta_k(\lambda)$. -/
noncomputable def degBernoulliParamPoly (k : ℕ) : ℚ[X] :=
  PaperLib.Ring.degBernoulli (_root_.Polynomial.X : ℚ[X]) k

/-- Definitional unfolding of `PaperLib.Polynomial.degBernoulliParamPoly`. -/
theorem degBernoulliParamPoly_def (k : ℕ) :
    degBernoulliParamPoly k = PaperLib.Ring.degBernoulli (_root_.Polynomial.X : ℚ[X]) k := by
  rfl

@[simp, grind =]
theorem aeval_degBernoulliParamPoly {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) (lam : R) :
    (degBernoulliParamPoly k).aeval lam = PaperLib.Ring.degBernoulli lam k := by
  rw [degBernoulliParamPoly_def]
  have h := PaperLib.Ring.map_degBernoulli (_root_.Polynomial.aeval lam).toRingHom
    (_root_.Polynomial.X : ℚ[X]) k
  change (_root_.Polynomial.aeval lam)
      (PaperLib.Ring.degBernoulli (_root_.Polynomial.X : ℚ[X]) k) =
    PaperLib.Ring.degBernoulli
      ((_root_.Polynomial.aeval lam) (_root_.Polynomial.X : ℚ[X])) k at h
  rwa [aeval_X] at h

@[simp, grind =]
theorem eval_degBernoulliParamPoly (k : ℕ) (q : ℚ) :
    (degBernoulliParamPoly k).eval q = PaperLib.Ring.degBernoulli q k := by
  change (degBernoulliParamPoly k).aeval q = PaperLib.Ring.degBernoulli q k
  exact aeval_degBernoulliParamPoly k q

/-- Constant-term specialization $P_k(0) = B_k$ of
`PaperLib.Polynomial.degBernoulliParamPoly`. -/
@[grind =]
theorem eval_zero_degBernoulliParamPoly (k : ℕ) :
    (degBernoulliParamPoly k).eval 0 = bernoulli k := by
  rw [eval_degBernoulliParamPoly, PaperLib.Ring.degBernoulli_zero_param]

end PaperLib.Polynomial

namespace PaperLib.Ring

/-- Universal polynomiality of `PaperLib.Ring.degBernoulli` in $\lambda$: for each
$k \in \mathbb{N}$ there exists $P \in \mathbb{Q}[X]$ with $P(0) = B_k$ such that
$\beta_k(\lambda) = P(\lambda)$ for all $\lambda \in R$. -/
theorem exists_poly_degBernoulli (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) :
    ∃ P : ℚ[X], (∀ lam : R, degBernoulli lam k = P.aeval lam) ∧ P.eval 0 = bernoulli k :=
  ⟨PaperLib.Polynomial.degBernoulliParamPoly k,
    fun lam ↦ (PaperLib.Polynomial.aeval_degBernoulliParamPoly k lam).symm,
    PaperLib.Polynomial.eval_zero_degBernoulliParamPoly k⟩

end PaperLib.Ring

namespace PaperLib.Real

private lemma continuous_aeval_rat_real (P : ℚ[X]) :
    Continuous (fun x : ℝ ↦ P.aeval x) := by
  induction P using _root_.Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hadd : (fun x : ℝ ↦ (p + q).aeval x) = fun x : ℝ ↦ p.aeval x + q.aeval x := by
      ext x
      exact map_add _ p q
    rw [hadd]
    exact ihp.add ihq
  | monomial n c =>
    have hfun : (fun x : ℝ ↦ (_root_.Polynomial.monomial n c).aeval x) =
        fun x : ℝ ↦ algebraMap ℚ ℝ c * x ^ n := by
      ext x
      rw [← _root_.Polynomial.C_mul_X_pow_eq_monomial, map_mul, _root_.Polynomial.aeval_C,
        map_pow, _root_.Polynomial.aeval_X]
    rw [hfun]
    exact continuous_const.mul (continuous_pow n)

/-- Classical limit $\lim_{\lambda \to 0} \beta_k(\lambda) = B_k$ in $\mathbb{R}$ along full
neighborhoods `nhds 0`. -/
theorem tendsto_degBernoulli_zero (k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ PaperLib.Ring.degBernoulli lam k) (𝓝 0)
      (𝓝 (bernoulli k : ℝ)) := by
  have hfun : (fun lam : ℝ ↦ PaperLib.Ring.degBernoulli lam k) =
      fun lam : ℝ ↦ (PaperLib.Polynomial.degBernoulliParamPoly k).aeval lam := by
    ext lam
    exact (PaperLib.Polynomial.aeval_degBernoulliParamPoly k lam).symm
  have h0 :
      (PaperLib.Polynomial.degBernoulliParamPoly k).aeval (0 : ℝ) = (bernoulli k : ℝ) := by
    rw [PaperLib.Polynomial.aeval_degBernoulliParamPoly, PaperLib.Ring.degBernoulli_zero_left,
      eq_ratCast]
  rw [hfun, ← h0]
  exact (continuous_aeval_rat_real (PaperLib.Polynomial.degBernoulliParamPoly k)).tendsto 0

/-- Classical punctured limit $\lim_{\lambda \to 0,\, \lambda \ne 0} \beta_k(\lambda) = B_k$ in
$\mathbb{R}$. -/
theorem tendsto_degBernoulli_nhdsWithin_zero (k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ PaperLib.Ring.degBernoulli lam k) (𝓝[≠] 0)
      (𝓝 (bernoulli k : ℝ)) :=
  (tendsto_degBernoulli_zero k).mono_left nhdsWithin_le_nhds

end PaperLib.Real

/-! ### Formal logarithmic Stirling identity for `Nat.stirlingFirst` -/

namespace PaperLib.PowerSeries

/-- Equality of `PowerSeries.log ℚ` with the alternating series
$\sum_{n=1}^\infty \frac{(-1)^{n-1}}{n} X^n \in \mathbb{Q}\llbracket X \rrbracket$. -/
theorem log_rat_eq_mk :
    _root_.PowerSeries.log ℚ =
      _root_.PowerSeries.mk fun n ↦ if n = 0 then (0 : ℚ) else (-1 : ℚ) ^ (n - 1) / (n : ℚ) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [_root_.PowerSeries.coeff_log, _root_.PowerSeries.coeff_mk, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, Algebra.algebraMap_self, RingHom.id_apply,
      Nat.add_sub_cancel]
    have hpow : (-1 : ℚ) ^ (n + 1 + 1) = (-1 : ℚ) ^ n := by
      rw [add_assoc, pow_add]
      norm_num
    rw [hpow]

/-- Formal logarithmic derivative identity $L'(X)(1 + X) = 1$ in $\mathbb{Q}\llbracket X \rrbracket$
for $L(X) = \sum_{n=1}^\infty \frac{(-1)^{n-1}}{n} X^n$. -/
theorem derivative_mk_log_mul_one_add_X :
    d⁄dX (_root_.PowerSeries.mk fun n ↦
        if n = 0 then (0 : ℚ) else (-1 : ℚ) ^ (n - 1) / (n : ℚ)) *
        (1 + _root_.PowerSeries.X) = 1 := by
  rw [← log_rat_eq_mk]
  exact _root_.PowerSeries.derivative_log_mul_one_add_X

/-- Formal logarithmic power expansion via unsigned Stirling numbers of the first kind:
$[X^k](\log(1 + X)^j) = (-1)^{k - j} \frac{j!}{k!} \genfrac{[}{]}{0pt}{}{k}{j}$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem coeff_log_pow_eq_stirlingFirst (j k : ℕ) :
    _root_.PowerSeries.coeff k ((_root_.PowerSeries.log ℚ) ^ j) =
      (-1 : ℚ) ^ (k - j) * ((j.factorial : ℚ) / (k.factorial : ℚ)) *
        (Nat.stirlingFirst k j : ℚ) := by
  rw [_root_.PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow,
    _root_.PowerSeries.coeff_smul, _root_.PowerSeries.coeff_stirlingFirstPow,
    Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, Nat.signedStirlingFirst_def]
  push_cast
  ring

/-- Explicit alternating-series form of the logarithmic Stirling power identity in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem coeff_mk_log_pow_eq_stirlingFirst (j k : ℕ) :
    _root_.PowerSeries.coeff k
        ((_root_.PowerSeries.mk fun n ↦
          if n = 0 then (0 : ℚ) else (-1 : ℚ) ^ (n - 1) / (n : ℚ)) ^ j) =
      (-1 : ℚ) ^ (k - j) * ((j.factorial : ℚ) / (k.factorial : ℚ)) *
        (Nat.stirlingFirst k j : ℚ) := by
  rw [← log_rat_eq_mk, coeff_log_pow_eq_stirlingFirst]

end PaperLib.PowerSeries

/-! ### Gessel's explicit formula, interpolating polynomial, reflection, and benchmarks -/

namespace PaperLib.Ring

private lemma rescale_degExp_inv_eq_subst_log {q : ℚ} (hq : q ≠ 0) :
    _root_.PowerSeries.rescale q (_root_.PowerSeries.degExp q⁻¹ 1) =
      (_root_.PowerSeries.exp ℚ).subst (_root_.PowerSeries.C q * _root_.PowerSeries.log ℚ) := by
  rw [_root_.PowerSeries.subst_exp_C_mul_log]
  ext n
  rw [_root_.PowerSeries.coeff_rescale, _root_.PowerSeries.coeff_degExp,
    _root_.PowerSeries.coeff_binomialSeries_eq_descPochhammer, Algebra.algebraMap_self,
    RingHom.id_apply, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
  have hdesc := pow_mul_degenerateDescFactorial_inv hq 1 n
  rw [mul_one] at hdesc
  rw [← hdesc, one_div]
  ring

private lemma gessel_generating_eq {q : ℚ} (hq : q ≠ 0) :
    _root_.PowerSeries.rescale q (PaperLib.PowerSeries.degBernoulliSeries q⁻¹) - 1 =
      _root_.PowerSeries.X *
        (_root_.PowerSeries.mk fun r ↦
            (bernoulli (r + 1) / ((r + 1).factorial : ℚ)) * (q ^ (r + 1) - 1)).subst
          (_root_.PowerSeries.log ℚ) := by
  let L : ℚ⟦X⟧ := _root_.PowerSeries.log ℚ
  let B : ℚ⟦X⟧ := bernoulliPowerSeries ℚ
  let E : ℚ⟦X⟧ := (_root_.PowerSeries.exp ℚ).subst (_root_.PowerSeries.C q * L)
  let G : ℚ⟦X⟧ := _root_.PowerSeries.rescale q (PaperLib.PowerSeries.degBernoulliSeries q⁻¹)
  let D : ℚ⟦X⟧ :=
    _root_.PowerSeries.mk fun r ↦
      (bernoulli (r + 1) / ((r + 1).factorial : ℚ)) * (q ^ (r + 1) - 1)
  have hsubL : _root_.PowerSeries.HasSubst L := _root_.PowerSeries.HasSubst.log
  have hsubqL : _root_.PowerSeries.HasSubst (_root_.PowerSeries.C q * L) :=
    _root_.PowerSeries.HasSubst.log.mul_right
  have hsubqX : _root_.PowerSeries.HasSubst (_root_.PowerSeries.C q * (_root_.PowerSeries.X : ℚ⟦X⟧))
    :=
    (_root_.PowerSeries.HasSubst.X ()).mul_right
  have hXD : _root_.PowerSeries.X * D = _root_.PowerSeries.rescale q B - B := by
    ext n
    cases n with
    | zero =>
      rw [_root_.PowerSeries.coeff_zero_X_mul, map_sub, _root_.PowerSeries.coeff_rescale, pow_zero,
        one_mul, sub_self]
    | succ r =>
      simp only [_root_.PowerSeries.coeff_succ_X_mul, D, _root_.PowerSeries.coeff_mk, map_sub,
        _root_.PowerSeries.coeff_rescale, B, bernoulliPowerSeries, Algebra.algebraMap_self,
        RingHom.id_apply]
      ring
  have hresB_subst :
      (_root_.PowerSeries.rescale q B).subst L = B.subst (_root_.PowerSeries.C q * L) := by
    rw [_root_.PowerSeries.rescale_eq_subst, _root_.PowerSeries.smul_eq_C_mul,
      _root_.PowerSeries.subst_comp_subst_apply hsubqX hsubL, _root_.PowerSeries.subst_mul hsubL,
      _root_.PowerSeries.subst_C, _root_.PowerSeries.subst_X hsubL]
    rfl
  have hLD : L * D.subst L = B.subst (_root_.PowerSeries.C q * L) - B.subst L := by
    have hs := congr_arg (fun f : ℚ⟦X⟧ ↦ f.subst L) hXD
    rw [_root_.PowerSeries.subst_mul hsubL, _root_.PowerSeries.subst_X hsubL,
      _root_.PowerSeries.subst_sub hsubL, hresB_subst] at hs
    exact hs
  have hBL : _root_.PowerSeries.X * B.subst L = L := by
    have hs := congr_arg (fun f : ℚ⟦X⟧ ↦ f.subst L) (bernoulliPowerSeries_mul_exp_sub_one ℚ)
    rw [_root_.PowerSeries.subst_mul hsubL, _root_.PowerSeries.subst_sub hsubL,
      _root_.PowerSeries.subst_exp_log ℚ, ← _root_.PowerSeries.coe_substAlgHom hsubL (R := ℚ),
      map_one, add_sub_cancel_left, _root_.PowerSeries.coe_substAlgHom,
      _root_.PowerSeries.subst_X hsubL, mul_comm] at hs
    exact hs
  have hBqL : (E - 1) * B.subst (_root_.PowerSeries.C q * L) = _root_.PowerSeries.C q * L := by
    have hs := congr_arg (fun f : ℚ⟦X⟧ ↦ f.subst (_root_.PowerSeries.C q * L))
      (bernoulliPowerSeries_mul_exp_sub_one ℚ)
    rw [_root_.PowerSeries.subst_mul hsubqL, _root_.PowerSeries.subst_sub hsubqL,
      ← _root_.PowerSeries.coe_substAlgHom hsubqL (R := ℚ), map_one,
      _root_.PowerSeries.coe_substAlgHom, _root_.PowerSeries.subst_X hsubqL, mul_comm] at hs
    exact hs
  have hEG : (E - 1) * G = _root_.PowerSeries.C q * _root_.PowerSeries.X := by
    have hr := congr_arg (_root_.PowerSeries.rescale q)
      (PaperLib.PowerSeries.degExp_sub_one_mul_degBernoulliSeries q⁻¹)
    rw [map_mul, map_sub, map_one, rescale_degExp_inv_eq_subst_log hq,
      _root_.PowerSeries.rescale_X] at hr
    exact hr
  have hprod_eq : (E - 1) * L * (G - 1) = (E - 1) * L * (_root_.PowerSeries.X * D.subst L) := by
    symm
    calc
      (E - 1) * L * (_root_.PowerSeries.X * D.subst L)
          = (E - 1) * _root_.PowerSeries.X * (L * D.subst L) := by ring
      _ = (E - 1) * _root_.PowerSeries.X *
            (B.subst (_root_.PowerSeries.C q * L) - B.subst L) := by rw [hLD]
      _ = _root_.PowerSeries.X * ((E - 1) * B.subst (_root_.PowerSeries.C q * L)) -
            (E - 1) * (_root_.PowerSeries.X * B.subst L) := by ring
      _ = _root_.PowerSeries.X * (_root_.PowerSeries.C q * L) - (E - 1) * L := by rw [hBqL, hBL]
      _ = L * (_root_.PowerSeries.C q * _root_.PowerSeries.X - (E - 1)) := by ring
      _ = L * ((E - 1) * G - (E - 1)) := by rw [← hEG]
      _ = (E - 1) * L * (G - 1) := by ring
  have hL_ne : L ≠ 0 := by
    intro h0
    have hc := congr_arg (_root_.PowerSeries.coeff 1) h0
    simp [L] at hc
  have hE_ne : E - 1 ≠ 0 := by
    intro h0
    have hc := congr_arg (_root_.PowerSeries.coeff 1) h0
    have hE_eq : E = _root_.PowerSeries.rescale q (_root_.PowerSeries.degExp q⁻¹ 1) :=
      (rescale_degExp_inv_eq_subst_log hq).symm
    rw [hE_eq] at hc
    simp [hq] at hc
  exact mul_left_cancel₀ (mul_ne_zero hE_ne hL_ne) hprod_eq

/-- Rational-parameter Gessel formula: for any nonzero $q \in \mathbb{Q}$ and $k \ge 2$,
$q^k \beta_k(q^{-1}) = k \sum_{j=2}^k (-1)^{k - j} \frac{B_j}{j} \genfrac{[}{]}{0pt}{}{k - 1}{j - 1}
(q^j - 1)$. -/
theorem pow_mul_degBernoulli_inv_eq_gessel {q : ℚ} (hq : q ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    q ^ k * degBernoulli q⁻¹ k =
      (k : ℚ) *
        ∑ j ∈ Finset.Icc 2 k,
          (-1 : ℚ) ^ (k - j) * (bernoulli j / (j : ℚ)) *
            (Nat.stirlingFirst (k - 1) (j - 1) : ℚ) * (q ^ j - 1) := by
  set n : ℕ := k - 1
  have : 1 ≤ n := by omega
  have hkn : k = n + 1 := by omega
  let D : ℚ⟦X⟧ :=
    _root_.PowerSeries.mk fun r ↦
      (bernoulli (r + 1) / ((r + 1).factorial : ℚ)) * (q ^ (r + 1) - 1)
  have hcoeff := congr_arg (_root_.PowerSeries.coeff (n + 1)) (gessel_generating_eq hq)
  rw [map_sub, _root_.PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero,
    _root_.PowerSeries.coeff_succ_X_mul, _root_.PowerSeries.coeff_rescale,
    PaperLib.PowerSeries.coeff_degBernoulliSeries, Algebra.algebraMap_self, RingHom.id_apply,
    _root_.PowerSeries.coeff_subst' _root_.PowerSeries.HasSubst.log D n] at hcoeff
  have hsupp :
      Function.support (fun r : ℕ ↦ _root_.PowerSeries.coeff r D •
          _root_.PowerSeries.coeff n ((_root_.PowerSeries.log ℚ) ^ r)) ⊆
        ↑(Finset.range (n + 1)) := by
    intro r hr
    rw [Function.mem_support] at hr
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnot
    have hlt : n < r := by omega
    rw [PaperLib.PowerSeries.coeff_log_pow_eq_stirlingFirst,
      Nat.stirlingFirst_eq_zero_of_lt hlt] at hr
    simp at hr
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_range_succ'] at hcoeff
  have hr0 : _root_.PowerSeries.coeff n ((_root_.PowerSeries.log ℚ) ^ 0) = 0 := by
    rw [pow_zero, _root_.PowerSeries.coeff_one, ite_eq_right (by omega)]
  rw [hr0, smul_zero, add_zero] at hcoeff
  have hIcc : Finset.Icc 2 (n + 1) = Finset.Ico 2 (n + 2) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hkn, hIcc, Finset.sum_Ico_eq_sum_range, show n + 2 - 2 = n by omega]
  have hfac_n1 : ((n + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hlhs :
      q ^ (n + 1) * degBernoulli q⁻¹ (n + 1) =
        ((n + 1).factorial : ℚ) *
          (q ^ (n + 1) * (((n + 1).factorial : ℚ)⁻¹ * degBernoulli q⁻¹ (n + 1))) := by
    field_simp [hfac_n1]
  rw [hlhs, hcoeff, Nat.factorial_succ n, Nat.cast_mul, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [D, _root_.PowerSeries.coeff_mk, PaperLib.PowerSeries.coeff_log_pow_eq_stirlingFirst,
    smul_eq_mul, show 2 + i = i + 2 by omega, show n + 1 - (i + 2) = n - (i + 1) by omega,
    show i + 2 - 1 = i + 1 by omega, show i + 1 + 1 = i + 2 by rfl]
  have hfac_n : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_i1 : ((i + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + 1))
  have hi2 : ((i + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.factorial_succ (i + 1), Nat.cast_mul]
  field_simp [hfac_n, hfac_i1, hi2]

/-- **Gessel's explicit formula** (Gessel, 1997): for every nonzero integer $m \in \mathbb{Z}$ and
every integer $k \ge 2$,
$\widetilde{\beta}_k(m) = k \sum_{j=2}^k (-1)^{k - j} \frac{B_j}{j}
\genfrac{[}{]}{0pt}{}{k - 1}{j - 1} (m^j - 1)$. -/
theorem scaledDegBernoulli_eq_gessel {m : ℤ} (hm : m ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    scaledDegBernoulli m k =
      (k : ℚ) *
        ∑ j ∈ Finset.Icc 2 k,
          (-1 : ℚ) ^ (k - j) * (bernoulli j / (j : ℚ)) *
            (Nat.stirlingFirst (k - 1) (j - 1) : ℚ) * ((m : ℚ) ^ j - 1) := by
  rw [scaledDegBernoulli_of_ne_zero hm]
  exact pow_mul_degBernoulli_inv_eq_gessel (Int.cast_ne_zero.mpr hm) hk

end PaperLib.Ring

namespace PaperLib.Polynomial

/-- The rational interpolating polynomial $\widetilde{P}_k(X) \in \mathbb{Q}[X]$ whose evaluation
at $(m : \mathbb{Q})$ equals `PaperLib.Ring.scaledDegBernoulli m k` for every nonzero integer
$m \in \mathbb{Z}$. -/
noncomputable def scaledDegBernoulliPoly (k : ℕ) : ℚ[X] :=
  if k = 0 then 1
  else
    C (k : ℚ) *
      ∑ j ∈ Finset.Icc 1 k,
        C ((-1 : ℚ) ^ (k - j) * (bernoulli j / (j : ℚ)) *
            (Nat.stirlingFirst (k - 1) (j - 1) : ℚ)) *
          (X ^ j - 1)

/-- Definitional unfolding of `PaperLib.Polynomial.scaledDegBernoulliPoly`. -/
theorem scaledDegBernoulliPoly_def (k : ℕ) :
    scaledDegBernoulliPoly k =
      if k = 0 then 1
      else
        C (k : ℚ) *
          ∑ j ∈ Finset.Icc 1 k,
            C ((-1 : ℚ) ^ (k - j) * (bernoulli j / (j : ℚ)) *
                (Nat.stirlingFirst (k - 1) (j - 1) : ℚ)) *
              (X ^ j - 1) := by
  rfl

@[simp, grind =]
theorem scaledDegBernoulliPoly_zero : scaledDegBernoulliPoly 0 = 1 := by rfl

/-- Degree-1 formula $\widetilde{P}_1(X) = \frac{1}{2}(1 - X)$. -/
theorem scaledDegBernoulliPoly_one :
    scaledDegBernoulliPoly 1 = C (1 / 2 : ℚ) * (1 - X) := by
  rw [scaledDegBernoulliPoly_def, ite_eq_right one_ne_zero]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, Nat.cast_one, div_one,
    Nat.stirlingFirst_zero, bernoulli_one, pow_one, map_one, one_mul, mul_one]
  have hc : C (-1 / 2 : ℚ) = -C (1 / 2 : ℚ) := by
    rw [← map_neg]
    norm_num
  rw [hc]
  ring

/-- For $k \ge 2$, the $j = 1$ term vanishes and `scaledDegBernoulliPoly k` matches Gessel's sum
over `Finset.Icc 2 k`. -/
theorem scaledDegBernoulliPoly_eq_gessel {k : ℕ} (hk : 2 ≤ k) :
    scaledDegBernoulliPoly k =
      C (k : ℚ) *
        ∑ j ∈ Finset.Icc 2 k,
          C ((-1 : ℚ) ^ (k - j) * (bernoulli j / (j : ℚ)) *
              (Nat.stirlingFirst (k - 1) (j - 1) : ℚ)) *
            (X ^ j - 1) := by
  rw [scaledDegBernoulliPoly_def, ite_eq_right (by omega)]
  congr 1
  have hins : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 k := by simp
  have hk1 : k - 1 = k - 2 + 1 := by omega
  rw [hins, Finset.sum_insert hnotmem, Nat.sub_self, hk1, Nat.stirlingFirst_succ_zero]
  simp

/-- Evaluating `scaledDegBernoulliPoly k` at $(m : \mathbb{Q})$ yields
`PaperLib.Ring.scaledDegBernoulli m k` for every nonzero integer $m \in \mathbb{Z}$. -/
theorem eval_scaledDegBernoulliPoly {m : ℤ} (hm : m ≠ 0) (k : ℕ) :
    (scaledDegBernoulliPoly k).eval (m : ℚ) = PaperLib.Ring.scaledDegBernoulli m k := by
  rcases k with _ | _ | k
  · simp
  · rw [scaledDegBernoulliPoly_one, PaperLib.Ring.scaledDegBernoulli_one hm]
    simp [div_eq_inv_mul, mul_comm]
  · rw [scaledDegBernoulliPoly_eq_gessel (by omega),
      PaperLib.Ring.scaledDegBernoulli_eq_gessel hm (by omega), eval_mul, eval_C]
    congr 1
    induction (Finset.Icc 2 (k + 2)) using Finset.cons_induction with
    | empty => simp
    | cons j s hjs ih =>
      rw [Finset.sum_cons, Finset.sum_cons, eval_add, ih]
      simp [mul_assoc]

@[simp, grind =]
theorem eval_one_scaledDegBernoulliPoly (k : ℕ) :
    (scaledDegBernoulliPoly k).eval 1 = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp
  · rw [scaledDegBernoulliPoly_def, ite_eq_right (Nat.succ_ne_zero k),
      ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel k 1, eval_mul, eval_C]
    suffices h : (∑ j ∈ Finset.Icc 1 (k + 1),
        C ((-1 : ℚ) ^ (k + 1 - j) * (bernoulli j / (j : ℚ)) *
            (Nat.stirlingFirst k (j - 1) : ℚ)) * (X ^ j - 1)).eval 1 = 0 by
      rw [h, mul_zero]
    induction (Finset.Icc 1 (k + 1)) using Finset.cons_induction with
    | empty => simp
    | cons j s _ ih => rw [Finset.sum_cons, eval_add, ih]; simp

@[simp, grind =]
theorem coeff_scaledDegBernoulliPoly_self (k : ℕ) :
    (scaledDegBernoulliPoly k).coeff k = bernoulli k := by
  rcases k with _ | k
  · simp
  · rw [scaledDegBernoulliPoly_def, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel k 1,
      coeff_C_mul]
    have hsum :
        (∑ j ∈ Finset.Icc 1 (k + 1),
            C ((-1 : ℚ) ^ (k + 1 - j) * (bernoulli j / (j : ℚ)) *
                (Nat.stirlingFirst k (j - 1) : ℚ)) * (X ^ j - 1)).coeff (k + 1) =
          bernoulli (k + 1) / ((k + 1 : ℕ) : ℚ) := by
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hsplit, Finset.sum_insert hnotmem, coeff_add]
      have hrest :
          (∑ j ∈ Finset.Icc 1 k,
              C ((-1 : ℚ) ^ (k + 1 - j) * (bernoulli j / (j : ℚ)) *
                  (Nat.stirlingFirst k (j - 1) : ℚ)) * (X ^ j - 1)).coeff (k + 1) = 0 := by
        have hzero : ∀ j ∈ Finset.Icc 1 k,
            (C ((-1 : ℚ) ^ (k + 1 - j) * (bernoulli j / (j : ℚ)) *
                (Nat.stirlingFirst k (j - 1) : ℚ)) * (X ^ j - 1)).coeff (k + 1) = 0 := by
          intro j hj
          have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2
          rw [coeff_C_mul, coeff_sub, coeff_X_pow, coeff_one, ite_eq_right (by omega),
            ite_eq_right (Nat.succ_ne_zero k), sub_zero, mul_zero]
        clear hsplit hnotmem
        revert hzero
        induction (Finset.Icc 1 k) using Finset.cons_induction with
        | empty => intro _; simp
        | cons j s _ ih =>
          intro hz
          rw [Finset.sum_cons, coeff_add, hz j (Finset.mem_cons_self j s), zero_add]
          exact ih fun i hi ↦ hz i (Finset.mem_cons_of_mem hi)
      rw [hrest, add_zero, coeff_C_mul, coeff_sub, coeff_X_pow, coeff_one, ite_eq_left rfl,
        ite_eq_right (Nat.succ_ne_zero k), sub_zero, mul_one, Nat.sub_self, pow_zero,
        Nat.add_sub_cancel, Nat.stirlingFirst_self]
      simp
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [hsum, mul_div_cancel₀ _ hk1]

end PaperLib.Polynomial

namespace PaperLib.Ring

/-- Negative-parameter reflection for `PaperLib.Ring.scaledDegBernoulli`: for every
$m \in \mathbb{Z}$, $\widetilde{\beta}_1(-m) = \widetilde{\beta}_1(m) + m$, while
$\widetilde{\beta}_k(-m) = \widetilde{\beta}_k(m)$ for all $k \ne 1$. -/
theorem scaledDegBernoulli_neg (m : ℤ) (k : ℕ) :
    scaledDegBernoulli (-m) k =
      if k = 1 then scaledDegBernoulli m 1 + (m : ℚ) else scaledDegBernoulli m k := by
  by_cases hm : m = 0
  · subst hm
    rcases eq_or_ne k 1 with rfl | hk
    · simp
    · simp [hk]
  · have hnm : -m ≠ 0 := neg_ne_zero.mpr hm
    rcases k with _ | _ | k
    · simp
    · rw [ite_eq_left rfl, scaledDegBernoulli_one hnm, scaledDegBernoulli_one hm]
      push_cast
      ring
    · rw [ite_eq_right (by omega), scaledDegBernoulli_eq_gessel hnm (by omega),
        scaledDegBernoulli_eq_gessel hm (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      rcases j.even_or_odd with heven | hodd
      · rw [Int.cast_neg, heven.neg_pow]
      · rw [bernoulli_eq_zero_of_odd hodd (by omega : 1 < j)]
        simp

@[simp, grind =]
theorem scaledDegBernoulli_neg_one (m : ℤ) :
    scaledDegBernoulli (-m) 1 = scaledDegBernoulli m 1 + (m : ℚ) := by
  rw [scaledDegBernoulli_neg, ite_eq_left rfl]

/-- For every $m \in \mathbb{Z}$ and every $k \ne 1$, $\widetilde{\beta}_k(-m) =
\widetilde{\beta}_k(m)$. -/
theorem scaledDegBernoulli_neg_of_ne_one (m : ℤ) {k : ℕ} (hk : k ≠ 1) :
    scaledDegBernoulli (-m) k = scaledDegBernoulli m k := by
  rw [scaledDegBernoulli_neg, ite_eq_right hk]

/-- Explicit evaluation $\widetilde{\beta}_1(2) = -1 / 2$. -/
theorem scaledDegBernoulli_two_one : scaledDegBernoulli 2 1 = -1 / 2 := by
  rw [scaledDegBernoulli_one (by decide : (2 : ℤ) ≠ 0)]
  norm_num

/-- Explicit evaluation $\widetilde{\beta}_2(2) = 1 / 2$. -/
theorem scaledDegBernoulli_two_two : scaledDegBernoulli 2 2 = 1 / 2 := by
  rw [scaledDegBernoulli_eq_gessel (by decide : (2 : ℤ) ≠ 0) (by decide : 2 ≤ 2)]
  simp [Finset.Icc_self, Nat.stirlingFirst_self, bernoulli_two]
  norm_num

/-- Explicit evaluation $\widetilde{\beta}_2(3) = 4 / 3$. -/
theorem scaledDegBernoulli_three_two : scaledDegBernoulli 3 2 = 4 / 3 := by
  rw [scaledDegBernoulli_eq_gessel (by decide : (3 : ℤ) ≠ 0) (by decide : 2 ≤ 2)]
  simp [Finset.Icc_self, Nat.stirlingFirst_self, bernoulli_two]
  norm_num

/-- Odd-index vanishing benchmark $\widetilde{\beta}_5(3) = 0$ ($k = m d + 2$ with $m = 3$,
$d = 1$ odd). -/
theorem scaledDegBernoulli_three_five : scaledDegBernoulli 3 5 = 0 := by
  rw [scaledDegBernoulli_eq_gessel (by decide : (3 : ℤ) ≠ 0) (by decide : 2 ≤ 5)]
  have hIcc : Finset.Icc 2 5 = Finset.Ico 2 6 := rfl
  have hb3 : bernoulli 3 = 0 :=
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3)
  have hb5 : bernoulli 5 = 0 :=
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide : 1 < 5)
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli, bernoulli'_four]
    norm_num
  have hs1 : Nat.stirlingFirst 4 1 = 6 := by decide
  have hs3 : Nat.stirlingFirst 4 3 = 6 := by decide
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  simp only [show 6 - 2 = 4 from rfl, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [bernoulli_two, hb3, hb4, hb5, hs1, hs3]

end PaperLib.Ring
