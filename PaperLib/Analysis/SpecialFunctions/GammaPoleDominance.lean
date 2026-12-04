/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Sine Multiplication, Gauss's Gamma Multiplication Formula, and Meromorphic Pole Dominance

This module establishes three foundational results for Euler's Gamma function and trigonometric
products over rational shifts, together with specializations and sharpness witnesses:

1. **Trigonometric sine multiplication formula**: factoring `X ^ k - 1` over the `k`-th roots of
   unity in `ℂ[X]` yields `Complex.prod_sin_pi_mul_add_div`, `Real.prod_sin_pi_mul_add_div`, and
   `Real.prod_Ico_one_sin_pi_mul_div`.
2. **Gauss's multiplication formula for Euler's Gamma function**: combining unit-shift invariance
   with `TauCeti.abs_log_norm_Gamma_sub_stirling_le` gives `Real.Gamma_nat_mul_eq_prod_of_pos` on
   `(0, ∞)`. Analytic continuation of reciprocals yields `Complex.inv_Gamma_nat_mul_eq_prod` on all
   of `ℂ`, the pole-lattice equivalence `Complex.mul_ne_neg_nat_iff_forall_add_div_ne_neg_nat`, and
   `Complex.Gamma_nat_mul_eq_prod` and `Real.Gamma_nat_mul_eq_prod` away from `-ℕ`.
3. **Meromorphic pole-dominance criterion for finite shifted Gamma quotients**: for finite tuples
   `u : Fin m → ℂ` and `v : Fin n → ℂ`, we compute the exact meromorphic order of
   `w ↦ (∏ i, Γ(w + u i)) / (∏ j, Γ(w + v j))` at every `w₀ : ℂ` and prove that its meromorphic
   normal form on `Set.univ` is entire (`AnalyticOnNhd ℂ ... Set.univ`) if and only if
   `Complex.GammaShiftDominates u v`.

## Main declarations

* `Complex.prod_sin_pi_mul_add_div`, `Real.prod_sin_pi_mul_add_div`,
  `Real.prod_Ico_one_sin_pi_mul_div`.
* `Real.Gamma_nat_mul_eq_prod_of_pos`, `Complex.inv_Gamma_nat_mul_eq_prod`,
  `Complex.mul_ne_neg_nat_iff_forall_add_div_ne_neg_nat`, `Complex.Gamma_nat_mul_eq_prod`,
  `Real.Gamma_nat_mul_eq_prod`, `Real.prod_Ico_one_Gamma_div`,
  `Real.Gamma_two_mul_eq_mul_Gamma_add_half`, `Real.prod_Ico_one_Gamma_div_three`.
* `Complex.GammaShiftDominates`, `Complex.gammaShiftDominates_def`, `Real.GammaShiftDominates`,
  `Real.gammaShiftDominates_def`, `Complex.gammaShiftDominates_ofReal_iff`,
  `Complex.GammaShiftDominates.card_le`, `Complex.GammaShiftDominates.refl`,
  `Complex.GammaShiftDominates.trans`, `Complex.gammaShiftDominates_add_const_iff`.
* `Complex.meromorphicOn_gammaQuotient`, `Complex.meromorphicOrderAt_gammaQuotient`,
  `Complex.forall_meromorphicOrderAt_gammaQuotient_nonneg_iff`,
  `Complex.analyticOnNhd_toMeromorphicNFOn_gammaQuotient_iff`.
* `Complex.gammaShiftDominates_swap_pair`, `Complex.analyticOnNhd_toMeromorphicNFOn_swap_pair`,
  `Complex.forall_exists_nat_sub_pair_of_nonInjective`,
  `Complex.not_gammaShiftDominates_nonInjective_pair`,
  `Complex.not_analyticOnNhd_toMeromorphicNFOn_nonInjective_pair`.
-/

public section

open Filter Finset Set Topology

/-! ### Trigonometric Sine Multiplication Formula -/

section SineMultiplication

private lemma sum_range_cast_complex (k : ℕ) :
    ∑ j ∈ Finset.range k, (j : ℂ) = (k : ℂ) * ((k : ℂ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private lemma sum_range_cast_real (k : ℕ) :
    ∑ j ∈ Finset.range k, (j : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

namespace Complex

private lemma cyclotomic_prod_eval {k : ℕ} (hk : 1 ≤ k) (u : ℂ) :
    u ^ k - 1 = ∏ j ∈ Finset.range k,
      (u - Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (k : ℂ))) := by
  have hk0 : k ≠ 0 := by omega
  set η : ℂ := (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ)))⁻¹
  have hη : IsPrimitiveRoot η k := (Complex.isPrimitiveRoot_exp k hk0).inv
  have hη_pow : ∀ j : ℕ,
      η ^ j = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (k : ℂ)) := fun j ↦ by
    dsimp [η]; rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; ring
  let p : Polynomial ℂ := Polynomial.X ^ k - Polynomial.C 1
  have hp_roots : p.roots = (Multiset.range k).map (η ^ ·) := by
    change Polynomial.nthRoots k (1 : ℂ) = _
    simpa only [mul_one] using hη.nthRoots_eq (one_pow k)
  have hcard : Multiset.card p.roots = p.natDegree := by
    rw [hp_roots, Multiset.card_map, Multiset.card_range, Polynomial.natDegree_X_pow_sub_C]
  have hmonic := Polynomial.monic_X_pow_sub_C (1 : ℂ) hk0
  have heval := congrArg (Polynomial.eval u)
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard).symm
  rw [hp_roots, Multiset.map_map, Polynomial.eval_multiset_prod, Multiset.map_map] at heval
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at heval
  rw [heval, Finset.prod_eq_multiset_prod, Finset.range_val]; congr 2; ext j; rw [hη_pow]

private lemma exp_two_pi_I_sub_eq_sin (w c : ℂ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w) -
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * c) =
      2 * Complex.I * Complex.exp ((Real.pi : ℂ) * Complex.I * (w - c)) *
        Complex.sin ((Real.pi : ℂ) * (w + c)) := by
  have hsin : 2 * Complex.I * Complex.sin ((Real.pi : ℂ) * (w + c)) =
      Complex.exp ((Real.pi : ℂ) * (w + c) * Complex.I) -
        Complex.exp (-((Real.pi : ℂ) * (w + c)) * Complex.I) := by
    rw [Complex.sin]; ring_nf; rw [Complex.I_sq]; ring
  calc Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w) -
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * c)
      = Complex.exp ((Real.pi : ℂ) * Complex.I * (w - c)) *
          (Complex.exp ((Real.pi : ℂ) * (w + c) * Complex.I) -
            Complex.exp (-((Real.pi : ℂ) * (w + c)) * Complex.I)) := by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]; congr 1 <;> (congr 1; ring)
    _ = 2 * Complex.I * Complex.exp ((Real.pi : ℂ) * Complex.I * (w - c)) *
          Complex.sin ((Real.pi : ℂ) * (w + c)) := by rw [← hsin]; ring

/-- **Complex trigonometric sine multiplication formula**: for every integer `k ≥ 1` and every
`w : ℂ`, `∏ j ∈ Finset.range k, sin (π * (w + j / k)) = 2 ^ (1 - k) * sin (π * k * w)`. -/
theorem prod_sin_pi_mul_add_div {k : ℕ} (hk : 1 ≤ k) (w : ℂ) :
    (∏ j ∈ Finset.range k, Complex.sin ((Real.pi : ℂ) * (w + (j : ℂ) / (k : ℂ)))) =
      (2 : ℂ) ^ (1 - (k : ℤ)) * Complex.sin ((Real.pi : ℂ) * (k : ℂ) * w) := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set u : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)
  have hcyc := cyclotomic_prod_eval hk u
  have hlhs : u ^ k - 1 = 2 * Complex.I * Complex.exp ((Real.pi : ℂ) * Complex.I * ((k : ℂ) * w)) *
      Complex.sin ((Real.pi : ℂ) * (k : ℂ) * w) := by
    have hu_pow : u ^ k = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) * w)) := by
      dsimp [u]; rw [← Complex.exp_nat_mul]; congr 1; ring
    have h0 := exp_two_pi_I_sub_eq_sin ((k : ℂ) * w) 0
    simp only [mul_zero, Complex.exp_zero, sub_zero, add_zero] at h0
    rw [hu_pow, h0, ← mul_assoc (Real.pi : ℂ) (k : ℂ) w]
  have hrhs_term (j : ℕ) : u - Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (k : ℂ)) =
      2 * Complex.I * Complex.exp ((Real.pi : ℂ) * Complex.I * (w - (j : ℂ) / (k : ℂ))) *
        Complex.sin ((Real.pi : ℂ) * (w + (j : ℂ) / (k : ℂ))) := by
    dsimp [u]
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (k : ℂ) =
      -2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) / (k : ℂ)) by ring]
    exact exp_two_pi_I_sub_eq_sin w ((j : ℂ) / (k : ℂ))
  simp_rw [hlhs, hrhs_term] at hcyc
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, Finset.card_range, ← Complex.exp_sum] at hcyc
  have hexp_phase : Complex.I ^ k * Complex.exp (∑ j ∈ Finset.range k,
      (Real.pi : ℂ) * Complex.I * (w - (j : ℂ) / (k : ℂ))) =
      Complex.I * Complex.exp ((Real.pi : ℂ) * Complex.I * ((k : ℂ) * w)) := by
    have hI_pow : Complex.I ^ k = Complex.exp ((k : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I)) := by
      conv_lhs => rw [← Complex.exp_pi_div_two_mul_I, ← Complex.exp_nat_mul]
    have hsum : ∑ j ∈ Finset.range k, (Real.pi : ℂ) * Complex.I * (w - (j : ℂ) / (k : ℂ)) =
        (Real.pi : ℂ) * Complex.I * ((k : ℂ) * w - ((k : ℂ) - 1) / 2) := by
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_div, sum_range_cast_complex]; field_simp [hk_ne]
    rw [hI_pow, hsum, ← Complex.exp_add, show (k : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) +
      (Real.pi : ℂ) * Complex.I * ((k : ℂ) * w - ((k : ℂ) - 1) / 2) =
      (Real.pi : ℂ) / 2 * Complex.I + (Real.pi : ℂ) * Complex.I * ((k : ℂ) * w) by ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have hphase_ne : Complex.I * Complex.exp ((Real.pi : ℂ) * Complex.I * ((k : ℂ) * w)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  have h2k_ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hcancel : (2 : ℂ) ^ k * (∏ j ∈ Finset.range k,
      Complex.sin ((Real.pi : ℂ) * (w + (j : ℂ) / (k : ℂ)))) =
      2 * Complex.sin ((Real.pi : ℂ) * (k : ℂ) * w) := by
    apply mul_left_cancel₀ hphase_ne
    calc (Complex.I * Complex.exp ((Real.pi : ℂ) * Complex.I * ((k : ℂ) * w))) *
            ((2 : ℂ) ^ k * ∏ j ∈ Finset.range k,
              Complex.sin ((Real.pi : ℂ) * (w + (j : ℂ) / (k : ℂ))))
        = (2 : ℂ) ^ k * Complex.I ^ k * Complex.exp (∑ j ∈ Finset.range k,
            (Real.pi : ℂ) * Complex.I * (w - (j : ℂ) / (k : ℂ))) *
            ∏ j ∈ Finset.range k, Complex.sin ((Real.pi : ℂ) * (w + (j : ℂ) / (k : ℂ))) := by
          rw [← hexp_phase]; ring
      _ = _ := by rw [← hcyc]; ring
  rw [zpow_sub₀ (two_ne_zero : (2 : ℂ) ≠ 0), zpow_one, zpow_natCast, div_mul_eq_mul_div,
    eq_div_iff h2k_ne]; linear_combination hcancel

end Complex

namespace Real

/-- **Real trigonometric sine multiplication formula**: for every integer `k ≥ 1` and every
`x : ℝ`, `∏ j ∈ Finset.range k, sin (π * (x + j / k)) = 2 ^ (1 - k) * sin (π * k * x)`. -/
theorem prod_sin_pi_mul_add_div {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    (∏ j ∈ Finset.range k, Real.sin (Real.pi * (x + (j : ℝ) / (k : ℝ)))) =
      (2 : ℝ) ^ (1 - (k : ℤ)) * Real.sin (Real.pi * (k : ℝ) * x) := by
  apply Complex.ofReal_inj.mp
  simpa [Complex.ofReal_prod, Complex.ofReal_sin, Complex.ofReal_zpow] using
    Complex.prod_sin_pi_mul_add_div hk (x : ℂ)

/-- **Real division-point sine product**: for every integer `k ≥ 1`,
`∏ j ∈ Finset.Ico 1 k, sin (π * j / k) = k * 2 ^ (1 - k)`. -/
theorem prod_Ico_one_sin_pi_mul_div {k : ℕ} (hk : 1 ≤ k) :
    (∏ j ∈ Finset.Ico 1 k, Real.sin (Real.pi * (j : ℝ) / (k : ℝ))) =
      (k : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) := by
  let g : ℝ → ℝ := fun x ↦ ∏ j ∈ Finset.Ico 1 k, Real.sin (Real.pi * (x + (j : ℝ) / (k : ℝ)))
  have hg : ∀ s : Finset ℕ,
      DifferentiableAt ℝ (fun x : ℝ ↦ ∏ j ∈ s, Real.sin (Real.pi * (x + (j : ℝ) / (k : ℝ)))) 0 := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih =>
      simp_rw [Finset.prod_insert hj]
      exact (Real.differentiable_sin.comp (by fun_prop)).differentiableAt.mul ih
  have hd_sin : ∀ c : ℝ, HasDerivAt (fun x : ℝ ↦ Real.sin (c * x)) c 0 := fun c ↦ by
    have h1 : HasDerivAt Real.sin (Real.cos (c * id (0 : ℝ))) (c * id (0 : ℝ)) :=
      Real.hasDerivAt_sin _
    simpa [Function.comp_def] using h1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c)
  have hm := ((hd_sin Real.pi).mul (hg (Finset.Ico 1 k)).hasDerivAt).deriv
  have hr := ((hd_sin (Real.pi * (k : ℝ))).const_mul ((2 : ℝ) ^ (1 - (k : ℤ)))).deriv
  have hfun : ((fun x : ℝ ↦ Real.sin (Real.pi * x)) * g) =
      fun x : ℝ ↦ (2 : ℝ) ^ (1 - (k : ℤ)) * Real.sin (Real.pi * (k : ℝ) * x) := funext fun x ↦ by
    have hmult := prod_sin_pi_mul_add_div hk x
    rwa [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico hk,
      Finset.prod_insert (by simp), Nat.cast_zero, zero_div, add_zero] at hmult
  rw [hfun, hr] at hm
  simp only [mul_zero, Real.sin_zero, zero_mul, add_zero, zero_add] at hm
  simp_rw [← mul_div_assoc] at hm
  exact mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hm.symm)

end Real

end SineMultiplication

/-! ### Gauss's Multiplication Formula for Euler's Gamma Function -/

section GaussMultiplication

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

namespace Real

private lemma abs_log_Gamma_sub_stirling_le {t : ℝ} (ht : 0 < t) :
    |Real.log (Real.Gamma t) -
        ((t - 1 / 2) * Real.log t - t + Real.log (2 * Real.pi) / 2)| ≤ 2 / t := by
  have h := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := (t : ℂ)) (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos])
    (by rw [Complex.arg_ofReal_of_nonneg ht.le, abs_zero]; linarith [Real.pi_pos])
    (Complex.ofReal_ne_zero.mpr ht.ne')
  rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos ht).le,
    Complex.ofReal_re, Complex.ofReal_im, Complex.norm_real, Real.norm_of_nonneg ht.le,
    Real.cos_pi_div_two] at h
  simpa using h

private noncomputable def gaussQuotient (k : ℕ) (y : ℝ) : ℝ :=
  Real.Gamma ((k : ℝ) * y) /
    ((k : ℝ) ^ ((k : ℝ) * y - 1 / 2) * ∏ j ∈ Finset.range k, Real.Gamma (y + (j : ℝ) / (k : ℝ)))

private lemma gaussQuotient_pos {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    0 < gaussQuotient k y := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact div_pos (Real.Gamma_pos_of_pos (mul_pos hk_pos hy))
    (mul_pos (Real.rpow_pos_of_pos hk_pos _)
      (Finset.prod_pos fun _ _ ↦ Real.Gamma_pos_of_pos (by positivity)))

private lemma gaussQuotient_add_one {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    gaussQuotient k (y + 1) = gaussQuotient k y := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hnum : Real.Gamma ((k : ℝ) * (y + 1)) = (k : ℝ) ^ k *
      (∏ j ∈ Finset.range k, (y + (j : ℝ) / (k : ℝ))) * Real.Gamma ((k : ℝ) * y) := by
    have hstep := Real.prod_range_add_mul_Gamma (mul_pos hk_pos hy) k
    have hfac : ∏ j ∈ Finset.range k, ((k : ℝ) * y + (j : ℝ)) =
        (k : ℝ) ^ k * ∏ j ∈ Finset.range k, (y + (j : ℝ) / (k : ℝ)) := by
      have hterm : ∀ j : ℕ, (k : ℝ) * y + (j : ℝ) = (k : ℝ) * (y + (j : ℝ) / (k : ℝ)) :=
        fun _ ↦ by field_simp [hk_ne]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [show (k : ℝ) * (y + 1) = (k : ℝ) * y + (k : ℝ) by ring, ← hstep, hfac]
  have hrpow : (k : ℝ) ^ ((k : ℝ) * (y + 1) - 1 / 2) =
      (k : ℝ) ^ ((k : ℝ) * y - 1 / 2) * (k : ℝ) ^ k := by
    rw [show (k : ℝ) * (y + 1) - 1 / 2 = ((k : ℝ) * y - 1 / 2) + (k : ℝ) by ring,
      Real.rpow_add hk_pos, Real.rpow_natCast]
  have hprod : ∏ j ∈ Finset.range k, Real.Gamma (y + 1 + (j : ℝ) / (k : ℝ)) =
      (∏ j ∈ Finset.range k, (y + (j : ℝ) / (k : ℝ))) *
        ∏ j ∈ Finset.range k, Real.Gamma (y + (j : ℝ) / (k : ℝ)) := by
    have hterm : ∀ j : ℕ, Real.Gamma (y + 1 + (j : ℝ) / (k : ℝ)) =
        (y + (j : ℝ) / (k : ℝ)) * Real.Gamma (y + (j : ℝ) / (k : ℝ)) := fun j ↦ by
      rw [show y + 1 + (j : ℝ) / (k : ℝ) = (y + (j : ℝ) / (k : ℝ)) + 1 by ring,
        Real.Gamma_add_one (by positivity)]
    simp_rw [hterm, Finset.prod_mul_distrib]
  have hlin_ne : (∏ j ∈ Finset.range k, (y + (j : ℝ) / (k : ℝ))) ≠ 0 :=
    (Finset.prod_pos fun _ _ ↦ by positivity).ne'
  have hpow_ne : (k : ℝ) ^ k ≠ 0 := pow_ne_zero k hk_ne
  have hden_ne : (k : ℝ) ^ ((k : ℝ) * y - 1 / 2) *
      ∏ j ∈ Finset.range k, Real.Gamma (y + (j : ℝ) / (k : ℝ)) ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos hk_pos _)
      (Finset.prod_pos fun _ _ ↦ Real.Gamma_pos_of_pos (by positivity))).ne'
  dsimp [gaussQuotient]; rw [hnum, hrpow, hprod]; field_simp [hpow_ne, hlin_ne, hden_ne]

private lemma gaussQuotient_add_nat {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    gaussQuotient k (x + (n : ℝ)) = gaussQuotient k x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, ← add_assoc, gaussQuotient_add_one hk (by positivity), ih]

private lemma tendsto_log_gaussQuotient_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun y : ℝ ↦ Real.log (gaussQuotient k y))
      atTop (𝓝 (((1 - (k : ℝ)) / 2) * Real.log (2 * Real.pi))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  let S : ℝ → ℝ := fun t ↦ (t - 1 / 2) * Real.log t - t + Real.log (2 * Real.pi) / 2
  let E : ℝ → ℝ := fun t ↦ Real.log (Real.Gamma t) - S t
  let M : ℝ → ℝ := fun y ↦
    ((1 - (k : ℝ)) / 2) * Real.log (2 * Real.pi) + ((k : ℝ) - 1) / 2 -
      ∑ j ∈ Finset.range k, (y * Real.log (1 + ((j : ℝ) / (k : ℝ)) / y) +
        ((j : ℝ) / (k : ℝ) - 1 / 2) * Real.log (1 + ((j : ℝ) / (k : ℝ)) / y))
  have hsum_j : ∑ j ∈ Finset.range k, (j : ℝ) / (k : ℝ) = ((k : ℝ) - 1) / 2 := by
    rw [← Finset.sum_div, sum_range_cast_real]; field_simp [hk_ne]
  have hM_lim : Tendsto M atTop (𝓝 (((1 - (k : ℝ)) / 2) * Real.log (2 * Real.pi))) := by
    have hterm_lim (j : ℕ) (_ : j ∈ Finset.range k) : Tendsto (fun y : ℝ ↦
        y * Real.log (1 + ((j : ℝ) / (k : ℝ)) / y) +
          ((j : ℝ) / (k : ℝ) - 1 / 2) * Real.log (1 + ((j : ℝ) / (k : ℝ)) / y))
        atTop (𝓝 ((j : ℝ) / (k : ℝ))) := by
      have hc : Tendsto (fun y : ℝ ↦ 1 + ((j : ℝ) / (k : ℝ)) / y) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (j : ℝ) / (k : ℝ))).div_atTop tendsto_id)
      have h2 : Tendsto (fun y : ℝ ↦ Real.log (1 + ((j : ℝ) / (k : ℝ)) / y)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hc
      simpa using (Real.tendsto_mul_log_one_add_div_atTop ((j : ℝ) / (k : ℝ))).add
        (h2.const_mul ((j : ℝ) / (k : ℝ) - 1 / 2))
    have htot := (tendsto_const_nhds
      (x := ((1 - (k : ℝ)) / 2) * Real.log (2 * Real.pi) + ((k : ℝ) - 1) / 2)).sub
      (tendsto_sum_finset (Finset.range k) hterm_lim)
    rw [hsum_j] at htot; convert htot using 2; ring
  have hEk_lim : Tendsto (fun y : ℝ ↦ E ((k : ℝ) * y)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (Tendsto.const_mul_atTop hk_pos tendsto_id))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [Real.norm_eq_abs]; exact abs_log_Gamma_sub_stirling_le (mul_pos hk_pos hy)
  have hEj_lim (j : ℕ) (_ : j ∈ Finset.range k) :
      Tendsto (fun y : ℝ ↦ E (y + (j : ℝ) / (k : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [Real.norm_eq_abs]; have hj0 : (0 : ℝ) ≤ (j : ℝ) / (k : ℝ) := by positivity
    exact (abs_log_Gamma_sub_stirling_le (by positivity)).trans
      (show 2 / (y + (j : ℝ) / (k : ℝ)) ≤ 2 / y by gcongr; linarith)
  have hrhs_lim : Tendsto (fun y : ℝ ↦
      M y + E ((k : ℝ) * y) - ∑ j ∈ Finset.range k, E (y + (j : ℝ) / (k : ℝ)))
      atTop (𝓝 (((1 - (k : ℝ)) / 2) * Real.log (2 * Real.pi))) := by
    simpa using (hM_lim.add hEk_lim).sub (tendsto_sum_finset (Finset.range k) hEj_lim)
  refine hrhs_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hy_ne : y ≠ 0 := hy.ne'
  have hGky_pos : 0 < Real.Gamma ((k : ℝ) * y) := Real.Gamma_pos_of_pos (mul_pos hk_pos hy)
  have hrpow_pos : 0 < (k : ℝ) ^ ((k : ℝ) * y - 1 / 2) := Real.rpow_pos_of_pos hk_pos _
  have hprod_pos : 0 < ∏ j ∈ Finset.range k, Real.Gamma (y + (j : ℝ) / (k : ℝ)) :=
    Finset.prod_pos fun _ _ ↦ Real.Gamma_pos_of_pos (by positivity)
  rw [show Real.log (gaussQuotient k y) =
      Real.log (Real.Gamma ((k : ℝ) * y)) - ((k : ℝ) * y - 1 / 2) * Real.log (k : ℝ) -
        ∑ j ∈ Finset.range k, Real.log (Real.Gamma (y + (j : ℝ) / (k : ℝ))) by
    dsimp [gaussQuotient]
    rw [Real.log_div hGky_pos.ne' (mul_pos hrpow_pos hprod_pos).ne',
      Real.log_mul hrpow_pos.ne' hprod_pos.ne', Real.log_rpow hk_pos,
      Real.log_prod fun _ _ ↦ (Real.Gamma_pos_of_pos (by positivity)).ne']; ring]
  have hlog_shift (j : ℕ) : Real.log (y + (j : ℝ) / (k : ℝ)) =
      Real.log y + Real.log (1 + ((j : ℝ) / (k : ℝ)) / y) := by
    rw [show y + (j : ℝ) / (k : ℝ) = y * (1 + ((j : ℝ) / (k : ℝ)) / y) by field_simp [hy_ne],
      Real.log_mul hy_ne (by positivity)]
  dsimp [E, S, M]; simp_rw [Real.log_mul hk_ne hy_ne, hlog_shift, Finset.sum_sub_distrib]
  have hsum_expand : ∑ j ∈ Finset.range k, ((y + (j : ℝ) / (k : ℝ) - 1 / 2) *
      (Real.log y + Real.log (1 + ((j : ℝ) / (k : ℝ)) / y)) -
      (y + (j : ℝ) / (k : ℝ)) + Real.log (2 * Real.pi) / 2) =
      ((k : ℝ) * y - 1 / 2) * Real.log y - ((k : ℝ) * y + ((k : ℝ) - 1) / 2) +
        (k : ℝ) * (Real.log (2 * Real.pi) / 2) + ∑ j ∈ Finset.range k,
          (y * Real.log (1 + ((j : ℝ) / (k : ℝ)) / y) +
            ((j : ℝ) / (k : ℝ) - 1 / 2) * Real.log (1 + ((j : ℝ) / (k : ℝ)) / y)) := by
    have hsplit (j : ℕ) : (y + (j : ℝ) / (k : ℝ) - 1 / 2) *
        (Real.log y + Real.log (1 + ((j : ℝ) / (k : ℝ)) / y)) -
        (y + (j : ℝ) / (k : ℝ)) + Real.log (2 * Real.pi) / 2 =
        ((y - 1 / 2) * Real.log y - y + Real.log (2 * Real.pi) / 2) +
          ((j : ℝ) / (k : ℝ)) * (Real.log y - 1) + (y * Real.log (1 + ((j : ℝ) / (k : ℝ)) / y) +
            ((j : ℝ) / (k : ℝ) - 1 / 2) * Real.log (1 + ((j : ℝ) / (k : ℝ)) / y)) := by ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.sum_mul, hsum_j]; ring
  rw [hsum_expand]; ring

/-- **Gauss's multiplication formula on `(0, ∞)`**: for every integer `k ≥ 1` and every `x > 0`,
`Γ(k * x) = (2 * π) ^ ((1 - k) / 2) * k ^ (k * x - 1 / 2) * ∏ j ∈ range k, Γ(x + j / k)`. -/
theorem Gamma_nat_mul_eq_prod_of_pos {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    Real.Gamma ((k : ℝ) * x) =
      (2 * Real.pi) ^ ((1 - (k : ℝ)) / 2) * (k : ℝ) ^ ((k : ℝ) * x - 1 / 2) *
        ∏ j ∈ Finset.range k, Real.Gamma (x + (j : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hseq_lim : Tendsto (fun n : ℕ ↦ Real.log (gaussQuotient k (x + (n : ℝ))))
      atTop (𝓝 (((1 - (k : ℝ)) / 2) * Real.log (2 * Real.pi))) :=
    (tendsto_log_gaussQuotient_atTop hk).comp
      (tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop)
  have hseq_const : (fun n : ℕ ↦ Real.log (gaussQuotient k (x + (n : ℝ)))) =
      fun _ : ℕ ↦ Real.log (gaussQuotient k x) := funext fun n ↦ by rw [gaussQuotient_add_nat hk hx]
  rw [hseq_const] at hseq_lim
  have hQ_eq : gaussQuotient k x = (2 * Real.pi) ^ ((1 - (k : ℝ)) / 2) := by
    have h1 := congrArg Real.exp (tendsto_nhds_unique tendsto_const_nhds hseq_lim)
    rwa [Real.exp_log (gaussQuotient_pos hk hx), mul_comm,
      ← Real.rpow_def_of_pos (by positivity)] at h1
  have hden_ne : (k : ℝ) ^ ((k : ℝ) * x - 1 / 2) *
      ∏ j ∈ Finset.range k, Real.Gamma (x + (j : ℝ) / (k : ℝ)) ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos hk_pos _)
      (Finset.prod_pos fun _ _ ↦ Real.Gamma_pos_of_pos (by positivity))).ne'
  dsimp [gaussQuotient] at hQ_eq; rw [div_eq_iff hden_ne] at hQ_eq; linear_combination hQ_eq

end Real

namespace Complex

/-- **Entire reciprocal Gauss multiplication formula**: for every integer `k ≥ 1` and every
`w : ℂ` (including at all nonpositive integer poles),
`(Γ(k * w))⁻¹ = (2 * π) ^ ((k - 1) / 2) * k ^ (1 / 2 - k * w) * ∏ j ∈ range k, (Γ(w + j / k))⁻¹`. -/
theorem inv_Gamma_nat_mul_eq_prod {k : ℕ} (hk : 1 ≤ k) (w : ℂ) :
    (Complex.Gamma ((k : ℂ) * w))⁻¹ =
      ((2 * Real.pi : ℝ) : ℂ) ^ (((k : ℤ) - 1 : ℂ) / 2) *
        ((k : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (k : ℂ) * w) *
        ∏ j ∈ Finset.range k, (Complex.Gamma (w + (j : ℂ) / (k : ℂ)))⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_c_ne : ((k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
  let L : ℂ → ℂ := fun z ↦ (Complex.Gamma ((k : ℂ) * z))⁻¹
  let R : ℂ → ℂ := fun z ↦
    ((2 * Real.pi : ℝ) : ℂ) ^ (((k : ℤ) - 1 : ℂ) / 2) *
      ((k : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (k : ℂ) * z) *
      ∏ j ∈ Finset.range k, (Complex.Gamma (z + (j : ℂ) / (k : ℂ)))⁻¹
  have hinv_diff : Differentiable ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) := by
    simpa only [one_div] using Complex.differentiable_one_div_Gamma
  have hcpow_diff : Differentiable ℂ (fun z : ℂ ↦ ((k : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (k : ℂ) * z)) := by
    have heq : (fun z : ℂ ↦ ((k : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (k : ℂ) * z)) =
        fun z : ℂ ↦ Complex.exp (Complex.log ((k : ℝ) : ℂ) * ((1 / 2 : ℂ) - (k : ℂ) * z)) :=
      funext fun _ ↦ Complex.cpow_def_of_ne_zero hk_c_ne _
    rw [heq]; fun_prop
  have hprod_diff : ∀ m : ℕ, Differentiable ℂ
      (fun z : ℂ ↦ ∏ j ∈ Finset.range m, (Complex.Gamma (z + (j : ℂ) / (k : ℂ)))⁻¹) := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      simp_rw [Finset.prod_range_succ]
      exact ihm.mul (hinv_diff.comp (differentiable_id.add (differentiable_const _)))
  have hL_ana : AnalyticOnNhd ℂ L Set.univ := analyticOnNhd_univ_iff_differentiable.mpr
    (hinv_diff.comp ((differentiable_const (k : ℂ)).mul differentiable_id))
  have hR_ana : AnalyticOnNhd ℂ R Set.univ := analyticOnNhd_univ_iff_differentiable.mpr
    (((differentiable_const _).mul hcpow_diff).mul (hprod_diff k))
  have hreal_eq (x : ℝ) (hx : 0 < x) : L (x : ℂ) = R (x : ℂ) := by
    have hpos := congrArg Inv.inv (Real.Gamma_nat_mul_eq_prod_of_pos hk hx)
    rw [mul_inv, mul_inv, ← Real.rpow_neg (by positivity), ← Real.rpow_neg hk_pos.le,
      ← Finset.prod_inv_distrib] at hpos
    have hcast := congrArg (Complex.ofReal : ℝ → ℂ) hpos
    rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Complex.ofReal_cpow hk_pos.le, Complex.ofReal_prod] at hcast
    simp only [Complex.ofReal_inv, ← Complex.Gamma_ofReal] at hcast
    rw [show Complex.Gamma ((((k : ℝ) * x : ℝ) : ℂ)) = Complex.Gamma ((k : ℂ) * (x : ℂ)) by
          congr 1; push_cast; rfl,
      show ((2 * Real.pi : ℝ) : ℂ) ^ ((-((1 - (k : ℝ)) / 2) : ℝ) : ℂ) =
          ((2 * Real.pi : ℝ) : ℂ) ^ (((k : ℤ) - 1 : ℂ) / 2) by congr 1; push_cast; ring,
      show ((k : ℝ) : ℂ) ^ ((-((k : ℝ) * x - 1 / 2) : ℝ) : ℂ) =
          ((k : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (k : ℂ) * (x : ℂ)) by congr 1; push_cast; ring,
      show (∏ j ∈ Finset.range k, (Complex.Gamma (((x + (j : ℝ) / (k : ℝ) : ℝ) : ℂ)))⁻¹) =
          ∏ j ∈ Finset.range k, (Complex.Gamma ((x : ℂ) + (j : ℂ) / (k : ℂ)))⁻¹ from
        Finset.prod_congr rfl fun j _ ↦ by congr 2; push_cast; rfl] at hcast
    exact hcast
  let seq : ℕ → ℂ := fun m ↦ ((1 + 1 / ((m : ℝ) + 1) : ℝ) : ℂ)
  have hseq_tendsto : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, Eventually.of_forall fun m ↦ ?_⟩
    · have hr : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
      simpa [Function.comp_def, seq] using (Complex.continuous_ofReal.tendsto 1).comp hr
    · rw [Set.mem_compl_singleton_iff]; intro h1
      linarith [Complex.ofReal_inj.mp h1, show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), L z = R z := fun hnot ↦ by
    obtain ⟨m, hm⟩ := (hseq_tendsto.eventually hnot).exists; exact hm (hreal_eq _ (by positivity))
  exact hL_ana.eqOn_of_preconnected_of_frequently_eq hR_ana isPreconnected_univ
    (Set.mem_univ (1 : ℂ)) hfreq (Set.mem_univ w)

/-- **Euclidean pole-lattice equivalence**: for `k ≥ 1` and `w : ℂ`, `k * w` avoids all
nonpositive integers `-ℕ` if and only if each shifted division argument `w + j / k` (`0 ≤ j < k`)
avoids `-ℕ`. -/
theorem mul_ne_neg_nat_iff_forall_add_div_ne_neg_nat {k : ℕ} (hk : 1 ≤ k) (w : ℂ) :
    (∀ n : ℕ, (k : ℂ) * w ≠ -(n : ℂ)) ↔
      (∀ j ∈ Finset.range k, ∀ m : ℕ, w + (j : ℂ) / (k : ℂ) ≠ -(m : ℂ)) := by
  have hk_pos : 0 < k := by omega
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  refine ⟨fun hw j _ m hjm ↦ hw (k * m + j) ?_, fun hj n hkn ↦ ?_⟩
  · have hmul := congrArg ((k : ℂ) * ·) hjm
    rw [mul_add, mul_div_cancel₀ _ hk_ne] at hmul; push_cast; linear_combination hmul
  · have hdiv_c : (k : ℂ) * ((n / k : ℕ) : ℂ) + ((n % k : ℕ) : ℂ) = (n : ℂ) := by
      exact_mod_cast Nat.div_add_mod n k
    refine hj (n % k) (Finset.mem_range.mpr (Nat.mod_lt n hk_pos)) (n / k)
      (mul_left_cancel₀ hk_ne ?_)
    rw [mul_add, mul_div_cancel₀ _ hk_ne]; linear_combination hkn + hdiv_c

/-- **Complex Gauss multiplication formula away from poles**: for `k ≥ 1` and `w : ℂ` with
`∀ n : ℕ, k * w ≠ -n`,
`Γ(k * w) = (2 * π) ^ ((1 - k) / 2) * k ^ (k * w - 1 / 2) * ∏ j ∈ range k, Γ(w + j / k)`. -/
theorem Gamma_nat_mul_eq_prod {k : ℕ} (hk : 1 ≤ k) {w : ℂ}
    (hw : ∀ n : ℕ, (k : ℂ) * w ≠ -(n : ℂ)) :
    Complex.Gamma ((k : ℂ) * w) =
      ((2 * Real.pi : ℝ) : ℂ) ^ ((1 - (k : ℤ) : ℂ) / 2) *
        ((k : ℝ) : ℂ) ^ ((k : ℂ) * w - 1 / 2) *
        ∏ j ∈ Finset.range k, Complex.Gamma (w + (j : ℂ) / (k : ℂ)) := by
  have hw_shifts := (mul_ne_neg_nat_iff_forall_add_div_ne_neg_nat hk w).mp hw
  have hGkw_ne : Complex.Gamma ((k : ℂ) * w) ≠ 0 := Complex.Gamma_ne_zero hw
  have hprod_ne : ∏ j ∈ Finset.range k, Complex.Gamma (w + (j : ℂ) / (k : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ Complex.Gamma_ne_zero (hw_shifts j hj)
  have hinv := inv_Gamma_nat_mul_eq_prod hk w
  rw [Finset.prod_inv_distrib] at hinv
  have h1 : (((2 * Real.pi : ℝ) : ℂ) ^ (((k : ℤ) - 1 : ℂ) / 2)) *
      (((2 * Real.pi : ℝ) : ℂ) ^ ((1 - (k : ℤ) : ℂ) / 2)) = 1 := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by positivity)),
      show (((k : ℤ) - 1 : ℂ) / 2) + ((1 - (k : ℤ) : ℂ) / 2) = 0 by push_cast; ring,
      Complex.cpow_zero]
  have h2 : (((k : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (k : ℂ) * w)) *
      (((k : ℝ) : ℂ) ^ ((k : ℂ) * w - 1 / 2)) = 1 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hk_pos.ne'),
      show ((1 / 2 : ℂ) - (k : ℂ) * w) + ((k : ℂ) * w - 1 / 2) = 0 by ring, Complex.cpow_zero]
  have h3 := inv_mul_cancel₀ hprod_ne
  apply mul_left_cancel₀ (inv_ne_zero hGkw_ne)
  rw [inv_mul_cancel₀ hGkw_ne, hinv]
  linear_combination -(((2 * Real.pi : ℝ) : ℂ) ^ (((k : ℤ) - 1 : ℂ) / 2) *
      ((2 * Real.pi : ℝ) : ℂ) ^ ((1 - (k : ℤ) : ℂ) / 2)) *
      (((k : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (k : ℂ) * w) *
      ((k : ℝ) : ℂ) ^ ((k : ℂ) * w - 1 / 2)) * h3 -
    (((k : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (k : ℂ) * w) *
      ((k : ℝ) : ℂ) ^ ((k : ℂ) * w - 1 / 2)) * h1 - h2

end Complex

namespace Real

/-- **Real Gauss multiplication formula away from poles**: for `k ≥ 1` and `x : ℝ` with
`∀ n : ℕ, k * x ≠ -n`,
`Γ(k * x) = (2 * π) ^ ((1 - k) / 2) * k ^ (k * x - 1 / 2) * ∏ j ∈ range k, Γ(x + j / k)`. -/
theorem Gamma_nat_mul_eq_prod {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : ∀ n : ℕ, (k : ℝ) * x ≠ -(n : ℝ)) :
    Real.Gamma ((k : ℝ) * x) =
      (2 * Real.pi) ^ ((1 - (k : ℝ)) / 2) * (k : ℝ) ^ ((k : ℝ) * x - 1 / 2) *
        ∏ j ∈ Finset.range k, Real.Gamma (x + (j : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hc := Complex.Gamma_nat_mul_eq_prod hk (w := (x : ℂ)) fun n hn ↦ hx n (by exact_mod_cast hn)
  simp only [Complex.ofReal_natCast] at hc
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    Complex.ofReal_cpow hk_pos.le, Complex.ofReal_prod]
  simp only [← Complex.Gamma_ofReal, Complex.ofReal_natCast]
  rw [show Complex.Gamma ((((k : ℝ) * x : ℝ) : ℂ)) = Complex.Gamma ((k : ℂ) * (x : ℂ)) by
        congr 1; push_cast; rfl,
    show ((2 * Real.pi : ℝ) : ℂ) ^ ((((1 - (k : ℝ)) / 2 : ℝ) : ℂ)) =
        ((2 * Real.pi : ℝ) : ℂ) ^ ((1 - (k : ℤ) : ℂ) / 2) by congr 1; push_cast; ring,
    show (k : ℂ) ^ ((((k : ℝ) * x - 1 / 2 : ℝ) : ℂ)) =
        (k : ℂ) ^ ((k : ℂ) * (x : ℂ) - 1 / 2) by congr 1; push_cast; ring,
    show (∏ j ∈ Finset.range k, Complex.Gamma (((x + (j : ℝ) / (k : ℝ) : ℝ) : ℂ))) =
        ∏ j ∈ Finset.range k, Complex.Gamma ((x : ℂ) + (j : ℂ) / (k : ℂ)) from
      Finset.prod_congr rfl fun j _ ↦ by congr 1; push_cast; rfl, hc]

/-- **Division-point Gamma product**: for every integer `k ≥ 1`,
`∏ j ∈ Finset.Ico 1 k, Γ(j / k) = (2 * π) ^ ((k - 1) / 2) * k ^ (-1 / 2)`. -/
theorem prod_Ico_one_Gamma_div {k : ℕ} (hk : 1 ≤ k) :
    (∏ j ∈ Finset.Ico 1 k, Real.Gamma ((j : ℝ) / (k : ℝ))) =
      (2 * Real.pi) ^ (((k : ℝ) - 1) / 2) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hgauss := Gamma_nat_mul_eq_prod_of_pos hk (inv_pos.mpr hk_pos)
  rw [mul_inv_cancel₀ hk_ne, Real.Gamma_one] at hgauss
  have hprod_eq : ∏ j ∈ Finset.range k, Real.Gamma ((k : ℝ)⁻¹ + (j : ℝ) / (k : ℝ)) =
      ∏ m ∈ Finset.Ico 1 k, Real.Gamma ((m : ℝ) / (k : ℝ)) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm 1 d, Finset.prod_range_succ,
      show ((d + 1 : ℕ) : ℝ)⁻¹ + (d : ℝ) / ((d + 1 : ℕ) : ℝ) = 1 by push_cast; field_simp; ring,
      Real.Gamma_one, mul_one]
    have hIco : Finset.Ico 1 (d + 1) = (Finset.range d).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun hm ↦ ⟨m - 1, by omega, by omega⟩, by rintro ⟨j, hj, rfl⟩; omega⟩
    rw [hIco, Finset.prod_map]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1; simp only [Function.Embedding.coeFn_mk]; push_cast; field_simp [hk_ne]; ring
  rw [hprod_eq, show (1 - (k : ℝ)) / 2 = -(((k : ℝ) - 1) / 2) by ring,
    show ((1 : ℝ) - 1 / 2) = -(-(1 / 2 : ℝ)) by ring,
    Real.rpow_neg (by positivity), Real.rpow_neg hk_pos.le] at hgauss
  have ha : (2 * Real.pi) ^ (((k : ℝ) - 1) / 2) ≠ 0 := by positivity
  have hb : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 := by positivity
  field_simp [ha, hb] at hgauss; linear_combination -hgauss

end Real

end GaussMultiplication

/-! ### Meromorphic Pole-Dominance Criterion for Finite Shifted Gamma Quotients -/

section PoleDominance

attribute [local instance 10] Classical.propDecidable

namespace Real

/-- Shift-dominance relation on finite real tuples: `u : Fin m → ℝ` shift-dominates `v : Fin n → ℝ`
if there exists an injection `σ : Fin m ↪ Fin n` with `u i - v (σ i) ∈ ℕ` for every `i`. -/
def GammaShiftDominates {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) : Prop :=
  ∃ σ : Fin m ↪ Fin n, ∀ i : Fin m, ∃ k : ℕ, u i - v (σ i) = (k : ℝ)

/-- Definitional expansion of `Real.GammaShiftDominates`. -/
theorem gammaShiftDominates_def {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    GammaShiftDominates u v ↔ ∃ σ : Fin m ↪ Fin n, ∀ i : Fin m, ∃ k : ℕ, u i - v (σ i) = (k : ℝ) :=
  Iff.rfl

end Real

namespace Complex

/-- Shift-dominance relation on finite complex tuples: `u : Fin m → ℂ` shift-dominates
`v : Fin n → ℂ` if there exists `σ : Fin m ↪ Fin n` with `u i - v (σ i) ∈ ℕ` for every `i`. -/
def GammaShiftDominates {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) : Prop :=
  ∃ σ : Fin m ↪ Fin n, ∀ i : Fin m, ∃ k : ℕ, u i - v (σ i) = (k : ℂ)

/-- Definitional expansion of `Complex.GammaShiftDominates`. -/
theorem gammaShiftDominates_def {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) :
    GammaShiftDominates u v ↔ ∃ σ : Fin m ↪ Fin n, ∀ i : Fin m, ∃ k : ℕ, u i - v (σ i) = (k : ℂ) :=
  Iff.rfl

/-- Compatibility of `GammaShiftDominates` with the inclusion `ℝ ↪ ℂ`. -/
@[simp, grind =]
theorem gammaShiftDominates_ofReal_iff {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    Complex.GammaShiftDominates (Complex.ofReal ∘ u) (Complex.ofReal ∘ v) ↔
      Real.GammaShiftDominates u v := by
  simp only [gammaShiftDominates_def, Real.gammaShiftDominates_def, Function.comp_apply]
  refine exists_congr fun _ ↦ forall_congr' fun _ ↦ exists_congr fun _ ↦ ?_
  exact_mod_cast Iff.rfl

/-- If `u : Fin m → ℂ` shift-dominates `v : Fin n → ℂ`, then `m ≤ n`. -/
theorem GammaShiftDominates.card_le {m n : ℕ} {u : Fin m → ℂ} {v : Fin n → ℂ}
    (h : GammaShiftDominates u v) : m ≤ n := by
  obtain ⟨σ, _⟩ := h; simpa using Fintype.card_le_of_embedding σ

/-- Reflexivity of `Complex.GammaShiftDominates`. -/
@[refl]
theorem GammaShiftDominates.refl {m : ℕ} (u : Fin m → ℂ) : GammaShiftDominates u u :=
  ⟨Function.Embedding.refl _, fun _ ↦ ⟨0, by simp⟩⟩

/-- Transitivity of `Complex.GammaShiftDominates`. -/
theorem GammaShiftDominates.trans {l m n : ℕ} {u : Fin l → ℂ} {v : Fin m → ℂ} {y : Fin n → ℂ}
    (huv : GammaShiftDominates u v) (hvy : GammaShiftDominates v y) :
    GammaShiftDominates u y := by
  obtain ⟨σ₁, h₁⟩ := huv; obtain ⟨σ₂, h₂⟩ := hvy; refine ⟨σ₁.trans σ₂, fun i ↦ ?_⟩
  obtain ⟨k₁, hk₁⟩ := h₁ i; obtain ⟨k₂, hk₂⟩ := h₂ (σ₁ i); refine ⟨k₁ + k₂, ?_⟩
  simp only [Function.Embedding.trans_apply, Nat.cast_add]; linear_combination hk₁ + hk₂

/-- Uniform complex translation invariance of `Complex.GammaShiftDominates`. -/
@[simp]
theorem gammaShiftDominates_add_const_iff {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) (c : ℂ) :
    GammaShiftDominates (fun i ↦ u i + c) (fun j ↦ v j + c) ↔ GammaShiftDominates u v := by
  simp only [gammaShiftDominates_def, add_sub_add_right_eq_sub]

private lemma meromorphicAt_Gamma_add (c w₀ : ℂ) :
    MeromorphicAt (fun w : ℂ ↦ Complex.Gamma (w + c)) w₀ :=
  ((MeromorphicNFOn.Gamma (Set.mem_univ (w₀ + c))).comp_analyticAt
    (g := fun w : ℂ ↦ w + c) (by fun_prop)).meromorphicAt

private lemma meromorphicOrderAt_Gamma_add (c w₀ : ℂ) :
    meromorphicOrderAt (fun w : ℂ ↦ Complex.Gamma (w + c)) w₀ =
      (((if ∃ k : ℕ, w₀ + c = -(k : ℂ) then -1 else 0 : ℤ)) : WithTop ℤ) := by
  have hcomp : meromorphicOrderAt (Complex.Gamma ∘ fun w : ℂ ↦ w + c) w₀ =
      meromorphicOrderAt Complex.Gamma (w₀ + c) :=
    meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop)
      (by rw [((hasDerivAt_id' w₀).add_const c).deriv]; exact one_ne_zero)
  change meromorphicOrderAt (Complex.Gamma ∘ fun w : ℂ ↦ w + c) w₀ = _; rw [hcomp]
  by_cases hp : ∃ k : ℕ, w₀ + c = -(k : ℂ)
  · simp only [hp, ↓reduceIte]; obtain ⟨k, hk⟩ := hp
    rw [hk, Complex.meromorphicOrderAt_Gamma_neg_nat]; rfl
  · simp only [hp, ↓reduceIte, WithTop.coe_zero]
    exact Complex.meromorphicOrderAt_Gamma_of_ne_neg_nat (not_exists.mp hp)

/-- **Meromorphicity of finite shifted Gamma quotients**: for any finite parameter tuples
`u : Fin m → ℂ` and `v : Fin n → ℂ`, `w ↦ (∏ i, Γ(w + u i)) / (∏ j, Γ(w + v j))` is meromorphic
on `Set.univ`. -/
theorem meromorphicOn_gammaQuotient {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) :
    MeromorphicOn (fun w : ℂ ↦
      (∏ i : Fin m, Complex.Gamma (w + u i)) / (∏ j : Fin n, Complex.Gamma (w + v j))) Set.univ :=
  fun w₀ _ ↦ (MeromorphicAt.fun_prod fun i _ ↦ meromorphicAt_Gamma_add (u i) w₀).div
    (MeromorphicAt.fun_prod fun j _ ↦ meromorphicAt_Gamma_add (v j) w₀)

/-- **Exact meromorphic order of a finite shifted Gamma quotient**: at any `w₀ : ℂ`, the
meromorphic order of `w ↦ (∏ i, Γ(w + u i)) / (∏ j, Γ(w + v j))` equals the number of denominator
pole indices `{j | ∃ k : ℕ, w₀ + v j = -k}` minus the number of numerator pole indices
`{i | ∃ k : ℕ, w₀ + u i = -k}`. -/
theorem meromorphicOrderAt_gammaQuotient {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) (w₀ : ℂ) :
    meromorphicOrderAt
        (fun w : ℂ ↦
          (∏ i : Fin m, Complex.Gamma (w + u i)) / (∏ j : Fin n, Complex.Gamma (w + v j)))
        w₀ =
      (((Finset.univ.filter fun j : Fin n ↦ ∃ k : ℕ, w₀ + v j = -(k : ℂ)).card : ℤ) -
        ((Finset.univ.filter fun i : Fin m ↦ ∃ k : ℕ, w₀ + u i = -(k : ℂ)).card : ℤ) : ℤ) := by
  have hnum : MeromorphicAt (fun w : ℂ ↦ ∏ i : Fin m, Complex.Gamma (w + u i)) w₀ :=
    MeromorphicAt.fun_prod fun i _ ↦ meromorphicAt_Gamma_add (u i) w₀
  have hden : MeromorphicAt (fun w : ℂ ↦ ∏ j : Fin n, Complex.Gamma (w + v j)) w₀ :=
    MeromorphicAt.fun_prod fun j _ ↦ meromorphicAt_Gamma_add (v j) w₀
  change meromorphicOrderAt
    ((fun w : ℂ ↦ ∏ i : Fin m, Complex.Gamma (w + u i)) /
      (fun w : ℂ ↦ ∏ j : Fin n, Complex.Gamma (w + v j))) w₀ = _
  rw [meromorphicOrderAt_div hnum hden,
    meromorphicOrderAt_fun_prod (fun i _ ↦ meromorphicAt_Gamma_add (u i) w₀),
    meromorphicOrderAt_fun_prod (fun j _ ↦ meromorphicAt_Gamma_add (v j) w₀)]
  simp_rw [meromorphicOrderAt_Gamma_add]
  rw [← WithTop.coe_sum, ← WithTop.coe_sum, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
  congr 1
  have hsum_neg : ∀ {r : ℕ} (P : Fin r → Prop),
      (∑ x : Fin r, if P x then (-1 : ℤ) else 0) = -((Finset.univ.filter P).card : ℤ) :=
    fun P ↦ by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]; ring
  rw [hsum_neg, hsum_neg]; ring

private lemma card_filter_univ_eq_succAbove {r : ℕ} (p : Fin (r + 1)) (P : Fin (r + 1) → Prop) :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun x : Fin r ↦ P (p.succAbove x)).card + if P p then 1 else 0 := by
  let emb : Fin r ↪ Fin (r + 1) := ⟨p.succAbove, Fin.succAbove_right_injective⟩
  have huniv : (Finset.univ : Finset (Fin (r + 1))) = insert p (Finset.univ.map emb) := by
    ext y
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
      true_and, true_iff, emb]
    exact if hy : y = p then Or.inl hy else Or.inr (Fin.exists_succAbove_eq hy)
  have hnotMem : p ∉ (Finset.univ.map emb).filter P := by simp [emb, Fin.succAbove_ne]
  rw [huniv, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.card_insert_of_notMem hnotMem, Finset.filter_map, Finset.card_map]; rfl
  · rw [Finset.filter_map, Finset.card_map, add_zero]; rfl

private lemma gammaShiftDominates_iff_forall_card_le {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) :
    GammaShiftDominates u v ↔ ∀ w₀ : ℂ,
      (Finset.univ.filter fun i : Fin m ↦ ∃ k : ℕ, w₀ + u i = -(k : ℂ)).card ≤
        (Finset.univ.filter fun j : Fin n ↦ ∃ k : ℕ, w₀ + v j = -(k : ℂ)).card := by
  constructor
  · rintro ⟨σ, hσ⟩ w₀
    refine Finset.card_le_card_of_injOn (f := σ)
      (s := Finset.univ.filter fun i : Fin m ↦ ∃ k : ℕ, w₀ + u i = -(k : ℂ))
      (t := Finset.univ.filter fun j : Fin n ↦ ∃ k : ℕ, w₀ + v j = -(k : ℂ))
      (fun i hi ↦ ?_) fun _ _ _ _ h ↦ σ.injective h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨r, hr⟩ := hi; obtain ⟨k, hk⟩ := hσ i
    exact ⟨r + k, by push_cast; linear_combination hr - hk⟩
  · induction m generalizing n with
    | zero => exact fun _ ↦ ⟨Function.Embedding.ofIsEmpty, fun i ↦ i.elim0⟩
    | succ m ih =>
      intro hcount
      obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (m + 1)))
        (fun i ↦ (u i).re) Finset.univ_nonempty
      have hi₀_mem : i₀ ∈ Finset.univ.filter
          (fun i : Fin (m + 1) ↦ ∃ k : ℕ, -u i₀ + u i = -(k : ℂ)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨0, by simp⟩
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp
        (lt_of_lt_of_le (Finset.card_pos.mpr ⟨i₀, hi₀_mem⟩) (hcount (-u i₀)))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀
      obtain ⟨k₀, hk₀_neg⟩ := hj₀
      have hk₀ : u i₀ - v j₀ = (k₀ : ℂ) := by linear_combination -hk₀_neg
      cases n with
      | zero => exact j₀.elim0
      | succ n' =>
        let u' : Fin m → ℂ := fun i ↦ u (i₀.succAbove i)
        let v' : Fin n' → ℂ := fun j ↦ v (j₀.succAbove j)
        have hcount' (w₀ : ℂ) :
            (Finset.univ.filter fun i : Fin m ↦ ∃ k : ℕ, w₀ + u' i = -(k : ℂ)).card ≤
              (Finset.univ.filter fun j : Fin n' ↦ ∃ k : ℕ, w₀ + v' j = -(k : ℂ)).card := by
          have hcw := hcount w₀
          rw [card_filter_univ_eq_succAbove i₀, card_filter_univ_eq_succAbove j₀] at hcw
          by_cases hi₀ : ∃ r : ℕ, w₀ + u i₀ = -(r : ℂ)
          · have hj₀' : ∃ s : ℕ, w₀ + v j₀ = -(s : ℂ) :=
              let ⟨r, hr⟩ := hi₀; ⟨r + k₀, by push_cast; linear_combination hr - hk₀⟩
            simp only [hi₀, hj₀', ↓reduceIte] at hcw; dsimp [u', v']; omega
          · by_cases hj₀' : ∃ s : ℕ, w₀ + v j₀ = -(s : ℂ)
            · obtain ⟨s, hs⟩ := hj₀'
              have hlt : s < k₀ := by
                by_contra hge; apply hi₀ ⟨s - k₀, by
                  rw [Nat.cast_sub (Nat.le_of_not_lt hge)]; linear_combination hs + hk₀⟩
              have hre_pos : 0 < w₀.re + (u i₀).re := by
                have hre := congrArg Complex.re (show w₀ + u i₀ = (k₀ : ℂ) - (s : ℂ) by
                  linear_combination hs + hk₀)
                simp only [add_re, sub_re, natCast_re] at hre
                linarith [show (s : ℝ) < (k₀ : ℝ) by exact_mod_cast hlt]
              have hempty : (Finset.univ.filter
                  fun i : Fin m ↦ ∃ k : ℕ, w₀ + u' i = -(k : ℂ)) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro i _ ⟨t, ht⟩
                have hre := congrArg Complex.re ht
                simp only [u', add_re, neg_re, natCast_re] at hre
                linarith [hmin (i₀.succAbove i) (Finset.mem_univ _), Nat.cast_nonneg (α := ℝ) t]
              rw [hempty, Finset.card_empty]; exact Nat.zero_le _
            · simp only [hi₀, hj₀', ↓reduceIte, add_zero] at hcw; exact hcw
        obtain ⟨σ', hσ'⟩ := ih u' v' hcount'
        refine ⟨(finSuccEquiv' i₀).toEmbedding.trans
          (σ'.optionMap.trans (finSuccEquiv' j₀).symm.toEmbedding), fun i ↦ ?_⟩
        refine Fin.succAboveCases i₀ ?_ ?_ i
        · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, finSuccEquiv'_at,
            Function.Embedding.optionMap_apply, Option.map_none, finSuccEquiv'_symm_none]
          exact ⟨k₀, hk₀⟩
        · intro a
          simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
            finSuccEquiv'_succAbove, Function.Embedding.optionMap_apply, Option.map_some,
            finSuccEquiv'_symm_some]
          exact hσ' a

/-- **Meromorphic order pole-dominance characterization**: the finite shifted Gamma quotient
`w ↦ (∏ i, Γ(w + u i)) / (∏ j, Γ(w + v j))` has nonnegative meromorphic order at every `w₀ : ℂ`
if and only if `Complex.GammaShiftDominates u v`. -/
theorem forall_meromorphicOrderAt_gammaQuotient_nonneg_iff {m n : ℕ}
    (u : Fin m → ℂ) (v : Fin n → ℂ) :
    (∀ w₀ : ℂ, 0 ≤ meromorphicOrderAt
        (fun w : ℂ ↦
          (∏ i : Fin m, Complex.Gamma (w + u i)) / (∏ j : Fin n, Complex.Gamma (w + v j)))
        w₀) ↔ Complex.GammaShiftDominates u v := by
  rw [gammaShiftDominates_iff_forall_card_le]; refine forall_congr' fun w₀ ↦ ?_
  rw [meromorphicOrderAt_gammaQuotient, ← WithTop.coe_zero, WithTop.coe_le_coe]; omega

/-- **Main pole-dominance criterion for entire meromorphic normal form**: the conversion to
meromorphic normal form on `Set.univ` of `w ↦ (∏ i, Γ(w + u i)) / (∏ j, Γ(w + v j))` is entire
(`AnalyticOnNhd ℂ ... Set.univ`) if and only if `Complex.GammaShiftDominates u v`. -/
theorem analyticOnNhd_toMeromorphicNFOn_gammaQuotient_iff {m n : ℕ}
    (u : Fin m → ℂ) (v : Fin n → ℂ) :
    AnalyticOnNhd ℂ (toMeromorphicNFOn
        (fun w : ℂ ↦
          (∏ i : Fin m, Complex.Gamma (w + u i)) / (∏ j : Fin n, Complex.Gamma (w + v j)))
        Set.univ) Set.univ ↔ Complex.GammaShiftDominates u v := by
  let F : ℂ → ℂ := fun w ↦
    (∏ i : Fin m, Complex.Gamma (w + u i)) / (∏ j : Fin n, Complex.Gamma (w + v j))
  have hF : MeromorphicOn F Set.univ := meromorphicOn_gammaQuotient u v
  rw [← forall_meromorphicOrderAt_gammaQuotient_nonneg_iff]
  change AnalyticOnNhd ℂ (toMeromorphicNFOn F Set.univ) Set.univ ↔
    ∀ w₀ : ℂ, 0 ≤ meromorphicOrderAt F w₀
  refine ⟨fun hana w₀ ↦ ?_, fun hord w₀ hw₀ ↦ ?_⟩
  · rw [← meromorphicOrderAt_toMeromorphicNFOn hF (Set.mem_univ w₀)]
    exact (hana w₀ (Set.mem_univ w₀)).meromorphicOrderAt_nonneg
  · have hnf := meromorphicNFOn_toMeromorphicNFOn F Set.univ hw₀
    rw [← hnf.meromorphicOrderAt_nonneg_iff_analyticAt, meromorphicOrderAt_toMeromorphicNFOn hF hw₀]
    exact hord w₀

end Complex

end PoleDominance

/-! ### Specializations and Benchmark Witnesses -/

section Benchmarks

namespace Real

/-- **Legendre duplication formula (`k = 2`)** recovered directly as the `k = 2` specialization of
`Real.Gamma_nat_mul_eq_prod`: for every `x : ℝ` with `∀ n : ℕ, 2 * x ≠ -n`,
`Γ(2 * x) = (√π)⁻¹ * 2 ^ (2 * x - 1) * (Γ(x) * Γ(x + 1 / 2))`. -/
theorem Gamma_two_mul_eq_mul_Gamma_add_half {x : ℝ} (hx : ∀ n : ℕ, 2 * x ≠ -(n : ℝ)) :
    Real.Gamma (2 * x) =
      (Real.sqrt Real.pi)⁻¹ * (2 : ℝ) ^ (2 * x - 1) * (Real.Gamma x * Real.Gamma (x + 1 / 2)) := by
  have h := Gamma_nat_mul_eq_prod (k := 2) (by decide) (x := x) (by simpa using hx)
  simp only [Nat.cast_ofNat, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    Nat.cast_zero, zero_div, add_zero, Nat.cast_one] at h
  have h2pi : (2 * Real.pi) ^ ((1 - (2 : ℝ)) / 2) =
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt Real.pi)⁻¹ := by
    rw [show (1 - (2 : ℝ)) / 2 = -(1 / 2 : ℝ) by ring,
      Real.mul_rpow zero_le_two Real.pi_pos.le, Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  have h2pow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (2 * x - 1 / 2) = (2 : ℝ) ^ (2 * x - 1) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  rw [h, h2pi, ← h2pow]; ring

/-- **Triplication benchmark (`k = 3`)**: `Γ(1 / 3) * Γ(2 / 3) = 2 * π / √3`. -/
theorem prod_Ico_one_Gamma_div_three :
    Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
  have h := prod_Ico_one_Gamma_div (k := 3) (by decide)
  rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.prod_pair (by decide)] at h
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  rw [h, show ((3 : ℝ) - 1) / 2 = (1 : ℝ) by ring, Real.rpow_one,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_eq_rpow, div_eq_mul_inv]

end Real

namespace Complex

/-- **Positive permuted-dominance witness**: `u = (1, 2)` shift-dominates `v = (2, 0)` via the
transposition `Equiv.swap 0 1` (even though `u 0 - v 0 = -1 ∉ ℕ`). -/
theorem gammaShiftDominates_swap_pair :
    Complex.GammaShiftDominates (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 2)
      (fun j : Fin 2 ↦ if j = 0 then (2 : ℂ) else 0) := by
  refine ⟨(Equiv.swap (0 : Fin 2) 1).toEmbedding, fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

/-- **Entire normal-form witness**: for `u = (1, 2)` and `v = (2, 0)`, the meromorphic normal form
of `w ↦ (∏ i, Γ(w + u i)) / (∏ j, Γ(w + v j))` is entire on `ℂ`. -/
theorem analyticOnNhd_toMeromorphicNFOn_swap_pair :
    AnalyticOnNhd ℂ (toMeromorphicNFOn (fun w : ℂ ↦
        (∏ i : Fin 2, Complex.Gamma (w + if i = 0 then (1 : ℂ) else 2)) /
          (∏ j : Fin 2, Complex.Gamma (w + if j = 0 then (2 : ℂ) else 0))) Set.univ) Set.univ :=
  (analyticOnNhd_toMeromorphicNFOn_gammaQuotient_iff _ _).mpr gammaShiftDominates_swap_pair

/-- **Sharpness of injectivity (pointwise existence holds)**: for `u = (1, 2)` and
`v = (0, 1 / 2)`, every index `i : Fin 2` admits *some* `j : Fin 2` with `u i - v j ∈ ℕ`. -/
theorem forall_exists_nat_sub_pair_of_nonInjective :
    ∀ i : Fin 2, ∃ j : Fin 2, ∃ k : ℕ,
      (if i = 0 then (1 : ℂ) else 2) - (if j = 0 then (0 : ℂ) else 1 / 2) = (k : ℂ) := by
  intro i; fin_cases i
  · exact ⟨0, 1, by simp⟩
  · exact ⟨0, 2, by simp⟩

/-- **Negative non-dominance counterexample and sharpness of injectivity**: despite
`forall_exists_nat_sub_pair_of_nonInjective`, `u = (1, 2)` does *not* shift-dominate
`v = (0, 1 / 2)` because no injective matching `Fin 2 ↪ Fin 2` exists. -/
theorem not_gammaShiftDominates_nonInjective_pair :
    ¬ Complex.GammaShiftDominates (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 2)
        (fun j : Fin 2 ↦ if j = 0 then (0 : ℂ) else 1 / 2) := by
  rintro ⟨σ, hσ⟩
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp σ.injective) 1
  obtain ⟨k, hk⟩ := hσ i; rw [hi] at hk; fin_cases i
  · have hk' : (1 : ℂ) - 1 / 2 = (k : ℂ) := by simpa using hk
    have hk_nat : 2 * k = 1 := by
      exact_mod_cast (show (2 : ℂ) * (k : ℂ) = 1 by linear_combination -2 * hk')
    omega
  · have hk' : (2 : ℂ) - 1 / 2 = (k : ℂ) := by simpa using hk
    have hk_nat : 2 * k = 3 := by
      exact_mod_cast (show (2 : ℂ) * (k : ℂ) = 3 by linear_combination -2 * hk')
    omega

/-- **Non-entire normal-form counterexample**: for `u = (1, 2)` and `v = (0, 1 / 2)`, the
meromorphic normal form of `w ↦ (∏ i, Γ(w + u i)) / (∏ j, Γ(w + v j))` is not entire on `ℂ`. -/
theorem not_analyticOnNhd_toMeromorphicNFOn_nonInjective_pair :
    ¬ AnalyticOnNhd ℂ (toMeromorphicNFOn (fun w : ℂ ↦
        (∏ i : Fin 2, Complex.Gamma (w + if i = 0 then (1 : ℂ) else 2)) /
          (∏ j : Fin 2, Complex.Gamma (w + if j = 0 then (0 : ℂ) else 1 / 2)))
        Set.univ) Set.univ :=
  mt (analyticOnNhd_toMeromorphicNFOn_gammaQuotient_iff _ _).mp
    not_gammaShiftDominates_nonInjective_pair

end Complex

end Benchmarks
