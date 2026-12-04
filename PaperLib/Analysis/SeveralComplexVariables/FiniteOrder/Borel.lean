/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.FiniteOrder.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import TauCeti.Analysis.Complex.PartialDeriv

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.MvPolynomial.Deriv

/-!
# Borel Exponential-Polynomial Linear Independence and Difference-PDE Rigidity

This module develops multivariate Borel linear independence for exponential-polynomial sums and
difference/partial-differential rigidity for complex polynomials:

1. **Borel exponential-polynomial linear independence**:
   `Polynomial.sum_mul_cexp_eq_zero_of_pairwise_nonconst_sub`,
   `MvPolynomial.sum_mul_cexp_eq_zero_of_pairwise_nonconst_sub`,
   `MvPolynomial.sum_mul_cexp_const_diff_eq_zero`,
   `MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated`, and transcendence criteria
   (`MvPolynomial.isTranscendentalEntireOn_sum_cexp`,
   `MvPolynomial.isTranscendentalEntireOn_const_mul_cexp`,
   `MvPolynomial.isTranscendentalEntireOn_two_cexp`).
2. **Periodic and difference polynomial rigidity**:
   decomposition of polynomials satisfying `P(z + m • c) - P(z) = const` into a linear form plus
   a `c`-periodic polynomial, constancy under `P(z + m • c) + P(z) = const`, and affine-plus-
   periodic rigidity for bivariate exponential-polynomial eigenfunctions of `(partialDeriv 0)^[k]`.
3. **Witnesses and sharpness counterexamples**:
   double-exponential growth failure (`Complex.not_isFiniteOrderOn_cexp_cexp`), zero-free
   sharpness (`Complex.not_exists_eq_cexp_mvPolynomial_without_ne_zero`), and non-constant
   `c`-periodic bivariate polynomials (`MvPolynomial.exists_nonconst_periodic_mvPolynomial_finTwo`).

## Main declarations

* `Polynomial.sum_mul_cexp_eq_zero_of_pairwise_nonconst_sub`,
  `MvPolynomial.sum_mul_cexp_eq_zero_of_pairwise_nonconst_sub`,
  `MvPolynomial.sum_mul_cexp_const_diff_eq_zero`,
  `MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated`,
  `MvPolynomial.isTranscendentalEntireOn_sum_cexp`,
  `MvPolynomial.isTranscendentalEntireOn_const_mul_cexp`,
  `MvPolynomial.isTranscendentalEntireOn_two_cexp`:
  Borel linear independence for exponential-polynomial sums and transcendence criteria.
* `Polynomial.eq_linear_of_shift_sub_eq_const`, `Polynomial.eq_C_of_shift_eq_self`,
  `MvPolynomial.exists_linear_add_periodic_of_shift_sub_eq_const`,
  `MvPolynomial.eq_C_of_shift_add_eq_const`,
  `MvPolynomial.eq_affine_finTwo_of_iterate_partialDeriv_cexp`,
  `MvPolynomial.eq_affine_add_periodic_finTwo_of_iterate_partialDeriv_cexp_and_shift`:
  difference-equation and partial-differential rigidity for multivariate polynomials.
* `Complex.not_isFiniteOrderOn_cexp_cexp`,
  `Complex.not_exists_eq_cexp_mvPolynomial_without_ne_zero`,
  `MvPolynomial.exists_nonconst_periodic_mvPolynomial_finTwo`:
  witnesses and sharpness counterexamples.
-/

@[expose] public section

open Asymptotics Bornology Filter Function Metric Polynomial Set Topology
open scoped TauCeti

/-! ### Section 1: Borel Exponential-Polynomial Linear Independence -/

namespace Polynomial

private noncomputable def expPolyDerivStep (q c : Polynomial ℂ) : Polynomial ℂ :=
  derivative c + c * derivative q

private lemma iteratedDeriv_mul_cexp_eval (q c : Polynomial ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w ↦ c.eval w * Complex.exp (q.eval w)) z =
      ((expPolyDerivStep q)^[k] c).eval z * Complex.exp (q.eval z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iterate_succ_apply']
    have hfun : (iteratedDeriv k (fun w ↦ c.eval w * Complex.exp (q.eval w))) =
        fun w ↦ Polynomial.eval w ((expPolyDerivStep q)^[k] c) * Complex.exp (q.eval w) := by
      ext w
      exact ih w
    rw [hfun]
    have hdc : HasDerivAt (fun w ↦ ((expPolyDerivStep q)^[k] c).eval w)
        ((derivative ((expPolyDerivStep q)^[k] c)).eval z) z :=
      ((expPolyDerivStep q)^[k] c).hasDerivAt z
    have hdq : HasDerivAt (fun w ↦ Complex.exp (q.eval w))
        (Complex.exp (q.eval z) * (derivative q).eval z) z :=
      (Complex.hasDerivAt_exp (q.eval z)).comp z (q.hasDerivAt z)
    rw [(hdc.fun_mul hdq).deriv, expPolyDerivStep]
    simp only [eval_add, eval_mul]
    ring

private lemma expPolyDerivStep_ne_zero_and_natDegree {q c : Polynomial ℂ}
    (hq : 1 ≤ q.natDegree) (hc : c ≠ 0) :
    expPolyDerivStep q c ≠ 0 ∧
      (expPolyDerivStep q c).natDegree = c.natDegree + (q.natDegree - 1) := by
  have hq'_ne : derivative q ≠ 0 := by
    intro h0
    have hC := Polynomial.eq_C_of_derivative_eq_zero h0
    have hdeg : q.natDegree = 0 := by rw [hC, Polynomial.natDegree_C]
    omega
  have hq'_deg : (derivative q).natDegree = q.natDegree - 1 := by
    rw [Polynomial.natDegree_derivative]
  have hmul_ne : c * derivative q ≠ 0 := mul_ne_zero hc hq'_ne
  have hmul_deg : (c * derivative q).natDegree = c.natDegree + (q.natDegree - 1) := by
    rw [Polynomial.natDegree_mul hc hq'_ne, hq'_deg]
  by_cases hc'_zero : derivative c = 0
  · refine ⟨by simpa [expPolyDerivStep, hc'_zero] using hmul_ne, ?_⟩
    simpa [expPolyDerivStep, hc'_zero] using hmul_deg
  · have hc_pos : 1 ≤ c.natDegree := by
      by_contra hlt
      push Not at hlt
      have h0 : c.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C] at hc'_zero
      exact hc'_zero rfl
    have hlt_deg : (derivative c).natDegree < (c * derivative q).natDegree := by
      rw [Polynomial.natDegree_derivative, hmul_deg]
      omega
    refine ⟨?_, ?_⟩
    · intro h0
      have hdeg := Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt_deg
      change (expPolyDerivStep q c).natDegree = (c * derivative q).natDegree at hdeg
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    · exact (Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt_deg).trans hmul_deg

private lemma iterate_expPolyDerivStep_ne_zero_and_natDegree {q c : Polynomial ℂ}
    (hq : 1 ≤ q.natDegree) (hc : c ≠ 0) (k : ℕ) :
    (expPolyDerivStep q)^[k] c ≠ 0 ∧
      ((expPolyDerivStep q)^[k] c).natDegree = c.natDegree + k * (q.natDegree - 1) := by
  induction k with
  | zero => simp [hc]
  | succ k ih =>
    rw [iterate_succ_apply']
    obtain ⟨hne, hdeg⟩ := expPolyDerivStep_ne_zero_and_natDegree hq ih.1
    refine ⟨hne, ?_⟩
    rw [hdeg, ih.2, Nat.succ_mul]
    omega

private lemma iteratedDeriv_finset_sum_complex {ι : Type*} (s : Finset ι)
    (F : ι → ℂ → ℂ) (hF : ∀ i ∈ s, Differentiable ℂ (F i)) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w ↦ ∑ i ∈ s, F i w) z = ∑ i ∈ s, iteratedDeriv k (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hF' : (fun w ↦ ∑ i ∈ insert a t, F i w) = F a + fun w ↦ ∑ i ∈ t, F i w := by
      ext w; simp [Finset.sum_insert ha]
    rw [hF']
    have ha_cd : ContDiffAt ℂ k (F a) z := (hF a (Finset.mem_insert_self a t)).contDiff.contDiffAt
    have ht_diff : Differentiable ℂ (fun w ↦ ∑ i ∈ t, F i w) :=
      fun w ↦ DifferentiableAt.fun_sum fun i hi ↦ (hF i (Finset.mem_insert_of_mem hi)) w
    rw [iteratedDeriv_add ha_cd ht_diff.contDiff.contDiffAt, Finset.sum_insert ha,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-- **One-variable Borel linear independence for exponential-polynomial sums**: if `P i - P j` is
non-constant for all distinct `i, j ∈ s` and `∑ i ∈ s, (c i).eval z * exp ((P i).eval z) = 0`
for all `z : ℂ`, then `c i = 0` for every `i ∈ s`. -/
theorem sum_mul_cexp_eq_zero_of_pairwise_nonconst_sub {ι : Type*}
    (s : Finset ι) (c P : ι → Polynomial ℂ)
    (hnonconst : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a : ℂ, P i - P j ≠ Polynomial.C a)
    (hsum : ∀ z : ℂ, ∑ i ∈ s, (c i).eval z * Complex.exp ((P i).eval z) = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  have hcard : ∀ n : ℕ, ∀ s : Finset ι, s.card = n →
      ∀ c P : ι → Polynomial ℂ,
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a : ℂ, P i - P j ≠ Polynomial.C a) →
        (∀ z : ℂ, ∑ i ∈ s, (c i).eval z * Complex.exp ((P i).eval z) = 0) →
        ∀ i ∈ s, c i = 0 := by
    intro n
    induction n with
    | zero =>
      intro s hs _ _ _ _ i hi
      rw [Finset.card_eq_zero.mp hs] at hi
      simp at hi
    | succ n ih =>
      intro s hs c P hnc hsum_s
      have hne_s : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i₀, hi₀⟩ := hne_s
      let s' : Finset ι := s.erase i₀
      have hs'_card : s'.card = n := by
        rw [Finset.card_erase_of_mem hi₀, hs]
        simp
      have hdiv : ∀ z : ℂ, (c i₀).eval z +
          ∑ j ∈ s', (c j).eval z * Complex.exp ((P j - P i₀).eval z) = 0 := by
        intro z
        have hz := congrArg (· * Complex.exp (-(P i₀).eval z)) (hsum_s z)
        simp only [zero_mul] at hz
        rw [← Finset.add_sum_erase s _ hi₀, add_mul, Finset.sum_mul] at hz
        rw [← hz]
        congr 1
        · rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_assoc, ← Complex.exp_add, Polynomial.eval_sub, sub_eq_add_neg]
      let k : ℕ := (c i₀).natDegree + 1
      have hk_kill : ∀ z : ℂ, iteratedDeriv k (fun w ↦ (c i₀).eval w) z = 0 := fun z ↦ by
        have h1 := congrFun (Polynomial.iteratedDeriv (c i₀) k) z
        have h2 : derivative^[k] (c i₀) = 0 :=
          Polynomial.iterate_derivative_eq_zero (by dsimp only [k]; omega)
        rw [h2, Polynomial.eval_zero] at h1
        exact h1
      let c' : ι → Polynomial ℂ := fun j ↦ (expPolyDerivStep (P j - P i₀))^[k] (c j)
      have hiter_sum : ∀ z : ℂ,
          ∑ j ∈ s', (c' j).eval z * Complex.exp ((P j - P i₀).eval z) = 0 := by
        intro z
        have hd_c0 : Differentiable ℂ (fun w : ℂ ↦ (c i₀).eval w) := (c i₀).differentiable
        have hd_term : ∀ j ∈ s',
            Differentiable ℂ (fun w : ℂ ↦ (c j).eval w * Complex.exp ((P j - P i₀).eval w)) :=
          fun j _ ↦ (c j).differentiable.mul ((P j - P i₀).differentiable.cexp)
        have hd_sum : Differentiable ℂ
            (fun w : ℂ ↦ ∑ j ∈ s', (c j).eval w * Complex.exp ((P j - P i₀).eval w)) :=
          fun w ↦ DifferentiableAt.fun_sum fun j hj ↦ hd_term j hj w
        have hzero : (fun w : ℂ ↦ Polynomial.eval w (c i₀) +
            ∑ j ∈ s', Polynomial.eval w (c j) * Complex.exp (Polynomial.eval w (P j - P i₀))) =
            (fun _ : ℂ ↦ (0 : ℂ)) := by
          ext w
          exact hdiv w
        have h0 := congrArg (fun f : ℂ → ℂ ↦ iteratedDeriv k f z) hzero
        rw [iteratedDeriv_const] at h0
        change iteratedDeriv k
            ((fun w : ℂ ↦ (c i₀).eval w) +
              (fun w : ℂ ↦ ∑ j ∈ s', (c j).eval w * Complex.exp ((P j - P i₀).eval w))) z = 0 at h0
        rw [iteratedDeriv_add hd_c0.contDiff.contDiffAt hd_sum.contDiff.contDiffAt, hk_kill z,
          zero_add, iteratedDeriv_finset_sum_complex s' _ hd_term] at h0
        refine Eq.trans ?_ h0
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact (iteratedDeriv_mul_cexp_eval (P j - P i₀) (c j) k z).symm
      have hc'_zero : ∀ j ∈ s', c' j = 0 := by
        refine ih s' hs'_card c' (fun j ↦ P j - P i₀) (fun i hi j hj hij a hC ↦ ?_) hiter_sum
        have hi_s : i ∈ s := Finset.mem_of_mem_erase hi
        have hj_s : j ∈ s := Finset.mem_of_mem_erase hj
        have hsub : P i - P j = (P i - P i₀) - (P j - P i₀) := by ring
        rw [← hsub] at hC
        exact hnc i hi_s j hj_s hij a hC
      have hc_s' : ∀ j ∈ s', c j = 0 := by
        intro j hj
        have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        have hj_s : j ∈ s := Finset.mem_of_mem_erase hj
        have hdeg_pos : 1 ≤ (P j - P i₀).natDegree := by
          by_contra hle
          push Not at hle
          have h0 : (P j - P i₀).natDegree = 0 := by omega
          exact hnc j hj_s i₀ hi₀ hj_ne ((P j - P i₀).coeff 0)
            (Polynomial.eq_C_of_natDegree_eq_zero h0)
        by_contra hcj
        exact (iterate_expPolyDerivStep_ne_zero_and_natDegree hdeg_pos hcj k).1 (hc'_zero j hj)
      intro i hi
      by_cases hii₀ : i = i₀
      · subst hii₀
        apply Polynomial.funext
        intro z
        have hz := hdiv z
        have hsum0 : ∑ j ∈ s', (c j).eval z * Complex.exp ((P j - P i).eval z) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [hc_s' j hj]
        rw [hsum0, add_zero] at hz
        simpa using hz
      · exact hc_s' i (Finset.mem_erase.mpr ⟨hii₀, hi⟩)
  exact hcard s.card s rfl c P hnonconst hsum

/-- A polynomial `P : ℂ[X]` satisfying `P(z + c) - P(z) = η` for a nonzero `c : ℂ` is affine
(`P = C a * X + C b`). -/
theorem eq_linear_of_shift_sub_eq_const (P : Polynomial ℂ) {c η : ℂ} (hc : c ≠ 0)
    (hshift : ∀ z : ℂ, P.eval (z + c) - P.eval z = η) :
    ∃ a b : ℂ, P = Polynomial.C a * Polynomial.X + Polynomial.C b := by
  let a : ℂ := η / c
  let Q : Polynomial ℂ := P - Polynomial.C a * Polynomial.X
  have hQ_per : ∀ z : ℂ, Q.eval (z + c) = Q.eval z := fun z ↦ by
    have hz := hshift z
    have hac : a * c = η := div_mul_cancel₀ η hc
    simp only [Q, eval_sub, eval_mul, eval_C, eval_X]
    linear_combination hz - hac
  have hQ_nat : ∀ m : ℕ, Q.eval ((m : ℂ) * c) = Q.eval 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hQ_per, ih]
  have hQ_C : Q = Polynomial.C (Q.eval 0) := by
    apply Polynomial.eq_of_infinite_eval_eq Q (Polynomial.C (Q.eval 0))
    refine (Set.infinite_range_of_injective (f := fun m : ℕ ↦ (m : ℂ) * c) ?_).mono ?_
    · intro m₁ m₂ hm
      exact_mod_cast mul_right_cancel₀ hc hm
    · rintro _ ⟨m, rfl⟩
      simp [hQ_nat m]
  refine ⟨a, Q.eval 0, ?_⟩
  rw [← hQ_C]
  simp [Q]

/-- A polynomial `P : ℂ[X]` satisfying `P(z + c) = P(z)` for a nonzero `c : ℂ` is constant. -/
theorem eq_C_of_shift_eq_self (P : Polynomial ℂ) {c : ℂ} (hc : c ≠ 0)
    (hshift : ∀ z : ℂ, P.eval (z + c) = P.eval z) :
    ∃ b : ℂ, P = Polynomial.C b := by
  obtain ⟨a, b, hP⟩ := eq_linear_of_shift_sub_eq_const P hc (fun z ↦ by rw [hshift z, sub_self])
  have hac : a * c = 0 := by
    have h0 := congrArg (fun p : Polynomial ℂ ↦ p.eval c - p.eval 0) hP
    have h0' := hshift 0
    rw [zero_add] at h0'
    rw [h0', sub_self] at h0
    simpa using h0.symm
  have ha : a = 0 := (mul_eq_zero.mp hac).resolve_right hc
  exact ⟨b, by simpa [ha] using hP⟩

end Polynomial

namespace MvPolynomial

private noncomputable def topHomogPart {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n) ℂ :=
  ∑ d ∈ Q.support.filter (fun d ↦ d.sum (fun _ k ↦ k) = Q.totalDegree),
    MvPolynomial.monomial d (Q.coeff d)

private lemma topHomogPart_ne_zero {n : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hQ : 1 ≤ Q.totalDegree) :
    topHomogPart Q ≠ 0 := by
  have hQne : Q ≠ 0 := by
    intro h0
    simp [h0] at hQ
  have hsup : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQne
  obtain ⟨d, hd, hdeg⟩ := Finset.exists_mem_eq_sup Q.support hsup (fun d ↦ d.sum fun _ k ↦ k)
  have hdeg_eq : d.sum (fun _ k ↦ k) = Q.totalDegree := by
    change d.sum (fun _ k ↦ k) = Q.support.sup (fun e ↦ e.sum fun _ k ↦ k)
    exact hdeg.symm
  have hdS : d ∈ Q.support.filter (fun d ↦ d.sum (fun _ k ↦ k) = Q.totalDegree) :=
    Finset.mem_filter.mpr ⟨hd, hdeg_eq⟩
  intro h0
  have hc : (topHomogPart Q).coeff d = 0 := by rw [h0]; rfl
  simp only [topHomogPart, coeff_sum, coeff_monomial] at hc
  rw [Finset.sum_eq_single d (fun b _ hbd ↦ ite_eq_right fun h ↦ absurd h hbd)
    (fun hnd ↦ absurd hdS hnd)] at hc
  simp only [ite_true] at hc
  exact (mem_support_iff.mp hd) hc

private lemma tendsto_inv_ofReal_atTop : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹) atTop (𝓝 0) := by
  refine tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp ?_)
  simpa [Complex.norm_real, Real.norm_eq_abs] using
    (tendsto_abs_atTop_atTop : Tendsto abs atTop atTop)

private lemma tendsto_eval_line_div_pow_topHomogPart {n : ℕ} (Q : MvPolynomial (Fin n) ℂ)
    (u v : Fin n → ℂ) :
    Tendsto (fun t : ℝ ↦ MvPolynomial.eval (u + (t : ℂ) • v) Q / (t : ℂ) ^ Q.totalDegree)
      atTop (𝓝 (MvPolynomial.eval v (topHomogPart Q))) := by
  let D : ℕ := Q.totalDegree
  let S_deg := Q.support.filter (fun d ↦ d.sum (fun _ k ↦ k) = D)
  have hinv_t : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹) atTop (𝓝 0) := tendsto_inv_ofReal_atTop
  have hterm : ∀ d ∈ Q.support, Tendsto (fun t : ℝ ↦
      (Q.coeff d * ∏ i ∈ d.support, (u i + (t : ℂ) * v i) ^ d i) / (t : ℂ) ^ D)
      atTop (𝓝 (if d ∈ S_deg then Q.coeff d * ∏ i ∈ d.support, v i ^ d i else 0)) := by
    intro d hd
    have hdeg_le : d.sum (fun _ k ↦ k) ≤ D := by
      simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hd
    have hprod_t : ∀ᶠ t : ℝ in atTop,
        (Q.coeff d * ∏ i ∈ d.support, (u i + (t : ℂ) * v i) ^ d i) / (t : ℂ) ^ D =
          (Q.coeff d * ∏ i ∈ d.support, (u i * (t : ℂ)⁻¹ + v i) ^ d i) *
            ((t : ℂ)⁻¹) ^ (D - d.sum (fun _ k ↦ k)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hfactor : ∀ i ∈ d.support, (u i + (t : ℂ) * v i) ^ d i =
          (t : ℂ) ^ d i * (u i * (t : ℂ)⁻¹ + v i) ^ d i := fun i _ ↦ by
        rw [← mul_pow]
        congr 1
        field_simp [htc]
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hD_eq : D = d.sum (fun _ k ↦ k) + (D - d.sum (fun _ k ↦ k)) :=
        (Nat.add_sub_cancel' hdeg_le).symm
      have hpow_sum_ne : (t : ℂ) ^ d.sum (fun _ k ↦ k) ≠ 0 := pow_ne_zero _ htc
      have hpow_rem_ne : (t : ℂ) ^ (D - d.sum (fun _ k ↦ k)) ≠ 0 := pow_ne_zero _ htc
      conv_lhs =>
        arg 2
        rw [hD_eq, pow_add]
      change (Q.coeff d * ((t : ℂ) ^ d.sum (fun _ k ↦ k) *
          ∏ i ∈ d.support, (u i * (t : ℂ)⁻¹ + v i) ^ d i)) /
          ((t : ℂ) ^ d.sum (fun _ k ↦ k) * (t : ℂ) ^ (D - d.sum (fun _ k ↦ k))) =
        (Q.coeff d * ∏ i ∈ d.support, (u i * (t : ℂ)⁻¹ + v i) ^ d i) *
          ((t : ℂ)⁻¹) ^ (D - d.sum (fun _ k ↦ k))
      rw [mul_left_comm (Q.coeff d), mul_div_mul_left _ _ hpow_sum_ne, div_eq_mul_inv, inv_pow]
    have hprod_lim : Tendsto
        (fun t : ℝ ↦ Q.coeff d * ∏ i ∈ d.support, (u i * (t : ℂ)⁻¹ + v i) ^ d i)
        atTop (𝓝 (Q.coeff d * ∏ i ∈ d.support, v i ^ d i)) := by
      refine tendsto_const_nhds.mul (tendsto_finsetProd d.support fun i _ ↦ ?_)
      have h1 : Tendsto (fun t : ℝ ↦ u i * (t : ℂ)⁻¹ + v i) atTop (𝓝 (u i * 0 + v i)) :=
        (tendsto_const_nhds.mul hinv_t).add tendsto_const_nhds
      simpa using h1.pow (d i)
    refine Tendsto.congr' (hprod_t.mono fun _ h ↦ h.symm) ?_
    split_ifs with hdS
    · have heq : D - d.sum (fun _ k ↦ k) = 0 := by
        have := (Finset.mem_filter.mp hdS).2
        omega
      simpa [heq] using hprod_lim
    · have hne : D - d.sum (fun _ k ↦ k) ≠ 0 := by
        intro h0
        exact hdS (Finset.mem_filter.mpr ⟨hd, by omega⟩)
      have hpow_lim : Tendsto (fun t : ℝ ↦ ((t : ℂ)⁻¹) ^ (D - d.sum (fun _ k ↦ k)))
          atTop (𝓝 0) := by
        simpa [zero_pow hne] using hinv_t.pow (D - d.sum (fun _ k ↦ k))
      simpa using hprod_lim.mul hpow_lim
  have hsum_lim := tendsto_finsetSum Q.support hterm
  have hsum_eq : ∀ t : ℝ, MvPolynomial.eval (u + (t : ℂ) • v) Q / (t : ℂ) ^ D =
      ∑ d ∈ Q.support,
        (Q.coeff d * ∏ i ∈ d.support, (u i + (t : ℂ) * v i) ^ d i) / (t : ℂ) ^ D := by
    intro t
    rw [MvPolynomial.eval_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp
  have hrhs : ∑ d ∈ Q.support, (if d ∈ S_deg then Q.coeff d * ∏ i ∈ d.support, v i ^ d i else 0) =
      MvPolynomial.eval v (topHomogPart Q) := by
    rw [← Finset.sum_filter]
    simp only [topHomogPart, map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Finset.mem_filter, S_deg, D]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.1, h⟩⟩
  rw [hrhs] at hsum_lim
  exact hsum_lim.congr fun t ↦ (hsum_eq t).symm

/-- **Multivariate Borel linear independence for exponential-polynomial sums**: if `P i - P j` is
non-constant for all distinct `i, j ∈ s` and `∑ i ∈ s, (eval z (c i)) * exp (eval z (P i)) = 0`
for all `z : Fin n → ℂ`, then `c i = 0` for every `i ∈ s`. -/
theorem sum_mul_cexp_eq_zero_of_pairwise_nonconst_sub {n : ℕ} {ι : Type*}
    (s : Finset ι) (c P : ι → MvPolynomial (Fin n) ℂ)
    (hnonconst : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a : ℂ, P i - P j ≠ MvPolynomial.C a)
    (hsum : ∀ z : Fin n → ℂ,
      ∑ i ∈ s, MvPolynomial.eval z (c i) * Complex.exp (MvPolynomial.eval z (P i)) = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  let pairs := (s ×ˢ s).filter fun p : ι × ι ↦ p.1 ≠ p.2
  have hpos : ∀ p ∈ pairs, 1 ≤ (P p.1 - P p.2).totalDegree := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp1 := (Finset.mem_product.mp hp'.1).1
    have hp2 := (Finset.mem_product.mp hp'.1).2
    by_contra hlt
    push Not at hlt
    have h0 : (P p.1 - P p.2).totalDegree = 0 := by omega
    exact hnonconst p.1 hp1 p.2 hp2 hp'.2 ((P p.1 - P p.2).coeff 0)
      (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0)
  let topProd : MvPolynomial (Fin n) ℂ := ∏ p ∈ pairs, topHomogPart (P p.1 - P p.2)
  have htop_ne : topProd ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ topHomogPart_ne_zero (hpos p hp)
  have hv_ex : ∃ v : Fin n → ℂ, MvPolynomial.eval v topProd ≠ 0 := by
    by_contra hall
    push Not at hall
    exact htop_ne (MvPolynomial.funext hall)
  obtain ⟨v, hv⟩ := hv_ex
  have hv_pair : ∀ p ∈ pairs, MvPolynomial.eval v (topHomogPart (P p.1 - P p.2)) ≠ 0 := by
    intro p hp h0
    apply hv
    simp only [topProd, map_prod]
    exact Finset.prod_eq_zero hp h0
  have hcoeff_zero : ∀ u : Fin n → ℂ, ∀ i ∈ s, MvPolynomial.eval u (c i) = 0 := by
    intro u
    let φ : MvPolynomial (Fin n) ℂ →+* Polynomial ℂ :=
      MvPolynomial.eval₂Hom Polynomial.C
        (fun j ↦ Polynomial.C (u j) + Polynomial.C (v j) * Polynomial.X)
    have hφ_eval : ∀ (Q : MvPolynomial (Fin n) ℂ) (t : ℂ),
        (φ Q).eval t = MvPolynomial.eval (u + t • v) Q := by
      intro Q t
      induction Q using MvPolynomial.induction_on with
      | C a => simp [φ]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p j hp =>
        simp only [φ, map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hp]
        ring
    have h1d_nc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a : ℂ, φ (P i) - φ (P j) ≠ Polynomial.C a := by
      intro i hi j hj hij a ha
      have hp_mem : (i, j) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hij⟩
      have hD : 1 ≤ (P i - P j).totalDegree := hpos (i, j) hp_mem
      have hlim1 : Tendsto (fun t : ℝ ↦
          MvPolynomial.eval (u + (t : ℂ) • v) (P i - P j) / (t : ℂ) ^ (P i - P j).totalDegree)
          atTop (𝓝 (MvPolynomial.eval v (topHomogPart (P i - P j)))) :=
        tendsto_eval_line_div_pow_topHomogPart (P i - P j) u v
      have heq_a : ∀ t : ℝ, MvPolynomial.eval (u + (t : ℂ) • v) (P i - P j) = a := fun t ↦ by
        rw [← hφ_eval, map_sub, ha, Polynomial.eval_C]
      have hinv_t : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹) atTop (𝓝 0) := tendsto_inv_ofReal_atTop
      have hlim2 : Tendsto (fun t : ℝ ↦
          MvPolynomial.eval (u + (t : ℂ) • v) (P i - P j) / (t : ℂ) ^ (P i - P j).totalDegree)
          atTop (𝓝 0) := by
        have hpow : Tendsto (fun t : ℝ ↦ a * ((t : ℂ)⁻¹) ^ (P i - P j).totalDegree)
            atTop (𝓝 (a * 0)) := by
          refine tendsto_const_nhds.mul ?_
          simpa [zero_pow (by omega : (P i - P j).totalDegree ≠ 0)] using
            hinv_t.pow (P i - P j).totalDegree
        rw [mul_zero] at hpow
        refine hpow.congr fun t ↦ ?_
        rw [heq_a t, div_eq_mul_inv, inv_pow]
      exact hv_pair (i, j) hp_mem (tendsto_nhds_unique hlim1 hlim2)
    have h1d_sum : ∀ t : ℂ,
        ∑ i ∈ s, (φ (c i)).eval t * Complex.exp ((φ (P i)).eval t) = 0 := fun t ↦ by
      simp_rw [hφ_eval]
      exact hsum (u + t • v)
    have h1d_zero := Polynomial.sum_mul_cexp_eq_zero_of_pairwise_nonconst_sub
      s (fun i ↦ φ (c i)) (fun i ↦ φ (P i)) h1d_nc h1d_sum
    intro i hi
    have h0 := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) (h1d_zero i hi)
    rw [hφ_eval, zero_smul, add_zero, Polynomial.eval_zero] at h0
    exact h0
  intro i hi
  exact MvPolynomial.funext fun u ↦ hcoeff_zero u i hi

/-- **Equivalence-class grouping for multivariate exponential-polynomial sums**:
if `∑ i ∈ s, eval z (c i) * exp (eval z (P i)) = 0` everywhere, then for any `i₀ ∈ s` the partial
sum over the class `{i ∈ s | ∃ a : ℂ, P i - P i₀ = C a}` vanishes identically. -/
theorem sum_mul_cexp_const_diff_eq_zero {n : ℕ} {ι : Type*}
    (s : Finset ι) (c P : ι → MvPolynomial (Fin n) ℂ)
    (hsum : ∀ z : Fin n → ℂ,
      ∑ i ∈ s, MvPolynomial.eval z (c i) * Complex.exp (MvPolynomial.eval z (P i)) = 0)
    {i₀ : ι} (hi₀ : i₀ ∈ s) :
    ∀ z : Fin n → ℂ,
      ∑ i ∈ (by classical exact s.filter fun i ↦ ∃ a : ℂ, P i - P i₀ = MvPolynomial.C a),
        MvPolynomial.eval z (c i) *
          Complex.exp (MvPolynomial.eval z (P i) - MvPolynomial.eval z (P i₀)) = 0 := by
  classical
  let R : ι → ι → Prop := fun i j ↦ ∃ a : ℂ, P i - P j = MvPolynomial.C a
  have hR_refl : ∀ i, R i i := fun i ↦ ⟨0, by simp⟩
  have hR_symm : ∀ {i j}, R i j → R j i := by
    rintro i j ⟨a, ha⟩
    exact ⟨-a, by rw [← neg_sub (P i) (P j), ha, map_neg]⟩
  have hR_trans : ∀ {i j k}, R i j → R j k → R i k := by
    rintro i j k ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [← sub_add_sub_cancel (P i) (P j) (P k), ha, hb, map_add]⟩
  let classOf : ι → Finset ι := fun i ↦ s.filter fun j ↦ R j i
  have hclass_eq : ∀ {i j}, R i j → classOf i = classOf j := fun hR ↦ by
    ext k
    simp only [classOf, Finset.mem_filter]
    exact ⟨fun ⟨hk, hki⟩ ↦ ⟨hk, hR_trans hki hR⟩, fun ⟨hk, hkj⟩ ↦ ⟨hk, hR_trans hkj (hR_symm hR)⟩⟩
  let classes : Finset (Finset ι) := s.image classOf
  let rep : Finset ι → ι := fun C ↦ if hC : C.Nonempty then hC.choose else i₀
  have hrep_mem : ∀ C ∈ classes, rep C ∈ C := fun C hC ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
    have hne : (classOf i).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hR_refl i⟩⟩
    simpa [rep, hne] using hne.choose_spec
  have hC_eq_classOf : ∀ C ∈ classes, ∀ i ∈ C, classOf i = C := fun C hC i hi ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hC
    exact hclass_eq (Finset.mem_filter.mp hi).2
  have hpair_nc : ∀ C₁ ∈ classes, ∀ C₂ ∈ classes, C₁ ≠ C₂ →
      ∀ a : ℂ, P (rep C₁) - P (rep C₂) ≠ MvPolynomial.C a := by
    intro C₁ hC₁ C₂ hC₂ hne a ha
    apply hne
    have h1 := hC_eq_classOf C₁ hC₁ (rep C₁) (hrep_mem C₁ hC₁)
    have h2 := hC_eq_classOf C₂ hC₂ (rep C₂) (hrep_mem C₂ hC₂)
    rw [← h1, ← h2]
    exact hclass_eq ⟨a, ha⟩
  let c_class : Finset ι → MvPolynomial (Fin n) ℂ := fun C ↦
    ∑ i ∈ C, Complex.exp ((P i - P (rep C)).coeff 0) • c i
  have hclass_sum : ∀ z : Fin n → ℂ,
      ∑ C ∈ classes,
        MvPolynomial.eval z (c_class C) * Complex.exp (MvPolynomial.eval z (P (rep C))) = 0 := by
    intro z
    have hdisj : (classes : Set (Finset ι)).PairwiseDisjoint id := by
      intro C₁ hC₁ C₂ hC₂ hne
      simp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      exact hne ((hC_eq_classOf C₁ hC₁ i hi₁).symm.trans (hC_eq_classOf C₂ hC₂ i hi₂))
    have hbiUnion : classes.biUnion id = s := by
      ext i
      simp only [Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨C, hC, hiC⟩
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hC
        exact (Finset.mem_filter.mp hiC).1
      · intro hi
        exact ⟨classOf i, Finset.mem_image_of_mem classOf hi,
          Finset.mem_filter.mpr ⟨hi, hR_refl i⟩⟩
    have hterm_eq : ∀ C ∈ classes,
        MvPolynomial.eval z (c_class C) * Complex.exp (MvPolynomial.eval z (P (rep C))) =
          ∑ i ∈ C, MvPolynomial.eval z (c i) * Complex.exp (MvPolynomial.eval z (P i)) := by
      intro C hC
      simp only [c_class, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hRi : R i (rep C) := by
        have := hC_eq_classOf C hC (rep C) (hrep_mem C hC)
        rw [← this] at hi
        exact (Finset.mem_filter.mp hi).2
      obtain ⟨a, ha⟩ := hRi
      have ha0 : (P i - P (rep C)).coeff 0 = a := by rw [ha, MvPolynomial.coeff_C]; simp
      have hPe : MvPolynomial.eval z (P i) - MvPolynomial.eval z (P (rep C)) = a := by
        rw [← map_sub, ha, MvPolynomial.eval_C]
      rw [MvPolynomial.smul_eval, ha0, ← hPe, Complex.exp_sub]
      change Complex.exp (MvPolynomial.eval z (P i)) /
            Complex.exp (MvPolynomial.eval z (P (rep C))) *
          MvPolynomial.eval z (c i) * Complex.exp (MvPolynomial.eval z (P (rep C))) =
        MvPolynomial.eval z (c i) * Complex.exp (MvPolynomial.eval z (P i))
      field_simp [Complex.exp_ne_zero (MvPolynomial.eval z (P (rep C)))]
    rw [Finset.sum_congr rfl hterm_eq]
    have hbi := Finset.sum_biUnion (s := classes) (t := id)
      (f := fun i ↦ MvPolynomial.eval z (c i) * Complex.exp (MvPolynomial.eval z (P i))) hdisj
    simp only [id_eq] at hbi
    rw [hbiUnion] at hbi
    exact (hbi.symm.trans (hsum z))
  have hc_class_zero := sum_mul_cexp_eq_zero_of_pairwise_nonconst_sub
    classes c_class (fun C ↦ P (rep C)) hpair_nc hclass_sum
  intro z
  have hC₀_mem : classOf i₀ ∈ classes := Finset.mem_image_of_mem classOf hi₀
  have h0 := congrArg (MvPolynomial.eval z) (hc_class_zero (classOf i₀) hC₀_mem)
  simp only [c_class, map_sum] at h0
  have hmul := congrArg (· * Complex.exp (MvPolynomial.eval z (P (rep (classOf i₀))) -
      MvPolynomial.eval z (P i₀))) h0
  simp only [map_zero, zero_mul, Finset.sum_mul] at hmul
  change ∑ i ∈ classOf i₀, MvPolynomial.eval z (c i) *
      Complex.exp (MvPolynomial.eval z (P i) - MvPolynomial.eval z (P i₀)) = 0
  rw [← hmul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hRi : R i (rep (classOf i₀)) := by
    have := hC_eq_classOf (classOf i₀) hC₀_mem (rep (classOf i₀)) (hrep_mem (classOf i₀) hC₀_mem)
    rw [← this] at hi
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨a, ha⟩ := hRi
  have ha0 : (P i - P (rep (classOf i₀))).coeff 0 = a := by rw [ha, MvPolynomial.coeff_C]; simp
  have hPe : MvPolynomial.eval z (P i) - MvPolynomial.eval z (P (rep (classOf i₀))) = a := by
    rw [← map_sub, ha, MvPolynomial.eval_C]
  rw [MvPolynomial.smul_eval, ha0, ← hPe]
  change MvPolynomial.eval z (c i) *
        Complex.exp (MvPolynomial.eval z (P i) - MvPolynomial.eval z (P i₀)) =
      (Complex.exp (MvPolynomial.eval z (P i) - MvPolynomial.eval z (P (rep (classOf i₀)))) *
        MvPolynomial.eval z (c i)) *
      Complex.exp (MvPolynomial.eval z (P (rep (classOf i₀))) - MvPolynomial.eval z (P i₀))
  rw [mul_comm (Complex.exp (MvPolynomial.eval z (P i) -
        MvPolynomial.eval z (P (rep (classOf i₀))))),
    mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- If an exponential-polynomial sum vanishes identically and `P i₀` differs by a non-constant
polynomial from every `P j` (`j ∈ s \ {i₀}`), then `c i₀ = 0`. -/
theorem coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated {n : ℕ} {ι : Type*}
    (s : Finset ι) (c P : ι → MvPolynomial (Fin n) ℂ)
    (hsum : ∀ z : Fin n → ℂ,
      ∑ i ∈ s, MvPolynomial.eval z (c i) * Complex.exp (MvPolynomial.eval z (P i)) = 0)
    {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hiso : ∀ j ∈ s, j ≠ i₀ → ∀ a : ℂ, P j - P i₀ ≠ MvPolynomial.C a) :
    c i₀ = 0 := by
  classical
  have hfilt : s.filter (fun i ↦ ∃ a : ℂ, P i - P i₀ = MvPolynomial.C a) = {i₀} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, a, ha⟩
      by_contra hne
      exact hiso i hi hne a ha
    · rintro rfl
      exact ⟨hi₀, 0, by simp⟩
  have hgrp := sum_mul_cexp_const_diff_eq_zero s c P hsum hi₀
  simp_rw [hfilt, Finset.sum_singleton, sub_self, Complex.exp_zero, mul_one] at hgrp
  exact MvPolynomial.funext hgrp

/-- An exponential-polynomial sum with pairwise non-constant exponent differences and at least one
nonzero coefficient on a non-constant exponent is transcendental entire. -/
theorem isTranscendentalEntireOn_sum_cexp {n : ℕ} {ι : Type*}
    (s : Finset ι) (c P : ι → MvPolynomial (Fin n) ℂ)
    (hnonconst : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a : ℂ, P i - P j ≠ MvPolynomial.C a)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hc₀ : c i₀ ≠ 0) (hP₀ : ∀ a : ℂ, P i₀ ≠ MvPolynomial.C a) :
    Complex.IsTranscendentalEntireOn
      (fun z : Fin n → ℂ ↦
        ∑ i ∈ s, MvPolynomial.eval z (c i) * Complex.exp (MvPolynomial.eval z (P i))) := by
  classical
  refine ⟨fun z ↦ DifferentiableAt.fun_sum fun i _ ↦ ?_, fun Q hQ ↦ ?_⟩
  · exact ((MvPolynomial.differentiable_eval (c i)) z).mul
      ((MvPolynomial.differentiable_eval (P i) z).cexp)
  · let c' : Option ι → MvPolynomial (Fin n) ℂ := fun o ↦ Option.elim o (-Q) c
    let P' : Option ι → MvPolynomial (Fin n) ℂ := fun o ↦ Option.elim o 0 P
    let s' : Finset (Option ι) := insert none (s.image some)
    have hsum' : ∀ z : Fin n → ℂ,
        ∑ o ∈ s', MvPolynomial.eval z (c' o) * Complex.exp (MvPolynomial.eval z (P' o)) = 0 := by
      intro z
      have hnone : none ∉ s.image some := by simp
      rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
      have hz := congrFun hQ z
      simp only [c', P', Option.elim_none, Option.elim_some, map_neg, map_zero,
        Complex.exp_zero, mul_one]
      rw [hz, neg_add_cancel]
    have hc_zero := coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated s' c' P' hsum'
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hi₀)) ?_
    · exact hc₀ hc_zero
    · intro o ho hne a ha
      rcases o with _ | j
      · simp only [P', Option.elim_none, Option.elim_some, zero_sub] at ha
        exact hP₀ (-a) (by rw [← neg_neg (P i₀), ha, map_neg])
      · have hj : j ∈ s := by
          rcases Finset.mem_insert.mp ho with h | h
          · cases h
          · obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp h
            exact Option.some.inj hkj ▸ hk
        exact hnonconst j hj i₀ hi₀ (fun h ↦ hne (congrArg some h)) a ha

/-- A nonzero constant multiple of `exp (eval · P)` with non-constant `P` is transcendental
entire. -/
theorem isTranscendentalEntireOn_const_mul_cexp {n : ℕ} {a : ℂ} (ha : a ≠ 0)
    {P : MvPolynomial (Fin n) ℂ} (hP : ∀ c : ℂ, P ≠ MvPolynomial.C c) :
    Complex.IsTranscendentalEntireOn
      (fun z : Fin n → ℂ ↦ a * Complex.exp (MvPolynomial.eval z P)) := by
  have h := isTranscendentalEntireOn_sum_cexp ({()} : Finset Unit)
    (fun _ ↦ MvPolynomial.C a) (fun _ ↦ P) (by simp) (Finset.mem_singleton_self ())
    (by simpa using ha) hP
  simpa using h

/-- A sum `a₁ * exp (eval · P₁) + a₂ * exp (eval · P₂)` with `a₁ ≠ 0`, `a₂ ≠ 0`, `P₁`
non-constant, and `P₁ - P₂` non-constant is transcendental entire. -/
theorem isTranscendentalEntireOn_two_cexp {n : ℕ} {a₁ a₂ : ℂ} (ha₁ : a₁ ≠ 0)
    {P₁ P₂ : MvPolynomial (Fin n) ℂ} (hP₁ : ∀ c : ℂ, P₁ ≠ MvPolynomial.C c)
    (hdiff : ∀ c : ℂ, P₁ - P₂ ≠ MvPolynomial.C c) :
    Complex.IsTranscendentalEntireOn
      (fun z : Fin n → ℂ ↦ a₁ * Complex.exp (MvPolynomial.eval z P₁) +
        a₂ * Complex.exp (MvPolynomial.eval z P₂)) := by
  let c : Bool → MvPolynomial (Fin n) ℂ :=
    fun b ↦ if b then MvPolynomial.C a₁ else MvPolynomial.C a₂
  let P : Bool → MvPolynomial (Fin n) ℂ := fun b ↦ if b then P₁ else P₂
  have hnc : ∀ i ∈ (Finset.univ : Finset Bool), ∀ j ∈ (Finset.univ : Finset Bool),
      i ≠ j → ∀ a : ℂ, P i - P j ≠ MvPolynomial.C a := by
    intro i _ j _ hij a ha
    cases i <;> cases j
    · exact hij rfl
    · exact hdiff (-a) (by simpa [P, neg_sub] using congrArg Neg.neg ha)
    · exact hdiff a (by simpa [P] using ha)
    · exact hij rfl
  have h := isTranscendentalEntireOn_sum_cexp (Finset.univ : Finset Bool) c P hnc
    (Finset.mem_univ true) (by simpa [c] using ha₁) (by simpa [P] using hP₁)
  simpa [c, P, Fintype.sum_bool] using h

/-! ### Section 2: Periodic and Difference Polynomial Rigidity -/

private lemma eval_eval₂_fin {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (f : Fin n → Polynomial ℂ) (x : ℂ) :
    (MvPolynomial.eval₂ Polynomial.C f p).eval x =
      MvPolynomial.eval (fun i ↦ (f i).eval x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ hp₁ hp₂ =>
    rw [MvPolynomial.eval₂_add, Polynomial.eval_add, map_add, hp₁, hp₂]
  | mul_X p₁ i hp₁ =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, map_mul,
      MvPolynomial.eval_X, hp₁]

/-- If a multivariate polynomial `P` satisfies `P(z + m • c) - P(z) = η` (`c ≠ 0`, `1 ≤ m`), then
`P(z) = (∑ i, a i * z i) + Φ(z)` for some `a : Fin n → ℂ` and `c`-periodic polynomial `Φ`. -/
theorem exists_linear_add_periodic_of_shift_sub_eq_const {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    {c : Fin n → ℂ} (hc : c ≠ 0) {m : ℕ} (hm : 1 ≤ m) {η : ℂ}
    (hshift : ∀ z : Fin n → ℂ,
      MvPolynomial.eval (z + (m : ℂ) • c) P - MvPolynomial.eval z P = η) :
    ∃ (a : Fin n → ℂ) (Φ : MvPolynomial (Fin n) ℂ),
      (∀ z : Fin n → ℂ, MvPolynomial.eval (z + c) Φ = MvPolynomial.eval z Φ) ∧
      ∀ z : Fin n → ℂ,
        MvPolynomial.eval z P = (∑ i : Fin n, a i * z i) + MvPolynomial.eval z Φ := by
  classical
  have hci : ∃ i₀ : Fin n, c i₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hc
    ext i
    exact h0 i
  obtain ⟨i₀, hi₀⟩ := hci
  let a : Fin n → ℂ := fun i ↦ if i = i₀ then η / ((m : ℂ) * c i₀) else 0
  let L : MvPolynomial (Fin n) ℂ := ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i
  let Φ : MvPolynomial (Fin n) ℂ := P - L
  have hL_eval : ∀ z : Fin n → ℂ, MvPolynomial.eval z L = ∑ i : Fin n, a i * z i := fun z ↦ by
    simp [L]
  have hLc : MvPolynomial.eval ((m : ℂ) • c) L = η := by
    rw [hL_eval]
    have hterm : ∀ i : Fin n, a i * ((m : ℂ) * c i) = if i = i₀ then η else 0 := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [a, ite_true]
        field_simp [hm0, hi₀]
      · simp [a, hi]
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hΦ_m : ∀ z : Fin n → ℂ, MvPolynomial.eval (z + (m : ℂ) • c) Φ = MvPolynomial.eval z Φ :=
    fun z ↦ by
      have hz := hshift z
      simp only [Φ, map_sub, hL_eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      have hsum_c : (∑ i : Fin n, a i * ((m : ℂ) * c i)) = η := by
        simpa [hL_eval] using hLc
      rw [hsum_c]
      linear_combination hz
  refine ⟨a, Φ, fun z ↦ ?_, fun z ↦ ?_⟩
  · let q : Polynomial ℂ :=
      MvPolynomial.eval₂ Polynomial.C
        (fun i ↦ Polynomial.C (z i) + Polynomial.C (c i) * Polynomial.X) Φ
    have hq_eval : ∀ t : ℂ, q.eval t = MvPolynomial.eval (z + t • c) Φ := fun t ↦ by
      dsimp only [q]
      rw [eval_eval₂_fin]
      have hvec : (fun i : Fin n ↦
          Polynomial.eval t (Polynomial.C (z i) + Polynomial.C (c i) * Polynomial.X)) =
          z + t • c := by
        ext i
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hvec]
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_per : ∀ t : ℂ, q.eval (t + (m : ℂ)) = q.eval t := fun t ↦ by
      rw [hq_eval, hq_eval, add_smul, ← add_assoc]
      exact hΦ_m (z + t • c)
    obtain ⟨b, hb⟩ := Polynomial.eq_C_of_shift_eq_self q hm0 hq_per
    have h1 := congrArg (fun p : Polynomial ℂ ↦ p.eval 1) hb
    have h0 := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) hb
    rw [hq_eval, one_smul] at h1
    rw [hq_eval, zero_smul, add_zero] at h0
    rw [h1, h0, Polynomial.eval_C, Polynomial.eval_C]
  · simp [Φ, hL_eval]

/-- A multivariate polynomial `P` satisfying `P(z + m • c) + P(z) = η` (`1 ≤ m`) is constant. -/
theorem eq_C_of_shift_add_eq_const {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (c : Fin n → ℂ) {m : ℕ} (hm : 1 ≤ m) {η : ℂ}
    (hshift : ∀ z : Fin n → ℂ,
      MvPolynomial.eval (z + (m : ℂ) • c) P + MvPolynomial.eval z P = η) :
    ∃ a : ℂ, P = MvPolynomial.C a := by
  have h2m : ∀ z : Fin n → ℂ,
      MvPolynomial.eval (z + ((2 * m : ℕ) : ℂ) • c) P = MvPolynomial.eval z P := fun z ↦ by
    have h1 := hshift (z + (m : ℂ) • c)
    have h2 := hshift z
    have hadd : z + ((2 * m : ℕ) : ℂ) • c = (z + (m : ℂ) • c) + (m : ℂ) • c := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hadd]
    linear_combination h1 - h2
  have hconst_val : ∀ z : Fin n → ℂ, MvPolynomial.eval z P = η / 2 := fun z ↦ by
    let q : Polynomial ℂ :=
      MvPolynomial.eval₂ Polynomial.C
        (fun i ↦ Polynomial.C (z i) + Polynomial.C (c i) * Polynomial.X) P
    have hq_eval : ∀ t : ℂ, q.eval t = MvPolynomial.eval (z + t • c) P := fun t ↦ by
      dsimp only [q]
      rw [eval_eval₂_fin]
      have hvec : (fun i : Fin n ↦
          Polynomial.eval t (Polynomial.C (z i) + Polynomial.C (c i) * Polynomial.X)) =
          z + t • c := by
        ext i
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hvec]
    have h2m0 : ((2 * m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_per : ∀ t : ℂ, q.eval (t + ((2 * m : ℕ) : ℂ)) = q.eval t := fun t ↦ by
      rw [hq_eval, hq_eval, add_smul, ← add_assoc]
      exact h2m (z + t • c)
    obtain ⟨b, hb⟩ := Polynomial.eq_C_of_shift_eq_self q h2m0 hq_per
    have hm_val := congrArg (fun p : Polynomial ℂ ↦ p.eval (m : ℂ)) hb
    have h0_val := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) hb
    rw [hq_eval] at hm_val
    rw [hq_eval, zero_smul, add_zero] at h0_val
    have hsum_z := hshift z
    rw [hm_val, h0_val, Polynomial.eval_C, Polynomial.eval_C] at hsum_z
    rw [h0_val, Polynomial.eval_C]
    linear_combination hsum_z / 2
  refine ⟨η / 2, MvPolynomial.funext fun z ↦ ?_⟩
  rw [hconst_val z, MvPolynomial.eval_C]

/-- **Partial differential rigidity for bivariate exponential polynomials**: if `1 ≤ k` and
`(partialDeriv 0)^[k] (exp ∘ eval · P) = C • (exp ∘ eval · P)`, then `P` is affine in `z 0`:
`P(z) = a₀ * z 0 + Q(z 1)` with `a₀ ^ k = C`. -/
theorem eq_affine_finTwo_of_iterate_partialDeriv_cexp {k : ℕ} (hk : 1 ≤ k)
    (P : MvPolynomial (Fin 2) ℂ) (C : ℂ)
    (hpd : ∀ z : Fin 2 → ℂ,
      (TauCeti.partialDeriv 0)^[k] (fun w ↦ Complex.exp (MvPolynomial.eval w P)) z =
        C * Complex.exp (MvPolynomial.eval z P)) :
    ∃ (a₀ : ℂ) (Q : Polynomial ℂ), a₀ ^ k = C ∧
      ∀ z : Fin 2 → ℂ, MvPolynomial.eval z P = a₀ * z 0 + Q.eval (z 1) := by
  let R : MvPolynomial (Fin 2) ℂ := MvPolynomial.pderiv 0 P
  have hiter_cexp : ∀ z₁ : ℂ, ∀ w : ℂ,
      iteratedDeriv k (fun s : ℂ ↦ Complex.exp (MvPolynomial.eval ![s, z₁] P)) w =
        ((TauCeti.partialDeriv 0)^[k] (fun u ↦ Complex.exp (MvPolynomial.eval u P))) ![w, z₁] := by
    intro z₁
    have hgen : ∀ j : ℕ, ∀ w : ℂ,
        iteratedDeriv j (fun s : ℂ ↦ Complex.exp (MvPolynomial.eval ![s, z₁] P)) w =
          ((TauCeti.partialDeriv 0)^[j]
            (fun u ↦ Complex.exp (MvPolynomial.eval u P))) ![w, z₁] := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro w
        have hdiff_exp : Differentiable ℂ
            (fun u : Fin 2 → ℂ ↦ Complex.exp (MvPolynomial.eval u P)) :=
          (MvPolynomial.differentiable_eval P).cexp
        rw [iteratedDeriv_succ, iterate_succ_apply',
          TauCeti.partialDeriv_eq_deriv_update
            (TauCeti.differentiable_iterate_partialDeriv hdiff_exp 0 j _) 0]
        simp only [Matrix.cons_val_zero]
        congr 1
        ext s
        have hupd : Function.update ![w, z₁] 0 s = ![s, z₁] := by
          ext i; fin_cases i <;> simp
        rw [hupd, ih s]
    exact hgen k
  have hR_pow : ∀ z : Fin 2 → ℂ, (MvPolynomial.eval z R) ^ k = C := by
    intro z
    let q : Polynomial ℂ :=
      MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (z 1)] P
    have hq_eval : ∀ s : ℂ, q.eval s = MvPolynomial.eval ![s, z 1] P := fun s ↦ by
      dsimp only [q]
      rw [eval_eval₂_fin]
      have hvec : (fun i : Fin 2 ↦
          Polynomial.eval s (![Polynomial.X, Polynomial.C (z 1)] i)) =
          ![s, z 1] := by
        ext i
        fin_cases i <;> simp
      rw [hvec]
    have hstep_C : (Polynomial.expPolyDerivStep q)^[k] 1 = Polynomial.C C := by
      apply Polynomial.funext
      intro w
      have h1 := Polynomial.iteratedDeriv_mul_cexp_eval q 1 k w
      simp only [Polynomial.eval_one, one_mul] at h1
      have h2 := hiter_cexp (z 1) w
      have hfn : (fun s : ℂ ↦ Complex.exp (Polynomial.eval s q)) =
          fun s : ℂ ↦ Complex.exp (MvPolynomial.eval ![s, z 1] P) := by
        ext s
        exact congrArg Complex.exp (hq_eval s)
      rw [hfn, h2, hpd ![w, z 1], ← hq_eval w] at h1
      have hmul := mul_right_cancel₀ (Complex.exp_ne_zero (q.eval w)) h1.symm
      simpa using hmul
    have hq_deg : q.natDegree ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h1 : 1 ≤ q.natDegree := by omega
      have hnd := (Polynomial.iterate_expPolyDerivStep_ne_zero_and_natDegree h1 one_ne_zero k).2
      rw [hstep_C, Polynomial.natDegree_C, Polynomial.natDegree_one, zero_add] at hnd
      have : k * (q.natDegree - 1) = 0 := hnd.symm
      rcases mul_eq_zero.mp this with hk0 | hq0
      · omega
      · omega
    have hq_aff : q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X := by
      conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hq_deg]
      ring
    have hq_deriv : Polynomial.derivative q = Polynomial.C (q.coeff 1) := by
      rw [hq_aff]
      simp
    have hstep_eval :
        ∀ j : ℕ, (Polynomial.expPolyDerivStep q)^[j] 1 = Polynomial.C ((q.coeff 1) ^ j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [iterate_succ_apply', ih, Polynomial.expPolyDerivStep, Polynomial.derivative_C,
          zero_add, hq_deriv, ← map_mul, pow_succ]
    have hcoeff_pow : (q.coeff 1) ^ k = C := by
      have := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) (hstep_eval k)
      rw [hstep_C, Polynomial.eval_C, Polynomial.eval_C] at this
      exact this.symm
    have hderiv_R : deriv (fun w : ℂ ↦ MvPolynomial.eval (Function.update z 0 w) P) (z 0) =
        MvPolynomial.eval z R := by
      have h := (MvPolynomial.hasDerivAt_eval_update P z 0 (z 0)).deriv
      rw [Function.update_eq_self] at h
      exact h
    have hline_eq : (fun w : ℂ ↦ MvPolynomial.eval (Function.update z 0 w) P) = q.eval := by
      ext w
      rw [hq_eval w]
      have hvec : Function.update z 0 w = ![w, z 1] := by
        ext i
        fin_cases i <;> simp
      rw [hvec]
    have hq_d : deriv q.eval (z 0) = q.coeff 1 := by
      rw [hq_aff]
      simp
    rw [← hderiv_R, hline_eq, hq_d]
    exact hcoeff_pow
  have hR_const : ∃ a₀ : ℂ, R = MvPolynomial.C a₀ := by
    refine ⟨MvPolynomial.eval 0 R, MvPolynomial.funext fun z ↦ ?_⟩
    let r0 : Polynomial ℂ :=
      MvPolynomial.eval₂ Polynomial.C (fun i ↦ Polynomial.C (z i) * Polynomial.X) R
    have hr0_eval : ∀ t : ℂ, r0.eval t = MvPolynomial.eval (t • z) R := fun t ↦ by
      dsimp only [r0]
      rw [eval_eval₂_fin]
      have hvec : (fun i : Fin 2 ↦ Polynomial.eval t (Polynomial.C (z i) * Polynomial.X)) =
          t • z := by
        ext i
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply,
          smul_eq_mul, mul_comm]
      rw [hvec]
    have hr0_pow : r0 ^ k = Polynomial.C C := by
      apply Polynomial.funext
      intro t
      rw [Polynomial.eval_pow, hr0_eval t, Polynomial.eval_C]
      exact hR_pow (t • z)
    have hr0_deg : r0.natDegree = 0 := by
      by_cases hC0 : C = 0
      · have hr0_0 : r0 ^ k = 0 := by simpa [hC0] using hr0_pow
        have := eq_zero_of_pow_eq_zero hr0_0
        simp [this]
      · have hr0_ne : r0 ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by omega)] at hr0_pow
          have h00 := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) hr0_pow
          simp at h00
          exact hC0 h00.symm
        have hdeg_pow : ∀ m : ℕ, (r0 ^ m).natDegree = m * r0.natDegree := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rcases eq_or_ne m 0 with rfl | hm0
            · simp
            · rw [pow_succ', Polynomial.natDegree_mul hr0_ne (pow_ne_zero m hr0_ne), ih]
              ring
        have hk_deg := hdeg_pow k
        rw [hr0_pow, Polynomial.natDegree_C] at hk_deg
        rcases mul_eq_zero.mp hk_deg.symm with hk0 | hd0
        · omega
        · exact hd0
    have heq := Polynomial.eq_C_of_natDegree_eq_zero hr0_deg
    have h1 := congrArg (fun p : Polynomial ℂ ↦ p.eval 1) heq
    have h0 := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) heq
    rw [hr0_eval 1, one_smul] at h1
    rw [hr0_eval 0, zero_smul] at h0
    rw [h1, h0, MvPolynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C]
  obtain ⟨a₀, ha₀⟩ := hR_const
  let Q : Polynomial ℂ :=
    MvPolynomial.eval₂ Polynomial.C ![(0 : Polynomial ℂ), Polynomial.X] P
  have hQ_eval : ∀ w : ℂ, Q.eval w = MvPolynomial.eval ![0, w] P := fun w ↦ by
    dsimp only [Q]
    rw [eval_eval₂_fin]
    have hvec : (fun i : Fin 2 ↦
        Polynomial.eval w (![(0 : Polynomial ℂ), Polynomial.X] i)) =
        ![0, w] := by
      ext i
      fin_cases i <;> simp
    rw [hvec]
  refine ⟨a₀, Q, ?_, fun z ↦ ?_⟩
  · have h := hR_pow 0
    rw [ha₀, MvPolynomial.eval_C] at h
    exact h
  · let g : ℂ → ℂ := fun x ↦ MvPolynomial.eval ![x, z 1] P - a₀ * x
    have hg_diff : Differentiable ℂ g := by
      have harg : Differentiable ℂ (fun x : ℂ ↦ ![x, z 1]) :=
        differentiable_pi.2 fun i ↦ by fin_cases i <;> simp
      exact ((MvPolynomial.differentiable_eval P).comp harg).sub (differentiable_id.const_mul a₀)
    have hg_deriv : ∀ x : ℂ, deriv g x = 0 := fun x ↦ by
      have h1 := MvPolynomial.hasDerivAt_eval_update P ![x, z 1] 0 x
      have hupd_eq : (fun w : ℂ ↦ MvPolynomial.eval (Function.update ![x, z 1] 0 w) P) =
          fun w : ℂ ↦ MvPolynomial.eval ![w, z 1] P := by
        ext w
        have hvec : Function.update ![x, z 1] 0 w = ![w, z 1] := by
          ext i
          fin_cases i <;> simp
        rw [hvec]
      rw [hupd_eq] at h1
      have h2 : HasDerivAt (fun w : ℂ ↦ a₀ * w) a₀ x := by
        simpa using (hasDerivAt_id x).const_mul a₀
      have hsub := h1.sub h2
      have hR_x : MvPolynomial.eval (Function.update ![x, z 1] 0 x) R = a₀ := by
        rw [ha₀, MvPolynomial.eval_C]
      rw [hR_x, sub_self] at hsub
      exact hsub.deriv
    have hconst := is_const_of_deriv_eq_zero hg_diff hg_deriv (z 0) 0
    have h0_eq : g 0 = Q.eval (z 1) := by simp [g, hQ_eval]
    have hz_eq : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
    have hgz : g (z 0) = MvPolynomial.eval z P - a₀ * z 0 := by simp [g, hz_eq]
    rw [hgz, h0_eq] at hconst
    linear_combination hconst

/-- Combined partial-differential and difference rigidity on `Fin 2 → ℂ`: if `1 ≤ k`, `1 ≤ m`,
`(partialDeriv 0)^[k] (exp ∘ eval · P) = C • (exp ∘ eval · P)`, and `P(z + m • c) - P(z) = η`,
then `P(z) = a₀ * z 0 + a₁ * z 1 + Φ₁(z 1)` where `a₀ ^ k = C`, `Φ₁(w + c 1) = Φ₁(w)`, and
`Φ₁` is constant whenever `c 1 ≠ 0`. -/
theorem eq_affine_add_periodic_finTwo_of_iterate_partialDeriv_cexp_and_shift {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (P : MvPolynomial (Fin 2) ℂ) (C : ℂ) (c : Fin 2 → ℂ) (η : ℂ)
    (hpd : ∀ z : Fin 2 → ℂ,
      (TauCeti.partialDeriv 0)^[k] (fun w ↦ Complex.exp (MvPolynomial.eval w P)) z =
        C * Complex.exp (MvPolynomial.eval z P))
    (hshift : ∀ z : Fin 2 → ℂ, MvPolynomial.eval (z + (m : ℂ) • c) P - MvPolynomial.eval z P = η) :
    ∃ (a₀ a₁ : ℂ) (Φ₁ : Polynomial ℂ), a₀ ^ k = C ∧
      (∀ w : ℂ, Φ₁.eval (w + c 1) = Φ₁.eval w) ∧
      (c 1 ≠ 0 → ∀ w : ℂ, Φ₁.eval w = Φ₁.eval 0) ∧
      ∀ z : Fin 2 → ℂ, MvPolynomial.eval z P = a₀ * z 0 + a₁ * z 1 + Φ₁.eval (z 1) := by
  obtain ⟨a₀, Q, ha₀, hPQ⟩ := eq_affine_finTwo_of_iterate_partialDeriv_cexp hk P C hpd
  have hQ_shift : ∀ w : ℂ, Q.eval (w + (m : ℂ) * c 1) - Q.eval w = η - a₀ * ((m : ℂ) * c 0) := by
    intro w
    have hadd : ![0, w] + (m : ℂ) • c = ![0 + (m : ℂ) * c 0, w + (m : ℂ) * c 1] := by
      ext i; fin_cases i <;> simp [smul_eq_mul]
    have h0 := hshift ![0, w]
    rw [hadd, hPQ, hPQ] at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add] at h0
    linear_combination h0
  by_cases hc1 : c 1 = 0
  · refine ⟨a₀, 0, Q, ha₀, fun w ↦ by simp [hc1], fun hne ↦ absurd hc1 hne, fun z ↦ ?_⟩
    rw [hPQ z]
    ring
  · have hmc1 : (m : ℂ) * c 1 ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hc1
    obtain ⟨a₁, b, hQ_lin⟩ := Polynomial.eq_linear_of_shift_sub_eq_const Q hmc1 hQ_shift
    refine ⟨a₀, a₁, Polynomial.C b, ha₀, fun _ ↦ by simp, fun _ _ ↦ by simp, fun z ↦ ?_⟩
    rw [hPQ z, hQ_lin]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

end MvPolynomial

/-! ### Section 3: Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- The iterated exponential `z ↦ exp (exp (z 0))` does not have finite growth order on
`Fin 1 → ℂ`, showing that finite order is not preserved by arbitrary composition. -/
theorem Complex.not_isFiniteOrderOn_cexp_cexp :
    ¬ Complex.IsFiniteOrderOn (fun z : Fin 1 → ℂ ↦ Complex.exp (Complex.exp (z 0))) := by
  intro h
  have hslice := h.line_slice 0 (fun _ ↦ 1)
  have heq : (fun t : ℂ ↦ Complex.exp (Complex.exp ((0 + t • fun _ : Fin 1 ↦ (1 : ℂ)) 0))) =
      fun t : ℂ ↦ Complex.exp (Complex.exp t) := by
    ext t; simp
  rw [heq] at hslice
  exact TauCeti.not_isFiniteOrder_cexp_cexp hslice

/-- The zero-freeness hypothesis is sharp in
`Differentiable.exists_eq_cexp_mvPolynomial_of_ne_zero`: the coordinate projection `z ↦ z 0` is
entire of finite order on `Fin 2 → ℂ` without being the exponential of a polynomial. -/
theorem Complex.not_exists_eq_cexp_mvPolynomial_without_ne_zero :
    ¬ ∃ P : MvPolynomial (Fin 2) ℂ,
      ∀ z : Fin 2 → ℂ, z 0 = Complex.exp (MvPolynomial.eval z P) := by
  rintro ⟨P, hP⟩
  exact Complex.exp_ne_zero (MvPolynomial.eval 0 P) (hP 0).symm

/-- Non-constancy of `c`-periodic polynomials in dimension `n ≥ 2`: for `c = ![1, 1]`, the
polynomial `(X 0 - X 1) ^ 2` is non-constant and invariant under translation by `c`. -/
theorem MvPolynomial.exists_nonconst_periodic_mvPolynomial_finTwo :
    ∃ Φ : MvPolynomial (Fin 2) ℂ, (∀ a : ℂ, Φ ≠ MvPolynomial.C a) ∧
      ∀ z : Fin 2 → ℂ, MvPolynomial.eval (z + ![1, 1]) Φ = MvPolynomial.eval z Φ := by
  refine ⟨(MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2, fun a ha ↦ ?_, fun z ↦ ?_⟩
  · have h0 := congrArg (MvPolynomial.eval ![0, 0]) ha
    have h1 := congrArg (MvPolynomial.eval ![1, 0]) ha
    simp only [map_pow, map_sub, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, MvPolynomial.eval_C,
      sub_zero, one_pow] at h0 h1
    rw [← h0] at h1
    norm_num at h1
  · simp only [map_pow, map_sub, MvPolynomial.eval_X, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring

end Witnesses
