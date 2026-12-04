/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Fin.Basic

/-!
# The Scalar Fejér--Riesz Factorization Theorem and Trigonometric Zero Factorization

This module formalizes univariate trigonometric polynomials on $\mathbb{R} / 2\pi\mathbb{Z}$,
their Hermitian coefficient characterization for real-valuedness, the scalar Fejér--Riesz
factorization theorem expressing any nonnegative real trigonometric polynomial of degree at most $N$
as $|p(e^{it})|^2$ for a complex polynomial $p \in \mathbb{C}[z]$ of degree at most $N$, and the
exact factorization of nontrivial nonnegative trigonometric polynomials into unit-circle sine
powers times a strictly positive trigonometric polynomial.

## Main declarations

* `Fourier.trigPolyEval`: evaluation $\sum_{k=-N}^{N} c_k e^{ikt}$ of a complex trigonometric
  polynomial of degree at most $N$, with `@[simp]` algebraic API (`trigPolyEval_zero`,
  `trigPolyEval_add`, `trigPolyEval_smul`), continuity (`continuous_trigPolyEval`),
  differentiability (`differentiable_trigPolyEval`), and $2\pi$-periodicity
  (`trigPolyEval_add_two_pi`).
* `Fourier.IsRealTrigPoly`, `Fourier.isRealTrigPoly_iff`,
  `Fourier.trigPolyEval_eq_ofReal_of_isRealTrigPoly`, `Fourier.fourierCoeff_trigPolyEval`,
  `Fourier.isRealTrigPoly_of_im_eq_zero`: Hermitian symmetry $c_{-k} = \overline{c_k}$ and its
  equivalence with real-valuedness on $\mathbb{R}$.
* `Fourier.realTrigPolyEval`, `Fourier.realTrigPolyEval_def`,
  `Fourier.ofReal_realTrigPolyEval_of_isRealTrigPoly`: real-part evaluation of a trigonometric
  polynomial.
* `Fourier.fejerRiesz_factorization`: the scalar Fejér--Riesz theorem: every real trigonometric
  polynomial of degree at most $N$ that is everywhere nonnegative on $\mathbb{R}$ equals
  $|p(e^{it})|^2$ for some $p \in \mathbb{C}[z]$ with $\deg p \le N$.
* `Fourier.nonneg_trigPoly_zero_factorization`: factorization of a nontrivial nonnegative real
  trigonometric polynomial into a product of factors $(2\sin((t - \theta_j)/2))^{2\nu_j}$ at its
  unit-circle zeros $0 \le \theta_1 < \dots < \theta_r < 2\pi$ times a strictly positive real
  trigonometric polynomial of degree at most $N - \sum_j \nu_j$.
-/

public section

open scoped ComplexConjugate Real

namespace Fourier

section TrigPoly

/-- Evaluation at `t : ℝ` of the complex trigonometric polynomial of degree at most `N` with
Fourier coefficients `c : ℤ → ℂ`, defined by
`∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * Complex.exp (Complex.I * k * t)`. -/
@[expose] noncomputable def trigPolyEval (N : ℕ) (c : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))

/-- Unfolding formula for `trigPolyEval`. -/
theorem trigPolyEval_def (N : ℕ) (c : ℤ → ℂ) (t : ℝ) :
    trigPolyEval N c t =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) :=
  rfl

@[simp]
theorem trigPolyEval_zero (N : ℕ) (t : ℝ) : trigPolyEval N 0 t = 0 := by
  simp [trigPolyEval]

@[simp]
theorem trigPolyEval_add (N : ℕ) (c₁ c₂ : ℤ → ℂ) (t : ℝ) :
    trigPolyEval N (c₁ + c₂) t = trigPolyEval N c₁ t + trigPolyEval N c₂ t := by
  simp [trigPolyEval, add_mul, Finset.sum_add_distrib]

@[simp]
theorem trigPolyEval_smul (N : ℕ) (a : ℂ) (c : ℤ → ℂ) (t : ℝ) :
    trigPolyEval N (a • c) t = a * trigPolyEval N c t := by
  simp [trigPolyEval, mul_assoc, Finset.mul_sum]

@[simp]
theorem trigPolyEval_real_smul (N : ℕ) (r : ℝ) (c : ℤ → ℂ) (t : ℝ) :
    trigPolyEval N (r • c) t = (r : ℂ) * trigPolyEval N c t := by
  simp [trigPolyEval, Complex.real_smul, mul_assoc, Finset.mul_sum]

@[simp]
theorem trigPolyEval_neg (N : ℕ) (c : ℤ → ℂ) (t : ℝ) :
    trigPolyEval N (-c) t = -trigPolyEval N c t := by
  simp [trigPolyEval]

@[simp]
theorem trigPolyEval_sub (N : ℕ) (c₁ c₂ : ℤ → ℂ) (t : ℝ) :
    trigPolyEval N (c₁ - c₂) t = trigPolyEval N c₁ t - trigPolyEval N c₂ t := by
  simp [trigPolyEval, sub_mul, Finset.sum_sub_distrib]

/-- Every trigonometric polynomial is continuous on `ℝ`. -/
theorem continuous_trigPolyEval (N : ℕ) (c : ℤ → ℂ) : Continuous (trigPolyEval N c) := by
  unfold trigPolyEval
  fun_prop

/-- Every trigonometric polynomial is differentiable on `ℝ`. -/
theorem differentiable_trigPolyEval (N : ℕ) (c : ℤ → ℂ) : Differentiable ℝ (trigPolyEval N c) := by
  unfold trigPolyEval
  fun_prop

private lemma exp_I_mul_int_mul_add_two_pi (k : ℤ) (t : ℝ) :
    Complex.exp (Complex.I * (k : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := by
  have harg : Complex.I * (k : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (k : ℂ) * (t : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp]
theorem trigPolyEval_add_two_pi (N : ℕ) (c : ℤ → ℂ) (t : ℝ) :
    trigPolyEval N c (t + 2 * Real.pi) = trigPolyEval N c t := by
  simp only [trigPolyEval, exp_I_mul_int_mul_add_two_pi]

/-- Every trigonometric polynomial is `2 * Real.pi`-periodic on `ℝ`. -/
theorem trigPolyEval_periodic (N : ℕ) (c : ℤ → ℂ) :
    Function.Periodic (trigPolyEval N c) (2 * Real.pi) :=
  trigPolyEval_add_two_pi N c

private lemma fourier_two_pi_coe_apply (k : ℤ) (t : ℝ) :
    fourier (T := 2 * Real.pi) k (t : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hpi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [hpi]

/-- Predicate asserting Hermitian symmetry `c (-k) = star (c k)` for all `-N ≤ k ≤ N`. -/
@[expose] def IsRealTrigPoly (N : ℕ) (c : ℤ → ℂ) : Prop :=
  ∀ k ∈ Finset.Icc (-(N : ℤ)) N, c (-k) = star (c k)

@[simp]
theorem isRealTrigPoly_iff (N : ℕ) (c : ℤ → ℂ) :
    IsRealTrigPoly N c ↔ ∀ k ∈ Finset.Icc (-(N : ℤ)) N, c (-k) = star (c k) :=
  Iff.rfl

private lemma star_exp_I_mul_int_mul_real (k : ℤ) (t : ℝ) :
    star (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) =
      Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * (t : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal, Int.cast_neg]
  ring

private lemma star_trigPolyEval_of_isRealTrigPoly {N : ℕ} {c : ℤ → ℂ}
    (h : IsRealTrigPoly N c) (t : ℝ) :
    star (trigPolyEval N c t) = trigPolyEval N c t := by
  simp only [trigPolyEval, star_sum, star_mul', star_exp_I_mul_int_mul_real]
  refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ _ k₂ _ hk
    exact neg_injective hk
  · intro k hk
    refine ⟨-k, ?_, neg_neg k⟩
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk
    rw [h k hk]

/-- If `c` satisfies Hermitian symmetry `IsRealTrigPoly N c`, then `trigPolyEval N c t` is real
for every `t : ℝ`. -/
theorem trigPolyEval_eq_ofReal_of_isRealTrigPoly {N : ℕ} {c : ℤ → ℂ}
    (h : IsRealTrigPoly N c) (t : ℝ) :
    trigPolyEval N c t = ((trigPolyEval N c t).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (star_trigPolyEval_of_isRealTrigPoly h t)).symm

private lemma integral_fourier_neg_mul_fourier (k n : ℤ) :
    (1 / (2 * Real.pi)) •
        ∫ x in (0 : ℝ)..2 * Real.pi,
          fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) *
            fourier (T := 2 * Real.pi) k (x : AddCircle (2 * Real.pi)) =
      if k = n then (1 : ℂ) else 0 := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hcoeff := fourierCoeff_eq_intervalIntegral (T := 2 * Real.pi)
    (fourier (T := 2 * Real.pi) k) n 0
  rw [zero_add] at hcoeff
  simp only [smul_eq_mul] at hcoeff
  rw [← hcoeff, fourierCoeff_fourier, Pi.single_apply]
  by_cases hkn : k = n <;> simp [hkn, eq_comm]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) MeasureTheory.volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) using 1
      ext x
      simp
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- The `n`-th Fourier coefficient of `trigPolyEval N c` on `[0, 2 * Real.pi]` equals `c n` for
`-N ≤ n ≤ N` and `0` otherwise. -/
theorem fourierCoeff_trigPolyEval (N : ℕ) (c : ℤ → ℂ) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (trigPolyEval N c) n =
      if n ∈ Finset.Icc (-(N : ℤ)) N then c n else 0 := by
  rw [fourierCoeffOn_eq_integral, sub_zero]
  have hcongr : ∀ x : ℝ,
      fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) • trigPolyEval N c x =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        c k * (fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) *
          fourier (T := 2 * Real.pi) k (x : AddCircle (2 * Real.pi))) := by
    intro x
    rw [trigPolyEval, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← fourier_two_pi_coe_apply]
    ring
  simp_rw [hcongr]
  rw [intervalIntegral_finset_sum]
  · simp only [intervalIntegral.integral_const_mul, Finset.smul_sum]
    have hterm : ∀ k ∈ Finset.Icc (-(N : ℤ)) N,
        (1 / (2 * Real.pi)) • (c k * ∫ x in (0 : ℝ)..2 * Real.pi,
          fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) *
            fourier (T := 2 * Real.pi) k (x : AddCircle (2 * Real.pi))) =
        if k = n then c k else 0 := by
      intro k _
      have hmul : (1 / (2 * Real.pi)) • (c k * ∫ x in (0 : ℝ)..2 * Real.pi,
          fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) *
            fourier (T := 2 * Real.pi) k (x : AddCircle (2 * Real.pi))) =
          c k * ((1 / (2 * Real.pi)) • ∫ x in (0 : ℝ)..2 * Real.pi,
            fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) *
              fourier (T := 2 * Real.pi) k (x : AddCircle (2 * Real.pi))) := by
        simp only [Complex.real_smul]
        ring
      rw [hmul, integral_fourier_neg_mul_fourier]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  · intro k _
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop

/-- Converse characterization: if `trigPolyEval N c t` has zero imaginary part for all `t : ℝ`,
then `c` satisfies Hermitian symmetry `IsRealTrigPoly N c`. -/
theorem isRealTrigPoly_of_im_eq_zero (N : ℕ) (c : ℤ → ℂ)
    (him : ∀ t : ℝ, (trigPolyEval N c t).im = 0) :
    IsRealTrigPoly N c := by
  let c' : ℤ → ℂ := fun k ↦ star (c (-k))
  have heval_eq : trigPolyEval N c' = trigPolyEval N c := by
    ext t
    have hconj : star (trigPolyEval N c t) = trigPolyEval N c t :=
      Complex.conj_eq_iff_im.mpr (him t)
    calc
      trigPolyEval N c' t
        = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            star (c (-k)) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := rfl
      _ = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            star (c k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) := by
          refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_Icc] at hk ⊢
            omega
          · intro k₁ _ k₂ _ hk
            exact neg_injective hk
          · intro k hk
            refine ⟨-k, ?_, neg_neg k⟩
            simp only [Finset.mem_Icc] at hk ⊢
            omega
          · intro k _
            rw [star_mul', star_exp_I_mul_int_mul_real, neg_neg]
      _ = star (trigPolyEval N c t) := by
          simp only [trigPolyEval, star_sum]
      _ = trigPolyEval N c t := hconj
  intro k hk
  have h1 := fourierCoeff_trigPolyEval N c k
  have h2 := fourierCoeff_trigPolyEval N c' k
  simp only [hk, ↓reduceIte, heval_eq] at h1 h2
  have hck : c k = star (c (-k)) := h1.symm.trans h2
  calc
    c (-k) = star (star (c (-k))) := (star_star _).symm
    _ = star (c k) := by rw [← hck]

/-- Real part of `trigPolyEval N c t`. -/
@[expose] noncomputable def realTrigPolyEval (N : ℕ) (c : ℤ → ℂ) (t : ℝ) : ℝ :=
  (trigPolyEval N c t).re

/-- Unfolding formula for `realTrigPolyEval`. -/
theorem realTrigPolyEval_def (N : ℕ) (c : ℤ → ℂ) (t : ℝ) :
    realTrigPolyEval N c t = (trigPolyEval N c t).re :=
  rfl

/-- Coercing `realTrigPolyEval N c t` to `ℂ` recovers `trigPolyEval N c t` when
`IsRealTrigPoly N c` holds. -/
theorem ofReal_realTrigPolyEval_of_isRealTrigPoly {N : ℕ} {c : ℤ → ℂ}
    (h : IsRealTrigPoly N c) (t : ℝ) :
    (realTrigPolyEval N c t : ℂ) = trigPolyEval N c t :=
  (trigPolyEval_eq_ofReal_of_isRealTrigPoly h t).symm

end TrigPoly

section FejerRieszHelpers

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private noncomputable def conjRecipPoly (d : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (star (P.coeff (d - j)))

private lemma eval_conjRecipPoly {d : ℕ} {P : Polynomial ℂ} (hdeg : P.natDegree ≤ d)
    {z : ℂ} (hz : z ≠ 0) :
    (conjRecipPoly d P).eval z = z ^ d * star (P.eval (star z)⁻¹) := by
  have heval : P.eval (star z)⁻¹ =
      ∑ j ∈ Finset.range (d + 1), P.coeff j * ((star z)⁻¹) ^ j :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (star z)⁻¹
  rw [heval, star_sum, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      z ^ d * star (P.coeff j * ((star z)⁻¹) ^ j) =
        star (P.coeff j) * z ^ (d - j) := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [star_mul', star_pow, star_inv₀, star_star, inv_pow]
    have hpow : z ^ d = z ^ (d - j) * z ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjd]
    rw [hpow]
    have hzj : z ^ j ≠ 0 := pow_ne_zero j hz
    calc
      z ^ (d - j) * z ^ j * (star (P.coeff j) * (z ^ j)⁻¹)
        = star (P.coeff j) * z ^ (d - j) * (z ^ j * (z ^ j)⁻¹) := by ring
      _ = star (P.coeff j) * z ^ (d - j) := by rw [mul_inv_cancel₀ hzj, mul_one]
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_range_reflect (fun j ↦ star (P.coeff j) * z ^ (d - j)) (d + 1)]
  simp only [conjRecipPoly, poly_eval_sum, Polynomial.eval_monomial]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : d + 1 - 1 - j = d - j := by omega
  rw [hsub, Nat.sub_sub_self hjd]

private noncomputable def trigToLaurentPoly (m : ℕ) (c : ℤ → ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (2 * m + 1), Polynomial.monomial j (c ((j : ℤ) - m))

private lemma coeff_trigToLaurentPoly (m : ℕ) (c : ℤ → ℂ) (j : ℕ) :
    (trigToLaurentPoly m c).coeff j = if j ≤ 2 * m then c ((j : ℤ) - m) else 0 := by
  simp only [trigToLaurentPoly, poly_coeff_sum, Polynomial.coeff_monomial]
  by_cases hj : j ≤ 2 * m
  · have hmem : j ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro b _ hbj
      simp [hbj]
    · intro hnotmem
      exact absurd hmem hnotmem
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hb' : b ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hne : b ≠ j := fun h ↦ hj (h ▸ hb')
    simp [hne]

private lemma natDegree_trigToLaurentPoly_le (m : ℕ) (c : ℤ → ℂ) :
    (trigToLaurentPoly m c).natDegree ≤ 2 * m := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
  rw [coeff_trigToLaurentPoly]
  have hnot : ¬ j ≤ 2 * m := not_le.mpr hj
  simp [hnot]

private lemma natDegree_trigToLaurentPoly_eq {m : ℕ} {c : ℤ → ℂ} (hm : c (m : ℤ) ≠ 0) :
    (trigToLaurentPoly m c).natDegree = 2 * m := by
  refine le_antisymm (natDegree_trigToLaurentPoly_le m c) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [coeff_trigToLaurentPoly]
  simp only [le_refl, ↓reduceIte]
  have hidx : ((2 * m : ℕ) : ℤ) - m = (m : ℤ) := by omega
  rwa [hidx]

private lemma trigToLaurentPoly_ne_zero {m : ℕ} {c : ℤ → ℂ} (hm : c (m : ℤ) ≠ 0) :
    trigToLaurentPoly m c ≠ 0 := by
  intro h0
  have hcoeff := congr_arg (fun P : Polynomial ℂ ↦ P.coeff (2 * m)) h0
  rw [coeff_trigToLaurentPoly, Polynomial.coeff_zero] at hcoeff
  simp only [le_refl, ↓reduceIte] at hcoeff
  have hidx : ((2 * m : ℕ) : ℤ) - m = (m : ℤ) := by omega
  rw [hidx] at hcoeff
  exact hm hcoeff

private lemma eval_zero_trigToLaurentPoly (m : ℕ) (c : ℤ → ℂ) :
    (trigToLaurentPoly m c).eval 0 = c (-(m : ℤ)) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_trigToLaurentPoly]
  simp

private lemma eval_exp_trigToLaurentPoly (m : ℕ) (c : ℤ → ℂ) (t : ℝ) :
    (trigToLaurentPoly m c).eval (Complex.exp (Complex.I * (t : ℂ))) =
      Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) * trigPolyEval m c t := by
  simp only [trigToLaurentPoly, trigPolyEval, poly_eval_sum,
    Polynomial.eval_monomial, Finset.mul_sum]
  refine Finset.sum_bij (fun j _ ↦ (j : ℤ) - m) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨(k + m).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro j _
    rw [← Complex.exp_nat_mul]
    have hmul : Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) *
        (c ((j : ℤ) - m) * Complex.exp (Complex.I * (((j : ℤ) - m : ℤ) : ℂ) * (t : ℂ))) =
        c ((j : ℤ) - m) * (Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (((j : ℤ) - m : ℤ) : ℂ) * (t : ℂ))) := by ring
    rw [hmul, ← Complex.exp_add]
    congr 2
    push_cast
    ring

private lemma conjRecipPoly_trigToLaurentPoly {m : ℕ} {c : ℤ → ℂ} (hreal : IsRealTrigPoly m c) :
    conjRecipPoly (2 * m) (trigToLaurentPoly m c) = trigToLaurentPoly m c := by
  ext j
  simp only [conjRecipPoly, poly_coeff_sum, Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [coeff_trigToLaurentPoly]
  by_cases hj : j ≤ 2 * m
  · have hmem : j ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    rw [Finset.sum_eq_single j]
    · simp only [hj, ↓reduceIte]
      rw [coeff_trigToLaurentPoly]
      have hsub_le : 2 * m - j ≤ 2 * m := Nat.sub_le _ _
      simp only [hsub_le, ↓reduceIte]
      have hidx : (((2 * m - j : ℕ) : ℤ) - m) = -((j : ℤ) - m) := by omega
      have hmem_icc : ((j : ℤ) - m) ∈ Finset.Icc (-(m : ℤ)) m := by
        simp only [Finset.mem_Icc]
        omega
      rw [hidx, hreal _ hmem_icc, star_star]
    · intro b _ hbj
      simp [hbj]
    · intro hnotmem
      exact absurd hmem hnotmem
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hb' : b ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hne : b ≠ j := fun h ↦ hj (h ▸ hb')
    simp [hne]

private lemma self_inversive_trigToLaurentPoly {m : ℕ} {c : ℤ → ℂ}
    (hreal : IsRealTrigPoly m c) {z : ℂ} (hz : z ≠ 0) :
    z ^ (2 * m) * star ((trigToLaurentPoly m c).eval (star z)⁻¹) =
      (trigToLaurentPoly m c).eval z := by
  rw [← eval_conjRecipPoly (natDegree_trigToLaurentPoly_le m c) hz,
    conjRecipPoly_trigToLaurentPoly hreal]

private noncomputable def invConj (z : ℂ) : ℂ := (star z)⁻¹

private lemma invConj_invConj (z : ℂ) : invConj (invConj z) = z := by
  simp [invConj]

private lemma invConj_ne_zero {z : ℂ} (hz : z ≠ 0) : invConj z ≠ 0 := by
  simp [invConj, hz]

private lemma norm_invConj (z : ℂ) : ‖invConj z‖ = ‖z‖⁻¹ := by
  simp [invConj]

private lemma invConj_eq_self_iff {z : ℂ} (hz : z ≠ 0) : invConj z = z ↔ ‖z‖ = 1 := by
  simp only [invConj]
  constructor
  · intro h
    have hstar : star z ≠ 0 := star_ne_zero.mpr hz
    have h1 : (star z)⁻¹ * star z = z * star z := congr_arg (· * star z) h
    rw [inv_mul_cancel₀ hstar, Complex.star_def, Complex.mul_conj'] at h1
    have hsq_real : ‖z‖ ^ 2 = 1 :=
      Complex.ofReal_injective (by simpa using h1.symm : ((‖z‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ))
    nlinarith [norm_nonneg z]
  · intro hnorm
    have hmul : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hnorm]
      simp
    exact inv_eq_of_mul_eq_one_left (mul_comm z (star z) ▸ hmul)

private lemma pow_dvd_trigToLaurentPoly_invConj {m : ℕ} {c : ℤ → ℂ}
    (hreal : IsRealTrigPoly m c) (hm : c (m : ℤ) ≠ 0) {α : ℂ} (hα : α ≠ 0) {k : ℕ}
    (hdvd : (Polynomial.X - Polynomial.C α) ^ k ∣ trigToLaurentPoly m c) :
    (Polynomial.X - Polynomial.C (invConj α)) ^ k ∣ trigToLaurentPoly m c := by
  set P := trigToLaurentPoly m c
  obtain ⟨Q, hPQ⟩ := hdvd
  have hP0 : P ≠ 0 := trigToLaurentPoly_ne_zero hm
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hPQ ▸ hP0)
  have hdegP : P.natDegree = 2 * m := natDegree_trigToLaurentPoly_eq hm
  have hdeg_add : 2 * m = k + Q.natDegree := by
    rw [← hdegP, hPQ, Polynomial.natDegree_mul (pow_ne_zero k (Polynomial.X_sub_C_ne_zero α)) hQ0,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hQdeg : Q.natDegree ≤ 2 * m - k := by omega
  let Q' : Polynomial ℂ := Polynomial.C ((-star α) ^ k) * conjRecipPoly (2 * m - k) Q
  refine ⟨Q', ?_⟩
  have hinf : Set.Infinite {z : ℂ | z ≠ 0} := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)) ?_ ?_
    · intro a b hab
      exact Nat.succ.inj (Nat.cast_injective hab)
    · intro n
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  refine Polynomial.eq_of_infinite_eval_eq P ((Polynomial.X - Polynomial.C (invConj α)) ^ k * Q')
    (hinf.mono fun z hz ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hz
  have hself := self_inversive_trigToLaurentPoly hreal hz
  have hQ_recip := eval_conjRecipPoly hQdeg hz
  have hfactor : z * star (invConj z - α) = (-star α) * (z - invConj α) := by
    have hstarα : star α ≠ 0 := star_ne_zero.mpr hα
    simp only [invConj]
    rw [star_sub, star_inv₀, star_star, mul_sub, mul_inv_cancel₀ hz, mul_sub, neg_mul, neg_mul,
      mul_inv_cancel₀ hstarα]
    ring
  calc
    P.eval z = z ^ (2 * m) * star (P.eval (invConj z)) := hself.symm
    _ = z ^ (2 * m) * star (((invConj z - α) ^ k) * Q.eval (invConj z)) := by
        rw [hPQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
    _ = (z * star (invConj z - α)) ^ k * (z ^ (2 * m - k) * star (Q.eval (invConj z))) := by
        rw [star_mul', star_pow, mul_pow]
        have hpow : z ^ (2 * m) = z ^ k * z ^ (2 * m - k) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega : k ≤ 2 * m)]
        rw [hpow]
        ring
    _ = ((-star α) * (z - invConj α)) ^ k * (conjRecipPoly (2 * m - k) Q).eval z := by
        rw [hfactor]
        dsimp only [invConj]
        rw [← hQ_recip]
    _ = ((Polynomial.X - Polynomial.C (invConj α)) ^ k * Q').eval z := by
        simp only [Q', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, mul_pow]
        ring

private lemma rootMultiplicity_trigToLaurentPoly_invConj {m : ℕ} {c : ℤ → ℂ}
    (hreal : IsRealTrigPoly m c) (hm : c (m : ℤ) ≠ 0) {α : ℂ} (hα : α ≠ 0) :
    (trigToLaurentPoly m c).rootMultiplicity (invConj α) =
      (trigToLaurentPoly m c).rootMultiplicity α := by
  have hP0 : trigToLaurentPoly m c ≠ 0 := trigToLaurentPoly_ne_zero hm
  refine le_antisymm ?_ ?_
  · have hdvd := Polynomial.pow_rootMultiplicity_dvd (trigToLaurentPoly m c) (invConj α)
    have hdvd' := pow_dvd_trigToLaurentPoly_invConj hreal hm (invConj_ne_zero hα) hdvd
    rw [invConj_invConj] at hdvd'
    exact (Polynomial.le_rootMultiplicity_iff hP0).mpr hdvd'
  · have hdvd := Polynomial.pow_rootMultiplicity_dvd (trigToLaurentPoly m c) α
    have hdvd' := pow_dvd_trigToLaurentPoly_invConj hreal hm hα hdvd
    exact (Polynomial.le_rootMultiplicity_iff hP0).mpr hdvd'

private lemma exp_I_mul_sub_exp_I_mul (t θ : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * (((t + θ) / 2 : ℝ) : ℂ)) *
        (2 * Complex.I * (Real.sin ((t - θ) / 2) : ℂ)) := by
  have h1 : Complex.I * (t : ℂ) =
      Complex.I * (((t + θ) / 2 : ℝ) : ℂ) + Complex.I * (((t - θ) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have h2 : Complex.I * (θ : ℂ) =
      Complex.I * (((t + θ) / 2 : ℝ) : ℂ) + -(Complex.I * (((t - θ) / 2 : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_sub]
  congr 1
  rw [Complex.ofReal_sin, Complex.sin]
  have h1' : -(((t - θ) / 2 : ℝ) : ℂ) * Complex.I = -(Complex.I * (((t - θ) / 2 : ℝ) : ℂ)) := by
    ring
  have h2' : (((t - θ) / 2 : ℝ) : ℂ) * Complex.I = Complex.I * (((t - θ) / 2 : ℝ) : ℂ) := by
    ring
  rw [h1', h2']
  set E₁ := Complex.exp (Complex.I * (((t - θ) / 2 : ℝ) : ℂ))
  set E₂ := Complex.exp (-(Complex.I * (((t - θ) / 2 : ℝ) : ℂ)))
  calc
    E₁ - E₂ = (E₂ - E₁) * (-1) := by ring
    _ = (E₂ - E₁) * (Complex.I * Complex.I) := by rw [Complex.I_mul_I]
    _ = 2 * Complex.I * ((E₂ - E₁) * Complex.I / 2) := by ring

private lemma even_rootMultiplicity_of_norm_eq_one {m : ℕ} {c : ℤ → ℂ}
    (hreal : IsRealTrigPoly m c) (hm : c (m : ℤ) ≠ 0)
    (hnonneg : ∀ t : ℝ, 0 ≤ realTrigPolyEval m c t) {α : ℂ} (hα : ‖α‖ = 1) :
    Even ((trigToLaurentPoly m c).rootMultiplicity α) := by
  by_contra hnot_even
  have hodd : Odd ((trigToLaurentPoly m c).rootMultiplicity α) := Nat.not_even_iff_odd.mp hnot_even
  set P := trigToLaurentPoly m c
  set k := P.rootMultiplicity α
  have hP0 : P ≠ 0 := trigToLaurentPoly_ne_zero hm
  obtain ⟨R, hPR, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 α
  have hRα : R.eval α ≠ 0 := fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  set θ : ℝ := Complex.arg α
  have hexpθ : Complex.exp (Complex.I * (θ : ℂ)) = α := by
    have hnorm_arg := Complex.norm_mul_exp_arg_mul_I α
    rw [hα, Complex.ofReal_one, one_mul, mul_comm] at hnorm_arg
    exact hnorm_arg
  let g : ℝ → ℂ := fun t ↦
    Complex.I ^ k *
      Complex.exp (Complex.I * (((k : ℝ) * ((t + θ) / 2) - (m : ℝ) * t : ℝ) : ℂ)) *
      R.eval (Complex.exp (Complex.I * (t : ℂ)))
  have hfactor_eval : ∀ t : ℝ,
      (realTrigPolyEval m c t : ℂ) =
        (((2 * Real.sin ((t - θ) / 2)) ^ k : ℝ) : ℂ) * g t := by
    intro t
    have h1 := ofReal_realTrigPolyEval_of_isRealTrigPoly hreal t
    have h2 := eval_exp_trigToLaurentPoly m c t
    have hP_eval : P.eval (Complex.exp (Complex.I * (t : ℂ))) =
        (Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (θ : ℂ))) ^ k *
          R.eval (Complex.exp (Complex.I * (t : ℂ))) := by
      rw [hexpθ, hPR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
    rw [exp_I_mul_sub_exp_I_mul] at hP_eval
    have hexp_ne : Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    apply mul_left_cancel₀ hexp_ne
    rw [h1, ← h2, hP_eval]
    simp only [g, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_pow,
      ← Complex.exp_nat_mul]
    have hexp_prod : Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (((k : ℝ) * ((t + θ) / 2) - (m : ℝ) * t : ℝ) : ℂ)) =
        Complex.exp ((k : ℂ) * (Complex.I * (((t + θ) / 2 : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      Complex.exp ((k : ℂ) * (Complex.I * (((t + θ) / 2 : ℝ) : ℂ))) *
          ((2 : ℂ) ^ k * Complex.I ^ k * (Real.sin ((t - θ) / 2) : ℂ) ^ k) *
          R.eval (Complex.exp (Complex.I * (t : ℂ)))
        = (2 : ℂ) ^ k * (Real.sin ((t - θ) / 2) : ℂ) ^ k *
            (Complex.I ^ k *
              Complex.exp ((k : ℂ) * (Complex.I * (((t + θ) / 2 : ℝ) : ℂ))) *
              R.eval (Complex.exp (Complex.I * (t : ℂ)))) := by ring
      _ = Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) *
            ((2 : ℂ) ^ k * (Real.sin ((t - θ) / 2) : ℂ) ^ k *
              (Complex.I ^ k *
                Complex.exp (Complex.I * (((k : ℝ) * ((t + θ) / 2) - (m : ℝ) * t : ℝ) : ℂ)) *
                R.eval (Complex.exp (Complex.I * (t : ℂ))))) := by
          rw [← hexp_prod]
          ring
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hgθ_ne : g θ ≠ 0 := by
    dsimp only [g]
    rw [hexpθ]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero k Complex.I_ne_zero) (Complex.exp_ne_zero _)) hRα
  have hg_im_zero_near : ∀ t : ℝ, 0 < |t - θ| → |t - θ| < Real.pi → (g t).im = 0 := by
    intro t hpos hlt
    have hfac := congr_arg Complex.im (hfactor_eval t)
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero] at hfac
    have hsin_ne : (2 * Real.sin ((t - θ) / 2)) ^ k ≠ 0 := by
      refine pow_ne_zero k (mul_ne_zero two_ne_zero ?_)
      rcases lt_or_gt_of_ne (abs_pos.mp hpos) with hneg | hpos'
      · have h1 : -Real.pi < (t - θ) / 2 := by
          have := (abs_lt.mp hlt).1
          linarith
        have h2 : (t - θ) / 2 < 0 := by linarith
        exact (Real.sin_neg_of_neg_of_neg_pi_lt h2 h1).ne
      · have h1 : 0 < (t - θ) / 2 := by linarith
        have h2 : (t - θ) / 2 < Real.pi := by
          have := (abs_lt.mp hlt).2
          linarith
        exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
    exact (mul_eq_zero.mp hfac.symm).resolve_left hsin_ne
  have hgθ_im : (g θ).im = 0 := by
    have htend : Filter.Tendsto (fun n : ℕ ↦ (g (θ + 1 / (((n + 1 : ℕ) : ℝ) + 1))).im)
        Filter.atTop (nhds (g θ).im) := by
      refine (Complex.continuous_im.continuousAt.tendsto.comp ?_)
      refine hg_cont.continuousAt.tendsto.comp ?_
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1))
          Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.add h0
    have hev : ∀ n : ℕ, (g (θ + 1 / (((n + 1 : ℕ) : ℝ) + 1))).im = 0 := by
      intro n
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
      have hdiff : θ + 1 / (((n + 1 : ℕ) : ℝ) + 1) - θ =
          1 / (((n + 1 : ℕ) : ℝ) + 1) := add_sub_cancel_left _ _
      refine hg_im_zero_near _ ?_ ?_
      · rw [hdiff, abs_of_pos (one_div_pos.mpr hn_pos)]
        exact one_div_pos.mpr hn_pos
      · rw [hdiff, abs_of_pos (one_div_pos.mpr hn_pos)]
        have h1 : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) < 1 := by
          rw [div_lt_one hn_pos]
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith [Real.two_le_pi]
    simp_rw [hev] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hgθ_re_ne : (g θ).re ≠ 0 := by
    intro hre
    exact hgθ_ne (Complex.ext hre hgθ_im)
  have hcont_re : ContinuousAt (fun t : ℝ ↦ (g t).re) θ :=
    Complex.continuous_re.continuousAt.comp hg_cont.continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont_re (|(g θ).re| / 2)
    (half_pos (abs_pos.mpr hgθ_re_ne))
  set δ : ℝ := min δ₀ (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos Real.pi_pos)
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_le_pi : δ ≤ Real.pi / 2 := min_le_right _ _
  have hreal_factor : ∀ t : ℝ,
      realTrigPolyEval m c t = (2 * Real.sin ((t - θ) / 2)) ^ k * (g t).re := by
    intro t
    have h := congr_arg Complex.re (hfactor_eval t)
    rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at h
    exact h
  have hsign_near : ∀ t : ℝ, |t - θ| < δ →
      ((0 < (g θ).re → 0 < (g t).re) ∧ ((g θ).re < 0 → (g t).re < 0)) := by
    intro t ht
    have hdist : dist t θ < δ₀ := by
      rw [Real.dist_eq]
      exact lt_of_lt_of_le ht hδ_le_δ₀
    have hdiff := hδ₀ hdist
    rw [Real.dist_eq, abs_lt] at hdiff
    constructor
    · intro hpos_re
      rw [abs_of_pos hpos_re] at hdiff
      linarith
    · intro hneg_re
      rw [abs_of_neg hneg_re] at hdiff
      linarith
  set t₁ : ℝ := θ + δ / 2
  set t₂ : ℝ := θ - δ / 2
  have ht₁_abs : |t₁ - θ| < δ := by
    have : t₁ - θ = δ / 2 := add_sub_cancel_left _ _
    rw [this, abs_of_pos (half_pos hδ_pos)]
    linarith
  have ht₂_abs : |t₂ - θ| < δ := by
    have : t₂ - θ = -(δ / 2) := by ring
    rw [this, abs_neg, abs_of_pos (half_pos hδ_pos)]
    linarith
  have hsin₁_pos : 0 < (2 * Real.sin ((t₁ - θ) / 2)) ^ k := by
    refine pow_pos (mul_pos two_pos ?_) k
    have h1 : 0 < (t₁ - θ) / 2 := by
      have : t₁ - θ = δ / 2 := add_sub_cancel_left _ _
      linarith
    have h2 : (t₁ - θ) / 2 < Real.pi := by
      have : t₁ - θ = δ / 2 := add_sub_cancel_left _ _
      linarith [Real.pi_pos]
    exact Real.sin_pos_of_pos_of_lt_pi h1 h2
  have hsin₂_neg : (2 * Real.sin ((t₂ - θ) / 2)) ^ k < 0 := by
    refine hodd.pow_neg (mul_neg_of_pos_of_neg two_pos ?_)
    have h1 : (t₂ - θ) / 2 < 0 := by
      have : t₂ - θ = -(δ / 2) := by ring
      linarith
    have h2 : -Real.pi < (t₂ - θ) / 2 := by
      have : t₂ - θ = -(δ / 2) := by ring
      linarith [Real.pi_pos]
    exact Real.sin_neg_of_neg_of_neg_pi_lt h1 h2
  rcases lt_or_gt_of_ne hgθ_re_ne with hneg_re | hpos_re
  · have hg₁_neg : (g t₁).re < 0 := (hsign_near t₁ ht₁_abs).2 hneg_re
    have heval₁ : realTrigPolyEval m c t₁ < 0 := by
      rw [hreal_factor t₁]
      exact mul_neg_of_pos_of_neg hsin₁_pos hg₁_neg
    linarith [hnonneg t₁]
  · have hg₂_pos : 0 < (g t₂).re := (hsign_near t₂ ht₂_abs).1 hpos_re
    have heval₂ : realTrigPolyEval m c t₂ < 0 := by
      rw [hreal_factor t₂]
      exact mul_neg_of_neg_of_pos hsin₂_neg hg₂_pos
    linarith [hnonneg t₂]

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']
  push_cast
  rfl

private lemma mul_star_eq_one_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    w * star w = 1 := by
  rw [mul_star_eq_ofReal_norm_sq, hw]
  simp

private lemma sum_toFinset_replicate_count (s : Multiset ℂ) :
    ∑ a ∈ s.toFinset, Multiset.replicate (s.count a) a = s := by
  ext x
  rw [Multiset.count_sum']
  simp only [Multiset.count_replicate, Finset.sum_ite_eq', Multiset.mem_toFinset]
  split_ifs with hx
  · rfl
  · exact (Multiset.count_eq_zero.mpr hx).symm

private lemma multiset_map_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → Multiset ℂ) (g : ℂ → ℂ) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma exp_I_mul_eq_iff_of_mem_Ico {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (ht₂ : t₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    Complex.exp (Complex.I * (t₁ : ℂ)) = Complex.exp (Complex.I * (t₂ : ℂ)) ↔ t₁ = t₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hexp : Complex.exp (((t₁ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((t₂ : ℝ) : ℂ) * Complex.I) := by
    simpa [mul_comm Complex.I] using h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_real : t₁ = t₂ + (k : ℝ) * (2 * Real.pi) := by
    have h1 := congr_arg Complex.im hk
    have him_left : (((t₁ : ℝ) : ℂ) * Complex.I).im = t₁ := by
      simp [Complex.mul_im]
    have him_right : (((t₂ : ℝ) : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im =
        t₂ + (k : ℝ) * (2 * Real.pi) := by
      simp [Complex.mul_im]
    rwa [him_left, him_right] at h1
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hkneg | hkpos
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
      nlinarith [ht₁.1, ht₂.2, Real.pi_pos]
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hkpos
      nlinarith [ht₁.2, ht₂.1, Real.pi_pos]
  subst hk0
  rw [Int.cast_zero, zero_mul, add_zero] at hk_real
  exact hk_real

private lemma exists_exp_eval_ne_zero {q : Polynomial ℂ} (hq : q ≠ 0) :
    ∃ t : ℝ, q.eval (Complex.exp (Complex.I * (t : ℂ))) ≠ 0 := by
  by_contra! hall
  have hmem_Ico : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    intro n
    refine ⟨by positivity, ?_⟩
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    linarith [Real.two_le_pi]
  have hinf : Set.Infinite {z : ℂ | q.eval z = 0} := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ Complex.exp (Complex.I * (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ))) ?_ ?_
    · intro a b hab
      have hab_real : (1 : ℝ) / ((a : ℝ) + 1) = 1 / ((b : ℝ) + 1) :=
        (exp_I_mul_eq_iff_of_mem_Ico (hmem_Ico a) (hmem_Ico b)).mp hab
      have hab_den : (a : ℝ) + 1 = (b : ℝ) + 1 := inv_injective (by simpa using hab_real)
      exact Nat.cast_injective (add_right_cancel hab_den)
    · intro n
      exact hall _
  have hfin : {z : ℂ | q.eval z = 0}.Finite :=
    Set.Finite.subset (q.rootSet_finite ℂ) fun z hz ↦ (Polynomial.mem_rootSet_of_ne hq).mpr hz
  exact hinf hfin

private lemma fejerRiesz_factorization_of_leading_ne_zero {m : ℕ} {c : ℤ → ℂ}
    (hreal : IsRealTrigPoly m c) (hm : c (m : ℤ) ≠ 0)
    (hnonneg : ∀ t : ℝ, 0 ≤ realTrigPolyEval m c t) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ m ∧
      ∀ t : ℝ, realTrigPolyEval m c t =
        ‖p.eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ 2 := by
  classical
  set P := trigToLaurentPoly m c
  have hP0 : P ≠ 0 := trigToLaurentPoly_ne_zero hm
  have hdegP : P.natDegree = 2 * m := natDegree_trigToLaurentPoly_eq hm
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hP_zero_ne : P.eval 0 ≠ 0 := by
    rw [eval_zero_trigToLaurentPoly]
    have hm_mem : (m : ℤ) ∈ Finset.Icc (-(m : ℤ)) m := by simp
    rw [hreal (m : ℤ) hm_mem]
    exact star_ne_zero.mpr hm
  have hroot_ne_zero : ∀ α ∈ P.roots, α ≠ 0 := by
    intro α hα h0
    rw [h0, Polynomial.mem_roots hP0, Polynomial.IsRoot] at hα
    exact hP_zero_ne hα
  let S_roots : Finset ℂ := P.roots.toFinset
  let S_in : Finset ℂ := S_roots.filter (fun α ↦ ‖α‖ < 1)
  let S_out : Finset ℂ := S_roots.filter (fun α ↦ 1 < ‖α‖)
  let S_unit : Finset ℂ := S_roots.filter (fun α ↦ ‖α‖ = 1)
  have hS_in_out : ∀ α ∈ S_in, invConj α ∈ S_out := by
    intro α hα
    simp only [S_in, S_out, S_roots, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots hP0, Polynomial.IsRoot] at hα ⊢
    have hα0 : α ≠ 0 := hroot_ne_zero α ((Polynomial.mem_roots hP0).mpr hα.1)
    have hmult := rootMultiplicity_trigToLaurentPoly_invConj hreal hm hα0
    have hmem_inv : invConj α ∈ P.roots := by
      rw [← Multiset.count_pos, Polynomial.count_roots, hmult, ← Polynomial.count_roots,
        Multiset.count_pos]
      exact (Polynomial.mem_roots hP0).mpr hα.1
    refine ⟨(Polynomial.mem_roots hP0).mp hmem_inv, ?_⟩
    rw [norm_invConj]
    exact one_lt_inv₀ (norm_pos_iff.mpr hα0) |>.mpr hα.2
  have hS_out_in : ∀ β ∈ S_out, invConj β ∈ S_in := by
    intro β hβ
    simp only [S_in, S_out, S_roots, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots hP0, Polynomial.IsRoot] at hβ ⊢
    have hβ0 : β ≠ 0 := hroot_ne_zero β ((Polynomial.mem_roots hP0).mpr hβ.1)
    have hmult := rootMultiplicity_trigToLaurentPoly_invConj hreal hm hβ0
    have hmem_inv : invConj β ∈ P.roots := by
      rw [← Multiset.count_pos, Polynomial.count_roots, hmult, ← Polynomial.count_roots,
        Multiset.count_pos]
      exact (Polynomial.mem_roots hP0).mpr hβ.1
    refine ⟨(Polynomial.mem_roots hP0).mp hmem_inv, ?_⟩
    rw [norm_invConj]
    exact inv_lt_one_of_one_lt₀ hβ.2
  let M_roots : Multiset ℂ :=
    (∑ α ∈ S_in, Multiset.replicate (P.rootMultiplicity α) α) +
    (∑ α ∈ S_unit, Multiset.replicate (P.rootMultiplicity α / 2) α)
  have hM_pair : M_roots + M_roots.map invConj = P.roots := by
    have hmap_in : (∑ α ∈ S_in, Multiset.replicate (P.rootMultiplicity α) α).map invConj =
        ∑ β ∈ S_out, Multiset.replicate (P.rootMultiplicity β) β := by
      rw [multiset_map_finset_sum]
      refine Finset.sum_bij (fun α _ ↦ invConj α) hS_in_out ?_ ?_ ?_
      · intro a₁ _ a₂ _ h
        simpa [invConj_invConj] using congr_arg invConj h
      · intro β hβ
        exact ⟨invConj β, hS_out_in β hβ, invConj_invConj β⟩
      · intro α hα
        have hα0 : α ≠ 0 := by
          simp only [S_in, S_roots, Finset.mem_filter, Multiset.mem_toFinset] at hα
          exact hroot_ne_zero α hα.1
        rw [Multiset.map_replicate, rootMultiplicity_trigToLaurentPoly_invConj hreal hm hα0]
    have hmap_unit : (∑ α ∈ S_unit, Multiset.replicate (P.rootMultiplicity α / 2) α).map invConj =
        ∑ α ∈ S_unit, Multiset.replicate (P.rootMultiplicity α / 2) α := by
      rw [multiset_map_finset_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      simp only [S_unit, S_roots, Finset.mem_filter, Multiset.mem_toFinset] at hα
      have hα0 : α ≠ 0 := hroot_ne_zero α hα.1
      rw [Multiset.map_replicate, (invConj_eq_self_iff hα0).mpr hα.2]
    have hunit_double :
        (∑ α ∈ S_unit, Multiset.replicate (P.rootMultiplicity α / 2) α) +
        (∑ α ∈ S_unit, Multiset.replicate (P.rootMultiplicity α / 2) α) =
        ∑ α ∈ S_unit, Multiset.replicate (P.rootMultiplicity α) α := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      simp only [S_unit, S_roots, Finset.mem_filter, Multiset.mem_toFinset] at hα
      have heven := even_rootMultiplicity_of_norm_eq_one hreal hm hnonneg hα.2
      generalize P.rootMultiplicity α = d at heven ⊢
      rcases heven with ⟨r_half, hr_half⟩
      rw [← Multiset.replicate_add]
      congr 1
      omega
    have hpart : (∑ α ∈ S_in, Multiset.replicate (P.rootMultiplicity α) α) +
        (∑ β ∈ S_out, Multiset.replicate (P.rootMultiplicity β) β) +
        (∑ α ∈ S_unit, Multiset.replicate (P.rootMultiplicity α) α) =
        ∑ α ∈ S_roots, Multiset.replicate (P.rootMultiplicity α) α := by
      have hdisj1 : Disjoint S_in S_out := by
        rw [Finset.disjoint_left]
        intro α h1 h2
        simp only [S_in, S_out, Finset.mem_filter] at h1 h2
        linarith
      have hdisj2 : Disjoint (S_in ∪ S_out) S_unit := by
        rw [Finset.disjoint_left]
        intro α h1 h2
        simp only [S_in, S_out, S_unit, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with h1 | h1 <;> linarith
      have hunion : (S_in ∪ S_out) ∪ S_unit = S_roots := by
        ext α
        simp only [S_in, S_out, S_unit, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_trichotomy ‖α‖ 1 with hlt | heq | hgt
          · exact Or.inl (Or.inl ⟨h, hlt⟩)
          · exact Or.inr ⟨h, heq⟩
          · exact Or.inl (Or.inr ⟨h, hgt⟩)
      rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, hunion]
    calc
      M_roots + M_roots.map invConj
        = ((∑ α ∈ S_in, Multiset.replicate (P.rootMultiplicity α) α) +
            (∑ α ∈ S_unit, Multiset.replicate (P.rootMultiplicity α / 2) α)) +
          ((∑ β ∈ S_out, Multiset.replicate (P.rootMultiplicity β) β) +
            (∑ α ∈ S_unit, Multiset.replicate (P.rootMultiplicity α / 2) α)) := by
          simp only [M_roots, Multiset.map_add, hmap_in, hmap_unit]
      _ = ((∑ α ∈ S_in, Multiset.replicate (P.rootMultiplicity α) α) +
            (∑ β ∈ S_out, Multiset.replicate (P.rootMultiplicity β) β)) +
          ((∑ α ∈ S_unit, Multiset.replicate (P.rootMultiplicity α / 2) α) +
            (∑ α ∈ S_unit, Multiset.replicate (P.rootMultiplicity α / 2) α)) := by
          abel
      _ = ∑ α ∈ S_roots, Multiset.replicate (P.rootMultiplicity α) α := by
          rw [hunit_double, hpart]
      _ = P.roots := by
          simp_rw [← Polynomial.count_roots]
          exact sum_toFinset_replicate_count P.roots
  have hM_card : M_roots.card = m := by
    have hcard_sum : M_roots.card + M_roots.card = 2 * m := by
      have h := congr_arg Multiset.card hM_pair
      rw [Multiset.card_add, Multiset.card_map, hsplits.natDegree_eq_card_roots.symm, hdegP] at h
      exact h
    omega
  have hM_ne_zero : ∀ α ∈ M_roots, α ≠ 0 := by
    intro α hα
    have hmem : α ∈ P.roots := by
      rw [← hM_pair]
      exact Multiset.mem_add.mpr (Or.inl hα)
    exact hroot_ne_zero α hmem
  let q₀ : Polynomial ℂ := (M_roots.map (fun α ↦ Polynomial.X - Polynomial.C α)).prod
  have hq₀_monic : q₀.Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ fun α _ ↦ Polynomial.monic_X_sub_C α
  have hq₀_ne : q₀ ≠ 0 := hq₀_monic.ne_zero
  have hq₀_deg : q₀.natDegree = m := by
    rw [Polynomial.natDegree_multiset_prod_of_monic
      (M_roots.map (fun α ↦ Polynomial.X - Polynomial.C α))
      (by simpa using fun α _ ↦ Polynomial.monic_X_sub_C α)]
    simp [hM_card]
  let K : ℂ := (M_roots.map (fun α ↦ -(star α)⁻¹)).prod
  have hprod_eval : ∀ t : ℝ,
      (realTrigPolyEval m c t : ℂ) =
        (P.leadingCoeff * K) * ((‖q₀.eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ 2 : ℝ) : ℂ) := by
    intro t
    set w : ℂ := Complex.exp (Complex.I * (t : ℂ))
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hw_norm : ‖w‖ = 1 := Complex.norm_exp_I_mul_ofReal t
    have hw_inv : w⁻¹ = star w :=
      inv_eq_of_mul_eq_one_right (mul_star_eq_one_of_norm_eq_one hw_norm)
    have hP_split := hsplits.eq_prod_roots
    have hP_eval : P.eval w =
        P.leadingCoeff * q₀.eval w *
          (M_roots.map (fun α ↦ w - invConj α)).prod := by
      conv_lhs => rw [hP_split, ← hM_pair]
      simp only [q₀, Multiset.map_add, Multiset.prod_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def, Polynomial.eval_sub,
        Polynomial.eval_X]
      ring
    have hrecip_prod : (M_roots.map (fun α ↦ w - invConj α)).prod =
        K * w ^ m * star (q₀.eval w) := by
      have hterm : M_roots.map (fun α ↦ w - invConj α) =
          M_roots.map (fun α ↦ (-(star α)⁻¹) * (w * star (w - α))) := by
        refine Multiset.map_congr rfl fun α hα ↦ ?_
        have hα0 : α ≠ 0 := hM_ne_zero α hα
        have hstarα : star α ≠ 0 := star_ne_zero.mpr hα0
        have hcancel : (-(star α)⁻¹) * (w * star α) = -w := by
          rw [mul_comm w (star α), ← mul_assoc, neg_mul, inv_mul_cancel₀ hstarα, neg_one_mul]
        simp only [invConj]
        rw [star_sub, ← hw_inv, mul_sub, mul_inv_cancel₀ hw_ne, mul_sub, hcancel]
        ring
      have hconst : (M_roots.map (fun _ : ℂ ↦ w)).prod = w ^ m := by
        rw [Multiset.map_const', Multiset.prod_replicate, hM_card]
      have hstar_q₀ : star (q₀.eval w) = (M_roots.map (fun α ↦ star (w - α))).prod := by
        simp only [q₀, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Complex.star_def,
          map_multiset_prod]
      rw [hterm, Multiset.prod_map_mul, Multiset.prod_map_mul, hconst, hstar_q₀]
      dsimp only [K]
      ring
    have hlhs : w ^ m * (realTrigPolyEval m c t : ℂ) = P.eval w := by
      rw [ofReal_realTrigPolyEval_of_isRealTrigPoly hreal t]
      dsimp only [w]
      rw [← Complex.exp_nat_mul]
      have hexp_comm : (m : ℂ) * (Complex.I * (t : ℂ)) = Complex.I * (m : ℂ) * (t : ℂ) := by ring
      rw [hexp_comm, ← eval_exp_trigToLaurentPoly m c t]
    rw [hP_eval, hrecip_prod] at hlhs
    have hwm_ne : w ^ m ≠ 0 := pow_ne_zero m hw_ne
    apply mul_left_cancel₀ hwm_ne
    calc
      w ^ m * (realTrigPolyEval m c t : ℂ)
        = P.leadingCoeff * q₀.eval w * (K * w ^ m * star (q₀.eval w)) := hlhs
      _ = w ^ m * ((P.leadingCoeff * K) * (q₀.eval w * star (q₀.eval w))) := by ring
      _ = w ^ m * ((P.leadingCoeff * K) * ((‖q₀.eval w‖ ^ 2 : ℝ) : ℂ)) := by
          rw [mul_star_eq_ofReal_norm_sq]
  obtain ⟨t₀, ht₀⟩ := exists_exp_eval_ne_zero hq₀_ne
  set w₀ : ℂ := Complex.exp (Complex.I * (t₀ : ℂ))
  have hnorm₀_pos : 0 < ‖q₀.eval w₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ht₀)
  let C₀ : ℝ := realTrigPolyEval m c t₀ / ‖q₀.eval w₀‖ ^ 2
  have hC₀_nonneg : 0 ≤ C₀ := div_nonneg (hnonneg t₀) hnorm₀_pos.le
  have hPK_eq : P.leadingCoeff * K = (C₀ : ℂ) := by
    have h0 := hprod_eval t₀
    have hnorm₀_ne : ((‖q₀.eval w₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hnorm₀_pos.ne'
    apply mul_right_cancel₀ hnorm₀_ne
    rw [← h0, Complex.ofReal_div, div_mul_cancel₀ _ hnorm₀_ne]
  refine ⟨Polynomial.C (Real.sqrt C₀ : ℂ) * q₀, ?_, ?_⟩
  · exact (Polynomial.natDegree_C_mul_le _ _).trans hq₀_deg.le
  · intro t
    have ht := hprod_eval t
    rw [hPK_eq, ← Complex.ofReal_mul] at ht
    have ht_real : realTrigPolyEval m c t =
        C₀ * ‖q₀.eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ 2 :=
      Complex.ofReal_injective ht
    rw [ht_real, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg C₀),
      Real.sq_sqrt hC₀_nonneg]

end FejerRieszHelpers

section MainTheorems

/-- **Scalar Fejér--Riesz Factorization Theorem**: every real trigonometric polynomial of degree
at most `N` that is everywhere nonnegative on `ℝ` can be written as
`realTrigPolyEval N c t = ‖p.eval (Complex.exp (Complex.I * t))‖ ^ 2` for a complex polynomial
`p : Polynomial ℂ` with `p.natDegree ≤ N`. -/
theorem fejerRiesz_factorization {N : ℕ} {c : ℤ → ℂ}
    (hreal : IsRealTrigPoly N c) (hnonneg : ∀ t : ℝ, 0 ≤ realTrigPolyEval N c t) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ N ∧
      ∀ t : ℝ, realTrigPolyEval N c t =
        ‖p.eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ 2 := by
  classical
  let S := (Finset.Icc 0 N).filter (fun j : ℕ ↦ c (j : ℤ) ≠ 0)
  by_cases hS : S.Nonempty
  · set m := S.max' hS
    have hm_mem : m ∈ S := Finset.max'_mem S hS
    have hm_le : m ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).2
    have hm_ne : c (m : ℤ) ≠ 0 := (Finset.mem_filter.mp hm_mem).2
    have htruncate : ∀ t : ℝ, trigPolyEval N c t = trigPolyEval m c t := by
      intro t
      simp only [trigPolyEval]
      have hsub : Finset.Icc (-(m : ℤ)) m ⊆ Finset.Icc (-(N : ℤ)) N := by
        intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      rw [← Finset.sum_subset hsub]
      intro k hk hnot
      simp only [Finset.mem_Icc] at hk hnot
      have habs_le : k.natAbs ≤ N := by omega
      have habs_gt : m < k.natAbs := by omega
      have hnotS : k.natAbs ∉ S := fun hmem ↦ not_lt_of_ge (Finset.le_max' S _ hmem) habs_gt
      have habs_zero : c (k.natAbs : ℤ) = 0 := by
        by_contra hne
        exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, habs_le⟩, hne⟩)
      have hck : c k = 0 := by
        rcases le_or_gt 0 k with hk0 | hk0
        · have : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk0
          rwa [this] at habs_zero
        · have : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hk0.le
          rw [this] at habs_zero
          have h0 := congr_arg star habs_zero
          rw [hreal k (Finset.mem_Icc.mpr hk), star_star, star_zero] at h0
          exact h0
      rw [hck, zero_mul]
    have hreal_m : IsRealTrigPoly m c := by
      intro k hk
      apply hreal k
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    have hnonneg_m : ∀ t : ℝ, 0 ≤ realTrigPolyEval m c t := by
      intro t
      have heq : realTrigPolyEval N c t = realTrigPolyEval m c t := by
        simp only [realTrigPolyEval, htruncate t]
      rw [← heq]
      exact hnonneg t
    obtain ⟨p, hp_deg, hp_eval⟩ :=
      fejerRiesz_factorization_of_leading_ne_zero hreal_m hm_ne hnonneg_m
    refine ⟨p, hp_deg.trans hm_le, fun t ↦ ?_⟩
    have heq : realTrigPolyEval N c t = realTrigPolyEval m c t := by
      simp only [realTrigPolyEval, htruncate t]
    rw [heq, hp_eval t]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨0, by simp, fun t ↦ ?_⟩
    have hzero : trigPolyEval N c t = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      have habs_le : k.natAbs ≤ N := by omega
      have hnotS : k.natAbs ∉ S := by simp [hS]
      have habs_zero : c (k.natAbs : ℤ) = 0 := by
        by_contra hne
        exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, habs_le⟩, hne⟩)
      have hck : c k = 0 := by
        rcases le_or_gt 0 k with hk0 | hk0
        · have : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk0
          rwa [this] at habs_zero
        · have : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hk0.le
          rw [this] at habs_zero
          have h0 := congr_arg star habs_zero
          rw [hreal k (Finset.mem_Icc.mpr hk), star_star, star_zero] at h0
          exact h0
      rw [hck, zero_mul]
    simp [realTrigPolyEval, hzero]

private noncomputable def unitAngle (α : ℂ) : ℝ :=
  if 0 ≤ Complex.arg α then Complex.arg α else Complex.arg α + 2 * Real.pi

private lemma unitAngle_mem_Ico (α : ℂ) : unitAngle α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  simp only [unitAngle, Set.mem_Ico]
  split_ifs with h
  · exact ⟨h, lt_of_le_of_lt (Complex.arg_le_pi α) (by linarith [Real.pi_pos])⟩
  · push Not at h
    exact ⟨by linarith [Complex.neg_pi_lt_arg α], by linarith⟩

private lemma exp_I_mul_unitAngle {α : ℂ} (hα : ‖α‖ = 1) :
    Complex.exp (Complex.I * (unitAngle α : ℂ)) = α := by
  have hbase : Complex.exp (Complex.I * (Complex.arg α : ℂ)) = α := by
    have hnorm_arg := Complex.norm_mul_exp_arg_mul_I α
    rw [hα, Complex.ofReal_one, one_mul, mul_comm] at hnorm_arg
    exact hnorm_arg
  simp only [unitAngle]
  split_ifs with h
  · exact hbase
  · conv_rhs => rw [← hbase]
    have h1 : Complex.I * ((Complex.arg α + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * ((1 : ℤ) : ℂ) * ((Complex.arg α + 2 * Real.pi : ℝ) : ℂ) := by
      simp
    have h2 : Complex.I * (Complex.arg α : ℂ) =
        Complex.I * ((1 : ℤ) : ℂ) * (Complex.arg α : ℂ) := by
      simp
    rw [h1, h2]
    exact exp_I_mul_int_mul_add_two_pi 1 (Complex.arg α)

private lemma norm_exp_I_sub_exp_I_sq (t θ : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      (2 * Real.sin ((t - θ) / 2)) ^ 2 := by
  rw [exp_I_mul_sub_exp_I_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_exp_I_mul_ofReal, Complex.norm_ofNat, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, one_mul, mul_one]
  have h2 : (2 : ℝ) * |Real.sin ((t - θ) / 2)| = |2 * Real.sin ((t - θ) / 2)| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
  rw [h2, sq_abs]

private noncomputable def polyToTrigCoeffs (K : ℕ) (q : Polynomial ℂ) (k : ℤ) : ℂ :=
  ∑ p ∈ ((Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))).filter
      (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k),
    q.coeff p.1 * star (q.coeff p.2)

private lemma isRealTrigPoly_polyToTrigCoeffs (K : ℕ) (q : Polynomial ℂ) :
    IsRealTrigPoly K (polyToTrigCoeffs K q) := by
  intro k _
  simp only [polyToTrigCoeffs, star_sum]
  refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨(p.2, p.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
  · intro p _
    rw [star_mul', star_star, mul_comm]

private lemma trigPolyEval_polyToTrigCoeffs {K : ℕ} {q : Polynomial ℂ} (hq : q.natDegree ≤ K)
    (t : ℝ) :
    trigPolyEval K (polyToTrigCoeffs K q) t =
      ((‖q.eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ 2 : ℝ) : ℂ) := by
  set w : ℂ := Complex.exp (Complex.I * (t : ℂ))
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_I_mul_ofReal t
  have hw_star : star w = w⁻¹ :=
    (inv_eq_of_mul_eq_one_right (mul_star_eq_one_of_norm_eq_one hw_norm)).symm
  have hexp_diff : ∀ i j : ℕ,
      Complex.exp (Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (t : ℂ)) =
        w ^ i * star (w ^ j) := by
    intro i j
    rw [star_pow, hw_star, inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hfiber :
      ∑ k ∈ Finset.Icc (-(K : ℤ)) K,
        ∑ p ∈ ((Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))).filter
            (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k),
          (q.coeff p.1 * star (q.coeff p.2)) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) =
      ∑ p ∈ (Finset.range (K + 1)) ×ˢ (Finset.range (K + 1)),
        (q.coeff p.1 * star (q.coeff p.2)) *
          Complex.exp (Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
    have hrew :
        ∑ k ∈ Finset.Icc (-(K : ℤ)) K,
          ∑ p ∈ ((Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))).filter
              (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k),
            (q.coeff p.1 * star (q.coeff p.2)) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) =
        ∑ k ∈ Finset.Icc (-(K : ℤ)) K,
          ∑ p ∈ ((Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))).filter
              (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k),
            (q.coeff p.1 * star (q.coeff p.2)) *
              Complex.exp (Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hrew]
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_Icc]
    omega
  have heval_q : q.eval w = ∑ i ∈ Finset.range (K + 1), q.coeff i * w ^ i :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq) w
  calc
    trigPolyEval K (polyToTrigCoeffs K q) t
      = ∑ k ∈ Finset.Icc (-(K : ℤ)) K,
          ∑ p ∈ ((Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))).filter
              (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k),
            (q.coeff p.1 * star (q.coeff p.2)) *
              Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := by
        simp only [trigPolyEval, polyToTrigCoeffs, Finset.sum_mul]
    _ = ∑ p ∈ (Finset.range (K + 1)) ×ˢ (Finset.range (K + 1)),
          (q.coeff p.1 * star (q.coeff p.2)) *
            Complex.exp (Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * (t : ℂ)) := hfiber
    _ = ∑ p ∈ (Finset.range (K + 1)) ×ˢ (Finset.range (K + 1)),
          (q.coeff p.1 * w ^ p.1) * star (q.coeff p.2 * w ^ p.2) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hexp_diff, star_mul']
        ring
    _ = (∑ i ∈ Finset.range (K + 1), q.coeff i * w ^ i) *
          star (∑ j ∈ Finset.range (K + 1), q.coeff j * w ^ j) := by
        rw [Finset.sum_product, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
    _ = q.eval w * star (q.eval w) := by rw [← heval_q]
    _ = ((‖q.eval w‖ ^ 2 : ℝ) : ℂ) := mul_star_eq_ofReal_norm_sq _

/-- **Unit-Circle Zero Factorization Theorem**: if `c` defines a real trigonometric polynomial of
degree at most `N` that is everywhere nonnegative and strictly positive at some point, then
`realTrigPolyEval N c t` factors as
`(∏ j : Fin r, (2 * Real.sin ((t - θ j) / 2)) ^ (2 * ν j)) * realTrigPolyEval (N - M) d t`
for ordered unit-circle zeros `0 ≤ θ 0 < ... < θ (r - 1) < 2 * Real.pi`, multiplicities `ν j ≥ 1`
with `M = ∑ j, ν j ≤ N`, and a strictly positive real trigonometric polynomial `d` of degree at
most `N - M`. -/
theorem nonneg_trigPoly_zero_factorization {N : ℕ} {c : ℤ → ℂ}
    (hreal : IsRealTrigPoly N c)
    (hnonneg : ∀ t : ℝ, 0 ≤ realTrigPolyEval N c t)
    (hpos : ∃ t : ℝ, 0 < realTrigPolyEval N c t) :
    ∃ (r : ℕ) (θ : Fin r → ℝ) (ν : Fin r → ℕ) (d : ℤ → ℂ),
      StrictMono θ ∧
      (∀ j, θ j ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
      (∀ j, 1 ≤ ν j) ∧
      ∃ (_hM : ∑ j, ν j ≤ N),
        IsRealTrigPoly (N - ∑ j, ν j) d ∧
        (∀ t : ℝ, 0 < realTrigPolyEval (N - ∑ j, ν j) d t) ∧
        ∀ t : ℝ,
          realTrigPolyEval N c t =
            (∏ j : Fin r, (2 * Real.sin ((t - θ j) / 2)) ^ (2 * ν j)) *
              realTrigPolyEval (N - ∑ j, ν j) d t := by
  classical
  obtain ⟨p, hp_deg, hp_eval⟩ := fejerRiesz_factorization hreal hnonneg
  have hp_ne : p ≠ 0 := by
    obtain ⟨t₁, ht₁⟩ := hpos
    intro hp0
    rw [hp_eval t₁, hp0, Polynomial.eval_zero, norm_zero] at ht₁
    norm_num at ht₁
  have hsplits : p.Splits := IsAlgClosed.splits p
  let U_roots : Multiset ℂ := p.roots.filter (fun α ↦ ‖α‖ = 1)
  let V_roots : Multiset ℂ := p.roots.filter (fun α ↦ ‖α‖ ≠ 1)
  have hroots_part : U_roots + V_roots = p.roots :=
    Multiset.filter_add_not (fun α ↦ ‖α‖ = 1) p.roots
  let A : Finset ℝ := U_roots.toFinset.image unitAngle
  let r : ℕ := A.card
  let θIso : Fin r ≃o A := A.orderIsoOfFin rfl
  let θ : Fin r → ℝ := fun j ↦ (θIso j : ℝ)
  let ν : Fin r → ℕ := fun j ↦ U_roots.count (Complex.exp (Complex.I * (θ j : ℂ)))
  have hθ_mono : StrictMono θ := fun a b hab ↦ θIso.strictMono hab
  have hθ_mem_A : ∀ j : Fin r, θ j ∈ A := fun j ↦ (θIso j).2
  have hθ_Ico : ∀ j : Fin r, θ j ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    intro j
    obtain ⟨α, _, hα_eq⟩ := Finset.mem_image.mp (hθ_mem_A j)
    rw [← hα_eq]
    exact unitAngle_mem_Ico α
  have hθ_inj : Function.Injective (fun j : Fin r ↦ Complex.exp (Complex.I * (θ j : ℂ))) := by
    intro j₁ j₂ h
    apply θIso.injective
    apply Subtype.ext
    exact (exp_I_mul_eq_iff_of_mem_Ico (hθ_Ico j₁) (hθ_Ico j₂)).mp h
  have hθ_mem_U : ∀ j : Fin r, Complex.exp (Complex.I * (θ j : ℂ)) ∈ U_roots.toFinset := by
    intro j
    obtain ⟨α, hα, hα_eq⟩ := Finset.mem_image.mp (hθ_mem_A j)
    have hα_norm : ‖α‖ = 1 := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hα)).2
    have hθ_eq : θ j = unitAngle α := hα_eq.symm
    rw [hθ_eq, exp_I_mul_unitAngle hα_norm]
    exact hα
  have hunit_bij : ∀ α ∈ U_roots.toFinset,
      ∃! j : Fin r, Complex.exp (Complex.I * (θ j : ℂ)) = α := by
    intro α hα
    have hα_norm : ‖α‖ = 1 := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hα)).2
    have hα_A : unitAngle α ∈ A := Finset.mem_image_of_mem unitAngle hα
    let j : Fin r := θIso.symm ⟨unitAngle α, hα_A⟩
    have hj_val : θ j = unitAngle α :=
      congr_arg Subtype.val (θIso.apply_symm_apply ⟨unitAngle α, hα_A⟩)
    have hj_exp : Complex.exp (Complex.I * (θ j : ℂ)) = α := by
      rw [hj_val]
      exact exp_I_mul_unitAngle hα_norm
    refine ⟨j, hj_exp, fun j' hj' ↦ hθ_inj (hj'.trans hj_exp.symm)⟩
  have hsum_ν : ∑ j : Fin r, ν j = U_roots.card := by
    have h1 : ∑ j : Fin r, ν j = ∑ α ∈ U_roots.toFinset, U_roots.count α := by
      refine Finset.sum_bij (s := Finset.univ) (t := U_roots.toFinset)
        (fun j _ ↦ Complex.exp (Complex.I * (θ j : ℂ)))
        (fun j _ ↦ hθ_mem_U j) (fun j₁ _ j₂ _ h ↦ hθ_inj h) ?_ (fun _ _ ↦ rfl)
      intro α hα
      obtain ⟨j, hj, _⟩ := hunit_bij α hα
      exact ⟨j, Finset.mem_univ j, hj⟩
    have hcard_eq : ∑ α ∈ U_roots.toFinset, U_roots.count α = U_roots.card := by
      simpa only [Multiset.card_sum, Multiset.card_replicate] using
        congr_arg Multiset.card (sum_toFinset_replicate_count U_roots)
    rw [h1, hcard_eq]
  have hν_pos : ∀ j : Fin r, 1 ≤ ν j := fun j ↦
    Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp (hθ_mem_U j))
  have hM_le : ∑ j : Fin r, ν j ≤ N := by
    rw [hsum_ν]
    have hcard : U_roots.card + V_roots.card = p.natDegree := by
      rw [← Multiset.card_add, hroots_part, hsplits.natDegree_eq_card_roots]
    omega
  let q : Polynomial ℂ :=
    Polynomial.C p.leadingCoeff * (V_roots.map (fun α ↦ Polynomial.X - Polynomial.C α)).prod
  have hq_deg : q.natDegree ≤ N - ∑ j : Fin r, ν j := by
    have hq_eq : q.natDegree = V_roots.card := by
      have hlead : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
      rw [Polynomial.natDegree_C_mul hlead,
        Polynomial.natDegree_multiset_prod_of_monic
          (V_roots.map (fun α ↦ Polynomial.X - Polynomial.C α))
          (by simpa using fun α _ ↦ Polynomial.monic_X_sub_C α)]
      simp
    have hcard : U_roots.card + V_roots.card = p.natDegree := by
      rw [← Multiset.card_add, hroots_part, hsplits.natDegree_eq_card_roots]
    rw [hq_eq, hsum_ν]
    omega
  let d : ℤ → ℂ := polyToTrigCoeffs (N - ∑ j : Fin r, ν j) q
  have hd_real : IsRealTrigPoly (N - ∑ j : Fin r, ν j) d :=
    isRealTrigPoly_polyToTrigCoeffs _ q
  have hd_eval : ∀ t : ℝ,
      realTrigPolyEval (N - ∑ j : Fin r, ν j) d t =
        ‖q.eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ 2 := by
    intro t
    have h := trigPolyEval_polyToTrigCoeffs hq_deg t
    simp only [realTrigPolyEval, d, h, Complex.ofReal_re]
  have hd_pos : ∀ t : ℝ, 0 < realTrigPolyEval (N - ∑ j : Fin r, ν j) d t := by
    intro t
    rw [hd_eval t]
    refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X]
    refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne) ?_
    rw [ne_eq, Multiset.prod_eq_zero_iff]
    intro hmem
    obtain ⟨α, hα, hx0⟩ := Multiset.mem_map.mp hmem
    have hα_ne : ‖α‖ ≠ 1 := (Multiset.mem_filter.mp hα).2
    have heq : Complex.exp (Complex.I * (t : ℂ)) = α := sub_eq_zero.mp hx0
    apply hα_ne
    rw [← heq, Complex.norm_exp_I_mul_ofReal]
  refine ⟨r, θ, ν, d, hθ_mono, hθ_Ico, hν_pos, hM_le, hd_real, hd_pos, ?_⟩
  intro t
  set w : ℂ := Complex.exp (Complex.I * (t : ℂ))
  have hp_prod : p.eval w =
      (U_roots.map (fun α ↦ w - α)).prod * q.eval w := by
    conv_lhs => rw [hsplits.eq_prod_roots, ← hroots_part]
    simp only [q, Multiset.map_add, Multiset.prod_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def, Polynomial.eval_sub,
      Polynomial.eval_X]
    ring
  have hU_eq : U_roots =
      ∑ j : Fin r, Multiset.replicate (ν j) (Complex.exp (Complex.I * (θ j : ℂ))) := by
    have hsum_α : ∑ α ∈ U_roots.toFinset, Multiset.replicate (U_roots.count α) α = U_roots :=
      sum_toFinset_replicate_count U_roots
    rw [← hsum_α]
    symm
    refine Finset.sum_bij (s := Finset.univ) (t := U_roots.toFinset)
      (fun j _ ↦ Complex.exp (Complex.I * (θ j : ℂ)))
      (fun j _ ↦ hθ_mem_U j) (fun j₁ _ j₂ _ h ↦ hθ_inj h) ?_ (fun _ _ ↦ rfl)
    intro α hα
    obtain ⟨j, hj, _⟩ := hunit_bij α hα
    exact ⟨j, Finset.mem_univ j, hj⟩
  have hU_norm_sq : ‖(U_roots.map (fun α ↦ w - α)).prod‖ ^ 2 =
      ∏ j : Fin r, (2 * Real.sin ((t - θ j) / 2)) ^ (2 * ν j) := by
    rw [hU_eq, multiset_map_finset_sum, Multiset.prod_sum, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Multiset.map_replicate, Multiset.prod_replicate, norm_pow, ← pow_mul, w]
    rw [mul_comm (ν j) 2, pow_mul, norm_exp_I_sub_exp_I_sq, ← pow_mul]
  rw [hp_eval t, hp_prod, norm_mul, mul_pow, hU_norm_sq, hd_eval t]

end MainTheorems

end Fourier
