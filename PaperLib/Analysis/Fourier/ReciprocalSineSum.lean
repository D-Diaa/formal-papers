module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Closed-Form Reciprocal Sine-Squared Sums and Unit-Circle Chord Sums

This module establishes the closed-form trigonometric sum identity
`Real.sum_one_div_sin_sq_pi_div`:
$$\sum_{k=1}^{N-1} \frac{1}{\sin^2(\pi k / N)} = \frac{N^2 - 1}{3}$$
for every integer $N \ge 1$, together with the unit-circle chord-length squared identity
`Complex.norm_exp_two_pi_mul_I_sub_one_sq` ($\|e^{2\pi i \theta} - 1\|^2 = 4 \sin^2(\pi \theta)$)
and the corresponding reciprocal chord-length sum
`Complex.sum_norm_exp_sub_one_inv_sq`:
$$\sum_{k=1}^{N-1} \frac{1}{\|e^{2\pi i k / N} - 1\|^2} = \frac{N^2 - 1}{12}.$$
The proof evaluates the De Moivre cotangent-squared polynomial
$$P_N(t) = \sum_{j=0}^{\lfloor (N-1)/2 \rfloor} (-1)^j \binom{N}{2j+1}
  t^{\lfloor (N-1)/2 \rfloor - j},$$
identifies its distinct roots $\cot^2(\pi k / N)$ for $1 \le k \le \lfloor (N-1)/2 \rfloor$,
and applies Vieta's formula together with reflection symmetry $\sin(\pi(N-k)/N) = \sin(\pi k / N)$.

## Main declarations

* `Real.sum_one_div_sin_sq_pi_div`: exact sum $\sum_{k=1}^{N-1} \sin^{-2}(\pi k / N) =
  (N^2 - 1) / 3$.
* `Complex.norm_exp_two_pi_mul_I_sub_one_sq`, `Complex.sum_norm_exp_sub_one_inv_sq`:
  unit-circle chord-length squared identity and reciprocal sum $(N^2 - 1) / 12$.
* `Real.sum_one_div_sin_sq_pi_div_two`, `Real.sum_one_div_sin_sq_pi_div_three`:
  base-case witnesses at $N = 2$ and $N = 3$.
-/

public section

open scoped BigOperators Polynomial

namespace Real

/-! ### 1. Trigonometric Reciprocal-Sine-Squared Sum Identities -/

section TrigSums

private noncomputable def sinMulOddPoly (N : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range ((N - 1) / 2 + 1),
    Polynomial.monomial ((N - 1) / 2 - j)
      ((-1 : ℝ) ^ j * (Nat.choose N (2 * j + 1) : ℝ))

private theorem deMoivre_cos_add_sin_mul_I (N : ℕ) (θ : ℝ) :
    (Complex.cos θ + Complex.sin θ * Complex.I) ^ N =
      Complex.cos (N * θ) + Complex.sin (N * θ) * Complex.I := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h1 : (((n + 1 : ℕ) : ℂ) * (θ : ℂ)) = (n : ℂ) * (θ : ℂ) + (θ : ℂ) := by
      push_cast; ring
    rw [pow_succ', ih, h1, Complex.cos_add, Complex.sin_add]
    ring_nf
    simp [Complex.I_sq]
    ring

private theorem sin_nat_mul_eq_odd_binom_sum (N : ℕ) (_hN : 1 ≤ N) (θ : ℝ) :
    Real.sin (N * θ) =
      ∑ j ∈ Finset.range ((N - 1) / 2 + 1),
        (-1 : ℝ) ^ j * (Nat.choose N (2 * j + 1) : ℝ) *
          Real.cos θ ^ (N - (2 * j + 1)) * Real.sin θ ^ (2 * j + 1) := by
  have hIm := congr_arg Complex.im (deMoivre_cos_add_sin_mul_I N θ)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul] at hIm
  simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
    Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add] at hIm
  rw [← hIm, add_pow]
  have hImSum :
      (((∑ r ∈ Finset.range (N + 1),
        (Complex.cos θ) ^ r * (Complex.sin θ * Complex.I) ^ (N - r) *
          (Nat.choose N r : ℂ))).im) =
      ∑ r ∈ Finset.range (N + 1),
        (Nat.choose N r : ℝ) * Real.cos θ ^ (N - r) * Real.sin θ ^ r * (Complex.I ^ r).im := by
    rw [← Finset.sum_range_reflect (fun r ↦
      (Complex.cos θ) ^ r * (Complex.sin θ * Complex.I) ^ (N - r) * (Nat.choose N r : ℂ)) (N + 1),
      Complex.im_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show N + 1 - 1 - r = N - r by omega, show N - (N - r) = r by omega, mul_pow,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      Nat.choose_symm hrN]
    have hre : ((((Real.cos θ ^ (N - r) : ℝ) : ℂ) * ((Real.sin θ ^ r : ℝ) : ℂ) *
        (Nat.choose N r : ℂ)) * Complex.I ^ r).im =
        (Nat.choose N r : ℝ) * Real.cos θ ^ (N - r) * Real.sin θ ^ r * (Complex.I ^ r).im := by
      have hreal : (((Real.cos θ ^ (N - r) : ℝ) : ℂ) * ((Real.sin θ ^ r : ℝ) : ℂ) *
          (Nat.choose N r : ℂ)) =
          (((Nat.choose N r : ℝ) * Real.cos θ ^ (N - r) * Real.sin θ ^ r : ℝ) : ℂ) := by
        push_cast; ring
      rw [hreal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [← hre]
    congr 1
    push_cast
    ring
  rw [hImSum]
  have hsubSum :
      ∑ r ∈ Finset.range (N + 1),
        (Nat.choose N r : ℝ) * Real.cos θ ^ (N - r) * Real.sin θ ^ r * (Complex.I ^ r).im =
      ∑ r ∈ (Finset.range (N + 1)).filter Odd,
        (Nat.choose N r : ℝ) * Real.cos θ ^ (N - r) * Real.sin θ ^ r * (Complex.I ^ r).im := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_).symm
    rw [Finset.mem_filter, not_and_or, Nat.not_odd_iff_even] at hnot
    rcases hnot with h1 | ⟨k, rfl⟩
    · exact absurd hr h1
    · have hEven : (Complex.I ^ (k + k)).im = 0 := by
        rw [← two_mul, pow_mul, Complex.I_sq, ← Complex.ofReal_one, ← Complex.ofReal_neg,
          ← Complex.ofReal_pow, Complex.ofReal_im]
      simp [hEven]
  rw [hsubSum]
  refine (Finset.sum_nbij' (fun j ↦ 2 * j + 1) (fun r ↦ (r - 1) / 2)
    (fun j hj ↦ ?_) (fun r hr ↦ ?_) (fun j _ ↦ by omega) (fun r hr ↦ ?_) (fun j _ ↦ ?_)).symm
  · simp only [Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, ⟨j, rfl⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    rcases hr with ⟨hr1, k, rfl⟩
    omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hr
    rcases hr with ⟨_, k, rfl⟩
    omega
  · have hOdd : (Complex.I ^ (2 * j + 1)).im = (-1 : ℝ) ^ j := by
      rw [pow_add, pow_mul, Complex.I_sq, pow_one, ← Complex.ofReal_one, ← Complex.ofReal_neg,
        ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hOdd]
    ring

private theorem sin_nat_mul_eq_sinMulOddPoly (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    Real.sin (N * θ) =
      Real.cos θ ^ (N - 2 * ((N - 1) / 2) - 1) *
        Real.sin θ ^ (2 * ((N - 1) / 2) + 1) *
        (sinMulOddPoly N).eval ((Real.cos θ / Real.sin θ) ^ 2) := by
  rw [sin_nat_mul_eq_odd_binom_sum N hN θ, sinMulOddPoly, Polynomial.eval_finsetSum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  set m := (N - 1) / 2
  rw [Polynomial.eval_monomial, show N - (2 * j + 1) = (N - 2 * m - 1) + 2 * (m - j) by omega,
    pow_add, ← pow_mul, div_pow,
    show 2 * m + 1 = (2 * j + 1) + 2 * (m - j) by omega, pow_add]
  field_simp [hsin]
  ring

private theorem natDegree_sinMulOddPoly {N : ℕ} (hN : 2 ≤ N) :
    (sinMulOddPoly N).natDegree = (N - 1) / 2 := by
  set m := (N - 1) / 2
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd
    rw [sinMulOddPoly, Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff.mpr (by omega)]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [sinMulOddPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single 0
      (fun j hj hj0 ↦ by
        rw [Finset.mem_range] at hj
        rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff.mpr (by omega)])
      (fun h ↦ False.elim (h (Finset.mem_range.mpr (Nat.succ_pos m)))),
      Polynomial.coeff_monomial_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.sub_zero m) h)]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hN0]

private theorem leadingCoeff_sinMulOddPoly {N : ℕ} (hN : 2 ≤ N) :
    (sinMulOddPoly N).leadingCoeff = (N : ℝ) := by
  rw [Polynomial.leadingCoeff, natDegree_sinMulOddPoly hN, sinMulOddPoly,
    Polynomial.finsetSum_coeff]
  set m := (N - 1) / 2
  rw [Finset.sum_eq_single 0
    (fun j hj hj0 ↦ by
      rw [Finset.mem_range] at hj
      rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff.mpr (by omega)])
    (fun h ↦ False.elim (h (Finset.mem_range.mpr (Nat.succ_pos m)))),
    Polynomial.coeff_monomial_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.sub_zero m) h)]
  simp

private theorem nextCoeff_sinMulOddPoly {N : ℕ} (hN : 3 ≤ N) :
    (sinMulOddPoly N).nextCoeff = -(Nat.choose N 3 : ℝ) := by
  have hN2 : 2 ≤ N := by omega
  have hm : 1 ≤ (N - 1) / 2 := by omega
  rw [Polynomial.nextCoeff, ite_eq_right_iff.mpr (by rw [natDegree_sinMulOddPoly hN2]; omega),
    natDegree_sinMulOddPoly hN2, sinMulOddPoly, Polynomial.finsetSum_coeff]
  set m := (N - 1) / 2
  rw [Finset.sum_eq_single 1
    (fun j hj hj1 ↦ by
      rw [Finset.mem_range] at hj
      rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff.mpr (by omega)])
    (fun h ↦ False.elim (h (Finset.mem_range.mpr (by omega)))),
    Polynomial.coeff_monomial_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  simp

private theorem sin_pi_mul_div_pos {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r < N) :
    0 < Real.sin (Real.pi * (r : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : Real.pi * (r : ℝ) / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hNpos]
    have : (r : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hrN
    nlinarith [Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hrpos) hNpos) hlt

private theorem sum_cot_sq_pi_div (N : ℕ) (hN : 2 ≤ N) :
    ∑ k ∈ Finset.Icc 1 ((N - 1) / 2),
      (Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) / Real.sin (Real.pi * (k : ℝ) / (N : ℝ))) ^ 2 =
      ((N : ℝ) - 1) * ((N : ℝ) - 2) / 6 := by
  set m := (N - 1) / 2
  by_cases hm0 : m = 0
  · have hN2 : N = 2 := by omega
    subst hN2; simp [m]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hN3 : 3 ≤ N := by omega
    let rootFn : ℕ → ℝ := fun k ↦
      (Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) / Real.sin (Real.pi * (k : ℝ) / (N : ℝ))) ^ 2
    have hpos : ∀ k ∈ Finset.Icc 1 m,
        0 < Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) ∧
        0 < Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2k : (2 * (k : ℝ)) < (N : ℝ) := by exact_mod_cast (show 2 * k < N by omega)
      have hlt2 : Real.pi * (k : ℝ) / (N : ℝ) < Real.pi / 2 := by
        rw [div_lt_div_iff₀ hNpos zero_lt_two]; nlinarith [Real.pi_pos]
      have hsin := sin_pi_mul_div_pos hk.1 (show k < N by omega)
      have hpos1 : -(Real.pi / 2) < Real.pi * (k : ℝ) / (N : ℝ) := by
        have : 0 < Real.pi * (k : ℝ) / (N : ℝ) :=
          div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hk.1)) hNpos
        linarith [Real.pi_pos]
      exact ⟨hsin, Real.cos_pos_of_mem_Ioo ⟨hpos1, hlt2⟩⟩
    have hroot : ∀ k ∈ Finset.Icc 1 m, (sinMulOddPoly N).IsRoot (rootFn k) := by
      intro k hk
      rw [Polynomial.IsRoot]
      have ⟨hsin, hcos⟩ := hpos k hk
      have hmul : (N : ℝ) * (Real.pi * (k : ℝ) / (N : ℝ)) = (k : ℝ) * Real.pi := by
        field_simp [show (N : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
      have h0 : Real.sin ((N : ℝ) * (Real.pi * (k : ℝ) / (N : ℝ))) = 0 := by
        rw [hmul, Real.sin_nat_mul_pi]
      rw [sin_nat_mul_eq_sinMulOddPoly N (by omega) _ hsin.ne'] at h0
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (pow_ne_zero _ hcos.ne') (pow_ne_zero _ hsin.ne'))
    have hinj : Set.InjOn rootFn (Finset.Icc 1 m) := by
      intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe] at hk₁ hk₂
      have ⟨hs₁, hc₁⟩ := hpos k₁ hk₁
      have ⟨hs₂, hc₂⟩ := hpos k₂ hk₂
      have hcot :
          Real.cos (Real.pi * (k₁ : ℝ) / (N : ℝ)) / Real.sin (Real.pi * (k₁ : ℝ) / (N : ℝ)) =
          Real.cos (Real.pi * (k₂ : ℝ) / (N : ℝ)) / Real.sin (Real.pi * (k₂ : ℝ) / (N : ℝ)) :=
        (sq_eq_sq₀ (div_nonneg hc₁.le hs₁.le) (div_nonneg hc₂.le hs₂.le)).mp heq
      rw [div_eq_div_iff hs₁.ne' hs₂.ne'] at hcot
      have hsinSub :
          Real.sin (Real.pi * (k₂ : ℝ) / (N : ℝ) - Real.pi * (k₁ : ℝ) / (N : ℝ)) = 0 := by
        rw [Real.sin_sub]; linarith
      rw [Finset.mem_Icc] at hk₁ hk₂
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2k₁ : (2 * (k₁ : ℝ)) < (N : ℝ) := by exact_mod_cast (show 2 * k₁ < N by omega)
      have h2k₂ : (2 * (k₂ : ℝ)) < (N : ℝ) := by exact_mod_cast (show 2 * k₂ < N by omega)
      have hlt1 : Real.pi * (k₁ : ℝ) / (N : ℝ) < Real.pi / 2 := by
        rw [div_lt_div_iff₀ hNpos zero_lt_two]; nlinarith [Real.pi_pos]
      have hlt2 : Real.pi * (k₂ : ℝ) / (N : ℝ) < Real.pi / 2 := by
        rw [div_lt_div_iff₀ hNpos zero_lt_two]; nlinarith [Real.pi_pos]
      have hpos1 : 0 < Real.pi * (k₁ : ℝ) / (N : ℝ) :=
        div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))) hNpos
      have hpos2 : 0 < Real.pi * (k₂ : ℝ) / (N : ℝ) :=
        div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))) hNpos
      have hdiff : Real.pi * (k₂ : ℝ) / (N : ℝ) = Real.pi * (k₁ : ℝ) / (N : ℝ) := by
        by_contra hne
        rcases lt_trichotomy (Real.pi * (k₂ : ℝ) / (N : ℝ)) (Real.pi * (k₁ : ℝ) / (N : ℝ)) with
          hlt | heq' | hgt
        · have := Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hlt) (by linarith [Real.pi_pos])
          linarith
        · exact hne heq'
        · have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt) (by linarith [Real.pi_pos])
          linarith
      have hkEq : (k₂ : ℝ) = (k₁ : ℝ) := by
        have := congr_arg (fun x ↦ x * (N : ℝ) / Real.pi) hdiff
        field_simp [hNpos.ne', Real.pi_ne_zero] at this
        exact this
      exact_mod_cast hkEq.symm
    let s : Finset ℝ := (Finset.Icc 1 m).image rootFn
    have hPne : sinMulOddPoly N ≠ 0 := by
      intro h0
      have hlc := leadingCoeff_sinMulOddPoly hN
      rw [h0, Polynomial.leadingCoeff_zero] at hlc
      exact Nat.cast_ne_zero.mpr (by omega) hlc.symm
    have hle : s.val ≤ (sinMulOddPoly N).roots := by
      rw [Multiset.le_iff_count]
      intro r
      by_cases hrs : r ∈ s
      · have hcnt : Multiset.count r s.val = 1 := by
          have hrs' : r ∈ s.val := hrs
          rw [Multiset.count_eq_of_nodup s.nodup, ite_eq_left_iff.mpr (fun h ↦ absurd hrs' h)]
        rw [hcnt, Polynomial.count_roots]
        rcases Finset.mem_image.mp hrs with ⟨k, hk, rfl⟩
        exact Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hPne).mpr (hroot k hk))
      · rw [Multiset.count_eq_zero.mpr (by simpa using hrs)]
        exact Nat.zero_le _
    have hcard : s.val.card = (sinMulOddPoly N).roots.card := by
      apply le_antisymm (Multiset.card_le_card hle)
      calc
        (sinMulOddPoly N).roots.card ≤ (sinMulOddPoly N).natDegree := Polynomial.card_roots' _
        _ = m := natDegree_sinMulOddPoly hN
        _ = (Finset.Icc 1 m).card := by simp
        _ = s.card := (Finset.card_image_of_injOn hinj).symm
        _ = s.val.card := rfl
    have hroots : (sinMulOddPoly N).roots = s.val :=
      (Multiset.eq_of_le_of_card_le hle (le_of_eq hcard.symm)).symm
    have hsplits : (sinMulOddPoly N).Splits := by
      rw [Polynomial.splits_iff_card_roots, ← hcard, natDegree_sinMulOddPoly hN,
        Finset.card_val, Finset.card_image_of_injOn hinj]
      simp [m]
    have hvieta := hsplits.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
    rw [nextCoeff_sinMulOddPoly hN3, leadingCoeff_sinMulOddPoly hN, hroots] at hvieta
    simp only [Finset.sum_val] at hvieta
    rw [Finset.sum_image hinj] at hvieta
    simp only [id_eq] at hvieta
    have hchoose : (Nat.choose N 3 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 6 := by
      have h0 := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ N by omega)
      have h3 : Nat.factorial 3 = 6 := by decide
      rw [h3] at h0
      have hfacEq : N * (N - 1) * (N - 2) * Nat.factorial (N - 3) =
          Nat.choose N 3 * 6 * Nat.factorial (N - 3) := by
        have hN3_ne : N - 2 ≠ 0 := by omega
        have hN2_ne : N - 1 ≠ 0 := by omega
        have hN1_ne : N ≠ 0 := by omega
        have hpred3 : (N - 2 - 1) = N - 3 := by omega
        have hpred2 : (N - 1 - 1) = N - 2 := by omega
        calc
          N * (N - 1) * (N - 2) * Nat.factorial (N - 3)
              = N * (N - 1) * ((N - 2) * Nat.factorial (N - 2 - 1)) := by rw [hpred3]; ring
          _ = N * (N - 1) * Nat.factorial (N - 2) := by
              rw [Nat.mul_factorial_pred hN3_ne]
          _ = N * ((N - 1) * Nat.factorial (N - 1 - 1)) := by rw [hpred2]; ring
          _ = N * Nat.factorial (N - 1) := by
              rw [Nat.mul_factorial_pred hN2_ne]
          _ = Nat.factorial N := Nat.mul_factorial_pred hN1_ne
          _ = Nat.choose N 3 * 6 * Nat.factorial (N - 3) := by linarith
      have hnat : N * (N - 1) * (N - 2) = Nat.choose N 3 * 6 :=
        Nat.mul_right_cancel (Nat.factorial_pos _) hfacEq
      have hcast : ((N * (N - 1) * (N - 2) : ℕ) : ℝ) = ((Nat.choose N 3 * 6 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
      have hN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
        rw [Nat.cast_sub (show 2 ≤ N by omega)]; norm_num
      push_cast [hN1, hN2] at hcast
      linarith
    rw [hchoose] at hvieta
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfin : -(N : ℝ) * ∑ k ∈ Finset.Icc 1 m,
          (Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) / Real.sin (Real.pi * (k : ℝ) / (N : ℝ))) ^ 2 =
        -(N : ℝ) * (((N : ℝ) - 1) * ((N : ℝ) - 2) / 6) := by
      dsimp only [rootFn] at hvieta; linarith
    exact mul_left_cancel₀ (neg_ne_zero.mpr hNne) hfin

/-- For every integer `N ≥ 1`, the sum of reciprocal squared sines at the interior grid angles
`π * k / N` (`1 ≤ k ≤ N - 1`) equals `(N^2 - 1) / 3`. -/
theorem sum_one_div_sin_sq_pi_div (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 (N - 1), (Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) ^ 2)⁻¹ =
      ((N : ℝ) ^ 2 - 1) / 3 := by
  rcases Nat.eq_or_lt_of_le hN with rfl | hN2
  · simp
  · have hNge2 : 2 ≤ N := hN2
    have hsymm : ∀ k ≤ N,
        Real.sin (Real.pi * ((N - k : ℕ) : ℝ) / (N : ℝ)) =
          Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) := by
      intro k hk
      have hsub : Real.pi * ((N - k : ℕ) : ℝ) / (N : ℝ) =
          Real.pi - Real.pi * (k : ℝ) / (N : ℝ) := by
        rw [Nat.cast_sub hk]
        field_simp [show (N : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
      rw [hsub, Real.sin_pi_sub]
    have hcsc : ∀ k ∈ Finset.Icc 1 ((N - 1) / 2),
        (Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) ^ 2)⁻¹ =
          1 + (Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) /
            Real.sin (Real.pi * (k : ℝ) / (N : ℝ))) ^ 2 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hsin : Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) ≠ 0 :=
        (sin_pi_mul_div_pos hk.1 (by omega)).ne'
      have hpyth := Real.sin_sq_add_cos_sq (Real.pi * (k : ℝ) / (N : ℝ))
      rw [div_pow]
      field_simp [hsin]
      linarith [hpyth]
    have hhalf :
        ∑ k ∈ Finset.Icc 1 ((N - 1) / 2), (Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) ^ 2)⁻¹ =
          (((N - 1) / 2 : ℕ) : ℝ) + ((N : ℝ) - 1) * ((N : ℝ) - 2) / 6 := by
      rw [Finset.sum_congr rfl hcsc, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        show (N - 1) / 2 + 1 - 1 = (N - 1) / 2 by omega, nsmul_eq_mul, mul_one,
        sum_cot_sq_pi_div N hNge2]
    rcases Nat.even_or_odd N with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hr : 1 ≤ r := by omega
      have hsplit : Finset.Icc 1 (r + r - 1) =
          insert r (Finset.Icc 1 (r - 1) ∪
            (Finset.Icc 1 (r - 1)).image (fun k ↦ r + r - k)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hk
          rcases lt_trichotomy k r with hlt | rfl | hgt
          · exact Or.inr (Or.inl ⟨hk.1, by omega⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨r + r - k, ⟨by omega, by omega⟩, by omega⟩)
        · rintro (rfl | ⟨h1, h2⟩ | ⟨a, ⟨ha1, ha2⟩, rfl⟩) <;> omega
      have hnotmem : r ∉ Finset.Icc 1 (r - 1) ∪
          (Finset.Icc 1 (r - 1)).image (fun k ↦ r + r - k) := by
        intro h; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image] at h; omega
      have hdisj : Disjoint (Finset.Icc 1 (r - 1))
          ((Finset.Icc 1 (r - 1)).image (fun k ↦ r + r - k)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2; simp only [Finset.mem_Icc, Finset.mem_image] at hk1 hk2; omega
      have hinj : Set.InjOn (fun k ↦ r + r - k) (Finset.Icc 1 (r - 1)) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        dsimp only at hab
        omega
      rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_union hdisj, Finset.sum_image hinj]
      have hmid : (Real.sin (Real.pi * (r : ℝ) / ((r + r : ℕ) : ℝ)) ^ 2)⁻¹ = 1 := by
        have harg : Real.pi * (r : ℝ) / ((r + r : ℕ) : ℝ) = Real.pi / 2 := by
          push_cast; field_simp [show (r : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]; ring
        rw [harg, Real.sin_pi_div_two]; norm_num
      have hmirror :
          ∑ k ∈ Finset.Icc 1 (r - 1),
            (Real.sin (Real.pi * ((r + r - k : ℕ) : ℝ) / ((r + r : ℕ) : ℝ)) ^ 2)⁻¹ =
          ∑ k ∈ Finset.Icc 1 (r - 1),
            (Real.sin (Real.pi * (k : ℝ) / ((r + r : ℕ) : ℝ)) ^ 2)⁻¹ :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.mem_Icc] at hk; rw [hsymm k (by omega)]
      have hm : (r + r - 1) / 2 = r - 1 := by omega
      rw [hm] at hhalf
      rw [hmid, hmirror, hhalf, Nat.cast_sub hr]
      push_cast; ring
    · have hr : 1 ≤ r := by omega
      have hsplit : Finset.Icc 1 (2 * r + 1 - 1) =
          Finset.Icc 1 r ∪ (Finset.Icc 1 r).image (fun k ↦ 2 * r + 1 - k) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hk
          by_cases hkr : k ≤ r
          · exact Or.inl ⟨hk.1, hkr⟩
          · exact Or.inr ⟨2 * r + 1 - k, ⟨by omega, by omega⟩, by omega⟩
        · rintro (⟨h1, h2⟩ | ⟨a, ⟨ha1, ha2⟩, rfl⟩) <;> omega
      have hdisj : Disjoint (Finset.Icc 1 r)
          ((Finset.Icc 1 r).image (fun k ↦ 2 * r + 1 - k)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2; simp only [Finset.mem_Icc, Finset.mem_image] at hk1 hk2; omega
      have hinj : Set.InjOn (fun k ↦ 2 * r + 1 - k) (Finset.Icc 1 r) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        dsimp only at hab
        omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj]
      have hmirror :
          ∑ k ∈ Finset.Icc 1 r,
            (Real.sin (Real.pi * ((2 * r + 1 - k : ℕ) : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) ^ 2)⁻¹ =
          ∑ k ∈ Finset.Icc 1 r,
            (Real.sin (Real.pi * (k : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) ^ 2)⁻¹ :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.mem_Icc] at hk; rw [hsymm k (by omega)]
      have hm : (2 * r + 1 - 1) / 2 = r := by omega
      rw [hm] at hhalf
      rw [hmirror, hhalf]
      push_cast; ring

end TrigSums

section Witnesses

/-- Base-case witness `N = 2`: `∑_{k=1}^1 sin^{-2}(π k / 2) = 1`. -/
theorem sum_one_div_sin_sq_pi_div_two :
    ∑ k ∈ Finset.Icc (1 : ℕ) 1, (Real.sin (Real.pi * (k : ℝ) / 2) ^ 2)⁻¹ = 1 := by
  simp

/-- Base-case witness `N = 3`: `∑_{k=1}^2 sin^{-2}(π k / 3) = 8 / 3`. -/
theorem sum_one_div_sin_sq_pi_div_three :
    ∑ k ∈ Finset.Icc (1 : ℕ) 2, (Real.sin (Real.pi * (k : ℝ) / 3) ^ 2)⁻¹ = 8 / 3 := by
  have h := sum_one_div_sin_sq_pi_div 3 (by norm_num)
  norm_num at h ⊢
  exact h

end Witnesses

end Real

namespace Complex

/-! ### 2. Complex Exponential Chord-Length Identity and Reciprocal Sum -/

section CircleChordSum

/-- The squared Euclidean distance between `exp(2πiθ)` and `1` equals `4 sin^2(πθ)`. -/
theorem norm_exp_two_pi_mul_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp (2 * Real.pi * θ * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (Real.pi * θ) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  have harg : (2 * Real.pi * θ : ℂ) * Complex.I = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
    mul_one, sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
    Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im, sub_zero]
  have hcos : Real.cos (2 * Real.pi * θ) = 1 - 2 * Real.sin (Real.pi * θ) ^ 2 := by
    have : 2 * Real.pi * θ = 2 * (Real.pi * θ) := by ring
    rw [this, Real.cos_two_mul]
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi * θ)
    linarith
  have hsin2 : Real.sin (2 * Real.pi * θ) ^ 2 = 4 * Real.sin (Real.pi * θ) ^ 2 *
      Real.cos (Real.pi * θ) ^ 2 := by
    have : 2 * Real.pi * θ = 2 * (Real.pi * θ) := by ring
    rw [this, Real.sin_two_mul]; ring
  have hpyth := Real.sin_sq_add_cos_sq (Real.pi * θ)
  calc
    (Real.cos (2 * Real.pi * θ) - 1) * (Real.cos (2 * Real.pi * θ) - 1) +
        Real.sin (2 * Real.pi * θ) * Real.sin (2 * Real.pi * θ)
      = (-2 * Real.sin (Real.pi * θ) ^ 2) ^ 2 + Real.sin (2 * Real.pi * θ) ^ 2 := by
          rw [hcos]; ring
    _ = 4 * Real.sin (Real.pi * θ) ^ 2 *
          (Real.sin (Real.pi * θ) ^ 2 + Real.cos (Real.pi * θ) ^ 2) := by
          rw [hsin2]; ring
    _ = 4 * Real.sin (Real.pi * θ) ^ 2 := by rw [hpyth]; ring

/-- For every integer `N ≥ 1`, the sum of reciprocal squared chord lengths
`‖exp(2πik/N) - 1‖⁻²` over `1 ≤ k ≤ N - 1` equals `(N^2 - 1) / 12`. -/
theorem sum_norm_exp_sub_one_inv_sq (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 (N - 1),
      (‖Complex.exp (2 * Real.pi * (k : ℝ) / (N : ℝ) * Complex.I) - 1‖ ^ 2)⁻¹ =
      ((N : ℝ) ^ 2 - 1) / 12 := by
  have hterm : ∀ k ∈ Finset.Icc 1 (N - 1),
      (‖Complex.exp (2 * Real.pi * (k : ℝ) / (N : ℝ) * Complex.I) - 1‖ ^ 2)⁻¹ =
        4⁻¹ * (Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) ^ 2)⁻¹ := by
    intro k _
    have h1 : (2 * (Real.pi : ℂ) * (k : ℝ) / (N : ℝ) * Complex.I) =
        2 * Real.pi * (((k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, norm_exp_two_pi_mul_I_sub_one_sq ((k : ℝ) / (N : ℝ)), mul_inv,
      show Real.pi * ((k : ℝ) / (N : ℝ)) = Real.pi * (k : ℝ) / (N : ℝ) by ring]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Real.sum_one_div_sin_sq_pi_div N hN]
  ring

end CircleChordSum

end Complex
