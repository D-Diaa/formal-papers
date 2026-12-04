/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.DiscreteHardy.BozaCarroExtension

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Compactly Supported Biorthogonal Strang--Fix Cardinal Splines

Explicit compactly supported `C^{s+1}` biorthogonal Strang--Fix cardinal spline pairs `(Φ, χ)`
on `ℝ^n` (`Fin n → ℝ`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Centered cardinal B-spline regularity
   (`PaperLib.BozaCarroDiscreteHardy.contDiff_cardinalBasis_of_add_one_le`,
   `PaperLib.BozaCarroDiscreteHardy.contDiff_cardinalBasis_succ`)**: global `C^k` differentiability
   of
   `BSpline.cardinalBasis m` for `k + 1 ≤ m`.
2. **Weighted Gram-matrix dual spline (`PaperLib.BozaCarroDiscreteHardy.biorthogonalSplineLeft`,
   `PaperLib.BozaCarroDiscreteHardy.biorthogonalSplineRight`)**: inversion of the compactly
   supported Gram
   operator against a `C_c^∞` bump on `(-1, 1)` to produce a dual `C_c^{s+1}` tensor spline
   biorthogonal to `tensorCardinalSpline n (2 * s + 3)` on `ℤ^n`.
3. **Strang--Fix polynomial reproduction
   (`PaperLib.BozaCarroDiscreteHardy.IsBiorthogonalSplinePair`,
   `PaperLib.BozaCarroDiscreteHardy.isBiorthogonalSplinePair_biorthogonalSpline`,
   `PaperLib.BozaCarroDiscreteHardy.exists_isBiorthogonalSplinePair`)**: exact polynomial
   reproduction up to
   degree `s` by integer translates of `biorthogonalSplineRight n s`.

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.biorthogonalSplineLeft`,
  `PaperLib.BozaCarroDiscreteHardy.biorthogonalSplineRight`: explicit compactly supported dual and
  primal
  `C^{s+1}` tensor cardinal spline kernels.
* `PaperLib.BozaCarroDiscreteHardy.IsBiorthogonalSplinePair`: predicate for `C^{s+1}_c(ℝ^n)`
  biorthogonal
  Strang--Fix spline pairs reproducing polynomials up to degree `s`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.contDiff_cardinalBasis_of_add_one_le`,
  `PaperLib.BozaCarroDiscreteHardy.contDiff_cardinalBasis_succ`: `C^k` regularity of centered
  cardinal
  B-splines.
* `PaperLib.BozaCarroDiscreteHardy.isBiorthogonalSplinePair_biorthogonalSpline`,
  `PaperLib.BozaCarroDiscreteHardy.exists_isBiorthogonalSplinePair`: construction and existence of
  compactly supported `C^{s+1}` biorthogonal Strang--Fix spline pairs in all dimensions `n` and
  orders `s`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
* C. K. Chui, *An Introduction to Wavelets*, Wavelet Analysis and Its Applications **1**,
  Academic Press, 1992.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators Topology

namespace PaperLib.BozaCarroDiscreteHardy

variable {n : ℕ}

/-! ### Explicit `C^{s+1}_c` Biorthogonal Strang--Fix Cardinal Spline Pair -/

section BiorthogonalSplinePair

/-- Global `C^k` regularity of centered cardinal B-splines `BSpline.cardinalBasis m` for
`k + 1 ≤ m`. -/
theorem contDiff_cardinalBasis_of_add_one_le {k m : ℕ} (hkm : k + 1 ≤ m) :
    ContDiff ℝ k (BSpline.cardinalBasis m) := by
  induction k generalizing m with
  | zero => exact contDiff_zero.mpr (BSpline.continuous_cardinalBasis_of_one_le (by omega))
  | succ k ih =>
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hp : 1 ≤ p := by omega
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (BSpline.hasDerivAt_cardinalBasis_succ hp x).differentiableAt,
      fun h ↦ by simp at h, ?_⟩
    rw [show deriv (BSpline.cardinalBasis (p + 1)) =
        fun x ↦ BSpline.cardinalBasis p (x + 1 / 2) - BSpline.cardinalBasis p (x - 1 / 2) from
        funext (BSpline.deriv_cardinalBasis_succ hp)]
    exact ((ih (by omega)).comp (contDiff_id.add contDiff_const)).sub
      ((ih (by omega)).comp (contDiff_id.sub contDiff_const))

/-- Global `C^k` regularity of the centered cardinal B-spline `BSpline.cardinalBasis (k + 1)`. -/
theorem contDiff_cardinalBasis_succ (k : ℕ) :
    ContDiff ℝ k (BSpline.cardinalBasis (k + 1)) :=
  contDiff_cardinalBasis_of_add_one_le le_rfl

private lemma poly_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma cardinalBasis_shift_eq_zero_outside_Icc (r q : ℕ) (hr : r ≤ q + 1)
    {a x : ℝ} (hx : x ∈ Set.Ioo (a - 1) (a + 1)) {j : ℤ}
    (hj : j ∉ Finset.Icc (-(⌈|a|⌉ + (q : ℤ) + 3)) (⌈|a|⌉ + (q : ℤ) + 3)) (δ : ℝ)
    (hδ : |δ| ≤ 1) :
    BSpline.cardinalBasis r (x - (j : ℝ) + δ) = 0 := by
  apply BSpline.cardinalBasis_eq_zero_of_not_mem_Ico
  intro ⟨h1, h2⟩; apply hj; rw [Finset.mem_Icc]
  have hrq : ((r : ℝ) + 1) / 2 ≤ (q : ℝ) + 1 := by
    linarith [show (r : ℝ) ≤ (q : ℝ) + 1 by exact_mod_cast hr]
  have hδ' := abs_le.mp hδ
  have ha_abs : -|a| ≤ a ∧ a ≤ |a| := abs_le.mp le_rfl
  have ha_ceil : |a| ≤ (⌈|a|⌉ : ℝ) := Int.le_ceil _
  exact ⟨Int.cast_le (R := ℝ).mp (by push_cast; linarith [hx.1, hx.2]),
    Int.cast_le (R := ℝ).mp (by push_cast; linarith [hx.1, hx.2])⟩

private lemma exists_poly_eq_tsum_pow_mul_cardinalBasis (d : ℕ) :
    ∀ p : ℕ, d + 1 ≤ p → ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧
      ∀ x : ℝ, ∑' j : ℤ, (j : ℝ) ^ d * BSpline.cardinalBasis p (x - (j : ℝ)) = P.eval x := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hdp
    rcases d with _ | d
    · exact ⟨1, by simp, fun x ↦ by simp [BSpline.tsum_cardinalBasis_eq_one p x]⟩
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      have hq1 : 1 ≤ q := by omega
      let Pr : ℕ → Polynomial ℝ := fun r ↦
        if hr : r ≤ d then (ih r (Nat.lt_succ_of_le hr) q (by omega)).choose else 0
      have hPr_deg : ∀ r ≤ d, (Pr r).natDegree ≤ r := fun r hr ↦ by
        simp only [Pr, hr, ↓reduceDIte]
        exact (ih r (Nat.lt_succ_of_le hr) q (by omega)).choose_spec.1
      have hPr_eval : ∀ r ≤ d, ∀ y : ℝ,
          ∑' j : ℤ, (j : ℝ) ^ r * BSpline.cardinalBasis q (y - (j : ℝ)) = (Pr r).eval y :=
        fun r hr y ↦ by
          simp only [Pr, hr, ↓reduceDIte]
          exact (ih r (Nat.lt_succ_of_le hr) q (by omega)).choose_spec.2 y
      let f : ℝ → ℝ := fun x ↦
        ∑' j : ℤ, (j : ℝ) ^ (d + 1) * BSpline.cardinalBasis (q + 1) (x - (j : ℝ))
      let Q : Polynomial ℝ := ∑ r ∈ Finset.range (d + 1),
        Polynomial.C (((d + 1).choose r : ℕ) : ℝ) *
          (Pr r).comp (Polynomial.X - Polynomial.C (1 / 2))
      have hQ_deg : Q.natDegree ≤ d := by
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r hr ↦ ?_)
        have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans ?_)
        rw [Polynomial.natDegree_X_sub_C, mul_one]
        exact (hPr_deg r hrd).trans hrd
      have hf_deriv : ∀ a : ℝ, HasDerivAt f (Q.eval a) a := by
        intro a
        let M : ℤ := ⌈|a|⌉ + (q : ℤ) + 3
        let J : Finset ℤ := Finset.Icc (-M) M
        have hev : f =ᶠ[𝓝 a] fun y ↦
            ∑ j ∈ J, (j : ℝ) ^ (d + 1) * BSpline.cardinalBasis (q + 1) (y - (j : ℝ)) := by
          filter_upwards [Ioo_mem_nhds (by linarith : a - 1 < a) (by linarith : a < a + 1)] with
            y hy
          refine tsum_eq_sum fun j hj ↦ ?_
          have hz := cardinalBasis_shift_eq_zero_outside_Icc (q + 1) q le_rfl hy hj 0 (by norm_num)
          rw [add_zero] at hz; rw [hz, mul_zero]
        have hsum_deriv : HasDerivAt
            (fun y ↦ ∑ j ∈ J, (j : ℝ) ^ (d + 1) * BSpline.cardinalBasis (q + 1) (y - (j : ℝ)))
            (∑ j ∈ J, (j : ℝ) ^ (d + 1) *
              (BSpline.cardinalBasis q (a - (j : ℝ) + 1 / 2) -
                BSpline.cardinalBasis q (a - (j : ℝ) - 1 / 2))) a := by
          refine HasDerivAt.fun_sum (F := ℝ) fun j _ ↦ ?_
          have h1 : HasDerivAt (fun y ↦ BSpline.cardinalBasis (q + 1) (y - (j : ℝ)))
              ((BSpline.cardinalBasis q (a - (j : ℝ) + 1 / 2) -
                BSpline.cardinalBasis q (a - (j : ℝ) - 1 / 2)) * 1) a :=
            (BSpline.hasDerivAt_cardinalBasis_succ hq1 (a - (j : ℝ))).comp a
              ((hasDerivAt_id a).sub_const (j : ℝ))
          rw [mul_one] at h1
          exact h1.const_mul ((j : ℝ) ^ (d + 1))
        have hderiv_val : (∑ j ∈ J, (j : ℝ) ^ (d + 1) *
            (BSpline.cardinalBasis q (a - (j : ℝ) + 1 / 2) -
              BSpline.cardinalBasis q (a - (j : ℝ) - 1 / 2))) = Q.eval a := by
          have ha_mem : a ∈ Set.Ioo (a - 1) (a + 1) := ⟨by linarith, by linarith⟩
          have hts1 : (∑ j ∈ J, (j : ℝ) ^ (d + 1) * BSpline.cardinalBasis q (a - (j : ℝ) + 1 / 2)) =
              ∑' j : ℤ, (j : ℝ) ^ (d + 1) * BSpline.cardinalBasis q (a - (j : ℝ) + 1 / 2) :=
            (tsum_eq_sum fun j hj ↦ by
              rw [cardinalBasis_shift_eq_zero_outside_Icc q q (Nat.le_succ q) ha_mem hj (1 / 2)
                (by norm_num), mul_zero]).symm
          have hts2 : (∑ j ∈ J, (j : ℝ) ^ (d + 1) * BSpline.cardinalBasis q (a - (j : ℝ) - 1 / 2)) =
              ∑' j : ℤ, (j : ℝ) ^ (d + 1) * BSpline.cardinalBasis q (a - (j : ℝ) - 1 / 2) :=
            (tsum_eq_sum fun j hj ↦ by
              have hz := cardinalBasis_shift_eq_zero_outside_Icc q q (Nat.le_succ q) ha_mem hj
                (-1 / 2) (by norm_num)
              rw [show a - (j : ℝ) - 1 / 2 = a - (j : ℝ) + (-1 / 2) by ring, hz, mul_zero]).symm
          have hshift : (∑' j : ℤ, (j : ℝ) ^ (d + 1) *
                BSpline.cardinalBasis q (a - (j : ℝ) + 1 / 2)) =
              ∑' j : ℤ, ((j : ℝ) + 1) ^ (d + 1) *
                BSpline.cardinalBasis q (a - 1 / 2 - (j : ℝ)) := by
            rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
            refine tsum_congr fun j ↦ ?_
            simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
            congr 2; ring
          let M' : ℤ := ⌈|a - 1 / 2|⌉ + (q : ℤ) + 3
          let J' : Finset ℤ := Finset.Icc (-M') M'
          have hmem' : a - 1 / 2 ∈ Set.Ioo ((a - 1 / 2) - 1) ((a - 1 / 2) + 1) :=
            ⟨by linarith, by linarith⟩
          have hzero' : ∀ j : ℤ, j ∉ J' → BSpline.cardinalBasis q (a - 1 / 2 - (j : ℝ)) = 0 :=
            fun j hj ↦ by
              have hz := cardinalBasis_shift_eq_zero_outside_Icc q q (Nat.le_succ q) hmem' hj 0
                (by norm_num)
              rwa [add_zero] at hz
          have hsum_sub : (∑ j ∈ J, (j : ℝ) ^ (d + 1) *
                (BSpline.cardinalBasis q (a - (j : ℝ) + 1 / 2) -
                  BSpline.cardinalBasis q (a - (j : ℝ) - 1 / 2))) =
              ∑ j ∈ J', (((j : ℝ) + 1) ^ (d + 1) - (j : ℝ) ^ (d + 1)) *
                BSpline.cardinalBasis q (a - 1 / 2 - (j : ℝ)) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, hts1, hts2, hshift]
            rw [tsum_eq_sum (s := J') fun j hj ↦ by rw [hzero' j hj, mul_zero],
              tsum_eq_sum (s := J') fun j hj ↦ by
                rw [show a - (j : ℝ) - 1 / 2 = a - 1 / 2 - (j : ℝ) by ring, hzero' j hj, mul_zero],
              ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [show a - (j : ℝ) - 1 / 2 = a - 1 / 2 - (j : ℝ) by ring]; ring
          rw [hsum_sub]
          have hbin : ∀ j : ℤ, ((j : ℝ) + 1) ^ (d + 1) - (j : ℝ) ^ (d + 1) =
              ∑ r ∈ Finset.range (d + 1), (((d + 1).choose r : ℕ) : ℝ) * (j : ℝ) ^ r := fun j ↦ by
            have hadd := add_pow (j : ℝ) 1 (d + 1)
            rw [Finset.sum_range_succ, Nat.choose_self] at hadd
            simp only [one_pow, mul_one, Nat.cast_one] at hadd
            rw [hadd]; ring_nf
          simp_rw [hbin, Finset.sum_mul]
          rw [Finset.sum_comm]
          simp only [Q, poly_eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hts3 : (∑ j ∈ J', (j : ℝ) ^ r * BSpline.cardinalBasis q (a - 1 / 2 - (j : ℝ))) =
              ∑' j : ℤ, (j : ℝ) ^ r * BSpline.cardinalBasis q (a - 1 / 2 - (j : ℝ)) :=
            (tsum_eq_sum fun j hj ↦ by rw [hzero' j hj, mul_zero]).symm
          rw [show ∑ j ∈ J', (((d + 1).choose r : ℕ) : ℝ) * (j : ℝ) ^ r *
                BSpline.cardinalBasis q (a - 1 / 2 - (j : ℝ)) =
              (((d + 1).choose r : ℕ) : ℝ) * ∑ j ∈ J',
                (j : ℝ) ^ r * BSpline.cardinalBasis q (a - 1 / 2 - (j : ℝ)) from by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
            hts3, hPr_eval r hrd (a - 1 / 2)]
        exact (hsum_deriv.congr_of_eventuallyEq hev).congr_deriv hderiv_val
      let P : Polynomial ℝ := Polynomial.C (f 0) + ∑ k ∈ Finset.range (d + 1),
        Polynomial.C (Q.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)
      have hP_deg : P.natDegree ≤ d + 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_X_pow_le _).trans (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
      have hP_deriv : P.derivative = Q := by
        dsimp only [P]
        rw [Polynomial.derivative_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_sum]
        have hterm : ∑ k ∈ Finset.range (d + 1),
            Polynomial.derivative (Polynomial.C (Q.coeff k / ((k : ℝ) + 1)) *
              Polynomial.X ^ (k + 1)) =
            ∑ k ∈ Finset.range (d + 1), Polynomial.C (Q.coeff k) * Polynomial.X ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, ← mul_assoc,
            ← Polynomial.C_mul]
          congr 2
          have hne : (k : ℝ) + 1 ≠ 0 := by positivity
          push_cast; field_simp [hne]
        rw [hterm]
        nth_rw 2 [← Polynomial.sum_C_mul_X_pow_eq Q]
        exact (Polynomial.sum_over_range' Q (f := fun n a ↦ Polynomial.C a * Polynomial.X ^ n)
          (fun _ ↦ by simp) (d + 1) (Nat.lt_succ_of_le hQ_deg)).symm
      have hconst : ∀ x : ℝ, f x - P.eval x = f 0 - P.eval 0 := fun x ↦
        is_const_of_deriv_eq_zero
          (fun a ↦ ((hf_deriv a).sub (P.hasDerivAt a)).differentiableAt)
          (fun a ↦ by simpa [hP_deriv] using ((hf_deriv a).sub (P.hasDerivAt a)).deriv) x 0
      have hP0 : P.eval 0 = f 0 := by
        simp only [P, Polynomial.eval_add, Polynomial.eval_C, poly_eval_finset_sum,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero]
      refine ⟨P, hP_deg, fun x ↦ ?_⟩
      have hx := hconst x
      rw [hP0, sub_self, sub_eq_zero] at hx
      exact hx

private lemma eq_zero_of_sum_cardinalBasis_shift_eq_zero_on_Ioo (s : ℕ) (c : ℤ → ℝ)
    (hsum : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      ∑ i ∈ Finset.Icc (-(s + 2 : ℤ)) (s + 2 : ℤ),
        c i * BSpline.cardinalBasis (2 * s + 3) (t + (i : ℝ)) = 0) :
    ∀ i ∈ Finset.Icc (-(s + 2 : ℤ)) (s + 2 : ℤ), c i = 0 := by
  let m : ℕ := 2 * s + 3
  have hknot0 : BSpline.cardinalKnot m ((s + 2 : ℤ) - 1) = 0 := by
    simp [BSpline.cardinalKnot_apply, m]; ring
  have hknot1 : BSpline.cardinalKnot m (s + 2 : ℤ) = 1 := by
    simp [BSpline.cardinalKnot_apply, m]; ring
  have hsplit : Finset.Icc (-(s + 2 : ℤ)) (s + 2 : ℤ) =
      insert (s + 2 : ℤ) (Finset.Icc (-(s + 2 : ℤ)) (s + 1 : ℤ)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hlocal : ∀ t ∈ Set.Ioo (BSpline.cardinalKnot m ((s + 2 : ℤ) - 1))
      (BSpline.cardinalKnot m (s + 2 : ℤ)),
      ∑ k ∈ Finset.Icc ((s + 2 : ℤ) - (m : ℤ)) (s + 2 : ℤ),
        c (-k) * BSpline.zBasis (BSpline.cardinalKnot m) m k t = 0 := by
    intro t ht
    rw [hknot0, hknot1] at ht
    have h0 := hsum t ⟨by linarith [ht.1], ht.2⟩
    have htop : BSpline.cardinalBasis m (t + ((s + 2 : ℤ) : ℝ)) = 0 :=
      BSpline.cardinalBasis_eq_zero_of_right_le m (by push_cast [m]; linarith [ht.1])
    rw [hsplit, Finset.sum_insert (by simp), htop, mul_zero, zero_add] at h0
    rw [← h0]
    refine Finset.sum_bij (fun k _ ↦ -k)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).2; omega,
        by have := (Finset.mem_Icc.mp hk).1; dsimp [m] at *; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨-i, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).2; dsimp [m]; omega,
        by have := (Finset.mem_Icc.mp hi).1; omega⟩, neg_neg i⟩)
      (fun k _ ↦ by
        dsimp only [m]
        rw [BSpline.zBasis_cardinalKnot_eq_cardinalBasis_sub, Int.cast_neg, sub_eq_add_neg])
  have hleft := BSpline.eq_zero_of_sum_zBasis_eq_zero_on_Ioo (BSpline.cardinalKnot_mono m) m
    (s + 2 : ℤ) (by rw [hknot0, hknot1]; norm_num) (fun k ↦ c (-k)) hlocal
  have hci : ∀ i ∈ Finset.Icc (-(s + 2 : ℤ)) (s + 1 : ℤ), c i = 0 := fun i hi ↦ by
    have hi' := Finset.mem_Icc.mp hi
    have hk := hleft (-i) (Finset.mem_Icc.mpr ⟨by dsimp [m]; omega, by omega⟩)
    simpa using hk
  have hmid := hsum (-1 / 2) (by norm_num)
  rw [hsplit, Finset.sum_insert (by simp),
    Finset.sum_eq_zero (fun i hi ↦ by rw [hci i hi, zero_mul]), add_zero] at hmid
  have hpos : 0 < BSpline.cardinalBasis m (-1 / 2 + ((s + 2 : ℤ) : ℝ)) :=
    BSpline.cardinalBasis_pos_of_mem_Ioo m ⟨by push_cast [m]; linarith, by push_cast [m]; linarith⟩
  have htop_zero : c (s + 2 : ℤ) = 0 := (mul_eq_zero.mp hmid).resolve_right hpos.ne'
  intro i hi
  rw [Finset.mem_Icc] at hi
  by_cases htop_i : i = (s + 2 : ℤ)
  · exact htop_i ▸ htop_zero
  · exact hci i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)

private noncomputable def splineIndexSet (s : ℕ) : Finset ℤ :=
  Finset.Icc (-(s + 2 : ℤ)) (s + 2 : ℤ)

private lemma zero_mem_splineIndexSet (s : ℕ) : (0 : ℤ) ∈ splineIndexSet s := by
  simp only [splineIndexSet, Finset.mem_Icc]; omega

private noncomputable def unitBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def splineGramMap (s : ℕ) :
    (↥(splineIndexSet s) → ℝ) →ₗ[ℝ] (↥(splineIndexSet s) → ℝ) where
  toFun c j := ∑ i : ↥(splineIndexSet s),
    (∫ t in (-1 : ℝ)..1, (unitBump t : ℝ) *
      BSpline.cardinalBasis (2 * s + 3) (t + (i.1 : ℝ)) *
      BSpline.cardinalBasis (2 * s + 3) (t + (j.1 : ℝ))) * c i
  map_add' c₁ c₂ := by ext j; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma continuous_unitBump_mul_cardinalBasis (s : ℕ) (k : ℤ) :
    Continuous fun t : ℝ ↦ (unitBump t : ℝ) *
      BSpline.cardinalBasis (2 * s + 3) (t + (k : ℝ)) :=
  unitBump.continuous.mul ((BSpline.continuous_cardinalBasis_of_one_le (by omega)).comp
    (continuous_id.add continuous_const))

private lemma injective_splineGramMap (s : ℕ) : Function.Injective (splineGramMap s) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hsum_zero : ∑ j : ↥(splineIndexSet s), c j * (splineGramMap s c j) = 0 := by simp [hc]
  let g : ℝ → ℝ := fun t ↦ ∑ i : ↥(splineIndexSet s),
    c i * BSpline.cardinalBasis (2 * s + 3) (t + (i.1 : ℝ))
  have hquad : ∫ t in (-1 : ℝ)..1, (unitBump t : ℝ) * g t ^ 2 = 0 := by
    have hint_ij : ∀ j i : ↥(splineIndexSet s), IntervalIntegrable
        (fun t ↦ c j * c i * ((unitBump t : ℝ) *
          BSpline.cardinalBasis (2 * s + 3) (t + (i.1 : ℝ)) *
          BSpline.cardinalBasis (2 * s + 3) (t + (j.1 : ℝ)))) volume (-1) 1 :=
      fun j i ↦ ((continuous_const.mul ((continuous_unitBump_mul_cardinalBasis s i.1).mul
        ((BSpline.continuous_cardinalBasis_of_one_le (by omega)).comp
          (continuous_id.add continuous_const)))).intervalIntegrable _ _)
    have hrew : (fun t : ℝ ↦ (unitBump t : ℝ) * g t ^ 2) = fun t ↦
        ∑ j : ↥(splineIndexSet s), ∑ i : ↥(splineIndexSet s),
          c j * c i * ((unitBump t : ℝ) *
            BSpline.cardinalBasis (2 * s + 3) (t + (i.1 : ℝ)) *
            BSpline.cardinalBasis (2 * s + 3) (t + (j.1 : ℝ))) := by
      ext t; simp only [g, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew, intervalIntegral.integral_finsetSum (s := Finset.univ)
      (f := fun j t ↦ ∑ i : ↥(splineIndexSet s),
        c j * c i * ((unitBump t : ℝ) *
          BSpline.cardinalBasis (2 * s + 3) (t + (i.1 : ℝ)) *
          BSpline.cardinalBasis (2 * s + 3) (t + (j.1 : ℝ))))
      fun j _ ↦ by
        have _ : ∀ i : ↥(splineIndexSet s), Continuous fun t : ℝ ↦
            c j * c i * ((unitBump t : ℝ) * BSpline.cardinalBasis (2 * s + 3) (t + (i.1 : ℝ)) *
              BSpline.cardinalBasis (2 * s + 3) (t + (j.1 : ℝ))) := fun i ↦
          continuous_const.mul ((continuous_unitBump_mul_cardinalBasis s i.1).mul
            ((BSpline.continuous_cardinalBasis_of_one_le (by omega)).comp
              (continuous_id.add continuous_const)))
        exact (by fun_prop : Continuous fun t : ℝ ↦ ∑ i : ↥(splineIndexSet s),
          c j * c i * ((unitBump t : ℝ) * BSpline.cardinalBasis (2 * s + 3) (t + (i.1 : ℝ)) *
            BSpline.cardinalBasis (2 * s + 3) (t + (j.1 : ℝ)))).intervalIntegrable (-1) 1]
    have hinner : ∑ j : ↥(splineIndexSet s), ∫ t in (-1 : ℝ)..1, ∑ i : ↥(splineIndexSet s),
        c j * c i * ((unitBump t : ℝ) *
          BSpline.cardinalBasis (2 * s + 3) (t + (i.1 : ℝ)) *
          BSpline.cardinalBasis (2 * s + 3) (t + (j.1 : ℝ))) =
        ∑ j : ↥(splineIndexSet s), c j * (splineGramMap s c j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
        (f := fun i t ↦ c j * c i * ((unitBump t : ℝ) *
          BSpline.cardinalBasis (2 * s + 3) (t + (i.1 : ℝ)) *
          BSpline.cardinalBasis (2 * s + 3) (t + (j.1 : ℝ))))
        fun i _ ↦ hint_ij j i]
      simp only [splineGramMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
    rw [hinner, hsum_zero]
  have hg_cont : Continuous fun t : ℝ ↦ (unitBump t : ℝ) * g t ^ 2 := by
    have _ : ∀ i : ↥(splineIndexSet s), Continuous fun t : ℝ ↦
        c i * BSpline.cardinalBasis (2 * s + 3) (t + (i.1 : ℝ)) := fun i ↦
      continuous_const.mul ((BSpline.continuous_cardinalBasis_of_one_le (by omega)).comp
        (continuous_id.add continuous_const))
    have hg0 : Continuous g := by dsimp [g]; fun_prop
    exact unitBump.continuous.mul (hg0.pow 2)
  have hnonneg : ∀ t : ℝ, 0 ≤ (unitBump t : ℝ) * g t ^ 2 := fun t ↦
    mul_nonneg unitBump.nonneg (sq_nonneg _)
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hquad
  have hae : (fun t : ℝ ↦ (unitBump t : ℝ) * g t ^ 2) =ᵐ[volume.restrict (Set.Ioc (-1) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnonneg) hg_cont.integrableOn_Ioc).mp hquad
  have hIoo_zero : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, (unitBump t : ℝ) * g t ^ 2 = 0 := by
    intro t ht
    by_contra hne
    have hpos : 0 < (unitBump t : ℝ) * g t ^ 2 := lt_of_le_of_ne (hnonneg t) (Ne.symm hne)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
      (((unitBump t : ℝ) * g t ^ 2) / 2) (half_pos hpos)
    let η : ℝ := min δ (min (t + 1) (1 - t))
    have hη0 : 0 < η := lt_min hδ0 (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
    have hsub : Set.Ioo (t - η) (t + η) ⊆ Set.Ioc (-1 : ℝ) 1 := fun y hy ↦
      ⟨by linarith [hy.1, min_le_right δ (min (t + 1) (1 - t)), min_le_left (t + 1) (1 - t)],
        by linarith [hy.2, min_le_right δ (min (t + 1) (1 - t)), min_le_right (t + 1) (1 - t)]⟩
    have hnonzero : Set.Ioo (t - η) (t + η) ⊆ {y : ℝ | (unitBump y : ℝ) * g y ^ 2 ≠ 0} := by
      intro y hy
      have hdist : dist y t < δ := by
        rw [Real.dist_eq, abs_lt]
        have hηδ : η ≤ δ := min_le_left _ _
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h1 := hδ hdist
      rw [Real.dist_eq, abs_lt] at h1
      intro hz; rw [hz] at h1; linarith [h1.1]
    have hnull : volume (Set.Ioo (t - η) (t + η)) = 0 := by
      have hsub_null : volume.restrict (Set.Ioc (-1 : ℝ) 1) (Set.Ioo (t - η) (t + η)) = 0 :=
        measure_mono_null hnonzero hae
      rwa [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub] at hsub_null
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull; linarith
  have hg_zero : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, g t = 0 := fun t ht ↦ by
    have hr : unitBump.rOut = 1 := rfl
    have hbp : 0 < (unitBump t : ℝ) := unitBump.pos_of_mem_ball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, hr, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hIoo_zero t ht)).resolve_left hbp.ne')
  let c' : ℤ → ℝ := fun i ↦ if hi : i ∈ splineIndexSet s then c ⟨i, hi⟩ else 0
  have hc'_sum : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      ∑ i ∈ splineIndexSet s, c' i * BSpline.cardinalBasis (2 * s + 3) (t + (i : ℝ)) = 0 := by
    intro t ht
    rw [← hg_zero t ht, ← Finset.sum_attach (splineIndexSet s)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [c', i.2]
  have hc'_zero := eq_zero_of_sum_cardinalBasis_shift_eq_zero_on_Ioo s c' hc'_sum
  ext i; simpa [c', i.2] using hc'_zero i.1 i.2

private noncomputable def biorthogonalCoeffs (s : ℕ) : ↥(splineIndexSet s) → ℝ :=
  Classical.choose
    ((LinearMap.surjective_of_injective (injective_splineGramMap s))
      (Pi.single ⟨0, zero_mem_splineIndexSet s⟩ 1))

private lemma splineGramMap_biorthogonalCoeffs (s : ℕ) :
    splineGramMap s (biorthogonalCoeffs s) = Pi.single ⟨0, zero_mem_splineIndexSet s⟩ 1 :=
  Classical.choose_spec
    ((LinearMap.surjective_of_injective (injective_splineGramMap s))
      (Pi.single ⟨0, zero_mem_splineIndexSet s⟩ 1))

private noncomputable def biorthogonalSplineLeft1D (s : ℕ) (t : ℝ) : ℝ :=
  (unitBump t : ℝ) * ∑ i : ↥(splineIndexSet s),
    biorthogonalCoeffs s i * BSpline.cardinalBasis (2 * s + 3) (t + (i.1 : ℝ))

private lemma contDiff_biorthogonalSplineLeft1D (s : ℕ) :
    ContDiff ℝ (s + 1) (biorthogonalSplineLeft1D s) := by
  have hb : ContDiff ℝ (↑(s + 1)) (unitBump : ℝ → ℝ) := unitBump.contDiff (n := (s + 1 : ℕ))
  have hc : ContDiff ℝ (↑(s + 1)) (BSpline.cardinalBasis (2 * s + 3)) := by
    rw [Nat.cast_succ]
    exact contDiff_cardinalBasis_of_add_one_le (k := s + 1) (m := 2 * s + 3) (by omega)
  have _ : ∀ i : ↥(splineIndexSet s), ContDiff ℝ (↑(s + 1))
      fun t : ℝ ↦ biorthogonalCoeffs s i * BSpline.cardinalBasis (2 * s + 3) (t + (i.1 : ℝ)) :=
    fun i ↦ contDiff_const.mul (hc.comp (contDiff_id.add contDiff_const))
  rw [← Nat.cast_succ]
  unfold biorthogonalSplineLeft1D
  fun_prop

private lemma support_biorthogonalSplineLeft1D_subset (s : ℕ) :
    Function.support (biorthogonalSplineLeft1D s) ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro t ht; by_contra hnot; apply ht
  have hr : unitBump.rOut = 1 := rfl
  have hdist : unitBump.rOut ≤ dist t 0 := by
    rw [dist_zero_right, Real.norm_eq_abs, hr]
    by_contra hlt; push Not at hlt
    exact hnot (abs_lt.mp hlt |>.imp le_of_lt le_of_lt)
  simp [biorthogonalSplineLeft1D, unitBump.zero_of_le_dist hdist]

private lemma integral_biorthogonalSplineLeft1D_mul_cardinalBasis (s : ℕ) (k : ℤ) :
    ∫ t : ℝ, biorthogonalSplineLeft1D s t * BSpline.cardinalBasis (2 * s + 3) (t - (k : ℝ)) =
      if k = 0 then 1 else 0 := by
  have hsupp : Function.support (fun t : ℝ ↦
      biorthogonalSplineLeft1D s t * BSpline.cardinalBasis (2 * s + 3) (t - (k : ℝ))) ⊆
      Set.Ioo (-1 : ℝ) 1 := by
    intro t ht
    have htL := support_biorthogonalSplineLeft1D_subset s (left_ne_zero_of_mul ht)
    have hr : unitBump.rOut = 1 := rfl
    have hne_abs : |t| ≠ 1 := by
      intro habs
      have hdist : unitBump.rOut ≤ dist t 0 := by rw [dist_zero_right, Real.norm_eq_abs, hr, habs]
      exact left_ne_zero_of_mul ht (by simp [biorthogonalSplineLeft1D,
        unitBump.zero_of_le_dist hdist])
    exact ⟨lt_of_le_of_ne htL.1 (fun h ↦ hne_abs (by simp [← h])),
      lt_of_le_of_ne htL.2 (fun h ↦ hne_abs (by simp [h]))⟩
  rw [← Set.indicator_eq_self.mpr hsupp, integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  by_cases hk : -k ∈ splineIndexSet s
  · have hsum_int : ∫ t in (-1 : ℝ)..1,
        biorthogonalSplineLeft1D s t * BSpline.cardinalBasis (2 * s + 3) (t - (k : ℝ)) =
        splineGramMap s (biorthogonalCoeffs s) ⟨-k, hk⟩ := by
      have hrew : (fun t : ℝ ↦ biorthogonalSplineLeft1D s t *
          BSpline.cardinalBasis (2 * s + 3) (t - (k : ℝ))) =
          fun t ↦ ∑ i : ↥(splineIndexSet s), biorthogonalCoeffs s i *
            ((unitBump t : ℝ) * BSpline.cardinalBasis (2 * s + 3) (t + (i.1 : ℝ)) *
              BSpline.cardinalBasis (2 * s + 3) (t + ((-k : ℤ) : ℝ))) := by
        ext t; simp only [biorthogonalSplineLeft1D, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Int.cast_neg, ← sub_eq_add_neg]; ring
      rw [hrew, intervalIntegral.integral_finsetSum (s := Finset.univ)
        (f := fun i t ↦ biorthogonalCoeffs s i *
          ((unitBump t : ℝ) * BSpline.cardinalBasis (2 * s + 3) (t + (i.1 : ℝ)) *
            BSpline.cardinalBasis (2 * s + 3) (t + ((-k : ℤ) : ℝ))))
        fun i _ ↦ (continuous_const.mul ((continuous_unitBump_mul_cardinalBasis s i.1).mul
          ((BSpline.continuous_cardinalBasis_of_one_le (by omega)).comp
            (continuous_id.add continuous_const)))).intervalIntegrable _ _]
      simp only [splineGramMap, LinearMap.coe_mk, AddHom.coe_mk]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [intervalIntegral.integral_const_mul, mul_comm]
    rw [hsum_int, splineGramMap_biorthogonalCoeffs s]
    by_cases hk0 : k = 0
    · subst hk0
      have heq : (⟨-(0 : ℤ), hk⟩ : ↥(splineIndexSet s)) = ⟨0, zero_mem_splineIndexSet s⟩ := by
        ext; simp
      rw [heq, Pi.single_eq_same]; simp
    · have hne : (⟨-k, hk⟩ : ↥(splineIndexSet s)) ≠ ⟨0, zero_mem_splineIndexSet s⟩ := by
        intro h; apply hk0; have hk' : -k = 0 := congrArg Subtype.val h; omega
      rw [Pi.single_eq_of_ne hne]; simp [hk0]
  · have hk0 : k ≠ 0 := fun h ↦ hk (by subst h; simpa using zero_mem_splineIndexSet s)
    simp only [hk0, ↓reduceIte]
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    simp only [splineIndexSet, Finset.mem_Icc] at hk
    have hnot : t - (k : ℝ) ∉ Set.Ico (-((((2 * s + 3 : ℕ) : ℝ) + 1) / 2))
        ((((2 * s + 3 : ℕ) : ℝ) + 1) / 2) := by
      intro hmem; push_cast at hmem
      rcases lt_or_gt_of_ne hk0 with hlt | hgt
      · have hle : (k : ℝ) ≤ -((s : ℝ) + 3) := by exact_mod_cast (by omega : k ≤ -(s + 3 : ℤ))
        linarith [ht.1, hmem.2]
      · have hge : (s : ℝ) + 3 ≤ (k : ℝ) := by exact_mod_cast (by omega : (s + 3 : ℤ) ≤ k)
        linarith [ht.2, hmem.1]
    rw [BSpline.cardinalBasis_eq_zero_of_not_mem_Ico (2 * s + 3) hnot, mul_zero]

/-- Tensor-product dual kernel `Φ x = ∏ l, Φ₀(x l)` in `C^{s+1}_c(ℝ^n)` biorthogonal to
`biorthogonalSplineRight n s`. -/
noncomputable def biorthogonalSplineLeft (n s : ℕ) (x : Fin n → ℝ) : ℂ :=
  ∏ l : Fin n, (biorthogonalSplineLeft1D s (x l) : ℂ)

/-- Tensor-product primal cardinal B-spline kernel `χ x = ∏ l, cardinalBasis (2 * s + 3) (x l)`
in `C^{s+1}_c(ℝ^n)`. -/
@[expose] noncomputable def biorthogonalSplineRight (n s : ℕ) (x : Fin n → ℝ) : ℂ :=
  tensorCardinalSpline n (2 * s + 3) x

/-- Unfolding identity expressing `biorthogonalSplineRight n s` as
`tensorCardinalSpline n (2 * s + 3)`. -/
theorem biorthogonalSplineRight_def (n s : ℕ) (x : Fin n → ℝ) :
    biorthogonalSplineRight n s x = tensorCardinalSpline n (2 * s + 3) x := rfl

/-- Biorthogonal Strang--Fix test-function pair `(Φ, χ)` of smoothness order `s + 1` on `ℝ^n`:
both `Φ` and `χ` lie in `C^{s+1}_c(ℝ^n)`, satisfy exact lattice biorthogonality
`∫ Φ(x) χ(x - k) dx = δ_{k,0}`, and `χ` reproduces polynomials up to degree `s`. -/
structure IsBiorthogonalSplinePair (n s : ℕ) (Φ χ : (Fin n → ℝ) → ℂ) : Prop where
  /-- The left dual kernel `Φ` belongs to `C^{s+1}_c(ℝ^n)`. -/
  testFun_left : IsContTestFun n s Φ
  /-- The right primal kernel `χ` belongs to `C^{s+1}_c(ℝ^n)`. -/
  testFun_right : IsContTestFun n s χ
  /-- Exact lattice biorthogonality `∫ Φ(x) χ(x - k) dx = δ_{k, 0}` for all `k ∈ ℤ^n`. -/
  biorthogonal : ∀ k : Fin n → ℤ,
    ∫ x : Fin n → ℝ, Φ x * χ (x - fun l ↦ (k l : ℝ)) = if k = 0 then 1 else 0
  /-- Polynomial reproduction of degree at most `s` by integer translates of `χ`. -/
  poly_repro : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s →
    (fun x : Fin n → ℝ ↦ ∑' j : Fin n → ℤ, multiPow j β * χ (x - fun l ↦ (j l : ℝ))) ∈
      contPolySubmodule n s

/-- Field-by-field equivalence characterizing `IsBiorthogonalSplinePair n s Φ χ`. -/
theorem isBiorthogonalSplinePair_def (n s : ℕ) (Φ χ : (Fin n → ℝ) → ℂ) :
    IsBiorthogonalSplinePair n s Φ χ ↔
      IsContTestFun n s Φ ∧ IsContTestFun n s χ ∧
      (∀ k : Fin n → ℤ,
        ∫ x : Fin n → ℝ, Φ x * χ (x - fun l ↦ (k l : ℝ)) = if k = 0 then 1 else 0) ∧
      (∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s →
        (fun x : Fin n → ℝ ↦ ∑' j : Fin n → ℤ, multiPow j β * χ (x - fun l ↦ (j l : ℝ))) ∈
          contPolySubmodule n s) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

private lemma isContTestFun_tensor_of_real (s : ℕ) {g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hg_diff : ContDiff ℝ (s + 1) g) (hg_supp : Function.support g ⊆ Set.Icc (-R) R) :
    IsContTestFun n s (fun x : Fin n → ℝ ↦ ∏ l : Fin n, (g (x l) : ℂ)) := by
  have hg' : ContDiff ℝ (↑(s + 1)) fun x : Fin n → ℝ ↦ ∏ l : Fin n, g (x l) := by
    have _ : ∀ l : Fin n, ContDiff ℝ (↑(s + 1)) fun x : Fin n → ℝ ↦ g (x l) := fun l ↦ by
      rw [Nat.cast_succ]
      exact hg_diff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) l)
    fun_prop
  have hsupp : HasCompactSupport fun x : Fin n → ℝ ↦ ∏ l : Fin n, g (x l) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin n → ℝ) R)
      fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro l; by_contra hgt; push Not at hgt
    refine hx (Finset.prod_eq_zero (Finset.mem_univ l) ?_)
    by_contra hne
    have hmem := hg_supp hne
    rw [Real.norm_eq_abs] at hgt
    exact absurd (abs_le.mpr ⟨hmem.1, hmem.2⟩) (not_le_of_gt hgt)
  simpa only [Complex.ofReal_prod] using IsContTestFun.of_real_contDiff hg' hsupp

private lemma polynomial_eval_comp_mem_contPolySubmodule {P : Polynomial ℝ} {d : ℕ}
    (hP : P.natDegree ≤ d) (l : Fin n) :
    (fun x : Fin n → ℝ ↦ ((P.eval (x l) : ℝ) : ℂ)) ∈ contPolySubmodule n d := by
  have heq : (fun x : Fin n → ℝ ↦ ((P.eval (x l) : ℝ) : ℂ)) =
      ∑ k ∈ Finset.range (d + 1), ((P.coeff k : ℝ) : ℂ) •
        fun x : Fin n → ℝ ↦ contMultiPow x (Function.update 0 l k) := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, contMultiPow_single_exp]
    nth_rw 1 [← Polynomial.sum_C_mul_X_pow_eq P]
    rw [Polynomial.sum_over_range' P (fun _ ↦ by simp) (d + 1) (Nat.lt_succ_of_le hP),
      poly_eval_finset_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [heq]
  refine Submodule.sum_mem _ fun k hk ↦
    Submodule.smul_mem _ _ (contMultiPow_mem_contPolySubmodule ?_)
  have hsum : ∑ i : Fin n, Function.update (0 : Fin n → ℕ) l k i = k := by
    rw [Finset.sum_eq_single l] <;> simp +contextual
  rw [hsum]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

/-- The explicit spline pair `(biorthogonalSplineLeft n s, biorthogonalSplineRight n s)`
satisfies `IsBiorthogonalSplinePair n s`. -/
theorem isBiorthogonalSplinePair_biorthogonalSpline (n s : ℕ) :
    IsBiorthogonalSplinePair n s (biorthogonalSplineLeft n s) (biorthogonalSplineRight n s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isContTestFun_tensor_of_real s zero_le_one (contDiff_biorthogonalSplineLeft1D s)
      (support_biorthogonalSplineLeft1D_subset s)
  · exact isContTestFun_tensor_of_real s (by positivity)
      (contDiff_cardinalBasis_of_add_one_le (by omega : (s + 1) + 1 ≤ 2 * s + 3))
      (BSpline.support_cardinalBasis_subset_Icc (2 * s + 3))
  · intro k
    let fprod : Fin n → ℝ → ℂ := fun l t ↦
      ((biorthogonalSplineLeft1D s t * BSpline.cardinalBasis (2 * s + 3) (t - (k l : ℝ)) : ℝ) :
        ℂ)
    have hprod : (fun x : Fin n → ℝ ↦ biorthogonalSplineLeft n s x *
        biorthogonalSplineRight n s (x - fun l ↦ (k l : ℝ))) =
        fun x ↦ ∏ l : Fin n, fprod l (x l) := by
      ext x
      simp only [biorthogonalSplineLeft, biorthogonalSplineRight_def, tensorCardinalSpline_def,
        fprod, ← Finset.prod_mul_distrib, Pi.sub_apply, Complex.ofReal_mul]
    rw [hprod, integral_fintype_prod_volume_eq_prod fprod]
    have hfac : ∀ l : Fin n, (∫ t : ℝ, fprod l t) = if k l = 0 then (1 : ℂ) else 0 := fun l ↦ by
      have hint_re : (∫ t : ℝ, fprod l t) =
          ((∫ t : ℝ, biorthogonalSplineLeft1D s t *
            BSpline.cardinalBasis (2 * s + 3) (t - (k l : ℝ)) : ℝ) : ℂ) :=
        integral_ofReal
      rw [hint_re, integral_biorthogonalSplineLeft1D_mul_cardinalBasis]
      split_ifs <;> simp
    simp_rw [hfac]
    by_cases hk : k = 0
    · subst hk; simp
    · obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hk
      have hl₀' : k l₀ ≠ 0 := hl₀
      simp only [hk, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [hl₀'])
  · intro β hβ
    let m : ℕ := 2 * s + 3
    have hpoly1D : ∀ l : Fin n, ∃ P : Polynomial ℝ, P.natDegree ≤ β l ∧
        ∀ t : ℝ, ∑' k : ℤ, (k : ℝ) ^ β l * BSpline.cardinalBasis m (t - (k : ℝ)) = P.eval t :=
      fun l ↦ exists_poly_eq_tsum_pow_mul_cardinalBasis (β l) m (by
        have := Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
        dsimp [m]; omega)
    choose P hPdeg hPeval using hpoly1D
    have hprod_eq : (fun x : Fin n → ℝ ↦ ∑' j : Fin n → ℤ, multiPow j β *
        biorthogonalSplineRight n s (x - fun l ↦ (j l : ℝ))) =
        fun x ↦ ∏ l : Fin n, (((P l).eval (x l) : ℝ) : ℂ) := by
      ext x
      let S : Fin n → Finset ℤ := fun l ↦ BSpline.activeCardinalIndices m (x l)
      have hsupp_prod : ∀ j : Fin n → ℤ, j ∉ Fintype.piFinset S →
          multiPow j β * biorthogonalSplineRight n s (x - fun l ↦ (j l : ℝ)) = 0 := by
        intro j hj
        rw [Fintype.mem_piFinset, not_forall] at hj
        obtain ⟨l₀, hl₀⟩ := hj
        have hzero : BSpline.cardinalBasis (2 * s + 3) (x l₀ - (j l₀ : ℝ)) = 0 := by
          by_contra hne; exact hl₀ (BSpline.mem_activeCardinalIndices_of_ne_zero hne)
        rw [biorthogonalSplineRight_def, tensorCardinalSpline_def,
          Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [hzero]), mul_zero]
      rw [tsum_eq_sum hsupp_prod]
      have hterm_eq : ∀ j : Fin n → ℤ,
          multiPow j β * biorthogonalSplineRight n s (x - fun l ↦ (j l : ℝ)) =
            ∏ l : Fin n, ((j l : ℝ) ^ β l * BSpline.cardinalBasis m (x l - (j l : ℝ)) : ℂ) :=
        fun j ↦ by
          simp only [multiPow_def, biorthogonalSplineRight_def, tensorCardinalSpline_def,
            ← Finset.prod_mul_distrib, Pi.sub_apply]
          exact Finset.prod_congr rfl fun l _ ↦ by push_cast; rfl
      simp_rw [hterm_eq]
      have hprod_sum : (∏ l : Fin n, ∑ k ∈ S l,
          ((k : ℝ) ^ β l * BSpline.cardinalBasis m (x l - (k : ℝ)) : ℂ)) =
          ∑ j ∈ Fintype.piFinset S, ∏ l : Fin n,
            ((j l : ℝ) ^ β l * BSpline.cardinalBasis m (x l - (j l : ℝ)) : ℂ) := by
        have h1 : (∏ l : Fin n, ∑ k ∈ S l,
            ((k : ℝ) ^ β l * BSpline.cardinalBasis m (x l - (k : ℝ)) : ℂ)) =
            ∏ l : Fin n, ∑ k : ↥(S l),
              (((k : ℤ) : ℝ) ^ β l * BSpline.cardinalBasis m (x l - ((k : ℤ) : ℝ)) : ℂ) :=
          Finset.prod_congr rfl fun l _ ↦ (Finset.sum_coe_sort (S l) _).symm
        rw [h1, Fintype.prod_sum]
        exact Finset.sum_bij
          (s := (Finset.univ : Finset ((l : Fin n) → ↥(S l)))) (t := Fintype.piFinset S)
          (f := fun j ↦ ∏ l : Fin n,
            (((j l : ℤ) : ℝ) ^ β l * BSpline.cardinalBasis m (x l - ((j l : ℤ) : ℝ)) : ℂ))
          (g := fun j ↦ ∏ l : Fin n,
            ((j l : ℝ) ^ β l * BSpline.cardinalBasis m (x l - (j l : ℝ)) : ℂ))
          (fun j _ l ↦ (j l : ℤ))
          (fun j _ ↦ Fintype.mem_piFinset.mpr fun l ↦ (j l).2)
          (fun _ _ _ _ h ↦ funext fun l ↦ Subtype.ext (congrFun h l))
          (fun j hj ↦ ⟨fun l ↦ ⟨j l, Fintype.mem_piFinset.mp hj l⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [← hprod_sum]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [← hPeval l (x l)]
      have hts1D : ∑' k : ℤ, ((k : ℝ) ^ β l * BSpline.cardinalBasis m (x l - (k : ℝ)) : ℂ) =
          ∑ k ∈ S l, ((k : ℝ) ^ β l * BSpline.cardinalBasis m (x l - (k : ℝ)) : ℂ) :=
        tsum_eq_sum fun k hk ↦ by
          have hz : BSpline.cardinalBasis m (x l - (k : ℝ)) = 0 := by
            by_contra hne; exact hk (BSpline.mem_activeCardinalIndices_of_ne_zero hne)
          simp [hz]
      rw [← hts1D, Complex.ofReal_tsum]; push_cast; rfl
    rw [hprod_eq]
    suffices h : ∀ T : Finset (Fin n),
        (fun x : Fin n → ℝ ↦ ∏ l ∈ T, (((P l).eval (x l) : ℝ) : ℂ)) ∈
          contPolySubmodule n (∑ l ∈ T, β l) from
      contPolySubmodule_mono hβ (h Finset.univ)
    intro T; classical induction T using Finset.induction_on with
    | empty => simpa using const_mem_contPolySubmodule (1 : ℂ)
    | @insert l T hl ih =>
      simp_rw [Finset.prod_insert hl, Finset.sum_insert hl]
      exact mul_mem_contPolySubmodule le_rfl
        (polynomial_eval_comp_mem_contPolySubmodule (hPdeg l) l) ih

/-- Existence of a compactly supported `C^{s+1}` biorthogonal Strang--Fix spline pair
`(Φ, χ)` on `ℝ^n` for every dimension `n` and moment order `s`. -/
theorem exists_isBiorthogonalSplinePair (n s : ℕ) :
    ∃ Φ χ : (Fin n → ℝ) → ℂ, IsBiorthogonalSplinePair n s Φ χ :=
  ⟨biorthogonalSplineLeft n s, biorthogonalSplineRight n s,
    isBiorthogonalSplinePair_biorthogonalSpline n s⟩

/-- Global continuity of the dual biorthogonal spline kernel `biorthogonalSplineLeft n s`. -/
@[fun_prop] theorem continuous_biorthogonalSplineLeft (n s : ℕ) :
    Continuous (biorthogonalSplineLeft n s) :=
  (isBiorthogonalSplinePair_biorthogonalSpline n s).testFun_left.1.continuous

/-- Global continuity of the primal biorthogonal spline kernel `biorthogonalSplineRight n s`. -/
@[fun_prop] theorem continuous_biorthogonalSplineRight (n s : ℕ) :
    Continuous (biorthogonalSplineRight n s) :=
  (isBiorthogonalSplinePair_biorthogonalSpline n s).testFun_right.1.continuous

/-- Almost-everywhere strong measurability of `biorthogonalSplineLeft n s` with respect to
Lebesgue measure. -/
@[fun_prop] theorem aestronglyMeasurable_biorthogonalSplineLeft (n s : ℕ) :
    AEStronglyMeasurable (biorthogonalSplineLeft n s) volume :=
  (continuous_biorthogonalSplineLeft n s).aestronglyMeasurable

/-- Almost-everywhere strong measurability of `biorthogonalSplineRight n s` with respect to
Lebesgue measure. -/
@[fun_prop] theorem aestronglyMeasurable_biorthogonalSplineRight (n s : ℕ) :
    AEStronglyMeasurable (biorthogonalSplineRight n s) volume :=
  (continuous_biorthogonalSplineRight n s).aestronglyMeasurable

example :
    IsBiorthogonalSplinePair 1 0 (biorthogonalSplineLeft 1 0) (biorthogonalSplineRight 1 0) :=
  isBiorthogonalSplinePair_biorthogonalSpline 1 0

end BiorthogonalSplinePair

end PaperLib.BozaCarroDiscreteHardy
