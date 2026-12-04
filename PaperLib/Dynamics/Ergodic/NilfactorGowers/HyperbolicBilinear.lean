/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Algebra.Polynomial.Basic

import PaperLib.Dynamics.NilfactorGowers.BilinearWeyl

/-!
# Dyadic Hyperbolic Bilinear Polynomial Exponential Sum Bounds

Establishes a decoupled dyadic hyperbolic bilinear polynomial exponential sum bound
(`PaperLib.Dynamics.NilfactorGowers.exists_dyadic_hyperbolic_bilinear_bound`) over hyperbolic
regions `{(m, r) | M ≤ m < M' ∧ R_lo < r ≤ N / m}`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

The outer weight `a : ℕ → ℂ` is measured solely via its `ℓ^2` norm on `Finset.Ico M M'`, while
the inner weight `b : ℕ → ℂ` is bounded by an arbitrary uniform majorant `B_b ≥ 0` on
`Finset.Ioc R_lo (N / M)`. Subdividing `[M, M')` into short sub-blocks of width `⌊M / S_sub⌋`
reduces each sub-block to a narrow hyperbolic boundary strip plus a rectangle to which
`MeasureTheory.WeylPrimeArcs.exists_bilinear_rect_poly_bound` applies without `N^ε` losses.

## Main results

* `PaperLib.Dynamics.NilfactorGowers.exists_dyadic_hyperbolic_bilinear_bound`: uniform
  dyadic hyperbolic bilinear bound for real polynomials of degree at most `d ≥ 2`.

## References

* J. Bourgain, *Pointwise ergodic theorems for arithmetic sets*, Publ. Math. IHÉS **69** (1989),
  5–45, doi:10.1007/bf02698838.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, Amer. Math. Soc. Colloq. Publ. **53**,
  Amer. Math. Soc., Providence, RI, 2004, doi:10.1090/coll/053.
* M. Mirek, E. M. Stein, and B. Trojan, *ℓ^p(ℤ^d)-estimates for discrete operators of Radon type:
  Variational estimates*, Invent. Math. **209** (2017), 665–748, doi:10.1007/s00222-017-0718-4.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Stud. Adv. Math. **97**, Cambridge Univ. Press, 2007, doi:10.1017/cbo9780511618314.
* R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge Tracts in Math. **125**,
  Cambridge Univ. Press, 1997, doi:10.1017/cbo9780511470929.
-/

public section

open scoped Polynomial
open Finset BigOperators

namespace PaperLib.Dynamics.NilfactorGowers

section HyperbolicBilinear

/-- Uniform saving factor entering the dyadic hyperbolic bilinear bound. -/
private noncomputable def hypUniformFactor (d N M S_sub q : ℕ) : ℝ :=
  4 * (S_sub : ℝ) * (M : ℝ) / (N : ℝ) + 2 * (S_sub : ℝ) / (M : ℝ) +
    6 * (S_sub : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) +
    6 * (S_sub : ℝ) * (2 * (S_sub : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) +
    (6 * (S_sub : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
      ((N : ℝ) / (8 * (S_sub : ℝ) ^ 2)) ^ ((d : ℝ) / 2)

private lemma hypUniformFactor_nonneg (d N M S_sub q : ℕ) :
    0 ≤ hypUniformFactor d N M S_sub q := by
  unfold hypUniformFactor
  positivity

private lemma sum_Ico_chunks {α : Type*} [AddCommMonoid α] (f : ℕ → α) (M step : ℕ) :
    ∀ k : ℕ, ∑ m ∈ Ico M (M + k * step), f m =
      ∑ s ∈ range k, ∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), f m
  | 0 => by simp only [zero_mul, add_zero, Ico_self, sum_empty, range_zero]
  | k + 1 => by
      rw [Finset.sum_range_succ, ← sum_Ico_chunks f M step k]
      have h1 : M + (k + 1) * step = M + k * step + step := by ring
      rw [h1, Finset.sum_Ico_consecutive (f := f) (by omega) (by omega)]

/-- Tail sub-block bound for a hyperbolic bilinear sum over `Ico M₀ M'` of width `≤ M / S_sub`. -/
private lemma dyadic_tail_bound {N M M₀ M' R_lo S_sub : ℕ} (hM : 1 ≤ M) (hS : 1 ≤ S_sub)
    (hM₀ : M ≤ M₀) (hlen : ((M' - M₀ : ℕ) : ℝ) ≤ (M : ℝ) / (S_sub : ℝ))
    {a b : ℕ → ℂ} {B_b : ℝ} (hBb : 0 ≤ B_b)
    (hb : ∀ r ∈ Finset.Ioc R_lo (N / M), ‖b r‖ ≤ B_b)
    {P : ℝ[X]} :
    ‖∑ m ∈ Ico M₀ M', a m * ∑ r ∈ Ioc R_lo (N / m), b r *
        CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ≤
      (∑ m ∈ Ico M₀ M', ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) * B_b *
        ((N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ)) := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hSp : (0 : ℝ) < S_sub := Nat.cast_pos.mpr hS
  have h1 : ‖∑ m ∈ Ico M₀ M', a m * ∑ r ∈ Ioc R_lo (N / m), b r *
        CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ≤
      ((N : ℝ) / (M : ℝ) * B_b) * ∑ m ∈ Ico M₀ M', ‖a m‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    obtain ⟨hm_ge, _⟩ := mem_Ico.mp hm
    have hinner_le : ‖∑ r ∈ Ioc R_lo (N / m), b r *
        CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ≤ (N : ℝ) / (M : ℝ) * B_b := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ r ∈ Ioc R_lo (N / m),
          ‖b r * CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ≤ B_b := fun r hr ↦ by
        obtain ⟨hr_lo, hr_hi⟩ := mem_Ioc.mp hr
        rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
        have hr_le : r ≤ N / M := hr_hi.trans (Nat.div_le_div_left (by omega : M ≤ m) hM)
        exact hb r (mem_Ioc.mpr ⟨hr_lo, hr_le⟩)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
      have hle : N / m - R_lo ≤ N / M :=
        (Nat.sub_le _ _).trans (Nat.div_le_div_left (by omega : M ≤ m) hM)
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hle).trans Nat.cast_div_le) hBb
    rw [norm_mul]
    calc ‖a m‖ * ‖∑ r ∈ Ioc R_lo (N / m), b r *
            CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖
        ≤ ‖a m‖ * ((N : ℝ) / (M : ℝ) * B_b) :=
          mul_le_mul_of_nonneg_left hinner_le (norm_nonneg _)
      _ = ((N : ℝ) / (M : ℝ) * B_b) * ‖a m‖ := by ring
  set A_tail : ℝ := (∑ m ∈ Ico M₀ M', ‖a m‖ ^ 2) ^ (1 / 2 : ℝ)
  have hA_nn : 0 ≤ A_tail := Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have ha_sum : ∑ m ∈ Ico M₀ M', ‖a m‖ ≤
      ((M : ℝ) ^ (1 / 2 : ℝ) / (S_sub : ℝ) ^ (1 / 2 : ℝ)) * A_tail := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Ico M₀ M')
      (fun _ ↦ (1 : ℝ)) (fun m ↦ ‖a m‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico] at hcs
    have hsum_nn : 0 ≤ ∑ m ∈ Ico M₀ M', ‖a m‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hsq_sum : ∑ m ∈ Ico M₀ M', ‖a m‖ ^ 2 = A_tail ^ 2 := by
      have hnn : 0 ≤ ∑ m ∈ Ico M₀ M', ‖a m‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      dsimp [A_tail]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
      norm_num
    have hrhs_sq : (((M : ℝ) ^ (1 / 2 : ℝ) / (S_sub : ℝ) ^ (1 / 2 : ℝ)) * A_tail) ^ 2 =
        ((M : ℝ) / (S_sub : ℝ)) * ∑ m ∈ Ico M₀ M', ‖a m‖ ^ 2 := by
      have hM2 : ((M : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (M : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hMp.le]; norm_num
      have hS2 : ((S_sub : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (S_sub : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hSp.le]; norm_num
      rw [hsq_sum, mul_pow, div_pow, hM2, hS2]
    have hle_sq : (∑ m ∈ Ico M₀ M', ‖a m‖) ^ 2 ≤
        (((M : ℝ) ^ (1 / 2 : ℝ) / (S_sub : ℝ) ^ (1 / 2 : ℝ)) * A_tail) ^ 2 := by
      rw [hrhs_sq]
      exact hcs.trans (mul_le_mul_of_nonneg_right hlen (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hrhs_nn : 0 ≤ ((M : ℝ) ^ (1 / 2 : ℝ) / (S_sub : ℝ) ^ (1 / 2 : ℝ)) * A_tail := by
      positivity
    nlinarith
  calc ‖∑ m ∈ Ico M₀ M', a m * ∑ r ∈ Ioc R_lo (N / m), b r *
          CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖
      ≤ ((N : ℝ) / (M : ℝ) * B_b) * ∑ m ∈ Ico M₀ M', ‖a m‖ := h1
    _ ≤ ((N : ℝ) / (M : ℝ) * B_b) *
          (((M : ℝ) ^ (1 / 2 : ℝ) / (S_sub : ℝ) ^ (1 / 2 : ℝ)) * A_tail) :=
        mul_le_mul_of_nonneg_left ha_sum (by positivity)
    _ = A_tail * B_b * ((N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ)) := by
        rw [Real.mul_rpow hMp.le hSp.le]
        have hM2 : ((M : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (M : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hMp.le]; norm_num
        have hM12 : (M : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
        have hS12 : (S_sub : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
        field_simp
        rw [hM2]
        ring

/-- Single full sub-block bound `Ico M₁ (M₁ + step)` via `exists_bilinear_rect_poly_bound`
plus boundary-strip trivial estimate. -/
private lemma dyadic_subblock_bound {d N M M₁ step R_lo S_sub q : ℕ}
    (hM : 1 ≤ M) (hS : 1 ≤ S_sub) (hstep : 1 ≤ step)
    (hM₁_ge : M ≤ M₁) (h4M : 4 * M ≤ N)
    (hstepR_le : (step : ℝ) ≤ (M : ℝ) / (S_sub : ℝ))
    (hstepR_ge : (M : ℝ) / (2 * (S_sub : ℝ)) ≤ (step : ℝ))
    {C_bi K_bi : ℝ} (hC_bi : 0 < C_bi) (hK_bi : 0 < K_bi)
    (hbi : ∀ (M₁ M₀ L₁ L₀ L_hi : ℕ), 1 ≤ M₀ → 1 ≤ L₀ → 1 ≤ L₁ → L₁ + L₀ ≤ L_hi →
      ∀ (a b : ℕ → ℂ) (P : ℝ[X]), P.natDegree ≤ d →
        ∀ (p : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime p.natAbs q →
          |P.coeff d - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
          ‖∑ m ∈ Ico M₁ (M₁ + M₀), a m *
              ∑ r ∈ Ico L₁ (L₁ + L₀), b r *
                CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ≤
            C_bi * (∑ m ∈ Ico M₁ (M₁ + M₀), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) *
              (∑ r ∈ Ico L₁ (L₁ + L₀), ‖b r‖ ^ 2) ^ (1 / 2 : ℝ) *
              ((M₀ : ℝ) * (L₀ : ℝ)) ^ (1 / 2 : ℝ) *
              (1 + Real.log ((M₀ + L_hi + q + 2 : ℕ) : ℝ)) ^ K_bi *
              (1 / (L₀ : ℝ) + 1 / (M₀ : ℝ) +
                (L_hi : ℝ) / (L₀ : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) +
                (L_hi : ℝ) / (L₀ : ℝ) / (M₀ : ℝ) ^ (1 / 2 : ℝ) +
                ((L_hi : ℝ) / (L₀ : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
                  ((M₀ : ℝ) * (L₀ : ℝ)) ^ ((d : ℝ) / 2)) ^ (1 / (2 : ℝ) ^ (2 * d - 2)))
    {a b : ℕ → ℂ} {B_b : ℝ} (hBb : 0 ≤ B_b)
    (hb : ∀ r ∈ Finset.Ioc R_lo (N / M), ‖b r‖ ≤ B_b)
    {P : ℝ[X]} (hP : P.natDegree ≤ d)
    {p : ℤ} (hq : 1 ≤ q) (hcop : Nat.Coprime p.natAbs q)
    (hap : |P.coeff d - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ m ∈ Ico M₁ (M₁ + step), a m * ∑ r ∈ Ioc R_lo (N / m), b r *
        CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ≤
      ((4 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) + 1) * B_b) *
        (∑ m ∈ Ico M₁ (M₁ + step), ‖a m‖) +
      C_bi * (∑ m ∈ Ico M₁ (M₁ + step), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) *
        ((N : ℝ) / ((M : ℝ) ^ (1 / 2 : ℝ) * (S_sub : ℝ) ^ (1 / 2 : ℝ)) * B_b) *
        (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi *
        (hypUniformFactor d N M S_sub q) ^ (1 / (2 : ℝ) ^ (2 * d - 2)) := by
  set δ : ℝ := 1 / (2 : ℝ) ^ (2 * d - 2)
  set B_unif : ℝ := hypUniformFactor d N M S_sub q
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hSp : (0 : ℝ) < S_sub := Nat.cast_pos.mpr hS
  have hM₁p : (0 : ℝ) < M₁ := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hB_nn : 0 ≤ B_unif := hypUniformFactor_nonneg d N M S_sub q
  have hlog_nn : 0 ≤ 1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ) := by
    linarith [Real.log_natCast_nonneg (2 * N + q + 4)]
  have hnn_second : 0 ≤ C_bi * (∑ m ∈ Ico M₁ (M₁ + step), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) *
      ((N : ℝ) / ((M : ℝ) ^ (1 / 2 : ℝ) * (S_sub : ℝ) ^ (1 / 2 : ℝ)) * B_b) *
      (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi * B_unif ^ δ := by
    have h1 : 0 ≤ (∑ m ∈ Ico M₁ (M₁ + step), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
    have h2 : 0 ≤ (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi :=
      Real.rpow_nonneg hlog_nn _
    have h3 : 0 ≤ B_unif ^ δ := Real.rpow_nonneg hB_nn _
    have h4 : 0 ≤ (N : ℝ) / ((M : ℝ) ^ (1 / 2 : ℝ) * (S_sub : ℝ) ^ (1 / 2 : ℝ)) * B_b := by
      positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_bi.le h1) h4) h2) h3
  by_cases hR_empty : N / M₁ ≤ R_lo
  · have hzero : ∑ m ∈ Ico M₁ (M₁ + step), a m * ∑ r ∈ Ioc R_lo (N / m), b r *
        CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      obtain ⟨hm_ge, _⟩ := mem_Ico.mp hm
      have hdiv : N / m ≤ R_lo := (Nat.div_le_div_left hm_ge (by omega : 0 < M₁)).trans hR_empty
      rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, mul_zero]
    rw [hzero, norm_zero]
    have hnn_first : 0 ≤ ((4 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) + 1) * B_b) *
        ∑ m ∈ Ico M₁ (M₁ + step), ‖a m‖ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    exact add_nonneg hnn_first hnn_second
  · push Not at hR_empty
    set R_hi : ℕ := N / (M₁ + step)
    set R_cut : ℕ := max R_lo R_hi
    have hRcut_le_NM₁ : R_cut ≤ N / M₁ :=
      max_le (by omega) (Nat.div_le_div_left (Nat.le_add_right M₁ step) (by omega))
    have hRcut_le_NM : R_cut ≤ N / M := hRcut_le_NM₁.trans (Nat.div_le_div_left hM₁_ge hM)
    have hsum_split : (∑ m ∈ Ico M₁ (M₁ + step), a m * ∑ r ∈ Ioc R_lo (N / m), b r *
          CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))) =
        (∑ m ∈ Ico M₁ (M₁ + step), a m * ∑ r ∈ Ioc R_lo R_cut, b r *
          CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))) +
        (∑ m ∈ Ico M₁ (M₁ + step), a m * ∑ r ∈ Ioc R_cut (N / m), b r *
          CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      obtain ⟨_, hm_lt⟩ := mem_Ico.mp hm
      have hRhi_le : R_hi ≤ N / m := Nat.div_le_div_left hm_lt.le (by omega)
      rw [← mul_add]; congr 1
      by_cases hNm : R_lo ≤ N / m
      · have hdisj : Disjoint (Ioc R_lo R_cut) (Ioc R_cut (N / m)) := by
          rw [Finset.disjoint_left]; intro r h1 h2
          obtain ⟨h1_lo, h1_hi⟩ := mem_Ioc.mp h1
          obtain ⟨h2_lo, _⟩ := mem_Ioc.mp h2
          omega
        have hun : Ioc R_lo (N / m) = Ioc R_lo R_cut ∪ Ioc R_cut (N / m) := by
          have : R_cut ≤ N / m := max_le hNm hRhi_le
          ext r; simp only [mem_Ioc, mem_union]; omega
        rw [hun, Finset.sum_union hdisj]
      · have hRcut_eq : R_cut = R_lo := max_eq_left (by omega)
        rw [hRcut_eq, Finset.Ioc_eq_empty (by omega), Finset.Ioc_eq_empty (by omega),
          Finset.sum_empty, add_zero]
    -- Boundary strip bound
    have hstrip_bound : ‖∑ m ∈ Ico M₁ (M₁ + step), a m * ∑ r ∈ Ioc R_cut (N / m), b r *
          CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ≤
        ((2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) + 1) * B_b) *
          ∑ m ∈ Ico M₁ (M₁ + step), ‖a m‖ := by
      have hstrip_card : ∀ m ∈ Ico M₁ (M₁ + step),
          (#(Ioc R_cut (N / m)) : ℝ) ≤ 2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) + 1 := by
        intro m hm
        obtain ⟨hm_ge, _⟩ := mem_Ico.mp hm
        rw [Nat.card_Ioc]
        have h1 : N / m - R_cut ≤ N / M₁ - R_hi :=
          tsub_le_tsub (Nat.div_le_div_left hm_ge (by omega)) (le_max_right _ _)
        have hdiv_hi : (N : ℝ) / ((M₁ + step : ℕ) : ℝ) - 1 ≤ (R_hi : ℝ) := by
          have hlt := Nat.lt_div_mul_add (a := N) (by omega : 0 < M₁ + step)
          have hltR : (N : ℝ) < (R_hi : ℝ) * ((M₁ + step : ℕ) : ℝ) + ((M₁ + step : ℕ) : ℝ) := by
            exact_mod_cast hlt
          rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
        have hdiv_lo : ((N / M₁ : ℕ) : ℝ) ≤ (N : ℝ) / (M₁ : ℝ) := Nat.cast_div_le
        have hdiff_le : ((N / M₁ - R_hi : ℕ) : ℝ) ≤
            (N : ℝ) / (M₁ : ℝ) - (N : ℝ) / ((M₁ + step : ℕ) : ℝ) + 1 := by
          have hge : R_hi ≤ N / M₁ := Nat.div_le_div_left (Nat.le_add_right M₁ step) (by omega)
          rw [Nat.cast_sub hge]; linarith
        have hfrac : (N : ℝ) / (M₁ : ℝ) - (N : ℝ) / ((M₁ + step : ℕ) : ℝ) ≤
            2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) := by
          have hpos2 : (0 : ℝ) < ((M₁ + step : ℕ) : ℝ) := by positivity
          have heq : (N : ℝ) / (M₁ : ℝ) - (N : ℝ) / ((M₁ + step : ℕ) : ℝ) =
              (N : ℝ) * (step : ℝ) / ((M₁ : ℝ) * ((M₁ + step : ℕ) : ℝ)) := by
            push_cast; field_simp; ring
          rw [heq]
          have hden : (M : ℝ) * (M : ℝ) ≤ (M₁ : ℝ) * ((M₁ + step : ℕ) : ℝ) :=
            mul_le_mul (by exact_mod_cast hM₁_ge)
              (by exact_mod_cast (by omega : M ≤ M₁ + step)) hMp.le (by positivity)
          calc (N : ℝ) * (step : ℝ) / ((M₁ : ℝ) * ((M₁ + step : ℕ) : ℝ))
              ≤ (N : ℝ) * ((M : ℝ) / (S_sub : ℝ)) / ((M : ℝ) * (M : ℝ)) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_left hstepR_le hNp.le) (by positivity) hden
            _ = (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) := by field_simp
            _ ≤ 2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) := by
                rw [mul_div_assoc]
                linarith [show 0 ≤ (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) by positivity]
        exact ((Nat.cast_le.mpr h1).trans hdiff_le).trans (by linarith)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      obtain ⟨hm_ge, hm_lt⟩ := mem_Ico.mp hm
      rw [norm_mul]
      have hinner : ‖∑ r ∈ Ioc R_cut (N / m), b r *
          CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ≤
          (2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) + 1) * B_b := by
        refine (norm_sum_le _ _).trans ?_
        have ht : ∀ r ∈ Ioc R_cut (N / m),
            ‖b r * CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ≤ B_b := fun r hr ↦ by
          obtain ⟨hr_lo, hr_hi⟩ := mem_Ioc.mp hr
          rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
          have hR_lo_lt : R_lo < r := lt_of_le_of_lt (le_max_left R_lo R_hi) hr_lo
          have hr_NM : r ≤ N / M := hr_hi.trans (Nat.div_le_div_left (by omega : M ≤ m) hM)
          exact hb r (mem_Ioc.mpr ⟨hR_lo_lt, hr_NM⟩)
        refine (Finset.sum_le_sum ht).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (hstrip_card m (mem_Ico.mpr ⟨hm_ge, hm_lt⟩)) hBb
      calc ‖a m‖ * ‖∑ r ∈ Ioc R_cut (N / m), b r *
              CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖
          ≤ ‖a m‖ * ((2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) + 1) * B_b) :=
            mul_le_mul_of_nonneg_left hinner (norm_nonneg _)
        _ = (2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) + 1) * B_b * ‖a m‖ := by ring
    -- Rectangle bound: case split on L₀ small vs large
    set L₁ : ℕ := R_lo + 1
    set L₀ : ℕ := R_cut - R_lo
    have hIoc_eq : Ioc R_lo R_cut = Ico L₁ (L₁ + L₀) := by
      ext r; simp only [mem_Ioc, mem_Ico, L₁, L₀]; omega
    by_cases hL₀_small : (L₀ : ℝ) ≤ 2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ))
    · have hrect_triv : ‖∑ m ∈ Ico M₁ (M₁ + step), a m * ∑ r ∈ Ioc R_lo R_cut, b r *
            CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ≤
          (2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) * B_b) *
            ∑ m ∈ Ico M₁ (M₁ + step), ‖a m‖ := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
        rw [norm_mul]
        have hinner : ‖∑ r ∈ Ioc R_lo R_cut, b r *
            CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ≤
            2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) * B_b := by
          refine (norm_sum_le _ _).trans ?_
          have ht : ∀ r ∈ Ioc R_lo R_cut,
              ‖b r * CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ≤ B_b := fun r hr ↦ by
            obtain ⟨hr_lo, hr_hi⟩ := mem_Ioc.mp hr
            rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
            exact hb r (mem_Ioc.mpr ⟨hr_lo, hr_hi.trans hRcut_le_NM⟩)
          refine (Finset.sum_le_sum ht).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
          exact mul_le_mul_of_nonneg_right hL₀_small hBb
        calc ‖a m‖ * ‖∑ r ∈ Ioc R_lo R_cut, b r *
                CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖
            ≤ ‖a m‖ * (2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) * B_b) :=
              mul_le_mul_of_nonneg_left hinner (norm_nonneg _)
          _ = 2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) * B_b * ‖a m‖ := by ring
      rw [hsum_split]
      have htri := norm_add_le
        (∑ m ∈ Ico M₁ (M₁ + step), a m * ∑ r ∈ Ioc R_lo R_cut, b r *
          CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ))))
        (∑ m ∈ Ico M₁ (M₁ + step), a m * ∑ r ∈ Ioc R_cut (N / m), b r *
          CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ))))
      have heq_sum : (2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) * B_b) *
          ∑ m ∈ Ico M₁ (M₁ + step), ‖a m‖ +
          ((2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) + 1) * B_b) *
          ∑ m ∈ Ico M₁ (M₁ + step), ‖a m‖ =
          ((4 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) + 1) * B_b) *
          ∑ m ∈ Ico M₁ (M₁ + step), ‖a m‖ := by ring
      linarith
    · push Not at hL₀_small
      have hL₀_pos : 1 ≤ L₀ := Nat.cast_pos.mp (lt_trans (by positivity) hL₀_small)
      have hL₀_ge : (N : ℝ) / (4 * (M : ℝ) * (S_sub : ℝ)) ≤ (L₀ : ℝ) := by
        have h1 : (N : ℝ) / (4 * (M : ℝ) * (S_sub : ℝ)) ≤
            2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) := by
          have hnn : 0 ≤ (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) := by positivity
          have e1 : (N : ℝ) / (4 * (M : ℝ) * (S_sub : ℝ)) =
              (1 / 4 : ℝ) * ((N : ℝ) / ((M : ℝ) * (S_sub : ℝ))) := by ring
          have e2 : 2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) =
              2 * ((N : ℝ) / ((M : ℝ) * (S_sub : ℝ))) := by ring
          rw [e1, e2]; linarith
        exact h1.trans hL₀_small.le
      set L_hi : ℕ := N / M₁ + 1
      have hL₁L₀_le : L₁ + L₀ ≤ L_hi := by dsimp [L₁, L₀, L_hi]; omega
      have hLhi_le : (L_hi : ℝ) ≤ 2 * (N : ℝ) / (M : ℝ) := by
        have h1 : N / M₁ ≤ N / M := Nat.div_le_div_left hM₁_ge hM
        have h2 : (1 : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
          rw [one_le_div hMp]; exact_mod_cast (by omega : M ≤ N)
        have h3 : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := Nat.cast_div_le
        have h4 : (L_hi : ℝ) ≤ ((N / M : ℕ) : ℝ) + 1 := by
          dsimp [L_hi]; exact_mod_cast (by omega : N / M₁ + 1 ≤ N / M + 1)
        have h2eq : 2 * (N : ℝ) / (M : ℝ) = (N : ℝ) / (M : ℝ) + (N : ℝ) / (M : ℝ) := by ring
        linarith
      have hL₀_le : (L₀ : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
        have h1 : L₀ ≤ N / M := (Nat.sub_le _ _).trans hRcut_le_NM
        exact (Nat.cast_le.mpr h1).trans Nat.cast_div_le
      have hrect_bi := hbi M₁ step L₁ L₀ L_hi hstep hL₀_pos (by omega) hL₁L₀_le
        a b P hP p q hq hcop hap
      have hb2 : (∑ r ∈ Ico L₁ (L₁ + L₀), ‖b r‖ ^ 2) ^ (1 / 2 : ℝ) ≤
          (L₀ : ℝ) ^ (1 / 2 : ℝ) * B_b := by
        have hsq : ∑ r ∈ Ico L₁ (L₁ + L₀), ‖b r‖ ^ 2 ≤ (L₀ : ℝ) * B_b ^ 2 := by
          have ht : ∀ r ∈ Ico L₁ (L₁ + L₀), ‖b r‖ ^ 2 ≤ B_b ^ 2 := fun r hr ↦ by
            rw [← hIoc_eq] at hr
            obtain ⟨hr_lo, hr_hi⟩ := mem_Ioc.mp hr
            exact pow_le_pow_left₀ (norm_nonneg _)
              (hb r (mem_Ioc.mpr ⟨hr_lo, hr_hi.trans hRcut_le_NM⟩)) 2
          refine (Finset.sum_le_sum ht).trans ?_
          rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
        calc (∑ r ∈ Ico L₁ (L₁ + L₀), ‖b r‖ ^ 2) ^ (1 / 2 : ℝ)
            ≤ ((L₀ : ℝ) * B_b ^ 2) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq (by norm_num)
          _ = (L₀ : ℝ) ^ (1 / 2 : ℝ) * (B_b ^ 2) ^ (1 / 2 : ℝ) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = (L₀ : ℝ) ^ (1 / 2 : ℝ) * B_b := by
              rw [← Real.rpow_natCast B_b 2, ← Real.rpow_mul hBb]; norm_num
      have hML_fac : ((L₀ : ℝ) ^ (1 / 2 : ℝ) * B_b) * ((step : ℝ) * (L₀ : ℝ)) ^ (1 / 2 : ℝ) ≤
          (N : ℝ) / ((M : ℝ) ^ (1 / 2 : ℝ) * (S_sub : ℝ) ^ (1 / 2 : ℝ)) * B_b := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        have hL0_comb : (L₀ : ℝ) ^ (1 / 2 : ℝ) * (L₀ : ℝ) ^ (1 / 2 : ℝ) = (L₀ : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        have hstep_half : (step : ℝ) ^ (1 / 2 : ℝ) ≤
            (M : ℝ) ^ (1 / 2 : ℝ) / (S_sub : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.div_rpow hMp.le hSp.le]
          exact Real.rpow_le_rpow (by positivity) hstepR_le (by norm_num)
        have hM_comb : (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) = (M : ℝ) := by
          rw [← Real.rpow_add hMp]; norm_num
        calc ((L₀ : ℝ) ^ (1 / 2 : ℝ) * B_b) * ((step : ℝ) ^ (1 / 2 : ℝ) * (L₀ : ℝ) ^ (1 / 2 : ℝ))
            = (step : ℝ) ^ (1 / 2 : ℝ) *
                ((L₀ : ℝ) ^ (1 / 2 : ℝ) * (L₀ : ℝ) ^ (1 / 2 : ℝ)) * B_b := by ring
          _ = (step : ℝ) ^ (1 / 2 : ℝ) * (L₀ : ℝ) * B_b := by rw [hL0_comb]
          _ ≤ ((M : ℝ) ^ (1 / 2 : ℝ) / (S_sub : ℝ) ^ (1 / 2 : ℝ)) * ((N : ℝ) / (M : ℝ)) * B_b := by
              gcongr
          _ = (N : ℝ) / ((M : ℝ) ^ (1 / 2 : ℝ) * (S_sub : ℝ) ^ (1 / 2 : ℝ)) * B_b := by
              have hM12 : (M : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
              have hS12 : (S_sub : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
              field_simp; rw [sq, hM_comb]
      have hlog_le : (1 + Real.log ((step + L_hi + q + 2 : ℕ) : ℝ)) ^ K_bi ≤
          (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi := by
        have hstep_le_M : step ≤ M := by
          have hS1 : (1 : ℝ) ≤ (S_sub : ℝ) := by exact_mod_cast hS
          have hstep_le_M_R : (step : ℝ) ≤ (M : ℝ) :=
            hstepR_le.trans (div_le_self hMp.le hS1)
          exact_mod_cast hstep_le_M_R
        have hle : step + L_hi + q + 2 ≤ 2 * N + q + 4 := by
          have h1 : N / M₁ ≤ N := Nat.div_le_self N M₁
          dsimp [L_hi]; omega
        have h1 : 1 + Real.log ((step + L_hi + q + 2 : ℕ) : ℝ) ≤
            1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ) := by gcongr
        exact Real.rpow_le_rpow (by linarith [Real.log_natCast_nonneg (step + L_hi + q + 2)])
          h1 hK_bi.le
      have hB_le : (1 / (L₀ : ℝ) + 1 / (step : ℝ) +
          (L_hi : ℝ) / (L₀ : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) +
          (L_hi : ℝ) / (L₀ : ℝ) / (step : ℝ) ^ (1 / 2 : ℝ) +
          ((L_hi : ℝ) / (L₀ : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
            ((step : ℝ) * (L₀ : ℝ)) ^ ((d : ℝ) / 2)) ≤ B_unif := by
        have hL₀p : (0 : ℝ) < L₀ := Nat.cast_pos.mpr hL₀_pos
        have hstep_p : (0 : ℝ) < step := Nat.cast_pos.mpr hstep
        have hrat : (L_hi : ℝ) / (L₀ : ℝ) ≤ 6 * (S_sub : ℝ) := by
          rw [div_le_iff₀ hL₀p]
          have h1 : 2 * (N : ℝ) / (M : ℝ) ≤ 6 * (S_sub : ℝ) * (L₀ : ℝ) := by
            have h2 := mul_le_mul_of_nonneg_left hL₀_small.le
              (by positivity : (0 : ℝ) ≤ 6 * (S_sub : ℝ))
            have heq : 6 * (S_sub : ℝ) * (2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ))) =
                12 * (N : ℝ) / (M : ℝ) := by field_simp; ring
            rw [heq] at h2
            have h212 : 2 * (N : ℝ) / (M : ℝ) ≤ 12 * (N : ℝ) / (M : ℝ) := by gcongr; norm_num
            linarith
          exact hLhi_le.trans h1
        have ht1 : 1 / (L₀ : ℝ) ≤ 4 * (S_sub : ℝ) * (M : ℝ) / (N : ℝ) := by
          rw [one_div, inv_le_iff_one_le_mul₀ hL₀p]
          have h1 := mul_le_mul_of_nonneg_left hL₀_ge
            (by positivity : (0 : ℝ) ≤ 4 * (S_sub : ℝ) * (M : ℝ) / (N : ℝ))
          have heq : 4 * (S_sub : ℝ) * (M : ℝ) / (N : ℝ) *
              ((N : ℝ) / (4 * (M : ℝ) * (S_sub : ℝ))) = 1 := by field_simp
          linarith
        have ht2 : 1 / (step : ℝ) ≤ 2 * (S_sub : ℝ) / (M : ℝ) := by
          rw [one_div, inv_le_iff_one_le_mul₀ hstep_p]
          have h1 := mul_le_mul_of_nonneg_left hstepR_ge
            (by positivity : (0 : ℝ) ≤ 2 * (S_sub : ℝ) / (M : ℝ))
          have heq : 2 * (S_sub : ℝ) / (M : ℝ) * ((M : ℝ) / (2 * (S_sub : ℝ))) = 1 := by field_simp
          linarith
        have ht3 : (L_hi : ℝ) / (L₀ : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) ≤
            6 * (S_sub : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) := by gcongr
        have ht4 : (L_hi : ℝ) / (L₀ : ℝ) / (step : ℝ) ^ (1 / 2 : ℝ) ≤
            6 * (S_sub : ℝ) * (2 * (S_sub : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) := by
          have h1 : 1 / (step : ℝ) ^ (1 / 2 : ℝ) ≤ (2 * (S_sub : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [one_div, ← Real.inv_rpow hstep_p.le]
            exact Real.rpow_le_rpow (by positivity) (by rw [← one_div]; exact ht2) (by norm_num)
          calc (L_hi : ℝ) / (L₀ : ℝ) / (step : ℝ) ^ (1 / 2 : ℝ)
              = ((L_hi : ℝ) / (L₀ : ℝ)) * (1 / (step : ℝ) ^ (1 / 2 : ℝ)) := by ring
            _ ≤ (6 * (S_sub : ℝ)) * (2 * (S_sub : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) :=
                mul_le_mul hrat h1 (by positivity) (by positivity)
        have hprod_ge : (N : ℝ) / (8 * (S_sub : ℝ) ^ 2) ≤ (step : ℝ) * (L₀ : ℝ) := by
          calc (N : ℝ) / (8 * (S_sub : ℝ) ^ 2)
              = ((M : ℝ) / (2 * (S_sub : ℝ))) * ((N : ℝ) / (4 * (M : ℝ) * (S_sub : ℝ))) := by
                field_simp; ring
            _ ≤ (step : ℝ) * (L₀ : ℝ) :=
                mul_le_mul hstepR_ge hL₀_ge (by positivity) (by positivity)
        have ht5 : ((L_hi : ℝ) / (L₀ : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
              ((step : ℝ) * (L₀ : ℝ)) ^ ((d : ℝ) / 2) ≤
            (6 * (S_sub : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
              ((N : ℝ) / (8 * (S_sub : ℝ) ^ 2)) ^ ((d : ℝ) / 2) := by
          have hnum_le' : ((L_hi : ℝ) / (L₀ : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) ≤
              (6 * (S_sub : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by gcongr
          have hden_ge' : ((N : ℝ) / (8 * (S_sub : ℝ) ^ 2)) ^ ((d : ℝ) / 2) ≤
              ((step : ℝ) * (L₀ : ℝ)) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hprod_ge (by positivity)
          exact div_le_div₀ (by positivity) hnum_le' (by positivity) hden_ge'
        dsimp [B_unif]; unfold hypUniformFactor; linarith
      have hrect_final : ‖∑ m ∈ Ico M₁ (M₁ + step), a m * ∑ r ∈ Ioc R_lo R_cut, b r *
            CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ≤
          C_bi * (∑ m ∈ Ico M₁ (M₁ + step), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) *
            ((N : ℝ) / ((M : ℝ) ^ (1 / 2 : ℝ) * (S_sub : ℝ) ^ (1 / 2 : ℝ)) * B_b) *
            (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi * B_unif ^ δ := by
        rw [hIoc_eq]
        have hBpow := Real.rpow_le_rpow (by positivity) hB_le hδ_pos.le
        have h1 : (∑ r ∈ Ico L₁ (L₁ + L₀), ‖b r‖ ^ 2) ^ (1 / 2 : ℝ) *
            ((step : ℝ) * (L₀ : ℝ)) ^ (1 / 2 : ℝ) ≤
            (N : ℝ) / ((M : ℝ) ^ (1 / 2 : ℝ) * (S_sub : ℝ) ^ (1 / 2 : ℝ)) * B_b :=
          (mul_le_mul_of_nonneg_right hb2 (by positivity)).trans hML_fac
        have h3 : 0 ≤ 1 + Real.log ((step + L_hi + q + 2 : ℕ) : ℝ) := by
          linarith [Real.log_natCast_nonneg (step + L_hi + q + 2)]
        calc ‖∑ m ∈ Ico M₁ (M₁ + step), a m * ∑ r ∈ Ico L₁ (L₁ + L₀), b r *
                CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖
            ≤ C_bi * (∑ m ∈ Ico M₁ (M₁ + step), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) *
                ((∑ r ∈ Ico L₁ (L₁ + L₀), ‖b r‖ ^ 2) ^ (1 / 2 : ℝ) *
                  ((step : ℝ) * (L₀ : ℝ)) ^ (1 / 2 : ℝ)) *
                (1 + Real.log ((step + L_hi + q + 2 : ℕ) : ℝ)) ^ K_bi *
                (1 / (L₀ : ℝ) + 1 / (step : ℝ) +
                  (L_hi : ℝ) / (L₀ : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) +
                  (L_hi : ℝ) / (L₀ : ℝ) / (step : ℝ) ^ (1 / 2 : ℝ) +
                  ((L_hi : ℝ) / (L₀ : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
                    ((step : ℝ) * (L₀ : ℝ)) ^ ((d : ℝ) / 2)) ^ δ :=
              hrect_bi.trans_eq (by dsimp [δ]; ring)
          _ ≤ C_bi * (∑ m ∈ Ico M₁ (M₁ + step), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) *
                ((N : ℝ) / ((M : ℝ) ^ (1 / 2 : ℝ) * (S_sub : ℝ) ^ (1 / 2 : ℝ)) * B_b) *
                (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi * B_unif ^ δ := by gcongr
      rw [hsum_split]
      have htri := norm_add_le
        (∑ m ∈ Ico M₁ (M₁ + step), a m * ∑ r ∈ Ioc R_lo R_cut, b r *
          CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ))))
        (∑ m ∈ Ico M₁ (M₁ + step), a m * ∑ r ∈ Ioc R_cut (N / m), b r *
          CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ))))
      have hstrip_weak : ((2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) + 1) * B_b) *
          ∑ m ∈ Ico M₁ (M₁ + step), ‖a m‖ ≤
          ((4 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) + 1) * B_b) *
            ∑ m ∈ Ico M₁ (M₁ + step), ‖a m‖ := by
        have hnn : 0 ≤ ∑ m ∈ Ico M₁ (M₁ + step), ‖a m‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have h1 : 2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) + 1 ≤
            4 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) + 1 := by
          have h24 : 2 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ≤
              4 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) := by gcongr; norm_num
          linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hBb) hnn
      exact htri.trans ((add_le_add hrect_final (hstrip_bound.trans hstrip_weak)).trans_eq
        (add_comm _ _))

/-- Dyadic hyperbolic bilinear polynomial exponential sum bound: for every degree `d ≥ 2`, there
exist constants `C > 0` and `K > 0` depending only on `d` such that on any dyadic block
`[M, M')` (`M ≤ M' ≤ 2 * M`, `2 * S_sub ≤ M`, `1 ≤ S_sub`, `4 * M ≤ N`), for any `a, b : ℕ → ℂ`
with uniform majorant `‖b r‖ ≤ B_b` (`0 ≤ B_b`) on `Ioc R_lo (N / M)`, any polynomial `P : ℝ[X]`
of degree `≤ d`, and any coprime rational approximation `|P.coeff d - p / q| ≤ 1 / q^2` (`1 ≤ q`),
the hyperbolic bilinear sum is bounded in terms of the `ℓ^2` norm of `a` on `[M, M')`, `B_b`,
a boundary/tail error, and the rectangle saving factor raised to `2^(-(2d - 2))`. -/
theorem exists_dyadic_hyperbolic_bilinear_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ (C K : ℝ), 0 < C ∧ 0 < K ∧
      ∀ {N M M' R_lo S_sub q : ℕ},
        2 * S_sub ≤ M → M ≤ M' → M' ≤ 2 * M → 1 ≤ S_sub → 4 * M ≤ N →
        ∀ (a b : ℕ → ℂ) {B_b : ℝ}, 0 ≤ B_b →
          (∀ r ∈ Finset.Ioc R_lo (N / M), ‖b r‖ ≤ B_b) →
          ∀ (P : ℝ[X]), P.natDegree ≤ d →
            ∀ (p : ℤ), 1 ≤ q → Nat.Coprime p.natAbs q →
              |P.coeff d - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
              ‖∑ m ∈ Finset.Ico M M', a m * ∑ r ∈ Finset.Ioc R_lo (N / m), b r *
                  CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ≤
                (∑ m ∈ Finset.Ico M M', ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) * B_b *
                  ((5 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ) +
                      (M : ℝ) ^ (1 / 2 : ℝ)) +
                    C * ((N : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ)) *
                      (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K *
                      (4 * (S_sub : ℝ) * (M : ℝ) / (N : ℝ) +
                        2 * (S_sub : ℝ) / (M : ℝ) +
                        6 * (S_sub : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) +
                        6 * (S_sub : ℝ) * (2 * (S_sub : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) +
                        (6 * (S_sub : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
                          ((N : ℝ) / (8 * (S_sub : ℝ) ^ 2)) ^ ((d : ℝ) / 2)) ^
                        (1 / (2 : ℝ) ^ (2 * d - 2))) := by
  obtain ⟨C_bi, K_bi, hC_bi, hK_bi, hbi⟩ :=
    MeasureTheory.WeylPrimeArcs.exists_bilinear_rect_poly_bound d hd
  refine ⟨2 * C_bi, K_bi, by positivity, hK_bi, ?_⟩
  intro N M M' R_lo S_sub q hM hMM' hM'2 hS hMhi a b B_b hBb hb P hP p hq hcop hap
  set δ : ℝ := 1 / (2 : ℝ) ^ (2 * d - 2)
  set B_unif : ℝ := hypUniformFactor d N M S_sub q
  have hM1 : 1 ≤ M := by omega
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hSp : (0 : ℝ) < S_sub := Nat.cast_pos.mpr hS
  have hB_nn : 0 ≤ B_unif := hypUniformFactor_nonneg d N M S_sub q
  have hlog_nn : 0 ≤ 1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ) := by
    linarith [Real.log_natCast_nonneg (2 * N + q + 4)]
  rcases hMM'.eq_or_lt with rfl | _
  · simp only [Finset.Ico_self, Finset.sum_empty, norm_zero]
    have hA_nn : 0 ≤ (0 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg le_rfl _
    have hq_nn : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
    have hlog_pow : 0 ≤ (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi :=
      Real.rpow_nonneg hlog_nn K_bi
    have hB_pow : 0 ≤ B_unif ^ δ := Real.rpow_nonneg hB_nn δ
    change 0 ≤ (0 : ℝ) ^ (1 / 2 : ℝ) * B_b *
      ((5 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ) + (M : ℝ) ^ (1 / 2 : ℝ)) +
        (2 * C_bi) * ((N : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ)) *
          (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi * B_unif ^ δ)
    positivity
  · set A_2 : ℝ := (∑ m ∈ Ico M M', ‖a m‖ ^ 2) ^ (1 / 2 : ℝ)
    have hA_nn : 0 ≤ A_2 := Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
    have hA_sq : ∑ m ∈ Ico M M', ‖a m‖ ^ 2 = A_2 ^ 2 := by
      have hnn : 0 ≤ ∑ m ∈ Ico M M', ‖a m‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      dsimp [A_2]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
      norm_num
    set step : ℕ := M / S_sub
    have hstep_pos : 1 ≤ step := Nat.div_pos (by omega) hS
    have hstep_le : step * S_sub ≤ M := Nat.div_mul_le_self M S_sub
    have hstep_ge : M ≤ 2 * (step * S_sub) := by
      have h1 : M < step * S_sub + S_sub := Nat.lt_div_mul_add (a := M) hS
      have h2 : S_sub ≤ step * S_sub := Nat.le_mul_of_pos_left S_sub hstep_pos
      omega
    have hstepR_le : (step : ℝ) ≤ (M : ℝ) / (S_sub : ℝ) := by
      rw [le_div_iff₀ hSp]; exact_mod_cast hstep_le
    have hstepR_ge : (M : ℝ) / (2 * (S_sub : ℝ)) ≤ (step : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : M ≤ step * (2 * S_sub) := by linarith
      exact_mod_cast h1
    set num : ℕ := (M' - M) / step
    have hnum_step_le : num * step ≤ M' - M := Nat.div_mul_le_self _ _
    have hnum_le : num ≤ 2 * S_sub := by
      have h3 : M ≤ 2 * S_sub * step := by linarith
      exact Nat.le_of_mul_le_mul_right (hnum_step_le.trans ((by omega : M' - M ≤ M).trans h3))
        hstep_pos
    have htail_len : M' - (M + num * step) < step := by
      have h1 : M' - M < num * step + step := Nat.lt_div_mul_add (a := M' - M) hstep_pos
      omega
    have htail_le : M + num * step ≤ M' := by omega
    let inner : ℕ → ℂ := fun m ↦
      a m * ∑ r ∈ Ioc R_lo (N / m), b r * CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))
    have hsplit_M : ∑ m ∈ Ico M M', inner m =
        (∑ s ∈ range num, ∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), inner m) +
        ∑ m ∈ Ico (M + num * step) M', inner m := by
      rw [← sum_Ico_chunks inner M step num,
        Finset.sum_Ico_consecutive (f := inner) (by omega) htail_le]
    have htail_bound : ‖∑ m ∈ Ico (M + num * step) M', inner m‖ ≤
        A_2 * B_b * ((N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ)) := by
      have htail0 := dyadic_tail_bound hM1 hS (Nat.le_add_right M _)
        ((Nat.cast_le.mpr htail_len.le).trans hstepR_le) hBb hb (a := a) (P := P)
      have hsub_t : Ico (M + num * step) M' ⊆ Ico M M' := fun m hm ↦ by
        obtain ⟨hm_ge, hm_lt⟩ := mem_Ico.mp hm
        exact mem_Ico.mpr ⟨by omega, hm_lt⟩
      have ha_tail : (∑ m ∈ Ico (M + num * step) M', ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) ≤ A_2 := by
        dsimp [A_2]
        exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_t fun _ _ _ ↦ sq_nonneg _) (by norm_num)
      have hfac_nn : 0 ≤ B_b * ((N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ)) := by
        positivity
      calc ‖∑ m ∈ Ico (M + num * step) M', inner m‖
          ≤ (∑ m ∈ Ico (M + num * step) M', ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) * B_b *
              ((N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ)) := htail0
        _ = (∑ m ∈ Ico (M + num * step) M', ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) *
              (B_b * ((N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ))) := by ring
        _ ≤ A_2 * (B_b * ((N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right ha_tail hfac_nn
        _ = A_2 * B_b * ((N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ)) := by ring
    have hsub_bound : ∀ s ∈ range num,
        ‖∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), inner m‖ ≤
          ((4 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) + 1) * B_b) *
            (∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), ‖a m‖) +
          C_bi * (∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) *
            ((N : ℝ) / ((M : ℝ) ^ (1 / 2 : ℝ) * (S_sub : ℝ) ^ (1 / 2 : ℝ)) * B_b) *
            (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi * B_unif ^ δ := by
      intro s _
      have heq : M + (s + 1) * step = (M + s * step) + step := by ring
      rw [heq]
      exact dyadic_subblock_bound hM1 hS hstep_pos (Nat.le_add_right M _) hMhi
        hstepR_le hstepR_ge hC_bi hK_bi hbi hBb hb hP hq hcop hap
    have hsum_strip : (∑ s ∈ range num,
        ∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), ‖a m‖) ≤
        (M : ℝ) ^ (1 / 2 : ℝ) * A_2 := by
      rw [← sum_Ico_chunks (fun m ↦ ‖a m‖) M step num]
      have hsub : Ico M (M + num * step) ⊆ Ico M M' := fun m hm ↦ by
        obtain ⟨hm_ge, hm_lt⟩ := mem_Ico.mp hm
        exact mem_Ico.mpr ⟨hm_ge, hm_lt.trans_le htail_le⟩
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Ico M (M + num * step))
        (fun _ ↦ (1 : ℝ)) (fun m ↦ ‖a m‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico,
        Nat.add_sub_cancel_left] at hcs
      have hlen_M : ((num * step : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (hnum_step_le.trans (by omega : M' - M ≤ M))
      have ha2_le : ∑ m ∈ Ico M (M + num * step), ‖a m‖ ^ 2 ≤ A_2 ^ 2 := by
        rw [← hA_sq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      have hrhs_sq : ((M : ℝ) ^ (1 / 2 : ℝ) * A_2) ^ 2 = (M : ℝ) * A_2 ^ 2 := by
        have hM2 : ((M : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (M : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hMp.le]; norm_num
        rw [mul_pow, hM2]
      have hle_sq : (∑ m ∈ Ico M (M + num * step), ‖a m‖) ^ 2 ≤
          ((M : ℝ) ^ (1 / 2 : ℝ) * A_2) ^ 2 := by
        rw [hrhs_sq]
        exact hcs.trans (mul_le_mul hlen_M ha2_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          hMp.le)
      have hnn_l : 0 ≤ ∑ m ∈ Ico M (M + num * step), ‖a m‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hnn_r : 0 ≤ (M : ℝ) ^ (1 / 2 : ℝ) * A_2 := by positivity
      nlinarith
    have hsum_a2 : ∑ s ∈ range num,
        (∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        2 * (S_sub : ℝ) ^ (1 / 2 : ℝ) * A_2 := by
      have htot_a2 : ∑ s ∈ range num,
          ∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), ‖a m‖ ^ 2 ≤ A_2 ^ 2 := by
        rw [← sum_Ico_chunks (fun m ↦ ‖a m‖ ^ 2) M step num, ← hA_sq]
        have hsub : Ico M (M + num * step) ⊆ Ico M M' := fun m hm ↦ by
          obtain ⟨hm_ge, hm_lt⟩ := mem_Ico.mp hm
          exact mem_Ico.mpr ⟨hm_ge, hm_lt.trans_le htail_le⟩
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      have hcs_a := Finset.sum_mul_sq_le_sq_mul_sq (range num) (fun _ ↦ (1 : ℝ))
        (fun s ↦ (∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one] at hcs_a
      have hsq_r : ∑ s ∈ range num,
          ((∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 =
          ∑ s ∈ range num, ∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), ‖a m‖ ^ 2 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hnn : 0 ≤ ∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), ‖a m‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
      rw [hsq_r] at hcs_a
      have hle_sq : (∑ s ∈ range num,
          (∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 ≤
          (2 * (S_sub : ℝ) ^ (1 / 2 : ℝ) * A_2) ^ 2 := by
        have hnumR : (num : ℝ) ≤ 2 * (S_sub : ℝ) := by exact_mod_cast hnum_le
        have hS2 : ((S_sub : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (S_sub : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hSp.le]; norm_num
        have hrhs_sq : (2 * (S_sub : ℝ) ^ (1 / 2 : ℝ) * A_2) ^ 2 =
            4 * (S_sub : ℝ) * A_2 ^ 2 := by
          calc (2 * (S_sub : ℝ) ^ (1 / 2 : ℝ) * A_2) ^ 2
              = 4 * ((S_sub : ℝ) ^ (1 / 2 : ℝ)) ^ 2 * A_2 ^ 2 := by ring
            _ = 4 * (S_sub : ℝ) * A_2 ^ 2 := by rw [hS2]
        rw [hrhs_sq]
        calc (∑ s ∈ range num,
                (∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2
            ≤ (num : ℝ) * A_2 ^ 2 :=
              hcs_a.trans (mul_le_mul_of_nonneg_left htot_a2 (Nat.cast_nonneg _))
          _ ≤ (2 * (S_sub : ℝ)) * A_2 ^ 2 := by gcongr
          _ ≤ 4 * (S_sub : ℝ) * A_2 ^ 2 := by
              have hnn : 0 ≤ (S_sub : ℝ) * A_2 ^ 2 := by positivity
              linarith
      have hnn_l : 0 ≤ ∑ s ∈ range num,
          (∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hnn_r : 0 ≤ 2 * (S_sub : ℝ) ^ (1 / 2 : ℝ) * A_2 := by positivity
      nlinarith
    -- Assemble all pieces
    rw [hsplit_M]
    have hblocks : ‖∑ s ∈ range num, ∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), inner m‖ ≤
        A_2 * B_b * (4 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ) +
          (M : ℝ) ^ (1 / 2 : ℝ)) +
        A_2 * B_b * ((2 * C_bi) * ((N : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ)) *
          (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi * B_unif ^ δ) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hsub_bound).trans ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      set F_bi : ℝ := C_bi * ((N : ℝ) / ((M : ℝ) ^ (1 / 2 : ℝ) * (S_sub : ℝ) ^ (1 / 2 : ℝ)) *
        B_b) * (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi * B_unif ^ δ
      have hF_nn : 0 ≤ F_bi := by dsimp [F_bi]; positivity
      have hsum_bi : (∑ s ∈ range num,
          C_bi * (∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) *
            ((N : ℝ) / ((M : ℝ) ^ (1 / 2 : ℝ) * (S_sub : ℝ) ^ (1 / 2 : ℝ)) * B_b) *
            (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi * B_unif ^ δ) =
          (∑ s ∈ range num,
            (∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ)) * F_bi := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ by dsimp [F_bi]; ring
      rw [hsum_bi]
      have hp1 : ((4 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) + 1) * B_b) *
          (∑ s ∈ range num, ∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), ‖a m‖) ≤
          A_2 * B_b * (4 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ) +
            (M : ℝ) ^ (1 / 2 : ℝ)) := by
        have hS_half_le : (S_sub : ℝ) ^ (1 / 2 : ℝ) ≤ (S_sub : ℝ) := by
          have hS1 : (1 : ℝ) ≤ S_sub := by exact_mod_cast hS
          calc (S_sub : ℝ) ^ (1 / 2 : ℝ) ≤ (S_sub : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
            _ = (S_sub : ℝ) := Real.rpow_one _
        have hMS_le : ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ) ≤
            (M : ℝ) ^ (1 / 2 : ℝ) * (S_sub : ℝ) := by
          rw [Real.mul_rpow hMp.le hSp.le]
          exact mul_le_mul_of_nonneg_left hS_half_le (by positivity)
        have h4_div : 4 * (N : ℝ) / ((M : ℝ) ^ (1 / 2 : ℝ) * (S_sub : ℝ)) ≤
            4 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hMS_le
        have hM2 : ((M : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (M : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hMp.le]; norm_num
        have hM12 : (M : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
        calc ((4 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) + 1) * B_b) *
              (∑ s ∈ range num, ∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), ‖a m‖)
            ≤ ((4 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) + 1) * B_b) *
                ((M : ℝ) ^ (1 / 2 : ℝ) * A_2) :=
              mul_le_mul_of_nonneg_left hsum_strip (by positivity)
          _ = A_2 * B_b * (4 * (N : ℝ) / ((M : ℝ) ^ (1 / 2 : ℝ) * (S_sub : ℝ)) +
                (M : ℝ) ^ (1 / 2 : ℝ)) := by
              field_simp
              rw [hM2]
              ring
          _ ≤ A_2 * B_b * (4 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ) +
                (M : ℝ) ^ (1 / 2 : ℝ)) := by
              gcongr
      have hp2 : (∑ s ∈ range num,
            (∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ)) * F_bi ≤
          A_2 * B_b * ((2 * C_bi) * ((N : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ)) *
            (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi * B_unif ^ δ) := by
        calc (∑ s ∈ range num,
              (∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ)) * F_bi
            ≤ (2 * (S_sub : ℝ) ^ (1 / 2 : ℝ) * A_2) * F_bi :=
              mul_le_mul_of_nonneg_right hsum_a2 hF_nn
          _ = A_2 * B_b * ((2 * C_bi) * ((N : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ)) *
                (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi * B_unif ^ δ) := by
              dsimp [F_bi]
              have hS12 : (S_sub : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
              have hM12 : (M : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
              field_simp
      exact add_le_add hp1 hp2
    have htri := norm_add_le
      (∑ s ∈ range num, ∑ m ∈ Ico (M + s * step) (M + (s + 1) * step), inner m)
      (∑ m ∈ Ico (M + num * step) M', inner m)
    have hcomb : A_2 * B_b * (4 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ) +
          (M : ℝ) ^ (1 / 2 : ℝ)) +
        A_2 * B_b * ((2 * C_bi) * ((N : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ)) *
          (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi * B_unif ^ δ) +
        A_2 * B_b * ((N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ)) =
        A_2 * B_b * ((5 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ) +
            (M : ℝ) ^ (1 / 2 : ℝ)) +
          (2 * C_bi) * ((N : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ)) *
            (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi * B_unif ^ δ) := by
      ring
    exact htri.trans ((add_le_add hblocks htail_bound).trans_eq hcomb)

-- Non-vacuity check (`d = 2, N = 16, M = 4, M' = 8, S_sub = 2, q = 1`).
example : ∃ (C K : ℝ), 0 < C ∧ 0 < K ∧
    ‖∑ m ∈ Finset.Ico (4 : ℕ) 8, (1 : ℂ) * ∑ r ∈ Finset.Ioc (0 : ℕ) (16 / m), (1 : ℂ) *
        CircleMethod.stdExp ((Polynomial.X ^ 2 : ℝ[X]).eval ((m : ℝ) * (r : ℝ)))‖ ≤
      (∑ _ ∈ Finset.Ico (4 : ℕ) 8, ‖(1 : ℂ)‖ ^ 2) ^ (1 / 2 : ℝ) * (1 : ℝ) *
        ((5 * (16 : ℝ) / ((4 : ℝ) * (2 : ℝ)) ^ (1 / 2 : ℝ) + (4 : ℝ) ^ (1 / 2 : ℝ)) +
          C * ((16 : ℝ) / (4 : ℝ) ^ (1 / 2 : ℝ)) *
            (1 + Real.log ((2 * 16 + 1 + 4 : ℕ) : ℝ)) ^ K *
            (4 * (2 : ℝ) * (4 : ℝ) / (16 : ℝ) +
              2 * (2 : ℝ) / (4 : ℝ) +
              6 * (2 : ℝ) / (1 : ℝ) ^ (1 / 2 : ℝ) +
              6 * (2 : ℝ) * (2 * (2 : ℝ) / (4 : ℝ)) ^ (1 / 2 : ℝ) +
              (6 * (2 : ℝ)) ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 / 2 : ℝ) /
                ((16 : ℝ) / (8 * (2 : ℝ) ^ 2)) ^ ((2 : ℝ) / 2)) ^
              (1 / (2 : ℝ) ^ (2 * 2 - 2))) := by
  obtain ⟨C, K, hC, hK, hbound⟩ := exists_dyadic_hyperbolic_bilinear_bound 2 le_rfl
  refine ⟨C, K, hC, hK, ?_⟩
  have h := hbound (N := 16) (M := 4) (M' := 8) (R_lo := 0) (S_sub := 2) (q := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ ↦ 1) (fun _ ↦ 1) zero_le_one (fun _ _ ↦ by norm_num)
    (Polynomial.X ^ 2) (by compute_degree!) 1 le_rfl
    (by simp only [Int.natAbs_one, Nat.coprime_one_left_eq_true])
    (by simp only [Polynomial.coeff_X_pow, ↓reduceIte, Int.cast_one, Nat.cast_one, div_one,
      sub_self, abs_zero, one_pow, zero_le_one])
  simp only [Nat.cast_ofNat, Nat.cast_one] at h
  exact h

end HyperbolicBilinear

end PaperLib.Dynamics.NilfactorGowers
