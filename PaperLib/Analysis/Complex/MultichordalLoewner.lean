/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.NullVectorWard

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Multichordal Loewner Flows, Integrals of Motion, and Calogero–Moser Reduction

Differential and algebraic theory of the multichordal Loewner observable `loewnerObservable`
for arbitrary `(m, d)` along deterministic Loewner flows:
1. Definition, explicit expansion, and nonvanishing of `loewnerObservable`.
2. Exact integral of motion (`hasDerivAt_loewnerObservable_eq_zero`), logarithmic-branch
   constancy (`hasDerivAt_logBranch_loewnerObservable_eq_zero`), and constancy along connected /
   convex time sets and closed intervals (`loewnerObservable_eq_of_isPreconnected`,
   `loewnerObservable_eq_on_Icc`).
3. Calogero–Moser dynamical reduction (`interactionTerm_quarter_eq`, `calogeroMoser_x_deriv`,
   `calogeroMoser_xi_deriv`) at equal weights `ν j = 1 / 4`.
4. Concrete non-vacuity witness: the `m = 2, d = 1` circle Loewner driving flow
   `x t = ![-√(1 - t), √(1 - t)]`, `ξ t = ![0]` on `t ∈ (0, 1)`.

## Main declarations

* `Complex.RationalCritical.loewnerObservable`, `loewnerObservable_def`,
  `loewnerObservable_ne_zero`.
* `Complex.RationalCritical.hasDerivAt_loewnerObservable_eq_zero`,
  `hasDerivAt_logBranch_loewnerObservable_eq_zero`, `loewnerObservable_eq_of_isPreconnected`,
  `loewnerObservable_eq_on_Icc`.
* `Complex.RationalCritical.interactionTerm_quarter_eq`, `calogeroMoser_x_deriv`,
  `calogeroMoser_xi_deriv`.
* Witnesses: `witness_circleLoewner_x_hasDerivAt`, `witness_circleLoewner_xi_hasDerivAt`,
  `witness_circleLoewner_calogeroMoser_x`, `witness_circleLoewner_calogeroMoser_xi`.
-/

@[expose] public section

namespace Complex.RationalCritical

section Observable

/-- The multichordal Loewner observable
`g' * (∏ j, (g - x j)) / (∏ k, (g - ξ k) ^ 2)`. -/
noncomputable def loewnerObservable {m d : ℕ} (g g' : ℂ) (x : Fin m → ℂ) (ξ : Fin d → ℂ) : ℂ :=
  g' * (∏ j : Fin m, (g - x j)) / (∏ k : Fin d, (g - ξ k) ^ 2)

theorem loewnerObservable_def {m d : ℕ} (g g' : ℂ) (x : Fin m → ℂ) (ξ : Fin d → ℂ) :
    loewnerObservable g g' x ξ =
      g' * (∏ j : Fin m, (g - x j)) / (∏ k : Fin d, (g - ξ k) ^ 2) := rfl

/-- When `g' ≠ 0`, `g ≠ x j` for all `j`, and `g ≠ ξ k` for all `k`, the multichordal Loewner
observable `loewnerObservable g g' x ξ` is nonzero. -/
theorem loewnerObservable_ne_zero {m d : ℕ} {g g' : ℂ} {x : Fin m → ℂ} {ξ : Fin d → ℂ}
    (hg' : g' ≠ 0) (hx : ∀ j : Fin m, g ≠ x j) (hξ : ∀ k : Fin d, g ≠ ξ k) :
    loewnerObservable g g' x ξ ≠ 0 :=
  div_ne_zero
    (mul_ne_zero hg' (Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hx j)))
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero 2 (sub_ne_zero.mpr (hξ k)))

end Observable

section IntegralOfMotion

private lemma hasDerivAt_finset_prod_log' {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} {f' : ι → ℂ} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) (hf0 : ∀ i ∈ s, f i t ≠ 0) :
    HasDerivAt (fun s_t ↦ ∏ i ∈ s, f i s_t) ((∏ i ∈ s, f i t) * ∑ i ∈ s, f' i / f i t) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasDerivAt_const t (1 : ℂ)
  | @insert a s ha ih =>
    have hmul : HasDerivAt (fun s_t ↦ ∏ i ∈ insert a s, f i s_t)
        (f' a * ∏ i ∈ s, f i t + f a t * ((∏ i ∈ s, f i t) * ∑ i ∈ s, f' i / f i t)) t :=
      ((hf a (Finset.mem_insert_self a s)).fun_mul
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s_t ↦ Finset.prod_insert ha)
    refine hmul.congr_deriv ?_
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    field_simp [hf0 a (Finset.mem_insert_self a s)]

private lemma hasDerivAt_finset_prod_sq_log {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} {f' : ι → ℂ} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) (hf0 : ∀ i ∈ s, f i t ≠ 0) :
    HasDerivAt (fun s_t ↦ ∏ i ∈ s, (f i s_t) ^ 2)
      ((∏ i ∈ s, (f i t) ^ 2) * (2 * ∑ i ∈ s, f' i / f i t)) t := by
  have h1 := hasDerivAt_finset_prod_log' s (t := t) (f := fun i s_t ↦ (f i s_t) ^ 2)
    (f' := fun i ↦ (f i t) ^ 2 * (2 * f' i / f i t))
    (fun i hi ↦ ((hf i hi).pow 2).congr_deriv <| by
      rw [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by rfl, pow_one]
      field_simp [hf0 i hi])
    (fun i hi ↦ pow_ne_zero 2 (hf0 i hi))
  refine h1.congr_deriv ?_; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 (hf0 i hi)), mul_div_assoc]

private lemma sum_sum_erase_swap_c {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ι → ℂ) :
    ∑ a ∈ s, ∑ b ∈ s.erase a, f a b = ∑ a ∈ s, ∑ b ∈ s.erase a, f b a := by
  have h1 : ∀ g : ι → ι → ℂ,
      ∑ a ∈ s, ∑ b ∈ s.erase a, g a b = ∑ a ∈ s, ∑ b ∈ s, if a = b then 0 else g a b := fun g ↦
    Finset.sum_congr rfl fun a ha ↦ by
      rw [← Finset.add_sum_erase s (fun b ↦ if a = b then (0 : ℂ) else g a b) ha]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun b hb ↦ by simp [(Finset.ne_of_mem_erase hb).symm]
  rw [h1 f, h1 (fun a b ↦ f b a), Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    by_cases hab : a = b <;> simp [hab, eq_comm]

private lemma loewner_logDeriv_partOne {m : ℕ} {g : ℂ} {x ν : Fin m → ℂ}
    (hx : Function.Injective x) (hgx : ∀ j : Fin m, g ≠ x j) :
    (∑ j : Fin m, 2 * ν j / (g - x j)) * (∑ j : Fin m, (g - x j)⁻¹) -
      ∑ j : Fin m, 2 * ν j / (g - x j) ^ 2 -
      ∑ j : Fin m, (∑ k ∈ Finset.univ.erase j, 2 * ν j / (x j - x k) +
        ∑ k ∈ Finset.univ.erase j, 2 * ν k / (x j - x k)) / (g - x j) = 0 := by
  have hprod_split : (∑ j : Fin m, 2 * ν j / (g - x j)) * (∑ j : Fin m, (g - x j)⁻¹) -
      ∑ j : Fin m, 2 * ν j / (g - x j) ^ 2 =
      ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, 2 * ν k / ((g - x j) * (g - x k)) := by
    rw [Finset.sum_mul]
    have hsplit : ∑ k : Fin m, (2 * ν k / (g - x k)) * ∑ j : Fin m, (g - x j)⁻¹ =
        (∑ j : Fin m, 2 * ν j / (g - x j) ^ 2) +
          ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, 2 * ν k / ((g - x j) * (g - x k)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · field_simp [sub_ne_zero.mpr (hgx j)]
      · exact Finset.sum_congr rfl fun k hk ↦ by
          have hgk : g - x k ≠ 0 := sub_ne_zero.mpr (hgx k)
          have hgj : g - x j ≠ 0 := sub_ne_zero.mpr (hgx j)
          field_simp [hgk, hgj]
    rw [hsplit]; ring
  have hsum_j : ∑ j : Fin m, (∑ k ∈ Finset.univ.erase j, 2 * ν j / (x j - x k) +
      ∑ k ∈ Finset.univ.erase j, 2 * ν k / (x j - x k)) / (g - x j) =
      (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, 2 * ν j / ((g - x j) * (x j - x k))) +
        ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, 2 * ν k / ((g - x j) * (x j - x k)) := by
    simp only [add_div, Finset.sum_add_distrib, Finset.sum_div]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [div_div, mul_comm (x j - x k)]
  rw [hprod_split, hsum_j]
  have hcomb : (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, 2 * ν k / ((g - x j) * (g - x k))) -
      ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, 2 * ν k / ((g - x j) * (x j - x k)) =
      ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, 2 * ν j / ((g - x j) * (x j - x k)) := by
    rw [← Finset.sum_sub_distrib]
    have hstep : ∀ j : Fin m, (∑ k ∈ Finset.univ.erase j, 2 * ν k / ((g - x j) * (g - x k))) -
        (∑ k ∈ Finset.univ.erase j, 2 * ν k / ((g - x j) * (x j - x k))) =
        ∑ k ∈ Finset.univ.erase j, -(2 * ν k / ((g - x k) * (x j - x k))) := fun j ↦ by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by
        have hjk : x j ≠ x k := hx.ne (Finset.ne_of_mem_erase hk).symm
        field_simp [sub_ne_zero.mpr (hgx j), sub_ne_zero.mpr (hgx k), sub_ne_zero.mpr hjk]
        ring
    simp only [hstep]
    rw [sum_sum_erase_swap_c Finset.univ fun j k ↦ -(2 * ν k / ((g - x k) * (x j - x k)))]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show x k - x j = -(x j - x k) by ring, mul_neg, div_neg, neg_neg]
  linear_combination hcomb

private lemma loewner_logDeriv_partTwo {m d : ℕ} {g : ℂ} {x ν : Fin m → ℂ} {ξ : Fin d → ℂ}
    (hgx : ∀ j : Fin m, g ≠ x j) (hgξ : ∀ k : Fin d, g ≠ ξ k)
    (hxξ : ∀ j : Fin m, ∀ k : Fin d, ξ k ≠ x j) :
    -(∑ j : Fin m, (∑ k : Fin d, 4 / (ξ k - x j)) * ν j / (g - x j)) -
      2 * ∑ k : Fin d, (∑ j : Fin m, 2 * ν j / (g - x j) -
        ∑ j : Fin m, 2 * ν j / (ξ k - x j)) / (g - ξ k) = 0 := by
  have h1 : ∑ j : Fin m, (∑ k : Fin d, 4 / (ξ k - x j)) * ν j / (g - x j) =
      ∑ j : Fin m, ∑ k : Fin d, 4 * ν j / ((g - x j) * (ξ k - x j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [div_mul_eq_mul_div, div_div, mul_comm (ξ k - x j)]
  have h2 : 2 * ∑ k : Fin d, (∑ j : Fin m, 2 * ν j / (g - x j) -
      ∑ j : Fin m, 2 * ν j / (ξ k - x j)) / (g - ξ k) =
      ∑ j : Fin m, ∑ k : Fin d,
        (4 * ν j / ((g - x j) * (g - ξ k)) - 4 * ν j / ((ξ k - x j) * (g - ξ k))) := by
    rw [Finset.mul_sum]
    rw [show (∑ k : Fin d, 2 * ((∑ j : Fin m, 2 * ν j / (g - x j) -
          ∑ j : Fin m, 2 * ν j / (ξ k - x j)) / (g - ξ k))) =
        ∑ k : Fin d, ∑ j : Fin m,
          (4 * ν j / ((g - x j) * (g - ξ k)) - 4 * ν j / ((ξ k - x j) * (g - ξ k))) by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sub_div, Finset.sum_div, Finset.sum_div, mul_sub, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [div_div, div_div, ← mul_div_assoc, ← mul_div_assoc]; ring_nf]
    exact Finset.sum_comm
  rw [h1, h2, neg_sub_left, ← Finset.sum_add_distrib, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  field_simp [sub_ne_zero.mpr (hgx j), sub_ne_zero.mpr (hgξ k), sub_ne_zero.mpr (hxξ j k)]
  ring

/-- Exact integral of motion for the multichordal Loewner flow for arbitrary `(m, d)`:
along any solution of the multichordal Loewner ODE system at time `t` (without assuming the
stationary relation), the time derivative of `loewnerObservable (g s) (g' s) (x s) (ξ s)` at
`t` vanishes identically. -/
theorem hasDerivAt_loewnerObservable_eq_zero {m d : ℕ} {t : ℝ}
    {g g' : ℝ → ℂ} {x : ℝ → Fin m → ℂ} {ξ : ℝ → Fin d → ℂ} {ν : Fin m → ℂ}
    (hx_inj : Function.Injective (x t)) (hgx : ∀ j : Fin m, g t ≠ x t j)
    (hgξ : ∀ k : Fin d, g t ≠ ξ t k) (hxξ : ∀ j : Fin m, ∀ k : Fin d, ξ t k ≠ x t j)
    (hg_deriv : HasDerivAt g (∑ j : Fin m, 2 * ν j / (g t - x t j)) t)
    (hg'_deriv : HasDerivAt g' (-g' t * ∑ j : Fin m, 2 * ν j / (g t - x t j) ^ 2) t)
    (hx_deriv : ∀ j : Fin m, HasDerivAt (fun s ↦ x s j)
      (interactionTerm (x t) (ξ t) j * ν j +
        ∑ k ∈ Finset.univ.erase j, 2 * ν k / (x t j - x t k)) t)
    (hξ_deriv : ∀ k : Fin d, HasDerivAt (fun s ↦ ξ s k)
      (∑ j : Fin m, 2 * ν j / (ξ t k - x t j)) t) :
    HasDerivAt (fun s ↦ loewnerObservable (g s) (g' s) (x s) (ξ s)) 0 t := by
  let g_dot : ℂ := ∑ j : Fin m, 2 * ν j / (g t - x t j)
  let x_dot : Fin m → ℂ := fun j ↦
    interactionTerm (x t) (ξ t) j * ν j + ∑ k ∈ Finset.univ.erase j, 2 * ν k / (x t j - x t k)
  let ξ_dot : Fin d → ℂ := fun k ↦ ∑ j : Fin m, 2 * ν j / (ξ t k - x t j)
  let P : ℝ → ℂ := fun s ↦ ∏ j : Fin m, (g s - x s j)
  let Q : ℝ → ℂ := fun s ↦ ∏ k : Fin d, (g s - ξ s k) ^ 2
  have hP0 : P t ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hgx j)
  have hQ0 : Q t ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero 2 (sub_ne_zero.mpr (hgξ k))
  have hP_deriv : HasDerivAt P (P t * ∑ j : Fin m, (g_dot - x_dot j) / (g t - x t j)) t :=
    hasDerivAt_finset_prod_log' Finset.univ (fun j _ ↦ hg_deriv.sub (hx_deriv j))
      (fun j _ ↦ sub_ne_zero.mpr (hgx j))
  have hQ_deriv : HasDerivAt Q (Q t * (2 * ∑ k : Fin d, (g_dot - ξ_dot k) / (g t - ξ t k))) t :=
    hasDerivAt_finset_prod_sq_log Finset.univ (fun k _ ↦ hg_deriv.sub (hξ_deriv k))
      (fun k _ ↦ sub_ne_zero.mpr (hgξ k))
  have hnum_deriv : HasDerivAt (fun s ↦ g' s * P s)
      ((-g' t * ∑ j : Fin m, 2 * ν j / (g t - x t j) ^ 2) * P t +
        g' t * (P t * ∑ j : Fin m, (g_dot - x_dot j) / (g t - x t j))) t :=
    hg'_deriv.fun_mul hP_deriv
  have hdiv_deriv := (hnum_deriv.fun_div hQ_deriv hQ0).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (loewnerObservable_def (g s) (g' s) (x s) (ξ s)).symm)
  refine hdiv_deriv.congr_deriv ?_
  let D : ℂ := -(∑ j : Fin m, 2 * ν j / (g t - x t j) ^ 2) +
    ∑ j : Fin m, (g_dot - x_dot j) / (g t - x t j) -
    2 * ∑ k : Fin d, (g_dot - ξ_dot k) / (g t - ξ t k)
  have hD_zero : D = 0 := by
    have hsplit : ∑ j : Fin m, (g_dot - x_dot j) / (g t - x t j) =
        g_dot * (∑ j : Fin m, (g t - x t j)⁻¹) -
          ∑ j : Fin m, (∑ k ∈ Finset.univ.erase j, 2 * ν j / (x t j - x t k) +
            ∑ k ∈ Finset.univ.erase j, 2 * ν k / (x t j - x t k)) / (g t - x t j) -
          ∑ j : Fin m, (∑ k : Fin d, 4 / (ξ t k - x t j)) * ν j / (g t - x t j) := by
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hx_eq : x_dot j =
          (∑ k ∈ Finset.univ.erase j, 2 * ν j / (x t j - x t k) +
            ∑ k ∈ Finset.univ.erase j, 2 * ν k / (x t j - x t k)) +
            (∑ k : Fin d, 4 / (ξ t k - x t j)) * ν j := by
        simp only [x_dot, interactionTerm_def, add_mul, Finset.sum_mul]
        rw [add_right_comm]
        congr 1; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hx_eq, div_eq_mul_inv]; ring
    have hpart1 := loewner_logDeriv_partOne hx_inj hgx (ν := ν)
    have hpart2 := loewner_logDeriv_partTwo hgx hgξ hxξ (ν := ν)
    have hD_eq : D =
        (g_dot * (∑ j : Fin m, (g t - x t j)⁻¹) - ∑ j : Fin m, 2 * ν j / (g t - x t j) ^ 2 -
          ∑ j : Fin m, (∑ k ∈ Finset.univ.erase j, 2 * ν j / (x t j - x t k) +
            ∑ k ∈ Finset.univ.erase j, 2 * ν k / (x t j - x t k)) / (g t - x t j)) +
        (-(∑ j : Fin m, (∑ k : Fin d, 4 / (ξ t k - x t j)) * ν j / (g t - x t j)) -
          2 * ∑ k : Fin d, (g_dot - ξ_dot k) / (g t - ξ t k)) := by
      simp only [D, hsplit]; ring
    rw [hD_eq, hpart1, zero_add]
    simpa only [g_dot, ξ_dot] using hpart2
  have hnum_eq :
      ((-g' t * ∑ j : Fin m, 2 * ν j / (g t - x t j) ^ 2) * P t +
        g' t * (P t * ∑ j : Fin m, (g_dot - x_dot j) / (g t - x t j))) * Q t -
        g' t * P t * (Q t * (2 * ∑ k : Fin d, (g_dot - ξ_dot k) / (g t - ξ t k))) =
      g' t * P t * Q t * D := by
    simp only [D]; ring
  rw [hnum_eq, hD_zero, mul_zero, zero_div]

/-- Logarithmic-branch form of the multichordal Loewner integral of motion: if `N` is a
differentiable branch of `log (loewnerObservable ...)` near `t` (`exp (N s) = M s`) and
`g' t ≠ 0`, then `N' = 0` and `HasDerivAt N 0 t`. -/
theorem hasDerivAt_logBranch_loewnerObservable_eq_zero {m d : ℕ} {t : ℝ}
    {g g' : ℝ → ℂ} {x : ℝ → Fin m → ℂ} {ξ : ℝ → Fin d → ℂ} {ν : Fin m → ℂ}
    {N : ℝ → ℂ} {N' : ℂ}
    (hg'0 : g' t ≠ 0)
    (hx_inj : Function.Injective (x t)) (hgx : ∀ j : Fin m, g t ≠ x t j)
    (hgξ : ∀ k : Fin d, g t ≠ ξ t k) (hxξ : ∀ j : Fin m, ∀ k : Fin d, ξ t k ≠ x t j)
    (hg_deriv : HasDerivAt g (∑ j : Fin m, 2 * ν j / (g t - x t j)) t)
    (hg'_deriv : HasDerivAt g' (-g' t * ∑ j : Fin m, 2 * ν j / (g t - x t j) ^ 2) t)
    (hx_deriv : ∀ j : Fin m, HasDerivAt (fun s ↦ x s j)
      (interactionTerm (x t) (ξ t) j * ν j +
        ∑ k ∈ Finset.univ.erase j, 2 * ν k / (x t j - x t k)) t)
    (hξ_deriv : ∀ k : Fin d, HasDerivAt (fun s ↦ ξ s k)
      (∑ j : Fin m, 2 * ν j / (ξ t k - x t j)) t)
    (hN_deriv : HasDerivAt N N' t)
    (hN_exp : ∀ᶠ s in nhds t, Complex.exp (N s) = loewnerObservable (g s) (g' s) (x s) (ξ s)) :
    N' = 0 ∧ HasDerivAt N 0 t := by
  have hM := hasDerivAt_loewnerObservable_eq_zero hx_inj hgx hgξ hxξ
    hg_deriv hg'_deriv hx_deriv hξ_deriv
  have hexp_deriv : HasDerivAt (fun s ↦ Complex.exp (N s)) (Complex.exp (N t) * N') t :=
    (Complex.hasDerivAt_exp (N t)).comp t hN_deriv
  have hzero : Complex.exp (N t) * N' = 0 :=
    (hexp_deriv.congr_of_eventuallyEq (hN_exp.mono fun _ h ↦ h.symm)).unique hM
  have hN' : N' = 0 :=
    (mul_eq_zero.mp hzero).resolve_left
      (hN_exp.self_of_nhds ▸ loewnerObservable_ne_zero hg'0 hgx hgξ)
  exact ⟨hN', hN' ▸ hN_deriv⟩

/-- Constancy of `loewnerObservable` along any preconnected (hence convex) set `I ⊆ ℝ` on which
the multichordal Loewner ODE system holds. -/
theorem loewnerObservable_eq_of_isPreconnected {m d : ℕ} {I : Set ℝ}
    (hI : IsPreconnected I) {g g' : ℝ → ℂ} {x : ℝ → Fin m → ℂ} {ξ : ℝ → Fin d → ℂ}
    {ν : ℝ → Fin m → ℂ}
    (hODE : ∀ t ∈ I, Function.Injective (x t) ∧ (∀ j : Fin m, g t ≠ x t j) ∧
      (∀ k : Fin d, g t ≠ ξ t k) ∧ (∀ j : Fin m, ∀ k : Fin d, ξ t k ≠ x t j) ∧
      HasDerivAt g (∑ j : Fin m, 2 * ν t j / (g t - x t j)) t ∧
      HasDerivAt g' (-g' t * ∑ j : Fin m, 2 * ν t j / (g t - x t j) ^ 2) t ∧
      (∀ j : Fin m, HasDerivAt (fun s ↦ x s j)
        (interactionTerm (x t) (ξ t) j * ν t j +
          ∑ k ∈ Finset.univ.erase j, 2 * ν t k / (x t j - x t k)) t) ∧
      (∀ k : Fin d, HasDerivAt (fun s ↦ ξ s k)
        (∑ j : Fin m, 2 * ν t j / (ξ t k - x t j)) t))
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I) :
    loewnerObservable (g t₁) (g' t₁) (x t₁) (ξ t₁) =
      loewnerObservable (g t₀) (g' t₀) (x t₀) (ξ t₀) := by
  let M : ℝ → ℂ := fun s ↦ loewnerObservable (g s) (g' s) (x s) (ξ s)
  have hM : ∀ t ∈ I, HasDerivAt M 0 t := fun t ht ↦ by
    obtain ⟨hx_inj, hgx, hgξ, hxξ, hg_d, hg'_d, hx_d, hξ_d⟩ := hODE t ht
    exact hasDerivAt_loewnerObservable_eq_zero hx_inj hgx hgξ hxξ hg_d hg'_d hx_d hξ_d
  have hnorm : ‖M t₁ - M t₀‖ ≤ 0 * ‖t₁ - t₀‖ :=
    hI.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hM t ht).hasDerivWithinAt) (fun _ _ ↦ by simp) ht₀ ht₁
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm

/-- Specialization of `loewnerObservable_eq_of_isPreconnected` to a closed interval `Set.Icc a b`.
-/
theorem loewnerObservable_eq_on_Icc {m d : ℕ} {a b : ℝ}
    {g g' : ℝ → ℂ} {x : ℝ → Fin m → ℂ} {ξ : ℝ → Fin d → ℂ} {ν : ℝ → Fin m → ℂ}
    (hODE : ∀ t ∈ Set.Icc a b, Function.Injective (x t) ∧ (∀ j : Fin m, g t ≠ x t j) ∧
      (∀ k : Fin d, g t ≠ ξ t k) ∧ (∀ j : Fin m, ∀ k : Fin d, ξ t k ≠ x t j) ∧
      HasDerivAt g (∑ j : Fin m, 2 * ν t j / (g t - x t j)) t ∧
      HasDerivAt g' (-g' t * ∑ j : Fin m, 2 * ν t j / (g t - x t j) ^ 2) t ∧
      (∀ j : Fin m, HasDerivAt (fun s ↦ x s j)
        (interactionTerm (x t) (ξ t) j * ν t j +
          ∑ k ∈ Finset.univ.erase j, 2 * ν t k / (x t j - x t k)) t) ∧
      (∀ k : Fin d, HasDerivAt (fun s ↦ ξ s k)
        (∑ j : Fin m, 2 * ν t j / (ξ t k - x t j)) t))
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (ht₁ : t₁ ∈ Set.Icc a b) :
    loewnerObservable (g t₁) (g' t₁) (x t₁) (ξ t₁) =
      loewnerObservable (g t₀) (g' t₀) (x t₀) (ξ t₀) :=
  loewnerObservable_eq_of_isPreconnected isPreconnected_Icc hODE ht₀ ht₁

end IntegralOfMotion

section CalogeroMoser

/-- Algebraic Calogero–Moser identity at equal weights `ν = 1 / 4`:
`interactionTerm x ξ j * (1 / 4) + ∑ k ≠ j, 2 * (1 / 4) / (x j - x k) =`
`(∑ k ≠ j, (x j - x k)⁻¹) - ∑ k, (x j - ξ k)⁻¹`. -/
theorem interactionTerm_quarter_eq {m d : ℕ} (x : Fin m → ℂ) (ξ : Fin d → ℂ) (j : Fin m) :
    interactionTerm x ξ j * (1 / 4 : ℂ) +
        ∑ k ∈ Finset.univ.erase j, 2 * (1 / 4 : ℂ) / (x j - x k) =
      (∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹) - ∑ k : Fin d, (x j - ξ k)⁻¹ := by
  rw [interactionTerm_def, add_mul, Finset.sum_mul, Finset.sum_mul, add_right_comm,
    ← Finset.sum_add_distrib]
  have h1 : ∑ k ∈ Finset.univ.erase j,
      (2 / (x j - x k) * (1 / 4 : ℂ) + 2 * (1 / 4 : ℂ) / (x j - x k)) =
      ∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹ :=
    Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_mul_inv]; ring
  have h2 : ∑ k : Fin d, 4 / (ξ k - x j) * (1 / 4 : ℂ) = -∑ k : Fin d, (x j - ξ k)⁻¹ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ξ k - x j = -(x j - ξ k) by ring, div_neg, div_eq_mul_inv]; ring
  rw [h1, h2, sub_eq_add_neg]

/-- Calogero–Moser reduction for the critical-point / driving-point trajectories `x` at equal
weights `ν = 1 / 4`. -/
theorem calogeroMoser_x_deriv {m d : ℕ} {t : ℝ} {x_flow : ℝ → Fin m → ℂ} {ξ : Fin d → ℂ}
    {j : Fin m}
    (hx_deriv : HasDerivAt (fun s ↦ x_flow s j)
      (interactionTerm (x_flow t) ξ j * (1 / 4 : ℂ) +
        ∑ k ∈ Finset.univ.erase j, 2 * (1 / 4 : ℂ) / (x_flow t j - x_flow t k)) t) :
    HasDerivAt (fun s ↦ x_flow s j)
      ((∑ k ∈ Finset.univ.erase j, (x_flow t j - x_flow t k)⁻¹) -
        ∑ k : Fin d, (x_flow t j - ξ k)⁻¹) t :=
  (interactionTerm_quarter_eq (x_flow t) ξ j) ▸ hx_deriv

/-- Calogero–Moser reduction for the pole trajectories `ξ` at equal weights `ν = 1 / 4` under
the stationary relation `SatisfiesStationaryRelation x (ξ_flow t)`. -/
theorem calogeroMoser_xi_deriv {m d : ℕ} {t : ℝ} {x : Fin m → ℂ} {ξ_flow : ℝ → Fin d → ℂ}
    {k : Fin d} (hstat : SatisfiesStationaryRelation x (ξ_flow t))
    (hξ_deriv : HasDerivAt (fun s ↦ ξ_flow s k)
      (∑ j : Fin m, 2 * (1 / 4 : ℂ) / (ξ_flow t k - x j)) t) :
    HasDerivAt (fun s ↦ ξ_flow s k) (∑ l ∈ Finset.univ.erase k, (ξ_flow t k - ξ_flow t l)⁻¹) t ∧
      HasDerivAt (fun s ↦ ξ_flow s k)
        (-(∑ l ∈ Finset.univ.erase k, (ξ_flow t k - ξ_flow t l)⁻¹) +
          ∑ j : Fin m, (ξ_flow t k - x j)⁻¹) t := by
  have hsum : ∑ j : Fin m, 2 * (1 / 4 : ℂ) / (ξ_flow t k - x j) =
      (1 / 2 : ℂ) * ∑ j : Fin m, (ξ_flow t k - x j)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv]; ring
  have h1 : ∑ j : Fin m, 2 * (1 / 4 : ℂ) / (ξ_flow t k - x j) =
      ∑ l ∈ Finset.univ.erase k, (ξ_flow t k - ξ_flow t l)⁻¹ := by
    rw [hsum, (satisfiesStationaryRelation_iff x (ξ_flow t)).mp hstat k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have h2 : ∑ j : Fin m, 2 * (1 / 4 : ℂ) / (ξ_flow t k - x j) =
      -(∑ l ∈ Finset.univ.erase k, (ξ_flow t k - ξ_flow t l)⁻¹) +
        ∑ j : Fin m, (ξ_flow t k - x j)⁻¹ := by
    have hstat_k := (satisfiesStationaryRelation_iff x (ξ_flow t)).mp hstat k
    have hrhs : ∑ l ∈ Finset.univ.erase k, (ξ_flow t k - ξ_flow t l)⁻¹ =
        (1 / 2 : ℂ) * ∑ j : Fin m, (ξ_flow t k - x j)⁻¹ := by
      rw [hstat_k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum, hrhs]; ring
  exact ⟨h1 ▸ hξ_deriv, h2 ▸ hξ_deriv⟩

end CalogeroMoser

section Witnesses

private lemma hasDerivAt_circleLoewner_sqrt {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s ↦ (√(1 - s) : ℂ)) ((-(1 / (2 * √(1 - t))) : ℝ) : ℂ) t := by
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.ne'
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    have h1 := (hasDerivAt_id t).neg.const_add (1 : ℝ)
    simpa [sub_eq_add_neg] using h1
  have hsqrt : HasDerivAt (fun s : ℝ ↦ √(1 - s)) (1 / (2 * √(1 - t)) * (-1)) t :=
    (Real.hasDerivAt_sqrt hne).comp t hsub
  exact hsqrt.ofReal_comp.congr_deriv (by push_cast; ring)

/-- Non-vacuity witness (`m = 2, d = 1`, `ν = ![1/4, 1/4]`): the circle Loewner driving points
`x_0(t) = -√(1 - t)`, `x_1(t) = √(1 - t)` with `ξ_0(t) = 0` satisfy the multichordal Loewner
ODE for `x` on `t < 1`. -/
theorem witness_circleLoewner_x_hasDerivAt {t : ℝ} (ht : t < 1) (j : Fin 2) :
    HasDerivAt (fun s ↦ ![- (√(1 - s) : ℂ), (√(1 - s) : ℂ)] j)
      (interactionTerm ![- (√(1 - t) : ℂ), (√(1 - t) : ℂ)] ![0] j * (1 / 4 : ℂ) +
        ∑ k ∈ Finset.univ.erase j, 2 * (1 / 4 : ℂ) /
          (![- (√(1 - t) : ℂ), (√(1 - t) : ℂ)] j - ![- (√(1 - t) : ℂ), (√(1 - t) : ℂ)] k)) t := by
  have hpos : 0 < √(1 - t) := Real.sqrt_pos.mpr (sub_pos.mpr ht)
  have hsq : (√(1 - t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hderiv_pos := hasDerivAt_circleLoewner_sqrt ht
  have hderiv_neg := hderiv_pos.neg
  have hsqrt_sq : (√(1 - t) : ℂ) ^ 2 = ((1 - t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_pos.mpr ht).le]
  fin_cases j
  · have hrhs : interactionTerm ![- (√(1 - t) : ℂ), (√(1 - t) : ℂ)] ![0] 0 * (1 / 4 : ℂ) +
        ∑ k ∈ Finset.univ.erase 0, 2 * (1 / 4 : ℂ) /
          (![- (√(1 - t) : ℂ), (√(1 - t) : ℂ)] 0 - ![- (√(1 - t) : ℂ), (√(1 - t) : ℂ)] k) =
        (-((-(1 / (2 * √(1 - t))) : ℝ) : ℂ)) := by
      rw [interactionTerm_def, Fin.sum_univ_one,
        show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide]
      simp only [Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [hsq]; ring
    exact hrhs ▸ hderiv_neg
  · have hrhs : interactionTerm ![- (√(1 - t) : ℂ), (√(1 - t) : ℂ)] ![0] 1 * (1 / 4 : ℂ) +
        ∑ k ∈ Finset.univ.erase 1, 2 * (1 / 4 : ℂ) /
          (![- (√(1 - t) : ℂ), (√(1 - t) : ℂ)] 1 - ![- (√(1 - t) : ℂ), (√(1 - t) : ℂ)] k) =
        ((-(1 / (2 * √(1 - t))) : ℝ) : ℂ) := by
      rw [interactionTerm_def, Fin.sum_univ_one,
        show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide]
      simp only [Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [hsq]; ring
    exact hrhs ▸ hderiv_pos

/-- Non-vacuity witness (`m = 2, d = 1`, `ν = ![1/4, 1/4]`): the stationary pole `ξ_0(t) = 0`
satisfies the multichordal Loewner ODE for `ξ` and stays fixed (`0`). -/
theorem witness_circleLoewner_xi_hasDerivAt (t : ℝ) (k : Fin 1) :
    HasDerivAt (fun _ : ℝ ↦ (![(0 : ℂ)] : Fin 1 → ℂ) k)
      (∑ j : Fin 2, 2 * (1 / 4 : ℂ) /
        ((![(0 : ℂ)] : Fin 1 → ℂ) k - ![- (√(1 - t) : ℂ), (√(1 - t) : ℂ)] j)) t := by
  have hk : k = 0 := Subsingleton.elim k 0
  subst hk
  have hrhs : ∑ j : Fin 2, 2 * (1 / 4 : ℂ) /
      ((![(0 : ℂ)] : Fin 1 → ℂ) 0 - ![- (√(1 - t) : ℂ), (√(1 - t) : ℂ)] j) = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub,
      div_neg]
    ring
  rw [hrhs, Matrix.cons_val_fin_one]
  exact hasDerivAt_const t (0 : ℂ)

/-- Non-vacuity witness: the circle Loewner driving flow solves the Calogero–Moser equation for
`x` on `t < 1`. -/
theorem witness_circleLoewner_calogeroMoser_x {t : ℝ} (ht : t < 1) (j : Fin 2) :
    HasDerivAt (fun s ↦ ![- (√(1 - s) : ℂ), (√(1 - s) : ℂ)] j)
      ((∑ k ∈ Finset.univ.erase j,
          (![- (√(1 - t) : ℂ), (√(1 - t) : ℂ)] j -
            ![- (√(1 - t) : ℂ), (√(1 - t) : ℂ)] k)⁻¹) -
        ∑ k : Fin 1,
          (![- (√(1 - t) : ℂ), (√(1 - t) : ℂ)] j - (![(0 : ℂ)] : Fin 1 → ℂ) k)⁻¹) t :=
  calogeroMoser_x_deriv (witness_circleLoewner_x_hasDerivAt ht j)

/-- Non-vacuity witness: `ξ_0(t) = 0` solves the stationary Calogero–Moser equation for `ξ`
relative to `![-√(1 - t), √(1 - t)]`. -/
theorem witness_circleLoewner_calogeroMoser_xi (t : ℝ) (k : Fin 1) :
    HasDerivAt (fun _ : ℝ ↦ (![(0 : ℂ)] : Fin 1 → ℂ) k)
      (∑ l ∈ Finset.univ.erase k,
        ((![(0 : ℂ)] : Fin 1 → ℂ) k - (![(0 : ℂ)] : Fin 1 → ℂ) l)⁻¹) t := by
  have hstat : SatisfiesStationaryRelation ![- (√(1 - t) : ℂ), (√(1 - t) : ℂ)] ![0] := by
    rw [satisfiesStationaryRelation_iff]
    intro a; have ha : a = 0 := Subsingleton.elim a 0; subst ha
    rw [Fin.sum_univ_two, show (Finset.univ : Finset (Fin 1)).erase 0 = ∅ by decide,
      Finset.sum_empty]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub,
      inv_neg]
    ring
  exact (calogeroMoser_xi_deriv hstat (witness_circleLoewner_xi_hasDerivAt t k)).1

end Witnesses

end Complex.RationalCritical
