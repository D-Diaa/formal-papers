/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Bernstein–Szegő Exact Weighted Chebyshev Theorem

Develops the Bernstein–Szegő weight `Polynomial.bernsteinSzegoWeight` and extremal polynomial
`Polynomial.bernsteinSzegoPoly` on `[-1, 1]`, establishes equioscillation at `n + 1` nodes in
`[0, π]` whenever `q(exp (I * θ))` admits a continuous argument vanishing at `0` and `π`, constructs
such a continuous argument for any real polynomial `q` with `0 < q.eval 0` and no complex roots in
the closed unit disk `‖z‖ ≤ 1`, and proves the exact Bernstein–Szegő weighted Chebyshev theorem:
the infimum of `sSup ((fun x ↦ |v_q(x)| * |P.eval x|) '' [-1, 1])` over monic degree-`n` `P`
equals `(q(0) * 2 ^ (n - 1))⁻¹`.

## Main declarations

* `Polynomial.bernsteinSzegoWeight`, `Polynomial.bernsteinSzegoWeight_def`,
  `Polynomial.bernsteinSzegoWeight_one`, `Polynomial.bernsteinSzegoWeight_nonneg`,
  `Polynomial.bernsteinSzegoWeight_cos`, `Polynomial.continuousOn_bernsteinSzegoWeight`:
  the Bernstein–Szegő weight `v_q(x) = ‖q(exp (I * arccos x))‖⁻¹` and its regularity API.
* `Polynomial.bernsteinSzegoPoly`, `Polynomial.bernsteinSzegoPoly_def`,
  `Polynomial.bernsteinSzegoPoly_zero_poly`, `Polynomial.bernsteinSzegoPoly_monic_and_natDegree`,
  `Polynomial.bernsteinSzegoWeight_mul_bernsteinSzegoPoly_cos`,
  `Polynomial.bernsteinSzegoPoly_equioscillation`:
  the extremal Bernstein–Szegő polynomial and its `(n + 1)`-node equioscillation.
* `Polynomial.sSup_bernsteinSzegoWeight_mul_bernsteinSzegoPoly`,
  `Polynomial.le_sSup_bernsteinSzegoWeight_mul`,
  `Polynomial.sInf_sSup_bernsteinSzegoWeight_eq`:
  exact Bernstein–Szegő weighted Chebyshev theorem in continuous-argument form.
* `Polynomial.exists_continuousOn_arg_of_aeval_ne_zero`,
  `Polynomial.sInf_sSup_bernsteinSzegoWeight_eq_of_ball`,
  `Polynomial.sInf_sSup_bernsteinSzegoWeight_one`:
  continuous-argument lifting from root-freeness on `‖z‖ ≤ 1`, exact Bernstein–Szegő theorem in
  closed-unit-disk form, and the non-vacuity witness `q = 1`.
-/

public section

noncomputable section

open scoped Real

namespace Polynomial

open Real

private def intervalSup (w : ℝ → ℝ) (P : ℝ[X]) : ℝ :=
  sSup ((fun x : ℝ ↦ |w x| * |P.eval x|) '' Set.Icc (-1 : ℝ) 1)

private def intervalChebyshevInf (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  sInf ((fun P : ℝ[X] ↦ intervalSup w P) '' { P : ℝ[X] | P.Monic ∧ P.natDegree = n })

private lemma intervalSup_nonneg (w : ℝ → ℝ) (P : ℝ[X]) : 0 ≤ intervalSup w P :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ mul_nonneg (abs_nonneg _) (abs_nonneg _)

private lemma abs_mul_eval_le_intervalSup {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc (-1 : ℝ) 1)) (P : ℝ[X]) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |w x * P.eval x| ≤ intervalSup w P := by
  have hcont : ContinuousOn (fun t : ℝ ↦ |w t| * |P.eval t|) (Set.Icc (-1 : ℝ) 1) :=
    hw.abs.mul P.continuous.continuousOn.abs
  rw [abs_mul]
  exact le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove ⟨x, hx, rfl⟩

private lemma intervalSup_le_of_forall {w : ℝ → ℝ} {P : ℝ[X]} {M : ℝ}
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |w x * P.eval x| ≤ M) : intervalSup w P ≤ M := by
  refine csSup_le ⟨|w 0| * |P.eval 0|, 0, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [← abs_mul]
  exact h x hx

private lemma le_intervalSup_of_mem {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc (-1 : ℝ) 1))
    {P : ℝ[X]} {x M : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hM : M ≤ |w x * P.eval x|) :
    M ≤ intervalSup w P :=
  hM.trans (abs_mul_eval_le_intervalSup hw P hx)

private lemma intervalChebyshevInf_le (w : ℝ → ℝ) {P : ℝ[X]} (hPm : P.Monic) {n : ℕ}
    (hPn : P.natDegree = n) : intervalChebyshevInf w n ≤ intervalSup w P :=
  csInf_le ⟨0, fun _ ⟨Q, _, hQ⟩ ↦ hQ ▸ intervalSup_nonneg w Q⟩ ⟨P, ⟨hPm, hPn⟩, rfl⟩

private lemma le_intervalChebyshevInf (w : ℝ → ℝ) (n : ℕ) {M : ℝ}
    (h : ∀ P : ℝ[X], P.Monic → P.natDegree = n → M ≤ intervalSup w P) :
    M ≤ intervalChebyshevInf w n := by
  refine le_csInf ⟨intervalSup w (X ^ n), X ^ n, ⟨monic_X_pow n, natDegree_X_pow n⟩, rfl⟩ ?_
  rintro _ ⟨P, ⟨hPm, hPn⟩, rfl⟩
  exact h P hPm hPn

/-- The Bernstein–Szegő weight `v_q(x) = ‖q(exp (I * arccos x))‖⁻¹` for `q : ℝ[X]`. -/
def bernsteinSzegoWeight (q : ℝ[X]) (x : ℝ) : ℝ :=
  ‖aeval (Complex.exp (Complex.I * arccos x)) q‖⁻¹

/-- Definitional unfolding of `Polynomial.bernsteinSzegoWeight`. -/
theorem bernsteinSzegoWeight_def (q : ℝ[X]) (x : ℝ) :
    bernsteinSzegoWeight q x = ‖aeval (Complex.exp (Complex.I * arccos x)) q‖⁻¹ := by
  rfl

/-- For `q = 1`, `bernsteinSzegoWeight 1 x = 1`. -/
@[simp, grind =]
theorem bernsteinSzegoWeight_one (x : ℝ) : bernsteinSzegoWeight 1 x = 1 := by
  simp [bernsteinSzegoWeight_def]

/-- `bernsteinSzegoWeight q` is everywhere nonnegative. -/
theorem bernsteinSzegoWeight_nonneg (q : ℝ[X]) (x : ℝ) : 0 ≤ bernsteinSzegoWeight q x :=
  inv_nonneg.mpr (norm_nonneg _)

/-- On `θ ∈ [0, π]`, `bernsteinSzegoWeight q (cos θ) = ‖aeval (exp (I * θ)) q‖⁻¹`. -/
theorem bernsteinSzegoWeight_cos {q : ℝ[X]} {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) :
    bernsteinSzegoWeight q (cos θ) = ‖aeval (Complex.exp (Complex.I * θ)) q‖⁻¹ := by
  rw [bernsteinSzegoWeight_def, arccos_cos hθ.1 hθ.2]

/-- Continuity of `bernsteinSzegoWeight q` on `[-1, 1]` whenever `q` has no zeros on the upper
unit semicircle `{exp (I * θ) : θ ∈ [0, π]}`. -/
theorem continuousOn_bernsteinSzegoWeight {q : ℝ[X]}
    (hq : ∀ θ ∈ Set.Icc (0 : ℝ) π, aeval (Complex.exp (Complex.I * θ)) q ≠ 0) :
    ContinuousOn (bernsteinSzegoWeight q) (Set.Icc (-1 : ℝ) 1) := by
  have hcont_exp : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * arccos x) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).comp continuous_arccos)
  exact (q.continuous_aeval.comp hcont_exp).norm.continuousOn.inv₀ fun x _ ↦
    norm_ne_zero_iff.mpr (hq (arccos x) ⟨arccos_nonneg x, arccos_le_pi x⟩)

/-- The Bernstein–Szegő polynomial of degree `n` associated to `q : ℝ[X]`:
`(q(0) * 2^(n - 1))⁻¹ * ∑ j ∈ range (q.natDegree + 1), q.coeff j * T ℝ (n - j)`. -/
def bernsteinSzegoPoly (q : ℝ[X]) (n : ℕ) : ℝ[X] :=
  C ((q.eval 0 * (2 : ℝ) ^ (n - 1))⁻¹) *
    ∑ j ∈ Finset.range (q.natDegree + 1), C (q.coeff j) * Chebyshev.T ℝ (n - j)

/-- Definitional unfolding of `Polynomial.bernsteinSzegoPoly`. -/
theorem bernsteinSzegoPoly_def (q : ℝ[X]) (n : ℕ) :
    bernsteinSzegoPoly q n =
      C ((q.eval 0 * (2 : ℝ) ^ (n - 1))⁻¹) *
        ∑ j ∈ Finset.range (q.natDegree + 1), C (q.coeff j) * Chebyshev.T ℝ (n - j) := by
  rfl

/-- For the zero polynomial, `bernsteinSzegoPoly 0 n = 0`. -/
@[simp, grind =]
theorem bernsteinSzegoPoly_zero_poly (n : ℕ) : bernsteinSzegoPoly 0 n = 0 := by
  simp [bernsteinSzegoPoly_def]

/-- For `q(0) ≠ 0` and `n > q.natDegree`, `bernsteinSzegoPoly q n` is monic of degree `n`. -/
theorem bernsteinSzegoPoly_monic_and_natDegree {q : ℝ[X]} (hq0 : q.eval 0 ≠ 0) {n : ℕ}
    (hn : q.natDegree < n) :
    (bernsteinSzegoPoly q n).Monic ∧ (bernsteinSzegoPoly q n).natDegree = n := by
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn)
  let S : ℝ[X] :=
    ∑ j ∈ Finset.range (q.natDegree + 1), C (q.coeff j) * Chebyshev.T ℝ (n - j)
  let tail :=
    ∑ j ∈ (Finset.range (q.natDegree + 1)).erase 0, C (q.coeff j) * Chebyshev.T ℝ (n - j)
  have hsplit : S = C (q.coeff 0) * Chebyshev.T ℝ n + tail := by
    have h0 : (0 : ℕ) ∈ Finset.range (q.natDegree + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    dsimp [S, tail]; rw [← Finset.add_sum_erase _ _ h0]; simp
  have htail_deg : tail.degree < (n : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j hj ↦ ?_
    have hj_pos : 0 < j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
    have hj_lt : j ≤ n :=
      Nat.le_of_lt ((Finset.mem_range.mp (Finset.mem_erase.mp hj).2).trans_le hn)
    have hdeg_le :
        (C (q.coeff j) * Chebyshev.T ℝ (n - j)).degree ≤ ((n - j : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      have hT : (Chebyshev.T ℝ (n - j)).degree = ((n - j : ℕ) : WithBot ℕ) := by
        rw [show ((n : ℤ) - (j : ℤ)) = ((n - j : ℕ) : ℤ) from (Int.ofNat_sub hj_lt).symm,
          Chebyshev.degree_T, Int.natAbs_natCast]
      rw [hT]; simpa using add_le_add (Polynomial.degree_C_le (a := q.coeff j)) le_rfl
    exact hdeg_le.trans_lt (WithBot.coe_lt_coe.mpr (Nat.sub_lt hn1 hj_pos))
  have hq_coeff0 : q.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  have hT_deg : (C (q.coeff 0) * Chebyshev.T ℝ n).degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_C_mul hq_coeff0, Chebyshev.degree_T, Int.natAbs_natCast]
  have hlt_deg : tail.degree < (C (q.coeff 0) * Chebyshev.T ℝ n).degree :=
    htail_deg.trans_eq hT_deg.symm
  have hS_deg : S.degree = (n : WithBot ℕ) := by
    rw [hsplit]; exact (Polynomial.degree_add_eq_left_of_degree_lt hlt_deg).trans hT_deg
  have hS_lead : S.leadingCoeff = q.coeff 0 * (2 : ℝ) ^ (n - 1) := by
    rw [hsplit, add_comm, Polynomial.leadingCoeff_add_of_degree_lt hlt_deg,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Chebyshev.leadingCoeff_T ℝ n]
    simp
  have hc_ne : q.eval 0 * (2 : ℝ) ^ (n - 1) ≠ 0 :=
    mul_ne_zero hq0 (pow_ne_zero _ two_ne_zero)
  rw [bernsteinSzegoPoly_def]
  change (C ((q.eval 0 * (2 : ℝ) ^ (n - 1))⁻¹) * S).Monic ∧
    (C ((q.eval 0 * (2 : ℝ) ^ (n - 1))⁻¹) * S).natDegree = n
  refine ⟨?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hS_lead,
      Polynomial.coeff_zero_eq_eval_zero, inv_mul_cancel₀ hc_ne]
  · rw [Polynomial.natDegree_C_mul (inv_ne_zero hc_ne),
      Polynomial.natDegree_eq_of_degree_eq_some hS_deg]

private lemma re_ofReal_mul_exp_ofReal_mul_I (a t : ℝ) :
    ((a : ℂ) * Complex.exp ((t : ℂ) * Complex.I)).re = a * Real.cos t := by
  rw [Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero]

/-- Pointwise cosine identity for `bernsteinSzegoWeight q * bernsteinSzegoPoly q n`:
if `q(exp (I * θ)) = ‖q(exp (I * θ))‖ * exp (I * φ) ≠ 0`, then
`v_q(cos θ) * P_n(cos θ) = (q(0) * 2 ^ (n - 1))⁻¹ * cos (n * θ - φ)`. -/
theorem bernsteinSzegoWeight_mul_bernsteinSzegoPoly_cos {q : ℝ[X]}
    {n : ℕ} (hn : q.natDegree < n) {θ φ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π)
    (hqθ : aeval (Complex.exp (Complex.I * θ)) q ≠ 0)
    (harg : aeval (Complex.exp (Complex.I * θ)) q =
      ‖aeval (Complex.exp (Complex.I * θ)) q‖ * Complex.exp (Complex.I * φ)) :
    bernsteinSzegoWeight q (cos θ) * (bernsteinSzegoPoly q n).eval (cos θ) =
      (q.eval 0 * (2 : ℝ) ^ (n - 1))⁻¹ * cos (n * θ - φ) := by
  have hq_exp : aeval (Complex.exp (Complex.I * θ)) q =
      ∑ j ∈ Finset.range (q.natDegree + 1),
        (q.coeff j : ℂ) * Complex.exp (Complex.I * (j * θ)) := by
    rw [aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [← Complex.exp_nat_mul]
    congr 2; ring
  have hsum_re :
      (∑ j ∈ Finset.range (q.natDegree + 1),
          q.coeff j * (Chebyshev.T ℝ (n - j)).eval (cos θ)) =
        (Complex.exp (Complex.I * (n * θ)) *
          star (aeval (Complex.exp (Complex.I * θ)) q)).re := by
    rw [hq_exp, star_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n := Nat.le_of_lt ((Finset.mem_range.mp hj).trans_le hn)
    rw [Chebyshev.T_real_cos, Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast, neg_mul]
    have hmul :
        Complex.exp (Complex.I * ((n : ℂ) * (θ : ℂ))) *
            ((q.coeff j : ℂ) * Complex.exp (-(Complex.I * ((j : ℂ) * (θ : ℂ))))) =
          (q.coeff j : ℂ) *
            Complex.exp (((((n - j : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast [Nat.cast_sub hj_le]; ring
    rw [hmul, re_ofReal_mul_exp_ofReal_mul_I, ← Int.ofNat_sub hj_le, Int.cast_natCast]
  have hprod_re :
      (Complex.exp (Complex.I * (n * θ)) * star (aeval (Complex.exp (Complex.I * θ)) q)).re =
        ‖aeval (Complex.exp (Complex.I * θ)) q‖ * cos (n * θ - φ) := by
    have hmul :
        Complex.exp (Complex.I * ((n : ℂ) * (θ : ℂ))) *
            star (aeval (Complex.exp (Complex.I * (θ : ℂ))) q) =
          (‖aeval (Complex.exp (Complex.I * (θ : ℂ))) q‖ : ℂ) *
            Complex.exp (((n * θ - φ : ℝ) : ℂ) * Complex.I) := by
      nth_rw 1 [harg]
      rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hmul, re_ofReal_mul_exp_ofReal_mul_I]
  rw [bernsteinSzegoWeight_cos hθ, bernsteinSzegoPoly_def, eval_mul, eval_C]
  have heval_sum :
      (∑ j ∈ Finset.range (q.natDegree + 1),
          C (q.coeff j) * Chebyshev.T ℝ (n - j)).eval (cos θ) =
        ∑ j ∈ Finset.range (q.natDegree + 1),
          q.coeff j * (Chebyshev.T ℝ (n - j)).eval (cos θ) := by
    rw [← coe_evalRingHom, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [heval_sum, hsum_re, hprod_re]
  have hnorm_ne : ‖aeval (Complex.exp (Complex.I * θ)) q‖ ≠ 0 := norm_ne_zero_iff.mpr hqθ
  rw [← mul_assoc, mul_comm _ ((q.eval 0 * (2 : ℝ) ^ (n - 1))⁻¹), mul_assoc,
    ← mul_assoc _ ‖aeval (Complex.exp (Complex.I * θ)) q‖,
    inv_mul_cancel₀ hnorm_ne, one_mul]

/-- Existence of `n + 1` equioscillation nodes `0 = θ₀ < θ₁ < ... < θₙ = π` for
`bernsteinSzegoPoly q n` when `q(exp (I * θ))` admits a continuous argument on `[0, π]` vanishing
at `0` and `π`. -/
theorem bernsteinSzegoPoly_equioscillation {q : ℝ[X]}
    {n : ℕ} (hn : q.natDegree < n) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) π)) (hφ0 : φ 0 = 0) (hφpi : φ π = 0)
    (hq_arg : ∀ θ ∈ Set.Icc (0 : ℝ) π,
      aeval (Complex.exp (Complex.I * θ)) q ≠ 0 ∧
      aeval (Complex.exp (Complex.I * θ)) q =
        ‖aeval (Complex.exp (Complex.I * θ)) q‖ * Complex.exp (Complex.I * φ θ)) :
    ∃ θ : Fin (n + 1) → ℝ, StrictMono θ ∧ θ 0 = 0 ∧
      θ ⟨n, Nat.lt_succ_self n⟩ = π ∧
      ∀ k : Fin (n + 1),
        bernsteinSzegoWeight q (cos (θ k)) * (bernsteinSzegoPoly q n).eval (cos (θ k)) =
          (-1 : ℝ) ^ (k : ℕ) * (q.eval 0 * (2 : ℝ) ^ (n - 1))⁻¹ := by
  let f : ℝ → ℝ := fun t ↦ (n : ℝ) * t - φ t
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) π) :=
    (continuous_const.mul continuous_id).continuousOn.sub hφ_cont
  have hf0 : f 0 = 0 := by simp [f, hφ0]
  have hfpi : f π = (n : ℝ) * π := by simp [f, hφpi]
  have hbuild : ∀ m : ℕ, m ≤ n →
      ∃ θ : ℕ → ℝ, (∀ i j, i < j → j ≤ m → θ i < θ j) ∧
        θ 0 = 0 ∧ (m = n → θ n = π) ∧
        ∀ j ≤ m, θ j ∈ Set.Icc (0 : ℝ) π ∧ f (θ j) = (j : ℝ) * π := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun _ ↦ 0, fun i j hij hj ↦ absurd hij (by omega), rfl,
        fun h0 ↦ absurd h0 (by omega), fun j hj ↦ ?_⟩
      obtain rfl := Nat.le_zero.mp hj
      exact ⟨⟨le_rfl, pi_pos.le⟩, by simp [hf0]⟩
    | succ m ih =>
      obtain ⟨θ_prev, hmono_prev, h0_prev, _, hprop_prev⟩ := ih (Nat.le_of_succ_le hm)
      have h_extend : ∀ (t : ℝ) (ht_gt : θ_prev m < t) (ht_mem : t ∈ Set.Icc (0 : ℝ) π)
          (ht_eq : f t = ((m + 1 : ℕ) : ℝ) * π) (ht_end : m + 1 = n → t = π),
          ∃ θ : ℕ → ℝ, (∀ i j, i < j → j ≤ m + 1 → θ i < θ j) ∧
            θ 0 = 0 ∧ (m + 1 = n → θ n = π) ∧
            ∀ j ≤ m + 1, θ j ∈ Set.Icc (0 : ℝ) π ∧ f (θ j) = (j : ℝ) * π := by
        intro t ht_gt ht_mem ht_eq ht_end
        refine ⟨fun j ↦ if j ≤ m then θ_prev j else t, ?_, ?_, ?_, ?_⟩
        · intro i j hij hj
          by_cases hjm : j ≤ m
          · have him : i ≤ m := by omega
            simpa [him, hjm] using hmono_prev i j hij hjm
          · have him : i ≤ m := by omega
            have hle_m : θ_prev i ≤ θ_prev m := by
              rcases eq_or_lt_of_le him with rfl | hit
              · exact le_rfl
              · exact (hmono_prev i m hit le_rfl).le
            simp only [him, ↓reduceIte, hjm]
            exact hle_m.trans_lt ht_gt
        · simp [h0_prev]
        · intro hmn; have : ¬ n ≤ m := by omega
          simp [this, ht_end hmn]
        · intro j hj
          by_cases hjm : j ≤ m
          · simpa [hjm] using hprop_prev j hjm
          · have hjm1 : j = m + 1 := by omega
            subst hjm1
            push_cast at ht_eq
            simpa using ⟨ht_mem, ht_eq⟩
      by_cases hmn : m + 1 = n
      · refine h_extend π ?_ ⟨pi_pos.le, le_rfl⟩ (by rw [hfpi, hmn]) (fun _ ↦ rfl)
        refine lt_of_le_of_ne (hprop_prev m le_rfl).1.2 fun heq ↦ ?_
        have hfeq := (hprop_prev m le_rfl).2
        rw [heq, hfpi] at hfeq
        have : m = n := Nat.cast_injective (mul_right_cancel₀ pi_ne_zero hfeq.symm)
        omega
      · have hmem_top : ((m + 1 : ℕ) : ℝ) * π ∈ Set.Icc (f (θ_prev m)) (f π) := by
          rw [(hprop_prev m le_rfl).2, hfpi]
          exact ⟨mul_le_mul_of_nonneg_right (by norm_cast; omega) pi_pos.le,
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) pi_pos.le⟩
        obtain ⟨t_new, ht_new_mem, ht_new_eq⟩ := intermediate_value_Icc
          (hprop_prev m le_rfl).1.2
          (hf_cont.mono (Set.Icc_subset_Icc_left (hprop_prev m le_rfl).1.1)) hmem_top
        have hlt_new : θ_prev m < t_new := by
          refine lt_of_le_of_ne ht_new_mem.1 fun heq ↦ ?_
          have h1 := (hprop_prev m le_rfl).2
          rw [heq, ht_new_eq] at h1
          have : m = m + 1 := Nat.cast_injective (mul_right_cancel₀ pi_ne_zero h1.symm)
          omega
        exact h_extend t_new hlt_new
          ⟨(hprop_prev m le_rfl).1.1.trans ht_new_mem.1, ht_new_mem.2⟩ ht_new_eq
          (fun h ↦ absurd h hmn)
  obtain ⟨θ, hmono, h0, hpi, hprop⟩ := hbuild n le_rfl
  refine ⟨fun k ↦ θ k, fun i j hij ↦ hmono i j hij (Nat.lt_succ_iff.mp j.isLt), h0, hpi rfl,
    fun k ↦ ?_⟩
  have hmem := (hprop k (Nat.lt_succ_iff.mp k.isLt)).1
  have hf_eq := (hprop k (Nat.lt_succ_iff.mp k.isLt)).2
  have hmul := bernsteinSzegoWeight_mul_bernsteinSzegoPoly_cos hn hmem
    (hq_arg (θ k) hmem).1 (hq_arg (θ k) hmem).2
  have hf_cos : cos ((n : ℝ) * θ k - φ (θ k)) = (-1 : ℝ) ^ (k : ℕ) := by
    change cos (f (θ k)) = (-1 : ℝ) ^ (k : ℕ)
    rw [hf_eq, Real.cos_nat_mul_pi]
  rw [hmul, hf_cos, mul_comm]

/-- Sup norm of `bernsteinSzegoPoly q n` against `bernsteinSzegoWeight q` on `[-1, 1]`:
equals `(q.eval 0 * 2 ^ (n - 1))⁻¹`. -/
theorem sSup_bernsteinSzegoWeight_mul_bernsteinSzegoPoly {q : ℝ[X]} (hq0 : 0 < q.eval 0)
    {n : ℕ} (hn : q.natDegree < n) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (hq_arg : ∀ θ ∈ Set.Icc (0 : ℝ) π,
      aeval (Complex.exp (Complex.I * θ)) q ≠ 0 ∧
      aeval (Complex.exp (Complex.I * θ)) q =
        ‖aeval (Complex.exp (Complex.I * θ)) q‖ * Complex.exp (Complex.I * φ θ)) :
    sSup ((fun x : ℝ ↦ |bernsteinSzegoWeight q x| * |(bernsteinSzegoPoly q n).eval x|) ''
      Set.Icc (-1 : ℝ) 1) = (q.eval 0 * (2 : ℝ) ^ (n - 1))⁻¹ := by
  change intervalSup (bernsteinSzegoWeight q) (bernsteinSzegoPoly q n) = _
  have hc_pos : 0 < (q.eval 0 * (2 : ℝ) ^ (n - 1))⁻¹ := by positivity
  refine le_antisymm ?_ ?_
  · refine intervalSup_le_of_forall fun x hx ↦ ?_
    have hθ : arccos x ∈ Set.Icc (0 : ℝ) π := ⟨arccos_nonneg x, arccos_le_pi x⟩
    have hmul := bernsteinSzegoWeight_mul_bernsteinSzegoPoly_cos hn hθ
      (hq_arg (arccos x) hθ).1 (hq_arg (arccos x) hθ).2
    rw [cos_arccos hx.1 hx.2] at hmul
    rw [hmul, abs_mul, abs_of_pos hc_pos]
    exact mul_le_of_le_one_right hc_pos.le (Real.abs_cos_le_one _)
  · have hcont : ContinuousOn (bernsteinSzegoWeight q) (Set.Icc (-1 : ℝ) 1) :=
      continuousOn_bernsteinSzegoWeight fun θ hθ ↦ (hq_arg θ hθ).1
    refine le_intervalSup_of_mem hcont ⟨by norm_num, le_rfl⟩ ?_
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) π := ⟨le_rfl, pi_pos.le⟩
    have hmul := bernsteinSzegoWeight_mul_bernsteinSzegoPoly_cos hn h0
      (hq_arg 0 h0).1 (hq_arg 0 h0).2
    simp only [cos_zero, mul_zero, hφ0, sub_zero, mul_one] at hmul
    rw [hmul, abs_of_pos hc_pos]

/-- **Bernstein–Szegő lower bound**: for every monic polynomial `R` of degree `n > q.natDegree`,
`(q.eval 0 * 2 ^ (n - 1))⁻¹` bounds from below the weighted sup norm of `R` against
`bernsteinSzegoWeight q` on `[-1, 1]`. -/
theorem le_sSup_bernsteinSzegoWeight_mul {q : ℝ[X]} (hq0 : 0 < q.eval 0)
    {n : ℕ} (hn : q.natDegree < n) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) π)) (hφ0 : φ 0 = 0) (hφpi : φ π = 0)
    (hq_arg : ∀ θ ∈ Set.Icc (0 : ℝ) π,
      aeval (Complex.exp (Complex.I * θ)) q ≠ 0 ∧
      aeval (Complex.exp (Complex.I * θ)) q =
        ‖aeval (Complex.exp (Complex.I * θ)) q‖ * Complex.exp (Complex.I * φ θ))
    {R : ℝ[X]} (hRm : R.Monic) (hRn : R.natDegree = n) :
    (q.eval 0 * (2 : ℝ) ^ (n - 1))⁻¹ ≤
      sSup ((fun x : ℝ ↦ |bernsteinSzegoWeight q x| * |R.eval x|) '' Set.Icc (-1 : ℝ) 1) := by
  change _ ≤ intervalSup (bernsteinSzegoWeight q) R
  by_contra hlt
  push Not at hlt
  obtain ⟨θ, hmono, hθ0, hθpi, hequi⟩ :=
    bernsteinSzegoPoly_equioscillation hn hφ_cont hφ0 hφpi hq_arg
  obtain ⟨hPm, hPn⟩ := bernsteinSzegoPoly_monic_and_natDegree hq0.ne' hn
  have hw_cont : ContinuousOn (bernsteinSzegoWeight q) (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_bernsteinSzegoWeight fun t ht ↦ (hq_arg t ht).1
  let P := bernsteinSzegoPoly q n
  let D := P - R
  have hD_deg : D.natDegree < n := by
    by_cases hPR : P = R
    · dsimp [D]; rw [sub_eq_zero.mpr hPR, natDegree_zero]; omega
    · have hlt_deg : D.degree < P.degree :=
        degree_sub_lt_left (by
          rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hPn,
            Polynomial.degree_eq_natDegree hRm.ne_zero, hRn])
          hPm.ne_zero (by rw [hPm.leadingCoeff, hRm.leadingCoeff])
      rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hPn] at hlt_deg
      exact (natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hPR)).mpr hlt_deg
  let x : Fin (n + 1) → ℝ := fun k ↦ cos (θ k)
  have hx_mem : ∀ k, x k ∈ Set.Icc (-1 : ℝ) 1 :=
    fun k ↦ ⟨neg_one_le_cos _, cos_le_one _⟩
  have hθ_mem : ∀ k, θ k ∈ Set.Icc (0 : ℝ) π := fun k ↦
    ⟨hθ0 ▸ hmono.monotone (Fin.zero_le k), hθpi ▸ hmono.monotone (Fin.le_last k)⟩
  have hx_anti : StrictAnti x :=
    fun i j hij ↦ strictAntiOn_cos (hθ_mem i) (hθ_mem j) (hmono hij)
  have hD_sign : ∀ k : Fin (n + 1), 0 < (-1 : ℝ) ^ (k : ℕ) * D.eval (x k) := by
    intro k
    have hv_pos : 0 < bernsteinSzegoWeight q (x k) := by
      rw [show x k = cos (θ k) from rfl, bernsteinSzegoWeight_cos (hθ_mem k)]
      exact inv_pos.mpr (norm_pos_iff.mpr (hq_arg (θ k) (hθ_mem k)).1)
    have hP_val : (-1 : ℝ) ^ (k : ℕ) * (bernsteinSzegoWeight q (x k) * P.eval (x k)) =
        (q.eval 0 * (2 : ℝ) ^ (n - 1))⁻¹ := by
      rw [show x k = cos (θ k) from rfl, hequi k, ← mul_assoc, ← mul_pow,
        show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow, one_mul]
    have hR_val : |(-1 : ℝ) ^ (k : ℕ) * (bernsteinSzegoWeight q (x k) * R.eval (x k))| <
        (q.eval 0 * (2 : ℝ) ^ (n - 1))⁻¹ := by
      rw [abs_mul, abs_neg_one_pow, one_mul]
      exact (abs_mul_eval_le_intervalSup hw_cont R (hx_mem k)).trans_lt hlt
    have hR_lt := (abs_lt.mp hR_val).2
    have hprod : 0 < bernsteinSzegoWeight q (x k) * ((-1 : ℝ) ^ (k : ℕ) * D.eval (x k)) := by
      have hid : bernsteinSzegoWeight q (x k) * ((-1 : ℝ) ^ (k : ℕ) * D.eval (x k)) =
          (-1 : ℝ) ^ (k : ℕ) * (bernsteinSzegoWeight q (x k) * P.eval (x k)) -
            (-1 : ℝ) ^ (k : ℕ) * (bernsteinSzegoWeight q (x k) * R.eval (x k)) := by
        simp only [D, eval_sub]; ring
      linarith
    exact (mul_pos_iff_of_pos_left hv_pos).mp hprod
  have hD_ne : D ≠ 0 := fun h0 ↦ by have h := hD_sign 0; simp [h0] at h
  have hroots : ∀ j : Fin n, ∃ r ∈ Set.Ioo (x j.succ) (x j.castSucc), D.eval r = 0 := by
    intro j
    have hle : x j.succ ≤ x j.castSucc := (hx_anti (Fin.castSucc_lt_succ (i := j))).le
    have h0 := hD_sign j.castSucc
    have h1 := hD_sign j.succ
    have hsign_prod : D.eval (x j.succ) * D.eval (x j.castSucc) < 0 := by
      have hpow : (-1 : ℝ) ^ (j.succ : ℕ) = -((-1 : ℝ) ^ (j.castSucc : ℕ)) := by
        simp [Fin.val_succ, pow_succ]
      have hsq : ((-1 : ℝ) ^ (j.castSucc : ℕ)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have hid : ((-1 : ℝ) ^ (j.castSucc : ℕ) * D.eval (x j.castSucc)) *
          ((-1 : ℝ) ^ (j.succ : ℕ) * D.eval (x j.succ)) =
          -(D.eval (x j.succ) * D.eval (x j.castSucc)) := by
        rw [hpow]
        calc ((-1 : ℝ) ^ (j.castSucc : ℕ) * D.eval (x j.castSucc)) *
              (-((-1 : ℝ) ^ (j.castSucc : ℕ)) * D.eval (x j.succ))
            = -(((-1 : ℝ) ^ (j.castSucc : ℕ)) ^ 2 *
                (D.eval (x j.succ) * D.eval (x j.castSucc))) := by ring
          _ = -(D.eval (x j.succ) * D.eval (x j.castSucc)) := by rw [hsq, one_mul]
      linarith [mul_pos h0 h1]
    by_cases hneg : D.eval (x j.succ) < 0
    · exact intermediate_value_Ioo hle D.continuous.continuousOn ⟨hneg, by nlinarith⟩
    · have hne0 : D.eval (x j.succ) ≠ 0 := fun hz ↦ by simp [hz] at hsign_prod
      exact intermediate_value_Ioo' hle D.continuous.continuousOn
        ⟨by nlinarith, lt_of_le_of_ne (not_lt.mp hneg) hne0.symm⟩
  choose r hr_mem hr_eq using hroots
  have hr_anti : StrictAnti r := fun i j hij ↦ by
    have h2 : x j.castSucc ≤ x i.succ := by
      rcases eq_or_lt_of_le (Fin.succ_le_castSucc_iff.mpr hij) with heq | hlt'
      · simp [heq]
      · exact (hx_anti hlt').le
    exact (hr_mem j).2.trans_le h2 |>.trans (hr_mem i).1
  have hcard_le : n ≤ D.roots.toFinset.card := by
    calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
      _ = (Finset.univ.image r).card := (Finset.card_image_of_injective _ hr_anti.injective).symm
      _ ≤ D.roots.toFinset.card := Finset.card_le_card fun y hy ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        rw [Multiset.mem_toFinset, mem_roots hD_ne, IsRoot]; exact hr_eq j
  have hcard_roots : D.roots.toFinset.card ≤ D.natDegree :=
    (Multiset.toFinset_card_le D.roots).trans (Polynomial.card_roots' D)
  omega

/-- **Bernstein–Szegő exact weighted Chebyshev theorem** (continuous-argument form):
the infimum over monic degree-`n` polynomials of the weighted sup norm against
`bernsteinSzegoWeight q` on `[-1, 1]` equals `(q.eval 0 * 2 ^ (n - 1))⁻¹`. -/
theorem sInf_sSup_bernsteinSzegoWeight_eq {q : ℝ[X]} (hq0 : 0 < q.eval 0)
    {n : ℕ} (hn : q.natDegree < n) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) π)) (hφ0 : φ 0 = 0) (hφpi : φ π = 0)
    (hq_arg : ∀ θ ∈ Set.Icc (0 : ℝ) π,
      aeval (Complex.exp (Complex.I * θ)) q ≠ 0 ∧
      aeval (Complex.exp (Complex.I * θ)) q =
        ‖aeval (Complex.exp (Complex.I * θ)) q‖ * Complex.exp (Complex.I * φ θ)) :
    sInf ((fun P : ℝ[X] ↦
      sSup ((fun x : ℝ ↦ |bernsteinSzegoWeight q x| * |P.eval x|) '' Set.Icc (-1 : ℝ) 1)) ''
      { P : ℝ[X] | P.Monic ∧ P.natDegree = n }) = (q.eval 0 * (2 : ℝ) ^ (n - 1))⁻¹ := by
  change intervalChebyshevInf (bernsteinSzegoWeight q) n = _
  refine le_antisymm ?_ ?_
  · obtain ⟨hPm, hPn⟩ := bernsteinSzegoPoly_monic_and_natDegree hq0.ne' hn
    exact (intervalChebyshevInf_le _ hPm hPn).trans_eq
      (sSup_bernsteinSzegoWeight_mul_bernsteinSzegoPoly hq0 hn hφ0 hq_arg)
  · exact le_intervalChebyshevInf _ n fun R hRm hRn ↦
      le_sSup_bernsteinSzegoWeight_mul hq0 hn hφ_cont hφ0 hφpi hq_arg hRm hRn

private lemma aeval_real_cast (q : ℝ[X]) (x : ℝ) :
    aeval (x : ℂ) q = ((q.eval x : ℝ) : ℂ) := by
  rw [aeval_def, eval₂_eq_sum_range, eval_eq_sum_range, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.coe_algebraMap]

private lemma exp_multiset_sum (s : Multiset ℂ) :
    Complex.exp s.sum = (s.map Complex.exp).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Complex.exp_add, ih]

private lemma continuousOn_multiset_sum {s : Multiset ℂ} {K : Set ℂ}
    {g : ℂ → ℂ → ℂ} (hg : ∀ a ∈ s, ContinuousOn (g a) K) :
    ContinuousOn (fun z ↦ (s.map (fun a ↦ g a z)).sum) K := by
  induction s using Multiset.induction_on with
  | empty => simp [continuousOn_const]
  | @cons a s ih =>
    have h_sum : ContinuousOn (fun z ↦ g a z + (s.map fun b ↦ g b z).sum) K :=
      (hg a (Multiset.mem_cons_self a s)).add
        (ih fun b hb ↦ hg b (Multiset.mem_cons_of_mem hb))
    simpa only [Multiset.map_cons, Multiset.sum_cons] using h_sum

private lemma im_zero_of_continuousOn_mul_two_pi {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (hf0 : f 0 = 0)
    (hf_int : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∃ k : ℤ, f x = k * (2 * π)) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = 0 := by
  have h_no_pi : ∀ y ∈ Set.Icc (-1 : ℝ) 1, f y ≠ π := fun y hy hpi ↦ by
    obtain ⟨k, hk⟩ := hf_int y hy
    have h2k : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast; exact mul_right_cancel₀ pi_ne_zero (by linarith)
    have := Int.cast_injective h2k; omega
  intro x hx
  by_contra hne0
  obtain ⟨k, hk⟩ := hf_int x hx
  have hk0 : k ≠ 0 := fun h ↦ hne0 (by simp [hk, h])
  wlog hk_pos : 0 < k generalizing f k
  · refine this (f := fun t ↦ -f t) hf_cont.neg (by simp [hf0])
      (fun y hy ↦ let ⟨m, hm⟩ := hf_int y hy; ⟨-m, by simp [hm]⟩)
      (fun y hy hpi ↦ by
        obtain ⟨m, hm⟩ := hf_int y hy
        have h2m : ((2 * m : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
          push_cast; exact mul_right_cancel₀ pi_ne_zero (by linarith)
        have := Int.cast_injective h2m; omega)
      (by simp [hne0]) (-k) (by simp [hk]) (by omega) (by omega)
  have hge_pi : π ≤ f x := by
    have : ((1 : ℤ) : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr (by omega)
    rw [hk]; push_cast at this; nlinarith [pi_pos]
  rcases le_or_gt x 0 with hx0 | hx0
  · obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' hx0
      (hf_cont.mono (Set.Icc_subset_Icc hx.1 (by norm_num : (0 : ℝ) ≤ 1)))
      (⟨by rw [hf0]; exact pi_pos.le, hge_pi⟩ : (π : ℝ) ∈ Set.Icc (f 0) (f x))
    exact h_no_pi y ⟨hx.1.trans hy_mem.1, hy_mem.2.trans (by norm_num)⟩ hy_eq
  · obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hx0.le
      (hf_cont.mono (Set.Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 0) hx.2))
      (⟨by rw [hf0]; exact pi_pos.le, hge_pi⟩ : (π : ℝ) ∈ Set.Icc (f 0) (f x))
    exact h_no_pi y ⟨le_trans (by norm_num) hy_mem.1, hy_mem.2.trans hx.2⟩ hy_eq

private lemma eval_pos_of_aeval_ne_zero {q : ℝ[X]} (hq0 : 0 < q.eval 0)
    (hq_no_root : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z q ≠ 0) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < q.eval x := by
  have hne : ∀ x ∈ Set.Icc (-1 : ℝ) 1, q.eval x ≠ 0 := fun x hx h0 ↦ by
    have hnx : ‖(x : ℂ)‖ ≤ 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_le] using hx
    exact hq_no_root x hnx (by rw [aeval_real_cast, h0, Complex.ofReal_zero])
  intro x hx
  by_contra hle
  have hlt : q.eval x < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne x hx)
  rcases le_or_gt x 0 with hx0 | hx0
  · obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hx0
      (q.continuous.continuousOn.mono (Set.Icc_subset_Icc hx.1 (by norm_num : (0 : ℝ) ≤ 1)))
      (⟨hlt.le, hq0.le⟩ : (0 : ℝ) ∈ Set.Icc (q.eval x) (q.eval 0))
    exact hne r ⟨hx.1.trans hr_mem.1, hr_mem.2.trans (by norm_num)⟩ hr_eq
  · obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hx0.le
      (q.continuous.continuousOn.mono (Set.Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 0) hx.2))
      (⟨hlt.le, hq0.le⟩ : (0 : ℝ) ∈ Set.Icc (q.eval x) (q.eval 0))
    exact hne r ⟨le_trans (by norm_num) hr_mem.1, hr_mem.2.trans hx.2⟩ hr_eq

private lemma qC_eq_mul_prod_one_sub_div {q : ℝ[X]} (hq0 : q.eval 0 ≠ 0)
    (hq_no_root : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z q ≠ 0) :
    let qC := q.map (algebraMap ℝ ℂ)
    (∀ a ∈ qC.roots, 1 < ‖a‖) ∧
    ∀ z : ℂ, aeval z q = ((q.eval 0 : ℝ) : ℂ) * (qC.roots.map fun a ↦ 1 - z / a).prod := by
  intro qC
  have hqC_eval : ∀ z : ℂ, qC.eval z = aeval z q := fun z ↦ by rw [aeval_def, eval_map]
  have hqC0 : qC.eval 0 = ((q.eval 0 : ℝ) : ℂ) := by
    rw [hqC_eval, ← Complex.ofReal_zero, aeval_real_cast]
  have hqC_ne : qC ≠ 0 :=
    fun h0 ↦ Complex.ofReal_ne_zero.mpr hq0 (by rw [← hqC0, h0, eval_zero])
  have hprod_z : ∀ z : ℂ,
      qC.eval z = qC.leadingCoeff * (qC.roots.map fun a ↦ z - a).prod := fun z ↦ by
    have hev := congrArg (eval z) (Splits.eq_prod_roots (IsAlgClosed.splits qC))
    simpa [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp_def] using hev
  have h_root_norm : ∀ a ∈ qC.roots, 1 < ‖a‖ := fun a ha ↦ by
    by_contra hle
    exact hq_no_root a (not_lt.mp hle) (by rw [← hqC_eval, (mem_roots hqC_ne).mp ha])
  refine ⟨h_root_norm, fun z ↦ ?_⟩
  have h0 := hprod_z 0
  rw [hqC0] at h0
  have hsplit_prod : (qC.roots.map fun a ↦ z - a).prod =
      (qC.roots.map fun a ↦ (1 - z / a) * (0 - a)).prod := by
    congr 1
    refine Multiset.map_congr rfl fun a ha ↦ ?_
    have ha0 : a ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (h_root_norm a ha))
    rw [zero_sub]; field_simp; ring
  rw [← hqC_eval, hprod_z z, hsplit_prod, Multiset.prod_map_mul]
  calc qC.leadingCoeff * ((qC.roots.map fun a ↦ 1 - z / a).prod *
          (qC.roots.map fun a ↦ 0 - a).prod)
      = (qC.leadingCoeff * (qC.roots.map fun a ↦ 0 - a).prod) *
          (qC.roots.map fun a ↦ 1 - z / a).prod := by ring
    _ = ((q.eval 0 : ℝ) : ℂ) * (qC.roots.map fun a ↦ 1 - z / a).prod := by rw [h0]

/-- If `q : ℝ[X]` has `0 < q.eval 0` and no complex roots in `‖z‖ ≤ 1`,
then `q(exp (I * θ))` admits a continuous argument `φ` on `[0, π]` with `φ 0 = φ π = 0`. -/
theorem exists_continuousOn_arg_of_aeval_ne_zero {q : ℝ[X]} (hq0 : 0 < q.eval 0)
    (hq_no_root : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z q ≠ 0) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Set.Icc (0 : ℝ) π) ∧ φ 0 = 0 ∧ φ π = 0 ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) π,
        aeval (Complex.exp (Complex.I * θ)) q ≠ 0 ∧
        aeval (Complex.exp (Complex.I * θ)) q =
          ‖aeval (Complex.exp (Complex.I * θ)) q‖ * Complex.exp (Complex.I * φ θ) := by
  let c : ℝ := q.eval 0
  let qC : ℂ[X] := q.map (algebraMap ℝ ℂ)
  have hc0_C : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  obtain ⟨h_root_norm, h_factor⟩ := qC_eq_mul_prod_one_sub_div hq0.ne' hq_no_root
  let L : ℂ → ℂ := fun z ↦ (qC.roots.map fun a ↦ Complex.log (1 - z / a)).sum
  have hL_slit : ∀ a ∈ qC.roots, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      1 - z / a ∈ Complex.slitPlane := fun a ha z hz ↦ by
    have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have han : 1 < ‖a‖ := h_root_norm a ha
    have hlt : ‖-(z / a)‖ < 1 := by
      rw [norm_neg, norm_div]
      exact (div_lt_one (lt_trans zero_lt_one han)).mpr (hzn.trans_lt han)
    simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hlt
  have hL_exp : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Complex.exp (L z) = aeval z q / (c : ℂ) := fun z hz ↦ by
    rw [h_factor z, mul_div_cancel_left₀ _ hc0_C]
    simp only [L, exp_multiset_sum, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun a ha ↦
      Complex.exp_log (Complex.slitPlane_ne_zero (hL_slit a ha z hz))
  have hL_cont : ContinuousOn L (Metric.closedBall (0 : ℂ) 1) :=
    continuousOn_multiset_sum fun a ha z hz ↦ ContinuousWithinAt.clog
      ((continuous_const.sub (continuous_id.div_const a)).continuousWithinAt)
      (hL_slit a ha z hz)
  have hL0 : L 0 = 0 := by simp [L, zero_div, sub_zero, Complex.log_one]
  have hq_pos := eval_pos_of_aeval_ne_zero hq0 hq_no_root
  have hL_im_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (L x).im = 0 := by
    have hcont_im : ContinuousOn (fun x : ℝ ↦ (L x).im) (Set.Icc (-1 : ℝ) 1) :=
      Complex.continuous_im.comp_continuousOn
        (hL_cont.comp Complex.continuous_ofReal.continuousOn fun x hx ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] using hx)
    refine im_zero_of_continuousOn_mul_two_pi hcont_im (by simp [hL0]) fun x hx ↦ ?_
    have hx_ball : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_le] using hx
    have hexp := hL_exp x hx_ball
    rw [aeval_real_cast, ← Complex.ofReal_div] at hexp
    have hnorm : ‖Complex.exp (L x)‖ = q.eval x / c := by
      rw [hexp, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hq_pos x hx).le hq0.le)]
    rw [Complex.norm_exp] at hnorm
    have him_eq_one : Complex.exp ((L x).im * Complex.I) = 1 := by
      refine mul_left_cancel₀ (Complex.exp_ne_zero ((L x).re : ℂ)) ?_
      rw [← Complex.exp_add, Complex.re_add_im, hexp, mul_one, ← Complex.ofReal_exp, hnorm]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp him_eq_one
    exact ⟨k, by simpa [Complex.mul_im, Complex.I_re, Complex.I_im] using congrArg Complex.im hk⟩
  let φ : ℝ → ℝ := fun θ ↦ (L (Complex.exp (Complex.I * θ))).im
  have hθ_ball : ∀ θ : ℝ, Complex.exp (Complex.I * θ) ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun θ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, mul_comm, Complex.norm_exp_ofReal_mul_I]
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · exact Complex.continuous_im.comp_continuousOn
      (hL_cont.comp (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn fun θ _ ↦ hθ_ball θ)
  · have h0 : Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = ((1 : ℝ) : ℂ) := by simp
    dsimp only [φ]; rw [h0]; exact hL_im_real 1 ⟨by norm_num, le_rfl⟩
  · have hpi : Complex.exp (Complex.I * (π : ℂ)) = ((-1 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.exp_pi_mul_I, Complex.ofReal_neg, Complex.ofReal_one]
    dsimp only [φ]; rw [hpi]; exact hL_im_real (-1) ⟨le_rfl, by norm_num⟩
  · intro θ _
    have hne : aeval (Complex.exp (Complex.I * θ)) q ≠ 0 :=
      hq_no_root _ (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
    have hL_eval := hL_exp (Complex.exp (Complex.I * θ)) (hθ_ball θ)
    have hsplit : L (Complex.exp (Complex.I * θ)) =
        ((L (Complex.exp (Complex.I * θ))).re : ℂ) + Complex.I * (φ θ : ℂ) := by
      simp only [φ, mul_comm Complex.I]; exact (Complex.re_add_im _).symm
    have h_eq : aeval (Complex.exp (Complex.I * θ)) q =
        ((c * Real.exp (L (Complex.exp (Complex.I * θ))).re : ℝ) : ℂ) *
          Complex.exp (Complex.I * φ θ) := by
      calc aeval (Complex.exp (Complex.I * θ)) q
          = (c : ℂ) * Complex.exp (L (Complex.exp (Complex.I * θ))) := by
              rw [hL_eval, mul_div_cancel₀ _ hc0_C]
        _ = (c : ℂ) * (Complex.exp ((L (Complex.exp (Complex.I * θ))).re : ℂ) *
              Complex.exp (Complex.I * (φ θ : ℂ))) := by
              conv_lhs => rw [hsplit, Complex.exp_add]
        _ = ((c * Real.exp (L (Complex.exp (Complex.I * θ))).re : ℝ) : ℂ) *
              Complex.exp (Complex.I * φ θ) := by
              rw [Complex.ofReal_mul, Complex.ofReal_exp]; ring
    have hnorm : ‖aeval (Complex.exp (Complex.I * θ)) q‖ =
        c * Real.exp (L (Complex.exp (Complex.I * θ))).re := by
      rw [h_eq, norm_mul, show Complex.I * (φ θ : ℂ) = (φ θ : ℂ) * Complex.I from mul_comm _ _,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_pos hq0 (Real.exp_pos _)).le]
    exact ⟨hne, by rw [hnorm]; exact h_eq⟩

/-- **Bernstein–Szegő exact weighted Chebyshev theorem** (root-free closed-unit-disk form):
if `q : ℝ[X]` satisfies `0 < q.eval 0` and has no roots in `{z : ℂ | ‖z‖ ≤ 1}`, then
the infimum over monic degree-`n` polynomials of the weighted sup norm against
`bernsteinSzegoWeight q` on `[-1, 1]` equals `(q.eval 0 * 2 ^ (n - 1))⁻¹` for all
`n > q.natDegree`. -/
theorem sInf_sSup_bernsteinSzegoWeight_eq_of_ball {q : ℝ[X]} (hq0 : 0 < q.eval 0)
    (hq_no_root : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z q ≠ 0) {n : ℕ} (hn : q.natDegree < n) :
    sInf ((fun P : ℝ[X] ↦
      sSup ((fun x : ℝ ↦ |bernsteinSzegoWeight q x| * |P.eval x|) '' Set.Icc (-1 : ℝ) 1)) ''
      { P : ℝ[X] | P.Monic ∧ P.natDegree = n }) = (q.eval 0 * (2 : ℝ) ^ (n - 1))⁻¹ := by
  obtain ⟨φ, hφ_cont, hφ0, hφpi, hq_arg⟩ :=
    exists_continuousOn_arg_of_aeval_ne_zero hq0 hq_no_root
  exact sInf_sSup_bernsteinSzegoWeight_eq hq0 hn hφ_cont hφ0 hφpi hq_arg

/-- Non-vacuity witness for `sInf_sSup_bernsteinSzegoWeight_eq_of_ball`:
for `q = 1` and `n ≥ 1`, the degree-`n` weighted Chebyshev infimum against
`bernsteinSzegoWeight 1` equals `(2 ^ (n - 1))⁻¹`. -/
theorem sInf_sSup_bernsteinSzegoWeight_one {n : ℕ} (hn : 1 ≤ n) :
    sInf ((fun P : ℝ[X] ↦
      sSup ((fun x : ℝ ↦ |bernsteinSzegoWeight 1 x| * |P.eval x|) '' Set.Icc (-1 : ℝ) 1)) ''
      { P : ℝ[X] | P.Monic ∧ P.natDegree = n }) = ((2 : ℝ) ^ (n - 1))⁻¹ := by
  have hn' : (1 : ℝ[X]).natDegree < n := by simpa using Nat.pos_of_ne_zero (by omega)
  simpa using sInf_sSup_bernsteinSzegoWeight_eq_of_ball
    (q := (1 : ℝ[X])) (by simp) (fun z _ ↦ by simp) hn'

end Polynomial

end
