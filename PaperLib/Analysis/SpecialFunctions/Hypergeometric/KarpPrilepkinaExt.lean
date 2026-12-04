module

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.OrthogonalPolynomials.Multiple.Basic
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation

/-!
# Karp–Prilepkina Unit-Argument Hypergeometric Transformation

This module establishes the unit-argument hypergeometric transformation of Karp and Prilepkina,
both in full complex-analytic `HasSum` / `Hypergeometric.generalized` form and in terminating
rational-Pochhammer form:

1. **Algebraic partial-fraction decomposition** (`prod_pochhammer_partial_fraction`): polynomial
   division and Lagrange–Pochhammer partial-fraction expansion of
   `∏ j, (f_j + s)_{m_j} / ∏ q, (b_q + s)_{k_q}` with moment-vanishing identities.
2. **Complex-analytic Karp–Prilepkina transformation** (`Complex.hasSum_karp_prilepkina_lhs`,
   `Complex.karp_prilepkina`): convergence and exact evaluation of
   `_{r+l+1}F_{r+l}(a, f + m, b; f, b + k; 1)` under `0 < (∑ k_q - a - ∑ m_j).re`, non-pole,
   and pole-separation hypotheses.
3. **Terminating specialization and witnesses** (`Hypergeometric.karp_prilepkina_terminating`,
   `Complex.karp_prilepkina_witness_rat`, `Complex.not_karp_prilepkina_at_pole`): specialization to
   `a = -N` with polynomial Pochhammer factors, nontrivial rational witness, and pole-sharpness
   counterexample.

## Main declarations

* `Complex.hasSum_karp_prilepkina_lhs`, `Complex.karp_prilepkina`,
  `Hypergeometric.karp_prilepkina_terminating`, `Complex.karp_prilepkina_witness_rat`,
  `Complex.not_karp_prilepkina_at_pole`.
-/

@[expose] public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology

namespace Hypergeometric

section KarpPrilepkinaAlgebraic

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {c : K} {n : ℕ}
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

private lemma ascPochhammer_shift_div {K : Type*} [Field K] (x : K) (m s : ℕ)
    (hxm : (ascPochhammer K m).eval x ≠ 0) (hxs : (ascPochhammer K s).eval x ≠ 0) :
    (ascPochhammer K s).eval (x + m) / (ascPochhammer K s).eval x =
      (ascPochhammer K m).eval (x + s) / (ascPochhammer K m).eval x := by
  have h1 : (ascPochhammer K m).eval x * (ascPochhammer K s).eval (x + m) =
      (ascPochhammer K s).eval x * (ascPochhammer K m).eval (x + s) := by
    rw [← ascPochhammer_eval_add m s x, Nat.add_comm m s, ascPochhammer_eval_add s m x]
  rw [div_eq_div_iff hxs hxm]
  linear_combination h1

private lemma prod_range_sub_eq_neg_one_pow (n : ℕ) (z t : ℂ) :
    (∏ ν ∈ range n, (t - (z + ν))) = (-1 : ℂ) ^ n * ∏ ν ∈ range n, (z + ν - t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, ih, pow_succ]
    ring

private lemma prod_range_sub_eq_ascPochhammer (n : ℕ) (z t : ℂ) :
    (∏ ν ∈ range n, (z + ν - t)) = (ascPochhammer ℂ n).eval (z - t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, ascPochhammer_succ_eval]
    ring

private lemma prod_range_add_eq_ascPochhammer (n : ℕ) (z s : ℂ) :
    (∏ ν ∈ range n, (z + ν + s)) = (ascPochhammer ℂ n).eval (z + s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, ascPochhammer_succ_eval]
    ring

private lemma degree_prod_range_sub_le (n : ℕ) (z : ℂ) :
    (∏ ν ∈ range n, (C (z + ν) - X)).degree ≤ (n : WithBot ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, Nat.cast_succ]
    refine (degree_mul_le _ _).trans (add_le_add ih ?_)
    exact (degree_sub_le _ _).trans (max_le (degree_C_le.trans (by simp)) (by rw [degree_X]))

private lemma prod_pochhammer_partial_fraction {l' : ℕ} (r : ℕ) (f : Fin r → ℂ) (m : Fin r → ℕ)
    (b : Fin (l' + 1) → ℂ) (k : Fin (l' + 1) → ℕ)
    (hdist : ∀ q₁ q₂ : Fin (l' + 1), ∀ ν₁ < k q₁, ∀ ν₂ < k q₂,
      b q₁ + ν₁ = b q₂ + ν₂ → q₁ = q₂ ∧ ν₁ = ν₂) :
    let K : ℕ := ∑ q : Fin (l' + 1), k q
    let M : ℕ := ∑ j : Fin r, m j
    let P : ℂ[X] := ∏ j : Fin r, ∏ ν ∈ range (m j), (C (f j + ν) - X)
    let D_monic : ℂ[X] := ∏ q : Fin (l' + 1), ∏ ν ∈ range (k q), (X - C (b q + ν))
    let Q : ℂ[X] := (-1 : ℂ) ^ K • (P /ₘ D_monic)
    let R : ℂ[X] := P %ₘ D_monic
    let c : Fin (l' + 1) → ℕ → ℂ := fun q ν ↦
      ((-1 : ℂ) ^ ν / ((ν ! : ℂ) * ((k q - 1 - ν).factorial : ℂ))) *
        ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - b q - ν)) /
          (∏ j ∈ Finset.univ.erase q, (ascPochhammer ℂ (k j)).eval (b j - b q - ν)))
    R.degree < (K : WithBot ℕ) ∧
    (M < K → Q = 0) ∧
    (K ≤ M → Q.natDegree ≤ M - K) ∧
    (∀ j < K - M - 1, ∑ q : Fin (l' + 1), ∑ ν ∈ range (k q), c q ν * (b q + ν) ^ j = 0) ∧
    (∀ s : ℕ, (∀ q : Fin (l' + 1), ∀ ν < k q, b q + ν + s ≠ 0) →
      (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j + s)) /
          (∏ q : Fin (l' + 1), (ascPochhammer ℂ (k q)).eval (b q + s)) =
        Q.eval (-(s : ℂ)) + ∑ q : Fin (l' + 1), ∑ ν ∈ range (k q), c q ν / (b q + ν + s)) := by
  intro K M P D_monic Q R c
  have hD_monic : D_monic.Monic :=
    monic_prod_of_monic _ _ fun q _ ↦ monic_prod_of_monic _ _ fun ν _ ↦ monic_X_sub_C _
  have hD_deg : D_monic.natDegree = K := by
    rw [natDegree_prod_of_monic _ _ fun q _ ↦ monic_prod_of_monic _ _ fun ν _ ↦ monic_X_sub_C _]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [natDegree_prod_of_monic _ _ fun ν _ ↦ monic_X_sub_C _]
    simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
  have hD_eval : ∀ t : ℂ, D_monic.eval t = (-1 : ℂ) ^ K * pochhammerProd b k t := by
    intro t
    rw [pochhammerProd_eq_prod_prod]
    simp only [D_monic, eval_prod, eval_sub, eval_X, eval_C, K, prod_range_sub_eq_neg_one_pow,
      prod_mul_distrib, prod_pow_eq_pow_sum]
  have hP_eval : ∀ t : ℂ, P.eval t = ∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - t) := by
    intro t
    simp only [P, eval_prod, eval_sub, eval_C, eval_X, prod_range_sub_eq_ascPochhammer]
  have hP_deg_le : P.degree ≤ (M : WithBot ℕ) := by
    have hle : ∀ (s : Finset (Fin r)),
        (∏ j ∈ s, ∏ ν ∈ range (m j), (C (f j + ν) - X)).degree ≤
          ((∑ j ∈ s, m j : ℕ) : WithBot ℕ) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | @insert j s hj ih =>
        rw [prod_insert hj, sum_insert hj, Nat.cast_add]
        exact (degree_mul_le _ _).trans (add_le_add (degree_prod_range_sub_le (m j) (f j)) ih)
    exact hle Finset.univ
  have hR_deg : R.degree < (K : WithBot ℕ) := by
    simpa [R, degree_eq_natDegree hD_monic.ne_zero, hD_deg] using degree_modByMonic_lt P hD_monic
  have hdiv_eval : ∀ t : ℂ, P.eval t = Q.eval t * pochhammerProd b k t + R.eval t := by
    intro t
    have h := congrArg (eval t) (modByMonic_add_div P D_monic)
    rw [eval_add, eval_mul, hD_eval t] at h
    have hQ_eval : Q.eval t = (-1 : ℂ) ^ K * (P /ₘ D_monic).eval t := by
      simp only [Q, smul_eq_C_mul, eval_mul, eval_C]
    rw [hQ_eval]
    change R.eval t + (-1 : ℂ) ^ K * pochhammerProd b k t * (P /ₘ D_monic).eval t = P.eval t at h
    linear_combination -h
  have hR_at_pole : ∀ q : Fin (l' + 1), ∀ ν < k q, R.eval (b q + ν) = P.eval (b q + ν) := by
    intro q ν hν
    have hp0 : pochhammerProd b k (b q + ν) = 0 :=
      (pochhammerProd_eq_zero_iff b k (b q + ν)).mpr ⟨q, ν, hν, rfl⟩
    have h := hdiv_eval (b q + ν)
    rw [hp0, mul_zero, zero_add] at h
    exact h.symm
  have hres_eq : ∀ q : Fin (l' + 1), ∀ ν < k q,
      ((-1 : ℂ) ^ (ν + 1) * R.eval (b q + ν)) /
        ((ν.factorial : ℂ) * ((k q - 1 - ν).factorial : ℂ) *
          ∏ j ∈ Finset.univ.erase q, (ascPochhammer ℂ (k j)).eval (b j - b q - ν)) =
      -c q ν := by
    intro q ν hν
    rw [hR_at_pole q ν hν, hP_eval (b q + ν)]
    dsimp only [c]
    have hprod_f : (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - (b q + ν))) =
        ∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - b q - ν) :=
      prod_congr rfl fun j _ ↦ by ring_nf
    rw [hprod_f, pow_succ]
    ring
  refine ⟨hR_deg, ?_, ?_, ?_, ?_⟩
  · intro hMK
    have hlt : P.degree < D_monic.degree := by
      rw [degree_eq_natDegree hD_monic.ne_zero, hD_deg]
      exact hP_deg_le.trans_lt (WithBot.coe_lt_coe.mpr hMK)
    simp [Q, divByMonic_eq_zero_iff hD_monic |>.mpr hlt]
  · intro hKM
    by_cases hdiv0 : P /ₘ D_monic = 0
    · simp [Q, hdiv0]
    · have hP0 : P ≠ 0 := fun h0 ↦ hdiv0 (by simp [h0])
      have hdeg := natDegree_divByMonic P hD_monic
      rw [hD_deg] at hdeg
      have hPnat : P.natDegree ≤ M := by
        rw [degree_eq_natDegree hP0] at hP_deg_le
        exact WithBot.coe_le_coe.mp hP_deg_le
      have hQnat : Q.natDegree ≤ (P /ₘ D_monic).natDegree := by
        simpa [Q] using natDegree_smul_le ((-1 : ℂ) ^ K) (P /ₘ D_monic)
      omega
  · intro j hj
    have hdeg_le : (X ^ j * P).degree ≤ ((j + M : ℕ) : WithBot ℕ) := by
      rw [Nat.cast_add]
      exact (degree_mul_le _ _).trans (add_le_add (degree_X_pow_le j) hP_deg_le)
    have hK_lt : j + M < K - 1 := by
      dsimp only [K, M] at hj ⊢
      omega
    have hq_lt : (X ^ j * P).degree < (K : WithBot ℕ) :=
      hdeg_le.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_of_lt_of_le hK_lt (Nat.sub_le K 1)))
    have hq_coeff : (X ^ j * P).coeff (K - 1) = 0 :=
      coeff_eq_zero_of_degree_lt (hdeg_le.trans_lt (WithBot.coe_lt_coe.mpr hK_lt))
    have hsum := Polynomial.sum_residue_eval_div_pochhammerProd (α := b) (n := k) hdist hq_lt
    rw [hq_coeff, mul_zero] at hsum
    have hneg_sum : ∑ q : Fin (l' + 1), ∑ ν ∈ range (k q), -(c q ν * (b q + ν) ^ j) = 0 := by
      rw [← hsum]
      refine sum_congr rfl fun q _ ↦ sum_congr rfl fun ν hν ↦ ?_
      have hν' : ν < k q := mem_range.mp hν
      have hval : (X ^ j * P).eval (b q + ν) = (b q + ν) ^ j * R.eval (b q + ν) := by
        rw [eval_mul, eval_pow, eval_X, hR_at_pole q ν hν']
      rw [hval, show (-1 : ℂ) ^ (ν + 1) * ((b q + ν) ^ j * R.eval (b q + ν)) /
          ((ν.factorial : ℂ) * ((k q - 1 - ν).factorial : ℂ) *
            ∏ j ∈ Finset.univ.erase q, (ascPochhammer ℂ (k j)).eval (b j - b q - ν)) =
        (b q + ν) ^ j * (((-1 : ℂ) ^ (ν + 1) * R.eval (b q + ν)) /
          ((ν.factorial : ℂ) * ((k q - 1 - ν).factorial : ℂ) *
            ∏ j ∈ Finset.univ.erase q, (ascPochhammer ℂ (k j)).eval (b j - b q - ν))) by ring,
        hres_eq q ν hν']
      ring
    simpa [sum_neg_distrib] using hneg_sum
  · intro s hs
    have hpoch_neg : pochhammerProd b k (-(s : ℂ)) =
        ∏ q : Fin (l' + 1), (ascPochhammer ℂ (k q)).eval (b q + s) := by
      rw [pochhammerProd_eq_prod_prod]
      refine prod_congr rfl fun q _ ↦ ?_
      have hsub : ∀ ν : ℕ, b q + (ν : ℂ) - -(s : ℂ) = b q + ν + s := fun ν ↦ by ring
      simp_rw [hsub, prod_range_add_eq_ascPochhammer]
    have hpoch_ne : pochhammerProd b k (-(s : ℂ)) ≠ 0 := by
      rw [Ne, pochhammerProd_eq_zero_iff]
      rintro ⟨q, ν, hν, heq⟩
      exact hs q ν hν (by linear_combination -heq)
    have hP_neg : P.eval (-(s : ℂ)) = ∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j + s) := by
      rw [hP_eval]
      refine prod_congr rfl fun j _ ↦ ?_
      ring_nf
    have hdiv_s : P.eval (-(s : ℂ)) / pochhammerProd b k (-(s : ℂ)) =
        Q.eval (-(s : ℂ)) + R.eval (-(s : ℂ)) / pochhammerProd b k (-(s : ℂ)) := by
      rw [hdiv_eval (-(s : ℂ)), add_div, mul_div_cancel_right₀ _ hpoch_ne]
    have hz₀ : ∀ q : Fin (l' + 1), ∀ ν < k q, -(s : ℂ) ≠ b q + ν := fun q ν hν heq ↦
      hs q ν hν (by linear_combination -heq)
    have hsum := Polynomial.sum_residue_eval_div_sub_mul_pochhammerProd (α := b) (n := k)
      hdist hz₀ hR_deg
    have hR_div : R.eval (-(s : ℂ)) / pochhammerProd b k (-(s : ℂ)) =
        ∑ q : Fin (l' + 1), ∑ ν ∈ range (k q), c q ν / (b q + ν + s) := by
      have hneg := congrArg Neg.neg hsum
      simp only [neg_div, neg_neg, ← sum_neg_distrib] at hneg
      rw [← hneg]
      refine sum_congr rfl fun q _ ↦ sum_congr rfl fun ν hν ↦ ?_
      have hν' : ν < k q := mem_range.mp hν
      have hsub : b q + (ν : ℂ) - -(s : ℂ) = b q + ν + s := by ring
      rw [hsub]
      have hrearr : -(((-1 : ℂ) ^ (ν + 1) * (R.eval (b q + ν) / (b q + ν + s))) /
          ((ν.factorial : ℂ) * ((k q - 1 - ν).factorial : ℂ) *
            ∏ j ∈ Finset.univ.erase q, (ascPochhammer ℂ (k j)).eval (b j - b q - ν))) =
        -(((-1 : ℂ) ^ (ν + 1) * R.eval (b q + ν)) /
          ((ν.factorial : ℂ) * ((k q - 1 - ν).factorial : ℂ) *
            ∏ j ∈ Finset.univ.erase q, (ascPochhammer ℂ (k j)).eval (b j - b q - ν))) /
          (b q + ν + s) := by ring
      rw [hrearr, hres_eq q ν hν', neg_neg]
    rw [← hP_neg, ← hpoch_neg, hdiv_s, hR_div]

private lemma inv_gamma_sub_natCast (z : ℂ) (μ : ℕ) :
    (Complex.Gamma (z - μ))⁻¹ =
      (-1 : ℂ) ^ μ * (ascPochhammer ℂ μ).eval (1 - z) / Complex.Gamma z := by
  induction μ with
  | zero => simp
  | succ μ ih =>
    by_cases hz : z - ((μ + 1 : ℕ) : ℂ) = 0
    · have hz_eq : z = (μ : ℂ) + 1 := by push_cast at hz; linear_combination hz
      have h0 : (ascPochhammer ℂ (μ + 1)).eval (1 - z) = 0 := by
        rw [show 1 - z = -((μ : ℕ) : ℂ) by rw [hz_eq]; ring]
        exact ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_succ_self μ)
      rw [hz, Complex.Gamma_zero, inv_zero, h0, mul_zero, zero_div]
    · have hadd : z - (μ : ℂ) = (z - ((μ + 1 : ℕ) : ℂ)) + 1 := by push_cast; ring
      have hrec := Complex.Gamma_add_one (z - ((μ + 1 : ℕ) : ℂ)) hz
      rw [← hadd] at hrec
      have hinv : (Complex.Gamma (z - ((μ + 1 : ℕ) : ℂ)))⁻¹ =
          (z - ((μ + 1 : ℕ) : ℂ)) * (Complex.Gamma (z - μ))⁻¹ := by
        rw [hrec, mul_inv, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
      rw [hinv, ih, ascPochhammer_succ_eval, pow_succ]
      have hfac : z - ((μ + 1 : ℕ) : ℂ) = -(1 - z + μ) := by push_cast; ring
      rw [hfac]
      ring

private lemma gamma_sub_natCast_of_ne_zero {z : ℂ} {μ : ℕ}
    (hpoch : (ascPochhammer ℂ μ).eval (1 - z) ≠ 0) :
    Complex.Gamma (z - μ) =
      Complex.Gamma z / ((-1 : ℂ) ^ μ * (ascPochhammer ℂ μ).eval (1 - z)) := by
  induction μ with
  | zero => simp
  | succ μ ih =>
    rw [ascPochhammer_succ_eval] at hpoch
    have hpoch_prev : (ascPochhammer ℂ μ).eval (1 - z) ≠ 0 := left_ne_zero_of_mul hpoch
    have hstep_ne : 1 - z + (μ : ℂ) ≠ 0 := right_ne_zero_of_mul hpoch
    have hz : z - ((μ + 1 : ℕ) : ℂ) ≠ 0 :=
      fun h0 ↦ hstep_ne (by push_cast at h0; linear_combination -h0)
    have hadd : z - (μ : ℂ) = (z - ((μ + 1 : ℕ) : ℂ)) + 1 := by push_cast; ring
    have hrec := Complex.Gamma_add_one (z - ((μ + 1 : ℕ) : ℂ)) hz
    rw [← hadd] at hrec
    have hfac : z - ((μ + 1 : ℕ) : ℂ) = -(1 - z + μ) := by push_cast; ring
    have hsol : Complex.Gamma (z - ((μ + 1 : ℕ) : ℂ)) =
        Complex.Gamma (z - (μ : ℂ)) / (z - ((μ + 1 : ℕ) : ℂ)) :=
      eq_div_of_mul_eq hz (by rw [mul_comm]; exact hrec.symm)
    rw [hsol, hfac, ih hpoch_prev, pow_succ, ascPochhammer_succ_eval]
    field_simp [pow_ne_zero μ (by norm_num : (-1 : ℂ) ≠ 0), hpoch_prev, hstep_ne]

private lemma hasSum_ascPochhammer_div_factorial_mul_neg_pow {a : ℂ} {u : ℕ}
    (ha : a.re + (u : ℝ) < 0) :
    HasSum (fun s : ℕ ↦ ((ascPochhammer ℂ s).eval a / (s ! : ℂ)) * (-(s : ℂ)) ^ u) 0 := by
  induction u using Nat.strong_induction_on generalizing a with
  | ind u ih =>
    cases u with
    | zero =>
      have hgauss := Complex.hasSum_ordinaryHypergeometricCoefficient (a := a) (b := 1) (c := 1)
        (fun n ↦ by rw [add_comm]; exact Nat.cast_add_one_ne_zero n)
        (by simp only [Complex.sub_re, Complex.one_re]; linarith)
      simp only [sub_self, Complex.Gamma_zero, mul_zero, div_zero] at hgauss
      refine hgauss.congr_fun fun s ↦ ?_
      have h1 : (ascPochhammer ℂ s).eval (1 : ℂ) ≠ 0 :=
        ascPochhammer_eval_ne_zero fun j _ ↦ by
          rw [add_comm]; exact Nat.cast_add_one_ne_zero j
      simp only [ordinaryHypergeometricCoefficient, pow_zero, mul_one]
      field_simp [h1]
    | succ u =>
      have hbin : ∀ t : ℕ,
          ((ascPochhammer ℂ (t + 1)).eval a / ((t + 1).factorial : ℂ)) *
              (-(↑(t + 1) : ℂ)) ^ (u + 1) =
            ∑ j ∈ range (u + 1), (-a * (u.choose j : ℂ) * (-1 : ℂ) ^ (u - j)) *
              (((ascPochhammer ℂ t).eval (a + 1) / (t ! : ℂ)) * (-(t : ℂ)) ^ j) := by
        intro t
        have ht1 : ((t : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero t
        have htf : (t ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
        have hpoch : (ascPochhammer ℂ (t + 1)).eval a = a * (ascPochhammer ℂ t).eval (a + 1) :=
          ascPochhammer_eval_succ_left t a
        have hfac : ((t + 1).factorial : ℂ) = ((t : ℂ) + 1) * (t ! : ℂ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hneg_pow : (-(↑(t + 1) : ℂ)) ^ (u + 1) =
            -((t : ℂ) + 1) * (-(t : ℂ) + (-1 : ℂ)) ^ u := by
          rw [pow_succ', show -(↑(t + 1) : ℂ) = -((t : ℂ) + 1) by push_cast; ring,
            show -((t : ℂ) + 1) = -(t : ℂ) + (-1 : ℂ) by ring]
        rw [hpoch, hfac, hneg_pow, add_pow, mul_sum, mul_sum]
        have hfront : (a * (ascPochhammer ℂ t).eval (a + 1) / (((t : ℂ) + 1) * (t ! : ℂ))) *
            (-((t : ℂ) + 1)) = -a * ((ascPochhammer ℂ t).eval (a + 1) / (t ! : ℂ)) := by
          field_simp [ht1, htf]
        refine sum_congr rfl fun j _ ↦ ?_
        calc (a * (ascPochhammer ℂ t).eval (a + 1) / (((t : ℂ) + 1) * (t ! : ℂ))) *
                (-((t : ℂ) + 1) * ((-(t : ℂ)) ^ j * (-1 : ℂ) ^ (u - j) * (u.choose j : ℂ)))
            = ((a * (ascPochhammer ℂ t).eval (a + 1) / (((t : ℂ) + 1) * (t ! : ℂ))) *
                (-((t : ℂ) + 1))) * ((-(t : ℂ)) ^ j * (-1 : ℂ) ^ (u - j) * (u.choose j : ℂ)) := by
                ring
          _ = (-a * ((ascPochhammer ℂ t).eval (a + 1) / (t ! : ℂ))) *
                ((-(t : ℂ)) ^ j * (-1 : ℂ) ^ (u - j) * (u.choose j : ℂ)) := by rw [hfront]
          _ = -a * (u.choose j : ℂ) * (-1 : ℂ) ^ (u - j) *
                (((ascPochhammer ℂ t).eval (a + 1) / (t ! : ℂ)) * (-(t : ℂ)) ^ j) := by ring
      have hsum0 : (0 : ℂ) =
          ∑ j ∈ range (u + 1), (-a * (u.choose j : ℂ) * (-1 : ℂ) ^ (u - j)) * 0 := by
        simp
      have hshift : HasSum (fun t : ℕ ↦
          ((ascPochhammer ℂ (t + 1)).eval a / ((t + 1).factorial : ℂ)) *
            (-(↑(t + 1) : ℂ)) ^ (u + 1)) 0 := by
        rw [hsum0]
        refine (hasSum_sum fun j hj ↦ ?_).congr_fun fun t ↦ hbin t
        have hju : j ≤ u := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hre' : (a + 1).re + (j : ℝ) < 0 := by
          rw [Complex.add_re, Complex.one_re]
          have hjr : (j : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr hju
          push_cast at ha
          linarith
        exact (ih j (Nat.lt_succ_of_le hju) (a := a + 1) hre').mul_left _
      have hback := (hasSum_nat_add_iff
        (f := fun s : ℕ ↦ ((ascPochhammer ℂ s).eval a / (s ! : ℂ)) * (-(s : ℂ)) ^ (u + 1)) 1).mp
        hshift
      simpa only [Finset.sum_range_one, Nat.cast_zero, neg_zero, zero_pow (Nat.succ_ne_zero u),
        mul_zero, add_zero] using hback

private lemma hasSum_partial_fraction_term {a w c : ℂ}
    (hw : ∀ s : ℕ, w + s ≠ 0) (ha : (a : ℂ).re < 1) :
    HasSum (fun s : ℕ ↦ ((ascPochhammer ℂ s).eval a / (s ! : ℂ)) * (c / (w + s)))
      (c * Complex.Gamma (1 - a) * (Complex.Gamma w / Complex.Gamma (w + 1 - a))) := by
  have hgauss := Complex.hasSum_ordinaryHypergeometricCoefficient (a := a) (b := w) (c := w + 1)
    (fun s ↦ by simpa [add_assoc, add_comm, add_left_comm] using hw (s + 1))
    (by simp only [Complex.sub_re, Complex.add_re, Complex.one_re] at ha ⊢; linarith)
  have hw0 : w ≠ 0 := by simpa using hw 0
  have hG : Complex.Gamma (w + 1) = w * Complex.Gamma w := Complex.Gamma_add_one w hw0
  have hlim : (c / w) * (Complex.Gamma (w + 1) * Complex.Gamma (w + 1 - a - w) /
      (Complex.Gamma (w + 1 - a) * Complex.Gamma (w + 1 - w))) =
      c * Complex.Gamma (1 - a) * (Complex.Gamma w / Complex.Gamma (w + 1 - a)) := by
    rw [show w + 1 - a - w = 1 - a by ring, show w + 1 - w = 1 by ring, hG,
      Complex.Gamma_one, mul_one]
    field_simp [hw0]
  rw [← hlim]
  refine (hgauss.mul_left (c / w)).congr_fun fun s ↦ ?_
  have hws : w + (s : ℂ) ≠ 0 := hw s
  have hpw1 : (ascPochhammer ℂ s).eval (w + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero fun j _ ↦ by
      simpa [add_assoc, add_comm, add_left_comm] using hw (j + 1)
  have hsf : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
  have hshift : w * (ascPochhammer ℂ s).eval (w + 1) = (ascPochhammer ℂ s).eval w * (w + s) := by
    rw [← ascPochhammer_eval_succ_left s w, ascPochhammer_succ_eval]
  simp only [ordinaryHypergeometricCoefficient]
  field_simp [hw0, hws, hpw1, hsf]
  linear_combination (ascPochhammer ℂ s).eval a * c * hshift

private lemma hasSum_partial_fraction_aux {ι : Type*} [Fintype ι] (d : ℕ) (w : ι → ℂ)
    (hw : ∀ i : ι, ∀ s : ℕ, w i + s ≠ 0) :
    ∀ (coeff : ι → ℂ) (a : ℂ), (∀ n : ℕ, 1 - a + n ≠ 0) → a.re < (d : ℝ) + 1 →
      (∀ j < d, ∑ i : ι, coeff i * (w i) ^ j = 0) →
      HasSum (fun s : ℕ ↦ ((ascPochhammer ℂ s).eval a / (s ! : ℂ)) * ∑ i : ι, coeff i / (w i + s))
        (Complex.Gamma (1 - a) *
          ∑ i : ι, coeff i * (Complex.Gamma (w i) / Complex.Gamma (w i + 1 - a))) := by
  induction d with
  | zero =>
    intro coeff a _ hare _
    rw [Nat.cast_zero, zero_add] at hare
    have hsum := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦
      hasSum_partial_fraction_term (c := coeff i) (hw i) hare
    have hlim : (∑ i : ι, coeff i * Complex.Gamma (1 - a) *
        (Complex.Gamma (w i) / Complex.Gamma (w i + 1 - a))) =
        Complex.Gamma (1 - a) *
          ∑ i : ι, coeff i * (Complex.Gamma (w i) / Complex.Gamma (w i + 1 - a)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ by ring
    rw [← hlim]
    refine hsum.congr_fun fun s ↦ ?_
    rw [← mul_sum]
  | succ d ih =>
    intro coeff a ha hare hmom
    let coeff' : ι → ℂ := fun i ↦ (a - 1 - w i) * coeff i
    have ha' : ∀ n : ℕ, 1 - (a - 1) + n ≠ 0 := fun n ↦ by
      simpa [show 1 - (a - 1) + (n : ℂ) = 1 - a + ((n + 1 : ℕ) : ℂ) by push_cast; ring] using
        ha (n + 1)
    have hare' : (a - 1).re < (d : ℝ) + 1 := by
      rw [Complex.sub_re, Complex.one_re]
      push_cast at hare
      linarith
    have hmom' : ∀ j < d, ∑ i : ι, coeff' i * (w i) ^ j = 0 := by
      intro j hj
      have hsplit : ∑ i : ι, coeff' i * (w i) ^ j =
          (a - 1) * (∑ i : ι, coeff i * (w i) ^ j) - ∑ i : ι, coeff i * (w i) ^ (j + 1) := by
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        dsimp only [coeff']
        rw [pow_succ]
        ring
      rw [hsplit, hmom j (Nat.lt_succ_of_lt hj), hmom (j + 1) (Nat.succ_lt_succ hj), mul_zero,
        sub_zero]
    have hih := ih coeff' (a - 1) ha' hare' hmom'
    have h1a : 1 - a ≠ 0 := by simpa using ha 0
    have ha1 : a - 1 ≠ 0 := fun h0 ↦ h1a (by linear_combination -h0)
    have hmom0 : ∑ i : ι, coeff i = 0 := by simpa using hmom 0 (Nat.zero_lt_succ d)
    have hterm : ∀ s : ℕ,
        (a - 1)⁻¹ * (((ascPochhammer ℂ s).eval (a - 1) / (s ! : ℂ)) *
          ∑ i : ι, coeff' i / (w i + s)) =
        ((ascPochhammer ℂ s).eval a / (s ! : ℂ)) * ∑ i : ι, coeff i / (w i + s) := by
      intro s
      have hinner : ∑ i : ι, coeff' i / (w i + s) =
          (a - 1 + s) * ∑ i : ι, coeff i / (w i + s) := by
        rw [mul_sum, ← sub_zero (∑ i : ι, (a - 1 + s) * (coeff i / (w i + s))), ← hmom0,
          ← sum_sub_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        have hws : w i + (s : ℂ) ≠ 0 := hw i s
        dsimp only [coeff']
        field_simp [hws]
        ring
      have hpoch : (ascPochhammer ℂ s).eval (a - 1) * (a - 1 + s) =
          (a - 1) * (ascPochhammer ℂ s).eval a := by
        rw [← ascPochhammer_succ_eval s (a - 1), ascPochhammer_eval_succ_left s (a - 1),
          sub_add_cancel]
      have hsf : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
      rw [hinner]
      calc (a - 1)⁻¹ * (((ascPochhammer ℂ s).eval (a - 1) / (s ! : ℂ)) *
              ((a - 1 + s) * ∑ i : ι, coeff i / (w i + s)))
          = ((a - 1)⁻¹ * ((ascPochhammer ℂ s).eval (a - 1) * (a - 1 + s))) / (s ! : ℂ) *
              ∑ i : ι, coeff i / (w i + s) := by ring
        _ = ((a - 1)⁻¹ * ((a - 1) * (ascPochhammer ℂ s).eval a)) / (s ! : ℂ) *
              ∑ i : ι, coeff i / (w i + s) := by rw [hpoch]
        _ = ((ascPochhammer ℂ s).eval a / (s ! : ℂ)) * ∑ i : ι, coeff i / (w i + s) := by
              rw [inv_mul_cancel_left₀ ha1]
    have hlim : (a - 1)⁻¹ * (Complex.Gamma (1 - (a - 1)) *
        ∑ i : ι, coeff' i * (Complex.Gamma (w i) / Complex.Gamma (w i + 1 - (a - 1)))) =
        Complex.Gamma (1 - a) *
          ∑ i : ι, coeff i * (Complex.Gamma (w i) / Complex.Gamma (w i + 1 - a)) := by
      have hG1 : Complex.Gamma (1 - (a - 1)) = (1 - a) * Complex.Gamma (1 - a) := by
        rw [show 1 - (a - 1) = (1 - a) + 1 by ring, Complex.Gamma_add_one (1 - a) h1a]
      rw [hG1, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      dsimp only [coeff']
      by_cases hwi : w i + 1 - a = 0
      · have hwi' : a - 1 - w i = 0 := by linear_combination -hwi
        rw [hwi, hwi']
        simp
      · have hG2 : Complex.Gamma (w i + 1 - (a - 1)) =
            (w i + 1 - a) * Complex.Gamma (w i + 1 - a) := by
          rw [show w i + 1 - (a - 1) = (w i + 1 - a) + 1 by ring,
            Complex.Gamma_add_one (w i + 1 - a) hwi]
        rw [hG2]
        have hneg : a - 1 - w i = -(w i + 1 - a) := by ring
        have hneg_a : a - 1 = -(1 - a) := by ring
        rw [hneg, hneg_a]
        field_simp [h1a, hwi]
    rw [← hlim]
    exact (hih.mul_left (a - 1)⁻¹).congr_fun fun s ↦ (hterm s).symm

end KarpPrilepkinaAlgebraic

end Hypergeometric

section KarpPrilepkinaTheorem

open Filter Finset Polynomial
open scoped Nat Topology

private lemma ascPochhammer_eval_ne_zero_complex {c : ℂ} {n : ℕ}
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer ℂ n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

private lemma finset_erase_eq_map_succAbove {n : ℕ} (q : Fin (n + 1)) :
    Finset.univ.erase q = Finset.univ.map ⟨q.succAbove, Fin.succAbove_right_injective⟩ := by
  ext x
  simp [Finset.mem_map]

/-- **Karp–Prilepkina unit-argument hypergeometric transformation** (`HasSum` form):
for complex parameters `a`, `f = (f_1, ..., f_r)`, `b = (b_1, ..., b_l)` (`l = l' + 1 ≥ 1`), and
multi-indices `m ∈ ℕ^r`, `k ∈ ℕ^l` (`k_q ≥ 1`) with `0 < (∑ k_q - a - ∑ m_j).re`, non-pole
conditions, and pole-separation conditions, the unit-argument `_{r+l+1}F_{r+l}` series converges
to the Karp–Prilepkina finite sum of terminating `_{r+l+1}F_{r+l}` hypergeometric series. -/
theorem Complex.hasSum_karp_prilepkina_lhs {l' r : ℕ} (a : ℂ) (f : Fin r → ℂ)
    (b : Fin (l' + 1) → ℂ) (m : Fin r → ℕ) (k : Fin (l' + 1) → ℕ)
    (hk : ∀ q : Fin (l' + 1), 1 ≤ k q)
    (hre : 0 < ((∑ q : Fin (l' + 1), (k q : ℂ)) - a - ∑ j : Fin r, (m j : ℂ)).re)
    (hdist : ∀ q₁ q₂ : Fin (l' + 1), ∀ ν₁ < k q₁, ∀ ν₂ < k q₂,
      b q₁ + ν₁ = b q₂ + ν₂ → q₁ = q₂ ∧ ν₁ = ν₂)
    (ha : ∀ n : ℕ, 1 - a + n ≠ 0)
    (hf : ∀ j : Fin r, ∀ n : ℕ, f j + n ≠ 0)
    (hb : ∀ q : Fin (l' + 1), ∀ n : ℕ, b q + n ≠ 0)
    (hfb : ∀ q : Fin (l' + 1), ∀ j : Fin r, ∀ s < k q - 1, f j - b q + 1 - k q + s ≠ 0)
    (hbb : ∀ q j : Fin (l' + 1), j ≠ q → ∀ s < k q - 1,
      b j + k j - b q - k q + 1 + s ≠ 0) :
    HasSum
      (Hypergeometric.generalizedCoeff
        (Fin.cons a (Fin.append (fun j : Fin r ↦ f j + m j) b))
        (Fin.append f (fun q : Fin (l' + 1) ↦ b q + k q)) 1)
      (Complex.Gamma (1 - a) *
        ((∏ q : Fin (l' + 1), (ascPochhammer ℂ (k q)).eval (b q)) /
          (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))) *
        ∑ q : Fin (l' + 1),
          (((-1 : ℂ) ^ (k q - 1) *
              (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - b q + 1 - k q)) *
              Complex.Gamma (b q + k q - 1)) /
            (((k q - 1).factorial : ℂ) *
              (∏ j : Fin l', (ascPochhammer ℂ (k (q.succAbove j))).eval
                (b (q.succAbove j) - b q - k q + 1)) *
              Complex.Gamma (b q + k q - a))) *
            Hypergeometric.generalized
              (Fin.cons (-(k q : ℂ) + 1) (Fin.cons (-b q - k q + 1 + a)
                (Fin.append (fun j : Fin r ↦ f j - b q + 1 - k q + m j)
                  (fun j : Fin l' ↦ b (q.succAbove j) - (b q + k q - 1)))))
              (Fin.cons (-b q - k q + 2)
                (Fin.append (fun j : Fin r ↦ f j - b q + 1 - k q)
                  (fun j : Fin l' ↦
                    b (q.succAbove j) + k (q.succAbove j) - (b q + k q - 1)))) 1) := by
  let K : ℕ := ∑ q : Fin (l' + 1), k q
  let M : ℕ := ∑ j : Fin r, m j
  let P : ℂ[X] := ∏ j : Fin r, ∏ ν ∈ range (m j), (C (f j + ν) - X)
  let D_monic : ℂ[X] := ∏ q : Fin (l' + 1), ∏ ν ∈ range (k q), (X - C (b q + ν))
  let Q : ℂ[X] := (-1 : ℂ) ^ K • (P /ₘ D_monic)
  let c : Fin (l' + 1) → ℕ → ℂ := fun q ν ↦
    ((-1 : ℂ) ^ ν / ((ν ! : ℂ) * ((k q - 1 - ν).factorial : ℂ))) *
      ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - b q - ν)) /
        (∏ j ∈ Finset.univ.erase q, (ascPochhammer ℂ (k j)).eval (b j - b q - ν)))
  have h_pf := Hypergeometric.prod_pochhammer_partial_fraction r f m b k hdist
  change _ ∧ (M < K → Q = 0) ∧ (K ≤ M → Q.natDegree ≤ M - K) ∧
    (∀ j < K - M - 1, ∑ q : Fin (l' + 1), ∑ ν ∈ range (k q), c q ν * (b q + ν) ^ j = 0) ∧
    (∀ s : ℕ, (∀ q : Fin (l' + 1), ∀ ν < k q, b q + ν + s ≠ 0) →
      (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j + s)) /
          (∏ q : Fin (l' + 1), (ascPochhammer ℂ (k q)).eval (b q + s)) =
        Q.eval (-(s : ℂ)) + ∑ q : Fin (l' + 1), ∑ ν ∈ range (k q), c q ν / (b q + ν + s)) at h_pf
  obtain ⟨_, hQ_zero, hQ_deg, hmom, hpf⟩ := h_pf
  let pre : ℂ := (∏ q : Fin (l' + 1), (ascPochhammer ℂ (k q)).eval (b q)) /
    (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))
  have hcoeff_eq : ∀ s : ℕ,
      Hypergeometric.generalizedCoeff
          (Fin.cons a (Fin.append (fun j : Fin r ↦ f j + m j) b))
          (Fin.append f (fun q : Fin (l' + 1) ↦ b q + k q)) 1 s =
        pre * (((ascPochhammer ℂ s).eval a / (s ! : ℂ)) *
          (Q.eval (-(s : ℂ)) + ∑ q : Fin (l' + 1), ∑ ν ∈ range (k q), c q ν / (b q + ν + s))) := by
    intro s
    rw [Hypergeometric.generalizedCoeff_def, one_pow, mul_one]
    have hprod_num : (∏ i : Fin ((r + (l' + 1)) + 1),
        (ascPochhammer ℂ s).eval (Fin.cons a (Fin.append (fun j : Fin r ↦ f j + m j) b) i)) =
        (ascPochhammer ℂ s).eval a *
          ((∏ j : Fin r, (ascPochhammer ℂ s).eval (f j + m j)) *
            (∏ q : Fin (l' + 1), (ascPochhammer ℂ s).eval (b q))) := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]
    have hprod_den : (∏ j : Fin (r + (l' + 1)),
        (ascPochhammer ℂ s).eval (Fin.append f (fun q : Fin (l' + 1) ↦ b q + k q) j)) =
        (∏ j : Fin r, (ascPochhammer ℂ s).eval (f j)) *
          (∏ q : Fin (l' + 1), (ascPochhammer ℂ s).eval (b q + k q)) := by
      rw [Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]
    rw [hprod_num, hprod_den]
    have hprod_f : (∏ j : Fin r, (ascPochhammer ℂ s).eval (f j + m j)) /
        (∏ j : Fin r, (ascPochhammer ℂ s).eval (f j)) =
        (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j + s)) /
          (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j)) := by
      rw [← prod_div_distrib, ← prod_div_distrib]
      refine prod_congr rfl fun j _ ↦ Hypergeometric.ascPochhammer_shift_div (f j) (m j) s
        (ascPochhammer_eval_ne_zero_complex fun ν _ ↦ hf j ν)
        (ascPochhammer_eval_ne_zero_complex fun ν _ ↦ hf j ν)
    have hprod_b : (∏ q : Fin (l' + 1), (ascPochhammer ℂ s).eval (b q)) /
        (∏ q : Fin (l' + 1), (ascPochhammer ℂ s).eval (b q + k q)) =
        (∏ q : Fin (l' + 1), (ascPochhammer ℂ (k q)).eval (b q)) /
          (∏ q : Fin (l' + 1), (ascPochhammer ℂ (k q)).eval (b q + s)) := by
      rw [← prod_div_distrib, ← prod_div_distrib]
      refine prod_congr rfl fun q _ ↦ by
        have hinv := congrArg Inv.inv (Hypergeometric.ascPochhammer_shift_div (b q) (k q) s
          (ascPochhammer_eval_ne_zero_complex fun ν _ ↦ hb q ν)
          (ascPochhammer_eval_ne_zero_complex fun ν _ ↦ hb q ν))
        simpa only [inv_div] using hinv
    have hratio : ((ascPochhammer ℂ s).eval a *
        ((∏ j : Fin r, (ascPochhammer ℂ s).eval (f j + m j)) *
          (∏ q : Fin (l' + 1), (ascPochhammer ℂ s).eval (b q)))) /
        ((s.factorial : ℂ) * ((∏ j : Fin r, (ascPochhammer ℂ s).eval (f j)) *
          (∏ q : Fin (l' + 1), (ascPochhammer ℂ s).eval (b q + k q)))) =
        pre * (((ascPochhammer ℂ s).eval a / (s ! : ℂ)) *
          ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j + s)) /
            (∏ q : Fin (l' + 1), (ascPochhammer ℂ (k q)).eval (b q + s)))) := by
      have h1 : ((ascPochhammer ℂ s).eval a *
          ((∏ j : Fin r, (ascPochhammer ℂ s).eval (f j + m j)) *
            (∏ q : Fin (l' + 1), (ascPochhammer ℂ s).eval (b q)))) /
          ((s.factorial : ℂ) * ((∏ j : Fin r, (ascPochhammer ℂ s).eval (f j)) *
            (∏ q : Fin (l' + 1), (ascPochhammer ℂ s).eval (b q + k q)))) =
          ((ascPochhammer ℂ s).eval a / (s.factorial : ℂ)) *
            (((∏ j : Fin r, (ascPochhammer ℂ s).eval (f j + m j)) /
              (∏ j : Fin r, (ascPochhammer ℂ s).eval (f j))) *
            ((∏ q : Fin (l' + 1), (ascPochhammer ℂ s).eval (b q)) /
              (∏ q : Fin (l' + 1), (ascPochhammer ℂ s).eval (b q + k q)))) := by ring
      rw [h1, hprod_f, hprod_b]
      dsimp only [pre]
      ring
    rw [hratio, hpf s fun q ν _ ↦ by
      simpa [add_assoc, ← Nat.cast_add] using hb q (ν + s)]
  have hre_num : a.re < (K : ℝ) - (M : ℝ) := by
    simp only [K, M, Complex.sub_re, Complex.re_sum, Complex.natCast_re, Nat.cast_sum] at hre ⊢
    linarith
  have hhasSum_pf : HasSum (fun s : ℕ ↦ ((ascPochhammer ℂ s).eval a / (s ! : ℂ)) *
      (Q.eval (-(s : ℂ)) + ∑ q : Fin (l' + 1), ∑ ν ∈ range (k q), c q ν / (b q + ν + s)))
      (Complex.Gamma (1 - a) * ∑ q : Fin (l' + 1), ∑ ν ∈ range (k q),
        c q ν * (Complex.Gamma (b q + ν) / Complex.Gamma (b q + ν + 1 - a))) := by
    let ι := Σ q : Fin (l' + 1), Fin (k q)
    let w : ι → ℂ := fun p ↦ b p.1 + (p.2 : ℕ)
    let coeff : ι → ℂ := fun p ↦ c p.1 (p.2 : ℕ)
    have hsum_sigma : ∀ g : Fin (l' + 1) → ℕ → ℂ,
        (∑ q : Fin (l' + 1), ∑ ν ∈ range (k q), g q ν) = ∑ p : ι, g p.1 (p.2 : ℕ) := by
      intro g
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun q _ ↦ ?_
      rw [← Fin.sum_univ_eq_sum_range]
    have hw_ne : ∀ p : ι, ∀ s : ℕ, w p + s ≠ 0 := fun p s ↦ by
      simpa [w, add_assoc, ← Nat.cast_add] using hb p.1 ((p.2 : ℕ) + s)
    by_cases hKM : K ≤ M
    · have hQ_sum : HasSum (fun s : ℕ ↦
          ((ascPochhammer ℂ s).eval a / (s ! : ℂ)) * Q.eval (-(s : ℂ))) 0 := by
        have hQ_as : Q = ∑ u ∈ range (M - K + 1), C (Q.coeff u) * X ^ u :=
          Polynomial.as_sum_range_C_mul_X_pow' Q (Nat.lt_succ_of_le (hQ_deg hKM))
        have h0 : (0 : ℂ) = ∑ u ∈ range (M - K + 1), Q.coeff u * 0 := by simp
        have hsum_u : HasSum (fun s : ℕ ↦ ∑ u ∈ range (M - K + 1),
            Q.coeff u * (((ascPochhammer ℂ s).eval a / (s ! : ℂ)) * (-(s : ℂ)) ^ u))
            (∑ u ∈ range (M - K + 1), Q.coeff u * 0) :=
          hasSum_sum fun u hu ↦ by
            have hu' : u ≤ M - K := Nat.lt_succ_iff.mp (mem_range.mp hu)
            have hre_u : a.re + (u : ℝ) < 0 := by
              have hle : (u : ℝ) ≤ (M : ℝ) - (K : ℝ) := by
                have : (u : ℝ) ≤ ((M - K : ℕ) : ℝ) := Nat.cast_le.mpr hu'
                rw [Nat.cast_sub hKM] at this
                exact this
              linarith
            exact (Hypergeometric.hasSum_ascPochhammer_div_factorial_mul_neg_pow hre_u).mul_left
              (Q.coeff u)
        rw [h0]
        refine hsum_u.congr_fun fun s ↦ ?_
        conv_lhs => rw [hQ_as, eval_finsetSum, mul_sum]
        refine sum_congr rfl fun u _ ↦ ?_
        simp only [eval_mul, eval_C, eval_pow, eval_X]
        ring
      have hare1 : a.re < 1 := by
        have hKM' : (K : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hKM
        linarith
      have hpf0 := Hypergeometric.hasSum_partial_fraction_aux 0 w hw_ne coeff a ha
        (by simpa using hare1) (fun j hj ↦ absurd hj (Nat.not_lt_zero j))
      have hadd := hQ_sum.add hpf0
      rw [zero_add] at hadd
      rw [show (Complex.Gamma (1 - a) * ∑ q : Fin (l' + 1), ∑ ν ∈ range (k q),
            c q ν * (Complex.Gamma (b q + ν) / Complex.Gamma (b q + ν + 1 - a))) =
          Complex.Gamma (1 - a) *
            ∑ p : ι, coeff p * (Complex.Gamma (w p) / Complex.Gamma (w p + 1 - a)) by
        congr 1; exact hsum_sigma _]
      refine hadd.congr_fun fun s ↦ ?_
      dsimp only [w, coeff]
      rw [← mul_add, hsum_sigma]
    · push Not at hKM
      have hQ0 : Q = 0 := hQ_zero hKM
      have hd_re : a.re < ((K - M - 1 : ℕ) : ℝ) + 1 := by
        have hsub : ((K - M - 1 : ℕ) : ℝ) + 1 = (K : ℝ) - (M : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (le_of_lt hKM)]
          push_cast; ring
        linarith
      have hpf_pos := Hypergeometric.hasSum_partial_fraction_aux (K - M - 1) w hw_ne coeff a ha
        hd_re (fun j hj ↦ by simpa [hsum_sigma] using hmom j hj)
      simpa only [hQ0, eval_zero, zero_add, hsum_sigma] using hpf_pos
  have hrhs_match : (∑ q : Fin (l' + 1), ∑ ν ∈ range (k q),
      c q ν * (Complex.Gamma (b q + ν) / Complex.Gamma (b q + ν + 1 - a))) =
      ∑ q : Fin (l' + 1),
        (((-1 : ℂ) ^ (k q - 1) *
            (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - b q + 1 - k q)) *
            Complex.Gamma (b q + k q - 1)) /
          (((k q - 1).factorial : ℂ) *
            (∏ j : Fin l', (ascPochhammer ℂ (k (q.succAbove j))).eval
              (b (q.succAbove j) - b q - k q + 1)) *
            Complex.Gamma (b q + k q - a))) *
          Hypergeometric.generalized
            (Fin.cons (-(k q : ℂ) + 1) (Fin.cons (-b q - k q + 1 + a)
              (Fin.append (fun j : Fin r ↦ f j - b q + 1 - k q + m j)
                (fun j : Fin l' ↦ b (q.succAbove j) - (b q + k q - 1)))))
            (Fin.cons (-b q - k q + 2)
              (Fin.append (fun j : Fin r ↦ f j - b q + 1 - k q)
                (fun j : Fin l' ↦ b (q.succAbove j) + k (q.succAbove j) - (b q + k q - 1)))) 1 := by
    refine sum_congr rfl fun q _ ↦ ?_
    have hkq1 : 1 ≤ k q := hk q
    have hterm_eq : Hypergeometric.generalized
        (Fin.cons (-(k q : ℂ) + 1) (Fin.cons (-b q - k q + 1 + a)
          (Fin.append (fun j : Fin r ↦ f j - b q + 1 - k q + m j)
            (fun j : Fin l' ↦ b (q.succAbove j) - (b q + k q - 1)))))
        (Fin.cons (-b q - k q + 2)
          (Fin.append (fun j : Fin r ↦ f j - b q + 1 - k q)
            (fun j : Fin l' ↦ b (q.succAbove j) + k (q.succAbove j) - (b q + k q - 1)))) 1 =
        Hypergeometric.terminatingGeneralized (k q - 1)
          (Fin.cons (-(k q : ℂ) + 1) (Fin.cons (-b q - k q + 1 + a)
            (Fin.append (fun j : Fin r ↦ f j - b q + 1 - k q + m j)
              (fun j : Fin l' ↦ b (q.succAbove j) - (b q + k q - 1)))))
          (Fin.cons (-b q - k q + 2)
            (Fin.append (fun j : Fin r ↦ f j - b q + 1 - k q)
              (fun j : Fin l' ↦ b (q.succAbove j) + k (q.succAbove j) - (b q + k q - 1)))) 1 := by
      refine (Hypergeometric.terminatingGeneralized_eq_generalized (m := k q - 1) (i₀ := 0)
        (ha := ?_) _ 1).symm
      simp only [Fin.cons_zero]
      rw [Nat.cast_sub hkq1]; ring
    rw [hterm_eq, Hypergeometric.terminatingGeneralized_def,
      show k q - 1 + 1 = k q by omega, mul_sum, ← Finset.sum_range_reflect]
    refine sum_congr rfl fun μ hμ ↦ ?_
    have hμk : μ < k q := mem_range.mp hμ
    have hμle : μ ≤ k q - 1 := by omega
    have hcast_nu : ((k q - 1 - μ : ℕ) : ℂ) = (k q : ℂ) - 1 - (μ : ℂ) := by
      rw [Nat.cast_sub hμle, Nat.cast_sub hkq1]; ring
    have hfac_ratio : (-1 : ℂ) ^ (k q - 1 - μ) /
        (((k q - 1 - μ).factorial : ℂ) * ((k q - 1 - (k q - 1 - μ)).factorial : ℂ)) =
        ((-1 : ℂ) ^ (k q - 1) / ((k q - 1).factorial : ℂ)) *
          ((ascPochhammer ℂ μ).eval (-(k q : ℂ) + 1) / (μ.factorial : ℂ)) := by
      have hsub_id : k q - 1 - (k q - 1 - μ) = μ := by omega
      have hpoch_neg : (ascPochhammer ℂ μ).eval (-(k q : ℂ) + 1) / (μ.factorial : ℂ) =
          (-1 : ℂ) ^ μ * ((k q - 1).choose μ : ℂ) := by
        rw [show -(k q : ℂ) + 1 = -((k q - 1 : ℕ) : ℂ) by rw [Nat.cast_sub hkq1]; ring]
        exact Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (k q - 1) μ
      have hchoose : ((k q - 1).choose μ : ℂ) * (μ.factorial : ℂ) * ((k q - 1 - μ).factorial : ℂ) =
          ((k q - 1).factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hμle
      have hsq : (-1 : ℂ) ^ μ * (-1 : ℂ) ^ μ = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hsign : (-1 : ℂ) ^ (k q - 1 - μ) = (-1 : ℂ) ^ (k q - 1) * (-1 : ℂ) ^ μ := by
        calc (-1 : ℂ) ^ (k q - 1 - μ)
            = (-1 : ℂ) ^ (k q - 1 - μ) * ((-1 : ℂ) ^ μ * (-1 : ℂ) ^ μ) := by rw [hsq, mul_one]
          _ = ((-1 : ℂ) ^ (k q - 1 - μ) * (-1 : ℂ) ^ μ) * (-1 : ℂ) ^ μ := (mul_assoc _ _ _).symm
          _ = (-1 : ℂ) ^ (k q - 1 - μ + μ) * (-1 : ℂ) ^ μ := by rw [← pow_add]
          _ = (-1 : ℂ) ^ (k q - 1) * (-1 : ℂ) ^ μ := by rw [Nat.sub_add_cancel hμle]
      have hk1f : ((k q - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k q - 1).factorial_ne_zero
      have hνf : ((k q - 1 - μ).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (k q - 1 - μ).factorial_ne_zero
      have hμf : (μ.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr μ.factorial_ne_zero
      rw [hsub_id, hpoch_neg, hsign]
      field_simp [hk1f, hνf, hμf]
      rw [← hchoose]; ring
    have hgamma_num : Complex.Gamma (b q + ((k q - 1 - μ : ℕ) : ℂ)) =
        Complex.Gamma (b q + k q - 1) /
          ((-1 : ℂ) ^ μ * (ascPochhammer ℂ μ).eval (-b q - k q + 2)) := by
      have harg : b q + ((k q - 1 - μ : ℕ) : ℂ) = (b q + k q - 1) - (μ : ℂ) := by
        rw [hcast_nu]; ring
      have h1z : 1 - (b q + k q - 1) = -b q - k q + 2 := by ring
      rw [harg, Hypergeometric.gamma_sub_natCast_of_ne_zero (by
        rw [h1z]
        exact ascPochhammer_eval_ne_zero_complex fun s hs ↦ by
          have hs' : s < k q - 1 := lt_of_lt_of_le hs hμle
          have h := hb q (k q - 2 - s)
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
          intro h0; exact h (by linear_combination -h0)), h1z]
    have hgamma_den : (Complex.Gamma (b q + ((k q - 1 - μ : ℕ) : ℂ) + 1 - a))⁻¹ =
        (-1 : ℂ) ^ μ * (ascPochhammer ℂ μ).eval (-b q - k q + 1 + a) /
          Complex.Gamma (b q + k q - a) := by
      have harg : b q + ((k q - 1 - μ : ℕ) : ℂ) + 1 - a = (b q + k q - a) - (μ : ℂ) := by
        rw [hcast_nu]; ring
      rw [harg, Hypergeometric.inv_gamma_sub_natCast]
      ring_nf
    have hprod_f : (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval
        (f j - b q - ((k q - 1 - μ : ℕ) : ℂ))) =
        (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - b q + 1 - k q)) *
          ((∏ j : Fin r, (ascPochhammer ℂ μ).eval (f j - b q + 1 - k q + m j)) /
            (∏ j : Fin r, (ascPochhammer ℂ μ).eval (f j - b q + 1 - k q))) := by
      have hden_ne : (∏ j : Fin r, (ascPochhammer ℂ μ).eval (f j - b q + 1 - k q)) ≠ 0 :=
        prod_ne_zero_iff.mpr fun j _ ↦ ascPochhammer_eval_ne_zero_complex fun s hs ↦
          hfb q j s (lt_of_lt_of_le hs hμle)
      rw [mul_div_assoc', eq_div_iff hden_ne, ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ ↦ ?_
      set c₀ := f j - b q + 1 - k q
      have harg : f j - b q - ((k q - 1 - μ : ℕ) : ℂ) = c₀ + (μ : ℂ) := by
        dsimp only [c₀]; rw [hcast_nu]; ring
      rw [harg]
      calc (ascPochhammer ℂ (m j)).eval (c₀ + ↑μ) * (ascPochhammer ℂ μ).eval c₀
          = (ascPochhammer ℂ μ).eval c₀ * (ascPochhammer ℂ (m j)).eval (c₀ + ↑μ) := mul_comm _ _
        _ = (ascPochhammer ℂ (μ + m j)).eval c₀ :=
              (Hypergeometric.ascPochhammer_eval_add μ (m j) c₀).symm
        _ = (ascPochhammer ℂ (m j + μ)).eval c₀ := by rw [Nat.add_comm]
        _ = (ascPochhammer ℂ (m j)).eval c₀ * (ascPochhammer ℂ μ).eval (c₀ + ↑(m j)) :=
              Hypergeometric.ascPochhammer_eval_add (m j) μ c₀
    have hprod_b : (∏ j ∈ Finset.univ.erase q, (ascPochhammer ℂ (k j)).eval
        (b j - b q - ((k q - 1 - μ : ℕ) : ℂ)))⁻¹ =
        (∏ j : Fin l', (ascPochhammer ℂ (k (q.succAbove j))).eval
          (b (q.succAbove j) - b q - k q + 1))⁻¹ *
          ((∏ j : Fin l', (ascPochhammer ℂ μ).eval (b (q.succAbove j) - (b q + k q - 1))) /
            (∏ j : Fin l', (ascPochhammer ℂ μ).eval
              (b (q.succAbove j) + k (q.succAbove j) - (b q + k q - 1)))) := by
      rw [finset_erase_eq_map_succAbove q, prod_map]
      simp only [Function.Embedding.coeFn_mk]
      have hden1 : (∏ j : Fin l', (ascPochhammer ℂ (k (q.succAbove j))).eval
          (b (q.succAbove j) - b q - ((k q - 1 - μ : ℕ) : ℂ))) ≠ 0 :=
        prod_ne_zero_iff.mpr fun j _ ↦ ascPochhammer_eval_ne_zero_complex fun s hs ↦ by
          intro h0
          have heq := (hdist (q.succAbove j) q s hs (k q - 1 - μ) (by omega)
            (by linear_combination h0)).1
          exact Fin.succAbove_ne q j heq
      have hden2 : (∏ j : Fin l', (ascPochhammer ℂ (k (q.succAbove j))).eval
          (b (q.succAbove j) - b q - k q + 1)) ≠ 0 :=
        prod_ne_zero_iff.mpr fun j _ ↦ ascPochhammer_eval_ne_zero_complex fun s hs ↦ by
          intro h0
          have heq := (hdist (q.succAbove j) q s hs (k q - 1) (by omega)
            (by rw [Nat.cast_sub hkq1]; linear_combination h0)).1
          exact Fin.succAbove_ne q j heq
      have hden3 : (∏ j : Fin l', (ascPochhammer ℂ μ).eval
          (b (q.succAbove j) + k (q.succAbove j) - (b q + k q - 1))) ≠ 0 :=
        prod_ne_zero_iff.mpr fun j _ ↦ ascPochhammer_eval_ne_zero_complex fun s hs ↦ by
          have h := hbb q (q.succAbove j) (Fin.succAbove_ne q j) s (lt_of_lt_of_le hs hμle)
          intro h0; exact h (by linear_combination h0)
      rw [inv_eq_one_div, inv_eq_one_div, div_mul_div_comm, one_mul,
        div_eq_div_iff hden1 (mul_ne_zero hden2 hden3), one_mul,
        ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ ↦ ?_
      set y := b (q.succAbove j) - b q - k q + 1
      have harg1 : b (q.succAbove j) - b q - ((k q - 1 - μ : ℕ) : ℂ) = y + (μ : ℂ) := by
        dsimp only [y]; rw [hcast_nu]; ring
      have harg2 : b (q.succAbove j) - (b q + k q - 1) = y := by dsimp only [y]; ring
      have harg3 : b (q.succAbove j) + k (q.succAbove j) - (b q + k q - 1) =
          y + k (q.succAbove j) := by dsimp only [y]; ring
      rw [harg1, harg2, harg3]
      calc (ascPochhammer ℂ (k (q.succAbove j))).eval y *
              (ascPochhammer ℂ μ).eval (y + ↑(k (q.succAbove j)))
          = (ascPochhammer ℂ (k (q.succAbove j) + μ)).eval y :=
              (Hypergeometric.ascPochhammer_eval_add (k (q.succAbove j)) μ y).symm
        _ = (ascPochhammer ℂ (μ + k (q.succAbove j))).eval y := by rw [Nat.add_comm]
        _ = (ascPochhammer ℂ μ).eval y *
              (ascPochhammer ℂ (k (q.succAbove j))).eval (y + ↑μ) :=
              Hypergeometric.ascPochhammer_eval_add μ (k (q.succAbove j)) y
    dsimp only [c]
    rw [Hypergeometric.generalizedCoeff_def, one_pow, mul_one]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_add, Fin.cons_zero, Fin.cons_succ,
      Fin.append_left, Fin.append_right]
    have hdiv_gamma : Complex.Gamma (b q + ((k q - 1 - μ : ℕ) : ℂ)) /
        Complex.Gamma (b q + ((k q - 1 - μ : ℕ) : ℂ) + 1 - a) =
        Complex.Gamma (b q + ((k q - 1 - μ : ℕ) : ℂ)) *
          (Complex.Gamma (b q + ((k q - 1 - μ : ℕ) : ℂ) + 1 - a))⁻¹ := div_eq_mul_inv _ _
    have hdiv_b :
        (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - b q - ((k q - 1 - μ : ℕ) : ℂ))) /
        (∏ j ∈ Finset.univ.erase q, (ascPochhammer ℂ (k j)).eval
          (b j - b q - ((k q - 1 - μ : ℕ) : ℂ))) =
        (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - b q - ((k q - 1 - μ : ℕ) : ℂ))) *
          (∏ j ∈ Finset.univ.erase q, (ascPochhammer ℂ (k j)).eval
            (b j - b q - ((k q - 1 - μ : ℕ) : ℂ)))⁻¹ := div_eq_mul_inv _ _
    rw [hdiv_gamma, hdiv_b, hgamma_num, hgamma_den, hprod_f, hprod_b]
    have hsign_cancel : ((-1 : ℂ) ^ μ)⁻¹ * (-1 : ℂ) ^ μ = 1 :=
      inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))
    calc ((-1 : ℂ) ^ (k q - 1 - μ) /
            (((k q - 1 - μ).factorial : ℂ) * ((k q - 1 - (k q - 1 - μ)).factorial : ℂ))) *
          ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - b q + 1 - k q)) *
            ((∏ j : Fin r, (ascPochhammer ℂ μ).eval (f j - b q + 1 - k q + m j)) /
              (∏ j : Fin r, (ascPochhammer ℂ μ).eval (f j - b q + 1 - k q))) *
            ((∏ j : Fin l', (ascPochhammer ℂ (k (q.succAbove j))).eval
                (b (q.succAbove j) - b q - k q + 1))⁻¹ *
              ((∏ j : Fin l', (ascPochhammer ℂ μ).eval (b (q.succAbove j) - (b q + k q - 1))) /
                (∏ j : Fin l', (ascPochhammer ℂ μ).eval
                  (b (q.succAbove j) + k (q.succAbove j) - (b q + k q - 1)))))) *
          (Complex.Gamma (b q + k q - 1) /
              ((-1 : ℂ) ^ μ * (ascPochhammer ℂ μ).eval (-b q - k q + 2)) *
            ((-1 : ℂ) ^ μ * (ascPochhammer ℂ μ).eval (-b q - k q + 1 + a) /
              Complex.Gamma (b q + k q - a)))
        = (((-1 : ℂ) ^ (k q - 1 - μ) /
              (((k q - 1 - μ).factorial : ℂ) * ((k q - 1 - (k q - 1 - μ)).factorial : ℂ))) *
            ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - b q + 1 - k q)) *
              ((∏ j : Fin l', (ascPochhammer ℂ (k (q.succAbove j))).eval
                  (b (q.succAbove j) - b q - k q + 1))⁻¹ *
                (Complex.Gamma (b q + k q - 1) / Complex.Gamma (b q + k q - a))))) *
          (((-1 : ℂ) ^ μ)⁻¹ * (-1 : ℂ) ^ μ) *
          (((ascPochhammer ℂ μ).eval (-b q - k q + 1 + a) *
              ((∏ j : Fin r, (ascPochhammer ℂ μ).eval (f j - b q + 1 - k q + m j)) *
                (∏ j : Fin l', (ascPochhammer ℂ μ).eval (b (q.succAbove j) - (b q + k q - 1))))) /
            ((ascPochhammer ℂ μ).eval (-b q - k q + 2) *
              ((∏ j : Fin r, (ascPochhammer ℂ μ).eval (f j - b q + 1 - k q)) *
                (∏ j : Fin l', (ascPochhammer ℂ μ).eval
                  (b (q.succAbove j) + k (q.succAbove j) - (b q + k q - 1)))))) := by ring
      _ = (((-1 : ℂ) ^ (k q - 1) / ((k q - 1).factorial : ℂ)) *
              ((ascPochhammer ℂ μ).eval (-(k q : ℂ) + 1) / (μ.factorial : ℂ))) *
            ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - b q + 1 - k q)) *
              ((∏ j : Fin l', (ascPochhammer ℂ (k (q.succAbove j))).eval
                  (b (q.succAbove j) - b q - k q + 1))⁻¹ *
                (Complex.Gamma (b q + k q - 1) / Complex.Gamma (b q + k q - a)))) *
            1 *
            (((ascPochhammer ℂ μ).eval (-b q - k q + 1 + a) *
                ((∏ j : Fin r, (ascPochhammer ℂ μ).eval (f j - b q + 1 - k q + m j)) *
                  (∏ j : Fin l', (ascPochhammer ℂ μ).eval (b (q.succAbove j) - (b q + k q - 1))))) /
              ((ascPochhammer ℂ μ).eval (-b q - k q + 2) *
                ((∏ j : Fin r, (ascPochhammer ℂ μ).eval (f j - b q + 1 - k q)) *
                  (∏ j : Fin l', (ascPochhammer ℂ μ).eval
                    (b (q.succAbove j) + k (q.succAbove j) - (b q + k q - 1)))))) := by
          rw [hfac_ratio, hsign_cancel]
      _ = ((-1 : ℂ) ^ (k q - 1) *
              (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - b q + 1 - k q)) *
              Complex.Gamma (b q + k q - 1)) /
            (((k q - 1).factorial : ℂ) *
              (∏ j : Fin l', (ascPochhammer ℂ (k (q.succAbove j))).eval
                (b (q.succAbove j) - b q - k q + 1)) *
              Complex.Gamma (b q + k q - a)) *
            ((ascPochhammer ℂ μ).eval (-(k q : ℂ) + 1) *
              ((ascPochhammer ℂ μ).eval (-b q - k q + 1 + a) *
                ((∏ j : Fin r, (ascPochhammer ℂ μ).eval (f j - b q + 1 - k q + m j)) *
                  (∏ j : Fin l', (ascPochhammer ℂ μ).eval (b (q.succAbove j) - (b q + k q - 1))))) /
              ((μ.factorial : ℂ) * ((ascPochhammer ℂ μ).eval (-b q - k q + 2) *
                ((∏ j : Fin r, (ascPochhammer ℂ μ).eval (f j - b q + 1 - k q)) *
                  (∏ j : Fin l', (ascPochhammer ℂ μ).eval
                    (b (q.succAbove j) + k (q.succAbove j) - (b q + k q - 1))))))) := by ring
  have htotal := hhasSum_pf.mul_left pre
  have hlim_eq : pre * (Complex.Gamma (1 - a) *
      ∑ q : Fin (l' + 1), ∑ ν ∈ range (k q),
        c q ν * (Complex.Gamma (b q + ν) / Complex.Gamma (b q + ν + 1 - a))) =
      Complex.Gamma (1 - a) *
        ((∏ q : Fin (l' + 1), (ascPochhammer ℂ (k q)).eval (b q)) /
          (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))) *
        ∑ q : Fin (l' + 1),
          (((-1 : ℂ) ^ (k q - 1) *
              (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - b q + 1 - k q)) *
              Complex.Gamma (b q + k q - 1)) /
            (((k q - 1).factorial : ℂ) *
              (∏ j : Fin l', (ascPochhammer ℂ (k (q.succAbove j))).eval
                (b (q.succAbove j) - b q - k q + 1)) *
              Complex.Gamma (b q + k q - a))) *
            Hypergeometric.generalized
              (Fin.cons (-(k q : ℂ) + 1) (Fin.cons (-b q - k q + 1 + a)
                (Fin.append (fun j : Fin r ↦ f j - b q + 1 - k q + m j)
                  (fun j : Fin l' ↦ b (q.succAbove j) - (b q + k q - 1)))))
              (Fin.cons (-b q - k q + 2)
                (Fin.append (fun j : Fin r ↦ f j - b q + 1 - k q)
                  (fun j : Fin l' ↦
                    b (q.succAbove j) + k (q.succAbove j) - (b q + k q - 1)))) 1 := by
    rw [hrhs_match]
    dsimp only [pre]
    ring
  rw [← hlim_eq]
  exact htotal.congr_fun fun s ↦ hcoeff_eq s

/-- **Karp–Prilepkina unit-argument hypergeometric transformation** (`Hypergeometric.generalized`
form): under the convergence, non-pole, and pole-separation conditions of
`Complex.hasSum_karp_prilepkina_lhs`, expresses `_{r+l+1}F_{r+l}(a, f + m, b; f, b + k; 1)` as a
finite linear combination of terminating `_{r+l+1}F_{r+l}(1)` hypergeometric functions. -/
theorem Complex.karp_prilepkina {l' r : ℕ} (a : ℂ) (f : Fin r → ℂ)
    (b : Fin (l' + 1) → ℂ) (m : Fin r → ℕ) (k : Fin (l' + 1) → ℕ)
    (hk : ∀ q : Fin (l' + 1), 1 ≤ k q)
    (hre : 0 < ((∑ q : Fin (l' + 1), (k q : ℂ)) - a - ∑ j : Fin r, (m j : ℂ)).re)
    (hdist : ∀ q₁ q₂ : Fin (l' + 1), ∀ ν₁ < k q₁, ∀ ν₂ < k q₂,
      b q₁ + ν₁ = b q₂ + ν₂ → q₁ = q₂ ∧ ν₁ = ν₂)
    (ha : ∀ n : ℕ, 1 - a + n ≠ 0)
    (hf : ∀ j : Fin r, ∀ n : ℕ, f j + n ≠ 0)
    (hb : ∀ q : Fin (l' + 1), ∀ n : ℕ, b q + n ≠ 0)
    (hfb : ∀ q : Fin (l' + 1), ∀ j : Fin r, ∀ s < k q - 1, f j - b q + 1 - k q + s ≠ 0)
    (hbb : ∀ q j : Fin (l' + 1), j ≠ q → ∀ s < k q - 1,
      b j + k j - b q - k q + 1 + s ≠ 0) :
    Hypergeometric.generalized
        (Fin.cons a (Fin.append (fun j : Fin r ↦ f j + m j) b))
        (Fin.append f (fun q : Fin (l' + 1) ↦ b q + k q)) 1 =
      Complex.Gamma (1 - a) *
        ((∏ q : Fin (l' + 1), (ascPochhammer ℂ (k q)).eval (b q)) /
          (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))) *
        ∑ q : Fin (l' + 1),
          (((-1 : ℂ) ^ (k q - 1) *
              (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - b q + 1 - k q)) *
              Complex.Gamma (b q + k q - 1)) /
            (((k q - 1).factorial : ℂ) *
              (∏ j : Fin l', (ascPochhammer ℂ (k (q.succAbove j))).eval
                (b (q.succAbove j) - b q - k q + 1)) *
              Complex.Gamma (b q + k q - a))) *
            Hypergeometric.generalized
              (Fin.cons (-(k q : ℂ) + 1) (Fin.cons (-b q - k q + 1 + a)
                (Fin.append (fun j : Fin r ↦ f j - b q + 1 - k q + m j)
                  (fun j : Fin l' ↦ b (q.succAbove j) - (b q + k q - 1)))))
              (Fin.cons (-b q - k q + 2)
                (Fin.append (fun j : Fin r ↦ f j - b q + 1 - k q)
                  (fun j : Fin l' ↦ b (q.succAbove j) + k (q.succAbove j) - (b q + k q - 1)))) 1 :=
  (Complex.hasSum_karp_prilepkina_lhs a f b m k hk hre hdist ha hf hb hfb hbb).tsum_eq

/-- **Terminating Karp–Prilepkina transformation** (`a = -N` specialization with polynomial
Pochhammer factors `(N! / (b_q + k_q - 1)_{N + 1})` and `terminatingGeneralized`). -/
theorem Hypergeometric.karp_prilepkina_terminating {l' r : ℕ} (N : ℕ) (f : Fin r → ℂ)
    (b : Fin (l' + 1) → ℂ) (m : Fin r → ℕ) (k : Fin (l' + 1) → ℕ)
    (hk : ∀ q : Fin (l' + 1), 1 ≤ k q)
    (hre : ∑ j : Fin r, m j < (∑ q : Fin (l' + 1), k q) + N)
    (hdist : ∀ q₁ q₂ : Fin (l' + 1), ∀ ν₁ < k q₁, ∀ ν₂ < k q₂,
      b q₁ + ν₁ = b q₂ + ν₂ → q₁ = q₂ ∧ ν₁ = ν₂)
    (hf : ∀ j : Fin r, ∀ n : ℕ, f j + n ≠ 0)
    (hb : ∀ q : Fin (l' + 1), ∀ n : ℕ, b q + n ≠ 0)
    (hfb : ∀ q : Fin (l' + 1), ∀ j : Fin r, ∀ s < k q - 1, f j - b q + 1 - k q + s ≠ 0)
    (hbb : ∀ q j : Fin (l' + 1), j ≠ q → ∀ s < k q - 1,
      b j + k j - b q - k q + 1 + s ≠ 0) :
    Hypergeometric.terminatingGeneralized N
        (Fin.cons (-(N : ℂ)) (Fin.append (fun j : Fin r ↦ f j + m j) b))
        (Fin.append f (fun q : Fin (l' + 1) ↦ b q + k q)) 1 =
      (N.factorial : ℂ) *
        ((∏ q : Fin (l' + 1), (ascPochhammer ℂ (k q)).eval (b q)) /
          (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))) *
        ∑ q : Fin (l' + 1),
          (((-1 : ℂ) ^ (k q - 1) *
              (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - b q + 1 - k q))) /
            (((k q - 1).factorial : ℂ) *
              (∏ j : Fin l', (ascPochhammer ℂ (k (q.succAbove j))).eval
                (b (q.succAbove j) - b q - k q + 1)) *
              (ascPochhammer ℂ (N + 1)).eval (b q + k q - 1))) *
            Hypergeometric.terminatingGeneralized (k q - 1)
              (Fin.cons (-(k q : ℂ) + 1) (Fin.cons (-b q - k q + 1 - N)
                (Fin.append (fun j : Fin r ↦ f j - b q + 1 - k q + m j)
                  (fun j : Fin l' ↦ b (q.succAbove j) - (b q + k q - 1)))))
              (Fin.cons (-b q - k q + 2)
                (Fin.append (fun j : Fin r ↦ f j - b q + 1 - k q)
                  (fun j : Fin l' ↦ b (q.succAbove j) + k (q.succAbove j) -
                    (b q + k q - 1)))) 1 := by
  have hre' : 0 < ((∑ q : Fin (l' + 1), (k q : ℂ)) - -(N : ℂ) - ∑ j : Fin r, (m j : ℂ)).re := by
    have hltR : ((∑ j : Fin r, m j : ℕ) : ℝ) < (((∑ q : Fin (l' + 1), k q) + N : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hre
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum] at hltR
    simp only [Complex.sub_re, Complex.neg_re, Complex.re_sum, Complex.natCast_re]
    linarith
  have ha : ∀ n : ℕ, 1 - -(N : ℂ) + n ≠ 0 := fun n ↦ by
    rw [show 1 - -(N : ℂ) + (n : ℂ) = ((N + n : ℕ) : ℂ) + 1 by push_cast; ring]
    exact Nat.cast_add_one_ne_zero (N + n)
  have hkp := Complex.karp_prilepkina (-(N : ℂ)) f b m k hk hre' hdist ha hf hb hfb hbb
  rw [Hypergeometric.terminatingGeneralized_eq_generalized (m := N) (i₀ := 0) (ha := rfl) _ 1, hkp]
  have hG1 : Complex.Gamma (1 - -(N : ℂ)) = (N.factorial : ℂ) := by
    rw [show 1 - -(N : ℂ) = (N : ℂ) + 1 by ring, Complex.Gamma_nat_eq_factorial]
  rw [hG1, mul_assoc (N.factorial : ℂ), mul_assoc (N.factorial : ℂ)]
  congr 1; congr 1
  refine sum_congr rfl fun q _ ↦ ?_
  have hkq1 : 1 ≤ k q := hk q
  have hterm_rhs : Hypergeometric.terminatingGeneralized (k q - 1)
      (Fin.cons (-(k q : ℂ) + 1) (Fin.cons (-b q - k q + 1 - N)
        (Fin.append (fun j : Fin r ↦ f j - b q + 1 - k q + m j)
          (fun j : Fin l' ↦ b (q.succAbove j) - (b q + k q - 1)))))
      (Fin.cons (-b q - k q + 2)
        (Fin.append (fun j : Fin r ↦ f j - b q + 1 - k q)
          (fun j : Fin l' ↦ b (q.succAbove j) + k (q.succAbove j) - (b q + k q - 1)))) 1 =
      Hypergeometric.generalized
        (Fin.cons (-(k q : ℂ) + 1) (Fin.cons (-b q - k q + 1 + -(N : ℂ))
          (Fin.append (fun j : Fin r ↦ f j - b q + 1 - k q + m j)
            (fun j : Fin l' ↦ b (q.succAbove j) - (b q + k q - 1)))))
        (Fin.cons (-b q - k q + 2)
          (Fin.append (fun j : Fin r ↦ f j - b q + 1 - k q)
            (fun j : Fin l' ↦ b (q.succAbove j) + k (q.succAbove j) - (b q + k q - 1)))) 1 := by
    rw [show -b q - k q + 1 + -(N : ℂ) = -b q - k q + 1 - N by ring]
    refine Hypergeometric.terminatingGeneralized_eq_generalized (m := k q - 1) (i₀ := 0)
      (ha := ?_) _ 1
    simp only [Fin.cons_zero]
    rw [Nat.cast_sub hkq1]; ring
  rw [← hterm_rhs]
  have hbq_ne : ∀ n < N + 1, (b q + k q - 1) + (n : ℂ) ≠ 0 := fun n _ ↦ by
    have h := hb q (k q - 1 + n)
    rw [Nat.cast_add, Nat.cast_sub hkq1] at h
    intro h0; exact h (by linear_combination h0)
  have hG_shift : Complex.Gamma (b q + k q - -(N : ℂ)) =
      Complex.Gamma (b q + k q - 1) * (ascPochhammer ℂ (N + 1)).eval (b q + k q - 1) := by
    have harg : b q + k q - -(N : ℂ) = (b q + k q - 1) + ((N + 1 : ℕ) : ℂ) := by
      push_cast; ring
    rw [harg]
    clear hkp hterm_rhs hre hre' ha
    induction N + 1 with
    | zero => simp
    | succ s ih =>
      have hs : (b q + k q - 1) + (s : ℂ) ≠ 0 := fun h0 ↦ by
        have h := hb q (k q - 1 + s)
        rw [Nat.cast_add, Nat.cast_sub hkq1] at h
        exact h (by linear_combination h0)
      have hadd : (b q + k q - 1) + ((s + 1 : ℕ) : ℂ) = ((b q + k q - 1) + s) + 1 := by
        push_cast; ring
      rw [hadd, Complex.Gamma_add_one _ hs, ih, ascPochhammer_succ_eval]
      ring
  have hG_ne : Complex.Gamma (b q + k q - 1) ≠ 0 := Complex.Gamma_ne_zero fun n hn ↦ by
    have h := hb q (k q - 1 + n)
    rw [Nat.cast_add, Nat.cast_sub hkq1] at h
    exact h (by linear_combination hn)
  have hpoch_ne : (ascPochhammer ℂ (N + 1)).eval (b q + k q - 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_complex hbq_ne
  rw [hG_shift]
  field_simp [hG_ne, hpoch_ne]

/-- Non-vacuity rational witness for `Complex.karp_prilepkina`:
`₂F₁(-1, 1; 3; 1) = 2 / 3` via the `(l, r) = (1, 0)` Karp–Prilepkina transformation. -/
theorem Complex.karp_prilepkina_witness_rat :
    Hypergeometric.generalized
        (Fin.cons (-1 : ℂ) (Fin.append (fun j : Fin 0 ↦ Fin.elim0 j) ![(1 : ℂ)]))
        (Fin.append (fun j : Fin 0 ↦ Fin.elim0 j) (fun q : Fin 1 ↦ ![(1 : ℂ)] q + ![(2 : ℕ)] q)) 1 =
      (2 : ℂ) / 3 := by
  have hkp := Complex.karp_prilepkina (-1 : ℂ) (fun j : Fin 0 ↦ Fin.elim0 j) ![(1 : ℂ)]
    (fun j : Fin 0 ↦ Fin.elim0 j) ![(2 : ℕ)]
    (fun q ↦ by fin_cases q; decide)
    (by norm_num)
    (fun q₁ q₂ ν₁ _ ν₂ _ heq ↦ by
      fin_cases q₁; fin_cases q₂
      simp only [Fin.zero_eta, Matrix.cons_val_zero] at heq
      have hcast : (ν₁ : ℂ) = (ν₂ : ℂ) := by linear_combination heq
      exact ⟨rfl, Nat.cast_injective hcast⟩)
    (fun n ↦ by
      rw [show 1 - (-1 : ℂ) + (n : ℂ) = ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring]
      exact Nat.cast_add_one_ne_zero (n + 1))
    (fun j ↦ Fin.elim0 j)
    (fun q n ↦ by
      fin_cases q
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [show (1 : ℂ) + (n : ℂ) = (n : ℂ) + 1 by ring]
      exact Nat.cast_add_one_ne_zero n)
    (fun q j ↦ Fin.elim0 j)
    (fun q j hjq ↦ by fin_cases q; fin_cases j; exact absurd rfl hjq)
  have hrew : (fun j : Fin 0 ↦ (Fin.elim0 j : ℂ) + ↑(Fin.elim0 j : ℕ)) =
      (fun j : Fin 0 ↦ Fin.elim0 j) := by
    funext j; exact Fin.elim0 j
  rw [hrew] at hkp
  rw [hkp, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, Nat.reduceSubDiff, Nat.factorial_one, Nat.cast_one,
    Fin.prod_univ_zero, div_one, pow_one, one_mul, mul_one]
  have hterm : Hypergeometric.generalized
      (Fin.cons (-(2 : ℂ) + 1) (Fin.cons (-(1 : ℂ) - (2 : ℕ) + 1 + (-1 : ℂ))
        (Fin.append (fun j : Fin 0 ↦ Fin.elim0 j - (1 : ℂ) + 1 - (2 : ℕ) + ↑(Fin.elim0 j : ℕ))
          (fun j : Fin 0 ↦ ![(1 : ℂ)] ((0 : Fin 1).succAbove j) - ((1 : ℂ) + (2 : ℕ) - 1)))))
      (Fin.cons (-(1 : ℂ) - (2 : ℕ) + 2)
        (Fin.append (fun j : Fin 0 ↦ Fin.elim0 j - (1 : ℂ) + 1 - (2 : ℕ))
          (fun j : Fin 0 ↦ ![(1 : ℂ)] ((0 : Fin 1).succAbove j) +
            ↑(![(2 : ℕ)] ((0 : Fin 1).succAbove j)) - ((1 : ℂ) + (2 : ℕ) - 1)))) 1 = -2 := by
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := 1) (i₀ := 0)
      (ha := by simp; norm_num) _ 1, Hypergeometric.terminatingGeneralized_def,
      sum_range_succ, sum_range_one, Hypergeometric.generalizedCoeff_zero,
      Hypergeometric.generalizedCoeff_def]
    simp only [Fin.prod_cons, Fin.prod_univ_zero, mul_one, one_pow,
      Nat.factorial_one, Nat.cast_one, ascPochhammer_one, eval_X]
    norm_num
  norm_num at hterm ⊢
  rw [hterm]
  norm_num

/-- Sharpness witness for `∀ n : ℕ, 1 - a + n ≠ 0` in `Complex.karp_prilepkina`:
at `(a, b, k) = (1, ![1], ![2])` with `r = 0`, all convergence, distinctness, and non-pole
conditions hold except `1 - a + 0 ≠ 0`, and the LHS equals `₂F₁(1, 1; 3; 1) = 2` while the
Karp–Prilepkina RHS vanishes due to `Complex.Gamma (1 - 1) = 0`. -/
theorem Complex.not_karp_prilepkina_at_pole :
    Hypergeometric.generalized
        (Fin.cons (1 : ℂ) (Fin.append (fun j : Fin 0 ↦ Fin.elim0 j) ![(1 : ℂ)]))
        (Fin.append (fun j : Fin 0 ↦ Fin.elim0 j) (fun q : Fin 1 ↦ ![(1 : ℂ)] q + ![(2 : ℕ)] q)) 1 ≠
      Complex.Gamma (1 - (1 : ℂ)) *
        ((∏ q : Fin 1, (ascPochhammer ℂ (![(2 : ℕ)] q)).eval (![(1 : ℂ)] q)) /
          (∏ j : Fin 0, (ascPochhammer ℂ (Fin.elim0 j)).eval (Fin.elim0 j))) *
        ∑ q : Fin 1,
          (((-1 : ℂ) ^ (![(2 : ℕ)] q - 1) *
              (∏ j : Fin 0, (ascPochhammer ℂ (Fin.elim0 j)).eval
                (Fin.elim0 j - ![(1 : ℂ)] q + 1 - ![(2 : ℕ)] q)) *
              Complex.Gamma (![(1 : ℂ)] q + ![(2 : ℕ)] q - 1)) /
            (( (![(2 : ℕ)] q - 1).factorial : ℂ) *
              (∏ j : Fin 0, (ascPochhammer ℂ (![(2 : ℕ)] (q.succAbove j))).eval
                (![(1 : ℂ)] (q.succAbove j) - ![(1 : ℂ)] q - ![(2 : ℕ)] q + 1)) *
              Complex.Gamma (![(1 : ℂ)] q + ![(2 : ℕ)] q - (1 : ℂ)))) *
            Hypergeometric.generalized
              (Fin.cons (-(![(2 : ℕ)] q : ℂ) + 1) (Fin.cons (-(![(1 : ℂ)] q) - ![(2 : ℕ)] q + 1 + 1)
                (Fin.append (fun j : Fin 0 ↦ Fin.elim0 j) (fun j : Fin 0 ↦ Fin.elim0 j))))
              (Fin.cons (-(![(1 : ℂ)] q) - ![(2 : ℕ)] q + 2)
                (Fin.append (fun j : Fin 0 ↦ Fin.elim0 j) (fun j : Fin 0 ↦ Fin.elim0 j))) 1 := by
  have hlhs : Hypergeometric.generalized
      (Fin.cons (1 : ℂ) (Fin.append (fun j : Fin 0 ↦ Fin.elim0 j) ![(1 : ℂ)]))
      (Fin.append (fun j : Fin 0 ↦ Fin.elim0 j) (fun q : Fin 1 ↦ ![(1 : ℂ)] q + ![(2 : ℕ)] q)) 1 =
      2 := by
    rw [Hypergeometric.generalized_def,
      ← Complex.tsum_ordinaryHypergeometricCoefficient_one_one_three]
    refine tsum_congr fun s ↦ ?_
    rw [Hypergeometric.generalizedCoeff_def, ordinaryHypergeometricCoefficient]
    simp only [Fin.prod_univ_add, Fin.prod_univ_zero, Fin.prod_univ_one, one_pow, mul_one, one_mul]
    have h1 : (ascPochhammer ℂ s).eval (1 : ℂ) ≠ 0 :=
      ascPochhammer_eval_ne_zero_complex fun j _ ↦ by
        rw [add_comm]; exact Nat.cast_add_one_ne_zero j
    have h3 : (ascPochhammer ℂ s).eval ((1 : ℂ) + (2 : ℕ)) ≠ 0 :=
      ascPochhammer_eval_ne_zero_complex fun j _ ↦ by
        rw [show (1 : ℂ) + (2 : ℕ) + (j : ℂ) = ((j + 2 : ℕ) : ℂ) + 1 by push_cast; ring]
        exact Nat.cast_add_one_ne_zero (j + 2)
    have hsf : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
    norm_num at h3 ⊢
    field_simp [h1, h3, hsf]
  rw [hlhs, sub_self, Complex.Gamma_zero, zero_mul, zero_mul]
  norm_num

end KarpPrilepkinaTheorem
