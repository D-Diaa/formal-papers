module

public import PaperLib.Analysis.PolyaSchur.FiniteSymbol

import Mathlib.Topology.Algebra.Polynomial

/-!
# Binomial Scaling and Polydisc Anchoring for Approximate Operator Symbols

This module establishes the first two analytic steps in the transcendental symbol convergence proof
for hyperbolicity preservers above rank two (Borcea–Brändén 2009, Section 3):

1. **Binomial scaling estimates**: quantitative upper, lower, and `1 / k!` convergence bounds for
   the rescaled binomial factors `binomScale n k = n.choose k / n^k`.
2. **Uniform two-sided polydisc bounds**: if `S : ℝ[X] →ₗ[ℝ] ℝ[X]` is nonzero and
   `approxSymbolPoly S (idx m)` is real stable along a strictly increasing sequence `idx : ℕ → ℕ`,
   then there exists a compact polydisc in `ℍ × ℍ` centered at `(x₀ + i, y₀ + i)` on which
   `‖(approxSymbolPoly S (idx m))(z, w)‖` is uniformly bounded both away from `0` and from above
   for all sufficiently large `m`.

## Main declarations

* `Polynomial.binomScale`, `Polynomial.binomScale_nonneg`,
  `Polynomial.binomScale_le_inv_factorial`, `Polynomial.abs_binomScale_mul_factorial_sub_one_le`,
  `Polynomial.half_le_binomScale_mul_factorial`: binomial scaling factor and quantitative factorial
  comparison bounds.
* `Polynomial.exists_polydisc_bounds_approxSymbolPoly`: uniform two-sided bounds for
  `approxSymbolPoly S (idx m)` on a compact polydisc in `ℍ²`.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Polynomial

/-! ### Section 1: Binomial scaling and elementary exponential inequalities -/

/-- The rescaled binomial factor `(n.choose k : ℝ) / (n : ℝ) ^ k` appearing in
`approxSymbolPoly`. -/
noncomputable def binomScale (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) / ((n : ℝ) ^ k)

theorem binomScale_def (n k : ℕ) :
    binomScale n k = (n.choose k : ℝ) / ((n : ℝ) ^ k) := rfl

theorem binomScale_nonneg (n k : ℕ) : 0 ≤ binomScale n k := by
  unfold binomScale; positivity

private lemma descFactorial_eq_choose_mul_factorial (n k : ℕ) :
    n.descFactorial k = n.choose k * k.factorial := by
  by_cases hkn : k ≤ n
  · apply Nat.mul_right_cancel (Nat.factorial_pos (n - k))
    have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := Nat.factorial_mul_descFactorial hkn
    linarith
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),
      Nat.choose_eq_zero_of_lt (by omega), zero_mul]

private lemma descFactorial_le_pow_nat (n k : ℕ) : n.descFactorial k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n k) ih

/-- For all `n, k : ℕ`, `binomScale n k ≤ (k.factorial : ℝ)⁻¹`. -/
theorem binomScale_le_inv_factorial (n k : ℕ) :
    binomScale n k ≤ (k.factorial : ℝ)⁻¹ := by
  by_cases hk0 : k = 0
  · subst hk0; simp [binomScale]
  · by_cases hn0 : n = 0
    · subst hn0
      rw [binomScale, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk0), Nat.cast_zero, zero_div]
      positivity
    · have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k :=
        pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) k
      have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      rw [binomScale, div_le_iff₀ hnk_pos, ← div_eq_inv_mul, le_div_iff₀ hk_pos]
      exact_mod_cast (descFactorial_eq_choose_mul_factorial n k ▸ descFactorial_le_pow_nat n k)

private lemma binomScale_le_one (n k : ℕ) : binomScale n k ≤ 1 := by
  refine (binomScale_le_inv_factorial n k).trans ?_
  have h1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  exact inv_le_one_of_one_le₀ h1

private lemma pow_sub_descFactorial_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (n : ℝ) ^ k - (n.descFactorial k : ℝ) ≤ (k : ℝ) ^ 2 * (n : ℝ) ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1' : 1 ≤ k := by omega
      have hih := ih hk1' (by omega)
      have hd_le : (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by
        exact_mod_cast descFactorial_le_pow_nat n k
      have hsucc : (n.descFactorial (k + 1) : ℝ) =
          ((n : ℝ) - (k : ℝ)) * (n.descFactorial k : ℝ) := by
        rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega)]
      have hnpow : (n : ℝ) * (n : ℝ) ^ (k - 1) = (n : ℝ) ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [hsucc, Nat.add_sub_cancel]
      have hdecomp : (n : ℝ) ^ (k + 1) - ((n : ℝ) - (k : ℝ)) * (n.descFactorial k : ℝ) =
          (n : ℝ) * ((n : ℝ) ^ k - (n.descFactorial k : ℝ)) +
            (k : ℝ) * (n.descFactorial k : ℝ) := by
        rw [pow_succ']; ring
      rw [hdecomp]
      have hterm1 : (n : ℝ) * ((n : ℝ) ^ k - (n.descFactorial k : ℝ)) ≤
          (k : ℝ) ^ 2 * (n : ℝ) ^ k := by
        calc
          (n : ℝ) * ((n : ℝ) ^ k - (n.descFactorial k : ℝ)) ≤
              (n : ℝ) * ((k : ℝ) ^ 2 * (n : ℝ) ^ (k - 1)) :=
            mul_le_mul_of_nonneg_left hih (Nat.cast_nonneg n)
          _ = (k : ℝ) ^ 2 * ((n : ℝ) * (n : ℝ) ^ (k - 1)) := by ring
          _ = (k : ℝ) ^ 2 * (n : ℝ) ^ k := by rw [hnpow]
      have hterm2 : (k : ℝ) * (n.descFactorial k : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg k)
      have hk_quad : (k : ℝ) ^ 2 + (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      calc
        (n : ℝ) * ((n : ℝ) ^ k - (n.descFactorial k : ℝ)) +
            (k : ℝ) * (n.descFactorial k : ℝ) ≤
            ((k : ℝ) ^ 2 + (k : ℝ)) * (n : ℝ) ^ k := by linarith
        _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hk_quad (by positivity)

/-- Quantitative rate at which `binomScale n k * k!` approaches `1` as `n → ∞`. -/
theorem abs_binomScale_mul_factorial_sub_one_le {n k : ℕ} (hn1 : 1 ≤ n) (hkn : k ≤ n) :
    |binomScale n k * (k.factorial : ℝ) - 1| ≤ ((k : ℝ) ^ 2) / (n : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0; simp [binomScale]
  · have hk1 : 1 ≤ k := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
    have hprod : binomScale n k * (k.factorial : ℝ) =
        (n.descFactorial k : ℝ) / ((n : ℝ) ^ k) := by
      rw [binomScale, div_mul_eq_mul_div]
      congr 1
      exact_mod_cast (descFactorial_eq_choose_mul_factorial n k).symm
    have hle1 : binomScale n k * (k.factorial : ℝ) ≤ 1 := by
      rw [hprod, div_le_one hnk_pos]
      exact_mod_cast descFactorial_le_pow_nat n k
    rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub, hprod, one_sub_div hnk_pos.ne']
    have hsub := pow_sub_descFactorial_le hk1 hkn
    have hpow_split : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hnkm1_pos : (0 : ℝ) < (n : ℝ) ^ (k - 1) := pow_pos hn_pos (k - 1)
    calc
      ((n : ℝ) ^ k - (n.descFactorial k : ℝ)) / (n : ℝ) ^ k ≤
          ((k : ℝ) ^ 2 * (n : ℝ) ^ (k - 1)) / ((n : ℝ) * (n : ℝ) ^ (k - 1)) := by
        rw [← hpow_split]
        exact div_le_div_of_nonneg_right hsub hnk_pos.le
      _ = ((k : ℝ) ^ 2) / (n : ℝ) := by field_simp [hn_pos.ne', hnkm1_pos.ne']

/-- Whenever `1 ≤ n` and `2 * k ^ 2 ≤ n`, `1 / 2 ≤ binomScale n k * k!`. -/
theorem half_le_binomScale_mul_factorial {n k : ℕ} (hn1 : 1 ≤ n) (hnk : 2 * k ^ 2 ≤ n) :
    (1 / 2 : ℝ) ≤ binomScale n k * (k.factorial : ℝ) := by
  have hkn : k ≤ n := by nlinarith
  have habs := abs_binomScale_mul_factorial_sub_one_le hn1 hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hdiv : ((k : ℝ) ^ 2) / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos two_pos]
    have hcast : (2 : ℝ) * (k : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hnk
    linarith
  linarith [(abs_le.mp habs).1]

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  nlinarith

private lemma real_one_add_le_exp (u : ℝ) : 1 + u ≤ Real.exp u := by
  linarith [Real.add_one_le_exp u]

private lemma real_exp_le_one_add_of_abs_le {u : ℝ} (hu : |u| ≤ 1 / 4) :
    Real.exp (u - 2 * u ^ 2) ≤ 1 + u := by
  have hbounds := abs_le.mp hu
  have h1u : 0 < 1 + u := by linarith
  have hprod : 1 ≤ (1 + u) * (1 - u + 2 * u ^ 2) := by nlinarith [sq_nonneg u]
  have hexp : 1 - u + 2 * u ^ 2 ≤ Real.exp (-u + 2 * u ^ 2) := by
    simpa [sub_eq_add_neg, add_assoc] using real_one_add_le_exp (-u + 2 * u ^ 2)
  have hmul : 1 ≤ (1 + u) * Real.exp (-(u - 2 * u ^ 2)) := by
    have h1 : -u + 2 * u ^ 2 = -(u - 2 * u ^ 2) := by ring
    rw [← h1]
    exact hprod.trans (mul_le_mul_of_nonneg_left hexp h1u.le)
  rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)] at hmul
  exact hmul

private lemma complex_norm_one_add_sq_le_exp (u : ℂ) :
    ‖(1 : ℂ) + u‖ ^ 2 ≤ Real.exp (2 * u.re + ‖u‖ ^ 2) := by
  have hid : ‖(1 : ℂ) + u‖ ^ 2 = 1 + (2 * u.re + ‖u‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
      Complex.one_im, zero_add]
    ring
  rw [hid]
  exact real_one_add_le_exp _

/-! ### Section 2: Real reciprocal-root products and polydisc anchor -/

private noncomputable def prodOneAdd (A : Multiset ℝ) : ℝ[X] :=
  (A.map fun α : ℝ ↦ 1 + C α * X).prod

private lemma coeff_prodOneAdd (A : Multiset ℝ) :
    (prodOneAdd A).coeff 0 = 1 ∧
      (prodOneAdd A).coeff 1 = A.sum ∧
      2 * (prodOneAdd A).coeff 2 = A.sum ^ 2 - (A.map (· ^ 2)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [prodOneAdd, coeff_one]
  | cons a s ih =>
    rcases ih with ⟨hc0, hc1, hc2⟩
    have hstep : prodOneAdd (a ::ₘ s) = (1 + C a * X) * prodOneAdd s := by
      simp [prodOneAdd]
    have h0 : ((1 + C a * X) * prodOneAdd s).coeff 0 = (prodOneAdd s).coeff 0 := by
      simp [add_mul]
    have h1 : ((1 + C a * X) * prodOneAdd s).coeff 1 =
        (prodOneAdd s).coeff 1 + a * (prodOneAdd s).coeff 0 := by
      rw [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, mul_comm X, coeff_mul_X]
    have h2 : ((1 + C a * X) * prodOneAdd s).coeff 2 =
        (prodOneAdd s).coeff 2 + a * (prodOneAdd s).coeff 1 := by
      rw [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, mul_comm X,
        show (2 : ℕ) = 1 + 1 from rfl, coeff_mul_X]
    rw [hstep, h0, h1, h2, hc0, hc1]
    refine ⟨rfl, ?_, ?_⟩
    · simp only [Multiset.sum_cons]; ring
    · simp only [Multiset.sum_cons, Multiset.map_cons]
      linear_combination hc2

private lemma sq_le_sum_map_sq {A : Multiset ℝ} {α : ℝ} (hα : α ∈ A) :
    α ^ 2 ≤ (A.map (· ^ 2)).sum := by
  obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem hα
  simp only [Multiset.map_cons, Multiset.sum_cons]
  have hnonneg : 0 ≤ (B.map (· ^ 2)).sum :=
    Multiset.sum_nonneg fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨b, -, rfl⟩; positivity
  linarith

private lemma eval_prodOneAdd (A : Multiset ℝ) (y : ℝ) :
    (prodOneAdd A).eval y = (A.map fun α : ℝ ↦ 1 + α * y).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [prodOneAdd]
  | cons a s ih =>
    rw [prodOneAdd, Multiset.map_cons, Multiset.prod_cons, eval_mul, ← prodOneAdd, ih]
    simp

private lemma aeval_prodOneAdd (A : Multiset ℝ) (w : ℂ) :
    aeval w (prodOneAdd A) = (A.map fun α : ℝ ↦ (1 : ℂ) + (α : ℂ) * w).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [prodOneAdd]
  | cons a s ih =>
    rw [prodOneAdd, Multiset.map_cons, Multiset.prod_cons, map_mul, ← prodOneAdd, ih]
    simp

private lemma eq_C_eval_zero_mul_prodOneAdd {g : ℝ[X]} (hg : IsRealHyperbolic g)
    (hg0 : g.eval 0 ≠ 0) :
    g = C (g.eval 0) * prodOneAdd (g.roots.map fun ρ : ℝ ↦ -ρ⁻¹) := by
  have hroots_ne : ∀ ρ ∈ g.roots, ρ ≠ 0 := fun ρ hρ h0 ↦ by
    subst h0
    exact hg0 (isRoot_of_mem_roots hρ)
  have haux : ∀ s : Multiset ℝ, (∀ ρ ∈ s, ρ ≠ 0) →
      (s.map (X - C ·)).prod =
        C ((s.map (- ·)).prod) * prodOneAdd (s.map fun ρ : ℝ ↦ -ρ⁻¹) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp [prodOneAdd]
    | cons a s ih =>
      intro hs
      have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ ρ ∈ s, ρ ≠ 0 := fun ρ hρ ↦ hs ρ (Multiset.mem_cons_of_mem hρ)
      have hlin : X - C a = C (-a) * (1 + C (-a⁻¹) * X) := by
        ext k
        simp only [mul_add, mul_one, ← mul_assoc, ← C_mul]
        have hmul : -a * -a⁻¹ = 1 := by field_simp [ha]
        rw [hmul, C_1, one_mul, sub_eq_add_neg, ← C_neg, add_comm]
      rw [Multiset.map_cons, Multiset.prod_cons, ih hs', hlin]
      simp only [prodOneAdd, Multiset.map_cons, Multiset.prod_cons, C_mul]
      ring
  have hsplit : g = C g.leadingCoeff * (g.roots.map (X - C ·)).prod := hg.eq_prod_roots
  have hrew : g = C (g.leadingCoeff * (g.roots.map (- ·)).prod) *
      prodOneAdd (g.roots.map fun ρ : ℝ ↦ -ρ⁻¹) := by
    conv_lhs => rw [hsplit]
    rw [haux g.roots hroots_ne, ← mul_assoc, ← C_mul]
  have hev0 : g.eval 0 = g.leadingCoeff * (g.roots.map (- ·)).prod := by
    have h := congrArg (eval 0) hrew
    simpa [eval_prodOneAdd] using h
  rwa [← hev0] at hrew

private lemma norm_aeval_prodOneAdd_le (A : Multiset ℝ) (w : ℂ) :
    ‖aeval w (prodOneAdd A)‖ ≤
      Real.exp (|A.sum| * ‖w‖ + (A.map (· ^ 2)).sum * ‖w‖ ^ 2 / 2) := by
  have hsq : ‖aeval w (prodOneAdd A)‖ ^ 2 ≤
      Real.exp ((A.map fun α : ℝ ↦ 2 * ((α : ℂ) * w).re + ‖(α : ℂ) * w‖ ^ 2).sum) := by
    rw [aeval_prodOneAdd]
    induction A using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
        norm_mul, mul_pow, Real.exp_add]
      exact mul_le_mul (complex_norm_one_add_sq_le_exp ((a : ℂ) * w)) ih
        (by positivity) (by positivity)
  have hsum_eq : (A.map fun α : ℝ ↦ 2 * ((α : ℂ) * w).re + ‖(α : ℂ) * w‖ ^ 2).sum =
      2 * A.sum * w.re + (A.map (· ^ 2)).sum * ‖w‖ ^ 2 := by
    clear hsq
    induction A using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons, Multiset.map_cons,
        Multiset.sum_cons]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
  have hsum_le : 2 * A.sum * w.re + (A.map (· ^ 2)).sum * ‖w‖ ^ 2 ≤
      2 * (|A.sum| * ‖w‖ + (A.map (· ^ 2)).sum * ‖w‖ ^ 2 / 2) := by
    have h1 : A.sum * w.re ≤ |A.sum| * ‖w‖ := by
      calc
        A.sum * w.re ≤ |A.sum * w.re| := le_abs_self _
        _ = |A.sum| * |w.re| := abs_mul _ _
        _ ≤ |A.sum| * ‖w‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm w) (abs_nonneg _)
    linarith
  have hexp_sq : ‖aeval w (prodOneAdd A)‖ ^ 2 ≤
      (Real.exp (|A.sum| * ‖w‖ + (A.map (· ^ 2)).sum * ‖w‖ ^ 2 / 2)) ^ 2 := by
    rw [sq (Real.exp _), ← Real.exp_add, ← two_mul]
    exact hsq.trans (Real.exp_le_exp.mpr (hsum_eq ▸ hsum_le))
  exact le_of_sq_le_sq_nonneg (Real.exp_pos _).le hexp_sq

private lemma one_le_norm_aeval_prodOneAdd_imag (A : Multiset ℝ) (τ : ℝ) :
    1 ≤ ‖aeval (Complex.I * (τ : ℂ)) (prodOneAdd A)‖ := by
  rw [aeval_prodOneAdd]
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    have h1 : 1 ≤ ‖(1 : ℂ) + (a : ℂ) * (Complex.I * (τ : ℂ))‖ := by
      have hsq : 1 ≤ ‖(1 : ℂ) + (a : ℂ) * (Complex.I * (τ : ℂ))‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        have hre : ((1 : ℂ) + (a : ℂ) * (Complex.I * (τ : ℂ))).re = 1 := by simp
        have him : ((1 : ℂ) + (a : ℂ) * (Complex.I * (τ : ℂ))).im = a * τ := by simp
        rw [Complex.normSq_apply, hre, him]
        nlinarith [sq_nonneg (a * τ)]
      nlinarith [norm_nonneg ((1 : ℂ) + (a : ℂ) * (Complex.I * (τ : ℂ)))]
    nlinarith [norm_nonneg ((s.map fun α : ℝ ↦ (1 : ℂ) + (α : ℂ) * (Complex.I * (τ : ℂ))).prod)]

private lemma exp_le_eval_prodOneAdd_of_forall_abs_le (A : Multiset ℝ) {y : ℝ}
    (hy : ∀ α ∈ A, |α * y| ≤ 1 / 4) :
    Real.exp (A.sum * y - 2 * (A.map (· ^ 2)).sum * y ^ 2) ≤ (prodOneAdd A).eval y := by
  have hprod : Real.exp ((A.map fun α : ℝ ↦ α * y - 2 * (α * y) ^ 2).sum) ≤
      (prodOneAdd A).eval y := by
    rw [eval_prodOneAdd]
    revert hy
    induction A using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hy
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons,
        Real.exp_add]
      have ha : |a * y| ≤ 1 / 4 := hy a (Multiset.mem_cons_self a s)
      have hs : ∀ α ∈ s, |α * y| ≤ 1 / 4 := fun α hα ↦ hy α (Multiset.mem_cons_of_mem hα)
      exact mul_le_mul (real_exp_le_one_add_of_abs_le ha) (ih hs)
        (Real.exp_pos _).le ((Real.exp_pos _).le.trans (real_exp_le_one_add_of_abs_le ha))
  have hsum_eq : (A.map fun α : ℝ ↦ α * y - 2 * (α * y) ^ 2).sum =
      A.sum * y - 2 * (A.map (· ^ 2)).sum * y ^ 2 := by
    clear hy hprod
    induction A using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons, Multiset.map_cons,
        Multiset.sum_cons]
      ring
  rwa [hsum_eq] at hprod

private lemma prod_one_sub_sq_nonneg (A : Multiset ℝ) (s₀ : ℝ)
    (hsmall : ∀ α ∈ A, |α * s₀| ≤ 1 / 4) :
    0 ≤ (A.map fun α : ℝ ↦ 1 - α ^ 2 * s₀ ^ 2).prod := by
  revert hsmall
  induction A using Multiset.induction_on with
  | empty => intro _; simp
  | cons a t ih =>
    intro hsmall
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have ha := abs_le.mp (hsmall a (Multiset.mem_cons_self a t))
    have ha_sq : (a * s₀) ^ 2 ≤ 1 / 16 := by nlinarith
    exact mul_nonneg (by nlinarith) (ih fun α hα ↦ hsmall α (Multiset.mem_cons_of_mem hα))

private lemma prod_one_sub_sq_le_exp (A : Multiset ℝ) (s₀ : ℝ)
    (hsmall : ∀ α ∈ A, |α * s₀| ≤ 1 / 4) :
    (A.map fun α : ℝ ↦ 1 - α ^ 2 * s₀ ^ 2).prod ≤
      Real.exp (-(s₀ ^ 2 * (A.map (· ^ 2)).sum)) := by
  have hbound : (A.map fun α : ℝ ↦ 1 - α ^ 2 * s₀ ^ 2).prod ≤
      Real.exp ((A.map fun α : ℝ ↦ -(α ^ 2 * s₀ ^ 2)).sum) := by
    revert hsmall
    induction A using Multiset.induction_on with
    | empty => intro _; simp
    | cons a t ih =>
      intro hsmall
      have ht : ∀ α ∈ t, |α * s₀| ≤ 1 / 4 := fun α hα ↦ hsmall α (Multiset.mem_cons_of_mem hα)
      have hsub : 1 - a ^ 2 * s₀ ^ 2 ≤ Real.exp (-(a ^ 2 * s₀ ^ 2)) := by
        simpa [sub_eq_add_neg] using real_one_add_le_exp (-(a ^ 2 * s₀ ^ 2))
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
        Real.exp_add]
      exact mul_le_mul hsub (ih ht) (prod_one_sub_sq_nonneg t s₀ ht) (Real.exp_pos _).le
  have hsum_neg : (A.map fun α : ℝ ↦ -(α ^ 2 * s₀ ^ 2)).sum =
      -(s₀ ^ 2 * (A.map (· ^ 2)).sum) := by
    clear hsmall hbound
    induction A using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons, Multiset.sum_cons]
      ring
  rwa [hsum_neg] at hbound

private lemma slant_real_slice_bounds {h : ℝ[X]} (hh : IsRealHyperbolic h)
    {δ c₁ M₁ : ℝ} (hδ : 0 < δ) (hc₁ : 0 < c₁) (hM₁ : c₁ ≤ M₁)
    (hIcc : ∀ s ∈ Set.Icc (-δ) δ, c₁ ≤ |h.eval s| ∧ |h.eval s| ≤ M₁)
    {τ : ℝ} (hτ : |τ| ≤ 2) :
    c₁ ≤ ‖aeval (Complex.I * (τ : ℂ)) h‖ ∧
      ‖aeval (Complex.I * (τ : ℂ)) h‖ ≤
        M₁ * Real.exp (((4 / δ) * (M₁ / c₁ + 2 * (M₁ / c₁) ^ 2)) * 2 +
          ((16 / δ ^ 2) * (M₁ / c₁) ^ 2) * 2) := by
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le hc₁ hM₁
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hh0_ge : c₁ ≤ |h.eval 0| := (hIcc 0 h0_mem).1
  have hh0_le : |h.eval 0| ≤ M₁ := (hIcc 0 h0_mem).2
  have hh0_ne : h.eval 0 ≠ 0 := fun h0 ↦ by simp [h0] at hh0_ge; linarith
  set A : Multiset ℝ := h.roots.map fun ρ : ℝ ↦ -ρ⁻¹
  have hfac : h = C (h.eval 0) * prodOneAdd A := eq_C_eval_zero_mul_prodOneAdd hh hh0_ne
  have haeval_fac : ∀ w : ℂ, aeval w h = ((h.eval (0 : ℝ) : ℝ) : ℂ) * aeval w (prodOneAdd A) :=
    fun w ↦ by
      conv_lhs => rw [hfac]
      rw [map_mul, aeval_C, Complex.coe_algebraMap]
  have heval_fac : ∀ s : ℝ, h.eval s = h.eval 0 * (prodOneAdd A).eval s := fun s ↦ by
    conv_lhs => rw [hfac]
    rw [eval_mul, eval_C]
  have hlower : c₁ ≤ ‖aeval (Complex.I * (τ : ℂ)) h‖ := by
    rw [haeval_fac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := one_le_norm_aeval_prodOneAdd_imag A τ
    nlinarith
  refine ⟨hlower, ?_⟩
  set s₀ : ℝ := δ / 4
  have hs₀_pos : 0 < s₀ := by positivity
  have hroot_small : ∀ α ∈ A, |α * s₀| ≤ 1 / 4 := by
    intro α hα
    rcases Multiset.mem_map.mp hα with ⟨ρ, hρ, rfl⟩
    have hρ_gt : δ < |ρ| := by
      by_contra hle; push Not at hle
      have hzero : h.eval ρ = 0 := isRoot_of_mem_roots hρ
      have hge := (hIcc ρ (abs_le.mp hle)).1
      rw [hzero, abs_zero] at hge; linarith
    have hρ_pos : 0 < |ρ| := lt_trans hδ hρ_gt
    rw [abs_mul, abs_neg, abs_inv, abs_of_pos hs₀_pos, inv_mul_le_iff₀ hρ_pos]
    dsimp [s₀]; linarith
  have hs₀_mem : s₀ ∈ Set.Icc (-δ) δ := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  have hns₀_mem : -s₀ ∈ Set.Icc (-δ) δ := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  have hroot_small_neg : ∀ α ∈ A, |α * (-s₀)| ≤ 1 / 4 := fun α hα ↦ by
    simpa [mul_neg] using hroot_small α hα
  have hp1_pos : 0 < (prodOneAdd A).eval s₀ :=
    lt_of_lt_of_le (Real.exp_pos _) (exp_le_eval_prodOneAdd_of_forall_abs_le A hroot_small)
  have hp2_pos : 0 < (prodOneAdd A).eval (-s₀) :=
    lt_of_lt_of_le (Real.exp_pos _) (exp_le_eval_prodOneAdd_of_forall_abs_le A hroot_small_neg)
  have hp1_ge : c₁ / M₁ ≤ (prodOneAdd A).eval s₀ := by
    have hge := (hIcc s₀ hs₀_mem).1
    rw [heval_fac s₀, abs_mul, abs_of_pos hp1_pos] at hge
    rw [div_le_iff₀ hM₁_pos]; nlinarith
  have hp2_ge : c₁ / M₁ ≤ (prodOneAdd A).eval (-s₀) := by
    have hge := (hIcc (-s₀) hns₀_mem).1
    rw [heval_fac (-s₀), abs_mul, abs_of_pos hp2_pos] at hge
    rw [div_le_iff₀ hM₁_pos]; nlinarith
  have hp1_le : (prodOneAdd A).eval s₀ ≤ M₁ / c₁ := by
    have hle := (hIcc s₀ hs₀_mem).2
    rw [heval_fac s₀, abs_mul, abs_of_pos hp1_pos] at hle
    rw [le_div_iff₀ hc₁]; nlinarith
  have hp2_le : (prodOneAdd A).eval (-s₀) ≤ M₁ / c₁ := by
    have hle := (hIcc (-s₀) hns₀_mem).2
    rw [heval_fac (-s₀), abs_mul, abs_of_pos hp2_pos] at hle
    rw [le_div_iff₀ hc₁]; nlinarith
  have hprod_pm : (prodOneAdd A).eval s₀ * (prodOneAdd A).eval (-s₀) ≤
      Real.exp (-(s₀ ^ 2 * (A.map (· ^ 2)).sum)) := by
    rw [eval_prodOneAdd, eval_prodOneAdd]
    have hcomb : (A.map fun α : ℝ ↦ 1 + α * s₀).prod * (A.map fun α : ℝ ↦ 1 + α * (-s₀)).prod =
        (A.map fun α : ℝ ↦ 1 - α ^ 2 * s₀ ^ 2).prod := by
      induction A using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        calc
          ((1 + a * s₀) * (t.map fun α ↦ 1 + α * s₀).prod) *
              ((1 + a * -s₀) * (t.map fun α ↦ 1 + α * -s₀).prod) =
              ((1 + a * s₀) * (1 + a * -s₀)) *
                ((t.map fun α ↦ 1 + α * s₀).prod *
                  (t.map fun α ↦ 1 + α * -s₀).prod) := by ring
          _ = (1 - a ^ 2 * s₀ ^ 2) * (t.map fun α ↦ 1 - α ^ 2 * s₀ ^ 2).prod := by
              rw [ih]; ring
    rw [hcomb]
    exact prod_one_sub_sq_le_exp A s₀ hroot_small
  have hs₀2_sum_le : s₀ ^ 2 * (A.map (· ^ 2)).sum ≤ (M₁ / c₁) ^ 2 := by
    have hpm_ge : (c₁ / M₁) ^ 2 ≤ (prodOneAdd A).eval s₀ * (prodOneAdd A).eval (-s₀) := by
      rw [sq]
      exact mul_le_mul hp1_ge hp2_ge (by positivity) hp1_pos.le
    have h1 := hpm_ge.trans hprod_pm
    rw [Real.exp_neg, le_inv_comm₀ (pow_pos (div_pos hc₁ hM₁_pos) 2) (Real.exp_pos _)] at h1
    have hexp_le : Real.exp (s₀ ^ 2 * (A.map (· ^ 2)).sum) ≤ (M₁ / c₁) ^ 2 := by
      rwa [← inv_pow, inv_div] at h1
    linarith [real_one_add_le_exp (s₀ ^ 2 * (A.map (· ^ 2)).sum)]
  have hsum_sq_le : (A.map (· ^ 2)).sum ≤ (16 / δ ^ 2) * (M₁ / c₁) ^ 2 := by
    have hs₀_sq : s₀ ^ 2 = δ ^ 2 / 16 := by dsimp [s₀]; ring
    rw [hs₀_sq] at hs₀2_sum_le
    have hδ2_pos : 0 < δ ^ 2 := pow_pos hδ 2
    have hmul : δ ^ 2 * (A.map (· ^ 2)).sum ≤ 16 * (M₁ / c₁) ^ 2 := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ2_pos]
    linarith
  have habs_sum_le : |A.sum| ≤ (4 / δ) * (M₁ / c₁ + 2 * (M₁ / c₁) ^ 2) := by
    have hpos_dir : A.sum * s₀ ≤ M₁ / c₁ + 2 * (M₁ / c₁) ^ 2 := by
      have hexp1 := (exp_le_eval_prodOneAdd_of_forall_abs_le A hroot_small).trans hp1_le
      have hlin1 : A.sum * s₀ - 2 * (A.map (· ^ 2)).sum * s₀ ^ 2 ≤ M₁ / c₁ := by
        linarith [real_one_add_le_exp (A.sum * s₀ - 2 * (A.map (· ^ 2)).sum * s₀ ^ 2)]
      nlinarith [hs₀2_sum_le]
    have hneg_dir : -(A.sum * s₀) ≤ M₁ / c₁ + 2 * (M₁ / c₁) ^ 2 := by
      have hexp2 := (exp_le_eval_prodOneAdd_of_forall_abs_le A hroot_small_neg).trans hp2_le
      have hlin2 : A.sum * (-s₀) - 2 * (A.map (· ^ 2)).sum * (-s₀) ^ 2 ≤ M₁ / c₁ := by
        linarith [real_one_add_le_exp (A.sum * (-s₀) - 2 * (A.map (· ^ 2)).sum * (-s₀) ^ 2)]
      nlinarith [hs₀2_sum_le]
    have habs_mul : |A.sum| * s₀ ≤ M₁ / c₁ + 2 * (M₁ / c₁) ^ 2 := by
      rw [← abs_of_pos hs₀_pos, ← abs_mul]
      exact abs_le.mpr ⟨by linarith, hpos_dir⟩
    have h4 : (4 / δ) * s₀ = 1 := by dsimp [s₀]; field_simp [hδ.ne']
    calc
      |A.sum| = ((4 / δ) * s₀) * |A.sum| := by rw [h4, one_mul]
      _ = (4 / δ) * (|A.sum| * s₀) := by ring
      _ ≤ (4 / δ) * (M₁ / c₁ + 2 * (M₁ / c₁) ^ 2) :=
          mul_le_mul_of_nonneg_left habs_mul (by positivity)
  rw [haeval_fac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_w : ‖Complex.I * (τ : ℂ)‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hτ
  have hnorm_sq_w : ‖Complex.I * (τ : ℂ)‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (Complex.I * (τ : ℂ))]
  have hexp_bound : ‖aeval (Complex.I * (τ : ℂ)) (prodOneAdd A)‖ ≤
      Real.exp (((4 / δ) * (M₁ / c₁ + 2 * (M₁ / c₁) ^ 2)) * 2 +
        ((16 / δ ^ 2) * (M₁ / c₁) ^ 2) * 2) := by
    refine (norm_aeval_prodOneAdd_le A _).trans (Real.exp_le_exp.mpr ?_)
    have ht1 : |A.sum| * ‖Complex.I * (τ : ℂ)‖ ≤
        ((4 / δ) * (M₁ / c₁ + 2 * (M₁ / c₁) ^ 2)) * 2 :=
      mul_le_mul habs_sum_le hnorm_w (norm_nonneg _) (by positivity)
    have ht2 : (A.map (· ^ 2)).sum * ‖Complex.I * (τ : ℂ)‖ ^ 2 ≤
        ((16 / δ ^ 2) * (M₁ / c₁) ^ 2) * 4 :=
      mul_le_mul hsum_sq_le hnorm_sq_w (sq_nonneg _) (by positivity)
    linarith
  exact mul_le_mul hh0_le hexp_bound (norm_nonneg _) (by positivity)

private lemma aeval_sliceZeroW_eq (Q : MvPolynomial (Fin 2) ℝ) (z : ℂ) :
    aeval z (sliceZeroW Q) = MvPolynomial.aeval ![z, 0] Q := by
  rw [sliceZeroW_def, AlgHom.toLinearMap_apply]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    fin_cases i <;> simp

private noncomputable def evalXSlice (x : ℝ) (P : MvPolynomial (Fin 2) ℝ) : ℝ[X] :=
  sliceZeroW (MvPolynomial.aeval ![MvPolynomial.C x + MvPolynomial.X 1, MvPolynomial.X 0] P)

private lemma aeval_evalXSlice (x : ℝ) (P : MvPolynomial (Fin 2) ℝ) (w : ℂ) :
    aeval w (evalXSlice x P) = MvPolynomial.aeval ![(x : ℂ), w] P := by
  rw [evalXSlice, aeval_sliceZeroW_eq]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    fin_cases i <;> simp

private lemma isRealHyperbolic_evalXSlice (x : ℝ) {P : MvPolynomial (Fin 2) ℝ}
    (hP : IsRealStableBivariate P) : IsRealHyperbolic (evalXSlice x P) := by
  refine isRealHyperbolic_sliceZeroW (Or.inr fun z w hz hw ↦ ?_)
  have heval : MvPolynomial.aeval ![z, w]
      (MvPolynomial.aeval ![MvPolynomial.C x + MvPolynomial.X 1, MvPolynomial.X 0] P) =
      MvPolynomial.aeval ![(x : ℂ) + w, z] P := by
    clear hP
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      fin_cases i <;> simp
  rw [heval]
  exact hP ((x : ℂ) + w) z (by simpa using hw) hz

private noncomputable def slantSlice (x₁ y₁ lam : ℝ) (P : MvPolynomial (Fin 2) ℝ) : ℝ[X] :=
  sliceZeroW (MvPolynomial.aeval
    ![MvPolynomial.C x₁ + MvPolynomial.X 0,
      MvPolynomial.C y₁ + MvPolynomial.C lam * MvPolynomial.X 0 + MvPolynomial.X 1] P)

private lemma aeval_slantSlice (x₁ y₁ lam : ℝ) (P : MvPolynomial (Fin 2) ℝ) (s : ℂ) :
    aeval s (slantSlice x₁ y₁ lam P) =
      MvPolynomial.aeval ![(x₁ : ℂ) + s, (y₁ : ℂ) + (lam : ℂ) * s] P := by
  rw [slantSlice, aeval_sliceZeroW_eq]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    fin_cases i <;> simp

private lemma isRealHyperbolic_slantSlice {x₁ y₁ lam : ℝ} (hlam : 0 < lam)
    {P : MvPolynomial (Fin 2) ℝ} (hP : IsRealStableBivariate P) :
    IsRealHyperbolic (slantSlice x₁ y₁ lam P) := by
  refine isRealHyperbolic_sliceZeroW (Or.inr fun z w hz hw ↦ ?_)
  have heval : MvPolynomial.aeval ![z, w]
      (MvPolynomial.aeval
        ![MvPolynomial.C x₁ + MvPolynomial.X 0,
          MvPolynomial.C y₁ + MvPolynomial.C lam * MvPolynomial.X 0 + MvPolynomial.X 1] P) =
      MvPolynomial.aeval ![(x₁ : ℂ) + z, (y₁ : ℂ) + (lam : ℂ) * z + w] P := by
    clear hP
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      fin_cases i <;> simp
  rw [heval]
  refine hP ((x₁ : ℂ) + z) ((y₁ : ℂ) + (lam : ℂ) * z + w) (by simpa using hz) ?_
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re]
  linarith [mul_pos hlam hz]

private lemma eval_eq_re_aeval (p : ℝ[X]) (t : ℝ) :
    p.eval t = (aeval (t : ℂ) p).re := by
  have hc : aeval (t : ℂ) p = ((p.eval t : ℝ) : ℂ) := by
    induction p using Polynomial.induction_on' with
    | add f g hf hg => simp [hf, hg]
    | monomial m a => simp
  rw [hc, Complex.ofReal_re]

private lemma evalXSlice_approxSymbolPoly_eq (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (n : ℕ) (x : ℝ) :
    evalXSlice x (approxSymbolPoly S n) =
      ∑ k ∈ Finset.range (n + 1),
        C (binomScale n k * (-1 : ℝ) ^ k * (S (X ^ k)).eval x) * X ^ k := by
  refine Polynomial.funext fun y ↦ ?_
  rw [eval_eq_re_aeval, aeval_evalXSlice, aeval_approxSymbolPoly, eval_finsetSum]
  have hrhs : (∑ k ∈ Finset.range (n + 1),
      (((n.choose k : ℂ) / ((n : ℂ) ^ k)) * (-1 : ℂ) ^ k) *
        aeval (x : ℂ) (S (X ^ k)) * (y : ℂ) ^ k) =
      ((∑ k ∈ Finset.range (n + 1),
        binomScale n k * (-1 : ℝ) ^ k * (S (X ^ k)).eval x * y ^ k : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hx : aeval (x : ℂ) (S (X ^ k)) = (((S (X ^ k)).eval x : ℝ) : ℂ) := by
      induction (S (X ^ k)) using Polynomial.induction_on' with
      | add f g hf hg => simp [hf, hg]
      | monomial m a => simp
    rw [hx]
    simp [binomScale]
  rw [hrhs, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

private lemma exists_real_box_bounds {S : ℝ[X] →ₗ[ℝ] ℝ[X]} (hS0 : S ≠ 0)
    {idx : ℕ → ℕ} (hidx : StrictMono idx)
    (hst : ∀ m, IsRealStableBivariate (approxSymbolPoly S (idx m))) :
    ∃ (x₀ η y₀ c_box M_box : ℝ) (M₀ : ℕ),
      0 < η ∧ η ≤ 1 ∧ 0 < y₀ ∧ y₀ ≤ 1 ∧ 0 < c_box ∧ c_box ≤ M_box ∧
      ∀ m ≥ M₀,
        ∀ x ∈ Set.Icc (x₀ - η) (x₀ + η),
        ∀ y ∈ Set.Icc (y₀ / 2) (3 * y₀ / 2),
          c_box ≤ |(evalXSlice x (approxSymbolPoly S (idx m))).eval y| ∧
            |(evalXSlice x (approxSymbolPoly S (idx m))).eval y| ≤ M_box := by
  classical
  have hex_k : ∃ k : ℕ, S (X ^ k) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hS0
    refine LinearMap.ext fun p ↦ ?_
    induction p using Polynomial.induction_on' with
    | add f g hf hg => simp [hf, hg]
    | monomial k a =>
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, hall k, smul_zero,
        LinearMap.zero_apply]
  let r : ℕ := Nat.find hex_k
  have hSr_ne : S (X ^ r) ≠ 0 := Nat.find_spec hex_k
  have hS_lt : ∀ k < r, S (X ^ k) = 0 := fun k hk ↦ by
    by_contra hne; exact Nat.find_min hex_k hk hne
  have hex_x : ∃ x₀ : ℝ, (S (X ^ r)).eval x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hSr_ne (Polynomial.funext fun x ↦ by simpa using hall x)
  obtain ⟨x₀, hx₀⟩ := hex_x
  set δ₀ : ℝ := |(S (X ^ r)).eval x₀| / 2
  have hδ₀_pos : 0 < δ₀ := half_pos (abs_pos.mpr hx₀)
  have hcont_r : Continuous fun x : ℝ ↦ |(S (X ^ r)).eval x| :=
    continuous_abs.comp (S (X ^ r)).continuous
  obtain ⟨η₀, hη₀, hball_x⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont_r) x₀
      (half_lt_self (abs_pos.mpr hx₀))
  set η : ℝ := min (η₀ / 2) 1
  have hη_pos : 0 < η := lt_min (half_pos hη₀) zero_lt_one
  have hη_le1 : η ≤ 1 := min_le_right _ _
  have hSr_ge : ∀ x ∈ Set.Icc (x₀ - η) (x₀ + η), δ₀ ≤ |(S (X ^ r)).eval x| := fun x hx ↦ by
    have hmem : x ∈ Metric.ball x₀ η₀ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have h1 : η < η₀ := (min_le_left _ _).trans_lt (half_lt_self hη₀)
      exact (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans_lt h1
    exact (Set.mem_ofPred.mp (hball_x hmem)).le
  let polyBound : ℝ[X] → ℝ := fun p ↦
    1 + ∑ j ∈ Finset.range (p.natDegree + 1), |p.coeff j| * (|x₀| + 1) ^ j
  have hpolyBound_pos : ∀ p : ℝ[X], 0 < polyBound p := fun p ↦ by
    dsimp [polyBound]
    have hsum : 0 ≤ ∑ j ∈ Finset.range (p.natDegree + 1), |p.coeff j| * (|x₀| + 1) ^ j :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hpolyBound :
      ∀ (p : ℝ[X]), ∀ x ∈ Set.Icc (x₀ - η) (x₀ + η), |p.eval x| ≤ polyBound p := by
    intro p x hx
    have hx_abs : |x| ≤ |x₀| + 1 := by
      have h1 : |x - x₀| ≤ 1 := (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans hη_le1
      have h2 := abs_add_le (x - x₀) x₀
      have h3 : |x - x₀ + x₀| = |x| := by ring_nf
      linarith
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [eval_finsetSum]
    have htri : |∑ j ∈ Finset.range (p.natDegree + 1), (C (p.coeff j) * X ^ j).eval x| ≤
        ∑ j ∈ Finset.range (p.natDegree + 1), |(C (p.coeff j) * X ^ j).eval x| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm : ∑ j ∈ Finset.range (p.natDegree + 1), |(C (p.coeff j) * X ^ j).eval x| ≤
        ∑ j ∈ Finset.range (p.natDegree + 1), |p.coeff j| * (|x₀| + 1) ^ j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [eval_mul, eval_C, eval_pow, eval_X, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx_abs j) (abs_nonneg _)
    dsimp [polyBound]
    linarith
  set B₀ : ℝ := polyBound (S (X ^ r))
  set B₁ : ℝ := polyBound (S (X ^ (r + 1)))
  set B₂ : ℝ := polyBound (S (X ^ (r + 2)))
  set c₀_min : ℝ := δ₀ / (2 * (r.factorial : ℝ))
  have hc₀_pos : 0 < c₀_min := div_pos hδ₀_pos (by positivity)
  set K₁ : ℝ := B₁ / c₀_min
  set K₂ : ℝ := K₁ ^ 2 + 2 * (B₂ / c₀_min)
  have hK₁_pos : 0 < K₁ := div_pos (hpolyBound_pos _) hc₀_pos
  have hK₂_pos : 0 < K₂ := by dsimp [K₂]; positivity
  set y₀ : ℝ := (8 * (K₂ + 1))⁻¹
  have hy₀_pos : 0 < y₀ := by dsimp [y₀]; positivity
  have hy₀_le1 : y₀ ≤ 1 := by
    dsimp [y₀]
    exact inv_le_one_of_one_le₀ (by linarith)
  set c_box : ℝ := (y₀ / 2) ^ r * c₀_min * Real.exp (-(2 * K₁ + 8 * K₂))
  set M_box : ℝ := c_box + (3 * y₀ / 2) ^ r * B₀ * Real.exp (2 * K₁ + 2 * K₂)
  have hc_box_pos : 0 < c_box := by dsimp [c_box]; positivity
  have hM_box_ge : c_box ≤ M_box := by
    dsimp [M_box]
    have : 0 ≤ (3 * y₀ / 2) ^ r * B₀ * Real.exp (2 * K₁ + 2 * K₂) :=
      mul_nonneg (mul_nonneg (by positivity) (hpolyBound_pos _).le) (Real.exp_pos _).le
    linarith
  set M₀ : ℕ := max (2 * r ^ 2 + r + 3) 2
  refine ⟨x₀, η, y₀, c_box, M_box, M₀, hη_pos, hη_le1, hy₀_pos, hy₀_le1, hc_box_pos, hM_box_ge,
    fun m hm x hx y hy ↦ ?_⟩
  set n : ℕ := idx m
  have hmn : m ≤ n := hidx.id_le m
  have hn_ge : M₀ ≤ n := hm.trans hmn
  have hn_r2 : r + 2 ≤ n := by
    have : 2 * r ^ 2 + r + 3 ≤ M₀ := le_max_left _ _; omega
  have hn_2r2 : 2 * r ^ 2 ≤ n := by
    have : 2 * r ^ 2 + r + 3 ≤ M₀ := le_max_left _ _; omega
  have hn1 : 1 ≤ n := by omega
  let g_x : ℝ[X] := ∑ j ∈ Finset.range (n - r + 1),
    C (binomScale n (r + j) * (-1 : ℝ) ^ (r + j) * (S (X ^ (r + j))).eval x) * X ^ j
  have hqx_eq : evalXSlice x (approxSymbolPoly S n) = X ^ r * g_x := by
    rw [evalXSlice_approxSymbolPoly_eq, show n + 1 = r + (n - r + 1) by omega,
      Finset.sum_range_add]
    have hhead : (∑ k ∈ Finset.range r,
        C (binomScale n k * (-1 : ℝ) ^ k * (S (X ^ k)).eval x) * X ^ k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [hS_lt k (Finset.mem_range.mp hk)]; simp
    rw [hhead, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]; ring
  have hqx_hyp : IsRealHyperbolic (evalXSlice x (approxSymbolPoly S n)) :=
    isRealHyperbolic_evalXSlice x (hst m)
  have hg0_coeff : ∀ j ≤ n - r,
      g_x.coeff j = binomScale n (r + j) * (-1 : ℝ) ^ (r + j) * (S (X ^ (r + j))).eval x :=
    fun j hj ↦ by
      dsimp only [g_x]
      rw [finsetSum_coeff, Finset.sum_eq_single j]
      · rw [coeff_C_mul, coeff_X_pow]; simp
      · intro l _ hlj
        rw [coeff_C_mul, coeff_X_pow]
        simp [Ne.symm hlj]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  have hg0_eval : g_x.eval 0 = g_x.coeff 0 := (coeff_zero_eq_eval_zero g_x).symm
  have hg0_ge : c₀_min ≤ |g_x.eval 0| := by
    rw [hg0_eval, hg0_coeff 0 (by omega), add_zero, abs_mul, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg (binomScale_nonneg n r)]
    have hbin : (2 * (r.factorial : ℝ))⁻¹ ≤ binomScale n r := by
      have h1 := half_le_binomScale_mul_factorial hn1 hn_2r2
      have hrf : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      linarith
    calc
      c₀_min = (2 * (r.factorial : ℝ))⁻¹ * δ₀ := by dsimp [c₀_min]; ring
      _ ≤ binomScale n r * |(S (X ^ r)).eval x| :=
          mul_le_mul hbin (hSr_ge x hx) hδ₀_pos.le (binomScale_nonneg n r)
  have hg0_le : |g_x.eval 0| ≤ B₀ := by
    rw [hg0_eval, hg0_coeff 0 (by omega), add_zero, abs_mul, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg (binomScale_nonneg n r)]
    calc
      binomScale n r * |(S (X ^ r)).eval x| ≤ 1 * B₀ :=
        mul_le_mul (binomScale_le_one n r) (hpolyBound _ x hx) (abs_nonneg _) zero_le_one
      _ = B₀ := one_mul B₀
  have hg1_le : |g_x.coeff 1| ≤ B₁ := by
    rw [hg0_coeff 1 (by omega), abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      mul_one, abs_of_nonneg (binomScale_nonneg n (r + 1))]
    calc
      binomScale n (r + 1) * |(S (X ^ (r + 1))).eval x| ≤ 1 * B₁ :=
        mul_le_mul (binomScale_le_one n (r + 1)) (hpolyBound _ x hx) (abs_nonneg _) zero_le_one
      _ = B₁ := one_mul B₁
  have hg2_le : |g_x.coeff 2| ≤ B₂ := by
    rw [hg0_coeff 2 (by omega), abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      mul_one, abs_of_nonneg (binomScale_nonneg n (r + 2))]
    calc
      binomScale n (r + 2) * |(S (X ^ (r + 2))).eval x| ≤ 1 * B₂ :=
        mul_le_mul (binomScale_le_one n (r + 2)) (hpolyBound _ x hx) (abs_nonneg _) zero_le_one
      _ = B₂ := one_mul B₂
  have hg0_ne : g_x.eval 0 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hg0_ge; linarith
  have hg_ne : g_x ≠ 0 := fun h0 ↦ hg0_ne (by simp [h0])
  have hqx_ne : evalXSlice x (approxSymbolPoly S n) ≠ 0 := by
    rw [hqx_eq]
    exact mul_ne_zero (pow_ne_zero r X_ne_zero) hg_ne
  have hg_hyp : IsRealHyperbolic g_x := by
    refine isRealHyperbolic_of_aeval_ne_zero_of_im_pos fun z hz hzero ↦ ?_
    refine hqx_hyp.aeval_ne_zero_of_im_pos hqx_ne hz ?_
    rw [hqx_eq, map_mul, hzero, mul_zero]
  set A : Multiset ℝ := g_x.roots.map fun ρ : ℝ ↦ -ρ⁻¹
  have hfac := eq_C_eval_zero_mul_prodOneAdd hg_hyp hg0_ne
  obtain ⟨_, hcA1, hcA2⟩ := coeff_prodOneAdd A
  have hA_c1 : (prodOneAdd A).coeff 1 = g_x.coeff 1 / g_x.eval 0 := by
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hfac
    rw [coeff_C_mul] at hc
    field_simp [hg0_ne]; linear_combination -hc
  have hA_c2 : (prodOneAdd A).coeff 2 = g_x.coeff 2 / g_x.eval 0 := by
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 2) hfac
    rw [coeff_C_mul] at hc
    field_simp [hg0_ne]; linear_combination -hc
  have hAsum_le : |A.sum| ≤ K₁ := by
    rw [← hcA1, hA_c1, abs_div]
    exact div_le_div₀ (hpolyBound_pos _).le hg1_le hc₀_pos hg0_ge
  have hAsq_le : (A.map (· ^ 2)).sum ≤ K₂ := by
    have heq : (A.map (· ^ 2)).sum = A.sum ^ 2 - 2 * (prodOneAdd A).coeff 2 := by linarith
    have hc2_abs : |(prodOneAdd A).coeff 2| ≤ B₂ / c₀_min := by
      rw [hA_c2, abs_div]
      exact div_le_div₀ (hpolyBound_pos _).le hg2_le hc₀_pos hg0_ge
    have hsq1 : A.sum ^ 2 ≤ K₁ ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_pos hK₁_pos])
    have hc2_neg : -(B₂ / c₀_min) ≤ (prodOneAdd A).coeff 2 := (abs_le.mp hc2_abs).1
    dsimp [K₂]; linarith
  have hy_pos : 0 < y := lt_of_lt_of_le (half_pos hy₀_pos) hy.1
  have hy_le2 : y ≤ 2 := by linarith [hy.2, hy₀_le1]
  have hαy_small : ∀ α ∈ A, |α * y| ≤ 1 / 4 := fun α hα ↦ by
    have hsq : α ^ 2 ≤ K₂ := (sq_le_sum_map_sq hα).trans hAsq_le
    have habs_α : |α| ≤ K₂ + 1 := by
      have : (|α| - 1 / 2) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith [sq_abs α]
    rw [abs_mul, abs_of_pos hy_pos]
    have hy_le : y ≤ 2 * y₀ := by linarith [hy.2]
    calc
      |α| * y ≤ (K₂ + 1) * (2 * y₀) :=
        mul_le_mul habs_α hy_le hy_pos.le (by positivity)
      _ = 1 / 4 := by
        dsimp [y₀]
        field_simp [(by positivity : (0 : ℝ) < K₂ + 1).ne']
        norm_num
  have hpA_pos : 0 < (prodOneAdd A).eval y :=
    lt_of_lt_of_le (Real.exp_pos _) (exp_le_eval_prodOneAdd_of_forall_abs_le A hαy_small)
  have hqx_eval : |(evalXSlice x (approxSymbolPoly S n)).eval y| =
      y ^ r * |g_x.eval 0| * (prodOneAdd A).eval y := by
    rw [hqx_eq, eval_mul, eval_pow, eval_X]
    conv_lhs => rw [hfac]
    rw [eval_mul, eval_C, abs_mul, abs_mul, abs_pow, abs_of_pos hy_pos, abs_of_pos hpA_pos,
      ← mul_assoc]
  rw [hqx_eval]
  refine ⟨?_, ?_⟩
  · have hexp_ge : Real.exp (-(2 * K₁ + 8 * K₂)) ≤ (prodOneAdd A).eval y := by
      refine (Real.exp_le_exp.mpr ?_).trans
        (exp_le_eval_prodOneAdd_of_forall_abs_le A hαy_small)
      have h1 : -(2 * K₁) ≤ A.sum * y := by
        have := neg_abs_le (A.sum * y)
        rw [abs_mul, abs_of_pos hy_pos] at this
        have hm1 : |A.sum| * y ≤ K₁ * 2 :=
          mul_le_mul hAsum_le hy_le2 hy_pos.le hK₁_pos.le
        linarith
      have h2 : (A.map (· ^ 2)).sum * y ^ 2 ≤ K₂ * 4 := by
        have hy2 : y ^ 2 ≤ 4 := by nlinarith
        have hnn : 0 ≤ (A.map (· ^ 2)).sum :=
          Multiset.sum_nonneg fun u hu ↦ by
            rcases Multiset.mem_map.mp hu with ⟨b, -, rfl⟩; positivity
        exact mul_le_mul hAsq_le hy2 (sq_nonneg y) hK₂_pos.le
      linarith
    have hyr : (y₀ / 2) ^ r ≤ y ^ r := pow_le_pow_left₀ (by positivity) hy.1 r
    dsimp [c_box]
    exact mul_le_mul (mul_le_mul hyr hg0_ge hc₀_pos.le (by positivity))
      hexp_ge (Real.exp_pos _).le (by positivity)
  · have hpA_le : (prodOneAdd A).eval y ≤ Real.exp (2 * K₁ + 2 * K₂) := by
      have h1 : (prodOneAdd A).eval y = ‖aeval (y : ℂ) (prodOneAdd A)‖ := by
        have hc : aeval (y : ℂ) (prodOneAdd A) = (((prodOneAdd A).eval y : ℝ) : ℂ) := by
          induction (prodOneAdd A) using Polynomial.induction_on' with
          | add f g hf hg => simp [hf, hg]
          | monomial l a => simp
        rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpA_pos]
      rw [h1]
      refine (norm_aeval_prodOneAdd_le A (y : ℂ)).trans (Real.exp_le_exp.mpr ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos]
      have ht1 : |A.sum| * y ≤ K₁ * 2 :=
        mul_le_mul hAsum_le hy_le2 hy_pos.le hK₁_pos.le
      have hy2 : y ^ 2 ≤ 4 := by nlinarith
      have ht2 : (A.map (· ^ 2)).sum * y ^ 2 ≤ K₂ * 4 :=
        mul_le_mul hAsq_le hy2 (sq_nonneg y) hK₂_pos.le
      linarith
    have hyr : y ^ r ≤ (3 * y₀ / 2) ^ r := pow_le_pow_left₀ hy_pos.le hy.2 r
    have hprod_le : y ^ r * |g_x.eval 0| * (prodOneAdd A).eval y ≤
        (3 * y₀ / 2) ^ r * B₀ * Real.exp (2 * K₁ + 2 * K₂) :=
      mul_le_mul (mul_le_mul hyr hg0_le (abs_nonneg _) (by positivity))
        hpA_le hpA_pos.le (mul_nonneg (by positivity) (hpolyBound_pos _).le)
    dsimp [M_box]; linarith [hc_box_pos]

/-- **Polydisc anchoring for real-stable approximate symbols**: if `S ≠ 0`, `StrictMono idx`, and
every `approxSymbolPoly S (idx m)` is real stable, then there exists a compact polydisc
`closedBall (x₀ + i) ρ₀ ×ˢ closedBall (y₀ + i) ρ₀` in `ℍ²` on which
`‖MvPolynomial.aeval ![z, w] (approxSymbolPoly S (idx m))‖` satisfies uniform positive lower and
upper bounds `[c₁, M₂]` for all `m ≥ M₀`. -/
theorem exists_polydisc_bounds_approxSymbolPoly {S : ℝ[X] →ₗ[ℝ] ℝ[X]} (hS0 : S ≠ 0)
    {idx : ℕ → ℕ} (hidx : StrictMono idx)
    (hst : ∀ m, IsRealStableBivariate (approxSymbolPoly S (idx m))) :
    ∃ (x₀ y₀ ρ₀ c₁ M₂ : ℝ) (M₀ : ℕ),
      0 < ρ₀ ∧ ρ₀ ≤ 1 / 8 ∧ 0 < c₁ ∧ c₁ ≤ M₂ ∧
      ∀ m ≥ M₀,
        ∀ z ∈ Metric.closedBall ((x₀ : ℂ) + Complex.I) ρ₀,
        ∀ w ∈ Metric.closedBall ((y₀ : ℂ) + Complex.I) ρ₀,
          c₁ ≤ ‖MvPolynomial.aeval ![z, w] (approxSymbolPoly S (idx m))‖ ∧
            ‖MvPolynomial.aeval ![z, w] (approxSymbolPoly S (idx m))‖ ≤ M₂ := by
  obtain ⟨x₀, η, y₀, c_box, M_box, M₀, hη_pos, _, hy₀_pos, _, hc_box_pos, hM_box_ge,
    hbox_bounds⟩ := exists_real_box_bounds hS0 hidx hst
  set ρ₀ : ℝ := min (1 / 8) (min (η / 4) (y₀ / 8))
  have hρ₀_pos : 0 < ρ₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hρ₀_le : ρ₀ ≤ 1 / 8 := min_le_left _ _
  set δ_s : ℝ := min (η / 2) (y₀ / 8)
  have hδ_s_pos : 0 < δ_s := lt_min (by positivity) (by positivity)
  set M₂ : ℝ := M_box * Real.exp (((4 / δ_s) * (M_box / c_box + 2 * (M_box / c_box) ^ 2)) * 2 +
    ((16 / δ_s ^ 2) * (M_box / c_box) ^ 2) * 2)
  have hM_box_pos : 0 < M_box := lt_of_lt_of_le hc_box_pos hM_box_ge
  have hM₂_ge : c_box ≤ M₂ := by
    have h1 : 1 ≤ Real.exp (((4 / δ_s) * (M_box / c_box + 2 * (M_box / c_box) ^ 2)) * 2 +
        ((16 / δ_s ^ 2) * (M_box / c_box) ^ 2) * 2) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)
    calc
      c_box ≤ M_box * 1 := by linarith
      _ ≤ M₂ := mul_le_mul_of_nonneg_left h1 hM_box_pos.le
  refine ⟨x₀, y₀, ρ₀, c_box, M₂, M₀, hρ₀_pos, hρ₀_le, hc_box_pos, hM₂_ge,
    fun m hm z hz w hw ↦ ?_⟩
  have hz_norm : ‖z - ((x₀ : ℂ) + Complex.I)‖ ≤ ρ₀ := by simpa [dist_eq_norm] using hz
  have hw_norm : ‖w - ((y₀ : ℂ) + Complex.I)‖ ≤ ρ₀ := by simpa [dist_eq_norm] using hw
  have hz_re : |z.re - x₀| ≤ ρ₀ := by
    have h := (Complex.abs_re_le_norm (z - ((x₀ : ℂ) + Complex.I))).trans hz_norm
    simpa using h
  have hz_im : |z.im - 1| ≤ ρ₀ := by
    have h := (Complex.abs_im_le_norm (z - ((x₀ : ℂ) + Complex.I))).trans hz_norm
    simpa using h
  have hw_re : |w.re - y₀| ≤ ρ₀ := by
    have h := (Complex.abs_re_le_norm (w - ((y₀ : ℂ) + Complex.I))).trans hw_norm
    simpa using h
  have hw_im : |w.im - 1| ≤ ρ₀ := by
    have h := (Complex.abs_im_le_norm (w - ((y₀ : ℂ) + Complex.I))).trans hw_norm
    simpa using h
  have hρ_η : ρ₀ ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_y : ρ₀ ≤ y₀ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hz_im_bounds : 7 / 8 ≤ z.im ∧ z.im ≤ 9 / 8 :=
    ⟨by linarith [(abs_le.mp hz_im).1, hρ₀_le], by linarith [(abs_le.mp hz_im).2, hρ₀_le]⟩
  have hw_im_bounds : 7 / 8 ≤ w.im ∧ w.im ≤ 9 / 8 :=
    ⟨by linarith [(abs_le.mp hw_im).1, hρ₀_le], by linarith [(abs_le.mp hw_im).2, hρ₀_le]⟩
  set lam : ℝ := w.im / z.im
  have hlam_pos : 0 < lam := div_pos (by linarith) (by linarith)
  have hlam_le2 : lam ≤ 2 := by
    dsimp [lam]; rw [div_le_iff₀ (by linarith)]; linarith
  let h_slice : ℝ[X] := slantSlice z.re w.re lam (approxSymbolPoly S (idx m))
  have hh_hyp : IsRealHyperbolic h_slice := isRealHyperbolic_slantSlice hlam_pos (hst m)
  have hh_Icc : ∀ s ∈ Set.Icc (-δ_s) δ_s, c_box ≤ |h_slice.eval s| ∧ |h_slice.eval s| ≤ M_box := by
    intro s hs
    have hs_abs : |s| ≤ δ_s := abs_le.mpr hs
    have hx_mem : z.re + s ∈ Set.Icc (x₀ - η) (x₀ + η) := by
      have h1 := abs_le.mp hz_re
      have h2 : δ_s ≤ η / 2 := min_le_left _ _
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hy_mem : w.re + lam * s ∈ Set.Icc (y₀ / 2) (3 * y₀ / 2) := by
      have h1 := abs_le.mp hw_re
      have h2 : δ_s ≤ y₀ / 8 := min_le_right _ _
      have hls : |lam * s| ≤ 2 * (y₀ / 8) := by
        rw [abs_mul, abs_of_pos hlam_pos]
        exact mul_le_mul hlam_le2 (hs_abs.trans h2) (abs_nonneg s) two_pos.le
      have hls' := abs_le.mp hls
      exact ⟨by linarith, by linarith⟩
    have heq_eval : h_slice.eval s =
        (evalXSlice (z.re + s) (approxSymbolPoly S (idx m))).eval (w.re + lam * s) := by
      rw [eval_eq_re_aeval, eval_eq_re_aeval]
      congr 1
      rw [aeval_slantSlice, aeval_evalXSlice]
      simp [Complex.ofReal_add, Complex.ofReal_mul]
    rw [heq_eval]
    exact hbox_bounds m hm (z.re + s) hx_mem (w.re + lam * s) hy_mem
  have hτ_le2 : |z.im| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpoint : aeval (Complex.I * (z.im : ℂ)) h_slice =
      MvPolynomial.aeval ![z, w] (approxSymbolPoly S (idx m)) := by
    rw [aeval_slantSlice]
    have hz_eq : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
      rw [mul_comm Complex.I]; exact Complex.re_add_im z
    have hw_eq : (w.re : ℂ) + (lam : ℂ) * (Complex.I * (z.im : ℂ)) = w := by
      have hzim_ne : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hmul : (lam : ℂ) * (Complex.I * (z.im : ℂ)) = (w.im : ℂ) * Complex.I := by
        dsimp [lam]; push_cast; field_simp [hzim_ne]
      rw [hmul]; exact Complex.re_add_im w
    rw [hz_eq, hw_eq]
  rw [← hpoint]
  exact slant_real_slice_bounds hh_hyp hδ_s_pos hc_box_pos hM_box_ge hh_Icc hτ_le2

end Polynomial
