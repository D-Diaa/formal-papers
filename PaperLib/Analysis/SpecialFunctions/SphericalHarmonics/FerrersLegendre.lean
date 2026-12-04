module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.SpecialFunctions.GammaMultiplication
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Ferrers Associated Legendre Functions, Gauss's Second Summation, and Mellin Transform

This module develops the Ferrers (associated) Legendre function of the first kind $P_\nu^\mu(x)$
on $(-1, 1)$, Gauss's second summation theorem for ${}_2F_1(a, 1 - a; c; 1/2)$, and the Mellin
transform of $(1 - x^2)^{-\mu/2} P_\nu^\mu(x)$ on $(0, 1)$:

1. **Ferrers associated Legendre function $P_\nu^\mu(x)$ on $(-1, 1)$**:
   - `Complex.ferrersLegendreP`: hypergeometric definition (DLMF 14.3.1) for $x \in (-1, 1)$ and
     zero outside $(-1, 1)$, together with `Complex.ferrersLegendreP_def`,
     `Complex.ferrersLegendreP_of_not_mem_Ioo`, `Complex.ferrersLegendreP_of_mem_Ioo`,
     low-degree evaluations `Complex.ferrersLegendreP_zero_zero` and
     `Complex.ferrersLegendreP_one_zero`, and the prefactor factorization
     `Complex.one_sub_sq_cpow_mul_ferrersLegendreP`.
2. **Gauss's second summation theorem at $z = 1/2$** (DLMF 15.4.28):
   - `Complex.tsum_half_div_gamma_eq`: entire reciprocal-Gamma normalized evaluation
     $$\sum_{n=0}^\infty \frac{(a)_n (1 - a)_n}{n!\,\Gamma(c + n)} 2^{-n}
       = \frac{2^{1 - c}\pi^{1/2}}{\Gamma\!\left(\frac{c + a}{2}\right)
         \Gamma\!\left(\frac{c + 1 - a}{2}\right)}$$
     for all $a, c \in \mathbb{C}$, proved in the strip $0 < \mathrm{Re}(a) < \mathrm{Re}(c)$ via
     Pfaff's transformation, Euler's Beta integral, the Möbius change of variables
     $t = (1 - s)/(1 + s)$ followed by $u = s^2$, and Legendre's duplication formula, and
     extended to all $(a, c) \in \mathbb{C}^2$ by analytic continuation;
   - `Complex.ordinaryHypergeometric_half_eq_gamma_div`: ${}_2F_1(a, 1 - a; c; 1/2)$ when
     $c \notin -\mathbb{N}$.
3. **Mellin transform of $(1 - x^2)^{-\mu/2} P_\nu^\mu(x)$ on $(0, 1)$** (DLMF 14.18.4):
   - `Complex.integrableOn_cpow_mul_ferrersLegendreP` and
     `Complex.integral_cpow_mul_ferrersLegendreP` for $\mathrm{Re}(s) > 0$ and
     $\mathrm{Re}(\mu) < 1$:
     $$\int_0^1 x^{s - 1} (1 - x^2)^{-\mu/2} P_\nu^\mu(x)\,dx
       = \frac{2^{\mu - s}\pi^{1/2}\Gamma(s)}
         {\Gamma\!\left(\frac{2 + s - \mu + \nu}{2}\right)
          \Gamma\!\left(\frac{1 + s - \mu - \nu}{2}\right)},$$
     along with concrete non-vacuity and sharpness witnesses
     `Complex.integral_cpow_mul_ferrersLegendreP_zero_zero_witness` and
     `Complex.not_integrableOn_cpow_mul_ferrersLegendreP_zero_left`.

## Main declarations

* `Complex.ferrersLegendreP`, `Complex.ferrersLegendreP_def`,
  `Complex.ferrersLegendreP_of_not_mem_Ioo`, `Complex.ferrersLegendreP_of_mem_Ioo`,
  `Complex.ferrersLegendreP_zero_zero`, `Complex.ferrersLegendreP_one_zero`,
  `Complex.one_sub_sq_cpow_mul_ferrersLegendreP`.
* `Complex.tsum_half_div_gamma_eq`, `Complex.ordinaryHypergeometric_half_eq_gamma_div`.
* `Complex.integrableOn_cpow_mul_ferrersLegendreP`,
  `Complex.integral_cpow_mul_ferrersLegendreP`,
  `Complex.integral_cpow_mul_ferrersLegendreP_zero_zero_witness`,
  `Complex.not_integrableOn_cpow_mul_ferrersLegendreP_zero_left`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Polynomial
open scoped Nat Topology

namespace Complex

/-! ### 1. Ferrers Associated Legendre Function of the First Kind on `(-1, 1)` -/

/-- The Ferrers (associated) Legendre function of the first kind `P_ν^μ(x)` for `x ∈ (-1, 1)`
(DLMF 14.3.1), defined by
`((1 + x) / (1 - x)) ^ (μ / 2) * ∑' n, ((ν + 1)_n * (-ν)_n / (n! * Γ(1 - μ + n))) * ((1 - x) / 2)^n`
on `Set.Ioo (-1 : ℝ) 1` and `0` elsewhere. -/
def ferrersLegendreP (ν μ : ℂ) (x : ℝ) : ℂ :=
  if x ∈ Set.Ioo (-1 : ℝ) 1 then
    ((1 + (x : ℂ)) / (1 - (x : ℂ))) ^ (μ / 2) *
      ∑' n : ℕ,
        ((ascPochhammer ℂ n).eval (ν + 1) * (ascPochhammer ℂ n).eval (-ν) /
          ((n ! : ℂ) * Gamma (1 - μ + n))) *
        (((1 - (x : ℂ)) / 2) ^ n)
  else 0

/-- Unfolding identity for `Complex.ferrersLegendreP`. -/
theorem ferrersLegendreP_def (ν μ : ℂ) (x : ℝ) :
    ferrersLegendreP ν μ x =
      if x ∈ Set.Ioo (-1 : ℝ) 1 then
        ((1 + (x : ℂ)) / (1 - (x : ℂ))) ^ (μ / 2) *
          ∑' n : ℕ,
            ((ascPochhammer ℂ n).eval (ν + 1) * (ascPochhammer ℂ n).eval (-ν) /
              ((n ! : ℂ) * Gamma (1 - μ + n))) *
            (((1 - (x : ℂ)) / 2) ^ n)
      else 0 :=
  rfl

/-- Outside `(-1, 1)`, `Complex.ferrersLegendreP` vanishes. -/
@[simp, grind =]
theorem ferrersLegendreP_of_not_mem_Ioo {ν μ : ℂ} {x : ℝ} (hx : x ∉ Set.Ioo (-1 : ℝ) 1) :
    ferrersLegendreP ν μ x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Evaluation of `Complex.ferrersLegendreP` inside `(-1, 1)`. -/
theorem ferrersLegendreP_of_mem_Ioo {ν μ : ℂ} {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    ferrersLegendreP ν μ x =
      ((1 + (x : ℂ)) / (1 - (x : ℂ))) ^ (μ / 2) *
        ∑' n : ℕ,
          ((ascPochhammer ℂ n).eval (ν + 1) * (ascPochhammer ℂ n).eval (-ν) /
            ((n ! : ℂ) * Gamma (1 - μ + n))) *
          (((1 - (x : ℂ)) / 2) ^ n) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma ascPochhammer_eval_zero_of_pos {R : Type*} [Semiring R] :
    ∀ {n : ℕ}, 1 ≤ n → (ascPochhammer R n).eval 0 = 0
  | 1, _ => by simp
  | n + 2, _ => by
    rw [ascPochhammer_succ_eval, ascPochhammer_eval_zero_of_pos (by omega : 1 ≤ n + 1), zero_mul]

private lemma ascPochhammer_eval_neg_one_of_two_le {R : Type*} [Ring R] :
    ∀ {n : ℕ}, 2 ≤ n → (ascPochhammer R n).eval (-1) = 0
  | 2, _ => by simp [ascPochhammer_succ_eval]
  | n + 3, _ => by
    rw [ascPochhammer_succ_eval, ascPochhammer_eval_neg_one_of_two_le (by omega : 2 ≤ n + 2),
      zero_mul]

/-- At degree `ν = 0` and order `μ = 0`, `P_0^0(x) = 1` for every `x ∈ (-1, 1)`. -/
theorem ferrersLegendreP_zero_zero {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    ferrersLegendreP 0 0 x = 1 := by
  have hsum :
      (∑' n : ℕ,
          ((ascPochhammer ℂ n).eval (0 + 1) * (ascPochhammer ℂ n).eval (-0) /
            ((n ! : ℂ) * Gamma (1 - 0 + n))) *
          (((1 - (x : ℂ)) / 2) ^ n)) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      simp [ascPochhammer_eval_zero_of_pos hn1]
  rw [ferrersLegendreP_of_mem_Ioo hx, hsum]
  norm_num

/-- At degree `ν = 1` and order `μ = 0`, `P_1^0(x) = x` for every `x ∈ (-1, 1)`. -/
theorem ferrersLegendreP_one_zero {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    ferrersLegendreP 1 0 x = (x : ℂ) := by
  have hsum :
      (∑' n : ℕ,
          ((ascPochhammer ℂ n).eval (1 + 1) * (ascPochhammer ℂ n).eval (-1) /
            ((n ! : ℂ) * Gamma (1 - 0 + n))) *
          (((1 - (x : ℂ)) / 2) ^ n)) = (x : ℂ) := by
    have hfin : ∀ n ∉ Finset.range 2,
        ((ascPochhammer ℂ n).eval (1 + 1) * (ascPochhammer ℂ n).eval (-1) /
          ((n ! : ℂ) * Gamma (1 - 0 + n))) *
        (((1 - (x : ℂ)) / 2) ^ n) = 0 := by
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      simp [ascPochhammer_eval_neg_one_of_two_le hn]
    have hG2 : Gamma ((1 : ℂ) + 1) = 1 := by
      rw [Gamma_add_one 1 one_ne_zero, Gamma_one, mul_one]
    rw [tsum_eq_sum hfin, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, add_zero, sub_zero, ascPochhammer_zero, Polynomial.eval_one,
      mul_one, Nat.factorial_zero, Nat.cast_one, Gamma_one, div_one, pow_zero,
      ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one, hG2, pow_one]
    ring
  rw [ferrersLegendreP_of_mem_Ioo hx, hsum]
  norm_num

private lemma ofReal_cpow_add {a : ℝ} (ha : 0 < a) (z w : ℂ) :
    ((a : ℂ) ^ (z + w)) = (a : ℂ) ^ z * (a : ℂ) ^ w :=
  cpow_add _ _ (ofReal_ne_zero.mpr ha.ne')

private lemma ofReal_div_cpow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (z : ℂ) :
    (((a / b : ℝ) : ℂ) ^ z) = (a : ℂ) ^ z / (b : ℂ) ^ z := by
  have hmul := mul_cpow_ofReal_nonneg (div_nonneg ha hb.le) hb.le z
  rw [← ofReal_mul, div_mul_cancel₀ _ hb.ne'] at hmul
  have hb_ne : (b : ℂ) ^ z ≠ 0 := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hb.ne')]
    exact exp_ne_zero _
  exact eq_div_of_mul_eq hb_ne hmul.symm

private lemma ofReal_cpow_ne_zero {a : ℝ} (ha : 0 < a) (z : ℂ) : (a : ℂ) ^ z ≠ 0 := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne')]
  exact exp_ne_zero _

/-- Prefactor cancellation for `(1 - x^2)^(-μ/2) * P_ν^μ(x)` on `x ∈ (-1, 1)`. -/
theorem one_sub_sq_cpow_mul_ferrersLegendreP {ν μ : ℂ} {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 - (x : ℂ) ^ 2) ^ (-μ / 2) * ferrersLegendreP ν μ x =
      (1 - (x : ℂ)) ^ (-μ) *
        ∑' n : ℕ,
          ((ascPochhammer ℂ n).eval (ν + 1) * (ascPochhammer ℂ n).eval (-ν) /
            ((n ! : ℂ) * Gamma (1 - μ + n))) *
          (((1 - (x : ℂ)) / 2) ^ n) := by
  rw [ferrersLegendreP_of_mem_Ioo hx, ← mul_assoc]
  congr 1
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hx2 : 0 < 1 - x := by linarith [hx.2]
  have hsq : 1 - (x : ℂ) ^ 2 = (((1 - x) * (1 + x) : ℝ) : ℂ) := by push_cast; ring
  have hquot : (1 + (x : ℂ)) / (1 - (x : ℂ)) = (((1 + x) / (1 - x) : ℝ) : ℂ) := by
    push_cast; rfl
  have h1x : 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
  rw [hsq, hquot, h1x, ofReal_mul, mul_cpow_ofReal_nonneg hx2.le hx1.le (-μ / 2),
    ofReal_div_cpow hx1.le hx2]
  have hplus : ((1 + x : ℝ) : ℂ) ^ (-μ / 2) * ((1 + x : ℝ) : ℂ) ^ (μ / 2) = 1 := by
    rw [← ofReal_cpow_add hx1, neg_div, neg_add_cancel, cpow_zero]
  have hminus_inv : ((1 - x : ℝ) : ℂ) ^ (μ / 2) * ((1 - x : ℝ) : ℂ) ^ (-μ / 2) = 1 := by
    rw [← ofReal_cpow_add hx2, neg_div, add_neg_cancel, cpow_zero]
  have hminus_double :
      ((1 - x : ℝ) : ℂ) ^ (-μ / 2) * ((1 - x : ℝ) : ℂ) ^ (-μ / 2) =
        ((1 - x : ℝ) : ℂ) ^ (-μ) := by
    rw [← ofReal_cpow_add hx2]
    congr 1
    ring
  have hne2 : ((1 - x : ℝ) : ℂ) ^ (μ / 2) ≠ 0 := ofReal_cpow_ne_zero hx2 _
  calc (((1 - x : ℝ) : ℂ) ^ (-μ / 2) * ((1 + x : ℝ) : ℂ) ^ (-μ / 2)) *
        (((1 + x : ℝ) : ℂ) ^ (μ / 2) / ((1 - x : ℝ) : ℂ) ^ (μ / 2))
      = (((1 - x : ℝ) : ℂ) ^ (-μ / 2) / ((1 - x : ℝ) : ℂ) ^ (μ / 2)) *
          (((1 + x : ℝ) : ℂ) ^ (-μ / 2) * ((1 + x : ℝ) : ℂ) ^ (μ / 2)) := by ring
    _ = ((1 - x : ℝ) : ℂ) ^ (-μ / 2) / ((1 - x : ℝ) : ℂ) ^ (μ / 2) := by rw [hplus, mul_one]
    _ = ((1 - x : ℝ) : ℂ) ^ (-μ / 2) * ((1 - x : ℝ) : ℂ) ^ (-μ / 2) := by
        rw [div_eq_iff hne2]
        calc ((1 - x : ℝ) : ℂ) ^ (-μ / 2)
            = ((1 - x : ℝ) : ℂ) ^ (-μ / 2) *
                (((1 - x : ℝ) : ℂ) ^ (μ / 2) * ((1 - x : ℝ) : ℂ) ^ (-μ / 2)) := by
              rw [hminus_inv, mul_one]
          _ = ((1 - x : ℝ) : ℂ) ^ (-μ / 2) * ((1 - x : ℝ) : ℂ) ^ (-μ / 2) *
                ((1 - x : ℝ) : ℂ) ^ (μ / 2) := by ring
    _ = ((1 - x : ℝ) : ℂ) ^ (-μ) := hminus_double

/-! ### 2. Gauss's Second Summation Theorem at `z = 1/2` -/

private def halfHyperTerm (a b c : ℂ) (n : ℕ) : ℂ :=
  ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b /
    ((n ! : ℂ) * Gamma (c + n))) * ((1 / 2 : ℂ) ^ n)

private lemma norm_ascPochhammer_le_of_norm_le {R : ℝ} {a : ℂ} (ha : ‖a‖ ≤ R) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval a‖ ≤ (ascPochhammer ℝ n).eval (R + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have h1 : ‖a + (n : ℂ)‖ ≤ (R + 1) + (n : ℝ) := by
      have htri := norm_add_le a (n : ℂ)
      rw [Complex.norm_natCast] at htri
      linarith
    have hpos : 0 ≤ (ascPochhammer ℝ n).eval (R + 1) :=
      (ascPochhammer_pos n (R + 1) (by linarith [norm_nonneg a])).le
    exact mul_le_mul ih h1 (norm_nonneg _) hpos

private lemma real_hasSum_ascPochhammer_div_factorial {b r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n ! : ℝ) * r ^ n) ((1 - r) ^ (-b)) := by
  have hr_c : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hr
  have h := Complex.reCLM.hasSum (hasSum_one_sub_cpow_neg (b : ℂ) hr_c)
  have h1r : 0 < 1 - r := by linarith [(abs_lt.mp hr).2]
  have hrhs : (((1 - (r : ℂ)) ^ (-(b : ℂ))).re) = (1 - r) ^ (-b) := by
    have hbase : 1 - (r : ℂ) = ((1 - r : ℝ) : ℂ) := by push_cast; rfl
    have hexp : -(b : ℂ) = ((-b : ℝ) : ℂ) := by push_cast; rfl
    rw [hbase, hexp, ← ofReal_cpow h1r.le, ofReal_re]
  simp only [reCLM_apply, hrhs] at h
  refine h.congr_fun fun n ↦ ?_
  have hp : (ascPochhammer ℂ n).eval (b : ℂ) = (((ascPochhammer ℝ n).eval b : ℝ) : ℂ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
      push_cast
      rfl
  rw [hp]
  norm_cast

private lemma exists_uniform_bound_halfHyperTerm {R : ℝ} (hR : 0 ≤ R) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ a b c : ℂ, ‖a‖ ≤ R → ‖b‖ ≤ R → ‖c‖ ≤ R →
        ∀ n : ℕ, ‖halfHyperTerm a b c n‖ ≤ u n := by
  let N : ℕ := ⌈R⌉₊ + 1
  have hRN : R + 1 ≤ (N : ℝ) := by
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil R]
  have hpos_p : ∀ m : ℕ, 0 ≤ (ascPochhammer ℝ m).eval (R + 1) := fun m ↦
    (ascPochhammer_pos m (R + 1) (by linarith)).le
  have hcont_inv : ∀ m : ℕ, Continuous (fun w : ℂ ↦ ‖(Gamma (w + m))⁻¹‖) := fun m ↦
    (differentiable_one_div_Gamma.continuous.comp (continuous_id.add continuous_const)).norm
  let M : ℕ → ℝ := fun m ↦
    sSup ((fun w : ℂ ↦ ‖(Gamma (w + m))⁻¹‖) '' Metric.closedBall (0 : ℂ) R)
  have hM_bound : ∀ m : ℕ, ∀ c : ℂ, ‖c‖ ≤ R → ‖(Gamma (c + m))⁻¹‖ ≤ M m := by
    intro m c hc
    have hbdd : BddAbove ((fun w : ℂ ↦ ‖(Gamma (w + m))⁻¹‖) '' Metric.closedBall (0 : ℂ) R) :=
      ((isCompact_closedBall (0 : ℂ) R).image (hcont_inv m)).bddAbove
    exact le_csSup hbdd ⟨c, by simpa [Metric.mem_closedBall, dist_zero_right] using hc, rfl⟩
  have hMN_nonneg : 0 ≤ M N :=
    le_trans (norm_nonneg _) (hM_bound N 0 (by simpa using hR))
  let A : ℕ → ℝ := fun k ↦
    ((ascPochhammer ℝ (k + N)).eval (R + 1) / ((k + N)! : ℝ)) * (3 / 4 : ℝ) ^ (k + N)
  let B : ℕ → ℝ := fun k ↦
    ((ascPochhammer ℝ k).eval (R + 1 + N) / (k ! : ℝ)) * (2 / 3 : ℝ) ^ k
  have hA_sum : Summable A := by
    have h0 : Summable (fun n : ℕ ↦
        (ascPochhammer ℝ n).eval (R + 1) / (n ! : ℝ) * (3 / 4 : ℝ) ^ n) :=
      (real_hasSum_ascPochhammer_div_factorial (b := R + 1) (r := 3 / 4) (by norm_num)).summable
    exact (summable_nat_add_iff N).mpr h0
  have hB_sum : Summable B :=
    (real_hasSum_ascPochhammer_div_factorial (b := R + 1 + N) (r := 2 / 3) (by norm_num)).summable
  have hA_nonneg : ∀ k : ℕ, 0 ≤ A k := fun k ↦ by
    dsimp only [A]
    have h1 := hpos_p (k + N)
    positivity
  have hB_nonneg : ∀ k : ℕ, 0 ≤ B k := fun k ↦ by
    dsimp only [B]
    have h1 : 0 ≤ (ascPochhammer ℝ k).eval (R + 1 + N) :=
      (ascPochhammer_pos k (R + 1 + N) (by linarith)).le
    positivity
  let C₀ : ℝ := M N * (ascPochhammer ℝ N).eval (R + 1) * (2 / 3 : ℝ) ^ N * (∑' j : ℕ, A j)
  have hC₀_nonneg : 0 ≤ C₀ := by
    have hpN := hpos_p N
    have hts : 0 ≤ ∑' j : ℕ, A j := tsum_nonneg hA_nonneg
    positivity
  let u : ℕ → ℝ := fun n ↦
    if n < N then
      ((ascPochhammer ℝ n).eval (R + 1) * (ascPochhammer ℝ n).eval (R + 1) / (n ! : ℝ)) *
        M n * (1 / 2 : ℝ) ^ n
    else
      C₀ * B (n - N)
  refine ⟨u, ?_, ?_⟩
  · rw [← summable_nat_add_iff N]
    refine (hB_sum.mul_left C₀).congr fun k ↦ ?_
    simp [u]
  · intro a b c ha hb hc n
    have hterm_eq : halfHyperTerm a b c n =
        ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b / (n ! : ℂ)) *
          (Gamma (c + n))⁻¹ * ((1 / 2 : ℂ) ^ n) := by
      simp only [halfHyperTerm, div_eq_mul_inv, mul_inv]
      ring
    have hnorm_half : ‖(1 / 2 : ℂ) ^ n‖ = (1 / 2 : ℝ) ^ n := by
      rw [norm_pow, one_div, norm_inv, norm_ofNat, one_div]
    rw [hterm_eq, norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_natCast, hnorm_half]
    have hpa := norm_ascPochhammer_le_of_norm_le ha n
    have hpb := norm_ascPochhammer_le_of_norm_le hb n
    have hpos_pn := hpos_p n
    by_cases hn : n < N
    · simp only [u, hn, ↓reduceIte]
      have hMc := hM_bound n c hc
      gcongr
    · simp only [u, hn, ↓reduceIte]
      have hNn : N ≤ n := Nat.not_lt.mp hn
      set k : ℕ := n - N
      have hnk : n = k + N := (Nat.sub_add_cancel hNn).symm
      have hcs_re : 1 ≤ (c + N).re := by
        have hcre : -R ≤ c.re := by linarith [neg_le_of_abs_le (abs_re_le_norm c |>.trans hc)]
        rw [add_re, natCast_re]
        linarith
      have hG_le : ‖(Gamma (c + n))⁻¹‖ ≤ M N / (k ! : ℝ) := by
        rw [hnk, Nat.add_comm k N, Nat.cast_add, ← add_assoc]
        exact (norm_inv_Gamma_add_natCast_le hcs_re k).trans
          (div_le_div_of_nonneg_right (hM_bound N c hc) (by positivity))
      have hpb_split : (ascPochhammer ℝ (k + N)).eval (R + 1) =
          (ascPochhammer ℝ N).eval (R + 1) * (ascPochhammer ℝ k).eval (R + 1 + N) := by
        have h1 : (X + (N : ℝ[X])) = (X + (N : ℕ[X])).map (algebraMap ℕ ℝ) := by simp
        rw [Nat.add_comm k N, ← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]
        simp
      have hhalf_split : (1 / 2 : ℝ) ^ (k + N) = (3 / 4 : ℝ) ^ (k + N) * (2 / 3 : ℝ) ^ (k + N) := by
        rw [← mul_pow]
        norm_num
      have hAk_le : A k ≤ ∑' j : ℕ, A j := hA_sum.le_tsum k (fun j _ ↦ hA_nonneg j)
      calc ‖(ascPochhammer ℂ n).eval a‖ * ‖(ascPochhammer ℂ n).eval b‖ / (n ! : ℝ) *
            ‖(Gamma (c + n))⁻¹‖ * (1 / 2 : ℝ) ^ n
          ≤ (ascPochhammer ℝ n).eval (R + 1) * (ascPochhammer ℝ n).eval (R + 1) / (n ! : ℝ) *
              (M N / (k ! : ℝ)) * (1 / 2 : ℝ) ^ n := by gcongr
        _ = M N * (ascPochhammer ℝ N).eval (R + 1) * (2 / 3 : ℝ) ^ N * A k * B k := by
            rw [hnk, hhalf_split, pow_add (2 / 3 : ℝ) k N]
            dsimp only [A, B]
            rw [hpb_split]
            ring
        _ ≤ M N * (ascPochhammer ℝ N).eval (R + 1) * (2 / 3 : ℝ) ^ N * (∑' j : ℕ, A j) * B k := by
            have h1 : 0 ≤ M N * (ascPochhammer ℝ N).eval (R + 1) * (2 / 3 : ℝ) ^ N := by
              have hpN := hpos_p N
              positivity
            have h2 := hB_nonneg k
            gcongr

private lemma summable_halfHyperTerm (a b c : ℂ) : Summable (halfHyperTerm a b c) := by
  let R : ℝ := max (max ‖a‖ ‖b‖) ‖c‖
  obtain ⟨u, hu, hbound⟩ := exists_uniform_bound_halfHyperTerm (R := R) (le_trans (norm_nonneg a)
    (le_trans (le_max_left _ _) (le_max_left _ _)))
  exact Summable.of_norm_bounded hu (hbound a b c
    (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _))

private lemma differentiable_ascPochhammer_eval (n : ℕ) :
    Differentiable ℂ (fun a : ℂ ↦ (ascPochhammer ℂ n).eval a) := by
  induction n with
  | zero =>
    simp [differentiable_const]
  | succ n ih =>
    have heq : (fun a : ℂ ↦ (ascPochhammer ℂ (n + 1)).eval a) =
        fun a : ℂ ↦ (ascPochhammer ℂ n).eval a * (a + (n : ℂ)) := by
      ext a
      rw [ascPochhammer_succ_eval]
    rw [heq]
    exact ih.mul (differentiable_id.add (differentiable_const _))

private lemma differentiable_tsum_halfHyperTerm_left (b c : ℂ) :
    Differentiable ℂ (fun a : ℂ ↦ ∑' n : ℕ, halfHyperTerm a b c n) := by
  intro a₀
  let R : ℝ := max (max (‖a₀‖ + 1) ‖b‖) ‖c‖
  have hR : 0 ≤ R := by positivity
  obtain ⟨u, hu, hbound⟩ := exists_uniform_bound_halfHyperTerm hR
  have hdiff : DifferentiableOn ℂ (fun a : ℂ ↦ ∑' n : ℕ, halfHyperTerm a b c n)
      (Metric.ball a₀ 1) := by
    refine differentiableOn_tsum_of_summable_norm hu (fun n ↦ ?_) Metric.isOpen_ball ?_
    · have hpoly : Differentiable ℂ (fun a : ℂ ↦ (ascPochhammer ℂ n).eval a) :=
        differentiable_ascPochhammer_eval n
      exact (((hpoly.mul (differentiable_const _)).div_const _).mul
        (differentiable_const _)).differentiableOn
    · intro n a ha
      rw [Metric.mem_ball, dist_eq_norm] at ha
      have haR : ‖a‖ ≤ R := by
        have htri : ‖a‖ ≤ ‖a - a₀‖ + ‖a₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (a - a₀) a₀
        linarith [le_max_left (‖a₀‖ + 1) ‖b‖, le_max_left (max (‖a₀‖ + 1) ‖b‖) ‖c‖]
      exact hbound a b c haR
        (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_max_right _ _) n
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))

private lemma differentiable_tsum_halfHyperTerm_right (a b : ℂ) :
    Differentiable ℂ (fun c : ℂ ↦ ∑' n : ℕ, halfHyperTerm a b c n) := by
  intro c₀
  let R : ℝ := max (max ‖a‖ ‖b‖) (‖c₀‖ + 1)
  have hR : 0 ≤ R := by positivity
  obtain ⟨u, hu, hbound⟩ := exists_uniform_bound_halfHyperTerm hR
  have hdiff : DifferentiableOn ℂ (fun c : ℂ ↦ ∑' n : ℕ, halfHyperTerm a b c n)
      (Metric.ball c₀ 1) := by
    refine differentiableOn_tsum_of_summable_norm hu (fun n ↦ ?_) Metric.isOpen_ball ?_
    · have hterm : (fun c : ℂ ↦ halfHyperTerm a b c n) = fun c : ℂ ↦
          ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b / (n ! : ℂ)) *
            (Gamma (c + n))⁻¹ * ((1 / 2 : ℂ) ^ n) := by
        ext c
        simp only [halfHyperTerm, div_eq_mul_inv, mul_inv]
        ring
      rw [hterm]
      exact (((differentiable_const _).mul
        (differentiable_one_div_Gamma.comp (differentiable_id.add (differentiable_const _)))).mul
        (differentiable_const _)).differentiableOn
    · intro n c hc
      rw [Metric.mem_ball, dist_eq_norm] at hc
      have hcR : ‖c‖ ≤ R := by
        have htri : ‖c‖ ≤ ‖c - c₀‖ + ‖c₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (c - c₀) c₀
        linarith [le_max_right (max ‖a‖ ‖b‖) (‖c₀‖ + 1)]
      exact hbound a b c
        (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) (le_max_left _ _))
        hcR n
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))

private lemma mobius_symm_integral_eq (a c : ℂ) :
    (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (a - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - 1) *
          ((1 + t : ℝ) : ℂ) ^ (-(c - (1 - a)))) =
      (2 : ℂ) ^ (-2 * a) * betaIntegral ((c - a) / 2) a := by
  let mobius : ℝ → ℝ := fun s ↦ (1 - s) / (1 + s)
  have hbij : Set.BijOn mobius (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1) := by
    refine ⟨fun s hs ↦ ?_, fun s₁ hs₁ s₂ hs₂ h ↦ ?_, fun y hy ↦ ?_⟩
    · have hs1 : 0 < 1 + s := by linarith [hs.1]
      refine ⟨div_pos (sub_pos.mpr hs.2) hs1, ?_⟩
      rw [div_lt_one hs1]
      linarith [hs.1]
    · have hs₁1 : 1 + s₁ ≠ 0 := by linarith [hs₁.1]
      have hs₂1 : 1 + s₂ ≠ 0 := by linarith [hs₂.1]
      have hcross : (1 - s₁) * (1 + s₂) = (1 - s₂) * (1 + s₁) :=
        (div_eq_div_iff hs₁1 hs₂1).mp h
      linarith
    · refine ⟨(1 - y) / (1 + y), ?_, ?_⟩
      · have hy1 : 0 < 1 + y := by linarith [hy.1]
        refine ⟨div_pos (sub_pos.mpr hy.2) hy1, ?_⟩
        rw [div_lt_one hy1]
        linarith [hy.1]
      · have hy1 : 1 + y ≠ 0 := by linarith [hy.1]
        dsimp only [mobius]
        field_simp [hy1]
        ring
  have hderiv1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt mobius (-2 / (1 + s) ^ 2) (Set.Ioo (0 : ℝ) 1) s := by
    intro s hs
    have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
    have hd : HasDerivAt mobius (-2 / (1 + s) ^ 2) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := (hasDerivAt_id s).const_sub 1
      have h2 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := (hasDerivAt_id s).const_add 1
      refine (h1.div h2 hs1).congr_deriv ?_
      field_simp [hs1]
      ring
    exact hd.hasDerivWithinAt
  have hchg1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv1 hbij.injOn
    (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - 1) *
      ((1 + t : ℝ) : ℂ) ^ (-(c - (1 - a))))
  rw [hbij.image_eq] at hchg1
  have hintegrand1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      |-2 / (1 + s) ^ 2| •
          ((mobius s : ℂ) ^ (a - 1) * ((1 - mobius s : ℝ) : ℂ) ^ (c - a - 1) *
            ((1 + mobius s : ℝ) : ℂ) ^ (-(c - (1 - a)))) =
        (2 : ℂ) ^ (1 - 2 * a) *
          ((s : ℂ) ^ (c - a - 1) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 1)) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
    have hs2 : 0 < 1 + s := by linarith
    have habs : |-2 / (1 + s) ^ 2| = 2 / (1 + s) ^ 2 := by
      rw [abs_div, abs_neg, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hs2)]
    rw [habs, real_smul]
    have h1φ : 1 - mobius s = 2 * s / (1 + s) := by
      dsimp only [mobius]
      field_simp [hs2.ne']
      ring
    have h2φ : 1 + mobius s = 2 / (1 + s) := by
      dsimp only [mobius]
      field_simp [hs2.ne']
      ring
    have hsq : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
    dsimp only [mobius]
    rw [h1φ, h2φ, hsq]
    rw [ofReal_div_cpow hs1.le hs2, ofReal_div_cpow (by positivity) hs2,
      ofReal_div_cpow (by norm_num) hs2, ofReal_mul 2 s,
      mul_cpow_ofReal_nonneg (a := 2) (b := s) (by norm_num) hs0.le (c - a - 1),
      ofReal_mul (1 - s) (1 + s),
      mul_cpow_ofReal_nonneg (a := 1 - s) (b := 1 + s) hs1.le hs2.le (a - 1)]
    have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
    have h2pow : ((2 : ℝ) : ℂ) ^ (c - a - 1) * ((2 : ℝ) : ℂ) ^ (-(c - (1 - a))) * (2 : ℂ) =
        (2 : ℂ) ^ (1 - 2 * a) := by
      rw [Complex.ofReal_ofNat, ← cpow_add _ _ h2_ne]
      nth_rw 2 [← cpow_one (2 : ℂ)]
      rw [← cpow_add _ _ h2_ne]
      congr 1
      ring
    have hspow : ((1 + s : ℝ) : ℂ) ^ (-(a - 1)) * ((1 + s : ℝ) : ℂ) ^ (-(c - a - 1)) *
        ((1 + s : ℝ) : ℂ) ^ (c - (1 - a)) * (((2 / (1 + s) ^ 2 : ℝ) : ℂ)) =
        (2 : ℂ) * ((1 + s : ℝ) : ℂ) ^ (a - 1) := by
      have hcast : ((2 / (1 + s) ^ 2 : ℝ) : ℂ) = (2 : ℂ) * ((1 + s : ℝ) : ℂ) ^ (-2 : ℂ) := by
        push_cast
        rw [cpow_neg, cpow_ofNat, div_eq_mul_inv]
      rw [hcast]
      calc ((1 + s : ℝ) : ℂ) ^ (-(a - 1)) * ((1 + s : ℝ) : ℂ) ^ (-(c - a - 1)) *
            ((1 + s : ℝ) : ℂ) ^ (c - (1 - a)) * ((2 : ℂ) * ((1 + s : ℝ) : ℂ) ^ (-2 : ℂ))
          = (2 : ℂ) * ((((1 + s : ℝ) : ℂ) ^ (-(a - 1)) * ((1 + s : ℝ) : ℂ) ^ (-(c - a - 1))) *
              ((1 + s : ℝ) : ℂ) ^ (c - (1 - a)) * ((1 + s : ℝ) : ℂ) ^ (-2 : ℂ)) := by ring
        _ = (2 : ℂ) * ((1 + s : ℝ) : ℂ) ^ (a - 1) := by
            rw [← ofReal_cpow_add hs2, ← ofReal_cpow_add hs2, ← ofReal_cpow_add hs2]
            congr 2
            ring
    have hdiv1 : ((1 - s : ℝ) : ℂ) ^ (a - 1) / ((1 + s : ℝ) : ℂ) ^ (a - 1) =
        ((1 - s : ℝ) : ℂ) ^ (a - 1) * ((1 + s : ℝ) : ℂ) ^ (-(a - 1)) := by
      rw [div_eq_mul_inv, ← cpow_neg]
    have hdiv2 : ((2 : ℝ) : ℂ) ^ (c - a - 1) * (s : ℂ) ^ (c - a - 1) /
        ((1 + s : ℝ) : ℂ) ^ (c - a - 1) =
        ((2 : ℝ) : ℂ) ^ (c - a - 1) * (s : ℂ) ^ (c - a - 1) *
          ((1 + s : ℝ) : ℂ) ^ (-(c - a - 1)) := by
      rw [div_eq_mul_inv, ← cpow_neg]
    have hdiv3 : ((2 : ℝ) : ℂ) ^ (-(c - (1 - a))) /
        ((1 + s : ℝ) : ℂ) ^ (-(c - (1 - a))) =
        ((2 : ℝ) : ℂ) ^ (-(c - (1 - a))) * ((1 + s : ℝ) : ℂ) ^ (c - (1 - a)) := by
      rw [div_eq_mul_inv, ← cpow_neg, neg_neg]
    rw [hdiv1, hdiv2, hdiv3]
    calc (((2 / (1 + s) ^ 2 : ℝ) : ℂ)) *
          (((1 - s : ℝ) : ℂ) ^ (a - 1) * ((1 + s : ℝ) : ℂ) ^ (-(a - 1)) *
            (((2 : ℝ) : ℂ) ^ (c - a - 1) * (s : ℂ) ^ (c - a - 1) *
              ((1 + s : ℝ) : ℂ) ^ (-(c - a - 1))) *
            (((2 : ℝ) : ℂ) ^ (-(c - (1 - a))) * ((1 + s : ℝ) : ℂ) ^ (c - (1 - a))))
        = (((1 + s : ℝ) : ℂ) ^ (-(a - 1)) * ((1 + s : ℝ) : ℂ) ^ (-(c - a - 1)) *
            ((1 + s : ℝ) : ℂ) ^ (c - (1 - a)) * (((2 / (1 + s) ^ 2 : ℝ) : ℂ))) *
            ((2 : ℝ) : ℂ) ^ (c - a - 1) * ((2 : ℝ) : ℂ) ^ (-(c - (1 - a))) *
            ((s : ℂ) ^ (c - a - 1) * ((1 - s : ℝ) : ℂ) ^ (a - 1)) := by ring
      _ = ((2 : ℂ) * ((1 + s : ℝ) : ℂ) ^ (a - 1)) *
            ((2 : ℝ) : ℂ) ^ (c - a - 1) * ((2 : ℝ) : ℂ) ^ (-(c - (1 - a))) *
            ((s : ℂ) ^ (c - a - 1) * ((1 - s : ℝ) : ℂ) ^ (a - 1)) := by rw [hspow]
      _ = (((2 : ℝ) : ℂ) ^ (c - a - 1) * ((2 : ℝ) : ℂ) ^ (-(c - (1 - a))) * (2 : ℂ)) *
            ((s : ℂ) ^ (c - a - 1) * (((1 - s : ℝ) : ℂ) ^ (a - 1) *
              ((1 + s : ℝ) : ℂ) ^ (a - 1))) := by ring
      _ = (2 : ℂ) ^ (1 - 2 * a) *
            ((s : ℂ) ^ (c - a - 1) * (((1 - s : ℝ) : ℂ) ^ (a - 1) *
              ((1 + s : ℝ) : ℂ) ^ (a - 1))) := by rw [h2pow]
  rw [hchg1, setIntegral_congr_fun measurableSet_Ioo hintegrand1, integral_const_mul]
  let ψ : ℝ → ℝ := fun s ↦ s ^ 2
  have hbij2 : Set.BijOn ψ (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1) := by
    refine ⟨fun s hs ↦ ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩,
      fun s₁ hs₁ s₂ hs₂ h ↦ ?_, fun u hu ↦ ⟨Real.sqrt u,
        ⟨Real.sqrt_pos.mpr hu.1,
          (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; exact hu.2)⟩,
        Real.sq_sqrt hu.1.le⟩⟩
    dsimp only [ψ] at h
    nlinarith [hs₁.1, hs₂.1]
  have hderiv2 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt ψ (2 * s) (Set.Ioo (0 : ℝ) 1) s := fun s _ ↦ by
    simpa [ψ] using ((hasDerivAt_pow 2 s).hasDerivWithinAt)
  have hchg2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv2 hbij2.injOn
    (fun u : ℝ ↦ (u : ℂ) ^ ((c - a) / 2 - 1) * ((1 - u : ℝ) : ℂ) ^ (a - 1))
  rw [hbij2.image_eq] at hchg2
  have hintegrand2 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      |2 * s| • (((s ^ 2 : ℝ) : ℂ) ^ ((c - a) / 2 - 1) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 1)) =
        (2 : ℂ) * ((s : ℂ) ^ (c - a - 1) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 1)) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    rw [abs_of_pos (by positivity), real_smul]
    have hsq_cpow : ((s ^ 2 : ℝ) : ℂ) ^ ((c - a) / 2 - 1) = (s : ℂ) ^ (c - a - 2) := by
      have h1 : ((s ^ 2 : ℝ) : ℂ) = (((s * s : ℝ) : ℂ)) := by rw [sq]
      rw [h1, ofReal_mul s s,
        mul_cpow_ofReal_nonneg (a := s) (b := s) hs0.le hs0.le ((c - a) / 2 - 1),
        ← ofReal_cpow_add hs0]
      congr 1
      ring
    have hs_mul : (s : ℂ) * (s : ℂ) ^ (c - a - 2) = (s : ℂ) ^ (c - a - 1) := by
      conv_lhs => arg 1; rw [← cpow_one (s : ℂ)]
      rw [← ofReal_cpow_add hs0]
      congr 1
      ring
    rw [ofReal_mul, ofReal_ofNat, hsq_cpow]
    calc (2 : ℂ) * (s : ℂ) * ((s : ℂ) ^ (c - a - 2) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 1))
        = (2 : ℂ) * (((s : ℂ) * (s : ℂ) ^ (c - a - 2)) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 1)) := by
          ring
      _ = (2 : ℂ) * ((s : ℂ) ^ (c - a - 1) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 1)) := by
          rw [hs_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo hintegrand2, integral_const_mul] at hchg2
  have hbeta_eq : (∫ u in Set.Ioo (0 : ℝ) 1,
      (u : ℂ) ^ ((c - a) / 2 - 1) * ((1 - u : ℝ) : ℂ) ^ (a - 1)) =
      betaIntegral ((c - a) / 2) a := by
    rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by push_cast; rfl
  rw [hbeta_eq] at hchg2
  have hhalf_int : (∫ s in Set.Ioo (0 : ℝ) 1,
      (s : ℂ) ^ (c - a - 1) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 1)) =
      (2 : ℂ)⁻¹ * betaIntegral ((c - a) / 2) a := by
    rw [hchg2, inv_mul_cancel_left₀ (by norm_num : (2 : ℂ) ≠ 0)]
  rw [hhalf_int, ← mul_assoc]
  congr 1
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hinv2 : (2 : ℂ)⁻¹ = (2 : ℂ) ^ (-1 : ℂ) := by rw [cpow_neg_one]
  rw [hinv2, ← cpow_add _ _ h2_ne]
  congr 1
  ring

private lemma ordinaryHypergeometric_half_eq_gamma_div_of_re_pos {a c : ℂ}
    (ha : 0 < a.re) (hca : 0 < (c - a).re) :
    ordinaryHypergeometric a (1 - a) c (1 / 2 : ℂ) =
      (2 : ℂ) ^ (1 - c) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) * Gamma c /
        (Gamma ((c + a) / 2) * Gamma ((c + 1 - a) / 2)) := by
  have hc : 0 < c.re := by
    have hre : (c - a).re = c.re - a.re := sub_re c a
    linarith
  have hc_ne : ∀ n : ℕ, c + n ≠ 0 := fun n h ↦ by
    have hre := congrArg re h
    simp only [add_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let x : ℕ → ℝ := fun n ↦ 1 / 2 - 1 / ((n : ℝ) + 4)
  have hx_mem : ∀ n : ℕ, x n ∈ Set.Ioo (0 : ℝ) (1 / 2) := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 4 := by positivity
    refine ⟨?_, ?_⟩
    · dsimp only [x]
      have : 1 / ((n : ℝ) + 4) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    · dsimp only [x]
      linarith [one_div_pos.mpr hn]
  have hx_real_tendsto : Tendsto x atTop (𝓝 (1 / 2 : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 3)
      refine h1.congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add]
      ring_nf
    have hsub := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0
    simpa [x] using hsub
  have hx_tendsto : Tendsto (fun n : ℕ ↦ (x n : ℂ)) atTop (𝓝 (1 / 2 : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (x n : ℂ)) atTop (𝓝 ((1 / 2 : ℝ) : ℂ)) :=
      (continuous_ofReal.tendsto (1 / 2 : ℝ)).comp hx_real_tendsto
    simpa using h1
  have hlhs_tendsto : Tendsto (fun n : ℕ ↦ ordinaryHypergeometric a (1 - a) c (x n : ℂ))
      atTop (𝓝 (ordinaryHypergeometric a (1 - a) c (1 / 2 : ℂ))) := by
    have hcont : ContinuousAt (ordinaryHypergeometric a (1 - a) c) (1 / 2 : ℂ) :=
      (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a (1 - a) c (1 / 2 : ℂ)
        (by norm_num)).continuousAt
    exact hcont.tendsto.comp hx_tendsto
  let w : ℕ → ℝ := fun n ↦ x n / (x n - 1)
  have hw_bounds : ∀ n : ℕ, -1 < w n ∧ w n < 0 := fun n ↦ by
    have hxn := hx_mem n
    have h1x : x n - 1 < 0 := by linarith [hxn.2]
    refine ⟨?_, div_neg_of_pos_of_neg hxn.1 h1x⟩
    rw [lt_div_iff_of_neg h1x]
    linarith [hxn.2]
  have hw_tendsto : Tendsto w atTop (𝓝 (-1 : ℝ)) := by
    have hsub : Tendsto (fun n : ℕ ↦ x n - 1) atTop (𝓝 (-1 / 2 : ℝ)) := by
      have h1 := hx_real_tendsto.sub (tendsto_const_nhds (x := (1 : ℝ)))
      rwa [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num] at h1
    convert hx_real_tendsto.div hsub (by norm_num : (-1 / 2 : ℝ) ≠ 0) using 1
    norm_num
  let G : ℕ → ℝ → ℂ := fun n t ↦
    (t : ℂ) ^ (a - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - 1) *
      ((1 - t * w n : ℝ) : ℂ) ^ (-(c - (1 - a)))
  let G₀ : ℝ → ℂ := fun t ↦
    (t : ℂ) ^ (a - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - 1) *
      ((1 + t : ℝ) : ℂ) ^ (-(c - (1 - a)))
  let C_dom : ℝ := max 1 ((2 : ℝ) ^ (-(c - (1 - a)).re))
  let bound : ℝ → ℝ := fun t ↦ C_dom * (t ^ (a.re - 1) * (1 - t) ^ ((c - a).re - 1))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff).mpr ⟨ha, hca⟩).const_mul C_dom
  have hG_meas : ∀ n : ℕ, AEStronglyMeasurable (G n) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro n
    have hcont : ContinuousOn (G n) (Set.Ioo (0 : ℝ) 1) := by
      refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
      have h1 : ContinuousAt (fun u : ℝ ↦ (u : ℂ) ^ (a - 1)) t :=
        ContinuousAt.cpow (by fun_prop) (by fun_prop) (Or.inl ht.1)
      have h2 : ContinuousAt (fun u : ℝ ↦ ((1 - u : ℝ) : ℂ) ^ (c - a - 1)) t :=
        ContinuousAt.cpow (by fun_prop) (by fun_prop) (Or.inl (sub_pos.mpr ht.2))
      have htw : 0 < 1 - t * w n := by
        have hwn := hw_bounds n
        nlinarith [ht.1, ht.2, hwn.1, hwn.2]
      have h3 : ContinuousAt (fun u : ℝ ↦ ((1 - u * w n : ℝ) : ℂ) ^ (-(c - (1 - a)))) t :=
        ContinuousAt.cpow (by fun_prop) (by fun_prop) (Or.inl htw)
      exact (h1.mul h2).mul h3
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hG_bound : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ‖G n t‖ ≤ bound t := by
    intro n
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    have hwn := hw_bounds n
    have htw1 : 1 ≤ 1 - t * w n := by nlinarith [ht.1, hwn.2]
    have htw2 : 1 - t * w n ≤ 2 := by nlinarith [ht.2, hwn.1]
    have htw_pos : 0 < 1 - t * w n := by linarith
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    simp only [G, bound, norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1,
      norm_cpow_eq_rpow_re_of_pos h1t_pos, norm_cpow_eq_rpow_re_of_pos htw_pos]
    have hpow_le : (1 - t * w n) ^ (-(c - (1 - a)).re) ≤ C_dom := by
      rcases le_total 0 (-(c - (1 - a)).re) with hy | hy
      · exact (Real.rpow_le_rpow htw_pos.le htw2 hy).trans (le_max_right _ _)
      · have h1 : (1 - t * w n) ^ (-(c - (1 - a)).re) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos htw1 hy
        exact h1.trans (le_max_left _ _)
    have hnonneg : 0 ≤ t ^ (a.re - 1) * (1 - t) ^ ((c - a).re - 1) :=
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg h1t_pos.le _)
    calc t ^ (a - 1).re * (1 - t) ^ (c - a - 1).re * (1 - t * w n) ^ (-(c - (1 - a))).re
        = (1 - t * w n) ^ (-(c - (1 - a)).re) *
            (t ^ (a.re - 1) * (1 - t) ^ ((c - a).re - 1)) := by
          simp only [sub_re, one_re, neg_re]; ring
      _ ≤ C_dom * (t ^ (a.re - 1) * (1 - t) ^ ((c - a).re - 1)) := by gcongr
  have hG_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      Tendsto (fun n : ℕ ↦ G n t) atTop (𝓝 (G₀ t)) := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have hbase : Tendsto (fun n : ℕ ↦ ((1 - t * w n : ℝ) : ℂ)) atTop
        (𝓝 ((1 + t : ℝ) : ℂ)) := by
      have hreal : Tendsto (fun n : ℕ ↦ 1 - t * w n) atTop (𝓝 (1 + t)) := by
        convert tendsto_const_nhds.sub (tendsto_const_nhds.mul hw_tendsto) using 1
        ring_nf
      exact (continuous_ofReal.tendsto (1 + t)).comp hreal
    have hcpow_at : ContinuousAt (fun z : ℂ ↦ z ^ (-(c - (1 - a)))) ((1 + t : ℝ) : ℂ) :=
      ContinuousAt.cpow continuousAt_id continuousAt_const (Or.inl ht1)
    have hcpow : Tendsto (fun n : ℕ ↦ ((1 - t * w n : ℝ) : ℂ) ^ (-(c - (1 - a)))) atTop
        (𝓝 (((1 + t : ℝ) : ℂ) ^ (-(c - (1 - a))))) :=
      hcpow_at.tendsto.comp hbase
    exact tendsto_const_nhds.mul hcpow
  have hint_tendsto := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hG_meas) (Eventually.of_forall hG_bound) hbound_int hG_lim
  have hrhs_tendsto : Tendsto
      (fun n : ℕ ↦ (1 - (x n : ℂ)) ^ (-a) *
        (Gamma c / (Gamma a * Gamma (c - a)) * ∫ t in Set.Ioo (0 : ℝ) 1, G n t))
      atTop
      (𝓝 ((2 : ℂ) ^ a * (Gamma c / (Gamma a * Gamma (c - a)) *
        ∫ t in Set.Ioo (0 : ℝ) 1, G₀ t))) := by
    have hpref : Tendsto (fun n : ℕ ↦ (1 - (x n : ℂ)) ^ (-a)) atTop (𝓝 ((2 : ℂ) ^ a)) := by
      have hbase : Tendsto (fun n : ℕ ↦ 1 - (x n : ℂ)) atTop (𝓝 ((1 / 2 : ℝ) : ℂ)) := by
        convert tendsto_const_nhds.sub hx_tendsto using 1
        push_cast
        ring_nf
      have hcpow_at : ContinuousAt (fun z : ℂ ↦ z ^ (-a)) ((1 / 2 : ℝ) : ℂ) :=
        ContinuousAt.cpow continuousAt_id continuousAt_const (Or.inl (by norm_num))
      have hlim : Tendsto (fun n : ℕ ↦ (1 - (x n : ℂ)) ^ (-a)) atTop
          (𝓝 (((1 / 2 : ℝ) : ℂ) ^ (-a))) :=
        hcpow_at.tendsto.comp hbase
      have h2a : ((1 / 2 : ℝ) : ℂ) ^ (-a) = (2 : ℂ) ^ a := by
        have hmul1 : ((1 / 2 : ℝ) : ℂ) ^ (-a) * ((1 / 2 : ℝ) : ℂ) ^ a = 1 := by
          rw [← ofReal_cpow_add (by norm_num), neg_add_cancel, cpow_zero]
        have hmul2 : (2 : ℂ) ^ a * ((1 / 2 : ℝ) : ℂ) ^ a = 1 := by
          have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := rfl
          rw [h2c, ← mul_cpow_ofReal_nonneg (by norm_num) (by norm_num), ← ofReal_mul,
            mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ofReal_one, one_cpow]
        have hne : ((1 / 2 : ℝ) : ℂ) ^ a ≠ 0 := ofReal_cpow_ne_zero (by norm_num) a
        exact mul_right_cancel₀ hne (hmul1.trans hmul2.symm)
      rwa [h2a] at hlim
    exact hpref.mul (tendsto_const_nhds.mul hint_tendsto)
  have heq_seq : ∀ n : ℕ, ordinaryHypergeometric a (1 - a) c (x n : ℂ) =
      (1 - (x n : ℂ)) ^ (-a) *
        (Gamma c / (Gamma a * Gamma (c - a)) * ∫ t in Set.Ioo (0 : ℝ) 1, G n t) := by
    intro n
    have hxn := hx_mem n
    have hwn := hw_bounds n
    have hx_norm : ‖(x n : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxn.1]
      linarith [hxn.2]
    have hx_div_eq : (x n : ℂ) / ((x n : ℂ) - 1) = (w n : ℂ) := by
      dsimp only [w]
      push_cast
      rfl
    have hx_div_norm : ‖(x n : ℂ) / ((x n : ℂ) - 1)‖ < 1 := by
      rw [hx_div_eq, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨hwn.1, by linarith [hwn.2]⟩
    rw [ordinaryHypergeometric_pfaff_transform a (1 - a) hc_ne hx_norm hx_div_norm,
      _root_.ordinaryHypergeometric_symm a (c - (1 - a)) c,
      ordinaryHypergeometric_eq_gamma_mul_betaIntegral hx_div_norm ha hca]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp only [G]
    rw [hx_div_eq]
    push_cast
    rfl
  have hlim_eq : ordinaryHypergeometric a (1 - a) c (1 / 2 : ℂ) =
      (2 : ℂ) ^ a * (Gamma c / (Gamma a * Gamma (c - a)) *
        ∫ t in Set.Ioo (0 : ℝ) 1, G₀ t) :=
    tendsto_nhds_unique hlhs_tendsto (hrhs_tendsto.congr fun n ↦ (heq_seq n).symm)
  have hca2 : 0 < ((c - a) / 2).re := by
    have : ((c - a) / 2).re = (c - a).re / 2 := by simp
    linarith
  rw [hlim_eq, show (∫ t in Set.Ioo (0 : ℝ) 1, G₀ t) =
      (2 : ℂ) ^ (-2 * a) * betaIntegral ((c - a) / 2) a from mobius_symm_integral_eq a c,
    betaIntegral_eq_Gamma_mul_div _ _ hca2 ha,
    show (c - a) / 2 + a = (c + a) / 2 by ring]
  have hne_neg_nat : ∀ {z : ℂ}, 0 < z.re → ∀ k : ℕ, z ≠ -(k : ℂ) := fun hz k h ↦ by
    have hre := congrArg re h
    simp only [neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero (hne_neg_nat ha)
  have hGca : Gamma (c - a) ≠ 0 := Gamma_ne_zero (hne_neg_nat hca)
  have hdup := prod_range_Gamma_add_div (by norm_num : 0 < (2 : ℕ)) ((c - a) / 2)
  rw [Finset.prod_range_succ, Finset.prod_range_one] at hdup
  have harg1 : (c - a) / 2 + ((1 : ℕ) : ℂ) / (2 : ℕ) = (c + 1 - a) / 2 := by push_cast; ring
  have harg2 : ((2 : ℕ) : ℂ) * ((c - a) / 2) = c - a := by push_cast; ring
  rw [Nat.cast_zero, zero_div, add_zero, harg1, harg2] at hdup
  have hdup_ratio : Gamma ((c - a) / 2) / Gamma (c - a) =
      ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) * (2 : ℂ) ^ (1 - c + a) / Gamma ((c + 1 - a) / 2) := by
    have hpi2 : (2 * Real.pi : ℂ) ^ ((((2 : ℕ) : ℂ) - 1) / 2) =
        (2 : ℂ) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) := by
      have hcast : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      have hexp : (((2 : ℕ) : ℂ) - 1) / 2 = (1 / 2 : ℂ) := by push_cast; ring
      rw [hcast, hexp, ofReal_mul 2 Real.pi,
        mul_cpow_ofReal_nonneg (a := 2) (b := Real.pi) (by norm_num) Real.pi_pos.le (1 / 2 : ℂ)]
      rfl
    rw [hpi2] at hdup
    have hGca1 : Gamma ((c + 1 - a) / 2) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hdup
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (ofReal_cpow_ne_zero (a := 2) (by norm_num) _)
        (ofReal_cpow_ne_zero Real.pi_pos _))
        (ofReal_cpow_ne_zero (a := 2) (by norm_num) _)) hGca hdup.symm
    have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
    have hpow2 : (2 : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ) ^ ((1 : ℂ) / 2 - (c - a)) =
        (2 : ℂ) ^ (1 - c + a) := by
      rw [← cpow_add _ _ h2_ne]
      congr 1
      ring
    rw [div_eq_div_iff hGca hGca1]
    calc Gamma ((c - a) / 2) * Gamma ((c + 1 - a) / 2)
        = (2 : ℂ) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) *
            (2 : ℂ) ^ ((1 : ℂ) / 2 - (c - a)) * Gamma (c - a) := hdup
      _ = ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) *
            ((2 : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ) ^ ((1 : ℂ) / 2 - (c - a))) * Gamma (c - a) := by
          ring
      _ = ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) * (2 : ℂ) ^ (1 - c + a) * Gamma (c - a) := by
          rw [hpow2]
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2_combine : (2 : ℂ) ^ a * (2 : ℂ) ^ (-2 * a) * (2 : ℂ) ^ (1 - c + a) =
      (2 : ℂ) ^ (1 - c) := by
    rw [← cpow_add _ _ h2_ne, ← cpow_add _ _ h2_ne]
    congr 1
    ring
  calc (2 : ℂ) ^ a *
        (Gamma c / (Gamma a * Gamma (c - a)) *
          ((2 : ℂ) ^ (-2 * a) *
            (Gamma ((c - a) / 2) * Gamma a / Gamma ((c + a) / 2))))
      = (2 : ℂ) ^ a * (2 : ℂ) ^ (-2 * a) *
          (Gamma ((c - a) / 2) / Gamma (c - a)) *
          (Gamma c / Gamma ((c + a) / 2)) * (Gamma a / Gamma a) := by ring
    _ = (2 : ℂ) ^ a * (2 : ℂ) ^ (-2 * a) *
          (((Real.pi : ℂ) ^ (1 / 2 : ℂ)) * (2 : ℂ) ^ (1 - c + a) / Gamma ((c + 1 - a) / 2)) *
          (Gamma c / Gamma ((c + a) / 2)) * 1 := by
        rw [hdup_ratio, div_self hGa]
    _ = ((2 : ℂ) ^ a * (2 : ℂ) ^ (-2 * a) * (2 : ℂ) ^ (1 - c + a)) *
          ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) * Gamma c /
          (Gamma ((c + a) / 2) * Gamma ((c + 1 - a) / 2)) := by ring
    _ = (2 : ℂ) ^ (1 - c) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) * Gamma c /
          (Gamma ((c + a) / 2) * Gamma ((c + 1 - a) / 2)) := by rw [h2_combine]

private lemma ascPochhammer_eval_ne_zero {c : ℂ} (hc : ∀ k : ℕ, c + k ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval c ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih (hc n)

private lemma tsum_half_div_gamma_eq_of_re_pos {a c : ℂ} (ha : 0 < a.re) (hca : 0 < (c - a).re) :
    ∑' n : ℕ, halfHyperTerm a (1 - a) c n =
      (2 : ℂ) ^ (1 - c) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) /
        (Gamma ((c + a) / 2) * Gamma ((c + 1 - a) / 2)) := by
  have hc : 0 < c.re := by
    have hre : (c - a).re = c.re - a.re := sub_re c a
    linarith
  have hc_not_neg : ∀ k : ℕ, c ≠ -(k : ℂ) := fun k h ↦ by
    have hre := congrArg re h
    simp only [neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hGc : Gamma c ≠ 0 := Gamma_ne_zero hc_not_neg
  have hc_ne : ∀ n : ℕ, c + n ≠ 0 := fun n h ↦ by
    have hre := congrArg re h
    simp only [add_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2F1_eq : ordinaryHypergeometric a (1 - a) c (1 / 2 : ℂ) =
      Gamma c * ∑' n : ℕ, halfHyperTerm a (1 - a) c n := by
    rw [← (_root_.hasSum_ordinaryHypergeometric a (1 - a) c
        (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)).tsum_eq,
      ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hGn : Gamma (c + n) = (ascPochhammer ℂ n).eval c * Gamma c :=
      (div_eq_iff hGc).mp (Gamma_add_nat_div_Gamma_eq c hc_not_neg)
    have hpc : (ascPochhammer ℂ n).eval c ≠ 0 := ascPochhammer_eval_ne_zero hc_ne n
    simp only [ordinaryHypergeometricCoefficient, halfHyperTerm]
    rw [hGn]
    field_simp [hGc, hpc]
  have hval := ordinaryHypergeometric_half_eq_gamma_div_of_re_pos ha hca
  rw [h2F1_eq] at hval
  apply mul_left_cancel₀ hGc
  rw [hval]
  ring

private lemma analyticOnNhd_rhs_left (c : ℂ) :
    AnalyticOnNhd ℂ (fun a : ℂ ↦
        (2 : ℂ) ^ (1 - c) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) /
          (Gamma ((c + a) / 2) * Gamma ((c + 1 - a) / 2)))
      Set.univ := by
  have hdiff : Differentiable ℂ (fun a : ℂ ↦
      (2 : ℂ) ^ (1 - c) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) *
        ((Gamma ((c + a) / 2))⁻¹ * (Gamma ((c + 1 - a) / 2))⁻¹)) := by
    refine (differentiable_const _).mul (Differentiable.mul ?_ ?_)
    · exact differentiable_one_div_Gamma.comp
        (((differentiable_const _).add differentiable_id).div_const _)
    · exact differentiable_one_div_Gamma.comp
        (((differentiable_const _).sub differentiable_id).div_const _)
  have heq : (fun a : ℂ ↦
      (2 : ℂ) ^ (1 - c) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) /
        (Gamma ((c + a) / 2) * Gamma ((c + 1 - a) / 2))) =
      fun a : ℂ ↦ (2 : ℂ) ^ (1 - c) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) *
        ((Gamma ((c + a) / 2))⁻¹ * (Gamma ((c + 1 - a) / 2))⁻¹) := by
    ext a
    simp only [div_eq_mul_inv, mul_inv]
  rw [heq]
  exact fun z _ ↦ hdiff.analyticAt z

private lemma analyticOnNhd_rhs_right (a : ℂ) :
    AnalyticOnNhd ℂ (fun c : ℂ ↦
        (2 : ℂ) ^ (1 - c) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) /
          (Gamma ((c + a) / 2) * Gamma ((c + 1 - a) / 2)))
      Set.univ := by
  have hdiff : Differentiable ℂ (fun c : ℂ ↦
      ((2 : ℂ) ^ (1 - c) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ))) *
        ((Gamma ((c + a) / 2))⁻¹ * (Gamma ((c + 1 - a) / 2))⁻¹)) := by
    have h2pow : Differentiable ℂ (fun c : ℂ ↦ (2 : ℂ) ^ (1 - c)) :=
      ((differentiable_const (1 : ℂ)).sub differentiable_id).const_cpow (Or.inl (by norm_num))
    refine (h2pow.mul (differentiable_const _)).mul (Differentiable.mul ?_ ?_)
    · exact differentiable_one_div_Gamma.comp
        ((differentiable_id.add (differentiable_const _)).div_const _)
    · exact differentiable_one_div_Gamma.comp
        (((differentiable_id.add (differentiable_const _)).sub
          (differentiable_const _)).div_const _)
  have heq : (fun c : ℂ ↦
      (2 : ℂ) ^ (1 - c) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) /
        (Gamma ((c + a) / 2) * Gamma ((c + 1 - a) / 2))) =
      fun c : ℂ ↦ ((2 : ℂ) ^ (1 - c) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ))) *
        ((Gamma ((c + a) / 2))⁻¹ * (Gamma ((c + 1 - a) / 2))⁻¹) := by
    ext c
    simp only [div_eq_mul_inv, mul_inv]
  rw [heq]
  exact fun z _ ↦ hdiff.analyticAt z

private lemma differentiable_tsum_halfHyperTerm_symm_left (c : ℂ) :
    Differentiable ℂ (fun a : ℂ ↦ ∑' n : ℕ, halfHyperTerm a (1 - a) c n) := by
  intro a₀
  let R : ℝ := max (‖a₀‖ + 2) ‖c‖
  have hR : 0 ≤ R := by positivity
  obtain ⟨u, hu, hbound⟩ := exists_uniform_bound_halfHyperTerm hR
  have hdiff : DifferentiableOn ℂ (fun a : ℂ ↦ ∑' n : ℕ, halfHyperTerm a (1 - a) c n)
      (Metric.ball a₀ 1) := by
    refine differentiableOn_tsum_of_summable_norm hu (fun n ↦ ?_) Metric.isOpen_ball ?_
    · have hp1 : Differentiable ℂ (fun a : ℂ ↦ (ascPochhammer ℂ n).eval a) :=
        differentiable_ascPochhammer_eval n
      have hp2 : Differentiable ℂ (fun a : ℂ ↦ (ascPochhammer ℂ n).eval (1 - a)) :=
        hp1.comp ((differentiable_const _).sub differentiable_id)
      exact (((hp1.mul hp2).div_const _).mul (differentiable_const _)).differentiableOn
    · intro n a ha
      rw [Metric.mem_ball, dist_eq_norm] at ha
      have ha_le : ‖a‖ ≤ ‖a₀‖ + 1 := by
        have htri : ‖a‖ ≤ ‖a - a₀‖ + ‖a₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (a - a₀) a₀
        linarith
      have h1a_le : ‖1 - a‖ ≤ ‖a₀‖ + 2 := by
        calc ‖1 - a‖ ≤ ‖(1 : ℂ)‖ + ‖a‖ := norm_sub_le _ _
          _ = 1 + ‖a‖ := by rw [norm_one]
          _ ≤ ‖a₀‖ + 2 := by linarith
      exact hbound a (1 - a) c
        (le_trans (by linarith) (le_max_left _ _))
        (le_trans h1a_le (le_max_left _ _))
        (le_max_right _ _) n
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))

/-- **Gauss's second summation theorem at `z = 1/2`** in reciprocal-Gamma normalized form
(DLMF 15.4.28), valid for all `a, c : ℂ`:
`∑' n, ((a)_n * (1 - a)_n / (n! * Γ(c + n))) * (1 / 2)^n =`
`2^(1 - c) * π^(1/2) / (Γ((c + a)/2) * Γ((c + 1 - a)/2))`. -/
theorem tsum_half_div_gamma_eq (a c : ℂ) :
    ∑' n : ℕ,
        ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (1 - a) /
          ((n ! : ℂ) * Gamma (c + n))) *
        ((1 / 2 : ℂ) ^ n) =
      (2 : ℂ) ^ (1 - c) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) /
        (Gamma ((c + a) / 2) * Gamma ((c + 1 - a) / 2)) := by
  change (∑' n : ℕ, halfHyperTerm a (1 - a) c n) =
    (2 : ℂ) ^ (1 - c) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) /
      (Gamma ((c + a) / 2) * Gamma ((c + 1 - a) / 2))
  have hstep1 : ∀ c' : ℂ, 2 < c'.re → ∀ a' : ℂ,
      (∑' n : ℕ, halfHyperTerm a' (1 - a') c' n) =
        (2 : ℂ) ^ (1 - c') * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) /
          (Gamma ((c' + a') / 2) * Gamma ((c' + 1 - a') / 2)) := by
    intro c' hc' a'
    have hlhs_ana : AnalyticOnNhd ℂ
        (fun w : ℂ ↦ ∑' n : ℕ, halfHyperTerm w (1 - w) c' n) Set.univ :=
      fun z _ ↦ (differentiable_tsum_halfHyperTerm_symm_left c').analyticAt z
    have hev : (fun w : ℂ ↦ ∑' n : ℕ, halfHyperTerm w (1 - w) c' n) =ᶠ[𝓝 (1 : ℂ)]
        fun w : ℂ ↦ (2 : ℂ) ^ (1 - c') * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) /
          (Gamma ((c' + w) / 2) * Gamma ((c' + 1 - w) / 2)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hw_re : |w.re - 1| < 1 / 2 :=
        lt_of_le_of_lt (by simpa using abs_re_le_norm (w - 1)) hw
      rw [abs_lt] at hw_re
      refine tsum_half_div_gamma_eq_of_re_pos (by linarith) ?_
      rw [sub_re]
      linarith
    exact hlhs_ana.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_rhs_left c')
      isPreconnected_univ (Set.mem_univ (1 : ℂ)) hev (Set.mem_univ a')
  have hlhs_ana2 : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ∑' n : ℕ, halfHyperTerm a (1 - a) w n) Set.univ :=
    fun z _ ↦ (differentiable_tsum_halfHyperTerm_right a (1 - a)).analyticAt z
  have hev2 : (fun w : ℂ ↦ ∑' n : ℕ, halfHyperTerm a (1 - a) w n) =ᶠ[𝓝 (3 : ℂ)]
      fun w : ℂ ↦ (2 : ℂ) ^ (1 - w) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) /
        (Gamma ((w + a) / 2) * Gamma ((w + 1 - a) / 2)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_re : |w.re - 3| < 1 / 2 :=
      lt_of_le_of_lt (by simpa using abs_re_le_norm (w - 3)) hw
    rw [abs_lt] at hw_re
    exact hstep1 w (by linarith) a
  exact hlhs_ana2.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_rhs_right a)
    isPreconnected_univ (Set.mem_univ (3 : ℂ)) hev2 (Set.mem_univ c)

/-- **Gauss's second summation theorem for `₂F₁(a, 1 - a; c; 1 / 2)`** (DLMF 15.4.28), valid
whenever `c` is not a nonpositive integer (`∀ n : ℕ, c + n ≠ 0`). -/
theorem ordinaryHypergeometric_half_eq_gamma_div {a c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0) :
    ordinaryHypergeometric a (1 - a) c (1 / 2 : ℂ) =
      (2 : ℂ) ^ (1 - c) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) * Gamma c /
        (Gamma ((c + a) / 2) * Gamma ((c + 1 - a) / 2)) := by
  have hc_not_neg : ∀ k : ℕ, c ≠ -(k : ℂ) := fun k h ↦ hc k (by linear_combination h)
  have hGc : Gamma c ≠ 0 := Gamma_ne_zero hc_not_neg
  rw [← (_root_.hasSum_ordinaryHypergeometric a (1 - a) c
      (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)).tsum_eq]
  have hterm : (∑' n : ℕ, ordinaryHypergeometricCoefficient a (1 - a) c n * (1 / 2 : ℂ) ^ n) =
      Gamma c * ∑' n : ℕ,
        ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (1 - a) /
          ((n ! : ℂ) * Gamma (c + n))) *
        ((1 / 2 : ℂ) ^ n) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hGn : Gamma (c + n) = (ascPochhammer ℂ n).eval c * Gamma c :=
      (div_eq_iff hGc).mp (Gamma_add_nat_div_Gamma_eq c hc_not_neg)
    have hpc : (ascPochhammer ℂ n).eval c ≠ 0 := ascPochhammer_eval_ne_zero hc n
    simp only [ordinaryHypergeometricCoefficient]
    rw [hGn]
    field_simp [hGc, hpc]
  rw [hterm, tsum_half_div_gamma_eq a c]
  ring

/-! ### 3. Mellin Transform of `(1 - x^2)^(-μ/2) P_ν^μ(x)` on `(0, 1)` -/

private def mellinFerrersTerm (s μ ν : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  halfHyperTerm (ν + 1) (-ν) (1 - μ) n *
    ((x : ℂ) ^ (s - 1) * ((1 - x : ℝ) : ℂ) ^ ((1 - μ + n) - 1))

private lemma mellinFerrersTerm_integrable {s μ : ℂ} (hs : 0 < s.re) (hμ : μ.re < 1)
    (ν : ℂ) (n : ℕ) :
    Integrable (mellinFerrersTerm s μ ν n) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have h1μn : 0 < (1 - μ + n).re := by
    rw [add_re, sub_re, one_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (betaIntegral_convergent hs h1μn)
  exact (hbi.congr_fun (fun x _ ↦ by push_cast; rfl) measurableSet_Ioo).const_mul _

private lemma summable_integral_norm_mellinFerrersTerm {s μ : ℂ} (hs : 0 < s.re)
    (hμ : μ.re < 1) (ν : ℂ) :
    Summable (fun n : ℕ ↦ ∫ x in Set.Ioo (0 : ℝ) 1, ‖mellinFerrersTerm s μ ν n x‖) := by
  have h1μ : 0 < (1 - μ).re := by rw [sub_re, one_re]; linarith
  have hreal_int : IntegrableOn
      (fun x : ℝ ↦ x ^ (s.re - 1) * (1 - x) ^ ((1 - μ).re - 1))
      (Set.Ioo (0 : ℝ) 1) volume :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff).mpr ⟨hs, h1μ⟩
  have hC : Summable (fun n : ℕ ↦ ‖halfHyperTerm (ν + 1) (-ν) (1 - μ) n‖) :=
    (summable_halfHyperTerm (ν + 1) (-ν) (1 - μ)).norm
  refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (hC.mul_right (∫ x in Set.Ioo (0 : ℝ) 1, x ^ (s.re - 1) * (1 - x) ^ ((1 - μ).re - 1)))
  have hnorm_le : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ‖mellinFerrersTerm s μ ν n x‖ ≤
        ‖halfHyperTerm (ν + 1) (-ν) (1 - μ) n‖ *
          (x ^ (s.re - 1) * (1 - x) ^ ((1 - μ).re - 1)) := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    simp only [mellinFerrersTerm, norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1,
      norm_cpow_eq_rpow_re_of_pos h1x, sub_re, add_re, natCast_re, one_re]
    have hpow : (1 - x) ^ (1 - μ.re + (n : ℝ) - 1) ≤ (1 - x) ^ (1 - μ.re - 1) := by
      rw [show 1 - μ.re + (n : ℝ) - 1 = (1 - μ.re - 1) + n by ring,
        Real.rpow_add h1x, Real.rpow_natCast]
      exact mul_le_of_le_one_right (Real.rpow_nonneg h1x.le _)
        (pow_le_one₀ h1x.le (by linarith [hx.1]))
    have hx_nn : 0 ≤ x ^ (s.re - 1) := Real.rpow_nonneg hx.1.le _
    gcongr
  calc ∫ x in Set.Ioo (0 : ℝ) 1, ‖mellinFerrersTerm s μ ν n x‖
      ≤ ∫ x in Set.Ioo (0 : ℝ) 1,
          ‖halfHyperTerm (ν + 1) (-ν) (1 - μ) n‖ *
            (x ^ (s.re - 1) * (1 - x) ^ ((1 - μ).re - 1)) :=
        setIntegral_mono_on (mellinFerrersTerm_integrable hs hμ ν n).norm
          (hreal_int.const_mul _) measurableSet_Ioo hnorm_le
    _ = ‖halfHyperTerm (ν + 1) (-ν) (1 - μ) n‖ *
          ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (s.re - 1) * (1 - x) ^ ((1 - μ).re - 1) :=
        integral_const_mul _ _

private lemma hasSum_mellinFerrersTerm {s μ : ℂ} (ν : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ mellinFerrersTerm s μ ν n x)
      ((x : ℂ) ^ (s - 1) * (1 - (x : ℂ) ^ 2) ^ (-μ / 2) * ferrersLegendreP ν μ x) := by
  have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hcast : ((1 - x : ℝ) : ℂ) = 1 - (x : ℂ) := by push_cast; rfl
  have h1x_norm : ‖1 - (x : ℂ)‖ ≤ 1 := by
    rw [← hcast, Complex.norm_real, Real.norm_of_nonneg h1x_pos.le]
    linarith [hx.1]
  have hsum0 : Summable
      (fun n : ℕ ↦ halfHyperTerm (ν + 1) (-ν) (1 - μ) n * ((1 - (x : ℂ)) ^ n)) := by
    refine Summable.of_norm_bounded (summable_halfHyperTerm (ν + 1) (-ν) (1 - μ)).norm fun n ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h1x_norm)
  have hsum := hsum0.hasSum.mul_left ((x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-μ))
  have hrhs_eq : (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-μ) *
      (∑' n : ℕ, halfHyperTerm (ν + 1) (-ν) (1 - μ) n * ((1 - (x : ℂ)) ^ n)) =
      (x : ℂ) ^ (s - 1) * (1 - (x : ℂ) ^ 2) ^ (-μ / 2) * ferrersLegendreP ν μ x := by
    have htsum_eq :
        (∑' n : ℕ, halfHyperTerm (ν + 1) (-ν) (1 - μ) n * ((1 - (x : ℂ)) ^ n)) =
          ∑' n : ℕ,
            ((ascPochhammer ℂ n).eval (ν + 1) * (ascPochhammer ℂ n).eval (-ν) /
              ((n ! : ℂ) * Gamma (1 - μ + n))) *
            (((1 - (x : ℂ)) / 2) ^ n) := by
      refine tsum_congr fun n ↦ ?_
      simp only [halfHyperTerm, div_pow]
      ring
    have hpre := one_sub_sq_cpow_mul_ferrersLegendreP (ν := ν) (μ := μ) hx_Ioo
    rw [htsum_eq, mul_assoc, ← hpre, ← mul_assoc]
  rw [← hrhs_eq]
  refine hsum.congr_fun fun n ↦ ?_
  have hcpow2 : ((1 - x : ℝ) : ℂ) ^ (-μ) * (((1 - x : ℝ) : ℂ) ^ n) =
      ((1 - x : ℝ) : ℂ) ^ ((1 - μ + n) - 1) := by
    rw [← cpow_natCast ((1 - x : ℝ) : ℂ) n, ← ofReal_cpow_add h1x_pos]
    congr 1
    ring
  dsimp only [mellinFerrersTerm]
  rw [← hcast]
  calc halfHyperTerm (ν + 1) (-ν) (1 - μ) n *
        ((x : ℂ) ^ (s - 1) * ((1 - x : ℝ) : ℂ) ^ ((1 - μ + n) - 1))
      = halfHyperTerm (ν + 1) (-ν) (1 - μ) n *
          ((x : ℂ) ^ (s - 1) *
            (((1 - x : ℝ) : ℂ) ^ (-μ) * (((1 - x : ℝ) : ℂ) ^ n))) := by rw [hcpow2]
    _ = (x : ℂ) ^ (s - 1) * ((1 - x : ℝ) : ℂ) ^ (-μ) *
          (halfHyperTerm (ν + 1) (-ν) (1 - μ) n * (((1 - x : ℝ) : ℂ) ^ n)) := by ring

/-- Integrability of `x ↦ x^(s - 1) * (1 - x^2)^(-μ/2) * P_ν^μ(x)` on `(0, 1)` for `0 < s.re`
and `μ.re < 1`. -/
theorem integrableOn_cpow_mul_ferrersLegendreP {s μ : ℂ} (hs : 0 < s.re) (hμ : μ.re < 1)
    (ν : ℂ) :
    IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (1 - (x : ℂ) ^ 2) ^ (-μ / 2) * ferrersLegendreP ν μ x)
      (Set.Ioo (0 : ℝ) 1) := by
  have h1μ : 0 < (1 - μ).re := by rw [sub_re, one_re]; linarith
  have hreal_int : IntegrableOn
      (fun x : ℝ ↦ x ^ (s.re - 1) * (1 - x) ^ ((1 - μ).re - 1))
      (Set.Ioo (0 : ℝ) 1) volume :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff).mpr ⟨hs, h1μ⟩
  let M : ℝ := ∑' n : ℕ, ‖halfHyperTerm (ν + 1) (-ν) (1 - μ) n‖
  have hC : Summable (fun n : ℕ ↦ ‖halfHyperTerm (ν + 1) (-ν) (1 - μ) n‖) :=
    (summable_halfHyperTerm (ν + 1) (-ν) (1 - μ)).norm
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (1 - (x : ℂ) ^ 2) ^ (-μ / 2) * ferrersLegendreP ν μ x)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) (fun n _ ↦
        (mellinFerrersTerm_integrable hs hμ ν n).aestronglyMeasurable)) ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
    exact (hasSum_mellinFerrersTerm ν hx).tendsto_sum_nat
  refine (hreal_int.const_mul M).mono' hmeas ?_
  refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  rw [← (hasSum_mellinFerrersTerm ν hx).tsum_eq]
  have hsum_x : Summable (fun n : ℕ ↦
      ‖halfHyperTerm (ν + 1) (-ν) (1 - μ) n‖ *
        (x ^ (s.re - 1) * (1 - x) ^ ((1 - μ).re - 1))) :=
    hC.mul_right _
  have hterm_le : ∀ n : ℕ, ‖mellinFerrersTerm s μ ν n x‖ ≤
      ‖halfHyperTerm (ν + 1) (-ν) (1 - μ) n‖ *
        (x ^ (s.re - 1) * (1 - x) ^ ((1 - μ).re - 1)) := by
    intro n
    simp only [mellinFerrersTerm, norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1,
      norm_cpow_eq_rpow_re_of_pos h1x, sub_re, add_re, natCast_re, one_re]
    have hpow : (1 - x) ^ (1 - μ.re + (n : ℝ) - 1) ≤ (1 - x) ^ (1 - μ.re - 1) := by
      rw [show 1 - μ.re + (n : ℝ) - 1 = (1 - μ.re - 1) + n by ring,
        Real.rpow_add h1x, Real.rpow_natCast]
      exact mul_le_of_le_one_right (Real.rpow_nonneg h1x.le _)
        (pow_le_one₀ h1x.le (by linarith [hx.1]))
    have hx_nn : 0 ≤ x ^ (s.re - 1) := Real.rpow_nonneg hx.1.le _
    gcongr
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖mellinFerrersTerm s μ ν n x‖) :=
    hsum_x.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  calc ‖∑' n : ℕ, mellinFerrersTerm s μ ν n x‖
      ≤ ∑' n : ℕ, ‖mellinFerrersTerm s μ ν n x‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖halfHyperTerm (ν + 1) (-ν) (1 - μ) n‖ *
          (x ^ (s.re - 1) * (1 - x) ^ ((1 - μ).re - 1)) :=
        Summable.tsum_le_tsum hterm_le hnorm_sum hsum_x
    _ = M * (x ^ (s.re - 1) * (1 - x) ^ ((1 - μ).re - 1)) := tsum_mul_right

/-- **Mellin transform of `(1 - x^2)^(-μ/2) P_ν^μ(x)` on `(0, 1)`** (DLMF 14.18.4):
for `0 < s.re`, `μ.re < 1`, and any `ν : ℂ`,
`∫ x in Ioo 0 1, x^(s - 1) * (1 - x^2)^(-μ/2) * P_ν^μ(x) =`
`2^(μ - s) * π^(1/2) * Γ(s) / (Γ((2 + s - μ + ν)/2) * Γ((1 + s - μ - ν)/2))`. -/
theorem integral_cpow_mul_ferrersLegendreP {s μ : ℂ} (hs : 0 < s.re) (hμ : μ.re < 1) (ν : ℂ) :
    ∫ x in Set.Ioo (0 : ℝ) 1,
        (x : ℂ) ^ (s - 1) * (1 - (x : ℂ) ^ 2) ^ (-μ / 2) * ferrersLegendreP ν μ x =
      (2 : ℂ) ^ (μ - s) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) * Gamma s /
        (Gamma ((2 + s - μ + ν) / 2) * Gamma ((1 + s - μ - ν) / 2)) := by
  have htsum_int := integral_tsum_of_summable_integral_norm
    (mellinFerrersTerm_integrable hs hμ ν) (summable_integral_norm_mellinFerrersTerm hs hμ ν)
  have hint_eq : (∫ x in Set.Ioo (0 : ℝ) 1, ∑' n : ℕ, mellinFerrersTerm s μ ν n x) =
      ∫ x in Set.Ioo (0 : ℝ) 1,
        (x : ℂ) ^ (s - 1) * (1 - (x : ℂ) ^ 2) ^ (-μ / 2) * ferrersLegendreP ν μ x :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ (hasSum_mellinFerrersTerm ν hx).tsum_eq
  rw [← hint_eq, ← htsum_int]
  have hterm : (∑' n : ℕ, ∫ x in Set.Ioo (0 : ℝ) 1, mellinFerrersTerm s μ ν n x) =
      Gamma s * ∑' n : ℕ,
        ((ascPochhammer ℂ n).eval (ν + 1) * (ascPochhammer ℂ n).eval (1 - (ν + 1)) /
          ((n ! : ℂ) * Gamma ((s + 1 - μ) + n))) *
        ((1 / 2 : ℂ) ^ n) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have h1μn : 0 < (1 - μ + n).re := by
      rw [add_re, sub_re, one_re, natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1μn_not_neg : ∀ k : ℕ, 1 - μ + n ≠ -(k : ℂ) := fun k h ↦ by
      have hre := congrArg re h
      simp only [neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hG1μn : Gamma (1 - μ + n) ≠ 0 := Gamma_ne_zero h1μn_not_neg
    have hFn_int : (∫ x in Set.Ioo (0 : ℝ) 1, mellinFerrersTerm s μ ν n x) =
        halfHyperTerm (ν + 1) (-ν) (1 - μ) n * betaIntegral s (1 - μ + n) := by
      dsimp only [mellinFerrersTerm]
      rw [integral_const_mul]
      congr 1
      rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by push_cast; rfl
    rw [hFn_int, betaIntegral_eq_Gamma_mul_div s (1 - μ + n) hs h1μn]
    have harg_sum : s + (1 - μ + n) = (s + 1 - μ) + n := by ring
    have harg_nu : 1 - (ν + 1) = -ν := by ring
    rw [harg_sum, harg_nu]
    simp only [halfHyperTerm]
    field_simp [hG1μn]
  rw [hterm, tsum_half_div_gamma_eq (ν + 1) (s + 1 - μ)]
  have h1 : 1 - (s + 1 - μ) = μ - s := by ring
  have h2 : (s + 1 - μ + (ν + 1)) / 2 = (2 + s - μ + ν) / 2 := by ring
  have h3 : (s + 1 - μ + 1 - (ν + 1)) / 2 = (1 + s - μ - ν) / 2 := by ring
  rw [h1, h2, h3]
  ring

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness at `ν = 0`, `μ = 0`, `s = 1`: both the Mellin integral and the closed-form
Gamma ratio evaluate to `1`. -/
theorem integral_cpow_mul_ferrersLegendreP_zero_zero_witness :
    (∫ x in Set.Ioo (0 : ℝ) 1,
        (x : ℂ) ^ ((1 : ℂ) - 1) * (1 - (x : ℂ) ^ 2) ^ (-(0 : ℂ) / 2) *
          ferrersLegendreP 0 0 x) = 1 := by
  have h := integral_cpow_mul_ferrersLegendreP (s := 1) (μ := 0) (by norm_num) (by norm_num) 0
  rw [h]
  have hG32 : Gamma ((2 + (1 : ℂ) - 0 + 0) / 2) = (1 / 2 : ℂ) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) := by
    have harg : (2 + (1 : ℂ) - 0 + 0) / 2 = (1 / 2 : ℂ) + 1 := by ring
    rw [harg, Gamma_add_one _ (by norm_num), Gamma_one_half_eq]
  have hG1 : Gamma ((1 + (1 : ℂ) - 0 - 0) / 2) = 1 := by
    have harg : (1 + (1 : ℂ) - 0 - 0) / 2 = 1 := by ring
    rw [harg, Gamma_one]
  have hpi_ne : ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) ≠ 0 := ofReal_cpow_ne_zero Real.pi_pos _
  rw [hG32, hG1, Gamma_one]
  have h2pow : (2 : ℂ) ^ ((0 : ℂ) - 1) = (1 / 2 : ℂ) := by
    rw [zero_sub, cpow_neg_one, one_div]
  rw [h2pow]
  field_simp [hpi_ne]

/-- Endpoint sharpness at `s = 0`: the Mellin integrand for `P_0^0(x) = 1` reduces to `x⁻¹` on
`(0, 1)`, which is not integrable on `Set.Ioo (0 : ℝ) 1`. -/
theorem not_integrableOn_cpow_mul_ferrersLegendreP_zero_left :
    ¬ IntegrableOn
      (fun x : ℝ ↦
        (x : ℂ) ^ ((0 : ℂ) - 1) * (1 - (x : ℂ) ^ 2) ^ (-(0 : ℂ) / 2) *
          ferrersLegendreP 0 0 x)
      (Set.Ioo (0 : ℝ) 1) := by
  intro hint
  have hcongr : IntegrableOn (fun x : ℝ ↦ ((x⁻¹ : ℝ) : ℂ)) (Set.Ioo (0 : ℝ) 1) := by
    refine hint.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    dsimp only
    have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    rw [ferrersLegendreP_zero_zero hx_Ioo]
    simp only [zero_sub, neg_zero, zero_div, cpow_zero, mul_one, cpow_neg_one, ofReal_inv]
  have hre : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioo (0 : ℝ) 1) := by
    simpa [IntegrableOn] using (Complex.reCLM.integrable_comp hcongr)
  have hnot : ¬ IntegrableOn (fun x : ℝ ↦ x ^ ((0 : ℝ) - 1) * (1 - x) ^ ((1 : ℝ) - 1))
      (Set.Ioo (0 : ℝ) 1) := by
    rw [TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff]
    norm_num
  apply hnot
  refine hre.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
  simp [Real.rpow_neg_one]

end Complex
