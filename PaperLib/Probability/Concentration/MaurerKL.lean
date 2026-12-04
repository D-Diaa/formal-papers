module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.Concentration.ChernoffKL
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Concentration.Bentkus
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Maurer's Binary Kullback–Leibler Exponential Moment Bound and Hoeffding's Convex Comparison

Formalization of Maurer's (2004) binary Kullback–Leibler exponential moment bound, Hoeffding's
(1956) binomial convex comparison theorem, and the Robbins–Stirling / midpoint-integral bound.

## Main declarations

- `InformationTheory.convexOn_exp_mul_binaryKLDiv_left`: convexity of
  `p ↦ exp (c * binaryKLDiv p q)` on `Set.Icc 0 1` for `q ∈ (0, 1)`, `c ≥ 0`.
- `ProbabilityTheory.sum_choose_mul_rpow_le_sqrt_pi`,
  `ProbabilityTheory.sum_choose_mul_rpow_le_two_mul_sqrt`: Robbins–Stirling (`2 + exp (1/(12n)) *
  √(πn/2)`) and `2 * √n` bounds on `∑ k ≤ n, C(n, k) (k/n)^k (1 - k/n)^{n-k}` (`1 ≤ n`).
- `ProbabilityTheory.lintegral_exp_card_mul_binaryKL_binomial_le`,
  `ProbabilityTheory.integral_exp_card_mul_binaryKLDiv_binomial_le`: binomial KL exponential moment
  bounds (`1 ≤ n`, all `p : unitInterval` and guarded `p ∈ Set.Ioo 0 1`).
- `ProbabilityTheory.iIndepFun.integral_convex_sum_le_binomial`: Hoeffding's (1956) convex
  comparison for mutually independent `[0, 1]` sums against `Bin(s.card, p)`.
- `ProbabilityTheory.iIndepFun.lintegral_exp_card_mul_binaryKL_le`,
  `ProbabilityTheory.iIndepFun.integrable_exp_card_mul_binaryKLDiv`,
  `ProbabilityTheory.iIndepFun.integral_exp_card_mul_binaryKLDiv_le`,
  `ProbabilityTheory.lintegral_exp_card_mul_binaryKL_pi_le`,
  `ProbabilityTheory.integral_exp_card_mul_binaryKLDiv_pi_le`: Maurer's exponential moment
  inequalities for `iIndepFun` sums and `Measure.pi` i.i.d. observables.
- `ProbabilityTheory.exists_nontrivial_maurerKL_witness`: exact `n = 1` equality `2 = 2 * √1`,
  strict `n = 2` witness `5 / 2 < 2 * √2`, and `p = 0` boundary-guard separation witness.
-/

public section

open Filter MeasureTheory Real Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal Topology

/-! ### Left-argument convexity of `InformationTheory.binaryKLDiv` and its exponential -/

namespace InformationTheory

/-- **Left-argument convexity of the binary-KL exponential**: for every `c ≥ 0` and `q ∈ (0, 1)`,
the map `p ↦ exp (c * binaryKLDiv p q)` is convex on `Set.Icc 0 1`. -/
theorem convexOn_exp_mul_binaryKLDiv_left {c q : ℝ} (hc : 0 ≤ c) (hq0 : 0 < q) (hq1 : q < 1) :
    ConvexOn ℝ (Set.Icc 0 1) (fun p ↦ Real.exp (c * binaryKLDiv p q)) := by
  refine ⟨convex_Icc (0 : ℝ) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hkl := (convexOn_binaryKLDiv_left hq0 hq1).2 hx hy ha hb hab
  have hmul : c * binaryKLDiv (a • x + b • y) q ≤
      a • (c * binaryKLDiv x q) + b • (c * binaryKLDiv y q) := by
    have h := mul_le_mul_of_nonneg_left hkl hc
    simp only [smul_eq_mul] at h ⊢; linarith
  exact (Real.exp_le_exp.mpr hmul).trans
    (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)

end InformationTheory

/-! ### Robbins–Stirling bound and combinatorial Maurer sum estimate -/

namespace ProbabilityTheory

section CombinatorialBound

private lemma stirlingSeq_le_sqrt_pi_mul_exp {n : ℕ} (hn : 1 ≤ n) :
    Stirling.stirlingSeq n ≤ Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs_pos : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
    exact Stirling.stirlingSeq'_pos m
  have hstep : ∀ k : ℕ,
      Real.log (Stirling.stirlingSeq (k + n)) - Real.log (Stirling.stirlingSeq (k + 1 + n)) ≤
        1 / (12 * ((k + n : ℕ) : ℝ)) - 1 / (12 * ((k + 1 + n : ℕ) : ℝ)) := fun k ↦ by
    have h := Stirling.log_stirlingSeq_sdiff_le (k + n)
    have hm_pos : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by positivity
    have hdiff : 1 / (12 * ((k + n : ℕ) : ℝ) * (((k + n : ℕ) : ℝ) + 1)) =
        1 / (12 * ((k + n : ℕ) : ℝ)) - 1 / (12 * ((k + 1 + n : ℕ) : ℝ)) := by
      push_cast; field_simp [hm_pos.ne']; ring
    rw [show k + 1 + n = k + n + 1 by omega] at hdiff ⊢; linarith
  have hbound : ∀ M : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (M + n)) ≤
        1 / (12 * (n : ℝ)) := fun M ↦ by
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range M) ↦ hstep k
    rw [Finset.sum_range_sub' (fun k ↦ Real.log (Stirling.stirlingSeq (k + n))) M,
      Finset.sum_range_sub' (fun k ↦ 1 / (12 * ((k + n : ℕ) : ℝ))) M] at hsum
    simp only [Nat.zero_add] at hsum
    have hnn : 0 ≤ 1 / (12 * ((M + n : ℕ) : ℝ)) := by positivity
    linarith
  have htend_log : Tendsto
      (fun M : ℕ ↦ Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (M + n)))
      atTop (nhds (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) :=
    tendsto_const_nhds.sub ((Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat n)))
  have hlog_le := le_of_tendsto htend_log (Eventually.of_forall hbound)
  have hexp := Real.exp_le_exp.mpr
    (show Real.log (Stirling.stirlingSeq n) ≤ Real.log (Real.sqrt Real.pi) + 1 / (12 * (n : ℝ))
      by linarith)
  rwa [Real.exp_log hs_pos, Real.exp_add, Real.exp_log (Real.sqrt_pos.mpr Real.pi_pos)] at hexp

private lemma factorial_le_exp_mul_stirling {n : ℕ} (hn : 1 ≤ n) :
    (Nat.factorial n : ℝ) ≤ Real.exp (1 / (12 * (n : ℝ))) *
      Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
  have hst := stirlingSeq_le_sqrt_pi_mul_exp hn
  rw [Stirling.stirlingSeq] at hst
  have hmul := (div_le_iff₀ (by positivity :
    0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n)).mp hst
  have hsqrt_eq : Real.sqrt Real.pi * Real.sqrt (2 * (n : ℝ)) =
      Real.sqrt (2 * Real.pi * (n : ℝ)) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring
  calc
    (Nat.factorial n : ℝ) ≤ Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ))) *
        (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := hmul
    _ = Real.exp (1 / (12 * (n : ℝ))) * Real.sqrt (2 * Real.pi * (n : ℝ)) *
        ((n : ℝ) / Real.exp 1) ^ n := by rw [← hsqrt_eq]; ring

private lemma choose_mul_pow_le_stirling_term {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) ≤
      Real.exp (1 / (12 * (n : ℝ))) / Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) *
        ((n : ℝ)⁻¹ * (Real.sqrt (((k : ℝ) / (n : ℝ)) * (1 - (k : ℝ) / (n : ℝ))))⁻¹) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1kn : 1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ n)]; field_simp [hn_pos.ne']
  have h1kn_nn : 0 ≤ 1 - (k : ℝ) / (n : ℝ) := by rw [h1kn]; positivity
  have hchoose_eq : (n.choose k : ℝ) =
      (Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) := by
    rw [eq_div_iff (by positivity), ← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
  have hfrac : (n.choose k : ℝ) ≤
      (Real.exp (1 / (12 * (n : ℝ))) * Real.sqrt (2 * Real.pi * (n : ℝ)) *
        ((n : ℝ) / Real.exp 1) ^ n) /
      (Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
        (Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)) *
          (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) := by
    rw [hchoose_eq]
    exact div_le_div₀ (by positivity) (factorial_le_exp_mul_stirling (by omega)) (by positivity)
      (mul_le_mul (Stirling.le_factorial_stirling k) (Stirling.le_factorial_stirling (n - k))
        (by positivity) (by positivity))
  have hmul := mul_le_mul_of_nonneg_right hfrac
    (mul_nonneg (pow_nonneg (div_nonneg hk_pos.le hn_pos.le) k) (pow_nonneg h1kn_nn (n - k)))
  have hpow_cancel :
      (((n : ℝ) / Real.exp 1) ^ n * (((k : ℝ) / (n : ℝ)) ^ k *
        (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k))) /
      (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) = 1 := by
    have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hpow_n : ((n : ℝ) / Real.exp 1) ^ n =
        ((n : ℝ) / Real.exp 1) ^ k * ((n : ℝ) / Real.exp 1) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : k ≤ n)]
    have h1 : ((n : ℝ) / Real.exp 1) ^ k * ((k : ℝ) / (n : ℝ)) ^ k =
        ((k : ℝ) / Real.exp 1) ^ k := by rw [← mul_pow]; congr 1; field_simp [hn_pos.ne']
    have h2 : ((n : ℝ) / Real.exp 1) ^ (n - k) * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k) =
        (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) := by
      rw [← mul_pow]; congr 1; field_simp [hn_pos.ne']
    rw [hpow_n]
    calc
      (((n : ℝ) / Real.exp 1) ^ k * ((n : ℝ) / Real.exp 1) ^ (n - k) *
          (((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k))) /
        (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))
        = ((((n : ℝ) / Real.exp 1) ^ k * ((k : ℝ) / (n : ℝ)) ^ k) *
            (((n : ℝ) / Real.exp 1) ^ (n - k) * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k))) /
          (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) := by ring
      _ = 1 := by rw [h1, h2, div_self (by positivity)]
  have hsqrt_eq : Real.sqrt (2 * Real.pi * (n : ℝ)) /
      (Real.sqrt (2 * Real.pi * (k : ℝ)) * Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ))) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (n : ℝ) *
        ((n : ℝ)⁻¹ * (Real.sqrt (((k : ℝ) / (n : ℝ)) * (((n - k : ℕ) : ℝ) / (n : ℝ))))⁻¹) := by
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    rw [Real.sqrt_mul h2pi_pos.le (n : ℝ), Real.sqrt_mul h2pi_pos.le (k : ℝ),
      Real.sqrt_mul h2pi_pos.le ((n - k : ℕ) : ℝ), Real.sqrt_mul (div_nonneg hk_pos.le hn_pos.le),
      Real.sqrt_div hk_pos.le (n : ℝ), Real.sqrt_div hnk_pos.le (n : ℝ)]
    have h1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
    have h2 : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    have h3 : Real.sqrt ((n - k : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnk_pos).ne'
    have h4 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [h1, h2, h3, h4, hn_pos.ne']; rw [sq, Real.mul_self_sqrt hn_pos.le]
  rw [mul_assoc (n.choose k : ℝ)]
  refine hmul.trans_eq ?_
  rw [h1kn]
  calc
    Real.exp (1 / (12 * (n : ℝ))) * Real.sqrt (2 * Real.pi * (n : ℝ)) *
        ((n : ℝ) / Real.exp 1) ^ n /
      (Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
        (Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)) *
          (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) *
      (((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k))
      = Real.exp (1 / (12 * (n : ℝ))) *
        (Real.sqrt (2 * Real.pi * (n : ℝ)) /
          (Real.sqrt (2 * Real.pi * (k : ℝ)) * Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)))) *
        ((((n : ℝ) / Real.exp 1) ^ n * (((k : ℝ) / (n : ℝ)) ^ k *
            (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k))) /
          (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) := by ring
    _ = _ := by rw [hpow_cancel, mul_one, hsqrt_eq, div_eq_mul_inv]; ring

private noncomputable def arcsinKernel (t : ℝ) : ℝ := (Real.sqrt (t * (1 - t)))⁻¹

private lemma continuousOn_arcsinKernel : ContinuousOn arcsinKernel (Set.Ioo (0 : ℝ) 1) := by
  intro t ht
  have hne : Real.sqrt (t * (1 - t)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2))).ne'
  exact (((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).sqrt).inv₀
    hne).continuousWithinAt

private lemma convexOn_arcsinKernel : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) arcsinKernel := by
  let u : ℝ → ℝ := fun t ↦ t * (1 - t)
  let f' : ℝ → ℝ := fun t ↦ (t - 1 / 2) * (u t) ^ (-(3 / 2 : ℝ))
  let f'' : ℝ → ℝ := fun t ↦
    (u t) ^ (-(3 / 2 : ℝ)) + 3 * (t - 1 / 2) ^ 2 * (u t) ^ (-(5 / 2 : ℝ))
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (1 - 2 * x) x := fun x ↦
    ((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).congr_deriv
      (by simp only [Pi.sub_apply, id_eq]; ring)
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo 0 1) continuousOn_arcsinKernel
    (f' := f') (f'' := f'') ?_ ?_ ?_
  · intro x hx
    rw [isOpen_Ioo.interior_eq] at hx
    have hx_pos : 0 < u x := mul_pos hx.1 (sub_pos.mpr hx.2)
    have heq : arcsinKernel =ᶠ[𝓝 x] fun t ↦ (u t) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      dsimp only [arcsinKernel, u]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (mul_pos ht.1 (sub_pos.mpr ht.2)).le]
    have hderiv : HasDerivAt (fun t ↦ (u t) ^ (-(1 / 2 : ℝ))) (f' x) x :=
      ((hu_deriv x).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hx_pos.ne')).congr_deriv (by
        rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; dsimp only [f']; ring)
    exact (hderiv.congr_of_eventuallyEq heq).hasDerivWithinAt
  · intro x hx
    rw [isOpen_Ioo.interior_eq] at hx
    have hx_pos : 0 < u x := mul_pos hx.1 (sub_pos.mpr hx.2)
    have hlin : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
    have hprod := hlin.mul ((hu_deriv x).rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hx_pos.ne'))
    refine (hprod.congr_deriv ?_).hasDerivWithinAt
    rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; dsimp only [f'']; ring
  · intro x hx
    rw [isOpen_Ioo.interior_eq] at hx
    have hx_pos : 0 < u x := mul_pos hx.1 (sub_pos.mpr hx.2)
    dsimp only [f'']; positivity

private lemma hasDerivAt_two_mul_arcsin_sqrt {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ 2 * Real.arcsin (Real.sqrt x)) (arcsinKernel t) t := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hsqrt_lt1 : Real.sqrt t < 1 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr (by linarith)
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have harc := (Real.hasDerivAt_arcsin (by linarith) hsqrt_lt1.ne).comp t
    (Real.hasDerivAt_sqrt ht0.ne')
  refine (harc.const_mul 2).congr_deriv ?_
  dsimp only [arcsinKernel]
  rw [Real.sq_sqrt ht0.le, Real.sqrt_mul ht0.le]
  have hsqrt1_ne : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr ht1).ne'
  field_simp [hsqrt_pos.ne', hsqrt1_ne]

private lemma sum_midpoint_arcsinKernel_le_pi {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, (n : ℝ)⁻¹ * arcsinKernel ((k : ℝ) / (n : ℝ)) ≤ Real.pi := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let a : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) - 1) / (2 * (n : ℝ))
  have ha_mem : ∀ k ∈ Set.Ico 1 (n + 1), a k ∈ Set.Ioo (0 : ℝ) 1 := fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp hk.2)
    exact ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
  have ha_mono : ∀ k ∈ Set.Ico 1 n, a k < a (k + 1) := fun k _ ↦ by
    dsimp only [a]; rw [div_lt_div_iff_of_pos_right (by positivity)]; push_cast; linarith
  have ha_sub : ∀ k ∈ Set.Ico 1 n, Set.Icc (a k) (a (k + 1)) ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro k hk t ht
    rw [Set.mem_Ico] at hk
    exact ⟨(ha_mem k ⟨hk.1, by omega⟩).1.trans_le ht.1,
      ht.2.trans_lt (ha_mem (k + 1) ⟨by omega, by omega⟩).2⟩
  have hcell : ∀ k ∈ Finset.Ico 1 n,
      (n : ℝ)⁻¹ * arcsinKernel ((k : ℝ) / (n : ℝ)) ≤ ∫ t in a k..a (k + 1), arcsinKernel t := by
    intro k hk
    have hk_set : k ∈ Set.Ico 1 n := Finset.mem_Ico.mp hk
    have hle : a k ≤ a (k + 1) := (ha_mono k hk_set).le
    have hvol_ne0 : volume (Set.Icc (a k) (a (k + 1))) ≠ 0 := by
      rw [Real.volume_Icc, ne_eq, ENNReal.ofReal_eq_zero]; linarith [ha_mono k hk_set]
    have hcont_sub := continuousOn_arcsinKernel.mono (ha_sub k hk_set)
    have hjensen := (convexOn_arcsinKernel.subset (ha_sub k hk_set)
      (convex_Icc _ _)).map_set_average_le hcont_sub isClosed_Icc hvol_ne0 measure_Icc_lt_top.ne
      (ae_restrict_mem measurableSet_Icc) continuousOn_id.integrableOn_Icc
      hcont_sub.integrableOn_Icc
    have hvol_real : volume.real (Set.Icc (a k) (a (k + 1))) = (n : ℝ)⁻¹ := by
      rw [Real.volume_real_Icc_of_le hle]; dsimp only [a]; push_cast; field_simp [hn_pos.ne']; ring
    have havg_id : ⨍ t in Set.Icc (a k) (a (k + 1)), t = (k : ℝ) / (n : ℝ) := by
      rw [setAverage_eq, smul_eq_mul, hvol_real, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hle, integral_id]
      dsimp only [a]; push_cast; field_simp [hn_pos.ne']; ring
    have havg_f : ⨍ t in Set.Icc (a k) (a (k + 1)), arcsinKernel t =
        (n : ℝ) * ∫ t in a k..a (k + 1), arcsinKernel t := by
      rw [setAverage_eq, smul_eq_mul, hvol_real, inv_inv, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hle]
    rw [havg_id, havg_f] at hjensen
    calc
      (n : ℝ)⁻¹ * arcsinKernel ((k : ℝ) / (n : ℝ))
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ∫ t in a k..a (k + 1), arcsinKernel t) :=
          mul_le_mul_of_nonneg_left hjensen (inv_nonneg.mpr hn_pos.le)
      _ = ∫ t in a k..a (k + 1), arcsinKernel t := by
          rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hint_adj : ∀ k ∈ Set.Ico 1 n, IntervalIntegrable arcsinKernel volume (a k) (a (k + 1)) :=
    fun k hk ↦ (continuousOn_arcsinKernel.mono fun t ht ↦ by
      rw [Set.uIcc_of_le (ha_mono k hk).le] at ht; exact ha_sub k hk ht).intervalIntegrable
  have ha1_le_an : a 1 ≤ a n := by
    dsimp only [a]; rw [div_le_div_iff_of_pos_right (by positivity)]
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast; linarith
  have hsub_full : Set.uIcc (a 1) (a n) ⊆ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le ha1_le_an]
    exact fun t ht ↦ ⟨(ha_mem 1 ⟨le_rfl, by omega⟩).1.trans_le ht.1,
      ht.2.trans_lt (ha_mem n ⟨by omega, Nat.lt_succ_self n⟩).2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_two_mul_arcsin_sqrt (hsub_full ht))
    (continuousOn_arcsinKernel.mono hsub_full).intervalIntegrable
  have hlo_nn : 0 ≤ 2 * Real.arcsin (Real.sqrt (a 1)) :=
    mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _))
  have hhi_le : 2 * Real.arcsin (Real.sqrt (a n)) ≤ Real.pi := by
    linarith [Real.arcsin_le_pi_div_two (Real.sqrt (a n))]
  calc
    ∑ k ∈ Finset.Ico 1 n, (n : ℝ)⁻¹ * arcsinKernel ((k : ℝ) / (n : ℝ))
      ≤ ∑ k ∈ Finset.Ico 1 n, ∫ t in a k..a (k + 1), arcsinKernel t := Finset.sum_le_sum hcell
    _ = ∫ t in a 1..a n, arcsinKernel t :=
        intervalIntegral.sum_integral_adjacent_intervals_Ico (by omega : 1 ≤ n) hint_adj
    _ = 2 * Real.arcsin (Real.sqrt (a n)) - 2 * Real.arcsin (Real.sqrt (a 1)) := hftc
    _ ≤ Real.pi := by linarith

/-- **Robbins–Stirling combinatorial bound on the Maurer binomial sum**: for every `n ≥ 1`,
`∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) ≤
  2 + exp (1 / (12 * n)) * √(π * n / 2)`. -/
theorem sum_choose_mul_rpow_le_sqrt_pi {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) ≤
      2 + Real.exp (1 / (12 * (n : ℝ))) * Real.sqrt (Real.pi * (n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num [Finset.sum_range_succ, Finset.range_zero]; positivity
  · have htermn : (n.choose n : ℝ) * ((n : ℝ) / (n : ℝ)) ^ n *
        (1 - (n : ℝ) / (n : ℝ)) ^ (n - n) = 1 := by simp [div_self hn_pos.ne']
    have hterm0 : (n.choose 0 : ℝ) * ((0 : ℕ) / (n : ℝ)) ^ 0 *
        (1 - (0 : ℕ) / (n : ℝ)) ^ (n - 0) = 1 := by simp
    have hbij : ∑ k ∈ Finset.range (n - 1),
        (n.choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (k + 1) *
          (1 - ((k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - (k + 1)) =
        ∑ k ∈ Finset.Ico 1 n,
          (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) :=
      Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hb; omega),
          by rw [Finset.mem_Ico] at hb; omega⟩)
        (fun _ _ ↦ rfl)
    have hsplit0 : ∑ k ∈ Finset.range n,
        (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) =
        1 + ∑ k ∈ Finset.Ico 1 n,
          (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) := by
      nth_rw 1 [show n = (n - 1) + 1 by omega]
      rw [Finset.sum_range_succ', hterm0, hbij]; ring
    have hsplit_full : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) =
        2 + ∑ k ∈ Finset.Ico 1 n,
          (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) := by
      rw [Finset.sum_range_succ, htermn, hsplit0]; ring
    have hsqrt_id : Real.sqrt (n : ℝ) * Real.pi / Real.sqrt (2 * Real.pi) =
        Real.sqrt (Real.pi * (n : ℝ) / 2) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      rw [sq, Real.mul_self_sqrt Real.pi_pos.le]
    have hinterior_le : ∑ k ∈ Finset.Ico 1 n,
        (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) ≤
        Real.exp (1 / (12 * (n : ℝ))) * Real.sqrt (Real.pi * (n : ℝ) / 2) := by
      calc
        ∑ k ∈ Finset.Ico 1 n,
            (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k)
          ≤ ∑ k ∈ Finset.Ico 1 n,
              (Real.exp (1 / (12 * (n : ℝ))) / Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ)) *
                ((n : ℝ)⁻¹ * arcsinKernel ((k : ℝ) / (n : ℝ))) :=
              Finset.sum_le_sum fun k hk ↦
                choose_mul_pow_le_stirling_term (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
        _ = (Real.exp (1 / (12 * (n : ℝ))) / Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ)) *
              ∑ k ∈ Finset.Ico 1 n, (n : ℝ)⁻¹ * arcsinKernel ((k : ℝ) / (n : ℝ)) :=
              (Finset.mul_sum ..).symm
        _ ≤ (Real.exp (1 / (12 * (n : ℝ))) / Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ)) *
              Real.pi := by gcongr; exact sum_midpoint_arcsinKernel_le_pi hn2
        _ = Real.exp (1 / (12 * (n : ℝ))) * Real.sqrt (Real.pi * (n : ℝ) / 2) := by
            rw [← hsqrt_id]; ring
    rw [hsplit_full]; linarith

private lemma le_two_mul_sqrt_of_sq_le {s : ℝ} {n : ℕ} (hsq : s ^ 2 ≤ 4 * (n : ℝ)) :
    s ≤ 2 * Real.sqrt (n : ℝ) := by
  have h2sq : (2 * Real.sqrt (n : ℝ)) ^ 2 = 4 * (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; norm_num
  exact (abs_le_of_sq_le_sq' (hsq.trans_eq h2sq.symm) (by positivity)).2

/-- **Maurer's combinatorial binomial moment bound**: for every `n ≥ 1`,
`∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) ≤
  2 * √n`. -/
theorem sum_choose_mul_rpow_le_two_mul_sqrt {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) ≤
      2 * Real.sqrt (n : ℝ) := by
  by_cases hn8 : n ≤ 8
  · refine le_two_mul_sqrt_of_sq_le ?_
    interval_cases n <;>
      norm_num [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose]
  · have hn9r : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 9 ≤ n)
    have hsqrt_ge3 : (3 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hn9r
    have hexp_le : Real.exp (1 / (12 * (n : ℝ))) ≤ 108 / 107 := by
      have h1 : Real.exp (1 / (12 * (n : ℝ))) ≤ Real.exp (1 / 108) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
      have h2 : (1 - (1 / 108 : ℝ)) ≤ Real.exp (-(1 / 108 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 108 : ℝ))]
      have h3 : Real.exp (1 / 108 : ℝ) ≤ (1 - (1 / 108 : ℝ))⁻¹ := by
        rw [← inv_inv (Real.exp (1 / 108)), ← Real.exp_neg]; exact inv_anti₀ (by norm_num) h2
      linarith [show (1 - (1 / 108 : ℝ))⁻¹ = 108 / 107 by norm_num]
    have hconst : (108 / 107 : ℝ) * Real.sqrt (3.15 / 2) ≤ 4 / 3 := by
      have hsq : ((108 / 107 : ℝ) * Real.sqrt (3.15 / 2)) ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    have hprod : Real.exp (1 / (12 * (n : ℝ))) * Real.sqrt (Real.pi / 2) ≤ 4 / 3 :=
      (mul_le_mul hexp_le
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right Real.pi_lt_d2.le (by norm_num)))
        (Real.sqrt_nonneg _) (by positivity)).trans hconst
    have hsplit : Real.sqrt (Real.pi * (n : ℝ) / 2) =
        Real.sqrt (Real.pi / 2) * Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    refine (sum_choose_mul_rpow_le_sqrt_pi hn).trans ?_
    rw [hsplit, ← mul_assoc]
    linarith [mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg (n : ℝ))]

end CombinatorialBound

/-! ### Binomial exponential moment inequalities -/

section BinomialMaurer

private lemma exp_mul_binaryKLDiv_binomial_term {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
        Real.exp ((n : ℝ) * InformationTheory.binaryKLDiv ((k : ℝ) / (n : ℝ)) p) =
      (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.cast_zero, zero_div, pow_zero, mul_one, tsub_zero,
      InformationTheory.binaryKLDiv_zero_left, mul_neg, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log h1p, one_pow]
    rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero n h1p.ne'), mul_one]
  · rcases eq_or_lt_of_le hk with rfl | hk_lt
    · simp only [div_self hn_pos.ne', sub_self, tsub_self, pow_zero, mul_one, one_pow,
        InformationTheory.binaryKLDiv_one_left, mul_neg, Real.exp_neg, Real.exp_nat_mul,
        Real.exp_log hp0]
      rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hp0.ne'), mul_one]
    · have hk_real_pos : 0 < (k : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hk_pos) hn_pos
      have h1k_pos : 0 < 1 - (k : ℝ) / (n : ℝ) :=
        sub_pos.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast hk_lt))
      have harg : (n : ℝ) * InformationTheory.binaryKLDiv ((k : ℝ) / (n : ℝ)) p =
          (k : ℝ) * Real.log (((k : ℝ) / (n : ℝ)) / p) +
            ((n - k : ℕ) : ℝ) * Real.log ((1 - (k : ℝ) / (n : ℝ)) / (1 - p)) := by
        rw [InformationTheory.binaryKLDiv_def, mul_add, ← mul_assoc, ← mul_assoc,
          mul_div_cancel₀ (k : ℝ) hn_pos.ne', Nat.cast_sub hk]
        congr 2; field_simp [hn_pos.ne']
      rw [harg, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (div_pos hk_real_pos hp0), Real.exp_log (div_pos h1k_pos h1p),
        div_pow ((k : ℝ) / (n : ℝ)) p k, div_pow (1 - (k : ℝ) / (n : ℝ)) (1 - p) (n - k)]
      calc
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
            (((k : ℝ) / (n : ℝ)) ^ k / p ^ k *
              ((1 - (k : ℝ) / (n : ℝ)) ^ (n - k) / (1 - p) ^ (n - k)))
          = (n.choose k : ℝ) * (p ^ k / p ^ k) * ((1 - p) ^ (n - k) / (1 - p) ^ (n - k)) *
              (((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k)) := by ring
        _ = (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) := by
            rw [div_self (pow_ne_zero k hp0.ne'), div_self (pow_ne_zero (n - k) h1p.ne')]; ring

private lemma ereal_exp_mul_binaryKL_eq_ofReal {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    EReal.exp ((n : EReal) * (InformationTheory.binaryKL
        (Set.projIcc (0 : ℝ) 1 zero_le_one r) p : EReal)) =
      ENNReal.ofReal (Real.exp ((n : ℝ) * InformationTheory.binaryKLDiv r (p : ℝ))) := by
  set q : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one r
  have hq_val : (q : ℝ) = r := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hr)
  have hkl_eq : InformationTheory.binaryKL q p =
      ENNReal.ofReal (InformationTheory.binaryKLDiv r (p : ℝ)) := by
    rw [InformationTheory.binaryKL_of_pos_of_lt_one q hp.1 hp.2, hq_val,
      InformationTheory.binaryKLDiv_def]
  rw [hkl_eq, EReal.coe_ennreal_ofReal, max_eq_left (InformationTheory.binaryKLDiv_nonneg hr hp),
    show (n : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_mul, EReal.exp_coe]

private lemma binomial_zero_eq_dirac (n : ℕ) : Bin(n, 0) = Measure.dirac 0 := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rcases k with _ | k <;> simp [binomial_singleton]

private lemma binomial_one_eq_dirac (n : ℕ) : Bin(n, 1) = Measure.dirac n := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  by_cases hkn : k = n
  · subst hkn; simp [binomial_singleton]
  · rw [binomial_singleton, Measure.dirac_apply' _ (measurableSet_singleton k),
      Set.indicator_of_notMem (by simpa [eq_comm] using hkn)]
    rcases lt_or_gt_of_ne hkn with hlt | hgt
    · simp [Nat.sub_ne_zero_of_lt hlt]
    · simp [Nat.choose_eq_zero_of_lt hgt]

/-- **Binomial Maurer binary-KL exponential moment bound (guarded real `binaryKLDiv` form)**:
for every `n ≥ 1` and `p : unitInterval` with `(p : ℝ) ∈ Set.Ioo 0 1`,
`∫ k : ℕ, exp (n * binaryKLDiv (k / n) p) ∂Bin(n, p) ≤ 2 * √n`. -/
theorem integral_exp_card_mul_binaryKLDiv_binomial_le {n : ℕ} (hn : 1 ≤ n)
    {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ k : ℕ, Real.exp ((n : ℝ) * InformationTheory.binaryKLDiv ((k : ℝ) / (n : ℝ)) (p : ℝ))
        ∂Bin(n, p) ≤
      2 * Real.sqrt (n : ℝ) := by
  rw [integral_binomial, ← Nat.range_succ_eq_Iic]
  simp only [smul_eq_mul]
  rw [Finset.sum_congr rfl fun k hk ↦ exp_mul_binaryKLDiv_binomial_term hn
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hp.1 hp.2]
  exact sum_choose_mul_rpow_le_two_mul_sqrt hn

/-- **Binomial Maurer binary-KL exponential moment bound (universal `ENNReal`/`EReal.exp` form)**:
valid for every `n ≥ 1` and **all** `p : unitInterval` (including `p = 0` and `p = 1`),
`∫⁻ k : ℕ, EReal.exp (n * binaryKL (projIcc 0 1 zero_le_one (k / n)) p) ∂Bin(n, p) ≤
  ENNReal.ofReal (2 * √n)`. -/
theorem lintegral_exp_card_mul_binaryKL_binomial_le {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    ∫⁻ k : ℕ, EReal.exp ((n : EReal) * (InformationTheory.binaryKL
        (Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / (n : ℝ))) p : EReal)) ∂Bin(n, p) ≤
      ENNReal.ofReal (2 * Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1_le_2sqrt : (1 : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    linarith
  rcases (unitInterval.nonneg p).eq_or_lt with hp0 | hp0_pos
  · rw [show p = 0 from Subtype.ext hp0.symm, binomial_zero_eq_dirac, lintegral_dirac]
    have hzero : (Set.projIcc (0 : ℝ) 1 zero_le_one ((0 : ℝ) / (n : ℝ))) = 0 := by
      rw [zero_div, Set.projIcc_left]; rfl
    rw [Nat.cast_zero, hzero, InformationTheory.binaryKL_self, EReal.coe_ennreal_zero, mul_zero,
      EReal.exp_zero, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1_le_2sqrt
  · rcases (unitInterval.le_one p).eq_or_lt with hp1 | hp1_lt
    · rw [show p = 1 from Subtype.ext hp1, binomial_one_eq_dirac, lintegral_dirac,
        div_self hn_pos.ne']
      have hone : Set.projIcc (0 : ℝ) 1 zero_le_one (1 : ℝ) = 1 := by
        rw [Set.projIcc_right]; rfl
      rw [hone, InformationTheory.binaryKL_self, EReal.coe_ennreal_zero, mul_zero, EReal.exp_zero,
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal h1_le_2sqrt
    · have hcongr : (fun k : ℕ ↦ EReal.exp ((n : EReal) * (InformationTheory.binaryKL
          (Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / (n : ℝ))) p : EReal))) =ᵐ[Bin(n, p)]
          fun k : ℕ ↦ ENNReal.ofReal (Real.exp ((n : ℝ) *
            InformationTheory.binaryKLDiv ((k : ℝ) / (n : ℝ)) (p : ℝ))) := by
        filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, p)))] with k hk
        have hmem : (k : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le, (div_le_one hn_pos).mpr (by exact_mod_cast hk)⟩
        exact ereal_exp_mul_binaryKL_eq_ofReal hmem ⟨hp0_pos, hp1_lt⟩ n
      rw [lintegral_congr_ae hcongr,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_binomial _)
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal
        (integral_exp_card_mul_binaryKLDiv_binomial_le hn ⟨hp0_pos, hp1_lt⟩)

end BinomialMaurer

/-! ### Hoeffding's (1956) convex comparison and Maurer's exponential moment inequalities -/

section HoeffdingConvexComparison

private noncomputable def bernoulliSumWeight (r : unitInterval) (b : Bool) : ℝ :=
  if b then (r : ℝ) else 1 - (r : ℝ)

private lemma bernoulliSumWeight_nonneg (r : unitInterval) (b : Bool) :
    0 ≤ bernoulliSumWeight r b := by
  cases b <;> [exact sub_nonneg.mpr (unitInterval.le_one r); exact unitInterval.nonneg r]

private noncomputable def bernoulliProdExpect (n : ℕ) (q : Fin n → unitInterval)
    (φ : ℝ → ℝ) : ℝ :=
  ∑ b : Fin n → Bool,
    (∏ i : Fin n, bernoulliSumWeight (q i) (b i)) *
      φ (∑ i : Fin n, if b i then (1 : ℝ) else 0)

private lemma bernoulliProdExpect_succ {n : ℕ} (q : Fin (n + 1) → unitInterval) (φ : ℝ → ℝ) :
    bernoulliProdExpect (n + 1) q φ =
      (1 - (q 0 : ℝ)) * bernoulliProdExpect n (fun i ↦ q i.succ) φ +
        (q 0 : ℝ) * bernoulliProdExpect n (fun i ↦ q i.succ) (fun y ↦ φ (y + 1)) := by
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun b ↦ (b 0, fun i ↦ b i.succ)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by ext i; simp)
      right_inv := fun b ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i }
  rw [bernoulliProdExpect, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  have hterm (b₀ : Bool) :
      ∑ b' : Fin n → Bool,
          (∏ i : Fin (n + 1), bernoulliSumWeight (q i) (e (b₀, b') i)) *
            φ (∑ i : Fin (n + 1), if e (b₀, b') i then (1 : ℝ) else 0) =
        bernoulliSumWeight (q 0) b₀ *
          bernoulliProdExpect n (fun i ↦ q i.succ)
            (fun y ↦ φ (y + if b₀ then (1 : ℝ) else 0)) := by
    rw [bernoulliProdExpect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    have hprod : ∏ i : Fin (n + 1), bernoulliSumWeight (q i) (e (b₀, b') i) =
        bernoulliSumWeight (q 0) b₀ * ∏ i : Fin n, bernoulliSumWeight (q i.succ) (b' i) := by
      dsimp only [e]; rw [Fin.prod_univ_succ]; simp
    have hsum : (∑ i : Fin (n + 1), if e (b₀, b') i then (1 : ℝ) else 0) =
        (∑ i : Fin n, if b' i then (1 : ℝ) else 0) + if b₀ then (1 : ℝ) else 0 := by
      dsimp only [e]; rw [Fin.sum_univ_succ]; simp [add_comm]
    rw [hprod, hsum]; ring
  rw [hterm true, hterm false]
  simp only [bernoulliSumWeight, Bool.false_eq_true, ↓reduceIte, add_zero]
  rw [show (fun y : ℝ ↦ φ y) = φ from rfl]; ring

private lemma bernoulliProdExpect_perm {n : ℕ} (perm : Equiv.Perm (Fin n))
    (q : Fin n → unitInterval) (φ : ℝ → ℝ) :
    bernoulliProdExpect n (q ∘ perm) φ = bernoulliProdExpect n q φ := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun b ↦ b ∘ perm.symm
      invFun := fun b ↦ b ∘ perm
      left_inv := fun b ↦ by ext i; simp
      right_inv := fun b ↦ by ext i; simp }
  rw [bernoulliProdExpect, bernoulliProdExpect]
  nth_rw 2 [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 : ∏ i : Fin n, bernoulliSumWeight ((q ∘ perm) i) (b i) =
      ∏ i : Fin n, bernoulliSumWeight (q i) (e b i) := by
    rw [← Equiv.prod_comp perm (fun j ↦ bernoulliSumWeight (q j) (e b j))]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [e]
  have h2 : (∑ i : Fin n, if b i then (1 : ℝ) else 0) =
      ∑ i : Fin n, if e b i then (1 : ℝ) else 0 := by
    rw [← Equiv.sum_comp perm (fun j ↦ if e b j then (1 : ℝ) else 0)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [e]
  rw [h1, h2]

private lemma bernoulliProdExpect_const (n : ℕ) (p : unitInterval) (φ : ℝ → ℝ) :
    bernoulliProdExpect n (fun _ ↦ p) φ =
      ∑ k ∈ Finset.range (n + 1), (Bin(n, p)).real {k} * φ (k : ℝ) := by
  induction n generalizing φ with
  | zero => simp [bernoulliProdExpect]
  | succ n ih =>
    rw [bernoulliProdExpect_succ, ih φ, ih (fun y ↦ φ (y + 1))]
    simp_rw [binomial_real_singleton]
    have hsplit1 : (1 - (p : ℝ)) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * φ (k : ℝ) =
        (1 - (p : ℝ)) ^ (n + 1) * φ 0 + ∑ k ∈ Finset.range n,
          (1 - (p : ℝ)) * ((n.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) *
            (1 - (p : ℝ)) ^ (n - (k + 1)) * φ ((k + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, tsub_zero, Nat.cast_zero]
      rw [add_comm]; congr 1; ring
    have hsplit2 : (p : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * φ ((k : ℝ) + 1) =
        (∑ k ∈ Finset.range n, (p : ℝ) * ((n.choose k : ℝ) * (p : ℝ) ^ k *
            (1 - (p : ℝ)) ^ (n - k) * φ ((k + 1 : ℕ) : ℝ))) +
          (p : ℝ) ^ (n + 1) * φ ((n + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; rfl
      · simp [pow_succ]; ring
    have hrhs : ∑ k ∈ Finset.range (n + 2),
        ((n + 1).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n + 1 - k) * φ (k : ℝ) =
        (1 - (p : ℝ)) ^ (n + 1) * φ 0 +
          (∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) *
            (1 - (p : ℝ)) ^ (n - k) * φ ((k + 1 : ℕ) : ℝ)) +
          (p : ℝ) ^ (n + 1) * φ ((n + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, tsub_zero, Nat.cast_zero,
        Nat.choose_self, tsub_self]
      have hmid : ∑ x ∈ Finset.range n, ((n + 1).choose (x + 1) : ℝ) * (p : ℝ) ^ (x + 1) *
          (1 - (p : ℝ)) ^ (n + 1 - (x + 1)) * φ ((x + 1 : ℕ) : ℝ) =
          ∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) *
            (1 - (p : ℝ)) ^ (n - k) * φ ((k + 1 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [show n + 1 - (k + 1) = n - k by omega]
      rw [hmid]; ring
    have hcomb : ∑ k ∈ Finset.range n,
        (1 - (p : ℝ)) * ((n.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) *
          (1 - (p : ℝ)) ^ (n - (k + 1)) * φ ((k + 1 : ℕ) : ℝ)) +
        ∑ k ∈ Finset.range n, (p : ℝ) * ((n.choose k : ℝ) * (p : ℝ) ^ k *
          (1 - (p : ℝ)) ^ (n - k) * φ ((k + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) *
          (1 - (p : ℝ)) ^ (n - k) * φ ((k + 1 : ℕ) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hpow_sub : (1 - (p : ℝ)) * (1 - (p : ℝ)) ^ (n - (k + 1)) = (1 - (p : ℝ)) ^ (n - k) := by
        rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
      have hchoose : ((n + 1).choose (k + 1) : ℝ) =
          (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ n k
      rw [hchoose, ← hpow_sub, pow_succ' (p : ℝ) k]; ring
    rw [hsplit1, hsplit2, hrhs]; linarith

private lemma bernoulliProdExpect_two_coord_le {m : ℕ} (q : Fin (m + 2) → unitInterval)
    (p : unitInterval) (hq0 : (q 0 : ℝ) < (p : ℝ)) (hq1 : (p : ℝ) < (q 1 : ℝ))
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Icc (0 : ℝ) ((m + 2 : ℕ) : ℝ)) φ) :
    let q1val : ℝ := (q 0 : ℝ) + (q 1 : ℝ) - (p : ℝ)
    have hq1_mem : q1val ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [unitInterval.nonneg (q 0)], by linarith [unitInterval.le_one (q 1)]⟩
    let q' : Fin (m + 2) → unitInterval :=
      Function.update (Function.update q 0 p) 1 ⟨q1val, hq1_mem⟩
    bernoulliProdExpect (m + 2) q φ ≤ bernoulliProdExpect (m + 2) q' φ := by
  intro q1val hq1_mem q'
  let r : Fin m → unitInterval := fun i ↦ q i.succ.succ
  have hr_eq : r = fun i : Fin m ↦ q' i.succ.succ := by
    ext i; simp [r, q', Function.update_of_ne (show i.succ.succ ≠ 1 by simp [Fin.ext_iff])]
  have hlin (s : Fin (m + 2) → unitInterval) :
      bernoulliProdExpect (m + 2) s φ =
        (1 - ((s 0 : ℝ) + (s 1 : ℝ))) * bernoulliProdExpect m (fun i ↦ s i.succ.succ) φ +
          ((s 0 : ℝ) + (s 1 : ℝ)) *
            bernoulliProdExpect m (fun i ↦ s i.succ.succ) (fun y ↦ φ (y + 1)) +
          ((s 0 : ℝ) * (s 1 : ℝ)) *
            (bernoulliProdExpect m (fun i ↦ s i.succ.succ) (fun y ↦ φ (y + 2)) -
              2 * bernoulliProdExpect m (fun i ↦ s i.succ.succ) (fun y ↦ φ (y + 1)) +
              bernoulliProdExpect m (fun i ↦ s i.succ.succ) φ) := by
    rw [bernoulliProdExpect_succ, bernoulliProdExpect_succ (fun i ↦ s i.succ),
      bernoulliProdExpect_succ (fun i ↦ s i.succ)]
    simp only [Fin.succ_zero_eq_one,
      show (fun y : ℝ ↦ φ (y + 1 + 1)) = fun y ↦ φ (y + 2) by ext y; ring_nf]
    ring
  have hd2 : 0 ≤ bernoulliProdExpect m r (fun y ↦ φ (y + 2)) -
      2 * bernoulliProdExpect m r (fun y ↦ φ (y + 1)) + bernoulliProdExpect m r φ := by
    have hcomb : bernoulliProdExpect m r (fun y ↦ φ (y + 2)) -
        2 * bernoulliProdExpect m r (fun y ↦ φ (y + 1)) + bernoulliProdExpect m r φ =
        ∑ b : Fin m → Bool, (∏ i : Fin m, bernoulliSumWeight (r i) (b i)) *
          (φ ((∑ i : Fin m, if b i then (1 : ℝ) else 0) + 2) -
            2 * φ ((∑ i : Fin m, if b i then (1 : ℝ) else 0) + 1) +
            φ (∑ i : Fin m, if b i then (1 : ℝ) else 0)) := by
      simp only [bernoulliProdExpect, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hcomb]
    refine Finset.sum_nonneg fun b _ ↦
      mul_nonneg (Finset.prod_nonneg fun i _ ↦ bernoulliSumWeight_nonneg (r i) (b i)) ?_
    set y : ℝ := ∑ i : Fin m, if b i then (1 : ℝ) else 0
    have hy0 : 0 ≤ y := Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
    have hym : y ≤ (m : ℝ) := calc
      y ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
      _ = (m : ℝ) := by simp
    have hmid := @hφ.2 y ⟨hy0, by push_cast; linarith⟩ (y + 2) ⟨by linarith, by push_cast; linarith⟩
      (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hmid
    rw [show 1 / 2 * y + 1 / 2 * (y + 2) = y + 1 by ring] at hmid
    linarith
  have hq'0 : (q' 0 : ℝ) = (p : ℝ) := by simp [q']
  have hq'1 : (q' 1 : ℝ) = (q 0 : ℝ) + (q 1 : ℝ) - (p : ℝ) := by simp [q', q1val]
  have hdiff_nn : 0 ≤ (q' 0 : ℝ) * (q' 1 : ℝ) - (q 0 : ℝ) * (q 1 : ℝ) := by
    rw [hq'0, hq'1]; nlinarith
  rw [hlin q, hlin q', ← hr_eq, show (q' 0 : ℝ) + (q' 1 : ℝ) = (q 0 : ℝ) + (q 1 : ℝ) by
    rw [hq'0, hq'1]; ring]
  nlinarith

private lemma bernoulliProdExpect_le_const (n : ℕ) (p : unitInterval)
    (q : Fin n → unitInterval) (hsum : (n : ℝ) * (p : ℝ) = ∑ i : Fin n, (q i : ℝ))
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Icc (0 : ℝ) (n : ℝ)) φ) :
    bernoulliProdExpect n q φ ≤ bernoulliProdExpect n (fun _ ↦ p) φ := by
  classical
  let countNe : (Fin n → unitInterval) → ℕ := fun r ↦ (Finset.univ.filter (fun i ↦ r i ≠ p)).card
  have hstrong : ∀ k : ℕ, ∀ r : Fin n → unitInterval,
      countNe r = k → (n : ℝ) * (p : ℝ) = ∑ i : Fin n, (r i : ℝ) →
      bernoulliProdExpect n r φ ≤ bernoulliProdExpect n (fun _ ↦ p) φ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro r hk hrsum
      by_cases hk0 : k = 0
      · have hzero : Finset.univ.filter (fun i : Fin n ↦ r i ≠ p) = ∅ :=
          Finset.card_eq_zero.mp (hk.trans hk0)
        rw [show r = fun _ ↦ p from funext fun i ↦ by_contra fun hne ↦
          Finset.notMem_empty i (hzero ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)]
      · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp
          (Nat.pos_of_ne_zero fun h ↦ hk0 (hk.symm.trans h))
        have hi₀_ne : r i₀ ≠ p := (Finset.mem_filter.mp hi₀).2
        have hzero_sum : ∑ i : Fin n, ((r i : ℝ) - (p : ℝ)) = 0 := by
          simp [Finset.sum_sub_distrib, ← hrsum]
        obtain ⟨i, hi⟩ : ∃ i : Fin n, (r i : ℝ) < (p : ℝ) := by
          by_contra hnot; push Not at hnot
          exact hi₀_ne (Subtype.ext (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
            sub_nonneg.mpr (hnot i)).mp hzero_sum i₀ (Finset.mem_univ i₀))))
        obtain ⟨j, hj⟩ : ∃ j : Fin n, (p : ℝ) < (r j : ℝ) := by
          by_contra hnot; push Not at hnot
          have hneg : ∑ i : Fin n, ((p : ℝ) - (r i : ℝ)) = 0 := by
            simp [Finset.sum_sub_distrib, ← hrsum]
          exact hi₀_ne (Subtype.ext (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
            sub_nonneg.mpr (hnot i)).mp hneg i₀ (Finset.mem_univ i₀))).symm)
        have hij : i ≠ j := fun h ↦ by subst h; linarith
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le'
          (Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩ : 1 < n))
        let τ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 i
        have hj' : τ₁.symm j ≠ 0 := fun h0 ↦ hij (by simpa [τ₁] using (congrArg τ₁ h0).symm)
        let τ : Equiv.Perm (Fin (m + 2)) := τ₁ * Equiv.swap 1 (τ₁.symm j)
        have hτ0 : τ 0 = i := by
          have h0 : Equiv.swap (1 : Fin (m + 2)) (τ₁.symm j) 0 = 0 :=
            Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hj'.symm
          rw [Equiv.Perm.mul_apply, h0]; simp [τ₁]
        have hτ1 : τ 1 = j := by simp [τ, τ₁, Equiv.Perm.mul_apply]
        have hq0' : ((r ∘ τ) 0 : ℝ) = (r i : ℝ) := by simp [hτ0]
        have hq1' : ((r ∘ τ) 1 : ℝ) = (r j : ℝ) := by simp [hτ1]
        let q1val : ℝ := ((r ∘ τ) 0 : ℝ) + ((r ∘ τ) 1 : ℝ) - (p : ℝ)
        have hq1_mem : q1val ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [hq0', hq1', unitInterval.nonneg (r i)],
           by linarith [hq0', hq1', unitInterval.le_one (r j)]⟩
        let q_mid : Fin (m + 2) → unitInterval :=
          Function.update (Function.update (r ∘ τ) 0 p) 1 ⟨q1val, hq1_mem⟩
        let r' : Fin (m + 2) → unitInterval := q_mid ∘ τ.symm
        have hr'_step : bernoulliProdExpect (m + 2) r φ ≤ bernoulliProdExpect (m + 2) r' φ := by
          calc
            bernoulliProdExpect (m + 2) r φ
              = bernoulliProdExpect (m + 2) (r ∘ τ) φ := (bernoulliProdExpect_perm τ r φ).symm
            _ ≤ bernoulliProdExpect (m + 2) q_mid φ :=
                bernoulliProdExpect_two_coord_le (r ∘ τ) p (by simpa [hτ0] using hi)
                  (by simpa [hτ1] using hj) (by simpa using hφ)
            _ = bernoulliProdExpect (m + 2) (r' ∘ τ) φ := by congr 1; ext t; simp [r']
            _ = bernoulliProdExpect (m + 2) r' φ := bernoulliProdExpect_perm τ r' φ
        have hr'_sum : ((m + 2 : ℕ) : ℝ) * (p : ℝ) = ∑ t : Fin (m + 2), (r' t : ℝ) := by
          rw [hrsum, ← Equiv.sum_comp τ (fun t ↦ (r t : ℝ)),
            ← Equiv.sum_comp τ (fun t ↦ (r' t : ℝ))]
          simp only [r', Function.comp_apply, Equiv.symm_apply_apply]
          have h2 (f : Fin (m + 2) → ℝ) : ∑ t : Fin (m + 2), f t =
              f 0 + f 1 + ∑ t ∈ (Finset.univ.erase 0).erase 1, f t := by
            rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin (m + 2))),
              ← Finset.add_sum_erase (Finset.univ.erase 0) f
                (Finset.mem_erase.mpr ⟨Fin.zero_ne_one.symm, Finset.mem_univ 1⟩)]; ring
          rw [h2 (fun t ↦ (q_mid t : ℝ)), h2 (fun t ↦ (r (τ t) : ℝ))]
          have hrest : ∑ t ∈ (Finset.univ.erase 0).erase 1, (q_mid t : ℝ) =
              ∑ t ∈ (Finset.univ.erase 0).erase 1, (r (τ t) : ℝ) :=
            Finset.sum_congr rfl fun t ht ↦ by
              simp [q_mid, Function.update_of_ne (Finset.ne_of_mem_erase ht),
                Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht))]
          rw [hrest, show (q_mid 0 : ℝ) = (p : ℝ) by simp [q_mid],
            show (q_mid 1 : ℝ) = q1val by simp [q_mid]]
          dsimp only [q1val, Function.comp_apply]; ring
        have hr'_sub : Finset.univ.filter (fun t ↦ r' t ≠ p) ⊆
            (Finset.univ.filter (fun t ↦ r t ≠ p)).erase i := by
          intro t ht
          have hne_p : r' t ≠ p := (Finset.mem_filter.mp ht).2
          have hti : t ≠ i := fun hti_eq ↦ by
            subst hti_eq
            exact hne_p (by simp [r', show τ.symm t = 0 from by rw [← hτ0, Equiv.symm_apply_apply],
              q_mid])
          refine Finset.mem_erase.mpr ⟨hti, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩⟩
          by_cases htj : t = j
          · subst htj; exact ne_of_gt hj
          · have hs0 : τ.symm t ≠ 0 := fun h ↦ hti (by rw [← hτ0, ← h, Equiv.apply_symm_apply])
            have hs1 : τ.symm t ≠ 1 := fun h ↦ htj (by rw [← hτ1, ← h, Equiv.apply_symm_apply])
            simpa [r', q_mid, Function.update_of_ne hs1, Function.update_of_ne hs0] using hne_p
        have hmem_i : i ∈ Finset.univ.filter (fun t : Fin (m + 2) ↦ r t ≠ p) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, ne_of_lt hi⟩
        have hlt_card : countNe r' < k := by
          have hpos : 0 < countNe r := Finset.card_pos.mpr ⟨i, hmem_i⟩
          calc
            countNe r' ≤ ((Finset.univ.filter (fun t ↦ r t ≠ p)).erase i).card :=
              Finset.card_le_card hr'_sub
            _ = countNe r - 1 := Finset.card_erase_of_mem hmem_i
            _ < countNe r := Nat.sub_lt hpos zero_lt_one
            _ = k := hk
        exact hr'_step.trans (ih (countNe r') hlt_card r' rfl hr'_sum)
  exact hstrong (countNe q) q rfl hsum

private lemma exists_measurable_bounded_surrogate_of_convexOn {a b : ℝ} (hab : a ≤ b)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Icc a b) φ) :
    ∃ (φt : ℝ → ℝ) (C : ℝ),
      Measurable φt ∧ (∀ x, |φt x| ≤ C) ∧ (∀ x ∈ Set.Icc a b, φt x = φ x) := by
  have hcont_ioo : ContinuousOn φ (Set.Ioo a b) := by
    have h := hφ.continuousOn_interior; rwa [interior_Icc] at h
  let φt : ℝ → ℝ := fun x ↦
    (Set.Ioo a b).piecewise φ (fun _ ↦ 0) x +
      (if x = a then φ a else 0) + (if x = b ∧ b ≠ a then φ b else 0)
  have hmeas_φt : Measurable φt := by
    refine ((hcont_ioo.measurable_piecewise continuousOn_const measurableSet_Ioo).add
      (measurable_const.ite (measurableSet_singleton a) measurable_const)).add ?_
    by_cases hba : b = a
    · simp [hba]
    · simp only [hba, ne_eq, not_false_eq_true, and_true]
      exact measurable_const.ite (measurableSet_singleton b) measurable_const
  let M_hi : ℝ := max (φ a) (φ b)
  let M_lo : ℝ := 2 * φ ((a + b) / 2) - M_hi
  let C : ℝ := max (max |φ a| |φ b|) (max |M_hi| |M_lo|)
  have hbdd_icc : ∀ x ∈ Set.Icc a b, |φ x| ≤ C := fun x hx ↦ by
    have hmax : φ x ≤ M_hi := hφ.le_max_of_mem_Icc ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hx
    have hmin : M_lo ≤ φ x := by
      have hy_mem : a + b - x ∈ Set.Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hcv := hφ.2 hx hy_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (a + b - x) = (a + b) / 2 by
        simp only [smul_eq_mul]; ring] at hcv
      simp only [smul_eq_mul] at hcv
      linarith [hφ.le_max_of_mem_Icc ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hy_mem]
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le M_lo,
      (le_max_right |M_hi| |M_lo|).trans (le_max_right (max |φ a| |φ b|) _)],
      hmax.trans ((le_abs_self M_hi).trans ((le_max_left _ _).trans (le_max_right _ _)))⟩
  have heq_icc : ∀ x ∈ Set.Icc a b, φt x = φ x := fun x hx ↦ by
    dsimp only [φt]
    rcases eq_or_lt_of_le hx.1 with hax_eq | hax
    · rw [← hax_eq]
      by_cases hba : b = a <;> simp [hba, Ne.symm]
    · rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
      · rw [hxb_eq]
        have hne : b ≠ a := (hax.trans_eq hxb_eq).ne'
        simp [hne]
      · simp [Set.piecewise_eq_of_mem _ _ _ (show x ∈ Set.Ioo a b from ⟨hax, hxb⟩), hax.ne', hxb.ne]
  have hbdd_all : ∀ x, |φt x| ≤ C := fun x ↦ by
    by_cases hx : x ∈ Set.Icc a b
    · rw [heq_icc x hx]; exact hbdd_icc x hx
    · have hnot : x ∉ Set.Ioo a b := fun h ↦ hx ⟨h.1.le, h.2.le⟩
      have hxa : x ≠ a := fun h ↦ hx (by subst h; exact ⟨le_rfl, hab⟩)
      have hxb : x ≠ b := fun h ↦ hx (by subst h; exact ⟨hab, le_rfl⟩)
      rw [show φt x = 0 by simp [φt, hnot, hxa, hxb], abs_zero]
      exact (abs_nonneg (φ a)).trans ((le_max_left _ _).trans (le_max_left _ _))
  exact ⟨φt, C, hmeas_φt, hbdd_all, heq_icc⟩

private lemma integral_convex_sum_le_bernoulliProdExpect {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (n : ℕ) {Y : Fin n → Ω → ℝ} (hIndep : iIndepFun Y μ)
    (hMeas : ∀ k, AEMeasurable (Y k) μ)
    (hBdd : ∀ k, ∀ᵐ ω ∂μ, Y k ω ∈ Set.Icc (0 : ℝ) 1)
    (q : Fin n → unitInterval) (hq : ∀ k, (q k : ℝ) = ∫ ω, Y k ω ∂μ)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Icc (0 : ℝ) (n : ℝ)) φ) :
    ∫ ω, φ (∑ k : Fin n, Y k ω) ∂μ ≤ bernoulliProdExpect n q φ := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  induction n generalizing φ with
  | zero => simp [bernoulliProdExpect]
  | succ n ih =>
    let Y' : Fin n → Ω → ℝ := fun i ω ↦ Y i.succ ω
    let S' : Ω → ℝ := fun ω ↦ ∑ i : Fin n, Y' i ω
    have hIndep' : iIndepFun Y' μ := hIndep.precomp (Fin.succ_injective (n := n))
    have hMeas' : ∀ i, AEMeasurable (Y' i) μ := fun i ↦ hMeas i.succ
    have hBdd' : ∀ i, ∀ᵐ ω ∂μ, Y' i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hBdd i.succ
    have hS'_meas : AEMeasurable S' μ := Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hMeas' i
    have hS'_bdd : ∀ᵐ ω ∂μ, S' ω ∈ Set.Icc (0 : ℝ) (n : ℝ) := by
      filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun i _ ↦ hBdd' i] with ω hω
      exact ⟨Finset.sum_nonneg fun i _ ↦ (hω i (Finset.mem_univ i)).1,
        (Finset.sum_le_sum fun i _ ↦ (hω i (Finset.mem_univ i)).2).trans (by simp)⟩
    have hind_pair : IndepFun (Y 0) S' μ := by
      let T0 : Finset (Fin (n + 1)) := Finset.univ.erase 0
      have hfin := hIndep.indepFun_finset₀ {0} T0
        (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 _)) hMeas
      let e : Fin n ≃ ↥T0 :=
        { toFun := fun i ↦ ⟨i.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩⟩
          invFun := fun j ↦ j.1.pred (Finset.mem_erase.mp j.2).1
          left_inv := fun i ↦ Fin.pred_succ i
          right_inv := fun j ↦ Subtype.ext (Fin.succ_pred _ (Finset.mem_erase.mp j.2).1) }
      have hcomp := hfin.comp (measurable_pi_apply ⟨0, Finset.mem_singleton_self 0⟩)
        (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
      have h1 : (fun f : ↥({0} : Finset (Fin (n + 1))) → ℝ ↦
          f ⟨0, Finset.mem_singleton_self 0⟩) ∘
          (fun ω (i : ↥({0} : Finset (Fin (n + 1)))) ↦ Y i.1 ω) = Y 0 := rfl
      have h2 : (fun v : ↥T0 → ℝ ↦ ∑ j : ↥T0, v j) ∘ (fun ω (j : ↥T0) ↦ Y j.1 ω) = S' :=
        funext fun ω ↦ (Equiv.sum_comp e (fun j ↦ Y j.1 ω)).symm
      rwa [h1, h2] at hcomp
    obtain ⟨φt, C, hφt_meas, hφt_bdd, hφt_eq⟩ :=
      exists_measurable_bounded_surrogate_of_convexOn (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
        hφ
    have hprob0 : IsProbabilityMeasure (μ.map (Y 0)) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable (hMeas 0) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hprobS : IsProbabilityMeasure (μ.map S') :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hS'_meas MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hae_sum : ∀ᵐ ω ∂μ, φ (∑ k : Fin (n + 1), Y k ω) = φt (Y 0 ω + S' ω) := by
      filter_upwards [hBdd 0, hS'_bdd] with ω h0 hS
      rw [Fin.sum_univ_succ]
      exact (hφt_eq _ ⟨add_nonneg h0.1 hS.1, by push_cast; linarith [h0.2, hS.2]⟩).symm
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ φt (p.1 + p.2))
        ((μ.map (Y 0)).prod (μ.map S')) :=
      Integrable.of_bound (hφt_meas.comp measurable_add).aestronglyMeasurable C
        (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hφt_bdd (p.1 + p.2))
    have hsplit_int : ∫ ω, φ (∑ k : Fin (n + 1), Y k ω) ∂μ =
        ∫ y, (∫ x, φt (x + y) ∂(μ.map (Y 0))) ∂(μ.map S') := by
      rw [integral_congr_ae hae_sum]
      have hmap_int : ∫ ω, φt (Y 0 ω + S' ω) ∂μ =
          ∫ p : ℝ × ℝ, φt (p.1 + p.2) ∂(μ.map (fun ω ↦ (Y 0 ω, S' ω))) :=
        (integral_map ((hMeas 0).prodMk hS'_meas)
          (hφt_meas.comp measurable_add).aestronglyMeasurable).symm
      rw [hmap_int, hind_pair.map_prod_eq_prod_map_map (hMeas 0) hS'_meas,
        integral_prod_symm _ hint_prod]
    have hae_map0 : ∀ᵐ x ∂(μ.map (Y 0)), x ∈ Set.Icc (0 : ℝ) 1 :=
      (ae_map_iff (hMeas 0) measurableSet_Icc).mpr (hBdd 0)
    have hae_mapS : ∀ᵐ y ∂(μ.map S'), y ∈ Set.Icc (0 : ℝ) (n : ℝ) :=
      (ae_map_iff hS'_meas measurableSet_Icc).mpr hS'_bdd
    have hint_id0 : Integrable (fun x : ℝ ↦ x) (μ.map (Y 0)) :=
      Integrable.of_mem_Icc 0 1 aemeasurable_id hae_map0
    have hmean0 : ∫ x, x ∂(μ.map (Y 0)) = (q 0 : ℝ) :=
      (integral_map (hMeas 0) aestronglyMeasurable_id).trans (hq 0).symm
    have hpt_y : ∀ᵐ y ∂(μ.map S'),
        (∫ x, φt (x + y) ∂(μ.map (Y 0))) ≤
          (1 - (q 0 : ℝ)) * φt y + (q 0 : ℝ) * φt (y + 1) := by
      filter_upwards [hae_mapS] with y hy
      have hint_x : Integrable (fun x ↦ φt (x + y)) (μ.map (Y 0)) :=
        Integrable.of_bound (hφt_meas.comp (measurable_id.add_const y)).aestronglyMeasurable C
          (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hφt_bdd (x + y))
      have hint_rhs : Integrable (fun x ↦ (1 - x) * φ y + x * φ (y + 1)) (μ.map (Y 0)) :=
        (((integrable_const 1).sub hint_id0).mul_const (φ y)).add (hint_id0.mul_const (φ (y + 1)))
      have hy_n1 : y ≤ ((n + 1 : ℕ) : ℝ) := le_trans hy.2 (by exact_mod_cast Nat.le_succ n)
      have hy1_n1 : y + 1 ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [hy.2]
      have hae_x : ∀ᵐ x ∂(μ.map (Y 0)), φt (x + y) ≤ (1 - x) * φ y + x * φ (y + 1) := by
        filter_upwards [hae_map0] with x hx
        rw [hφt_eq (x + y) ⟨add_nonneg hx.1 hy.1, by push_cast; linarith [hx.2, hy.2]⟩]
        have hcv := hφ.2 ⟨hy.1, hy_n1⟩ ⟨by linarith [hy.1], hy1_n1⟩
          (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
        rwa [show (1 - x) • y + x • (y + 1) = x + y by simp only [smul_eq_mul]; ring] at hcv
      have hint_eval : ∫ x, ((1 - x) * φ y + x * φ (y + 1)) ∂(μ.map (Y 0)) =
          (1 - (q 0 : ℝ)) * φ y + (q 0 : ℝ) * φ (y + 1) := by
        rw [integral_add (f := fun x ↦ (1 - x) * φ y) (g := fun x ↦ x * φ (y + 1))
            (((integrable_const 1).sub hint_id0).mul_const _) (hint_id0.mul_const _),
          integral_mul_const, integral_mul_const,
          integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ x) (integrable_const 1) hint_id0,
          integral_const, probReal_univ, smul_eq_mul, mul_one, hmean0]
      calc
        ∫ x, φt (x + y) ∂(μ.map (Y 0))
          ≤ ∫ x, ((1 - x) * φ y + x * φ (y + 1)) ∂(μ.map (Y 0)) :=
            integral_mono_ae hint_x hint_rhs hae_x
        _ = (1 - (q 0 : ℝ)) * φt y + (q 0 : ℝ) * φt (y + 1) := by
            rw [hint_eval, hφt_eq y ⟨hy.1, hy_n1⟩, hφt_eq (y + 1) ⟨by linarith [hy.1], hy1_n1⟩]
    have hint_φtS : Integrable φt (μ.map S') :=
      Integrable.of_bound hφt_meas.aestronglyMeasurable C
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hφt_bdd y)
    have hint_φtS1 : Integrable (fun y ↦ φt (y + 1)) (μ.map S') :=
      Integrable.of_bound (hφt_meas.comp (measurable_id.add_const 1)).aestronglyMeasurable C
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hφt_bdd (y + 1))
    have houter_le := integral_mono_ae hint_prod.integral_prod_right
      ((hint_φtS.const_mul (1 - (q 0 : ℝ))).add (hint_φtS1.const_mul (q 0 : ℝ))) hpt_y
    change ∫ y, ∫ x, φt (x + y) ∂(μ.map (Y 0)) ∂(μ.map S') ≤
      ∫ y, (1 - (q 0 : ℝ)) * φt y + (q 0 : ℝ) * φt (y + 1) ∂(μ.map S') at houter_le
    rw [integral_add (hint_φtS.const_mul _) (hint_φtS1.const_mul _),
      integral_const_mul, integral_const_mul] at houter_le
    have hS0_eq : ∫ y, φt y ∂(μ.map S') = ∫ ω, φ (∑ i : Fin n, Y' i ω) ∂μ := by
      rw [integral_map hS'_meas hφt_meas.aestronglyMeasurable]
      exact integral_congr_ae (hS'_bdd.mono fun ω hS ↦
        hφt_eq (S' ω) ⟨hS.1, by push_cast; linarith [hS.2]⟩)
    have hS1_eq : ∫ y, φt (y + 1) ∂(μ.map S') = ∫ ω, φ ((∑ i : Fin n, Y' i ω) + 1) ∂μ := by
      have hm : AEStronglyMeasurable (fun y ↦ φt (y + 1)) (μ.map S') :=
        (hφt_meas.comp (measurable_id.add_const 1)).aestronglyMeasurable
      rw [integral_map (f := fun y ↦ φt (y + 1)) hS'_meas hm]
      exact integral_congr_ae (hS'_bdd.mono fun ω hS ↦
        hφt_eq (S' ω + 1) ⟨by linarith [hS.1], by push_cast; linarith [hS.2]⟩)
    have hφ_sub0 : ConvexOn ℝ (Set.Icc (0 : ℝ) (n : ℝ)) φ :=
      hφ.subset (Set.Icc_subset_Icc_right (by push_cast; linarith)) (convex_Icc _ _)
    have hφ_sub1 : ConvexOn ℝ (Set.Icc (0 : ℝ) (n : ℝ)) (fun y ↦ φ (y + 1)) := by
      refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
      dsimp only
      rw [show a • x + b • y + 1 = a • (x + 1) + b • (y + 1) by simp only [smul_eq_mul]; linarith]
      exact hφ.2 ⟨by linarith [hx.1], by push_cast; linarith [hx.2]⟩
        ⟨by linarith [hy.1], by push_cast; linarith [hy.2]⟩ ha hb hab
    have ih0 := ih hIndep' hMeas' hBdd' (fun i ↦ q i.succ) (fun i ↦ hq i.succ) hφ_sub0
    have ih1 := ih hIndep' hMeas' hBdd' (fun i ↦ q i.succ) (fun i ↦ hq i.succ) hφ_sub1
    have hq0_ge0 : 0 ≤ 1 - (q 0 : ℝ) := sub_nonneg.mpr (unitInterval.le_one (q 0))
    have hq0_ge1 : 0 ≤ (q 0 : ℝ) := unitInterval.nonneg (q 0)
    rw [hsplit_int]
    refine houter_le.trans ?_
    rw [hS0_eq, hS1_eq]
    exact (add_le_add (mul_le_mul_of_nonneg_left ih0 hq0_ge0)
      (mul_le_mul_of_nonneg_left ih1 hq0_ge1)).trans_eq (bernoulliProdExpect_succ q φ).symm

end HoeffdingConvexComparison

namespace iIndepFun

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}

/-- **Hoeffding's (1956) binomial convex comparison inequality**: if `(X i)` is mutually
independent on `(Ω, μ)`, each `X i` (`i ∈ s`) is a.e. measurable with `X i ω ∈ [0, 1]` a.e.,
`φ : ℝ → ℝ` is convex on `Set.Icc 0 s.card`, and
`(s.card : ℝ) * (p : ℝ) = ∑ i ∈ s, ∫ ω, X i ω ∂μ`, then
`∫ ω, φ (∑ i ∈ s, X i ω) ∂μ ≤ ∑ k ∈ Finset.range (s.card + 1), (Bin(s.card, p)).real {k} * φ k`. -/
theorem integral_convex_sum_le_binomial (hIndep : iIndepFun X μ) {s : Finset ι}
    {φ : ℝ → ℝ} {p : unitInterval}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hφ : ConvexOn ℝ (Set.Icc (0 : ℝ) (s.card : ℝ)) φ)
    (hmean : (s.card : ℝ) * (p : ℝ) = ∑ i ∈ s, ∫ ω, X i ω ∂μ) :
    ∫ ω, φ (∑ i ∈ s, X i ω) ∂μ ≤
      ∑ k ∈ Finset.range (s.card + 1), (Bin(s.card, p)).real {k} * φ (k : ℝ) := by
  classical
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  let e : Fin s.card ≃ ↥s := (Finset.equivFin s).symm
  let Y : Fin s.card → Ω → ℝ := fun k ω ↦ X (e k).1 ω
  have hIndepY : iIndepFun Y μ := hIndep.precomp (Subtype.val_injective.comp e.injective)
  have hMeasY : ∀ k, AEMeasurable (Y k) μ := fun k ↦ hMeas (e k).1 (e k).2
  have hBddY : ∀ k, ∀ᵐ ω ∂μ, Y k ω ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ hBdd (e k).1 (e k).2
  have hq_mem : ∀ k, (∫ ω, Y k ω ∂μ) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    refine ⟨integral_nonneg_of_ae ((hBddY k).mono fun _ hω ↦ hω.1), ?_⟩
    have hYi := Integrable.of_mem_Icc 0 1 (hMeasY k) (hBddY k)
    calc
      ∫ ω, Y k ω ∂μ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
        integral_mono_ae hYi (integrable_const 1) ((hBddY k).mono fun _ hω ↦ hω.2)
      _ = 1 := by simp
  let q : Fin s.card → unitInterval := fun k ↦ ⟨∫ ω, Y k ω ∂μ, hq_mem k⟩
  have hsum_eq : ∀ ω, ∑ i ∈ s, X i ω = ∑ k : Fin s.card, Y k ω := fun ω ↦ by
    rw [← Finset.sum_coe_sort s (fun i ↦ X i ω)]
    exact (Equiv.sum_comp e (fun i : ↥s ↦ X i.1 ω)).symm
  have hmean_Y : (s.card : ℝ) * (p : ℝ) = ∑ k : Fin s.card, (q k : ℝ) := by
    rw [hmean, ← Finset.sum_coe_sort s (fun i ↦ ∫ ω, X i ω ∂μ)]
    exact (Equiv.sum_comp e (fun i : ↥s ↦ ∫ ω, X i.1 ω ∂μ)).symm
  simp_rw [hsum_eq]
  calc
    ∫ ω, φ (∑ k : Fin s.card, Y k ω) ∂μ
      ≤ bernoulliProdExpect s.card q φ :=
        integral_convex_sum_le_bernoulliProdExpect s.card hIndepY hMeasY hBddY q (fun _ ↦ rfl) hφ
    _ ≤ bernoulliProdExpect s.card (fun _ ↦ p) φ :=
        bernoulliProdExpect_le_const s.card p q hmean_Y hφ
    _ = ∑ k ∈ Finset.range (s.card + 1), (Bin(s.card, p)).real {k} * φ (k : ℝ) :=
        bernoulliProdExpect_const s.card p φ

/-! ### Maurer's binary-KL exponential moment bounds for independent `[0, 1]` sums -/

/-- **Integrability of Maurer's binary-KL exponential functional**: for mutually independent
`[0, 1]`-valued variables `(X i)_{i ∈ s}` (`s.Nonempty`) and any `p ∈ Set.Ioo 0 1`,
`ω ↦ exp (s.card * binaryKLDiv ((∑ i ∈ s, X i ω) / s.card) p)` is `μ`-integrable. -/
theorem integrable_exp_card_mul_binaryKLDiv (hIndep : iIndepFun X μ) {s : Finset ι}
    (hs : s.Nonempty) {p : ℝ}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun ω ↦ Real.exp ((s.card : ℝ) *
      InformationTheory.binaryKLDiv ((∑ i ∈ s, X i ω) / (s.card : ℝ)) p)) μ := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hcont_div : Continuous (fun r : ℝ ↦ InformationTheory.binaryKLDiv r p) :=
    InformationTheory.continuousOn_binaryKLDiv_prod.comp_continuous
      (continuous_id.prodMk continuous_const) (fun r ↦ ⟨Set.mem_univ r, hp⟩)
  have hmeas_fn : AEMeasurable (fun ω ↦ Real.exp ((s.card : ℝ) *
      InformationTheory.binaryKLDiv ((∑ i ∈ s, X i ω) / (s.card : ℝ)) p)) μ :=
    ((Real.continuous_exp.comp
      (continuous_const.mul hcont_div)).measurable).comp_aemeasurable
      ((Finset.aemeasurable_fun_sum s hMeas).div_const (s.card : ℝ))
  let B : ℝ := Real.exp ((s.card : ℝ) * max (-Real.log (1 - p)) (-Real.log p))
  refine Integrable.of_bound hmeas_fn.aestronglyMeasurable B ?_
  filter_upwards [(Filter.eventually_all_finset s).mpr hBdd] with ω hω
  have hmem : (∑ i ∈ s, X i ω) / (s.card : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Finset.sum_nonneg fun i hi ↦ (hω i hi).1) hcard_pos.le,
      (div_le_one hcard_pos).mpr ((Finset.sum_le_sum fun i hi ↦ (hω i hi).2).trans (by simp))⟩
  have hkl_le := (InformationTheory.convexOn_binaryKLDiv_left hp.1 hp.2).le_max_of_mem_Icc
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hmem
  simp only [InformationTheory.binaryKLDiv_zero_left, InformationTheory.binaryKLDiv_one_left]
    at hkl_le
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkl_le (Nat.cast_nonneg s.card))

/-- **Maurer's binary-KL exponential moment bound (guarded real `binaryKLDiv` form)**:
for mutually independent `[0, 1]`-valued `(X i)_{i ∈ s}` (`s.Nonempty`), `p ∈ Set.Ioo 0 1`,
and `(s.card : ℝ) * p = ∑ i ∈ s, ∫ ω, X i ω ∂μ`,
`∫ ω, exp (s.card * binaryKLDiv ((∑ i ∈ s, X i ω) / s.card) p) ∂μ ≤ 2 * √s.card`. -/
theorem integral_exp_card_mul_binaryKLDiv_le (hIndep : iIndepFun X μ) {s : Finset ι}
    (hs : s.Nonempty) {p : ℝ}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hmean : (s.card : ℝ) * p = ∑ i ∈ s, ∫ ω, X i ω ∂μ) :
    ∫ ω, Real.exp ((s.card : ℝ) *
        InformationTheory.binaryKLDiv ((∑ i ∈ s, X i ω) / (s.card : ℝ)) p) ∂μ ≤
      2 * Real.sqrt (s.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  let p' : unitInterval := ⟨p, hp.1.le, hp.2.le⟩
  let φ : ℝ → ℝ := fun u ↦
    Real.exp ((s.card : ℝ) * InformationTheory.binaryKLDiv (u / (s.card : ℝ)) p)
  have hφ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) (s.card : ℝ)) φ := by
    refine ⟨convex_Icc (0 : ℝ) (s.card : ℝ), fun x hx y hy a b ha hb hab ↦ ?_⟩
    dsimp only [φ]
    rw [show (a • x + b • y) / (s.card : ℝ) = a • (x / (s.card : ℝ)) + b • (y / (s.card : ℝ)) by
      simp only [smul_eq_mul]; ring]
    exact (InformationTheory.convexOn_exp_mul_binaryKLDiv_left (Nat.cast_nonneg s.card)
      hp.1 hp.2).2 ⟨div_nonneg hx.1 hcard_pos.le, (div_le_one hcard_pos).mpr hx.2⟩
      ⟨div_nonneg hy.1 hcard_pos.le, (div_le_one hcard_pos).mpr hy.2⟩ ha hb hab
  have hbin_eq : ∑ k ∈ Finset.range (s.card + 1), (Bin(s.card, p')).real {k} * φ (k : ℝ) =
      ∫ k : ℕ, Real.exp ((s.card : ℝ) *
        InformationTheory.binaryKLDiv ((k : ℝ) / (s.card : ℝ)) (p' : ℝ)) ∂Bin(s.card, p') := by
    rw [integral_binomial, ← Nat.range_succ_eq_Iic]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [binomial_real_singleton, smul_eq_mul]
  exact (hIndep.integral_convex_sum_le_binomial (p := p') hMeas hBdd hφ_conv hmean).trans
    (hbin_eq ▸ integral_exp_card_mul_binaryKLDiv_binomial_le hs.card_pos (p := p') hp)

/-- **Maurer's binary-KL exponential moment bound (universal `ENNReal`/`EReal.exp` form)**:
valid for **all** `p : unitInterval` (including `p = 0, 1`) and `s.Nonempty`,
`∫⁻ ω, EReal.exp (s.card * binaryKL (projIcc 0 1 zero_le_one ((∑ i ∈ s, X i ω) / s.card)) p) ∂μ ≤
  ENNReal.ofReal (2 * √s.card)`. -/
theorem lintegral_exp_card_mul_binaryKL_le (hIndep : iIndepFun X μ) {s : Finset ι}
    (hs : s.Nonempty) {p : unitInterval}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : (s.card : ℝ) * (p : ℝ) = ∑ i ∈ s, ∫ ω, X i ω ∂μ) :
    ∫⁻ ω, EReal.exp ((s.card : EReal) * (InformationTheory.binaryKL
        (Set.projIcc (0 : ℝ) 1 zero_le_one
          ((∑ i ∈ s, X i ω) / (s.card : ℝ))) p : EReal)) ∂μ ≤
      ENNReal.ofReal (2 * Real.sqrt (s.card : ℝ)) := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have h1_le_2sqrt : (1 : ℝ) ≤ 2 * Real.sqrt (s.card : ℝ) := by
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (s.card : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hs.card_pos)
    linarith
  rcases (unitInterval.nonneg p).eq_or_lt with hp0 | hp0_pos
  · obtain rfl : p = 0 := Subtype.ext hp0.symm
    have hi_int0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
      integral_nonneg_of_ae ((hBdd i hi).mono fun _ hω ↦ hω.1)).mp (by simpa using hmean.symm)
    have hi_ae0 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω = 0 := fun i hi ↦
      (integral_eq_zero_iff_of_nonneg_ae ((hBdd i hi).mono fun _ hω ↦ hω.1)
        (Integrable.of_mem_Icc 0 1 (hMeas i hi) (hBdd i hi))).mp (hi_int0 i hi)
    have hcongr : (fun ω ↦ EReal.exp ((s.card : EReal) * (InformationTheory.binaryKL
        (Set.projIcc (0 : ℝ) 1 zero_le_one ((∑ i ∈ s, X i ω) / (s.card : ℝ))) 0 : EReal))) =ᵐ[μ]
        fun _ ↦ 1 := by
      filter_upwards [(Filter.eventually_all_finset s).mpr hi_ae0] with ω hω
      simp [Finset.sum_eq_zero fun i hi ↦ hω i hi]
    rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1_le_2sqrt
  · rcases (unitInterval.le_one p).eq_or_lt with hp1 | hp1_lt
    · obtain rfl : p = 1 := Subtype.ext hp1
      have hsum1 : ∑ i ∈ s, ∫ ω, (1 - X i ω) ∂μ = 0 := by
        have hterm : ∀ i ∈ s, ∫ ω, (1 - X i ω) ∂μ = 1 - ∫ ω, X i ω ∂μ := fun i hi ↦ by
          have hXi := Integrable.of_mem_Icc 0 1 (hMeas i hi) (hBdd i hi)
          rw [integral_sub (integrable_const 1) hXi]; simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        linarith [show (s.card : ℝ) * ((1 : unitInterval) : ℝ) = (s.card : ℝ) by simp]
      have hi_int0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
        integral_nonneg_of_ae ((hBdd i hi).mono fun _ hω ↦ sub_nonneg.mpr hω.2)).mp hsum1
      have hi_ae1 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω = 1 := fun i hi ↦ by
        have hYi := Integrable.of_mem_Icc 0 1 (aemeasurable_const.sub (hMeas i hi))
          ((hBdd i hi).mono fun _ hω ↦ ⟨sub_nonneg.mpr hω.2, sub_le_self 1 hω.1⟩)
        have h0 := (integral_eq_zero_iff_of_nonneg_ae
          ((hBdd i hi).mono fun _ hω ↦ sub_nonneg.mpr hω.2) hYi).mp (hi_int0 i hi)
        exact h0.mono fun _ hω ↦ by simp only [Pi.zero_apply] at hω; linarith
      have hcongr : (fun ω ↦ EReal.exp ((s.card : EReal) * (InformationTheory.binaryKL
          (Set.projIcc (0 : ℝ) 1 zero_le_one ((∑ i ∈ s, X i ω) / (s.card : ℝ))) 1 : EReal))) =ᵐ[μ]
          fun _ ↦ 1 := by
        filter_upwards [(Filter.eventually_all_finset s).mpr hi_ae1] with ω hω
        rw [Finset.sum_congr rfl hω, Finset.sum_const, nsmul_eq_mul, mul_one,
          div_self hcard_pos.ne', Set.projIcc_right]
        simp
      rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal h1_le_2sqrt
    · have hp_ioo : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0_pos, hp1_lt⟩
      have hcongr : (fun ω ↦ EReal.exp ((s.card : EReal) * (InformationTheory.binaryKL
          (Set.projIcc (0 : ℝ) 1 zero_le_one
            ((∑ i ∈ s, X i ω) / (s.card : ℝ))) p : EReal))) =ᵐ[μ]
          fun ω ↦ ENNReal.ofReal (Real.exp ((s.card : ℝ) *
            InformationTheory.binaryKLDiv ((∑ i ∈ s, X i ω) / (s.card : ℝ)) (p : ℝ))) := by
        filter_upwards [(Filter.eventually_all_finset s).mpr hBdd] with ω hω
        have hmem : (∑ i ∈ s, X i ω) / (s.card : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (Finset.sum_nonneg fun i hi ↦ (hω i hi).1) hcard_pos.le,
            (div_le_one hcard_pos).mpr ((Finset.sum_le_sum fun i hi ↦ (hω i hi).2).trans (by simp))⟩
        exact ereal_exp_mul_binaryKL_eq_ofReal hmem hp_ioo s.card
      rw [lintegral_congr_ae hcongr,
        ← ofReal_integral_eq_lintegral_ofReal
          (hIndep.integrable_exp_card_mul_binaryKLDiv hs hMeas hBdd hp_ioo)
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal
        (hIndep.integral_exp_card_mul_binaryKLDiv_le hs hMeas hBdd hp_ioo hmean)

end iIndepFun

/-! ### `Measure.pi` i.i.d. Maurer inequalities -/

section MeasurePi

/-- **Maurer's binary-KL exponential moment bound for `Measure.pi` i.i.d. observables (universal
`ENNReal`/`EReal.exp` form)**: valid for all `p : unitInterval`. -/
theorem lintegral_exp_card_mul_binaryKL_pi_le
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] [Nonempty ι]
    {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf_meas : AEMeasurable f ν)
    (hf_bdd : ∀ᵐ x ∂ν, f x ∈ Set.Icc (0 : ℝ) 1)
    {p : unitInterval} (hmean : (p : ℝ) = ∫ x, f x ∂ν) :
    ∫⁻ ω : ι → α, EReal.exp ((Fintype.card ι : EReal) * (InformationTheory.binaryKL
        (Set.projIcc (0 : ℝ) 1 zero_le_one
          ((∑ i : ι, f (ω i)) / (Fintype.card ι : ℝ))) p : EReal))
      ∂(Measure.pi fun _ : ι ↦ ν) ≤
      ENNReal.ofReal (2 * Real.sqrt (Fintype.card ι : ℝ)) := by
  let P : Measure (ι → α) := Measure.pi fun _ : ι ↦ ν
  let X : ι → (ι → α) → ℝ := fun i ω ↦ f (ω i)
  have hIndep : iIndepFun X P := iIndepFun_pi fun _ ↦ hf_meas
  have hMeas : ∀ i ∈ (Finset.univ : Finset ι), AEMeasurable (X i) P := fun i _ ↦
    hf_meas.comp_quasiMeasurePreserving (measurePreserving_eval _ i).quasiMeasurePreserving
  have hBdd : ∀ i ∈ (Finset.univ : Finset ι), ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦
    (measurePreserving_eval (fun _ : ι ↦ ν) i).quasiMeasurePreserving.ae hf_bdd
  have hmean_sum : ((Finset.univ : Finset ι).card : ℝ) * (p : ℝ) =
      ∑ i ∈ (Finset.univ : Finset ι), ∫ ω, X i ω ∂P := by
    have hcoord : ∀ i : ι, ∫ ω, X i ω ∂P = (p : ℝ) := fun i ↦ by
      rw [hmean]; exact integral_comp_eval hf_meas.aestronglyMeasurable
    simp [hcoord, mul_comm]
  simpa only [Finset.card_univ] using
    hIndep.lintegral_exp_card_mul_binaryKL_le Finset.univ_nonempty hMeas hBdd hmean_sum

/-- **Maurer's binary-KL exponential moment bound for `Measure.pi` i.i.d. observables (guarded
real `binaryKLDiv` form)**: valid for `p ∈ Set.Ioo 0 1`. -/
theorem integral_exp_card_mul_binaryKLDiv_pi_le
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] [Nonempty ι]
    {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf_meas : AEMeasurable f ν)
    (hf_bdd : ∀ᵐ x ∂ν, f x ∈ Set.Icc (0 : ℝ) 1)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hmean : p = ∫ x, f x ∂ν) :
    ∫ ω : ι → α, Real.exp ((Fintype.card ι : ℝ) *
        InformationTheory.binaryKLDiv
          ((∑ i : ι, f (ω i)) / (Fintype.card ι : ℝ)) p)
      ∂(Measure.pi fun _ : ι ↦ ν) ≤
      2 * Real.sqrt (Fintype.card ι : ℝ) := by
  let P : Measure (ι → α) := Measure.pi fun _ : ι ↦ ν
  let X : ι → (ι → α) → ℝ := fun i ω ↦ f (ω i)
  have hIndep : iIndepFun X P := iIndepFun_pi fun _ ↦ hf_meas
  have hMeas : ∀ i ∈ (Finset.univ : Finset ι), AEMeasurable (X i) P := fun i _ ↦
    hf_meas.comp_quasiMeasurePreserving (measurePreserving_eval _ i).quasiMeasurePreserving
  have hBdd : ∀ i ∈ (Finset.univ : Finset ι), ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦
    (measurePreserving_eval (fun _ : ι ↦ ν) i).quasiMeasurePreserving.ae hf_bdd
  have hmean_sum : ((Finset.univ : Finset ι).card : ℝ) * p =
      ∑ i ∈ (Finset.univ : Finset ι), ∫ ω, X i ω ∂P := by
    have hcoord : ∀ i : ι, ∫ ω, X i ω ∂P = p := fun i ↦ by
      rw [hmean]; exact integral_comp_eval hf_meas.aestronglyMeasurable
    simp [hcoord, mul_comm]
  simpa only [Finset.card_univ] using
    hIndep.integral_exp_card_mul_binaryKLDiv_le Finset.univ_nonempty hMeas hBdd hp hmean_sum

end MeasurePi

/-! ### Non-vacuity, exact `n = 1`, strict `n = 2`, and boundary-guard sharpness witnesses -/

section Witnesses

/-- **Non-vacuity and sharpness witness for Maurer's binary-KL inequality**:
on `[Nontrivial (Fin 2 → ℕ)]`, witnesses exact `n = 1` equality (`2 = 2 * √1`), strict `n = 2`
Bernoulli product bound (`5 / 2 < 2 * √2`), and `p = 0` boundary-guard separation between `binaryKL`
(`∞`) and Mathlib's totalized `binaryKLDiv` (`0` and negative values). -/
theorem exists_nontrivial_maurerKL_witness :
    ∃ (p : unitInterval),
      let μ : Measure (Fin 2 → ℕ) := Measure.pi fun _ : Fin 2 ↦ Ber((1 : ℕ), 0, p)
      let X : Fin 2 → (Fin 2 → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
      Nontrivial (Fin 2 → ℕ) ∧
        (p : ℝ) = 1 / 2 ∧
        (∑ k ∈ Finset.range 2, ((1 : ℕ).choose k : ℝ) * ((k : ℝ) / 1) ^ k *
          (1 - (k : ℝ) / 1) ^ (1 - k) = 2) ∧
        (2 : ℝ) = 2 * Real.sqrt 1 ∧
        (∫ k : ℕ, Real.exp ((1 : ℝ) * InformationTheory.binaryKLDiv ((k : ℝ) / 1) (p : ℝ))
          ∂Bin(1, p) = 2) ∧
        (∑ k ∈ Finset.range 3, ((2 : ℕ).choose k : ℝ) * ((k : ℝ) / 2) ^ k *
          (1 - (k : ℝ) / 2) ^ (2 - k) = 5 / 2) ∧
        (5 / 2 : ℝ) < 2 * Real.sqrt 2 ∧
        iIndepFun X μ ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 2)), AEMeasurable (X i) μ) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) ∧
        ((2 : ℝ) * (p : ℝ) = ∑ i ∈ (Finset.univ : Finset (Fin 2)), ∫ ω, X i ω ∂μ) ∧
        (∫ ω, Real.exp ((2 : ℝ) * InformationTheory.binaryKLDiv
          ((∑ i : Fin 2, X i ω) / 2) (p : ℝ)) ∂μ = 5 / 2) ∧
        (∫⁻ ω, EReal.exp ((2 : EReal) * (InformationTheory.binaryKL
          (Set.projIcc (0 : ℝ) 1 zero_le_one ((∑ i : Fin 2, X i ω) / 2)) p : EReal)) ∂μ =
          ENNReal.ofReal (5 / 2)) ∧
        InformationTheory.binaryKL 1 0 = ∞ ∧
        InformationTheory.binaryKLDiv 1 0 = 0 ∧
        Real.exp ((2 : ℝ) * InformationTheory.binaryKLDiv 1 0) = 1 ∧
        InformationTheory.binaryKL p 0 = ∞ ∧
        InformationTheory.binaryKLDiv (p : ℝ) 0 < 0 := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure (Fin 2 → ℕ) := Measure.pi fun _ : Fin 2 ↦ Ber((1 : ℕ), 0, p)
  let X : Fin 2 → (Fin 2 → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
  have hp_val : (p : ℝ) = 1 / 2 := rfl
  have hp_ioo : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by rw [hp_val]; constructor <;> norm_num
  have hcomb1 : ∑ k ∈ Finset.range 2, ((1 : ℕ).choose k : ℝ) * ((k : ℝ) / 1) ^ k *
      (1 - (k : ℝ) / 1) ^ (1 - k) = 2 := by
    norm_num [Finset.sum_range_succ, Finset.range_zero]
  have hbin1 : ∫ k : ℕ, Real.exp ((1 : ℝ) * InformationTheory.binaryKLDiv ((k : ℝ) / 1) (p : ℝ))
      ∂Bin(1, p) = 2 := by
    rw [integral_binomial, ← Nat.range_succ_eq_Iic]
    simp only [smul_eq_mul]
    rw [Finset.sum_congr rfl fun k hk ↦ by
      simpa only [Nat.cast_one] using exp_mul_binaryKLDiv_binomial_term le_rfl
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hp_ioo.1 hp_ioo.2, hcomb1]
  have hcomb2 : ∑ k ∈ Finset.range 3, ((2 : ℕ).choose k : ℝ) * ((k : ℝ) / 2) ^ k *
      (1 - (k : ℝ) / 2) ^ (2 - k) = 5 / 2 := by
    norm_num [Finset.sum_range_succ, Finset.range_zero]
  have hlt2 : (5 / 2 : ℝ) < 2 * Real.sqrt 2 := by
    have hsq : (5 / 2 : ℝ) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hindep : iIndepFun X μ := by
    simpa [X, μ, Function.comp_def] using
      (iIndepFun_eval_pi_bernoulliMeasure (Fin 2) p).comp
        (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin 2)), AEMeasurable (X i) μ := fun _ _ ↦
    Measurable.of_discrete.aemeasurable
  have hbdd : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ by
      have hber : ∀ᵐ k : ℕ ∂Ber((1 : ℕ), 0, p), (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        rw [ae_iff]
        exact bernoulliMeasure_apply_of_notMem_of_notMem p
          (MeasurableSet.compl (isClosed_Icc.measurableSet.preimage measurable_from_top))
          (by simp) (by simp)
      have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ Ber((1 : ℕ), 0, p)) i
      exact hmp.quasiMeasurePreserving.ae hber
  have hmean : (2 : ℝ) * (p : ℝ) = ∑ i ∈ (Finset.univ : Finset (Fin 2)), ∫ ω, X i ω ∂μ := by
    have hcoord : ∀ i : Fin 2, ∫ ω, X i ω ∂μ = (p : ℝ) := fun i ↦ by
      dsimp only [X, μ]
      rw [integral_comp_eval (μ := fun _ : Fin 2 ↦ Ber((1 : ℕ), 0, p)) (f := (Nat.cast : ℕ → ℝ))
        Measurable.of_discrete.aestronglyMeasurable, integral_bernoulliMeasure]
      simp
    simp [hcoord]
  have hsum_law : HasLaw (fun ω : Fin 2 → ℕ ↦ ∑ i : Fin 2, ω i) Bin(2, p) μ := by
    simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin 2) p
  have hint2 : ∫ ω, Real.exp ((2 : ℝ) * InformationTheory.binaryKLDiv
      ((∑ i : Fin 2, X i ω) / 2) (p : ℝ)) ∂μ = 5 / 2 := by
    have hfn : (fun ω : Fin 2 → ℕ ↦ Real.exp ((2 : ℝ) * InformationTheory.binaryKLDiv
        ((∑ i : Fin 2, X i ω) / 2) (p : ℝ))) =
        (fun k : ℕ ↦ Real.exp ((2 : ℝ) * InformationTheory.binaryKLDiv ((k : ℝ) / 2) (p : ℝ))) ∘
          (fun ω : Fin 2 → ℕ ↦ ∑ i : Fin 2, ω i) := by ext ω; simp [X]
    rw [hfn, hsum_law.integral_comp Measurable.of_discrete.aestronglyMeasurable,
      integral_binomial, ← Nat.range_succ_eq_Iic]
    simp only [smul_eq_mul]
    rw [Finset.sum_congr rfl fun k hk ↦ by
      simpa only [Nat.cast_ofNat] using exp_mul_binaryKLDiv_binomial_term (by norm_num)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hp_ioo.1 hp_ioo.2, hcomb2]
  have hlint2 : ∫⁻ ω, EReal.exp ((2 : EReal) * (InformationTheory.binaryKL
      (Set.projIcc (0 : ℝ) 1 zero_le_one ((∑ i : Fin 2, X i ω) / 2)) p : EReal)) ∂μ =
      ENNReal.ofReal (5 / 2) := by
    have hcongr : (fun ω : Fin 2 → ℕ ↦ EReal.exp ((2 : EReal) * (InformationTheory.binaryKL
        (Set.projIcc (0 : ℝ) 1 zero_le_one ((∑ i : Fin 2, X i ω) / 2)) p : EReal))) =ᵐ[μ]
        fun ω ↦ ENNReal.ofReal (Real.exp ((2 : ℝ) * InformationTheory.binaryKLDiv
          ((∑ i : Fin 2, X i ω) / 2) (p : ℝ))) := by
      filter_upwards [(Filter.eventually_all_finset (Finset.univ : Finset (Fin 2))).mpr hbdd]
        with ω hω
      have hmem : (∑ i : Fin 2, X i ω) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Finset.sum_nonneg fun i hi ↦ (hω i hi).1) (by norm_num),
          (div_le_one (by norm_num)).mpr
            ((Finset.sum_le_sum fun i hi ↦ (hω i hi).2).trans (by simp))⟩
      exact ereal_exp_mul_binaryKL_eq_ofReal hmem hp_ioo 2
    have hint_ev : Integrable (fun ω : Fin 2 → ℕ ↦ Real.exp ((2 : ℝ) *
        InformationTheory.binaryKLDiv ((∑ i : Fin 2, X i ω) / 2) (p : ℝ))) μ := by
      simpa only [Finset.card_fin, Nat.cast_ofNat] using
        hindep.integrable_exp_card_mul_binaryKLDiv (Finset.univ_nonempty) hmeas hbdd hp_ioo
    rw [lintegral_congr_ae hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint_ev (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      hint2]
  have hkl_1_0 : InformationTheory.binaryKL 1 0 = ∞ := by
    rw [InformationTheory.binaryKL_zero_right]; simp
  have hkldiv_1_0 : InformationTheory.binaryKLDiv 1 0 = 0 := by
    rw [InformationTheory.binaryKLDiv_one_left]; simp
  have hkl_p_0 : InformationTheory.binaryKL p 0 = ∞ := by
    rw [InformationTheory.binaryKL_zero_right]
    simp [show p ≠ 0 from fun h ↦ by have := congrArg Subtype.val h; norm_num [p] at this]
  have hkldiv_p_0 : InformationTheory.binaryKLDiv (p : ℝ) 0 < 0 := by
    rw [InformationTheory.binaryKLDiv_def, hp_val]
    simp only [div_zero, Real.log_zero, mul_zero, sub_zero, div_one, zero_add]
    exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
  exact ⟨p, inferInstance, hp_val, hcomb1, by norm_num, hbin1, hcomb2, hlt2, hindep, hmeas, hbdd,
    hmean, hint2, hlint2, hkl_1_0, hkldiv_1_0, by rw [hkldiv_1_0, mul_zero, Real.exp_zero],
    hkl_p_0, hkldiv_p_0⟩

end Witnesses

end ProbabilityTheory
