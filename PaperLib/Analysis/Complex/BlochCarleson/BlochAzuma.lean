module

public import PaperLib.Analysis.Complex.BlochCarleson.BlochMartingale

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Moments.Azuma

/-!
# Azuma Concentration and Exponential-Square Integrability on Bloch Spaces

Establishes the Azuma–Hoeffding concentration inequality for `Complex.blochDyadicAvg`
(`Complex.card_blochDyadicAvg_sub_ge_le` and
`Complex.measureReal_unitDyadicInterval_blochDyadicAvg_sub_ge_le`), the small-exponent
exponential-square circle-average integrability theorems
(`Complex.exists_pos_circleAverage_exp_norm_sub_zero_sq_le`,
`Complex.exists_pos_circleAverage_exp_norm_sq_le_of_norm_le_one`, and
`Complex.exists_pos_circleAverage_exp_norm_sq_le_of_half_le`), and explicit non-vacuity and
separation witnesses (`Complex.dyadicRandomWalk`, `Complex.not_isBlochMartingale_dyadicRandomWalk`,
`Complex.exists_nonconst_isBlochMartingale`).

## Main declarations

* `Complex.card_blochDyadicAvg_sub_ge_le`,
  `Complex.measureReal_unitDyadicInterval_blochDyadicAvg_sub_ge_le`: Azuma concentration on dyadic
  subintervals of `[0, 1)`.
* `Complex.exists_pos_circleAverage_exp_norm_sub_zero_sq_le`,
  `Complex.exists_pos_circleAverage_exp_norm_sq_le_of_norm_le_one`,
  `Complex.exists_pos_circleAverage_exp_norm_sq_le_of_half_le`: exponential-square
  integrability on circles.
* `Complex.dyadicRandomWalk`, `Complex.dyadicRandomWalk_zero`, `Complex.dyadicRandomWalk_succ_def`,
  `Complex.dyadicRandomWalk_succ_even`, `Complex.dyadicRandomWalk_succ_odd`,
  `Complex.isDyadicMartingale_dyadicRandomWalk`, `Complex.not_isBlochMartingale_dyadicRandomWalk`,
  `Complex.exists_nonconst_isBlochMartingale`: canonical witnesses separating `IsDyadicMartingale`
  from `IsBlochMartingale`.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

section AzumaAndExpSquare

private lemma sum_range_two_mul {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N), f j = ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private noncomputable def unitCircleTurn (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * θ)

@[fun_prop] private lemma continuous_unitCircleTurn : Continuous unitCircleTurn := by
  unfold unitCircleTurn; fun_prop

private lemma norm_unitCircleTurn (θ : ℝ) : ‖unitCircleTurn θ‖ = 1 := by
  rw [unitCircleTurn, show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
    ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma hasDerivAt_unitCircleTurn (θ : ℝ) :
    HasDerivAt unitCircleTurn (2 * Real.pi * Complex.I * unitCircleTurn θ) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
      (2 * Real.pi * Complex.I) θ := by
    simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul (2 * Real.pi * Complex.I : ℂ)
  refine (hlin.cexp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
  · simp [unitCircleTurn]
  · simp [unitCircleTurn]; ring

private lemma r_mul_unitCircleTurn_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (r : ℂ) * unitCircleTurn θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0, norm_unitCircleTurn, mul_one]
  exact hr1

private lemma sum_exp_mul_dyadic_martingale_le {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S) {C : ℝ}
    (hC : 0 ≤ C) (hadj : ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C)
    (n₀ : ℕ) {k₀ : ℕ} (hk₀ : k₀ < 2 ^ n₀) (t : ℝ) (k : ℕ) :
    (2 : ℝ)⁻¹ ^ k * ∑ j ∈ Finset.range (2 ^ k),
        Real.exp (t * (S (n₀ + k) (2 ^ k * k₀ + j) - S n₀ k₀)) ≤
      Real.exp ((C / 2) ^ 2 * t ^ 2 / 2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : ∑ j ∈ Finset.range (2 ^ (k + 1)),
          Real.exp (t * (S (n₀ + (k + 1)) (2 ^ (k + 1) * k₀ + j) - S n₀ k₀)) =
        ∑ j ∈ Finset.range (2 ^ k),
          Real.exp (t * (S (n₀ + k) (2 ^ k * k₀ + j) - S n₀ k₀)) *
            (Real.exp (t * (S (n₀ + k + 1) (2 * (2 ^ k * k₀ + j)) -
                S (n₀ + k) (2 ^ k * k₀ + j))) +
              Real.exp (t * (S (n₀ + k + 1) (2 * (2 ^ k * k₀ + j) + 1) -
                S (n₀ + k) (2 ^ k * k₀ + j)))) := by
      have h2k : 2 ^ (k + 1) * k₀ = 2 * 2 ^ k * k₀ := by ring
      rw [h2k, show 2 ^ (k + 1) = 2 * 2 ^ k by ring, sum_range_two_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h0 : Real.exp (t * (S (n₀ + (k + 1)) (2 * 2 ^ k * k₀ + 2 * j) - S n₀ k₀)) =
          Real.exp (t * (S (n₀ + k) (2 ^ k * k₀ + j) - S n₀ k₀)) *
            Real.exp (t * (S (n₀ + k + 1) (2 * (2 ^ k * k₀ + j)) -
              S (n₀ + k) (2 ^ k * k₀ + j))) := by
        rw [show n₀ + (k + 1) = n₀ + k + 1 by omega,
          show 2 * 2 ^ k * k₀ + 2 * j = 2 * (2 ^ k * k₀ + j) by ring, ← Real.exp_add]
        congr 1; ring
      have h1 : Real.exp (t * (S (n₀ + (k + 1)) (2 * 2 ^ k * k₀ + (2 * j + 1)) - S n₀ k₀)) =
          Real.exp (t * (S (n₀ + k) (2 ^ k * k₀ + j) - S n₀ k₀)) *
            Real.exp (t * (S (n₀ + k + 1) (2 * (2 ^ k * k₀ + j) + 1) -
              S (n₀ + k) (2 ^ k * k₀ + j))) := by
        rw [show n₀ + (k + 1) = n₀ + k + 1 by omega,
          show 2 * 2 ^ k * k₀ + (2 * j + 1) = 2 * (2 ^ k * k₀ + j) + 1 by ring, ← Real.exp_add]
        congr 1; ring
      rw [h0, h1, ← mul_add]
    have hcosh : ∀ j ∈ Finset.range (2 ^ k),
        (1 / 2 : ℝ) *
            (Real.exp (t * (S (n₀ + k + 1) (2 * (2 ^ k * k₀ + j)) -
                S (n₀ + k) (2 ^ k * k₀ + j))) +
              Real.exp (t * (S (n₀ + k + 1) (2 * (2 ^ k * k₀ + j) + 1) -
                S (n₀ + k) (2 ^ k * k₀ + j)))) ≤
          Real.exp ((C / 2) ^ 2 * t ^ 2 / 2) := by
      intro j hj
      have hj_lt : 2 ^ k * k₀ + j < 2 ^ (n₀ + k) := by
        rw [Finset.mem_range] at hj; rw [pow_add]; nlinarith
      let ν : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)
      have hν_univ : ν Set.univ = 1 := by
        simp only [ν, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
          Set.indicator_univ, Pi.one_apply, smul_eq_mul]
        rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, one_div, ENNReal.inv_mul_cancel two_ne_zero
          ENNReal.ofNat_ne_top]
      have _ : IsProbabilityMeasure ν := ⟨hν_univ⟩
      have hint_ν : ∀ f : Bool → ℝ, ∫ b, f b ∂ν = (1 / 2 : ℝ) * (f false + f true) := fun f ↦ by
        rw [integral_smul_measure,
          integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
          integral_dirac, integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one,
          ENNReal.toReal_ofNat, smul_eq_mul]
      let X : Bool → ℝ := fun b ↦
        if b then S (n₀ + k + 1) (2 * (2 ^ k * k₀ + j) + 1)
        else S (n₀ + k + 1) (2 * (2 ^ k * k₀ + j))
      have hosc : ∀ a a' : Bool, |X a - X a'| ≤ C := by
        intro a a'; cases a <;> cases a' <;>
          simp only [X, Bool.false_eq_true, ↓reduceIte, sub_self, abs_zero, hC]
        · rw [abs_sub_comm]
          have hd := hadj (n₀ + k + 1) (2 * (2 ^ k * k₀ + j)) (by rw [pow_succ]; omega)
          rwa [Nat.mod_eq_of_lt (by rw [pow_succ]; omega)] at hd
        · have hd := hadj (n₀ + k + 1) (2 * (2 ^ k * k₀ + j)) (by rw [pow_succ]; omega)
          rwa [Nat.mod_eq_of_lt (by rw [pow_succ]; omega)] at hd
      have hhoeff := Measure.integral_exp_mul_sub_integral_le_of_abs_sub_le ν
        (Measurable.of_discrete.aemeasurable) hosc t
      have hmean : ∫ a', X a' ∂ν = S (n₀ + k) (2 ^ k * k₀ + j) := by
        have havg := hM (n₀ + k) (2 ^ k * k₀ + j) hj_lt
        rw [hint_ν]
        simp only [X, Bool.false_eq_true, ↓reduceIte, smul_eq_mul] at havg ⊢
        linarith
      rw [hmean, hint_ν] at hhoeff
      simpa only [X, Bool.false_eq_true, ↓reduceIte] using hhoeff
    calc (2 : ℝ)⁻¹ ^ (k + 1) * ∑ j ∈ Finset.range (2 ^ (k + 1)),
            Real.exp (t * (S (n₀ + (k + 1)) (2 ^ (k + 1) * k₀ + j) - S n₀ k₀))
        = (2 : ℝ)⁻¹ ^ k * ∑ j ∈ Finset.range (2 ^ k),
            Real.exp (t * (S (n₀ + k) (2 ^ k * k₀ + j) - S n₀ k₀)) *
              ((1 / 2 : ℝ) *
                (Real.exp (t * (S (n₀ + k + 1) (2 * (2 ^ k * k₀ + j)) -
                    S (n₀ + k) (2 ^ k * k₀ + j))) +
                  Real.exp (t * (S (n₀ + k + 1) (2 * (2 ^ k * k₀ + j) + 1) -
                    S (n₀ + k) (2 ^ k * k₀ + j))))) := by
            rw [hsplit, pow_succ, mul_assoc ((2 : ℝ)⁻¹ ^ k), Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (2 : ℝ)⁻¹ ^ k * ∑ j ∈ Finset.range (2 ^ k),
            Real.exp (t * (S (n₀ + k) (2 ^ k * k₀ + j) - S n₀ k₀)) *
              Real.exp ((C / 2) ^ 2 * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hcosh j hj) (Real.exp_pos _).le) (by positivity)
      _ ≤ Real.exp ((C / 2) ^ 2 * t ^ 2 / 2 * k) * Real.exp ((C / 2) ^ 2 * t ^ 2 / 2) := by
          rw [← Finset.sum_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp ((C / 2) ^ 2 * t ^ 2 / 2 * (k + 1 : ℕ)) := by
          rw [← Real.exp_add]; push_cast; congr 1; ring

private lemma card_dyadic_martingale_sub_ge_le {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S)
    {C : ℝ} (hC : 0 < C) (hadj : ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C)
    (n₀ : ℕ) {k₀ : ℕ} (hk₀ : k₀ < 2 ^ n₀) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (((Finset.range (2 ^ k)).filter fun j ↦
      u ≤ |S (n₀ + k) (2 ^ k * k₀ + j) - S n₀ k₀|).card : ℝ) ≤
        2 * (2 : ℝ) ^ k * Real.exp (-2 * u ^ 2 / (C ^ 2 * max (k : ℝ) 1)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [pow_zero, one_mul, add_zero, Nat.cast_zero, max_eq_right zero_le_one, mul_one]
    by_cases hu0 : u = 0
    · subst hu0; simp only [zero_pow two_ne_zero, mul_zero, zero_div, Real.exp_zero, mul_one]
      exact_mod_cast (Finset.card_filter_le (Finset.range 1) _).trans (by norm_num)
    · have hlt : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hempty : ((Finset.range 1).filter fun j ↦ u ≤ |S n₀ (k₀ + j) - S n₀ k₀|) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        rcases hj with ⟨hj1, hj2⟩
        have hj0 : j = 0 := by omega
        subst hj0; simp only [add_zero, sub_self, abs_zero] at hj2; linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hmax : max (k : ℝ) 1 = k := max_eq_left (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0)
    rw [hmax]
    set t : ℝ := 4 * u / (C ^ 2 * k)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hone_side : ∀ (T : ℕ → ℕ → ℝ), IsDyadicMartingale T →
        (∀ n : ℕ, ∀ m < 2 ^ n, |T n ((m + 1) % 2 ^ n) - T n m| ≤ C) →
        (((Finset.range (2 ^ k)).filter fun j ↦
          u ≤ T (n₀ + k) (2 ^ k * k₀ + j) - T n₀ k₀).card : ℝ) ≤
            (2 : ℝ) ^ k * Real.exp (-2 * u ^ 2 / (C ^ 2 * k)) := by
      intro T hMT hadjT
      let F := (Finset.range (2 ^ k)).filter fun j ↦ u ≤ T (n₀ + k) (2 ^ k * k₀ + j) - T n₀ k₀
      have hmarkov : (F.card : ℝ) * Real.exp (t * u) ≤
          ∑ j ∈ Finset.range (2 ^ k),
            Real.exp (t * (T (n₀ + k) (2 ^ k * k₀ + j) - T n₀ k₀)) := by
        calc (F.card : ℝ) * Real.exp (t * u)
            = ∑ _ ∈ F, Real.exp (t * u) := by simp
          _ ≤ ∑ j ∈ F, Real.exp (t * (T (n₀ + k) (2 ^ k * k₀ + j) - T n₀ k₀)) :=
              Finset.sum_le_sum fun j hj ↦ Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hj).2 ht)
          _ ≤ ∑ j ∈ Finset.range (2 ^ k),
              Real.exp (t * (T (n₀ + k) (2 ^ k * k₀ + j) - T n₀ k₀)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ (Real.exp_pos _).le
      have hmgf := sum_exp_mul_dyadic_martingale_le hMT hC.le hadjT n₀ hk₀ t k
      have hsum_le : ∑ j ∈ Finset.range (2 ^ k),
            Real.exp (t * (T (n₀ + k) (2 ^ k * k₀ + j) - T n₀ k₀)) ≤
          (2 : ℝ) ^ k * Real.exp ((C / 2) ^ 2 * t ^ 2 / 2 * k) := by
        have hmul := mul_le_mul_of_nonneg_left hmgf (by positivity : (0 : ℝ) ≤ 2 ^ k)
        rwa [← mul_assoc, show (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 by rw [← mul_pow]; norm_num,
          one_mul] at hmul
      have hcard_le : (F.card : ℝ) ≤
          (2 : ℝ) ^ k * Real.exp ((C / 2) ^ 2 * t ^ 2 / 2 * k - t * u) := by
        rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
        exact hmarkov.trans hsum_le
      refine hcard_le.trans_eq ?_
      congr 2; dsimp [t]; field_simp [hC.ne', hk_pos.ne']; ring
    have hnegM : IsDyadicMartingale (fun n m ↦ -S n m) := fun n m hm ↦ by
      have h := hM n m hm; simp only [smul_eq_mul] at h ⊢; linarith
    have hneg_adj : ∀ n : ℕ, ∀ m < 2 ^ n, |-S n ((m + 1) % 2 ^ n) - -S n m| ≤ C := fun n m hm ↦ by
      rw [show -S n ((m + 1) % 2 ^ n) - -S n m = -(S n ((m + 1) % 2 ^ n) - S n m) by ring, abs_neg]
      exact hadj n m hm
    have hunion : ((Finset.range (2 ^ k)).filter fun j ↦
          u ≤ |S (n₀ + k) (2 ^ k * k₀ + j) - S n₀ k₀|) ⊆
        ((Finset.range (2 ^ k)).filter fun j ↦
          u ≤ S (n₀ + k) (2 ^ k * k₀ + j) - S n₀ k₀) ∪
        ((Finset.range (2 ^ k)).filter fun j ↦
          u ≤ (-S (n₀ + k) (2 ^ k * k₀ + j)) - (-S n₀ k₀)) := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hj ⊢
      rcases le_abs.mp hj.2 with h1 | h2
      · exact Or.inl ⟨hj.1, h1⟩
      · exact Or.inr ⟨hj.1, by linarith⟩
    have hcard_union : (((Finset.range (2 ^ k)).filter fun j ↦
          u ≤ |S (n₀ + k) (2 ^ k * k₀ + j) - S n₀ k₀|).card : ℝ) ≤
        (((Finset.range (2 ^ k)).filter fun j ↦
          u ≤ S (n₀ + k) (2 ^ k * k₀ + j) - S n₀ k₀).card : ℝ) +
        (((Finset.range (2 ^ k)).filter fun j ↦
          u ≤ (-S (n₀ + k) (2 ^ k * k₀ + j)) - (-S n₀ k₀)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
    linarith [hone_side S hM hadj, hone_side (fun n m ↦ -S n m) hnegM hneg_adj]

/-- Azuma–Hoeffding subinterval count estimate for `blochDyadicAvg`: there exist universal
constants `C > 0` and `γ ∈ (0, 1)` (`C = 4`, `γ = 1 / 8100`) such that for every
`b : DiskBlochSpace` with `b.seminorm ≤ 1`, every dyadic interval `(n₀, k₀)` (`k₀ < 2 ^ n₀`),
every generation step `k : ℕ`, and every `ε ≥ 0`, the number of `k`-th generation subintervals
where `‖blochDyadicAvg b (n₀ + k) (2 ^ k * k₀ + j) - blochDyadicAvg b n₀ k₀‖ > ε * k` is at most
`C * 2 ^ k * exp (-γ * ε ^ 2 * k)`. -/
theorem card_blochDyadicAvg_sub_ge_le :
    ∃ C > (0 : ℝ), ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (b : DiskBlochSpace), b.seminorm ≤ 1 →
        ∀ (n₀ k₀ : ℕ), k₀ < 2 ^ n₀ → ∀ (k : ℕ) {ε : ℝ}, 0 ≤ ε →
          (((Finset.range (2 ^ k)).filter fun j ↦
            ε * (k : ℝ) <
              ‖blochDyadicAvg b (n₀ + k) (2 ^ k * k₀ + j) - blochDyadicAvg b n₀ k₀‖).card : ℝ) ≤
            C * (2 : ℝ) ^ k * Real.exp (-γ * ε ^ 2 * (k : ℝ)) := by
  refine ⟨4, by norm_num, 1 / 8100, ⟨by norm_num, by norm_num⟩,
    fun b hb n₀ k₀ hk₀ k ε hε ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · have hempty : ((Finset.range (2 ^ 0)).filter fun j ↦
        ε * ((0 : ℕ) : ℝ) <
          ‖blochDyadicAvg b (n₀ + 0) (2 ^ 0 * k₀ + j) - blochDyadicAvg b n₀ k₀‖) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      have hj0 : j = 0 := by omega
      subst hj0; simp at hj
    rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
  have hadj_re : ∀ n : ℕ, ∀ m < 2 ^ n,
      |(blochDyadicAvg b n ((m + 1) % 2 ^ n)).re - (blochDyadicAvg b n m).re| ≤ 90 :=
    fun n m hm ↦ by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans
        ((norm_blochDyadicAvg_adj_sub_le b hm).trans (by linarith))
  have hadj_im : ∀ n : ℕ, ∀ m < 2 ^ n,
      |(blochDyadicAvg b n ((m + 1) % 2 ^ n)).im - (blochDyadicAvg b n m).im| ≤ 90 :=
    fun n m hm ↦ by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans
        ((norm_blochDyadicAvg_adj_sub_le b hm).trans (by linarith))
  set u : ℝ := ε * (k : ℝ) / Real.sqrt 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hsub : ((Finset.range (2 ^ k)).filter fun j ↦
        ε * (k : ℝ) < ‖blochDyadicAvg b (n₀ + k) (2 ^ k * k₀ + j) - blochDyadicAvg b n₀ k₀‖) ⊆
      ((Finset.range (2 ^ k)).filter fun j ↦
        u ≤ |(blochDyadicAvg b (n₀ + k) (2 ^ k * k₀ + j)).re - (blochDyadicAvg b n₀ k₀).re|) ∪
      ((Finset.range (2 ^ k)).filter fun j ↦
        u ≤ |(blochDyadicAvg b (n₀ + k) (2 ^ k * k₀ + j)).im - (blochDyadicAvg b n₀ k₀).im|) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hj ⊢
    by_contra! hnot
    have hre := hnot.1 hj.1
    have him := hnot.2 hj.1
    set z := blochDyadicAvg b (n₀ + k) (2 ^ k * k₀ + j) - blochDyadicAvg b n₀ k₀
    have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hre2 : z.re ^ 2 ≤ u ^ 2 := by
      have : |z.re| < u := by simpa [z] using hre
      nlinarith [sq_abs z.re, abs_nonneg z.re]
    have him2 : z.im ^ 2 ≤ u ^ 2 := by
      have : |z.im| < u := by simpa [z] using him
      nlinarith [sq_abs z.im, abs_nonneg z.im]
    have hu2 : 2 * u ^ 2 = (ε * (k : ℝ)) ^ 2 := by
      dsimp [u]; rw [div_pow, Real.sq_sqrt zero_le_two]; ring
    have hlt_sq : (ε * (k : ℝ)) ^ 2 < ‖z‖ ^ 2 :=
      pow_lt_pow_left₀ hj.2 (by positivity) two_ne_zero
    linarith
  have hre_bd := card_dyadic_martingale_sub_ge_le
    (isDyadicMartingale_blochDyadicAvg b).map_re (by norm_num : (0 : ℝ) < 90) hadj_re n₀ hk₀ k hu
  have him_bd := card_dyadic_martingale_sub_ge_le
    (isDyadicMartingale_blochDyadicAvg b).map_im (by norm_num : (0 : ℝ) < 90) hadj_im n₀ hk₀ k hu
  have hexp_eq : -2 * u ^ 2 / ((90 : ℝ) ^ 2 * max (k : ℝ) 1) =
      -(1 / 8100 : ℝ) * ε ^ 2 * (k : ℝ) := by
    rw [max_eq_left hk_ge1]; dsimp [u]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    rw [div_pow, hsq2]; field_simp [show (k : ℝ) ≠ 0 by positivity]; ring
  rw [hexp_eq] at hre_bd him_bd
  have hcard_le : (((Finset.range (2 ^ k)).filter fun j ↦
        ε * (k : ℝ) < ‖blochDyadicAvg b (n₀ + k) (2 ^ k * k₀ + j) - blochDyadicAvg b n₀ k₀‖).card :
        ℝ) ≤
      (((Finset.range (2 ^ k)).filter fun j ↦
        u ≤ |(blochDyadicAvg b (n₀ + k) (2 ^ k * k₀ + j)).re -
          (blochDyadicAvg b n₀ k₀).re|).card : ℝ) +
      (((Finset.range (2 ^ k)).filter fun j ↦
        u ≤ |(blochDyadicAvg b (n₀ + k) (2 ^ k * k₀ + j)).im -
          (blochDyadicAvg b n₀ k₀).im|).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith

/-- Azuma–Hoeffding Lebesgue-measure estimate on `unitDyadicInterval n₀ k₀`: the union of `k`-th
generation subintervals inside `unitDyadicInterval n₀ k₀` on which
`‖blochDyadicAvg b (n₀ + k) (2 ^ k * k₀ + j) - blochDyadicAvg b n₀ k₀‖ > ε * k` has `volume.real`
at most `C * exp (-γ * ε ^ 2 * k) * (2 : ℝ)⁻¹ ^ n₀`. -/
theorem measureReal_unitDyadicInterval_blochDyadicAvg_sub_ge_le :
    ∃ C > (0 : ℝ), ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (b : DiskBlochSpace), b.seminorm ≤ 1 →
        ∀ (n₀ k₀ : ℕ), k₀ < 2 ^ n₀ → ∀ (k : ℕ) {ε : ℝ}, 0 ≤ ε →
          volume.real (⋃ j ∈ (Finset.range (2 ^ k)).filter (fun j ↦
              ε * (k : ℝ) <
                ‖blochDyadicAvg b (n₀ + k) (2 ^ k * k₀ + j) - blochDyadicAvg b n₀ k₀‖),
            unitDyadicInterval (n₀ + k) (2 ^ k * k₀ + j)) ≤
            C * Real.exp (-γ * ε ^ 2 * (k : ℝ)) * (2 : ℝ)⁻¹ ^ n₀ := by
  obtain ⟨C, hC, γ, hγ, hcard⟩ := card_blochDyadicAvg_sub_ge_le
  refine ⟨C, hC, γ, hγ, fun b hb n₀ k₀ hk₀ k ε hε ↦ ?_⟩
  set F := (Finset.range (2 ^ k)).filter fun j ↦
    ε * (k : ℝ) < ‖blochDyadicAvg b (n₀ + k) (2 ^ k * k₀ + j) - blochDyadicAvg b n₀ k₀‖
  have hmeas_le : volume (⋃ j ∈ F, unitDyadicInterval (n₀ + k) (2 ^ k * k₀ + j)) ≤
      ∑ j ∈ F, volume (unitDyadicInterval (n₀ + k) (2 ^ k * k₀ + j)) :=
    measure_biUnion_finset_le _ _
  simp_rw [volume_unitDyadicInterval] at hmeas_le
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hmeas_le
  have hreal : volume.real (⋃ j ∈ F, unitDyadicInterval (n₀ + k) (2 ^ k * k₀ + j)) ≤
      (F.card : ℝ) * (2 : ℝ)⁻¹ ^ (n₀ + k) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas_le
  calc volume.real (⋃ j ∈ F, unitDyadicInterval (n₀ + k) (2 ^ k * k₀ + j))
      ≤ (F.card : ℝ) * (2 : ℝ)⁻¹ ^ (n₀ + k) := hreal
    _ ≤ (C * (2 : ℝ) ^ k * Real.exp (-γ * ε ^ 2 * (k : ℝ))) * (2 : ℝ)⁻¹ ^ (n₀ + k) :=
        mul_le_mul_of_nonneg_right (hcard b hb n₀ k₀ hk₀ k hε) (by positivity)
    _ = C * Real.exp (-γ * ε ^ 2 * (k : ℝ)) * (2 : ℝ)⁻¹ ^ n₀ := by
        rw [pow_add]
        have h2k : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by rw [← mul_pow]; norm_num
        calc (C * (2 : ℝ) ^ k * Real.exp (-γ * ε ^ 2 * (k : ℝ))) *
              ((2 : ℝ)⁻¹ ^ n₀ * (2 : ℝ)⁻¹ ^ k)
            = C * Real.exp (-γ * ε ^ 2 * (k : ℝ)) * (2 : ℝ)⁻¹ ^ n₀ *
                ((2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k) := by ring
          _ = C * Real.exp (-γ * ε ^ 2 * (k : ℝ)) * (2 : ℝ)⁻¹ ^ n₀ := by rw [h2k, mul_one]

private lemma sum_exp_sq_dyadic_martingale_le {S : ℕ → ℕ → ℝ} (hMS : IsDyadicMartingale S)
    (hadjS : ∀ m : ℕ, ∀ j < 2 ^ m, |S m ((j + 1) % 2 ^ m) - S m j| ≤ 90)
    (n : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc : c * 90 ^ 2 * n ≤ 1 / 8) :
    (2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (2 ^ n), Real.exp (2 * c * (S n j - S 0 0) ^ 2) ≤ 2 := by
  have hhubbard : ∀ x : ℝ,
      Real.exp (2 * c * x ^ 2) =
        (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) * Real.exp (Real.sqrt (4 * c) * t * x) := by
    intro x
    have hcomp : ∀ t : ℝ, -(1 / 2 : ℝ) * t ^ 2 + Real.sqrt (4 * c) * t * x =
        -(1 / 2 : ℝ) * (t - Real.sqrt (4 * c) * x) ^ 2 + 2 * c * x ^ 2 := fun t ↦ by
      have hsq : Real.sqrt (4 * c) ^ 2 = 4 * c := Real.sq_sqrt (by positivity)
      nlinarith [hsq]
    simp_rw [← Real.exp_add, hcomp, Real.exp_add, integral_mul_const]
    rw [integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2))
      (Real.sqrt (4 * c) * x) (μ := volume), integral_gaussian (1 / 2 : ℝ),
      show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
  have hint_term : ∀ j : ℕ, Integrable fun t : ℝ ↦
      Real.exp (-(1 / 2 : ℝ) * t ^ 2) *
        Real.exp (Real.sqrt (4 * c) * t * (S n j - S 0 0)) := fun j ↦ by
    set α := Real.sqrt (4 * c) * (S n j - S 0 0)
    have hcomp : ∀ t : ℝ, -(1 / 2 : ℝ) * t ^ 2 + α * t =
        -(1 / 2 : ℝ) * (t - α) ^ 2 + α ^ 2 / 2 := fun t ↦ by ring
    simp_rw [← Real.exp_add, mul_assoc (Real.sqrt (4 * c)) _ _,
      mul_comm _ (S n j - S 0 0), ← mul_assoc,
      show ∀ t : ℝ, Real.sqrt (4 * c) * (S n j - S 0 0) * t = α * t from fun _ ↦ rfl,
      hcomp, Real.exp_add]
    exact ((integrable_exp_neg_mul_sq
      (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right α).mul_const _
  have hint_fsum : ∀ s : Finset ℕ, Integrable fun t : ℝ ↦ ∑ j ∈ s,
      Real.exp (-(1 / 2 : ℝ) * t ^ 2) *
        Real.exp (Real.sqrt (4 * c) * t * (S n j - S 0 0)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b t hb iht => simp_rw [Finset.sum_insert hb]; exact (hint_term b).add iht
  have hint_sum : ∀ (s : Finset ℕ),
      (∑ j ∈ s, ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) *
        Real.exp (Real.sqrt (4 * c) * t * (S n j - S 0 0))) =
      ∫ t : ℝ, ∑ j ∈ s, Real.exp (-(1 / 2 : ℝ) * t ^ 2) *
        Real.exp (Real.sqrt (4 * c) * t * (S n j - S 0 0)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; rw [ih, ← integral_add (hint_term a) (hint_fsum s)]
  simp_rw [hhubbard, ← Finset.mul_sum]
  rw [hint_sum,
    show (2 : ℝ)⁻¹ ^ n * ((Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ t : ℝ, ∑ j ∈ Finset.range (2 ^ n),
        Real.exp (-(1 / 2 : ℝ) * t ^ 2) * Real.exp (Real.sqrt (4 * c) * t * (S n j - S 0 0))) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) *
          ((2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (2 ^ n),
            Real.exp ((Real.sqrt (4 * c) * t) * (S n j - S 0 0))) by
      rw [← mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ n), mul_assoc, ← integral_const_mul]
      congr 1; refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ n), mul_assoc]]
  have hpt : ∀ t : ℝ,
      Real.exp (-(1 / 2 : ℝ) * t ^ 2) *
          ((2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (2 ^ n),
            Real.exp ((Real.sqrt (4 * c) * t) * (S n j - S 0 0))) ≤
        Real.exp (-(1 / 4 : ℝ) * t ^ 2) := fun t ↦ by
    have hmgf := sum_exp_mul_dyadic_martingale_le hMS (by norm_num : (0 : ℝ) ≤ 90)
      hadjS 0 (k₀ := 0) (by norm_num) (Real.sqrt (4 * c) * t) n
    simp only [zero_add, mul_zero] at hmgf
    have hexp_le :
        (90 / 2 : ℝ) ^ 2 * (Real.sqrt (4 * c) * t) ^ 2 / 2 * n ≤ (1 / 4 : ℝ) * t ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : (90 / 2 : ℝ) ^ 2 * (4 * c * t ^ 2) / 2 * n =
          (c * 90 ^ 2 * n / 2) * t ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
    calc Real.exp (-(1 / 2 : ℝ) * t ^ 2) *
            ((2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (2 ^ n),
              Real.exp ((Real.sqrt (4 * c) * t) * (S n j - S 0 0)))
        ≤ Real.exp (-(1 / 2 : ℝ) * t ^ 2) * Real.exp ((1 / 4 : ℝ) * t ^ 2) :=
            mul_le_mul_of_nonneg_left (hmgf.trans (Real.exp_le_exp.mpr hexp_le))
              (Real.exp_pos _).le
      _ = Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hint_lhs : Integrable fun t : ℝ ↦
      Real.exp (-(1 / 2 : ℝ) * t ^ 2) *
        ((2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (2 ^ n),
          Real.exp ((Real.sqrt (4 * c) * t) * (S n j - S 0 0))) := by
    have heq : (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2) *
        ((2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (2 ^ n),
          Real.exp ((Real.sqrt (4 * c) * t) * (S n j - S 0 0)))) =
        fun t : ℝ ↦ (2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (2 ^ n),
          Real.exp (-(1 / 2 : ℝ) * t ^ 2) *
            Real.exp (Real.sqrt (4 * c) * t * (S n j - S 0 0)) := by
      ext t; rw [← Finset.mul_sum, ← mul_assoc, mul_comm (Real.exp _), mul_assoc]
    rw [heq]; exact (hint_fsum _).const_mul _
  calc (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) *
            ((2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (2 ^ n),
              Real.exp ((Real.sqrt (4 * c) * t) * (S n j - S 0 0)))
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t : ℝ, Real.exp (-(1 / 4 : ℝ) * t ^ 2) :=
          mul_le_mul_of_nonneg_left
            (integral_mono hint_lhs (integrable_exp_neg_mul_sq (by norm_num)) hpt)
            (by positivity)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (4 * Real.pi) := by
          rw [integral_gaussian (1 / 4 : ℝ), show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring]
    _ ≤ 2 := by
          have h4 : Real.sqrt (4 * Real.pi) ≤ Real.sqrt (2 * Real.pi) * 2 := by
            rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
              Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            linarith [Real.pi_pos]
          calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (4 * Real.pi)
              ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi) * 2) :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = 2 := by
                rw [← mul_assoc,
                  inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]

private lemma sum_exp_norm_sq_blochDyadicAvg_le (b : DiskBlochSpace) (hb : b.seminorm ≤ 1)
    (n : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc : c * 90 ^ 2 * n ≤ 1 / 8) :
    (2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (2 ^ n),
        Real.exp (c * ‖blochDyadicAvg b n j - b 0‖ ^ 2) ≤ 2 := by
  have hadj_re : ∀ m : ℕ, ∀ j < 2 ^ m,
      |(blochDyadicAvg b m ((j + 1) % 2 ^ m)).re - (blochDyadicAvg b m j).re| ≤ 90 :=
    fun m j hj ↦ by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans
        ((norm_blochDyadicAvg_adj_sub_le b hj).trans (by linarith))
  have hadj_im : ∀ m : ℕ, ∀ j < 2 ^ m,
      |(blochDyadicAvg b m ((j + 1) % 2 ^ m)).im - (blochDyadicAvg b m j).im| ≤ 90 :=
    fun m j hj ↦ by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans
        ((norm_blochDyadicAvg_adj_sub_le b hj).trans (by linarith))
  have hre_le := sum_exp_sq_dyadic_martingale_le
    (isDyadicMartingale_blochDyadicAvg b).map_re hadj_re n hc0 hc
  have him_le := sum_exp_sq_dyadic_martingale_le
    (isDyadicMartingale_blochDyadicAvg b).map_im hadj_im n hc0 hc
  simp only [blochDyadicAvg_zero] at hre_le him_le
  have hpoint : ∀ j : ℕ, Real.exp (c * ‖blochDyadicAvg b n j - b 0‖ ^ 2) ≤
      (1 / 2 : ℝ) * (Real.exp (2 * c * ((blochDyadicAvg b n j).re - (b 0).re) ^ 2) +
        Real.exp (2 * c * ((blochDyadicAvg b n j).im - (b 0).im) ^ 2)) := fun j ↦ by
    set z := blochDyadicAvg b n j - b 0
    have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hsq, mul_add, Real.exp_add]
    have hdiff := sq_nonneg (Real.exp (c * z.re ^ 2) - Real.exp (c * z.im ^ 2))
    have hsq_re : Real.exp (c * z.re ^ 2) ^ 2 = Real.exp (2 * c * z.re ^ 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq_im : Real.exp (c * z.im ^ 2) ^ 2 = Real.exp (2 * c * z.im ^ 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    simp only [z, Complex.sub_re, Complex.sub_im] at hdiff hsq_re hsq_im ⊢
    nlinarith
  calc (2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (2 ^ n), Real.exp (c * ‖blochDyadicAvg b n j - b 0‖ ^ 2)
      ≤ (2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (2 ^ n),
          (1 / 2 : ℝ) * (Real.exp (2 * c * ((blochDyadicAvg b n j).re - (b 0).re) ^ 2) +
            Real.exp (2 * c * ((blochDyadicAvg b n j).im - (b 0).im) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpoint j) (by positivity)
    _ = (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (2 ^ n),
            Real.exp (2 * c * ((blochDyadicAvg b n j).re - (b 0).re) ^ 2) +
          (2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (2 ^ n),
            Real.exp (2 * c * ((blochDyadicAvg b n j).im - (b 0).im) ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
    _ ≤ (1 / 2 : ℝ) * (2 + 2) := by linarith
    _ = 2 := by norm_num

private lemma circleAverage_exp_norm_sub_zero_sq_le_of_lt_half (b : DiskBlochSpace)
    (hb : b.seminorm ≤ 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hr_small : r < 1 / 2)
    {a : ℝ} (ha_ub : a ≤ (520000 : ℝ)⁻¹) :
    Real.circleAverage
      (fun z ↦ Real.exp (a * ‖b z - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2)))) 0 r ≤
        2 * Real.exp 1 := by
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hL_pos : 0 < -Real.log (1 - r ^ 2) :=
    neg_pos.mpr (Real.log_neg h1r2_pos (by nlinarith [sq_pos_of_pos hr0]))
  refine Real.circleAverage_mono_on_of_le_circle ?_ (fun z hz ↦ ?_)
  · refine ContinuousOn.circleIntegrable hr0.le ?_
    have hsub : sphere (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := sphere_subset_ball hr1
    exact Real.continuous_exp.comp_continuousOn <|
      (continuousOn_const.mul
        (((b.differentiableOn.mono hsub).continuousOn.sub
          continuousOn_const).norm.pow 2)).div_const _
  · rw [abs_of_pos hr0] at hz
    have hz_norm : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz_norm]; exact hr1
    have hbz : ‖b z - b 0‖ ≤ 2 * r := by
      have hlog_bd := b.norm_sub_zero_le_log_mul_seminorm hz_ball
      rw [hz_norm] at hlog_bd
      have hlog_le : Real.log ((1 + r) / (1 - r)) ≤ 4 * r := by
        have h1 : (1 + r) / (1 - r) ≤ 1 + 4 * r := by
          rw [div_le_iff₀ (by linarith)]; nlinarith [hr_small]
        exact (Real.log_le_log (div_pos (by linarith) (by linarith)) h1).trans
          (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 4 * r)])
      have hmul : (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) * b.seminorm ≤ 2 * r := by
        calc (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) * b.seminorm
            ≤ (1 / 2 : ℝ) * (4 * r) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hb
                b.seminorm_nonneg (by linarith)
          _ = 2 * r := by ring
      exact hlog_bd.trans hmul
    have hL_ge : r ^ 2 ≤ -Real.log (1 - r ^ 2) := by
      linarith [Real.log_le_sub_one_of_pos h1r2_pos]
    have hexp_le : a * ‖b z - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2)) ≤ 1 := by
      rw [div_le_one hL_pos]
      have hsq : ‖b z - b 0‖ ^ 2 ≤ 4 * r ^ 2 := by
        nlinarith [norm_nonneg (b z - b 0), hbz]
      calc a * ‖b z - b 0‖ ^ 2 ≤ (520000 : ℝ)⁻¹ * (4 * r ^ 2) :=
            mul_le_mul ha_ub hsq (sq_nonneg _) (by positivity)
        _ ≤ r ^ 2 := by nlinarith [sq_nonneg r]
        _ ≤ -Real.log (1 - r ^ 2) := hL_ge
    linarith [Real.exp_le_exp.mpr hexp_le, Real.exp_pos (1 : ℝ)]

private lemma exists_dyadic_scale_neg_log_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hr_large : 1 / 2 ≤ r) :
    ∃ n : ℕ, 1 ≤ n ∧ (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 - r ∧ 1 - r ≤ (2 : ℝ)⁻¹ ^ n ∧
      (n : ℝ) / 4 ≤ -Real.log (1 - r ^ 2) := by
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hex_pow : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ m < 1 - r :=
    exists_pow_lt_of_lt_one (sub_pos.mpr hr1) (by norm_num)
  classical
  let m := Nat.find hex_pow
  have hm_spec : (2 : ℝ)⁻¹ ^ m < 1 - r := Nat.find_spec hex_pow
  have hm_pos : 2 ≤ m := by
    by_contra! hm_lt
    interval_cases m
    · norm_num at hm_spec; linarith
    · norm_num at hm_spec; linarith
  let n : ℕ := m - 1
  have hn_ge1 : 1 ≤ n := by omega
  have hm_eq : m = n + 1 := by omega
  have hr_lo : (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 - r := by rw [← hm_eq]; exact hm_spec.le
  have hr_hi : 1 - r ≤ (2 : ℝ)⁻¹ ^ n := by
    by_contra! hgt
    exact Nat.find_min hex_pow (show n < m by omega) hgt
  refine ⟨n, hn_ge1, hr_lo, hr_hi, ?_⟩
  by_cases hn1 : n = 1
  · rw [hn1, Nat.cast_one]
    have h1r2_le : 1 - r ^ 2 ≤ 3 / 4 := by nlinarith [hr_large]
    have hlog34 : Real.log (3 / 4 : ℝ) ≤ -1 / 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    linarith [Real.log_le_log h1r2_pos h1r2_le]
  · have hn2 : 2 ≤ n := by omega
    have h1r2_le : 1 - r ^ 2 ≤ (2 : ℝ)⁻¹ ^ (n - 1) := by
      have h1r2 : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
      have hpow : 2 * (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ (n - 1) := by
        have hn_sub : n = (n - 1) + 1 := (Nat.sub_add_cancel hn_ge1).symm
        conv_lhs => rw [hn_sub, pow_succ]
        ring
      linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2⁻¹)
      rw [Real.log_inv] at h; linarith
    have hlog_le := Real.log_le_log h1r2_pos h1r2_le
    rw [Real.log_pow, Real.log_inv] at hlog_le
    have hn_cast : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n - 1))
    nlinarith

private lemma circleAverage_exp_norm_sub_zero_sq_le_of_half_le (b : DiskBlochSpace)
    (hb : b.seminorm ≤ 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hr_large : 1 / 2 ≤ r)
    {a : ℝ} (ha0 : 0 < a) (ha_ub : a ≤ (520000 : ℝ)⁻¹) :
    Real.circleAverage
      (fun z ↦ Real.exp (a * ‖b z - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2)))) 0 r ≤
        2 * Real.exp 1 := by
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hL_pos : 0 < -Real.log (1 - r ^ 2) :=
    neg_pos.mpr (Real.log_neg h1r2_pos (by nlinarith [sq_pos_of_pos hr0]))
  obtain ⟨n, hn_ge1, hr_lo, hr_hi, hL_ge⟩ :=
    exists_dyadic_scale_neg_log_le hr0 hr1 hr_large
  set g : ℂ → ℝ := fun z ↦ Real.exp (a * ‖b z - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2)))
  have hg_cont : Continuous fun θ : ℝ ↦ g (circleMap 0 r (2 * Real.pi * θ)) := by
    refine Real.continuous_exp.comp <| Continuous.div_const ?_ _
    refine continuous_const.mul <| (Continuous.norm ?_).pow 2
    refine (b.differentiableOn.continuousOn.comp_continuous (by fun_prop) fun θ ↦ ?_).sub
      continuous_const
    simp only [circleMap, zero_add, mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have hca_eq : Real.circleAverage g 0 r =
      ∫ θ in (0 : ℝ)..1, g (circleMap 0 r (2 * Real.pi * θ)) := by
    rw [Real.circleAverage_def]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun φ : ℝ ↦ g (circleMap 0 r φ)) (a := (0 : ℝ)) (b := 1)
      (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub ⊢
    exact hsub.symm
  have hpart : ∀ N : ℕ, ∫ θ in (0 : ℝ)..((N : ℝ) / (2 : ℝ) ^ n),
        g (circleMap 0 r (2 * Real.pi * θ)) =
      ∑ j ∈ Finset.range N,
        ∫ θ in ((j : ℝ) / (2 : ℝ) ^ n)..(((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n),
          g (circleMap 0 r (2 * Real.pi * θ)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih, intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
  have h1_eq : ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n = 1 := by
    push_cast; exact div_self (by positivity)
  rw [hca_eq]
  conv_lhs => rw [← h1_eq]
  rw [hpart (2 ^ n)]
  set c : ℝ := 2 * a / (-Real.log (1 - r ^ 2))
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc_small : c * 90 ^ 2 * n ≤ 1 / 8 := by
    dsimp [c]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hL_pos]
    calc 2 * a * 90 ^ 2 * (n : ℝ) ≤ 2 * (520000 : ℝ)⁻¹ * 90 ^ 2 * (n : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (Nat.cast_nonneg n)
      _ ≤ 1 / 8 * ((n : ℝ) / 4) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      _ ≤ 1 / 8 * (-Real.log (1 - r ^ 2)) := mul_le_mul_of_nonneg_left hL_ge (by positivity)
  have hpiece : ∀ j ∈ Finset.range (2 ^ n),
      ∫ θ in ((j : ℝ) / (2 : ℝ) ^ n)..(((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n),
          g (circleMap 0 r (2 * Real.pi * θ)) ≤
        (2 : ℝ)⁻¹ ^ n * (Real.exp 1 * Real.exp (c * ‖blochDyadicAvg b n j - b 0‖ ^ 2)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    set u := (j : ℝ) / (2 : ℝ) ^ n; set v := ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    have huv : v - u = (2 : ℝ)⁻¹ ^ n := by dsimp [u, v]; push_cast; rw [inv_pow]; ring
    have hu_le : u ≤ v := by linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity]
    have hpt : ∀ θ ∈ Icc u v, g (circleMap 0 r (2 * Real.pi * θ)) ≤
        Real.exp 1 * Real.exp (c * ‖blochDyadicAvg b n j - b 0‖ ^ 2) := fun θ hθ ↦ by
      have hθ_dist : |θ - u| ≤ 2 * (2 : ℝ)⁻¹ ^ n := by
        rw [abs_of_nonneg (sub_nonneg.mpr hθ.1)]
        linarith [hθ.2, huv, show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity]
      have htop := norm_blochDyadicAvg_sub_le b hj hr0.le hr_lo hr_hi hθ_dist
      have hcm_eq : circleMap 0 r (2 * Real.pi * θ) =
          (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ) := by
        simp only [circleMap, zero_add]
        rw [show ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I =
          2 * Real.pi * Complex.I * θ by push_cast; ring]
      rw [← hcm_eq] at htop
      have htri := norm_add_le (b (circleMap 0 r (2 * Real.pi * θ)) - blochDyadicAvg b n j)
        (blochDyadicAvg b n j - b 0)
      rw [sub_add_sub_cancel,
        norm_sub_rev (b (circleMap 0 r (2 * Real.pi * θ))) (blochDyadicAvg b n j)] at htri
      have h45 : ‖blochDyadicAvg b n j - b (circleMap 0 r (2 * Real.pi * θ))‖ ≤ 45 :=
        htop.trans (by linarith)
      have hsq_bd : ‖b (circleMap 0 r (2 * Real.pi * θ)) - b 0‖ ^ 2 ≤
          2 * 45 ^ 2 + 2 * ‖blochDyadicAvg b n j - b 0‖ ^ 2 := by
        have hsum_le : ‖b (circleMap 0 r (2 * Real.pi * θ)) - b 0‖ ≤
            45 + ‖blochDyadicAvg b n j - b 0‖ := by linarith
        nlinarith [sq_nonneg (45 - ‖blochDyadicAvg b n j - b 0‖),
          norm_nonneg (b (circleMap 0 r (2 * Real.pi * θ)) - b 0),
          norm_nonneg (blochDyadicAvg b n j - b 0), hsum_le]
      have ha45 : a * (2 * 45 ^ 2) / (-Real.log (1 - r ^ 2)) ≤ 1 := by
        rw [div_le_one hL_pos]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_ge1
        linarith [ha_ub, hL_ge]
      dsimp [g, c]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      calc a * ‖b (circleMap 0 r (2 * Real.pi * θ)) - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2))
          ≤ a * (2 * 45 ^ 2 + 2 * ‖blochDyadicAvg b n j - b 0‖ ^ 2) / (-Real.log (1 - r ^ 2)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_bd ha0.le) hL_pos.le
        _ = a * (2 * 45 ^ 2) / (-Real.log (1 - r ^ 2)) +
            2 * a / (-Real.log (1 - r ^ 2)) * ‖blochDyadicAvg b n j - b 0‖ ^ 2 := by ring
        _ ≤ 1 + 2 * a / (-Real.log (1 - r ^ 2)) * ‖blochDyadicAvg b n j - b 0‖ ^ 2 := by linarith
    calc ∫ θ in u..v, g (circleMap 0 r (2 * Real.pi * θ))
        ≤ ∫ _ in u..v, Real.exp 1 * Real.exp (c * ‖blochDyadicAvg b n j - b 0‖ ^ 2) :=
            intervalIntegral.integral_mono_on hu_le (hg_cont.intervalIntegrable _ _)
              intervalIntegrable_const hpt
      _ = (2 : ℝ)⁻¹ ^ n * (Real.exp 1 * Real.exp (c * ‖blochDyadicAvg b n j - b 0‖ ^ 2)) := by
            rw [intervalIntegral.integral_const, huv, smul_eq_mul]
  calc ∑ j ∈ Finset.range (2 ^ n),
          ∫ θ in ((j : ℝ) / (2 : ℝ) ^ n)..(((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n),
            g (circleMap 0 r (2 * Real.pi * θ))
      ≤ ∑ j ∈ Finset.range (2 ^ n),
          (2 : ℝ)⁻¹ ^ n * (Real.exp 1 * Real.exp (c * ‖blochDyadicAvg b n j - b 0‖ ^ 2)) :=
          Finset.sum_le_sum hpiece
    _ = Real.exp 1 * ((2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (2 ^ n),
          Real.exp (c * ‖blochDyadicAvg b n j - b 0‖ ^ 2)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ Real.exp 1 * 2 :=
          mul_le_mul_of_nonneg_left (sum_exp_norm_sq_blochDyadicAvg_le b hb n hc0 hc_small)
            (Real.exp_pos _).le
    _ = 2 * Real.exp 1 := by ring

/-- Small-exponent exponential-square circle-average bound (`\label{eqn:hedelnman}`): there exist
universal constants `a₀ ∈ (0, 1)` and `C > 0` such that for all `b : DiskBlochSpace` with
`b.seminorm ≤ 1`, all radii `r ∈ Set.Ioo (0 : ℝ) 1`, and all `a ∈ Set.Ioc 0 a₀`,
`circleAverage (fun z ↦ exp (a * ‖b z - b 0‖ ^ 2 / (-log (1 - r ^ 2)))) 0 r ≤ C`. -/
theorem exists_pos_circleAverage_exp_norm_sub_zero_sq_le :
    ∃ a₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      ∀ (b : DiskBlochSpace), b.seminorm ≤ 1 →
        ∀ {r : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 → ∀ {a : ℝ}, a ∈ Set.Ioc 0 a₀ →
          Real.circleAverage
            (fun z ↦ Real.exp (a * ‖b z - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2)))) 0 r ≤ C := by
  refine ⟨(520000 : ℝ)⁻¹, ⟨by norm_num, by norm_num⟩, 2 * Real.exp 1, by positivity,
    fun b hb r ⟨hr0, hr1⟩ a ⟨ha0, ha_ub⟩ ↦ ?_⟩
  rcases lt_or_ge r (1 / 2) with hr_small | hr_large
  · exact circleAverage_exp_norm_sub_zero_sq_le_of_lt_half b hb hr0 hr1 hr_small ha_ub
  · exact circleAverage_exp_norm_sub_zero_sq_le_of_half_le b hb hr0 hr1 hr_large ha0 ha_ub

/-- Specialization of `exists_pos_circleAverage_exp_norm_sub_zero_sq_le` to functions normalized by
`‖b‖ ≤ 1` and `b 0 = 0` (`\label{eqn:hedelnman}`). -/
theorem exists_pos_circleAverage_exp_norm_sq_le_of_norm_le_one :
    ∃ a₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      ∀ (b : DiskBlochSpace), ‖b‖ ≤ 1 → b 0 = 0 →
        ∀ {r : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 → ∀ {a : ℝ}, a ∈ Set.Ioc 0 a₀ →
          Real.circleAverage
            (fun z ↦ Real.exp (a * ‖b z‖ ^ 2 / (-Real.log (1 - r ^ 2)))) 0 r ≤ C := by
  obtain ⟨a₀, ha₀, C, hC, hbd⟩ := exists_pos_circleAverage_exp_norm_sub_zero_sq_le
  refine ⟨a₀, ha₀, C, hC, fun b hnorm hb0 r hr a ha ↦ ?_⟩
  have hsem : b.seminorm ≤ 1 := by
    rw [DiskBlochSpace.norm_eq_norm_zero_add_seminorm, hb0, norm_zero, zero_add] at hnorm
    exact hnorm
  simpa [hb0] using hbd b hsem hr ha

/-- Small-exponent exponential-square circle-average bound on `[1 / 2, 1)` for `‖b‖ ≤ 1`
without assuming `b 0 = 0` (`\label{thm:bloch-exp-square-integrability}(ii)`). -/
theorem exists_pos_circleAverage_exp_norm_sq_le_of_half_le :
    ∃ a₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      ∀ (b : DiskBlochSpace), ‖b‖ ≤ 1 →
        ∀ {r : ℝ}, r ∈ Set.Ico (1 / 2 : ℝ) 1 → ∀ {a : ℝ}, a ∈ Set.Ioc 0 a₀ →
          Real.circleAverage
            (fun z ↦ Real.exp (a * ‖b z‖ ^ 2 / (-Real.log (1 - r ^ 2)))) 0 r ≤ C := by
  obtain ⟨a₀, ha₀, C, hC, hbd⟩ := exists_pos_circleAverage_exp_norm_sub_zero_sq_le
  refine ⟨min (a₀ / 2) (1 / 8), ⟨lt_min (half_pos ha₀.1) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, Real.exp 1 * C,
    mul_pos (Real.exp_pos 1) hC, fun b hnorm {r} hr {a} ha ↦ ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have h1r2_le : 1 - r ^ 2 ≤ 3 / 4 := by nlinarith [hr.1]
  have hL_ge : (1 / 4 : ℝ) ≤ -Real.log (1 - r ^ 2) := by
    have hlog34 : Real.log (3 / 4 : ℝ) ≤ -1 / 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    linarith [Real.log_le_log h1r2_pos h1r2_le]
  have hL_pos : 0 < -Real.log (1 - r ^ 2) := by linarith
  have hb0_le : ‖b 0‖ ≤ 1 := by
    rw [DiskBlochSpace.norm_eq_norm_zero_add_seminorm] at hnorm
    linarith [b.seminorm_nonneg]
  have hsem : b.seminorm ≤ 1 := by
    rw [DiskBlochSpace.norm_eq_norm_zero_add_seminorm] at hnorm
    linarith [norm_nonneg (b 0)]
  have ha_ub : 2 * a ≤ a₀ := by linarith [ha.2, min_le_left (a₀ / 2) (1 / 8)]
  have ha_eighth : a ≤ 1 / 8 := ha.2.trans (min_le_right _ _)
  have hsub : sphere (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := sphere_subset_ball hr.2
  have hc_int₁ : CircleIntegrable
      (fun z ↦ Real.exp (a * ‖b z‖ ^ 2 / (-Real.log (1 - r ^ 2)))) 0 r := by
    refine ContinuousOn.circleIntegrable hr0.le ?_
    exact Real.continuous_exp.comp_continuousOn <|
      ((((b.differentiableOn.mono hsub).continuousOn.norm.pow 2).const_mul a).div_const _)
  have hc_int₂ : CircleIntegrable
      (fun z ↦ Real.exp 1 *
        Real.exp ((2 * a) * ‖b z - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2)))) 0 r := by
    refine ContinuousOn.circleIntegrable hr0.le ?_
    exact (Real.continuous_exp.comp_continuousOn <|
      (((((b.differentiableOn.mono hsub).continuousOn.sub
        continuousOn_const).norm.pow 2).const_mul (2 * a)).div_const _)).const_mul (Real.exp 1)
  have hpt : ∀ z ∈ sphere (0 : ℂ) |r|,
      Real.exp (a * ‖b z‖ ^ 2 / (-Real.log (1 - r ^ 2))) ≤
        Real.exp 1 * Real.exp ((2 * a) * ‖b z - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2))) := by
    intro z _
    have htri : ‖b z‖ ≤ ‖b z - b 0‖ + ‖b 0‖ := by
      simpa [sub_add_cancel] using norm_add_le (b z - b 0) (b 0)
    have hsq_bd : ‖b z‖ ^ 2 ≤ 2 * ‖b z - b 0‖ ^ 2 + 2 := by
      have hb0_sq : ‖b 0‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (b 0), hb0_le]
      nlinarith [sq_nonneg (‖b z - b 0‖ - ‖b 0‖), norm_nonneg (b z), norm_nonneg (b z - b 0),
        norm_nonneg (b 0), htri, hb0_sq]
    have hconst_le : a * 2 / (-Real.log (1 - r ^ 2)) ≤ 1 := by
      rw [div_le_one hL_pos]; linarith
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    calc a * ‖b z‖ ^ 2 / (-Real.log (1 - r ^ 2))
        ≤ a * (2 * ‖b z - b 0‖ ^ 2 + 2) / (-Real.log (1 - r ^ 2)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_bd ha.1.le) hL_pos.le
      _ = a * 2 / (-Real.log (1 - r ^ 2)) +
          (2 * a) * ‖b z - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2)) := by ring
      _ ≤ 1 + (2 * a) * ‖b z - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2)) := by linarith
  calc Real.circleAverage
        (fun z ↦ Real.exp (a * ‖b z‖ ^ 2 / (-Real.log (1 - r ^ 2)))) 0 r
      ≤ Real.circleAverage (fun z ↦ Real.exp 1 *
          Real.exp ((2 * a) * ‖b z - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2)))) 0 r :=
        Real.circleAverage_mono hc_int₁ hc_int₂ hpt
    _ = Real.exp 1 * Real.circleAverage
          (fun z ↦ Real.exp ((2 * a) * ‖b z - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2)))) 0 r := by
        simpa [smul_eq_mul] using Real.circleAverage_fun_smul (c := (0 : ℂ)) (R := r)
          (a := Real.exp 1)
          (f := fun z ↦ Real.exp ((2 * a) * ‖b z - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2))))
    _ ≤ Real.exp 1 * C :=
        mul_le_mul_of_nonneg_left
          (hbd b hsem ⟨hr0, hr.2⟩ ⟨mul_pos two_pos ha.1, ha_ub⟩) (Real.exp_pos 1).le

end AzumaAndExpSquare

/-! ### Non-Vacuity & Non-Tautology Witnesses -/

section Witnesses

/-- The dyadic random walk on `[0, 1)` (`\label{ex:kahane}`), whose step increments are `±1`
according to binary digits, providing a canonical `IsDyadicMartingale` that fails
`IsBlochMartingale`. -/
noncomputable def dyadicRandomWalk : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k => dyadicRandomWalk n (k / 2) + if k % 2 = 0 then -1 else 1

/-- Definitional base case `dyadicRandomWalk 0 k = 0`. -/
@[simp, grind =] lemma dyadicRandomWalk_zero (k : ℕ) : dyadicRandomWalk 0 k = 0 := rfl

/-- Definitional step recursion for `Complex.dyadicRandomWalk`. -/
lemma dyadicRandomWalk_succ_def (n k : ℕ) :
    dyadicRandomWalk (n + 1) k =
      dyadicRandomWalk n (k / 2) + if k % 2 = 0 then -1 else 1 := rfl

@[simp, grind =] lemma dyadicRandomWalk_succ_even (n k : ℕ) :
    dyadicRandomWalk (n + 1) (2 * k) = dyadicRandomWalk n k - 1 := by
  rw [dyadicRandomWalk_succ_def, Nat.mul_div_right _ two_pos, Nat.mul_mod_right]
  simp only [↓reduceIte]; ring

@[simp, grind =] lemma dyadicRandomWalk_succ_odd (n k : ℕ) :
    dyadicRandomWalk (n + 1) (2 * k + 1) = dyadicRandomWalk n k + 1 := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  rw [dyadicRandomWalk_succ_def, hdiv, hmod]
  simp only [one_ne_zero, ↓reduceIte]

/-- `dyadicRandomWalk` is a dyadic martingale on `[0, 1)`. -/
theorem isDyadicMartingale_dyadicRandomWalk : IsDyadicMartingale dyadicRandomWalk :=
  fun n k _ ↦ by
    rw [dyadicRandomWalk_succ_even, dyadicRandomWalk_succ_odd, smul_eq_mul]; ring

private lemma dyadicRandomWalk_mid_left :
    ∀ m : ℕ, dyadicRandomWalk (m + 1) (2 ^ m - 1) = (m : ℝ) - 1
  | 0 => by rw [dyadicRandomWalk_succ_def]; norm_num
  | m + 1 => by
    have hidx : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]; omega
    rw [hidx, dyadicRandomWalk_succ_odd, dyadicRandomWalk_mid_left m]; push_cast; ring

private lemma dyadicRandomWalk_mid_right :
    ∀ m : ℕ, dyadicRandomWalk (m + 1) (2 ^ m) = 1 - (m : ℝ)
  | 0 => by rw [dyadicRandomWalk_succ_def]; norm_num
  | m + 1 => by
    rw [show 2 ^ (m + 1) = 2 * 2 ^ m by ring, dyadicRandomWalk_succ_even,
      dyadicRandomWalk_mid_right m]; push_cast; ring

/-- `dyadicRandomWalk` is NOT a Bloch martingale: its jump across `1 / 2` grows linearly with
generation `n` (`|S_{n}([1/2, 1/2 + 2^{-n})) - S_{n}([1/2 - 2^{-n}, 1/2))| = |2n - 4|`). -/
theorem not_isBlochMartingale_dyadicRandomWalk : ¬ IsBlochMartingale dyadicRandomWalk := by
  rintro ⟨_, C, hC, hadj⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((C + 2) / 2)
  have hk_lt : 2 ^ m - 1 < 2 ^ (m + 1) := by
    have : 2 ^ m < 2 ^ (m + 1) := by rw [pow_succ]; linarith [Nat.two_pow_pos m]
    omega
  have hstep := hadj (m + 1) (2 ^ m - 1) hk_lt
  have hnext : (2 ^ m - 1 + 1) % 2 ^ (m + 1) = 2 ^ m := by
    rw [Nat.sub_add_cancel Nat.one_le_two_pow,
      Nat.mod_eq_of_lt (by rw [pow_succ]; linarith [Nat.two_pow_pos m])]
  rw [hnext, dyadicRandomWalk_mid_right m, dyadicRandomWalk_mid_left m] at hstep
  have hm_ge1 : (1 : ℝ) ≤ m := by
    have : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by intro h0; subst h0; simp at this)
  have habs : |(1 - (m : ℝ)) - ((m : ℝ) - 1)| = 2 * (m : ℝ) - 2 := by
    rw [show (1 - (m : ℝ)) - ((m : ℝ) - 1) = -(2 * (m : ℝ) - 2) by ring, abs_neg,
      abs_of_nonneg (by linarith)]
  linarith

/-- Non-constant positive witness: the coordinate Bloch function `DiskBlochSpace.monomial 1`
generates a non-constant Bloch martingale (vanishing at `(0, 0)` and equal to `2 / π` at
`(2, 0)`). -/
theorem exists_nonconst_isBlochMartingale :
    ∃ S : ℕ → ℕ → ℝ, IsBlochMartingale S ∧ S 0 0 ≠ S 2 0 := by
  refine ⟨fun n k ↦ (blochDyadicAvg (DiskBlochSpace.monomial 1) n k).re,
    isBlochMartingale_re_blochDyadicAvg _, ?_⟩
  have h0 : blochDyadicAvg (DiskBlochSpace.monomial 1) 0 0 = 0 := by
    rw [blochDyadicAvg_zero, DiskBlochSpace.monomial_apply_of_mem 1 (mem_ball_self one_pos),
      pow_one]
  have _ : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  have ht := tendsto_blochDyadicAvg (DiskBlochSpace.monomial 1) (n := 2) (k := 0) (by norm_num)
  have hlim : Tendsto (fun r : ℝ ↦
      ((2 : ℝ) ^ (2 : ℕ) : ℂ) *
        ∫ θ in ((0 : ℕ) : ℝ) / (2 : ℝ) ^ (2 : ℕ)..(((0 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 : ℕ)),
          DiskBlochSpace.monomial 1 ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ)))
      (𝓝[<] (1 : ℝ)) (𝓝 ((2 / Real.pi : ℝ) + (2 / Real.pi : ℝ) * Complex.I)) := by
    have hc : Continuous fun r : ℝ ↦
        (4 : ℂ) * ((r : ℂ) * ((Complex.I - 1) / (2 * Real.pi * Complex.I))) := by fun_prop
    have hval : (4 : ℂ) * (((1 : ℝ) : ℂ) * ((Complex.I - 1) / (2 * Real.pi * Complex.I))) =
        (2 / Real.pi : ℝ) + (2 / Real.pi : ℝ) * Complex.I := by
      have hc_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [Complex.ofReal_one, one_mul, mul_div_assoc', div_eq_iff hc_ne]
      have hcalc : (((2 / Real.pi : ℝ) : ℂ) + ((2 / Real.pi : ℝ) : ℂ) * Complex.I) *
          (2 * (Real.pi : ℂ) * Complex.I) =
          (((2 / Real.pi * (2 * Real.pi) : ℝ) : ℂ) * (Complex.I - 1)) := by
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      have h4pi : (2 / Real.pi * (2 * Real.pi) : ℝ) = 4 := by field_simp [Real.pi_ne_zero]; ring
      rw [hcalc, h4pi]; push_cast; rfl
    have hc1 : Tendsto (fun r : ℝ ↦
        (4 : ℂ) * ((r : ℂ) * ((Complex.I - 1) / (2 * Real.pi * Complex.I))))
        (𝓝[<] (1 : ℝ)) (𝓝 ((2 / Real.pi : ℝ) + (2 / Real.pi : ℝ) * Complex.I)) := by
      rw [← hval]; exact (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine hc1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hint_eq : (∫ θ in ((0 : ℕ) : ℝ) / (2 : ℝ) ^ (2 : ℕ)..
          (((0 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 : ℕ)),
          DiskBlochSpace.monomial 1 ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ))) =
        (r : ℂ) * ∫ θ in (0 : ℝ)..(1 / 4 : ℝ), unitCircleTurn θ := by
      rw [show ((0 : ℕ) : ℝ) / (2 : ℝ) ^ (2 : ℕ) = 0 by norm_num,
        show (((0 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 : ℕ)) = 1 / 4 by norm_num,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hmem : (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ) ∈ ball (0 : ℂ) 1 := by
        simpa [unitCircleTurn] using r_mul_unitCircleTurn_mem_ball hr0.le hr1 θ
      rw [DiskBlochSpace.monomial_apply_of_mem 1 hmem, pow_one, unitCircleTurn]
    have hftc : ∫ θ in (0 : ℝ)..(1 / 4 : ℝ), unitCircleTurn θ =
        (Complex.I - 1) / (2 * Real.pi * Complex.I) := by
      have hc_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hd : ∀ θ ∈ uIcc (0 : ℝ) (1 / 4),
          HasDerivAt (fun t : ℝ ↦ unitCircleTurn t / (2 * Real.pi * Complex.I))
            (unitCircleTurn θ) θ := fun θ _ ↦ by
        refine ((hasDerivAt_unitCircleTurn θ).div_const _).congr_deriv ?_
        field_simp [hc_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (continuous_unitCircleTurn.intervalIntegrable _ _), ← sub_div]
      congr 1
      have h0' : unitCircleTurn 0 = 1 := by simp [unitCircleTurn]
      have h14 : unitCircleTurn (1 / 4) = Complex.I := by
        rw [unitCircleTurn, show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 4 : ℝ) : ℂ) =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
        simp
      rw [h14, h0']
    rw [hint_eq, hftc]; norm_num
  have h20 := tendsto_nhds_unique ht hlim
  dsimp only; rw [h0, h20]
  have hne : (0 : ℝ) ≠ 2 / Real.pi := (div_pos two_pos Real.pi_pos).ne
  simpa using hne

end Witnesses

end Complex
