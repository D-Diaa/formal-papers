module

public import PaperLib.NumberTheory.ShortIntervalDispersion.Defs

import PaperLib.NumberTheory.ShortIntervalDispersion.DivisorPowerMoments
import PaperLib.NumberTheory.ShortIntervalDispersion.ShortIntervalFourier
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Dyadic Rational-Shell Weighted Kernel Sums

Establishes the arithmetic-progression divisor moments and the dyadic denominator-shell oscillatory
kernel sum inequality underlying the super-window Type I dispersion bound:

- `CircleMethod.sum_Icc_dvd_norm_div_sq_le`: harmonic square bound
  $\left(\sum_{n \le M,\, v \mid n} \|g(n)\| / n\right)^2 \le C_5^2 v^{-3/2} (1 + \log M)^{10}$ for
  $d_5$-bounded $g$.
- `CircleMethod.sum_Ico_dvd_zeta_pow_sq_le`: dyadic progression moment
  $\sum_{v \in [W, 2W)} \sum_{n \in [V, 2V),\, v \mid n} d_5(n)^2 \le 4 V (1 + \log(4V))^{50}$.
- `CircleMethod.inv_mul_le_abs_rat_sub_div`: cross-multiplication rational separation
  $|(\xi : \mathbb{R}) - u / v| \ge (\xi.\mathrm{den} \cdot v)^{-1}$ for $\xi \neq u / v$.
- `CircleMethod.dyadic_rat_shell_weighted_sum_le`: bounds
  $(N + 4 W^2) \sum_{\xi \in S} \|\mathcal{K}(\xi)\|^2 \mu(\xi.\mathrm{den})$ across any finite set
  $S \subseteq \mathbb{Q} \setminus \{a / q\}$ with denominators in $[W, 2W)$ by combining
  off-nearest harmonic summation and injective floor-bucket nearest-numerator summation.

## Main declarations

- `CircleMethod.sum_Icc_dvd_norm_div_sq_le`, `CircleMethod.sum_Ico_dvd_zeta_pow_sq_le`
- `CircleMethod.inv_mul_le_abs_rat_sub_div`
- `CircleMethod.dyadic_rat_shell_weighted_sum_le`
-/

public section

namespace CircleMethod

open Complex Finset MeasureTheory Real
open scoped ArithmeticFunction.zeta

/-! ### 1. Arithmetic-progression divisor moments and rational separation -/

private lemma log_le_twenty_log_aux {N X : ℝ} (hN : 2 < N) (hX1 : 1 ≤ X) (hXN : X ≤ 16 * N) :
    1 + Real.log X ≤ 20 * Real.log N := by
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogN : Real.log 2 < Real.log N := Real.log_lt_log zero_lt_two hN
  have hlogX : Real.log X ≤ 4 * Real.log 2 + Real.log N := by
    calc Real.log X
        ≤ Real.log (16 * N) := Real.log_le_log (by positivity) hXN
      _ = Real.log ((2 : ℝ) ^ 4 * N) := by norm_num
      _ = Real.log ((2 : ℝ) ^ 4) + Real.log N := Real.log_mul (by positivity) (by positivity)
      _ = 4 * Real.log 2 + Real.log N := by rw [Real.log_pow]; push_cast; rfl
  linarith

private lemma sum_Icc_inv_le_one_add_log (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ ≤ 1 + Real.log M := by
  have heq : (∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹) = (harmonic M : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [heq]
  exact harmonic_le_one_add_log M

/-- Harmonic square bound along multiples of $v \ge 1$ up to $M \ge 1$ under $d_5(n) \le C_5
n^{1/4}$:
$$\left(\sum_{\substack{1 \le n \le M \\ v \mid n}} \frac{\|g(n)\|}{n}\right)^2
  \le C_5^2\,v^{-3/2}\,(1 + \log M)^{10}.$$ -/
theorem sum_Icc_dvd_norm_div_sq_le {g : ℕ → ℂ} {C₅ : ℝ} (hC₅ : 0 < C₅)
    (hC₅_bd : ∀ n : ℕ, 1 ≤ n →
      (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ≤ C₅ * (n : ℝ) ^ (1 / 4 : ℝ))
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ))
    {M v : ℕ} (hM : 1 ≤ M) (hv : 1 ≤ v) :
    (∑ n ∈ (Finset.Icc 1 M).filter (fun n ↦ v ∣ n), ‖g n‖ / (n : ℝ)) ^ 2 ≤
      C₅ ^ 2 * (v : ℝ) ^ (-3 / 2 : ℝ) * (1 + Real.log M) ^ 10 := by
  by_cases hvM : v ≤ M
  · have hQ1 : 1 ≤ M / v := Nat.div_pos hvM hv
    have hbij : (∑ n ∈ (Finset.Icc 1 M).filter (fun n ↦ v ∣ n), ‖g n‖ / (n : ℝ)) =
        ∑ d ∈ Finset.Icc 1 (M / v), ‖g (v * d)‖ / ((v * d : ℕ) : ℝ) := by
      refine (Finset.sum_nbij (fun d ↦ v * d) ?_ ?_ ?_ ?_).symm
      · intro d hd
        rw [Finset.mem_Icc] at hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hv hd.1,
          (Nat.le_div_iff_mul_le hv).mp hd.2 |>.trans_eq' (mul_comm _ _)⟩, dvd_mul_right v d⟩
      · intro d₁ _ d₂ _ h; dsimp at h; exact Nat.eq_of_mul_eq_mul_left hv h
      · intro n hn
        rw [Set.mem_image]
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hn) with ⟨hnI, hdvd⟩
        rw [Finset.mem_Icc] at hnI
        exact ⟨n / v, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd hnI.1 hdvd) hv, Nat.div_le_div_right hnI.2⟩),
          Nat.mul_div_cancel' hdvd⟩
      · intro _ _; rfl
    have hsum_le : (∑ d ∈ Finset.Icc 1 (M / v), ‖g (v * d)‖ / ((v * d : ℕ) : ℝ)) ≤
        C₅ * (v : ℝ) ^ (-3 / 4 : ℝ) * (1 + Real.log M) ^ 5 := by
      have hv_rpow : ((v : ℝ) ^ (1 / 4 : ℝ)) / (v : ℝ) = (v : ℝ) ^ (-3 / 4 : ℝ) := by
        have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
        rw [div_eq_mul_inv, ← Real.rpow_neg_one (v : ℝ), ← Real.rpow_add hv_pos]
        norm_num
      calc ∑ d ∈ Finset.Icc 1 (M / v), ‖g (v * d)‖ / ((v * d : ℕ) : ℝ)
          ≤ ∑ d ∈ Finset.Icc 1 (M / v),
              C₅ * (v : ℝ) ^ (-3 / 4 : ℝ) * ((((ζ : ArithmeticFunction ℕ) ^ 5) d : ℝ) / d) := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            rw [Finset.mem_Icc] at hd
            have hvd1 : 1 ≤ v * d := Nat.mul_pos hv hd.1
            have hg_vd : ‖g (v * d)‖ ≤
                (C₅ * (v : ℝ) ^ (1 / 4 : ℝ)) * (((ζ : ArithmeticFunction ℕ) ^ 5) d : ℝ) := by
              calc ‖g (v * d)‖ ≤ (((ζ : ArithmeticFunction ℕ) ^ 5) (v * d) : ℝ) := hg _ hvd1
                _ ≤ (((ζ : ArithmeticFunction ℕ) ^ 5) v : ℝ) *
                      (((ζ : ArithmeticFunction ℕ) ^ 5) d : ℝ) := by
                    exact_mod_cast zeta_pow_mul_le 5 v d
                _ ≤ (C₅ * (v : ℝ) ^ (1 / 4 : ℝ)) * (((ζ : ArithmeticFunction ℕ) ^ 5) d : ℝ) :=
                    mul_le_mul_of_nonneg_right (hC₅_bd v hv) (Nat.cast_nonneg _)
            calc ‖g (v * d)‖ / ((v * d : ℕ) : ℝ)
                ≤ ((C₅ * (v : ℝ) ^ (1 / 4 : ℝ)) * (((ζ : ArithmeticFunction ℕ) ^ 5) d : ℝ)) /
                    ((v : ℝ) * (d : ℝ)) := by
                  rw [Nat.cast_mul]
                  exact div_le_div_of_nonneg_right hg_vd (by positivity)
              _ = C₅ * (((v : ℝ) ^ (1 / 4 : ℝ)) / (v : ℝ)) *
                    ((((ζ : ArithmeticFunction ℕ) ^ 5) d : ℝ) / d) := by ring
              _ = C₅ * (v : ℝ) ^ (-3 / 4 : ℝ) *
                    ((((ζ : ArithmeticFunction ℕ) ^ 5) d : ℝ) / d) := by rw [hv_rpow]
        _ = C₅ * (v : ℝ) ^ (-3 / 4 : ℝ) *
              ∑ d ∈ Finset.Icc 1 (M / v), (((ζ : ArithmeticFunction ℕ) ^ 5) d : ℝ) / d :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C₅ * (v : ℝ) ^ (-3 / 4 : ℝ) * (1 + Real.log M) ^ 5 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (sum_Icc_zeta_pow_div_le 5 hQ1).trans (pow_le_pow_left₀ ?_ ?_ 5)
            · linarith [Real.log_nonneg (Nat.one_le_cast.mpr hQ1)]
            · linarith [Real.log_le_log (by positivity)
                (show ((M / v : ℕ) : ℝ) ≤ M by exact_mod_cast Nat.div_le_self M v)]
    rw [hbij]
    have hnn : 0 ≤ ∑ d ∈ Finset.Icc 1 (M / v), ‖g (v * d)‖ / ((v * d : ℕ) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    calc (∑ d ∈ Finset.Icc 1 (M / v), ‖g (v * d)‖ / ((v * d : ℕ) : ℝ)) ^ 2
        ≤ (C₅ * (v : ℝ) ^ (-3 / 4 : ℝ) * (1 + Real.log M) ^ 5) ^ 2 :=
          pow_le_pow_left₀ hnn hsum_le 2
      _ = C₅ ^ 2 * ((v : ℝ) ^ (-3 / 4 : ℝ)) ^ (2 : ℕ) * (1 + Real.log M) ^ 10 := by ring
      _ = C₅ ^ 2 * (v : ℝ) ^ (-3 / 2 : ℝ) * (1 + Real.log M) ^ 10 := by
          rw [← Real.rpow_natCast ((v : ℝ) ^ (-3 / 4 : ℝ)) 2,
            ← Real.rpow_mul (Nat.cast_nonneg v)]
          norm_num
  · have hemp : (Finset.Icc 1 M).filter (fun n ↦ v ∣ n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn hdvd
      rw [Finset.mem_Icc] at hn
      exact absurd ((Nat.le_of_dvd hn.1 hdvd).trans hn.2) hvM
    rw [hemp, Finset.sum_empty, zero_pow two_ne_zero]
    have hlogM : 0 ≤ Real.log M := Real.log_nonneg (Nat.one_le_cast.mpr hM)
    positivity

/-- Dyadic divisor-progression second moment bound ($1 \le V$, $1 \le W < 2 V$):
$$\sum_{v \in [W, 2W)} \sum_{\substack{n \in [V, 2V) \\ v \mid n}} d_5(n)^2
  \le 4 V (1 + \log(4V))^{50}.$$ -/
theorem sum_Ico_dvd_zeta_pow_sq_le {V W : ℕ} (hV : 1 ≤ V) (hW : 1 ≤ W) (hWV : W < 2 * V) :
    ∑ v ∈ Finset.Ico W (2 * W),
      ∑ n ∈ (Finset.Ico V (2 * V)).filter (fun n ↦ v ∣ n),
        (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2 ≤
      4 * (V : ℝ) * (1 + Real.log (4 * (V : ℝ))) ^ 50 := by
  set D_max : ℕ := (2 * V) / W
  have hD_pos : 1 ≤ D_max := Nat.div_pos hWV.le hW
  have hlog4V_nn : 0 ≤ 1 + Real.log (4 * (V : ℝ)) := by
    have h4V1 : (1 : ℝ) ≤ 4 * (V : ℝ) := by
      have : (1 : ℝ) ≤ (V : ℝ) := Nat.one_le_cast.mpr hV
      linarith
    linarith [Real.log_nonneg h4V1]
  have hinner : ∀ v ∈ Finset.Ico W (2 * W),
      (∑ n ∈ (Finset.Ico V (2 * V)).filter (fun n ↦ v ∣ n),
        (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2) ≤
      (((ζ : ArithmeticFunction ℕ) ^ 5) v : ℝ) ^ 2 *
        ∑ d ∈ Finset.Icc 1 D_max, (((ζ : ArithmeticFunction ℕ) ^ 5) d : ℝ) ^ 2 := by
    intro v hv
    rw [Finset.mem_Ico] at hv
    have hv1 : 1 ≤ v := hW.trans hv.1
    let S_v := (Finset.Ico V (2 * V)).filter (fun n ↦ v ∣ n)
    have hsub : S_v.image (fun n ↦ n / v) ⊆ Finset.Icc 1 D_max := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨n, hn, rfl⟩
      rcases Finset.mem_filter.mp hn with ⟨hnI, hdvd⟩
      rw [Finset.mem_Ico] at hnI
      have hn1 : 1 ≤ n := hV.trans hnI.1
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hv1,
        (Nat.div_le_div_right hnI.2.le).trans (Nat.div_le_div_left hv.1 hW)⟩
    have hinj : Set.InjOn (fun n ↦ n / v) S_v := by
      intro n₁ hn₁ n₂ hn₂ heq
      dsimp at heq
      have hd₁ := (Finset.mem_filter.mp hn₁).2
      have hd₂ := (Finset.mem_filter.mp hn₂).2
      rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, heq]
    calc ∑ n ∈ S_v, (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2
        ≤ ∑ n ∈ S_v, (((ζ : ArithmeticFunction ℕ) ^ 5) v : ℝ) ^ 2 *
            (((ζ : ArithmeticFunction ℕ) ^ 5) (n / v) : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hdvd := (Finset.mem_filter.mp hn).2
          have hmul : (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ≤
              (((ζ : ArithmeticFunction ℕ) ^ 5) v : ℝ) *
                (((ζ : ArithmeticFunction ℕ) ^ 5) (n / v) : ℝ) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
            exact_mod_cast zeta_pow_mul_le 5 v (n / v)
          exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hmul 2).trans_eq (by ring)
      _ = (((ζ : ArithmeticFunction ℕ) ^ 5) v : ℝ) ^ 2 *
            ∑ n ∈ S_v, (((ζ : ArithmeticFunction ℕ) ^ 5) (n / v) : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = (((ζ : ArithmeticFunction ℕ) ^ 5) v : ℝ) ^ 2 *
            ∑ d ∈ S_v.image (fun n ↦ n / v), (((ζ : ArithmeticFunction ℕ) ^ 5) d : ℝ) ^ 2 := by
          rw [Finset.sum_image
            (f := fun d : ℕ ↦ (((ζ : ArithmeticFunction ℕ) ^ 5) d : ℝ) ^ 2) hinj]
      _ ≤ (((ζ : ArithmeticFunction ℕ) ^ 5) v : ℝ) ^ 2 *
            ∑ d ∈ Finset.Icc 1 D_max, (((ζ : ArithmeticFunction ℕ) ^ 5) d : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _) (sq_nonneg _)
  have hW_sum : ∑ v ∈ Finset.Ico W (2 * W), (((ζ : ArithmeticFunction ℕ) ^ 5) v : ℝ) ^ 2 ≤
      ((2 * W : ℕ) : ℝ) * (1 + Real.log (4 * (V : ℝ))) ^ 25 := by
    have hsubW : Finset.Ico W (2 * W) ⊆ Finset.Icc 1 (2 * W) := fun v hv ↦ by
      rw [Finset.mem_Ico] at hv; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h2W1 : 1 ≤ 2 * W := by omega
    calc ∑ v ∈ Finset.Ico W (2 * W), (((ζ : ArithmeticFunction ℕ) ^ 5) v : ℝ) ^ 2
        ≤ ∑ v ∈ Finset.Icc 1 (2 * W), (((ζ : ArithmeticFunction ℕ) ^ 5) v : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubW fun _ _ _ ↦ sq_nonneg _
      _ ≤ ((2 * W : ℕ) : ℝ) * (1 + Real.log (2 * W : ℕ)) ^ 25 := sum_Icc_zeta_pow_sq_le 5 h2W1
      _ ≤ ((2 * W : ℕ) : ℝ) * (1 + Real.log (4 * (V : ℝ))) ^ 25 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 25) (Nat.cast_nonneg _)
          · linarith [Real.log_nonneg (Nat.one_le_cast.mpr h2W1)]
          · have hle4 : ((2 * W : ℕ) : ℝ) ≤ 4 * (V : ℝ) := by
              have : 2 * W ≤ 4 * V := by omega
              exact_mod_cast this
            linarith [Real.log_le_log (by positivity) hle4]
  have hD_sum : ∑ d ∈ Finset.Icc 1 D_max, (((ζ : ArithmeticFunction ℕ) ^ 5) d : ℝ) ^ 2 ≤
      (D_max : ℝ) * (1 + Real.log (4 * (V : ℝ))) ^ 25 := by
    calc ∑ d ∈ Finset.Icc 1 D_max, (((ζ : ArithmeticFunction ℕ) ^ 5) d : ℝ) ^ 2
        ≤ (D_max : ℝ) * (1 + Real.log D_max) ^ 25 := sum_Icc_zeta_pow_sq_le 5 hD_pos
      _ ≤ (D_max : ℝ) * (1 + Real.log (4 * (V : ℝ))) ^ 25 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 25) (Nat.cast_nonneg _)
          · linarith [Real.log_nonneg (Nat.one_le_cast.mpr hD_pos)]
          · have hle4 : (D_max : ℝ) ≤ 4 * (V : ℝ) := by
              have : D_max ≤ 4 * V := (Nat.div_le_self _ _).trans (by omega)
              exact_mod_cast this
            linarith [Real.log_le_log (by positivity) hle4]
  have hWD : ((2 * W : ℕ) : ℝ) * (D_max : ℝ) ≤ 4 * (V : ℝ) := by
    have hmul : W * D_max ≤ 2 * V := Nat.mul_div_le (2 * V) W
    have h2 : (2 * W) * D_max ≤ 4 * V := by linarith
    exact_mod_cast h2
  calc ∑ v ∈ Finset.Ico W (2 * W),
          ∑ n ∈ (Finset.Ico V (2 * V)).filter (fun n ↦ v ∣ n),
            (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2
      ≤ ∑ v ∈ Finset.Ico W (2 * W),
          ((((ζ : ArithmeticFunction ℕ) ^ 5) v : ℝ) ^ 2 *
            ∑ d ∈ Finset.Icc 1 D_max, (((ζ : ArithmeticFunction ℕ) ^ 5) d : ℝ) ^ 2) :=
        Finset.sum_le_sum hinner
    _ = (∑ v ∈ Finset.Ico W (2 * W), (((ζ : ArithmeticFunction ℕ) ^ 5) v : ℝ) ^ 2) *
          ∑ d ∈ Finset.Icc 1 D_max, (((ζ : ArithmeticFunction ℕ) ^ 5) d : ℝ) ^ 2 :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (((2 * W : ℕ) : ℝ) * (1 + Real.log (4 * (V : ℝ))) ^ 25) *
          ((D_max : ℝ) * (1 + Real.log (4 * (V : ℝ))) ^ 25) :=
        mul_le_mul hW_sum hD_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hlog4V_nn 25))
    _ = (((2 * W : ℕ) : ℝ) * (D_max : ℝ)) * (1 + Real.log (4 * (V : ℝ))) ^ 50 := by ring
    _ ≤ 4 * (V : ℝ) * (1 + Real.log (4 * (V : ℝ))) ^ 50 :=
        mul_le_mul_of_nonneg_right hWD (pow_nonneg hlog4V_nn 50)

/-- Cross-multiplication rational separation: for any $\xi \in \mathbb{Q}$, $u \in \mathbb{Z}$, and
$v \ge 1$ with $\xi \neq (u : \mathbb{Q}) / v$,
$$\frac{1}{\xi.\mathrm{den} \cdot v} \le \left|(\xi : \mathbb{R}) - \frac{u}{v}\right|.$$ -/
theorem inv_mul_le_abs_rat_sub_div {ξ : ℚ} {u : ℤ} {v : ℕ} (hv : 1 ≤ v)
    (hne : ξ ≠ (u : ℚ) / (v : ℚ)) :
    (1 : ℝ) / ((ξ.den : ℝ) * (v : ℝ)) ≤ |(ξ : ℝ) - (u : ℝ) / (v : ℝ)| := by
  have hd_pos : (0 : ℝ) < ξ.den := Nat.cast_pos.mpr ξ.den_pos
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hcross_ne : ξ.num * (v : ℤ) - u * (ξ.den : ℤ) ≠ 0 := by
    intro h0
    apply hne
    rw [← Rat.num_div_den ξ, div_eq_div_iff (Nat.cast_ne_zero.mpr ξ.den_ne_zero)
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv))]
    have hZ : ξ.num * (v : ℤ) = u * (ξ.den : ℤ) := by omega
    exact_mod_cast hZ
  rw [Rat.cast_def ξ,
    show (ξ.num : ℝ) / (ξ.den : ℝ) - (u : ℝ) / (v : ℝ) =
      ((ξ.num * (v : ℤ) - u * (ξ.den : ℤ) : ℤ) : ℝ) / ((ξ.den : ℝ) * (v : ℝ)) by
        push_cast; field_simp [hd_pos.ne', hv_pos.ne'],
    abs_div, abs_of_pos (mul_pos hd_pos hv_pos)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hcross_ne)
    (mul_pos hd_pos hv_pos).le

/-! ### 2. Off-nearest and nearest numerator kernel sums on a dyadic denominator shell -/

private noncomputable def mikMaj (Δ N U : ℝ) (q : ℕ) : ℝ :=
  Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) +
    Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3

private lemma mikMaj_pos {Δ N U : ℝ} {q : ℕ} (hq1 : 1 ≤ q) (hΔ1 : 1 < Δ) (hN0 : 0 ≤ N) :
    0 < mikMaj Δ N U q := by
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
  have hΔ_pos : 0 < Δ := zero_lt_one.trans hΔ1
  dsimp [mikMaj]
  positivity

private lemma dyadic_shell_off_nearest_le {α Δ N U L : ℝ} {V W K q : ℕ} {S : Finset ℚ}
    {μ : ℕ → ℝ} (hq1 : 1 ≤ q) (hΔ1 : 1 < Δ) (hΔN : Δ < N / 2)
    (hV1 : 1 ≤ V) (hV_NU : (V : ℝ) ≤ 5 * N / (2 * U))
    (hW1 : 1 ≤ W) (hWV : W < 2 * V) (hL1 : 1 ≤ L)
    (hK_log : 1 + Real.log K ≤ L) (hlog4V : 1 + Real.log (4 * (V : ℝ)) ≤ L)
    (hS_den : ∀ ξ ∈ S, W ≤ ξ.den ∧ ξ.den < 2 * W)
    (hS_num : ∀ ξ ∈ S, (ξ.num - round ((ξ.den : ℝ) * α)).natAbs ≤ K)
    (hμ_nn : ∀ v : ℕ, 0 ≤ μ v)
    (hμ_loc : ∀ v : ℕ, 1 ≤ v →
      μ v ≤ 2 / ((v : ℝ) * (V : ℝ)) *
        ∑ n ∈ (Finset.Ico V (2 * V)).filter (fun n ↦ v ∣ n),
          (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2) :
    (N + 4 * (W : ℝ) ^ 2) *
      (∑ ξ ∈ S.filter (fun ξ ↦ ξ.num ≠ round ((ξ.den : ℝ) * α)),
        ‖∫ w in (0 : ℝ)..Δ, stdExp ((α - (ξ : ℝ)) * w)‖ ^ 2 * μ ξ.den) ≤
      4096 * L ^ 51 * mikMaj Δ N U q := by
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
  have hΔ_pos : 0 < Δ := zero_lt_one.trans hΔ1
  have hN2 : 2 < N := by linarith
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  let ker : ℝ → ℂ := fun β ↦ ∫ w in (0 : ℝ)..Δ, stdExp ((α - β) * w)
  let Q_off := S.filter (fun ξ ↦ ξ.num ≠ round ((ξ.den : ℝ) * α))
  have hdvd_50 : ∑ v ∈ Finset.Ico W (2 * W),
      ∑ n ∈ (Finset.Ico V (2 * V)).filter (fun n ↦ v ∣ n),
        (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2 ≤ 4 * (V : ℝ) * L ^ 50 := by
    refine (sum_Ico_dvd_zeta_pow_sq_le hV1 hW1 hWV).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hlog4V 50) (by positivity)
    have : (1 : ℝ) ≤ 4 * (V : ℝ) := by have : (1 : ℝ) ≤ V := Nat.one_le_cast.mpr hV1; linarith
    linarith [Real.log_nonneg this]
  have hmaps_off : ∀ ξ ∈ Q_off, ξ.den ∈ Finset.Ico W (2 * W) := fun ξ hξ ↦
    Finset.mem_Ico.mpr (hS_den ξ (Finset.mem_filter.mp hξ).1)
  have hfiber_v : ∀ v ∈ Finset.Ico W (2 * W),
      (∑ ξ ∈ Q_off.filter (fun ξ ↦ ξ.den = v), ‖ker (ξ : ℝ)‖ ^ 2) ≤
        4 * Δ * (v : ℝ) * L := by
    intro v hvI
    have hv1 : 1 ≤ v := hW1.trans (Finset.mem_Ico.mp hvI).1
    set u0 : ℤ := round ((v : ℝ) * α)
    let F_v := Q_off.filter (fun ξ ↦ ξ.den = v)
    let F_gt := F_v.filter (fun ξ ↦ u0 < ξ.num)
    let F_lt := F_v.filter (fun ξ ↦ ¬ u0 < ξ.num)
    have hker_ξ : ∀ ξ ∈ F_v, ‖ker (ξ : ℝ)‖ ^ 2 ≤
        2 * Δ * (v : ℝ) * (((ξ.num - u0).natAbs : ℝ))⁻¹ := by
      intro ξ hξF
      rcases Finset.mem_filter.mp hξF with ⟨hξ_off, hden_v⟩
      have hne_u0 : ξ.num ≠ u0 := by
        have h := (Finset.mem_filter.mp hξ_off).2; rwa [hden_v] at h
      set k : ℕ := (ξ.num - u0).natAbs
      have hk1 : 1 ≤ k := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne_u0)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv1
      have hdist : (k : ℝ) / (2 * (v : ℝ)) ≤ |α - (ξ : ℝ)| := by
        have hround : |(v : ℝ) * α - (u0 : ℝ)| ≤ 1 / 2 := abs_sub_round _
        have hkR : |(ξ.num : ℝ) - (u0 : ℝ)| = (k : ℝ) := by
          have hcast : ((ξ.num - u0 : ℤ) : ℝ) = (ξ.num : ℝ) - (u0 : ℝ) := by push_cast; rfl
          rw [← hcast]
          rcases Int.natAbs_eq (ξ.num - u0) with heq | heq
          · rw [heq, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
          · rw [heq, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
        have hvα : (k : ℝ) / 2 ≤ |(v : ℝ) * α - (ξ.num : ℝ)| := by
          have htri := abs_sub_abs_le_abs_sub ((ξ.num : ℝ) - (u0 : ℝ))
            ((v : ℝ) * α - (u0 : ℝ))
          rw [show ((ξ.num : ℝ) - u0) - ((v : ℝ) * α - u0) =
              (ξ.num : ℝ) - (v : ℝ) * α by ring,
            abs_sub_comm (ξ.num : ℝ) ((v : ℝ) * α), hkR] at htri
          have hk1R : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
          linarith
        rw [Rat.cast_def ξ, hden_v,
          show α - (ξ.num : ℝ) / (v : ℝ) = ((v : ℝ) * α - (ξ.num : ℝ)) / (v : ℝ) by
            field_simp [hv_pos.ne'],
          abs_div, abs_of_pos hv_pos, ← div_div]
        exact div_le_div_of_nonneg_right hvα hv_pos.le
      have hmin := norm_integral_stdExp_le_min hΔ_pos.le (by positivity) hdist
      rw [inv_div] at hmin
      calc ‖ker (ξ : ℝ)‖ ^ 2
          ≤ (min Δ (2 * (v : ℝ) / (k : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmin 2
        _ = min Δ (2 * (v : ℝ) / (k : ℝ)) * min Δ (2 * (v : ℝ) / (k : ℝ)) := sq _
        _ ≤ Δ * (2 * (v : ℝ) / (k : ℝ)) :=
            mul_le_mul (min_le_left _ _) (min_le_right _ _)
              (le_min hΔ_pos.le (by positivity)) hΔ_pos.le
        _ = 2 * Δ * (v : ℝ) * (k : ℝ)⁻¹ := by ring
    have hsub_k : ∀ ξ ∈ F_v, (ξ.num - u0).natAbs ∈ Finset.Icc 1 K := by
      intro ξ hξF
      rcases Finset.mem_filter.mp hξF with ⟨hξ_off, hden_v⟩
      have hhi := hS_num ξ (Finset.mem_filter.mp hξ_off).1
      rw [hden_v] at hhi
      have hne_u0 : ξ.num ≠ u0 := by
        have h := (Finset.mem_filter.mp hξ_off).2; rwa [hden_v] at h
      exact Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr (sub_ne_zero.mpr hne_u0), hhi⟩
    have hinj_gt : Set.InjOn (fun ξ : ℚ ↦ (ξ.num - u0).natAbs) F_gt := by
      intro ξ₁ h₁ ξ₂ h₂ heq
      dsimp at heq
      have hgt₁ := (Finset.mem_filter.mp h₁).2
      have hgt₂ := (Finset.mem_filter.mp h₂).2
      have hd₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
      have hd₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
      have hnum : ξ₁.num = ξ₂.num := by omega
      rw [← Rat.num_div_den ξ₁, ← Rat.num_div_den ξ₂, hnum, hd₁, hd₂]
    have hinj_lt : Set.InjOn (fun ξ : ℚ ↦ (ξ.num - u0).natAbs) F_lt := by
      intro ξ₁ h₁ ξ₂ h₂ heq
      dsimp at heq
      have hlt₁ := (Finset.mem_filter.mp h₁).2
      have hlt₂ := (Finset.mem_filter.mp h₂).2
      have hd₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
      have hd₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
      have hnum : ξ₁.num = ξ₂.num := by omega
      rw [← Rat.num_div_den ξ₁, ← Rat.num_div_den ξ₂, hnum, hd₁, hd₂]
    have hharm : ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ ≤ L :=
      (sum_Icc_inv_le_one_add_log K).trans hK_log
    have hhalf_gt : (∑ ξ ∈ F_gt, (2 * Δ * (v : ℝ)) * (((ξ.num - u0).natAbs : ℝ))⁻¹) ≤
        2 * Δ * (v : ℝ) * L := by
      rw [← Finset.mul_sum, ← Finset.sum_image (f := fun k : ℕ ↦ (k : ℝ)⁻¹) hinj_gt]
      refine mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity).trans hharm)
        (by positivity)
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨ξ, hξ, rfl⟩
      exact hsub_k ξ (Finset.mem_filter.mp hξ).1
    have hhalf_lt : (∑ ξ ∈ F_lt, (2 * Δ * (v : ℝ)) * (((ξ.num - u0).natAbs : ℝ))⁻¹) ≤
        2 * Δ * (v : ℝ) * L := by
      rw [← Finset.mul_sum, ← Finset.sum_image (f := fun k : ℕ ↦ (k : ℝ)⁻¹) hinj_lt]
      refine mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity).trans hharm)
        (by positivity)
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨ξ, hξ, rfl⟩
      exact hsub_k ξ (Finset.mem_filter.mp hξ).1
    calc ∑ ξ ∈ F_v, ‖ker (ξ : ℝ)‖ ^ 2
        ≤ ∑ ξ ∈ F_v, (2 * Δ * (v : ℝ)) * (((ξ.num - u0).natAbs : ℝ))⁻¹ :=
          Finset.sum_le_sum fun ξ hξ ↦ (hker_ξ ξ hξ).trans_eq (by ring)
      _ = (∑ ξ ∈ F_gt, (2 * Δ * (v : ℝ)) * (((ξ.num - u0).natAbs : ℝ))⁻¹) +
            (∑ ξ ∈ F_lt, (2 * Δ * (v : ℝ)) * (((ξ.num - u0).natAbs : ℝ))⁻¹) :=
          (Finset.sum_filter_add_sum_filter_not F_v (fun ξ ↦ u0 < ξ.num) _).symm
      _ ≤ 4 * Δ * (v : ℝ) * L := by linarith
  have hsum_off : (∑ ξ ∈ Q_off, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den) ≤ 32 * Δ * L ^ 51 := by
    calc ∑ ξ ∈ Q_off, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den
        = ∑ v ∈ Finset.Ico W (2 * W),
            (∑ ξ ∈ Q_off.filter (fun ξ ↦ ξ.den = v), ‖ker (ξ : ℝ)‖ ^ 2) * μ v := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps_off]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun ξ hξ ↦ by rw [(Finset.mem_filter.mp hξ).2]
      _ ≤ ∑ v ∈ Finset.Ico W (2 * W),
            (4 * Δ * (v : ℝ) * L) * ((2 / ((v : ℝ) * (V : ℝ))) *
              ∑ n ∈ (Finset.Ico V (2 * V)).filter (fun n ↦ v ∣ n),
                (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun v hvI ↦ ?_
          rw [Finset.mem_Ico] at hvI
          exact mul_le_mul (hfiber_v v (Finset.mem_Ico.mpr hvI))
            (hμ_loc v (hW1.trans hvI.1))
            (hμ_nn v) (by positivity)
      _ = (8 * Δ * L / (V : ℝ)) * ∑ v ∈ Finset.Ico W (2 * W),
            ∑ n ∈ (Finset.Ico V (2 * V)).filter (fun n ↦ v ∣ n),
              (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hvI ↦ ?_
          have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
            (Nat.ne_of_gt (hW1.trans (Finset.mem_Ico.mp hvI).1))
          have hV0 : (V : ℝ) ≠ 0 := by positivity
          field_simp [hv0, hV0]; ring
      _ ≤ (8 * Δ * L / (V : ℝ)) * (4 * (V : ℝ) * L ^ 50) :=
          mul_le_mul_of_nonneg_left hdvd_50 (by positivity)
      _ = 32 * Δ * L ^ 51 := by
          have hV0 : (V : ℝ) ≠ 0 := by positivity
          field_simp [hV0]; ring
  have hNW_Mik : (N + 4 * (W : ℝ) ^ 2) * (32 * Δ) ≤ 4096 * mikMaj Δ N U q := by
    have hΔN_le : Δ * N ≤ mikMaj Δ N U q := by
      have hqΔ1 : 1 ≤ ((q : ℝ) * Δ) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by nlinarith) (by positivity)
      have h1 : Δ * N ≤ Δ * N * ((q : ℝ) * Δ) ^ (1 / 2 : ℝ) :=
        le_mul_of_one_le_right (by positivity) hqΔ1
      dsimp [mikMaj]
      linarith [show 0 ≤ Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ)) + Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3 by
        positivity]
    have hΔW2_le : Δ * (W : ℝ) ^ 2 ≤ 25 * mikMaj Δ N U q := by
      have hWV_R : (W : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast hWV.le
      have hW_NU : (W : ℝ) ≤ 5 * (N / U) := by
        calc (W : ℝ) ≤ 2 * (5 * N / (2 * U)) := by linarith
          _ = 5 * (N / U) := by ring
      have hW_sq : (W : ℝ) ^ 2 ≤ 25 * (N / U) ^ 2 := by
        calc (W : ℝ) ^ 2 ≤ (5 * (N / U)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg W) hW_NU 2
          _ = 25 * (N / U) ^ 2 := by ring
      have hΔ_sq : Δ ≤ Δ ^ 2 := by nlinarith
      calc Δ * (W : ℝ) ^ 2
          ≤ Δ * (25 * (N / U) ^ 2) := mul_le_mul_of_nonneg_left hW_sq hΔ_pos.le
        _ ≤ Δ ^ 2 * (25 * (N / U) ^ 2) := mul_le_mul_of_nonneg_right hΔ_sq (by positivity)
        _ = 25 * (Δ ^ 2 * (N / U) ^ 2) := by ring
        _ ≤ 25 * mikMaj Δ N U q := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            dsimp [mikMaj]
            linarith [show 0 ≤ Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) +
              Δ ^ 3 by positivity]
    have hexpand : (N + 4 * (W : ℝ) ^ 2) * (32 * Δ) =
        32 * (Δ * N) + 128 * (Δ * (W : ℝ) ^ 2) := by ring
    rw [hexpand]
    have hMik0 := (mikMaj_pos (U := U) hq1 hΔ1 (by linarith : (0 : ℝ) ≤ N)).le
    linarith
  calc (N + 4 * (W : ℝ) ^ 2) * (∑ ξ ∈ Q_off, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den)
      ≤ (N + 4 * (W : ℝ) ^ 2) * (32 * Δ * L ^ 51) :=
        mul_le_mul_of_nonneg_left hsum_off (by positivity)
    _ = ((N + 4 * (W : ℝ) ^ 2) * (32 * Δ)) * L ^ 51 := by ring
    _ ≤ (4096 * mikMaj Δ N U q) * L ^ 51 := mul_le_mul_of_nonneg_right hNW_Mik (by positivity)
    _ = 4096 * L ^ 51 * mikMaj Δ N U q := by ring

private lemma nearest_B0_term_le {C₅ α Δ N U L : ℝ} {a : ℤ} {q : ℕ} {μ : ℕ → ℝ} {ξ : ℚ}
    (hC₅ : 0 < C₅) (hq1 : 1 ≤ q) (hα : |α - (a : ℝ) / q| ≤ ((q : ℝ) ^ 2)⁻¹)
    (hΔ1 : 1 < Δ) (hN0 : 0 ≤ N) (hL_pos : 0 < L)
    (hne_ξ₀ : ξ ≠ (a : ℚ) / (q : ℚ))
    (hμ_nn : ∀ v : ℕ, 0 ≤ μ v)
    (hμ_glob : ∀ v : ℕ, 1 ≤ v → μ v ≤ C₅ ^ 2 * (v : ℝ) ^ (-3 / 2 : ℝ) * L ^ 10) :
    N * (‖∫ w in (0 : ℝ)..Δ, stdExp ((α - (ξ : ℝ)) * w)‖ ^ 2 * μ ξ.den) ≤
      4 * C₅ ^ 2 * L ^ 10 * mikMaj Δ N U q := by
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
  have hΔ_pos : 0 < Δ := zero_lt_one.trans hΔ1
  let ker : ℝ → ℂ := fun β ↦ ∫ w in (0 : ℝ)..Δ, stdExp ((α - β) * w)
  set v := ξ.den
  have hv1 : 1 ≤ v := ξ.den_pos
  have hvR_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv1
  have hμv := hμ_glob v hv1
  by_cases h2vq : 2 * v ≤ q
  · have hv_le : 2 * (v : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2vq
    have hrat_sep := inv_mul_le_abs_rat_sub_div hq1 hne_ξ₀
    have hα_sep : (1 : ℝ) / (2 * (v : ℝ) * (q : ℝ)) ≤ |α - (ξ : ℝ)| := by
      have hα_ub : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (v : ℝ) * (q : ℝ)) := by
        refine hα.trans ?_
        rw [← one_div]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have htri := abs_sub_abs_le_abs_sub ((ξ : ℝ) - (a : ℝ) / q) (α - (a : ℝ) / q)
      rw [show ((ξ : ℝ) - (a : ℝ) / q) - (α - (a : ℝ) / q) = (ξ : ℝ) - α by ring,
        abs_sub_comm (ξ : ℝ) α] at htri
      have hhalf : 1 / ((v : ℝ) * q) - 1 / (2 * (v : ℝ) * q) =
          1 / (2 * (v : ℝ) * q) := by field_simp; ring
      linarith
    have hmin := norm_integral_stdExp_le_min hΔ_pos.le (by positivity) hα_sep
    rw [one_div, inv_inv] at hmin
    have hker_rpow : ‖ker (ξ : ℝ)‖ ^ 2 ≤
        2 * Δ ^ (3 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) * (v : ℝ) ^ (1 / 2 : ℝ) := by
      set K0 := min Δ (2 * (v : ℝ) * (q : ℝ))
      have hK0 : 0 ≤ K0 := le_min hΔ_pos.le (by positivity)
      have hK_sq : K0 ^ 2 = K0 ^ (3 / 2 : ℝ) * K0 ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add_of_nonneg hK0 (by positivity) (by positivity)]
        norm_num
      have hK1 : K0 ^ (3 / 2 : ℝ) ≤ Δ ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hK0 (min_le_left _ _) (by positivity)
      have hK2 : K0 ^ (1 / 2 : ℝ) ≤
          2 * (v : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by
        calc K0 ^ (1 / 2 : ℝ)
            ≤ (2 * (v : ℝ) * (q : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow hK0 (min_le_right _ _) (by positivity)
          _ = (2 : ℝ) ^ (1 / 2 : ℝ) *
                ((v : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by
              rw [mul_assoc, Real.mul_rpow zero_le_two (by positivity),
                Real.mul_rpow (by positivity) (by positivity)]
          _ ≤ 2 * (v : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by
              have h2sqrt : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
                calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
                  _ = 2 := Real.rpow_one 2
              exact (mul_le_mul_of_nonneg_right h2sqrt (by positivity)).trans_eq (by ring)
      calc ‖ker (ξ : ℝ)‖ ^ 2 ≤ K0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmin 2
        _ = K0 ^ (3 / 2 : ℝ) * K0 ^ (1 / 2 : ℝ) := hK_sq
        _ ≤ Δ ^ (3 / 2 : ℝ) * (2 * (v : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul hK1 hK2 (by positivity) (by positivity)
        _ = 2 * Δ ^ (3 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) * (v : ℝ) ^ (1 / 2 : ℝ) := by ring
    have hv_cancel : (v : ℝ) ^ (1 / 2 : ℝ) * (v : ℝ) ^ (-3 / 2 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hvR_pos]
      norm_num
      rw [Real.rpow_neg_one]
      exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hv1 : (1 : ℝ) ≤ v)
    have hΔq_split : Δ ^ (3 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) =
        Δ * ((q : ℝ) * Δ) ^ (1 / 2 : ℝ) := by
      have h32 : Δ ^ (3 / 2 : ℝ) = Δ * Δ ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hΔ_pos,
          Real.rpow_one]
      rw [h32, Real.mul_rpow (by positivity) hΔ_pos.le]
      ring
    have hMik_part : Δ * N * ((q : ℝ) * Δ) ^ (1 / 2 : ℝ) ≤ mikMaj Δ N U q := by
      dsimp [mikMaj]
      linarith [show 0 ≤ Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ)) +
        Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3 by positivity]
    calc N * (‖ker (ξ : ℝ)‖ ^ 2 * μ v)
        ≤ N * ((2 * Δ ^ (3 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) * (v : ℝ) ^ (1 / 2 : ℝ)) *
            (C₅ ^ 2 * (v : ℝ) ^ (-3 / 2 : ℝ) * L ^ 10)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hker_rpow hμv (hμ_nn v) (by positivity)) hN0
      _ = 2 * C₅ ^ 2 * L ^ 10 * (N * (Δ ^ (3 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ))) *
            ((v : ℝ) ^ (1 / 2 : ℝ) * (v : ℝ) ^ (-3 / 2 : ℝ)) := by ring
      _ ≤ 2 * C₅ ^ 2 * L ^ 10 * (Δ * N * ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) * 1 := by
          rw [hΔq_split, show N * (Δ * ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) =
            Δ * N * ((q : ℝ) * Δ) ^ (1 / 2 : ℝ) by ring]
          exact mul_le_mul_of_nonneg_left hv_cancel (by positivity)
      _ = 2 * C₅ ^ 2 * L ^ 10 * (Δ * N * ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) := mul_one _
      _ ≤ 2 * C₅ ^ 2 * L ^ 10 * mikMaj Δ N U q :=
          mul_le_mul_of_nonneg_left hMik_part (by positivity)
      _ ≤ 4 * C₅ ^ 2 * L ^ 10 * mikMaj Δ N U q := by
          have hMik0 := (mikMaj_pos (U := U) hq1 hΔ1 hN0).le
          exact mul_le_mul_of_nonneg_right (by nlinarith [pow_nonneg hL_pos.le 10]) hMik0
  · have hv_gt : (q : ℝ) / 2 ≤ (v : ℝ) := by
      have : q < 2 * v := not_le.mp h2vq
      have hR : (q : ℝ) ≤ 2 * (v : ℝ) := by exact_mod_cast this.le
      linarith
    have hv_rpow : (v : ℝ) ^ (-3 / 2 : ℝ) ≤ 4 * (q : ℝ) ^ (-1 / 2 : ℝ) := by
      have h1 : (v : ℝ) ^ (-3 / 2 : ℝ) ≤ ((q : ℝ) / 2) ^ (-3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hv_gt (by norm_num)
      have h2 : ((q : ℝ) / 2) ^ (-3 / 2 : ℝ) =
          (2 : ℝ) ^ (3 / 2 : ℝ) * (q : ℝ) ^ (-3 / 2 : ℝ) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul zero_le_two]
        norm_num; ring
      have h2_le4 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
        calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
          _ = 4 := by norm_num
      have hq_le : (q : ℝ) ^ (-3 / 2 : ℝ) ≤ (q : ℝ) ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hqR (by norm_num)
      rw [h2] at h1
      exact h1.trans (mul_le_mul h2_le4 hq_le (by positivity) (by positivity))
    calc N * (‖ker (ξ : ℝ)‖ ^ 2 * μ v)
        ≤ N * (Δ ^ 2 * (C₅ ^ 2 * (4 * (q : ℝ) ^ (-1 / 2 : ℝ)) * L ^ 10)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul
            (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_stdExp_le hΔ_pos.le _) 2)
            (hμv.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hv_rpow (sq_nonneg C₅)) (by positivity)))
            (hμ_nn v) (by positivity)) hN0
      _ = 4 * C₅ ^ 2 * L ^ 10 * (Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ))) := by ring
      _ ≤ 4 * C₅ ^ 2 * L ^ 10 * mikMaj Δ N U q := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp [mikMaj]
          linarith [show 0 ≤ Δ * N * ((q : ℝ) * Δ) ^ (1 / 2 : ℝ) +
            Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3 by positivity]

private lemma nearest_small_W_le {C₅ α Δ N U L : ℝ} {a : ℤ} {q W : ℕ} {Q_near : Finset ℚ}
    {μ : ℕ → ℝ} (hC₅ : 0 < C₅) (hq1 : 1 ≤ q) (hα : |α - (a : ℝ) / q| ≤ ((q : ℝ) ^ 2)⁻¹)
    (hΔ1 : 1 < Δ) (hN0 : 0 ≤ N) (hW1 : 1 ≤ W) (hW_le_qΔ : (W : ℝ) ≤ (q : ℝ) * Δ)
    (hL1 : 1 ≤ L) (hlog2W1 : 1 + Real.log (2 * W + 1 : ℕ) ≤ L)
    (hnear_major : ∀ ξ ∈ Q_near, ξ ≠ (a : ℚ) / (q : ℚ))
    (hnear_den : ∀ ξ ∈ Q_near, W ≤ ξ.den ∧ ξ.den < 2 * W)
    (hnear_round : ∀ ξ ∈ Q_near, ξ.num = round ((ξ.den : ℝ) * α))
    (hμ_nn : ∀ v : ℕ, 0 ≤ μ v)
    (hμ_glob : ∀ v : ℕ, 1 ≤ v → μ v ≤ C₅ ^ 2 * (v : ℝ) ^ (-3 / 2 : ℝ) * L ^ 10) :
    N * (∑ ξ ∈ Q_near, ‖∫ w in (0 : ℝ)..Δ, stdExp ((α - (ξ : ℝ)) * w)‖ ^ 2 * μ ξ.den) ≤
      16 * C₅ ^ 2 * L ^ 11 * mikMaj Δ N U q := by
  classical
  have hΔ_pos : 0 < Δ := zero_lt_one.trans hΔ1
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have h4W2_pos : (0 : ℝ) < 4 * (W : ℝ) ^ 2 := by positivity
  let ker : ℝ → ℂ := fun β ↦ ∫ w in (0 : ℝ)..Δ, stdExp ((α - β) * w)
  have hsep_strict : ∀ ξ₁ ∈ Q_near, ∀ ξ₂ ∈ Q_near, ξ₁ ≠ ξ₂ →
      (4 * (W : ℝ) ^ 2)⁻¹ < |(ξ₁ : ℝ) - (ξ₂ : ℝ)| := by
    intro ξ₁ h₁ ξ₂ h₂ hne
    have hd₁_lt : (ξ₁.den : ℝ) < 2 * (W : ℝ) := by exact_mod_cast (hnear_den ξ₁ h₁).2
    have hd₂_lt : (ξ₂.den : ℝ) < 2 * (W : ℝ) := by exact_mod_cast (hnear_den ξ₂ h₂).2
    have hprod_lt : (ξ₁.den : ℝ) * (ξ₂.den : ℝ) < 4 * (W : ℝ) ^ 2 := by
      calc (ξ₁.den : ℝ) * (ξ₂.den : ℝ)
          < (2 * (W : ℝ)) * (2 * (W : ℝ)) :=
            mul_lt_mul'' hd₁_lt hd₂_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = 4 * (W : ℝ) ^ 2 := by ring
    have hne_div : ξ₁ ≠ (ξ₂.num : ℚ) / (ξ₂.den : ℚ) := by rwa [Rat.num_div_den]
    have hinv := inv_mul_le_abs_rat_sub_div ξ₂.den_pos hne_div
    rw [← Rat.cast_def ξ₂, one_div] at hinv
    have hpos_prod : 0 < (ξ₁.den : ℝ) * (ξ₂.den : ℝ) :=
      mul_pos (Nat.cast_pos.mpr ξ₁.den_pos) (Nat.cast_pos.mpr ξ₂.den_pos)
    exact (inv_strictAnti₀ hpos_prod hprod_lt).trans_le hinv
  let b_idx : ℚ → ℤ := fun ξ ↦ ⌊((ξ : ℝ) - α) * (4 * (W : ℝ) ^ 2)⌋
  have hinj_b : Set.InjOn b_idx Q_near := by
    intro ξ₁ h₁ ξ₂ h₂ hb_eq
    by_contra hne
    have hgt1 : 1 < |((ξ₁ : ℝ) - α) * (4 * (W : ℝ) ^ 2) -
        ((ξ₂ : ℝ) - α) * (4 * (W : ℝ) ^ 2)| := by
      have hsep := hsep_strict ξ₁ h₁ ξ₂ h₂ hne
      rw [show ((ξ₁ : ℝ) - α) * (4 * (W : ℝ) ^ 2) -
          ((ξ₂ : ℝ) - α) * (4 * (W : ℝ) ^ 2) =
          ((ξ₁ : ℝ) - (ξ₂ : ℝ)) * (4 * (W : ℝ) ^ 2) by ring,
        abs_mul, abs_of_pos h4W2_pos]
      have hmul := mul_lt_mul_of_pos_right hsep h4W2_pos
      rwa [inv_mul_cancel₀ h4W2_pos.ne'] at hmul
    dsimp [b_idx] at hb_eq
    have h1_lo := Int.floor_le (((ξ₁ : ℝ) - α) * (4 * (W : ℝ) ^ 2))
    have h1_hi := Int.lt_floor_add_one (((ξ₁ : ℝ) - α) * (4 * (W : ℝ) ^ 2))
    have h2_lo := Int.floor_le (((ξ₂ : ℝ) - α) * (4 * (W : ℝ) ^ 2))
    have h2_hi := Int.lt_floor_add_one (((ξ₂ : ℝ) - α) * (4 * (W : ℝ) ^ 2))
    rw [hb_eq] at h1_lo h1_hi
    have habs_lt : |((ξ₁ : ℝ) - α) * (4 * (W : ℝ) ^ 2) -
        ((ξ₂ : ℝ) - α) * (4 * (W : ℝ) ^ 2)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  let B_0 : Finset ℚ := Q_near.filter (fun ξ ↦ b_idx ξ = -1 ∨ b_idx ξ = 0)
  let B_pos : Finset ℚ := Q_near.filter (fun ξ ↦ 0 < b_idx ξ)
  let B_neg : Finset ℚ := Q_near.filter (fun ξ ↦ b_idx ξ < -1)
  have hnear_tri : (∑ ξ ∈ Q_near, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den) =
      (∑ ξ ∈ B_0, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den) +
      (∑ ξ ∈ B_pos, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den) +
      (∑ ξ ∈ B_neg, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Q_near
      (fun ξ ↦ b_idx ξ = -1 ∨ b_idx ξ = 0)
      (fun ξ ↦ ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den)).symm
    rw [h1, add_assoc]; congr 1
    have h2 := (Finset.sum_filter_add_sum_filter_not
      (Q_near.filter (fun ξ ↦ ¬ (b_idx ξ = -1 ∨ b_idx ξ = 0)))
      (fun ξ ↦ 0 < b_idx ξ)
      (fun ξ ↦ ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den)).symm
    rw [h2]
    have hset1 : (Q_near.filter (fun ξ ↦ ¬ (b_idx ξ = -1 ∨ b_idx ξ = 0))).filter
        (fun ξ ↦ 0 < b_idx ξ) = B_pos := by
      ext ξ; dsimp only [B_pos]; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by omega⟩, h.2⟩⟩
    have hset2 : (Q_near.filter (fun ξ ↦ ¬ (b_idx ξ = -1 ∨ b_idx ξ = 0))).filter
        (fun ξ ↦ ¬ 0 < b_idx ξ) = B_neg := by
      ext ξ; dsimp only [B_neg]; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, by omega⟩, fun h ↦ ⟨⟨h.1, by omega⟩, by omega⟩⟩
    rw [hset1, hset2]
  have hB0_card : #(B_0) ≤ 2 := by
    have hinj0 : Set.InjOn b_idx B_0 := hinj_b.mono (Finset.filter_subset _ _)
    have hsub0 : B_0.image b_idx ⊆ ({-1, 0} : Finset ℤ) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨ξ, hξ, rfl⟩
      rcases (Finset.mem_filter.mp hξ).2 with h | h <;> simp [h]
    calc #(B_0) = #(B_0.image b_idx) := (Finset.card_image_of_injOn hinj0).symm
      _ ≤ #({-1, 0} : Finset ℤ) := Finset.card_le_card hsub0
      _ ≤ 2 := by decide
  have hB0_sum : N * (∑ ξ ∈ B_0, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den) ≤
      8 * C₅ ^ 2 * L ^ 11 * mikMaj Δ N U q := by
    have hL10_11 : L ^ 10 ≤ L ^ 11 := pow_le_pow_right₀ hL1 (by omega)
    have hMik0 := (mikMaj_pos (U := U) hq1 hΔ1 hN0).le
    calc N * (∑ ξ ∈ B_0, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den)
        = ∑ ξ ∈ B_0, N * (‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den) := Finset.mul_sum _ _ _
      _ ≤ ∑ _ξ ∈ B_0, (4 * C₅ ^ 2 * L ^ 10 * mikMaj Δ N U q) :=
          Finset.sum_le_sum fun ξ hξ0 ↦ nearest_B0_term_le (U := U) hC₅ hq1 hα hΔ1 hN0 hL_pos
            (hnear_major ξ (Finset.mem_filter.mp hξ0).1) hμ_nn hμ_glob
      _ = (#(B_0) : ℝ) * (4 * C₅ ^ 2 * L ^ 10 * mikMaj Δ N U q) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (4 * C₅ ^ 2 * L ^ 10 * mikMaj Δ N U q) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hB0_card) (by positivity)
      _ = 8 * C₅ ^ 2 * L ^ 10 * mikMaj Δ N U q := by ring
      _ ≤ 8 * C₅ ^ 2 * L ^ 11 * mikMaj Δ N U q :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL10_11 (by positivity)) hMik0
  have hharm2W1 : ∑ m ∈ Finset.Icc 1 (2 * W + 1), (m : ℝ)⁻¹ ≤ L :=
    (sum_Icc_inv_le_one_add_log (2 * W + 1)).trans hlog2W1
  have hb_bound_near : ∀ ξ ∈ Q_near, |((ξ : ℝ) - α) * (4 * (W : ℝ) ^ 2)| ≤ 2 * (W : ℝ) := by
    intro ξ hξ_near
    have hnum_r := hnear_round ξ hξ_near
    have hv_ge : (W : ℝ) ≤ (ξ.den : ℝ) := by exact_mod_cast (hnear_den ξ hξ_near).1
    have hv_pos : (0 : ℝ) < ξ.den := Nat.cast_pos.mpr ξ.den_pos
    have hround : |(ξ.den : ℝ) * α - (ξ.num : ℝ)| ≤ 1 / 2 := by
      rw [hnum_r]; exact abs_sub_round _
    have hdist : |(ξ : ℝ) - α| ≤ 1 / (2 * (W : ℝ)) := by
      rw [Rat.cast_def ξ,
        show (ξ.num : ℝ) / (ξ.den : ℝ) - α =
          ((ξ.num : ℝ) - (ξ.den : ℝ) * α) / (ξ.den : ℝ) by field_simp [hv_pos.ne'],
        abs_div, abs_of_pos hv_pos, abs_sub_comm]
      calc |(ξ.den : ℝ) * α - (ξ.num : ℝ)| / (ξ.den : ℝ)
          ≤ (1 / 2) / (ξ.den : ℝ) := div_le_div_of_nonneg_right hround hv_pos.le
        _ ≤ (1 / 2) / (W : ℝ) := div_le_div_of_nonneg_left (by positivity)
            (by positivity) hv_ge
        _ = 1 / (2 * (W : ℝ)) := by ring
    rw [abs_mul, abs_of_pos h4W2_pos]
    calc |(ξ : ℝ) - α| * (4 * (W : ℝ) ^ 2)
        ≤ (1 / (2 * (W : ℝ))) * (4 * (W : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hdist h4W2_pos.le
      _ = 2 * (W : ℝ) := by
          have hW0 : (W : ℝ) ≠ 0 := by positivity
          field_simp [hW0]; ring
  have hB_ext_half : ∀ (S₀ : Finset ℚ) (idx : ℚ → ℕ),
      S₀ ⊆ Q_near → Set.InjOn idx S₀ →
      (∀ ξ ∈ S₀, idx ξ ∈ Finset.Icc 1 (2 * W + 1) ∧
        (idx ξ : ℝ) / (4 * (W : ℝ) ^ 2) ≤ |α - (ξ : ℝ)|) →
      N * (∑ ξ ∈ S₀, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den) ≤ 4 * C₅ ^ 2 * L ^ 11 * mikMaj Δ N U q := by
    intro S₀ idx hS_sub hinj_idx hS_spec
    have hW_rpow : (W : ℝ) ^ (2 : ℝ) * (W : ℝ) ^ (-3 / 2 : ℝ) ≤
        ((q : ℝ) * Δ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr hW1)]
      norm_num
      exact Real.rpow_le_rpow (by positivity) hW_le_qΔ (by positivity)
    calc N * (∑ ξ ∈ S₀, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den)
        ≤ N * ∑ ξ ∈ S₀, (4 * Δ * (W : ℝ) ^ 2 * (idx ξ : ℝ)⁻¹) *
            (C₅ ^ 2 * (W : ℝ) ^ (-3 / 2 : ℝ) * L ^ 10) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ hξS ↦ ?_) hN0
          obtain ⟨hidxI, hsep_m⟩ := hS_spec ξ hξS
          have hm_pos : (0 : ℝ) < idx ξ := Nat.cast_pos.mpr (Finset.mem_Icc.mp hidxI).1
          have hmin := norm_integral_stdExp_le_min hΔ_pos.le (by positivity) hsep_m
          rw [inv_div] at hmin
          have hker_m : ‖ker (ξ : ℝ)‖ ^ 2 ≤ 4 * Δ * (W : ℝ) ^ 2 * (idx ξ : ℝ)⁻¹ := by
            calc ‖ker (ξ : ℝ)‖ ^ 2
                ≤ (min Δ (4 * (W : ℝ) ^ 2 / (idx ξ : ℝ))) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hmin 2
              _ = min Δ (4 * (W : ℝ) ^ 2 / (idx ξ : ℝ)) *
                    min Δ (4 * (W : ℝ) ^ 2 / (idx ξ : ℝ)) := sq _
              _ ≤ Δ * (4 * (W : ℝ) ^ 2 / (idx ξ : ℝ)) :=
                  mul_le_mul (min_le_left _ _) (min_le_right _ _)
                    (le_min hΔ_pos.le (by positivity)) hΔ_pos.le
              _ = 4 * Δ * (W : ℝ) ^ 2 * (idx ξ : ℝ)⁻¹ := by ring
          have hv_ge : W ≤ ξ.den := (hnear_den ξ (hS_sub hξS)).1
          have hμ_W : μ ξ.den ≤ C₅ ^ 2 * (W : ℝ) ^ (-3 / 2 : ℝ) * L ^ 10 :=
            (hμ_glob ξ.den ξ.den_pos).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hW1)
                  (Nat.cast_le.mpr hv_ge) (by norm_num))
                (sq_nonneg C₅)) (by positivity))
          exact mul_le_mul hker_m hμ_W (hμ_nn ξ.den) (by positivity)
      _ = 4 * C₅ ^ 2 * L ^ 10 * (Δ * N * ((W : ℝ) ^ (2 : ℝ) * (W : ℝ) ^ (-3 / 2 : ℝ))) *
            ∑ m ∈ S₀.image idx, (m : ℝ)⁻¹ := by
          rw [Real.rpow_two, Finset.sum_image (f := fun m : ℕ ↦ (m : ℝ)⁻¹) hinj_idx,
            Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ ↦ by ring
      _ ≤ 4 * C₅ ^ 2 * L ^ 10 * (Δ * N * ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) * L := by
          have hsub_img : S₀.image idx ⊆ Finset.Icc 1 (2 * W + 1) := by
            intro m hm
            rcases Finset.mem_image.mp hm with ⟨ξ, hξ, rfl⟩
            exact (hS_spec ξ hξ).1
          have hsum_img : ∑ m ∈ S₀.image idx, (m : ℝ)⁻¹ ≤ L :=
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ by positivity).trans
              hharm2W1
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hW_rpow (by positivity)) (by positivity))
            hsum_img (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ ≤ 4 * C₅ ^ 2 * L ^ 11 * mikMaj Δ N U q := by
          have hMik_sub : Δ * N * ((q : ℝ) * Δ) ^ (1 / 2 : ℝ) ≤ mikMaj Δ N U q := by
            dsimp [mikMaj]
            linarith [show 0 ≤ Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ)) +
              Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3 by positivity]
          have : 4 * C₅ ^ 2 * L ^ 10 * (Δ * N * ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) * L =
              4 * C₅ ^ 2 * L ^ 11 * (Δ * N * ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hMik_sub (by positivity)
  have hB_pos_bd : N * (∑ ξ ∈ B_pos, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den) ≤
      4 * C₅ ^ 2 * L ^ 11 * mikMaj Δ N U q := by
    refine hB_ext_half B_pos (fun ξ ↦ (b_idx ξ).toNat) (Finset.filter_subset _ _) ?_ ?_
    · intro ξ₁ h₁ ξ₂ h₂ heq
      dsimp at heq
      have hp₁ := (Finset.mem_filter.mp h₁).2
      have hp₂ := (Finset.mem_filter.mp h₂).2
      have hb_eq : b_idx ξ₁ = b_idx ξ₂ := by
        have e₁ := Int.toNat_of_nonneg hp₁.le
        have e₂ := Int.toNat_of_nonneg hp₂.le
        omega
      exact hinj_b (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hb_eq
    · intro ξ hξ
      rcases Finset.mem_filter.mp hξ with ⟨hξ_near, hb_pos⟩
      have hb_eq : (((b_idx ξ).toNat : ℕ) : ℤ) = b_idx ξ := Int.toNat_of_nonneg hb_pos.le
      have hb_le : (b_idx ξ : ℝ) ≤ ((ξ : ℝ) - α) * (4 * (W : ℝ) ^ 2) := Int.floor_le _
      have hub := (abs_le.mp (hb_bound_near ξ hξ_near)).2
      have hb_hi : (b_idx ξ).toNat ≤ 2 * W + 1 := by
        have hR : (((b_idx ξ).toNat : ℕ) : ℝ) < ((2 * W + 1 + 1 : ℕ) : ℝ) := by
          have : (((b_idx ξ).toNat : ℕ) : ℝ) = (b_idx ξ : ℝ) := by exact_mod_cast hb_eq
          push_cast; linarith
        have := Nat.cast_lt.mp hR; omega
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, hb_hi⟩, ?_⟩
      have hR_eq : (((b_idx ξ).toNat : ℕ) : ℝ) = (b_idx ξ : ℝ) := by exact_mod_cast hb_eq
      rw [hR_eq, div_le_iff₀ h4W2_pos]
      have hbR_pos : (0 : ℝ) < (b_idx ξ : ℝ) := by exact_mod_cast hb_pos
      have hprod_pos : 0 < ((ξ : ℝ) - α) * (4 * (W : ℝ) ^ 2) := hbR_pos.trans_le hb_le
      have hpos_x : 0 ≤ (ξ : ℝ) - α := (pos_iff_pos_of_mul_pos hprod_pos).mpr h4W2_pos |>.le
      rw [abs_sub_comm, abs_of_nonneg hpos_x]
      exact hb_le
  have hB_neg_bd : N * (∑ ξ ∈ B_neg, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den) ≤
      4 * C₅ ^ 2 * L ^ 11 * mikMaj Δ N U q := by
    refine hB_ext_half B_neg (fun ξ ↦ (-b_idx ξ - 1).toNat)
      (Finset.filter_subset _ _) ?_ ?_
    · intro ξ₁ h₁ ξ₂ h₂ heq
      dsimp at heq
      have hn₁ := (Finset.mem_filter.mp h₁).2
      have hn₂ := (Finset.mem_filter.mp h₂).2
      have hb_eq : b_idx ξ₁ = b_idx ξ₂ := by
        have e₁ := Int.toNat_of_nonneg (by omega : 0 ≤ -b_idx ξ₁ - 1)
        have e₂ := Int.toNat_of_nonneg (by omega : 0 ≤ -b_idx ξ₂ - 1)
        omega
      exact hinj_b (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hb_eq
    · intro ξ hξ
      rcases Finset.mem_filter.mp hξ with ⟨hξ_near, hb_lt⟩
      have hnn_z : 0 ≤ -b_idx ξ - 1 := by omega
      have hb_eq : (((-b_idx ξ - 1).toNat : ℕ) : ℤ) = -b_idx ξ - 1 :=
        Int.toNat_of_nonneg hnn_z
      have hb_gt : ((ξ : ℝ) - α) * (4 * (W : ℝ) ^ 2) < (b_idx ξ : ℝ) + 1 :=
        Int.lt_floor_add_one _
      have hlb := (abs_le.mp (hb_bound_near ξ hξ_near)).1
      have hb_hi : (-b_idx ξ - 1).toNat ≤ 2 * W + 1 := by
        have hR : (((-b_idx ξ - 1).toNat : ℕ) : ℝ) < ((2 * W + 1 + 1 : ℕ) : ℝ) := by
          have : (((-b_idx ξ - 1).toNat : ℕ) : ℝ) = -(b_idx ξ : ℝ) - 1 := by
            exact_mod_cast hb_eq
          push_cast; linarith
        have := Nat.cast_lt.mp hR; omega
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, hb_hi⟩, ?_⟩
      have hR_eq : (((-b_idx ξ - 1).toNat : ℕ) : ℝ) = -(b_idx ξ : ℝ) - 1 := by
        exact_mod_cast hb_eq
      rw [hR_eq, div_le_iff₀ h4W2_pos]
      have hb1_neg : (b_idx ξ : ℝ) + 1 ≤ -1 := by
        have hZ : b_idx ξ + 1 ≤ -1 := by omega
        exact_mod_cast hZ
      have hprod_pos : 0 < (α - (ξ : ℝ)) * (4 * (W : ℝ) ^ 2) := by linarith
      have hpos_x : 0 ≤ α - (ξ : ℝ) := (pos_iff_pos_of_mul_pos hprod_pos).mpr h4W2_pos |>.le
      rw [abs_of_nonneg hpos_x]
      linarith
  rw [hnear_tri, mul_add, mul_add]
  linarith

private lemma dyadic_shell_nearest_le {C₅ α Δ N U L : ℝ} {a : ℤ} {q V W : ℕ} {S : Finset ℚ}
    {μ : ℕ → ℝ} (hC₅ : 0 < C₅) (hq1 : 1 ≤ q)
    (hα : |α - (a : ℝ) / q| ≤ ((q : ℝ) ^ 2)⁻¹)
    (hqΔ : (q : ℝ) < Δ) (hΔN : Δ < N / 2)
    (hV1 : 1 ≤ V) (hV_NU : (V : ℝ) ≤ 5 * N / (2 * U))
    (hW1 : 1 ≤ W) (hWV : W < 2 * V) (hL1 : 1 ≤ L)
    (hlog4V : 1 + Real.log (4 * (V : ℝ)) ≤ L)
    (hlog2W1 : 1 + Real.log (2 * W + 1 : ℕ) ≤ L)
    (hS_ne_major : ∀ ξ ∈ S, ξ ≠ (a : ℚ) / (q : ℚ))
    (hS_den : ∀ ξ ∈ S, W ≤ ξ.den ∧ ξ.den < 2 * W)
    (hμ_nn : ∀ v : ℕ, 0 ≤ μ v)
    (hμ_glob : ∀ v : ℕ, 1 ≤ v → μ v ≤ C₅ ^ 2 * (v : ℝ) ^ (-3 / 2 : ℝ) * L ^ 10)
    (hμ_loc : ∀ v : ℕ, 1 ≤ v →
      μ v ≤ 2 / ((v : ℝ) * (V : ℝ)) *
        ∑ n ∈ (Finset.Ico V (2 * V)).filter (fun n ↦ v ∣ n),
          (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2) :
    (N + 4 * (W : ℝ) ^ 2) *
      (∑ ξ ∈ S.filter (fun ξ ↦ ξ.num = round ((ξ.den : ℝ) * α)),
        ‖∫ w in (0 : ℝ)..Δ, stdExp ((α - (ξ : ℝ)) * w)‖ ^ 2 * μ ξ.den) ≤
      256 * (1 + C₅ ^ 2) * L ^ 51 * mikMaj Δ N U q := by
  classical
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
  have hΔ1 : 1 < Δ := hqR.trans_lt hqΔ
  have hΔ_pos : 0 < Δ := zero_lt_one.trans hΔ1
  have hN0 : 0 ≤ N := by linarith
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have hMik_pos : 0 < mikMaj Δ N U q := mikMaj_pos hq1 hΔ1 hN0
  let ker : ℝ → ℂ := fun β ↦ ∫ w in (0 : ℝ)..Δ, stdExp ((α - β) * w)
  let Q_near := S.filter (fun ξ ↦ ξ.num = round ((ξ.den : ℝ) * α))
  have hΔ2V_le : Δ ^ 2 * (V : ℝ) ≤ 3 * mikMaj Δ N U q := by
    have h1 : Δ ^ 2 * (V : ℝ) ≤ (5 / 2 : ℝ) * (Δ ^ 2 * (N / U)) := by
      calc Δ ^ 2 * (V : ℝ) ≤ Δ ^ 2 * (5 * N / (2 * U)) :=
            mul_le_mul_of_nonneg_left hV_NU (by positivity)
        _ = (5 / 2 : ℝ) * (Δ ^ 2 * (N / U)) := by ring
    have h2 : Δ ^ 2 * (N / U) ≤ Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3 := by
      have hsq : N / U ≤ (N / U) ^ 2 + 1 := by nlinarith [sq_nonneg (N / U - 1 / 2)]
      have hΔ23 : Δ ^ 2 ≤ Δ ^ 3 := by
        rw [pow_three, sq]; exact le_mul_of_one_le_left (by positivity) hΔ1.le
      nlinarith
    have hnn_bc : 0 ≤ Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3 := by positivity
    calc Δ ^ 2 * (V : ℝ)
        ≤ (5 / 2 : ℝ) * (Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3) := by linarith
      _ ≤ 3 * (Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3) := by linarith
      _ ≤ 3 * mikMaj Δ N U q := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp [mikMaj]
          linarith [show 0 ≤ Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) by
            positivity]
  have hdvd_50 : ∑ v ∈ Finset.Ico W (2 * W),
      ∑ n ∈ (Finset.Ico V (2 * V)).filter (fun n ↦ v ∣ n),
        (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2 ≤ 4 * (V : ℝ) * L ^ 50 := by
    refine (sum_Ico_dvd_zeta_pow_sq_le hV1 hW1 hWV).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hlog4V 50) (by positivity)
    have : (1 : ℝ) ≤ 4 * (V : ℝ) := by have : (1 : ℝ) ≤ V := Nat.one_le_cast.mpr hV1; linarith
    linarith [Real.log_nonneg this]
  have hinj_den_near : Set.InjOn Rat.den Q_near := by
    intro ξ₁ h₁ ξ₂ h₂ hd_eq
    have hn₁ := (Finset.mem_filter.mp h₁).2
    have hn₂ := (Finset.mem_filter.mp h₂).2
    have hnum_eq : ξ₁.num = ξ₂.num := by rw [hn₁, hn₂, hd_eq]
    rw [← Rat.num_div_den ξ₁, ← Rat.num_div_den ξ₂, hnum_eq, hd_eq]
  have hsub_den_near : Q_near.image Rat.den ⊆ Finset.Ico W (2 * W) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨ξ, hξ, rfl⟩
    exact Finset.mem_Ico.mpr (hS_den ξ (Finset.mem_filter.mp hξ).1)
  have hnear_sum_loc : (∑ ξ ∈ Q_near, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den) ≤
      8 * Δ ^ 2 / (W : ℝ) * L ^ 50 := by
    calc ∑ ξ ∈ Q_near, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den
        ≤ ∑ ξ ∈ Q_near, Δ ^ 2 * μ ξ.den := by
          refine Finset.sum_le_sum fun ξ _ ↦ mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_stdExp_le hΔ_pos.le _) 2)
            (hμ_nn ξ.den)
      _ = Δ ^ 2 * ∑ v ∈ Q_near.image Rat.den, μ v := by
          rw [← Finset.mul_sum, Finset.sum_image (f := μ) hinj_den_near]
      _ ≤ Δ ^ 2 * ∑ v ∈ Finset.Ico W (2 * W), μ v :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_den_near fun v _ _ ↦ hμ_nn v)
            (by positivity)
      _ ≤ Δ ^ 2 * ∑ v ∈ Finset.Ico W (2 * W),
            (2 / ((W : ℝ) * (V : ℝ))) *
              ∑ n ∈ (Finset.Ico V (2 * V)).filter (fun n ↦ v ∣ n),
                (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hvI ↦ ?_) (by positivity)
          rw [Finset.mem_Ico] at hvI
          refine (hμ_loc v (hW1.trans hvI.1)).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          exact div_le_div_of_nonneg_left zero_le_two (by positivity)
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hvI.1) (Nat.cast_nonneg V))
      _ ≤ Δ ^ 2 * ((2 / ((W : ℝ) * (V : ℝ))) * (4 * (V : ℝ) * L ^ 50)) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdvd_50 (by positivity)) (by positivity)
      _ = 8 * Δ ^ 2 / (W : ℝ) * L ^ 50 := by
          have hW0 : (W : ℝ) ≠ 0 := by positivity
          have hV0 : (V : ℝ) ≠ 0 := by positivity
          field_simp [hW0, hV0]; ring
  have hB2_4W2 : 4 * (W : ℝ) ^ 2 * (∑ ξ ∈ Q_near, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den) ≤
      192 * L ^ 50 * mikMaj Δ N U q := by
    have hWV_R : (W : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast hWV.le
    calc 4 * (W : ℝ) ^ 2 * (∑ ξ ∈ Q_near, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den)
        ≤ 4 * (W : ℝ) ^ 2 * (8 * Δ ^ 2 / (W : ℝ) * L ^ 50) :=
          mul_le_mul_of_nonneg_left hnear_sum_loc (by positivity)
      _ = 32 * Δ ^ 2 * (W : ℝ) * L ^ 50 := by
          have hW0 : (W : ℝ) ≠ 0 := by positivity
          field_simp [hW0]; ring
      _ ≤ 64 * (Δ ^ 2 * (V : ℝ)) * L ^ 50 := by
          have hW2V : 32 * Δ ^ 2 * (W : ℝ) ≤ 64 * (Δ ^ 2 * (V : ℝ)) := by
            calc 32 * Δ ^ 2 * (W : ℝ)
                ≤ 32 * Δ ^ 2 * (2 * (V : ℝ)) :=
                  mul_le_mul_of_nonneg_left hWV_R (by positivity)
              _ = 64 * (Δ ^ 2 * (V : ℝ)) := by ring
          exact mul_le_mul_of_nonneg_right hW2V (by positivity)
      _ ≤ 64 * (3 * mikMaj Δ N U q) * L ^ 50 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hΔ2V_le (by positivity)) (by positivity)
      _ = 192 * L ^ 50 * mikMaj Δ N U q := by ring
  have hB2_N : N * (∑ ξ ∈ Q_near, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den) ≤
      32 * (1 + C₅ ^ 2) * L ^ 51 * mikMaj Δ N U q := by
    by_cases hWqΔ : (q : ℝ) * Δ < (W : ℝ)
    · have hdiv_le : 8 * N * Δ ^ 2 / (W : ℝ) ≤ 8 * mikMaj Δ N U q := by
        have h1 : 8 * N * Δ ^ 2 / (W : ℝ) ≤ 8 * N * Δ ^ 2 / ((q : ℝ) * Δ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hWqΔ.le
        have h3 : 8 * N * Δ ^ 2 / ((q : ℝ) * Δ) = 8 * (Δ * N * (q : ℝ)⁻¹) := by
          have hq0 : (q : ℝ) ≠ 0 := by positivity
          have hΔ0 : Δ ≠ 0 := hΔ_pos.ne'
          field_simp [hq0, hΔ0]
        have hqrpow : (q : ℝ)⁻¹ ≤ Δ * (q : ℝ) ^ (-1 / 2 : ℝ) := by
          have hinv : (q : ℝ)⁻¹ ≤ (q : ℝ) ^ (-1 / 2 : ℝ) := by
            rw [← Real.rpow_neg_one (q : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le hqR (by norm_num)
          calc (q : ℝ)⁻¹ ≤ 1 * (q : ℝ) ^ (-1 / 2 : ℝ) := by linarith
            _ ≤ Δ * (q : ℝ) ^ (-1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right hΔ1.le (by positivity)
        rw [h3] at h1
        dsimp [mikMaj]
        linarith [mul_le_mul_of_nonneg_left hqrpow (show 0 ≤ 8 * (Δ * N) by positivity),
          show 0 ≤ Δ * N * ((q : ℝ) * Δ) ^ (1 / 2 : ℝ) + Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3 by
            positivity]
      have hL50_51 : L ^ 50 ≤ L ^ 51 := pow_le_pow_right₀ hL1 (by omega)
      calc N * (∑ ξ ∈ Q_near, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den)
          ≤ N * (8 * Δ ^ 2 / (W : ℝ) * L ^ 50) :=
            mul_le_mul_of_nonneg_left hnear_sum_loc hN0
        _ = (8 * N * Δ ^ 2 / (W : ℝ)) * L ^ 50 := by ring
        _ ≤ (8 * mikMaj Δ N U q) * L ^ 51 :=
            mul_le_mul hdiv_le hL50_51 (by positivity) (by positivity)
        _ = 8 * 1 * (L ^ 51 * mikMaj Δ N U q) := by ring
        _ ≤ 32 * (1 + C₅ ^ 2) * L ^ 51 * mikMaj Δ N U q := by
            have hcoeff_le : (8 : ℝ) * 1 ≤ 32 * (1 + C₅ ^ 2) := by linarith [sq_nonneg C₅]
            exact (mul_le_mul_of_nonneg_right hcoeff_le (by positivity)).trans_eq (by ring)
    · have hW_le_qΔ : (W : ℝ) ≤ (q : ℝ) * Δ := not_lt.mp hWqΔ
      have hsmall := nearest_small_W_le (U := U) hC₅ hq1 hα hΔ1 hN0 hW1 hW_le_qΔ hL1 hlog2W1
        (fun ξ hξ ↦ hS_ne_major ξ (Finset.mem_filter.mp hξ).1)
        (fun ξ hξ ↦ hS_den ξ (Finset.mem_filter.mp hξ).1)
        (fun _ hξ ↦ (Finset.mem_filter.mp hξ).2) hμ_nn hμ_glob
      have hL11_51 : L ^ 11 ≤ L ^ 51 := pow_le_pow_right₀ hL1 (by omega)
      calc N * (∑ ξ ∈ Q_near, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den)
          ≤ 16 * C₅ ^ 2 * L ^ 11 * mikMaj Δ N U q := hsmall
        _ ≤ 16 * C₅ ^ 2 * L ^ 51 * mikMaj Δ N U q :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hL11_51 (by positivity)) hMik_pos.le
        _ = (16 * C₅ ^ 2) * (L ^ 51 * mikMaj Δ N U q) := by ring
        _ ≤ (32 * (1 + C₅ ^ 2)) * (L ^ 51 * mikMaj Δ N U q) :=
            mul_le_mul_of_nonneg_right (by linarith [sq_nonneg C₅]) (by positivity)
        _ = 32 * (1 + C₅ ^ 2) * L ^ 51 * mikMaj Δ N U q := by ring
  have hL50_51 : L ^ 50 ≤ L ^ 51 := pow_le_pow_right₀ hL1 (by omega)
  have h4W2_up : 192 * L ^ 50 * mikMaj Δ N U q ≤
      192 * (1 + C₅ ^ 2) * L ^ 51 * mikMaj Δ N U q := by
    calc 192 * L ^ 50 * mikMaj Δ N U q ≤ 192 * L ^ 51 * mikMaj Δ N U q :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL50_51 (by positivity)) hMik_pos.le
      _ = (192 * 1) * (L ^ 51 * mikMaj Δ N U q) := by ring
      _ ≤ (192 * (1 + C₅ ^ 2)) * (L ^ 51 * mikMaj Δ N U q) :=
          mul_le_mul_of_nonneg_right (by linarith [sq_nonneg C₅]) (by positivity)
      _ = 192 * (1 + C₅ ^ 2) * L ^ 51 * mikMaj Δ N U q := by ring
  rw [add_mul]
  calc N * (∑ ξ ∈ Q_near, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den) +
          4 * (W : ℝ) ^ 2 * (∑ ξ ∈ Q_near, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den)
      ≤ 32 * (1 + C₅ ^ 2) * L ^ 51 * mikMaj Δ N U q +
          192 * (1 + C₅ ^ 2) * L ^ 51 * mikMaj Δ N U q :=
        add_le_add hB2_N (hB2_4W2.trans h4W2_up)
    _ = (224 * (1 + C₅ ^ 2)) * (L ^ 51 * mikMaj Δ N U q) := by ring
    _ ≤ (256 * (1 + C₅ ^ 2)) * (L ^ 51 * mikMaj Δ N U q) :=
        mul_le_mul_of_nonneg_right (by linarith [sq_nonneg C₅]) (by positivity)
    _ = 256 * (1 + C₅ ^ 2) * L ^ 51 * mikMaj Δ N U q := by ring

/-- **Dyadic rational-shell weighted oscillatory kernel sum inequality**: for any finite set
$S \subseteq \mathbb{Q} \setminus \{a / q\}$ with denominators in $[W, 2W)$ ($1 \le W < 2V$) and
numerator offsets $|\xi.\mathrm{num} - \mathrm{round}(\xi.\mathrm{den}\,\alpha)| \le K$, and any
nonnegative weight $\mu : \mathbb{N} \to \mathbb{R}$ satisfying both the global $v^{-3/2}$ bound
and the local $d_5^2$ divisor-sum bound,
$$(N + 4 W^2) \sum_{\xi \in S}
    \left\|\int_0^\Delta e((\alpha - \xi) w)\,dw\right\|^2 \mu(\xi.\mathrm{den})
  \le 8192 (1 + C_5^2) (20 \log N)^{51} \cdot \mathrm{Mik}.$$ -/
theorem dyadic_rat_shell_weighted_sum_le {C₅ : ℝ} (hC₅ : 0 < C₅)
    {α Δ N U : ℝ} {a : ℤ} {q V W K : ℕ} {S : Finset ℚ} {μ : ℕ → ℝ}
    (hq1 : 1 ≤ q) (hα : |α - (a : ℝ) / q| ≤ ((q : ℝ) ^ 2)⁻¹)
    (hqΔ : (q : ℝ) < Δ) (hΔN : Δ < N / 2) (hΔU : Δ < U)
    (hV1 : 1 ≤ V) (hV_NU : (V : ℝ) ≤ 5 * N / (2 * U))
    (hW1 : 1 ≤ W) (hWV : W < 2 * V) (hK_log : 1 + Real.log K ≤ 20 * Real.log N)
    (hS_ne_major : ∀ ξ ∈ S, ξ ≠ (a : ℚ) / (q : ℚ))
    (hS_den : ∀ ξ ∈ S, W ≤ ξ.den ∧ ξ.den < 2 * W)
    (hS_num : ∀ ξ ∈ S, (ξ.num - round ((ξ.den : ℝ) * α)).natAbs ≤ K)
    (hμ_nn : ∀ v : ℕ, 0 ≤ μ v)
    (hμ_glob : ∀ v : ℕ, 1 ≤ v → μ v ≤ C₅ ^ 2 * (v : ℝ) ^ (-3 / 2 : ℝ) * (20 * Real.log N) ^ 10)
    (hμ_loc : ∀ v : ℕ, 1 ≤ v →
      μ v ≤ 2 / ((v : ℝ) * (V : ℝ)) *
        ∑ n ∈ (Finset.Ico V (2 * V)).filter (fun n ↦ v ∣ n),
          (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2) :
    (N + 4 * (W : ℝ) ^ 2) *
      (∑ ξ ∈ S, ‖∫ w in (0 : ℝ)..Δ, stdExp ((α - (ξ : ℝ)) * w)‖ ^ 2 * μ ξ.den) ≤
      8192 * (1 + C₅ ^ 2) * (20 * Real.log N) ^ 51 *
        (Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) +
          Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3) := by
  classical
  have hΔ1 : 1 < Δ := (Nat.one_le_cast.mpr hq1).trans_lt hqΔ
  have hU1 : 1 < U := hΔ1.trans hΔU
  have hN2 : 2 < N := by linarith
  have hV_le_3N : (V : ℝ) ≤ 3 * N := by
    calc (V : ℝ) ≤ 5 * N / (2 * U) := hV_NU
      _ ≤ 5 * N / 2 := div_le_div_of_nonneg_left (by positivity) two_pos (by linarith)
      _ ≤ 3 * N := by linarith
  have hW_le_6N : (W : ℝ) ≤ 6 * N := by
    have : (W : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast hWV.le
    linarith
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, 20 * Real.log N = L := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogN : Real.log 2 < Real.log N := Real.log_lt_log zero_lt_two hN2
    rw [← hL_def]; linarith
  have hlog4V : 1 + Real.log (4 * (V : ℝ)) ≤ L := by
    rw [← hL_def]
    exact log_le_twenty_log_aux hN2 (by have : (1 : ℝ) ≤ V := Nat.one_le_cast.mpr hV1; linarith)
      (by linarith)
  have hlog2W1 : 1 + Real.log (2 * W + 1 : ℕ) ≤ L := by
    rw [← hL_def]
    exact log_le_twenty_log_aux hN2 (Nat.one_le_cast.mpr (by omega)) (by push_cast; linarith)
  rw [hL_def] at hK_log hμ_glob ⊢
  change (N + 4 * (W : ℝ) ^ 2) * _ ≤ 8192 * (1 + C₅ ^ 2) * L ^ 51 * mikMaj Δ N U q
  have hB1 := dyadic_shell_off_nearest_le hq1 hΔ1 hΔN hV1 hV_NU hW1 hWV hL1 hK_log hlog4V
    hS_den hS_num hμ_nn hμ_loc
  have hB2 := dyadic_shell_nearest_le hC₅ hq1 hα hqΔ hΔN hV1 hV_NU hW1 hWV hL1
    hlog4V hlog2W1 hS_ne_major hS_den hμ_nn hμ_glob hμ_loc
  have hMik_pos : 0 < mikMaj Δ N U q := mikMaj_pos hq1 hΔ1 (by linarith)
  have hsplit : (∑ ξ ∈ S, ‖∫ w in (0 : ℝ)..Δ, stdExp ((α - (ξ : ℝ)) * w)‖ ^ 2 * μ ξ.den) =
      (∑ ξ ∈ S.filter (fun ξ ↦ ξ.num ≠ round ((ξ.den : ℝ) * α)),
        ‖∫ w in (0 : ℝ)..Δ, stdExp ((α - (ξ : ℝ)) * w)‖ ^ 2 * μ ξ.den) +
      (∑ ξ ∈ S.filter (fun ξ ↦ ξ.num = round ((ξ.den : ℝ) * α)),
        ‖∫ w in (0 : ℝ)..Δ, stdExp ((α - (ξ : ℝ)) * w)‖ ^ 2 * μ ξ.den) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  rw [hsplit, mul_add]
  calc (N + 4 * (W : ℝ) ^ 2) *
          (∑ ξ ∈ S.filter (fun ξ ↦ ξ.num ≠ round ((ξ.den : ℝ) * α)),
            ‖∫ w in (0 : ℝ)..Δ, stdExp ((α - (ξ : ℝ)) * w)‖ ^ 2 * μ ξ.den) +
        (N + 4 * (W : ℝ) ^ 2) *
          (∑ ξ ∈ S.filter (fun ξ ↦ ξ.num = round ((ξ.den : ℝ) * α)),
            ‖∫ w in (0 : ℝ)..Δ, stdExp ((α - (ξ : ℝ)) * w)‖ ^ 2 * μ ξ.den)
      ≤ 4096 * L ^ 51 * mikMaj Δ N U q + 256 * (1 + C₅ ^ 2) * L ^ 51 * mikMaj Δ N U q :=
        add_le_add hB1 hB2
    _ ≤ 4096 * (1 + C₅ ^ 2) * L ^ 51 * mikMaj Δ N U q +
          256 * (1 + C₅ ^ 2) * L ^ 51 * mikMaj Δ N U q := by
        refine add_le_add_left ?_ _
        calc 4096 * L ^ 51 * mikMaj Δ N U q
            = (4096 * 1) * (L ^ 51 * mikMaj Δ N U q) := by ring
          _ ≤ (4096 * (1 + C₅ ^ 2)) * (L ^ 51 * mikMaj Δ N U q) :=
              mul_le_mul_of_nonneg_right (by linarith [sq_nonneg C₅]) (by positivity)
          _ = 4096 * (1 + C₅ ^ 2) * L ^ 51 * mikMaj Δ N U q := by ring
    _ = (4352 * (1 + C₅ ^ 2)) * (L ^ 51 * mikMaj Δ N U q) := by ring
    _ ≤ (8192 * (1 + C₅ ^ 2)) * (L ^ 51 * mikMaj Δ N U q) :=
        mul_le_mul_of_nonneg_right (by linarith [sq_nonneg C₅]) (by positivity)
    _ = 8192 * (1 + C₅ ^ 2) * L ^ 51 * mikMaj Δ N U q := by ring

end CircleMethod
