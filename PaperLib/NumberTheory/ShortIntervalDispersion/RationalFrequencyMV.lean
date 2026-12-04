module

public import PaperLib.NumberTheory.ShortIntervalDispersion.Defs

import PaperLib.NumberTheory.ShortIntervalDispersion.DivisorPowerMoments
import PaperLib.NumberTheory.ShortIntervalDispersion.DyadicRationalShell
import PaperLib.NumberTheory.ShortIntervalDispersion.ShortIntervalFourier
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.MeasureTheory.Function.Floor

/-!
# Rational-Frequency Mean-Value Bounds Across Disjoint Dyadic Blocks

Bounds the summed $L^2([N, 2N])$ mean square of unclipped dilated short-interval exponential sums
$$\sum_{\ell \in \Lambda} \int_N^{2N} \left\|\sum_{n \in D_\ell} g(n)
  \sum_{\lfloor t \rfloor_+ / n < m \le \lfloor t + \Delta \rfloor_+ / n}
    e(\alpha m n)\right\|^2 dt$$
across any finite family $\{D_\ell\}_{\ell \in \Lambda}$ of pairwise disjoint subsets of a dyadic
shell $\mathrm{Ico}\,V\,(2V)$ ($1 \le V \le \frac{5N}{2U}$, $\Delta < U$), combining the periodic
Fourier truncation (`integral_norm_sum_Ioc_div_sub_fourier_sq_le`), Montgomery–Vaughan's mean-value
inequality (`integral_norm_sum_stdExp_sq_le`), and the dyadic denominator-shell kernel sum bound
(`dyadic_rat_shell_weighted_sum_le`).

## Main declarations

- `CircleMethod.sum_disjoint_blocks_unclipped_sq_le`: uniform mean-square bound over pairwise
  disjoint blocks $D_\ell \subseteq \mathrm{Ico}\,V\,(2V)$.
-/

public section

namespace CircleMethod

open Complex Finset MeasureTheory Real
open scoped ArithmeticFunction.zeta

/-! ### 1. Rational frequency fibers and numerator offset bounds -/

private lemma log_le_twenty_log {N X : ℝ} (hN : 2 < N) (hX1 : 1 ≤ X) (hXN : X ≤ 16 * N) :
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

private lemma nat_log_add_two_le_twenty_log {N : ℝ} {M : ℕ} (hN : 2 < N) (hM1 : 1 ≤ M)
    (hMN : (M : ℝ) ≤ 16 * N) :
    ((Nat.log 2 M + 2 : ℕ) : ℝ) ≤ 20 * Real.log N := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpow : ((2 ^ Nat.log 2 M : ℕ) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hM1)
  have hlog_pow : (Nat.log 2 M : ℝ) * Real.log 2 ≤ Real.log M := by
    have h := Real.log_le_log (by positivity) hpow
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  have h1 : (Nat.log 2 M : ℝ) ≤ 2 * Real.log M := by nlinarith
  have hlog2' : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogN : Real.log 2 < Real.log N := Real.log_lt_log zero_lt_two hN
  have hlogM : Real.log M ≤ 4 * Real.log 2 + Real.log N := by
    calc Real.log M
        ≤ Real.log (16 * N) := Real.log_le_log (by positivity) hMN
      _ = Real.log ((2 : ℝ) ^ 4 * N) := by norm_num
      _ = Real.log ((2 : ℝ) ^ 4) + Real.log N := Real.log_mul (by positivity) (by positivity)
      _ = 4 * Real.log 2 + Real.log N := by rw [Real.log_pow]; push_cast; rfl
  push_cast
  linarith

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, x i ^ 2 ≤ (∑ i ∈ s, x i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, x i :=
      Finset.sum_nonneg fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg ha0 hs0]

private lemma sq_sum_le_card_mul_sum_sq_aux {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ s, x i) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, x i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) x
  simpa using h

private noncomputable def ratFreq (α : ℝ) (p : ℕ × ℤ) : ℚ :=
  ((round (α * (p.1 : ℝ)) - p.2 : ℤ) : ℚ) / (p.1 : ℚ)

private lemma ratFreq_cast (α : ℝ) (p : ℕ × ℤ) :
    (ratFreq α p : ℝ) = ((round (α * (p.1 : ℝ)) - p.2 : ℤ) : ℝ) / (p.1 : ℝ) := by
  dsimp [ratFreq]; push_cast; rfl

private lemma den_dvd_of_ratFreq_eq {α : ℝ} {n : ℕ} {r : ℤ} {ξ : ℚ} (hn : 1 ≤ n)
    (h : ratFreq α (n, r) = ξ) :
    ξ.den ∣ n ∧ round (α * (n : ℝ)) - r = ξ.num * ((n / ξ.den : ℕ) : ℤ) := by
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hdQ : (ξ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ξ.den_ne_zero
  have hdiv : ((round (α * (n : ℝ)) - r : ℤ) : ℚ) / (n : ℚ) = (ξ.num : ℚ) / (ξ.den : ℚ) :=
    h.trans (Rat.num_div_den ξ).symm
  have hcrossQ : ((round (α * (n : ℝ)) - r : ℤ) : ℚ) * (ξ.den : ℚ) = (ξ.num : ℚ) * (n : ℚ) :=
    (div_eq_div_iff hnQ hdQ).mp hdiv
  have hcross : (round (α * (n : ℝ)) - r) * (ξ.den : ℤ) = ξ.num * (n : ℤ) := by
    exact_mod_cast hcrossQ
  have habs : (round (α * (n : ℝ)) - r).natAbs * ξ.den = ξ.num.natAbs * n := by
    have := congr_arg Int.natAbs hcross
    rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
  have hdvd : ξ.den ∣ n :=
    ξ.reduced.symm.dvd_of_dvd_mul_left ⟨(round (α * (n : ℝ)) - r).natAbs,
      by linarith [habs]⟩
  refine ⟨hdvd, ?_⟩
  have hn_eq : (n : ℤ) = (ξ.den : ℤ) * ((n / ξ.den : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hdZ : (ξ.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr ξ.den_ne_zero
  apply mul_right_cancel₀ hdZ
  calc (round (α * (n : ℝ)) - r) * (ξ.den : ℤ)
      = ξ.num * (n : ℤ) := hcross
    _ = ξ.num * ((ξ.den : ℤ) * ((n / ξ.den : ℕ) : ℤ)) := by rw [hn_eq]
    _ = (ξ.num * ((n / ξ.den : ℕ) : ℤ)) * (ξ.den : ℤ) := by ring

private lemma ratFreq_inj_snd {α : ℝ} {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ : ℤ}
    (h : ratFreq α (n, r₁) = ratFreq α (n, r₂)) : r₁ = r₂ := by
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  dsimp [ratFreq] at h
  have hnum : ((round (α * (n : ℝ)) - r₁ : ℤ) : ℚ) = ((round (α * (n : ℝ)) - r₂ : ℤ) : ℚ) :=
    (div_left_inj₀ hnQ).mp h
  have hZ : round (α * (n : ℝ)) - r₁ = round (α * (n : ℝ)) - r₂ := by exact_mod_cast hnum
  omega

private lemma dvd_of_ratFreq_eq_div {α : ℝ} {n q : ℕ} {r a : ℤ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hcop : Nat.Coprime a.natAbs q) (h : ratFreq α (n, r) = (a : ℚ) / (q : ℚ)) :
    q ∣ n := by
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hcrossQ : ((round (α * (n : ℝ)) - r : ℤ) : ℚ) * (q : ℚ) = (a : ℚ) * (n : ℚ) :=
    (div_eq_div_iff hnQ hqQ).mp h
  have hcross : (round (α * (n : ℝ)) - r) * (q : ℤ) = a * (n : ℤ) := by exact_mod_cast hcrossQ
  have habs : (round (α * (n : ℝ)) - r).natAbs * q = a.natAbs * n := by
    have := congr_arg Int.natAbs hcross
    rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
  exact hcop.symm.dvd_of_dvd_mul_left ⟨(round (α * (n : ℝ)) - r).natAbs, by linarith [habs]⟩

private lemma off_nearest_natAbs_le {α : ℝ} {V R n : ℕ} {r : ℤ} {ξ : ℚ}
    (hn1 : 1 ≤ n) (hn_lt : n < 2 * V) (hr : r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ))
    (hξ : ratFreq α (n, r) = ξ) :
    (ξ.num - round ((ξ.den : ℝ) * α)).natAbs ≤ R + V := by
  obtain ⟨hdvd, hnum_eq⟩ := den_dvd_of_ratFreq_eq hn1 hξ
  set d : ℕ := n / ξ.den
  have hd1 : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) ξ.den_pos
  have hd_le : d ≤ 2 * V := (Nat.div_le_self n ξ.den).trans hn_lt.le
  set u0 : ℤ := round ((ξ.den : ℝ) * α)
  have hdiff_Z : (ξ.num - u0) * (d : ℤ) = round (α * (n : ℝ)) - r - u0 * (d : ℤ) := by
    linarith [hnum_eq]
  have hn_mul : (n : ℝ) = (ξ.den : ℝ) * (d : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hround_n : |(round (α * (n : ℝ)) : ℝ) - α * (n : ℝ)| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round _
  have hround_v : |(ξ.den : ℝ) * α - (u0 : ℝ)| ≤ 1 / 2 := abs_sub_round _
  rw [Finset.mem_Icc] at hr
  have hr_abs : |(r : ℝ)| ≤ (R : ℝ) := abs_le.mpr ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
  have hdR1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1
  have hdR_hi : (d : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast hd_le
  have hd_abs : |(d : ℝ)| = (d : ℝ) := abs_of_nonneg (Nat.cast_nonneg d)
  have hsplit : ((round (α * (n : ℝ)) - r - u0 * (d : ℤ) : ℤ) : ℝ) =
      ((round (α * (n : ℝ)) : ℝ) - α * (n : ℝ)) + (-(r : ℝ)) +
        (d : ℝ) * ((ξ.den : ℝ) * α - (u0 : ℝ)) := by
    push_cast; rw [hn_mul]; ring
  have habs_prod : |(ξ.num : ℝ) - (u0 : ℝ)| * (d : ℝ) ≤ (R : ℝ) + (V : ℝ) + 1 / 2 := by
    have hlhs : |(ξ.num : ℝ) - (u0 : ℝ)| * (d : ℝ) =
        |(((ξ.num - u0) * (d : ℤ) : ℤ) : ℝ)| := by
      push_cast; rw [abs_mul, hd_abs]
    rw [hlhs, hdiff_Z, hsplit]
    have htri1 := abs_add_le
      (((round (α * (n : ℝ)) : ℝ) - α * (n : ℝ)) + (-(r : ℝ)))
      ((d : ℝ) * ((ξ.den : ℝ) * α - (u0 : ℝ)))
    have htri2 := abs_add_le ((round (α * (n : ℝ)) : ℝ) - α * (n : ℝ)) (-(r : ℝ))
    rw [abs_neg] at htri2
    rw [abs_mul, hd_abs] at htri1
    nlinarith
  have habs_le : |(ξ.num : ℝ) - (u0 : ℝ)| < ((R + V + 1 : ℕ) : ℝ) := by
    have h1 : |(ξ.num : ℝ) - (u0 : ℝ)| ≤ |(ξ.num : ℝ) - (u0 : ℝ)| * (d : ℝ) :=
      le_mul_of_one_le_right (abs_nonneg _) hdR1
    push_cast; linarith
  have hnatAbs_eq : (((ξ.num - u0).natAbs : ℕ) : ℝ) = |(ξ.num : ℝ) - (u0 : ℝ)| := by
    have hcast : ((ξ.num - u0 : ℤ) : ℝ) = (ξ.num : ℝ) - (u0 : ℝ) := by push_cast; rfl
    rw [← hcast]
    rcases Int.natAbs_eq (ξ.num - u0) with heq | heq
    · conv_rhs => rw [heq, Int.cast_natCast]
      exact (abs_of_nonneg (Nat.cast_nonneg _)).symm
    · conv_rhs => rw [heq, Int.cast_neg, Int.cast_natCast, abs_neg]
      exact (abs_of_nonneg (Nat.cast_nonneg _)).symm
  rw [← hnatAbs_eq] at habs_le
  have hlt : (ξ.num - u0).natAbs < R + V + 1 := Nat.cast_lt.mp habs_le
  omega

/-! ### 2. Disjoint-block Fourier truncation and shell assembly -/

private noncomputable def rfmvMaj (Δ N U : ℝ) (q : ℕ) : ℝ :=
  Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) +
    Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3

private lemma rfmvMaj_pos {Δ N U : ℝ} {q : ℕ} (hq1 : 1 ≤ q) (hΔ1 : 1 < Δ) (hN0 : 0 ≤ N) :
    0 < rfmvMaj Δ N U q := by
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
  have hΔ_pos : 0 < Δ := zero_lt_one.trans hΔ1
  dsimp [rfmvMaj]
  positivity

private lemma block_unclipped_le_main_add_tail {g : ℕ → ℂ} {α Δ N : ℝ} {V R : ℕ}
    (hΔ : 0 < Δ) (hN : 0 ≤ N) (hV1 : 1 ≤ V) (hR1 : 1 ≤ R) {S : Finset ℕ}
    (hS : S ⊆ Finset.Ico V (2 * V)) :
    (∫ t in N..(2 * N),
      ‖∑ n ∈ S, g n *
        ∑ m ∈ Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n), stdExp (α * ((m * n : ℕ) : ℝ))‖ ^ 2) ≤
      2 * (∫ t in N..(2 * N),
        ‖∑ n ∈ S, g n * ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          ((n : ℂ)⁻¹ * ∫ w in (0 : ℝ)..Δ,
            stdExp ((α - ((round (α * n) - r : ℤ) : ℝ) / n) * w)) *
          stdExp (-(((round (α * n) - r : ℤ) : ℝ) / n) * t)‖ ^ 2) +
      2 * ((∑ n ∈ S, ‖g n‖ ^ 2) * ∑ n ∈ S, 2 * (N + 2 * (n : ℝ)) / (R : ℝ)) := by
  let Φ : ℕ → ℝ → ℂ := fun n t ↦
    ∑ m ∈ Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n), stdExp (α * ((m * n : ℕ) : ℝ))
  let ker : ℝ → ℂ := fun β ↦ ∫ w in (0 : ℝ)..Δ, stdExp ((α - β) * w)
  let F_main : ℕ → ℝ → ℂ := fun n t ↦
    ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      ((n : ℂ)⁻¹ * ker (((round (α * n) - r : ℤ) : ℝ) / n)) *
        stdExp (-(((round (α * n) - r : ℤ) : ℝ) / n) * t)
  let tail : ℕ → ℝ → ℂ := fun n t ↦ Φ n t - stdExp (α * t) * F_main n t
  have hcont_main : ∀ n : ℕ, Continuous (F_main n) := fun n ↦ by
    rw [show F_main n = fun t : ℝ ↦ ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      ((n : ℂ)⁻¹ * ker (((round (α * n) - r : ℤ) : ℝ) / n)) *
        stdExp (-(((round (α * n) - r : ℤ) : ℝ) / n) * t) from rfl]
    fun_prop
  have hmeas_Φ : ∀ n : ℕ, Measurable (Φ n) := fun n ↦ measurable_sum_Ioc_div_stdExp α Δ n
  have hbd_Φ : ∀ n : ℕ, ∀ t ∈ Set.uIoc N (2 * N), ‖Φ n t‖ ≤ (⌊2 * N + Δ⌋₊ + 1 : ℝ) := by
    intro n t ht
    rw [Set.uIoc_of_le (by linarith : N ≤ 2 * N)] at ht
    dsimp [Φ]
    calc ‖∑ m ∈ Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n), stdExp (α * ((m * n : ℕ) : ℝ))‖
        ≤ ∑ _m ∈ Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n), (1 : ℝ) :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_stdExp _)
      _ ≤ (⌊2 * N + Δ⌋₊ + 1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
          have hle : ⌊t + Δ⌋₊ / n - ⌊t⌋₊ / n ≤ ⌊2 * N + Δ⌋₊ :=
            (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans
              (Nat.floor_mono (by linarith [ht.2])))
          exact (Nat.cast_le.mpr hle).trans (by linarith)
  have hint_lhs : IntervalIntegrable (fun t ↦ ‖∑ n ∈ S, g n * Φ n t‖ ^ 2)
      volume N (2 * N) := by
    have hm : Measurable fun t ↦ ∑ n ∈ S, g n * Φ n t :=
      Finset.measurable_sum _ fun n _ ↦ measurable_const.mul (hmeas_Φ n)
    set B0 : ℝ := ∑ n ∈ S, ‖g n‖ * (⌊2 * N + Δ⌋₊ + 1 : ℝ)
    refine (intervalIntegrable_const (c := B0 ^ 2)).mono_fun'
      (hm.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbd_Φ n t ht) (norm_nonneg _)
  have hint_m : IntervalIntegrable (fun t ↦ ‖∑ n ∈ S, g n * F_main n t‖ ^ 2)
      volume N (2 * N) := by
    have hc : Continuous fun t : ℝ ↦ ‖∑ n ∈ S, g n * F_main n t‖ ^ 2 := by fun_prop
    exact hc.intervalIntegrable N (2 * N)
  have hint_tail_n : ∀ n ∈ S,
      IntervalIntegrable (fun t ↦ ‖tail n t‖ ^ 2) volume N (2 * N) := by
    intro n _
    have hm : Measurable (tail n) :=
      (hmeas_Φ n).sub (continuous_stdExp.measurable.comp (measurable_const.mul measurable_id)
        |>.mul (hcont_main n).measurable)
    set B1 : ℝ := (⌊2 * N + Δ⌋₊ + 1 : ℝ) +
      ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ‖(n : ℂ)⁻¹ * ker (((round (α * n) - r : ℤ) : ℝ) / n)‖
    refine (intervalIntegrable_const (c := B1 ^ 2)).mono_fun'
      (hm.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    rw [norm_mul, norm_stdExp, one_mul]
    refine add_le_add (hbd_Φ n t ht) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_))
    rw [norm_mul, norm_stdExp, mul_one]
  have hint_tail_sum : IntervalIntegrable
      (fun t ↦ (∑ n ∈ S, ‖g n‖ ^ 2) * ∑ n ∈ S, ‖tail n t‖ ^ 2) volume N (2 * N) :=
    ((show (fun t ↦ ∑ n ∈ S, ‖tail n t‖ ^ 2) =
      ∑ n ∈ S, fun t ↦ ‖tail n t‖ ^ 2 by ext t; simp) ▸
      IntervalIntegrable.sum _ hint_tail_n).const_mul _
  have hpt : ∀ t ∈ Set.Icc N (2 * N),
      ‖∑ n ∈ S, g n * Φ n t‖ ^ 2 ≤
        2 * ‖∑ n ∈ S, g n * F_main n t‖ ^ 2 +
        2 * ((∑ n ∈ S, ‖g n‖ ^ 2) * ∑ n ∈ S, ‖tail n t‖ ^ 2) := by
    intro t _
    have hdecomp : (∑ n ∈ S, g n * Φ n t) =
        stdExp (α * t) * (∑ n ∈ S, g n * F_main n t) + ∑ n ∈ S, g n * tail n t := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [tail]; ring
    have hsq : ‖∑ n ∈ S, g n * Φ n t‖ ^ 2 ≤
        2 * ‖stdExp (α * t) * ∑ n ∈ S, g n * F_main n t‖ ^ 2 +
        2 * ‖∑ n ∈ S, g n * tail n t‖ ^ 2 := by
      rw [hdecomp]
      have h1 : ‖stdExp (α * t) * (∑ n ∈ S, g n * F_main n t) +
          ∑ n ∈ S, g n * tail n t‖ ^ 2 ≤
          (‖stdExp (α * t) * ∑ n ∈ S, g n * F_main n t‖ +
            ‖∑ n ∈ S, g n * tail n t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      nlinarith [sq_nonneg (‖stdExp (α * t) * ∑ n ∈ S, g n * F_main n t‖ -
        ‖∑ n ∈ S, g n * tail n t‖)]
    rw [norm_mul, norm_stdExp, one_mul] at hsq
    have hcs : ‖∑ n ∈ S, g n * tail n t‖ ^ 2 ≤
        (∑ n ∈ S, ‖g n‖ ^ 2) * ∑ n ∈ S, ‖tail n t‖ ^ 2 := by
      calc ‖∑ n ∈ S, g n * tail n t‖ ^ 2
          ≤ (∑ n ∈ S, ‖g n‖ * ‖tail n t‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ (norm_mul _ _).le)) 2
        _ ≤ (∑ n ∈ S, ‖g n‖ ^ 2) * ∑ n ∈ S, ‖tail n t‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    linarith
  calc ∫ t in N..(2 * N), ‖∑ n ∈ S, g n * Φ n t‖ ^ 2
      ≤ ∫ t in N..(2 * N), (2 * ‖∑ n ∈ S, g n * F_main n t‖ ^ 2 +
          2 * ((∑ n ∈ S, ‖g n‖ ^ 2) * ∑ n ∈ S, ‖tail n t‖ ^ 2)) :=
        intervalIntegral.integral_mono_on (by linarith) hint_lhs
          ((hint_m.const_mul 2).add (hint_tail_sum.const_mul 2)) hpt
    _ = 2 * (∫ t in N..(2 * N), ‖∑ n ∈ S, g n * F_main n t‖ ^ 2) +
          2 * ((∑ n ∈ S, ‖g n‖ ^ 2) * ∑ n ∈ S, ∫ t in N..(2 * N), ‖tail n t‖ ^ 2) := by
        rw [intervalIntegral.integral_add (hint_m.const_mul 2) (hint_tail_sum.const_mul 2),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint_tail_n]
    _ ≤ 2 * (∫ t in N..(2 * N), ‖∑ n ∈ S, g n * F_main n t‖ ^ 2) +
          2 * ((∑ n ∈ S, ‖g n‖ ^ 2) * ∑ n ∈ S, 2 * (N + 2 * (n : ℝ)) / (R : ℝ)) := by
        gcongr with n hn
        have hnV : V ≤ n := (Finset.mem_Ico.mp (hS hn)).1
        exact integral_norm_sum_Ioc_div_sub_fourier_sq_le α hΔ hN (hV1.trans hnV) hR1

private lemma disjoint_blocks_tail_sum_le {g : ℕ → ℂ} {Δ N U L : ℝ} {q V R : ℕ}
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ))
    (hq1 : 1 ≤ q) (hΔ1 : 1 < Δ) (hN2 : 2 < N) (hV1 : 1 ≤ V) (hV_le_3N : (V : ℝ) ≤ 3 * N)
    (hL_pos : 0 < L) (hlog2V : 1 + Real.log (2 * V : ℕ) ≤ L) (hR_ge : N ^ 4 ≤ (R : ℝ))
    {Λ : Finset ℕ} {D : ℕ → Finset ℕ}
    (hD_sub : ∀ ℓ ∈ Λ, D ℓ ⊆ Finset.Ico V (2 * V))
    (hD_disj : (Λ : Set ℕ).PairwiseDisjoint D) :
    (∑ ℓ ∈ Λ, 2 * ((∑ n ∈ D ℓ, ‖g n‖ ^ 2) * ∑ n ∈ D ℓ, 2 * (N + 2 * (n : ℝ)) / (R : ℝ))) ≤
      960 * L ^ 25 * rfmvMaj Δ N U q := by
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
  have hΔ_pos : 0 < Δ := zero_lt_one.trans hΔ1
  have hN0 : 0 ≤ N := by linarith
  have hN_ne : N ≠ 0 := by positivity
  have hone_le_Mik : 1 ≤ rfmvMaj Δ N U q := by
    have h13 : (1 : ℝ) ≤ Δ ^ 3 := one_le_pow₀ hΔ1.le
    dsimp [rfmvMaj]
    linarith [show 0 ≤ Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) +
      Δ ^ 2 * (N / U) ^ 2 by positivity]
  have hsmall : ∀ ℓ ∈ Λ, (∑ n ∈ D ℓ, 2 * (N + 2 * (n : ℝ)) / (R : ℝ)) ≤ 156 / N ^ 2 := by
    intro ℓ hℓ
    have hsub := hD_sub ℓ hℓ
    have hcard : (#(D ℓ) : ℝ) ≤ 6 * N := by
      have hc : #(D ℓ) ≤ #(Finset.Ico V (2 * V)) := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hc
      have hc2 : (#(D ℓ) : ℝ) ≤ (V : ℝ) := by exact_mod_cast (show #(D ℓ) ≤ V by omega)
      linarith
    calc ∑ n ∈ D ℓ, 2 * (N + 2 * (n : ℝ)) / (R : ℝ)
        ≤ ∑ _n ∈ D ℓ, (26 * N / N ^ 4) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn_lt : (n : ℝ) ≤ 6 * N := by
            have := (Finset.mem_Ico.mp (hsub hn)).2
            have hR2V : (n : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast this.le
            linarith
          calc 2 * (N + 2 * (n : ℝ)) / (R : ℝ)
              ≤ (26 * N) / (R : ℝ) :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ ≤ (26 * N) / N ^ 4 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hR_ge
      _ = (#(D ℓ) : ℝ) * (26 * N / N ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (6 * N) * (26 * N / N ^ 4) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 156 / N ^ 2 := by field_simp [hN_ne]; ring
  have hdisj_g2 : (∑ ℓ ∈ Λ, ∑ n ∈ D ℓ, ‖g n‖ ^ 2) ≤ 6 * N * L ^ 25 := by
    rw [← Finset.sum_biUnion hD_disj]
    have hsub_all : Λ.biUnion D ⊆ Finset.Icc 1 (2 * V) := by
      intro n hn
      rcases Finset.mem_biUnion.mp hn with ⟨ℓ, hℓ, hnD⟩
      have hnI := Finset.mem_Ico.mp (hD_sub ℓ hℓ hnD)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h2V1 : 1 ≤ 2 * V := by omega
    calc ∑ n ∈ Λ.biUnion D, ‖g n‖ ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 (2 * V), (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2 := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun _ _ _ ↦ sq_nonneg _).trans
            (Finset.sum_le_sum fun n hn ↦ ?_)
          exact pow_le_pow_left₀ (norm_nonneg _) (hg n (Finset.mem_Icc.mp hn).1) 2
      _ ≤ ((2 * V : ℕ) : ℝ) * (1 + Real.log (2 * V : ℕ)) ^ 25 :=
          sum_Icc_zeta_pow_sq_le 5 h2V1
      _ ≤ (6 * N) * L ^ 25 := by
          refine mul_le_mul (by push_cast; linarith) (pow_le_pow_left₀ ?_ hlog2V 25)
            (by positivity) (by positivity)
          linarith [Real.log_nonneg (Nat.one_le_cast.mpr h2V1)]
  have hN_div : 1872 / N ≤ 960 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  calc ∑ ℓ ∈ Λ, 2 * ((∑ n ∈ D ℓ, ‖g n‖ ^ 2) * ∑ n ∈ D ℓ, 2 * (N + 2 * (n : ℝ)) / (R : ℝ))
      ≤ ∑ ℓ ∈ Λ, 2 * ((∑ n ∈ D ℓ, ‖g n‖ ^ 2) * (156 / N ^ 2)) := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hsmall ℓ hℓ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          zero_le_two
    _ = (312 / N ^ 2) * ∑ ℓ ∈ Λ, ∑ n ∈ D ℓ, ‖g n‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (312 / N ^ 2) * (6 * N * L ^ 25) :=
        mul_le_mul_of_nonneg_left hdisj_g2 (by positivity)
    _ = (1872 / N) * L ^ 25 := by field_simp [hN_ne]; ring
    _ ≤ 960 * L ^ 25 := mul_le_mul_of_nonneg_right hN_div (by positivity)
    _ ≤ 960 * L ^ 25 * rfmvMaj Δ N U q := le_mul_of_one_le_right (by positivity) hone_le_Mik

/-- **Rational-frequency mean-value bound across disjoint blocks**: for any universal majorant
constant $C_5 > 0$ witnessing $d_5(n) \le C_5 n^{1/4}$, any scale $1 \le V \le \frac{5N}{2U}$ in
the super-window regime $\Delta < U$, and any finite family $\{D_\ell\}_{\ell \in \Lambda}$ of
pairwise disjoint subsets of $\mathrm{Ico}\,V\,(2V)$, the summed $L^2([N, 2N])$ mean square of
$\sum_{n \in D_\ell} g(n)\,\Phi(\alpha, \Delta, n; t)$ is bounded by
$C\,(1 + C_5^2)\,(\log N)^{53}$ times Mikawa's Type I dispersion majorant. -/
theorem sum_disjoint_blocks_unclipped_sq_le {C₅ : ℝ} (hC₅ : 0 < C₅)
    (hC₅_bd : ∀ n : ℕ, 1 ≤ n →
      (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ≤ C₅ * (n : ℝ) ^ (1 / 4 : ℝ))
    {g : ℕ → ℂ} {α Δ N U : ℝ} {a : ℤ} {q V : ℕ}
    (hg : IsDivisorPowerBounded 5 g) (hq1 : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (hα : |α - (a : ℝ) / q| ≤ ((q : ℝ) ^ 2)⁻¹) (hqΔ : (q : ℝ) < Δ) (hΔN : Δ < N / 2)
    (hΔU : Δ < U) (hV1 : 1 ≤ V) (hV_NU : (V : ℝ) ≤ 5 * N / (2 * U))
    {Λ : Finset ℕ} {D : ℕ → Finset ℕ}
    (hD_sub : ∀ ℓ ∈ Λ, D ℓ ⊆ Finset.Ico V (2 * V))
    (hD_disj : (Λ : Set ℕ).PairwiseDisjoint D) :
    (∑ ℓ ∈ Λ, ∫ t in N..(2 * N),
      ‖∑ n ∈ D ℓ, g n *
        ∑ m ∈ Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n), stdExp (α * ((m * n : ℕ) : ℝ))‖ ^ 2) ≤
      (65536 * 20 ^ 53 : ℝ) * (1 + C₅ ^ 2) * Real.log N ^ (53 : ℝ) *
        (Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) +
          Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3) := by
  classical
  rw [isDivisorPowerBounded_iff] at hg
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
  have hΔ1 : 1 < Δ := hqR.trans_lt hqΔ
  have hΔ_pos : 0 < Δ := zero_lt_one.trans hΔ1
  have hU1 : 1 < U := hΔ1.trans hΔU
  have hN2 : 2 < N := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hV_le_3N : (V : ℝ) ≤ 3 * N := by
    calc (V : ℝ) ≤ 5 * N / (2 * U) := hV_NU
      _ ≤ 5 * N / 2 := div_le_div_of_nonneg_left (by positivity) two_pos (by linarith)
      _ ≤ 3 * N := by linarith
  set R : ℕ := ⌈N ^ 4⌉₊
  have hR_ge : N ^ 4 ≤ (R : ℝ) := Nat.le_ceil _
  have hR1 : 1 ≤ R := Nat.ceil_pos.mpr (by positivity)
  have hlog2V_raw : 1 + Real.log (2 * V : ℕ) ≤ 20 * Real.log N :=
    log_le_twenty_log hN2 (Nat.one_le_cast.mpr (by omega)) (by push_cast; linarith)
  set J_V : ℕ := Nat.log 2 (2 * V)
  have hJV_raw : ((J_V + 1 : ℕ) : ℝ) ≤ 20 * Real.log N := by
    have h := nat_log_add_two_le_twenty_log hN2 (by omega : 1 ≤ 2 * V)
      (by push_cast; linarith : ((2 * V : ℕ) : ℝ) ≤ 16 * N)
    push_cast at h ⊢; linarith
  have hlogRV_raw : 1 + Real.log (R + V : ℕ) ≤ 20 * Real.log N := by
    have hR_ub : (R : ℝ) ≤ N ^ 4 + 1 :=
      (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ N ^ 4)).le
    have hRV_ub : ((R + V : ℕ) : ℝ) ≤ 2 * N ^ 4 := by
      push_cast
      have hN3 : 3 * N + 1 ≤ N ^ 4 := by
        have hN_sq : 4 ≤ N ^ 2 := by nlinarith
        nlinarith
      linarith
    have hlog_ub : Real.log (R + V : ℕ) ≤ Real.log 2 + 4 * Real.log N := by
      calc Real.log (R + V : ℕ)
          ≤ Real.log (2 * N ^ 4) := Real.log_le_log (by positivity) hRV_ub
        _ = Real.log 2 + Real.log (N ^ 4) := Real.log_mul (by positivity) (by positivity)
        _ = Real.log 2 + 4 * Real.log N := by rw [Real.log_pow]; push_cast; rfl
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogN : Real.log 2 < Real.log N := Real.log_lt_log zero_lt_two hN2
    linarith
  have hrhs_eq : (65536 * 20 ^ 53 : ℝ) * (1 + C₅ ^ 2) * Real.log N ^ (53 : ℝ) *
      (Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) +
        Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3) =
      65536 * (1 + C₅ ^ 2) * (20 * Real.log N) ^ 53 * rfmvMaj Δ N U q := by
    rw [Real.rpow_ofNat]; dsimp [rfmvMaj]; ring
  rw [hrhs_eq]
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, 20 * Real.log N = L := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogN : Real.log 2 < Real.log N := Real.log_lt_log zero_lt_two hN2
    rw [← hL_def]; linarith
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have hlog2V : 1 + Real.log (2 * V : ℕ) ≤ L := hL_def ▸ hlog2V_raw
  have hJV_L : ((J_V + 1 : ℕ) : ℝ) ≤ L := hL_def ▸ hJV_raw
  rw [hL_def]
  have hMik_pos : 0 < rfmvMaj Δ N U q := rfmvMaj_pos hq1 hΔ1 hN0
  have htail_sum := disjoint_blocks_tail_sum_le (U := U) hg hq1 hΔ1 hN2 hV1 hV_le_3N
    hL_pos hlog2V hR_ge hD_sub hD_disj
  let ker : ℝ → ℂ := fun β ↦ ∫ w in (0 : ℝ)..Δ, stdExp ((α - β) * w)
  let F_main : ℕ → ℝ → ℂ := fun n t ↦
    ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      ((n : ℂ)⁻¹ * ker (((round (α * n) - r : ℤ) : ℝ) / n)) *
        stdExp (-(((round (α * n) - r : ℤ) : ℝ) / n) * t)
  let P_all : Finset (ℕ × ℤ) := Finset.Ico V (2 * V) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)
  let Q_V : Finset ℚ := P_all.image (ratFreq α)
  let coeff : ℕ → ℚ → ℂ := fun ℓ ξ ↦
    ∑ p ∈ (D ℓ ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun p ↦ ratFreq α p = ξ),
      g p.1 * ((p.1 : ℂ)⁻¹ * ker (ξ : ℝ))
  have hQ_den : ∀ ξ ∈ Q_V, 1 ≤ ξ.den ∧ ξ.den < 2 * V ∧
      (ξ.num - round ((ξ.den : ℝ) * α)).natAbs ≤ R + V := by
    intro ξ hξ
    rcases Finset.mem_image.mp hξ with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hnI, hrI⟩
    rw [Finset.mem_Ico] at hnI
    have hn1 : 1 ≤ p.1 := hV1.trans hnI.1
    obtain ⟨hdvd, _⟩ := den_dvd_of_ratFreq_eq hn1 (rfl : ratFreq α (p.1, p.2) = ratFreq α p)
    exact ⟨(ratFreq α p).den_pos, (Nat.le_of_dvd hn1 hdvd).trans_lt hnI.2,
      off_nearest_natAbs_le hn1 hnI.2 hrI rfl⟩
  have hmain_eq : ∀ ℓ ∈ Λ, ∀ t : ℝ,
      (∑ n ∈ D ℓ, g n * F_main n t) =
        ∑ ξ ∈ Q_V, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t) := by
    intro ℓ hℓ t
    have hmaps : ∀ p ∈ D ℓ ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ), ratFreq α p ∈ Q_V := fun p hp ↦
      Finset.mem_image_of_mem (ratFreq α)
        (Finset.product_subset_product_left (hD_sub ℓ hℓ) hp)
    calc ∑ n ∈ D ℓ, g n * F_main n t
        = ∑ p ∈ D ℓ ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ),
            (g p.1 * ((p.1 : ℂ)⁻¹ * ker (ratFreq α p : ℝ))) *
              stdExp (-(ratFreq α p : ℝ) * t) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          dsimp [F_main]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [ratFreq_cast α (n, r)]; ring
      _ = ∑ ξ ∈ Q_V, ∑ p ∈ (D ℓ ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
            (fun p ↦ ratFreq α p = ξ),
            (g p.1 * ((p.1 : ℂ)⁻¹ * ker (ratFreq α p : ℝ))) *
              stdExp (-(ratFreq α p : ℝ) * t) := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      _ = ∑ ξ ∈ Q_V, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t) := by
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          dsimp [coeff]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  have hcoeff_bd : ∀ ℓ ∈ Λ, ∀ ξ : ℚ,
      ‖coeff ℓ ξ‖ ≤ ‖ker (ξ : ℝ)‖ * ∑ n ∈ (D ℓ).filter (fun n ↦ ξ.den ∣ n), ‖g n‖ / (n : ℝ) := by
    intro ℓ hℓ ξ
    let F_p := (D ℓ ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun p ↦ ratFreq α p = ξ)
    have hsub_fst : F_p.image Prod.fst ⊆ (D ℓ).filter (fun n ↦ ξ.den ∣ n) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpP, hpξ⟩
      rcases Finset.mem_product.mp hpP with ⟨hnD, _⟩
      have hn1 : 1 ≤ p.1 := hV1.trans (Finset.mem_Ico.mp (hD_sub ℓ hℓ hnD)).1
      exact Finset.mem_filter.mpr ⟨hnD, (den_dvd_of_ratFreq_eq hn1 hpξ).1⟩
    have hinj_fst : Set.InjOn Prod.fst (F_p : Set (ℕ × ℤ)) := by
      rintro ⟨n₁, r₁⟩ hp₁ ⟨n₂, r₂⟩ hp₂ heq
      dsimp at heq; subst heq
      have h₁ := (Finset.mem_filter.mp hp₁).2
      have h₂ := (Finset.mem_filter.mp hp₂).2
      have hn1 : 1 ≤ n₁ := hV1.trans
        (Finset.mem_Ico.mp (hD_sub ℓ hℓ (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1)).1
      rw [ratFreq_inj_snd hn1 (h₁.trans h₂.symm)]
    dsimp [coeff]
    calc ‖∑ p ∈ F_p, g p.1 * ((p.1 : ℂ)⁻¹ * ker (ξ : ℝ))‖
        ≤ ∑ p ∈ F_p, ‖ker (ξ : ℝ)‖ * (‖g p.1‖ / (p.1 : ℝ)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
          rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
          exact le_of_eq (by ring)
      _ = ‖ker (ξ : ℝ)‖ * ∑ n ∈ F_p.image Prod.fst, ‖g n‖ / (n : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_image (f := fun n : ℕ ↦ ‖g n‖ / (n : ℝ)) hinj_fst]
      _ ≤ ‖ker (ξ : ℝ)‖ * ∑ n ∈ (D ℓ).filter (fun n ↦ ξ.den ∣ n), ‖g n‖ / (n : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_fst fun _ _ _ ↦ by positivity)
            (norm_nonneg _)
  set ξ₀ : ℚ := (a : ℚ) / (q : ℚ)
  have hcoeff_ξ₀ : ∀ ℓ ∈ Λ,
      ‖coeff ℓ ξ₀‖ ≤ Δ * ∑ n ∈ (D ℓ).filter (fun n ↦ q ∣ n), ‖g n‖ / (n : ℝ) := by
    intro ℓ hℓ
    let F_p := (D ℓ ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun p ↦ ratFreq α p = ξ₀)
    have hsub_fst : F_p.image Prod.fst ⊆ (D ℓ).filter (fun n ↦ q ∣ n) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpP, hpξ⟩
      rcases Finset.mem_product.mp hpP with ⟨hnD, _⟩
      have hn1 : 1 ≤ p.1 := hV1.trans (Finset.mem_Ico.mp (hD_sub ℓ hℓ hnD)).1
      exact Finset.mem_filter.mpr ⟨hnD, dvd_of_ratFreq_eq_div hn1 hq1 hcop hpξ⟩
    have hinj_fst : Set.InjOn Prod.fst (F_p : Set (ℕ × ℤ)) := by
      rintro ⟨n₁, r₁⟩ hp₁ ⟨n₂, r₂⟩ hp₂ heq
      dsimp at heq; subst heq
      have h₁ := (Finset.mem_filter.mp hp₁).2
      have h₂ := (Finset.mem_filter.mp hp₂).2
      have hn1 : 1 ≤ n₁ := hV1.trans
        (Finset.mem_Ico.mp (hD_sub ℓ hℓ (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1)).1
      rw [ratFreq_inj_snd hn1 (h₁.trans h₂.symm)]
    have hker_le : ‖ker (ξ₀ : ℝ)‖ ≤ Δ := norm_integral_stdExp_le hΔ_pos.le _
    dsimp [coeff]
    calc ‖∑ p ∈ F_p, g p.1 * ((p.1 : ℂ)⁻¹ * ker (ξ₀ : ℝ))‖
        ≤ ∑ p ∈ F_p, Δ * (‖g p.1‖ / (p.1 : ℝ)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
          rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
          calc ‖g p.1‖ * ((p.1 : ℝ)⁻¹ * ‖ker (ξ₀ : ℝ)‖)
              = ‖ker (ξ₀ : ℝ)‖ * (‖g p.1‖ / (p.1 : ℝ)) := by ring
            _ ≤ Δ * (‖g p.1‖ / (p.1 : ℝ)) :=
                mul_le_mul_of_nonneg_right hker_le (by positivity)
      _ = Δ * ∑ n ∈ F_p.image Prod.fst, ‖g n‖ / (n : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_image (f := fun n : ℕ ↦ ‖g n‖ / (n : ℝ)) hinj_fst]
      _ ≤ Δ * ∑ n ∈ (D ℓ).filter (fun n ↦ q ∣ n), ‖g n‖ / (n : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_fst fun _ _ _ ↦ by positivity) hΔ_pos.le
  let Q_sh : ℕ → Finset ℚ := fun j ↦
    Q_V.filter (fun ξ ↦ ¬ ξ = ξ₀ ∧ 2 ^ j ≤ ξ.den ∧ ξ.den < 2 ^ (j + 1))
  have hbiU_Q : (Finset.range (J_V + 1)).biUnion Q_sh = Q_V.filter (fun ξ ↦ ¬ ξ = ξ₀) := by
    ext ξ
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Q_sh]
    constructor
    · rintro ⟨_, _, hξQ, hne, _, _⟩; exact ⟨hξQ, hne⟩
    · rintro ⟨hξQ, hne⟩
      obtain ⟨_, hd_lt, _⟩ := hQ_den ξ hξQ
      set j := Nat.log 2 ξ.den
      have hj_le : j ≤ J_V :=
        (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr
          ((Nat.pow_log_le_self 2 ξ.den_ne_zero).trans hd_lt.le)
      exact ⟨j, by omega, hξQ, hne, Nat.pow_log_le_self 2 ξ.den_ne_zero,
        (Nat.log_lt_iff_lt_pow one_lt_two ξ.den_ne_zero).mp (lt_add_one j)⟩
  have hdisj_Q : (Finset.range (J_V + 1) : Set ℕ).PairwiseDisjoint Q_sh := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ξ h₁ h₂
    rcases (Finset.mem_filter.mp h₁).2 with ⟨_, hlo₁, hhi₁⟩
    rcases (Finset.mem_filter.mp h₂).2 with ⟨_, hlo₂, hhi₂⟩
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right two_pos hlt
      omega
    · exact hne rfl
    · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right two_pos hgt
      omega
  have hshell_split : ∀ ℓ ∈ Λ,
      (∫ t in N..(2 * N), ‖∑ n ∈ D ℓ, g n * F_main n t‖ ^ 2) ≤
        2 * N * ‖coeff ℓ ξ₀‖ ^ 2 +
        2 * L * ∑ j ∈ Finset.range (J_V + 1),
          ∫ t in N..(2 * N), ‖∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2 := by
    intro ℓ hℓ
    have hint_lhs : IntervalIntegrable (fun t ↦ ‖∑ n ∈ D ℓ, g n * F_main n t‖ ^ 2)
        volume N (2 * N) := by
      have hc : Continuous fun t : ℝ ↦
          ‖∑ ξ ∈ Q_V, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2 := by fun_prop
      exact (hc.congr fun t ↦ by rw [hmain_eq ℓ hℓ t]).intervalIntegrable N (2 * N)
    have hint_sh : ∀ j ∈ Finset.range (J_V + 1), IntervalIntegrable
        (fun t ↦ ‖∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2) volume N (2 * N) :=
      fun j _ ↦ (by fun_prop : Continuous fun t : ℝ ↦
        ‖∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2).intervalIntegrable N (2 * N)
    have hint_rhs2 : IntervalIntegrable (fun t ↦
        2 * L * ∑ j ∈ Finset.range (J_V + 1),
          ‖∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2) volume N (2 * N) :=
      ((show (fun t ↦ ∑ j ∈ Finset.range (J_V + 1),
        ‖∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2) =
        ∑ j ∈ Finset.range (J_V + 1), fun t ↦
          ‖∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2 by ext t; simp) ▸
        IntervalIntegrable.sum _ hint_sh).const_mul (2 * L)
    have hint_rhs : IntervalIntegrable (fun t ↦ 2 * ‖coeff ℓ ξ₀‖ ^ 2 +
        2 * L * ∑ j ∈ Finset.range (J_V + 1),
          ‖∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2) volume N (2 * N) :=
      intervalIntegrable_const.add hint_rhs2
    have hpt : ∀ t ∈ Set.Icc N (2 * N),
        ‖∑ n ∈ D ℓ, g n * F_main n t‖ ^ 2 ≤
          2 * ‖coeff ℓ ξ₀‖ ^ 2 +
          2 * L * ∑ j ∈ Finset.range (J_V + 1),
            ‖∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2 := by
      intro t _
      have hsplit0 := (Finset.sum_filter_add_sum_filter_not Q_V (fun ξ ↦ ξ = ξ₀)
        (fun ξ ↦ coeff ℓ ξ * stdExp (-(ξ : ℝ) * t))).symm
      rw [hmain_eq ℓ hℓ t, hsplit0]
      set S_eq : ℂ := ∑ ξ ∈ Q_V.filter (fun ξ ↦ ξ = ξ₀), coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)
      set S_ne : ℂ := ∑ ξ ∈ Q_V.filter (fun ξ ↦ ¬ ξ = ξ₀), coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)
      have h0_le : ‖S_eq‖ ≤ ‖coeff ℓ ξ₀‖ := by
        dsimp [S_eq]
        by_cases hmem0 : ξ₀ ∈ Q_V
        · have heq : Q_V.filter (fun ξ ↦ ξ = ξ₀) = {ξ₀} := by
            ext ξ; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmem0, h⟩⟩
          rw [heq, Finset.sum_singleton, norm_mul, norm_stdExp, mul_one]
        · have heq : Q_V.filter (fun ξ ↦ ξ = ξ₀) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro ξ hξ h; exact hmem0 (h ▸ hξ)
          rw [heq, Finset.sum_empty, norm_zero]; exact norm_nonneg _
      have hrest_eq : S_ne =
          ∑ j ∈ Finset.range (J_V + 1), ∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t) := by
        dsimp [S_ne]
        rw [← Finset.sum_biUnion hdisj_Q, hbiU_Q]
      have hcs_j : ‖S_ne‖ ^ 2 ≤ L * ∑ j ∈ Finset.range (J_V + 1),
          ‖∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2 := by
        rw [hrest_eq]
        calc ‖∑ j ∈ Finset.range (J_V + 1),
                ∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2
            ≤ (#(Finset.range (J_V + 1)) : ℝ) * ∑ j ∈ Finset.range (J_V + 1),
                ‖∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2 :=
              (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
                (sq_sum_le_card_mul_sum_sq_aux _ _)
          _ ≤ L * ∑ j ∈ Finset.range (J_V + 1),
                ‖∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2 := by
              rw [Finset.card_range]
              exact mul_le_mul_of_nonneg_right hJV_L (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsq2 : ‖S_eq + S_ne‖ ^ 2 ≤ 2 * ‖S_eq‖ ^ 2 + 2 * ‖S_ne‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le S_eq S_ne) 2
        have hdiff : 0 ≤ (‖S_eq‖ - ‖S_ne‖) ^ 2 := sq_nonneg _
        have hexp : (‖S_eq‖ + ‖S_ne‖) ^ 2 + (‖S_eq‖ - ‖S_ne‖) ^ 2 =
            2 * ‖S_eq‖ ^ 2 + 2 * ‖S_ne‖ ^ 2 := by ring
        linarith
      have h0_sq : ‖S_eq‖ ^ 2 ≤ ‖coeff ℓ ξ₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0_le 2
      linarith
    calc ∫ t in N..(2 * N), ‖∑ n ∈ D ℓ, g n * F_main n t‖ ^ 2
        ≤ ∫ t in N..(2 * N), (2 * ‖coeff ℓ ξ₀‖ ^ 2 +
            2 * L * ∑ j ∈ Finset.range (J_V + 1),
              ‖∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith) hint_lhs hint_rhs hpt
      _ = 2 * N * ‖coeff ℓ ξ₀‖ ^ 2 +
            2 * L * ∑ j ∈ Finset.range (J_V + 1),
              ∫ t in N..(2 * N), ‖∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2 := by
          rw [intervalIntegral.integral_add intervalIntegrable_const hint_rhs2,
            intervalIntegral.integral_const, smul_eq_mul,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint_sh]
          ring
  let μ : ℕ → ℝ := fun v ↦
    ∑ ℓ ∈ Λ, (∑ n ∈ (D ℓ).filter (fun n ↦ v ∣ n), ‖g n‖ / (n : ℝ)) ^ 2
  have hμ_nn : ∀ v : ℕ, 0 ≤ μ v := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hμ_glob : ∀ v : ℕ, 1 ≤ v → μ v ≤ C₅ ^ 2 * (v : ℝ) ^ (-3 / 2 : ℝ) * L ^ 10 := by
    intro v hv1
    have hdisj_v : (Λ : Set ℕ).PairwiseDisjoint (fun ℓ ↦ (D ℓ).filter (fun n ↦ v ∣ n)) :=
      fun ℓ₁ h₁ ℓ₂ h₂ hne ↦ (hD_disj h₁ h₂ hne).mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)
    have hsub_v : Λ.biUnion (fun ℓ ↦ (D ℓ).filter (fun n ↦ v ∣ n)) ⊆
        (Finset.Icc 1 (2 * V)).filter (fun n ↦ v ∣ n) := by
      intro n hn
      rcases Finset.mem_biUnion.mp hn with ⟨ℓ, hℓ, hnf⟩
      rcases Finset.mem_filter.mp hnf with ⟨hnD, hdvd⟩
      have hnI := Finset.mem_Ico.mp (hD_sub ℓ hℓ hnD)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdvd⟩
    have h2V1 : 1 ≤ 2 * V := by omega
    calc μ v ≤ (∑ ℓ ∈ Λ, ∑ n ∈ (D ℓ).filter (fun n ↦ v ∣ n), ‖g n‖ / (n : ℝ)) ^ 2 :=
          sum_sq_le_sq_sum_nonneg Λ _ fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      _ = (∑ n ∈ Λ.biUnion (fun ℓ ↦ (D ℓ).filter (fun n ↦ v ∣ n)), ‖g n‖ / (n : ℝ)) ^ 2 := by
          rw [Finset.sum_biUnion hdisj_v]
      _ ≤ (∑ n ∈ (Finset.Icc 1 (2 * V)).filter (fun n ↦ v ∣ n), ‖g n‖ / (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_v fun _ _ _ ↦ by positivity) 2
      _ ≤ C₅ ^ 2 * (v : ℝ) ^ (-3 / 2 : ℝ) * (1 + Real.log (2 * V : ℕ)) ^ 10 :=
          sum_Icc_dvd_norm_div_sq_le hC₅ hC₅_bd hg h2V1 hv1
      _ ≤ C₅ ^ 2 * (v : ℝ) ^ (-3 / 2 : ℝ) * L ^ 10 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hlog2V 10) (by positivity)
          linarith [Real.log_nonneg (Nat.one_le_cast.mpr h2V1)]
  have hμ_loc : ∀ v : ℕ, 1 ≤ v →
      μ v ≤ 2 / ((v : ℝ) * (V : ℝ)) *
        ∑ n ∈ (Finset.Ico V (2 * V)).filter (fun n ↦ v ∣ n),
          (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2 := by
    intro v hv1
    have hcard_dvd : ∀ ℓ ∈ Λ,
        (#((D ℓ).filter (fun n ↦ v ∣ n)) : ℝ) ≤ 2 * (V : ℝ) / (v : ℝ) := by
      intro ℓ hℓ
      have hsub_d : ((D ℓ).filter (fun n ↦ v ∣ n)).image (fun n ↦ n / v) ⊆
          Finset.Icc 1 ((2 * V) / v) := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨n, hnf, rfl⟩
        rcases Finset.mem_filter.mp hnf with ⟨hnD, hdvd⟩
        have hnI := Finset.mem_Ico.mp (hD_sub ℓ hℓ hnD)
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hV1.trans hnI.1) hdvd) hv1,
          Nat.div_le_div_right hnI.2.le⟩
      have hinj_d : Set.InjOn (fun n ↦ n / v) ((D ℓ).filter (fun n ↦ v ∣ n)) := by
        intro n₁ h₁ n₂ h₂ heq
        dsimp at heq
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h₁).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp h₂).2, heq]
      have hcard_nat : #((D ℓ).filter (fun n ↦ v ∣ n)) ≤ (2 * V) / v := by
        calc #((D ℓ).filter (fun n ↦ v ∣ n))
            = #(((D ℓ).filter (fun n ↦ v ∣ n)).image (fun n ↦ n / v)) :=
              (Finset.card_image_of_injOn hinj_d).symm
          _ ≤ #(Finset.Icc 1 ((2 * V) / v)) := Finset.card_le_card hsub_d
          _ = (2 * V) / v := by simp
      have hmul : ((#((D ℓ).filter (fun n ↦ v ∣ n)) : ℝ)) * (v : ℝ) ≤ 2 * (V : ℝ) := by
        have hN_mul : #((D ℓ).filter (fun n ↦ v ∣ n)) * v ≤ 2 * V :=
          (Nat.mul_le_mul_right v hcard_nat).trans (Nat.div_mul_le_self _ _)
        exact_mod_cast hN_mul
      exact (le_div_iff₀ (Nat.cast_pos.mpr hv1)).mpr hmul
    have hdisj_v : (Λ : Set ℕ).PairwiseDisjoint (fun ℓ ↦ (D ℓ).filter (fun n ↦ v ∣ n)) :=
      fun ℓ₁ h₁ ℓ₂ h₂ hne ↦ (hD_disj h₁ h₂ hne).mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)
    have hsub_v : Λ.biUnion (fun ℓ ↦ (D ℓ).filter (fun n ↦ v ∣ n)) ⊆
        (Finset.Ico V (2 * V)).filter (fun n ↦ v ∣ n) := by
      intro n hn
      rcases Finset.mem_biUnion.mp hn with ⟨ℓ, hℓ, hnf⟩
      rcases Finset.mem_filter.mp hnf with ⟨hnD, hdvd⟩
      exact Finset.mem_filter.mpr ⟨hD_sub ℓ hℓ hnD, hdvd⟩
    calc μ v
        ≤ ∑ ℓ ∈ Λ, (2 / ((v : ℝ) * (V : ℝ))) *
            ∑ n ∈ (D ℓ).filter (fun n ↦ v ∣ n), ‖g n‖ ^ 2 := by
          refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          calc (∑ n ∈ (D ℓ).filter (fun n ↦ v ∣ n), ‖g n‖ / (n : ℝ)) ^ 2
              ≤ (#((D ℓ).filter (fun n ↦ v ∣ n)) : ℝ) *
                  ∑ n ∈ (D ℓ).filter (fun n ↦ v ∣ n), (‖g n‖ / (n : ℝ)) ^ 2 :=
                sq_sum_le_card_mul_sum_sq_aux _ _
            _ ≤ (2 * (V : ℝ) / (v : ℝ)) *
                  ∑ n ∈ (D ℓ).filter (fun n ↦ v ∣ n), ‖g n‖ ^ 2 / (V : ℝ) ^ 2 := by
                refine mul_le_mul (hcard_dvd ℓ hℓ) (Finset.sum_le_sum fun n hnf ↦ ?_)
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
                rw [div_pow]
                have hnV : (V : ℝ) ≤ (n : ℝ) := by
                  exact_mod_cast (Finset.mem_Ico.mp (hD_sub ℓ hℓ (Finset.mem_filter.mp hnf).1)).1
                exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
                  (pow_le_pow_left₀ (by positivity) hnV 2)
            _ = (2 / ((v : ℝ) * (V : ℝ))) *
                  ∑ n ∈ (D ℓ).filter (fun n ↦ v ∣ n), ‖g n‖ ^ 2 := by
                rw [← Finset.sum_div]
                have hv0 : (v : ℝ) ≠ 0 := by positivity
                have hV0 : (V : ℝ) ≠ 0 := by positivity
                field_simp [hv0, hV0]
      _ = (2 / ((v : ℝ) * (V : ℝ))) *
            ∑ n ∈ Λ.biUnion (fun ℓ ↦ (D ℓ).filter (fun n ↦ v ∣ n)), ‖g n‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_biUnion hdisj_v]
      _ ≤ (2 / ((v : ℝ) * (V : ℝ))) *
            ∑ n ∈ (Finset.Ico V (2 * V)).filter (fun n ↦ v ∣ n),
              (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_v fun _ _ _ ↦ sq_nonneg _).trans
            (Finset.sum_le_sum fun n hnf ↦ ?_)
          have hn1 : 1 ≤ n := hV1.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hnf).1).1
          exact pow_le_pow_left₀ (norm_nonneg _) (hg n hn1) 2
  have hpiece_A : (∑ ℓ ∈ Λ, 2 * N * ‖coeff ℓ ξ₀‖ ^ 2) ≤ 2 * C₅ ^ 2 * L ^ 10 * rfmvMaj Δ N U q := by
    have hqrpow : (q : ℝ) ^ (-3 / 2 : ℝ) ≤ (q : ℝ) ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hqR (by norm_num)
    calc ∑ ℓ ∈ Λ, 2 * N * ‖coeff ℓ ξ₀‖ ^ 2
        ≤ ∑ ℓ ∈ Λ, 2 * N * Δ ^ 2 *
            (∑ n ∈ (D ℓ).filter (fun n ↦ q ∣ n), ‖g n‖ / (n : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          have h := pow_le_pow_left₀ (norm_nonneg _) (hcoeff_ξ₀ ℓ hℓ) 2
          calc 2 * N * ‖coeff ℓ ξ₀‖ ^ 2
              ≤ 2 * N * (Δ * ∑ n ∈ (D ℓ).filter (fun n ↦ q ∣ n), ‖g n‖ / (n : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_left h (by positivity)
            _ = 2 * N * Δ ^ 2 *
                  (∑ n ∈ (D ℓ).filter (fun n ↦ q ∣ n), ‖g n‖ / (n : ℝ)) ^ 2 := by ring
      _ = 2 * N * Δ ^ 2 * μ q := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * N * Δ ^ 2 * (C₅ ^ 2 * (q : ℝ) ^ (-3 / 2 : ℝ) * L ^ 10) :=
          mul_le_mul_of_nonneg_left (hμ_glob q hq1) (by positivity)
      _ ≤ 2 * N * Δ ^ 2 * (C₅ ^ 2 * (q : ℝ) ^ (-1 / 2 : ℝ) * L ^ 10) := by gcongr
      _ = 2 * C₅ ^ 2 * L ^ 10 * (Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ))) := by ring
      _ ≤ 2 * C₅ ^ 2 * L ^ 10 * rfmvMaj Δ N U q := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp [rfmvMaj]
          linarith [show 0 ≤ Δ * N * ((q : ℝ) * Δ) ^ (1 / 2 : ℝ) + Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3 by
            positivity]
  have hpiece_B : ∀ j ∈ Finset.range (J_V + 1),
      (∑ ℓ ∈ Λ, ∫ t in N..(2 * N),
        ‖∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2) ≤
        8192 * (1 + C₅ ^ 2) * L ^ 51 * rfmvMaj Δ N U q := by
    intro j _
    by_cases hQ_emp : Q_sh j = ∅
    · simp only [hQ_emp, Finset.sum_empty, norm_zero, zero_pow two_ne_zero,
        intervalIntegral.integral_zero, Finset.sum_const_zero]
      positivity
    · obtain ⟨ξ_wit, hξ_wit⟩ := Finset.nonempty_iff_ne_empty.mpr hQ_emp
      set W : ℕ := 2 ^ j
      have hW1 : 1 ≤ W := Nat.one_le_two_pow
      have hWV : W < 2 * V :=
        (Finset.mem_filter.mp hξ_wit).2.2.1.trans_lt
          (hQ_den ξ_wit (Finset.mem_filter.mp hξ_wit).1).2.1
      have hsp : (Q_sh j : Set ℚ).Pairwise
          fun ξ₁ ξ₂ ↦ (4 * (W : ℝ) ^ 2)⁻¹ ≤ |-(ξ₁ : ℝ) - -(ξ₂ : ℝ)| := by
        intro ξ₁ h₁ ξ₂ h₂ hne
        have hd₁_lt : (ξ₁.den : ℝ) < 2 * (W : ℝ) := by
          have := (Finset.mem_filter.mp h₁).2.2.2; rw [pow_succ'] at this; exact_mod_cast this
        have hd₂_lt : (ξ₂.den : ℝ) < 2 * (W : ℝ) := by
          have := (Finset.mem_filter.mp h₂).2.2.2; rw [pow_succ'] at this; exact_mod_cast this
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
        rw [show -(ξ₁ : ℝ) - -(ξ₂ : ℝ) = -((ξ₁ : ℝ) - (ξ₂ : ℝ)) by ring, abs_neg]
        exact (inv_strictAnti₀ hpos_prod hprod_lt).le.trans hinv
      calc ∑ ℓ ∈ Λ, ∫ t in N..(2 * N),
              ‖∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2
          ≤ ∑ ℓ ∈ Λ, (N + 4 * (W : ℝ) ^ 2) * ∑ ξ ∈ Q_sh j,
              ‖ker (ξ : ℝ)‖ ^ 2 *
                (∑ n ∈ (D ℓ).filter (fun n ↦ ξ.den ∣ n), ‖g n‖ / (n : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
            have hmv := integral_norm_sum_stdExp_sq_le (Q_sh j)
              (f := fun ξ : ℚ ↦ -(ξ : ℝ)) (δ := (4 * (W : ℝ) ^ 2)⁻¹)
              (by positivity) hsp (coeff ℓ) (by linarith : N ≤ 2 * N)
            rw [show 2 * N - N + ((4 * (W : ℝ) ^ 2)⁻¹)⁻¹ = N + 4 * (W : ℝ) ^ 2 by
              rw [inv_inv]; ring] at hmv
            refine hmv.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ ↦ ?_)
              (by positivity))
            exact (pow_le_pow_left₀ (norm_nonneg _) (hcoeff_bd ℓ hℓ ξ) 2).trans_eq (by ring)
        _ = (N + 4 * (W : ℝ) ^ 2) * ∑ ξ ∈ Q_sh j, ‖ker (ξ : ℝ)‖ ^ 2 * μ ξ.den := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
            dsimp [μ]; rw [Finset.mul_sum]
        _ ≤ 8192 * (1 + C₅ ^ 2) * L ^ 51 * rfmvMaj Δ N U q := by
            have hsh := dyadic_rat_shell_weighted_sum_le (S := Q_sh j) hC₅ hq1 hα hqΔ hΔN hΔU
              hV1 hV_NU hW1 hWV hlogRV_raw
              (fun ξ hξ ↦ (Finset.mem_filter.mp hξ).2.1)
              (fun ξ hξ ↦ ⟨(Finset.mem_filter.mp hξ).2.2.1,
                by have := (Finset.mem_filter.mp hξ).2.2.2; rwa [pow_succ'] at this⟩)
              (fun ξ hξ ↦ (hQ_den ξ (Finset.mem_filter.mp hξ).1).2.2)
              hμ_nn (fun v hv1 ↦ hL_def.symm ▸ hμ_glob v hv1) hμ_loc
            rw [hL_def] at hsh
            exact hsh
  have hL10_53 : L ^ 10 ≤ L ^ 53 := pow_le_pow_right₀ hL1 (by omega)
  have hL25_53 : L ^ 25 ≤ L ^ 53 := pow_le_pow_right₀ hL1 (by omega)
  have hmain_total : (∑ ℓ ∈ Λ, 2 * ∫ t in N..(2 * N), ‖∑ n ∈ D ℓ, g n * F_main n t‖ ^ 2) ≤
      32772 * (1 + C₅ ^ 2) * L ^ 53 * rfmvMaj Δ N U q := by
    calc ∑ ℓ ∈ Λ, 2 * ∫ t in N..(2 * N), ‖∑ n ∈ D ℓ, g n * F_main n t‖ ^ 2
        ≤ ∑ ℓ ∈ Λ, 2 * (2 * N * ‖coeff ℓ ξ₀‖ ^ 2 +
            2 * L * ∑ j ∈ Finset.range (J_V + 1),
              ∫ t in N..(2 * N), ‖∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2) :=
          Finset.sum_le_sum fun ℓ hℓ ↦ mul_le_mul_of_nonneg_left (hshell_split ℓ hℓ) zero_le_two
      _ = 2 * (∑ ℓ ∈ Λ, 2 * N * ‖coeff ℓ ξ₀‖ ^ 2) +
            4 * L * ∑ j ∈ Finset.range (J_V + 1), ∑ ℓ ∈ Λ,
              ∫ t in N..(2 * N), ‖∑ ξ ∈ Q_sh j, coeff ℓ ξ * stdExp (-(ξ : ℝ) * t)‖ ^ 2 := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [Finset.sum_comm (s := Λ)]; ring
      _ ≤ 2 * (2 * C₅ ^ 2 * L ^ 10 * rfmvMaj Δ N U q) +
            4 * L * ∑ _j ∈ Finset.range (J_V + 1),
              (8192 * (1 + C₅ ^ 2) * L ^ 51 * rfmvMaj Δ N U q) :=
          add_le_add (mul_le_mul_of_nonneg_left hpiece_A zero_le_two)
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpiece_B) (by positivity))
      _ = 4 * C₅ ^ 2 * L ^ 10 * rfmvMaj Δ N U q +
            4 * L * ((J_V + 1 : ℕ) : ℝ) * (8192 * (1 + C₅ ^ 2) * L ^ 51 * rfmvMaj Δ N U q) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ 4 * (1 + C₅ ^ 2) * L ^ 53 * rfmvMaj Δ N U q +
            32768 * (1 + C₅ ^ 2) * L ^ 53 * rfmvMaj Δ N U q := by
          refine add_le_add ?_ ?_
          · calc 4 * C₅ ^ 2 * L ^ 10 * rfmvMaj Δ N U q
                = (4 * C₅ ^ 2) * (L ^ 10 * rfmvMaj Δ N U q) := by ring
              _ ≤ (4 * (1 + C₅ ^ 2)) * (L ^ 10 * rfmvMaj Δ N U q) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = 4 * (1 + C₅ ^ 2) * L ^ 10 * rfmvMaj Δ N U q := by ring
              _ ≤ 4 * (1 + C₅ ^ 2) * L ^ 53 * rfmvMaj Δ N U q :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hL10_53 (by positivity)) hMik_pos.le
          · calc 4 * L * ((J_V + 1 : ℕ) : ℝ) *
                    (8192 * (1 + C₅ ^ 2) * L ^ 51 * rfmvMaj Δ N U q)
                ≤ 4 * L * L * (8192 * (1 + C₅ ^ 2) * L ^ 51 * rfmvMaj Δ N U q) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hJV_L (by positivity)) (by positivity)
              _ = 32768 * (1 + C₅ ^ 2) * L ^ 53 * rfmvMaj Δ N U q := by ring
      _ = 32772 * (1 + C₅ ^ 2) * L ^ 53 * rfmvMaj Δ N U q := by ring
  have htail_up : 960 * L ^ 25 * rfmvMaj Δ N U q ≤
      960 * (1 + C₅ ^ 2) * L ^ 53 * rfmvMaj Δ N U q := by
    calc 960 * L ^ 25 * rfmvMaj Δ N U q ≤ 960 * L ^ 53 * rfmvMaj Δ N U q :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL25_53 (by positivity)) hMik_pos.le
      _ = (960 * 1) * (L ^ 53 * rfmvMaj Δ N U q) := by ring
      _ ≤ (960 * (1 + C₅ ^ 2)) * (L ^ 53 * rfmvMaj Δ N U q) :=
          mul_le_mul_of_nonneg_right (by linarith [sq_nonneg C₅]) (by positivity)
      _ = 960 * (1 + C₅ ^ 2) * L ^ 53 * rfmvMaj Δ N U q := by ring
  calc ∑ ℓ ∈ Λ, ∫ t in N..(2 * N),
          ‖∑ n ∈ D ℓ, g n *
            ∑ m ∈ Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n), stdExp (α * ((m * n : ℕ) : ℝ))‖ ^ 2
      ≤ (∑ ℓ ∈ Λ, 2 * ∫ t in N..(2 * N), ‖∑ n ∈ D ℓ, g n * F_main n t‖ ^ 2) +
          (∑ ℓ ∈ Λ,
            2 * ((∑ n ∈ D ℓ, ‖g n‖ ^ 2) * ∑ n ∈ D ℓ, 2 * (N + 2 * (n : ℝ)) / (R : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun ℓ hℓ ↦
          block_unclipped_le_main_add_tail hΔ_pos hN0 hV1 hR1 (hD_sub ℓ hℓ)
    _ ≤ 32772 * (1 + C₅ ^ 2) * L ^ 53 * rfmvMaj Δ N U q +
          960 * (1 + C₅ ^ 2) * L ^ 53 * rfmvMaj Δ N U q :=
        add_le_add hmain_total (htail_sum.trans htail_up)
    _ = (33732 * (1 + C₅ ^ 2)) * (L ^ 53 * rfmvMaj Δ N U q) := by ring
    _ ≤ (65536 * (1 + C₅ ^ 2)) * (L ^ 53 * rfmvMaj Δ N U q) :=
        mul_le_mul_of_nonneg_right (by linarith [sq_nonneg C₅]) (by positivity)
    _ = 65536 * (1 + C₅ ^ 2) * L ^ 53 * rfmvMaj Δ N U q := by ring

end CircleMethod
