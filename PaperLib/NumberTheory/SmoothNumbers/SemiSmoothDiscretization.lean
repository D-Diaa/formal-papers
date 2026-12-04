module

public import PaperLib.NumberTheory.SmoothNumbers.SemiSmoothLattice

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Semi-Smooth Counting Discretization and Simplex Approximation

This module provides the Riemann--Stieltjes discretization bound comparing discrete prime-sum
simplex sums `Nat.SemiSmoothInternal.discreteSimplex` with Friedlander's continuous iterated
simplex integrals `friedlanderSimplexAux`, completing the discretization pipeline for
Friedlander's quantitative semi-smooth counting asymptotic (`Friedlander 1976`, Theorem 1(B))
on top of `PaperLib.NumberTheory.SmoothNumbers.SemiSmoothLattice`.

## Main declarations

- `Nat.SemiSmoothInternal.abs_discreteSimplex_sub_friedlanderSimplexAux_le`: quantitative
  comparison between discrete simplex sums and `friedlanderSimplexAux`
-/

@[expose] public section

open Filter Finset MeasureTheory intervalIntegral
open scoped Topology

/-! ### Riemann--Stieltjes Discretization of Iterated Simplex Integrals -/

section SemiSmoothDiscretization

open Nat.SemiSmoothInternal

private lemma primesLE_sdiff_eq_Ioc (a b : ℕ) :
    Nat.primesLE b \ Nat.primesLE a = (Finset.Ioc a b).filter Nat.Prime := by
  ext p; simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨fun ⟨⟨hpb, hp⟩, hnot⟩ ↦ ⟨⟨by_contra fun hle ↦ hnot ⟨by omega, hp⟩, hpb⟩, hp⟩,
    fun ⟨⟨hap, hpb⟩, hp⟩ ↦ ⟨⟨hpb, hp⟩, fun h ↦ by omega⟩⟩

private lemma sum_Ioc_filter_prime_inv_eq_sub' {a b : ℝ} (hab : a ≤ b) :
    (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ))) =
      EulerProduct.mertensSecondSum b - EulerProduct.mertensSecondSum a := by
  rw [EulerProduct.mertensSecondSum_eq b, EulerProduct.mertensSecondSum_eq a]
  have hsub : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊b⌋₊ := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans (Nat.floor_mono hab), hp.2⟩
  rw [← Finset.sum_sdiff hsub, primesLE_sdiff_eq_Ioc]; ring

private lemma friedlanderSimplexAux_le {u v : ℝ} (hu : 1 < u) (huv : u < v) :
    ∀ (m : ℕ) (s : ℝ), friedlanderSimplexAux (m + 1) u v s ≤ v * (Real.log (v / u)) ^ m := by
  have hu0 : 0 < u := zero_lt_one.trans hu; have hv0 : 0 < v := hu0.trans huv
  have huv_le : 1 / v ≤ 1 / u := one_div_le_one_div_of_le hu0 huv.le
  intro m; induction m with
  | zero =>
    intro s; rw [Nat.zero_add, friedlanderSimplexAux_one, pow_zero, mul_one]
    split_ifs with h
    · exact (one_div_le ((one_div_pos.mpr hv0).trans h.1) hv0).mpr h.1.le
    · exact hv0.le
  | succ m ih =>
    intro s; rw [friedlanderSimplexAux_add_two]
    have hcont : ContinuousOn (fun t : ℝ ↦ (v * (Real.log (v / u)) ^ m) * t⁻¹)
        (Set.Icc (1 / v) (1 / u)) := continuousOn_const.mul
      (continuousOn_inv₀.mono fun t ht ↦ ((one_div_pos.mpr hv0).trans_le ht.1).ne')
    refine (intervalIntegral.integral_mono_on huv_le
      (intervalIntegrable_friedlanderSimplexAux (m + 1) (by omega) hu huv)
      (hcont.intervalIntegrable_of_Icc huv_le) fun t ht ↦ ?_).trans_eq ?_
    · rw [one_div, mul_comm _ (t⁻¹)]
      exact mul_le_mul_of_nonneg_left (ih (s + t))
        (inv_nonneg.mpr ((one_div_pos.mpr hv0).le.trans ht.1))
    · rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos (one_div_pos.mpr hv0) (one_div_pos.mpr hu0),
        show (1 / u) / (1 / v) = v / u by field_simp [hu0.ne', hv0.ne'], pow_succ]; ring

private lemma intervalIntegral_indicator_Icc_le {x y a δ c : ℝ} (hxy : x ≤ y) (hδ : 0 ≤ δ)
    (hc : 0 ≤ c) :
    ∫ t in x..y, (Set.Icc a (a + δ)).indicator (fun _ ↦ c) t ≤ c * δ := by
  let f : ℝ → ℝ := (Set.Icc a (a + δ)).indicator (fun _ ↦ c)
  have hf_int : Integrable f volume := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (C := c) (hs := measure_Icc_lt_top.ne))
  calc ∫ t in x..y, f t = ∫ t in Set.Ioc x y, f t := intervalIntegral.integral_of_le hxy
    _ ≤ ∫ t, f t := MeasureTheory.setIntegral_le_integral hf_int
        (ae_of_all _ fun t ↦ Set.indicator_nonneg (fun _ _ ↦ hc) t)
    _ = c * δ := by
        rw [MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const,
          Measure.real_def, Real.volume_Icc, smul_eq_mul, ENNReal.toReal_ofReal (by linarith)]
        ring

private lemma abs_friedlanderSimplexAux_sub_le {u v : ℝ} (hu : 1 < u) (huv : u < v) :
    ∀ (m : ℕ) (s₁ s₂ : ℝ),
      |friedlanderSimplexAux (m + 2) u v s₁ - friedlanderSimplexAux (m + 2) u v s₂| ≤
        3 * v ^ 3 * (Real.log (v / u)) ^ m * |s₁ - s₂| := by
  have hu0 : 0 < u := zero_lt_one.trans hu; have hv0 : 0 < v := hu0.trans huv
  have huv_le : 1 / v ≤ 1 / u := one_div_le_one_div_of_le hu0 huv.le
  have htwo : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ →
      |friedlanderSimplexAux 2 u v s₁ - friedlanderSimplexAux 2 u v s₂| ≤
        3 * v ^ 3 * (s₂ - s₁) := by
    intro s₁ s₂ hs; set δ : ℝ := s₂ - s₁; have hδ : 0 ≤ δ := sub_nonneg.mpr hs
    let I₁ := Set.Icc (1 - s₂ - 1 / v) (1 - s₂ - 1 / v + δ)
    let I₂ := Set.Icc (1 - s₂ - 1 / u) (1 - s₂ - 1 / u + δ)
    let g : ℝ → ℝ := fun t ↦
      v ^ 3 * δ + I₁.indicator (fun _ ↦ v ^ 2) t + I₂.indicator (fun _ ↦ v ^ 2) t
    have hi1 := intervalIntegrable_friedlanderSimplexAux 1 le_rfl hu huv (s := s₁)
    have hi2 := intervalIntegrable_friedlanderSimplexAux 1 le_rfl hu huv (s := s₂)
    have hiI : ∀ a : ℝ,
        IntervalIntegrable ((Set.Icc a (a + δ)).indicator (fun _ ↦ v ^ 2)) volume (1 / v) (1 / u) :=
      fun a ↦ ((integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (C := v ^ 2) (hs := measure_Icc_lt_top.ne))).intervalIntegrable
    have hiI₁ := hiI (1 - s₂ - 1 / v); have hiI₂ := hiI (1 - s₂ - 1 / u)
    have hpt : ∀ t ∈ Set.Icc (1 / v) (1 / u),
        |(1 / t) * friedlanderSimplexAux 1 u v (s₁ + t) -
          (1 / t) * friedlanderSimplexAux 1 u v (s₂ + t)| ≤ g t := by
      intro t ht; have ht_pos : 0 < t := (one_div_pos.mpr hv0).trans_le ht.1
      have h1t_le : 1 / t ≤ v := (one_div_le ht_pos hv0).mpr ht.1
      have hi1_nn : 0 ≤ I₁.indicator (fun _ ↦ v ^ 2) t :=
        Set.indicator_nonneg (fun _ _ ↦ by positivity) t
      have hi2_nn : 0 ≤ I₂.indicator (fun _ ↦ v ^ 2) t :=
        Set.indicator_nonneg (fun _ _ ↦ by positivity) t
      rw [friedlanderSimplexAux_one, friedlanderSimplexAux_one]
      by_cases h1 : 1 / v < 1 - (s₁ + t) ∧ 1 - (s₁ + t) ≤ 1 / u <;>
        by_cases h2 : 1 / v < 1 - (s₂ + t) ∧ 1 - (s₂ + t) ≤ 1 / u
      · rw [ite_eq_left h1, ite_eq_left h2]
        have hd1 : 0 < 1 - (s₁ + t) := (one_div_pos.mpr hv0).trans h1.1
        have hd2 : 0 < 1 - (s₂ + t) := (one_div_pos.mpr hv0).trans h2.1
        have heq : (1 / t) * (1 / (1 - (s₁ + t))) - (1 / t) * (1 / (1 - (s₂ + t))) =
            -((1 / t) * (1 / (1 - (s₁ + t))) * (1 / (1 - (s₂ + t))) * δ) := by
          dsimp [δ]; field_simp [ht_pos.ne', hd1.ne', hd2.ne']; ring
        have h3 : (1 / t) * (1 / (1 - (s₁ + t))) * (1 / (1 - (s₂ + t))) ≤ v ^ 3 :=
          (mul_le_mul (mul_le_mul h1t_le ((one_div_le hd1 hv0).mpr h1.1.le)
            (by positivity) hv0.le) ((one_div_le hd2 hv0).mpr h2.1.le)
            (by positivity) (by positivity)).trans_eq (by ring)
        rw [heq, abs_neg, abs_of_nonneg (by positivity)]
        dsimp [g]; nlinarith [mul_le_mul_of_nonneg_right h3 hδ]
      · rw [ite_eq_left h1, ite_eq_right h2]
        have hle_v : 1 - (s₂ + t) ≤ 1 / v := by by_contra! hgt; exact h2 ⟨hgt, by linarith [h1.2]⟩
        have ht_mem : t ∈ I₁ := ⟨by linarith, by dsimp [δ]; linarith [h1.1]⟩
        have hd1 : 0 < 1 - (s₁ + t) := (one_div_pos.mpr hv0).trans h1.1
        have hval : |(1 / t) * (1 / (1 - (s₁ + t))) - (1 / t) * 0| ≤ v ^ 2 := by
          rw [mul_zero, sub_zero, abs_of_nonneg (by positivity)]
          exact (mul_le_mul h1t_le ((one_div_le hd1 hv0).mpr h1.1.le)
            (by positivity) hv0.le).trans_eq (sq v).symm
        dsimp [g]; rw [Set.indicator_of_mem ht_mem]; nlinarith [show 0 ≤ v ^ 3 * δ by positivity]
      · rw [ite_eq_right h1, ite_eq_left h2]
        have hgt_u : 1 / u < 1 - (s₁ + t) := by by_contra! hle; exact h1 ⟨by linarith [h2.1], hle⟩
        have ht_mem : t ∈ I₂ := ⟨by linarith [h2.2], by dsimp [δ]; linarith⟩
        have hd2 : 0 < 1 - (s₂ + t) := (one_div_pos.mpr hv0).trans h2.1
        have hval : |(1 / t) * 0 - (1 / t) * (1 / (1 - (s₂ + t)))| ≤ v ^ 2 := by
          rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
          exact (mul_le_mul h1t_le ((one_div_le hd2 hv0).mpr h2.1.le)
            (by positivity) hv0.le).trans_eq (sq v).symm
        dsimp [g]; rw [Set.indicator_of_mem ht_mem]; nlinarith [show 0 ≤ v ^ 3 * δ by positivity]
      · rw [ite_eq_right h1, ite_eq_right h2, mul_zero, sub_self, abs_zero]; dsimp [g]; positivity
    calc |friedlanderSimplexAux 2 u v s₁ - friedlanderSimplexAux 2 u v s₂|
        = |∫ t in (1 / v)..(1 / u), ((1 / t) * friedlanderSimplexAux 1 u v (s₁ + t) -
            (1 / t) * friedlanderSimplexAux 1 u v (s₂ + t))| := by
          rw [friedlanderSimplexAux_add_two, friedlanderSimplexAux_add_two,
            intervalIntegral.integral_sub hi1 hi2]
      _ ≤ ∫ t in (1 / v)..(1 / u), g t :=
          (intervalIntegral.abs_integral_le_integral_abs huv_le).trans
            (intervalIntegral.integral_mono_on huv_le (hi1.sub hi2).abs
              ((intervalIntegrable_const.add hiI₁).add hiI₂) hpt)
      _ = (∫ t in (1 / v)..(1 / u), v ^ 3 * δ) +
            (∫ t in (1 / v)..(1 / u), I₁.indicator (fun _ ↦ v ^ 2) t) +
            (∫ t in (1 / v)..(1 / u), I₂.indicator (fun _ ↦ v ^ 2) t) := by
          dsimp [g]; rw [intervalIntegral.integral_add (intervalIntegrable_const.add hiI₁) hiI₂,
            intervalIntegral.integral_add intervalIntegrable_const hiI₁]
      _ ≤ v ^ 3 * δ + v ^ 2 * δ + v ^ 2 * δ :=
          add_le_add (add_le_add (by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            have hlen : 1 / u - 1 / v ≤ 1 := by
              linarith [(div_lt_one hu0).mpr hu, one_div_pos.mpr hv0]
            nlinarith [mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ v ^ 3 * δ)])
            (intervalIntegral_indicator_Icc_le huv_le hδ (by positivity)))
            (intervalIntegral_indicator_Icc_le huv_le hδ (by positivity))
      _ ≤ 3 * v ^ 3 * δ := by nlinarith [show v ^ 2 ≤ v ^ 3 by nlinarith [sq_nonneg v]]
  intro m; induction m with
  | zero =>
    intro s₁ s₂; rw [Nat.zero_add, pow_zero, mul_one]
    rcases le_total s₁ s₂ with hs | hs
    · rw [abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr hs)]; exact htwo hs
    · rw [abs_of_nonneg (sub_nonneg.mpr hs), abs_sub_comm]; exact htwo hs
  | succ m ih =>
    intro s₁ s₂
    have hi1 := intervalIntegrable_friedlanderSimplexAux (m + 2) (by omega) hu huv (s := s₁)
    have hi2 := intervalIntegrable_friedlanderSimplexAux (m + 2) (by omega) hu huv (s := s₂)
    have hcont : ContinuousOn (fun t : ℝ ↦
        (3 * v ^ 3 * (Real.log (v / u)) ^ m * |s₁ - s₂|) * t⁻¹) (Set.Icc (1 / v) (1 / u)) :=
      continuousOn_const.mul
        (continuousOn_inv₀.mono fun t ht ↦ ((one_div_pos.mpr hv0).trans_le ht.1).ne')
    calc |friedlanderSimplexAux (m + 3) u v s₁ - friedlanderSimplexAux (m + 3) u v s₂|
        = |∫ t in (1 / v)..(1 / u), ((1 / t) * friedlanderSimplexAux (m + 2) u v (s₁ + t) -
            (1 / t) * friedlanderSimplexAux (m + 2) u v (s₂ + t))| := by
          rw [friedlanderSimplexAux_add_two (m + 1), friedlanderSimplexAux_add_two (m + 1),
            intervalIntegral.integral_sub hi1 hi2]
      _ ≤ ∫ t in (1 / v)..(1 / u),
            (3 * v ^ 3 * (Real.log (v / u)) ^ m * |s₁ - s₂|) * t⁻¹ := by
          refine (intervalIntegral.abs_integral_le_integral_abs huv_le).trans
            (intervalIntegral.integral_mono_on huv_le (hi1.sub hi2).abs
              (hcont.intervalIntegrable_of_Icc huv_le) fun t ht ↦ ?_)
          have ht_pos : 0 < t := (one_div_pos.mpr hv0).trans_le ht.1
          rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr ht_pos), one_div, mul_comm _ (t⁻¹)]
          exact mul_le_mul_of_nonneg_left
            (by simpa [add_sub_add_right_eq_sub] using ih (s₁ + t) (s₂ + t))
            (inv_nonneg.mpr ht_pos.le)
      _ = 3 * v ^ 3 * (Real.log (v / u)) ^ (m + 1) * |s₁ - s₂| := by
          rw [intervalIntegral.integral_const_mul,
            integral_inv_of_pos (one_div_pos.mpr hv0) (one_div_pos.mpr hu0),
            show (1 / u) / (1 / v) = v / u by field_simp [hu0.ne', hv0.ne'], pow_succ]; ring

private lemma sum_sub_mul_eq_telescoping (E G : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, (E j - E (j + 1)) * G j =
      E 0 * G 0 - E N * G N + ∑ j ∈ Finset.range N, E (j + 1) * (G (j + 1) - G j) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

private lemma sum_range_integral_eq {f : ℝ → ℝ} {b : ℕ → ℝ} (N : ℕ)
    (hmono : ∀ j < N, b (j + 1) ≤ b j) (hf : IntervalIntegrable f volume (b N) (b 0)) :
    ∑ j ∈ Finset.range N, ∫ t in (b (j + 1))..(b j), f t = ∫ t in (b N)..(b 0), f t := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hle : b (N + 1) ≤ b N := hmono N (Nat.lt_succ_self N)
    have hN0 : b N ≤ b 0 := by
      clear ih hf hle; induction N with
      | zero => exact le_rfl
      | succ k ihk => exact (hmono k (by omega)).trans (ihk fun j hj ↦ hmono j (by omega))
    have hsub : ∀ {x y : ℝ}, b (N + 1) ≤ x → x ≤ y → y ≤ b 0 →
        Set.uIcc x y ⊆ Set.uIcc (b (N + 1)) (b 0) := fun hx hxy hy ↦ by
      rw [Set.uIcc_of_le hxy, Set.uIcc_of_le (hle.trans hN0)]; exact Set.Icc_subset_Icc hx hy
    rw [Finset.sum_range_succ,
      ih (fun j hj ↦ hmono j (by omega)) (hf.mono_set (hsub hle hN0 le_rfl)),
      add_comm, intervalIntegral.integral_add_adjacent_intervals
        (hf.mono_set (hsub le_rfl hle hN0)) (hf.mono_set (hsub hle hN0 le_rfl))]

private lemma abs_sum_prime_inv_mul_sub_integral_le {u v X M₀ K : ℝ}
    (hu : 1 < u) (huv : u < v) (hX : 2 ≤ X) (hz : Real.exp 4 ≤ X ^ (1 / v))
    (hM₀ : 0 ≤ M₀) (hK : 0 ≤ K) {g : ℝ → ℝ}
    (hg_bd : ∀ t ∈ Set.Icc (1 / v) (1 / u), |g t| ≤ M₀)
    (hg_int : IntervalIntegrable (fun t : ℝ ↦ (1 / t) * g t) volume (1 / v) (1 / u))
    (bad : Finset ℕ) (hbad_sub : bad ⊆ Finset.range ⌈Real.log X⌉₊) (hbad_card : bad.card ≤ 4)
    (hg_lip : ∀ j ∈ Finset.range ⌈Real.log X⌉₊, j ∉ bad →
      ∀ t₁ ∈ Set.Icc (1 / (u + ((j + 1 : ℕ) : ℝ) * (v - u) / (⌈Real.log X⌉₊ : ℝ)))
          (1 / (u + (j : ℝ) * (v - u) / (⌈Real.log X⌉₊ : ℝ))),
      ∀ t₂ ∈ Set.Icc (1 / (u + ((j + 1 : ℕ) : ℝ) * (v - u) / (⌈Real.log X⌉₊ : ℝ)))
          (1 / (u + (j : ℝ) * (v - u) / (⌈Real.log X⌉₊ : ℝ))),
        |g t₁ - g t₂| ≤ K * |t₁ - t₂|) :
    |(∑ p ∈ (Finset.Ioc ⌊X ^ (1 / v)⌋₊ ⌊X ^ (1 / u)⌋₊).filter Nat.Prime,
          (1 / (p : ℝ)) * g (Real.log (p : ℝ) / Real.log X)) -
        ∫ t in (1 / v)..(1 / u), (1 / t) * g t| ≤
      (((∑ p ∈ (Finset.Ioc ⌊X ^ (1 / v)⌋₊ ⌊X ^ (1 / u)⌋₊).filter Nat.Prime, (1 / (p : ℝ))) +
          Real.log (v / u) + 15) * v * K + 406 * v ^ 2 * M₀) / Real.log X := by
  set z : ℝ := X ^ (1 / v); set y : ℝ := X ^ (1 / u)
  set P := (Finset.Ioc ⌊z⌋₊ ⌊y⌋₊).filter Nat.Prime
  set M := ∑ p ∈ P, (1 / (p : ℝ)); set L := Real.log (v / u); set N : ℕ := ⌈Real.log X⌉₊
  have hu0 : 0 < u := zero_lt_one.trans hu; have hv0 : 0 < v := hu0.trans huv
  have hv1 : 1 < v := hu.trans huv; have hX1 : 1 < X := one_lt_two.trans_le hX
  have hX0 : 0 < X := zero_lt_one.trans hX1; have hlX_pos : 0 < Real.log X := Real.log_pos hX1
  have hz0 : 0 < z := (Real.exp_pos 4).trans_le hz
  have hz2 : 2 ≤ z := by linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)]
  have hlz4 : 4 ≤ Real.log z := by simpa using Real.log_le_log (Real.exp_pos 4) hz
  have hlz_eq : Real.log z = Real.log X / v := by dsimp [z]; rw [Real.log_rpow hX0]; ring
  have hN_ge4 : 4 ≤ N := by
    have : (4 : ℝ) ≤ Real.log X := by
      rw [← div_mul_cancel₀ (Real.log X) hv0.ne', ← hlz_eq]; nlinarith
    exact_mod_cast (by linarith [Nat.le_ceil (Real.log X)] : (4 : ℝ) ≤ (N : ℝ))
  have hN_pos : (0 : ℝ) < N := by positivity
  have hlX_le_N : Real.log X ≤ (N : ℝ) := Nat.le_ceil _
  let r : ℕ → ℝ := fun j ↦ u + (j : ℝ) * (v - u) / (N : ℝ)
  let b : ℕ → ℝ := fun j ↦ 1 / r j; let z_pt : ℕ → ℝ := fun j ↦ X ^ (b j)
  let P_bin : ℕ → Finset ℕ := fun j ↦ (Finset.Ioc ⌊z_pt (j + 1)⌋₊ ⌊z_pt j⌋₊).filter Nat.Prime
  let E : ℕ → ℝ := fun j ↦ EulerProduct.mertensSecondSum (z_pt j) -
    Real.log (Real.log (z_pt j)) - EulerProduct.meisselMertensConstant
  let w : ℕ → ℝ := fun j ↦ ∑ p ∈ P_bin j, (1 / (p : ℝ)); let G : ℕ → ℝ := fun j ↦ g (b j)
  have hr0 : r 0 = u := by simp [r]
  have hrN : r N = v := by dsimp [r]; field_simp [hN_pos.ne']; ring
  have hb0 : b 0 = 1 / u := by simp [b, hr0]
  have hbN : b N = 1 / v := by simp [b, hrN]
  have hz_pt0 : z_pt 0 = y := by simp [z_pt, hb0, y]
  have hz_ptN : z_pt N = z := by simp [z_pt, hbN, z]
  have hr_bounds : ∀ j ≤ N, u ≤ r j ∧ r j ≤ v := fun j hj ↦ ⟨by
    dsimp [r]; linarith [show 0 ≤ (j : ℝ) * (v - u) / (N : ℝ) by positivity], by
    dsimp [r]; have : (j : ℝ) * (v - u) / (N : ℝ) ≤ v - u := (div_le_iff₀ hN_pos).mpr
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by linarith)).trans_eq (mul_comm _ _))
    linarith⟩
  have hb_lt : ∀ j, b (j + 1) < b j := fun j ↦ one_div_lt_one_div_of_lt
    (hu0.trans_le (by dsimp [r]; linarith [show 0 ≤ (j : ℝ) * (v - u) / (N : ℝ) by positivity]))
    (by dsimp [r]; push_cast; have : 0 < (v - u) / (N : ℝ) := _root_.div_pos (by linarith) hN_pos
        linarith [show ((j : ℝ) + 1) * (v - u) / (N : ℝ) =
          (j : ℝ) * (v - u) / (N : ℝ) + (v - u) / (N : ℝ) by ring])
  have hb_mono : ∀ {i j : ℕ}, i ≤ j → b j ≤ b i := fun hij ↦ by
    induction hij with | refl => exact le_rfl | step _ ih => exact (hb_lt _).le.trans ih
  have hb_range : ∀ j ≤ N, 1 / v ≤ b j ∧ b j ≤ 1 / u := fun j hj ↦
    ⟨hbN ▸ hb_mono hj, (hb_mono (Nat.zero_le j)).trans_eq hb0⟩
  have hb_pos_le : ∀ j ≤ N, 0 < b j := fun j hj ↦ (one_div_pos.mpr hv0).trans_le (hb_range j hj).1
  have hz_pt_ge : ∀ j ≤ N, z ≤ z_pt j := fun j hj ↦
    hz_ptN ▸ Real.rpow_le_rpow_of_exponent_le hX1.le (hb_mono hj)
  have hz_pt_mono : ∀ {i j : ℕ}, i ≤ j → z_pt j ≤ z_pt i :=
    fun hij ↦ Real.rpow_le_rpow_of_exponent_le hX1.le (hb_mono hij)
  have hP_part : P = (Finset.range N).biUnion P_bin := by
    ext p
    simp only [P, P_bin, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨?_, fun ⟨j, _, ⟨hp1, hp2⟩, hp⟩ ↦
      ⟨⟨(Nat.floor_mono (hz_pt_ge (j + 1) (by omega))).trans_lt hp1,
        hp2.trans (Nat.floor_mono ((hz_pt_mono (Nat.zero_le j)).trans_eq hz_pt0))⟩, hp⟩⟩
    rintro ⟨⟨hpz, hpy⟩, hp⟩
    have hS : ((Finset.range N).filter fun k ↦ ⌊z_pt (k + 1)⌋₊ < p).Nonempty := ⟨N - 1,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by rwa [Nat.sub_add_cancel (by omega : 1 ≤ N), hz_ptN]⟩⟩
    let j := ((Finset.range N).filter fun k ↦ ⌊z_pt (k + 1)⌋₊ < p).min' hS
    have hj_mem := Finset.mem_filter.mp (Finset.min'_mem _ hS)
    have hjN : j < N := Finset.mem_range.mp hj_mem.1
    refine ⟨j, hjN, ⟨hj_mem.2, ?_⟩, hp⟩
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · rw [hj0, hz_pt0]; exact hpy
    · by_contra! hgt
      have hmem : j - 1 ∈ (Finset.range N).filter fun k ↦ ⌊z_pt (k + 1)⌋₊ < p := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by rwa [Nat.sub_add_cancel hjpos]⟩
      exact absurd (Finset.min'_le _ (j - 1) hmem) (by omega)
  have hP_disj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) P_bin := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro p hpi hpj
    have hiI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpi).1
    have hjI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpj).1
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · linarith [Nat.floor_mono (hz_pt_mono (by omega : i + 1 ≤ j)), hiI.1, hjI.2]
    · linarith [Nat.floor_mono (hz_pt_mono (by omega : j + 1 ≤ i)), hjI.1, hiI.2]
  have hE_le : ∀ j ≤ N, |E j| ≤ 15 * v / Real.log X := fun j hj ↦
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
      (hz2.trans (hz_pt_ge j hj))).trans ((div_le_div_of_nonneg_left (by norm_num) (by linarith)
      (Real.log_le_log hz0 (hz_pt_ge j hj))).trans_eq
      (by rw [hlz_eq]; field_simp [hv0.ne', hlX_pos.ne']))
  have hbin_w : ∀ j < N, w j = Real.log (b j / b (j + 1)) + (E j - E (j + 1)) := fun j hj ↦ by
    have hb_pos := hb_pos_le (j + 1) (by omega); have hbj_pos := hb_pos_le j hj.le
    have hlog_sub : Real.log (Real.log (z_pt j)) - Real.log (Real.log (z_pt (j + 1))) =
        Real.log (b j / b (j + 1)) := by
      rw [Real.log_rpow hX0 (b j), Real.log_rpow hX0 (b (j + 1)),
        Real.log_mul hbj_pos.ne' hlX_pos.ne', Real.log_mul hb_pos.ne' hlX_pos.ne',
        Real.log_div hbj_pos.ne' hb_pos.ne']; ring
    have hwj : w j =
        EulerProduct.mertensSecondSum (z_pt j) - EulerProduct.mertensSecondSum (z_pt (j + 1)) :=
      sum_Ioc_filter_prime_inv_eq_sub' (hz_pt_mono (Nat.le_add_right j 1))
    dsimp only [E]
    rw [hwj, ← hlog_sub]; ring
  have hsum_w : ∑ j ∈ Finset.range N, w j = M := by
    dsimp [M]; rw [hP_part, Finset.sum_biUnion hP_disj]
  have hsum_log : ∑ j ∈ Finset.range N, Real.log (b j / b (j + 1)) = L := by
    have heq : ∀ j ∈ Finset.range N,
        Real.log (b j / b (j + 1)) = Real.log (r (j + 1)) - Real.log (r j) := fun j hj ↦ by
      have hjN := Finset.mem_range.mp hj
      have h0 : 0 < r j := hu0.trans_le (hr_bounds j hjN.le).1
      have h1 : 0 < r (j + 1) := hu0.trans_le (hr_bounds (j + 1) (by omega)).1
      rw [show b j / b (j + 1) = r (j + 1) / r j by dsimp [b]; field_simp [h0.ne', h1.ne'],
        Real.log_div h1.ne' h0.ne']
    rw [Finset.sum_congr rfl heq, Finset.sum_range_sub (fun j ↦ Real.log (r j)), hrN, hr0,
      ← Real.log_div hv0.ne' hu0.ne']
  have hb_diff : ∀ j < N, b j - b (j + 1) ≤ v / Real.log X := fun j hj ↦ by
    have hrj_ge : 1 ≤ r j := hu.le.trans (hr_bounds j hj.le).1
    have hrj1_ge : 1 ≤ r (j + 1) := hu.le.trans (hr_bounds (j + 1) (by omega)).1
    rw [show b j - b (j + 1) = (v - u) / (N : ℝ) / (r j * r (j + 1)) by
      dsimp [b, r]; field_simp [(by linarith : r j ≠ 0), (by linarith : r (j + 1) ≠ 0)]
      push_cast; ring]
    exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one
      (one_le_mul_of_one_le_of_one_le hrj_ge hrj1_ge)).trans
      (by rw [div_one]; exact div_le_div₀ (by linarith) (by linarith) hlX_pos hlX_le_N)
  have hi_g : ∀ j < N, IntervalIntegrable (fun t : ℝ ↦ (1 / t) * g t) volume (b (j + 1)) (b j) :=
    fun j hj ↦ hg_int.mono_set (by
      rw [Set.uIcc_of_le (hb_lt j).le, Set.uIcc_of_le (hbN ▸ hb0 ▸ (hb_range N le_rfl).2)]
      exact Set.Icc_subset_Icc (hbN ▸ (hb_range (j + 1) (by omega)).1)
        (hb0 ▸ (hb_range j hj.le).2))
  have hi_G : ∀ j < N,
      IntervalIntegrable (fun t : ℝ ↦ (1 / t) * G j) volume (b (j + 1)) (b j) := fun j hj ↦
    ((continuousOn_const.div continuousOn_id fun t (ht : t ∈ Set.Icc (b (j + 1)) (b j)) ↦
      ((hb_pos_le (j + 1) (by omega)).trans_le ht.1).ne').mul
      continuousOn_const).intervalIntegrable_of_Icc (hb_lt j).le
  let F : ℕ → ℝ := fun j ↦
    (∑ p ∈ P_bin j, (1 / (p : ℝ)) * (g (Real.log (p : ℝ) / Real.log X) - G j)) +
      ∫ t in (b (j + 1))..(b j), (1 / t) * (G j - g t)
  have hsum_eq : (∑ p ∈ P, (1 / (p : ℝ)) * g (Real.log (p : ℝ) / Real.log X)) -
      ∫ t in (1 / v)..(1 / u), (1 / t) * g t =
      ∑ j ∈ Finset.range N, F j + ∑ j ∈ Finset.range N, (E j - E (j + 1)) * G j := by
    rw [hP_part, Finset.sum_biUnion hP_disj, ← hbN, ← hb0,
      ← sum_range_integral_eq N (fun j _ ↦ (hb_lt j).le) (hbN ▸ hb0 ▸ hg_int),
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN := Finset.mem_range.mp hj
    have h1 : (∑ p ∈ P_bin j, (1 / (p : ℝ)) * (g (Real.log (p : ℝ) / Real.log X) - G j)) =
        (∑ p ∈ P_bin j, (1 / (p : ℝ)) * g (Real.log (p : ℝ) / Real.log X)) - w j * G j := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have h2 : ∫ t in (b (j + 1))..(b j), (1 / t) * (G j - g t) =
        Real.log (b j / b (j + 1)) * G j - ∫ t in (b (j + 1))..(b j), (1 / t) * g t := by
      rw [show (fun t : ℝ ↦ (1 / t) * (G j - g t)) = fun t ↦ (1 / t) * G j - (1 / t) * g t from
        funext fun _ ↦ mul_sub _ _ _, intervalIntegral.integral_sub (hi_G j hjN) (hi_g j hjN)]
      simp_rw [mul_comm (1 / _) (G j), one_div]
      rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos (hb_pos_le (j + 1) (by omega)) (hb_pos_le j hjN.le)]; ring
    dsimp only [F]; rw [h1, h2, hbin_w j hjN]; ring
  let err : ℕ → ℝ := fun j ↦ if j ∈ bad then 2 * M₀ else K * (b j - b (j + 1))
  have hbin_bd : ∀ j ∈ Finset.range N, |F j| ≤ (w j + Real.log (b j / b (j + 1))) * err j :=
    fun j hj ↦ by
    have hjN := Finset.mem_range.mp hj
    have hb_pos := hb_pos_le (j + 1) (by omega); have hbj_pos := hb_pos_le j hjN.le
    have hdiff_pt : ∀ s ∈ Set.Icc (b (j + 1)) (b j), |g s - G j| ≤ err j := fun s hs ↦ by
      dsimp [err, G]; split_ifs with hjbad
      · exact (abs_sub _ _).trans ((add_le_add (hg_bd _
          ⟨(hb_range (j + 1) (by omega)).1.trans hs.1, hs.2.trans (hb_range j hjN.le).2⟩)
          (hg_bd _ (hb_range j hjN.le))).trans_eq (two_mul M₀).symm)
      · have hl := hg_lip j hj hjbad s hs (b j) ⟨(hb_lt j).le, le_rfl⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub] at hl
        exact hl.trans (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hK)
    have h1 : |∑ p ∈ P_bin j, (1 / (p : ℝ)) * (g (Real.log (p : ℝ) / Real.log X) - G j)| ≤
        w j * err j := (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p hp ↦ by
      have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have hz1_lt := (Nat.floor_lt (hz0.le.trans (hz_pt_ge (j + 1) (by omega)))).mp hpI.1
      have hp_pos : (0 : ℝ) < p := (hz0.trans_le (hz_pt_ge (j + 1) (by omega))).trans hz1_lt
      have ht_mem : Real.log (p : ℝ) / Real.log X ∈ Set.Icc (b (j + 1)) (b j) := by
        have h1 := Real.log_lt_log (hz0.trans_le (hz_pt_ge (j + 1) (by omega))) hz1_lt
        have h2 := Real.log_le_log hp_pos
          ((Nat.le_floor_iff (hz0.le.trans (hz_pt_ge j hjN.le))).mp hpI.2)
        rw [Real.log_rpow hX0] at h1 h2
        exact ⟨((lt_div_iff₀ hlX_pos).mpr (by linarith)).le,
          (div_le_iff₀ hlX_pos).mpr (by linarith)⟩
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hdiff_pt _ ht_mem) (by positivity)).trans_eq
      (Finset.sum_mul _ _ _).symm)
    have h2 : |∫ t in (b (j + 1))..(b j), (1 / t) * (G j - g t)| ≤
        Real.log (b j / b (j + 1)) * err j := by
      have hcont_err : ContinuousOn (fun t : ℝ ↦ err j * t⁻¹) (Set.Icc (b (j + 1)) (b j)) :=
        continuousOn_const.mul (continuousOn_inv₀.mono fun t ht ↦ (hb_pos.trans_le ht.1).ne')
      refine (intervalIntegral.abs_integral_le_integral_abs (hb_lt j).le).trans
        ((intervalIntegral.integral_mono_on (hb_lt j).le
          (by simpa only [mul_sub] using ((hi_G j hjN).sub (hi_g j hjN)).abs)
          (hcont_err.intervalIntegrable_of_Icc (hb_lt j).le) fun t ht ↦ by
            rw [abs_mul, abs_of_pos (one_div_pos.mpr (hb_pos.trans_le ht.1)), one_div,
              mul_comm _ (t⁻¹), abs_sub_comm]
            exact mul_le_mul_of_nonneg_left (hdiff_pt t ht)
              (inv_nonneg.mpr (hb_pos.trans_le ht.1).le)).trans_eq
          (by rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hb_pos hbj_pos]; ring))
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (add_mul _ _ _).symm)
  have hv_sq : v ≤ v ^ 2 := le_self_pow₀ hv1.le (by omega)
  have hlog_pos_bin : ∀ j < N, 0 ≤ Real.log (b j / b (j + 1)) := fun j hj ↦
    Real.log_nonneg ((one_le_div (hb_pos_le (j + 1) (by omega))).mpr (hb_lt j).le)
  have hsum_err1 : |∑ j ∈ Finset.range N, F j| ≤
      (M + L) * (v * K / Real.log X) + 256 * v ^ 2 * M₀ / Real.log X := by
    have hsum_good : ∑ j ∈ (Finset.range N).filter (· ∉ bad),
        (w j + Real.log (b j / b (j + 1))) * err j ≤ (M + L) * (v * K / Real.log X) := by
      calc ∑ j ∈ (Finset.range N).filter (· ∉ bad), (w j + Real.log (b j / b (j + 1))) * err j
          ≤ ∑ j ∈ (Finset.range N).filter (· ∉ bad),
              (w j + Real.log (b j / b (j + 1))) * (v * K / Real.log X) :=
            Finset.sum_le_sum fun j hj ↦ by
              rcases Finset.mem_filter.mp hj with ⟨hjR, hjbad⟩; dsimp [err]; rw [ite_eq_right hjbad]
              exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
                (hb_diff j (Finset.mem_range.mp hjR)) hK).trans_eq (by ring))
                (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
                  (hlog_pos_bin j (Finset.mem_range.mp hjR)))
        _ ≤ ∑ j ∈ Finset.range N, (w j + Real.log (b j / b (j + 1))) * (v * K / Real.log X) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j hj _ ↦
              mul_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
                (hlog_pos_bin j (Finset.mem_range.mp hj))) (by positivity)
        _ = (M + L) * (v * K / Real.log X) := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib (f := w), hsum_w, hsum_log]
    have hsum_bad : ∑ j ∈ bad, (w j + Real.log (b j / b (j + 1))) * err j ≤
        256 * v ^ 2 * M₀ / Real.log X := by
      have hterm : ∀ j ∈ bad, (w j + Real.log (b j / b (j + 1))) * err j ≤
          (32 * v ^ 2 / Real.log X) * (2 * M₀) := fun j hjbad ↦ by
        have hjN := Finset.mem_range.mp (hbad_sub hjbad)
        have hb_pos := hb_pos_le (j + 1) (by omega); have hbj_pos := hb_pos_le j hjN.le
        have hlog_le : Real.log (b j / b (j + 1)) ≤ v ^ 2 / Real.log X := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hbj_pos hb_pos)
          have h2 : b j / b (j + 1) - 1 = (b j - b (j + 1)) / b (j + 1) := by
            field_simp [hb_pos.ne']
          have h3 : (b j - b (j + 1)) / b (j + 1) ≤ (v / Real.log X) * v := by
            rw [div_le_iff₀ hb_pos]
            exact (hb_diff j hjN).trans ((le_of_eq (by field_simp [hv0.ne'])).trans
              (mul_le_mul_of_nonneg_left (hb_range (j + 1) (by omega)).1 (by positivity)))
          linarith [show (v / Real.log X) * v = v ^ 2 / Real.log X by ring]
        have hw_le : w j + Real.log (b j / b (j + 1)) ≤ 32 * v ^ 2 / Real.log X := by
          rw [hbin_w j hjN]
          have hE1 := (abs_le.mp (hE_le j hjN.le)).2
          have hE2 := (abs_le.mp (hE_le (j + 1) (by omega))).1
          have h30 : 30 * v / Real.log X ≤ 30 * v ^ 2 / Real.log X :=
            div_le_div_of_nonneg_right (by linarith) hlX_pos.le
          linarith [show 15 * v / Real.log X + 15 * v / Real.log X = 30 * v / Real.log X by ring,
            show 2 * (v ^ 2 / Real.log X) + 30 * v ^ 2 / Real.log X =
              32 * v ^ 2 / Real.log X by ring]
        dsimp [err]; rw [ite_eq_left hjbad]; exact mul_le_mul_of_nonneg_right hw_le (by positivity)
      exact ((Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card : (bad.card : ℝ) ≤ 4)
          (by positivity)).trans_eq (by ring))
    have hsplit : ∑ j ∈ Finset.range N, (w j + Real.log (b j / b (j + 1))) * err j =
        (∑ j ∈ (Finset.range N).filter (· ∉ bad), (w j + Real.log (b j / b (j + 1))) * err j) +
        (∑ j ∈ bad, (w j + Real.log (b j / b (j + 1))) * err j) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (· ∈ bad),
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hbad_sub, add_comm]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hbin_bd).trans
      (hsplit ▸ add_le_add hsum_good hsum_bad))
  have hsum_err2 : |∑ j ∈ Finset.range N, (E j - E (j + 1)) * G j| ≤
      (15 * v * K + 150 * v ^ 2 * M₀) / Real.log X := by
    rw [sum_sub_mul_eq_telescoping]
    have hG_bd : ∀ j ≤ N, |G j| ≤ M₀ := fun j hj ↦ hg_bd (b j) (hb_range j hj)
    have h0N : |E 0 * G 0 - E N * G N| ≤ 30 * v ^ 2 * M₀ / Real.log X := by
      have h0 : |E 0 * G 0| ≤ (15 * v / Real.log X) * M₀ := by
        rw [abs_mul]; exact mul_le_mul (hE_le 0 (Nat.zero_le _)) (hG_bd 0 (Nat.zero_le _))
          (abs_nonneg _) (by positivity)
      have hN : |E N * G N| ≤ (15 * v / Real.log X) * M₀ := by
        rw [abs_mul]
        exact mul_le_mul (hE_le N le_rfl) (hG_bd N le_rfl) (abs_nonneg _) (by positivity)
      have h30 : 30 * v * M₀ / Real.log X ≤ 30 * v ^ 2 * M₀ / Real.log X :=
        div_le_div_of_nonneg_right (by nlinarith) hlX_pos.le
      linarith [(abs_sub (E 0 * G 0) (E N * G N)).trans (add_le_add h0 hN),
        show (15 * v / Real.log X) * M₀ + (15 * v / Real.log X) * M₀ =
          30 * v * M₀ / Real.log X by ring]
    have htel_bd : ∀ j ∈ Finset.range N, |E (j + 1) * (G (j + 1) - G j)| ≤
        (15 * v / Real.log X) * err j := fun j hj ↦ by
      have hjN := Finset.mem_range.mp hj
      rw [abs_mul]; refine mul_le_mul (hE_le (j + 1) (by omega)) ?_ (abs_nonneg _) (by positivity)
      dsimp [err]; split_ifs with hjbad
      · exact (abs_sub _ _).trans
          ((add_le_add (hG_bd (j + 1) (by omega)) (hG_bd j hjN.le)).trans_eq (two_mul M₀).symm)
      · have hl := hg_lip j hj hjbad (b (j + 1)) ⟨le_rfl, (hb_lt j).le⟩ (b j) ⟨(hb_lt j).le, le_rfl⟩
        rwa [abs_of_nonpos (sub_nonpos.mpr (hb_lt j).le), neg_sub] at hl
    have herr_sum : ∑ j ∈ Finset.range N, err j ≤ K + 8 * M₀ := by
      have hsub : ∑ j ∈ Finset.range N, err j ≤
          ∑ j ∈ Finset.range N, (K * (b j - b (j + 1)) + if j ∈ bad then 2 * M₀ else 0) :=
        Finset.sum_le_sum fun j _ ↦ by
          dsimp [err]; split_ifs
          · exact le_add_of_nonneg_left (mul_nonneg hK (sub_nonneg.mpr (hb_lt j).le))
          · exact le_add_of_nonneg_right le_rfl
      have hK_sum : ∑ j ∈ Finset.range N, K * (b j - b (j + 1)) ≤ K := by
        rw [← Finset.mul_sum, show ∑ j ∈ Finset.range N, (b j - b (j + 1)) = b 0 - b N by
          simpa using Finset.sum_range_sub' b N, hb0, hbN]
        exact mul_le_of_le_one_right hK (by linarith [(div_lt_one hu0).mpr hu, one_div_pos.mpr hv0])
      have hbad_sum : ∑ j ∈ Finset.range N, (if j ∈ bad then 2 * M₀ else 0) ≤ 8 * M₀ := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hbad_sub, Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card : (bad.card : ℝ) ≤ 4)
          (by positivity)).trans_eq (by ring)
      have hsum_kb := add_le_add hK_sum hbad_sum
      rw [← Finset.sum_add_distrib] at hsum_kb
      exact hsub.trans hsum_kb
    have hmul_sum : (15 * v / Real.log X) * (K + 8 * M₀) ≤
        (15 * v * K + 120 * v ^ 2 * M₀) / Real.log X := by
      have h120 : 120 * v * M₀ / Real.log X ≤ 120 * v ^ 2 * M₀ / Real.log X :=
        div_le_div_of_nonneg_right (by nlinarith) hlX_pos.le
      linarith [show (15 * v / Real.log X) * (K + 8 * M₀) =
        15 * v * K / Real.log X + 120 * v * M₀ / Real.log X by ring,
        show (15 * v * K + 120 * v ^ 2 * M₀) / Real.log X =
          15 * v * K / Real.log X + 120 * v ^ 2 * M₀ / Real.log X by ring]
    calc |E 0 * G 0 - E N * G N + ∑ j ∈ Finset.range N, E (j + 1) * (G (j + 1) - G j)|
        ≤ 30 * v ^ 2 * M₀ / Real.log X + ∑ j ∈ Finset.range N, |E (j + 1) * (G (j + 1) - G j)| :=
          (abs_add_le _ _).trans (add_le_add h0N (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ 30 * v ^ 2 * M₀ / Real.log X + (15 * v / Real.log X) * (K + 8 * M₀) :=
          add_le_add le_rfl ((Finset.sum_le_sum htel_bd).trans
            ((Finset.mul_sum _ _ _).symm.le.trans
              (mul_le_mul_of_nonneg_left herr_sum (by positivity))))
      _ ≤ (15 * v * K + 150 * v ^ 2 * M₀) / Real.log X := by
          linarith [show 30 * v ^ 2 * M₀ / Real.log X +
              (15 * v * K + 120 * v ^ 2 * M₀) / Real.log X =
            (15 * v * K + 150 * v ^ 2 * M₀) / Real.log X by ring]
  rw [hsum_eq]
  exact (abs_add_le _ _).trans ((add_le_add hsum_err1 hsum_err2).trans_eq (by dsimp [M, L]; ring))

private lemma card_filter_Icc_le_two {N : ℕ} {b : ℕ → ℝ} (hb_lt : ∀ j, b (j + 1) < b j) (x₀ : ℝ) :
    ((Finset.range N).filter (fun j ↦ x₀ ∈ Set.Icc (b (j + 1)) (b j))).card ≤ 2 := by
  set S := (Finset.range N).filter (fun j ↦ x₀ ∈ Set.Icc (b (j + 1)) (b j))
  by_cases hS : S.Nonempty
  · let j₀ := S.min' hS; have hj₀ := Finset.min'_mem S hS
    have hb_anti : ∀ {i k : ℕ}, i ≤ k → b k ≤ b i := fun hik ↦ by
      induction hik with | refl => exact le_rfl | step _ ih => exact (hb_lt _).le.trans ih
    refine (Finset.card_le_card (t := {j₀, j₀ + 1}) fun j hj ↦ ?_).trans Finset.card_le_two
    have hj₀_le := Finset.min'_le S j hj
    have hj_le : j ≤ j₀ + 1 := by
      by_contra! hgt
      have := (hb_anti (by omega : j₀ + 2 ≤ j)).trans_lt (hb_lt (j₀ + 1))
      linarith [(Finset.mem_filter.mp hj₀).2.1, (Finset.mem_filter.mp hj).2.2]
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

/-- Quantitative Riemann--Stieltjes discretization bound comparing `discreteSimplex` with
`friedlanderSimplexAux`. -/
theorem Nat.SemiSmoothInternal.abs_discreteSimplex_sub_friedlanderSimplexAux_le {u v X : ℝ}
    (hu : 1 < u) (huv : u < v) (hX : 2 ≤ X) (hz : Real.exp 4 ≤ X ^ (1 / v)) :
    ∀ (m : ℕ) (s : ℝ),
      |discreteSimplex ((Finset.Ioc ⌊X ^ (1 / v)⌋₊ ⌊X ^ (1 / u)⌋₊).filter Nat.Prime)
            X u v (m + 2) s -
          friedlanderSimplexAux (m + 2) u v s| ≤
        430 * ((m + 1 : ℕ) : ℝ) * v ^ 4 * (Real.log (v / u) + 12) ^ (m + 1) / Real.log X := by
  set z : ℝ := X ^ (1 / v); set y : ℝ := X ^ (1 / u)
  set P := (Finset.Ioc ⌊z⌋₊ ⌊y⌋₊).filter Nat.Prime
  set M := ∑ p ∈ P, (1 / (p : ℝ)); set L := Real.log (v / u); set R := L + 12
  have hu0 : 0 < u := zero_lt_one.trans hu; have hv0 : 0 < v := hu0.trans huv
  have hv1 : 1 < v := hu.trans huv; have hX1 : 1 < X := one_lt_two.trans_le hX
  have hlX_pos : 0 < Real.log X := Real.log_pos hX1
  have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hu0).mpr huv.le)
  have hR_ge12 : 12 ≤ R := by dsimp [R]; linarith
  have hM_le : M ≤ L + 8 := primeInvSum_le_log_add hu huv hX hz
  have hMR : M ≤ R := hM_le.trans (by dsimp [R]; linarith)
  set N : ℕ := ⌈Real.log X⌉₊
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (Nat.ceil_pos.mpr hlX_pos)
  let r : ℕ → ℝ := fun j ↦ u + (j : ℝ) * (v - u) / (N : ℝ); let b : ℕ → ℝ := fun j ↦ 1 / r j
  have hb_lt : ∀ j, b (j + 1) < b j := fun j ↦ one_div_lt_one_div_of_lt
    (hu0.trans_le (by dsimp [r]; linarith [show 0 ≤ (j : ℝ) * (v - u) / (N : ℝ) by positivity]))
    (by dsimp [r]; push_cast; have : 0 < (v - u) / (N : ℝ) := _root_.div_pos (by linarith) hN_pos
        linarith [show ((j : ℝ) + 1) * (v - u) / (N : ℝ) =
          (j : ℝ) * (v - u) / (N : ℝ) + (v - u) / (N : ℝ) by ring])
  intro m; induction m with
  | zero =>
    intro s; rw [discreteSimplex_add_two, friedlanderSimplexAux_add_two]
    have h01 : (0 + 1 : ℕ) = 1 := rfl
    simp_rw [h01, discreteSimplex_one]
    let B₁ := (Finset.range N).filter (fun j ↦ 1 - s - 1 / u ∈ Set.Icc (b (j + 1)) (b j))
    let B₂ := (Finset.range N).filter (fun j ↦ 1 - s - 1 / v ∈ Set.Icc (b (j + 1)) (b j))
    let bad := (Finset.range N).filter
      (fun j ↦ 1 - s - 1 / u ∈ Set.Icc (b (j + 1)) (b j) ∨
        1 - s - 1 / v ∈ Set.Icc (b (j + 1)) (b j))
    have hbad_card : bad.card ≤ 4 := (Finset.card_le_card (t := B₁ ∪ B₂) fun j hj ↦ by
      rcases Finset.mem_filter.mp hj with ⟨hjR, h1 | h2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjR, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjR, h2⟩)).trans
      ((Finset.card_union_le B₁ B₂).trans
        (add_le_add (card_filter_Icc_le_two hb_lt _) (card_filter_Icc_le_two hb_lt _)))
    have hg_bd : ∀ t ∈ Set.Icc (1 / v) (1 / u),
        |friedlanderSimplexAux 1 u v (s + t)| ≤ v := fun t _ ↦ by
      rw [abs_of_nonneg (friedlanderSimplexAux_nonneg 1 hu huv (s + t))]
      simpa using friedlanderSimplexAux_le hu huv 0 (s + t)
    have hg_lip : ∀ j ∈ Finset.range N, j ∉ bad →
        ∀ t₁ ∈ Set.Icc (b (j + 1)) (b j), ∀ t₂ ∈ Set.Icc (b (j + 1)) (b j),
          |friedlanderSimplexAux 1 u v (s + t₁) - friedlanderSimplexAux 1 u v (s + t₂)| ≤
            v ^ 2 * |t₁ - t₂| := by
      intro j hjR hjbad t₁ ht₁ t₂ ht₂
      have hIcc : ∀ {c : ℝ}, c ∉ Set.Icc (b (j + 1)) (b j) →
          (∀ t ∈ Set.Icc (b (j + 1)) (b j), t < c) ∨
          (∀ t ∈ Set.Icc (b (j + 1)) (b j), c < t) := fun {c} hc ↦ by
        by_cases hcb : c < b (j + 1)
        · exact Or.inr fun t ht ↦ hcb.trans_le ht.1
        · push Not at hcb
          exact Or.inl fun t ht ↦ ht.2.trans_lt (by by_contra! hle; exact hc ⟨hcb, hle⟩)
      have hconst1 : (1 / v < 1 - (s + t₁) ∧ 1 - (s + t₁) ≤ 1 / u) ↔
          (1 / v < 1 - (s + t₂) ∧ 1 - (s + t₂) ≤ 1 / u) := by
        rcases hIcc (fun h ↦ hjbad (Finset.mem_filter.mpr ⟨hjR, Or.inl h⟩)) with ha | ha <;>
          rcases hIcc (fun h ↦ hjbad (Finset.mem_filter.mpr ⟨hjR, Or.inr h⟩)) with hb | hb <;>
          [exact ⟨fun h ↦ absurd (ha t₁ ht₁) (by linarith [h.2]),
              fun h ↦ absurd (ha t₂ ht₂) (by linarith [h.2])⟩;
            exact ⟨fun h ↦ absurd (ha t₁ ht₁) (by linarith [h.2]),
              fun h ↦ absurd (ha t₂ ht₂) (by linarith [h.2])⟩;
            exact ⟨fun _ ↦ ⟨by linarith [hb t₂ ht₂], by linarith [ha t₂ ht₂]⟩,
              fun _ ↦ ⟨by linarith [hb t₁ ht₁], by linarith [ha t₁ ht₁]⟩⟩;
            exact ⟨fun h ↦ absurd (hb t₁ ht₁) (by linarith [h.1]),
              fun h ↦ absurd (hb t₂ ht₂) (by linarith [h.1])⟩]
      rw [friedlanderSimplexAux_one, friedlanderSimplexAux_one]
      by_cases hc1 : 1 / v < 1 - (s + t₁) ∧ 1 - (s + t₁) ≤ 1 / u <;>
        by_cases hc2 : 1 / v < 1 - (s + t₂) ∧ 1 - (s + t₂) ≤ 1 / u
      · rw [ite_eq_left hc1, ite_eq_left hc2]
        have hd1 : 0 < 1 - (s + t₁) := (one_div_pos.mpr hv0).trans hc1.1
        have hd2 : 0 < 1 - (s + t₂) := (one_div_pos.mpr hv0).trans hc2.1
        rw [show 1 / (1 - (s + t₁)) - 1 / (1 - (s + t₂)) =
            (t₁ - t₂) / ((1 - (s + t₁)) * (1 - (s + t₂))) by field_simp [hd1.ne', hd2.ne']; ring,
          abs_div, abs_of_pos (mul_pos hd1 hd2), div_eq_mul_inv, mul_comm, ← one_div]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [← one_div_mul_one_div, sq]
        exact mul_le_mul ((one_div_le hd1 hv0).mpr hc1.1.le)
          ((one_div_le hd2 hv0).mpr hc2.1.le) (by positivity) hv0.le
      · exact absurd (hconst1.mp hc1) hc2
      · exact absurd (hconst1.mpr hc2) hc1
      · rw [ite_eq_right hc1, ite_eq_right hc2, sub_self, abs_zero]; positivity
    refine (abs_sum_prime_inv_mul_sub_integral_le hu huv hX hz hv0.le (by positivity) hg_bd
      (intervalIntegrable_friedlanderSimplexAux 1 le_rfl hu huv) bad (Finset.filter_subset _ _)
      hbad_card hg_lip).trans (div_le_div_of_nonneg_right ?_ hlX_pos.le)
    have hv34 : v ^ 3 ≤ v ^ 4 := pow_le_pow_right₀ hv1.le (by norm_num)
    have hv3_ge1 : (1 : ℝ) ≤ v ^ 3 := one_le_pow₀ hv1.le
    have hML : M + L + 15 ≤ 2 * R := by dsimp [R]; linarith
    simp only [Nat.cast_one, mul_one, pow_one]
    nlinarith [show 0 ≤ v ^ 3 by positivity, show v * v ^ 2 = v ^ 3 by ring]
  | succ m ih =>
    intro s; rw [discreteSimplex_add_two, friedlanderSimplexAux_add_two]
    have hsplit : (∑ p ∈ P, (1 / (p : ℝ)) *
          discreteSimplex P X u v (m + 2) (s + Real.log (p : ℝ) / Real.log X)) -
        ∫ t in (1 / v)..(1 / u), (1 / t) * friedlanderSimplexAux (m + 2) u v (s + t) =
        (∑ p ∈ P, (1 / (p : ℝ)) *
          (discreteSimplex P X u v (m + 2) (s + Real.log (p : ℝ) / Real.log X) -
            friedlanderSimplexAux (m + 2) u v (s + Real.log (p : ℝ) / Real.log X))) +
        ((∑ p ∈ P, (1 / (p : ℝ)) *
            friedlanderSimplexAux (m + 2) u v (s + Real.log (p : ℝ) / Real.log X)) -
          ∫ t in (1 / v)..(1 / u), (1 / t) * friedlanderSimplexAux (m + 2) u v (s + t)) := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]; ring
    have hterm1 : |∑ p ∈ P, (1 / (p : ℝ)) *
          (discreteSimplex P X u v (m + 2) (s + Real.log (p : ℝ) / Real.log X) -
            friedlanderSimplexAux (m + 2) u v (s + Real.log (p : ℝ) / Real.log X))| ≤
        430 * ((m + 1 : ℕ) : ℝ) * v ^ 4 * R ^ (m + 2) / Real.log X :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ ↦ by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (ih _) (by positivity)).trans
        ((Finset.sum_mul _ _ _).symm.le.trans ((mul_le_mul_of_nonneg_right hMR
          (by positivity)).trans_eq (by rw [pow_succ R (m + 1)]; ring))))
    have hterm2_raw := abs_sum_prime_inv_mul_sub_integral_le hu huv hX hz
      (by positivity : 0 ≤ v * L ^ (m + 1)) (by positivity : 0 ≤ 3 * v ^ 3 * L ^ m)
      (g := fun t ↦ friedlanderSimplexAux (m + 2) u v (s + t))
      (fun t _ ↦ by
        rw [abs_of_nonneg (friedlanderSimplexAux_nonneg (m + 2) hu huv (s + t))]
        exact friedlanderSimplexAux_le hu huv (m + 1) (s + t))
      (intervalIntegrable_friedlanderSimplexAux (m + 2) (by omega) hu huv)
      ∅ (Finset.empty_subset _) (by simp)
      (fun _ _ _ t₁ _ t₂ _ ↦ by
        simpa [add_sub_add_right_eq_sub] using
          abs_friedlanderSimplexAux_sub_le hu huv m (s + t₁) (s + t₂))
    have hterm2 : |(∑ p ∈ P, (1 / (p : ℝ)) *
            friedlanderSimplexAux (m + 2) u v (s + Real.log (p : ℝ) / Real.log X)) -
          ∫ t in (1 / v)..(1 / u), (1 / t) * friedlanderSimplexAux (m + 2) u v (s + t)| ≤
        430 * v ^ 4 * R ^ (m + 2) / Real.log X := by
      refine hterm2_raw.trans (div_le_div_of_nonneg_right ?_ hlX_pos.le)
      change (M + L + 15) * v * (3 * v ^ 3 * L ^ m) + 406 * v ^ 2 * (v * L ^ (m + 1)) ≤ _
      have hLR : L ≤ R := by dsimp [R]; linarith
      have hM_plus : M + L + 15 ≤ 2 * R := by dsimp [R]; linarith
      have hR_m : R ^ (m + 1) ≤ R ^ (m + 2) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (by linarith)
      have hv34 : v ^ 3 ≤ v ^ 4 := pow_le_pow_right₀ hv1.le (by norm_num)
      have hL_m : L ^ m ≤ R ^ m := pow_le_pow_left₀ hL_nn hLR m
      have hL_m1 : L ^ (m + 1) ≤ R ^ (m + 1) := pow_le_pow_left₀ hL_nn hLR (m + 1)
      have hv4_nn : 0 ≤ v ^ 4 := by positivity
      have hLm_nn : 0 ≤ L ^ m := by positivity
      have hR_m1_nn : 0 ≤ R ^ (m + 1) := by positivity
      have h1 : (3 * (M + L + 15) * L ^ m) * v ^ 4 ≤ (3 * (2 * R) * R ^ m) * v ^ 4 := by
        have h1a : 3 * (M + L + 15) * L ^ m ≤ 3 * (2 * R) * L ^ m := by nlinarith
        have h1b : 3 * (2 * R) * L ^ m ≤ 3 * (2 * R) * R ^ m := by nlinarith
        nlinarith
      have h2 : (406 * L ^ (m + 1)) * v ^ 3 ≤ (406 * R ^ (m + 1)) * v ^ 4 := by
        have hv3_nn : 0 ≤ v ^ 3 := by positivity
        have h2a : 406 * L ^ (m + 1) * v ^ 3 ≤ 406 * R ^ (m + 1) * v ^ 3 := by nlinarith
        have h2b : 406 * R ^ (m + 1) * v ^ 3 ≤ 406 * R ^ (m + 1) * v ^ 4 := by nlinarith
        linarith
      calc (M + L + 15) * v * (3 * v ^ 3 * L ^ m) + 406 * v ^ 2 * (v * L ^ (m + 1))
          = (3 * (M + L + 15) * L ^ m) * v ^ 4 + (406 * L ^ (m + 1)) * v ^ 3 := by ring
        _ ≤ (3 * (2 * R) * R ^ m) * v ^ 4 + (406 * R ^ (m + 1)) * v ^ 4 := by linarith
        _ = 412 * R ^ (m + 1) * v ^ 4 := by
            rw [show (3 : ℝ) * (2 * R) * R ^ m = 6 * R ^ (m + 1) by rw [pow_succ]; ring]; ring
        _ ≤ 430 * v ^ 4 * R ^ (m + 2) := by nlinarith
    have htri := abs_add_le
      (∑ p ∈ P, (1 / (p : ℝ)) *
        (discreteSimplex P X u v (m + 2) (s + Real.log (p : ℝ) / Real.log X) -
          friedlanderSimplexAux (m + 2) u v (s + Real.log (p : ℝ) / Real.log X)))
      ((∑ p ∈ P, (1 / (p : ℝ)) *
          friedlanderSimplexAux (m + 2) u v (s + Real.log (p : ℝ) / Real.log X)) -
        ∫ t in (1 / v)..(1 / u), (1 / t) * friedlanderSimplexAux (m + 2) u v (s + t))
    rw [hsplit]
    calc |∑ p ∈ P, (1 / (p : ℝ)) *
            (discreteSimplex P X u v (m + 2) (s + Real.log (p : ℝ) / Real.log X) -
              friedlanderSimplexAux (m + 2) u v (s + Real.log (p : ℝ) / Real.log X)) +
          ((∑ p ∈ P, (1 / (p : ℝ)) *
              friedlanderSimplexAux (m + 2) u v (s + Real.log (p : ℝ) / Real.log X)) -
            ∫ t in (1 / v)..(1 / u), (1 / t) * friedlanderSimplexAux (m + 2) u v (s + t))|
        ≤ 430 * ((m + 1 : ℕ) : ℝ) * v ^ 4 * R ^ (m + 2) / Real.log X +
            430 * v ^ 4 * R ^ (m + 2) / Real.log X := by linarith
      _ = 430 * ((m + 1 + 1 : ℕ) : ℝ) * v ^ 4 * R ^ (m + 1 + 1) / Real.log X := by
          push_cast; ring

end SemiSmoothDiscretization
