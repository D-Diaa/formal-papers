module

public import PaperLib.NumberTheory.Pretentious.Halasz

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fejér-Average Distance Monotonicity

Proves Tenenbaum's Fejér-average distance monotonicity lemma (`[Ten, Lem. III.4.11]`): for any
$f : \mathbb{N} \to \mathbb{C}$ with $\|f(p)\| \le 1$ on primes, $x \ge 3$, $2 \le V \le \log x$,
$T \ge 1$, $|t| \le T / 2$, and uniform lower bound $M \le \mathbb{D}^2(f, n^{is}; x)$ on $[-T, T]$,
$$\mathbb{D}^2(f, n^{it}; e^V) \ge M - \log\!\left(\frac{\log x}{V}\right) - C$$
for an absolute constant $C > 0$.

## Main declarations

* `Pretentious.exists_distanceSq_exp_ge_sub_log_div`
-/

@[expose] public section

open Complex Real Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace Pretentious

/-! ### Section 1: Fejér-average distance monotonicity (`[Ten, Lem. III.4.11]`) -/

section FejerMonotonicity

private lemma fejer_tent_integral_eq_one {V : ℝ} (hV : 0 < V) :
    ∫ u in (-1 / V)..(1 / V), (V - V ^ 2 * |u|) = 1 := by
  have h1 : (-1 / V) ≤ (0 : ℝ) := by rw [neg_div]; linarith [div_pos one_pos hV]
  have h2 : (0 : ℝ) ≤ 1 / V := by positivity
  have hcont : Continuous fun u : ℝ ↦ V - V ^ 2 * |u| :=
    continuous_const.sub (continuous_const.mul continuous_abs)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1 / V) 0)
    (hcont.intervalIntegrable (μ := volume) 0 (1 / V))).symm
  have hL : ∫ u in (-1 / V)..(0 : ℝ), (V - V ^ 2 * |u|) = 1 / 2 := by
    have hcongr : ∫ u in (-1 / V)..(0 : ℝ), (V - V ^ 2 * |u|) =
        ∫ u in (-1 / V)..(0 : ℝ), (V + V ^ 2 * u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le h1] at hu
      rw [abs_of_nonpos hu.2]; ring
    rw [hcongr]
    have hderiv : ∀ u ∈ Set.uIcc (-1 / V) (0 : ℝ),
        HasDerivAt (fun r : ℝ ↦ V * r + V ^ 2 * r ^ 2 / 2) (V + V ^ 2 * u) u := fun u _ ↦ by
      have d1 := (hasDerivAt_id u).const_mul V
      have d2 := ((hasDerivAt_pow 2 u).const_mul (V ^ 2)).div_const 2
      exact (d1.add d2).congr_deriv (by simp; ring)
    have hcontL : Continuous fun u : ℝ ↦ V + V ^ 2 * u :=
      continuous_const.add (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcontL.intervalIntegrable (μ := volume) (-1 / V) 0)]
    field_simp; ring
  have hR : ∫ u in (0 : ℝ)..(1 / V), (V - V ^ 2 * |u|) = 1 / 2 := by
    have hcongr : ∫ u in (0 : ℝ)..(1 / V), (V - V ^ 2 * |u|) =
        ∫ u in (0 : ℝ)..(1 / V), (V - V ^ 2 * u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le h2] at hu
      rw [abs_of_nonneg hu.1]
    rw [hcongr]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / V),
        HasDerivAt (fun r : ℝ ↦ V * r - V ^ 2 * r ^ 2 / 2) (V - V ^ 2 * u) u := fun u _ ↦ by
      have d1 := (hasDerivAt_id u).const_mul V
      have d2 := ((hasDerivAt_pow 2 u).const_mul (V ^ 2)).div_const 2
      exact (d1.sub d2).congr_deriv (by simp; ring)
    have hcontR : Continuous fun u : ℝ ↦ V - V ^ 2 * u :=
      continuous_const.sub (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcontR.intervalIntegrable (μ := volume) 0 (1 / V))]
    field_simp; ring
  rw [hsplit, hL, hR]; norm_num

private lemma fejer_tent_sin_integral_eq_zero {V y : ℝ} :
    ∫ u in (-1 / V)..(1 / V), (V - V ^ 2 * |u|) * Real.sin (u * y) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -1 / V) (b := 1 / V)
    (fun u ↦ (V - V ^ 2 * |u|) * Real.sin (u * y))
  have heq : (fun u : ℝ ↦ (V - V ^ 2 * |-u|) * Real.sin (-u * y)) =
      fun u : ℝ ↦ -((V - V ^ 2 * |u|) * Real.sin (u * y)) := by
    ext u; rw [abs_neg, neg_mul, Real.sin_neg]; ring
  rw [neg_div, neg_neg, ← neg_div, heq, intervalIntegral.integral_neg] at h
  linarith

private lemma fejer_tent_cos_integral_eq {V y : ℝ} (hV : 0 < V) (hy : 0 < y) :
    ∫ u in (-1 / V)..(1 / V), (V - V ^ 2 * |u|) * Real.cos (u * y) =
      2 * V ^ 2 * (1 - Real.cos (y / V)) / y ^ 2 := by
  have h2 : (0 : ℝ) ≤ 1 / V := by positivity
  have hcont : Continuous fun u : ℝ ↦ (V - V ^ 2 * |u|) * Real.cos (u * y) :=
    (continuous_const.sub (continuous_const.mul continuous_abs)).mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1 / V) 0)
    (hcont.intervalIntegrable (μ := volume) 0 (1 / V))).symm
  have hR : ∫ u in (0 : ℝ)..(1 / V), (V - V ^ 2 * |u|) * Real.cos (u * y) =
      V ^ 2 * (1 - Real.cos (y / V)) / y ^ 2 := by
    have hcongr : ∫ u in (0 : ℝ)..(1 / V), (V - V ^ 2 * |u|) * Real.cos (u * y) =
        ∫ u in (0 : ℝ)..(1 / V), (V - V ^ 2 * u) * Real.cos (u * y) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le h2] at hu; rw [abs_of_nonneg hu.1]
    rw [hcongr]
    let F : ℝ → ℝ := fun r ↦
      (V - V ^ 2 * r) * Real.sin (r * y) / y - V ^ 2 * Real.cos (r * y) / y ^ 2
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / V),
        HasDerivAt F ((V - V ^ 2 * u) * Real.cos (u * y)) u := fun u _ ↦ by
      have ds : HasDerivAt (fun r : ℝ ↦ Real.sin (r * y)) (y * Real.cos (u * y)) u := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_sin (u * y)).comp u ((hasDerivAt_id' u).mul_const y)
      have dc : HasDerivAt (fun r : ℝ ↦ Real.cos (r * y)) (-y * Real.sin (u * y)) u := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_cos (u * y)).comp u ((hasDerivAt_id' u).mul_const y)
      have dl : HasDerivAt (fun r : ℝ ↦ V - V ^ 2 * r) (-V ^ 2) u :=
        ((hasDerivAt_const u V).sub ((hasDerivAt_id' u).const_mul (V ^ 2))).congr_deriv
          (by simp)
      have d1 := (dl.mul ds).div_const y
      have d2 := (dc.const_mul (V ^ 2)).div_const (y ^ 2)
      refine (d1.sub d2).congr_deriv ?_
      have hy0 := hy.ne'; field_simp; ring
    have hcontR : Continuous fun u : ℝ ↦ (V - V ^ 2 * u) * Real.cos (u * y) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcontR.intervalIntegrable (μ := volume) 0 (1 / V))]
    dsimp only [F]
    rw [show (1 / V) * y = y / V by ring, zero_mul, Real.sin_zero, Real.cos_zero]
    have hV0 := hV.ne'; have hy0 := hy.ne'; field_simp; ring
  have hL : ∫ u in (-1 / V)..(0 : ℝ), (V - V ^ 2 * |u|) * Real.cos (u * y) =
      V ^ 2 * (1 - Real.cos (y / V)) / y ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -1 / V) (b := 0)
      (fun u ↦ (V - V ^ 2 * |u|) * Real.cos (u * y))
    have heq : (fun u : ℝ ↦ (V - V ^ 2 * |-u|) * Real.cos (-u * y)) =
        fun u : ℝ ↦ (V - V ^ 2 * |u|) * Real.cos (u * y) := by
      ext u; rw [abs_neg, neg_mul, Real.cos_neg]
    rw [neg_zero, neg_div, neg_neg, ← neg_div, heq] at hcomp
    rw [hcomp, hR]
  rw [hsplit, hL, hR]; ring

private lemma fejer_tent_cos_bounds {V y : ℝ} (hV : 0 < V) (hy : 0 < y) :
    let c : ℝ := ∫ u in (-1 / V)..(1 / V), (V - V ^ 2 * |u|) * Real.cos (u * y)
    0 ≤ c ∧ c ≤ 1 ∧ 1 - c ≤ y ^ 2 / (2 * V ^ 2) := by
  intro c
  have hle : (-1 / V) ≤ (1 / V) := by rw [neg_div]; linarith [div_pos one_pos hV]
  have hK_nn : ∀ u ∈ Set.Icc (-1 / V) (1 / V), 0 ≤ V - V ^ 2 * |u| := fun u hu ↦ by
    have habs : |u| ≤ 1 / V := abs_le.mpr ⟨by rw [neg_div] at hu; exact hu.1, hu.2⟩
    calc V - V ^ 2 * |u| ≥ V - V ^ 2 * (1 / V) := by gcongr
      _ = 0 := by have := hV.ne'; field_simp; ring
  have hc_eq : c = 2 * V ^ 2 * (1 - Real.cos (y / V)) / y ^ 2 :=
    fejer_tent_cos_integral_eq hV hy
  have hc_nn : 0 ≤ c := by
    rw [hc_eq]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _)))
      (sq_nonneg y)
  have h1_le : c ≤ 1 := by
    have hdom : ∫ u in (-1 / V)..(1 / V), (V - V ^ 2 * |u|) * Real.cos (u * y) ≤
        ∫ u in (-1 / V)..(1 / V), (V - V ^ 2 * |u|) :=
      intervalIntegral.integral_mono_on hle
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun u hu ↦ mul_le_of_le_one_right (hK_nn u hu) (Real.cos_le_one _)
    exact hdom.trans_eq (fejer_tent_integral_eq_one hV)
  have h1sub : 1 - c ≤ y ^ 2 / (2 * V ^ 2) := by
    have hsub_eq : 1 - c = ∫ u in (-1 / V)..(1 / V),
        (V - V ^ 2 * |u|) * (1 - Real.cos (u * y)) := by
      have hint1 : IntervalIntegrable (fun u ↦ V - V ^ 2 * |u|) volume (-1 / V) (1 / V) :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hint2 : IntervalIntegrable (fun u ↦ (V - V ^ 2 * |u|) * Real.cos (u * y))
          volume (-1 / V) (1 / V) :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      dsimp only [c]
      conv_lhs => arg 1; rw [← fejer_tent_integral_eq_one hV]
      rw [← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr fun u _ ↦ by ring
    have hdom : ∫ u in (-1 / V)..(1 / V), (V - V ^ 2 * |u|) * (1 - Real.cos (u * y)) ≤
        ∫ u in (-1 / V)..(1 / V), (V - V ^ 2 * |u|) * (y ^ 2 / (2 * V ^ 2)) := by
      refine intervalIntegral.integral_mono_on hle
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu ↦ ?_
      have h1cos : 1 - Real.cos (u * y) ≤ y ^ 2 / (2 * V ^ 2) := by
        have hsin : 1 - Real.cos (u * y) = 2 * Real.sin (u * y / 2) ^ 2 := by
          have := Real.cos_sq_add_sin_sq (u * y / 2)
          have h2 := Real.cos_two_mul (u * y / 2)
          rw [show 2 * (u * y / 2) = u * y by ring] at h2
          linarith
        have hsin_le : Real.sin (u * y / 2) ^ 2 ≤ (u * y / 2) ^ 2 := by
          have h1 := Real.abs_sin_le_abs (x := u * y / 2)
          rw [← sq_abs (Real.sin (u * y / 2)), ← sq_abs (u * y / 2)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have habs : |u| ≤ 1 / V := abs_le.mpr ⟨by rw [neg_div] at hu; exact hu.1, hu.2⟩
        have hu2 : u ^ 2 ≤ (1 / V) ^ 2 := by
          rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        calc 1 - Real.cos (u * y) = 2 * Real.sin (u * y / 2) ^ 2 := hsin
          _ ≤ 2 * (u * y / 2) ^ 2 := by linarith
          _ = u ^ 2 * y ^ 2 / 2 := by ring
          _ ≤ (1 / V) ^ 2 * y ^ 2 / 2 := by gcongr
          _ = y ^ 2 / (2 * V ^ 2) := by ring
      exact mul_le_mul_of_nonneg_left h1cos (hK_nn u hu)
    rw [hsub_eq]
    refine hdom.trans_eq ?_
    rw [intervalIntegral.integral_mul_const, fejer_tent_integral_eq_one hV, one_mul]
  exact ⟨hc_nn, h1_le, h1sub⟩

private lemma sum_primesInRange_one_div_le {A B : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ primesInRange A B, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log B / Real.log A) + 60 := by
  have hB : 2 ≤ B := hA.trans hAB
  have hmB := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hB)).2
  have hmA := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hA)).1
  have hlogA_pos : 0 < Real.log A := Real.log_pos (by linarith)
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  have h15A : 15 / Real.log A ≤ 15 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) (Real.log_pos one_lt_two)
      (Real.log_le_log two_pos hA)
  have h15B : 15 / Real.log B ≤ 15 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) (Real.log_pos one_lt_two)
      (Real.log_le_log two_pos hB)
  have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have heq : Nat.primesLE ⌊B⌋₊ = Nat.primesLE ⌊A⌋₊ ∪ primesInRange A B := by
    ext p; simp only [Nat.mem_primesLE, Finset.mem_union, mem_primesInRange]
    constructor
    · rintro ⟨hpB, hpr⟩
      by_cases hpA : (p : ℝ) ≤ A
      · exact Or.inl ⟨(Nat.le_floor_iff (by linarith)).mpr hpA, hpr⟩
      · exact Or.inr ⟨hpr, lt_of_not_ge hpA, (Nat.le_floor_iff (by linarith)).mp hpB⟩
    · rintro (⟨hpA, hpr⟩ | ⟨hpr, _, hpB⟩)
      · exact ⟨Nat.le_trans hpA (Nat.floor_mono hAB), hpr⟩
      · exact ⟨(Nat.le_floor_iff (by linarith)).mpr hpB, hpr⟩
  have hdisj : Disjoint (Nat.primesLE ⌊A⌋₊) (primesInRange A B) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      rw [Nat.mem_primesLE] at h1; rw [mem_primesInRange] at h2
      have := (Nat.le_floor_iff (by linarith)).mp h1.1
      linarith [h2.2.1]
  have hsum_eq : ∑ p ∈ primesInRange A B, (1 : ℝ) / (p : ℝ) =
      EulerProduct.mertensSecondSum B - EulerProduct.mertensSecondSum A := by
    rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq, heq,
      Finset.sum_union hdisj]
    ring
  rw [hsum_eq, Real.log_div hlogB_pos.ne' hlogA_pos.ne']
  have h30a : 15 / Real.log A ≤ 30 := h15A.trans (by
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]; linarith)
  have h30b : 15 / Real.log B ≤ 30 := h15B.trans (by
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]; linarith)
  linarith

private lemma sum_primesInRange_one_div_mul_log_sq_le {V x : ℝ} (hV : 2 ≤ V) :
    ∑ p ∈ primesInRange (Real.exp V) x, (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) ≤
      128 / V ^ 2 := by
  have hV_pos : 0 < V := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℕ := ⌊Real.log (Real.log x / V) / Real.log 2⌋₊ + 1
  let shell : ℕ → Finset ℕ := fun k ↦
    primesInRange (Real.exp ((2 : ℝ) ^ k * V)) (Real.exp ((2 : ℝ) ^ (k + 1) * V))
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) shell := fun i _ j _ hij ↦ by
    change Disjoint (shell i) (shell j)
    refine Finset.disjoint_left.mpr fun p hi hj ↦ ?_
    have hi' := mem_primesInRange.mp hi
    have hj' := mem_primesInRange.mp hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : Real.exp ((2 : ℝ) ^ (i + 1) * V) ≤ Real.exp ((2 : ℝ) ^ j * V) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt)) hV_pos.le)
      linarith
    · have hle : Real.exp ((2 : ℝ) ^ (j + 1) * V) ≤ Real.exp ((2 : ℝ) ^ i * V) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hgt)) hV_pos.le)
      linarith
  have hcov : primesInRange (Real.exp V) x ⊆ (Finset.range K).biUnion shell := fun p hp ↦ by
    obtain ⟨hpr, hgt, hle⟩ := mem_primesInRange.mp hp
    have hlogp_gt : V < Real.log (p : ℝ) := by
      rw [← Real.log_exp V]; exact Real.log_lt_log (Real.exp_pos V) hgt
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log x :=
      Real.log_le_log ((Real.exp_pos V).trans hgt) hle
    have hratio_ge1 : 1 ≤ Real.log (p : ℝ) / V := (one_le_div hV_pos).mpr hlogp_gt.le
    set k : ℕ := ⌊Real.log (Real.log (p : ℝ) / V) / Real.log 2⌋₊
    have hk_lt_K : k < K := Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right hlogp_le hV_pos.le)) hlog2_pos.le))
    have hlo_exp : (2 : ℝ) ^ k * V ≤ Real.log (p : ℝ) := by
      have h1 := (le_div_iff₀ hlog2_pos).mp (Nat.floor_le
        (div_nonneg (Real.log_nonneg hratio_ge1) hlog2_pos.le))
      have h2 := Real.exp_le_exp.mpr h1
      rw [← Real.log_pow, Real.exp_log (by positivity),
        Real.exp_log (div_pos (hV_pos.trans hlogp_gt) hV_pos)] at h2
      exact (le_div_iff₀ hV_pos).mp h2
    have hhi_exp : Real.log (p : ℝ) < (2 : ℝ) ^ (k + 1) * V := by
      have h1 := (div_lt_iff₀ hlog2_pos).mp
        (Nat.lt_floor_add_one (Real.log (Real.log (p : ℝ) / V) / Real.log 2))
      have h2 := Real.exp_lt_exp.mpr h1
      rw [show ((k : ℝ) + 1) * Real.log 2 = Real.log ((2 : ℝ) ^ (k + 1)) by
          rw [Real.log_pow, Nat.cast_add, Nat.cast_one],
        Real.exp_log (div_pos (hV_pos.trans hlogp_gt) hV_pos), Real.exp_log (by positivity)] at h2
      exact (div_lt_iff₀ hV_pos).mp h2
    have hp_ge_lo : Real.exp ((2 : ℝ) ^ k * V) ≤ (p : ℝ) := by
      simpa [Real.exp_log (Nat.cast_pos.mpr hpr.pos)] using Real.exp_le_exp.mpr hlo_exp
    have hp_lt_hi : (p : ℝ) < Real.exp ((2 : ℝ) ^ (k + 1) * V) := by
      simpa [Real.exp_log (Nat.cast_pos.mpr hpr.pos)] using Real.exp_lt_exp.mpr hhi_exp
    rcases eq_or_lt_of_le hp_ge_lo with heq | hlt
    · have hk0 : k ≠ 0 := by
        intro hk_z; rw [hk_z, pow_zero, one_mul] at heq; linarith
      refine Finset.mem_biUnion.mpr ⟨k - 1, Finset.mem_range.mpr (by omega),
        mem_primesInRange.mpr ⟨hpr, ?_, ?_⟩⟩
      · have hlt_k : (2 : ℝ) ^ (k - 1) * V < (2 : ℝ) ^ k * V := by
          have : (2 : ℝ) ^ (k - 1) < (2 : ℝ) ^ k :=
            pow_lt_pow_right₀ one_lt_two (Nat.sub_lt (Nat.pos_of_ne_zero hk0) one_pos)
          nlinarith
        exact (Real.exp_lt_exp.mpr hlt_k).trans_eq heq
      · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]; exact heq.symm.le
    · exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt_K,
        mem_primesInRange.mpr ⟨hpr, hlt, hp_lt_hi.le⟩⟩
  have hshell : ∀ k : ℕ,
      ∑ p ∈ shell k, (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) ≤
        64 / V ^ 2 * (1 / 4 : ℝ) ^ k := fun k ↦ by
    have h2V_ge2 : 2 ≤ (2 : ℝ) ^ k * V := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
      nlinarith
    have hA_ge2 : 2 ≤ Real.exp ((2 : ℝ) ^ k * V) :=
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
        (Real.exp_le_exp.mpr (by linarith))
    have hAB : Real.exp ((2 : ℝ) ^ k * V) ≤ Real.exp ((2 : ℝ) ^ (k + 1) * V) :=
      Real.exp_le_exp.mpr (by rw [pow_succ]; nlinarith [pow_nonneg (zero_le_two (α := ℝ)) k])
    have hm := sum_primesInRange_one_div_le hA_ge2 hAB
    rw [Real.log_exp, Real.log_exp,
      show (2 : ℝ) ^ (k + 1) * V / ((2 : ℝ) ^ k * V) = 2 by
        rw [pow_succ]; have : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp] at hm
    have hm64 : ∑ p ∈ shell k, (1 : ℝ) / (p : ℝ) ≤ 64 := by linarith [Real.log_two_lt_d9]
    have hterm : ∀ p ∈ shell k, (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) ≤
        (1 / ((2 : ℝ) ^ k * V) ^ 2) * (1 / (p : ℝ)) := fun p hp ↦ by
      obtain ⟨hpr, hgt, _⟩ := mem_primesInRange.mp hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hlogp_ge : (2 : ℝ) ^ k * V ≤ Real.log (p : ℝ) := by
        rw [← Real.log_exp ((2 : ℝ) ^ k * V)]
        exact Real.log_le_log (Real.exp_pos _) hgt.le
      have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hlogp_ge
      have hsq : ((2 : ℝ) ^ k * V) ^ 2 ≤ (Real.log (p : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith) hlogp_ge
      rw [one_div_mul_one_div, mul_comm (((2 : ℝ) ^ k * V) ^ 2)]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left hsq hp_pos.le)
    calc ∑ p ∈ shell k, (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2)
        ≤ ∑ p ∈ shell k, (1 / ((2 : ℝ) ^ k * V) ^ 2) * (1 / (p : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (1 / ((2 : ℝ) ^ k * V) ^ 2) * ∑ p ∈ shell k, (1 : ℝ) / (p : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / ((2 : ℝ) ^ k * V) ^ 2) * 64 := by gcongr
      _ = 64 / V ^ 2 * (1 / 4 : ℝ) ^ k := by
          rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
            one_div_pow]
          have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
          have hV0 : V ^ 2 ≠ 0 := by positivity
          field_simp
  have hgeom : ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1),
      show ((1 / 4 : ℝ) ^ K - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ K) by ring]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) K]
  calc ∑ p ∈ primesInRange (Real.exp V) x, (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2)
      ≤ ∑ p ∈ (Finset.range K).biUnion shell,
          (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
    _ = ∑ k ∈ Finset.range K,
          ∑ p ∈ shell k, (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ k ∈ Finset.range K, (64 / V ^ 2 * (1 / 4 : ℝ) ^ k) :=
        Finset.sum_le_sum fun k _ ↦ hshell k
    _ = (64 / V ^ 2) * ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ (64 / V ^ 2) * (4 / 3) := by gcongr
    _ ≤ 128 / V ^ 2 := by
        rw [show (64 / V ^ 2) * (4 / 3) = (256 / 3) / V ^ 2 by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg V)

/-- **Fejér-average distance monotonicity**: there exists an absolute constant $C > 0$ such that
for any $f : \mathbb{N} \to \mathbb{C}$ with $\|f(p)\| \le 1$ on primes, $x \ge 3$,
$2 \le V \le \log x$, $T \ge 1$, $|t| \le T / 2$, and any uniform lower bound
$M \le \mathbb{D}^2(f, n^{is}; x)$ on $[-T, T]$,
$$M - \log\left(\frac{\log x}{V}\right) - C \le \mathbb{D}^2(f, n^{it}; e^V).$$ -/
theorem exists_distanceSq_exp_ge_sub_log_div :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℕ → ℂ}, (∀ p, p.Prime → ‖f p‖ ≤ 1) →
      ∀ {x V T t M : ℝ}, 3 ≤ x → 2 ≤ V → V ≤ Real.log x → 1 ≤ T → |t| ≤ T / 2 →
        (∀ s ∈ Set.Icc (-T) T, M ≤ distanceSq f (archTwist s) x) →
          M - Real.log (Real.log x / V) - C ≤
            distanceSq f (archTwist t) (Real.exp V) := by
  refine ⟨600, by norm_num, fun {f} hf {x V T t M} hx hV hVx hT ht hM ↦ ?_⟩
  have hV_pos : 0 < V := by linarith
  have hle_V : (-1 / V) ≤ (1 / V) := by rw [neg_div]; linarith [div_pos one_pos hV_pos]
  have heV_ge2 : 2 ≤ Real.exp V :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr (by linarith))
  have heV_le_x : Real.exp V ≤ x := by
    calc Real.exp V ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr hVx
      _ = x := Real.exp_log (by linarith)
  have hK_nn : ∀ u ∈ Set.Icc (-1 / V) (1 / V), 0 ≤ V - V ^ 2 * |u| := fun u hu ↦ by
    have habs : |u| ≤ 1 / V := abs_le.mpr ⟨by rw [neg_div] at hu; exact hu.1, hu.2⟩
    calc V - V ^ 2 * |u| ≥ V - V ^ 2 * (1 / V) := by gcongr
      _ = 0 := by have := hV_pos.ne'; field_simp; ring
  have hK_sub : ∀ u ∈ Set.Icc (-1 / V) (1 / V), t + u ∈ Set.Icc (-T) T := fun u hu ↦ by
    have h1V_le : 1 / V ≤ T / 2 := by
      have : 1 / V ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hV
      linarith
    have hu_abs : |u| ≤ T / 2 :=
      (abs_le.mpr ⟨by rw [neg_div] at hu; exact hu.1, hu.2⟩).trans h1V_le
    exact abs_le.mp ((abs_add_le t u).trans (by linarith))
  have hcont_d : Continuous (fun s : ℝ ↦ distanceSq f (archTwist s) x) :=
    continuous_distanceSq_archTwist f x
  have hint_M : M ≤ ∫ u in (-1 / V)..(1 / V),
      (V - V ^ 2 * |u|) * distanceSq f (archTwist (t + u)) x := by
    have hcont_K : Continuous fun u : ℝ ↦ V - V ^ 2 * |u| :=
      continuous_const.sub (continuous_const.mul continuous_abs)
    have hcont_rhs : Continuous fun u : ℝ ↦
        (V - V ^ 2 * |u|) * distanceSq f (archTwist (t + u)) x :=
      hcont_K.mul (hcont_d.comp (continuous_const.add continuous_id))
    have hmono := intervalIntegral.integral_mono_on hle_V
      ((hcont_K.intervalIntegrable (μ := volume) (-1 / V) (1 / V)).mul_const M)
      (hcont_rhs.intervalIntegrable _ _) fun u hu ↦
        mul_le_mul_of_nonneg_left (hM (t + u) (hK_sub u hu)) (hK_nn u hu)
    rwa [intervalIntegral.integral_mul_const, fejer_tent_integral_eq_one hV_pos, one_mul] at hmono
  let c : ℕ → ℝ := fun p ↦ ∫ u in (-1 / V)..(1 / V),
    (V - V ^ 2 * |u|) * Real.cos (u * Real.log (p : ℝ))
  have hdist_avg : ∫ u in (-1 / V)..(1 / V),
      (V - V ^ 2 * |u|) * distanceSq f (archTwist (t + u)) x =
      ∑ p ∈ primesInRange 0 x,
        (1 - c p * (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ) := by
    have hterm_eq : ∀ p ∈ primesInRange 0 x, ∀ u : ℝ,
        (V - V ^ 2 * |u|) *
          ((1 - (f p * starRingEnd ℂ (archTwist (t + u) p)).re) / (p : ℝ)) =
          ((V - V ^ 2 * |u|) - (f p * starRingEnd ℂ (archTwist t p)).re *
            ((V - V ^ 2 * |u|) * Real.cos (u * Real.log (p : ℝ))) -
            (f p * starRingEnd ℂ (archTwist t p)).im *
              ((V - V ^ 2 * |u|) * Real.sin (u * Real.log (p : ℝ)))) / (p : ℝ) := by
      intro p hp u
      have hpr := (mem_primesInRange.mp hp).1
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have harch : archTwist (t + u) p = archTwist t p * archTwist u p := by
        rw [archTwist_apply_of_ne_zero _ hpr.ne_zero, archTwist_apply_of_ne_zero _ hpr.ne_zero,
          archTwist_apply_of_ne_zero _ hpr.ne_zero, ← Complex.cpow_add _ _ hp_ne]
        congr 1; push_cast; ring
      have hconj : starRingEnd ℂ (archTwist u p) =
          Complex.exp (-Complex.I * ((u * Real.log (p : ℝ) : ℝ) : ℂ)) := by
        rw [archTwist_apply_of_ne_zero _ hpr.ne_zero, Complex.cpow_def_of_ne_zero hp_ne,
          ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le,
          ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
          Complex.conj_ofReal]
        congr 1; push_cast; ring
      have hcos_im : (starRingEnd ℂ (archTwist u p)).re = Real.cos (u * Real.log (p : ℝ)) ∧
          (starRingEnd ℂ (archTwist u p)).im = -Real.sin (u * Real.log (p : ℝ)) := by
        rw [hconj, show -Complex.I * ((u * Real.log (p : ℝ) : ℝ) : ℂ) =
          (((-(u * Real.log (p : ℝ)) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
        exact ⟨rfl, rfl⟩
      rw [harch, map_mul, ← mul_assoc, Complex.mul_re, hcos_im.1, hcos_im.2]
      ring
    have hsum_eq : ∀ u : ℝ, (V - V ^ 2 * |u|) * distanceSq f (archTwist (t + u)) x =
        ∑ p ∈ primesInRange 0 x,
          (V - V ^ 2 * |u|) *
            ((1 - (f p * starRingEnd ℂ (archTwist (t + u) p)).re) / (p : ℝ)) := fun u ↦ by
      rw [distanceSq_def, distanceSqOn_def, Finset.mul_sum]
    simp_rw [hsum_eq]
    rw [intervalIntegral.integral_finsetSum fun p hp ↦ by
      have hcont_p : Continuous fun u : ℝ ↦ (V - V ^ 2 * |u|) *
          ((1 - (f p * starRingEnd ℂ (archTwist (t + u) p)).re) / (p : ℝ)) := by
        simp_rw [hterm_eq p hp]
        exact (((by fun_prop : Continuous fun u : ℝ ↦ V - V ^ 2 * |u|).sub
          (continuous_const.mul ((by fun_prop : Continuous fun u : ℝ ↦
            V - V ^ 2 * |u|).mul (Real.continuous_cos.comp (by fun_prop))))).sub
          (continuous_const.mul ((by fun_prop : Continuous fun u : ℝ ↦
            V - V ^ 2 * |u|).mul (Real.continuous_sin.comp (by fun_prop))))).div_const _
      exact hcont_p.intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp_rw [hterm_eq p hp]
    rw [intervalIntegral.integral_div]
    have h1 : IntervalIntegrable (fun u : ℝ ↦ V - V ^ 2 * |u|) volume (-1 / V) (1 / V) :=
      (continuous_const.sub (continuous_const.mul continuous_abs)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun u : ℝ ↦ (f p * starRingEnd ℂ (archTwist t p)).re *
        ((V - V ^ 2 * |u|) * Real.cos (u * Real.log (p : ℝ)))) volume (-1 / V) (1 / V) :=
      (((continuous_const.sub (continuous_const.mul continuous_abs)).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable
        _ _).const_mul _
    have h3 : IntervalIntegrable (fun u : ℝ ↦ (f p * starRingEnd ℂ (archTwist t p)).im *
        ((V - V ^ 2 * |u|) * Real.sin (u * Real.log (p : ℝ)))) volume (-1 / V) (1 / V) :=
      (((continuous_const.sub (continuous_const.mul continuous_abs)).mul
        (Real.continuous_sin.comp (continuous_id.mul continuous_const))).intervalIntegrable
        _ _).const_mul _
    rw [intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      fejer_tent_integral_eq_one hV_pos, fejer_tent_sin_integral_eq_zero, mul_zero, sub_zero]
    dsimp only [c]; ring
  have hsplit_primes : primesInRange 0 x =
      primesInRange 0 (Real.exp V) ∪ primesInRange (Real.exp V) x := by
    ext p; simp only [mem_primesInRange, Finset.mem_union]
    constructor
    · rintro ⟨hpr, _, hpx⟩
      by_cases hpe : (p : ℝ) ≤ Real.exp V
      · exact Or.inl ⟨hpr, Nat.cast_pos.mpr hpr.pos, hpe⟩
      · exact Or.inr ⟨hpr, lt_of_not_ge hpe, hpx⟩
    · rintro (⟨hpr, _, hpe⟩ | ⟨hpr, _, hpx⟩)
      · exact ⟨hpr, Nat.cast_pos.mpr hpr.pos, hpe.trans heV_le_x⟩
      · exact ⟨hpr, Nat.cast_pos.mpr hpr.pos, hpx⟩
  have hdisj_primes : Disjoint (primesInRange 0 (Real.exp V)) (primesInRange (Real.exp V) x) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have := (mem_primesInRange.mp h1).2.2
      have := (mem_primesInRange.mp h2).2.1
      linarith
  have hc_bounds : ∀ p ∈ primesInRange 0 x,
      0 ≤ c p ∧ c p ≤ 1 ∧ 1 - c p ≤ (Real.log (p : ℝ)) ^ 2 / (2 * V ^ 2) := fun p hp ↦
    fejer_tent_cos_bounds hV_pos
      (Real.log_pos (by exact_mod_cast (mem_primesInRange.mp hp).1.one_lt))
  have hre_le1 : ∀ p, p.Prime → (f p * starRingEnd ℂ (archTwist t p)).re ≤ 1 := fun p hpr ↦ by
    calc (f p * starRingEnd ℂ (archTwist t p)).re
        ≤ ‖f p * starRingEnd ℂ (archTwist t p)‖ := Complex.re_le_norm _
      _ = ‖f p‖ * ‖archTwist t p‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ 1 * 1 := mul_le_mul (hf p hpr) (norm_archTwist_le_one t p) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hre_ge_neg1 : ∀ p, p.Prime → -1 ≤ (f p * starRingEnd ℂ (archTwist t p)).re := fun p hpr ↦ by
    have hnorm : ‖f p * starRingEnd ℂ (archTwist t p)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul (hf p hpr) (norm_archTwist_le_one t p) (norm_nonneg _) zero_le_one).trans_eq
        (mul_one 1)
    exact neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hnorm)
  have hlow_sum : ∑ p ∈ primesInRange 0 (Real.exp V),
      (1 - c p * (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ) ≤
      distanceSq f (archTwist t) (Real.exp V) + 10 := by
    have hterm_le : ∀ p ∈ primesInRange 0 (Real.exp V),
        (1 - c p * (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ) ≤
          (1 - (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ) +
            Real.log (p : ℝ) / (2 * V * (p : ℝ)) := fun p hp ↦ by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (mem_primesInRange.mp hp).1.pos
      have hpr := (mem_primesInRange.mp hp).1
      have hpx : (p : ℝ) ≤ Real.exp V := (mem_primesInRange.mp hp).2.2
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      have hlogp_leV : Real.log (p : ℝ) ≤ V := by
        rw [← Real.log_exp V]; exact Real.log_le_log hp_pos hpx
      have ⟨_, hc1, h1c⟩ := hc_bounds p (hsplit_primes.symm ▸ Finset.mem_union_left _ hp)
      have hnum : 1 - c p * (f p * starRingEnd ℂ (archTwist t p)).re ≤
          (1 - (f p * starRingEnd ℂ (archTwist t p)).re) + (1 - c p) := by
        nlinarith [hre_le1 p hpr]
      have hsq : Real.log (p : ℝ) ^ 2 ≤ V * Real.log (p : ℝ) := by nlinarith
      have h1c' : 1 - c p ≤ Real.log (p : ℝ) / (2 * V) :=
        h1c.trans (by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith)
      calc (1 - c p * (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ)
          ≤ ((1 - (f p * starRingEnd ℂ (archTwist t p)).re) + Real.log (p : ℝ) / (2 * V)) /
              (p : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hp_pos.le
        _ = (1 - (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ) +
              Real.log (p : ℝ) / (2 * V * (p : ℝ)) := by ring
    have hm1 := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le heV_ge2)).2
    have hsub_le : primesInRange 0 (Real.exp V) = Nat.primesLE ⌊Real.exp V⌋₊ := by
      ext p; simp only [mem_primesInRange, Nat.mem_primesLE]
      exact ⟨fun ⟨hpr, _, hpe⟩ ↦ ⟨(Nat.le_floor_iff (Real.exp_pos V).le).mpr hpe, hpr⟩,
        fun ⟨hpe, hpr⟩ ↦ ⟨hpr, Nat.cast_pos.mpr hpr.pos,
          (Nat.le_floor_iff (Real.exp_pos V).le).mp hpe⟩⟩
    calc ∑ p ∈ primesInRange 0 (Real.exp V),
            (1 - c p * (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ)
        ≤ ∑ p ∈ primesInRange 0 (Real.exp V),
            ((1 - (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ) +
              Real.log (p : ℝ) / (2 * V * (p : ℝ))) := Finset.sum_le_sum hterm_le
      _ = distanceSq f (archTwist t) (Real.exp V) +
            (1 / (2 * V)) * ∑ p ∈ Nat.primesLE ⌊Real.exp V⌋₊, Real.log (p : ℝ) / (p : ℝ) := by
          rw [Finset.sum_add_distrib, distanceSq_def, distanceSqOn_def, ← hsub_le, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ distanceSq f (archTwist t) (Real.exp V) + (1 / (2 * V)) * (V + 7) := by
          gcongr; rw [Real.log_exp] at hm1; linarith
      _ ≤ distanceSq f (archTwist t) (Real.exp V) + 10 := by
          have : (1 / (2 * V)) * (V + 7) ≤ 10 := by
            rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
          linarith
  have hhigh_sum : ∑ p ∈ primesInRange (Real.exp V) x,
      (1 - c p * (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ) ≤
      Real.log (Real.log x / V) + 590 := by
    have hterm_le : ∀ p ∈ primesInRange (Real.exp V) x,
        (1 - c p * (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ) ≤
          (1 : ℝ) / (p : ℝ) + 4 * V ^ 2 / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) := fun p hp ↦ by
      have hpr := (mem_primesInRange.mp hp).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
      have ⟨hc0, _, _⟩ := hc_bounds p (hsplit_primes.symm ▸ Finset.mem_union_right _ hp)
      have hcp_le : c p ≤ 4 * V ^ 2 / (Real.log (p : ℝ)) ^ 2 := by
        dsimp only [c]
        rw [fejer_tent_cos_integral_eq hV_pos hlogp_pos]
        have h1cos : 1 - Real.cos (Real.log (p : ℝ) / V) ≤ 2 := by
          linarith [Real.neg_one_le_cos (Real.log (p : ℝ) / V)]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg V]) (sq_nonneg _)
      have hre_ge := hre_ge_neg1 p hpr
      have hnum : 1 - c p * (f p * starRingEnd ℂ (archTwist t p)).re ≤ 1 + c p := by nlinarith
      calc (1 - c p * (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ)
          ≤ (1 + 4 * V ^ 2 / (Real.log (p : ℝ)) ^ 2) / (p : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hp_pos.le
        _ = (1 : ℝ) / (p : ℝ) + 4 * V ^ 2 / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) := by ring
    have hm1 := sum_primesInRange_one_div_le heV_ge2 heV_le_x
    rw [Real.log_exp] at hm1
    have hm2 := sum_primesInRange_one_div_mul_log_sq_le (x := x) hV
    calc ∑ p ∈ primesInRange (Real.exp V) x,
            (1 - c p * (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ)
        ≤ ∑ p ∈ primesInRange (Real.exp V) x,
            ((1 : ℝ) / (p : ℝ) + 4 * V ^ 2 / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2)) :=
          Finset.sum_le_sum hterm_le
      _ = (∑ p ∈ primesInRange (Real.exp V) x, (1 : ℝ) / (p : ℝ)) +
            4 * V ^ 2 * ∑ p ∈ primesInRange (Real.exp V) x,
              (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ (Real.log (Real.log x / V) + 60) + 4 * V ^ 2 * (128 / V ^ 2) := by gcongr
      _ = Real.log (Real.log x / V) + 572 := by
          have : V ^ 2 ≠ 0 := by positivity
          field_simp; ring
      _ ≤ Real.log (Real.log x / V) + 590 := by linarith
  have htotal : M ≤ distanceSq f (archTwist t) (Real.exp V) +
      Real.log (Real.log x / V) + 600 := by
    calc M ≤ ∫ u in (-1 / V)..(1 / V),
          (V - V ^ 2 * |u|) * distanceSq f (archTwist (t + u)) x := hint_M
      _ = ∑ p ∈ primesInRange 0 x,
            (1 - c p * (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ) := hdist_avg
      _ = (∑ p ∈ primesInRange 0 (Real.exp V),
            (1 - c p * (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ)) +
            ∑ p ∈ primesInRange (Real.exp V) x,
              (1 - c p * (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ) := by
          rw [hsplit_primes, Finset.sum_union hdisj_primes]
      _ ≤ (distanceSq f (archTwist t) (Real.exp V) + 10) + (Real.log (Real.log x / V) + 590) :=
          add_le_add hlow_sum hhigh_sum
      _ = distanceSq f (archTwist t) (Real.exp V) + Real.log (Real.log x / V) + 600 := by ring
  linarith

end FejerMonotonicity

end Pretentious
