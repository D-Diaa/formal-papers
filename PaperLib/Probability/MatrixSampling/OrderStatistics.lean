module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.Integration

/-!
# Log-Weighted Bernoulli Maximum Order Statistics

This module proves Rudelson–Vershynin's sharp two-sided expectation bounds for the log-weighted
maximum of independent Bernoulli-selected nonnegative sequences,
together with an elementary probability-space Cauchy–Schwarz inequality for square roots:

1. **Square-Root Cauchy–Schwarz and Log-Sqrt Concavity Bounds**:
   Establishes probability-space square-root Cauchy–Schwarz and Jensen's inequality for
   `u ↦ √(log(e + u))` on `[0, ∞)` using only `Real.log_le_sub_one_of_pos`.
2. **Two-Sided Bernoulli Order Statistics (`bernoulli_weighted_log_max_le`,
   `bernoulli_weighted_log_max_ge`, `bernoulli_weighted_log_max_bounds`)**:
   Proves exact upper constant `4 * δ` and lower constant `δ / (4 * e)` for
   `∫ ω, √(log(e + ∑ j, ξ_j(ω))) * max_j (ξ_j(ω) a_j) ∂μ` whenever `2 / n < δ ≤ 1`, plus a concrete
   nontrivial `Fin 3` witness.

## Main declarations

* `ProbabilityTheory.bernoulli_weighted_log_max_le`
* `ProbabilityTheory.bernoulli_weighted_log_max_ge`
* `ProbabilityTheory.bernoulli_weighted_log_max_bounds`
* `ProbabilityTheory.exists_bernoulli_order_statistics_witness`
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### 1. Elementary Integral, Concavity, and Exponential Helpers -/

section OrderStatisticsHelpers

private lemma integrable_sum_os {ι α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) ν) : Integrable (fun a ↦ ∑ i ∈ s, f i a) ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s' hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_os {ι α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ a, (∑ i ∈ s, f i a) ∂ν = ∑ i ∈ s, ∫ a, f i a ∂ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s' hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s')
    have h2 := integrable_sum_os s' fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [integral_add h1 h2, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma measurable_sup'_os {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a ↦ s.sup' hs (fun i ↦ f i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t _ hne ih =>
    simp_rw [Finset.sup'_cons hne]
    exact (hf i (Finset.mem_cons_self i t)).max
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma sum_zero_one_bounds {n : ℕ} (s : Finset (Fin n)) {v : Fin n → ℝ}
    (hv : ∀ j, v j = 0 ∨ v j = 1) : 0 ≤ ∑ r ∈ s, v r ∧ ∑ r ∈ s, v r ≤ n := by
  have h0 (r : Fin n) : 0 ≤ v r := by rcases hv r with h | h <;> linarith
  have h1 (r : Fin n) : v r ≤ 1 := by rcases hv r with h | h <;> linarith
  refine ⟨Finset.sum_nonneg fun r _ ↦ h0 r, ?_⟩
  calc ∑ r ∈ s, v r ≤ ∑ r : Fin n, v r := Finset.sum_le_univ_sum_of_nonneg h0
    _ ≤ ∑ _r : Fin n, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ h1 r
    _ = n := by simp

private lemma prod_one_sub_zero_one_bounds {ι : Type*} (s : Finset ι) {v : ι → ℝ}
    (hv : ∀ i, v i = 0 ∨ v i = 1) :
    0 ≤ ∏ i ∈ s, (1 - v i) ∧ (∏ i ∈ s, (1 - v i)) ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi]
    rcases hv i with h0 | h1
    · simp [h0, ih.1, ih.2]
    · simp [h1]

private lemma integral_sqrt_mul_sqrt_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ}
    (hf_nn : ∀ᵐ a ∂ν, 0 ≤ f a) (hg_nn : ∀ᵐ a ∂ν, 0 ≤ g a)
    (hf_int : Integrable f ν) (hg_int : Integrable g ν)
    (hfg_int : Integrable (fun a ↦ Real.sqrt (f a) * Real.sqrt (g a)) ν) :
    ∫ a, Real.sqrt (f a) * Real.sqrt (g a) ∂ν ≤
      Real.sqrt (∫ a, f a ∂ν) * Real.sqrt (∫ a, g a ∂ν) := by
  set F : ℝ := ∫ a, f a ∂ν
  set G : ℝ := ∫ a, g a ∂ν
  set I : ℝ := ∫ a, Real.sqrt (f a) * Real.sqrt (g a) ∂ν
  have hF0 : 0 ≤ F := integral_nonneg_of_ae hf_nn
  have hG0 : 0 ≤ G := integral_nonneg_of_ae hg_nn
  have hbound : ∀ {t : ℝ}, 0 < t → 2 * I ≤ t ^ 2 * F + (1 / t ^ 2) * G := by
    intro t ht
    have hpt : ∀ᵐ a ∂ν, 2 * (Real.sqrt (f a) * Real.sqrt (g a)) ≤
        t ^ 2 * f a + (1 / t ^ 2) * g a := by
      filter_upwards [hf_nn, hg_nn] with a hfa hga
      have hsq : 0 ≤ (t * Real.sqrt (f a) - (1 / t) * Real.sqrt (g a)) ^ 2 := sq_nonneg _
      have hexp : (t * Real.sqrt (f a) - (1 / t) * Real.sqrt (g a)) ^ 2 =
          t ^ 2 * (Real.sqrt (f a)) ^ 2 + (1 / t ^ 2) * (Real.sqrt (g a)) ^ 2 -
            2 * (Real.sqrt (f a) * Real.sqrt (g a)) := by
        field_simp [ht.ne']; ring
      rw [hexp, Real.sq_sqrt hfa, Real.sq_sqrt hga] at hsq
      linarith
    have hr1 := hf_int.const_mul (t ^ 2)
    have hr2 := hg_int.const_mul (1 / t ^ 2)
    have hint := integral_mono_ae (hfg_int.const_mul 2) (hr1.add hr2) hpt
    dsimp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_add hr1 hr2, integral_const_mul, integral_const_mul] at hint
    exact hint
  by_contra hlt
  push Not at hlt
  have hI_pos : 0 < I := lt_of_le_of_lt (by positivity) hlt
  rcases hF0.eq_or_lt with hFz | hF_pos
  · rcases hG0.eq_or_lt with hGz | hG_pos
    · have hb := hbound zero_lt_one
      rw [← hFz, ← hGz] at hb; linarith
    · have hb := hbound (Real.sqrt_pos.mpr (div_pos hG_pos hI_pos))
      rw [← hFz, Real.sq_sqrt (div_nonneg hG0 hI_pos.le)] at hb
      have hdiv : (1 / (G / I)) * G = I := by field_simp [hG_pos.ne', hI_pos.ne']
      linarith
  · rcases hG0.eq_or_lt with hGz | hG_pos
    · have hb := hbound (Real.sqrt_pos.mpr (div_pos hI_pos hF_pos))
      rw [← hGz, Real.sq_sqrt (div_nonneg hI_pos.le hF0)] at hb
      have hdiv : (I / F) * F = I := div_mul_cancel₀ I hF_pos.ne'
      linarith
    · have hrt_pos : 0 < Real.sqrt G / Real.sqrt F :=
        div_pos (Real.sqrt_pos.mpr hG_pos) (Real.sqrt_pos.mpr hF_pos)
      have hb := hbound (Real.sqrt_pos.mpr hrt_pos)
      rw [Real.sq_sqrt hrt_pos.le] at hb
      have hF_rt : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF_pos
      have hG_rt : 0 < Real.sqrt G := Real.sqrt_pos.mpr hG_pos
      have hFsq : Real.sqrt F * Real.sqrt F = F := Real.mul_self_sqrt hF0
      have hGsq : Real.sqrt G * Real.sqrt G = G := Real.mul_self_sqrt hG0
      have h1 : (Real.sqrt G / Real.sqrt F) * F = Real.sqrt F * Real.sqrt G := by
        calc (Real.sqrt G / Real.sqrt F) * F
            = (Real.sqrt G / Real.sqrt F) * (Real.sqrt F * Real.sqrt F) := by rw [hFsq]
          _ = Real.sqrt F * Real.sqrt G := by field_simp [hF_rt.ne']
      have h2 : (1 / (Real.sqrt G / Real.sqrt F)) * G = Real.sqrt F * Real.sqrt G := by
        calc (1 / (Real.sqrt G / Real.sqrt F)) * G
            = (Real.sqrt F / Real.sqrt G) * (Real.sqrt G * Real.sqrt G) := by rw [one_div_div, hGsq]
          _ = Real.sqrt F * Real.sqrt G := by field_simp [hG_rt.ne']
      linarith

private lemma integral_sqrt_log_exp_add_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {Y : α → ℝ} (hY_meas : Measurable Y)
    (hY_nn : ∀ᵐ a ∂ν, 0 ≤ Y a) {K : ℝ} (hY_bdd : ∀ᵐ a ∂ν, Y a ≤ K) :
    ∫ a, Real.sqrt (Real.log (Real.exp 1 + Y a)) ∂ν ≤
      Real.sqrt (Real.log (Real.exp 1 + ∫ a, Y a ∂ν)) := by
  have hY_int : Integrable Y ν := by
    refine Integrable.of_bound hY_meas.aestronglyMeasurable (max K 0) ?_
    filter_upwards [hY_nn, hY_bdd] with a h0 hK
    rw [Real.norm_of_nonneg h0]
    exact hK.trans (le_max_left K 0)
  let g (a : α) : ℝ := Real.log (Real.exp 1 + Y a)
  have hg_meas : Measurable g :=
    Real.measurable_log.comp (hY_meas.const_add (Real.exp 1))
  have hg_ge1 : ∀ᵐ a ∂ν, 1 ≤ g a := by
    filter_upwards [hY_nn] with a ha
    have h1_eq : (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    rw [h1_eq]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hg_int : Integrable g ν := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable
      (Real.log (Real.exp 1 + max K 0)) ?_
    filter_upwards [hY_nn, hg_ge1, hY_bdd] with a ha0 h1 hK
    rw [Real.norm_of_nonneg (zero_le_one.trans h1)]
    exact Real.log_le_log (by positivity) (by linarith [le_max_left K 0])
  have hsq_int : Integrable (fun a ↦ Real.sqrt (g a)) ν := by
    refine Integrable.of_bound (Real.continuous_sqrt.measurable.comp hg_meas).aestronglyMeasurable
      (Real.sqrt (Real.log (Real.exp 1 + max K 0))) ?_
    filter_upwards [hY_nn, hY_bdd] with a ha0 hK
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith [le_max_left K 0]))
  have hcs : ∫ a, Real.sqrt (g a) ∂ν ≤ Real.sqrt (∫ a, g a ∂ν) := by
    have h := integral_sqrt_mul_sqrt_le (hg_ge1.mono fun _ h ↦ zero_le_one.trans h)
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one) hg_int (integrable_const 1)
      (by simpa [Real.sqrt_one, mul_one] using hsq_int)
    simpa [Real.sqrt_one, mul_one] using h
  set m : ℝ := Real.exp 1 + ∫ a, Y a ∂ν
  have hm_pos : 0 < m := add_pos_of_pos_of_nonneg (Real.exp_pos 1) (integral_nonneg_of_ae hY_nn)
  have hlog_le : ∫ a, g a ∂ν ≤ Real.log m := by
    have hpt : ∀ᵐ a ∂ν, g a - Real.log m ≤ (Real.exp 1 + Y a) * m⁻¹ - 1 := by
      filter_upwards [hY_nn] with a ha
      have hpos : 0 < Real.exp 1 + Y a := by positivity
      have hdiv : g a - Real.log m = Real.log ((Real.exp 1 + Y a) / m) :=
        (Real.log_div hpos.ne' hm_pos.ne').symm
      rw [hdiv, ← div_eq_mul_inv]
      exact Real.log_le_sub_one_of_pos (div_pos hpos hm_pos)
    have hl_int : Integrable (fun a ↦ g a - Real.log m) ν :=
      hg_int.sub (integrable_const (Real.log m))
    have hr_int1 : Integrable (fun a ↦ (Real.exp 1 + Y a) * m⁻¹) ν := by
      simpa only [Pi.add_apply] using ((integrable_const (Real.exp 1)).add hY_int).mul_const m⁻¹
    have hr_int : Integrable (fun a ↦ (Real.exp 1 + Y a) * m⁻¹ - 1) ν :=
      hr_int1.sub (integrable_const 1)
    have hint := integral_mono_ae hl_int hr_int hpt
    rw [integral_sub hg_int (integrable_const _), integral_sub hr_int1 (integrable_const 1),
      integral_mul_const, integral_add (integrable_const _) hY_int] at hint
    simp only [integral_const, probReal_univ, one_smul] at hint
    have hcancel : m * m⁻¹ = 1 := mul_inv_cancel₀ hm_pos.ne'
    dsimp only [m] at hcancel
    linarith
  exact hcs.trans (Real.sqrt_le_sqrt hlog_le)

private lemma sqrt_log_exp_add_one_add_le_sqrt_three {x : ℝ} (hx : 2 < x) :
    Real.sqrt (Real.log (Real.exp 1 + 1 + x)) ≤ Real.sqrt 3 * Real.sqrt (Real.log x) := by
  have hexp_third : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have h := Real.add_one_le_exp (-1 / 3 : ℝ)
    have hmul : Real.exp (-1 / 3 : ℝ) * Real.exp (1 / 3 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 3 : ℝ)]
  have hexp1 : Real.exp 1 ≤ 27 / 8 := by
    have hcube : Real.exp 1 = Real.exp (1 / 3 : ℝ) * (Real.exp (1 / 3 : ℝ)) ^ 2 := by
      have h3 : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]; ring
    have hsq : (Real.exp (1 / 3 : ℝ)) ^ 2 ≤ 9 / 4 := by
      nlinarith [Real.exp_pos (1 / 3 : ℝ)]
    rw [hcube]
    nlinarith [Real.exp_pos (1 / 3 : ℝ), sq_nonneg (Real.exp (1 / 3 : ℝ))]
  have hxcube : Real.exp 1 + 1 + x ≤ x ^ 3 := by
    have hpoly : 0 < (x - 2) * (x ^ 2 + 2 * x + 3) := by nlinarith
    nlinarith
  have hlog : Real.log (Real.exp 1 + 1 + x) ≤ 3 * Real.log x := by
    calc Real.log (Real.exp 1 + 1 + x)
        ≤ Real.log (x ^ 3) := Real.log_le_log (by positivity) hxcube
      _ = 3 * Real.log x := by rw [Real.log_pow]; ring
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_le_sqrt hlog

private lemma one_sub_pow_floor_inv_le_three_fifths {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    (1 - δ) ^ ⌊1 / δ⌋₊ ≤ 3 / 5 := by
  set k : ℕ := ⌊1 / δ⌋₊
  have h2_le_inv : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  have hk_ge2 : 2 ≤ k := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast h2_le_inv)
  have hinv_lt : 1 / δ < (k : ℝ) + 1 := Nat.lt_floor_add_one (1 / δ)
  have hkδ_gt : (2 / 3 : ℝ) ≤ (k : ℝ) * δ := by
    have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
    have h1 : 1 < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ0).mp hinv_lt
    have h2 : (k : ℝ) + 1 ≤ (3 / 2 : ℝ) * k := by linarith
    nlinarith
  have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have hpow : (1 - δ) ^ k ≤ Real.exp (-(k : ℝ) * δ) := by
    calc (1 - δ) ^ k ≤ (Real.exp (-δ)) ^ k :=
          pow_le_pow_left₀ (by linarith) h1 k
      _ = Real.exp (-(k : ℝ) * δ) := by rw [← Real.exp_nat_mul]; ring_nf
  have hexp_23 : Real.exp (-(2 / 3 : ℝ)) ≤ 3 / 5 := by
    have h := Real.add_one_le_exp (2 / 3 : ℝ)
    have hmul : Real.exp (-(2 / 3 : ℝ)) * Real.exp (2 / 3 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-(2 / 3 : ℝ))]
  exact hpow.trans ((Real.exp_le_exp.mpr (by linarith)).trans hexp_23)

private lemma inv_exp_one_le_one_sub_pow_floor_pred {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Real.exp 1)⁻¹ ≤ (1 - δ) ^ (⌊1 / δ⌋₊ - 1) := by
  set k : ℕ := ⌊1 / δ⌋₊
  have hk_ge1 : 1 ≤ k :=
    (Nat.le_floor_iff (by positivity)).mpr (by simpa using (one_le_div hδ0).mpr hδ1)
  rcases eq_or_lt_of_le hk_ge1 with h1 | hk_gt1
  · rw [← h1, Nat.sub_self, pow_zero]
    exact inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)
  · have hδ_lt1 : δ < 1 := by
      by_contra hge; push Not at hge
      have hδ_eq1 : δ = 1 := le_antisymm hδ1 hge
      have hk1 : k = 1 := by simp [k, hδ_eq1]
      omega
    have hsub_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt1
    have hk_le : (k : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
    have hkδ_le : (k : ℝ) * δ ≤ 1 := (le_div_iff₀ hδ0).mp hk_le
    have hpred_le : ((k - 1 : ℕ) : ℝ) * (δ / (1 - δ)) ≤ 1 := by
      rw [Nat.cast_sub hk_ge1, Nat.cast_one]
      rw [← le_div_iff₀ (div_pos hδ0 hsub_pos), div_div_eq_mul_div, one_mul]
      rw [le_div_iff₀ hδ0]
      linarith
    have hstep1 : 1 / (1 - δ) ≤ Real.exp (δ / (1 - δ)) := by
      have hrew : 1 / (1 - δ) = δ / (1 - δ) + 1 := by field_simp [hsub_pos.ne']; ring
      rw [hrew]; exact Real.add_one_le_exp _
    have hpow : (1 / (1 - δ)) ^ (k - 1) ≤ Real.exp 1 := by
      calc (1 / (1 - δ)) ^ (k - 1)
          ≤ (Real.exp (δ / (1 - δ))) ^ (k - 1) :=
            pow_le_pow_left₀ (by positivity) hstep1 (k - 1)
        _ = Real.exp (((k - 1 : ℕ) : ℝ) * (δ / (1 - δ))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hpred_le
    rw [one_div, inv_pow] at hpow
    have hp_pos : 0 < (1 - δ) ^ (k - 1) := pow_pos hsub_pos _
    exact (inv_le_comm₀ (Real.exp_pos 1) hp_pos).mpr hpow

private lemma bernoulli_subsum_variance_le {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (Jk : Finset (Fin n))
    {ξ : Fin n → Ω → ℝ} (hξ_ind : iIndepFun ξ μ) (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_01 : ∀ j, ∀ᵐ ω ∂μ, ξ j ω = 0 ∨ ξ j ω = 1) (hξ_mean : ∀ j, ∫ ω, ξ j ω ∂μ = δ) :
    Integrable (fun ω ↦ (∑ r ∈ Jk, ξ r ω - (Jk.card : ℝ) * δ) ^ 2) μ ∧
    ∫ ω, (∑ r ∈ Jk, ξ r ω - (Jk.card : ℝ) * δ) ^ 2 ∂μ ≤ (Jk.card : ℝ) * δ := by
  have hξ_int (r : Fin n) : Integrable (ξ r) μ := by
    refine Integrable.of_bound (hξ_meas r).aestronglyMeasurable 1 ?_
    filter_upwards [hξ_01 r] with ω hω; rcases hω with h | h <;> simp [h]
  let η (r : Fin n) (ω : Ω) : ℝ := ξ r ω - δ
  have hη_meas (r : Fin n) : Measurable (η r) := (hξ_meas r).sub_const δ
  have hη_ind : iIndepFun η μ :=
    hξ_ind.comp (fun _ x ↦ x - δ) (fun _ ↦ measurable_id.sub_const δ)
  have hη_mean0 (r : Fin n) : ∫ ω, η r ω ∂μ = 0 := by
    dsimp only [η]
    rw [integral_sub (hξ_int r) (integrable_const δ), hξ_mean r, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hη_prod_int (r s : Fin n) : Integrable (fun ω ↦ η r ω * η s ω) μ := by
    refine Integrable.of_bound ((hη_meas r).mul (hη_meas s)).aestronglyMeasurable 1 ?_
    filter_upwards [hξ_01 r, hξ_01 s] with ω hr hs
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |η r ω| ≤ 1 := by
      dsimp [η]; rcases hr with h | h <;> (rw [abs_le]; constructor <;> linarith)
    have h2 : |η s ω| ≤ 1 := by
      dsimp [η]; rcases hs with h | h <;> (rw [abs_le]; constructor <;> linarith)
    nlinarith [abs_nonneg (η r ω), abs_nonneg (η s ω)]
  have hsum_η (ω : Ω) :
      (∑ r ∈ Jk, ξ r ω - (Jk.card : ℝ) * δ) ^ 2 = ∑ r ∈ Jk, ∑ s ∈ Jk, η r ω * η s ω := by
    have h1 : ∑ r ∈ Jk, ξ r ω - (Jk.card : ℝ) * δ = ∑ r ∈ Jk, η r ω := by
      dsimp only [η]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [h1, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
  simp_rw [hsum_η]
  refine ⟨integrable_sum_os Jk fun r _ ↦ integrable_sum_os Jk fun s _ ↦ hη_prod_int r s, ?_⟩
  rw [integral_sum_os Jk fun r _ ↦ integrable_sum_os Jk fun s _ ↦ hη_prod_int r s]
  have hrow (r : Fin n) (hr : r ∈ Jk) : ∫ ω, (∑ s ∈ Jk, η r ω * η s ω) ∂μ ≤ δ := by
    rw [integral_sum_os Jk fun s _ ↦ hη_prod_int r s]
    have horth (s : Fin n) (_ : s ∈ Jk) :
        ∫ ω, η r ω * η s ω ∂μ = if s = r then ∫ ω, (η r ω) ^ 2 ∂μ else 0 := by
      by_cases hsr : s = r
      · subst hsr; simp [sq]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsr]
        have hind := hη_ind.indepFun (Ne.symm hsr)
        rw [hind.integral_fun_mul_eq_mul_integral (hη_meas r).aestronglyMeasurable
          (hη_meas s).aestronglyMeasurable, hη_mean0 r, zero_mul]
    rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq' Jk r,
      ite_eq_left_iff.mpr fun h ↦ absurd hr h]
    have hsq_eq : ∀ᵐ ω ∂μ, (η r ω) ^ 2 = ξ r ω * (1 - 2 * δ) + δ ^ 2 := by
      filter_upwards [hξ_01 r] with ω hω
      dsimp only [η]; rcases hω with h | h <;> (rw [h]; ring)
    rw [integral_congr_ae hsq_eq,
      integral_add ((hξ_int r).mul_const _) (integrable_const _),
      integral_mul_const, hξ_mean r, integral_const, probReal_univ, smul_eq_mul, one_mul]
    nlinarith
  calc ∑ r ∈ Jk, ∫ ω, (∑ s ∈ Jk, η r ω * η s ω) ∂μ
      ≤ ∑ _r ∈ Jk, δ := Finset.sum_le_sum hrow
    _ = (Jk.card : ℝ) * δ := by simp

private lemma bernoulli_tail_sqrt_log_ge {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ_lo : 2 / (n : ℝ) < δ) (hδ_hi : δ ≤ 1)
    {ξ : Fin n → Ω → ℝ} (hξ_ind : iIndepFun ξ μ) (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_01 : ∀ j, ∀ᵐ ω ∂μ, ξ j ω = 0 ∨ ξ j ω = 1) (hξ_mean : ∀ j, ∫ ω, ξ j ω ∂μ = δ) :
    let Jk : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ ⌊1 / δ⌋₊ ≤ (j : ℕ)
    (1 / 4 : ℝ) * Real.sqrt (Real.log (δ * n)) ≤
      ∫ ω, Real.sqrt (Real.log (Real.exp 1 + ∑ r ∈ Jk, ξ r ω)) ∂μ := by
  intro Jk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h2_lt_dn : 2 < δ * n := (div_lt_iff₀ hn_pos).mp hδ_lo
  have hδ0 : 0 < δ := pos_of_mul_pos_left (by linarith) hn_pos.le
  set S' : Ω → ℝ := fun ω ↦ ∑ r ∈ Jk, ξ r ω
  have hS'_meas : Measurable S' := Finset.measurable_sum Jk fun r _ ↦ hξ_meas r
  have hS'_0n : ∀ᵐ ω ∂μ, 0 ≤ S' ω ∧ S' ω ≤ n := by
    filter_upwards [ae_all_iff.mpr hξ_01] with ω hω
    exact sum_zero_one_bounds Jk hω
  let L' (ω : Ω) : ℝ := Real.sqrt (Real.log (Real.exp 1 + S' ω))
  have hL'_meas : Measurable L' :=
    Real.continuous_sqrt.measurable.comp
      (Real.measurable_log.comp (hS'_meas.const_add (Real.exp 1)))
  have hL'_ge1 : ∀ᵐ ω ∂μ, 1 ≤ L' ω := by
    filter_upwards [hS'_0n] with ω ⟨h0, _⟩
    dsimp only [L']
    have hexp_le : Real.log (Real.exp 1) ≤ Real.log (Real.exp 1 + S' ω) :=
      Real.log_le_log (Real.exp_pos 1) (by linarith)
    rw [Real.log_exp 1] at hexp_le
    exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hexp_le)
  have hL'_int : Integrable L' μ := by
    refine Integrable.of_bound hL'_meas.aestronglyMeasurable
      (Real.sqrt (Real.log (Real.exp 1 + n))) ?_
    filter_upwards [hL'_ge1, hS'_0n] with ω h1 ⟨h0, hn_le⟩
    rw [Real.norm_of_nonneg (zero_le_one.trans h1)]
    exact Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith))
  rcases le_or_gt (δ * n) (Real.exp 16) with hsmall | hlarge
  · have hlog_le : Real.sqrt (Real.log (δ * n)) ≤ 4 := by
      have h1 : Real.log (δ * n) ≤ 16 := by simpa using Real.log_le_log (by linarith) hsmall
      have h4_eq : (4 : ℝ) = Real.sqrt 16 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4_eq]; exact Real.sqrt_le_sqrt h1
    have hint1 : (1 : ℝ) ≤ ∫ ω, L' ω ∂μ := by
      simpa using integral_mono_ae (integrable_const 1) hL'_int hL'_ge1
    linarith
  · set k : ℕ := ⌊1 / δ⌋₊
    have hk_lt_n : k < n := by
      have hk_le : (k : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
      have hinv_lt_n : 1 / δ < n := by rw [div_lt_iff₀ hδ0]; linarith
      exact_mod_cast hk_le.trans_lt hinv_lt_n
    have hcard_Jk : Jk.card = n - k := by
      have hcomp : Jk = Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k) := by
        ext j; simp [Jk, k, one_div]
      rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Fin.card_filter_val_lt, min_eq_right hk_lt_n.le]
    set m' : ℝ := (Jk.card : ℝ) * δ
    have hexp16 : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp 16]
    have hm'_ge : δ * n - 1 ≤ m' := by
      have hkδ : (k : ℝ) * δ ≤ 1 := (le_div_iff₀ hδ0).mp (Nat.floor_le (by positivity))
      dsimp only [m']
      rw [hcard_Jk, Nat.cast_sub hk_lt_n.le]; linarith
    have hm'_gt16 : 16 < m' := by linarith
    obtain ⟨hsq_int, hvar_le⟩ :=
      bernoulli_subsum_variance_le hδ0.le hδ_hi Jk hξ_ind hξ_meas hξ_01 hξ_mean
    set c : ℝ := (1 / Real.sqrt 2) * Real.sqrt (Real.log (δ * n))
    have hc_nn : 0 ≤ c := by positivity
    have hpt : ∀ᵐ ω ∂μ, c * (1 - (4 / m' ^ 2) * (S' ω - m') ^ 2) ≤ L' ω := by
      filter_upwards [hS'_0n, hL'_ge1] with ω ⟨_, _⟩ hL1
      rcases le_or_gt (S' ω) (m' / 2) with hlow | hhigh
      · have hsq_ge : (m' / 2) ^ 2 ≤ (S' ω - m') ^ 2 := by nlinarith
        have h1 : 1 - (4 / m' ^ 2) * (S' ω - m') ^ 2 ≤ 0 := by
          have heq : (4 / m' ^ 2) * (m' / 2) ^ 2 = 1 := by field_simp [hm'_gt16.ne']; ring
          have := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ 4 / m' ^ 2)
          linarith
        exact (mul_nonpos_of_nonneg_of_nonpos hc_nn h1).trans (zero_le_one.trans hL1)
      · have hexp1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        have hsum_ge : Real.sqrt (δ * n) ≤ Real.exp 1 + S' ω := by
          have h1 : Real.sqrt (δ * n) ≤ (δ * n + 1) / 2 := by
            have := sq_nonneg (Real.sqrt (δ * n) - 1)
            nlinarith [Real.sq_sqrt (show 0 ≤ δ * n by linarith)]
          linarith
        have hlog_ge : (1 / 2 : ℝ) * Real.log (δ * n) ≤ Real.log (Real.exp 1 + S' ω) := by
          have hrt : Real.log (Real.sqrt (δ * n)) = (1 / 2 : ℝ) * Real.log (δ * n) := by
            rw [Real.log_sqrt (by linarith)]; ring
          rw [← hrt]
          exact Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hsum_ge
        have hL_ge_c : c ≤ L' ω := by
          dsimp only [c, L']
          rw [show (1 / Real.sqrt 2) * Real.sqrt (Real.log (δ * n)) =
            Real.sqrt ((1 / 2 : ℝ) * Real.log (δ * n)) by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one]]
          exact Real.sqrt_le_sqrt hlog_ge
        have h1_le : 1 - (4 / m' ^ 2) * (S' ω - m') ^ 2 ≤ 1 := by
          have : 0 ≤ (4 / m' ^ 2) * (S' ω - m') ^ 2 := by positivity
          linarith
        exact (mul_le_of_le_one_right hc_nn h1_le).trans hL_ge_c
    have hl_int := ((integrable_const (1 : ℝ)).sub (hsq_int.const_mul (4 / m' ^ 2))).const_mul c
    have hint := integral_mono_ae hl_int hL'_int hpt
    rw [integral_const_mul] at hint
    dsimp only [Pi.sub_apply] at hint
    rw [integral_sub (integrable_const 1) (hsq_int.const_mul _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul] at hint
    have hvar_div : (4 / m' ^ 2) * ∫ ω, (S' ω - m') ^ 2 ∂μ ≤ 1 / 4 := by
      calc (4 / m' ^ 2) * ∫ ω, (S' ω - m') ^ 2 ∂μ
          ≤ (4 / m' ^ 2) * m' := mul_le_mul_of_nonneg_left hvar_le (by positivity)
        _ = 4 / m' := by field_simp [hm'_gt16.ne']
        _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hc_quarter : (1 / 4 : ℝ) * Real.sqrt (Real.log (δ * n)) ≤ (3 / 4 : ℝ) * c := by
      dsimp only [c]
      have hrt2 : Real.sqrt 2 ≤ 2 := by
        have h2_eq : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        rw [h2_eq]; exact Real.sqrt_le_sqrt (by norm_num)
      have h3 : (1 / 4 : ℝ) ≤ (3 / 4 : ℝ) * (1 / Real.sqrt 2) := by
        rw [mul_one_div, le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]; linarith
      exact (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)).trans_eq (mul_assoc _ _ _)
    nlinarith

private lemma bernoulli_single_sqrt_log_le {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ_lo : 2 / (n : ℝ) < δ)
    {ξ : Fin n → Ω → ℝ} (hξ_ind : iIndepFun ξ μ) (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_01 : ∀ j, ∀ᵐ ω ∂μ, ξ j ω = 0 ∨ ξ j ω = 1) (hξ_mean : ∀ j, ∫ ω, ξ j ω ∂μ = δ)
    (i : Fin n) :
    Integrable (fun ω ↦ ξ i ω * Real.sqrt (Real.log (Real.exp 1 + ∑ j : Fin n, ξ j ω))) μ ∧
    ∫ ω, ξ i ω * Real.sqrt (Real.log (Real.exp 1 + ∑ j : Fin n, ξ j ω)) ∂μ ≤
      δ * Real.sqrt 3 * Real.sqrt (Real.log (δ * n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h2_lt_dn : 2 < δ * n := (div_lt_iff₀ hn_pos).mp hδ_lo
  have hδ0 : 0 < δ := pos_of_mul_pos_left (by linarith) hn_pos.le
  have hξ_int (r : Fin n) : Integrable (ξ r) μ := by
    refine Integrable.of_bound (hξ_meas r).aestronglyMeasurable 1 ?_
    filter_upwards [hξ_01 r] with ω hω; rcases hω with h | h <;> simp [h]
  let T : Finset (Fin n) := Finset.univ.erase i
  let ST (ω : Ω) : ℝ := ∑ r ∈ T, ξ r ω
  have hdisj : Disjoint ({i} : Finset (Fin n)) T := by simp [T]
  have hind_tup := hξ_ind.indepFun_finset ({i} : Finset (Fin n)) T hdisj hξ_meas
  have inst_cnt1 : Countable ({i} : Finset (Fin n)) := Finite.to_countable
  have inst_cnt2 : Countable T := Finite.to_countable
  let φ1 : (({i} : Finset (Fin n)) → ℝ) → ℝ := fun u ↦ u ⟨i, Finset.mem_singleton_self i⟩
  let φ2 : (T → ℝ) → ℝ := fun v ↦ Real.sqrt (Real.log (Real.exp 1 + (1 + ∑ r : T, v r)))
  have hm1 : Measurable φ1 := measurable_pi_apply _
  have hm2 : Measurable φ2 :=
    Real.continuous_sqrt.measurable.comp (Real.measurable_log.comp
      (((Finset.measurable_sum Finset.univ fun r _ ↦ measurable_pi_apply r).const_add 1).const_add
        (Real.exp 1)))
  have hind := hind_tup.comp hm1 hm2
  have hST_eq (ω : Ω) : ∑ r : T, ξ r.1 ω = ST ω := Finset.sum_attach T (fun r ↦ ξ r ω)
  have hae_eq : ∀ᵐ ω ∂μ,
      ξ i ω * Real.sqrt (Real.log (Real.exp 1 + ∑ j : Fin n, ξ j ω)) =
        ξ i ω * Real.sqrt (Real.log (Real.exp 1 + (1 + ST ω))) := by
    filter_upwards [hξ_01 i] with ω hω
    rcases hω with h0 | h1
    · simp [h0]
    · dsimp only [ST, T]
      rw [h1, ← Finset.add_sum_erase Finset.univ (fun r ↦ ξ r ω) (Finset.mem_univ i), h1]
  have hRHS_int : Integrable
      (fun ω ↦ ξ i ω * Real.sqrt (Real.log (Real.exp 1 + (1 + ST ω)))) μ := by
    refine Integrable.of_bound ((hξ_meas i).mul
      (Real.continuous_sqrt.measurable.comp (Real.measurable_log.comp
        (((Finset.measurable_sum T fun r _ ↦ hξ_meas r).const_add 1).const_add
          (Real.exp 1))))).aestronglyMeasurable
      (Real.sqrt (Real.log (Real.exp 1 + 1 + n))) ?_
    filter_upwards [ae_all_iff.mpr hξ_01] with ω hω
    obtain ⟨hST0, hSTn⟩ := sum_zero_one_bounds T hω
    have hξ_nn : 0 ≤ ξ i ω := by rcases hω i with h | h <;> linarith
    have hξ_le1 : ξ i ω ≤ 1 := by rcases hω i with h | h <;> linarith
    rw [Real.norm_of_nonneg (mul_nonneg hξ_nn (Real.sqrt_nonneg _))]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hξ_le1).trans
      (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith)))
  refine ⟨hRHS_int.congr (hae_eq.mono fun _ h ↦ h.symm), ?_⟩
  rw [integral_congr_ae hae_eq]
  have hind_eq := hind.integral_fun_mul_eq_mul_integral
    (hm1.comp (Measurable.of_eval fun r ↦ hξ_meas r.1)).aestronglyMeasurable
    (hm2.comp (Measurable.of_eval fun r ↦ hξ_meas r.1)).aestronglyMeasurable
  dsimp only [Function.comp_apply, φ1, φ2] at hind_eq
  simp_rw [hST_eq] at hind_eq
  rw [hind_eq, hξ_mean i]
  have hY_meas : Measurable (fun ω ↦ 1 + ST ω) :=
    (Finset.measurable_sum T fun r _ ↦ hξ_meas r).const_add 1
  have hY_nn : ∀ᵐ ω ∂μ, 0 ≤ 1 + ST ω := by
    filter_upwards [ae_all_iff.mpr hξ_01] with ω hω
    linarith [(sum_zero_one_bounds T hω).1]
  have hY_bdd : ∀ᵐ ω ∂μ, 1 + ST ω ≤ 1 + n := by
    filter_upwards [ae_all_iff.mpr hξ_01] with ω hω
    linarith [(sum_zero_one_bounds T hω).2]
  have hjens := integral_sqrt_log_exp_add_le hY_meas hY_nn hY_bdd
  have hmeanY : ∫ ω, (1 + ST ω) ∂μ ≤ 1 + δ * n := by
    rw [integral_add (integrable_const 1) (integrable_sum_os T fun r _ ↦ hξ_int r),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_sum_os T fun r _ ↦ hξ_int r]
    simp only [hξ_mean, Finset.sum_const, nsmul_eq_mul]
    have hcard : (T.card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ T).trans_eq (Fintype.card_fin n)
    nlinarith
  have hpos_m : 0 < Real.exp 1 + ∫ ω, (1 + ST ω) ∂μ :=
    add_pos_of_pos_of_nonneg (Real.exp_pos 1) (integral_nonneg_of_ae hY_nn)
  have hlog_le : Real.sqrt (Real.log (Real.exp 1 + ∫ ω, (1 + ST ω) ∂μ)) ≤
      Real.sqrt 3 * Real.sqrt (Real.log (δ * n)) :=
    (Real.sqrt_le_sqrt (Real.log_le_log hpos_m (by linarith))).trans
      (sqrt_log_exp_add_one_add_le_sqrt_three h2_lt_dn)
  nlinarith [hjens.trans hlog_le]

private lemma bernoulli_none_sqrt_log_le {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ_lo : 2 / (n : ℝ) < δ) (hδ_small : δ ≤ 1 / 2)
    {ξ : Fin n → Ω → ℝ} (hξ_ind : iIndepFun ξ μ) (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_01 : ∀ j, ∀ᵐ ω ∂μ, ξ j ω = 0 ∨ ξ j ω = 1) (hξ_mean : ∀ j, ∫ ω, ξ j ω ∂μ = δ) :
    let Ik : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < ⌊1 / δ⌋₊
    Integrable (fun ω ↦ (∏ i ∈ Ik, (1 - ξ i ω)) *
        Real.sqrt (Real.log (Real.exp 1 + ∑ j : Fin n, ξ j ω))) μ ∧
    ∫ ω, (∏ i ∈ Ik, (1 - ξ i ω)) *
        Real.sqrt (Real.log (Real.exp 1 + ∑ j : Fin n, ξ j ω)) ∂μ ≤
      (3 / 5 : ℝ) * Real.sqrt 3 * Real.sqrt (Real.log (δ * n)) := by
  intro Ik
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h2_lt_dn : 2 < δ * n := (div_lt_iff₀ hn_pos).mp hδ_lo
  have hδ0 : 0 < δ := pos_of_mul_pos_left (by linarith) hn_pos.le
  set k : ℕ := ⌊1 / δ⌋₊
  have hk_lt_n : k < n := by
    have hk_le : (k : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
    have hinv_lt_n : 1 / δ < n := by rw [div_lt_iff₀ hδ0]; linarith
    exact_mod_cast hk_le.trans_lt hinv_lt_n
  have hξ_int (r : Fin n) : Integrable (ξ r) μ := by
    refine Integrable.of_bound (hξ_meas r).aestronglyMeasurable 1 ?_
    filter_upwards [hξ_01 r] with ω hω; rcases hω with h | h <;> simp [h]
  let Jk : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ k ≤ (j : ℕ)
  let Z0 (ω : Ω) : ℝ := ∏ i ∈ Ik, (1 - ξ i ω)
  let SJ (ω : Ω) : ℝ := ∑ r ∈ Jk, ξ r ω
  have hdisj : Disjoint Ik Jk := by
    rw [Finset.disjoint_left]; intro j h1 h2
    exact absurd (Finset.mem_filter.mp h1).2 (not_lt.mpr (Finset.mem_filter.mp h2).2)
  have hind_tup := hξ_ind.indepFun_finset Ik Jk hdisj hξ_meas
  have inst_cnt1 : Countable Ik := Finite.to_countable
  have inst_cnt2 : Countable Jk := Finite.to_countable
  let ψ1 : (Ik → ℝ) → ℝ := fun u ↦ ∏ i : Ik, (1 - u i)
  let ψ2 : (Jk → ℝ) → ℝ := fun v ↦ Real.sqrt (Real.log (Real.exp 1 + ∑ r : Jk, v r))
  have hm1 : Measurable ψ1 :=
    Finset.measurable_prod Finset.univ fun i _ ↦ (measurable_pi_apply i).const_sub 1
  have hm2 : Measurable ψ2 :=
    Real.continuous_sqrt.measurable.comp (Real.measurable_log.comp
      ((Finset.measurable_sum Finset.univ fun r _ ↦ measurable_pi_apply r).const_add (Real.exp 1)))
  have hind := hind_tup.comp hm1 hm2
  have hZ_eq (ω : Ω) : (∏ i : Ik, (1 - ξ i.1 ω)) = Z0 ω :=
    Finset.prod_coe_sort Ik fun i ↦ 1 - ξ i ω
  have hSJ_eq (ω : Ω) : (∑ r : Jk, ξ r.1 ω) = SJ ω := Finset.sum_coe_sort Jk fun r ↦ ξ r ω
  have hae_eq : ∀ᵐ ω ∂μ,
      Z0 ω * Real.sqrt (Real.log (Real.exp 1 + ∑ j : Fin n, ξ j ω)) =
        Z0 ω * Real.sqrt (Real.log (Real.exp 1 + SJ ω)) := by
    filter_upwards [ae_all_iff.mpr hξ_01] with ω hω
    by_cases hall : ∀ i ∈ Ik, ξ i ω = 0
    · have hunion : Ik ∪ Jk = Finset.univ := by
        ext j; simp only [Ik, Jk, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; exact lt_or_ge (j : ℕ) k
      have hS_eq : ∑ j : Fin n, ξ j ω = SJ ω := by
        rw [← hunion, Finset.sum_union hdisj, Finset.sum_eq_zero hall, zero_add]
      rw [hS_eq]
    · push Not at hall
      obtain ⟨i₀, hi₀, hne0⟩ := hall
      have h1 : ξ i₀ ω = 1 := (hω i₀).resolve_left hne0
      have hZ0 : Z0 ω = 0 := Finset.prod_eq_zero hi₀ (by rw [h1, sub_self])
      simp [hZ0]
  have hRHS_int : Integrable (fun ω ↦ Z0 ω * Real.sqrt (Real.log (Real.exp 1 + SJ ω))) μ := by
    refine Integrable.of_bound
      ((Finset.measurable_prod Ik fun i _ ↦ (hξ_meas i).const_sub 1).mul
        (Real.continuous_sqrt.measurable.comp (Real.measurable_log.comp
          ((Finset.measurable_sum Jk fun r _ ↦ hξ_meas r).const_add (Real.exp 1))))
      ).aestronglyMeasurable
      (Real.sqrt (Real.log (Real.exp 1 + n))) ?_
    filter_upwards [ae_all_iff.mpr hξ_01] with ω hω
    obtain ⟨hZ_nn, hZ_le1⟩ := prod_one_sub_zero_one_bounds Ik hω
    obtain ⟨hSJ0, hSJn⟩ := sum_zero_one_bounds Jk hω
    rw [Real.norm_of_nonneg (mul_nonneg hZ_nn (Real.sqrt_nonneg _))]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hZ_le1).trans
      (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith)))
  refine ⟨hRHS_int.congr (hae_eq.mono fun _ h ↦ h.symm), ?_⟩
  rw [integral_congr_ae hae_eq]
  have hind_eq := hind.integral_fun_mul_eq_mul_integral
    (hm1.comp (Measurable.of_eval fun i ↦ hξ_meas i.1)).aestronglyMeasurable
    (hm2.comp (Measurable.of_eval fun r ↦ hξ_meas r.1)).aestronglyMeasurable
  dsimp only [Function.comp_apply, ψ1, ψ2] at hind_eq
  simp_rw [hZ_eq, hSJ_eq] at hind_eq
  rw [hind_eq]
  have hZ_mean : ∫ ω, Z0 ω ∂μ = (1 - δ) ^ k := by
    have hsub_ind : iIndepFun (fun i : Ik ↦ fun ω ↦ 1 - ξ i.1 ω) μ :=
      (hξ_ind.precomp Subtype.val_injective).comp
        (fun _ x ↦ 1 - x) (fun _ ↦ measurable_id.const_sub 1)
    have hprod := hsub_ind.integral_fun_prod_eq_prod_integral
      fun i ↦ ((hξ_meas i.1).const_sub 1).aestronglyMeasurable
    simp_rw [← hZ_eq]
    rw [hprod]
    have h1 (i : Ik) : ∫ ω, (1 - ξ i.1 ω) ∂μ = 1 - δ := by
      rw [integral_sub (integrable_const 1) (hξ_int i.1), integral_const, probReal_univ,
        smul_eq_mul, one_mul, hξ_mean i.1]
    simp_rw [h1]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    dsimp only [Ik]
    rw [Fin.card_filter_val_lt, min_eq_right hk_lt_n.le]
  have hSJ_nn : ∀ᵐ ω ∂μ, 0 ≤ SJ ω := by
    filter_upwards [ae_all_iff.mpr hξ_01] with ω hω
    exact (sum_zero_one_bounds Jk hω).1
  have hSJ_bdd : ∀ᵐ ω ∂μ, SJ ω ≤ n := by
    filter_upwards [ae_all_iff.mpr hξ_01] with ω hω
    exact (sum_zero_one_bounds Jk hω).2
  have hjens := integral_sqrt_log_exp_add_le
    (Finset.measurable_sum Jk fun r _ ↦ hξ_meas r) hSJ_nn hSJ_bdd
  have hmeanSJ : ∫ ω, SJ ω ∂μ ≤ δ * n := by
    rw [integral_sum_os Jk fun r _ ↦ hξ_int r]
    simp only [hξ_mean, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Jk.card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ Jk).trans_eq (Fintype.card_fin n)
    nlinarith
  have hpos_m : 0 < Real.exp 1 + ∫ ω, SJ ω ∂μ :=
    add_pos_of_pos_of_nonneg (Real.exp_pos 1) (integral_nonneg_of_ae hSJ_nn)
  have hlog_le : Real.sqrt (Real.log (Real.exp 1 + ∫ ω, SJ ω ∂μ)) ≤
      Real.sqrt 3 * Real.sqrt (Real.log (δ * n)) :=
    (Real.sqrt_le_sqrt (Real.log_le_log hpos_m (by linarith))).trans
      (sqrt_log_exp_add_one_add_le_sqrt_three h2_lt_dn)
  rw [hZ_mean]
  have h35 := one_sub_pow_floor_inv_le_three_fifths hδ0 hδ_small
  exact (mul_le_mul h35 (hjens.trans hlog_le)
    (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)
    (by norm_num)).trans_eq (by ring)

private lemma bernoulli_unique_hit_integral_ge {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Fin n → ℝ} (ha_nn : ∀ j, 0 ≤ a j)
    {δ : ℝ} (hδ_lo : 2 / (n : ℝ) < δ) (hδ_hi : δ ≤ 1)
    {ξ : Fin n → Ω → ℝ} (hξ_ind : iIndepFun ξ μ) (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_01 : ∀ j, ∀ᵐ ω ∂μ, ξ j ω = 0 ∨ ξ j ω = 1) (hξ_mean : ∀ j, ∫ ω, ξ j ω ∂μ = δ) :
    let Ik : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < ⌊1 / δ⌋₊
    (δ / Real.exp 1) * (∑ j ∈ Ik, a j) ≤
      ∫ ω, (∑ j ∈ Ik, a j * (ξ j ω * ∏ l ∈ Ik.erase j, (1 - ξ l ω))) ∂μ := by
  intro Ik
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h2_lt_dn : 2 < δ * n := (div_lt_iff₀ hn_pos).mp hδ_lo
  have hδ0 : 0 < δ := pos_of_mul_pos_left (by linarith) hn_pos.le
  set k : ℕ := ⌊1 / δ⌋₊
  have hk_lt_n : k < n := by
    have hk_le : (k : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
    have hinv_lt_n : 1 / δ < n := by rw [div_lt_iff₀ hδ0]; linarith
    exact_mod_cast hk_le.trans_lt hinv_lt_n
  have hξ_int (j : Fin n) : Integrable (ξ j) μ := by
    refine Integrable.of_bound (hξ_meas j).aestronglyMeasurable 1 ?_
    filter_upwards [hξ_01 j] with ω hω; rcases hω with h | h <;> simp [h]
  let A_ind (j : Fin n) (ω : Ω) : ℝ := ξ j ω * ∏ l ∈ Ik.erase j, (1 - ξ l ω)
  have hA_int (j : Fin n) : Integrable (A_ind j) μ := by
    refine Integrable.of_bound ((hξ_meas j).mul
      (Finset.measurable_prod (Ik.erase j) fun l _ ↦ (hξ_meas l).const_sub 1)
      ).aestronglyMeasurable 1 ?_
    filter_upwards [ae_all_iff.mpr hξ_01] with ω hω
    obtain ⟨hp0, hp1⟩ := prod_one_sub_zero_one_bounds (Ik.erase j) hω
    have h0 : 0 ≤ A_ind j ω := mul_nonneg (by rcases hω j with h | h <;> linarith) hp0
    have h1 : A_ind j ω ≤ 1 := by
      dsimp only [A_ind]
      rcases hω j with h | h
      · rw [h, zero_mul]; norm_num
      · rw [h, one_mul]; exact hp1
    rw [Real.norm_of_nonneg h0]; exact h1
  rw [integral_sum_os Ik fun j _ ↦ (hA_int j).const_mul (a j), Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [integral_const_mul, mul_comm (δ / Real.exp 1)]
  refine mul_le_mul_of_nonneg_left ?_ (ha_nn j)
  let g : Fin n → Ω → ℝ := fun i ω ↦ if i = j then ξ j ω else 1 - ξ i ω
  have hg_ind : iIndepFun (fun i : Ik ↦ g i.1) μ := by
    have hpre := hξ_ind.precomp (Subtype.val_injective : Function.Injective (Subtype.val : Ik → _))
    have heq : (fun i : Ik ↦ g i.1) =
        fun i : Ik ↦ (fun x : ℝ ↦ if i.1 = j then x else 1 - x) ∘ ξ i.1 := by
      ext i ω; dsimp [g]; split_ifs with hij
      · subst hij; rfl
      · rfl
    rw [heq]
    exact hpre.comp _ fun i ↦ by split_ifs <;> fun_prop
  have hg_prod (ω : Ω) : A_ind j ω = ∏ i : Ik, g i.1 ω := by
    rw [Finset.prod_coe_sort Ik (fun i ↦ g i ω),
      ← Finset.mul_prod_erase Ik (fun i ↦ g i ω) hj]
    dsimp only [A_ind, g]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    congr 1
    exact Finset.prod_congr rfl fun l hl ↦
      (ite_eq_right_iff.mpr fun hlj ↦ absurd hlj (Finset.ne_of_mem_erase hl)).symm
  simp_rw [hg_prod]
  rw [hg_ind.integral_fun_prod_eq_prod_integral fun i ↦ by
    dsimp [g]; split_ifs
    · exact (hξ_meas j).aestronglyMeasurable
    · exact ((hξ_meas i.1).const_sub 1).aestronglyMeasurable]
  rw [Finset.prod_coe_sort Ik (fun i ↦ ∫ ω, g i ω ∂μ),
    ← Finset.mul_prod_erase Ik (fun i ↦ ∫ ω, g i ω ∂μ) hj]
  have hmean_j : ∫ ω, g j ω ∂μ = δ := by simp [g, hξ_mean j]
  have hmean_l (l : Fin n) (hl : l ∈ Ik.erase j) : ∫ ω, g l ω ∂μ = 1 - δ := by
    have hlj : l ≠ j := Finset.ne_of_mem_erase hl
    have hdef : g l = fun ω ↦ 1 - ξ l ω := by ext ω; simp [g, hlj]
    rw [hdef, integral_sub (integrable_const 1) (hξ_int l), integral_const, probReal_univ,
      smul_eq_mul, one_mul, hξ_mean l]
  rw [hmean_j, Finset.prod_congr rfl hmean_l, Finset.prod_const]
  have hcard_er : (Ik.erase j).card = k - 1 := by
    rw [Finset.card_erase_of_mem hj]
    dsimp only [Ik]
    rw [Fin.card_filter_val_lt, min_eq_right hk_lt_n.le]
  rw [hcard_er, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_exp_one_le_one_sub_pow_floor_pred hδ0 hδ_hi) hδ0.le

end OrderStatisticsHelpers

/-! ### 2. Log-Weighted Bernoulli Maximum Order Statistics -/

section OrderStatisticsMain

private lemma weighted_max_le_sum_prefix_add_compl {n k : ℕ} [NeZero n] (hk_lt_n : k < n)
    {a : Fin n → ℝ} (ha_anti : Antitone a) (ha_nn : ∀ j, 0 ≤ a j)
    {x : Fin n → ℝ} (hx : ∀ j, x j = 0 ∨ x j = 1) (L_val : ℝ) (hL_nn : 0 ≤ L_val) :
    let Ik : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k
    L_val * (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ x j * a j) ≤
      (∑ i ∈ Ik, a i * (x i * L_val)) + a ⟨k, hk_lt_n⟩ * ((∏ i ∈ Ik, (1 - x i)) * L_val) := by
  intro Ik
  let Z0 : ℝ := ∏ i ∈ Ik, (1 - x i)
  let jk : Fin n := ⟨k, hk_lt_n⟩
  suffices hM_le : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ x j * a j) ≤
      (∑ i ∈ Ik, x i * a i) + Z0 * a jk by
    calc L_val * (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ x j * a j)
        ≤ L_val * ((∑ i ∈ Ik, x i * a i) + Z0 * a jk) := mul_le_mul_of_nonneg_left hM_le hL_nn
      _ = (∑ i ∈ Ik, a i * (x i * L_val)) + a jk * (Z0 * L_val) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · ring
  have hZ0_nn : 0 ≤ Z0 * a jk :=
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ by rcases hx i with h | h <;> linarith) (ha_nn jk)
  have hsum_nn : 0 ≤ ∑ i ∈ Ik, x i * a i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by rcases hx i with h | h <;> linarith) (ha_nn i)
  by_cases hex : ∃ i ∈ Ik, x i = 1
  · obtain ⟨i₀, hi₀, hx1⟩ := hex
    refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    by_cases hj : j ∈ Ik
    · have hle : x j * a j ≤ ∑ i ∈ Ik, x i * a i :=
        Finset.single_le_sum (fun i _ ↦ mul_nonneg
          (by rcases hx i with h | h <;> linarith) (ha_nn i)) hj
      linarith
    · have hkj : k ≤ (j : ℕ) := by
        simp only [Ik, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj; exact hj
      have hi₀_lt : (i₀ : ℕ) < (j : ℕ) := lt_of_lt_of_le (Finset.mem_filter.mp hi₀).2 hkj
      have haj_le : a j ≤ x i₀ * a i₀ := by
        rw [hx1, one_mul]; exact ha_anti (Fin.le_def.mpr hi₀_lt.le)
      have hle : x i₀ * a i₀ ≤ ∑ i ∈ Ik, x i * a i :=
        Finset.single_le_sum (fun i _ ↦ mul_nonneg
          (by rcases hx i with h | h <;> linarith) (ha_nn i)) hi₀
      rcases hx j with h | h <;> [rw [h, zero_mul]; rw [h, one_mul]] <;> linarith
  · push Not at hex
    have hx0 (i : Fin n) (hi : i ∈ Ik) : x i = 0 := (hx i).resolve_right (hex i hi)
    have hZ0_eq1 : Z0 = 1 := Finset.prod_eq_one fun i hi ↦ by rw [hx0 i hi, sub_zero]
    rw [hZ0_eq1, one_mul]
    refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    by_cases hj : j ∈ Ik
    · rw [hx0 j hj, zero_mul]; linarith [ha_nn jk]
    · have hkj : (jk : ℕ) ≤ (j : ℕ) := by
        simp only [Ik, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj; exact hj
      have haj : a j ≤ a jk := ha_anti (Fin.le_def.mpr hkj)
      rcases hx j with h | h <;> [rw [h, zero_mul]; rw [h, one_mul]] <;> linarith [ha_nn jk]

private lemma bernoulli_weighted_log_max_le_of_half_lt {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Fin n → ℝ} (ha_anti : Antitone a) (ha_nn : ∀ j, 0 ≤ a j)
    {δ : ℝ} (hδ_lo : 2 / (n : ℝ) < δ) (hδ_hi : δ ≤ 1) (hδ_big : 1 / 2 < δ)
    {ξ : Fin n → Ω → ℝ} (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_01 : ∀ j, ∀ᵐ ω ∂μ, ξ j ω = 0 ∨ ξ j ω = 1) (hξ_mean : ∀ j, ∫ ω, ξ j ω ∂μ = δ)
    (hLM_int : Integrable (fun ω ↦ Real.sqrt (Real.log (Real.exp 1 + ∑ j : Fin n, ξ j ω)) *
      (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ ξ j ω * a j)) μ) :
    let k : ℕ := ⌊1 / δ⌋₊
    let Ik : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k
    ∫ ω, Real.sqrt (Real.log (Real.exp 1 + ∑ j : Fin n, ξ j ω)) *
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ ξ j ω * a j) ∂μ ≤
      4 * δ * Real.sqrt (Real.log (δ * n)) * ∑ j ∈ Ik, a j := by
  intro k Ik
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h2_lt_dn : 2 < δ * n := (div_lt_iff₀ hn_pos).mp hδ_lo
  have hδ0 : 0 < δ := pos_of_mul_pos_left (by linarith) hn_pos.le
  have hk_ge1 : 1 ≤ k :=
    (Nat.le_floor_iff (by positivity)).mpr (by simpa using (one_le_div hδ0).mpr hδ_hi)
  let S (ω : Ω) : ℝ := ∑ j : Fin n, ξ j ω
  let L (ω : Ω) : ℝ := Real.sqrt (Real.log (Real.exp 1 + S ω))
  let M (ω : Ω) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ ξ j ω * a j
  have hξ_int (j : Fin n) : Integrable (ξ j) μ :=
    Integrable.of_bound (hξ_meas j).aestronglyMeasurable 1
      (by filter_upwards [hξ_01 j] with ω hω; rcases hω with h | h <;> simp [h])
  have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun j _ ↦ hξ_meas j
  have hL_meas : Measurable L :=
    Real.continuous_sqrt.measurable.comp (Real.measurable_log.comp (hS_meas.const_add _))
  have hS_0n : ∀ᵐ ω ∂μ, 0 ≤ S ω ∧ S ω ≤ n := by
    filter_upwards [ae_all_iff.mpr hξ_01] with ω hω
    exact sum_zero_one_bounds Finset.univ hω
  let z0 : Fin n := 0
  have hk1 : k = 1 := by
    apply le_antisymm _ hk_ge1
    have hlt2 : 1 / δ < 2 := (div_lt_iff₀ hδ0).mpr (by linarith)
    exact Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr hlt2)
  have hIk_sum : ∑ j ∈ Ik, a j = a z0 := by
    have hIk_eq : Ik = {z0} := by
      ext j
      simp only [Ik, z0, hk1, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
      omega
    rw [hIk_eq, Finset.sum_singleton]
  have hpt : ∀ᵐ ω ∂μ, L ω * M ω ≤ a z0 * L ω := by
    filter_upwards [ae_all_iff.mpr hξ_01] with ω hω
    have hM_le : M ω ≤ a z0 := Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by
      have ha0 := ha_anti (Fin.zero_le j)
      rcases hω j with h | h
      · simp [h, ha_nn z0]
      · simpa [h] using ha0
    exact (mul_le_mul_of_nonneg_left hM_le (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)
  have hL_int : Integrable L μ := by
    refine Integrable.of_bound hL_meas.aestronglyMeasurable
      (Real.sqrt (Real.log (Real.exp 1 + n))) ?_
    filter_upwards [hS_0n] with ω ⟨hS0, hSn⟩
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith))
  have hint := integral_mono_ae hLM_int (hL_int.const_mul _) hpt
  rw [integral_const_mul] at hint
  have hL_le : ∫ ω, L ω ∂μ ≤ Real.sqrt 3 * Real.sqrt (Real.log (δ * n)) := by
    have h1 := integral_sqrt_log_exp_add_le hS_meas (hS_0n.mono fun _ h ↦ h.1)
      (hS_0n.mono fun _ h ↦ h.2)
    have hmeanS : ∫ ω, S ω ∂μ = δ * n := by
      dsimp only [S]; rw [integral_sum_os Finset.univ fun j _ ↦ hξ_int j]
      simp [hξ_mean, mul_comm]
    rw [hmeanS] at h1
    exact h1.trans ((Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith))).trans
      (sqrt_log_exp_add_one_add_le_sqrt_three h2_lt_dn))
  have hrt3_lt2 : Real.sqrt 3 ≤ 2 := by
    have h2_eq : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h2_eq]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [hIk_sum]
  have ha0_nn := ha_nn z0
  have hlog_nn : 0 ≤ Real.sqrt (Real.log (δ * n)) := Real.sqrt_nonneg _
  have h2_le_4d : (2 : ℝ) ≤ 4 * δ := by linarith
  dsimp only [L, M, S] at hint hL_le
  linarith [mul_le_mul_of_nonneg_left hL_le ha0_nn,
    mul_le_mul_of_nonneg_right hrt3_lt2 (mul_nonneg hlog_nn ha0_nn),
    mul_le_mul_of_nonneg_right h2_le_4d (mul_nonneg hlog_nn ha0_nn)]

private lemma disjoint_log_mul_isolated_sum_le {n : ℕ} [NeZero n]
    (Ik Jk : Finset (Fin n)) {a : Fin n → ℝ} (ha_nn : ∀ j, 0 ≤ a j)
    {x : Fin n → ℝ} (hx : ∀ j, x j = 0 ∨ x j = 1) :
    Real.sqrt (Real.log (Real.exp 1 + ∑ r ∈ Jk, x r)) *
        (∑ j ∈ Ik, a j * (x j * ∏ l ∈ Ik.erase j, (1 - x l))) ≤
      Real.sqrt (Real.log (Real.exp 1 + ∑ j : Fin n, x j)) *
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ x j * a j) := by
  let A_ind (j : Fin n) : ℝ := x j * ∏ l ∈ Ik.erase j, (1 - x l)
  let L' : ℝ := Real.sqrt (Real.log (Real.exp 1 + ∑ r ∈ Jk, x r))
  let W_top : ℝ := ∑ j ∈ Ik, a j * A_ind j
  let z0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hL_le : L' ≤ Real.sqrt (Real.log (Real.exp 1 + ∑ j : Fin n, x j)) := by
    refine Real.sqrt_le_sqrt (Real.log_le_log ?_ ?_)
    · have := (sum_zero_one_bounds Jk hx).1; positivity
    · have hle : ∑ r ∈ Jk, x r ≤ ∑ j : Fin n, x j :=
        Finset.sum_le_univ_sum_of_nonneg fun r ↦ by rcases hx r with h | h <;> linarith
      linarith
  have hW_nn : 0 ≤ W_top := Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha_nn j)
    (mul_nonneg (by rcases hx j with h | h <;> linarith)
      (prod_one_sub_zero_one_bounds (Ik.erase j) hx).1)
  have hW_le : W_top ≤ Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ x j * a j := by
    by_cases hex : ∃ j₀ ∈ Ik, A_ind j₀ ≠ 0
    · obtain ⟨j₀, hj₀, hne⟩ := hex
      have hx1 : x j₀ = 1 := (hx j₀).resolve_left fun h0 ↦ hne (by simp [A_ind, h0])
      have hall0 : ∀ l ∈ Ik, l ≠ j₀ → x l = 0 := fun l hl hlj ↦
        (hx l).resolve_right fun h1 ↦ hne (by
          dsimp only [A_ind]
          rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlj, hl⟩) (by rw [h1, sub_self]),
            mul_zero])
      have hAj₀ : A_ind j₀ = 1 := by
        dsimp only [A_ind]; rw [hx1, one_mul]
        exact Finset.prod_eq_one fun l hl ↦ by
          rw [hall0 l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl), sub_zero]
      have hW_eq : W_top = a j₀ := by
        dsimp only [W_top]
        rw [Finset.sum_eq_single j₀ (fun j hj hjj₀ ↦ by
          have h0 : A_ind j = 0 := by dsimp [A_ind]; rw [hall0 j hj hjj₀, zero_mul]
          rw [h0, mul_zero]) (fun h ↦ absurd hj₀ h), hAj₀, mul_one]
      rw [hW_eq, show a j₀ = x j₀ * a j₀ by rw [hx1, one_mul]]
      exact Finset.le_sup' (fun j : Fin n ↦ x j * a j) (Finset.mem_univ j₀)
    · push Not at hex
      have hW0 : W_top = 0 := Finset.sum_eq_zero fun j hj ↦ by rw [hex j hj, mul_zero]
      rw [hW0]
      exact le_trans (by rcases hx z0 with h | h <;> simp [h, ha_nn z0])
        (Finset.le_sup' (fun j : Fin n ↦ x j * a j) (Finset.mem_univ z0))
  exact mul_le_mul hL_le hW_le hW_nn (Real.sqrt_nonneg _)

/-- **Log-weighted Bernoulli maximum order statistics (upper bound).** For antitone nonnegative
`a : Fin n → ℝ`, `δ ∈ (2 / n, 1]`, and mutually independent `{0, 1}`-valued random variables
`ξ : Fin n → Ω → ℝ` with expectation `δ`,
`∫ ω, √(log(e + ∑ j, ξ_j(ω))) * max_j (ξ_j(ω) a_j) ∂μ ≤
  4 * δ * √(log(δ * n)) * ∑_{j < ⌊1 / δ⌋₊} a_j`. -/
theorem bernoulli_weighted_log_max_le {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Fin n → ℝ} (ha_anti : Antitone a) (ha_nn : ∀ j, 0 ≤ a j)
    {δ : ℝ} (hδ_lo : 2 / (n : ℝ) < δ) (hδ_hi : δ ≤ 1)
    {ξ : Fin n → Ω → ℝ} (hξ_ind : iIndepFun ξ μ) (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_01 : ∀ j, ∀ᵐ ω ∂μ, ξ j ω = 0 ∨ ξ j ω = 1) (hξ_mean : ∀ j, ∫ ω, ξ j ω ∂μ = δ) :
    ∫ ω, Real.sqrt (Real.log (Real.exp 1 + ∑ j : Fin n, ξ j ω)) *
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ ξ j ω * a j) ∂μ ≤
      4 * δ * Real.sqrt (Real.log (δ * n)) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < ⌊1 / δ⌋₊), a j := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h2_lt_dn : 2 < δ * n := (div_lt_iff₀ hn_pos).mp hδ_lo
  have hδ0 : 0 < δ := pos_of_mul_pos_left (by linarith) hn_pos.le
  set k : ℕ := ⌊1 / δ⌋₊
  set Ik : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k
  have hk_ge1 : 1 ≤ k :=
    (Nat.le_floor_iff (by positivity)).mpr (by simpa using (one_le_div hδ0).mpr hδ_hi)
  have hk_lt_n : k < n := by
    have hk_le : (k : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
    have hinv_lt_n : 1 / δ < n := by rw [div_lt_iff₀ hδ0]; linarith
    exact_mod_cast hk_le.trans_lt hinv_lt_n
  let S (ω : Ω) : ℝ := ∑ j : Fin n, ξ j ω
  let L (ω : Ω) : ℝ := Real.sqrt (Real.log (Real.exp 1 + S ω))
  let M (ω : Ω) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ ξ j ω * a j
  have hξ_int (j : Fin n) : Integrable (ξ j) μ := by
    refine Integrable.of_bound (hξ_meas j).aestronglyMeasurable 1 ?_
    filter_upwards [hξ_01 j] with ω hω; rcases hω with h | h <;> simp [h]
  have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun j _ ↦ hξ_meas j
  have hL_meas : Measurable L :=
    Real.continuous_sqrt.measurable.comp
      (Real.measurable_log.comp (hS_meas.const_add (Real.exp 1)))
  have hM_meas : Measurable M :=
    measurable_sup'_os Finset.univ Finset.univ_nonempty fun j _ ↦ (hξ_meas j).mul_const (a j)
  have hS_0n : ∀ᵐ ω ∂μ, 0 ≤ S ω ∧ S ω ≤ n := by
    filter_upwards [ae_all_iff.mpr hξ_01] with ω hω
    exact sum_zero_one_bounds Finset.univ hω
  let z0 : Fin n := 0
  have hLM_int : Integrable (fun ω ↦ L ω * M ω) μ := by
    refine Integrable.of_bound (hL_meas.mul hM_meas).aestronglyMeasurable
      (Real.sqrt (Real.log (Real.exp 1 + n)) * a z0) ?_
    filter_upwards [ae_all_iff.mpr hξ_01, hS_0n] with ω hω ⟨hS0, hSn⟩
    have hM0 : 0 ≤ M ω := le_trans (by rcases hω z0 with h | h <;> simp [h, ha_nn z0])
      (Finset.le_sup' (fun j : Fin n ↦ ξ j ω * a j) (Finset.mem_univ z0))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM0)]
    refine mul_le_mul (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith)))
      (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_) hM0 (Real.sqrt_nonneg _)
    have ha0 : a j ≤ a z0 := ha_anti (Fin.zero_le j)
    rcases hω j with h | h
    · simp [h, ha_nn z0]
    · simpa [h] using ha0
  rcases lt_or_ge (1 / 2 : ℝ) δ with hδ_big | hδ_small
  · exact bernoulli_weighted_log_max_le_of_half_lt ha_anti ha_nn hδ_lo hδ_hi hδ_big
      hξ_meas hξ_01 hξ_mean hLM_int
  · let Z0 (ω : Ω) : ℝ := ∏ i ∈ Ik, (1 - ξ i ω)
    let jk : Fin n := ⟨k, hk_lt_n⟩
    have hpt_split : ∀ᵐ ω ∂μ, L ω * M ω ≤
        (∑ i ∈ Ik, a i * (ξ i ω * L ω)) + a jk * (Z0 ω * L ω) := by
      filter_upwards [ae_all_iff.mpr hξ_01] with ω hω
      exact weighted_max_le_sum_prefix_add_compl hk_lt_n ha_anti ha_nn hω (L ω)
        (Real.sqrt_nonneg _)
    have hterm1 := fun i ↦ bernoulli_single_sqrt_log_le hδ_lo hξ_ind hξ_meas hξ_01 hξ_mean i
    have hterm2 := bernoulli_none_sqrt_log_le hδ_lo hδ_small hξ_ind hξ_meas hξ_01 hξ_mean
    have hr1_int := integrable_sum_os Ik fun i _ ↦ (hterm1 i).1.const_mul (a i)
    have hr2_int := hterm2.1.const_mul (a jk)
    have hint := integral_mono_ae hLM_int (hr1_int.add hr2_int) hpt_split
    dsimp only [Pi.add_apply] at hint
    rw [integral_add hr1_int hr2_int,
      integral_sum_os Ik fun i _ ↦ (hterm1 i).1.const_mul (a i), integral_const_mul] at hint
    have hsum1 : ∑ i ∈ Ik, ∫ ω, a i * (ξ i ω * L ω) ∂μ ≤
        (δ * Real.sqrt 3 * Real.sqrt (Real.log (δ * n))) * ∑ i ∈ Ik, a i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [integral_const_mul, mul_comm (a i)]
      exact mul_le_mul_of_nonneg_right (hterm1 i).2 (ha_nn i)
    have hajk_le : a jk ≤ (3 / 2 : ℝ) * δ * ∑ i ∈ Ik, a i := by
      have hcard : Ik.card = k := by simp [Ik, Fin.card_filter_val_lt, min_eq_right hk_lt_n.le]
      have hk_ajk : (k : ℝ) * a jk ≤ ∑ i ∈ Ik, a i := by
        calc (k : ℝ) * a jk = ∑ _i ∈ Ik, a jk := by simp [hcard]
          _ ≤ ∑ i ∈ Ik, a i := Finset.sum_le_sum fun i hi ↦
                ha_anti (Fin.le_def.mpr (Finset.mem_filter.mp hi).2.le)
      have hk_ge2 : 2 ≤ k :=
        (Nat.le_floor_iff (by positivity)).mpr
          (by exact_mod_cast (le_div_iff₀ hδ0).mpr (by linarith))
      have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
      have h1 : 1 < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ0).mp (Nat.lt_floor_add_one (1 / δ))
      have hkδ : 1 ≤ (3 / 2 : ℝ) * δ * k := by nlinarith
      have hsum_nn : 0 ≤ ∑ i ∈ Ik, a i := Finset.sum_nonneg fun i _ ↦ ha_nn i
      nlinarith [mul_le_mul_of_nonneg_left hk_ajk (show 0 ≤ (3 / 2 : ℝ) * δ by positivity)]
    have hsum_nn : 0 ≤ ∑ i ∈ Ik, a i := Finset.sum_nonneg fun i _ ↦ ha_nn i
    have hlog_nn : 0 ≤ Real.sqrt (Real.log (δ * n)) := Real.sqrt_nonneg _
    have h19 : (19 / 10 : ℝ) * Real.sqrt 3 ≤ 4 := by
      have hsq : ((19 / 10 : ℝ) * Real.sqrt 3) ^ 2 ≤ 4 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    have hterm2_mul : a jk * ∫ ω, Z0 ω * L ω ∂μ ≤
        ((9 / 10 : ℝ) * δ * Real.sqrt 3 * Real.sqrt (Real.log (δ * n))) * ∑ i ∈ Ik, a i := by
      calc a jk * ∫ ω, Z0 ω * L ω ∂μ
          ≤ ((3 / 2 : ℝ) * δ * ∑ i ∈ Ik, a i) *
              ((3 / 5 : ℝ) * Real.sqrt 3 * Real.sqrt (Real.log (δ * n))) :=
            mul_le_mul hajk_le hterm2.2
              (integral_nonneg_of_ae (by
                filter_upwards [ae_all_iff.mpr hξ_01] with ω hω
                exact mul_nonneg
                  (Finset.prod_nonneg fun i _ ↦ by rcases hω i with h | h <;> linarith)
                  (Real.sqrt_nonneg _)))
              (by positivity)
        _ = _ := by ring
    nlinarith [mul_le_mul_of_nonneg_right h19 (mul_nonneg (mul_nonneg hδ0.le hlog_nn) hsum_nn)]

/-- **Log-weighted Bernoulli maximum order statistics (lower bound).** For nonnegative
`a : Fin n → ℝ`, `δ ∈ (2 / n, 1]`, and mutually independent `{0, 1}`-valued random variables
`ξ : Fin n → Ω → ℝ` with expectation `δ`,
`(δ / (4 * e)) * √(log(δ * n)) * ∑_{j < ⌊1 / δ⌋₊} a_j ≤
  ∫ ω, √(log(e + ∑ j, ξ_j(ω))) * max_j (ξ_j(ω) a_j) ∂μ`. -/
theorem bernoulli_weighted_log_max_ge {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Fin n → ℝ} (ha_nn : ∀ j, 0 ≤ a j)
    {δ : ℝ} (hδ_lo : 2 / (n : ℝ) < δ) (hδ_hi : δ ≤ 1)
    {ξ : Fin n → Ω → ℝ} (hξ_ind : iIndepFun ξ μ) (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_01 : ∀ j, ∀ᵐ ω ∂μ, ξ j ω = 0 ∨ ξ j ω = 1) (hξ_mean : ∀ j, ∫ ω, ξ j ω ∂μ = δ) :
    (δ / (4 * Real.exp 1)) * Real.sqrt (Real.log (δ * n)) *
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < ⌊1 / δ⌋₊), a j) ≤
      ∫ ω, Real.sqrt (Real.log (Real.exp 1 + ∑ j : Fin n, ξ j ω)) *
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ ξ j ω * a j) ∂μ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h2_lt_dn : 2 < δ * n := (div_lt_iff₀ hn_pos).mp hδ_lo
  have hδ0 : 0 < δ := pos_of_mul_pos_left (by linarith) hn_pos.le
  set k : ℕ := ⌊1 / δ⌋₊
  set Ik : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k
  set Jk : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ k ≤ (j : ℕ)
  have hdisj : Disjoint Ik Jk := by
    rw [Finset.disjoint_left]; intro j h1 h2
    exact absurd (Finset.mem_filter.mp h1).2 (not_lt.mpr (Finset.mem_filter.mp h2).2)
  let A_ind (j : Fin n) (ω : Ω) : ℝ := ξ j ω * ∏ l ∈ Ik.erase j, (1 - ξ l ω)
  let L' (ω : Ω) : ℝ := Real.sqrt (Real.log (Real.exp 1 + ∑ r ∈ Jk, ξ r ω))
  let W_top (ω : Ω) : ℝ := ∑ j ∈ Ik, a j * A_ind j ω
  let z0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hpt : ∀ᵐ ω ∂μ, L' ω * W_top ω ≤
      Real.sqrt (Real.log (Real.exp 1 + ∑ j : Fin n, ξ j ω)) *
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ ξ j ω * a j) := by
    filter_upwards [ae_all_iff.mpr hξ_01] with ω hω
    exact disjoint_log_mul_isolated_sum_le Ik Jk ha_nn hω
  have hind_tup := hξ_ind.indepFun_finset Jk Ik hdisj.symm hξ_meas
  let φL : (Jk → ℝ) → ℝ := fun v ↦ Real.sqrt (Real.log (Real.exp 1 + ∑ r : Jk, v r))
  let φW : (Ik → ℝ) → ℝ := fun u ↦
    ∑ j : Ik, a j.1 * ∏ l : Ik, (if l.1 = j.1 then u j else 1 - u l)
  have hmL : Measurable φL :=
    Real.continuous_sqrt.measurable.comp (Real.measurable_log.comp
      ((Finset.measurable_sum Finset.univ fun r _ ↦ measurable_pi_apply r).const_add (Real.exp 1)))
  have hmW : Measurable φW :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      (Finset.measurable_prod Finset.univ fun l _ ↦ by
        split_ifs
        · exact measurable_pi_apply j
        · exact (measurable_pi_apply l).const_sub 1).const_mul (a j.1)
  have hind := hind_tup.comp hmL hmW
  have hL'_eq (ω : Ω) : φL (fun r : Jk ↦ ξ r.1 ω) = L' ω := by
    dsimp only [φL, L']; rw [← Finset.sum_coe_sort Jk (fun r ↦ ξ r ω)]
  have hW_eq_sub (ω : Ω) : φW (fun i : Ik ↦ ξ i.1 ω) = W_top ω := by
    dsimp only [φW, W_top, A_ind]
    rw [← Finset.sum_coe_sort Ik (fun j ↦ a j * (ξ j ω * ∏ l ∈ Ik.erase j, (1 - ξ l ω)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    let gj : Fin n → ℝ := fun l ↦ if l = j.1 then ξ j.1 ω else 1 - ξ l ω
    change (∏ l : Ik, gj l.1) = _
    rw [Finset.prod_coe_sort Ik gj, ← Finset.mul_prod_erase Ik gj j.2]
    dsimp only [gj]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    congr 1
    exact Finset.prod_congr rfl fun l hl ↦
      ite_eq_right_iff.mpr fun hlj ↦ absurd hlj (Finset.ne_of_mem_erase hl)
  have hLW_int : Integrable (fun ω ↦ L' ω * W_top ω) μ := by
    have hm1 := hmL.comp (measurable_pi_iff.mpr fun r : Jk ↦ hξ_meas r.1)
    have hm2 := hmW.comp (measurable_pi_iff.mpr fun i : Ik ↦ hξ_meas i.1)
    have heq_f : (fun ω ↦ L' ω * W_top ω) =
        fun ω ↦ φL (fun r : Jk ↦ ξ r.1 ω) * φW (fun i : Ik ↦ ξ i.1 ω) := by
      funext ω; rw [hL'_eq, hW_eq_sub]
    rw [heq_f]
    refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable
      (Real.sqrt (Real.log (Real.exp 1 + n)) * ∑ j ∈ Ik, a j) ?_
    filter_upwards [ae_all_iff.mpr hξ_01] with ω hω
    rw [hL'_eq, hW_eq_sub]
    have hW_nn : 0 ≤ W_top ω := Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha_nn j)
      (mul_nonneg (by rcases hω j with h | h <;> linarith)
        (prod_one_sub_zero_one_bounds (Ik.erase j) hω).1)
    have hW_bdd : W_top ω ≤ ∑ j ∈ Ik, a j := Finset.sum_le_sum fun j _ ↦ by
      have hp1 := (prod_one_sub_zero_one_bounds (Ik.erase j) hω).2
      have hA1 : A_ind j ω ≤ 1 := by
        dsimp only [A_ind]
        rcases hω j with h | h
        · rw [h, zero_mul]; norm_num
        · rw [h, one_mul]; exact hp1
      exact mul_le_of_le_one_right (ha_nn j) hA1
    obtain ⟨hSJ0, hSJn⟩ := sum_zero_one_bounds Jk hω
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hW_nn)]
    exact mul_le_mul (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith)))
      hW_bdd hW_nn (Real.sqrt_nonneg _)
  have hRHS_int : Integrable (fun ω ↦
      Real.sqrt (Real.log (Real.exp 1 + ∑ j : Fin n, ξ j ω)) *
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ ξ j ω * a j)) μ := by
    have hm1 := Real.continuous_sqrt.measurable.comp (Real.measurable_log.comp
      ((Finset.measurable_sum Finset.univ fun j _ ↦ hξ_meas j).const_add (Real.exp 1)))
    have hm2 := measurable_sup'_os Finset.univ Finset.univ_nonempty
      fun j _ ↦ (hξ_meas j).mul_const (a j)
    refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable
      (Real.sqrt (Real.log (Real.exp 1 + n)) * ∑ j : Fin n, a j) ?_
    filter_upwards [ae_all_iff.mpr hξ_01] with ω hω
    obtain ⟨hS0, hSn⟩ := sum_zero_one_bounds Finset.univ hω
    have hM0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ ξ j ω * a j :=
      le_trans (by rcases hω z0 with h | h <;> simp [h, ha_nn z0])
        (Finset.le_sup' (fun j : Fin n ↦ ξ j ω * a j) (Finset.mem_univ z0))
    have hMb : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ ξ j ω * a j) ≤
        ∑ j : Fin n, a j := Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by
      have hj_le : a j ≤ ∑ r : Fin n, a r :=
        Finset.single_le_sum (fun r _ ↦ ha_nn r) (Finset.mem_univ j)
      rcases hω j with h | h
      · simp [h, Finset.sum_nonneg fun r _ ↦ ha_nn r]
      · simpa [h] using hj_le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM0)]
    exact mul_le_mul (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith)))
      hMb hM0 (Real.sqrt_nonneg _)
  have hint_prod : ∫ ω, L' ω * W_top ω ∂μ = (∫ ω, L' ω ∂μ) * (∫ ω, W_top ω ∂μ) := by
    have hind_eq := hind.integral_fun_mul_eq_mul_integral
      (hmL.comp (Measurable.of_eval fun r : Jk ↦ hξ_meas r.1)).aestronglyMeasurable
      (hmW.comp (Measurable.of_eval fun i : Ik ↦ hξ_meas i.1)).aestronglyMeasurable
    dsimp only [Function.comp_apply] at hind_eq
    simpa only [hL'_eq, hW_eq_sub] using hind_eq
  have hW_ge := bernoulli_unique_hit_integral_ge ha_nn hδ_lo hδ_hi hξ_ind hξ_meas hξ_01 hξ_mean
  have hL'_ge := bernoulli_tail_sqrt_log_ge hδ_lo hδ_hi hξ_ind hξ_meas hξ_01 hξ_mean
  have hint_le := integral_mono_ae hLW_int hRHS_int hpt
  rw [hint_prod] at hint_le
  have h1 : (δ / (4 * Real.exp 1)) * Real.sqrt (Real.log (δ * n)) * (∑ j ∈ Ik, a j) =
      ((1 / 4 : ℝ) * Real.sqrt (Real.log (δ * n))) * ((δ / Real.exp 1) * ∑ j ∈ Ik, a j) := by
    field_simp [(Real.exp_pos 1).ne']
  rw [h1]
  refine (mul_le_mul hL'_ge hW_ge ?_ ?_).trans hint_le
  · exact mul_nonneg (div_nonneg hδ0.le (Real.exp_pos 1).le)
      (Finset.sum_nonneg fun j _ ↦ ha_nn j)
  · exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)

/-- **Log-weighted Bernoulli maximum order statistics (combined two-sided bound).** -/
theorem bernoulli_weighted_log_max_bounds {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Fin n → ℝ} (ha_anti : Antitone a) (ha_nn : ∀ j, 0 ≤ a j)
    {δ : ℝ} (hδ_lo : 2 / (n : ℝ) < δ) (hδ_hi : δ ≤ 1)
    {ξ : Fin n → Ω → ℝ} (hξ_ind : iIndepFun ξ μ) (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_01 : ∀ j, ∀ᵐ ω ∂μ, ξ j ω = 0 ∨ ξ j ω = 1) (hξ_mean : ∀ j, ∫ ω, ξ j ω ∂μ = δ) :
    (δ / (4 * Real.exp 1)) * Real.sqrt (Real.log (δ * n)) *
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < ⌊1 / δ⌋₊), a j) ≤
      ∫ ω, Real.sqrt (Real.log (Real.exp 1 + ∑ j : Fin n, ξ j ω)) *
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ ξ j ω * a j) ∂μ ∧
    ∫ ω, Real.sqrt (Real.log (Real.exp 1 + ∑ j : Fin n, ξ j ω)) *
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ ξ j ω * a j) ∂μ ≤
      4 * δ * Real.sqrt (Real.log (δ * n)) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < ⌊1 / δ⌋₊), a j :=
  ⟨bernoulli_weighted_log_max_ge ha_nn hδ_lo hδ_hi hξ_ind hξ_meas hξ_01 hξ_mean,
   bernoulli_weighted_log_max_le ha_anti ha_nn hδ_lo hδ_hi hξ_ind hξ_meas hξ_01 hξ_mean⟩

/-- Concrete non-vacuity witness on nontrivial `Fin 3 → ℝ` verifying both sides of
`bernoulli_weighted_log_max_bounds` on strictly decreasing positive data `![3, 2, 1]`. -/
theorem exists_bernoulli_order_statistics_witness :
    ∃ (a : Fin 3 → ℝ) (μ : Measure (Fin 3 → Bool)) (ξ : Fin 3 → (Fin 3 → Bool) → ℝ),
      Nontrivial (Fin 3 → ℝ) ∧
      IsProbabilityMeasure μ ∧
      Antitone a ∧
      0 < a 0 ∧
      (1 / (4 * Real.exp 1)) * Real.sqrt (Real.log 3) * a 0 ≤
        ∫ ω, Real.sqrt (Real.log (Real.exp 1 + ∑ j : Fin 3, ξ j ω)) *
          (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 3 ↦ ξ j ω * a j) ∂μ ∧
      ∫ ω, Real.sqrt (Real.log (Real.exp 1 + ∑ j : Fin 3, ξ j ω)) *
          (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 3 ↦ ξ j ω * a j) ∂μ ≤
        4 * Real.sqrt (Real.log 3) * a 0 := by
  let a : Fin 3 → ℝ := ![3, 2, 1]
  let μ : Measure (Fin 3 → Bool) := Measure.pi fun _ ↦ Measure.dirac true
  let ξ : Fin 3 → (Fin 3 → Bool) → ℝ := fun _ _ ↦ 1
  have ha_anti : Antitone (fun i : Fin 3 ↦ (3 : ℝ) - (i : ℕ)) := fun i j hij ↦ by
    have hij' : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Fin.le_def.mp hij
    linarith
  have ha_eq : a = fun i : Fin 3 ↦ (3 : ℝ) - (i : ℕ) := by
    ext i; fin_cases i <;> norm_num [a]
  rw [← ha_eq] at ha_anti
  have ha_nn (j : Fin 3) : 0 ≤ a j := by fin_cases j <;> norm_num [a]
  have hξ_ind : iIndepFun ξ μ := by
    have heq : ξ = fun i (ω : Fin 3 → Bool) ↦ (fun _ : Bool ↦ (1 : ℝ)) (ω i) := rfl
    rw [heq]
    exact (iIndepFun_pi fun _ ↦ aemeasurable_id).comp _ (fun _ ↦ measurable_const)
  have hξ_01 (j : Fin 3) : ∀ᵐ ω ∂μ, ξ j ω = 0 ∨ ξ j ω = 1 :=
    Filter.Eventually.of_forall fun _ ↦ Or.inr rfl
  have hξ_mean (j : Fin 3) : ∫ ω, ξ j ω ∂μ = (1 : ℝ) := by simp [ξ]
  have hb := bernoulli_weighted_log_max_bounds ha_anti ha_nn
    (by norm_num : (2 : ℝ) / (3 : ℕ) < 1) le_rfl hξ_ind (fun _ ↦ measurable_const) hξ_01 hξ_mean
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (j : ℕ) < ⌊(1 : ℝ) / 1⌋₊), a j = a 0 := by
    have hfl : ⌊(1 : ℝ) / 1⌋₊ = 1 := by norm_num
    have hf : (Finset.univ.filter fun j : Fin 3 ↦ (j : ℕ) < ⌊(1 : ℝ) / 1⌋₊) = {0} := by
      rw [hfl]
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_zero]
      omega
    rw [hf, Finset.sum_singleton]
  rw [hsum] at hb
  simp only [one_mul, mul_one, Nat.cast_ofNat] at hb
  exact ⟨a, μ, ξ, inferInstance, inferInstance, ha_anti, by norm_num [a], hb.1, hb.2⟩

end OrderStatisticsMain

end ProbabilityTheory

end
