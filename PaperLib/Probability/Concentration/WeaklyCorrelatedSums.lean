module

public import PaperLib.Probability.Concentration.SubsetCoordExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import PaperLib.Probability.Moments.RioInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Analysis.SpecialFunctions.Gamma.Growth
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Bousquet–Klochkov–Zhivotovskiy $L^q$ Concentration for Weakly Correlated Sums

This module formalizes the Bousquet–Klochkov–Zhivotovskiy (2020) dyadic block decoupling $L^q$
($q \ge 2$) concentration inequality for weakly correlated mean-zero sums on finite product
probability spaces `Measure.pi (fun _ : Fin N ↦ μ)`:

If `N ≥ 1` and each `g i : (Fin N → α) → ℝ` is measurable with `|g i x| ≤ U`, conditional mean
zero `∫ y, g i (Function.update x i y) ∂μ = 0` in its own coordinate, and cross-coordinate bounded
differences `|g i x - g i (Function.update x j y)| ≤ γ` for `i ≠ j`, then for every `q ≥ 2`,
`(∫ x, |∑ i : Fin N, g i x| ^ q ∂Measure.pi (fun _ ↦ μ)) ^ (1 / q) ≤
  bkzConst * (Real.sqrt (q * N) * U + q * N * γ * (Nat.clog 2 N + 1))`
where `bkzConst = 8 * Real.exp 2`.

## Main declarations

* `ProbabilityTheory.bkzConst`, `ProbabilityTheory.bkzConst_def`,
  `ProbabilityTheory.bkzConst_pos`
* `ProbabilityTheory.rpow_integral_abs_sum_le_of_coord_mean_zero_bounded_diff`
* `ProbabilityTheory.eLpNorm_sum_le_of_coord_mean_zero_bounded_diff`
* `ProbabilityTheory.measureReal_abs_sum_ge_le_of_coord_mean_zero_bounded_diff`
* `ProbabilityTheory.exists_nontrivial_bkz_witness`: non-vacuity witness on `Fin 2 → Bool`
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Set Real
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Private Splice, Lp, Gamma, and Conditional Rio Helpers -/

section Helpers

private def blockSplice {N : ℕ} {α : Type*} (S : Finset (Fin N)) (y : S → α)
    (x : Fin N → α) : Fin N → α :=
  fun j ↦ if hj : j ∈ S then y ⟨j, hj⟩ else x j

private lemma blockSplice_apply_mem {N : ℕ} {α : Type*} {S : Finset (Fin N)} (y : S → α)
    (x : Fin N → α) {j : Fin N} (hj : j ∈ S) :
    blockSplice S y x j = y ⟨j, hj⟩ := by
  simp [blockSplice, hj]

private lemma blockSplice_apply_notMem {N : ℕ} {α : Type*} {S : Finset (Fin N)} (y : S → α)
    (x : Fin N → α) {j : Fin N} (hj : j ∉ S) :
    blockSplice S y x j = x j := by
  simp [blockSplice, hj]

private lemma measurable_blockSplice {N : ℕ} {α : Type*} [MeasurableSpace α]
    (S : Finset (Fin N)) :
    Measurable (fun p : (S → α) × (Fin N → α) ↦ blockSplice S p.1 p.2) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hj : j ∈ S
  · simpa [blockSplice, hj, Function.comp_def] using
      (measurable_pi_apply (⟨j, hj⟩ : S)).comp measurable_fst
  · simpa [blockSplice, hj, Function.comp_def] using
      (measurable_pi_apply j).comp measurable_snd

private lemma measurable_blockSplice_left {N : ℕ} {α : Type*} [MeasurableSpace α]
    (S : Finset (Fin N)) (x : Fin N → α) :
    Measurable (fun y : S → α ↦ blockSplice S y x) :=
  (measurable_blockSplice S).comp (measurable_id.prodMk measurable_const)

private lemma measurePreserving_blockSplice {N : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (S : Finset (Fin N)) :
    MeasurePreserving (fun p : (S → α) × (Fin N → α) ↦ blockSplice S p.1 p.2)
      ((Measure.pi fun _ : S ↦ μ).prod (Measure.pi fun _ : Fin N ↦ μ))
      (Measure.pi fun _ : Fin N ↦ μ) := by
  refine ⟨measurable_blockSplice S, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_blockSplice S) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (S → α) × (Fin N → α) ↦ blockSplice S p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j : S ↦ s j.1) ×ˢ
        Set.univ.pi (fun j : Fin N ↦ if j ∈ S then Set.univ else s j) := by
    ext ⟨y, x⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun ⟨hy, hx⟩ j ↦ ?_⟩
    · simpa [blockSplice_apply_mem y x j.2] using h j.1
    · by_cases hj : j ∈ S
      · simp [hj]
      · simpa [hj, blockSplice_apply_notMem y x hj] using h j
    · by_cases hj : j ∈ S
      · simpa [blockSplice_apply_mem y x hj] using hy ⟨j, hj⟩
      · simpa [hj, blockSplice_apply_notMem y x hj] using hx j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have hprodS : (∏ j : S, μ (s j.1)) = ∏ j ∈ S, μ (s j) := by
    rw [← Finset.prod_coe_sort S (fun j ↦ μ (s j))]
  have hprodC : (∏ j : Fin N, μ (if j ∈ S then Set.univ else s j)) =
      ∏ j ∈ Finset.univ \ S, μ (s j) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    have h1 : (∏ j ∈ S, μ (if j ∈ S then Set.univ else s j)) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp [hj]
    have h2 : (∏ j ∈ Finset.univ \ S, μ (if j ∈ S then Set.univ else s j)) =
        ∏ j ∈ Finset.univ \ S, μ (s j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [(Finset.mem_sdiff.mp hj).2]
    rw [h2, h1, mul_one]
  rw [hprodS, hprodC, mul_comm, Finset.prod_sdiff (Finset.subset_univ S)]

private lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {f : Ω → ℝ} {M : ℝ} (hf : Measurable f) (hfM : ∀ ω, |f ω| ≤ M) :
    Integrable f ν :=
  (integrable_const M).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hfM ω)

private lemma gamma_subgaussian_const_le {q : ℝ} (hq : 2 ≤ q) :
    (2 * Real.Gamma (q / 2 + 1)) ^ (1 / q) * Real.sqrt (1 / 2) ≤ 4 * Real.exp 2 * Real.sqrt q := by
  have hq0 : 0 < q := by linarith
  have hG_ge : 2 ≤ q / 2 + 1 := by linarith
  have hG : Real.Gamma (q / 2 + 1) ≤ (q / 2 + 2) ^ (q / 2 + 2) := by
    convert Real.Gamma_le_add_one_rpow hG_ge using 2 <;> ring
  have hq22 : q / 2 + 2 ≤ 2 * q := by linarith
  have hG2 : 2 * Real.Gamma (q / 2 + 1) ≤ 2 * (2 * q) ^ (q / 2 + 2) := by
    refine mul_le_mul_of_nonneg_left (hG.trans ?_) zero_le_two
    exact Real.rpow_le_rpow (by linarith) hq22 (by positivity)
  have hpow : (2 * Real.Gamma (q / 2 + 1)) ^ (1 / q) ≤
      (2 : ℝ) ^ (1 / q) * (2 * q) ^ ((q / 2 + 2) / q) := by
    refine (Real.rpow_le_rpow (by positivity) hG2 (by positivity)).trans_eq ?_
    rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), mul_one_div]
  have h2q : (2 : ℝ) ^ (1 / q) ≤ Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by
      rw [one_div, one_div]
      exact inv_anti₀ zero_lt_two hq)
  have hsplit : (2 * q) ^ ((q / 2 + 2) / q) = Real.sqrt (2 * q) * (2 * q) ^ (2 / q) := by
    rw [show (q / 2 + 2) / q = 1 / 2 + 2 / q by field_simp [hq0.ne'],
      Real.rpow_add (by positivity), Real.sqrt_eq_rpow]
  have h2q_exp : (2 * q) ^ (2 / q) ≤ 2 * Real.exp 2 := by
    have hq_exp : q ≤ Real.exp q := by linarith [Real.add_one_le_exp q]
    have h2_le : (2 : ℝ) ^ (2 / q) ≤ 2 := by
      have : (2 : ℝ) / q ≤ 1 := (div_le_one hq0).mpr hq
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two this
    have hq_pow : q ^ (2 / q) ≤ Real.exp 2 := by
      calc
        q ^ (2 / q) ≤ (Real.exp q) ^ (2 / q) := Real.rpow_le_rpow hq0.le hq_exp (by positivity)
        _ = Real.exp 2 := by
            rw [← Real.exp_mul]
            congr 1
            field_simp [hq0.ne']
    rw [Real.mul_rpow zero_le_two hq0.le]
    exact mul_le_mul h2_le hq_pow (by positivity) zero_le_two
  have hsqrt_cancel :
      Real.sqrt 2 * Real.sqrt (2 * q) * Real.sqrt (1 / 2) = Real.sqrt 2 * Real.sqrt q := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_one 2, Real.sqrt_one, one_div]
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    calc
      Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt q) * (Real.sqrt 2)⁻¹
        = (Real.sqrt 2 * Real.sqrt q) * (Real.sqrt 2 * (Real.sqrt 2)⁻¹) := by ring
      _ = Real.sqrt 2 * Real.sqrt q := by rw [mul_inv_cancel₀ hne, mul_one]
  calc
    (2 * Real.Gamma (q / 2 + 1)) ^ (1 / q) * Real.sqrt (1 / 2)
      ≤ ((2 : ℝ) ^ (1 / q) * (2 * q) ^ ((q / 2 + 2) / q)) * Real.sqrt (1 / 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)
    _ ≤ (Real.sqrt 2 * (Real.sqrt (2 * q) * (2 * Real.exp 2))) * Real.sqrt (1 / 2) := by
        rw [hsplit]
        gcongr
    _ = (Real.sqrt 2 * Real.sqrt (2 * q) * Real.sqrt (1 / 2)) * (2 * Real.exp 2) := by ring
    _ = (Real.sqrt 2 * Real.sqrt q) * (2 * Real.exp 2) := by rw [hsqrt_cancel]
    _ = 2 * Real.sqrt 2 * Real.exp 2 * Real.sqrt q := by ring
    _ ≤ 4 * Real.exp 2 * Real.sqrt q := by
        have hsqrt2 : 2 * Real.sqrt 2 ≤ 4 := by
          have : Real.sqrt 2 ≤ 2 := by
            rw [Real.sqrt_le_left (by positivity)]
            norm_num
          linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsqrt2 (Real.exp_pos 2).le) (Real.sqrt_nonneg q)

private lemma rpow_integral_abs_rpow_eq_toReal_eLpNorm {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) {f : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) ν) :
    (∫ ω, |f ω| ^ p ∂ν) ^ (1 / p) = (eLpNorm f (ENNReal.ofReal p) ν).toReal := by
  have hp0 : 0 < p := by linarith
  rw [toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  simp only [Real.norm_eq_abs, one_div]

private lemma rpow_integral_abs_sum_le_sum_rpow {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {ι : Type*} (s : Finset ι) (F : ι → Ω → ℝ)
    {M : ℝ} (hFm : ∀ i ∈ s, Measurable (F i)) (hFb : ∀ i ∈ s, ∀ ω, |F i ω| ≤ M)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, |∑ i ∈ s, F i ω| ^ p ∂ν) ^ (1 / p) ≤
      ∑ i ∈ s, (∫ ω, |F i ω| ^ p ∂ν) ^ (1 / p) := by
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hmem : ∀ i ∈ s, MemLp (F i) (ENNReal.ofReal p) ν := fun i hi ↦
    MemLp.of_bound (hFm i hi).aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hFb i hi ω)
  have hsum_mem : MemLp (∑ i ∈ s, F i) (ENNReal.ofReal p) ν := memLp_finsetSum' s hmem
  have htri : lpNorm (∑ i ∈ s, F i) (ENNReal.ofReal p) ν ≤
      ∑ i ∈ s, lpNorm (F i) (ENNReal.ofReal p) ν :=
    lpNorm_sum_le hmem hp_ge1
  rw [show (fun ω ↦ |∑ i ∈ s, F i ω| ^ p) = fun ω ↦ |(∑ i ∈ s, F i) ω| ^ p by
    ext ω; simp]
  have htri' : (eLpNorm (∑ i ∈ s, F i) (ENNReal.ofReal p) ν).toReal ≤
      ∑ i ∈ s, (eLpNorm (F i) (ENNReal.ofReal p) ν).toReal := by
    simpa only [toReal_eLpNorm] using htri
  rw [rpow_integral_abs_rpow_eq_toReal_eLpNorm ν hp hsum_mem]
  refine htri'.trans_eq ?_
  exact Finset.sum_congr rfl fun i hi ↦
    (rpow_integral_abs_rpow_eq_toReal_eLpNorm ν hp (hmem i hi)).symm

private lemma rpow_integral_le_sum_of_nonneg_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {ι : Type*} (s : Finset ι) {G : Ω → ℝ}
    {Z : ι → Ω → ℝ} {c M : ℝ} (hc : 0 ≤ c)
    (hGm : Measurable G) (hG0 : ∀ ω, 0 ≤ G ω) (hGb : ∀ ω, G ω ≤ M)
    (hZm : ∀ i ∈ s, Measurable (Z i)) (hZ0 : ∀ i ∈ s, ∀ ω, 0 ≤ Z i ω)
    (hZb : ∀ i ∈ s, ∀ ω, Z i ω ≤ M)
    (hle : ∀ ω, G ω ≤ c * ∑ i ∈ s, Z i ω) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, (G ω) ^ p ∂ν) ^ (1 / p) ≤ c * ∑ i ∈ s, (∫ ω, (Z i ω) ^ p ∂ν) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hG_mem : MemLp G (ENNReal.ofReal p) ν :=
    MemLp.of_bound hGm.aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hG0 ω)]; exact hGb ω)
  have hZ_mem : ∀ i ∈ s, MemLp (Z i) (ENNReal.ofReal p) ν := fun i hi ↦
    MemLp.of_bound (hZm i hi).aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hZ0 i hi ω)]; exact hZb i hi ω)
  have hS_mem : MemLp (fun ω ↦ c * ∑ i ∈ s, Z i ω) (ENNReal.ofReal p) ν := by
    have hmul := (memLp_finsetSum' s hZ_mem).const_mul c
    exact hmul.ae_eq (ae_of_all _ fun ω ↦ by simp)
  have hG_int : Integrable (fun ω ↦ (G ω) ^ p) ν := by
    have := hG_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at this
    exact this.congr (ae_of_all _ fun ω ↦ by simp [Real.norm_of_nonneg (hG0 ω)])
  have hS_int : Integrable (fun ω ↦ (c * ∑ i ∈ s, Z i ω) ^ p) ν := by
    have := hS_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at this
    exact this.congr (ae_of_all _ fun ω ↦ by
      have hsum0 : 0 ≤ c * ∑ i ∈ s, Z i ω :=
        mul_nonneg hc (Finset.sum_nonneg fun i hi ↦ hZ0 i hi ω)
      simp [Real.norm_of_nonneg hsum0])
  have hmono : (∫ ω, (G ω) ^ p ∂ν) ^ (1 / p) ≤
      (∫ ω, (c * ∑ i ∈ s, Z i ω) ^ p ∂ν) ^ (1 / p) := by
    refine Real.rpow_le_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg (hG0 ω) p)
      (integral_mono hG_int hS_int fun ω ↦ Real.rpow_le_rpow (hG0 ω) (hle ω) hp0.le)
      (by positivity)
  have hpull : (∫ ω, (c * ∑ i ∈ s, Z i ω) ^ p ∂ν) ^ (1 / p) =
      c * (∫ ω, |∑ i ∈ s, Z i ω| ^ p ∂ν) ^ (1 / p) := by
    have heq : (fun ω ↦ (c * ∑ i ∈ s, Z i ω) ^ p) =
        fun ω ↦ c ^ p * |∑ i ∈ s, Z i ω| ^ p := by
      ext ω
      have hsum0 : 0 ≤ ∑ i ∈ s, Z i ω := Finset.sum_nonneg fun i hi ↦ hZ0 i hi ω
      rw [Real.mul_rpow hc hsum0, abs_of_nonneg hsum0]
    rw [heq, integral_const_mul, Real.mul_rpow (Real.rpow_nonneg hc p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
      ← Real.rpow_mul hc, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have htri := rpow_integral_abs_sum_le_sum_rpow ν s Z hZm
    (fun i hi ω ↦ by rw [abs_of_nonneg (hZ0 i hi ω)]; exact hZb i hi ω) hp
  calc
    (∫ ω, (G ω) ^ p ∂ν) ^ (1 / p)
      ≤ c * (∫ ω, |∑ i ∈ s, Z i ω| ^ p ∂ν) ^ (1 / p) := hmono.trans_eq hpull
    _ ≤ c * ∑ i ∈ s, (∫ ω, |Z i ω| ^ p ∂ν) ^ (1 / p) :=
        mul_le_mul_of_nonneg_left htri hc
    _ = c * ∑ i ∈ s, (∫ ω, (Z i ω) ^ p ∂ν) ^ (1 / p) := by
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        congr 1
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [abs_of_nonneg (hZ0 i hi ω)]

private lemma integral_sum_univ_eq_sum_integral {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (f : Fin m → Ω → ℝ) (hf : ∀ k, Integrable (f k) ν) :
    ∫ ω, ∑ k : Fin m, f k ω ∂ν = ∑ k : Fin m, ∫ ω, f k ω ∂ν := by
  classical
  have hsum_int : ∀ t : Finset (Fin m), Integrable (fun ω ↦ ∑ k ∈ t, f k ω) ν := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | @insert b u hb ihu =>
        have hfun : (fun ω ↦ ∑ k ∈ insert b u, f k ω) = fun ω ↦ f b ω + ∑ k ∈ u, f k ω := by
          ext ω
          exact Finset.sum_insert hb
        rw [hfun]
        exact (hf b).add ihu
  have hgen : ∀ s : Finset (Fin m), ∫ ω, ∑ k ∈ s, f k ω ∂ν = ∑ k ∈ s, ∫ ω, f k ω ∂ν := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
        have hfun : (fun ω ↦ ∑ k ∈ insert a s, f k ω) = fun ω ↦ f a ω + ∑ k ∈ s, f k ω := by
          ext ω
          exact Finset.sum_insert ha
        rw [hfun, integral_add (hf a) (hsum_int s), ih, Finset.sum_insert ha]
  exact hgen Finset.univ

private lemma rio_sum_indep_coord_fin {m : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {ψ : Fin m → α → ℝ} {M : ℝ}
    (hψm : ∀ k, Measurable (ψ k)) (hψb : ∀ k a, |ψ k a| ≤ M)
    (hψ0 : ∀ k, ∫ a, ψ k a ∂μ = 0) {q : ℝ} (hq : 2 ≤ q) :
    (∫ w : Fin m → α, |∑ k : Fin m, ψ k (w k)| ^ q ∂(Measure.pi fun _ : Fin m ↦ μ)) ^ (2 / q) ≤
      (q - 1) * ∑ k : Fin m,
        (∫ w : Fin m → α, |ψ k (w k)| ^ q ∂(Measure.pi fun _ : Fin m ↦ μ)) ^ (2 / q) := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure μ
  let F : (Fin m → α) → ℝ := fun w ↦ ∑ k : Fin m, ψ k (w k)
  have hFm : Measurable F := Finset.measurable_sum Finset.univ fun k _ ↦
    (hψm k).comp (measurable_pi_apply k)
  have hF_mem : MemLp F (ENNReal.ofReal q) (Measure.pi fun _ : Fin m ↦ μ) :=
    MemLp.of_bound hFm.aestronglyMeasurable ((m : ℝ) * M) (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs]
      calc
        |∑ k : Fin m, ψ k (w k)| ≤ ∑ k : Fin m, |ψ k (w k)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin m, M := Finset.sum_le_sum fun k _ ↦ hψb k (w k)
        _ = (m : ℝ) * M := by simp)
  have hrio := rpow_integral_abs_rpow_le_sq_integral_add_sum_sub_coordExp
    (fun _ : Fin m ↦ μ) hq hF_mem
  have hmean : ∫ w : Fin m → α, F w ∂(Measure.pi fun _ : Fin m ↦ μ) = 0 := by
    have hint : ∀ k : Fin m, Integrable (fun w : Fin m → α ↦ ψ k (w k))
        (Measure.pi fun _ : Fin m ↦ μ) := fun k ↦
      integrable_of_abs_le _ ((hψm k).comp (measurable_pi_apply k)) (fun w ↦ hψb k (w k))
    change ∫ w : Fin m → α, ∑ k : Fin m, ψ k (w k) ∂(Measure.pi fun _ : Fin m ↦ μ) = 0
    rw [integral_sum_univ_eq_sum_integral _ _ hint]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ μ) k
    have heq_eval : ∫ w : Fin m → α, ψ k (Function.eval k w) ∂(Measure.pi fun _ : Fin m ↦ μ) =
        ∫ a, ψ k a ∂μ := by
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact (hψm k).aestronglyMeasurable)).symm
    change ∫ w : Fin m → α, ψ k (Function.eval k w) ∂(Measure.pi fun _ : Fin m ↦ μ) = 0
    rw [heq_eval, hψ0 k]
  have hce : ∀ (k : Fin m) (w : Fin m → α),
      F w - coordExp (fun _ : Fin m ↦ μ) k F w = ψ k (w k) := by
    intro k w
    have hupd : ∀ a : α, F (Function.update w k a) =
        ψ k a + ∑ j ∈ Finset.univ.erase k, ψ j (w j) := fun a ↦ by
      simp only [F, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hψ_int : Integrable (ψ k) μ := integrable_of_abs_le μ (hψm k) (hψb k)
    rw [coordExp_def]
    simp_rw [hupd]
    rw [integral_add hψ_int (integrable_const _), hψ0 k, zero_add, integral_const,
      probReal_univ, one_smul]
    have hsplit : F w = ψ k (w k) + ∑ j ∈ Finset.univ.erase k, ψ j (w j) := by
      simp only [F, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    rw [hsplit]
    ring
  simp only [hmean, abs_zero, zero_pow two_ne_zero, zero_add] at hrio
  simp_rw [hce] at hrio
  exact hrio

private lemma rio_sum_indep_coord_finset {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (b : Finset (Fin N)) {ψ : b → α → ℝ} {M : ℝ}
    (hψm : ∀ i, Measurable (ψ i)) (hψb : ∀ i a, |ψ i a| ≤ M)
    (hψ0 : ∀ i, ∫ a, ψ i a ∂μ = 0) {q : ℝ} (hq : 2 ≤ q) :
    (∫ y : b → α, |∑ i : b, ψ i (y i)| ^ q ∂(Measure.pi fun _ : b ↦ μ)) ^ (2 / q) ≤
      (q - 1) * ∑ i : b,
        (∫ y : b → α, |ψ i (y i)| ^ q ∂(Measure.pi fun _ : b ↦ μ)) ^ (2 / q) := by
  let e : Fin b.card ≃ b := ((Fintype.equivFin b).trans (finCongr (Fintype.card_coe b))).symm
  let φ := MeasurableEquiv.piCongrLeft (fun _ : b ↦ α) e
  have hmp : MeasurePreserving φ (Measure.pi fun _ : Fin b.card ↦ μ)
      (Measure.pi fun _ : b ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : b ↦ μ) e
  have hL_meas : Measurable (fun y : b → α ↦ |∑ i : b, ψ i (y i)| ^ q) :=
    (continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ
      fun i _ ↦ (hψm i).comp (measurable_pi_apply i))).pow_const q
  have hL : (∫ y : b → α, |∑ i : b, ψ i (y i)| ^ q ∂(Measure.pi fun _ : b ↦ μ)) =
      ∫ w : Fin b.card → α, |∑ k : Fin b.card, ψ (e k) (w k)| ^ q
        ∂(Measure.pi fun _ : Fin b.card ↦ μ) := by
    conv_lhs =>
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact hL_meas.aestronglyMeasurable)]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    congr 2
    rw [← e.sum_comp (fun i ↦ ψ i (φ w i))]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [φ, MeasurableEquiv.piCongrLeft_apply_apply]
  have hR : ∀ k : Fin b.card,
      (∫ y : b → α, |ψ (e k) (y (e k))| ^ q ∂(Measure.pi fun _ : b ↦ μ)) =
        ∫ w : Fin b.card → α, |ψ (e k) (w k)| ^ q ∂(Measure.pi fun _ : Fin b.card ↦ μ) := by
    intro k
    have hm : Measurable (fun y : b → α ↦ |ψ (e k) (y (e k))| ^ q) :=
      (continuous_abs.measurable.comp ((hψm (e k)).comp (measurable_pi_apply (e k)))).pow_const q
    conv_lhs =>
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact hm.aestronglyMeasurable)]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp [φ, MeasurableEquiv.piCongrLeft_apply_apply]
  rw [hL, ← e.sum_comp (fun i ↦
    (∫ y : b → α, |ψ i (y i)| ^ q ∂(Measure.pi fun _ : b ↦ μ)) ^ (2 / q))]
  simp_rw [hR]
  exact rio_sum_indep_coord_fin μ (fun k ↦ hψm (e k)) (fun k ↦ hψb (e k))
    (fun k ↦ hψ0 (e k)) hq

end Helpers

/-! ### 2. Dyadic Blocks and BKZ $L^q$ Concentration -/

section BousquetKlochkovZhivotovskiy

/-- Universal constant `8 * exp 2` in the Bousquet–Klochkov–Zhivotovskiy $L^q$ inequality. -/
def bkzConst : ℝ := 8 * Real.exp 2

/-- Definitional expansion of `ProbabilityTheory.bkzConst`. -/
theorem bkzConst_def : bkzConst = 8 * Real.exp 2 := rfl

/-- Positivity of `ProbabilityTheory.bkzConst`. -/
theorem bkzConst_pos : 0 < bkzConst := by
  rw [bkzConst_def]
  positivity

private def dyadicBlock (N K l : ℕ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j : Fin N ↦ j.val / 2 ^ (K - l) = i.val / 2 ^ (K - l))

private lemma mem_dyadicBlock_self (N K l : ℕ) (i : Fin N) :
    i ∈ dyadicBlock N K l i := by
  simp [dyadicBlock]

private lemma dyadicBlock_eq_of_mem {N K l : ℕ} {i j : Fin N} (hj : j ∈ dyadicBlock N K l i) :
    dyadicBlock N K l j = dyadicBlock N K l i := by
  simp only [dyadicBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj]

private lemma dyadicBlock_zero_eq_univ {N : ℕ} (hN : N ≤ 2 ^ Nat.clog 2 N) (i : Fin N) :
    dyadicBlock N (Nat.clog 2 N) 0 i = Finset.univ := by
  ext j
  simp only [dyadicBlock, Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero, iff_true]
  have hj : j.val < 2 ^ Nat.clog 2 N := lt_of_lt_of_le j.isLt hN
  have hi : i.val < 2 ^ Nat.clog 2 N := lt_of_lt_of_le i.isLt hN
  rw [Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hi]

private lemma dyadicBlock_clog_eq_singleton {N K : ℕ} (i : Fin N) :
    dyadicBlock N K K i = {i} := by
  ext j
  simp [dyadicBlock, Fin.ext_iff]

private lemma dyadicBlock_succ_subset {N K l : ℕ} (hl : l < K) (i : Fin N) :
    dyadicBlock N K (l + 1) i ⊆ dyadicBlock N K l i := by
  intro j hj
  simp only [dyadicBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  have hpow : 2 ^ (K - l) = 2 ^ (K - (l + 1)) * 2 := by
    rw [show K - l = (K - (l + 1)) + 1 by omega, pow_succ]
  rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hj]

private lemma card_filter_div_eq_le {N d : ℕ} (hd : 0 < d) (q : ℕ) :
    (Finset.univ.filter (fun j : Fin N ↦ j.val / d = q)).card ≤ d := by
  let s := Finset.univ.filter (fun j : Fin N ↦ j.val / d = q)
  have hinj : Set.InjOn (fun j : Fin N ↦ j.val % d) s := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, s, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    dsimp only at hab
    ext
    have hda := Nat.div_add_mod a.val d
    have hdb := Nat.div_add_mod b.val d
    rw [← hda, ← hdb, ha, hb, hab]
  have hsub : s.image (fun j : Fin N ↦ j.val % d) ⊆ Finset.range d := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hd)
  calc
    s.card = (s.image (fun j : Fin N ↦ j.val % d)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range d).card := Finset.card_le_card hsub
    _ = d := Finset.card_range d

private lemma card_dyadicBlock_le {N K l : ℕ} (i : Fin N) :
    (dyadicBlock N K l i).card ≤ 2 ^ (K - l) :=
  card_filter_div_eq_le (pow_pos zero_lt_two _) _

private lemma card_dyadicBlock_sdiff_le {N K l : ℕ} (hl : l < K) (i : Fin N) :
    (dyadicBlock N K l i \ dyadicBlock N K (l + 1) i).card ≤ 2 ^ (K - (l + 1)) := by
  let d := 2 ^ (K - (l + 1))
  have hd : 0 < d := pow_pos zero_lt_two _
  have hpow : 2 ^ (K - l) = 2 * d := by
    rw [show K - l = (K - (l + 1)) + 1 by omega, pow_succ']
  let q₀ := i.val / (2 * d)
  have hsub : dyadicBlock N K l i \ dyadicBlock N K (l + 1) i ⊆
      Finset.univ.filter (fun j : Fin N ↦
        j.val / d = if i.val / d = 2 * q₀ then 2 * q₀ + 1 else 2 * q₀) := by
    intro j hj
    rcases Finset.mem_sdiff.mp hj with ⟨hj0, hj1⟩
    simp only [dyadicBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hj0 hj1 ⊢
    simp_rw [hpow, mul_comm 2 d, ← Nat.div_div_eq_div_mul] at hj0
    have hj0' : j.val / d / 2 = q₀ := by
      dsimp only [q₀]
      rw [mul_comm 2 d, ← Nat.div_div_eq_div_mul]
      exact hj0
    have hi0' : i.val / d / 2 = q₀ := by
      dsimp only [q₀]
      rw [mul_comm 2 d, ← Nat.div_div_eq_div_mul]
    have h_cases : ∀ m : ℕ, m / 2 = q₀ → m = 2 * q₀ ∨ m = 2 * q₀ + 1 := fun m hm ↦ by omega
    rcases h_cases (i.val / d) hi0' with hi_eq | hi_eq
    · have hite : (if i.val / d = 2 * q₀ then 2 * q₀ + 1 else 2 * q₀) = 2 * q₀ + 1 := by
        simp [hi_eq]
      rw [hite]
      rcases h_cases (j.val / d) hj0' with hj_eq | hj_eq
      · exact absurd (hj_eq.trans hi_eq.symm) hj1
      · exact hj_eq
    · have hite : (if i.val / d = 2 * q₀ then 2 * q₀ + 1 else 2 * q₀) = 2 * q₀ := by
        simp [hi_eq]
      rw [hite]
      rcases h_cases (j.val / d) hj0' with hj_eq | hj_eq
      · exact hj_eq
      · exact absurd (hj_eq.trans hi_eq.symm) hj1
  exact (Finset.card_le_card hsub).trans (card_filter_div_eq_le hd _)

private lemma card_dyadicBlocks_le {N l : ℕ} (hl : l ≤ Nat.clog 2 N) :
    ((Finset.univ : Finset (Fin N)).image (dyadicBlock N (Nat.clog 2 N) l)).card ≤ 2 ^ l := by
  let K := Nat.clog 2 N
  have hN : N ≤ 2 ^ K := Nat.le_pow_clog (by norm_num) N
  let f : Fin N → ℕ := fun i ↦ i.val / 2 ^ (K - l)
  have hsub : (Finset.univ : Finset (Fin N)).image f ⊆ Finset.range (2 ^ l) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
    refine Finset.mem_range.mpr ?_
    have hi : i.val < 2 ^ K := lt_of_lt_of_le i.isLt hN
    have hpow : 2 ^ K = 2 ^ (K - l) * 2 ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hl]
    rw [Nat.div_lt_iff_lt_mul (pow_pos zero_lt_two _)]
    linarith [hpow]
  have hle : ((Finset.univ : Finset (Fin N)).image (dyadicBlock N K l)).card ≤
      ((Finset.univ : Finset (Fin N)).image f).card := by
    refine Finset.card_le_card_of_injOn
      (fun b ↦ if hb : b.Nonempty then f hb.choose else 0)
      (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ hEq ↦ ?_)
    · rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
      have hne : (dyadicBlock N K l i).Nonempty := ⟨i, mem_dyadicBlock_self N K l i⟩
      simp only [hne, ↓reduceDIte]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · rcases Finset.mem_image.mp hb₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hb₂ with ⟨i₂, _, rfl⟩
      have hne₁ : (dyadicBlock N K l i₁).Nonempty := ⟨i₁, mem_dyadicBlock_self N K l i₁⟩
      have hne₂ : (dyadicBlock N K l i₂).Nonempty := ⟨i₂, mem_dyadicBlock_self N K l i₂⟩
      simp only [hne₁, hne₂, ↓reduceDIte] at hEq
      have hm₁ := hne₁.choose_spec
      have hm₂ := hne₂.choose_spec
      simp only [dyadicBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
      have hfi : f i₁ = f i₂ := hm₁.symm.trans (hEq.trans hm₂)
      ext j
      simp only [dyadicBlock, Finset.mem_filter, Finset.mem_univ, true_and]
      change f j = f i₁ ↔ f j = f i₂
      rw [hfi]
  exact hle.trans ((Finset.card_le_card hsub).trans_eq (Finset.card_range (2 ^ l)))

private lemma two_pow_clog_lt_two_mul {N : ℕ} (hN : 1 ≤ N) :
    2 ^ Nat.clog 2 N < 2 * N := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · norm_num [Nat.clog_one_right]
  · have hpos : 0 < Nat.clog 2 N := (Nat.clog_pos (by norm_num) hN2)
    have hlt := Nat.pow_pred_clog_lt_self 2 hN2
    calc
      2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      _ < 2 * N := Nat.mul_lt_mul_of_pos_left hlt zero_lt_two

private lemma bkz_block_bound {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (K l : ℕ) (hl : l < K)
    (g : Fin N → (Fin N → α) → ℝ) (hg : ∀ i, Measurable (g i))
    {U γ : ℝ} (hU : 0 ≤ U) (hγ : 0 ≤ γ) (hbdd : ∀ i x, |g i x| ≤ U)
    (hmean : ∀ i x, ∫ y, g i (Function.update x i y) ∂μ = 0)
    (hdiff : ∀ i j x y, i ≠ j → |g i x - g i (Function.update x j y)| ≤ γ)
    {q : ℝ} (hq : 2 ≤ q) (i₀ : Fin N) :
    let h := fun l' i x ↦ subsetCoordExp μ ((dyadicBlock N K l' i).erase i) (g i) x
    let B := dyadicBlock N K (l + 1) i₀
    (∫ x, |∑ i ∈ B, (h (l + 1) i x - h l i x)| ^ q ∂Measure.pi (fun _ : Fin N ↦ μ)) ^ (1 / q) ≤
      (4 * Real.exp 2) * q * ((2 ^ (K - (l + 1)) : ℕ) : ℝ) * γ := by
  intro h B
  let μPi : Measure (Fin N → α) := Measure.pi (fun _ : Fin N ↦ μ)
  let S := dyadicBlock N K l i₀ \ B
  have hq0 : 0 < q := by linarith
  have hh_meas : ∀ l' i, Measurable (h l' i) := fun l' i ↦
    measurable_subsetCoordExp μ _ (hg i)
  have hh_bdd : ∀ l' i x, |h l' i x| ≤ U := fun l' i x ↦
    abs_subsetCoordExp_le_const μ _ (hbdd i) x
  have hh_mean : ∀ l' i x, ∫ a, h l' i (Function.update x i a) ∂μ = 0 := fun l' i x ↦
    subsetCoordExp_integral_update_eq_zero μ _ (hg i) (hbdd i)
      (Finset.notMem_erase i _) (hmean i) x
  have hh_bd : ∀ i, HasBoundedDifferences (g i) (fun j ↦ if j = i then 2 * U else γ) := by
    intro i
    rw [hasBoundedDifferences_iff_update]
    intro j x y
    by_cases hji : j = i
    · subst hji
      calc
        |g j (Function.update x j y) - g j x|
          ≤ |g j (Function.update x j y)| + |g j x| := abs_sub _ _
        _ ≤ U + U := add_le_add (hbdd j _) (hbdd j x)
        _ = 2 * U := by ring
        _ = (if j = j then 2 * U else γ) := by simp
    · have hite : (if j = i then 2 * U else γ) = γ := by simp [hji]
      rw [hite, abs_sub_comm]
      exact hdiff i j x y (Ne.symm hji)
  have hh_bd_sub : ∀ l' i j x y, i ≠ j →
      |h l' i x - h l' i (Function.update x j y)| ≤ γ := by
    intro l' i j x y hij
    have hbd_h := (hh_bd i).subsetCoordExp μ ((dyadicBlock N K l' i).erase i) (hg i)
    rw [hasBoundedDifferences_iff_update] at hbd_h
    have hstep := hbd_h j x y
    have hite : (if j = i then 2 * U else γ) = γ := by simp [hij.symm]
    rw [hite, abs_sub_comm] at hstep
    exact hstep
  have hBS_disj : ∀ i ∈ B, Disjoint (B.erase i) S := fun i _ ↦
    Finset.disjoint_sdiff.mono_left (Finset.erase_subset i B)
  have hBS_union : ∀ i ∈ B, (dyadicBlock N K l i).erase i = B.erase i ∪ S := by
    intro i hi
    have hi0 : i ∈ dyadicBlock N K l i₀ := dyadicBlock_succ_subset hl i₀ hi
    have hPeq : dyadicBlock N K l i = dyadicBlock N K l i₀ := dyadicBlock_eq_of_mem hi0
    rw [hPeq]
    ext j
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, S]
    constructor
    · rintro ⟨hji, hjP⟩
      by_cases hjB : j ∈ B
      · exact Or.inl ⟨hji, hjB⟩
      · exact Or.inr ⟨hjP, hjB⟩
    · rintro (⟨hji, hjB⟩ | ⟨hjP, hjB⟩)
      · exact ⟨hji, dyadicBlock_succ_subset hl i₀ hjB⟩
      · exact ⟨fun h' ↦ hjB (h' ▸ hi), hjP⟩
  have hhl_eq : ∀ i ∈ B, ∀ x, h l i x = subsetCoordExp μ S (h (l + 1) i) x := by
    intro i hi x
    have hBeq : dyadicBlock N K (l + 1) i = B := dyadicBlock_eq_of_mem hi
    change subsetCoordExp μ ((dyadicBlock N K l i).erase i) (g i) x =
      subsetCoordExp μ S (subsetCoordExp μ ((dyadicBlock N K (l + 1) i).erase i) (g i)) x
    rw [hBeq, hBS_union i hi, Finset.union_comm (B.erase i) S,
      ← subsetCoordExp_union μ (hBS_disj i hi).symm (hg i) (hbdd i) x]
  have hδ_mom : ∀ i ∈ B,
      (∫ x, |h (l + 1) i x - h l i x| ^ q ∂μPi) ^ (1 / q) ≤
        (4 * Real.exp 2) * Real.sqrt (q * (S.card : ℝ)) * γ := by
    intro i hi
    have hiS : i ∉ S := fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 hi
    have hrew : (fun x ↦ |h (l + 1) i x - h l i x| ^ q) =
        fun x ↦ |h (l + 1) i x - subsetCoordExp μ S (h (l + 1) i) x| ^ q := by
      ext x
      rw [hhl_eq i hi x]
    rw [hrew]
    have hbdS : ∀ j ∈ S, ∀ x y, |h (l + 1) i x - h (l + 1) i (Function.update x j y)| ≤ γ :=
      fun j hj x y ↦ hh_bd_sub (l + 1) i j x y (fun h' ↦ hiS (h' ▸ hj))
    have hsub := rpow_integral_abs_sub_subsetCoordExp_le μ S (hh_meas (l + 1) i)
      (hh_bdd (l + 1) i) hγ hbdS hq0
    refine hsub.trans ?_
    have hS_sq : Real.sqrt ((S.card : ℝ) * γ ^ 2 / 2) =
        Real.sqrt (1 / 2) * Real.sqrt (S.card : ℝ) * γ := by
      rw [show (S.card : ℝ) * γ ^ 2 / 2 = (1 / 2) * (S.card : ℝ) * γ ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hγ]
    rw [hS_sq]
    have hg_step : (2 * Real.Gamma (q / 2 + 1)) ^ (1 / q) *
        (Real.sqrt (1 / 2) * Real.sqrt (S.card : ℝ) * γ) =
        ((2 * Real.Gamma (q / 2 + 1)) ^ (1 / q) * Real.sqrt (1 / 2)) *
          Real.sqrt (S.card : ℝ) * γ := by ring
    rw [hg_step]
    have hmul : ((2 * Real.Gamma (q / 2 + 1)) ^ (1 / q) * Real.sqrt (1 / 2)) *
        Real.sqrt (S.card : ℝ) * γ ≤
        (4 * Real.exp 2 * Real.sqrt q) * Real.sqrt (S.card : ℝ) * γ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (gamma_subgaussian_const_le hq) (Real.sqrt_nonneg _)) hγ
    refine hmul.trans_eq ?_
    rw [Real.sqrt_mul hq0.le]
    ring
  let δ : B → (Fin N → α) → ℝ := fun i x ↦ h (l + 1) i.1 x - h l i.1 x
  have hδ_meas : ∀ i : B, Measurable (δ i) := fun i ↦
    (hh_meas (l + 1) i.1).sub (hh_meas l i.1)
  have hδ_bdd : ∀ (i : B) x, |δ i x| ≤ 2 * U := fun i x ↦ by
    calc
      |h (l + 1) i.1 x - h l i.1 x| ≤ |h (l + 1) i.1 x| + |h l i.1 x| := abs_sub _ _
      _ ≤ U + U := add_le_add (hh_bdd (l + 1) i.1 x) (hh_bdd l i.1 x)
      _ = 2 * U := by ring
  have hδ_indep : ∀ (i : B) (y : B → α) (x : Fin N → α),
      δ i (blockSplice B y x) = δ i (Function.update x i.1 (y i)) := by
    intro i y x
    have hBeq : dyadicBlock N K (l + 1) i.1 = B := dyadicBlock_eq_of_mem i.2
    have h1 : h (l + 1) i.1 (blockSplice B y x) =
        h (l + 1) i.1 (Function.update x i.1 (y i)) := by
      apply subsetCoordExp_eq_of_agrees_outside
      intro j hj
      rw [hBeq] at hj
      by_cases hji : j = i.1
      · subst hji
        simp [blockSplice_apply_mem y x i.2]
      · rw [Function.update_of_ne hji]
        have hjB : j ∉ B := fun hmem ↦ hj (Finset.mem_erase.mpr ⟨hji, hmem⟩)
        exact blockSplice_apply_notMem y x hjB
    have h2 : h l i.1 (blockSplice B y x) =
        h l i.1 (Function.update x i.1 (y i)) := by
      apply subsetCoordExp_eq_of_agrees_outside
      intro j hj
      have hB_sub : ∀ m, m ∈ B → m ∈ dyadicBlock N K l i.1 := by
        intro m hm
        have hm' : m ∈ dyadicBlock N K (l + 1) i.1 := hBeq.symm ▸ hm
        exact dyadicBlock_succ_subset hl i.1 hm'
      by_cases hji : j = i.1
      · subst hji
        simp [blockSplice_apply_mem y x i.2]
      · rw [Function.update_of_ne hji]
        have hjB : j ∉ B := fun hmem ↦ hj (Finset.mem_erase.mpr ⟨hji, hB_sub j hmem⟩)
        exact blockSplice_apply_notMem y x hjB
    simp only [δ, h1, h2]
  have hδ_mean : ∀ (i : B) (x : Fin N → α),
      ∫ a, δ i (Function.update x i.1 a) ∂μ = 0 := by
    intro i x
    have hupd_meas : Measurable (Function.update x i.1) := measurable_update x
    have hi1 : Integrable (fun a ↦ h (l + 1) i.1 (Function.update x i.1 a)) μ :=
      integrable_of_abs_le μ (M := U)
        ((hh_meas (l + 1) i.1).comp hupd_meas) (fun _ ↦ hh_bdd (l + 1) i.1 _)
    have hi0 : Integrable (fun a ↦ h l i.1 (Function.update x i.1 a)) μ :=
      integrable_of_abs_le μ (M := U)
        ((hh_meas l i.1).comp hupd_meas) (fun _ ↦ hh_bdd l i.1 _)
    simp only [δ]
    rw [integral_sub hi1 hi0, hh_mean (l + 1) i.1 x, hh_mean l i.1 x, sub_zero]
  let μB : Measure (B → α) := Measure.pi fun _ : B ↦ μ
  let G : (Fin N → α) → ℝ := fun x ↦
    (∫ y : B → α, |∑ i : B, δ i (blockSplice B y x)| ^ q ∂μB) ^ (2 / q)
  let Z : B → (Fin N → α) → ℝ := fun i x ↦
    (∫ y : B → α, |δ i (blockSplice B y x)| ^ q ∂μB) ^ (2 / q)
  have hG_slice : ∀ x : Fin N → α, G x ≤ (q - 1) * ∑ i : B, Z i x := by
    intro x
    let ψ : B → α → ℝ := fun i a ↦ δ i (Function.update x i.1 a)
    have hψm : ∀ i : B, Measurable (ψ i) := fun i ↦
      (hδ_meas i).comp (measurable_update x : Measurable (Function.update x i.1))
    have hψb : ∀ (i : B) (a : α), |ψ i a| ≤ 2 * U := fun i a ↦ hδ_bdd i _
    have hψ0 : ∀ i : B, ∫ a, ψ i a ∂μ = 0 := fun i ↦ hδ_mean i x
    have hrio := rio_sum_indep_coord_finset μ B hψm hψb hψ0 hq
    have hL_eq : (∫ y : B → α, |∑ i : B, δ i (blockSplice B y x)| ^ q ∂μB) =
        ∫ y : B → α, |∑ i : B, ψ i (y i)| ^ q ∂μB := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      have hsum_eq : ∑ i : B, δ i (blockSplice B y x) = ∑ i : B, ψ i (y i) :=
        Finset.sum_congr rfl fun i _ ↦ hδ_indep i y x
      rw [hsum_eq]
    have hR_eq : ∀ i : B, (∫ y : B → α, |δ i (blockSplice B y x)| ^ q ∂μB) =
        ∫ y : B → α, |ψ i (y i)| ^ q ∂μB := fun i ↦ by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [hδ_indep i y x]
    simpa only [G, Z, hL_eq, hR_eq] using hrio
  have hG_meas : Measurable G := by
    have hm : Measurable (Function.uncurry fun x (y : B → α) ↦
        |∑ i : B, δ i (blockSplice B y x)| ^ q) :=
      (continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
        (hδ_meas i).comp ((measurable_blockSplice B).comp measurable_swap))).pow_const q
    exact (hm.stronglyMeasurable.integral_prod_right.measurable).pow_const (2 / q)
  have hZ_meas : ∀ i : B, Measurable (Z i) := fun i ↦ by
    have hm : Measurable (Function.uncurry fun x (y : B → α) ↦
        |δ i (blockSplice B y x)| ^ q) :=
      (continuous_abs.measurable.comp
        ((hδ_meas i).comp ((measurable_blockSplice B).comp measurable_swap))).pow_const q
    exact (hm.stronglyMeasurable.integral_prod_right.measurable).pow_const (2 / q)
  let M_GZ : ℝ := ((B.card : ℝ) * (2 * U) + 2 * U) ^ 2
  have hG_bdd : ∀ x, G x ≤ M_GZ := fun x ↦ by
    have hsum_le : ∀ y : B → α, |∑ i : B, δ i (blockSplice B y x)| ^ q ≤
        ((B.card : ℝ) * (2 * U)) ^ q := fun y ↦ by
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq0.le
      calc
        |∑ i : B, δ i (blockSplice B y x)| ≤ ∑ i : B, |δ i (blockSplice B y x)| :=
          abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : B, (2 * U) := Finset.sum_le_sum fun i _ ↦ hδ_bdd i _
        _ = (B.card : ℝ) * (2 * U) := by simp
    have hint : ∫ y : B → α, |∑ i : B, δ i (blockSplice B y x)| ^ q ∂μB ≤
        ((B.card : ℝ) * (2 * U)) ^ q := by
      have hm : Measurable (fun y : B → α ↦ |∑ i : B, δ i (blockSplice B y x)| ^ q) :=
        (continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
          (hδ_meas i).comp (measurable_blockSplice_left B x))).pow_const q
      calc
        ∫ y : B → α, |∑ i : B, δ i (blockSplice B y x)| ^ q ∂μB
          ≤ ∫ _ : B → α, ((B.card : ℝ) * (2 * U)) ^ q ∂μB :=
              integral_mono (integrable_of_abs_le μB hm fun y ↦ by
                rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
                exact hsum_le y) (integrable_const _) hsum_le
        _ = ((B.card : ℝ) * (2 * U)) ^ q := by simp
    calc
      G x ≤ (((B.card : ℝ) * (2 * U)) ^ q) ^ (2 / q) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
            hint (by positivity)
      _ = ((B.card : ℝ) * (2 * U)) ^ (2 : ℝ) := by
          rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ 2 hq0.ne']
      _ = ((B.card : ℝ) * (2 * U)) ^ 2 := Real.rpow_two _
      _ ≤ M_GZ := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hZ_bdd : ∀ i : B, ∀ x, Z i x ≤ M_GZ := fun i x ↦ by
    have hint : ∫ y : B → α, |δ i (blockSplice B y x)| ^ q ∂μB ≤ (2 * U) ^ q := by
      have hm : Measurable (fun y : B → α ↦ |δ i (blockSplice B y x)| ^ q) :=
        (continuous_abs.measurable.comp
          ((hδ_meas i).comp (measurable_blockSplice_left B x))).pow_const q
      calc
        ∫ y : B → α, |δ i (blockSplice B y x)| ^ q ∂μB
          ≤ ∫ _ : B → α, (2 * U) ^ q ∂μB :=
              integral_mono (integrable_of_abs_le μB hm fun y ↦ by
                rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
                exact Real.rpow_le_rpow (abs_nonneg _) (hδ_bdd i _) hq0.le)
                (integrable_const _)
                (fun y ↦ Real.rpow_le_rpow (abs_nonneg _) (hδ_bdd i _) hq0.le)
        _ = (2 * U) ^ q := by simp
    calc
      Z i x ≤ ((2 * U) ^ q) ^ (2 / q) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
            hint (by positivity)
      _ = (2 * U) ^ (2 : ℝ) := by
          rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ 2 hq0.ne']
      _ = (2 * U) ^ 2 := Real.rpow_two _
      _ ≤ M_GZ := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          have : 0 ≤ (B.card : ℝ) * (2 * U) := by positivity
          linarith
  have hmink := rpow_integral_le_sum_of_nonneg_le μPi Finset.univ (c := q - 1) (M := M_GZ)
    (by linarith) hG_meas (fun _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) q) _) hG_bdd
    (fun i _ ↦ hZ_meas i) (fun i _ _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) q) _) (fun i _ x ↦ hZ_bdd i x)
    hG_slice (p := q / 2) (by linarith)
  have hmpB := measurePreserving_blockSplice μ B
  have hL_pow : ∫ x, (G x) ^ (q / 2) ∂μPi =
      ∫ x, |∑ i ∈ B, (h (l + 1) i x - h l i x)| ^ q ∂μPi := by
    have hF_meas : Measurable (fun x : Fin N → α ↦ |∑ i ∈ B, (h (l + 1) i x - h l i x)| ^ q) :=
      (continuous_abs.measurable.comp (Finset.measurable_sum B fun i _ ↦
        (hh_meas (l + 1) i).sub (hh_meas l i))).pow_const q
    have hF_int : Integrable (fun x : Fin N → α ↦ |∑ i ∈ B, (h (l + 1) i x - h l i x)| ^ q) μPi :=
      integrable_of_abs_le μPi (M := ((B.card : ℝ) * (2 * U)) ^ q) hF_meas fun x ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq0.le
        calc
          |∑ i ∈ B, (h (l + 1) i x - h l i x)|
            ≤ ∑ i ∈ B, |h (l + 1) i x - h l i x| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ B, (2 * U) := Finset.sum_le_sum fun i hi ↦ hδ_bdd ⟨i, hi⟩ x
          _ = (B.card : ℝ) * (2 * U) := by simp
    have hcomp_int := hmpB.integrable_comp_of_integrable hF_int
    have hGx_eq : ∀ x, (G x) ^ (q / 2) =
        ∫ y : B → α, |∑ i ∈ B, (h (l + 1) i (blockSplice B y x) -
          h l i (blockSplice B y x))| ^ q ∂μB := fun x ↦ by
      dsimp only [G]
      rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q),
        show (2 / q) * (q / 2) = 1 by field_simp [hq0.ne'], Real.rpow_one]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      have hsum : ∑ i : B, δ i (blockSplice B y x) =
          ∑ i ∈ B, (h (l + 1) i (blockSplice B y x) - h l i (blockSplice B y x)) :=
        Finset.sum_coe_sort B (fun i ↦ h (l + 1) i (blockSplice B y x) -
          h l i (blockSplice B y x))
      rw [hsum]
    simp_rw [hGx_eq]
    rw [← integral_prod_symm (fun p : (B → α) × (Fin N → α) ↦
      |∑ i ∈ B, (h (l + 1) i (blockSplice B p.1 p.2) -
        h l i (blockSplice B p.1 p.2))| ^ q) hcomp_int]
    change ∫ p : (B → α) × (Fin N → α),
        |∑ i ∈ B, (h (l + 1) i (blockSplice B p.1 p.2) - h l i (blockSplice B p.1 p.2))| ^ q
        ∂((Measure.pi fun _ : B ↦ μ).prod μPi) =
      ∫ x, |∑ i ∈ B, (h (l + 1) i x - h l i x)| ^ q ∂μPi
    conv_rhs =>
      dsimp only [μPi]
      rw [← hmpB.map_eq, integral_map hmpB.measurable.aemeasurable
        (by rw [hmpB.map_eq]; exact hF_meas.aestronglyMeasurable)]
  have hR_pow : ∀ i : B, ∫ x, (Z i x) ^ (q / 2) ∂μPi =
      ∫ x, |h (l + 1) i.1 x - h l i.1 x| ^ q ∂μPi := fun i ↦ by
    have hF_meas : Measurable (fun x : Fin N → α ↦ |δ i x| ^ q) :=
      (continuous_abs.measurable.comp (hδ_meas i)).pow_const q
    have hF_int : Integrable (fun x : Fin N → α ↦ |δ i x| ^ q) μPi :=
      integrable_of_abs_le μPi (M := (2 * U) ^ q) hF_meas fun x ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hδ_bdd i x) hq0.le
    have hcomp_int := hmpB.integrable_comp_of_integrable hF_int
    have hZx_eq : ∀ x, (Z i x) ^ (q / 2) =
        ∫ y : B → α, |δ i (blockSplice B y x)| ^ q ∂μB := fun x ↦ by
      dsimp only [Z]
      rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q),
        show (2 / q) * (q / 2) = 1 by field_simp [hq0.ne'], Real.rpow_one]
    simp_rw [hZx_eq]
    rw [← integral_prod_symm (fun p : (B → α) × (Fin N → α) ↦
      |δ i (blockSplice B p.1 p.2)| ^ q) hcomp_int]
    change ∫ p : (B → α) × (Fin N → α), |δ i (blockSplice B p.1 p.2)| ^ q
        ∂((Measure.pi fun _ : B ↦ μ).prod μPi) =
      ∫ x, |δ i x| ^ q ∂μPi
    conv_rhs =>
      dsimp only [μPi]
      rw [← hmpB.map_eq, integral_map hmpB.measurable.aemeasurable
        (by rw [hmpB.map_eq]; exact hF_meas.aestronglyMeasurable)]
  rw [hL_pow, show (1 : ℝ) / (q / 2) = 2 / q by ring] at hmink
  simp_rw [hR_pow] at hmink
  have hterm_sq : ∀ i : B,
      (∫ x, |h (l + 1) i.1 x - h l i.1 x| ^ q ∂μPi) ^ (2 / q) ≤
        ((4 * Real.exp 2) * Real.sqrt (q * (S.card : ℝ)) * γ) ^ 2 := fun i ↦ by
    have h1 := hδ_mom i.1 i.2
    have hsq := pow_le_pow_left₀
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q) _)
      h1 2
    rwa [← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q),
      show (1 / q) * ((2 : ℕ) : ℝ) = 2 / q by push_cast; ring] at hsq
  have hBS_le : (B.card : ℝ) * (S.card : ℝ) ≤
      ((2 ^ (K - (l + 1)) : ℕ) : ℝ) ^ 2 := by
    have hBc : (B.card : ℝ) ≤ (2 ^ (K - (l + 1)) : ℕ) := by
      exact_mod_cast card_dyadicBlock_le i₀
    have hSc : (S.card : ℝ) ≤ (2 ^ (K - (l + 1)) : ℕ) := by
      exact_mod_cast card_dyadicBlock_sdiff_le hl i₀
    nlinarith [Nat.cast_nonneg (α := ℝ) B.card, Nat.cast_nonneg (α := ℝ) S.card]
  have hsq_bound :
      (∫ x, |∑ i ∈ B, (h (l + 1) i x - h l i x)| ^ q ∂μPi) ^ (2 / q) ≤
        ((4 * Real.exp 2) * q * ((2 ^ (K - (l + 1)) : ℕ) : ℝ) * γ) ^ 2 := by
    calc
      (∫ x, |∑ i ∈ B, (h (l + 1) i x - h l i x)| ^ q ∂μPi) ^ (2 / q)
        ≤ (q - 1) * ∑ _ : B, ((4 * Real.exp 2) * Real.sqrt (q * (S.card : ℝ)) * γ) ^ 2 :=
          hmink.trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ hterm_sq i) (by linarith))
      _ = (q - 1) * (B.card : ℝ) *
            ((4 * Real.exp 2) ^ 2 * (q * (S.card : ℝ)) * γ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          ring
      _ ≤ q * (B.card : ℝ) * ((4 * Real.exp 2) ^ 2 * (q * (S.card : ℝ)) * γ ^ 2) := by
          have hnn : 0 ≤ (B.card : ℝ) * ((4 * Real.exp 2) ^ 2 * (q * (S.card : ℝ)) * γ ^ 2) :=
            by positivity
          nlinarith
      _ = (4 * Real.exp 2) ^ 2 * q ^ 2 * ((B.card : ℝ) * (S.card : ℝ)) * γ ^ 2 := by ring
      _ ≤ (4 * Real.exp 2) ^ 2 * q ^ 2 * ((2 ^ (K - (l + 1)) : ℕ) : ℝ) ^ 2 * γ ^ 2 := by
          gcongr
      _ = ((4 * Real.exp 2) * q * ((2 ^ (K - (l + 1)) : ℕ) : ℝ) * γ) ^ 2 := by ring
  have hsqrt_bound := Real.sqrt_le_sqrt hsq_bound
  rw [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q),
    show (2 / q) * (1 / 2) = 1 / q by field_simp [hq0.ne']] at hsqrt_bound
  exact hsqrt_bound

/-- **Bousquet–Klochkov–Zhivotovskiy (2020) $L^q$ ($q \ge 2$) concentration inequality** for
weakly correlated mean-zero sums on product probability spaces: if `N ≥ 1`, each `g i` is
measurable with `|g i x| ≤ U`, coordinate mean zero `∫ y, g i (Function.update x i y) ∂μ = 0`,
and bounded cross-coordinate differences `|g i x - g i (Function.update x j y)| ≤ γ` for `j ≠ i`,
then for all `q ≥ 2`,
`(∫ x, |∑ i : Fin N, g i x| ^ q ∂Measure.pi (fun _ ↦ μ)) ^ (1 / q) ≤
  bkzConst * (Real.sqrt (q * N) * U + q * N * γ * (Nat.clog 2 N + 1))`. -/
theorem rpow_integral_abs_sum_le_of_coord_mean_zero_bounded_diff {N : ℕ} (hN : 1 ≤ N)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {g : Fin N → (Fin N → α) → ℝ} (hg : ∀ i, Measurable (g i)) {U γ : ℝ} (hU : 0 ≤ U)
    (hγ : 0 ≤ γ) (hbdd : ∀ i x, |g i x| ≤ U)
    (hmean : ∀ i x, ∫ y, g i (Function.update x i y) ∂μ = 0)
    (hdiff : ∀ i j x y, i ≠ j → |g i x - g i (Function.update x j y)| ≤ γ)
    {q : ℝ} (hq : 2 ≤ q) :
    (∫ x, |∑ i : Fin N, g i x| ^ q ∂Measure.pi (fun _ ↦ μ)) ^ (1 / q) ≤
      bkzConst * (Real.sqrt (q * (N : ℝ)) * U + q * (N : ℝ) * γ * ((Nat.clog 2 N : ℝ) + 1)) := by
  classical
  have : Nonempty α := nonempty_of_isProbabilityMeasure μ
  let μPi : Measure (Fin N → α) := Measure.pi (fun _ : Fin N ↦ μ)
  let K : ℕ := Nat.clog 2 N
  have hNK : N ≤ 2 ^ K := Nat.le_pow_clog (by norm_num) N
  have h2K_lt : 2 ^ K < 2 * N := two_pow_clog_lt_two_mul hN
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  let h : ℕ → Fin N → (Fin N → α) → ℝ := fun l i x ↦
    subsetCoordExp μ ((dyadicBlock N K l i).erase i) (g i) x
  have hh_meas : ∀ l i, Measurable (h l i) := fun l i ↦
    measurable_subsetCoordExp μ _ (hg i)
  have hh_bdd : ∀ l i x, |h l i x| ≤ U := fun l i x ↦
    abs_subsetCoordExp_le_const μ _ (hbdd i) x
  have hh_mean : ∀ l i x, ∫ a, h l i (Function.update x i a) ∂μ = 0 := fun l i x ↦
    subsetCoordExp_integral_update_eq_zero μ _ (hg i) (hbdd i)
      (Finset.notMem_erase i _) (hmean i) x
  have hh0_eq_g : ∀ i x, h K i x = g i x := fun i x ↦ by
    have her : (dyadicBlock N K K i).erase i = ∅ := by
      rw [dyadicBlock_clog_eq_singleton, Finset.erase_singleton]
    simp only [h, her, subsetCoordExp_empty]
  have htel : ∀ x, ∑ i : Fin N, g i x =
      (∑ i : Fin N, h 0 i x) +
        ∑ l ∈ Finset.range K, ∑ i : Fin N, (h (l + 1) i x - h l i x) := by
    intro x
    have hterm : ∀ i : Fin N,
        g i x = h 0 i x + ∑ l ∈ Finset.range K, (h (l + 1) i x - h l i x) := fun i ↦ by
      rw [Finset.sum_range_sub (fun l ↦ h l i x) K, hh0_eq_g i x]
      ring
    simp_rw [hterm, Finset.sum_add_distrib,
      Finset.sum_comm (s := Finset.univ) (t := Finset.range K)]
  -- Base level l = 0: independent coordinates
  have hbase : (∫ x, |∑ i : Fin N, h 0 i x| ^ q ∂μPi) ^ (1 / q) ≤
      Real.sqrt (q * (N : ℝ)) * U := by
    let φ : Fin N → α → ℝ := fun i a ↦ h 0 i (fun _ ↦ a)
    have hφ_eq : ∀ i x, h 0 i x = φ i (x i) := fun i x ↦ by
      apply subsetCoordExp_eq_of_agrees_outside
      intro j hj
      rw [dyadicBlock_zero_eq_univ hNK i] at hj
      have hji : j = i := by
        by_contra hne
        exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
      rw [hji]
    have hφ_meas : ∀ i, Measurable (φ i) := fun i ↦
      (hh_meas 0 i).comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)
    have hφ_bdd : ∀ i a, |φ i a| ≤ U := fun i a ↦ hh_bdd 0 i _
    have hφ_mean : ∀ i, ∫ a, φ i a ∂μ = 0 := fun i ↦ by
      have hconst : ∀ x₀ : Fin N → α, (fun a ↦ φ i a) =
          fun a ↦ h 0 i (Function.update x₀ i a) := fun x₀ ↦ by
        ext a
        refine Eq.trans ?_ (hφ_eq i (Function.update x₀ i a)).symm
        dsimp only [φ]
        rw [Function.update_self]
      rw [hconst (fun _ ↦ Classical.arbitrary α)]
      exact hh_mean 0 i _
    let X : Fin N → (Fin N → α) → ℝ := fun i x ↦ φ i (x i)
    have hX_meas : ∀ i, Measurable (X i) := fun i ↦
      (hφ_meas i).comp (measurable_pi_apply i)
    have hX_mem : ∀ i, MemLp (X i) (ENNReal.ofReal q) μPi := fun i ↦
      MemLp.of_bound (hX_meas i).aestronglyMeasurable U
        (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hφ_bdd i (x i))
    have hX_indep : iIndepFun X μPi :=
      (iIndepFun_pi (μ := fun _ : Fin N ↦ μ) (X := fun _ a ↦ a)
        (fun _ ↦ aemeasurable_id)).comp φ hφ_meas
    have hX_mean : ∀ i, ∫ x, X i x ∂μPi = 0 := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin N ↦ μ) i
      have heq_eval : ∫ x, φ i (Function.eval i x) ∂μPi = ∫ a, φ i a ∂μ := by
        conv_rhs => rw [← hmp.map_eq]
        exact (integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact (hφ_meas i).aestronglyMeasurable)).symm
      change ∫ x, φ i (Function.eval i x) ∂μPi = 0
      rw [heq_eval, hφ_mean i]
    have hX_mom : ∀ i, ∫ x, |X i x| ^ q ∂μPi ≤ U ^ q := fun i ↦ by
      calc
        ∫ x, |X i x| ^ q ∂μPi ≤ ∫ _ : Fin N → α, U ^ q ∂μPi :=
          integral_mono
            (integrable_of_abs_le μPi ((continuous_abs.measurable.comp (hX_meas i)).pow_const q)
              fun x ↦ by
                rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
                exact Real.rpow_le_rpow (abs_nonneg _) (hφ_bdd i (x i)) hq0.le)
            (integrable_const _)
            (fun x ↦ Real.rpow_le_rpow (abs_nonneg _) (hφ_bdd i (x i)) hq0.le)
        _ = U ^ q := by simp
    have hrio := integral_abs_sampleMean_rpow_le hN hq hX_mem hX_indep hX_mean hX_mom
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hmul_N : ∫ x, |∑ i : Fin N, h 0 i x| ^ q ∂μPi ≤
        (q - 1) ^ (q / 2) * (N : ℝ) ^ (q / 2) * U ^ q := by
      have hrew : (fun x ↦ |(N : ℝ)⁻¹ * ∑ i : Fin N, X i x| ^ q) =
          fun x ↦ (N : ℝ) ^ (-q) * |∑ i : Fin N, h 0 i x| ^ q := by
        ext x
        rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
          abs_of_pos (inv_pos.mpr hN_pos), Real.inv_rpow hN_pos.le, Real.rpow_neg hN_pos.le]
        simp_rw [hφ_eq, X]
      rw [hrew, integral_const_mul] at hrio
      have hmul := mul_le_mul_of_nonneg_left hrio (Real.rpow_nonneg hN_pos.le q)
      rw [← mul_assoc, ← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
      refine hmul.trans_eq ?_
      calc
        (N : ℝ) ^ q * ((q - 1) ^ (q / 2) * (N : ℝ) ^ (-(q / 2)) * U ^ q)
          = (q - 1) ^ (q / 2) * ((N : ℝ) ^ q * (N : ℝ) ^ (-(q / 2))) * U ^ q := by ring
        _ = (q - 1) ^ (q / 2) * (N : ℝ) ^ (q / 2) * U ^ q := by
            rw [← Real.rpow_add hN_pos, show q + -(q / 2) = q / 2 by ring]
    have hpow := Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q) hmul_N
      (by positivity : 0 ≤ 1 / q)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hU q),
      Real.mul_rpow (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hN_pos.le _),
      ← Real.rpow_mul (by linarith), ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hU,
      show (q / 2) * (1 / q) = 1 / 2 by field_simp [hq0.ne'],
      mul_one_div_cancel hq0.ne', Real.rpow_one, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hpow
    refine hpow.trans ?_
    rw [← Real.sqrt_mul (by linarith : 0 ≤ q - 1)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) hU
  -- Dyadic levels l ∈ range K
  have hlevel : ∀ l ∈ Finset.range K,
      (∫ x, |∑ i : Fin N, (h (l + 1) i x - h l i x)| ^ q ∂μPi) ^ (1 / q) ≤
        bkzConst * q * (N : ℝ) * γ := by
    intro l hl_mem
    have hl : l < K := Finset.mem_range.mp hl_mem
    let blocks := (Finset.univ : Finset (Fin N)).image (dyadicBlock N K (l + 1))
    have hpart : ∀ x, ∑ i : Fin N, (h (l + 1) i x - h l i x) =
        ∑ b ∈ blocks, ∑ i ∈ b, (h (l + 1) i x - h l i x) := by
      intro x
      have hdisj : (blocks : Set (Finset (Fin N))).PairwiseDisjoint id := by
        rintro b₁ hb₁ b₂ hb₂ hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hb₁) with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hb₂) with ⟨i₂, _, rfl⟩
        dsimp only [Function.onFun, id_eq]
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        exact hne ((dyadicBlock_eq_of_mem hj₁).symm.trans (dyadicBlock_eq_of_mem hj₂))
      have huniv : blocks.biUnion id = Finset.univ := by
        ext j
        simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, blocks]
        exact ⟨dyadicBlock N K (l + 1) j,
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩,
          mem_dyadicBlock_self N K (l + 1) j⟩
      conv_lhs => rw [← huniv, Finset.sum_biUnion hdisj]
      simp only [id_eq]
    have hblock_le : ∀ b ∈ blocks,
        (∫ x, |∑ i ∈ b, (h (l + 1) i x - h l i x)| ^ q ∂μPi) ^ (1 / q) ≤
          (4 * Real.exp 2) * q * ((2 ^ (K - (l + 1)) : ℕ) : ℝ) * γ := by
      intro b hb_mem
      rcases Finset.mem_image.mp hb_mem with ⟨i₀, _, rfl⟩
      exact bkz_block_bound μ K l hl g hg hU hγ hbdd hmean hdiff hq i₀
    have htri := rpow_integral_abs_sum_le_sum_rpow μPi blocks
      (fun b x ↦ ∑ i ∈ b, (h (l + 1) i x - h l i x))
      (fun b _ ↦ Finset.measurable_sum b fun i _ ↦ (hh_meas (l + 1) i).sub (hh_meas l i))
      (fun b _ x ↦ by
        calc
          |∑ i ∈ b, (h (l + 1) i x - h l i x)|
            ≤ ∑ i ∈ b, |h (l + 1) i x - h l i x| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ b, (2 * U) := Finset.sum_le_sum fun i _ ↦ by
              linarith [abs_sub (h (l + 1) i x) (h l i x), hh_bdd (l + 1) i x, hh_bdd l i x]
          _ ≤ (N : ℝ) * (2 * U) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.card_le_univ b).trans_eq (Fintype.card_fin N))
                (by positivity))
      hq1
    have hrew_sum : (fun x ↦ |∑ i : Fin N, (h (l + 1) i x - h l i x)| ^ q) =
        fun x ↦ |∑ b ∈ blocks, ∑ i ∈ b, (h (l + 1) i x - h l i x)| ^ q := by
      ext x
      rw [hpart x]
    rw [hrew_sum]
    have hblocks_card : (blocks.card : ℝ) ≤ (2 ^ (l + 1) : ℕ) := by
      exact_mod_cast card_dyadicBlocks_le (by omega : l + 1 ≤ K)
    have h2K_real : ((2 ^ (l + 1) : ℕ) : ℝ) * ((2 ^ (K - (l + 1)) : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      norm_cast
      rw [← pow_add, Nat.add_sub_of_le (by omega : l + 1 ≤ K)]
      exact h2K_lt.le
    calc
      (∫ x, |∑ b ∈ blocks, ∑ i ∈ b, (h (l + 1) i x - h l i x)| ^ q ∂μPi) ^ (1 / q)
        ≤ ∑ b ∈ blocks, (∫ x, |∑ i ∈ b, (h (l + 1) i x - h l i x)| ^ q ∂μPi) ^ (1 / q) := htri
      _ ≤ ∑ _ ∈ blocks, (4 * Real.exp 2) * q * ((2 ^ (K - (l + 1)) : ℕ) : ℝ) * γ :=
          Finset.sum_le_sum hblock_le
      _ = (blocks.card : ℝ) * ((4 * Real.exp 2) * q * ((2 ^ (K - (l + 1)) : ℕ) : ℝ) * γ) := by
          simp
      _ ≤ ((2 ^ (l + 1) : ℕ) : ℝ) *
            ((4 * Real.exp 2) * q * ((2 ^ (K - (l + 1)) : ℕ) : ℝ) * γ) := by
          gcongr
      _ = (4 * Real.exp 2) * q *
            (((2 ^ (l + 1) : ℕ) : ℝ) * ((2 ^ (K - (l + 1)) : ℕ) : ℝ)) * γ := by ring
      _ ≤ (4 * Real.exp 2) * q * (2 * (N : ℝ)) * γ := by
          gcongr
      _ = bkzConst * q * (N : ℝ) * γ := by rw [bkzConst_def]; ring
  -- Combine l = 0 and l ∈ range K via L^q triangle inequality
  let G_arr : ℕ → (Fin N → α) → ℝ := fun l x ↦
    if l = 0 then ∑ i : Fin N, h 0 i x
    else ∑ i : Fin N, (h l i x - h (l - 1) i x)
  have hsum_G : ∀ x, ∑ i : Fin N, g i x = ∑ l ∈ Finset.range (K + 1), G_arr l x := by
    intro x
    rw [Finset.sum_range_succ' _ K]
    simp only [G_arr, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    rw [htel x, add_comm]
  have hG_meas : ∀ l ∈ Finset.range (K + 1), Measurable (G_arr l) := by
    intro l _
    by_cases hl : l = 0
    · simp only [G_arr, hl, ↓reduceIte]
      exact Finset.measurable_sum Finset.univ fun i _ ↦ hh_meas 0 i
    · simp only [G_arr, hl, ↓reduceIte]
      exact Finset.measurable_sum Finset.univ fun i _ ↦ (hh_meas l i).sub (hh_meas (l - 1) i)
  have hG_bdd : ∀ l ∈ Finset.range (K + 1), ∀ x, |G_arr l x| ≤ (N : ℝ) * (2 * U) := by
    intro l _ x
    by_cases hl : l = 0
    · simp only [G_arr, hl, ↓reduceIte]
      calc
        |∑ i : Fin N, h 0 i x| ≤ ∑ i : Fin N, |h 0 i x| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, (2 * U) := Finset.sum_le_sum fun i _ ↦ by linarith [hh_bdd 0 i x]
        _ = (N : ℝ) * (2 * U) := by simp
    · simp only [G_arr, hl, ↓reduceIte]
      calc
        |∑ i : Fin N, (h l i x - h (l - 1) i x)|
          ≤ ∑ i : Fin N, |h l i x - h (l - 1) i x| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, (2 * U) := Finset.sum_le_sum fun i _ ↦ by
            linarith [abs_sub (h l i x) (h (l - 1) i x), hh_bdd l i x, hh_bdd (l - 1) i x]
        _ = (N : ℝ) * (2 * U) := by simp
  have htri_all := rpow_integral_abs_sum_le_sum_rpow μPi (Finset.range (K + 1)) G_arr
    hG_meas hG_bdd hq1
  have hrew_all : (fun x ↦ |∑ i : Fin N, g i x| ^ q) =
      fun x ↦ |∑ l ∈ Finset.range (K + 1), G_arr l x| ^ q := by
    ext x
    rw [hsum_G x]
  rw [hrew_all]
  have hbkz_ge_one : 1 ≤ bkzConst := by
    rw [bkzConst_def]
    linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    (∫ x, |∑ l ∈ Finset.range (K + 1), G_arr l x| ^ q ∂μPi) ^ (1 / q)
      ≤ ∑ l ∈ Finset.range (K + 1), (∫ x, |G_arr l x| ^ q ∂μPi) ^ (1 / q) := htri_all
    _ = (∫ x, |∑ i : Fin N, h 0 i x| ^ q ∂μPi) ^ (1 / q) +
          ∑ l ∈ Finset.range K,
            (∫ x, |∑ i : Fin N, (h (l + 1) i x - h l i x)| ^ q ∂μPi) ^ (1 / q) := by
        rw [Finset.sum_range_succ' _ K, add_comm]
        simp [G_arr]
    _ ≤ Real.sqrt (q * (N : ℝ)) * U + ∑ _ ∈ Finset.range K, (bkzConst * q * (N : ℝ) * γ) :=
        add_le_add hbase (Finset.sum_le_sum hlevel)
    _ = Real.sqrt (q * (N : ℝ)) * U + bkzConst * q * (N : ℝ) * γ * (K : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ bkzConst * (Real.sqrt (q * (N : ℝ)) * U) +
          bkzConst * (q * (N : ℝ) * γ * ((K : ℝ) + 1)) := by
        refine add_le_add (le_mul_of_one_le_left (by positivity) hbkz_ge_one) ?_
        rw [show bkzConst * (q * (N : ℝ) * γ * ((K : ℝ) + 1)) =
            bkzConst * q * (N : ℝ) * γ * ((K : ℝ) + 1) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = bkzConst * (Real.sqrt (q * (N : ℝ)) * U + q * (N : ℝ) * γ * ((K : ℝ) + 1)) := by
        ring

/-- `eLpNorm` form of the Bousquet–Klochkov–Zhivotovskiy (2020) $L^q$ ($q \ge 2$) concentration
inequality. -/
theorem eLpNorm_sum_le_of_coord_mean_zero_bounded_diff {N : ℕ} (hN : 1 ≤ N)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {g : Fin N → (Fin N → α) → ℝ} (hg : ∀ i, Measurable (g i)) {U γ : ℝ} (hU : 0 ≤ U)
    (hγ : 0 ≤ γ) (hbdd : ∀ i x, |g i x| ≤ U)
    (hmean : ∀ i x, ∫ y, g i (Function.update x i y) ∂μ = 0)
    (hdiff : ∀ i j x y, i ≠ j → |g i x - g i (Function.update x j y)| ≤ γ)
    {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun x ↦ ∑ i : Fin N, g i x) (ENNReal.ofReal q) (Measure.pi fun _ : Fin N ↦ μ) ≤
      ENNReal.ofReal (bkzConst * (Real.sqrt (q * (N : ℝ)) * U +
        q * (N : ℝ) * γ * ((Nat.clog 2 N : ℝ) + 1))) := by
  let μPi : Measure (Fin N → α) := Measure.pi (fun _ : Fin N ↦ μ)
  have hS_meas : Measurable (fun x ↦ ∑ i : Fin N, g i x) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hg i
  have hS_mem : MemLp (fun x ↦ ∑ i : Fin N, g i x) (ENNReal.ofReal q) μPi :=
    MemLp.of_bound hS_meas.aestronglyMeasurable ((N : ℝ) * U) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      calc
        |∑ i : Fin N, g i x| ≤ ∑ i : Fin N, |g i x| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, U := Finset.sum_le_sum fun i _ ↦ hbdd i x
        _ = (N : ℝ) * U := by simp)
  have hq1 : 1 ≤ q := by linarith
  have hle := rpow_integral_abs_sum_le_of_coord_mean_zero_bounded_diff hN μ hg hU hγ hbdd
    hmean hdiff hq
  rw [rpow_integral_abs_rpow_eq_toReal_eLpNorm μPi hq1 hS_mem] at hle
  rw [← ENNReal.ofReal_toReal hS_mem.eLpNorm_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal hle

/-- Markov $q$-moment tail corollary of the Bousquet–Klochkov–Zhivotovskiy inequality: for `q ≥ 2`
and `t > 0`,
`(Measure.pi fun _ : Fin N ↦ μ).real {x | t ≤ |∑ i : Fin N, g i x|} ≤
  ((bkzConst * (√(q * N) * U + q * N * γ * (Nat.clog 2 N + 1))) / t) ^ q`. -/
theorem measureReal_abs_sum_ge_le_of_coord_mean_zero_bounded_diff {N : ℕ} (hN : 1 ≤ N)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {g : Fin N → (Fin N → α) → ℝ} (hg : ∀ i, Measurable (g i)) {U γ : ℝ} (hU : 0 ≤ U)
    (hγ : 0 ≤ γ) (hbdd : ∀ i x, |g i x| ≤ U)
    (hmean : ∀ i x, ∫ y, g i (Function.update x i y) ∂μ = 0)
    (hdiff : ∀ i j x y, i ≠ j → |g i x - g i (Function.update x j y)| ≤ γ)
    {q t : ℝ} (hq : 2 ≤ q) (ht : 0 < t) :
    (Measure.pi fun _ : Fin N ↦ μ).real {x | t ≤ |∑ i : Fin N, g i x|} ≤
      ((bkzConst * (Real.sqrt (q * (N : ℝ)) * U +
        q * (N : ℝ) * γ * ((Nat.clog 2 N : ℝ) + 1))) / t) ^ q := by
  let μPi : Measure (Fin N → α) := Measure.pi (fun _ : Fin N ↦ μ)
  have hq0 : 0 < q := by linarith
  let B : ℝ := bkzConst * (Real.sqrt (q * (N : ℝ)) * U +
    q * (N : ℝ) * γ * ((Nat.clog 2 N : ℝ) + 1))
  have hB : 0 ≤ B := by
    have := bkzConst_pos
    positivity
  have hmom := rpow_integral_abs_sum_le_of_coord_mean_zero_bounded_diff hN μ hg hU hγ hbdd
    hmean hdiff hq
  have hmom_q : ∫ x, |∑ i : Fin N, g i x| ^ q ∂μPi ≤ B ^ q := by
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q) _)
      hmom hq0.le
    rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q),
      one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow
  have hS_meas : Measurable (fun x ↦ ∑ i : Fin N, g i x) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hg i
  have hS_int : Integrable (fun x ↦ |∑ i : Fin N, g i x| ^ q) μPi :=
    integrable_of_abs_le μPi (M := ((N : ℝ) * U) ^ q)
      ((continuous_abs.measurable.comp hS_meas).pow_const q) fun x ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq0.le
      calc
        |∑ i : Fin N, g i x| ≤ ∑ i : Fin N, |g i x| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, U := Finset.sum_le_sum fun i _ ↦ hbdd i x
        _ = (N : ℝ) * U := by simp
  have hset : {x : Fin N → α | t ≤ |∑ i : Fin N, g i x|} ⊆
      {x : Fin N → α | t ^ q ≤ |∑ i : Fin N, g i x| ^ q} := fun x hx ↦
    Real.rpow_le_rpow ht.le hx hq0.le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μPi fun x ↦ Real.rpow_nonneg (abs_nonneg _) q) hS_int (t ^ q)
  have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht q
  calc
    μPi.real {x | t ≤ |∑ i : Fin N, g i x|}
      ≤ μPi.real {x | t ^ q ≤ |∑ i : Fin N, g i x| ^ q} := measureReal_mono hset
    _ ≤ (∫ x, |∑ i : Fin N, g i x| ^ q ∂μPi) / t ^ q := (le_div_iff₀' htq).mpr hmarkov
    _ ≤ B ^ q / t ^ q := div_le_div_of_nonneg_right hmom_q htq.le
    _ = (B / t) ^ q := (Real.div_rpow hB ht.le q).symm

end BousquetKlochkovZhivotovskiy

/-! ### 3. Non-Vacuity Witness -/

section Witnesses

private noncomputable def fairBoolMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance instIsProbabilityMeasureFairBoolMeasure :
    IsProbabilityMeasure fairBoolMeasure :=
  inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false _))

private lemma integral_fairBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairBoolMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [fairBoolMeasure, integral_bernoulliMeasure]
  norm_num

/-- Non-vacuity witness on `Fin 2 → Bool` with `fairBoolMeasure`: the weakly coupled
coordinate-mean-zero observables `g 0 x = sgn(x 0) * (1 + (1 / 2) * sgn(x 1))` and
`g 1 x = sgn(x 1) * (1 + (1 / 2) * sgn(x 0))` (where `sgn true = 1, sgn false = -1`) satisfy all
hypotheses of `rpow_integral_abs_sum_le_of_coord_mean_zero_bounded_diff` with `U = 3 / 2` and
`γ = 1` and admit distinct values on `Fin 2 → Bool`. -/
theorem exists_nontrivial_bkz_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (g : Fin 2 → (Fin 2 → Bool) → ℝ),
      (∀ i, Measurable (g i)) ∧
      (∀ i x, |g i x| ≤ 3 / 2) ∧
      (∀ i x, ∫ y, g i (Function.update x i y) ∂μ = 0) ∧
      (∀ i j x y, i ≠ j → |g i x - g i (Function.update x j y)| ≤ 1) ∧
      (∃ x x', ∑ i : Fin 2, g i x ≠ ∑ i : Fin 2, g i x') ∧
      (∫ x, |∑ i : Fin 2, g i x| ^ (2 : ℝ) ∂Measure.pi (fun _ : Fin 2 ↦ μ)) ^ (1 / (2 : ℝ)) ≤
        bkzConst * (Real.sqrt ((2 : ℝ) * (2 : ℕ)) * (3 / 2) +
          (2 : ℝ) * (2 : ℕ) * 1 * ((Nat.clog 2 2 : ℝ) + 1)) := by
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let g : Fin 2 → (Fin 2 → Bool) → ℝ := fun i x ↦
    if i = 0 then sgn (x 0) * (1 + (1 / 2 : ℝ) * sgn (x 1))
    else sgn (x 1) * (1 + (1 / 2 : ℝ) * sgn (x 0))
  have hg : ∀ i, Measurable (g i) := fun _ ↦ measurable_of_finite _
  have hbdd : ∀ i x, |g i x| ≤ 3 / 2 := fun i x ↦ by
    fin_cases i <;> cases h0 : x 0 <;> cases h1 : x 1 <;> norm_num [g, sgn, h0, h1]
  have hmean : ∀ i x, ∫ y, g i (Function.update x i y) ∂fairBoolMeasure = 0 := fun i x ↦ by
    fin_cases i
    · rw [integral_fairBoolMeasure]
      cases h1 : x 1 <;> norm_num [g, sgn, h1]
    · rw [integral_fairBoolMeasure]
      cases h0 : x 0 <;> norm_num [g, sgn, h0]
  have hdiff : ∀ i j x y, i ≠ j → |g i x - g i (Function.update x j y)| ≤ 1 := fun i j x y hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · cases h0 : x 0 <;> cases h1 : x 1 <;> cases hy : y <;>
        norm_num [g, sgn, h0, h1, hy]
    · cases h0 : x 0 <;> cases h1 : x 1 <;> cases hy : y <;>
        norm_num [g, sgn, h0, h1, hy]
    · exact absurd rfl hij
  have hne : ∃ x x' : Fin 2 → Bool, ∑ i : Fin 2, g i x ≠ ∑ i : Fin 2, g i x' := by
    refine ⟨fun _ ↦ true, fun _ ↦ false, ?_⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [g, sgn]
  exact ⟨fairBoolMeasure, inferInstance, g, hg, hbdd, hmean, hdiff, hne,
    rpow_integral_abs_sum_le_of_coord_mean_zero_bounded_diff (N := 2) (by norm_num)
      fairBoolMeasure hg (by norm_num) (by norm_num) hbdd hmean hdiff le_rfl⟩

end Witnesses

end ProbabilityTheory
