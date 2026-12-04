module

public import PaperLib.Probability.Concentration.WeaklyCorrelatedSums

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Feldman–Vondrák Uniform-Stability Generalization Bounds

This module builds on `PaperLib.Probability.Concentration.WeaklyCorrelatedSums` (the
Bousquet–Klochkov–Zhivotovskiy $L^q$ inequality) to formalize the Feldman–Vondrák (2019)
high-probability generalization bounds for uniformly stable learning algorithms and observables on
finite i.i.d. product probability spaces `Measure.pi (fun _ : Fin N ↦ μ)`:

1. **`fvConst`**: universal constant `2 * (Real.exp 1 * bkzConst * 96 + 2)`.
2. **`feldman_vondrak_uniform_stability`**: for every `N ≥ 1`, jointly measurable `A` with
   `0 ≤ A x z ≤ U` (`0 < U`) and uniform stability `|A x z - A (Function.update x j y) z| ≤ γ`,
   and every confidence level `β ∈ Set.Ioo 0 1`,
   `(Measure.pi fun _ : Fin N ↦ μ).real {x | fvConst * (γ * Real.log N * Real.log (2 * N / β) +
     U * Real.sqrt (Real.log (2 / β) / N)) ≤ |∫ z, A x z ∂μ - N⁻¹ * ∑ j, A x (x j)|} ≤ β`.
3. **`feldman_vondrak_uniform_stability_half`**: specialization to `β ∈ Set.Ioc 0 (1 / 2]` with
   `Real.log (N / β)` and `Real.log (1 / β)`.
4. **Non-vacuity and sharpness witnesses**: a nontrivial `Fin 2 → Bool` witness (`U = 1, γ = 1/4`)
   and a `Fin 3 → Bool` counterexample at `γ = 0` showing that `Real.log (2 / β)` cannot be
   replaced by `Real.log (1 / β)` near `β = 1` for any universal constant `c > 0`.

## Main declarations

* `ProbabilityTheory.fvConst`, `ProbabilityTheory.fvConst_def`, `ProbabilityTheory.fvConst_pos`
* `ProbabilityTheory.feldman_vondrak_uniform_stability`
* `ProbabilityTheory.feldman_vondrak_uniform_stability_half`
* `ProbabilityTheory.exists_nontrivial_feldman_vondrak_witness`
* `ProbabilityTheory.exists_uniform_stability_log_one_div_beta_counterexample_near_one`
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Set Real
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Feldman–Vondrák Uniform-Stability Generalization Bounds -/

section FeldmanVondrak

/-- Universal constant in the Feldman–Vondrák uniform-stability generalization bound. -/
def fvConst : ℝ := 2 * (Real.exp 1 * bkzConst * 96 + 2)

/-- Definitional expansion of `ProbabilityTheory.fvConst`. -/
theorem fvConst_def : fvConst = 2 * (Real.exp 1 * bkzConst * 96 + 2) := rfl

/-- Positivity of `ProbabilityTheory.fvConst`. -/
theorem fvConst_pos : 0 < fvConst := by
  rw [fvConst_def]
  have := bkzConst_pos
  positivity

private lemma integrable_of_abs_le_fv {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {f : Ω → ℝ} {M : ℝ} (hf : Measurable f) (hfM : ∀ ω, |f ω| ≤ M) :
    Integrable f ν :=
  (integrable_const M).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hfM ω)

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma clog_add_one_le_six_log {N : ℕ} (hN : 2 ≤ N) :
    (Nat.clog 2 N : ℝ) + 1 ≤ 6 * Real.log N := by
  let K : ℕ := Nat.clog 2 N
  have hK : 1 ≤ K := Nat.clog_pos (by norm_num) hN
  have hpow : 2 ^ (K - 1) < N := Nat.pow_pred_clog_lt_self 2 hN
  have hpow_r : ((2 : ℝ) ^ (K - 1 : ℕ)) < N := by exact_mod_cast hpow
  have hlog_pow : ((K - 1 : ℕ) : ℝ) * Real.log 2 < Real.log N := by
    have := Real.log_lt_log (by positivity) hpow_r
    rwa [Real.log_pow] at this
  have hK1 : ((K : ℝ) - 1) * (1 / 2) ≤ ((K - 1 : ℕ) : ℝ) * Real.log 2 := by
    have hK_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub hK, Nat.cast_one]
    rw [hK_cast]
    exact mul_le_mul_of_nonneg_left log_two_gt_half.le (by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith)
  have hlogN : (1 / 2 : ℝ) < Real.log N :=
    lt_of_lt_of_le log_two_gt_half (Real.log_le_log zero_lt_two (by exact_mod_cast hN))
  linarith

private lemma feldman_vondrak_core {N : ℕ} (hN : 1 ≤ N) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {A : (Fin N → α) → α → ℝ}
    (hA : Measurable (Function.uncurry A)) {U γ : ℝ} (hU : 0 < U) (hγ : 0 ≤ γ)
    (hbdd : ∀ x z, 0 ≤ A x z ∧ A x z ≤ U)
    (hstab : ∀ x j y z, |A x z - A (Function.update x j y) z| ≤ γ)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin N ↦ μ).real
        {x | (fvConst / 2) * (γ * Real.log N * Real.log (2 * (N : ℝ) / β) +
            U * Real.sqrt (Real.log (2 / β) / (N : ℝ))) ≤
          |∫ z, A x z ∂μ - (N : ℝ)⁻¹ * ∑ j : Fin N, A x (x j)|} ≤
      β := by
  have hβ0 : 0 < β := hβ.1
  have hβ1 : β < 1 := hβ.2
  have h2β : 2 < 2 / β := (lt_div_iff₀ hβ0).mpr (by linarith)
  have hlog2β : 1 / 2 < Real.log (2 / β) :=
    log_two_gt_half.trans (Real.log_lt_log two_pos h2β)
  have hc_core : fvConst / 2 = Real.exp 1 * bkzConst * 96 + 2 := by
    rw [fvConst_def]
    ring
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have hbound : ∀ x : Fin 1 → α,
        |∫ z, A x z ∂μ - ((1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin 1, A x (x j)| ≤ U := fun x ↦ by
      have hint1 : 0 ≤ ∫ z, A x z ∂μ := integral_nonneg fun z ↦ (hbdd x z).1
      have hint2 : ∫ z, A x z ∂μ ≤ U := by
        have hAz_int : Integrable (fun z ↦ A x z) μ :=
          integrable_of_abs_le_fv μ (hA.comp (measurable_const.prodMk measurable_id))
            fun z ↦ by rw [abs_of_nonneg (hbdd x z).1]; exact (hbdd x z).2
        calc
          ∫ z, A x z ∂μ ≤ ∫ _ : α, U ∂μ :=
            integral_mono hAz_int (integrable_const U) fun z ↦ (hbdd x z).2
          _ = U := by simp
      have h0 := hbdd x (x 0)
      simp only [Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hthr : U < (fvConst / 2) * (γ * Real.log ((1 : ℕ) : ℝ) *
        Real.log (2 * ((1 : ℕ) : ℝ) / β) +
        U * Real.sqrt (Real.log (2 / β) / ((1 : ℕ) : ℝ))) := by
      simp only [Nat.cast_one, Real.log_one, mul_zero, zero_mul, zero_add, div_one]
      have hsqrt_gt : 1 / 2 < Real.sqrt (Real.log (2 / β)) := by
        rw [Real.lt_sqrt (by positivity)]
        linarith
      have hge2 : 2 ≤ fvConst / 2 := by
        rw [hc_core]
        have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        have hbkz : 0 < bkzConst := bkzConst_pos
        nlinarith
      have h1 : 1 < (fvConst / 2) * Real.sqrt (Real.log (2 / β)) := by
        have hpos_s : 0 < Real.sqrt (Real.log (2 / β)) := by linarith
        nlinarith
      calc
        U = U * 1 := (mul_one U).symm
        _ < U * ((fvConst / 2) * Real.sqrt (Real.log (2 / β))) :=
            mul_lt_mul_of_pos_left h1 hU
        _ = (fvConst / 2) * (U * Real.sqrt (Real.log (2 / β))) := by ring
    have hempty : {x : Fin 1 → α |
        (fvConst / 2) * (γ * Real.log ((1 : ℕ) : ℝ) * Real.log (2 * ((1 : ℕ) : ℝ) / β) +
          U * Real.sqrt (Real.log (2 / β) / ((1 : ℕ) : ℝ))) ≤
        |∫ z, A x z ∂μ - ((1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin 1, A x (x j)|} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact (hbound x).trans_lt hthr
    rw [hempty, measureReal_empty]
    exact hβ0.le
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let h_fn : Fin N → (Fin N → α) → ℝ := fun i x ↦ ∫ z, A x z ∂μ - A x (x i)
    have hAz_meas : ∀ x, Measurable (fun z ↦ A x z) := fun x ↦
      hA.comp (measurable_const.prodMk measurable_id)
    have hA_int : ∀ x, Integrable (fun z ↦ A x z) μ := fun x ↦
      integrable_of_abs_le_fv μ (hAz_meas x)
        fun z ↦ by rw [abs_of_nonneg (hbdd x z).1]; exact (hbdd x z).2
    have hInt_meas : Measurable (fun x : Fin N → α ↦ ∫ z, A x z ∂μ) :=
      hA.stronglyMeasurable.integral_prod_right.measurable
    have hEval_meas : ∀ i : Fin N, Measurable (fun x : Fin N → α ↦ A x (x i)) := fun i ↦
      hA.comp (measurable_id.prodMk (measurable_pi_apply i))
    have hh_meas : ∀ i, Measurable (h_fn i) := fun i ↦ hInt_meas.sub (hEval_meas i)
    have hh_bdd : ∀ i x, |h_fn i x| ≤ U := fun i x ↦ by
      have hint1 : 0 ≤ ∫ z, A x z ∂μ := integral_nonneg fun z ↦ (hbdd x z).1
      have hint2 : ∫ z, A x z ∂μ ≤ U :=
        (integral_mono (hA_int x) (integrable_const U) fun z ↦ (hbdd x z).2).trans_eq (by simp)
      have hxi := hbdd x (x i)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    let r : Fin N → (Fin N → α) → ℝ := fun i x ↦
      ∫ y, h_fn i (Function.update x i y) ∂μ
    let g : Fin N → (Fin N → α) → ℝ := fun i x ↦ h_fn i x - r i x
    have hr_meas : ∀ i, Measurable (r i) := fun i ↦ by
      have hm : Measurable (Function.uncurry fun x y ↦ h_fn i (Function.update x i y)) := by
        refine (hh_meas i).comp (measurable_pi_iff.mpr fun j ↦ ?_)
        by_cases hj : j = i
        · subst hj
          simpa using measurable_snd
        · simpa [Function.update_of_ne hj, Function.comp_def] using
            (measurable_pi_apply j).comp measurable_fst
      exact hm.stronglyMeasurable.integral_prod_right.measurable
    have hg_meas : ∀ i, Measurable (g i) := fun i ↦ (hh_meas i).sub (hr_meas i)
    have hh_upd_int : ∀ i x, Integrable (fun y ↦ h_fn i (Function.update x i y)) μ := fun i x ↦
      integrable_of_abs_le_fv μ ((hh_meas i).comp (measurable_update x)) (fun _ ↦ hh_bdd i _)
    have hg_bdd : ∀ i x, |g i x| ≤ 2 * U := fun i x ↦ by
      have hr_le : |r i x| ≤ U := by
        calc
          |r i x| ≤ ∫ y, |h_fn i (Function.update x i y)| ∂μ := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun y ↦ h_fn i (Function.update x i y))
          _ ≤ ∫ _ : α, U ∂μ :=
              integral_mono (hh_upd_int i x).abs (integrable_const U) fun y ↦ hh_bdd i _
          _ = U := by simp
      linarith [abs_sub (h_fn i x) (r i x), hh_bdd i x]
    have hg_mean : ∀ i x, ∫ y, g i (Function.update x i y) ∂μ = 0 := fun i x ↦ by
      have hr_upd : ∀ y, r i (Function.update x i y) = r i x := fun y ↦ by
        simp [r, Function.update_idem]
      simp_rw [g, hr_upd]
      rw [integral_sub (hh_upd_int i x) (integrable_const _), integral_const,
        probReal_univ, one_smul]
      exact sub_self _
    have hh_diff : ∀ i j x w, i ≠ j →
        |h_fn i x - h_fn i (Function.update x j w)| ≤ 2 * γ := fun i j x w hij ↦ by
      have h1 : |∫ z, A x z ∂μ - ∫ z, A (Function.update x j w) z ∂μ| ≤ γ := by
        rw [← integral_sub (hA_int x) (hA_int _)]
        calc
          |∫ z, (A x z - A (Function.update x j w) z) ∂μ|
            ≤ ∫ z, |A x z - A (Function.update x j w) z| ∂μ := by
                simpa only [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (fun z ↦ A x z - A (Function.update x j w) z)
          _ ≤ ∫ _ : α, γ ∂μ :=
                integral_mono ((hA_int x).sub (hA_int _)).abs (integrable_const γ)
                  fun z ↦ hstab x j w z
          _ = γ := by simp
      have h2 : |A x (x i) - A (Function.update x j w) ((Function.update x j w) i)| ≤ γ := by
        rw [Function.update_of_ne hij]
        exact hstab x j w (x i)
      calc
        |h_fn i x - h_fn i (Function.update x j w)|
          = |(∫ z, A x z ∂μ - ∫ z, A (Function.update x j w) z ∂μ) -
              (A x (x i) - A (Function.update x j w) ((Function.update x j w) i))| := by
              congr 1
              dsimp only [h_fn]
              ring
        _ ≤ |∫ z, A x z ∂μ - ∫ z, A (Function.update x j w) z ∂μ| +
              |A x (x i) - A (Function.update x j w) ((Function.update x j w) i)| := abs_sub _ _
        _ ≤ γ + γ := add_le_add h1 h2
        _ = 2 * γ := by ring
    have hg_diff : ∀ i j x w, i ≠ j →
        |g i x - g i (Function.update x j w)| ≤ 4 * γ := fun i j x w hij ↦ by
      have hr_diff : |r i x - r i (Function.update x j w)| ≤ 2 * γ := by
        dsimp only [r]
        rw [← integral_sub (hh_upd_int i x) (hh_upd_int i (Function.update x j w))]
        calc
          |∫ y, (h_fn i (Function.update x i y) -
              h_fn i (Function.update (Function.update x j w) i y)) ∂μ|
            ≤ ∫ y, |h_fn i (Function.update x i y) -
                h_fn i (Function.update (Function.update x j w) i y)| ∂μ :=
              (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
          _ ≤ ∫ _ : α, (2 * γ) ∂μ := by
                refine integral_mono ((hh_upd_int i x).sub
                  (hh_upd_int i (Function.update x j w))).abs (integrable_const _) fun y ↦ ?_
                rw [Function.update_comm hij.symm]
                exact hh_diff i j (Function.update x i y) w hij
          _ = 2 * γ := by simp
      calc
        |g i x - g i (Function.update x j w)|
          = |(h_fn i x - h_fn i (Function.update x j w)) -
              (r i x - r i (Function.update x j w))| := by
              congr 1
              dsimp only [g]
              ring
        _ ≤ |h_fn i x - h_fn i (Function.update x j w)| +
              |r i x - r i (Function.update x j w)| := abs_sub _ _
        _ ≤ 2 * γ + 2 * γ := add_le_add (hh_diff i j x w hij) hr_diff
        _ = 4 * γ := by ring
    -- Deterministic remainder bound |r i x| ≤ γ
    have hr_stab : ∀ i x, |r i x| ≤ γ := fun i x ↦ by
      have hprod_meas : Measurable (Function.uncurry fun y z ↦ A (Function.update x i y) z) := by
        have hupd : Measurable (fun p : α × α ↦ (Function.update x i p.1, p.2)) := by
          refine Measurable.prodMk ?_ measurable_snd
          refine measurable_pi_iff.mpr fun j ↦ ?_
          by_cases hj : j = i
          · subst hj
            simpa using measurable_fst
          · simp [Function.update_of_ne hj]
        exact hA.comp hupd
      have hprod_int : Integrable (Function.uncurry fun y z ↦ A (Function.update x i y) z)
          (μ.prod μ) :=
        integrable_of_abs_le_fv (μ.prod μ) hprod_meas fun p ↦ by
          dsimp only [Function.uncurry]
          rw [abs_of_nonneg (hbdd _ _).1]
          exact (hbdd _ _).2
      have hswap : ∫ y, (∫ z, A (Function.update x i y) z ∂μ) ∂μ =
          ∫ y, (∫ z, A (Function.update x i z) y ∂μ) ∂μ :=
        integral_integral_swap hprod_int
      have hleft : Integrable (fun y ↦ ∫ z, A (Function.update x i z) y ∂μ) μ :=
        hprod_int.integral_prod_right
      have hright : Integrable (fun y ↦ ∫ z, A (Function.update x i y) z ∂μ) μ :=
        hprod_int.integral_prod_left
      have hdiag_int : Integrable (fun y ↦ A (Function.update x i y) y) μ :=
        integrable_of_abs_le_fv μ (hprod_meas.comp (measurable_id.prodMk measurable_id))
          fun y ↦ by rw [abs_of_nonneg (hbdd _ _).1]; exact (hbdd _ _).2
      have hdiff_int : Integrable
          (fun y ↦ ∫ z, A (Function.update x i z) y ∂μ - A (Function.update x i y) y) μ :=
        hleft.sub hdiag_int
      have hinner : ∀ y, |∫ z, A (Function.update x i z) y ∂μ - A (Function.update x i y) y| ≤ γ :=
        fun y ↦ by
          have hz_int : Integrable (fun z ↦ A (Function.update x i z) y) μ :=
            integrable_of_abs_le_fv μ (hprod_meas.comp (measurable_id.prodMk measurable_const))
              fun z ↦ by rw [abs_of_nonneg (hbdd _ _).1]; exact (hbdd _ _).2
          rw [show ∫ z, A (Function.update x i z) y ∂μ - A (Function.update x i y) y =
              ∫ z, (A (Function.update x i z) y - A (Function.update x i y) y) ∂μ by
            rw [integral_sub hz_int (integrable_const _), integral_const, probReal_univ, one_smul]]
          calc
            |∫ z, (A (Function.update x i z) y - A (Function.update x i y) y) ∂μ|
              ≤ ∫ z, |A (Function.update x i z) y - A (Function.update x i y) y| ∂μ :=
                  (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
            _ ≤ ∫ _ : α, γ ∂μ := by
                  refine integral_mono (hz_int.sub (integrable_const _)).abs (integrable_const γ)
                    fun z ↦ ?_
                  rw [show Function.update x i y = Function.update (Function.update x i z) i y by
                    simp [Function.update_idem]]
                  exact hstab (Function.update x i z) i y y
            _ = γ := by simp
      calc
        |r i x| = |∫ y, (∫ z, A (Function.update x i y) z ∂μ - A (Function.update x i y) y) ∂μ| :=
            by simp only [r, h_fn, Function.update_self]
        _ = |(∫ y, (∫ z, A (Function.update x i y) z ∂μ) ∂μ) -
              ∫ y, A (Function.update x i y) y ∂μ| := by
            rw [integral_sub hright hdiag_int]
        _ = |(∫ y, (∫ z, A (Function.update x i z) y ∂μ) ∂μ) -
              ∫ y, A (Function.update x i y) y ∂μ| := by rw [hswap]
        _ = |∫ y, (∫ z, A (Function.update x i z) y ∂μ - A (Function.update x i y) y) ∂μ| := by
            rw [integral_sub hleft hdiag_int]
        _ ≤ ∫ y, |∫ z, A (Function.update x i z) y ∂μ - A (Function.update x i y) y| ∂μ :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ _ : α, γ ∂μ := integral_mono hdiff_int.abs (integrable_const γ) hinner
        _ = γ := by simp
    -- Split empirical gap into BKZ sum + deterministic remainder
    let q : ℝ := max 2 (Real.log (2 / β))
    have hq2 : 2 ≤ q := le_max_left _ _
    have hq_le : q ≤ 4 * Real.log (2 / β) := max_le (by linarith) (by linarith)
    let L : ℝ := bkzConst * (Real.sqrt (q * (N : ℝ)) * (2 * U) +
      q * (N : ℝ) * (4 * γ) * ((Nat.clog 2 N : ℝ) + 1))
    let thr : ℝ := Real.exp 1 * (L / (N : ℝ)) + γ
    have hlogN : 1 / 2 < Real.log (N : ℝ) :=
      log_two_gt_half.trans_le (Real.log_le_log two_pos (by exact_mod_cast hN2))
    have hlog2Nβ : Real.log (2 / β) ≤ Real.log (2 * (N : ℝ) / β) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff_of_pos_right hβ0]
      nlinarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
    have hlog2Nβ_ge1 : 1 < Real.log (2 * (N : ℝ) / β) := by
      have h4 : 4 < 2 * (N : ℝ) / β := by
        have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        rw [lt_div_iff₀ hβ0]
        nlinarith
      have hlog4 : 1 < Real.log 4 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
        linarith [log_two_gt_half]
      exact hlog4.trans (Real.log_lt_log (by norm_num) h4)
    have hthr_le : thr ≤ (fvConst / 2) * (γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β) +
        U * Real.sqrt (Real.log (2 / β) / (N : ℝ))) := by
      have hL_div : L / (N : ℝ) = bkzConst * (Real.sqrt (q / (N : ℝ)) * (2 * U) +
          q * (4 * γ) * ((Nat.clog 2 N : ℝ) + 1)) := by
        dsimp only [L]
        have hsqrt_div : Real.sqrt (q * (N : ℝ)) / (N : ℝ) = Real.sqrt (q / (N : ℝ)) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
          have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
            Real.mul_self_sqrt hN_pos.le
          have hne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
          field_simp [hN_pos.ne', hne]
          nlinarith [hsq]
        calc
          bkzConst * (Real.sqrt (q * (N : ℝ)) * (2 * U) +
              q * (N : ℝ) * (4 * γ) * ((Nat.clog 2 N : ℝ) + 1)) / (N : ℝ)
            = bkzConst * ((Real.sqrt (q * (N : ℝ)) / (N : ℝ)) * (2 * U) +
                q * (4 * γ) * ((Nat.clog 2 N : ℝ) + 1)) := by
              field_simp [hN_pos.ne']
          _ = _ := by rw [hsqrt_div]
      have hU_term : Real.sqrt (q / (N : ℝ)) * (2 * U) ≤
          4 * (U * Real.sqrt (Real.log (2 / β) / (N : ℝ))) := by
        have hsq : Real.sqrt (q / (N : ℝ)) ≤ 2 * Real.sqrt (Real.log (2 / β) / (N : ℝ)) := by
          rw [show (2 : ℝ) * Real.sqrt (Real.log (2 / β) / (N : ℝ)) =
              Real.sqrt (4 * Real.log (2 / β) / (N : ℝ)) by
            rw [mul_div_assoc, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq zero_le_two]]
          exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hq_le hN_pos.le)
        calc
          Real.sqrt (q / (N : ℝ)) * (2 * U)
            ≤ (2 * Real.sqrt (Real.log (2 / β) / (N : ℝ))) * (2 * U) :=
              mul_le_mul_of_nonneg_right hsq (by positivity)
          _ = 4 * (U * Real.sqrt (Real.log (2 / β) / (N : ℝ))) := by ring
      have hγ_term : q * (4 * γ) * ((Nat.clog 2 N : ℝ) + 1) ≤
          96 * (γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β)) := by
        have hq_big : q ≤ 4 * Real.log (2 * (N : ℝ) / β) := hq_le.trans (by linarith)
        have hclog := clog_add_one_le_six_log hN2
        calc
          q * (4 * γ) * ((Nat.clog 2 N : ℝ) + 1)
            ≤ (4 * Real.log (2 * (N : ℝ) / β)) * (4 * γ) * (6 * Real.log (N : ℝ)) := by
              gcongr
          _ = 96 * (γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β)) := by ring
      have hrem_le : γ ≤ 2 * (γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β)) := by
        have h12 : 1 ≤ 2 * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β) := by
          nlinarith
        nlinarith
      have h4_le : Real.exp 1 * bkzConst * 4 ≤ fvConst / 2 := by
        rw [hc_core]
        have hexp : 0 < Real.exp 1 := Real.exp_pos 1
        have hbkz : 0 < bkzConst := bkzConst_pos
        nlinarith
      have hcomb : Real.exp 1 * (L / (N : ℝ)) ≤ Real.exp 1 * bkzConst *
          (4 * (U * Real.sqrt (Real.log (2 / β) / (N : ℝ))) +
            96 * (γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β))) := by
        rw [hL_div, ← mul_assoc (Real.exp 1) bkzConst]
        have hexp : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
        have hbkz : 0 ≤ bkzConst := bkzConst_pos.le
        exact mul_le_mul_of_nonneg_left (add_le_add hU_term hγ_term) (mul_nonneg hexp hbkz)
      calc
        thr = Real.exp 1 * (L / (N : ℝ)) + γ := rfl
        _ ≤ Real.exp 1 * bkzConst * (4 * (U * Real.sqrt (Real.log (2 / β) / (N : ℝ))) +
              96 * (γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β))) +
              2 * (γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β)) :=
            add_le_add hcomb hrem_le
        _ = (Real.exp 1 * bkzConst * 4) * (U * Real.sqrt (Real.log (2 / β) / (N : ℝ))) +
              (Real.exp 1 * bkzConst * 96 + 2) *
                (γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β)) := by ring
        _ ≤ (fvConst / 2) * (U * Real.sqrt (Real.log (2 / β) / (N : ℝ))) +
              (fvConst / 2) * (γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β)) := by
            gcongr
            exact le_of_eq hc_core.symm
        _ = (fvConst / 2) * (γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β) +
              U * Real.sqrt (Real.log (2 / β) / (N : ℝ))) := by ring
    have hsplit_event :
        {x : Fin N → α |
          (fvConst / 2) * (γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β) +
            U * Real.sqrt (Real.log (2 / β) / (N : ℝ))) ≤
          |∫ z, A x z ∂μ - (N : ℝ)⁻¹ * ∑ j : Fin N, A x (x j)|} ⊆
        {x : Fin N → α | Real.exp 1 * L ≤ |∑ i : Fin N, g i x|} := by
      intro x hx
      rw [Set.mem_ofPred_eq] at hx ⊢
      have hsum_id : ∫ z, A x z ∂μ - (N : ℝ)⁻¹ * ∑ j : Fin N, A x (x j) =
          (N : ℝ)⁻¹ * ∑ i : Fin N, g i x + (N : ℝ)⁻¹ * ∑ i : Fin N, r i x := by
        have h_const : (N : ℝ)⁻¹ * ∑ _ : Fin N, (∫ z, A x z ∂μ) = ∫ z, A x z ∂μ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hN_pos.ne', one_mul]
        have h_hg : ∑ i : Fin N, h_fn i x = ∑ i : Fin N, g i x + ∑ i : Fin N, r i x := by
          simp_rw [g, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        calc
          ∫ z, A x z ∂μ - (N : ℝ)⁻¹ * ∑ j : Fin N, A x (x j)
            = (N : ℝ)⁻¹ * ∑ i : Fin N, h_fn i x := by
                simp_rw [h_fn, Finset.sum_sub_distrib, mul_sub, h_const]
          _ = (N : ℝ)⁻¹ * ∑ i : Fin N, g i x + (N : ℝ)⁻¹ * ∑ i : Fin N, r i x := by
                rw [h_hg, mul_add]
      have hr_sum_le : |(N : ℝ)⁻¹ * ∑ i : Fin N, r i x| ≤ γ := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
        calc
          (N : ℝ)⁻¹ * |∑ i : Fin N, r i x| ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |r i x| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, γ :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hr_stab i x) (by positivity)
          _ = γ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
      have htri_x : |∫ z, A x z ∂μ - (N : ℝ)⁻¹ * ∑ j : Fin N, A x (x j)| ≤
          (N : ℝ)⁻¹ * |∑ i : Fin N, g i x| + γ := by
        rw [hsum_id]
        calc
          |(N : ℝ)⁻¹ * ∑ i : Fin N, g i x + (N : ℝ)⁻¹ * ∑ i : Fin N, r i x|
            ≤ |(N : ℝ)⁻¹ * ∑ i : Fin N, g i x| + |(N : ℝ)⁻¹ * ∑ i : Fin N, r i x| :=
              abs_add_le _ _
          _ ≤ (N : ℝ)⁻¹ * |∑ i : Fin N, g i x| + γ := by
              rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
              linarith
      have hge_thr : (N : ℝ)⁻¹ * (Real.exp 1 * L) ≤ (N : ℝ)⁻¹ * |∑ i : Fin N, g i x| := by
        have h1 : Real.exp 1 * (L / (N : ℝ)) ≤ (N : ℝ)⁻¹ * |∑ i : Fin N, g i x| := by
          linarith [hthr_le]
        rw [show (N : ℝ)⁻¹ * (Real.exp 1 * L) = Real.exp 1 * (L / (N : ℝ)) by ring]
        exact h1
      exact le_of_mul_le_mul_left hge_thr (inv_pos.mpr hN_pos)
    have hL_pos : 0 < L := by
      have := bkzConst_pos
      have : 0 < Real.sqrt (q * (N : ℝ)) * (2 * U) := by positivity
      positivity
    have hmarkov := measureReal_abs_sum_ge_le_of_coord_mean_zero_bounded_diff hN μ hg_meas
      (by positivity : 0 ≤ 2 * U) (by positivity : 0 ≤ 4 * γ) hg_bdd hg_mean hg_diff hq2
      (t := Real.exp 1 * L) (by positivity)
    have hdiv : (L / (Real.exp 1 * L)) ^ q = Real.exp (-q) := by
      rw [show L / (Real.exp 1 * L) = Real.exp (-1) by
        rw [Real.exp_neg]
        field_simp [hL_pos.ne']]
      rw [← Real.exp_mul]
      congr 1
      ring
    have hexp_q : Real.exp (-q) ≤ β := by
      have hlog_le : Real.log (2 / β) ≤ q := le_max_right 2 (Real.log (2 / β))
      calc
        Real.exp (-q) ≤ Real.exp (-Real.log (2 / β)) := Real.exp_le_exp.mpr (neg_le_neg hlog_le)
        _ = β / 2 := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        _ ≤ β := by linarith
    exact (measureReal_mono hsplit_event).trans (hmarkov.trans (by
      change (L / (Real.exp 1 * L)) ^ q ≤ β
      rw [hdiv]
      exact hexp_q))

/-- **Feldman–Vondrák (2019) uniform-stability generalization bound** for all `β ∈ (0, 1)`:
if `N ≥ 1`, `A : (Fin N → α) → α → ℝ` is jointly measurable with `0 ≤ A x z ≤ U` (`0 < U`) and
uniform stability `|A x z - A (Function.update x j y) z| ≤ γ` (`0 ≤ γ`), then with probability
at least `1 - β` under `Measure.pi (fun _ : Fin N ↦ μ)`,
`|∫ z, A x z ∂μ - N⁻¹ * ∑ j, A x (x j)| <
  fvConst * (γ * Real.log N * Real.log (2 * N / β) + U * Real.sqrt (Real.log (2 / β) / N))`. -/
theorem feldman_vondrak_uniform_stability {N : ℕ} (hN : 1 ≤ N) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {A : (Fin N → α) → α → ℝ}
    (hA : Measurable (Function.uncurry A)) {U γ : ℝ} (hU : 0 < U) (hγ : 0 ≤ γ)
    (hbdd : ∀ x z, 0 ≤ A x z ∧ A x z ≤ U)
    (hstab : ∀ x j y z, |A x z - A (Function.update x j y) z| ≤ γ)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin N ↦ μ).real
        {x | fvConst * (γ * Real.log N * Real.log (2 * (N : ℝ) / β) +
            U * Real.sqrt (Real.log (2 / β) / (N : ℝ))) ≤
          |∫ z, A x z ∂μ - (N : ℝ)⁻¹ * ∑ j : Fin N, A x (x j)|} ≤
      β := by
  have hcore := feldman_vondrak_core hN μ hA hU hγ hbdd hstab hβ
  have hβ0 : 0 < β := hβ.1
  have hlog2β : 0 ≤ Real.log (2 / β) :=
    (Real.log_pos (by rw [one_lt_div hβ0]; linarith [hβ.2])).le
  have hlog2Nβ : 0 ≤ Real.log (2 * (N : ℝ) / β) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hβ0]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [hβ.2]
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hsub : {x : Fin N → α | fvConst * (γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β) +
        U * Real.sqrt (Real.log (2 / β) / (N : ℝ))) ≤
      |∫ z, A x z ∂μ - (N : ℝ)⁻¹ * ∑ j : Fin N, A x (x j)|} ⊆
      {x : Fin N → α | (fvConst / 2) * (γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β) +
        U * Real.sqrt (Real.log (2 / β) / (N : ℝ))) ≤
      |∫ z, A x z ∂μ - (N : ℝ)⁻¹ * ∑ j : Fin N, A x (x j)|} := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    have hnn : 0 ≤ γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β) +
        U * Real.sqrt (Real.log (2 / β) / (N : ℝ)) := by positivity
    have := fvConst_pos
    nlinarith
  exact (measureReal_mono hsub).trans hcore

/-- **Feldman–Vondrák (2019) uniform-stability generalization bound on `β ∈ (0, 1 / 2]`** with
`Real.log (N / β)` and `Real.log (1 / β)` in place of `Real.log (2 * N / β)` and `Real.log (2 / β)`.
-/
theorem feldman_vondrak_uniform_stability_half {N : ℕ} (hN : 1 ≤ N) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {A : (Fin N → α) → α → ℝ}
    (hA : Measurable (Function.uncurry A)) {U γ : ℝ} (hU : 0 < U) (hγ : 0 ≤ γ)
    (hbdd : ∀ x z, 0 ≤ A x z ∧ A x z ≤ U)
    (hstab : ∀ x j y z, |A x z - A (Function.update x j y) z| ≤ γ)
    {β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (Measure.pi fun _ : Fin N ↦ μ).real
        {x | fvConst * (γ * Real.log N * Real.log ((N : ℝ) / β) +
            U * Real.sqrt (Real.log (1 / β) / (N : ℝ))) ≤
          |∫ z, A x z ∂μ - (N : ℝ)⁻¹ * ∑ j : Fin N, A x (x j)|} ≤
      β := by
  have hβ_open : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ.1, lt_of_le_of_lt hβ.2 (by norm_num)⟩
  have hcore := feldman_vondrak_core hN μ hA hU hγ hbdd hstab hβ_open
  have hβ0 : 0 < β := hβ.1
  have h2_inv : 2 ≤ 1 / β := (le_div_iff₀ hβ0).mpr (by linarith [hβ.2])
  have hlog2β : Real.log (2 / β) ≤ 2 * Real.log (1 / β) := by
    have hle : 2 / β ≤ (1 / β) ^ 2 := by
      have : 2 * (1 / β) ≤ (1 / β) * (1 / β) :=
        mul_le_mul_of_nonneg_right h2_inv (by positivity)
      linarith [show 2 / β = 2 * (1 / β) by ring, show (1 / β) ^ 2 = (1 / β) * (1 / β) by ring]
    calc
      Real.log (2 / β) ≤ Real.log ((1 / β) ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (1 / β) := by rw [Real.log_pow]; norm_num
  have hsqrt_le : Real.sqrt (Real.log (2 / β) / (N : ℝ)) ≤
      2 * Real.sqrt (Real.log (1 / β) / (N : ℝ)) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    calc
      Real.sqrt (Real.log (2 / β) / (N : ℝ))
        ≤ Real.sqrt (2 * (Real.log (1 / β) / (N : ℝ))) :=
          Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right hlog2β hN_pos.le).trans_eq (by ring))
      _ = Real.sqrt 2 * Real.sqrt (Real.log (1 / β) / (N : ℝ)) := Real.sqrt_mul zero_le_two _
      _ ≤ 2 * Real.sqrt (Real.log (1 / β) / (N : ℝ)) := by
          gcongr
          rw [Real.sqrt_le_left zero_le_two]
          norm_num
  have hγ_le : γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β) ≤
      2 * (γ * Real.log (N : ℝ) * Real.log ((N : ℝ) / β)) := by
    rcases eq_or_lt_of_le hN with rfl | hN2
    · simp
    · have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      have hNβ : 2 ≤ (N : ℝ) / β := by
        rw [le_div_iff₀ hβ0]
        nlinarith [hβ.2]
      have hlogNβ : Real.log (2 * (N : ℝ) / β) ≤ 2 * Real.log ((N : ℝ) / β) := by
        have hle : 2 * (N : ℝ) / β ≤ ((N : ℝ) / β) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hNβ (by positivity : 0 ≤ (N : ℝ) / β)
          linarith [show 2 * (N : ℝ) / β = 2 * ((N : ℝ) / β) by ring,
            show ((N : ℝ) / β) ^ 2 = ((N : ℝ) / β) * ((N : ℝ) / β) by ring]
        calc
          Real.log (2 * (N : ℝ) / β) ≤ Real.log (((N : ℝ) / β) ^ 2) :=
            Real.log_le_log (by positivity) hle
          _ = 2 * Real.log ((N : ℝ) / β) := by rw [Real.log_pow]; norm_num
      have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hlogNβ (mul_nonneg hγ hlogN0)]
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hlogNβ_nn : 0 ≤ Real.log ((N : ℝ) / β) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hβ0]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [hβ.2]
  have hsub : {x : Fin N → α | fvConst * (γ * Real.log (N : ℝ) * Real.log ((N : ℝ) / β) +
        U * Real.sqrt (Real.log (1 / β) / (N : ℝ))) ≤
      |∫ z, A x z ∂μ - (N : ℝ)⁻¹ * ∑ j : Fin N, A x (x j)|} ⊆
      {x : Fin N → α | (fvConst / 2) * (γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β) +
        U * Real.sqrt (Real.log (2 / β) / (N : ℝ))) ≤
      |∫ z, A x z ∂μ - (N : ℝ)⁻¹ * ∑ j : Fin N, A x (x j)|} := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    have hfv : 0 < fvConst := fvConst_pos
    have hterm1 : γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β) ≤
        2 * (γ * Real.log (N : ℝ) * Real.log ((N : ℝ) / β)) := hγ_le
    have hterm2 : U * Real.sqrt (Real.log (2 / β) / (N : ℝ)) ≤
        2 * (U * Real.sqrt (Real.log (1 / β) / (N : ℝ))) := by
      nlinarith [mul_le_mul_of_nonneg_left hsqrt_le hU.le]
    have hbound : (fvConst / 2) * (γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β) +
          U * Real.sqrt (Real.log (2 / β) / (N : ℝ))) ≤
        fvConst * (γ * Real.log (N : ℝ) * Real.log ((N : ℝ) / β) +
          U * Real.sqrt (Real.log (1 / β) / (N : ℝ))) := by
      have hsum : γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β) +
            U * Real.sqrt (Real.log (2 / β) / (N : ℝ)) ≤
          2 * (γ * Real.log (N : ℝ) * Real.log ((N : ℝ) / β) +
            U * Real.sqrt (Real.log (1 / β) / (N : ℝ))) := by linarith
      calc
        (fvConst / 2) * (γ * Real.log (N : ℝ) * Real.log (2 * (N : ℝ) / β) +
              U * Real.sqrt (Real.log (2 / β) / (N : ℝ)))
          ≤ (fvConst / 2) * (2 * (γ * Real.log (N : ℝ) * Real.log ((N : ℝ) / β) +
              U * Real.sqrt (Real.log (1 / β) / (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left hsum (by linarith)
        _ = fvConst * (γ * Real.log (N : ℝ) * Real.log ((N : ℝ) / β) +
              U * Real.sqrt (Real.log (1 / β) / (N : ℝ))) := by ring
    exact hbound.trans hx
  exact (measureReal_mono hsub).trans hcore

end FeldmanVondrak

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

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

/-- Non-vacuity witness on `Fin 2 → Bool` with `fairBoolMeasure`: the symmetric majority-count
interaction `A x z = (1 / 2) * ind z + (1 / 4) * (ind (x 0) + ind (x 1))` satisfies all
hypotheses of `feldman_vondrak_uniform_stability` with `U = 1` and `γ = 1 / 4`, has non-constant
generalization error across `Fin 2 → Bool`, and obeys the `1 / 2`-confidence bound. -/
theorem exists_nontrivial_feldman_vondrak_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (A : (Fin 2 → Bool) → Bool → ℝ),
      Measurable (Function.uncurry A) ∧
      (∀ x z, 0 ≤ A x z ∧ A x z ≤ 1) ∧
      (∀ x j y z, |A x z - A (Function.update x j y) z| ≤ 1 / 4) ∧
      (∃ x x', |∫ z, A x z ∂μ - (2 : ℝ)⁻¹ * ∑ j : Fin 2, A x (x j)| ≠
        |∫ z, A x' z ∂μ - (2 : ℝ)⁻¹ * ∑ j : Fin 2, A x' (x' j)|) ∧
      (Measure.pi fun _ : Fin 2 ↦ μ).real
        {x | fvConst * ((1 / 4 : ℝ) * Real.log (2 : ℕ) * Real.log (2 * (2 : ℝ) / (1 / 2 : ℝ)) +
            1 * Real.sqrt (Real.log (2 / (1 / 2 : ℝ)) / (2 : ℝ))) ≤
          |∫ z, A x z ∂μ - (2 : ℝ)⁻¹ * ∑ j : Fin 2, A x (x j)|} ≤ 1 / 2 := by
  let ind : Bool → ℝ := fun b ↦ if b then 1 else 0
  let A : (Fin 2 → Bool) → Bool → ℝ := fun x z ↦
    (1 / 2 : ℝ) * ind z + (1 / 4 : ℝ) * (ind (x 0) + ind (x 1))
  have hA : Measurable (Function.uncurry A) := measurable_of_finite _
  have hbdd : ∀ x z, 0 ≤ A x z ∧ A x z ≤ 1 := fun x z ↦ by
    cases z <;> cases h0 : x 0 <;> cases h1 : x 1 <;>
      norm_num [A, ind, h0, h1]
  have hstab : ∀ x j y z, |A x z - A (Function.update x j y) z| ≤ 1 / 4 := fun x j y z ↦ by
    fin_cases j
    · cases h0 : x 0 <;> cases h1 : x 1 <;> cases hy : y <;>
        norm_num [A, ind, h0, h1, hy, Function.update_of_ne]
    · cases h0 : x 0 <;> cases h1 : x 1 <;> cases hy : y <;>
        norm_num [A, ind, h0, h1, hy, Function.update_of_ne]
  have hne : ∃ x x' : Fin 2 → Bool,
      |∫ z, A x z ∂fairBoolMeasure - (2 : ℝ)⁻¹ * ∑ j : Fin 2, A x (x j)| ≠
        |∫ z, A x' z ∂fairBoolMeasure - (2 : ℝ)⁻¹ * ∑ j : Fin 2, A x' (x' j)| := by
    let x : Fin 2 → Bool := fun _ ↦ true
    let x' : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
    refine ⟨x, x', ?_⟩
    have hx : |∫ z, A x z ∂fairBoolMeasure - (2 : ℝ)⁻¹ * ∑ j : Fin 2, A x (x j)| = 1 / 4 := by
      rw [integral_fairBoolMeasure, Fin.sum_univ_two]
      norm_num [x, A, ind]
    have hx' : |∫ z, A x' z ∂fairBoolMeasure - (2 : ℝ)⁻¹ * ∑ j : Fin 2, A x' (x' j)| = 0 := by
      rw [integral_fairBoolMeasure, Fin.sum_univ_two]
      norm_num [x', A, ind]
    rw [hx, hx']
    norm_num
  exact ⟨fairBoolMeasure, inferInstance, A, hA, hbdd, hstab, hne,
    feldman_vondrak_uniform_stability (N := 2) (by norm_num) fairBoolMeasure hA one_pos
      (by norm_num) hbdd hstab ⟨by norm_num, by norm_num⟩⟩

/-- Strict sharpness witness on `Fin 3 → Bool` at `γ = 0, U = 1`: replacing `Real.log (2 / β)`
by `Real.log (1 / β)` fails for every universal constant `c > 0` at some `β ∈ (0, 1)` near `1`.
-/
theorem exists_uniform_stability_log_one_div_beta_counterexample_near_one :
    ∀ c : ℝ, 0 < c → ∃ β ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (A : (Fin 3 → Bool) → Bool → ℝ),
        Measurable (Function.uncurry A) ∧
        (∀ x z, 0 ≤ A x z ∧ A x z ≤ 1) ∧
        (∀ x j y z, |A x z - A (Function.update x j y) z| ≤ 0) ∧
        β < (Measure.pi fun _ : Fin 3 ↦ μ).real
          {x | c * ((0 : ℝ) * Real.log (3 : ℕ) * Real.log ((3 : ℝ) / β) +
              1 * Real.sqrt (Real.log (1 / β) / (3 : ℝ))) ≤
            |∫ z, A x z ∂μ - (3 : ℝ)⁻¹ * ∑ j : Fin 3, A x (x j)|} := by
  intro c hc
  let d : ℝ := min (1 / 2) (1 / (12 * c ^ 2))
  have hd_pos : 0 < d := lt_min (by norm_num) (by positivity)
  let β : ℝ := Real.exp (-d)
  have hβ_pos : 0 < β := Real.exp_pos _
  have hβ_lt1 : β < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨β, ⟨hβ_pos, hβ_lt1⟩, fairBoolMeasure, inferInstance,
    fun _ z ↦ if z then 1 else 0, measurable_of_finite _, ?_, ?_, ?_⟩
  · intro _ z
    cases z <;> norm_num
  · intro _ _ _ _
    simp
  · have hlog : Real.log (1 / β) = d := by
      rw [show 1 / β = Real.exp d by dsimp only [β]; rw [one_div, ← Real.exp_neg, neg_neg],
        Real.log_exp]
    have hthr_le : c * ((0 : ℝ) * Real.log (3 : ℕ) * Real.log ((3 : ℝ) / β) +
        1 * Real.sqrt (Real.log (1 / β) / (3 : ℝ))) ≤ 1 / 6 := by
      simp only [zero_mul, zero_add, one_mul, hlog]
      have hd_le : d ≤ 1 / (12 * c ^ 2) := min_le_right _ _
      have hsq_le : c ^ 2 * (d / 3) ≤ (1 / 6) ^ 2 := by
        calc
          c ^ 2 * (d / 3) ≤ c ^ 2 * ((1 / (12 * c ^ 2)) / 3) := by gcongr
          _ = 1 / 36 := by field_simp [hc.ne']; norm_num
          _ = (1 / 6) ^ 2 := by norm_num
      have hsqrt_le : Real.sqrt (c ^ 2 * (d / 3)) ≤ 1 / 6 := by
        rw [Real.sqrt_le_left (by norm_num)]
        exact hsq_le
      rwa [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le] at hsqrt_le
    have hgap : ∀ x : Fin 3 → Bool,
        1 / 6 ≤ |∫ z, (if z then (1 : ℝ) else 0) ∂fairBoolMeasure -
          (3 : ℝ)⁻¹ * ∑ j : Fin 3, (if x j then (1 : ℝ) else 0)| := by
      intro x
      have hint : ∫ z, (if z then (1 : ℝ) else 0) ∂fairBoolMeasure = 1 / 2 := by
        rw [integral_fairBoolMeasure]
        norm_num
      rw [hint, Fin.sum_univ_three]
      cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> norm_num
    have huniv : {x : Fin 3 → Bool |
        c * ((0 : ℝ) * Real.log (3 : ℕ) * Real.log ((3 : ℝ) / β) +
          1 * Real.sqrt (Real.log (1 / β) / (3 : ℝ))) ≤
        |∫ z, (if z then (1 : ℝ) else 0) ∂fairBoolMeasure -
          (3 : ℝ)⁻¹ * ∑ j : Fin 3, (if x j then (1 : ℝ) else 0)|} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hthr_le.trans (hgap x)
    rw [huniv, probReal_univ]
    exact hβ_lt1

end Witnesses

end ProbabilityTheory
