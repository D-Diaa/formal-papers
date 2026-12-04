module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Martingale.Basic
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import PaperLib.Probability.CentralLimitTheorem.FractionalHeatSmoothing.CleanBound
import PaperLib.Probability.Martingale.BurkholderRosenthal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Truncation, Predictable Stopping, and Stage-1 Reduction for Haeusler's Bound

This module connects arbitrary unbounded martingale difference sequences carrying fractional
`(2 + 2 * δ)`-moments (`0 < δ`) to the clean unit-quadratic-variation regime bounded in
`PaperLib.Probability.CentralLimitTheorem.FractionalHeatSmoothing.CleanBound`, proving the
explicit quantitative bound `ProbabilityTheory.kolmogorovSmirnovDist_haeusler_martingale_le`.

## Main declarations

* `ProbabilityTheory.haeuslerUniversalConst`, `ProbabilityTheory.haeuslerUniversalConst_pos`:
  explicit universal constant $C_{\mathrm{Hae}}(\delta) > 0$.
* `ProbabilityTheory.kolmogorovSmirnovDist_haeusler_martingale_le`: explicit Haeusler martingale
  Berry–Esséen inequality for `0 < δ`.
* `ProbabilityTheory.exists_nontrivial_stage1Reduction_bool`: fair-coin non-vacuity witness on
  `Bool`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section LocalIntegrability

private lemma memLp_of_rpow_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ (2 + 2 * δ)) μ) :
    MemLp f (ENNReal.ofReal (2 + 2 * δ)) μ := by
  have hp_pos : 0 < 2 + 2 * δ := by linarith
  have hq0 : ENNReal.ofReal (2 + 2 * δ) ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have h1 : MemLp (fun x ↦ ‖f x‖ ^ (2 + 2 * δ))
      (ENNReal.ofReal (2 + 2 * δ) / ENNReal.ofReal (2 + 2 * δ)) μ := by
    rw [ENNReal.div_self hq0 ENNReal.ofReal_ne_top, memLp_one_iff_integrable]
    exact hf_int.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs])
  rw [← memLp_norm_rpow_iff hf_meas hq0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le]
  exact h1

private lemma memLp_two_of_rpow_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ (2 + 2 * δ)) μ) :
    MemLp f 2 μ :=
  (memLp_of_rpow_local hδ hf_meas hf_int).mono_exponent (by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith))

private lemma integrable_sq_of_rpow_local {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ (2 + 2 * δ)) μ) :
    Integrable (fun ω ↦ (f ω) ^ 2) μ :=
  (memLp_two_of_rpow_local hδ hf_meas hf_int).integrable_sq

private lemma memLp_finset_sum_fun_local {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ n ∈ s, MemLp (f n) q μ) :
    MemLp (fun ω ↦ ∑ n ∈ s, f n ω) q μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | @insert a s has ih =>
    have heq : (fun ω ↦ ∑ n ∈ insert a s, f n ω) = f a + fun ω ↦ ∑ n ∈ s, f n ω :=
      funext fun _ ↦ Finset.sum_insert has
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun n hn ↦ hf n (Finset.mem_insert_of_mem hn))

private lemma integrable_abs_sum_condExp_sq_sub_rpow_local {Ω ι : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {s : Finset ι} {m : ι → MeasurableSpace Ω}
    {X : ι → Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (v : ℝ)
    (hX_meas : ∀ n ∈ s, AEStronglyMeasurable (X n) μ)
    (hX_int : ∀ n ∈ s, Integrable (fun ω ↦ |X n ω| ^ (2 + 2 * δ)) μ) :
    Integrable (fun ω ↦ |(∑ n ∈ s, μ[fun ω' ↦ (X n ω') ^ 2 | m n] ω) - v| ^ (1 + δ)) μ := by
  let q : ℝ≥0∞ := ENNReal.ofReal (1 + δ)
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hq_ge : 1 ≤ q := by
    dsimp [q]; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq_ge).ne'
  have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcond_lp : ∀ n ∈ s, MemLp (μ[fun ω' ↦ (X n ω') ^ 2 | m n]) q μ := fun n hn ↦ by
    have hsq_meas : AEStronglyMeasurable (fun ω' ↦ (X n ω') ^ 2) μ := (hX_meas n hn).pow 2
    have hsq_lp : MemLp (fun ω' ↦ (X n ω') ^ 2) q μ := by
      have h1 : MemLp (fun x ↦ ‖(X n x) ^ 2‖ ^ (1 + δ)) (q / q) μ := by
        rw [ENNReal.div_self hq0 hq_top, memLp_one_iff_integrable]
        refine (hX_int n hn).congr (.of_forall fun ω ↦ ?_)
        dsimp only
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.rpow_natCast |X n ω| 2,
          ← Real.rpow_mul (abs_nonneg _)]
        ring_nf
      rw [← memLp_norm_rpow_iff hsq_meas hq0 hq_top, ENNReal.toReal_ofReal h1δ_pos.le]
      exact h1
    exact hsq_lp.condExp hq_ge
  have hsum_lp : MemLp (fun ω ↦ (∑ n ∈ s, μ[fun ω' ↦ (X n ω') ^ 2 | m n] ω) - v) q μ :=
    (memLp_finset_sum_fun_local s hcond_lp).sub (memLp_const v)
  have hnorm_lp : MemLp (fun x ↦ ‖(∑ n ∈ s, μ[fun ω' ↦ (X n ω') ^ 2 | m n] x) - v‖ ^ (1 + δ))
      (q / q) μ := by
    rw [← ENNReal.toReal_ofReal h1δ_pos.le]
    exact (memLp_norm_rpow_iff hsum_lp.aestronglyMeasurable hq0 hq_top).mpr hsum_lp
  rw [ENNReal.div_self hq0 hq_top, memLp_one_iff_integrable] at hnorm_lp
  exact hnorm_lp.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs])

end LocalIntegrability

section Stage1Reduction

/-- Explicit universal constant $C_{\mathrm{Hae}}(\delta) > 0$ for Haeusler's martingale
Berry–Esséen theorem across all `0 < δ`. -/
def haeuslerUniversalConst (δ : ℝ) : ℝ :=
  haeuslerCleanConst δ ((2 : ℝ) ^ (4 + 2 * δ)) +
    MeasureTheory.burkholderRosenthalConst (2 + 2 * δ) * (1 + (2 : ℝ) ^ (3 + 2 * δ)) +
    discreteBdgConst (2 + 2 * δ) * (2 : ℝ) ^ (1 + δ) + 20

/-- `ProbabilityTheory.haeuslerUniversalConst` is strictly positive for every `δ : ℝ`. -/
theorem haeuslerUniversalConst_pos (δ : ℝ) :
    0 < haeuslerUniversalConst δ := by
  dsimp only [haeuslerUniversalConst]
  have h1 := haeuslerCleanConst_pos δ ((2 : ℝ) ^ (4 + 2 * δ))
  have h2 := MeasureTheory.burkholderRosenthalConst_pos (2 + 2 * δ)
  have h3 := discreteBdgConst_pos (2 + 2 * δ)
  positivity

private lemma integral_abs_condExp_rpow_le {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf_sm : StronglyMeasurable f) (hf_int : Integrable (fun ω ↦ |f ω| ^ p) P) :
    Integrable (fun ω ↦ |P[f | m] ω| ^ p) P ∧
      ∫ ω, |P[f | m] ω| ^ p ∂P ≤ ∫ ω, |f ω| ^ p ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hf_lp : MemLp f (ENNReal.ofReal p) P := by
    refine (integrable_norm_rpow_iff hf_sm.aestronglyMeasurable hp_ne0 hp_top).mp ?_
    rw [ENNReal.toReal_ofReal hp0.le]
    exact hf_int.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs])
  have hc_lp : MemLp (P[f | m]) (ENNReal.ofReal p) P := hf_lp.condExp hp1
  have hc_int : Integrable (fun ω ↦ |P[f | m] ω| ^ p) P := by
    have h := (integrable_norm_rpow_iff hc_lp.aestronglyMeasurable hp_ne0 hp_top).mpr hc_lp
    rw [ENNReal.toReal_ofReal hp0.le] at h
    exact h.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs])
  refine ⟨hc_int, ?_⟩
  have hle_norm : eLpNorm (P[f | m]) (ENNReal.ofReal p) P ≤ eLpNorm f (ENNReal.ofReal p) P :=
    eLpNorm_condExp_le_eLpNorm (m := m) f hp1
  have h1 : ENNReal.ofReal (∫ ω, |P[f | m] ω| ^ p ∂P) =
      eLpNorm (P[f | m]) (ENNReal.ofReal p) P ^ p := by
    rw [ofReal_integral_eq_lintegral_ofReal hc_int (.of_forall fun _ ↦ by positivity),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hc_lp.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
    exact lintegral_congr fun ω ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, Real.eNorm_eq_ofReal_abs]
  have h2 : ENNReal.ofReal (∫ ω, |f ω| ^ p ∂P) = eLpNorm f (ENNReal.ofReal p) P ^ p := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall fun _ ↦ by positivity),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hf_lp.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
    exact lintegral_congr fun ω ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, Real.eNorm_eq_ofReal_abs]
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ by positivity), h1, h2]
  exact ENNReal.rpow_le_rpow hle_norm hp0.le

private lemma condExp_mul_bdd_left_local {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {F X Y : Ω → ℝ} {C : ℝ} (hF : StronglyMeasurable[m] F) (hFb : ∀ ω, |F ω| ≤ C)
    (hX : Integrable X P) (hY : P[X | m] =ᵐ[P] Y) :
    P[fun ω ↦ F ω * X ω | m] =ᵐ[P] fun ω ↦ F ω * Y ω :=
  (condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) hm hF hX C
    (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hFb ω))).trans
    (hY.mono fun ω hω ↦ by dsimp only [ContinuousLinearMap.mul_apply']; rw [hω])

private lemma add_rpow_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  rcases le_total a b with hle | hle
  · calc (a + b) ^ p ≤ (2 * b) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = (2 : ℝ) ^ p * b ^ p := Real.mul_rpow zero_le_two hb
      _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha p)) (by positivity)
  · calc (a + b) ^ p ≤ (2 * a) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = (2 : ℝ) ^ p * a ^ p := Real.mul_rpow zero_le_two ha
      _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb p)) (by positivity)

private lemma haeusler_lambda_pos {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {δ : ℝ}
    (hX_int : ∀ j < N, Integrable (fun ω ↦ |X j ω| ^ (2 + 2 * δ)) P) :
    0 < (∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P) +
      ∫ ω, |(∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^ (1 + δ) ∂P := by
  set L : ℝ := ∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P
  set M : ℝ := ∫ ω, |(∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^ (1 + δ) ∂P
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ by positivity
  rcases (add_nonneg hL_nn hM_nn).eq_or_lt with h0 | hpos
  · exfalso
    have hL0 : L = 0 := by linarith
    have hM0 : M = 0 := by linarith
    have hj0 (j : ℕ) (hj : j < N) : ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ by positivity).mp hL0 j (Finset.mem_range.mpr hj)
    have hce0 (j : Fin N) : P[fun ω' ↦ (X j.1 ω') ^ 2 | ℱ j.1] =ᵐ[P] 0 := by
      have hae_rpow := (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity)
        (hX_int j.1 j.2)).mp (hj0 j.1 j.2)
      have hae_sq : (fun ω' ↦ (X j.1 ω') ^ 2) =ᵐ[P] (0 : Ω → ℝ) := by
        filter_upwards [hae_rpow] with ω hω
        have h0_x : X j.1 ω = 0 := by
          by_contra hne
          have hgt : 0 < |X j.1 ω| ^ (2 + 2 * δ) :=
            Real.rpow_pos_of_pos (abs_pos.mpr hne) (2 + 2 * δ)
          linarith [show |X j.1 ω| ^ (2 + 2 * δ) = 0 from hω]
        simp [h0_x]
      exact (condExp_congr_ae hae_sq).trans condExp_zero.eventuallyEq
    have hM1 : M = 1 := by
      have hae_one :
          (fun ω ↦ |(∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^ (1 + δ)) =ᵐ[P]
            fun _ ↦ (1 : ℝ) := by
        filter_upwards [eventually_all.mpr hce0] with ω hω
        have hs0 : ∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω = 0 :=
          Finset.sum_eq_zero fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
        change |(∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^ (1 + δ) = 1
        rw [hs0, zero_sub, abs_neg, abs_one, Real.one_rpow]
      dsimp only [M]
      rw [integral_congr_ae hae_one, integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  · exact hpos

private lemma haeusler_truncation_spec {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {δ τ : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ)
    (hX_sm : ∀ j < N, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hX_int : ∀ j < N, Integrable (fun ω ↦ |X j ω| ^ (2 + 2 * δ)) P)
    (hX_mart : ∀ j < N, P[X j | ℱ j] =ᵐ[P] 0)
    (hL_le : (∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P) ≤ τ ^ (3 + 2 * δ)) :
    ∃ ξ v : ℕ → Ω → ℝ,
      (∀ j < N, StronglyMeasurable[ℱ (j + 1)] (ξ j)) ∧
      (∀ j < N, ∀ ω, |ξ j ω| ≤ 2 * τ) ∧
      (∀ j < N, P[ξ j | ℱ j] =ᵐ[P] 0) ∧
      (∀ j < N, StronglyMeasurable[ℱ j] (v j)) ∧
      (∀ j < N, ∀ ω, 0 ≤ v j ω ∧ v j ω ≤ (2 * τ) ^ 2) ∧
      (∀ j < N, P[fun ω ↦ ξ j ω ^ 2 | ℱ j] =ᵐ[P] v j) ∧
      kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range N, X j ω)) (gaussianReal 0 1) ≤
        kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range N, ξ j ω)) (gaussianReal 0 1) +
          3 * τ ∧
      (∑ j ∈ Finset.range N, ∫ ω, |ξ j ω| ^ (2 + 2 * δ) ∂P) ≤
        (2 : ℝ) ^ (3 + 2 * δ) * (∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P) ∧
      ((fun ω ↦ ∑ j ∈ Finset.range N, v j ω) ≤ᵐ[P]
        fun ω ↦ ∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) ∧
      ∫ ω, ((∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) -
        ∑ j ∈ Finset.range N, v j ω) ∂P ≤ 2 * τ ^ 3 := by
  let X_hat : ℕ → Ω → ℝ := fun j ω ↦ if |X j ω| ≤ τ then X j ω else 0
  let X_til : ℕ → Ω → ℝ := fun j ω ↦ if |X j ω| ≤ τ then 0 else X j ω
  have hX_decomp (j : ℕ) (ω : Ω) :
      X j ω = X_hat j ω + X_til j ω ∧ (X j ω) ^ 2 = X_hat j ω ^ 2 + X_til j ω ^ 2 := by
    dsimp only [X_hat, X_til]; split_ifs <;> exact ⟨by ring, by ring⟩
  have hXhat_bdd (j : ℕ) (ω : Ω) : |X_hat j ω| ≤ τ ∧ |X_hat j ω| ≤ |X j ω| := by
    dsimp only [X_hat]; split_ifs with h
    · exact ⟨h, le_rfl⟩
    · exact ⟨by simp [hτ.le], by simp⟩
  have hXtil_tail (j : ℕ) (ω : Ω) :
      |X_til j ω| ≤ τ ^ (-(1 + 2 * δ)) * |X j ω| ^ (2 + 2 * δ) ∧
      X_til j ω ^ 2 ≤ τ ^ (-(2 * δ)) * |X j ω| ^ (2 + 2 * δ) := by
    dsimp only [X_til]; split_ifs with h
    · simp only [abs_zero, zero_pow two_ne_zero]
      exact ⟨by positivity, by positivity⟩
    · have hgt : τ < |X j ω| := not_le.mp h
      have hx_pos : 0 < |X j ω| := hτ.trans hgt
      refine ⟨?_, ?_⟩
      · have h1 : |X j ω| ^ (-(1 + 2 * δ)) ≤ τ ^ (-(1 + 2 * δ)) := by
          rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hτ.le]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hτ.le hgt.le (by positivity))
        calc |X j ω| = |X j ω| ^ (-(1 + 2 * δ)) * |X j ω| ^ (2 + 2 * δ) := by
              rw [← Real.rpow_add hx_pos,
                show -(1 + 2 * δ) + (2 + 2 * δ) = (1 : ℝ) by ring, Real.rpow_one]
          _ ≤ τ ^ (-(1 + 2 * δ)) * |X j ω| ^ (2 + 2 * δ) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
      · have h2 : |X j ω| ^ (-(2 * δ)) ≤ τ ^ (-(2 * δ)) := by
          rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hτ.le]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hτ.le hgt.le (by positivity))
        calc X j ω ^ 2 = |X j ω| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]
          _ = |X j ω| ^ (-(2 * δ)) * |X j ω| ^ (2 + 2 * δ) := by
              rw [← Real.rpow_add hx_pos]; congr 1; ring
          _ ≤ τ ^ (-(2 * δ)) * |X j ω| ^ (2 + 2 * δ) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
  have hX_amb (j : ℕ) (hj : j < N) : StronglyMeasurable (X j) := (hX_sm j hj).mono (ℱ.le _)
  have hX_int1 (j : ℕ) (hj : j < N) : Integrable (X j) P :=
    (memLp_two_of_rpow_local hδ.le (hX_amb j hj).aestronglyMeasurable
      (hX_int j hj)).integrable one_le_two
  have hX_int2 (j : ℕ) (hj : j < N) : Integrable (fun ω ↦ (X j ω) ^ 2) P :=
    integrable_sq_of_rpow_local hδ.le (hX_amb j hj).aestronglyMeasurable
      (hX_int j hj)
  have hXhat_sm (j : ℕ) (hj : j < N) : StronglyMeasurable[ℱ (j + 1)] (X_hat j) :=
    (hX_sm j hj).piecewise
      ((continuous_abs.comp_stronglyMeasurable (hX_sm j hj)).measurable measurableSet_Iic)
      stronglyMeasurable_const
  have hXtil_sm (j : ℕ) (hj : j < N) : StronglyMeasurable[ℱ (j + 1)] (X_til j) := by
    have heq : X_til j = fun ω ↦ X j ω - X_hat j ω := by
      ext ω; linarith [(hX_decomp j ω).1]
    rw [heq]; exact (hX_sm j hj).sub (hXhat_sm j hj)
  have hXhat_int (j : ℕ) (hj : j < N) : Integrable (X_hat j) P :=
    Integrable.of_bound ((hXhat_sm j hj).mono (ℱ.le _)).aestronglyMeasurable τ
      (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hXhat_bdd j ω).1)
  have hXhat2_int (j : ℕ) (hj : j < N) : Integrable (fun ω ↦ X_hat j ω ^ 2) P :=
    Integrable.of_bound (((hXhat_sm j hj).mono (ℱ.le _)).pow 2).aestronglyMeasurable (τ ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hXhat_bdd j ω).1 2)
  have hXtil_int (j : ℕ) (hj : j < N) : Integrable (X_til j) P := by
    have heq : X_til j = fun ω ↦ X j ω - X_hat j ω := by ext ω; linarith [(hX_decomp j ω).1]
    rw [heq]; exact (hX_int1 j hj).sub (hXhat_int j hj)
  have hXtil2_int (j : ℕ) (hj : j < N) : Integrable (fun ω ↦ X_til j ω ^ 2) P := by
    have heq : (fun ω ↦ X_til j ω ^ 2) = fun ω ↦ (X j ω) ^ 2 - X_hat j ω ^ 2 := by
      ext ω; linarith [(hX_decomp j ω).2]
    rw [heq]; exact (hX_int2 j hj).sub (hXhat2_int j hj)
  let μ_tr : ℕ → Ω → ℝ := fun j ω ↦ max (-τ) (min τ (P[X_hat j | ℱ j] ω))
  have hμ_sm (j : ℕ) : StronglyMeasurable[ℱ j] (μ_tr j) := by
    let _ : MeasurableSpace Ω := ℱ j
    exact stronglyMeasurable_const.sup (stronglyMeasurable_const.inf stronglyMeasurable_condExp)
  have hμ_bdd (j : ℕ) (ω : Ω) : |μ_tr j ω| ≤ τ := by
    dsimp only [μ_tr]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hμ_int (j : ℕ) : Integrable (μ_tr j) P :=
    Integrable.of_bound ((hμ_sm j).mono (ℱ.le j)).aestronglyMeasurable τ
      (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hμ_bdd j ω))
  have hμ_ae_hat (j : ℕ) (hj : j < N) : μ_tr j =ᵐ[P] P[X_hat j | ℱ j] := by
    have hlo : (fun _ : Ω ↦ -τ) ≤ᵐ[P] P[X_hat j | ℱ j] := by
      simpa [condExp_const (ℱ.le j) (-τ)] using
        condExp_mono (m := ℱ j) (integrable_const (-τ)) (hXhat_int j hj)
          (.of_forall fun ω ↦ (abs_le.mp (hXhat_bdd j ω).1).1)
    have hhi : P[X_hat j | ℱ j] ≤ᵐ[P] fun _ : Ω ↦ τ := by
      simpa [condExp_const (ℱ.le j) τ] using
        condExp_mono (m := ℱ j) (hXhat_int j hj) (integrable_const τ)
          (.of_forall fun ω ↦ (abs_le.mp (hXhat_bdd j ω).1).2)
    filter_upwards [hlo, hhi] with ω h1 h2
    have h1' : -τ ≤ P[X_hat j | ℱ j] ω := h1
    have h2' : P[X_hat j | ℱ j] ω ≤ τ := h2
    dsimp only [μ_tr]; rw [min_eq_right h2', max_eq_right h1']
  have hμ_ae_til (j : ℕ) (hj : j < N) : μ_tr j =ᵐ[P] fun ω ↦ -P[X_til j | ℱ j] ω := by
    have hadd_eq : X j = X_hat j + X_til j := funext fun ω ↦ (hX_decomp j ω).1
    have hsum0 : P[X_hat j | ℱ j] + P[X_til j | ℱ j] =ᵐ[P] 0 :=
      (condExp_add (hXhat_int j hj) (hXtil_int j hj) (ℱ j)).symm.trans (hadd_eq ▸ hX_mart j hj)
    filter_upwards [hμ_ae_hat j hj, hsum0] with ω h1 h2
    have h2' : P[X_hat j | ℱ j] ω + P[X_til j | ℱ j] ω = 0 := h2
    linarith
  let ξ : ℕ → Ω → ℝ := fun j ω ↦ if j < N then X_hat j ω - μ_tr j ω else 0
  have hξ_sm (j : ℕ) (hj : j < N) : StronglyMeasurable[ℱ (j + 1)] (ξ j) := by
    rw [show ξ j = fun ω ↦ X_hat j ω - μ_tr j ω by ext ω; simp [ξ, hj]]
    exact (hXhat_sm j hj).sub ((hμ_sm j).mono (ℱ.mono (Nat.le_succ j)))
  have hξ_bdd (j : ℕ) (hj : j < N) (ω : Ω) : |ξ j ω| ≤ 2 * τ := by
    simp only [ξ, ite_eq_left hj]
    calc |X_hat j ω - μ_tr j ω| ≤ |X_hat j ω| + |μ_tr j ω| := abs_sub _ _
      _ ≤ τ + τ := add_le_add (hXhat_bdd j ω).1 (hμ_bdd j ω)
      _ = 2 * τ := by ring
  have hξ_cond (j : ℕ) (hj : j < N) : P[ξ j | ℱ j] =ᵐ[P] 0 := by
    rw [show ξ j = X_hat j - μ_tr j by ext ω; simp [ξ, hj]]
    have hce_μ := condExp_of_stronglyMeasurable (ℱ.le j) (hμ_sm j) (hμ_int j)
    filter_upwards [condExp_sub (hXhat_int j hj) (hμ_int j) (ℱ j), hμ_ae_hat j hj] with ω hsub hμ
    simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢
    rw [hsub, hce_μ, ← hμ, sub_self]
  let v : ℕ → Ω → ℝ := fun j ω ↦
    if j < N then max 0 (min ((2 * τ) ^ 2) (P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j] ω)) else 0
  have hv_sm (j : ℕ) (hj : j < N) : StronglyMeasurable[ℱ j] (v j) := by
    rw [show v j = fun ω ↦ max 0 (min ((2 * τ) ^ 2) (P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j] ω)) by
      ext ω; simp [v, hj]]
    let _ : MeasurableSpace Ω := ℱ j
    exact stronglyMeasurable_const.sup (stronglyMeasurable_const.inf stronglyMeasurable_condExp)
  have hv_bdd (j : ℕ) (hj : j < N) (ω : Ω) : 0 ≤ v j ω ∧ v j ω ≤ (2 * τ) ^ 2 := by
    simp only [v, ite_eq_left hj]
    exact ⟨le_max_left _ _, max_le (sq_nonneg _) (min_le_left _ _)⟩
  have hξ2_int (j : ℕ) (hj : j < N) : Integrable (fun ω ↦ ξ j ω ^ 2) P :=
    Integrable.of_bound (((hξ_sm j hj).mono (ℱ.le _)).pow 2).aestronglyMeasurable ((2 * τ) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hξ_bdd j hj ω) 2)
  have hv_cond (j : ℕ) (hj : j < N) : P[fun ω ↦ ξ j ω ^ 2 | ℱ j] =ᵐ[P] v j := by
    have hlo : (0 : Ω → ℝ) ≤ᵐ[P] P[fun ω ↦ ξ j ω ^ 2 | ℱ j] :=
      condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    have hhi : P[fun ω ↦ ξ j ω ^ 2 | ℱ j] ≤ᵐ[P] fun _ ↦ (2 * τ) ^ 2 :=
      (condExp_mono (m := ℱ j) (hξ2_int j hj) (integrable_const ((2 * τ) ^ 2))
        (.of_forall fun ω ↦ by
          change ξ j ω ^ 2 ≤ (2 * τ) ^ 2
          rw [← sq_abs (ξ j ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hξ_bdd j hj ω) 2)).trans_eq
        (condExp_const (ℱ.le j) ((2 * τ) ^ 2)).eventuallyEq
    filter_upwards [hlo, hhi] with ω h1 h2
    have h1' : 0 ≤ P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j] ω := h1
    have h2' : P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j] ω ≤ (2 * τ) ^ 2 := h2
    simp only [v, ite_eq_left hj]
    rw [min_eq_right h2', max_eq_right h1']
  have hv_decomp_ae (j : ℕ) (hj : j < N) :
      v j =ᵐ[P] fun ω ↦ P[fun ω' ↦ X_hat j ω' ^ 2 | ℱ j] ω - μ_tr j ω ^ 2 := by
    have hsq_exp : (fun ω ↦ ξ j ω ^ 2) =
        (fun ω ↦ X_hat j ω ^ 2) + (fun ω ↦ (-2 * μ_tr j ω) * X_hat j ω) +
          fun ω ↦ μ_tr j ω ^ 2 := by
      ext ω; simp only [ξ, ite_eq_left hj, Pi.add_apply]; ring
    have hmid_int : Integrable (fun ω ↦ (-2 * μ_tr j ω) * X_hat j ω) P :=
      Integrable.bdd_mul (c := 2 * τ) (hXhat_int j hj)
        (((hμ_sm j).const_mul (-2)).mono (ℱ.le j)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          calc ‖-2 * μ_tr j ω‖ = 2 * |μ_tr j ω| := by rw [Real.norm_eq_abs, abs_mul]; norm_num
            _ ≤ 2 * τ := by linarith [hμ_bdd j ω])
    have hμ2_int : Integrable (fun ω ↦ μ_tr j ω ^ 2) P :=
      Integrable.of_bound (((hμ_sm j).mono (ℱ.le j)).pow 2).aestronglyMeasurable (τ ^ 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hμ_bdd j ω) 2)
    have hce_mid : P[fun ω ↦ (-2 * μ_tr j ω) * X_hat j ω | ℱ j] =ᵐ[P]
        fun ω ↦ -2 * μ_tr j ω ^ 2 :=
      (condExp_mul_bdd_left_local (C := 2 * τ) (ℱ.le j) ((hμ_sm j).const_mul (-2))
        (fun ω ↦ by
          calc |-2 * μ_tr j ω| = 2 * |μ_tr j ω| := by rw [abs_mul]; norm_num
            _ ≤ 2 * τ := by linarith [hμ_bdd j ω])
        (hXhat_int j hj) (hμ_ae_hat j hj).symm).trans
        (.of_forall fun ω ↦ by dsimp only; ring)
    have hce_μ2 : P[fun ω ↦ μ_tr j ω ^ 2 | ℱ j] = fun ω ↦ μ_tr j ω ^ 2 :=
      condExp_of_stronglyMeasurable (ℱ.le j) ((hμ_sm j).pow 2) hμ2_int
    have hce1 := condExp_add ((hXhat2_int j hj).add hmid_int) hμ2_int (ℱ j)
    have hce2 := condExp_add (hXhat2_int j hj) hmid_int (ℱ j)
    filter_upwards [(hv_cond j hj).symm, hsq_exp ▸ hce1, hce2, hce_mid] with ω hv h1 h2 hm
    simp only [Pi.add_apply] at h1 h2
    rw [hv, h1, h2, hm, hce_μ2]; ring
  -- 1. Kolmogorov–Smirnov truncation cost `≤ + 3 * τ`
  have hks_tr :
      kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range N, X j ω)) (gaussianReal 0 1) ≤
        kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range N, ξ j ω)) (gaussianReal 0 1) +
          3 * τ := by
    let R_tr : Ω → ℝ := fun ω ↦
      (∑ j ∈ Finset.range N, X_til j ω) + ∑ j ∈ Finset.range N, μ_tr j ω
    have hsum_eq : (fun ω ↦ ∑ j ∈ Finset.range N, X j ω) =
        fun ω ↦ (∑ j ∈ Finset.range N, ξ j ω) + R_tr ω := by
      ext ω; dsimp only [R_tr]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [ξ, ite_eq_left (Finset.mem_range.mp hj)]
      linarith [(hX_decomp j ω).1]
    have hZ_aem : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range N, ξ j ω) P :=
      (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
        (hξ_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _)).aemeasurable
    have hR_aem : AEMeasurable R_tr P :=
      ((Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
        (hXtil_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _)).add
        (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
          (hμ_sm j).mono (ℱ.le j))).aemeasurable
    have hpert := kolmogorovSmirnovDist_map_add_gaussianReal_le hZ_aem hR_aem hτ
    rw [← hsum_eq] at hpert
    have htail_R : P.real {ω | τ < |R_tr ω|} ≤ 2 * τ := by
      let S₁ : Set Ω := ⋃ j ∈ Finset.range N, {ω | τ ^ (2 + 2 * δ) ≤ |X j ω| ^ (2 + 2 * δ)}
      let S₂ : Set Ω := {ω | τ ≤ ∑ j ∈ Finset.range N, |μ_tr j ω|}
      have hsub : {ω | τ < |R_tr ω|} ⊆ S₁ ∪ S₂ := fun ω hω ↦ by
        by_cases hall : ∀ j ∈ Finset.range N, |X j ω| ≤ τ
        · right
          have htil0 : ∑ j ∈ Finset.range N, X_til j ω = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by simp [X_til, hall j hj]
          have hgt : τ < |R_tr ω| := hω
          dsimp only [R_tr] at hgt; rw [htil0, zero_add] at hgt
          exact hgt.le.trans (Finset.abs_sum_le_sum_abs _ _)
        · push Not at hall
          rcases hall with ⟨j, hj, hgt⟩
          left
          exact Set.mem_biUnion hj (Real.rpow_le_rpow hτ.le hgt.le (by positivity))
      have hS₁_le : P.real S₁ ≤ τ := by
        have hu := measureReal_biUnion_finset_le (μ := P) (Finset.range N)
          (fun j ↦ {ω | τ ^ (2 + 2 * δ) ≤ |X j ω| ^ (2 + 2 * δ)})
        have hstep (j : ℕ) (hj : j ∈ Finset.range N) :
            P.real {ω | τ ^ (2 + 2 * δ) ≤ |X j ω| ^ (2 + 2 * δ)} ≤
              τ ^ (-(2 + 2 * δ)) * ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P := by
          have hm := mul_meas_ge_le_integral_of_nonneg (μ := P)
            (f := fun ω ↦ |X j ω| ^ (2 + 2 * δ)) (.of_forall fun _ ↦ by positivity)
            (hX_int j (Finset.mem_range.mp hj)) (τ ^ (2 + 2 * δ))
          rw [Real.rpow_neg hτ.le, inv_mul_eq_div, le_div_iff₀' (by positivity)]
          exact hm
        calc P.real S₁ ≤ ∑ j ∈ Finset.range N,
              (τ ^ (-(2 + 2 * δ)) * ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P) :=
              hu.trans (Finset.sum_le_sum hstep)
          _ = τ ^ (-(2 + 2 * δ)) * ∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ τ ^ (-(2 + 2 * δ)) * τ ^ (3 + 2 * δ) :=
              mul_le_mul_of_nonneg_left hL_le (by positivity)
          _ = τ := by
              rw [← Real.rpow_add hτ, show -(2 + 2 * δ) + (3 + 2 * δ) = (1 : ℝ) by ring,
                Real.rpow_one]
      have hS₂_le : P.real S₂ ≤ τ := by
        have hμ_abs_sum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range N, |μ_tr j ω|) P :=
          integrable_finsetSum _ fun j _ ↦ (hμ_int j).abs
        have hμ_l1_le (j : ℕ) (hj : j < N) :
            ∫ ω, |μ_tr j ω| ∂P ≤ τ ^ (-(1 + 2 * δ)) * ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P := by
          have hae_abs : (fun ω ↦ |μ_tr j ω|) =ᵐ[P] fun ω ↦ |P[X_til j | ℱ j] ω| ^ (1 : ℝ) := by
            filter_upwards [hμ_ae_til j hj] with ω hω
            rw [hω, abs_neg, Real.rpow_one]
          have htil_r1 : Integrable (fun ω ↦ |X_til j ω| ^ (1 : ℝ)) P :=
            (hXtil_int j hj).abs.congr (.of_forall fun ω ↦ (Real.rpow_one |X_til j ω|).symm)
          have hcontr := (integral_abs_condExp_rpow_le (m := ℱ j) le_rfl
            ((hXtil_sm j hj).mono (ℱ.le _)) htil_r1).2
          have htil_le : ∫ ω, |X_til j ω| ^ (1 : ℝ) ∂P ≤
              τ ^ (-(1 + 2 * δ)) * ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P :=
            (integral_mono htil_r1 ((hX_int j hj).const_mul _) fun ω ↦ by
              dsimp only; rw [Real.rpow_one]; exact (hXtil_tail j ω).1).trans_eq
              (integral_const_mul _ _)
          exact (integral_congr_ae hae_abs).trans_le (hcontr.trans htil_le)
        have hsum_int_le : ∫ ω, (∑ j ∈ Finset.range N, |μ_tr j ω|) ∂P ≤ τ ^ 2 := by
          rw [integral_finsetSum _ fun j _ ↦ (hμ_int j).abs]
          calc ∑ j ∈ Finset.range N, ∫ ω, |μ_tr j ω| ∂P
              ≤ ∑ j ∈ Finset.range N,
                  (τ ^ (-(1 + 2 * δ)) * ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P) :=
                Finset.sum_le_sum fun j hj ↦ hμ_l1_le j (Finset.mem_range.mp hj)
            _ = τ ^ (-(1 + 2 * δ)) * ∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ τ ^ (-(1 + 2 * δ)) * τ ^ (3 + 2 * δ) :=
                mul_le_mul_of_nonneg_left hL_le (by positivity)
            _ = τ ^ 2 := by
                rw [← Real.rpow_add hτ, show -(1 + 2 * δ) + (3 + 2 * δ) = ((2 : ℕ) : ℝ) by ring,
                  Real.rpow_natCast]
        have hm := (mul_meas_ge_le_integral_of_nonneg (μ := P)
          (f := fun ω ↦ ∑ j ∈ Finset.range N, |μ_tr j ω|)
          (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          hμ_abs_sum_int τ).trans hsum_int_le
        nlinarith
      exact ((measureReal_mono hsub).trans (measureReal_union_le S₁ S₂)).trans (by linarith)
    have hpi1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt zero_le_one (by positivity), one_pow]; linarith [Real.two_le_pi]
    have hdiv_le : τ / Real.sqrt (2 * Real.pi) ≤ τ := div_le_self hτ.le hpi1
    linarith
  -- 2. `(2 + 2 * δ)`-moment bound on `ξ`
  have hmom_ξ :
      (∑ j ∈ Finset.range N, ∫ ω, |ξ j ω| ^ (2 + 2 * δ) ∂P) ≤
        (2 : ℝ) ^ (3 + 2 * δ) * ∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hlt := Finset.mem_range.mp hj
    have hξ_rpow_int : Integrable (fun ω ↦ |ξ j ω| ^ (2 + 2 * δ)) P :=
      Integrable.of_bound (((Real.continuous_rpow_const (by positivity)).comp
        continuous_abs).comp_stronglyMeasurable ((hξ_sm j hlt).mono (ℱ.le _))
        ).aestronglyMeasurable ((2 * τ) ^ (2 + 2 * δ)) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact Real.rpow_le_rpow (abs_nonneg _) (hξ_bdd j hlt ω) (by positivity))
    have hhat_rpow_int : Integrable (fun ω ↦ |X_hat j ω| ^ (2 + 2 * δ)) P :=
      Integrable.of_bound (((Real.continuous_rpow_const (by positivity)).comp
        continuous_abs).comp_stronglyMeasurable ((hXhat_sm j hlt).mono (ℱ.le _))
        ).aestronglyMeasurable (τ ^ (2 + 2 * δ)) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact Real.rpow_le_rpow (abs_nonneg _) (hXhat_bdd j ω).1 (by positivity))
    have hμ_rpow_int : Integrable (fun ω ↦ |μ_tr j ω| ^ (2 + 2 * δ)) P :=
      Integrable.of_bound (((Real.continuous_rpow_const (by positivity)).comp
        continuous_abs).comp_stronglyMeasurable ((hμ_sm j).mono (ℱ.le j))
        ).aestronglyMeasurable (τ ^ (2 + 2 * δ)) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact Real.rpow_le_rpow (abs_nonneg _) (hμ_bdd j ω) (by positivity))
    have hhat_le : ∫ ω, |X_hat j ω| ^ (2 + 2 * δ) ∂P ≤ ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P :=
      integral_mono hhat_rpow_int (hX_int j hlt) fun ω ↦
        Real.rpow_le_rpow (abs_nonneg _) (hXhat_bdd j ω).2 (by positivity)
    have hμ_le : ∫ ω, |μ_tr j ω| ^ (2 + 2 * δ) ∂P ≤ ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P := by
      have hae_eq : (fun ω ↦ |μ_tr j ω| ^ (2 + 2 * δ)) =ᵐ[P]
          fun ω ↦ |P[X_hat j | ℱ j] ω| ^ (2 + 2 * δ) :=
        (hμ_ae_hat j hlt).mono fun ω hω ↦ by dsimp only; rw [hω]
      exact (integral_congr_ae hae_eq).trans_le
        (((integral_abs_condExp_rpow_le (m := ℱ j) (by linarith)
          ((hXhat_sm j hlt).mono (ℱ.le _)) hhat_rpow_int).2).trans hhat_le)
    have hpt (ω : Ω) : |ξ j ω| ^ (2 + 2 * δ) ≤
        (2 : ℝ) ^ (2 + 2 * δ) * (|X_hat j ω| ^ (2 + 2 * δ) + |μ_tr j ω| ^ (2 + 2 * δ)) := by
      simp only [ξ, ite_eq_left hlt]
      exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) (by positivity)).trans
        (add_rpow_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) (by positivity))
    have hadd_int : Integrable
        (fun ω ↦ |X_hat j ω| ^ (2 + 2 * δ) + |μ_tr j ω| ^ (2 + 2 * δ)) P :=
      hhat_rpow_int.add hμ_rpow_int
    have hm_int := (integral_mono hξ_rpow_int
      (hadd_int.const_mul ((2 : ℝ) ^ (2 + 2 * δ))) hpt).trans_eq
      ((integral_const_mul _ _).trans (by rw [integral_add hhat_rpow_int hμ_rpow_int]))
    have h2p : (2 : ℝ) ^ (2 + 2 * δ) * 2 = (2 : ℝ) ^ (3 + 2 * δ) := by
      rw [← Real.rpow_add_one two_ne_zero]; congr 1; ring
    have hsum2 : ∫ ω, |X_hat j ω| ^ (2 + 2 * δ) ∂P + ∫ ω, |μ_tr j ω| ^ (2 + 2 * δ) ∂P ≤
        2 * ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P := by linarith
    calc ∫ ω, |ξ j ω| ^ (2 + 2 * δ) ∂P
        ≤ (2 : ℝ) ^ (2 + 2 * δ) * (2 * ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P) :=
          hm_int.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity))
      _ = (2 : ℝ) ^ (3 + 2 * δ) * ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P := by
          rw [← mul_assoc, h2p]
  -- 3. Predictable QV comparison `∑ v_j ≤ᵐ ∑ P[X_j^2 | ℱ_j]` and `L¹` deficit `≤ 2 * τ ^ 3`
  have hv_le_ae : (fun ω ↦ ∑ j ∈ Finset.range N, v j ω) ≤ᵐ[P]
      fun ω ↦ ∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω := by
    have hj_le (j : Fin N) : v j.1 ≤ᵐ[P] P[fun ω' ↦ (X j.1 ω') ^ 2 | ℱ j.1] := by
      have hm_sq := condExp_mono (m := ℱ j.1) (hXhat2_int j.1 j.2) (hX_int2 j.1 j.2)
        (.of_forall fun ω ↦ by linarith [(hX_decomp j.1 ω).2, sq_nonneg (X_til j.1 ω)])
      filter_upwards [hv_decomp_ae j.1 j.2, hm_sq] with ω hv hm
      have hm' : P[fun ω' ↦ X_hat j.1 ω' ^ 2 | ℱ j.1] ω ≤
          P[fun ω' ↦ (X j.1 ω') ^ 2 | ℱ j.1] ω := hm
      linarith [hv, sq_nonneg (μ_tr j.1 ω)]
    filter_upwards [eventually_all.mpr hj_le] with ω hω
    exact Finset.sum_le_sum fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
  have hv_diff_int_le :
      ∫ ω, ((∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) -
        ∑ j ∈ Finset.range N, v j ω) ∂P ≤ 2 * τ ^ 3 := by
    have hv_int (j : ℕ) (hj : j < N) : Integrable (v j) P :=
      Integrable.of_bound ((hv_sm j hj).mono (ℱ.le j)).aestronglyMeasurable ((2 * τ) ^ 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hv_bdd j hj ω).1]; exact (hv_bdd j hj ω).2)
    have hce_sum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range N,
        P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) P :=
      integrable_finsetSum (Finset.range N) fun j _ ↦
        integrable_condExp (m := ℱ j) (f := fun ω' ↦ (X j ω') ^ 2)
    have hv_sum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range N, v j ω) P :=
      integrable_finsetSum (Finset.range N) fun j hj ↦ hv_int j (Finset.mem_range.mp hj)
    rw [integral_sub hce_sum_int hv_sum_int,
      integral_finsetSum (Finset.range N) fun j _ ↦
        integrable_condExp (m := ℱ j) (f := fun ω' ↦ (X j ω') ^ 2),
      integral_finsetSum (Finset.range N) fun j hj ↦ hv_int j (Finset.mem_range.mp hj),
      ← Finset.sum_sub_distrib]
    have hj_diff (j : ℕ) (hj : j < N) :
        ∫ ω, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω ∂P - ∫ ω, v j ω ∂P ≤
          2 * τ ^ (-(2 * δ)) * ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P := by
      have hμ2_int : Integrable (fun ω ↦ μ_tr j ω ^ 2) P :=
        Integrable.of_bound (((hμ_sm j).mono (ℱ.le j)).pow 2).aestronglyMeasurable (τ ^ 2)
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hμ_bdd j ω) 2)
      have hv_eq : ∫ ω, v j ω ∂P = ∫ ω, X_hat j ω ^ 2 ∂P - ∫ ω, μ_tr j ω ^ 2 ∂P := by
        rw [integral_congr_ae (hv_decomp_ae j hj),
          integral_sub (integrable_condExp (f := fun ω' ↦ X_hat j ω' ^ 2)) hμ2_int,
          integral_condExp (ℱ.le j)]
      have hX2_eq : ∫ ω, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω ∂P =
          ∫ ω, X_hat j ω ^ 2 ∂P + ∫ ω, X_til j ω ^ 2 ∂P := by
        rw [integral_condExp (ℱ.le j),
          show (fun ω ↦ (X j ω) ^ 2) = fun ω ↦ X_hat j ω ^ 2 + X_til j ω ^ 2 from
            funext fun ω ↦ (hX_decomp j ω).2,
          integral_add (hXhat2_int j hj) (hXtil2_int j hj)]
      have hμ2_le : ∫ ω, μ_tr j ω ^ 2 ∂P ≤ ∫ ω, X_til j ω ^ 2 ∂P := by
        have hae_sq : (fun ω ↦ μ_tr j ω ^ 2) =ᵐ[P] fun ω ↦ |P[X_til j | ℱ j] ω| ^ (2 : ℝ) := by
          filter_upwards [hμ_ae_til j hj] with ω hω
          rw [hω, Real.rpow_two, sq_abs, neg_sq]
        have htil_r2 : Integrable (fun ω ↦ |X_til j ω| ^ (2 : ℝ)) P :=
          (hXtil2_int j hj).congr (.of_forall fun ω ↦ by
            change X_til j ω ^ 2 = |X_til j ω| ^ (2 : ℝ); rw [Real.rpow_two, sq_abs])
        exact (integral_congr_ae hae_sq).trans_le
          (((integral_abs_condExp_rpow_le (m := ℱ j) one_le_two
            ((hXtil_sm j hj).mono (ℱ.le _)) htil_r2).2).trans_eq
            (integral_congr_ae (.of_forall fun ω ↦ by
              change |X_til j ω| ^ (2 : ℝ) = X_til j ω ^ 2; rw [Real.rpow_two, sq_abs])))
      have htil2_le : ∫ ω, X_til j ω ^ 2 ∂P ≤
          τ ^ (-(2 * δ)) * ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P :=
        (integral_mono (hXtil2_int j hj) ((hX_int j hj).const_mul _) fun ω ↦
          (hXtil_tail j ω).2).trans_eq (integral_const_mul _ _)
      linarith
    calc ∑ j ∈ Finset.range N, (∫ ω, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω ∂P - ∫ ω, v j ω ∂P)
        ≤ ∑ j ∈ Finset.range N, (2 * τ ^ (-(2 * δ)) * ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P) :=
          Finset.sum_le_sum fun j hj ↦ hj_diff j (Finset.mem_range.mp hj)
      _ = 2 * τ ^ (-(2 * δ)) * ∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * τ ^ (-(2 * δ)) * τ ^ (3 + 2 * δ) :=
          mul_le_mul_of_nonneg_left hL_le (by positivity)
      _ = 2 * τ ^ 3 := by
          rw [mul_assoc, ← Real.rpow_add hτ,
            show -(2 * δ) + (3 + 2 * δ) = ((3 : ℕ) : ℝ) by ring, Real.rpow_natCast]
  exact ⟨ξ, v, hξ_sm, hξ_bdd, hξ_cond, hv_sm, hv_bdd, hv_cond, hks_tr, hmom_ξ,
    hv_le_ae, hv_diff_int_le⟩

private lemma haeusler_stopped_split_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} {ℱ : Filtration ℕ mΩ} {X ξ v : ℕ → Ω → ℝ} {δ τ : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ)
    (hX_sm : ∀ j < N, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hX_int : ∀ j < N, Integrable (fun ω ↦ |X j ω| ^ (2 + 2 * δ)) P)
    (hL_le : (∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P) ≤ τ ^ (3 + 2 * δ))
    (hM_le : ∫ ω, |(∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^ (1 + δ) ∂P ≤
      τ ^ (3 + 2 * δ))
    (hξ_sm : ∀ j < N, StronglyMeasurable[ℱ (j + 1)] (ξ j))
    (hξ_bdd : ∀ j < N, ∀ ω, |ξ j ω| ≤ 2 * τ)
    (hξ_cond : ∀ j < N, P[ξ j | ℱ j] =ᵐ[P] 0)
    (hv_sm : ∀ j < N, StronglyMeasurable[ℱ j] (v j))
    (hv_bdd : ∀ j < N, ∀ ω, 0 ≤ v j ω ∧ v j ω ≤ (2 * τ) ^ 2)
    (hv_cond : ∀ j < N, P[fun ω ↦ ξ j ω ^ 2 | ℱ j] =ᵐ[P] v j)
    (hmom_ξ : (∑ j ∈ Finset.range N, ∫ ω, |ξ j ω| ^ (2 + 2 * δ) ∂P) ≤
      (2 : ℝ) ^ (3 + 2 * δ) * ∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P)
    (hv_le_ae : (fun ω ↦ ∑ j ∈ Finset.range N, v j ω) ≤ᵐ[P]
      fun ω ↦ ∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω)
    (hv_diff_le : ∫ ω, ((∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) -
      ∑ j ∈ Finset.range N, v j ω) ∂P ≤ 2 * τ ^ 3) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range N, ξ j ω)) (gaussianReal 0 1) ≤
      (haeuslerCleanConst δ ((2 : ℝ) ^ (4 + 2 * δ)) +
        MeasureTheory.burkholderRosenthalConst (2 + 2 * δ) * (1 + (2 : ℝ) ^ (3 + 2 * δ)) +
        discreteBdgConst (2 + 2 * δ) * (2 : ℝ) ^ (1 + δ) + 6) * τ := by
  let B₀ : ℝ := (2 : ℝ) ^ (4 + 2 * δ)
  have hB₀_pos : 0 < B₀ := by dsimp [B₀]; positivity
  let pref : ℕ → Ω → ℝ := fun j ω ↦ ∑ r ∈ Finset.range j, v r ω
  have hpref_sm (j : ℕ) (hj : j ≤ N) : StronglyMeasurable[ℱ j] (pref j) :=
    Finset.stronglyMeasurable_fun_sum _ fun r hr ↦
      (hv_sm r ((Finset.mem_range.mp hr).trans_le hj)).mono (ℱ.mono (Finset.mem_range.mp hr).le)
  let v_tr : ℕ → Ω → ℝ := fun j ω ↦ min (pref (j + 1) ω) 1 - min (pref j ω) 1
  have hvtr_sm (j : ℕ) (hj : j < N) : StronglyMeasurable[ℱ j] (v_tr j) := by
    have hpj := hpref_sm j hj.le; have hvj := hv_sm j hj; let _ : MeasurableSpace Ω := ℱ j
    have hp1 : StronglyMeasurable (pref (j + 1)) := by
      rw [show pref (j + 1) = fun ω ↦ pref j ω + v j ω by ext ω; exact Finset.sum_range_succ _ j]
      exact hpj.add hvj
    exact (hp1.inf stronglyMeasurable_const).sub (hpj.inf stronglyMeasurable_const)
  have hvtr_le (j : ℕ) (hj : j < N) (ω : Ω) : 0 ≤ v_tr j ω ∧ v_tr j ω ≤ v j ω := by
    dsimp only [v_tr]
    have hstep : pref (j + 1) ω = pref j ω + v j ω := Finset.sum_range_succ _ j
    have hv0_nn := (hv_bdd j hj ω).1
    refine ⟨sub_nonneg.mpr (min_le_min_right 1 (by linarith)), ?_⟩
    rcases le_total (pref j ω) 1 with h1 | h1
    · rw [min_eq_left h1]; linarith [min_le_left (pref (j + 1) ω) 1]
    · rw [min_eq_right h1, min_eq_right (by linarith), sub_self]; exact hv0_nn
  let c : ℕ → Ω → ℝ := fun j ω ↦ if v j ω = 0 then 1 else Real.sqrt (v_tr j ω / v j ω)
  have hc_sm (j : ℕ) (hj : j < N) : StronglyMeasurable[ℱ j] (c j) := by
    have hvj := hv_sm j hj; have hvt := hvtr_sm j hj; let _ : MeasurableSpace Ω := ℱ j
    exact stronglyMeasurable_const.piecewise (hvj.measurable (measurableSet_singleton 0))
      (Real.continuous_sqrt.comp_stronglyMeasurable (hvt.div hvj))
  have hc_bdd (j : ℕ) (hj : j < N) (ω : Ω) : 0 ≤ c j ω ∧ c j ω ≤ 1 := by
    dsimp only [c]; split_ifs with hz
    · exact ⟨zero_le_one, le_rfl⟩
    · have hvpos : 0 < v j ω := lt_of_le_of_ne (hv_bdd j hj ω).1 (Ne.symm hz)
      exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ((div_le_one hvpos).mpr (hvtr_le j hj ω).2)⟩
  have hc_sq (j : ℕ) (hj : j < N) (ω : Ω) : c j ω ^ 2 * v j ω = v_tr j ω := by
    dsimp only [c]; split_ifs with hz
    · rw [hz, le_antisymm ((hvtr_le j hj ω).2.trans_eq hz) (hvtr_le j hj ω).1, mul_zero]
    · rw [Real.sq_sqrt (div_nonneg (hvtr_le j hj ω).1 (hv_bdd j hj ω).1), div_mul_cancel₀ _ hz]
  let ξ_tr : ℕ → Ω → ℝ := fun j ω ↦ c j ω * ξ j ω
  let ξ_ex : ℕ → Ω → ℝ := fun j ω ↦ (1 - c j ω) * ξ j ω
  have hmul_cond (g : ℕ → Ω → ℝ) (hg_sm : ∀ j < N, StronglyMeasurable[ℱ j] (g j))
      (hg_bdd : ∀ j < N, ∀ ω, 0 ≤ g j ω ∧ g j ω ≤ 1) (j : ℕ) (hj : j < N) :
      P[fun ω ↦ g j ω * ξ j ω | ℱ j] =ᵐ[P] 0 ∧
      P[fun ω ↦ (g j ω * ξ j ω) ^ 2 | ℱ j] =ᵐ[P] fun ω ↦ g j ω ^ 2 * v j ω := by
    have hξ1_int : Integrable (ξ j) P :=
      Integrable.of_bound ((hξ_sm j hj).mono (ℱ.le _)).aestronglyMeasurable (2 * τ)
        (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hξ_bdd j hj ω))
    have hξ12_int : Integrable (fun ω ↦ ξ j ω ^ 2) P :=
      Integrable.of_bound (((hξ_sm j hj).mono (ℱ.le _)).pow 2).aestronglyMeasurable ((2 * τ) ^ 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hξ_bdd j hj ω) 2)
    refine ⟨(condExp_mul_bdd_left_local (C := 1) (ℱ.le j) (hg_sm j hj)
      (fun ω ↦ by rw [abs_of_nonneg (hg_bdd j hj ω).1]; exact (hg_bdd j hj ω).2) hξ1_int
      (hξ_cond j hj)).trans (.of_forall fun _ ↦ by simp), ?_⟩
    rw [show (fun ω ↦ (g j ω * ξ j ω) ^ 2) = fun ω ↦ (g j ω ^ 2) * ξ j ω ^ 2 by ext ω; ring]
    exact condExp_mul_bdd_left_local (C := 1) (ℱ.le j) ((hg_sm j hj).pow 2)
      (fun ω ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (hg_bdd j hj ω).1 (hg_bdd j hj ω).2) hξ12_int (hv_cond j hj)
  have hvtr_sum (ω : Ω) : ∑ j ∈ Finset.range N, v_tr j ω = min (pref N ω) 1 := by
    dsimp only [v_tr]; rw [Finset.sum_range_sub (fun j ↦ min (pref j ω) 1) N]; simp [pref]
  have h1mc_sm (j : ℕ) (hj : j < N) : StronglyMeasurable[ℱ j] (fun ω ↦ 1 - c j ω) := by
    have hcj := hc_sm j hj; let _ : MeasurableSpace Ω := ℱ j; exact stronglyMeasurable_const.sub hcj
  have h1mc_bdd (j : ℕ) (hj : j < N) (ω : Ω) : 0 ≤ 1 - c j ω ∧ 1 - c j ω ≤ 1 :=
    ⟨sub_nonneg.mpr (hc_bdd j hj ω).2, sub_le_self 1 (hc_bdd j hj ω).1⟩
  have hξ_rpow_int (j : ℕ) (hj : j < N) : Integrable (fun ω ↦ |ξ j ω| ^ (2 + 2 * δ)) P :=
    Integrable.of_bound (((Real.continuous_rpow_const (by positivity)).comp
      continuous_abs).comp_stronglyMeasurable ((hξ_sm j hj).mono (ℱ.le _))).aestronglyMeasurable
      ((2 * τ) ^ (2 + 2 * δ)) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hξ_bdd j hj ω) (by positivity))
  have hmom_tr :
      (∑ j ∈ Finset.range N, ∫ ω, |ξ_tr j ω| ^ (2 + 2 * δ) ∂P) < B₀ * τ ^ (3 + 2 * δ) := by
    have hle_ξ : (∑ j ∈ Finset.range N, ∫ ω, |ξ_tr j ω| ^ (2 + 2 * δ) ∂P) ≤
        ∑ j ∈ Finset.range N, ∫ ω, |ξ j ω| ^ (2 + 2 * δ) ∂P := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hlt := Finset.mem_range.mp hj
      have htr_int : Integrable (fun ω ↦ |ξ_tr j ω| ^ (2 + 2 * δ)) P :=
        Integrable.of_bound (((Real.continuous_rpow_const (by positivity)).comp
          continuous_abs).comp_stronglyMeasurable
          ((((hc_sm j hlt).mono (ℱ.mono (Nat.le_succ j))).mul (hξ_sm j hlt)).mono (ℱ.le _))
          ).aestronglyMeasurable ((2 * τ) ^ (2 + 2 * δ)) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (by positivity)]; dsimp only [ξ_tr]
            rw [abs_mul, abs_of_nonneg (hc_bdd j hlt ω).1]
            exact Real.rpow_le_rpow (by positivity)
              ((mul_le_of_le_one_left (abs_nonneg _) (hc_bdd j hlt ω).2).trans (hξ_bdd j hlt ω))
              (by positivity))
      exact integral_mono htr_int (hξ_rpow_int j hlt) fun ω ↦ by
        dsimp only [ξ_tr]; rw [abs_mul, abs_of_nonneg (hc_bdd j hlt ω).1]
        exact Real.rpow_le_rpow (by positivity)
          (mul_le_of_le_one_left (abs_nonneg _) (hc_bdd j hlt ω).2) (by positivity)
    have hlt_B : (2 : ℝ) ^ (3 + 2 * δ) < B₀ :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
    calc (∑ j ∈ Finset.range N, ∫ ω, |ξ_tr j ω| ^ (2 + 2 * δ) ∂P)
        ≤ (2 : ℝ) ^ (3 + 2 * δ) * ∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P :=
          hle_ξ.trans hmom_ξ
      _ ≤ (2 : ℝ) ^ (3 + 2 * δ) * τ ^ (3 + 2 * δ) :=
          mul_le_mul_of_nonneg_left hL_le (by positivity)
      _ < B₀ * τ ^ (3 + 2 * δ) :=
          mul_lt_mul_of_pos_right hlt_B (Real.rpow_pos_of_pos hτ _)
  obtain ⟨ρ, hρ_prob, W, C_W, _, hW_sm, hW_bdd, hks_pad, hW_var, hW_mom⟩ :=
    rademacher_pad_fractional_spec (d := ξ_tr) (v := v_tr) hδ hτ
      (fun j hj ↦ ((hc_sm j hj).mono (ℱ.mono (Nat.le_succ j))).mul (hξ_sm j hj))
      (fun j hj ω ↦ by
        dsimp only [ξ_tr]; rw [abs_mul, abs_of_nonneg (hc_bdd j hj ω).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hc_bdd j hj ω).2).trans (hξ_bdd j hj ω))
      (fun j hj ↦ (hmul_cond c hc_sm hc_bdd j hj).1) hvtr_sm
      (fun j hj ω ↦ ⟨(hvtr_le j hj ω).1, (hvtr_le j hj ω).2.trans (hv_bdd j hj ω).2⟩)
      (fun j hj ↦ (hmul_cond c hc_sm hc_bdd j hj).2.trans (.of_forall fun ω ↦ hc_sq j hj ω))
      (fun ω ↦ (hvtr_sum ω).trans_le (min_le_right _ _)) hmom_tr
  have hks_clean :
      kolmogorovSmirnovDist
        ((P.prod ρ).map (fun p ↦ (∑ j ∈ Finset.range N, ξ_tr j p.1) + W p))
        (gaussianReal 0 1) ≤ haeuslerCleanConst δ B₀ * τ :=
    hks_pad.trans (haeuslerCleanSup_le hδ hB₀_pos hτ)
  let U_ex : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range N, ξ_ex j ω
  have hξex_sm (j : ℕ) (hj : j < N) : StronglyMeasurable[ℱ (j + 1)] (ξ_ex j) :=
    ((h1mc_sm j hj).mono (ℱ.mono (Nat.le_succ j))).mul (hξ_sm j hj)
  have hξex_bdd (j : ℕ) (hj : j < N) (ω : Ω) : |ξ_ex j ω| ≤ 2 * τ := by
    dsimp only [ξ_ex]; rw [abs_mul, abs_of_nonneg (h1mc_bdd j hj ω).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h1mc_bdd j hj ω).2).trans (hξ_bdd j hj ω)
  have hξex_rpow_int (j : ℕ) (hj : j < N) : Integrable (fun ω ↦ |ξ_ex j ω| ^ (2 + 2 * δ)) P :=
    Integrable.of_bound (((Real.continuous_rpow_const (by positivity)).comp
      continuous_abs).comp_stronglyMeasurable ((hξex_sm j hj).mono (ℱ.le _))).aestronglyMeasurable
      ((2 * τ) ^ (2 + 2 * δ)) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hξex_bdd j hj ω) (by positivity))
  -- Burkholder–Rosenthal tail bound on `U_ex`
  have hUex_tail : P.real {ω | τ < |U_ex ω|} ≤
      MeasureTheory.burkholderRosenthalConst (2 + 2 * δ) * (1 + (2 : ℝ) ^ (3 + 2 * δ)) * τ := by
    have hbr := MeasureTheory.integral_abs_sum_rpow_le_predictable (μ := P) (ℱ := ℱ)
      (by linarith : (2 : ℝ) ≤ 2 + 2 * δ) hξex_sm hξex_rpow_int
      (fun j hj ↦ (hmul_cond _ h1mc_sm h1mc_bdd j hj).1)
    simp only [show (2 + 2 * δ) / 2 = 1 + δ by ring] at hbr
    have hqv_ex_le :
        ∫ ω, |(∑ j ∈ Finset.range N, P[fun ω' ↦ ξ_ex j ω' ^ 2 | ℱ j] ω)| ^ (1 + δ) ∂P ≤
          τ ^ (3 + 2 * δ) := by
      have hi_ex : Integrable
          (fun ω ↦ |(∑ j ∈ Finset.range N, P[fun ω' ↦ ξ_ex j ω' ^ 2 | ℱ j] ω)| ^ (1 + δ)) P := by
        simpa [sub_zero] using integrable_abs_sum_condExp_sq_sub_rpow_local (μ := P)
          (s := Finset.range N) (m := fun j ↦ ℱ j) hδ.le 0
          (fun j hj ↦ ((hξex_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _)).aestronglyMeasurable)
          (fun j hj ↦ hξex_rpow_int j (Finset.mem_range.mp hj))
      have hi_vx : Integrable
          (fun ω ↦ |(∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^ (1 + δ)) P :=
        integrable_abs_sum_condExp_sq_sub_rpow_local (μ := P) (s := Finset.range N)
          (m := fun j ↦ ℱ j) hδ.le 1
          (fun j hj ↦ ((hX_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _)).aestronglyMeasurable)
          (fun j hj ↦ hX_int j (Finset.mem_range.mp hj))
      have hae_ex : ∀ᵐ ω ∂P,
          |(∑ j ∈ Finset.range N, P[fun ω' ↦ ξ_ex j ω' ^ 2 | ℱ j] ω)| ^ (1 + δ) ≤
            |(∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^ (1 + δ) := by
        have hall : ∀ j : Fin N,
            P[fun ω' ↦ ξ_ex j.1 ω' ^ 2 | ℱ j.1] =ᵐ[P] fun ω ↦ (1 - c j.1 ω) ^ 2 * v j.1 ω :=
          fun j ↦ (hmul_cond _ h1mc_sm h1mc_bdd j.1 j.2).2
        filter_upwards [eventually_all.mpr hall, hv_le_ae] with ω hω hpref_vx
        have hsum_eq : ∑ j ∈ Finset.range N, P[fun ω' ↦ ξ_ex j ω' ^ 2 | ℱ j] ω =
            ∑ j ∈ Finset.range N, (1 - c j ω) ^ 2 * v j ω :=
          Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
        have hnn : 0 ≤ ∑ j ∈ Finset.range N, (1 - c j ω) ^ 2 * v j ω :=
          Finset.sum_nonneg fun j hj ↦
            mul_nonneg (sq_nonneg _) (hv_bdd j (Finset.mem_range.mp hj) ω).1
        have hle_pref : ∑ j ∈ Finset.range N, (1 - c j ω) ^ 2 * v j ω ≤
            pref N ω - min (pref N ω) 1 := by
          calc ∑ j ∈ Finset.range N, (1 - c j ω) ^ 2 * v j ω
              ≤ ∑ j ∈ Finset.range N, (v j ω - v_tr j ω) := Finset.sum_le_sum fun j hj ↦ by
                have hlt := Finset.mem_range.mp hj; have hc01 := hc_bdd j hlt ω
                calc (1 - c j ω) ^ 2 * v j ω ≤ (1 - c j ω ^ 2) * v j ω :=
                      mul_le_mul_of_nonneg_right (by nlinarith) (hv_bdd j hlt ω).1
                  _ = v j ω - v_tr j ω := by rw [sub_mul, one_mul, hc_sq j hlt ω]
            _ = pref N ω - min (pref N ω) 1 := by
                rw [Finset.sum_sub_distrib, hvtr_sum ω]
        have hpref_vx' : pref N ω ≤ ∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω :=
          hpref_vx
        have hle_abs : pref N ω - min (pref N ω) 1 ≤
            |(∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| := by
          rcases le_total (pref N ω) 1 with h1 | h1
          · rw [min_eq_left h1, sub_self]; exact abs_nonneg _
          · rw [min_eq_right h1]; exact (by linarith : pref N ω - 1 ≤ _).trans (le_abs_self _)
        rw [hsum_eq, abs_of_nonneg hnn]
        exact Real.rpow_le_rpow hnn (hle_pref.trans hle_abs) (by positivity)
      exact (integral_mono_ae hi_ex hi_vx hae_ex).trans hM_le
    have hsum_ex_le :
        (∑ j ∈ Finset.range N, ∫ ω, |ξ_ex j ω| ^ (2 + 2 * δ) ∂P) ≤
          (2 : ℝ) ^ (3 + 2 * δ) * τ ^ (3 + 2 * δ) := by
      have h1 : (∑ j ∈ Finset.range N, ∫ ω, |ξ_ex j ω| ^ (2 + 2 * δ) ∂P) ≤
          ∑ j ∈ Finset.range N, ∫ ω, |ξ j ω| ^ (2 + 2 * δ) ∂P :=
        Finset.sum_le_sum fun j hj ↦ by
          have hlt := Finset.mem_range.mp hj
          exact integral_mono (hξex_rpow_int j hlt) (hξ_rpow_int j hlt) fun ω ↦ by
            dsimp only [ξ_ex]; rw [abs_mul, abs_of_nonneg (h1mc_bdd j hlt ω).1]
            exact Real.rpow_le_rpow (mul_nonneg (h1mc_bdd j hlt ω).1 (abs_nonneg _))
              (mul_le_of_le_one_left (abs_nonneg _) (h1mc_bdd j hlt ω).2) (by positivity)
      exact (h1.trans hmom_ξ).trans (mul_le_mul_of_nonneg_left hL_le (by positivity))
    have hU_rpow_int : Integrable (fun ω ↦ |U_ex ω| ^ (2 + 2 * δ)) P := by
      have hU_sm : StronglyMeasurable U_ex := Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
        (hξex_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _)
      refine Integrable.of_bound (((Real.continuous_rpow_const (by positivity)).comp
        continuous_abs).comp_stronglyMeasurable hU_sm).aestronglyMeasurable
        ((N * (2 * τ)) ^ (2 + 2 * δ)) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ 2 * τ) fun j hj ↦
          hξex_bdd j (Finset.mem_range.mp hj) ω).trans_eq (by simp))) (by positivity)
    have hU_int_le : ∫ ω, |U_ex ω| ^ (2 + 2 * δ) ∂P ≤
        MeasureTheory.burkholderRosenthalConst (2 + 2 * δ) *
          (1 + (2 : ℝ) ^ (3 + 2 * δ)) * τ ^ (3 + 2 * δ) := by
      have hbr_pos := MeasureTheory.burkholderRosenthalConst_pos (2 + 2 * δ)
      calc ∫ ω, |U_ex ω| ^ (2 + 2 * δ) ∂P
          ≤ MeasureTheory.burkholderRosenthalConst (2 + 2 * δ) *
              (τ ^ (3 + 2 * δ) + (2 : ℝ) ^ (3 + 2 * δ) * τ ^ (3 + 2 * δ)) :=
            hbr.trans (mul_le_mul_of_nonneg_left (add_le_add hqv_ex_le hsum_ex_le) hbr_pos.le)
        _ = _ := by ring
    have hsub : {ω | τ < |U_ex ω|} ⊆ {ω | τ ^ (2 + 2 * δ) ≤ |U_ex ω| ^ (2 + 2 * δ)} :=
      fun ω hω ↦ Real.rpow_le_rpow hτ.le (le_of_lt hω) (by positivity)
    have hm := (mul_meas_ge_le_integral_of_nonneg (μ := P)
      (f := fun ω ↦ |U_ex ω| ^ (2 + 2 * δ)) (.of_forall fun _ ↦ by positivity)
      hU_rpow_int (τ ^ (2 + 2 * δ))).trans hU_int_le
    have hpow_τ : τ ^ (3 + 2 * δ) = τ ^ (2 + 2 * δ) * τ := by
      rw [← Real.rpow_add_one hτ.ne']; congr 1; ring
    rw [hpow_τ] at hm
    exact (measureReal_mono hsub).trans (le_of_mul_le_mul_left
      (hm.trans_eq (by ring)) (Real.rpow_pos_of_pos hτ _))
  -- Conditional BDG + L² deficit tail bound on `W`
  have hW_tail : (P.prod ρ).real {p | τ < |W p|} ≤
      (discreteBdgConst (2 + 2 * δ) * (2 : ℝ) ^ (1 + δ) + 4) * τ := by
    let S_W : Set (Ω × (ℕ → ℝ)) := {p | τ < |W p|}
    have hSW_meas : MeasurableSet S_W :=
      (continuous_abs.comp_stronglyMeasurable hW_sm).measurable measurableSet_Ioi
    have hind_int : Integrable (S_W.indicator (fun _ ↦ (1 : ℝ))) (P.prod ρ) :=
      (integrable_const (1 : ℝ)).indicator hSW_meas
    have hprod_eq : (P.prod ρ).real S_W =
        ∫ ω, (∫ z, S_W.indicator (fun _ ↦ (1 : ℝ)) (ω, z) ∂ρ) ∂P := by
      rw [show (P.prod ρ).real S_W = ∫ p, S_W.indicator (fun _ ↦ (1 : ℝ)) p ∂(P.prod ρ) by
        rw [integral_indicator_const _ hSW_meas, smul_eq_mul, mul_one]]
      exact integral_prod _ hind_int
    let V_X : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω
    let R₀ : Ω → ℝ := fun ω ↦ 1 - min (pref N ω) 1
    let c₁ : ℝ := discreteBdgConst (2 + 2 * δ) * (2 : ℝ) ^ (1 + δ) * (τ ^ (2 + 2 * δ))⁻¹
    let c₂ : ℝ := 2 * (τ ^ 2)⁻¹
    have hsec_ae : ∀ᵐ ω ∂P, ∫ z, S_W.indicator (fun _ ↦ (1 : ℝ)) (ω, z) ∂ρ ≤
        c₁ * |V_X ω - 1| ^ (1 + δ) + c₂ * (V_X ω - pref N ω) := by
      filter_upwards [hv_le_ae] with ω hpref_vx
      have hpref_vx' : pref N ω ≤ V_X ω := hpref_vx
      have hsec_sm : StronglyMeasurable (fun z : ℕ → ℝ ↦ W (ω, z)) :=
        hW_sm.comp_measurable (measurable_const.prodMk measurable_id)
      have hsec_eq : ∫ z, S_W.indicator (fun _ ↦ (1 : ℝ)) (ω, z) ∂ρ =
          ρ.real {z | τ < |W (ω, z)|} := by
        have hind_sec : (fun z : ℕ → ℝ ↦ S_W.indicator (fun _ ↦ (1 : ℝ)) (ω, z)) =
            {z | τ < |W (ω, z)|}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext z; by_cases hz : τ < |W (ω, z)| <;> simp [S_W, hz]
        have hm_sec : MeasurableSet {z : ℕ → ℝ | τ < |W (ω, z)|} :=
          (continuous_abs.comp_stronglyMeasurable hsec_sm).measurable measurableSet_Ioi
        rw [hind_sec, integral_indicator_const _ hm_sec, smul_eq_mul, mul_one]
      rw [hsec_eq]
      have hR₀_eq : 1 - ∑ j ∈ Finset.range N, v_tr j ω = R₀ ω := by rw [hvtr_sum ω]
      have hR₀_nn : 0 ≤ R₀ ω := sub_nonneg.mpr (min_le_right _ _)
      have hterm1_nn : 0 ≤ c₁ * |V_X ω - 1| ^ (1 + δ) := by
        have hbdg_pos := discreteBdgConst_pos (2 + 2 * δ)
        dsimp only [c₁]; positivity
      have hterm2_nn : 0 ≤ c₂ * (V_X ω - pref N ω) :=
        mul_nonneg (by dsimp [c₂]; positivity) (sub_nonneg.mpr hpref_vx')
      rcases le_or_gt (R₀ ω) (2 * |V_X ω - 1|) with hle2 | hgt2
      · have hW_r_int : Integrable (fun z ↦ |W (ω, z)| ^ (2 + 2 * δ)) ρ :=
          Integrable.of_bound (((Real.continuous_rpow_const (by positivity)).comp
            continuous_abs).comp_stronglyMeasurable hsec_sm).aestronglyMeasurable
            (C_W ^ (2 + 2 * δ)) (.of_forall fun z ↦ by
              rw [Real.norm_of_nonneg (by positivity)]
              exact Real.rpow_le_rpow (abs_nonneg _) (hW_bdd (ω, z)) (by positivity))
        have hsub : {z | τ < |W (ω, z)|} ⊆
            {z | τ ^ (2 + 2 * δ) ≤ |W (ω, z)| ^ (2 + 2 * δ)} :=
          fun z hz ↦ Real.rpow_le_rpow hτ.le (le_of_lt hz) (by positivity)
        have hbdg_pos := discreteBdgConst_pos (2 + 2 * δ)
        have hm_rhs : discreteBdgConst (2 + 2 * δ) *
            (1 - ∑ j ∈ Finset.range N, v_tr j ω) ^ (1 + δ) ≤
            discreteBdgConst (2 + 2 * δ) * ((2 : ℝ) ^ (1 + δ) * |V_X ω - 1| ^ (1 + δ)) := by
          rw [hR₀_eq]
          exact mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow hR₀_nn hle2 (by positivity)).trans_eq
              (Real.mul_rpow zero_le_two (abs_nonneg _)))
            hbdg_pos.le
        have hm := (mul_meas_ge_le_integral_of_nonneg (μ := ρ)
          (f := fun z ↦ |W (ω, z)| ^ (2 + 2 * δ)) (.of_forall fun _ ↦ by positivity)
          hW_r_int (τ ^ (2 + 2 * δ))).trans ((hW_mom ω).trans hm_rhs)
        have h1 : ρ.real {z | τ < |W (ω, z)|} ≤ c₁ * |V_X ω - 1| ^ (1 + δ) :=
          (measureReal_mono hsub).trans
            (((le_inv_mul_iff₀ (Real.rpow_pos_of_pos hτ _)).mpr hm).trans_eq
              (by dsimp only [c₁]; ring))
        linarith
      · have hpref_lt1 : pref N ω < 1 := by
          by_contra hge1
          have hR0_0 : R₀ ω = 0 := by dsimp [R₀]; rw [min_eq_right (not_lt.mp hge1), sub_self]
          linarith [abs_nonneg (V_X ω - 1)]
        have hR₀_le_diff : R₀ ω ≤ 2 * (V_X ω - pref N ω) := by
          have hmin_eq : R₀ ω = 1 - pref N ω := by dsimp [R₀]; rw [min_eq_left hpref_lt1.le]
          have habs_ge : 1 - V_X ω ≤ |V_X ω - 1| := by
            rw [abs_sub_comm]; exact le_abs_self _
          linarith
        have hW2_int : Integrable (fun z ↦ W (ω, z) ^ 2) ρ :=
          Integrable.of_bound (hsec_sm.pow 2).aestronglyMeasurable (C_W ^ 2) (.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hW_bdd (ω, z)) 2)
        have hsub : {z | τ < |W (ω, z)|} ⊆ {z | τ ^ 2 ≤ W (ω, z) ^ 2} := fun z hz ↦
          (pow_le_pow_left₀ hτ.le (le_of_lt hz) 2).trans_eq (sq_abs _)
        have hm := (mul_meas_ge_le_integral_of_nonneg (μ := ρ) (f := fun z ↦ W (ω, z) ^ 2)
          (.of_forall fun _ ↦ sq_nonneg _) hW2_int (τ ^ 2)).trans
          ((hW_var ω).trans_le (hR₀_eq.trans_le hR₀_le_diff))
        have h2 : ρ.real {z | τ < |W (ω, z)|} ≤ c₂ * (V_X ω - pref N ω) :=
          (measureReal_mono hsub).trans
            (((le_inv_mul_iff₀ (sq_pos_of_pos hτ)).mpr hm).trans_eq
              (by dsimp only [c₂]; ring))
        linarith
    have hi_vx : Integrable (fun ω ↦ |V_X ω - 1| ^ (1 + δ)) P :=
      integrable_abs_sum_condExp_sq_sub_rpow_local (μ := P) (s := Finset.range N) (m := fun j ↦ ℱ j)
        hδ.le 1
        (fun j hj ↦ ((hX_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _)).aestronglyMeasurable)
        (fun j hj ↦ hX_int j (Finset.mem_range.mp hj))
    have hi_diff : Integrable (fun ω ↦ V_X ω - pref N ω) P :=
      (integrable_finsetSum _ fun _ _ ↦ integrable_condExp).sub
        (integrable_finsetSum _ fun j hj ↦ Integrable.of_bound
          ((hv_sm j (Finset.mem_range.mp hj)).mono (ℱ.le j)).aestronglyMeasurable ((2 * τ) ^ 2)
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (hv_bdd j (Finset.mem_range.mp hj) ω).1]
            exact (hv_bdd j (Finset.mem_range.mp hj) ω).2))
    have hm_tot := (integral_mono_ae hind_int.integral_prod_left
      ((hi_vx.const_mul c₁).add (hi_diff.const_mul c₂)) hsec_ae).trans_eq
      ((integral_add (hi_vx.const_mul c₁) (hi_diff.const_mul c₂)).trans
        (by rw [integral_const_mul, integral_const_mul]))
    rw [hprod_eq]
    have ht1 : c₁ * ∫ ω, |V_X ω - 1| ^ (1 + δ) ∂P ≤
        discreteBdgConst (2 + 2 * δ) * (2 : ℝ) ^ (1 + δ) * τ := by
      have hbdg_pos := discreteBdgConst_pos (2 + 2 * δ)
      calc c₁ * ∫ ω, |V_X ω - 1| ^ (1 + δ) ∂P
          ≤ c₁ * τ ^ (3 + 2 * δ) :=
            mul_le_mul_of_nonneg_left hM_le (by dsimp [c₁]; positivity)
        _ = discreteBdgConst (2 + 2 * δ) * (2 : ℝ) ^ (1 + δ) *
              ((τ ^ (2 + 2 * δ))⁻¹ * τ ^ (3 + 2 * δ)) := by dsimp [c₁]; ring
        _ = discreteBdgConst (2 + 2 * δ) * (2 : ℝ) ^ (1 + δ) * τ := by
            congr 1; rw [← Real.rpow_neg hτ.le, ← Real.rpow_add hτ,
              show -(2 + 2 * δ) + (3 + 2 * δ) = (1 : ℝ) by ring, Real.rpow_one]
    have ht2 : c₂ * ∫ ω, (V_X ω - pref N ω) ∂P ≤ 4 * τ := by
      calc c₂ * ∫ ω, (V_X ω - pref N ω) ∂P
          ≤ c₂ * (2 * τ ^ 3) := mul_le_mul_of_nonneg_left hv_diff_le (by dsimp [c₂]; positivity)
        _ = 4 * τ := by dsimp [c₂]; field_simp [hτ.ne']; ring
    linarith
  -- Combine `∑ ξ_tr + W` and `U_ex - W` on `P.prod ρ`
  have hmap_sum : P.map (fun ω ↦ ∑ j ∈ Finset.range N, ξ j ω) =
      (P.prod ρ).map (fun p ↦ ((∑ j ∈ Finset.range N, ξ_tr j p.1) + W p) +
        (U_ex p.1 - W p)) := by
    nth_rw 1 [← (measurePreserving_fst (μ := P) (ν := ρ)).map_eq]
    rw [Measure.map_map (Finset.measurable_sum _ fun j hj ↦
      ((hξ_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _)).measurable) measurable_fst]
    congr 1; ext p; simp only [Function.comp_apply, U_ex, ξ_tr, ξ_ex]
    have hsplit : ∑ j ∈ Finset.range N, ξ j p.1 =
        (∑ j ∈ Finset.range N, c j p.1 * ξ j p.1) +
          ∑ j ∈ Finset.range N, (1 - c j p.1) * ξ j p.1 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hZ_aem : AEMeasurable (fun p : Ω × (ℕ → ℝ) ↦ (∑ j ∈ Finset.range N, ξ_tr j p.1) + W p)
      (P.prod ρ) :=
    ((Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      ((((hc_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _)).mul
        ((hξ_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _))).comp_measurable
          measurable_fst)).add hW_sm).aemeasurable
  have hU_aem : AEMeasurable (fun p : Ω × (ℕ → ℝ) ↦ U_ex p.1 - W p) (P.prod ρ) :=
    (((Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hξex_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _)).comp_measurable
        measurable_fst).sub hW_sm).aemeasurable
  have hpert := kolmogorovSmirnovDist_map_add_gaussianReal_le hZ_aem hU_aem
    (show 0 < 2 * τ by positivity)
  rw [← hmap_sum] at hpert
  have hdiff_tail : (P.prod ρ).real {p | 2 * τ < |U_ex p.1 - W p|} ≤
      P.real {ω | τ < |U_ex ω|} + (P.prod ρ).real {p | τ < |W p|} := by
    have hsub : {p : Ω × (ℕ → ℝ) | 2 * τ < |U_ex p.1 - W p|} ⊆
        (Prod.fst ⁻¹' {ω : Ω | τ < |U_ex ω|}) ∪ {p | τ < |W p|} := fun p hp ↦ by
      have htri : |U_ex p.1 - W p| ≤ |U_ex p.1| + |W p| := abs_sub _ _
      have hgt : 2 * τ < |U_ex p.1 - W p| := hp
      by_contra hnot
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      have h1 : |U_ex p.1| ≤ τ := hnot.1
      have h2 : |W p| ≤ τ := hnot.2
      linarith
    have hU_meas : MeasurableSet {ω : Ω | τ < |U_ex ω|} :=
      (continuous_abs.comp_stronglyMeasurable
        (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
          (hξex_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _))).measurable measurableSet_Ioi
    have hpre_eq : (P.prod ρ).real (Prod.fst ⁻¹' {ω : Ω | τ < |U_ex ω|}) =
        P.real {ω : Ω | τ < |U_ex ω|} := by
      rw [← map_measureReal_apply measurable_fst hU_meas,
        (measurePreserving_fst (μ := P) (ν := ρ)).map_eq]
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_eq (by rw [hpre_eq])
  have hpi1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt zero_le_one (by positivity), one_pow]; linarith [Real.two_le_pi]
  have hdiv2 : (2 * τ) / Real.sqrt (2 * Real.pi) ≤ 2 * τ := div_le_self (by positivity) hpi1
  calc kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range N, ξ j ω)) (gaussianReal 0 1)
      ≤ haeuslerCleanConst δ B₀ * τ + 2 * τ +
          (P.real {ω | τ < |U_ex ω|} + (P.prod ρ).real {p | τ < |W p|}) := by
        linarith [hpert, hks_clean, hdiff_tail]
    _ ≤ (haeuslerCleanConst δ B₀ +
          MeasureTheory.burkholderRosenthalConst (2 + 2 * δ) * (1 + (2 : ℝ) ^ (3 + 2 * δ)) +
          discreteBdgConst (2 + 2 * δ) * (2 : ℝ) ^ (1 + δ) + 6) * τ := by
        linarith [hUex_tail, hW_tail]


/-- **Explicit Haeusler Martingale Berry–Esséen Bound**: for every `0 < δ`, any adapted centered
martingale difference sequence `(X j)_{0 ≤ j < N}` with integrable `(2 + 2 * δ)`-moments satisfies
Haeusler's Kolmogorov–Smirnov normal approximation inequality with explicit constant
`haeuslerUniversalConst δ`. -/
theorem kolmogorovSmirnovDist_haeusler_martingale_le.{u} {δ : ℝ} (hδ : 0 < δ)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX_sm : ∀ j < N, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hX_int : ∀ j < N, Integrable (fun ω ↦ |X j ω| ^ (2 + 2 * δ)) P)
    (hX_mart : ∀ j < N, P[X j | ℱ j] =ᵐ[P] 0) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range N, X j ω)) (gaussianReal 0 1) ≤
      haeuslerUniversalConst δ *
        ((∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P) +
          ∫ ω, |(∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^
            (1 + δ) ∂P) ^ (1 / (3 + 2 * δ)) := by
  set L : ℝ := ∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P
  set M : ℝ := ∫ ω, |(∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^ (1 + δ) ∂P
  set Λ : ℝ := L + M
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ by positivity
  have hΛ_pos : 0 < Λ := haeusler_lambda_pos P hX_int
  set τ : ℝ := Λ ^ (1 / (3 + 2 * δ))
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hΛ_pos _
  have hτ_pow : τ ^ (3 + 2 * δ) = Λ := by
    dsimp only [τ]
    rw [← Real.rpow_mul hΛ_pos.le, one_div_mul_cancel (by positivity : 3 + 2 * δ ≠ 0),
      Real.rpow_one]
  rcases le_or_gt (1 / 4 : ℝ) τ with hlarge | _
  · have hC_ge4 : 4 ≤ haeuslerUniversalConst δ := by
      dsimp only [haeuslerUniversalConst]
      have h1 := haeuslerCleanConst_pos δ ((2 : ℝ) ^ (4 + 2 * δ))
      have h2 := MeasureTheory.burkholderRosenthalConst_pos (2 + 2 * δ)
      have h3 := discreteBdgConst_pos (2 + 2 * δ)
      have h2m : 0 ≤ MeasureTheory.burkholderRosenthalConst (2 + 2 * δ) *
          (1 + (2 : ℝ) ^ (3 + 2 * δ)) := by positivity
      have h3m : 0 ≤ discreteBdgConst (2 + 2 * δ) * (2 : ℝ) ^ (1 + δ) := by positivity
      linarith
    calc kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range N, X j ω)) (gaussianReal 0 1)
        ≤ 1 := kolmogorovSmirnovDist_le_one _ _
      _ = 4 * (1 / 4 : ℝ) := by norm_num
      _ ≤ haeuslerUniversalConst δ * τ :=
          mul_le_mul hC_ge4 hlarge (by positivity) (haeuslerUniversalConst_pos δ).le
  · obtain ⟨ξ, v, hξ_sm, hξ_bdd, hξ_cond, hv_sm, hv_bdd, hv_cond, hks_tr, hmom_ξ,
        hv_le_ae, hv_diff_le⟩ :=
      haeusler_truncation_spec P hδ hτ_pos hX_sm hX_int hX_mart (by linarith [hτ_pow, hM_nn])
    have hks_sp := haeusler_stopped_split_bound P hδ hτ_pos hX_sm hX_int
      (by linarith [hτ_pow, hM_nn]) (by linarith [hτ_pow, hL_nn])
      hξ_sm hξ_bdd hξ_cond hv_sm hv_bdd hv_cond hmom_ξ hv_le_ae hv_diff_le
    refine (hks_tr.trans (add_le_add hks_sp le_rfl)).trans ?_
    dsimp only [haeuslerUniversalConst]
    linarith [hτ_pos]

end Stage1Reduction

/-! ### Fair-coin non-vacuity witness -/

section Witness

/-- Non-vacuity witness on `Bool` for
`ProbabilityTheory.kolmogorovSmirnovDist_haeusler_martingale_le` at `N = 1` and `δ = 1`. -/
theorem exists_nontrivial_stage1Reduction_bool :
    ∃ (ν : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure ν ∧
      (∃ b₁ b₂ : Bool, X 0 b₁ ≠ X 0 b₂) ∧
      (∀ j < 1, ν[X j | ℱ j] =ᵐ[ν] 0) ∧
      0 < kolmogorovSmirnovDist (ν.map (fun ω ↦ ∑ j ∈ Finset.range 1, X j ω))
        (gaussianReal 0 1) ∧
      kolmogorovSmirnovDist (ν.map (fun ω ↦ ∑ j ∈ Finset.range 1, X j ω)) (gaussianReal 0 1) ≤
        haeuslerUniversalConst 1 *
          ((∑ j ∈ Finset.range 1, ∫ ω, |X j ω| ^ (2 + 2 * (1 : ℝ)) ∂ν) +
            ∫ ω, |(∑ j ∈ Finset.range 1, ν[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^
              (1 + (1 : ℝ)) ∂ν) ^ (1 / (3 + 2 * (1 : ℝ))) := by
  let ν : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hprob : IsProbabilityMeasure ν := ⟨by simp [ν, ← two_mul, ENNReal.mul_inv_cancel]⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n ↦ if n = 0 then ⊥ else ⊤
      mono' := fun i j _ ↦ by
        dsimp only; split_ifs with h1 h2
        · exact le_rfl
        · exact bot_le
        · omega
        · exact le_rfl
      le' := fun n ↦ by
        split_ifs
        · exact bot_le
        · exact le_rfl }
  let X : ℕ → Bool → ℝ := fun n b ↦ if n = 0 then (if b then 1 else -1) else 0
  have hsm : ∀ j < 1, StronglyMeasurable[ℱ (j + 1)] (X j) := fun j _ ↦ by
    have htop : ℱ (j + 1) = ⊤ := by simp [ℱ]
    rw [htop]; exact StronglyMeasurable.of_discrete
  have hint : ∀ j < 1, Integrable (fun ω ↦ |X j ω| ^ (2 + 2 * (1 : ℝ))) ν := fun _ _ ↦
    Integrable.of_finite
  have hmart : ∀ j < 1, ν[X j | ℱ j] =ᵐ[ν] 0 := fun j hj ↦ by
    obtain rfl := Nat.lt_one_iff.mp hj
    change ν[X 0 | ⊥] =ᵐ[ν] 0; rw [condExp_bot]
    have h0 : ∫ b, X 0 b ∂ν = 0 := by
      rw [integral_fintype .of_finite, Fintype.sum_bool]
      simp [ν, X, Measure.real_def]
    rw [h0]; exact EventuallyEq.rfl
  have hpos : 0 < kolmogorovSmirnovDist (ν.map (fun ω ↦ ∑ j ∈ Finset.range 1, X j ω))
      (gaussianReal 0 1) := by
    have hcdf_map0 : cdf (ν.map (fun ω ↦ ∑ j ∈ Finset.range 1, X j ω)) (1 / 2) = 1 / 2 := by
      rw [cdf_eq_real, map_measureReal_apply (Measurable.of_discrete) measurableSet_Iic]
      have hpre : ((fun ω : Bool ↦ ∑ j ∈ Finset.range 1, X j ω) ⁻¹' Set.Iic (1 / 2 : ℝ)) =
          {false} := by ext b; cases b <;> simp [X] <;> norm_num
      rw [hpre]; simp [ν, Measure.real_def]
    have hcdf_g_gt : 1 / 2 < cdf (gaussianReal 0 1) (1 / 2) := by
      rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
    have hle := abs_cdf_sub_le_kolmogorovSmirnovDist
      (ν.map (fun ω ↦ ∑ j ∈ Finset.range 1, X j ω)) (gaussianReal 0 1) (1 / 2)
    rw [hcdf_map0] at hle
    have : 0 < |1 / 2 - cdf (gaussianReal 0 1) (1 / 2)| := abs_pos.mpr (by linarith)
    linarith
  exact ⟨ν, ℱ, X, inferInstance, hprob, ⟨true, false, by simp [X]; norm_num⟩, hmart, hpos,
    kolmogorovSmirnovDist_haeusler_martingale_le one_pos ν 1 ℱ X hsm hint hmart⟩

end Witness

end ProbabilityTheory

end
