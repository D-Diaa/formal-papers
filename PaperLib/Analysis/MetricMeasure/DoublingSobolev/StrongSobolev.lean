module

public import PaperLib.Analysis.MetricMeasure.DoublingSobolev.WeakSobolev

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Strong `(1, ν / (ν - 1))` and Saloff-Coste `(2, 2ν / (ν - 2))` Sobolev Inequalities on Balls

This module builds on `PaperLib.Analysis.MetricMeasure.DoublingSobolev.WeakSobolev` to establish
the strong `(1, ν / (ν - 1))` Sobolev inequality via Maz'ya dyadic truncations, the local
Saloff-Coste `(2, 2ν / (ν - 2))` Sobolev inequality via smooth power substitutions and height
cutoffs, and a concrete non-vacuity witness on `(ℝ, volume)`.

## Main declarations

* `MeasureTheory.strongSobolevOneConst`, `MeasureTheory.strongSobolevOneConst_def`,
  `MeasureTheory.strongSobolevOneConst_pos`,
  `MeasureTheory.strong_sobolev_one_of_doubling_poincare`: strong `(1, ν / (ν - 1))` Sobolev
  inequality on `Metric.ball z R` via Maz'ya dyadic truncation.
* `MeasureTheory.saloffCosteSobolevConst`, `MeasureTheory.saloffCosteSobolevConst_def`,
  `MeasureTheory.saloffCosteSobolevConst_pos`,
  `MeasureTheory.saloffCoste_sobolev_ball_of_doubling_poincare`,
  `MeasureTheory.exists_saloffCoste_sobolev_ball_const`: strong `(2, 2ν / (ν - 2))` Saloff-Coste
  Sobolev inequality on `Metric.ball z R` with a uniform constant independent of `X, μ, z, R, f, g`.
* `MeasureTheory.exists_saloffCoste_sobolev_witness_real`: concrete non-vacuity witness on
  `(ℝ, volume)` showing all hypotheses hold simultaneously with strictly positive `L^q` average.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff

namespace MeasureTheory

section StrongHelpers

private lemma geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, q ^ j ≤ 1 / (1 - q) := by
  rw [geom_sum_eq hq1.ne, show (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) by
    rw [← neg_div_neg_eq]; ring_nf]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 n]) (sub_pos.mpr hq1).le

private lemma finset_sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, a i ^ p ≤ (∑ i ∈ s, a i) ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt, Finset.sum_insert hjt]
    have ht : ∀ i ∈ t, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    exact (add_le_add_right (ih ht) _).trans
      (Real.add_rpow_le_rpow_add (ha j (Finset.mem_insert_self j t)) (Finset.sum_nonneg ht) hp)

variable {X : Type*} [MeasurableSpace X]

private lemma measure_ball_ne_zero_and_ne_top {μ : Measure X} {s : Set X} (hs : 0 < μ.real s) :
    μ s ≠ 0 ∧ μ s ≠ ⊤ :=
  ⟨fun h0 ↦ by simp [Measure.real, h0] at hs, fun htop ↦ by simp [Measure.real, htop] at hs⟩

private lemma measure_real_ball_le_of_subset {μ : Measure X} {s t : Set X}
    (hst : s ⊆ t) (ht : μ t ≠ ⊤) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono ht (measure_mono hst)

private lemma setAverage_nonneg_of_nonneg {μ : Measure X} {s : Set X} {h : X → ℝ}
    (hs : MeasurableSet s) (hh : ∀ y, 0 ≤ h y) : 0 ≤ ⨍ y in s, h y ∂μ := by
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (setIntegral_nonneg hs fun y _ ↦ hh y)

private lemma setAverage_mono_ae {μ : Measure X} {s : Set X} {u v : X → ℝ}
    (hu : IntegrableOn u s μ) (hv : IntegrableOn v s μ) (huv : ∀ y, u y ≤ v y) :
    ⨍ y in s, u y ∂μ ≤ ⨍ y in s, v y ∂μ := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono hu hv huv)
    (inv_nonneg.mpr (@measureReal_nonneg _ _ μ s))

private lemma integrableOn_mul_of_le_const {μ : Measure X} {s : Set X} {φ g : X → ℝ}
    (hg_int : IntegrableOn g s μ) (hφ_meas : AEStronglyMeasurable φ (μ.restrict s))
    (hφ_nn : ∀ y, 0 ≤ φ y) {C : ℝ} (hφ_le : ∀ y, φ y ≤ C) (hg_nn : ∀ y, 0 ≤ g y) :
    IntegrableOn (fun y ↦ φ y * g y) s μ :=
  Integrable.mono' (hg_int.const_mul C) (hφ_meas.mul hg_int.1)
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hφ_nn y) (hg_nn y))]
      exact mul_le_mul_of_nonneg_right (hφ_le y) (hg_nn y))

private lemma integrableOn_and_setAverage_rpow_le_of_smoothCutoff [TopologicalSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {s : Set X} (hs_pos : 0 < μ.real s)
    {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M) {f : X → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ x, 0 ≤ f x)
    (hbound : ∀ n : ℕ, ⨍ y in s, smoothCutoff (n + 1 : ℝ) (f y) ^ p ∂μ ≤ M) :
    IntegrableOn (fun y ↦ f y ^ p) s μ ∧ ⨍ y in s, f y ^ p ∂μ ≤ M := by
  have hs_top : μ s ≠ ⊤ := (measure_ball_ne_zero_and_ne_top hs_pos).2
  let fn : ℕ → X → ℝ := fun n x ↦ smoothCutoff (n + 1 : ℝ) (f x)
  have hfn_int : ∀ n, IntegrableOn (fun y ↦ fn n y ^ p) s μ := fun n ↦
    integrableOn_of_le_const hs_top
      ((((smoothCutoff_contDiff (n + 1 : ℝ)).continuous.comp hf_cont).rpow_const
        fun _ ↦ Or.inr hp.le).aestronglyMeasurable)
      (fun x ↦ Real.rpow_nonneg (smoothCutoff_nonneg (hf_nn x)) p)
      (fun x ↦ Real.rpow_le_rpow (smoothCutoff_nonneg (hf_nn x))
        (smoothCutoff_le_two_mul (by positivity) (hf_nn x)) hp.le)
  have hmono : ∀ x, Monotone (fun n ↦ ENNReal.ofReal (fn n x ^ p)) := fun x a b hab ↦
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (smoothCutoff_nonneg (hf_nn x))
      (smoothCutoff_mono_param (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hab 1) (hf_nn x)) hp.le)
  have htend : ∀ x, Tendsto (fun n ↦ ENNReal.ofReal (fn n x ^ p)) atTop
      (𝓝 (ENNReal.ofReal (f x ^ p))) := fun x ↦ by
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge (f x)
    refine tendsto_atTop_of_eventually_const (i₀ := N₁) fun n hn ↦ ?_
    congr 2; exact smoothCutoff_eq_self (by positivity) (hf_nn x)
      (hN₁.trans (by exact_mod_cast Nat.le_succ_of_le hn))
  have hlint_le : ∫⁻ x in s, ENNReal.ofReal (f x ^ p) ∂μ ≤ ENNReal.ofReal (M * μ.real s) := by
    refine le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone (μ := μ.restrict s)
      (fun n ↦ (hfn_int n).aemeasurable.ennreal_ofReal) (Filter.Eventually.of_forall hmono)
      (Filter.Eventually.of_forall htend)) (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hfn_int n)
      (Filter.Eventually.of_forall fun y ↦ Real.rpow_nonneg (smoothCutoff_nonneg (hf_nn y)) p)]
    have hm := mul_le_mul_of_nonneg_left (hbound n) hs_pos.le
    rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ hs_pos.ne', mul_comm] at hm
    exact ENNReal.ofReal_le_ofReal hm
  have hfp_int : IntegrableOn (fun y ↦ f y ^ p) s μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((hf_cont.rpow_const fun _ ↦ Or.inr hp.le).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ Real.rpow_nonneg (hf_nn y) p)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint_le)
  have hint_le : ∫ y in s, f y ^ p ∂μ ≤ M * μ.real s := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM hs_pos.le),
      ofReal_integral_eq_lintegral_ofReal hfp_int
        (Filter.Eventually.of_forall fun y ↦ Real.rpow_nonneg (hf_nn y) p)]
    exact hlint_le
  refine ⟨hfp_int, ?_⟩
  rw [setAverage_eq, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hs_pos.le)).trans_eq
    (by field_simp [hs_pos.ne'])

end StrongHelpers

section MetricDefs

/-- Local doubling and relative volume lower bound package on balls around `z` at scale `R`
(strictly private abbreviation used internally to keep helper signatures concise). -/
private def LocalVolHyp {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (z : X) (R ν C_D C_L : ℝ) : Prop :=
  0 < μ.real (Metric.ball z R) ∧ μ (Metric.ball z (6 * R)) ≠ ⊤ ∧
  (∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R → 0 < μ.real (Metric.ball x r)) ∧
  (∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R →
    μ.real (Metric.ball x (2 * r)) ≤ C_D * μ.real (Metric.ball x r)) ∧
  (∀ x ∈ Metric.ball z (2 * R), ∀ r, 0 < r → r ≤ 2 * R →
    C_L * (r / R) ^ ν * μ.real (Metric.ball z R) ≤ μ.real (Metric.ball x r))

private def SmoothPoincareHyp {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (z : X) (R C_P : ℝ) (f g : X → ℝ) : Prop :=
  ∀ T : ℝ → ℝ, ContDiff ℝ 1 T → (∀ t, 0 ≤ deriv T t) → T 0 = 0 →
    ∀ x ∈ Metric.ball z R, ∀ r, 0 < r → r ≤ 2 * R →
      ⨍ y in Metric.ball x r, |T (f y) - ⨍ w in Metric.ball x r, T (f w) ∂μ| ∂μ ≤
        C_P * r * ⨍ y in Metric.ball x (2 * r), deriv T (f y) * g y ∂μ

end MetricDefs

/-! ### 4. Strong `(1, ν / (ν - 1))` Sobolev Inequality via Maz'ya Dyadic Truncation
(`thm:ds-strong-sobolev-one`) -/

section StrongSobolevOne

/-- Explicit constant in the strong `(1, ν / (ν - 1))` Sobolev inequality on balls, depending
only on `ν`, `C_D`, `C_L`, and `C_P`. -/
noncomputable def strongSobolevOneConst (ν C_D C_L C_P : ℝ) : ℝ :=
  32 * weakSobolevOneConst ν C_D C_L C_P

/-- Definitional unfolding of `MeasureTheory.strongSobolevOneConst`. -/
@[simp]
theorem strongSobolevOneConst_def (ν C_D C_L C_P : ℝ) :
    strongSobolevOneConst ν C_D C_L C_P = 32 * weakSobolevOneConst ν C_D C_L C_P := rfl

/-- The strong `(1, ν / (ν - 1))` Sobolev constant is strictly positive. -/
theorem strongSobolevOneConst_pos (ν C_D C_L C_P : ℝ) :
    0 < strongSobolevOneConst ν C_D C_L C_P :=
  mul_pos (by norm_num) (weakSobolevOneConst_pos ν C_D C_L C_P)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma poincare_comp_smoothCutoff {μ : Measure X} {z : X} {R C_P M : ℝ}
    (hCP : 0 < C_P) (hM : 0 < M) {f g : X → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_diff : SmoothPoincareHyp μ z R C_P f g)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_supp : ∀ x ∉ Metric.ball z R, g x = 0)
    (hg_int : IntegrableOn g (Metric.ball z R) μ) :
    SmoothPoincareHyp μ z R C_P (fun y ↦ smoothCutoff M (f y)) g := by
  intro T hT_cd hT_nn hT0 x hx r hr_pos hr_le
  let S : ℝ → ℝ := T ∘ smoothCutoff M
  have hMC1 : ContDiff ℝ 1 (smoothCutoff M) := (smoothCutoff_contDiff M).of_le (by simp)
  have hS_cd : ContDiff ℝ 1 S := hT_cd.comp hMC1
  have hS_deriv : ∀ t, deriv S t = deriv T (smoothCutoff M t) * deriv (smoothCutoff M) t :=
    fun t ↦ deriv_comp t (hT_cd.differentiable one_ne_zero _) (hMC1.differentiable one_ne_zero _)
  have hS_nn : ∀ t, 0 ≤ deriv S t := fun t ↦ by
    rw [hS_deriv t]; exact mul_nonneg (hT_nn _) (deriv_smoothCutoff_bounds M t).1
  refine (hf_diff S hS_cd hS_nn (by simp [S, smoothCutoff_zero, hT0]) x hx r hr_pos hr_le).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * M)).bddAbove_image
    (hT_cd.continuous_deriv le_rfl).continuousOn
  have hg_sub : IntegrableOn g (Metric.ball x (2 * r)) μ :=
    (integrable_of_integrableOn_ball_supp hg_int hg_supp).integrableOn
  have hint2 := integrableOn_mul_of_le_const hg_sub
    (((hT_cd.continuous_deriv le_rfl).comp (hMC1.continuous.comp hf_cont)).aestronglyMeasurable)
    (fun _ ↦ hT_nn _) (fun y ↦ (hK ⟨smoothCutoff M (f y),
      ⟨smoothCutoff_nonneg (hf_nn y), smoothCutoff_le_two_mul hM (hf_nn y)⟩, rfl⟩).trans
      (le_max_left K 0)) hg_nn
  have hpt : ∀ y, deriv S (f y) * g y ≤ deriv T (smoothCutoff M (f y)) * g y := fun y ↦ by
    rw [hS_deriv (f y)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (hT_nn _) (deriv_smoothCutoff_bounds M (f y)).2) (hg_nn y)
  have hint1 : IntegrableOn (fun y ↦ deriv S (f y) * g y) (Metric.ball x (2 * r)) μ :=
    Integrable.mono' hint2
      ((((hS_cd.continuous_deriv le_rfl).comp hf_cont).aestronglyMeasurable).mul hg_sub.1)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hS_nn _) (hg_nn y))]; exact hpt y)
  exact setAverage_mono_ae hint1 hint2 hpt

private lemma strong_sobolev_one_of_bounded {μ : Measure X} {z : X} {R ν C_D C_L C_P B : ℝ}
    (hR : 0 < R) (hν : 2 < ν) (hCD : 1 ≤ C_D) (hCL : 0 < C_L) (hCP : 0 < C_P)
    (hV : LocalVolHyp μ z R ν C_D C_L)
    {f g : X → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) (hf_bdd : ∀ x, f x ≤ B)
    (hf_supp : ∀ x ∉ Metric.ball z R, f x = 0)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_supp : ∀ x ∉ Metric.ball z R, g x = 0)
    (hg_int : IntegrableOn g (Metric.ball z R) μ) (hf_diff : SmoothPoincareHyp μ z R C_P f g) :
    (⨍ y in Metric.ball z R, f y ^ (ν / (ν - 1)) ∂μ) ^ ((ν - 1) / ν) ≤
      strongSobolevOneConst ν C_D C_L C_P *
        (R * ⨍ y in Metric.ball z R, g y ∂μ + ⨍ y in Metric.ball z R, f y ∂μ) := by
  set p : ℝ := ν / (ν - 1)
  have hν1 : 0 < ν - 1 := by linarith
  have hp_gt1 : 1 < p := (one_lt_div hν1).mpr (by linarith)
  have hp_pos : 0 < p := by linarith
  have hμR_top : μ (Metric.ball z R) ≠ ⊤ := (measure_ball_ne_zero_and_ne_top hV.1).2
  have hf_int : IntegrableOn f (Metric.ball z R) μ :=
    integrableOn_of_le_const hμR_top hf_cont.aestronglyMeasurable hf_nn hf_bdd
  have hfp_int : IntegrableOn (fun y ↦ f y ^ p) (Metric.ball z R) μ :=
    integrableOn_of_le_const hμR_top
      ((hf_cont.rpow_const fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable)
      (fun x ↦ Real.rpow_nonneg (hf_nn x) p)
      (fun x ↦ Real.rpow_le_rpow (hf_nn x) ((hf_bdd x).trans (le_max_left B 0)) hp_pos.le)
  let htrunc := fun k : ℤ ↦
    exists_smooth_truncation (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (lt_add_one k))
  let Tk : ℤ → ℝ → ℝ := fun k ↦ (htrunc k).choose
  have hTk_spec : ∀ k : ℤ, ContDiff ℝ ∞ (Tk k) ∧ (∀ t ≤ (2 : ℝ) ^ k, Tk k t = 0) ∧
      (∀ t ≥ (2 : ℝ) ^ (k + 1), Tk k t = (2 : ℝ) ^ (k + 1) - 2 ^ k) ∧
      (∀ t, 0 ≤ Tk k t ∧ Tk k t ≤ (2 : ℝ) ^ (k + 1) - 2 ^ k) ∧
      (∀ t, 0 ≤ deriv (Tk k) t ∧ deriv (Tk k) t ≤ 4) ∧
      (∀ t ∉ Set.Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), deriv (Tk k) t = 0) :=
    fun k ↦ (htrunc k).choose_spec
  set Cw : ℝ := weakSobolevOneConst ν C_D C_L C_P
  have hCw_pos : 0 < Cw := weakSobolevOneConst_pos ν C_D C_L C_P
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt B
  have hstepN : ∀ N : ℕ, N₀ ≤ N → ⨍ y in Metric.ball z R, f y ^ p ∂μ ≤
      ((2 : ℝ) ^ (-(N : ℤ) + 1)) ^ p +
        (32 * Cw * (R * ⨍ y in Metric.ball z R, g y ∂μ +
          ⨍ y in Metric.ball z R, f y ∂μ)) ^ p := by
    intro N hN
    set J : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let Ek : ℤ → Set X := fun k ↦ {x ∈ Metric.ball z R | (2 : ℝ) ^ (k - 1) < Tk k (f x)}
    have hEk_meas : ∀ k, MeasurableSet (Ek k) := fun k ↦
      measurableSet_ball.inter
        (((hTk_spec k).1.continuous.comp hf_cont).measurable measurableSet_Ioi)
    have hpt_cov : ∀ x ∈ Metric.ball z R, f x ^ p ≤ ((2 : ℝ) ^ (-(N : ℤ) + 1)) ^ p +
        ∑ k ∈ J, (Ek k).indicator (fun _ ↦ (8 : ℝ) ^ p * ((2 : ℝ) ^ (k - 1)) ^ p) x := by
      intro x hx
      rcases le_or_gt (f x) ((2 : ℝ) ^ (-(N : ℤ) + 1)) with hsmall | hbig
      · exact (Real.rpow_le_rpow (hf_nn x) hsmall hp_pos.le).trans (le_add_of_nonneg_right
          (Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x))
      · have hf_lt_pow : f x < (2 : ℝ) ^ ((N : ℤ) + 2) := by
          have h1 : B < (N : ℝ) + 1 := hN₀.trans_le (by exact_mod_cast Nat.le_add_right_of_le hN)
          have h2nat : N + 1 ≤ 2 ^ (N + 2) :=
            (Nat.lt_pow_self (n := N + 1) (by norm_num : 1 < 2)).le.trans
              (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
          have h2 : (N : ℝ) + 1 ≤ (2 : ℝ) ^ ((N : ℤ) + 2) := by
            rw [show ((N : ℤ) + 2) = ((N + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
            exact_mod_cast h2nat
          exact (hf_bdd x).trans_lt (h1.trans_le h2)
        let Sset : Finset ℤ := J.filter (fun k ↦ (2 : ℝ) ^ (k + 1) ≤ f x)
        have hSne : Sset.Nonempty := ⟨-(N : ℤ), Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hbig.le⟩⟩
        let k := Sset.max' hSne
        have hkJ : k ∈ J := (Finset.mem_filter.mp (Finset.max'_mem Sset hSne)).1
        have hk_lo : (2 : ℝ) ^ (k + 1) ≤ f x :=
          (Finset.mem_filter.mp (Finset.max'_mem Sset hSne)).2
        have hk_hi : f x < (2 : ℝ) ^ (k + 2) := by
          by_contra hge; push Not at hge
          have hk_lt_N : k < (N : ℤ) := by
            by_contra hkN; push Not at hkN
            rw [le_antisymm (Finset.mem_Icc.mp hkJ).2 hkN] at hge; linarith
          exact absurd (Finset.le_max' Sset (k + 1) (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hkJ).1], by omega⟩,
              by simpa [add_assoc] using hge⟩)) (by omega)
        have hxEk : x ∈ Ek k := ⟨hx, by
          rw [(hTk_spec k).2.2.1 (f x) hk_lo,
            show (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ k = (2 : ℝ) ^ k by
              rw [zpow_add_one₀ two_ne_zero]; ring]
          exact zpow_lt_zpow_right₀ (by norm_num) (by omega)⟩
        have hfx_le : f x ^ p ≤ (8 : ℝ) ^ p * ((2 : ℝ) ^ (k - 1)) ^ p := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]
          refine Real.rpow_le_rpow (hf_nn x) (hk_hi.le.trans_eq ?_) hp_pos.le
          rw [show k + 2 = (k - 1) + 3 by omega, zpow_add₀ two_ne_zero]; norm_num; ring
        refine (hfx_le.trans ?_).trans (le_add_of_nonneg_left (by positivity))
        rw [(Set.indicator_of_mem hxEk
          (fun _ : X ↦ (8 : ℝ) ^ p * ((2 : ℝ) ^ (k - 1)) ^ p)).symm]
        exact Finset.single_le_sum
          (f := fun j : ℤ ↦ (Ek j).indicator (fun _ ↦ (8 : ℝ) ^ p * ((2 : ℝ) ^ (j - 1)) ^ p) x)
          (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x) hkJ
    have hint_ind : ∀ k ∈ J, IntegrableOn
        (fun x ↦ (Ek k).indicator (fun _ ↦ (8 : ℝ) ^ p * ((2 : ℝ) ^ (k - 1)) ^ p) x)
        (Metric.ball z R) μ := fun k _ ↦
      ((integrable_indicator_iff (hEk_meas k)).mpr (integrableOn_const
        (ne_top_of_le_ne_top hμR_top (measure_mono fun _ hx ↦ hx.1)))).integrableOn
    have hint_rhs : IntegrableOn (fun x ↦ ((2 : ℝ) ^ (-(N : ℤ) + 1)) ^ p +
        ∑ k ∈ J, (Ek k).indicator (fun _ ↦ (8 : ℝ) ^ p * ((2 : ℝ) ^ (k - 1)) ^ p) x)
        (Metric.ball z R) μ :=
      Integrable.add (integrableOn_const hμR_top) (integrable_finsetSum J hint_ind)
    have havg_bound : ⨍ y in Metric.ball z R, f y ^ p ∂μ ≤ ((2 : ℝ) ^ (-(N : ℤ) + 1)) ^ p +
        ∑ k ∈ J, (8 : ℝ) ^ p * ((2 : ℝ) ^ (k - 1)) ^ p *
          (μ.real (Ek k) / μ.real (Metric.ball z R)) := by
      rw [setAverage_eq, smul_eq_mul]
      refine (mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hfp_int hint_rhs measurableSet_ball hpt_cov)
        (inv_nonneg.mpr hV.1.le)).trans_eq ?_
      rw [integral_add (integrableOn_const hμR_top) (integrable_finsetSum J hint_ind),
        setIntegral_const, smul_eq_mul, integral_finsetSum J hint_ind,
        mul_add, inv_mul_cancel_left₀ hV.1.ne', Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [setIntegral_indicator (hEk_meas k),
        Set.inter_eq_right.mpr (fun _ (hx : _ ∈ Ek k) ↦ hx.1),
        setIntegral_const, smul_eq_mul, mul_comm]; ring
    have hTk_cd1 : ∀ k, ContDiff ℝ 1 (Tk k) := fun k ↦ (hTk_spec k).1.of_le (by simp)
    have hint_Tk : ∀ k, IntegrableOn (fun y ↦ Tk k (f y)) (Metric.ball z R) μ := fun k ↦
      integrableOn_of_le_const hμR_top
        (((hTk_spec k).1.continuous.comp hf_cont).aestronglyMeasurable)
        (fun y ↦ ((hTk_spec k).2.2.2.1 (f y)).1) (fun y ↦ ((hTk_spec k).2.2.2.1 (f y)).2)
    have hint_dTk : ∀ k, IntegrableOn (fun y ↦ deriv (Tk k) (f y) * g y)
        (Metric.ball z R) μ := fun k ↦
      integrableOn_mul_of_le_const hg_int
        ((((hTk_cd1 k).continuous_deriv le_rfl).comp hf_cont).aestronglyMeasurable)
        (fun y ↦ ((hTk_spec k).2.2.2.2.1 (f y)).1) (fun y ↦ ((hTk_spec k).2.2.2.2.1 (f y)).2) hg_nn
    have hweak_k : ∀ k ∈ J, ((2 : ℝ) ^ (k - 1)) *
        (μ.real (Ek k) / μ.real (Metric.ball z R)) ^ ((ν - 1) / ν) ≤
        Cw * (R * ⨍ y in Metric.ball z R, (deriv (Tk k) (f y) * g y) ∂μ +
          ⨍ y in Metric.ball z R, Tk k (f y) ∂μ) := fun k _ ↦ by
      have hTk0 : Tk k 0 = 0 := (hTk_spec k).2.1 0 (by positivity)
      exact weak_sobolev_one_of_doubling_poincare hR hν hCD hCL hCP hV.1 hV.2.1 hV.2.2.1
        hV.2.2.2.1 hV.2.2.2.2 ((hTk_spec k).1.continuous.comp hf_cont)
        (fun y ↦ ((hTk_spec k).2.2.2.1 (f y)).1) (fun y hy ↦ by simp [hf_supp y hy, hTk0])
        (hint_Tk k) (fun y ↦ mul_nonneg ((hTk_spec k).2.2.2.2.1 (f y)).1 (hg_nn y))
        (fun y hy ↦ by simp [hg_supp y hy]) (hint_dTk k)
        (hf_diff (Tk k) (hTk_cd1 k) (fun t ↦ ((hTk_spec k).2.2.2.2.1 t).1) hTk0) (by positivity)
    have hsum_rpow : ∑ k ∈ J, (8 : ℝ) ^ p * ((2 : ℝ) ^ (k - 1)) ^ p *
          (μ.real (Ek k) / μ.real (Metric.ball z R)) ≤
        (8 * Cw * ∑ k ∈ J, (R * ⨍ y in Metric.ball z R, (deriv (Tk k) (f y) * g y) ∂μ +
          ⨍ y in Metric.ball z R, Tk k (f y) ∂μ)) ^ p := by
      have hrew : ∀ k ∈ J, (8 : ℝ) ^ p * ((2 : ℝ) ^ (k - 1)) ^ p *
          (μ.real (Ek k) / μ.real (Metric.ball z R)) =
          (8 * (((2 : ℝ) ^ (k - 1)) *
            (μ.real (Ek k) / μ.real (Metric.ball z R)) ^ ((ν - 1) / ν))) ^ p := fun k _ ↦ by
        have hfr_nn : 0 ≤ μ.real (Ek k) / μ.real (Metric.ball z R) :=
          div_nonneg measureReal_nonneg hV.1.le
        rw [Real.mul_rpow (by norm_num) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hfr_nn,
          show ((ν - 1) / ν) * p = 1 by dsimp [p]; field_simp [hν1.ne', (by linarith : ν ≠ 0)],
          Real.rpow_one, mul_assoc]
      have hterm_nn : ∀ k ∈ J, 0 ≤ 8 * ((2 : ℝ) ^ (k - 1) *
          (μ.real (Ek k) / μ.real (Metric.ball z R)) ^ ((ν - 1) / ν)) := fun k _ ↦
        mul_nonneg (by norm_num) (mul_nonneg (by positivity)
          (Real.rpow_nonneg (div_nonneg measureReal_nonneg hV.1.le) _))
      rw [Finset.sum_congr rfl hrew]
      refine (finset_sum_rpow_le_rpow_sum J hterm_nn hp_gt1.le).trans ?_
      refine Real.rpow_le_rpow (Finset.sum_nonneg hterm_nn) ?_ hp_pos.le
      rw [← Finset.mul_sum, mul_assoc, Finset.mul_sum (a := Cw)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hweak_k) (by norm_num)
    have hsum_deriv : ∑ k ∈ J, ⨍ y in Metric.ball z R, (deriv (Tk k) (f y) * g y) ∂μ ≤
        4 * ⨍ y in Metric.ball z R, g y ∂μ := by
      simp_rw [setAverage_eq, smul_eq_mul, ← Finset.mul_sum,
        ← integral_finsetSum J fun k _ ↦ hint_dTk k]
      rw [show 4 * ((μ.real (Metric.ball z R))⁻¹ * ∫ y in Metric.ball z R, g y ∂μ) =
        (μ.real (Metric.ball z R))⁻¹ * ∫ y in Metric.ball z R, (4 * g y) ∂μ by
        rw [integral_const_mul]; ring]
      refine mul_le_mul_of_nonneg_left
        (setIntegral_mono (integrable_finsetSum J fun k _ ↦ hint_dTk k) (hg_int.const_mul 4)
          fun y ↦ ?_) (inv_nonneg.mpr hV.1.le)
      rw [← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (hg_nn y)
      by_cases hne : (J.filter fun k ↦ f y ∈ Set.Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))).Nonempty
      · obtain ⟨k₀, hk₀⟩ := hne
        have hk₀_mem := (Finset.mem_filter.mp hk₀).2
        have heq_sum : ∑ k ∈ J, deriv (Tk k) (f y) = deriv (Tk k₀) (f y) := by
          refine Finset.sum_eq_single k₀ (fun k _ hne' ↦ ?_)
            (fun hk₀J ↦ False.elim (hk₀J (Finset.mem_filter.mp hk₀).1))
          refine (hTk_spec k).2.2.2.2.2 (f y) fun hmem ↦ hne' ?_
          rcases lt_trichotomy k k₀ with hlt | heq | hgt
          · linarith [hmem.2, hk₀_mem.1,
              zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show k + 1 ≤ k₀ by omega)]
          · exact heq
          · linarith [hk₀_mem.2, hmem.1,
              zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show k₀ + 1 ≤ k by omega)]
        rw [heq_sum]; exact ((hTk_spec k₀).2.2.2.2.1 (f y)).2
      · rw [Finset.sum_eq_zero fun k hkJ ↦ (hTk_spec k).2.2.2.2.2 (f y) fun hm ↦
          hne ⟨k, Finset.mem_filter.mpr ⟨hkJ, hm⟩⟩]; norm_num
    have hsum_val : ∑ k ∈ J, ⨍ y in Metric.ball z R, Tk k (f y) ∂μ ≤
        2 * ⨍ y in Metric.ball z R, f y ∂μ := by
      simp_rw [setAverage_eq, smul_eq_mul, ← Finset.mul_sum,
        ← integral_finsetSum J fun k _ ↦ hint_Tk k]
      rw [show 2 * ((μ.real (Metric.ball z R))⁻¹ * ∫ y in Metric.ball z R, f y ∂μ) =
        (μ.real (Metric.ball z R))⁻¹ * ∫ y in Metric.ball z R, (2 * f y) ∂μ by
        rw [integral_const_mul]; ring]
      refine mul_le_mul_of_nonneg_left
        (setIntegral_mono (integrable_finsetSum J fun k _ ↦ hint_Tk k) (hf_int.const_mul 2)
          fun y ↦ ?_) (inv_nonneg.mpr hV.1.le)
      set Jpos := J.filter (fun k ↦ (2 : ℝ) ^ k < f y)
      have hsplitJ : ∑ k ∈ J, Tk k (f y) = ∑ k ∈ Jpos, Tk k (f y) := by
        rw [← Finset.sum_filter_add_sum_filter_not J (fun k ↦ (2 : ℝ) ^ k < f y)]
        have hzero : ∑ k ∈ J.filter (fun k ↦ ¬ (2 : ℝ) ^ k < f y), Tk k (f y) = 0 :=
          Finset.sum_eq_zero fun k hk ↦
            (hTk_spec k).2.1 (f y) (not_lt.mp (Finset.mem_filter.mp hk).2)
        linarith
      rw [hsplitJ]
      by_cases hne : Jpos.Nonempty
      · let k₁ := Jpos.max' hne
        have hk₁_lt : (2 : ℝ) ^ k₁ < f y := (Finset.mem_filter.mp (Finset.max'_mem Jpos hne)).2
        have hinj : Set.InjOn (fun k ↦ (k₁ - k).toNat) (Jpos : Set ℤ) := fun a ha b hb hab ↦ by
          dsimp only at hab; have := Finset.le_max' Jpos a ha; have := Finset.le_max' Jpos b hb
          omega
        have hsub : Jpos.image (fun k ↦ (k₁ - k).toNat) ⊆ Finset.range (2 * N + 1) := fun j hj ↦ by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem Jpos hne)).1
          exact Finset.mem_range.mpr (by omega)
        have hgeom : ∑ k ∈ Jpos, ((1 : ℝ) / 2) ^ (k₁ - k).toNat ≤ 2 := by
          rw [← Finset.sum_image hinj]
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
            ((geom_sum_le_inv_one_sub (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) _).trans_eq
              (by norm_num))
        calc ∑ k ∈ Jpos, Tk k (f y) ≤ ∑ k ∈ Jpos, (2 : ℝ) ^ k := Finset.sum_le_sum fun k _ ↦
              ((hTk_spec k).2.2.2.1 (f y)).2.trans_eq (by rw [zpow_add_one₀ two_ne_zero]; ring)
          _ = (2 : ℝ) ^ k₁ * ∑ k ∈ Jpos, ((1 : ℝ) / 2) ^ (k₁ - k).toNat := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hle : k ≤ k₁ := Finset.le_max' Jpos k hk
              rw [one_div, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
                ← zpow_neg, ← zpow_add₀ two_ne_zero, show k₁ + -(k₁ - k) = k by omega]
          _ ≤ (2 : ℝ) ^ k₁ * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ ≤ 2 * f y := by linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; linarith [hf_nn y]
    have hsum_tot : 8 * Cw * ∑ k ∈ J, (R * ⨍ y in Metric.ball z R, (deriv (Tk k) (f y) * g y) ∂μ +
          ⨍ y in Metric.ball z R, Tk k (f y) ∂μ) ≤
        32 * Cw * (R * ⨍ y in Metric.ball z R, g y ∂μ + ⨍ y in Metric.ball z R, f y ∂μ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left hsum_deriv hR.le,
        setAverage_nonneg_of_nonneg (s := Metric.ball z R) (μ := μ) measurableSet_ball hg_nn,
        setAverage_nonneg_of_nonneg (s := Metric.ball z R) (μ := μ) measurableSet_ball hf_nn]
    have hbase_nn : 0 ≤ 8 * Cw * ∑ k ∈ J,
        (R * ⨍ y in Metric.ball z R, (deriv (Tk k) (f y) * g y) ∂μ +
          ⨍ y in Metric.ball z R, Tk k (f y) ∂μ) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ add_nonneg
        (mul_nonneg hR.le (setAverage_nonneg_of_nonneg measurableSet_ball fun y ↦
          mul_nonneg ((hTk_spec k).2.2.2.2.1 (f y)).1 (hg_nn y)))
        (setAverage_nonneg_of_nonneg measurableSet_ball fun y ↦ ((hTk_spec k).2.2.2.1 (f y)).1))
    exact havg_bound.trans (add_le_add_right
      (hsum_rpow.trans (Real.rpow_le_rpow hbase_nn hsum_tot hp_pos.le)) _)
  have htend_zero : Tendsto (fun N : ℕ ↦ ((2 : ℝ) ^ (-(N : ℤ) + 1)) ^ p) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (2 : ℝ) * ((1 : ℝ) / 2) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (2 : ℝ)
    have h2 : (fun N : ℕ ↦ ((2 : ℝ) ^ (-(N : ℤ) + 1)) ^ p) =
        (fun x : ℝ ↦ x ^ p) ∘ fun N : ℕ ↦ (2 : ℝ) * ((1 : ℝ) / 2) ^ N := by
      funext N; dsimp only [Function.comp_apply]; congr 1
      rw [add_comm, zpow_add₀ two_ne_zero, zpow_one, zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [h2, ← Real.zero_rpow hp_pos.ne']
    exact ((continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).continuousAt.tendsto).comp h1
  have htend_rhs := htend_zero.add (tendsto_const_nhds
    (x := (32 * Cw * (R * ⨍ y in Metric.ball z R, g y ∂μ + ⨍ y in Metric.ball z R, f y ∂μ)) ^ p))
  rw [zero_add] at htend_rhs
  have hpow := Real.rpow_le_rpow
    (setAverage_nonneg_of_nonneg measurableSet_ball fun y ↦ Real.rpow_nonneg (hf_nn y) p)
    (ge_of_tendsto htend_rhs (Filter.eventually_atTop.mpr ⟨N₀, hstepN⟩))
    (show 0 ≤ (ν - 1) / ν from div_nonneg hν1.le (by linarith))
  have hrhs_base_nn : 0 ≤ 32 * Cw *
      (R * ⨍ y in Metric.ball z R, g y ∂μ + ⨍ y in Metric.ball z R, f y ∂μ) :=
    mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg hR.le (setAverage_nonneg_of_nonneg measurableSet_ball hg_nn))
      (setAverage_nonneg_of_nonneg measurableSet_ball hf_nn))
  rwa [← Real.rpow_mul hrhs_base_nn,
    show p * ((ν - 1) / ν) = 1 by dsimp [p]; field_simp [hν1.ne', (by linarith : ν ≠ 0)],
    Real.rpow_one] at hpow

private lemma integrableOn_ball_of_poincare {μ : Measure X} {z : X} {R ν C_D C_L C_P : ℝ}
    (hR : 0 < R) (hν : 2 < ν) (hCD : 1 ≤ C_D) (hCL : 0 < C_L) (hCP : 0 < C_P)
    (hV : LocalVolHyp μ z R ν C_D C_L)
    {f g : X → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x ∉ Metric.ball z R, f x = 0)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_supp : ∀ x ∉ Metric.ball z R, g x = 0)
    (hg_int : IntegrableOn g (Metric.ball z R) μ) (hf_diff : SmoothPoincareHyp μ z R C_P f g) :
    IntegrableOn f (Metric.ball z R) μ := by
  have hμR_top : μ (Metric.ball z R) ≠ ⊤ := (measure_ball_ne_zero_and_ne_top hV.1).2
  let Sk : ℕ → Set X := fun K ↦ {x ∈ Metric.ball z R | f x ≤ K}
  have hSk_union : ⋃ K : ℕ, Sk K = Metric.ball z R := by
    ext x; simp only [Set.mem_iUnion, Sk, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ let ⟨K, hK⟩ := exists_nat_ge (f x); ⟨K, hx, hK⟩⟩
  have htend_meas : Tendsto (fun K ↦ μ.real (Sk K)) atTop (𝓝 (μ.real (Metric.ball z R))) :=
    (ENNReal.continuousAt_toReal hμR_top).tendsto.comp
      (hSk_union ▸ tendsto_measure_iUnion_atTop fun a b hab x hx ↦
        ⟨hx.1, hx.2.trans (by exact_mod_cast hab)⟩)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (htend_meas.eventually
    (Ioi_mem_nhds (half_lt_self hV.1)))
  have hSK₀ : μ.real (Metric.ball z R) / 2 < μ.real (Sk K₀) := hK₀ K₀ le_rfl
  set Gavg : ℝ := ⨍ y in Metric.ball z R, g y ∂μ
  have hG_nn : 0 ≤ Gavg := setAverage_nonneg_of_nonneg measurableSet_ball hg_nn
  set cLarge : ℝ := C_D * C_P / (2 * C_L * (1 - (2 : ℝ) ^ (1 - ν)))
  have hcLarge_pos : 0 < cLarge := div_pos (mul_pos (by linarith) hCP)
    (mul_pos (by positivity)
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))))
  set Cosc : ℝ := 4 * C_D ^ 4 * C_P * (4 * cLarge) ^ (1 / (ν - 1))
  have hCosc_pos : 0 < Cosc := by positivity
  set t₀ : ℝ := 1 + 2 * (C_D * C_P * (3 + 1 / (2 * C_L)) * R * Gavg) +
    (4 * Cosc) ^ ((ν - 1) / ν) * (R * Gavg)
  have ht₀_pos : 0 < t₀ := by positivity
  let fn : ℕ → X → ℝ := fun n x ↦ smoothCutoff (n + 1 : ℝ) (f x)
  have hfn_avg_bound : ∀ n : ℕ, ⨍ y in Metric.ball z R, fn n y ^ (1 : ℝ) ∂μ ≤
      C_D ^ 2 * (K₀ + t₀) := by
    intro n; simp_rw [Real.rpow_one]
    have hfn_cont : Continuous (fn n) := (smoothCutoff_contDiff (n + 1 : ℝ)).continuous.comp hf_cont
    have hfn_nn : ∀ x, 0 ≤ fn n x := fun x ↦ smoothCutoff_nonneg (hf_nn x)
    have hfn_supp : ∀ x ∉ Metric.ball z R, fn n x = 0 := fun x hx ↦ by
      simp [fn, hf_supp x hx, smoothCutoff_zero]
    have hfn_int : IntegrableOn (fn n) (Metric.ball z R) μ :=
      integrableOn_of_le_const hμR_top hfn_cont.aestronglyMeasurable hfn_nn
        (fun x ↦ smoothCutoff_le_two_mul (by positivity) (hf_nn x))
    have hpoinc_n : ∀ x ∈ Metric.ball z R, ∀ r, 0 < r → r ≤ 2 * R →
        ⨍ y in Metric.ball x r, |fn n y - ⨍ w in Metric.ball x r, fn n w ∂μ| ∂μ ≤
          C_P * r * ⨍ y in Metric.ball x (2 * r), g y ∂μ := fun x hx r hr_pos hr_le ↦ by
      simpa [fn, deriv_id'', one_mul] using
        poincare_comp_smoothCutoff hCP (by positivity : (0 : ℝ) < n + 1) hf_cont hf_nn hf_diff
          hg_nn hg_supp hg_int id contDiff_id (fun _ ↦ by simp) rfl x hx r hr_pos hr_le
    set An : Set X :=
      {x ∈ Metric.ball z R | t₀ < |fn n x - ⨍ y in Metric.ball x (2 * R), fn n y ∂μ|}
    have hosc := measure_real_oscillation_gt_le hR hν hCD hCL hCP ht₀_pos
      hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2 hfn_cont hfn_int hfn_supp hg_nn hg_supp hg_int
      hpoinc_n
      (by dsimp [t₀]; linarith [mul_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 4 * Cosc)
        ((ν - 1) / ν)) (mul_nonneg hR.le hG_nn)])
    have hAn_lt : μ.real An < μ.real (Metric.ball z R) / 2 := by
      have hdiv_le : μ.real An / μ.real (Metric.ball z R) ≤ 1 / 4 := by
        refine hosc.trans ?_
        change Cosc * (R * Gavg / t₀) ^ (ν / (ν - 1)) ≤ 1 / 4
        rcases eq_or_lt_of_le hG_nn with hG0 | hG_pos
        · rw [← hG0, mul_zero, zero_div,
            Real.zero_rpow (div_pos (by linarith) (by linarith)).ne', mul_zero]; norm_num
        · have ht_ge : (4 * Cosc) ^ ((ν - 1) / ν) * (R * Gavg) < t₀ := by
            dsimp [t₀]
            linarith [show 0 ≤ 2 * (C_D * C_P * (3 + 1 / (2 * C_L)) * R * Gavg) by positivity]
          have hrat : R * Gavg / t₀ ≤ (4 * Cosc) ^ (-(ν - 1) / ν) := by
            rw [div_le_iff₀ ht₀_pos, show -(ν - 1) / ν = -((ν - 1) / ν) by ring,
              Real.rpow_neg (by positivity)]
            exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mpr ht_ge.le
          have hrpow := Real.rpow_le_rpow (by positivity) hrat
            (div_nonneg (by linarith) (by linarith) : 0 ≤ ν / (ν - 1))
          rw [← Real.rpow_mul (by positivity),
            show (-(ν - 1) / ν) * (ν / (ν - 1)) = -1 by
              field_simp [(by linarith : ν - 1 ≠ 0), (by linarith : ν ≠ 0)],
            Real.rpow_neg_one] at hrpow
          exact (mul_le_mul_of_nonneg_left hrpow hCosc_pos.le).trans_eq
            (by field_simp [hCosc_pos.ne'])
      rw [div_le_iff₀ hV.1] at hdiv_le; linarith [hV.1]
    have hne_inter : (Sk K₀ ∩ Anᶜ).Nonempty := by
      by_contra hempty
      have hsub : Sk K₀ ⊆ An := fun x hx ↦ by by_contra hxAn; exact hempty ⟨x, hx, hxAn⟩
      linarith [measure_real_ball_le_of_subset hsub
        (ne_top_of_le_ne_top hμR_top (measure_mono fun _ hx ↦ hx.1))]
    obtain ⟨x₀, hx₀S, hx₀An⟩ := hne_inter
    have hx₀_osc : |fn n x₀ - ⨍ y in Metric.ball x₀ (2 * R), fn n y ∂μ| ≤ t₀ := by
      by_contra hgt; push Not at hgt; exact hx₀An ⟨hx₀S.1, hgt⟩
    have hfn_x₀ : fn n x₀ ≤ K₀ := (smoothCutoff_le_self (hf_nn x₀)).trans hx₀S.2
    have havg_2R : ⨍ y in Metric.ball x₀ (2 * R), fn n y ∂μ ≤ K₀ + t₀ := by
      linarith [(abs_le.mp hx₀_osc).1]
    have hsub_ball : Metric.ball z R ⊆ Metric.ball x₀ (2 * R) := fun y hy ↦ by
      have hx₀B := hx₀S.1
      rw [Metric.mem_ball] at hy hx₀B ⊢; linarith [dist_triangle y z x₀, dist_comm z x₀]
    have hx₀4 : x₀ ∈ Metric.ball z (4 * R) := Metric.ball_subset_ball (by linarith) hx₀S.1
    have hμ2R_le : μ.real (Metric.ball x₀ (2 * R)) ≤ C_D ^ 2 * μ.real (Metric.ball z R) := by
      have hd1 := hV.2.2.2.1 x₀ hx₀4 R hR (by linarith)
      have hd2 : μ.real (Metric.ball x₀ R) ≤ μ.real (Metric.ball z (2 * R)) :=
        measure_real_ball_le_of_subset (fun y hy ↦ by
          have hx₀B := hx₀S.1; rw [Metric.mem_ball] at hy hx₀B ⊢; linarith [dist_triangle y x₀ z])
          (ne_top_of_le_ne_top hV.2.1 (measure_mono (Metric.ball_subset_ball (by linarith))))
      have hd3 := hV.2.2.2.1 z (Metric.mem_ball_self (by linarith)) R hR (by linarith)
      nlinarith
    have hμ2R_pos := hV.2.2.1 x₀ hx₀4 (2 * R) (by linarith) le_rfl
    have hint_eq : ∫ y in Metric.ball z R, fn n y ∂μ =
        ∫ y in Metric.ball x₀ (2 * R), fn n y ∂μ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hfn_supp,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
          hfn_supp y fun hyR ↦ hy (hsub_ball hyR)]
    have havg_mul : ∫ y in Metric.ball x₀ (2 * R), fn n y ∂μ =
        (⨍ y in Metric.ball x₀ (2 * R), fn n y ∂μ) * μ.real (Metric.ball x₀ (2 * R)) := by
      rw [setAverage_eq, smul_eq_mul]; field_simp [hμ2R_pos.ne']
    rw [setAverage_eq, smul_eq_mul, hint_eq, havg_mul, inv_mul_le_iff₀ hV.1]
    calc (⨍ y in Metric.ball x₀ (2 * R), fn n y ∂μ) * μ.real (Metric.ball x₀ (2 * R))
        ≤ (K₀ + t₀) * μ.real (Metric.ball x₀ (2 * R)) :=
          mul_le_mul_of_nonneg_right havg_2R hμ2R_pos.le
      _ ≤ (K₀ + t₀) * (C_D ^ 2 * μ.real (Metric.ball z R)) :=
          mul_le_mul_of_nonneg_left hμ2R_le (by positivity)
      _ = μ.real (Metric.ball z R) * (C_D ^ 2 * (K₀ + t₀)) := by ring
  simpa [Real.rpow_one] using (integrableOn_and_setAverage_rpow_le_of_smoothCutoff
    hV.1 zero_lt_one (by positivity) hf_cont hf_nn hfn_avg_bound).1

/-- Strong `(1, ν / (ν - 1))` Sobolev inequality on `Metric.ball z R`: under local ball
positivity, volume doubling, relative volume lower bound of dimension `ν > 2`, and the local
`(1, 1)`-Poincaré inequality for smooth monotone compositions `T ∘ f`, any continuous nonnegative
`f` vanishing outside `Metric.ball z R` satisfies the strong `(1, ν / (ν - 1))` Sobolev estimate
with constant `strongSobolevOneConst ν C_D C_L C_P`. -/
theorem strong_sobolev_one_of_doubling_poincare {μ : Measure X} {z : X} {R ν C_D C_L C_P : ℝ}
    (hR : 0 < R) (hν : 2 < ν) (hCD : 1 ≤ C_D) (hCL : 0 < C_L) (hCP : 0 < C_P)
    (hμR_pos : 0 < μ.real (Metric.ball z R)) (hμ6R_top : μ (Metric.ball z (6 * R)) ≠ ⊤)
    (hμ_pos : ∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R → 0 < μ.real (Metric.ball x r))
    (h_doub : ∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R →
      μ.real (Metric.ball x (2 * r)) ≤ C_D * μ.real (Metric.ball x r))
    (h_vol : ∀ x ∈ Metric.ball z (2 * R), ∀ r, 0 < r → r ≤ 2 * R →
      C_L * (r / R) ^ ν * μ.real (Metric.ball z R) ≤ μ.real (Metric.ball x r))
    {f g : X → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x ∉ Metric.ball z R, f x = 0)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_supp : ∀ x ∉ Metric.ball z R, g x = 0)
    (hg_int : IntegrableOn g (Metric.ball z R) μ)
    (hf_diff : ∀ T : ℝ → ℝ, ContDiff ℝ 1 T → (∀ t, 0 ≤ deriv T t) → T 0 = 0 →
      ∀ x ∈ Metric.ball z R, ∀ r, 0 < r → r ≤ 2 * R →
        ⨍ y in Metric.ball x r, |T (f y) - ⨍ w in Metric.ball x r, T (f w) ∂μ| ∂μ ≤
          C_P * r * ⨍ y in Metric.ball x (2 * r), deriv T (f y) * g y ∂μ) :
    (⨍ y in Metric.ball z R, f y ^ (ν / (ν - 1)) ∂μ) ^ ((ν - 1) / ν) ≤
      strongSobolevOneConst ν C_D C_L C_P *
        (R * ⨍ y in Metric.ball z R, g y ∂μ + ⨍ y in Metric.ball z R, f y ∂μ) := by
  have hV : LocalVolHyp μ z R ν C_D C_L := ⟨hμR_pos, hμ6R_top, hμ_pos, h_doub, h_vol⟩
  set p : ℝ := ν / (ν - 1)
  have hν1 : 0 < ν - 1 := by linarith
  have hp_pos : 0 < p := div_pos (by linarith) hν1
  have hμR_top : μ (Metric.ball z R) ≠ ⊤ := (measure_ball_ne_zero_and_ne_top hμR_pos).2
  have hf_int := integrableOn_ball_of_poincare hR hν hCD hCL hCP hV hf_cont hf_nn hf_supp
    hg_nn hg_supp hg_int hf_diff
  let fn : ℕ → X → ℝ := fun n x ↦ smoothCutoff (n + 1 : ℝ) (f x)
  set RHS : ℝ := strongSobolevOneConst ν C_D C_L C_P *
    (R * ⨍ y in Metric.ball z R, g y ∂μ + ⨍ y in Metric.ball z R, f y ∂μ)
  have hRHS_nn : 0 ≤ RHS := mul_nonneg (strongSobolevOneConst_pos ν C_D C_L C_P).le
    (add_nonneg (mul_nonneg hR.le (setAverage_nonneg_of_nonneg measurableSet_ball hg_nn))
      (setAverage_nonneg_of_nonneg measurableSet_ball hf_nn))
  have hfn_bound : ∀ n : ℕ, ⨍ y in Metric.ball z R, fn n y ^ p ∂μ ≤ RHS ^ p := fun n ↦ by
    have hsob := strong_sobolev_one_of_bounded hR hν hCD hCL hCP hV
      ((smoothCutoff_contDiff (n + 1 : ℝ)).continuous.comp hf_cont)
      (fun x ↦ smoothCutoff_nonneg (hf_nn x))
      (fun x ↦ smoothCutoff_le_two_mul (by positivity) (hf_nn x))
      (fun x hx ↦ by simp [hf_supp x hx, smoothCutoff_zero]) hg_nn hg_supp hg_int
      (poincare_comp_smoothCutoff hCP (by positivity) hf_cont hf_nn hf_diff hg_nn hg_supp hg_int)
    have hfn_int_n : IntegrableOn (fn n) (Metric.ball z R) μ :=
      integrableOn_of_le_const hμR_top
        (((smoothCutoff_contDiff (n + 1 : ℝ)).continuous.comp hf_cont).aestronglyMeasurable)
        (fun x ↦ smoothCutoff_nonneg (hf_nn x))
        (fun x ↦ smoothCutoff_le_two_mul (by positivity) (hf_nn x))
    have hfn_le_f := setAverage_mono_ae hfn_int_n hf_int fun x ↦ smoothCutoff_le_self (hf_nn x)
    have hsob' : (⨍ y in Metric.ball z R, fn n y ^ p ∂μ) ^ ((ν - 1) / ν) ≤ RHS :=
      hsob.trans (mul_le_mul_of_nonneg_left (add_le_add_right hfn_le_f _)
        (strongSobolevOneConst_pos ν C_D C_L C_P).le)
    have hrpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (setAverage_nonneg_of_nonneg measurableSet_ball fun y ↦
        Real.rpow_nonneg (smoothCutoff_nonneg (hf_nn y)) p) _) hsob' hp_pos.le
    rwa [← Real.rpow_mul (setAverage_nonneg_of_nonneg measurableSet_ball fun y ↦
        Real.rpow_nonneg (smoothCutoff_nonneg (hf_nn y)) p),
      show ((ν - 1) / ν) * p = 1 by dsimp [p]; field_simp [hν1.ne', (by linarith : ν ≠ 0)],
      Real.rpow_one] at hrpow
  have havg_le := (integrableOn_and_setAverage_rpow_le_of_smoothCutoff hμR_pos
    hp_pos (Real.rpow_nonneg hRHS_nn p) hf_cont hf_nn hfn_bound).2
  have hpow := Real.rpow_le_rpow
    (setAverage_nonneg_of_nonneg measurableSet_ball fun y ↦ Real.rpow_nonneg (hf_nn y) p)
    havg_le (show 0 ≤ (ν - 1) / ν from div_nonneg hν1.le (by linarith))
  rwa [← Real.rpow_mul hRHS_nn,
    show p * ((ν - 1) / ν) = 1 by dsimp [p]; field_simp [hν1.ne', (by linarith : ν ≠ 0)],
    Real.rpow_one] at hpow

end StrongSobolevOne

/-! ### 5. Saloff-Coste `(2, 2ν / (ν - 2))` Sobolev Inequality on Balls
(`thm:ds-saloff-coste-sobolev`) -/

section SaloffCosteSobolev

/-- Explicit constant in the Saloff-Coste `(2, 2ν / (ν - 2))` Sobolev inequality on balls,
depending only on `ν`, `C_D`, `C_L`, and `C_P`. -/
noncomputable def saloffCosteSobolevConst (ν C_D C_L C_P : ℝ) : ℝ :=
  max 1 (2 * strongSobolevOneConst ν C_D C_L C_P ^ 2 * (2 * (ν - 1) / (ν - 2)) ^ 2)

/-- Definitional unfolding of `MeasureTheory.saloffCosteSobolevConst`. -/
@[simp]
theorem saloffCosteSobolevConst_def (ν C_D C_L C_P : ℝ) :
    saloffCosteSobolevConst ν C_D C_L C_P =
      max 1 (2 * strongSobolevOneConst ν C_D C_L C_P ^ 2 * (2 * (ν - 1) / (ν - 2)) ^ 2) := rfl

/-- The Saloff-Coste Sobolev constant is strictly positive. -/
theorem saloffCosteSobolevConst_pos (ν C_D C_L C_P : ℝ) :
    0 < saloffCosteSobolevConst ν C_D C_L C_P :=
  lt_of_lt_of_le zero_lt_one (le_max_left 1 _)

private lemma setAverage_mul_le_sqrt_mul_sqrt {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} (hs : MeasurableSet s) {u v : X → ℝ}
    (hu2 : IntegrableOn (fun y ↦ u y ^ 2) s μ) (hv2 : IntegrableOn (fun y ↦ v y ^ 2) s μ)
    (huv : IntegrableOn (fun y ↦ u y * v y) s μ) :
    ⨍ y in s, u y * v y ∂μ ≤
      (⨍ y in s, u y ^ 2 ∂μ) ^ ((1 : ℝ) / 2) * (⨍ y in s, v y ^ 2 ∂μ) ^ ((1 : ℝ) / 2) := by
  set A := ⨍ y in s, u y ^ 2 ∂μ
  set B := ⨍ y in s, v y ^ 2 ∂μ
  have hA_nn : 0 ≤ A := setAverage_nonneg_of_nonneg hs fun y ↦ sq_nonneg (u y)
  have hB_nn : 0 ≤ B := setAverage_nonneg_of_nonneg hs fun y ↦ sq_nonneg (v y)
  have hstep : ∀ n : ℕ, ⨍ y in s, u y * v y ∂μ ≤
      (A + 1 / (n + 1 : ℝ)) ^ ((1 : ℝ) / 2) * (B + 1 / (n + 1 : ℝ)) ^ ((1 : ℝ) / 2) := fun n ↦ by
    set ε : ℝ := 1 / (n + 1 : ℝ)
    have hε : 0 < ε := by positivity
    set a := (A + ε) ^ ((1 : ℝ) / 2)
    set b := (B + ε) ^ ((1 : ℝ) / 2)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos (by linarith) _
    have hb_pos : 0 < b := Real.rpow_pos_of_pos (by linarith) _
    have ha2 : a ^ 2 = A + ε := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_mul (by linarith)]; norm_num
    have hb2 : b ^ 2 = B + ε := by
      rw [← Real.rpow_natCast b 2, ← Real.rpow_mul (by linarith)]; norm_num
    have hrhs_int : IntegrableOn (fun y ↦ (b / (2 * a)) * u y ^ 2 + (a / (2 * b)) * v y ^ 2) s μ :=
      (hu2.const_mul _).add (hv2.const_mul _)
    have hmono := setAverage_mono_ae huv hrhs_int fun y ↦ by
      have hdiv := div_nonneg (sq_nonneg (b * u y - a * v y))
        (mul_pos (mul_pos two_pos ha_pos) hb_pos).le
      have hexp : (b * u y - a * v y) ^ 2 / (2 * a * b) =
          (b / (2 * a)) * u y ^ 2 + (a / (2 * b)) * v y ^ 2 - u y * v y := by
        field_simp [ha_pos.ne', hb_pos.ne']; ring
      linarith
    have heq : ⨍ y in s, ((b / (2 * a)) * u y ^ 2 + (a / (2 * b)) * v y ^ 2) ∂μ =
        (b / (2 * a)) * A + (a / (2 * b)) * B := by
      rw [setAverage_eq, smul_eq_mul, integral_add (hu2.const_mul _) (hv2.const_mul _),
        integral_const_mul, integral_const_mul]
      simp only [A, B, setAverage_eq, smul_eq_mul]; ring
    calc ⨍ y in s, u y * v y ∂μ ≤ (b / (2 * a)) * A + (a / (2 * b)) * B := hmono.trans_eq heq
      _ ≤ (b / (2 * a)) * (A + ε) + (a / (2 * b)) * (B + ε) := by gcongr <;> linarith
      _ = a * b := by rw [← ha2, ← hb2]; field_simp [ha_pos.ne', hb_pos.ne']; ring
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htA : Tendsto (fun n : ℕ ↦ (A + 1 / (n + 1 : ℝ)) ^ ((1 : ℝ) / 2)) atTop
      (𝓝 (A ^ ((1 : ℝ) / 2))) := by
    have hc :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt
        (x := A + 0)).tendsto.comp ((tendsto_const_nhds (x := A)).add h1)
    simpa only [Function.comp_def, id_eq, add_zero] using hc
  have htB : Tendsto (fun n : ℕ ↦ (B + 1 / (n + 1 : ℝ)) ^ ((1 : ℝ) / 2)) atTop
      (𝓝 (B ^ ((1 : ℝ) / 2))) := by
    have hc :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt
        (x := B + 0)).tendsto.comp ((tendsto_const_nhds (x := B)).add h1)
    simpa only [Function.comp_def, id_eq, add_zero] using hc
  exact ge_of_tendsto (htA.mul htB) (Filter.Eventually.of_forall hstep)

private lemma saloffCoste_rhs_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    {R : ℝ} (hR : 0 < R) {g f : X → ℝ} (hg2 : IntegrableOn (fun y ↦ g y ^ 2) s μ)
    (hf2 : IntegrableOn (fun y ↦ f y ^ 2) s μ) :
    R ^ 2 * (⨍ y in s, g y ^ 2 ∂μ) + ⨍ y in s, f y ^ 2 ∂μ =
      R ^ 2 * ⨍ y in s, (g y ^ 2 + R ^ (-2 : ℝ) * f y ^ 2) ∂μ := by
  have hR2 : R ^ 2 * R ^ (-2 : ℝ) = 1 := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR]; norm_num
  simp only [setAverage_eq, smul_eq_mul]
  rw [integral_add hg2 (hf2.const_mul _), integral_const_mul]
  calc R ^ 2 * ((μ.real s)⁻¹ * ∫ y in s, g y ^ 2 ∂μ) + (μ.real s)⁻¹ * ∫ y in s, f y ^ 2 ∂μ
      = R ^ 2 * ((μ.real s)⁻¹ * ∫ y in s, g y ^ 2 ∂μ) +
          (R ^ 2 * R ^ (-2 : ℝ)) * ((μ.real s)⁻¹ * ∫ y in s, f y ^ 2 ∂μ) := by rw [hR2, one_mul]
    _ = R ^ 2 * ((μ.real s)⁻¹ *
          (∫ y in s, g y ^ 2 ∂μ + R ^ (-2 : ℝ) * ∫ y in s, f y ^ 2 ∂μ)) := by ring

private lemma saloffCoste_sobolev_ball_of_bounded {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {z : X} {R ν C_D C_L C_P B : ℝ}
    (hR : 0 < R) (hν : 2 < ν) (hCD : 1 ≤ C_D) (hCL : 0 < C_L) (hCP : 0 < C_P)
    (hV : LocalVolHyp μ z R ν C_D C_L)
    {f g : X → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) (hf_bdd : ∀ x, f x ≤ B)
    (hf_supp : ∀ x ∉ Metric.ball z R, f x = 0)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_supp : ∀ x ∉ Metric.ball z R, g x = 0)
    (hg2_int : IntegrableOn (fun x ↦ g x ^ 2) (Metric.ball z R) μ)
    (hg_int : IntegrableOn g (Metric.ball z R) μ) (hf_diff : SmoothPoincareHyp μ z R C_P f g) :
    (⨍ y in Metric.ball z R, f y ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤
      saloffCosteSobolevConst ν C_D C_L C_P * R ^ 2 *
        ⨍ y in Metric.ball z R, (g y ^ 2 + R ^ (-2 : ℝ) * f y ^ 2) ∂μ := by
  have hν2 : 0 < ν - 2 := by linarith
  have hν1 : 0 < ν - 1 := by linarith
  set q : ℝ := 2 * ν / (ν - 2)
  set s : ℝ := 2 * (ν - 1) / (ν - 2)
  have hs_gt2 : 2 < s := by dsimp [s]; rw [lt_div_iff₀ hν2]; linarith
  have hq_pos : 0 < q := div_pos (by linarith) hν2
  have hμR_top : μ (Metric.ball z R) ≠ ⊤ := (measure_ball_ne_zero_and_ne_top hV.1).2
  let Φ : ℝ → ℝ := fun t ↦ (max t 0) ^ s
  have hΦ_cd : ContDiff ℝ 1 Φ := contDiff_posPart_rpow hs_gt2
  have hΦ_deriv : ∀ t, deriv Φ t = s * (max t 0) ^ (s - 1) :=
    fun t ↦ (hasDerivAt_posPart_rpow hs_gt2 t).deriv
  have hΦ_nn : ∀ t, 0 ≤ deriv Φ t := fun t ↦ by
    rw [hΦ_deriv t]; exact mul_nonneg (by linarith) (Real.rpow_nonneg (le_max_right t 0) _)
  have hΦ0 : Φ 0 = 0 := by simp [Φ, Real.zero_rpow (by linarith : s ≠ 0)]
  let u : X → ℝ := fun y ↦ Φ (f y)
  let h : X → ℝ := fun y ↦ deriv Φ (f y) * g y
  have hu_eq : ∀ y, u y = f y ^ s := fun y ↦ by simp [u, Φ, max_eq_left (hf_nn y)]
  have hh_eq : ∀ y, h y = s * f y ^ (q / 2) * g y := fun y ↦ by
    rw [show h y = deriv Φ (f y) * g y from rfl, hΦ_deriv (f y), max_eq_left (hf_nn y),
      show s - 1 = q / 2 by dsimp [s, q]; field_simp [hν2.ne']; ring]
  have hh_int : IntegrableOn h (Metric.ball z R) μ :=
    integrableOn_mul_of_le_const hg_int
      (((hΦ_cd.continuous_deriv le_rfl).comp hf_cont).aestronglyMeasurable) (fun y ↦ hΦ_nn (f y))
      (fun y ↦ by
        rw [hΦ_deriv (f y), max_eq_left (hf_nn y)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hf_nn y) (hf_bdd y) (by linarith)) (by linarith)) hg_nn
  have hpoinc_uh : SmoothPoincareHyp μ z R C_P u h := by
    intro T hT_cd hT_nn hT0 x hx r hr_pos hr_le
    let S : ℝ → ℝ := T ∘ Φ
    have hS_deriv : ∀ t, deriv S t = deriv T (Φ t) * deriv Φ t :=
      fun t ↦ deriv_comp t (hT_cd.differentiable one_ne_zero _) (hΦ_cd.differentiable one_ne_zero _)
    simpa [S, u, h, hS_deriv, mul_assoc] using hf_diff S (hT_cd.comp hΦ_cd)
      (fun t ↦ by rw [hS_deriv t]; exact mul_nonneg (hT_nn _) (hΦ_nn t))
      (by simp [S, hΦ0, hT0]) x hx r hr_pos hr_le
  have hsob1 : (⨍ y in Metric.ball z R, u y ^ (ν / (ν - 1)) ∂μ) ^ ((ν - 1) / ν) ≤
      strongSobolevOneConst ν C_D C_L C_P *
        (R * ⨍ y in Metric.ball z R, h y ∂μ + ⨍ y in Metric.ball z R, u y ∂μ) :=
    strong_sobolev_one_of_bounded (B := B ^ s) hR hν hCD hCL hCP hV (hΦ_cd.continuous.comp hf_cont)
      (fun y ↦ by rw [hu_eq y]; exact Real.rpow_nonneg (hf_nn y) s)
      (fun y ↦ by rw [hu_eq y]; exact Real.rpow_le_rpow (hf_nn y) (hf_bdd y) (by linarith))
      (fun y hy ↦ by simp [u, hf_supp y hy, hΦ0])
      (fun y ↦ mul_nonneg (hΦ_nn (f y)) (hg_nn y))
      (fun y hy ↦ by simp [h, hg_supp y hy]) hh_int hpoinc_uh
  have hu_p_eq : (fun y ↦ u y ^ (ν / (ν - 1))) = fun y ↦ f y ^ q := funext fun y ↦ by
    rw [hu_eq y, ← Real.rpow_mul (hf_nn y)]; congr 1; dsimp [s, q]; field_simp [hν2.ne', hν1.ne']
  rw [hu_p_eq] at hsob1
  set Q : ℝ := ⨍ y in Metric.ball z R, f y ^ q ∂μ
  have hQ_nn : 0 ≤ Q := setAverage_nonneg_of_nonneg measurableSet_ball fun y ↦
    Real.rpow_nonneg (hf_nn y) q
  have hfq_int : IntegrableOn (fun y ↦ f y ^ q) (Metric.ball z R) μ :=
    integrableOn_of_le_const hμR_top
      ((hf_cont.rpow_const fun _ ↦ Or.inr hq_pos.le).aestronglyMeasurable)
      (fun y ↦ Real.rpow_nonneg (hf_nn y) q)
      (fun y ↦ Real.rpow_le_rpow (hf_nn y) (hf_bdd y) hq_pos.le)
  have heq_sq : (fun y ↦ (f y ^ (q / 2)) ^ 2) = fun y ↦ f y ^ q := funext fun y ↦ by
    rw [← Real.rpow_natCast (f y ^ (q / 2)) 2, ← Real.rpow_mul (hf_nn y)]; norm_num
  have hfq2_sq : IntegrableOn (fun y ↦ (f y ^ (q / 2)) ^ 2) (Metric.ball z R) μ := heq_sq ▸ hfq_int
  have hf2_int : IntegrableOn (fun y ↦ f y ^ 2) (Metric.ball z R) μ :=
    integrableOn_of_le_const hμR_top ((hf_cont.pow 2).aestronglyMeasurable)
      (fun y ↦ sq_nonneg (f y)) (fun y ↦ pow_le_pow_left₀ (hf_nn y) (hf_bdd y) 2)
  have hcs_g : ⨍ y in Metric.ball z R, h y ∂μ ≤
      s * Q ^ ((1 : ℝ) / 2) * (⨍ y in Metric.ball z R, g y ^ 2 ∂μ) ^ ((1 : ℝ) / 2) := by
    have hprod_int := integrableOn_mul_of_le_const hg_int
      ((hf_cont.rpow_const (p := q / 2) fun _ ↦ Or.inr (by positivity)).aestronglyMeasurable)
      (fun y ↦ Real.rpow_nonneg (hf_nn y) _)
      (fun y ↦ Real.rpow_le_rpow (hf_nn y) (hf_bdd y) (by positivity)) hg_nn
    have havg_mul : ⨍ y in Metric.ball z R, h y ∂μ =
        s * ⨍ y in Metric.ball z R, f y ^ (q / 2) * g y ∂μ := by
      have hrew : (fun y ↦ h y) = fun y ↦ s * (f y ^ (q / 2) * g y) := funext fun y ↦ by
        rw [hh_eq y, mul_assoc]
      rw [hrew, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_const_mul]; ring
    rw [havg_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hcs := setAverage_mul_le_sqrt_mul_sqrt measurableSet_ball hfq2_sq hg2_int hprod_int
    rwa [heq_sq] at hcs
  have hcs_f : ⨍ y in Metric.ball z R, u y ∂μ ≤
      s * Q ^ ((1 : ℝ) / 2) * (⨍ y in Metric.ball z R, f y ^ 2 ∂μ) ^ ((1 : ℝ) / 2) := by
    have hu_rew : (fun y ↦ u y) = fun y ↦ f y ^ (q / 2) * f y := funext fun y ↦ by
      rw [hu_eq y, ← Real.rpow_add_one' (hf_nn y) (by linarith)]
      congr 1; dsimp [s, q]; field_simp [hν2.ne']; ring
    have hprod_int : IntegrableOn (fun y ↦ f y ^ (q / 2) * f y) (Metric.ball z R) μ :=
      hu_rew ▸ integrableOn_of_le_const hμR_top
        ((hΦ_cd.continuous.comp hf_cont).aestronglyMeasurable)
        (fun y ↦ by rw [hu_eq y]; exact Real.rpow_nonneg (hf_nn y) s)
        (fun y ↦ by rw [hu_eq y]; exact Real.rpow_le_rpow (hf_nn y) (hf_bdd y) (by linarith))
    have hcs := setAverage_mul_le_sqrt_mul_sqrt measurableSet_ball hfq2_sq hf2_int hprod_int
    rw [heq_sq] at hcs; rw [hu_rew]
    have hprod_nn : 0 ≤ Q ^ ((1 : ℝ) / 2) *
        (⨍ y in Metric.ball z R, f y ^ 2 ∂μ) ^ ((1 : ℝ) / 2) :=
      mul_nonneg (Real.rpow_nonneg hQ_nn _)
        (Real.rpow_nonneg
          (setAverage_nonneg_of_nonneg measurableSet_ball fun y ↦ sq_nonneg (f y)) _)
    rw [mul_assoc]; exact hcs.trans (le_mul_of_one_le_left hprod_nn (by linarith))
  set G2 := ⨍ y in Metric.ball z R, g y ^ 2 ∂μ
  set F2 := ⨍ y in Metric.ball z R, f y ^ 2 ∂μ
  have hG2_nn : 0 ≤ G2 := setAverage_nonneg_of_nonneg measurableSet_ball fun y ↦ sq_nonneg (g y)
  have hF2_nn : 0 ≤ F2 := setAverage_nonneg_of_nonneg measurableSet_ball fun y ↦ sq_nonneg (f y)
  have hrhs_nn : 0 ≤ saloffCosteSobolevConst ν C_D C_L C_P * R ^ 2 *
      ⨍ y in Metric.ball z R, (g y ^ 2 + R ^ (-2 : ℝ) * f y ^ 2) ∂μ :=
    mul_nonneg (mul_nonneg (saloffCosteSobolevConst_pos ν C_D C_L C_P).le (sq_nonneg R))
      (setAverage_nonneg_of_nonneg measurableSet_ball fun y ↦ by positivity)
  rcases eq_or_lt_of_le hQ_nn with hQ0 | hQ_pos
  · rw [← hQ0, Real.zero_rpow (div_pos hν2 (by linarith)).ne']; exact hrhs_nn
  · set C₁ := strongSobolevOneConst ν C_D C_L C_P
    have hC₁_pos : 0 < C₁ := strongSobolevOneConst_pos ν C_D C_L C_P
    have hcomb : Q ^ ((ν - 1) / ν) ≤
        C₁ * s * (R * G2 ^ ((1 : ℝ) / 2) + F2 ^ ((1 : ℝ) / 2)) * Q ^ ((1 : ℝ) / 2) := by
      calc Q ^ ((ν - 1) / ν)
          ≤ C₁ * (R * (s * Q ^ ((1 : ℝ) / 2) * G2 ^ ((1 : ℝ) / 2)) +
              s * Q ^ ((1 : ℝ) / 2) * F2 ^ ((1 : ℝ) / 2)) :=
            hsob1.trans (mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hcs_g hR.le) hcs_f) hC₁_pos.le)
        _ = C₁ * s * (R * G2 ^ ((1 : ℝ) / 2) + F2 ^ ((1 : ℝ) / 2)) * Q ^ ((1 : ℝ) / 2) := by ring
    have hQ_split : Q ^ ((ν - 1) / ν) = Q ^ ((ν - 2) / (2 * ν)) * Q ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hQ_pos]; congr 1; field_simp [(by linarith : ν ≠ 0)]; ring
    rw [hQ_split] at hcomb
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hQ_nn _)
      (le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hQ_pos _)) 2
    have hQ_sq : (Q ^ ((ν - 2) / (2 * ν))) ^ 2 = Q ^ ((ν - 2) / ν) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hQ_nn]
      congr 1; field_simp [(by linarith : ν ≠ 0)]; ring
    have hG2_sq : (G2 ^ ((1 : ℝ) / 2)) ^ 2 = G2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hG2_nn]; norm_num
    have hF2_sq : (F2 ^ ((1 : ℝ) / 2)) ^ 2 = F2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hF2_nn]; norm_num
    have hquad : (C₁ * s * (R * G2 ^ ((1 : ℝ) / 2) + F2 ^ ((1 : ℝ) / 2))) ^ 2 ≤
        (2 * C₁ ^ 2 * s ^ 2) * (R ^ 2 * G2 + F2) := by
      have h2ab : (R * G2 ^ ((1 : ℝ) / 2) + F2 ^ ((1 : ℝ) / 2)) ^ 2 ≤
          2 * ((R * G2 ^ ((1 : ℝ) / 2)) ^ 2 + (F2 ^ ((1 : ℝ) / 2)) ^ 2) := by
        nlinarith [sq_nonneg (R * G2 ^ ((1 : ℝ) / 2) - F2 ^ ((1 : ℝ) / 2))]
      calc (C₁ * s * (R * G2 ^ ((1 : ℝ) / 2) + F2 ^ ((1 : ℝ) / 2))) ^ 2
          = C₁ ^ 2 * s ^ 2 * (R * G2 ^ ((1 : ℝ) / 2) + F2 ^ ((1 : ℝ) / 2)) ^ 2 := by ring
        _ ≤ C₁ ^ 2 * s ^ 2 * (2 * ((R * G2 ^ ((1 : ℝ) / 2)) ^ 2 + (F2 ^ ((1 : ℝ) / 2)) ^ 2)) :=
            mul_le_mul_of_nonneg_left h2ab (by positivity)
        _ = (2 * C₁ ^ 2 * s ^ 2) * (R ^ 2 * G2 + F2) := by rw [mul_pow, hG2_sq, hF2_sq]; ring
    rw [hQ_sq] at hsq
    calc Q ^ ((ν - 2) / ν) ≤ (2 * C₁ ^ 2 * s ^ 2) * (R ^ 2 * G2 + F2) := hsq.trans hquad
      _ ≤ saloffCosteSobolevConst ν C_D C_L C_P * (R ^ 2 * G2 + F2) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)
      _ = saloffCosteSobolevConst ν C_D C_L C_P * R ^ 2 *
            ⨍ y in Metric.ball z R, (g y ^ 2 + R ^ (-2 : ℝ) * f y ^ 2) ∂μ := by
          rw [saloffCoste_rhs_eq hR hg2_int hf2_int]; ring

private lemma sq_le_rpow_neg_mul_rpow_add_mul {y M q : ℝ} (hy : 0 ≤ y) (hM : 0 < M) (hq : 2 < q) :
    y ^ 2 ≤ M ^ (2 - q) * y ^ q + M * y := by
  rcases le_or_gt y M with hle | hgt
  · exact (show y ^ 2 ≤ M * y by nlinarith).trans
      (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hy q)))
  · have hy_pos : 0 < y := lt_trans hM hgt
    have h2 : y ^ 2 ≤ M ^ (2 - q) * y ^ q := by
      calc y ^ 2 = y ^ (2 : ℝ) := (Real.rpow_natCast y 2).symm
        _ = y ^ (2 - q) * y ^ q := by rw [← Real.rpow_add hy_pos]; ring_nf
        _ ≤ M ^ (2 - q) * y ^ q := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hM hgt.le (by linarith)) (Real.rpow_nonneg hy q)
    exact h2.trans (le_add_of_nonneg_right (by positivity))

/-- Saloff-Coste `(2, 2ν / (ν - 2))` Sobolev inequality on `Metric.ball z R`: on a metric measure
space `(X, d, μ)` with Borel measurable sets, local ball positivity and finiteness, local volume
doubling `C_D ≥ 1`, relative volume lower bound of homogeneous dimension `ν > 2` with constant
`C_L > 0`, and local `(1, 1)`-Poincaré inequality with constant `C_P > 0` for smooth monotone
compositions `T ∘ f`, every continuous nonnegative function `f` supported in `Metric.ball z R` with
square-integrable gradient proxy `g` satisfies the local `(2, 2ν / (ν - 2))` Sobolev inequality
with constant `saloffCosteSobolevConst ν C_D C_L C_P`. -/
theorem saloffCoste_sobolev_ball_of_doubling_poincare {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {z : X} {R ν C_D C_L C_P : ℝ}
    (hR : 0 < R) (hν : 2 < ν) (hCD : 1 ≤ C_D) (hCL : 0 < C_L) (hCP : 0 < C_P)
    (hμR_pos : 0 < μ.real (Metric.ball z R)) (hμ6R_top : μ (Metric.ball z (6 * R)) ≠ ⊤)
    (hμ_pos : ∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R → 0 < μ.real (Metric.ball x r))
    (h_doub : ∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R →
      μ.real (Metric.ball x (2 * r)) ≤ C_D * μ.real (Metric.ball x r))
    (h_vol : ∀ x ∈ Metric.ball z (2 * R), ∀ r, 0 < r → r ≤ 2 * R →
      C_L * (r / R) ^ ν * μ.real (Metric.ball z R) ≤ μ.real (Metric.ball x r))
    {f g : X → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x ∉ Metric.ball z R, f x = 0)
    (hg_meas : AEStronglyMeasurable g (μ.restrict (Metric.ball z (4 * R))))
    (hg_nn : ∀ x, 0 ≤ g x) (hg_supp : ∀ x ∉ Metric.ball z R, g x = 0)
    (hg2_int : IntegrableOn (fun x ↦ g x ^ 2) (Metric.ball z R) μ)
    (hf_diff : ∀ T : ℝ → ℝ, ContDiff ℝ 1 T → (∀ t, 0 ≤ deriv T t) → T 0 = 0 →
      ∀ x ∈ Metric.ball z R, ∀ r, 0 < r → r ≤ 2 * R →
        ⨍ y in Metric.ball x r, |T (f y) - ⨍ w in Metric.ball x r, T (f w) ∂μ| ∂μ ≤
          C_P * r * ⨍ y in Metric.ball x (2 * r), deriv T (f y) * g y ∂μ) :
    (⨍ y in Metric.ball z R, f y ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤
      saloffCosteSobolevConst ν C_D C_L C_P * R ^ 2 *
        ⨍ y in Metric.ball z R, (g y ^ 2 + R ^ (-2 : ℝ) * f y ^ 2) ∂μ := by
  have : OpensMeasurableSpace X := BorelSpace.opensMeasurable
  have hV : LocalVolHyp μ z R ν C_D C_L := ⟨hμR_pos, hμ6R_top, hμ_pos, h_doub, h_vol⟩
  have hν2 : 0 < ν - 2 := by linarith
  set q : ℝ := 2 * ν / (ν - 2)
  have hq_gt2 : 2 < q := by dsimp [q]; rw [lt_div_iff₀ hν2]; linarith
  have hq_pos : 0 < q := by linarith
  have hμR_top : μ (Metric.ball z R) ≠ ⊤ := (measure_ball_ne_zero_and_ne_top hμR_pos).2
  have hg_meas_R : AEStronglyMeasurable g (μ.restrict (Metric.ball z R)) :=
    hg_meas.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball (by linarith)) le_rfl)
  have hg_int : IntegrableOn g (Metric.ball z R) μ :=
    Integrable.mono' (Integrable.add (integrableOn_const hμR_top (C := (1 : ℝ))) hg2_int) hg_meas_R
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hg_nn x)]
        change g x ≤ 1 + g x ^ 2; nlinarith [sq_nonneg (g x - 1)])
  have hf_int := integrableOn_ball_of_poincare hR hν hCD hCL hCP hV hf_cont hf_nn hf_supp
    hg_nn hg_supp hg_int hf_diff
  let fn : ℕ → X → ℝ := fun n x ↦ smoothCutoff (n + 1 : ℝ) (f x)
  have hfn_sc : ∀ n, (⨍ y in Metric.ball z R, fn n y ^ q ∂μ) ^ ((ν - 2) / ν) ≤
      saloffCosteSobolevConst ν C_D C_L C_P * R ^ 2 *
        ⨍ y in Metric.ball z R, (g y ^ 2 + R ^ (-2 : ℝ) * fn n y ^ 2) ∂μ := fun n ↦
    saloffCoste_sobolev_ball_of_bounded hR hν hCD hCL hCP hV
      ((smoothCutoff_contDiff (n + 1 : ℝ)).continuous.comp hf_cont)
      (fun x ↦ smoothCutoff_nonneg (hf_nn x))
      (fun x ↦ smoothCutoff_le_two_mul (by positivity) (hf_nn x))
      (fun x hx ↦ by simp [fn, hf_supp x hx, smoothCutoff_zero]) hg_nn hg_supp hg2_int hg_int
      (poincare_comp_smoothCutoff hCP (by positivity) hf_cont hf_nn hf_diff hg_nn hg_supp hg_int)
  set Csc := saloffCosteSobolevConst ν C_D C_L C_P
  have hCsc_pos : 0 < Csc := saloffCosteSobolevConst_pos ν C_D C_L C_P
  set G2 := ⨍ y in Metric.ball z R, g y ^ 2 ∂μ
  set F1 := ⨍ y in Metric.ball z R, f y ∂μ
  have hG2_nn : 0 ≤ G2 := setAverage_nonneg_of_nonneg measurableSet_ball fun y ↦ sq_nonneg (g y)
  have hF1_nn : 0 ≤ F1 := setAverage_nonneg_of_nonneg measurableSet_ball hf_nn
  set s₀ : ℝ := (2 * Csc) ^ (1 / (q - 2))
  have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos (by positivity) _
  have hs₀_eval : Csc * s₀ ^ (2 - q) = 1 / 2 := by
    dsimp [s₀]
    rw [← Real.rpow_mul (by positivity),
      show (1 / (q - 2)) * (2 - q) = -1 by field_simp [(by linarith : q - 2 ≠ 0)]; ring,
      Real.rpow_neg_one]
    field_simp [hCsc_pos.ne']
  have hfn_q_int : ∀ n, IntegrableOn (fun y ↦ fn n y ^ q) (Metric.ball z R) μ := fun n ↦
    integrableOn_of_le_const hμR_top
      ((((smoothCutoff_contDiff (n + 1 : ℝ)).continuous.comp hf_cont).rpow_const
        fun _ ↦ Or.inr hq_pos.le).aestronglyMeasurable)
      (fun y ↦ Real.rpow_nonneg (smoothCutoff_nonneg (hf_nn y)) q)
      (fun y ↦ Real.rpow_le_rpow (smoothCutoff_nonneg (hf_nn y))
        (smoothCutoff_le_two_mul (by positivity) (hf_nn y)) hq_pos.le)
  have hfn_2_int : ∀ n, IntegrableOn (fun y ↦ fn n y ^ 2) (Metric.ball z R) μ := fun n ↦
    integrableOn_of_le_const hμR_top
      ((((smoothCutoff_contDiff (n + 1 : ℝ)).continuous.comp hf_cont).pow 2).aestronglyMeasurable)
      (fun y ↦ sq_nonneg (fn n y))
      (fun y ↦ pow_le_pow_left₀ (smoothCutoff_nonneg (hf_nn y))
        (smoothCutoff_le_two_mul (by positivity) (hf_nn y)) 2)
  set Bmax : ℝ := 4 * Csc * R ^ 2 * G2 + 12 + 16 * (Csc * s₀ * F1) ^ 2
  have hBn_q_le : ∀ n : ℕ, ⨍ y in Metric.ball z R, fn n y ^ q ∂μ ≤ Bmax ^ (ν / (ν - 2)) := by
    intro n
    set Qn := ⨍ y in Metric.ball z R, fn n y ^ q ∂μ
    have hQn_nn : 0 ≤ Qn := setAverage_nonneg_of_nonneg measurableSet_ball fun y ↦
      Real.rpow_nonneg (smoothCutoff_nonneg (hf_nn y)) q
    set Bn := Qn ^ (1 / q)
    have hBn_nn : 0 ≤ Bn := Real.rpow_nonneg hQn_nn _
    have hBn_sq : Bn ^ 2 = Qn ^ ((ν - 2) / ν) := by
      rw [← Real.rpow_natCast Bn 2, ← Real.rpow_mul hQn_nn]
      congr 1; dsimp [q]; field_simp [(by linarith : ν ≠ 0), hν2.ne']
    have hBn_q : Bn ^ q = Qn := by
      rw [← Real.rpow_mul hQn_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    set M := s₀ * (Bn + 1)
    have hM_pos : 0 < M := mul_pos hs₀_pos (by linarith)
    have hfn2_avg : ⨍ y in Metric.ball z R, fn n y ^ 2 ∂μ ≤
        s₀ ^ (2 - q) * (Bn + 1) ^ 2 + s₀ * (Bn + 1) * F1 := by
      have hrhs_i : IntegrableOn (fun y ↦ M ^ (2 - q) * fn n y ^ q + M * f y)
          (Metric.ball z R) μ := ((hfn_q_int n).const_mul _).add (hf_int.const_mul _)
      have hmono := setAverage_mono_ae (hfn_2_int n) hrhs_i fun y ↦
        (sq_le_rpow_neg_mul_rpow_add_mul (smoothCutoff_nonneg (hf_nn y)) hM_pos hq_gt2).trans
          (add_le_add_right
            (mul_le_mul_of_nonneg_left (smoothCutoff_le_self (hf_nn y)) hM_pos.le) _)
      have heq : ⨍ y in Metric.ball z R, (M ^ (2 - q) * fn n y ^ q + M * f y) ∂μ =
          M ^ (2 - q) * Qn + M * F1 := by
        rw [setAverage_eq, smul_eq_mul, integral_add ((hfn_q_int n).const_mul _)
          (hf_int.const_mul _), integral_const_mul, integral_const_mul]
        simp only [Qn, F1, setAverage_eq, smul_eq_mul]; ring
      refine (hmono.trans_eq heq).trans ?_
      have hM_pow : M ^ (2 - q) * Qn ≤ s₀ ^ (2 - q) * (Bn + 1) ^ 2 := by
        dsimp [M]
        rw [Real.mul_rpow hs₀_pos.le (by linarith), mul_assoc, ← hBn_q]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hs₀_pos.le _)
        calc (Bn + 1) ^ (2 - q) * Bn ^ q
            ≤ (Bn + 1) ^ (2 - q) * (Bn + 1) ^ q := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hBn_nn (by linarith) hq_pos.le)
                (Real.rpow_nonneg (by linarith) _)
          _ = (Bn + 1) ^ 2 := by
              rw [← Real.rpow_add (by linarith : 0 < Bn + 1), show 2 - q + q = 2 by ring,
                Real.rpow_ofNat]
      dsimp [M]; linarith
    have hsc_n := hfn_sc n
    rw [← hBn_sq, show Csc * R ^ 2 *
        ⨍ y in Metric.ball z R, (g y ^ 2 + R ^ (-2 : ℝ) * fn n y ^ 2) ∂μ =
        Csc * R ^ 2 * G2 + Csc * ⨍ y in Metric.ball z R, fn n y ^ 2 ∂μ by
      rw [mul_assoc, ← saloffCoste_rhs_eq hR hg2_int (hfn_2_int n)]; ring] at hsc_n
    have hstep1 : Bn ^ 2 ≤ Csc * R ^ 2 * G2 + (1 / 2) * (Bn + 1) ^ 2 +
        (Csc * s₀ * F1) * (Bn + 1) := by
      calc Bn ^ 2 ≤ Csc * R ^ 2 * G2 + Csc * ⨍ y in Metric.ball z R, fn n y ^ 2 ∂μ := hsc_n
        _ ≤ Csc * R ^ 2 * G2 + Csc * (s₀ ^ (2 - q) * (Bn + 1) ^ 2 + s₀ * (Bn + 1) * F1) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hfn2_avg hCsc_pos.le) _
        _ = Csc * R ^ 2 * G2 + (Csc * s₀ ^ (2 - q)) * (Bn + 1) ^ 2 +
              (Csc * s₀ * F1) * (Bn + 1) := by ring
        _ = Csc * R ^ 2 * G2 + (1 / 2) * (Bn + 1) ^ 2 + (Csc * s₀ * F1) * (Bn + 1) := by
            rw [hs₀_eval]
    have hBn_le : Qn ^ ((ν - 2) / ν) ≤ Bmax := by
      rw [← hBn_sq]; dsimp [Bmax]
      nlinarith [sq_nonneg (Bn - 4), sq_nonneg ((Bn + 1) - 8 * (Csc * s₀ * F1)),
        mul_nonneg (mul_nonneg hCsc_pos.le (sq_nonneg R)) hG2_nn,
        mul_nonneg (mul_nonneg hCsc_pos.le hs₀_pos.le) hF1_nn]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hQn_nn _) hBn_le
      (div_nonneg (by linarith) hν2.le : 0 ≤ ν / (ν - 2))
    rwa [← Real.rpow_mul hQn_nn,
      show ((ν - 2) / ν) * (ν / (ν - 2)) = 1 by field_simp [(by linarith : ν ≠ 0), hν2.ne'],
      Real.rpow_one] at hpow
  have hfq_int := (integrableOn_and_setAverage_rpow_le_of_smoothCutoff hμR_pos
    hq_pos (Real.rpow_nonneg (by dsimp [Bmax]; positivity) _) hf_cont hf_nn hBn_q_le).1
  have hf2_int : IntegrableOn (fun y ↦ f y ^ 2) (Metric.ball z R) μ :=
    Integrable.mono' (hfq_int.add hf_int) ((hf_cont.pow 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa [Real.one_rpow] using sq_le_rpow_neg_mul_rpow_add_mul (hf_nn y) zero_lt_one hq_gt2)
  set RHS := Csc * R ^ 2 * ⨍ y in Metric.ball z R, (g y ^ 2 + R ^ (-2 : ℝ) * f y ^ 2) ∂μ
  have hRHS_nn : 0 ≤ RHS := mul_nonneg (mul_nonneg hCsc_pos.le (sq_nonneg R))
    (setAverage_nonneg_of_nonneg measurableSet_ball fun y ↦ by positivity)
  have hfn_sc_rhs : ∀ n : ℕ, ⨍ y in Metric.ball z R, fn n y ^ q ∂μ ≤ RHS ^ (ν / (ν - 2)) := by
    intro n
    have hrhs_i1 : IntegrableOn (fun y ↦ g y ^ 2 + R ^ (-2 : ℝ) * fn n y ^ 2)
        (Metric.ball z R) μ := hg2_int.add ((hfn_2_int n).const_mul _)
    have hrhs_i2 : IntegrableOn (fun y ↦ g y ^ 2 + R ^ (-2 : ℝ) * f y ^ 2)
        (Metric.ball z R) μ := hg2_int.add (hf2_int.const_mul _)
    have hrhs_le := setAverage_mono_ae hrhs_i1 hrhs_i2 fun y ↦ add_le_add_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (smoothCutoff_nonneg (hf_nn y)) (smoothCutoff_le_self (hf_nn y)) 2)
        (by positivity)) _
    have h1 : (⨍ y in Metric.ball z R, fn n y ^ q ∂μ) ^ ((ν - 2) / ν) ≤ RHS :=
      (hfn_sc n).trans (mul_le_mul_of_nonneg_left hrhs_le (by positivity))
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (setAverage_nonneg_of_nonneg measurableSet_ball fun y ↦
        Real.rpow_nonneg (smoothCutoff_nonneg (hf_nn y)) q) _)
      h1 (div_nonneg (by linarith) hν2.le : 0 ≤ ν / (ν - 2))
    rwa [← Real.rpow_mul (setAverage_nonneg_of_nonneg measurableSet_ball fun y ↦
        Real.rpow_nonneg (smoothCutoff_nonneg (hf_nn y)) q),
      show ((ν - 2) / ν) * (ν / (ν - 2)) = 1 by field_simp [(by linarith : ν ≠ 0), hν2.ne'],
      Real.rpow_one] at hpow
  have havg_q_le := (integrableOn_and_setAverage_rpow_le_of_smoothCutoff hμR_pos
    hq_pos (Real.rpow_nonneg hRHS_nn _) hf_cont hf_nn hfn_sc_rhs).2
  have hpow := Real.rpow_le_rpow
    (setAverage_nonneg_of_nonneg measurableSet_ball fun y ↦ Real.rpow_nonneg (hf_nn y) q)
    havg_q_le (show 0 ≤ (ν - 2) / ν from div_nonneg hν2.le (by linarith))
  rwa [← Real.rpow_mul hRHS_nn,
    show (ν / (ν - 2)) * ((ν - 2) / ν) = 1 by field_simp [hν2.ne', (by linarith : ν ≠ 0)],
    Real.rpow_one] at hpow

/-- Uniform-constant formulation of `MeasureTheory.saloffCoste_sobolev_ball_of_doubling_poincare`:
given `ν > 2`, `C_D ≥ 1`, `C_L > 0`, and `C_P > 0`, there exists `C > 0` depending **only** on
`ν, C_D, C_L, C_P` (quantified outside `X, μ, z, R, f, g`) such that the Saloff-Coste
`(2, 2ν / (ν - 2))` Sobolev inequality holds on every ball `Metric.ball z R`. -/
theorem exists_saloffCoste_sobolev_ball_const {ν C_D C_L C_P : ℝ}
    (hν : 2 < ν) (hCD : 1 ≤ C_D) (hCL : 0 < C_L) (hCP : 0 < C_P) :
    ∃ C > 0, ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      {μ : Measure X} {z : X} {R : ℝ},
      0 < R →
      0 < μ.real (Metric.ball z R) →
      μ (Metric.ball z (6 * R)) ≠ ⊤ →
      (∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R → 0 < μ.real (Metric.ball x r)) →
      (∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R →
        μ.real (Metric.ball x (2 * r)) ≤ C_D * μ.real (Metric.ball x r)) →
      (∀ x ∈ Metric.ball z (2 * R), ∀ r, 0 < r → r ≤ 2 * R →
        C_L * (r / R) ^ ν * μ.real (Metric.ball z R) ≤ μ.real (Metric.ball x r)) →
      ∀ {f g : X → ℝ},
      Continuous f → (∀ x, 0 ≤ f x) → (∀ x ∉ Metric.ball z R, f x = 0) →
      AEStronglyMeasurable g (μ.restrict (Metric.ball z (4 * R))) →
      (∀ x, 0 ≤ g x) → (∀ x ∉ Metric.ball z R, g x = 0) →
      IntegrableOn (fun x ↦ g x ^ 2) (Metric.ball z R) μ →
      (∀ T : ℝ → ℝ, ContDiff ℝ 1 T → (∀ t, 0 ≤ deriv T t) → T 0 = 0 →
        ∀ x ∈ Metric.ball z R, ∀ r, 0 < r → r ≤ 2 * R →
          ⨍ y in Metric.ball x r, |T (f y) - ⨍ w in Metric.ball x r, T (f w) ∂μ| ∂μ ≤
            C_P * r * ⨍ y in Metric.ball x (2 * r), deriv T (f y) * g y ∂μ) →
      (⨍ y in Metric.ball z R, f y ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤
        C * R ^ 2 * ⨍ y in Metric.ball z R, (g y ^ 2 + R ^ (-2 : ℝ) * f y ^ 2) ∂μ :=
  ⟨saloffCosteSobolevConst ν C_D C_L C_P, saloffCosteSobolevConst_pos ν C_D C_L C_P, by
    intro X _ _ _ μ z R hR hμR_pos hμ6R_top hμ_pos h_doub h_vol f g
      hf_cont hf_nn hf_supp hg_meas hg_nn hg_supp hg2_int hf_diff
    exact saloffCoste_sobolev_ball_of_doubling_poincare hR hν hCD hCL hCP hμR_pos hμ6R_top hμ_pos
      h_doub h_vol hf_cont hf_nn hf_supp hg_meas hg_nn hg_supp hg2_int hf_diff⟩

end SaloffCosteSobolev

/-! ### 6. Non-Vacuity Witness on the Euclidean Line (`ex:ds-real-witness`) -/

section RealWitness

/-- Concrete non-vacuity witness on `(ℝ, volume)`: with `z = 0`, `R = 1`, `ν = 3`, `C_D = 2`,
`C_L = 1 / 4`, `C_P = 4`, `f x = max (1 - x ^ 2) 0 ^ 3`, and `g x = |deriv f x|`, all local
positivity, finiteness, doubling, relative volume lower bound, and smooth-composition
`(1, 1)`-Poincaré hypotheses of `MeasureTheory.saloffCoste_sobolev_ball_of_doubling_poincare` hold
simultaneously with strictly positive `L ^ (2ν / (ν - 2))` average. -/
theorem exists_saloffCoste_sobolev_witness_real :
    ∃ (f g : ℝ → ℝ),
      0 < volume.real (Metric.ball (0 : ℝ) 1) ∧
      volume (Metric.ball (0 : ℝ) (6 * 1)) ≠ ⊤ ∧
      (∀ x ∈ Metric.ball (0 : ℝ) (4 * 1), ∀ r, 0 < r → r ≤ 2 * 1 →
        0 < volume.real (Metric.ball x r)) ∧
      (∀ x ∈ Metric.ball (0 : ℝ) (4 * 1), ∀ r, 0 < r → r ≤ 2 * 1 →
        volume.real (Metric.ball x (2 * r)) ≤ 2 * volume.real (Metric.ball x r)) ∧
      (∀ x ∈ Metric.ball (0 : ℝ) (2 * 1), ∀ r, 0 < r → r ≤ 2 * 1 →
        (1 / 4 : ℝ) * (r / 1) ^ (3 : ℝ) * volume.real (Metric.ball (0 : ℝ) 1) ≤
          volume.real (Metric.ball x r)) ∧
      Continuous f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x ∉ Metric.ball (0 : ℝ) 1, f x = 0) ∧
      AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : ℝ) (4 * 1))) ∧
      (∀ x, 0 ≤ g x) ∧ (∀ x ∉ Metric.ball (0 : ℝ) 1, g x = 0) ∧
      IntegrableOn (fun x ↦ g x ^ 2) (Metric.ball (0 : ℝ) 1) volume ∧
      (∀ T : ℝ → ℝ, ContDiff ℝ 1 T → (∀ t, 0 ≤ deriv T t) → T 0 = 0 →
        ∀ x ∈ Metric.ball (0 : ℝ) 1, ∀ r, 0 < r → r ≤ 2 * 1 →
          ⨍ y in Metric.ball x r, |T (f y) - ⨍ w in Metric.ball x r, T (f w) ∂volume| ∂volume ≤
            4 * r * ⨍ y in Metric.ball x (2 * r), deriv T (f y) * g y ∂volume) ∧
      0 < ⨍ y in Metric.ball (0 : ℝ) 1, f y ^ (2 * (3 : ℝ) / ((3 : ℝ) - 2)) ∂volume := by
  let f : ℝ → ℝ := fun x ↦ (max (1 - x ^ 2) 0) ^ (3 : ℝ)
  let g : ℝ → ℝ := fun x ↦ |deriv f x|
  have hf_cd : ContDiff ℝ 1 f :=
    (contDiff_posPart_rpow (by norm_num : (2 : ℝ) < 3)).comp
      (contDiff_const.sub (contDiff_id.pow 2))
  have hf_deriv : ∀ x, HasDerivAt f
      (3 * (max (1 - x ^ 2) 0) ^ ((3 : ℝ) - 1) * (-2 * x)) x := fun x ↦ by
    have hq : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
      have hsub := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
      rwa [show (0 : ℝ) - (2 : ℕ) * x ^ (2 - 1) = -2 * x by push_cast; ring] at hsub
    exact (hasDerivAt_posPart_rpow (by norm_num : (2 : ℝ) < 3) (1 - x ^ 2)).comp x hq
  have hvol_ball : ∀ (x r : ℝ), 0 < r → volume.real (Metric.ball x r) = 2 * r := fun x r hr ↦ by
    rw [Measure.real, Real.volume_ball, ENNReal.toReal_ofReal (by linarith)]
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ Real.rpow_nonneg (le_max_right _ _) _
  have hf_supp : ∀ x ∉ Metric.ball (0 : ℝ) 1, f x = 0 := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt] at hx
    simp [f, max_eq_right (show 1 - x ^ 2 ≤ 0 by nlinarith [sq_abs x])]
  have hg_cont : Continuous g := continuous_abs.comp (hf_cd.continuous_deriv le_rfl)
  have hg_supp : ∀ x ∉ Metric.ball (0 : ℝ) 1, g x = 0 := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt] at hx
    rw [show g x = |deriv f x| from rfl, (hf_deriv x).deriv,
      max_eq_right (show 1 - x ^ 2 ≤ 0 by nlinarith [sq_abs x]), Real.zero_rpow (by norm_num)]
    simp
  have hg2_int : IntegrableOn (fun x ↦ g x ^ 2) (Metric.ball (0 : ℝ) 1) volume :=
    (hg_cont.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
      |>.mono_set Metric.ball_subset_closedBall
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, hf_cd.continuous, hf_nn, hf_supp,
    hg_cont.aestronglyMeasurable, fun x ↦ abs_nonneg _, hg_supp, hg2_int, ?_, ?_⟩
  · rw [hvol_ball 0 1 zero_lt_one]; norm_num
  · rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
  · intro x _ r hr _; rw [hvol_ball x r hr]; linarith
  · intro x _ r hr _; rw [hvol_ball x (2 * r) (by linarith), hvol_ball x r hr]
  · intro x _ r hr hr2
    rw [hvol_ball 0 1 zero_lt_one, hvol_ball x r hr, div_one, Real.rpow_ofNat]
    nlinarith [sq_nonneg r]
  · intro T hT_cd hT_nn _ x _ r hr _
    let u := T ∘ f
    have hu_cd : ContDiff ℝ 1 u := hT_cd.comp hf_cd
    have hu_deriv : ∀ s, HasDerivAt u (deriv T (f s) * deriv f s) s := fun s ↦
      (hT_cd.differentiable one_ne_zero (f s)).hasDerivAt.comp s
        (hf_cd.differentiable one_ne_zero s).hasDerivAt
    have habs_deriv : ∀ s, |deriv T (f s) * deriv f s| = deriv T (f s) * g s := fun s ↦ by
      rw [abs_mul, abs_of_nonneg (hT_nn (f s))]
    have hdu_cont : Continuous (fun s ↦ deriv T (f s) * deriv f s) :=
      ((hT_cd.continuous_deriv le_rfl).comp hf_cd.continuous).mul (hf_cd.continuous_deriv le_rfl)
    have hhg_cont : Continuous (fun s ↦ deriv T (f s) * g s) :=
      ((hT_cd.continuous_deriv le_rfl).comp hf_cd.continuous).mul hg_cont
    set I_tot : ℝ := ∫ s in Metric.ball x r, deriv T (f s) * g s ∂volume
    have hhg_int_2r : IntegrableOn (fun s ↦ deriv T (f s) * g s) (Metric.ball x (2 * r)) volume :=
      hhg_cont.continuousOn.integrableOn_compact (isCompact_closedBall x (2 * r))
        |>.mono_set Metric.ball_subset_closedBall
    have hhg_int_r : IntegrableOn (fun s ↦ deriv T (f s) * g s) (Metric.ball x r) volume :=
      hhg_int_2r.mono_set (Metric.ball_subset_ball (by linarith))
    have hu_int_r : IntegrableOn u (Metric.ball x r) volume :=
      hu_cd.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x r)
        |>.mono_set Metric.ball_subset_closedBall
    have hpt_osc : ∀ y ∈ Metric.ball x r, ∀ w ∈ Metric.ball x r, |u y - u w| ≤ I_tot := by
      intro y hy w hw
      rw [Real.ball_eq_Ioo x r] at hy hw
      have hsub_uIoc : Set.uIoc w y ⊆ Metric.ball x r := fun s hs ↦ by
        rw [Real.ball_eq_Ioo x r]
        rcases Set.mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith [hw.1], by linarith [hy.2]⟩
        · exact ⟨by linarith [hy.1], by linarith [hw.2]⟩
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hu_deriv s)
        (hdu_cont.intervalIntegrable w y)]
      have hnorm_le := intervalIntegral.norm_integral_le_integral_norm_uIoc (μ := volume)
        (f := fun s ↦ deriv T (f s) * deriv f s) (a := w) (b := y)
      simp only [Real.norm_eq_abs] at hnorm_le
      exact (hnorm_le.trans_eq (by simp_rw [habs_deriv])).trans (setIntegral_mono_set hhg_int_r
        (Filter.Eventually.of_forall fun s ↦ mul_nonneg (hT_nn _) (abs_nonneg _))
        hsub_uIoc.eventuallySubset)
    have hμr_pos : 0 < volume.real (Metric.ball x r) := by rw [hvol_ball x r hr]; linarith
    have ⟨_, hμr_top⟩ := measure_ball_ne_zero_and_ne_top hμr_pos
    have hosc_avg : ∀ y ∈ Metric.ball x r,
        |u y - ⨍ w in Metric.ball x r, u w ∂volume| ≤ I_tot := fun y hy ↦ by
      rw [abs_sub_comm]
      refine (abs_setAverage_sub_const_le hμr_pos hu_int_r (u y)).trans ?_
      rw [setAverage_eq, smul_eq_mul]
      refine (mul_le_mul_of_nonneg_left
        (setIntegral_mono_on (hu_int_r.sub (integrableOn_const hμr_top)).abs
          (integrableOn_const hμr_top) measurableSet_ball fun w hw ↦ hpt_osc w hw y hy)
        (inv_nonneg.mpr hμr_pos.le)).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ hμr_pos.ne']
    have hlhs : ⨍ y in Metric.ball x r, |u y - ⨍ w in Metric.ball x r, u w ∂volume| ∂volume ≤
        I_tot := by
      rw [setAverage_eq, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left
        (setIntegral_mono_on (hu_int_r.sub (integrableOn_const hμr_top)).abs
          (integrableOn_const hμr_top) measurableSet_ball hosc_avg)
        (inv_nonneg.mpr hμr_pos.le)).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ hμr_pos.ne'])
    have hle2 : I_tot ≤ ∫ y in Metric.ball x (2 * r), deriv T (f y) * g y ∂volume :=
      setIntegral_mono_set hhg_int_2r
        (Filter.Eventually.of_forall fun s ↦ mul_nonneg (hT_nn _) (abs_nonneg _))
        (Metric.ball_subset_ball (by linarith)).eventuallySubset
    refine hlhs.trans (hle2.trans_eq ?_)
    rw [setAverage_eq, smul_eq_mul, hvol_ball x (2 * r) (by linarith)]
    field_simp [(by linarith : (4 : ℝ) * r ≠ 0)]; ring
  · rw [setAverage_eq, smul_eq_mul, hvol_ball 0 1 zero_lt_one]
    refine mul_pos (by norm_num) ?_
    have hfq_int : IntegrableOn (fun y ↦ f y ^ (2 * (3 : ℝ) / ((3 : ℝ) - 2)))
        (Metric.ball (0 : ℝ) 1) volume :=
      (hf_cd.continuous.rpow_const fun _ ↦ Or.inr (by norm_num)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
    have hsub_half : Metric.ball (0 : ℝ) (1 / 2) ⊆ Metric.ball (0 : ℝ) 1 :=
      Metric.ball_subset_ball (by norm_num)
    have hlow : ∀ y ∈ Metric.ball (0 : ℝ) (1 / 2),
        ((3 : ℝ) / 4) ^ (18 : ℝ) ≤ f y ^ (2 * (3 : ℝ) / ((3 : ℝ) - 2)) := fun y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
      have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith [abs_lt.mp hy]
      have hfy : ((3 : ℝ) / 4) ^ (3 : ℝ) ≤ f y :=
        Real.rpow_le_rpow (by norm_num) (le_trans (by linarith) (le_max_left _ _)) (by norm_num)
      calc ((3 : ℝ) / 4) ^ (18 : ℝ)
          = (((3 : ℝ) / 4) ^ (3 : ℝ)) ^ (2 * (3 : ℝ) / ((3 : ℝ) - 2)) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ f y ^ (2 * (3 : ℝ) / ((3 : ℝ) - 2)) :=
            Real.rpow_le_rpow (by positivity) hfy (by norm_num)
    have hfin_half : volume (Metric.ball (0 : ℝ) (1 / 2)) ≠ ⊤ := by
      rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
    have hle := setIntegral_mono_on (integrableOn_const hfin_half)
      (hfq_int.mono_set hsub_half) measurableSet_ball hlow
    rw [setIntegral_const, smul_eq_mul, hvol_ball 0 (1 / 2) (by norm_num)] at hle
    exact lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hle) (setIntegral_mono_set hfq_int
      (Filter.Eventually.of_forall fun y ↦ Real.rpow_nonneg (hf_nn y) _) hsub_half.eventuallySubset)

end RealWitness

end MeasureTheory
