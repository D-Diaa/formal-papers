module

public import PaperLib.Probability.SelfNormalized.BoundedLargeDeviation
public import PaperLib.Probability.SelfNormalized.LargeJump

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Jing–Shao–Wang Self-Normalized Cramér-Type Moderate Deviations for Terminal i.i.d. Sums

This module establishes the classical Jing–Shao–Wang (2003) / Shao–Zhou (2016) self-normalized
Cramér-type moderate deviation theorem for terminal sums `S_n = ∑_{j < n} X_j` normalized by
`V_n = (∑_{j < n} X_j^2)^{1/2}` of centered i.i.d. real random variables, requiring only a
finite second moment (`0 < ∫ X_0^2 < ∞`) and controlled by the truncated-moment error scale
`selfNormTruncScale P (X 0) n x`:

- `ProbabilityTheory.exists_selfNorm_sum_moderate_deviation`: there exist universal constants
  `ρ₀ > 0` (`ρ₀ ≤ 1 / 16`) and `C > 0` such that whenever `1 ≤ n`, `0 < x`, and
  `selfNormTruncScale P (X 0) n x ≤ ρ₀`,
  `|P.real {ω | x * selfNormScale X n ω ≤ walkSum X n ω} - gaussianQ x| ≤ C * R_n(x) * gaussianQ x`.
- `ProbabilityTheory.exists_selfNorm_sum_moderate_deviation_strict`: the corresponding strict-tail
  bound for `{ω | x * selfNormScale X n ω < walkSum X n ω}`.
- `ProbabilityTheory.selfNorm_sum_moderate_deviation_rademacher_witness`: an active `[Nontrivial]`
  i.i.d. Rademacher witness confirming joint satisfiability of all hypotheses.
-/

open MeasureTheory ProbabilityTheory PaperLib.Probability Filter Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

private lemma exp_neg_32_le_inv_16 : Real.exp (-32) ≤ 1 / 16 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h16 : (16 : ℝ) ≤ Real.exp 32 := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp 32 := Real.exp_le_exp.mpr (by norm_num)
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h16

private lemma exp_neg_32_le_inv_2048_md : Real.exp (-32) ≤ 1 / 2048 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h11 : (2048 : ℝ) ≤ Real.exp 32 := by
    calc (2048 : ℝ) = (2 : ℝ) ^ 11 := by norm_num
      _ ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) h2 11
      _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp 32 := Real.exp_le_exp.mpr (by norm_num)
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h11

private lemma one_sub_mul_le_pow_md {t : ℝ} (ht1 : t ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * t ≤ (1 - t) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hnn : 0 ≤ 1 - t := by linarith
    calc 1 - ((k + 1 : ℕ) : ℝ) * t = (1 - (k : ℝ) * t) * (1 - t) - (k : ℝ) * t ^ 2 := by
          push_cast; ring
      _ ≤ (1 - (k : ℝ) * t) * (1 - t) := by
          have : 0 ≤ (k : ℝ) * t ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg t)
          linarith only [this]
      _ ≤ (1 - t) ^ k * (1 - t) := mul_le_mul_of_nonneg_right ih hnn
      _ = (1 - t) ^ (k + 1) := (pow_succ (1 - t) k).symm

/-- Exact conditioning identity on `Measure.pi`: restricting all `n` coordinates to `A` scales
by `(μ.real A) ^ n` times the `n`-fold product of the conditioned probability measure. -/
private lemma pi_measureReal_inter_all_mem {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    {A : Set ℝ} (hpos : 0 < μ.real A) {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) :
    let μc : Measure ℝ := (ENNReal.ofReal (μ.real A))⁻¹ • μ.restrict A
    (Measure.pi (fun _ : Fin n ↦ μ)).real (B ∩ {y : Fin n → ℝ | ∀ i : Fin n, y i ∈ A}) =
      (μ.real A) ^ n * (Measure.pi (fun _ : Fin n ↦ μc)).real B := by
  intro μc
  set q : ℝ := μ.real A
  have hμA_eq : μ A = ENNReal.ofReal q := by
    dsimp only [q]; rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ A)]
  have hq_enn_pos : (0 : ℝ≥0∞) < ENNReal.ofReal q := ENNReal.ofReal_pos.mpr hpos
  have hq_enn_ne0 : ENNReal.ofReal q ≠ 0 := hq_enn_pos.ne'
  have hq_enn_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hprob_μc : IsProbabilityMeasure μc := by
    refine ⟨?_⟩
    change ((ENNReal.ofReal q)⁻¹ • μ.restrict A) Set.univ = 1
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hμA_eq]
    exact ENNReal.inv_mul_cancel hq_enn_ne0 hq_enn_top
  have hpi_cond : Measure.pi (fun _ : Fin n ↦ μc) =
      ((ENNReal.ofReal q) ^ n)⁻¹ •
        (Measure.pi (fun _ : Fin n ↦ μ)).restrict (Set.univ.pi fun _ : Fin n ↦ A) := by
    refine Measure.pi_eq fun s _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_pi_pi, Measure.pi_pi]
    have hfac : ∀ i : Fin n, μc (s i) = (ENNReal.ofReal q)⁻¹ * (μ.restrict A) (s i) := fun i ↦ by
      change ((ENNReal.ofReal q)⁻¹ • μ.restrict A) (s i) = _
      rw [smul_apply, smul_eq_mul]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.inv_pow]
  have hset_eq : {y : Fin n → ℝ | ∀ i : Fin n, y i ∈ A} = Set.univ.pi (fun _ : Fin n ↦ A) := by
    ext y; simp
  have hval : (Measure.pi (fun _ : Fin n ↦ μ)) (B ∩ Set.univ.pi (fun _ : Fin n ↦ A)) =
      (ENNReal.ofReal q) ^ n * (Measure.pi (fun _ : Fin n ↦ μc)) B := by
    rw [hpi_cond, smul_apply, Measure.restrict_apply hB, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (pow_ne_zero _ hq_enn_ne0) (ENNReal.pow_ne_top hq_enn_top), one_mul]
  rw [hset_eq, Measure.real_def, Measure.real_def, hval, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hpos.le]

/-- Conditioning on the truncated event `{∀ j < n, |ξ_j| ≤ (1 + x)⁻¹}` produces a bounded-support
probability measure `μc` satisfying the exact moment hypotheses of the bounded moderate-deviation
theorems, together with exact probability identity and tail-probability bounds. -/
private lemma truncated_law_and_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hx : 0 < x)
    (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX2 : Integrable (fun ω ↦ X 0 ω ^ 2) P) (hmean0 : ∫ ω, X 0 ω ∂P = 0)
    (hvar : 0 < ∫ ω, X 0 ω ^ 2 ∂P)
    (hR_le : selfNormTruncScale P (X 0) n x ≤ Real.exp (-32)) :
    let σ := Real.sqrt (∫ ω, X 0 ω ^ 2 ∂P)
    let d := σ * Real.sqrt (n : ℝ)
    let ξ : ℕ → Ω → ℝ := fun i ω ↦ X i ω / d
    let a := (1 + x)⁻¹
    let R := selfNormTruncScale P (X 0) n x
    let q := P.real {ω | |ξ 0 ω| ≤ a}
    let μc : Measure ℝ := (ENNReal.ofReal q)⁻¹ • (P.map (ξ 0)).restrict {u : ℝ | |u| ≤ a}
    0 < R ∧
    0 < q ∧
    (n : ℝ) * P.real {ω | d * a < |X 0 ω|} ≤ R ∧
    1 - R ≤ q ^ n ∧ q ^ n ≤ 1 ∧
    IsProbabilityMeasure μc ∧
    (∀ᵐ u ∂μc, |u| ≤ a) ∧
    (n : ℝ) * |∫ u, u ∂μc| ≤ 2 * R / (1 + x) ∧
    |(n : ℝ) * (∫ u, u ^ 2 ∂μc) - 1| ≤ 2 * R / (1 + x) ^ 2 ∧
    (n : ℝ) * (∫ u, |u| ^ 3 ∂μc) ≤ 2 * R / (1 + x) ^ 3 ∧
    P.real ({ω | x * selfNormScale X n ω ≤ walkSum X n ω} ∩
        {ω | ∀ j ∈ Finset.range n, |X j ω| ≤ d * a}) =
      q ^ n * (Measure.pi (fun _ : Fin n ↦ μc)).real
        {y : Fin n → ℝ | x * Real.sqrt (∑ i, y i ^ 2) ≤ ∑ i, y i} := by
  intro σ d ξ a R q μc
  have hR_2048 : R ≤ 1 / 2048 := hR_le.trans exp_neg_32_le_inv_2048_md
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hd_pos : 0 < d := mul_pos hσ_pos (Real.sqrt_pos.mpr hn_pos)
  have h1x_pos : 0 < 1 + x := by linarith only [hx]
  have h1x_ge1 : 1 ≤ 1 + x := by linarith only [hx]
  have ha_pos : 0 < a := inv_pos.mpr h1x_pos
  have hR_pos : 0 < R := selfNormTruncScale_pos (hmeas 0).aemeasurable hX2 hvar hn hx.le
  -- Measurability, integrability, mean, variance of `ξ`
  have hξ_meas : ∀ i, Measurable (ξ i) := fun i ↦ (hmeas i).div_const d
  have hξ_ind : iIndepFun ξ P := hind.comp (fun _ u ↦ u / d) (fun _ ↦ measurable_id.div_const d)
  have hξ_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P := fun i ↦
    (hident i).comp (measurable_id.div_const d)
  have hX0_int : Integrable (X 0) P :=
    (memLp_two_iff_integrable_sq (hmeas 0).aestronglyMeasurable).mpr hX2 |>.integrable one_le_two
  have hξ_int : Integrable (ξ 0) P := hX0_int.div_const d
  have hξ_sq_int : Integrable (fun ω ↦ (ξ 0 ω) ^ 2) P := by
    have heq : (fun ω ↦ (ξ 0 ω) ^ 2) = fun ω ↦ (X 0 ω ^ 2) / d ^ 2 := by
      ext ω; simp [ξ, div_pow]
    rw [heq]; exact hX2.div_const (d ^ 2)
  have hξ_mean0 : ∫ ω, ξ 0 ω ∂P = 0 := by
    simp only [ξ, integral_div, hmean0, zero_div]
  have hξ_n_var : (n : ℝ) * ∫ ω, (ξ 0 ω) ^ 2 ∂P = 1 := by
    have heq : (fun ω ↦ (ξ 0 ω) ^ 2) = fun ω ↦ (X 0 ω ^ 2) / d ^ 2 := by
      ext ω; simp [ξ, div_pow]
    rw [heq, integral_div]
    have hd2 : d ^ 2 = (∫ ω, X 0 ω ^ 2 ∂P) * (n : ℝ) := by
      simp only [d, σ, mul_pow, Real.sq_sqrt hvar.le, Real.sq_sqrt hn_pos.le]
    rw [hd2]; field_simp [hvar.ne', hn_pos.ne']
  -- Express `R` via truncated second and third moments of `ξ 0`
  set A_le : Set ℝ := {u : ℝ | |u| ≤ a}
  set A_le_Ω : Set Ω := {ω | |ξ 0 ω| ≤ a}
  set A_gt_Ω : Set Ω := {ω | a < |ξ 0 ω|}
  have hAle_meas : MeasurableSet A_le := measurableSet_le continuous_abs.measurable measurable_const
  have hAle_Ω_meas : MeasurableSet A_le_Ω :=
    measurableSet_le (continuous_abs.measurable.comp (hξ_meas 0)) measurable_const
  have hAgt_Ω_meas : MeasurableSet A_gt_Ω :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hξ_meas 0))
  have hdisj : Disjoint A_le_Ω A_gt_Ω :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ not_lt.mpr (show |ξ 0 ω| ≤ a from h1) h2
  have hunion : A_le_Ω ∪ A_gt_Ω = Set.univ := by
    ext ω; simp only [A_le_Ω, A_gt_Ω, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_or_gt _ _
  have hR_decomp : R = (n : ℝ) * (1 + x) ^ 2 * (∫ ω in A_gt_Ω, (ξ 0 ω) ^ 2 ∂P) +
      (n : ℝ) * (1 + x) ^ 3 * (∫ ω in A_le_Ω, |ξ 0 ω| ^ 3 ∂P) := by
    have hdec := selfNormTruncScale_eq_truncated_moments (hmeas 0).aemeasurable hX2 hvar hn hx.le
    dsimp only at hdec
    set t := σ * Real.sqrt (n : ℝ) / (1 + x)
    have ht_eq : t = d * a := by simp only [t, d, a, div_eq_mul_inv]
    have hset_gt : {ω | t < |X 0 ω|} = A_gt_Ω := by
      ext ω; simp only [Set.mem_ofPred_eq, A_gt_Ω, ξ, abs_div, abs_of_pos hd_pos, ht_eq]
      rw [lt_div_iff₀ hd_pos, mul_comm]
    have hset_le : {ω | |X 0 ω| ≤ t} = A_le_Ω := by
      ext ω; simp only [Set.mem_ofPred_eq, A_le_Ω, ξ, abs_div, abs_of_pos hd_pos, ht_eq]
      rw [div_le_iff₀ hd_pos, mul_comm]
    have hI2 :
        ∫ ω in A_gt_Ω, (ξ 0 ω) ^ 2 ∂P = (∫ ω in {ω | t < |X 0 ω|}, X 0 ω ^ 2 ∂P) / d ^ 2 := by
      rw [hset_gt, ← integral_div]
      refine setIntegral_congr_fun hAgt_Ω_meas fun ω _ ↦ by simp [ξ, div_pow]
    have hI3 :
        ∫ ω in A_le_Ω, |ξ 0 ω| ^ 3 ∂P = (∫ ω in {ω | |X 0 ω| ≤ t}, |X 0 ω| ^ 3 ∂P) / d ^ 3 := by
      rw [hset_le, ← integral_div]
      refine setIntegral_congr_fun hAle_Ω_meas fun ω _ ↦ by
        simp [ξ, abs_div, abs_of_pos hd_pos, div_pow]
    have hd2 : d ^ 2 = σ ^ 2 * (n : ℝ) := by
      simp only [d, mul_pow, Real.sq_sqrt hn_pos.le]
    have hd3 : d ^ 3 = σ ^ 2 * (n : ℝ) * d := by rw [pow_succ, hd2]
    rw [hI2, hI3, show R = selfNormTruncScale P (X 0) n x from rfl, hdec, ht_eq]
    have hσ2_ne : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ_pos).ne'
    rw [hd2, hd3]
    simp only [a]
    field_simp [hσ2_ne, hn_pos.ne', hd_pos.ne', h1x_pos.ne']
    ring
  have htail_sq_nn : 0 ≤ ∫ ω in A_gt_Ω, (ξ 0 ω) ^ 2 ∂P :=
    setIntegral_nonneg hAgt_Ω_meas fun _ _ ↦ sq_nonneg _
  have hbody_cube_nn : 0 ≤ ∫ ω in A_le_Ω, |ξ 0 ω| ^ 3 ∂P :=
    setIntegral_nonneg hAle_Ω_meas fun _ _ ↦ pow_nonneg (abs_nonneg _) 3
  have htail_sq : (n : ℝ) * ∫ ω in A_gt_Ω, (ξ 0 ω) ^ 2 ∂P ≤ R / (1 + x) ^ 2 := by
    have h1 : (n : ℝ) * (1 + x) ^ 2 * ∫ ω in A_gt_Ω, (ξ 0 ω) ^ 2 ∂P ≤ R := by
      have h2 : 0 ≤ (n : ℝ) * (1 + x) ^ 3 * ∫ ω in A_le_Ω, |ξ 0 ω| ^ 3 ∂P := by positivity
      linarith only [hR_decomp, h2]
    rw [le_div_iff₀ (sq_pos_of_pos h1x_pos)]
    linarith only [h1]
  have hbody_cube : (n : ℝ) * ∫ ω in A_le_Ω, |ξ 0 ω| ^ 3 ∂P ≤ R / (1 + x) ^ 3 := by
    have h1 : (n : ℝ) * (1 + x) ^ 3 * ∫ ω in A_le_Ω, |ξ 0 ω| ^ 3 ∂P ≤ R := by
      have h2 : 0 ≤ (n : ℝ) * (1 + x) ^ 2 * ∫ ω in A_gt_Ω, (ξ 0 ω) ^ 2 ∂P := by positivity
      linarith only [hR_decomp, h2]
    rw [le_div_iff₀ (pow_pos h1x_pos 3)]
    linarith only [h1]
  have hsample := selfNormTruncScale_sampleSize_lower (hmeas 0).aemeasurable hX2 hvar hn hx.le
    (Real.exp_pos _) exp_neg_32_le_inv_16 hR_le
  have hAgt_eq_X : {ω | d * a < |X 0 ω|} = A_gt_Ω := by
    ext ω; simp only [Set.mem_ofPred_eq, A_gt_Ω, ξ, abs_div, abs_of_pos hd_pos]
    rw [lt_div_iff₀ hd_pos, mul_comm]
  have hn_tail_prob : (n : ℝ) * P.real A_gt_Ω ≤ R := by
    have hpt :
        ∀ ω, A_gt_Ω.indicator (fun _ ↦ a ^ 2) ω ≤ A_gt_Ω.indicator (fun ω ↦ (ξ 0 ω) ^ 2) ω :=
      fun ω ↦ by
        by_cases hω : ω ∈ A_gt_Ω
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, ← sq_abs (ξ 0 ω)]
          exact pow_le_pow_left₀ ha_pos.le (le_of_lt hω) 2
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    have hint := integral_mono ((integrable_const (a ^ 2)).indicator hAgt_Ω_meas)
      (hξ_sq_int.indicator hAgt_Ω_meas) hpt
    rw [integral_indicator_const _ hAgt_Ω_meas, smul_eq_mul, integral_indicator hAgt_Ω_meas] at hint
    have ha2 : a ^ 2 = ((1 + x) ^ 2)⁻¹ := by simp only [a, inv_pow]
    calc (n : ℝ) * P.real A_gt_Ω
        = (1 + x) ^ 2 * ((n : ℝ) * (P.real A_gt_Ω * a ^ 2)) := by
            rw [ha2]; field_simp [h1x_pos.ne']
      _ ≤ (1 + x) ^ 2 * ((n : ℝ) * ∫ ω in A_gt_Ω, (ξ 0 ω) ^ 2 ∂P) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint hn_pos.le) (sq_nonneg _)
      _ ≤ (1 + x) ^ 2 * (R / (1 + x) ^ 2) := mul_le_mul_of_nonneg_left htail_sq (sq_nonneg _)
      _ = R := by field_simp [h1x_pos.ne']
  have h1subq : 1 - q = P.real A_gt_Ω := by
    have hcomp : A_le_Ω = A_gt_Ωᶜ := by ext ω; simp [A_le_Ω, A_gt_Ω]
    change 1 - P.real A_le_Ω = P.real A_gt_Ω
    rw [hcomp, probReal_compl_eq_one_sub hAgt_Ω_meas]; ring
  have h1subq_le : 1 - q ≤ R / (n : ℝ) := by
    rw [h1subq, le_div_iff₀ hn_pos]; linarith only [hn_tail_prob]
  have hq_ge : 1 / 2 ≤ q := by
    have h1 : 1 - q ≤ R := h1subq_le.trans (div_le_self hR_pos.le (by exact_mod_cast hn))
    linarith only [h1, hR_2048]
  have hq_pos : 0 < q := by linarith only [hq_ge]
  have hq_le1 : q ≤ 1 := measureReal_le_one
  have hqn_lo : 1 - R ≤ q ^ n := by
    have h1 : 1 - R / (n : ℝ) ≤ q := by linarith only [h1subq_le]
    have ht1 : R / (n : ℝ) ≤ 1 :=
      (div_le_self hR_pos.le (by exact_mod_cast hn)).trans (by linarith only [hR_2048])
    have hbern := one_sub_mul_le_pow_md ht1 n
    have hsimp : (n : ℝ) * (R / (n : ℝ)) = R := by field_simp
    rw [hsimp] at hbern
    exact hbern.trans (pow_le_pow_left₀ (by linarith only [ht1]) h1 n)
  have hqn_hi : q ^ n ≤ 1 := pow_le_one₀ hq_pos.le hq_le1
  -- Probability measure `μc` and its integral formula
  let μ : Measure ℝ := P.map (ξ 0)
  have hprob_μ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hξ_meas 0).aemeasurable).mpr inferInstance
  have hq_eq_μ : μ.real A_le = q := map_measureReal_apply (hξ_meas 0) hAle_meas
  have hμA_eq : μ A_le = ENNReal.ofReal q := by
    rw [← hq_eq_μ, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ A_le)]
  have hprob_μc : IsProbabilityMeasure μc := by
    refine ⟨?_⟩
    change ((ENNReal.ofReal q)⁻¹ • μ.restrict A_le) Set.univ = 1
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hμA_eq]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
  have hμc_supp : ∀ᵐ u ∂μc, |u| ≤ a :=
    Measure.ae_smul_measure ((ae_restrict_mem hAle_meas).mono fun _ hu ↦ hu) _
  have hcond_int : ∀ {g : ℝ → ℝ}, Measurable g →
      ∫ u, g u ∂μc = q⁻¹ * ∫ ω in A_le_Ω, g (ξ 0 ω) ∂P := fun {g} hg ↦ by
    have hsmul : ∫ u, g u ∂μc = (ENNReal.ofReal q)⁻¹.toReal * ∫ u in A_le, g u ∂μ := by
      change ∫ u, g u ∂((ENNReal.ofReal q)⁻¹ • μ.restrict A_le) = _
      rw [integral_smul_measure, smul_eq_mul]
    rw [hsmul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq_pos.le]
    congr 1
    exact setIntegral_map hAle_meas hg.aestronglyMeasurable (hξ_meas 0).aemeasurable
  -- Moment bounds on `μc`
  have hq_inv_le2 : q⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hq_pos (by norm_num)]; linarith only [hq_ge]
  have hμc_m1 : (n : ℝ) * |∫ u, u ∂μc| ≤ 2 * R / (1 + x) := by
    have hm1_eq : ∫ u, u ∂μc = q⁻¹ * ∫ ω in A_le_Ω, ξ 0 ω ∂P :=
      hcond_int (g := fun u ↦ u) measurable_id
    rw [hm1_eq, abs_mul, abs_of_pos (inv_pos.mpr hq_pos)]
    have hsplit : ∫ ω in A_le_Ω, ξ 0 ω ∂P = -(∫ ω in A_gt_Ω, ξ 0 ω ∂P) := by
      have hadd := setIntegral_union hdisj hAgt_Ω_meas hξ_int.integrableOn hξ_int.integrableOn
      rw [hunion, setIntegral_univ, hξ_mean0] at hadd
      linarith only [hadd]
    rw [hsplit, abs_neg]
    have habs_le : |∫ ω in A_gt_Ω, ξ 0 ω ∂P| ≤ ∫ ω in A_gt_Ω, |ξ 0 ω| ∂P :=
      abs_integral_le_integral_abs
    have htail_abs : ∫ ω in A_gt_Ω, |ξ 0 ω| ∂P ≤ (1 + x) * ∫ ω in A_gt_Ω, (ξ 0 ω) ^ 2 ∂P := by
      have hpt : ∀ ω, A_gt_Ω.indicator (fun ω ↦ |ξ 0 ω|) ω ≤
          (1 + x) * A_gt_Ω.indicator (fun ω ↦ (ξ 0 ω) ^ 2) ω := fun ω ↦ by
        by_cases hω : ω ∈ A_gt_Ω
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
          have h1 : 1 ≤ (1 + x) * |ξ 0 ω| := by
            have := mul_le_mul_of_nonneg_left (le_of_lt (show a < |ξ 0 ω| from hω)) h1x_pos.le
            rwa [mul_inv_cancel₀ h1x_pos.ne'] at this
          calc |ξ 0 ω| = 1 * |ξ 0 ω| := (one_mul _).symm
            _ ≤ ((1 + x) * |ξ 0 ω|) * |ξ 0 ω| :=
                mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ = (1 + x) * (ξ 0 ω) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]
      have hint := integral_mono (hξ_int.abs.indicator hAgt_Ω_meas)
        ((hξ_sq_int.indicator hAgt_Ω_meas).const_mul (1 + x)) hpt
      rwa [integral_indicator hAgt_Ω_meas, integral_const_mul,
        integral_indicator hAgt_Ω_meas] at hint
    calc (n : ℝ) * (q⁻¹ * |∫ ω in A_gt_Ω, ξ 0 ω ∂P|)
        = q⁻¹ * ((n : ℝ) * |∫ ω in A_gt_Ω, ξ 0 ω ∂P|) := by ring
      _ ≤ 2 * ((n : ℝ) * ((1 + x) * ∫ ω in A_gt_Ω, (ξ 0 ω) ^ 2 ∂P)) :=
          mul_le_mul hq_inv_le2
            (mul_le_mul_of_nonneg_left (habs_le.trans htail_abs) hn_pos.le)
            (mul_nonneg hn_pos.le (abs_nonneg _)) (by norm_num)
      _ = 2 * (1 + x) * ((n : ℝ) * ∫ ω in A_gt_Ω, (ξ 0 ω) ^ 2 ∂P) := by ring
      _ ≤ 2 * (1 + x) * (R / (1 + x) ^ 2) :=
          mul_le_mul_of_nonneg_left htail_sq (by positivity)
      _ = 2 * R / (1 + x) := by field_simp [h1x_pos.ne']
  have hμc_m2 : |(n : ℝ) * (∫ u, u ^ 2 ∂μc) - 1| ≤ 2 * R / (1 + x) ^ 2 := by
    have hm2_eq : ∫ u, u ^ 2 ∂μc = q⁻¹ * ∫ ω in A_le_Ω, (ξ 0 ω) ^ 2 ∂P :=
      hcond_int (g := fun u ↦ u ^ 2) (continuous_pow 2).measurable
    rw [hm2_eq]
    have hsplit : ∫ ω in A_le_Ω, (ξ 0 ω) ^ 2 ∂P =
        (∫ ω, (ξ 0 ω) ^ 2 ∂P) - ∫ ω in A_gt_Ω, (ξ 0 ω) ^ 2 ∂P := by
      have hadd := setIntegral_union hdisj hAgt_Ω_meas hξ_sq_int.integrableOn hξ_sq_int.integrableOn
      rw [hunion, setIntegral_univ] at hadd
      linarith only [hadd]
    set δ := (n : ℝ) * ∫ ω in A_gt_Ω, (ξ 0 ω) ^ 2 ∂P
    have hδ_nn : 0 ≤ δ := mul_nonneg hn_pos.le htail_sq_nn
    have hδ_le : δ ≤ R / (1 + x) ^ 2 := htail_sq
    have h1subq_le2 : 1 - q ≤ R / (1 + x) ^ 2 := by
      have h1x2_lt_n : (1 + x) ^ 2 ≤ (n : ℝ) := by
        have hpow : (1 + x) ^ 2 ≤ (1 + x) ^ 6 := pow_le_pow_right₀ h1x_ge1 (by norm_num)
        linarith only [hpow, hsample.2]
      exact h1subq_le.trans (div_le_div_of_nonneg_left hR_pos.le (sq_pos_of_pos h1x_pos) h1x2_lt_n)
    have hquot : (n : ℝ) * (q⁻¹ * ∫ ω in A_le_Ω, (ξ 0 ω) ^ 2 ∂P) - 1 = ((1 - q) - δ) / q := by
      have h1 : (n : ℝ) * ∫ ω in A_le_Ω, (ξ 0 ω) ^ 2 ∂P = 1 - δ := by
        rw [hsplit, mul_sub, hξ_n_var]
      rw [show (n : ℝ) * (q⁻¹ * ∫ ω in A_le_Ω, (ξ 0 ω) ^ 2 ∂P) =
          q⁻¹ * ((n : ℝ) * ∫ ω in A_le_Ω, (ξ 0 ω) ^ 2 ∂P) by ring, h1]
      field_simp [hq_pos.ne']; ring
    rw [hquot, abs_div, abs_of_pos hq_pos]
    have hnum : |(1 - q) - δ| ≤ R / (1 + x) ^ 2 :=
      abs_le.mpr ⟨by linarith only [hδ_le, hq_le1], by linarith only [h1subq_le2, hδ_nn]⟩
    calc |(1 - q) - δ| / q ≤ (R / (1 + x) ^ 2) / (1 / 2) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hq_ge
      _ = 2 * R / (1 + x) ^ 2 := by ring
  have hμc_m3 : (n : ℝ) * (∫ u, |u| ^ 3 ∂μc) ≤ 2 * R / (1 + x) ^ 3 := by
    have hm3_eq : ∫ u, |u| ^ 3 ∂μc = q⁻¹ * ∫ ω in A_le_Ω, |ξ 0 ω| ^ 3 ∂P :=
      hcond_int (g := fun u ↦ |u| ^ 3) (continuous_abs.pow 3).measurable
    rw [hm3_eq]
    calc (n : ℝ) * (q⁻¹ * ∫ ω in A_le_Ω, |ξ 0 ω| ^ 3 ∂P)
        = q⁻¹ * ((n : ℝ) * ∫ ω in A_le_Ω, |ξ 0 ω| ^ 3 ∂P) := by ring
      _ ≤ 2 * (R / (1 + x) ^ 3) :=
          mul_le_mul hq_inv_le2 hbody_cube (mul_nonneg hn_pos.le hbody_cube_nn) (by norm_num)
      _ = 2 * R / (1 + x) ^ 3 := by ring
  -- Conditioning identity for the self-normalized sum event
  have hcond_prob :
      P.real ({ω | x * selfNormScale X n ω ≤ walkSum X n ω} ∩
          {ω | ∀ j ∈ Finset.range n, |X j ω| ≤ d * a}) =
        q ^ n * (Measure.pi (fun _ : Fin n ↦ μc)).real
          {y : Fin n → ℝ | x * Real.sqrt (∑ i, y i ^ 2) ≤ ∑ i, y i} := by
    let π_ξ : Ω → (Fin n → ℝ) := fun ω i ↦ ξ i.val ω
    have hπ_meas : Measurable π_ξ := Measurable.of_eval fun i ↦ hξ_meas i.val
    have hmap_ξ : P.map π_ξ = Measure.pi (fun _ : Fin n ↦ μ) := by
      have hind_fin : iIndepFun (fun (i : Fin n) ω ↦ ξ i.val ω) P :=
        hξ_ind.precomp Fin.val_injective
      have h1 := hind_fin.map_fun_eq_infinitePi_map (fun (i : Fin n) ↦ hξ_meas i.val)
      rw [Measure.infinitePi_eq_pi] at h1
      refine h1.trans ?_
      congr 1; funext i
      exact (hξ_ident i.val).map_eq
    let B : Set (Fin n → ℝ) := {y | x * Real.sqrt (∑ i, y i ^ 2) ≤ ∑ i, y i}
    have hB_meas : MeasurableSet B :=
      measurableSet_le
        (measurable_const.mul (Real.continuous_sqrt.measurable.comp
          (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2)))
        (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
    have hAll_meas : MeasurableSet {y : Fin n → ℝ | ∀ i : Fin n, y i ∈ A_le} := by
      rw [show {y : Fin n → ℝ | ∀ i : Fin n, y i ∈ A_le} = Set.univ.pi (fun _ : Fin n ↦ A_le) by
        ext y; simp]
      exact MeasurableSet.univ_pi fun _ ↦ hAle_meas
    have hpre_eq : {ω | x * selfNormScale X n ω ≤ walkSum X n ω} ∩
          {ω | ∀ j ∈ Finset.range n, |X j ω| ≤ d * a} =
        π_ξ ⁻¹' (B ∩ {y : Fin n → ℝ | ∀ i : Fin n, y i ∈ A_le}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, B, A_le, π_ξ]
      have hsum_eq : ∑ i : Fin n, ξ i.val ω = walkSum X n ω / d := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ ξ j ω) n, walkSum_def]
        simp only [ξ, ← Finset.sum_div]
      have hsq_eq : Real.sqrt (∑ i : Fin n, (ξ i.val ω) ^ 2) = selfNormScale X n ω / d := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ (ξ j ω) ^ 2) n, selfNormScale_def, selfNormSqSum_def]
        have hdiv : ∑ j ∈ Finset.range n, (ξ j ω) ^ 2 =
            (∑ j ∈ Finset.range n, X j ω ^ 2) / d ^ 2 := by
          simp only [ξ, div_pow, ← Finset.sum_div]
        rw [hdiv, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq hd_pos.le]
      rw [hsum_eq, hsq_eq, ← mul_div_assoc, div_le_div_iff_of_pos_right hd_pos]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun i ↦ ?_⟩
        simp only [ξ, abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos, mul_comm a d]
        exact h2 i.val (Finset.mem_range.mpr i.isLt)
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun j hj ↦ ?_⟩
        have hi := h2 ⟨j, Finset.mem_range.mp hj⟩
        simpa only [ξ, abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos, mul_comm a d] using hi
    rw [hpre_eq, ← map_measureReal_apply hπ_meas (hB_meas.inter hAll_meas), hmap_ξ]
    have hpi := pi_measureReal_inter_all_mem (μ := μ) (n := n)
      (by rwa [hq_eq_μ]) hB_meas
    simpa only [hq_eq_μ] using hpi
  exact ⟨hR_pos, hq_pos, by rwa [hAgt_eq_X], hqn_lo, hqn_hi, hprob_μc, hμc_supp,
    hμc_m1, hμc_m2, hμc_m3, hcond_prob⟩

/-! ### Main moderate-deviation theorems -/

public section

/-- **Jing–Shao–Wang self-normalized Cramér-type moderate deviation theorem for terminal i.i.d.
sums** (`supp:jsw`, weak-tail form):

There exist universal constants `ρ₀ > 0` (`ρ₀ ≤ 1 / 16`) and `C > 0` such that for any
probability space `(Ω, P)`, centered i.i.d. real random variables `X : ℕ → Ω → ℝ` with finite
positive variance `0 < ∫ ω, X 0 ω ^ 2 ∂P`, sample size `1 ≤ n`, and threshold `0 < x` satisfying
`selfNormTruncScale P (X 0) n x ≤ ρ₀`,
`|P.real {ω | x * selfNormScale X n ω ≤ walkSum X n ω} - gaussianQ x| ≤
  C * selfNormTruncScale P (X 0) n x * gaussianQ x`. -/
theorem exists_selfNorm_sum_moderate_deviation :
    ∃ ρ₀ > 0, ρ₀ ≤ 1 / 16 ∧
      ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ} {n : ℕ} {x : ℝ},
        1 ≤ n →
        0 < x →
        (∀ i, Measurable (X i)) →
        iIndepFun X P →
        (∀ i, IdentDistrib (X i) (X 0) P P) →
        Integrable (fun ω ↦ X 0 ω ^ 2) P →
        ∫ ω, X 0 ω ∂P = 0 →
        0 < ∫ ω, X 0 ω ^ 2 ∂P →
        selfNormTruncScale P (X 0) n x ≤ ρ₀ →
        |P.real {ω | x * selfNormScale X n ω ≤ walkSum X n ω} - gaussianQ x| ≤
          C * selfNormTruncScale P (X 0) n x * gaussianQ x := by
  obtain ⟨C_lj, hClj_pos, hClj⟩ := exists_largeJump_selfNorm_walkPrefixMax_le
  let C : ℝ := max (140000 * (gaussianQ 6)⁻¹ + C_lj + 1) (350000 + C_lj + 1)
  have hQ6_pos : 0 < gaussianQ 6 := gaussianQ_pos 6
  have hC_pos : 0 < C := by
    have : 0 < 350000 + C_lj + 1 := by linarith only [hClj_pos]
    exact this.trans_le (le_max_right _ _)
  refine ⟨Real.exp (-32), Real.exp_pos (-32), exp_neg_32_le_inv_16, C, hC_pos, ?_⟩
  intro Ω _ P _ X n x hn hx hmeas hind hident hX2 hmean0 hvar hR_le
  set σ := Real.sqrt (∫ ω, X 0 ω ^ 2 ∂P)
  set d := σ * Real.sqrt (n : ℝ)
  set a := (1 + x)⁻¹
  set R := selfNormTruncScale P (X 0) n x
  set q := P.real {ω | |X 0 ω / d| ≤ a}
  let μc : Measure ℝ :=
    (ENNReal.ofReal q)⁻¹ • (P.map (fun ω ↦ X 0 ω / d)).restrict {u : ℝ | |u| ≤ a}
  obtain ⟨hR_pos, _, hn_tail, hqn_lo, hqn_hi, hprob_μc, hμc_supp,
      hμc_m1, hμc_m2, hμc_m3, hcond_prob⟩ :=
    truncated_law_and_moments hn hx hmeas hind hident hX2 hmean0 hvar hR_le
  -- Decompose `{x * V_n ≤ S_n}` into good (truncated) and bad (large-jump) events
  let E : Set Ω := {ω | x * selfNormScale X n ω ≤ walkSum X n ω}
  let G_good : Set Ω := {ω | ∀ j ∈ Finset.range n, |X j ω| ≤ d * a}
  let G_bad : Set Ω := {ω | ∃ j ∈ Finset.range n, d * a < |X j ω|}
  have hG_good_meas : MeasurableSet G_good := by
    have heq : G_good = ⋂ j ∈ Finset.range n, {ω | |X j ω| ≤ d * a} := by
      ext ω; simp [G_good]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun j _ ↦
      measurableSet_le (continuous_abs.measurable.comp (hmeas j)) measurable_const
  have hpart_compl : G_goodᶜ = G_bad := by
    ext ω; simp [G_good, G_bad, not_le]
  have hE_split : P.real E = P.real (E ∩ G_good) + P.real (E ∩ G_bad) := by
    have hdisj : Disjoint (E ∩ G_good) (E ∩ G_bad) := by
      rw [← hpart_compl]
      exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hunion : (E ∩ G_good) ∪ (E ∩ G_bad) = E := by
      rw [← hpart_compl, ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
    have hm2 : MeasurableSet (E ∩ G_bad) := by
      rw [← hpart_compl]
      have hS_meas : Measurable (walkSum X n) := by
        rw [show walkSum X n = fun ω ↦ ∑ i ∈ Finset.range n, X i ω from funext (walkSum_def X n)]
        exact Finset.measurable_sum _ fun i _ ↦ hmeas i
      have hE_meas : MeasurableSet E :=
        measurableSet_le (measurable_const.mul (measurable_selfNormScale hmeas n)) hS_meas
      exact hE_meas.inter hG_good_meas.compl
    exact (congrArg P.real hunion.symm).trans (measureReal_union hdisj hm2)
  -- Bound the bad (large-jump) part via `exists_largeJump_selfNorm_walkPrefixMax_le`
  have hbad_le : P.real (E ∩ G_bad) ≤ C_lj * R * gaussianQ x := by
    have hsub : E ∩ G_bad ⊆
        {ω | x * selfNormScale X n ω ≤ walkPrefixMax X n ω ∧
          ∃ j ∈ Finset.range n, d * a < |X j ω|} :=
      fun ω ⟨hE, hB⟩ ↦ ⟨hE.trans (walkSum_le_walkPrefixMax X hn le_rfl ω), hB⟩
    have hlj := hClj hn hx hmeas hind hident hX2 hmean0 hvar
      (Or.inl (hR_le.trans exp_neg_32_le_inv_16)) (H := d * a)
    calc P.real (E ∩ G_bad)
        ≤ C_lj * (n : ℝ) * P.real {ω | d * a < |X 0 ω|} * gaussianQ x :=
          (measureReal_mono hsub).trans hlj
      _ = C_lj * ((n : ℝ) * P.real {ω | d * a < |X 0 ω|}) * gaussianQ x := by ring
      _ ≤ C_lj * R * gaussianQ x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hn_tail hClj_pos.le) (gaussianQ_nonneg x)
  -- Bound the conditioned probability `P_μc(S_n ≥ x V_n)` in both regimes (`x ≤ 6` and `6 ≤ x`)
  let P_cond := (Measure.pi (fun _ : Fin n ↦ μc)).real
    {y : Fin n → ℝ | x * Real.sqrt (∑ i, y i ^ 2) ≤ ∑ i, y i}
  have hP_cond_le1 : P_cond ≤ 1 := measureReal_le_one
  have hP_cond_nn : 0 ≤ P_cond := measureReal_nonneg
  have hqn_diff : |q ^ n - 1| ≤ R :=
    abs_le.mpr ⟨by linarith only [hqn_lo], by linarith only [hqn_hi, hR_pos]⟩
  by_cases hx6 : x ≤ 6
  · -- Small-deviation regime (`0 < x ≤ 6`)
    have hsmall := bounded_selfNorm_moderate_deviation_small_x (μ := μc) hn hx hx6
      hR_pos hR_le hμc_supp hμc_m1 hμc_m2 hμc_m3
    have hQx_ge : gaussianQ 6 ≤ gaussianQ x := antitone_gaussianQ hx6
    have h1_le_Q : 1 ≤ (gaussianQ 6)⁻¹ * gaussianQ x := by
      rw [inv_mul_eq_div, one_le_div hQ6_pos]; exact hQx_ge
    have hsmall_rel : |P_cond - gaussianQ x| ≤ 140000 * (gaussianQ 6)⁻¹ * R * gaussianQ x := by
      calc |P_cond - gaussianQ x| ≤ 140000 * R * 1 := by linarith only [hsmall]
        _ ≤ 140000 * R * ((gaussianQ 6)⁻¹ * gaussianQ x) :=
            mul_le_mul_of_nonneg_left h1_le_Q (by positivity)
        _ = 140000 * (gaussianQ 6)⁻¹ * R * gaussianQ x := by ring
    have hgood_diff : |P.real (E ∩ G_good) - gaussianQ x| ≤
        (140000 * (gaussianQ 6)⁻¹ + 1) * R * gaussianQ x := by
      rw [hcond_prob]
      have hsplit : q ^ n * P_cond - gaussianQ x =
          q ^ n * (P_cond - gaussianQ x) + (q ^ n - 1) * gaussianQ x := by ring
      rw [hsplit]
      have ha := abs_add_le (q ^ n * (P_cond - gaussianQ x)) ((q ^ n - 1) * gaussianQ x)
      have hqn_nn : 0 ≤ q ^ n := by
        have hR_2048 : R ≤ 1 / 2048 := hR_le.trans exp_neg_32_le_inv_2048_md
        linarith only [hqn_lo, hR_2048]
      rw [abs_mul, abs_of_nonneg hqn_nn, abs_mul, abs_of_pos (gaussianQ_pos x)] at ha
      have hp1 : q ^ n * |P_cond - gaussianQ x| ≤
          1 * (140000 * (gaussianQ 6)⁻¹ * R * gaussianQ x) :=
        mul_le_mul hqn_hi hsmall_rel (abs_nonneg _) zero_le_one
      have hp2 : |q ^ n - 1| * gaussianQ x ≤ R * gaussianQ x :=
        mul_le_mul_of_nonneg_right hqn_diff (gaussianQ_nonneg x)
      linarith only [ha, hp1, hp2]
    have htot : P.real E - gaussianQ x =
        (P.real (E ∩ G_good) - gaussianQ x) + P.real (E ∩ G_bad) := by
      linarith only [hE_split]
    rw [htot]
    have ha := abs_add_le (P.real (E ∩ G_good) - gaussianQ x) (P.real (E ∩ G_bad))
    rw [abs_of_nonneg measureReal_nonneg] at ha
    have hleC : 140000 * (gaussianQ 6)⁻¹ + C_lj + 1 ≤ C := le_max_left _ _
    have hRq_nn : 0 ≤ R * gaussianQ x := mul_nonneg hR_pos.le (gaussianQ_nonneg x)
    nlinarith only [ha, hgood_diff, hbad_le, hleC, hRq_nn]
  · -- Large-deviation regime (`6 < x`)
    push Not at hx6
    have hlarge := bounded_selfNorm_moderate_deviation_large_x (μ := μc) hn hx6.le
      hR_pos hR_le hμc_supp hμc_m1 hμc_m2 hμc_m3
    have hgood_diff : |P.real (E ∩ G_good) - gaussianQ x| ≤
        (350000 + 1) * R * gaussianQ x := by
      rw [hcond_prob]
      have hsplit : q ^ n * P_cond - gaussianQ x =
          q ^ n * (P_cond - gaussianQ x) + (q ^ n - 1) * gaussianQ x := by ring
      rw [hsplit]
      have ha := abs_add_le (q ^ n * (P_cond - gaussianQ x)) ((q ^ n - 1) * gaussianQ x)
      have hqn_nn : 0 ≤ q ^ n := by
        have hR_2048 : R ≤ 1 / 2048 := hR_le.trans exp_neg_32_le_inv_2048_md
        linarith only [hqn_lo, hR_2048]
      rw [abs_mul, abs_of_nonneg hqn_nn, abs_mul, abs_of_pos (gaussianQ_pos x)] at ha
      have hp1 : q ^ n * |P_cond - gaussianQ x| ≤ 1 * (350000 * R * gaussianQ x) :=
        mul_le_mul hqn_hi hlarge (abs_nonneg _) zero_le_one
      have hp2 : |q ^ n - 1| * gaussianQ x ≤ R * gaussianQ x :=
        mul_le_mul_of_nonneg_right hqn_diff (gaussianQ_nonneg x)
      linarith only [ha, hp1, hp2]
    have htot : P.real E - gaussianQ x =
        (P.real (E ∩ G_good) - gaussianQ x) + P.real (E ∩ G_bad) := by
      linarith only [hE_split]
    rw [htot]
    have ha := abs_add_le (P.real (E ∩ G_good) - gaussianQ x) (P.real (E ∩ G_bad))
    rw [abs_of_nonneg measureReal_nonneg] at ha
    have hleC : 350000 + C_lj + 1 ≤ C := le_max_right _ _
    have hRq_nn : 0 ≤ R * gaussianQ x := mul_nonneg hR_pos.le (gaussianQ_nonneg x)
    nlinarith only [ha, hgood_diff, hbad_le, hleC, hRq_nn]

/-- **Strict-inequality Jing–Shao–Wang self-normalized Cramér-type moderate deviation theorem**
(`supp:jsw`, strict-tail form `{ω | x * selfNormScale X n ω < walkSum X n ω}`):

Deduced from `exists_selfNorm_sum_moderate_deviation`, `exists_zeroAtom_selfNormScale_le`,
right-continuity of `gaussianQ` and `selfNormTruncScale`, and monotone approximation from the right
`x_m = x + 1 / (m + 1)`. -/
theorem exists_selfNorm_sum_moderate_deviation_strict :
    ∃ ρ₀ > 0, ρ₀ ≤ 1 / 16 ∧
      ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ} {n : ℕ} {x : ℝ},
        1 ≤ n →
        0 < x →
        (∀ i, Measurable (X i)) →
        iIndepFun X P →
        (∀ i, IdentDistrib (X i) (X 0) P P) →
        Integrable (fun ω ↦ X 0 ω ^ 2) P →
        ∫ ω, X 0 ω ∂P = 0 →
        0 < ∫ ω, X 0 ω ^ 2 ∂P →
        selfNormTruncScale P (X 0) n x ≤ ρ₀ →
        |P.real {ω | x * selfNormScale X n ω < walkSum X n ω} - gaussianQ x| ≤
          C * selfNormTruncScale P (X 0) n x * gaussianQ x := by
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_16, C₁, hC₁_pos, hmd⟩ := exists_selfNorm_sum_moderate_deviation
  obtain ⟨C₀, hC₀_pos, hzero⟩ := exists_zeroAtom_selfNormScale_le
  refine ⟨ρ₁ / 2, by positivity, by linarith only [hρ₁_16], C₁ + C₀,
    add_pos hC₁_pos hC₀_pos, ?_⟩
  intro Ω _ P _ X n x hn hx hmeas hind hident hX2 hmean0 hvar hR_half
  let E_lt : Set Ω := {ω | x * selfNormScale X n ω < walkSum X n ω}
  let Z0 : Set Ω := {ω | selfNormScale X n ω = 0}
  let xm : ℕ → ℝ := fun m ↦ x + 1 / ((m : ℝ) + 1)
  let A : ℕ → Set Ω := fun m ↦ {ω | xm m * selfNormScale X n ω ≤ walkSum X n ω} \ Z0
  have hV_meas : Measurable (selfNormScale X n) := measurable_selfNormScale hmeas n
  have hS_meas : Measurable (walkSum X n) := by
    rw [show walkSum X n = fun ω ↦ ∑ i ∈ Finset.range n, X i ω from funext (walkSum_def X n)]
    exact Finset.measurable_sum _ fun i _ ↦ hmeas i
  have hZ0_meas : MeasurableSet Z0 := measurableSet_eq_fun hV_meas measurable_const
  have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦
    (measurableSet_le (measurable_const.mul hV_meas) hS_meas).diff hZ0_meas
  have hA_mono : Monotone A := fun m k hmk ω ⟨h1, h2⟩ ↦ by
    refine ⟨?_, h2⟩
    have hxm : xm k ≤ xm m := by
      dsimp only [xm]
      refine add_le_add le_rfl (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_)
      exact_mod_cast Nat.add_le_add_right hmk 1
    exact (mul_le_mul_of_nonneg_right hxm (selfNormScale_nonneg X n ω)).trans h1
  have hUnion_eq : (⋃ m : ℕ, A m) = E_lt \ Z0 := by
    ext ω
    simp only [Set.mem_iUnion, A, E_lt, Z0, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨m, hle, hne0⟩
      refine ⟨?_, hne0⟩
      have hV_pos : 0 < selfNormScale X n ω :=
        lt_of_le_of_ne (selfNormScale_nonneg X n ω) (Ne.symm hne0)
      have hlt : x < xm m := by
        dsimp only [xm]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
      exact (mul_lt_mul_of_pos_right hlt hV_pos).trans_le hle
    · rintro ⟨hlt, hne0⟩
      have hV_pos : 0 < selfNormScale X n ω :=
        lt_of_le_of_ne (selfNormScale_nonneg X n ω) (Ne.symm hne0)
      have hgap_pos : 0 < (walkSum X n ω - x * selfNormScale X n ω) / selfNormScale X n ω :=
        div_pos (sub_pos.mpr hlt) hV_pos
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hgap_pos
      refine ⟨m, ?_, hne0⟩
      have hm' : 1 / ((m : ℝ) + 1) ≤
          (walkSum X n ω - x * selfNormScale X n ω) / selfNormScale X n ω := hm.le
      have hmul := (le_div_iff₀ hV_pos).mp hm'
      dsimp only [xm]
      linarith only [hmul]
  -- Continuity of `xm`, `gaussianQ ∘ xm`, and `selfNormTruncScale ∘ xm`
  have hxm_tendsto : Tendsto xm atTop (𝓝 x) := by
    have h0 : Tendsto (fun m : ℕ ↦ x + 1 / ((m : ℝ) + 1)) atTop (𝓝 (x + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero, xm] using h0
  have hR_cont : ContinuousAt (selfNormTruncScale P (X 0) n) x :=
    (continuousOn_selfNormTruncScale (hmeas 0).aemeasurable hX2 n).continuousAt
      (Ici_mem_nhds hx)
  have hR_tendsto : Tendsto (fun m ↦ selfNormTruncScale P (X 0) n (xm m)) atTop
      (𝓝 (selfNormTruncScale P (X 0) n x)) :=
    hR_cont.tendsto.comp hxm_tendsto
  have hQ_tendsto : Tendsto (fun m ↦ gaussianQ (xm m)) atTop (𝓝 (gaussianQ x)) :=
    continuous_gaussianQ.continuousAt.tendsto.comp hxm_tendsto
  -- Eventually `selfNormTruncScale P (X 0) n (xm m) ≤ ρ₁`
  have hev_R : ∀ᶠ m in atTop, selfNormTruncScale P (X 0) n (xm m) ≤ ρ₁ := by
    have hlt : selfNormTruncScale P (X 0) n x < ρ₁ := by linarith only [hR_half, hρ₁_pos]
    exact (hR_tendsto.eventually (gt_mem_nhds hlt)).mono fun _ hm ↦ hm.le
  -- Convergence `P.real (A m) → P.real (E_lt \ Z0)`
  have hA_prob_tendsto : Tendsto (fun m ↦ P.real (A m)) atTop (𝓝 (P.real (E_lt \ Z0))) := by
    have hm_enn : Tendsto (fun m ↦ P (A m)) atTop (𝓝 (P (⋃ m, A m))) :=
      tendsto_measure_iUnion_atTop hA_mono
    rw [hUnion_eq] at hm_enn
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hm_enn
  -- Bound `|P.real (A m) - gaussianQ (xm m)|` eventually and pass to the limit
  have hev_bound : ∀ᶠ m in atTop,
      |P.real (A m) - gaussianQ (xm m)| ≤
        (C₁ + C₀) * selfNormTruncScale P (X 0) n (xm m) * gaussianQ (xm m) := by
    refine hev_R.mono fun m hRm ↦ ?_
    have hxm_pos : 0 < xm m := by dsimp only [xm]; positivity
    have hmd_m := hmd hn hxm_pos hmeas hind hident hX2 hmean0 hvar hRm
    have hzero_m := hzero hn hxm_pos.le hmeas hind hident hX2 hvar (hRm.trans hρ₁_16)
    let Em : Set Ω := {ω | xm m * selfNormScale X n ω ≤ walkSum X n ω}
    have hdiff_Em : P.real Em - P.real (A m) ≤ P.real Z0 ∧ 0 ≤ P.real Em - P.real (A m) := by
      have hle : P.real (A m) ≤ P.real Em := measureReal_mono Set.sdiff_subset
      have hsub : Em ⊆ A m ∪ Z0 := fun ω hω ↦ by
        by_cases hz : ω ∈ Z0
        · exact Or.inr hz
        · exact Or.inl ⟨hω, hz⟩
      have hup : P.real Em ≤ P.real (A m) + P.real Z0 :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      exact ⟨by linarith only [hup], by linarith only [hle]⟩
    have htri : |P.real (A m) - gaussianQ (xm m)| ≤
        |P.real Em - gaussianQ (xm m)| + |P.real (A m) - P.real Em| := by
      have h := abs_add_le (P.real (A m) - P.real Em) (P.real Em - gaussianQ (xm m))
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
    have habs_diff : |P.real (A m) - P.real Em| = P.real Em - P.real (A m) := by
      rw [abs_sub_comm, abs_of_nonneg hdiff_Em.2]
    rw [habs_diff] at htri
    linarith only [htri, hmd_m, hdiff_Em.1, hzero_m]
  have hlhs_tendsto :
      Tendsto (fun m ↦ |P.real (A m) - gaussianQ (xm m)|) atTop
        (𝓝 |P.real (E_lt \ Z0) - gaussianQ x|) :=
    (hA_prob_tendsto.sub hQ_tendsto).abs
  have hrhs_tendsto :
      Tendsto (fun m ↦ (C₁ + C₀) * selfNormTruncScale P (X 0) n (xm m) * gaussianQ (xm m)) atTop
        (𝓝 ((C₁ + C₀) * selfNormTruncScale P (X 0) n x * gaussianQ x)) :=
    ((tendsto_const_nhds.mul hR_tendsto).mul hQ_tendsto)
  have hlim := le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto hev_bound
  -- Finally, check that `E_lt \ Z0 = E_lt`: on `Z0`, `selfNormScale X n ω = 0`, so every coordinate
  -- `X j ω = 0` (`j < n`), hence `walkSum X n ω = 0`, contradicting `0 < walkSum X n ω`.
  have hElt_eq : E_lt \ Z0 = E_lt := by
    ext ω
    simp only [Set.mem_sdiff, E_lt, Z0, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hlt hz0
    have hsq0 : ∑ j ∈ Finset.range n, X j ω ^ 2 = 0 := by
      rw [selfNormScale_def, selfNormSqSum_def, Real.sqrt_eq_zero'] at hz0
      exact le_antisymm hz0 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hall0 : ∀ j ∈ Finset.range n, X j ω = 0 := fun j hj ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq0 j hj)
    have hwalk0 : walkSum X n ω = 0 := by
      rw [walkSum_def]
      exact Finset.sum_eq_zero hall0
    rw [hz0, mul_zero, hwalk0] at hlt
    exact lt_irrefl 0 hlt
  rwa [hElt_eq] at hlim

/-- Explicit `[Nontrivial]` i.i.d. Rademacher witness confirming that all hypotheses of
`exists_selfNorm_sum_moderate_deviation` and `exists_selfNorm_sum_moderate_deviation_strict`
are simultaneously satisfiable (`P = Measure.infinitePi (fun _ ↦ rademacherMeasure)`, `x = 1`,
for a concrete sample size `n ≥ 1`). -/
theorem selfNorm_sum_moderate_deviation_rademacher_witness :
    let ν := TauCeti.Probability.rademacherMeasure
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    Nontrivial (ℕ → ℝ) ∧
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i)) ∧
      iIndepFun X P ∧
      (∀ i, IdentDistrib (X i) (X 0) P P) ∧
      Integrable (fun ω ↦ X 0 ω ^ 2) P ∧
      ∫ ω, X 0 ω ∂P = 0 ∧
      0 < ∫ ω, X 0 ω ^ 2 ∂P ∧
      ∀ ρ₀ > 0, ∃ n ≥ 1, selfNormTruncScale P (X 0) n 1 ≤ ρ₀ := by
  intro ν P X
  have hnt : Nontrivial (ℕ → ℝ) := inferInstance
  have hmp : ∀ i, MeasurePreserving (X i) P ν := fun i ↦
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i
  have hmeas : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ u ↦ u) (fun _ ↦ measurable_id)
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    { aemeasurable_fst := (hmeas i).aemeasurable
      aemeasurable_snd := (hmeas 0).aemeasurable
      map_eq := by rw [(hmp i).map_eq, (hmp 0).map_eq] }
  have hX2 : Integrable (fun ω ↦ X 0 ω ^ 2) P :=
    (hmp 0).integrable_comp_of_integrable
      (TauCeti.Probability.integrable_rademacherMeasure (fun u : ℝ ↦ u ^ 2))
  have hmean0 : ∫ ω, X 0 ω ∂P = 0 := by
    have hmap := integral_map (μ := P) (φ := X 0) (f := id)
      (hmeas 0).aemeasurable measurable_id.aestronglyMeasurable
    rw [(hmp 0).map_eq] at hmap
    exact hmap.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hvar1 : ∫ ω, X 0 ω ^ 2 ∂P = 1 := by
    rw [← integral_map (hmeas 0).aemeasurable (continuous_pow 2).aestronglyMeasurable,
      (hmp 0).map_eq, TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  refine ⟨hnt, inferInstance, hmeas, hind, hident, hX2, hmean0, by linarith only [hvar1], ?_⟩
  intro ρ₀ hρ₀
  obtain ⟨k, hk⟩ := exists_nat_gt (64 / ρ₀ ^ 2)
  refine ⟨max 4 (k + 1), by omega, ?_⟩
  set n := max 4 (k + 1)
  have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left 4 (k + 1)
  have hn_gt : 64 / ρ₀ ^ 2 < (n : ℝ) :=
    hk.trans_le (by exact_mod_cast (Nat.le_succ k).trans (le_max_right 4 (k + 1)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_ge4]
  have hsqn_ge2 : 2 ≤ Real.sqrt (n : ℝ) := by
    have h4 : (2 : ℝ) ^ 2 ≤ (n : ℝ) := by linarith only [hn_ge4]
    exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans_le (Real.sqrt_le_sqrt h4)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := by linarith only [hsqn_ge2]
  rw [selfNormTruncScale_def, hvar1]
  have hint : ∫ ω, selfNormTruncKernel ((1 + 1) * X 0 ω / (Real.sqrt 1 * Real.sqrt (n : ℝ))) ∂P =
      8 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have hfun : (fun ω : ℕ → ℝ ↦
        selfNormTruncKernel ((1 + 1) * X 0 ω / (Real.sqrt 1 * Real.sqrt (n : ℝ)))) =
        fun ω ↦ selfNormTruncKernel (2 * X 0 ω / Real.sqrt (n : ℝ)) := by
      ext ω; rw [Real.sqrt_one, one_mul]; ring_nf
    change ∫ ω, selfNormTruncKernel ((1 + 1) * X 0 ω / (Real.sqrt 1 * Real.sqrt (n : ℝ))) ∂P = _
    rw [hfun]
    have hg : Measurable (fun u : ℝ ↦ selfNormTruncKernel (2 * u / Real.sqrt (n : ℝ))) :=
      continuous_selfNormTruncKernel.measurable.comp
        ((measurable_const.mul measurable_id).div_const _)
    have hmap := integral_map (μ := P) (φ := X 0)
      (f := fun u : ℝ ↦ selfNormTruncKernel (2 * u / Real.sqrt (n : ℝ)))
      (hmeas 0).aemeasurable hg.aestronglyMeasurable
    rw [(hmp 0).map_eq] at hmap
    rw [← hmap, TauCeti.Probability.integral_rademacherMeasure]
    have hle1 : |2 * (1 : ℝ) / Real.sqrt (n : ℝ)| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one hsqn_pos]; linarith only [hsqn_ge2]
    have hle2 : |2 * (-1 : ℝ) / Real.sqrt (n : ℝ)| ≤ 1 := by
      rw [show 2 * (-1 : ℝ) / Real.sqrt (n : ℝ) = -(2 * (1 : ℝ) / Real.sqrt (n : ℝ)) by ring,
        abs_neg]
      exact hle1
    rw [selfNormTruncKernel_eq_abs_cube_of_abs_le_one hle1,
      selfNormTruncKernel_eq_abs_cube_of_abs_le_one hle2]
    have habs1 : |2 * (1 : ℝ) / Real.sqrt (n : ℝ)| = 2 / Real.sqrt (n : ℝ) := by
      rw [mul_one, abs_of_pos (by positivity)]
    have habs2 : |2 * (-1 : ℝ) / Real.sqrt (n : ℝ)| = 2 / Real.sqrt (n : ℝ) := by
      rw [show 2 * (-1 : ℝ) / Real.sqrt (n : ℝ) = -(2 / Real.sqrt (n : ℝ)) by ring,
        abs_neg, abs_of_pos (by positivity)]
    rw [habs1, habs2]
    have hcube : (2 / Real.sqrt (n : ℝ)) ^ 3 = 8 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      rw [div_pow, pow_succ (Real.sqrt (n : ℝ)) 2, Real.sq_sqrt hn_pos.le]; norm_num
    rw [hcube]; ring
  rw [hint]
  have h1 : (n : ℝ) * (8 / ((n : ℝ) * Real.sqrt (n : ℝ))) = 8 / Real.sqrt (n : ℝ) := by
    field_simp [hn_pos.ne', hsqn_pos.ne']
  rw [h1, div_le_iff₀ hsqn_pos]
  have hsq : 8 ^ 2 ≤ (ρ₀ * Real.sqrt (n : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn_pos.le]
    have := (div_lt_iff₀ (sq_pos_of_pos hρ₀)).mp hn_gt
    linarith only [this]
  nlinarith only [hsq, mul_pos hρ₀ hsqn_pos]

end

end ProbabilityTheory
