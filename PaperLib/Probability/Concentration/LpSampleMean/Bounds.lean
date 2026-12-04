module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.LpSampleMean.Smoothness
import PaperLib.Probability.Martingale.VonBahrEsseen
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Independence.Integration

/-!
# Expected Norm Bounds for Independent Sample Means in Finite-Dimensional `Lᵖ` Spaces

This module proves expectation bounds for the norm of the sample mean
`(m : ℝ)⁻¹ • ∑ i : Fin m, X i` of mutually independent zero-mean random vectors in
`PiLp p (fun _ : ι ↦ ℝ)` (and `PiLp p (fun _ : Fin d ↦ ℝ)`) across all regimes `1 < p ≤ ∞`.

## Main definitions

- `PaperLib.ProbabilityTheory.lpSampleExp`: the sample-mean decay exponent `q_p = p / (p - 1)` for
  `1 < p ≤ 2` and `q_p = 2` for `2 < p ≤ ∞` (`0` for `p ≤ 1`).
- `PaperLib.ProbabilityTheory.lpSampleConst`: the regime-dependent pre-factor `C_p`.

## Main results

- `PaperLib.ProbabilityTheory.lpSampleExp_def`,
  `PaperLib.ProbabilityTheory.lpSampleExp_of_le_one`,
  `PaperLib.ProbabilityTheory.lpSampleExp_of_le_two`,
  `PaperLib.ProbabilityTheory.lpSampleExp_of_two_lt`,
  `PaperLib.ProbabilityTheory.lpSampleExp_two`, `PaperLib.ProbabilityTheory.lpSampleExp_top`,
  `PaperLib.ProbabilityTheory.two_le_lpSampleExp`, `PaperLib.ProbabilityTheory.lpSampleExp_pos`:
  basic properties of `lpSampleExp`.
- `PaperLib.ProbabilityTheory.lpSampleConst_def`,
  `PaperLib.ProbabilityTheory.lpSampleConst_of_le_one`,
  `PaperLib.ProbabilityTheory.lpSampleConst_nonneg`,
  `PaperLib.ProbabilityTheory.lpSampleConst_le_of_le_two`,
  `PaperLib.ProbabilityTheory.lpSampleConst_eq_sqrt_of_two_le`,
  `PaperLib.ProbabilityTheory.lpSampleConst_top_eq`: basic properties of `lpSampleConst`.
- `PaperLib.ProbabilityTheory.iIndepFun.integral_norm_sum_rpow_le_piLp_of_le_two`,
  `PaperLib.ProbabilityTheory.iIndepFun.integral_norm_average_le_piLp_of_le_two`: dimension-free
  von Bahr–Esseen sample-mean bounds for `1 < p ≤ 2` (under `MemLp (X i) p μ` for sums).
- `PaperLib.ProbabilityTheory.iIndepFun.integral_norm_sum_sq_le_piLp_of_two_le`,
  `PaperLib.ProbabilityTheory.iIndepFun.integral_norm_average_le_piLp_of_two_le`: `(p - 1)`-
  smoothness sample-mean bounds for `2 ≤ p < ∞`.
- `PaperLib.ProbabilityTheory.iIndepFun.integral_norm_average_le_piLp_top`: finite-dimensional
  `L^∞` sample-mean bound via `PaperLib.PiLp.logEmbedExp d` for `1 ≤ d`.
- `PaperLib.ProbabilityTheory.iIndepFun.integral_norm_average_le_piLp`: unified sample-mean bound
  for all exponents `1 < p ≤ ∞` and all `d : ℕ`.

## References

- Bengt von Bahr and Carl-Gustav Esseen, *Inequalities for the rth Absolute Moment of a Sum of
  Random Variables, 1 ≤ r ≤ 2*, The Annals of Mathematical Statistics **36** (1965), no. 1,
  299–303, DOI `10.1214/aoms/1177700291`.
- Michel Ledoux and Michel Talagrand, *Probability in Banach Spaces*, Springer, 1991,
  DOI `10.1007/978-3-642-20212-4`.
- Iosif Pinelis, *Optimum Bounds for the Distributions of Martingales in Banach Spaces*,
  The Annals of Probability **22** (1994), no. 4, 1679–1706, DOI `10.1214/aop/1176988477`.
- Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge University Press, 2018, DOI `10.1017/9781108231596`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section Constants

/-- Sample-mean decay exponent `q_p`, equal to `p.toReal / (p.toReal - 1)` for `1 < p ≤ 2`,
`2` for `2 < p ≤ ∞`, and guarded to `0` for `p ≤ 1`. -/
def lpSampleExp (p : ℝ≥0∞) : ℝ :=
  if p ≤ 1 then 0 else if p ≤ 2 then p.toReal / (p.toReal - 1) else 2

/-- Defining formula for `PaperLib.ProbabilityTheory.lpSampleExp`. -/
theorem lpSampleExp_def (p : ℝ≥0∞) :
    lpSampleExp p = if p ≤ 1 then 0 else if p ≤ 2 then p.toReal / (p.toReal - 1) else 2 := by
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.lpSampleExp` for `p ≤ 1`. -/
theorem lpSampleExp_of_le_one {p : ℝ≥0∞} (hp : p ≤ 1) : lpSampleExp p = 0 := by
  simp [lpSampleExp_def, hp]

/-- Evaluation of `PaperLib.ProbabilityTheory.lpSampleExp` for `1 < p ≤ 2`. -/
theorem lpSampleExp_of_le_two {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    lpSampleExp p = p.toReal / (p.toReal - 1) := by
  simp [lpSampleExp_def, hp1.not_ge, hp2]

/-- Evaluation of `PaperLib.ProbabilityTheory.lpSampleExp` for `2 < p`. -/
theorem lpSampleExp_of_two_lt {p : ℝ≥0∞} (hp : 2 < p) : lpSampleExp p = 2 := by
  simp [lpSampleExp_def, (lt_trans (by norm_num : (1 : ℝ≥0∞) < 2) hp).not_ge, hp.not_ge]

@[simp, grind =]
theorem lpSampleExp_two : lpSampleExp 2 = 2 := by
  rw [lpSampleExp_of_le_two (by norm_num : (1 : ℝ≥0∞) < 2) le_rfl]
  norm_num

@[simp, grind =]
theorem lpSampleExp_top : lpSampleExp ⊤ = 2 :=
  lpSampleExp_of_two_lt (by simp)

/-- For every `1 < p`, the sample-mean decay exponent satisfies `2 ≤ lpSampleExp p`. -/
theorem two_le_lpSampleExp {p : ℝ≥0∞} (hp : 1 < p) : 2 ≤ lpSampleExp p := by
  rcases le_or_gt p 2 with hp2 | hp2
  · have hp_top : p ≠ ⊤ := (hp2.trans_lt (by simp)).ne
    have hp1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
    have hp2_real : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by simp) hp2
    rw [lpSampleExp_of_le_two hp hp2, le_div_iff₀ (sub_pos.mpr hp1)]
    linarith
  · rw [lpSampleExp_of_two_lt hp2]

/-- For every `1 < p`, the sample-mean decay exponent `lpSampleExp p` is strictly positive. -/
theorem lpSampleExp_pos {p : ℝ≥0∞} (hp : 1 < p) : 0 < lpSampleExp p :=
  lt_of_lt_of_le zero_lt_two (two_le_lpSampleExp hp)

/-- Regime-dependent pre-factor `C_p` for `d`-dimensional `Lᵖ` sample-mean inequalities:
`Real.exp 1 * Real.sqrt (2 * Real.log (2 * d))` at `p = ⊤` (`1 ≤ d`, `0` at `d = 0`),
`2 ^ ((2 - p.toReal) / p.toReal)` for `1 < p ≤ 2`, `Real.sqrt (p.toReal - 1)` for `2 < p < ⊤`,
and guarded to `0` for `p ≤ 1`. -/
def lpSampleConst (d : ℕ) (p : ℝ≥0∞) : ℝ :=
  if p ≤ 1 then 0
  else if p = ⊤ then
    if d = 0 then 0 else Real.exp 1 * Real.sqrt (2 * Real.log (2 * d))
  else if p ≤ 2 then (2 : ℝ) ^ ((2 - p.toReal) / p.toReal)
  else Real.sqrt (p.toReal - 1)

/-- Defining formula for `PaperLib.ProbabilityTheory.lpSampleConst`. -/
theorem lpSampleConst_def (d : ℕ) (p : ℝ≥0∞) :
    lpSampleConst d p =
      if p ≤ 1 then 0
      else if p = ⊤ then
        if d = 0 then 0 else Real.exp 1 * Real.sqrt (2 * Real.log (2 * d))
      else if p ≤ 2 then (2 : ℝ) ^ ((2 - p.toReal) / p.toReal)
      else Real.sqrt (p.toReal - 1) := by
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.lpSampleConst` for `p ≤ 1`. -/
theorem lpSampleConst_of_le_one {d : ℕ} {p : ℝ≥0∞} (hp : p ≤ 1) : lpSampleConst d p = 0 := by
  simp [lpSampleConst_def, hp]

/-- The sample-mean pre-factor `lpSampleConst d p` is always nonnegative. -/
theorem lpSampleConst_nonneg (d : ℕ) (p : ℝ≥0∞) : 0 ≤ lpSampleConst d p := by
  rw [lpSampleConst_def]
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact mul_nonneg (Real.exp_pos 1).le (Real.sqrt_nonneg _)
  · exact Real.rpow_nonneg zero_le_two _
  · exact Real.sqrt_nonneg _

@[simp, grind =]
theorem lpSampleConst_two (d : ℕ) : lpSampleConst d 2 = 1 := by
  rw [lpSampleConst_def, ite_eq_right (not_le.mpr (by norm_num : (1 : ℝ≥0∞) < 2)),
    ite_eq_right (by simp), ite_eq_left le_rfl]
  norm_num

@[simp, grind =]
theorem lpSampleConst_zero_top : lpSampleConst 0 ⊤ = 0 := by
  rw [lpSampleConst_def, ite_eq_right (not_le.mpr (by simp : (1 : ℝ≥0∞) < ⊤)),
    ite_eq_left rfl, ite_eq_left rfl]

/-- For `1 < p ≤ 2`, the sample-mean pre-factor satisfies `lpSampleConst d p ≤ 2`. -/
theorem lpSampleConst_le_of_le_two {d : ℕ} {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    lpSampleConst d p ≤ 2 := by
  have hp_top : p ≠ ⊤ := (hp2.trans_lt (by simp)).ne
  have hp1_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hexp_le : (2 - p.toReal) / p.toReal ≤ 1 :=
    (div_le_one (zero_lt_one.trans hp1_real)).mpr (by linarith)
  rw [lpSampleConst_def, ite_eq_right hp1.not_ge, ite_eq_right hp_top, ite_eq_left hp2]
  calc
    (2 : ℝ) ^ ((2 - p.toReal) / p.toReal) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
    _ = 2 := Real.rpow_one 2

/-- For `2 ≤ p < ∞`, the sample-mean pre-factor equals `Real.sqrt (p.toReal - 1)`. -/
theorem lpSampleConst_eq_sqrt_of_two_le {d : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp_top : p ≠ ⊤) :
    lpSampleConst d p = Real.sqrt (p.toReal - 1) := by
  rcases eq_or_lt_of_le hp2 with rfl | h2p
  · norm_num
  · rw [lpSampleConst_def,
      ite_eq_right (not_le.mpr (lt_trans (by norm_num : (1 : ℝ≥0∞) < 2) h2p)),
      ite_eq_right hp_top, ite_eq_right (not_le.mpr h2p)]

/-- Factorization of `lpSampleConst d ⊤` into
`Real.exp 1 * Real.sqrt 2 * Real.sqrt (Real.log (2 * d))` for `1 ≤ d`. -/
theorem lpSampleConst_top_eq {d : ℕ} (hd : 1 ≤ d) :
    lpSampleConst d ⊤ = Real.exp 1 * Real.sqrt 2 * Real.sqrt (Real.log (2 * d)) := by
  rw [lpSampleConst_def, ite_eq_right (not_le.mpr (by simp : (1 : ℝ≥0∞) < ⊤)),
    ite_eq_left rfl, ite_eq_right (Nat.ne_of_gt hd), Real.sqrt_mul zero_le_two, mul_assoc]

end Constants

section Helpers

private lemma rpow_integral_le_integral_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f μ)
    (hfq_int : Integrable (fun ω ↦ f ω ^ q) μ) :
    (∫ ω, f ω ∂μ) ^ q ≤ ∫ ω, f ω ^ q ∂μ :=
  (convexOn_rpow hq).map_integral_le
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))
    isClosed_Ici (ae_of_all _ fun ω ↦ Set.mem_Ici.mpr (hf_nn ω)) hf_int hfq_int

private lemma integral_proj_eq_zero {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Ω → PiLp p (fun _ : ι ↦ ℝ)} (hf : Integrable f μ)
    (hmean : ∫ ω, f ω ∂μ = 0) (j : ι) :
    ∫ ω, f ω j ∂μ = 0 := by
  simpa [PiLp.proj_apply, hmean] using
    (PiLp.proj p (𝕜 := ℝ) (fun _ : ι ↦ ℝ) j).integral_comp_comm hf

private lemma integral_inv_smul_norm {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (hm : 1 ≤ m) (f : Ω → E) :
    ∫ ω, ‖(m : ℝ)⁻¹ • f ω‖ ∂μ = (m : ℝ)⁻¹ * ∫ ω, ‖f ω‖ ∂μ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  simp_rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos), integral_const_mul]

end Helpers

section RegimeOne

/-- Coordinatewise von Bahr–Esseen inequality in `PiLp p (fun _ : ι ↦ ℝ)` for `1 < p ≤ 2` under
finite `p`-th moments:
`∫ ω, ‖∑ i : Fin m, X i ω‖ ^ p.toReal ∂μ ≤`
`2 ^ (2 - p.toReal) * ∑ i : Fin m, ∫ ω, ‖X i ω‖ ^ p.toReal ∂μ`. -/
theorem iIndepFun.integral_norm_sum_rpow_le_piLp_of_le_two
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p ≤ 2)
    {X : Fin m → Ω → PiLp p (fun _ : ι ↦ ℝ)}
    (h_indep : iIndepFun X μ) (hX : ∀ i, MemLp (X i) p μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, ‖∑ i : Fin m, X i ω‖ ^ p.toReal ∂μ ≤
      (2 : ℝ) ^ (2 - p.toReal) * ∑ i : Fin m, ∫ ω, ‖X i ω‖ ^ p.toReal ∂μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hp_top : p ≠ ⊤ := (hp2.trans_lt (by simp)).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp1_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp2_real : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by simp) hp2
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp1_real
  have hnorm_eq : ∀ v : PiLp p (fun _ : ι ↦ ℝ), ‖v‖ ^ p.toReal = ∑ j : ι, |v j| ^ p.toReal := by
    intro v
    have hsum_nn : 0 ≤ ∑ j : ι, |v j| ^ p.toReal :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [PiLp.norm_eq_sum hp_pos v]
    simpa [Real.norm_eq_abs, one_div] using Real.rpow_inv_rpow hsum_nn hp_pos.ne'
  have hX_rpow_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖X i ω‖ ^ p.toReal) μ := fun i ↦
    memLp_one_iff_integrable.mp ((hX i).norm_rpow hp0 hp_top)
  have hS_memp : MemLp (fun ω ↦ ∑ i : Fin m, X i ω) p μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ hX i
  have hS_rpow_int : Integrable (fun ω ↦ ‖∑ i : Fin m, X i ω‖ ^ p.toReal) μ :=
    memLp_one_iff_integrable.mp (hS_memp.norm_rpow hp0 hp_top)
  have hcoord_meas : ∀ (j : ι) (i : Fin m), AEMeasurable (fun ω ↦ X i ω j) μ := fun j i ↦
    (PiLp.continuous_apply p (fun _ : ι ↦ ℝ) j).measurable.comp_aemeasurable (hX i).aemeasurable
  have hcoord_int : ∀ (j : ι) (i : Fin m), Integrable (fun ω ↦ |X i ω j| ^ p.toReal) μ :=
    fun j i ↦ by
      refine (hX_rpow_int i).mono'
        (((continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).measurable.comp_aemeasurable
          (hcoord_meas j i)).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (PiLp.norm_apply_le (X i ω) j) hp_pos.le
  have hcoord_sum_int : ∀ j : ι, Integrable (fun ω ↦ |∑ i : Fin m, X i ω j| ^ p.toReal) μ :=
    fun j ↦ by
      have hsm : AEMeasurable (fun ω ↦ ∑ i : Fin m, X i ω j) μ := by
        convert Finset.aemeasurable_sum Finset.univ fun i _ ↦ hcoord_meas j i
        simp only [Finset.sum_apply]
      refine hS_rpow_int.mono'
        (((continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).measurable.comp_aemeasurable
          hsm).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have h_eq : ∑ i : Fin m, X i ω j = (∑ i : Fin m, X i ω) j := by simp
      rw [h_eq]
      exact Real.rpow_le_rpow (abs_nonneg _) (PiLp.norm_apply_le (∑ i : Fin m, X i ω) j) hp_pos.le
  have hX_int : ∀ i : Fin m, Integrable (X i) μ := fun i ↦
    ((hX i).mono_exponent hp1.le).integrable le_rfl
  have hcoord_bound : ∀ j : ι,
      ∫ ω, |∑ i : Fin m, X i ω j| ^ p.toReal ∂μ ≤
        (2 : ℝ) ^ (2 - p.toReal) * ∑ i : Fin m, ∫ ω, |X i ω j| ^ p.toReal ∂μ := fun j ↦ by
    have h_indep_j : iIndepFun (fun i ω ↦ X i ω j) μ :=
      h_indep.comp (fun _ x ↦ x j) fun _ ↦ (PiLp.continuous_apply p (fun _ : ι ↦ ℝ) j).measurable
    exact h_indep_j.integral_abs_sum_rpow_le hp1_real hp2_real (fun i _ ↦ hcoord_meas j i)
      (fun i _ ↦ hcoord_int j i) (fun i _ ↦ integral_proj_eq_zero (hX_int i) (hmean i) j)
  have hsum_apply : ∀ ω, ‖∑ i : Fin m, X i ω‖ ^ p.toReal =
      ∑ j : ι, |∑ i : Fin m, X i ω j| ^ p.toReal := fun ω ↦ by
    rw [hnorm_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h_eq : (∑ i : Fin m, X i ω) j = ∑ i : Fin m, X i ω j := by simp
    rw [h_eq]
  calc
    ∫ ω, ‖∑ i : Fin m, X i ω‖ ^ p.toReal ∂μ
        = ∫ ω, ∑ j : ι, |∑ i : Fin m, X i ω j| ^ p.toReal ∂μ := by simp_rw [hsum_apply]
    _ = ∑ j : ι, ∫ ω, |∑ i : Fin m, X i ω j| ^ p.toReal ∂μ :=
          integral_finsetSum Finset.univ fun j _ ↦ hcoord_sum_int j
    _ ≤ ∑ j : ι, (2 : ℝ) ^ (2 - p.toReal) * ∑ i : Fin m, ∫ ω, |X i ω j| ^ p.toReal ∂μ :=
          Finset.sum_le_sum fun j _ ↦ hcoord_bound j
    _ = (2 : ℝ) ^ (2 - p.toReal) * ∑ i : Fin m, ∑ j : ι, ∫ ω, |X i ω j| ^ p.toReal ∂μ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (2 : ℝ) ^ (2 - p.toReal) * ∑ i : Fin m, ∫ ω, ∑ j : ι, |X i ω j| ^ p.toReal ∂μ := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (integral_finsetSum Finset.univ fun j _ ↦ hcoord_int j i).symm
    _ = (2 : ℝ) ^ (2 - p.toReal) * ∑ i : Fin m, ∫ ω, ‖X i ω‖ ^ p.toReal ∂μ := by
          simp_rw [hnorm_eq]

/-- Sample-mean expectation bound in `PiLp p (fun _ : ι ↦ ℝ)` for `1 < p ≤ 2`:
`∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ ≤`
`2 ^ ((2 - p.toReal) / p.toReal) * σ / m ^ (1 / lpSampleExp p)`. -/
theorem iIndepFun.integral_norm_average_le_piLp_of_le_two
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 1 ≤ m) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p ≤ 2)
    {σ : ℝ} (hσ : 0 ≤ σ) {X : Fin m → Ω → PiLp p (fun _ : ι ↦ ℝ)}
    (h_indep : iIndepFun X μ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ ≤
      (2 : ℝ) ^ ((2 - p.toReal) / p.toReal) * σ / (m : ℝ) ^ (1 / lpSampleExp p) := by
  have hp_top : p ≠ ⊤ := (hp2.trans_lt (by simp)).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp1_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp2_real : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by simp) hp2
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp1_real
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hX_rpow_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖X i ω‖ ^ p.toReal) μ := fun i ↦
    memLp_one_iff_integrable.mp (((hX i).mono_exponent hp2).norm_rpow hp0 hp_top)
  have hX_sq_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ := fun i ↦
    (memLp_two_iff_integrable_sq_norm (hX i).aestronglyMeasurable).1 (hX i)
  have hX_rpow_le : ∀ i : Fin m, ∫ ω, ‖X i ω‖ ^ p.toReal ∂μ ≤ σ ^ p.toReal := fun i ↦ by
    have hq : 1 ≤ 2 / p.toReal := (one_le_div hp_pos).mpr hp2_real
    have hpow : (fun ω ↦ (‖X i ω‖ ^ p.toReal) ^ (2 / p.toReal)) = fun ω ↦ ‖X i ω‖ ^ 2 := by
      ext ω
      rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_pos.ne',
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hj := rpow_integral_le_integral_rpow hq (fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (hX_rpow_int i) (hpow ▸ hX_sq_int i)
    rw [hpow] at hj
    have hj_le : (∫ ω, ‖X i ω‖ ^ p.toReal ∂μ) ^ (2 / p.toReal) ≤ σ ^ 2 := hj.trans (hvar i)
    have h_nn : 0 ≤ ∫ ω, ‖X i ω‖ ^ p.toReal ∂μ :=
      integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _
    have h_rpow := Real.rpow_le_rpow (Real.rpow_nonneg h_nn _) hj_le
      (div_nonneg hp_pos.le zero_le_two)
    rw [← Real.rpow_mul h_nn, show (2 / p.toReal) * (p.toReal / 2) = 1 by field_simp,
      Real.rpow_one, ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ,
      show ((2 : ℕ) : ℝ) * (p.toReal / 2) = p.toReal by ring] at h_rpow
    exact h_rpow
  have hS_mem2 : MemLp (fun ω ↦ ∑ i : Fin m, X i ω) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ hX i
  have hS_norm_int : Integrable (fun ω ↦ ‖∑ i : Fin m, X i ω‖) μ :=
    ((hS_mem2.mono_exponent one_le_two).integrable le_rfl).norm
  have hS_rpow_int : Integrable (fun ω ↦ ‖∑ i : Fin m, X i ω‖ ^ p.toReal) μ :=
    memLp_one_iff_integrable.mp ((hS_mem2.mono_exponent hp2).norm_rpow hp0 hp_top)
  have hj_S : (∫ ω, ‖∑ i : Fin m, X i ω‖ ∂μ) ^ p.toReal ≤
      (2 : ℝ) ^ (2 - p.toReal) * ((m : ℝ) * σ ^ p.toReal) := by
    calc
      (∫ ω, ‖∑ i : Fin m, X i ω‖ ∂μ) ^ p.toReal
          ≤ ∫ ω, ‖∑ i : Fin m, X i ω‖ ^ p.toReal ∂μ :=
            rpow_integral_le_integral_rpow hp1_real.le (fun _ ↦ norm_nonneg _)
              hS_norm_int hS_rpow_int
      _ ≤ (2 : ℝ) ^ (2 - p.toReal) * ∑ i : Fin m, ∫ ω, ‖X i ω‖ ^ p.toReal ∂μ :=
            iIndepFun.integral_norm_sum_rpow_le_piLp_of_le_two hp1 hp2 h_indep
              (fun i ↦ (hX i).mono_exponent hp2) hmean
      _ ≤ (2 : ℝ) ^ (2 - p.toReal) * ∑ _i : Fin m, σ ^ p.toReal := by
            gcongr with i _
            exact hX_rpow_le i
      _ = (2 : ℝ) ^ (2 - p.toReal) * ((m : ℝ) * σ ^ p.toReal) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have h_sum_norm : ∫ ω, ‖∑ i : Fin m, X i ω‖ ∂μ ≤
      (2 : ℝ) ^ ((2 - p.toReal) / p.toReal) * ((m : ℝ) ^ (1 / p.toReal) * σ) := by
    have h_nn : 0 ≤ ∫ ω, ‖∑ i : Fin m, X i ω‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    have h_rpow := Real.rpow_le_rpow (Real.rpow_nonneg h_nn _) hj_S (one_div_nonneg.mpr hp_pos.le)
    rw [← Real.rpow_mul h_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (mul_nonneg hm_pos.le (Real.rpow_nonneg hσ _)),
      Real.mul_rpow hm_pos.le (Real.rpow_nonneg hσ _),
      ← Real.rpow_mul zero_le_two, mul_one_div,
      ← Real.rpow_mul hσ, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h_rpow
    exact h_rpow
  have hexp_eq : (m : ℝ)⁻¹ * (m : ℝ) ^ (1 / p.toReal) = ((m : ℝ) ^ (1 / lpSampleExp p))⁻¹ := by
    rw [lpSampleExp_of_le_two hp1 hp2, one_div, one_div_div,
      ← Real.rpow_neg hm_pos.le, ← Real.rpow_neg_one (m : ℝ), ← Real.rpow_add hm_pos]
    congr 1
    field_simp
    ring
  rw [integral_inv_smul_norm hm]
  calc
    (m : ℝ)⁻¹ * ∫ ω, ‖∑ i : Fin m, X i ω‖ ∂μ
        ≤ (m : ℝ)⁻¹ * ((2 : ℝ) ^ ((2 - p.toReal) / p.toReal) * ((m : ℝ) ^ (1 / p.toReal) * σ)) :=
          mul_le_mul_of_nonneg_left h_sum_norm (inv_nonneg.mpr hm_pos.le)
    _ = (2 : ℝ) ^ ((2 - p.toReal) / p.toReal) * σ * ((m : ℝ)⁻¹ * (m : ℝ) ^ (1 / p.toReal)) := by
          ring
    _ = (2 : ℝ) ^ ((2 - p.toReal) / p.toReal) * σ / (m : ℝ) ^ (1 / lpSampleExp p) := by
          rw [hexp_eq]
          ring

end RegimeOne

section RegimeTwo

/-- Second-moment sum inequality in `PiLp p (fun _ : ι ↦ ℝ)` for `2 ≤ p < ∞`:
`∫ ω, ‖∑ i : Fin m, X i ω‖ ^ 2 ∂μ ≤ (p.toReal - 1) * ∑ i : Fin m, ∫ ω, ‖X i ω‖ ^ 2 ∂μ`. -/
theorem iIndepFun.integral_norm_sum_sq_le_piLp_of_two_le
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_top : p ≠ ⊤)
    {X : Fin m → Ω → PiLp p (fun _ : ι ↦ ℝ)}
    (h_indep : iIndepFun X μ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, ‖∑ i : Fin m, X i ω‖ ^ 2 ∂μ ≤
      (p.toReal - 1) * ∑ i : Fin m, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  let F : ℕ → Finset (Fin m) := fun k ↦ Finset.univ.filter fun i : Fin m ↦ i.val < k
  have hprefix : ∀ k : ℕ, k ≤ m →
      ∫ ω, ‖∑ i ∈ F k, X i ω‖ ^ 2 ∂μ ≤
        (p.toReal - 1) * ∑ i ∈ F k, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
    intro k hk
    induction k with
    | zero =>
      have hF0 : F 0 = ∅ := by ext i; simp [F]
      simp [hF0]
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      let k₀ : Fin m := ⟨k, hk_lt⟩
      have hk_not_mem : k₀ ∉ F k := by simp [F, k₀]
      have hF_succ : F (k + 1) = insert k₀ (F k) := by
        ext i
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, k₀]
        omega
      let S : Ω → PiLp p (fun _ : ι ↦ ℝ) := fun ω ↦ ∑ i ∈ F k, X i ω
      have hS_mem2 : MemLp S 2 μ := memLp_finsetSum (F k) fun i _ ↦ hX i
      have hS1_mem2 : MemLp (fun ω ↦ S ω + X k₀ ω) 2 μ := hS_mem2.add (hX k₀)
      have hS_sq_int : Integrable (fun ω ↦ ‖S ω‖ ^ 2) μ :=
        (memLp_two_iff_integrable_sq_norm hS_mem2.aestronglyMeasurable).1 hS_mem2
      have hS1_sq_int : Integrable (fun ω ↦ ‖S ω + X k₀ ω‖ ^ 2) μ :=
        (memLp_two_iff_integrable_sq_norm hS1_mem2.aestronglyMeasurable).1 hS1_mem2
      have hXk_sq_int : Integrable (fun ω ↦ ‖X k₀ ω‖ ^ 2) μ :=
        (memLp_two_iff_integrable_sq_norm (hX k₀).aestronglyMeasurable).1 (hX k₀)
      have hS_indep : IndepFun (fun ω (i : F k) ↦ X i ω)
          (fun ω (i : ({k₀} : Finset (Fin m))) ↦ X i ω) μ :=
        h_indep.indepFun_finset₀ (F k) {k₀} (Finset.disjoint_singleton_right.mpr hk_not_mem)
          fun i ↦ (hX i).aemeasurable
      have hind_j : ∀ j : ι,
          IndepFun (fun ω ↦ PaperLib.PiLp.lpSqHalfGrad p (S ω) j) (fun ω ↦ X k₀ ω j) μ :=
        fun j ↦ by
        have hφ_meas : Measurable (fun v : F k → PiLp p (fun _ : ι ↦ ℝ) ↦
            PaperLib.PiLp.lpSqHalfGrad p (∑ i : F k, v i) j) :=
          (PaperLib.PiLp.measurable_lpSqHalfGrad p j).comp
            (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
        have hψ_meas : Measurable (fun w : ({k₀} : Finset (Fin m)) → PiLp p (fun _ : ι ↦ ℝ) ↦
            w ⟨k₀, Finset.mem_singleton_self k₀⟩ j) :=
          (PiLp.continuous_apply p (fun _ : ι ↦ ℝ) j).measurable.comp
            (measurable_pi_apply (⟨k₀, Finset.mem_singleton_self k₀⟩ : ({k₀} : Finset (Fin m))))
        refine (hS_indep.comp hφ_meas hψ_meas).congr (.of_forall fun ω ↦ ?_) ae_eq_rfl
        dsimp only [Function.comp_def, S]
        rw [Finset.sum_coe_sort (F k) fun i ↦ X i ω]
      have hgrad_aesm : ∀ j : ι,
          AEStronglyMeasurable (fun ω ↦ PaperLib.PiLp.lpSqHalfGrad p (S ω) j) μ :=
        fun j ↦ ((PaperLib.PiLp.measurable_lpSqHalfGrad p j).comp_aemeasurable
          hS_mem2.aemeasurable).aestronglyMeasurable
      have hXk_aesm : ∀ j : ι, AEStronglyMeasurable (fun ω ↦ X k₀ ω j) μ := fun j ↦
        (PiLp.continuous_apply p (fun _ : ι ↦ ℝ) j).comp_aestronglyMeasurable
          (hX k₀).aestronglyMeasurable
      have hcross_term_int : ∀ j : ι,
          Integrable (fun ω ↦ PaperLib.PiLp.lpSqHalfGrad p (S ω) j * X k₀ ω j) μ := fun j ↦ by
        have hgrad_int : Integrable (fun ω ↦ PaperLib.PiLp.lpSqHalfGrad p (S ω) j) μ :=
          ((hS_mem2.of_le (hgrad_aesm j) (.of_forall fun ω ↦
            PaperLib.PiLp.abs_lpSqHalfGrad_le_norm (one_le_two.trans hp2) hp_top (S ω)
              j)).mono_exponent one_le_two).integrable le_rfl
        have hXk_int : Integrable (fun ω ↦ X k₀ ω j) μ :=
          (((hX k₀).of_le (hXk_aesm j) (.of_forall fun ω ↦
            PiLp.norm_apply_le (X k₀ ω) j)).mono_exponent one_le_two).integrable le_rfl
        exact (hind_j j).integrable_mul hgrad_int hXk_int
      have hXk_int1 : Integrable (X k₀) μ := ((hX k₀).mono_exponent one_le_two).integrable le_rfl
      have hcross_term_zero : ∀ j : ι,
          ∫ ω, PaperLib.PiLp.lpSqHalfGrad p (S ω) j * X k₀ ω j ∂μ = 0 := fun j ↦ by
        rw [(hind_j j).integral_fun_mul_eq_mul_integral (hgrad_aesm j) (hXk_aesm j),
          integral_proj_eq_zero hXk_int1 (hmean k₀) j, mul_zero]
      have hcross_int : Integrable
          (fun ω ↦ 2 * ∑ j : ι, PaperLib.PiLp.lpSqHalfGrad p (S ω) j * X k₀ ω j) μ :=
        (integrable_finsetSum Finset.univ fun j _ ↦ hcross_term_int j).const_mul 2
      have hcross_zero :
          ∫ ω, 2 * ∑ j : ι, PaperLib.PiLp.lpSqHalfGrad p (S ω) j * X k₀ ω j ∂μ = 0 := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hcross_term_int j]
        simp [hcross_term_zero]
      have hpt : ∀ ω, ‖S ω + X k₀ ω‖ ^ 2 ≤
          ‖S ω‖ ^ 2 + 2 * ∑ j : ι, PaperLib.PiLp.lpSqHalfGrad p (S ω) j * X k₀ ω j +
            (p.toReal - 1) * ‖X k₀ ω‖ ^ 2 :=
        fun ω ↦ PaperLib.PiLp.norm_add_sq_le hp2 hp_top (S ω) (X k₀ ω)
      have hint_mono : ∫ ω, ‖S ω + X k₀ ω‖ ^ 2 ∂μ ≤
          ∫ ω, ‖S ω‖ ^ 2 ∂μ + (p.toReal - 1) * ∫ ω, ‖X k₀ ω‖ ^ 2 ∂μ := by
        have h_mono := integral_mono hS1_sq_int
          ((hS_sq_int.fun_add hcross_int).fun_add (hXk_sq_int.const_mul (p.toReal - 1))) hpt
        rw [integral_add (hS_sq_int.fun_add hcross_int) (hXk_sq_int.const_mul (p.toReal - 1)),
          integral_add hS_sq_int hcross_int, hcross_zero, add_zero] at h_mono
        rw [integral_const_mul] at h_mono
        exact h_mono
      have h_eq_sum : ∀ ω, ∑ i ∈ F (k + 1), X i ω = S ω + X k₀ ω := fun ω ↦ by
        rw [hF_succ, Finset.sum_insert hk_not_mem, add_comm]
      simp_rw [h_eq_sum]
      calc
        ∫ ω, ‖S ω + X k₀ ω‖ ^ 2 ∂μ
            ≤ ∫ ω, ‖S ω‖ ^ 2 ∂μ + (p.toReal - 1) * ∫ ω, ‖X k₀ ω‖ ^ 2 ∂μ := hint_mono
        _ ≤ (p.toReal - 1) * ∑ i ∈ F k, ∫ ω, ‖X i ω‖ ^ 2 ∂μ +
              (p.toReal - 1) * ∫ ω, ‖X k₀ ω‖ ^ 2 ∂μ := by
            gcongr
            exact ih (Nat.le_of_succ_le hk)
        _ = (p.toReal - 1) * ∑ i ∈ F (k + 1), ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
            rw [hF_succ, Finset.sum_insert hk_not_mem, mul_add, add_comm]
  have hFm : F m = Finset.univ := by
    ext i
    simp [F]
  simpa [hFm] using hprefix m le_rfl

/-- Sample-mean expectation bound in `PiLp p (fun _ : ι ↦ ℝ)` for `2 ≤ p < ∞`:
`∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ ≤ Real.sqrt (p.toReal - 1) * σ / Real.sqrt m`. -/
theorem iIndepFun.integral_norm_average_le_piLp_of_two_le
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 1 ≤ m) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_top : p ≠ ⊤)
    {σ : ℝ} (hσ : 0 ≤ σ) {X : Fin m → Ω → PiLp p (fun _ : ι ↦ ℝ)}
    (h_indep : iIndepFun X μ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ ≤
      Real.sqrt (p.toReal - 1) * σ / Real.sqrt m := by
  have hp2_real : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hS_mem2 : MemLp (fun ω ↦ ∑ i : Fin m, X i ω) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ hX i
  have hS_norm_int : Integrable (fun ω ↦ ‖∑ i : Fin m, X i ω‖) μ :=
    ((hS_mem2.mono_exponent one_le_two).integrable le_rfl).norm
  have hS_sq_int : Integrable (fun ω ↦ ‖∑ i : Fin m, X i ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hS_mem2.aestronglyMeasurable).1 hS_mem2
  have hj_S : (∫ ω, ‖∑ i : Fin m, X i ω‖ ∂μ) ^ 2 ≤ (p.toReal - 1) * (m : ℝ) * σ ^ 2 := by
    have hpow : (fun ω ↦ ‖∑ i : Fin m, X i ω‖ ^ (2 : ℝ)) =
        fun ω ↦ ‖∑ i : Fin m, X i ω‖ ^ 2 := by
      ext ω
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hj := rpow_integral_le_integral_rpow one_le_two (fun _ ↦ norm_nonneg _)
      hS_norm_int (hpow ▸ hS_sq_int)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hj
    calc
      (∫ ω, ‖∑ i : Fin m, X i ω‖ ∂μ) ^ 2
          ≤ ∫ ω, ‖∑ i : Fin m, X i ω‖ ^ 2 ∂μ := by simpa [hpow] using hj
      _ ≤ (p.toReal - 1) * ∑ i : Fin m, ∫ ω, ‖X i ω‖ ^ 2 ∂μ :=
            iIndepFun.integral_norm_sum_sq_le_piLp_of_two_le hp2 hp_top h_indep hX hmean
      _ ≤ (p.toReal - 1) * ∑ _i : Fin m, σ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hvar i) (by linarith)
      _ = (p.toReal - 1) * (m : ℝ) * σ ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have h_sum_norm : ∫ ω, ‖∑ i : Fin m, X i ω‖ ∂μ ≤
      Real.sqrt (p.toReal - 1) * Real.sqrt m * σ := by
    have hsqrt := Real.sqrt_le_sqrt hj_S
    rw [Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _),
      Real.sqrt_mul (mul_nonneg (by linarith) hm_pos.le),
      Real.sqrt_mul (by linarith), Real.sqrt_sq hσ] at hsqrt
    exact hsqrt
  have h_inv_sqrt : (m : ℝ)⁻¹ * Real.sqrt m = (Real.sqrt m)⁻¹ := by
    have hsq_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    field_simp [hsq_pos.ne']
    rw [Real.sq_sqrt hm_pos.le]
  rw [integral_inv_smul_norm hm]
  calc
    (m : ℝ)⁻¹ * ∫ ω, ‖∑ i : Fin m, X i ω‖ ∂μ
        ≤ (m : ℝ)⁻¹ * (Real.sqrt (p.toReal - 1) * Real.sqrt m * σ) :=
          mul_le_mul_of_nonneg_left h_sum_norm (inv_nonneg.mpr hm_pos.le)
    _ = Real.sqrt (p.toReal - 1) * σ * ((m : ℝ)⁻¹ * Real.sqrt m) := by ring
    _ = Real.sqrt (p.toReal - 1) * σ / Real.sqrt m := by rw [h_inv_sqrt, div_eq_mul_inv]

end RegimeTwo

section RegimeThreeAndUnified

/-- Sample-mean expectation bound in `PiLp ⊤ (fun _ : Fin d ↦ ℝ)` for `1 ≤ d`:
`∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ ≤`
`Real.exp 1 * Real.sqrt (2 * Real.log (2 * d)) * σ / Real.sqrt m`. -/
theorem iIndepFun.integral_norm_average_le_piLp_top
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 ≤ σ)
    {X : Fin m → Ω → PiLp ⊤ (fun _ : Fin d ↦ ℝ)}
    (h_indep : iIndepFun X μ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ ≤
      Real.exp 1 * Real.sqrt (2 * Real.log (2 * d)) * σ / Real.sqrt m := by
  let r : ℝ≥0∞ := PaperLib.PiLp.logEmbedExp d
  have hr2 : 2 ≤ r := PaperLib.PiLp.two_le_logEmbedExp d
  have hr_top : r ≠ ⊤ := PaperLib.PiLp.logEmbedExp_ne_top d
  have hr1 : 1 ≤ r := one_le_two.trans hr2
  have : Fact (1 ≤ r) := ⟨hr1⟩
  let T : PiLp ⊤ (fun _ : Fin d ↦ ℝ) →L[ℝ] PiLp r (fun _ : Fin d ↦ ℝ) :=
    (PiLp.continuousLinearEquiv r ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
      (PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap
  let Y : Fin m → Ω → PiLp r (fun _ : Fin d ↦ ℝ) := fun i ω ↦ T (X i ω)
  have hT_apply : ∀ v : PiLp ⊤ (fun _ : Fin d ↦ ℝ),
      T v = WithLp.toLp r (WithLp.ofLp v) := fun _ ↦ rfl
  have hT_norm_ge : ∀ v : PiLp ⊤ (fun _ : Fin d ↦ ℝ), ‖v‖ ≤ ‖T v‖ := fun v ↦ by
    rw [hT_apply]
    simpa using PaperLib.PiLp.norm_toLp_top_le_norm_toLp hr1 hr_top (WithLp.ofLp v)
  have hT_norm_le : ∀ v : PiLp ⊤ (fun _ : Fin d ↦ ℝ), ‖T v‖ ≤ Real.exp 1 * ‖v‖ := fun v ↦ by
    rw [hT_apply]
    simpa using PaperLib.PiLp.norm_toLp_logEmbedExp_le_exp_mul hd (WithLp.ofLp v)
  have hY_indep : iIndepFun Y μ :=
    h_indep.comp (fun _ ↦ T) fun _ ↦ T.continuous.measurable
  have hY_mem2 : ∀ i, MemLp (Y i) 2 μ := fun i ↦ T.comp_memLp' (hX i)
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂μ = 0 := fun i ↦ by
    have hX_int : Integrable (X i) μ := ((hX i).mono_exponent one_le_two).integrable le_rfl
    dsimp only [Y]
    rw [T.integral_comp_comm hX_int, hmean i, map_zero]
  have hY_var : ∀ i, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ ≤ (Real.exp 1 * σ) ^ 2 := fun i ↦ by
    have hX_sq : Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (hX i).aestronglyMeasurable).1 (hX i)
    have hY_sq : Integrable (fun ω ↦ ‖Y i ω‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (hY_mem2 i).aestronglyMeasurable).1 (hY_mem2 i)
    have hpt : ∀ ω, ‖Y i ω‖ ^ 2 ≤ (Real.exp 1) ^ 2 * ‖X i ω‖ ^ 2 := fun ω ↦ by
      have h1 : ‖Y i ω‖ ≤ Real.exp 1 * ‖X i ω‖ := hT_norm_le (X i ω)
      nlinarith [norm_nonneg (Y i ω), mul_nonneg (Real.exp_pos 1).le (norm_nonneg (X i ω))]
    have hm_le := (integral_mono hY_sq (hX_sq.const_mul _) hpt).trans_eq (integral_const_mul _ _)
    calc
      ∫ ω, ‖Y i ω‖ ^ 2 ∂μ ≤ (Real.exp 1) ^ 2 * ∫ ω, ‖X i ω‖ ^ 2 ∂μ := hm_le
      _ ≤ (Real.exp 1) ^ 2 * σ ^ 2 := mul_le_mul_of_nonneg_left (hvar i) (sq_nonneg _)
      _ = (Real.exp 1 * σ) ^ 2 := by ring
  have hY_bound := iIndepFun.integral_norm_average_le_piLp_of_two_le hm hr2 hr_top
    (mul_nonneg (Real.exp_pos 1).le hσ) hY_indep hY_mem2 hY_mean hY_var
  have hX_avg_int : Integrable (fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖) μ :=
    (((memLp_finsetSum Finset.univ fun i _ ↦ hX i).const_smul (m : ℝ)⁻¹).mono_exponent
      one_le_two).integrable le_rfl |>.norm
  have hY_avg_int : Integrable (fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, Y i ω‖) μ :=
    (((memLp_finsetSum Finset.univ fun i _ ↦ hY_mem2 i).const_smul (m : ℝ)⁻¹).mono_exponent
      one_le_two).integrable le_rfl |>.norm
  have h_mono : ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ ≤
      ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, Y i ω‖ ∂μ := by
    refine integral_mono hX_avg_int hY_avg_int fun ω ↦ ?_
    rw [show (m : ℝ)⁻¹ • ∑ i : Fin m, Y i ω = T ((m : ℝ)⁻¹ • ∑ i : Fin m, X i ω) by
      simp [Y, map_smul, map_sum]]
    exact hT_norm_ge _
  have hsub_le : Real.sqrt (r.toReal - 1) ≤ Real.sqrt (2 * Real.log (2 * d)) :=
    Real.sqrt_le_sqrt (PaperLib.PiLp.logEmbedExp_sub_one_le hd)
  calc
    ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ
        ≤ Real.sqrt (r.toReal - 1) * (Real.exp 1 * σ) / Real.sqrt m := h_mono.trans hY_bound
    _ ≤ Real.sqrt (2 * Real.log (2 * d)) * (Real.exp 1 * σ) / Real.sqrt m := by gcongr
    _ = Real.exp 1 * Real.sqrt (2 * Real.log (2 * d)) * σ / Real.sqrt m := by ring

/-- Unified expected norm bound for the sample mean of mutually independent zero-mean random
vectors in `PiLp p (fun _ : Fin d ↦ ℝ)` for every exponent `1 < p ≤ ∞`. -/
theorem iIndepFun.integral_norm_average_le_piLp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d m : ℕ} (hm : 1 ≤ m) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    {σ : ℝ} (hσ : 0 ≤ σ) {X : Fin m → Ω → PiLp p (fun _ : Fin d ↦ ℝ)}
    (h_indep : iIndepFun X μ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ ≤
      lpSampleConst d p * σ / (m : ℝ) ^ (1 / lpSampleExp p) := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    by_cases hd0 : d = 0
    · subst hd0
      have hzero : ∀ v : PiLp ⊤ (fun _ : Fin 0 ↦ ℝ), v = 0 := fun v ↦ PiLp.ext fun j ↦ j.elim0
      have hlhs : ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ = 0 := by
        simp_rw [hzero ((m : ℝ)⁻¹ • ∑ i : Fin m, X i _), norm_zero, integral_zero]
      rw [hlhs, lpSampleConst_zero_top, zero_mul, zero_div]
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      rw [lpSampleConst_def, ite_eq_right hp1.not_ge, ite_eq_left rfl, ite_eq_right hd0,
        lpSampleExp_top, ← Real.sqrt_eq_rpow]
      exact iIndepFun.integral_norm_average_le_piLp_top hd1 hm hσ h_indep hX hmean hvar
  · rcases le_or_gt p 2 with hp2 | hp2
    · rw [lpSampleConst_def, ite_eq_right hp1.not_ge, ite_eq_right hp_top, ite_eq_left hp2]
      exact iIndepFun.integral_norm_average_le_piLp_of_le_two hm hp1 hp2 hσ h_indep hX hmean hvar
    · rw [lpSampleConst_eq_sqrt_of_two_le hp2.le hp_top, lpSampleExp_of_two_lt hp2,
        ← Real.sqrt_eq_rpow]
      exact iIndepFun.integral_norm_average_le_piLp_of_two_le hm hp2.le hp_top hσ h_indep hX hmean
        hvar

end RegimeThreeAndUnified

end PaperLib.ProbabilityTheory

end
