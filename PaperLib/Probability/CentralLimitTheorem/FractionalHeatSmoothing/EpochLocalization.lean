module

public import PaperLib.Probability.CentralLimitTheorem.FractionalHeatSmoothing.Desmoothing
public import PaperLib.Probability.CentralLimitTheorem.MartingaleBerryEsseen.HeatSmoothing

import PaperLib.Probability.Martingale.Trajectorial.DiscreteDoob
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Cubic Heat-Step Remainder and Fractional-Moment Dyadic Epoch Localization

This module establishes the cubic one-step Gaussian heat-equation remainder, telescoping smooth
cumulative-distribution comparison, and weighted Doob–Burkholder $L^4$ epoch localization for clean
fractional-moment martingales in `ProbabilityTheory.haeuslerCleanSet`.

## Main declarations

* `ProbabilityTheory.integral_condExp_sq_rpow_le_rpow`: conditional $L^q$ contraction
  $\int v^q \, d\nu \le \int |f|^{2q} \, d\nu$ ($q \ge 1$) when
  $\nu[f^2 \mid m] =^{\mathrm{a.e.}} v \ge 0$.
* `ProbabilityTheory.abs_heat_step_remainder_cubic_le`: pointwise cubic heat-step remainder bound
  with factor $|d|^3 + v^{3/2}$ obtained by local scale specialization of
  `ProbabilityTheory.abs_heat_step_remainder_le`.
* `ProbabilityTheory.abs_integral_cdf_smooth_sub_cubic_le`: telescoping cubic Lindeberg–heat bound
  for `ProbabilityTheory.IsCleanUnitQVMartingale`.
* `ProbabilityTheory.integral_inv_one_add_pow_four_le_of_pad_fractional`: fourth-power shell
  localization bound controlled by `ProbabilityTheory.haeuslerCleanSup`.
* `ProbabilityTheory.sum_epoch_integral_le_fractional`: predictable stopping-epoch integral bound
  via $G^{1/4}$-weighted Doob–Burkholder $L^4$ localization.
* `ProbabilityTheory.exists_nontrivial_epochLocalization_bool`: fair-coin non-vacuity witness for
  `ProbabilityTheory.abs_integral_cdf_smooth_sub_cubic_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Section 3: Cubic heat telescoping and dyadic epoch bound for `haeuslerCleanSup` -/

section CubicHeatAndEpochBound

private lemma abs_cdf_gaussianReal_zero_one_sub_le_local (a b : ℝ) :
    |cdf (gaussianReal 0 1) a - cdf (gaussianReal 0 1) b| ≤ |a - b| := by
  have hpdf_le (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
    have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt zero_le_one (by positivity), one_pow]; linarith [Real.two_le_pi]
    have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
    exact (mul_le_mul (inv_le_one_of_one_le₀ hpi) hexp (Real.exp_pos _).le (by positivity)).trans_eq
      (one_mul 1)
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x ↦ cdf (gaussianReal 0 1) x) (f' := gaussianPDFReal 0 1)
    (fun x _ ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).hasDerivWithinAt)
    (fun x _ ↦ by rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]; exact hpdf_le x)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using hm


private lemma abs_sq_rpow_eq_local (x q : ℝ) : |(x ^ 2)| ^ q = |x| ^ (2 * q) := by
  rw [abs_of_nonneg (sq_nonneg x), ← sq_abs, ← Real.rpow_natCast |x| 2,
    ← Real.rpow_mul (abs_nonneg x)]
  congr 1

/-- Conditional $L^q$ contraction ($q \ge 1$) for nonnegative conditional variances
`ν[f^2 | m] =ᵐ[ν] v`: `∫ v^q ∂ν ≤ ∫ |f|^(2*q) ∂ν`. -/
theorem integral_condExp_sq_rpow_le_rpow {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {ν : Measure Ω} {f v : Ω → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hf_sm : StronglyMeasurable f) (hf_int : Integrable (fun ω ↦ |f ω| ^ (2 * q)) ν)
    (hv_sm : StronglyMeasurable v) (hv_nn : ∀ ω, 0 ≤ v ω)
    (hv_cond : ν[fun ω ↦ f ω ^ 2 | m] =ᵐ[ν] v) :
    Integrable (fun ω ↦ v ω ^ q) ν ∧
      ∫ ω, v ω ^ q ∂ν ≤ ∫ ω, |f ω| ^ (2 * q) ∂ν := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq1 : 1 ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hsq_m : AEStronglyMeasurable (fun ω ↦ f ω ^ 2) ν := (hf_sm.pow 2).aestronglyMeasurable
  have hsq_lp : MemLp (fun ω ↦ f ω ^ 2) (ENNReal.ofReal q) ν := by
    refine (integrable_norm_rpow_iff hsq_m hq_ne0 hq_top).mp ?_
    rw [ENNReal.toReal_ofReal hq0.le]
    exact hf_int.congr (.of_forall fun ω ↦ by
      change |f ω| ^ (2 * q) = ‖f ω ^ 2‖ ^ q
      rw [Real.norm_eq_abs, abs_sq_rpow_eq_local])
  have hcond_lp : MemLp (ν[fun ω ↦ f ω ^ 2 | m]) (ENNReal.ofReal q) ν := hsq_lp.condExp hq1
  have hint_c : Integrable (fun ω ↦ |ν[fun ω' ↦ f ω' ^ 2 | m] ω| ^ q) ν := by
    have h := (integrable_norm_rpow_iff hcond_lp.aestronglyMeasurable hq_ne0 hq_top).mpr hcond_lp
    rw [ENNReal.toReal_ofReal hq0.le] at h
    exact h.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs])
  have hvq_ae : (fun ω ↦ |ν[fun ω' ↦ f ω' ^ 2 | m] ω| ^ q) =ᵐ[ν] fun ω ↦ v ω ^ q := by
    filter_upwards [hv_cond] with ω hω
    rw [hω, abs_of_nonneg (hv_nn ω)]
  have hvq_int : Integrable (fun ω ↦ v ω ^ q) ν := hint_c.congr hvq_ae
  have _ : StronglyMeasurable v := hv_sm
  refine ⟨hvq_int, (integral_congr_ae hvq_ae.symm).trans_le ?_⟩
  have hle_norm : eLpNorm (ν[fun ω ↦ f ω ^ 2 | m]) (ENNReal.ofReal q) ν ≤
      eLpNorm (fun ω ↦ f ω ^ 2) (ENNReal.ofReal q) ν :=
    eLpNorm_condExp_le_eLpNorm (m := m) (fun ω ↦ f ω ^ 2) hq1
  have h1 : ∫⁻ ω, ‖ν[fun ω' ↦ f ω' ^ 2 | m] ω‖ₑ ^ q ∂ν =
      eLpNorm (ν[fun ω ↦ f ω ^ 2 | m]) (ENNReal.ofReal q) ν ^ q := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_top hcond_lp.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
      ENNReal.rpow_one]
  have h2 : ∫⁻ ω, ‖f ω ^ 2‖ₑ ^ q ∂ν =
      eLpNorm (fun ω ↦ f ω ^ 2) (ENNReal.ofReal q) ν ^ q := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_top hsq_lp.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
      ENNReal.rpow_one]
  have hint_d : Integrable (fun ω ↦ |(f ω ^ 2)| ^ q) ν :=
    hf_int.congr (.of_forall fun ω ↦ (abs_sq_rpow_eq_local (f ω) q).symm)
  have hof1 : ENNReal.ofReal (∫ ω, |ν[fun ω' ↦ f ω' ^ 2 | m] ω| ^ q ∂ν) =
      eLpNorm (ν[fun ω ↦ f ω ^ 2 | m]) (ENNReal.ofReal q) ν ^ q := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_c (.of_forall fun _ ↦ by positivity), ← h1]
    exact lintegral_congr fun ω ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le, Real.eNorm_eq_ofReal_abs]
  have hof2 : ENNReal.ofReal (∫ ω, |(f ω ^ 2)| ^ q ∂ν) =
      eLpNorm (fun ω ↦ f ω ^ 2) (ENNReal.ofReal q) ν ^ q := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_d (.of_forall fun _ ↦ by positivity), ← h2]
    exact lintegral_congr fun ω ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le, Real.eNorm_eq_ofReal_abs]
  have heq_d : ∫ ω, |(f ω ^ 2)| ^ q ∂ν = ∫ ω, |f ω| ^ (2 * q) ∂ν :=
    integral_congr_ae (.of_forall fun ω ↦ abs_sq_rpow_eq_local (f ω) q)
  rw [← heq_d, ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ by positivity), hof1, hof2]
  exact ENNReal.rpow_le_rpow hle_norm hq0.le

/-- Cubic one-step Gaussian heat-equation Taylor remainder bound with $|d|^3 + v^{3/2}$
numerator. -/
theorem abs_heat_step_remainder_cubic_le {y S d v t₁ ε : ℝ} (ht₁ : 0 < t₁) (hε : 0 < ε)
    (hd : |d| ≤ ε) (hv0 : 0 ≤ v) (hv : v ≤ ε ^ 2) (hε_le : ε ≤ Real.sqrt t₁ / 4) :
    let σ := Real.sqrt t₁
    let z := (y - S) / σ
    |cdf (gaussianReal 0 1) ((y - (S + d)) / σ) -
      cdf (gaussianReal 0 1) ((y - S) / Real.sqrt (t₁ + v)) +
      gaussianPDFReal 0 1 z * (d / σ) +
      (z / 2) * gaussianPDFReal 0 1 z * ((d ^ 2 - v) / t₁)| ≤
      35 * ((|d| ^ 3 + v ^ (3 / 2 : ℝ)) / σ ^ 3) * Real.exp (-z ^ 2 / 8) := by
  intro σ z
  set ε_loc : ℝ := max |d| (Real.sqrt v)
  have hε_loc_nn : 0 ≤ ε_loc := le_max_of_le_left (abs_nonneg d)
  rcases eq_or_lt_of_le hε_loc_nn with h0 | hpos
  · have hd0 : d = 0 :=
      abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans_eq h0.symm) (abs_nonneg d))
    have hv_eq0 : v = 0 := by
      have hsq0 : Real.sqrt v ≤ 0 := (le_max_right _ _).trans_eq h0.symm
      exact (Real.sqrt_eq_zero hv0).mp (le_antisymm hsq0 (Real.sqrt_nonneg v))
    rw [hd0, hv_eq0]; dsimp only [σ]
    simp only [add_zero, zero_pow two_ne_zero, zero_div, mul_zero, sub_self, abs_zero]
    positivity
  · have hσ_pos : 0 < σ := Real.sqrt_pos.mpr ht₁
    have hε_loc_le : ε_loc ≤ ε := max_le hd (Real.sqrt_le_iff.mpr ⟨hε.le, hv⟩)
    have hv_loc : v ≤ ε_loc ^ 2 := by
      rw [← Real.sq_sqrt hv0]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg v) (le_max_right _ _) 2
    have hrem := abs_heat_step_remainder_le (y := y) (S := S) (d := d) (v := v)
      ht₁ hpos (le_max_left _ _) hv0 hv_loc (hε_loc_le.trans hε_le)
    refine hrem.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have hnum : 20 * (ε_loc * d ^ 2) + 15 * (ε_loc * v) ≤ 35 * (|d| ^ 3 + v ^ (3 / 2 : ℝ)) := by
      have hv32 : Real.sqrt v * v = v ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' hv0 (by norm_num)]
        congr 1; norm_num
      rcases le_total |d| (Real.sqrt v) with hle | hle
      · have hloc : ε_loc = Real.sqrt v := max_eq_right hle
        have hd2_le : d ^ 2 ≤ v := by
          rw [← sq_abs, ← Real.sq_sqrt hv0]
          exact pow_le_pow_left₀ (abs_nonneg d) hle 2
        rw [hloc]
        have hm1 : Real.sqrt v * d ^ 2 ≤ v ^ (3 / 2 : ℝ) :=
          (mul_le_mul_of_nonneg_left hd2_le (Real.sqrt_nonneg v)).trans_eq hv32
        linarith [pow_nonneg (abs_nonneg d) 3, hv32]
      · have hloc : ε_loc = |d| := max_eq_left hle
        have hv_le_d2 : v ≤ d ^ 2 := by
          rw [← Real.sq_sqrt hv0, ← sq_abs d]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg v) hle 2
        rw [hloc]
        have hm1 : |d| * d ^ 2 = |d| ^ 3 := by rw [← sq_abs]; ring
        have hm2 : |d| * v ≤ |d| ^ 3 :=
          (mul_le_mul_of_nonneg_left hv_le_d2 (abs_nonneg d)).trans_eq hm1
        linarith [Real.rpow_nonneg hv0 (3 / 2 : ℝ)]
    rw [show 20 * (ε_loc * d ^ 2 / σ ^ 3) + 15 * (ε_loc * v / σ ^ 3) =
        (20 * (ε_loc * d ^ 2) + 15 * (ε_loc * v)) / σ ^ 3 by ring,
      show 35 * ((|d| ^ 3 + v ^ (3 / 2 : ℝ)) / σ ^ 3) =
        (35 * (|d| ^ 3 + v ^ (3 / 2 : ℝ))) / σ ^ 3 by ring]
    exact div_le_div_of_nonneg_right hnum (pow_nonneg hσ_pos.le 3)

private lemma mul_gaussianPDFReal_zero_one_le_local (z : ℝ) :
    |z| * gaussianPDFReal 0 1 z ≤ 1 := by
  have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt zero_le_one (by positivity), one_pow]; linarith [Real.two_le_pi]
  have h1 : |z| ≤ Real.exp (z ^ 2 / 2) := by
    rcases le_or_gt |z| 1 with hz | hz
    · exact hz.trans (Real.one_le_exp (by positivity))
    · exact (show |z| ≤ 1 + z ^ 2 / 2 by nlinarith [sq_nonneg (|z| - 1), sq_abs z]).trans
        (by linarith [Real.add_one_le_exp (z ^ 2 / 2)])
  rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
  calc |z| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2))
      ≤ |z| * Real.exp (-z ^ 2 / 2) := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (inv_le_one_of_one_le₀ hpi) (Real.exp_pos _).le) (abs_nonneg z)).trans_eq (by ring)
    _ ≤ Real.exp (z ^ 2 / 2) * Real.exp (-z ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, show z ^ 2 / 2 + -z ^ 2 / 2 = 0 by ring, Real.exp_zero]

private lemma integral_mul_bdd_condExp_eq_local {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {F X Y : Ω → ℝ} {C : ℝ}
    (hF : StronglyMeasurable[m] F) (hFb : ∀ ω, |F ω| ≤ C) (hX : Integrable X μ)
    (hY : μ[X | m] =ᵐ[μ] Y) :
    Integrable (fun ω ↦ F ω * X ω) μ ∧ ∫ ω, F ω * X ω ∂μ = ∫ ω, F ω * Y ω ∂μ := by
  have hnorm (ω : Ω) : ‖F ω‖ ≤ C := (Real.norm_eq_abs _).trans_le (hFb ω)
  refine ⟨Integrable.bdd_mul hX (hF.mono hm).aestronglyMeasurable (.of_forall hnorm), ?_⟩
  have hpull : μ[fun ω ↦ F ω * X ω | m] =ᵐ[μ] fun ω ↦ F ω * Y ω :=
    (condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) hm hF hX C (.of_forall hnorm)).trans
      (hY.mono fun ω hω ↦ by dsimp only [ContinuousLinearMap.mul_apply']; rw [hω])
  rw [← integral_condExp hm, integral_congr_ae hpull]

/-- Telescoping cubic Lindeberg–heat bound for a clean unit-QV `ε`-bounded martingale. -/
theorem abs_integral_cdf_smooth_sub_cubic_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {ℱ : Filtration ℕ mΩ} {d v : ℕ → Ω → ℝ}
    {m : ℕ} {ε δ_sm : ℝ} (hε : 0 < ε) (hδ4 : 4 * ε ≤ δ_sm)
    (hclean : IsCleanUnitQVMartingale m ε ν ℱ d v) (y : ℝ) :
    let S : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ Finset.range j, d i ω
    let R : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ Finset.Ico j m, v i ω
    let σ : ℕ → Ω → ℝ := fun j ω ↦ Real.sqrt (R (j + 1) ω + δ_sm ^ 2)
    |∫ ω, cdf (gaussianReal 0 1) ((y - S m ω) / δ_sm) ∂ν -
      cdf (gaussianReal 0 1) (y / Real.sqrt (1 + δ_sm ^ 2))| ≤
      35 * ∑ j ∈ Finset.range m, ∫ ω,
        ((|d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) / σ j ω ^ 3) *
          Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ∂ν := by
  intro S R σ
  rcases (isCleanUnitQVMartingale_iff m ε ν ℱ d v).mp hclean with
    ⟨hd_sm, hd_bdd, hd_cond, hv_sm, hv_bdd, hv_cond, hv_sum⟩
  have hδ : 0 < δ_sm := by linarith
  have hS_sm (j : ℕ) (hj : j ≤ m) : StronglyMeasurable[ℱ j] (S j) :=
    Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      (hd_sm i ((Finset.mem_range.mp hi).trans_le hj)).mono
        (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
  have hR_eq (j : ℕ) (hj : j ≤ m) (ω : Ω) : R j ω = 1 - ∑ i ∈ Finset.range j, v i ω := by
    have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ v i ω) hj
    dsimp only [R]; linarith [hv_sum ω]
  have hR_nn (j : ℕ) (ω : Ω) : 0 ≤ R j ω :=
    Finset.sum_nonneg fun i hi ↦ (hv_bdd i (Finset.mem_Ico.mp hi).2 ω).1
  have hR_step (j : ℕ) (hj : j < m) (ω : Ω) : R j ω = v j ω + R (j + 1) ω := by
    dsimp only [R]; rw [← Finset.sum_Ico_consecutive (f := fun i ↦ v i ω)
      (Nat.le_succ j) (Nat.succ_le_of_lt hj), Nat.Ico_succ_singleton, Finset.sum_singleton]
  have hR1_sm (j : ℕ) (hj : j < m) : StronglyMeasurable[ℱ j] (R (j + 1)) := by
    rw [funext (hR_eq (j + 1) (Nat.succ_le_of_lt hj))]
    let _ : MeasurableSpace Ω := ℱ j
    exact stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      (hv_sm i ((Finset.mem_range.mp hi).trans_le hj)).mono
        (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
  let g : ℕ → Ω → ℝ := fun j ω ↦ cdf (gaussianReal 0 1) ((y - S j ω) / Real.sqrt (R j ω + δ_sm ^ 2))
  have hg_sm (j : ℕ) (hj : j ≤ m) : StronglyMeasurable (g j) := by
    have hR_amb : StronglyMeasurable (R j) := by
      rw [funext (hR_eq j hj)]
      exact stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
        (hv_sm i ((Finset.mem_range.mp hi).trans_le hj)).mono (ℱ.le i))
    have hden_sm : StronglyMeasurable (fun ω ↦ Real.sqrt (R j ω + δ_sm ^ 2)) :=
      Real.continuous_sqrt.comp_stronglyMeasurable (hR_amb.add stronglyMeasurable_const)
    have harg_sm : StronglyMeasurable (fun ω ↦ (y - S j ω) / Real.sqrt (R j ω + δ_sm ^ 2)) :=
      (stronglyMeasurable_const.sub ((hS_sm j hj).mono (ℱ.le j))).div hden_sm
    exact ((cdf (gaussianReal 0 1)).mono.measurable.comp harg_sm.measurable).stronglyMeasurable
  have hg_int (j : ℕ) (hj : j ≤ m) : Integrable (g j) ν :=
    Integrable.of_bound (hg_sm j hj).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
  have hstep (j : ℕ) (hj : j < m) :
      |∫ ω, g (j + 1) ω ∂ν - ∫ ω, g j ω ∂ν| ≤
        35 * ∫ ω, ((|d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) / σ j ω ^ 3) *
          Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ∂ν := by
    let t₁ : Ω → ℝ := fun ω ↦ R (j + 1) ω + δ_sm ^ 2
    let z : Ω → ℝ := fun ω ↦ (y - S j ω) / σ j ω
    have ht₁_ge (ω : Ω) : δ_sm ^ 2 ≤ t₁ ω := by dsimp [t₁]; linarith [hR_nn (j + 1) ω]
    have hσ_ge (ω : Ω) : δ_sm ≤ σ j ω := by
      rw [← Real.sqrt_sq hδ.le]; exact Real.sqrt_le_sqrt (ht₁_ge ω)
    have ht₁_sm : StronglyMeasurable[ℱ j] t₁ := by
      let _ : MeasurableSpace Ω := ℱ j; exact (hR1_sm j hj).add stronglyMeasurable_const
    have hσ_sm : StronglyMeasurable[ℱ j] (σ j) :=
      Real.continuous_sqrt.comp_stronglyMeasurable ht₁_sm
    have hz_sm : StronglyMeasurable[ℱ j] z := by
      let _ : MeasurableSpace Ω := ℱ j
      exact (stronglyMeasurable_const.sub (hS_sm j hj.le)).div hσ_sm
    have hφ_cont : Continuous (gaussianPDFReal 0 1) := by
      have heq : gaussianPDFReal 0 1 =
          fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
        ext x; simp [gaussianPDFReal_def]
      rw [heq]; fun_prop
    let F₁ : Ω → ℝ := fun ω ↦ gaussianPDFReal 0 1 (z ω) / σ j ω
    let F₂ : Ω → ℝ := fun ω ↦ ((z ω / 2) * gaussianPDFReal 0 1 (z ω)) / t₁ ω
    have hF₁_sm : StronglyMeasurable[ℱ j] F₁ := by
      let _ : MeasurableSpace Ω := ℱ j
      exact (hφ_cont.comp_stronglyMeasurable hz_sm).div hσ_sm
    have hF₂_sm : StronglyMeasurable[ℱ j] F₂ := by
      let _ : MeasurableSpace Ω := ℱ j
      exact ((hz_sm.div stronglyMeasurable_const).mul
        (hφ_cont.comp_stronglyMeasurable hz_sm)).div ht₁_sm
    have hF₁_bdd (ω : Ω) : |F₁ ω| ≤ δ_sm⁻¹ := by
      dsimp only [F₁]
      have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt zero_le_one (by positivity), one_pow]; linarith [Real.two_le_pi]
      have hφ1 : gaussianPDFReal 0 1 (z ω) ≤ 1 := by
        rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
        exact (mul_le_mul (inv_le_one_of_one_le₀ hpi)
          (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (z ω)]))
          (Real.exp_pos _).le (by positivity)).trans_eq (one_mul 1)
      rw [abs_div, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _),
        abs_of_pos (hδ.trans_le (hσ_ge ω)), div_le_iff₀ (hδ.trans_le (hσ_ge ω))]
      calc gaussianPDFReal 0 1 (z ω) ≤ 1 := hφ1
        _ = δ_sm⁻¹ * δ_sm := (inv_mul_cancel₀ hδ.ne').symm
        _ ≤ δ_sm⁻¹ * σ j ω := mul_le_mul_of_nonneg_left (hσ_ge ω) (inv_nonneg.mpr hδ.le)
    have hF₂_bdd (ω : Ω) : |F₂ ω| ≤ 1 / δ_sm ^ 2 := by
      dsimp only [F₂]
      have hzφ : |(z ω / 2) * gaussianPDFReal 0 1 (z ω)| ≤ 1 := by
        rw [abs_mul, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
          abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
        linarith [mul_gaussianPDFReal_zero_one_le_local (z ω),
          mul_nonneg (abs_nonneg (z ω)) (gaussianPDFReal_nonneg 0 1 (z ω))]
      rw [abs_div, abs_of_pos ((sq_pos_of_pos hδ).trans_le (ht₁_ge ω)),
        div_le_iff₀ ((sq_pos_of_pos hδ).trans_le (ht₁_ge ω))]
      calc |(z ω / 2) * gaussianPDFReal 0 1 (z ω)| ≤ 1 := hzφ
        _ = (1 / δ_sm ^ 2) * δ_sm ^ 2 := by field_simp [hδ.ne']
        _ ≤ (1 / δ_sm ^ 2) * t₁ ω := mul_le_mul_of_nonneg_left (ht₁_ge ω) (by positivity)
    have hd_int : Integrable (d j) ν :=
      Integrable.of_bound ((hd_sm j hj).mono (ℱ.le (j + 1))).aestronglyMeasurable ε
        (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hd_bdd j hj ω))
    have hd2_int : Integrable (fun ω ↦ d j ω ^ 2) ν :=
      Integrable.of_bound (((hd_sm j hj).mono (ℱ.le (j + 1))).pow 2).aestronglyMeasurable (ε ^ 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg (d j ω)), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd j hj ω) 2)
    have hv_int : Integrable (v j) ν :=
      Integrable.of_bound ((hv_sm j hj).mono (ℱ.le j)).aestronglyMeasurable (ε ^ 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hv_bdd j hj ω).1]; exact (hv_bdd j hj ω).2)
    have hd2v_cond : ν[fun ω ↦ d j ω ^ 2 - v j ω | ℱ j] =ᵐ[ν] 0 :=
      (condExp_sub hd2_int hv_int (ℱ j)).trans (by
        have hvc := condExp_of_stronglyMeasurable (ℱ.le j) (hv_sm j hj) hv_int
        filter_upwards [hv_cond j hj] with ω hω; simp [Pi.sub_apply, hvc, hω])
    obtain ⟨h1_int, h1_eq⟩ := integral_mul_bdd_condExp_eq_local (ℱ.le j) hF₁_sm hF₁_bdd hd_int
      (hd_cond j hj)
    obtain ⟨h2_int, h2_eq⟩ := integral_mul_bdd_condExp_eq_local (ℱ.le j) hF₂_sm hF₂_bdd
      (hd2_int.sub hv_int) hd2v_cond
    simp only [Pi.zero_apply, mul_zero, integral_zero] at h1_eq h2_eq
    let lhs_fn : Ω → ℝ := fun ω ↦
      g (j + 1) ω - g j ω + F₁ ω * d j ω + F₂ ω * (d j ω ^ 2 - v j ω)
    let ker_fn : Ω → ℝ := fun ω ↦
      ((|d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) / σ j ω ^ 3) * Real.exp (-z ω ^ 2 / 8)
    have hker_int : Integrable ker_fn ν := by
      have hd_amb := (hd_sm j hj).mono (ℱ.le (j + 1))
      have hv_amb := (hv_sm j hj).mono (ℱ.le j)
      have hσ_amb := hσ_sm.mono (ℱ.le j)
      have hz_amb := hz_sm.mono (ℱ.le j)
      have hsm_k : StronglyMeasurable ker_fn :=
        ((((continuous_abs.comp_stronglyMeasurable hd_amb).pow 3).add
          ((Real.continuous_rpow_const (by positivity)).comp_stronglyMeasurable hv_amb)).div
          (hσ_amb.pow 3)).mul (Real.continuous_exp.comp_stronglyMeasurable
            (((hz_amb.pow 2).neg).div stronglyMeasurable_const))
      refine Integrable.of_bound hsm_k.aestronglyMeasurable (2 * ε ^ 3 / δ_sm ^ 3)
        (.of_forall fun ω ↦ ?_)
      dsimp only [ker_fn]
      have hσ_pos : 0 < σ j ω := hδ.trans_le (hσ_ge ω)
      have hnum_nn : 0 ≤ |d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ) :=
        add_nonneg (pow_nonneg (abs_nonneg _) 3) (Real.rpow_nonneg (hv_bdd j hj ω).1 _)
      rw [Real.norm_of_nonneg
        (mul_nonneg (div_nonneg hnum_nn (pow_pos hσ_pos 3).le) (Real.exp_pos _).le)]
      have hex1 : Real.exp (-z ω ^ 2 / 8) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (z ω)])
      have hv32_le : v j ω ^ (3 / 2 : ℝ) ≤ ε ^ 3 := by
        calc v j ω ^ (3 / 2 : ℝ) ≤ (ε ^ 2) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (hv_bdd j hj ω).1 (hv_bdd j hj ω).2 (by positivity)
          _ = ε ^ 3 := by
              rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le,
                show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hd3_le : |d j ω| ^ 3 ≤ ε ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hd_bdd j hj ω) 3
      refine (mul_le_of_le_one_right (div_nonneg hnum_nn (pow_pos hσ_pos 3).le) hex1).trans ?_
      rw [div_le_div_iff₀ (pow_pos hσ_pos 3) (pow_pos hδ 3)]
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ hδ.le (hσ_ge ω) 3)
        (pow_nonneg hδ.le 3) (by positivity)
    have hlhs_int : Integrable lhs_fn ν :=
      (((hg_int (j + 1) (Nat.succ_le_of_lt hj)).sub (hg_int j hj.le)).add h1_int).add h2_int
    have hpt (ω : Ω) : |lhs_fn ω| ≤ 35 * ker_fn ω := by
      have ht₁_pos : 0 < t₁ ω := (sq_pos_of_pos hδ).trans_le (ht₁_ge ω)
      have hε_le : ε ≤ Real.sqrt (t₁ ω) / 4 := by
        have := hσ_ge ω; dsimp only [σ] at this; linarith
      have hrem := abs_heat_step_remainder_cubic_le (y := y) (S := S j ω) (d := d j ω)
        (v := v j ω) ht₁_pos hε (hd_bdd j hj ω) (hv_bdd j hj ω).1 (hv_bdd j hj ω).2 hε_le
      have heq_l : lhs_fn ω =
          cdf (gaussianReal 0 1) ((y - (S j ω + d j ω)) / Real.sqrt (t₁ ω)) -
            cdf (gaussianReal 0 1) ((y - S j ω) / Real.sqrt (t₁ ω + v j ω)) +
            gaussianPDFReal 0 1 (z ω) * (d j ω / Real.sqrt (t₁ ω)) +
            (z ω / 2) * gaussianPDFReal 0 1 (z ω) * ((d j ω ^ 2 - v j ω) / t₁ ω) := by
        dsimp only [lhs_fn, g, F₁, F₂, z, σ, t₁]
        rw [show S (j + 1) ω = S j ω + d j ω from Finset.sum_range_succ _ j,
          hR_step j hj ω,
          show v j ω + R (j + 1) ω + δ_sm ^ 2 = R (j + 1) ω + δ_sm ^ 2 + v j ω by ring]
        ring
      have heq_r : 35 * ker_fn ω =
          35 * ((|d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) / Real.sqrt (t₁ ω) ^ 3) *
            Real.exp (-z ω ^ 2 / 8) := by
        dsimp only [ker_fn, σ, t₁]; ring
      rw [heq_l, heq_r]; exact hrem
    have hint_lhs : ∫ ω, lhs_fn ω ∂ν = ∫ ω, g (j + 1) ω ∂ν - ∫ ω, g j ω ∂ν := by
      have ha1 := integral_add
        (((hg_int (j + 1) (Nat.succ_le_of_lt hj)).sub (hg_int j hj.le)).add h1_int) h2_int
      have ha2 := integral_add
        ((hg_int (j + 1) (Nat.succ_le_of_lt hj)).sub (hg_int j hj.le)) h1_int
      have hs := integral_sub (hg_int (j + 1) (Nat.succ_le_of_lt hj)) (hg_int j hj.le)
      simp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2 hs h2_eq
      dsimp only [lhs_fn]; linarith
    calc |∫ ω, g (j + 1) ω ∂ν - ∫ ω, g j ω ∂ν|
        = |∫ ω, lhs_fn ω ∂ν| := by rw [hint_lhs]
      _ ≤ ∫ ω, |lhs_fn ω| ∂ν := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm lhs_fn
      _ ≤ ∫ ω, 35 * ker_fn ω ∂ν := integral_mono hlhs_int.abs (hker_int.const_mul 35) hpt
      _ = 35 * ∫ ω, ker_fn ω ∂ν := integral_const_mul 35 ker_fn
  have hg0 : ∫ ω, g 0 ω ∂ν = cdf (gaussianReal 0 1) (y / Real.sqrt (1 + δ_sm ^ 2)) := by
    have heq : g 0 = fun _ ↦ cdf (gaussianReal 0 1) (y / Real.sqrt (1 + δ_sm ^ 2)) := by
      ext ω; simp [g, S, hR_eq 0 (Nat.zero_le m) ω]
    rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hgm : g m = fun ω ↦ cdf (gaussianReal 0 1) ((y - S m ω) / δ_sm) := by
    ext ω; dsimp only [g, R]
    rw [Finset.Ico_self, Finset.sum_empty, zero_add, Real.sqrt_sq hδ.le]
  have htel : ∫ ω, g m ω ∂ν - ∫ ω, g 0 ω ∂ν =
      ∑ j ∈ Finset.range m, (∫ ω, g (j + 1) ω ∂ν - ∫ ω, g j ω ∂ν) :=
    (Finset.sum_range_sub (fun j ↦ ∫ ω, g j ω ∂ν) m).symm
  rw [← hgm, ← hg0, htel]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j hj ↦ hstep j (Finset.mem_range.mp hj)).trans_eq
      (Finset.mul_sum _ _ _).symm)

/-- Fourth-power localization weight bound via adaptive fractional Rademacher padding. -/
theorem integral_inv_one_add_pow_four_le_of_pad_fractional
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω} [IsProbabilityMeasure ν]
    {ℱ : Filtration ℕ mΩ} {d v : ℕ → Ω → ℝ} {m : ℕ} {δ B τ h : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ) (hh : 0 < h)
    (hd_sm : ∀ j < m, StronglyMeasurable[ℱ (j + 1)] (d j))
    (hd_bdd : ∀ j < m, ∀ ω, |d j ω| ≤ 2 * τ) (hd_cond : ∀ j < m, ν[d j | ℱ j] =ᵐ[ν] 0)
    (hv_sm : ∀ j < m, StronglyMeasurable[ℱ j] (v j))
    (hv_bdd : ∀ j < m, ∀ ω, 0 ≤ v j ω ∧ v j ω ≤ (2 * τ) ^ 2)
    (hv_cond : ∀ j < m, ν[fun ω ↦ d j ω ^ 2 | ℱ j] =ᵐ[ν] v j)
    (hv_sum_le : ∀ ω, ∑ j ∈ Finset.range m, v j ω ≤ 1)
    (hrem_le : ∀ ω, 1 - ∑ j ∈ Finset.range m, v j ω ≤ h ^ 2)
    (hmom : (∑ j ∈ Finset.range m, ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂ν) < B * τ ^ (3 + 2 * δ))
    (y : ℝ) :
    ∫ ω, (1 + ((y - ∑ j ∈ Finset.range m, d j ω) / h) ^ 4)⁻¹ ∂ν ≤
      42 * h + 12 * haeuslerCleanSup δ B τ := by
  let X : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range m, d j ω
  have hX_sm : StronglyMeasurable X :=
    Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hd_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _)
  obtain ⟨ρ, hρ_prob, W, C_W, _, hW_sm, hW_bdd, hks, hW_var, _⟩ :=
    rademacher_pad_fractional_spec hδ hτ hd_sm hd_bdd hd_cond hv_sm hv_bdd hv_cond hv_sum_le hmom
  have hS_nn : 0 ≤ haeuslerCleanSup δ B τ := haeuslerCleanSup_nonneg δ B τ
  refine (integral_inv_one_add_pow_four_le hX_sm y hh (a := 3) (b := 3 * haeuslerCleanSup δ B τ)
    (by positivity) (by positivity) fun r ↦ ?_).trans_eq (by ring)
  let P2 : Measure (Ω × (ℕ → ℝ)) := ν.prod ρ
  let S_pad : Ω × (ℕ → ℝ) → ℝ := fun p ↦ X p.1 + W p
  have hSpad_sm : StronglyMeasurable S_pad :=
    (hX_sm.comp_measurable measurable_fst).add hW_sm
  let A : Set Ω := {ω | |y - X ω| ≤ ((r + 1 : ℕ) : ℝ) * h}
  let E : Set (Ω × (ℕ → ℝ)) := {p | p.1 ∈ A ∧ |W p| ≤ 2 * h}
  let F : Set (Ω × (ℕ → ℝ)) := {p | |y - S_pad p| ≤ ((r + 3 : ℕ) : ℝ) * h}
  have hA_meas : MeasurableSet A :=
    (continuous_abs.comp_stronglyMeasurable (stronglyMeasurable_const.sub hX_sm)).measurable
      measurableSet_Iic
  have hE_meas : MeasurableSet E :=
    (hA_meas.preimage measurable_fst).inter
      ((continuous_abs.comp_stronglyMeasurable hW_sm).measurable measurableSet_Iic)
  have hEF : E ⊆ F := fun p ⟨hpA, hpW⟩ ↦ by
    have htri : |y - S_pad p| ≤ |y - X p.1| + |W p| := by
      dsimp only [S_pad]
      rw [show y - (X p.1 + W p) = (y - X p.1) - W p by ring]
      exact abs_sub _ _
    have hpA' : |y - X p.1| ≤ ((r + 1 : ℕ) : ℝ) * h := hpA
    have hpW' : |W p| ≤ 2 * h := hpW
    change |y - S_pad p| ≤ ((r + 3 : ℕ) : ℝ) * h
    push_cast at hpA' ⊢; linarith
  have hW_sec_ge : ∀ ω : Ω, (3 / 4 : ℝ) ≤ ρ.real {z | |W (ω, z)| ≤ 2 * h} := by
    intro ω
    have hsec_sm : StronglyMeasurable (fun z : ℕ → ℝ ↦ W (ω, z)) :=
      hW_sm.comp_measurable (measurable_const.prodMk measurable_id)
    have hsec_int : Integrable (fun z : ℕ → ℝ ↦ W (ω, z) ^ 2) ρ :=
      Integrable.of_bound (hsec_sm.pow 2).aestronglyMeasurable (C_W ^ 2) (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hW_bdd (ω, z)) 2)
    let B_set : Set (ℕ → ℝ) := {z | |W (ω, z)| ≤ 2 * h}
    have hB_meas : MeasurableSet B_set :=
      (continuous_abs.comp_stronglyMeasurable hsec_sm).measurable measurableSet_Iic
    have hsub : B_setᶜ ⊆ {z : ℕ → ℝ | 4 * h ^ 2 ≤ W (ω, z) ^ 2} := fun z hz ↦ by
      have hgt : 2 * h < |W (ω, z)| := lt_of_not_ge hz
      calc 4 * h ^ 2 = (2 * h) ^ 2 := by ring
        _ ≤ |W (ω, z)| ^ 2 := pow_le_pow_left₀ (by positivity) hgt.le 2
        _ = W (ω, z) ^ 2 := sq_abs _
    have hmul : 4 * h ^ 2 * ρ.real {z : ℕ → ℝ | 4 * h ^ 2 ≤ W (ω, z) ^ 2} ≤ h ^ 2 :=
      (mul_meas_ge_le_integral_of_nonneg (μ := ρ) (f := fun z ↦ W (ω, z) ^ 2)
        (.of_forall fun z ↦ sq_nonneg _) hsec_int (4 * h ^ 2)).trans
        ((hW_var ω).trans_le (hrem_le ω))
    have hcomp_le : ρ.real B_setᶜ ≤ 1 / 4 := by
      refine (measureReal_mono hsub).trans ?_
      have hpos4 : 0 < 4 * h ^ 2 := by positivity
      nlinarith
    have hcompl_eq := probReal_compl_eq_one_sub (μ := ρ) hB_meas
    linarith
  have hE_ge : (3 / 4 : ℝ) * ν.real A ≤ P2.real E := by
    have hind_int : Integrable (E.indicator (fun _ : Ω × (ℕ → ℝ) ↦ (1 : ℝ))) P2 :=
      (integrable_const (1 : ℝ)).indicator hE_meas
    have hP2E : P2.real E = ∫ p, E.indicator (fun _ ↦ (1 : ℝ)) p ∂P2 := by
      rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_one]
    rw [hP2E, integral_prod _ hind_int]
    have hsec_eq (ω : Ω) : ∫ z, E.indicator (fun _ ↦ (1 : ℝ)) (ω, z) ∂ρ =
        A.indicator (fun ω' ↦ ρ.real {z | |W (ω', z)| ≤ 2 * h}) ω := by
      by_cases hω : ω ∈ A
      · have heq : (fun z : ℕ → ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) (ω, z)) =
            {z | |W (ω, z)| ≤ 2 * h}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext z; by_cases hz : |W (ω, z)| ≤ 2 * h <;> simp [E, hω, hz]
        have hm : MeasurableSet {z : ℕ → ℝ | |W (ω, z)| ≤ 2 * h} :=
          (continuous_abs.comp_stronglyMeasurable
            (hW_sm.comp_measurable (measurable_const.prodMk measurable_id))).measurable
            measurableSet_Iic
        rw [heq, Set.indicator_of_mem hω, integral_indicator_const _ hm, smul_eq_mul, mul_one]
      · have heq : (fun z : ℕ → ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) (ω, z)) = fun _ ↦ 0 := by
          ext z; simp [E, hω]
        rw [heq, Set.indicator_of_notMem hω, integral_zero]
    simp_rw [hsec_eq]
    have hlhs_eq : (3 / 4 : ℝ) * ν.real A =
        ∫ ω, A.indicator (fun _ ↦ (3 / 4 : ℝ)) ω ∂ν := by
      rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_comm]
    rw [hlhs_eq]
    refine integral_mono ((integrable_const (3 / 4 : ℝ)).indicator hA_meas)
      (by simpa only [hsec_eq] using hind_int.integral_prod_left) fun ω ↦ ?_
    by_cases hA : ω ∈ A
    · simp [hA, hW_sec_ge ω]
    · simp [hA]
  have hF_le : P2.real F ≤ 2 * (((r + 3 : ℕ) : ℝ) * h) + 2 * haeuslerCleanSup δ B τ := by
    let δ_r : ℝ := ((r + 3 : ℕ) : ℝ) * h
    suffices ∀ n : ℕ, P2.real F ≤
        2 * δ_r + ((n + 1 : ℕ) : ℝ)⁻¹ + 2 * haeuslerCleanSup δ B τ by
      by_contra hlt; push Not at hlt
      set gap : ℝ := P2.real F - (2 * δ_r + 2 * haeuslerCleanSup δ B τ)
      have hgap : 0 < gap := sub_pos.mpr hlt
      obtain ⟨n, hn⟩ := exists_nat_gt gap⁻¹
      have hn1 : gap⁻¹ < ((n + 1 : ℕ) : ℝ) := hn.trans (by exact_mod_cast Nat.lt_succ_self n)
      have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ < gap := by rwa [inv_lt_comm₀ (by positivity) hgap]
      linarith [this n]
    intro n
    set η : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
    have hη : 0 < η := by positivity
    let a_lo : ℝ := y - δ_r - η
    let a_hi : ℝ := y + δ_r
    have hF_sub : F ⊆ S_pad ⁻¹' Set.Ioc a_lo a_hi := fun p hp ↦ by
      rcases abs_le.mp (show |y - S_pad p| ≤ δ_r from hp) with ⟨h1, h2⟩
      exact ⟨by dsimp [a_lo]; linarith, by dsimp [a_hi]; linarith⟩
    have hIoc_eq : P2.real (S_pad ⁻¹' Set.Ioc a_lo a_hi) =
        cdf (P2.map S_pad) a_hi - cdf (P2.map S_pad) a_lo := by
      have hle_a : a_lo ≤ a_hi := by dsimp [a_lo, a_hi]; linarith [ show 0 ≤ δ_r by positivity]
      have hioc : Set.Ioc a_lo a_hi = Set.Iic a_hi \ Set.Iic a_lo := by
        ext t; simp [Set.mem_Ioc]
      rw [← map_measureReal_apply_of_aemeasurable hSpad_sm.aemeasurable measurableSet_Ioc,
        hioc, measureReal_sdiff (Set.Iic_subset_Iic.mpr hle_a) measurableSet_Iic,
        cdf_eq_real, cdf_eq_real]
    have hks_hi := (abs_sub_le_iff.mp
      (abs_cdf_sub_le_kolmogorovSmirnovDist (P2.map S_pad) (gaussianReal 0 1) a_hi)).1
    have hks_lo := (abs_sub_le_iff.mp
      (abs_cdf_sub_le_kolmogorovSmirnovDist (P2.map S_pad) (gaussianReal 0 1) a_lo)).2
    have hlip := (abs_sub_le_iff.mp (abs_cdf_gaussianReal_zero_one_sub_le_local a_hi a_lo)).1
    have hdiff_a : |a_hi - a_lo| = 2 * δ_r + η := by
      have hδr_nn : 0 ≤ δ_r := by dsimp [δ_r]; positivity
      rw [show a_hi - a_lo = 2 * δ_r + η by dsimp [a_hi, a_lo]; ring, abs_of_pos (by positivity)]
    rw [hdiff_a] at hlip
    have hmono := measureReal_mono (μ := P2) hF_sub
    linarith [hIoc_eq, hks_hi, hks_lo, hlip, hks]
  have hEF_le : P2.real E ≤ P2.real F := measureReal_mono hEF
  linarith [show 0 < ((r + 3 : ℕ) : ℝ) * h by positivity]

private lemma exp_neg_div_eight_le_local {y s σ h : ℝ} (hh : 0 < h) (hσ_lo : h / 2 ≤ σ)
    (hσ_hi : σ ≤ 2 * h) :
    Real.exp (-((y - s) / σ) ^ 2 / 8) ≤ 2048 * (1 + ((y - s) / h) ^ 4)⁻¹ := by
  have hσ_pos : 0 < σ := by linarith
  set u : ℝ := |y - s| / h
  have hz_ge : u / 2 ≤ |(y - s) / σ| := by
    dsimp only [u]; rw [abs_div, abs_of_pos hσ_pos, div_div, div_le_div_iff₀ (by positivity) hσ_pos]
    nlinarith [abs_nonneg (y - s)]
  have hexp_ge : 1 + u ^ 4 / 2048 ≤ Real.exp (((y - s) / σ) ^ 2 / 8) := by
    have h1 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (u ^ 2 / 32)) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at h1
    have h2 : 1 + u ^ 4 / 2048 ≤ Real.exp (u ^ 2 / 32) := by
      have hsq : (u ^ 2 / 32) ^ 2 / (2 : ℕ) = u ^ 4 / 2048 := by push_cast; ring
      linarith [show (0 : ℝ) ≤ u ^ 2 / 32 by positivity]
    refine h2.trans (Real.exp_le_exp.mpr ?_)
    have hz2 : (u / 2) ^ 2 ≤ ((y - s) / σ) ^ 2 := by
      rw [← sq_abs ((y - s) / σ)]; exact pow_le_pow_left₀ (by positivity) hz_ge 2
    linarith
  have h1u : 1 + u ^ 4 = 1 + ((y - s) / h) ^ 4 := by
    dsimp only [u]; rw [div_pow, show |y - s| ^ 4 = (|y - s| ^ 2) ^ 2 by ring, sq_abs]; ring
  rw [← h1u, show -((y - s) / σ) ^ 2 / 8 = -(((y - s) / σ) ^ 2 / 8) by ring, Real.exp_neg,
    le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith [Real.exp_pos (((y - s) / σ) ^ 2 / 8)]

private lemma inv_one_add_pow_four_shift_le_local {a b : ℝ} (ha : 0 ≤ a) :
    (1 + (a - b) ^ 4)⁻¹ ≤ 16 * (1 + a ^ 4)⁻¹ + 16 * (1 + a ^ 4)⁻¹ * b ^ 4 := by
  have hb4 : 0 ≤ b ^ 4 := by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring]; positivity
  rcases le_or_gt b (a / 2) with hle | hgt
  · have hdiff : a / 2 ≤ |a - b| := by rw [le_abs]; left; linarith
    have hp4 : (a / 2) ^ 4 ≤ (a - b) ^ 4 := by
      rw [show (a - b) ^ 4 = (|a - b| ^ 2) ^ 2 by rw [sq_abs]; ring, ← pow_mul]
      exact pow_le_pow_left₀ (by positivity) hdiff 4
    have h1 : (1 + (a - b) ^ 4)⁻¹ ≤ 16 * (1 + a ^ 4)⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]; linarith
    linarith [show 0 ≤ 16 * (1 + a ^ 4)⁻¹ * b ^ 4 by positivity]
  · have hp4 : a ^ 4 ≤ 16 * b ^ 4 := by
      calc a ^ 4 ≤ (2 * b) ^ 4 := pow_le_pow_left₀ ha (by linarith) 4
        _ = 16 * b ^ 4 := by ring
    have h1 : (1 + (a - b) ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      linarith [pow_nonneg (sq_nonneg (a - b)) 2,
        show (a - b) ^ 4 = ((a - b) ^ 2) ^ 2 by ring])
    have h2 : (1 : ℝ) ≤ (1 + a ^ 4)⁻¹ + 16 * (1 + a ^ 4)⁻¹ * b ^ 4 := by
      rw [show (1 + a ^ 4)⁻¹ + 16 * (1 + a ^ 4)⁻¹ * b ^ 4 =
        (1 + 16 * b ^ 4) / (1 + a ^ 4) by ring, one_le_div (by positivity)]
      linarith
    linarith [show (0 : ℝ) ≤ (1 + a ^ 4)⁻¹ by positivity]

/-- Predictable stopping-epoch heat-remainder integral bound controlled by `haeuslerCleanSup`. -/
theorem sum_epoch_integral_le_fractional {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {ℱ : Filtration ℕ mΩ} {d v : ℕ → Ω → ℝ}
    {m : ℕ} {δ B τ δ_sm h : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hh : 0 < h) (h2τ_h : 2 * τ ≤ h)
    (hclean : IsCleanUnitQVMartingale m (2 * τ) ν ℱ d v)
    (hmom : (∑ j ∈ Finset.range m, ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂ν) < B * τ ^ (3 + 2 * δ))
    (y : ℝ) (τ₀ τ₁ : Ω → ℕ) (hτ_le : ∀ ω, τ₀ ω ≤ τ₁ ω ∧ τ₁ ω ≤ m)
    (hτ₀_meas : ∀ j ≤ m, MeasurableSet[ℱ j] {ω | τ₀ ω ≤ j})
    (hτ₁_meas : ∀ j ≤ m, MeasurableSet[ℱ j] {ω | τ₁ ω ≤ j})
    (hR_τ₀ : ∀ ω, (∑ i ∈ Finset.Ico (τ₀ ω) m, v i ω) ≤ h ^ 2)
    (hσ_bd : ∀ j < m, ∀ ω, τ₀ ω ≤ j → j < τ₁ ω →
      h / 2 ≤ Real.sqrt ((∑ i ∈ Finset.Ico (j + 1) m, v i ω) + δ_sm ^ 2) ∧
      Real.sqrt ((∑ i ∈ Finset.Ico (j + 1) m, v i ω) + δ_sm ^ 2) ≤ 2 * h) :
    let S : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ Finset.range j, d i ω
    let σ : ℕ → Ω → ℝ := fun j ω ↦ Real.sqrt ((∑ i ∈ Finset.Ico (j + 1) m, v i ω) + δ_sm ^ 2)
    ∑ j ∈ Finset.range m, ∫ ω,
      (if τ₀ ω ≤ j ∧ j < τ₁ ω then
        (v j ω / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) else 0) ∂ν ≤
      (390000000 / h) * (42 * h + 12 * haeuslerCleanSup δ B τ) := by
  intro S σ
  rcases (isCleanUnitQVMartingale_iff m (2 * τ) ν ℱ d v).mp hclean with
    ⟨hd_sm, hd_bdd, hd_cond, hv_sm, hv_bdd, hv_cond, hv_sum⟩
  have hlt_τ₀ (j : ℕ) (hj : j < m) : MeasurableSet[ℱ j] {ω | j < τ₀ ω} := by
    rw [show {ω : Ω | j < τ₀ ω} = {ω | τ₀ ω ≤ j}ᶜ by ext ω; simp]
    exact (hτ₀_meas j hj.le).compl
  have hep_meas (j : ℕ) (hj : j < m) : MeasurableSet[ℱ j] {ω | τ₀ ω ≤ j ∧ j < τ₁ ω} := by
    rw [show {ω : Ω | τ₀ ω ≤ j ∧ j < τ₁ ω} = {ω | τ₀ ω ≤ j} ∩ {ω | τ₁ ω ≤ j}ᶜ by ext ω; simp]
    exact (hτ₀_meas j hj.le).inter (hτ₁_meas j hj.le).compl
  let d_pre : ℕ → Ω → ℝ := fun j ω ↦ if j < τ₀ ω then d j ω else 0
  let v_pre : ℕ → Ω → ℝ := fun j ω ↦ if j < τ₀ ω then v j ω else 0
  have hd_pre_sm (j : ℕ) (hj : j < m) : StronglyMeasurable[ℱ (j + 1)] (d_pre j) :=
    (hd_sm j hj).piecewise (ℱ.mono (Nat.le_succ j) _ (hlt_τ₀ j hj)) stronglyMeasurable_const
  have hv_pre_sm (j : ℕ) (hj : j < m) : StronglyMeasurable[ℱ j] (v_pre j) :=
    (hv_sm j hj).piecewise (hlt_τ₀ j hj) stronglyMeasurable_const
  have hind_mul (j : ℕ) (hj : j < m) :
      ν[d_pre j | ℱ j] =ᵐ[ν] 0 ∧ ν[fun ω ↦ d_pre j ω ^ 2 | ℱ j] =ᵐ[ν] v_pre j := by
    let ind : Ω → ℝ := {ω | j < τ₀ ω}.indicator (fun _ ↦ (1 : ℝ))
    have hind_sm : StronglyMeasurable[ℱ j] ind := by
      let _ : MeasurableSpace Ω := ℱ j; exact stronglyMeasurable_const.indicator (hlt_τ₀ j hj)
    have hind_bdd (ω : Ω) : ‖ind ω‖ ≤ 1 := by
      dsimp only [ind]; by_cases h : j < τ₀ ω <;> simp [h]
    have hd_int : Integrable (d j) ν :=
      Integrable.of_bound ((hd_sm j hj).mono (ℱ.le (j + 1))).aestronglyMeasurable (2 * τ)
        (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hd_bdd j hj ω))
    have hd2_int : Integrable (fun ω ↦ d j ω ^ 2) ν :=
      Integrable.of_bound (((hd_sm j hj).mono (ℱ.le (j + 1))).pow 2).aestronglyMeasurable
        ((2 * τ) ^ 2) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd j hj ω) 2)
    have heq1 : d_pre j = fun ω ↦ ind ω * d j ω := by
      ext ω; dsimp only [d_pre, ind]; by_cases h : j < τ₀ ω <;> simp [h]
    have heq2 : (fun ω ↦ d_pre j ω ^ 2) = fun ω ↦ ind ω * d j ω ^ 2 := by
      ext ω; dsimp only [d_pre, ind]; by_cases h : j < τ₀ ω <;> simp [h]
    refine ⟨?_, ?_⟩
    · rw [heq1]
      exact (condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) (ℱ.le j) hind_sm hd_int 1
        (.of_forall hind_bdd)).trans ((hd_cond j hj).mono fun ω hω ↦ by
          have hω' : ν[d j | ℱ j] ω = 0 := hω
          simp [hω'])
    · rw [heq2]
      exact (condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) (ℱ.le j) hind_sm hd2_int 1
        (.of_forall hind_bdd)).trans ((hv_cond j hj).mono fun ω hω ↦ by
          dsimp only [ContinuousLinearMap.mul_apply', v_pre, ind]
          by_cases h : j < τ₀ ω <;> simp [h, hω])
  have hS_τ₀_eq (ω : Ω) : S (τ₀ ω) ω = ∑ j ∈ Finset.range m, d_pre j ω := by
    have hτm : τ₀ ω ≤ m := (hτ_le ω).1.trans (hτ_le ω).2
    rw [← Finset.sum_range_add_sum_Ico _ hτm]
    have h1 : ∑ j ∈ Finset.range (τ₀ ω), d_pre j ω = S (τ₀ ω) ω :=
      Finset.sum_congr rfl fun j hj ↦ by simp [d_pre, Finset.mem_range.mp hj]
    have h2 : ∑ j ∈ Finset.Ico (τ₀ ω) m, d_pre j ω = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [d_pre, not_lt.mpr (Finset.mem_Ico.mp hj).1]
    rw [h1, h2, add_zero]
  have hv_pre_sum (ω : Ω) :
      1 - ∑ j ∈ Finset.range m, v_pre j ω = ∑ i ∈ Finset.Ico (τ₀ ω) m, v i ω := by
    have hτm : τ₀ ω ≤ m := (hτ_le ω).1.trans (hτ_le ω).2
    have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ v i ω) hτm
    have hpre_eq : ∑ j ∈ Finset.range m, v_pre j ω = ∑ j ∈ Finset.range (τ₀ ω), v j ω := by
      rw [← Finset.sum_range_add_sum_Ico _ hτm]
      have h1 : ∑ j ∈ Finset.range (τ₀ ω), v_pre j ω = ∑ j ∈ Finset.range (τ₀ ω), v j ω :=
        Finset.sum_congr rfl fun j hj ↦ by simp [v_pre, Finset.mem_range.mp hj]
      have h2 : ∑ j ∈ Finset.Ico (τ₀ ω) m, v_pre j ω = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [v_pre, not_lt.mpr (Finset.mem_Ico.mp hj).1]
      rw [h1, h2, add_zero]
    linarith [hv_sum ω]
  have hmom_pre :
      (∑ j ∈ Finset.range m, ∫ ω, |d_pre j ω| ^ (2 + 2 * δ) ∂ν) < B * τ ^ (3 + 2 * δ) := by
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans_lt hmom
    have hlt := Finset.mem_range.mp hj
    have hd_rpow_int (f_d : Ω → ℝ) (hsm_f : StronglyMeasurable f_d)
        (hbdd_f : ∀ ω, |f_d ω| ≤ 2 * τ) : Integrable (fun ω ↦ |f_d ω| ^ (2 + 2 * δ)) ν :=
      Integrable.of_bound (((Real.continuous_rpow_const (by positivity)).comp
        continuous_abs).comp_stronglyMeasurable hsm_f).aestronglyMeasurable
        ((2 * τ) ^ (2 + 2 * δ)) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact Real.rpow_le_rpow (abs_nonneg _) (hbdd_f ω) (by positivity))
    refine integral_mono
      (hd_rpow_int _ ((hd_pre_sm j hlt).mono (ℱ.le _)) fun ω ↦ by
        dsimp [d_pre]; split_ifs <;> [exact hd_bdd j hlt ω; simp [hτ.le]])
      (hd_rpow_int _ ((hd_sm j hlt).mono (ℱ.le _)) (hd_bdd j hlt)) fun ω ↦ ?_
    dsimp only [d_pre]; split_ifs
    · exact le_rfl
    · rw [abs_zero, Real.zero_rpow (by positivity)]; positivity
  let G : Ω → ℝ := fun ω ↦ (1 + ((y - ∑ j ∈ Finset.range m, d_pre j ω) / h) ^ 4)⁻¹
  have hG_int_le : ∫ ω, G ω ∂ν ≤ 42 * h + 12 * haeuslerCleanSup δ B τ :=
    integral_inv_one_add_pow_four_le_of_pad_fractional hδ hτ hh hd_pre_sm
      (fun j hj ω ↦ by dsimp [d_pre]; split_ifs <;> [exact hd_bdd j hj ω; simp [hτ.le]])
      (fun j hj ↦ (hind_mul j hj).1) hv_pre_sm
      (fun j hj ω ↦ by
        dsimp [v_pre]; split_ifs <;> [exact hv_bdd j hj ω; exact ⟨le_rfl, sq_nonneg _⟩])
      (fun j hj ↦ (hind_mul j hj).2)
      (fun ω ↦ by
        have hnn : 0 ≤ ∑ i ∈ Finset.Ico (τ₀ ω) m, v i ω :=
          Finset.sum_nonneg fun i hi ↦ (hv_bdd i (Finset.mem_Ico.mp hi).2 ω).1
        linarith [hv_pre_sum ω])
      (fun ω ↦ (hv_pre_sum ω).trans_le (hR_τ₀ ω)) hmom_pre y
  let S_pre_step : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ Finset.range j, d_pre i ω
  have hSpre_sm (j : ℕ) (hj : j ≤ m) : StronglyMeasurable[ℱ j] (S_pre_step j) :=
    Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      (hd_pre_sm i ((Finset.mem_range.mp hi).trans_le hj)).mono
        (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
  let G_step : ℕ → Ω → ℝ := fun j ω ↦ (1 + ((y - S_pre_step j ω) / h) ^ 4)⁻¹
  have hGstep_sm (j : ℕ) (hj : j ≤ m) : StronglyMeasurable[ℱ j] (G_step j) := by
    let _ : MeasurableSpace Ω := ℱ j
    exact ((((stronglyMeasurable_const.sub (hSpre_sm j hj)).div
      stronglyMeasurable_const).pow 4).const_add 1).inv₀
  have hGstep_eq (j : ℕ) (hj : j ≤ m) (ω : Ω) (hτ0 : τ₀ ω ≤ j) : G_step j ω = G ω := by
    dsimp only [G_step, G, S_pre_step]
    congr 4
    rw [← Finset.sum_range_add_sum_Ico _ hj]
    have h2 : ∑ i ∈ Finset.Ico j m, d_pre i ω = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [d_pre, not_lt.mpr (hτ0.trans (Finset.mem_Ico.mp hi).1)]
    rw [h2, add_zero]
  have hG_sm : StronglyMeasurable G := (hGstep_sm m le_rfl).mono (ℱ.le m)
  have hG_bdd (ω : Ω) : 0 < G ω ∧ G ω ≤ 1 := ⟨by dsimp [G]; positivity,
    inv_le_one_of_one_le₀ (by
      linarith [pow_nonneg (sq_nonneg ((y - ∑ j ∈ Finset.range m, d_pre j ω) / h)) 2,
        show ((y - ∑ j ∈ Finset.range m, d_pre j ω) / h) ^ 4 =
          (((y - ∑ j ∈ Finset.range m, d_pre j ω) / h) ^ 2) ^ 2 by ring])⟩
  have hG_int : Integrable G ν :=
    Integrable.of_bound hG_sm.aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hG_bdd ω).1.le]; exact (hG_bdd ω).2)
  let q_wt : ℕ → Ω → ℝ := fun j ω ↦
    if τ₀ ω ≤ j ∧ j < τ₁ ω then G_step j ω ^ (1 / 4 : ℝ) else 0
  have hq_sm (j : ℕ) (hj : j < m) : StronglyMeasurable[ℱ j] (q_wt j) := by
    let _ : MeasurableSpace Ω := ℱ j
    exact ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 4)).comp_stronglyMeasurable
      (hGstep_sm j hj.le)).piecewise (hep_meas j hj) stronglyMeasurable_const
  have hq_eq (j : ℕ) (hj : j < m) (ω : Ω) :
      q_wt j ω = if τ₀ ω ≤ j ∧ j < τ₁ ω then G ω ^ (1 / 4 : ℝ) else 0 := by
    dsimp only [q_wt]; split_ifs with hep
    · rw [hGstep_eq j hj.le ω hep.1]
    · rfl
  have hq_bdd (j : ℕ) (hj : j < m) (ω : Ω) : 0 ≤ q_wt j ω ∧ q_wt j ω ≤ 1 := by
    rw [hq_eq j hj ω]; split_ifs
    · exact ⟨Real.rpow_nonneg (hG_bdd ω).1.le _,
        Real.rpow_le_one (hG_bdd ω).1.le (hG_bdd ω).2 (by positivity)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  let d_ep : ℕ → Ω → ℝ := fun j ω ↦ q_wt j ω * d j ω
  let w_ep : ℕ → Ω → ℝ := fun j ω ↦ q_wt j ω ^ 2 * v j ω
  have hd_ep_sm (j : ℕ) (hj : j < m) : StronglyMeasurable[ℱ (j + 1)] (d_ep j) :=
    ((hq_sm j hj).mono (ℱ.mono (Nat.le_succ j))).mul (hd_sm j hj)
  have hd_ep_bdd (j : ℕ) (hj : j < m) (ω : Ω) : |d_ep j ω| ≤ 2 * τ := by
    dsimp only [d_ep]; rw [abs_mul, abs_of_nonneg (hq_bdd j hj ω).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hq_bdd j hj ω).2).trans (hd_bdd j hj ω)
  have hd_ep_cond (j : ℕ) (hj : j < m) : ν[d_ep j | ℱ j] =ᵐ[ν] 0 := by
    have hd_int : Integrable (d j) ν :=
      Integrable.of_bound ((hd_sm j hj).mono (ℱ.le (j + 1))).aestronglyMeasurable (2 * τ)
        (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hd_bdd j hj ω))
    exact (condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) (ℱ.le j) (hq_sm j hj) hd_int 1
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hq_bdd j hj ω).1]; exact (hq_bdd j hj ω).2)
      ).trans ((hd_cond j hj).mono fun ω hω ↦ by
        have hω' : ν[d j | ℱ j] ω = 0 := hω
        simp [hω'])
  have hw_ep_ae (j : ℕ) (hj : j < m) : w_ep j =ᵐ[ν] ν[fun ω ↦ d_ep j ω ^ 2 | ℱ j] := by
    have hd2_int : Integrable (fun ω ↦ d j ω ^ 2) ν :=
      Integrable.of_bound (((hd_sm j hj).mono (ℱ.le (j + 1))).pow 2).aestronglyMeasurable
        ((2 * τ) ^ 2) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd j hj ω) 2)
    have hsq_eq : (fun ω ↦ d_ep j ω ^ 2) = fun ω ↦ (q_wt j ω ^ 2) * d j ω ^ 2 := by
      ext ω; dsimp [d_ep]; ring
    rw [hsq_eq]
    exact ((condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) (ℱ.le j) ((hq_sm j hj).pow 2)
      hd2_int 1 (.of_forall fun ω ↦ by
        rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (hq_bdd j hj ω).1 (hq_bdd j hj ω).2)).trans
      ((hv_cond j hj).mono fun _ hω ↦ by simp [w_ep, hω])).symm
  let M_ep : ℕ → Ω → ℝ := fun p ω ↦ ∑ i ∈ Finset.range p, if i < m then d_ep i ω else 0
  have hMep_sm (p : ℕ) : StronglyMeasurable[ℱ p] (M_ep p) :=
    Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ by
      by_cases him : i < m
      · simpa [him] using
          (hd_ep_sm i him).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
      · simpa [him] using (stronglyMeasurable_const : StronglyMeasurable[ℱ p] fun _ ↦ (0 : ℝ))
  have hMep_bdd (p : ℕ) (ω : Ω) : |M_ep p ω| ≤ p * (2 * τ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ 2 * τ) fun i _ ↦ by
      by_cases him : i < m
      · simpa [him] using hd_ep_bdd i him ω
      · simp [him, hτ.le]).trans_eq (by simp))
  have hMep_mem (p : ℕ) (r : ℝ≥0∞) : MemLp (M_ep p) r ν :=
    MemLp.of_bound ((hMep_sm p).mono (ℱ.le p)).aestronglyMeasurable (p * (2 * τ))
      (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hMep_bdd p ω))
  have hMep_mart : Martingale M_ep ℱ ν :=
    martingale_of_condExp_sub_eq_zero_nat hMep_sm (fun p ↦ (hMep_mem p 1).integrable le_rfl)
      fun p ↦ by
        rw [show M_ep (p + 1) - M_ep p = fun ω ↦ if p < m then d_ep p ω else 0 by
          ext ω; simp [M_ep, Finset.sum_range_succ]]
        by_cases hp : p < m
        · simpa [hp] using hd_ep_cond p hp
        · simp only [hp, ↓reduceIte]; change ν[(0 : Ω → ℝ) | ℱ p] =ᵐ[ν] 0
          exact condExp_zero.eventuallyEq
  have hNep_sub : Submartingale (fun p ω ↦ |M_ep p ω|) ℱ ν := by
    simpa only [Real.norm_eq_abs] using hMep_mart.submartingale_norm
  let M_star : Ω → ℝ := fun ω ↦ partialSups (fun p ω' ↦ |M_ep p ω'|) m ω
  have hMstar_l4 : ∫ ω, M_star ω ^ 4 ∂ν ≤ 1400 * h ^ 4 * ∫ ω, G ω ∂ν := by
    have hdoob := hNep_sub.integral_rpow_partialSups_le_of_nonneg (p := 4)
      (.of_forall fun _ ↦ abs_nonneg _) m (.of_forall fun _ ↦ abs_nonneg _) (by norm_num)
      (by simpa using (hMep_mem m (ENNReal.ofReal 4)).norm)
    have hlhs : ∫ ω, partialSups (fun p ω' ↦ |M_ep p ω'|) m ω ^ (4 : ℝ) ∂ν =
        ∫ ω, M_star ω ^ 4 ∂ν := by
      congr 1 with ω; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hrhs : ∫ ω, |M_ep m ω| ^ (4 : ℝ) ∂ν = ∫ ω, (∑ j ∈ Finset.range m, d_ep j ω) ^ 4 ∂ν := by
      congr 1 with ω
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show |M_ep m ω| ^ 4 = (|M_ep m ω| ^ 2) ^ 2 by ring, sq_abs,
        show (M_ep m ω ^ 2) ^ 2 = M_ep m ω ^ 4 by ring]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
    have hburk := integral_martingale_sum_pow_four_le (B := 2 * τ) (w := w_ep) (by positivity)
      hd_ep_sm (fun j hj ↦ .of_forall (hd_ep_bdd j hj)) hd_ep_cond
      (fun j hj ↦ ((hq_sm j hj).pow 2).mul (hv_sm j hj)) hw_ep_ae
      (fun j hj ω ↦ mul_nonneg (sq_nonneg _) (hv_bdd j hj ω).1)
      (fun j hj ω ↦ (mul_le_of_le_one_left (hv_bdd j hj ω).1
        (pow_le_one₀ (hq_bdd j hj ω).1 (hq_bdd j hj ω).2)).trans (hv_bdd j hj ω).2)
    have hw_sum_le (ω : Ω) : (∑ j ∈ Finset.range m, w_ep j ω) ^ 2 ≤ h ^ 4 * G ω := by
      have h1 : ∑ j ∈ Finset.range m, w_ep j ω ≤ G ω ^ (1 / 2 : ℝ) * h ^ 2 := by
        have hq2 (j : ℕ) (hj : j < m) :
            w_ep j ω = if τ₀ ω ≤ j ∧ j < τ₁ ω then G ω ^ (1 / 2 : ℝ) * v j ω else 0 := by
          dsimp only [w_ep]; rw [hq_eq j hj ω]; split_ifs
          · rw [← Real.rpow_natCast (G ω ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (hG_bdd ω).1.le]
            norm_num
          · ring
        calc ∑ j ∈ Finset.range m, w_ep j ω
            = ∑ j ∈ Finset.range m,
                if τ₀ ω ≤ j ∧ j < τ₁ ω then G ω ^ (1 / 2 : ℝ) * v j ω else 0 :=
              Finset.sum_congr rfl fun j hj ↦ hq2 j (Finset.mem_range.mp hj)
          _ ≤ ∑ j ∈ Finset.Ico (τ₀ ω) m, G ω ^ (1 / 2 : ℝ) * v j ω := by
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j hj _ ↦
                mul_nonneg (Real.rpow_nonneg (hG_bdd ω).1.le _)
                  (hv_bdd j (Finset.mem_Ico.mp hj).2 ω).1
              rcases Finset.mem_filter.mp hj with ⟨hjm, hτ0, _⟩
              exact Finset.mem_Ico.mpr ⟨hτ0, Finset.mem_range.mp hjm⟩
          _ = G ω ^ (1 / 2 : ℝ) * ∑ j ∈ Finset.Ico (τ₀ ω) m, v j ω := (Finset.mul_sum _ _ _).symm
          _ ≤ G ω ^ (1 / 2 : ℝ) * h ^ 2 :=
              mul_le_mul_of_nonneg_left (hR_τ₀ ω) (Real.rpow_nonneg (hG_bdd ω).1.le _)
      have hnn : 0 ≤ ∑ j ∈ Finset.range m, w_ep j ω :=
        Finset.sum_nonneg fun j hj ↦
          mul_nonneg (sq_nonneg _) (hv_bdd j (Finset.mem_range.mp hj) ω).1
      calc (∑ j ∈ Finset.range m, w_ep j ω) ^ 2
          ≤ (G ω ^ (1 / 2 : ℝ) * h ^ 2) ^ 2 := pow_le_pow_left₀ hnn h1 2
        _ = (G ω ^ (1 / 2 : ℝ)) ^ (2 : ℕ) * h ^ 4 := by ring
        _ = h ^ 4 * G ω := by
            rw [← Real.rpow_natCast (G ω ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (hG_bdd ω).1.le]
            norm_num; ring
    have hw_int_le : ∫ ω, (∑ j ∈ Finset.range m, w_ep j ω) ^ 2 ∂ν ≤ h ^ 4 * ∫ ω, G ω ∂ν := by
      have hw_int : Integrable (fun ω ↦ (∑ j ∈ Finset.range m, w_ep j ω) ^ 2) ν :=
        Integrable.of_bound ((Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
          (((hq_sm j (Finset.mem_range.mp hj)).pow 2).mul
            (hv_sm j (Finset.mem_range.mp hj))).mono (ℱ.le j)).pow 2).aestronglyMeasurable
          (h ^ 4) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact (hw_sum_le ω).trans (mul_le_of_le_one_right (by positivity) (hG_bdd ω).2))
      exact (integral_mono hw_int (hG_int.const_mul (h ^ 4)) hw_sum_le).trans_eq
        (integral_const_mul _ _)
    have hmax_le (ω : Ω) :
        (Finset.range m).fold max 0 (fun j ↦ d_ep j ω ^ 4) ≤ h ^ 4 * G ω := by
      have hpt_j : ∀ s : Finset ℕ, (∀ j ∈ s, j < m) →
          s.fold max (0 : ℝ) (fun j ↦ d_ep j ω ^ 4) ≤ h ^ 4 * G ω := by
        intro s; induction s using Finset.induction with
        | empty => intro _; simp only [Finset.fold_empty]; positivity
        | insert a t hat ih =>
          intro hsub; rw [Finset.fold_insert hat]
          refine max_le ?_ (ih fun j hj ↦ hsub j (Finset.mem_insert_of_mem hj))
          have ha := hsub a (Finset.mem_insert_self a t)
          dsimp only [d_ep]; rw [mul_pow, hq_eq a ha ω]
          split_ifs
          · rw [← Real.rpow_natCast (G ω ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (hG_bdd ω).1.le]
            norm_num
            have hd4 : d a ω ^ 4 ≤ h ^ 4 := by
              rw [show d a ω ^ 4 = (|d a ω| ^ 2) ^ 2 by rw [sq_abs]; ring, ← pow_mul]
              exact pow_le_pow_left₀ (abs_nonneg _) ((hd_bdd a ha ω).trans h2τ_h) 4
            nlinarith [(hG_bdd ω).1]
          · rw [zero_pow (by norm_num), zero_mul]; positivity
      exact hpt_j _ fun _ hj ↦ Finset.mem_range.mp hj
    have hfold_sm : StronglyMeasurable (fun ω ↦
        (Finset.range m).fold max 0 (fun j ↦ d_ep j ω ^ 4)) := by
      suffices ∀ s : Finset ℕ, (∀ j ∈ s, j < m) →
          StronglyMeasurable (fun ω ↦ s.fold max (0 : ℝ) (fun j ↦ d_ep j ω ^ 4)) from
        this _ fun _ hj ↦ Finset.mem_range.mp hj
      intro s; induction s using Finset.induction with
      | empty => exact fun _ ↦ stronglyMeasurable_const
      | insert a t hat ih =>
        intro hsub
        have heq : (fun ω ↦ (insert a t).fold max (0 : ℝ) (fun j ↦ d_ep j ω ^ 4)) =
            fun ω ↦ max (d_ep a ω ^ 4) (t.fold max (0 : ℝ) (fun j ↦ d_ep j ω ^ 4)) :=
          funext fun _ ↦ Finset.fold_insert hat
        exact heq ▸ (((hd_ep_sm a (hsub a (Finset.mem_insert_self a t))).mono (ℱ.le _)).pow 4).sup
          (ih fun j hj ↦ hsub j (Finset.mem_insert_of_mem hj))
    have hmax_int_le :
        ∫ ω, (Finset.range m).fold max 0 (fun j ↦ d_ep j ω ^ 4) ∂ν ≤ h ^ 4 * ∫ ω, G ω ∂ν := by
      have hf_int : Integrable (fun ω ↦ (Finset.range m).fold max 0 (fun j ↦ d_ep j ω ^ 4)) ν :=
        Integrable.of_bound hfold_sm.aestronglyMeasurable (h ^ 4) (.of_forall fun ω ↦ by
          have hnn : 0 ≤ (Finset.range m).fold max 0 (fun j ↦ d_ep j ω ^ 4) := by
            suffices ∀ s : Finset ℕ, 0 ≤ s.fold max (0 : ℝ) (fun j ↦ d_ep j ω ^ 4) from this _
            intro s; induction s using Finset.induction with
            | empty => simp
            | insert a t hat ih => rw [Finset.fold_insert hat]; exact ih.trans (le_max_right _ _)
          rw [Real.norm_of_nonneg hnn]
          exact (hmax_le ω).trans (mul_le_of_le_one_right (by positivity) (hG_bdd ω).2))
      exact (integral_mono hf_int (hG_int.const_mul (h ^ 4)) hmax_le).trans_eq
        (integral_const_mul _ _)
    have h43 : ((4 : ℝ) / (4 - 1)) ^ (4 : ℝ) = (4 / 3 : ℝ) ^ 4 := by
      rw [show (4 : ℝ) - 1 = 3 by norm_num, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have h43_num : (4 / 3 : ℝ) ^ 4 * 424 ≤ 1400 := by norm_num
    have hG_int_nn : 0 ≤ ∫ ω, G ω ∂ν := integral_nonneg fun ω ↦ (hG_bdd ω).1.le
    rw [hlhs, hrhs, h43] at hdoob
    have hsum4_le : ∫ ω, (∑ j ∈ Finset.range m, d_ep j ω) ^ 4 ∂ν ≤
        424 * h ^ 4 * ∫ ω, G ω ∂ν := by
      linarith only [hburk, hw_int_le, hmax_int_le]
    calc ∫ ω, M_star ω ^ 4 ∂ν
        ≤ (4 / 3 : ℝ) ^ 4 * ∫ ω, (∑ j ∈ Finset.range m, d_ep j ω) ^ 4 ∂ν := hdoob
      _ ≤ (4 / 3 : ℝ) ^ 4 * (424 * h ^ 4 * ∫ ω, G ω ∂ν) :=
          mul_le_mul_of_nonneg_left hsum4_le (by positivity)
      _ = ((4 / 3 : ℝ) ^ 4 * 424) * (h ^ 4 * ∫ ω, G ω ∂ν) := by ring
      _ ≤ 1400 * (h ^ 4 * ∫ ω, G ω ∂ν) :=
          mul_le_mul_of_nonneg_right h43_num (mul_nonneg (by positivity) hG_int_nn)
      _ = 1400 * h ^ 4 * ∫ ω, G ω ∂ν := by ring
  let ep_term : ℕ → Ω → ℝ := fun j ω ↦
    if τ₀ ω ≤ j ∧ j < τ₁ ω then
      (v j ω / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) else 0
  have hep_term_int (j : ℕ) (hj : j < m) : Integrable (ep_term j) ν := by
    have hS_amb : StronglyMeasurable (S j) :=
      Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
        (hd_sm i ((Finset.mem_range.mp hi).trans hj)).mono (ℱ.le _)
    have hR1_amb : StronglyMeasurable (fun ω ↦ ∑ i ∈ Finset.Ico (j + 1) m, v i ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
        (hv_sm i (Finset.mem_Ico.mp hi).2).mono (ℱ.le _)
    have hσ_amb : StronglyMeasurable (σ j) :=
      Real.continuous_sqrt.comp_stronglyMeasurable (hR1_amb.add stronglyMeasurable_const)
    have hfn_sm : StronglyMeasurable
        (fun ω ↦ (v j ω / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)) := by
      have hz_amb : StronglyMeasurable (fun ω ↦ (y - S j ω) / σ j ω) :=
        (stronglyMeasurable_const.sub hS_amb).div hσ_amb
      exact (((hv_sm j hj).mono (ℱ.le j)).div (hσ_amb.pow 3)).mul
        (Real.continuous_exp.comp_stronglyMeasurable
          (((hz_amb.pow 2).neg).div stronglyMeasurable_const))
    have hsm : StronglyMeasurable (ep_term j) :=
      hfn_sm.piecewise (ℱ.le j _ (hep_meas j hj)) stronglyMeasurable_const
    refine Integrable.of_bound hsm.aestronglyMeasurable (8 * (2 * τ) ^ 2 / h ^ 3)
      (.of_forall fun ω ↦ ?_)
    dsimp only [ep_term]; split_ifs with hep
    · have hbd := hσ_bd j hj ω hep.1 hep.2
      have hσ_p : 0 < σ j ω := by dsimp [σ]; linarith
      have hdiv_nn : 0 ≤ v j ω / σ j ω ^ 3 := div_nonneg (hv_bdd j hj ω).1 (pow_pos hσ_p 3).le
      rw [Real.norm_of_nonneg (mul_nonneg hdiv_nn (Real.exp_pos _).le)]
      have hex1 : Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ((y - S j ω) / σ j ω)])
      calc (v j ω / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)
          ≤ v j ω / σ j ω ^ 3 := mul_le_of_le_one_right hdiv_nn hex1
        _ ≤ (2 * τ) ^ 2 / (h / 2) ^ 3 := by
            rw [div_le_div_iff₀ (pow_pos hσ_p 3) (by positivity)]
            exact mul_le_mul (hv_bdd j hj ω).2 (pow_le_pow_left₀ (by positivity) hbd.1 3)
              (by positivity) (sq_nonneg _)
        _ = 8 * (2 * τ) ^ 2 / h ^ 3 := by ring
    · rw [norm_zero]; positivity
  have hpt_sum (ω : Ω) :
      ∑ j ∈ Finset.range m, ep_term j ω ≤
        (262144 / h) * G ω + (262144 / h ^ 5) * M_star ω ^ 4 := by
    have hterm_le (j : ℕ) (hj : j < m) :
        ep_term j ω ≤
          (if τ₀ ω ≤ j ∧ j < τ₁ ω then v j ω else 0) *
            ((262144 / h ^ 3) * G ω + (262144 / h ^ 7) * M_star ω ^ 4) := by
      dsimp only [ep_term]; split_ifs with hep
      · rcases hσ_bd j hj ω hep.1 hep.2 with ⟨hlo, hhi⟩
        have hσ_pos : 0 < σ j ω := by dsimp [σ]; linarith
        have hex := exp_neg_div_eight_le_local hh hlo hhi (y := y) (s := S j ω)
        have hS_diff : G ω ^ (1 / 4 : ℝ) * |S j ω - S (τ₀ ω) ω| ≤ M_star ω := by
          have heq_mep : M_ep j ω = G ω ^ (1 / 4 : ℝ) * (S j ω - S (τ₀ ω) ω) := by
            dsimp only [M_ep, S]
            rw [← Finset.sum_range_add_sum_Ico _ hep.1,
              ← Finset.sum_range_add_sum_Ico (fun i ↦ d i ω) hep.1]
            have h1 : ∑ i ∈ Finset.range (τ₀ ω), (if i < m then d_ep i ω else 0) = 0 :=
              Finset.sum_eq_zero fun i hi ↦ by
                have hilt : i < m := ((Finset.mem_range.mp hi).trans_le hep.1).trans hj
                simp [hilt, d_ep, hq_eq i hilt ω, not_le.mpr (Finset.mem_range.mp hi)]
            have h2 : ∑ i ∈ Finset.Ico (τ₀ ω) j, (if i < m then d_ep i ω else 0) =
                G ω ^ (1 / 4 : ℝ) * ∑ i ∈ Finset.Ico (τ₀ ω) j, d i ω := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
              rcases Finset.mem_Ico.mp hi with ⟨h1i, h2i⟩
              have him : i < m := h2i.trans hj
              have hit1 : i < τ₁ ω := h2i.trans hep.2
              simp [him, d_ep, hq_eq i him ω, h1i, hit1]
            rw [h1, zero_add, h2]; ring
          have hle_sup : |M_ep j ω| ≤ M_star ω := by
            dsimp only [M_star]; rw [Pi.partialSups_apply]
            exact le_partialSups_of_le (fun p ↦ |M_ep p ω|) hj.le
          rwa [heq_mep, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hG_bdd ω).1.le _)] at hle_sup
        have hB4 : G ω * |S j ω - S (τ₀ ω) ω| ^ 4 ≤ M_star ω ^ 4 := by
          have hpow := pow_le_pow_left₀ (by positivity) hS_diff 4
          rwa [mul_pow, ← Real.rpow_natCast (G ω ^ (1 / 4 : ℝ)) 4,
            ← Real.rpow_mul (hG_bdd ω).1.le, show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num,
            Real.rpow_one] at hpow
        let a : ℝ := |y - S (τ₀ ω) ω| / h
        let b : ℝ := |S j ω - S (τ₀ ω) ω| / h
        have htri : |a - b| ≤ |y - S j ω| / h := by
          dsimp only [a, b]; rw [← sub_div, abs_div, abs_of_pos hh]
          refine div_le_div_of_nonneg_right ?_ hh.le
          have hsub := abs_abs_sub_abs_le (y - S (τ₀ ω) ω) (S j ω - S (τ₀ ω) ω)
          rwa [show (y - S (τ₀ ω) ω) - (S j ω - S (τ₀ ω) ω) = y - S j ω by ring] at hsub
        have hinv_loc : (1 + ((y - S j ω) / h) ^ 4)⁻¹ ≤
            16 * G ω + (16 / h ^ 4) * M_star ω ^ 4 := by
          have h1 : (1 + ((y - S j ω) / h) ^ 4)⁻¹ ≤ (1 + (a - b) ^ 4)⁻¹ := by
            refine inv_anti₀ (by positivity) ?_
            have hp4 : |a - b| ^ 4 ≤ (|y - S j ω| / h) ^ 4 :=
              pow_le_pow_left₀ (abs_nonneg _) htri 4
            have hl : |a - b| ^ 4 = (a - b) ^ 4 := by
              rw [show |a - b| ^ 4 = (|a - b| ^ 2) ^ 2 by ring, sq_abs]; ring
            have hr : (|y - S j ω| / h) ^ 4 = ((y - S j ω) / h) ^ 4 := by
              rw [div_pow, div_pow, show |y - S j ω| ^ 4 = (|y - S j ω| ^ 2) ^ 2 by ring,
                sq_abs]; ring
            linarith
          have h2 := inv_one_add_pow_four_shift_le_local (a := a) (b := b)
            (by dsimp [a]; positivity)
          have haG : (1 + a ^ 4)⁻¹ = G ω := by
            dsimp only [a, G]; rw [← hS_τ₀_eq ω, div_pow, div_pow,
              show |y - S (τ₀ ω) ω| ^ 4 = (|y - S (τ₀ ω) ω| ^ 2) ^ 2 by ring, sq_abs]; ring_nf
          rw [haG] at h2
          have hbM : G ω * b ^ 4 ≤ M_star ω ^ 4 / h ^ 4 := by
            dsimp only [b]; rw [div_pow, ← mul_div_assoc]
            exact div_le_div_of_nonneg_right hB4 (pow_nonneg hh.le 4)
          calc (1 + ((y - S j ω) / h) ^ 4)⁻¹
              ≤ 16 * G ω + 16 * G ω * b ^ 4 := h1.trans h2
            _ = 16 * G ω + 16 * (G ω * b ^ 4) := by ring
            _ ≤ 16 * G ω + 16 * (M_star ω ^ 4 / h ^ 4) := by gcongr
            _ = 16 * G ω + (16 / h ^ 4) * M_star ω ^ 4 := by ring
        have hv_div : v j ω / σ j ω ^ 3 ≤ (8 / h ^ 3) * v j ω := by
          rw [div_le_iff₀ (pow_pos hσ_pos 3)]
          have h3 : (h / 2) ^ 3 ≤ σ j ω ^ 3 := pow_le_pow_left₀ (by positivity) hlo 3
          calc v j ω = (8 / h ^ 3) * v j ω * (h / 2) ^ 3 := by field_simp [hh.ne']; ring
            _ ≤ (8 / h ^ 3) * v j ω * σ j ω ^ 3 :=
                mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity) (hv_bdd j hj ω).1)
        calc (v j ω / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)
            ≤ ((8 / h ^ 3) * v j ω) * (2048 * (1 + ((y - S j ω) / h) ^ 4)⁻¹) :=
              mul_le_mul hv_div hex (Real.exp_pos _).le
                (mul_nonneg (by positivity) (hv_bdd j hj ω).1)
          _ = v j ω * ((16384 / h ^ 3) * (1 + ((y - S j ω) / h) ^ 4)⁻¹) := by ring
          _ ≤ v j ω * ((16384 / h ^ 3) * (16 * G ω + (16 / h ^ 4) * M_star ω ^ 4)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hinv_loc (by positivity)) (hv_bdd j hj ω).1
          _ = v j ω * ((262144 / h ^ 3) * G ω + (262144 / h ^ 7) * M_star ω ^ 4) := by ring
      · simp
    have hv_ep_sum : ∑ j ∈ Finset.range m, (if τ₀ ω ≤ j ∧ j < τ₁ ω then v j ω else 0) ≤ h ^ 2 := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j hj _ ↦
        (hv_bdd j (Finset.mem_Ico.mp hj).2 ω).1).trans (hR_τ₀ ω)
      rcases Finset.mem_filter.mp hj with ⟨hjm, h1, _⟩
      exact Finset.mem_Ico.mpr ⟨h1, Finset.mem_range.mp hjm⟩
    calc ∑ j ∈ Finset.range m, ep_term j ω
        ≤ ∑ j ∈ Finset.range m, (if τ₀ ω ≤ j ∧ j < τ₁ ω then v j ω else 0) *
            ((262144 / h ^ 3) * G ω + (262144 / h ^ 7) * M_star ω ^ 4) :=
          Finset.sum_le_sum fun j hj ↦ hterm_le j (Finset.mem_range.mp hj)
      _ = (∑ j ∈ Finset.range m, if τ₀ ω ≤ j ∧ j < τ₁ ω then v j ω else 0) *
            ((262144 / h ^ 3) * G ω + (262144 / h ^ 7) * M_star ω ^ 4) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ h ^ 2 * ((262144 / h ^ 3) * G ω + (262144 / h ^ 7) * M_star ω ^ 4) :=
          mul_le_mul_of_nonneg_right hv_ep_sum
            (add_nonneg (mul_nonneg (by positivity) (hG_bdd ω).1.le) (by positivity))
      _ = (262144 / h) * G ω + (262144 / h ^ 5) * M_star ω ^ 4 := by field_simp [hh.ne']
  have hMstar4_int : Integrable (fun ω ↦ M_star ω ^ 4) ν := by
    have hsm_sup : StronglyMeasurable M_star :=
      (hNep_sub.stronglyAdapted.partialSups m).mono (ℱ.le m)
    refine Integrable.of_bound (hsm_sup.pow 4).aestronglyMeasurable ((m * (2 * τ)) ^ 4)
      (.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ M_star ω := by
      dsimp only [M_star]; rw [Pi.partialSups_apply]
      exact (abs_nonneg (M_ep 0 ω)).trans
        (le_partialSups_of_le (fun p ↦ |M_ep p ω|) (Nat.zero_le m))
    have hle : M_star ω ≤ m * (2 * τ) := by
      dsimp only [M_star]; rw [Pi.partialSups_apply]
      exact partialSups_le (fun p ↦ |M_ep p ω|) m (m * (2 * τ)) fun p hp ↦
        (hMep_bdd p ω).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) (by positivity))
    rw [Real.norm_of_nonneg (pow_nonneg hnn 4)]
    exact pow_le_pow_left₀ hnn hle 4
  have hint_sum_le :
      ∑ j ∈ Finset.range m, ∫ ω, ep_term j ω ∂ν ≤
        (262144 / h) * ∫ ω, G ω ∂ν + (262144 / h ^ 5) * ∫ ω, M_star ω ^ 4 ∂ν := by
    rw [← integral_finsetSum _ fun j hj ↦ hep_term_int j (Finset.mem_range.mp hj)]
    have hr_int := (hG_int.const_mul (262144 / h)).add (hMstar4_int.const_mul (262144 / h ^ 5))
    exact (integral_mono (integrable_finsetSum _ fun j hj ↦ hep_term_int j (Finset.mem_range.mp hj))
      hr_int hpt_sum).trans_eq
      ((integral_add (hG_int.const_mul _) (hMstar4_int.const_mul _)).trans
        (by rw [integral_const_mul, integral_const_mul]))
  have hcomb : (262144 / h) * ∫ ω, G ω ∂ν + (262144 / h ^ 5) * ∫ ω, M_star ω ^ 4 ∂ν ≤
      (390000000 / h) * ∫ ω, G ω ∂ν := by
    have h1 : (262144 / h ^ 5) * ∫ ω, M_star ω ^ 4 ∂ν ≤
        (262144 * 1400 / h) * ∫ ω, G ω ∂ν := by
      calc (262144 / h ^ 5) * ∫ ω, M_star ω ^ 4 ∂ν
          ≤ (262144 / h ^ 5) * (1400 * h ^ 4 * ∫ ω, G ω ∂ν) :=
            mul_le_mul_of_nonneg_left hMstar_l4 (by positivity)
        _ = (262144 * 1400 / h) * ∫ ω, G ω ∂ν := by field_simp [hh.ne']
    have hG_nn : 0 ≤ ∫ ω, G ω ∂ν := integral_nonneg fun ω ↦ (hG_bdd ω).1.le
    have hnum : (262144 : ℝ) + 262144 * 1400 ≤ 390000000 := by norm_num
    have hdiv_le : 262144 / h + 262144 * 1400 / h ≤ 390000000 / h := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hnum hh.le
    nlinarith
  exact (hint_sum_le.trans hcomb).trans
    (mul_le_mul_of_nonneg_left hG_int_le (by positivity))

end CubicHeatAndEpochBound

/-! ### Non-vacuity witness for cubic Lindeberg–heat telescoping -/

section Witness

/-- Non-vacuity witness on `Bool` for `ProbabilityTheory.abs_integral_cdf_smooth_sub_cubic_le`. -/
theorem exists_nontrivial_epochLocalization_bool :
    ∃ (ν : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (d v : ℕ → Bool → ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure ν ∧ (∃ b₁ b₂ : Bool, d 0 b₁ ≠ d 0 b₂) ∧
      IsCleanUnitQVMartingale 1 1 ν ℱ d v ∧
      |∫ ω, cdf (gaussianReal 0 1) ((0 - ∑ i ∈ Finset.range 1, d i ω) / 4) ∂ν -
        cdf (gaussianReal 0 1) (0 / Real.sqrt (1 + 4 ^ 2))| ≤
        35 * ∑ j ∈ Finset.range 1, ∫ ω,
          ((|d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) /
            Real.sqrt ((∑ i ∈ Finset.Ico (j + 1) 1, v i ω) + 4 ^ 2) ^ 3) *
            Real.exp (-((0 - ∑ i ∈ Finset.range j, d i ω) /
              Real.sqrt ((∑ i ∈ Finset.Ico (j + 1) 1, v i ω) + 4 ^ 2)) ^ 2 / 8) ∂ν := by
  let ν : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hprob : IsProbabilityMeasure ν := ⟨by simp [ν, ← two_mul, ENNReal.mul_inv_cancel]⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n ↦ if n = 0 then ⊥ else ⊤
      mono' := fun i j hij ↦ by
        dsimp only; split_ifs with h1 h2
        · exact le_rfl
        · exact bot_le
        · omega
        · exact le_rfl
      le' := fun n ↦ by
        split_ifs
        · exact bot_le
        · exact le_rfl }
  let d : ℕ → Bool → ℝ := fun n b ↦ if n = 0 then (if b then 1 else -1) else 0
  let v : ℕ → Bool → ℝ := fun n _ ↦ if n = 0 then 1 else 0
  have hclean : IsCleanUnitQVMartingale 1 1 ν ℱ d v := by
    refine (isCleanUnitQVMartingale_iff 1 1 ν ℱ d v).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j _; have htop : ℱ (j + 1) = ⊤ := by simp [ℱ]
      rw [htop]; exact StronglyMeasurable.of_discrete
    · intro j hj b; obtain rfl := Nat.lt_one_iff.mp hj; cases b <;> norm_num [d]
    · intro j hj; obtain rfl := Nat.lt_one_iff.mp hj
      change ν[d 0 | ⊥] =ᵐ[ν] 0; rw [condExp_bot]
      have hint0 : ∫ b, d 0 b ∂ν = 0 := by
        rw [integral_fintype .of_finite, Fintype.sum_bool]
        simp [ν, d, Measure.real_def]
      rw [hint0]; exact EventuallyEq.rfl
    · intro j hj; obtain rfl := Nat.lt_one_iff.mp hj; exact stronglyMeasurable_const
    · intro j hj _; obtain rfl := Nat.lt_one_iff.mp hj; norm_num [v]
    · intro j hj; obtain rfl := Nat.lt_one_iff.mp hj
      have hsq : (fun b : Bool ↦ d 0 b ^ 2) = fun _ ↦ (1 : ℝ) := by ext b; cases b <;> simp [d]
      rw [hsq, show v 0 = fun _ ↦ (1 : ℝ) from rfl, condExp_const (ℱ.le 0) (1 : ℝ)]
    · intro _; simp [v]
  exact ⟨ν, ℱ, d, v, inferInstance, hprob, ⟨true, false, by simp [d]; norm_num⟩, hclean,
    abs_integral_cdf_smooth_sub_cubic_le one_pos (by norm_num) hclean 0⟩

end Witness

end ProbabilityTheory

end
