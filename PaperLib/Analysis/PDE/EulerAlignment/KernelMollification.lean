module

public import PaperLib.Analysis.PDE.EulerAlignment.TorusConv

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Periodic Kernel Mollification, Smooth Cutoffs, and Convolution Stability

Smooth periodic mollification of nonnegative integrable kernels on `UnitAddCircle` preserving mass
and converging in `L¹`, smooth compactly supported identity cutoffs on `ℝ`, smooth periodic time
extensions from bounded time strips to `ℝ × ℝ`, and pointwise stability of `torusConv` under `L¹`
kernel convergence and uniform profile convergence, proved under standard Lean axioms.

## Main declarations

* `PDE.EulerAlignment.exists_smooth_nonneg_l1_approx`
* `PDE.EulerAlignment.exists_smooth_id_cutoff`
* `PDE.EulerAlignment.exists_smooth_periodic_time_extension`
* `PDE.EulerAlignment.tendsto_torusConv_of_l1_and_uniform`
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace PDE.EulerAlignment

private lemma intervalIntegrable_coe_circle {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) :
    IntervalIntegrable (fun y : ℝ ↦ ψ (y : UnitAddCircle)) volume (-1 / 2) (1 / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hint := (UnitAddCircle.measurePreserving_mk (-1 / 2)).integrable_comp_of_integrable hψ
  rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hint

private lemma integral_circle_eq_intervalIntegral (f : UnitAddCircle → ℝ) :
    ∫ z : UnitAddCircle, f z = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f (x : UnitAddCircle) := by
  rw [← AddCircle.intervalIntegral_preimage (1 : ℝ) (-1 / 2) f,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]

section PeriodicMollifier

private noncomputable def mollifierBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (1 : ℝ) / (4 * ((n : ℝ) + 2))
  rOut := (1 : ℝ) / (2 * ((n : ℝ) + 2))
  rIn_pos := by positivity
  rIn_lt_rOut := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]

private noncomputable def mollifierBase (n : ℕ) : ℝ → ℝ :=
  (mollifierBump n).normed (volume : Measure ℝ)

private noncomputable def periodicMollifier (n : ℕ) (x : ℝ) : ℝ :=
  mollifierBase n (toIcoMod zero_lt_one (-1 / 2 : ℝ) x)

private lemma mollifierBump_rOut_le_quarter (n : ℕ) : (mollifierBump n).rOut ≤ 1 / 4 := by
  change (1 : ℝ) / (2 * ((n : ℝ) + 2)) ≤ 1 / 4
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma mollifierBase_zero_of_rOut_le (n : ℕ) {x : ℝ}
    (hx : (mollifierBump n).rOut ≤ |x|) : mollifierBase n x = 0 := by
  rw [mollifierBase, ContDiffBump.normed_def,
    (mollifierBump n).zero_of_le_dist (by simpa [Real.dist_eq] using hx), zero_div]

private lemma periodic_periodicMollifier (n : ℕ) : Periodic (periodicMollifier n) 1 := fun x ↦ by
  simp only [periodicMollifier, toIcoMod_add_right]

private lemma nonneg_periodicMollifier (n : ℕ) (x : ℝ) : 0 ≤ periodicMollifier n x :=
  (mollifierBump n).nonneg_normed _

private lemma periodicMollifier_eq_base_on_Icc (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)) : periodicMollifier n x = mollifierBase n x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hmod : toIcoMod zero_lt_one (-1 / 2 : ℝ) (1 / 2) = -1 / 2 := by
      rw [show (1 / 2 : ℝ) = (-1 / 2 : ℝ) + 1 by norm_num, toIcoMod_add_right,
        toIcoMod_eq_self]
      constructor <;> norm_num
    rw [periodicMollifier, hmod,
      mollifierBase_zero_of_rOut_le n (le_trans (mollifierBump_rOut_le_quarter n) (by norm_num)),
      mollifierBase_zero_of_rOut_le n (le_trans (mollifierBump_rOut_le_quarter n) (by norm_num))]
  · rw [periodicMollifier,
      (toIcoMod_eq_self (hp := zero_lt_one)).mpr ⟨hx.1, by linarith⟩]

private lemma integral_periodicMollifier (n : ℕ) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), periodicMollifier n x = 1 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
    setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
      periodicMollifier_eq_base_on_Icc n (Ioc_subset_Icc_self hx)]
  have hfull : ∫ x in Ioc (-1 / 2 : ℝ) (1 / 2), mollifierBase n x = ∫ x : ℝ, mollifierBase n x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      have habs : (1 / 2 : ℝ) ≤ |x| := by
        rcases hx with hle | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      exact mollifierBase_zero_of_rOut_le n
        (le_trans (mollifierBump_rOut_le_quarter n) (by linarith))
  rw [hfull, mollifierBase, ContDiffBump.integral_normed]

private lemma toIcoMod_eq_sub_int {z : ℝ} {m : ℤ}
    (hmem : z - (m : ℝ) ∈ Ico (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1)) :
    toIcoMod zero_lt_one (-1 / 2 : ℝ) z = z - (m : ℝ) := by
  conv_lhs => rw [show z = (z - (m : ℝ)) + (m : ℤ) * (1 : ℝ) by ring]
  rw [toIcoMod_add_intCast_mul, (toIcoMod_eq_self (hp := zero_lt_one)).mpr hmem]

private lemma contDiff_periodicMollifier (n : ℕ) : ContDiff ℝ ∞ (periodicMollifier n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let k : ℤ := toIcoDiv zero_lt_one (-1 / 2 : ℝ) x
  let y : ℝ := toIcoMod zero_lt_one (-1 / 2 : ℝ) x
  have hy_mem : y ∈ Ico (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1) :=
    toIcoMod_mem_Ico zero_lt_one (-1 / 2) x
  have hy_eq : x - (k : ℝ) = y := by
    simpa [k, y, mul_one] using self_sub_toIcoDiv_mul zero_lt_one (-1 / 2 : ℝ) x
  rcases eq_or_lt_of_le hy_mem.1 with hy_left | hy_gt
  · have h_ev : periodicMollifier n =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
      filter_upwards [Ioo_mem_nhds (by linarith : x - 1 / 4 < x)
        (by linarith : x < x + 1 / 4)] with z hz
      change periodicMollifier n z = 0
      by_cases hzx : x ≤ z
      · rw [periodicMollifier,
          toIcoMod_eq_sub_int (m :=
            k) ⟨by linarith [hy_eq, hy_left], by linarith [hz.2, hy_eq, hy_left]⟩]
        exact mollifierBase_zero_of_rOut_le n (le_trans (mollifierBump_rOut_le_quarter n) (by
          rw [abs_of_nonpos (by linarith [hz.2, hy_eq, hy_left])]; linarith [hz.2, hy_eq, hy_left]))
      · push Not at hzx
        rw [periodicMollifier, toIcoMod_eq_sub_int (m := k - 1) (by
          push_cast; constructor <;> linarith [hz.1, hy_eq, hy_left, hzx])]
        exact mollifierBase_zero_of_rOut_le n (le_trans (mollifierBump_rOut_le_quarter n) (by
          push_cast; rw [abs_of_nonneg (by linarith [hz.1, hy_eq, hy_left])]
          linarith [hz.1, hy_eq, hy_left]))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h_ev
  · have h_ev : periodicMollifier n =ᶠ[𝓝 x] fun z ↦ mollifierBase n (z - (k : ℝ)) := by
      filter_upwards [Ioo_mem_nhds (by linarith [hy_eq, hy_gt] : (k : ℝ) - 1 / 2 < x)
        (by linarith [hy_eq, hy_mem.2] : x < (k : ℝ) + 1 / 2)] with z hz
      rw [periodicMollifier, toIcoMod_eq_sub_int (m := k) ⟨by linarith [hz.1], by linarith [hz.2]⟩]
    exact (((mollifierBump n).contDiff_normed).comp
      (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq h_ev

private lemma l1_contraction_torusConv_mollifier {h : UnitAddCircle → ℝ}
    (hh : Integrable h (volume : Measure UnitAddCircle)) (n : ℕ) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |torusConv h (periodicMollifier n) x|) ≤
      ∫ z : UnitAddCircle, |h z| := by
  have hη_per := periodic_periodicMollifier n
  have hη_cont := (contDiff_periodicMollifier n).continuous
  have hη_nn : ∀ z : UnitAddCircle, 0 ≤ hη_per.lift z := fun z ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact nonneg_periodicMollifier n x
  have hconv_cont := continuous_torusConv hh hη_cont hη_per
  have habs_cont := continuous_torusConv hh.abs hη_cont hη_per
  have hpt : ∀ x : ℝ,
      |torusConv h (periodicMollifier n) x| ≤
        torusConv (fun z ↦ |h z|) (periodicMollifier n) x := fun x ↦ by
    rw [torusConv_eq_scalarConv_lift h hη_per x,
      torusConv_eq_scalarConv_lift (fun z ↦ |h z|) hη_per x,
      MeasureTheory.scalarConv_apply, MeasureTheory.scalarConv_apply, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_nn _)]
  calc
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |torusConv h (periodicMollifier n) x|)
        ≤ ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            torusConv (fun z ↦ |h z|) (periodicMollifier n) x :=
      intervalIntegral.integral_mono_on (by norm_num)
        (hconv_cont.abs.intervalIntegrable (-1 / 2) (1 / 2))
        (habs_cont.intervalIntegrable (-1 / 2) (1 / 2)) fun x _ ↦ hpt x
    _ = (∫ z : UnitAddCircle, |h z|) *
          (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), periodicMollifier n x) :=
      integral_torusConv hh.abs hη_cont hη_per
    _ = ∫ z : UnitAddCircle, |h z| := by rw [integral_periodicMollifier n, mul_one]

private lemma torusConv_mollifier_sub_continuous_le {g : UnitAddCircle → ℝ}
    (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      |torusConv g (periodicMollifier n) x - g (x : UnitAddCircle)| ≤ ε := by
  let gR : ℝ → ℝ := fun x ↦ g (x : UnitAddCircle)
  have hgR_cont : Continuous gR := hg.comp (AddCircle.continuous_mk' 1)
  have hgR_unif : UniformContinuousOn gR (Icc (-1 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hgR_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hgR_unif ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * δ))
  refine ⟨N, fun n hn x hx ↦ ?_⟩
  have hrOut_lt : (mollifierBump n).rOut < δ := by
    change (1 : ℝ) / (2 * ((n : ℝ) + 2)) < δ
    have hN' : 1 / (2 * δ) < (n : ℝ) + 2 := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp hN']
  have hη_per := periodic_periodicMollifier n
  have hη_cont := (contDiff_periodicMollifier n).continuous
  have hconv_swap : torusConv g (periodicMollifier n) x =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), gR (x - t) * periodicMollifier n t := by
    rw [torusConv_apply]
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun y : ℝ ↦ gR y * periodicMollifier n (x - y))
      (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) x
    have hsimp : (fun t : ℝ ↦ gR (x - t) * periodicMollifier n (x - (x - t))) =
        fun t : ℝ ↦ gR (x - t) * periodicMollifier n t := by
      ext t; simp [sub_sub_cancel]
    rw [hsimp, show x - (-1 / 2 : ℝ) = x + 1 / 2 by ring] at hsub
    have hper_int : Periodic (fun y : ℝ ↦ gR y * periodicMollifier n (x - y)) 1 := fun y ↦ by
      dsimp only
      have h1 : gR (y + 1) = gR y := by simp only [gR, AddCircle.coe_add_period 1 y]
      have h2 : periodicMollifier n (x - (y + 1)) = periodicMollifier n (x - y) := by
        conv_rhs => rw [show x - y = x - (y + 1) + 1 by ring]
        exact (hη_per (x - (y + 1))).symm
      rw [h1, h2]
    have hshift := hper_int.intervalIntegral_add_eq (x - 1 / 2) (-1 / 2)
    rw [show (x - 1 / 2 : ℝ) + 1 = x + 1 / 2 by ring,
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hshift
    exact hshift.symm.trans hsub.symm
  have hdiff : torusConv g (periodicMollifier n) x - g (x : UnitAddCircle) =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (gR (x - t) - gR x) * periodicMollifier n t := by
    rw [hconv_swap]
    have h1 : g (x : UnitAddCircle) =
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), gR x * periodicMollifier n t := by
      rw [intervalIntegral.integral_const_mul, integral_periodicMollifier n, mul_one]
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ gR (x - t) * periodicMollifier n t)
        volume (-1 / 2) (1 / 2) :=
      ((hgR_cont.comp (continuous_const.sub continuous_id)).mul hη_cont).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ gR x * periodicMollifier n t)
        volume (-1 / 2) (1 / 2) :=
      (continuous_const.mul hη_cont).intervalIntegrable _ _
    conv_lhs => rw [h1]
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hdiff]
  calc
    |∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (gR (x - t) - gR x) * periodicMollifier n t|
        ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            |(gR (x - t) - gR x) * periodicMollifier n t| :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ε * periodicMollifier n t := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((((hgR_cont.comp (continuous_const.sub continuous_id)).sub continuous_const).mul
          hη_cont).abs.intervalIntegrable (-1 / 2) (1 / 2))
        ((continuous_const.mul hη_cont).intervalIntegrable (-1 / 2) (1 / 2)) fun t ht ↦ ?_
      rw [abs_mul, abs_of_nonneg (nonneg_periodicMollifier n t)]
      by_cases hts : (mollifierBump n).rOut ≤ |t|
      · simp [periodicMollifier_eq_base_on_Icc n ht, mollifierBase_zero_of_rOut_le n hts]
      · push Not at hts
        have ht4 : |t| < 1 / 4 := lt_of_lt_of_le hts (mollifierBump_rOut_le_quarter n)
        rw [abs_lt] at ht4
        have hxt_mem : x - t ∈ Icc (-1 : ℝ) 1 :=
          ⟨by linarith [hx.1, ht4.2], by linarith [hx.2, ht4.1]⟩
        have hx_mem : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hdist : dist (x - t) x < δ := by
          rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]; exact lt_trans hts hrOut_lt
        exact mul_le_mul_of_nonneg_right
          (le_of_lt (by simpa [Real.dist_eq] using hδ (x - t) hxt_mem x hx_mem hdist))
          (nonneg_periodicMollifier n t)
    _ = ε := by rw [intervalIntegral.integral_const_mul, integral_periodicMollifier n, mul_one]

/-- Smooth nonnegative periodic `L¹` approximation of any a.e. nonnegative integrable kernel
`ψ ∈ L¹(UnitAddCircle)` preserving the total Haar integral. -/
theorem exists_smooth_nonneg_l1_approx {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ) :
    ∃ ψₙ : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (ψₙ n) ∧ Periodic (ψₙ n) 1 ∧ (∀ x : ℝ, 0 ≤ ψₙ n x)) ∧
      (∀ n, (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψₙ n x) = ∫ z : UnitAddCircle, ψ z) ∧
      Filter.Tendsto
        (fun n ↦ ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |ψₙ n x - ψ (x : UnitAddCircle)|)
        Filter.atTop (𝓝 0) := by
  refine ⟨fun n ↦ torusConv ψ (periodicMollifier n), ?_, ?_, ?_⟩
  · intro n
    have hη_smooth := contDiff_periodicMollifier n
    have hη_per := periodic_periodicMollifier n
    refine ⟨contDiff_torusConv hψ_int hη_smooth hη_per, periodic_torusConv ψ hη_per, fun x ↦ ?_⟩
    dsimp only
    rw [torusConv_eq_scalarConv_lift ψ hη_per x]
    refine MeasureTheory.scalarConv_nonneg_of_nonneg_right hψ_nn (fun z ↦ ?_) _
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact nonneg_periodicMollifier n y
  · intro n
    rw [integral_torusConv hψ_int (contDiff_periodicMollifier n).continuous
      (periodic_periodicMollifier n), integral_periodicMollifier n, mul_one]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hmem : MemLp ψ 1 (volume : Measure UnitAddCircle) := memLp_one_iff_integrable.mpr hψ_int
    obtain ⟨g, -, hsub_le, hg_cont, -⟩ :=
      hmem.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.one_ne_top
        (ENNReal.ofReal_pos.mpr (show 0 < ε / 4 by linarith)).ne'
    have hg_int : Integrable g (volume : Measure UnitAddCircle) :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    have hl1_sub : ∫ z : UnitAddCircle, |ψ z - g z| ≤ ε / 4 := by
      have h1 : (∫ z : UnitAddCircle, ‖(ψ - g) z‖) =
          (eLpNorm (ψ - g) 1 (volume : Measure UnitAddCircle)).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm,
          ← ofReal_integral_norm_eq_lintegral_eNorm (hψ_int.sub hg_int),
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact (hψ_int.sub hg_int).aestronglyMeasurable
      have h2 : (eLpNorm (ψ - g) 1 (volume : Measure UnitAddCircle)).toReal ≤ ε / 4 :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub_le).trans_eq
          (ENNReal.toReal_ofReal (by linarith))
      simpa [Real.norm_eq_abs, Pi.sub_apply] using h1.trans_le h2
    obtain ⟨N, hN⟩ := torusConv_mollifier_sub_continuous_le hg_cont (show 0 < ε / 3 by linarith)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg (by norm_num)
      fun _ _ ↦ abs_nonneg _)]
    have hη_cont := (contDiff_periodicMollifier n).continuous
    have hη_per := periodic_periodicMollifier n
    have hψ_ii := intervalIntegrable_coe_circle hψ_int
    have hg_ii := intervalIntegrable_coe_circle hg_int
    have hψn_ii := (continuous_torusConv hψ_int hη_cont hη_per).intervalIntegrable
      (μ := volume) (-1 / 2 : ℝ) (1 / 2)
    have hgn_ii := (continuous_torusConv hg_int hη_cont hη_per).intervalIntegrable
      (μ := volume) (-1 / 2 : ℝ) (1 / 2)
    have hdiff_ii := (continuous_torusConv (hψ_int.sub hg_int) hη_cont hη_per).intervalIntegrable
      (μ := volume) (-1 / 2 : ℝ) (1 / 2)
    have hlin : ∀ x : ℝ,
        torusConv ψ (periodicMollifier n) x - torusConv g (periodicMollifier n) x =
          torusConv (ψ - g) (periodicMollifier n) x := fun x ↦ by
      simp only [torusConv_apply]
      have h1 : IntervalIntegrable
          (fun y : ℝ ↦ ψ (y : UnitAddCircle) * periodicMollifier n (x - y))
          volume (-1 / 2) (1 / 2) :=
        hψ_ii.mul_continuousOn (hη_cont.comp (continuous_const.sub continuous_id)).continuousOn
      have h2 : IntervalIntegrable
          (fun y : ℝ ↦ g (y : UnitAddCircle) * periodicMollifier n (x - y))
          volume (-1 / 2) (1 / 2) :=
        hg_ii.mul_continuousOn (hη_cont.comp (continuous_const.sub continuous_id)).continuousOn
      rw [← intervalIntegral.integral_sub h1 h2]
      exact intervalIntegral.integral_congr fun y _ ↦ by simp [sub_mul]
    have htri : ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        |torusConv ψ (periodicMollifier n) x - ψ (x : UnitAddCircle)| ≤
          |torusConv (ψ - g) (periodicMollifier n) x| +
            |torusConv g (periodicMollifier n) x - g (x : UnitAddCircle)| +
            |ψ (x : UnitAddCircle) - g (x : UnitAddCircle)| := fun x _ ↦ by
      rw [show torusConv ψ (periodicMollifier n) x - ψ (x : UnitAddCircle) =
        (torusConv (ψ - g) (periodicMollifier n) x +
          (torusConv g (periodicMollifier n) x - g (x : UnitAddCircle))) -
          (ψ (x : UnitAddCircle) - g (x : UnitAddCircle)) by rw [← hlin x]; ring]
      linarith [abs_sub (torusConv (ψ - g) (periodicMollifier n) x +
          (torusConv g (periodicMollifier n) x - g (x : UnitAddCircle)))
        (ψ (x : UnitAddCircle) - g (x : UnitAddCircle)),
        abs_add_le (torusConv (ψ - g) (periodicMollifier n) x)
          (torusConv g (periodicMollifier n) x - g (x : UnitAddCircle))]
    have hterm1 : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        |torusConv (ψ - g) (periodicMollifier n) x|) ≤ ε / 4 :=
      (l1_contraction_torusConv_mollifier (hψ_int.sub hg_int) n).trans hl1_sub
    have hterm2 : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        |torusConv g (periodicMollifier n) x - g (x : UnitAddCircle)|) ≤ ε / 3 :=
      (intervalIntegral.integral_mono_on (by norm_num) (hgn_ii.sub hg_ii).abs
        intervalIntegrable_const fun x hx ↦ hN n hn x hx).trans_eq (by norm_num)
    have hterm3 : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        |ψ (x : UnitAddCircle) - g (x : UnitAddCircle)|) ≤ ε / 4 := by
      rw [← integral_circle_eq_intervalIntegral (fun z ↦ |ψ z - g z|)]; exact hl1_sub
    calc
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          |torusConv ψ (periodicMollifier n) x - ψ (x : UnitAddCircle)|)
          ≤ ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
              (|torusConv (ψ - g) (periodicMollifier n) x| +
                |torusConv g (periodicMollifier n) x - g (x : UnitAddCircle)| +
                |ψ (x : UnitAddCircle) - g (x : UnitAddCircle)|) :=
        intervalIntegral.integral_mono_on (by norm_num) (hψn_ii.sub hψ_ii).abs
          ((hdiff_ii.abs.add (hgn_ii.sub hg_ii).abs).add (hψ_ii.sub hg_ii).abs) htri
      _ = (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |torusConv (ψ - g) (periodicMollifier n) x|) +
            (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
              |torusConv g (periodicMollifier n) x - g (x : UnitAddCircle)|) +
            (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
              |ψ (x : UnitAddCircle) - g (x : UnitAddCircle)|) := by
        rw [intervalIntegral.integral_add (hdiff_ii.abs.add (hgn_ii.sub hg_ii).abs)
          (hψ_ii.sub hg_ii).abs, intervalIntegral.integral_add hdiff_ii.abs (hgn_ii.sub hg_ii).abs]
      _ < ε := by linarith

end PeriodicMollifier

section CutoffsAndStability

/-- Smooth compactly supported cutoff of the identity on `ℝ` agreeing with `v ↦ v` on `[-M, M]`,
dominated pointwise by `|v|`, and globally bounded together with its derivative. -/
theorem exists_smooth_id_cutoff {M : ℝ} (hM : 0 ≤ M) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ v : ℝ, |v| ≤ M → θ v = v) ∧
      (∀ v : ℝ, |θ v| ≤ |v|) ∧ (∃ B ≥ (0 : ℝ), ∀ v : ℝ, |θ v| ≤ B) ∧
      (∃ L ≥ (0 : ℝ), ∀ v : ℝ, |deriv θ v| ≤ L) := by
  let b : ContDiffBump (0 : ℝ) := ⟨M + 1, M + 2, by linarith, by linarith⟩
  let θ : ℝ → ℝ := fun v ↦ v * b v
  have hθ_smooth : ContDiff ℝ ∞ θ := contDiff_id.mul b.contDiff
  have hθ_id : ∀ v : ℝ, |v| ≤ M → θ v = v := fun v hv ↦ by
    have hmem : v ∈ Metric.closedBall (0 : ℝ) b.rIn := by
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, b]; linarith
    simp [θ, b.one_of_mem_closedBall hmem]
  have hθ_le_abs : ∀ v : ℝ, |θ v| ≤ |v| := fun v ↦ by
    simp only [θ, abs_mul, abs_of_nonneg b.nonneg]
    exact mul_le_of_le_one_right (abs_nonneg v) b.le_one
  have hθ_zero : ∀ v : ℝ, M + 2 ≤ |v| → θ v = 0 := fun v hv ↦ by
    simp [θ, b.zero_of_le_dist (by simpa [Real.dist_eq, b] using hv)]
  refine ⟨θ, hθ_smooth, hθ_id, hθ_le_abs, ⟨M + 2, by linarith, fun v ↦ ?_⟩, ?_⟩
  · by_cases hv : |v| ≤ M + 2
    · exact (hθ_le_abs v).trans hv
    · rw [hθ_zero v (le_of_not_ge hv), abs_zero]; linarith
  · have hd_cont : Continuous (deriv θ) := (hθ_smooth.of_le (by simp)).continuous_deriv_one
    obtain ⟨L₀, hL₀⟩ := isCompact_Icc.bddAbove_image
      (hd_cont.abs.continuousOn (s := Icc (-(M + 3)) (M + 3)))
    refine ⟨max L₀ 0, le_max_right _ _, fun v ↦ ?_⟩
    by_cases hv : |v| ≤ M + 3
    · rw [abs_le] at hv; exact (hL₀ ⟨v, ⟨hv.1, hv.2⟩, rfl⟩).trans (le_max_left _ _)
    · push Not at hv
      have h_ev : θ =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (by linarith : v - 1 < v) (by linarith : v < v + 1)] with w hw
        refine hθ_zero w ?_
        rcases le_total 0 v with hv0 | hv0
        · rw [abs_of_nonneg hv0] at hv
          rw [abs_of_nonneg (by linarith [hw.1])]; linarith [hw.1]
        · rw [abs_of_nonpos hv0] at hv
          rw [abs_of_nonpos (by linarith [hw.2])]; linarith [hw.2]
      rw [h_ev.deriv_eq, deriv_const v (0 : ℝ), abs_zero]
      exact le_max_right _ _

/-- Smooth spatially `1`-periodic extension of a smooth spatially `1`-periodic function on the
open time strip `(-b, b) × ℝ` to all of `ℝ × ℝ`, agreeing with the original function on
`(-(a + b)/2, (a + b)/2) × ℝ`. -/
theorem exists_smooth_periodic_time_extension {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {f : ℝ × ℝ → ℝ} (hf_smooth : ContDiffOn ℝ ∞ f (Ioo (-b) b ×ˢ univ))
    (hf_per : ∀ t ∈ Ioo (-b) b, Periodic (fun x ↦ f (t, x)) 1) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t : ℝ, Periodic (fun x ↦ g (t, x)) 1) ∧
      (∀ t ∈ Ioo (-((a + b) / 2)) ((a + b) / 2), ∀ x : ℝ, g (t, x) = f (t, x)) := by
  let r₁ : ℝ := (a + b) / 2
  let r₂ : ℝ := (a + 3 * b) / 4
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂_lt : r₂ < b := by dsimp [r₂]; linarith
  let χ : ContDiffBump (0 : ℝ) := ⟨r₁, r₂, hr₁_pos, hr₁_lt⟩
  let g : ℝ × ℝ → ℝ := fun p ↦ if p.1 ∈ Ioo (-b) b then χ p.1 * f p else 0
  have hg_smooth : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p.1 ∈ Ioo (-b) b
    · have hU_open : IsOpen (Ioo (-b) b ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
      have hpU : p ∈ Ioo (-b) b ×ˢ (univ : Set ℝ) := ⟨hp, trivial⟩
      have h_ev : g =ᶠ[𝓝 p] fun q : ℝ × ℝ ↦ χ q.1 * f q := by
        filter_upwards [hU_open.mem_nhds hpU] with q hq
        simp only [g, ite_eq_left_iff]; intro h; exact (h hq.1).elim
      exact ((χ.contDiff.comp contDiff_fst).contDiffAt.mul
        (hf_smooth.contDiffAt (hU_open.mem_nhds hpU))).congr_of_eventuallyEq h_ev
    · have hp_abs : r₂ < |p.1| := by
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hp
        rcases hp with hle | hge
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have h_ev : g =ᶠ[𝓝 p] (0 : ℝ × ℝ → ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_fst.abs).mem_nhds hp_abs] with q hq
        change g q = 0
        have hχ0 : χ q.1 = 0 :=
          χ.zero_of_le_dist (by simpa [Real.dist_eq, χ] using le_of_lt hq)
        simp only [g, hχ0, zero_mul, ite_self]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h_ev
  refine ⟨g, hg_smooth, ?_, ?_⟩
  · intro t x
    simp only [g]
    split_ifs with ht
    · have hper := hf_per t ht x
      dsimp only at hper
      rw [hper]
    · rfl
  · intro t ht x
    have ht_b : t ∈ Ioo (-b) b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht_ball : t ∈ Metric.closedBall (0 : ℝ) χ.rIn := by
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, χ, r₁, abs_le]
      exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    simp only [g, ite_eq_left_iff.mpr (fun h ↦ (h ht_b).elim),
      χ.one_of_mem_closedBall ht_ball, one_mul]

/-- Pointwise stability of `torusConv` under `L¹` convergence of kernels on `UnitAddCircle` and
uniform convergence of continuous `1`-periodic profiles on `ℝ`. -/
theorem tendsto_torusConv_of_l1_and_uniform {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) {ψₙ : ℕ → UnitAddCircle → ℝ}
    (hψₙ_int : ∀ n, Integrable (ψₙ n) (volume : Measure UnitAddCircle))
    (hψ_tend : Filter.Tendsto
      (fun n ↦ ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        |ψₙ n (x : UnitAddCircle) - ψ (x : UnitAddCircle)|)
      Filter.atTop (𝓝 0))
    {fₙ : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hfₙ_cont : ∀ n, Continuous (fₙ n))
    (hfₙ_per : ∀ n, Periodic (fₙ n) 1) (hf_cont : Continuous f) (hf_per : Periodic f 1)
    (hf_unif : TendstoUniformly fₙ f Filter.atTop) (x : ℝ) :
    Filter.Tendsto (fun n ↦ torusConv (ψₙ n) (fₙ n) x) Filter.atTop (𝓝 (torusConv ψ f x)) := by
  obtain ⟨M₀, hM₀⟩ := bddAbove_range_of_continuous_periodic hf_cont.abs (hf_per.comp abs)
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hf_le : ∀ z : UnitAddCircle, |hf_per.lift z| ≤ M := fun z ↦ by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact (hM₀ ⟨y, rfl⟩).trans (le_max_left _ _)
  let Iψ : ℝ := ∫ z : UnitAddCircle, |ψ z|
  have hIψ_nn : 0 ≤ Iψ := integral_nonneg fun _ ↦ abs_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ₁ : ℝ := min 1 (ε / (2 * (M + 1)))
  let δ₂ : ℝ := ε / (2 * (Iψ + 2))
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (by positivity)
  have hδ₂_pos : 0 < δ₂ := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hψ_tend) δ₁ hδ₁_pos
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hf_unif δ₂ hδ₂_pos)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  let D : ℝ := ∫ z : UnitAddCircle, |ψₙ n z - ψ z|
  have hD_eq : D = ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      |ψₙ n (y : UnitAddCircle) - ψ (y : UnitAddCircle)| :=
    integral_circle_eq_intervalIntegral (fun z ↦ |ψₙ n z - ψ z|)
  have hD_lt : D < δ₁ := by
    have h := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
    rw [Real.dist_eq, sub_zero, ← hD_eq, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
    exact h
  have hD_le1 : D ≤ 1 := le_of_lt (lt_of_lt_of_le hD_lt (min_le_left _ _))
  have hD_le2 : D ≤ ε / (2 * (M + 1)) := le_of_lt (lt_of_lt_of_le hD_lt (min_le_right _ _))
  have hf_close : ∀ z : UnitAddCircle, |(hfₙ_per n).lift z - hf_per.lift z| ≤ δ₂ := fun z ↦ by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    have h := hN₂ n (le_trans (le_max_right N₁ N₂) hn) y
    rw [Real.dist_eq, abs_sub_comm] at h
    exact le_of_lt h
  have h_int₁ : Integrable
      (fun y : UnitAddCircle ↦ ψₙ n y * (hfₙ_per n).lift ((x : UnitAddCircle) - y)) volume :=
    MeasureTheory.integrable_scalarConv_integrand_of_memLp_top (hψₙ_int n)
      (memLp_top_lift_of_continuous (hfₙ_cont n) (hfₙ_per n)) _
  have h_int₂ : Integrable
      (fun y : UnitAddCircle ↦ ψ y * hf_per.lift ((x : UnitAddCircle) - y)) volume :=
    MeasureTheory.integrable_scalarConv_integrand_of_memLp_top hψ_int
      (memLp_top_lift_of_continuous hf_cont hf_per) _
  rw [Real.dist_eq, torusConv_eq_scalarConv_lift (ψₙ n) (hfₙ_per n) x,
    torusConv_eq_scalarConv_lift ψ hf_per x,
    MeasureTheory.scalarConv_apply, MeasureTheory.scalarConv_apply,
    ← integral_sub h_int₁ h_int₂]
  have hpt : ∀ y : UnitAddCircle,
      ‖ψₙ n y * (hfₙ_per n).lift ((x : UnitAddCircle) - y) -
          ψ y * hf_per.lift ((x : UnitAddCircle) - y)‖ ≤
        M * |ψₙ n y - ψ y| + δ₂ * (|ψₙ n y - ψ y| + |ψ y|) := fun y ↦ by
    set a := ψₙ n y
    set c := ψ y
    set b := (hfₙ_per n).lift ((x : UnitAddCircle) - y)
    set d := hf_per.lift ((x : UnitAddCircle) - y)
    have ha_le : |a| ≤ |a - c| + |c| := by
      conv_lhs => rw [show a = (a - c) + c by ring]
      exact abs_add_le (a - c) c
    rw [Real.norm_eq_abs, show a * b - c * d = (a - c) * d + a * (b - d) by ring]
    calc
      |(a - c) * d + a * (b - d)| ≤ |(a - c) * d| + |a * (b - d)| := abs_add_le _ _
      _ = |a - c| * |d| + |a| * |b - d| := by rw [abs_mul, abs_mul]
      _ ≤ |a - c| * M + (|a - c| + |c|) * δ₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (hf_le _) (abs_nonneg _))
          (mul_le_mul ha_le (hf_close _) (abs_nonneg _) (by positivity))
      _ = M * |a - c| + δ₂ * (|a - c| + |c|) := by ring
  have hdiff_abs : Integrable (fun y : UnitAddCircle ↦ |ψₙ n y - ψ y|) volume :=
    ((hψₙ_int n).sub hψ_int).abs
  have hψ_abs : Integrable (fun y : UnitAddCircle ↦ |ψ y|) volume := hψ_int.abs
  have hsum_abs : Integrable (fun y : UnitAddCircle ↦ |ψₙ n y - ψ y| + |ψ y|) volume :=
    hdiff_abs.add hψ_abs
  have hdom_int : Integrable (fun y : UnitAddCircle ↦
      M * |ψₙ n y - ψ y| + δ₂ * (|ψₙ n y - ψ y| + |ψ y|)) volume :=
    (hdiff_abs.const_mul M).add (hsum_abs.const_mul δ₂)
  calc
    |∫ y : UnitAddCircle,
        (ψₙ n y * (hfₙ_per n).lift ((x : UnitAddCircle) - y) -
          ψ y * hf_per.lift ((x : UnitAddCircle) - y))|
        ≤ ∫ y : UnitAddCircle,
            ‖ψₙ n y * (hfₙ_per n).lift ((x : UnitAddCircle) - y) -
              ψ y * hf_per.lift ((x : UnitAddCircle) - y)‖ := by
      rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ y : UnitAddCircle, (M * |ψₙ n y - ψ y| + δ₂ * (|ψₙ n y - ψ y| + |ψ y|)) :=
      integral_mono (h_int₁.sub h_int₂).norm hdom_int hpt
    _ = M * D + δ₂ * (D + Iψ) := by
      rw [integral_add (hdiff_abs.const_mul M) (hsum_abs.const_mul δ₂),
        integral_const_mul, integral_const_mul, integral_add hdiff_abs hψ_abs]
    _ ≤ M * (ε / (2 * (M + 1))) + δ₂ * (1 + Iψ) :=
      add_le_add (mul_le_mul_of_nonneg_left hD_le2 hM_nn)
        (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ₂_pos))
    _ < ε / 2 + ε / 2 := by
      have h1 : M * (ε / (2 * (M + 1))) < ε / 2 := by
        have hfrac : M / (M + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have heq : M * (ε / (2 * (M + 1))) = (M / (M + 1)) * (ε / 2) := by
          field_simp [show M + 1 ≠ 0 by linarith]
        rw [heq]; nlinarith
      have h2 : δ₂ * (1 + Iψ) < ε / 2 := by
        have hfrac : (1 + Iψ) / (Iψ + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have heq : δ₂ * (1 + Iψ) = ((1 + Iψ) / (Iψ + 2)) * (ε / 2) := by
          dsimp only [δ₂]; field_simp [show Iψ + 2 ≠ 0 by linarith]
        rw [heq]; nlinarith
      linarith
    _ = ε := by ring

end CutoffsAndStability

end PDE.EulerAlignment
