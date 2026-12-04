/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.PlanarAxisSquare
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform Teichmüller–Wittich–Belinskii Real-Axis Integrability

This module develops uniform, singular-integral, horizontal-slice `L²`, and vanishing uniform
Teichmüller–Wittich–Belinskii (TWB) real-axis integrability criteria for planar functions
`μ : ℂ → ℂ`, together with baseline witnesses, nonzero-constant obstructions, and sufficiency
bridges.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Complex.SatisfiesUniformTWB`: uniform TWB real-axis integrability of `μ : ℂ → ℂ`.
* `PaperLib.Complex.SatisfiesUniformSingularTWB`: uniform singular-integral TWB integrability of
  `μ : ℂ → ℂ`.
* `PaperLib.Complex.sliceL2Norm`: horizontal-slice `L²` norm `σ_μ(y)` at height `y : ℝ`.
* `PaperLib.Complex.SatisfiesVanishingUniformTWB`: vanishing uniform TWB real-axis integrability.

## Main results

* `PaperLib.Complex.satisfiesUniformTWB_zero`,
  `PaperLib.Complex.not_satisfiesUniformTWB_const_of_ne_zero`,
  `PaperLib.Complex.satisfiesUniformTWB_indicator_axisSquare`: baseline witnesses and
  nonzero-constant obstruction for uniform TWB integrability.
* `PaperLib.Complex.satisfiesUniformTWB_of_singular_integral`,
  `PaperLib.Complex.SatisfiesUniformSingularTWB.satisfiesUniformTWB`: singular-integral
  sufficiency criteria for uniform TWB integrability.
* `PaperLib.Complex.satisfiesUniformSingularTWB_zero`,
  `PaperLib.Complex.satisfiesUniformSingularTWB_indicator_axisSquare`,
  `PaperLib.Complex.not_satisfiesUniformSingularTWB_const_of_ne_zero`: baseline witnesses and
  nonzero-constant obstruction for uniform singular-integral TWB integrability.
* `PaperLib.Complex.satisfiesUniformSingularTWB_of_sliceL2Norm`,
  `PaperLib.Complex.satisfiesUniformTWB_of_sliceL2Norm`: horizontal-slice `L²` sufficiency
  criteria.
* `PaperLib.Complex.satisfiesVanishingUniformTWB_zero`: baseline witness for vanishing uniform TWB
  integrability.

## References

* Olli Lehto and Kaarlo I. Virtanen, *Quasiconformal Mappings in the Plane*, 2nd edition,
  Springer, Berlin (1973), `doi:10.1007/978-3-642-65513-5`.
* Stephen W. Semmes, *Quasiconformal mappings and chord-arc curves*, Trans. Amer. Math. Soc.
  306 (1988), no. 1, 233–263, `doi:10.1090/s0002-9947-1988-0927689-1`.
* Loukas Grafakos, *Classical Fourier Analysis*, 3rd edition, Graduate Texts in Mathematics,
  Springer, New York (2014), `doi:10.1007/978-1-4939-1194-3`.
-/

public section

namespace PaperLib.Complex

open MeasureTheory Set Filter Metric
open scoped Topology

/-- Uniform Teichmüller–Wittich–Belinskii (TWB) real-axis integrability: there exists `M > 0`
such that for every `t : ℝ`, `z ↦ ‖μ (z + t)‖ / ‖z‖ ^ 2` is planar Lebesgue integrable with
integral at most `M`. -/
@[expose] def SatisfiesUniformTWB (μ : ℂ → ℂ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ,
    Integrable (fun z : ℂ ↦ ‖μ (z + t)‖ / ‖z‖ ^ 2) volume ∧
      ∫ z : ℂ, ‖μ (z + t)‖ / ‖z‖ ^ 2 ≤ M

/-- Characterization of `PaperLib.Complex.SatisfiesUniformTWB`. -/
@[grind =]
lemma satisfiesUniformTWB_iff {μ : ℂ → ℂ} :
    SatisfiesUniformTWB μ ↔ ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ,
      Integrable (fun z : ℂ ↦ ‖μ (z + t)‖ / ‖z‖ ^ 2) volume ∧
        ∫ z : ℂ, ‖μ (z + t)‖ / ‖z‖ ^ 2 ≤ M :=
  Iff.rfl

/-- Positive baseline witness: `μ = 0` satisfies uniform TWB real-axis integrability. -/
theorem satisfiesUniformTWB_zero : SatisfiesUniformTWB 0 := by
  refine ⟨1, zero_lt_one, fun _ ↦ ?_⟩
  simp only [Pi.zero_apply, norm_zero, zero_div]
  exact ⟨integrable_zero _ _ _, by simp⟩

/-- Negative non-tautology witness: no nonzero constant function `z ↦ c` (`c ≠ 0`) on `ℂ`
satisfies uniform TWB real-axis integrability. -/
theorem not_satisfiesUniformTWB_const_of_ne_zero {c : ℂ} (hc : c ≠ 0) :
    ¬ SatisfiesUniformTWB (fun _ : ℂ ↦ c) := by
  rintro ⟨M, _, hTWB⟩
  obtain ⟨hint, hM⟩ := hTWB 0
  let center : ℕ → ℂ := fun n ↦ { re := (2 : ℝ) ^ n, im := 2 * (2 : ℝ) ^ n }
  let Q : ℕ → Set ℂ := fun n ↦ axisSquare (center n) ((2 : ℝ) ^ n / 2)
  have hQ_meas : ∀ n : ℕ, MeasurableSet (Q n) := fun _ ↦ measurableSet_axisSquare _ _
  have hQ_norm : ∀ n : ℕ, ∀ z ∈ Q n, ‖z‖ ^ 2 ≤ 9 * ((2 : ℝ) ^ n) ^ 2 := fun n z hz ↦ by
    simp only [Q, center, mem_axisSquare_iff, abs_le, _root_.Complex.sub_re,
      _root_.Complex.sub_im] at hz
    have hre_sq : z.re ^ 2 ≤ ((5 / 4 : ℝ) * (2 : ℝ) ^ n) ^ 2 :=
      (sq_abs z.re).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩) 2)
    have him_sq : z.im ^ 2 ≤ ((9 / 4 : ℝ) * (2 : ℝ) ^ n) ^ 2 :=
      (sq_abs z.im).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩) 2)
    have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← _root_.Complex.normSq_eq_norm_sq, _root_.Complex.normSq_apply]; ring
    nlinarith
  have hQ_disj : Pairwise (Function.onFun Disjoint Q) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    refine Set.disjoint_left.mpr fun z hzm hzn ↦ ?_
    simp only [Q, center, mem_axisSquare_iff, abs_le, _root_.Complex.sub_re] at hzm hzn
    have hpow : 2 * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n :=
      (pow_succ' 2 m).symm.trans_le (pow_le_pow_right₀ (by norm_num) hlt)
    have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    linarith [hzm.1.2, hzn.1.1]
  have hQ_lb : ∀ n : ℕ, ‖c‖ / 36 ≤ ∫ z in Q n, ‖c‖ / ‖z‖ ^ 2 := fun n ↦ by
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hpt : ∀ z ∈ Q n, ‖c‖ / (9 * ((2 : ℝ) ^ n) ^ 2) ≤ ‖c‖ / ‖z‖ ^ 2 := fun z hz ↦ by
      have hre_lo := (abs_le.mp (mem_axisSquare_iff.mp hz).1).1
      rw [_root_.Complex.sub_re] at hre_lo
      have hle : z.re ≤ ‖z‖ := (le_abs_self z.re).trans (_root_.Complex.abs_re_le_norm z)
      exact div_le_div_of_nonneg_left (norm_nonneg c) (by dsimp [center] at hre_lo; nlinarith)
        (hQ_norm n z hz)
    have hmono := setIntegral_mono_on
      (integrableOn_const (hs := ((volume_axisSquare _ _).trans_lt ENNReal.ofReal_lt_top).ne))
      hint.integrableOn (hQ_meas n) hpt
    rw [setIntegral_const, volume_real_axisSquare, max_eq_left (by positivity),
      smul_eq_mul] at hmono
    have heq : ((2 : ℝ) ^ n / 2) ^ 2 * (‖c‖ / (9 * ((2 : ℝ) ^ n) ^ 2)) = ‖c‖ / 36 := by
      field_simp [h2n_pos.ne']; ring
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (36 * M / ‖c‖)
  have hsum_le : ∑ n ∈ Finset.range N, ∫ z in Q n, ‖c‖ / ‖z‖ ^ 2 ≤ M := by
    rw [← integral_biUnion_finset (Finset.range N) (fun n _ ↦ hQ_meas n)
      (hQ_disj.set_pairwise _) (fun _ _ ↦ hint.integrableOn)]
    exact (setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ by positivity)).trans hM
  have hsum_ge : (N : ℝ) * (‖c‖ / 36) ≤ ∑ n ∈ Finset.range N, ∫ z in Q n, ‖c‖ / ‖z‖ ^ 2 := by
    simpa using Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) ↦ hQ_lb n
  have h1 : 36 * M < (N : ℝ) * ‖c‖ := (div_lt_iff₀ (norm_pos_iff.mpr hc)).mp hN
  linarith

/-- Singular-integral criterion for uniform TWB integrability: if `μ : ℂ → ℂ` is a.e. strongly
measurable and `w ↦ ‖μ w‖ / (‖w - t‖ * |w.im|)` is integrable with integral bounded by `M`
uniformly in `t : ℝ`, then `μ` satisfies uniform TWB real-axis integrability. -/
theorem satisfiesUniformTWB_of_singular_integral {μ : ℂ → ℂ}
    (hμ : AEStronglyMeasurable μ volume) {M : ℝ}
    (hbound : ∀ t : ℝ,
      Integrable (fun w : ℂ ↦ ‖μ w‖ / (‖w - t‖ * |w.im|)) volume ∧
        ∫ w : ℂ, ‖μ w‖ / (‖w - t‖ * |w.im|) ≤ M) :
    SatisfiesUniformTWB μ := by
  have hM : 0 ≤ M := (integral_nonneg fun _ ↦ by positivity).trans (hbound 0).2
  refine ⟨M + 1, by linarith, fun t ↦ ?_⟩
  obtain ⟨hint_w, _⟩ := hbound t
  let g : ℂ → ℝ := fun w ↦ ‖μ w‖ / (‖w - t‖ * |w.im|)
  have hpres : MeasurePreserving (fun z : ℂ ↦ z + (t : ℂ)) volume volume :=
    measurePreserving_add_right volume (t : ℂ)
  have hmeas_emb : MeasurableEmbedding (fun z : ℂ ↦ z + (t : ℂ)) :=
    (Homeomorph.addRight (t : ℂ)).measurableEmbedding
  have hint_shift : Integrable (fun z : ℂ ↦ ‖μ (z + t)‖ / (‖z‖ * |z.im|)) volume :=
    ((hpres.integrable_comp_emb hmeas_emb).mpr hint_w).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have hae_im_ne : ∀ᵐ z : ℂ ∂volume, z.im ≠ 0 := by
    rw [ae_iff]
    have hpre : _root_.Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ ({0} : Set ℝ)) =
        {z : ℂ | ¬ z.im ≠ 0} := by
      ext z; simp [_root_.Complex.measurableEquivRealProd_apply]
    rw [← hpre, _root_.Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hae_le : ∀ᵐ z : ℂ ∂volume,
      ‖μ (z + t)‖ / ‖z‖ ^ 2 ≤ ‖μ (z + t)‖ / (‖z‖ * |z.im|) := by
    filter_upwards [hae_im_ne] with z hz
    have him_pos : 0 < |z.im| := abs_pos.mpr hz
    have hz_pos : 0 < ‖z‖ := him_pos.trans_le (_root_.Complex.abs_im_le_norm z)
    exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hz_pos him_pos)
      (by rw [sq]; exact mul_le_mul_of_nonneg_left (_root_.Complex.abs_im_le_norm z) hz_pos.le)
  have hint_twb : Integrable (fun z : ℂ ↦ ‖μ (z + t)‖ / ‖z‖ ^ 2) volume :=
    hint_shift.mono' ((hμ.comp_measurePreserving hpres).norm.div₀
      (continuous_norm.pow 2).aestronglyMeasurable)
      (hae_le.mono fun z hz ↦ by rwa [Real.norm_of_nonneg (by positivity)])
  refine ⟨hint_twb, ?_⟩
  calc ∫ z : ℂ, ‖μ (z + t)‖ / ‖z‖ ^ 2
      ≤ ∫ z : ℂ, ‖μ (z + t)‖ / (‖z‖ * |z.im|) := integral_mono_ae hint_twb hint_shift hae_le
    _ = ∫ z : ℂ, g (z + t) :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [g]; simp)
    _ = ∫ w : ℂ, g w := hpres.integral_comp hmeas_emb g
    _ ≤ M + 1 := by linarith [(hbound t).2]

/-- Uniform real-axis singular-integral TWB integrability: there exists `M > 0` such that for
every `t : ℝ`, `w ↦ ‖μ w‖ / (‖w - t‖ * |w.im|)` is planar Lebesgue integrable with integral at
most `M`. -/
@[expose] def SatisfiesUniformSingularTWB (μ : ℂ → ℂ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ,
    Integrable (fun w : ℂ ↦ ‖μ w‖ / (‖w - t‖ * |w.im|)) volume ∧
      ∫ w : ℂ, ‖μ w‖ / (‖w - t‖ * |w.im|) ≤ M

/-- Characterization of `PaperLib.Complex.SatisfiesUniformSingularTWB`. -/
@[grind =]
lemma satisfiesUniformSingularTWB_iff {μ : ℂ → ℂ} :
    SatisfiesUniformSingularTWB μ ↔ ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ,
      Integrable (fun w : ℂ ↦ ‖μ w‖ / (‖w - t‖ * |w.im|)) volume ∧
        ∫ w : ℂ, ‖μ w‖ / (‖w - t‖ * |w.im|) ≤ M :=
  Iff.rfl

/-- Positive baseline witness: `μ = 0` satisfies uniform singular-integral TWB integrability. -/
theorem satisfiesUniformSingularTWB_zero : SatisfiesUniformSingularTWB 0 := by
  refine ⟨1, zero_lt_one, fun _ ↦ ?_⟩
  simp only [Pi.zero_apply, norm_zero, zero_div]
  exact ⟨integrable_zero _ _ _, by simp⟩

/-- Uniform singular-integral TWB integrability implies `SatisfiesUniformTWB` for any a.e.
strongly measurable `μ : ℂ → ℂ`. -/
theorem SatisfiesUniformSingularTWB.satisfiesUniformTWB {μ : ℂ → ℂ}
    (hμ : AEStronglyMeasurable μ volume) (h : SatisfiesUniformSingularTWB μ) :
    SatisfiesUniformTWB μ :=
  let ⟨_, _, hbound⟩ := h
  satisfiesUniformTWB_of_singular_integral hμ hbound

/-- Positive nontrivial witness: for every `c : ℂ`, the off-axis square indicator
`c • 1_{axisSquare (2 * I) 1}` satisfies uniform singular-integral TWB integrability. -/
theorem satisfiesUniformSingularTWB_indicator_axisSquare (c : ℂ) :
    SatisfiesUniformSingularTWB
      ((axisSquare (2 * _root_.Complex.I) 1).indicator fun _ ↦ c) := by
  refine ⟨‖c‖ + 1, by positivity, fun t ↦ ?_⟩
  let S : Set ℂ := axisSquare (2 * _root_.Complex.I) 1
  have hS_meas : MeasurableSet S := measurableSet_axisSquare (2 * _root_.Complex.I) 1
  have hS_vol : volume S = 1 := by simp [S]
  have hdom : Integrable (S.indicator fun _ : ℂ ↦ ‖c‖) volume :=
    (integrableOn_const (hs := (hS_vol.trans_lt ENNReal.one_lt_top).ne)).integrable_indicator
      hS_meas
  have haesm : AEStronglyMeasurable
      (fun w : ℂ ↦ ‖S.indicator (fun _ ↦ c) w‖ / (‖w - t‖ * |w.im|)) volume :=
    ((continuous_norm.measurable.comp (measurable_const.indicator hS_meas)).div
      (((continuous_id.sub continuous_const).norm.mul
        (continuous_abs.comp _root_.Complex.continuous_im)).measurable)).aestronglyMeasurable
  have hbound : ∀ w : ℂ, ‖‖S.indicator (fun _ ↦ c) w‖ / (‖w - t‖ * |w.im|)‖ ≤
      S.indicator (fun _ ↦ ‖c‖) w := fun w ↦ by
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (by positivity))]
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
      have him_lo := (abs_le.mp (mem_axisSquare_iff.mp hw).2).1
      have him_c : (2 * _root_.Complex.I : ℂ).im = 2 := by simp
      rw [_root_.Complex.sub_im, him_c] at him_lo
      have habs : (1 : ℝ) ≤ |w.im| := by rw [abs_of_nonneg (by linarith)]; linarith
      have hnorm_ge : |w.im| ≤ ‖w - (t : ℂ)‖ := by
        simpa using _root_.Complex.abs_im_le_norm (w - (t : ℂ))
      exact div_le_self (norm_nonneg c) (by nlinarith)
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, norm_zero, zero_div]
  have hint : Integrable
      (fun w : ℂ ↦ ‖S.indicator (fun _ ↦ c) w‖ / (‖w - t‖ * |w.im|)) volume :=
    hdom.mono' haesm (Eventually.of_forall hbound)
  refine ⟨hint, ?_⟩
  have hint_le : ∫ w : ℂ, ‖S.indicator (fun _ ↦ c) w‖ / (‖w - t‖ * |w.im|) ≤
      ∫ w : ℂ, S.indicator (fun _ ↦ ‖c‖) w :=
    integral_mono_ae hint hdom (Eventually.of_forall fun w ↦ by
      have hb := hbound w
      rwa [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (by positivity))] at hb)
  rw [integral_indicator hS_meas, setIntegral_const, Measure.real_def, hS_vol,
    ENNReal.toReal_one, one_smul] at hint_le
  linarith

/-- Positive nontrivial witness: for every `c : ℂ`, the off-axis square indicator
`c • 1_{axisSquare (2 * I) 1}` satisfies uniform TWB real-axis integrability. -/
theorem satisfiesUniformTWB_indicator_axisSquare (c : ℂ) :
    SatisfiesUniformTWB ((axisSquare (2 * _root_.Complex.I) 1).indicator fun _ ↦ c) :=
  (satisfiesUniformSingularTWB_indicator_axisSquare c).satisfiesUniformTWB
    (aestronglyMeasurable_const.indicator (measurableSet_axisSquare (2 * _root_.Complex.I) 1))

/-- Negative non-tautology witness: no nonzero constant function `z ↦ c` (`c ≠ 0`) on `ℂ`
satisfies uniform singular-integral TWB integrability. -/
theorem not_satisfiesUniformSingularTWB_const_of_ne_zero {c : ℂ} (hc : c ≠ 0) :
    ¬ SatisfiesUniformSingularTWB (fun _ : ℂ ↦ c) := fun h ↦
  not_satisfiesUniformTWB_const_of_ne_zero hc (h.satisfiesUniformTWB aestronglyMeasurable_const)

/-- Horizontal-slice `L²` norm `σ_μ(y) := (∫_{ℝ} ‖μ (x + i y)‖ ^ 2 dx)^{1/2}` of a planar
function `μ : ℂ → ℂ` at height `y : ℝ`. -/
@[expose] noncomputable def sliceL2Norm (μ : ℂ → ℂ) (y : ℝ) : ℝ :=
  Real.sqrt (∫ x : ℝ, ‖μ ((x : ℂ) + (y : ℂ) * _root_.Complex.I)‖ ^ 2)

/-- Evaluation formula for `PaperLib.Complex.sliceL2Norm`. -/
@[grind =]
lemma sliceL2Norm_apply (μ : ℂ → ℂ) (y : ℝ) :
    sliceL2Norm μ y =
      Real.sqrt (∫ x : ℝ, ‖μ ((x : ℂ) + (y : ℂ) * _root_.Complex.I)‖ ^ 2) :=
  rfl

/-- Horizontal-slice `L²` norm of the zero function vanishes identically. -/
@[simp]
lemma sliceL2Norm_zero (y : ℝ) : sliceL2Norm 0 y = 0 := by simp [sliceL2Norm_apply]

/-- Nonnegativity of the horizontal-slice `L²` norm. -/
lemma sliceL2Norm_nonneg (μ : ℂ → ℂ) (y : ℝ) : 0 ≤ sliceL2Norm μ y := Real.sqrt_nonneg _

private lemma poisson_slice_integrable_and_integral (t : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Integrable
        (fun x : ℝ ↦ (‖((x : ℂ) + (y : ℂ) * _root_.Complex.I) - (t : ℂ)‖ ^ 2)⁻¹) volume ∧
      ∫ x : ℝ, (‖((x : ℂ) + (y : ℂ) * _root_.Complex.I) - (t : ℂ)‖ ^ 2)⁻¹ =
        Real.pi / |y| := by
  have hrewrite : ∀ x : ℝ,
      (‖((x : ℂ) + (y : ℂ) * _root_.Complex.I) - (t : ℂ)‖ ^ 2)⁻¹ =
        (y ^ 2)⁻¹ * (1 + (y⁻¹ * (x - t)) ^ 2)⁻¹ := fun x ↦ by
    have hnorm :
        ‖((x : ℂ) + (y : ℂ) * _root_.Complex.I) - (t : ℂ)‖ ^ 2 = (x - t) ^ 2 + y ^ 2 := by
      rw [← _root_.Complex.normSq_eq_norm_sq, _root_.Complex.normSq_apply]; simp [sq]
    rw [hnorm, ← mul_inv]; congr 1; field_simp [hy]; ring
  simp_rw [hrewrite]
  refine ⟨((integrable_inv_one_add_mul_sq (inv_ne_zero hy)).comp_sub_right t).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ ↦ (1 + (y⁻¹ * u) ^ 2)⁻¹) t,
    integral_univ_inv_one_add_mul_sq y⁻¹, abs_inv, div_inv_eq_mul, ← sq_abs y]
  field_simp [abs_ne_zero.mpr hy]

/-- Horizontal-slice `L²` criterion for uniform singular-integral TWB integrability: if
`μ : ℂ → ℂ` is a.e. strongly measurable with `x ↦ ‖μ (x + i y)‖ ^ 2 ∈ L¹(ℝ)` for a.e.
`y ≠ 0` and `∫ y : ℝ, sliceL2Norm μ y / |y| ^ (3 / 2 : ℝ) < ∞`, then `μ` satisfies
`SatisfiesUniformSingularTWB μ`. -/
theorem satisfiesUniformSingularTWB_of_sliceL2Norm {μ : ℂ → ℂ}
    (hμ : AEStronglyMeasurable μ volume)
    (h_slice_sq : ∀ᵐ y : ℝ ∂volume, y ≠ 0 →
      Integrable (fun x : ℝ ↦ ‖μ ((x : ℂ) + (y : ℂ) * _root_.Complex.I)‖ ^ 2) volume)
    (h_sigma_int : Integrable (fun y : ℝ ↦ sliceL2Norm μ y / |y| ^ (3 / 2 : ℝ)) volume) :
    SatisfiesUniformSingularTWB μ := by
  have hM0 : 0 ≤ Real.sqrt Real.pi * ∫ y : ℝ, sliceL2Norm μ y / |y| ^ (3 / 2 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _)
      (integral_nonneg fun _ ↦ div_nonneg (sliceL2Norm_nonneg _ _) (by positivity))
  refine ⟨Real.sqrt Real.pi * (∫ y : ℝ, sliceL2Norm μ y / |y| ^ (3 / 2 : ℝ)) + 1,
    by linarith, fun t ↦ ?_⟩
  let e : ℂ ≃ᵐ ℝ × ℝ := _root_.Complex.measurableEquivRealProd
  have he_symm : ∀ p : ℝ × ℝ, e.symm p = (p.1 : ℂ) + (p.2 : ℂ) * _root_.Complex.I :=
    fun p ↦ by apply _root_.Complex.ext <;> simp [e]
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact _root_.Complex.volume_preserving_equiv_real_prod.symm
  let g : ℂ → ℝ := fun w ↦ ‖μ w‖ / (‖w - (t : ℂ)‖ * |w.im|)
  let F : ℝ × ℝ → ℝ := fun p ↦
    ‖μ ((p.1 : ℂ) + (p.2 : ℂ) * _root_.Complex.I)‖ /
      (‖((p.1 : ℂ) + (p.2 : ℂ) * _root_.Complex.I) - (t : ℂ)‖ * |p.2|)
  have hcomp : g ∘ e.symm = F := by funext p; simp [g, F, he_symm p]
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    rw [← hcomp]
    exact (hμ.norm.div₀ (((continuous_id.sub continuous_const).norm.mul
      (continuous_abs.comp _root_.Complex.continuous_im)).aestronglyMeasurable)
      ).comp_measurePreserving hmp
  have hslice_ae : ∀ᵐ y : ℝ ∂volume,
      Integrable (fun x : ℝ ↦ F (x, y)) volume ∧
        ∫ x : ℝ, F (x, y) ≤ Real.sqrt Real.pi * (sliceL2Norm μ y / |y| ^ (3 / 2 : ℝ)) := by
    filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ y : ℝ ∂volume, y ≠ 0), h_slice_sq,
      hF_meas.prod_swap.prodMk_left] with y hy hsq hmeas_y
    have hsq_y := hsq hy
    obtain ⟨hpois_int, hpois_val⟩ := poisson_slice_integrable_and_integral t hy
    let f : ℝ → ℝ := fun x ↦ ‖μ ((x : ℂ) + (y : ℂ) * _root_.Complex.I)‖
    let k : ℝ → ℝ := fun x ↦ ‖((x : ℂ) + (y : ℂ) * _root_.Complex.I) - (t : ℂ)‖⁻¹
    have hk_sq : ∀ x : ℝ,
        k x ^ 2 = (‖((x : ℂ) + (y : ℂ) * _root_.Complex.I) - (t : ℂ)‖ ^ 2)⁻¹ :=
      fun _ ↦ inv_pow _ 2
    have hF_eq : (fun x : ℝ ↦ F (x, y)) = fun x : ℝ ↦ |y|⁻¹ * (f x * k x) := by
      ext x; simp [F, f, k, div_eq_mul_inv]; ring
    have hf_int_k : Integrable (fun x : ℝ ↦ f x * k x) volume := by
      have h1 : (fun x : ℝ ↦ f x * k x) = fun x : ℝ ↦ |y| * F (x, y) := by
        ext x; rw [congrFun hF_eq x, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hy), one_mul]
      refine ((hsq_y.const_mul (1 / 2 : ℝ)).add (hpois_int.const_mul (1 / 2 : ℝ))).mono'
        (h1 ▸ hmeas_y.const_mul |y|) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← hk_sq x]
      nlinarith [sq_nonneg (f x - k x)]
    refine ⟨hF_eq ▸ hf_int_k.const_mul |y|⁻¹, ?_⟩
    set A : ℝ := sliceL2Norm μ y
    set B : ℝ := Real.sqrt (Real.pi / |y|)
    have hB_pos : 0 < B := Real.sqrt_pos.mpr (div_pos Real.pi_pos (abs_pos.mpr hy))
    have hA_sq : A ^ 2 = ∫ x : ℝ, f x ^ 2 := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    have hB_sq : B ^ 2 = ∫ x : ℝ, k x ^ 2 := by
      simp_rw [hk_sq]; rw [hpois_val, Real.sq_sqrt (div_nonneg Real.pi_pos.le (abs_nonneg y))]
    have hcs : ∫ x : ℝ, f x * k x ≤ A * B := by
      have hA_nn : 0 ≤ A := sliceL2Norm_nonneg μ y
      rcases hA_nn.eq_or_lt with hA0 | hA_pos
      · have hae0 : (fun x : ℝ ↦ f x ^ 2) =ᵐ[volume] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_y).mp
            (by rw [← hA_sq, ← hA0, zero_pow two_ne_zero])
        have hae_fk : (fun x : ℝ ↦ f x * k x) =ᵐ[volume] 0 :=
          hae0.mono fun x hx ↦ by simp [sq_eq_zero_iff.mp hx]
        rw [integral_congr_ae hae_fk, Pi.zero_def, integral_zero, ← hA0, zero_mul]
      · have hk2 : Integrable (fun x : ℝ ↦ k x ^ 2) volume :=
          hpois_int.congr (Eventually.of_forall fun x ↦ (hk_sq x).symm)
        have hpt : ∀ x : ℝ, f x * k x ≤ (B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * k x ^ 2 :=
          fun x ↦ le_of_mul_le_mul_left (by
            have hrhs : 2 * A * B * ((B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * k x ^ 2) =
                B ^ 2 * f x ^ 2 + A ^ 2 * k x ^ 2 := by
              field_simp [hA_pos.ne', hB_pos.ne']
            rw [hrhs]; nlinarith [sq_nonneg (B * f x - A * k x)]) (by positivity : 0 < 2 * A * B)
        calc ∫ x : ℝ, f x * k x
            ≤ ∫ x : ℝ, ((B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * k x ^ 2) :=
              integral_mono hf_int_k ((hsq_y.const_mul _).add (hk2.const_mul _)) hpt
          _ = (B / (2 * A)) * A ^ 2 + (A / (2 * B)) * B ^ 2 := by
              rw [integral_add (hsq_y.const_mul _) (hk2.const_mul _),
                integral_const_mul, integral_const_mul, ← hA_sq, ← hB_sq]
          _ = A * B := by field_simp [hA_pos.ne', hB_pos.ne']; ring
    rw [hF_eq, integral_const_mul]
    have hy_pos : 0 < |y| := abs_pos.mpr hy
    have hrpow : |y| * Real.sqrt |y| = |y| ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 1; rw [← Real.rpow_one |y|]
      rw [← Real.rpow_add hy_pos]; norm_num
    have hB_eq : |y|⁻¹ * (A * B) = Real.sqrt Real.pi * (A / |y| ^ (3 / 2 : ℝ)) := by
      rw [show B = Real.sqrt Real.pi / Real.sqrt |y| from Real.sqrt_div Real.pi_pos.le |y|,
        ← hrpow]
      field_simp [hy_pos.ne', (Real.sqrt_pos.mpr hy_pos).ne']
    exact (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hy_pos.le)).trans_eq hB_eq
  have houter_int : Integrable (fun y : ℝ ↦ ∫ x : ℝ, ‖F (x, y)‖) volume := by
    refine (h_sigma_int.const_mul (Real.sqrt Real.pi)).mono'
      hF_meas.prod_swap.norm.integral_prod_right' ?_
    filter_upwards [hslice_ae] with y hy
    have hF_nn : ∀ x : ℝ, 0 ≤ F (x, y) := fun x ↦ by positivity
    rw [integral_congr_ae (Eventually.of_forall fun x ↦ Real.norm_of_nonneg (hF_nn x)),
      Real.norm_of_nonneg (integral_nonneg hF_nn)]
    exact hy.2
  have hF_int : Integrable F (volume.prod volume) :=
    (integrable_prod_iff' hF_meas).mpr ⟨hslice_ae.mono fun _ h ↦ h.1, houter_int⟩
  refine ⟨(hmp.integrable_comp_emb e.symm.measurableEmbedding).mp (hcomp.symm ▸ hF_int), ?_⟩
  have heq : ∫ w : ℂ, g w = ∫ p : ℝ × ℝ, F p ∂(volume.prod volume) := by
    rw [← hmp.integral_comp e.symm.measurableEmbedding g]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ congrFun hcomp p)
  have hle : ∫ w : ℂ, g w ≤
      Real.sqrt Real.pi * ∫ y : ℝ, sliceL2Norm μ y / |y| ^ (3 / 2 : ℝ) := by
    rw [heq, integral_prod_symm F hF_int, ← integral_const_mul]
    exact integral_mono_ae hF_int.integral_prod_right
      (h_sigma_int.const_mul (Real.sqrt Real.pi)) (hslice_ae.mono fun _ h ↦ h.2)
  linarith

/-- Horizontal-slice `L²` criterion for uniform TWB integrability: if `μ : ℂ → ℂ` is a.e.
strongly measurable with `x ↦ ‖μ (x + i y)‖ ^ 2 ∈ L¹(ℝ)` for a.e. `y ≠ 0` and
`∫ y : ℝ, sliceL2Norm μ y / |y| ^ (3 / 2 : ℝ) < ∞`, then `μ` satisfies uniform TWB real-axis
integrability. -/
theorem satisfiesUniformTWB_of_sliceL2Norm {μ : ℂ → ℂ}
    (hμ : AEStronglyMeasurable μ volume)
    (h_slice_sq : ∀ᵐ y : ℝ ∂volume, y ≠ 0 →
      Integrable (fun x : ℝ ↦ ‖μ ((x : ℂ) + (y : ℂ) * _root_.Complex.I)‖ ^ 2) volume)
    (h_sigma_int : Integrable (fun y : ℝ ↦ sliceL2Norm μ y / |y| ^ (3 / 2 : ℝ)) volume) :
    SatisfiesUniformTWB μ :=
  (satisfiesUniformSingularTWB_of_sliceL2Norm hμ h_slice_sq h_sigma_int).satisfiesUniformTWB hμ

/-- Vanishing uniform Teichmüller–Wittich–Belinskii (TWB) real-axis integrability: `μ` satisfies
`SatisfiesUniformTWB μ` and the small-ball TWB integrals around real points tend to `0` uniformly
in `t : ℝ` as `r → 0⁺`. -/
@[expose] def SatisfiesVanishingUniformTWB (μ : ℂ → ℂ) : Prop :=
  SatisfiesUniformTWB μ ∧
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ,
      ∫ z in Metric.ball (0 : ℂ) r, ‖μ (z + (t : ℂ))‖ / ‖z‖ ^ 2 ≤ ε

/-- Characterization of `PaperLib.Complex.SatisfiesVanishingUniformTWB`. -/
@[grind =]
lemma satisfiesVanishingUniformTWB_iff {μ : ℂ → ℂ} :
    SatisfiesVanishingUniformTWB μ ↔
      SatisfiesUniformTWB μ ∧
        ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ,
          ∫ z in Metric.ball (0 : ℂ) r, ‖μ (z + (t : ℂ))‖ / ‖z‖ ^ 2 ≤ ε :=
  Iff.rfl

/-- Positive baseline witness: `μ = 0` satisfies vanishing uniform TWB real-axis integrability. -/
theorem satisfiesVanishingUniformTWB_zero : SatisfiesVanishingUniformTWB 0 := by
  refine ⟨satisfiesUniformTWB_zero, fun ε hε ↦ ⟨1, zero_lt_one, fun _ ↦ ?_⟩⟩
  simp [hε.le]

end PaperLib.Complex
