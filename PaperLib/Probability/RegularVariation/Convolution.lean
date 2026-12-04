module

public import PaperLib.Probability.RegularVariation.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Group.Convolution.Tail
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Feller's Convolution Lemma, Additive Closure, and Tail-Balance Obstructions

This module develops Feller's convolution lemma for regularly varying probability laws on
$\mathbb{R}$ and real-valued random variables (both in the independent same-index regime and in
the unbalanced tail-dominance regime without independence), additive closure under heavier-tail
dominance and independent positive summation, and sharp obstructions showing necessity of the
independence and tail-dominance hypotheses.

## Main declarations

- `MeasureTheory.Measure.HasRegularlyVaryingTail.tendsto_conv_Ioi_div_add`: Feller's convolution
  lemma for two independent regularly varying probability measures of common index $\alpha > 0$
  with $p_{+,1} > 0$ and either $p_{+,2} > 0$ or $T_\nu = O(T_\mu)$.
- `MeasureTheory.Measure.HasRegularlyVaryingTail.conv_of_measure_Iic_zero`: additive closure of
  positive laws in $\mathrm{RV}(\alpha; 1, 0)$ under convolution.
- `MeasureTheory.Measure.exists_hasRegularlyVaryingTail_not_tendsto_conv_Ioi_div_add`: sharp
  counterexample to Feller's convolution lemma when $p_{+,2} = 0$ and two-sided $O$-dominance
  fails.
- `ProbabilityTheory.HasRegularlyVaryingTail.tendsto_measureReal_add_div_of_tendsto_abs_div`:
  Feller's convolution lemma in the unbalanced regime $T_Y = o(T_X)$ without independence.
- `ProbabilityTheory.IndepFun.tendsto_measureReal_add_div`: random-variable lift of Feller's
  convolution lemma for independent same-index summands.
- `ProbabilityTheory.HasRegularlyVaryingTail.tendsto_abs_div_nhds_zero_of_lt`,
  `ProbabilityTheory.HasRegularlyVaryingTail.add_of_tendsto_abs_div`,
  `ProbabilityTheory.HasRegularlyVaryingTail.add_of_lt`: two-sided tail dominance for
  $\alpha < \beta$ via Karamata--Potter polynomial decay and additive closure without independence.
- `ProbabilityTheory.IndepFun.hasRegularlyVaryingTail_add`: additive closure for independent
  a.s. positive regularly varying random variables of the same index.
- `ProbabilityTheory.exists_hasRegularlyVaryingTail_add_not_hasRegularlyVaryingTail`,
  `ProbabilityTheory.exists_indepFun_hasRegularlyVaryingTail_not_tendsto_add_div`: dependent
  cancellation obstruction ($Y = -X$) and independent random-variable Feller obstruction.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics ENNReal

/-! ### 1. Shared Squeeze and Measure Helpers -/

private lemma tendsto_one_of_squeeze_rpow {α : ℝ} {q : ℝ → ℝ}
    (hlo : ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ L : ℝ → ℝ,
      Tendsto L atTop (𝓝 ((1 + δ) ^ (-α))) ∧ ∀ᶠ x in atTop, L x ≤ q x)
    (hhi : ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ U : ℝ → ℝ,
      Tendsto U atTop (𝓝 ((1 - δ) ^ (-α))) ∧ ∀ᶠ x in atTop, q x ≤ U x) :
    Tendsto q atTop (𝓝 1) := by
  have near (sgn : ℝ) : Tendsto (fun δ : ℝ ↦ (1 + sgn * δ) ^ (-α)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun δ : ℝ ↦ (1 + sgn * δ) ^ (-α)) 0 := by fun_prop (disch := norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 / 2 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨δ, hδ_pos, hδ_half, haδ⟩ :=
      (hpos.and (hsmall.and ((near 1).eventually (eventually_gt_nhds ha)))).exists
    rw [one_mul] at haδ
    obtain ⟨L, hL_lim, hL_le⟩ := hlo δ ⟨hδ_pos, hδ_half⟩
    filter_upwards [hL_lim.eventually (eventually_gt_nhds haδ), hL_le] with x hx hxq
    exact hx.trans_le hxq
  · obtain ⟨δ, hδ_pos, hδ_half, hδa⟩ :=
      (hpos.and (hsmall.and ((near (-1)).eventually (eventually_lt_nhds ha)))).exists
    rw [neg_one_mul, ← sub_eq_add_neg] at hδa
    obtain ⟨U, hU_lim, hU_ge⟩ := hhi δ ⟨hδ_pos, hδ_half⟩
    filter_upwards [hU_lim.eventually (eventually_lt_nhds hδa), hU_ge] with x hx hqx
    exact hqx.trans_lt hx

private lemma tendsto_div_one_of_squeeze {α : ℝ} {f err : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ {c : ℝ}, 0 < c → Tendsto (fun x ↦ f c x / f 1 x) atTop (𝓝 (c ^ (-α))))
    (herr : ∀ {c : ℝ}, 0 < c → Tendsto (fun x ↦ err c x / f 1 x) atTop (𝓝 0))
    (hf_pos : ∀ᶠ x in atTop, 0 < f 1 x)
    (hlo : ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ᶠ x in atTop, f (1 + δ) x - err δ x ≤ g x)
    (hhi : ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ᶠ x in atTop, g x ≤ f (1 - δ) x + err δ x) :
    Tendsto (fun x : ℝ ↦ g x / f 1 x) atTop (𝓝 1) := by
  refine tendsto_one_of_squeeze_rpow (α := α) (fun δ hδ ↦ ?_) (fun δ hδ ↦ ?_)
  · refine ⟨fun x ↦ f (1 + δ) x / f 1 x - err δ x / f 1 x,
      by simpa only [sub_zero] using (hf (by linarith [hδ.1])).sub (herr hδ.1), ?_⟩
    filter_upwards [hf_pos, hlo δ hδ] with x hfx hle
    rw [← sub_div]; exact div_le_div_of_nonneg_right hle hfx.le
  · refine ⟨fun x ↦ f (1 - δ) x / f 1 x + err δ x / f 1 x,
      by simpa only [add_zero] using (hf (by linarith [hδ.2])).add (herr hδ.1), ?_⟩
    filter_upwards [hf_pos, hhi δ hδ] with x hfx hle
    rw [← add_div]; exact div_le_div_of_nonneg_right hle hfx.le

private lemma tendsto_div_add_one_of_tendsto_zero {f g h : ℝ → ℝ}
    (hf_pos : ∀ᶠ x in atTop, 0 < f x) (hg_nn : ∀ᶠ x in atTop, 0 ≤ g x)
    (hgf : Tendsto (fun x : ℝ ↦ g x / f x) atTop (𝓝 0))
    (hhf : Tendsto (fun x : ℝ ↦ h x / f x) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ h x / (f x + g x)) atTop (𝓝 1) := by
  have hden : Tendsto (fun x : ℝ ↦ 1 + g x / f x) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hgf
  rw [add_zero] at hden
  simpa only [div_one] using (hhf.div hden one_ne_zero).congr' <| by
    filter_upwards [hf_pos, hg_nn] with x hfx hgx
    have hsum : f x + g x ≠ 0 := (add_pos_of_pos_of_nonneg hfx hgx).ne'
    dsimp only [Pi.div_apply]; field_simp [hfx.ne', hsum]

private lemma measureReal_setOf_le_add_of_imp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q r : Ω → Prop} (himp : ∀ ω, p ω → q ω ∨ r ω) :
    P.real {ω | p ω} ≤ P.real {ω | q ω} + P.real {ω | r ω} :=
  (measureReal_mono (μ := P) (s₁ := {ω | p ω}) (s₂ := {ω | q ω} ∪ {ω | r ω})
    fun ω hω ↦ himp ω hω).trans (measureReal_union_le _ _)

private lemma tendsto_abs_div_comp {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    {α pPos pNeg : ℝ} (hX : HasRegularlyVaryingTail X P α pPos pNeg)
    (hdom : Tendsto (fun x : ℝ ↦ P.real {ω : Ω | x < |Y ω|} / P.real {ω : Ω | x < |X ω|})
      atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ P.real {ω : Ω | c * x < |Y ω|} / P.real {ω : Ω | x < |X ω|})
      atTop (𝓝 0) := by
  have hlim := (hdom.comp (tendsto_id.const_mul_atTop hc)).mul
    (hX.isRegularlyVarying_abs.tendsto_div hc)
  rw [zero_mul] at hlim
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
  dsimp only [Function.comp_apply, id_eq]
  rw [div_mul_div_cancel₀ (hX.abs_tail_pos (c * x)).ne']

namespace MeasureTheory.Measure

/-! ### 2. Feller's Convolution Lemma and Additive Closure on `Measure ℝ` -/

private lemma measureReal_Ioi_pos_of_hp {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) (hp : 0 < pPos) (x : ℝ) :
    0 < μ.real (Set.Ioi x) := by
  have hprob := h.isProbabilityMeasure
  obtain ⟨u, hu_gt, hu_pos⟩ :=
    ((eventually_gt_atTop x).and (h.isRegularlyVarying_Ioi hp).eventually_pos).exists
  exact hu_pos.trans_le (measureReal_mono (Set.Ioi_subset_Ioi hu_gt.le))

private lemma tendsto_conv_Ioi_div_add_of_pos {μ ν : Measure ℝ} {α pPos₁ pNeg₁ pPos₂ pNeg₂ : ℝ}
    (hμ : μ.HasRegularlyVaryingTail α pPos₁ pNeg₁) (hp₁ : 0 < pPos₁)
    (hν : ν.HasRegularlyVaryingTail α pPos₂ pNeg₂) (hp₂ : 0 < pPos₂) :
    Tendsto (fun x : ℝ ↦ (μ ∗ ν).real (Set.Ioi x) / (μ.real (Set.Ioi x) + ν.real (Set.Ioi x)))
      atTop (𝓝 1) := by
  have hμ_prob := hμ.isProbabilityMeasure; have hν_prob := hν.isProbabilityMeasure
  have hrv_μ := hμ.isRegularlyVarying_Ioi hp₁
  have hrv_sum := hrv_μ.add (hν.isRegularlyVarying_Ioi hp₂)
  have hden_pos (x : ℝ) : 0 < μ.real (Set.Ioi x) + ν.real (Set.Ioi x) :=
    add_pos (measureReal_Ioi_pos_of_hp hμ hp₁ x) (measureReal_Ioi_pos_of_hp hν hp₂ x)
  refine tendsto_one_of_squeeze_rpow (α := α) (fun δ hδ ↦ ?_) (fun δ hδ ↦ ?_)
  · refine ⟨fun x : ℝ ↦ min (μ.real (Set.Icc (-(δ * x)) (δ * x)))
        (ν.real (Set.Icc (-(δ * x)) (δ * x))) *
        ((μ.real (Set.Ioi ((1 + δ) * x)) + ν.real (Set.Ioi ((1 + δ) * x))) /
          (μ.real (Set.Ioi x) + ν.real (Set.Ioi x))),
      by simpa only [probReal_univ, min_self, one_mul] using
        ((μ.tendsto_measureReal_Icc_neg_mul_atTop hδ.1).min
          (ν.tendsto_measureReal_Icc_neg_mul_atTop hδ.1)).mul
          (hrv_sum.tendsto_div (by linarith [hδ.1])), ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    set m := min (μ.real (Set.Icc (-(δ * x)) (δ * x))) (ν.real (Set.Icc (-(δ * x)) (δ * x)))
    have hm_le : m * (μ.real (Set.Ioi ((1 + δ) * x)) + ν.real (Set.Ioi ((1 + δ) * x))) ≤
        (μ ∗ ν).real (Set.Ioi x) := by
      have h1 : m * μ.real (Set.Ioi ((1 + δ) * x)) ≤
          μ.real (Set.Ioi ((1 + δ) * x)) * ν.real (Set.Icc (-(δ * x)) (δ * x)) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) measureReal_nonneg
      have h2 : m * ν.real (Set.Ioi ((1 + δ) * x)) ≤
          μ.real (Set.Icc (-(δ * x)) (δ * x)) * ν.real (Set.Ioi ((1 + δ) * x)) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) measureReal_nonneg
      linarith [Measure.le_conv_real_Ioi μ ν (δ := δ) hx]
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hm_le (hden_pos x).le
  · refine ⟨fun x : ℝ ↦
        (μ.real (Set.Ioi ((1 - δ) * x)) + ν.real (Set.Ioi ((1 - δ) * x))) /
          (μ.real (Set.Ioi x) + ν.real (Set.Ioi x)) +
        (μ.real (Set.Ioi (δ * x)) / μ.real (Set.Ioi x)) * ν.real (Set.Ioi (δ * x)),
      by simpa only [mul_zero, add_zero, Function.comp_apply, id_eq] using
        (hrv_sum.tendsto_div (by linarith [hδ.2])).add ((hrv_μ.tendsto_div hδ.1).mul
          (hν.tendsto_Ioi_atTop.comp (tendsto_id.const_mul_atTop hδ.1))), ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    have hle := Measure.conv_real_Ioi_le μ ν δ x
    rw [probReal_univ, probReal_univ, mul_one, one_mul] at hle
    have hcross : μ.real (Set.Ioi (δ * x)) * ν.real (Set.Ioi (δ * x)) /
        (μ.real (Set.Ioi x) + ν.real (Set.Ioi x)) ≤
        (μ.real (Set.Ioi (δ * x)) / μ.real (Set.Ioi x)) * ν.real (Set.Ioi (δ * x)) := by
      rw [← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left measureReal_nonneg
        (measureReal_Ioi_pos_of_hp hμ hp₁ x) (le_add_of_nonneg_right measureReal_nonneg))
        measureReal_nonneg
    calc (μ ∗ ν).real (Set.Ioi x) / (μ.real (Set.Ioi x) + ν.real (Set.Ioi x))
        ≤ (μ.real (Set.Ioi ((1 - δ) * x)) + ν.real (Set.Ioi ((1 - δ) * x)) +
            μ.real (Set.Ioi (δ * x)) * ν.real (Set.Ioi (δ * x))) /
            (μ.real (Set.Ioi x) + ν.real (Set.Ioi x)) :=
          div_le_div_of_nonneg_right hle (hden_pos x).le
      _ = (μ.real (Set.Ioi ((1 - δ) * x)) + ν.real (Set.Ioi ((1 - δ) * x))) /
            (μ.real (Set.Ioi x) + ν.real (Set.Ioi x)) +
          μ.real (Set.Ioi (δ * x)) * ν.real (Set.Ioi (δ * x)) /
            (μ.real (Set.Ioi x) + ν.real (Set.Ioi x)) := by rw [add_div]
      _ ≤ _ := add_le_add le_rfl hcross

private lemma tendsto_conv_Ioi_div_add_of_bigO {μ ν : Measure ℝ} {α pPos₁ pNeg₁ pNeg₂ : ℝ}
    (hμ : μ.HasRegularlyVaryingTail α pPos₁ pNeg₁) (hp₁ : 0 < pPos₁)
    (hν : ν.HasRegularlyVaryingTail α 0 pNeg₂)
    (hO : (fun x : ℝ ↦ ν.real {y : ℝ | x < |y|}) =O[atTop]
      (fun x : ℝ ↦ μ.real {y : ℝ | x < |y|})) :
    Tendsto (fun x : ℝ ↦ (μ ∗ ν).real (Set.Ioi x) / (μ.real (Set.Ioi x) + ν.real (Set.Ioi x)))
      atTop (𝓝 1) := by
  have hμ_prob := hμ.isProbabilityMeasure; have hν_prob := hν.isProbabilityMeasure
  have hrv_μ := hμ.isRegularlyVarying_Ioi hp₁
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  have hν_div_μ : Tendsto (fun x : ℝ ↦ ν.real (Set.Ioi x) / μ.real (Set.Ioi x)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun x : ℝ ↦
        (ν.real (Set.Ioi x) / ν.real {y : ℝ | x < |y|}) * C *
          (μ.real {y : ℝ | x < |y|} / μ.real (Set.Ioi x))) atTop (𝓝 (0 * C * pPos₁⁻¹)) :=
      (hν.tendsto_Ioi_div_abs.mul_const C).mul
        ((hμ.tendsto_Ioi_div_abs.inv₀ hp₁.ne').congr fun _ ↦ inv_div _ _)
    rw [zero_mul, zero_mul] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hC] with x _ hCx
    have hμ_abs := hμ.abs_tail_pos x; have hν_abs := hν.abs_tail_pos x
    have hμ_Ioi := measureReal_Ioi_pos_of_hp hμ hp₁ x
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg] at hCx
    rw [show ν.real (Set.Ioi x) / μ.real (Set.Ioi x) =
        (ν.real (Set.Ioi x) / ν.real {y : ℝ | x < |y|}) *
          (ν.real {y : ℝ | x < |y|} / μ.real {y : ℝ | x < |y|}) *
          (μ.real {y : ℝ | x < |y|} / μ.real (Set.Ioi x)) by
        field_simp [hν_abs.ne', hμ_abs.ne', hμ_Ioi.ne']]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((div_le_iff₀ hμ_abs).mpr hCx)
      (div_nonneg measureReal_nonneg hν_abs.le)) (div_nonneg hμ_abs.le hμ_Ioi.le)
  have hν_comp {c : ℝ} (hc : 0 < c) :
      Tendsto (fun x : ℝ ↦ ν.real (Set.Ioi (c * x)) / μ.real (Set.Ioi x)) atTop (𝓝 0) := by
    have hprod := (hν_div_μ.comp (tendsto_id.const_mul_atTop hc)).mul (hrv_μ.tendsto_div hc)
    rw [zero_mul] at hprod
    refine hprod.congr' (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply, id_eq]
    rw [div_mul_div_cancel₀ (measureReal_Ioi_pos_of_hp hμ hp₁ (c * x)).ne']
  have hconv_div_μ : Tendsto (fun x : ℝ ↦ (μ ∗ ν).real (Set.Ioi x) / μ.real (Set.Ioi x))
      atTop (𝓝 1) := by
    refine tendsto_one_of_squeeze_rpow (α := α) (fun δ hδ ↦ ?_) (fun δ hδ ↦ ?_)
    · refine ⟨fun x : ℝ ↦ (μ.real (Set.Ioi ((1 + δ) * x)) / μ.real (Set.Ioi x)) *
          ν.real (Set.Icc (-(δ * x)) (δ * x)),
        by simpa only [probReal_univ, mul_one] using
          (hrv_μ.tendsto_div (by linarith [hδ.1])).mul
            (ν.tendsto_measureReal_Icc_neg_mul_atTop hδ.1), ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hlo : μ.real (Set.Ioi ((1 + δ) * x)) * ν.real (Set.Icc (-(δ * x)) (δ * x)) ≤
          (μ ∗ ν).real (Set.Ioi x) :=
        le_trans (le_add_of_nonneg_right (mul_nonneg measureReal_nonneg measureReal_nonneg))
          (Measure.le_conv_real_Ioi μ ν (δ := δ) hx)
      rw [← mul_div_right_comm]
      exact div_le_div_of_nonneg_right hlo (measureReal_Ioi_pos_of_hp hμ hp₁ x).le
    · refine ⟨fun x : ℝ ↦ μ.real (Set.Ioi ((1 - δ) * x)) / μ.real (Set.Ioi x) +
          ν.real (Set.Ioi ((1 - δ) * x)) / μ.real (Set.Ioi x) +
          (μ.real (Set.Ioi (δ * x)) / μ.real (Set.Ioi x)) * ν.real (Set.Ioi (δ * x)),
        by simpa only [add_zero, mul_zero, Function.comp_apply, id_eq] using
          ((hrv_μ.tendsto_div (by linarith [hδ.2])).add (hν_comp (by linarith [hδ.2]))).add
            ((hrv_μ.tendsto_div hδ.1).mul
              (hν.tendsto_Ioi_atTop.comp (tendsto_id.const_mul_atTop hδ.1))), ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      have hle := Measure.conv_real_Ioi_le μ ν δ x
      rw [probReal_univ, probReal_univ, mul_one, one_mul] at hle
      simpa only [add_div, mul_div_right_comm] using
        div_le_div_of_nonneg_right hle (measureReal_Ioi_pos_of_hp hμ hp₁ x).le
  exact tendsto_div_add_one_of_tendsto_zero
    (Eventually.of_forall fun x ↦ measureReal_Ioi_pos_of_hp hμ hp₁ x)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hν_div_μ hconv_div_μ

/-- **Feller's Convolution Lemma (independent same-index regime)**: if $\mu \in \mathrm{RV}(\alpha;
p_{+,1}, p_{-,1})$ with $p_{+,1} > 0$, $\nu \in \mathrm{RV}(\alpha; p_{+,2}, p_{-,2})$, and
either $p_{+,2} > 0$ or $\nu(\{y : |y| > x\}) = O(\mu(\{y : |y| > x\}))$ as $x \to +\infty$,
then $(\mu * \nu)((x, \infty)) / (\mu((x, \infty)) + \nu((x, \infty))) \to 1$ as $x \to +\infty$.
-/
theorem HasRegularlyVaryingTail.tendsto_conv_Ioi_div_add
    {μ ν : Measure ℝ} {α pPos₁ pNeg₁ pPos₂ pNeg₂ : ℝ}
    (hμ : μ.HasRegularlyVaryingTail α pPos₁ pNeg₁) (hp₁ : 0 < pPos₁)
    (hν : ν.HasRegularlyVaryingTail α pPos₂ pNeg₂)
    (hdom : 0 < pPos₂ ∨
      (fun x : ℝ ↦ ν.real {y : ℝ | x < |y|}) =O[atTop] (fun x : ℝ ↦ μ.real {y : ℝ | x < |y|})) :
    Tendsto (fun x : ℝ ↦ (μ ∗ ν).real (Set.Ioi x) / (μ.real (Set.Ioi x) + ν.real (Set.Ioi x)))
      atTop (𝓝 1) := by
  rcases hdom with hp₂ | hO
  · exact tendsto_conv_Ioi_div_add_of_pos hμ hp₁ hν hp₂
  · rcases hν.pPos_nonneg.lt_or_eq with hp₂ | hp₂_eq
    · exact tendsto_conv_Ioi_div_add_of_pos hμ hp₁ hν hp₂
    · rw [← hp₂_eq] at hν; exact tendsto_conv_Ioi_div_add_of_bigO hμ hp₁ hν hO

/-- **Additive closure under convolution for positive regularly varying laws**: if $\mu, \nu \in
\mathrm{RV}(\alpha; 1, 0)$ satisfy $\mu((-\infty, 0]) = \nu((-\infty, 0]) = 0$, then
$\mu * \nu \in \mathrm{RV}(\alpha; 1, 0)$. -/
theorem HasRegularlyVaryingTail.conv_of_measure_Iic_zero {μ ν : Measure ℝ} {α : ℝ}
    (hμ : μ.HasRegularlyVaryingTail α 1 0) (hν : ν.HasRegularlyVaryingTail α 1 0)
    (hμ0 : μ (Set.Iic 0) = 0) (hν0 : ν (Set.Iic 0) = 0) :
    (μ ∗ ν).HasRegularlyVaryingTail α 1 0 := by
  have hμ_prob := hμ.isProbabilityMeasure; have hν_prob := hν.isProbabilityMeasure
  have hconv_prob : IsProbabilityMeasure (μ ∗ ν) := inferInstance
  have hconv0 : (μ ∗ ν) (Set.Iic 0) = 0 := by
    rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Iic]
    refine measure_mono_null (fun p hp ↦ ?_)
      (measure_union_null (s := Set.Iic (0 : ℝ) ×ˢ Set.univ) (t := Set.univ ×ˢ Set.Iic 0)
        (by rw [Measure.prod_prod, hμ0, zero_mul]) (by rw [Measure.prod_prod, hν0, mul_zero]))
    by_contra hmem
    simp only [Set.mem_union, Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, true_and,
      not_or, not_le] at hmem
    exact (add_pos hmem.1 hmem.2).not_ge hp
  have hrv_Ioi : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ (μ ∗ ν).real (Set.Ioi x)) (-α) :=
    ((hμ.isRegularlyVarying_Ioi zero_lt_one).add
      (hν.isRegularlyVarying_Ioi zero_lt_one)).of_isEquivalent
      ((Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun x ↦
        (add_pos (measureReal_Ioi_pos_of_hp hμ zero_lt_one x)
          (measureReal_Ioi_pos_of_hp hν zero_lt_one x)).ne')).mpr
        (hμ.tendsto_conv_Ioi_div_add zero_lt_one hν (Or.inl zero_lt_one)))
  have habs_eq {x : ℝ} (hx : 0 ≤ x) :
      (μ ∗ ν).real {y : ℝ | x < |y|} = (μ ∗ ν).real (Set.Ioi x) := by
    refine measureReal_congr ?_
    have hnull : (μ ∗ ν) (Set.Iio (-x)) = 0 :=
      measure_mono_null (Set.Iio_subset_Iic (by linarith)) hconv0
    have heq : {y : ℝ | x < |y|} = Set.Iio (-x) ∪ Set.Ioi x := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs, lt_neg]
      exact or_comm
    rw [heq]; exact union_ae_eq_right.mpr (measure_mono_null Set.sdiff_subset hnull)
  have hrv_abs : Asymptotics.IsRegularlyVarying
      (fun x : ℝ ↦ (μ ∗ ν).real {y : ℝ | x < |y|}) (-α) :=
    hrv_Ioi.congr ((eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ (habs_eq hx).symm)
  refine hasRegularlyVaryingTail_iff.mpr
    ⟨hconv_prob, hμ.alpha_pos, zero_le_one, le_rfl, add_zero 1, hrv_abs, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), hrv_Ioi.eventually_pos] with x hx hpos
    rw [habs_eq hx, div_self hpos.ne']
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    have hnull : (μ ∗ ν) (Set.Iio (-x)) = 0 :=
      measure_mono_null (Set.Iio_subset_Iic (by linarith)) hconv0
    simp [measureReal_def, hnull]

/-! ### 3. Independent Counterexample When Tail Balance Fails (`qPos = 0`) -/

private noncomputable def dyadicJumpSeq (k : ℕ) : ℝ := (2 : ℝ) ^ ((2 : ℕ) ^ k)

private lemma dyadicJumpSeq_succ (k : ℕ) : dyadicJumpSeq (k + 1) = (dyadicJumpSeq k) ^ 2 := by
  simp only [dyadicJumpSeq, pow_succ, pow_mul]

private lemma two_le_dyadicJumpSeq (k : ℕ) : 2 ≤ dyadicJumpSeq k := by
  simpa [dyadicJumpSeq] using pow_le_pow_right₀ one_le_two (Nat.one_le_pow k 2 zero_lt_two)

private lemma strictMono_dyadicJumpSeq : StrictMono dyadicJumpSeq :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have := two_le_dyadicJumpSeq k; rw [dyadicJumpSeq_succ]; nlinarith

private lemma tendsto_dyadicJumpSeq_atTop : Tendsto dyadicJumpSeq atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
    (tendsto_atTop_mono (fun k ↦ (Nat.lt_two_pow_self (n := k)).le) tendsto_id)

private noncomputable def dyadicAtomWeight (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (dyadicJumpSeq k) ^ (-2 : ℝ) * Real.log (dyadicJumpSeq k)

private lemma dyadicAtomWeight_pos (k : ℕ) : 0 < dyadicAtomWeight k :=
  mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos
      (lt_of_lt_of_le zero_lt_two (two_le_dyadicJumpSeq k)) _))
    (Real.log_pos (lt_of_lt_of_le one_lt_two (two_le_dyadicJumpSeq k)))

private lemma dyadicAtomWeight_le_inv_mul (k : ℕ) :
    dyadicAtomWeight k ≤ (1 / 2 : ℝ) * (dyadicJumpSeq k)⁻¹ := by
  have ha_pos : 0 < dyadicJumpSeq k := lt_of_lt_of_le zero_lt_two (two_le_dyadicJumpSeq k)
  calc dyadicAtomWeight k
      ≤ (1 / 2 : ℝ) * (dyadicJumpSeq k) ^ (-2 : ℝ) * dyadicJumpSeq k :=
        mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos ha_pos).trans
          (sub_le_self _ zero_le_one)) (mul_nonneg (by norm_num) (Real.rpow_nonneg ha_pos.le _))
    _ = (1 / 2 : ℝ) * (dyadicJumpSeq k)⁻¹ := by
        rw [mul_assoc, show (-2 : ℝ) = -(1 : ℝ) - 1 by norm_num, Real.rpow_sub ha_pos,
          Real.rpow_neg_one, Real.rpow_one, div_mul_cancel₀ _ ha_pos.ne']

private lemma dyadicAtomWeight_le_half_pow (k : ℕ) :
    dyadicAtomWeight k ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
  have hk : k + 1 ≤ (2 : ℕ) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have h1 : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow k 2 zero_lt_two
      rw [pow_succ']; linarith [ih, h1]
  calc dyadicAtomWeight k ≤ (1 / 2 : ℝ) * (dyadicJumpSeq k)⁻¹ := dyadicAtomWeight_le_inv_mul k
    _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two hk))
          (by norm_num)
    _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by rw [one_div, inv_pow]

private lemma summable_dyadicAtomWeight : Summable dyadicAtomWeight :=
  Summable.of_nonneg_of_le (fun k ↦ (dyadicAtomWeight_pos k).le) dyadicAtomWeight_le_half_pow
    (((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
      Nat.succ_injective).const_smul (1 / 2 : ℝ))

private noncomputable def dyadicAtomMass : ℝ := ∑' k : ℕ, dyadicAtomWeight k

private lemma dyadicAtomMass_le_half : dyadicAtomMass ≤ 1 / 2 := by
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
      Nat.succ_injective).const_smul (1 / 2 : ℝ)
  have hg : (∑' k : ℕ, (1 / 2 : ℝ) ^ k) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]; norm_num
  have hsum : (∑' k : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) = 1 / 2 := by
    simp_rw [pow_succ', ← mul_assoc, tsum_mul_left, hg]; norm_num
  exact (summable_dyadicAtomWeight.tsum_le_tsum dyadicAtomWeight_le_half_pow hgeom).trans_eq hsum

private noncomputable def dyadicDiscreteMeasure : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (dyadicAtomWeight k) • Measure.dirac (dyadicJumpSeq k)

private lemma dyadicDiscreteMeasure_apply_set {s : Set ℝ} (hs : MeasurableSet s) :
    dyadicDiscreteMeasure s =
      ENNReal.ofReal (∑' k : ℕ, (dyadicJumpSeq ⁻¹' s).indicator dyadicAtomWeight k) := by
  classical
  rw [dyadicDiscreteMeasure, Measure.sum_apply _ hs]
  have hcongr : (∑' i : ℕ, (ENNReal.ofReal (dyadicAtomWeight i) •
      Measure.dirac (dyadicJumpSeq i)) s) =
      ∑' i : ℕ, ENNReal.ofReal ((dyadicJumpSeq ⁻¹' s).indicator dyadicAtomWeight i) := by
    refine tsum_congr fun k ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator_apply,
      Set.mem_preimage]
    split_ifs <;> simp
  rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ Set.indicator_nonneg (fun _ _ ↦ (dyadicAtomWeight_pos _).le) k)
    (summable_dyadicAtomWeight.indicator _)]

private lemma dyadicDiscreteMeasure_real_set {s : Set ℝ} (hs : MeasurableSet s) :
    dyadicDiscreteMeasure.real s =
      ∑' k : ℕ, (dyadicJumpSeq ⁻¹' s).indicator dyadicAtomWeight k := by
  rw [measureReal_def, dyadicDiscreteMeasure_apply_set hs, ENNReal.toReal_ofReal]
  exact tsum_nonneg fun k ↦ Set.indicator_nonneg (fun _ _ ↦ (dyadicAtomWeight_pos _).le) k

private lemma dyadicDiscreteMeasure_real_Ioi_le_twice {x : ℝ} {k : ℕ} (hk1 : 1 ≤ k)
    (hk : ∀ j < k, dyadicJumpSeq j ≤ x) :
    dyadicDiscreteMeasure.real (Set.Ioi x) ≤ 2 * dyadicAtomWeight k := by
  rw [dyadicDiscreteMeasure_real_set measurableSet_Ioi]
  have hsumm := summable_dyadicAtomWeight.indicator (dyadicJumpSeq ⁻¹' Set.Ioi x)
  rw [← hsumm.sum_add_tsum_nat_add k]
  have hhead : ∑ j ∈ Finset.range k,
      (dyadicJumpSeq ⁻¹' Set.Ioi x).indicator dyadicAtomWeight j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem
      (not_lt.mpr (hk j (Finset.mem_range.mp hj))) _
  rw [hhead, zero_add]
  have h4k : 4 ≤ dyadicJumpSeq k := by
    rcases Nat.exists_eq_add_of_le' hk1 with ⟨m, hm⟩
    have := two_le_dyadicJumpSeq m
    rw [hm, dyadicJumpSeq_succ]; nlinarith
  have h4mul (m : ℕ) : (4 : ℝ) ^ m * dyadicJumpSeq k ≤ dyadicJumpSeq (k + m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h4 : 4 ≤ dyadicJumpSeq (k + m) :=
        h4k.trans (strictMono_dyadicJumpSeq.monotone (Nat.le_add_right k m))
      rw [← add_assoc, dyadicJumpSeq_succ, pow_succ']; nlinarith
  have hgeom : Summable (fun m : ℕ ↦ (1 / 8 : ℝ) ^ m * dyadicAtomWeight k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).mul_right _
  have hterm (m : ℕ) : (dyadicJumpSeq ⁻¹' Set.Ioi x).indicator dyadicAtomWeight (m + k) ≤
      (1 / 8 : ℝ) ^ m * dyadicAtomWeight k := by
    have hle_ind : (dyadicJumpSeq ⁻¹' Set.Ioi x).indicator dyadicAtomWeight (m + k) ≤
        dyadicAtomWeight (k + m) := by
      classical
      rw [add_comm m k, Set.indicator_apply]
      split_ifs <;> [exact le_rfl; exact (dyadicAtomWeight_pos _).le]
    have ha_pos : 0 < dyadicJumpSeq k := lt_of_lt_of_le zero_lt_two (two_le_dyadicJumpSeq k)
    have hlog_eq : Real.log (dyadicJumpSeq (k + m)) =
        (2 : ℝ) ^ m * Real.log (dyadicJumpSeq k) := by
      simp only [dyadicJumpSeq, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, pow_add]
      push_cast
      ring
    have hpow_le : (dyadicJumpSeq (k + m)) ^ (-2 : ℝ) ≤
        ((4 : ℝ) ^ m * dyadicJumpSeq k) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (h4mul m) (by norm_num)
    refine hle_ind.trans ?_
    calc dyadicAtomWeight (k + m)
        ≤ (1 / 2 : ℝ) * ((4 : ℝ) ^ m * dyadicJumpSeq k) ^ (-2 : ℝ) *
            ((2 : ℝ) ^ m * Real.log (dyadicJumpSeq k)) := by
          rw [dyadicAtomWeight, hlog_eq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
            (mul_nonneg (by positivity)
              (Real.log_nonneg (le_trans one_le_two (two_le_dyadicJumpSeq k))))
      _ = ((1 / 8 : ℝ) ^ m) * dyadicAtomWeight k := by
          rw [dyadicAtomWeight, Real.mul_rpow (by positivity) ha_pos.le,
            Real.rpow_neg (by positivity), Real.rpow_two,
            show (((4 : ℝ) ^ m) ^ 2)⁻¹ = ((16 : ℝ) ^ m)⁻¹ by
              rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num,
            show (1 / 8 : ℝ) ^ m = (2 : ℝ) ^ m * ((16 : ℝ) ^ m)⁻¹ by
              rw [← inv_pow, ← mul_pow]; norm_num]; ring
  have hsum : (∑' m : ℕ, (1 / 8 : ℝ) ^ m * dyadicAtomWeight k) =
      (8 / 7 : ℝ) * dyadicAtomWeight k := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)]
    norm_num
  exact ((hsumm.comp_injective (add_left_injective k)).tsum_le_tsum hterm hgeom).trans
    (hsum ▸ mul_le_mul_of_nonneg_right (by norm_num) (dyadicAtomWeight_pos k).le)

private lemma dyadicDiscreteMeasure_real_Ioi_le {x : ℝ} (hx : 2 ≤ x) :
    dyadicDiscreteMeasure.real (Set.Ioi x) ≤ 2 * x ^ (-2 : ℝ) * Real.log x := by
  classical
  have hex : ∃ j : ℕ, x < dyadicJumpSeq j :=
    (tendsto_dyadicJumpSeq_atTop.eventually_gt_atTop x).exists
  let k : ℕ := Nat.find hex
  have hk_gt : x < dyadicJumpSeq k := Nat.find_spec hex
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    have h2 : dyadicJumpSeq 0 = 2 := by simp [dyadicJumpSeq]
    rw [h0, h2] at hk_gt; linarith
  have hk0_le : dyadicJumpSeq (k - 1) ≤ x :=
    not_lt.mp (Nat.find_min hex (Nat.sub_lt hk_pos zero_lt_one))
  have hk_le_sq : dyadicJumpSeq k ≤ x ^ 2 := by
    have hs : dyadicJumpSeq k = (dyadicJumpSeq (k - 1)) ^ 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, dyadicJumpSeq_succ]
    rw [hs]; exact pow_le_pow_left₀ (le_trans zero_le_two (two_le_dyadicJumpSeq _)) hk0_le 2
  have ha_k_pos : 0 < dyadicJumpSeq k := lt_of_lt_of_le zero_lt_two (two_le_dyadicJumpSeq k)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_two hx
  calc dyadicDiscreteMeasure.real (Set.Ioi x)
      ≤ 2 * dyadicAtomWeight k := dyadicDiscreteMeasure_real_Ioi_le_twice hk_pos
          fun j hj ↦ (strictMono_dyadicJumpSeq.monotone (Nat.le_pred_of_lt hj)).trans hk0_le
    _ = (dyadicJumpSeq k) ^ (-2 : ℝ) * Real.log (dyadicJumpSeq k) := by rw [dyadicAtomWeight]; ring
    _ ≤ x ^ (-2 : ℝ) * (2 * Real.log x) :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos hx_pos hk_gt.le (by norm_num))
          (calc Real.log (dyadicJumpSeq k) ≤ Real.log (x ^ 2) := Real.log_le_log ha_k_pos hk_le_sq
            _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num)
          (Real.log_nonneg (le_trans one_le_two (two_le_dyadicJumpSeq k)))
          (Real.rpow_nonneg hx_pos.le _)
    _ = 2 * x ^ (-2 : ℝ) * Real.log x := by ring

private noncomputable def paretoLogLaw : Measure ℝ :=
  (paretoMeasure (Real.exp 2) 2).map (fun u : ℝ ↦ -(u * Real.log u))

private lemma paretoLogLaw_Ici_zero : paretoLogLaw (Set.Ici 0) = 0 := by
  have hmeas : Measurable (fun u : ℝ ↦ -(u * Real.log u)) := by fun_prop
  rw [paretoLogLaw, Measure.map_apply hmeas measurableSet_Ici]
  refine measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici (Real.exp 2) 2] with u hu
  have hlog : 2 ≤ Real.log u := by rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hu
  simp only [Set.mem_preimage, Set.mem_Ici, not_le, neg_lt_zero]
  exact mul_pos (lt_of_lt_of_le (Real.exp_pos 2) hu) (by linarith)

private lemma tendsto_paretoLogLaw_Iio_div :
    Tendsto (fun x : ℝ ↦ paretoLogLaw.real (Set.Iio (-x)) /
        (Real.exp 4 * x ^ (-2 : ℝ) * (Real.log x) ^ 2))
      atTop (𝓝 1) := by
  let μ₀ : Measure ℝ := paretoMeasure (Real.exp 2) 2
  have hμ₀_prob := isProbabilityMeasure_paretoMeasure (Real.exp_pos 2) two_pos
  have hmono : StrictMonoOn (fun u : ℝ ↦ u * Real.log u) (Set.Ici 1) := fun u hu v hv huv ↦
    mul_lt_mul' huv.le (Real.log_lt_log (lt_of_lt_of_le zero_lt_one hu) huv)
      (Real.log_nonneg hu) (lt_trans zero_lt_one (lt_of_le_of_lt hu huv))
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (r := (1 : ℝ)) zero_lt_one).tendsto_div_nhds_zero
  have hx_div_log : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hlog_div,
      (eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦
        div_pos (Real.log_pos hx) (zero_lt_one.trans hx)⟩)).congr
      fun x ↦ by simp [div_eq_mul_inv]
  have hratio_φ {c : ℝ} (hc : 0 < c) :
      Tendsto (fun x : ℝ ↦ (c * (x / Real.log x)) * Real.log (c * (x / Real.log x)) / x)
        atTop (𝓝 c) := by
    have hlim : Tendsto (fun x : ℝ ↦ c * (1 + Real.log c / Real.log x -
        Real.log (Real.log x) / Real.log x)) atTop (𝓝 (c * (1 + 0 - 0))) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)).sub
          (hlog_div.comp Real.tendsto_log_atTop))
    rw [add_zero, sub_zero, mul_one] at hlim
    refine hlim.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
    have hx_pos := zero_lt_one.trans hx; have hlog_pos := Real.log_pos hx; dsimp only
    rw [Real.log_mul hc.ne' (div_pos hx_pos hlog_pos).ne', Real.log_div hx_pos.ne' hlog_pos.ne']
    field_simp [hx_pos.ne', hlog_pos.ne']; ring
  have h_eq (x : ℝ) : paretoLogLaw.real (Set.Iio (-x)) = μ₀.real {u : ℝ | x < u * Real.log u} := by
    have hmeas : Measurable (fun u : ℝ ↦ -(u * Real.log u)) := by fun_prop
    rw [paretoLogLaw, map_measureReal_apply hmeas measurableSet_Iio]; congr 1; ext u; simp
  have h_supp (s : Set ℝ) : μ₀.real s = μ₀.real (s ∩ Set.Ici (Real.exp 2)) := by
    refine measureReal_congr ?_
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici (Real.exp 2) 2] with u hu
    exact ⟨fun hs ↦ ⟨hs, hu⟩, fun h ↦ h.1⟩
  have hIoi_u {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 1 < x)
      (hu_ge : Real.exp 2 ≤ c * (x / Real.log x)) :
      μ₀.real (Set.Ioi (c * (x / Real.log x))) =
        c ^ (-2 : ℝ) * (Real.exp 4 * x ^ (-2 : ℝ) * (Real.log x) ^ 2) := by
    let u := c * (x / Real.log x)
    have hx0 := zero_lt_one.trans hx; have hlog_pos := Real.log_pos hx
    have hu_pos := lt_of_lt_of_le (Real.exp_pos 2) hu_ge
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf,
      TauCeti.Probability.cdf_paretoMeasure_eq (Real.exp_pos 2) two_pos u,
      ite_eq_right (not_lt.mpr hu_ge), sub_sub_cancel, Real.div_rpow (Real.exp_pos 2).le hu_pos.le,
      show (Real.exp 2) ^ (2 : ℝ) = Real.exp 4 by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← Real.exp_nat_mul]
        norm_num,
      div_eq_mul_inv, ← Real.rpow_neg hu_pos.le, Real.rpow_neg hu_pos.le, Real.rpow_two,
      show u ^ 2 = c ^ 2 * x ^ 2 / (Real.log x) ^ 2 by dsimp only [u]; ring,
      inv_div, Real.rpow_neg hc.le, Real.rpow_neg hx0.le, Real.rpow_two, Real.rpow_two]
    field_simp [hc.ne', hx0.ne', hlog_pos.ne']
  refine tendsto_one_of_squeeze_rpow (α := 2) (fun δ hδ ↦ ?_) (fun δ hδ ↦ ?_)
  · refine ⟨fun _ ↦ (1 + δ) ^ (-2 : ℝ), tendsto_const_nhds, ?_⟩
    have hc : 0 < 1 + δ := by linarith [hδ.1]
    have h_gt : ∀ᶠ x in atTop, x < ((1 + δ) * (x / Real.log x)) *
        Real.log ((1 + δ) * (x / Real.log x)) := by
      filter_upwards [(hratio_φ hc).eventually
          (eventually_gt_nhds (by linarith [hδ.1] : 1 < 1 + δ)),
        eventually_gt_atTop (0 : ℝ)] with x hrat hx
      simpa only [one_mul] using (lt_div_iff₀ hx).mp hrat
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (hx_div_log.const_mul_atTop hc).eventually_ge_atTop (Real.exp 2), h_gt]
      with x hx hu_ge hφ_gt
    have hsub : μ₀.real (Set.Ioi ((1 + δ) * (x / Real.log x))) ≤
        μ₀.real {u : ℝ | x < u * Real.log u} := by
      rw [h_supp (Set.Ioi _)]
      exact measureReal_mono fun u ⟨hu_gt, hu_e2⟩ ↦ hφ_gt.trans
        (hmono (le_trans (Real.one_le_exp (by norm_num)) hu_ge)
          (le_trans (Real.one_le_exp (by norm_num)) hu_e2) hu_gt)
    have hne : Real.exp 4 * x ^ (-2 : ℝ) * (Real.log x) ^ 2 ≠ 0 := by
      have hx0 := zero_lt_one.trans hx; have hl := Real.log_pos hx; positivity
    rw [h_eq x]
    have hdiv := div_le_div_of_nonneg_right (c := Real.exp 4 * x ^ (-2 : ℝ) * (Real.log x) ^ 2)
      ((hIoi_u hc hx hu_ge).symm.trans_le hsub) (by positivity)
    rwa [mul_div_cancel_right₀ _ hne] at hdiv
  · refine ⟨fun _ ↦ (1 - δ) ^ (-2 : ℝ), tendsto_const_nhds, ?_⟩
    have hc : 0 < 1 - δ := by linarith [hδ.2]
    have h_lt : ∀ᶠ x in atTop, ((1 - δ) * (x / Real.log x)) *
        Real.log ((1 - δ) * (x / Real.log x)) < x := by
      filter_upwards [(hratio_φ hc).eventually
          (eventually_lt_nhds (by linarith [hδ.1] : 1 - δ < 1)),
        eventually_gt_atTop (0 : ℝ)] with x hrat hx
      simpa only [one_mul] using (div_lt_iff₀ hx).mp hrat
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (hx_div_log.const_mul_atTop hc).eventually_ge_atTop (Real.exp 2), h_lt]
      with x hx hu_ge hφ_lt
    have hsub : μ₀.real {u : ℝ | x < u * Real.log u} ≤
        μ₀.real (Set.Ioi ((1 - δ) * (x / Real.log x))) := by
      rw [h_supp {u : ℝ | x < u * Real.log u}]
      refine measureReal_mono fun u ⟨hu_gt, hu_e2⟩ ↦ ?_; by_contra hnot
      exact (lt_trans hφ_lt (Set.mem_ofPred_eq.mp hu_gt)).not_ge
        (hmono.monotoneOn (le_trans (Real.one_le_exp (by norm_num)) hu_e2)
          (le_trans (Real.one_le_exp (by norm_num)) hu_ge) (not_lt.mp hnot))
    have hne : Real.exp 4 * x ^ (-2 : ℝ) * (Real.log x) ^ 2 ≠ 0 := by
      have hx0 := zero_lt_one.trans hx; have hl := Real.log_pos hx; positivity
    rw [h_eq x]
    have hdiv := div_le_div_of_nonneg_right (c := Real.exp 4 * x ^ (-2 : ℝ) * (Real.log x) ^ 2)
      (hsub.trans_eq (hIoi_u hc hx hu_ge)) (by positivity)
    rwa [mul_div_cancel_right₀ _ hne] at hdiv

private noncomputable def counterexampleLaw : Measure ℝ :=
  ENNReal.ofReal (1 - dyadicAtomMass) • paretoLogLaw + dyadicDiscreteMeasure

private lemma counterexampleLaw_Ioi {x : ℝ} (hx : 0 ≤ x) :
    counterexampleLaw.real (Set.Ioi x) = dyadicDiscreteMeasure.real (Set.Ioi x) := by
  have hnull : (ENNReal.ofReal (1 - dyadicAtomMass) • paretoLogLaw) (Set.Ioi x) = 0 := by
    simp only [smul_apply, smul_eq_mul]
    rw [measure_mono_null (Set.Ioi_subset_Ici hx) paretoLogLaw_Ici_zero, mul_zero]
  rw [counterexampleLaw, measureReal_def, add_apply, hnull, zero_add, ← measureReal_def]

private lemma counterexampleLaw_real_singleton (k : ℕ) :
    counterexampleLaw.real {dyadicJumpSeq k} = dyadicAtomWeight k := by
  have hnull : (ENNReal.ofReal (1 - dyadicAtomMass) • paretoLogLaw) {dyadicJumpSeq k} = 0 := by
    simp only [smul_apply, smul_eq_mul]
    rw [measure_mono_null (Set.singleton_subset_iff.mpr
      (le_trans zero_le_two (two_le_dyadicJumpSeq k))) paretoLogLaw_Ici_zero, mul_zero]
  rw [counterexampleLaw, measureReal_def, add_apply, hnull, zero_add, ← measureReal_def,
    dyadicDiscreteMeasure_real_set (MeasurableSet.singleton _)]
  have hpre : dyadicJumpSeq ⁻¹' ({dyadicJumpSeq k} : Set ℝ) = {k} := by
    ext j; simp [strictMono_dyadicJumpSeq.injective.eq_iff]
  rw [hpre, tsum_eq_single k (fun _ hj ↦ Set.indicator_of_notMem hj _),
    Set.indicator_of_mem (Set.mem_singleton k)]

private lemma counterexampleLaw_hasRegularlyVaryingTail :
    counterexampleLaw.HasRegularlyVaryingTail 2 0 1 := by
  let w0 : ℝ := 1 - dyadicAtomMass
  have hw0_pos : 0 < w0 := by linarith [dyadicAtomMass_le_half]
  have _hprob_log : IsProbabilityMeasure paretoLogLaw :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_id.mul Real.measurable_log).neg.aemeasurable).mpr
      (isProbabilityMeasure_paretoMeasure (Real.exp_pos 2) two_pos)
  have _hfin_disc : IsFiniteMeasure dyadicDiscreteMeasure := by
    refine ⟨?_⟩
    rw [dyadicDiscreteMeasure_apply_set MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top
  have hν_prob : IsProbabilityMeasure counterexampleLaw := by
    refine ⟨?_⟩
    simp only [counterexampleLaw, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    have hm_pos : 0 < dyadicAtomMass := (dyadicAtomWeight_pos 0).trans_le
      (summable_dyadicAtomWeight.le_tsum 0 fun k _ ↦ (dyadicAtomWeight_pos k).le)
    rw [dyadicDiscreteMeasure_apply_set MeasurableSet.univ, Set.preimage_univ, Set.indicator_univ,
      ← dyadicAtomMass, ← ENNReal.ofReal_add hw0_pos.le hm_pos.le]
    simp [w0]
  have hν_Iio {x : ℝ} (hx : 0 ≤ x) :
      counterexampleLaw.real (Set.Iio (-x)) = w0 * paretoLogLaw.real (Set.Iio (-x)) := by
    have hdisc0 : dyadicDiscreteMeasure (Set.Iio (-x)) = 0 := by
      rw [dyadicDiscreteMeasure_apply_set measurableSet_Iio]
      have hpre : dyadicJumpSeq ⁻¹' Set.Iio (-x) = ∅ := by
        ext k; simp [show ¬ dyadicJumpSeq k < -x by linarith [two_le_dyadicJumpSeq k]]
      rw [hpre, Set.indicator_empty, tsum_zero, ENNReal.ofReal_zero]
    rw [counterexampleLaw, measureReal_def, add_apply, hdisc0, add_zero, smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hw0_pos.le, ← measureReal_def]
  have hν_abs {x : ℝ} (hx : 0 ≤ x) :
      counterexampleLaw.real {y : ℝ | x < |y|} =
        counterexampleLaw.real (Set.Iio (-x)) + counterexampleLaw.real (Set.Ioi x) := by
    have heq : {y : ℝ | x < |y|} = Set.Iio (-x) ∪ Set.Ioi x := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs, lt_neg]
      exact or_comm
    rw [heq, measureReal_union (Set.disjoint_left.mpr fun y h1 h2 ↦
      by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]) measurableSet_Ioi]
  let G : ℝ → ℝ := fun x ↦ Real.exp 4 * x ^ (-2 : ℝ) * (Real.log x) ^ 2
  have hG_rv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ w0 * G x) (-2) := by
    have hL : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ w0 * Real.exp 4 * (Real.log x) ^ 2) :=
      ((Asymptotics.isSlowlyVarying_log.rpow_const 2).const_mul
        (mul_pos hw0_pos (Real.exp_pos 4))).congr
        ((eventually_gt_atTop (1 : ℝ)).mono fun x _ ↦ by dsimp only; rw [Real.rpow_two])
    refine (hL.rpow_mul (-2)).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [G]; ring
  have hIio_div : Tendsto (fun x : ℝ ↦ counterexampleLaw.real (Set.Iio (-x)) / (w0 * G x))
      atTop (𝓝 1) := by
    refine tendsto_paretoLogLaw_Iio_div.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [G]; rw [hν_Iio hx]; field_simp [hw0_pos.ne']
  have hIoi_div_G : Tendsto (fun x : ℝ ↦ counterexampleLaw.real (Set.Ioi x) / (w0 * G x))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦ 2 / (w0 * Real.exp 4 * Real.log x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.const_mul_atTop (mul_pos hw0_pos (Real.exp_pos 4)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      ((eventually_ge_atTop (2 : ℝ)).mono fun x hx ↦
        div_nonneg measureReal_nonneg (mul_nonneg hw0_pos.le (mul_nonneg (mul_nonneg
          (Real.exp_pos 4).le (Real.rpow_nonneg (by linarith) _)) (sq_nonneg _)))) ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith); have hx_pos : 0 < x := by linarith
    rw [counterexampleLaw_Ioi (by linarith)]
    calc dyadicDiscreteMeasure.real (Set.Ioi x) / (w0 * G x)
        ≤ (2 * x ^ (-2 : ℝ) * Real.log x) / (w0 * G x) :=
          div_le_div_of_nonneg_right (dyadicDiscreteMeasure_real_Ioi_le hx)
            (mul_nonneg hw0_pos.le (mul_nonneg (mul_nonneg (Real.exp_pos 4).le
              (Real.rpow_nonneg hx_pos.le _)) (sq_nonneg _)))
      _ = 2 / (w0 * Real.exp 4 * Real.log x) := by
          dsimp only [G]; field_simp [hw0_pos.ne', (Real.exp_pos 4).ne',
            (Real.rpow_pos_of_pos hx_pos (-2)).ne', hlog_pos.ne']
  have habs_div : Tendsto (fun x : ℝ ↦ counterexampleLaw.real {y : ℝ | x < |y|} / (w0 * G x))
      atTop (𝓝 1) := by
    have hadd := hIio_div.add hIoi_div_G; rw [add_zero] at hadd
    refine hadd.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only; rw [hν_abs hx.le, add_div]
  have hIoi_div_Iio : Tendsto (fun x : ℝ ↦
      counterexampleLaw.real (Set.Ioi x) / counterexampleLaw.real (Set.Iio (-x))) atTop (𝓝 0) := by
    have hdiv := hIoi_div_G.div hIio_div one_ne_zero; rw [zero_div] at hdiv
    refine hdiv.congr' ((eventually_gt_atTop (2 : ℝ)).mono fun x hx ↦ ?_)
    have hG_pos : 0 < w0 * G x := mul_pos hw0_pos (mul_pos (mul_pos (Real.exp_pos 4)
      (Real.rpow_pos_of_pos (by linarith) _)) (sq_pos_of_pos (Real.log_pos (by linarith))))
    dsimp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ hG_pos.ne']
  have hrv_ν : Asymptotics.IsRegularlyVarying
      (fun x : ℝ ↦ counterexampleLaw.real {y : ℝ | x < |y|}) (-2) :=
    hG_rv.of_isEquivalent
      ((Asymptotics.isEquivalent_iff_tendsto_one hG_rv.eventually_ne_zero).mpr habs_div)
  have hlim_pos : Tendsto (fun x : ℝ ↦
      counterexampleLaw.real (Set.Ioi x) / counterexampleLaw.real {y : ℝ | x < |y|})
      atTop (𝓝 0) := by
    have hden := tendsto_const_nhds (x := (1 : ℝ)) |>.add hIoi_div_Iio; rw [add_zero] at hden
    have hdiv := hIoi_div_Iio.div hden one_ne_zero; rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ),
      hIio_div.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with x hx hlo
    have hx_pos : 0 < x := by linarith
    have hG_pos : 0 < w0 * G x := mul_pos hw0_pos (mul_pos (mul_pos (Real.exp_pos 4)
      (Real.rpow_pos_of_pos hx_pos _)) (sq_pos_of_pos (Real.log_pos (by linarith))))
    have hIio_pos : 0 < counterexampleLaw.real (Set.Iio (-x)) :=
      (div_pos_iff_of_pos_right hG_pos).mp (by linarith)
    rw [hν_abs hx_pos.le]
    have hsum_pos :
        counterexampleLaw.real (Set.Iio (-x)) + counterexampleLaw.real (Set.Ioi x) ≠ 0 :=
      (add_pos_of_pos_of_nonneg hIio_pos measureReal_nonneg).ne'
    dsimp only [Pi.div_apply]; field_simp [hIio_pos.ne', hsum_pos]
  have hlim_neg : Tendsto (fun x : ℝ ↦
      counterexampleLaw.real (Set.Iio (-x)) / counterexampleLaw.real {y : ℝ | x < |y|})
      atTop (𝓝 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_pos; rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ), hrv_ν.eventually_pos] with x hx hpos
    rw [hν_abs (by linarith)] at hpos ⊢; field_simp [hpos.ne']; ring
  exact hasRegularlyVaryingTail_iff.mpr
    ⟨hν_prob, two_pos, le_rfl, zero_le_one, zero_add 1, hrv_ν, hlim_pos, hlim_neg⟩

/-- **Independent sharpness counterexample to Feller's convolution lemma**: taking
$\mu = \mathrm{Pareto}(1, 2) \in \mathrm{RV}(2; 1, 0)$, there exists a discrete-plus-Pareto
probability law $\nu \in \mathrm{RV}(2; 0, 1)$ with atoms at $a_k = 2^{2^k}$ of mass
$c \, a_k^{-2} \log a_k$ ($c > 0$) such that
$(\mu * \nu)((x, \infty)) / (\mu((x, \infty)) + \nu((x, \infty))) \not\to 1$ as $x \to +\infty$. -/
theorem exists_hasRegularlyVaryingTail_not_tendsto_conv_Ioi_div_add :
    ∃ ν : Measure ℝ, ν.HasRegularlyVaryingTail 2 0 1 ∧
      (∃ c > 0, ∀ k : ℕ,
        ν.real {((2 : ℝ) ^ ((2 : ℕ) ^ k))} =
          c * ((2 : ℝ) ^ ((2 : ℕ) ^ k)) ^ (-2 : ℝ) * Real.log ((2 : ℝ) ^ ((2 : ℕ) ^ k))) ∧
      ¬ Tendsto (fun x : ℝ ↦
        ((paretoMeasure 1 2) ∗ ν).real (Set.Ioi x) /
          ((paretoMeasure 1 2).real (Set.Ioi x) + ν.real (Set.Ioi x))) atTop (𝓝 1) := by
  refine ⟨counterexampleLaw, counterexampleLaw_hasRegularlyVaryingTail,
    ⟨1 / 2, by norm_num, fun k ↦ counterexampleLaw_real_singleton k⟩, fun hconv ↦ ?_⟩
  let μ := paretoMeasure (1 : ℝ) 2
  have hμ_prob := isProbabilityMeasure_paretoMeasure zero_lt_one two_pos
  have hν_prob := counterexampleLaw_hasRegularlyVaryingTail.isProbabilityMeasure
  have hsub := hconv.comp (tendsto_atTop_add_const_right atTop 2 tendsto_dyadicJumpSeq_atTop)
  have hlower : Tendsto (fun k : ℕ ↦ (1 / 16 : ℝ) * Real.log (dyadicJumpSeq k)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_dyadicJumpSeq_atTop).const_mul_atTop (by norm_num)
  obtain ⟨k, hconv_lt, hlog_gt⟩ := ((hsub.eventually
    (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))).and (hlower.eventually_gt_atTop 2)).exists
  dsimp only [Function.comp_apply] at hconv_lt
  let xk : ℝ := dyadicJumpSeq k + 2
  have ha_pos : 0 < dyadicJumpSeq k := lt_of_lt_of_le zero_lt_two (two_le_dyadicJumpSeq k)
  have hμ_xk : μ.real (Set.Ioi xk) = xk ^ (-2 : ℝ) := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf,
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one two_pos xk,
      ite_eq_right (not_lt.mpr (by dsimp [xk]; linarith [two_le_dyadicJumpSeq k])), sub_sub_cancel,
      one_div, Real.inv_rpow (by dsimp [xk]; linarith), ← Real.rpow_neg (by dsimp [xk]; linarith)]
  have hμ_le : μ.real (Set.Ioi xk) ≤ (dyadicJumpSeq k) ^ (-2 : ℝ) := by
    rw [hμ_xk]; exact Real.rpow_le_rpow_of_nonpos ha_pos (by dsimp [xk]; linarith) (by norm_num)
  have hν_le : counterexampleLaw.real (Set.Ioi xk) ≤ (dyadicJumpSeq k) ^ (-2 : ℝ) := by
    rw [counterexampleLaw_Ioi (by dsimp [xk]; linarith [two_le_dyadicJumpSeq k])]
    calc dyadicDiscreteMeasure.real (Set.Ioi xk)
        ≤ 2 * dyadicAtomWeight (k + 1) := dyadicDiscreteMeasure_real_Ioi_le_twice
            (Nat.le_add_left 1 k) fun j hj ↦
              (strictMono_dyadicJumpSeq.monotone (Nat.lt_succ_iff.mp hj)).trans
                (by dsimp [xk]; linarith)
      _ ≤ 2 * ((1 / 2 : ℝ) * (dyadicJumpSeq (k + 1))⁻¹) :=
          mul_le_mul_of_nonneg_left (dyadicAtomWeight_le_inv_mul (k + 1)) zero_le_two
      _ = (dyadicJumpSeq k) ^ (-2 : ℝ) := by
          rw [dyadicJumpSeq_succ, Real.rpow_neg ha_pos.le, Real.rpow_two]; ring
  have hden_pos : 0 < μ.real (Set.Ioi xk) + counterexampleLaw.real (Set.Ioi xk) := by
    rw [hμ_xk]; exact add_pos_of_pos_of_nonneg
      (Real.rpow_pos_of_pos (by dsimp [xk]; linarith) _) measureReal_nonneg
  have hμ_2 : μ.real (Set.Ioi 2) = 1 / 4 := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf,
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one two_pos 2, ite_eq_right (by norm_num)]
    norm_num
  have hnum_ge : (1 / 4 : ℝ) * dyadicAtomWeight k ≤ (μ ∗ counterexampleLaw).real (Set.Ioi xk) := by
    rw [Measure.conv, map_measureReal_apply measurable_add measurableSet_Ioi, ← hμ_2,
      ← counterexampleLaw_real_singleton k, ← measureReal_prod_prod]
    refine measureReal_mono fun p hp ↦ ?_
    simp only [Set.mem_prod, Set.mem_Ioi, Set.mem_singleton_iff] at hp
    simp only [Set.mem_preimage, Set.mem_Ioi]; dsimp [xk]; linarith [hp.1, hp.2]
  have hratio_ge : (1 / 16 : ℝ) * Real.log (dyadicJumpSeq k) ≤
      (μ ∗ counterexampleLaw).real (Set.Ioi xk) /
        (μ.real (Set.Ioi xk) + counterexampleLaw.real (Set.Ioi xk)) :=
    calc (1 / 16 : ℝ) * Real.log (dyadicJumpSeq k)
        = ((1 / 4 : ℝ) * dyadicAtomWeight k) / (2 * (dyadicJumpSeq k) ^ (-2 : ℝ)) := by
          rw [dyadicAtomWeight]; field_simp [(Real.rpow_pos_of_pos ha_pos (-2)).ne']; ring
      _ ≤ (μ ∗ counterexampleLaw).real (Set.Ioi xk) / (2 * (dyadicJumpSeq k) ^ (-2 : ℝ)) :=
          div_le_div_of_nonneg_right hnum_ge (by positivity)
      _ ≤ (μ ∗ counterexampleLaw).real (Set.Ioi xk) /
            (μ.real (Set.Ioi xk) + counterexampleLaw.real (Set.Ioi xk)) :=
          div_le_div_of_nonneg_left measureReal_nonneg hden_pos (by linarith)
  linarith

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### 4. Feller's Convolution Lemma and Dominance Closure for Random Variables -/

private lemma measureReal_lt_pos_of_hp {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg)
    (hp : 0 < pPos) (x : ℝ) : 0 < P.real {ω : Ω | x < X ω} := by
  have hP := h.isProbabilityMeasure
  obtain ⟨u, hu_gt, hu_pos⟩ :=
    ((eventually_gt_atTop x).and (h.isRegularlyVarying_Ioi hp).eventually_pos).exists
  exact hu_pos.trans_le (measureReal_mono fun _ hω ↦ hu_gt.trans hω)

/-- **Feller's Convolution Lemma (unbalanced regime, no independence required)**: if
$X \in \mathrm{RV}(\alpha; p_+, p_-)$ with $p_+ > 0$ and $\mathbb{P}(|Y| > x) / \mathbb{P}(|X| > x)
\to 0$ as $x \to +\infty$, then
$\mathbb{P}(X + Y > x) / (\mathbb{P}(X > x) + \mathbb{P}(Y > x)) \to 1$ as $x \to +\infty$. -/
theorem HasRegularlyVaryingTail.tendsto_measureReal_add_div_of_tendsto_abs_div
    {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} {α pPos pNeg : ℝ}
    (hX : HasRegularlyVaryingTail X P α pPos pNeg) (hp : 0 < pPos)
    (hdom : Tendsto (fun x : ℝ ↦ P.real {ω : Ω | x < |Y ω|} / P.real {ω : Ω | x < |X ω|})
      atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ P.real {ω : Ω | x < X ω + Y ω} /
      (P.real {ω : Ω | x < X ω} + P.real {ω : Ω | x < Y ω})) atTop (𝓝 1) := by
  have hP := hX.isProbabilityMeasure; have hrv_X := hX.isRegularlyVarying_Ioi hp
  have hY_abs_div_X {c : ℝ} (hc : 0 < c) :
      Tendsto (fun x : ℝ ↦ P.real {ω : Ω | c * x < |Y ω|} / P.real {ω : Ω | x < X ω})
        atTop (𝓝 0) := by
    have hlim := (tendsto_abs_div_comp hX hdom hc).mul
      ((hX.tendsto_Ioi_div_abs.inv₀ hp.ne').congr fun _ ↦ inv_div _ _)
    rw [zero_mul] at hlim
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
    dsimp only; rw [div_mul_div_cancel₀ (hX.abs_tail_pos x).ne']
  have hY_div_X :
      Tendsto (fun x : ℝ ↦ P.real {ω : Ω | x < Y ω} / P.real {ω : Ω | x < X ω}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [one_mul] using hY_abs_div_X zero_lt_one)
      (Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg)
      (Eventually.of_forall fun x ↦ div_le_div_of_nonneg_right
        (measureReal_mono fun _ (hω : x < Y _) ↦ lt_of_lt_of_le hω (le_abs_self _))
        measureReal_nonneg)
  have hadd_div_X :
      Tendsto (fun x : ℝ ↦ P.real {ω : Ω | x < X ω + Y ω} / P.real {ω : Ω | x < X ω})
        atTop (𝓝 1) := by
    simpa only [one_mul] using tendsto_div_one_of_squeeze (α := α)
      (f := fun c x ↦ P.real {ω : Ω | c * x < X ω})
      (g := fun x ↦ P.real {ω : Ω | x < X ω + Y ω})
      (err := fun c x ↦ P.real {ω : Ω | c * x < |Y ω|})
      (fun {c} hc ↦ by simpa only [one_mul] using hrv_X.tendsto_div hc)
      (fun {c} hc ↦ by simpa only [one_mul] using hY_abs_div_X hc)
      (Eventually.of_forall fun x ↦ by simpa only [one_mul] using measureReal_lt_pos_of_hp hX hp x)
      (fun δ _ ↦ Eventually.of_forall fun x ↦ by
        have hle := measureReal_setOf_le_add_of_imp (P := P)
          (p := fun ω ↦ (1 + δ) * x < X ω) (q := fun ω ↦ x < X ω + Y ω)
          (r := fun ω ↦ δ * x < |Y ω|) fun ω hω ↦ by
            by_cases hY : δ * x < |Y ω|
            · exact Or.inr hY
            · exact Or.inl (by linarith [(abs_le.mp (not_lt.mp hY)).1])
        linarith)
      (fun δ _ ↦ Eventually.of_forall fun x ↦ measureReal_setOf_le_add_of_imp (P := P)
        (p := fun ω ↦ x < X ω + Y ω) (q := fun ω ↦ (1 - δ) * x < X ω)
        (r := fun ω ↦ δ * x < |Y ω|) fun ω hω ↦ by
          by_cases hY : δ * x < |Y ω|
          · exact Or.inr hY
          · exact Or.inl (by linarith [(abs_le.mp (not_lt.mp hY)).2]))
  exact tendsto_div_add_one_of_tendsto_zero
    (Eventually.of_forall fun x ↦ measureReal_lt_pos_of_hp hX hp x)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hY_div_X hadd_div_X

/-- **Feller's Convolution Lemma (independent same-index regime for random variables)**: if $X$
and $Y$ are independent with $X \in \mathrm{RV}(\alpha; p_{+,1}, p_{-,1})$ ($p_{+,1} > 0$),
$Y \in \mathrm{RV}(\alpha; p_{+,2}, p_{-,2})$, and either $p_{+,2} > 0$ or
$\mathbb{P}(|Y| > x) = O(\mathbb{P}(|X| > x))$ as $x \to +\infty$, then
$\mathbb{P}(X + Y > x) / (\mathbb{P}(X > x) + \mathbb{P}(Y > x)) \to 1$ as $x \to +\infty$. -/
theorem IndepFun.tendsto_measureReal_add_div
    {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    {α pPos₁ pNeg₁ pPos₂ pNeg₂ : ℝ} (hXY : X ⟂ᵢ[P] Y)
    (hX : HasRegularlyVaryingTail X P α pPos₁ pNeg₁) (hp₁ : 0 < pPos₁)
    (hY : HasRegularlyVaryingTail Y P α pPos₂ pNeg₂)
    (hdom : 0 < pPos₂ ∨
      (fun x : ℝ ↦ P.real {ω : Ω | x < |Y ω|}) =O[atTop]
        (fun x : ℝ ↦ P.real {ω : Ω | x < |X ω|})) :
    Tendsto (fun x : ℝ ↦ P.real {ω : Ω | x < X ω + Y ω} /
      (P.real {ω : Ω | x < X ω} + P.real {ω : Ω | x < Y ω})) atTop (𝓝 1) := by
  have hP := hX.isProbabilityMeasure
  have hdom' : 0 < pPos₂ ∨
      (fun x : ℝ ↦ (P.map Y).real {y : ℝ | x < |y|}) =O[atTop]
        (fun x : ℝ ↦ (P.map X).real {y : ℝ | x < |y|}) :=
    hdom.imp_right fun hO ↦ by
      simpa only [map_measureReal_setOf_lt_abs hX.aemeasurable,
        map_measureReal_setOf_lt_abs hY.aemeasurable] using hO
  refine ((hasRegularlyVaryingTail_iff.mp hX).2.tendsto_conv_Ioi_div_add hp₁
    (hasRegularlyVaryingTail_iff.mp hY).2 hdom').congr fun x ↦ ?_
  rw [← hXY.map_add_eq_map_conv_map₀ hX.aemeasurable hY.aemeasurable,
    map_measureReal_Ioi (hX.aemeasurable.add hY.aemeasurable) x,
    map_measureReal_Ioi hX.aemeasurable x, map_measureReal_Ioi hY.aemeasurable x]
  rfl

/-- If $X \in \mathrm{RV}(\alpha; p_{+,1}, p_{-,1})$ and $Y \in \mathrm{RV}(\beta; p_{+,2},
p_{-,2})$ with $\alpha < \beta$ (no independence required), then
$\mathbb{P}(|Y| > x) / \mathbb{P}(|X| > x) \to 0$ as $x \to +\infty$. -/
theorem HasRegularlyVaryingTail.tendsto_abs_div_nhds_zero_of_lt
    {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    {α pPos₁ pNeg₁ β pPos₂ pNeg₂ : ℝ}
    (hX : HasRegularlyVaryingTail X P α pPos₁ pNeg₁)
    (hY : HasRegularlyVaryingTail Y P β pPos₂ pNeg₂) (hαβ : α < β) :
    Tendsto (fun x : ℝ ↦ P.real {ω : Ω | x < |Y ω|} / P.real {ω : Ω | x < |X ω|})
      atTop (𝓝 0) := by
  have hmeas_X : Measurable (fun x : ℝ ↦ P.real {ω : Ω | x < |X ω|}) := by
    simpa only [map_measureReal_setOf_lt_abs hX.aemeasurable] using
      Measure.measurable_abs_tail (P.map X)
  have hmeas_Y : Measurable (fun x : ℝ ↦ P.real {ω : Ω | x < |Y ω|}) := by
    simpa only [map_measureReal_setOf_lt_abs hY.aemeasurable] using
      Measure.measurable_abs_tail (P.map Y)
  have hL := hY.isSlowlyVarying_rpow_mul.div hX.isSlowlyVarying_rpow_mul
  have hlim := hL.tendsto_rpow_neg_mul_nhds_zero
    (((measurable_id.pow_const β).mul hmeas_Y).div ((measurable_id.pow_const α).mul hmeas_X))
    (sub_pos.mpr hαβ)
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hxβ : 0 < x ^ β := Real.rpow_pos_of_pos hx β
  rw [show x ^ (-(β - α)) = x ^ α / x ^ β by rw [neg_sub, Real.rpow_sub hx]]
  field_simp [hxα.ne', hxβ.ne']

private lemma tendsto_lt_div_abs_of_tendsto_abs_div {Ω : Type*} [MeasurableSpace Ω]
    {Z W : Ω → ℝ} {P : Measure Ω} {α p : ℝ}
    (hZ : HasRegularlyVaryingTail Z P α p (1 - p))
    (hZW : Tendsto (fun x : ℝ ↦ P.real {ω : Ω | x < |W ω|} / P.real {ω : Ω | x < |Z ω|})
      atTop (𝓝 0))
    (hsum_abs : Tendsto (fun x : ℝ ↦ P.real {ω : Ω | x < |Z ω + W ω|} /
      P.real {ω : Ω | x < |Z ω|}) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ P.real {ω : Ω | x < Z ω + W ω} / P.real {ω : Ω | x < |Z ω + W ω|})
      atTop (𝓝 p) := by
  have hP := hZ.isProbabilityMeasure
  have hZW_abs : Tendsto (fun x : ℝ ↦ P.real {ω : Ω | x < Z ω + W ω} /
      P.real {ω : Ω | x < |Z ω|}) atTop (𝓝 p) := by
    rcases hZ.pPos_nonneg.lt_or_eq with hp_pos | hp_eq
    · have hW_abs : Tendsto (fun x : ℝ ↦ P.real {ω : Ω | x < W ω} / P.real {ω : Ω | x < |Z ω|})
          atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZW
          (Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg)
          (Eventually.of_forall fun x ↦ div_le_div_of_nonneg_right
            (measureReal_mono fun _ (hω : x < W _) ↦ lt_of_lt_of_le hω (le_abs_self _))
            measureReal_nonneg)
      have hden : Tendsto (fun x : ℝ ↦
          (P.real {ω : Ω | x < Z ω} + P.real {ω : Ω | x < W ω}) / P.real {ω : Ω | x < |Z ω|})
          atTop (𝓝 (p + 0)) :=
        (hZ.tendsto_Ioi_div_abs.add hW_abs).congr fun _ ↦ (add_div _ _ _).symm
      rw [add_zero] at hden
      have hmul := (hZ.tendsto_measureReal_add_div_of_tendsto_abs_div hp_pos hZW).mul hden
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        hden.eventually (eventually_gt_nhds (by linarith : p / 2 < p))] with x _ hden_pos
      have hsum_pos : P.real {ω : Ω | x < Z ω} + P.real {ω : Ω | x < W ω} ≠ 0 := by
        intro h0; rw [h0, zero_div] at hden_pos; linarith
      field_simp [(hZ.abs_tail_pos x).ne', hsum_pos]
    · rw [← hp_eq] at hZ ⊢
      have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
      have hZ_half : Tendsto (fun x : ℝ ↦
          P.real {ω : Ω | (1 / 2 : ℝ) * x < Z ω} / P.real {ω : Ω | x < |Z ω|})
          atTop (𝓝 (0 * (1 / 2 : ℝ) ^ (-α))) := by
        have hlim := (hZ.tendsto_Ioi_div_abs.comp (tendsto_id.const_mul_atTop hhalf)).mul
          (hZ.isRegularlyVarying_abs.tendsto_div hhalf)
        refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
        dsimp only [Function.comp_apply, id_eq]
        rw [div_mul_div_cancel₀ (hZ.abs_tail_pos ((1 / 2 : ℝ) * x)).ne']
      rw [zero_mul] at hZ_half
      have hup := hZ_half.add (tendsto_abs_div_comp hZ hZW hhalf); rw [add_zero] at hup
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      have hle := measureReal_setOf_le_add_of_imp (P := P)
        (p := fun ω ↦ x < Z ω + W ω) (q := fun ω ↦ (1 / 2 : ℝ) * x < Z ω)
        (r := fun ω ↦ (1 / 2 : ℝ) * x < |W ω|) fun ω hω ↦ by
          by_cases hW_lt : (1 / 2 : ℝ) * x < |W ω|
          · exact Or.inr hW_lt
          · exact Or.inl (by linarith [(abs_le.mp (not_lt.mp hW_lt)).2])
      rw [← add_div]; exact div_le_div_of_nonneg_right hle (hZ.abs_tail_pos x).le
  have hdiv := hZW_abs.div hsum_abs one_ne_zero; rw [div_one] at hdiv
  refine hdiv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
  dsimp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ (hZ.abs_tail_pos x).ne']

/-- If $X \in \mathrm{RV}(\alpha; p_+, p_-)$ and $Y$ is a.e. measurable with
$\mathbb{P}(|Y| > x) / \mathbb{P}(|X| > x) \to 0$ as $x \to +\infty$ (no independence required),
then $X + Y \in \mathrm{RV}(\alpha; p_+, p_-)$. -/
theorem HasRegularlyVaryingTail.add_of_tendsto_abs_div
    {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} {α pPos pNeg : ℝ}
    (hX : HasRegularlyVaryingTail X P α pPos pNeg) (hY : AEMeasurable Y P)
    (hdom : Tendsto (fun x : ℝ ↦ P.real {ω : Ω | x < |Y ω|} / P.real {ω : Ω | x < |X ω|})
      atTop (𝓝 0)) :
    HasRegularlyVaryingTail (X + Y) P α pPos pNeg := by
  have hP := hX.isProbabilityMeasure
  have habs_div :
      Tendsto (fun x : ℝ ↦ P.real {ω : Ω | x < |X ω + Y ω|} / P.real {ω : Ω | x < |X ω|})
        atTop (𝓝 1) := by
    simpa only [one_mul] using tendsto_div_one_of_squeeze (α := α)
      (f := fun c x ↦ P.real {ω : Ω | c * x < |X ω|})
      (g := fun x ↦ P.real {ω : Ω | x < |X ω + Y ω|})
      (err := fun c x ↦ P.real {ω : Ω | c * x < |Y ω|})
      (fun {c} hc ↦ by simpa only [one_mul] using hX.isRegularlyVarying_abs.tendsto_div hc)
      (fun {c} hc ↦ by simpa only [one_mul] using tendsto_abs_div_comp hX hdom hc)
      ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ by
        simpa only [one_mul] using hX.abs_tail_pos x)
      (fun δ _ ↦ Eventually.of_forall fun x ↦ by
        have hle := measureReal_setOf_le_add_of_imp (P := P)
          (p := fun ω ↦ (1 + δ) * x < |X ω|) (q := fun ω ↦ x < |X ω + Y ω|)
          (r := fun ω ↦ δ * x < |Y ω|) fun ω hω ↦ by
            by_cases hY_lt : δ * x < |Y ω|
            · exact Or.inr hY_lt
            · refine Or.inl ?_
              have htri : |X ω| ≤ |X ω + Y ω| + |Y ω| := by
                calc |X ω| = |(X ω + Y ω) - Y ω| := by ring_nf
                  _ ≤ |X ω + Y ω| + |Y ω| := abs_sub _ _
              linarith [not_lt.mp hY_lt]
        linarith)
      (fun δ _ ↦ Eventually.of_forall fun x ↦ measureReal_setOf_le_add_of_imp (P := P)
        (p := fun ω ↦ x < |X ω + Y ω|) (q := fun ω ↦ (1 - δ) * x < |X ω|)
        (r := fun ω ↦ δ * x < |Y ω|) fun ω hω ↦ by
          by_cases hY_lt : δ * x < |Y ω|
          · exact Or.inr hY_lt
          · exact Or.inl (by linarith [not_lt.mp hY_lt, abs_add_le (X ω) (Y ω)]))
  have hrv_sum : Asymptotics.IsRegularlyVarying
      (fun x : ℝ ↦ P.real {ω : Ω | x < |X ω + Y ω|}) (-α) :=
    hX.isRegularlyVarying_abs.of_isEquivalent
      ((Asymptotics.isEquivalent_iff_tendsto_one hX.isRegularlyVarying_abs.eventually_ne_zero).mpr
        habs_div)
  have hZ_pos : HasRegularlyVaryingTail X P α pPos (1 - pPos) := by
    have hsum : pNeg = 1 - pPos := by linarith [hX.pPos_add_pNeg]
    simpa only [← hsum] using hX
  have hZ_neg : HasRegularlyVaryingTail (fun ω ↦ -X ω) P α pNeg (1 - pNeg) := by
    have hsum : pPos = 1 - pNeg := by linarith [hX.pPos_add_pNeg]
    simpa only [← hsum] using hX.neg
  have hdom_neg : Tendsto (fun x : ℝ ↦
      P.real {ω : Ω | x < |(-Y) ω|} / P.real {ω : Ω | x < |(-X) ω|}) atTop (𝓝 0) := by
    simpa only [Pi.neg_apply, abs_neg] using hdom
  have habs_div_neg : Tendsto (fun x : ℝ ↦
      P.real {ω : Ω | x < |(-X) ω + (-Y) ω|} / P.real {ω : Ω | x < |(-X) ω|}) atTop (𝓝 1) :=
    habs_div.congr fun x ↦ by simp only [Pi.neg_apply, ← neg_add, abs_neg]
  have hneg_lim :
      Tendsto (fun x : ℝ ↦ P.real {ω : Ω | (X + Y) ω < -x} / P.real {ω : Ω | x < |(X + Y) ω|})
        atTop (𝓝 pNeg) := by
    refine (tendsto_lt_div_abs_of_tendsto_abs_div hZ_neg hdom_neg habs_div_neg).congr fun x ↦ ?_
    simp only [Pi.add_apply, Pi.neg_apply, ← neg_add, abs_neg, lt_neg]
  refine hasRegularlyVaryingTail_iff_measureReal.mpr
    ⟨hX.aemeasurable.add hY, hP, hX.alpha_pos, hX.pPos_nonneg, hX.pNeg_nonneg, hX.pPos_add_pNeg,
      hrv_sum, tendsto_lt_div_abs_of_tendsto_abs_div hZ_pos hdom habs_div, hneg_lim⟩

/-- **Additive closure under heavier-tail dominance (no independence required)**: if
$X \in \mathrm{RV}(\alpha; p_{+,1}, p_{-,1})$ and $Y \in \mathrm{RV}(\beta; p_{+,2}, p_{-,2})$
with $\alpha < \beta$, then $X + Y \in \mathrm{RV}(\alpha; p_{+,1}, p_{-,1})$. -/
theorem HasRegularlyVaryingTail.add_of_lt
    {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    {α pPos₁ pNeg₁ β pPos₂ pNeg₂ : ℝ}
    (hX : HasRegularlyVaryingTail X P α pPos₁ pNeg₁)
    (hY : HasRegularlyVaryingTail Y P β pPos₂ pNeg₂) (hαβ : α < β) :
    HasRegularlyVaryingTail (X + Y) P α pPos₁ pNeg₁ :=
  hX.add_of_tendsto_abs_div hY.aemeasurable (hX.tendsto_abs_div_nhds_zero_of_lt hY hαβ)

/-- **Additive closure for independent positive regularly varying random variables**: if $X$ and
$Y$ are independent a.s. positive random variables in $\mathrm{RV}(\alpha; 1, 0)$, then
$X + Y \in \mathrm{RV}(\alpha; 1, 0)$. -/
theorem IndepFun.hasRegularlyVaryingTail_add
    {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} {α : ℝ}
    (hXY : X ⟂ᵢ[P] Y) (hX : HasRegularlyVaryingTail X P α 1 0)
    (hY : HasRegularlyVaryingTail Y P α 1 0)
    (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hY_pos : ∀ᵐ ω ∂P, 0 < Y ω) :
    HasRegularlyVaryingTail (X + Y) P α 1 0 := by
  have hP := hX.isProbabilityMeasure
  have hX0 : (P.map X) (Set.Iic 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iic]
    exact measure_eq_zero_iff_ae_notMem.mpr (hX_pos.mono fun _ hω hle ↦ hω.not_ge hle)
  have hY0 : (P.map Y) (Set.Iic 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hY.aemeasurable measurableSet_Iic]
    exact measure_eq_zero_iff_ae_notMem.mpr (hY_pos.mono fun _ hω hle ↦ hω.not_ge hle)
  refine hasRegularlyVaryingTail_iff.mpr ⟨hX.aemeasurable.add hY.aemeasurable, ?_⟩
  rw [hXY.map_add_eq_map_conv_map₀ hX.aemeasurable hY.aemeasurable]
  exact (hasRegularlyVaryingTail_iff.mp hX).2.conv_of_measure_Iic_zero
    (hasRegularlyVaryingTail_iff.mp hY).2 hX0 hY0

/-! ### 5. Sharpness Obstructions -/

/-- **Dependent cancellation obstruction**: without independence, summing two random variables in
$\mathrm{RV}(2; 1, 0)$ and $\mathrm{RV}(2; 0, 1)$ can yield $X + Y = 0$, which fails to have a
regularly varying tail of any index and balance. -/
theorem exists_hasRegularlyVaryingTail_add_not_hasRegularlyVaryingTail :
    ∃ (X Y : ℝ → ℝ),
      HasRegularlyVaryingTail X (paretoMeasure 1 2) 2 1 0 ∧
      HasRegularlyVaryingTail Y (paretoMeasure 1 2) 2 0 1 ∧
      ¬ ∃ α pPos pNeg, HasRegularlyVaryingTail (X + Y) (paretoMeasure 1 2) α pPos pNeg := by
  have _hprob := isProbabilityMeasure_paretoMeasure zero_lt_one two_pos
  have hX : HasRegularlyVaryingTail id (paretoMeasure 1 2) 2 1 0 :=
    hasRegularlyVaryingTail_iff.mpr ⟨measurable_id.aemeasurable,
      by simpa using hasRegularlyVaryingTail_paretoMeasure zero_lt_one two_pos⟩
  refine ⟨id, -id, hX, hX.neg, ?_⟩
  rintro ⟨α, pPos, pNeg, hsum⟩
  have hpos := hsum.abs_tail_pos 1
  have hempty : {ω : ℝ | (1 : ℝ) < |((id : ℝ → ℝ) + (-id : ℝ → ℝ)) ω|} = ∅ := by ext ω; simp
  rw [hempty, measureReal_empty] at hpos
  exact lt_irrefl 0 hpos

/-- **Independent Feller obstruction (random-variable form)**: even under independence with a
common tail index $\alpha = 2$, if $q_+ = 0$ and two-sided $O$-dominance fails, then
$\mathbb{P}(X + Y > x) / (\mathbb{P}(X > x) + \mathbb{P}(Y > x)) \not\to 1$ as $x \to +\infty$.
-/
theorem exists_indepFun_hasRegularlyVaryingTail_not_tendsto_add_div :
    ∃ (P : Measure (ℝ × ℝ)) (X Y : ℝ × ℝ → ℝ),
      IsProbabilityMeasure P ∧ X ⟂ᵢ[P] Y ∧
      HasRegularlyVaryingTail X P 2 1 0 ∧
      HasRegularlyVaryingTail Y P 2 0 1 ∧
      ¬ Tendsto (fun x : ℝ ↦ P.real {ω : ℝ × ℝ | x < X ω + Y ω} /
        (P.real {ω : ℝ × ℝ | x < X ω} + P.real {ω : ℝ × ℝ | x < Y ω})) atTop (𝓝 1) := by
  obtain ⟨ν, hν, _, hfail⟩ :=
    Measure.exists_hasRegularlyVaryingTail_not_tendsto_conv_Ioi_div_add
  have _hμ_prob := isProbabilityMeasure_paretoMeasure zero_lt_one two_pos
  have _hν_prob := hν.isProbabilityMeasure
  let P : Measure (ℝ × ℝ) := (paretoMeasure 1 2).prod ν
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hfst : HasLaw Prod.fst (paretoMeasure 1 2) P :=
    (measurePreserving_fst (μ := paretoMeasure 1 2) (ν := ν)).hasLaw
  have hsnd : HasLaw Prod.snd ν P :=
    (measurePreserving_snd (μ := paretoMeasure 1 2) (ν := ν)).hasLaw
  have hindep : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] Prod.snd :=
    indepFun_prod measurable_id measurable_id
  have hX : HasRegularlyVaryingTail Prod.fst P 2 1 0 :=
    hfst.hasRegularlyVaryingTail (hasRegularlyVaryingTail_paretoMeasure zero_lt_one two_pos)
  have hY : HasRegularlyVaryingTail Prod.snd P 2 0 1 := hsnd.hasRegularlyVaryingTail hν
  refine ⟨P, Prod.fst, Prod.snd, hP_prob, hindep, hX, hY, ?_⟩
  have heq : (fun x : ℝ ↦ P.real {ω : ℝ × ℝ | x < Prod.fst ω + Prod.snd ω} /
      (P.real {ω : ℝ × ℝ | x < Prod.fst ω} + P.real {ω : ℝ × ℝ | x < Prod.snd ω})) =
      (fun x : ℝ ↦ ((paretoMeasure 1 2) ∗ ν).real (Set.Ioi x) /
        ((paretoMeasure 1 2).real (Set.Ioi x) + ν.real (Set.Ioi x))) := by
    ext x
    have hadd_law : HasLaw (Prod.fst + Prod.snd : ℝ × ℝ → ℝ) ((paretoMeasure 1 2) ∗ ν) P :=
      hindep.hasLaw_add hfst hsnd
    change P.real {ω : ℝ × ℝ | x < (Prod.fst + Prod.snd : ℝ × ℝ → ℝ) ω} /
      (P.real {ω : ℝ × ℝ | x < Prod.fst ω} + P.real {ω : ℝ × ℝ | x < Prod.snd ω}) = _
    rw [← map_measureReal_Ioi hadd_law.aemeasurable x, hadd_law.map_eq,
      ← map_measureReal_Ioi hfst.aemeasurable x, hfst.map_eq,
      ← map_measureReal_Ioi hsnd.aemeasurable x, hsnd.map_eq]
  rwa [heq]

end ProbabilityTheory
