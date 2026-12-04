module

public import PaperLib.InformationTheory.RenyiCapacity.Endpoints
public import PaperLib.InformationTheory.RenyiCapacity.Minimax

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information Radius Representation Across All Extended Rényi Orders

This module completes the minimax information-radius characterization of finite-alphabet Rényi
channel capacity across the entire extended interval $\alpha \in [0, \infty]$:

$$R_\alpha(W) = \min_{q \in \mathrm{PMF}(Y)} \max_{x \in X} D_\alpha(W(\cdot \mid x) \Vert q).$$

While `PaperLib.InformationTheory.RenyiCapacity.Minimax` proves Csiszár's minimax identity for
finite non-unit orders $\alpha \in (0, 1) \cup (1, \infty)$, this module establishes the three
remaining singular and boundary regimes ($\alpha = 1$, $\alpha = \infty$, and $\alpha = 0$) and
assembles the unified identity and output-center attainment theorem across $\alpha \in [0, \infty]$:

1. **Order $\alpha = 1$ (Kemperman's theorem via Topsøe's algebraic identity)**: characterizes
   capacity-achieving input laws $p^* \in \mathrm{PMF}(X)$ by the Karush–Kuhn–Tucker condition
   $D_1(W(\cdot \mid x) \Vert p^* W) \le R_1(W)$ (with equality on $\mathrm{supp}(p^*)$) and proves
   unique output attainment at $q^* = p^* W$.
2. **Order $\alpha = \infty$**: proves unique minimax attainment at
   $q_{\infty, U_X}^*(y) = (\max_x W(y \mid x)) / \sum_{y'} \max_x W(y' \mid x)$.
3. **Order $\alpha = 0$**: connects fractional transversal attainment with the output-support
   maximin formula
   $R_0(W) = -\log \max_{q \in \mathrm{PMF}(Y)} \min_{x \in X} \sum_{y : W(y \mid x) > 0} q(y)$.
4. **Unified Extended-Order Identity**: proves `ofReal_renyiCapacity_eq_iInf_iSup_renyiDiv`,
   `renyiCapacity_eq_toReal_iInf_iSup_renyiDiv`, and `exists_isMinOn_iSup_renyiDiv` for all
   $\alpha \in [0, \infty]$.

## Main declarations

- `InformationTheory.isMaxOn_channelSibsonMutualInfo_one_iff_kkt`: Kemperman's KKT optimality
  criterion at $\alpha = 1$.
- `InformationTheory.isMinOn_iSup_renyiDiv_one_iff_eq_channelOutputPMF`: unique minimax output
  attainment at $q^* = p^* W$ for $\alpha = 1$.
- `InformationTheory.isMinOn_iSup_renyiDiv_top_iff_eq_sibsonInfTiltedPMF`: unique minimax output
  attainment at `sibsonInfTiltedPMF (PMF.uniformFintype X) W` for $\alpha = \infty$.
- `InformationTheory.exists_isMaxOn_iInf_output_zero`,
  `InformationTheory.renyiCapacity_zero_eq_neg_log_iSup_iInf_output`: attainment and logarithmic
  maximin formula $R_0(W) = -\log \max_q \min_x \sum_{y : W(y \mid x) > 0} q(y)$ at $\alpha = 0$.
- `InformationTheory.ofReal_renyiCapacity_eq_iInf_iSup_renyiDiv`,
  `InformationTheory.renyiCapacity_eq_toReal_iInf_iSup_renyiDiv`,
  `InformationTheory.exists_isMinOn_iSup_renyiDiv`: unified information-radius identity and
  output-center attainment across all $\alpha \in [0, \infty]$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

private lemma ennreal_mul_le_cancel_left {c u v : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (h : c * u ≤ c * v) : u ≤ v := by
  calc u = c⁻¹ * (c * u) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    _ ≤ c⁻¹ * (c * v) := mul_le_mul_of_nonneg_left h zero_le
    _ = v := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

/-! ### Universal minimax lower bound across all extended orders -/

section LowerBound

private lemma ofReal_renyiCapacity_le_iSup_renyiDiv {X Y : Type*}
    [Finite X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (α : ℝ≥0∞) (W : DiscreteChannel X Y) (q : PMF Y) :
    ENNReal.ofReal (renyiCapacity α W) ≤
      ⨆ x : X, renyiDiv α (W x).toMeasure q.toMeasure := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let mX : MeasurableSpace X := ⊤
  have _ : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
  rcases isEmpty_or_nonempty X with _ | _
  · simp [renyiCapacity_eq_zero_of_isEmpty]
  · rw [← iSup_pmf_renyiDiv_eq_iSup_input α W q, renyiCapacity_def]
    have hle : ∀ p : PMF X, ENNReal.ofReal (channelSibsonMutualInfo α p W) ≤
        ⨆ p' : PMF X, renyiDiv α (channelJointPMF p' W).toMeasure
          (p'.toMeasure.prod q.toMeasure) := fun p ↦ by
      rw [ofReal_channelSibsonMutualInfo]
      have h1 := sibsonMutualInfo_le_of_isProbabilityMeasure α p.toMeasure
        (discreteChannelToKernel W) q.toMeasure
      rw [compProd_discreteChannelToKernel p W] at h1
      exact h1.trans (le_iSup (fun p' : PMF X ↦ renyiDiv α (channelJointPMF p' W).toMeasure
        (p'.toMeasure.prod q.toMeasure)) p)
    set M : ℝ≥0∞ := ⨆ p' : PMF X, renyiDiv α (channelJointPMF p' W).toMeasure
      (p'.toMeasure.prod q.toMeasure)
    rcases eq_or_ne M ⊤ with hM_top | hM_fin
    · rw [hM_top]
      exact le_top
    · rw [← ENNReal.ofReal_toReal hM_fin]
      refine ENNReal.ofReal_le_ofReal (csSup_le
        ⟨channelSibsonMutualInfo α (PMF.uniformFintype X) W, ⟨PMF.uniformFintype X, rfl⟩⟩ ?_)
      rintro _ ⟨p, rfl⟩
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
        ((hle p).trans_eq (ENNReal.ofReal_toReal hM_fin).symm)

end LowerBound

/-! ### Order-1 Kemperman KKT theorem and output minimax uniqueness -/

section OrderOneRadius

private lemma renyiDiv_one_compProd_prod_eq_sum {X Y : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) (q : PMF Y) :
    renyiDiv 1 (channelJointPMF p W).toMeasure (p.toMeasure.prod q.toMeasure) =
      ∑ x : X, p x * renyiDiv 1 (W x).toMeasure q.toMeasure := by
  rw [renyiDiv_one, ← compProd_discreteChannelToKernel p W, ← Measure.compProd_const,
    TauCeti.klDiv_compProd_right, lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton p x (measurableSet_singleton x),
    discreteChannelToKernel_apply, Kernel.const_apply, renyiDiv_one, mul_comm]

private lemma renyiDiv_one_pmf_eq_ofReal_sum {Y : Type*}
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p q : PMF Y) (hdom : ∀ y : Y, q y = 0 → p y = 0) :
    renyiDiv 1 p.toMeasure q.toMeasure =
      ENNReal.ofReal (∑ y : Y, (p y).toReal * Real.log ((p y).toReal / (q y).toReal)) := by
  have hac : p.toMeasure ≪ q.toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hqy : q.toMeasure {y} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hy)) hs
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] at hqy ⊢
    exact hdom y hqy
  rw [renyiDiv_one, klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr p.toMeasure q.toMeasure) (μ := p.toMeasure) Integrable.of_finite]
  have huniv : q.toMeasure.real Set.univ - p.toMeasure.real Set.univ = 0 := by simp
  have hsum : (∑ y : Y, p.toMeasure.real {y} • llr p.toMeasure q.toMeasure y) =
      ∑ y : Y, (p y).toReal * Real.log ((p y).toReal / (q y).toReal) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hpreal : p.toMeasure.real {y} = (p y).toReal := by
      simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
    have hqreal : q.toMeasure.real {y} = (q y).toReal := by
      simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
    by_cases hqy : q y = 0
    · simp [smul_eq_mul, hpreal, hdom y hqy]
    · have hqne : q.toMeasure {y} ≠ 0 := by
        rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
      simp only [smul_eq_mul]
      rw [Measure.llr_eq_log_real_div_real_singleton p.toMeasure q.toMeasure y hqne
        (measure_ne_top _ _), hpreal, hqreal]
  rw [hsum, add_sub_assoc, huniv, add_zero]

private lemma sub_le_mul_log_div {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * Real.log (p / q) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · linarith
  · have hlog : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos (div_pos hq hp_pos)
    have hinv : Real.log (p / q) = -Real.log (q / p) := by
      rw [← Real.log_inv, inv_div]
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) hp_pos.le
    have hlhs : p * -(q / p - 1) = p - q := by
      have hpne : p ≠ 0 := hp_pos.ne'
      field_simp [hpne]
      ring
    rwa [← hinv, hlhs] at hmul

/-- **Kemperman's Karush–Kuhn–Tucker optimality theorem at order $\alpha = 1$**: an input
distribution `pStar : PMF X` maximizes $p \mapsto I_1(p, W)$ on `PMF X` if and only if every row
`W x` satisfies $D_1(W(\cdot \mid x) \Vert p^* W) \le R_1(W)$, with equality for every
`x ∈ pStar.support`. -/
theorem isMaxOn_channelSibsonMutualInfo_one_iff_kkt {X Y : Type*}
    [Finite X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (W : DiscreteChannel X Y) (pStar : PMF X) :
    IsMaxOn (fun p : PMF X ↦ channelSibsonMutualInfo 1 p W) Set.univ pStar ↔
      (∀ x : X, renyiDiv 1 (W x).toMeasure (channelOutputPMF pStar W).toMeasure ≤
        ENNReal.ofReal (renyiCapacity 1 W)) ∧
      (∀ x ∈ pStar.support, renyiDiv 1 (W x).toMeasure (channelOutputPMF pStar W).toMeasure =
        ENNReal.ofReal (renyiCapacity 1 W)) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ : Nonempty X := pStar.support_nonempty.nonempty
  let mX : MeasurableSpace X := ⊤
  have _ : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
  set qStar : PMF Y := channelOutputPMF pStar W
  have hC_nn : 0 ≤ renyiCapacity 1 W := renyiCapacity_nonneg 1 W
  constructor
  · intro hpStar
    have hIpStar : channelSibsonMutualInfo 1 pStar W = renyiCapacity 1 W := by
      obtain ⟨p₀, _, hp₀_eq⟩ := exists_isMaxOn_channelSibsonMutualInfo_one W
      exact le_antisymm (channelSibsonMutualInfo_le_renyiCapacity 1 pStar W)
        (hp₀_eq ▸ hpStar (mem_univ p₀))
    have hrow_le : ∀ x₀ : X,
        renyiDiv 1 (W x₀).toMeasure qStar.toMeasure ≤ ENNReal.ofReal (renyiCapacity 1 W) := by
      intro x₀
      have hqt_le : ∀ {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1),
          let a : ℝ≥0 := ⟨1 - t, (sub_pos.2 ht1).le⟩
          let b : ℝ≥0 := ⟨t, ht0.le⟩
          have hab : a + b = 1 := by ext; change 1 - t + t = 1; ring
          renyiDiv 1 (W x₀).toMeasure (qStar.mix hab (W x₀)).toMeasure ≤
            ENNReal.ofReal (renyiCapacity 1 W) := by
        intro t ht0 ht1 a b hab
        let pt : PMF X := pStar.mix hab (PMF.pure x₀)
        let qt : PMF Y := qStar.mix hab (W x₀)
        have hqt_eq : channelOutputPMF pt W = qt := by
          dsimp only [pt, qt, qStar]
          rw [channelOutputPMF_mix_left hab, channelOutputPMF_pure]
        have hjoint_le :
            renyiDiv 1 (channelJointPMF pt W).toMeasure (pt.toMeasure.prod qt.toMeasure) ≤
              ENNReal.ofReal (renyiCapacity 1 W) := by
          rw [(renyiDiv_one_compProd_prod_eq_iff pt W qt).2 hqt_eq.symm]
          exact ENNReal.ofReal_le_ofReal (channelSibsonMutualInfo_le_renyiCapacity 1 pt W)
        have hjoint_decomp :
            renyiDiv 1 (channelJointPMF pt W).toMeasure (pt.toMeasure.prod qt.toMeasure) =
              (a : ℝ≥0∞) *
                renyiDiv 1 (channelJointPMF pStar W).toMeasure
                  (pStar.toMeasure.prod qt.toMeasure) +
              (b : ℝ≥0∞) * renyiDiv 1 (W x₀).toMeasure qt.toMeasure := by
          rw [renyiDiv_one_compProd_prod_eq_sum pt W qt,
            renyiDiv_one_compProd_prod_eq_sum pStar W qt]
          have hterm : ∀ x : X,
              pt x * renyiDiv 1 (W x).toMeasure qt.toMeasure =
                (a : ℝ≥0∞) * (pStar x * renyiDiv 1 (W x).toMeasure qt.toMeasure) +
                (b : ℝ≥0∞) * (PMF.pure x₀ x * renyiDiv 1 (W x).toMeasure qt.toMeasure) := by
            intro x
            dsimp only [pt]
            rw [PMF.mix_apply, add_mul, mul_assoc, mul_assoc]
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 2
          rw [Finset.sum_eq_single x₀]
          · simp
          · intro x _ hx
            simp [PMF.pure_apply, hx]
          · intro hx₀
            exact False.elim (hx₀ (Finset.mem_univ x₀))
        have hpStar_ge :
            ENNReal.ofReal (renyiCapacity 1 W) ≤
              renyiDiv 1 (channelJointPMF pStar W).toMeasure
                (pStar.toMeasure.prod qt.toMeasure) := by
          rw [renyiDiv_one_compProd_prod_eq_add, hIpStar]
          exact le_add_self
        have hab_enn : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by exact_mod_cast hab
        have hineq :
            (a : ℝ≥0∞) * ENNReal.ofReal (renyiCapacity 1 W) +
              (b : ℝ≥0∞) * renyiDiv 1 (W x₀).toMeasure qt.toMeasure ≤
            (a : ℝ≥0∞) * ENNReal.ofReal (renyiCapacity 1 W) +
              (b : ℝ≥0∞) * ENNReal.ofReal (renyiCapacity 1 W) := by
          calc (a : ℝ≥0∞) * ENNReal.ofReal (renyiCapacity 1 W) +
                (b : ℝ≥0∞) * renyiDiv 1 (W x₀).toMeasure qt.toMeasure
              ≤ renyiDiv 1 (channelJointPMF pt W).toMeasure (pt.toMeasure.prod qt.toMeasure) := by
                rw [hjoint_decomp]
                exact add_le_add (mul_le_mul_of_nonneg_left hpStar_ge zero_le) le_rfl
            _ ≤ ENNReal.ofReal (renyiCapacity 1 W) := hjoint_le
            _ = ((a : ℝ≥0∞) + (b : ℝ≥0∞)) * ENNReal.ofReal (renyiCapacity 1 W) := by
                rw [hab_enn, one_mul]
            _ = (a : ℝ≥0∞) * ENNReal.ofReal (renyiCapacity 1 W) +
                (b : ℝ≥0∞) * ENNReal.ofReal (renyiCapacity 1 W) := add_mul _ _ _
        have ha_fin : (a : ℝ≥0∞) * ENNReal.ofReal (renyiCapacity 1 W) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
        have hb_mul : (b : ℝ≥0∞) * renyiDiv 1 (W x₀).toMeasure qt.toMeasure ≤
            (b : ℝ≥0∞) * ENNReal.ofReal (renyiCapacity 1 W) :=
          (ENNReal.add_le_add_iff_left ha_fin).1 hineq
        have hb0 : (b : ℝ≥0∞) ≠ 0 :=
          ENNReal.coe_ne_zero.2 fun h ↦ ht0.ne' (congrArg NNReal.toReal h)
        exact ennreal_mul_le_cancel_left hb0 ENNReal.coe_ne_top hb_mul
      have hqt_real_le : ∀ {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1),
          ∑ y : Y, (W x₀ y).toReal *
            Real.log ((W x₀ y).toReal /
              ((1 - t) * (qStar y).toReal + t * (W x₀ y).toReal)) ≤
            renyiCapacity 1 W := by
        intro t ht0 ht1
        let a : ℝ≥0 := ⟨1 - t, (sub_pos.2 ht1).le⟩
        let b : ℝ≥0 := ⟨t, ht0.le⟩
        have hab : a + b = 1 := by ext; change 1 - t + t = 1; ring
        let qt : PMF Y := qStar.mix hab (W x₀)
        have hdom_qt : ∀ y : Y, qt y = 0 → W x₀ y = 0 := by
          intro y hy
          dsimp only [qt] at hy
          rw [PMF.mix_apply, add_eq_zero] at hy
          have hb0 : (b : ℝ≥0∞) ≠ 0 :=
            ENNReal.coe_ne_zero.2 fun h ↦ ht0.ne' (congrArg NNReal.toReal h)
          exact (mul_eq_zero.1 hy.2).resolve_left hb0
        have hqt_toReal : ∀ y : Y,
            (qt y).toReal = (1 - t) * (qStar y).toReal + t * (W x₀ y).toReal := by
          intro y
          dsimp only [qt]
          rw [PMF.mix_apply, ENNReal.toReal_add
            (ENNReal.mul_ne_top ENNReal.coe_ne_top (qStar.apply_ne_top y))
            (ENNReal.mul_ne_top ENNReal.coe_ne_top ((W x₀).apply_ne_top y)),
            ENNReal.toReal_mul, ENNReal.toReal_mul]
          rfl
        have hle : renyiDiv 1 (W x₀).toMeasure qt.toMeasure ≤
            ENNReal.ofReal (renyiCapacity 1 W) := by
          have := @hqt_le t ht0 ht1
          simpa only [qt] using this
        rw [renyiDiv_one_pmf_eq_ofReal_sum (W x₀) qt hdom_qt] at hle
        have hreal := (ENNReal.ofReal_le_ofReal_iff hC_nn).1 hle
        simpa only [hqt_toReal] using hreal
      have hdom : ∀ y : Y, qStar y = 0 → W x₀ y = 0 := by
        classical
        intro y₀ hy₀
        by_contra hW_ne
        have hw₀_pos : 0 < (W x₀ y₀).toReal :=
          ENNReal.toReal_pos hW_ne ((W x₀).apply_ne_top y₀)
        have hw₀_le1 : (W x₀ y₀).toReal ≤ 1 :=
          ENNReal.toReal_mono ENNReal.one_ne_top ((W x₀).coe_le_one y₀)
        let K : ℝ := (renyiCapacity 1 W + 2) / (W x₀ y₀).toReal
        have hK_pos : 0 < K := div_pos (by linarith) hw₀_pos
        let t : ℝ := Real.exp (-K)
        have ht0 : 0 < t := Real.exp_pos (-K)
        have ht1 : t < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hK_pos)
        have hsum_le := hqt_real_le ht0 ht1
        let f : Y → ℝ := fun y ↦ (W x₀ y).toReal *
          Real.log ((W x₀ y).toReal / ((1 - t) * (qStar y).toReal + t * (W x₀ y).toReal))
        have hf_y₀ : f y₀ = renyiCapacity 1 W + 2 := by
          dsimp [f]
          rw [hy₀, ENNReal.toReal_zero, mul_zero, zero_add,
            show (W x₀ y₀).toReal / (t * (W x₀ y₀).toReal) = t⁻¹ by
              have hw := hw₀_pos.ne'; field_simp [hw],
            Real.log_inv]
          dsimp [t, K]
          rw [Real.log_exp, neg_neg, mul_div_cancel₀ _ hw₀_pos.ne']
        have hf_other : ∀ y ∈ Finset.univ.erase y₀,
            (W x₀ y).toReal - ((1 - t) * (qStar y).toReal + t * (W x₀ y).toReal) ≤ f y := by
          intro y _
          dsimp [f]
          set wy : ℝ := (W x₀ y).toReal
          set qy : ℝ := (1 - t) * (qStar y).toReal + t * wy
          have hwy_nn : 0 ≤ wy := ENNReal.toReal_nonneg
          have hqy_nn : 0 ≤ qy := by
            dsimp [qy]
            exact add_nonneg (mul_nonneg (sub_pos.2 ht1).le ENNReal.toReal_nonneg)
              (mul_nonneg ht0.le hwy_nn)
          rcases hwy_nn.eq_or_lt with hwy0 | hwy_pos
          · rw [← hwy0, zero_mul]
            linarith
          · have hqy_pos : 0 < qy :=
              add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.2 ht1).le ENNReal.toReal_nonneg)
                (mul_pos ht0 hwy_pos)
            exact sub_le_mul_log_div hwy_nn hqy_pos
        have herase_sum :
            ∑ y ∈ Finset.univ.erase y₀,
              ((W x₀ y).toReal - ((1 - t) * (qStar y).toReal + t * (W x₀ y).toReal)) =
            -(1 - t) * (W x₀ y₀).toReal := by
          have hW_erase : ∑ y ∈ Finset.univ.erase y₀, (W x₀ y).toReal =
              1 - (W x₀ y₀).toReal := by
            rw [Finset.sum_erase_eq_sub (Finset.mem_univ y₀), (W x₀).sum_toReal_eq_one]
          have hQ_erase : ∑ y ∈ Finset.univ.erase y₀, (qStar y).toReal = 1 := by
            rw [Finset.sum_erase_eq_sub (Finset.mem_univ y₀), qStar.sum_toReal_eq_one,
              hy₀, ENNReal.toReal_zero, sub_zero]
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, hW_erase, hQ_erase]
          ring
        have htotal_ge : renyiCapacity 1 W + 1 ≤ ∑ y : Y, f y := by
          rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ y₀), hf_y₀]
          have herase_ge := herase_sum ▸ Finset.sum_le_sum hf_other
          have hbound : -1 ≤ -(1 - t) * (W x₀ y₀).toReal := by
            nlinarith [ht0, ht1, hw₀_pos, hw₀_le1]
          linarith
        linarith
      rw [renyiDiv_one_pmf_eq_ofReal_sum (W x₀) qStar hdom]
      refine ENNReal.ofReal_le_ofReal ?_
      have hterm_tend : ∀ y : Y, Tendsto (fun t : ℝ ↦
          (W x₀ y).toReal *
            Real.log ((W x₀ y).toReal / ((1 - t) * (qStar y).toReal + t * (W x₀ y).toReal)))
          (𝓝[>] 0)
          (𝓝 ((W x₀ y).toReal * Real.log ((W x₀ y).toReal / (qStar y).toReal))) := by
        intro y
        rcases eq_or_ne (W x₀ y) 0 with hWy0 | hWy_ne
        · simp [hWy0]
        · have hqy_ne : qStar y ≠ 0 := fun hq0 ↦ hWy_ne (hdom y hq0)
          have hqy_pos : 0 < (qStar y).toReal :=
            ENNReal.toReal_pos hqy_ne (qStar.apply_ne_top y)
          have hWy_pos : 0 < (W x₀ y).toReal :=
            ENNReal.toReal_pos hWy_ne ((W x₀).apply_ne_top y)
          have hcont : ContinuousAt (fun t : ℝ ↦ (W x₀ y).toReal *
              Real.log ((W x₀ y).toReal / ((1 - t) * (qStar y).toReal + t * (W x₀ y).toReal)))
              0 := by
            have hden : ContinuousAt (fun t : ℝ ↦
                (1 - t) * (qStar y).toReal + t * (W x₀ y).toReal) 0 := by fun_prop
            have hden0 : (1 - (0 : ℝ)) * (qStar y).toReal + (0 : ℝ) * (W x₀ y).toReal ≠ 0 := by
              simpa using hqy_pos.ne'
            have hdiv : ContinuousAt (fun t : ℝ ↦
                (W x₀ y).toReal / ((1 - t) * (qStar y).toReal + t * (W x₀ y).toReal)) 0 :=
              continuousAt_const.div hden hden0
            have hdiv0 : (W x₀ y).toReal /
                ((1 - (0 : ℝ)) * (qStar y).toReal + (0 : ℝ) * (W x₀ y).toReal) ≠ 0 := by
              simpa using (div_pos hWy_pos hqy_pos).ne'
            exact continuousAt_const.mul (hdiv.log hdiv0)
          simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have htend : ∀ s : Finset Y, Tendsto (fun t : ℝ ↦
          ∑ y ∈ s, (W x₀ y).toReal *
            Real.log ((W x₀ y).toReal / ((1 - t) * (qStar y).toReal + t * (W x₀ y).toReal)))
          (𝓝[>] 0)
          (𝓝 (∑ y ∈ s, (W x₀ y).toReal *
            Real.log ((W x₀ y).toReal / (qStar y).toReal))) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert y s hy ih =>
            simp_rw [Finset.sum_insert hy]
            exact (hterm_tend y).add ih
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          ∑ y : Y, (W x₀ y).toReal *
            Real.log ((W x₀ y).toReal / ((1 - t) * (qStar y).toReal + t * (W x₀ y).toReal)) ≤
            renyiCapacity 1 W :=
        Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ hqt_real_le ht.1 ht.2
      exact le_of_tendsto (htend Finset.univ) hev
    refine ⟨hrow_le, fun x₀ hx₀ ↦ ?_⟩
    have hsum_eq : ∑ x : X, pStar x * renyiDiv 1 (W x).toMeasure qStar.toMeasure =
        ENNReal.ofReal (renyiCapacity 1 W) := by
      rw [← renyiDiv_one_compProd_prod_eq_sum pStar W qStar, ← hIpStar]
      exact (renyiDiv_one_compProd_prod_eq_iff pStar W qStar).2 rfl
    have hD_ne_top : ∀ x : X, renyiDiv 1 (W x).toMeasure qStar.toMeasure ≠ ⊤ := fun x ↦
      ((hrow_le x).trans_lt ENNReal.ofReal_lt_top).ne
    have hreal_le : ∀ x : X,
        (renyiDiv 1 (W x).toMeasure qStar.toMeasure).toReal ≤ renyiCapacity 1 W := fun x ↦ by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hrow_le x)
      rwa [ENNReal.toReal_ofReal hC_nn] at h1
    have hreal_sum : ∑ x : X, (pStar x).toReal *
        (renyiCapacity 1 W - (renyiDiv 1 (W x).toMeasure qStar.toMeasure).toReal) = 0 := by
      have h1 := congrArg ENNReal.toReal hsum_eq
      rw [ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (pStar.apply_ne_top x) (hD_ne_top x),
        ENNReal.toReal_ofReal hC_nn] at h1
      simp_rw [ENNReal.toReal_mul] at h1
      calc ∑ x : X, (pStar x).toReal *
            (renyiCapacity 1 W - (renyiDiv 1 (W x).toMeasure qStar.toMeasure).toReal)
          = (∑ x : X, (pStar x).toReal) * renyiCapacity 1 W -
              ∑ x : X, (pStar x).toReal *
                (renyiDiv 1 (W x).toMeasure qStar.toMeasure).toReal := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = 0 := by rw [pStar.sum_toReal_eq_one, one_mul, h1, sub_self]
    have hzero_x₀ := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 (hreal_le x))).1
      hreal_sum x₀ (Finset.mem_univ x₀)
    have hpx₀_pos : 0 < (pStar x₀).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff pStar x₀).1 hx₀) (pStar.apply_ne_top x₀)
    have hdiff0 : renyiCapacity 1 W -
        (renyiDiv 1 (W x₀).toMeasure qStar.toMeasure).toReal = 0 :=
      (mul_eq_zero.1 hzero_x₀).resolve_left hpx₀_pos.ne'
    have heq_real : (renyiDiv 1 (W x₀).toMeasure qStar.toMeasure).toReal = renyiCapacity 1 W :=
      (sub_eq_zero.1 hdiff0).symm
    rw [← ENNReal.ofReal_toReal (hD_ne_top x₀), heq_real]
  · rintro ⟨_, hsupp_eq⟩
    have hjoint_eq :
        renyiDiv 1 (channelJointPMF pStar W).toMeasure
          (pStar.toMeasure.prod qStar.toMeasure) =
        ENNReal.ofReal (renyiCapacity 1 W) := by
      rw [renyiDiv_one_compProd_prod_eq_sum]
      calc ∑ x : X, pStar x * renyiDiv 1 (W x).toMeasure qStar.toMeasure
          = ∑ x : X, pStar x * ENNReal.ofReal (renyiCapacity 1 W) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : x ∈ pStar.support
            · rw [hsupp_eq x hx]
            · simp [(pStar.apply_eq_zero_iff x).2 hx]
        _ = (∑ x : X, pStar x) * ENNReal.ofReal (renyiCapacity 1 W) := (Finset.sum_mul _ _ _).symm
        _ = ENNReal.ofReal (renyiCapacity 1 W) := by
            rw [(tsum_fintype (fun x : X ↦ pStar x)).symm.trans pStar.tsum_coe, one_mul]
    have hIpStar_enn : ENNReal.ofReal (channelSibsonMutualInfo 1 pStar W) =
        ENNReal.ofReal (renyiCapacity 1 W) :=
      ((renyiDiv_one_compProd_prod_eq_iff pStar W qStar).2 rfl).symm.trans hjoint_eq
    have hIpStar : channelSibsonMutualInfo 1 pStar W = renyiCapacity 1 W :=
      (ENNReal.ofReal_eq_ofReal_iff (channelSibsonMutualInfo_nonneg 1 pStar W) hC_nn).1 hIpStar_enn
    intro p _
    exact (channelSibsonMutualInfo_le_renyiCapacity 1 p W).trans_eq hIpStar.symm

/-- **Unique minimax output center at order $\alpha = 1$**: if `pStar : PMF X` achieves $R_1(W)$,
then `q : PMF Y` minimizes $q' \mapsto \sup_{x \in X} D_1(W(\cdot \mid x) \Vert q')$ if and only if
$q = p^* W$. -/
theorem isMinOn_iSup_renyiDiv_one_iff_eq_channelOutputPMF {X Y : Type*}
    [Finite X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (W : DiscreteChannel X Y) {pStar : PMF X}
    (hpStar : IsMaxOn (fun p : PMF X ↦ channelSibsonMutualInfo 1 p W) Set.univ pStar)
    (q : PMF Y) :
    IsMinOn (fun q' : PMF Y ↦ ⨆ x : X, renyiDiv 1 (W x).toMeasure q'.toMeasure)
      Set.univ q ↔ q = channelOutputPMF pStar W := by
  let _ : Nonempty X := pStar.support_nonempty.nonempty
  let mX : MeasurableSpace X := ⊤
  have _ : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
  have hkkt := (isMaxOn_channelSibsonMutualInfo_one_iff_kkt W pStar).1 hpStar
  have hIpStar : channelSibsonMutualInfo 1 pStar W = renyiCapacity 1 W := by
    obtain ⟨p₀, _, hp₀_eq⟩ := exists_isMaxOn_channelSibsonMutualInfo_one W
    exact le_antisymm (channelSibsonMutualInfo_le_renyiCapacity 1 pStar W)
      (hp₀_eq ▸ hpStar (mem_univ p₀))
  constructor
  · intro hmin
    have hq_le : (⨆ x : X, renyiDiv 1 (W x).toMeasure q.toMeasure) ≤
        ENNReal.ofReal (renyiCapacity 1 W) :=
      (hmin (mem_univ (channelOutputPMF pStar W))).trans (iSup_le hkkt.1)
    have hdiv_le : renyiDiv 1 (channelJointPMF pStar W).toMeasure
        (pStar.toMeasure.prod q.toMeasure) ≤ ENNReal.ofReal (renyiCapacity 1 W) := by
      rw [← iSup_pmf_renyiDiv_eq_iSup_input 1 W q] at hq_le
      exact (le_iSup _ pStar).trans hq_le
    have hdiv_ge : ENNReal.ofReal (renyiCapacity 1 W) ≤
        renyiDiv 1 (channelJointPMF pStar W).toMeasure (pStar.toMeasure.prod q.toMeasure) := by
      rw [renyiDiv_one_compProd_prod_eq_add, hIpStar]
      exact le_add_self
    exact (renyiDiv_one_compProd_prod_eq_iff pStar W q).1
      (hIpStar ▸ le_antisymm hdiv_le hdiv_ge)
  · rintro rfl q' _
    exact (iSup_le hkkt.1).trans (ofReal_renyiCapacity_le_iSup_renyiDiv 1 W q')

end OrderOneRadius

/-! ### Order-∞ unique minimax output center -/

section OrderTopRadius

/-- **Unique minimax output center at order $\alpha = \infty$**: for `Nonempty X`, a distribution
`q : PMF Y` minimizes $q' \mapsto \sup_{x \in X} D_\infty(W(\cdot \mid x) \Vert q')$ if and only
if `q = sibsonInfTiltedPMF (PMF.uniformFintype X) W`, i.e.,
$q(y) = (\max_{x \in X} W(y \mid x)) / \sum_{y' \in Y} \max_{x \in X} W(y' \mid x)$. -/
theorem isMinOn_iSup_renyiDiv_top_iff_eq_sibsonInfTiltedPMF {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (W : DiscreteChannel X Y) (q : PMF Y) :
    IsMinOn (fun q' : PMF Y ↦ ⨆ x : X, renyiDiv ⊤ (W x).toMeasure q'.toMeasure)
      Set.univ q ↔ q = sibsonInfTiltedPMF (PMF.uniformFintype X) W := by
  let mX : MeasurableSpace X := ⊤
  have _ : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
  set uX : PMF X := PMF.uniformFintype X
  set qStar : PMF Y := sibsonInfTiltedPMF uX W
  have huX_cap : channelSibsonMutualInfo ⊤ uX W = renyiCapacity ⊤ W :=
    channelSibsonMutualInfo_top_uniformFintype W
  have hC_nn : 0 ≤ renyiCapacity ⊤ W := renyiCapacity_nonneg ⊤ W
  have hqStar_le : (⨆ x : X, renyiDiv ⊤ (W x).toMeasure qStar.toMeasure) ≤
      ENNReal.ofReal (renyiCapacity ⊤ W) := by
    have hjoint : renyiDiv ⊤ (channelJointPMF uX W).toMeasure
        (uX.toMeasure.prod qStar.toMeasure) = ENNReal.ofReal (renyiCapacity ⊤ W) :=
      huX_cap ▸ (renyiDiv_top_compProd_prod_eq_iff uX W qStar).2 rfl
    refine iSup_le fun x ↦ ?_
    rw [renyiDiv_top, maxDiv_le_ofReal_iff hC_nn, Measure.le_iff]
    intro s _
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [renyiDiv_top] at hjoint
    have hdom := (maxDiv_le_ofReal_iff hC_nn).1 hjoint.le {(x, y)}
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, y)),
      channelJointPMF_apply, _root_.smul_apply, smul_eq_mul,
      ← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      ← mul_left_comm (uX x)] at hdom
    have huX_ne0 : uX x ≠ 0 := by
      rw [PMF.uniformFintype_apply]
      exact (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)).ne'
    have hle := ennreal_mul_le_cancel_left huX_ne0 (uX.apply_ne_top x) hdom
    simpa [_root_.smul_apply, smul_eq_mul,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] using hle
  constructor
  · intro hmin
    have hq_le : (⨆ x : X, renyiDiv ⊤ (W x).toMeasure q.toMeasure) ≤
        ENNReal.ofReal (renyiCapacity ⊤ W) :=
      (hmin (mem_univ qStar)).trans hqStar_le
    have hdiv_le : renyiDiv ⊤ (channelJointPMF uX W).toMeasure
        (uX.toMeasure.prod q.toMeasure) ≤ ENNReal.ofReal (renyiCapacity ⊤ W) := by
      rw [← iSup_pmf_renyiDiv_eq_iSup_input ⊤ W q] at hq_le
      exact (le_iSup _ uX).trans hq_le
    have hdiv_ge : ENNReal.ofReal (renyiCapacity ⊤ W) ≤
        renyiDiv ⊤ (channelJointPMF uX W).toMeasure (uX.toMeasure.prod q.toMeasure) := by
      rw [← huX_cap, ofReal_channelSibsonMutualInfo]
      have h1 := sibsonMutualInfo_le_of_isProbabilityMeasure ⊤ uX.toMeasure
        (discreteChannelToKernel W) q.toMeasure
      rwa [compProd_discreteChannelToKernel uX W] at h1
    exact (renyiDiv_top_compProd_prod_eq_iff uX W q).1
      (huX_cap ▸ le_antisymm hdiv_le hdiv_ge)
  · rintro rfl q' _
    exact hqStar_le.trans (ofReal_renyiCapacity_le_iSup_renyiDiv ⊤ W q')

end OrderTopRadius

/-! ### Order-0 output-support maximin representation and attainment -/

section OrderZeroRadius

private lemma iInf_output_support_le_inv_fractionalTransversalNumber {X Y : Type*}
    [Finite X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) (q : PMF Y) :
    (⨅ x : X, ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), (q y).toReal) ≤
      (fractionalTransversalNumber W)⁻¹ := by
  obtain ⟨v₀, hv₀0, hv₀1, hv₀_sum⟩ := exists_isMinOn_fractionalTransversal W
  have hτ1 : 1 ≤ fractionalTransversalNumber W := by
    calc (1 : ℝ) ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W (Classical.arbitrary X) y), v₀ y :=
          hv₀1 (Classical.arbitrary X)
      _ ≤ ∑ y : Y, v₀ y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ hv₀0 _
      _ = fractionalTransversalNumber W := hv₀_sum
  have hτ_pos : 0 < fractionalTransversalNumber W := lt_of_lt_of_le zero_lt_one hτ1
  set mq : ℝ := ⨅ x : X, ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), (q y).toReal
  have hbdd : BddBelow (Set.range fun x : X ↦
      ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), (q y).toReal) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg⟩
  have hmq_nn : 0 ≤ mq := le_ciInf fun x ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  rcases hmq_nn.eq_or_lt with hmq0 | hmq_pos
  · rw [← hmq0]
    exact inv_nonneg.2 hτ_pos.le
  · let vq : Y → ℝ := fun y ↦ (q y).toReal / mq
    have hvq0 : ∀ y : Y, 0 ≤ vq y := fun y ↦ div_nonneg ENNReal.toReal_nonneg hmq_pos.le
    have hvq1 : ∀ x : X, 1 ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), vq y := fun x ↦ by
      dsimp [vq]
      rw [← Finset.sum_div, one_le_div hmq_pos]
      exact ciInf_le hbdd x
    have hvq_sum : ∑ y : Y, vq y = mq⁻¹ := by
      dsimp [vq]
      rw [← Finset.sum_div, q.sum_toReal_eq_one, one_div]
    have hτ_le : fractionalTransversalNumber W ≤ mq⁻¹ :=
      (fractionalTransversalNumber_le W hvq0 hvq1).trans_eq hvq_sum
    exact (le_inv_comm₀ hmq_pos hτ_pos).2 hτ_le

/-- **Attainment of the order-$0$ output-support maximin objective**: for `Nonempty X`, there
exists `qStar : PMF Y` maximizing
$q \mapsto \inf_{x \in X} \sum_{y : W(y \mid x) > 0} q(y)$ on `PMF Y` with value
$(\tau^*(W))^{-1} = \exp(-R_0(W))$. -/
theorem exists_isMaxOn_iInf_output_zero {X Y : Type*}
    [Finite X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) :
    ∃ qStar : PMF Y,
      IsMaxOn (fun q : PMF Y ↦
        ⨅ x : X, ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), (q y).toReal)
        Set.univ qStar ∧
      (⨅ x : X, ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), (qStar y).toReal) =
        (fractionalTransversalNumber W)⁻¹ := by
  obtain ⟨v, hv0, hv1, hv_sum⟩ := exists_isMinOn_fractionalTransversal W
  have hτ1 : 1 ≤ fractionalTransversalNumber W := by
    calc (1 : ℝ) ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W (Classical.arbitrary X) y), v y :=
          hv1 (Classical.arbitrary X)
      _ ≤ ∑ y : Y, v y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ hv0 _
      _ = fractionalTransversalNumber W := hv_sum
  have hτ_pos : 0 < fractionalTransversalNumber W := lt_of_lt_of_le zero_lt_one hτ1
  let qStar : PMF Y := PMF.ofFintype
    (fun y ↦ ENNReal.ofReal (v y / fractionalTransversalNumber W))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ div_nonneg (hv0 y) hτ_pos.le,
        ← Finset.sum_div, hv_sum, div_self hτ_pos.ne', ENNReal.ofReal_one])
  have hqStar_toReal : ∀ y : Y, (qStar y).toReal = v y / fractionalTransversalNumber W := by
    intro y
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (hv0 y) hτ_pos.le)]
  have hqStar_ge : (fractionalTransversalNumber W)⁻¹ ≤
      ⨅ x : X, ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), (qStar y).toReal := by
    refine le_ciInf fun x ↦ ?_
    simp_rw [hqStar_toReal]
    rw [← Finset.sum_div, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (hv1 x) hτ_pos.le
  have hqStar_eq :
      (⨅ x : X, ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), (qStar y).toReal) =
        (fractionalTransversalNumber W)⁻¹ :=
    le_antisymm (iInf_output_support_le_inv_fractionalTransversalNumber W qStar) hqStar_ge
  refine ⟨qStar, fun q _ ↦ ?_, hqStar_eq⟩
  exact (iInf_output_support_le_inv_fractionalTransversalNumber W q).trans_eq hqStar_eq.symm

/-- **Output-support maximin formula for order-$0$ Rényi channel capacity**: for `Nonempty X`,
$$R_0(W) = -\log \sup_{q \in \mathrm{PMF}(Y)} \inf_{x \in X}
  \sum_{y \in Y : W(y \mid x) > 0} q(y).$$ -/
theorem renyiCapacity_zero_eq_neg_log_iSup_iInf_output {X Y : Type*}
    [Finite X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) :
    renyiCapacity 0 W =
      -Real.log (⨆ q : PMF Y, ⨅ x : X,
        ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), (q y).toReal) := by
  let _ : Nonempty Y := (W (Classical.arbitrary X)).support_nonempty.nonempty
  let _ : Nonempty (PMF Y) := ⟨PMF.uniformFintype Y⟩
  obtain ⟨qStar, hmax, hqStar_eq⟩ := exists_isMaxOn_iInf_output_zero W
  have hbdd : BddAbove (Set.range fun q : PMF Y ↦
      ⨅ x : X, ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), (q y).toReal) :=
    ⟨(fractionalTransversalNumber W)⁻¹,
      Set.forall_mem_range.2 (iInf_output_support_le_inv_fractionalTransversalNumber W)⟩
  have hsup_eq : (⨆ q : PMF Y, ⨅ x : X,
      ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), (q y).toReal) =
      (fractionalTransversalNumber W)⁻¹ :=
    le_antisymm
      (ciSup_le fun q ↦ (hmax (mem_univ q)).trans_eq hqStar_eq)
      (hqStar_eq ▸ le_ciSup hbdd qStar)
  rw [hsup_eq, Real.log_inv, neg_neg, renyiCapacity_zero_eq_log_fractionalTransversalNumber]

end OrderZeroRadius

/-! ### Unified extended-order information radius identity and attainment -/

section UnifiedInformationRadius

/-- **Attainment of the Rényi information radius across all extended orders**: for every
`α : ℝ≥0∞` and `Nonempty X`, there exists an output center `qStar : PMF Y` minimizing
$q \mapsto \sup_{x \in X} D_\alpha(W(\cdot \mid x) \Vert q)$ on `PMF Y` with value
`ENNReal.ofReal (renyiCapacity α W)`. -/
theorem exists_isMinOn_iSup_renyiDiv {X Y : Type*}
    [Finite X] [Nonempty X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (α : ℝ≥0∞) (W : DiscreteChannel X Y) :
    ∃ qStar : PMF Y,
      IsMinOn (fun q : PMF Y ↦ ⨆ x : X, renyiDiv α (W x).toMeasure q.toMeasure)
        Set.univ qStar ∧
      (⨆ x : X, renyiDiv α (W x).toMeasure qStar.toMeasure) =
        ENNReal.ofReal (renyiCapacity α W) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  have hmin_of_le : ∀ (qStar : PMF Y),
      (⨆ x : X, renyiDiv α (W x).toMeasure qStar.toMeasure) ≤
        ENNReal.ofReal (renyiCapacity α W) →
      IsMinOn (fun q : PMF Y ↦ ⨆ x : X, renyiDiv α (W x).toMeasure q.toMeasure)
        Set.univ qStar ∧
      (⨆ x : X, renyiDiv α (W x).toMeasure qStar.toMeasure) =
        ENNReal.ofReal (renyiCapacity α W) := by
    intro qStar hle
    exact ⟨fun q _ ↦ hle.trans (ofReal_renyiCapacity_le_iSup_renyiDiv α W q),
      le_antisymm hle (ofReal_renyiCapacity_le_iSup_renyiDiv α W qStar)⟩
  by_cases h0 : α = 0
  · subst h0
    obtain ⟨qStar, _, hqStar_eq⟩ := exists_isMaxOn_iInf_output_zero W
    refine ⟨qStar, hmin_of_le qStar (iSup_le fun x ↦ ?_)⟩
    have hτ1 : 1 ≤ fractionalTransversalNumber W := by
      obtain ⟨v₀, hv₀0, hv₀1, hv₀_sum⟩ := exists_isMinOn_fractionalTransversal W
      calc (1 : ℝ) ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), v₀ y := hv₀1 x
        _ ≤ ∑ y : Y, v₀ y :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ hv₀0 _
        _ = fractionalTransversalNumber W := hv₀_sum
    have hτ_pos : 0 < fractionalTransversalNumber W := lt_of_lt_of_le zero_lt_one hτ1
    have hbdd : BddBelow (Set.range fun x' : X ↦
        ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x' y), (qStar y).toReal) :=
      ⟨0, by rintro _ ⟨x', rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg⟩
    have hsum_ge : (fractionalTransversalNumber W)⁻¹ ≤
        ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), (qStar y).toReal :=
      hqStar_eq ▸ ciInf_le hbdd x
    have hsum_pos : 0 < ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), (qStar y).toReal :=
      (inv_pos.2 hτ_pos).trans_le hsum_ge
    have hhell : hellingerIntegral 0 (W x).toMeasure qStar.toMeasure =
        ENNReal.ofReal (∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), (qStar y).toReal) := by
      rw [hellingerIntegral_zero_fintype,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
      simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact Finset.sum_congr rfl fun y _ ↦ (ENNReal.ofReal_toReal (qStar.apply_ne_top y)).symm
    rw [renyiDiv_zero, hhell, ENNReal.log_ofReal_of_pos hsum_pos, ← EReal.coe_neg,
      EReal.real_coe_toENNReal, renyiCapacity_zero_eq_log_fractionalTransversalNumber]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog := Real.log_le_log (inv_pos.2 hτ_pos) hsum_ge
    rw [Real.log_inv] at hlog
    linarith
  by_cases h1 : α = 1
  · subst h1
    obtain ⟨pStar, hpStar, _⟩ := exists_isMaxOn_channelSibsonMutualInfo_one W
    have hkkt := (isMaxOn_channelSibsonMutualInfo_one_iff_kkt W pStar).1 hpStar
    exact ⟨channelOutputPMF pStar W, hmin_of_le (channelOutputPMF pStar W) (iSup_le hkkt.1)⟩
  by_cases htop : α = ⊤
  · subst htop
    let qStar : PMF Y := sibsonInfTiltedPMF (PMF.uniformFintype X) W
    have hmin : IsMinOn (fun q : PMF Y ↦ ⨆ x : X, renyiDiv ⊤ (W x).toMeasure q.toMeasure)
        Set.univ qStar :=
      (isMinOn_iSup_renyiDiv_top_iff_eq_sibsonInfTiltedPMF W qStar).2 rfl
    refine ⟨qStar, hmin, le_antisymm ?_ (ofReal_renyiCapacity_le_iSup_renyiDiv ⊤ W qStar)⟩
    let mX : MeasurableSpace X := ⊤
    have _ : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
    set uX : PMF X := PMF.uniformFintype X
    have hjoint : renyiDiv ⊤ (channelJointPMF uX W).toMeasure
        (uX.toMeasure.prod qStar.toMeasure) = ENNReal.ofReal (renyiCapacity ⊤ W) :=
      (channelSibsonMutualInfo_top_uniformFintype W) ▸
        (renyiDiv_top_compProd_prod_eq_iff uX W qStar).2 rfl
    have hC_nn : 0 ≤ renyiCapacity ⊤ W := renyiCapacity_nonneg ⊤ W
    refine iSup_le fun x ↦ ?_
    rw [renyiDiv_top, maxDiv_le_ofReal_iff hC_nn, Measure.le_iff]
    intro s _
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [renyiDiv_top] at hjoint
    have hdom := (maxDiv_le_ofReal_iff hC_nn).1 hjoint.le {(x, y)}
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, y)),
      channelJointPMF_apply, _root_.smul_apply, smul_eq_mul,
      ← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      ← mul_left_comm (uX x)] at hdom
    have huX_ne0 : uX x ≠ 0 := by
      rw [PMF.uniformFintype_apply]
      exact (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)).ne'
    have hle := ennreal_mul_le_cancel_left huX_ne0 (uX.apply_ne_top x) hdom
    simpa [_root_.smul_apply, smul_eq_mul,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] using hle
  have hr₀ : 0 < α.toReal := ENNReal.toReal_pos h0 htop
  have hr₁ : α.toReal ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff α).1 h)
  have hα_eq : ENNReal.ofReal α.toReal = α := ENNReal.ofReal_toReal htop
  obtain ⟨pStar, hpStar, _⟩ := exists_isMaxOn_channelSibsonMutualInfo_of_pos hr₀ hr₁ W
  have hkkt := (isMaxOn_channelSibsonMutualInfo_iff_kkt hr₀ hr₁ W pStar).1 hpStar
  refine ⟨sibsonTiltedPMF α.toReal pStar W,
    hmin_of_le (sibsonTiltedPMF α.toReal pStar W) (iSup_le fun x ↦ ?_)⟩
  simpa only [hα_eq] using hkkt.1 x

/-- **Csiszár–Sibson information radius identity for all extended orders $\alpha \in [0, \infty]$**:
for `Nonempty X`,
$$\mathrm{ofReal}(R_\alpha(W)) =
  \inf_{q \in \mathrm{PMF}(Y)} \sup_{x \in X} D_\alpha(W(\cdot \mid x) \Vert q).$$ -/
theorem ofReal_renyiCapacity_eq_iInf_iSup_renyiDiv {X Y : Type*}
    [Finite X] [Nonempty X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (α : ℝ≥0∞) (W : DiscreteChannel X Y) :
    ENNReal.ofReal (renyiCapacity α W) =
      ⨅ q : PMF Y, ⨆ x : X, renyiDiv α (W x).toMeasure q.toMeasure := by
  obtain ⟨qStar, _, hqStar⟩ := exists_isMinOn_iSup_renyiDiv α W
  exact le_antisymm (le_iInf (ofReal_renyiCapacity_le_iSup_renyiDiv α W))
    ((iInf_le _ qStar).trans_eq hqStar)

/-- **Real-valued Rényi information radius identity across all extended orders**: for `Nonempty X`,
$$R_\alpha(W) = \Big(\inf_{q \in \mathrm{PMF}(Y)}
  \sup_{x \in X} D_\alpha(W(\cdot \mid x) \Vert q)\Big)^{\mathrm{toReal}}.$$ -/
theorem renyiCapacity_eq_toReal_iInf_iSup_renyiDiv {X Y : Type*}
    [Finite X] [Nonempty X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (α : ℝ≥0∞) (W : DiscreteChannel X Y) :
    renyiCapacity α W =
      (⨅ q : PMF Y, ⨆ x : X, renyiDiv α (W x).toMeasure q.toMeasure).toReal := by
  rw [← ofReal_renyiCapacity_eq_iInf_iSup_renyiDiv,
    ENNReal.toReal_ofReal (renyiCapacity_nonneg α W)]

end UnifiedInformationRadius

end InformationTheory

end
