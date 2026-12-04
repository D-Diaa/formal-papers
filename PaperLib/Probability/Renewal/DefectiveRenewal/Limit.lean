/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Renewal.DefectiveRenewal.Kernel

import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.IntervalLimit

/-!
# Feller's Defective Renewal Limit Theorems and Exponential Specializations

Building on `PaperLib.Probability.Renewal.DefectiveRenewal.Kernel`, this module establishes
Feller's exact defective renewal convolution identity, open- and closed-tail defective renewal
asymptotics and compound geometric tail limits for compactly supported inter-arrival laws on
`[0, Q]`, and unconditional defective renewal and compound geometric tail limits for i.i.d.
`expMeasure r` waiting times without compact-support truncation. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Exact defective renewal identity and compact-support Feller limits**: telescoping convolution
   identity against the Esscher-tilted renewal measure `U^\sharp`, open- and closed-tail defective
   renewal limits `exp (κ(μ, p) * t) * ∑' n, (1 - p) * p ^ n * P(S_n > t) → c_2(μ, p)`, and
   compound geometric tail asymptotics `exp (κ(μ, p) * u) * P(S_Y ≥ u) → c_3(μ, p, c)` for
   eventually geometric count laws.
2. **Unconditional exponential specializations**: closed forms `c_2(Exp(r), p) = p`,
   `c_3(Exp(r), p, c) = c * p / (1 - p)`, and `z_{Exp(r), p}(x) = p * exp (-(p * r * x))`,
   together with unconditional open-tail, closed-tail, and compound geometric tail limits for
   i.i.d. `expMeasure r` waiting times.

## Main definitions

None (this module builds on the Cramér–Esscher and defective renewal carriers in
`PaperLib.Probability.Renewal.DefectiveRenewal.Kernel`).

## Main results

* `PaperLib.ProbabilityTheory.exp_mul_tsum_arrival_gt_eq_renewalConv`,
  `PaperLib.ProbabilityTheory.exp_mul_tsum_arrival_gt_eq_setIntegral_renewalMeasure`: exact
  Esscher-tilted renewal convolution representation of the rescaled defective arrival tail.
* `PaperLib.ProbabilityTheory.tendsto_exp_mul_tsum_arrival_gt`,
  `PaperLib.ProbabilityTheory.tendsto_exp_mul_tsum_arrival_gt_real`,
  `PaperLib.ProbabilityTheory.tendsto_exp_mul_tsum_arrival_ge`,
  `PaperLib.ProbabilityTheory.tendsto_exp_mul_tsum_arrival_ge_real`,
  `PaperLib.ProbabilityTheory.tendsto_exp_mul_measureReal_le_compoundRandomSum`: Feller defective
  renewal and compound geometric tail limit theorems on `[0, Q]`.
* `PaperLib.ProbabilityTheory.defectiveRenewalConst_expMeasure`,
  `PaperLib.ProbabilityTheory.geomRenewalConst_expMeasure`,
  `PaperLib.ProbabilityTheory.defectiveRenewalKernel_expMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_exp_mul_tsum_arrival_gt_of_expMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_exp_mul_tsum_arrival_ge_of_expMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_exp_mul_measureReal_le_compoundRandomSum_of_expMeasure`:
  unconditional exponential closed forms and defective renewal / compound geometric tail limits.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications, Vol. II* (1971), 2nd
  ed., John Wiley & Sons, Chapter XI.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Probability
  Theory and Stochastic Modelling **99**, Springer Nature Switzerland, Chapters 5 and 10,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

renewal theory, defective renewal, Cramér-Esscher tilting, compound geometric sum, exponential law
-/

public section

open MeasureTheory Set Filter
open TauCeti.Probability
open PaperLib.Probability.Renewal
open _root_.ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Exact defective renewal identity and compact-support Feller limits -/

private lemma measureReal_preimage_arrival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure ℝ≥0} {T : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P) (hlaw : ∀ n, HasLaw (T n) F P)
    {s : Set ℝ≥0} (hs : MeasurableSet s) (n : ℕ) :
    P.real (arrival T n ⁻¹' s) = (F.convolutionPower n).real s := by
  have hSn : HasLaw (arrival T n) (F.convolutionPower n) P := by
    simpa [(hlaw 0).map_eq] using hasLaw_arrival hindep (fun k ↦ (hlaw k).identDistrib (hlaw 0)) n
  rw [measureReal_def, ← Measure.map_apply (measurable_arrival hT n) hs, hSn.map_eq,
    ← measureReal_def]

private lemma tendsto_exp_mul_tsum_arrival_real_of_nnreal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0}
    {κ p L : ℝ} {Rnn : ℝ≥0 → ℝ≥0 → Prop} {Rr : ℝ → ℝ → Prop}
    (hR : ∀ a b : ℝ≥0, Rr (a : ℝ) (b : ℝ) ↔ Rnn a b)
    (h : Tendsto (fun t : ℝ≥0 ↦ Real.exp (κ * (t : ℝ)) *
      ∑' n : ℕ, (1 - p) * p ^ n * P.real {ω | Rnn t (arrival T n ω)}) atTop (𝓝 L)) :
    Tendsto (fun t : ℝ ↦ Real.exp (κ * t) *
      ∑' n : ℕ, (1 - p) * p ^ n * P.real {ω | Rr t (arrival T n ω : ℝ)}) atTop (𝓝 L) := by
  refine (h.comp Real.tendsto_toNNReal_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply]
  have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
  conv_rhs => rw [← hcoe]
  simp_rw [hR]

private lemma tsum_defective_telescoping {p : ℝ} (hp : p ∈ Ioo 0 1) {a : ℕ → ℝ}
    (ha0 : a 0 = 0) (ha_bd : ∀ n, |a n| ≤ 1) :
    (∑' n : ℕ, (1 - p) * p ^ n * a n) = ∑' n : ℕ, p ^ (n + 1) * (a (n + 1) - a n) := by
  have hsum1 : Summable fun n : ℕ ↦ p ^ n * a n :=
    .of_norm_bounded (summable_geometric_of_lt_one hp.1.le hp.2) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hp.1 n)]
      exact mul_le_of_le_one_right (pow_nonneg hp.1.le n) (ha_bd n)
  have hsum2 : Summable fun n : ℕ ↦ p ^ (n + 1) * a (n + 1) := (summable_nat_add_iff 1).2 hsum1
  have hsum3 : Summable fun n : ℕ ↦ p ^ (n + 1) * a n := by
    simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hsum1.mul_left p
  have hshift := hsum1.tsum_eq_zero_add
  rw [pow_zero, one_mul, ha0, zero_add] at hshift
  calc (∑' n : ℕ, (1 - p) * p ^ n * a n)
      = (1 - p) * ∑' n : ℕ, p ^ n * a n := by
        rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
    _ = (∑' n : ℕ, p ^ (n + 1) * a (n + 1)) - p * ∑' n : ℕ, p ^ n * a n := by
        rw [← hshift]; ring
    _ = (∑' n : ℕ, p ^ (n + 1) * a (n + 1)) - ∑' n : ℕ, p ^ (n + 1) * a n := by
        rw [← tsum_mul_left]; congr 2; ext n; rw [pow_succ]; ring
    _ = ∑' n : ℕ, p ^ (n + 1) * (a (n + 1) - a n) := by
        rw [← hsum2.tsum_sub hsum3]; exact tsum_congr fun n ↦ by ring

private lemma exp_mul_tsum_arrival_gt_eq_renewalConv_of_ne_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} (hp : p ∈ Ioo 0 1)
    {T : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) F P) {t : ℝ≥0}
    (hU_fin : (F.esscherTiltNNReal p).renewalMeasure (Iic t) ≠ ∞) :
    Real.exp (cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p * (t : ℝ)) *
        ∑' n : ℕ, (1 - p) * p ^ n * P.real {ω | t < arrival T n ω} =
      renewalConv (fun u : ℝ≥0 ↦ (F.map ((↑) : ℝ≥0 → ℝ)).defectiveRenewalKernel p (u : ℝ))
        (F.esscherTiltNNReal p).renewalMeasure t := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hp0 : 0 < p := hp.1
  set μ := F.map ((↑) : ℝ≥0 → ℝ)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_coe_nnreal_real.aemeasurable).2 inferInstance
  set κ := cramerExponent μ p
  let z : ℝ≥0 → ℝ := fun u ↦ μ.defectiveRenewalKernel p (u : ℝ)
  -- Step 1: Bound `|z s|` on `[0, t]` and expand `renewalConv` over convolution powers.
  have hz_bd : ∀ s ≤ t, |z s| ≤ p * max 1 (Real.exp (κ * (t : ℝ))) := fun s hs ↦ by
    rw [show z s = p * Real.exp (κ * (s : ℝ)) * μ.real (Ioi (s : ℝ)) from
      μ.defectiveRenewalKernel_of_nonneg p s.coe_nonneg,
      abs_mul, abs_mul, abs_of_pos hp0, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg measureReal_nonneg]
    have hexp_le : Real.exp (κ * (s : ℝ)) ≤ max 1 (Real.exp (κ * (t : ℝ))) := by
      rcases le_or_gt 0 κ with hκ | hκ
      · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs) hκ)).trans
          (le_max_right _ _)
      · exact (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hκ.le s.coe_nonneg)).trans
          (le_max_left _ _)
    simpa [mul_one] using mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hp0.le)
      (measureReal_le_one (μ := μ) (s := Ioi (s : ℝ))) measureReal_nonneg (by positivity)
  rw [renewalConv_renewalMeasure (h := z)
    ((Measure.measurable_defectiveRenewalKernel μ p).comp measurable_coe_nnreal_real) hz_bd hU_fin]
  -- Step 2: Evaluate each convolution-power term using arrival-epoch tail probabilities.
  have hP_tail (k : ℕ) :
      P.real {ω | t < arrival T k ω} = 1 - (F.convolutionPower k).real (Iic t) := by
    rw [show {ω | t < arrival T k ω} = arrival T k ⁻¹' Ioi t from rfl,
      measureReal_preimage_arrival hT hindep hlaw measurableSet_Ioi k, ← compl_Iic,
      probReal_compl_eq_one_sub measurableSet_Iic]
  have hterm (n : ℕ) : renewalConv z ((F.esscherTiltNNReal p).convolutionPower n) t =
      Real.exp (κ * (t : ℝ)) *
        (p ^ (n + 1) * (P.real {ω | t < arrival T (n + 1) ω} -
          P.real {ω | t < arrival T n ω})) := by
    rw [Measure.renewalConv_defectiveRenewalKernel_convolutionPower hp0 n t,
      hP_tail n, hP_tail (n + 1)]
    ring
  -- Step 3: Telescope the resulting defective renewal series.
  simp_rw [hterm]
  rw [tsum_mul_left]
  exact congrArg _ (tsum_defective_telescoping hp (by simp [arrival_zero]) fun n ↦ by
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

private lemma exp_mul_tsum_arrival_ge_sub_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} (hp : p ∈ Ioo 0 1)
    {T : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) F P)
    (hU_fin : ∀ t : ℝ≥0, (F.esscherTiltNNReal p).renewalMeasure (Iic t) ≠ ∞) (t : ℝ≥0) :
    Real.exp (cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p * (t : ℝ)) *
        ∑' n : ℕ, (1 - p) * p ^ n * P.real {ω | t ≤ arrival T n ω} -
      Real.exp (cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p * (t : ℝ)) *
        ∑' n : ℕ, (1 - p) * p ^ n * P.real {ω | t < arrival T n ω} =
      (1 - p) * (F.esscherTiltNNReal p).renewalMeasure.real {t} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set κ := cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p
  have hp0 : 0 < p := hp.1
  have hp1 : 0 < 1 - p := sub_pos.2 hp.2
  have hbd_sum {E : ℕ → Set Ω} : Summable fun n : ℕ ↦ (1 - p) * p ^ n * P.real (E n) :=
    .of_norm_bounded ((summable_geometric_of_lt_one hp0.le hp.2).mul_left (1 - p)) fun n ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) measureReal_le_one
  have hU_sing : (F.esscherTiltNNReal p).renewalMeasure.real {t} =
      ∑' n : ℕ, ((F.esscherTiltNNReal p).convolutionPower n).real {t} := by
    have hne : (F.esscherTiltNNReal p).renewalMeasure {t} ≠ ∞ :=
      ne_top_of_le_ne_top (hU_fin t) (measure_mono (singleton_subset_iff.2 le_rfl))
    rw [measureReal_def, (F.esscherTiltNNReal p).renewalMeasure_apply,
      ENNReal.tsum_toReal_eq fun n ↦ ne_top_of_le_ne_top hne
        ((F.esscherTiltNNReal p).convolutionPower_le_renewalMeasure n _)]
    rfl
  rw [← mul_sub, ← hbd_sum.tsum_sub hbd_sum, ← tsum_mul_left, hU_sing, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hdiff : P.real {ω | t ≤ arrival T n ω} - P.real {ω | t < arrival T n ω} =
      (F.convolutionPower n).real {t} := by
    have hunion : {ω | t < arrival T n ω} ∪ {ω | arrival T n ω = t} = {ω | t ≤ arrival T n ω} := by
      ext ω; simp [le_iff_lt_or_eq, eq_comm, or_comm]
    have hdisj : Disjoint {ω | t < arrival T n ω} {ω | arrival T n ω = t} :=
      disjoint_left.2 fun _ (h1 : t < _) (h2 : _ = t) ↦ h1.ne' h2
    have hadd : P.real {ω | t ≤ arrival T n ω} =
        P.real {ω | t < arrival T n ω} + P.real (arrival T n ⁻¹' {t}) := by
      rw [← hunion, measureReal_union hdisj ((measurable_arrival hT n) (measurableSet_singleton t))]
      rfl
    rw [hadd, measureReal_preimage_arrival hT hindep hlaw (measurableSet_singleton t) n]
    ring
  have hFs_sing : ((F.esscherTiltNNReal p).convolutionPower n).real {t} =
      p ^ n * Real.exp (κ * (t : ℝ)) * (F.convolutionPower n).real {t} := by
    rw [measureReal_def, Measure.convolutionPower_esscherTiltNNReal F hp0.le n,
      withDensity_apply _ (measurableSet_singleton t), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ← measureReal_def, mul_comm]
  rw [hFs_sing]
  linear_combination Real.exp (κ * (t : ℝ)) * (1 - p) * p ^ n * hdiff

private lemma tendsto_renewalMeasure_real_singleton_zero
    {U : Measure ℝ≥0} [IsLocallyFiniteMeasure U] {r : ℝ}
    (hlim : ∀ d : ℝ≥0, Tendsto (fun t : ℝ≥0 ↦ U.real (Ioc t (t + d))) atTop (𝓝 (r * d))) :
    Tendsto (fun t : ℝ≥0 ↦ U.real {t}) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le measureReal_nonneg,
    fun b hb ↦ ?_⟩
  have hM : 0 < max r 1 := zero_lt_one.trans_le (le_max_right _ _)
  set ε : ℝ≥0 := ⟨b / (2 * max r 1), by positivity⟩
  have hε : 0 < ε := NNReal.coe_pos.1 (show (0 : ℝ) < b / (2 * max r 1) by positivity)
  have hrε : r * (ε : ℝ) < b := by
    have hle : r * (ε : ℝ) ≤ max r 1 * (b / (2 * max r 1)) :=
      mul_le_mul_of_nonneg_right (le_max_left r 1) ε.coe_nonneg
    have heq : max r 1 * (b / (2 * max r 1)) = b / 2 := by field_simp [hM.ne']
    linarith
  have hIoc : Tendsto (fun t : ℝ≥0 ↦ U.real (Ioc (t - ε) t)) atTop (𝓝 (r * ε)) := by
    simpa using U.tendsto_measureReal_Ioc_sub_of_tendsto_measureReal_Ioc hlim 0 ε bot_le
  filter_upwards [hIoc.eventually_lt_const hrε, eventually_ge_atTop ε] with t ht htε
  have hfin : U (Ioc (t - ε) t) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_Iic_lt_top (μ := U) (a := t)).ne (measure_mono Ioc_subset_Iic_self)
  exact (measureReal_mono (s₁ := {t}) (s₂ := Ioc (t - ε) t)
    (singleton_subset_iff.2 ⟨tsub_lt_self (hε.trans_le htε) hε, le_rfl⟩) hfin).trans_lt ht

private lemma tendsto_exp_mul_tsum_arrival_ge_of_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p r L : ℝ} (hp : p ∈ Ioo 0 1)
    [IsProbabilityMeasure (F.esscherTiltNNReal p)]
    (hFs_zero : (F.esscherTiltNNReal p) {0} < 1)
    {T : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) F P)
    (hlim : ∀ d : ℝ≥0, Tendsto (fun t : ℝ≥0 ↦
      (F.esscherTiltNNReal p).renewalMeasure.real (Ioc t (t + d))) atTop (𝓝 (r * d)))
    (hopen : Tendsto (fun t : ℝ≥0 ↦
      Real.exp (cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p * (t : ℝ)) *
        ∑' n : ℕ, (1 - p) * p ^ n * P.real {ω | t < arrival T n ω}) atTop (𝓝 L)) :
    Tendsto (fun t : ℝ≥0 ↦
      Real.exp (cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p * (t : ℝ)) *
        ∑' n : ℕ, (1 - p) * p ^ n * P.real {ω | t ≤ arrival T n ω}) atTop (𝓝 L) := by
  have : IsLocallyFiniteMeasure (F.esscherTiltNNReal p).renewalMeasure :=
    (F.esscherTiltNNReal p).isLocallyFiniteMeasure_renewalMeasure hFs_zero
  have hsing : Tendsto (fun t : ℝ≥0 ↦
      (1 - p) * (F.esscherTiltNNReal p).renewalMeasure.real {t}) atTop (𝓝 0) := by
    simpa using (tendsto_renewalMeasure_real_singleton_zero hlim).const_mul (1 - p)
  have hsum := hopen.add hsing
  rw [add_zero] at hsum
  refine hsum.congr fun t ↦ ?_
  have hdiff := exp_mul_tsum_arrival_ge_sub_gt hp hT hindep hlaw
    (fun u ↦ ((F.esscherTiltNNReal p).renewalMeasure_Iic_lt_top hFs_zero u).ne) t
  linarith

private lemma tendsto_compound_tail_of_closed_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T n))
    {κ p c L : ℝ} (hp : p ∈ Ioo 0 1) {k₀ : ℕ} {Y : Ω → ℕ} (hY : Measurable Y)
    (hindep : ∀ n, IndepFun Y (arrival T n) P)
    (hY_geom : ∀ n ≥ k₀, P.real {ω | Y ω = n} = c * p ^ n)
    (hvanish : ∀ n < k₀, ∃ B : ℝ, ∀ u ≥ B, P.real {ω | u ≤ (arrival T n ω : ℝ)} = 0)
    (hclosed : Tendsto (fun u : ℝ ↦ Real.exp (κ * u) *
      ∑' n : ℕ, (1 - p) * p ^ n * P.real {ω | u ≤ (arrival T n ω : ℝ)}) atTop (𝓝 L)) :
    Tendsto (fun u : ℝ ↦ Real.exp (κ * u) *
      P.real {ω | u ≤ compoundRandomSum (fun i ω ↦ (T i ω : ℝ)) Y ω})
      atTop (𝓝 (c * L / (1 - p))) := by
  have hp1 : 1 - p ≠ 0 := (sub_pos.2 hp.2).ne'
  choose B_fn hB_fn using hvanish
  let fB : ℕ → ℝ := fun n ↦ if hn : n < k₀ then max 0 (B_fn n hn) else 0
  let B : ℝ := ∑ n ∈ Finset.range k₀, fB n
  have hB {u : ℝ} (hu : B ≤ u) {n : ℕ} (hn : n < k₀) :
      P.real {ω | u ≤ (arrival T n ω : ℝ)} = 0 :=
    hB_fn n hn u (le_trans ((show B_fn n hn ≤ fB n by simp [fB, hn]).trans
      (Finset.single_le_sum (fun m _ ↦ by dsimp [fB]; split_ifs <;> positivity)
        (Finset.mem_range.2 hn))) hu)
  have hscaled := hclosed.const_mul (c / (1 - p))
  rw [show c / (1 - p) * L = c * L / (1 - p) by ring] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [eventually_ge_atTop B] with u hu
  simp_rw [compoundRandomSum_coe_eq_arrival]
  rw [measureReal_le_apply_randomIndex_eq_tsum (S := fun n ω ↦ (arrival T n ω : ℝ))
    (fun n ↦ measurable_coe_nnreal_real.comp (measurable_arrival hT n)) hY
    (fun n ↦ (hindep n).comp measurable_id measurable_coe_nnreal_real) u]
  have hterm_eq : (fun n : ℕ ↦ P.real {ω | Y ω = n} * P.real {ω | u ≤ (arrival T n ω : ℝ)}) =
      fun n ↦ (c / (1 - p)) * ((1 - p) * p ^ n * P.real {ω | u ≤ (arrival T n ω : ℝ)}) := by
    ext n; by_cases hn : k₀ ≤ n
    · rw [hY_geom n hn]; field_simp [hp1]
    · rw [hB hu (not_le.1 hn), mul_zero, mul_zero, mul_zero]
  rw [hterm_eq, tsum_mul_left]; ring

private lemma ae_arrival_le_mul_of_support_subset_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Measure ℝ≥0} {Q : ℝ}
    (hsupp : (F.map ((↑) : ℝ≥0 → ℝ)).support ⊆ Icc 0 Q)
    {T : ℕ → Ω → ℝ≥0} (hlaw : ∀ n, HasLaw (T n) F P) (n : ℕ) :
    ∀ᵐ ω ∂P, (arrival T n ω : ℝ) ≤ n * Q := by
  have hae_F : ∀ᵐ x : ℝ≥0 ∂F, (x : ℝ) ≤ Q :=
    ((ae_map_iff (p := fun y : ℝ ↦ y ∈ Icc 0 Q)
      measurable_coe_nnreal_real.aemeasurable isClosed_Icc.measurableSet).1
      (mem_of_superset (F.map ((↑) : ℝ≥0 → ℝ)).support_mem_ae hsupp)).mono fun _ hx ↦ hx.2
  have hae_T (i : ℕ) : ∀ᵐ ω ∂P, (T i ω : ℝ) ≤ Q :=
    (ae_map_iff (p := fun x : ℝ≥0 ↦ (x : ℝ) ≤ Q) (hlaw i).aemeasurable
      (measurableSet_Iic.preimage measurable_coe_nnreal_real)).1 ((hlaw i).map_eq ▸ hae_F)
  induction n with
  | zero => filter_upwards with ω; simp [arrival_zero]
  | succ m ih =>
    filter_upwards [ih, hae_T m] with ω h1 h2
    rw [arrival_succ, NNReal.coe_add, Nat.cast_add, Nat.cast_one]; linarith

section BoundedSupportRenewal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F] {Q p : ℝ}
  {T : ℕ → Ω → ℝ≥0}

/-- Exact Esscher-tilted renewal convolution representation of the exponentially rescaled defective
arrival tail `exp (κ * t) * ∑' n, (1 - p) * p ^ n * P(S_n > t)`. -/
theorem exp_mul_tsum_arrival_gt_eq_renewalConv
    (hsupp : (F.map ((↑) : ℝ≥0 → ℝ)).support ⊆ Icc 0 Q)
    (hpos : 0 < F (Ioi 0)) (hp : p ∈ Ioo 0 1)
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) F P) (t : ℝ≥0) :
    Real.exp (cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p * (t : ℝ)) *
        ∑' n : ℕ, (1 - p) * p ^ n * P.real {ω | t < arrival T n ω} =
      renewalConv (fun u : ℝ≥0 ↦ (F.map ((↑) : ℝ≥0 → ℝ)).defectiveRenewalKernel p (u : ℝ))
        (F.esscherTiltNNReal p).renewalMeasure t := by
  have : IsProbabilityMeasure (F.esscherTiltNNReal p) :=
    F.isProbabilityMeasure_esscherTiltNNReal hsupp hpos hp
  exact exp_mul_tsum_arrival_gt_eq_renewalConv_of_ne_top hp hT hindep hlaw
    ((F.esscherTiltNNReal p).renewalMeasure_Iic_lt_top
      (F.esscherTiltNNReal_singleton_zero_lt_one hsupp hpos hp) t).ne

/-- Set-integral form of the exact defective renewal convolution identity over `[0, t]` against
`U^\sharp = (F.esscherTiltNNReal p).renewalMeasure`. -/
theorem exp_mul_tsum_arrival_gt_eq_setIntegral_renewalMeasure
    (hsupp : (F.map ((↑) : ℝ≥0 → ℝ)).support ⊆ Icc 0 Q)
    (hpos : 0 < F (Ioi 0)) (hp : p ∈ Ioo 0 1)
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) F P) (t : ℝ≥0) :
    Real.exp (cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p * (t : ℝ)) *
        ∑' n : ℕ, (1 - p) * p ^ n * P.real {ω | t < arrival T n ω} =
      ∫ s in Iic t,
        (F.map ((↑) : ℝ≥0 → ℝ)).defectiveRenewalKernel p ((t : ℝ) - (s : ℝ))
        ∂(F.esscherTiltNNReal p).renewalMeasure := by
  rw [exp_mul_tsum_arrival_gt_eq_renewalConv hsupp hpos hp hT hindep hlaw t, renewalConv_def]
  exact setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by rw [NNReal.coe_sub hs]

/-- **Feller's defective renewal theorem (open arrival tails, `ℝ≥0` time)**: when `U^\sharp`
satisfies the interval limit `U^\sharp((t, t + d]) → d / m^\sharp(μ, p)`, the rescaled open-tail
series converges to `c_2(μ, p)`. -/
theorem tendsto_exp_mul_tsum_arrival_gt
    (hQ : 0 < Q) (hsupp : (F.map ((↑) : ℝ≥0 → ℝ)).support ⊆ Icc 0 Q)
    (hpos : 0 < F (Ioi 0)) (hp : p ∈ Ioo 0 1)
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) F P)
    (hlim : ∀ d : ℝ≥0, Tendsto (fun t : ℝ≥0 ↦
      (F.esscherTiltNNReal p).renewalMeasure.real (Ioc t (t + d))) atTop
      (𝓝 ((d : ℝ) / esscherTiltedMean (F.map ((↑) : ℝ≥0 → ℝ)) p))) :
    Tendsto (fun t : ℝ≥0 ↦ Real.exp (cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p * (t : ℝ)) *
      ∑' n : ℕ, (1 - p) * p ^ n * P.real {ω | t < arrival T n ω})
      atTop (𝓝 ((F.map ((↑) : ℝ≥0 → ℝ)).defectiveRenewalConst p)) := by
  set μ := F.map ((↑) : ℝ≥0 → ℝ)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_coe_nnreal_real.aemeasurable).2 inferInstance
  have hμ_pos : 0 < μ (Ioi 0) := by
    rw [Measure.map_apply measurable_coe_nnreal_real measurableSet_Ioi]
    simpa only [show (((↑) : ℝ≥0 → ℝ) ⁻¹' Ioi 0) = Ioi 0 by ext x; simp] using hpos
  have hκ : 0 < cramerExponent μ p := cramerExponent_pos hsupp hμ_pos hp
  have hm : 0 < esscherTiltedMean μ p := (esscherTiltedMean_mem_Ioc hsupp hμ_pos hp).1
  have hconv := Measure.tendsto_renewalConv_defectiveRenewalKernel hQ hsupp hpos hp
    (fun d ↦ by simpa [div_eq_inv_mul] using hlim d)
  rw [μ.integral_Ioi_defectiveRenewalKernel hsupp hμ_pos hp,
    show (esscherTiltedMean μ p)⁻¹ * ((1 - p) / cramerExponent μ p) = μ.defectiveRenewalConst p by
      rw [Measure.defectiveRenewalConst_apply]; field_simp [hκ.ne', hm.ne']] at hconv
  exact hconv.congr fun t ↦
    (exp_mul_tsum_arrival_gt_eq_renewalConv hsupp hpos hp hT hindep hlaw t).symm

/-- **Feller's defective renewal theorem (open arrival tails, `ℝ` time)**: real-time form of
`tendsto_exp_mul_tsum_arrival_gt`, giving
`exp (κ(μ, p) * t) * ∑' n, (1 - p) * p ^ n * P(S_n > t) → c_2(μ, p)` as `t → ∞` in `ℝ`. -/
theorem tendsto_exp_mul_tsum_arrival_gt_real
    (hQ : 0 < Q) (hsupp : (F.map ((↑) : ℝ≥0 → ℝ)).support ⊆ Icc 0 Q)
    (hpos : 0 < F (Ioi 0)) (hp : p ∈ Ioo 0 1)
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) F P)
    (hlim : ∀ d : ℝ≥0, Tendsto (fun t : ℝ≥0 ↦
      (F.esscherTiltNNReal p).renewalMeasure.real (Ioc t (t + d))) atTop
      (𝓝 ((d : ℝ) / esscherTiltedMean (F.map ((↑) : ℝ≥0 → ℝ)) p))) :
    Tendsto (fun t : ℝ ↦ Real.exp (cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p * t) *
      ∑' n : ℕ, (1 - p) * p ^ n * P.real {ω | t < (arrival T n ω : ℝ)})
      atTop (𝓝 ((F.map ((↑) : ℝ≥0 → ℝ)).defectiveRenewalConst p)) :=
  tendsto_exp_mul_tsum_arrival_real_of_nnreal (fun _ _ ↦ NNReal.coe_lt_coe)
    (tendsto_exp_mul_tsum_arrival_gt hQ hsupp hpos hp hT hindep hlaw hlim)

/-- **Feller's defective renewal theorem (closed arrival tails, `ℝ≥0` time)**: singleton masses of
`U^\sharp` vanish as `t → ∞`, so the closed-tail series shares the same limit `c_2(μ, p)`. -/
theorem tendsto_exp_mul_tsum_arrival_ge
    (hQ : 0 < Q) (hsupp : (F.map ((↑) : ℝ≥0 → ℝ)).support ⊆ Icc 0 Q)
    (hpos : 0 < F (Ioi 0)) (hp : p ∈ Ioo 0 1)
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) F P)
    (hlim : ∀ d : ℝ≥0, Tendsto (fun t : ℝ≥0 ↦
      (F.esscherTiltNNReal p).renewalMeasure.real (Ioc t (t + d))) atTop
      (𝓝 ((d : ℝ) / esscherTiltedMean (F.map ((↑) : ℝ≥0 → ℝ)) p))) :
    Tendsto (fun t : ℝ≥0 ↦ Real.exp (cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p * (t : ℝ)) *
      ∑' n : ℕ, (1 - p) * p ^ n * P.real {ω | t ≤ arrival T n ω})
      atTop (𝓝 ((F.map ((↑) : ℝ≥0 → ℝ)).defectiveRenewalConst p)) := by
  have : IsProbabilityMeasure (F.esscherTiltNNReal p) :=
    F.isProbabilityMeasure_esscherTiltNNReal hsupp hpos hp
  exact tendsto_exp_mul_tsum_arrival_ge_of_gt hp
    (F.esscherTiltNNReal_singleton_zero_lt_one hsupp hpos hp) hT hindep hlaw
    (fun d ↦ by simpa [div_eq_inv_mul] using hlim d)
    (tendsto_exp_mul_tsum_arrival_gt hQ hsupp hpos hp hT hindep hlaw hlim)

/-- **Feller's defective renewal theorem (closed arrival tails, `ℝ` time)**: real-time form of
`tendsto_exp_mul_tsum_arrival_ge`, giving
`exp (κ(μ, p) * t) * ∑' n, (1 - p) * p ^ n * P(S_n ≥ t) → c_2(μ, p)` as `t → ∞` in `ℝ`. -/
theorem tendsto_exp_mul_tsum_arrival_ge_real
    (hQ : 0 < Q) (hsupp : (F.map ((↑) : ℝ≥0 → ℝ)).support ⊆ Icc 0 Q)
    (hpos : 0 < F (Ioi 0)) (hp : p ∈ Ioo 0 1)
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) F P)
    (hlim : ∀ d : ℝ≥0, Tendsto (fun t : ℝ≥0 ↦
      (F.esscherTiltNNReal p).renewalMeasure.real (Ioc t (t + d))) atTop
      (𝓝 ((d : ℝ) / esscherTiltedMean (F.map ((↑) : ℝ≥0 → ℝ)) p))) :
    Tendsto (fun t : ℝ ↦ Real.exp (cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p * t) *
      ∑' n : ℕ, (1 - p) * p ^ n * P.real {ω | t ≤ (arrival T n ω : ℝ)})
      atTop (𝓝 ((F.map ((↑) : ℝ≥0 → ℝ)).defectiveRenewalConst p)) :=
  tendsto_exp_mul_tsum_arrival_real_of_nnreal (fun _ _ ↦ NNReal.coe_le_coe)
    (tendsto_exp_mul_tsum_arrival_ge hQ hsupp hpos hp hT hindep hlaw hlim)

/-- **Compound geometric tail asymptotics on `[0, Q]`**: if `Y : Ω → ℕ` is measurable, independent
of each arrival epoch `S_n`, and satisfies `P(Y = n) = c * p ^ n` for all `n ≥ k₀`, then
`exp (κ(μ, p) * u) * P(S_Y ≥ u) → c_3(μ, p, c)` as `u → ∞`. -/
theorem tendsto_exp_mul_measureReal_le_compoundRandomSum
    (hQ : 0 < Q) (hsupp : (F.map ((↑) : ℝ≥0 → ℝ)).support ⊆ Icc 0 Q)
    (hpos : 0 < F (Ioi 0)) (hp : p ∈ Ioo 0 1)
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) F P)
    (hlim : ∀ d : ℝ≥0, Tendsto (fun t : ℝ≥0 ↦
      (F.esscherTiltNNReal p).renewalMeasure.real (Ioc t (t + d))) atTop
      (𝓝 ((d : ℝ) / esscherTiltedMean (F.map ((↑) : ℝ≥0 → ℝ)) p)))
    {c : ℝ} {k₀ : ℕ} {Y : Ω → ℕ} (hY : Measurable Y)
    (hindepY : ∀ n, IndepFun Y (arrival T n) P)
    (hY_geom : ∀ n ≥ k₀, P.real {ω | Y ω = n} = c * p ^ n) :
    Tendsto (fun u : ℝ ↦ Real.exp (cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p * u) *
      P.real {ω | u ≤ compoundRandomSum (fun i ω ↦ (T i ω : ℝ)) Y ω})
      atTop (𝓝 ((F.map ((↑) : ℝ≥0 → ℝ)).geomRenewalConst p c)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [Measure.geomRenewalConst_apply]
  refine tendsto_compound_tail_of_closed_tail hT hp hY hindepY hY_geom (fun n _ ↦ ?_)
    (tendsto_exp_mul_tsum_arrival_ge_real hQ hsupp hpos hp hT hindep hlaw hlim)
  refine ⟨n * Q + 1, fun u hu ↦ ?_⟩
  have h0 : P {ω | u ≤ (arrival T n ω : ℝ)} = 0 :=
    measure_mono_null (t := {ω | (arrival T n ω : ℝ) ≤ n * Q}ᶜ)
      (fun _ (hω : u ≤ _) (hle : _ ≤ _) ↦ by linarith)
      (ae_iff.1 (ae_arrival_le_mul_of_support_subset_Icc hsupp hlaw n))
  simp [measureReal_def, h0]

end BoundedSupportRenewal

/-! ### Unconditional defective renewal and compound geometric limits for `expMeasure` -/

/-- For `r > 0` and `p ∈ (0, 1)`, the defective renewal constant of `expMeasure r` equals `p`. -/
theorem defectiveRenewalConst_expMeasure {r p : ℝ} (hr : 0 < r) (hp : p ∈ Ioo 0 1) :
    (expMeasure r).defectiveRenewalConst p = p := by
  have h1p : 1 - p ≠ 0 := (sub_pos.2 hp.2).ne'
  rw [Measure.defectiveRenewalConst_apply, cramerExponent_expMeasure hr hp,
    esscherTiltedMean_expMeasure hr hp]
  field_simp [hr.ne', hp.1.ne', h1p]

/-- For `r > 0` and `p ∈ (0, 1)`, the geometric renewal constant of `expMeasure r` equals
`c * p / (1 - p)`. -/
theorem geomRenewalConst_expMeasure {r p : ℝ} (hr : 0 < r) (hp : p ∈ Ioo 0 1) (c : ℝ) :
    (expMeasure r).geomRenewalConst p c = c * p / (1 - p) := by
  rw [Measure.geomRenewalConst_apply, defectiveRenewalConst_expMeasure hr hp]

/-- Closed form of the defective renewal tail kernel for `expMeasure r`:
`z_{Exp(r), p}(x) = p * exp (-(p * r * x))` for `x ≥ 0` and `0` for `x < 0`. -/
theorem defectiveRenewalKernel_expMeasure {r p : ℝ} (hr : 0 < r) (hp : p ∈ Ioo 0 1) (x : ℝ) :
    (expMeasure r).defectiveRenewalKernel p x =
      if 0 ≤ x then p * Real.exp (-(p * r * x)) else 0 := by
  by_cases hx : 0 ≤ x
  · rw [Measure.defectiveRenewalKernel_of_nonneg _ _ hx, ite_eq_left hx,
      cramerExponent_expMeasure hr hp, measureReal_Ioi_expMeasure hr x,
      ite_eq_left hx, mul_assoc p, ← Real.exp_add]
    congr 2; ring
  · rw [Measure.defectiveRenewalKernel_of_neg _ _ (not_le.1 hx), ite_eq_right hx]

private lemma esscherTiltNNReal_nnrealExpMeasure {r p : ℝ} (hr : 0 < r) (hp : p ∈ Ioo 0 1) :
    (nnrealExpMeasure r).esscherTiltNNReal p = nnrealExpMeasure (p * r) := by
  apply NNReal.isClosedEmbedding_coe.measurableEmbedding.map_injective
  rw [Measure.map_coe_esscherTiltNNReal, nnrealExpMeasure_map_coe r,
    esscherTilt_expMeasure hr hp, nnrealExpMeasure_map_coe (p * r)]

private lemma nnrealExpMeasure_singleton_zero (r : ℝ) :
    (nnrealExpMeasure r) {0} = 0 := by
  have hsing : (expMeasure r) {0} = 0 := measure_singleton 0
  rw [← nnrealExpMeasure_map_coe r,
    Measure.map_apply measurable_coe_nnreal_real (measurableSet_singleton 0)] at hsing
  simpa only [show (((↑) : ℝ≥0 → ℝ) ⁻¹' {0}) = {0} by ext x; simp] using hsing

private lemma tendsto_nnrealExpMeasure_renewalMeasure_real_Ioc {s : ℝ} (hs : 0 < s) (d : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 ↦ (nnrealExpMeasure s).renewalMeasure.real (Ioc t (t + d)))
      atTop (𝓝 (s * d)) := by
  have : IsProbabilityMeasure (nnrealExpMeasure s) := isProbabilityMeasure_nnrealExpMeasure hs
  let P₀ := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure s
  let s_nn : ℝ≥0 := ⟨s, hs.le⟩
  have hlaw₀ (n : ℕ) : HasLaw (fun w : ℕ → ℝ≥0 ↦ (w n : ℝ)) (expMeasure s_nn) P₀ :=
    hasLaw_nnrealExpMeasure_iff.1
      ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
  have hm (t : ℝ≥0) : (nnrealExpMeasure s).renewalFunction t = ENNReal.ofReal (s * t) := by
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ nnrealExpMeasure s) 0,
      ← lintegral_renewalCount (iIndepFun_eval_infinitePi _)
        (fun n ↦ (nnrealExpMeasure s).identDistrib_eval_infinitePi n 0) t,
      lintegral_renewalCount_of_expMeasure (iIndepFun_eval_infinitePi _) hlaw₀ t,
      ENNReal.ofReal_mul hs.le, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_eq_coe_nnreal hs.le]
    rfl
  have hF0 : (nnrealExpMeasure s) {0} < 1 := by
    rw [nnrealExpMeasure_singleton_zero s]; exact zero_lt_one
  have : IsLocallyFiniteMeasure (nnrealExpMeasure s).renewalMeasure :=
    (nnrealExpMeasure s).isLocallyFiniteMeasure_renewalMeasure hF0
  refine tendsto_const_nhds.congr fun t ↦ ?_
  rw [← (nnrealExpMeasure s).toReal_renewalFunction_add_sub t d, hm (t + d), hm t,
    ENNReal.toReal_ofReal (mul_nonneg hs.le (t + d).coe_nonneg),
    ENNReal.toReal_ofReal (mul_nonneg hs.le t.coe_nonneg), NNReal.coe_add]
  ring

private lemma esscherTiltNNReal_nnrealExpMeasure_props {r p : ℝ}
    (hr : 0 < r) (hp : p ∈ Ioo 0 1) :
    IsProbabilityMeasure ((nnrealExpMeasure r).esscherTiltNNReal p) ∧
      ((nnrealExpMeasure r).esscherTiltNNReal p) {0} < 1 ∧
      ∀ d : ℝ≥0, Tendsto (fun t : ℝ≥0 ↦
        ((nnrealExpMeasure r).esscherTiltNNReal p).renewalMeasure.real (Ioc t (t + d)))
        atTop (𝓝 ((p * r) * d)) := by
  have hpr : 0 < p * r := mul_pos hp.1 hr
  rw [esscherTiltNNReal_nnrealExpMeasure hr hp]
  exact ⟨isProbabilityMeasure_nnrealExpMeasure hpr,
    by rw [nnrealExpMeasure_singleton_zero]; exact zero_lt_one,
    tendsto_nnrealExpMeasure_renewalMeasure_real_Ioc hpr⟩

private lemma integral_Ioi_defectiveRenewalKernel_expMeasure {r p : ℝ}
    (hr : 0 < r) (hp : p ∈ Ioo 0 1) :
    ∫ x in Ioi (0 : ℝ), (expMeasure r).defectiveRenewalKernel p x = 1 / r := by
  have hpr : 0 < p * r := mul_pos hp.1 hr
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ p * Real.exp (-(p * r) * x))
      fun x hx ↦ by rw [defectiveRenewalKernel_expMeasure hr hp x, ite_eq_left hx.le, ← neg_mul],
    integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hpr) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hp.1.ne', hr.ne']

private lemma tendsto_exp_mul_tsum_arrival_gt_nnreal_of_expMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r p : ℝ} (hr : 0 < r) (hp : p ∈ Ioo 0 1)
    {T : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) :
    Tendsto (fun t : ℝ≥0 ↦ Real.exp (r * (1 - p) * (t : ℝ)) *
      ∑' n : ℕ, (1 - p) * p ^ n * P.real {ω | t < arrival T n ω})
      atTop (𝓝 p) := by
  have hp0 : 0 < p := hp.1
  have hpr : 0 < p * r := mul_pos hp0 hr
  set F := nnrealExpMeasure r
  have : IsProbabilityMeasure F := isProbabilityMeasure_nnrealExpMeasure hr
  obtain ⟨_, hFs_zero, hlim_Ioc⟩ := esscherTiltNNReal_nnrealExpMeasure_props hr hp
  -- Step 1: Verify antitonicity, nonnegativity, and integrability of the exponential tail kernel.
  let z : ℝ≥0 → ℝ := fun u ↦ (expMeasure r).defectiveRenewalKernel p (u : ℝ)
  have hz_eq (u : ℝ≥0) : z u = p * Real.exp (-(p * r * (u : ℝ))) := by
    dsimp [z]; rw [defectiveRenewalKernel_expMeasure hr hp u, ite_eq_left u.coe_nonneg]
  have hz_anti : Antitone z := fun u v huv ↦ by
    rw [hz_eq u, hz_eq v]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 huv) hpr.le)))
      hp0.le
  have hz_nn : ∀ u, 0 ≤ z u := fun u ↦ by rw [hz_eq u]; positivity
  have hint_z : IntegrableOn (fun x : ℝ ↦ z x.toNNReal) (Ioi (0 : ℝ)) volume :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hpr) 0).const_mul p)
      (fun x hx ↦ by rw [hz_eq x.toNNReal, Real.coe_toNNReal x hx.le, neg_mul]) measurableSet_Ioi
  -- Step 2: Apply the monotone interval-limit transfer and match against `renewalConv`.
  have hconv := (F.esscherTiltNNReal p).tendsto_renewalConv_of_tendsto_measureReal_Ioc
    hFs_zero hlim_Ioc hz_anti hz_nn hint_z
  rw [setIntegral_congr_fun measurableSet_Ioi (g := (expMeasure r).defectiveRenewalKernel p)
      fun x hx ↦ by dsimp only [z]; rw [Real.coe_toNNReal x hx.le],
    integral_Ioi_defectiveRenewalKernel_expMeasure hr hp,
    show (p * r) * (1 / r) = p by field_simp [hr.ne']] at hconv
  refine hconv.congr fun t ↦ ?_
  have hconv_t := exp_mul_tsum_arrival_gt_eq_renewalConv_of_ne_top hp hT hindep
    (fun n ↦ hasLaw_nnrealExpMeasure_iff.2 (hlaw n))
    ((F.esscherTiltNNReal p).renewalMeasure_Iic_lt_top hFs_zero t).ne
  simpa only [z, nnrealExpMeasure_map_coe, cramerExponent_expMeasure hr hp] using hconv_t.symm

section ExponentialRenewal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r p : ℝ}
  {T : ℕ → Ω → ℝ≥0}

/-- **Unconditional open-tail defective renewal limit for `expMeasure r`**: for measurable i.i.d.
`Exp(r)` waiting times (`r > 0`) and `p ∈ (0, 1)`,
`lim_{t → ∞} exp (r * (1 - p) * t) * ∑' n, (1 - p) * p ^ n * P(S_n > t) = p`. -/
theorem tendsto_exp_mul_tsum_arrival_gt_of_expMeasure
    (hr : 0 < r) (hp : p ∈ Ioo 0 1)
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) :
    Tendsto (fun t : ℝ ↦ Real.exp (r * (1 - p) * t) *
      ∑' n : ℕ, (1 - p) * p ^ n * P.real {ω | t < (arrival T n ω : ℝ)})
      atTop (𝓝 p) :=
  tendsto_exp_mul_tsum_arrival_real_of_nnreal (fun _ _ ↦ NNReal.coe_lt_coe)
    (tendsto_exp_mul_tsum_arrival_gt_nnreal_of_expMeasure hr hp hT hindep hlaw)

/-- **Unconditional closed-tail defective renewal limit for `expMeasure r`**: for measurable i.i.d.
`Exp(r)` waiting times (`r > 0`) and `p ∈ (0, 1)`,
`lim_{t → ∞} exp (r * (1 - p) * t) * ∑' n, (1 - p) * p ^ n * P(S_n ≥ t) = p`. -/
theorem tendsto_exp_mul_tsum_arrival_ge_of_expMeasure
    (hr : 0 < r) (hp : p ∈ Ioo 0 1)
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) :
    Tendsto (fun t : ℝ ↦ Real.exp (r * (1 - p) * t) *
      ∑' n : ℕ, (1 - p) * p ^ n * P.real {ω | t ≤ (arrival T n ω : ℝ)})
      atTop (𝓝 p) := by
  have : IsProbabilityMeasure (nnrealExpMeasure r) := isProbabilityMeasure_nnrealExpMeasure hr
  obtain ⟨_, hFs_zero, hlim_Ioc⟩ := esscherTiltNNReal_nnrealExpMeasure_props hr hp
  have hge := tendsto_exp_mul_tsum_arrival_ge_of_gt hp hFs_zero hT hindep
    (fun n ↦ hasLaw_nnrealExpMeasure_iff.2 (hlaw n)) hlim_Ioc
    (by simpa [nnrealExpMeasure_map_coe, cramerExponent_expMeasure hr hp] using
      tendsto_exp_mul_tsum_arrival_gt_nnreal_of_expMeasure hr hp hT hindep hlaw)
  rw [nnrealExpMeasure_map_coe, cramerExponent_expMeasure hr hp] at hge
  exact tendsto_exp_mul_tsum_arrival_real_of_nnreal (fun _ _ ↦ NNReal.coe_le_coe) hge

/-- **Unconditional compound geometric tail asymptotics for `expMeasure r`**: if `Y : Ω → ℕ` is
measurable, independent of each arrival epoch `S_n`, and satisfies `P(Y = n) = c * p ^ n` for all
`n : ℕ`, then `lim_{u → ∞} exp (r * (1 - p) * u) * P(S_Y ≥ u) = c * p / (1 - p)`. -/
theorem tendsto_exp_mul_measureReal_le_compoundRandomSum_of_expMeasure
    (hr : 0 < r) (hp : p ∈ Ioo 0 1)
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P)
    {c : ℝ} {Y : Ω → ℕ} (hY : Measurable Y)
    (hindepY : ∀ n, IndepFun Y (arrival T n) P)
    (hY_geom : ∀ n : ℕ, P.real {ω | Y ω = n} = c * p ^ n) :
    Tendsto (fun u : ℝ ↦ Real.exp (r * (1 - p) * u) *
      P.real {ω | u ≤ compoundRandomSum (fun i ω ↦ (T i ω : ℝ)) Y ω})
      atTop (𝓝 (c * p / (1 - p))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact tendsto_compound_tail_of_closed_tail (k₀ := 0) hT hp hY hindepY
    (fun n _ ↦ hY_geom n) (fun n hn ↦ absurd hn (Nat.not_lt_zero n))
    (tendsto_exp_mul_tsum_arrival_ge_of_expMeasure hr hp hT hindep hlaw)

end ExponentialRenewal

end PaperLib.ProbabilityTheory
