module

public import PaperLib.Analysis.FractionalCalculus.UnitInterval
public import PaperLib.Analysis.FractionalCalculus.UnitIntervalBases
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.IntegralOperator.WeightedSchur
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# The Continuous Cesàro Averaging Operator on $L^2(0, 1)$

Defines the continuous Cesàro averaging operator
$$(C x)(s) \coloneqq \frac{1}{s}\int_0^s x(t)\,\mathrm{d}t, \qquad s \in (0, 1),$$
on `MeasureTheory.L2UnitInterval` and establishes its fundamental spectral and operator-theoretic
properties:

* **Boundedness (`MeasureTheory.norm_cesaroOp_le`)**: $\|C\| \le 2$ via weighted Schur's test
  (`MeasureTheory.eLpNorm_integral_mul_le_weighted`) with weight $w(t) = t^{-1/4}$.
* **Injectivity (`MeasureTheory.cesaroOp_injective`)**: $C$ is injective, reducing to
  `MeasureTheory.simpleIntOp_injective`.
* **Failure of boundedness below & non-closed range (`MeasureTheory.not_boundedBelow_cesaroOp`,
  `MeasureTheory.not_isClosed_range_cesaroOp`)**: testing on `halfCosHilbertBasis k` yields
  $\|C b_k\|_{L^2}^2 = O(k^{-1}) \to 0$ with $\|b_k\|_{L^2} = 1$, so $C$ is not bounded below
  and by the Banach inverse theorem its range is not closed.
* **Non-compactness (`MeasureTheory.not_isCompactOperator_cesaroOp`)**: testing on $L^2$-normalized
  dyadic blocks supported on $(2^{-(n+1)}, 2^{-n})$ gives $\|C g_m - C g_n\|_{L^2} \ge 1/\sqrt{18}$
  for all $m \ne n$, so $C$ is not compact.

## Main declarations

* `MeasureTheory.cesaroKernel`, `MeasureTheory.cesaroKernel_def`,
  `MeasureTheory.cesaroKernel_of_lt`, `MeasureTheory.cesaroKernel_of_le`.
* `MeasureTheory.cesaroOp`, `MeasureTheory.coeFn_cesaroOp`, `MeasureTheory.norm_cesaroOp_le`.
* `MeasureTheory.cesaroOp_injective`, `MeasureTheory.not_boundedBelow_cesaroOp`,
  `MeasureTheory.not_isClosed_range_cesaroOp`, `MeasureTheory.not_isCompactOperator_cesaroOp`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace MeasureTheory

section CesaroOperator

/-- Integral kernel of the continuous Cesàro averaging operator on `(0, 1)`:
`K(s, t) = s⁻¹` for `t < s` and `0 < s`, and `0` otherwise. -/
@[expose] def cesaroKernel (s t : ℝ) : ℝ :=
  if t < s ∧ 0 < s then s⁻¹ else 0

/-- Definitional formula for `MeasureTheory.cesaroKernel`. -/
theorem cesaroKernel_def (s t : ℝ) :
    cesaroKernel s t = if t < s ∧ 0 < s then s⁻¹ else 0 := rfl

/-- Branch value of `MeasureTheory.cesaroKernel` for `t < s` and `0 < s`. -/
@[simp, grind =] theorem cesaroKernel_of_lt {s t : ℝ} (hts : t < s) (hs : 0 < s) :
    cesaroKernel s t = s⁻¹ := by
  simp [cesaroKernel_def, hts, hs]

/-- Branch value of `MeasureTheory.cesaroKernel` when `s ≤ t` or `s ≤ 0`. -/
@[simp, grind =] theorem cesaroKernel_of_le {s t : ℝ} (h : s ≤ t ∨ s ≤ 0) :
    cesaroKernel s t = 0 := by
  rw [cesaroKernel_def]
  split_ifs with hcond
  · exfalso
    rcases h with hst | hs0
    · exact hcond.1.not_ge hst
    · exact hcond.2.not_ge hs0
  · rfl

private theorem cesaroKernel_nonneg (s t : ℝ) : 0 ≤ cesaroKernel s t := by
  rw [cesaroKernel_def]
  split_ifs with h
  · exact inv_nonneg.mpr h.2.le
  · exact le_rfl

private theorem measurable_uncurry_cesaroKernel :
    Measurable (uncurry cesaroKernel) := by
  refine Measurable.ite ?_ measurable_fst.inv measurable_const
  exact (measurableSet_lt measurable_snd measurable_fst).inter
    (measurableSet_lt measurable_const measurable_fst)

private theorem cesaro_weighted_row_int :
    ∀ᵐ s ∂unitIntervalIooMeasure, Integrable
      (fun t ↦ cesaroKernel s t ^ ((1 / 2 : ℝ) * (2 : ℝ≥0∞).toReal) *
        (t ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ≥0∞).toReal) unitIntervalIooMeasure := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hexp : (1 / 2 : ℝ) * (2 : ℝ≥0∞).toReal = 1 := by norm_num
  rw [hexp]
  have hsub : Set.Ioo (0 : ℝ) s ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo_right hs.2.le
  have hsub_eq : (fun t : ℝ ↦ s⁻¹ * (t - 0) ^ ((1 / 2 : ℝ) - 1)) =
      fun t : ℝ ↦ s⁻¹ * t ^ (-(1 / 2 : ℝ)) := by
    ext t
    norm_num
  have hint : IntegrableOn (fun t : ℝ ↦ s⁻¹ * t ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 s) volume := by
    rw [← hsub_eq]
    exact (integrableOn_Ioo_rpow_sub (by norm_num : (0 : ℝ) < 1 / 2) hs.1.le).const_mul s⁻¹
  have hind : Integrable
      ((Set.Ioo (0 : ℝ) s).indicator fun t : ℝ ↦ s⁻¹ * t ^ (-(1 / 2 : ℝ)))
      unitIntervalIooMeasure :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr hint).restrict
  refine hind.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hpow : (t ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ≥0∞).toReal = t ^ (-(1 / 2 : ℝ)) := by
    rw [ENNReal.toReal_ofNat, ← Real.rpow_mul ht.1.le]
    norm_num
  rw [Real.rpow_one, hpow]
  by_cases hts : t < s
  · have hmem : t ∈ Set.Ioo (0 : ℝ) s := ⟨ht.1, hts⟩
    simp [hmem, cesaroKernel_of_lt hts hs.1]
  · have hnmem : t ∉ Set.Ioo (0 : ℝ) s := fun h ↦ hts h.2
    simp [hnmem, cesaroKernel_of_le (Or.inl (not_lt.mp hts))]

private theorem cesaro_weighted_row :
    ∀ᵐ s ∂unitIntervalIooMeasure,
      ∫ t, cesaroKernel s t ^ ((1 / 2 : ℝ) * (2 : ℝ≥0∞).toReal) *
        (t ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ≥0∞).toReal ∂unitIntervalIooMeasure ≤
      2 * (s ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ≥0∞).toReal := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hexp : (1 / 2 : ℝ) * (2 : ℝ≥0∞).toReal = 1 := by norm_num
  rw [hexp]
  have hcongr : ∫ t, cesaroKernel s t ^ (1 : ℝ) * (t ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ≥0∞).toReal
        ∂unitIntervalIooMeasure =
      ∫ t in Set.Ioo (0 : ℝ) s, s⁻¹ * t ^ (-(1 / 2 : ℝ)) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1 with t
    by_cases ht1 : t ∈ Set.Ioo (0 : ℝ) 1 <;> by_cases ht2 : t ∈ Set.Ioo (0 : ℝ) s
    · have hpow : (t ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ≥0∞).toReal = t ^ (-(1 / 2 : ℝ)) := by
        rw [ENNReal.toReal_ofNat, ← Real.rpow_mul ht1.1.le]
        norm_num
      simp only [Set.indicator_of_mem ht1, Set.indicator_of_mem ht2, Real.rpow_one,
        cesaroKernel_of_lt ht2.2 hs.1, hpow]
    · have hle : s ≤ t := by
        by_contra! hlt
        exact ht2 ⟨ht1.1, hlt⟩
      simp [ht1, ht2, cesaroKernel_of_le (Or.inl hle)]
    · exact absurd (Set.Ioo_subset_Ioo_right hs.2.le ht2) ht1
    · simp [ht1, ht2]
  rw [hcongr, integral_const_mul]
  have hint := integral_Ioo_rpow_sub (by norm_num : (0 : ℝ) < 1 / 2) hs.1.le
  simp only [sub_zero, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at hint
  rw [hint]
  have hpow_s : (s ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ≥0∞).toReal = s ^ (-(1 / 2 : ℝ)) := by
    rw [ENNReal.toReal_ofNat, ← Real.rpow_mul hs.1.le]
    norm_num
  rw [hpow_s]
  have hcalc : s⁻¹ * (s ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) = 2 * s ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one s]
    calc s ^ (-1 : ℝ) * (s ^ (1 / 2 : ℝ) / (1 / 2 : ℝ))
        = 2 * (s ^ (-1 : ℝ) * s ^ (1 / 2 : ℝ)) := by ring
      _ = 2 * s ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hs.1]
          congr 2
          norm_num
  exact hcalc.le

private theorem cesaro_weighted_col_int :
    ∀ᵐ t ∂unitIntervalIooMeasure, Integrable
      (fun s ↦ cesaroKernel s t ^ ((1 / 2 : ℝ) * (2 : ℝ≥0∞).toReal) *
        (s ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ≥0∞).toReal) unitIntervalIooMeasure := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hexp : (1 / 2 : ℝ) * (2 : ℝ≥0∞).toReal = 1 := by norm_num
  rw [hexp]
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (-(3 / 2 : ℝ))) (Set.Icc t 1) := by
    refine ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl ?_
    exact (ht.1.trans_le hs.1).ne'
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (-(3 / 2 : ℝ))) (Set.Ioo t 1) volume :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hind : Integrable
      ((Set.Ioo t 1).indicator fun s : ℝ ↦ s ^ (-(3 / 2 : ℝ))) unitIntervalIooMeasure :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr hint).restrict
  refine hind.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  by_cases hts : t < s
  · have hmem : s ∈ Set.Ioo t 1 := ⟨hts, hs.2⟩
    have hpow : (s ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ≥0∞).toReal = s ^ (-(1 / 2 : ℝ)) := by
      rw [ENNReal.toReal_ofNat, ← Real.rpow_mul hs.1.le]
      norm_num
    rw [Real.rpow_one, cesaroKernel_of_lt hts hs.1, hpow, Set.indicator_of_mem hmem,
      ← Real.rpow_neg_one s, ← Real.rpow_add hs.1]
    congr 1
    norm_num
  · have hnmem : s ∉ Set.Ioo t 1 := fun h ↦ hts h.1
    simp [hnmem, cesaroKernel_of_le (Or.inl (not_lt.mp hts))]

private theorem cesaro_weighted_col :
    ∀ᵐ t ∂unitIntervalIooMeasure,
      ∫ s, cesaroKernel s t ^ ((1 / 2 : ℝ) * (2 : ℝ≥0∞).toReal) *
        (s ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ≥0∞).toReal ∂unitIntervalIooMeasure ≤
      2 * (t ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ≥0∞).toReal := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hexp : (1 / 2 : ℝ) * (2 : ℝ≥0∞).toReal = 1 := by norm_num
  rw [hexp]
  have hcongr : ∫ s, cesaroKernel s t ^ (1 : ℝ) * (s ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ≥0∞).toReal
        ∂unitIntervalIooMeasure =
      ∫ s in Set.Ioo t 1, s ^ (-(3 / 2 : ℝ)) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1 with s
    by_cases hs1 : s ∈ Set.Ioo (0 : ℝ) 1 <;> by_cases hs2 : s ∈ Set.Ioo t 1
    · have hpow : (s ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ≥0∞).toReal = s ^ (-(1 / 2 : ℝ)) := by
        rw [ENNReal.toReal_ofNat, ← Real.rpow_mul hs1.1.le]
        norm_num
      simp only [Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, Real.rpow_one,
        cesaroKernel_of_lt hs2.1 hs1.1, hpow, ← Real.rpow_neg_one s, ← Real.rpow_add hs1.1]
      congr 1
      norm_num
    · have hle : s ≤ t := by
        by_contra! hlt
        exact hs2 ⟨hlt, hs1.2⟩
      simp [hs1, hs2, cesaroKernel_of_le (Or.inl hle)]
    · exact absurd (Set.Ioo_subset_Ioo_left ht.1.le hs2) hs1
    · simp [hs1, hs2]
  have hrpow_ne : -(3 / 2 : ℝ) ≠ -1 := by norm_num
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2.le,
    integral_rpow (Or.inr ⟨hrpow_ne, Set.notMem_uIcc_of_lt ht.1 zero_lt_one⟩)]
  have hpow_t : (t ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ≥0∞).toReal = t ^ (-(1 / 2 : ℝ)) := by
    rw [ENNReal.toReal_ofNat, ← Real.rpow_mul ht.1.le]
    norm_num
  rw [hpow_t]
  have h1 : ((1 : ℝ) ^ (-(3 / 2 : ℝ) + 1) - t ^ (-(3 / 2 : ℝ) + 1)) / (-(3 / 2 : ℝ) + 1) =
      2 * t ^ (-(1 / 2 : ℝ)) - 2 := by
    have hexp2 : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
    rw [hexp2, Real.one_rpow]
    ring
  linarith

private noncomputable def cesaroFun (x : L2UnitInterval) (s : ℝ) : ℝ :=
  ∫ t, cesaroKernel s t * x t ∂unitIntervalIooMeasure

private noncomputable def cesaroWeight (t : ℝ) : ℝ :=
  t ^ (-(1 / 4 : ℝ))

private theorem cesaroWeight_aestronglyMeasurable :
    AEStronglyMeasurable cesaroWeight unitIntervalIooMeasure :=
  (measurable_id.pow_const _).aestronglyMeasurable

private theorem cesaroWeight_pos_ae :
    ∀ᵐ t ∂unitIntervalIooMeasure, 0 < cesaroWeight t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact Real.rpow_pos_of_pos ht.1 _

private theorem cesaroWeight_nonneg_ae :
    ∀ᵐ s ∂unitIntervalIooMeasure, 0 ≤ cesaroWeight s := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact Real.rpow_nonneg hs.1.le _

private theorem cesaroKernel_ae_nonneg :
    ∀ᵐ p ∂(unitIntervalIooMeasure.prod unitIntervalIooMeasure), 0 ≤ cesaroKernel p.1 p.2 :=
  .of_forall fun p ↦ cesaroKernel_nonneg p.1 p.2

private theorem memLp_cesaroFun (x : L2UnitInterval) :
    MemLp (cesaroFun x) 2 unitIntervalIooMeasure :=
  memLp_integral_mul_weighted measurable_uncurry_cesaroKernel.aestronglyMeasurable
    cesaroKernel_ae_nonneg (p := 2) (p' := 2) (q := 2) (by norm_num) le_rfl (by norm_num)
    (δ₁ := 1 / 2) (δ₂ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (h₁ := cesaroWeight) cesaroWeight_aestronglyMeasurable cesaroWeight_pos_ae
    (h₂ := cesaroWeight) cesaroWeight_aestronglyMeasurable cesaroWeight_nonneg_ae
    (C₁ := 2) (C₂ := 2) zero_le_two zero_le_two cesaro_weighted_row_int cesaro_weighted_row
    cesaro_weighted_col_int cesaro_weighted_col (Lp.memLp x)

private theorem ae_integrable_cesaro_mul (x : L2UnitInterval) :
    ∀ᵐ s ∂unitIntervalIooMeasure,
      Integrable (fun t ↦ cesaroKernel s t * x t) unitIntervalIooMeasure :=
  ae_integrable_integral_mul_weighted measurable_uncurry_cesaroKernel.aestronglyMeasurable
    cesaroKernel_ae_nonneg (p := 2) (p' := 2) (q := 2) (by norm_num) le_rfl (by norm_num)
    (δ₁ := 1 / 2) (δ₂ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (h₁ := cesaroWeight) cesaroWeight_aestronglyMeasurable cesaroWeight_pos_ae
    (h₂ := cesaroWeight) cesaroWeight_aestronglyMeasurable cesaroWeight_nonneg_ae
    (C₁ := 2) (C₂ := 2) zero_le_two zero_le_two cesaro_weighted_row_int cesaro_weighted_row
    cesaro_weighted_col_int cesaro_weighted_col (Lp.memLp x)

private theorem norm_cesaroLp_le (x : L2UnitInterval) :
    ‖(memLp_cesaroFun x).toLp (cesaroFun x)‖ ≤ 2 * ‖x‖ := by
  have hbound := eLpNorm_integral_mul_le_weighted
    measurable_uncurry_cesaroKernel.aestronglyMeasurable cesaroKernel_ae_nonneg
    (p := 2) (p' := 2) (q := 2) (by norm_num) le_rfl (by norm_num)
    (δ₁ := 1 / 2) (δ₂ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (h₁ := cesaroWeight) cesaroWeight_aestronglyMeasurable cesaroWeight_pos_ae
    (h₂ := cesaroWeight) cesaroWeight_aestronglyMeasurable cesaroWeight_nonneg_ae
    (C₁ := 2) (C₂ := 2) zero_le_two zero_le_two cesaro_weighted_row_int cesaro_weighted_row
    cesaro_weighted_col_int cesaro_weighted_col (Lp.memLp x).aestronglyMeasurable
  have hconst : (2 : ℝ) ^ (1 / (2 : ℝ≥0∞).toReal) * (2 : ℝ) ^ (1 / (2 : ℝ≥0∞).toReal) = 2 := by
    rw [ENNReal.toReal_ofNat, ← Real.rpow_add two_pos]
    norm_num
  rw [hconst] at hbound
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_cesaroFun x).coeFn_toLp]
  have htoReal : (eLpNorm (cesaroFun x) 2 unitIntervalIooMeasure).toReal ≤
      (ENNReal.ofReal 2 * eLpNorm (⇑x) 2 unitIntervalIooMeasure).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Lp.memLp x).eLpNorm_lt_top.ne) hbound
  simpa [ENNReal.toReal_mul] using htoReal

private noncomputable def cesaroLinearMap : L2UnitInterval →ₗ[ℝ] L2UnitInterval where
  toFun x := (memLp_cesaroFun x).toLp (cesaroFun x)
  map_add' x y := by
    refine Lp.ext ?_
    filter_upwards [(memLp_cesaroFun (x + y)).coeFn_toLp,
      Lp.coeFn_add ((memLp_cesaroFun x).toLp (cesaroFun x))
        ((memLp_cesaroFun y).toLp (cesaroFun y)),
      (memLp_cesaroFun x).coeFn_toLp, (memLp_cesaroFun y).coeFn_toLp,
      ae_integrable_cesaro_mul x, ae_integrable_cesaro_mul y]
      with s hxy hadd hx hy hintx hinty
    rw [hxy, hadd, Pi.add_apply, hx, hy]
    dsimp only [cesaroFun]
    have hcongr : (fun t ↦ cesaroKernel s t * (x + y) t) =ᵐ[unitIntervalIooMeasure]
        fun t ↦ cesaroKernel s t * x t + cesaroKernel s t * y t := by
      filter_upwards [Lp.coeFn_add x y] with t ht
      rw [ht, Pi.add_apply, mul_add]
    rw [integral_congr_ae hcongr, integral_add hintx hinty]
  map_smul' c x := by
    refine Lp.ext ?_
    filter_upwards [(memLp_cesaroFun (c • x)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_cesaroFun x).toLp (cesaroFun x)),
      (memLp_cesaroFun x).coeFn_toLp] with s hcx hsmul hx
    rw [RingHom.id_apply, hcx, hsmul, Pi.smul_apply, smul_eq_mul, hx]
    dsimp only [cesaroFun]
    have hcongr : (fun t ↦ cesaroKernel s t * (c • x) t) =ᵐ[unitIntervalIooMeasure]
        fun t ↦ c * (cesaroKernel s t * x t) := by
      filter_upwards [Lp.coeFn_smul c x] with t ht
      rw [ht, Pi.smul_apply, smul_eq_mul]
      ring
    rw [integral_congr_ae hcongr, integral_const_mul]

/-- The continuous Cesàro averaging operator on `L2UnitInterval`:
`(cesaroOp x) s = s⁻¹ * ∫ t in (0, s), x t`. -/
noncomputable def cesaroOp : L2UnitInterval →L[ℝ] L2UnitInterval :=
  cesaroLinearMap.mkContinuous 2 norm_cesaroLp_le

/-- Operator norm bound `‖cesaroOp‖ ≤ 2` (continuous Hardy's inequality on `L²(0, 1)`). -/
theorem norm_cesaroOp_le : ‖cesaroOp‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ zero_le_two norm_cesaroLp_le

private theorem integral_unitInterval_eq_Ioc (f : ℝ → ℝ) :
    ∫ t, f t ∂unitIntervalIooMeasure = ∫ t in Set.Ioc (0 : ℝ) 1, f t := by
  rw [unitIntervalIooMeasure_eq_Ioc]

/-- Almost-everywhere kernel integral formula for `cesaroOp x`. -/
theorem coeFn_cesaroOp (x : L2UnitInterval) :
    ⇑(cesaroOp x) =ᵐ[unitIntervalIooMeasure]
      fun s ↦ ∫ t in Set.Ioo (0 : ℝ) s, s⁻¹ * x t := by
  have h1 : ⇑(cesaroOp x) =ᵐ[unitIntervalIooMeasure] cesaroFun x :=
    (memLp_cesaroFun x).coeFn_toLp
  filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with s hs_eq hs_ioo
  rw [hs_eq]
  dsimp only [cesaroFun]
  rw [integral_unitInterval_eq_Ioc, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioo]
  congr 1 with t
  by_cases ht1 : t ∈ Set.Ioc (0 : ℝ) 1 <;> by_cases ht2 : t ∈ Set.Ioo (0 : ℝ) s
  · simp only [Set.indicator_of_mem ht1, Set.indicator_of_mem ht2,
      cesaroKernel_of_lt ht2.2 hs_ioo.1]
  · have hle : s ≤ t := by
      by_contra! hlt
      exact ht2 ⟨ht1.1, hlt⟩
    simp only [Set.indicator_of_mem ht1, Set.indicator_of_notMem ht2,
      cesaroKernel_of_le (Or.inl hle), zero_mul]
  · exact absurd ⟨ht2.1, ht2.2.le.trans hs_ioo.2.le⟩ ht1
  · simp only [Set.indicator_of_notMem ht1, Set.indicator_of_notMem ht2]

/-- Injectivity of `cesaroOp` on `L2UnitInterval`. -/
theorem cesaroOp_injective : Function.Injective cesaroOp := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply simpleIntOp_injective
  rw [map_zero]
  refine Lp.ext ?_
  have hzero : ⇑(cesaroOp x) =ᵐ[unitIntervalIooMeasure] 0 := by
    rw [hx]
    exact Lp.coeFn_zero ℝ 2 unitIntervalIooMeasure
  filter_upwards [coeFn_simpleIntOp x, coeFn_cesaroOp x, hzero,
    Lp.coeFn_zero ℝ 2 unitIntervalIooMeasure, ae_restrict_mem measurableSet_Ioo]
    with s hsimp hces hzs h0s hs_ioo
  have hces0 : ∫ t in Set.Ioo (0 : ℝ) s, s⁻¹ * x t = 0 := by
    rw [← hces, hzs]
    rfl
  rw [integral_const_mul, mul_eq_zero] at hces0
  rcases hces0 with hsinv | hint0
  · exact absurd hsinv (inv_ne_zero hs_ioo.1.ne')
  · rw [hsimp, intervalIntegral.integral_of_le hs_ioo.1.le, integral_Ioc_eq_integral_Ioo, hint0,
      h0s]
    rfl

/-- Failure of `cesaroOp` to be bounded below: no `c > 0` satisfies `c * ‖x‖ ≤ ‖cesaroOp x‖`
for all `x : L2UnitInterval`. -/
theorem not_boundedBelow_cesaroOp :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ x : L2UnitInterval, c * ‖x‖ ≤ ‖cesaroOp x‖ := by
  rintro ⟨c, hc, hbound⟩
  have hnorm_le : ∀ k : ℕ,
      ‖cesaroOp (halfCosHilbertBasis k)‖ ^ 2 ≤ 4 / (((k : ℝ) + 1 / 2) * Real.pi) := by
    intro k
    let ω : ℝ := ((k : ℝ) + 1 / 2) * Real.pi
    have hω_pos : 0 < ω := by dsimp only [ω]; positivity
    have hω_ge1 : 1 ≤ ω := by
      have h1 : (1 / 2 : ℝ) ≤ (k : ℝ) + 1 / 2 :=
        le_add_of_nonneg_left (Nat.cast_nonneg k)
      have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      dsimp only [ω]
      nlinarith
    have hae_val : ⇑(cesaroOp (halfCosHilbertBasis k)) =ᵐ[unitIntervalIooMeasure]
        fun s ↦ Real.sqrt 2 * (Real.sin (ω * s) / (ω * s)) := by
      have hsimp := simpleIntOp_halfCosHilbertBasis k
      filter_upwards [coeFn_cesaroOp (halfCosHilbertBasis k),
        coeFn_simpleIntOp (halfCosHilbertBasis k),
        Lp.coeFn_smul ((2 : ℝ) / ((2 * k + 1) * Real.pi)) (halfSinHilbertBasis k),
        coeFn_halfSinHilbertBasis k, ae_restrict_mem measurableSet_Ioo]
        with s hces hs1 hsmul hsin hs_ioo
      have h1 : ∫ t in Set.Ioo (0 : ℝ) s, (halfCosHilbertBasis k) t =
          ((2 : ℝ) / ((2 * k + 1) * Real.pi)) * halfSinFun k s := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs_ioo.1.le,
          ← hs1, hsimp, hsmul, Pi.smul_apply, smul_eq_mul, hsin]
      rw [hces, integral_const_mul, h1, halfSinFun_def]
      have hω_eq : (2 : ℝ) / ((2 * (k : ℝ) + 1) * Real.pi) = ω⁻¹ := by
        dsimp only [ω]
        field_simp
      rw [hω_eq]
      dsimp only [ω]
      field_simp [hs_ioo.1.ne', hω_pos.ne']
    have hsq : ‖cesaroOp (halfCosHilbertBasis k)‖ ^ 2 =
        ∫ s in Set.Ioo (0 : ℝ) 1, 2 * (Real.sin (ω * s) / (ω * s)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      simp_rw [RCLike.inner_apply, conj_trivial]
      refine integral_congr_ae ?_
      filter_upwards [hae_val] with s hs
      rw [hs]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      calc (Real.sqrt 2 * (Real.sin (ω * s) / (ω * s))) *
            (Real.sqrt 2 * (Real.sin (ω * s) / (ω * s)))
          = (Real.sqrt 2 * Real.sqrt 2) * (Real.sin (ω * s) / (ω * s)) ^ 2 := by ring
        _ = 2 * (Real.sin (ω * s) / (ω * s)) ^ 2 := by rw [h2]
    let δ : ℝ := ω⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr hω_pos
    have hδ_le1 : δ ≤ 1 := inv_le_one_of_one_le₀ hω_ge1
    have hpoint : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        2 * (Real.sin (ω * s) / (ω * s)) ^ 2 ≤
          (Set.Ioo (0 : ℝ) δ).indicator (fun _ ↦ (2 : ℝ)) s +
          (Set.Ico δ 1).indicator (fun s ↦ 2 / ω ^ 2 * s ^ (-2 : ℝ)) s := by
      intro s hs
      have hsin_le1 : (Real.sin (ω * s) / (ω * s)) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_div, div_le_one (abs_pos.mpr (mul_pos hω_pos hs.1).ne')]
        exact Real.abs_sin_le_abs
      have hsin_le2 : (Real.sin (ω * s) / (ω * s)) ^ 2 ≤ ω⁻¹ ^ 2 * s ^ (-2 : ℝ) := by
        have h1 : |Real.sin (ω * s)| ≤ 1 := Real.abs_sin_le_one _
        have h2 : (Real.sin (ω * s)) ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one]
          exact h1
        have hs_inv : s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by
          rw [Real.rpow_neg hs.1.le]
          norm_num
        rw [hs_inv]
        calc (Real.sin (ω * s) / (ω * s)) ^ 2
            = Real.sin (ω * s) ^ 2 * (ω⁻¹ ^ 2 * (s ^ 2)⁻¹) := by
                field_simp [hω_pos.ne', hs.1.ne']
          _ ≤ 1 * (ω⁻¹ ^ 2 * (s ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = ω⁻¹ ^ 2 * (s ^ 2)⁻¹ := one_mul _
      rcases lt_or_ge s δ with hs_lt | hs_ge
      · have hm1 : s ∈ Set.Ioo (0 : ℝ) δ := ⟨hs.1, hs_lt⟩
        have hm2 : s ∉ Set.Ico δ 1 := fun h ↦ hs_lt.not_ge h.1
        simp only [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, add_zero]
        linarith [hsin_le1]
      · have hm1 : s ∉ Set.Ioo (0 : ℝ) δ := fun h ↦ hs_ge.not_gt h.2
        have hm2 : s ∈ Set.Ico δ 1 := ⟨hs_ge, hs.2⟩
        simp only [Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2, zero_add]
        have hs_inv : s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by
          rw [Real.rpow_neg hs.1.le]
          norm_num
        rw [hs_inv] at hsin_le2 ⊢
        calc 2 * (Real.sin (ω * s) / (ω * s)) ^ 2
            ≤ 2 * (ω⁻¹ ^ 2 * (s ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hsin_le2 zero_le_two
          _ = 2 / ω ^ 2 * (s ^ 2)⁻¹ := by field_simp [hω_pos.ne', hs.1.ne']
    have hint_lhs : IntegrableOn (fun s ↦ 2 * (Real.sin (ω * s) / (ω * s)) ^ 2)
        (Set.Ioo (0 : ℝ) 1) volume := by
      have hmem : MemLp (fun s ↦ Real.sqrt 2 * (Real.sin (ω * s) / (ω * s))) 2
          unitIntervalIooMeasure :=
        (Lp.memLp (cesaroOp (halfCosHilbertBasis k))).ae_eq hae_val
      have hsq_int : IntegrableOn
          (fun s ↦ (Real.sqrt 2 * (Real.sin (ω * s) / (ω * s))) ^ 2) (Set.Ioo 0 1) volume :=
        (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
      refine hsq_int.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      calc (Real.sqrt 2 * (Real.sin (ω * s) / (ω * s))) ^ 2
          = (Real.sqrt 2 * Real.sqrt 2) * (Real.sin (ω * s) / (ω * s)) ^ 2 := by ring
        _ = 2 * (Real.sin (ω * s) / (ω * s)) ^ 2 := by rw [h2]
    have hint_1 : Integrable ((Set.Ioo (0 : ℝ) δ).indicator (fun _ ↦ (2 : ℝ)))
        unitIntervalIooMeasure :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr
        ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (2 : ℝ))
          (Set.Icc 0 δ)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)).restrict
    have hint_2 : Integrable ((Set.Ico δ 1).indicator (fun s ↦ 2 / ω ^ 2 * s ^ (-2 : ℝ)))
        unitIntervalIooMeasure := by
      have hcont : ContinuousOn (fun s : ℝ ↦ 2 / ω ^ 2 * s ^ (-2 : ℝ)) (Set.Icc δ 1) := by
        refine ContinuousOn.mul continuousOn_const ?_
        exact ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (hδ_pos.trans_le hs.1).ne'
      exact ((integrable_indicator_iff measurableSet_Ico).mpr
        (hcont.integrableOn_Icc.mono_set Ico_subset_Icc_self)).restrict
    have hmono := setIntegral_mono_on hint_lhs (hint_1.add hint_2) measurableSet_Ioo hpoint
    have hadd_eq : ∫ x in Set.Ioo (0 : ℝ) 1,
          ((Set.Ioo (0 : ℝ) δ).indicator (fun _ ↦ (2 : ℝ)) x +
            (Set.Ico δ 1).indicator (fun s ↦ 2 / ω ^ 2 * s ^ (-2 : ℝ)) x) =
        (∫ s in Set.Ioo (0 : ℝ) 1, (Set.Ioo (0 : ℝ) δ).indicator (fun _ ↦ (2 : ℝ)) s) +
        (∫ s in Set.Ioo (0 : ℝ) 1,
          (Set.Ico δ 1).indicator (fun s ↦ 2 / ω ^ 2 * s ^ (-2 : ℝ)) s) :=
      integral_add hint_1 hint_2
    change ∫ s in Set.Ioo (0 : ℝ) 1, 2 * (Real.sin (ω * s) / (ω * s)) ^ 2 ≤
      ∫ x in Set.Ioo (0 : ℝ) 1,
        ((Set.Ioo (0 : ℝ) δ).indicator (fun _ ↦ (2 : ℝ)) x +
          (Set.Ico δ 1).indicator (fun s ↦ 2 / ω ^ 2 * s ^ (-2 : ℝ)) x) at hmono
    rw [hadd_eq] at hmono
    have hval1 : ∫ s in Set.Ioo (0 : ℝ) 1, (Set.Ioo (0 : ℝ) δ).indicator (fun _ ↦ (2 : ℝ)) s =
        2 * δ := by
      rw [← integral_indicator measurableSet_Ioo, Set.indicator_indicator,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right hδ_le1),
        integral_indicator_const _ measurableSet_Ioo,
        Real.volume_real_Ioo_of_le hδ_pos.le, sub_zero, smul_eq_mul, mul_comm]
    have hval2 : ∫ s in Set.Ioo (0 : ℝ) 1,
          (Set.Ico δ 1).indicator (fun s ↦ 2 / ω ^ 2 * s ^ (-2 : ℝ)) s ≤
        2 / ω := by
      have hrpow_ne : (-2 : ℝ) ≠ -1 := by norm_num
      rw [← integral_indicator measurableSet_Ioo, Set.indicator_indicator,
        Set.inter_eq_right.mpr (Set.Ico_subset_Ioo_left hδ_pos),
        integral_indicator measurableSet_Ico, integral_const_mul,
        integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ_le1,
        integral_rpow (Or.inr ⟨hrpow_ne, Set.notMem_uIcc_of_lt hδ_pos zero_lt_one⟩)]
      have hpow_eq : ((1 : ℝ) ^ (-2 + 1 : ℝ) - δ ^ (-2 + 1 : ℝ)) / (-2 + 1 : ℝ) =
          ω - 1 := by
        have hexp : (-2 + 1 : ℝ) = -1 := by norm_num
        rw [hexp, Real.one_rpow, Real.rpow_neg_one]
        dsimp only [δ]
        rw [inv_inv]
        ring
      rw [hpow_eq]
      have hdiv_eq : 2 / ω ^ 2 * (ω - 1) = 2 / ω - 2 / ω ^ 2 := by
        field_simp [hω_pos.ne']
      rw [hdiv_eq]
      exact sub_le_self _ (by positivity)
    calc ‖cesaroOp (halfCosHilbertBasis k)‖ ^ 2
        = ∫ s in Set.Ioo (0 : ℝ) 1, 2 * (Real.sin (ω * s) / (ω * s)) ^ 2 := hsq
      _ ≤ (∫ s in Set.Ioo (0 : ℝ) 1, (Set.Ioo (0 : ℝ) δ).indicator (fun _ ↦ (2 : ℝ)) s) +
            (∫ s in Set.Ioo (0 : ℝ) 1,
              (Set.Ico δ 1).indicator (fun s ↦ 2 / ω ^ 2 * s ^ (-2 : ℝ)) s) := hmono
      _ ≤ 2 * δ + 2 / ω := add_le_add hval1.le hval2
      _ = 4 / (((k : ℝ) + 1 / 2) * Real.pi) := by
          dsimp only [δ, ω]
          ring
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / (c ^ 2 * Real.pi))
  have hk_pos : 0 < ((k : ℝ) + 1 / 2) * Real.pi := by positivity
  have hlt : 4 / (((k : ℝ) + 1 / 2) * Real.pi) < c ^ 2 := by
    rw [div_lt_iff₀ hk_pos]
    have h1 : 4 / Real.pi < (k : ℝ) * c ^ 2 := by
      rw [div_lt_iff₀ Real.pi_pos]
      have h2 : 4 / (c ^ 2 * Real.pi) * (c ^ 2 * Real.pi) = 4 :=
        div_mul_cancel₀ 4 (mul_pos (sq_pos_of_pos hc) Real.pi_pos).ne'
      have h3 : 4 / (c ^ 2 * Real.pi) * (c ^ 2 * Real.pi) < (k : ℝ) * (c ^ 2 * Real.pi) :=
        mul_lt_mul_of_pos_right hk (mul_pos (sq_pos_of_pos hc) Real.pi_pos)
      linarith
    have h2 : 4 < (k : ℝ) * c ^ 2 * Real.pi := (div_lt_iff₀ Real.pi_pos).mp h1
    nlinarith [sq_pos_of_pos hc, Real.pi_pos]
  have hbk := hbound (halfCosHilbertBasis k)
  rw [(halfCosHilbertBasis.orthonormal.norm_eq_one k), mul_one] at hbk
  have hsq_c : c ^ 2 ≤ ‖cesaroOp (halfCosHilbertBasis k)‖ ^ 2 :=
    pow_le_pow_left₀ hc.le hbk 2
  linarith [hnorm_le k]

/-- The range of `cesaroOp` is not closed in `L2UnitInterval`. -/
theorem not_isClosed_range_cesaroOp : ¬ IsClosed (Set.range cesaroOp) := by
  intro hclosed
  let R : Submodule ℝ L2UnitInterval :=
    LinearMap.range (cesaroOp : L2UnitInterval →ₗ[ℝ] L2UnitInterval)
  have hcomplete : CompleteSpace R := hclosed.completeSpace_coe
  let T : L2UnitInterval →L[ℝ] R :=
    cesaroOp.codRestrict R fun x ↦ ⟨x, rfl⟩
  have hker : LinearMap.ker (T : L2UnitInterval →ₗ[ℝ] R) = ⊥ :=
    LinearMap.ker_eq_bot.mpr fun x y hxy ↦ cesaroOp_injective (congrArg Subtype.val hxy)
  have hrange : LinearMap.range (T : L2UnitInterval →ₗ[ℝ] R) = ⊤ :=
    LinearMap.range_eq_top.mpr fun ⟨y, x, hxy⟩ ↦ ⟨x, Subtype.ext hxy⟩
  let E := ContinuousLinearEquiv.ofBijective T hker hrange
  have hbound : ∃ c : ℝ, 0 < c ∧ ∀ x : L2UnitInterval, c * ‖x‖ ≤ ‖cesaroOp x‖ := by
    let M : ℝ := max ‖(E.symm : R →L[ℝ] L2UnitInterval)‖ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun x ↦ ?_⟩
    have hx_eq : x = E.symm (T x) := (E.symm_apply_apply x).symm
    have hnorm_x : ‖x‖ ≤ M * ‖cesaroOp x‖ := by
      calc ‖x‖ = ‖E.symm (T x)‖ := congrArg norm hx_eq
        _ ≤ ‖(E.symm : R →L[ℝ] L2UnitInterval)‖ * ‖T x‖ :=
            (E.symm : R →L[ℝ] L2UnitInterval).le_opNorm (T x)
        _ ≤ M * ‖cesaroOp x‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    rw [inv_mul_le_iff₀ hM_pos]
    exact hnorm_x
  exact not_boundedBelow_cesaroOp hbound

private noncomputable def dyadicBlockFun (n : ℕ) (t : ℝ) : ℝ :=
  (Set.Ioo ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ)))).indicator
    (fun _ ↦ (2 : ℝ) ^ (((n : ℝ) + 1) / 2)) t

private theorem dyadic_bounds (n : ℕ) :
    0 < (2 : ℝ) ^ (-(n + 1 : ℤ)) ∧
      (2 : ℝ) ^ (-(n + 1 : ℤ)) < (2 : ℝ) ^ (-(n : ℤ)) ∧
      (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 ∧
      (2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(n + 1 : ℤ)) = (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
  have hpos : 0 < (2 : ℝ) ^ (-(n + 1 : ℤ)) := by positivity
  have hlt : (2 : ℝ) ^ (-(n + 1 : ℤ)) < (2 : ℝ) ^ (-(n : ℤ)) :=
    zpow_lt_zpow_right₀ one_lt_two (by omega)
  have hle1 : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ one_le_two (by omega)
  have hdiff : (2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(n + 1 : ℤ)) = (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
    have h2 : (2 : ℝ) ^ (-(n : ℤ)) = 2 * (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
      have hexp : -(n : ℤ) = 1 + (-(n + 1 : ℤ)) := by omega
      rw [hexp, zpow_add₀ two_ne_zero, zpow_one]
    linarith
  exact ⟨hpos, hlt, hle1, hdiff⟩

private theorem memLp_dyadicBlockFun (n : ℕ) :
    MemLp (dyadicBlockFun n) 2 unitIntervalIooMeasure := by
  refine MemLp.of_bound
    ((measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable)
    ((2 : ℝ) ^ (((n : ℝ) + 1) / 2)) (.of_forall fun t ↦ ?_)
  dsimp only [dyadicBlockFun]
  have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (((n : ℝ) + 1) / 2) := Real.rpow_nonneg zero_le_two _
  by_cases ht : t ∈ Set.Ioo ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ)))
  · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg h2nn]
  · rw [Set.indicator_of_notMem ht, norm_zero]
    exact h2nn

private noncomputable def dyadicBlockLp (n : ℕ) : L2UnitInterval :=
  (memLp_dyadicBlockFun n).toLp (dyadicBlockFun n)

private theorem norm_dyadicBlockLp (n : ℕ) : ‖dyadicBlockLp n‖ = 1 := by
  obtain ⟨hpos, hlt, hle1, hdiff⟩ := dyadic_bounds n
  have hsq : ‖dyadicBlockLp n‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    simp_rw [RCLike.inner_apply, conj_trivial]
    have hcongr : ∫ t, dyadicBlockLp n t * dyadicBlockLp n t ∂unitIntervalIooMeasure =
        ∫ t in Set.Ioo (0 : ℝ) 1, dyadicBlockFun n t ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_dyadicBlockFun n).coeFn_toLp] with t ht
      dsimp only [dyadicBlockLp]
      rw [ht, sq]
    have hsub : Set.Ioo ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ))) ⊆
        Set.Ioo (0 : ℝ) 1 :=
      Set.Ioo_subset_Ioo hpos.le hle1
    have hind : ∫ t in Set.Ioo (0 : ℝ) 1, dyadicBlockFun n t ^ 2 =
        ∫ _t in Set.Ioo ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ))),
          ((2 : ℝ) ^ (((n : ℝ) + 1) / 2)) ^ 2 := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1 with t
      by_cases ht1 : t ∈ Set.Ioo (0 : ℝ) 1 <;>
        by_cases ht2 : t ∈ Set.Ioo ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ)))
      · simp only [Set.indicator_of_mem ht1, Set.indicator_of_mem ht2, dyadicBlockFun]
      · simp only [Set.indicator_of_mem ht1, Set.indicator_of_notMem ht2, dyadicBlockFun, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      · exact absurd (hsub ht2) ht1
      · simp only [Set.indicator_of_notMem ht1, Set.indicator_of_notMem ht2]
    rw [hcongr, hind, setIntegral_const, Real.volume_real_Ioo_of_le hlt.le, hdiff, smul_eq_mul]
    have hpow : ((2 : ℝ) ^ (((n : ℝ) + 1) / 2)) ^ 2 = (2 : ℝ) ^ (n + 1 : ℤ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (((n : ℝ) + 1) / 2)) 2,
        ← Real.rpow_mul zero_le_two]
      have hexp : (((n : ℝ) + 1) / 2) * (2 : ℕ) = (((n + 1 : ℤ) : ℝ)) := by
        push_cast
        ring
      rw [hexp, Real.rpow_intCast]
    rw [hpow, zpow_neg]
    exact inv_mul_cancel₀ (by positivity)
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (dyadicBlockLp n)])

/-- The continuous Cesàro operator `cesaroOp` is not compact on `L2UnitInterval`. -/
theorem not_isCompactOperator_cesaroOp : ¬ IsCompactOperator cesaroOp := by
  intro hcomp
  obtain ⟨K, hK_comp, hK_nhds⟩ := hcomp
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hK_nhds
  let s : ℝ := r / 2
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hmem_K : ∀ n : ℕ, cesaroOp (s • dyadicBlockLp n) ∈ K := fun n ↦ by
    apply hr_sub
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le,
      norm_dyadicBlockLp n, mul_one]
    dsimp only [s]
    linarith
  have htb_seq : TotallyBounded (Set.range (fun n ↦ cesaroOp (s • dyadicBlockLp n))) := by
    refine hK_comp.totallyBounded.subset ?_
    rintro _ ⟨n, rfl⟩
    exact hmem_K n
  rw [Metric.totallyBounded_iff] at htb_seq
  obtain ⟨t, ht_fin, hcov⟩ := htb_seq (s / 10) (by positivity)
  have hinf : ∃ m n : ℕ, m < n ∧
      dist (cesaroOp (dyadicBlockLp m)) (cesaroOp (dyadicBlockLp n)) < 1 / 5 := by
    have hpig : ∃ y ∈ t,
        Set.Infinite {n : ℕ | cesaroOp (s • dyadicBlockLp n) ∈ Metric.ball y (s / 10)} := by
      by_contra! hfin
      have huniv : (Set.univ : Set ℕ) =
          ⋃ y ∈ t, {n : ℕ | cesaroOp (s • dyadicBlockLp n) ∈ Metric.ball y (s / 10)} := by
        ext n
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
        have hmem := hcov ⟨n, rfl⟩
        simpa [Set.mem_iUnion₂] using hmem
      have hfin_univ : (Set.univ : Set ℕ).Finite := by
        rw [huniv]
        exact ht_fin.biUnion fun y hy ↦ hfin y hy
      exact Set.infinite_univ hfin_univ
    obtain ⟨y, _, hy_inf⟩ := hpig
    obtain ⟨m, hm⟩ := hy_inf.nonempty
    obtain ⟨n, hn, hmn_ne⟩ := (hy_inf.sdiff (Set.finite_singleton m)).nonempty
    have hmn_ne' : n ≠ m := fun h ↦ hmn_ne (Set.mem_singleton_iff.mpr h)
    have hscale : ∀ u v : ℕ,
        dist (cesaroOp (s • dyadicBlockLp u)) (cesaroOp (s • dyadicBlockLp v)) =
          s * dist (cesaroOp (dyadicBlockLp u)) (cesaroOp (dyadicBlockLp v)) := fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, map_smul, map_smul, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hs_pos.le]
    rcases lt_or_gt_of_ne hmn_ne' with hnm | hmn
    · refine ⟨n, m, hnm, ?_⟩
      have h1 : s * dist (cesaroOp (dyadicBlockLp n)) (cesaroOp (dyadicBlockLp m)) <
          s / 10 + s / 10 := by
        rw [← hscale]
        calc dist (cesaroOp (s • dyadicBlockLp n)) (cesaroOp (s • dyadicBlockLp m))
            ≤ dist (cesaroOp (s • dyadicBlockLp n)) y +
                dist y (cesaroOp (s • dyadicBlockLp m)) :=
              dist_triangle _ _ _
          _ = dist (cesaroOp (s • dyadicBlockLp n)) y +
                dist (cesaroOp (s • dyadicBlockLp m)) y := by
              rw [dist_comm y]
          _ < s / 10 + s / 10 := add_lt_add (Metric.mem_ball.mp hn) (Metric.mem_ball.mp hm)
      nlinarith
    · refine ⟨m, n, hmn, ?_⟩
      have h1 : s * dist (cesaroOp (dyadicBlockLp m)) (cesaroOp (dyadicBlockLp n)) <
          s / 10 + s / 10 := by
        rw [← hscale]
        calc dist (cesaroOp (s • dyadicBlockLp m)) (cesaroOp (s • dyadicBlockLp n))
            ≤ dist (cesaroOp (s • dyadicBlockLp m)) y +
                dist y (cesaroOp (s • dyadicBlockLp n)) :=
              dist_triangle _ _ _
          _ = dist (cesaroOp (s • dyadicBlockLp m)) y +
                dist (cesaroOp (s • dyadicBlockLp n)) y := by
              rw [dist_comm y]
          _ < s / 10 + s / 10 := add_lt_add (Metric.mem_ball.mp hm) (Metric.mem_ball.mp hn)
      nlinarith
  obtain ⟨m, n, hmn, hdist⟩ := hinf
  obtain ⟨hpos_n, hlt_n, hle1_n, hdiff_n⟩ := dyadic_bounds n
  let a_n : ℝ := (2 : ℝ) ^ (-(n + 1 : ℤ))
  let b_n : ℝ := (2 : ℝ) ^ (-(n : ℤ))
  let c_n : ℝ := (3 / 2 : ℝ) * a_n
  have hc_bounds : a_n < c_n ∧ c_n < b_n ∧ b_n - c_n = a_n / 2 := by
    have hb_eq : b_n = 2 * a_n := by linarith
    refine ⟨by dsimp only [c_n]; linarith, by dsimp only [c_n]; linarith,
      by dsimp only [c_n]; linarith⟩
  let J_n : Set ℝ := Set.Ioo c_n b_n
  have hJ_sub : J_n ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo (hpos_n.trans hc_bounds.1).le hle1_n
  have hm_zero : ∀ s ∈ J_n, ∫ t in Set.Ioo (0 : ℝ) s, dyadicBlockLp m t = 0 := by
    intro s hs
    have hcongr : ∫ t in Set.Ioo (0 : ℝ) s, dyadicBlockLp m t =
        ∫ t in Set.Ioo (0 : ℝ) s, dyadicBlockFun m t := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      exact ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioo_right (hs.2.le.trans hle1_n))
        (memLp_dyadicBlockFun m).coeFn_toLp)
    rw [hcongr]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have htb : t < b_n := ht.2.trans hs.2
    have hbn_le : b_n ≤ (2 : ℝ) ^ (-(m + 1 : ℤ)) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    have ht_not : t ∉ Set.Ioo ((2 : ℝ) ^ (-(m + 1 : ℤ))) ((2 : ℝ) ^ (-(m : ℤ))) :=
      fun h ↦ (htb.trans_le hbn_le).not_gt h.1
    simp only [dyadicBlockFun, Set.indicator_of_notMem ht_not]
  have hn_low : ∀ s ∈ J_n,
      (1 / 3 : ℝ) * (2 : ℝ) ^ (((n : ℝ) + 1) / 2) ≤
        s⁻¹ * ∫ t in Set.Ioo (0 : ℝ) s, dyadicBlockLp n t := by
    intro s hs
    have hcongr : ∫ t in Set.Ioo (0 : ℝ) s, dyadicBlockLp n t =
        ∫ t in Set.Ioo (0 : ℝ) s, dyadicBlockFun n t := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      exact ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioo_right (hs.2.le.trans hle1_n))
        (memLp_dyadicBlockFun n).coeFn_toLp)
    have has : a_n < s := hc_bounds.1.trans hs.1
    have hsub_an : Set.Ioo a_n s ⊆ Set.Ioo (0 : ℝ) s := Set.Ioo_subset_Ioo hpos_n.le le_rfl
    have hind : ∫ t in Set.Ioo (0 : ℝ) s, dyadicBlockFun n t =
        ∫ _t in Set.Ioo a_n s, (2 : ℝ) ^ (((n : ℝ) + 1) / 2) := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1 with t
      by_cases ht1 : t ∈ Set.Ioo (0 : ℝ) s <;> by_cases ht2 : t ∈ Set.Ioo a_n s
      · have htb : t < b_n := ht2.2.trans hs.2
        have hmem_dy : t ∈ Set.Ioo ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ))) :=
          ⟨ht2.1, htb⟩
        simp only [Set.indicator_of_mem ht1, Set.indicator_of_mem ht2, dyadicBlockFun,
          Set.indicator_of_mem hmem_dy]
      · have hnmem_dy : t ∉ Set.Ioo ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ))) :=
          fun h ↦ ht2 ⟨h.1, ht1.2⟩
        simp only [Set.indicator_of_mem ht1, Set.indicator_of_notMem ht2, dyadicBlockFun,
          Set.indicator_of_notMem hnmem_dy]
      · exact absurd (hsub_an ht2) ht1
      · simp only [Set.indicator_of_notMem ht1, Set.indicator_of_notMem ht2]
    rw [hcongr, hind, setIntegral_const, Real.volume_real_Ioo_of_le has.le, smul_eq_mul]
    have hs_pos : 0 < s := hpos_n.trans has
    have hratio : (1 / 3 : ℝ) ≤ s⁻¹ * (s - a_n) := by
      rw [mul_sub, inv_mul_cancel₀ hs_pos.ne', inv_mul_eq_div]
      have has_le : a_n / s ≤ 2 / 3 := by
        rw [div_le_iff₀ hs_pos]
        dsimp only [J_n, c_n] at hs
        linarith [hs.1]
      linarith
    calc (1 / 3 : ℝ) * (2 : ℝ) ^ (((n : ℝ) + 1) / 2)
        ≤ (s⁻¹ * (s - a_n)) * (2 : ℝ) ^ (((n : ℝ) + 1) / 2) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = s⁻¹ * ((s - a_n) * (2 : ℝ) ^ (((n : ℝ) + 1) / 2)) := by ring
  have hnorm_sq : (1 / 18 : ℝ) ≤
      ‖cesaroOp (dyadicBlockLp m) - cesaroOp (dyadicBlockLp n)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    simp_rw [RCLike.inner_apply, conj_trivial]
    have hcongr : ∫ s, (cesaroOp (dyadicBlockLp m) - cesaroOp (dyadicBlockLp n)) s *
          (cesaroOp (dyadicBlockLp m) - cesaroOp (dyadicBlockLp n)) s ∂unitIntervalIooMeasure =
        ∫ s in Set.Ioo (0 : ℝ) 1,
          (cesaroOp (dyadicBlockLp m) s - cesaroOp (dyadicBlockLp n) s) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (cesaroOp (dyadicBlockLp m)) (cesaroOp (dyadicBlockLp n))]
        with s hs
      rw [hs, Pi.sub_apply, sq]
    rw [hcongr]
    have hint_diff : IntegrableOn
        (fun s ↦ (cesaroOp (dyadicBlockLp m) s - cesaroOp (dyadicBlockLp n) s) ^ 2)
        (Set.Ioo (0 : ℝ) 1) volume := by
      have hmem := Lp.memLp (cesaroOp (dyadicBlockLp m) - cesaroOp (dyadicBlockLp n))
      have hint0 := (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
      refine hint0.congr ?_
      filter_upwards [Lp.coeFn_sub (cesaroOp (dyadicBlockLp m)) (cesaroOp (dyadicBlockLp n))]
        with s hs
      rw [hs, Pi.sub_apply]
    have hmono_set : ∫ s in J_n,
          (cesaroOp (dyadicBlockLp m) s - cesaroOp (dyadicBlockLp n) s) ^ 2 ≤
        ∫ s in Set.Ioo (0 : ℝ) 1,
          (cesaroOp (dyadicBlockLp m) s - cesaroOp (dyadicBlockLp n) s) ^ 2 :=
      setIntegral_mono_set hint_diff (.of_forall fun _ ↦ sq_nonneg _)
        hJ_sub.eventuallySubset
    have hae_J : ∀ᵐ s ∂(volume.restrict J_n),
        (1 / 9 : ℝ) * (2 : ℝ) ^ (n + 1 : ℤ) ≤
          (cesaroOp (dyadicBlockLp m) s - cesaroOp (dyadicBlockLp n) s) ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset hJ_sub (coeFn_cesaroOp (dyadicBlockLp m)),
        ae_restrict_of_ae_restrict_of_subset hJ_sub (coeFn_cesaroOp (dyadicBlockLp n))]
        with s hsJ hcm hcn
      have hcm0 : cesaroOp (dyadicBlockLp m) s = 0 := by
        rw [hcm, integral_const_mul, hm_zero s hsJ, mul_zero]
      have hcn_le : (1 / 3 : ℝ) * (2 : ℝ) ^ (((n : ℝ) + 1) / 2) ≤
          cesaroOp (dyadicBlockLp n) s := by
        rw [hcn, integral_const_mul]
        exact hn_low s hsJ
      rw [hcm0, zero_sub, neg_sq]
      have hpow : ((1 / 3 : ℝ) * (2 : ℝ) ^ (((n : ℝ) + 1) / 2)) ^ 2 =
          (1 / 9 : ℝ) * (2 : ℝ) ^ (n + 1 : ℤ) := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (((n : ℝ) + 1) / 2)) 2,
          ← Real.rpow_mul zero_le_two]
        have hexp : (((n : ℝ) + 1) / 2) * (2 : ℕ) = (((n + 1 : ℤ) : ℝ)) := by
          push_cast
          ring
        rw [hexp, Real.rpow_intCast]
        norm_num
      rw [← hpow]
      exact pow_le_pow_left₀ (by positivity) hcn_le 2
    have hint_J : ∫ _s in J_n, (1 / 9 : ℝ) * (2 : ℝ) ^ (n + 1 : ℤ) ≤
        ∫ s in J_n, (cesaroOp (dyadicBlockLp m) s - cesaroOp (dyadicBlockLp n) s) ^ 2 :=
      integral_mono_ae
        ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 / 9 : ℝ) * (2 : ℝ) ^ (n + 1 : ℤ))
          (Set.Icc c_n b_n)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (hint_diff.mono_set hJ_sub) hae_J
    have hval_J : ∫ _s in J_n, (1 / 9 : ℝ) * (2 : ℝ) ^ (n + 1 : ℤ) = (1 / 18 : ℝ) := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hc_bounds.2.1.le, hc_bounds.2.2,
        smul_eq_mul]
      dsimp only [a_n]
      rw [zpow_neg]
      have hne : (2 : ℝ) ^ (n + 1 : ℤ) ≠ 0 := by positivity
      field_simp [hne]
      norm_num
    linarith
  have hdist_sq : dist (cesaroOp (dyadicBlockLp m)) (cesaroOp (dyadicBlockLp n)) ^ 2 < 1 / 25 := by
    rw [dist_eq_norm]
    have h1 : (‖cesaroOp (dyadicBlockLp m) - cesaroOp (dyadicBlockLp n)‖) ^ 2 < (1 / 5 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (by rw [← dist_eq_norm]; exact hdist) (norm_nonneg _) (by norm_num)
    linarith
  rw [← dist_eq_norm] at hnorm_sq
  linarith

end CesaroOperator

end MeasureTheory
