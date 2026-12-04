module

public import PaperLib.Analysis.FractionalCalculus.UnitIntervalBases
public import PaperLib.Analysis.IntegralOperator.RegularKernel
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import PaperLib.Analysis.IntegralOperator.HilleTamarkinCompact
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Topology.Order.DecreasingRearrangement

/-!
# Riemann–Liouville Fractional Integral Operators on $L^2(0, 1)$

Re-exports the Hilbert space $L^2(0, 1)$ (`MeasureTheory.L2UnitInterval`) and its three orthonormal
Hilbert bases (`shiftedLegendreHilbertBasis`, `halfCosHilbertBasis`, `halfSinHilbertBasis`) from
`PaperLib.Analysis.FractionalCalculus.UnitIntervalBases`, and develops the left-sided
Riemann–Liouville fractional integral operators $J^\kappa$ ($\kappa > 0$) on $L^2(0, 1)$:

* **Kernel & boundedness**: `MeasureTheory.rlKernel` and `MeasureTheory.rlOp`, with operator norm
  bound $\|J^\kappa\| \le 1 / \Gamma(\kappa + 1)$ (`MeasureTheory.norm_rlOp_le`) via Schur's test
  and agreement with the pointwise `riemannLiouvilleIntegral`
  (`MeasureTheory.coeFn_rlOp_eq_riemannLiouvilleIntegral`).
* **Fractional semigroup & compactness**: $J^\alpha \circ J^\beta = J^{\alpha + \beta}$
  (`MeasureTheory.rlOp_comp_rlOp`) and compactness of $J^\kappa$ for every $\kappa > 0$
  (`MeasureTheory.isCompactOperator_rlOp`) via bounded truncated kernels.
* **Simple and twofold integration**: `MeasureTheory.simpleIntOp` ($J^1$) and
  `MeasureTheory.twofoldIntOp` ($J^2 = (J^1)^2$), together with the exact Schmidt action
  $J^1(\mathrm{halfCosHilbertBasis}\ n) = \frac{2}{(2n + 1)\pi}\,\mathrm{halfSinHilbertBasis}\ n$
  (`MeasureTheory.simpleIntOp_halfCosHilbertBasis`), exact singular values
  $a_n(J^1) = \frac{2}{(2n + 1)\pi}$ (`MeasureTheory.singularValue_simpleIntOp`), and injectivity
  of $J^\kappa$ for all $\kappa > 0$ (`MeasureTheory.rlOp_injective`).

## Main declarations

* `MeasureTheory.rlKernel`, `MeasureTheory.rlKernel_def`, `MeasureTheory.rlKernel_of_lt`,
  `MeasureTheory.rlKernel_of_le`.
* `MeasureTheory.rlOp`, `MeasureTheory.coeFn_rlOp`,
  `MeasureTheory.coeFn_rlOp_eq_riemannLiouvilleIntegral`, `MeasureTheory.norm_rlOp_le`,
  `MeasureTheory.rlOp_comp_rlOp`, `MeasureTheory.isCompactOperator_rlOp`.
* `MeasureTheory.simpleIntOp`, `MeasureTheory.simpleIntOp_def`, `MeasureTheory.twofoldIntOp`,
  `MeasureTheory.twofoldIntOp_def`, `MeasureTheory.twofoldIntOp_eq_sq`,
  `MeasureTheory.coeFn_simpleIntOp`, `MeasureTheory.coeFn_twofoldIntOp`.
* `MeasureTheory.simpleIntOp_halfCosHilbertBasis`,
  `MeasureTheory.adjoint_simpleIntOp_halfSinHilbertBasis`,
  `MeasureTheory.singularValue_simpleIntOp`, `MeasureTheory.simpleIntOp_injective`,
  `MeasureTheory.rlOp_injective`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Nat NNReal Polynomial Real Topology

namespace MeasureTheory

/-! ### Section 1: Riemann–Liouville Fractional Integral Operators on `L²(0, 1)` -/

section RiemannLiouvilleOps

/-- Left-sided Riemann–Liouville fractional integral kernel
`K_κ(s, t) = (s - t)^{κ - 1} / Γ(κ)` for `t < s`, and `0` otherwise. -/
@[expose] def rlKernel (κ : ℝ) (s t : ℝ) : ℝ :=
  if t < s then (s - t) ^ (κ - 1) / Real.Gamma κ else 0

/-- Definitional formula for `MeasureTheory.rlKernel`. -/
theorem rlKernel_def (κ s t : ℝ) :
    rlKernel κ s t = if t < s then (s - t) ^ (κ - 1) / Real.Gamma κ else 0 := rfl

/-- Branch value of `MeasureTheory.rlKernel` for `t < s`. -/
@[simp, grind =] theorem rlKernel_of_lt {κ s t : ℝ} (h : t < s) :
    rlKernel κ s t = (s - t) ^ (κ - 1) / Real.Gamma κ := by
  simp [rlKernel_def, h]

/-- Branch value of `MeasureTheory.rlKernel` for `s ≤ t`. -/
@[simp, grind =] theorem rlKernel_of_le {κ s t : ℝ} (h : s ≤ t) :
    rlKernel κ s t = 0 := by
  simp [rlKernel_def, not_lt.mpr h]

/-- Nonnegativity of `MeasureTheory.rlKernel` for `0 < κ`. -/
theorem rlKernel_nonneg {κ : ℝ} (hκ : 0 < κ) (s t : ℝ) :
    0 ≤ rlKernel κ s t := by
  rw [rlKernel_def]
  split_ifs with h
  · exact div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr h.le) _)
      (Real.Gamma_pos_of_pos hκ).le
  · exact le_rfl

/-- Joint measurability of `uncurry (MeasureTheory.rlKernel κ)`. -/
theorem measurable_uncurry_rlKernel (κ : ℝ) :
    Measurable (uncurry (rlKernel κ)) := by
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
  exact ((measurable_fst.sub measurable_snd).pow_const _).div_const _

/-- Integrability of `t ↦ (b - t) ^ (κ - 1)` on `(a, b)` for `0 < κ` and `a ≤ b`. -/
theorem integrableOn_Ioo_sub_rpow {κ a b : ℝ} (hκ : 0 < κ) (hab : a ≤ b) :
    IntegrableOn (fun t ↦ (b - t) ^ (κ - 1)) (Set.Ioo a b) volume := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (κ - 1)) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint' : IntervalIntegrable (fun t ↦ (b - t) ^ (κ - 1)) volume a b := by
    simpa [sub_self] using (hint.comp_sub_left b).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hint'

/-- Exact integral `∫ t in Ioo a b, (b - t) ^ (κ - 1) = (b - a) ^ κ / κ` for `0 < κ`. -/
theorem integral_Ioo_sub_rpow {κ a b : ℝ} (hκ : 0 < κ) (hab : a ≤ b) :
    ∫ t in Set.Ioo a b, (b - t) ^ (κ - 1) = (b - a) ^ κ / κ := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (κ - 1))
    (a := a) (b := b) b
  simp only [sub_self] at hsub
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, hsub,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel,
    Real.zero_rpow hκ.ne', sub_zero]

/-- Integrability of `s ↦ (s - a) ^ (κ - 1)` on `(a, b)` for `0 < κ` and `a ≤ b`. -/
theorem integrableOn_Ioo_rpow_sub {κ a b : ℝ} (hκ : 0 < κ) (hab : a ≤ b) :
    IntegrableOn (fun s ↦ (s - a) ^ (κ - 1)) (Set.Ioo a b) volume := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (κ - 1)) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint' : IntervalIntegrable (fun s ↦ (s - a) ^ (κ - 1)) volume a b := by
    simpa [sub_self] using hint.comp_sub_right a
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hint'

/-- Exact integral `∫ s in Ioo a b, (s - a) ^ (κ - 1) = (b - a) ^ κ / κ` for `0 < κ`. -/
theorem integral_Ioo_rpow_sub {κ a b : ℝ} (hκ : 0 < κ) (hab : a ≤ b) :
    ∫ s in Set.Ioo a b, (s - a) ^ (κ - 1) = (b - a) ^ κ / κ := by
  have hsub := intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ (κ - 1))
    (a := a) (b := b) a
  simp only [sub_self] at hsub
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, hsub,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel,
    Real.zero_rpow hκ.ne', sub_zero]

private def rlSchurBound (κ : ℝ) (hκ : 0 < κ) : ℝ≥0 :=
  ⟨1 / Real.Gamma (κ + 1), div_nonneg zero_le_one (Real.Gamma_pos_of_pos (by linarith)).le⟩

private theorem rlKernel_row_bound {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ s ∂unitIntervalIooMeasure,
      ∫⁻ t, ‖rlKernel κ s t‖ₑ ∂unitIntervalIooMeasure ≤ rlSchurBound κ hκ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hG : 0 < Real.Gamma κ := Real.Gamma_pos_of_pos hκ
  have hint : Integrable (fun t ↦ rlKernel κ s t) unitIntervalIooMeasure := by
    have hsub : Integrable
        ((Set.Ioo 0 s).indicator fun t ↦ (s - t) ^ (κ - 1) / Real.Gamma κ) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr
        ((integrableOn_Ioo_sub_rpow hκ hs.1.le).div_const _)
    refine hsub.restrict.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rcases lt_or_ge t s with hts | hst
    · simp [ht.1, hts]
    · simp [not_lt.mpr hst, rlKernel_of_le hst]
  have hval : ∫ t, rlKernel κ s t ∂unitIntervalIooMeasure ≤ 1 / Real.Gamma (κ + 1) := by
    have heq : ∫ t, rlKernel κ s t ∂unitIntervalIooMeasure =
        ∫ t in Set.Ioo 0 s, (s - t) ^ (κ - 1) / Real.Gamma κ := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1 with t
      by_cases ht1 : t ∈ Set.Ioo (0 : ℝ) 1 <;> by_cases hts : t ∈ Set.Ioo (0 : ℝ) s
      · simp [ht1, hts, rlKernel_of_lt hts.2]
      · have hle : s ≤ t := by
          by_contra! hlt
          exact hts ⟨ht1.1, hlt⟩
        simp [ht1, hts, rlKernel_of_le hle]
      · exact absurd (Set.Ioo_subset_Ioo_right hs.2.le hts) ht1
      · simp [ht1, hts]
    rw [heq, integral_div, integral_Ioo_sub_rpow hκ hs.1.le, sub_zero, div_div,
      ← Real.Gamma_add_one hκ.ne']
    exact div_le_div_of_nonneg_right (Real.rpow_le_one hs.1.le hs.2.le hκ.le)
      (Real.Gamma_pos_of_pos (by linarith)).le
  have hen : (fun t ↦ ‖rlKernel κ s t‖ₑ) = fun t ↦ ENNReal.ofReal (rlKernel κ s t) :=
    funext fun t ↦ Real.eNorm_of_nonneg (rlKernel_nonneg hκ s t)
  rw [hen, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall (rlKernel_nonneg hκ s))]
  exact (ENNReal.ofReal_le_ofReal hval).trans_eq
    (ENNReal.ofReal_coe_nnreal (p := rlSchurBound κ hκ))

private theorem rlKernel_col_bound {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ t ∂unitIntervalIooMeasure,
      ∫⁻ s, ‖rlKernel κ s t‖ₑ ∂unitIntervalIooMeasure ≤ rlSchurBound κ hκ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hG : 0 < Real.Gamma κ := Real.Gamma_pos_of_pos hκ
  have hint : Integrable (fun s ↦ rlKernel κ s t) unitIntervalIooMeasure := by
    have hsub : Integrable
        ((Set.Ioo t 1).indicator fun s ↦ (s - t) ^ (κ - 1) / Real.Gamma κ) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr
        ((integrableOn_Ioo_rpow_sub hκ ht.2.le).div_const _)
    refine hsub.restrict.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rcases lt_or_ge t s with hst | hts
    · simp [hs.2, hst]
    · simp [not_lt.mpr hts, rlKernel_of_le hts]
  have hval : ∫ s, rlKernel κ s t ∂unitIntervalIooMeasure ≤ 1 / Real.Gamma (κ + 1) := by
    have heq : ∫ s, rlKernel κ s t ∂unitIntervalIooMeasure =
        ∫ s in Set.Ioo t 1, (s - t) ^ (κ - 1) / Real.Gamma κ := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1 with s
      by_cases hs1 : s ∈ Set.Ioo (0 : ℝ) 1 <;> by_cases hst : s ∈ Set.Ioo t 1
      · simp [hs1, hst, rlKernel_of_lt hst.1]
      · have hle : s ≤ t := by
          by_contra! hlt
          exact hst ⟨hlt, hs1.2⟩
        simp [hs1, hst, rlKernel_of_le hle]
      · exact absurd (Set.Ioo_subset_Ioo_left ht.1.le hst) hs1
      · simp [hs1, hst]
    rw [heq, integral_div, integral_Ioo_rpow_sub hκ ht.2.le, div_div,
      ← Real.Gamma_add_one hκ.ne']
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_one (sub_nonneg.mpr ht.2.le) (sub_le_self 1 ht.1.le) hκ.le)
      (Real.Gamma_pos_of_pos (by linarith)).le
  have hen : (fun s ↦ ‖rlKernel κ s t‖ₑ) = fun s ↦ ENNReal.ofReal (rlKernel κ s t) :=
    funext fun s ↦ Real.eNorm_of_nonneg (rlKernel_nonneg hκ s t)
  rw [hen, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun s ↦ rlKernel_nonneg hκ s t)]
  exact (ENNReal.ofReal_le_ofReal hval).trans_eq
    (ENNReal.ofReal_coe_nnreal (p := rlSchurBound κ hκ))

/-- Left-sided Riemann–Liouville fractional integral operator `J^κ` on `L2UnitInterval` for
`0 < κ`. -/
noncomputable def rlOp (κ : ℝ) (hκ : 0 < κ) : L2UnitInterval →L[ℝ] L2UnitInterval :=
  scalarKernelCLM (rlKernel κ) 2 (measurable_uncurry_rlKernel κ).aestronglyMeasurable
    (rlKernel_row_bound hκ) (rlKernel_col_bound hκ)

private theorem coeFn_rlOp_kernel {κ : ℝ} (hκ : 0 < κ) (x : L2UnitInterval) :
    ⇑(rlOp κ hκ x) =ᵐ[unitIntervalIooMeasure]
      fun s ↦ ∫ t, rlKernel κ s t * x t ∂unitIntervalIooMeasure := by
  dsimp only [rlOp]
  exact coeFn_scalarKernelCLM (K := rlKernel κ) (p := 2)
    (hK := (measurable_uncurry_rlKernel κ).aestronglyMeasurable)
    (hA := rlKernel_row_bound hκ) (hB := rlKernel_col_bound hκ) x

private theorem nnreal_rpow_one_sub_mul_self (B : ℝ≥0) :
    ((B ^ (1 - (2 : ℝ≥0∞).toReal⁻¹) * B ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ≥0) : ℝ) = B := by
  have hp : (1 - (2 : ℝ≥0∞).toReal⁻¹) + (2 : ℝ≥0∞).toReal⁻¹ = 1 := sub_add_cancel _ _
  rw [← NNReal.rpow_add' (by positivity), hp, NNReal.rpow_one]

/-- Schur's test operator-norm bound `‖J^κ‖ ≤ 1 / Γ(κ + 1)` on `L2UnitInterval`. -/
theorem norm_rlOp_le {κ : ℝ} (hκ : 0 < κ) :
    ‖rlOp κ hκ‖ ≤ 1 / Real.Gamma (κ + 1) := by
  dsimp only [rlOp]
  have h := norm_scalarKernelCLM_le (K := rlKernel κ) (p := 2)
    (hK := (measurable_uncurry_rlKernel κ).aestronglyMeasurable)
    (hA := rlKernel_row_bound hκ) (hB := rlKernel_col_bound hκ)
  rw [nnreal_rpow_one_sub_mul_self] at h
  exact h

/-- Almost-everywhere integral formula for `rlOp κ hκ x` on `(0, 1)`. -/
theorem coeFn_rlOp {κ : ℝ} (hκ : 0 < κ) (x : L2UnitInterval) :
    ⇑(rlOp κ hκ x) =ᵐ[unitIntervalIooMeasure]
      fun s ↦ ∫ t in Set.Ioo 0 s, (s - t) ^ (κ - 1) / Real.Gamma κ * x t := by
  filter_upwards [coeFn_rlOp_kernel hκ x, ae_restrict_mem measurableSet_Ioo] with s hs hsm
  rw [hs, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  congr 1 with t
  by_cases ht1 : t ∈ Set.Ioo (0 : ℝ) 1 <;> by_cases hts : t ∈ Set.Ioo (0 : ℝ) s
  · simp [ht1, hts, rlKernel_of_lt hts.2]
  · have hle : s ≤ t := by
      by_contra! hlt
      exact hts ⟨ht1.1, hlt⟩
    simp [ht1, hts, rlKernel_of_le hle]
  · exact absurd (Set.Ioo_subset_Ioo_right hsm.2.le hts) ht1
  · simp [ht1, hts]

/-- Pointwise a.e. identification of `rlOp κ hκ x` with `MeasureTheory.riemannLiouvilleIntegral`. -/
theorem coeFn_rlOp_eq_riemannLiouvilleIntegral {κ : ℝ} (hκ : 0 < κ) (x : L2UnitInterval) :
    ⇑(rlOp κ hκ x) =ᵐ[unitIntervalIooMeasure]
      fun s ↦ riemannLiouvilleIntegral κ 0 x s := by
  filter_upwards [coeFn_rlOp hκ x] with s hs
  simpa [riemannLiouvilleIntegral_def, smul_eq_mul] using hs

private theorem integral_rlKernel_mul_rlKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {r s : ℝ} (hr : 0 ≤ r) (hs : s ≤ 1) :
    ∫ t, rlKernel α s t * rlKernel β t r ∂unitIntervalIooMeasure = rlKernel (α + β) s r := by
  by_cases hrs : r < s
  · rw [rlKernel_of_lt hrs]
    have hset : Set.Ioo r s ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo hr hs
    have heq : ∫ t, rlKernel α s t * rlKernel β t r ∂unitIntervalIooMeasure =
        (Real.Gamma β)⁻¹ * riemannLiouvilleIntegral α r (fun t ↦ (t - r) ^ (β - 1)) s := by
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul,
        ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1 with t
      by_cases ht1 : t ∈ Set.Ioo (0 : ℝ) 1 <;> by_cases htrs : t ∈ Set.Ioo r s
      · simp only [Set.indicator_of_mem ht1, Set.indicator_of_mem htrs,
          rlKernel_of_lt htrs.2, rlKernel_of_lt htrs.1, smul_eq_mul]
        ring
      · have hzero : rlKernel α s t * rlKernel β t r = 0 := by
          rcases le_or_gt t r with htr | hrt
          · simp [rlKernel_of_le htr]
          · have hst : s ≤ t := by
              by_contra! hts
              exact htrs ⟨hrt, hts⟩
            simp [rlKernel_of_le hst]
        simp [ht1, htrs, hzero]
      · exact absurd (hset htrs) ht1
      · simp [ht1, htrs]
    rw [heq, riemannLiouvilleIntegral_sub_rpow hα (by linarith) hrs]
    have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    rw [show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = α + β by ring,
      show α + (β - 1) = α + β - 1 by ring]
    field_simp
  · have hsr : s ≤ r := not_lt.mp hrs
    rw [rlKernel_of_le hsr]
    refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
    rcases le_or_gt t r with htr | hrt
    · simp [rlKernel_of_le htr]
    · simp [rlKernel_of_le (hsr.trans hrt.le)]

private theorem integrable_rlKernel_mul_rlKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (r s : ℝ) :
    Integrable (fun t ↦ rlKernel α s t * rlKernel β t r) unitIntervalIooMeasure := by
  by_cases hrs : r < s
  · have hm : Measurable fun t ↦ rlKernel α s t * rlKernel β t r :=
      ((measurable_uncurry_rlKernel α).comp (measurable_const.prodMk measurable_id)).mul
        ((measurable_uncurry_rlKernel β).comp (measurable_id.prodMk measurable_const))
    let mid : ℝ := (r + s) / 2
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    have hc1 : ContinuousOn (fun t ↦ (s - t) ^ (α - 1) / Real.Gamma α) (Set.Icc r mid) :=
      ((ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
        Or.inl (by dsimp only [mid] at ht; linarith [hrs, ht.2])).div_const _)
    have hc2 : ContinuousOn (fun t ↦ (t - r) ^ (β - 1) / Real.Gamma β) (Set.Icc mid s) :=
      ((ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
        Or.inl (by dsimp only [mid] at ht; linarith [hrs, ht.1])).div_const _)
    obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
    have hdom : IntegrableOn
        (fun t ↦ (C₁ / Real.Gamma β) * (t - r) ^ (β - 1) +
          (C₂ / Real.Gamma α) * (s - t) ^ (α - 1)) (Set.Ioo r s) volume :=
      ((integrableOn_Ioo_rpow_sub hβ hrs.le).const_mul _).add
        ((integrableOn_Ioo_sub_rpow hα hrs.le).const_mul _)
    refine ((integrable_indicator_iff measurableSet_Ioo).mpr
      (hdom.mono_measure Measure.restrict_le_self)).mono hm.aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (rlKernel_nonneg hα s t) (rlKernel_nonneg hβ t r))]
    by_cases ht : t ∈ Set.Ioo r s
    · rw [Set.indicator_of_mem ht, rlKernel_of_lt ht.2, rlKernel_of_lt ht.1]
      have hC1_nn : 0 ≤ C₁ :=
        (norm_nonneg _).trans (hC₁ r ⟨le_rfl, by dsimp only [mid]; linarith [hrs]⟩)
      have hC2_nn : 0 ≤ C₂ :=
        (norm_nonneg _).trans (hC₂ s ⟨by dsimp only [mid]; linarith [hrs], le_rfl⟩)
      have h1 : ((s - t) ^ (α - 1) / Real.Gamma α) * ((t - r) ^ (β - 1) / Real.Gamma β) ≤
          (C₁ / Real.Gamma β) * (t - r) ^ (β - 1) + (C₂ / Real.Gamma α) * (s - t) ^ (α - 1) := by
        rcases le_total t mid with htm | hmt
        · have hb := (le_abs_self _).trans (hC₁ t ⟨ht.1.le, htm⟩)
          have hterm1 : ((s - t) ^ (α - 1) / Real.Gamma α) * ((t - r) ^ (β - 1) / Real.Gamma β) ≤
              (C₁ / Real.Gamma β) * (t - r) ^ (β - 1) := by
            calc ((s - t) ^ (α - 1) / Real.Gamma α) * ((t - r) ^ (β - 1) / Real.Gamma β)
                ≤ C₁ * ((t - r) ^ (β - 1) / Real.Gamma β) :=
                  mul_le_mul_of_nonneg_right hb
                    (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) _) hGβ.le)
              _ = (C₁ / Real.Gamma β) * (t - r) ^ (β - 1) := by ring
          have hterm2 : 0 ≤ (C₂ / Real.Gamma α) * (s - t) ^ (α - 1) :=
            mul_nonneg (div_nonneg hC2_nn hGα.le)
              (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
          linarith
        · have hb := (le_abs_self _).trans (hC₂ t ⟨hmt, ht.2.le⟩)
          have hterm2 : ((s - t) ^ (α - 1) / Real.Gamma α) * ((t - r) ^ (β - 1) / Real.Gamma β) ≤
              (C₂ / Real.Gamma α) * (s - t) ^ (α - 1) := by
            calc ((s - t) ^ (α - 1) / Real.Gamma α) * ((t - r) ^ (β - 1) / Real.Gamma β)
                ≤ ((s - t) ^ (α - 1) / Real.Gamma α) * C₂ :=
                  mul_le_mul_of_nonneg_left hb
                    (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hGα.le)
              _ = (C₂ / Real.Gamma α) * (s - t) ^ (α - 1) := by ring
          have hterm1 : 0 ≤ (C₁ / Real.Gamma β) * (t - r) ^ (β - 1) :=
            mul_nonneg (div_nonneg hC1_nn hGβ.le)
              (Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) _)
          linarith
      exact h1.trans (le_abs_self _)
    · rw [Set.indicator_of_notMem ht]
      rcases le_or_gt t r with htr | hrt
      · simp [rlKernel_of_le htr]
      · have hst : s ≤ t := by
          by_contra! hts
          exact ht ⟨hrt, hts⟩
        simp [rlKernel_of_le hst]
  · have hsr : s ≤ r := not_lt.mp hrs
    refine (integrable_zero _ _ _).congr (.of_forall fun t ↦ ?_)
    rcases le_or_gt t r with htr | hrt
    · simp [rlKernel_of_le htr]
    · simp [rlKernel_of_le (hsr.trans hrt.le)]

/-- Fractional semigroup property `J^α ∘ J^β = J^{α + β}` on `L2UnitInterval` for `α, β > 0`. -/
theorem rlOp_comp_rlOp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (rlOp α hα).comp (rlOp β hβ) = rlOp (α + β) (add_pos hα hβ) := by
  ext1 x
  refine Lp.ext ?_
  have hregα := isRegularKernelLp_of_schur (measurable_uncurry_rlKernel α).aestronglyMeasurable
    one_le_two (rlKernel_row_bound hα) (rlKernel_col_bound hα)
  have hregαβ := isRegularKernelLp_of_schur
    (measurable_uncurry_rlKernel (α + β)).aestronglyMeasurable
    one_le_two (rlKernel_row_bound (add_pos hα hβ)) (rlKernel_col_bound (add_pos hα hβ))
  have hint_prod : ∀ᵐ s ∂unitIntervalIooMeasure,
      Integrable (fun p : ℝ × ℝ ↦ rlKernel α s p.1 * (rlKernel β p.1 p.2 * x p.2))
        (unitIntervalIooMeasure.prod unitIntervalIooMeasure) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      hregαβ.ae_integrable_mul two_ne_zero |x|] with s hsm hint_x
    have hm_prod : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ rlKernel α s p.1 * (rlKernel β p.1 p.2 * x p.2))
        (unitIntervalIooMeasure.prod unitIntervalIooMeasure) :=
      ((measurable_uncurry_rlKernel α).comp
          (measurable_const.prodMk measurable_fst)).aestronglyMeasurable.mul
        ((measurable_uncurry_rlKernel β).aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable x).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))
    refine ⟨hm_prod, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hm_prod.eNorm]
    have hinner : ∀ᵐ r ∂unitIntervalIooMeasure,
        ∫⁻ t, ‖rlKernel α s t * (rlKernel β t r * x r)‖ₑ ∂unitIntervalIooMeasure =
          ‖rlKernel (α + β) s r * (|x| r)‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, Lp.coeFn_abs x] with r hrm hxabs
      have hconst : (fun t ↦ ‖rlKernel α s t * (rlKernel β t r * x r)‖ₑ) =
          fun t ↦ ‖x r‖ₑ * ENNReal.ofReal (rlKernel α s t * rlKernel β t r) := by
        ext t
        rw [eNorm_mul, eNorm_mul, mul_comm ‖rlKernel β t r‖ₑ, ← mul_assoc,
          mul_comm ‖rlKernel α s t‖ₑ, mul_assoc,
          ← Real.eNorm_of_nonneg (mul_nonneg (rlKernel_nonneg hα s t) (rlKernel_nonneg hβ t r)),
          eNorm_mul]
      have hm_t : Measurable fun t ↦ rlKernel α s t * rlKernel β t r :=
        ((measurable_uncurry_rlKernel α).comp (measurable_const.prodMk measurable_id)).mul
          ((measurable_uncurry_rlKernel β).comp (measurable_id.prodMk measurable_const))
      rw [hconst, lintegral_const_mul _ hm_t.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_rlKernel_mul_rlKernel hα hβ r s)
          (.of_forall fun t ↦ mul_nonneg (rlKernel_nonneg hα s t) (rlKernel_nonneg hβ t r)),
        integral_rlKernel_mul_rlKernel hα hβ hrm.1.le hsm.2.le,
        ← Real.eNorm_of_nonneg (rlKernel_nonneg (add_pos hα hβ) s r),
        ← Real.eNorm_abs (x r), ← hxabs, mul_comm, ← eNorm_mul]
    rw [lintegral_congr_ae hinner]
    exact hint_x.hasFiniteIntegral
  filter_upwards [coeFn_rlOp_kernel hα (rlOp β hβ x), coeFn_rlOp_kernel (add_pos hα hβ) x,
    hint_prod, ae_restrict_mem measurableSet_Ioo,
    hregα.ae_integrable_mul two_ne_zero (rlOp β hβ x)] with s hsL hsR hs_prod hsm hs_int
  change ((rlOp α hα) ((rlOp β hβ) x)) s = (rlOp (α + β) (add_pos hα hβ) x) s
  rw [hsL, hsR]
  have hswap : ∫ t, rlKernel α s t * (rlOp β hβ x t) ∂unitIntervalIooMeasure =
      ∫ t, rlKernel α s t * (∫ r, rlKernel β t r * x r ∂unitIntervalIooMeasure)
        ∂unitIntervalIooMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_rlOp_kernel hβ x] with t ht
    rw [ht]
  rw [hswap]
  simp_rw [← integral_const_mul]
  rw [← integral_prod _ hs_prod, integral_prod_symm _ hs_prod]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hrm
  rw [show (fun t ↦ rlKernel α s t * (rlKernel β t r * x r)) =
      fun t ↦ (rlKernel α s t * rlKernel β t r) * x r from funext fun _ ↦ by ring,
    integral_mul_const, integral_rlKernel_mul_rlKernel hα hβ hrm.1.le hsm.2.le]

private def rlKernelTrunc (κ ε : ℝ) (s t : ℝ) : ℝ :=
  if t + ε < s then (s - t) ^ (κ - 1) / Real.Gamma κ else 0

private theorem measurable_uncurry_rlKernelTrunc (κ ε : ℝ) :
    Measurable (uncurry (rlKernelTrunc κ ε)) := by
  refine Measurable.ite (measurableSet_lt (measurable_snd.add measurable_const) measurable_fst)
    ?_ measurable_const
  exact ((measurable_fst.sub measurable_snd).pow_const _).div_const _

private theorem memLp_rlKernelTrunc {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    MemLp (uncurry (rlKernelTrunc κ ε)) 2 (unitIntervalIooMeasure.prod unitIntervalIooMeasure) := by
  let M : ℝ := max (ε ^ (κ - 1)) 1 / Real.Gamma κ
  have hG : 0 < Real.Gamma κ := Real.Gamma_pos_of_pos hκ
  refine MemLp.of_bound (measurable_uncurry_rlKernelTrunc κ ε).aestronglyMeasurable M ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ⟨s, t⟩ ⟨hs, ht⟩
  dsimp only [uncurry, rlKernelTrunc]
  split_ifs with hts
  · have hst0 : 0 < s - t := by linarith [ht.1]
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hst0.le _) hG.le)]
    refine div_le_div_of_nonneg_right ?_ hG.le
    rcases le_total κ 1 with hκ1 | hκ1
    · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos hε (by linarith) (by linarith))
    · exact le_max_of_le_right (Real.rpow_le_one hst0.le (by linarith [hs.2, ht.1]) (by linarith))
  · simp only [norm_zero]
    exact div_nonneg (le_max_of_le_right zero_le_one) hG.le

private theorem lintegral_indicator_Ico_sub_rpow {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (s : ℝ) :
    ∫⁻ t, ENNReal.ofReal ((Set.Ico (s - ε) s).indicator
        (fun t ↦ (s - t) ^ (κ - 1) / Real.Gamma κ) t) ∂unitIntervalIooMeasure ≤
      ENNReal.ofReal (ε ^ κ / Real.Gamma (κ + 1)) := by
  have hG : 0 < Real.Gamma κ := Real.Gamma_pos_of_pos hκ
  have hioo : IntegrableOn (fun t ↦ (s - t) ^ (κ - 1) / Real.Gamma κ) (Set.Ioo (s - ε) s) volume :=
    (integrableOn_Ioo_sub_rpow hκ (by linarith)).div_const _
  have hint : Integrable
      ((Set.Ico (s - ε) s).indicator fun t ↦ (s - t) ^ (κ - 1) / Real.Gamma κ) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr (hioo.congr_set_ae Ioo_ae_eq_Ico.symm)
  have hnn : ∀ t, 0 ≤ (Set.Ico (s - ε) s).indicator
      (fun t ↦ (s - t) ^ (κ - 1) / Real.Gamma κ) t :=
    Set.indicator_nonneg fun _ ht ↦ div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hG.le
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn),
    integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioo, integral_div,
    integral_Ioo_sub_rpow hκ (by linarith), sub_sub_cancel, div_div,
    ← Real.Gamma_add_one hκ.ne']

private theorem lintegral_indicator_Ioc_rpow_sub {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (t : ℝ) :
    ∫⁻ s, ENNReal.ofReal ((Set.Ioc t (t + ε)).indicator
        (fun s ↦ (s - t) ^ (κ - 1) / Real.Gamma κ) s) ∂unitIntervalIooMeasure ≤
      ENNReal.ofReal (ε ^ κ / Real.Gamma (κ + 1)) := by
  have hG : 0 < Real.Gamma κ := Real.Gamma_pos_of_pos hκ
  have hioo : IntegrableOn (fun s ↦ (s - t) ^ (κ - 1) / Real.Gamma κ) (Set.Ioo t (t + ε)) volume :=
    (integrableOn_Ioo_rpow_sub hκ (by linarith)).div_const _
  have hint : Integrable
      ((Set.Ioc t (t + ε)).indicator fun s ↦ (s - t) ^ (κ - 1) / Real.Gamma κ) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hioo.congr_set_ae Ioo_ae_eq_Ioc.symm)
  have hnn : ∀ s, 0 ≤ (Set.Ioc t (t + ε)).indicator
      (fun s ↦ (s - t) ^ (κ - 1) / Real.Gamma κ) s :=
    Set.indicator_nonneg fun _ hs ↦ div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _) hG.le
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn),
    integral_indicator measurableSet_Ioc, integral_Ioc_eq_integral_Ioo, integral_div,
    integral_Ioo_rpow_sub hκ (by linarith), add_sub_cancel_left, div_div,
    ← Real.Gamma_add_one hκ.ne']

/-- Compactness of the Riemann–Liouville fractional integral operator `rlOp κ hκ` on
`L2UnitInterval` for every `0 < κ`. -/
theorem isCompactOperator_rlOp {κ : ℝ} (hκ : 0 < κ) :
    IsCompactOperator (rlOp κ hκ) := by
  have hG : 0 < Real.Gamma κ := Real.Gamma_pos_of_pos hκ
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
  have hreg_trunc : ∀ n : ℕ, IsRegularKernelLp unitIntervalIooMeasure 2 (rlKernelTrunc κ (ε n)) :=
    fun n ↦ isRegularKernelLp_of_schur
      (measurable_uncurry_rlKernelTrunc κ (ε n)).aestronglyMeasurable one_le_two
      ((rlKernel_row_bound hκ).mono fun s hs ↦ (lintegral_mono fun t ↦ by
        dsimp only [rlKernelTrunc, rlKernel]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (by linarith [hε_pos n]) h2
        · simp
        · exact le_rfl).trans hs)
      ((rlKernel_col_bound hκ).mono fun t ht ↦ (lintegral_mono fun s ↦ by
        dsimp only [rlKernelTrunc, rlKernel]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (by linarith [hε_pos n]) h2
        · simp
        · exact le_rfl).trans ht)
  let T : ℕ → L2UnitInterval →L[ℝ] L2UnitInterval :=
    fun n ↦ regularKernelCLM (rlKernelTrunc κ (ε n)) 2 (hreg_trunc n)
  have hT_comp : ∀ n : ℕ, IsCompactOperator (T n) :=
    fun n ↦ isCompactOperator_regularKernelCLM_two (memLp_rlKernelTrunc hκ (hε_pos n))
      (hreg_trunc n)
  have hT_norm : ∀ n : ℕ, ‖rlOp κ hκ - T n‖ ≤ (ε n) ^ κ / Real.Gamma (κ + 1) := by
    intro n
    let D : ℝ → ℝ → ℝ := fun s t ↦ rlKernel κ s t - rlKernelTrunc κ (ε n) s t
    have hD_meas : AEStronglyMeasurable (uncurry D)
        (unitIntervalIooMeasure.prod unitIntervalIooMeasure) :=
      ((measurable_uncurry_rlKernel κ).sub
        (measurable_uncurry_rlKernelTrunc κ (ε n))).aestronglyMeasurable
    let B : ℝ≥0 := ⟨(ε n) ^ κ / Real.Gamma (κ + 1), by positivity⟩
    have hD_row : ∀ᵐ s ∂unitIntervalIooMeasure, ∫⁻ t, ‖D s t‖ₑ ∂unitIntervalIooMeasure ≤ B := by
      refine .of_forall fun s ↦ (lintegral_mono fun t ↦ ?_).trans
        ((lintegral_indicator_Ico_sub_rpow hκ (hε_pos n) s).trans_eq
          (ENNReal.ofReal_coe_nnreal (p := B)))
      dsimp only [D, rlKernel, rlKernelTrunc]
      split_ifs with h1 h2
      · simp
      · rw [sub_zero,
          Real.eNorm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr h1.le) _) hG.le),
          Set.indicator_of_mem (s := Set.Ico (s - ε n) s) ⟨by linarith, h1⟩]
      · exact absurd (by linarith [hε_pos n]) h1
      · simp
    have hD_col : ∀ᵐ t ∂unitIntervalIooMeasure, ∫⁻ s, ‖D s t‖ₑ ∂unitIntervalIooMeasure ≤ B := by
      refine .of_forall fun t ↦ (lintegral_mono fun s ↦ ?_).trans
        ((lintegral_indicator_Ioc_rpow_sub hκ (hε_pos n) t).trans_eq
          (ENNReal.ofReal_coe_nnreal (p := B)))
      dsimp only [D, rlKernel, rlKernelTrunc]
      split_ifs with h1 h2
      · simp
      · rw [sub_zero,
          Real.eNorm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr h1.le) _) hG.le),
          Set.indicator_of_mem (s := Set.Ioc t (t + ε n)) ⟨h1, by linarith⟩]
      · exact absurd (by linarith [hε_pos n]) h1
      · simp
    have hreg_α := isRegularKernelLp_of_schur (measurable_uncurry_rlKernel κ).aestronglyMeasurable
      one_le_two (rlKernel_row_bound hκ) (rlKernel_col_bound hκ)
    have hdiff : rlOp κ hκ - T n = scalarKernelCLM D 2 hD_meas hD_row hD_col := by
      ext1 u
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (rlOp κ hκ u) (T n u),
        coeFn_rlOp_kernel hκ u,
        coeFn_regularKernelCLM (hreg_trunc n) u,
        coeFn_scalarKernelCLM (K := D) (p := 2) (hK := hD_meas) (hA := hD_row) (hB := hD_col) u,
        hreg_α.ae_integrable_mul two_ne_zero u,
        (hreg_trunc n).ae_integrable_mul two_ne_zero u]
        with s hsub h1 h2 h3 hi1 hi2
      rw [sub_apply, hsub, Pi.sub_apply, h1, h2, h3, ← integral_sub hi1 hi2]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [D]
      ring
    rw [hdiff]
    have hnb := norm_scalarKernelCLM_le (K := D) (p := 2)
      (hK := hD_meas) (hA := hD_row) (hB := hD_col)
    rw [nnreal_rpow_one_sub_mul_self] at hnb
    exact hnb
  have htend : Tendsto T atTop (𝓝 (rlOp κ hκ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [norm_sub_rev] using hT_norm n) ?_
    have h0 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1)) ^ κ) / Real.Gamma (κ + 1)) atTop
        (𝓝 (0 ^ κ / Real.Gamma (κ + 1))) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat.rpow_const
        (Or.inr hκ.le)).div_const _)
    simpa [ε, Real.zero_rpow hκ.ne'] using h0
  exact isCompactOperator_of_tendsto htend (.of_forall hT_comp)

/-- Simple integration operator `J^1` on `L2UnitInterval`,
`(J^1 x)(s) = ∫_0^s x(t) dt`. -/
@[expose] noncomputable def simpleIntOp : L2UnitInterval →L[ℝ] L2UnitInterval :=
  rlOp 1 zero_lt_one

/-- Definitional characterization of `MeasureTheory.simpleIntOp`. -/
theorem simpleIntOp_def : simpleIntOp = rlOp 1 zero_lt_one := rfl

/-- Twofold integration operator `J^2` on `L2UnitInterval`,
`(J^2 x)(s) = ∫_0^s (s - t) x(t) dt`. -/
@[expose] noncomputable def twofoldIntOp : L2UnitInterval →L[ℝ] L2UnitInterval :=
  rlOp 2 zero_lt_two

/-- Definitional characterization of `MeasureTheory.twofoldIntOp`. -/
theorem twofoldIntOp_def : twofoldIntOp = rlOp 2 zero_lt_two := rfl

/-- Semigroup identity `J^2 = (J^1)^2` on `L2UnitInterval`. -/
theorem twofoldIntOp_eq_sq : twofoldIntOp = simpleIntOp.comp simpleIntOp := by
  rw [twofoldIntOp_def, simpleIntOp_def, rlOp_comp_rlOp zero_lt_one zero_lt_one]
  congr 1
  norm_num

/-- Almost-everywhere integral formula `(J^1 x)(s) = ∫ t in 0..s, x t`. -/
theorem coeFn_simpleIntOp (x : L2UnitInterval) :
    ⇑(simpleIntOp x) =ᵐ[unitIntervalIooMeasure] fun s ↦ ∫ t in (0 : ℝ)..s, x t := by
  filter_upwards [coeFn_rlOp zero_lt_one x, ae_restrict_mem measurableSet_Ioo] with s hs hsm
  rw [simpleIntOp_def, hs, intervalIntegral.integral_of_le hsm.1.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  simp

/-- Almost-everywhere integral formula `(J^2 x)(s) = ∫ t in 0..s, (s - t) * x t`. -/
theorem coeFn_twofoldIntOp (x : L2UnitInterval) :
    ⇑(twofoldIntOp x) =ᵐ[unitIntervalIooMeasure]
      fun s ↦ ∫ t in (0 : ℝ)..s, (s - t) * x t := by
  filter_upwards [coeFn_rlOp zero_lt_two x, ae_restrict_mem measurableSet_Ioo] with s hs hsm
  rw [twofoldIntOp_def, hs, intervalIntegral.integral_of_le hsm.1.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  norm_num

/-- Exact action of simple integration `J^1` on the half-integer cosine basis:
`J^1(halfCosHilbertBasis n) = (2 / ((2 n + 1) π)) • halfSinHilbertBasis n`. -/
theorem simpleIntOp_halfCosHilbertBasis (n : ℕ) :
    simpleIntOp (halfCosHilbertBasis n) =
      (2 / ((2 * (n : ℝ) + 1) * Real.pi)) • halfSinHilbertBasis n := by
  refine Lp.ext ?_
  have hsmul := Lp.coeFn_smul (2 / ((2 * (n : ℝ) + 1) * Real.pi)) (halfSinHilbertBasis n)
  filter_upwards [coeFn_simpleIntOp (halfCosHilbertBasis n), hsmul,
    coeFn_halfSinHilbertBasis n, ae_restrict_mem measurableSet_Ioo] with s hsL hsm hsin hsmem
  rw [hsL, hsm, Pi.smul_apply, smul_eq_mul, hsin, halfSinFun_def]
  have hint : IntervalIntegrable (fun t ↦ halfCosHilbertBasis n t) volume 0 s := by
    have h1 : IntervalIntegrable (fun t ↦ halfCosHilbertBasis n t) volume 0 1 := by
      have : IsFiniteMeasure unitIntervalIooMeasure := isFiniteMeasure_restrict.2 (by simp)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
        integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (Lp.memLp (halfCosHilbertBasis n)).integrable one_le_two
    exact h1.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
      (Set.mem_uIcc.mpr (Or.inl ⟨hsmem.1.le, hsmem.2.le⟩)))
  have hcongr : ∫ t in (0 : ℝ)..s, halfCosHilbertBasis n t =
      ∫ t in (0 : ℝ)..s, halfCosFun n t := by
    refine intervalIntegral.integral_congr_ae ?_
    have hcoe1 : (⇑(halfCosHilbertBasis n) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 1)]
        halfCosFun n :=
      (ae_restrict_congr_set Ioo_ae_eq_Ioc).mp (coeFn_halfCosHilbertBasis n)
    rw [uIoc_of_le hsmem.1.le]
    exact ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset
      (Set.Ioc_subset_Ioc_right hsmem.2.le) hcoe1)
  rw [hcongr]
  let ω : ℝ := ((n : ℝ) + 1 / 2) * Real.pi
  have hω : ω ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun x : ℝ ↦ Real.sqrt 2 * Real.sin (ω * x) / ω)
        (halfCosFun n t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ ω * x) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    convert ((h1.sin).const_mul (Real.sqrt 2)).div_const ω using 1
    rw [halfCosFun_def]
    field_simp
    congr 1
    ring
  have hcont : Continuous fun t ↦ halfCosFun n t := by
    simp only [halfCosFun_def]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [mul_zero, Real.sin_zero, zero_div, sub_zero, ω]
  have h2n : 2 * (n : ℝ) + 1 = 2 * ((n : ℝ) + 1 / 2) := by ring
  rw [h2n]
  field_simp

/-- Exact action of the Hilbert-space adjoint `(J^1)^*` on the half-integer sine basis:
`(J^1)^*(halfSinHilbertBasis n) = (2 / ((2 n + 1) π)) • halfCosHilbertBasis n`. -/
theorem adjoint_simpleIntOp_halfSinHilbertBasis (n : ℕ) :
    ContinuousLinearMap.adjoint simpleIntOp (halfSinHilbertBasis n) =
      (2 / ((2 * (n : ℝ) + 1) * Real.pi)) • halfCosHilbertBasis n := by
  refine ext_inner_left ℝ fun x ↦ ?_
  have hcontL : Continuous fun y : L2UnitInterval ↦
      ⟪halfSinHilbertBasis n, simpleIntOp y⟫_ℝ :=
    continuous_const.inner (ContinuousLinearMap.continuous simpleIntOp)
  have hcontR : Continuous fun y : L2UnitInterval ↦ ⟪halfCosHilbertBasis n, y⟫_ℝ :=
    continuous_const.inner continuous_id
  have hsumL : (∑' b : ℕ, (halfCosHilbertBasis.repr x b) *
      ⟪halfSinHilbertBasis n, simpleIntOp (halfCosHilbertBasis b)⟫_ℝ) =
      ⟪halfSinHilbertBasis n, simpleIntOp x⟫_ℝ := by
    have h := (HasSum.map (halfCosHilbertBasis.hasSum_repr x)
      ((innerSL ℝ (halfSinHilbertBasis n)).comp simpleIntOp).toLinearMap hcontL).tsum_eq
    simpa [inner_smul_right] using h
  have hsumR : (∑' b : ℕ, (halfCosHilbertBasis.repr x b) *
      ⟪halfCosHilbertBasis n, halfCosHilbertBasis b⟫_ℝ) =
      ⟪halfCosHilbertBasis n, x⟫_ℝ := by
    have h := (HasSum.map (halfCosHilbertBasis.hasSum_repr x)
      (innerSL ℝ (halfCosHilbertBasis n)).toLinearMap hcontR).tsum_eq
    simpa [inner_smul_right] using h
  have h1 : ⟪simpleIntOp x, halfSinHilbertBasis n⟫_ℝ = ⟪halfSinHilbertBasis n, simpleIntOp x⟫_ℝ :=
    real_inner_comm _ _
  have h2 : ⟪x, halfCosHilbertBasis n⟫_ℝ = ⟪halfCosHilbertBasis n, x⟫_ℝ :=
    real_inner_comm _ _
  rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right, h1, h2, ← hsumL, ← hsumR]
  simp_rw [simpleIntOp_halfCosHilbertBasis, inner_smul_right,
    orthonormal_iff_ite.mp halfSinHilbertBasis.orthonormal,
    orthonormal_iff_ite.mp halfCosHilbertBasis.orthonormal,
    mul_ite, mul_one, mul_zero, tsum_ite_eq', mul_comm]

/-- Exact singular values (approximation numbers) of simple integration `J^1`:
`a_n(J^1) = 2 / ((2 n + 1) π)` for every `n : ℕ`. -/
theorem singularValue_simpleIntOp (n : ℕ) :
    (simpleIntOp.singularValue n : ℝ) = 2 / ((2 * (n : ℝ) + 1) * Real.pi) := by
  have hpair : Pairwise fun i j : ℕ ↦
      ⟪simpleIntOp (halfCosHilbertBasis i), simpleIntOp (halfCosHilbertBasis j)⟫_ℝ = 0 := by
    intro i j hij
    rw [simpleIntOp_halfCosHilbertBasis, simpleIntOp_halfCosHilbertBasis,
      inner_smul_left, inner_smul_right, halfSinHilbertBasis.orthonormal.inner_eq_zero hij,
      mul_zero, mul_zero]
  rw [halfCosHilbertBasis.singularValue_eq_decreasingRearrangement hpair n]
  let c : ℕ → ℝ := fun k ↦ 2 / ((2 * (k : ℝ) + 1) * Real.pi)
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦ by positivity
  have hnorm_eq : (fun k : ℕ ↦ ‖simpleIntOp (halfCosHilbertBasis k)‖) = c := by
    ext k
    rw [simpleIntOp_halfCosHilbertBasis, norm_smul, halfSinHilbertBasis.orthonormal.norm_eq_one,
      mul_one, Real.norm_of_nonneg (hc_pos k).le]
  rw [hnorm_eq]
  have hc_anti : Antitone c := fun i j hij ↦ by
    have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    exact div_le_div_of_nonneg_left zero_le_two (by positivity) (by gcongr)
  have hbdd : BddAbove (Set.range c) := ⟨c 0, by rintro _ ⟨k, rfl⟩; exact hc_anti (Nat.zero_le k)⟩
  refine le_antisymm ?_ ?_
  · exact TauCeti.decreasingRearrangement_le_of_card_le (hc_pos n).le
      (Finset.card_range n).le fun k hk ↦
        hc_anti (not_lt.mp (by simpa [Finset.mem_range] using hk))
  · exact TauCeti.le_decreasingRearrangement hbdd (Finset.card_range (n + 1)) fun k hk ↦
      hc_anti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Injectivity of simple integration `J^1` on `L2UnitInterval`. -/
theorem simpleIntOp_injective : Function.Injective simpleIntOp := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply halfCosHilbertBasis.repr.injective
  ext n
  simp only [map_zero, ZeroMemClass.coe_zero, halfCosHilbertBasis.repr_apply_apply]
  have h0 : ⟪simpleIntOp x, halfSinHilbertBasis n⟫_ℝ = 0 := by rw [hx, inner_zero_left]
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_simpleIntOp_halfSinHilbertBasis,
    inner_smul_right, mul_eq_zero] at h0
  rcases h0 with hpi | hinner
  · exact absurd hpi (by positivity)
  · rwa [real_inner_comm]

/-- Injectivity of the Riemann–Liouville fractional integral operator `rlOp κ hκ` on
`L2UnitInterval` for every `0 < κ`. -/
theorem rlOp_injective {κ : ℝ} (hκ : 0 < κ) : Function.Injective (rlOp κ hκ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨m, hm⟩ := exists_nat_gt κ
  have hm_pos : (0 : ℝ) < m := lt_trans hκ hm
  have hcomp : (rlOp (m - κ) (sub_pos.mpr hm)).comp (rlOp κ hκ) = rlOp m hm_pos := by
    rw [rlOp_comp_rlOp]
    congr 1
    ring
  have hxm : rlOp m hm_pos x = 0 := by
    rw [← hcomp, ContinuousLinearMap.comp_apply, hx, map_zero]
  have hrl : ∀ {a b : ℝ} (ha : 0 < a) (hb : 0 < b), a = b → rlOp a ha = rlOp b hb := by
    rintro a b ha hb rfl
    rfl
  have hpow : ∀ k : ℕ, 1 ≤ k → (hkpos : (0 : ℝ) < k) → ∀ y : L2UnitInterval,
      rlOp k hkpos y = 0 → y = 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro hkpos y hy
      rcases eq_or_lt_of_le hk with hk1 | hk1
      · obtain rfl : k = 0 := by omega
        exact simpleIntOp_injective (by simpa [simpleIntOp_def] using hy)
      · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have hc : (rlOp 1 zero_lt_one).comp (rlOp k hk_pos) =
            rlOp ((k + 1 : ℕ) : ℝ) hkpos :=
          (rlOp_comp_rlOp zero_lt_one hk_pos).trans (hrl _ hkpos (by push_cast; ring))
        have hy' : simpleIntOp (rlOp k hk_pos y) = 0 := by
          rw [simpleIntOp_def]
          change ((rlOp 1 zero_lt_one).comp (rlOp k hk_pos)) y = 0
          rw [hc, hy]
        exact ih (by omega) hk_pos y (simpleIntOp_injective (hy'.trans (map_zero _).symm))
  exact hpow m (by
    by_contra! hm0
    have hm0' : m = 0 := by omega
    subst hm0'
    simp at hm_pos) hm_pos x hxm

end RiemannLiouvilleOps

end MeasureTheory
