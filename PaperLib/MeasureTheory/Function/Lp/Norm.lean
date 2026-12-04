/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Pointwise, Componentwise, and Hölder `Lᵖ`-Norm Estimates

This module provides reusable, space-agnostic utilities for `MeasureTheory.MemLp`,
`MeasureTheory.lpNorm`, `MeasureTheory.LocallyIntegrableOn`, and `ENNReal.HolderConjugate`,
proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.MeasureTheory.Lp.memLp_locallyIntegrableOn_open`: functions in `Lᵖ(μ.restrict U)`
  (`1 ≤ p`) on an open set `U` are locally integrable on `U` when `μ` is locally finite.
* `PaperLib.MeasureTheory.Lp.holderConjugate_ofReal_div`: for `1 < q`, `ENNReal.ofReal q` and
  `ENNReal.ofReal (q / (q - 1))` are Hölder conjugate.
* `PaperLib.MeasureTheory.Lp.lpNorm_smul_le_of_ae_norm_le`: `MemLp` and `lpNorm` bound for
  scalar-multiplied functions with `μ`-a.e. norm-bounded multiplier.
* `PaperLib.MeasureTheory.Lp.lpNorm_smul_real_le`,
  `PaperLib.MeasureTheory.Lp.lpNorm_mul_real_le`: specializations for real-valued multipliers on
  real normed spaces and `RCLike` scalar fields.
* `PaperLib.MeasureTheory.Lp.memLp_piLp_apply`,
  `PaperLib.MeasureTheory.Lp.lpNorm_piLp_apply_le`,
  `PaperLib.MeasureTheory.Lp.lpNorm_piLp_le_sum`: coordinatewise `MemLp` and two-sided `lpNorm`
  bounds for functions taking values in finite `ℓ²`-products `PiLp 2 (fun _ : ι ↦ E)` (including
  `EuclideanSpace 𝕜 ι`).
* `PaperLib.MeasureTheory.Lp.integrable_mul_and_norm_integral_le`: Hölder integrability and
  integral norm bound `‖∫ x, f x * g x ∂μ‖ ≤ lpNorm f p μ * lpNorm g q μ` in normed rings.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010 (`doi:10.1007/978-0-387-70914-7`).
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991 (`ISBN 0-07-054236-8`).
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, 2007 (`doi:10.1007/978-3-540-34514-5`).
-/

public noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory.Lp

/-! ### Local Integrability and Hölder Exponents -/

section LocalIntegrabilityAndHolder

/-- A function in `Lᵖ(μ.restrict U)` with `1 ≤ p` on an open set `U` is locally integrable on `U`
whenever `μ` is a locally finite Borel measure. -/
theorem memLp_locallyIntegrableOn_open {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {U : Set E} (hU : IsOpen U) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → F}
    (hf : MemLp f p (μ.restrict U)) :
    LocallyIntegrableOn f U μ := by
  intro x hx
  obtain ⟨V, hxV, hV_open, hVμ⟩ := μ.exists_isOpen_measure_lt_top x
  refine ⟨V ∩ U, nhdsWithin_le_nhds ((hV_open.inter hU).mem_nhds ⟨hxV, hx⟩), ?_⟩
  have hW_lt : μ (V ∩ U) < ∞ := (measure_mono inter_subset_left).trans_lt hVμ
  have h_restr : μ.restrict (V ∩ U) = (μ.restrict U).restrict (V ∩ U) := by
    rw [Measure.restrict_restrict (hV_open.inter hU).measurableSet,
      inter_eq_self_of_subset_left inter_subset_right]
  have hfin : IsFiniteMeasure ((μ.restrict U).restrict (V ∩ U)) :=
    ⟨by rw [← h_restr, Measure.restrict_apply_univ]; exact hW_lt⟩
  have hf_W : MemLp f 1 (μ.restrict (V ∩ U)) := by
    rw [h_restr]
    exact (hf.restrict (V ∩ U)).mono_exponent hp
  exact memLp_one_iff_integrable.mp hf_W

/-- For any real `q > 1`, `ENNReal.ofReal q` and `ENNReal.ofReal (q / (q - 1))` form a Hölder
conjugate pair in `ℝ≥0∞`. -/
theorem holderConjugate_ofReal_div {q : ℝ} (hq : 1 < q) :
    (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal (q / (q - 1))) := by
  rw [ENNReal.holderConjugate_iff]
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hq'0 : 0 < q / (q - 1) := div_pos hq0 hq1
  rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hq'0,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hq0.le) (inv_nonneg.mpr hq'0.le)]
  have hsum : q⁻¹ + (q / (q - 1))⁻¹ = 1 := by
    field_simp
    ring
  rw [hsum, ENNReal.ofReal_one]

end LocalIntegrabilityAndHolder

/-! ### Pointwise Bounded Scalar Multipliers -/

section ScalarMultipliers

/-- Pointwise scalar multiplication by an `a.e.` strongly measurable multiplier `a : α → 𝕜` with
`‖a x‖ ≤ M` `μ`-a.e. preserves `MemLp` and scales `lpNorm` by at most `M`. -/
theorem lpNorm_smul_le_of_ae_norm_le {α 𝕜 E : Type*} [MeasurableSpace α] [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure α} {p : ℝ≥0∞} {M : ℝ}
    (hM : 0 ≤ M) {a : α → 𝕜} {f : α → E} (ha_m : AEStronglyMeasurable a μ)
    (ha_bd : ∀ᵐ x ∂μ, ‖a x‖ ≤ M) (hf : MemLp f p μ) :
    MemLp (fun x ↦ a x • f x) p μ ∧ lpNorm (fun x ↦ a x • f x) p μ ≤ M * lpNorm f p μ := by
  have hsm : AEStronglyMeasurable (fun x ↦ a x • f x) μ :=
    ha_m.smul hf.aestronglyMeasurable
  have hle : ∀ᵐ x ∂μ, ‖a x • f x‖ ≤ M * ‖f x‖ := by
    filter_upwards [ha_bd] with x hax
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hax (norm_nonneg _)
  have hmem : MemLp (fun x ↦ a x • f x) p μ :=
    hf.of_le_mul hsm hle
  refine ⟨hmem, ?_⟩
  have he : eLpNorm (fun x ↦ a x • f x) p μ ≤ ENNReal.ofReal M * eLpNorm f p μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hsm hle p
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  calc (eLpNorm (fun x ↦ a x • f x) p μ).toReal
      ≤ (ENNReal.ofReal M * eLpNorm f p μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne) he
    _ = M * (eLpNorm f p μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]

/-- Specialization of `lpNorm_smul_le_of_ae_norm_le` to real-valued multipliers on a real normed
space. -/
theorem lpNorm_smul_real_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {p : ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M) {a : α → ℝ}
    {f : α → E} (ha_m : AEStronglyMeasurable a μ) (ha_bd : ∀ᵐ x ∂μ, |a x| ≤ M)
    (hf : MemLp f p μ) :
    MemLp (fun x ↦ a x • f x) p μ ∧ lpNorm (fun x ↦ a x • f x) p μ ≤ M * lpNorm f p μ :=
  lpNorm_smul_le_of_ae_norm_le hM ha_m
    (ha_bd.mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hx) hf

/-- Specialization of `lpNorm_smul_real_le` to multiplication by real-valued functions in an
`RCLike` scalar field. -/
theorem lpNorm_mul_real_le {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜] {μ : Measure α}
    {p : ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M) {a : α → ℝ} {f : α → 𝕜}
    (ha_m : AEStronglyMeasurable a μ) (ha_bd : ∀ᵐ x ∂μ, |a x| ≤ M) (hf : MemLp f p μ) :
    MemLp (fun x ↦ (a x : 𝕜) * f x) p μ ∧
      lpNorm (fun x ↦ (a x : 𝕜) * f x) p μ ≤ M * lpNorm f p μ := by
  simpa only [RCLike.real_smul_eq_coe_mul] using
    lpNorm_smul_real_le hM ha_m ha_bd hf

end ScalarMultipliers

/-! ### Componentwise Estimates in Finite `ℓ²`-Products -/

section PiLpBounds

/-- Each coordinate function `x ↦ f x i` of an `Lᵖ`-function valued in `PiLp 2 (fun _ : ι ↦ E)`
belongs to `Lᵖ(μ; E)`. -/
theorem memLp_piLp_apply {α ι E : Type*} [MeasurableSpace α] [Fintype ι]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → PiLp 2 (fun _ : ι ↦ E)} (hf : MemLp f p μ) (i : ι) :
    MemLp (fun x ↦ f x i) p μ := by
  have hcont : Continuous (fun v : PiLp 2 (fun _ : ι ↦ E) ↦ v i) :=
    PiLp.continuous_apply 2 (fun _ : ι ↦ E) i
  refine hf.mono (hcont.comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x ↦ PiLp.norm_apply_le (f x) i

/-- The `Lᵖ`-norm of each coordinate `x ↦ f x i` of `f ∈ Lᵖ(μ; PiLp 2 (fun _ : ι ↦ E))` is
bounded by `lpNorm f p μ`. -/
theorem lpNorm_piLp_apply_le {α ι E : Type*} [MeasurableSpace α] [Fintype ι]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → PiLp 2 (fun _ : ι ↦ E)} (hf : MemLp f p μ) (i : ι) :
    lpNorm (fun x ↦ f x i) p μ ≤ lpNorm f p μ := by
  have hfi : AEStronglyMeasurable (fun x ↦ f x i) μ :=
    (memLp_piLp_apply hf i).aestronglyMeasurable
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  refine ENNReal.toReal_mono hf.eLpNorm_lt_top.ne ?_
  exact eLpNorm_mono_ae hfi (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (f x) i)

/-- For `1 ≤ p`, the `Lᵖ`-norm of `f : α → PiLp 2 (fun _ : ι ↦ E)` is bounded by the sum of the
`Lᵖ`-norms of its coordinates. -/
theorem lpNorm_piLp_le_sum {α ι E : Type*} [MeasurableSpace α] [Fintype ι]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → PiLp 2 (fun _ : ι ↦ E)} (hp : 1 ≤ p) :
    lpNorm f p μ ≤ ∑ i : ι, lpNorm (fun x ↦ f x i) p μ := by
  by_cases hf : MemLp f p μ
  · have hmem : ∀ i ∈ (Finset.univ : Finset ι), MemLp (fun x ↦ ‖f x i‖) p μ :=
      fun i _ ↦ (memLp_piLp_apply hf i).norm
    have hsum_mem : MemLp (fun x ↦ ∑ i : ι, ‖f x i‖) p μ :=
      memLp_finsetSum Finset.univ hmem
    have hpt : ∀ x, ‖f x‖ ≤ ∑ i : ι, ‖f x i‖ := fun x ↦ by
      rw [PiLp.norm_eq_of_L2]
      refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)
    have hsum_eq : (fun x ↦ ∑ i : ι, ‖f x i‖) = ∑ i : ι, fun x ↦ ‖f x i‖ := by
      ext x
      exact (Finset.sum_apply x Finset.univ fun i x ↦ ‖f x i‖).symm
    calc lpNorm f p μ
        ≤ lpNorm (fun x ↦ ∑ i : ι, ‖f x i‖) p μ := lpNorm_mono_real hsum_mem hpt
      _ = lpNorm (∑ i : ι, fun x ↦ ‖f x i‖) p μ := by rw [hsum_eq]
      _ ≤ ∑ i : ι, lpNorm (fun x ↦ ‖f x i‖) p μ :=
          lpNorm_sum_le hmem hp
      _ = ∑ i : ι, lpNorm (fun x ↦ f x i) p μ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact lpNorm_norm (memLp_piLp_apply hf i).aestronglyMeasurable p
  · rw [lpNorm_of_not_memLp hf]
    exact Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg

end PiLpBounds

/-! ### Hölder Integral Bounds in Normed Rings -/

section HolderIntegral

/-- If `f ∈ Lᵖ(μ; 𝕜)` and `g ∈ L^q(μ; 𝕜)` for Hölder conjugate exponents `p` and `q` in a normed
ring `𝕜` with a real normed space structure, then `x ↦ f x * g x` is integrable and
`‖∫ x, f x * g x ∂μ‖ ≤ lpNorm f p μ * lpNorm g q μ`. -/
theorem integrable_mul_and_norm_integral_le {α 𝕜 : Type*} [MeasurableSpace α] [NormedRing 𝕜]
    [NormedSpace ℝ 𝕜] {μ : Measure α} {p q : ℝ≥0∞} [p.HolderConjugate q]
    {f g : α → 𝕜} (hf : MemLp f p μ) (hg : MemLp g q μ) :
    Integrable (fun x ↦ f x * g x) μ ∧
      ‖∫ x, f x * g x ∂μ‖ ≤ lpNorm f p μ * lpNorm g q μ := by
  have hint : Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg
  refine ⟨hint, ?_⟩
  have hprod_int : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ :=
    hf.norm.integrable_mul hg.norm
  have h1 : ‖∫ x, f x * g x ∂μ‖ ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
    calc ‖∫ x, f x * g x ∂μ‖
        ≤ ∫ x, ‖f x * g x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ :=
          integral_mono hint.norm hprod_int fun x ↦ norm_mul_le (f x) (g x)
  have h2 : ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ lpNorm f p μ * lpNorm g q μ := by
    have h_eLp : eLpNorm (fun x ↦ ‖f x‖ * ‖g x‖) 1 μ ≤
        eLpNorm (fun x ↦ ‖f x‖) p μ * eLpNorm (fun x ↦ ‖g x‖) q μ :=
      eLpNorm_smul_le_mul_eLpNorm hf.norm.aestronglyMeasurable hg.norm.aestronglyMeasurable
    rw [eLpNorm_norm _ hf.aestronglyMeasurable, eLpNorm_norm _ hg.aestronglyMeasurable] at h_eLp
    have hlhs : ∫ x, ‖f x‖ * ‖g x‖ ∂μ = lpNorm (fun x ↦ ‖f x‖ * ‖g x‖) 1 μ := by
      rw [lpNorm_one_eq_integral_norm hprod_int.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      symm
      exact Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [hlhs, ← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm]
    calc (eLpNorm (fun x ↦ ‖f x‖ * ‖g x‖) 1 μ).toReal
        ≤ (eLpNorm f p μ * eLpNorm g q μ).toReal :=
          ENNReal.toReal_mono
            (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne) h_eLp
      _ = (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := ENNReal.toReal_mul
  exact h1.trans h2

end HolderIntegral

section Witnesses

example :
    let μ : Measure ℝ := Measure.dirac 1 + Measure.dirac 2
    LocallyIntegrableOn (fun x : ℝ ↦ x) (Ioo 0 3) μ ∧
      (ENNReal.ofReal (3 : ℝ)).HolderConjugate (ENNReal.ofReal (3 / (3 - 1))) := by
  intro μ
  have hfin : IsFiniteMeasure (μ.restrict (Ioo (0 : ℝ) 3)) :=
    ⟨(Measure.restrict_le_self Set.univ).trans_lt (by simp [μ])⟩
  have hbd : ∀ᵐ x ∂(μ.restrict (Ioo (0 : ℝ) 3)), ‖x‖ ≤ (3 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2.le
  have hf : MemLp (fun x : ℝ ↦ x) (ENNReal.ofReal 3) (μ.restrict (Ioo (0 : ℝ) 3)) :=
    (memLp_top_of_bound continuous_id.aestronglyMeasurable 3 hbd).mono_exponent le_top
  exact ⟨memLp_locallyIntegrableOn_open isOpen_Ioo (by norm_num) hf,
    holderConjugate_ofReal_div (by norm_num)⟩

example :
    let μ : Measure ℝ := Measure.dirac 1 + Measure.dirac 2
    let a : ℝ → ℝ := fun x ↦ if x ≤ 1 then 1 else -2
    let f : ℝ → ℂ := fun x ↦ (x : ℂ)
    let p : ℝ≥0∞ := ENNReal.ofReal 3
    let q : ℝ≥0∞ := ENNReal.ofReal (3 / (3 - 1))
    MemLp (fun x ↦ (a x : ℂ) * f x) p μ ∧
      lpNorm (fun x ↦ (a x : ℂ) * f x) p μ ≤ 2 * lpNorm f p μ ∧
      Integrable (fun x ↦ f x * f x) μ ∧
      ‖∫ x, f x * f x ∂μ‖ ≤ lpNorm f p μ * lpNorm f q μ := by
  intro μ a f p q
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have : p.HolderConjugate q := holderConjugate_ofReal_div (by norm_num)
  have ha_m : AEStronglyMeasurable a μ :=
    (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
  have ha_bd : ∀ᵐ x ∂μ, |a x| ≤ (2 : ℝ) := Eventually.of_forall fun x ↦ by
    dsimp only [a]
    split_ifs <;> norm_num
  have hf_top : MemLp f ∞ μ := by
    refine memLp_top_of_bound Complex.continuous_ofReal.aestronglyMeasurable 2 ?_
    rw [ae_add_measure_iff]
    constructor <;>
    · rw [ae_dirac_iff
        (measurableSet_le Complex.continuous_ofReal.norm.measurable measurable_const)]
      norm_num [f]
  have hf_p : MemLp f p μ := hf_top.mono_exponent le_top
  have hf_q : MemLp f q μ := hf_top.mono_exponent le_top
  obtain ⟨hmul, hnorm⟩ := lpNorm_mul_real_le (by norm_num) ha_m ha_bd hf_p
  obtain ⟨hint, hint_le⟩ := integrable_mul_and_norm_integral_le hf_p hf_q
  exact ⟨hmul, hnorm, hint, hint_le⟩

example :
    let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
    let f : ℝ → PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
      fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x else 2 * x)
    MemLp (fun x ↦ f x 0) 2 μ ∧
      lpNorm (fun x ↦ f x 0) 2 μ ≤ lpNorm f 2 μ ∧
      lpNorm f 2 μ ≤ ∑ i : Fin 2, lpNorm (fun x ↦ f x i) 2 μ := by
  intro μ f
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hcont : Continuous f := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> dsimp only <;> split_ifs <;> fun_prop
  have hf : MemLp f 2 μ := by
    refine (memLp_top_of_bound hcont.aestronglyMeasurable 5 ?_).mono_exponent le_top
    rw [ae_add_measure_iff]
    constructor
    · rw [ae_dirac_iff (measurableSet_le hcont.norm.measurable measurable_const)]
      rw [PiLp.norm_eq_of_L2]
      simp [f]
    · rw [ae_dirac_iff (measurableSet_le hcont.norm.measurable measurable_const)]
      rw [PiLp.norm_eq_of_L2]
      norm_num [f, Fin.sum_univ_two]
  exact ⟨memLp_piLp_apply hf 0, lpNorm_piLp_apply_le hf 0, lpNorm_piLp_le_sum (by norm_num)⟩

end Witnesses

end PaperLib.MeasureTheory.Lp
