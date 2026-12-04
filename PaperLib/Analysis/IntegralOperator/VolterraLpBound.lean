module

public import PaperLib.Analysis.IntegralOperator.VolterraKernelSpace
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Volterra Integral Operators on `L^p[0, ℓ]`

This module defines the Volterra integral operator `(ℛ f)(x) = ∫ t in [0, x], R(x, t) f(t)` on
`L^p[0, ℓ]` (`1 ≤ p ≤ ∞`) for kernels `R ∈ X₁(ℓ) ∩ X∞(ℓ)` and establishes:

* `MeasureTheory.volterraKernelOpFun`, `MeasureTheory.volterraKernelOp`, and
  `MeasureTheory.coeFn_volterraKernelOp`: well-defined bounded linear operator on `L^p[0, ℓ]`.
* `MeasureTheory.norm_volterraKernelOp_le`, `MeasureTheory.norm_volterraKernelOp_one_le`,
  `MeasureTheory.norm_volterraKernelOp_top_le`: Schur–Hölder operator-norm bound
  `‖ℛ‖_p ≤ ‖R‖_{X₁}^{1/p} ‖R‖_{X∞}^{1 - 1/p}` for every `1 ≤ p ≤ ∞`.
* `MeasureTheory.norm_volterraKernelOp_one` and `MeasureTheory.norm_volterraKernelOp_top`:
  exact operator norms `‖ℛ‖₁ = ‖R‖_{X₁}` and `‖ℛ‖_∞ = ‖R‖_{X∞}`.

Compactness and quasinilpotence for kernels in `X₁,₀(ℓ) ∩ X∞,₀(ℓ)` are established in
`PaperLib.Analysis.IntegralOperator.VolterraCompactness`. All results are proved under standard
Lean axioms.
-/

open scoped ENNReal Topology

namespace MeasureTheory

public section

/-! ### Pointwise Volterra Integral and Measurability -/

/-- Pointwise Volterra integral `(ℛ f)(x) = ∫ t in [0, x], R(x, t) * f(t)`. -/
noncomputable def volterraKernelOpFun (R : ℝ × ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in Set.Icc 0 x, R (x, t) * f t

theorem volterraKernelOpFun_def (R : ℝ × ℝ → ℂ) (f : ℝ → ℂ) :
    volterraKernelOpFun R f = fun x ↦ ∫ t in Set.Icc 0 x, R (x, t) * f t := by rfl

@[simp] theorem volterraKernelOpFun_apply (R : ℝ × ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) :
    volterraKernelOpFun R f x = ∫ t in Set.Icc 0 x, R (x, t) * f t := by rfl

private theorem aemeasurable_indicator_of_restrict' {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Zero β] {μ : Measure α} {s : Set α} {f : α → β}
    (hs : MeasurableSet s) (hf : AEMeasurable f (μ.restrict s)) :
    AEMeasurable (s.indicator f) μ := by
  refine ⟨s.indicator (hf.mk f), hf.measurable_mk.indicator hs, ?_⟩
  filter_upwards [(ae_restrict_iff' hs).mp hf.ae_eq_mk] with x hx
  by_cases hxs : x ∈ s <;> simp [hxs, hx]

private theorem aestronglyMeasurable_indicator_of_restrict {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {f : α → ℂ} (hs : MeasurableSet s)
    (hf : AEStronglyMeasurable f (μ.restrict s)) :
    AEStronglyMeasurable (s.indicator f) μ :=
  (aemeasurable_indicator_of_restrict' hs hf.aemeasurable).aestronglyMeasurable

private theorem aestronglyMeasurable_prod_kernel_mul {ℓ : ℝ} {R : ℝ × ℝ → ℂ} {f : ℝ → ℂ}
    (hR : AEStronglyMeasurable R (volume.restrict (volterraTriangle ℓ)))
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 ℓ))) :
    AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (volterraTriangle ℓ).indicator R p * (Set.Icc 0 ℓ).indicator f p.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hR' : AEStronglyMeasurable ((volterraTriangle ℓ).indicator R)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact aestronglyMeasurable_indicator_of_restrict (measurableSet_volterraTriangle ℓ) hR
  have hf' : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (Set.Icc 0 ℓ).indicator f p.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (aestronglyMeasurable_indicator_of_restrict measurableSet_Icc hf).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  exact hR'.mul hf'

private theorem volterraKernelOpFun_eq_prod_integral {ℓ : ℝ} {R : ℝ × ℝ → ℂ} {f : ℝ → ℂ}
    {x : ℝ} (hx : x ∈ Set.Icc 0 ℓ) :
    volterraKernelOpFun R f x =
      ∫ t, (volterraTriangle ℓ).indicator R (x, t) * (Set.Icc 0 ℓ).indicator f t := by
  rw [volterraKernelOpFun_apply, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  by_cases ht : t ∈ Set.Icc 0 x
  · have hmem : (x, t) ∈ volterraTriangle ℓ := mem_volterraTriangle.mpr ⟨ht.1, ht.2, hx.2⟩
    have htl : t ∈ Set.Icc 0 ℓ := ⟨ht.1, le_trans ht.2 hx.2⟩
    rw [Set.indicator_of_mem ht, Set.indicator_of_mem hmem, Set.indicator_of_mem htl]
  · have hnot : (x, t) ∉ volterraTriangle ℓ := fun h ↦ by
      have h' := mem_volterraTriangle.mp h; exact ht ⟨h'.1, h'.2.1⟩
    rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnot, zero_mul]

/-- If `R` is a.e. strongly measurable on `Ω_ℓ` and `f` on `[0, ℓ]`, then `volterraKernelOpFun R f`
is a.e. strongly measurable on `[0, ℓ]`. -/
theorem aestronglyMeasurable_volterraKernelOpFun {ℓ : ℝ} {R : ℝ × ℝ → ℂ} {f : ℝ → ℂ}
    (hR : AEStronglyMeasurable R (volume.restrict (volterraTriangle ℓ)))
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 ℓ))) :
    AEStronglyMeasurable (volterraKernelOpFun R f) (volume.restrict (Set.Icc 0 ℓ)) := by
  have hprod : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (volterraTriangle ℓ).indicator R p * (Set.Icc 0 ℓ).indicator f p.2)
      ((volume.restrict (Set.Icc 0 ℓ)).prod volume) :=
    (aestronglyMeasurable_prod_kernel_mul hR hf).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  refine hprod.integral_prod_right'.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact (volterraKernelOpFun_eq_prod_integral hx).symm

private theorem aemeasurable_enorm_mul_volterra {ℓ : ℝ} {R : ℝ × ℝ → ℂ} {f : ℝ → ℂ}
    (hR : AEStronglyMeasurable R (volume.restrict (volterraTriangle ℓ)))
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 ℓ))) :
    AEMeasurable (fun p : ℝ × ℝ ↦ ‖R p‖ₑ * ‖f p.2‖ₑ) (volume.restrict (volterraTriangle ℓ)) := by
  have hf_prod : AEMeasurable (fun p : ℝ × ℝ ↦ ‖(Set.Icc 0 ℓ).indicator f p.2‖ₑ)
      (volume.restrict (volterraTriangle ℓ)) := by
    have h1 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖(Set.Icc 0 ℓ).indicator f p.2‖ₑ)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (aestronglyMeasurable_indicator_of_restrict measurableSet_Icc
        hf).eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    rw [← Measure.volume_eq_prod] at h1; exact h1.restrict
  refine (hR.eNorm.mul hf_prod).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_volterraTriangle ℓ)] with p hp
  have hp' := mem_volterraTriangle.mp hp
  have htl : p.2 ∈ Set.Icc 0 ℓ := ⟨hp'.1, le_trans hp'.2.1 hp'.2.2⟩
  simp [Set.indicator_of_mem htl]

private theorem lintegral_abs_volterra_eq {ℓ : ℝ} {R : ℝ × ℝ → ℂ} {f : ℝ → ℂ}
    (hR : AEStronglyMeasurable R (volume.restrict (volterraTriangle ℓ)))
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 ℓ))) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ x in Set.Icc 0 ℓ, ∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ * ‖f t‖ₑ ^ r =
      ∫⁻ t in Set.Icc 0 ℓ, (∫⁻ x in Set.Icc t ℓ, ‖R (x, t)‖ₑ) * ‖f t‖ₑ ^ r := by
  have hm : AEMeasurable (fun p : ℝ × ℝ ↦ ‖R p‖ₑ * ‖f p.2‖ₑ ^ r)
      (volume.restrict (volterraTriangle ℓ)) := by
    have hf_prod : AEMeasurable (fun p : ℝ × ℝ ↦ ‖(Set.Icc 0 ℓ).indicator f p.2‖ₑ ^ r)
        (volume.restrict (volterraTriangle ℓ)) := by
      have h1 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖(Set.Icc 0 ℓ).indicator f p.2‖ₑ ^ r)
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
        ((aestronglyMeasurable_indicator_of_restrict measurableSet_Icc
          hf).eNorm.pow_const r).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      rw [← Measure.volume_eq_prod] at h1; exact h1.restrict
    refine (hR.eNorm.mul hf_prod).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_volterraTriangle ℓ)] with p hp
    have hp' := mem_volterraTriangle.mp hp
    have htl : p.2 ∈ Set.Icc 0 ℓ := ⟨hp'.1, le_trans hp'.2.1 hp'.2.2⟩
    simp [Set.indicator_of_mem htl]
  rw [← lintegral_volterraTriangle_eq_xInfty hm, lintegral_volterraTriangle_eq_x1 hm]
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  dsimp only
  exact lintegral_mul_const' _ _ (ENNReal.rpow_lt_top_of_nonneg hr _root_.eNorm_lt_top.ne).ne

/-! ### `eLpNorm` Bounds and Boundedness on `L^p[0, ℓ]` -/

private theorem eLpNorm_volterraKernelOpFun_one_le {ℓ : ℝ} {R : ℝ × ℝ → ℂ} {f : ℝ → ℂ}
    (hR : AEStronglyMeasurable R (volume.restrict (volterraTriangle ℓ)))
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 ℓ))) :
    eLpNorm (volterraKernelOpFun R f) 1 (volume.restrict (Set.Icc 0 ℓ)) ≤
      volterraX1ENorm ℓ R * eLpNorm f 1 (volume.restrict (Set.Icc 0 ℓ)) := by
  rw [eLpNorm_one_eq_lintegral_eNorm (aestronglyMeasurable_volterraKernelOpFun hR hf),
    eLpNorm_one_eq_lintegral_eNorm hf]
  have h1 : ∫⁻ x in Set.Icc 0 ℓ, ‖volterraKernelOpFun R f x‖ₑ ≤
      ∫⁻ x in Set.Icc 0 ℓ, ∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ * ‖f t‖ₑ :=
    lintegral_mono fun x ↦ le_trans (eNorm_integral_le_lintegral_eNorm _)
      (lintegral_congr fun _ ↦ eNorm_mul _ _).le
  have hm := aemeasurable_enorm_mul_volterra hR hf
  calc ∫⁻ x in Set.Icc 0 ℓ, ‖volterraKernelOpFun R f x‖ₑ
      ≤ ∫⁻ x in Set.Icc 0 ℓ, ∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ * ‖f t‖ₑ := h1
    _ = ∫⁻ t in Set.Icc 0 ℓ, ∫⁻ x in Set.Icc t ℓ, ‖R (x, t)‖ₑ * ‖f t‖ₑ := by
        rw [← lintegral_volterraTriangle_eq_xInfty hm, lintegral_volterraTriangle_eq_x1 hm]
    _ = ∫⁻ t in Set.Icc 0 ℓ, (∫⁻ x in Set.Icc t ℓ, ‖R (x, t)‖ₑ) * ‖f t‖ₑ :=
        setLIntegral_congr_fun measurableSet_Icc fun t _ ↦
          lintegral_mul_const' _ _ _root_.eNorm_lt_top.ne
    _ ≤ ∫⁻ t in Set.Icc 0 ℓ, volterraX1ENorm ℓ R * ‖f t‖ₑ :=
        lintegral_mono_ae ((ae_lintegral_le_volterraX1ENorm ℓ R).mono fun t ht ↦
          mul_le_mul_left ht _)
    _ = volterraX1ENorm ℓ R * ∫⁻ t in Set.Icc 0 ℓ, ‖f t‖ₑ :=
        lintegral_const_mul'' _ hf.eNorm

private theorem eLpNorm_volterraKernelOpFun_top_le {ℓ : ℝ} {R : ℝ × ℝ → ℂ} {f : ℝ → ℂ}
    (hR : AEStronglyMeasurable R (volume.restrict (volterraTriangle ℓ)))
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 ℓ))) :
    eLpNorm (volterraKernelOpFun R f) ∞ (volume.restrict (Set.Icc 0 ℓ)) ≤
      volterraXInftyENorm ℓ R * eLpNorm f ∞ (volume.restrict (Set.Icc 0 ℓ)) := by
  rw [eLpNorm_exponent_top (aestronglyMeasurable_volterraKernelOpFun hR hf),
    eLpNorm_exponent_top hf, eLpNormEssSup, eLpNormEssSup]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, aestronglyMeasurable_slice_xInfty hR,
    ae_lintegral_le_volterraXInftyENorm ℓ R] with x hx hmx hxR
  have haef : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 x)),
      ‖f t‖ₑ ≤ essSup (fun t ↦ ‖f t‖ₑ) (volume.restrict (Set.Icc 0 ℓ)) :=
    ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_right hx.2) le_rfl)
      (ae_le_essSup (μ := volume.restrict (Set.Icc 0 ℓ)) (f := fun t ↦ ‖f t‖ₑ))
  calc ‖∫ t in Set.Icc 0 x, R (x, t) * f t‖ₑ
      ≤ ∫⁻ t in Set.Icc 0 x, ‖R (x, t) * f t‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ * ‖f t‖ₑ := lintegral_congr fun _ ↦ eNorm_mul _ _
    _ ≤ ∫⁻ t in Set.Icc 0 x,
          ‖R (x, t)‖ₑ * essSup (fun t ↦ ‖f t‖ₑ) (volume.restrict (Set.Icc 0 ℓ)) :=
        lintegral_mono_ae (haef.mono fun t ht ↦ mul_le_mul_right ht _)
    _ = (∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ) *
          essSup (fun t ↦ ‖f t‖ₑ) (volume.restrict (Set.Icc 0 ℓ)) :=
        lintegral_mul_const'' _ hmx.eNorm
    _ ≤ volterraXInftyENorm ℓ R *
          essSup (fun t ↦ ‖f t‖ₑ) (volume.restrict (Set.Icc 0 ℓ)) :=
        mul_le_mul_left hxR _

private theorem eLpNorm_volterraKernelOpFun_lt_top_le {ℓ : ℝ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hptop : p ≠ ∞) {R : ℝ × ℝ → ℂ} {f : ℝ → ℂ}
    (hR : AEStronglyMeasurable R (volume.restrict (volterraTriangle ℓ)))
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 ℓ))) :
    eLpNorm (volterraKernelOpFun R f) p (volume.restrict (Set.Icc 0 ℓ)) ≤
      volterraX1ENorm ℓ R ^ (1 / p.toReal) *
        volterraXInftyENorm ℓ R ^ (1 - 1 / p.toReal) *
        eLpNorm f p (volume.restrict (Set.Icc 0 ℓ)) := by
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp1).ne'
  set p' : ℝ := p.toReal
  have hp'1 : 1 < p' := by
    simpa [p'] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp1
  have hp'0 : 0 < p' := lt_trans zero_lt_one hp'1
  set q' : ℝ := p'.conjExponent
  have hpq : p'.HolderConjugate q' := Real.HolderConjugate.conjExponent hp'1
  have hinv_sum : 1 / p' + 1 / q' = 1 := by
    have hne : p' - 1 ≠ 0 := by linarith
    dsimp [q', Real.conjExponent]; field_simp [hp'0.ne', hne]; ring
  have h1sub : 1 - 1 / p' = 1 / q' := by linarith
  have hq'0 : 0 < q' := hpq.symm.pos
  have hpw : ∀ᵐ x ∂(volume.restrict (Set.Icc 0 ℓ)),
      ‖volterraKernelOpFun R f x‖ₑ ^ p' ≤
        (∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ * ‖f t‖ₑ ^ p') *
          volterraXInftyENorm ℓ R ^ (p' / q') := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, aestronglyMeasurable_slice_xInfty hR,
      ae_lintegral_le_volterraXInftyENorm ℓ R] with x hx hmx hxR
    have hfx : AEMeasurable (fun t ↦ ‖f t‖ₑ) (volume.restrict (Set.Icc 0 x)) :=
      hf.eNorm.mono_measure (Measure.restrict_mono (Set.Icc_subset_Icc_right hx.2) le_rfl)
    have hF : AEMeasurable (fun t ↦ ‖R (x, t)‖ₑ ^ (1 / p') * ‖f t‖ₑ)
        (volume.restrict (Set.Icc 0 x)) := (hmx.eNorm.pow_const _).mul hfx
    have hG : AEMeasurable (fun t ↦ ‖R (x, t)‖ₑ ^ (1 / q'))
        (volume.restrict (Set.Icc 0 x)) := hmx.eNorm.pow_const _
    have hsplit : ∀ t, ‖R (x, t)‖ₑ * ‖f t‖ₑ =
        (‖R (x, t)‖ₑ ^ (1 / p') * ‖f t‖ₑ) * ‖R (x, t)‖ₑ ^ (1 / q') := fun t ↦ by
      rw [mul_right_comm,
        ← ENNReal.rpow_add_of_nonneg (1 / p') (1 / q') (by positivity) (by positivity),
        hinv_sum, ENNReal.rpow_one]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Icc 0 x)) hpq hF hG
    have hFp : (fun t ↦ (‖R (x, t)‖ₑ ^ (1 / p') * ‖f t‖ₑ) ^ p') =
        fun t ↦ ‖R (x, t)‖ₑ * ‖f t‖ₑ ^ p' := by
      ext t; rw [ENNReal.mul_rpow_of_nonneg _ _ hp'0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp'0.ne', ENNReal.rpow_one]
    have hGq : (fun t ↦ (‖R (x, t)‖ₑ ^ (1 / q')) ^ q') = fun t ↦ ‖R (x, t)‖ₑ := by
      ext t; rw [← ENNReal.rpow_mul, one_div_mul_cancel hq'0.ne', ENNReal.rpow_one]
    have hstep : ‖volterraKernelOpFun R f x‖ₑ ≤
        (∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ * ‖f t‖ₑ ^ p') ^ (1 / p') *
          (∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ) ^ (1 / q') := by
      calc ‖∫ t in Set.Icc 0 x, R (x, t) * f t‖ₑ
          ≤ ∫⁻ t in Set.Icc 0 x, ‖R (x, t) * f t‖ₑ := eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ t in Set.Icc 0 x, (‖R (x, t)‖ₑ ^ (1 / p') * ‖f t‖ₑ) * ‖R (x, t)‖ₑ ^ (1 / q') :=
            lintegral_congr fun t ↦ by rw [eNorm_mul, hsplit t]
        _ ≤ _ := by simpa only [Pi.mul_apply, hFp, hGq] using hhold
    calc ‖volterraKernelOpFun R f x‖ₑ ^ p'
        ≤ ((∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ * ‖f t‖ₑ ^ p') ^ (1 / p') *
            (∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ) ^ (1 / q')) ^ p' :=
          ENNReal.rpow_le_rpow hstep hp'0.le
      _ = (∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ * ‖f t‖ₑ ^ p') *
            (∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ) ^ (p' / q') := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp'0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp'0.ne', ENNReal.rpow_one, one_div_mul_eq_div]
      _ ≤ (∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ * ‖f t‖ₑ ^ p') *
            volterraXInftyENorm ℓ R ^ (p' / q') :=
          mul_le_mul_right (ENNReal.rpow_le_rpow hxR (by positivity)) _
  have hint_le : ∫⁻ x in Set.Icc 0 ℓ, ‖volterraKernelOpFun R f x‖ₑ ^ p' ≤
      (volterraX1ENorm ℓ R * ∫⁻ t in Set.Icc 0 ℓ, ‖f t‖ₑ ^ p') *
        volterraXInftyENorm ℓ R ^ (p' / q') := by
    have hmeas_inner : AEMeasurable (fun x ↦ ∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ * ‖f t‖ₑ ^ p')
        (volume.restrict (Set.Icc 0 ℓ)) := by
      have hprod : AEMeasurable (fun q : ℝ × ℝ ↦
          (volterraTriangle ℓ).indicator (fun p ↦ ‖R p‖ₑ * ‖(Set.Icc 0 ℓ).indicator f p.2‖ₑ ^ p') q)
          ((volume.restrict (Set.Icc 0 ℓ)).prod volume) := by
        have h1 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖R p‖ₑ * ‖(Set.Icc 0 ℓ).indicator f p.2‖ₑ ^ p')
            (volume.restrict (volterraTriangle ℓ)) := by
          have hf2 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖(Set.Icc 0 ℓ).indicator f p.2‖ₑ ^ p')
              ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
            ((aestronglyMeasurable_indicator_of_restrict measurableSet_Icc
              hf).eNorm.pow_const p').comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
          rw [← Measure.volume_eq_prod] at hf2; exact hR.eNorm.mul hf2.restrict
        have h2 := aemeasurable_indicator_of_restrict' (measurableSet_volterraTriangle ℓ) h1
        rw [Measure.volume_eq_prod] at h2
        exact h2.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
      refine hprod.lintegral_prod_right'.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t ∈ Set.Icc 0 x
      · have hmem : (x, t) ∈ volterraTriangle ℓ := mem_volterraTriangle.mpr ⟨ht.1, ht.2, hx.2⟩
        have htl : t ∈ Set.Icc 0 ℓ := ⟨ht.1, le_trans ht.2 hx.2⟩
        simp [Set.indicator_of_mem ht, Set.indicator_of_mem hmem, Set.indicator_of_mem htl]
      · have hnot : (x, t) ∉ volterraTriangle ℓ := fun h ↦ by
          have h' := mem_volterraTriangle.mp h; exact ht ⟨h'.1, h'.2.1⟩
        simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnot]
    calc ∫⁻ x in Set.Icc 0 ℓ, ‖volterraKernelOpFun R f x‖ₑ ^ p'
        ≤ ∫⁻ x in Set.Icc 0 ℓ, (∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ * ‖f t‖ₑ ^ p') *
            volterraXInftyENorm ℓ R ^ (p' / q') := lintegral_mono_ae hpw
      _ = (∫⁻ x in Set.Icc 0 ℓ, ∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ * ‖f t‖ₑ ^ p') *
            volterraXInftyENorm ℓ R ^ (p' / q') := lintegral_mul_const'' _ hmeas_inner
      _ = (∫⁻ t in Set.Icc 0 ℓ, (∫⁻ x in Set.Icc t ℓ, ‖R (x, t)‖ₑ) * ‖f t‖ₑ ^ p') *
            volterraXInftyENorm ℓ R ^ (p' / q') := by
          rw [lintegral_abs_volterra_eq hR hf hp'0.le]
      _ ≤ (∫⁻ t in Set.Icc 0 ℓ, volterraX1ENorm ℓ R * ‖f t‖ₑ ^ p') *
            volterraXInftyENorm ℓ R ^ (p' / q') :=
          mul_le_mul_left (lintegral_mono_ae ((ae_lintegral_le_volterraX1ENorm ℓ R).mono
            fun t ht ↦ mul_le_mul_left ht _)) _
      _ = (volterraX1ENorm ℓ R * ∫⁻ t in Set.Icc 0 ℓ, ‖f t‖ₑ ^ p') *
            volterraXInftyENorm ℓ R ^ (p' / q') := by
          rw [lintegral_const_mul'' _ (hf.eNorm.pow_const p')]
  rw [eLpNorm_eq_eLpNorm' hp0 hptop (aestronglyMeasurable_volterraKernelOpFun hR hf),
    eLpNorm_eq_eLpNorm' hp0 hptop hf, eLpNorm', eLpNorm', h1sub]
  have hdiv : p' / q' * (1 / p') = 1 / q' := by field_simp [hp'0.ne', hq'0.ne']
  calc (∫⁻ x in Set.Icc 0 ℓ, ‖volterraKernelOpFun R f x‖ₑ ^ p') ^ (1 / p')
      ≤ ((volterraX1ENorm ℓ R * ∫⁻ t in Set.Icc 0 ℓ, ‖f t‖ₑ ^ p') *
          volterraXInftyENorm ℓ R ^ (p' / q')) ^ (1 / p') :=
        ENNReal.rpow_le_rpow hint_le (by positivity)
    _ = volterraX1ENorm ℓ R ^ (1 / p') * volterraXInftyENorm ℓ R ^ (1 / q') *
          (∫⁻ t in Set.Icc 0 ℓ, ‖f t‖ₑ ^ p') ^ (1 / p') := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, hdiv]
        ring

/-- Unified `eLpNorm` Schur–Hölder bound for `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_volterraKernelOpFun_le {ℓ : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {R : ℝ × ℝ → ℂ} {f : ℝ → ℂ}
    (hR : AEStronglyMeasurable R (volume.restrict (volterraTriangle ℓ)))
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 ℓ))) :
    eLpNorm (volterraKernelOpFun R f) p (volume.restrict (Set.Icc 0 ℓ)) ≤
      volterraX1ENorm ℓ R ^ (1 / p.toReal) *
        volterraXInftyENorm ℓ R ^ (1 - 1 / p.toReal) *
        eLpNorm f p (volume.restrict (Set.Icc 0 ℓ)) := by
  by_cases hp1 : p = 1
  · subst hp1; simpa using eLpNorm_volterraKernelOpFun_one_le hR hf
  · by_cases hptop : p = ∞
    · subst hptop; simpa using eLpNorm_volterraKernelOpFun_top_le hR hf
    · exact eLpNorm_volterraKernelOpFun_lt_top_le (lt_of_le_of_ne hp (Ne.symm hp1)) hptop hR hf

private theorem ae_integrableOn_volterra_mul {ℓ : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {R : ℝ × ℝ → ℂ} {f : ℝ → ℂ} (hR₁ : MemVolterraX1 ℓ R)
    (hf : MemLp f p (volume.restrict (Set.Icc 0 ℓ))) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc 0 ℓ)),
      IntegrableOn (fun t ↦ R (x, t) * f t) (Set.Icc 0 x) volume := by
  have hR₁' := (memVolterraX1_iff _ _).mp hR₁
  have hf1 : MemLp f 1 (volume.restrict (Set.Icc 0 ℓ)) := hf.mono_exponent hp
  have hm := aemeasurable_enorm_mul_volterra hR₁'.1 hf1.aestronglyMeasurable
  have hlt : ∫⁻ x in Set.Icc 0 ℓ, ∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ * ‖f t‖ₑ < ⊤ := by
    rw [← lintegral_volterraTriangle_eq_xInfty hm, lintegral_volterraTriangle_eq_x1 hm]
    calc ∫⁻ t in Set.Icc 0 ℓ, ∫⁻ x in Set.Icc t ℓ, ‖R (x, t)‖ₑ * ‖f t‖ₑ
        = ∫⁻ t in Set.Icc 0 ℓ, (∫⁻ x in Set.Icc t ℓ, ‖R (x, t)‖ₑ) * ‖f t‖ₑ :=
          setLIntegral_congr_fun measurableSet_Icc fun t _ ↦
            lintegral_mul_const' _ _ _root_.eNorm_lt_top.ne
      _ ≤ ∫⁻ t in Set.Icc 0 ℓ, volterraX1ENorm ℓ R * ‖f t‖ₑ :=
          lintegral_mono_ae ((ae_lintegral_le_volterraX1ENorm ℓ R).mono fun _ ht ↦
            mul_le_mul_left ht _)
      _ = volterraX1ENorm ℓ R * eLpNorm f 1 (volume.restrict (Set.Icc 0 ℓ)) := by
          rw [lintegral_const_mul'' _ hf1.aestronglyMeasurable.eNorm,
            eLpNorm_one_eq_lintegral_eNorm hf1.aestronglyMeasurable]
      _ < ⊤ := ENNReal.mul_lt_top hR₁'.2 hf1.eLpNorm_lt_top
  have hmeas_x : AEMeasurable (fun x ↦ ∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ * ‖f t‖ₑ)
      (volume.restrict (Set.Icc 0 ℓ)) := by
    have hprod : AEMeasurable
        (fun q : ℝ × ℝ ↦ ‖(volterraTriangle ℓ).indicator R q * (Set.Icc 0 ℓ).indicator f q.2‖ₑ)
        ((volume.restrict (Set.Icc 0 ℓ)).prod volume) :=
      (aestronglyMeasurable_prod_kernel_mul hR₁'.1 hf1.aestronglyMeasurable).eNorm.mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    refine hprod.lintegral_prod_right'.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Icc 0 x
    · have hmem : (x, t) ∈ volterraTriangle ℓ := mem_volterraTriangle.mpr ⟨ht.1, ht.2, hx.2⟩
      have htl : t ∈ Set.Icc 0 ℓ := ⟨ht.1, le_trans ht.2 hx.2⟩
      simp [Set.indicator_of_mem ht, Set.indicator_of_mem hmem, Set.indicator_of_mem htl, eNorm_mul]
    · have hnot : (x, t) ∉ volterraTriangle ℓ := fun h ↦ by
        have h' := mem_volterraTriangle.mp h; exact ht ⟨h'.1, h'.2.1⟩
      simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnot]
  filter_upwards [ae_restrict_mem measurableSet_Icc, aestronglyMeasurable_slice_xInfty hR₁'.1,
    ae_lt_top' hmeas_x hlt.ne] with x hx hmx hfin
  refine ⟨hmx.mul (hf1.aestronglyMeasurable.mono_measure
    (Measure.restrict_mono (Set.Icc_subset_Icc_right hx.2) le_rfl)), ?_⟩
  simpa only [HasFiniteIntegral, eNorm_mul] using hfin

private theorem volterraKernelOpFun_congr_ae_fun {ℓ : ℝ} {R : ℝ × ℝ → ℂ} {f₁ f₂ : ℝ → ℂ}
    (hf : f₁ =ᵐ[volume.restrict (Set.Icc 0 ℓ)] f₂) :
    volterraKernelOpFun R f₁ =ᵐ[volume.restrict (Set.Icc 0 ℓ)] volterraKernelOpFun R f₂ := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  refine setIntegral_congr_ae measurableSet_Icc ?_
  have hsub : Set.Icc 0 x ⊆ Set.Icc 0 ℓ := Set.Icc_subset_Icc_right hx.2
  have hae : ∀ᵐ t ∂volume, t ∈ Set.Icc 0 x → f₁ t = f₂ t :=
    (ae_restrict_iff' measurableSet_Icc).mp (ae_mono (Measure.restrict_mono hsub le_rfl) hf)
  filter_upwards [hae] with t ht htx; rw [ht htx]

private theorem volterraKernelOpFun_congr_ae_kernel {ℓ : ℝ} {R₁ R₂ : ℝ × ℝ → ℂ} {f : ℝ → ℂ}
    (hR : R₁ =ᵐ[volume.restrict (volterraTriangle ℓ)] R₂) :
    volterraKernelOpFun R₁ f =ᵐ[volume.restrict (Set.Icc 0 ℓ)] volterraKernelOpFun R₂ f := by
  have hprod : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),
      p ∈ volterraTriangle ℓ → R₁ p = R₂ p := by
    rw [← Measure.volume_eq_prod]
    exact (ae_restrict_iff' (measurableSet_volterraTriangle ℓ)).mp hR
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hprod)] with x hx hxt
  refine setIntegral_congr_ae measurableSet_Icc ?_
  filter_upwards [hxt] with t ht htx
  rw [ht (mem_volterraTriangle.mpr ⟨htx.1, htx.2, hx.2⟩)]

private theorem memLp_volterraKernelOpFun {ℓ : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {R : ℝ × ℝ → ℂ} {f : ℝ → ℂ} (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R)
    (hf : MemLp f p (volume.restrict (Set.Icc 0 ℓ))) :
    MemLp (volterraKernelOpFun R f) p (volume.restrict (Set.Icc 0 ℓ)) := by
  have hR₁' := (memVolterraX1_iff _ _).mp hR₁
  have hRinf' := (memVolterraXInfty_iff _ _).mp hRinf
  change eLpNorm (volterraKernelOpFun R f) p (volume.restrict (Set.Icc 0 ℓ)) < ⊤
  refine lt_of_le_of_lt (eLpNorm_volterraKernelOpFun_le hp hR₁'.1 hf.aestronglyMeasurable) ?_
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ?_) hf.eLpNorm_lt_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hR₁'.2.ne
  · have h1 : 0 ≤ 1 - 1 / p.toReal := by
      by_cases htop : p = ∞
      · simp [htop]
      · have hp1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
        linarith [div_le_one_of_le₀ hp1 (by linarith)]
    exact ENNReal.rpow_lt_top_of_nonneg h1 hRinf'.2.ne

private theorem volterraOpBound_ofReal (ℓ : ℝ) (p : ℝ≥0∞) (R : ℝ × ℝ → ℂ) :
    (volterraX1ENorm ℓ R ^ (1 / p.toReal) *
        volterraXInftyENorm ℓ R ^ (1 - 1 / p.toReal)).toReal =
      volterraX1Norm ℓ R ^ (1 / p.toReal) * volterraXInftyNorm ℓ R ^ (1 - 1 / p.toReal) := by
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    volterraX1Norm_def, volterraXInftyNorm_def]

private theorem volterraOpBound_nonneg (ℓ : ℝ) (p : ℝ≥0∞) (R : ℝ × ℝ → ℂ) :
    0 ≤ volterraX1Norm ℓ R ^ (1 / p.toReal) * volterraXInftyNorm ℓ R ^ (1 - 1 / p.toReal) :=
  mul_nonneg (Real.rpow_nonneg (volterraX1Norm_nonneg ℓ R) _)
    (Real.rpow_nonneg (volterraXInftyNorm_nonneg ℓ R) _)

/-- The bounded Volterra integral operator `ℛ : L^p[0, ℓ] →L[ℂ] L^p[0, ℓ]` (`1 ≤ p ≤ ∞`)
associated to a kernel `R ∈ X₁(ℓ) ∩ X∞(ℓ)`. -/
noncomputable def volterraKernelOp (ℓ : ℝ) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)]
    (R : ℝ × ℝ → ℂ) (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R) :
    Lp ℂ p (volume.restrict (Set.Icc 0 ℓ)) →L[ℂ] Lp ℂ p (volume.restrict (Set.Icc 0 ℓ)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_volterraKernelOpFun hp.out hR₁ hRinf (Lp.memLp f)).toLp (volterraKernelOpFun R f)
      map_add' := fun f g ↦ by
        refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
        refine (volterraKernelOpFun_congr_ae_fun (Lp.coeFn_add f g)).trans ?_
        refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
        refine Filter.EventuallyEq.trans ?_ ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).symm
        filter_upwards [ae_integrableOn_volterra_mul hp.out hR₁ (Lp.memLp f),
          ae_integrableOn_volterra_mul hp.out hR₁ (Lp.memLp g)] with x hfx hgx
        simp only [volterraKernelOpFun_apply, Pi.add_apply, mul_add]
        exact integral_add hfx hgx
      map_smul' := fun c f ↦ by
        refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
        refine (volterraKernelOpFun_congr_ae_fun (Lp.coeFn_smul c f)).trans ?_
        refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
        refine Filter.EventuallyEq.trans ?_ ((MemLp.coeFn_toLp _).const_smul c).symm
        filter_upwards with x
        simp only [volterraKernelOpFun_apply, Pi.smul_apply, smul_eq_mul,
          mul_left_comm (R (x, _)) c, ← integral_const_mul] }
    (volterraX1Norm ℓ R ^ (1 / p.toReal) * volterraXInftyNorm ℓ R ^ (1 - 1 / p.toReal))
    (fun f ↦ by
      have hR₁' := (memVolterraX1_iff _ _).mp hR₁
      have hRinf' := (memVolterraXInfty_iff _ _).mp hRinf
      change ‖(memLp_volterraKernelOpFun hp.out hR₁ hRinf (Lp.memLp f)).toLp _‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def, ← volterraOpBound_ofReal ℓ p R, ← ENNReal.toReal_mul]
      have hfin : volterraX1ENorm ℓ R ^ (1 / p.toReal) *
          volterraXInftyENorm ℓ R ^ (1 - 1 / p.toReal) *
          eLpNorm (f : ℝ → ℂ) p (volume.restrict (Set.Icc 0 ℓ)) ≠ ⊤ := by
        have h1 : 0 ≤ 1 - 1 / p.toReal := by
          by_cases htop : p = ∞
          · simp [htop]
          · have hp1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp.out
            linarith [div_le_one_of_le₀ hp1 (by linarith)]
        exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hR₁'.2.ne)
          (ENNReal.rpow_lt_top_of_nonneg h1 hRinf'.2.ne)) (Lp.eLpNorm_lt_top f)).ne
      exact ENNReal.toReal_mono hfin
        (eLpNorm_volterraKernelOpFun_le hp.out hR₁'.1 (Lp.aestronglyMeasurable f)))

/-- A.e. evaluation formula for `volterraKernelOp`. -/
theorem coeFn_volterraKernelOp {ℓ : ℝ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    {R : ℝ × ℝ → ℂ} (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R)
    (f : Lp ℂ p (volume.restrict (Set.Icc 0 ℓ))) :
    (volterraKernelOp ℓ p R hR₁ hRinf f : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Icc 0 ℓ)] volterraKernelOpFun R f :=
  MemLp.coeFn_toLp (memLp_volterraKernelOpFun hp.out hR₁ hRinf (Lp.memLp f))

/-- Schur–Hölder operator-norm bound `‖ℛ‖_p ≤ ‖R‖_{X₁}^{1/p} ‖R‖_{X∞}^{1 - 1/p}` (`1 ≤ p ≤ ∞`). -/
theorem norm_volterraKernelOp_le {ℓ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R : ℝ × ℝ → ℂ} (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R) :
    ‖volterraKernelOp ℓ p R hR₁ hRinf‖ ≤
      volterraX1Norm ℓ R ^ (1 / p.toReal) * volterraXInftyNorm ℓ R ^ (1 - 1 / p.toReal) :=
  LinearMap.mkContinuous_norm_le _ (volterraOpBound_nonneg ℓ p R) _

/-- `L¹` operator-norm upper bound `‖ℛ‖₁ ≤ ‖R‖_{X₁}`. -/
theorem norm_volterraKernelOp_one_le {ℓ : ℝ} {R : ℝ × ℝ → ℂ}
    (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R) :
    ‖volterraKernelOp ℓ 1 R hR₁ hRinf‖ ≤ volterraX1Norm ℓ R := by
  simpa using norm_volterraKernelOp_le (p := 1) hR₁ hRinf

/-- `L∞` operator-norm upper bound `‖ℛ‖_∞ ≤ ‖R‖_{X∞}`. -/
theorem norm_volterraKernelOp_top_le {ℓ : ℝ} {R : ℝ × ℝ → ℂ}
    (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R) :
    ‖volterraKernelOp ℓ ∞ R hR₁ hRinf‖ ≤ volterraXInftyNorm ℓ R := by
  simpa using norm_volterraKernelOp_le (p := ∞) hR₁ hRinf

theorem volterraKernelOp_congr_ae {ℓ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R₁ R₂ : ℝ × ℝ → ℂ} (hR₁ : MemVolterraX1 ℓ R₁) (hRinf : MemVolterraXInfty ℓ R₁)
    (hR₂₁ : MemVolterraX1 ℓ R₂) (hR₂inf : MemVolterraXInfty ℓ R₂)
    (hae : R₁ =ᵐ[volume.restrict (volterraTriangle ℓ)] R₂) :
    volterraKernelOp ℓ p R₁ hR₁ hRinf = volterraKernelOp ℓ p R₂ hR₂₁ hR₂inf := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  exact (coeFn_volterraKernelOp hR₁ hRinf f).trans
    ((volterraKernelOpFun_congr_ae_kernel hae).trans (coeFn_volterraKernelOp hR₂₁ hR₂inf f).symm)

theorem volterraKernelOp_add {ℓ : ℝ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    {R₁ R₂ : ℝ × ℝ → ℂ} (h1 : MemVolterraX1 ℓ R₁) (h1inf : MemVolterraXInfty ℓ R₁)
    (h2 : MemVolterraX1 ℓ R₂) (h2inf : MemVolterraXInfty ℓ R₂) :
    volterraKernelOp ℓ p (R₁ + R₂) (h1.add h2) (h1inf.add h2inf) =
      volterraKernelOp ℓ p R₁ h1 h1inf + volterraKernelOp ℓ p R₂ h2 h2inf := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ((coeFn_volterraKernelOp _ _ f).trans ?_)
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
  refine Filter.EventuallyEq.trans ?_
    ((coeFn_volterraKernelOp h1 h1inf f).add (coeFn_volterraKernelOp h2 h2inf f)).symm
  filter_upwards [ae_integrableOn_volterra_mul hp.out h1 (Lp.memLp f),
    ae_integrableOn_volterra_mul hp.out h2 (Lp.memLp f)] with x hx1 hx2
  simp only [volterraKernelOpFun_apply, Pi.add_apply, add_mul]
  exact integral_add hx1 hx2

theorem volterraKernelOp_sub {ℓ : ℝ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    {R₁ R₂ : ℝ × ℝ → ℂ} (h1 : MemVolterraX1 ℓ R₁) (h1inf : MemVolterraXInfty ℓ R₁)
    (h2 : MemVolterraX1 ℓ R₂) (h2inf : MemVolterraXInfty ℓ R₂) :
    volterraKernelOp ℓ p (R₁ - R₂) (h1.sub h2) (h1inf.sub h2inf) =
      volterraKernelOp ℓ p R₁ h1 h1inf - volterraKernelOp ℓ p R₂ h2 h2inf := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ((coeFn_volterraKernelOp _ _ f).trans ?_)
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm
  refine Filter.EventuallyEq.trans ?_
    ((coeFn_volterraKernelOp h1 h1inf f).sub (coeFn_volterraKernelOp h2 h2inf f)).symm
  filter_upwards [ae_integrableOn_volterra_mul hp.out h1 (Lp.memLp f),
    ae_integrableOn_volterra_mul hp.out h2 (Lp.memLp f)] with x hx1 hx2
  simp only [volterraKernelOpFun_apply, Pi.sub_apply, sub_mul]
  exact integral_sub hx1 hx2

theorem volterraKernelOp_zero {ℓ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    volterraKernelOp ℓ p 0 (MemVolterraX1.zero ℓ) (MemVolterraXInfty.zero ℓ) = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ((coeFn_volterraKernelOp _ _ f).trans ?_)
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ p _).symm
  exact Filter.Eventually.of_forall fun x ↦ by simp [volterraKernelOpFun_apply]

/-! ### Exact `L∞` and `L¹` Operator Norms -/

private noncomputable def ratStepFun (ℓ : ℝ) (N : ℕ) (c : Fin N → ℚ × ℚ) (x : ℝ) : ℂ :=
  ∑ j : Fin N,
    (Set.Ico ((j : ℝ) * ℓ / N) (((j : ℝ) + 1) * ℓ / N)).indicator
      (fun _ ↦ ((c j).1 : ℂ) + ((c j).2 : ℂ) * Complex.I) x

private theorem measurable_ratStepFun (ℓ : ℝ) (N : ℕ) (c : Fin N → ℚ × ℚ) :
    Measurable (ratStepFun ℓ N c) :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ico

private theorem integrableOn_ratStepFun (ℓ : ℝ) (N : ℕ) (c : Fin N → ℚ × ℚ) :
    IntegrableOn (ratStepFun ℓ N c) (Set.Icc 0 ℓ) := by
  classical
  have hterm : ∀ j : Fin N, IntegrableOn
      ((Set.Ico ((j : ℝ) * ℓ / N) (((j : ℝ) + 1) * ℓ / N)).indicator
        (fun _ ↦ ((c j).1 : ℂ) + ((c j).2 : ℂ) * Complex.I)) (Set.Icc 0 ℓ) := fun _ ↦
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ico
  have hsum : ∀ s : Finset (Fin N), IntegrableOn
      (fun x ↦ ∑ j ∈ s, (Set.Ico ((j : ℝ) * ℓ / N) (((j : ℝ) + 1) * ℓ / N)).indicator
        (fun _ ↦ ((c j).1 : ℂ) + ((c j).2 : ℂ) * Complex.I) x) (Set.Icc 0 ℓ) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      exact ((hterm a).add ih).congr_fun
        (fun x _ ↦ by simp [Finset.sum_insert ha]) measurableSet_Icc
  exact hsum Finset.univ

private theorem integrableOn_indicator_Icc_subset {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc 0 a)) :
    IntegrableOn ((Set.Icc 0 a).indicator f) (Set.Icc 0 b) := by
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc, IntegrableOn,
    Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right hab)]
  exact hf

private theorem integrableOn_mul_bdd {s : Set ℝ} {φ f : ℝ → ℂ}
    (hφ : IntegrableOn φ s) (hf_meas : Measurable f) (hf_le : ∀ t, ‖f t‖ ≤ 1) :
    IntegrableOn (fun t ↦ φ t * f t) s := by
  refine ⟨hφ.aestronglyMeasurable.mul hf_meas.aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hφ.2
  rw [eNorm_mul, ← ofReal_norm (f t)]
  exact mul_le_of_le_one_right zero_le (by simpa using ENNReal.ofReal_le_ofReal (hf_le t))

private theorem exists_ratStepFun_approx {ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc 0 ℓ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : Fin N → ℚ × ℚ),
      ∫⁻ x in Set.Icc 0 ℓ, ‖f x - ratStepFun ℓ N c x‖ₑ < ENNReal.ofReal ε := by
  have hmem : MemLp f 1 (volume.restrict (Set.Icc 0 ℓ)) := memLp_one_iff_integrable.mpr hf
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨h, _, hfh, hcont, _⟩ :=
    hmem.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.one_ne_top hε2
  have hfh' : ∫⁻ x in Set.Icc 0 ℓ, ‖f x - h x‖ₑ ≤ ENNReal.ofReal (ε / 2) := by
    rwa [eLpNorm_one_eq_lintegral_eNorm
      (hf.aestronglyMeasurable.sub hcont.aestronglyMeasurable)] at hfh
  set η : ℝ := ε / (8 * ℓ) with hη_def
  have hη : 0 < η := by positivity
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := ℓ)).uniformContinuousOn_of_continuous
    hcont.continuousOn
  obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  obtain ⟨n, hn⟩ := exists_nat_gt (ℓ / δ)
  let N : ℕ := n + 1
  have hN0 : (0 : ℝ) < N := by positivity
  have hstep : ℓ / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN0]
    have h1 : ℓ < δ * n := by rwa [div_lt_iff₀ hδ, mul_comm] at hn
    have h2 : (n : ℝ) < N := by exact_mod_cast Nat.lt_succ_self n
    nlinarith
  have hrat : ∀ z : ℂ, ∃ q : ℚ × ℚ,
      ‖z - ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ < η := fun z ↦ by
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - η / 2 < z.re + η / 2 by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - η / 2 < z.im + η / 2 by linarith)
    refine ⟨(a, b), ?_⟩
    dsimp only
    have hre : |(z - ((a : ℂ) + (b : ℂ) * Complex.I)).re| < η / 2 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.ratCast_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ratCast_im, Complex.I_im, mul_one, sub_zero, add_zero]
      exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have him : |(z - ((a : ℂ) + (b : ℂ) * Complex.I)).im| < η / 2 := by
      simp only [Complex.sub_im, Complex.add_im, Complex.ratCast_im, Complex.mul_im,
        Complex.I_im, mul_one, Complex.ratCast_re, Complex.I_re, mul_zero, add_zero, zero_add]
      exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    linarith [Complex.norm_le_abs_re_add_abs_im (z - ((a : ℂ) + (b : ℂ) * Complex.I))]
  choose c hc using fun j : Fin N ↦ hrat (h ((j : ℝ) * ℓ / N))
  refine ⟨N, c, ?_⟩
  have hpoint : ∀ x ∈ Set.Ico 0 ℓ, ‖h x - ratStepFun ℓ N c x‖ₑ ≤ ENNReal.ofReal (2 * η) := by
    intro x hx
    have hidx_nonneg : 0 ≤ (N : ℝ) * x / ℓ := by have := hx.1; positivity
    have hidx_lt : (N : ℝ) * x / ℓ < N := by rw [div_lt_iff₀ hℓ]; nlinarith [hx.2]
    let j₀ : Fin N := ⟨⌊(N : ℝ) * x / ℓ⌋₊, (Nat.floor_lt hidx_nonneg).mpr hidx_lt⟩
    have hj₀_mem : x ∈ Set.Ico ((j₀ : ℝ) * ℓ / N) (((j₀ : ℝ) + 1) * ℓ / N) := by
      constructor
      · rw [div_le_iff₀ hN0]
        have hfl := Nat.floor_le hidx_nonneg; rw [le_div_iff₀ hℓ] at hfl; linarith
      · rw [lt_div_iff₀ hN0]
        have hfl := Nat.lt_floor_add_one ((N : ℝ) * x / ℓ); rw [div_lt_iff₀ hℓ] at hfl; linarith
    have hval : ratStepFun ℓ N c x = ((c j₀).1 : ℂ) + ((c j₀).2 : ℂ) * Complex.I := by
      unfold ratStepFun
      rw [Finset.sum_eq_single j₀]
      · exact Set.indicator_of_mem hj₀_mem _
      · intro j _ hne
        refine Set.indicator_of_notMem (fun hj ↦ hne ?_) _
        ext; by_contra hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have hle : (j : ℝ) + 1 ≤ (j₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          have : ((j : ℝ) + 1) * ℓ / N ≤ (j₀ : ℝ) * ℓ / N := by gcongr
          linarith [hj.2, hj₀_mem.1]
        · have hle : (j₀ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          have : ((j₀ : ℝ) + 1) * ℓ / N ≤ (j : ℝ) * ℓ / N := by gcongr
          linarith [hj₀_mem.2, hj.1]
      · intro h0; exact absurd (Finset.mem_univ j₀) h0
    have hj₀_icc : (j₀ : ℝ) * ℓ / N ∈ Set.Icc 0 ℓ := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hN0]
      have hle : (j₀ : ℝ) ≤ N := by exact_mod_cast j₀.2.le
      nlinarith
    have hdist : dist x ((j₀ : ℝ) * ℓ / N) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj₀_mem.1)]
      have : ((j₀ : ℝ) + 1) * ℓ / N - (j₀ : ℝ) * ℓ / N = ℓ / N := by ring
      linarith [hj₀_mem.2]
    have h1 : ‖h x - h ((j₀ : ℝ) * ℓ / N)‖ < η := by
      simpa [dist_eq_norm] using hucδ x ⟨hx.1, hx.2.le⟩ _ hj₀_icc hdist
    have h2 : ‖h x - ratStepFun ℓ N c x‖ ≤ 2 * η := by
      rw [hval]
      linarith [norm_sub_le_norm_sub_add_norm_sub (h x) (h ((j₀ : ℝ) * ℓ / N))
        (((c j₀).1 : ℂ) + ((c j₀).2 : ℂ) * Complex.I), hc j₀]
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h2
  have hhs : ∫⁻ x in Set.Icc 0 ℓ, ‖h x - ratStepFun ℓ N c x‖ₑ ≤ ENNReal.ofReal (ε / 4) := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
    calc ∫⁻ x in Set.Ico 0 ℓ, ‖h x - ratStepFun ℓ N c x‖ₑ
        ≤ ∫⁻ _ in Set.Ico 0 ℓ, ENNReal.ofReal (2 * η) :=
          lintegral_mono_ae
            ((ae_restrict_iff' measurableSet_Ico).mpr (Filter.Eventually.of_forall hpoint))
      _ = ENNReal.ofReal (2 * η) * volume (Set.Ico 0 ℓ) := setLIntegral_const _ _
      _ = ENNReal.ofReal (ε / 4) := by
          rw [Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul (by positivity), hη_def]
          congr 1; field_simp; ring
  calc ∫⁻ x in Set.Icc 0 ℓ, ‖f x - ratStepFun ℓ N c x‖ₑ
      ≤ ∫⁻ x in Set.Icc 0 ℓ, (‖f x - h x‖ₑ + ‖h x - ratStepFun ℓ N c x‖ₑ) :=
        lintegral_mono fun x ↦ by
          have := eNorm_add_le (f x - h x) (h x - ratStepFun ℓ N c x)
          rwa [sub_add_sub_cancel] at this
    _ = (∫⁻ x in Set.Icc 0 ℓ, ‖f x - h x‖ₑ) +
          (∫⁻ x in Set.Icc 0 ℓ, ‖h x - ratStepFun ℓ N c x‖ₑ) :=
        lintegral_add_left' (hf.aestronglyMeasurable.sub hcont.aestronglyMeasurable).eNorm _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 4) := add_le_add hfh' hhs
    _ = ENNReal.ofReal (3 * ε / 4) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)

private theorem volterraXInftyENorm_eq_zero_of_le {ℓ : ℝ} (hℓ : ℓ ≤ 0) (R : ℝ × ℝ → ℂ) :
    volterraXInftyENorm ℓ R = 0 := by
  have hmeas : volume.restrict (Set.Icc 0 ℓ) = 0 := by
    rw [Measure.restrict_eq_zero]
    rcases lt_or_eq_of_le hℓ with hlt | rfl
    · simp [Set.Icc_eq_empty_of_lt hlt]
    · simp
  rw [volterraXInftyENorm_def, hmeas, essSup_measure_zero]; rfl

private theorem volterraX1ENorm_eq_zero_of_le {ℓ : ℝ} (hℓ : ℓ ≤ 0) (R : ℝ × ℝ → ℂ) :
    volterraX1ENorm ℓ R = 0 := by
  have hmeas : volume.restrict (Set.Icc 0 ℓ) = 0 := by
    rw [Measure.restrict_eq_zero]
    rcases lt_or_eq_of_le hℓ with hlt | rfl
    · simp [Set.Icc_eq_empty_of_lt hlt]
    · simp
  rw [volterraX1ENorm_def, hmeas, essSup_measure_zero]; rfl

/-- Exact `L∞` operator norm of the Volterra integral operator: `‖ℛ‖_∞ = ‖R‖_{X∞}`. -/
theorem norm_volterraKernelOp_top {ℓ : ℝ} {R : ℝ × ℝ → ℂ}
    (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R) :
    ‖volterraKernelOp ℓ ∞ R hR₁ hRinf‖ = volterraXInftyNorm ℓ R := by
  refine le_antisymm (norm_volterraKernelOp_top_le hR₁ hRinf) ?_
  by_cases hℓ : ℓ ≤ 0
  · rw [volterraXInftyNorm_def, volterraXInftyENorm_eq_zero_of_le hℓ]; simp
  push Not at hℓ
  set M := volterraXInftyNorm ℓ R with hM_def
  by_cases hM : M ≤ 0
  · exact le_trans hM (norm_nonneg _)
  push Not at hM
  have hRinf' := (memVolterraXInfty_iff _ _).mp hRinf
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := ε / 3 with hδ_def
  have hδ : 0 < δ := by positivity
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 ℓ)
  let E : Set ℝ := {x ∈ Set.Icc 0 ℓ |
    ENNReal.ofReal (M - δ) < ∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ ∧
    IntegrableOn (fun t ↦ R (x, t)) (Set.Icc 0 x)}
  have hE_ne : μ E ≠ 0 := by
    intro hE0
    have hae_int : ∀ᵐ x ∂μ, IntegrableOn (fun t ↦ R (x, t)) (Set.Icc 0 x) := by
      filter_upwards [aestronglyMeasurable_slice_xInfty hRinf'.1,
        ae_lintegral_le_volterraXInftyENorm ℓ R] with x hmx hxle
      exact ⟨hmx, lt_of_le_of_lt hxle hRinf'.2⟩
    have hae_le : ∀ᵐ x ∂μ, ∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ ≤ ENNReal.ofReal (M - δ) := by
      have hEc : ∀ᵐ x ∂μ, x ∉ E := ae_iff.mpr (by simpa using hE0)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_int, hEc] with x hx hint hnot
      by_contra hgt; exact hnot ⟨hx, not_le.mp hgt, hint⟩
    have hsup : volterraXInftyENorm ℓ R ≤ ENNReal.ofReal (M - δ) := by
      rw [volterraXInftyENorm_def]; exact essSup_le_of_ae_le _ hae_le
    have hMle : M ≤ (ENNReal.ofReal (M - δ)).toReal := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup
      rwa [← volterraXInftyNorm_def, ← hM_def] at this
    rw [ENNReal.toReal_ofReal'] at hMle
    rcases max_cases (M - δ) 0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  let ι := Σ N : ℕ, Fin N → ℚ × ℚ
  let Eg : ι → Set ℝ := fun p ↦ {x ∈ E |
    ∫⁻ t in Set.Icc 0 ℓ,
      ‖(Set.Icc 0 x).indicator (fun t ↦ R (x, t)) t - ratStepFun ℓ p.1 p.2 t‖ₑ <
      ENNReal.ofReal δ}
  have hcov : E ⊆ ⋃ p : ι, Eg p := fun x hx ↦ by
    obtain ⟨N, c, happrox⟩ :=
      exists_ratStepFun_approx hℓ (integrableOn_indicator_Icc_subset hx.1.2 hx.2.2) hδ
    exact Set.mem_iUnion.mpr ⟨⟨N, c⟩, hx, happrox⟩
  obtain ⟨p, hEp⟩ : ∃ p : ι, μ (Eg p) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hE_ne (measure_mono_null hcov (measure_iUnion_null hall))
  let g : ℝ → ℂ := ratStepFun ℓ p.1 p.2
  let f : ℝ → ℂ := fun t ↦ if g t = 0 then 0 else starRingEnd ℂ (g t) / (‖g t‖ : ℂ)
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_eq_fun (measurable_ratStepFun ℓ p.1 p.2) measurable_const)
      measurable_const
      ((Complex.continuous_conj.measurable.comp (measurable_ratStepFun ℓ p.1 p.2)).div
        (Complex.continuous_ofReal.measurable.comp
          (continuous_norm.measurable.comp (measurable_ratStepFun ℓ p.1 p.2))))
  have hf_norm : ∀ t, ‖f t‖ ≤ 1 := fun t ↦ by
    dsimp only [f]; split_ifs with hg
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hg)]
  have hgf : ∀ t, g t * f t = (‖g t‖ : ℂ) := fun t ↦ by
    dsimp only [f]; split_ifs with hg
    · simp [hg]
    · rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hg))]
  have hf_mem : MemLp f ∞ μ :=
    memLp_top_of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hf_norm)
  let F : Lp ℂ ∞ μ := hf_mem.toLp f
  have hF_norm : ‖F‖ ≤ 1 := by
    rw [Lp.norm_toLp]
    have h1 : eLpNorm f ∞ μ ≤ ENNReal.ofReal 1 := by
      rw [eLpNorm_exponent_top hf_meas.aestronglyMeasurable]
      exact essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hf_norm t))
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  set T := volterraKernelOp ℓ ∞ R hR₁ hRinf
  have hTF_eq : (T F : ℝ → ℂ) =ᵐ[μ] volterraKernelOpFun R f :=
    (coeFn_volterraKernelOp hR₁ hRinf F).trans
      (volterraKernelOpFun_congr_ae_fun (MemLp.coeFn_toLp hf_mem))
  have hTF_ge : ∀ x ∈ Eg p, M - 3 * δ ≤ ‖volterraKernelOpFun R f x‖ := by
    intro x hx
    set φ : ℝ → ℂ := (Set.Icc 0 x).indicator (fun t ↦ R (x, t))
    have hφ_int : IntegrableOn φ (Set.Icc 0 ℓ) :=
      integrableOn_indicator_Icc_subset hx.1.1.2 hx.1.2.2
    have hg_int : IntegrableOn g (Set.Icc 0 ℓ) := integrableOn_ratStepFun ℓ p.1 p.2
    have hφf_int := integrableOn_mul_bdd hφ_int hf_meas hf_norm
    have hgf_int := integrableOn_mul_bdd hg_int hf_meas hf_norm
    have hT_eq : volterraKernelOpFun R f x = ∫ t in Set.Icc 0 ℓ, φ t * f t := by
      rw [volterraKernelOpFun_apply, ← integral_indicator measurableSet_Icc,
        ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Set.Icc 0 x
      · simp [φ, ht, Set.Icc_subset_Icc_right hx.1.1.2 ht]
      · by_cases htl : t ∈ Set.Icc 0 ℓ <;> simp [φ, ht, htl]
    have h_diff : ‖∫ t in Set.Icc 0 ℓ, (φ t - g t) * f t‖ ≤ δ := by
      calc ‖∫ t in Set.Icc 0 ℓ, (φ t - g t) * f t‖
          ≤ ∫ t in Set.Icc 0 ℓ, ‖(φ t - g t) * f t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Icc 0 ℓ, ‖φ t - g t‖ := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hφ_int.sub hg_int).norm (Filter.Eventually.of_forall fun t ↦ ?_)
            dsimp only; rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) (hf_norm t)
        _ = (∫⁻ t in Set.Icc 0 ℓ, ‖φ t - g t‖ₑ).toReal :=
            integral_norm_eq_lintegral_eNorm (hφ_int.sub hg_int).aestronglyMeasurable
        _ ≤ δ := by
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx.2.le
            rwa [ENNReal.toReal_ofReal hδ.le] at this
    have h_gval : ‖∫ t in Set.Icc 0 ℓ, g t * f t‖ = (∫⁻ t in Set.Icc 0 ℓ, ‖g t‖ₑ).toReal := by
      have h1 : ∫ t in Set.Icc 0 ℓ, g t * f t = ((∫ t in Set.Icc 0 ℓ, ‖g t‖ : ℝ) : ℂ) := by
        simp_rw [hgf]; exact integral_ofReal
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        integral_norm_eq_lintegral_eNorm hg_int.aestronglyMeasurable]
    have h_g_lb : M - 2 * δ ≤ (∫⁻ t in Set.Icc 0 ℓ, ‖g t‖ₑ).toReal := by
      have hφ_int_eq : ∫⁻ t in Set.Icc 0 ℓ, ‖φ t‖ₑ = ∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ := by
        rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ Set.Icc 0 x
        · simp [φ, ht, Set.Icc_subset_Icc_right hx.1.1.2 ht]
        · simp [φ, ht]
      have hle : ENNReal.ofReal (M - δ) ≤ (∫⁻ t in Set.Icc 0 ℓ, ‖g t‖ₑ) + ENNReal.ofReal δ := by
        calc ENNReal.ofReal (M - δ)
            ≤ ∫⁻ t in Set.Icc 0 x, ‖R (x, t)‖ₑ := hx.1.2.1.le
          _ = ∫⁻ t in Set.Icc 0 ℓ, ‖φ t‖ₑ := hφ_int_eq.symm
          _ ≤ ∫⁻ t in Set.Icc 0 ℓ, (‖g t‖ₑ + ‖φ t - g t‖ₑ) :=
              lintegral_mono fun t ↦ by
                have := eNorm_add_le (g t) (φ t - g t); rwa [add_sub_cancel] at this
          _ = (∫⁻ t in Set.Icc 0 ℓ, ‖g t‖ₑ) + ∫⁻ t in Set.Icc 0 ℓ, ‖φ t - g t‖ₑ :=
              lintegral_add_left' hg_int.aestronglyMeasurable.eNorm _
          _ ≤ (∫⁻ t in Set.Icc 0 ℓ, ‖g t‖ₑ) + ENNReal.ofReal δ := add_le_add_right hx.2.le _
      have hg_fin : ∫⁻ t in Set.Icc 0 ℓ, ‖g t‖ₑ ≠ ⊤ := hg_int.2.ne
      have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg_fin, ENNReal.ofReal_ne_top⟩) hle
      rw [ENNReal.toReal_add hg_fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le,
        ENNReal.toReal_ofReal'] at htr
      linarith [le_max_left (M - δ) 0]
    have hsub_eq : (∫ t in Set.Icc 0 ℓ, φ t * f t) - (∫ t in Set.Icc 0 ℓ, g t * f t) =
        ∫ t in Set.Icc 0 ℓ, (φ t - g t) * f t := by
      rw [← integral_sub hφf_int hgf_int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)
    have htri := norm_sub_norm_le (∫ t in Set.Icc 0 ℓ, g t * f t) (∫ t in Set.Icc 0 ℓ, φ t * f t)
    rw [norm_sub_rev, hsub_eq, h_gval, ← hT_eq] at htri
    linarith
  have hnormTF : M - 3 * δ ≤ ‖T F‖ := by
    by_contra hlt; push Not at hlt
    have hae_lt : ∀ᵐ x ∂μ, ‖(T F : ℝ → ℂ) x‖ ≤ ‖T F‖ := by
      filter_upwards [ae_le_essSup (f := fun x ↦ ‖(T F : ℝ → ℂ) x‖ₑ) (μ := μ)] with x hx
      have hfin : eLpNorm (T F : ℝ → ℂ) ∞ μ ≠ ⊤ := (Lp.eLpNorm_lt_top (T F)).ne
      rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable (T F))]
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (T F))] at hfin
      have := ENNReal.toReal_mono hfin hx
      rwa [toReal_eNorm] at this
    have hnull : μ {x | ¬((T F : ℝ → ℂ) x = volterraKernelOpFun R f x ∧
        ‖(T F : ℝ → ℂ) x‖ ≤ ‖T F‖)} = 0 := ae_iff.mp (hTF_eq.and hae_lt)
    have hsub : Eg p ⊆ {x | ¬((T F : ℝ → ℂ) x = volterraKernelOpFun R f x ∧
        ‖(T F : ℝ → ℂ) x‖ ≤ ‖T F‖)} := fun x hx ⟨heq, hle⟩ ↦ by
      have := hTF_ge x hx; rw [← heq] at this; linarith
    exact hEp (measure_mono_null hsub hnull)
  have hleT : ‖T F‖ ≤ ‖T‖ := by
    calc ‖T F‖ ≤ ‖T‖ * ‖F‖ := T.le_opNorm F
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hF_norm (norm_nonneg T)
      _ = ‖T‖ := mul_one _
  linarith

/-- Exact `L¹` operator norm of the Volterra integral operator: `‖ℛ‖₁ = ‖R‖_{X₁}`. -/
theorem norm_volterraKernelOp_one {ℓ : ℝ} {R : ℝ × ℝ → ℂ}
    (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R) :
    ‖volterraKernelOp ℓ 1 R hR₁ hRinf‖ = volterraX1Norm ℓ R := by
  refine le_antisymm (norm_volterraKernelOp_one_le hR₁ hRinf) ?_
  by_cases hℓ : ℓ ≤ 0
  · rw [volterraX1Norm_def, volterraX1ENorm_eq_zero_of_le hℓ]; simp
  push Not at hℓ
  set M := volterraX1Norm ℓ R with hM_def
  by_cases hM : M ≤ 0
  · exact le_trans hM (norm_nonneg _)
  push Not at hM
  have hR₁' := (memVolterraX1_iff _ _).mp hR₁
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := ε / 3 with hδ_def
  have hδ : 0 < δ := by positivity
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 ℓ)
  have hRind : AEStronglyMeasurable ((volterraTriangle ℓ).indicator R)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact aestronglyMeasurable_indicator_of_restrict (measurableSet_volterraTriangle ℓ) hR₁'.1
  let R₀ : ℝ × ℝ → ℂ := (volterraTriangle ℓ).indicator (hRind.mk ((volterraTriangle ℓ).indicator R))
  have hR₀_meas : Measurable R₀ :=
    hRind.stronglyMeasurable_mk.measurable.indicator (measurableSet_volterraTriangle ℓ)
  have hR₀_ae_prod : R₀ =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)]
      (volterraTriangle ℓ).indicator R := by
    filter_upwards [hRind.ae_eq_mk] with p hp
    dsimp only [R₀]
    by_cases hmem : p ∈ volterraTriangle ℓ
    · simp only [Set.indicator_of_mem hmem]; exact hp.symm.trans (Set.indicator_of_mem hmem R)
    · simp [hmem]
  have hR₀_ae_tri : R₀ =ᵐ[volume.restrict (volterraTriangle ℓ)] R := by
    change ∀ᵐ p ∂volume.restrict (volterraTriangle ℓ), R₀ p = R p
    rw [ae_restrict_iff' (measurableSet_volterraTriangle ℓ)]
    have h1 : R₀ =ᵐ[volume] (volterraTriangle ℓ).indicator R := by rwa [Measure.volume_eq_prod]
    filter_upwards [h1] with p hp hmem
    simpa [hmem] using hp
  have hR₀_slice_eq : ∀ᵐ t ∂μ,
      ∫⁻ x in Set.Icc 0 ℓ, ‖R₀ (x, t)‖ₑ = ∫⁻ x in Set.Icc t ℓ, ‖R (x, t)‖ₑ := by
    have hswap : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),
        R₀ p.swap = (volterraTriangle ℓ).indicator R p.swap :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hR₀_ae_prod
    have hprod_ae : ∀ᵐ t ∂(volume : Measure ℝ),
        ∀ᵐ x ∂(volume : Measure ℝ), R₀ (x, t) = (volterraTriangle ℓ).indicator R (x, t) :=
      Measure.ae_ae_of_ae_prod hswap
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_mono Measure.restrict_le_self hprod_ae] with t ht htx
    have htx' : ∀ᵐ x ∂μ, R₀ (x, t) = (volterraTriangle ℓ).indicator R (x, t) :=
      ae_mono Measure.restrict_le_self htx
    calc ∫⁻ x in Set.Icc 0 ℓ, ‖R₀ (x, t)‖ₑ
        = ∫⁻ x in Set.Icc 0 ℓ, ‖(volterraTriangle ℓ).indicator R (x, t)‖ₑ :=
          lintegral_congr_ae (htx'.mono fun x hx ↦ by dsimp only; rw [hx])
      _ = ∫⁻ x in Set.Icc t ℓ, ‖R (x, t)‖ₑ := by
          rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ Set.Icc t ℓ
          · have hmem : (x, t) ∈ volterraTriangle ℓ := mem_volterraTriangle.mpr ⟨ht.1, hx.1, hx.2⟩
            simp [hx, hmem, Set.Icc_subset_Icc_left ht.1 hx]
          · have hnot : (x, t) ∉ volterraTriangle ℓ := fun h ↦ by
              have h' := mem_volterraTriangle.mp h; exact hx ⟨h'.2.1, h'.2.2⟩
            simp [hx, hnot]
  let E : Set ℝ := {t ∈ Set.Icc 0 ℓ |
    ENNReal.ofReal (M - δ) < ∫⁻ x in Set.Icc 0 ℓ, ‖R₀ (x, t)‖ₑ ∧
    ∫⁻ x in Set.Icc 0 ℓ, ‖R₀ (x, t)‖ₑ < ⊤}
  have hE_ne : μ E ≠ 0 := by
    intro hE0
    have hae_le : ∀ᵐ t ∂μ, ∫⁻ x in Set.Icc t ℓ, ‖R (x, t)‖ₑ ≤ ENNReal.ofReal (M - δ) := by
      have hEc : ∀ᵐ t ∂μ, t ∉ E := ae_iff.mpr (by simpa using hE0)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hR₀_slice_eq,
        ae_lintegral_le_volterraX1ENorm ℓ R, hEc] with t ht heq hle hnot
      by_contra hgt
      refine hnot ⟨ht, ?_, ?_⟩
      · rw [heq]; exact not_le.mp hgt
      · rw [heq]; exact lt_of_le_of_lt hle hR₁'.2
    have hsup : volterraX1ENorm ℓ R ≤ ENNReal.ofReal (M - δ) := by
      rw [volterraX1ENorm_def]; exact essSup_le_of_ae_le _ hae_le
    have hMle : M ≤ (ENNReal.ofReal (M - δ)).toReal := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup
      rwa [← volterraX1Norm_def, ← hM_def] at this
    rw [ENNReal.toReal_ofReal'] at hMle
    rcases max_cases (M - δ) 0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  let ι := Σ N : ℕ, Fin N → ℚ × ℚ
  let Eg : ι → Set ℝ := fun p ↦ {t ∈ E |
    ∫⁻ x in Set.Icc 0 ℓ, ‖R₀ (x, t) - ratStepFun ℓ p.1 p.2 x‖ₑ < ENNReal.ofReal δ}
  have hcov : E ⊆ ⋃ p : ι, Eg p := fun t ht ↦ by
    have hmeas_t : Measurable (fun x ↦ R₀ (x, t)) :=
      hR₀_meas.comp (measurable_id.prodMk measurable_const)
    obtain ⟨N, c, happrox⟩ := exists_ratStepFun_approx hℓ ⟨hmeas_t.aestronglyMeasurable, ht.2.2⟩ hδ
    exact Set.mem_iUnion.mpr ⟨⟨N, c⟩, ht, happrox⟩
  obtain ⟨p, hEp⟩ : ∃ p : ι, μ (Eg p) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hE_ne (measure_mono_null hcov (measure_iUnion_null hall))
  let g : ℝ → ℂ := ratStepFun ℓ p.1 p.2
  have hg_meas : Measurable g := measurable_ratStepFun ℓ p.1 p.2
  have hEg_meas : MeasurableSet (Eg p) := by
    have hm1 : Measurable (fun t ↦ ∫⁻ x in Set.Icc 0 ℓ, ‖R₀ (x, t)‖ₑ) :=
      (hR₀_meas.eNorm).lintegral_prod_left'
    have hm2 : Measurable (fun t ↦ ∫⁻ x in Set.Icc 0 ℓ, ‖R₀ (x, t) - g x‖ₑ) :=
      ((hR₀_meas.sub (hg_meas.comp measurable_fst)).eNorm).lintegral_prod_left'
    have hE_meas : MeasurableSet E :=
      measurableSet_Icc.inter
        ((measurableSet_lt measurable_const hm1).inter (measurableSet_lt hm1 measurable_const))
    exact hE_meas.inter (measurableSet_lt hm2 measurable_const)
  have hEg_sub : Eg p ⊆ Set.Icc 0 ℓ := fun _ ht ↦ ht.1.1
  have hvol_pos : 0 < volume (Eg p) := by
    rw [pos_iff_ne_zero]
    intro h0; apply hEp
    rw [Measure.restrict_apply hEg_meas, Set.inter_eq_left.mpr hEg_sub]; exact h0
  have hvol_lt_top : volume (Eg p) < ⊤ :=
    lt_of_le_of_lt (measure_mono hEg_sub) measure_Icc_lt_top
  set c : ℝ := (volume (Eg p)).toReal with hc_def
  have hc_pos : 0 < c := ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne
  let f : ℝ → ℂ := fun t ↦ (c⁻¹ : ℂ) * (Eg p).indicator 1 t
  have hf_meas : Measurable f :=
    measurable_const.mul (measurable_const.indicator hEg_meas)
  have hf_lintegral : ∫⁻ t in Set.Icc 0 ℓ, ‖f t‖ₑ = 1 := by
    have h1 : ∀ t, ‖f t‖ₑ = (Eg p).indicator (fun _ ↦ ENNReal.ofReal c⁻¹) t := fun t ↦ by
      by_cases ht : t ∈ Eg p
      · simp only [f, Set.indicator_of_mem ht, Pi.one_apply, mul_one, ← ofReal_norm,
          norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      · simp [f, ht]
    simp_rw [h1]
    rw [lintegral_indicator hEg_meas, Measure.restrict_restrict hEg_meas,
      Set.inter_eq_left.mpr hEg_sub, setLIntegral_const,
      ← ENNReal.ofReal_toReal hvol_lt_top.ne, ← hc_def,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one]
  have hf_mem : MemLp f 1 μ := by
    rw [memLp_one_iff_integrable]
    exact ⟨hf_meas.aestronglyMeasurable,
      by change ∫⁻ t in Set.Icc 0 ℓ, ‖f t‖ₑ < ⊤; rw [hf_lintegral]; simp⟩
  let F : Lp ℂ 1 μ := hf_mem.toLp f
  have hF_norm : ‖F‖ = 1 := by
    rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm hf_meas.aestronglyMeasurable, hf_lintegral,
      ENNReal.toReal_one]
  set T := volterraKernelOp ℓ 1 R hR₁ hRinf
  have hTF_eq : (T F : ℝ → ℂ) =ᵐ[μ] volterraKernelOpFun R₀ f :=
    (coeFn_volterraKernelOp hR₁ hRinf F).trans
      ((volterraKernelOpFun_congr_ae_fun (MemLp.coeFn_toLp hf_mem)).trans
        (volterraKernelOpFun_congr_ae_kernel hR₀_ae_tri.symm))
  have hTF_diff : ∫⁻ x in Set.Icc 0 ℓ, ‖volterraKernelOpFun R₀ f x - g x‖ₑ ≤ ENNReal.ofReal δ := by
    have hpt : ∀ x ∈ Set.Icc 0 ℓ,
        ‖volterraKernelOpFun R₀ f x - g x‖ₑ ≤
          ENNReal.ofReal c⁻¹ * ∫⁻ t in Eg p, ‖R₀ (x, t) - g x‖ₑ := fun x hx ↦ by
      have hT_eq : volterraKernelOpFun R₀ f x = (c⁻¹ : ℂ) * ∫ t in Eg p, R₀ (x, t) := by
        rw [volterraKernelOpFun_apply, ← integral_indicator measurableSet_Icc]
        have h1 : ∀ t, (Set.Icc 0 x).indicator (fun t ↦ R₀ (x, t) * f t) t =
            (c⁻¹ : ℂ) * (Eg p).indicator (fun t ↦ R₀ (x, t)) t := fun t ↦ by
          by_cases ht : t ∈ Eg p
          · by_cases htx : t ∈ Set.Icc 0 x
            · simp [f, ht, htx, mul_comm]
            · have hnot : (x, t) ∉ volterraTriangle ℓ := fun h ↦ by
                have h' := mem_volterraTriangle.mp h; exact htx ⟨h'.1, h'.2.1⟩
              simp [f, ht, htx, R₀, hnot]
          · by_cases htx : t ∈ Set.Icc 0 x <;> simp [f, ht, htx]
        simp_rw [h1]
        rw [integral_const_mul, integral_indicator hEg_meas]
      have hg_eq : g x = (c⁻¹ : ℂ) * ∫ _ in Eg p, g x := by
        rw [setIntegral_const, Complex.real_smul, Measure.real_def, ← hc_def]
        have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
        field_simp
      conv_lhs => rw [hT_eq, hg_eq, ← mul_sub]
      by_cases hint : IntegrableOn (fun t ↦ R₀ (x, t)) (Eg p)
      · rw [← integral_sub hint (integrableOn_const (hs := hvol_lt_top.ne)), eNorm_mul,
          ← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
        exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
      · have hnotint : ¬IntegrableOn (fun t ↦ R₀ (x, t) - g x) (Eg p) := fun hsub ↦
          hint (by
            have hadd := hsub.add (integrableOn_const (hs := hvol_lt_top.ne) (C := g x))
            exact hadd.congr_fun (fun t _ ↦ by simp) hEg_meas)
        have hinf : ∫⁻ t in Eg p, ‖R₀ (x, t) - g x‖ₑ = ⊤ := by
          by_contra hne
          exact hnotint ⟨(hR₀_meas.comp (measurable_const.prodMk measurable_id) |>.sub
            measurable_const).aestronglyMeasurable, lt_top_iff_ne_top.mpr hne⟩
        rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc_pos)).ne']
        exact le_top
    calc ∫⁻ x in Set.Icc 0 ℓ, ‖volterraKernelOpFun R₀ f x - g x‖ₑ
        ≤ ∫⁻ x in Set.Icc 0 ℓ, ENNReal.ofReal c⁻¹ * ∫⁻ t in Eg p, ‖R₀ (x, t) - g x‖ₑ :=
          lintegral_mono_ae
            ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hpt))
      _ = ENNReal.ofReal c⁻¹ * ∫⁻ x in Set.Icc 0 ℓ, ∫⁻ t in Eg p, ‖R₀ (x, t) - g x‖ₑ :=
          lintegral_const_mul _
            (((hR₀_meas.sub (hg_meas.comp measurable_fst)).eNorm).lintegral_prod_right')
      _ = ENNReal.ofReal c⁻¹ * ∫⁻ t in Eg p, ∫⁻ x in Set.Icc 0 ℓ, ‖R₀ (x, t) - g x‖ₑ := by
          congr 1
          exact lintegral_lintegral_swap
            ((hR₀_meas.sub (hg_meas.comp measurable_fst)).eNorm).aemeasurable
      _ ≤ ENNReal.ofReal c⁻¹ * ∫⁻ _ in Eg p, ENNReal.ofReal δ :=
          mul_le_mul_right
            (lintegral_mono_ae ((ae_restrict_iff' hEg_meas).mpr
              (Filter.Eventually.of_forall fun t ht ↦ ht.2.le))) _
      _ = ENNReal.ofReal δ := by
          rw [setLIntegral_const, ← ENNReal.ofReal_toReal hvol_lt_top.ne, ← hc_def,
            ← mul_assoc, mul_comm (ENNReal.ofReal c⁻¹), mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc_pos.ne',
            ENNReal.ofReal_one, mul_one]
  obtain ⟨t₀, ht₀⟩ : (Eg p).Nonempty := nonempty_of_measure_ne_zero hvol_pos.ne'
  have hchain : ENNReal.ofReal (M - δ) ≤ ENNReal.ofReal ‖T F‖ + ENNReal.ofReal (2 * δ) := by
    have hTF_enorm : ∫⁻ x in Set.Icc 0 ℓ, ‖volterraKernelOpFun R₀ f x‖ₑ = ENNReal.ofReal ‖T F‖ := by
      have h1 : ∫⁻ x in Set.Icc 0 ℓ, ‖(T F : ℝ → ℂ) x‖ₑ = ENNReal.ofReal ‖T F‖ := by
        have hlt := Lp.eLpNorm_lt_top (T F)
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (T F))] at hlt
        rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (T F)),
          ENNReal.ofReal_toReal hlt.ne]
      rw [← h1]
      exact lintegral_congr_ae (hTF_eq.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    calc ENNReal.ofReal (M - δ)
        ≤ ∫⁻ x in Set.Icc 0 ℓ, ‖R₀ (x, t₀)‖ₑ := ht₀.1.2.1.le
      _ ≤ ∫⁻ x in Set.Icc 0 ℓ, (‖g x‖ₑ + ‖R₀ (x, t₀) - g x‖ₑ) :=
          lintegral_mono fun x ↦ by
            have := eNorm_add_le (g x) (R₀ (x, t₀) - g x); rwa [add_sub_cancel] at this
      _ = (∫⁻ x in Set.Icc 0 ℓ, ‖g x‖ₑ) + ∫⁻ x in Set.Icc 0 ℓ, ‖R₀ (x, t₀) - g x‖ₑ :=
          lintegral_add_left hg_meas.eNorm _
      _ ≤ (∫⁻ x in Set.Icc 0 ℓ, (‖volterraKernelOpFun R₀ f x‖ₑ +
            ‖volterraKernelOpFun R₀ f x - g x‖ₑ)) + ENNReal.ofReal δ :=
          add_le_add (lintegral_mono fun x ↦ by
            have := eNorm_add_le (volterraKernelOpFun R₀ f x) (g x - volterraKernelOpFun R₀ f x)
            rw [add_sub_cancel, eNorm_sub_rev] at this; exact this) ht₀.2.le
      _ = (∫⁻ x in Set.Icc 0 ℓ, ‖volterraKernelOpFun R₀ f x‖ₑ) +
            (∫⁻ x in Set.Icc 0 ℓ, ‖volterraKernelOpFun R₀ f x - g x‖ₑ) + ENNReal.ofReal δ := by
          congr 1
          exact lintegral_add_left'
            (aestronglyMeasurable_volterraKernelOpFun hR₀_meas.aestronglyMeasurable
              hf_meas.aestronglyMeasurable).eNorm _
      _ ≤ ENNReal.ofReal ‖T F‖ + ENNReal.ofReal δ + ENNReal.ofReal δ := by
          rw [hTF_enorm]; gcongr
      _ = ENNReal.ofReal ‖T F‖ + ENNReal.ofReal (2 * δ) := by
          rw [add_assoc, ← ENNReal.ofReal_add hδ.le hδ.le]; congr 2; ring
  rw [← ENNReal.ofReal_add (norm_nonneg _) (by positivity)] at hchain
  have hreal : M - δ ≤ ‖T F‖ + 2 * δ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  have hleT : ‖T F‖ ≤ ‖T‖ := by
    calc ‖T F‖ ≤ ‖T‖ * ‖F‖ := T.le_opNorm F
      _ = ‖T‖ := by rw [hF_norm, mul_one]
  linarith


end

end MeasureTheory
