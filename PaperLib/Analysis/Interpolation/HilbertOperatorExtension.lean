/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.Hadamard
import TauCeti.Analysis.InnerProductSpace.ExtremalRpow
import TauCeti.Analysis.Normed.Module.RCLike.Rpow
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic

/-!
# Hilbert-Space-Valued Riesz–Thorin Operator Interpolation and Extensions

This module develops the **Hilbert-space-valued Riesz–Thorin complex interpolation theorem** for
`ℂ`-linear operators from vector-valued simple functions into inner-product-space-valued measurable
functions, together with vector-valued simple-function `L^q`-norming, `MemLp` /
`ContinuousLinearMap` approximation and extension corollaries, and concrete `[Nontrivial]` positive
sharpness and negative counterexample witnesses.

## Main declarations

- `MeasureTheory.vecPowSign`, `MeasureTheory.vecPowSign_zero_right`,
  `MeasureTheory.vecPowSign_of_ne_zero`, `MeasureTheory.vecPowSign_one`,
  `MeasureTheory.norm_vecPowSign_of_ne_zero`, `MeasureTheory.norm_vecPowSign_le`,
  `MeasureTheory.inner_vecPowSign_conj`: analytic radial deformation `vecPowSign` on complex
  normed and inner product spaces.
- Inner-product simple-function `L^q`-norming for `q ≠ ∞` without `[SigmaFinite μ]`:
`MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top_hilbert_operator_exte`.
- `MeasureTheory.AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_inner_le`:
  inner-product simple-function `L^∞`-norming on a `σ`-finite measure space.
- `MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_inner_le`: combined inner-product
  simple-function `L^q`-norming for all `1 ≤ q ≤ ∞` on a `σ`-finite measure space.
- `MeasureTheory.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_inner_of_ne_top`: Hilbert-space-valued
  Riesz–Thorin interpolation for `q ≠ ∞` on an arbitrary target measure space.
- `MeasureTheory.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_inner`: Hilbert-space-valued Riesz–Thorin
  interpolation for all `1 ≤ q ≤ ∞` on a `σ`-finite target measure space.
- `ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm_inner_of_ne_top`,
  `ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm_inner`,
  `MeasureTheory.exists_lpExtend_rpow_mul_rpow_inner`,
  `MeasureTheory.exists_lpExtend_rpow_mul_rpow_inner_of_ne_top`: `MemLp` /
  `SimpleFunc`-approximation and continuous `Lᵖ → L^q` extension corollaries.
- `MeasureTheory.exists_hilbertRieszThorin_sharp_euclideanFin2`,
  `MeasureTheory.exists_realLinear_rieszThorin_const_one_fails`,
  `MeasureTheory.exists_mismatched_exponent_hilbertRieszThorin_fails`,
  `MeasureTheory.exists_nonSigmaFinite_inner_top_duality_fails`: concrete `[Nontrivial]` sharpness
  and counterexample witnesses.
-/

public section

open MeasureTheory Filter Complex
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

/-! ### 1. Inner-Product Simple-Function Norming -/

namespace MeasureTheory

open TauCeti

variable {α 𝕜 H : Type*} {mα : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private theorem integrable_inner_of_memLp {q q' : ℝ≥0∞} [q.HolderConjugate q']
    {h g : α → H} (hh : MemLp h q μ) (hg : MemLp g q' μ) :
    Integrable (fun x ↦ ⟪h x, g x⟫_𝕜) μ :=
  memLp_one_iff_integrable.1 <| MemLp.of_bilin (fun a b ↦ ⟪a, b⟫_𝕜) 1 hh hg continuous_inner
    (ae_of_all _ fun x ↦ by simpa using nnNorm_inner_le_nnNorm (h x) (g x))

/-- **Inner-product norming by simple functions, `q < ∞`.** Let `q < ∞` and `q'` be Hölder
conjugate. If `h ∈ L^q(μ; H)` satisfies `‖∫ ⟪h, g⟫‖ₑ ≤ C * ‖g‖_{q'}` for every simple function
`g : SimpleFunc α H` in `L^{q'}(μ; H)`, then `‖h‖_q ≤ C` (with no `σ`-finiteness assumption on
`μ`). -/
theorem MemLp.eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top_hilbert_operator_exte
    {q q' : ℝ≥0∞} [hqq : q.HolderConjugate q'] {h : α → H} (hh : MemLp h q μ) (hq : q ≠ ∞)
    {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α H, MemLp g q' μ → ‖∫ x, ⟪h x, g x⟫_𝕜 ∂μ‖ₑ ≤ C * eLpNorm g q' μ) :
    eLpNorm h q μ ≤ C := by
  have hq1 : 1 ≤ q := hqq.one_le
  have hq0 : q ≠ 0 := hqq.ne_zero
  set r := q.toReal
  have hr1 : 1 ≤ r := by simpa using ENNReal.toReal_mono hq hq1
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (ε : ℝ≥0∞) / 2 ≠ 0 := by simp [hε.ne']
  obtain ⟨φ, hφ, hφmem⟩ := hh.exists_simpleFunc_eLpNorm_sub_lt hq hε2
  set g : SimpleFunc α H := φ.map fun v ↦ ((‖v‖ ^ (r - 2) : ℝ) : 𝕜) • v with hg_def
  have hg_norm : ∀ x, ‖g x‖ ≤ ‖φ x‖ ^ (r - 1) := fun x ↦ by
    simpa [hg_def] using norm_ofReal_rpow_sub_two_smul_le (𝕜 := 𝕜) r (φ x)
  have hφg : ∀ x, ⟪φ x, g x⟫_𝕜 = ((‖φ x‖ ^ r : ℝ) : 𝕜) := fun x ↦ by
    simp [hg_def, inner_ofReal_rpow_sub_two_smul (𝕜 := 𝕜) (by linarith : r ≠ 0) (φ x)]
  set X := eLpNorm φ q μ
  have hX : X ≠ ∞ := hφmem.eLpNorm_lt_top.ne
  have hgX : eLpNorm g q' μ ≤ X ^ (r - 1) :=
    eLpNorm_le_eLpNorm_rpow_toReal_sub_one hq g.aestronglyMeasurable (ae_of_all _ hg_norm)
  have hgmem : MemLp g q' μ :=
    memLp_iff.2 (hgX.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith) hX))
  have hXr : X ^ r ≤ ‖∫ x, ⟪φ x, g x⟫_𝕜 ∂μ‖ₑ := by
    simp_rw [hφg]; exact (hφmem.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := 𝕜) hq0 hq).le
  have hsplit : ‖∫ x, ⟪φ x, g x⟫_𝕜 ∂μ‖ₑ ≤ (C + ε / 2) * X ^ (r - 1) := by
    have heq : ∫ x, ⟪φ x, g x⟫_𝕜 ∂μ = ∫ x, ⟪h x, g x⟫_𝕜 ∂μ - ∫ x, ⟪h x - φ x, g x⟫_𝕜 ∂μ := by
      rw [← integral_sub (integrable_inner_of_memLp hh hgmem)
        (integrable_inner_of_memLp (hh.sub hφmem) hgmem)]
      congr 1 with x; simp [inner_sub_left]
    calc ‖∫ x, ⟪φ x, g x⟫_𝕜 ∂μ‖ₑ
        ≤ ‖∫ x, ⟪h x, g x⟫_𝕜 ∂μ‖ₑ + ‖∫ x, ⟪h x - φ x, g x⟫_𝕜 ∂μ‖ₑ := by
          rw [heq]; exact eNorm_sub_le
      _ ≤ C * eLpNorm g q' μ + eLpNorm (h - ⇑φ) q μ * eLpNorm g q' μ := by
          gcongr; exacts [hC g hgmem, enorm_integral_inner_le]
      _ ≤ (C + ε / 2) * X ^ (r - 1) := by rw [← add_mul]; gcongr
  have hXle : X ≤ C + ε / 2 := ENNReal.le_of_rpow_le_mul_rpow_sub_one hX (hXr.trans hsplit)
  calc eLpNorm h q μ = eLpNorm ((h - ⇑φ) + ⇑φ) q μ := by simp
    _ ≤ eLpNorm (h - ⇑φ) q μ + X := eLpNorm_add_le hq1
    _ ≤ ε / 2 + (C + ε / 2) := by gcongr
    _ = C + ε := by rw [add_comm, add_assoc, ENNReal.add_halves]

/-- **Inner-product norming by simple functions, `q = ∞`.** On a `σ`-finite measure space, let
`h : α → H` be almost everywhere strongly measurable. If `h` satisfies
`‖∫ ⟪h, g⟫‖ₑ ≤ C * ‖g‖₁` for every simple function `g : SimpleFunc α H` in `L¹(μ; H)`, then
`‖h‖_∞ ≤ C`. -/
theorem AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_inner_le [SigmaFinite μ]
    {h : α → H} (hmeas : AEStronglyMeasurable h μ) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α H, MemLp g 1 μ → ‖∫ x, ⟪h x, g x⟫_𝕜 ∂μ‖ₑ ≤ C * eLpNorm g 1 μ) :
    eLpNorm h ∞ μ ≤ C := by
  by_contra! hlt
  obtain ⟨t, hCt, htN⟩ := exists_between hlt
  set h' := hmeas.mk h
  have hhh' : h =ᵐ[μ] h' := hmeas.ae_eq_mk
  have hen : Measurable fun x ↦ ‖h' x‖ₑ := hmeas.stronglyMeasurable_mk.eNorm
  have hpos : 0 < μ {x | t < ‖h' x‖ₑ} := by
    refine pos_iff_ne_zero.2 fun hnull ↦ htN.not_ge ?_
    rw [eLpNorm_exponent_top hmeas]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hhh', measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hx'
    rw [hx]; simpa using hx'
  have hcover : {x | t < ‖h' x‖ₑ} ⊆ ⋃ N : ℕ, {x | t < ‖h' x‖ₑ} ∩ {x | ‖h' x‖ₑ ≤ N} :=
    fun x hx ↦ let ⟨N, hN⟩ := ENNReal.exists_nat_gt (eNorm_ne_top (x := h' x))
      Set.mem_iUnion.2 ⟨N, hx, hN.le⟩
  obtain ⟨N, hNpos⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (hpos.trans_le (measure_mono hcover)).ne'
  obtain ⟨F, hFm, hFE, hFpos, hFtop⟩ := Measure.exists_subset_measure_lt_top
    ((measurableSet_lt measurable_const hen).inter (measurableSet_le hen measurable_const)) hNpos
  have hk : MemLp (F.indicator h) 1 μ := by
    rw [memLp_indicator_iff_restrict hFm.nullMeasurableSet, memLp_one_iff_integrable]
    refine Measure.integrableOn_of_bounded (M := N) hFtop.ne hmeas ?_
    filter_upwards [ae_restrict_of_ae hhh', ae_restrict_mem hFm] with x hx hxF
    rw [hx]; simpa [← ofReal_norm] using (hFE hxF).2
  have hkC : eLpNorm (F.indicator h) 1 μ ≤ C * μ F := by
    refine hk.eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top_hilbert_operator_exte (𝕜 :=
      𝕜) (q' := ∞)
      ENNReal.one_ne_top fun g _ ↦ ?_
    have hgF : eLpNorm (g.restrict F) 1 μ ≤ μ F * eLpNorm g ∞ μ := by
      rw [SimpleFunc.coe_restrict _ hFm,
        eLpNorm_indicator_eq_eLpNorm_restrict hFm.nullMeasurableSet]
      calc eLpNorm g 1 (μ.restrict F)
          ≤ eLpNorm g ∞ (μ.restrict F) * μ.restrict F Set.univ ^ (1 / (1 : ℝ≥0∞).toReal -
              1 / (∞ : ℝ≥0∞).toReal) :=
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top g.aestronglyMeasurable
        _ ≤ eLpNorm g ∞ μ * μ F := by
            simp only [ENNReal.toReal_one, ENNReal.toReal_top, div_zero, sub_zero, div_one,
              ENNReal.rpow_one, Measure.restrict_apply_univ]
            gcongr; exact Measure.restrict_le_self
        _ = μ F * eLpNorm g ∞ μ := mul_comm _ _
    have hgmem : MemLp (g.restrict F) 1 μ :=
      memLp_iff.2 (hgF.trans_lt (ENNReal.mul_lt_top hFtop (g.memLp_top μ).eLpNorm_lt_top))
    calc ‖∫ x, ⟪F.indicator h x, g x⟫_𝕜 ∂μ‖ₑ = ‖∫ x, ⟪h x, g.restrict F x⟫_𝕜 ∂μ‖ₑ := by
          congr 2 with x; rw [SimpleFunc.restrict_apply _ hFm]
          by_cases hx : x ∈ F <;> simp [hx]
      _ ≤ C * eLpNorm (g.restrict F) 1 μ := hC _ hgmem
      _ ≤ C * (μ F * eLpNorm g ∞ μ) := by gcongr
      _ = C * μ F * eLpNorm g ∞ μ := (mul_assoc _ _ _).symm
  have hlow : t * μ F ≤ eLpNorm (F.indicator h) 1 μ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hFm.nullMeasurableSet,
      eLpNorm_one_eq_lintegral_eNorm hmeas.restrict, ← setLIntegral_const]
    refine setLIntegral_mono_ae hmeas.eNorm.restrict ?_
    filter_upwards [hhh'] with x hx hxF
    rw [hx]; exact (hFE hxF).1.le
  exact ((ENNReal.mul_le_mul_iff_left hFpos.ne' hFtop.ne).1 (hlow.trans hkC)).not_gt hCt

/-- **Inner-product norming by simple functions.** On a `σ`-finite measure space, let `q` and `q'`
be Hölder conjugate. If `h ∈ L^q(μ; H)` satisfies `‖∫ ⟪h, g⟫‖ₑ ≤ C * ‖g‖_{q'}` for every simple
function `g : SimpleFunc α H` in `L^{q'}(μ; H)`, then `‖h‖_q ≤ C`. -/
theorem MemLp.eLpNorm_le_of_forall_enorm_integral_inner_le [SigmaFinite μ] {q q' : ℝ≥0∞}
    [q.HolderConjugate q'] {h : α → H} (hh : MemLp h q μ) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α H, MemLp g q' μ → ‖∫ x, ⟪h x, g x⟫_𝕜 ∂μ‖ₑ ≤ C * eLpNorm g q' μ) :
    eLpNorm h q μ ≤ C := by
  rcases eq_or_ne q ∞ with rfl | hq
  · obtain rfl : q' = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q').1 rfl
    exact hh.aestronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_inner_le (𝕜 := 𝕜) hC
  · exact hh.eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top_hilbert_operator_exte (𝕜 :=
    𝕜) hq hC

end MeasureTheory

/-! ### 2. Analytic Radial Deformation and Vector-Valued Riesz–Thorin Interpolation -/

namespace MeasureTheory

open TauCeti

section VecPowSign

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Analytic radial power deformation `vecPowSign w v = exp ((w - 1) * log ‖v‖) • v`, with
`vecPowSign w 0 = 0`. For `v ≠ 0` it preserves the unit direction `v / ‖v‖` while raising the norm
to `‖v‖ ^ w.re`. -/
noncomputable def vecPowSign (w : ℂ) (v : H) : H := by
  classical
  exact if v = 0 then 0 else Complex.exp ((w - 1) * (Real.log ‖v‖ : ℂ)) • v

@[simp]
theorem vecPowSign_zero_right (w : ℂ) : vecPowSign w (0 : H) = 0 := by
  classical
  exact ite_eq_left rfl

/-- Evaluation of `vecPowSign w v` at a nonzero vector `v`. -/
theorem vecPowSign_of_ne_zero (w : ℂ) {v : H} (hv : v ≠ 0) :
    vecPowSign w v = Complex.exp ((w - 1) * (Real.log ‖v‖ : ℂ)) • v := by
  classical
  exact ite_eq_right fun h ↦ absurd h hv

@[simp]
theorem vecPowSign_one (v : H) : vecPowSign 1 v = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact vecPowSign_zero_right 1
  · rw [vecPowSign_of_ne_zero 1 hv, sub_self, zero_mul, Complex.exp_zero, one_smul]

/-- The norm of `vecPowSign w v` equals `‖v‖ ^ w.re` for every nonzero `v`. -/
theorem norm_vecPowSign_of_ne_zero (w : ℂ) {v : H} (hv : v ≠ 0) :
    ‖vecPowSign w v‖ = ‖v‖ ^ w.re := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [vecPowSign_of_ne_zero w hv, norm_smul, Complex.norm_exp]
  have hre : ((w - 1) * (Real.log ‖v‖ : ℂ)).re = (w.re - 1) * Real.log ‖v‖ := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hre, Real.rpow_def_of_pos hpos]
  calc Real.exp ((w.re - 1) * Real.log ‖v‖) * ‖v‖
      = Real.exp ((w.re - 1) * Real.log ‖v‖) * Real.exp (Real.log ‖v‖) := by rw [Real.exp_log hpos]
    _ = Real.exp (Real.log ‖v‖ * w.re) := by rw [← Real.exp_add]; congr 1; ring

/-- The norm of `vecPowSign w v` is at most `‖v‖ ^ w.re` for all `v : H` and `w : ℂ`. -/
theorem norm_vecPowSign_le (w : ℂ) (v : H) : ‖vecPowSign w v‖ ≤ ‖v‖ ^ w.re := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [Real.rpow_nonneg]
  · exact (norm_vecPowSign_of_ne_zero w hv).le

/-- Pairing `vecPowSign (starRingEnd ℂ w) d` on the left of a complex inner product yields the
holomorphic scalar factor `exp ((w - 1) * log ‖d‖)` times `⟪d, y⟫_ℂ`. -/
theorem inner_vecPowSign_conj {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (w : ℂ) (d y : H₂) :
    ⟪vecPowSign (starRingEnd ℂ w) d, y⟫_ℂ =
      Complex.exp ((w - 1) * (Real.log ‖d‖ : ℂ)) * ⟪d, y⟫_ℂ := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [vecPowSign_of_ne_zero _ hd, inner_smul_left]; congr 1; rw [← Complex.exp_conj]; simp

end VecPowSign

namespace HilbertOperatorExtension

variable {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {μ : Measure α} {ν : Measure β} {ρ : Measure γ}

private noncomputable def vecPowCoeff {H : Type*} [NormedAddCommGroup H] (w : ℂ) (c : H) : ℂ := by
  classical
  exact if c = 0 then 0 else Complex.exp ((w - 1) * (Real.log ‖c‖ : ℂ))

private theorem vecPowCoeff_zero {H : Type*} [NormedAddCommGroup H] (w : ℂ) :
    vecPowCoeff w (0 : H) = 0 := by
  classical
  exact ite_eq_left rfl

private theorem vecPowCoeff_of_ne_zero {H : Type*} [NormedAddCommGroup H] (w : ℂ) {c : H}
    (hc : c ≠ 0) : vecPowCoeff w c = Complex.exp ((w - 1) * (Real.log ‖c‖ : ℂ)) := by
  classical
  exact ite_eq_right fun h ↦ absurd h hc

private theorem vecPowCoeff_conj {H : Type*} [NormedAddCommGroup H] (w : ℂ) (c : H) :
    vecPowCoeff (starRingEnd ℂ w) c = starRingEnd ℂ (vecPowCoeff w c) := by
  by_cases hc : c = 0
  · subst hc; simp [vecPowCoeff_zero]
  · rw [vecPowCoeff_of_ne_zero _ hc, vecPowCoeff_of_ne_zero _ hc, ← Complex.exp_conj]; simp

private theorem vecPowCoeff_smul_eq_vecPowSign {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (w : ℂ) (c : H) : vecPowCoeff w c • c = vecPowSign w c := by
  by_cases hc : c = 0
  · subst hc; simp [vecPowCoeff_zero]
  · rw [vecPowCoeff_of_ne_zero w hc, vecPowSign_of_ne_zero w hc]

private noncomputable def slope (a₀ a₁ θ : ℝ) : ℝ :=
  (a₁ - a₀) / ((1 - θ) * a₀ + θ * a₁)

private noncomputable def expo (a₀ a₁ θ : ℝ) (z : ℂ) : ℂ :=
  1 + (z - θ) * (slope a₀ a₁ θ : ℂ)

private theorem re_expo (a₀ a₁ θ : ℝ) (z : ℂ) :
    (expo a₀ a₁ θ z).re = 1 + (z.re - θ) * slope a₀ a₁ θ := by simp [expo]

private theorem expo_self (a₀ a₁ θ : ℝ) : expo a₀ a₁ θ θ = 1 := by simp [expo]

private theorem re_expo_mul {a₀ a₁ θ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (z : ℂ) :
    (expo a₀ a₁ θ z).re * ((1 - θ) * a₀ + θ * a₁) = (1 - z.re) * a₀ + z.re * a₁ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  rw [re_expo, slope]
  rcases eq_or_ne ((1 - θ) * a₀ + θ * a₁) 0 with ha | ha
  · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 := by
      constructor <;> nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁]
    simp
  · rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ ha]; ring

private theorem re_expo_nonneg {a₀ a₁ θ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (expo a₀ a₁ θ z).re := by
  have h := re_expo_mul ha₀ ha₁ hθ z
  obtain ⟨hθ0, hθ1⟩ := hθ
  have ha : 0 ≤ (1 - θ) * a₀ + θ * a₁ := by have := sub_pos.2 hθ1; positivity
  rcases ha.eq_or_lt with ha | ha
  · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 := by
      constructor <;> nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁]
    simp [re_expo, slope]
  · have : 0 ≤ (1 - z.re) * a₀ + z.re * a₁ := by
      have := hz.1; have := sub_nonneg.2 hz.2; positivity
    nlinarith

private theorem norm_vecPowCoeff_expo_le {H : Type*} [NormedAddCommGroup H]
    {a₀ a₁ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) (c : H) :
    ‖vecPowCoeff (expo a₀ a₁ θ z) c‖ ≤ Real.exp (|slope a₀ a₁ θ| * |Real.log ‖c‖|) := by
  by_cases hc : c = 0
  · subst hc; rw [vecPowCoeff_zero, norm_zero]; exact (Real.exp_pos _).le
  · rw [vecPowCoeff_of_ne_zero _ hc, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, re_expo, add_sub_cancel_left]
    refine Real.exp_le_exp.2 ?_
    have h1 : |z.re - θ| ≤ 1 := abs_le.2 ⟨by linarith [hz.1, hθ.2], by linarith [hz.2, hθ.1]⟩
    calc (z.re - θ) * slope a₀ a₁ θ * Real.log ‖c‖
        ≤ |z.re - θ| * |slope a₀ a₁ θ| * |Real.log ‖c‖| := by
          simpa [abs_mul] using le_abs_self ((z.re - θ) * slope a₀ a₁ θ * Real.log ‖c‖)
      _ ≤ 1 * |slope a₀ a₁ θ| * |Real.log ‖c‖| := by gcongr
      _ = |slope a₀ a₁ θ| * |Real.log ‖c‖| := by rw [one_mul]

private noncomputable def vecFiberInd {H : Type*} [AddCommMonoid H] (u : SimpleFunc γ H)
    (c : H) : SimpleFunc γ H :=
  (SimpleFunc.const γ c).restrict (u ⁻¹' {c})

private theorem vecFiberInd_apply {H : Type*} [AddCommMonoid H] (u : SimpleFunc γ H) (c : H)
    (x : γ) : vecFiberInd u c x = (u ⁻¹' {c}).indicator (fun _ ↦ c) x := by
  simp only [vecFiberInd, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c),
    SimpleFunc.coe_const]
  rfl

private theorem smul_vecFiberInd {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (u : SimpleFunc γ H) (a : ℂ) (c : H) :
    a • vecFiberInd u c = (SimpleFunc.const γ (a • c)).restrict (u ⁻¹' {c}) := by
  ext x
  simp only [FunLike.coe_smul, Pi.smul_apply, vecFiberInd_apply,
    SimpleFunc.restrict_apply _ (u.measurableSet_fiber c), SimpleFunc.coe_const]
  by_cases h : u x = c <;> simp [h]

private theorem map_vecPowSign_eq_sum {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (u : SimpleFunc γ H) (w : ℂ) :
    u.map (vecPowSign w) = ∑ c ∈ u.range, vecPowCoeff w c • vecFiberInd u c := by
  simp_rw [smul_vecFiberInd, vecPowCoeff_smul_eq_vecPowSign]
  exact u.map_eq_sum_restrict_const (vecPowSign w)

private theorem map_vecPowSign_one {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (u : SimpleFunc γ H) : u.map (vecPowSign 1) = u :=
  SimpleFunc.ext fun x ↦ vecPowSign_one (u x)

private theorem ofReal_re_expo_mul_inv {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (expo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z).re * s⁻¹ =
      ENNReal.ofReal (1 - z.re) * s₀⁻¹ + ENNReal.ofReal z.re * s₁⁻¹ := by
  have hz1 : 0 ≤ 1 - z.re := sub_nonneg.2 hz.2
  have hre := re_expo_mul (ENNReal.toReal_nonneg (a := s₀⁻¹)) (ENNReal.toReal_nonneg (a := s₁⁻¹))
    hθ z
  have hnn := re_expo_nonneg (ENNReal.toReal_nonneg (a := s₀⁻¹))
    (ENNReal.toReal_nonneg (a := s₁⁻¹)) hθ hz
  rw [inv_eq_ofReal_of_inv_eq hs₀ hs₁ (Set.Ioo_subset_Icc_self hθ) hs, ← ENNReal.ofReal_mul hnn,
    hre, ENNReal.ofReal_add (mul_nonneg hz1 ENNReal.toReal_nonneg)
      (mul_nonneg hz.1 ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hz1, ENNReal.ofReal_mul hz.1,
    ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hs₀),
    ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hs₁)]

private theorem eLpNorm_map_vecPowSign_le_one {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (u : SimpleFunc γ H) {s t : ℝ≥0∞} {w : ℂ}
    (hw : 0 ≤ w.re) (ht : t⁻¹ = ENNReal.ofReal w.re * s⁻¹) (hu : eLpNorm u s ρ ≤ 1) :
    eLpNorm (u.map (vecPowSign w)) t ρ ≤ 1 :=
  (eLpNorm_le_eLpNorm_rpow hw (u.map _).aestronglyMeasurable ht
    (ae_of_all _ fun x ↦ norm_vecPowSign_le w (u x))).trans (ENNReal.rpow_le_one hu hw)

private theorem memLp_vecFiberInd {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (u : SimpleFunc γ H) {t : ℝ≥0∞} {w : ℂ} {c : H} (hc : c ≠ 0)
    (hu : MemLp (u.map (vecPowSign w)) t ρ) : MemLp (vecFiberInd u c) t ρ := by
  have hne : vecPowSign w c ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_vecPowSign_of_ne_zero w hc]
    exact (Real.rpow_pos_of_pos (norm_pos_iff.2 hc) _).ne'
  refine hu.of_le_mul (vecFiberInd u c).aestronglyMeasurable
    (c := ‖c‖ * ‖vecPowSign w c‖⁻¹) (ae_of_all _ fun x ↦ ?_)
  rw [vecFiberInd_apply, SimpleFunc.map_apply]
  by_cases h : u x = c
  · rw [Set.indicator_of_mem h, h, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne), mul_one]
  · rw [Set.indicator_of_notMem h, norm_zero]; positivity

private theorem eLpNorm_map_vecPowSign_expo_le_one {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (u : SimpleFunc γ H) {s₀ s₁ s s' : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (hu : eLpNorm u s ρ ≤ 1) {z : ℂ} (hz : (z.re = 0 ∧ s' = s₀) ∨ (z.re = 1 ∧ s' = s₁))
    {w : ℂ} (hw : w.re = (expo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z).re) :
    eLpNorm (u.map (vecPowSign w)) s' ρ ≤ 1 := by
  rcases hz with ⟨hz0, rfl⟩ | ⟨hz1, rfl⟩
  · have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := by simp [hz0]
    refine eLpNorm_map_vecPowSign_le_one u (hw.symm ▸ re_expo_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg hθ hz') ?_ hu
    rw [hw, ofReal_re_expo_mul_inv hs₀ hs₁ hθ hs hz', hz0]; simp
  · have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := by simp [hz1]
    refine eLpNorm_map_vecPowSign_le_one u (hw.symm ▸ re_expo_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg hθ hz') ?_ hu
    rw [hw, ofReal_re_expo_mul_inv hs₀ hs₁ hθ hs hz', hz1]; simp

private theorem integral_inner_map_vecPowSign_eq_sum
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : SimpleFunc α H₁ →ₗ[ℂ] (β →ₘ[ν] H₂))
    (f : SimpleFunc α H₁) (g : SimpleFunc β H₂) (w w' : ℂ)
    (hint : ∀ c ∈ f.range, c ≠ 0 → ∀ d ∈ g.range, d ≠ 0 →
      Integrable (fun y ↦ ⟪vecFiberInd g d y, T (vecFiberInd f c) y⟫_ℂ) ν) :
    ∫ y, ⟪g.map (vecPowSign (starRingEnd ℂ w')) y, T (f.map (vecPowSign w)) y⟫_ℂ ∂ν =
      ∑ c ∈ f.range, ∑ d ∈ g.range,
        vecPowCoeff w c * vecPowCoeff w' d *
          ∫ y, ⟪vecFiberInd g d y, T (vecFiberInd f c) y⟫_ℂ ∂ν := by
  have hT : ⇑(T (f.map (vecPowSign w))) =ᵐ[ν]
      fun y ↦ ∑ c ∈ f.range, vecPowCoeff w c • T (vecFiberInd f c) y := by
    rw [map_vecPowSign_eq_sum, map_sum]; simp_rw [map_smul]
    filter_upwards [(AEEqFun.coeFn_finsetSum _ _).trans
      (eventuallyEq_sum fun c _ ↦ AEEqFun.coeFn_smul (vecPowCoeff w c) (T (vecFiberInd f c)))]
      with y hy
    rw [hy, Finset.sum_apply]; simp [Pi.smul_apply]
  have hg_sum : ∀ y, g.map (vecPowSign (starRingEnd ℂ w')) y =
      ∑ d ∈ g.range, starRingEnd ℂ (vecPowCoeff w' d) • vecFiberInd g d y := fun y ↦ by
    rw [map_vecPowSign_eq_sum]
    simp_rw [vecPowCoeff_conj]
    exact (congrFun (map_sum (⟨⟨DFunLike.coe, FunLike.coe_zero⟩, FunLike.coe_add⟩ :
      SimpleFunc β H₂ →+ β → H₂) _ g.range) y).trans (Finset.sum_apply y _ _)
  have hterm : ∀ c ∈ f.range, ∀ d ∈ g.range, Integrable (fun y ↦
      vecPowCoeff w c * vecPowCoeff w' d *
        ⟪vecFiberInd g d y, T (vecFiberInd f c) y⟫_ℂ) ν := by
    intro c hc d hd
    rcases eq_or_ne c 0 with rfl | hc0; · simp [vecPowCoeff_zero]
    rcases eq_or_ne d 0 with rfl | hd0; · simp [vecPowCoeff_zero]
    exact (hint c hc hc0 d hd hd0).const_mul _
  calc ∫ y, ⟪g.map (vecPowSign (starRingEnd ℂ w')) y, T (f.map (vecPowSign w)) y⟫_ℂ ∂ν
      = ∫ y, ∑ c ∈ f.range, ∑ d ∈ g.range,
          vecPowCoeff w c * vecPowCoeff w' d *
            ⟪vecFiberInd g d y, T (vecFiberInd f c) y⟫_ℂ ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hT] with y hy
        rw [hy, hg_sum y, sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_conj]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    _ = ∑ c ∈ f.range, ∑ d ∈ g.range,
          vecPowCoeff w c * vecPowCoeff w' d *
            ∫ y, ⟪vecFiberInd g d y, T (vecFiberInd f c) y⟫_ℂ ∂ν := by
        rw [integral_finsetSum _ fun c hc ↦ integrable_finsetSum _ fun d hd ↦ hterm c hc d hd]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [integral_finsetSum _ fun d hd ↦ hterm c hc d hd]
        exact Finset.sum_congr rfl fun d _ ↦ integral_const_mul _ _

private theorem norm_integral_inner_le_of_eLpNorm_le_one
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : SimpleFunc α H₁ →ₗ[ℂ] (β →ₘ[ν] H₂))
    {s t t' : ℝ≥0∞} [ht : t.HolderConjugate t'] {M : ℝ≥0}
    (hT : ∀ f, eLpNorm (T f) t ν ≤ M * eLpNorm f s μ) {u : SimpleFunc α H₁}
    {v : SimpleFunc β H₂} (hu : eLpNorm u s μ ≤ 1) (hv : eLpNorm v t' ν ≤ 1) :
    ‖∫ y, ⟪v y, T u y⟫_ℂ ∂ν‖ ≤ M := by
  have := ht.symm
  have h : ‖∫ y, ⟪v y, T u y⟫_ℂ ∂ν‖ₑ ≤ M := calc
    ‖∫ y, ⟪v y, T u y⟫_ℂ ∂ν‖ₑ ≤ eLpNorm v t' ν * eLpNorm (T u) t ν := enorm_integral_inner_le
    _ ≤ 1 * (M * eLpNorm u s μ) := by gcongr; exact hT u
    _ ≤ 1 * (M * 1) := by gcongr
    _ = M := by simp
  exact_mod_cast eNorm_le_coe.1 h

private theorem integrable_inner_vecFiberInd
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : SimpleFunc α H₁ →ₗ[ℂ] (β →ₘ[ν] H₂))
    {p₀ p₁ p q₀ q₀' q₁' q' : ℝ≥0∞} [hq₀ : q₀.HolderConjugate q₀'] (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hq₀' : q₀' ≠ 0)
    (hq₁' : q₁' ≠ 0)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹) {M₀ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ) {f : SimpleFunc α H₁}
    {g : SimpleFunc β H₂} (hf : eLpNorm f p μ ≤ 1) (hg : eLpNorm g q' ν ≤ 1) :
    ∀ c ∈ f.range, c ≠ 0 → ∀ d ∈ g.range, d ≠ 0 →
      Integrable (fun y ↦ ⟪vecFiberInd g d y, T (vecFiberInd f c) y⟫_ℂ) ν := by
  intro c _ hc d _ hd
  have := hq₀.symm
  have hχ : MemLp (vecFiberInd f c) p₀ μ :=
    memLp_vecFiberInd f (w := expo (p₀⁻¹).toReal (p₁⁻¹).toReal θ 0) hc <| memLp_iff.2 <|
      (eLpNorm_map_vecPowSign_expo_le_one f hp₀ hp₁ hθ hp hf
        (Or.inl ⟨by simp, rfl⟩) rfl).trans_lt ENNReal.one_lt_top
  have hTχ : MemLp (T (vecFiberInd f c)) q₀ ν :=
    memLp_iff.2 ((h₀ _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hχ.eLpNorm_lt_top))
  have hχ' : MemLp (vecFiberInd g d) q₀' ν :=
    memLp_vecFiberInd g (w := starRingEnd ℂ (expo (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ 0)) hd <|
      memLp_iff.2 <| (eLpNorm_map_vecPowSign_expo_le_one g hq₀' hq₁' hθ hq' hg
        (Or.inl ⟨by simp, rfl⟩) (Complex.conj_re _)).trans_lt ENNReal.one_lt_top
  exact integrable_inner_of_memLp hχ' hTχ

private theorem norm_integral_inner_le_of_le_one
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : SimpleFunc α H₁ →ₗ[ℂ] (β →ₘ[ν] H₂))
    {p₀ p₁ p q₀ q₁ q₀' q₁' q' : ℝ≥0∞} [hq₀ : q₀.HolderConjugate q₀']
    [hq₁ : q₁.HolderConjugate q₁'] (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) {f : SimpleFunc α H₁}
    {g : SimpleFunc β H₂} (hf : eLpNorm f p μ ≤ 1) (hg : eLpNorm g q' ν ≤ 1) :
    ‖∫ y, ⟪g y, T f y⟫_ℂ ∂ν‖ ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ := by
  have hq₀' : q₀' ≠ 0 := hq₀.symm.ne_zero
  have hq₁' : q₁' ≠ 0 := hq₁.symm.ne_zero
  set P := expo (p₀⁻¹).toReal (p₁⁻¹).toReal θ with hP
  set Q := expo (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ with hQ
  have hint := integrable_inner_vecFiberInd T hp₀ hp₁ hθ hp hq₀' hq₁' hq' h₀ hf hg
  set I : H₁ → H₂ → ℂ := fun c d ↦ ∫ y, ⟪vecFiberInd g d y, T (vecFiberInd f c) y⟫_ℂ ∂ν
  set Φ : ℂ → ℂ := fun z ↦
    ∑ c ∈ f.range, ∑ d ∈ g.range, vecPowCoeff (P z) c * vecPowCoeff (Q z) d * I c d
  have hΦ : ∀ z, Φ z = ∫ y, ⟪g.map (vecPowSign (starRingEnd ℂ (Q z))) y,
      T (f.map (vecPowSign (P z))) y⟫_ℂ ∂ν :=
    fun z ↦ (integral_inner_map_vecPowSign_eq_sum T f g _ _ hint).symm
  have hdiff : Differentiable ℂ Φ := by
    refine Differentiable.fun_sum fun c _ ↦ Differentiable.fun_sum fun d _ ↦ ?_
    have hPdiff : Differentiable ℂ fun z ↦ vecPowCoeff (P z) c := by
      by_cases hc : c = 0
      · subst hc; simp [vecPowCoeff_zero]
      · simp_rw [vecPowCoeff_of_ne_zero _ hc, hP, expo]; fun_prop
    have hQdiff : Differentiable ℂ fun z ↦ vecPowCoeff (Q z) d := by
      by_cases hd : d = 0
      · subst hd; simp [vecPowCoeff_zero]
      · simp_rw [vecPowCoeff_of_ne_zero _ hd, hQ, expo]; fun_prop
    exact (hPdiff.mul hQdiff).mul_const _
  have hbdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ c ∈ f.range, ∑ d ∈ g.range,
      Real.exp (|slope (p₀⁻¹).toReal (p₁⁻¹).toReal θ| * |Real.log ‖c‖|) *
        Real.exp (|slope (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ| * |Real.log ‖d‖|) * ‖I c d‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun d _ ↦ ?_))
    rw [norm_mul, norm_mul]
    gcongr
    · exact norm_vecPowCoeff_expo_le hθ hz c
    · exact norm_vecPowCoeff_expo_le hθ hz d
  have hb₀ : ∀ z ∈ re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ (M₀ : ℝ) := fun z hz ↦ by
    rw [hΦ]
    exact norm_integral_inner_le_of_eLpNorm_le_one T h₀
      (eLpNorm_map_vecPowSign_expo_le_one f hp₀ hp₁ hθ hp hf (Or.inl ⟨hz, rfl⟩) rfl)
      (eLpNorm_map_vecPowSign_expo_le_one g hq₀' hq₁' hθ hq' hg
        (Or.inl ⟨hz, rfl⟩) (Complex.conj_re _))
  have hb₁ : ∀ z ∈ re ⁻¹' {(1 : ℝ)}, ‖Φ z‖ ≤ (M₁ : ℝ) := fun z hz ↦ by
    rw [hΦ]
    exact norm_integral_inner_le_of_eLpNorm_le_one T h₁
      (eLpNorm_map_vecPowSign_expo_le_one f hp₀ hp₁ hθ hp hf (Or.inr ⟨hz, rfl⟩) rfl)
      (eLpNorm_map_vecPowSign_expo_le_one g hq₀' hq₁' hθ hq' hg
        (Or.inr ⟨hz, rfl⟩) (Complex.conj_re _))
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (z := (θ : ℂ)) zero_lt_one (by simp [Complex.HadamardThreeLines.verticalClosedStrip,
      hθ.1.le, hθ.2.le]) hdiff.diffContOnCl hbdd hb₀ hb₁
  rw [hΦ, hP, hQ, expo_self, expo_self, map_one, map_vecPowSign_one, map_vecPowSign_one] at key
  simpa using key

private theorem enorm_integral_inner_le_mul
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : SimpleFunc α H₁ →ₗ[ℂ] (β →ₘ[ν] H₂))
    {p₀ p₁ p q₀ q₁ q₀' q₁' q' : ℝ≥0∞} [hq₀ : q₀.HolderConjugate q₀']
    [hq₁ : q₁.HolderConjugate q₁'] (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hp : p ≠ 0) (hq'0 : q' ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hpθ : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) {f : SimpleFunc α H₁}
    {g : SimpleFunc β H₂} (hf : eLpNorm f p μ ≠ ∞) (hg : eLpNorm g q' ν ≠ ∞) :
    ‖∫ y, ⟪T f y, g y⟫_ℂ ∂ν‖ₑ ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ * eLpNorm g q' ν := by
  rcases eq_or_ne (eLpNorm f p μ) 0 with hf0 | hf0
  · have hT0 : eLpNorm (T f) q₀ ν = 0 := nonpos_iff_eq_zero.1
      ((h₀ f).trans_eq (by rw [eLpNorm_congr_ae ((eLpNorm_eq_zero_iff hp).1 hf0)]; simp))
    rw [integral_eq_zero_of_ae (((eLpNorm_eq_zero_iff hq₀.ne_zero).1 hT0).mono fun y hy ↦ by
      simp [hy])]
    simp
  rcases eq_or_ne (eLpNorm g q' ν) 0 with hg0 | hg0
  · rw [integral_eq_zero_of_ae (((eLpNorm_eq_zero_iff hq'0).1 hg0).mono fun y hy ↦ by simp [hy])]
    simp
  set a := (eLpNorm f p μ).toReal
  set b := (eLpNorm g q' ν).toReal
  have ha : 0 < a := ENNReal.toReal_pos hf0 hf
  have hb : 0 < b := ENNReal.toReal_pos hg0 hg
  have hfa : eLpNorm (((a⁻¹ : ℝ) : ℂ) • f) p μ ≤ 1 := by
    rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 ha.le), ENNReal.ofReal_inv_of_pos ha,
      ENNReal.ofReal_toReal hf, ENNReal.inv_mul_cancel hf0 hf]
  have hgb : eLpNorm (((b⁻¹ : ℝ) : ℂ) • g) q' ν ≤ 1 := by
    rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hb.le), ENNReal.ofReal_inv_of_pos hb,
      ENNReal.ofReal_toReal hg, ENNReal.inv_mul_cancel hg0 hg]
  have key := norm_integral_inner_le_of_le_one T hp₀ hp₁ hθ hpθ hq' h₀ h₁ hfa hgb
  have hscale : ∫ y, ⟪(((b⁻¹ : ℝ) : ℂ) • g) y, T (((a⁻¹ : ℝ) : ℂ) • f) y⟫_ℂ ∂ν =
      ((a⁻¹ * b⁻¹ : ℝ) : ℂ) * ∫ y, ⟪g y, T f y⟫_ℂ ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [show ⇑(T (((a⁻¹ : ℝ) : ℂ) • f)) =ᵐ[ν] ((a⁻¹ : ℝ) : ℂ) • ⇑(T f) by
      rw [map_smul]; exact AEEqFun.coeFn_smul _ _] with y hy
    rw [hy, _root_.smul_apply, Pi.smul_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    push_cast; ring
  rw [hscale, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)] at key
  have hle : ‖∫ y, ⟪g y, T f y⟫_ℂ ∂ν‖ ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ * a * b := by
    refine ((le_div_iff₀' (by positivity)).2 key).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, inv_inv, inv_inv]; ring
  have hconj : ‖∫ y, ⟪T f y, g y⟫_ℂ ∂ν‖ₑ = ‖∫ y, ⟪g y, T f y⟫_ℂ ∂ν‖ₑ := by
    have h1 : ∫ y, ⟪T f y, g y⟫_ℂ ∂ν = starRingEnd ℂ (∫ y, ⟪g y, T f y⟫_ℂ ∂ν) := by
      rw [← integral_conj]
      exact integral_congr_ae (ae_of_all _ fun y ↦ (inner_conj_symm _ _).symm)
    rw [h1, ← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
  calc ‖∫ y, ⟪T f y, g y⟫_ℂ ∂ν‖ₑ = ENNReal.ofReal ‖∫ y, ⟪g y, T f y⟫_ℂ ∂ν‖ := by
        rw [hconj, ofReal_norm]
    _ ≤ ENNReal.ofReal ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ * a * b) := ENNReal.ofReal_le_ofReal hle
    _ = ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ * eLpNorm g q' ν := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal hf, ENNReal.ofReal_toReal hg]
        congr
        rw [← NNReal.coe_rpow, ← NNReal.coe_rpow, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]

private theorem eLpNorm_le_of_le_mul_eq_zero {H₂ : Type*} [NormedAddCommGroup H₂]
    {H₁ : Type*} [NormedAddCommGroup H₁] {g : β →ₘ[ν] H₂} {f : SimpleFunc α H₁}
    {r q p' : ℝ≥0∞} (hr : r ≠ 0) {M : ℝ≥0} (h : eLpNorm g r ν ≤ M * eLpNorm f p' μ)
    (h0 : (M : ℝ≥0∞) * eLpNorm f p' μ = 0) (C : ℝ≥0∞) : eLpNorm g q ν ≤ C := by
  rw [eLpNorm_congr_ae ((eLpNorm_eq_zero_iff hr).1 (nonpos_iff_eq_zero.1 (h.trans_eq h0)))]; simp

private theorem eLpNorm_le_of_ne_top_or_sigmaFinite
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {T : SimpleFunc α H₁ →ₗ[ℂ] (β →ₘ[ν] H₂)} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hq₀ : 1 ≤ q₀)
    (hq₁ : 1 ≤ q₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hν : q ≠ ∞ ∨ SigmaFinite ν) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) (f : SimpleFunc α H₁) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have hq1 := one_le_of_inv_eq hq₀ hq₁ hθ' hq
  have hq' := inv_conjExponent_eq_of_inv_eq hq₀ hq₁ hθ' hq
  have := ENNReal.HolderConjugate.conjExponent hq₀
  have := ENNReal.HolderConjugate.conjExponent hq₁
  have := ENNReal.HolderConjugate.conjExponent hq1
  have hq₀0 : q₀ ≠ 0 := (zero_lt_one.trans_le hq₀).ne'
  have hq₁0 : q₁ ≠ 0 := (zero_lt_one.trans_le hq₁).ne'
  rcases eq_or_ne p₀ 0 with rfl | hp₀
  · exact eLpNorm_le_of_le_mul_eq_zero hq₀0 (h₀ f)
      (by rw [eLpNorm_exponent_zero f.aestronglyMeasurable, mul_zero]) _
  rcases eq_or_ne p₁ 0 with rfl | hp₁
  · exact eLpNorm_le_of_le_mul_eq_zero hq₁0 (h₁ f)
      (by rw [eLpNorm_exponent_zero f.aestronglyMeasurable, mul_zero]) _
  by_cases hM : M₀ ^ (1 - θ) * M₁ ^ θ = 0
  · rcases mul_eq_zero.1 hM with h | h
    · exact eLpNorm_le_of_le_mul_eq_zero hq₀0 (h₀ f) (by simp [(NNReal.rpow_eq_zero_iff.1 h).1]) _
    · exact eLpNorm_le_of_le_mul_eq_zero hq₁0 (h₁ f) (by simp [(NNReal.rpow_eq_zero_iff.1 h).1]) _
  rcases eq_or_ne (eLpNorm f p μ) ∞ with hf | hf
  · rw [hf, ENNReal.mul_top (by exact_mod_cast hM)]; exact le_top
  have hp0 : p ≠ 0 := by
    rw [← ENNReal.inv_ne_top, inv_eq_ofReal_of_inv_eq hp₀ hp₁ hθ' hp]; exact ENNReal.ofReal_ne_top
  obtain ⟨hf₀, hf₁⟩ : MemLp f p₀ μ ∧ MemLp f p₁ μ := by
    rcases eq_or_ne p ∞ with hptop | hptop
    · obtain ⟨rfl, rfl⟩ := (eq_top_iff_of_inv_eq hθ hp).1 hptop
      exact ⟨f.memLp_top μ, f.memLp_top μ⟩
    · have hfib := SimpleFunc.measure_preimage_lt_top_of_memLp hp0 hptop f (memLp_iff.2 hf.lt_top)
      exact ⟨SimpleFunc.memLp_of_finite_measure_preimage p₀ hfib,
        SimpleFunc.memLp_of_finite_measure_preimage p₁ hfib⟩
  have hT₀ : MemLp (T f) q₀ ν :=
    memLp_iff.2 ((h₀ f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf₀.eLpNorm_lt_top))
  have hT₁ : MemLp (T f) q₁ ν :=
    memLp_iff.2 ((h₁ f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf₁.eLpNorm_lt_top))
  have hTq : MemLp (T f) q ν := by
    rcases Set.mem_uIcc.1 (mem_uIcc_of_inv_eq hθ' hq) with ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
    · exact hT₀.of_le_of_le hT₁ hq₀0 h₁' h₂'
    · exact hT₁.of_le_of_le hT₀ hq₁0 h₁' h₂'
  have key : ∀ g : SimpleFunc β H₂, MemLp g q.conjExponent ν →
      ‖∫ y, ⟪T f y, g y⟫_ℂ ∂ν‖ₑ ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ *
        eLpNorm g q.conjExponent ν := fun g hg ↦
    enorm_integral_inner_le_mul T hp₀ hp₁ hp0 (ENNReal.HolderConjugate.ne_zero _ q) hθ hp hq'
      h₀ h₁ hf hg.eLpNorm_lt_top.ne
  rcases hν with hqtop | hν
  · exact hTq.eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top_hilbert_operator_exte hqtop key
  · exact hTq.eLpNorm_le_of_forall_enorm_integral_inner_le key

end HilbertOperatorExtension

open HilbertOperatorExtension in
/-- **Hilbert-space-valued Riesz–Thorin interpolation theorem (`q < ∞`, arbitrary target
measure).** Let `T : SimpleFunc α H₁ →ₗ[ℂ] (β →ₘ[ν] H₂)` be a `ℂ`-linear map from vector-valued
simple functions on `(α, μ)` to almost-everywhere classes on `(β, ν)` valued in a complex inner
product space `H₂`, satisfying `‖T f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` and `‖T f‖_{q₁} ≤ M₁ ‖f‖_{p₁}` for all
simple `f`, where `p₀, p₁ ∈ [0, ∞]` and `1 ≤ q₀, q₁ ≤ ∞`. For `θ ∈ (0, 1)` and interpolated
exponents `1 / p = (1 - θ) / p₀ + θ / p₁`, `1 / q = (1 - θ) / q₀ + θ / q₁` with `q ≠ ∞`,

`‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p`

for every simple `f : SimpleFunc α H₁`, with no `σ`-finiteness assumption on `ν`. -/
theorem eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_inner_of_ne_top
    {α β H₁ H₂ : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {T : SimpleFunc α H₁ →ₗ[ℂ] (β →ₘ[ν] H₂)} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hq₀ : 1 ≤ q₀)
    (hq₁ : 1 ≤ q₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (hqtop : q ≠ ∞)
    {M₀ M₁ : ℝ≥0} (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) (f : SimpleFunc α H₁) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ :=
  eLpNorm_le_of_ne_top_or_sigmaFinite hq₀ hq₁ hθ hp hq (Or.inl hqtop) h₀ h₁ f

open HilbertOperatorExtension in
/-- **Hilbert-space-valued Riesz–Thorin interpolation theorem (`σ`-finite target measure).**
Under the hypotheses of `MeasureTheory.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_inner_of_ne_top`, on a
`σ`-finite measure space `(β, ν)` the bound `‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p` holds for every
simple `f : SimpleFunc α H₁` and all `1 ≤ q ≤ ∞`, including `q = ∞`. -/
theorem eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_inner
    {α β H₁ H₂ : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SigmaFinite ν] [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {T : SimpleFunc α H₁ →ₗ[ℂ] (β →ₘ[ν] H₂)} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hq₀ : 1 ≤ q₀)
    (hq₁ : 1 ≤ q₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) (f : SimpleFunc α H₁) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ :=
  eLpNorm_le_of_ne_top_or_sigmaFinite hq₀ hq₁ hθ hp hq (Or.inr ‹_›) h₀ h₁ f

end MeasureTheory

/-! ### 3. `MemLp` and `ContinuousLinearMap` Corollaries -/

namespace ContinuousLinearMap

open MeasureTheory TauCeti

variable {α β H₁ H₂ : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
  {ν : Measure β} [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private theorem eLpNorm_apply_le_of_ne_top_or_sigmaFinite
    {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)] (hr : r ≠ ∞)
    (T : Lp H₁ r μ →L[ℂ] Lp H₂ s ν) {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hp1 : 1 ≤ p) (hptop : p ≠ ∞) (hν : q ≠ ∞ ∨ SigmaFinite ν) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : Lp H₁ r μ, MemLp f p₀ μ → eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f : Lp H₁ r μ, MemLp f p₁ μ → eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ)
    (f : Lp H₁ r μ) (hf : MemLp f p μ) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  borelize H₁
  refine ContinuousLinearMap.eLpNorm_apply_le_of_forall_simpleFunc hr T hp1 hptop
    (fun u hu ↦ ?_) f hf
  set E := Function.support u
  have hEm : MeasurableSet E := (u.measurableSet_fiber 0).compl
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hEfin : μ E ≠ ∞ := (u.measure_support_lt_top_of_memLp hu hr0 hr).ne
  have hmem_restrict : ∀ (t : ℝ≥0∞) (g : SimpleFunc α H₁), MemLp (g.restrict E) t μ :=
    fun t g ↦ (SimpleFunc.memLp_top (g.restrict E) μ).mono_exponent_of_measure_support_ne_top
      (s := E) (fun x hx ↦ by simp [SimpleFunc.restrict_apply _ hEm, hx]) hEfin le_top
  let toLpE : SimpleFunc α H₁ →ₗ[ℂ] Lp H₁ r μ :=
    { toFun := fun g ↦ (hmem_restrict r g).toLp (g.restrict E)
      map_add' := fun g₁ g₂ ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (EventuallyEq.of_eq (by
          ext x
          simp only [SimpleFunc.restrict_apply _ hEm, FunLike.coe_add, Pi.add_apply]
          by_cases hx : x ∈ E <;> simp [hx]))
      map_smul' := fun c g ↦ by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (EventuallyEq.of_eq (by
          ext x
          simp only [SimpleFunc.restrict_apply _ hEm, FunLike.coe_smul, Pi.smul_apply]
          by_cases hx : x ∈ E <;> simp [hx])) }
  let TE : SimpleFunc α H₁ →ₗ[ℂ] (β →ₘ[ν] H₂) :=
    { toFun := fun g ↦ (T (toLpE g) : β →ₘ[ν] H₂)
      map_add' := fun g₁ g₂ ↦ by rw [map_add, map_add]; rfl
      map_smul' := fun c g ↦ by rw [map_smul, map_smul]; rfl }
  have hbd : ∀ {q' p' : ℝ≥0∞} {M : ℝ≥0},
      (∀ v : Lp H₁ r μ, MemLp v p' μ → eLpNorm (T v) q' ν ≤ M * eLpNorm v p' μ) →
      ∀ g : SimpleFunc α H₁, eLpNorm (TE g) q' ν ≤ M * eLpNorm g p' μ := by
    intro q' p' M hM g
    have hg_mem : MemLp (toLpE g) p' μ :=
      (hmem_restrict p' g).ae_eq (MemLp.coeFn_toLp (hmem_restrict r g)).symm
    have hg_le : eLpNorm (toLpE g) p' μ ≤ eLpNorm g p' μ := by
      dsimp only [toLpE, LinearMap.coe_mk, AddHom.coe_mk]
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (hmem_restrict r g))]
      refine eLpNorm_mono (g.restrict E).aestronglyMeasurable fun x ↦ ?_
      rw [SimpleFunc.restrict_apply _ hEm]; by_cases hx : x ∈ E <;> simp [hx]
    exact (hM (toLpE g) hg_mem).trans (by gcongr)
  have hu_eq : (⇑(u.restrict E) : α → H₁) = ⇑u := by
    ext x; rw [SimpleFunc.restrict_apply _ hEm]
    by_cases hx : x ∈ E
    · simp [hx]
    · simp only [E, Function.mem_support, not_not] at hx; simp [hx]
  have hTu : T (hu.toLp u) = T (toLpE u) :=
    congrArg T (MemLp.toLp_congr hu (hmem_restrict r u) (EventuallyEq.of_eq hu_eq.symm))
  rw [hTu]
  change eLpNorm (TE u) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm u p μ
  rcases hν with hqtop | hν
  · exact eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_inner_of_ne_top hq₀ hq₁ hθ hp hq hqtop
      (hbd h₀) (hbd h₁) u
  · exact eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_inner hq₀ hq₁ hθ hp hq (hbd h₀) (hbd h₁) u

/-- **Hilbert-space-valued Riesz–Thorin for `Lʳ`-operators (`q < ∞`, arbitrary target
measure).** If `T : Lp H₁ r μ →L[ℂ] Lp H₂ s ν` (`1 ≤ r < ∞`, `1 ≤ s`) satisfies endpoint bounds
from `L^{p₀}` to `L^{q₀}` and `L^{p₁}` to `L^{q₁}` on `Lʳ`, then it satisfies the interpolated
`Lᵖ → L^q` bound with constant `M₀ ^ (1 - θ) M₁ ^ θ` on `Lʳ ∩ Lᵖ` whenever `1 ≤ p < ∞` and
`q < ∞`. -/
theorem eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm_inner_of_ne_top
    {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)] (hr : r ≠ ∞)
    (T : Lp H₁ r μ →L[ℂ] Lp H₂ s ν) {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hp1 : 1 ≤ p) (hptop : p ≠ ∞) (hqtop : q ≠ ∞) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : Lp H₁ r μ, MemLp f p₀ μ → eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f : Lp H₁ r μ, MemLp f p₁ μ → eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ)
    (f : Lp H₁ r μ) (hf : MemLp f p μ) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ :=
  eLpNorm_apply_le_of_ne_top_or_sigmaFinite hr T hq₀ hq₁ hθ hp hq hp1 hptop (Or.inl hqtop)
    h₀ h₁ f hf

/-- **Hilbert-space-valued Riesz–Thorin for `Lʳ`-operators (`σ`-finite target measure).**
Same as `ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm_inner_of_ne_top`, with
`σ`-finite target measure `ν` allowing `q = ∞`. -/
theorem eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm_inner [SigmaFinite ν]
    {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)] (hr : r ≠ ∞)
    (T : Lp H₁ r μ →L[ℂ] Lp H₂ s ν) {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hp1 : 1 ≤ p) (hptop : p ≠ ∞) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : Lp H₁ r μ, MemLp f p₀ μ → eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f : Lp H₁ r μ, MemLp f p₁ μ → eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ)
    (f : Lp H₁ r μ) (hf : MemLp f p μ) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ :=
  eLpNorm_apply_le_of_ne_top_or_sigmaFinite hr T hq₀ hq₁ hθ hp hq hp1 hptop (Or.inr ‹_›)
    h₀ h₁ f hf

end ContinuousLinearMap

namespace MeasureTheory

open TauCeti

open HilbertOperatorExtension

private theorem exists_lpExtend_rpow_mul_rpow_inner_aux
    {α β H₁ H₂ : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] (T : SimpleFunc α H₁ →ₗ[ℂ] (β →ₘ[ν] H₂))
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hptop : p ≠ ∞) (hν : q ≠ ∞ ∨ SigmaFinite ν) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) :
    ∃ Tbar : Lp H₁ p μ →L[ℂ] Lp H₂ q ν,
      ‖Tbar‖ ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ ∧
        ∀ (s : SimpleFunc α H₁) (hs : MemLp s p μ), (Tbar (hs.toLp s) : β →ₘ[ν] H₂) = T s := by
  let S : Submodule ℂ (SimpleFunc α H₁) :=
    { carrier := {s | MemLp s p μ}
      zero_mem' := MemLp.zero
      add_mem' := fun ha hb ↦ ha.add hb
      smul_mem' := fun c _ hs ↦ hs.const_smul c }
  have hTmem : ∀ s : S, MemLp (T s.1) q ν := fun s ↦ memLp_iff.2
    ((eLpNorm_le_of_ne_top_or_sigmaFinite hq₀ hq₁ hθ hp hq hν h₀ h₁ s.1).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top s.2.eLpNorm_lt_top))
  let e : S →ₗ[ℂ] Lp H₁ p μ :=
    { toFun := fun s ↦ s.2.toLp s.1
      map_add' := fun a b ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq rfl)
      map_smul' := fun c a ↦ by
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq rfl) }
  let f₀ : S →ₗ[ℂ] Lp H₂ q ν :=
    { toFun := fun s ↦ (hTmem s).toLp (T s.1)
      map_add' := fun a b ↦ Lp.ext (by
        filter_upwards [(hTmem (a + b)).coeFn_toLp,
          Lp.coeFn_add ((hTmem a).toLp (T a.1)) ((hTmem b).toLp (T b.1)),
          (hTmem a).coeFn_toLp, (hTmem b).coeFn_toLp,
          AEEqFun.coeFn_add (T a.1) (T b.1)] with y hy1 hy2 hy3 hy4 hy5
        rw [hy1, hy2, Pi.add_apply, hy3, hy4, show T (a + b).1 = T a.1 + T b.1 from map_add T _ _]
        exact hy5)
      map_smul' := fun c a ↦ Lp.ext (by
        filter_upwards [(hTmem (c • a)).coeFn_toLp,
          Lp.coeFn_smul c ((hTmem a).toLp (T a.1)),
          (hTmem a).coeFn_toLp, AEEqFun.coeFn_smul c (T a.1)] with y hy1 hy2 hy3 hy4
        simp only [RingHom.id_apply]
        rw [hy1, hy2, Pi.smul_apply, hy3, show T (c • a).1 = c • T a.1 from map_smul T _ _]
        exact hy4) }
  have hdense : DenseRange e := (Lp.simpleFunc.denseRange (E := H₁) (μ := μ) hptop).mono <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨Lp.simpleFunc.toSimpleFunc x, Lp.simpleFunc.memLp x⟩,
      congrArg Subtype.val (Lp.simpleFunc.toLp_toSimpleFunc x)⟩
  have hnorm : ∀ s : S, ‖f₀ s‖ ≤ ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ) * ‖e s‖ := fun s ↦ by
    have hle := eLpNorm_le_of_ne_top_or_sigmaFinite hq₀ hq₁ hθ hp hq hν h₀ h₁ s.1
    dsimp only [f₀, e, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hTmem s).coeFn_toLp,
      eLpNorm_congr_ae s.2.coeFn_toLp]
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top s.2.eLpNorm_lt_top.ne) hle
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_rpow,
      NNReal.coe_rpow] at htr
  refine ⟨f₀.extendOfNorm e, LinearMap.opNorm_extendOfNorm_le hdense (by positivity) hnorm,
    fun s hs ↦ ?_⟩
  have heq := LinearMap.extendOfNorm_eq hdense ⟨_, hnorm⟩ ⟨s, hs⟩
  change (f₀.extendOfNorm e (hs.toLp s) : Lp H₂ q ν) = (hTmem ⟨s, hs⟩).toLp (T s) at heq
  rw [heq]; exact AEEqFun.ext (hTmem ⟨s, hs⟩).coeFn_toLp

/-- **Banach `Lᵖ → L^q` extension of a Hilbert-space-valued operator (`q < ∞`).** When `H₂` is
complete, `1 ≤ p < ∞`, and `q < ∞`, a `ℂ`-linear map `T : SimpleFunc α H₁ →ₗ[ℂ] (β →ₘ[ν] H₂)`
satisfying the endpoint bounds extends to a bounded linear operator `Lp H₁ p μ →L[ℂ] Lp H₂ q ν`
of norm at most `M₀ ^ (1 - θ) M₁ ^ θ` agreeing with `T` on all `Lᵖ` simple functions. -/
theorem exists_lpExtend_rpow_mul_rpow_inner_of_ne_top
    {α β H₁ H₂ : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] (T : SimpleFunc α H₁ →ₗ[ℂ] (β →ₘ[ν] H₂))
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hptop : p ≠ ∞) (hqtop : q ≠ ∞) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) :
    ∃ Tbar : Lp H₁ p μ →L[ℂ] Lp H₂ q ν,
      ‖Tbar‖ ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ ∧
        ∀ (s : SimpleFunc α H₁) (hs : MemLp s p μ), (Tbar (hs.toLp s) : β →ₘ[ν] H₂) = T s :=
  exists_lpExtend_rpow_mul_rpow_inner_aux T hq₀ hq₁ hθ hp hq hptop (Or.inl hqtop) h₀ h₁

/-- **Banach `Lᵖ → L^q` extension of a Hilbert-space-valued operator (`σ`-finite target).**
Same as `MeasureTheory.exists_lpExtend_rpow_mul_rpow_inner_of_ne_top`, with `[SigmaFinite ν]`
allowing `q = ∞`. -/
theorem exists_lpExtend_rpow_mul_rpow_inner
    {α β H₁ H₂ : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SigmaFinite ν] [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T : SimpleFunc α H₁ →ₗ[ℂ] (β →ₘ[ν] H₂))
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hptop : p ≠ ∞) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) :
    ∃ Tbar : Lp H₁ p μ →L[ℂ] Lp H₂ q ν,
      ‖Tbar‖ ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ ∧
        ∀ (s : SimpleFunc α H₁) (hs : MemLp s p μ), (Tbar (hs.toLp s) : β →ₘ[ν] H₂) = T s :=
  exists_lpExtend_rpow_mul_rpow_inner_aux T hq₀ hq₁ hθ hp hq hptop (Or.inr ‹_›) h₀ h₁

end MeasureTheory

/-! ### 4. Concrete Nontriviality, Sharpness, and Counterexample Witnesses -/

namespace MeasureTheory

open TauCeti

section Witnesses

private noncomputable def countLinearMap {𝕜 H₁ H₂ : Type*} [Semiring 𝕜]
    [AddCommMonoid H₁] [Module 𝕜 H₁] [NormedAddCommGroup H₂] [Module 𝕜 H₂]
    [ContinuousConstSMul 𝕜 H₂] (F : (Fin 2 → H₁) →ₗ[𝕜] (Fin 2 → H₂)) :
    SimpleFunc (Fin 2) H₁ →ₗ[𝕜] (Fin 2 →ₘ[Measure.count] H₂) where
  toFun g := AEEqFun.mk (⇑(SimpleFunc.ofFinite (F ⇑g)))
    (SimpleFunc.ofFinite (F ⇑g)).aestronglyMeasurable
  map_add' g₁ g₂ := AEEqFun.ext (by
    let s₁₂ := SimpleFunc.ofFinite (F ⇑(g₁ + g₂))
    let s₁ := SimpleFunc.ofFinite (F ⇑g₁)
    let s₂ := SimpleFunc.ofFinite (F ⇑g₂)
    filter_upwards [AEEqFun.coeFn_mk ⇑s₁₂ s₁₂.aestronglyMeasurable,
      AEEqFun.coeFn_add (AEEqFun.mk ⇑s₁ s₁.aestronglyMeasurable)
        (AEEqFun.mk ⇑s₂ s₂.aestronglyMeasurable),
      AEEqFun.coeFn_mk ⇑s₁ s₁.aestronglyMeasurable,
      AEEqFun.coeFn_mk ⇑s₂ s₂.aestronglyMeasurable] with j h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    change F ⇑(g₁ + g₂) j = F ⇑g₁ j + F ⇑g₂ j
    rw [FunLike.coe_add, map_add, Pi.add_apply])
  map_smul' c g := AEEqFun.ext (by
    let scg := SimpleFunc.ofFinite (F ⇑(c • g))
    let sg := SimpleFunc.ofFinite (F ⇑g)
    filter_upwards [AEEqFun.coeFn_mk ⇑scg scg.aestronglyMeasurable,
      AEEqFun.coeFn_smul c (AEEqFun.mk ⇑sg sg.aestronglyMeasurable),
      AEEqFun.coeFn_mk ⇑sg sg.aestronglyMeasurable] with j h1 h2 h3
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
    change F ⇑(c • g) j = c • F ⇑g j
    rw [FunLike.coe_smul, map_smul, Pi.smul_apply])

private theorem countLinearMap_ae {𝕜 H₁ H₂ : Type*} [Semiring 𝕜]
    [AddCommMonoid H₁] [Module 𝕜 H₁] [NormedAddCommGroup H₂] [Module 𝕜 H₂]
    [ContinuousConstSMul 𝕜 H₂] (F : (Fin 2 → H₁) →ₗ[𝕜] (Fin 2 → H₂))
    (g : SimpleFunc (Fin 2) H₁) : ⇑(countLinearMap F g) =ᵐ[Measure.count] F g :=
  (AEEqFun.coeFn_mk (⇑(SimpleFunc.ofFinite (F g))) _).trans (EventuallyEq.of_eq rfl)

private noncomputable def basisE0 : EuclideanSpace ℂ (Fin 2) := !₂[(1 : ℂ), 0]

private theorem norm_basisE0 : ‖basisE0‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : basisE0 0 = 1 := rfl
  have h1 : basisE0 1 = 0 := rfl
  simp [h0, h1]

private theorem enorm_basisE0 : ‖basisE0‖ₑ = 1 := by
  rw [← eNorm_norm, norm_basisE0, eNorm_one]

/-- **Positive exact constant-1 sharpness witness on `EuclideanSpace ℂ (Fin 2)`**: the unitary
twist replication operator `(T g)(j) = U(g 0)` satisfies `L¹ → L¹` with `M₀ = 2` and `L^∞ → L^∞`
with `M₁ = 1`, interpolating at `θ = 1 / 2` to `L² → L²` with exact equality `√2` on
`1_{0} • e₀`. -/
theorem exists_hilbertRieszThorin_sharp_euclideanFin2 :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      ∃ (T : SimpleFunc (Fin 2) (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
          (Fin 2 →ₘ[Measure.count] EuclideanSpace ℂ (Fin 2)))
        (f : SimpleFunc (Fin 2) (EuclideanSpace ℂ (Fin 2))),
        (∀ g, eLpNorm (T g) 1 Measure.count ≤ (2 : ℝ≥0) * eLpNorm g 1 Measure.count) ∧
        (∀ g, eLpNorm (T g) ∞ Measure.count ≤ (1 : ℝ≥0) * eLpNorm g ∞ Measure.count) ∧
        eLpNorm (T f) 2 Measure.count =
          ↑((2 : ℝ≥0) ^ (1 - (1 / 2 : ℝ)) * (1 : ℝ≥0) ^ (1 / 2 : ℝ)) *
            eLpNorm f 2 Measure.count ∧
        eLpNorm f 2 Measure.count ≠ 0 := by
  refine ⟨inferInstance, ?_⟩
  let H := EuclideanSpace ℂ (Fin 2)
  let U : H →ₗ[ℂ] H :=
    { toFun := fun v ↦ !₂[v 1, Complex.I * v 0]
      map_add' := fun u v ↦ by
        ext i; fin_cases i
        · exact rfl
        · change Complex.I * (u 0 + v 0) = Complex.I * u 0 + Complex.I * v 0; ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i
        · exact rfl
        · change Complex.I * (c * v 0) = c * (Complex.I * v 0); ring }
  have hU_norm : ∀ v : H, ‖U v‖ = ‖v‖ := fun v ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : U v 0 = v 1 := rfl
    have h1 : U v 1 = Complex.I * v 0 := rfl
    rw [h0, h1, norm_mul, Complex.norm_I, one_mul, add_comm]
  let F : (Fin 2 → H) →ₗ[ℂ] (Fin 2 → H) :=
    { toFun := fun g _ ↦ U (g 0)
      map_add' := fun g₁ g₂ ↦ by ext j; simp [map_add]
      map_smul' := fun c g ↦ by ext j; simp [map_smul] }
  let T := countLinearMap F
  have hT_norm : ∀ g (q : ℝ≥0∞), q ≠ 0 → q ≠ ∞ →
      eLpNorm (T g) q Measure.count = (2 : ℝ≥0∞) ^ (1 / q.toReal) * ‖g 0‖ₑ := by
    intro g q hq0 hqtop
    rw [eLpNorm_congr_ae (countLinearMap_ae F g), eLpNorm_count_eq_tsum hq0 hqtop, tsum_fintype,
      Fin.sum_univ_two]
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk, ← ofReal_norm, hU_norm]
    rw [← two_mul, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 ENNReal.toReal_nonneg),
      ← ENNReal.rpow_mul, mul_one_div_cancel (ENNReal.toReal_pos hq0 hqtop).ne', ENNReal.rpow_one]
  let f : SimpleFunc (Fin 2) H := (SimpleFunc.const (Fin 2) basisE0).restrict {(0 : Fin 2)}
  have hf0 : f 0 = basisE0 := by simp [f, SimpleFunc.restrict_apply]
  have hf1 : f 1 = 0 := by simp [f, SimpleFunc.restrict_apply]
  refine ⟨T, f, ?_, ?_, ?_, ?_⟩
  · intro g
    rw [hT_norm g 1 one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one, div_one, ENNReal.rpow_one,
      eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one, div_one,
      ENNReal.rpow_one, tsum_fintype, Fin.sum_univ_two]
    simp only [ENNReal.coe_ofNat, ENNReal.rpow_one]; gcongr; exact le_self_add
  · intro g
    rw [eLpNorm_congr_ae (countLinearMap_ae F g), eLpNorm_count_top, eLpNorm_count_top]
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk, ciSup_const, ← ofReal_norm, hU_norm,
      ENNReal.coe_one, one_mul]
    exact le_iSup (fun i : Fin 2 ↦ ENNReal.ofReal ‖g i‖) 0
  · rw [hT_norm f 2 (by norm_num) (by norm_num), eLpNorm_count_eq_tsum (by norm_num) (by norm_num),
      tsum_fintype, Fin.sum_univ_two, hf0, hf1, enorm_basisE0, eNorm_zero]
    simp only [ENNReal.toReal_ofNat, ENNReal.one_rpow,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2), add_zero, mul_one, NNReal.one_rpow]
    norm_num [ENNReal.coe_rpow_of_nonneg]
  · rw [eLpNorm_count_eq_tsum (by norm_num) (by norm_num), tsum_fintype, Fin.sum_univ_two,
      hf0, hf1, enorm_basisE0, eNorm_zero]
    simp [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- **Negative `ℝ`-linear counterexample witness**: the `ℝ`-linear Hadamard map
`T g = (Re(g 0) + Re(g 1), Re(g 0) - Re(g 1))` on `(Fin 2, Measure.count)` satisfies
`L² → L²` with `M₀ = √2` and `L^∞ → L¹` with `M₁ = 2`, yet violates the geometric-mean bound
`M₀ ^ (1/2) * M₁ ^ (1/2)` at the interpolated exponents `(p, q) = (4, 4 / 3)` on `f = (2, 1)`.
This shows `ℂ`-linearity in `MeasureTheory.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_inner` cannot be
weakened to `ℝ`-linearity. -/
theorem exists_realLinear_rieszThorin_const_one_fails :
    ∃ (T : SimpleFunc (Fin 2) ℂ →ₗ[ℝ] (Fin 2 →ₘ[Measure.count] ℂ))
      (f : SimpleFunc (Fin 2) ℂ),
      let M₀ : ℝ≥0 := (2 : ℝ≥0) ^ (1 / 2 : ℝ)
      let M₁ : ℝ≥0 := 2
      (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - (1 / 2 : ℝ)) * (2 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal (1 / 2 : ℝ) * ∞⁻¹ ∧
      ((4 / 3 : ℝ≥0∞))⁻¹ = ENNReal.ofReal (1 - (1 / 2 : ℝ)) * (2 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal (1 / 2 : ℝ) * (1 : ℝ≥0∞)⁻¹ ∧
      (∀ g, eLpNorm (T g) 2 Measure.count ≤ M₀ * eLpNorm g 2 Measure.count) ∧
      (∀ g, eLpNorm (T g) 1 Measure.count ≤ M₁ * eLpNorm g ∞ Measure.count) ∧
      ↑(M₀ ^ (1 - (1 / 2 : ℝ)) * M₁ ^ (1 / 2 : ℝ)) * eLpNorm f 4 Measure.count <
        eLpNorm (T f) (4 / 3 : ℝ≥0∞) Measure.count := by
  let had : (Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → ℂ) :=
    { toFun := fun v j ↦ if j = 0 then (((v 0).re + (v 1).re : ℝ) : ℂ)
        else (((v 0).re - (v 1).re : ℝ) : ℂ)
      map_add' := fun u v ↦ by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun c v ↦ by
        ext j; fin_cases j
        · simp [Complex.real_smul]
        · simp [Complex.real_smul]; ring }
  let T := countLinearMap had
  let f : SimpleFunc (Fin 2) ℂ := SimpleFunc.ofFinite fun j : Fin 2 ↦ if j = 0 then 2 else 1
  refine ⟨T, f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ENNReal.inv_top, mul_zero, add_zero, show (1 - (1 / 2 : ℝ)) = 1 / 2 by ring,
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
      one_div, ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  · rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by ring, inv_one, mul_one,
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    rw [show (4 / 3 : ℝ≥0∞) = ((4 / 3 : ℝ≥0) : ℝ≥0∞) by norm_num,
      show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by rfl,
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_mul, ← ENNReal.coe_add]
    exact_mod_cast (by norm_num : (4 / 3 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹)
  · intro g
    rw [eLpNorm_congr_ae (countLinearMap_ae had g),
      eLpNorm_count_eq_tsum (by norm_num) (by norm_num),
      eLpNorm_count_eq_tsum (by norm_num) (by norm_num),
      tsum_fintype, tsum_fintype, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : had g 0 = (((g 0).re + (g 1).re : ℝ) : ℂ) := rfl
    have h1 : had g 1 = (((g 0).re - (g 1).re : ℝ) : ℂ) := rfl
    rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num), ENNReal.coe_ofNat]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    simp only [h0, h1, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hid : ((g 0).re + (g 1).re) ^ 2 + ((g 0).re - (g 1).re) ^ 2 =
        2 * ((g 0).re ^ 2 + (g 1).re ^ 2) := by ring
    rw [sq_abs, sq_abs, hid]
    have hr0 : (g 0).re ^ 2 ≤ ‖g 0‖ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (g 0)) 2
    have hr1 : (g 1).re ^ 2 ≤ ‖g 1‖ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (g 1)) 2
    linarith
  · intro g
    rw [eLpNorm_congr_ae (countLinearMap_ae had g),
      eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top, eLpNorm_count_top, tsum_fintype,
      Fin.sum_univ_two]
    have h0 : had g 0 = (((g 0).re + (g 1).re : ℝ) : ℂ) := rfl
    have h1 : had g 1 = (((g 0).re - (g 1).re : ℝ) : ℂ) := rfl
    simp only [h0, h1, ENNReal.toReal_one, div_one, ENNReal.rpow_one, ← ofReal_norm,
      Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
      ENNReal.coe_ofNat]
    have hmax : |(g 0).re + (g 1).re| + |(g 0).re - (g 1).re| ≤ 2 * max ‖g 0‖ ‖g 1‖ := by
      have ha0 := abs_le.1 ((Complex.abs_re_le_norm (g 0)).trans (le_max_left ‖g 0‖ ‖g 1‖))
      have ha1 := abs_le.1 ((Complex.abs_re_le_norm (g 1)).trans (le_max_right ‖g 0‖ ‖g 1‖))
      rcases abs_cases ((g 0).re + (g 1).re) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases abs_cases ((g 0).re - (g 1).re) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    calc ENNReal.ofReal (|(g 0).re + (g 1).re| + |(g 0).re - (g 1).re|)
        ≤ ENNReal.ofReal (2 * max ‖g 0‖ ‖g 1‖) := ENNReal.ofReal_le_ofReal hmax
      _ = 2 * max (ENNReal.ofReal ‖g 0‖) (ENNReal.ofReal ‖g 1‖) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_max]; norm_num
      _ ≤ 2 * ⨆ i : Fin 2, ENNReal.ofReal ‖g i‖ := by
          gcongr; exact max_le (le_iSup (fun i : Fin 2 ↦ ENNReal.ofReal ‖g i‖) 0)
            (le_iSup (fun i : Fin 2 ↦ ENNReal.ofReal ‖g i‖) 1)
  · have hf0 : f 0 = 2 := rfl
    have hf1 : f 1 = 1 := rfl
    have hTf0 : had f 0 = 3 := by simp [had, hf0, hf1]; norm_num
    have hTf1 : had f 1 = 1 := by simp [had, hf0, hf1]; norm_num
    have hqtoReal : (4 / 3 : ℝ≥0∞).toReal = 4 / 3 := by rw [ENNReal.toReal_div]; norm_num
    rw [eLpNorm_congr_ae (countLinearMap_ae had f),
      eLpNorm_count_eq_tsum (by norm_num) (ENNReal.div_ne_top (by norm_num) (by norm_num)),
      eLpNorm_count_eq_tsum (by norm_num) (by norm_num), tsum_fintype, tsum_fintype,
      Fin.sum_univ_two, Fin.sum_univ_two, hf0, hf1, hTf0, hTf1, hqtoReal]
    have hpow3 : (21 / 5 : ℝ) < (3 : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_lt_rpow_iff (by norm_num) (Real.rpow_nonneg (by norm_num) _)
        (by norm_num : (0 : ℝ) < 3), ← Real.rpow_mul (by norm_num)]
      norm_num
    have hreal : (2 : ℝ) ^ (3 / 4 : ℝ) * (17 : ℝ) ^ (1 / 4 : ℝ) <
        ((3 : ℝ) ^ (4 / 3 : ℝ) + 1) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 4),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity)]
      norm_num
      have hcub : (26 / 5 : ℝ) ^ 3 < ((3 : ℝ) ^ (4 / 3 : ℝ) + 1) ^ 3 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      exact (by norm_num : (136 : ℝ) < (26 / 5 : ℝ) ^ 3).trans hcub
    have hlhs : ↑(((2 : ℝ≥0) ^ (1 / 2 : ℝ)) ^ (1 - (1 / 2 : ℝ)) * (2 : ℝ≥0) ^ (1 / 2 : ℝ)) *
        (‖(2 : ℂ)‖ₑ ^ (4 : ℝ≥0∞).toReal + ‖(1 : ℂ)‖ₑ ^ (4 : ℝ≥0∞).toReal) ^
          (1 / (4 : ℝ≥0∞).toReal) =
        ENNReal.ofReal ((2 : ℝ) ^ (3 / 4 : ℝ) * (17 : ℝ) ^ (1 / 4 : ℝ)) := by
      have hconst : (↑(((2 : ℝ≥0) ^ (1 / 2 : ℝ)) ^ (1 - (1 / 2 : ℝ)) *
          (2 : ℝ≥0) ^ (1 / 2 : ℝ)) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ (3 / 4 : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        push_cast
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2; norm_num
      have h17 : (‖(2 : ℂ)‖ₑ ^ (4 : ℝ≥0∞).toReal + ‖(1 : ℂ)‖ₑ ^ (4 : ℝ≥0∞).toReal) ^
          (1 / (4 : ℝ≥0∞).toReal) = ENNReal.ofReal ((17 : ℝ) ^ (1 / 4 : ℝ)) := by
        have h2e : ‖(2 : ℂ)‖ₑ = 2 := by simp [← ofReal_norm]
        have hsum17 : ‖(2 : ℂ)‖ₑ ^ (4 : ℝ≥0∞).toReal + ‖(1 : ℂ)‖ₑ ^ (4 : ℝ≥0∞).toReal =
            ENNReal.ofReal 17 := by
          simp only [ENNReal.toReal_ofNat, h2e, eNorm_one, ENNReal.one_rpow]
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
          norm_num
        rw [hsum17, ENNReal.toReal_ofNat,
          ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
      rw [hconst, h17, ← ENNReal.ofReal_mul (by positivity)]
    have hrhs : (‖(3 : ℂ)‖ₑ ^ (4 / 3 : ℝ) + ‖(1 : ℂ)‖ₑ ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) =
        ENNReal.ofReal (((3 : ℝ) ^ (4 / 3 : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
      have h3 : ‖(3 : ℂ)‖ₑ ^ (4 / 3 : ℝ) = ENNReal.ofReal ((3 : ℝ) ^ (4 / 3 : ℝ)) := by
        rw [show ‖(3 : ℂ)‖ₑ = ENNReal.ofReal 3 by simp [← ofReal_norm],
          ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
      have h1 : ‖(1 : ℂ)‖ₑ ^ (4 / 3 : ℝ) = ENNReal.ofReal 1 := by simp
      rw [h3, h1, ← ENNReal.ofReal_add (by positivity) (by norm_num),
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      norm_num
    rw [hlhs, hrhs]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hreal

/-- **Negative mismatched-exponent counterexample witness**: on `(Fin 2, Measure.count)` valued in
`EuclideanSpace ℂ (Fin 2)`, the identity operator satisfies `(1, ∞)` and `(2, 2)` bounds with
constants `M₀ = M₁ = 1`, yet fails the mismatched `(2, 1)` bound `‖f‖₁ ≤ ‖f‖₂` on the constant
unit vector `f ≡ e₀` (`2 > √2`). -/
theorem exists_mismatched_exponent_hilbertRieszThorin_fails :
    ∃ (T : SimpleFunc (Fin 2) (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        (Fin 2 →ₘ[Measure.count] EuclideanSpace ℂ (Fin 2)))
      (f : SimpleFunc (Fin 2) (EuclideanSpace ℂ (Fin 2))),
      (∀ g, eLpNorm (T g) ∞ Measure.count ≤ (1 : ℝ≥0) * eLpNorm g 1 Measure.count) ∧
      (∀ g, eLpNorm (T g) 2 Measure.count ≤ (1 : ℝ≥0) * eLpNorm g 2 Measure.count) ∧
      ↑((1 : ℝ≥0) ^ (1 - (1 / 2 : ℝ)) * (1 : ℝ≥0) ^ (1 / 2 : ℝ)) * eLpNorm f 2 Measure.count <
        eLpNorm (T f) 1 Measure.count := by
  let H := EuclideanSpace ℂ (Fin 2)
  let T := countLinearMap (LinearMap.id : (Fin 2 → H) →ₗ[ℂ] (Fin 2 → H))
  let f : SimpleFunc (Fin 2) H := SimpleFunc.const (Fin 2) basisE0
  refine ⟨T, f, ?_, ?_, ?_⟩
  · intro g
    rw [eLpNorm_congr_ae (countLinearMap_ae _ g), eLpNorm_count_top,
      eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top, tsum_fintype, Fin.sum_univ_two]
    simp only [LinearMap.id_apply, ENNReal.coe_one, one_mul, ENNReal.toReal_one, div_one,
      ENNReal.rpow_one]
    refine iSup_le fun i ↦ ?_; fin_cases i <;> [exact le_self_add; exact le_add_self]
  · intro g; rw [eLpNorm_congr_ae (countLinearMap_ae _ g)]; simp
  · rw [eLpNorm_congr_ae (countLinearMap_ae _ f),
      eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top,
      eLpNorm_count_eq_tsum (by norm_num) (by norm_num), tsum_fintype, tsum_fintype,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [LinearMap.id_apply, f, SimpleFunc.coe_const, Function.const_apply, enorm_basisE0,
      ENNReal.toReal_one, div_one, ENNReal.rpow_one, ENNReal.toReal_ofNat, ENNReal.one_rpow,
      NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul, one_add_one_eq_two]
    rw [show (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ)) by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)],
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.ofReal_lt_ofReal_iff (by norm_num),
      ← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_mul (by norm_num)]
    norm_num

/-- **Necessity of `σ`-finiteness at `q = ∞`**: on the non-`σ`-finite infinite atom
`(Unit, ⊤ • Measure.count)` valued in `EuclideanSpace ℂ (Fin 2)`, every `g : SimpleFunc Unit H`
in `L¹` vanishes identically, so `‖∫ ⟪h, g⟫‖ₑ ≤ 0 * ‖g‖₁` holds for the nonzero constant function
`h ≡ e₀`, even though `‖h‖_∞ = 1 ≠ 0`. -/
theorem exists_nonSigmaFinite_inner_top_duality_fails :
    let H := EuclideanSpace ℂ (Fin 2)
    let ν : Measure Unit := (⊤ : ℝ≥0∞) • Measure.count
    let h : Unit → H := fun _ ↦ !₂[(1 : ℂ), 0]
    AEStronglyMeasurable h ν ∧
      (∀ g : SimpleFunc Unit H, MemLp g 1 ν → ‖∫ x, ⟪h x, g x⟫_ℂ ∂ν‖ₑ ≤ 0 * eLpNorm g 1 ν) ∧
      eLpNorm h ∞ ν ≠ 0 := by
  intro H ν h
  have hν_ne : ν ≠ 0 := fun h0 ↦ by
    have := congrArg (fun m : Measure Unit ↦ m Set.univ) h0; simp [ν] at this
  refine ⟨aestronglyMeasurable_const, fun g hg ↦ ?_, ?_⟩
  · have hg0 : g () = 0 := by
      by_contra hne
      have hpos : 0 < ‖g ()‖ₑ := eNorm_pos.2 hne
      have htop : eLpNorm g 1 ν = ∞ := by
        rw [eLpNorm_one_eq_lintegral_eNorm g.aestronglyMeasurable, lintegral_smul_measure,
          lintegral_count, tsum_fintype]
        simp [ENNReal.top_mul hpos.ne']
      exact hg.eLpNorm_lt_top.ne htop
    have hgz : (fun x ↦ ⟪h x, g x⟫_ℂ) = 0 := by ext ⟨⟩; simp [hg0]
    simp [hgz]
  · rw [eLpNorm_const _ ENNReal.top_ne_zero hν_ne]
    simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one, ne_eq, eNorm_eq_zero]
    intro h0; have := congrArg (fun v : H ↦ v 0) h0; simp at this

end Witnesses

end MeasureTheory
