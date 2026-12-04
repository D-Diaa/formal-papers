/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickMontel
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickInterior

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Schwarz-Symmetric $\bar\partial$-Logarithm Reduction for Wick Stabilization

This module connects `WickInterior.exists_bdd_dbar_solution_of_carleson` to `SmoothWickData`:

- `conjWirtingerDeriv_schwarzSymm`: Schwarz reflection conjugates the $\bar\partial$-derivative.
- `exists_schwarz_dbar_solution_of_carleson`: Schwarz-symmetric interior $L^\infty$ $\bar\partial$
  solver.
- `exists_c1_schwarz_log_ball`: radial-integral $C^1$ Schwarz-symmetric logarithm of a nonvanishing
  $C^1$ Schwarz-symmetric function on `ball 0 R` with positive value at `0`.
- `hasBoundedUnitBezoutSolution_of_smooth_log` and
  `hasBoundedUnitBezoutSolution_of_smooth_nonvanishing`: any Schwarz-symmetric $C^1$ logarithm
  `φ` (with bounded `Re φ`, `C¹` $\bar\partial \varphi$, `f₁ * exp φ = 1` on `{‖f₂‖ < η}`, and
  Carleson $\bar\partial \varphi$) — or equivalently any $C^2$ nonvanishing Schwarz-symmetric `F₀`
  matching `f₁` on `{‖f₂‖ < η}` with Carleson $\bar\partial F₀$ — yields a bounded unit-Bézout
  solution in `HInftyRealSubalg`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Complex.WickReduce

open Complex.WickMontel Complex.WickCarleson Complex.WickWolff Complex.WickInterior

/-- Real-linear conjugation map `ℂ →L[ℝ] ℂ`. -/
private def conjCLM : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap

private lemma conjCLM_apply (z : ℂ) : conjCLM z = conj z := rfl

/-- Monotonicity and constant-scaling closure for `IsDiscCarlesonWith`. -/
lemma isDiscCarlesonWith_of_le_mul {A c : ℝ≥0} {w₁ w₂ : ℂ → ℝ≥0∞}
    (hw₂ : IsDiscCarlesonWith A w₂) (hle : ∀ z, w₁ z ≤ (c : ℝ≥0∞) * w₂ z) :
    IsDiscCarlesonWith (c * A) w₁ := by
  have hle_dens : ∀ p : UnitAddCircle × ℝ,
      ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w₁ (upperToDisc p) ≤
        (c : ℝ≥0∞) * (ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w₂ (upperToDisc p)) := by
    intro p
    calc ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w₁ (upperToDisc p)
        ≤ ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * ((c : ℝ≥0∞) * w₂ (upperToDisc p)) :=
          mul_le_mul_right (hle _) _
      _ = (c : ℝ≥0∞) * (ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w₂ (upperToDisc p)) := by
          ring
  refine ⟨?_, fun x r hr ↦ ?_⟩
  · have hmeas0 : MeasurableSet ((univ : Set UnitAddCircle) ×ˢ Iic (0 : ℝ)) :=
      MeasurableSet.univ.prod measurableSet_Iic
    have hle0 : discWeightMeasure w₁ ((univ : Set UnitAddCircle) ×ˢ Iic (0 : ℝ)) ≤
        (c : ℝ≥0∞) * discWeightMeasure w₂ ((univ : Set UnitAddCircle) ×ˢ Iic (0 : ℝ)) := by
      calc discWeightMeasure w₁ ((univ : Set UnitAddCircle) ×ˢ Iic (0 : ℝ))
          = ∫⁻ p in (univ : Set UnitAddCircle) ×ˢ Iic (0 : ℝ),
              ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w₁ (upperToDisc p)
              ∂(WickDbar.μT.prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
            MeasureTheory.withDensity_apply _ hmeas0
        _ ≤ ∫⁻ p in (univ : Set UnitAddCircle) ×ˢ Iic (0 : ℝ),
              (c : ℝ≥0∞) * (ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w₂ (upperToDisc p))
              ∂(WickDbar.μT.prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
            MeasureTheory.lintegral_mono hle_dens
        _ = (c : ℝ≥0∞) * discWeightMeasure w₂ ((univ : Set UnitAddCircle) ×ˢ Iic (0 : ℝ)) :=
            (MeasureTheory.lintegral_const_mul' _ _ ENNReal.coe_ne_top).trans
              (congrArg ((c : ℝ≥0∞) * ·) (MeasureTheory.withDensity_apply _ hmeas0).symm)
    rw [hw₂.1, mul_zero] at hle0
    exact nonpos_iff_eq_zero.mp hle0
  · have hmeas : MeasurableSet (MeasureTheory.carlesonTent x r) :=
      MeasureTheory.measurableSet_carlesonTent x r
    calc discWeightMeasure w₁ (MeasureTheory.carlesonTent x r)
        = ∫⁻ p in MeasureTheory.carlesonTent x r,
            ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w₁ (upperToDisc p)
            ∂(WickDbar.μT.prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
          MeasureTheory.withDensity_apply _ hmeas
      _ ≤ ∫⁻ p in MeasureTheory.carlesonTent x r,
            (c : ℝ≥0∞) * (ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w₂ (upperToDisc p))
            ∂(WickDbar.μT.prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
          MeasureTheory.lintegral_mono hle_dens
      _ = (c : ℝ≥0∞) * discWeightMeasure w₂ (MeasureTheory.carlesonTent x r) :=
          (MeasureTheory.lintegral_const_mul' _ _ ENNReal.coe_ne_top).trans
            (congrArg ((c : ℝ≥0∞) * ·) (MeasureTheory.withDensity_apply _ hmeas).symm)
      _ ≤ (c : ℝ≥0∞) * ((A : ℝ≥0∞) * WickDbar.μT (ball x r)) :=
          mul_le_mul_right (hw₂.2 x hr) _
      _ = (((c * A : ℝ≥0) : ℝ≥0∞)) * WickDbar.μT (ball x r) := by
          rw [ENNReal.coe_mul, mul_assoc]

/-- Schwarz reflection conjugates the $\bar\partial$-derivative at `conj z`. -/
lemma conjWirtingerDeriv_schwarzSymm {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (conj z)) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ conj (f (conj w))) z 1 =
      conj (TauCeti.conjWirtingerDeriv f (conj z) 1) := by
  have h1 : HasFDerivAt (fun w : ℂ ↦ conj w) conjCLM z := conjCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ ↦ f (conj w)) ((fderiv ℝ f (conj z)).comp conjCLM) z :=
    hf.hasFDerivAt.comp z h1
  have h3 : HasFDerivAt (fun w : ℂ ↦ conj (f (conj w)))
      (conjCLM.comp ((fderiv ℝ f (conj z)).comp conjCLM)) z :=
    conjCLM.hasFDerivAt.comp z h2
  have hfd : fderiv ℝ (fun w : ℂ ↦ conj (f (conj w))) z =
      conjCLM.comp ((fderiv ℝ f (conj z)).comp conjCLM) := h3.fderiv
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hfd]
  simp only [ContinuousLinearMap.comp_apply, conjCLM_apply, smul_eq_mul, mul_one, map_one,
    Complex.conj_I, map_mul, map_inv₀, map_add, map_ofNat]
  have hneg : fderiv ℝ f (conj z) (-Complex.I) = -(fderiv ℝ f (conj z) Complex.I) :=
    map_neg _ _
  rw [hneg, map_neg]
  ring

/-- Helper: `∂̄(-f) = -∂̄ f`. -/
private lemma conjWirtingerDeriv_neg_apply_one {f : ℂ → ℂ} {z : ℂ} :
    TauCeti.conjWirtingerDeriv (fun w ↦ -f w) z 1 = -TauCeti.conjWirtingerDeriv f z 1 := by
  have h : (fun w ↦ -f w) = (-1 : ℂ) • f := by ext w; simp
  rw [h, TauCeti.conjWirtingerDeriv_const_smul (-1 : ℂ)]
  simp

/-- Schwarz-symmetric version of `exists_bdd_dbar_solution_of_carleson`: if `μ` is
Schwarz-symmetric on `ball 0 R` (`1 < R`), then the bounded `C¹` solution `b` to `∂̄ b = μ` on
`ball 0 1` can also be chosen Schwarz-symmetric with the exact same interior $L^\infty$ bound. -/
theorem exists_schwarz_dbar_solution_of_carleson {R B₁ : ℝ} (hR : 1 < R)
    {B₂ : ℝ≥0} {μ : ℂ → ℂ} (hμ : ContDiffOn ℝ 1 μ (ball (0 : ℂ) R))
    (hμ_sym : ∀ z ∈ ball (0 : ℂ) 1, conj (μ (conj z)) = μ z)
    (hpt : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖) * ‖μ z‖ ≤ B₁)
    (hcarl : IsDiscCarlesonWith B₂
      ((ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal ‖μ z‖))) :
    ∃ b : ℂ → ℂ, ContDiffOn ℝ 1 b (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv b z 1 = μ z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, conj (b (conj z)) = b z) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        ‖b z‖ ≤ 3 * B₁ + (10 / Real.pi) * (B₂ : ℝ) * carlesonConstReal) := by
  obtain ⟨b₀, hb₀_c1, hb₀_dbar, hb₀_bd⟩ :=
    exists_bdd_dbar_solution_of_carleson hR hμ hpt hcarl
  let b : ℂ → ℂ := fun z ↦ (2 : ℂ)⁻¹ * (b₀ z + conj (b₀ (conj z)))
  have hb_refl_c1 : ContDiffOn ℝ 1 (fun z : ℂ ↦ conj (b₀ (conj z))) (ball (0 : ℂ) 1) := by
    have hmap : MapsTo (fun z : ℂ ↦ conj z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      fun z hz ↦ conj_mem_ball_zero_one hz
    exact conjCLM.contDiff.contDiffOn.comp (hb₀_c1.comp conjCLM.contDiff.contDiffOn hmap)
      (mapsTo_univ _ _)
  have hb_c1 : ContDiffOn ℝ 1 b (ball (0 : ℂ) 1) :=
    contDiffOn_const.mul (hb₀_c1.add hb_refl_c1)
  refine ⟨b, hb_c1, ?_, ?_, ?_⟩
  · intro z hz
    have hcz : conj z ∈ ball (0 : ℂ) 1 := conj_mem_ball_zero_one hz
    have hd1 : DifferentiableAt ℝ b₀ z :=
      ((hb₀_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun w : ℂ ↦ conj (b₀ (conj w))) z :=
      ((hb_refl_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
    have hd_cz : DifferentiableAt ℝ b₀ (conj z) :=
      ((hb₀_c1 (conj z) hcz).contDiffAt (isOpen_ball.mem_nhds hcz)).differentiableAt one_ne_zero
    have hadd : TauCeti.conjWirtingerDeriv (fun w ↦ b₀ w + conj (b₀ (conj w))) z 1 =
        μ z + μ z := by
      have h := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) (TauCeti.conjWirtingerDeriv_add hd1 hd2)
      change TauCeti.conjWirtingerDeriv (b₀ + fun w ↦ conj (b₀ (conj w))) z 1 = _
      rw [h, FunLike.coe_add, Pi.add_apply, hb₀_dbar z hz,
        conjWirtingerDeriv_schwarzSymm hd_cz, hb₀_dbar (conj z) hcz, hμ_sym z hz]
    have hsmul : TauCeti.conjWirtingerDeriv b z 1 =
        (2 : ℂ)⁻¹ * TauCeti.conjWirtingerDeriv (fun w ↦ b₀ w + conj (b₀ (conj w))) z 1 := by
      have h : b = (2 : ℂ)⁻¹ • (fun w ↦ b₀ w + conj (b₀ (conj w))) := by ext w; simp [b]
      rw [h, TauCeti.conjWirtingerDeriv_const_smul (2 : ℂ)⁻¹, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
    rw [hsmul, hadd]
    ring
  · intro z _
    simp only [b, map_mul, map_inv₀, map_ofNat, map_add, Complex.conj_conj, add_comm]
  · intro z hz
    have hcz : conj z ∈ ball (0 : ℂ) 1 := conj_mem_ball_zero_one hz
    set M := 3 * B₁ + (10 / Real.pi) * (B₂ : ℝ) * carlesonConstReal
    have h1 : ‖b₀ z‖ ≤ M := hb₀_bd z hz
    have h2 : ‖conj (b₀ (conj z))‖ ≤ M := by rw [norm_conj]; exact hb₀_bd (conj z) hcz
    dsimp only [b]
    rw [norm_mul, norm_inv, Complex.norm_ofNat]
    have htri : ‖b₀ z + conj (b₀ (conj z))‖ ≤ 2 * M := (norm_add_le _ _).trans (by linarith)
    nlinarith

/-- Helper: `(1 - exp (-u)) / u` (with value `1` at `0`), entire and Schwarz-symmetric. -/
def expRem (u : ℂ) : ℂ := if u = 0 then 1 else (1 - cexp (-u)) / u

lemma expRem_mul (u : ℂ) : u * expRem u = 1 - cexp (-u) := by
  by_cases hu : u = 0
  · simp [expRem, hu]
  · simp [expRem, hu, mul_div_cancel₀ _ hu]

lemma expRem_conj (u : ℂ) : conj (expRem (conj u)) = expRem u := by
  by_cases hu : u = 0
  · simp [expRem, hu]
  · have hcu : conj u ≠ 0 := by simpa using hu
    simp [expRem, hu, hcu, ← Complex.exp_conj]

lemma expRem_eq_integral (u : ℂ) :
    expRem u = ∫ t in (0 : ℝ)..1, cexp (-(t : ℂ) * u) := by
  by_cases hu : u = 0
  · simp [expRem, hu]
  · have hder : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(cexp (-(s : ℂ) * u) / u)) (cexp (-(t : ℂ) * u)) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * u) (-u) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
          Complex.ofRealCLM.hasDerivAt
        simpa using (h1.neg.mul_const u)
      have hexp := hlin.cexp
      have hdiv := hexp.div_const u
      have hneg := hdiv.neg
      have hval : -(cexp (-(t : ℂ) * u) * -u / u) = cexp (-(t : ℂ) * u) := by
        field_simp [hu]
      rwa [hval] at hneg
    have hcont : IntervalIntegrable (fun t : ℝ ↦ cexp (-(t : ℂ) * u)) volume 0 1 :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.neg).mul continuous_const)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont
    rw [hftc]
    simp only [expRem, hu, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_zero, neg_zero, zero_mul,
      Complex.exp_zero, neg_mul, one_mul]
    ring

lemma norm_expRem_le (u : ℂ) : ‖expRem u‖ ≤ Real.exp ‖u‖ := by
  rw [expRem_eq_integral]
  have hle : ∀ t ∈ Ioc (0 : ℝ) 1, ‖cexp (-(t : ℂ) * u)‖ ≤ Real.exp ‖u‖ := fun t ht ↦ by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (-(t : ℂ) * u).re ≤ ‖-(t : ℂ) * u‖ := Complex.re_le_norm _
    have hnm : ‖-(t : ℂ) * u‖ ≤ ‖u‖ := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg u) ht.2
    exact hre.trans hnm
  calc ‖∫ t in (0 : ℝ)..1, cexp (-(t : ℂ) * u)‖
      ≤ Real.exp ‖u‖ * |1 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
          rw [uIoc_of_le zero_le_one] at ht
          exact hle t ht
    _ = Real.exp ‖u‖ := by norm_num

lemma differentiable_expRem : Differentiable ℂ expRem := by
  have hdiff_compl : DifferentiableOn ℂ expRem (univ \ {(0 : ℂ)}) := by
    intro u hu
    have hne : u ≠ 0 := by simpa using hu.2
    have hev : expRem =ᶠ[𝓝 u] fun w ↦ (1 - cexp (-w)) / w := by
      filter_upwards [isOpen_ne.mem_nhds hne] with w hw
      simp [expRem, hw]
    have hd : DifferentiableAt ℂ (fun w ↦ (1 - cexp (-w)) / w) u :=
      ((differentiableAt_const 1).sub differentiableAt_id.neg.cexp).div differentiableAt_id hne
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  have hcont0 : ContinuousAt expRem 0 := by
    rw [ContinuousAt, expRem]
    simp only [↓reduceIte]
    have hd : HasDerivAt (fun w : ℂ ↦ 1 - cexp (-w)) 1 0 := by
      have h1 : HasDerivAt (fun w : ℂ ↦ 1 - cexp (-w)) (0 - cexp (-0) * (-1)) 0 :=
        (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (0 : ℂ)).neg.cexp
      simpa using h1
    have hlim : Tendsto expRem (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      have h1 : Tendsto (fun w : ℂ ↦ w⁻¹ * ((1 - cexp (-w)) - (1 - cexp (-0))))
          (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
        simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hne : w ≠ 0 := hw
      simp [expRem, hne, div_eq_inv_mul]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), dist (expRem w) 1 < ε :=
      (Metric.tendsto_nhds.mp hlim) ε hε
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with w hw
    by_cases h0 : w = 0
    · simp [h0, expRem, hε]
    · exact hw h0
  have hdiff_all : DifferentiableOn ℂ expRem univ :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := (0 : ℂ))
      univ_mem).mp ⟨hdiff_compl, hcont0⟩
  exact differentiableOn_univ.mp hdiff_all

/-- Helper: `∂̄(cexp ∘ φ) z 1 = cexp (φ z) * ∂̄ φ z 1`. -/
private lemma conjWirtingerDeriv_cexp_comp {φ : ℂ → ℂ} {z : ℂ} (hφ_d : DifferentiableAt ℝ φ z) :
    TauCeti.conjWirtingerDeriv (fun w ↦ cexp (φ w)) z 1 =
      cexp (φ z) * TauCeti.conjWirtingerDeriv φ z 1 := by
  have hfd_exp : HasFDerivAt cexp
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (cexp (φ z))) (φ z) :=
    (Complex.hasDerivAt_exp (φ z)).hasFDerivAt
  have hfd_comp : fderiv ℝ (fun w ↦ cexp (φ w)) z =
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (cexp (φ z))).restrictScalars ℝ).comp
        (fderiv ℝ φ z) :=
    ((hfd_exp.restrictScalars ℝ).comp z hφ_d.hasFDerivAt).fderiv
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hfd_comp]
  have happ : ∀ v : ℂ,
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (cexp (φ z))).restrictScalars ℝ).comp
        (fderiv ℝ φ z)) v = fderiv ℝ φ z v * cexp (φ z) := fun v ↦ by
    change (1 : ℂ →L[ℂ] ℂ) (fderiv ℝ φ z v) • cexp (φ z) = fderiv ℝ φ z v * cexp (φ z)
    simp [smul_eq_mul]
  rw [happ 1, happ (Complex.I • 1)]
  simp only [smul_eq_mul, mul_one]
  ring

/-- Helper: if `f` is holomorphic and `φ` is `C¹` on an open set `U` with `f z * exp (φ z) = 1`,
then `∂̄ φ = 0` on `U`. -/
private lemma conjWirtingerDeriv_eq_zero_of_mul_exp_eq_one {f φ : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hφ : ContDiffOn ℝ 1 φ U)
    (hprod : ∀ z ∈ U, f z * cexp (φ z) = 1) :
    ∀ z ∈ U, TauCeti.conjWirtingerDeriv φ z 1 = 0 := by
  intro z hz
  have hφ_d : DifferentiableAt ℝ φ z :=
    ((hφ z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hf_h : DifferentiableAt ℂ f z := hf.differentiableAt (hU.mem_nhds hz)
  have hf_ne : f z ≠ 0 := fun h0 ↦ by
    have := hprod z hz; rw [h0, zero_mul] at this; exact zero_ne_one this
  have hinv_h : DifferentiableAt ℂ (fun w ↦ (f w)⁻¹) z := hf_h.inv hf_ne
  have hev : (fun w ↦ cexp (φ w)) =ᶠ[𝓝 z] (fun w ↦ (f w)⁻¹) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact eq_inv_of_mul_eq_one_right (hprod w hw)
  have hexp_h : DifferentiableAt ℂ (fun w ↦ cexp (φ w)) z :=
    hinv_h.congr_of_eventuallyEq hev
  have hexp_dbar : TauCeti.conjWirtingerDeriv (fun w ↦ cexp (φ w)) z 1 = 0 :=
    congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) hexp_h.conjWirtingerDeriv_eq_zero
  rw [conjWirtingerDeriv_cexp_comp hφ_d] at hexp_dbar
  exact (mul_eq_zero.mp hexp_dbar).resolve_left (Complex.exp_ne_zero _)

/-- Helper: `Complex.log` is holomorphic on `Complex.slitPlane`. -/
private lemma differentiableOn_clog_slitPlane :
    DifferentiableOn ℂ Complex.log Complex.slitPlane :=
  fun _ hw ↦ (Complex.hasDerivAt_log hw).differentiableAt.differentiableWithinAt

/-- Radial-integral $C^1$ Schwarz-symmetric logarithm on `ball 0 R`: any nonvanishing `C¹`
Schwarz-symmetric function `F₀` on `ball 0 R` (`0 < R`) with `0 < (F₀ 0).re` admits a `C¹`
Schwarz-symmetric logarithm `ψ` on `ball 0 R` with `exp (ψ z) = F₀ z` and
`∂̄ ψ z 1 = ∂̄ F₀ z 1 / F₀ z`. -/
theorem exists_c1_schwarz_log_ball {R : ℝ} (hR : 0 < R) {F₀ : ℂ → ℂ}
    (hF₀ : ContDiffOn ℝ 1 F₀ (ball (0 : ℂ) R))
    (hF₀_ne : ∀ z ∈ ball (0 : ℂ) R, F₀ z ≠ 0)
    (hF₀_sym : ∀ z ∈ ball (0 : ℂ) R, conj (F₀ (conj z)) = F₀ z)
    (hF₀_pos : 0 < (F₀ 0).re) :
    ∃ ψ : ℂ → ℂ, ContDiffOn ℝ 1 ψ (ball (0 : ℂ) R) ∧
      (∀ z ∈ ball (0 : ℂ) R, cexp (ψ z) = F₀ z) ∧
      (∀ z ∈ ball (0 : ℂ) R, conj (ψ (conj z)) = ψ z) ∧
      (∀ z ∈ ball (0 : ℂ) R,
        TauCeti.conjWirtingerDeriv ψ z 1 = TauCeti.conjWirtingerDeriv F₀ z 1 / F₀ z) := by
  let ψ : ℂ → ℂ := fun z ↦
    Complex.log (F₀ 0) + ∫ t in (0 : ℝ)..1, (fderiv ℝ F₀ ((t : ℂ) * z) z) / F₀ ((t : ℂ) * z)
  have hmem_seg : ∀ z ∈ ball (0 : ℂ) R, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) R := by
    intro z hz t ht
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz
  have hfd_cont : ContinuousOn (fderiv ℝ F₀) (ball (0 : ℂ) R) :=
    hF₀.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hexp_eq : ∀ z ∈ ball (0 : ℂ) R, cexp (ψ z) = F₀ z := by
    intro z hz
    have hnormz : ‖z‖ < R := mem_ball_zero_iff.mp hz
    set δt : ℝ := (R - ‖z‖) / (2 * (‖z‖ + 1))
    have hδt_pos : 0 < δt := div_pos (sub_pos.mpr hnormz) (by positivity)
    have hmem_ext : ∀ t ∈ Ioo (-δt) (1 + δt), (t : ℂ) * z ∈ ball (0 : ℂ) R := by
      intro t ht
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have habs : |t| < 1 + δt := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
      have h1 : δt * ‖z‖ ≤ (R - ‖z‖) / 2 := by
        dsimp only [δt]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [norm_nonneg z]
      calc |t| * ‖z‖ ≤ (1 + δt) * ‖z‖ := mul_le_mul_of_nonneg_right habs.le (norm_nonneg z)
        _ = ‖z‖ + δt * ‖z‖ := by ring
        _ ≤ ‖z‖ + (R - ‖z‖) / 2 := by linarith
        _ < R := by linarith
    let hfun : ℝ → ℂ := fun s ↦ (fderiv ℝ F₀ ((s : ℂ) * z) z) / F₀ ((s : ℂ) * z)
    have hh_cont : ContinuousOn hfun (Ioo (-δt) (1 + δt)) := by
      have hmul_c : ContinuousOn (fun s : ℝ ↦ (s : ℂ) * z) (Ioo (-δt) (1 + δt)) :=
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
      have hnum : ContinuousOn (fun s : ℝ ↦ fderiv ℝ F₀ ((s : ℂ) * z) z) (Ioo (-δt) (1 + δt)) :=
        (ContinuousLinearMap.apply ℝ ℂ z).continuous.comp_continuousOn
          (hfd_cont.comp hmul_c hmem_ext)
      have hden : ContinuousOn (fun s : ℝ ↦ F₀ ((s : ℂ) * z)) (Ioo (-δt) (1 + δt)) :=
        hF₀.continuousOn.comp hmul_c hmem_ext
      exact hnum.div hden fun s hs ↦ hF₀_ne _ (hmem_ext s hs)
    let g : ℝ → ℂ := fun t ↦
      F₀ ((t : ℂ) * z) * cexp (-(Complex.log (F₀ 0) + ∫ s in (0 : ℝ)..t, hfun s))
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g 0 t := by
      intro t ht
      have ht_ext : t ∈ Ioo (-δt) (1 + δt) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have htz : (t : ℂ) * z ∈ ball (0 : ℂ) R := hmem_ext t ht_ext
      have hF_d : HasFDerivAt F₀ (fderiv ℝ F₀ ((t : ℂ) * z)) ((t : ℂ) * z) :=
        (((hF₀ _ htz).contDiffAt (isOpen_ball.mem_nhds htz)).differentiableAt
          one_ne_zero).hasFDerivAt
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
      have hF_t : HasDerivAt (fun s : ℝ ↦ F₀ ((s : ℂ) * z))
          (fderiv ℝ F₀ ((t : ℂ) * z) z) t := hF_d.comp_hasDerivAt t hlin
      have hI_t : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, hfun u) (hfun t) t := by
        have hint : IntervalIntegrable hfun volume 0 t :=
          (hh_cont.mono (by
            rw [uIcc_of_le ht.1]
            exact fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2, ht.2]⟩)).intervalIntegrable
        have hcont_at : ContinuousAt hfun t := hh_cont.continuousAt (isOpen_Ioo.mem_nhds ht_ext)
        exact intervalIntegral.integral_hasDerivAt_right hint
          ⟨Ioo (-δt) (1 + δt), isOpen_Ioo.mem_nhds ht_ext,
            hh_cont.aestronglyMeasurable measurableSet_Ioo⟩ hcont_at
      have hexp_t : HasDerivAt
          (fun s : ℝ ↦ cexp (-(Complex.log (F₀ 0) + ∫ u in (0 : ℝ)..s, hfun u)))
          (cexp (-(Complex.log (F₀ 0) + ∫ u in (0 : ℝ)..t, hfun u)) * (-hfun t)) t := by
        have hsum : HasDerivAt (fun s : ℝ ↦ -(Complex.log (F₀ 0) + ∫ u in (0 : ℝ)..s, hfun u))
            (-hfun t) t := by
          have h1 := ((hasDerivAt_const t (Complex.log (F₀ 0))).add hI_t).neg
          convert h1 using 1
          ring
        exact hsum.cexp
      have hmul := hF_t.mul hexp_t
      have h0 : fderiv ℝ F₀ ((t : ℂ) * z) z *
            cexp (-(Complex.log (F₀ 0) + ∫ u in (0 : ℝ)..t, hfun u)) +
          F₀ ((t : ℂ) * z) *
            (cexp (-(Complex.log (F₀ 0) + ∫ u in (0 : ℝ)..t, hfun u)) * (-hfun t)) = 0 := by
        have hne := hF₀_ne _ htz
        dsimp only [hfun]
        field_simp [hne]; ring
      rwa [h0] at hmul
    have hconst : g 1 = g 0 := by
      have hdiff_on : DifferentiableOn ℝ g (Icc (0 : ℝ) 1) :=
        fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt
      have hderiv_zero : ∀ t ∈ Icc (0 : ℝ) 1, fderivWithin ℝ g (Icc (0 : ℝ) 1) t = 0 := by
        intro t ht
        rw [(hg_deriv t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc zero_lt_one t ht)]
        ext; simp
      exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hdiff_on hderiv_zero
        ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    have hg0 : g 0 = 1 := by
      simp only [g, Complex.ofReal_zero, zero_mul, intervalIntegral.integral_same, add_zero,
        Complex.exp_neg]
      have hne0 := hF₀_ne 0 (mem_ball_self hR)
      rw [Complex.exp_log hne0, mul_inv_cancel₀ hne0]
    have hg1 : F₀ z * (cexp (ψ z))⁻¹ = 1 := by
      have h1 : g 1 = F₀ z * (cexp (ψ z))⁻¹ := by
        simp only [g, ψ, hfun, Complex.ofReal_one, one_mul, Complex.exp_neg]
      rw [← h1, hconst, hg0]
    have hene : cexp (ψ z) ≠ 0 := Complex.exp_ne_zero _
    calc cexp (ψ z) = F₀ z * (cexp (ψ z))⁻¹ * cexp (ψ z) := by rw [hg1, one_mul]
      _ = F₀ z * ((cexp (ψ z))⁻¹ * cexp (ψ z)) := mul_assoc _ _ _
      _ = F₀ z := by rw [inv_mul_cancel₀ hene, mul_one]
  have hψ_cont : ContinuousOn ψ (ball (0 : ℂ) R) := by
    have hcont_int : ContinuousOn
        (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, (fderiv ℝ F₀ ((t : ℂ) * z) z) / F₀ ((t : ℂ) * z))
        (ball (0 : ℂ) R) := by
      intro z₀ hz₀
      have hr_pos : 0 < (R - ‖z₀‖) / 2 := by
        rw [mem_ball_zero_iff] at hz₀; linarith
      set r := (R - ‖z₀‖) / 2
      have hsub : closedBall z₀ r ⊆ ball (0 : ℂ) R := fun z hz ↦ by
        rw [mem_ball_zero_iff] at hz₀ ⊢
        rw [mem_closedBall, dist_eq_norm] at hz
        have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (z - z₀) z₀
        dsimp only [r] at hz; linarith
      let K : Set (ℂ × ℝ) := closedBall z₀ r ×ˢ Icc (0 : ℝ) 1
      have hK_comp : IsCompact K := (isCompact_closedBall z₀ r).prod isCompact_Icc
      let G : ℂ × ℝ → ℂ := fun p ↦ (fderiv ℝ F₀ ((p.2 : ℂ) * p.1) p.1) / F₀ ((p.2 : ℂ) * p.1)
      have hG_cont : ContinuousOn G K := by
        have hmul : ContinuousOn (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1) K :=
          (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst |>.continuousOn
        have hmaps : MapsTo (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1) K (ball (0 : ℂ) R) :=
          fun p hp ↦ hmem_seg p.1 (hsub hp.1) p.2 hp.2
        have hL : ContinuousOn (fun p : ℂ × ℝ ↦ fderiv ℝ F₀ ((p.2 : ℂ) * p.1)) K :=
          hfd_cont.comp hmul hmaps
        have hnum : ContinuousOn (fun p : ℂ × ℝ ↦ fderiv ℝ F₀ ((p.2 : ℂ) * p.1) p.1) K :=
          (isBoundedBilinearMap_apply.continuous.comp_continuousOn
            (hL.prodMk continuous_fst.continuousOn))
        have hden : ContinuousOn (fun p : ℂ × ℝ ↦ F₀ ((p.2 : ℂ) * p.1)) K :=
          hF₀.continuousOn.comp hmul hmaps
        exact hnum.div hden fun p hp ↦ hF₀_ne _ (hmaps hp)
      obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hG_cont
      have hcont_at : ContinuousAt
          (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, G (z, t)) z₀ := by
        apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ M)
        · filter_upwards [closedBall_mem_nhds z₀ hr_pos] with z hz
          exact (hG_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun t ht ↦ by
              rw [uIoc_of_le zero_le_one] at ht
              exact ⟨hz, ht.1.le, ht.2⟩)).aestronglyMeasurable measurableSet_uIoc
        · filter_upwards [closedBall_mem_nhds z₀ hr_pos] with z hz
          filter_upwards with t ht
          rw [uIoc_of_le zero_le_one] at ht
          exact hM (z, t) ⟨hz, ht.1.le, ht.2⟩
        · exact intervalIntegrable_const
        · filter_upwards with t ht
          rw [uIoc_of_le zero_le_one] at ht
          have hpair : ContinuousWithinAt (fun z : ℂ ↦ (z, t)) (closedBall z₀ r) z₀ :=
            continuousWithinAt_id.prodMk continuousWithinAt_const
          have hcwa : ContinuousWithinAt (fun z : ℂ ↦ G (z, t)) (closedBall z₀ r) z₀ :=
            ContinuousWithinAt.comp (g := G) (f := fun z : ℂ ↦ (z, t))
              (hG_cont (z₀, t) ⟨mem_closedBall_self hr_pos.le, ht.1.le, ht.2⟩)
              hpair (fun z hz ↦ ⟨hz, ht.1.le, ht.2⟩)
          exact hcwa.continuousAt (closedBall_mem_nhds z₀ hr_pos)
      exact hcont_at.continuousWithinAt
    exact continuousOn_const.add hcont_int
  have hψ_loc : ∀ z₀ ∈ ball (0 : ℂ) R,
      ψ =ᶠ[𝓝 z₀] fun z ↦ ψ z₀ + Complex.log (F₀ z / F₀ z₀) := by
    intro z₀ hz₀
    have hcont_rat : ContinuousAt (fun z ↦ F₀ z / F₀ z₀) z₀ :=
      ((hF₀.continuousOn z₀ hz₀).continuousAt (isOpen_ball.mem_nhds hz₀)).div_const (F₀ z₀)
    have h1_ball : {z : ℂ | ‖F₀ z / F₀ z₀ - 1‖ < 1} ∈ 𝓝 z₀ := by
      have hval : F₀ z₀ / F₀ z₀ - 1 = 0 := by rw [div_self (hF₀_ne z₀ hz₀), sub_self]
      have h0 : ‖F₀ z₀ / F₀ z₀ - 1‖ < 1 := by rw [hval, norm_zero]; exact zero_lt_one
      exact (hcont_rat.sub continuousAt_const).norm.eventually (gt_mem_nhds h0)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (isOpen_ball.mem_nhds hz₀) h1_ball)
    have hslit : ∀ z ∈ ball z₀ r, F₀ z / F₀ z₀ ∈ Complex.slitPlane := fun z hz ↦ by
      have hlt : ‖F₀ z / F₀ z₀ - 1‖ < 1 := (hr_sub hz).2
      have h1 : 1 - (1 - F₀ z / F₀ z₀) ∈ Complex.slitPlane :=
        one_sub_mem_slitPlane (by rwa [norm_sub_rev])
      simpa using h1
    let d : ℂ → ℂ := fun z ↦ ψ z - (ψ z₀ + Complex.log (F₀ z / F₀ z₀))
    have hd_cont : ContinuousOn d (ball z₀ r) := by
      have h1 : ContinuousOn ψ (ball z₀ r) := hψ_cont.mono fun z hz ↦ (hr_sub hz).1
      have h2 : ContinuousOn (fun z ↦ Complex.log (F₀ z / F₀ z₀)) (ball z₀ r) :=
        differentiableOn_clog_slitPlane.continuousOn.comp
          ((hF₀.continuousOn.mono fun w hw ↦ (hr_sub hw).1).div_const (F₀ z₀)) hslit
      exact h1.sub (continuousOn_const.add h2)
    have hd_exp : ∀ z ∈ ball z₀ r, cexp (d z) = 1 := fun z hz ↦ by
      have hball : z ∈ ball (0 : ℂ) R := (hr_sub hz).1
      have hne_rat : F₀ z / F₀ z₀ ≠ 0 := div_ne_zero (hF₀_ne z hball) (hF₀_ne z₀ hz₀)
      change cexp (ψ z - (ψ z₀ + Complex.log (F₀ z / F₀ z₀))) = 1
      rw [Complex.exp_sub, hexp_eq z hball, Complex.exp_add, hexp_eq z₀ hz₀,
        Complex.exp_log hne_rat, mul_div_cancel₀ _ (hF₀_ne z₀ hz₀), div_self (hF₀_ne z hball)]
    have hd_im : ∀ z ∈ ball z₀ r, ∃ k : ℤ, d z = (2 * Real.pi * Complex.I) * (k : ℂ) :=
      fun z hz ↦ by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hd_exp z hz)
      exact ⟨k, by rw [hk]; ring⟩
    have hd_zero : ∀ z ∈ ball z₀ r, d z = 0 := by
      let q : ℂ → ℝ := fun z ↦ (d z / (2 * Real.pi * Complex.I)).re
      have hq_cont : ContinuousOn q (ball z₀ r) :=
        (Complex.continuous_re.comp_continuousOn (hd_cont.div_const _))
      have hq_int : ∀ z ∈ ball z₀ r, ∃ k : ℤ, q z = (k : ℝ) := fun z hz ↦ by
        obtain ⟨k, hk⟩ := hd_im z hz
        refine ⟨k, ?_⟩
        have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        dsimp only [q]
        rw [hk, mul_div_cancel_left₀ _ h2piI, Complex.intCast_re]
      have hq_range : q '' ball z₀ r ⊆ Set.range ((↑) : ℤ → ℝ) := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨k, hk⟩ := hq_int z hz
        exact ⟨k, hk.symm⟩
      have hq_conn : IsPreconnected (q '' ball z₀ r) :=
        (convex_ball z₀ r).isPreconnected.image q hq_cont
      have hq0 : q z₀ = 0 := by
        dsimp only [q, d]
        rw [div_self (hF₀_ne z₀ hz₀), Complex.log_one, add_zero, sub_self, zero_div,
          Complex.zero_re]
      intro z hz
      have hqz : q z = 0 := by
        by_contra hne
        obtain ⟨k, hk⟩ := hq_int z hz
        have hk0 : k ≠ 0 := fun h0 ↦ hne (by rw [hk, h0, Int.cast_zero])
        have hmem0 : (0 : ℝ) ∈ q '' ball z₀ r := ⟨z₀, mem_ball_self hr_pos, hq0⟩
        have hmemk : (k : ℝ) ∈ q '' ball z₀ r := ⟨z, hz, hk⟩
        by_cases hpos : (0 : ℝ) < (k : ℝ)
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
            have hk_pos : (0 : ℤ) < k := by exact_mod_cast hpos
            have : (1 : ℤ) ≤ k := by omega
            exact_mod_cast this
          have hhalf : (1 / 2 : ℝ) ∈ q '' ball z₀ r :=
            hq_conn.Icc_subset hmem0 hmemk ⟨by norm_num, by linarith⟩
          obtain ⟨m, hm⟩ := hq_range hhalf
          have h2 : (2 * m : ℤ) = 1 := by
            have : ((2 * m : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
            exact_mod_cast this
          omega
        · have hk1 : (k : ℝ) ≤ -1 := by
            have hk_lt : (k : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hpos) (by exact_mod_cast hk0)
            have hk_neg : k < 0 := by exact_mod_cast hk_lt
            have : k ≤ -1 := by omega
            exact_mod_cast this
          have hhalf : (-1 / 2 : ℝ) ∈ q '' ball z₀ r :=
            hq_conn.Icc_subset hmemk hmem0 ⟨by linarith, by norm_num⟩
          obtain ⟨m, hm⟩ := hq_range hhalf
          have h2 : (2 * m : ℤ) = -1 := by
            have : ((2 * m : ℤ) : ℝ) = (-1 : ℝ) := by push_cast; linarith
            exact_mod_cast this
          omega
      obtain ⟨k, hk⟩ := hd_im z hz
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hk_eq : (k : ℝ) = 0 := by
        dsimp only [q] at hqz
        rw [hk, mul_div_cancel_left₀ _ h2piI, Complex.intCast_re] at hqz
        exact hqz
      have hk0 : k = 0 := by exact_mod_cast hk_eq
      rw [hk, hk0, Int.cast_zero, mul_zero]
    filter_upwards [ball_mem_nhds z₀ hr_pos] with z hz
    exact sub_eq_zero.mp (hd_zero z hz)
  have hψ_c1 : ContDiffOn ℝ 1 ψ (ball (0 : ℂ) R) := by
    intro z₀ hz₀
    have hslit : F₀ z₀ / F₀ z₀ ∈ Complex.slitPlane := by
      rw [div_self (hF₀_ne z₀ hz₀)]; exact Complex.one_mem_slitPlane
    have hlog_c1 : ContDiffAt ℝ 1 Complex.log (F₀ z₀ / F₀ z₀) :=
      (((differentiableOn_clog_slitPlane.contDiffOn Complex.isOpen_slitPlane)
        (F₀ z₀ / F₀ z₀) hslit).contDiffAt
        (Complex.isOpen_slitPlane.mem_nhds hslit)).restrict_scalars ℝ
    have hrat_c1 : ContDiffAt ℝ 1 (fun z ↦ F₀ z / F₀ z₀) z₀ := by
      have hF_at : ContDiffAt ℝ 1 F₀ z₀ := (hF₀ z₀ hz₀).contDiffAt (isOpen_ball.mem_nhds hz₀)
      simpa only [div_eq_mul_inv] using hF_at.mul contDiffAt_const
    have hcomp_c1 : ContDiffAt ℝ 1 (fun z ↦ Complex.log (F₀ z / F₀ z₀)) z₀ :=
      ContDiffAt.comp (g := Complex.log) (f := fun z ↦ F₀ z / F₀ z₀) z₀ hlog_c1 hrat_c1
    have hloc_c1 : ContDiffAt ℝ 1 (fun z ↦ ψ z₀ + Complex.log (F₀ z / F₀ z₀)) z₀ :=
      contDiffAt_const.add hcomp_c1
    exact (hloc_c1.congr_of_eventuallyEq (hψ_loc z₀ hz₀)).contDiffWithinAt
  have hψ_sym : ∀ z ∈ ball (0 : ℂ) R, conj (ψ (conj z)) = ψ z := by
    intro z hz
    have hcz : conj z ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_conj]; exact mem_ball_zero_iff.mp hz
    have hF0_real : conj (F₀ 0) = F₀ 0 := by simpa using hF₀_sym 0 (mem_ball_self hR)
    have hF0_eq : F₀ 0 = ((F₀ 0).re : ℂ) := by
      apply Complex.ext
      · simp
      · have := congrArg Complex.im hF0_real
        simp only [Complex.conj_im] at this
        simp only [Complex.ofReal_im]
        linarith
    have hlog0_sym : conj (Complex.log (F₀ 0)) = Complex.log (F₀ 0) := by
      rw [hF0_eq, ← Complex.ofReal_log hF₀_pos.le, Complex.conj_ofReal]
    have hfd_sym : ∀ t ∈ Icc (0 : ℝ) 1,
        conj (fderiv ℝ F₀ ((t : ℂ) * conj z) (conj z) / F₀ ((t : ℂ) * conj z)) =
          fderiv ℝ F₀ ((t : ℂ) * z) z / F₀ ((t : ℂ) * z) := by
      intro t ht
      have htz : (t : ℂ) * z ∈ ball (0 : ℂ) R := hmem_seg z hz t ht
      have hctz : conj ((t : ℂ) * z) = (t : ℂ) * conj z := by simp
      have hF_d : DifferentiableAt ℝ F₀ ((t : ℂ) * conj z) :=
        ((hF₀ _ (hmem_seg (conj z) hcz t ht)).contDiffAt
          (isOpen_ball.mem_nhds (hmem_seg (conj z) hcz t ht))).differentiableAt one_ne_zero
      have hF_d' : HasFDerivAt F₀ (fderiv ℝ F₀ ((t : ℂ) * conj z)) (conjCLM ((t : ℂ) * z)) := by
        simpa only [conjCLM_apply, hctz] using hF_d.hasFDerivAt
      have h1 : HasFDerivAt (fun w : ℂ ↦ conj (F₀ (conj w)))
          (conjCLM.comp ((fderiv ℝ F₀ ((t : ℂ) * conj z)).comp conjCLM)) ((t : ℂ) * z) :=
        conjCLM.hasFDerivAt.comp ((t : ℂ) * z) (hF_d'.comp ((t : ℂ) * z) conjCLM.hasFDerivAt)
      have hev : (fun w : ℂ ↦ conj (F₀ (conj w))) =ᶠ[𝓝 ((t : ℂ) * z)] F₀ := by
        filter_upwards [isOpen_ball.mem_nhds htz] with w hw
        exact hF₀_sym w hw
      have hfd_eq : fderiv ℝ F₀ ((t : ℂ) * z) =
          conjCLM.comp ((fderiv ℝ F₀ ((t : ℂ) * conj z)).comp conjCLM) :=
        (h1.congr_of_eventuallyEq hev.symm).fderiv
      have hnum : conj (fderiv ℝ F₀ ((t : ℂ) * conj z) (conj z)) =
          fderiv ℝ F₀ ((t : ℂ) * z) z := by
        rw [hfd_eq]; rfl
      have hden : conj (F₀ ((t : ℂ) * conj z)) = F₀ ((t : ℂ) * z) := by
        rw [← hctz]; exact hF₀_sym _ htz
      rw [map_div₀, hnum, hden]
    dsimp only [ψ]
    rw [map_add, hlog0_sym]
    congr 1
    have hconj_int : conj (∫ t in (0 : ℝ)..1,
        fderiv ℝ F₀ ((t : ℂ) * conj z) (conj z) / F₀ ((t : ℂ) * conj z)) =
        ∫ t in (0 : ℝ)..1,
          conj (fderiv ℝ F₀ ((t : ℂ) * conj z) (conj z) / F₀ ((t : ℂ) * conj z)) := by
      have hint : IntervalIntegrable
          (fun t : ℝ ↦ fderiv ℝ F₀ ((t : ℂ) * conj z) (conj z) / F₀ ((t : ℂ) * conj z))
          volume 0 1 := by
        have hmul_c : ContinuousOn (fun s : ℝ ↦ (s : ℂ) * conj z) (Icc (0 : ℝ) 1) :=
          (Complex.continuous_ofReal.mul continuous_const).continuousOn
        have hnum : ContinuousOn (fun s : ℝ ↦ fderiv ℝ F₀ ((s : ℂ) * conj z) (conj z))
            (Icc (0 : ℝ) 1) :=
          (ContinuousLinearMap.apply ℝ ℂ (conj z)).continuous.comp_continuousOn
            (hfd_cont.comp hmul_c (fun s hs ↦ hmem_seg (conj z) hcz s hs))
        have hden : ContinuousOn (fun s : ℝ ↦ F₀ ((s : ℂ) * conj z)) (Icc (0 : ℝ) 1) :=
          hF₀.continuousOn.comp hmul_c (fun s hs ↦ hmem_seg (conj z) hcz s hs)
        exact (hnum.div hden fun s hs ↦
          hF₀_ne _ (hmem_seg (conj z) hcz s hs)).intervalIntegrable_of_Icc zero_le_one
      simpa [conjCLM_apply] using (conjCLM.intervalIntegral_comp_comm hint).symm
    rw [hconj_int]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      exact hfd_sym t ht
  have hψ_dbar : ∀ z ∈ ball (0 : ℂ) R,
      TauCeti.conjWirtingerDeriv ψ z 1 = TauCeti.conjWirtingerDeriv F₀ z 1 / F₀ z := by
    intro z hz
    have hψ_d : DifferentiableAt ℝ ψ z :=
      ((hψ_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
    have hev : (fun w ↦ cexp (ψ w)) =ᶠ[𝓝 z] F₀ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hexp_eq w hw
    have hmul_eq : TauCeti.conjWirtingerDeriv F₀ z 1 =
        F₀ z * TauCeti.conjWirtingerDeriv ψ z 1 := by
      have h := conjWirtingerDeriv_cexp_comp hψ_d
      rw [hexp_eq z hz] at h
      have hfd_eq : fderiv ℝ (fun w ↦ cexp (ψ w)) z = fderiv ℝ F₀ z := hev.fderiv_eq
      have hcw_eq : TauCeti.conjWirtingerDeriv (fun w ↦ cexp (ψ w)) z 1 =
          TauCeti.conjWirtingerDeriv F₀ z 1 := by
        simp only [TauCeti.conjWirtingerDeriv_apply, hfd_eq]
      rw [← hcw_eq, h]
    rw [hmul_eq, mul_div_cancel_left₀ _ (hF₀_ne z hz)]
  exact ⟨ψ, hψ_c1, hexp_eq, hψ_sym, hψ_dbar⟩

/-- Explicit norm bound constant produced by `hasBoundedUnitBezoutSolution_of_smooth_log`. -/
def logBezoutBound (M₀ η B₁ : ℝ) (B₂ : ℝ≥0) : ℝ :=
  let M : ℝ := 3 * (max B₁ 0 / η) + (10 / Real.pi) * (η⁻¹ * (B₂ : ℝ)) * carlesonConstReal
  let E₁ : ℝ := Real.exp (max M₀ 0 + M)
  max E₁ (max (M * Real.exp M) ((1 + E₁) / η))

lemma logBezoutBound_nonneg (M₀ η B₁ : ℝ) (B₂ : ℝ≥0) : 0 ≤ logBezoutBound M₀ η B₁ B₂ := by
  dsimp only [logBezoutBound]
  exact le_trans (Real.exp_pos _).le (le_max_left _ _)

/-- **Logarithm-to-Bézout reduction**: given `SmoothWickData δ ε f₁ f₂` and a Schwarz-symmetric `C¹`
function `φ` on `ball 0 R'` (`1 < R'`) with `C¹` $\bar\partial$-derivative, bounded real part
`|(φ z).re| ≤ M₀` on `ball 0 1`, `f₁ z * exp (φ z) = 1` on `{‖f₂ z‖ < η}`, and Carleson
$\bar\partial \varphi$, there exists a bounded unit-Bézout solution in `HInftyRealSubalg` with
bound `logBezoutBound M₀ η B₁ B₂`. -/
theorem hasBoundedUnitBezoutSolution_of_smooth_log {δ ε R' η M₀ B₁ : ℝ} {B₂ : ℝ≥0}
    {f₁ f₂ φ : ℂ → ℂ} (h : SmoothWickData δ ε f₁ f₂)
    (hR' : 1 < R') (hη : 0 < η)
    (hφ_c1 : ContDiffOn ℝ 1 φ (ball (0 : ℂ) R'))
    (hφ_dbar_c1 : ContDiffOn ℝ 1 (fun z ↦ TauCeti.conjWirtingerDeriv φ z 1) (ball (0 : ℂ) R'))
    (hφ_sym : ∀ z ∈ ball (0 : ℂ) R', conj (φ (conj z)) = φ z)
    (hφ_re : ∀ z ∈ ball (0 : ℂ) 1, |(φ z).re| ≤ M₀)
    (hφ_match : ∀ z ∈ ball (0 : ℂ) R', ‖f₂ z‖ < η → f₁ z * cexp (φ z) = 1)
    (hφ_pt : ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖) * ‖TauCeti.conjWirtingerDeriv φ z 1‖ ≤ B₁)
    (hφ_carl : IsDiscCarlesonWith B₂
      ((ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal ‖TauCeti.conjWirtingerDeriv φ z 1‖))) :
    Ring.HasBoundedUnitBezoutSolution (logBezoutBound M₀ η B₁ B₂) h.toLeft h.toRight := by
  rcases h with ⟨R, hR, hdiff₁, hdiff₂, hsym₁, hsym₂, hbd₁, hbd₂, hlow, hnz, hsign⟩
  set R₀ : ℝ := min R R'
  have hR₀ : 1 < R₀ := lt_min hR hR'
  have hsubR : ball (0 : ℂ) R₀ ⊆ ball (0 : ℂ) R := ball_subset_ball (min_le_left _ _)
  have hsubR' : ball (0 : ℂ) R₀ ⊆ ball (0 : ℂ) R' := ball_subset_ball (min_le_right _ _)
  have hsub1 : ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) R₀ := ball_subset_ball hR₀.le
  let U : Set ℂ := {z ∈ ball (0 : ℂ) R₀ | ‖f₂ z‖ < η}
  have hU_open : IsOpen U :=
    (hdiff₂.mono hsubR).continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Iio
  have hφ_dbar_U : ∀ z ∈ U, TauCeti.conjWirtingerDeriv φ z 1 = 0 :=
    conjWirtingerDeriv_eq_zero_of_mul_exp_eq_one hU_open
      (hdiff₁.mono (fun z hz ↦ hsubR hz.1)) (hφ_c1.mono (fun z hz ↦ hsubR' hz.1))
      (fun z hz ↦ hφ_match z (hsubR' hz.1) hz.2)
  let μ : ℂ → ℂ := fun z ↦
    if f₂ z = 0 then 0 else TauCeti.conjWirtingerDeriv φ z 1 / f₂ z
  have hμ_zero_U : ∀ z ∈ U, μ z = 0 := fun z hz ↦ by
    dsimp only [μ]
    split_ifs with h0
    · rfl
    · rw [hφ_dbar_U z hz, zero_div]
  have hf₂_mul_μ : ∀ z ∈ ball (0 : ℂ) R₀, f₂ z * μ z = TauCeti.conjWirtingerDeriv φ z 1 := by
    intro z hz
    dsimp only [μ]
    split_ifs with h0
    · have hzU : z ∈ U := ⟨hz, by rw [h0, norm_zero]; exact hη⟩
      rw [h0, zero_mul, hφ_dbar_U z hzU]
    · exact mul_div_cancel₀ _ h0
  have hμ_c1 : ContDiffOn ℝ 1 μ (ball (0 : ℂ) R₀) := by
    intro z hz
    by_cases h0 : f₂ z = 0
    · have hzU : z ∈ U := ⟨hz, by rw [h0, norm_zero]; exact hη⟩
      have hev : μ =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hU_open.mem_nhds hzU] with w hw
        exact hμ_zero_U w hw
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hV_open : IsOpen {w ∈ ball (0 : ℂ) R₀ | f₂ w ≠ 0} :=
        (hdiff₂.mono hsubR).continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ne
      have hev : μ =ᶠ[𝓝 z] fun w ↦ TauCeti.conjWirtingerDeriv φ w 1 * (f₂ w)⁻¹ := by
        filter_upwards [hV_open.mem_nhds ⟨hz, h0⟩] with w hw
        simp [μ, hw.2, div_eq_mul_inv]
      have hnum : ContDiffAt ℝ 1 (fun w ↦ TauCeti.conjWirtingerDeriv φ w 1) z :=
        (hφ_dbar_c1 z (hsubR' hz)).contDiffAt (isOpen_ball.mem_nhds (hsubR' hz))
      have hden : ContDiffAt ℝ 1 f₂ z :=
        (((hdiff₂.mono hsubR).contDiffOn isOpen_ball z hz).contDiffAt
          (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
      exact ((hnum.mul (hden.inv h0)).congr_of_eventuallyEq hev).contDiffWithinAt
  have hμ_sym : ∀ z ∈ ball (0 : ℂ) 1, conj (μ (conj z)) = μ z := by
    intro z hz
    have hzR₀ : z ∈ ball (0 : ℂ) R₀ := hsub1 hz
    have hczR₀ : conj z ∈ ball (0 : ℂ) R₀ := by
      rw [mem_ball_zero_iff, norm_conj]; exact mem_ball_zero_iff.mp hzR₀
    have hczR' : conj z ∈ ball (0 : ℂ) R' := hsubR' hczR₀
    have hf₂_sym : conj (f₂ (conj z)) = f₂ z := hsym₂ z (hsubR hzR₀)
    have hφ_d_cz : DifferentiableAt ℝ φ (conj z) :=
      ((hφ_c1 (conj z) hczR').contDiffAt (isOpen_ball.mem_nhds hczR')).differentiableAt one_ne_zero
    have hev_φ : (fun w ↦ conj (φ (conj w))) =ᶠ[𝓝 z] φ := by
      filter_upwards [isOpen_ball.mem_nhds (hsubR' hzR₀)] with w hw
      exact hφ_sym w hw
    have hdbar_sym : conj (TauCeti.conjWirtingerDeriv φ (conj z) 1) =
        TauCeti.conjWirtingerDeriv φ z 1 := by
      rw [← conjWirtingerDeriv_schwarzSymm hφ_d_cz]
      simp only [TauCeti.conjWirtingerDeriv_apply, hev_φ.fderiv_eq]
    dsimp only [μ]
    by_cases h0 : f₂ z = 0
    · have hc0 : f₂ (conj z) = 0 := by
        have := congrArg conj hf₂_sym; simpa [h0] using this
      simp [h0, hc0]
    · have hc0 : f₂ (conj z) ≠ 0 := fun hc ↦ h0 (by rw [← hf₂_sym, hc, map_zero])
      simp only [hc0, h0, ↓reduceIte, map_div₀, hdbar_sym, hf₂_sym]
  have hμ_le_div : ∀ z ∈ ball (0 : ℂ) 1,
      ‖μ z‖ ≤ η⁻¹ * ‖TauCeti.conjWirtingerDeriv φ z 1‖ := fun z hz ↦ by
    by_cases hlt : ‖f₂ z‖ < η
    · rw [hμ_zero_U z ⟨hsub1 hz, hlt⟩, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hη.le) (norm_nonneg _)
    · push Not at hlt
      have hne : f₂ z ≠ 0 := norm_pos_iff.mp (hη.trans_le hlt)
      have hμ_eq : μ z = TauCeti.conjWirtingerDeriv φ z 1 / f₂ z := by simp [μ, hne]
      rw [hμ_eq, norm_div, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hη hlt) (norm_nonneg _)
  have hμ_pt : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖) * ‖μ z‖ ≤ max B₁ 0 / η := fun z hz ↦ by
    have h1z : 0 ≤ 1 - ‖z‖ := sub_nonneg.mpr (mem_ball_zero_iff.mp hz).le
    calc (1 - ‖z‖) * ‖μ z‖
        ≤ (1 - ‖z‖) * (η⁻¹ * ‖TauCeti.conjWirtingerDeriv φ z 1‖) :=
          mul_le_mul_of_nonneg_left (hμ_le_div z hz) h1z
      _ = η⁻¹ * ((1 - ‖z‖) * ‖TauCeti.conjWirtingerDeriv φ z 1‖) := by ring
      _ ≤ η⁻¹ * max B₁ 0 :=
          mul_le_mul_of_nonneg_left ((hφ_pt z hz).trans (le_max_left _ _)) (inv_nonneg.mpr hη.le)
      _ = max B₁ 0 / η := by rw [div_eq_inv_mul]
  let cη : ℝ≥0 := ⟨η⁻¹, inv_nonneg.mpr hη.le⟩
  have hμ_carl : IsDiscCarlesonWith (cη * B₂)
      ((ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal ‖μ z‖)) := by
    refine isDiscCarlesonWith_of_le_mul hφ_carl fun z ↦ ?_
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp only [indicator_of_mem hz]
      have hcη : (cη : ℝ≥0∞) = ENNReal.ofReal η⁻¹ := by
        rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hη.le)]; rfl
      rw [hcη, ← ENNReal.ofReal_mul (inv_nonneg.mpr hη.le)]
      exact ENNReal.ofReal_le_ofReal (hμ_le_div z hz)
    · simp [indicator_of_notMem hz]
  obtain ⟨b, hb_c1, hb_dbar, hb_sym, hb_bd⟩ :=
    exists_schwarz_dbar_solution_of_carleson hR₀ hμ_c1 hμ_sym hμ_pt hμ_carl
  set M : ℝ := 3 * (max B₁ 0 / η) + (10 / Real.pi) * (η⁻¹ * (B₂ : ℝ)) * carlesonConstReal
  have hM_nonneg : 0 ≤ M := by
    dsimp only [M]
    have h1 : 0 ≤ 3 * (max B₁ 0 / η) := by
      have : 0 ≤ max B₁ 0 := le_max_right _ _
      positivity
    have h2 : 0 ≤ (10 / Real.pi) * (η⁻¹ * (B₂ : ℝ)) * carlesonConstReal :=
      mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr hη.le) B₂.2))
        carlesonConstReal_nonneg
    linarith
  have hb_bd' : ∀ z ∈ ball (0 : ℂ) 1, ‖b z‖ ≤ M := fun z hz ↦ by
    have hcoe : ((cη * B₂ : ℝ≥0) : ℝ) = η⁻¹ * (B₂ : ℝ) := by
      rw [NNReal.coe_mul]; rfl
    have h1 := hb_bd z hz
    rwa [hcoe] at h1
  let ψ : ℂ → ℂ := fun z ↦ φ z - f₂ z * b z
  have hψ_holo : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) := by
    intro z hz
    have hφ_d : DifferentiableAt ℝ φ z :=
      ((hφ_c1 z (hsubR' (hsub1 hz))).contDiffAt
        (isOpen_ball.mem_nhds (hsubR' (hsub1 hz)))).differentiableAt one_ne_zero
    have hf₂_h : DifferentiableAt ℂ f₂ z :=
      hdiff₂.differentiableAt (isOpen_ball.mem_nhds (hsubR (hsub1 hz)))
    have hb_d : DifferentiableAt ℝ b z :=
      ((hb_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
    have hψ_d : DifferentiableAt ℝ ψ z := hφ_d.sub ((hf₂_h.restrictScalars ℝ).mul hb_d)
    have h0 : TauCeti.conjWirtingerDeriv ψ z 1 = 0 := by
      have hsub := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1)
        (TauCeti.conjWirtingerDeriv_sub hφ_d ((hf₂_h.restrictScalars ℝ).mul hb_d))
      have hmul := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1)
        (TauCeti.conjWirtingerDeriv_fun_mul (hf₂_h.restrictScalars ℝ) hb_d)
      have hf₂_0 : TauCeti.conjWirtingerDeriv f₂ z 1 = 0 :=
        congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) hf₂_h.conjWirtingerDeriv_eq_zero
      change TauCeti.conjWirtingerDeriv (φ - f₂ * b) z 1 = 0
      rw [hsub, FunLike.coe_sub, Pi.sub_apply]
      change TauCeti.conjWirtingerDeriv φ z 1 -
        TauCeti.conjWirtingerDeriv (fun w ↦ f₂ w * b w) z 1 = 0
      rw [hmul, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hf₂_0, hb_dbar z hz,
        hf₂_mul_μ z (hsub1 hz)]
      ring
    exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hψ_d).mpr
      h0).differentiableWithinAt
  have hψ_sym : ∀ z ∈ ball (0 : ℂ) 1, conj (ψ (conj z)) = ψ z := fun z hz ↦ by
    dsimp only [ψ]
    rw [map_sub, map_mul, hφ_sym z (hsubR' (hsub1 hz)), hsym₂ z (hsubR (hsub1 hz)), hb_sym z hz]
  have hψ_re : ∀ z ∈ ball (0 : ℂ) 1, |(ψ z).re| ≤ max M₀ 0 + M := fun z hz ↦ by
    have h1 : |(φ z).re| ≤ max M₀ 0 := (hφ_re z hz).trans (le_max_left _ _)
    have h2 : |(f₂ z * b z).re| ≤ M := by
      calc |(f₂ z * b z).re| ≤ ‖f₂ z * b z‖ := Complex.abs_re_le_norm _
        _ = ‖f₂ z‖ * ‖b z‖ := norm_mul _ _
        _ ≤ 1 * M := mul_le_mul (hbd₂ z (ball_subset_closedBall hz)) (hb_bd' z hz)
            (norm_nonneg _) zero_le_one
        _ = M := one_mul _
    dsimp only [ψ]
    rw [Complex.sub_re]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  set E₁ : ℝ := Real.exp (max M₀ 0 + M)
  let g₁val : HInftyRealSubalg :=
    mkHInftyReal (fun z hz ↦ (hψ_holo z hz).cexp)
      (fun z hz ↦ by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hψ_re z hz)))
      (fun z hz ↦ by rw [← Complex.exp_conj, hψ_sym z hz])
  let g₁inv : HInftyRealSubalg :=
    mkHInftyReal (fun z hz ↦ (hψ_holo z hz).neg.cexp)
      (fun z hz ↦ by
        change ‖cexp (-(ψ z))‖ ≤ E₁
        rw [Complex.norm_exp, Complex.neg_re]
        exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hψ_re z hz)))
      (fun z hz ↦ by
        change conj (cexp (-(ψ (conj z)))) = cexp (-(ψ z))
        rw [← Complex.exp_conj, map_neg, hψ_sym z hz])
  have hg₁_mul : g₁val * g₁inv = 1 := by
    apply Subtype.ext; apply Subtype.ext; ext z
    change cexp (ψ z.1) * cexp (-(ψ z.1)) = 1
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  let g₁ : HInftyRealSubalgˣ :=
    { val := g₁val
      inv := g₁inv
      val_inv := hg₁_mul
      inv_val := by rw [mul_comm]; exact hg₁_mul }
  let g₂fun : ℂ → ℂ := fun z ↦
    if f₂ z = 0 then b z else (1 - f₁ z * cexp (ψ z)) / f₂ z
  have hg₂_eq_U : ∀ z ∈ ball (0 : ℂ) 1 ∩ U, g₂fun z = b z * expRem (f₂ z * b z) := by
    intro z ⟨_, hzU⟩
    have hmatch := hφ_match z (hsubR' hzU.1) hzU.2
    have hprod_eq : f₁ z * cexp (ψ z) = cexp (-(f₂ z * b z)) := by
      dsimp only [ψ]
      rw [Complex.exp_sub, div_eq_mul_inv, ← mul_assoc, hmatch, one_mul, ← Complex.exp_neg]
    dsimp only [g₂fun]
    split_ifs with h0
    · simp [h0, expRem]
    · rw [hprod_eq]
      by_cases hb0 : b z = 0
      · simp [hb0]
      · have hprod_ne : f₂ z * b z ≠ 0 := mul_ne_zero h0 hb0
        simp only [expRem, hprod_ne, ↓reduceIte]
        field_simp [h0, hb0]
  have hb_holo_U : DifferentiableOn ℂ b (ball (0 : ℂ) 1 ∩ U) := by
    intro z ⟨hz1, hzU⟩
    have hb_d : DifferentiableAt ℝ b z :=
      ((hb_c1 z hz1).contDiffAt (isOpen_ball.mem_nhds hz1)).differentiableAt one_ne_zero
    have h0 : TauCeti.conjWirtingerDeriv b z 1 = 0 := by
      rw [hb_dbar z hz1, hμ_zero_U z hzU]
    exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hb_d).mpr
      h0).differentiableWithinAt
  have hg₂_holo : DifferentiableOn ℂ g₂fun (ball (0 : ℂ) 1) := by
    intro z hz
    by_cases h0 : f₂ z = 0
    · have hzU : z ∈ ball (0 : ℂ) 1 ∩ U := ⟨hz, hsub1 hz, by rw [h0, norm_zero]; exact hη⟩
      have hev : g₂fun =ᶠ[𝓝 z] fun w ↦ b w * expRem (f₂ w * b w) := by
        filter_upwards [(isOpen_ball.inter hU_open).mem_nhds hzU] with w hw
        exact hg₂_eq_U w hw
      have hb_at : DifferentiableAt ℂ b z :=
        hb_holo_U.differentiableAt ((isOpen_ball.inter hU_open).mem_nhds hzU)
      have hf₂_at : DifferentiableAt ℂ f₂ z :=
        hdiff₂.differentiableAt (isOpen_ball.mem_nhds (hsubR (hsub1 hz)))
      have hd : DifferentiableAt ℂ (fun w ↦ b w * expRem (f₂ w * b w)) z :=
        hb_at.mul (differentiable_expRem.differentiableAt.comp z (hf₂_at.mul hb_at))
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hV_open : IsOpen {w ∈ ball (0 : ℂ) 1 | f₂ w ≠ 0} :=
        (hdiff₂.mono (hsub1.trans hsubR)).continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ne
      have hev : g₂fun =ᶠ[𝓝 z] fun w ↦ (1 - f₁ w * cexp (ψ w)) / f₂ w := by
        filter_upwards [hV_open.mem_nhds ⟨hz, h0⟩] with w hw
        simp [g₂fun, hw.2]
      have hf₁_at : DifferentiableAt ℂ f₁ z :=
        hdiff₁.differentiableAt (isOpen_ball.mem_nhds (hsubR (hsub1 hz)))
      have hf₂_at : DifferentiableAt ℂ f₂ z :=
        hdiff₂.differentiableAt (isOpen_ball.mem_nhds (hsubR (hsub1 hz)))
      have hψ_at : DifferentiableAt ℂ ψ z := hψ_holo.differentiableAt (isOpen_ball.mem_nhds hz)
      have hd : DifferentiableAt ℂ (fun w ↦ (1 - f₁ w * cexp (ψ w)) / f₂ w) z :=
        ((differentiableAt_const 1).sub (hf₁_at.mul hψ_at.cexp)).div hf₂_at h0
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  have hg₂_bd : ∀ z ∈ ball (0 : ℂ) 1,
      ‖g₂fun z‖ ≤ max (M * Real.exp M) ((1 + E₁) / η) := by
    intro z hz
    by_cases hlt : ‖f₂ z‖ < η
    · rw [hg₂_eq_U z ⟨hz, hsub1 hz, hlt⟩, norm_mul]
      refine le_trans ?_ (le_max_left _ _)
      have hfb : ‖f₂ z * b z‖ ≤ M := by
        rw [norm_mul]
        calc ‖f₂ z‖ * ‖b z‖ ≤ 1 * M :=
              mul_le_mul (hbd₂ z (ball_subset_closedBall hz)) (hb_bd' z hz)
                (norm_nonneg _) zero_le_one
          _ = M := one_mul _
      exact mul_le_mul (hb_bd' z hz)
        ((norm_expRem_le _).trans (Real.exp_le_exp.mpr hfb))
        (norm_nonneg _) hM_nonneg
    · push Not at hlt
      have hne : f₂ z ≠ 0 := norm_pos_iff.mp (hη.trans_le hlt)
      refine le_trans ?_ (le_max_right _ _)
      have hg2_eq : g₂fun z = (1 - f₁ z * cexp (ψ z)) / f₂ z := by simp [g₂fun, hne]
      rw [hg2_eq, norm_div]
      have hnum : ‖1 - f₁ z * cexp (ψ z)‖ ≤ 1 + E₁ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, Complex.norm_exp]
        have he : Real.exp (ψ z).re ≤ E₁ :=
          Real.exp_le_exp.mpr ((le_abs_self _).trans (hψ_re z hz))
        have hmul : ‖f₁ z‖ * Real.exp (ψ z).re ≤ 1 * E₁ :=
          mul_le_mul (hbd₁ z (ball_subset_closedBall hz)) he (Real.exp_pos _).le zero_le_one
        linarith
      exact div_le_div₀ (by positivity) hnum hη hlt
  have hg₂_sym : ∀ z ∈ ball (0 : ℂ) 1, conj (g₂fun (conj z)) = g₂fun z := by
    intro z hz
    have hf₂_sym : conj (f₂ (conj z)) = f₂ z := hsym₂ z (hsubR (hsub1 hz))
    dsimp only [g₂fun]
    by_cases h0 : f₂ z = 0
    · have hc0 : f₂ (conj z) = 0 := by
        have := congrArg conj hf₂_sym; simpa [h0] using this
      simp [h0, hc0, hb_sym z hz]
    · have hc0 : f₂ (conj z) ≠ 0 := fun hc ↦ h0 (by rw [← hf₂_sym, hc, map_zero])
      simp only [hc0, h0, ↓reduceIte, map_div₀, map_sub, map_one, map_mul,
        hsym₁ z (hsubR (hsub1 hz)), ← Complex.exp_conj, hψ_sym z hz, hf₂_sym]
  let g₂ : HInftyRealSubalg := mkHInftyReal hg₂_holo hg₂_bd hg₂_sym
  have hbd_eq : logBezoutBound M₀ η B₁ B₂ = max E₁ (max (M * Real.exp M) ((1 + E₁) / η)) := rfl
  refine ⟨g₁, g₂, ?_, ?_, ?_, ?_⟩
  · rw [hbd_eq]
    change ‖g₁val‖ ≤ max E₁ (max (M * Real.exp M) ((1 + E₁) / η))
    exact (norm_mkHInftyReal_le (Real.exp_pos _).le _ _ _).trans (le_max_left _ _)
  · rw [hbd_eq]
    change ‖g₁inv‖ ≤ max E₁ (max (M * Real.exp M) ((1 + E₁) / η))
    exact (norm_mkHInftyReal_le (Real.exp_pos _).le _ _ _).trans (le_max_left _ _)
  · rw [hbd_eq]
    exact (norm_mkHInftyReal_le
      (le_trans (mul_nonneg hM_nonneg (Real.exp_pos _).le) (le_max_left _ _)) _ _ _).trans
      (le_max_right _ _)
  · apply Subtype.ext; apply Subtype.ext; ext z
    change f₁ z.1 * cexp (ψ z.1) + f₂ z.1 * g₂fun z.1 = 1
    by_cases h0 : f₂ z.1 = 0
    · have hmatch := hφ_match z.1 (hsubR' (hsub1 z.2)) (by rw [h0, norm_zero]; exact hη)
      simp only [ψ, h0, zero_mul, sub_zero, add_zero, hmatch]
    · simp only [g₂fun, h0, ↓reduceIte, mul_div_cancel₀ _ h0, add_sub_cancel]

/-- **Nonvanishing $C^2$ function to Bézout reduction**: given `SmoothWickData δ ε f₁ f₂` and a
Schwarz-symmetric `C²` function `F₀` on `ball 0 R'` (`1 < R'`) bounded above and below by
`c₀ ≤ ‖F₀ z‖ ≤ C₀` (`0 < c₀`, `0 < C₀`), positive at `0`, agreeing with `f₁` on `{‖f₂ z‖ < η}`,
and with Carleson $\bar\partial F₀$, there exists a bounded unit-Bézout solution in
`HInftyRealSubalg` with bound depending only on `c₀, C₀, η, B₁, B₂`. -/
theorem hasBoundedUnitBezoutSolution_of_smooth_nonvanishing
    {δ ε R' η c₀ C₀ B₁ : ℝ} {B₂ : ℝ≥0} {f₁ f₂ F₀ : ℂ → ℂ}
    (h : SmoothWickData δ ε f₁ f₂)
    (hR' : 1 < R') (hη : 0 < η) (hc₀ : 0 < c₀)
    (hF₀_c2 : ContDiffOn ℝ 2 F₀ (ball (0 : ℂ) R'))
    (hF₀_sym : ∀ z ∈ ball (0 : ℂ) R', conj (F₀ (conj z)) = F₀ z)
    (hF₀_low : ∀ z ∈ ball (0 : ℂ) R', c₀ ≤ ‖F₀ z‖)
    (hF₀_up : ∀ z ∈ ball (0 : ℂ) 1, ‖F₀ z‖ ≤ C₀)
    (hF₀_pos : 0 < (F₀ 0).re)
    (hF₀_match : ∀ z ∈ ball (0 : ℂ) R', ‖f₂ z‖ < η → F₀ z = f₁ z)
    (hF₀_pt : ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖) * ‖TauCeti.conjWirtingerDeriv F₀ z 1‖ ≤ B₁)
    (hF₀_carl : IsDiscCarlesonWith B₂
      ((ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal ‖TauCeti.conjWirtingerDeriv F₀ z 1‖))) :
    Ring.HasBoundedUnitBezoutSolution
      (logBezoutBound (max (Real.log C₀) (Real.log c₀⁻¹)) η (max B₁ 0 / c₀)
        (⟨c₀⁻¹, inv_nonneg.mpr hc₀.le⟩ * B₂)) h.toLeft h.toRight := by
  have hF₀_ne : ∀ z ∈ ball (0 : ℂ) R', F₀ z ≠ 0 :=
    fun z hz ↦ norm_pos_iff.mp (hc₀.trans_le (hF₀_low z hz))
  have hF₀_c1 : ContDiffOn ℝ 1 F₀ (ball (0 : ℂ) R') :=
    hF₀_c2.of_le (by norm_num)
  obtain ⟨ψ, hψ_c1, hψ_exp, hψ_sym, hψ_dbar⟩ :=
    exists_c1_schwarz_log_ball (zero_lt_one.trans hR') hF₀_c1 hF₀_ne hF₀_sym hF₀_pos
  let φ : ℂ → ℂ := fun z ↦ -ψ z
  have hφ_c1 : ContDiffOn ℝ 1 φ (ball (0 : ℂ) R') := hψ_c1.neg
  have hφ_dbar_eq : ∀ z ∈ ball (0 : ℂ) R',
      TauCeti.conjWirtingerDeriv φ z 1 = -(TauCeti.conjWirtingerDeriv F₀ z 1 / F₀ z) := by
    intro z hz
    rw [conjWirtingerDeriv_neg_apply_one, hψ_dbar z hz]
  have hF₀_dbar_c1 : ContDiffOn ℝ 1 (fun z ↦ TauCeti.conjWirtingerDeriv F₀ z 1)
      (ball (0 : ℂ) R') := by
    have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ F₀) (ball (0 : ℂ) R') :=
      (hF₀_c2.fderivWithin isOpen_ball.uniqueDiffOn (by norm_num)).congr
        fun z hz ↦ (fderivWithin_of_isOpen isOpen_ball hz).symm
    have h1 : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ F₀ z 1) (ball (0 : ℂ) R') :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.contDiffOn.comp hfd_c1 (mapsTo_univ _ _)
    have hI : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ F₀ z Complex.I) (ball (0 : ℂ) R') :=
      (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.contDiffOn.comp hfd_c1 (mapsTo_univ _ _)
    have heq : EqOn (fun z ↦ TauCeti.conjWirtingerDeriv F₀ z 1)
        (fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ F₀ z 1 + Complex.I * fderiv ℝ F₀ z Complex.I))
        (ball (0 : ℂ) R') := fun z _ ↦ by
      dsimp only
      rw [TauCeti.conjWirtingerDeriv_apply]
      simp only [smul_eq_mul, mul_one]
    exact (contDiffOn_const.mul (h1.add (contDiffOn_const.mul hI))).congr heq
  have hφ_dbar_c1 : ContDiffOn ℝ 1 (fun z ↦ TauCeti.conjWirtingerDeriv φ z 1)
      (ball (0 : ℂ) R') :=
    ((hF₀_dbar_c1.mul (hF₀_c1.inv hF₀_ne)).neg).congr fun z hz ↦ by
      rw [hφ_dbar_eq z hz, div_eq_mul_inv]
      rfl
  have hφ_sym : ∀ z ∈ ball (0 : ℂ) R', conj (φ (conj z)) = φ z := fun z hz ↦ by
    simp [φ, hψ_sym z hz]
  set M₀ : ℝ := max (Real.log C₀) (Real.log c₀⁻¹)
  have hφ_re : ∀ z ∈ ball (0 : ℂ) 1, |(φ z).re| ≤ M₀ := fun z hz ↦ by
    have hz' : z ∈ ball (0 : ℂ) R' := ball_subset_ball hR'.le hz
    have hnorm : Real.exp (ψ z).re = ‖F₀ z‖ := by rw [← Complex.norm_exp, hψ_exp z hz']
    have hlog_eq : (ψ z).re = Real.log ‖F₀ z‖ := by rw [← hnorm, Real.log_exp]
    have hup : (ψ z).re ≤ Real.log C₀ := by
      rw [hlog_eq]
      exact Real.log_le_log (hc₀.trans_le (hF₀_low z hz')) (hF₀_up z hz)
    have hlow' : -Real.log c₀⁻¹ ≤ (ψ z).re := by
      rw [hlog_eq, Real.log_inv, neg_neg]
      exact Real.log_le_log hc₀ (hF₀_low z hz')
    dsimp only [φ]
    rw [Complex.neg_re, abs_neg, abs_le]
    exact ⟨by linarith [le_max_right (Real.log C₀) (Real.log c₀⁻¹)],
      hup.trans (le_max_left _ _)⟩
  have hφ_match : ∀ z ∈ ball (0 : ℂ) R', ‖f₂ z‖ < η → f₁ z * cexp (φ z) = 1 := fun z hz hlt ↦ by
    dsimp only [φ]
    rw [← hF₀_match z hz hlt, Complex.exp_neg, hψ_exp z hz, mul_inv_cancel₀ (hF₀_ne z hz)]
  have hφ_pt : ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖) * ‖TauCeti.conjWirtingerDeriv φ z 1‖ ≤ max B₁ 0 / c₀ := fun z hz ↦ by
    have hz' : z ∈ ball (0 : ℂ) R' := ball_subset_ball hR'.le hz
    rw [hφ_dbar_eq z hz', norm_neg, norm_div]
    calc (1 - ‖z‖) * (‖TauCeti.conjWirtingerDeriv F₀ z 1‖ / ‖F₀ z‖)
        = ((1 - ‖z‖) * ‖TauCeti.conjWirtingerDeriv F₀ z 1‖) / ‖F₀ z‖ := by ring
      _ ≤ max B₁ 0 / c₀ :=
          div_le_div₀ (le_max_right _ _) ((hF₀_pt z hz).trans (le_max_left _ _)) hc₀ (hF₀_low z hz')
  let c₀Inv : ℝ≥0 := ⟨c₀⁻¹, inv_nonneg.mpr hc₀.le⟩
  have hφ_carl : IsDiscCarlesonWith (c₀Inv * B₂)
      ((ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal ‖TauCeti.conjWirtingerDeriv φ z 1‖)) := by
    refine isDiscCarlesonWith_of_le_mul hF₀_carl fun z ↦ ?_
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · have hz' : z ∈ ball (0 : ℂ) R' := ball_subset_ball hR'.le hz
      simp only [indicator_of_mem hz]
      have hc : (c₀Inv : ℝ≥0∞) = ENNReal.ofReal c₀⁻¹ := by
        rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hc₀.le)]; rfl
      rw [hc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₀.le)]
      apply ENNReal.ofReal_le_ofReal
      rw [hφ_dbar_eq z hz', norm_neg, norm_div, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₀ (hF₀_low z hz')) (norm_nonneg _)
    · simp [indicator_of_notMem hz]
  exact hasBoundedUnitBezoutSolution_of_smooth_log h hR' hη hφ_c1 hφ_dbar_c1 hφ_sym hφ_re
    hφ_match hφ_pt hφ_carl

end Complex.WickReduce
