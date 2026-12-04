/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.CalderonZygmund

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence

/-!
# Duong–McIntosh Semigroup Hörmander Exterior-Ball `L¹` Estimate

This file establishes the Duong–McIntosh semigroup Hörmander exterior-ball `L¹` estimate for the
spectral multiplier `m(A) = spectralMultiplierOnPos E m` on a space of homogeneous type
`(Y, dist, μ)` satisfying polynomial volume doubling `(D)`, upper Gaussian heat kernel bounds
`(UG)`, and the scale-invariant Plancherel condition `(P_q)`: for `β > d / 2`, there exists
`C_DM > 0` depending only on `(d, C_d, C, c, C_P, q, β)` such that for every measurable
`m : ℝ → ℂ` satisfying `(S_q)`, every ball `ball y r` (`r > 0`), and every `b : Lp ℂ 2 μ`
vanishing a.e. outside `ball y r`,
`∫⁻ x in (ball y (2 * r))ᶜ, ‖m(A) (b - P_{r²} b) x‖ₑ ∂μ ≤ C_DM · M · ∫⁻ z, ‖b z‖ₑ ∂μ`.

## Main declarations

* `MeasureTheory.semigroupOp_integral_eq_heatMultiplierKernel_ae`: kernel representation of
  `semigroupOp E (t : ℂ) (E.integral m f)` via `heatMultiplierKernel E P R m t`.
* `MeasureTheory.exists_setLIntegral_integral_sub_semigroupOp_le`: single-scale Duong–McIntosh
  exterior-ball `L¹` bound for bounded Borel multipliers supported in `[R / 2, 2 R]`.
* `MeasureTheory.exists_setLIntegral_spectralMultiplierOnPos_sub_semigroupOp_le`: global
  Duong–McIntosh semigroup Hörmander exterior-ball `L¹` estimate under `(S_q)` (`β > d / 2`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Real InnerProductSpace ComplexConjugate
open MeasureTheory Metric Set Filter Topology Real TemperedDistribution TauCeti
open PaperLib.Spectral PaperLib.MeasureTheory

namespace MeasureTheory

/-! ### 1. Kernel Representation for `P_t m(A)` and Single-Scale Exterior-Ball Estimate -/

section DuongMcIntosh

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Kernel representation of `semigroupOp E (t : ℂ) (E.integral m f)` for `t ≥ 0` and bounded
Borel `m` supported in `[R / 2, 2 R]`:
`(P_t m(A) f)(x) = ∫ heatMultiplierKernel E P R m t x y * f y ∂μ` for `μ`-a.e. `x`. -/
theorem semigroupOp_integral_eq_heatMultiplierKernel_ae
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : 0 ≤ t)
    (m : BoundedBorelFunction ℝ) (hm : ∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0)
    (f : Lp ℂ 2 μ) :
    (semigroupOp E (t : ℂ) (E.integral m f) : Y → ℂ) =ᵐ[μ]
      fun x ↦ ∫ y, heatMultiplierKernel E P R m t x y * (f : Y → ℂ) y ∂μ := by
  have hsR : 0 < 1 / (2 * R) := by positivity
  have hsR_re : (0 : ℝ) ≤ ((1 / (2 * R) : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have ht_re : (0 : ℝ) ≤ (t : ℂ).re := by rw [Complex.ofReal_re]; exact ht
  have hsym_m : semigroupSymbol ((1 / (2 * R) : ℝ) : ℂ) *
      (semigroupSymbol (t : ℂ) * multiplierDampSymbol R 1 m) *
      semigroupSymbol ((1 / (2 * R) : ℝ) : ℂ) = semigroupSymbol (t : ℂ) * m := by
    ext lam
    simp only [BoundedBorelFunction.mul_apply, multiplierDampSymbol_apply,
      semigroupSymbol_apply_of_re_nonneg hsR_re, semigroupSymbol_apply_of_re_nonneg ht_re]
    by_cases hmem : lam ∈ Icc (R / 2) (2 * R)
    · have hlam : 0 ≤ lam := by linarith [hR, hmem.1]
      simp only [hR, hmem, hlam, and_self, ↓reduceIte, one_mul]
      have heq : Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ)) *
          (Complex.exp (-(t : ℂ) * (lam : ℂ)) * (((Real.exp (lam / R) : ℝ) : ℂ) * m lam)) *
          Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ)) =
          (Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ)) *
            Complex.exp (((lam / R : ℝ) : ℂ)) *
            Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ))) *
            (Complex.exp (-(t : ℂ) * (lam : ℂ)) * m lam) := by
        rw [Complex.ofReal_exp]; ring
      rw [heq, ← Complex.exp_add, ← Complex.exp_add]
      have hzero_exp : -((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ) + ((lam / R : ℝ) : ℂ) +
          -((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ) = 0 := by
        have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
        push_cast; field_simp [hRne]; ring
      rw [hzero_exp, Complex.exp_zero, one_mul]
    · simp [hmem, hm lam hmem]
  let Tt : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    (semigroupOp E (t : ℂ)).comp (E.integral (multiplierDampSymbol R 1 m))
  have hop_eq : semigroupOp E (t : ℂ) (E.integral m f) =
      semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) (Tt (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) f)) := by
    have h1 := congrArg (fun g ↦ E.integral g f) hsym_m.symm
    simpa only [map_mul, mul_apply_eq_comp, semigroupOp_def, Tt,
      ContinuousLinearMap.comp_apply] using h1
  rw [hop_eq]
  filter_upwards [hK.semigroupOp_eq_integral_ae hD hUG hsR
    (Tt (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) f))] with x hx
  rw [hx]
  have hlhs : (∫ y, (P (1 / (2 * R)) x y : ℂ) *
        (Tt (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) f) : Y → ℂ) y ∂μ) =
      ⟪Tt.adjoint (kernelSliceLp μ P (1 / (2 * R)) x),
        semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) f⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left,
      inner_kernelSliceLp hD hUG hsR x (hK.measurable_left hsR x)]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hK.symm hsR x y])
  rw [hlhs]
  set vx : Lp ℂ 2 μ := Tt.adjoint (kernelSliceLp μ P (1 / (2 * R)) x)
  have hinner_P : ⟪vx, semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) f⟫_ℂ =
      ⟪semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) vx, f⟫_ℂ := by
    rw [inner_semigroupOp_left, Complex.conj_ofReal]
  rw [hinner_P, L2.inner_def]
  have hPvx : ∀ᵐ y ∂μ, (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) vx : Y → ℂ) y =
      conj (heatMultiplierKernel E P R m t x y) := by
    filter_upwards [hK.semigroupOp_eq_integral_ae hD hUG hsR vx] with y hy
    rw [hy]
    have h1 : (∫ w, (P (1 / (2 * R)) y w : ℂ) * (vx : Y → ℂ) w ∂μ) =
        ⟪kernelSliceLp μ P (1 / (2 * R)) y, vx⟫_ℂ := by
      rw [inner_kernelSliceLp hD hUG hsR y (hK.measurable_left hsR y)]
      exact integral_congr_ae (.of_forall fun w ↦ by dsimp only; rw [hK.symm hsR y w])
    rw [h1]
    dsimp [vx]
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
    rfl
  refine integral_congr_ae (hPvx.mono fun y hy ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, hy, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

/-- Single-scale exterior-ball `L¹` bound for `E.integral g (b - semigroupOp E (r²) b)` on
`(ball y (2 * r))ᶜ`, decaying as `(r * √R)^{-δ}` for `r² R ≥ 1` and as `r² R` for `r² R < 1`. -/
theorem exists_setLIntegral_integral_sub_semigroupOp_le
    [TopologicalSpace.SeparableSpace Y]
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P β δ : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hδ : 0 < δ) (hδβ : δ < β - d / 2) :
    ∃ C_0 > 0, ∀ {R : ℝ}, 0 < R → ∀ (g : BoundedBorelFunction ℝ),
      (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → g lam = 0) →
      ∀ (y : Y) {r : ℝ}, 0 < r → ∀ (b : Lp ℂ 2 μ),
        (∀ᵐ z ∂μ, z ∉ ball y r → (b : Y → ℂ) z = 0) →
        ∫⁻ x in (ball y (2 * r))ᶜ,
            ‖(E.integral g (b - semigroupOp E ((r ^ 2 : ℝ) : ℂ) b) : Y → ℂ) x‖ₑ ∂μ ≤
          ENNReal.ofReal (C_0 * min ((1 + r * Real.sqrt R) ^ (-δ)) (r ^ 2 * R)) *
            besselPotentialNorm q β (fun u : ℝ ↦ g (R * u)) *
            ∫⁻ z, ‖(b : Y → ℂ) z‖ₑ ∂μ := by
  obtain ⟨C_1, hC1, hker1⟩ := exists_setLIntegral_iSup_enorm_heatMultiplierKernel_compl_ball_le
    hD hUG hK hCK hP hδ hδβ
  obtain ⟨C_2, hC2, hker2⟩ := exists_setLIntegral_iSup_enorm_weighted_compl_ball_le
    hD hUG hK hCK hP (w := id) contDiff_id hδ hδβ
  refine ⟨max (2 * C_1) C_2, by positivity, fun {R} hR g hg y {r} hr b hb_supp ↦ ?_⟩
  by_cases hne : Nonempty Y
  swap
  · have : IsEmpty Y := not_nonempty_iff.mp hne
    simp [Set.eq_empty_of_isEmpty]
  by_cases htop : μ (ball y (1 / Real.sqrt R)) = ⊤
  · have h0 : E.integral g (b - semigroupOp E ((r ^ 2 : ℝ) : ℂ) b) = 0 := by
      refine Lp.ext ?_
      obtain ⟨_, hrep0⟩ := inner_integral_eq_heatMultiplierKernel_zero hD hUG hK hR g hg
      filter_upwards [hrep0 (b - semigroupOp E ((r ^ 2 : ℝ) : ℂ) b), Lp.coeFn_zero ℂ 2 μ] with
        x hx1 hx2
      rw [hx1, hx2, Pi.zero_apply]
      refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
      dsimp only [Pi.zero_apply]
      have hz_top : μ (ball z (1 / Real.sqrt R)) = ⊤ :=
        (hD.measure_ball_eq_top_iff y z (by positivity) (by positivity)).mp htop
      rw [heatMultiplierKernel_eq_scaledHeatKernel,
        scaledHeatKernel_eq_zero_of_measure_ball_eq_top hD hUG hK hR _ 0 x z hz_top, zero_mul]
    have hcoe0 : ∀ᵐ x ∂μ,
        (E.integral g (b - semigroupOp E ((r ^ 2 : ℝ) : ℂ) b) : Y → ℂ) x = 0 := by
      rw [h0]; exact Lp.coeFn_zero ℂ 2 μ
    have hzero : ∫⁻ x in (ball y (2 * r))ᶜ,
        ‖(E.integral g (b - semigroupOp E ((r ^ 2 : ℝ) : ℂ) b) : Y → ℂ) x‖ₑ ∂μ = 0 := by
      refine (lintegral_eq_zero_iff' (Lp.aestronglyMeasurable _).eNorm.restrict).mpr
        (ae_restrict_of_ae (hcoe0.mono fun x hx ↦ ?_))
      dsimp only [Pi.zero_apply]
      rw [hx, eNorm_zero]
    rw [hzero]; exact zero_le
  have : SigmaFinite μ := hD.sigmaFinite_of_ball_ne_top y (by positivity) htop
  -- Rewrite `E.integral g (b - P_{r²} b) = E.integral g b - P_{r²} (E.integral g b)`.
  have hcomm : E.integral g (b - semigroupOp E ((r ^ 2 : ℝ) : ℂ) b) =
      E.integral g b - semigroupOp E ((r ^ 2 : ℝ) : ℂ) (E.integral g b) := by
    rw [map_sub]
    congr 1
    rw [semigroupOp_def]
    change (E.integral g * E.integral (semigroupSymbol ((r ^ 2 : ℝ) : ℂ))) b =
      (E.integral (semigroupSymbol ((r ^ 2 : ℝ) : ℂ)) * E.integral g) b
    rw [← map_mul, ← map_mul, mul_comm g (semigroupSymbol ((r ^ 2 : ℝ) : ℂ))]
  -- Pointwise kernel difference representation via `M_0 - M_{r²}`.
  obtain ⟨_, hrep0⟩ := inner_integral_eq_heatMultiplierKernel_zero hD hUG hK hR g hg
  have hrepr := semigroupOp_integral_eq_heatMultiplierKernel_ae hD hUG hK hR (sq_nonneg r) g hg b
  have hker_int : ∀ x : Y,
      Integrable (fun z ↦ heatMultiplierKernel E P R g 0 x z * (b : Y → ℂ) z) μ ∧
      Integrable (fun z ↦ heatMultiplierKernel E P R g (r ^ 2) x z * (b : Y → ℂ) z) μ := by
    intro x
    have hsR : 0 < 1 / (2 * R) := by positivity
    have hrep_slice : ∀ t : ℝ, 0 ≤ t →
        Integrable (fun z ↦ heatMultiplierKernel E P R g t x z * (b : Y → ℂ) z) μ := fun t ht ↦ by
      set Tt : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
        (semigroupOp E (t : ℂ)).comp (E.integral (multiplierDampSymbol R 1 g))
      set vx : Lp ℂ 2 μ := Tt.adjoint (kernelSliceLp μ P (1 / (2 * R)) x)
      have hPvx : ∀ᵐ z ∂μ, (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) vx : Y → ℂ) z =
          conj (heatMultiplierKernel E P R g t x z) := by
        filter_upwards [hK.semigroupOp_eq_integral_ae hD hUG hsR vx] with z hz
        rw [hz]
        have h1 : (∫ w, (P (1 / (2 * R)) z w : ℂ) * (vx : Y → ℂ) w ∂μ) =
            ⟪kernelSliceLp μ P (1 / (2 * R)) z, vx⟫_ℂ := by
          rw [inner_kernelSliceLp hD hUG hsR z (hK.measurable_left hsR z)]
          exact integral_congr_ae (.of_forall fun w ↦ by dsimp only; rw [hK.symm hsR z w])
        rw [h1]
        dsimp [vx]
        rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
        rfl
      have hinner_int : Integrable (fun z ↦
          conj ((semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) vx : Y → ℂ) z) * (b : Y → ℂ) z) μ := by
        simpa [RCLike.inner_apply, mul_comm] using
          L2.integrable_inner (𝕜 := ℂ) (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) vx) b
      refine hinner_int.congr (hPvx.mono fun z hz ↦ ?_)
      dsimp only; rw [hz, starRingEnd_self_apply]
    exact ⟨hrep_slice 0 le_rfl, hrep_slice (r ^ 2) (sq_nonneg r)⟩
  have hdiff_ae : ∀ᵐ x ∂μ,
      ‖(E.integral g (b - semigroupOp E ((r ^ 2 : ℝ) : ℂ) b) : Y → ℂ) x‖ₑ ≤
        ∫⁻ z, ‖heatMultiplierKernel E P R g 0 x z - heatMultiplierKernel E P R g (r ^ 2) x z‖ₑ *
          ‖(b : Y → ℂ) z‖ₑ ∂μ := by
    rw [hcomm]
    filter_upwards [Lp.coeFn_sub (E.integral g b)
      (semigroupOp E ((r ^ 2 : ℝ) : ℂ) (E.integral g b)),
      hrep0 b, hrepr] with x hsub hx0 hxr
    rw [hsub, Pi.sub_apply, hx0, hxr, ← integral_sub (hker_int x).1 (hker_int x).2]
    have hfun : (fun z ↦ heatMultiplierKernel E P R g 0 x z * (b : Y → ℂ) z -
          heatMultiplierKernel E P R g (r ^ 2) x z * (b : Y → ℂ) z) =
        fun z ↦ (heatMultiplierKernel E P R g 0 x z -
          heatMultiplierKernel E P R g (r ^ 2) x z) * (b : Y → ℂ) z := by
      ext z; ring
    rw [hfun]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (le_of_eq (lintegral_congr fun z ↦ eNorm_mul _ _))
  -- Tonelli interchange over `x ∈ (ball y (2 * r))ᶜ` and `z ∈ ball y r`.
  set Kdiff : Y → Y → ℝ≥0∞ := fun x z ↦
    ‖heatMultiplierKernel E P R g 0 x z - heatMultiplierKernel E P R g (r ^ 2) x z‖ₑ
  have hKdiff_meas : Measurable (Function.uncurry Kdiff) :=
    ((measurable_uncurry_scaledHeatKernel hD hUG hK hR (multiplierDampSymbol R 1 g) 0).sub
      (measurable_uncurry_scaledHeatKernel hD hUG hK hR (multiplierDampSymbol R 1 g) (r ^ 2))).eNorm
  have htonelli : ∫⁻ x in (ball y (2 * r))ᶜ,
        ‖(E.integral g (b - semigroupOp E ((r ^ 2 : ℝ) : ℂ) b) : Y → ℂ) x‖ₑ ∂μ ≤
      ∫⁻ z in ball y r, (∫⁻ x in (ball y (2 * r))ᶜ, Kdiff x z ∂μ) * ‖(b : Y → ℂ) z‖ₑ ∂μ := by
    have h1 : ∫⁻ x in (ball y (2 * r))ᶜ,
          ‖(E.integral g (b - semigroupOp E ((r ^ 2 : ℝ) : ℂ) b) : Y → ℂ) x‖ₑ ∂μ ≤
        ∫⁻ x in (ball y (2 * r))ᶜ, ∫⁻ z, Kdiff x z * ‖(b : Y → ℂ) z‖ₑ ∂μ ∂μ :=
      lintegral_mono_ae (ae_restrict_of_ae hdiff_ae)
    refine h1.trans ?_
    have hmeas_prod : AEMeasurable
        (fun p : Y × Y ↦ Kdiff p.1 p.2 * ‖(b : Y → ℂ) p.2‖ₑ)
        ((μ.restrict (ball y (2 * r))ᶜ).prod μ) :=
      hKdiff_meas.aemeasurable.mul (Lp.aestronglyMeasurable b).eNorm.comp_snd
    rw [lintegral_lintegral_swap hmeas_prod]
    have hsupp_eq : ∫⁻ z, ∫⁻ x in (ball y (2 * r))ᶜ, Kdiff x z * ‖(b : Y → ℂ) z‖ₑ ∂μ ∂μ =
        ∫⁻ z in ball y r, (∫⁻ x in (ball y (2 * r))ᶜ, Kdiff x z ∂μ) * ‖(b : Y → ℂ) z‖ₑ ∂μ := by
      have hfactor : ∀ z : Y, ∫⁻ x in (ball y (2 * r))ᶜ, Kdiff x z * ‖(b : Y → ℂ) z‖ₑ ∂μ =
          (∫⁻ x in (ball y (2 * r))ᶜ, Kdiff x z ∂μ) * ‖(b : Y → ℂ) z‖ₑ := fun z ↦
        lintegral_mul_const' _ _ eNorm_ne_top
      simp_rw [hfactor]
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr_ae (hb_supp.mono fun z hz ↦ ?_)
      by_cases hmem : z ∈ ball y r
      · simp [hmem]
      · simp [hmem, hz hmem]
    exact le_of_eq hsupp_eq
  -- Bound `∫⁻ x in (ball y (2 * r))ᶜ, Kdiff x z ∂μ` uniformly for `z ∈ ball y r` by both bounds.
  set B : ℝ≥0∞ := besselPotentialNorm q β (fun u : ℝ ↦ g (R * u))
  have hcol_high : ∀ z ∈ ball y r,
      ∫⁻ x in (ball y (2 * r))ᶜ, Kdiff x z ∂μ ≤
        ENNReal.ofReal (2 * C_1 * (1 + r * Real.sqrt R) ^ (-δ)) * B := fun z hz ↦ by
    have hsub_compl : (ball y (2 * r))ᶜ ⊆ (ball z r)ᶜ := fun x hx hxz ↦ hx <| by
      rw [mem_ball] at hz hxz ⊢
      linarith [dist_triangle x z y]
    have hpt : ∀ x : Y, Kdiff x z ≤
        2 * ⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R g t.1 x z‖ₑ := fun x ↦ by
      have h0 : ‖heatMultiplierKernel E P R g 0 x z‖ₑ ≤
          ⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R g t.1 x z‖ₑ := by
        rw [heatMultiplierKernel_eq_scaledHeatKernel]
        exact enorm_scaledHeatKernel_zero_le_iSup E P R (multiplierDampSymbol R 1 g) x z
      have hr2 : ‖heatMultiplierKernel E P R g (r ^ 2) x z‖ₑ ≤
          ⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R g t.1 x z‖ₑ :=
        le_iSup (fun t : Ioi (0 : ℝ) ↦ ‖heatMultiplierKernel E P R g t.1 x z‖ₑ)
          ⟨r ^ 2, sq_pos_of_pos hr⟩
      calc Kdiff x z
          ≤ ‖heatMultiplierKernel E P R g 0 x z‖ₑ + ‖heatMultiplierKernel E P R g (r ^ 2) x z‖ₑ :=
            eNorm_sub_le
        _ ≤ (⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R g t.1 x z‖ₑ) +
              (⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R g t.1 x z‖ₑ) := add_le_add h0 hr2
        _ = 2 * ⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R g t.1 x z‖ₑ := (two_mul _).symm
    calc ∫⁻ x in (ball y (2 * r))ᶜ, Kdiff x z ∂μ
        ≤ ∫⁻ x in (ball z r)ᶜ, Kdiff x z ∂μ := lintegral_mono_set hsub_compl
      _ ≤ ∫⁻ x in (ball z r)ᶜ, 2 * ⨆ t : Ioi (0 : ℝ),
            ‖heatMultiplierKernel E P R g t.1 x z‖ₑ ∂μ := lintegral_mono hpt
      _ = 2 * ∫⁻ x in (ball z r)ᶜ, ⨆ t : Ioi (0 : ℝ),
            ‖heatMultiplierKernel E P R g t.1 x z‖ₑ ∂μ := lintegral_const_mul' _ _ (by norm_num)
      _ ≤ 2 * (ENNReal.ofReal (C_1 * (1 + r * Real.sqrt R) ^ (-δ)) * B) :=
          mul_le_mul_right (hker1 hR g hg z hr.le) 2
      _ = ENNReal.ofReal (2 * C_1 * (1 + r * Real.sqrt R) ^ (-δ)) * B := by
          rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          congr 2; ring
  have hcol_low : ∀ z ∈ ball y r,
      ∫⁻ x in (ball y (2 * r))ᶜ, Kdiff x z ∂μ ≤
        ENNReal.ofReal (C_2 * (r ^ 2 * R)) * B := fun z _ ↦ by
    have hpt : ∀ x : Y, Kdiff x z ≤ ENNReal.ofReal (r ^ 2 * R) *
        ⨆ t : Ioi (0 : ℝ),
          ‖scaledHeatKernel E P R (weightedMultiplierSymbol R id continuous_id g) t.1 x z‖ₑ :=
      fun x ↦ by
        dsimp [Kdiff]
        rw [heatMultiplierKernel_zero_sub_eq_integral E P hR r g x z, eNorm_mul,
          ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
        set S : ℝ≥0∞ := ⨆ t : Ioi (0 : ℝ),
          ‖scaledHeatKernel E P R (weightedMultiplierSymbol R id continuous_id g) t.1 x z‖ₑ
        have hint : ‖∫ t in Ioc (0 : ℝ) (r ^ 2),
              scaledHeatKernel E P R (weightedMultiplierSymbol R id continuous_id g) t x z‖ₑ ≤
            ENNReal.ofReal (r ^ 2) * S := by
          refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
          calc ∫⁻ t in Ioc (0 : ℝ) (r ^ 2),
                ‖scaledHeatKernel E P R (weightedMultiplierSymbol R id continuous_id g) t x z‖ₑ ≤
              ∫⁻ _ in Ioc (0 : ℝ) (r ^ 2), S := by
                refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
                exact le_iSup (fun s : Ioi (0 : ℝ) ↦
                  ‖scaledHeatKernel E P R (weightedMultiplierSymbol R id continuous_id g)
                    s.1 x z‖ₑ) ⟨t, ht.1⟩
            _ = S * volume (Ioc (0 : ℝ) (r ^ 2)) := setLIntegral_const _ _
            _ = ENNReal.ofReal (r ^ 2) * S := by
                rw [Real.volume_Ioc, sub_zero, mul_comm]
        calc ENNReal.ofReal R * ‖∫ t in Ioc (0 : ℝ) (r ^ 2),
              scaledHeatKernel E P R (weightedMultiplierSymbol R id continuous_id g) t x z‖ₑ
            ≤ ENNReal.ofReal R * (ENNReal.ofReal (r ^ 2) * S) := mul_le_mul_right hint _
          _ = ENNReal.ofReal (r ^ 2 * R) * S := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hR.le, mul_comm R (r ^ 2)]
    have hker2_0 := hker2 hR g hg z (le_refl (0 : ℝ))
    simp only [ball_zero, compl_empty, Measure.restrict_univ, zero_mul, add_zero,
      Real.one_rpow, mul_one] at hker2_0
    calc ∫⁻ x in (ball y (2 * r))ᶜ, Kdiff x z ∂μ
        ≤ ∫⁻ x, Kdiff x z ∂μ := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ x, ENNReal.ofReal (r ^ 2 * R) *
            ⨆ t : Ioi (0 : ℝ),
              ‖scaledHeatKernel E P R (weightedMultiplierSymbol R id continuous_id g) t.1 x z‖ₑ
                ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (r ^ 2 * R) * ∫⁻ x, ⨆ t : Ioi (0 : ℝ),
            ‖scaledHeatKernel E P R (weightedMultiplierSymbol R id continuous_id g) t.1 x z‖ₑ ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (r ^ 2 * R) * (ENNReal.ofReal C_2 * B) := mul_le_mul_right hker2_0 _
      _ = ENNReal.ofReal (C_2 * (r ^ 2 * R)) * B := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm (r ^ 2 * R) C_2]
  have hcol_min : ∀ z ∈ ball y r,
      ∫⁻ x in (ball y (2 * r))ᶜ, Kdiff x z ∂μ ≤
        ENNReal.ofReal (max (2 * C_1) C_2 * min ((1 + r * Real.sqrt R) ^ (-δ)) (r ^ 2 * R)) * B :=
    fun z hz ↦ by
      by_cases hle : (1 + r * Real.sqrt R) ^ (-δ) ≤ r ^ 2 * R
      · rw [min_eq_left hle]
        refine (hcol_high z hz).trans ?_
        gcongr
        exact le_max_left _ _
      · rw [min_eq_right (le_of_not_ge hle)]
        refine (hcol_low z hz).trans ?_
        gcongr
        exact le_max_right _ _
  calc ∫⁻ x in (ball y (2 * r))ᶜ,
        ‖(E.integral g (b - semigroupOp E ((r ^ 2 : ℝ) : ℂ) b) : Y → ℂ) x‖ₑ ∂μ
      ≤ ∫⁻ z in ball y r, (∫⁻ x in (ball y (2 * r))ᶜ, Kdiff x z ∂μ) * ‖(b : Y → ℂ) z‖ₑ ∂μ :=
        htonelli
    _ ≤ ∫⁻ z in ball y r,
          (ENNReal.ofReal (max (2 * C_1) C_2 *
            min ((1 + r * Real.sqrt R) ^ (-δ)) (r ^ 2 * R)) * B) * ‖(b : Y → ℂ) z‖ₑ ∂μ :=
        setLIntegral_mono' measurableSet_ball fun z hz ↦ mul_le_mul_left (hcol_min z hz) _
    _ = ENNReal.ofReal (max (2 * C_1) C_2 *
          min ((1 + r * Real.sqrt R) ^ (-δ)) (r ^ 2 * R)) * B *
          ∫⁻ z in ball y r, ‖(b : Y → ℂ) z‖ₑ ∂μ := by
        by_cases hB : B = ⊤
        · rw [hB]
          have hpos : 0 < max (2 * C_1) C_2 *
              min ((1 + r * Real.sqrt R) ^ (-δ)) (r ^ 2 * R) := by
            have h1 : 0 < (1 + r * Real.sqrt R) ^ (-δ) := Real.rpow_pos_of_pos (by positivity) _
            have h2 : 0 < r ^ 2 * R := by positivity
            exact mul_pos (by positivity) (lt_min h1 h2)
          rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']
          by_cases hzb : ∫⁻ z in ball y r, ‖(b : Y → ℂ) z‖ₑ ∂μ = 0
          · rw [hzb, mul_zero]
            have hae0 : ∀ᵐ z ∂μ.restrict (ball y r), ‖(b : Y → ℂ) z‖ₑ = 0 :=
              (lintegral_eq_zero_iff' (Lp.aestronglyMeasurable b).eNorm.restrict).mp hzb
            exact (lintegral_eq_zero_iff'
              (aemeasurable_const.mul (Lp.aestronglyMeasurable b).eNorm.restrict)).mpr
              (hae0.mono fun z hz ↦ by simp [hz])
          · rw [ENNReal.top_mul hzb]
            refine le_antisymm le_top ?_
            have htop_le : ∀ n : ℕ, (n : ℝ≥0∞) * ∫⁻ z in ball y r, ‖(b : Y → ℂ) z‖ₑ ∂μ ≤
                ∫⁻ z in ball y r, ⊤ * ‖(b : Y → ℂ) z‖ₑ ∂μ := fun n ↦ by
              rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n)]
              exact lintegral_mono fun z ↦ mul_le_mul_left le_top _
            have hsup : (⨆ n : ℕ, (n : ℝ≥0∞)) * ∫⁻ z in ball y r, ‖(b : Y → ℂ) z‖ₑ ∂μ ≤
                ∫⁻ z in ball y r, ⊤ * ‖(b : Y → ℂ) z‖ₑ ∂μ := by
              rw [ENNReal.iSup_mul]
              exact iSup_le htop_le
            rw [ENNReal.iSup_natCast, ENNReal.top_mul hzb] at hsup
            exact hsup
        · exact lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB)
    _ ≤ ENNReal.ofReal (max (2 * C_1) C_2 *
          min ((1 + r * Real.sqrt R) ^ (-δ)) (r ^ 2 * R)) * B *
          ∫⁻ z, ‖(b : Y → ℂ) z‖ₑ ∂μ :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _

omit [PseudoMetricSpace Y] [OpensMeasurableSpace Y] in
/-- Auxiliary Fatou bound for `Lp ℂ 2 μ` convergence: if `u_k → u` in `Lp ℂ 2 μ` and
`∫⁻ x in S, ‖u_k x‖ₑ ∂μ ≤ L` for all `k`, then `∫⁻ x in S, ‖u x‖ₑ ∂μ ≤ L`. -/
private lemma setLIntegral_enorm_le_of_tendsto_lp {S : Set Y} {u : ℕ → Lp ℂ 2 μ} {v : Lp ℂ 2 μ}
    {L : ℝ≥0∞} (htend : Tendsto u atTop (𝓝 v))
    (hbound : ∀ k : ℕ, ∫⁻ x in S, ‖(u k : Y → ℂ) x‖ₑ ∂μ ≤ L) :
    ∫⁻ x in S, ‖(v : Y → ℂ) x‖ₑ ∂μ ≤ L := by
  have heLp : Tendsto (fun k ↦ eLpNorm ((u k : Y → ℂ) - (v : Y → ℂ)) 2 μ) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun k ↦ ‖u k - v‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp htend
    have hofReal : Tendsto (fun k ↦ ENNReal.ofReal ‖u k - v‖) atTop (𝓝 0) := by
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using h
    refine hofReal.congr fun k ↦ ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub (u k) v)
  have hmeas := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) heLp
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hmeas.exists_seq_tendsto_ae
  have hliminf : ∀ᵐ x ∂μ.restrict S, ‖(v : Y → ℂ) x‖ₑ ≤
      liminf (fun k ↦ ‖(u (φ k) : Y → ℂ) x‖ₑ) atTop :=
    ae_restrict_of_ae (hφ_ae.mono fun x hx ↦
      le_of_eq ((continuous_eNorm.tendsto _).comp hx).liminf_eq.symm)
  calc ∫⁻ x in S, ‖(v : Y → ℂ) x‖ₑ ∂μ
      ≤ ∫⁻ x in S, liminf (fun k ↦ ‖(u (φ k) : Y → ℂ) x‖ₑ) atTop ∂μ :=
        lintegral_mono_ae hliminf
    _ ≤ liminf (fun k ↦ ∫⁻ x in S, ‖(u (φ k) : Y → ℂ) x‖ₑ ∂μ) atTop :=
        lintegral_liminf_le' fun k ↦ (Lp.aestronglyMeasurable (u (φ k))).eNorm.restrict
    _ ≤ L := liminf_le_of_frequently_le' (Eventually.frequently
        (Eventually.of_forall fun k ↦ hbound (φ k)))

/-- Geometric-series bound for the dyadic sum
`∑_{j ∈ Icc (-N) N} min ((1 + r * 2^{j/2})^{-δ}) (r² 2^j)` uniform in `r > 0` and `N : ℕ`. -/
private lemma finset_sum_dyadic_min_le {δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        min ((1 + r * Real.sqrt ((2 : ℝ) ^ j)) ^ (-δ)) (r ^ 2 * (2 : ℝ) ^ j) ≤
      2 + (1 - (2 : ℝ) ^ (-δ / 2))⁻¹ := by
  classical
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  -- Find the threshold `j₀ : ℤ` with `2^{j₀} ≤ r⁻² < 2^{j₀ + 1}`.
  set j₀ : ℤ := ⌊Real.logb 2 (r ^ 2)⁻¹⌋
  have hj₀_le : (2 : ℝ) ^ j₀ ≤ (r ^ 2)⁻¹ := by
    rw [← Real.rpow_intCast 2 j₀, ← Real.rpow_logb two_pos one_lt_two.ne' (inv_pos.mpr hr2)]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le _)
  have hj₀_lt : (r ^ 2)⁻¹ < (2 : ℝ) ^ (j₀ + 1) := by
    rw [← Real.rpow_intCast 2 (j₀ + 1), ← Real.rpow_logb two_pos one_lt_two.ne' (inv_pos.mpr hr2)]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by push_cast; exact Int.lt_floor_add_one _)
  let s := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let s_lo := s.filter (fun j : ℤ ↦ j ≤ j₀)
  let s_hi := s.filter (fun j : ℤ ↦ ¬j ≤ j₀)
  have hsplit : ∑ j ∈ s, min ((1 + r * Real.sqrt ((2 : ℝ) ^ j)) ^ (-δ)) (r ^ 2 * (2 : ℝ) ^ j) =
      (∑ j ∈ s_lo, min ((1 + r * Real.sqrt ((2 : ℝ) ^ j)) ^ (-δ)) (r ^ 2 * (2 : ℝ) ^ j)) +
      (∑ j ∈ s_hi, min ((1 + r * Real.sqrt ((2 : ℝ) ^ j)) ^ (-δ)) (r ^ 2 * (2 : ℝ) ^ j)) :=
    (Finset.sum_filter_add_sum_filter_not s (fun j : ℤ ↦ j ≤ j₀) _).symm
  rw [hsplit]
  refine add_le_add ?_ ?_
  · -- Low frequencies `j ≤ j₀`: bound each term by `r² 2^j ≤ 2^{-(j₀ - j)}`.
    have hterm : ∀ j ∈ s_lo,
        min ((1 + r * Real.sqrt ((2 : ℝ) ^ j)) ^ (-δ)) (r ^ 2 * (2 : ℝ) ^ j) ≤
          (1 / 2 : ℝ) ^ (j₀ - j).toNat := fun j hj ↦ by
      have hj_le : j ≤ j₀ := (Finset.mem_filter.mp hj).2
      refine (min_le_right _ _).trans ?_
      have hpow : (2 : ℝ) ^ j = (2 : ℝ) ^ j₀ * (1 / 2 : ℝ) ^ (j₀ - j).toNat := by
        have hnn : 0 ≤ j₀ - j := sub_nonneg.mpr hj_le
        rw [one_div, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg hnn, ← zpow_neg,
          ← zpow_add₀ two_ne_zero]
        congr 1; omega
      rw [hpow, ← mul_assoc]
      have h1 : r ^ 2 * (2 : ℝ) ^ j₀ ≤ 1 := by
        calc r ^ 2 * (2 : ℝ) ^ j₀ ≤ r ^ 2 * (r ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hj₀_le hr2.le
          _ = 1 := mul_inv_cancel₀ hr2.ne'
      exact mul_le_of_le_one_left (by positivity) h1
    refine (Finset.sum_le_sum hterm).trans ?_
    have hinj : Set.InjOn (fun j : ℤ ↦ (j₀ - j).toNat) (s_lo : Set ℤ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ ≤ j₀ := (Finset.mem_filter.mp hj₁).2
      have h2 : j₂ ≤ j₀ := (Finset.mem_filter.mp hj₂).2
      have h3 : j₀ - j₁ = j₀ - j₂ := by
        have hnat : ((j₀ - j₁).toNat : ℤ) = ((j₀ - j₂).toNat : ℤ) := congrArg Int.ofNat heq
        rwa [Int.toNat_of_nonneg (sub_nonneg.mpr h1),
          Int.toNat_of_nonneg (sub_nonneg.mpr h2)] at hnat
      omega
    have himg : ∑ j ∈ s_lo, (1 / 2 : ℝ) ^ (j₀ - j).toNat =
        ∑ k ∈ s_lo.image (fun j : ℤ ↦ (j₀ - j).toNat), (1 / 2 : ℝ) ^ k :=
      (Finset.sum_image fun _ h₁ _ h₂ ↦ hinj h₁ h₂).symm
    rw [himg]
    have hsum_geo := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hle := sum_le_hasSum (s_lo.image (fun j : ℤ ↦ (j₀ - j).toNat))
      (fun _ _ ↦ by positivity) hsum_geo
    exact hle.trans_eq (by norm_num)
  · -- High frequencies `j ≥ j₀ + 1`: bound each term by `(2^{-δ/2})^{j - (j₀ + 1)}`.
    set ρ : ℝ := (2 : ℝ) ^ (-δ / 2)
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos two_pos _
    have hρ_lt1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hterm : ∀ j ∈ s_hi,
        min ((1 + r * Real.sqrt ((2 : ℝ) ^ j)) ^ (-δ)) (r ^ 2 * (2 : ℝ) ^ j) ≤
          ρ ^ (j - (j₀ + 1)).toNat := fun j hj ↦ by
      have hj_gt : j₀ + 1 ≤ j := by
        have := (Finset.mem_filter.mp hj).2; omega
      refine (min_le_left _ _).trans ?_
      have hnn : 0 ≤ j - (j₀ + 1) := sub_nonneg.mpr hj_gt
      have hge1 : (2 : ℝ) ^ ((j - (j₀ + 1)).toNat : ℝ) ≤ r ^ 2 * (2 : ℝ) ^ j := by
        have hpow : (2 : ℝ) ^ j = (2 : ℝ) ^ (j₀ + 1) * (2 : ℝ) ^ ((j - (j₀ + 1)).toNat : ℝ) := by
          rw [Real.rpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg hnn, ← zpow_add₀ two_ne_zero]
          congr 1; omega
        rw [hpow, ← mul_assoc]
        have h1 : 1 ≤ r ^ 2 * (2 : ℝ) ^ (j₀ + 1) := by
          calc (1 : ℝ) = r ^ 2 * (r ^ 2)⁻¹ := (mul_inv_cancel₀ hr2.ne').symm
            _ ≤ r ^ 2 * (2 : ℝ) ^ (j₀ + 1) := mul_le_mul_of_nonneg_left hj₀_lt.le hr2.le
        exact le_mul_of_one_le_left (by positivity) h1
      have hsqrt :
          (2 : ℝ) ^ (((j - (j₀ + 1)).toNat : ℝ) / 2) ≤ 1 + r * Real.sqrt ((2 : ℝ) ^ j) := by
        have hsq : (2 : ℝ) ^ (((j - (j₀ + 1)).toNat : ℝ) / 2) ≤ r * Real.sqrt ((2 : ℝ) ^ j) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ) ^ (((j - (j₀ + 1)).toNat : ℝ) / 2)),
            ← Real.sqrt_sq hr.le, ← Real.sqrt_mul (sq_nonneg r)]
          refine Real.sqrt_le_sqrt ?_
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul two_pos.le]
          convert hge1 using 2; push_cast; ring
        linarith
      calc (1 + r * Real.sqrt ((2 : ℝ) ^ j)) ^ (-δ)
          ≤ ((2 : ℝ) ^ (((j - (j₀ + 1)).toNat : ℝ) / 2)) ^ (-δ) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos two_pos _) hsqrt (by linarith)
        _ = ρ ^ (j - (j₀ + 1)).toNat := by
            rw [← Real.rpow_mul two_pos.le, ← Real.rpow_natCast ρ, ← Real.rpow_mul two_pos.le]
            congr 1; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    have hinj : Set.InjOn (fun j : ℤ ↦ (j - (j₀ + 1)).toNat) (s_hi : Set ℤ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₀ + 1 ≤ j₁ := by have := (Finset.mem_filter.mp hj₁).2; omega
      have h2 : j₀ + 1 ≤ j₂ := by have := (Finset.mem_filter.mp hj₂).2; omega
      have h3 : j₁ - (j₀ + 1) = j₂ - (j₀ + 1) := by
        have hnat : ((j₁ - (j₀ + 1)).toNat : ℤ) = ((j₂ - (j₀ + 1)).toNat : ℤ) :=
          congrArg Int.ofNat heq
        rwa [Int.toNat_of_nonneg (sub_nonneg.mpr h1),
          Int.toNat_of_nonneg (sub_nonneg.mpr h2)] at hnat
      omega
    have himg : ∑ j ∈ s_hi, ρ ^ (j - (j₀ + 1)).toNat =
        ∑ k ∈ s_hi.image (fun j : ℤ ↦ (j - (j₀ + 1)).toNat), ρ ^ k :=
      (Finset.sum_image fun _ h₁ _ h₂ ↦ hinj h₁ h₂).symm
    rw [himg]
    exact sum_le_hasSum _ (fun _ _ ↦ by positivity) (hasSum_geometric_of_lt_one hρ_pos.le hρ_lt1)

private lemma dyadicPartitionCutoff_le_one (x : ℝ) : dyadicPartitionCutoff x ≤ 1 := by
  by_cases hx : 0 < x
  · obtain ⟨s, hzero, hsum⟩ := exists_finset_sum_dyadicPartitionCutoff hx
    by_cases h0 : (0 : ℤ) ∈ s
    · rw [← hsum]
      simpa using Finset.single_le_sum (f := fun j : ℤ ↦ dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * x))
        (fun _ _ ↦ dyadicPartitionCutoff_nonneg _) h0
    · have hval : dyadicPartitionCutoff x = 0 := by simpa using hzero 0 h0
      linarith
  · have hval : dyadicPartitionCutoff x = 0 := by
      by_contra hne
      have hmem := tsupport_dyadicPartitionCutoff_subset_Icc (subset_tsupport _ hne)
      linarith [hmem.1]
    linarith

private lemma boundedBorelFunction_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → BoundedBorelFunction ℝ) (x : ℝ) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [BoundedBorelFunction.zero_apply]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, BoundedBorelFunction.add_apply, ih]

/-- **Duong–McIntosh semigroup Hörmander exterior-ball `L¹` estimate**: under `(D)`, `(UG)`,
`IsSemigroupKernel`, `HasChapmanKolmogorov`, and `(P_q)` with `β > d / 2`, there exists `C_DM > 0`
depending only on `(d, C_d, C, c, C_P, q, β)` such that for every measurable `m : ℝ → ℂ` satisfying
`(S_q)`, every `y : Y`, `r > 0`, and every `b : Lp ℂ 2 μ` vanishing a.e. outside `ball y r`,
`∫⁻ x in (ball y (2 * r))ᶜ, ‖m(A)(b - P_{r²} b) x‖ₑ ∂μ ≤ C_DM · M · ∫⁻ z, ‖b z‖ₑ ∂μ`. -/
theorem exists_setLIntegral_spectralMultiplierOnPos_sub_semigroupOp_le
    [TopologicalSpace.SeparableSpace Y]
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P β : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hβ : d / 2 < β) :
    ∃ C_DM > 0, ∀ {m : ℝ → ℂ}, Measurable m →
      HasScaleSobolevBound dyadicPartitionCutoff q β m →
      ∀ (y : Y) {r : ℝ}, 0 < r → ∀ (b : Lp ℂ 2 μ),
        (∀ᵐ z ∂μ, z ∉ ball y r → (b : Y → ℂ) z = 0) →
        ∫⁻ x in (ball y (2 * r))ᶜ,
            ‖(spectralMultiplierOnPos E m (b - semigroupOp E ((r ^ 2 : ℝ) : ℂ) b) : Y → ℂ) x‖ₑ
              ∂μ ≤
          ENNReal.ofReal C_DM * scaleSobolevNorm dyadicPartitionCutoff q β m *
            ∫⁻ z, ‖(b : Y → ℂ) z‖ₑ ∂μ := by
  set δ : ℝ := (β - d / 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδβ : δ < β - d / 2 := by dsimp [δ]; linarith
  obtain ⟨C_0, hC0, hsingle⟩ := exists_setLIntegral_integral_sub_semigroupOp_le
    hD hUG hK hCK hP hδ hδβ
  obtain ⟨C_S, hCS, hschur⟩ := exists_norm_integral_le_besselPotentialNorm hD hUG hK hCK hP hβ
  obtain ⟨C_2, hC2, hglobal⟩ :=
    exists_spectralEssSupOnPos_and_norm_spectralMultiplierOnPos_le hD hUG hK hCK hP hβ
  set G_δ : ℝ := 2 + (1 - (2 : ℝ) ^ (-δ / 2))⁻¹
  have hG_pos : 0 < G_δ := by
    have hlt1 : (2 : ℝ) ^ (-δ / 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hinv : 0 < (1 - (2 : ℝ) ^ (-δ / 2))⁻¹ := inv_pos.mpr (sub_pos.mpr hlt1)
    linarith
  refine ⟨C_0 * G_δ, mul_pos hC0 hG_pos, fun {m} hm hS y {r} hr b hb_supp ↦ ?_⟩
  set M_e : ℝ≥0∞ := scaleSobolevNorm dyadicPartitionCutoff q β m
  have hMe_lt : M_e < ⊤ := hS.2
  set M : ℝ := M_e.toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hq1 : 1 ≤ q := hS.1
  obtain ⟨hess_m, _⟩ := hglobal hm hS
  have hfin_m : spectralEssSupOnPos E m < ⊤ :=
    hess_m.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMe_lt)
  set v : Lp ℂ 2 μ := b - semigroupOp E ((r ^ 2 : ℝ) : ℂ) b
  -- Step 1: For each dyadic scale `j : ℤ`, bound the `j`-th piece `m_j(A) v` by approximating via
  -- smooth compactly supported mollifiers `gk_j`.
  let piece : ℤ → BoundedBorelFunction ℝ := fun j ↦
    let cut : BoundedBorelFunction ℝ := BoundedBorelFunction.ofFunction
      (fun lam : ℝ ↦ (dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ))
      (Complex.continuous_ofReal.measurable.comp
        (dyadicPartitionCutoff_contDiff.continuous.measurable.comp (measurable_const_mul _)))
      ⟨1, zero_le_one, fun lam ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dyadicPartitionCutoff_nonneg _)]
        exact dyadicPartitionCutoff_le_one _⟩
    cut * spectralPosSymbol E m
  have hpiece_ae : ∀ j : ℤ, ∀ᶠ lam in E.ae,
      piece j lam = if 0 < lam then
        (dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam else 0 := fun j ↦ by
    filter_upwards [spectralPosSymbol_ae_eq E hm hfin_m] with lam hlam
    simp only [piece, BoundedBorelFunction.mul_apply, BoundedBorelFunction.ofFunction_apply, hlam]
    split_ifs <;> simp
  have hpiece_bound : ∀ j : ℤ,
      ∫⁻ x in (ball y (2 * r))ᶜ, ‖(E.integral (piece j) v : Y → ℂ) x‖ₑ ∂μ ≤
        ENNReal.ofReal (C_0 * min ((1 + r * Real.sqrt ((2 : ℝ) ^ j)) ^ (-δ))
          (r ^ 2 * (2 : ℝ) ^ j)) * M_e * ∫⁻ z, ‖(b : Y → ℂ) z‖ₑ ∂μ := fun j ↦ by
    set R : ℝ := (2 : ℝ) ^ j
    have hR : 0 < R := zpow_pos two_pos j
    let fj : ℝ → ℂ := fun u ↦ (dyadicPartitionCutoff u : ℂ) * m (R * u)
    have hfj_le : besselPotentialNorm q β fj ≤ M_e :=
      besselPotentialNorm_le_scaleSobolevNorm dyadicPartitionCutoff q β m hR
    have hfj_fin : besselPotentialNorm q β fj < ⊤ := hfj_le.trans_lt hMe_lt
    have hfj_supp : ∀ u : ℝ, u ∉ Icc (11 / 20 : ℝ) (39 / 20) → fj u = 0 := fun u hu ↦ by
      have h0 : dyadicPartitionCutoff u = 0 := by
        by_contra hne
        exact hu (tsupport_dyadicPartitionCutoff_subset_Icc (subset_tsupport _ hne))
      simp [fj, h0]
    obtain ⟨uk, huk_supp, huk_sob, huk_ae⟩ :=
      exists_mollified_approx_supported_Icc hq1 β hfj_supp hfj_fin
    let gk : ℕ → BoundedBorelFunction ℝ := fun k ↦
      BoundedBorelFunction.ofFunction (fun lam : ℝ ↦ (uk k) (lam / R))
        ((uk k).measurable.comp (measurable_div_const R))
        ⟨‖uk k‖, norm_nonneg _, fun lam ↦ (uk k).norm_coe_le_norm (lam / R)⟩
    have hgk_apply : ∀ k lam, gk k lam = (uk k) (lam / R) := fun k lam ↦
      BoundedBorelFunction.ofFunction_apply _ _ _ lam
    have hgk_supp : ∀ k lam, lam ∉ Icc (R / 2) (2 * R) → gk k lam = 0 := fun k lam hlam ↦ by
      rw [hgk_apply]
      refine huk_supp k (lam / R) fun hmem ↦ hlam ⟨?_, ?_⟩
      · linarith [(le_div_iff₀ hR).mp hmem.1]
      · linarith [(div_le_iff₀ hR).mp hmem.2]
    have hgk_res : ∀ k : ℕ, (fun u : ℝ ↦ gk k (R * u)) = (uk k : ℝ → ℂ) := fun k ↦ by
      ext u; rw [hgk_apply, mul_div_cancel_left₀ u hR.ne']
    have hgk_ae_E : ∀ k : ℕ, ∀ᶠ lam in E.ae, ‖gk k lam‖ ≤ C_S * M := fun k ↦ by
      have hsob_k : besselPotentialNorm q β (fun u : ℝ ↦ gk k (R * u)) ≤ M_e := by
        rw [hgk_res k]; exact (huk_sob k).trans hfj_le
      have hop : ‖E.integral (gk k)‖ ≤ C_S * M :=
        (hschur hR (gk k) (hgk_supp k) (hsob_k.trans_lt hMe_lt)).trans
          (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hMe_lt.ne hsob_k) hCS.le)
      exact ae_norm_le_of_norm_integral_le E (gk k) (by positivity) hop
    -- Transfer `uk k → fj` Lebesgue-a.e. to `gk k → piece j` `E`-a.e.
    have hbad_vol : volume ({lam : ℝ | 0 < lam ∧
        ¬Tendsto (fun k ↦ gk k lam) atTop
          (𝓝 ((dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam))}) = 0 := by
      have hnull_u :
          volume {u : ℝ | ¬Tendsto (fun k ↦ (uk k : ℝ → ℂ) u) atTop (𝓝 (fj u))} = 0 :=
        ae_iff.mp huk_ae
      have hsub : {lam : ℝ | 0 < lam ∧
          ¬Tendsto (fun k ↦ gk k lam) atTop
            (𝓝 ((dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam))} ⊆
          (fun lam : ℝ ↦ R⁻¹ * lam) ⁻¹'
            {u : ℝ | ¬Tendsto (fun k ↦ (uk k : ℝ → ℂ) u) atTop (𝓝 (fj u))} := by
        intro lam ⟨_, hnot⟩
        simp only [mem_preimage, mem_ofPred_eq]
        intro htend
        apply hnot
        have h1 : ∀ k, gk k lam = (uk k : ℝ → ℂ) (R⁻¹ * lam) := fun k ↦ by
          rw [hgk_apply, div_eq_inv_mul]
        have h2 : fj (R⁻¹ * lam) = (dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam := by
          dsimp [fj, R]
          rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, zpow_neg]
        simpa only [h1, h2] using htend
      refine measure_mono_null hsub ?_
      rw [Real.volume_preimage_mul_left (inv_ne_zero hR.ne'), hnull_u, mul_zero]
    set S_bad : Set ℝ := {lam : ℝ | 0 < lam ∧
      ¬Tendsto (fun k ↦ gk k lam) atTop
        (𝓝 ((dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam))}
    have hS_meas : MeasurableSet S_bad := by
      have hfn_m : ∀ k, Measurable (fun lam : ℝ ↦
          ‖gk k lam - (dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam‖) := fun k ↦
        ((gk k).measurable.sub
          ((Complex.continuous_ofReal.measurable.comp
            (dyadicPartitionCutoff_contDiff.continuous.measurable.comp
              (measurable_const_mul _))).mul hm)).norm
      have heq_bad : S_bad = Ioi 0 ∩
          ⋃ (n : ℕ), ⋂ (N : ℕ), ⋃ (k ≥ N),
            {lam : ℝ | 1 / ((n : ℝ) + 1) ≤
              ‖gk k lam - (dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam‖} := by
        ext lam
        simp only [S_bad, mem_ofPred_eq, mem_inter_iff, mem_Ioi, mem_iUnion, mem_iInter,
          Metric.tendsto_atTop, dist_eq_norm]
        refine and_congr_right fun _ ↦ ?_
        push Not
        constructor
        · rintro ⟨ε, hε, hex⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          refine ⟨n, fun N ↦ ?_⟩
          obtain ⟨k, hk, hge⟩ := hex N
          exact ⟨k, hk, le_trans (by exact_mod_cast hn.le) hge⟩
        · rintro ⟨n, hall⟩
          refine ⟨1 / ((n : ℝ) + 1), by positivity, fun N ↦ ?_⟩
          obtain ⟨k, hk, hge⟩ := hall N
          exact ⟨k, hk, hge⟩
      rw [heq_bad]
      exact measurableSet_Ioi.inter (MeasurableSet.iUnion fun n ↦
        MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun k ↦
          MeasurableSet.iUnion fun _ ↦ measurableSet_le measurable_const (hfn_m k))
    have hproj0 : E.proj S_bad hS_meas = 0 :=
      hP.proj_eq_zero_of_volume_eq_zero hD hUG hK hS_meas (fun _ hx ↦ hx.1) hbad_vol
    have hlim_E : ∀ᶠ lam in E.ae, Tendsto (fun k ↦ gk k lam) atTop (𝓝 (piece j lam)) := by
      have hm_compl := (E.proj_eq_zero_iff_compl_mem_ae S_bad hS_meas).mp hproj0
      filter_upwards [hm_compl, hpiece_ae j] with lam hlam hp
      rw [hp]
      by_cases hpos : 0 < lam
      · simp only [hpos, ↓reduceIte]
        by_contra hnot
        exact hlam ⟨hpos, hnot⟩
      · simp only [hpos, ↓reduceIte]
        have h0 : ∀ k, gk k lam = 0 := fun k ↦
          hgk_supp k lam fun hmem ↦ hpos (by linarith [hR, hmem.1])
        simp only [h0, tendsto_const_nhds_iff]
    have htend_j : Tendsto (fun k ↦ E.integral (gk k) v) atTop (𝓝 (E.integral (piece j) v)) :=
      E.tendsto_integral_apply_filter_of_dominated_convergence (Eventually.of_forall hgk_ae_E)
        hlim_E v
    refine setLIntegral_enorm_le_of_tendsto_lp htend_j fun k ↦ ?_
    refine (hsingle hR (gk k) (hgk_supp k) y hr b hb_supp).trans ?_
    gcongr
    rw [hgk_res k]
    exact (huk_sob k).trans hfj_le
  -- Step 2: Sum dyadic pieces over `Icc (-N) N` and pass to `N → ∞` via `ProjValMeasure` DCT.
  let partSum : ℕ → BoundedBorelFunction ℝ := fun N ↦
    ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), piece j
  have hpart_eval : ∀ (N : ℕ) (lam : ℝ),
      partSum N lam =
        ((∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℝ) : ℂ) *
          spectralPosSymbol E m lam := fun N lam ↦ by
    dsimp only [partSum]
    rw [boundedBorelFunction_sum_apply]
    simp only [piece, BoundedBorelFunction.mul_apply, BoundedBorelFunction.ofFunction_apply,
      ← Finset.sum_mul, Complex.ofReal_sum]
  have hpart_bdd : ∀ᶠ N in atTop, ∀ᶠ lam in E.ae,
      ‖partSum N lam‖ ≤ ‖spectralPosSymbol E m‖ :=
    Eventually.of_forall fun N ↦ by
      filter_upwards [spectralPosSymbol_ae_eq E hm hfin_m] with lam _
      rw [hpart_eval N lam, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) :=
        Finset.sum_nonneg fun _ _ ↦ dyadicPartitionCutoff_nonneg _
      have hsum_le : ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) ≤ 1 := by
        by_cases hpos : 0 < lam
        · obtain ⟨s, hzero, hsum⟩ := exists_finset_sum_dyadicPartitionCutoff hpos
          rw [← hsum]
          refine (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_union_left (s₂ := s))
            (fun _ _ _ ↦ dyadicPartitionCutoff_nonneg _)).trans_eq ?_
          exact (Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ hzero j hj).symm
        · refine (Finset.sum_eq_zero fun j _ ↦ ?_).trans_le zero_le_one
          by_contra hne
          have hmem := tsupport_dyadicPartitionCutoff_subset_Icc (subset_tsupport _ hne)
          have hmul_pos : 0 < (2 : ℝ) ^ (-j) * lam := lt_of_lt_of_le (by norm_num) hmem.1
          exact hpos (pos_of_mul_pos_right hmul_pos (zpow_pos two_pos (-j)).le)
      rw [abs_of_nonneg hsum_nn]
      exact (mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)).trans
        (by rw [one_mul]; exact (spectralPosSymbol E m).norm_coe_le_norm lam)
  have hpart_lim : ∀ᶠ lam in E.ae,
      Tendsto (fun N ↦ partSum N lam) atTop (𝓝 (spectralPosSymbol E m lam)) := by
    filter_upwards [spectralPosSymbol_ae_eq E hm hfin_m] with lam hlam
    by_cases hpos : 0 < lam
    · obtain ⟨s, hzero, hsum⟩ := exists_finset_sum_dyadicPartitionCutoff hpos
      obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ j ∈ s, j ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ) := by
        refine ⟨s.sup (fun j ↦ j.natAbs), fun j hj ↦ ?_⟩
        rw [Finset.mem_Icc]
        have hle : j.natAbs ≤ s.sup (fun k ↦ k.natAbs) := Finset.le_sup hj
        constructor <;> omega
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
      rw [hpart_eval N lam]
      have hsub : s ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun j hj ↦ by
        have hmem := Finset.mem_Icc.mp (hN₀ j hj)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsum_eq : ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) = 1 := by
        rw [← hsum]
        exact (Finset.sum_subset hsub fun j _ hj ↦ hzero j hj).symm
      rw [hsum_eq, Complex.ofReal_one, one_mul]
    · have h0 : spectralPosSymbol E m lam = 0 := by simpa [hpos] using hlam
      have hpart0 : ∀ N : ℕ, partSum N lam = 0 := fun N ↦ by
        rw [hpart_eval N lam, h0, mul_zero]
      simp only [hpart0, h0, tendsto_const_nhds_iff]
  have htend_N : Tendsto (fun N ↦ E.integral (partSum N) v) atTop
      (𝓝 (spectralMultiplierOnPos E m v)) := by
    rw [spectralMultiplierOnPos_def]
    exact E.tendsto_integral_apply_filter_of_dominated_convergence hpart_bdd hpart_lim v
  refine setLIntegral_enorm_le_of_tendsto_lp htend_N fun N ↦ ?_
  have hsum_ae : ∀ᵐ x ∂μ, ‖(E.integral (partSum N) v : Y → ℂ) x‖ₑ ≤
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖(E.integral (piece j) v : Y → ℂ) x‖ₑ := by
    have hop_sum : E.integral (partSum N) v =
        ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), E.integral (piece j) v := by
      simp [partSum, map_sum]
    rw [hop_sum]
    filter_upwards [Lp.coeFn_finsetSum (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun j ↦ E.integral (piece j) v)] with x hx
    rw [hx, Finset.sum_apply]
    exact eNorm_sum_le _ _
  calc ∫⁻ x in (ball y (2 * r))ᶜ, ‖(E.integral (partSum N) v : Y → ℂ) x‖ₑ ∂μ
      ≤ ∫⁻ x in (ball y (2 * r))ᶜ,
          ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖(E.integral (piece j) v : Y → ℂ) x‖ₑ ∂μ :=
        lintegral_mono_ae (ae_restrict_of_ae hsum_ae)
    _ = ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∫⁻ x in (ball y (2 * r))ᶜ, ‖(E.integral (piece j) v : Y → ℂ) x‖ₑ ∂μ :=
        lintegral_finsetSum' _ fun j _ ↦ (Lp.aestronglyMeasurable _).eNorm.restrict
    _ ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ENNReal.ofReal (C_0 * min ((1 + r * Real.sqrt ((2 : ℝ) ^ j)) ^ (-δ))
            (r ^ 2 * (2 : ℝ) ^ j)) * M_e * ∫⁻ z, ‖(b : Y → ℂ) z‖ₑ ∂μ :=
        Finset.sum_le_sum fun j _ ↦ hpiece_bound j
    _ = (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ENNReal.ofReal (C_0 * min ((1 + r * Real.sqrt ((2 : ℝ) ^ j)) ^ (-δ))
            (r ^ 2 * (2 : ℝ) ^ j))) * M_e * ∫⁻ z, ‖(b : Y → ℂ) z‖ₑ ∂μ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ ENNReal.ofReal (C_0 * G_δ) * M_e * ∫⁻ z, ‖(b : Y → ℂ) z‖ₑ ∂μ := by
        gcongr
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by
          have h1 : 0 ≤ (1 + r * Real.sqrt ((2 : ℝ) ^ j)) ^ (-δ) := by positivity
          have h2 : 0 ≤ r ^ 2 * (2 : ℝ) ^ j := by positivity
          exact mul_nonneg hC0.le (le_min h1 h2)), ← Finset.mul_sum]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (finset_sum_dyadic_min_le hδ hr N) hC0.le)

end DuongMcIntosh

end MeasureTheory
