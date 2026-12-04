/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import PaperLib.Analysis.MumfordShah.Cracktip
public import PaperLib.Analysis.MumfordShah.Defs

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PaperLib.Analysis.CalculusOfVariations.MumfordShah.RegularArcGeometry
import PaperLib.Analysis.MumfordShah.Basic
import PaperLib.Analysis.MumfordShah.HalfLineRigidity
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.PDE.EnergyForm.HyperplaneReflection
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement

/-!
# Even Harmonic Reflection and Liouville Classification on the Slit Plane

This module proves that every harmonic absolute global minimizer `(uLim, cracktipSet)` of the
planar Mumford–Shah functional whose Dirichlet energy grows at most linearly on balls
(`∫_{B_R \ K_*} |∇uLim|² ≤ 2π R`) has the square-root profile `uLim z = b * (z ^ (1 / 2)).im + c`
on `cracktipSetᶜ = Complex.slitPlane`.

The proof proceeds in three steps:
1. Testing global minimality against one-sided smooth perturbations supported on the upper (and, by
   conjugation, lower) side of `cracktipSet` establishes the weak homogeneous Neumann equation and
   yields local even harmonic extensions across the negative real axis via
   `PaperLib.MumfordShah.exists_w1p_evenReflection_neumann_complex`.
2. Conformal pullback by `w ↦ w ^ 2` produces an even harmonic function `V` on `ℂ \ {0}` with
   quadratic Dirichlet energy growth `≤ 4π ρ²` and hence uniformly bounded gradient `‖∇V‖ ≤ 8`.
3. Riemann's removable singularity theorem and Liouville's theorem show that `∂_x V - i ∂_y V` is
   constant; evenness forces `∂_x V = 0`, yielding `V(w) = b w.im + c`.

## Main results

- `PaperLib.MumfordShah.exists_linear_cracktip_profile_of_absoluteGlobalMinimizer`

## References

- A. Bonnet, *On the regularity of edges in image segmentation*, Ann. Inst. H. Poincaré C Anal.
  Non Linéaire **13** (1996), no. 4, 485–528. DOI: `10.1016/s0294-1449(16)30111-1`.
- A. Bonnet and G. David, *Cracktip is a global Mumford–Shah minimizer*, Astérisque **274**
  (2001), vi+259 pp.
- C. De Lellis and M. Focardi, *The Regularity Theory for the Mumford–Shah Functional on the
  Plane*, Lecture Notes in Mathematics, vol. 2354, Springer, Cham, 2024.
  DOI: `10.1007/978-3-031-59907-1`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace MeasureTheory NNReal

namespace PaperLib.MumfordShah

/-! ### Elementary planar linear-algebra and determinant identities -/

private theorem opNorm_clm_complex_sq (L : ℂ →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = (L 1) ^ 2 + (L Complex.I) ^ 2 := by
  set v : ℂ := (InnerProductSpace.toDual ℝ ℂ).symm L
  have hnorm : ‖L‖ = ‖v‖ := ((InnerProductSpace.toDual ℝ ℂ).symm.norm_map L).symm
  have hre : L 1 = v.re := by
    have h : ⟪v, (1 : ℂ)⟫_ℝ = L 1 := InnerProductSpace.toDual_symm_apply
    rw [← h, Complex.inner]; simp
  have him : L Complex.I = v.im := by
    have h : ⟪v, Complex.I⟫_ℝ = L Complex.I := InnerProductSpace.toDual_symm_apply
    rw [← h, Complex.inner]; simp
  rw [hnorm, hre, him, Complex.sq_norm, Complex.normSq_apply, sq, sq]

private theorem det_clm_complex (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  change LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI]

private theorem complex_inner_basis (z w : ℂ) :
    ⟪z, w⟫_ℝ = z.re * w.re + z.im * w.im := by
  simp [Complex.inner, mul_comm]

private theorem volume_im_eq_zero' : volume ({z : ℂ | z.im = 0} : Set ℂ) = 0 := by
  have hsub : ({z : ℂ | z.im = 0} : Set ℂ) = (Submodule.span ℝ {(1 : ℂ)} : Set ℂ) := by
    ext z
    simp only [mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_span_singleton, Complex.real_smul,
      mul_one]
    exact ⟨fun h ↦ ⟨z.re, Complex.ext rfl h.symm⟩, fun ⟨r, hr⟩ ↦ by rw [← hr]; simp⟩
  rw [hsub]
  refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
  have hI : Complex.I ∈ Submodule.span ℝ {(1 : ℂ)} := htop ▸ Submodule.mem_top
  rw [Submodule.mem_span_singleton] at hI
  obtain ⟨r, hr⟩ := hI
  have := congrArg Complex.im hr
  simp at this

private theorem volume_re_eq_zero : volume ({w : ℂ | w.re = 0} : Set ℂ) = 0 := by
  have hpre : (fun w : ℂ ↦ Complex.I * w) ⁻¹' {z : ℂ | z.im = 0} = {w : ℂ | w.re = 0} := by
    ext w; simp
  have hmp : MeasurePreserving (fun w : ℂ ↦ Complex.I * w) volume volume := by
    let l : ℂ ≃ₗᵢ[ℝ] ℂ :=
      { toFun := fun w ↦ Complex.I * w
        invFun := fun w ↦ -Complex.I * w
        left_inv := fun w ↦ by simp [← mul_assoc]
        right_inv := fun w ↦ by simp [← mul_assoc]
        map_add' := fun a b ↦ mul_add Complex.I a b
        map_smul' := fun r w ↦ by simp [Complex.real_smul, mul_left_comm]
        norm_map' := fun w ↦ by simp }
    exact l.measurePreserving
  rw [← hpre, hmp.measure_preimage
    (isClosed_eq Complex.continuous_im continuous_const).measurableSet.nullMeasurableSet]
  exact volume_im_eq_zero'

private theorem harmonicAt_comp_sq {U : ℂ → ℝ} {w : ℂ} (hU : HarmonicAt U (w ^ 2)) :
    HarmonicAt (fun z : ℂ ↦ U (z ^ 2)) w := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_setOfPred_harmonicAt U) (w ^ 2) hU
  have hUb : HarmonicOnNhd U (ball (w ^ 2) r) := fun z hz ↦ hball hz
  obtain ⟨F, hF, hFeq⟩ := hUb.exists_analyticOnNhd_ball_re_eq
  have hsq_cont : Continuous (fun z : ℂ ↦ z ^ 2) := by fun_prop
  have hmem : (fun z : ℂ ↦ z ^ 2) ⁻¹' ball (w ^ 2) r ∈ 𝓝 w :=
    hsq_cont.continuousAt.preimage_mem_nhds (ball_mem_nhds (w ^ 2) hr)
  have heq : (fun z : ℂ ↦ U (z ^ 2)) =ᶠ[𝓝 w] fun z : ℂ ↦ (F (z ^ 2)).re :=
    Filter.eventually_of_mem hmem fun z hz ↦ (hFeq hz).symm
  have hana : AnalyticAt ℂ (fun z : ℂ ↦ F (z ^ 2)) w :=
    AnalyticAt.comp (g := F) (f := fun z : ℂ ↦ z ^ 2) (hF (w ^ 2) (mem_ball_self hr))
      ((analyticAt_id (𝕜 := ℂ) (z := w)).pow 2)
  exact (harmonicAt_congr_nhds heq).2 hana.harmonicAt_re

private noncomputable def negConjLIE : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := -star z
  invFun z := -star z
  left_inv z := by simp
  right_inv z := by simp
  map_add' a b := by simp [add_comm]
  map_smul' r z := by simp [Complex.real_smul]
  norm_map' z := by simp

private theorem volume_real_ball_complex' (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = Real.pi * r ^ 2 := by
  simp [Measure.real, Complex.volume_ball, ENNReal.toReal_ofReal hr, mul_comm]

/-! ### Step 1: Even harmonic reflection and Liouville classification on `cracktipSetᶜ` -/

/-- One-sided even harmonic extension of an absolute global minimizer across the upper edge of
`cracktipSet`. -/
private theorem exists_even_harmonic_extension_upper {uLim : ℂ → ℝ}
    (huLim : HarmonicOnNhd uLim cracktipSetᶜ)
    (hglob : IsAbsoluteGlobalMinimizer uLim cracktipSet)
    (hen : ∀ R : ℝ, 0 < R →
      ∫⁻ z in ball (0 : ℂ) R \ cracktipSet, ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (2 * Real.pi * R))
    {x₀ ε : ℝ} (hx₀ : x₀ < 0) (hε : 0 < ε) (hεx : ε < -x₀) :
    ∃ U : ℂ → ℝ, HarmonicOnNhd U (ball (x₀ : ℂ) ε) ∧
      (∀ z ∈ ball (x₀ : ℂ) ε, U (star z) = U z) ∧
      (∀ z ∈ ball (x₀ : ℂ) ε, 0 < z.im → U z = uLim z) := by
  have hcr_int : (Opens.interior cracktipSetᶜ : Set ℂ) = cracktipSetᶜ :=
    isClosed_cracktipSet.isOpen_compl.interior_eq
  let v : ℂ → ℝ := fun z ↦ uLim (z + (x₀ : ℂ))
  have hv_harm : HarmonicOnNhd v (upperHalfBallC ε) := by
    intro z hz
    have hz' := mem_upperHalfBallC.1 hz
    have hz_cr : z + (x₀ : ℂ) ∈ cracktipSetᶜ := fun hmem ↦ by
      have him : (z + (x₀ : ℂ)).im = 0 := (mem_cracktipSet_iff.1 hmem).1
      simp only [Complex.add_im, Complex.ofReal_im, add_zero] at him
      linarith [hz'.2]
    exact (TauCeti.harmonicAt_comp_add_right_iff (a := (x₀ : ℂ))).2 (huLim _ hz_cr)
  have hv_cd1 : ContDiffOn ℝ 1 v (upperHalfBallC ε) := hv_harm.contDiffOn.of_le (by norm_num)
  have hv_wkp : TauCeti.MemWkpLoc 2 (upperHalfBallC ε) 1 v :=
    hv_cd1.memWkpLoc (Ω := ⟨upperHalfBallC ε, isOpen_upperHalfBallC ε⟩) Subset.rfl
  have hDv : TauCeti.HasWeakFDerivOn volume ⟨upperHalfBallC ε, isOpen_upperHalfBallC ε⟩
      v (fderiv ℝ v) := hv_cd1.hasWeakFDerivOn_fderiv
  have hDvL2 : MemLp (fderiv ℝ v) 2 (volume.restrict (upperHalfBallC ε)) := by
    have hcont : ContinuousOn (fderiv ℝ v) (upperHalfBallC ε) :=
      hv_cd1.continuousOn_fderiv_of_isOpen (isOpen_upperHalfBallC ε) le_rfl
    rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
      (hcont.aestronglyMeasurable (isOpen_upperHalfBallC ε).measurableSet),
      eLpNorm'_eq_lintegral_eNorm]
    have hR : 0 < -x₀ + ε := by linarith
    have hsub : (fun z : ℂ ↦ z + (x₀ : ℂ)) '' upperHalfBallC ε ⊆
        ball (0 : ℂ) (-x₀ + ε) \ cracktipSet := by
      rintro _ ⟨z, hz, rfl⟩
      have hz' := mem_upperHalfBallC.1 hz
      refine ⟨?_, fun hmem ↦ by
        have him : (z + (x₀ : ℂ)).im = 0 := (mem_cracktipSet_iff.1 hmem).1
        simp only [Complex.add_im, Complex.ofReal_im, add_zero] at him; linarith [hz'.2]⟩
      rw [mem_ball, dist_zero_right]
      have hz1 : ‖z‖ < ε := by simpa [mem_ball, dist_zero_right] using hz'.1
      have hx1 : ‖(x₀ : ℂ)‖ = -x₀ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx₀]
      calc ‖z + (x₀ : ℂ)‖ ≤ ‖z‖ + ‖(x₀ : ℂ)‖ := norm_add_le _ _
        _ < -x₀ + ε := by linarith
    have hfd_eq : ∀ z ∈ upperHalfBallC ε,
        fderiv ℝ v z = fderiv ℝ uLim (z + (x₀ : ℂ)) := fun z _ ↦ by
      simpa [v] using fderiv_comp_add_right (f := uLim) (x₀ : ℂ) (x := z)
    have hint_le : ∫⁻ z in upperHalfBallC ε, ‖fderiv ℝ v z‖ₑ ^ (2 : ℝ) ∂volume ≤
        ENNReal.ofReal (2 * Real.pi * (-x₀ + ε)) := by
      have heq1 : ∫⁻ z in upperHalfBallC ε, ‖fderiv ℝ v z‖ₑ ^ (2 : ℝ) ∂volume =
          ∫⁻ z in upperHalfBallC ε,
            ENNReal.ofReal (‖fderiv ℝ uLim (z + (x₀ : ℂ))‖ ^ 2) ∂volume := by
        refine setLIntegral_congr_fun (isOpen_upperHalfBallC ε).measurableSet fun z hz ↦ ?_
        rw [hfd_eq z hz, ENNReal.rpow_ofNat, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [heq1]
      have hmp := measurePreserving_add_right volume (x₀ : ℂ)
      have hemb : MeasurableEmbedding (fun z : ℂ ↦ z + (x₀ : ℂ)) :=
        (Homeomorph.addRight (x₀ : ℂ)).toMeasurableEquiv.measurableEmbedding
      have hpre : (fun z : ℂ ↦ z + (x₀ : ℂ)) ⁻¹' ((fun z : ℂ ↦ z + (x₀ : ℂ)) '' upperHalfBallC ε) =
          upperHalfBallC ε := Set.preimage_image_eq _ (add_left_injective _)
      calc ∫⁻ z in upperHalfBallC ε, ENNReal.ofReal (‖fderiv ℝ uLim (z + (x₀ : ℂ))‖ ^ 2) ∂volume
          = ∫⁻ w in (fun z : ℂ ↦ z + (x₀ : ℂ)) '' upperHalfBallC ε,
              ENNReal.ofReal (‖fderiv ℝ uLim w‖ ^ 2) ∂volume := by
            have hmp' := hmp.restrict_preimage_emb hemb
              ((fun z : ℂ ↦ z + (x₀ : ℂ)) '' upperHalfBallC ε)
            rw [hpre] at hmp'
            exact hmp'.lintegral_comp_emb hemb (fun w ↦ ENNReal.ofReal (‖fderiv ℝ uLim w‖ ^ 2))
        _ ≤ ∫⁻ w in ball (0 : ℂ) (-x₀ + ε) \ cracktipSet,
              ENNReal.ofReal (‖fderiv ℝ uLim w‖ ^ 2) ∂volume := lintegral_mono_set hsub
        _ ≤ ENNReal.ofReal (2 * Real.pi * (-x₀ + ε)) := hen (-x₀ + ε) hR
    refine lt_of_le_of_lt (ENNReal.rpow_le_rpow hint_le (by positivity)) ?_
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  -- Weak homogeneous Neumann equation on `upperHalfBallE2 ε` from one-sided variations of `hglob`.
  have hNeumann : ∀ φ : 𝓓((⟨ball (0 : E2) ε, isOpen_ball⟩ : Opens E2), ℝ),
      ∫ x in upperHalfBallE2 ε,
        TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (∇ (φ : E2 → ℝ) x)
          (complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm
            (fderiv ℝ v (complexToE2.symm x)))) = 0 := by
    intro φ
    let φC : ℂ → ℝ := fun z ↦ (φ : E2 → ℝ) (complexToE2 (z - (x₀ : ℂ)))
    have hφC_cd : ContDiff ℝ 1 φC :=
      ((TestFunction.contDiff φ).of_le (by simp)).comp
        (complexToE2.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const))
    have hφC_zero : ∀ z, z ∉ ball (x₀ : ℂ) ε → φC z = 0 := fun z hz ↦ by
      have hnot : complexToE2 (z - (x₀ : ℂ)) ∉ ball (0 : E2) ε := by
        intro hmem; apply hz
        rw [mem_ball, dist_eq_norm, ← complexToE2.norm_map]
        simpa [mem_ball, dist_zero_right] using hmem
      exact image_eq_zero_of_notMem_tsupport (f := (φ : E2 → ℝ)) fun hm ↦
        hnot (φ.tsupport_subset hm)
    let ψ : ℂ → ℝ := fun z ↦ if 0 < z.im then φC z else 0
    have hψ_cd1 : ContDiffOn ℝ 1 ψ cracktipSetᶜ := by
      intro z hz
      by_cases hpos : 0 < z.im
      · have heq : ψ =ᶠ[𝓝 z] φC :=
          Filter.eventually_of_mem
            ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hpos)
            fun w hw ↦ by
              have hw' : 0 < w.im := hw
              simp [ψ, hw']
        exact (hφC_cd.contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt
      · by_cases hneg : z.im < 0
        · have heq : ψ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem
              ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hneg)
              fun w hw ↦ by
                have hw' : w.im < 0 := hw
                simp [ψ, not_lt.2 hw'.le]
          exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
        · have him0 : z.im = 0 := le_antisymm (not_lt.1 hpos) (not_lt.1 hneg)
          have hre_pos : 0 < z.re := by
            by_contra hle; exact hz (mem_cracktipSet_iff.2 ⟨him0, not_lt.1 hle⟩)
          have heq : ψ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
            refine Filter.eventually_of_mem
              ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre_pos) fun w hw ↦ ?_
            have hw' : 0 < w.re := hw
            have hnotb : w ∉ ball (x₀ : ℂ) ε := by
              rw [mem_ball, dist_eq_norm, not_lt]
              have hre_w : -x₀ < (w - (x₀ : ℂ)).re := by
                simp only [Complex.sub_re, Complex.ofReal_re]; linarith
              calc ε ≤ -x₀ := hεx.le
                _ ≤ (w - (x₀ : ℂ)).re := hre_w.le
                _ ≤ |(w - (x₀ : ℂ)).re| := le_abs_self _
                _ ≤ ‖w - (x₀ : ℂ)‖ := Complex.abs_re_le_norm _
            by_cases hwim : 0 < w.im
            · simp [ψ, hwim, hφC_zero w hnotb]
            · simp [ψ, hwim]
          exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
    -- Compact support of `ψ` inside `ball (x₀ : ℂ) ε`.
    let K_φ : Set ℂ := (fun x : E2 ↦ (x₀ : ℂ) + complexToE2.symm x) '' tsupport (φ : E2 → ℝ)
    have hK_comp : IsCompact K_φ :=
      (TestFunction.hasCompactSupport φ).isCompact.image (by fun_prop)
    have hK_sub : K_φ ⊆ ball (x₀ : ℂ) ε := by
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ ball (0 : E2) ε := φ.tsupport_subset hx
      simpa [mem_ball, dist_eq_norm, dist_zero_right] using hx'
    have hψ_zero_out : ∀ z, z ∉ K_φ → ψ z = 0 := fun z hz ↦ by
      by_cases hpos : 0 < z.im
      · simp only [ψ, hpos, ↓reduceIte, φC]
        have hnot : complexToE2 (z - (x₀ : ℂ)) ∉ tsupport (φ : E2 → ℝ) := fun hm ↦
          hz ⟨complexToE2 (z - (x₀ : ℂ)), hm, by simp⟩
        exact image_eq_zero_of_notMem_tsupport hnot
      · simp [ψ, hpos]
    let Bpos : Set ℂ := ball (x₀ : ℂ) ε ∩ {z : ℂ | 0 < z.im}
    have hBpos_o : IsOpen Bpos :=
      isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
    have hD_uLim_fin : ∫⁻ z in ball (x₀ : ℂ) ε \ cracktipSet,
        ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume < ⊤ := by
      have hsub : ball (x₀ : ℂ) ε \ cracktipSet ⊆ ball (0 : ℂ) (-x₀ + ε) \ cracktipSet :=
        fun z ⟨hzb, hzc⟩ ↦ ⟨by
          rw [mem_ball, dist_zero_right]
          have h1 : ‖z - (x₀ : ℂ)‖ < ε := by simpa [mem_ball, dist_eq_norm] using hzb
          have hx1 : ‖(x₀ : ℂ)‖ = -x₀ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx₀]
          calc ‖z‖ = ‖(z - (x₀ : ℂ)) + (x₀ : ℂ)‖ := by ring_nf
            _ ≤ ‖z - (x₀ : ℂ)‖ + ‖(x₀ : ℂ)‖ := norm_add_le _ _
            _ < -x₀ + ε := by linarith, hzc⟩
      exact lt_of_le_of_lt ((lintegral_mono_set hsub).trans (hen (-x₀ + ε) (by linarith)))
        ENNReal.ofReal_lt_top
    -- First-order optimality `0 ≤ 2 t I + t^2 J` for all `t : ℝ`.
    have hBpos_cr : Bpos ⊆ cracktipSetᶜ := fun z hz hmem ↦ by
      have hz2 : 0 < z.im := hz.2
      linarith [(mem_cracktipSet_iff.1 hmem).1]
    have hgu_L2 : IntegrableOn (fun z ↦ ‖fderiv ℝ uLim z‖ ^ 2) Bpos volume := by
      have hcont : ContinuousOn (fun z ↦ ‖fderiv ℝ uLim z‖ ^ 2) Bpos :=
        (((huLim.contDiffOn.of_le (by norm_num)).continuousOn_fderiv_of_isOpen
          isClosed_cracktipSet.isOpen_compl le_rfl).mono hBpos_cr).norm.pow 2
      refine ⟨hcont.aestronglyMeasurable hBpos_o.measurableSet, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      have hBpos_sub : Bpos ⊆ ball (x₀ : ℂ) ε \ cracktipSet :=
        fun z hz ↦ ⟨hz.1, hBpos_cr hz⟩
      exact lt_of_le_of_lt (lintegral_mono_set hBpos_sub) hD_uLim_fin
    have hgφ_bd : ∃ M : ℝ, ∀ z ∈ Bpos, ‖fderiv ℝ φC z‖ ≤ M := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (x₀ : ℂ) ε).exists_bound_of_continuousOn
        (hφC_cd.continuous_fderiv (by simp)).continuousOn
      exact ⟨M, fun z hz ↦ hM z (ball_subset_closedBall hz.1)⟩
    obtain ⟨Mφ, hMφ⟩ := hgφ_bd
    have hMφ0 : 0 ≤ max Mφ 0 := le_max_right _ _
    have hgφ_L2 : IntegrableOn (fun z ↦ ‖fderiv ℝ φC z‖ ^ 2) Bpos volume := by
      refine IntegrableOn.mono_set (t := ball (x₀ : ℂ) ε) ?_ inter_subset_left
      refine ((isCompact_closedBall (x₀ : ℂ) ε).exists_bound_of_continuousOn
        (((hφC_cd.continuous_fderiv (by simp)).norm.pow 2).continuousOn)).elim fun C hC ↦ ?_
      exact (((hφC_cd.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (x₀ : ℂ) ε)).mono_set ball_subset_closedBall
    let gU : ℂ → ℂ := fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ uLim z)
    let gΦ : ℂ → ℂ := fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ φC z)
    have hcross_int : IntegrableOn (fun z ↦ ⟪gU z, gΦ z⟫_ℝ) Bpos volume := by
      have hcont : ContinuousOn (fun z ↦ ⟪gU z, gΦ z⟫_ℝ) Bpos := by
        have h1 : ContinuousOn gU Bpos :=
          (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_continuousOn <|
            (((huLim.contDiffOn.of_le (by norm_num)).continuousOn_fderiv_of_isOpen
              isClosed_cracktipSet.isOpen_compl le_rfl).mono hBpos_cr)
        have h2 : ContinuousOn gΦ Bpos :=
          (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_continuousOn
            (hφC_cd.continuous_fderiv (by simp)).continuousOn
        exact h1.inner h2
      have hdom : IntegrableOn (fun z ↦ (‖fderiv ℝ uLim z‖ ^ 2 + ‖fderiv ℝ φC z‖ ^ 2) / 2)
          Bpos volume := (hgu_L2.add hgφ_L2).div_const 2
      refine hdom.mono' (hcont.aestronglyMeasurable hBpos_o.measurableSet) ?_
      filter_upwards [ae_restrict_mem hBpos_o.measurableSet] with z _
      rw [Real.norm_eq_abs]
      have h1 : |⟪gU z, gΦ z⟫_ℝ| ≤ ‖gU z‖ * ‖gΦ z‖ := abs_real_inner_le_norm _ _
      have h2 : ‖gU z‖ = ‖fderiv ℝ uLim z‖ := (InnerProductSpace.toDual ℝ ℂ).symm.norm_map _
      have h3 : ‖gΦ z‖ = ‖fderiv ℝ φC z‖ := (InnerProductSpace.toDual ℝ ℂ).symm.norm_map _
      rw [h2, h3] at h1
      nlinarith [sq_nonneg (‖fderiv ℝ uLim z‖ - ‖fderiv ℝ φC z‖)]
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (∫ z in Bpos, ⟪gU z, gΦ z⟫_ℝ ∂volume) +
        t ^ 2 * (∫ z in Bpos, ‖fderiv ℝ φC z‖ ^ 2 ∂volume) := by
      intro t
      let w : ℂ → ℝ := fun z ↦ uLim z + t * ψ z
      have hw_cd1 : ContDiffOn ℝ 1 w cracktipSetᶜ :=
        (huLim.contDiffOn.of_le (by norm_num)).add (contDiffOn_const.mul hψ_cd1)
      have hw_adm : IsMSAdmissible w cracktipSet := by
        refine isMSAdmissible_iff.2 ⟨isClosed_cracktipSet,
          (hcr_int ▸ hw_cd1).memWkpLoc (Ω := Opens.interior cracktipSetᶜ) (by rw [hcr_int]),
          fun B' hB'o hB'b ↦ ?_⟩
        rw [mumfordShahEnergy_def]
        refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
        · have hD_u := hglob.isMSAdmissible.mumfordShahEnergy_lt_top hB'o hB'b
          rw [mumfordShahEnergy_def] at hD_u
          have hDu_lt :
              dirichletEnergyOn (Opens.interior cracktipSetᶜ) uLim (B' \ cracktipSet) < ⊤ :=
            lt_of_le_of_lt le_self_add hD_u
          rw [dirichletEnergyOn_eq_lintegral_fderiv_of_contDiffOn (by rw [hcr_int]; exact hw_cd1)
            (by rw [hcr_int]; exact fun _ h ↦ h.2)]
          rw [dirichletEnergyOn_eq_lintegral_fderiv_of_contDiffOn
            (by rw [hcr_int]; exact huLim.contDiffOn.of_le (by norm_num))
            (by rw [hcr_int]; exact fun _ h ↦ h.2)] at hDu_lt
          have hpart : B' \ cracktipSet ⊆ ((B' \ cracktipSet) \ Bpos) ∪ Bpos :=
            fun z hz ↦ by by_cases h : z ∈ Bpos <;> [exact Or.inr h; exact Or.inl ⟨hz, h⟩]
          have h1 : ∫⁻ z in (B' \ cracktipSet) \ Bpos,
              ENNReal.ofReal (‖fderiv ℝ w z‖ ^ 2) ∂volume ≤
              ∫⁻ z in B' \ cracktipSet, ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume := by
            have heq : ∀ z ∈ (B' \ cracktipSet) \ Bpos, fderiv ℝ w z = fderiv ℝ uLim z := by
              intro z ⟨⟨_, hzc⟩, hnot⟩
              have hev : w =ᶠ[𝓝 z] uLim := by
                by_cases hzb : z ∈ ball (x₀ : ℂ) ε
                · have hle : z.im ≤ 0 := not_lt.1 fun hpos ↦ hnot ⟨hzb, hpos⟩
                  have hlt : z.im < 0 := lt_of_le_of_ne hle fun him0 ↦ by
                    have hre : 0 < z.re := by
                      by_contra hre; exact hzc (mem_cracktipSet_iff.2 ⟨him0, not_lt.1 hre⟩)
                    have : ε ≤ ‖z - (x₀ : ℂ)‖ := by
                      have hre_w : -x₀ < (z - (x₀ : ℂ)).re := by simp; linarith
                      calc ε ≤ -x₀ := hεx.le
                        _ ≤ (z - (x₀ : ℂ)).re := hre_w.le
                        _ ≤ |(z - (x₀ : ℂ)).re| := le_abs_self _
                        _ ≤ ‖z - (x₀ : ℂ)‖ := Complex.abs_re_le_norm _
                    linarith [show ‖z - (x₀ : ℂ)‖ < ε by simpa [mem_ball, dist_eq_norm] using hzb]
                  exact Filter.eventually_of_mem
                    ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hlt)
                    fun y hy ↦ by
                      have hy' : y.im < 0 := hy
                      simp [w, ψ, not_lt.2 hy'.le]
                · exact Filter.eventually_of_mem
                    (hK_comp.isClosed.isOpen_compl.mem_nhds fun hk ↦ hzb (hK_sub hk))
                    fun y hy ↦ by simp [w, hψ_zero_out y hy]
              exact hev.fderiv_eq
            rw [setLIntegral_congr_fun
              (((hB'o.sdiff isClosed_cracktipSet).measurableSet).diff hBpos_o.measurableSet)
              fun z hz ↦ by rw [heq z hz]]
            exact lintegral_mono_set Set.sdiff_subset
          have h2 : ∫⁻ z in Bpos, ENNReal.ofReal (‖fderiv ℝ w z‖ ^ 2) ∂volume < ⊤ := by
            have hpw : ∀ z ∈ Bpos, ‖fderiv ℝ w z‖ ^ 2 ≤
                2 * ‖fderiv ℝ uLim z‖ ^ 2 + 2 * t ^ 2 * ‖fderiv ℝ φC z‖ ^ 2 := by
              intro z hz
              have hev : w =ᶠ[𝓝 z] fun y ↦ uLim y + t * φC y :=
                Filter.eventually_of_mem (hBpos_o.mem_nhds hz) fun y hy ↦ by
                  have hy2 : 0 < y.im := hy.2
                  simp [w, ψ, hy2]
              rw [hev.fderiv_eq]
              have hdu : DifferentiableAt ℝ uLim z :=
                (huLim z (hBpos_cr hz)).1.differentiableAt (by norm_num)
              have hdφ : DifferentiableAt ℝ φC z :=
                (hφC_cd.differentiable (by simp)) z
              rw [fderiv_fun_add hdu (hdφ.const_mul t), fderiv_const_mul hdφ]
              have htri := norm_add_le (fderiv ℝ uLim z) (t • fderiv ℝ φC z)
              rw [norm_smul, Real.norm_eq_abs] at htri
              nlinarith [norm_nonneg (fderiv ℝ uLim z + t • fderiv ℝ φC z),
                sq_nonneg (‖fderiv ℝ uLim z‖ - |t| * ‖fderiv ℝ φC z‖), sq_abs t]
            have hint2 : IntegrableOn
                (fun z ↦ 2 * ‖fderiv ℝ uLim z‖ ^ 2 + 2 * t ^ 2 * ‖fderiv ℝ φC z‖ ^ 2)
                Bpos volume := (hgu_L2.const_mul 2).add (hgφ_L2.const_mul (2 * t ^ 2))
            calc ∫⁻ z in Bpos, ENNReal.ofReal (‖fderiv ℝ w z‖ ^ 2) ∂volume
                ≤ ∫⁻ z in Bpos, ENNReal.ofReal
                    (2 * ‖fderiv ℝ uLim z‖ ^ 2 + 2 * t ^ 2 * ‖fderiv ℝ φC z‖ ^ 2) ∂volume :=
                  setLIntegral_mono_ae' hBpos_o.measurableSet
                    (Eventually.of_forall fun z hz ↦ ENNReal.ofReal_le_ofReal (hpw z hz))
              _ < ⊤ := by
                  rw [← hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)]
                  exact hint2.hasFiniteIntegral
          exact lt_of_le_of_lt ((lintegral_mono_set hpart).trans (lintegral_union_le _ _ _))
            (ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt h1 hDu_lt, h2⟩)
        · have hH := hglob.isMSAdmissible.mumfordShahEnergy_lt_top hB'o hB'b
          rw [mumfordShahEnergy_def] at hH
          exact lt_of_le_of_lt le_add_self hH
      have hagree : AgreesOutsideCompactIn uLim cracktipSet w cracktipSet (ball (x₀ : ℂ) ε) := by
        refine agreesOutsideCompactIn_iff.2 ⟨K_φ, hK_comp, hK_sub, rfl, ?_⟩
        filter_upwards [ae_restrict_mem
          (hK_comp.isClosed.isOpen_compl.sdiff isClosed_cracktipSet).measurableSet] with z hz
        simp [w, hψ_zero_out z hz.1]
      have hle := hglob.energy_le isOpen_ball isBounded_ball hw_adm hagree
      rw [mumfordShahEnergy_def, mumfordShahEnergy_def] at hle
      have hH_ne : μH[1] (cracktipSet ∩ ball (x₀ : ℂ) ε) ≠ ⊤ := by
        have hlt := hglob.isMSAdmissible.mumfordShahEnergy_lt_top isOpen_ball isBounded_ball
          (B := ball (x₀ : ℂ) ε)
        rw [mumfordShahEnergy_def] at hlt
        exact (lt_of_le_of_lt le_add_self hlt).ne
      have hD_le := ENNReal.le_of_add_le_add_right hH_ne hle
      rw [dirichletEnergyOn_eq_lintegral_fderiv_of_contDiffOn
        (by rw [hcr_int]; exact huLim.contDiffOn.of_le (by norm_num))
        (by rw [hcr_int]; exact fun _ h ↦ h.2),
        dirichletEnergyOn_eq_lintegral_fderiv_of_contDiffOn
        (by rw [hcr_int]; exact hw_cd1)
        (by rw [hcr_int]; exact fun _ h ↦ h.2)] at hD_le
      -- Split `ball x₀ ε \ cracktipSet` into `Bpos` and `Bneg := ball x₀ ε ∩ {im < 0}`.
      let Bneg : Set ℂ := ball (x₀ : ℂ) ε ∩ {z : ℂ | z.im < 0}
      have hBneg_o : IsOpen Bneg :=
        isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)
      have hsplit : ball (x₀ : ℂ) ε \ cracktipSet = Bpos ∪ Bneg := by
        ext z
        simp only [Bpos, Bneg, Set.mem_sdiff, mem_union, mem_inter_iff, mem_ofPred_eq,
          mem_cracktipSet_iff]
        constructor
        · rintro ⟨hzb, hnc⟩
          rcases lt_trichotomy z.im 0 with hlt | heq | hgt
          · exact Or.inr ⟨hzb, hlt⟩
          · exfalso
            have hre : 0 < z.re := by
              by_contra hle; exact hnc ⟨heq, not_lt.1 hle⟩
            have hge : ε ≤ ‖z - (x₀ : ℂ)‖ := by
              have hre_w : -x₀ < (z - (x₀ : ℂ)).re := by simp; linarith
              calc ε ≤ -x₀ := hεx.le
                _ ≤ (z - (x₀ : ℂ)).re := hre_w.le
                _ ≤ |(z - (x₀ : ℂ)).re| := le_abs_self _
                _ ≤ ‖z - (x₀ : ℂ)‖ := Complex.abs_re_le_norm _
            linarith [show ‖z - (x₀ : ℂ)‖ < ε by simpa [mem_ball, dist_eq_norm] using hzb]
          · exact Or.inl ⟨hzb, hgt⟩
        · rintro (⟨hzb, hgt⟩ | ⟨hzb, hlt⟩)
          · exact ⟨hzb, fun h ↦ by linarith [h.1]⟩
          · exact ⟨hzb, fun h ↦ by linarith [h.1]⟩
      have hdisj : Disjoint Bpos Bneg :=
        disjoint_left.2 fun z h1 h2 ↦ by
          have h1' : 0 < z.im := h1.2
          have h2' : z.im < 0 := h2.2
          linarith
      rw [hsplit, lintegral_union hBneg_o.measurableSet hdisj,
        lintegral_union hBneg_o.measurableSet hdisj] at hD_le
      have hneg_eq : ∫⁻ z in Bneg, ENNReal.ofReal (‖fderiv ℝ w z‖ ^ 2) ∂volume =
          ∫⁻ z in Bneg, ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume := by
        refine setLIntegral_congr_fun hBneg_o.measurableSet fun z hz ↦ ?_
        have hev : w =ᶠ[𝓝 z] uLim :=
          Filter.eventually_of_mem (hBneg_o.mem_nhds hz) fun y hy ↦ by
            have hy2 : y.im < 0 := hy.2
            simp [w, ψ, not_lt.2 hy2.le]
        rw [hev.fderiv_eq]
      have hneg_ne : ∫⁻ z in Bneg, ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume ≠ ⊤ :=
        (lt_of_le_of_lt (lintegral_mono_set (by rw [hsplit]; exact subset_union_right))
          hD_uLim_fin).ne
      rw [hneg_eq] at hD_le
      have hpos_le := ENNReal.le_of_add_le_add_right hneg_ne hD_le
      -- Expand `‖fderiv ℝ w z‖ ^ 2` on `Bpos`.
      have hexp : ∀ z ∈ Bpos, ‖fderiv ℝ w z‖ ^ 2 =
          ‖fderiv ℝ uLim z‖ ^ 2 + 2 * t * ⟪gU z, gΦ z⟫_ℝ + t ^ 2 * ‖fderiv ℝ φC z‖ ^ 2 := by
        intro z hz
        have hev : w =ᶠ[𝓝 z] fun y ↦ uLim y + t * φC y :=
          Filter.eventually_of_mem (hBpos_o.mem_nhds hz) fun y hy ↦ by
            have hy2 : 0 < y.im := hy.2
            simp [w, ψ, hy2]
        rw [hev.fderiv_eq]
        have hdu : DifferentiableAt ℝ uLim z :=
          (huLim z (hBpos_cr hz)).1.differentiableAt (by norm_num)
        have hdφ : DifferentiableAt ℝ φC z := (hφC_cd.differentiable (by simp)) z
        rw [fderiv_fun_add hdu (hdφ.const_mul t), fderiv_const_mul hdφ]
        have hiso : ‖fderiv ℝ uLim z + t • fderiv ℝ φC z‖ = ‖gU z + t • gΦ z‖ := by
          have := (InnerProductSpace.toDual ℝ ℂ).symm.norm_map (fderiv ℝ uLim z + t • fderiv ℝ φC z)
          simpa [gU, gΦ, map_add, map_smul] using this.symm
        have h1 : ‖gU z‖ = ‖fderiv ℝ uLim z‖ := (InnerProductSpace.toDual ℝ ℂ).symm.norm_map _
        have h2 : ‖gΦ z‖ = ‖fderiv ℝ φC z‖ := (InnerProductSpace.toDual ℝ ℂ).symm.norm_map _
        rw [hiso, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right, h1, h2]
        ring
      have hint_w : IntegrableOn (fun z ↦ ‖fderiv ℝ w z‖ ^ 2) Bpos volume := by
        refine ((hgu_L2.add (hcross_int.const_mul (2 * t))).add
          (hgφ_L2.const_mul (t ^ 2))).congr_fun (fun z hz ↦ (hexp z hz).symm) hBpos_o.measurableSet
      rw [← ofReal_integral_eq_lintegral_ofReal hgu_L2 (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hint_w (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)] at hpos_le
      have hint_eq : ∫ z in Bpos, ‖fderiv ℝ w z‖ ^ 2 ∂volume =
          (∫ z in Bpos, ‖fderiv ℝ uLim z‖ ^ 2 ∂volume) +
            2 * t * (∫ z in Bpos, ⟪gU z, gΦ z⟫_ℝ ∂volume) +
            t ^ 2 * (∫ z in Bpos, ‖fderiv ℝ φC z‖ ^ 2 ∂volume) := by
        have h1 : Integrable (fun z ↦ ‖fderiv ℝ uLim z‖ ^ 2 + 2 * t * ⟪gU z, gΦ z⟫_ℝ)
            (volume.restrict Bpos) :=
          (hgu_L2.add (hcross_int.const_mul (2 * t))).congr (Eventually.of_forall fun _ ↦ rfl)
        rw [setIntegral_congr_fun hBpos_o.measurableSet hexp,
          integral_add (f := fun z ↦ ‖fderiv ℝ uLim z‖ ^ 2 + 2 * t * ⟪gU z, gΦ z⟫_ℝ)
            (g := fun z ↦ t ^ 2 * ‖fderiv ℝ φC z‖ ^ 2) h1 (hgφ_L2.const_mul (t ^ 2)),
          integral_add (f := fun z ↦ ‖fderiv ℝ uLim z‖ ^ 2)
            (g := fun z ↦ 2 * t * ⟪gU z, gΦ z⟫_ℝ) hgu_L2 (hcross_int.const_mul (2 * t)),
          integral_const_mul, integral_const_mul]
      linarith
    -- A nonnegative quadratic `2 t I + t^2 J ≥ 0` for all `t` has `I = 0`.
    have hI_zero : ∫ z in Bpos, ⟪gU z, gΦ z⟫_ℝ ∂volume = 0 := by
      set I := ∫ z in Bpos, ⟪gU z, gΦ z⟫_ℝ ∂volume
      set J := ∫ z in Bpos, ‖fderiv ℝ φC z‖ ^ 2 ∂volume
      have hJ : 0 ≤ J := integral_nonneg fun _ ↦ sq_nonneg _
      by_contra hI
      have hval := hquad (-I / (J + 1))
      have hpos1 : 0 < J + 1 := by linarith
      have hneg : 2 * (-I / (J + 1)) * I + (-I / (J + 1)) ^ 2 * J < 0 := by
        have hcalc : 2 * (-I / (J + 1)) * I + (-I / (J + 1)) ^ 2 * J =
            -(I ^ 2 * (J + 2)) / (J + 1) ^ 2 := by field_simp [hpos1.ne']; ring
        rw [hcalc]
        exact div_neg_of_neg_of_pos (neg_lt_zero.2 (mul_pos (sq_pos_of_ne_zero hI) (by linarith)))
          (sq_pos_of_pos hpos1)
      linarith
    -- Transport `∫_{Bpos} ⟪gU z, gΦ z⟫ = 0` to `upperHalfBallE2 ε`.
    let T : E2 ≃ᵃⁱ[ℝ] ℂ :=
      complexToE2.symm.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ (x₀ : ℂ))
    have hT_apply : ∀ x : E2, T x = complexToE2.symm x + (x₀ : ℂ) := fun x ↦ by
      simp [T, add_comm]
    have hT_pre : T ⁻¹' Bpos = upperHalfBallE2 ε := by
      ext x
      rw [mem_preimage, mem_upperHalfBallE2]
      simp only [Bpos, mem_inter_iff, mem_ball, dist_eq_norm, sub_zero, mem_ofPred_eq,
        hT_apply, add_sub_cancel_right, LinearIsometryEquiv.norm_map, Complex.add_im,
        Complex.ofReal_im, add_zero, complexToE2_symm_im]
    have hT_mp : MeasurePreserving T volume volume := by
      have h1 : (T : E2 → ℂ) = (fun z ↦ z + (x₀ : ℂ)) ∘ complexToE2.symm := funext hT_apply
      rw [h1]
      exact (measurePreserving_add_right volume (x₀ : ℂ)).comp complexToE2.symm.measurePreserving
    have hch := (hT_mp.restrict_preimage_emb T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      Bpos).integral_comp T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z ↦ ⟪gU z, gΦ z⟫_ℝ)
    rw [hT_pre, hI_zero] at hch
    rw [← hch]
    refine setIntegral_congr_fun (isOpen_upperHalfBallE2 ε).measurableSet fun x hx ↦ ?_
    have hTx : T x = complexToE2.symm x + (x₀ : ℂ) := hT_apply x
    have hmat : ∀ u w : E2,
        TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ) u w = ⟪u, w⟫_ℝ := fun u w ↦ by
      rw [TauCeti.PDE.matrixBilinearForm_apply, Matrix.one_mulVec,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hmat, real_inner_comm]
    have hdu :
        gU (T x) = (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ v (complexToE2.symm x)) := by
      simp only [gU, hTx, v]
      congr 1; exact (fderiv_comp_add_right (f := uLim) (x₀ : ℂ)).symm
    have hdφ : complexToE2 (gΦ (T x)) = ∇ (φ : E2 → ℝ) x := by
      have hfd_φC : fderiv ℝ φC (T x) =
          (fderiv ℝ (φ : E2 → ℝ) x).comp (complexToE2 : ℂ →L[ℝ] E2) := by
        have hcomp : φC = fun z ↦ ((φ : E2 → ℝ) ∘ complexToE2) (z - (x₀ : ℂ)) := rfl
        rw [hcomp, fderiv_comp_sub (x₀ : ℂ), hTx, add_sub_cancel_right]
        have h1 : HasFDerivAt ((φ : E2 → ℝ) ∘ complexToE2)
            ((fderiv ℝ (φ : E2 → ℝ) x).comp (complexToE2 : ℂ →L[ℝ] E2)) (complexToE2.symm x) := by
          have hφd : HasFDerivAt (φ : E2 → ℝ) (fderiv ℝ (φ : E2 → ℝ) x)
              (complexToE2 (complexToE2.symm x)) := by
            rw [complexToE2.apply_symm_apply]
            exact ((TestFunction.contDiff φ).differentiable (by simp) x).hasFDerivAt
          exact hφd.comp (complexToE2.symm x)
            (complexToE2.toContinuousLinearEquiv.hasFDerivAt (x := complexToE2.symm x))
        exact h1.fderiv
      apply (InnerProductSpace.toDual ℝ E2).injective
      ext y
      dsimp only [gΦ]
      rw [InnerProductSpace.toDual_apply_apply, gradient, InnerProductSpace.toDual_apply_apply,
        InnerProductSpace.toDual_symm_apply, ← complexToE2.symm.inner_map_map,
        LinearIsometryEquiv.symm_apply_apply, InnerProductSpace.toDual_symm_apply, hfd_φC,
        ContinuousLinearMap.comp_apply]
      simp
    rw [← hdφ, ← hdu, complexToE2.inner_map_map, real_inner_comm]
  -- Apply `exists_w1p_evenReflection_neumann_complex` with `a = 1`.
  obtain ⟨W, hW_val, -, hW_eq⟩ := exists_w1p_evenReflection_neumann_complex hv_wkp hDv hDvL2
    (a := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) aestronglyMeasurable_const
    (Lam := ‖TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ)‖)
    (fun _ _ ↦ le_rfl) hNeumann
  have hW_harm_eq : ∀ φ : 𝓓((⟨ball (0 : E2) ε, isOpen_ball⟩ : Opens E2), ℝ),
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 W
        (TauCeti.W1p.ofTestFunctionₗ volume ⟨ball (0 : E2) ε, isOpen_ball⟩ 2 φ) = 0 := by
    intro φ
    have hrefl : ∀ x : E2, TauCeti.PDE.energyIntegrand
        (TauCeti.PDE.reflectPrincipal e2Unit 0 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x) 0 0 =
        TauCeti.PDE.energyIntegrand (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := fun x ↦ by
      refine TauCeti.PDE.energyIntegrand_reflectPrincipal_zero_zero fun η ξ ↦ ?_
      have hmat : ∀ u w : E2,
          TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ) u w = ⟪u, w⟫_ℝ :=
        fun u w ↦ by
          rw [TauCeti.PDE.matrixBilinearForm_apply, Matrix.one_mulVec,
            EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, mul_comm]
      rw [hmat, hmat, LinearIsometryEquiv.inner_map_map]
    have heq : TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 W
          (TauCeti.W1p.ofTestFunctionₗ volume ⟨ball (0 : E2) ε, isOpen_ball⟩ 2 φ) =
        TauCeti.PDE.energyFormH1
          (TauCeti.PDE.reflectPrincipal e2Unit 0 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))) 0 0 W
          (TauCeti.W1p.ofTestFunctionₗ volume ⟨ball (0 : E2) ε, isOpen_ball⟩ 2 φ) := by
      rw [TauCeti.PDE.energyFormH1_def, TauCeti.PDE.energyFormH1_def]
      simp only [Pi.zero_apply, hrefl]
    rw [heq]; exact hW_eq φ
  obtain ⟨hE, hhE_harm, hW_hE⟩ :=
    TauCeti.PDE.exists_harmonicOnNhd_ae_eq_of_forall_energyFormH1_eq_zero hW_harm_eq
  -- Transport `hE` back to `ball (x₀ : ℂ) ε`.
  let S : ℂ ≃ᵃⁱ[ℝ] E2 :=
    (AffineIsometryEquiv.vaddConst ℝ (-(x₀ : ℂ))).trans complexToE2.toAffineIsometryEquiv
  have hS_apply : ∀ z : ℂ, S z = complexToE2 (z - (x₀ : ℂ)) := fun z ↦ by
    simp [S, sub_eq_add_neg]
  have hS_pre : S ⁻¹' ball (0 : E2) ε = ball (x₀ : ℂ) ε := by
    ext z
    simp only [mem_preimage, hS_apply, mem_ball, dist_eq_norm, sub_zero,
      LinearIsometryEquiv.norm_map]
  let U : ℂ → ℝ := hE ∘ S
  have hU_harm : HarmonicOnNhd U (ball (x₀ : ℂ) ε) := by
    rw [← hS_pre]
    exact (TauCeti.harmonicOnNhd_comp_affineIsometryEquiv_right_iff S).2 hhE_harm
  have hU_ae : U =ᵐ[volume.restrict (ball (x₀ : ℂ) ε)]
      fun z ↦ v ⟨(z - (x₀ : ℂ)).re, |(z - (x₀ : ℂ)).im|⟩ := by
    have hS_mp : MeasurePreserving S volume volume := by
      have h1 : (S : ℂ → E2) = complexToE2 ∘ fun z ↦ z + (-(x₀ : ℂ)) :=
        funext fun z ↦ by simp [hS_apply, sub_eq_add_neg]
      rw [h1]
      exact complexToE2.measurePreserving.comp (measurePreserving_add_right volume (-(x₀ : ℂ)))
    have hmp := hS_mp.restrict_preimage_emb S.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (ball (0 : E2) ε)
    rw [hS_pre] at hmp
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp (hW_hE.symm.trans hW_val)] with z hz
    simpa [U, hS_apply] using hz
  -- Deduce pointwise evenness and upper-half agreement from continuity.
  have hU_even : ∀ z ∈ ball (x₀ : ℂ) ε, U (star z) = U z := by
    intro z hz
    have hcont : ContinuousOn (fun w ↦ U (star w) - U w) (ball (x₀ : ℂ) ε) :=
      (hU_harm.continuousOn.comp Complex.continuous_conj.continuousOn fun w hw ↦ by
        rw [mem_ball, dist_eq_norm] at hw ⊢
        have hst : (starRingEnd ℂ) w - (x₀ : ℂ) = (starRingEnd ℂ) (w - (x₀ : ℂ)) := by simp
        rwa [hst, Complex.norm_conj]).sub hU_harm.continuousOn
    have hae_even : (fun w ↦ U (star w)) =ᵐ[volume.restrict (ball (x₀ : ℂ) ε)] U := by
      have hconj_mp : MeasurePreserving (Complex.conjLIE : ℂ → ℂ) volume volume :=
        Complex.conjLIE.measurePreserving
      have hconj_pre : (Complex.conjLIE : ℂ → ℂ) ⁻¹' ball (x₀ : ℂ) ε = ball (x₀ : ℂ) ε := by
        ext w
        simp only [mem_preimage, Complex.conjLIE_apply, mem_ball, dist_eq_norm]
        have hst : (starRingEnd ℂ) w - (x₀ : ℂ) = (starRingEnd ℂ) (w - (x₀ : ℂ)) := by simp
        rw [hst, Complex.norm_conj]
      have hmp := hconj_mp.restrict_preimage_emb
        Complex.conjLIE.toHomeomorph.toMeasurableEquiv.measurableEmbedding (ball (x₀ : ℂ) ε)
      rw [hconj_pre] at hmp
      filter_upwards [hU_ae, hmp.quasiMeasurePreserving.ae_eq_comp hU_ae] with w hw1 hw2
      change U (star w) = v ⟨(star w - (x₀ : ℂ)).re, |(star w - (x₀ : ℂ)).im|⟩ at hw2
      have hre : (star w - (x₀ : ℂ)).re = (w - (x₀ : ℂ)).re := by simp
      have him : |(star w - (x₀ : ℂ)).im| = |(w - (x₀ : ℂ)).im| := by simp
      rw [hw2, hw1, hre, him]
    have h0 : (fun w ↦ U (star w) - U w) =ᵐ[volume.restrict (ball (x₀ : ℂ) ε)] fun _ ↦ (0 : ℝ) :=
      hae_even.mono fun w hw ↦ sub_eq_zero.2 hw
    have hpt := Measure.eqOn_open_of_ae_eq h0 isOpen_ball hcont continuousOn_const hz
    exact sub_eq_zero.1 hpt
  have hU_upper : ∀ z ∈ ball (x₀ : ℂ) ε, 0 < z.im → U z = uLim z := by
    intro z hz hpos
    let Bpos : Set ℂ := ball (x₀ : ℂ) ε ∩ {w : ℂ | 0 < w.im}
    have hBpos_o : IsOpen Bpos :=
      isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
    have hU_c : ContinuousOn U Bpos := hU_harm.continuousOn.mono inter_subset_left
    have hu_c : ContinuousOn uLim Bpos :=
      huLim.continuousOn.mono fun w hw hmem ↦ by
        have hw2 : 0 < w.im := hw.2
        linarith [(mem_cracktipSet_iff.1 hmem).1]
    have hae_pos : U =ᵐ[volume.restrict Bpos] uLim := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hU_ae,
        ae_restrict_mem hBpos_o.measurableSet] with w hw1 hw2
      rw [hw1]
      have hwim : 0 < w.im := hw2.2
      have him : (w - (x₀ : ℂ)).im = w.im := by simp
      have hmk : (⟨(w - (x₀ : ℂ)).re, |(w - (x₀ : ℂ)).im|⟩ : ℂ) + (x₀ : ℂ) = w := by
        apply Complex.ext
        · simp
        · simp [him, abs_of_pos hwim]
      change uLim ((⟨(w - (x₀ : ℂ)).re, |(w - (x₀ : ℂ)).im|⟩ : ℂ) + (x₀ : ℂ)) = uLim w
      rw [hmk]
    exact Measure.eqOn_open_of_ae_eq hae_pos hBpos_o hU_c hu_c ⟨hz, hpos⟩
  exact ⟨U, hU_harm, hU_even, hU_upper⟩

/-- One-sided even harmonic extension across the lower edge of `cracktipSet`, obtained by
conjugating `exists_even_harmonic_extension_upper`. -/
private theorem exists_even_harmonic_extension_lower {uLim : ℂ → ℝ}
    (huLim : HarmonicOnNhd uLim cracktipSetᶜ)
    (hglob : IsAbsoluteGlobalMinimizer uLim cracktipSet)
    (hen : ∀ R : ℝ, 0 < R →
      ∫⁻ z in ball (0 : ℂ) R \ cracktipSet, ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (2 * Real.pi * R))
    {x₀ ε : ℝ} (hx₀ : x₀ < 0) (hε : 0 < ε) (hεx : ε < -x₀) :
    ∃ U : ℂ → ℝ, HarmonicOnNhd U (ball (x₀ : ℂ) ε) ∧
      (∀ z ∈ ball (x₀ : ℂ) ε, U (star z) = U z) ∧
      (∀ z ∈ ball (x₀ : ℂ) ε, z.im < 0 → U z = uLim z) := by
  let e : ℂ ≃ᵃⁱ[ℝ] ℂ := Complex.conjLIE.toAffineIsometryEquiv
  have he_cr : e ⁻¹' cracktipSet = cracktipSet := by
    ext z; simp [e, mem_cracktipSet_iff]
  have hu_conj : HarmonicOnNhd (uLim ∘ e) cracktipSetᶜ := by
    have hpre : e ⁻¹' cracktipSetᶜ = cracktipSetᶜ := by rw [preimage_compl, he_cr]
    rw [← hpre]
    exact (TauCeti.harmonicOnNhd_comp_affineIsometryEquiv_right_iff e).2 huLim
  have hglob_conj : IsAbsoluteGlobalMinimizer (uLim ∘ e) cracktipSet := by
    have hgen := hglob.isGeneralizedGlobalMinimizer.comp_affineIsometryEquiv e
    rw [he_cr] at hgen
    exact hgen.isAbsoluteGlobalMinimizer_of_isPreconnected_compl isPreconnected_cracktipSet_compl
  have hen_conj : ∀ R : ℝ, 0 < R →
      ∫⁻ z in ball (0 : ℂ) R \ cracktipSet, ENNReal.ofReal (‖fderiv ℝ (uLim ∘ e) z‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (2 * Real.pi * R) := by
    intro R hR
    have hpre : (Complex.conjLIE : ℂ → ℂ) ⁻¹' (ball (0 : ℂ) R \ cracktipSet) =
        ball (0 : ℂ) R \ cracktipSet := by
      ext z; simp [mem_ball, dist_zero_right, mem_cracktipSet_iff]
    have hfd : ∀ z ∈ ball (0 : ℂ) R \ cracktipSet,
        ‖fderiv ℝ (uLim ∘ e) z‖ = ‖fderiv ℝ uLim (e z)‖ := fun z hz ↦ by
      have hz_cr : e z ∈ cracktipSetᶜ := fun hm ↦ hz.2 (he_cr ▸ hm)
      have hd : DifferentiableAt ℝ uLim (e z) :=
        (huLim (e z) hz_cr).1.differentiableAt (by norm_num)
      have hcomp : fderiv ℝ (uLim ∘ e) z =
          (fderiv ℝ uLim (e z)).comp (Complex.conjLIE : ℂ →L[ℝ] ℂ) := by
        exact (hd.hasFDerivAt.comp z (Complex.conjLIE.toContinuousLinearEquiv.hasFDerivAt)).fderiv
      rw [hcomp]
      exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ Complex.conjLIE
    rw [setLIntegral_congr_fun (isOpen_ball.sdiff isClosed_cracktipSet).measurableSet
      fun z hz ↦ by rw [hfd z hz]]
    have hmp := Complex.conjLIE.measurePreserving.restrict_preimage_emb
      Complex.conjLIE.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (ball (0 : ℂ) R \ cracktipSet)
    rw [hpre] at hmp
    change ∫⁻ x in ball (0 : ℂ) R \ cracktipSet,
      ENNReal.ofReal (‖fderiv ℝ uLim (Complex.conjLIE x)‖ ^ 2) ∂volume ≤ _
    rw [hmp.lintegral_comp_emb Complex.conjLIE.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun w ↦ ENNReal.ofReal (‖fderiv ℝ uLim w‖ ^ 2))]
    exact hen R hR
  obtain ⟨U, hU_harm, hU_even, hU_pos⟩ :=
    exists_even_harmonic_extension_upper hu_conj hglob_conj hen_conj hx₀ hε hεx
  refine ⟨U, hU_harm, hU_even, fun z hz hneg ↦ ?_⟩
  have hst_mem : star z ∈ ball (x₀ : ℂ) ε := by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hst : star z - (x₀ : ℂ) = star (z - (x₀ : ℂ)) := by simp
    rwa [hst, norm_star]
  have hst_pos : 0 < (star z).im := by simp [hneg]
  have h1 := hU_pos (star z) hst_mem hst_pos
  rw [hU_even z hz] at h1
  simpa [e] using h1

/-- **Proposition 1 (Conformal Pullback, Even Reflection, and Linear Profile).** Any harmonic
absolute global minimizer `(uLim, cracktipSet)` with linear Dirichlet energy growth
`∫_{B_R \ K_*} |∇uLim|² ≤ 2π R` has the form `uLim z = b * (z ^ (1 / 2)).im + c` on
`cracktipSetᶜ`. -/
theorem exists_linear_cracktip_profile_of_absoluteGlobalMinimizer
    {uLim : ℂ → ℝ} (huLim : HarmonicOnNhd uLim cracktipSetᶜ)
    (hglob : IsAbsoluteGlobalMinimizer uLim cracktipSet)
    (hen : ∀ R : ℝ, 0 < R →
      ∫⁻ z in ball (0 : ℂ) R \ cracktipSet, ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (2 * Real.pi * R)) :
    ∃ b c : ℝ, ∀ z ∈ cracktipSetᶜ, uLim z = b * (z ^ (1 / 2 : ℂ)).im + c := by
  let V : ℂ → ℝ := fun w ↦
    if 0 < w.re then uLim (w ^ 2)
    else if w.re < 0 then uLim ((-star w) ^ 2)
    else limUnder (𝓝[{z : ℂ | 0 < z.re}] w) (fun z ↦ uLim (z ^ 2))
  have hV_even : ∀ w : ℂ, V (-star w) = V w := fun w ↦ by
    rcases lt_trichotomy w.re 0 with hneg | hzero | hpos
    · have h1 : 0 < (-star w).re := by simp [hneg]
      simp only [V, h1, ↓reduceIte, not_lt.2 hneg.le, hneg]
    · have h1 : -star w = w := by apply Complex.ext <;> simp [hzero]
      rw [h1]
    · have h1 : (-star w).re < 0 := by simp [hpos]
      have h2 : -star (-star w) = w := by simp
      simp only [V, not_lt.2 h1.le, h1, ↓reduceIte, h2, hpos]
  have hsq_slit : ∀ w : ℂ, 0 < w.re → w ^ 2 ∈ cracktipSetᶜ := fun w hw hmem ↦ by
    obtain ⟨him, hre⟩ := mem_cracktipSet_iff.1 hmem
    have him' : 2 * w.re * w.im = 0 := by rw [sq, Complex.mul_im] at him; linarith
    have hwim : w.im = 0 := by
      rcases mul_eq_zero.1 him' with h | h
      · linarith
      · exact h
    have hre' : w.re ^ 2 ≤ 0 := by simpa [sq, Complex.mul_re, hwim] using hre
    nlinarith
  -- Harmonicity of `V` on `{0}ᶜ`.
  have hV_harm : HarmonicOnNhd V ({0}ᶜ : Set ℂ) := by
    intro w hw
    have hw0 : w ≠ 0 := hw
    rcases lt_trichotomy w.re 0 with hneg | hzero | hpos
    · -- `w.re < 0`: deduce from `-star w` via `negConjLIE`.
      have hpos' : 0 < (-star w).re := by simp [hneg]
      have hV_pos : HarmonicAt V (-star w) := by
        have heq : V =ᶠ[𝓝 (-star w)] fun z ↦ uLim (z ^ 2) :=
          Filter.eventually_of_mem
            ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos')
            fun z hz ↦ by
              have hz' : 0 < z.re := hz
              simp [V, hz']
        exact (harmonicAt_congr_nhds heq).2 (harmonicAt_comp_sq (huLim _ (hsq_slit _ hpos')))
      have hcomp : V = V ∘ negConjLIE := funext fun z ↦ (hV_even z).symm
      rw [hcomp]
      exact (TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff negConjLIE).2 hV_pos
    · -- `w.re = 0`: `w.im ≠ 0`, use even reflection `U` near `w ^ 2 = -(w.im ^ 2) < 0`.
      have hwim0 : w.im ≠ 0 := fun him ↦ hw0 (Complex.ext hzero him)
      set x₀ : ℝ := -(w.im ^ 2)
      have hx₀ : x₀ < 0 := neg_lt_zero.2 (sq_pos_of_ne_zero hwim0)
      set ε : ℝ := w.im ^ 2 / 2
      have hε : 0 < ε := half_pos (sq_pos_of_ne_zero hwim0)
      have hεx : ε < -x₀ := by dsimp [ε, x₀]; nlinarith [sq_pos_of_ne_zero hwim0]
      have hwsq : w ^ 2 = (x₀ : ℂ) := by
        apply Complex.ext <;> simp [sq, x₀, hzero]
      rcases lt_or_gt_of_ne hwim0 with him_neg | him_pos
      · obtain ⟨U, hU_harm, hU_even, hU_lo⟩ :=
          exists_even_harmonic_extension_lower huLim hglob hen hx₀ hε hεx
        have hopen : IsOpen ((fun z : ℂ ↦ z ^ 2) ⁻¹' ball (x₀ : ℂ) ε ∩ {z : ℂ | z.im < 0}) :=
          (isOpen_ball.preimage (by fun_prop)).inter
            (isOpen_lt Complex.continuous_im continuous_const)
        have hw_in : w ∈ (fun z : ℂ ↦ z ^ 2) ⁻¹' ball (x₀ : ℂ) ε ∩ {z : ℂ | z.im < 0} :=
          ⟨by simp [hwsq, hε], him_neg⟩
        have heq_on : ∀ z ∈ (fun z : ℂ ↦ z ^ 2) ⁻¹' ball (x₀ : ℂ) ε ∩ {z : ℂ | z.im < 0},
            V z = U (z ^ 2) := by
          intro z ⟨hzb, hzim⟩
          have hzim' : z.im < 0 := hzim
          rcases lt_trichotomy z.re 0 with hzneg | hzz | hzpos
          · have hst : (-star z) ^ 2 = star (z ^ 2) := by
              apply Complex.ext <;> simp [sq]
            have hst_b : star (z ^ 2) ∈ ball (x₀ : ℂ) ε := by
              have hzb' : z ^ 2 ∈ ball (x₀ : ℂ) ε := hzb
              rw [mem_ball, dist_eq_norm] at hzb' ⊢
              have h1 : star (z ^ 2) - (x₀ : ℂ) = star (z ^ 2 - (x₀ : ℂ)) := by simp
              rwa [h1, norm_star]
            have hst_im : (star (z ^ 2)).im < 0 := by
              have : (star (z ^ 2)).im = -(2 * z.re * z.im) := by simp [sq]; ring
              rw [this]; nlinarith
            simp only [V, not_lt.2 hzneg.le, hzneg, ↓reduceIte, hst]
            rw [← hU_lo (star (z ^ 2)) hst_b hst_im, hU_even (z ^ 2) hzb]
          · simp only [V, hzz, lt_irrefl, ↓reduceIte]
            have hne : (𝓝[{ζ : ℂ | 0 < ζ.re}] z).NeBot := by
              rw [← mem_closure_iff_nhdsWithin_neBot]
              refine Metric.mem_closure_iff.2 fun δ hδ ↦ ⟨z + ((δ / 2 : ℝ) : ℂ), ?_, ?_⟩
              · simp [hzz, half_pos hδ]
              · simp [dist_eq_norm, Real.norm_eq_abs, abs_of_pos hδ]; linarith
            have hcont : ContinuousAt (fun ζ : ℂ ↦ U (ζ ^ 2)) z :=
              (hU_harm (z ^ 2) hzb).1.continuousAt.comp (f := fun ζ : ℂ ↦ ζ ^ 2) (by fun_prop)
            have hev : (fun ζ : ℂ ↦ uLim (ζ ^ 2)) =ᶠ[𝓝[{ζ : ℂ | 0 < ζ.re}] z]
                fun ζ : ℂ ↦ U (ζ ^ 2) := by
              refine Filter.eventually_of_mem
                (inter_mem_nhdsWithin _ (hopen.mem_nhds ⟨hzb, hzim⟩)) fun ζ ⟨hζre, hζb, hζim⟩ ↦ ?_
              have hζre' : 0 < ζ.re := hζre
              have hζim' : ζ.im < 0 := hζim
              have hζsq_im : (ζ ^ 2).im < 0 := by
                have : (ζ ^ 2).im = 2 * ζ.re * ζ.im := by simp [sq]; ring
                rw [this]; nlinarith
              exact (hU_lo (ζ ^ 2) hζb hζsq_im).symm
            exact (hcont.tendsto.mono_left nhdsWithin_le_nhds |>.congr' hev.symm).limUnder_eq
          · have hzsq_im : (z ^ 2).im < 0 := by
              have : (z ^ 2).im = 2 * z.re * z.im := by simp [sq]; ring
              rw [this]; nlinarith
            simp only [V, hzpos, ↓reduceIte]
            exact (hU_lo (z ^ 2) hzb hzsq_im).symm
        have heq : V =ᶠ[𝓝 w] fun z ↦ U (z ^ 2) :=
          Filter.eventually_of_mem (hopen.mem_nhds hw_in) heq_on
        exact (harmonicAt_congr_nhds heq).2
          (harmonicAt_comp_sq (hU_harm (w ^ 2) (by simp [hwsq, hε])))
      · obtain ⟨U, hU_harm, hU_even, hU_hi⟩ :=
          exists_even_harmonic_extension_upper huLim hglob hen hx₀ hε hεx
        have hopen : IsOpen ((fun z : ℂ ↦ z ^ 2) ⁻¹' ball (x₀ : ℂ) ε ∩ {z : ℂ | 0 < z.im}) :=
          (isOpen_ball.preimage (by fun_prop)).inter
            (isOpen_lt continuous_const Complex.continuous_im)
        have hw_in : w ∈ (fun z : ℂ ↦ z ^ 2) ⁻¹' ball (x₀ : ℂ) ε ∩ {z : ℂ | 0 < z.im} :=
          ⟨by simp [hwsq, hε], him_pos⟩
        have heq_on : ∀ z ∈ (fun z : ℂ ↦ z ^ 2) ⁻¹' ball (x₀ : ℂ) ε ∩ {z : ℂ | 0 < z.im},
            V z = U (z ^ 2) := by
          intro z ⟨hzb, hzim⟩
          have hzim' : 0 < z.im := hzim
          rcases lt_trichotomy z.re 0 with hzneg | hzz | hzpos
          · have hst : (-star z) ^ 2 = star (z ^ 2) := by
              apply Complex.ext <;> simp [sq]
            have hst_b : star (z ^ 2) ∈ ball (x₀ : ℂ) ε := by
              have hzb' : z ^ 2 ∈ ball (x₀ : ℂ) ε := hzb
              rw [mem_ball, dist_eq_norm] at hzb' ⊢
              have h1 : star (z ^ 2) - (x₀ : ℂ) = star (z ^ 2 - (x₀ : ℂ)) := by simp
              rwa [h1, norm_star]
            have hst_im : 0 < (star (z ^ 2)).im := by
              have : (star (z ^ 2)).im = -(2 * z.re * z.im) := by simp [sq]; ring
              rw [this]; nlinarith
            simp only [V, not_lt.2 hzneg.le, hzneg, ↓reduceIte, hst]
            rw [← hU_hi (star (z ^ 2)) hst_b hst_im, hU_even (z ^ 2) hzb]
          · simp only [V, hzz, lt_irrefl, ↓reduceIte]
            have hne : (𝓝[{ζ : ℂ | 0 < ζ.re}] z).NeBot := by
              rw [← mem_closure_iff_nhdsWithin_neBot]
              refine Metric.mem_closure_iff.2 fun δ hδ ↦ ⟨z + ((δ / 2 : ℝ) : ℂ), ?_, ?_⟩
              · simp [hzz, half_pos hδ]
              · simp [dist_eq_norm, Real.norm_eq_abs, abs_of_pos hδ]; linarith
            have hcont : ContinuousAt (fun ζ : ℂ ↦ U (ζ ^ 2)) z :=
              (hU_harm (z ^ 2) hzb).1.continuousAt.comp (f := fun ζ : ℂ ↦ ζ ^ 2) (by fun_prop)
            have hev : (fun ζ : ℂ ↦ uLim (ζ ^ 2)) =ᶠ[𝓝[{ζ : ℂ | 0 < ζ.re}] z]
                fun ζ : ℂ ↦ U (ζ ^ 2) := by
              refine Filter.eventually_of_mem
                (inter_mem_nhdsWithin _ (hopen.mem_nhds ⟨hzb, hzim⟩)) fun ζ ⟨hζre, hζb, hζim⟩ ↦ ?_
              have hζre' : 0 < ζ.re := hζre
              have hζim' : 0 < ζ.im := hζim
              have hζsq_im : 0 < (ζ ^ 2).im := by
                have : (ζ ^ 2).im = 2 * ζ.re * ζ.im := by simp [sq]; ring
                rw [this]; nlinarith
              exact (hU_hi (ζ ^ 2) hζb hζsq_im).symm
            exact (hcont.tendsto.mono_left nhdsWithin_le_nhds |>.congr' hev.symm).limUnder_eq
          · have hzsq_im : 0 < (z ^ 2).im := by
              have : (z ^ 2).im = 2 * z.re * z.im := by simp [sq]; ring
              rw [this]; nlinarith
            simp only [V, hzpos, ↓reduceIte]
            exact (hU_hi (z ^ 2) hzb hzsq_im).symm
        have heq : V =ᶠ[𝓝 w] fun z ↦ U (z ^ 2) :=
          Filter.eventually_of_mem (hopen.mem_nhds hw_in) heq_on
        exact (harmonicAt_congr_nhds heq).2
          (harmonicAt_comp_sq (hU_harm (w ^ 2) (by simp [hwsq, hε])))
    · -- `0 < w.re`: `V z = uLim (z ^ 2)` near `w`.
      have heq : V =ᶠ[𝓝 w] fun z ↦ uLim (z ^ 2) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos)
          fun z hz ↦ by
            have hz' : 0 < z.re := hz
            simp [V, hz']
      exact (harmonicAt_congr_nhds heq).2 (harmonicAt_comp_sq (huLim _ (hsq_slit _ hpos)))
  -- Quadratic Dirichlet energy bound for `V` on `ball 0 ρ \ {0}`.
  have hV_en : ∀ ρ : ℝ, 0 < ρ →
      ∫⁻ w in ball (0 : ℂ) ρ \ ({0} : Set ℂ), ENNReal.ofReal (‖fderiv ℝ V w‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (4 * Real.pi * ρ ^ 2) := by
    intro ρ hρ
    let Spos : Set ℂ := ball (0 : ℂ) ρ ∩ {w : ℂ | 0 < w.re}
    let Sneg : Set ℂ := ball (0 : ℂ) ρ ∩ {w : ℂ | w.re < 0}
    have hSpos_o : IsOpen Spos :=
      isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hSneg_o : IsOpen Sneg :=
      isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)
    have hpos_le : ∫⁻ w in Spos, ENNReal.ofReal (‖fderiv ℝ V w‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (2 * Real.pi * ρ ^ 2) := by
      let f' : ℂ → ℂ →L[ℝ] ℂ := fun w ↦
        (((2 : ℂ) * w) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
      have hsq_hasFDeriv : ∀ w : ℂ, HasFDerivAt (fun z : ℂ ↦ z ^ 2) (f' w) w := fun w ↦ by
        have h1 : HasDerivAt (fun z : ℂ ↦ z ^ 2) ((2 : ℂ) * w) w := by
          simpa using hasDerivAt_pow 2 w
        have hclm : ContinuousLinearMap.toSpanSingleton ℂ ((2 : ℂ) * w) =
            ((2 : ℂ) * w) • ContinuousLinearMap.id ℂ ℂ :=
          ContinuousLinearMap.ext fun z ↦ by simp [mul_comm]
        have h2 : HasFDerivAt (fun z : ℂ ↦ z ^ 2)
            (((2 : ℂ) * w) • ContinuousLinearMap.id ℂ ℂ) w := hclm ▸ h1.hasFDerivAt
        exact h2.restrictScalars ℝ
      have hf' : ∀ w ∈ Spos, HasFDerivWithinAt (fun z : ℂ ↦ z ^ 2) (f' w) Spos w :=
        fun w _ ↦ (hsq_hasFDeriv w).hasFDerivWithinAt
      have hinj : InjOn (fun z : ℂ ↦ z ^ 2) Spos := by
        intro w₁ hw₁ w₂ hw₂ heq
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 heq with h | h
        · exact h
        · exfalso
          have h1 : 0 < w₁.re := hw₁.2
          have h2 : 0 < w₂.re := hw₂.2
          have : w₁.re = -w₂.re := by simpa using congrArg Complex.re h
          linarith
      have hdet : ∀ w : ℂ, |(f' w).det| = 4 * ‖w‖ ^ 2 := fun w ↦ by
        rw [det_clm_complex]
        have h1 : f' w 1 = 2 * w := by simp [f']
        have h2 : f' w Complex.I = 2 * w * Complex.I := by simp [f']
        rw [h1, h2]
        have hcalc : (2 * w).re * (2 * w * Complex.I).im - (2 * w * Complex.I).re * (2 * w).im =
            4 * ‖w‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp [Complex.mul_re, Complex.mul_im]; ring
        rw [hcalc, abs_of_nonneg (by positivity)]
      have hgrad_sq : ∀ w ∈ Spos,
          ‖fderiv ℝ V w‖ ^ 2 = |(f' w).det| * ‖fderiv ℝ uLim (w ^ 2)‖ ^ 2 := by
        intro w hw
        have hev : V =ᶠ[𝓝 w] fun z ↦ uLim (z ^ 2) :=
          Filter.eventually_of_mem (hSpos_o.mem_nhds hw) fun z hz ↦ by
            have hz2 : 0 < z.re := hz.2
            simp [V, hz2]
        rw [hev.fderiv_eq, hdet w]
        have hdu : DifferentiableAt ℝ uLim (w ^ 2) :=
          (huLim (w ^ 2) (hsq_slit w hw.2)).1.differentiableAt (by norm_num)
        have hfd : fderiv ℝ (fun z : ℂ ↦ uLim (z ^ 2)) w =
            (fderiv ℝ uLim (w ^ 2)).comp (f' w) :=
          (HasFDerivAt.comp (g := uLim) (f := fun z : ℂ ↦ z ^ 2) w hdu.hasFDerivAt
            (hsq_hasFDeriv w)).fderiv
        rw [hfd, opNorm_clm_complex_sq, opNorm_clm_complex_sq]
        set a := fderiv ℝ uLim (w ^ 2) 1
        set b := fderiv ℝ uLim (w ^ 2) Complex.I
        have hlin : ∀ z : ℂ, fderiv ℝ uLim (w ^ 2) z = a * z.re + b * z.im := fun z ↦ by
          have hz_eq : z = z.re • (1 : ℂ) + z.im • Complex.I := by
            apply Complex.ext <;> simp
          conv_lhs => rw [hz_eq]
          rw [map_add, map_smul, map_smul]
          simp [a, b, mul_comm]
        have h1 : (fderiv ℝ uLim (w ^ 2)).comp (f' w) 1 =
            a * (2 * w.re) + b * (2 * w.im) := by
          simp [ContinuousLinearMap.comp_apply, f', hlin]
        have h2 : (fderiv ℝ uLim (w ^ 2)).comp (f' w) Complex.I =
            a * (-(2 * w.im)) + b * (2 * w.re) := by
          simp [ContinuousLinearMap.comp_apply, f', hlin]
        rw [h1, h2, Complex.sq_norm, Complex.normSq_apply]
        ring
      have himg_sub : (fun z : ℂ ↦ z ^ 2) '' Spos ⊆ ball (0 : ℂ) (ρ ^ 2) \ cracktipSet := by
        rintro _ ⟨w, hw, rfl⟩
        refine ⟨?_, hsq_slit w hw.2⟩
        rw [mem_ball, dist_zero_right, norm_pow]
        exact pow_lt_pow_left₀ (by simpa [mem_ball, dist_zero_right] using hw.1) (norm_nonneg w)
          (by norm_num)
      calc ∫⁻ w in Spos, ENNReal.ofReal (‖fderiv ℝ V w‖ ^ 2) ∂volume
          = ∫⁻ w in Spos, ENNReal.ofReal |(f' w).det| *
              ENNReal.ofReal (‖fderiv ℝ uLim (w ^ 2)‖ ^ 2) ∂volume := by
            refine setLIntegral_congr_fun hSpos_o.measurableSet fun w hw ↦ ?_
            rw [hgrad_sq w hw, ENNReal.ofReal_mul (abs_nonneg _)]
        _ = ∫⁻ z in (fun w : ℂ ↦ w ^ 2) '' Spos,
              ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume :=
            (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSpos_o.measurableSet
              hf' hinj (fun z ↦ ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2))).symm
        _ ≤ ∫⁻ z in ball (0 : ℂ) (ρ ^ 2) \ cracktipSet,
              ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume := lintegral_mono_set himg_sub
        _ ≤ ENNReal.ofReal (2 * Real.pi * ρ ^ 2) := hen (ρ ^ 2) (sq_pos_of_pos hρ)
    have hneg_eq : ∫⁻ w in Sneg, ENNReal.ofReal (‖fderiv ℝ V w‖ ^ 2) ∂volume =
        ∫⁻ w in Spos, ENNReal.ofReal (‖fderiv ℝ V w‖ ^ 2) ∂volume := by
      have hpre : (negConjLIE : ℂ → ℂ) ⁻¹' Spos = Sneg := by
        ext w; simp [Spos, Sneg, negConjLIE, mem_ball, dist_zero_right]
      have hfd : ∀ w ∈ Sneg, ‖fderiv ℝ V w‖ = ‖fderiv ℝ V (negConjLIE w)‖ := fun w hw ↦ by
        have hw0 : negConjLIE w ∈ ({0}ᶜ : Set ℂ) := fun h0 ↦ by
          have hw2 : w.re < 0 := hw.2
          have : (negConjLIE w).re = 0 := by rw [h0]; rfl
          simp [negConjLIE] at this; linarith
        have hd : DifferentiableAt ℝ V (negConjLIE w) :=
          (hV_harm _ hw0).1.differentiableAt (by norm_num)
        have hcomp : V = V ∘ negConjLIE := funext fun z ↦ (hV_even z).symm
        conv_lhs => rw [hcomp]
        rw [(hd.hasFDerivAt.comp w negConjLIE.toContinuousLinearEquiv.hasFDerivAt).fderiv]
        exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ negConjLIE
      rw [setLIntegral_congr_fun hSneg_o.measurableSet fun w hw ↦ by rw [hfd w hw]]
      have hmp := negConjLIE.measurePreserving.restrict_preimage_emb
        negConjLIE.toHomeomorph.toMeasurableEquiv.measurableEmbedding Spos
      rw [hpre] at hmp
      exact hmp.lintegral_comp_emb negConjLIE.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun z ↦ ENNReal.ofReal (‖fderiv ℝ V z‖ ^ 2))
    have hae_sub : ball (0 : ℂ) ρ \ ({0} : Set ℂ) ≤ᵐ[volume] Spos ∪ Sneg := by
      rw [MeasureTheory.ae_subset]
      refine measure_mono_null (fun w hw ↦ ?_) volume_re_eq_zero
      simp only [Spos, Sneg, Set.mem_sdiff, mem_union, mem_inter_iff, mem_ofPred_eq, not_or,
        not_and, not_lt] at hw
      exact le_antisymm (hw.2.1 hw.1.1) (hw.2.2 hw.1.1)
    calc ∫⁻ w in ball (0 : ℂ) ρ \ ({0} : Set ℂ), ENNReal.ofReal (‖fderiv ℝ V w‖ ^ 2) ∂volume
        ≤ ∫⁻ w in Spos ∪ Sneg, ENNReal.ofReal (‖fderiv ℝ V w‖ ^ 2) ∂volume :=
          lintegral_mono' (Measure.restrict_mono_ae hae_sub) le_rfl
      _ ≤ (∫⁻ w in Spos, ENNReal.ofReal (‖fderiv ℝ V w‖ ^ 2) ∂volume) +
            ∫⁻ w in Sneg, ENNReal.ofReal (‖fderiv ℝ V w‖ ^ 2) ∂volume := lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (2 * Real.pi * ρ ^ 2) + ENNReal.ofReal (2 * Real.pi * ρ ^ 2) := by
          rw [hneg_eq]; exact add_le_add hpos_le hpos_le
      _ = ENNReal.ofReal (4 * Real.pi * ρ ^ 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  -- Uniform gradient bound `‖fderiv ℝ V w‖ ≤ 8` on `{0}ᶜ` via harmonic mean-value `L²` inequality.
  have hV_grad_bd : ∀ w : ℂ, w ≠ 0 → ‖fderiv ℝ V w‖ ≤ 8 := by
    intro w hw0
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hcb_sub : closedBall w (‖w‖ / 2) ⊆ ball (0 : ℂ) (2 * ‖w‖) \ ({0} : Set ℂ) := by
      intro z hz
      have hzw : ‖z - w‖ ≤ ‖w‖ / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
      refine ⟨?_, fun hz0 ↦ by rw [hz0, zero_sub, norm_neg] at hzw; linarith⟩
      rw [mem_ball, dist_zero_right]
      calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
        _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
        _ < 2 * ‖w‖ := by linarith
    have hgrad_harm : HarmonicOnNhd (∇ V) (closedBall w (‖w‖ / 2)) :=
      (hV_harm.mono fun z hz ↦ (hcb_sub hz).2).gradient
    have hmv := hgrad_harm.measureReal_ball_mul_norm_sq_le_setIntegral (μ := volume)
    rw [volume_real_ball_complex' w (by positivity)] at hmv
    have hint_le : ∫ z in ball w (‖w‖ / 2), ‖∇ V z‖ ^ 2 ∂volume ≤ 4 * Real.pi * (2 * ‖w‖) ^ 2 := by
      have hint : IntegrableOn (fun z ↦ ‖∇ V z‖ ^ 2) (ball w (‖w‖ / 2)) volume :=
        (((hgrad_harm.continuousOn.norm).pow 2).integrableOn_compact
          (isCompact_closedBall w (‖w‖ / 2))).mono_set ball_subset_closedBall
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4 * Real.pi * (2 * ‖w‖) ^ 2),
        ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      have hgrad_eq : ∀ z, ‖∇ V z‖ = ‖fderiv ℝ V z‖ := fun z ↦
        (InnerProductSpace.toDual ℝ ℂ).symm.norm_map _
      simp_rw [hgrad_eq]
      exact (lintegral_mono_set (ball_subset_closedBall.trans hcb_sub)).trans
        (hV_en (2 * ‖w‖) (by positivity))
    have hsq : ‖fderiv ℝ V w‖ ^ 2 ≤ 8 ^ 2 := by
      have h1 : Real.pi * (‖w‖ / 2) ^ 2 * ‖∇ V w‖ ^ 2 ≤ 4 * Real.pi * (2 * ‖w‖) ^ 2 :=
        hmv.trans hint_le
      have hnorm : ‖∇ V w‖ = ‖fderiv ℝ V w‖ := (InnerProductSpace.toDual ℝ ℂ).symm.norm_map _
      rw [hnorm] at h1
      have hpos : 0 < Real.pi * (‖w‖ / 2) ^ 2 := by positivity
      nlinarith
    have habs := sq_le_sq.1 hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)] at habs
  -- Removable singularity + Liouville for `G w = ∂_x V(w) - I ∂_y V(w)`.
  let G : ℂ → ℂ := fun w ↦ (fderiv ℝ V w 1 : ℂ) - Complex.I * (fderiv ℝ V w Complex.I : ℂ)
  have hG_diff : DifferentiableOn ℂ G (univ \ ({0} : Set ℂ)) := fun w hw ↦
    (HarmonicAt.differentiableAt_complex_partial (hV_harm w hw.2)).differentiableWithinAt
  have hG_bd : ∀ w : ℂ, w ≠ 0 → ‖G w‖ ≤ 16 := fun w hw0 ↦ by
    have h1 : ‖(fderiv ℝ V w 1 : ℂ)‖ ≤ 8 := by
      rw [Complex.norm_real]
      exact ((fderiv ℝ V w).le_opNorm 1).trans (by simpa using hV_grad_bd w hw0)
    have h2 : ‖Complex.I * (fderiv ℝ V w Complex.I : ℂ)‖ ≤ 8 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact ((fderiv ℝ V w).le_opNorm Complex.I).trans (by simpa using hV_grad_bd w hw0)
    calc ‖G w‖ ≤ ‖(fderiv ℝ V w 1 : ℂ)‖ + ‖Complex.I * (fderiv ℝ V w Complex.I : ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ 16 := by linarith
  have hG_bddAbove : BddAbove (norm ∘ G '' (univ \ ({0} : Set ℂ))) :=
    ⟨16, by rintro _ ⟨w, hw, rfl⟩; exact hG_bd w hw.2⟩
  let Gtilde : ℂ → ℂ := Function.update G 0 (limUnder (𝓝[≠] 0) G)
  have hGt_diff : Differentiable ℂ Gtilde :=
    differentiableOn_univ.1
      (Complex.differentiableOn_update_limUnder_of_bddAbove Filter.univ_mem hG_diff hG_bddAbove)
  have hGt_bdd : Bornology.IsBounded (range Gtilde) := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨16 + ‖Gtilde 0‖, ?_⟩
    rintro _ ⟨w, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    by_cases hw : w = 0
    · rw [hw]; linarith
    · have h1 : Gtilde w = G w := Function.update_of_ne hw _ _
      rw [h1]; linarith [hG_bd w hw, norm_nonneg (Gtilde 0)]
  have hG_const : ∀ w : ℂ, w ≠ 0 → G w = G 1 := fun w hw ↦ by
    have h1 := hGt_diff.apply_eq_apply_of_bounded hGt_bdd w 1
    simpa [Gtilde, Function.update_of_ne hw, Function.update_of_ne one_ne_zero] using h1
  -- Evenness `V (-star w) = V w` kills `fderiv ℝ V 1 1`.
  have hdx0 : fderiv ℝ V 1 1 = 0 := by
    have hcomp : V = V ∘ negConjLIE := funext fun z ↦ (hV_even z).symm
    have h1 : fderiv ℝ V 1 1 = fderiv ℝ V (-1) (-1) := by
      have hd : DifferentiableAt ℝ V (negConjLIE 1) :=
        (hV_harm _ (by simp [negConjLIE])).1.differentiableAt (by norm_num)
      have hfd : fderiv ℝ V 1 = (fderiv ℝ V (negConjLIE 1)).comp (negConjLIE : ℂ →L[ℝ] ℂ) := by
        conv_lhs => rw [hcomp]
        exact (hd.hasFDerivAt.comp 1 negConjLIE.toContinuousLinearEquiv.hasFDerivAt).fderiv
      rw [hfd, ContinuousLinearMap.comp_apply]
      simp [negConjLIE]
    have h2 : fderiv ℝ V (-1) 1 = fderiv ℝ V 1 1 := by
      have hG := congrArg Complex.re (hG_const (-1) (by norm_num))
      simpa [G] using hG
    have h3 : fderiv ℝ V (-1) (-1) = -fderiv ℝ V (-1) 1 := by rw [map_neg]
    linarith
  set b : ℝ := fderiv ℝ V 1 Complex.I
  set c : ℝ := V 1 - b * (1 : ℂ).im
  have hV_half : ∀ w : ℂ, 0 < w.re → V w = b * w.im + c := by
    let H : Set ℂ := {w : ℂ | 0 < w.re}
    have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
    have hHconv : Convex ℝ H := by
      intro w₁ hw₁ w₂ hw₂ a b₀ ha hb hab
      have hw1 : 0 < w₁.re := hw₁
      have hw2 : 0 < w₂.re := hw₂
      change 0 < (a • w₁ + b₀ • w₂).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b₀ = 1 := by linarith
        subst hb1; linarith
      · nlinarith
    have hdiffV : DifferentiableOn ℝ V H := fun w hw ↦ by
      have hw0 : w ≠ 0 := fun h0 ↦ by have hw' : 0 < w.re := hw; rw [h0] at hw'; simp at hw'
      exact ((hV_harm w hw0).1.differentiableAt (by norm_num)).differentiableWithinAt
    have hdiffL : DifferentiableOn ℝ (fun w : ℂ ↦ b * w.im + c) H := by fun_prop
    have hfeq : EqOn (fderivWithin ℝ V H) (fderivWithin ℝ (fun w : ℂ ↦ b * w.im + c) H) H := by
      intro w hw
      have hw0 : w ≠ 0 := fun h0 ↦ by have hw' : 0 < w.re := hw; rw [h0] at hw'; simp at hw'
      rw [fderivWithin_eq_fderiv (hHo.uniqueDiffWithinAt hw)
        ((hV_harm w hw0).1.differentiableAt (by norm_num)),
        fderivWithin_eq_fderiv (hHo.uniqueDiffWithinAt hw) (by fun_prop)]
      have hfdL : fderiv ℝ (fun z : ℂ ↦ b * z.im + c) w = b • Complex.imCLM := by
        have h1 : HasFDerivAt (fun z : ℂ ↦ b * z.im + c) (b • Complex.imCLM) w := by
          simpa [smul_eq_mul] using (Complex.imCLM.hasFDerivAt.const_smul b).add_const c
        exact h1.fderiv
      rw [hfdL]
      have hre_eq : fderiv ℝ V w 1 = 0 := by
        have hG := congrArg Complex.re (hG_const w hw0)
        simpa [G, hdx0] using hG
      have him_eq : fderiv ℝ V w Complex.I = b := by
        have hG := congrArg Complex.im (hG_const w hw0)
        simpa [G, b] using hG
      ext z
      have hz_eq : z = z.re • (1 : ℂ) + z.im • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [hz_eq]
      rw [map_add, map_smul, map_smul, hre_eq, him_eq]
      simp [mul_comm]
    have heq := hHconv.eqOn_of_fderivWithin_eq hdiffV hdiffL hHo.uniqueDiffOn hfeq
      (x := (1 : ℂ)) (by simp [H]) (by simp [c])
    exact fun w hw ↦ heq hw
  refine ⟨b, c, fun z hz ↦ ?_⟩
  have hz_slit : z ∈ Complex.slitPlane := cracktipSet_compl ▸ hz
  set w : ℂ := z ^ (1 / 2 : ℂ)
  have hw_re : 0 < w.re := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [show w = z ^ (1 / 2 : ℂ) from rfl, hhalf, Complex.cpow_ofReal_re]
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz_slit
    have harg : Complex.arg z ∈ Ioo (-Real.pi) Real.pi :=
      ⟨Complex.neg_pi_lt_arg z,
        lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.mem_slitPlane_iff_arg.1 hz_slit).1⟩
    refine mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hz0) _) ?_
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [harg.1], by linarith [harg.2]⟩
  have hw_sq : w ^ 2 = z := by
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz_slit
    rw [show w = z ^ (1 / 2 : ℂ) from rfl, Complex.cpow_def_of_ne_zero hz0, sq, ← Complex.exp_add,
      ← mul_add, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, mul_one, Complex.exp_log hz0]
  have h1 := hV_half w hw_re
  simpa [V, hw_re, hw_sq] using h1

end PaperLib.MumfordShah
