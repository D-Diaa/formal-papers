module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P2.HalfPlaneHardy

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Forward and Converse Paley–Wiener Theorems for $b$-Line Hardy–Sobolev Spaces

This module establishes the forward and converse Mellin Paley–Wiener bijections characterizing
shifted half-plane Hardy–Sobolev spaces and compactly supported Paley–Wiener spaces:

1. **Right half-plane Paley–Wiener theorem ($H^{2N,2}(\mathbb{C}_{>b})$)**:
   Identifies `leOneSubspace b (2 * N)` with `IsInRightHardySobolev b N` via the Mellin transform,
   with exact Mellin–Plancherel boundary-trace identifications for all derivatives `0 ≤ k ≤ N`.
2. **Left half-plane Paley–Wiener theorem ($H^{2N,2}(\mathbb{C}_{<b})$)**:
   Identifies `geOneSubspace b (2 * N)` with `IsInLeftHardySobolev b N` via the Mellin transform,
   with exact Mellin–Plancherel boundary-trace identifications for all derivatives `0 ≤ k ≤ N`.
3. **Compactly supported Paley–Wiener theorem ($\mathrm{PW}_b^{2N,2}(\mathbb{C}, a)$)**:
   For `1 < a`, proves entire analyticity and iterated Mellin differentiation on
   `compactSupportSubspace b (2 * N) a` and establishes the exact Mellin bijection with
   `IsInPaleyWiener b N a`.

## Main declarations

* `MeasureTheory.HardySobolev.hasRightHardyBoundary_iteratedDeriv_mellin_leOne`,
  `MeasureTheory.HardySobolev.isInRightHardySobolev_mellin_leOne`,
  `MeasureTheory.HardySobolev.leOneSubspace_eq_of_mellin_eqOn`,
  `MeasureTheory.HardySobolev.paleyWiener_rightHardySobolev_converse`.
* `MeasureTheory.HardySobolev.hasLeftHardyBoundary_iteratedDeriv_mellin_geOne`,
  `MeasureTheory.HardySobolev.isInLeftHardySobolev_mellin_geOne`,
  `MeasureTheory.HardySobolev.geOneSubspace_eq_of_mellin_eqOn`,
  `MeasureTheory.HardySobolev.paleyWiener_leftHardySobolev_converse`.
* `MeasureTheory.HardySobolev.mellinConvergent_compactSupport`,
  `MeasureTheory.HardySobolev.differentiable_mellin_compactSupport`,
  `MeasureTheory.HardySobolev.iteratedDeriv_mellin_compactSupport`,
  `MeasureTheory.HardySobolev.isInPaleyWiener_mellin_compactSupport`,
  `MeasureTheory.HardySobolev.paleyWiener_converse_compactSupport`.

## Source correspondence

Forward and converse Paley–Wiener theorems for the $b$-line Hardy–Sobolev support subspaces
$M_{(0,1]} W_b^{2N,2}(\mathbb{R}_{>0})$, $M_{[1,\infty)} W_b^{2N,2}(\mathbb{R}_{>0})$, and
$M_{[1/a,1]} W_b^{2N,2}(\mathbb{R}_{>0})$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal FourierTransform InnerProductSpace BigOperators

namespace MeasureTheory.HardySobolev

private lemma mellin_congr_ae {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g)
    (s : ℂ) : mellin f s = mellin g s :=
  integral_congr_ae (h.mono fun _ ht ↦ by dsimp only; rw [ht])

private lemma mellinConvergent_congr_ae {f g : ℝ → ℂ}
    (h : f =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g) (s : ℂ) :
    MellinConvergent f s ↔ MellinConvergent g s :=
  integrable_congr (h.mono fun _ ht ↦ by dsimp only; rw [ht])

/-! ### 4. Forward and converse Paley–Wiener theorems -/

section PaleyWienerTheorems

private lemma iteratedDeriv_comp_const_add (F : ℂ → ℂ) (b : ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w : ℂ ↦ F (b + w)) z = iteratedDeriv k F (b + z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv k (fun w : ℂ ↦ F (b + w)) = fun w ↦ iteratedDeriv k F (b + w) from
        funext ih]
    exact deriv_comp_const_add (iteratedDeriv k F) b z

private lemma deriv_comp_const_sub_complex (g : ℂ → ℂ) (b z : ℂ) :
    deriv (fun w : ℂ ↦ g (b - w)) z = -deriv g (b - z) := by
  by_cases hg : DifferentiableAt ℂ g (b - z)
  · have hd : HasDerivAt (fun w : ℂ ↦ g (b - w)) (-deriv g (b - z)) z := by
      simpa [Function.comp_def] using
        hg.hasDerivAt.comp z ((hasDerivAt_const z b).sub (hasDerivAt_id z))
    exact hd.deriv
  · have hng : ¬DifferentiableAt ℂ (fun w : ℂ ↦ g (b - w)) z := fun h ↦ by
      have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ g (b - w)) (b - (b - z)) := by
        simpa [sub_sub_cancel] using h
      have hcomp := h1.comp (b - z) ((differentiableAt_const b).sub differentiableAt_id)
      exact hg (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp))
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hng, neg_zero]

private lemma iteratedDeriv_comp_const_sub (F : ℂ → ℂ) (b : ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w : ℂ ↦ F (b - w)) z = (-1 : ℂ) ^ k * iteratedDeriv k F (b - z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv k (fun w : ℂ ↦ F (b - w)) =
        fun w ↦ (-1 : ℂ) ^ k * iteratedDeriv k F (b - w) from funext ih,
      deriv_const_mul_field, deriv_comp_const_sub_complex, pow_succ]
    ring

private noncomputable def negL2ₗᵢ :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg volume)
    (Measure.measurePreserving_neg volume) (ae_of_all _ neg_neg)

private lemma coeFn_negL2ₗᵢ (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (negL2ₗᵢ u : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (u : ℝ → ℂ) (-x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg volume)
    (Measure.measurePreserving_neg volume) (ae_of_all _ neg_neg) u

private lemma fourier_negL2ₗᵢ (u : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (negL2ₗᵢ u) = negL2ₗᵢ (Lp.fourierTransformₗᵢ ℝ ℂ u) := by
  have hdense := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top
  refine congrFun (hdense.equalizer
    ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp negL2ₗᵢ.continuous)
    (negL2ₗᵢ.continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous)
    (funext fun φ : SchwartzMap ℝ ℂ ↦ ?_)) u
  dsimp only [Function.comp_apply]
  have hφ_int : Integrable (φ : ℝ → ℂ) volume := φ.integrable (μ := volume)
  have hφ_mem : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 (μ := volume)
  have hneg_int : Integrable (fun x : ℝ ↦ (φ : ℝ → ℂ) (-x)) volume := hφ_int.comp_neg
  have hneg_mem : MemLp (fun x : ℝ ↦ (φ : ℝ → ℂ) (-x)) 2 volume :=
    hφ_mem.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have h1 : negL2ₗᵢ (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ) =
      hneg_mem.toLp (fun x : ℝ ↦ (φ : ℝ → ℂ) (-x)) := by
    refine Lp.ext ((coeFn_negL2ₗᵢ _).trans ?_)
    have hcomp :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
        hφ_mem.coeFn_toLp
    exact hcomp.trans hneg_mem.coeFn_toLp.symm
  rw [h1]
  refine Lp.ext ?_
  have hL :
      (Lp.fourierTransformₗᵢ ℝ ℂ (hneg_mem.toLp fun x : ℝ ↦ (φ : ℝ → ℂ) (-x)) : ℝ → ℂ) =ᵐ[volume]
        𝓕 (fun x : ℝ ↦ (φ : ℝ → ℂ) (-x)) := hneg_int.coeFn_fourier_toLp hneg_mem
  have hR :
      (negL2ₗᵢ (Lp.fourierTransformₗᵢ ℝ ℂ (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ)) : ℝ → ℂ) =ᵐ[
          volume]
        fun ξ : ℝ ↦ 𝓕 (φ : ℝ → ℂ) (-ξ) := by
    refine (coeFn_negL2ₗᵢ _).trans ?_
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (hφ_int.coeFn_fourier_toLp hφ_mem)
  filter_upwards [hL, hR] with ξ hξL hξR
  rw [hξL, hξR, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [neg_neg]; congr 3; push_cast; ring

private lemma norm_sub_sq_le_two_mul (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma integral_norm_sq_Lp_eq {μ : Measure ℝ} (G : Lp ℂ 2 μ) :
    ∫ t : ℝ, ‖(G : ℝ → ℂ) t‖ ^ 2 ∂μ = ‖G‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℂ) G G
  have hre : (⟪G, G⟫_ℂ).re = ‖G‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [← hre, h]
  have heq : (fun t : ℝ ↦ ⟪(G : ℝ → ℂ) t, (G : ℝ → ℂ) t⟫_ℂ) =
      fun t : ℝ ↦ ((‖(G : ℝ → ℂ) t‖ ^ 2 : ℝ) : ℂ) := by
    ext t; simp [inner_self_eq_norm_sq_to_K]
  rw [heq, integral_complex_ofReal, Complex.ofReal_re]

private lemma integral_norm_sq_eq_toLp_sq {μ : Measure ℝ} {f : ℝ → ℂ} (hf : MemLp f 2 μ) :
    ∫ t : ℝ, ‖f t‖ ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
  rw [← integral_norm_sq_Lp_eq (hf.toLp f)]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ ht ↦ by dsimp only; rw [ht])

private lemma halfPlaneLaplaceExt_boundary_ae_eq_fourier {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    (fun y : ℝ ↦ Complex.halfPlaneLaplaceExt σ (Complex.I * (y : ℂ))) =ᵐ[volume]
      (mellinVerticalScaleL2ₗᵢ ℂ (Lp.fourierTransformₗᵢ ℝ ℂ
        (((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hσ).toLp
          (Set.indicator (Set.Ioi (0 : ℝ)) σ))) : ℝ → ℂ) := by
  have hF := Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt hσ
  have hBmem : MemLp (fun y : ℝ ↦ Complex.halfPlaneLaplaceExt σ (Complex.I * (y : ℂ))) 2
      mellinVerticalMeasure :=
    memLp_two_mellinVerticalMeasure_iff.2 ((memLp_two_iff_integrable_sq_norm
      hF.aestronglyMeasurable_boundary).mpr hF.integrable_sq_boundary)
  let B : Lp ℂ 2 mellinVerticalMeasure := hBmem.toLp _
  have hS_mem : MemLp (Set.indicator (Set.Ioi (0 : ℝ)) σ) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hσ
  let S : Lp ℂ 2 (volume : Measure ℝ) := hS_mem.toLp (Set.indicator (Set.Ioi (0 : ℝ)) σ)
  let G : Lp ℂ 2 mellinVerticalMeasure := mellinVerticalScaleL2ₗᵢ ℂ (Lp.fourierTransformₗᵢ ℝ ℂ S)
  suffices hBG : B = G by
    have hcoe : (B : ℝ → ℂ) =ᵐ[mellinVerticalMeasure] (G : ℝ → ℂ) := by rw [hBG]
    exact ae_mellinVerticalMeasure_iff.1 (hBmem.coeFn_toLp.symm.trans hcoe)
  let σn : ℕ → ℝ → ℂ := fun n ↦ Set.indicator (Set.Ioc (0 : ℝ) (n : ℝ)) σ
  have hσn_mem : ∀ n : ℕ, MemLp (σn n) 2 (volume.restrict (Set.Ioi (0 : ℝ))) := fun n ↦
    hσ.indicator measurableSet_Ioc.nullMeasurableSet
  have hσn_int : ∀ n : ℕ, IntegrableOn (σn n) (Set.Ioi (0 : ℝ)) := fun n ↦ by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (n : ℝ))) :=
      ⟨by simp [Real.volume_Ioc]⟩
    have h1 : MemLp σ 1 (volume.restrict (Set.Ioc (0 : ℝ) (n : ℝ))) :=
      (hσ.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)).mono_exponent
        (by norm_num)
    dsimp only [σn]
    rw [IntegrableOn, ← memLp_one_iff_integrable,
      memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    exact h1
  have hBn_eq_Gn : ∀ n : ℕ,
      (fun y : ℝ ↦ Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ))) =ᵐ[volume]
        (mellinVerticalScaleL2ₗᵢ ℂ (Lp.fourierTransformₗᵢ ℝ ℂ
          (((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
            (hσn_mem n)).toLp (Set.indicator (Set.Ioi (0 : ℝ)) (σn n)))) : ℝ → ℂ) := fun n ↦ by
    have hFn := Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt (hσn_mem n)
    let f₀ : ℝ → ℂ := Set.indicator (Set.Ioi (0 : ℝ)) (σn n)
    have hf₀_int : Integrable f₀ volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (hσn_int n)
    have hf₀_mem : MemLp f₀ 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr (hσn_mem n)
    have hfour_eq :
        (mellinVerticalScaleL2ₗᵢ ℂ (Lp.fourierTransformₗᵢ ℝ ℂ (hf₀_mem.toLp f₀)) : ℝ → ℂ) =ᵐ[
            volume]
          fun y : ℝ ↦ Complex.halfPlaneLaplace (σn n) (Complex.I * (y : ℂ)) := by
      have hff : (Lp.fourierTransformₗᵢ ℝ ℂ (hf₀_mem.toLp f₀) : ℝ → ℂ) =ᵐ[volume] 𝓕 f₀ :=
        hf₀_int.coeFn_fourier_toLp hf₀_mem
      have hsc := (coeFn_mellinVerticalScaleL2ₗᵢ
        (Lp.fourierTransformₗᵢ ℝ ℂ (hf₀_mem.toLp f₀))).trans
        (ae_mellinVerticalMeasure_iff.1
          (measurePreserving_div_two_pi_mellinVerticalMeasure.quasiMeasurePreserving.ae_eq_comp
            hff))
      refine hsc.mono fun y hy ↦ hy.trans ?_
      dsimp only [Function.comp_apply]
      rw [Real.fourier_real_eq_integral_exp_smul, Complex.halfPlaneLaplace_def,
        ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases ht : t ∈ Set.Ioi (0 : ℝ)
      · dsimp only [f₀]
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul]
        have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
        have hexp : Complex.exp
              (((-2 * Real.pi * t * (y / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (-(Complex.I * (y : ℂ)) * (t : ℂ)) := by
          congr 1; push_cast; field_simp [hpi]
        rw [hexp, mul_comm]
      · simp [f₀, ht]
    have hbdry_lap :
        (fun y : ℝ ↦ Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ))) =ᵐ[volume]
          fun y : ℝ ↦ Complex.halfPlaneLaplace (σn n) (Complex.I * (y : ℂ)) := by
      have hH : Complex.IsInHalfPlaneHardy (fun z : ℂ ↦ if 0 < z.re then
            Complex.halfPlaneLaplace (σn n) z else
            Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (z.im : ℂ))) := by
        refine isInHalfPlaneHardy_congr_ae hFn (fun z hz ↦ ?_) (ae_of_all _ fun y ↦ ?_)
        · have hre : 0 < z.re := Complex.mem_openRightHalfPlane_iff.mp hz
          simp [hre, hz]
        · simp
      have hcont : ContinuousOn (Complex.halfPlaneLaplace (σn n))
          Complex.closedRightHalfPlane := by
        rw [show Complex.halfPlaneLaplace (σn n) =
            fun z : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), σn n t * Complex.exp (-z * (t : ℂ)) from
          funext fun z ↦ Complex.halfPlaneLaplace_def (σn n) z]
        refine MeasureTheory.continuousOn_of_dominated (μ := volume.restrict (Set.Ioi (0 : ℝ)))
          (F := fun z t ↦ σn n t * Complex.exp (-z * (t : ℂ)))
          (bound := fun t ↦ ‖σn n t‖)
          (fun _ _ ↦ (hσn_int n).aestronglyMeasurable.mul
            (Continuous.aestronglyMeasurable (by fun_prop)))
          (fun z hz ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t (_ht : 0 < t) ↦ by
            rw [norm_mul, Complex.norm_exp]
            simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, mul_zero, sub_zero]
            exact mul_le_of_le_one_right (norm_nonneg _)
              (Real.exp_le_one_iff.mpr
                (by nlinarith [Complex.mem_closedRightHalfPlane_iff.mp hz])))
          (hσn_int n).norm (ae_of_all _ fun _ ↦ (Continuous.continuousOn (by fun_prop)))
      have himag_mem : ∀ y : ℝ, Complex.I * (y : ℂ) ∈ Complex.closedRightHalfPlane := fun y ↦ by
        rw [← Complex.imagAxisParam_def]
        exact Complex.imagAxisParam_mem_closedRightHalfPlane y
      have hlim : ∀ y : ℝ, Tendsto (fun η : ℝ ↦
            Complex.halfPlaneLaplace (σn n) ((η : ℂ) + Complex.I * (y : ℂ)))
          (𝓝[>] (0 : ℝ)) (𝓝 (Complex.halfPlaneLaplace (σn n) (Complex.I * (y : ℂ)))) := fun y ↦ by
        have hmap : Tendsto (fun η : ℝ ↦ (η : ℂ) + Complex.I * (y : ℂ)) (𝓝[>] (0 : ℝ))
            (𝓝[Complex.closedRightHalfPlane] (Complex.I * (y : ℂ))) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using ((Complex.continuous_ofReal.tendsto 0).add
              (tendsto_const_nhds (x := Complex.I * (y : ℂ)))).mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ by
              simp [Complex.mem_closedRightHalfPlane_iff, hη.le])
        exact (hcont _ (himag_mem y)).tendsto.comp hmap
      let ηk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
      have hηk_pos : ∀ k : ℕ, 0 < ηk k := fun k ↦ inv_pos.mpr (by positivity)
      have hηk_tend : Tendsto ηk atTop (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall hηk_pos)
        exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcont_line :
          Continuous (fun y : ℝ ↦ Complex.halfPlaneLaplace (σn n) (Complex.I * (y : ℂ))) :=
        hcont.comp_continuous (continuous_const.mul Complex.continuous_ofReal) himag_mem
      have hsub : ∀ k : ℕ, Integrable (fun y : ℝ ↦
          ‖Complex.halfPlaneLaplace (σn n) ((ηk k : ℂ) + Complex.I * (y : ℂ)) -
            Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ))‖ ^ 2) volume := fun k ↦ by
        simpa [hηk_pos k] using hH.integrable_sq_sub_boundary (hηk_pos k)
      have hpt : ∀ y : ℝ, Tendsto (fun k : ℕ ↦ ENNReal.ofReal
            (‖Complex.halfPlaneLaplace (σn n) ((ηk k : ℂ) + Complex.I * (y : ℂ)) -
              Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ))‖ ^ 2)) atTop
          (𝓝 (ENNReal.ofReal
            (‖Complex.halfPlaneLaplace (σn n) (Complex.I * (y : ℂ)) -
              Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ))‖ ^ 2))) := fun y ↦
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((((hlim y).comp hηk_tend).sub tendsto_const_nhds).norm.pow 2)
      have hlim_int : Tendsto (fun k : ℕ ↦ ∫⁻ y : ℝ, ENNReal.ofReal
            (‖Complex.halfPlaneLaplace (σn n) ((ηk k : ℂ) + Complex.I * (y : ℂ)) -
              Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ))‖ ^ 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (∫ y : ℝ,
              ‖Complex.halfPlaneLaplace (σn n) ((ηk k : ℂ) + Complex.I * (y : ℂ)) -
                Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ))‖ ^ 2))
            atTop (𝓝 (ENNReal.ofReal 0)) := by
          have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (hH.tendsto_boundary.comp hηk_tend)
          refine ht.congr fun k ↦ ?_
          dsimp only [Function.comp_apply]
          congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); simp [hηk_pos k]
        rw [ENNReal.ofReal_zero] at h1
        exact h1.congr fun k ↦ ofReal_integral_eq_lintegral_ofReal (hsub k)
          (ae_of_all _ fun _ ↦ sq_nonneg _)
      have hfatou : ∫⁻ y : ℝ, ENNReal.ofReal
            (‖Complex.halfPlaneLaplace (σn n) (Complex.I * (y : ℂ)) -
              Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ))‖ ^ 2) ≤ 0 := by
        calc ∫⁻ y : ℝ, ENNReal.ofReal
              (‖Complex.halfPlaneLaplace (σn n) (Complex.I * (y : ℂ)) -
                Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ))‖ ^ 2)
            = ∫⁻ y : ℝ, liminf (fun k : ℕ ↦ ENNReal.ofReal
                (‖Complex.halfPlaneLaplace (σn n) ((ηk k : ℂ) + Complex.I * (y : ℂ)) -
                  Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ))‖ ^ 2)) atTop :=
              lintegral_congr fun y ↦ (hpt y).liminf_eq.symm
          _ ≤ liminf (fun k : ℕ ↦ ∫⁻ y : ℝ, ENNReal.ofReal
                (‖Complex.halfPlaneLaplace (σn n) ((ηk k : ℂ) + Complex.I * (y : ℂ)) -
                  Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ))‖ ^ 2)) atTop :=
              lintegral_liminf_le' fun k ↦ (hsub k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
          _ = 0 := hlim_int.liminf_eq
      have hzero : ∫⁻ y : ℝ, ENNReal.ofReal
            (‖Complex.halfPlaneLaplace (σn n) (Complex.I * (y : ℂ)) -
              Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ))‖ ^ 2) = 0 :=
        le_antisymm hfatou bot_le
      have hae := (lintegral_eq_zero_iff'
        (((hcont_line.aestronglyMeasurable.sub
          (by simpa using hH.aestronglyMeasurable_boundary)).norm.pow
            2).aemeasurable.ennreal_ofReal)).mp hzero
      refine hae.mono fun y hy ↦ ?_
      have hsq : ‖Complex.halfPlaneLaplace (σn n) (Complex.I * (y : ℂ)) -
          Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ))‖ ^ 2 = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.mp hy) (sq_nonneg _)
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm
    exact hbdry_lap.trans hfour_eq.symm
  have hBn_mem : ∀ n : ℕ,
      MemLp (fun y : ℝ ↦ Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ))) 2
        mellinVerticalMeasure := fun n ↦
    memLp_two_mellinVerticalMeasure_iff.2 ((memLp_two_iff_integrable_sq_norm
      (Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt (hσn_mem n)).aestronglyMeasurable_boundary
        ).mpr (Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt (hσn_mem n)).integrable_sq_boundary)
  let Bn : ℕ → Lp ℂ 2 mellinVerticalMeasure := fun n ↦ (hBn_mem n).toLp _
  have hSn_mem : ∀ n : ℕ, MemLp (Set.indicator (Set.Ioi (0 : ℝ)) (σn n)) 2 volume := fun n ↦
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr (hσn_mem n)
  let Sn : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦
    (hSn_mem n).toLp (Set.indicator (Set.Ioi (0 : ℝ)) (σn n))
  let Gn : ℕ → Lp ℂ 2 mellinVerticalMeasure := fun n ↦
    mellinVerticalScaleL2ₗᵢ ℂ (Lp.fourierTransformₗᵢ ℝ ℂ (Sn n))
  have hBn_eq : ∀ n : ℕ, Bn n = Gn n := fun n ↦ Lp.ext (ae_mellinVerticalMeasure_iff.2
    (EventuallyEq.trans (ae_mellinVerticalMeasure_iff.1 (hBn_mem n).coeFn_toLp) (hBn_eq_Gn n)))
  have hσ_sub_int : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦ ‖σn n t - σ t‖ ^ 2) (Set.Ioi (0 : ℝ)) :=
    fun n ↦ (((hσn_mem n).sub hσ).norm).integrable_sq
  have hσ_dom : Tendsto (fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖σn n t - σ t‖ ^ 2)
      atTop (𝓝 0) := by
    conv_rhs => rw [show (0 : ℝ) = ∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖σ t‖ ^ 2)
      (fun n ↦ (hσ_sub_int n).aestronglyMeasurable)
      (hσ.norm.integrable_sq)
      (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hle : t ≤ (n : ℝ)
        · simp [σn, ht, hle]
        · simp [σn, ht, hle])
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hmem : t ∈ Set.Ioc (0 : ℝ) (n : ℝ) := ⟨ht, hN.trans (Nat.cast_le.mpr hn)⟩
    simp [σn, hmem]
  have hS_tend : Tendsto Sn atTop (𝓝 S) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ n : ℕ, ‖Sn n - S‖ ^ 2 = ∫ t in Set.Ioi (0 : ℝ), ‖σn n t - σ t‖ ^ 2 :=
      fun n ↦ by
        have hmem_ind : MemLp (Set.indicator (Set.Ioi (0 : ℝ)) (σn n - σ)) 2 volume :=
          (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
            ((hσn_mem n).sub hσ)
        have hsub : Sn n - S = hmem_ind.toLp (Set.indicator (Set.Ioi (0 : ℝ)) (σn n - σ)) := by
          refine Lp.ext ?_
          filter_upwards [Lp.coeFn_sub (Sn n) S, (hSn_mem n).coeFn_toLp, hS_mem.coeFn_toLp,
            hmem_ind.coeFn_toLp] with t h1 h2 h3 h4
          rw [h1, Pi.sub_apply, h2, h3, h4]
          by_cases ht : t ∈ Set.Ioi (0 : ℝ) <;> simp [ht]
        rw [hsub, ← integral_norm_sq_eq_toLp_sq hmem_ind, ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        by_cases ht : t ∈ Set.Ioi (0 : ℝ) <;> simp [ht]
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (‖Sn n - S‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (hσ_dom.congr fun n ↦ (hnorm_sq n).symm)
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hG_tend : Tendsto Gn atTop (𝓝 G) :=
    ((mellinVerticalScaleL2ₗᵢ ℂ).continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous).tendsto S
      |>.comp hS_tend
  have hB_tend : Tendsto Bn atTop (𝓝 B) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ n : ℕ, ‖Bn n - B‖ ^ 2 = ∫ t in Set.Ioi (0 : ℝ), ‖σn n t - σ t‖ ^ 2 :=
      fun n ↦ by
        have hFn := Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt (hσn_mem n)
        have hsub_mem : MemLp (fun y : ℝ ↦
            Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ)) -
              Complex.halfPlaneLaplaceExt σ (Complex.I * (y : ℂ))) 2 mellinVerticalMeasure :=
          memLp_two_mellinVerticalMeasure_iff.2 ((memLp_two_iff_integrable_sq_norm
            (hFn.aestronglyMeasurable_boundary.sub hF.aestronglyMeasurable_boundary)).mpr
            (by
              have h1 := hFn.integrable_sq_boundary
              have h2 := hF.integrable_sq_boundary
              exact ((h1.const_mul 2).add (h2.const_mul 2)).mono'
                ((hFn.aestronglyMeasurable_boundary.sub hF.aestronglyMeasurable_boundary).norm.pow
                  2)
                (ae_of_all _ fun y ↦ by
                  dsimp only [Pi.add_apply, Pi.sub_apply]
                  rw [Real.norm_of_nonneg (sq_nonneg _)]
                  exact norm_sub_sq_le_two_mul _ _)))
        have hsub_lp : Bn n - B = hsub_mem.toLp _ := by
          refine Lp.ext ?_
          filter_upwards [Lp.coeFn_sub (Bn n) B, (hBn_mem n).coeFn_toLp, hBmem.coeFn_toLp,
            hsub_mem.coeFn_toLp] with y h1 h2 h3 h4
          rw [h1, Pi.sub_apply, h2, h3, h4]
        rw [hsub_lp, ← integral_norm_sq_eq_toLp_sq hsub_mem, mellinVerticalMeasure_def,
          integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        have hpol : ∀ y : ℝ,
            ‖Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ)) -
                Complex.halfPlaneLaplaceExt σ (Complex.I * (y : ℂ))‖ ^ 2 =
              ‖Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ))‖ ^ 2 +
                ‖Complex.halfPlaneLaplaceExt σ (Complex.I * (y : ℂ))‖ ^ 2 -
                2 * (Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ)) *
                  star (Complex.halfPlaneLaplaceExt σ (Complex.I * (y : ℂ)))).re := fun y ↦ by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]; rfl
        have hcross_int : Integrable (fun y : ℝ ↦
            Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ)) *
              star (Complex.halfPlaneLaplaceExt σ (Complex.I * (y : ℂ)))) volume := by
          refine ((hFn.integrable_sq_boundary.add hF.integrable_sq_boundary).div_const 2).mono'
            (hFn.aestronglyMeasurable_boundary.mul
              (Complex.conjCLE.continuous.comp_aestronglyMeasurable
                hF.aestronglyMeasurable_boundary))
            (ae_of_all _ fun y ↦ by
              dsimp only [Pi.add_apply]
              rw [norm_mul, norm_star]
              nlinarith [sq_nonneg (‖Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ))‖ -
                ‖Complex.halfPlaneLaplaceExt σ (Complex.I * (y : ℂ))‖)])
        have hre_int : Integrable (fun y : ℝ ↦
            (Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ)) *
              star (Complex.halfPlaneLaplaceExt σ (Complex.I * (y : ℂ)))).re) volume :=
          Complex.reCLM.integrable_comp hcross_int
        have hadd_int : Integrable (fun y : ℝ ↦
            ‖Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ))‖ ^ 2 +
              ‖Complex.halfPlaneLaplaceExt σ (Complex.I * (y : ℂ))‖ ^ 2) volume :=
          hFn.integrable_sq_boundary.add hF.integrable_sq_boundary
        simp_rw [hpol]
        rw [integral_sub hadd_int (hre_int.const_mul 2),
          integral_add hFn.integrable_sq_boundary hF.integrable_sq_boundary,
          integral_const_mul, mul_sub, mul_add]
        have h1 := Complex.halfPlaneHardyNormSq_halfPlaneLaplaceExt (hσn_mem n)
        have h2 := Complex.halfPlaneHardyNormSq_halfPlaneLaplaceExt hσ
        rw [Complex.halfPlaneHardyNormSq_eq_integral] at h1 h2
        have h3 := Complex.integral_halfPlaneLaplaceExt_mul_star_boundary (hσn_mem n) hσ
        have h3re := congrArg Complex.re h3
        have hσ_star : MemLp (fun t : ℝ ↦ star (σ t)) 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
          hσ.mono (Complex.conjCLE.continuous.comp_aestronglyMeasurable hσ.aestronglyMeasurable)
            (ae_of_all _ fun t ↦ by simp)
        have hcross_t : IntegrableOn (fun t : ℝ ↦ σn n t * star (σ t)) (Set.Ioi (0 : ℝ)) :=
          (hσn_mem n).integrable_mul hσ_star
        have hcross_re : (2 * Real.pi)⁻¹ *
            ∫ y : ℝ, (Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ)) *
              star (Complex.halfPlaneLaplaceExt σ (Complex.I * (y : ℂ)))).re =
            ∫ t in Set.Ioi (0 : ℝ), (σn n t * star (σ t)).re := by
          have hreL : (((2 * Real.pi)⁻¹ : ℝ) * ∫ y : ℝ,
              Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ)) *
                star (Complex.halfPlaneLaplaceExt σ (Complex.I * (y : ℂ)))).re =
              (2 * Real.pi)⁻¹ *
                ∫ y : ℝ, (Complex.halfPlaneLaplaceExt (σn n) (Complex.I * (y : ℂ)) *
                  star (Complex.halfPlaneLaplaceExt σ (Complex.I * (y : ℂ)))).re := by
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              ← Complex.reCLM_apply,
              ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hcross_int]
            rfl
          have hreR : (∫ t in Set.Ioi (0 : ℝ), σn n t * star (σ t)).re =
              ∫ t in Set.Ioi (0 : ℝ), (σn n t * star (σ t)).re := by
            rw [← Complex.reCLM_apply,
              ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hcross_t]
            rfl
          rw [← hreL, ← hreR]; exact h3re
        rw [h1, h2, show (2 * Real.pi)⁻¹ * (2 * ∫ y : ℝ, _) =
            2 * ((2 * Real.pi)⁻¹ * ∫ y : ℝ, _) by ring, hcross_re]
        have hpol_t : ∀ t : ℝ, ‖σn n t - σ t‖ ^ 2 =
            ‖σn n t‖ ^ 2 + ‖σ t‖ ^ 2 - 2 * (σn n t * star (σ t)).re := fun t ↦ by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]; rfl
        have ht1 := (hσn_mem n).norm.integrable_sq
        have ht2 := hσ.norm.integrable_sq
        have ht12 : Integrable (fun t : ℝ ↦ ‖σn n t‖ ^ 2 + ‖σ t‖ ^ 2)
            (volume.restrict (Set.Ioi (0 : ℝ))) := ht1.add ht2
        have htre : IntegrableOn (fun t : ℝ ↦ (σn n t * star (σ t)).re) (Set.Ioi (0 : ℝ)) :=
          Complex.reCLM.integrable_comp hcross_t
        rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hpol_t t,
          integral_sub ht12 (htre.const_mul 2), integral_add ht1 ht2, integral_const_mul]
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (‖Bn n - B‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (hσ_dom.congr fun n ↦ (hnorm_sq n).symm)
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_nhds_unique hB_tend (hG_tend.congr fun n ↦ (hBn_eq n).symm)

private lemma ae_eq_Ioi_of_halfPlaneLaplace_pow_eq {σ₀ σk : ℝ → ℂ}
    (hσ₀ : MemLp σ₀ 2 (volume.restrict (Set.Ioi (0 : ℝ))))
    (hσk : MemLp σk 2 (volume.restrict (Set.Ioi (0 : ℝ)))) (k : ℕ)
    (heq : ∀ z ∈ Complex.openRightHalfPlane,
      Complex.halfPlaneLaplace (fun t : ℝ ↦ ((-t : ℝ) : ℂ) ^ k * σ₀ t) z =
        Complex.halfPlaneLaplace σk z) :
    (fun t : ℝ ↦ ((-t : ℝ) : ℂ) ^ k * σ₀ t) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] σk := by
  let τ : ℝ → ℂ := fun t : ℝ ↦
    Complex.exp (-(t : ℂ)) * (((-t : ℝ) : ℂ) ^ k * σ₀ t - σk t)
  have hτ_mem : MemLp τ 2 (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hm1 : MemLp (fun t : ℝ ↦ Complex.exp (-(t : ℂ)) * ((-t : ℝ) : ℂ) ^ k * σ₀ t) 2
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      let C : ℝ := (2 * ((k : ℝ) + 1) / 1) ^ k
      refine (hσ₀.const_smul C).mono
        (((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (Continuous.aestronglyMeasurable (by fun_prop))).mul hσ₀.aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t (ht : 0 < t) ↦ ?_))
      rw [norm_mul, norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_neg, abs_of_pos ht, Complex.neg_re, Complex.ofReal_re, mul_comm (Real.exp (-t)),
        Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hpow := pow_mul_exp_neg_le k zero_lt_one ht.le
      rw [neg_one_mul] at hpow
      have hle : t ^ k * Real.exp (-t) ≤ C * 1 := by
        refine hpow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith))
          (by positivity))
      rw [mul_one] at hle
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    have hm2 : MemLp (fun t : ℝ ↦ Complex.exp (-(t : ℂ)) * σk t) 2
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine hσk.mono ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        hσk.aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t (ht : 0 < t) ↦ ?_))
      rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
    exact (hm1.sub hm2).ae_eq (ae_of_all _ fun t ↦ by dsimp only [τ, Pi.sub_apply]; ring)
  have hτ_lap : ∀ w : ℝ, 0 < w → Complex.halfPlaneLaplace τ (w : ℂ) = 0 := fun w hw ↦ by
    have hz1 : (w : ℂ) + 1 ∈ Complex.openRightHalfPlane := by
      simp [Complex.mem_openRightHalfPlane_iff]; linarith
    have h2 := integrableOn_pow_mul_sigma_exp_neg hσ₀ k hz1
    have h3 := Complex.integrableOn_mul_exp_neg_of_memLp hσk hz1
    rw [Complex.halfPlaneLaplace_def, show (fun t : ℝ ↦ τ t * Complex.exp (-(w : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ ((-t : ℝ) : ℂ) ^ k * σ₀ t * Complex.exp (-((w : ℂ) + 1) * (t : ℂ)) -
          σk t * Complex.exp (-((w : ℂ) + 1) * (t : ℂ)) by
      ext t; dsimp only [τ]
      rw [show -((w : ℂ) + 1) * (t : ℂ) = -(t : ℂ) + -(w : ℂ) * (t : ℂ) by ring, Complex.exp_add]
      ring, integral_sub h2 h3, ← Complex.halfPlaneLaplace_def, ← Complex.halfPlaneLaplace_def,
      heq _ hz1, sub_self]
  have hτ0 := Complex.ae_eq_zero_Ioi_of_forall_halfPlaneLaplace_eq_zero hτ_mem hτ_lap
  filter_upwards [hτ0] with t ht
  rw [Pi.zero_apply] at ht
  have hexp : Complex.exp (-(t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hexp)

private lemma hasRightHardyBoundary_mellin_Ioc_one {b : ℝ} {f : ℝ → ℂ}
    (hsupp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ioc (0 : ℝ) 1 → f t = 0)
    (hf : MemLp f 2 (mellinMeasure b)) :
    HasRightHardyBoundary b (mellin f) (mellinPlancherelₗᵢ ℂ b (hf.toLp f) : ℝ → ℂ) := by
  have hpull : MemLp (mellinLogPullback b f) 2 volume :=
    memLp_two_mellinMeasure_iff_mellinLogPullback.1 hf
  have hσ : MemLp (mellinLogPullback b f) 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hpull.restrict (Set.Ioi 0)
  have hH := Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt hσ
  have hpl : mellinPlancherelₗᵢ ℂ b (hf.toLp f) =
      mellinVerticalScaleL2ₗᵢ ℂ (Lp.fourierTransformₗᵢ ℝ ℂ
        (hpull.toLp (mellinLogPullback b f))) := by
    rw [mellinPlancherelₗᵢ_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      mellinLogPullbackL2ₗᵢ_toLp]
  have hind : ((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hσ).toLp
        (Set.indicator (Set.Ioi (0 : ℝ)) (mellinLogPullback b f)) =
      hpull.toLp (mellinLogPullback b f) := by
    rw [MemLp.toLp_eq_toLp_iff]
    have hne0 : ∀ᵐ u : ℝ, u ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [ae_mellinLogPullback_eq_zero_of_support_Ioc_one (b := b) hsupp, hne0]
      with u hu hne
    by_cases hu0 : u ∈ Set.Ioi (0 : ℝ)
    · simp [hu0]
    · have huneg : u < 0 := lt_of_le_of_ne (not_lt.mp hu0) hne
      rw [Set.indicator_of_notMem hu0, hu huneg]
  have hbdry : (fun y : ℝ ↦ Complex.halfPlaneLaplaceExt (mellinLogPullback b f)
        (Complex.I * (y : ℂ))) =ᵐ[volume]
      (mellinPlancherelₗᵢ ℂ b (hf.toLp f) : ℝ → ℂ) := by
    rw [hpl, ← hind]
    exact halfPlaneLaplaceExt_boundary_ae_eq_fourier hσ
  rw [hasRightHardyBoundary_iff]
  refine isInHalfPlaneHardy_congr_ae hH (fun z hz ↦ ?_) ?_
  · have hre : 0 < z.re := Complex.mem_openRightHalfPlane_iff.mp hz
    simp only [hre, ↓reduceIte]
    rw [Complex.halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz,
      ← mellin_eq_halfPlaneLaplace_of_support_Ioc_one hsupp z]
  · refine hbdry.mono fun y hy ↦ ?_
    have hre : ¬(0 < (Complex.I * (y : ℂ)).re) := by simp
    simp only [hre, ↓reduceIte, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
    exact hy

private lemma hasLeftHardyBoundary_mellin_Ici_one {b : ℝ} {f : ℝ → ℂ}
    (hsupp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ici (1 : ℝ) → f t = 0)
    (hf : MemLp f 2 (mellinMeasure b)) :
    HasLeftHardyBoundary b (mellin f) (mellinPlancherelₗᵢ ℂ b (hf.toLp f) : ℝ → ℂ) := by
  have hpull : MemLp (mellinLogPullback b f) 2 volume :=
    memLp_two_mellinMeasure_iff_mellinLogPullback.1 hf
  let σ : ℝ → ℂ := fun v : ℝ ↦ mellinLogPullback b f (-v)
  have hpull_neg : MemLp σ 2 volume :=
    hpull.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hσ : MemLp σ 2 (volume.restrict (Set.Ioi (0 : ℝ))) := hpull_neg.restrict (Set.Ioi 0)
  have hH := Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt hσ
  have hind : ((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hσ).toLp
        (Set.indicator (Set.Ioi (0 : ℝ)) σ) =
      negL2ₗᵢ (hpull.toLp (mellinLogPullback b f)) := by
    refine Lp.ext ?_
    have hneg_ae : (negL2ₗᵢ (hpull.toLp (mellinLogPullback b f)) : ℝ → ℂ) =ᵐ[volume] σ :=
      (coeFn_negL2ₗᵢ _).trans
        ((Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
          hpull.coeFn_toLp)
    have hne0 : ∀ᵐ v : ℝ, v ≠ 0 := by rw [ae_iff]; simp
    have hpos_ae := ae_mellinLogPullback_eq_zero_of_support_Ici_one (b := b) hsupp
    have h0_neg : ∀ᵐ v : ℝ, v < 0 → σ v = 0 := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
      have h1 : ∀ᵐ v : ℝ, 0 < -v → mellinLogPullback b f (-v) = 0 := hmp.ae hpos_ae
      exact h1.mono fun v hv hvn ↦ hv (neg_pos.mpr hvn)
    refine (MemLp.coeFn_toLp _).trans ?_
    filter_upwards [h0_neg, hne0, hneg_ae] with v hv hne hna
    rw [hna]
    by_cases hv0 : v ∈ Set.Ioi (0 : ℝ)
    · simp [hv0]
    · have hvneg : v < 0 := lt_of_le_of_ne (not_lt.mp hv0) hne
      rw [Set.indicator_of_notMem hv0, hv hvneg]
  have hpl_neg : (fun y : ℝ ↦ (mellinPlancherelₗᵢ ℂ b (hf.toLp f) : ℝ → ℂ) (-y)) =ᵐ[volume]
      (mellinVerticalScaleL2ₗᵢ ℂ (Lp.fourierTransformₗᵢ ℝ ℂ
        (((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hσ).toLp
          (Set.indicator (Set.Ioi (0 : ℝ)) σ))) : ℝ → ℂ) := by
    rw [hind, fourier_negL2ₗᵢ]
    have hpl : mellinPlancherelₗᵢ ℂ b (hf.toLp f) =
        mellinVerticalScaleL2ₗᵢ ℂ (Lp.fourierTransformₗᵢ ℝ ℂ
          (hpull.toLp (mellinLogPullback b f))) := by
      rw [mellinPlancherelₗᵢ_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
        mellinLogPullbackL2ₗᵢ_toLp]
    rw [hpl]
    have h1 :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
        (coeFn_mellinVerticalScaleL2ₗᵢ
          (Lp.fourierTransformₗᵢ ℝ ℂ (hpull.toLp (mellinLogPullback b f))))
    have h2 := coeFn_mellinVerticalScaleL2ₗᵢ
      (negL2ₗᵢ (Lp.fourierTransformₗᵢ ℝ ℂ (hpull.toLp (mellinLogPullback b f))))
    have h3 := measurePreserving_div_two_pi_mellinVerticalMeasure.quasiMeasurePreserving.ae_eq_comp
      (coeFn_negL2ₗᵢ (Lp.fourierTransformₗᵢ ℝ ℂ (hpull.toLp (mellinLogPullback b f))))
    filter_upwards [h1, h2, ae_mellinVerticalMeasure_iff.1 h3] with y hy1 hy2 hy3
    dsimp only [Function.comp_apply] at hy1 hy3 ⊢
    rw [hy1, hy2, hy3, neg_div]
  rw [hasLeftHardyBoundary_iff]
  refine isInHalfPlaneHardy_congr_ae hH (fun z hz ↦ ?_) ?_
  · have hre : 0 < z.re := Complex.mem_openRightHalfPlane_iff.mp hz
    simp only [hre, ↓reduceIte]
    rw [Complex.halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz,
      ← mellin_eq_halfPlaneLaplace_of_support_Ici_one hsupp z]
  · refine (halfPlaneLaplaceExt_boundary_ae_eq_fourier hσ |>.trans hpl_neg.symm).mono fun y hy ↦ ?_
    have hre : ¬(0 < (Complex.I * (y : ℂ)).re) := by simp
    simp only [hre, ↓reduceIte, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
    exact hy

private lemma ae_support_log_pow_smul {E_set : Set ℝ} {f : ℝ → ℂ}
    (hsupp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ E_set → f t = 0) (k : ℕ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      t ∉ E_set → ((Real.log t) ^ k : ℝ) • f t = 0 :=
  hsupp.mono fun _ ht hnot ↦ by rw [ht hnot, smul_zero]

private lemma ae_eq_of_mellin_eqOn_rightHalfPlane {b : ℝ} {f g : ℝ → ℂ}
    (hf_supp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ioc (0 : ℝ) 1 → f t = 0)
    (hg_supp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ioc (0 : ℝ) 1 → g t = 0)
    (hf : MemLp f 2 (mellinMeasure b)) (hg : MemLp g 2 (mellinMeasure b))
    (heq : ∀ s ∈ rightHalfPlane b, mellin f s = mellin g s) :
    f =ᵐ[mellinMeasure b] g := by
  have hσf : MemLp (mellinLogPullback b f) 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (memLp_two_mellinMeasure_iff_mellinLogPullback.1 hf).restrict (Set.Ioi 0)
  have hσg : MemLp (mellinLogPullback b g) 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (memLp_two_mellinMeasure_iff_mellinLogPullback.1 hg).restrict (Set.Ioi 0)
  have hlap := Complex.ae_eq_Ioi_of_halfPlaneLaplace_eq hσf hσg fun z hz ↦ by
    rw [← mellin_eq_halfPlaneLaplace_of_support_Ioc_one hf_supp z,
      ← mellin_eq_halfPlaneLaplace_of_support_Ioc_one hg_supp z]
    exact heq ((b : ℂ) + z) (by simp [Complex.mem_openRightHalfPlane_iff.mp hz])
  have hneg : ∀ᵐ u : ℝ, u < 0 → mellinLogPullback b f u = mellinLogPullback b g u := by
    filter_upwards [ae_mellinLogPullback_eq_zero_of_support_Ioc_one (b := b) hf_supp,
      ae_mellinLogPullback_eq_zero_of_support_Ioc_one (b := b) hg_supp] with u h1 h2 hu
    rw [h1 hu, h2 hu]
  have hne0 : ∀ᵐ u : ℝ, u ≠ 0 := by rw [ae_iff]; simp
  have hpull : mellinLogPullback b f =ᵐ[volume] mellinLogPullback b g := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hlap, hneg, hne0] with u h1 h2 hne
    rcases lt_or_gt_of_ne hne with hu | hu
    · exact h2 hu
    · exact h1 hu
  have hlog := quasiMeasurePreserving_neg_log.ae_eq_comp hpull
  refine ae_mellinMeasure_iff.2 ?_
  filter_upwards [hlog, ae_restrict_mem measurableSet_Ioi] with t ht (ht0 : 0 < t)
  dsimp only [Function.comp_apply] at ht
  rw [mellinLogPullback_apply, mellinLogPullback_apply, neg_neg, Real.exp_log ht0] at ht
  exact smul_right_injective ℂ (Real.exp_pos _).ne' ht

private lemma ae_eq_of_mellin_eqOn_leftHalfPlane {b : ℝ} {f g : ℝ → ℂ}
    (hf_supp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ici (1 : ℝ) → f t = 0)
    (hg_supp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ici (1 : ℝ) → g t = 0)
    (hf : MemLp f 2 (mellinMeasure b)) (hg : MemLp g 2 (mellinMeasure b))
    (heq : ∀ s ∈ leftHalfPlane b, mellin f s = mellin g s) :
    f =ᵐ[mellinMeasure b] g := by
  have hσf : MemLp (fun v : ℝ ↦ mellinLogPullback b f (-v)) 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((memLp_two_mellinMeasure_iff_mellinLogPullback.1 hf).comp_measurePreserving
      (Measure.measurePreserving_neg volume)).restrict (Set.Ioi 0)
  have hσg : MemLp (fun v : ℝ ↦ mellinLogPullback b g (-v)) 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((memLp_two_mellinMeasure_iff_mellinLogPullback.1 hg).comp_measurePreserving
      (Measure.measurePreserving_neg volume)).restrict (Set.Ioi 0)
  have hlap := Complex.ae_eq_Ioi_of_halfPlaneLaplace_eq hσf hσg fun z hz ↦ by
    rw [← mellin_eq_halfPlaneLaplace_of_support_Ici_one hf_supp z,
      ← mellin_eq_halfPlaneLaplace_of_support_Ici_one hg_supp z]
    exact heq ((b : ℂ) - z) (by simp [Complex.mem_openRightHalfPlane_iff.mp hz])
  have hneg_ae : (fun u : ℝ ↦ mellinLogPullback b f u) =ᵐ[volume.restrict (Set.Iio (0 : ℝ))]
      fun u : ℝ ↦ mellinLogPullback b g u := by
    have hmp : MeasurePreserving Neg.neg (volume.restrict (Set.Iio (0 : ℝ)))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      ⟨measurable_neg, by
        rw [← show (Neg.neg ⁻¹' Set.Ioi (0 : ℝ)) = Set.Iio (0 : ℝ) by ext x; simp,
          ← Measure.restrict_map measurable_neg measurableSet_Ioi, Measure.map_neg_eq_self]⟩
    exact (hmp.quasiMeasurePreserving.ae_eq_comp hlap).mono fun u hu ↦ by simpa using hu
  have hpos : ∀ᵐ u : ℝ, 0 < u → mellinLogPullback b f u = mellinLogPullback b g u := by
    filter_upwards [ae_mellinLogPullback_eq_zero_of_support_Ici_one (b := b) hf_supp,
      ae_mellinLogPullback_eq_zero_of_support_Ici_one (b := b) hg_supp] with u h1 h2 hu
    rw [h1 hu, h2 hu]
  have hne0 : ∀ᵐ u : ℝ, u ≠ 0 := by rw [ae_iff]; simp
  have hpull : mellinLogPullback b f =ᵐ[volume] mellinLogPullback b g := by
    filter_upwards [(ae_restrict_iff' measurableSet_Iio).mp hneg_ae, hpos, hne0] with u h1 h2 hne
    rcases lt_or_gt_of_ne hne with hu | hu
    · exact h1 hu
    · exact h2 hu
  have hlog := quasiMeasurePreserving_neg_log.ae_eq_comp hpull
  refine ae_mellinMeasure_iff.2 ?_
  filter_upwards [hlog, ae_restrict_mem measurableSet_Ioi] with t ht (ht0 : 0 < t)
  dsimp only [Function.comp_apply] at ht
  rw [mellinLogPullback_apply, mellinLogPullback_apply, neg_neg, Real.exp_log ht0] at ht
  exact smul_right_injective ℂ (Real.exp_pos _).ne' ht

private lemma iteratedDeriv_mellin_rightHalfPlane {b : ℝ} {f : ℝ → ℂ}
    (hsupp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ioc (0 : ℝ) 1 → f t = 0)
    (hf : MemLp f 2 (mellinMeasure b)) (k : ℕ) {s : ℂ} (hs : s ∈ rightHalfPlane b) :
    iteratedDeriv k (mellin f) s = mellin (fun t : ℝ ↦ ((Real.log t) ^ k : ℝ) • f t) s := by
  have hpull : MemLp (mellinLogPullback b f) 2 volume :=
    memLp_two_mellinMeasure_iff_mellinLogPullback.1 hf
  have hσ : MemLp (mellinLogPullback b f) 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hpull.restrict (Set.Ioi 0)
  have hz : s - (b : ℂ) ∈ Complex.openRightHalfPlane := by
    simp [Complex.mem_openRightHalfPlane_iff, mem_rightHalfPlane_iff.mp hs]
  have hcomp : mellin f = fun w : ℂ ↦
      Complex.halfPlaneLaplace (mellinLogPullback b f) (w - (b : ℂ)) := by
    ext w
    rw [← mellin_eq_halfPlaneLaplace_of_support_Ioc_one hsupp (w - (b : ℂ)), add_sub_cancel]
  have hcomp_deriv : iteratedDeriv k
      (fun z : ℂ ↦ Complex.halfPlaneLaplace (mellinLogPullback b f) (z - (b : ℂ))) s =
      iteratedDeriv k (Complex.halfPlaneLaplace (mellinLogPullback b f)) (s - (b : ℂ)) := by
    have h1 := iteratedDeriv_comp_const_add (Complex.halfPlaneLaplace (mellinLogPullback b f))
      (-(b : ℂ)) k s
    have hfun : (fun w : ℂ ↦ Complex.halfPlaneLaplace (mellinLogPullback b f) (-(b : ℂ) + w)) =
        fun z : ℂ ↦ Complex.halfPlaneLaplace (mellinLogPullback b f) (z - (b : ℂ)) := by
      ext z; ring_nf
    rw [hfun, show -(b : ℂ) + s = s - (b : ℂ) by ring] at h1
    exact h1
  rw [hcomp, hcomp_deriv, iteratedDeriv_halfPlaneLaplace hσ k hz]
  have hbridge := mellin_eq_halfPlaneLaplace_of_support_Ioc_one (b := b)
    (ae_support_log_pow_smul hsupp k) (s - (b : ℂ))
  rw [add_sub_cancel] at hbridge
  rw [hbridge]
  refine congrFun (Complex.halfPlaneLaplace_congr_ae ?_) _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [mellinLogPullback_apply, mellinLogPullback_apply, Real.log_exp, smul_smul,
    Complex.real_smul, Complex.real_smul]
  push_cast
  ring

private lemma iteratedDeriv_mellin_leftHalfPlane {b : ℝ} {f : ℝ → ℂ}
    (hsupp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ici (1 : ℝ) → f t = 0)
    (hf : MemLp f 2 (mellinMeasure b)) (k : ℕ) {s : ℂ} (hs : s ∈ leftHalfPlane b) :
    iteratedDeriv k (mellin f) s = mellin (fun t : ℝ ↦ ((Real.log t) ^ k : ℝ) • f t) s := by
  have hpull : MemLp (mellinLogPullback b f) 2 volume :=
    memLp_two_mellinMeasure_iff_mellinLogPullback.1 hf
  let σ : ℝ → ℂ := fun v : ℝ ↦ mellinLogPullback b f (-v)
  have hσ : MemLp σ 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (hpull.comp_measurePreserving (Measure.measurePreserving_neg volume)).restrict (Set.Ioi 0)
  have hz : (b : ℂ) - s ∈ Complex.openRightHalfPlane := by
    simp only [Complex.mem_openRightHalfPlane_iff, Complex.sub_re, Complex.ofReal_re]
    linarith [mem_leftHalfPlane_iff.mp hs]
  have hcomp : (fun w : ℂ ↦ mellin f ((b : ℂ) - w)) = Complex.halfPlaneLaplace σ := by
    ext w
    exact mellin_eq_halfPlaneLaplace_of_support_Ici_one hsupp w
  have hk_id : iteratedDeriv k (fun w : ℂ ↦ mellin f ((b : ℂ) - w)) ((b : ℂ) - s) =
      (-1 : ℂ) ^ k * iteratedDeriv k (mellin f) s := by
    rw [iteratedDeriv_comp_const_sub, sub_sub_cancel]
  rw [hcomp, iteratedDeriv_halfPlaneLaplace hσ k hz] at hk_id
  have hbridge := mellin_eq_halfPlaneLaplace_of_support_Ici_one (b := b)
    (ae_support_log_pow_smul hsupp k) ((b : ℂ) - s)
  rw [sub_sub_cancel] at hbridge
  have hlap_eq : Complex.halfPlaneLaplace (fun v : ℝ ↦ ((-v : ℝ) : ℂ) ^ k * σ v) ((b : ℂ) - s) =
      (-1 : ℂ) ^ k * Complex.halfPlaneLaplace
        (fun v : ℝ ↦ mellinLogPullback b (fun t : ℝ ↦ ((Real.log t) ^ k : ℝ) • f t) (-v))
        ((b : ℂ) - s) := by
    rw [← Complex.halfPlaneLaplace_smul]
    refine congrFun (Complex.halfPlaneLaplace_congr_ae ?_) _
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    dsimp only [σ, Pi.smul_apply, smul_eq_mul]
    rw [mellinLogPullback_apply, mellinLogPullback_apply, neg_neg, Real.log_exp, smul_smul,
      Complex.real_smul, Complex.real_smul]
    push_cast
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  rw [hlap_eq, ← hbridge] at hk_id
  exact mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0)) hk_id.symm

/-- **Forward Paley–Wiener boundary theorem on `rightHalfPlane b`**: for any
`u : leOneSubspace b (2 * N)`, `iteratedDeriv k (mellin u)` belongs to $H^2(\mathbb{C}_{>b})$ with
exact Mellin–Plancherel boundary trace `mellinPlancherelₗᵢ ℂ b ((log t)^k • u)`. -/
theorem hasRightHardyBoundary_iteratedDeriv_mellin_leOne {b : ℝ} {N : ℕ}
    (u : leOneSubspace b (2 * (N : ℝ))) (k : Fin (N + 1)) :
    HasRightHardyBoundary b (iteratedDeriv (k : ℕ) (mellin (u.1 : ℝ → ℂ)))
      (mellinPlancherelₗᵢ ℂ b ((memLp_log_pow_smul_mellinMeasure u.1 k).toLp
        (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u.1 : ℝ → ℂ) t)) : ℝ → ℂ) := by
  have hsupp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      t ∉ Set.Ioc (0 : ℝ) 1 → (u.1 : ℝ → ℂ) t = 0 :=
    (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp ((mem_leOneSubspace_iff b _).mp u.2)
  have hf0 : MemLp (u.1 : ℝ → ℂ) 2 (mellinMeasure b) := by
    simpa using memLp_log_pow_smul_mellinMeasure u.1 ⟨0, Nat.zero_lt_succ N⟩
  have hfk := memLp_log_pow_smul_mellinMeasure u.1 k
  have hb := hasRightHardyBoundary_mellin_Ioc_one (ae_support_log_pow_smul hsupp k) hfk
  refine hb.congr_ae (fun s hs ↦ ?_) (EventuallyEq.of_eq rfl)
  exact (iteratedDeriv_mellin_rightHalfPlane hsupp hf0 k hs).symm

/-- **Forward Paley–Wiener theorem for $H^{2N,2}(\mathbb{C}_{>b})$**: for every
`u : leOneSubspace b (2 * N)`, `mellin (u.1 : ℝ → ℂ)` belongs to `IsInRightHardySobolev b N`. -/
theorem isInRightHardySobolev_mellin_leOne {b : ℝ} {N : ℕ} (u : leOneSubspace b (2 * (N : ℝ))) :
    IsInRightHardySobolev b N (mellin (u.1 : ℝ → ℂ)) :=
  (isInRightHardySobolev_iff b N _).mpr fun k ↦
    ⟨_, hasRightHardyBoundary_iteratedDeriv_mellin_leOne u k⟩

/-- **Uniqueness on `leOneSubspace`**: if two elements of `leOneSubspace b (2 * N)` have equal
Mellin transforms on `rightHalfPlane b`, they are equal. -/
theorem leOneSubspace_eq_of_mellin_eqOn {b : ℝ} {N : ℕ} {u v : leOneSubspace b (2 * (N : ℝ))}
    (h : ∀ s ∈ rightHalfPlane b, mellin (u.1 : ℝ → ℂ) s = mellin (v.1 : ℝ → ℂ) s) :
    u = v := by
  have hus : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      t ∉ Set.Ioc (0 : ℝ) 1 → (u.1 : ℝ → ℂ) t = 0 :=
    (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp ((mem_leOneSubspace_iff b _).mp u.2)
  have hvs : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      t ∉ Set.Ioc (0 : ℝ) 1 → (v.1 : ℝ → ℂ) t = 0 :=
    (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp ((mem_leOneSubspace_iff b _).mp v.2)
  have hu0 : MemLp (u.1 : ℝ → ℂ) 2 (mellinMeasure b) := by
    simpa using memLp_log_pow_smul_mellinMeasure u.1 ⟨0, Nat.zero_lt_succ N⟩
  have hv0 : MemLp (v.1 : ℝ → ℂ) 2 (mellinMeasure b) := by
    simpa using memLp_log_pow_smul_mellinMeasure v.1 ⟨0, Nat.zero_lt_succ N⟩
  have hae := ae_eq_of_mellin_eqOn_rightHalfPlane hus hvs hu0 hv0 h
  exact Subtype.ext (Lp.ext ((ae_bLineMeasure_iff_mellinMeasure b (2 * (N : ℝ))).mpr hae))

/-- **Converse Paley–Wiener theorem for $H^{2N,2}(\mathbb{C}_{>b})$**: every `F` satisfying
`IsInRightHardySobolev b N F` is represented on `rightHalfPlane b` by a unique
`u : leOneSubspace b (2 * N)` with exact boundary trace agreement for all `0 ≤ k ≤ N`. -/
theorem paleyWiener_rightHardySobolev_converse {b : ℝ} {N : ℕ} {F : ℂ → ℂ}
    (hF : IsInRightHardySobolev b N F) :
    ∃! u : leOneSubspace b (2 * (N : ℝ)),
      (∀ s ∈ rightHalfPlane b, F s = mellin (u.1 : ℝ → ℂ) s) ∧
        ∀ k : Fin (N + 1), HasRightHardyBoundary b (iteratedDeriv (k : ℕ) F)
          (mellinPlancherelₗᵢ ℂ b ((memLp_log_pow_smul_mellinMeasure u.1 k).toLp
            (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u.1 : ℝ → ℂ) t)) : ℝ → ℂ) := by
  choose gk hgk using (isInRightHardySobolev_iff b N F).mp hF
  have hσk : ∀ k : Fin (N + 1), ∃ σk : ℝ → ℂ,
      MemLp σk 2 (volume.restrict (Set.Ioi (0 : ℝ))) ∧
        (∀ z ∈ Complex.openRightHalfPlane,
          iteratedDeriv (k : ℕ) F ((b : ℂ) + z) = Complex.halfPlaneLaplace σk z) := fun k ↦ by
    obtain ⟨σk, hmem, hrep, _, _, _⟩ :=
      Complex.paleyWiener_converse ((hasRightHardyBoundary_iff b _ _).mp (hgk k))
    refine ⟨σk, hmem, fun z hz ↦ ?_⟩
    have hre : 0 < z.re := Complex.mem_openRightHalfPlane_iff.mp hz
    simpa [hre] using hrep z hz
  choose σk hσk_mem hσk_rep using hσk
  let k0 : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
  have hσ_eq : ∀ k : Fin (N + 1),
      (fun t : ℝ ↦ ((-t : ℝ) : ℂ) ^ (k : ℕ) * σk k0 t) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        σk k := fun k ↦ by
    refine ae_eq_Ioi_of_halfPlaneLaplace_pow_eq (hσk_mem k0) (hσk_mem k) (k : ℕ) fun z hz ↦ ?_
    rw [← iteratedDeriv_halfPlaneLaplace (hσk_mem k0) (k : ℕ) hz]
    have heq : Complex.halfPlaneLaplace (σk k0) =ᶠ[𝓝 z] fun w ↦ F ((b : ℂ) + w) := by
      filter_upwards [Complex.isOpen_openRightHalfPlane.mem_nhds hz] with w hw
      exact (hσk_rep k0 w hw).symm
    rw [heq.iteratedDeriv_eq, iteratedDeriv_comp_const_add, hσk_rep k z hz]
  let f : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) 1)
    (fun t : ℝ ↦ (t ^ (-b) : ℝ) • σk k0 (-Real.log t))
  have hf_pull : mellinLogPullback b f =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] σk k0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    have ht1 : Real.exp (-v) ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
    rw [mellinLogPullback_apply]
    dsimp only [f]
    rw [Set.indicator_of_mem ht1, Real.log_exp, neg_neg, smul_smul,
      Real.rpow_def_of_pos (Real.exp_pos (-v)), Real.log_exp, ← Real.exp_add,
      show -b * v + -v * -b = 0 by ring, Real.exp_zero, one_smul]
  have hf_supp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ioc (0 : ℝ) 1 → f t = 0 :=
    ae_of_all _ fun t ht ↦ Set.indicator_of_notMem ht _
  have hf_mem_k : ∀ k : Fin (N + 1),
      MemLp (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • f t) 2 (mellinMeasure b) := fun k ↦ by
    rw [memLp_two_mellinMeasure_iff_mellinLogPullback]
    have hpull_k : mellinLogPullback b (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • f t) =ᵐ[
        volume.restrict (Set.Ioi (0 : ℝ))] σk k := by
      filter_upwards [hf_pull, hσ_eq k, ae_restrict_mem measurableSet_Ioi] with v hv1 hv2 _
      rw [mellinLogPullback_apply, Real.log_exp, smul_comm, ← mellinLogPullback_apply, hv1,
        Complex.real_smul, Complex.ofReal_pow, hv2]
    have hmem_ind : MemLp (Set.indicator (Set.Ioi (0 : ℝ))
        (mellinLogPullback b (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • f t))) 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
        ((hσk_mem k).ae_eq hpull_k.symm)
    refine hmem_ind.ae_eq ?_
    have hne0 : ∀ᵐ v : ℝ, v ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with v hne
    rcases lt_or_gt_of_ne hne with hv | hv
    · have hnot : v ∉ Set.Ioi (0 : ℝ) := not_lt.mpr hv.le
      rw [Set.indicator_of_notMem hnot, mellinLogPullback_apply, Real.log_exp]
      have hgt : 1 < Real.exp (-v) := Real.one_lt_exp_iff.mpr (neg_pos.mpr hv)
      dsimp only [f]
      rw [Set.indicator_of_notMem (by simp [not_le.mpr hgt]), smul_zero, smul_zero]
    · simp [hv]
  have hf_b : MemLp f 2 (bLineMeasure b (2 * (N : ℝ))) :=
    memLp_bLineMeasure_two_mul_nat_iff.mpr hf_mem_k
  let u : leOneSubspace b (2 * (N : ℝ)) := ⟨hf_b.toLp f, by
    rw [mem_leOneSubspace_iff, ae_bLineMeasure_iff]
    filter_upwards [(ae_bLineMeasure_iff b (2 * (N : ℝ))).mp hf_b.coeFn_toLp, hf_supp]
      with t ht1 ht2 hnot
    rw [ht1, ht2 hnot]⟩
  have hu_eq : ∀ s : ℂ, mellin (u.1 : ℝ → ℂ) s = mellin f s := fun s ↦ by
    refine mellin_congr_ae ?_ s
    exact (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp hf_b.coeFn_toLp
  have hu_rep : ∀ s ∈ rightHalfPlane b, F s = mellin (u.1 : ℝ → ℂ) s := fun s hs ↦ by
    have hz : s - (b : ℂ) ∈ Complex.openRightHalfPlane := by
      simp [Complex.mem_openRightHalfPlane_iff, mem_rightHalfPlane_iff.mp hs]
    have h0 := hσk_rep k0 (s - (b : ℂ)) hz
    simp only [k0, iteratedDeriv_zero, add_sub_cancel] at h0
    have h1 := mellin_eq_halfPlaneLaplace_of_support_Ioc_one (b := b) hf_supp (s - (b : ℂ))
    rw [add_sub_cancel] at h1
    rw [h0, hu_eq s, h1]
    exact congrFun (Complex.halfPlaneLaplace_congr_ae hf_pull.symm) _
  refine ⟨u, ⟨hu_rep, fun k ↦ ?_⟩, fun v ⟨hv_rep, _⟩ ↦ ?_⟩
  · have hb := hasRightHardyBoundary_iteratedDeriv_mellin_leOne u k
    refine hb.congr_ae (fun s hs ↦ ?_) (EventuallyEq.of_eq rfl)
    have heq : mellin (u.1 : ℝ → ℂ) =ᶠ[𝓝 s] F := by
      filter_upwards [(isOpen_rightHalfPlane b).mem_nhds hs] with w hw
      exact (hu_rep w hw).symm
    exact heq.iteratedDeriv_eq (k : ℕ)
  · exact leOneSubspace_eq_of_mellin_eqOn fun s hs ↦ (hv_rep s hs).symm.trans (hu_rep s hs)

/-- **Forward Paley–Wiener boundary theorem on `leftHalfPlane b`**: for any
`u : geOneSubspace b (2 * N)`, `iteratedDeriv k (mellin u)` belongs to $H^2(\mathbb{C}_{<b})$ with
exact Mellin–Plancherel boundary trace `mellinPlancherelₗᵢ ℂ b ((log t)^k • u)`. -/
theorem hasLeftHardyBoundary_iteratedDeriv_mellin_geOne {b : ℝ} {N : ℕ}
    (u : geOneSubspace b (2 * (N : ℝ))) (k : Fin (N + 1)) :
    HasLeftHardyBoundary b (iteratedDeriv (k : ℕ) (mellin (u.1 : ℝ → ℂ)))
      (mellinPlancherelₗᵢ ℂ b ((memLp_log_pow_smul_mellinMeasure u.1 k).toLp
        (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u.1 : ℝ → ℂ) t)) : ℝ → ℂ) := by
  have hsupp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      t ∉ Set.Ici (1 : ℝ) → (u.1 : ℝ → ℂ) t = 0 :=
    (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp ((mem_geOneSubspace_iff b _).mp u.2)
  have hf0 : MemLp (u.1 : ℝ → ℂ) 2 (mellinMeasure b) := by
    simpa using memLp_log_pow_smul_mellinMeasure u.1 ⟨0, Nat.zero_lt_succ N⟩
  have hfk := memLp_log_pow_smul_mellinMeasure u.1 k
  have hb := hasLeftHardyBoundary_mellin_Ici_one (ae_support_log_pow_smul hsupp k) hfk
  refine hb.congr_ae (fun s hs ↦ ?_) (EventuallyEq.of_eq rfl)
  exact (iteratedDeriv_mellin_leftHalfPlane hsupp hf0 k hs).symm

/-- **Forward Paley–Wiener theorem for $H^{2N,2}(\mathbb{C}_{<b})$**: for every
`u : geOneSubspace b (2 * N)`, `mellin (u.1 : ℝ → ℂ)` belongs to `IsInLeftHardySobolev b N`. -/
theorem isInLeftHardySobolev_mellin_geOne {b : ℝ} {N : ℕ} (u : geOneSubspace b (2 * (N : ℝ))) :
    IsInLeftHardySobolev b N (mellin (u.1 : ℝ → ℂ)) :=
  (isInLeftHardySobolev_iff b N _).mpr fun k ↦
    ⟨_, hasLeftHardyBoundary_iteratedDeriv_mellin_geOne u k⟩

/-- **Uniqueness on `geOneSubspace`**: if two elements of `geOneSubspace b (2 * N)` have equal
Mellin transforms on `leftHalfPlane b`, they are equal. -/
theorem geOneSubspace_eq_of_mellin_eqOn {b : ℝ} {N : ℕ} {u v : geOneSubspace b (2 * (N : ℝ))}
    (h : ∀ s ∈ leftHalfPlane b, mellin (u.1 : ℝ → ℂ) s = mellin (v.1 : ℝ → ℂ) s) :
    u = v := by
  have hus : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      t ∉ Set.Ici (1 : ℝ) → (u.1 : ℝ → ℂ) t = 0 :=
    (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp ((mem_geOneSubspace_iff b _).mp u.2)
  have hvs : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      t ∉ Set.Ici (1 : ℝ) → (v.1 : ℝ → ℂ) t = 0 :=
    (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp ((mem_geOneSubspace_iff b _).mp v.2)
  have hu0 : MemLp (u.1 : ℝ → ℂ) 2 (mellinMeasure b) := by
    simpa using memLp_log_pow_smul_mellinMeasure u.1 ⟨0, Nat.zero_lt_succ N⟩
  have hv0 : MemLp (v.1 : ℝ → ℂ) 2 (mellinMeasure b) := by
    simpa using memLp_log_pow_smul_mellinMeasure v.1 ⟨0, Nat.zero_lt_succ N⟩
  have hae := ae_eq_of_mellin_eqOn_leftHalfPlane hus hvs hu0 hv0 h
  exact Subtype.ext (Lp.ext ((ae_bLineMeasure_iff_mellinMeasure b (2 * (N : ℝ))).mpr hae))

/-- **Converse Paley–Wiener theorem for $H^{2N,2}(\mathbb{C}_{<b})$**: every `F` satisfying
`IsInLeftHardySobolev b N F` is represented on `leftHalfPlane b` by a unique
`u : geOneSubspace b (2 * N)` with exact boundary trace agreement for all `0 ≤ k ≤ N`. -/
theorem paleyWiener_leftHardySobolev_converse {b : ℝ} {N : ℕ} {F : ℂ → ℂ}
    (hF : IsInLeftHardySobolev b N F) :
    ∃! u : geOneSubspace b (2 * (N : ℝ)),
      (∀ s ∈ leftHalfPlane b, F s = mellin (u.1 : ℝ → ℂ) s) ∧
        ∀ k : Fin (N + 1), HasLeftHardyBoundary b (iteratedDeriv (k : ℕ) F)
          (mellinPlancherelₗᵢ ℂ b ((memLp_log_pow_smul_mellinMeasure u.1 k).toLp
            (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u.1 : ℝ → ℂ) t)) : ℝ → ℂ) := by
  choose gk hgk using (isInLeftHardySobolev_iff b N F).mp hF
  have hσk : ∀ k : Fin (N + 1), ∃ σk : ℝ → ℂ,
      MemLp σk 2 (volume.restrict (Set.Ioi (0 : ℝ))) ∧
        (∀ z ∈ Complex.openRightHalfPlane,
          (-1 : ℂ) ^ (k : ℕ) * iteratedDeriv (k : ℕ) F ((b : ℂ) - z) =
            Complex.halfPlaneLaplace σk z) := fun k ↦ by
    obtain ⟨σk, hmem, hrep, _, _, _⟩ := Complex.paleyWiener_converse
      (((hasLeftHardyBoundary_iff b _ _).mp (hgk k)).smul ((-1 : ℂ) ^ (k : ℕ)))
    refine ⟨σk, hmem, fun z hz ↦ ?_⟩
    have hre : 0 < z.re := Complex.mem_openRightHalfPlane_iff.mp hz
    simpa [hre, smul_eq_mul] using hrep z hz
  choose σk hσk_mem hσk_rep using hσk
  let k0 : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
  have hσ_eq : ∀ k : Fin (N + 1),
      (fun t : ℝ ↦ ((-t : ℝ) : ℂ) ^ (k : ℕ) * σk k0 t) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        σk k := fun k ↦ by
    refine ae_eq_Ioi_of_halfPlaneLaplace_pow_eq (hσk_mem k0) (hσk_mem k) (k : ℕ) fun z hz ↦ ?_
    rw [← iteratedDeriv_halfPlaneLaplace (hσk_mem k0) (k : ℕ) hz]
    have heq : Complex.halfPlaneLaplace (σk k0) =ᶠ[𝓝 z] fun w ↦ F ((b : ℂ) - w) := by
      filter_upwards [Complex.isOpen_openRightHalfPlane.mem_nhds hz] with w hw
      simpa [k0] using (hσk_rep k0 w hw).symm
    rw [heq.iteratedDeriv_eq, iteratedDeriv_comp_const_sub, hσk_rep k z hz]
  let f : ℝ → ℂ := Set.indicator (Set.Ici (1 : ℝ))
    (fun t : ℝ ↦ (t ^ (-b) : ℝ) • σk k0 (Real.log t))
  have hf_pull : (fun v : ℝ ↦ mellinLogPullback b f (-v)) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))] σk k0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    have ht1 : Real.exp v ∈ Set.Ici (1 : ℝ) := Real.one_le_exp hv.le
    rw [mellinLogPullback_apply, neg_neg]
    dsimp only [f]
    rw [Set.indicator_of_mem ht1, Real.log_exp, smul_smul,
      Real.rpow_def_of_pos (Real.exp_pos v), Real.log_exp, ← Real.exp_add,
      show -b * -v + v * -b = 0 by ring, Real.exp_zero, one_smul]
  have hf_supp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ici (1 : ℝ) → f t = 0 :=
    ae_of_all _ fun t ht ↦ Set.indicator_of_notMem ht _
  have hf_mem_k : ∀ k : Fin (N + 1),
      MemLp (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • f t) 2 (mellinMeasure b) := fun k ↦ by
    rw [memLp_two_mellinMeasure_iff_mellinLogPullback]
    let g : ℝ → ℂ := fun u ↦
      mellinLogPullback b (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • f t) u
    change MemLp g 2 volume
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    rw [show g = (fun v ↦ g (-v)) ∘ Neg.neg by ext u; simp]
    refine MemLp.comp_measurePreserving ?_ hmp
    have hpull_k : (fun v : ℝ ↦ g (-v)) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        fun v : ℝ ↦ (-1 : ℂ) ^ (k : ℕ) * σk k v := by
      filter_upwards [hf_pull, hσ_eq k, ae_restrict_mem measurableSet_Ioi] with v hv1 hv2 _
      dsimp only [g]
      rw [mellinLogPullback_apply, Real.log_exp, smul_comm, ← mellinLogPullback_apply,
        hv1, neg_neg, Complex.real_smul, Complex.ofReal_pow, ← hv2, ← mul_assoc, ← mul_pow]
      congr 2; push_cast; ring
    have hmem_ind : MemLp (Set.indicator (Set.Ioi (0 : ℝ)) (fun v ↦ g (-v))) 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
        (((hσk_mem k).const_smul ((-1 : ℂ) ^ (k : ℕ))).ae_eq hpull_k.symm)
    refine hmem_ind.ae_eq ?_
    have hne0 : ∀ᵐ v : ℝ, v ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with v hne
    rcases lt_or_gt_of_ne hne with hv | hv
    · have hnot : v ∉ Set.Ioi (0 : ℝ) := not_lt.mpr hv.le
      rw [Set.indicator_of_notMem hnot]
      dsimp only [g]
      rw [mellinLogPullback_apply, neg_neg, Real.log_exp]
      have hlt : Real.exp v < 1 := Real.exp_lt_one_iff.mpr hv
      dsimp only [f]
      rw [Set.indicator_of_notMem (by simp [not_le.mpr hlt]), smul_zero, smul_zero]
    · simp [hv]
  have hf_b : MemLp f 2 (bLineMeasure b (2 * (N : ℝ))) :=
    memLp_bLineMeasure_two_mul_nat_iff.mpr hf_mem_k
  let u : geOneSubspace b (2 * (N : ℝ)) := ⟨hf_b.toLp f, by
    rw [mem_geOneSubspace_iff, ae_bLineMeasure_iff]
    filter_upwards [(ae_bLineMeasure_iff b (2 * (N : ℝ))).mp hf_b.coeFn_toLp, hf_supp]
      with t ht1 ht2 hnot
    rw [ht1, ht2 hnot]⟩
  have hu_eq : ∀ s : ℂ, mellin (u.1 : ℝ → ℂ) s = mellin f s := fun s ↦ by
    refine mellin_congr_ae ?_ s
    exact (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp hf_b.coeFn_toLp
  have hu_rep : ∀ s ∈ leftHalfPlane b, F s = mellin (u.1 : ℝ → ℂ) s := fun s hs ↦ by
    have hz : (b : ℂ) - s ∈ Complex.openRightHalfPlane := by
      simp [Complex.mem_openRightHalfPlane_iff, mem_leftHalfPlane_iff.mp hs]
    have h0 := hσk_rep k0 ((b : ℂ) - s) hz
    simp only [k0, pow_zero, one_mul, iteratedDeriv_zero, sub_sub_cancel] at h0
    have h1 := mellin_eq_halfPlaneLaplace_of_support_Ici_one (b := b) hf_supp ((b : ℂ) - s)
    rw [sub_sub_cancel] at h1
    rw [h0, hu_eq s, h1]
    exact congrFun (Complex.halfPlaneLaplace_congr_ae hf_pull.symm) _
  refine ⟨u, ⟨hu_rep, fun k ↦ ?_⟩, fun v ⟨hv_rep, _⟩ ↦ ?_⟩
  · have hb := hasLeftHardyBoundary_iteratedDeriv_mellin_geOne u k
    refine hb.congr_ae (fun s hs ↦ ?_) (EventuallyEq.of_eq rfl)
    have heq : mellin (u.1 : ℝ → ℂ) =ᶠ[𝓝 s] F := by
      filter_upwards [(isOpen_leftHalfPlane b).mem_nhds hs] with w hw
      exact (hu_rep w hw).symm
    exact heq.iteratedDeriv_eq (k : ℕ)
  · exact geOneSubspace_eq_of_mellin_eqOn fun s hs ↦ (hv_rep s hs).symm.trans (hu_rep s hs)

private lemma ae_eq_indicator_compactSupport {b : ℝ} {N : ℕ} {a : ℝ}
    (u : compactSupportSubspace b (2 * (N : ℝ)) a) :
    (u.1 : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      Set.indicator (Set.Icc a⁻¹ 1) (u.1 : ℝ → ℂ) := by
  have hsupp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      t ∉ Set.Icc a⁻¹ 1 → (u.1 : ℝ → ℂ) t = 0 :=
    (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp ((mem_compactSupportSubspace_iff b _ a).mp u.2)
  filter_upwards [hsupp] with t ht
  by_cases hmem : t ∈ Set.Icc a⁻¹ 1 <;> simp [hmem, ht]

private lemma indicator_Icc_isBigO_nhdsGT_zero {a : ℝ} (ha : 0 < a) (g : ℝ → ℂ) (r : ℝ) :
    Set.indicator (Set.Icc a⁻¹ 1) g =O[𝓝[>] (0 : ℝ)] (· ^ r) := by
  refine Asymptotics.IsBigO.of_bound 0 ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (inv_pos.mpr ha))] with t ht
  simp [not_le.mpr ht]

private lemma indicator_Icc_isBigO_atTop (a : ℝ) (g : ℝ → ℂ) (r : ℝ) :
    Set.indicator (Set.Icc a⁻¹ 1) g =O[atTop] (· ^ r) := by
  refine Asymptotics.IsBigO.of_bound 0 ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  simp [not_le.mpr ht]

private lemma cpow_inv_mul_cpow {a : ℝ} (ha : 0 < a) (s : ℂ) :
    ((a⁻¹ : ℝ) : ℂ) ^ s * (a : ℂ) ^ s = 1 := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr ha).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    ← Complex.exp_add, ← Complex.ofReal_log (inv_pos.mpr ha).le,
    ← Complex.ofReal_log ha.le, Real.log_inv]
  push_cast
  simp

private lemma compactSupport_locallyIntegrableOn {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    (u : compactSupportSubspace b (2 * (N : ℝ)) a) :
    LocallyIntegrableOn (Set.indicator (Set.Icc a⁻¹ 1) (u.1 : ℝ → ℂ)) (Set.Ioi (0 : ℝ)) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hsub : Set.Icc a⁻¹ (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦
    lt_of_lt_of_le (inv_pos.mpr ha0) ht.1
  have hu0 : MemLp (fun t : ℝ ↦ t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t) 2
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    memLp_two_mellinMeasure_iff_rpow_smul.1
      (by simpa using memLp_log_pow_smul_mellinMeasure u.1 ⟨0, Nat.zero_lt_succ N⟩)
  have hu0_Icc : MemLp (fun t : ℝ ↦ t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t) 2
      (volume.restrict (Set.Icc a⁻¹ 1)) :=
    hu0.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hmeas_u : AEStronglyMeasurable (u.1 : ℝ → ℂ) (volume.restrict (Set.Icc a⁻¹ 1)) := by
    refine ((measurable_id.pow_const (1 / 2 - b)).aestronglyMeasurable.smul
      hu0_Icc.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht0 : 0 < t := hsub ht
    change t ^ (1 / 2 - b) • (t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t) = (u.1 : ℝ → ℂ) t
    rw [smul_smul, ← Real.rpow_add ht0, show (1 / 2 - b) + (b - 1 / 2) = 0 by ring,
      Real.rpow_zero, one_smul]
  let C : ℝ := max (a ^ (b - 1 / 2)) 1
  have h1 : MemLp (u.1 : ℝ → ℂ) 2 (volume.restrict (Set.Icc a⁻¹ 1)) := by
    refine (hu0_Icc.const_smul C).mono hmeas_u ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht0 : 0 < t := hsub ht
    rw [Pi.smul_apply, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
      Real.norm_of_nonneg (le_trans zero_le_one (le_max_right _ _)), ← mul_assoc]
    have hone : (1 : ℝ) ≤ C * t ^ (b - 1 / 2) := by
      have hpow : t ^ (1 / 2 - b) * t ^ (b - 1 / 2) = 1 := by
        rw [← Real.rpow_add ht0, show (1 / 2 - b) + (b - 1 / 2) = 0 by ring, Real.rpow_zero]
      have hC : t ^ ((1 / 2 : ℝ) - b) ≤ C := by
        rcases le_total ((1 / 2 : ℝ) - b) 0 with hle | hle
        · calc t ^ ((1 / 2 : ℝ) - b) ≤ (a⁻¹) ^ ((1 / 2 : ℝ) - b) :=
              Real.rpow_le_rpow_of_nonpos (inv_pos.mpr ha0) ht.1 hle
            _ = a ^ (b - 1 / 2) := by
              rw [Real.inv_rpow ha0.le, ← Real.rpow_neg ha0.le]; congr 1; ring
            _ ≤ C := le_max_left _ _
        · exact (Real.rpow_le_one ht0.le ht.2 hle).trans (le_max_right _ _)
      calc (1 : ℝ) = t ^ (1 / 2 - b) * t ^ (b - 1 / 2) := hpow.symm
        _ ≤ C * t ^ (b - 1 / 2) := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht0.le _)
    calc ‖(u.1 : ℝ → ℂ) t‖ = 1 * ‖(u.1 : ℝ → ℂ) t‖ := (one_mul _).symm
      _ ≤ (C * t ^ (b - 1 / 2)) * ‖(u.1 : ℝ → ℂ) t‖ :=
        mul_le_mul_of_nonneg_right hone (norm_nonneg _)
  have hint : IntegrableOn (Set.indicator (Set.Icc a⁻¹ 1) (u.1 : ℝ → ℂ)) (Set.Ioi (0 : ℝ)) := by
    rw [IntegrableOn, ← memLp_one_iff_integrable,
      memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet,
      Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hsub]
    have : IsFiniteMeasure (volume.restrict (Set.Icc a⁻¹ (1 : ℝ))) := ⟨by simp [Real.volume_Icc]⟩
    exact h1.mono_exponent (p := 1) (by norm_num)
  exact hint.locallyIntegrableOn

/-- **Every logarithmic moment of `u : compactSupportSubspace b (2 * N) a` (`1 < a`) is
everywhere Mellin convergent**. -/
theorem mellinConvergent_compactSupport {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    (u : compactSupportSubspace b (2 * (N : ℝ)) a) (k : ℕ) (s : ℂ) :
    MellinConvergent (fun t : ℝ ↦ ((Real.log t) ^ k : ℝ) • (u.1 : ℝ → ℂ) t) s := by
  have hconv := mellinConvergent_log_pow_smul_of_isBigO_rpow
    (compactSupport_locallyIntegrableOn ha u)
    (indicator_Icc_isBigO_atTop a (u.1 : ℝ → ℂ) (-(s.re + 1)))
    (indicator_Icc_isBigO_nhdsGT_zero (zero_lt_one.trans ha) (u.1 : ℝ → ℂ) (-(s.re - 1)))
    k ⟨by linarith, by linarith⟩
  exact (mellinConvergent_congr_ae
    ((ae_eq_indicator_compactSupport u).mono fun t ht ↦ by rw [ht]) s).mpr hconv

/-- **Entire analyticity of the Mellin transform on `compactSupportSubspace`** (`1 < a`). -/
theorem differentiable_mellin_compactSupport {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    (u : compactSupportSubspace b (2 * (N : ℝ)) a) :
    Differentiable ℂ (mellin (u.1 : ℝ → ℂ)) := by
  intro s
  have heq : mellin (u.1 : ℝ → ℂ) = mellin (Set.indicator (Set.Icc a⁻¹ 1) (u.1 : ℝ → ℂ)) :=
    funext fun w ↦ mellin_congr_ae (ae_eq_indicator_compactSupport u) w
  rw [heq]
  exact mellin_differentiableAt_of_isBigO_rpow (compactSupport_locallyIntegrableOn ha u)
    (indicator_Icc_isBigO_atTop a (u.1 : ℝ → ℂ) (-(s.re + 1))) (by linarith)
    (indicator_Icc_isBigO_nhdsGT_zero (zero_lt_one.trans ha) (u.1 : ℝ → ℂ) (-(s.re - 1)))
    (by linarith)

/-- **Iterated Mellin derivative formula on `compactSupportSubspace`** (`1 < a`). -/
theorem iteratedDeriv_mellin_compactSupport {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    (u : compactSupportSubspace b (2 * (N : ℝ)) a) (k : ℕ) (s : ℂ) :
    iteratedDeriv k (mellin (u.1 : ℝ → ℂ)) s =
      mellin (fun t : ℝ ↦ ((Real.log t) ^ k : ℝ) • (u.1 : ℝ → ℂ) t) s := by
  have hae := ae_eq_indicator_compactSupport u
  have heq : mellin (u.1 : ℝ → ℂ) = mellin (Set.indicator (Set.Icc a⁻¹ 1) (u.1 : ℝ → ℂ)) :=
    funext fun w ↦ mellin_congr_ae hae w
  rw [heq, iteratedDeriv_mellin_of_isBigO_rpow (compactSupport_locallyIntegrableOn ha u)
    (indicator_Icc_isBigO_atTop a (u.1 : ℝ → ℂ) (-(s.re + 1)))
    (indicator_Icc_isBigO_nhdsGT_zero (zero_lt_one.trans ha) (u.1 : ℝ → ℂ) (-(s.re - 1)))
    k ⟨by linarith, by linarith⟩]
  exact mellin_congr_ae (hae.symm.mono fun t ht ↦ by rw [ht]) s

/-- **Forward Paley–Wiener theorem for $\mathrm{PW}_b^{2N,2}(\mathbb{C}, a)$**: for `1 < a` and
`u : compactSupportSubspace b (2 * N) a`, `mellin (u.1 : ℝ → ℂ)` lies in `IsInPaleyWiener b N a`. -/
theorem isInPaleyWiener_mellin_compactSupport {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    (u : compactSupportSubspace b (2 * (N : ℝ)) a) :
    IsInPaleyWiener b N a (mellin (u.1 : ℝ → ℂ)) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hdiff := differentiable_mellin_compactSupport ha u
  have hsupp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      t ∉ Set.Icc a⁻¹ 1 → (u.1 : ℝ → ℂ) t = 0 :=
    (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp ((mem_compactSupportSubspace_iff b _ a).mp u.2)
  have hle1 : u.1 ∈ leOneSubspace b (2 * (N : ℝ)) :=
    compactSupportSubspace_le_leOneSubspace b (2 * (N : ℝ)) ha0 u.2
  have hright : IsInRightHardySobolev b N (mellin (u.1 : ℝ → ℂ)) :=
    isInRightHardySobolev_mellin_leOne ⟨u.1, hle1⟩
  have hu_dil_mem : MemLp (fun t : ℝ ↦ (u.1 : ℝ → ℂ) (t / a)) 2
      (bLineMeasure b (2 * (N : ℝ))) := by
    rw [memLp_bLineMeasure_two_mul_nat_iff]
    intro k
    have h1 := memLp_dilate b ha0 (by
      simpa using memLp_log_pow_smul_mellinMeasure u.1 ⟨0, Nat.zero_lt_succ N⟩)
    let L : ℝ → ℂ := fun t ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u.1 : ℝ → ℂ) (t / a)
    have hmeas : AEStronglyMeasurable L (mellinMeasure b) :=
      (Real.measurable_log.pow_const (k : ℕ)).aestronglyMeasurable.smul
        h1.aestronglyMeasurable
    have hsupp_dil : ∀ᵐ t ∂mellinMeasure b,
        t ∉ Set.Icc (1 : ℝ) a → (u.1 : ℝ → ℂ) (t / a) = 0 := by
      refine ae_mellinMeasure_iff.2 ((quasiMeasurePreserving_div_Ioi ha0).ae hsupp |>.mono ?_)
      intro t ht hnot
      refine ht fun hmem ↦ hnot ⟨?_, (div_le_one ha0).mp hmem.2⟩
      have hmul := mul_le_mul_of_nonneg_right hmem.1 ha0.le
      rwa [inv_mul_cancel₀ ha0.ne', div_mul_cancel₀ _ ha0.ne'] at hmul
    refine (h1.const_smul ((Real.log a) ^ (k : ℕ))).mono hmeas ?_
    filter_upwards [hsupp_dil] with t hts
    by_cases ht : t ∈ Set.Icc (1 : ℝ) a
    · simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_pow]
      rw [abs_of_nonneg (Real.log_nonneg ht.1), abs_of_nonneg (Real.log_nonneg ha.le)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.log_nonneg ht.1) (Real.log_le_log (by linarith [ht.1]) ht.2) _)
        (norm_nonneg _)
    · simp [hts ht]
  let v : geOneSubspace b (2 * (N : ℝ)) := ⟨hu_dil_mem.toLp (fun t : ℝ ↦ (u.1 : ℝ → ℂ) (t / a)), by
    rw [mem_geOneSubspace_iff, ae_bLineMeasure_iff]
    have hsupp_dil := (quasiMeasurePreserving_div_Ioi ha0).ae hsupp
    filter_upwards [(ae_bLineMeasure_iff b (2 * (N : ℝ))).mp hu_dil_mem.coeFn_toLp, hsupp_dil]
      with t ht1 ht2 hnot
    rw [ht1]
    refine ht2 fun hmem ↦ hnot ?_
    have hmul := mul_le_mul_of_nonneg_right hmem.1 ha0.le
    rwa [inv_mul_cancel₀ ha0.ne', div_mul_cancel₀ _ ha0.ne'] at hmul⟩
  have hv_mellin : ∀ s : ℂ, mellin (v.1 : ℝ → ℂ) s = ((a : ℂ) ^ s) * mellin (u.1 : ℝ → ℂ) s :=
    fun s ↦ by
      have hae := (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp hu_dil_mem.coeFn_toLp
      rw [mellin_congr_ae hae s, mellin_comp_div (u.1 : ℝ → ℂ) ha0 s]
  have hleft : IsInLeftHardySobolev b N (fun s : ℂ ↦ ((a : ℂ) ^ s) * mellin (u.1 : ℝ → ℂ) s) := by
    rw [isInLeftHardySobolev_iff]
    intro k
    obtain ⟨g, hg⟩ := (isInLeftHardySobolev_iff b N _).mp (isInLeftHardySobolev_mellin_geOne v) k
    refine ⟨g, hg.congr_ae (fun s _ ↦ ?_) (EventuallyEq.of_eq rfl)⟩
    rw [show mellin (v.1 : ℝ → ℂ) = fun s : ℂ ↦ ((a : ℂ) ^ s) * mellin (u.1 : ℝ → ℂ) s from
      funext hv_mellin]
  exact (isInPaleyWiener_iff b N a _).mpr ⟨hdiff, hright, hleft⟩

/-- **Converse Paley–Wiener theorem for $\mathrm{PW}_b^{2N,2}(\mathbb{C}, a)$**: for `1 < a`, every
`ϕ` satisfying `IsInPaleyWiener b N a ϕ` equals `mellin u` everywhere on `ℂ` for a unique
`u : compactSupportSubspace b (2 * N) a`, and for all `0 ≤ k ≤ N` its vertical derivatives along
`Re s = b` agree a.e. with `mellinPlancherelₗᵢ ℂ b ((log t)^k • u)`. -/
theorem paleyWiener_converse_compactSupport {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a) {ϕ : ℂ → ℂ}
    (hϕ : IsInPaleyWiener b N a ϕ) :
    ∃! u : compactSupportSubspace b (2 * (N : ℝ)) a,
      (∀ s : ℂ, ϕ s = mellin (u.1 : ℝ → ℂ) s) ∧
        ∀ k : Fin (N + 1),
          (fun y : ℝ ↦ iteratedDeriv (k : ℕ) ϕ ((b : ℂ) + (y : ℂ) * Complex.I)) =ᵐ[volume]
            (mellinPlancherelₗᵢ ℂ b ((memLp_log_pow_smul_mellinMeasure u.1 k).toLp
              (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u.1 : ℝ → ℂ) t)) : ℝ → ℂ) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  obtain ⟨hϕ_diff, hϕ_right, hϕ_left⟩ := (isInPaleyWiener_iff b N a ϕ).mp hϕ
  obtain ⟨uR, ⟨huR_rep, _⟩, _⟩ := paleyWiener_rightHardySobolev_converse hϕ_right
  obtain ⟨uL, ⟨huL_rep, _⟩, _⟩ := paleyWiener_leftHardySobolev_converse hϕ_left
  have huR_supp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      t ∉ Set.Ioc (0 : ℝ) 1 → (uR.1 : ℝ → ℂ) t = 0 :=
    (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp ((mem_leOneSubspace_iff b _).mp uR.2)
  have huL_supp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      t ∉ Set.Ici (1 : ℝ) → (uL.1 : ℝ → ℂ) t = 0 :=
    (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp ((mem_geOneSubspace_iff b _).mp uL.2)
  have huR0 : MemLp (uR.1 : ℝ → ℂ) 2 (mellinMeasure b) := by
    simpa using memLp_log_pow_smul_mellinMeasure uR.1 ⟨0, Nat.zero_lt_succ N⟩
  have huL0 : MemLp (uL.1 : ℝ → ℂ) 2 (mellinMeasure b) := by
    simpa using memLp_log_pow_smul_mellinMeasure uL.1 ⟨0, Nat.zero_lt_succ N⟩
  have hcomp_R : ∀ k : Fin (N + 1),
      (fun y : ℝ ↦ iteratedDeriv (k : ℕ) ϕ ((b : ℂ) + (y : ℂ) * Complex.I)) =ᵐ[volume]
        (mellinPlancherelₗᵢ ℂ b ((memLp_log_pow_smul_mellinMeasure uR.1 k).toLp
          (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (uR.1 : ℝ → ℂ) t)) : ℝ → ℂ) := fun k ↦ by
    have hcont : Continuous (iteratedDeriv (k : ℕ) ϕ) :=
      (hϕ_diff.contDiff (n := ⊤)).continuous_iteratedDeriv (k : ℕ) (by simp)
    have hb := hasRightHardyBoundary_iteratedDeriv_mellin_leOne uR k
    have heq : Set.EqOn (iteratedDeriv (k : ℕ) (mellin (uR.1 : ℝ → ℂ)))
        (iteratedDeriv (k : ℕ) ϕ) (rightHalfPlane b) := fun s hs ↦ by
      have hev : mellin (uR.1 : ℝ → ℂ) =ᶠ[𝓝 s] ϕ := by
        filter_upwards [(isOpen_rightHalfPlane b).mem_nhds hs] with w hw
        exact (huR_rep w hw).symm
      exact hev.iteratedDeriv_eq (k : ℕ)
    exact ((hb.congr_ae heq (EventuallyEq.of_eq rfl)).boundary_ae_eq_of_continuous hcont).symm
  have hcomp_L : (fun y : ℝ ↦ ((a : ℂ) ^ ((b : ℂ) + (y : ℂ) * Complex.I)) *
        ϕ ((b : ℂ) + (y : ℂ) * Complex.I)) =ᵐ[volume]
      (mellinPlancherelₗᵢ ℂ b (huL0.toLp (uL.1 : ℝ → ℂ)) : ℝ → ℂ) := by
    have hpow_cont : Continuous (fun s : ℂ ↦ (a : ℂ) ^ s) :=
      Continuous.cpow continuous_const continuous_id (fun _ ↦ Or.inl (by exact_mod_cast ha0))
    have hcont : Continuous (fun s : ℂ ↦ (a : ℂ) ^ s * ϕ s) :=
      hpow_cont.mul hϕ_diff.continuous
    let k0 : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
    have hb := hasLeftHardyBoundary_iteratedDeriv_mellin_geOne uL k0
    have heq : Set.EqOn (iteratedDeriv 0 (mellin (uL.1 : ℝ → ℂ)))
        (fun s : ℂ ↦ (a : ℂ) ^ s * ϕ s) (leftHalfPlane b) := fun s hs ↦ by
      simp only [iteratedDeriv_zero]
      exact (huL_rep s hs).symm
    have htoLp : ((memLp_log_pow_smul_mellinMeasure uL.1 k0).toLp
        (fun t : ℝ ↦ ((Real.log t) ^ (k0 : ℕ) : ℝ) • (uL.1 : ℝ → ℂ) t)) =
        huL0.toLp (uL.1 : ℝ → ℂ) := by
      rw [MemLp.toLp_eq_toLp_iff]
      exact ae_of_all _ fun t ↦ by simp [k0]
    rw [← htoLp]
    exact ((hb.congr_ae heq (EventuallyEq.of_eq rfl)).boundary_ae_eq_of_continuous hcont).symm
  let w : ℝ → ℂ := fun t : ℝ ↦ (uL.1 : ℝ → ℂ) (a * t)
  have hw_mem0 : MemLp w 2 (mellinMeasure b) := by
    have h1 := memLp_dilate b (inv_pos.mpr ha0) huL0
    refine h1.ae_eq (ae_of_all _ fun t ↦ ?_)
    simp [w, div_inv_eq_mul, mul_comm]
  have hw_pl : mellinPlancherelₗᵢ ℂ b (hw_mem0.toLp w) =
      mellinPlancherelₗᵢ ℂ b (huR0.toLp (uR.1 : ℝ → ℂ)) := by
    refine Lp.ext (ae_mellinVerticalMeasure_iff.2 ?_)
    have h1 := coeFn_mellinPlancherel_dilate b (inv_pos.mpr ha0) (huL0.toLp (uL.1 : ℝ → ℂ))
    have hdil : dilateMellinL2 b (inv_pos.mpr ha0) (huL0.toLp (uL.1 : ℝ → ℂ)) =
        hw_mem0.toLp w := by
      refine Lp.ext ?_
      have hcoeL : (fun t : ℝ ↦ (huL0.toLp (uL.1 : ℝ → ℂ) : ℝ → ℂ) (a * t)) =ᵐ[mellinMeasure b]
          w := ae_mellinMeasure_iff.2
        ((quasiMeasurePreserving_mul_Ioi ha0).ae_eq_comp (ae_mellinMeasure_iff.1 huL0.coeFn_toLp))
      filter_upwards [coeFn_dilateMellinL2 b (inv_pos.mpr ha0) (huL0.toLp (uL.1 : ℝ → ℂ)),
        hcoeL, hw_mem0.coeFn_toLp] with t ht1 ht2 ht3
      rw [ht1, show t / a⁻¹ = a * t by rw [div_inv_eq_mul, mul_comm], ht2, ht3]
    rw [hdil] at h1
    have hk0 := hcomp_R ⟨0, Nat.zero_lt_succ N⟩
    have hR0 : ((memLp_log_pow_smul_mellinMeasure uR.1 ⟨0, Nat.zero_lt_succ N⟩).toLp
        (fun t : ℝ ↦ ((Real.log t) ^ 0 : ℝ) • (uR.1 : ℝ → ℂ) t)) =
        huR0.toLp (uR.1 : ℝ → ℂ) := by
      rw [MemLp.toLp_eq_toLp_iff]; exact ae_of_all _ fun t ↦ by simp
    rw [hR0] at hk0
    filter_upwards [h1, hcomp_L, hk0] with y hy1 hy2 hy3
    rw [hy1, ← hy2, ← mul_assoc, cpow_inv_mul_cpow ha0, one_mul, ← hy3]
    simp only [iteratedDeriv_zero]
  have huR_eq_w : (uR.1 : ℝ → ℂ) =ᵐ[mellinMeasure b] w := by
    have hinj := (mellinPlancherelₗᵢ ℂ b).injective hw_pl
    have hcoe := Lp.ext_iff.mp hinj
    filter_upwards [huR0.coeFn_toLp, hw_mem0.coeFn_toLp, hcoe] with t h1 h2 h3
    exact h1.symm.trans (h3.symm.trans h2)
  have huR_supp_Icc : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      t ∉ Set.Icc a⁻¹ 1 → (uR.1 : ℝ → ℂ) t = 0 := by
    have hwa := (quasiMeasurePreserving_mul_Ioi ha0).ae huL_supp
    filter_upwards [huR_supp, ae_mellinMeasure_iff.1 huR_eq_w, hwa] with t hR hEq hL hnot
    by_cases hle1 : t ≤ 1
    · have hlt : t < a⁻¹ := lt_of_not_ge fun hge ↦ hnot ⟨hge, hle1⟩
      have hmul : a * t < 1 := by rwa [← lt_div_iff₀' ha0, one_div]
      exact hEq.trans (hL fun hmem ↦ not_le.mpr hmul hmem)
    · exact hR fun hmem ↦ hle1 hmem.2
  let u : compactSupportSubspace b (2 * (N : ℝ)) a := ⟨uR.1, by
    rw [mem_compactSupportSubspace_iff, ae_bLineMeasure_iff]
    exact huR_supp_Icc⟩
  have hu_eq : ∀ s : ℂ, ϕ s = mellin (u.1 : ℝ → ℂ) s := fun s ↦ by
    have hdif_m := differentiable_mellin_compactSupport ha u
    have hpre : IsPreconnected (Set.univ : Set ℂ) := convex_univ.isPreconnected
    have hEq_on : Set.EqOn ϕ (mellin (u.1 : ℝ → ℂ)) Set.univ := by
      have ha1 := hϕ_diff.differentiableOn.analyticOnNhd isOpen_univ
      have ha2 := hdif_m.differentiableOn.analyticOnNhd isOpen_univ
      refine ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hpre (Set.mem_univ ((b : ℂ) + 1)) ?_
      filter_upwards [(isOpen_rightHalfPlane b).mem_nhds
        (by simp [mem_rightHalfPlane_iff] : (b : ℂ) + 1 ∈ rightHalfPlane b)] with z hz
      exact huR_rep z hz
    exact hEq_on (Set.mem_univ s)
  refine ⟨u, ⟨hu_eq, hcomp_R⟩, fun v ⟨hv_eq, _⟩ ↦ ?_⟩
  have hle1_v : v.1 ∈ leOneSubspace b (2 * (N : ℝ)) :=
    compactSupportSubspace_le_leOneSubspace b (2 * (N : ℝ)) ha0 v.2
  have heq_R : (⟨v.1, hle1_v⟩ : leOneSubspace b (2 * (N : ℝ))) = uR :=
    leOneSubspace_eq_of_mellin_eqOn fun s hs ↦ (hv_eq s).symm.trans (huR_rep s hs)
  have hval : v.1 = uR.1 := congrArg Subtype.val heq_R
  exact Subtype.ext hval

end PaleyWienerTheorems

end MeasureTheory.HardySobolev
