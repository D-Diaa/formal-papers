/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import PaperLib.Analysis.Fourier.ClassicalKernels.PoissonHeat
public import PaperLib.Analysis.HarmonicAnalysis.HeatExtensionSchwartz
public import PaperLib.Analysis.UpperHalfSpaceCarleson.CriticalKato

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted Heat Semigroups and Fourier Inversion on Exponentially Weighted Spaces

This module develops dimension-free Fourier-inversion representations for the Euclidean heat
extension, Besov-`Ḃ^{-1, ∞}_∞` bounds from frequency-space `L¹` heat decay, and exponentially
weighted `L¹(ℝ^d; ℂ)` heat-semigroup trajectories under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.Fourier.IsHermitianFreqOn`: almost-everywhere Hermitian symmetry
  `g (-ξ) = star (g ξ)` on `EuclideanSpace ℝ (Fin d)`.
* `PaperLib.Analysis.Fourier.weightedHeatFun`, `PaperLib.Analysis.Fourier.weightedHeatLp`:
  exponentially weighted heat evolution `ξ ↦ exp((T_w - t) ω(ξ) - 4 π² t ‖ξ‖²) g(ξ)` and its
  `Lp ℂ 1` equivalence class.

## Main results

* `PaperLib.Analysis.Fourier.fourierInv_im_eq_zero_of_isHermitianFreqOn`,
  `PaperLib.Analysis.Fourier.ofReal_re_fourierInv_eq_of_isHermitianFreqOn`: real-valuedness of
  the inverse Fourier transform of Hermitian-symmetric functions on `ℝ^d`.
* `PaperLib.Analysis.Fourier.integral_euclidHeatKernel_mul_fourierInv`,
  `PaperLib.Analysis.Fourier.heatExtension_eq_fourierInv_of_isHermitianFreqOn`,
  `PaperLib.Analysis.Fourier.heatExtension_schwartz_eq_heatExt`,
  `PaperLib.Analysis.Fourier.heatExtension_schwartz_eq_fourierInv`,
  `PaperLib.Analysis.Fourier.heatExtension_postcomp_re_fourierInv_schwartz`: Fourier-inversion
  formulas for `MeasureTheory.heatExtension` on arbitrary dimensions `d : ℕ`.
* `PaperLib.Analysis.Fourier.homBesovNegOneInftySeminorm_le_of_fourier_heat_bound`,
  `PaperLib.Analysis.Fourier.homBesovNegOneInftySeminorm_schwartz_le_of_fourier_heat_bound`,
  `PaperLib.Analysis.Fourier.vecHomBesovNegOneInftySeminorm_le_of_components`,
  `PaperLib.Analysis.Fourier.vecHomBesovNegOneInftySeminorm_le_const_mul_of_components`:
  general homogeneous Besov `Ḃ^{-1, ∞}_∞` upper bounds from Fourier `L¹` heat estimates.
* `PaperLib.Analysis.Fourier.integrable_weightedHeatFun`,
  `PaperLib.Analysis.Fourier.continuous_weightedHeatLp`,
  `PaperLib.Analysis.Fourier.isHermitianFreqOn_weightedHeatLp`,
  `PaperLib.Analysis.Fourier.fourierInv_unweight_weightedHeatLp_re`: integrability, `L¹` time
  continuity, Hermitian invariance, and physical-space heat-extension recovery.
* `PaperLib.Analysis.Fourier.integrableOn_rpow_half_Ioo`,
  `PaperLib.Analysis.Fourier.integral_rpow_half_Ioo`,
  `PaperLib.Analysis.Fourier.integrableOn_rpow_half_mul_exp`: Duhamel `(t - s)^{-1/2}`
  integrability and exact integral evaluation.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014,
  DOI: `10.1007/978-1-4939-1194-3`.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
  Princeton University Press, 1972, DOI: `10.1515/9781400883899`.
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983,
  DOI: `10.1007/978-3-0346-0416-1`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal FourierTransform NNReal Pointwise Real RealInnerProductSpace SchwartzMap

namespace PaperLib.Analysis.Fourier

/-! ### 1. Hermitian frequency symmetry on `ℝ^d` -/

section HermitianFreqOn

variable {d : ℕ}

/-- Almost-everywhere Hermitian symmetry `g (-ξ) = star (g ξ)` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def IsHermitianFreqOn (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), g (-ξ) = star (g ξ)

/-- Unfolding formula for `IsHermitianFreqOn`. -/
theorem isHermitianFreqOn_def (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    IsHermitianFreqOn d g =
      (∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), g (-ξ) = star (g ξ)) := rfl

/-- Characterization of `IsHermitianFreqOn`. -/
theorem isHermitianFreqOn_iff (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    IsHermitianFreqOn d g ↔
      ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), g (-ξ) = star (g ξ) := Iff.rfl

/-- The zero function is Hermitian-symmetric. -/
@[simp]
theorem isHermitianFreqOn_zero (d : ℕ) :
    IsHermitianFreqOn d (0 : EuclideanSpace ℝ (Fin d) → ℂ) :=
  ae_of_all _ fun _ ↦ by simp

/-- Hermitian symmetry is invariant under almost-everywhere equality. -/
theorem IsHermitianFreqOn.congr_ae {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsHermitianFreqOn d f) (hfg : f =ᵐ[volume] g) : IsHermitianFreqOn d g := by
  have hneg : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ f (-ξ)) =ᵐ[volume] fun ξ ↦ g (-ξ) :=
    (Measure.measurePreserving_neg
      (volume : Measure (EuclideanSpace ℝ (Fin d)))).quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [hf, hfg, hneg] with ξ hfξ h1 h2
  rw [← h2, hfξ, h1]

/-- Sum of Hermitian-symmetric functions is Hermitian-symmetric. -/
theorem IsHermitianFreqOn.add {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsHermitianFreqOn d f) (hg : IsHermitianFreqOn d g) :
    IsHermitianFreqOn d (f + g) := by
  filter_upwards [hf, hg] with ξ h1 h2; simp [h1, h2]

/-- Difference of Hermitian-symmetric functions is Hermitian-symmetric. -/
theorem IsHermitianFreqOn.sub {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsHermitianFreqOn d f) (hg : IsHermitianFreqOn d g) :
    IsHermitianFreqOn d (f - g) := by
  filter_upwards [hf, hg] with ξ h1 h2; simp [h1, h2]

/-- Negation of a Hermitian-symmetric function is Hermitian-symmetric. -/
theorem IsHermitianFreqOn.neg {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsHermitianFreqOn d f) : IsHermitianFreqOn d (-f) := by
  filter_upwards [hf] with ξ h1; simp [h1]

/-- Pointwise product of Hermitian-symmetric functions is Hermitian-symmetric. -/
theorem IsHermitianFreqOn.mul {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsHermitianFreqOn d f) (hg : IsHermitianFreqOn d g) :
    IsHermitianFreqOn d (fun ξ ↦ f ξ * g ξ) := by
  filter_upwards [hf, hg] with ξ h1 h2; simp [h1, h2]

/-- Real scalar multiplication preserves Hermitian symmetry. -/
theorem IsHermitianFreqOn.smul_real (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsHermitianFreqOn d f) : IsHermitianFreqOn d (fun ξ ↦ (c : ℂ) * f ξ) := by
  filter_upwards [hf] with ξ h1; simp [h1]

/-- Multiplication by an almost-everywhere even real function preserves Hermitian symmetry. -/
theorem IsHermitianFreqOn.mul_real {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), w (-ξ) = w ξ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : IsHermitianFreqOn d f) :
    IsHermitianFreqOn d (fun ξ ↦ (w ξ : ℂ) * f ξ) := by
  filter_upwards [hw, hf] with ξ hwξ hfξ
  rw [hwξ, hfξ, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_comm]

/-- The inverse Fourier transform of a Hermitian-symmetric function has zero imaginary part. -/
theorem fourierInv_im_eq_zero_of_isHermitianFreqOn {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : IsHermitianFreqOn d g) (x : EuclideanSpace ℝ (Fin d)) : (𝓕⁻ g x).im = 0 := by
  have hconj : star (𝓕⁻ g x) = 𝓕⁻ g x := by
    rw [Real.fourierInv_eq, Complex.star_def, ← integral_conj]
    calc ∫ ξ : EuclideanSpace ℝ (Fin d), starRingEnd ℂ (𝐞 (⟪ξ, x⟫) • g ξ)
      _ = ∫ ξ : EuclideanSpace ℝ (Fin d), 𝐞 (⟪-ξ, x⟫) • g (-ξ) := by
          refine integral_congr_ae (hg.mono fun ξ hξ ↦ ?_)
          dsimp only
          rw [Circle.smul_def, smul_eq_mul, Circle.smul_def, smul_eq_mul, map_mul,
            ← Complex.star_def, ← hξ, inner_neg_left, AddChar.map_neg_eq_inv,
            Circle.coe_inv_eq_conj, Complex.star_def]
      _ = ∫ ξ : EuclideanSpace ℝ (Fin d), 𝐞 (⟪ξ, x⟫) • g ξ :=
          integral_neg_eq_self (fun ξ ↦ 𝐞 (⟪ξ, x⟫) • g ξ) volume
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- For a Hermitian-symmetric function `g` on `ℝ^d`, `((𝓕⁻ g x).re : ℂ) = 𝓕⁻ g x`. -/
theorem ofReal_re_fourierInv_eq_of_isHermitianFreqOn {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : IsHermitianFreqOn d g) (x : EuclideanSpace ℝ (Fin d)) :
    ((𝓕⁻ g x).re : ℂ) = 𝓕⁻ g x :=
  Complex.ext rfl (by simp [fourierInv_im_eq_zero_of_isHermitianFreqOn hg x])

end HermitianFreqOn

/-! ### 2. Dimension-free Fourier-inversion representation of `heatExtension` -/

section HeatExtensionFourier

variable {d : ℕ}

/-- Spatial convolution of the Euclidean heat kernel `euclidHeatKernel d t` (`t > 0`) with `𝓕⁻ f`
for any `f ∈ L¹(ℝ^d; ℂ)` equals `𝓕⁻ (ξ ↦ exp(-4 π² t ‖ξ‖²) f(ξ))`. -/
theorem integral_euclidHeatKernel_mul_fourierInv {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f volume) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d),
        (PaperLib.FourierKernels.euclidHeatKernel d t (x - y) : ℂ) * 𝓕⁻ f y =
      𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) * f ξ) x := by
  have hK : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      PaperLib.FourierKernels.euclidHeatKernel d t (x - y)) volume :=
    (PaperLib.FourierKernels.integrable_euclidHeatKernel ht).comp_sub_left x
  have hprod_int : Integrable (Function.uncurry fun y ξ : EuclideanSpace ℝ (Fin d) ↦
      (PaperLib.FourierKernels.euclidHeatKernel d t (x - y) : ℂ) * (𝐞 (⟪ξ, y⟫) • f ξ))
      (volume.prod volume) := by
    refine (hK.norm.mul_prod hf.norm).mono' ?_ (.of_forall fun p ↦ ?_)
    · have h1 : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (PaperLib.FourierKernels.euclidHeatKernel d t (x - p.1) : ℂ)) (volume.prod volume) :=
        (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
          hK.aestronglyMeasurable).comp_fst
      have h2 : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            𝐞 (⟪p.2, p.1⟫) • f p.2) (volume.prod volume) := by
        have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (𝐞 (⟪p.2, p.1⟫) : ℂ)) :=
          continuous_subtype_val.comp (Real.continuous_fourierChar.comp
            (continuous_snd.inner continuous_fst))
        exact (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd).congr
          (.of_forall fun _ ↦ (Circle.smul_def _ _).symm)
      exact h1.mul h2
    · dsimp only [Function.uncurry]
      rw [norm_mul, Complex.norm_real, Circle.norm_smul]
  simp_rw [Real.fourierInv_eq, ← integral_const_mul]
  rw [integral_integral_swap hprod_int]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  have hchg := integral_sub_left_eq_self (fun z : EuclideanSpace ℝ (Fin d) ↦
    (PaperLib.FourierKernels.euclidHeatKernel d t z : ℂ) * (𝐞 (⟪ξ, x - z⟫) • f ξ)) volume x
  simp only [sub_sub_cancel] at hchg
  rw [hchg]
  have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦
        (PaperLib.FourierKernels.euclidHeatKernel d t z : ℂ) * (𝐞 (⟪ξ, x - z⟫) • f ξ)) =
      fun z ↦ (𝐞 (⟪ξ, x⟫) • f ξ) *
        (𝐞 (-⟪z, ξ⟫) • (PaperLib.FourierKernels.euclidHeatKernel d t z : ℂ)) := by
    ext z
    rw [inner_sub_right, real_inner_comm z ξ, sub_eq_add_neg, AddChar.map_add_eq_mul,
      Circle.smul_def, Circle.smul_def, Circle.smul_def, Circle.coe_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hrew, integral_const_mul,
    ← Real.fourier_eq (fun z : EuclideanSpace ℝ (Fin d) ↦
      (PaperLib.FourierKernels.euclidHeatKernel d t z : ℂ)) ξ,
    PaperLib.FourierKernels.fourier_euclidHeatKernel ht ξ, Circle.smul_def, Circle.smul_def,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Exact Fourier-inversion identity for `heatExtension` of `y ↦ (𝓕⁻ f y).re` whenever
`f ∈ L¹(ℝ^d; ℂ)` is Hermitian-symmetric and `t > 0`. -/
theorem heatExtension_eq_fourierInv_of_isHermitianFreqOn {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f volume) (hf_herm : IsHermitianFreqOn d f)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    heatExtension (fun y ↦ (𝓕⁻ f y).re) x t =
      (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) * f ξ) x).re := by
  have hC : ((heatExtension (fun y ↦ (𝓕⁻ f y).re) x t : ℝ) : ℂ) =
      𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) * f ξ) x := by
    rw [heatExtension_def, ← integral_complex_ofReal]
    have hrew : (fun y : EuclideanSpace ℝ (Fin d) ↦
          ((TauCeti.heatKernel t (x - y) * (𝓕⁻ f y).re : ℝ) : ℂ)) =
        fun y ↦ (PaperLib.FourierKernels.euclidHeatKernel d t (x - y) : ℂ) * 𝓕⁻ f y := by
      ext y
      rw [Complex.ofReal_mul, PaperLib.FourierKernels.euclidHeatKernel_eq_tauCeti_heatKernel,
        ofReal_re_fourierInv_eq_of_isHermitianFreqOn hf_herm y]
    rw [hrew]
    exact integral_euclidHeatKernel_mul_fourierInv hf ht x
  exact (congrArg Complex.re hC).trans rfl

/-- Identification of `MeasureTheory.heatExtension` and `PaperLib.HarmonicAnalysis.heatExt` for
real Schwartz functions `a : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)` at positive times `t > 0`. -/
theorem heatExtension_schwartz_eq_heatExt (a : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    heatExtension (fun y ↦ a y) x t = PaperLib.HarmonicAnalysis.heatExt a t x := by
  rw [heatExtension_def, PaperLib.HarmonicAnalysis.heatExt_of_pos a ht]
  have hker : ∀ z : EuclideanSpace ℝ (Fin d),
      TauCeti.heatKernel t z = PaperLib.HarmonicAnalysis.heatKernel d t z := fun z ↦ by
    rw [← PaperLib.FourierKernels.euclidHeatKernel_eq_tauCeti_heatKernel d t z,
      PaperLib.FourierKernels.euclidHeatKernel_def, PaperLib.HarmonicAnalysis.heatKernel_of_pos ht]
  have hchg := integral_sub_left_eq_self (fun z : EuclideanSpace ℝ (Fin d) ↦
    PaperLib.HarmonicAnalysis.heatKernel d t z * a (x - z)) volume x
  simp only [sub_sub_cancel] at hchg
  simp_rw [smul_eq_mul, hker]
  rw [← hchg]

/-- Fourier-inversion representation of `heatExtension` for arbitrary real Schwartz functions
`a : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)` at any time `t > 0`. -/
theorem heatExtension_schwartz_eq_fourierInv (a : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    heatExtension (fun y ↦ a y) x t =
      (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) *
          𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (a y : ℂ)) ξ) x).re := by
  have hcoe := PaperLib.HarmonicAnalysis.coe_heatExt_eq_fourierInv a ht.le x
  have hre := congrArg Complex.re hcoe
  rw [Complex.ofReal_re, ← heatExtension_schwartz_eq_heatExt a x ht] at hre
  refine hre.trans (congrArg (fun g : EuclideanSpace ℝ (Fin d) → ℂ ↦
    (𝓕⁻ g x).re) (funext fun ξ ↦ ?_))
  rw [Complex.ofReal_exp, Complex.ofReal_neg, smul_eq_mul]

/-- Fourier-inversion representation of `heatExtension` for the real inverse Fourier transform
`(𝓕⁻ f).postcompCLM Complex.reCLM` of a Hermitian complex Schwartz function `f`. -/
theorem heatExtension_postcomp_re_fourierInv_schwartz {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hf_herm : IsHermitianFreqOn d f) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    heatExtension (fun y ↦ ((𝓕⁻ f).postcompCLM Complex.reCLM) y) x t =
      (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) * f ξ) x).re := by
  have hrew : (fun y : EuclideanSpace ℝ (Fin d) ↦ ((𝓕⁻ f).postcompCLM Complex.reCLM) y) =
      fun y ↦ (𝓕⁻ (f : EuclideanSpace ℝ (Fin d) → ℂ) y).re := by
    ext y
    rw [SchwartzMap.postcompCLM_apply, Complex.reCLM_apply, SchwartzMap.fourierInv_coe]
  rw [hrew]
  exact heatExtension_eq_fourierInv_of_isHermitianFreqOn f.integrable hf_herm x ht

end HeatExtensionFourier

/-! ### 3. General homogeneous Besov `Ḃ^{-1, ∞}_∞` bounds via Fourier heat decay -/

section BesovFourier

variable {d m : ℕ}

/-- Pointwise bound `‖𝓕⁻ g x‖ ≤ ∫ ξ, ‖g ξ‖` in arbitrary dimension `d`. -/
private theorem norm_fourierInv_le_on (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖𝓕⁻ g x‖ ≤ ∫ ξ : EuclideanSpace ℝ (Fin d), ‖g ξ‖ := by
  rw [Real.fourierInv_eq]
  exact (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (.of_forall fun _ ↦ Circle.norm_smul _ _))

/-- If `f ∈ L¹(ℝ^d; ℂ)` is Hermitian-symmetric and obeys `√t ∫ ‖exp(-4π² t ‖ξ‖²) f(ξ)‖ ≤ C`
for all `t > 0`, then `homBesovNegOneInftySeminorm (fun y ↦ (𝓕⁻ f y).re) ≤ ENNReal.ofReal C`. -/
theorem homBesovNegOneInftySeminorm_le_of_fourier_heat_bound {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f volume) (hf_herm : IsHermitianFreqOn d f) {C : ℝ}
    (hbound : ∀ {t : ℝ}, 0 < t →
      Real.sqrt t * ∫ ξ : EuclideanSpace ℝ (Fin d),
        ‖(Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) * f ξ‖ ≤ C) :
    homBesovNegOneInftySeminorm (fun y ↦ (𝓕⁻ f y).re) ≤ ENNReal.ofReal C := by
  rw [homBesovNegOneInftySeminorm_le_iff]
  intro x t ht
  refine ENNReal.ofReal_le_ofReal ?_
  rw [heatExtension_eq_fourierInv_of_isHermitianFreqOn hf hf_herm x ht]
  calc Real.sqrt t * |(𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) * f ξ) x).re|
    _ ≤ Real.sqrt t * ‖𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) * f ξ) x‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Real.sqrt_nonneg t)
    _ ≤ Real.sqrt t * ∫ ξ : EuclideanSpace ℝ (Fin d),
          ‖(Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) * f ξ‖ :=
        mul_le_mul_of_nonneg_left (norm_fourierInv_le_on _ x) (Real.sqrt_nonneg t)
    _ ≤ C := hbound ht

/-- Besov `Ḃ^{-1, ∞}_∞` upper bound for an arbitrary real Schwartz function
`a : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)` from an `L¹` Fourier heat-decay bound. -/
theorem homBesovNegOneInftySeminorm_schwartz_le_of_fourier_heat_bound
    (a : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {C : ℝ}
    (hbound : ∀ {t : ℝ}, 0 < t →
      Real.sqrt t * ∫ ξ : EuclideanSpace ℝ (Fin d),
        ‖(Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) *
          𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (a y : ℂ)) ξ‖ ≤ C) :
    homBesovNegOneInftySeminorm (fun y ↦ a y) ≤ ENNReal.ofReal C := by
  rw [homBesovNegOneInftySeminorm_le_iff]
  intro x t ht
  refine ENNReal.ofReal_le_ofReal ?_
  rw [heatExtension_schwartz_eq_fourierInv a x ht]
  calc Real.sqrt t * |(𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) *
            𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (a y : ℂ)) ξ) x).re|
    _ ≤ Real.sqrt t * ‖𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) *
            𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (a y : ℂ)) ξ) x‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Real.sqrt_nonneg t)
    _ ≤ Real.sqrt t * ∫ ξ : EuclideanSpace ℝ (Fin d),
          ‖(Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) *
            𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (a y : ℂ)) ξ‖ :=
        mul_le_mul_of_nonneg_left (norm_fourierInv_le_on _ x) (Real.sqrt_nonneg t)
    _ ≤ C := hbound ht

/-- Componentwise sum bound for `vecHomBesovNegOneInftySeminorm` in arbitrary dimension `d` and
number of components `m`. -/
theorem vecHomBesovNegOneInftySeminorm_le_of_components
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {C : Fin m → ℝ}
    (hC : ∀ j : Fin m, 0 ≤ C j)
    (ha : ∀ j : Fin m, homBesovNegOneInftySeminorm (fun y ↦ a y j) ≤ ENNReal.ofReal (C j)) :
    vecHomBesovNegOneInftySeminorm a ≤ ENNReal.ofReal (∑ j : Fin m, C j) := by
  rw [vecHomBesovNegOneInftySeminorm_def]
  calc ∑ j : Fin m, homBesovNegOneInftySeminorm (fun y ↦ a y j)
    _ ≤ ∑ j : Fin m, ENNReal.ofReal (C j) := Finset.sum_le_sum fun j _ ↦ ha j
    _ = ENNReal.ofReal (∑ j : Fin m, C j) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hC j).symm

/-- Uniform componentwise bound `vecHomBesovNegOneInftySeminorm a ≤ ENNReal.ofReal ((m : ℝ) * C₀)`
when each coordinate of `a` has `homBesovNegOneInftySeminorm ≤ ENNReal.ofReal C₀`. -/
theorem vecHomBesovNegOneInftySeminorm_le_const_mul_of_components
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (ha : ∀ j : Fin m, homBesovNegOneInftySeminorm (fun y ↦ a y j) ≤ ENNReal.ofReal C₀) :
    vecHomBesovNegOneInftySeminorm a ≤ ENNReal.ofReal ((m : ℝ) * C₀) := by
  refine (vecHomBesovNegOneInftySeminorm_le_of_components (C := fun _ ↦ C₀) (fun _ ↦ hC₀)
    ha).trans_eq ?_
  simp [Finset.sum_const, nsmul_eq_mul]

end BesovFourier

/-! ### 4. Exponentially weighted heat semigroups on `L¹(ℝ^d; ℂ)` -/

section WeightedHeatSemigroup

variable {d : ℕ}

/-- Exponentially weighted frequency heat evolution at time `t` with nonnegative frequency weight
`ω : EuclideanSpace ℝ (Fin d) → ℝ` and initial weight scale `T_w : ℝ`:
`ξ ↦ exp((T_w - t) * ω ξ - 4 π² t ‖ξ‖²) * g ξ`. -/
@[expose] def weightedHeatFun (ω : EuclideanSpace ℝ (Fin d) → ℝ) (T_w t : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (Real.exp ((T_w - t) * ω ξ - 4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℂ) * g ξ

/-- Definitional formula for `weightedHeatFun`. -/
theorem weightedHeatFun_def (ω : EuclideanSpace ℝ (Fin d) → ℝ) (T_w t : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    weightedHeatFun ω T_w t g ξ =
      (Real.exp ((T_w - t) * ω ξ - 4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℂ) * g ξ := rfl

/-- Zero frequency data evolves to zero under `weightedHeatFun`. -/
@[simp]
theorem weightedHeatFun_zero (ω : EuclideanSpace ℝ (Fin d) → ℝ) (T_w t : ℝ) :
    weightedHeatFun ω T_w t (0 : EuclideanSpace ℝ (Fin d) → ℂ) = 0 := by
  ext ξ; simp [weightedHeatFun]

/-- Linearity of `weightedHeatFun` with respect to addition of frequency data. -/
@[simp]
theorem weightedHeatFun_add (ω : EuclideanSpace ℝ (Fin d) → ℝ) (T_w t : ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    weightedHeatFun ω T_w t (f + g) ξ =
      weightedHeatFun ω T_w t f ξ + weightedHeatFun ω T_w t g ξ := by
  simp [weightedHeatFun, mul_add]

/-- Pointwise domination of `weightedHeatFun` at any `t ≥ 0` for nonnegative weight `ω`. -/
theorem norm_weightedHeatFun_le {ω : EuclideanSpace ℝ (Fin d) → ℝ} (T_w : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (g : EuclideanSpace ℝ (Fin d) → ℂ) {ξ : EuclideanSpace ℝ (Fin d)}
    (hω : 0 ≤ ω ξ) :
    ‖weightedHeatFun ω T_w t g ξ‖ ≤ Real.exp (T_w * ω ξ) * ‖g ξ‖ := by
  rw [weightedHeatFun_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have h1 : 0 ≤ t * ω ξ := mul_nonneg ht hω
  have h2 : 0 ≤ 4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 := by positivity
  linarith

/-- Integrability of `weightedHeatFun ω T_w t g` for `t ≥ 0` when `exp(T_w * ω) * ‖g‖ ∈ L¹`. -/
theorem integrable_weightedHeatFun {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    (hω_nn : ∀ ξ, 0 ≤ ω ξ) (hω_meas : Measurable ω) {T_w t : ℝ} (ht : 0 ≤ t)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (T_w * ω ξ) * ‖g ξ‖) volume) :
    Integrable (weightedHeatFun ω T_w t g) volume := by
  refine hg_int.mono' ?_ (.of_forall fun ξ ↦ norm_weightedHeatFun_le T_w ht g (hω_nn ξ))
  have hmeas : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (Real.exp ((T_w - t) * ω ξ - 4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
      (((measurable_const.mul hω_meas).sub
        (measurable_const.mul (continuous_norm.measurable.pow_const 2)))))
  exact hmeas.aestronglyMeasurable.mul hg_meas

/-- The `Lp ℂ 1` element representing `weightedHeatFun ω T_w t.1 g` for `t ∈ [0, T]`. -/
def weightedHeatLp {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    (hω_nn : ∀ ξ, 0 ≤ ω ξ) (hω_meas : Measurable ω) (T_w T : ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (T_w * ω ξ) * ‖g ξ‖) volume) (t : Set.Icc (0 : ℝ) T) :
    Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_one_iff_integrable.mpr
    (integrable_weightedHeatFun hω_nn hω_meas t.2.1 hg_meas hg_int)).toLp _

/-- Almost-everywhere equality between `weightedHeatLp` and `weightedHeatFun`. -/
theorem coeFn_weightedHeatLp {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    (hω_nn : ∀ ξ, 0 ≤ ω ξ) (hω_meas : Measurable ω) (T_w T : ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (T_w * ω ξ) * ‖g ξ‖) volume) (t : Set.Icc (0 : ℝ) T) :
    (weightedHeatLp hω_nn hω_meas T_w T hg_meas hg_int t :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      weightedHeatFun ω T_w t.1 g :=
  MemLp.coeFn_toLp _

/-- Time continuity of `t ↦ weightedHeatLp ... t` from `[0, T]` into `Lp ℂ 1`. -/
@[fun_prop]
theorem continuous_weightedHeatLp {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    (hω_nn : ∀ ξ, 0 ≤ ω ξ) (hω_meas : Measurable ω) (T_w T : ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (T_w * ω ξ) * ‖g ξ‖) volume) :
    Continuous (fun t : Set.Icc (0 : ℝ) T ↦
      weightedHeatLp hω_nn hω_meas T_w T hg_meas hg_int t) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hdom : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      2 * (Real.exp (T_w * ω ξ) * ‖g ξ‖)) volume :=
    hg_int.const_mul 2
  have hmeas (t : Set.Icc (0 : ℝ) T) : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖weightedHeatFun ω T_w t.1 g ξ - weightedHeatFun ω T_w t₀.1 g ξ‖) volume :=
    ((integrable_weightedHeatFun hω_nn hω_meas t.2.1 hg_meas hg_int).sub
      (integrable_weightedHeatFun hω_nn hω_meas t₀.2.1 hg_meas hg_int)).norm.aestronglyMeasurable
  have hbound (t : Set.Icc (0 : ℝ) T) (ξ : EuclideanSpace ℝ (Fin d)) :
      ‖‖weightedHeatFun ω T_w t.1 g ξ - weightedHeatFun ω T_w t₀.1 g ξ‖‖ ≤
        2 * (Real.exp (T_w * ω ξ) * ‖g ξ‖) := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    linarith [norm_weightedHeatFun_le T_w t.2.1 g (hω_nn ξ),
      norm_weightedHeatFun_le T_w t₀.2.1 g (hω_nn ξ),
      norm_sub_le (weightedHeatFun ω T_w t.1 g ξ) (weightedHeatFun ω T_w t₀.1 g ξ)]
  have hpt (ξ : EuclideanSpace ℝ (Fin d)) :
      Tendsto (fun t : Set.Icc (0 : ℝ) T ↦
        ‖weightedHeatFun ω T_w t.1 g ξ - weightedHeatFun ω T_w t₀.1 g ξ‖) (𝓝 t₀) (𝓝 0) := by
    have hc_arg : Continuous (fun t : Set.Icc (0 : ℝ) T ↦
        (T_w - t.1) * ω ξ - 4 * Real.pi ^ 2 * t.1 * ‖ξ‖ ^ 2) :=
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).sub
        ((continuous_const.mul continuous_subtype_val).mul continuous_const)
    have hc : Continuous (fun t : Set.Icc (0 : ℝ) T ↦
        ‖weightedHeatFun ω T_w t.1 g ξ - weightedHeatFun ω T_w t₀.1 g ξ‖) := by
      simp_rw [weightedHeatFun_def]
      exact (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp hc_arg)).mul
        continuous_const).sub continuous_const).norm
    simpa using hc.continuousAt (x := t₀) |>.tendsto
  have htend := tendsto_integral_filter_of_dominated_convergence
    (F := fun t ξ ↦ ‖weightedHeatFun ω T_w t.1 g ξ - weightedHeatFun ω T_w t₀.1 g ξ‖)
    (f := fun _ ↦ (0 : ℝ)) (l := 𝓝 t₀) (μ := volume)
    (bound := fun ξ ↦ 2 * (Real.exp (T_w * ω ξ) * ‖g ξ‖))
    (Eventually.of_forall hmeas) (Eventually.of_forall fun t ↦ Eventually.of_forall (hbound t))
    hdom (Eventually.of_forall hpt)
  simp only [integral_zero] at htend
  refine htend.congr fun t ↦ ?_
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub
    (weightedHeatLp hω_nn hω_meas T_w T hg_meas hg_int t)
    (weightedHeatLp hω_nn hω_meas T_w T hg_meas hg_int t₀),
    coeFn_weightedHeatLp hω_nn hω_meas T_w T hg_meas hg_int t,
    coeFn_weightedHeatLp hω_nn hω_meas T_w T hg_meas hg_int t₀] with ξ hs h1 h2
  rw [hs, Pi.sub_apply, h1, h2]

/-- Preservation of `IsHermitianFreqOn` by `weightedHeatLp` whenever `ω` is a.e. even. -/
theorem isHermitianFreqOn_weightedHeatLp {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    (hω_nn : ∀ ξ, 0 ≤ ω ξ) (hω_meas : Measurable ω)
    (hω_even : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ω (-ξ) = ω ξ)
    (T_w T : ℝ) {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (T_w * ω ξ) * ‖g ξ‖) volume)
    (hg_herm : IsHermitianFreqOn d g) (t : Set.Icc (0 : ℝ) T) :
    IsHermitianFreqOn d
      (weightedHeatLp hω_nn hω_meas T_w T hg_meas hg_int t :
        EuclideanSpace ℝ (Fin d) → ℂ) := by
  refine IsHermitianFreqOn.congr_ae ?_
    (coeFn_weightedHeatLp hω_nn hω_meas T_w T hg_meas hg_int t).symm
  have hw : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      Real.exp ((T_w - t.1) * ω (-ξ) - 4 * Real.pi ^ 2 * t.1 * ‖-ξ‖ ^ 2) =
        Real.exp ((T_w - t.1) * ω ξ - 4 * Real.pi ^ 2 * t.1 * ‖ξ‖ ^ 2) :=
    hω_even.mono fun ξ hξ ↦ by rw [hξ, norm_neg]
  exact hg_herm.mul_real hw

/-- Exponentially weighted `L¹` integrability implies unweighted `L¹` integrability when
`0 ≤ T_w` and `0 ≤ ω ξ`. -/
theorem integrable_of_integrable_exp_mul {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    (hω_nn : ∀ ξ, 0 ≤ ω ξ) {T_w : ℝ} (hT_w : 0 ≤ T_w)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (T_w * ω ξ) * ‖g ξ‖) volume) :
    Integrable g volume := by
  refine hg_int.mono' hg_meas (.of_forall fun ξ ↦ ?_)
  have hexp : 1 ≤ Real.exp (T_w * ω ξ) :=
    Real.one_le_exp (mul_nonneg hT_w (hω_nn ξ))
  exact le_mul_of_one_le_left (norm_nonneg _) hexp

/-- Unweighting `weightedHeatLp` via `exp(-((T_w - t) * ω ξ))` recovers `heatExtension` of
`y ↦ (𝓕⁻ g y).re` at every positive time `t > 0`. -/
theorem fourierInv_unweight_weightedHeatLp_re {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    (hω_nn : ∀ ξ, 0 ≤ ω ξ) (hω_meas : Measurable ω) {T_w : ℝ} (hT_w : 0 ≤ T_w) (T : ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (T_w * ω ξ) * ‖g ξ‖) volume)
    (hg_herm : IsHermitianFreqOn d g) (t : Set.Icc (0 : ℝ) T) (ht : 0 < t.1)
    (x : EuclideanSpace ℝ (Fin d)) :
    (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (Real.exp (-((T_w - t.1) * ω ξ)) : ℂ) *
          weightedHeatLp hω_nn hω_meas T_w T hg_meas hg_int t ξ) x).re =
      heatExtension (fun y ↦ (𝓕⁻ g y).re) x t.1 := by
  have hg_L1 : Integrable g volume :=
    integrable_of_integrable_exp_mul hω_nn hT_w hg_meas hg_int
  rw [heatExtension_eq_fourierInv_of_isHermitianFreqOn hg_L1 hg_herm x ht]
  congr 1
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_weightedHeatLp hω_nn hω_meas T_w T hg_meas hg_int t] with ξ hξ
  rw [hξ, weightedHeatFun_def]
  congr 1
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

end WeightedHeatSemigroup

/-! ### 5. Duhamel `(t - s)^{-1/2}` integrability helpers -/

section DuhamelIntegrals

/-- Integrability and exact evaluation `∫_{0}^t (t - s)^{-1/2} ds = 2 √t` for `t ≥ 0`. -/
theorem integrableOn_rpow_half_Ioo {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) t) volume ∧
      ∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-1 / 2 : ℝ) = 2 * Real.sqrt t := by
  have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) t) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1.mono_set Ioo_subset_Ioc_self
  have hpre : (fun s : ℝ ↦ t - s) ⁻¹' Ioo (0 : ℝ) t = Ioo (0 : ℝ) t := by
    ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  have hmap : MeasurePreserving (fun s : ℝ ↦ t - s) (volume.restrict (Ioo (0 : ℝ) t))
      (volume.restrict (Ioo (0 : ℝ) t)) := by
    have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage_emb
      (Homeomorph.subLeft t).measurableEmbedding (Ioo (0 : ℝ) t)
    rwa [hpre] at h
  refine ⟨(hmap.integrable_comp_emb (Homeomorph.subLeft t).measurableEmbedding).mpr hint_u, ?_⟩
  rw [hmap.integral_comp (Homeomorph.subLeft t).measurableEmbedding (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    integral_rpow (Or.inl (by norm_num)), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
  ring

/-- Exact value `∫ s in Ioo 0 t, (t - s) ^ (-1 / 2) = 2 * Real.sqrt t` for `t ≥ 0`. -/
theorem integral_rpow_half_Ioo {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-1 / 2 : ℝ) = 2 * Real.sqrt t :=
  (integrableOn_rpow_half_Ioo ht).2

/-- Integrability of `s ↦ (t - s)^{-1/2} exp(-c s)` on `(0, t)` for `t ≥ 0` and `c ≥ 0`. -/
theorem integrableOn_rpow_half_mul_exp {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) * Real.exp (-(c * s)))
      (Ioo (0 : ℝ) t) volume := by
  have ⟨hr, _⟩ := integrableOn_rpow_half_Ioo ht
  refine hr.mono' ((((continuous_const.sub continuous_id).measurable.pow_const _).mul
    (Real.continuous_exp.measurable.comp ((measurable_const.mul measurable_id).neg))
    ).aestronglyMeasurable) ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hs.1.le)))

end DuhamelIntegrals

end PaperLib.Analysis.Fourier
