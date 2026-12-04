module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.OseenTensor

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Fourier–Wiener Oseen Bridge and Anisotropic Weighted Oseen Slice Operator

This module develops the Fourier-side Wiener-algebra bridge for the three-dimensional Oseen–Duhamel
kernel on `EuclideanSpace ℝ (Fin 3)`, equipped with a time-shrinking analytic weight
`exp((2 - t) β |ξ_0|)` in the first frequency coordinate:

1. **Hermitian symmetry and Fourier-side Oseen bridge**: for `g ∈ L¹(ℝ³, ℂ)` satisfying
   `g (-ξ) = star (g ξ)` a.e., `𝓕⁻ g` is real-valued, `IsHermitianFreq` is closed in `L¹(ℝ³, ℂ)`,
   and spatial convolution with `oseenTensorKernel j k l τ` acts on `(𝓕⁻ f).re * (𝓕⁻ g).re` as
   Fourier multiplication by `oseenTensorSymbol j k l τ` on `f ⋆ g`.
2. **Weighted anisotropic Oseen slice operator**: every entry `(j, k, l)` of `weightedOseenSlice`
   satisfies the universal `(t - s)^{-1/2}` bound, every entry with `l = 0` or `(j ≠ 0 ∧ k = 0)`
   enjoys the strengthened `√(2π / β) (t - s)^{-3/4}` bound from the time-shrinking weight
   `exp(-(t - s) β |ξ_0|)`, and every entry with `l = 1` satisfies a singularity-free `2π |ξ_1|`
   moment bound.

Time integration on `WienerPath` and the asymmetric Picard contraction are completed in
`WienerContraction`.

## Main declarations

* `MeasureTheory.IsHermitianFreq`, `MeasureTheory.fourierInv_im_eq_zero_of_isHermitianFreq`,
  `MeasureTheory.integral_oseenTensorKernel_mul_fourierInv_prod`.
* `MeasureTheory.norm_oseenTensorSymbol_le_inv_sqrt`,
  `MeasureTheory.norm_oseenTensorSymbol_mul_exp_le`,
  `MeasureTheory.norm_oseenTensorSymbol_le_two_pi_coord`.
* `MeasureTheory.evalUnweightedFourierInvCLM`, `MeasureTheory.weightedOseenSlice`,
  `MeasureTheory.norm_weightedOseenSlice_le`, `MeasureTheory.norm_weightedOseenSlice_gain_le`,
  `MeasureTheory.norm_weightedOseenSlice_moment_le`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped Convolution ENNReal FourierTransform NNReal Pointwise Real RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Hermitian frequency symmetry and Fourier-side Oseen bridge -/

section HermitianAndBridges

/-- A frequency-space function `g : ℝ³ → ℂ` is **Hermitian-symmetric** if `g (-ξ) = star (g ξ)`
almost everywhere (equivalently, its inverse Fourier transform is real-valued). -/
def IsHermitianFreq (g : EuclideanSpace ℝ (Fin 3) → ℂ) : Prop :=
  ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), g (-ξ) = star (g ξ)

theorem isHermitianFreq_def (g : EuclideanSpace ℝ (Fin 3) → ℂ) :
    IsHermitianFreq g =
      (∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), g (-ξ) = star (g ξ)) := rfl

@[simp, grind =] theorem isHermitianFreq_iff {g : EuclideanSpace ℝ (Fin 3) → ℂ} :
    IsHermitianFreq g ↔
      ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), g (-ξ) = star (g ξ) := Iff.rfl

theorem isHermitianFreq_zero : IsHermitianFreq (0 : EuclideanSpace ℝ (Fin 3) → ℂ) :=
  ae_of_all _ fun _ ↦ by simp

theorem IsHermitianFreq.congr_ae {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : IsHermitianFreq f) (hfg : f =ᵐ[volume] g) : IsHermitianFreq g := by
  have hneg : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ f (-ξ)) =ᵐ[volume] fun ξ ↦ g (-ξ) :=
    (Measure.measurePreserving_neg
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))).quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [hf, hfg, hneg] with ξ h1 h2 h3
  rw [← h3, h1, h2]

theorem IsHermitianFreq.add {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : IsHermitianFreq f) (hg : IsHermitianFreq g) : IsHermitianFreq (f + g) := by
  filter_upwards [hf, hg] with ξ h1 h2; simp [h1, h2]

theorem IsHermitianFreq.sub {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : IsHermitianFreq f) (hg : IsHermitianFreq g) : IsHermitianFreq (f - g) := by
  filter_upwards [hf, hg] with ξ h1 h2; simp [h1, h2]

theorem IsHermitianFreq.neg {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : IsHermitianFreq f) : IsHermitianFreq (-f) := by
  filter_upwards [hf] with ξ h1; simp [h1]

theorem IsHermitianFreq.mul {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : IsHermitianFreq f) (hg : IsHermitianFreq g) :
    IsHermitianFreq (fun ξ ↦ f ξ * g ξ) := by
  filter_upwards [hf, hg] with ξ h1 h2; simp [h1, h2]

/-- The 3D Oseen tensor Fourier symbol is Hermitian-symmetric everywhere. -/
theorem isHermitianFreq_oseenTensorSymbol (j k l : Fin 3) (τ : ℝ) :
    IsHermitianFreq (oseenTensorSymbol j k l τ) :=
  ae_of_all _ fun ξ ↦ by
    simp only [oseenTensorSymbol_def, leraySymbol_apply, PiLp.neg_apply, norm_neg, neg_mul,
      mul_neg, neg_neg, Complex.ofReal_neg, star_mul', Complex.star_def, map_sub,
      Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    have hite : starRingEnd ℂ (if j = k then (1 : ℂ) else 0) = if j = k then 1 else 0 := by
      split_ifs <;> simp
    rw [hite]

/-- The Hermitian-symmetric subspace is closed in `Lp ℂ 1`. -/
theorem isHermitianFreq_of_tendsto_lp
    {f : ℕ → Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    {g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hf : ∀ n, IsHermitianFreq (f n)) (htend : Tendsto f atTop (𝓝 g)) :
    IsHermitianFreq g := by
  have hg : Integrable g volume := L1.integrable_coeFn g
  have hint_diff : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ‖g (-ξ) - star (g ξ)‖) volume :=
    ((hg.comp_neg).sub (Complex.conjCLE.toContinuousLinearMap.integrable_comp hg)).norm
  have hzero : ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖g (-ξ) - star (g ξ)‖ = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ norm_nonneg _)
    refine ge_of_tendsto (x := atTop) (f := fun n ↦ 2 * ‖f n - g‖) ?_ (.of_forall fun n ↦ ?_)
    · have ht := (htend.sub (tendsto_const_nhds (x := g))).norm.const_mul 2
      simpa using ht
    · have hfn : Integrable (f n) volume := L1.integrable_coeFn (f n)
      have h1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ‖g (-ξ) - f n (-ξ)‖) volume :=
        (hg.sub hfn).comp_neg.norm
      have h2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ‖star (f n ξ) - star (g ξ)‖)
          volume :=
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hfn.sub hg)).norm.congr
          (.of_forall fun ξ ↦ by simp)
      have htri : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
          ‖g (-ξ) - star (g ξ)‖ ≤ ‖g (-ξ) - f n (-ξ)‖ + ‖star (f n ξ) - star (g ξ)‖ :=
        (hf n).mono fun ξ hξ ↦ by
          calc ‖g (-ξ) - star (g ξ)‖ = ‖(g (-ξ) - f n (-ξ)) + (star (f n ξ) - star (g ξ))‖ := by
                rw [hξ]; ring_nf
            _ ≤ ‖g (-ξ) - f n (-ξ)‖ + ‖star (f n ξ) - star (g ξ)‖ := norm_add_le _ _
      calc ∫ ξ, ‖g (-ξ) - star (g ξ)‖
        _ ≤ ∫ ξ, (‖g (-ξ) - f n (-ξ)‖ + ‖star (f n ξ) - star (g ξ)‖) :=
            integral_mono_ae hint_diff (h1.add h2) htri
        _ = (∫ ξ, ‖g (-ξ) - f n (-ξ)‖) + ∫ ξ, ‖star (f n ξ) - star (g ξ)‖ := integral_add h1 h2
        _ = (∫ ξ, ‖f n ξ - g ξ‖) + ∫ ξ, ‖f n ξ - g ξ‖ := by
            congr 1
            · rw [integral_neg_eq_self (fun ξ ↦ ‖g ξ - f n ξ‖) volume]
              exact integral_congr_ae (.of_forall fun ξ ↦ norm_sub_rev _ _)
            · exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [← star_sub, norm_star])
        _ = 2 * ‖f n - g‖ := by
            have hnorm : ∫ ξ, ‖f n ξ - g ξ‖ = ‖f n - g‖ := by
              rw [L1.norm_eq_integral_norm (f n - g)]
              exact integral_congr_ae ((Lp.coeFn_sub (f n) g).mono fun ξ hξ ↦ by
                simp only [hξ, Pi.sub_apply])
            linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _) hint_diff).mp
    hzero
  exact hae.mono fun ξ hξ ↦ sub_eq_zero.mp (norm_eq_zero.mp hξ)

/-- The inverse Fourier transform of an integrable Hermitian-symmetric function has zero imaginary
part everywhere. -/
theorem fourierInv_im_eq_zero_of_isHermitianFreq {g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hg : IsHermitianFreq g) (x : EuclideanSpace ℝ (Fin 3)) : (𝓕⁻ g x).im = 0 := by
  have hconj : star (𝓕⁻ g x) = 𝓕⁻ g x := by
    rw [Real.fourierInv_eq, Complex.star_def, ← integral_conj]
    calc ∫ ξ : EuclideanSpace ℝ (Fin 3), starRingEnd ℂ (𝐞 (⟪ξ, x⟫) • g ξ)
      _ = ∫ ξ : EuclideanSpace ℝ (Fin 3), 𝐞 (⟪-ξ, x⟫) • g (-ξ) := by
          refine integral_congr_ae (hg.mono fun ξ hξ ↦ ?_)
          dsimp only
          rw [Circle.smul_def, smul_eq_mul, Circle.smul_def, smul_eq_mul, map_mul,
            ← Complex.star_def, ← hξ, inner_neg_left, AddChar.map_neg_eq_inv,
            Circle.coe_inv_eq_conj, Complex.star_def]
      _ = ∫ ξ : EuclideanSpace ℝ (Fin 3), 𝐞 (⟪ξ, x⟫) • g ξ :=
          integral_neg_eq_self (fun ξ ↦ 𝐞 (⟪ξ, x⟫) • g ξ) volume
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- For a Hermitian-symmetric function `g`, `((𝓕⁻ g x).re : ℂ) = 𝓕⁻ g x`. -/
theorem ofReal_re_fourierInv_eq {g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hg : IsHermitianFreq g) (x : EuclideanSpace ℝ (Fin 3)) :
    ((𝓕⁻ g x).re : ℂ) = 𝓕⁻ g x :=
  Complex.ext rfl (by simp [fourierInv_im_eq_zero_of_isHermitianFreq hg x])

/-- Pointwise bound `‖𝓕⁻ g x‖ ≤ ∫ ξ, ‖g ξ‖`. -/
theorem norm_fourierInv_le (g : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖𝓕⁻ g x‖ ≤ ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖g ξ‖ := by
  rw [Real.fourierInv_eq]
  exact (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (.of_forall fun ξ ↦ Circle.norm_smul _ _))

/-- **Fourier-side formula for spatial Oseen kernel convolution**: for `τ > 0` and integrable
Hermitian-symmetric `f, g : ℝ³ → ℂ`,
`∫ y, K_{jkl}(x - y, τ) (Re 𝓕⁻ f y) (Re 𝓕⁻ g y) = Re 𝓕⁻ (oseenTensorSymbol j k l τ * (f ⋆ g)) x`. -/
theorem integral_oseenTensorKernel_mul_fourierInv_prod (j k l : Fin 3) {τ : ℝ} (hτ : 0 < τ)
    {f g : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : Integrable f volume) (hg : Integrable g volume)
    (hf_herm : IsHermitianFreq f) (hg_herm : IsHermitianFreq g) (x : EuclideanSpace ℝ (Fin 3)) :
    ∫ y : EuclideanSpace ℝ (Fin 3),
        oseenTensorKernel j k l τ (x - y) * ((𝓕⁻ f y).re * (𝓕⁻ g y).re) =
      (𝓕⁻ (fun ξ ↦ oseenTensorSymbol j k l τ ξ *
        (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) ξ) x).re := by
  set h : EuclideanSpace ℝ (Fin 3) → ℂ := f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g
  have hh_int : Integrable h volume := hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg
  have hconv_eq (y : EuclideanSpace ℝ (Fin 3)) :
      (((𝓕⁻ f y).re * (𝓕⁻ g y).re : ℝ) : ℂ) = 𝓕⁻ h y := by
    rw [Complex.ofReal_mul, ofReal_re_fourierInv_eq hf_herm y, ofReal_re_fourierInv_eq hg_herm y,
      ← Real.fourierInv_mul_convolution_eq hf hg y]
  have hprod_int : Integrable (Function.uncurry fun y ξ : EuclideanSpace ℝ (Fin 3) ↦
      (oseenTensorKernel j k l τ (x - y) : ℂ) * (𝐞 (⟪ξ, y⟫) • h ξ))
      (volume.prod volume) := by
    have hK : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
        oseenTensorKernel j k l τ (x - y)) volume :=
      (integrable_oseenTensorKernel j k l hτ).comp_sub_left x
    refine (hK.norm.mul_prod hh_int.norm).mono' ?_ (.of_forall fun p ↦ ?_)
    · have h1 : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            (oseenTensorKernel j k l τ (x - p.1) : ℂ)) (volume.prod volume) :=
        (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hK.aestronglyMeasurable).comp_fst
      have h2 : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            𝐞 (⟪p.2, p.1⟫) • h p.2) (volume.prod volume) := by
        have hc : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            (𝐞 (⟪p.2, p.1⟫) : ℂ)) :=
          continuous_subtype_val.comp (Real.continuous_fourierChar.comp
            (continuous_snd.inner continuous_fst))
        exact (hc.aestronglyMeasurable.mul hh_int.aestronglyMeasurable.comp_snd).congr
          (.of_forall fun _ ↦ (Circle.smul_def _ _).symm)
      exact h1.mul h2
    · dsimp only [Function.uncurry]
      rw [norm_mul, Complex.norm_real, Circle.norm_smul]
  have hC : ((∫ y : EuclideanSpace ℝ (Fin 3),
        oseenTensorKernel j k l τ (x - y) * ((𝓕⁻ f y).re * (𝓕⁻ g y).re) : ℝ) : ℂ) =
      𝓕⁻ (fun ξ ↦ oseenTensorSymbol j k l τ ξ * h ξ) x := by
    rw [← integral_complex_ofReal]
    have hF_eq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
        ((oseenTensorKernel j k l τ (x - y) * ((𝓕⁻ f y).re * (𝓕⁻ g y).re) : ℝ) : ℂ)) =
        fun y ↦ (oseenTensorKernel j k l τ (x - y) : ℂ) * 𝓕⁻ h y := by
      ext y; rw [Complex.ofReal_mul, hconv_eq y]
    rw [hF_eq]
    simp_rw [Real.fourierInv_eq, ← integral_const_mul]
    rw [integral_integral_swap hprod_int]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    have hchg := integral_sub_left_eq_self
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ (oseenTensorKernel j k l τ z : ℂ) *
        (𝐞 (⟪ξ, x - z⟫) • h ξ)) volume x
    simp only [sub_sub_cancel] at hchg
    rw [hchg]
    have hrew : (fun z : EuclideanSpace ℝ (Fin 3) ↦
        (oseenTensorKernel j k l τ z : ℂ) * (𝐞 (⟪ξ, x - z⟫) • h ξ)) =
        fun z ↦ (𝐞 (⟪ξ, x⟫) • h ξ) * (𝐞 (-⟪z, ξ⟫) • (oseenTensorKernel j k l τ z : ℂ)) := by
      ext z
      rw [inner_sub_right, real_inner_comm z ξ, sub_eq_add_neg,
        AddChar.map_add_eq_mul, Circle.smul_def, Circle.smul_def, Circle.smul_def, Circle.coe_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hrew, integral_const_mul, ← Real.fourier_eq (fun z ↦ (oseenTensorKernel j k l τ z : ℂ)) ξ,
      fourier_oseenTensorKernel j k l hτ ξ, Circle.smul_def, Circle.smul_def,
      smul_eq_mul, smul_eq_mul]
    ring
  exact (congrArg Complex.re hC).trans rfl

end HermitianAndBridges

/-! ### 2. Pointwise weighted Oseen symbol bounds and weighted Oseen slice -/

section WeightedSlice

/-- Universal `τ^{-1/2}` bound on the 3D Oseen tensor Fourier symbol:
`‖oseenTensorSymbol j k l τ ξ‖ ≤ τ ^ (-1 / 2 : ℝ)` for every `τ > 0`. -/
theorem norm_oseenTensorSymbol_le_inv_sqrt (j k l : Fin 3) {τ : ℝ} (hτ : 0 < τ)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖oseenTensorSymbol j k l τ ξ‖ ≤ τ ^ (-1 / 2 : ℝ) := by
  refine (norm_oseenTensorSymbol_le j k l τ ξ).trans ?_
  set u : ℝ := 2 * Real.pi * Real.sqrt τ * ‖ξ‖
  have hu_le : u * Real.exp (-(u ^ 2)) ≤ 1 := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    have h1 : u ^ 2 + 1 ≤ Real.exp (u ^ 2) := Real.add_one_le_exp (u ^ 2)
    nlinarith [sq_nonneg (u - 1 / 2)]
  have hrpow : τ ^ (-1 / 2 : ℝ) = (Real.sqrt τ)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hτ.le, Real.sqrt_eq_rpow]
  rw [hrpow]
  calc 2 * Real.pi * ‖ξ‖ * Real.exp (-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2))
    _ = (Real.sqrt τ)⁻¹ * (u * Real.exp (-(u ^ 2))) := by
        have hsq : u ^ 2 = 4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2 := by
          simp only [u]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hτ.le]; ring
        rw [hsq]; simp only [u]; field_simp [(Real.sqrt_pos.mpr hτ).ne']
    _ ≤ (Real.sqrt τ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hu_le (by positivity)
    _ = (Real.sqrt τ)⁻¹ := mul_one _

/-- Anisotropic `|ξ_0|`-factor bound on `oseenTensorSymbol j k l τ ξ` whenever
`l = 0 ∨ (j ≠ 0 ∧ k = 0)`. -/
theorem norm_oseenTensorSymbol_le_coord0 {j k l : Fin 3} (hjk : l = 0 ∨ (j ≠ 0 ∧ k = 0))
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖oseenTensorSymbol j k l τ ξ‖ ≤
      2 * Real.pi * |ξ 0| * Real.exp (-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2)) := by
  rw [oseenTensorSymbol_def, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have h2pi : ‖(2 * Real.pi * Complex.I * (ξ l : ℂ))‖ = 2 * Real.pi * |ξ l| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  rw [h2pi]
  rcases hjk with rfl | ⟨hj0, rfl⟩
  · calc (2 * Real.pi * |ξ 0|) * ‖leraySymbol j k ξ‖ *
            Real.exp (-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2))
      _ ≤ (2 * Real.pi * |ξ 0|) * 1 * Real.exp (-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2)) := by
          gcongr; exact norm_leraySymbol_le j k ξ
      _ = 2 * Real.pi * |ξ 0| * Real.exp (-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2)) := by ring
  · by_cases hξ : ξ = 0
    · subst hξ; simp
    have hnorm_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
    have hler : ‖leraySymbol j 0 ξ‖ = |ξ j| * |ξ 0| / ‖ξ‖ ^ 2 := by
      rw [leraySymbol_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj0, zero_sub, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hnorm_pos]
    rw [hler]
    have hlj : |ξ l| * |ξ j| / ‖ξ‖ ^ 2 ≤ 1 := by
      rw [div_le_one hnorm_pos]
      have hl : |ξ l| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ l
      have hj : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
      have := mul_le_mul hl hj (abs_nonneg _) (norm_nonneg ξ)
      rwa [← sq] at this
    calc 2 * Real.pi * |ξ l| * (|ξ j| * |ξ 0| / ‖ξ‖ ^ 2) *
            Real.exp (-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2))
      _ = (|ξ l| * |ξ j| / ‖ξ‖ ^ 2) *
            (2 * Real.pi * |ξ 0| * Real.exp (-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2))) := by ring
      _ ≤ 1 * (2 * Real.pi * |ξ 0| * Real.exp (-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2))) :=
          mul_le_mul_of_nonneg_right hlj (by positivity)
      _ = 2 * Real.pi * |ξ 0| * Real.exp (-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2)) := one_mul _

/-- **Anisotropic `β^{-1/2}` gain bound**: whenever `l = 0 ∨ (j ≠ 0 ∧ k = 0)`,
`‖oseenTensorSymbol j k l τ ξ‖ * exp(-(τ β |ξ_0|)) ≤ √(2π / β) τ^{-3/4}` for `β > 0, τ > 0`. -/
theorem norm_oseenTensorSymbol_mul_exp_le {j k l : Fin 3} (hjk : l = 0 ∨ (j ≠ 0 ∧ k = 0))
    {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖oseenTensorSymbol j k l τ ξ‖ * Real.exp (-(τ * β * |ξ 0|)) ≤
      Real.sqrt (2 * Real.pi / β) * τ ^ (-3 / 4 : ℝ) := by
  set A : ℝ := ‖oseenTensorSymbol j k l τ ξ‖ * Real.exp (-(τ * β * |ξ 0|))
  have hA_nn : 0 ≤ A := by positivity
  have hB1 : A ≤ τ ^ (-1 / 2 : ℝ) := by
    calc A ≤ τ ^ (-1 / 2 : ℝ) * 1 :=
          mul_le_mul (norm_oseenTensorSymbol_le_inv_sqrt j k l hτ ξ)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
            (Real.exp_pos _).le (by positivity)
      _ = τ ^ (-1 / 2 : ℝ) := mul_one _
  have hB2 : A ≤ (2 * Real.pi / β) * τ⁻¹ := by
    have hv_le : (τ * β * |ξ 0|) * Real.exp (-(τ * β * |ξ 0|)) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
      linarith [Real.add_one_le_exp (τ * β * |ξ 0|)]
    calc A ≤ (2 * Real.pi * |ξ 0| * Real.exp (-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2))) *
            Real.exp (-(τ * β * |ξ 0|)) :=
          mul_le_mul_of_nonneg_right (norm_oseenTensorSymbol_le_coord0 hjk τ ξ) (Real.exp_pos _).le
      _ ≤ (2 * Real.pi * |ξ 0| * 1) * Real.exp (-(τ * β * |ξ 0|)) := by
          gcongr; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      _ = ((2 * Real.pi / β) * τ⁻¹) * ((τ * β * |ξ 0|) * Real.exp (-(τ * β * |ξ 0|))) := by
          field_simp [hβ.ne', hτ.ne']
      _ ≤ ((2 * Real.pi / β) * τ⁻¹) * 1 := mul_le_mul_of_nonneg_left hv_le (by positivity)
      _ = (2 * Real.pi / β) * τ⁻¹ := mul_one _
  have hsq : A ^ 2 ≤ (Real.sqrt (2 * Real.pi / β) * τ ^ (-3 / 4 : ℝ)) ^ 2 := by
    rw [sq, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (τ ^ (-3 / 4 : ℝ)) 2,
      ← Real.rpow_mul hτ.le]
    calc A * A ≤ τ ^ (-1 / 2 : ℝ) * ((2 * Real.pi / β) * τ⁻¹) :=
          mul_le_mul hB1 hB2 hA_nn (by positivity)
      _ = (2 * Real.pi / β) * (τ ^ (-1 / 2 : ℝ) * τ ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
      _ = (2 * Real.pi / β) * τ ^ ((-3 / 4 : ℝ) * (2 : ℕ)) := by
          rw [← Real.rpow_add hτ]; congr 2; norm_num
  have hR_nn : 0 ≤ Real.sqrt (2 * Real.pi / β) * τ ^ (-3 / 4 : ℝ) := by positivity
  simpa [Real.sqrt_sq hA_nn, Real.sqrt_sq hR_nn] using Real.sqrt_le_sqrt hsq

/-- Pointwise coordinate-`1` bound on `oseenTensorSymbol j k 1 τ ξ` for `τ ≥ 0`:
`‖oseenTensorSymbol j k 1 τ ξ‖ ≤ 2π |ξ 1|` (no `τ^{-1/2}` singularity!). -/
theorem norm_oseenTensorSymbol_one_le (j k : Fin 3) {τ : ℝ} (hτ : 0 ≤ τ)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖oseenTensorSymbol j k 1 τ ξ‖ ≤ 2 * Real.pi * |ξ 1| := by
  rw [oseenTensorSymbol_def, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have h2pi : ‖(2 * Real.pi * Complex.I * (ξ 1 : ℂ))‖ = 2 * Real.pi * |ξ 1| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  rw [h2pi]
  calc 2 * Real.pi * |ξ 1| * ‖leraySymbol j k ξ‖ * Real.exp (-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2))
    _ ≤ 2 * Real.pi * |ξ 1| * 1 * 1 := by
        gcongr
        · exact norm_leraySymbol_le j k ξ
        · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    _ = 2 * Real.pi * |ξ 1| := by ring

/-- Time-shrinking convolution weight factor
`exp((2 - t) β |ξ_0| - (2 - s) β |ζ_0| - (2 - s) β |ξ_0 - ζ_0|)`. -/
def weightExp (β t s : ℝ) (ξ ζ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp ((2 - t) * β * |ξ 0| - (2 - s) * β * |ζ 0| - (2 - s) * β * |(ξ - ζ) 0|)

theorem weightExp_pos (β t s : ℝ) (ξ ζ : EuclideanSpace ℝ (Fin 3)) :
    0 < weightExp β t s ξ ζ := Real.exp_pos _

theorem weightExp_le_exp_neg {β t s : ℝ} (hβ : 0 ≤ β) (hs2 : s ≤ 2)
    (ξ ζ : EuclideanSpace ℝ (Fin 3)) :
    weightExp β t s ξ ζ ≤ Real.exp (-((t - s) * β * |ξ 0|)) := by
  refine Real.exp_le_exp.mpr ?_
  have htri : |ξ 0| ≤ |ζ 0| + |(ξ - ζ) 0| := by
    simpa [PiLp.sub_apply] using abs_add_le (ζ 0) (ξ 0 - ζ 0)
  have h1 : 0 ≤ (2 - s) * β * (|ζ 0| + |(ξ - ζ) 0| - |ξ 0|) :=
    mul_nonneg (mul_nonneg (by linarith) hβ) (by linarith)
  linarith

theorem weightExp_le_one {β t s : ℝ} (hβ : 0 ≤ β) (hs2 : s ≤ 2) (hst : s ≤ t)
    (ξ ζ : EuclideanSpace ℝ (Fin 3)) : weightExp β t s ξ ζ ≤ 1 :=
  (weightExp_le_exp_neg hβ hs2 ξ ζ).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (mul_nonneg (by linarith) hβ) (abs_nonneg _))))

theorem weightExp_factor (β t s : ℝ) (ξ ζ : EuclideanSpace ℝ (Fin 3)) :
    Real.exp (-((2 - t) * β * |ξ 0|)) * weightExp β t s ξ ζ =
      Real.exp (-((2 - s) * β * |ζ 0|)) * Real.exp (-((2 - s) * β * |(ξ - ζ) 0|)) := by
  simp only [weightExp, ← Real.exp_add]; congr 1; ring

theorem weightExp_neg (β t s : ℝ) (ξ ζ : EuclideanSpace ℝ (Fin 3)) :
    weightExp β t s (-ξ) (-ζ) = weightExp β t s ξ ζ := by
  unfold weightExp
  have h1 : |(-ξ - -ζ) 0| = |(ξ - ζ) 0| := by
    rw [show -ξ - -ζ = -(ξ - ζ) by abel, PiLp.neg_apply, abs_neg]
  rw [PiLp.neg_apply, PiLp.neg_apply, abs_neg, abs_neg, h1]

/-- Unweighting factor `ξ ↦ exp(-((2 - t) β |ξ_0|)) * h ξ`. -/
def unweightFun (β t : ℝ) (h : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (Real.exp (-((2 - t) * β * |ξ 0|)) : ℂ) * h ξ

theorem integrable_unweightFun {β t : ℝ} (hβ : 0 ≤ β) (ht : t ≤ 2)
    {h : EuclideanSpace ℝ (Fin 3) → ℂ} (hh : Integrable h volume) :
    Integrable (unweightFun β t h) volume := by
  refine hh.norm.mono' ?_ (.of_forall fun ξ ↦ ?_)
  · exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_const.mul ((EuclideanSpace.proj (0 : Fin 3)).continuous.abs)).neg))
      ).aestronglyMeasurable.mul hh.aestronglyMeasurable
  · dsimp only [unweightFun]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (mul_nonneg (by linarith) hβ) (abs_nonneg _))))

theorem isHermitianFreq_unweightFun (β t : ℝ) {h : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hh : IsHermitianFreq h) : IsHermitianFreq (unweightFun β t h) := by
  filter_upwards [hh] with ξ hξ
  simp only [unweightFun, PiLp.neg_apply, abs_neg, hξ, star_mul', Complex.star_def,
    Complex.conj_ofReal, mul_comm]

/-- Bounded `ℂ`-linear functional `h ↦ 𝓕⁻ (unweightFun β t h) x` on `Lp ℂ 1`. -/
def evalUnweightedFourierInvCLM {β t : ℝ} (hβ : 0 ≤ β) (ht : t ≤ 2)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ 𝓕⁻ (unweightFun β t h) x
      map_add' := fun f g ↦ by
        simp only [Real.fourierInv_eq]
        have hf := integrable_unweightFun hβ ht (L1.integrable_coeFn f)
        have hg := integrable_unweightFun hβ ht (L1.integrable_coeFn g)
        have hmul {u : EuclideanSpace ℝ (Fin 3) → ℂ} (hu : Integrable u volume) :
            Integrable (fun ξ ↦ 𝐞 (⟪ξ, x⟫) • u ξ) volume :=
          hu.norm.mono'
            ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
              ).aestronglyMeasurable.smul hu.aestronglyMeasurable)
            (.of_forall fun _ ↦ by rw [Circle.norm_smul])
        rw [← integral_add (hmul hf) (hmul hg)]
        refine integral_congr_ae ((Lp.coeFn_add f g).mono fun ξ hξ ↦ ?_)
        dsimp only [unweightFun]
        rw [hξ, Pi.add_apply, mul_add, smul_add]
      map_smul' := fun c f ↦ by
        simp only [Real.fourierInv_eq, RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae ((Lp.coeFn_smul c f).mono fun ξ hξ ↦ ?_)
        dsimp only [unweightFun]
        rw [hξ, Pi.smul_apply, smul_eq_mul, Circle.smul_def, Circle.smul_def, smul_eq_mul]; ring }
    1 (fun h ↦ by
      rw [one_mul, L1.norm_eq_integral_norm h]
      refine (norm_fourierInv_le _ x).trans (integral_mono_ae
        (integrable_unweightFun hβ ht (L1.integrable_coeFn h)).norm (L1.integrable_coeFn h).norm
        (.of_forall fun ξ ↦ ?_))
      dsimp only [unweightFun]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by linarith) hβ)
          (abs_nonneg _)))))

@[simp] theorem evalUnweightedFourierInvCLM_apply {β t : ℝ} (hβ : 0 ≤ β) (ht : t ≤ 2)
    (x : EuclideanSpace ℝ (Fin 3)) (h : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    evalUnweightedFourierInvCLM hβ ht x h = 𝓕⁻ (unweightFun β t h) x := rfl

theorem norm_evalUnweightedFourierInvCLM_apply_le {β t : ℝ} (hβ : 0 ≤ β) (ht : t ≤ 2)
    (x : EuclideanSpace ℝ (Fin 3)) (h : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    ‖evalUnweightedFourierInvCLM hβ ht x h‖ ≤ ‖h‖ := by
  simpa using (evalUnweightedFourierInvCLM hβ ht x).le_opNorm h |>.trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg h))

/-- Pointwise integrand for the weighted Oseen slice at `(t, s)`:
`-oseenTensorSymbol j k l (t - s) ξ * ∫ ζ, weightExp β t s ξ ζ * f ζ * g (ξ - ζ)`. -/
def weightedOseenSliceFun (β : ℝ) (j k l : Fin 3) (t s : ℝ)
    (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  -oseenTensorSymbol j k l (t - s) ξ *
    ∫ ζ : EuclideanSpace ℝ (Fin 3), (weightExp β t s ξ ζ : ℂ) * (f ζ * g (ξ - ζ))

private lemma aestronglyMeasurable_neg_oseenTensorSymbol_fst (j k l : Fin 3) (τ : ℝ) :
    AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        -oseenTensorSymbol j k l τ p.1) (volume.prod volume) := by
  simp_rw [oseenTensorSymbol_def, leraySymbol_def]
  exact ((((measurable_const.mul (Complex.measurable_ofReal.comp
    ((EuclideanSpace.proj l).continuous.comp continuous_fst).measurable)).mul
    (measurable_const.sub ((TauCeti.measurable_hessianSymbol _ _).comp measurable_fst))).mul
    (Complex.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ((measurable_const.mul
    ((continuous_norm.comp continuous_fst).measurable.pow_const 2)).neg)))).neg
    ).aestronglyMeasurable

private lemma continuous_weightExp_prod (β t s : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      (weightExp β t s p.1 p.2 : ℂ)) := by
  unfold weightExp
  exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (((continuous_const.mul ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp
      continuous_fst).abs).sub (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 3)
      ).continuous.comp continuous_snd).abs)).sub (continuous_const.mul
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp
      (continuous_fst.sub continuous_snd)).abs)))

private lemma aestronglyMeasurable_weightedOseenSliceFun (β : ℝ) (j k l : Fin 3) (t s : ℝ)
    {f g : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (weightedOseenSliceFun β j k l t s f g) volume := by
  have hsym : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      -oseenTensorSymbol j k l (t - s) ξ) volume := by
    simp_rw [oseenTensorSymbol_def, leraySymbol_def]
    exact ((((measurable_const.mul (Complex.measurable_ofReal.comp
      (EuclideanSpace.proj l).continuous.measurable)).mul (measurable_const.sub
      (TauCeti.measurable_hessianSymbol _ _))).mul (Complex.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp ((measurable_const.mul
      (continuous_norm.measurable.pow_const 2)).neg)))).neg).aestronglyMeasurable
  have hsub : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      g (p.1 - p.2)) (volume.prod volume) :=
    hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
  exact hsym.mul (((continuous_weightExp_prod β t s).aestronglyMeasurable.mul
    (hf.comp_snd.mul hsub)).integral_prod_right')

private lemma integral_norm_conv_eq {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ∫ ζ : EuclideanSpace ℝ (Fin 3), ‖f ζ‖ * ‖g (ξ - ζ)‖) volume ∧
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖f p.2‖ * ‖g (p.1 - p.2)‖) (volume.prod volume) ∧
    ∫ ξ : EuclideanSpace ℝ (Fin 3), ∫ ζ : EuclideanSpace ℝ (Fin 3), ‖f ζ‖ * ‖g (ξ - ζ)‖ =
      (∫ ζ, ‖f ζ‖) * (∫ η, ‖g η‖) := by
  have hconv : Integrable ((fun ζ ↦ ‖f ζ‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun η ↦ ‖g η‖))
      volume :=
    hf.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg.norm
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖f p.2‖ * ‖g (p.1 - p.2)‖) (volume.prod volume) :=
    hf.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg.norm
  refine ⟨hconv, hprod, ?_⟩
  rw [← integral_prod _ hprod, integral_prod_symm _ hprod]
  have hinner (ζ : EuclideanSpace ℝ (Fin 3)) :
      ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖f ζ‖ * ‖g (ξ - ζ)‖ = ‖f ζ‖ * ∫ η, ‖g η‖ := by
    rw [integral_const_mul, integral_sub_right_eq_self (fun η ↦ ‖g η‖) ζ]
  simp_rw [hinner, integral_mul_const]

theorem integrable_weightedOseenSliceFun {β t s : ℝ} (hβ : 0 ≤ β) (hs2 : s ≤ 2) (hst : s < t)
    (j k l : Fin 3) {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (weightedOseenSliceFun β j k l t s f g) volume := by
  have ⟨hconv, hprod, _⟩ := integral_norm_conv_eq hf hg
  refine (hconv.const_mul ((t - s) ^ (-1 / 2 : ℝ))).mono'
    (aestronglyMeasurable_weightedOseenSliceFun β j k l t s hf.aestronglyMeasurable
      hg.aestronglyMeasurable) (hprod.prod_right_ae.mono fun ξ hi ↦ ?_)
  dsimp only [weightedOseenSliceFun]
  rw [norm_mul, norm_neg]
  have hint : ‖∫ ζ : EuclideanSpace ℝ (Fin 3), (weightExp β t s ξ ζ : ℂ) * (f ζ * g (ξ - ζ))‖ ≤
      ∫ ζ : EuclideanSpace ℝ (Fin 3), ‖f ζ‖ * ‖g (ξ - ζ)‖ := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) hi (.of_forall fun ζ ↦ ?_))
    dsimp only
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weightExp_pos _ _ _ _ _).le]
    exact mul_le_of_le_one_left (by positivity) (weightExp_le_one hβ hs2 hst.le ξ ζ)
  exact mul_le_mul (norm_oseenTensorSymbol_le_inv_sqrt j k l (sub_pos.mpr hst) ξ) hint
    (norm_nonneg _) (by positivity)

/-- Weighted Oseen slice in `Lp ℂ 1` at `(t, s)` (`0 ≤ s < t ≤ 1`). Defined as `0` outside
`0 ≤ β ∧ s ≤ 2 ∧ s < t` for totalized convenience. -/
def weightedOseenSlice (β : ℝ) (j k l : Fin 3) (t s : ℝ)
    (f g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  if h : 0 ≤ β ∧ s ≤ 2 ∧ s < t then
    (memLp_one_iff_integrable.mpr (integrable_weightedOseenSliceFun h.1 h.2.1 h.2.2 j k l
      (L1.integrable_coeFn f) (L1.integrable_coeFn g))).toLp _
  else 0

theorem coeFn_weightedOseenSlice {β t s : ℝ} (hβ : 0 ≤ β) (hs2 : s ≤ 2) (hst : s < t)
    (j k l : Fin 3) (f g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    weightedOseenSlice β j k l t s f g =ᵐ[volume] weightedOseenSliceFun β j k l t s f g := by
  have h : 0 ≤ β ∧ s ≤ 2 ∧ s < t := ⟨hβ, hs2, hst⟩
  simp only [weightedOseenSlice, h, and_self, ↓reduceDIte]
  exact MemLp.coeFn_toLp _

/-- Universal `(t - s)^{-1/2}` norm bound on `weightedOseenSlice`. -/
theorem norm_weightedOseenSlice_le {β t s : ℝ} (hβ : 0 ≤ β) (hs2 : s ≤ 2) (hst : s < t)
    (j k l : Fin 3) (f g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    ‖weightedOseenSlice β j k l t s f g‖ ≤ (t - s) ^ (-1 / 2 : ℝ) * ‖f‖ * ‖g‖ := by
  have ⟨hconv_int, hprod, hconv_eq⟩ :=
    integral_norm_conv_eq (L1.integrable_coeFn f) (L1.integrable_coeFn g)
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm f, L1.norm_eq_integral_norm g,
    mul_assoc, ← hconv_eq, ← integral_const_mul]
  refine integral_mono_ae (L1.integrable_coeFn _).norm (hconv_int.const_mul _) ?_
  filter_upwards [coeFn_weightedOseenSlice hβ hs2 hst j k l f g, hprod.prod_right_ae] with ξ hξ hi
  rw [hξ]; dsimp only [weightedOseenSliceFun]; rw [norm_mul, norm_neg]
  have hint : ‖∫ ζ : EuclideanSpace ℝ (Fin 3), (weightExp β t s ξ ζ : ℂ) * (f ζ * g (ξ - ζ))‖ ≤
      ∫ ζ : EuclideanSpace ℝ (Fin 3), ‖f ζ‖ * ‖g (ξ - ζ)‖ := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) hi (.of_forall fun ζ ↦ ?_))
    dsimp only
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weightExp_pos _ _ _ _ _).le]
    exact mul_le_of_le_one_left (by positivity) (weightExp_le_one hβ hs2 hst.le ξ ζ)
  exact mul_le_mul (norm_oseenTensorSymbol_le_inv_sqrt j k l (sub_pos.mpr hst) ξ) hint
    (norm_nonneg _) (by positivity)

/-- Strengthened `√(2π / β) (t - s)^{-3/4}` norm bound on `weightedOseenSlice` whenever
`l = 0 ∨ (j ≠ 0 ∧ k = 0)`. -/
theorem norm_weightedOseenSlice_gain_le {j k l : Fin 3} (hjk : l = 0 ∨ (j ≠ 0 ∧ k = 0))
    {β t s : ℝ} (hβ : 0 < β) (hs2 : s ≤ 2) (hst : s < t)
    (f g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    ‖weightedOseenSlice β j k l t s f g‖ ≤
      Real.sqrt (2 * Real.pi / β) * (t - s) ^ (-3 / 4 : ℝ) * ‖f‖ * ‖g‖ := by
  have ⟨hconv_int, hprod, hconv_eq⟩ :=
    integral_norm_conv_eq (L1.integrable_coeFn f) (L1.integrable_coeFn g)
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm f, L1.norm_eq_integral_norm g,
    mul_assoc (_ * _), ← hconv_eq, ← integral_const_mul]
  refine integral_mono_ae (L1.integrable_coeFn _).norm (hconv_int.const_mul _) ?_
  filter_upwards [coeFn_weightedOseenSlice hβ.le hs2 hst j k l f g, hprod.prod_right_ae] with
    ξ hξ hi
  rw [hξ]; dsimp only [weightedOseenSliceFun]; rw [norm_mul, norm_neg]
  have hint : ‖∫ ζ : EuclideanSpace ℝ (Fin 3), (weightExp β t s ξ ζ : ℂ) * (f ζ * g (ξ - ζ))‖ ≤
      Real.exp (-((t - s) * β * |ξ 0|)) * ∫ ζ : EuclideanSpace ℝ (Fin 3), ‖f ζ‖ * ‖g (ξ - ζ)‖ := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) (hi.const_mul _) (.of_forall fun ζ ↦ ?_))
    dsimp only
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weightExp_pos _ _ _ _ _).le]
    exact mul_le_mul_of_nonneg_right (weightExp_le_exp_neg hβ.le hs2 ξ ζ) (by positivity)
  calc ‖oseenTensorSymbol j k l (t - s) ξ‖ *
        ‖∫ ζ, (weightExp β t s ξ ζ : ℂ) * (f ζ * g (ξ - ζ))‖
    _ ≤ ‖oseenTensorSymbol j k l (t - s) ξ‖ *
          (Real.exp (-((t - s) * β * |ξ 0|)) * ∫ ζ, ‖f ζ‖ * ‖g (ξ - ζ)‖) :=
        mul_le_mul_of_nonneg_left hint (norm_nonneg _)
    _ = (‖oseenTensorSymbol j k l (t - s) ξ‖ * Real.exp (-((t - s) * β * |ξ 0|))) *
          ∫ ζ, ‖f ζ‖ * ‖g (ξ - ζ)‖ := by ring
    _ ≤ (Real.sqrt (2 * Real.pi / β) * (t - s) ^ (-3 / 4 : ℝ)) * ∫ ζ, ‖f ζ‖ * ‖g (ξ - ζ)‖ :=
        mul_le_mul_of_nonneg_right
          (norm_oseenTensorSymbol_mul_exp_le hjk hβ (sub_pos.mpr hst) ξ)
          (integral_nonneg fun _ ↦ by positivity)

/-- Singularity-free `l = 1` bound on `weightedOseenSlice`: uses
`‖oseenTensorSymbol j k 1‖ ≤ 2π |ξ 1|` and `|ξ 1| ≤ |ζ 1| + |(ξ - ζ) 1|`. -/
theorem norm_weightedOseenSlice_one_le {β t s : ℝ} (hβ : 0 ≤ β) (hs2 : s ≤ 2) (hst : s < t)
    (j k : Fin 3) {f g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hf1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ((|ξ 1| : ℝ) : ℂ) * f ξ) volume)
    (hg1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ((|ξ 1| : ℝ) : ℂ) * g ξ) volume) :
    ‖weightedOseenSlice β j k 1 t s f g‖ ≤
      2 * Real.pi * ((∫ ξ, |ξ 1| * ‖f ξ‖) * ‖g‖ + ‖f‖ * (∫ ξ, |ξ 1| * ‖g ξ‖)) := by
  have ⟨_, hprod0, _⟩ := integral_norm_conv_eq (L1.integrable_coeFn f) (L1.integrable_coeFn g)
  have ⟨h1_int, hprod1, h1_eq⟩ := integral_norm_conv_eq hf1 (L1.integrable_coeFn g)
  have ⟨h2_int, hprod2, h2_eq⟩ := integral_norm_conv_eq (L1.integrable_coeFn f) hg1
  have hnorm_abs (u : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ : EuclideanSpace ℝ (Fin 3)) :
      ‖((|ξ 1| : ℝ) : ℂ) * u ξ‖ = |ξ 1| * ‖u ξ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)]
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm f, L1.norm_eq_integral_norm g]
  have hrhs : 2 * Real.pi * ((∫ ξ, |ξ 1| * ‖f ξ‖) * (∫ η, ‖g η‖) +
        (∫ ζ, ‖f ζ‖) * (∫ ξ, |ξ 1| * ‖g ξ‖)) =
      ∫ ξ : EuclideanSpace ℝ (Fin 3),
        (2 * Real.pi) * ((∫ ζ, ‖((|ζ 1| : ℝ) : ℂ) * f ζ‖ * ‖g (ξ - ζ)‖) +
          (∫ ζ, ‖f ζ‖ * ‖((|(ξ - ζ) 1| : ℝ) : ℂ) * g (ξ - ζ)‖)) := by
    rw [integral_const_mul, integral_add h1_int h2_int, h1_eq, h2_eq]
    simp_rw [hnorm_abs]
  rw [hrhs]
  refine integral_mono_ae (L1.integrable_coeFn _).norm ((h1_int.add h2_int).const_mul _) ?_
  filter_upwards [coeFn_weightedOseenSlice hβ hs2 hst j k 1 f g, hprod0.prod_right_ae,
    hprod1.prod_right_ae, hprod2.prod_right_ae] with ξ hξ hprod_fg hi1 hi2
  rw [hξ]; dsimp only [weightedOseenSliceFun]; rw [norm_mul, norm_neg]
  calc ‖oseenTensorSymbol j k 1 (t - s) ξ‖ *
        ‖∫ ζ, (weightExp β t s ξ ζ : ℂ) * (f ζ * g (ξ - ζ))‖
    _ ≤ (2 * Real.pi * |ξ 1|) * ∫ ζ, ‖f ζ‖ * ‖g (ξ - ζ)‖ := by
        refine mul_le_mul (norm_oseenTensorSymbol_one_le j k (sub_pos.mpr hst).le ξ) ?_
          (norm_nonneg _) (by positivity)
        refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (.of_forall fun _ ↦ norm_nonneg _) hprod_fg (.of_forall fun ζ ↦ ?_))
        dsimp only
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weightExp_pos _ _ _ _ _).le]
        exact mul_le_of_le_one_left (by positivity) (weightExp_le_one hβ hs2 hst.le ξ ζ)
    _ = (2 * Real.pi) * ∫ ζ, |ξ 1| * (‖f ζ‖ * ‖g (ξ - ζ)‖) := by rw [mul_assoc, integral_const_mul]
    _ ≤ (2 * Real.pi) * ((∫ ζ, ‖((|ζ 1| : ℝ) : ℂ) * f ζ‖ * ‖g (ξ - ζ)‖) +
          (∫ ζ, ‖f ζ‖ * ‖((|(ξ - ζ) 1| : ℝ) : ℂ) * g (ξ - ζ)‖)) := by
        rw [← integral_add hi1 hi2]
        refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
          (hi1.add hi2) (.of_forall fun ζ ↦ ?_)) (by positivity)
        dsimp only; rw [hnorm_abs, hnorm_abs]
        have h1 : |ξ 1| ≤ |ζ 1| + |(ξ - ζ) 1| := by
          simpa [PiLp.sub_apply] using abs_add_le (ζ 1) (ξ 1 - ζ 1)
        have hm := mul_le_mul_of_nonneg_right h1 (mul_nonneg (norm_nonneg (f ζ))
          (norm_nonneg (g (ξ - ζ))))
        linarith

private lemma integrable_weightExp_mul_ae {β t s : ℝ} (hβ : 0 ≤ β) (hs2 : s ≤ 2) (hst : s < t)
    (f g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      Integrable (fun ζ : EuclideanSpace ℝ (Fin 3) ↦
        (weightExp β t s ξ ζ : ℂ) * (f ζ * g (ξ - ζ))) volume := by
  have ⟨_, hprod, _⟩ := integral_norm_conv_eq (L1.integrable_coeFn f) (L1.integrable_coeFn g)
  refine hprod.prod_right_ae.mono fun ξ hi ↦ hi.mono' ?_ (.of_forall fun ζ ↦ ?_)
  · have hw : Continuous (fun ζ : EuclideanSpace ℝ (Fin 3) ↦ (weightExp β t s ξ ζ : ℂ)) := by
      unfold weightExp
      exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_const.sub (continuous_const.mul
          ((EuclideanSpace.proj (0 : Fin 3)).continuous.abs))).sub
          (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp
            (continuous_const.sub continuous_id)).abs)))
    exact hw.aestronglyMeasurable.mul
      ((L1.integrable_coeFn f).aestronglyMeasurable.mul
        ((L1.integrable_coeFn g).comp_sub_left ξ).aestronglyMeasurable)
  · dsimp only
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weightExp_pos _ _ _ _ _).le]
    exact mul_le_of_le_one_left (by positivity) (weightExp_le_one hβ hs2 hst.le ξ ζ)

theorem weightedOseenSlice_add_left (β : ℝ) (j k l : Fin 3) (t s : ℝ)
    (f₁ f₂ g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    weightedOseenSlice β j k l t s (f₁ + f₂) g =
      weightedOseenSlice β j k l t s f₁ g + weightedOseenSlice β j k l t s f₂ g := by
  by_cases h : 0 ≤ β ∧ s ≤ 2 ∧ s < t
  · apply Lp.ext
    filter_upwards [coeFn_weightedOseenSlice h.1 h.2.1 h.2.2 j k l (f₁ + f₂) g,
      Lp.coeFn_add (weightedOseenSlice β j k l t s f₁ g) (weightedOseenSlice β j k l t s f₂ g),
      coeFn_weightedOseenSlice h.1 h.2.1 h.2.2 j k l f₁ g,
      coeFn_weightedOseenSlice h.1 h.2.1 h.2.2 j k l f₂ g,
      integrable_weightExp_mul_ae h.1 h.2.1 h.2.2 f₁ g,
      integrable_weightExp_mul_ae h.1 h.2.1 h.2.2 f₂ g] with ξ hL hadd h1 h2 hi1 hi2
    rw [hL, hadd, Pi.add_apply, h1, h2]
    dsimp only [weightedOseenSliceFun]
    rw [← mul_add, ← integral_add hi1 hi2]
    congr 1
    refine integral_congr_ae ((Lp.coeFn_add f₁ f₂).mono fun ζ hζ ↦ ?_)
    dsimp only; rw [hζ, Pi.add_apply]; ring
  · simp [weightedOseenSlice, h]

theorem weightedOseenSlice_add_right (β : ℝ) (j k l : Fin 3) (t s : ℝ)
    (f g₁ g₂ : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    weightedOseenSlice β j k l t s f (g₁ + g₂) =
      weightedOseenSlice β j k l t s f g₁ + weightedOseenSlice β j k l t s f g₂ := by
  by_cases h : 0 ≤ β ∧ s ≤ 2 ∧ s < t
  · apply Lp.ext
    filter_upwards [coeFn_weightedOseenSlice h.1 h.2.1 h.2.2 j k l f (g₁ + g₂),
      Lp.coeFn_add (weightedOseenSlice β j k l t s f g₁) (weightedOseenSlice β j k l t s f g₂),
      coeFn_weightedOseenSlice h.1 h.2.1 h.2.2 j k l f g₁,
      coeFn_weightedOseenSlice h.1 h.2.1 h.2.2 j k l f g₂,
      integrable_weightExp_mul_ae h.1 h.2.1 h.2.2 f g₁,
      integrable_weightExp_mul_ae h.1 h.2.1 h.2.2 f g₂] with ξ hL hadd h1 h2 hi1 hi2
    rw [hL, hadd, Pi.add_apply, h1, h2]
    dsimp only [weightedOseenSliceFun]
    rw [← mul_add, ← integral_add hi1 hi2]
    congr 1
    have hsub_ae : (fun ζ : EuclideanSpace ℝ (Fin 3) ↦ (g₁ + g₂ : Lp ℂ 1 volume) (ξ - ζ)) =ᵐ[volume]
        fun ζ ↦ g₁ (ξ - ζ) + g₂ (ξ - ζ) :=
      ((Measure.measurePreserving_sub_left (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        ξ).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add g₁ g₂)).mono fun ζ hζ ↦ by
          simpa using hζ
    refine integral_congr_ae (hsub_ae.mono fun ζ hζ ↦ ?_)
    dsimp only at hζ ⊢; rw [hζ]; ring
  · simp [weightedOseenSlice, h]

theorem weightedOseenSlice_sub_left (β : ℝ) (j k l : Fin 3) (t s : ℝ)
    (f₁ f₂ g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    weightedOseenSlice β j k l t s (f₁ - f₂) g =
      weightedOseenSlice β j k l t s f₁ g - weightedOseenSlice β j k l t s f₂ g := by
  have h := weightedOseenSlice_add_left β j k l t s (f₁ - f₂) f₂ g
  rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm

theorem weightedOseenSlice_sub_right (β : ℝ) (j k l : Fin 3) (t s : ℝ)
    (f g₁ g₂ : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    weightedOseenSlice β j k l t s f (g₁ - g₂) =
      weightedOseenSlice β j k l t s f g₁ - weightedOseenSlice β j k l t s f g₂ := by
  have h := weightedOseenSlice_add_right β j k l t s f (g₁ - g₂) g₂
  rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm

/-- `weightedOseenSlice` preserves Hermitian frequency symmetry. -/
theorem isHermitianFreq_weightedOseenSlice (β : ℝ) (j k l : Fin 3) (t s : ℝ)
    {f g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hf : IsHermitianFreq f) (hg : IsHermitianFreq g) :
    IsHermitianFreq (weightedOseenSlice β j k l t s f g) := by
  by_cases h : 0 ≤ β ∧ s ≤ 2 ∧ s < t
  · refine IsHermitianFreq.congr_ae ?_ (coeFn_weightedOseenSlice h.1 h.2.1 h.2.2 j k l f g).symm
    have hsym := (isHermitianFreq_oseenTensorSymbol j k l (t - s)).neg
    have hconv : IsHermitianFreq (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        ∫ ζ : EuclideanSpace ℝ (Fin 3), (weightExp β t s ξ ζ : ℂ) * (f ζ * g (ξ - ζ))) := by
      refine ae_of_all _ fun ξ ↦ ?_
      rw [Complex.star_def, ← integral_conj]
      calc ∫ ζ : EuclideanSpace ℝ (Fin 3), (weightExp β t s (-ξ) ζ : ℂ) * (f ζ * g (-ξ - ζ))
        _ = ∫ ζ : EuclideanSpace ℝ (Fin 3),
              (weightExp β t s (-ξ) (-ζ) : ℂ) * (f (-ζ) * g (-ξ - -ζ)) :=
            (integral_neg_eq_self _ volume).symm
        _ = ∫ ζ : EuclideanSpace ℝ (Fin 3),
              starRingEnd ℂ ((weightExp β t s ξ ζ : ℂ) * (f ζ * g (ξ - ζ))) := by
            have hg_sub : (fun ζ : EuclideanSpace ℝ (Fin 3) ↦ g (-(ξ - ζ))) =ᵐ[volume]
                fun ζ ↦ star (g (ξ - ζ)) :=
              (Measure.measurePreserving_sub_left (volume : Measure (EuclideanSpace ℝ (Fin 3)))
                ξ).quasiMeasurePreserving.ae_eq_comp hg
            refine integral_congr_ae (hf.and hg_sub |>.mono fun ζ ⟨hfζ, hgζ⟩ ↦ ?_)
            dsimp only at hgζ ⊢
            rw [weightExp_neg, show -ξ - -ζ = -(ξ - ζ) by abel, hfζ, hgζ]
            simp only [map_mul, Complex.conj_ofReal, Complex.star_def]
    exact hsym.mul hconv
  · simp only [weightedOseenSlice, h, ↓reduceDIte]
    exact isHermitianFreq_zero.congr_ae (Lp.coeFn_zero ℂ 1 volume).symm

/-- Exact unweighting identity for `weightedOseenSlice`: evaluating `evalUnweightedFourierInvCLM`
on `weightedOseenSlice β j k l t s f g` equals the negative spatial Oseen kernel convolution of
the unweighted inverse Fourier transforms of `f` and `g`. -/
theorem evalUnweightedFourierInvCLM_weightedOseenSlice {β t s : ℝ} (hβ : 0 ≤ β) (ht2 : t ≤ 2)
    (hst : s < t) (j k l : Fin 3)
    {f g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hf : IsHermitianFreq f) (hg : IsHermitianFreq g) (x : EuclideanSpace ℝ (Fin 3)) :
    (evalUnweightedFourierInvCLM hβ ht2 x (weightedOseenSlice β j k l t s f g)).re =
      -∫ y : EuclideanSpace ℝ (Fin 3),
        oseenTensorKernel j k l (t - s) (x - y) *
          ((evalUnweightedFourierInvCLM hβ (hst.le.trans ht2) y f).re *
            (evalUnweightedFourierInvCLM hβ (hst.le.trans ht2) y g).re) := by
  have hs2 : s ≤ 2 := hst.le.trans ht2
  have huf := integrable_unweightFun hβ hs2 (L1.integrable_coeFn f)
  have hug := integrable_unweightFun hβ hs2 (L1.integrable_coeFn g)
  have huf_h := isHermitianFreq_unweightFun β s hf
  have hug_h := isHermitianFreq_unweightFun β s hg
  simp only [evalUnweightedFourierInvCLM_apply]
  have hae : unweightFun β t (weightedOseenSlice β j k l t s f g) =ᵐ[volume]
      fun ξ ↦ -(oseenTensorSymbol j k l (t - s) ξ *
        (unweightFun β s f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] unweightFun β s g) ξ) := by
    filter_upwards [coeFn_weightedOseenSlice hβ hs2 hst j k l f g] with ξ hξ
    dsimp only [unweightFun]
    rw [hξ]; dsimp only [weightedOseenSliceFun]
    rw [show (Real.exp (-((2 - t) * β * |ξ 0|)) : ℂ) * (-oseenTensorSymbol j k l (t - s) ξ *
        ∫ ζ, (weightExp β t s ξ ζ : ℂ) * (f ζ * g (ξ - ζ))) =
        -(oseenTensorSymbol j k l (t - s) ξ *
          ((Real.exp (-((2 - t) * β * |ξ 0|)) : ℂ) *
            ∫ ζ, (weightExp β t s ξ ζ : ℂ) * (f ζ * g (ξ - ζ)))) by ring,
      ← integral_const_mul]
    congr 2; simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    dsimp only [unweightFun]
    rw [← mul_assoc, ← Complex.ofReal_mul, weightExp_factor, Complex.ofReal_mul]; ring
  have hf_eq : 𝓕⁻ (unweightFun β t (weightedOseenSlice β j k l t s f g)) x =
      -𝓕⁻ (fun ξ ↦ oseenTensorSymbol j k l (t - s) ξ *
        (unweightFun β s f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] unweightFun β s g) ξ) x := by
    rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_neg]
    refine integral_congr_ae (hae.mono fun ξ hξ ↦ ?_)
    dsimp only; rw [hξ, smul_neg]
  rw [hf_eq, Complex.neg_re,
    ← integral_oseenTensorKernel_mul_fourierInv_prod j k l (sub_pos.mpr hst)
      huf hug huf_h hug_h x]

/-- Joint continuity of `(t, s, f, g) ↦ weightedOseenSlice β j k l t s f g` at `(t₀, s₀, f₀, g₀)`
with `0 ≤ β`, `s₀ ≤ 2`, `s₀ < t₀`. -/
theorem continuousAt_weightedOseenSlice {β t₀ s₀ : ℝ} (hβ : 0 ≤ β) (hs₀2 : s₀ ≤ 2) (h₀ : s₀ < t₀)
    (j k l : Fin 3) (f₀ g₀ : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    ContinuousWithinAt (fun p : (ℝ × ℝ) ×
        (Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ×
          Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) ↦
      weightedOseenSlice β j k l p.1.1 p.1.2 p.2.1 p.2.2)
      {p | p.1.2 ≤ 2 ∧ p.1.2 < p.1.1} ((t₀, s₀), (f₀, g₀)) := by
  set S : Set ((ℝ × ℝ) × (Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ×
      Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))))) := {p | p.1.2 ≤ 2 ∧ p.1.2 < p.1.1}
  set δ : ℝ := (t₀ - s₀) / 2
  have hδ : 0 < δ := by positivity [sub_pos.mpr h₀]
  have hfixed : Tendsto (fun q : ℝ × ℝ ↦ weightedOseenSlice β j k l q.1 q.2 f₀ g₀)
      (𝓝[{q : ℝ × ℝ | q.2 ≤ 2 ∧ q.2 < q.1}] (t₀, s₀))
      (𝓝 (weightedOseenSlice β j k l t₀ s₀ f₀ g₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set F : (ℝ × ℝ) → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ :=
      fun q p ↦ ‖(-oseenTensorSymbol j k l (q.1 - q.2) p.1 * (weightExp β q.1 q.2 p.1 p.2 : ℂ) -
        (-oseenTensorSymbol j k l (t₀ - s₀) p.1 * (weightExp β t₀ s₀ p.1 p.2 : ℂ))) *
        (f₀ p.2 * g₀ (p.1 - p.2))‖
    have ⟨_, hprod, _⟩ := integral_norm_conv_eq (L1.integrable_coeFn f₀) (L1.integrable_coeFn g₀)
    have hbound : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (2 * δ ^ (-1 / 2 : ℝ)) * (‖f₀ p.2‖ * ‖g₀ (p.1 - p.2)‖)) (volume.prod volume) :=
      hprod.const_mul _
    have hF_meas (q : ℝ × ℝ) : AEStronglyMeasurable (F q) (volume.prod volume) := by
      have hsub : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ g₀ (p.1 - p.2))
          (volume.prod volume) :=
        (L1.integrable_coeFn g₀).aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_of_right_invariant volume volume)
      exact ((((aestronglyMeasurable_neg_oseenTensorSymbol_fst j k l (q.1 - q.2)).mul
        (continuous_weightExp_prod β q.1 q.2).aestronglyMeasurable).sub
        ((aestronglyMeasurable_neg_oseenTensorSymbol_fst j k l (t₀ - s₀)).mul
        (continuous_weightExp_prod β t₀ s₀).aestronglyMeasurable)).mul
        ((L1.integrable_coeFn f₀).aestronglyMeasurable.comp_snd.mul hsub)).norm
    have hF_le (q : ℝ × ℝ) (hq2 : q.2 ≤ 2) (hqδ : δ < q.1 - q.2)
        (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
        ‖F q p‖ ≤ (2 * δ ^ (-1 / 2 : ℝ)) * (‖f₀ p.2‖ * ‖g₀ (p.1 - p.2)‖) := by
      dsimp only [F]
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hqpos : 0 < q.1 - q.2 := hδ.trans hqδ
      have h1 : ‖-oseenTensorSymbol j k l (q.1 - q.2) p.1 * (weightExp β q.1 q.2 p.1 p.2 : ℂ)‖ ≤
          δ ^ (-1 / 2 : ℝ) := by
        rw [norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (weightExp_pos _ _ _ _ _).le]
        calc ‖oseenTensorSymbol j k l (q.1 - q.2) p.1‖ * weightExp β q.1 q.2 p.1 p.2
          _ ≤ (q.1 - q.2) ^ (-1 / 2 : ℝ) * 1 :=
              mul_le_mul (norm_oseenTensorSymbol_le_inv_sqrt j k l hqpos p.1)
                (weightExp_le_one hβ hq2 (sub_pos.mp hqpos).le p.1 p.2)
                (weightExp_pos _ _ _ _ _).le (by positivity)
          _ ≤ δ ^ (-1 / 2 : ℝ) := by
              rw [mul_one]; exact Real.rpow_le_rpow_of_nonpos hδ hqδ.le (by norm_num)
      have h2 : ‖-oseenTensorSymbol j k l (t₀ - s₀) p.1 * (weightExp β t₀ s₀ p.1 p.2 : ℂ)‖ ≤
          δ ^ (-1 / 2 : ℝ) := by
        rw [norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (weightExp_pos _ _ _ _ _).le]
        calc ‖oseenTensorSymbol j k l (t₀ - s₀) p.1‖ * weightExp β t₀ s₀ p.1 p.2
          _ ≤ (t₀ - s₀) ^ (-1 / 2 : ℝ) * 1 :=
              mul_le_mul (norm_oseenTensorSymbol_le_inv_sqrt j k l (sub_pos.mpr h₀) p.1)
                (weightExp_le_one hβ hs₀2 h₀.le p.1 p.2)
                (weightExp_pos _ _ _ _ _).le (by positivity)
          _ ≤ δ ^ (-1 / 2 : ℝ) := by
              rw [mul_one]; exact Real.rpow_le_rpow_of_nonpos hδ (by simp [δ]; linarith)
                (by norm_num)
      exact (norm_sub_le _ _).trans (by linarith)
    have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝[{q : ℝ × ℝ | q.2 ≤ 2 ∧ q.2 < q.1}] (t₀, s₀),
        q.2 ≤ 2 ∧ δ < q.1 - q.2 := by
      have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (t₀, s₀), δ < q.1 - q.2 :=
        (isOpen_lt continuous_const (continuous_fst.sub continuous_snd)).mem_nhds
          (by simp [δ]; linarith)
      exact (eventually_nhdsWithin_of_eventually_nhds h1).and
        (self_mem_nhdsWithin) |>.mono fun _ ⟨h1, h2⟩ ↦ ⟨h2.1, h1⟩
    have hF_tend : Tendsto (fun q : ℝ × ℝ ↦ ∫ p, F q p ∂(volume.prod volume))
        (𝓝[{q : ℝ × ℝ | q.2 ≤ 2 ∧ q.2 < q.1}] (t₀, s₀)) (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3), (0 : ℝ)
        ∂(volume.prod volume) by simp]
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun p ↦ (2 * δ ^ (-1 / 2 : ℝ)) * (‖f₀ p.2‖ * ‖g₀ (p.1 - p.2)‖))
        (hnear.mono fun q _ ↦ hF_meas q)
        (hnear.mono fun q ⟨hq2, hqδ⟩ ↦ .of_forall fun p ↦ hF_le q hq2 hqδ p) hbound ?_
      refine .of_forall fun p ↦ ?_
      have hc : Continuous (fun q : ℝ × ℝ ↦ F q p) := by
        dsimp only [F]; simp_rw [oseenTensorSymbol_def]; unfold weightExp; fun_prop
      have h0 : F (t₀, s₀) p = 0 := by simp [F]
      exact (h0 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hF_tend
    refine hnear.mono fun q ⟨hq2, hqδ⟩ ↦ ?_
    have hqlt : q.2 < q.1 := sub_pos.mp (hδ.trans hqδ)
    rw [Real.norm_of_nonneg (norm_nonneg _), L1.norm_eq_integral_norm]
    have hF_int : Integrable (F q) (volume.prod volume) :=
      hbound.mono' (hF_meas q) (.of_forall fun p ↦ hF_le q hq2 hqδ p)
    rw [integral_prod _ hF_int]
    refine integral_mono_ae (L1.integrable_coeFn _).norm hF_int.integral_prod_left ?_
    filter_upwards [Lp.coeFn_sub (weightedOseenSlice β j k l q.1 q.2 f₀ g₀)
        (weightedOseenSlice β j k l t₀ s₀ f₀ g₀),
      coeFn_weightedOseenSlice hβ hq2 hqlt j k l f₀ g₀,
      coeFn_weightedOseenSlice hβ hs₀2 h₀ j k l f₀ g₀,
      integrable_weightExp_mul_ae hβ hq2 hqlt f₀ g₀,
      integrable_weightExp_mul_ae hβ hs₀2 h₀ f₀ g₀] with ξ hsub h1 h2 hi1 hi2
    rw [hsub, Pi.sub_apply, h1, h2]; dsimp only [weightedOseenSliceFun, F]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hi1.const_mul _) (hi2.const_mul _)]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun ζ ↦ ?_))
    dsimp only; congr 1; ring
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hterm : Tendsto (fun p : (ℝ × ℝ) × (Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ×
      Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) ↦
      δ ^ (-1 / 2 : ℝ) * (‖p.2.1 - f₀‖ * ‖p.2.2‖ + ‖f₀‖ * ‖p.2.2 - g₀‖) +
      ‖weightedOseenSlice β j k l p.1.1 p.1.2 f₀ g₀ -
        weightedOseenSlice β j k l t₀ s₀ f₀ g₀‖) (𝓝[S] ((t₀, s₀), (f₀, g₀))) (𝓝 0) := by
    have h1 : Tendsto (fun p : (ℝ × ℝ) × (Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ×
        Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) ↦
        δ ^ (-1 / 2 : ℝ) * (‖p.2.1 - f₀‖ * ‖p.2.2‖ + ‖f₀‖ * ‖p.2.2 - g₀‖))
        (𝓝[S] ((t₀, s₀), (f₀, g₀))) (𝓝 0) := by
      have hc : Continuous (fun p : (ℝ × ℝ) ×
          (Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ×
            Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) ↦
          δ ^ (-1 / 2 : ℝ) * (‖p.2.1 - f₀‖ * ‖p.2.2‖ + ‖f₀‖ * ‖p.2.2 - g₀‖)) := by fun_prop
      have h0 : δ ^ (-1 / 2 : ℝ) * (‖f₀ - f₀‖ * ‖g₀‖ + ‖f₀‖ * ‖g₀ - g₀‖) = 0 := by simp
      have ht : Tendsto (fun p : (ℝ × ℝ) ×
          (Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ×
            Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) ↦
          δ ^ (-1 / 2 : ℝ) * (‖p.2.1 - f₀‖ * ‖p.2.2‖ + ‖f₀‖ * ‖p.2.2 - g₀‖))
          (𝓝 ((t₀, s₀), (f₀, g₀)))
          (𝓝 (δ ^ (-1 / 2 : ℝ) * (‖f₀ - f₀‖ * ‖g₀‖ + ‖f₀‖ * ‖g₀ - g₀‖))) :=
        hc.continuousAt.tendsto
      exact (h0 ▸ ht).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun p : (ℝ × ℝ) × (Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ×
        Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) ↦
        ‖weightedOseenSlice β j k l p.1.1 p.1.2 f₀ g₀ -
          weightedOseenSlice β j k l t₀ s₀ f₀ g₀‖) (𝓝[S] ((t₀, s₀), (f₀, g₀))) (𝓝 0) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hfixed).comp
        (continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun _ hp ↦ hp)
    simpa using h1.add h2
  refine squeeze_zero_norm' ?_ hterm
  have hnear : ∀ᶠ p : (ℝ × ℝ) × (Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ×
      Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) in 𝓝[S] ((t₀, s₀), (f₀, g₀)),
      p.1.2 ≤ 2 ∧ δ < p.1.1 - p.1.2 := by
    have h1 : ∀ᶠ p : (ℝ × ℝ) × (Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ×
        Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) in 𝓝 ((t₀, s₀), (f₀, g₀)),
        δ < p.1.1 - p.1.2 :=
      (isOpen_lt continuous_const ((continuous_fst.comp continuous_fst).sub
        (continuous_snd.comp continuous_fst))).mem_nhds (by simp [δ]; linarith)
    exact (eventually_nhdsWithin_of_eventually_nhds h1).and
      self_mem_nhdsWithin |>.mono fun _ ⟨h1, h2⟩ ↦ ⟨h2.1, h1⟩
  refine hnear.mono fun p ⟨hp2, hpδ⟩ ↦ ?_
  have hplt : p.1.2 < p.1.1 := sub_pos.mp (hδ.trans hpδ)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hdecomp : weightedOseenSlice β j k l p.1.1 p.1.2 p.2.1 p.2.2 -
        weightedOseenSlice β j k l t₀ s₀ f₀ g₀ =
      weightedOseenSlice β j k l p.1.1 p.1.2 (p.2.1 - f₀) p.2.2 +
      weightedOseenSlice β j k l p.1.1 p.1.2 f₀ (p.2.2 - g₀) +
      (weightedOseenSlice β j k l p.1.1 p.1.2 f₀ g₀ -
        weightedOseenSlice β j k l t₀ s₀ f₀ g₀) := by
    rw [weightedOseenSlice_sub_left, weightedOseenSlice_sub_right]; abel
  rw [hdecomp]
  have hrpow : (p.1.1 - p.1.2) ^ (-1 / 2 : ℝ) ≤ δ ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hδ hpδ.le (by norm_num)
  have hb1 : ‖weightedOseenSlice β j k l p.1.1 p.1.2 (p.2.1 - f₀) p.2.2‖ ≤
      δ ^ (-1 / 2 : ℝ) * (‖p.2.1 - f₀‖ * ‖p.2.2‖) :=
    (norm_weightedOseenSlice_le hβ hp2 hplt j k l _ _).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hrpow (by positivity))
  have hb2 : ‖weightedOseenSlice β j k l p.1.1 p.1.2 f₀ (p.2.2 - g₀)‖ ≤
      δ ^ (-1 / 2 : ℝ) * (‖f₀‖ * ‖p.2.2 - g₀‖) :=
    (norm_weightedOseenSlice_le hβ hp2 hplt j k l _ _).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hrpow (by positivity))
  have htri : ‖weightedOseenSlice β j k l p.1.1 p.1.2 (p.2.1 - f₀) p.2.2 +
      weightedOseenSlice β j k l p.1.1 p.1.2 f₀ (p.2.2 - g₀) +
      (weightedOseenSlice β j k l p.1.1 p.1.2 f₀ g₀ -
        weightedOseenSlice β j k l t₀ s₀ f₀ g₀)‖ ≤
      ‖weightedOseenSlice β j k l p.1.1 p.1.2 (p.2.1 - f₀) p.2.2‖ +
      ‖weightedOseenSlice β j k l p.1.1 p.1.2 f₀ (p.2.2 - g₀)‖ +
      ‖weightedOseenSlice β j k l p.1.1 p.1.2 f₀ g₀ -
        weightedOseenSlice β j k l t₀ s₀ f₀ g₀‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

end WeightedSlice

end MeasureTheory
