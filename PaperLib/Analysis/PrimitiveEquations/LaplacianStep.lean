module

public import PaperLib.Analysis.PrimitiveEquations.HorizGradient

/-!
# Cao–Titi Stage 4: Convective `H¹` Estimates for the 3D Periodic Primitive Equations

This module establishes the bilinear and Fourier-analytic estimates needed for the Stage 4 (`H²`)
energy step of the 3D viscous periodic primitive equations:

1. **Bilinear and Fourier product-rule helpers**:
   - `integral_periodicBox_oddSq_mul_sq_le`: odd-vertical-slice `L²` bilinear bound for functions
     vanishing on `z = 0`.
   - `integral_periodicBox_sq_mul_sq_of_h1`: `L⁴ × L⁴` product bound via Loomis–Whitney `H¹ ↪ L⁶`
     and `L² × L⁶ → L⁴` interpolation.
   - `fourierDerivCoeff_fourierConv` and `fourierDerivCoeff_convect3DCoeff_props`: Fourier product
     rule for discrete convolution and physical expansion of `∇(v · ∇ v + w ∂_z v)`.
2. **Stage 4 convective `H¹` estimate (`peStage4_conv_h1_of_supp`)**: for finitely supported,
   Hermitian, vertically even, barotropically divergence-free spectral modes `a`, bounds
   `(2 / νmin) ‖∇(v · ∇ v + w ∂_z v)‖₂²` by `(νmin / 2) ‖∇ Δ v‖₂²` plus lower-order terms in
   `‖∇ v‖₂²` and `‖Δ v‖₂²`, combining the `L⁴ × L⁴`, Sobolev `H² ↪ L^∞`, and odd-vertical-slice
   bilinear bounds.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology PaperLib.Analysis.PDE
open scoped BigOperators ENNReal

section RegularityHelpers

private lemma modeFreq_add_sub (L₁ L₂ h : ℝ) (k m : Mode3) (r : Fin 3) :
    modeFreq L₁ L₂ h m r + modeFreq L₁ L₂ h (k - m) r = modeFreq L₁ L₂ h k r := by
  rw [← modeFreq_add, add_sub_cancel]

theorem modeFreqSq_pow_le_modeWeight (L₁ L₂ h : ℝ) (n : ℕ) (k : Mode3) :
    modeFreqSq L₁ L₂ h k ^ n ≤ modeWeight L₁ L₂ h n k := by
  rw [modeWeight_def]
  exact pow_le_pow_left₀ (modeFreqSq_nonneg k) (by linarith) n

theorem modeFreqSq_pow_le_modeWeight_of_le (L₁ L₂ h : ℝ) {m n : ℕ} (hmn : m ≤ n)
    (k : Mode3) :
    modeFreqSq L₁ L₂ h k ^ m ≤ modeWeight L₁ L₂ h n k :=
  (modeFreqSq_pow_le_modeWeight L₁ L₂ h m k).trans (modeWeight_mono_order hmn k)

/-- Odd-vertical-slice `L²` bilinear bound: if `w(y, 0) = 0`, `∂_z w = f`, and `f, g` have
continuous axis derivatives `∂_0 f` and `∂_1 g`, then
`∫_Ω w² g² ≤ (2 h) * (L₁⁻¹ F2 + 2 √F2 √D0F2) * (L₂⁻¹ G2 + 2 √G2 √D1G2)`. -/
theorem integral_periodicBox_oddSq_mul_sq_le {L₁ L₂ h F2 D0F2 G2 D1G2 : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {w f f₀ g g₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw : Continuous w) (hf : Continuous f) (hf₀ : Continuous f₀)
    (hg : Continuous g) (hg₁ : Continuous g₁)
    (hw0 : ∀ y : EuclideanSpace ℝ (Fin 2), w (slabJoin y 0) = 0)
    (hdw : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      HasDerivAt (fun s ↦ w (replaceCoord x 2 s)) (f (replaceCoord x 2 t)) t)
    (hdf0 : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      HasDerivAt (fun s ↦ f (replaceCoord x 0 s)) (f₀ (replaceCoord x 0 t)) t)
    (hdg1 : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      HasDerivAt (fun s ↦ g (replaceCoord x 1 s)) (g₁ (replaceCoord x 1 t)) t)
    (hF2 : ∫ x in periodicBox L₁ L₂ h, f x ^ 2 ≤ F2)
    (hD0F2 : ∫ x in periodicBox L₁ L₂ h, f₀ x ^ 2 ≤ D0F2)
    (hG2 : ∫ x in periodicBox L₁ L₂ h, g x ^ 2 ≤ G2)
    (hD1G2 : ∫ x in periodicBox L₁ L₂ h, g₁ x ^ 2 ≤ D1G2) :
    ∫ x in periodicBox L₁ L₂ h, w x ^ 2 * g x ^ 2 ≤
      (2 * h) * (L₁⁻¹ * F2 + 2 * Real.sqrt F2 * Real.sqrt D0F2) *
        (L₂⁻¹ * G2 + 2 * Real.sqrt G2 * Real.sqrt D1G2) := by
  have hw_pt : ∀ (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ), z ∈ Ioo (-h) h →
      w (slabJoin y z) ^ 2 ≤ (2 * h) * ∫ s in Ioo (-h) h, f (slabJoin y s) ^ 2 := by
    intro y z hz
    have hrep : ∀ s : ℝ, replaceCoord (slabJoin y 0) 2 s = slabJoin y s := fun s ↦ by
      ext j; fin_cases j <;> simp [replaceCoord_def]
    have hderiv : ∀ s ∈ uIcc 0 z,
        HasDerivAt (fun t ↦ w (slabJoin y t)) (f (slabJoin y s)) s := fun s _ ↦ by
      simpa only [hrep] using hdw (slabJoin y 0) s
    have hf_slice : Continuous fun s : ℝ ↦ f (slabJoin y s) :=
      hf.comp (slabHomeomorph.continuous.comp (continuous_const.prodMk continuous_id))
    have hftc : ∫ s in (0 : ℝ)..z, f (slabJoin y s) = w (slabJoin y z) := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hf_slice.intervalIntegrable 0 z)
      rw [hw0 y, sub_zero] at h1
      exact h1
    have hf_abs_int : IntegrableOn (fun s ↦ |f (slabJoin y s)|) (Ioc (-h) h) volume :=
      hf_slice.abs.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have habs_le : |w (slabJoin y z)| ≤ ∫ s in Ioo (-h) h, |f (slabJoin y s)| := by
      rw [← hftc]
      by_cases h0z : 0 ≤ z
      · calc |∫ s in (0 : ℝ)..z, f (slabJoin y s)|
            ≤ ∫ s in (0 : ℝ)..z, |f (slabJoin y s)| :=
              intervalIntegral.abs_integral_le_integral_abs h0z
          _ = ∫ s in Ioc 0 z, |f (slabJoin y s)| := intervalIntegral.integral_of_le h0z
          _ ≤ ∫ s in Ioc (-h) h, |f (slabJoin y s)| :=
              setIntegral_mono_set hf_abs_int (ae_of_all _ fun _ ↦ abs_nonneg _)
                (Ioc_subset_Ioc (by linarith) hz.2.le).eventuallySubset
          _ = ∫ s in Ioo (-h) h, |f (slabJoin y s)| := MeasureTheory.integral_Ioc_eq_integral_Ioo
      · push Not at h0z
        rw [intervalIntegral.integral_symm, abs_neg]
        calc |∫ s in z..0, f (slabJoin y s)|
            ≤ ∫ s in z..0, |f (slabJoin y s)| :=
              intervalIntegral.abs_integral_le_integral_abs h0z.le
          _ = ∫ s in Ioc z 0, |f (slabJoin y s)| := intervalIntegral.integral_of_le h0z.le
          _ ≤ ∫ s in Ioc (-h) h, |f (slabJoin y s)| :=
              setIntegral_mono_set hf_abs_int (ae_of_all _ fun _ ↦ abs_nonneg _)
                (Ioc_subset_Ioc hz.1.le hh.le).eventuallySubset
          _ = ∫ s in Ioo (-h) h, |f (slabJoin y s)| := MeasureTheory.integral_Ioc_eq_integral_Ioo
    have hcs := sq_integral_mul_le (μ := volume.restrict (Ioo (-h) h))
      (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun s ↦ |f (slabJoin y s)|)
      (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hf_slice.abs.pow 2 |>.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hf_slice.abs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self |>.congr
        (Eventually.of_forall fun _ ↦ by simp))
    have hone_int : ∫ _ in Ioo (-h) h, (1 : ℝ) ^ 2 = 2 * h := by
      rw [one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      ring
    simp_rw [one_mul, sq_abs] at hcs
    rw [hone_int] at hcs
    calc w (slabJoin y z) ^ 2 = |w (slabJoin y z)| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ s in Ioo (-h) h, |f (slabJoin y s)|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      _ ≤ (2 * h) * ∫ s in Ioo (-h) h, f (slabJoin y s) ^ 2 := hcs
  have hiwg : IntegrableOn (fun x ↦ w x ^ 2 * g x ^ 2) (periodicBox L₁ L₂ h) volume :=
    integrableOn_periodicBox_of_continuous ((hw.pow 2).mul (hg.pow 2))
  have hbox := setIntegral_periodicBox (L₁ := L₁) (L₂ := L₂) (h := h) hiwg
  have hF_c : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦
      ∫ z in Ioo (-h) h, f (slabJoin y z) ^ 2 :=
    continuous_integral_Ioo_slabJoin (hf.pow 2)
  have hG_c : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦
      ∫ z in Ioo (-h) h, g (slabJoin y z) ^ 2 :=
    continuous_integral_Ioo_slabJoin (hg.pow 2)
  have hslice : ∀ y : EuclideanSpace ℝ (Fin 2),
      ∫ z in Ioo (-h) h, w (slabJoin y z) ^ 2 * g (slabJoin y z) ^ 2 ≤
        (2 * h) * ((∫ z in Ioo (-h) h, f (slabJoin y z) ^ 2) *
          (∫ z in Ioo (-h) h, g (slabJoin y z) ^ 2)) := fun y ↦ by
    have hw_s : Continuous fun z : ℝ ↦ w (slabJoin y z) ^ 2 * g (slabJoin y z) ^ 2 :=
      ((hw.pow 2).mul (hg.pow 2)).comp
        (slabHomeomorph.continuous.comp (continuous_const.prodMk continuous_id))
    have hg_s : Continuous fun z : ℝ ↦ g (slabJoin y z) ^ 2 :=
      (hg.pow 2).comp (slabHomeomorph.continuous.comp (continuous_const.prodMk continuous_id))
    have hi1 : IntegrableOn (fun z : ℝ ↦ w (slabJoin y z) ^ 2 * g (slabJoin y z) ^ 2)
        (Ioo (-h) h) volume :=
      hw_s.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun z : ℝ ↦ g (slabJoin y z) ^ 2) (Ioo (-h) h) volume :=
      hg_s.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h1 := setIntegral_mono_on hi1
      (hi2.const_mul ((2 * h) * ∫ s in Ioo (-h) h, f (slabJoin y s) ^ 2))
      measurableSet_Ioo fun z hz ↦
        mul_le_mul_of_nonneg_right (hw_pt y z hz) (sq_nonneg _)
    rw [integral_const_mul, mul_assoc] at h1
    exact h1
  have hrect : ∫ y in periodicRect L₁ L₂,
      ∫ z in Ioo (-h) h, w (slabJoin y z) ^ 2 * g (slabJoin y z) ^ 2 ≤
      (2 * h) * ∫ y in periodicRect L₁ L₂,
        (∫ z in Ioo (-h) h, f (slabJoin y z) ^ 2) *
          (∫ z in Ioo (-h) h, g (slabJoin y z) ^ 2) := by
    rw [← integral_const_mul]
    exact integral_mono
      (integrableOn_periodicRect_of_continuous
        (continuous_integral_Ioo_slabJoin ((hw.pow 2).mul (hg.pow 2))))
      (integrableOn_periodicRect_of_continuous (continuous_const.mul (hF_c.mul hG_c)))
      hslice
  have hvv := integral_periodicRect_vertSq_mul_le (h := h) hL₁ hL₂ hf hf₀ hg hg₁ hdf0 hdg1
  have hfac1 : L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, f x ^ 2) +
      2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, f x ^ 2) *
        Real.sqrt (∫ x in periodicBox L₁ L₂ h, f₀ x ^ 2) ≤
      L₁⁻¹ * F2 + 2 * Real.sqrt F2 * Real.sqrt D0F2 := by gcongr
  have hfac2 : L₂⁻¹ * (∫ x in periodicBox L₁ L₂ h, g x ^ 2) +
      2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, g x ^ 2) *
        Real.sqrt (∫ x in periodicBox L₁ L₂ h, g₁ x ^ 2) ≤
      L₂⁻¹ * G2 + 2 * Real.sqrt G2 * Real.sqrt D1G2 := by gcongr
  have hnn1 : 0 ≤ L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, f x ^ 2) +
      2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, f x ^ 2) *
        Real.sqrt (∫ x in periodicBox L₁ L₂ h, f₀ x ^ 2) :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr hL₁.le) (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hnn2 : 0 ≤ L₂⁻¹ * (∫ x in periodicBox L₁ L₂ h, g x ^ 2) +
      2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, g x ^ 2) *
        Real.sqrt (∫ x in periodicBox L₁ L₂ h, g₁ x ^ 2) :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr hL₂.le) (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  calc ∫ x in periodicBox L₁ L₂ h, w x ^ 2 * g x ^ 2
      = ∫ y in periodicRect L₁ L₂,
          ∫ z in Ioo (-h) h, w (slabJoin y z) ^ 2 * g (slabJoin y z) ^ 2 := hbox
    _ ≤ (2 * h) * ∫ y in periodicRect L₁ L₂,
          (∫ z in Ioo (-h) h, f (slabJoin y z) ^ 2) *
            (∫ z in Ioo (-h) h, g (slabJoin y z) ^ 2) := hrect
    _ ≤ (2 * h) * ((L₁⁻¹ * F2 + 2 * Real.sqrt F2 * Real.sqrt D0F2) *
          (L₂⁻¹ * G2 + 2 * Real.sqrt G2 * Real.sqrt D1G2)) :=
        mul_le_mul_of_nonneg_left
          (hvv.trans (mul_le_mul hfac1 hfac2 hnn2 (le_trans hnn1 hfac1))) (by positivity)
    _ = (2 * h) * (L₁⁻¹ * F2 + 2 * Real.sqrt F2 * Real.sqrt D0F2) *
          (L₂⁻¹ * G2 + 2 * Real.sqrt G2 * Real.sqrt D1G2) := by ring

/-- `L⁴ × L⁴` product bound via Loomis–Whitney `H¹ ↪ L⁶` and Hölder-free `L² × L⁶ → L⁴`:
`∫_Ω (f g)² ≤ √(loomisSixConst L₁ L₂ h) * (F1 * G1)`. -/
theorem integral_periodicBox_sq_mul_sq_of_h1 {L₁ L₂ h F1 G1 : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hF1 : 0 ≤ F1) (hG1 : 0 ≤ G1)
    {f f₀ f₁ f₂ g g₀ g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Continuous f) (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hg : Continuous g) (hg₀ : Continuous g₀) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hdf0 : ∀ x t, HasDerivAt (fun s ↦ f (replaceCoord x 0 s)) (f₀ (replaceCoord x 0 t)) t)
    (hdf1 : ∀ x t, HasDerivAt (fun s ↦ f (replaceCoord x 1 s)) (f₁ (replaceCoord x 1 t)) t)
    (hdf2 : ∀ x t, HasDerivAt (fun s ↦ f (replaceCoord x 2 s)) (f₂ (replaceCoord x 2 t)) t)
    (hdg0 : ∀ x t, HasDerivAt (fun s ↦ g (replaceCoord x 0 s)) (g₀ (replaceCoord x 0 t)) t)
    (hdg1 : ∀ x t, HasDerivAt (fun s ↦ g (replaceCoord x 1 s)) (g₁ (replaceCoord x 1 t)) t)
    (hdg2 : ∀ x t, HasDerivAt (fun s ↦ g (replaceCoord x 2 s)) (g₂ (replaceCoord x 2 t)) t)
    (hFh1 : (∫ x in periodicBox L₁ L₂ h, f x ^ 2) +
      (∫ x in periodicBox L₁ L₂ h, f₀ x ^ 2) + (∫ x in periodicBox L₁ L₂ h, f₁ x ^ 2) +
      (∫ x in periodicBox L₁ L₂ h, f₂ x ^ 2) ≤ F1)
    (hGh1 : (∫ x in periodicBox L₁ L₂ h, g x ^ 2) +
      (∫ x in periodicBox L₁ L₂ h, g₀ x ^ 2) + (∫ x in periodicBox L₁ L₂ h, g₁ x ^ 2) +
      (∫ x in periodicBox L₁ L₂ h, g₂ x ^ 2) ≤ G1) :
    ∫ x in periodicBox L₁ L₂ h, (f x * g x) ^ 2 ≤
      Real.sqrt (loomisSixConst L₁ L₂ h) * (F1 * G1) := by
  have hl4 : ∀ (u u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3) → ℝ) (U1 : ℝ),
      0 ≤ U1 → Continuous u → Continuous u₀ → Continuous u₁ → Continuous u₂ →
      (∀ x t, HasDerivAt (fun s ↦ u (replaceCoord x 0 s)) (u₀ (replaceCoord x 0 t)) t) →
      (∀ x t, HasDerivAt (fun s ↦ u (replaceCoord x 1 s)) (u₁ (replaceCoord x 1 t)) t) →
      (∀ x t, HasDerivAt (fun s ↦ u (replaceCoord x 2 s)) (u₂ (replaceCoord x 2 t)) t) →
      (∫ x in periodicBox L₁ L₂ h, u x ^ 2) + (∫ x in periodicBox L₁ L₂ h, u₀ x ^ 2) +
        (∫ x in periodicBox L₁ L₂ h, u₁ x ^ 2) + (∫ x in periodicBox L₁ L₂ h, u₂ x ^ 2) ≤ U1 →
      ∫ x in periodicBox L₁ L₂ h, u x ^ 4 ≤ Real.sqrt (loomisSixConst L₁ L₂ h) * U1 ^ 2 := by
    intro u u₀ u₁ u₂ U1 hU1 hu hu₀ hu₁ hu₂ hdu0 hdu1 hdu2 hUh1
    have hnn0 : 0 ≤ ∫ x in periodicBox L₁ L₂ h, u x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hnn1 : 0 ≤ ∫ x in periodicBox L₁ L₂ h, u₀ x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∫ x in periodicBox L₁ L₂ h, u₁ x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hnn3 : 0 ≤ ∫ x in periodicBox L₁ L₂ h, u₂ x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hu2_le : ∫ x in periodicBox L₁ L₂ h, u x ^ 2 ≤ U1 := by linarith
    have hu6_le : ∫ x in periodicBox L₁ L₂ h, u x ^ 6 ≤ loomisSixConst L₁ L₂ h * U1 ^ 3 :=
      (integral_periodicBox_pow_six_le_h1 hL₁ hL₂ hh hu hu₀ hu₁ hu₂ hdu0 hdu1 hdu2).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hUh1 3)
          (loomisSixConst_nonneg L₁ L₂ h))
    have hsq := sq_integral_pow_four_le (μ := volume.restrict (periodicBox L₁ L₂ h)) (f := u)
      (integrableOn_periodicBox_of_continuous (hu.pow 2))
      (integrableOn_periodicBox_of_continuous (hu.pow 4))
      (integrableOn_periodicBox_of_continuous (hu.pow 6))
    have h4_sq : (∫ x in periodicBox L₁ L₂ h, u x ^ 4) ^ 2 ≤
        (Real.sqrt (loomisSixConst L₁ L₂ h) * U1 ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (loomisSixConst_nonneg L₁ L₂ h)]
      calc (∫ x in periodicBox L₁ L₂ h, u x ^ 4) ^ 2
          ≤ (∫ x in periodicBox L₁ L₂ h, u x ^ 2) * (∫ x in periodicBox L₁ L₂ h, u x ^ 6) := hsq
        _ ≤ U1 * (loomisSixConst L₁ L₂ h * U1 ^ 3) :=
            mul_le_mul hu2_le hu6_le (integral_nonneg fun _ ↦ by positivity) hU1
        _ = loomisSixConst L₁ L₂ h * (U1 ^ 2) ^ 2 := by ring
    exact le_of_sq_le_sq h4_sq (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
  have hf4 := hl4 f f₀ f₁ f₂ F1 hF1 hf hf₀ hf₁ hf₂ hdf0 hdf1 hdf2 hFh1
  have hg4 := hl4 g g₀ g₁ g₂ G1 hG1 hg hg₀ hg₁ hg₂ hdg0 hdg1 hdg2 hGh1
  have hcs := sq_integral_mul_le (μ := volume.restrict (periodicBox L₁ L₂ h))
    (f := fun x ↦ f x ^ 2) (g := fun x ↦ g x ^ 2)
    (integrableOn_periodicBox_of_continuous ((hf.pow 2).pow 2))
    (integrableOn_periodicBox_of_continuous ((hg.pow 2).pow 2))
    (integrableOn_periodicBox_of_continuous ((hf.pow 2).mul (hg.pow 2)))
  have heq : (∫ x in periodicBox L₁ L₂ h, (f x * g x) ^ 2) =
      ∫ x in periodicBox L₁ L₂ h, f x ^ 2 * g x ^ 2 :=
    setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ mul_pow (f x) (g x) 2
  have hfg_sq : (∫ x in periodicBox L₁ L₂ h, (f x * g x) ^ 2) ^ 2 ≤
      (Real.sqrt (loomisSixConst L₁ L₂ h) * (F1 * G1)) ^ 2 := by
    rw [heq]
    have hpow4 : ∀ (u : EuclideanSpace ℝ (Fin 3) → ℝ),
        (fun x ↦ (u x ^ 2) ^ 2) = fun x ↦ u x ^ 4 := fun u ↦ by ext x; ring
    rw [hpow4 f, hpow4 g] at hcs
    calc (∫ x in periodicBox L₁ L₂ h, f x ^ 2 * g x ^ 2) ^ 2
        ≤ (∫ x in periodicBox L₁ L₂ h, f x ^ 4) * (∫ x in periodicBox L₁ L₂ h, g x ^ 4) := hcs
      _ ≤ (Real.sqrt (loomisSixConst L₁ L₂ h) * F1 ^ 2) *
            (Real.sqrt (loomisSixConst L₁ L₂ h) * G1 ^ 2) :=
          mul_le_mul hf4 hg4 (integral_nonneg fun _ ↦ by positivity)
            (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      _ = (Real.sqrt (loomisSixConst L₁ L₂ h) * (F1 * G1)) ^ 2 := by ring
  exact le_of_sq_le_sq hfg_sq (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hF1 hG1))

/-- Product rule for Fourier differentiation of a discrete convolution. -/
theorem fourierDerivCoeff_fourierConv {L₁ L₂ h : ℝ} (r : Fin 3) {a b : Mode3 → ℂ}
    (ha : Summable fun k : Mode3 ↦ ‖a k‖) (hb : Summable fun k : Mode3 ↦ ‖b k‖)
    (hda : Summable fun k : Mode3 ↦ ‖fourierDerivCoeff L₁ L₂ h r a k‖)
    (hdb : Summable fun k : Mode3 ↦ ‖fourierDerivCoeff L₁ L₂ h r b k‖) (k : Mode3) :
    fourierDerivCoeff L₁ L₂ h r (fourierConv a b) k =
      fourierConv (fourierDerivCoeff L₁ L₂ h r a) b k +
      fourierConv a (fourierDerivCoeff L₁ L₂ h r b) k := by
  have hb_bdd : ∀ n : Mode3, ‖b n‖ ≤ ∑' m : Mode3, ‖b m‖ := fun n ↦
    hb.le_tsum n fun m _ ↦ norm_nonneg _
  have hdb_bdd : ∀ n : Mode3, ‖fourierDerivCoeff L₁ L₂ h r b n‖ ≤
      ∑' m : Mode3, ‖fourierDerivCoeff L₁ L₂ h r b m‖ := fun n ↦
    hdb.le_tsum n fun m _ ↦ norm_nonneg _
  have hs1 : Summable fun m : Mode3 ↦ fourierDerivCoeff L₁ L₂ h r a m * b (k - m) := by
    refine Summable.of_norm_bounded (hda.mul_right (∑' n, ‖b n‖)) fun m ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb_bdd (k - m)) (norm_nonneg _)
  have hs2 : Summable fun m : Mode3 ↦ a m * fourierDerivCoeff L₁ L₂ h r b (k - m) := by
    refine Summable.of_norm_bounded
      (ha.mul_right (∑' n, ‖fourierDerivCoeff L₁ L₂ h r b n‖)) fun m ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hdb_bdd (k - m)) (norm_nonneg _)
  rw [fourierDerivCoeff_def, fourierConv_def, fourierConv_def, fourierConv_def,
    ← tsum_mul_left, ← hs1.tsum_add hs2]
  refine tsum_congr fun m ↦ ?_
  have hadd : (modeFreq L₁ L₂ h k r : ℂ) =
      (modeFreq L₁ L₂ h m r : ℂ) + (modeFreq L₁ L₂ h (k - m) r : ℂ) := by
    rw [← Complex.ofReal_add, modeFreq_add_sub]
  simp only [fourierDerivCoeff_def, hadd]
  ring

/-- Hermiticity, `H²` summability, and pointwise physical product-rule expansion of
`fourierDerivCoeff r (convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i))`. -/
theorem fourierDerivCoeff_convect3DCoeff_props {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {a : Fin 2 → Mode3 → ℂ}
    (ha_herm : ∀ j k, a j (-k) = starRingEnd ℂ (a j k))
    (ha4 : ∀ j, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 4 k * ‖a j k‖ ^ 2)
    (i : Fin 2) (r : Fin 3) :
    let w : Mode3 → ℂ := baroclinicCoeff L₁ L₂ h a
    let cr : Mode3 → ℂ :=
      fourierDerivCoeff L₁ L₂ h r (convect3DCoeff L₁ L₂ h a w (a i))
    (∀ k, cr (-k) = starRingEnd ℂ (cr k)) ∧
    Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖cr k‖ ^ 2) ∧
    ∀ x : EuclideanSpace ℝ (Fin 3),
      fourierEval L₁ L₂ h cr x =
        fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r (a 0)) x *
          fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 0 (a i)) x +
        fourierEval L₁ L₂ h (a 0) x *
          fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h 0 (a i))) x +
        fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r (a 1)) x *
          fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 1 (a i)) x +
        fourierEval L₁ L₂ h (a 1) x *
          fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h 1 (a i))) x +
        fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r w) x *
          fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 2 (a i)) x +
        fourierEval L₁ L₂ h w x *
          fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h 2 (a i)))
            x := by
  intro w cr
  have ha3 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 3 ≤ 4) (ha4 j)
  have ha2 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (ha3 j)
  have hw_herm := baroclinicCoeff_herm (L₁ := L₁) (L₂ := L₂) (h := h) ha_herm
  have hw3 : Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖w k‖ ^ 2 :=
    baroclinic_h3_le_h4 hh ha4
  have hw2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖w k‖ ^ 2 :=
    summable_modeWeight_mono (by decide : 2 ≤ 3) hw3
  have hl1_a : ∀ j, Summable fun k ↦ ‖a j k‖ :=
    fun j ↦ summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (ha2 j)
  have hl1_da : ∀ j s, Summable fun k ↦ ‖fourierDerivCoeff L₁ L₂ h s (a j) k‖ :=
    fun j s ↦ summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
      (summable_modeWeight_fourierDerivCoeff (s := 2) s (ha3 j))
  have hl1_d2a : ∀ j s t,
      Summable fun k ↦ ‖fourierDerivCoeff L₁ L₂ h s (fourierDerivCoeff L₁ L₂ h t (a j)) k‖ :=
    fun j s t ↦ summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
      (summable_modeWeight_fourierDerivCoeff (s := 2) s
        (summable_modeWeight_fourierDerivCoeff (s := 3) t (ha4 j)))
  have hl1_w : Summable fun k ↦ ‖w k‖ := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hw2
  have hl1_dw : Summable fun k ↦ ‖fourierDerivCoeff L₁ L₂ h r w k‖ :=
    summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
      (summable_modeWeight_fourierDerivCoeff (s := 2) r hw3)
  let t1 : Mode3 → ℂ :=
    fourierConv (fourierDerivCoeff L₁ L₂ h r (a 0)) (fourierDerivCoeff L₁ L₂ h 0 (a i))
  let t2 : Mode3 → ℂ :=
    fourierConv (a 0) (fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h 0 (a i)))
  let t3 : Mode3 → ℂ :=
    fourierConv (fourierDerivCoeff L₁ L₂ h r (a 1)) (fourierDerivCoeff L₁ L₂ h 1 (a i))
  let t4 : Mode3 → ℂ :=
    fourierConv (a 1) (fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h 1 (a i)))
  let t5 : Mode3 → ℂ :=
    fourierConv (fourierDerivCoeff L₁ L₂ h r w) (fourierDerivCoeff L₁ L₂ h 2 (a i))
  let t6 : Mode3 → ℂ :=
    fourierConv w (fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h 2 (a i)))
  have hcr_eq : cr = (((((t1 + t2) + t3) + t4) + t5) + t6) := by
    ext k
    have h0 := fourierDerivCoeff_fourierConv (L₁ := L₁) (L₂ := L₂) (h := h) r
      (hl1_a 0) (hl1_da i 0) (hl1_da 0 r) (hl1_d2a i r 0) k
    have h1 := fourierDerivCoeff_fourierConv (L₁ := L₁) (L₂ := L₂) (h := h) r
      (hl1_a 1) (hl1_da i 1) (hl1_da 1 r) (hl1_d2a i r 1) k
    have h2 := fourierDerivCoeff_fourierConv (L₁ := L₁) (L₂ := L₂) (h := h) r
      hl1_w (hl1_da i 2) hl1_dw (hl1_d2a i r 2) k
    simp only [cr, convect3DCoeff_def, fourierDerivCoeff_def, Pi.add_apply, t1, t2, t3, t4, t5, t6]
      at h0 h1 h2 ⊢
    linear_combination h0 + h1 + h2
  have ht1 := (summable_and_tsum_modeWeight_two_fourierConv hL₁ hL₂ hh
    (summable_modeWeight_fourierDerivCoeff (s := 2) r (ha3 0))
    (summable_modeWeight_fourierDerivCoeff (s := 2) 0 (ha3 i))).1
  have ht2 := (summable_and_tsum_modeWeight_two_fourierConv hL₁ hL₂ hh (ha2 0)
    (summable_modeWeight_fourierDerivCoeff (s := 2) r
      (summable_modeWeight_fourierDerivCoeff (s := 3) 0 (ha4 i)))).1
  have ht3 := (summable_and_tsum_modeWeight_two_fourierConv hL₁ hL₂ hh
    (summable_modeWeight_fourierDerivCoeff (s := 2) r (ha3 1))
    (summable_modeWeight_fourierDerivCoeff (s := 2) 1 (ha3 i))).1
  have ht4 := (summable_and_tsum_modeWeight_two_fourierConv hL₁ hL₂ hh (ha2 1)
    (summable_modeWeight_fourierDerivCoeff (s := 2) r
      (summable_modeWeight_fourierDerivCoeff (s := 3) 1 (ha4 i)))).1
  have ht5 := (summable_and_tsum_modeWeight_two_fourierConv hL₁ hL₂ hh
    (summable_modeWeight_fourierDerivCoeff (s := 2) r hw3)
    (summable_modeWeight_fourierDerivCoeff (s := 2) 2 (ha3 i))).1
  have ht6 := (summable_and_tsum_modeWeight_two_fourierConv hL₁ hL₂ hh hw2
    (summable_modeWeight_fourierDerivCoeff (s := 2) r
      (summable_modeWeight_fourierDerivCoeff (s := 3) 2 (ha4 i)))).1
  have hadd_h2 : ∀ {u v : Mode3 → ℂ},
      Summable (fun k ↦ modeWeight L₁ L₂ h 2 k * ‖u k‖ ^ 2) →
      Summable (fun k ↦ modeWeight L₁ L₂ h 2 k * ‖v k‖ ^ 2) →
      Summable (fun k ↦ modeWeight L₁ L₂ h 2 k * ‖(u + v) k‖ ^ 2) := by
    intro u v hu hv
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (modeWeight_pos 2 _).le (sq_nonneg _))
      (fun k ↦ ?_) ((hu.add hv).mul_left 2)
    have hna : ‖u k + v k‖ ^ 2 ≤ 2 * (‖u k‖ ^ 2 + ‖v k‖ ^ 2) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u k) (v k)) 2
      nlinarith [sq_nonneg (‖u k‖ - ‖v k‖)]
    have hmul := mul_le_mul_of_nonneg_left hna
      (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
    simp only [Pi.add_apply]; linarith
  have h12 := hadd_h2 ht1 ht2
  have h123 := hadd_h2 h12 ht3
  have h1234 := hadd_h2 h123 ht4
  have h12345 := hadd_h2 h1234 ht5
  have hcr2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖cr k‖ ^ 2 := by
    rw [hcr_eq]; exact hadd_h2 h12345 ht6
  refine ⟨fourierDerivCoeff_herm r (convect3DCoeff_herm L₁ L₂ h ha_herm hw_herm (ha_herm i)),
    hcr2, fun x ↦ ?_⟩
  rw [hcr_eq,
    fourierEval_add (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh h12345)
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh ht6) x,
    fourierEval_add (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh h1234)
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh ht5) x,
    fourierEval_add (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh h123)
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh ht4) x,
    fourierEval_add (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh h12)
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh ht3) x,
    fourierEval_add (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh ht1)
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh ht2) x]
  rw [← fourierEval_mul (fourierDerivCoeff_herm r (ha_herm 0))
        (fourierDerivCoeff_herm 0 (ha_herm i)) (hl1_da 0 r) (hl1_da i 0) x,
      ← fourierEval_mul (ha_herm 0)
        (fourierDerivCoeff_herm r (fourierDerivCoeff_herm 0 (ha_herm i)))
        (hl1_a 0) (hl1_d2a i r 0) x,
      ← fourierEval_mul (fourierDerivCoeff_herm r (ha_herm 1))
        (fourierDerivCoeff_herm 1 (ha_herm i)) (hl1_da 1 r) (hl1_da i 1) x,
      ← fourierEval_mul (ha_herm 1)
        (fourierDerivCoeff_herm r (fourierDerivCoeff_herm 1 (ha_herm i)))
        (hl1_a 1) (hl1_d2a i r 1) x,
      ← fourierEval_mul (fourierDerivCoeff_herm r hw_herm)
        (fourierDerivCoeff_herm 2 (ha_herm i)) hl1_dw (hl1_da i 2) x,
      ← fourierEval_mul hw_herm
        (fourierDerivCoeff_herm r (fourierDerivCoeff_herm 2 (ha_herm i)))
        hl1_w (hl1_d2a i r 2) x]

end RegularityHelpers

section Stage4H2

private lemma sqrt_factor_mul {c x y : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (c * x) * Real.sqrt (c * y) = c * (Real.sqrt x * Real.sqrt y) := by
  rw [Real.sqrt_mul hc, Real.sqrt_mul hc]
  have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc
  calc Real.sqrt c * Real.sqrt x * (Real.sqrt c * Real.sqrt y)
      = (Real.sqrt c * Real.sqrt c) * (Real.sqrt x * Real.sqrt y) := by ring
    _ = c * (Real.sqrt x * Real.sqrt y) := by rw [hsq]

private lemma odd_bilinear_amgm {h vol Lₐ Lᵦ C₁ η G1 Y2 D3 : ℝ}
    (hh : 0 ≤ h) (hLₐ : 0 < Lₐ) (hLᵦ : 0 < Lᵦ)
    (hη : 0 < η) (hG1_nn : 0 ≤ G1) (hY2_nn : 0 ≤ Y2) (hD3_nn : 0 ≤ D3) (hG1_le : G1 ≤ C₁) :
    (4 * h * vol ^ 2) * (Lₐ⁻¹ * Y2 + 2 * Real.sqrt Y2 * Real.sqrt D3) *
        (Lᵦ⁻¹ * G1 + 2 * Real.sqrt G1 * Real.sqrt Y2) ≤
      η * D3 +
        (4 * h * vol ^ 2 * Lₐ⁻¹ * ((Lᵦ⁻¹ + 1) * G1 + Y2) +
          32 * h ^ 2 * vol ^ 4 * C₁ / η * (Lᵦ⁻¹ ^ 2 * G1 + 4 * Y2)) * Y2 := by
  set S : ℝ := Lᵦ⁻¹ * G1 + 2 * Real.sqrt G1 * Real.sqrt Y2
  have hS_nn : 0 ≤ S := by positivity
  have hS_le : S ≤ (Lᵦ⁻¹ + 1) * G1 + Y2 := by
    have h1 := sq_nonneg (Real.sqrt G1 - Real.sqrt Y2)
    rw [sub_sq, Real.sq_sqrt hG1_nn, Real.sq_sqrt hY2_nn] at h1
    dsimp only [S]; linarith
  have hS_sq : S ^ 2 ≤ 2 * C₁ * (Lᵦ⁻¹ ^ 2 * G1 + 4 * Y2) := by
    have h1 := sq_nonneg (Lᵦ⁻¹ * G1 - 2 * Real.sqrt G1 * Real.sqrt Y2)
    have h2 : (2 * Real.sqrt G1 * Real.sqrt Y2) ^ 2 = 4 * G1 * Y2 := by
      calc (2 * Real.sqrt G1 * Real.sqrt Y2) ^ 2
          = 4 * Real.sqrt G1 ^ 2 * Real.sqrt Y2 ^ 2 := by ring
        _ = 4 * G1 * Y2 := by rw [Real.sq_sqrt hG1_nn, Real.sq_sqrt hY2_nn]
    have hS2 : S ^ 2 ≤ 2 * ((Lᵦ⁻¹ * G1) ^ 2 + 4 * G1 * Y2) := by
      dsimp only [S]
      rw [sub_sq, h2] at h1
      rw [add_sq, h2]
      linarith
    have hG1_sq : G1 ^ 2 ≤ C₁ * G1 := by nlinarith
    have hG1Y2 : G1 * Y2 ≤ C₁ * Y2 := mul_le_mul_of_nonneg_right hG1_le hY2_nn
    have hL2 : 0 ≤ Lᵦ⁻¹ ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hG1_sq hL2
    nlinarith
  have hpart1 : (4 * h * vol ^ 2) * (Lₐ⁻¹ * Y2) * S ≤
      4 * h * vol ^ 2 * Lₐ⁻¹ * ((Lᵦ⁻¹ + 1) * G1 + Y2) * Y2 := by
    have hcoeff : 0 ≤ 4 * h * vol ^ 2 * Lₐ⁻¹ * Y2 := by positivity
    have hm := mul_le_mul_of_nonneg_left hS_le hcoeff
    linarith
  have hpart2 : (4 * h * vol ^ 2) * (2 * Real.sqrt Y2 * Real.sqrt D3) * S ≤
      η * D3 + 32 * h ^ 2 * vol ^ 4 * C₁ / η * (Lᵦ⁻¹ ^ 2 * G1 + 4 * Y2) * Y2 := by
    have hamgm : (8 * h * vol ^ 2 * S * Real.sqrt Y2) * Real.sqrt D3 ≤
        η * D3 + 16 * h ^ 2 * vol ^ 4 / η * S ^ 2 * Y2 := by
      have hsq := sq_nonneg (η * Real.sqrt D3 - 4 * h * vol ^ 2 * S * Real.sqrt Y2)
      rw [sub_sq, mul_pow, Real.sq_sqrt hD3_nn] at hsq
      have hr : (4 * h * vol ^ 2 * S * Real.sqrt Y2) ^ 2 =
          16 * h ^ 2 * vol ^ 4 * S ^ 2 * Y2 := by
        calc (4 * h * vol ^ 2 * S * Real.sqrt Y2) ^ 2
            = 16 * h ^ 2 * vol ^ 4 * S ^ 2 * Real.sqrt Y2 ^ 2 := by ring
          _ = 16 * h ^ 2 * vol ^ 4 * S ^ 2 * Y2 := by rw [Real.sq_sqrt hY2_nn]
      rw [hr] at hsq
      have hdiv : η * ((8 * h * vol ^ 2 * S * Real.sqrt Y2) * Real.sqrt D3) ≤
          η * (η * D3 + 16 * h ^ 2 * vol ^ 4 / η * S ^ 2 * Y2) := by
        have hcancel : η * (16 * h ^ 2 * vol ^ 4 / η * S ^ 2 * Y2) =
            16 * h ^ 2 * vol ^ 4 * S ^ 2 * Y2 := by field_simp [hη.ne']
        linarith
      exact le_of_mul_le_mul_left hdiv hη
    have hcoeff : 0 ≤ 16 * h ^ 2 * vol ^ 4 / η * Y2 := by positivity
    have hsub := mul_le_mul_of_nonneg_left hS_sq hcoeff
    have heq1 : (4 * h * vol ^ 2) * (2 * Real.sqrt Y2 * Real.sqrt D3) * S =
        (8 * h * vol ^ 2 * S * Real.sqrt Y2) * Real.sqrt D3 := by ring
    have heq2 : 16 * h ^ 2 * vol ^ 4 / η * Y2 * (2 * C₁ * (Lᵦ⁻¹ ^ 2 * G1 + 4 * Y2)) =
        32 * h ^ 2 * vol ^ 4 * C₁ / η * (Lᵦ⁻¹ ^ 2 * G1 + 4 * Y2) * Y2 := by ring
    have heq3 : 16 * h ^ 2 * vol ^ 4 / η * Y2 * S ^ 2 =
        16 * h ^ 2 * vol ^ 4 / η * S ^ 2 * Y2 := by ring
    linarith
  have hexp : (4 * h * vol ^ 2) * (Lₐ⁻¹ * Y2 + 2 * Real.sqrt Y2 * Real.sqrt D3) * S =
      (4 * h * vol ^ 2) * (Lₐ⁻¹ * Y2) * S +
        (4 * h * vol ^ 2) * (2 * Real.sqrt Y2 * Real.sqrt D3) * S := by ring
  linarith


private lemma supp_l1 {N : ℕ} {u : Mode3 → ℂ} (hu : ∀ k, k ∉ modeBox N → u k = 0) :
    Summable fun k : Mode3 ↦ ‖u k‖ :=
  summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hu k hk]

private lemma supp_h2 (L₁ L₂ h : ℝ) {N : ℕ} {u : Mode3 → ℂ}
    (hu : ∀ k, k ∉ modeBox N → u k = 0) :
    Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖u k‖ ^ 2 :=
  summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hu k hk]

private lemma supp_deriv (L₁ L₂ h : ℝ) (r : Fin 3) {N : ℕ} {u : Mode3 → ℂ}
    (hu : ∀ k, k ∉ modeBox N → u k = 0) :
    ∀ k, k ∉ modeBox N → fourierDerivCoeff L₁ L₂ h r u k = 0 := fun k hk ↦ by
  rw [fourierDerivCoeff_def, hu k hk, mul_zero]

private lemma supp_deriv1_sq {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {N : ℕ} {u : Mode3 → ℂ} (hu_supp : ∀ k, k ∉ modeBox N → u k = 0)
    (hu_herm : ∀ k, u (-k) = starRingEnd ℂ (u k)) (r : Fin 3) :
    ∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r u) x ^ 2 ≤
      boxVolume L₁ L₂ h * ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖u k‖ ^ 2 := by
  rw [setIntegral_periodicBox_fourierEval_sq hL₁ hL₂ hh (fourierDerivCoeff_herm r hu_herm)
    (supp_h2 L₁ L₂ h (supp_deriv L₁ L₂ h r hu_supp))]
  refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun k ↦ ?_)
    (summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by
      simp [supp_deriv L₁ L₂ h r hu_supp k hk])
    (summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hu_supp k hk]))
    (boxVolume_pos hL₁ hL₂ hh).le
  rw [norm_fourierDerivCoeff, mul_pow, sq_abs]
  have hmf : modeFreq L₁ L₂ h k r ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
    rw [modeFreqSq_def]
    exact Finset.single_le_sum (fun s _ ↦ sq_nonneg (modeFreq L₁ L₂ h k s)) (Finset.mem_univ r)
  exact mul_le_mul_of_nonneg_right hmf (sq_nonneg _)

private lemma supp_deriv2_sq {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {N : ℕ} {u : Mode3 → ℂ} (hu_supp : ∀ k, k ∉ modeBox N → u k = 0)
    (hu_herm : ∀ k, u (-k) = starRingEnd ℂ (u k)) (r s : Fin 3) :
    ∫ x in periodicBox L₁ L₂ h,
        fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h s (fourierDerivCoeff L₁ L₂ h r u)) x ^ 2 ≤
      boxVolume L₁ L₂ h * ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖u k‖ ^ 2 := by
  rw [setIntegral_periodicBox_fourierEval_sq hL₁ hL₂ hh
    (fourierDerivCoeff_herm s (fourierDerivCoeff_herm r hu_herm))
    (supp_h2 L₁ L₂ h (supp_deriv L₁ L₂ h s (supp_deriv L₁ L₂ h r hu_supp)))]
  refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun k ↦ ?_)
    (summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by
      simp [supp_deriv L₁ L₂ h s (supp_deriv L₁ L₂ h r hu_supp) k hk])
    (summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hu_supp k hk]))
    (boxVolume_pos hL₁ hL₂ hh).le
  rw [norm_fourierDerivCoeff, norm_fourierDerivCoeff, mul_pow, mul_pow, sq_abs, sq_abs]
  have hmr : modeFreq L₁ L₂ h k r ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
    rw [modeFreqSq_def]
    exact Finset.single_le_sum (fun m _ ↦ sq_nonneg (modeFreq L₁ L₂ h k m)) (Finset.mem_univ r)
  have hms : modeFreq L₁ L₂ h k s ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
    rw [modeFreqSq_def]
    exact Finset.single_le_sum (fun m _ ↦ sq_nonneg (modeFreq L₁ L₂ h k m)) (Finset.mem_univ s)
  have hsq : modeFreqSq L₁ L₂ h k ^ 2 = modeFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k := sq _
  have hprod : modeFreq L₁ L₂ h k s ^ 2 * modeFreq L₁ L₂ h k r ^ 2 ≤
      modeFreqSq L₁ L₂ h k ^ 2 := by
    rw [hsq]; exact mul_le_mul hms hmr (sq_nonneg _) (modeFreqSq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hprod (sq_nonneg ‖u k‖)
  linarith

private lemma supp_deriv3_sq {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {N : ℕ} {u : Mode3 → ℂ} (hu_supp : ∀ k, k ∉ modeBox N → u k = 0)
    (hu_herm : ∀ k, u (-k) = starRingEnd ℂ (u k)) (r s t : Fin 3) :
    ∫ x in periodicBox L₁ L₂ h,
        fourierEval L₁ L₂ h
          (fourierDerivCoeff L₁ L₂ h t
            (fourierDerivCoeff L₁ L₂ h s (fourierDerivCoeff L₁ L₂ h r u))) x ^ 2 ≤
      boxVolume L₁ L₂ h * ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖u k‖ ^ 2 := by
  rw [setIntegral_periodicBox_fourierEval_sq hL₁ hL₂ hh
    (fourierDerivCoeff_herm t (fourierDerivCoeff_herm s (fourierDerivCoeff_herm r hu_herm)))
    (supp_h2 L₁ L₂ h (supp_deriv L₁ L₂ h t (supp_deriv L₁ L₂ h s (supp_deriv L₁ L₂ h r hu_supp))))]
  refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun k ↦ ?_)
    (summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by
      simp [supp_deriv L₁ L₂ h t (supp_deriv L₁ L₂ h s (supp_deriv L₁ L₂ h r hu_supp)) k hk])
    (summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hu_supp k hk]))
    (boxVolume_pos hL₁ hL₂ hh).le
  rw [norm_fourierDerivCoeff, norm_fourierDerivCoeff, norm_fourierDerivCoeff,
    mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]
  have hmr : modeFreq L₁ L₂ h k r ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
    rw [modeFreqSq_def]
    exact Finset.single_le_sum (fun m _ ↦ sq_nonneg (modeFreq L₁ L₂ h k m)) (Finset.mem_univ r)
  have hms : modeFreq L₁ L₂ h k s ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
    rw [modeFreqSq_def]
    exact Finset.single_le_sum (fun m _ ↦ sq_nonneg (modeFreq L₁ L₂ h k m)) (Finset.mem_univ s)
  have hmt : modeFreq L₁ L₂ h k t ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
    rw [modeFreqSq_def]
    exact Finset.single_le_sum (fun m _ ↦ sq_nonneg (modeFreq L₁ L₂ h k m)) (Finset.mem_univ t)
  have hsq : modeFreqSq L₁ L₂ h k ^ 2 = modeFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k := sq _
  have hprod1 : modeFreq L₁ L₂ h k s ^ 2 * modeFreq L₁ L₂ h k r ^ 2 ≤
      modeFreqSq L₁ L₂ h k ^ 2 := by
    rw [hsq]; exact mul_le_mul hms hmr (sq_nonneg _) (modeFreqSq_nonneg _)
  have hprod2 : modeFreq L₁ L₂ h k t ^ 2 *
      (modeFreq L₁ L₂ h k s ^ 2 * modeFreq L₁ L₂ h k r ^ 2) ≤
      modeFreqSq L₁ L₂ h k ^ 3 := by
    have h3 : modeFreqSq L₁ L₂ h k ^ 3 =
        modeFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k ^ 2 := by ring
    rw [h3]
    exact mul_le_mul hmt hprod1 (by positivity) (modeFreqSq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hprod2 (sq_nonneg ‖u k‖)
  linarith

private lemma baroclinic_deriv2_eq {L₁ L₂ h : ℝ} (hh : 0 < h) {a : Fin 2 → Mode3 → ℂ}
    (hdiv : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k = 0) :
    fourierDerivCoeff L₁ L₂ h 2 (baroclinicCoeff L₁ L₂ h a) =
      -(fourierDerivCoeff L₁ L₂ h 0 (a 0) + fourierDerivCoeff L₁ L₂ h 1 (a 1)) := by
  ext k; have h0 := baroclinic_div3D_eq_zero (L₁ := L₁) (L₂ := L₂) hh hdiv k
  simp only [fourierDerivCoeff_def, Pi.neg_apply, Pi.add_apply]
  linear_combination Complex.I * h0

private lemma peStage4_term6_bound {L₁ L₂ h C₁ η : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hη : 0 < η)
    {N : ℕ} {a : Fin 2 → Mode3 → ℂ}
    (ha_supp : ∀ j k, k ∉ modeBox N → a j k = 0)
    (ha_herm : ∀ j k, a j (-k) = starRingEnd ℂ (a j k))
    (ha_even : ∀ j k, a j (modeVertReflect k) = a j k)
    (hdiv : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k = 0)
    (hG1_le : (∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2) ≤ C₁)
    (i : Fin 2) (r : Fin 3) :
    let vol : ℝ := boxVolume L₁ L₂ h
    let K3 : ℝ := 4 * h * vol ^ 2 * L₂⁻¹ * (L₁⁻¹ + 1) +
      32 * h ^ 2 * vol ^ 4 * C₁ / η * L₁⁻¹ ^ 2
    let K4 : ℝ := 4 * h * vol ^ 2 * L₂⁻¹ + 128 * h ^ 2 * vol ^ 4 * C₁ / η
    let G1 : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2
    let Y2 : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a j k‖ ^ 2
    let D3 : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖a j k‖ ^ 2
    ∫ x in periodicBox L₁ L₂ h,
        (fourierEval L₁ L₂ h (baroclinicCoeff L₁ L₂ h a) x *
          fourierEval L₁ L₂ h
            (fourierDerivCoeff L₁ L₂ h 2 (fourierDerivCoeff L₁ L₂ h r (a i))) x) ^ 2 ≤
      η * D3 + (K3 * G1 + K4 * Y2) * Y2 := by
  intro vol K3 K4 G1 Y2 D3
  have hvol_nn : 0 ≤ vol := (boxVolume_pos hL₁ hL₂ hh).le
  have hG1_nn : 0 ≤ G1 := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _)
  have hY2_nn : 0 ≤ Y2 := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hD3_nn : 0 ≤ D3 := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (pow_nonneg (modeFreqSq_nonneg _) 3) (sq_nonneg _)
  let w : Mode3 → ℂ := baroclinicCoeff L₁ L₂ h a
  have hw_supp : ∀ k, k ∉ modeBox N → w k = 0 := fun k hk ↦ by
    dsimp only [w]; rw [baroclinicCoeff_def]; split_ifs
    · rfl
    · simp [ha_supp 0 k hk, ha_supp 1 k hk]
  have hdw_eq : fourierDerivCoeff L₁ L₂ h 2 w =
      -(fourierDerivCoeff L₁ L₂ h 0 (a 0) + fourierDerivCoeff L₁ L₂ h 1 (a 1)) :=
    baroclinic_deriv2_eq hh hdiv
  let Wf := fourierEval L₁ L₂ h w
  let dW2 := fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 2 w)
  let f0 := fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 2 w))
  let g := fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 2 (fourierDerivCoeff L₁ L₂ h r (a i)))
  let g1 := fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 1
    (fourierDerivCoeff L₁ L₂ h 2 (fourierDerivCoeff L₁ L₂ h r (a i))))
  have hW_c : Continuous Wf := continuous_fourierEval (supp_l1 hw_supp)
  have hdW_c : Continuous dW2 := continuous_fourierEval (supp_l1 (supp_deriv L₁ L₂ h 2 hw_supp))
  have hf0_c : Continuous f0 :=
    continuous_fourierEval (supp_l1 (supp_deriv L₁ L₂ h 0 (supp_deriv L₁ L₂ h 2 hw_supp)))
  have hg_c : Continuous g :=
    continuous_fourierEval (supp_l1 (supp_deriv L₁ L₂ h 2 (supp_deriv L₁ L₂ h r (ha_supp i))))
  have hg1_c : Continuous g1 := continuous_fourierEval
    (supp_l1 (supp_deriv L₁ L₂ h 1 (supp_deriv L₁ L₂ h 2 (supp_deriv L₁ L₂ h r (ha_supp i)))))
  have hdW_sq : ∫ x in periodicBox L₁ L₂ h, dW2 x ^ 2 ≤ 2 * (vol * G1) := by
    let u0 := fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 0 (a 0))
    let u1 := fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 1 (a 1))
    have hpt : ∀ x, dW2 x ^ 2 ≤ 2 * (u0 x ^ 2 + u1 x ^ 2) := fun x ↦ by
      have hneg : fourierDerivCoeff L₁ L₂ h 2 w =
          fun k ↦ ((-1 : ℝ) : ℂ) *
            (fourierDerivCoeff L₁ L₂ h 0 (a 0) + fourierDerivCoeff L₁ L₂ h 1 (a 1)) k := by
        ext k; have hk := congrFun hdw_eq k; simp only [Pi.neg_apply, Pi.add_apply] at hk ⊢
        rw [hk]; push_cast; ring
      have heq : dW2 x = -(u0 x + u1 x) := by
        dsimp only [dW2, u0, u1]
        rw [hneg, fourierEval_const_mul (-1) x,
          fourierEval_add (supp_l1 (supp_deriv L₁ L₂ h 0 (ha_supp 0)))
            (supp_l1 (supp_deriv L₁ L₂ h 1 (ha_supp 1))) x]
        ring
      rw [heq]; nlinarith [sq_nonneg (u0 x - u1 x)]
    have hi0 : IntegrableOn (fun x ↦ u0 x ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous
        ((continuous_fourierEval (supp_l1 (supp_deriv L₁ L₂ h 0 (ha_supp 0)))).pow 2)
    have hi1 : IntegrableOn (fun x ↦ u1 x ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous
        ((continuous_fourierEval (supp_l1 (supp_deriv L₁ L₂ h 1 (ha_supp 1)))).pow 2)
    have hi01 : IntegrableOn (fun x ↦ u0 x ^ 2 + u1 x ^ 2) (periodicBox L₁ L₂ h) volume :=
      hi0.add hi1
    have hi01_2 : IntegrableOn (fun x ↦ 2 * (u0 x ^ 2 + u1 x ^ 2)) (periodicBox L₁ L₂ h) volume :=
      hi01.const_mul 2
    have hi := integral_mono (integrableOn_periodicBox_of_continuous (hdW_c.pow 2)) hi01_2 hpt
    rw [integral_const_mul, integral_add hi0 hi1] at hi
    simp only [Pi.pow_apply] at hi
    have h0 := supp_deriv1_sq hL₁ hL₂ hh (ha_supp 0) (ha_herm 0) 0
    have h1 := supp_deriv1_sq hL₁ hL₂ hh (ha_supp 1) (ha_herm 1) 1
    have hsum : G1 = (∑' k, modeFreqSq L₁ L₂ h k * ‖a 0 k‖ ^ 2) +
        (∑' k, modeFreqSq L₁ L₂ h k * ‖a 1 k‖ ^ 2) := by
      dsimp only [G1]; rw [Fin.sum_univ_two]
    dsimp only [u0, u1, vol] at hi h0 h1 ⊢
    rw [hsum, mul_add]; linarith
  have hf0_sq : ∫ x in periodicBox L₁ L₂ h, f0 x ^ 2 ≤ 2 * (vol * Y2) := by
    let u0 := fourierEval L₁ L₂ h
      (fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 0 (a 0)))
    let u1 := fourierEval L₁ L₂ h
      (fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 1 (a 1)))
    have hpt : ∀ x, f0 x ^ 2 ≤ 2 * (u0 x ^ 2 + u1 x ^ 2) := fun x ↦ by
      have hc : fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 2 w) =
          fun k ↦ ((-1 : ℝ) : ℂ) *
            (fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 0 (a 0)) +
              fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 1 (a 1))) k := by
        ext k; have hk := congrFun hdw_eq k
        simp only [fourierDerivCoeff_def, Pi.neg_apply, Pi.add_apply] at hk ⊢
        rw [hk]; push_cast; ring
      have heq : f0 x = -(u0 x + u1 x) := by
        dsimp only [f0, u0, u1]
        rw [hc, fourierEval_const_mul (-1) x,
          fourierEval_add (supp_l1 (supp_deriv L₁ L₂ h 0 (supp_deriv L₁ L₂ h 0 (ha_supp 0))))
            (supp_l1 (supp_deriv L₁ L₂ h 0 (supp_deriv L₁ L₂ h 1 (ha_supp 1)))) x]
        ring
      rw [heq]; nlinarith [sq_nonneg (u0 x - u1 x)]
    have hi0 : IntegrableOn (fun x ↦ u0 x ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous ((continuous_fourierEval
        (supp_l1 (supp_deriv L₁ L₂ h 0 (supp_deriv L₁ L₂ h 0 (ha_supp 0))))).pow 2)
    have hi1 : IntegrableOn (fun x ↦ u1 x ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous ((continuous_fourierEval
        (supp_l1 (supp_deriv L₁ L₂ h 0 (supp_deriv L₁ L₂ h 1 (ha_supp 1))))).pow 2)
    have hi01 : IntegrableOn (fun x ↦ u0 x ^ 2 + u1 x ^ 2) (periodicBox L₁ L₂ h) volume :=
      hi0.add hi1
    have hi01_2 : IntegrableOn (fun x ↦ 2 * (u0 x ^ 2 + u1 x ^ 2)) (periodicBox L₁ L₂ h) volume :=
      hi01.const_mul 2
    have hi := integral_mono (integrableOn_periodicBox_of_continuous (hf0_c.pow 2)) hi01_2 hpt
    rw [integral_const_mul, integral_add hi0 hi1] at hi
    simp only [Pi.pow_apply] at hi
    have h0 := supp_deriv2_sq hL₁ hL₂ hh (ha_supp 0) (ha_herm 0) 0 0
    have h1 := supp_deriv2_sq hL₁ hL₂ hh (ha_supp 1) (ha_herm 1) 1 0
    have hsum : Y2 = (∑' k, modeFreqSq L₁ L₂ h k ^ 2 * ‖a 0 k‖ ^ 2) +
        (∑' k, modeFreqSq L₁ L₂ h k ^ 2 * ‖a 1 k‖ ^ 2) := by
      dsimp only [Y2]; rw [Fin.sum_univ_two]
    dsimp only [u0, u1, vol] at hi h0 h1 ⊢
    rw [hsum, mul_add]; linarith
  have hg_sq : ∫ x in periodicBox L₁ L₂ h, g x ^ 2 ≤ vol * Y2 :=
    (supp_deriv2_sq hL₁ hL₂ hh (ha_supp i) (ha_herm i) r 2).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun m ↦ ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a m k‖ ^ 2)
        (fun _ _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
      hvol_nn)
  have hg1_sq : ∫ x in periodicBox L₁ L₂ h, g1 x ^ 2 ≤ vol * D3 :=
    (supp_deriv3_sq hL₁ hL₂ hh (ha_supp i) (ha_herm i) r 2 1).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun m ↦ ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖a m k‖ ^ 2)
        (fun _ _ ↦ tsum_nonneg fun _ ↦
          mul_nonneg (pow_nonneg (modeFreqSq_nonneg _) 3) (sq_nonneg _)) (Finset.mem_univ i))
      hvol_nn)
  have heq : (∫ x in periodicBox L₁ L₂ h, (Wf x * g x) ^ 2) =
      ∫ x in periodicBox L₁ L₂ h, Wf x ^ 2 * g x ^ 2 :=
    setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ mul_pow _ _ 2
  change ∫ x in periodicBox L₁ L₂ h, (Wf x * g x) ^ 2 ≤ _
  rw [heq]
  have hodd := integral_periodicBox_oddSq_mul_sq_le hL₁ hL₂ hh hW_c hdW_c hf0_c hg_c hg1_c
    (fun y ↦ fourierEval_odd_at_zero (baroclinicCoeff_odd ha_even) y)
    (fun x t ↦ hasDerivAt_fourierEval_axis 2 (supp_l1 hw_supp)
      (supp_l1 (supp_deriv L₁ L₂ h 2 hw_supp)) x t)
    (fun x t ↦ hasDerivAt_fourierEval_axis 0 (supp_l1 (supp_deriv L₁ L₂ h 2 hw_supp))
      (supp_l1 (supp_deriv L₁ L₂ h 0 (supp_deriv L₁ L₂ h 2 hw_supp))) x t)
    (fun x t ↦ hasDerivAt_fourierEval_axis 1
      (supp_l1 (supp_deriv L₁ L₂ h 2 (supp_deriv L₁ L₂ h r (ha_supp i))))
      (supp_l1 (supp_deriv L₁ L₂ h 1 (supp_deriv L₁ L₂ h 2 (supp_deriv L₁ L₂ h r (ha_supp i)))))
      x t)
    hdW_sq hf0_sq hg_sq hg1_sq
  have hr1 : Real.sqrt (2 * (vol * G1)) * Real.sqrt (2 * (vol * Y2)) =
      2 * vol * (Real.sqrt G1 * Real.sqrt Y2) := by
    rw [← mul_assoc 2 vol G1, ← mul_assoc 2 vol Y2]
    exact sqrt_factor_mul (by positivity)
  have hr2 : Real.sqrt (vol * Y2) * Real.sqrt (vol * D3) =
      vol * (Real.sqrt Y2 * Real.sqrt D3) := sqrt_factor_mul hvol_nn
  have hfac : (2 * h) * (L₁⁻¹ * (2 * (vol * G1)) +
        2 * Real.sqrt (2 * (vol * G1)) * Real.sqrt (2 * (vol * Y2))) *
        (L₂⁻¹ * (vol * Y2) + 2 * Real.sqrt (vol * Y2) * Real.sqrt (vol * D3)) =
      (4 * h * vol ^ 2) * (L₂⁻¹ * Y2 + 2 * Real.sqrt Y2 * Real.sqrt D3) *
        (L₁⁻¹ * G1 + 2 * Real.sqrt G1 * Real.sqrt Y2) := by
    have h1 : 2 * Real.sqrt (2 * (vol * G1)) * Real.sqrt (2 * (vol * Y2)) =
        2 * (2 * vol * (Real.sqrt G1 * Real.sqrt Y2)) := by rw [mul_assoc, hr1]
    have h2 : 2 * Real.sqrt (vol * Y2) * Real.sqrt (vol * D3) =
        2 * (vol * (Real.sqrt Y2 * Real.sqrt D3)) := by rw [mul_assoc, hr2]
    rw [h1, h2]; ring
  have ham := odd_bilinear_amgm (vol := vol) hh.le hL₂ hL₁ hη hG1_nn hY2_nn hD3_nn hG1_le
  rw [hfac] at hodd
  have hcoeff : 4 * h * vol ^ 2 * L₂⁻¹ * ((L₁⁻¹ + 1) * G1 + Y2) +
      32 * h ^ 2 * vol ^ 4 * C₁ / η * (L₁⁻¹ ^ 2 * G1 + 4 * Y2) = K3 * G1 + K4 * Y2 := by
    dsimp only [K3, K4]; ring
  rw [hcoeff] at ham
  exact hodd.trans ham

private lemma peStage4_term5_horiz_bound {L₁ L₂ h C₁ η : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hη : 0 < η)
    {N : ℕ} {a : Fin 2 → Mode3 → ℂ}
    (ha_supp : ∀ j k, k ∉ modeBox N → a j k = 0)
    (ha_herm : ∀ j k, a j (-k) = starRingEnd ℂ (a j k))
    (ha_even : ∀ j k, a j (modeVertReflect k) = a j k)
    (hdiv : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k = 0)
    (hG1_le : (∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2) ≤ C₁)
    (i : Fin 2) (r : Fin 3) (hr2 : r ≠ 2) :
    let vol : ℝ := boxVolume L₁ L₂ h
    let K1 : ℝ := 4 * h * vol ^ 2 * L₁⁻¹ * (L₂⁻¹ + 1) +
      32 * h ^ 2 * vol ^ 4 * C₁ / η * L₂⁻¹ ^ 2
    let K2 : ℝ := 4 * h * vol ^ 2 * L₁⁻¹ + 128 * h ^ 2 * vol ^ 4 * C₁ / η
    let G1 : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2
    let Y2 : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a j k‖ ^ 2
    let D3 : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖a j k‖ ^ 2
    ∫ x in periodicBox L₁ L₂ h,
        (fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r (baroclinicCoeff L₁ L₂ h a)) x *
          fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 2 (a i)) x) ^ 2 ≤
      η * D3 + (K1 * G1 + K2 * Y2) * Y2 := by
  intro vol K1 K2 G1 Y2 D3
  have hvol_nn : 0 ≤ vol := (boxVolume_pos hL₁ hL₂ hh).le
  have hG1_nn : 0 ≤ G1 := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _)
  have hY2_nn : 0 ≤ Y2 := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hD3_nn : 0 ≤ D3 := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (pow_nonneg (modeFreqSq_nonneg _) 3) (sq_nonneg _)
  let w : Mode3 → ℂ := baroclinicCoeff L₁ L₂ h a
  have hw_supp : ∀ k, k ∉ modeBox N → w k = 0 := fun k hk ↦ by
    dsimp only [w]; rw [baroclinicCoeff_def]; split_ifs
    · rfl
    · simp [ha_supp 0 k hk, ha_supp 1 k hk]
  have hdw_eq : fourierDerivCoeff L₁ L₂ h 2 w =
      -(fourierDerivCoeff L₁ L₂ h 0 (a 0) + fourierDerivCoeff L₁ L₂ h 1 (a 1)) :=
    baroclinic_deriv2_eq hh hdiv
  let wr := fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r w)
  let fr := fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 2 (fourierDerivCoeff L₁ L₂ h r w))
  let f0r := fourierEval L₁ L₂ h
    (fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 2 (fourierDerivCoeff L₁ L₂ h r w)))
  let g := fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 2 (a i))
  let g1 := fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 1 (fourierDerivCoeff L₁ L₂ h 2 (a i)))
  have hwr_c : Continuous wr := continuous_fourierEval (supp_l1 (supp_deriv L₁ L₂ h r hw_supp))
  have hfr_c : Continuous fr :=
    continuous_fourierEval (supp_l1 (supp_deriv L₁ L₂ h 2 (supp_deriv L₁ L₂ h r hw_supp)))
  have hf0r_c : Continuous f0r := continuous_fourierEval
    (supp_l1 (supp_deriv L₁ L₂ h 0 (supp_deriv L₁ L₂ h 2 (supp_deriv L₁ L₂ h r hw_supp))))
  have hg_c : Continuous g := continuous_fourierEval (supp_l1 (supp_deriv L₁ L₂ h 2 (ha_supp i)))
  have hg1_c : Continuous g1 :=
    continuous_fourierEval (supp_l1 (supp_deriv L₁ L₂ h 1 (supp_deriv L₁ L₂ h 2 (ha_supp i))))
  have hdwr_odd : ∀ k : Mode3,
      fourierDerivCoeff L₁ L₂ h r w (modeVertReflect k) =
        -fourierDerivCoeff L₁ L₂ h r w k := fun k ↦ by
    have hodd_w := baroclinicCoeff_odd (L₁ := L₁) (L₂ := L₂) (h := h) ha_even k
    have hmf : modeFreq L₁ L₂ h (modeVertReflect k) r = modeFreq L₁ L₂ h k r := by
      match r with
      | 0 => simp [modeFreq_def]
      | 1 => simp [modeFreq_def]
      | 2 => exact absurd rfl hr2
    simp only [fourierDerivCoeff_def, hmf, w, hodd_w]; ring
  have hfr_eq : fourierDerivCoeff L₁ L₂ h 2 (fourierDerivCoeff L₁ L₂ h r w) =
      fun k ↦ ((-1 : ℝ) : ℂ) *
        (fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h 0 (a 0)) +
          fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h 1 (a 1))) k := by
    ext k; have hk := congrFun hdw_eq k
    simp only [fourierDerivCoeff_def, Pi.neg_apply, Pi.add_apply] at hk ⊢
    push_cast
    linear_combination Complex.I * (modeFreq L₁ L₂ h k r : ℂ) * hk
  have hfr_sq : ∫ x in periodicBox L₁ L₂ h, fr x ^ 2 ≤ 2 * (vol * Y2) := by
    let u0 := fourierEval L₁ L₂ h
      (fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h 0 (a 0)))
    let u1 := fourierEval L₁ L₂ h
      (fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h 1 (a 1)))
    have hpt : ∀ x, fr x ^ 2 ≤ 2 * (u0 x ^ 2 + u1 x ^ 2) := fun x ↦ by
      have heq : fr x = -(u0 x + u1 x) := by
        dsimp only [fr, u0, u1]
        rw [hfr_eq, fourierEval_const_mul (-1) x,
          fourierEval_add (supp_l1 (supp_deriv L₁ L₂ h r (supp_deriv L₁ L₂ h 0 (ha_supp 0))))
            (supp_l1 (supp_deriv L₁ L₂ h r (supp_deriv L₁ L₂ h 1 (ha_supp 1)))) x]
        ring
      rw [heq]; nlinarith [sq_nonneg (u0 x - u1 x)]
    have hi0 : IntegrableOn (fun x ↦ u0 x ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous ((continuous_fourierEval
        (supp_l1 (supp_deriv L₁ L₂ h r (supp_deriv L₁ L₂ h 0 (ha_supp 0))))).pow 2)
    have hi1 : IntegrableOn (fun x ↦ u1 x ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous ((continuous_fourierEval
        (supp_l1 (supp_deriv L₁ L₂ h r (supp_deriv L₁ L₂ h 1 (ha_supp 1))))).pow 2)
    have hi01 : IntegrableOn (fun x ↦ u0 x ^ 2 + u1 x ^ 2) (periodicBox L₁ L₂ h) volume :=
      hi0.add hi1
    have hi01_2 : IntegrableOn (fun x ↦ 2 * (u0 x ^ 2 + u1 x ^ 2)) (periodicBox L₁ L₂ h) volume :=
      hi01.const_mul 2
    have hi := integral_mono (integrableOn_periodicBox_of_continuous (hfr_c.pow 2)) hi01_2 hpt
    rw [integral_const_mul, integral_add hi0 hi1] at hi
    simp only [Pi.pow_apply] at hi
    have h0 := supp_deriv2_sq hL₁ hL₂ hh (ha_supp 0) (ha_herm 0) 0 r
    have h1 := supp_deriv2_sq hL₁ hL₂ hh (ha_supp 1) (ha_herm 1) 1 r
    have hsum : Y2 = (∑' k, modeFreqSq L₁ L₂ h k ^ 2 * ‖a 0 k‖ ^ 2) +
        (∑' k, modeFreqSq L₁ L₂ h k ^ 2 * ‖a 1 k‖ ^ 2) := by
      dsimp only [Y2]; rw [Fin.sum_univ_two]
    dsimp only [u0, u1, vol] at hi h0 h1 ⊢
    rw [hsum, mul_add]; linarith
  have hf0r_sq : ∫ x in periodicBox L₁ L₂ h, f0r x ^ 2 ≤ 2 * (vol * D3) := by
    let u0 := fourierEval L₁ L₂ h
      (fourierDerivCoeff L₁ L₂ h 0
        (fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h 0 (a 0))))
    let u1 := fourierEval L₁ L₂ h
      (fourierDerivCoeff L₁ L₂ h 0
        (fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h 1 (a 1))))
    have hpt : ∀ x, f0r x ^ 2 ≤ 2 * (u0 x ^ 2 + u1 x ^ 2) := fun x ↦ by
      have hc : fourierDerivCoeff L₁ L₂ h 0
          (fourierDerivCoeff L₁ L₂ h 2 (fourierDerivCoeff L₁ L₂ h r w)) =
          fun k ↦ ((-1 : ℝ) : ℂ) *
            (fourierDerivCoeff L₁ L₂ h 0
                (fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h 0 (a 0))) +
              fourierDerivCoeff L₁ L₂ h 0
                (fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h 1 (a 1)))) k := by
        ext k; have hk := congrFun hfr_eq k
        simp only [fourierDerivCoeff_def, Pi.add_apply] at hk ⊢
        rw [hk]; push_cast; ring
      have heq : f0r x = -(u0 x + u1 x) := by
        dsimp only [f0r, u0, u1]
        rw [hc, fourierEval_const_mul (-1) x,
          fourierEval_add
            (supp_l1 (supp_deriv L₁ L₂ h 0 (supp_deriv L₁ L₂ h r
              (supp_deriv L₁ L₂ h 0 (ha_supp 0)))))
            (supp_l1 (supp_deriv L₁ L₂ h 0 (supp_deriv L₁ L₂ h r
              (supp_deriv L₁ L₂ h 1 (ha_supp 1)))))
            x]
        ring
      rw [heq]; nlinarith [sq_nonneg (u0 x - u1 x)]
    have hi0 : IntegrableOn (fun x ↦ u0 x ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous ((continuous_fourierEval
        (supp_l1 (supp_deriv L₁ L₂ h 0 (supp_deriv L₁ L₂ h r
          (supp_deriv L₁ L₂ h 0 (ha_supp 0)))))).pow 2)
    have hi1 : IntegrableOn (fun x ↦ u1 x ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous ((continuous_fourierEval
        (supp_l1 (supp_deriv L₁ L₂ h 0 (supp_deriv L₁ L₂ h r
          (supp_deriv L₁ L₂ h 1 (ha_supp 1)))))).pow 2)
    have hi01 : IntegrableOn (fun x ↦ u0 x ^ 2 + u1 x ^ 2) (periodicBox L₁ L₂ h) volume :=
      hi0.add hi1
    have hi01_2 : IntegrableOn (fun x ↦ 2 * (u0 x ^ 2 + u1 x ^ 2)) (periodicBox L₁ L₂ h) volume :=
      hi01.const_mul 2
    have hi := integral_mono (integrableOn_periodicBox_of_continuous (hf0r_c.pow 2)) hi01_2 hpt
    rw [integral_const_mul, integral_add hi0 hi1] at hi
    simp only [Pi.pow_apply] at hi
    have h0 := supp_deriv3_sq hL₁ hL₂ hh (ha_supp 0) (ha_herm 0) 0 r 0
    have h1 := supp_deriv3_sq hL₁ hL₂ hh (ha_supp 1) (ha_herm 1) 1 r 0
    have hsum : D3 = (∑' k, modeFreqSq L₁ L₂ h k ^ 3 * ‖a 0 k‖ ^ 2) +
        (∑' k, modeFreqSq L₁ L₂ h k ^ 3 * ‖a 1 k‖ ^ 2) := by
      dsimp only [D3]; rw [Fin.sum_univ_two]
    dsimp only [u0, u1, vol] at hi h0 h1 ⊢
    rw [hsum, mul_add]; linarith
  have hg_sq : ∫ x in periodicBox L₁ L₂ h, g x ^ 2 ≤ vol * G1 :=
    (supp_deriv1_sq hL₁ hL₂ hh (ha_supp i) (ha_herm i) 2).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun m ↦ ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a m k‖ ^ 2)
        (fun _ _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ i)) hvol_nn)
  have hg1_sq : ∫ x in periodicBox L₁ L₂ h, g1 x ^ 2 ≤ vol * Y2 :=
    (supp_deriv2_sq hL₁ hL₂ hh (ha_supp i) (ha_herm i) 2 1).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun m ↦ ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a m k‖ ^ 2)
        (fun _ _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
      hvol_nn)
  have heq : (∫ x in periodicBox L₁ L₂ h, (wr x * g x) ^ 2) =
      ∫ x in periodicBox L₁ L₂ h, wr x ^ 2 * g x ^ 2 :=
    setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ mul_pow _ _ 2
  change ∫ x in periodicBox L₁ L₂ h, (wr x * g x) ^ 2 ≤ _
  rw [heq]
  have hodd := integral_periodicBox_oddSq_mul_sq_le hL₁ hL₂ hh hwr_c hfr_c hf0r_c hg_c hg1_c
    (fun y ↦ fourierEval_odd_at_zero hdwr_odd y)
    (fun x t ↦ hasDerivAt_fourierEval_axis 2 (supp_l1 (supp_deriv L₁ L₂ h r hw_supp))
      (supp_l1 (supp_deriv L₁ L₂ h 2 (supp_deriv L₁ L₂ h r hw_supp))) x t)
    (fun x t ↦ hasDerivAt_fourierEval_axis 0
      (supp_l1 (supp_deriv L₁ L₂ h 2 (supp_deriv L₁ L₂ h r hw_supp)))
      (supp_l1 (supp_deriv L₁ L₂ h 0 (supp_deriv L₁ L₂ h 2 (supp_deriv L₁ L₂ h r hw_supp)))) x t)
    (fun x t ↦ hasDerivAt_fourierEval_axis 1 (supp_l1 (supp_deriv L₁ L₂ h 2 (ha_supp i)))
      (supp_l1 (supp_deriv L₁ L₂ h 1 (supp_deriv L₁ L₂ h 2 (ha_supp i)))) x t)
    hfr_sq hf0r_sq hg_sq hg1_sq
  have hr1 : Real.sqrt (2 * (vol * Y2)) * Real.sqrt (2 * (vol * D3)) =
      2 * vol * (Real.sqrt Y2 * Real.sqrt D3) := by
    rw [← mul_assoc 2 vol Y2, ← mul_assoc 2 vol D3]
    exact sqrt_factor_mul (by positivity)
  have hr2 : Real.sqrt (vol * G1) * Real.sqrt (vol * Y2) =
      vol * (Real.sqrt G1 * Real.sqrt Y2) := sqrt_factor_mul hvol_nn
  have hfac : (2 * h) * (L₁⁻¹ * (2 * (vol * Y2)) +
        2 * Real.sqrt (2 * (vol * Y2)) * Real.sqrt (2 * (vol * D3))) *
        (L₂⁻¹ * (vol * G1) + 2 * Real.sqrt (vol * G1) * Real.sqrt (vol * Y2)) =
      (4 * h * vol ^ 2) * (L₁⁻¹ * Y2 + 2 * Real.sqrt Y2 * Real.sqrt D3) *
        (L₂⁻¹ * G1 + 2 * Real.sqrt G1 * Real.sqrt Y2) := by
    have h1 : 2 * Real.sqrt (2 * (vol * Y2)) * Real.sqrt (2 * (vol * D3)) =
        2 * (2 * vol * (Real.sqrt Y2 * Real.sqrt D3)) := by rw [mul_assoc, hr1]
    have h2 : 2 * Real.sqrt (vol * G1) * Real.sqrt (vol * Y2) =
        2 * (vol * (Real.sqrt G1 * Real.sqrt Y2)) := by rw [mul_assoc, hr2]
    rw [h1, h2]; ring
  have ham := odd_bilinear_amgm (vol := vol) hh.le hL₁ hL₂ hη hG1_nn hY2_nn hD3_nn hG1_le
  rw [hfac] at hodd
  have hcoeff : 4 * h * vol ^ 2 * L₁⁻¹ * ((L₂⁻¹ + 1) * G1 + Y2) +
      32 * h ^ 2 * vol ^ 4 * C₁ / η * (L₂⁻¹ ^ 2 * G1 + 4 * Y2) = K1 * G1 + K2 * Y2 := by
    dsimp only [K1, K2]; ring
  rw [hcoeff] at ham
  exact hodd.trans ham

theorem peStage4_conv_h1_of_supp {ν₁ ν₂ ν₃ L₁ L₂ h M0 C₁ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {N : ℕ} {a : Fin 2 → Mode3 → ℂ}
    (ha_supp : ∀ j k, k ∉ modeBox N → a j k = 0)
    (ha_herm : ∀ j k, a j (-k) = starRingEnd ℂ (a j k))
    (ha_even : ∀ j k, a j (modeVertReflect k) = a j k)
    (hdiv : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k = 0)
    (hM0_le : (∑ j : Fin 2, ∑' k : Mode3, ‖a j k‖ ^ 2) ≤ M0)
    (hG1_le : (∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2) ≤ C₁) :
    let νmin : ℝ := min ν₁ (min ν₂ ν₃)
    let vol : ℝ := boxVolume L₁ L₂ h
    let η : ℝ := νmin ^ 2 * vol / 240
    let L6 : ℝ := Real.sqrt (loomisSixConst L₁ L₂ h)
    let K1 : ℝ := 4 * h * vol ^ 2 * L₁⁻¹ * (L₂⁻¹ + 1) +
      32 * h ^ 2 * vol ^ 4 * C₁ / η * L₂⁻¹ ^ 2
    let K2 : ℝ := 4 * h * vol ^ 2 * L₁⁻¹ + 128 * h ^ 2 * vol ^ 4 * C₁ / η
    let K3 : ℝ := 4 * h * vol ^ 2 * L₂⁻¹ * (L₁⁻¹ + 1) +
      32 * h ^ 2 * vol ^ 4 * C₁ / η * L₁⁻¹ ^ 2
    let K4 : ℝ := 4 * h * vol ^ 2 * L₂⁻¹ + 128 * h ^ 2 * vol ^ 4 * C₁ / η
    let G1 : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2
    let Y2 : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a j k‖ ^ 2
    let D3 : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖a j k‖ ^ 2
    (2 / νmin) * (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k *
        ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k‖ ^ 2) ≤
      (νmin / 2) * D3 +
        (12 / (νmin * vol)) *
          ((40 * L6 * vol ^ 2 * C₁) * G1 +
            (12 * sobolevConst L₁ L₂ h * vol * (M0 + 2 * C₁)) * Y2 +
            ((4 * K1 + 6 * K3) * G1 +
              (40 * L6 * vol ^ 2 + 12 * sobolevConst L₁ L₂ h * vol + 4 * K2 + 6 * K4) * Y2) *
              Y2) := by
  intro νmin vol η L6 K1 K2 K3 K4 G1 Y2 D3
  have hνmin : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hvol : 0 < vol := boxVolume_pos hL₁ hL₂ hh
  have hvol_nn : 0 ≤ vol := hvol.le
  have hη : 0 < η := by dsimp only [η]; positivity
  have hG1_nn : 0 ≤ G1 := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _)
  have hY2_nn : 0 ≤ Y2 := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hC₁_nn : 0 ≤ C₁ := hG1_nn.trans hG1_le
  have hM0_nn : 0 ≤ M0 := (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _).trans hM0_le
  let w : Mode3 → ℂ := baroclinicCoeff L₁ L₂ h a
  have hw_supp : ∀ k, k ∉ modeBox N → w k = 0 := fun k hk ↦ by
    dsimp only [w]; rw [baroclinicCoeff_def]; split_ifs
    · rfl
    · simp [ha_supp 0 k hk, ha_supp 1 k hk]
  have ha_summ : ∀ (s : ℕ) (j : Fin 2),
      Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h s k * ‖a j k‖ ^ 2 := fun s j ↦
    summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [ha_supp j k hk]
  have hdw_eq : fourierDerivCoeff L₁ L₂ h 2 w =
      -(fourierDerivCoeff L₁ L₂ h 0 (a 0) + fourierDerivCoeff L₁ L₂ h 1 (a 1)) :=
    baroclinic_deriv2_eq hh hdiv
  let V : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ := fun j ↦ fourierEval L₁ L₂ h (a j)
  let dV : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun j r ↦ fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r (a j))
  let d2V : Fin 2 → Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun j r s ↦ fourierEval L₁ L₂ h
      (fourierDerivCoeff L₁ L₂ h s (fourierDerivCoeff L₁ L₂ h r (a j)))
  let Wf : EuclideanSpace ℝ (Fin 3) → ℝ := fourierEval L₁ L₂ h w
  let dWf : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun r ↦ fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r w)
  have hV_c : ∀ j, Continuous (V j) := fun j ↦ continuous_fourierEval (supp_l1 (ha_supp j))
  have hdV_c : ∀ j r, Continuous (dV j r) := fun j r ↦
    continuous_fourierEval (supp_l1 (supp_deriv L₁ L₂ h r (ha_supp j)))
  have hd2V_c : ∀ j r s, Continuous (d2V j r s) := fun j r s ↦
    continuous_fourierEval (supp_l1 (supp_deriv L₁ L₂ h s (supp_deriv L₁ L₂ h r (ha_supp j))))
  have hW_c : Continuous Wf := continuous_fourierEval (supp_l1 hw_supp)
  have hdW_c : ∀ r, Continuous (dWf r) := fun r ↦
    continuous_fourierEval (supp_l1 (supp_deriv L₁ L₂ h r hw_supp))
  have hdVd : ∀ j r s x t,
      HasDerivAt (fun u ↦ dV j r (replaceCoord x s u)) (d2V j r s (replaceCoord x s t)) t :=
    fun j r s x t ↦ hasDerivAt_fourierEval_axis s
      (supp_l1 (supp_deriv L₁ L₂ h r (ha_supp j)))
      (supp_l1 (supp_deriv L₁ L₂ h s (supp_deriv L₁ L₂ h r (ha_supp j)))) x t
  have hdV_sq_le : ∀ j r, ∫ x in periodicBox L₁ L₂ h, dV j r x ^ 2 ≤ vol * G1 := fun j r ↦
    (supp_deriv1_sq hL₁ hL₂ hh (ha_supp j) (ha_herm j) r).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun m ↦ ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a m k‖ ^ 2)
        (fun _ _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ j)) hvol_nn)
  have hd2V_sq_le : ∀ j r s, ∫ x in periodicBox L₁ L₂ h, d2V j r s x ^ 2 ≤ vol * Y2 :=
    fun j r s ↦ (supp_deriv2_sq hL₁ hL₂ hh (ha_supp j) (ha_herm j) r s).trans
      (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun m ↦ ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a m k‖ ^ 2)
          (fun _ _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (Finset.mem_univ j)) hvol_nn)
  have hdV_h1 : ∀ j r,
      (∫ x in periodicBox L₁ L₂ h, dV j r x ^ 2) +
        (∫ x in periodicBox L₁ L₂ h, d2V j r 0 x ^ 2) +
        (∫ x in periodicBox L₁ L₂ h, d2V j r 1 x ^ 2) +
        (∫ x in periodicBox L₁ L₂ h, d2V j r 2 x ^ 2) ≤ vol * (G1 + Y2) := fun j r ↦ by
    have hsum_d2 : (∫ x in periodicBox L₁ L₂ h, d2V j r 0 x ^ 2) +
        (∫ x in periodicBox L₁ L₂ h, d2V j r 1 x ^ 2) +
        (∫ x in periodicBox L₁ L₂ h, d2V j r 2 x ^ 2) ≤ vol * Y2 := by
      have hs : ∀ s : Fin 3, Summable fun k : Mode3 ↦
          ‖fourierDerivCoeff L₁ L₂ h s (fourierDerivCoeff L₁ L₂ h r (a j)) k‖ ^ 2 := fun s ↦
        summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by
          simp [supp_deriv L₁ L₂ h s (supp_deriv L₁ L₂ h r (ha_supp j)) k hk]
      have h0 := setIntegral_periodicBox_fourierEval_sq hL₁ hL₂ hh
        (fourierDerivCoeff_herm 0 (fourierDerivCoeff_herm r (ha_herm j)))
        (supp_h2 L₁ L₂ h (supp_deriv L₁ L₂ h 0 (supp_deriv L₁ L₂ h r (ha_supp j))))
      have h1 := setIntegral_periodicBox_fourierEval_sq hL₁ hL₂ hh
        (fourierDerivCoeff_herm 1 (fourierDerivCoeff_herm r (ha_herm j)))
        (supp_h2 L₁ L₂ h (supp_deriv L₁ L₂ h 1 (supp_deriv L₁ L₂ h r (ha_supp j))))
      have h2 := setIntegral_periodicBox_fourierEval_sq hL₁ hL₂ hh
        (fourierDerivCoeff_herm 2 (fourierDerivCoeff_herm r (ha_herm j)))
        (supp_h2 L₁ L₂ h (supp_deriv L₁ L₂ h 2 (supp_deriv L₁ L₂ h r (ha_supp j))))
      have hadd : (∑' k, ‖fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h r (a j)) k‖ ^ 2) +
          (∑' k, ‖fourierDerivCoeff L₁ L₂ h 1 (fourierDerivCoeff L₁ L₂ h r (a j)) k‖ ^ 2) +
          (∑' k, ‖fourierDerivCoeff L₁ L₂ h 2 (fourierDerivCoeff L₁ L₂ h r (a j)) k‖ ^ 2) ≤
          ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a j k‖ ^ 2 := by
        rw [← (hs 0).tsum_add (hs 1), ← ((hs 0).add (hs 1)).tsum_add (hs 2)]
        refine Summable.tsum_le_tsum (fun k ↦ ?_) (((hs 0).add (hs 1)).add (hs 2))
          (summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [ha_supp j k hk])
        simp only [norm_fourierDerivCoeff, mul_pow, sq_abs]
        have hmr : modeFreq L₁ L₂ h k r ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
          rw [modeFreqSq_def]
          exact Finset.single_le_sum (fun m _ ↦ sq_nonneg (modeFreq L₁ L₂ h k m))
            (Finset.mem_univ r)
        have htot : modeFreq L₁ L₂ h k 0 ^ 2 + modeFreq L₁ L₂ h k 1 ^ 2 +
            modeFreq L₁ L₂ h k 2 ^ 2 = modeFreqSq L₁ L₂ h k := by
          rw [modeFreqSq_def, Fin.sum_univ_three]
        have hfact : modeFreq L₁ L₂ h k 0 ^ 2 * (modeFreq L₁ L₂ h k r ^ 2 * ‖a j k‖ ^ 2) +
            modeFreq L₁ L₂ h k 1 ^ 2 * (modeFreq L₁ L₂ h k r ^ 2 * ‖a j k‖ ^ 2) +
            modeFreq L₁ L₂ h k 2 ^ 2 * (modeFreq L₁ L₂ h k r ^ 2 * ‖a j k‖ ^ 2) =
            modeFreqSq L₁ L₂ h k * modeFreq L₁ L₂ h k r ^ 2 * ‖a j k‖ ^ 2 := by
          rw [← htot]; ring
        have hmul := mul_le_mul_of_nonneg_left hmr
          (modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k)
        have hsq : modeFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k = modeFreqSq L₁ L₂ h k ^ 2 :=
          (sq _).symm
        rw [hsq] at hmul
        have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg ‖a j k‖)
        linarith
      have hle_Y2 : (∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a j k‖ ^ 2) ≤ Y2 :=
        Finset.single_le_sum (f := fun m ↦ ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a m k‖ ^ 2)
          (fun _ _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (Finset.mem_univ j)
      have hcomb := mul_le_mul_of_nonneg_left (hadd.trans hle_Y2) hvol_nn
      dsimp only [d2V, vol] at hcomb ⊢
      rw [h0, h1, h2]; linarith
    linarith [hdV_sq_le j r]
  have hL4_prod : ∀ j₁ r₁ j₂ r₂,
      ∫ x in periodicBox L₁ L₂ h, (dV j₁ r₁ x * dV j₂ r₂ x) ^ 2 ≤
        2 * L6 * vol ^ 2 * (C₁ * G1 + Y2 * Y2) := fun j₁ r₁ j₂ r₂ ↦ by
    have h1 := integral_periodicBox_sq_mul_sq_of_h1 hL₁ hL₂ hh
      (mul_nonneg hvol_nn (add_nonneg hG1_nn hY2_nn))
      (mul_nonneg hvol_nn (add_nonneg hG1_nn hY2_nn))
      (hdV_c j₁ r₁) (hd2V_c j₁ r₁ 0) (hd2V_c j₁ r₁ 1) (hd2V_c j₁ r₁ 2)
      (hdV_c j₂ r₂) (hd2V_c j₂ r₂ 0) (hd2V_c j₂ r₂ 1) (hd2V_c j₂ r₂ 2)
      (hdVd j₁ r₁ 0) (hdVd j₁ r₁ 1) (hdVd j₁ r₁ 2)
      (hdVd j₂ r₂ 0) (hdVd j₂ r₂ 1) (hdVd j₂ r₂ 2)
      (hdV_h1 j₁ r₁) (hdV_h1 j₂ r₂)
    have hsq : (G1 + Y2) ^ 2 ≤ 2 * (C₁ * G1 + Y2 * Y2) := by
      have hG1sq : G1 ^ 2 ≤ C₁ * G1 := by nlinarith
      nlinarith [sq_nonneg (G1 - Y2)]
    have hL6_nn : 0 ≤ L6 := Real.sqrt_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ L6 * vol ^ 2 by positivity)
    dsimp only [L6] at hmul ⊢
    nlinarith
  have hLinf_prod : ∀ m i r s,
      ∫ x in periodicBox L₁ L₂ h, (V m x * d2V i r s x) ^ 2 ≤
        sobolevConst L₁ L₂ h * vol * ((M0 + 2 * C₁) * Y2 + Y2 * Y2) := fun m i r s ↦ by
    have hC := sobolevConst_nonneg L₁ L₂ h
    have hH2_m : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a m k‖ ^ 2) ≤ M0 + 2 * C₁ + Y2 := by
      have hs0 : Summable fun k : Mode3 ↦ ‖a m k‖ ^ 2 :=
        summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [ha_supp m k hk]
      have hs1 : Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k * ‖a m k‖ ^ 2 :=
        summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [ha_supp m k hk]
      have hs2 : Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k ^ 2 * ‖a m k‖ ^ 2 :=
        summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [ha_supp m k hk]
      have hexp : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a m k‖ ^ 2) =
          (∑' k : Mode3, ‖a m k‖ ^ 2) +
            2 * (∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a m k‖ ^ 2) +
            (∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a m k‖ ^ 2) := by
        rw [← tsum_mul_left, ← hs0.tsum_add (hs1.mul_left 2),
          ← (hs0.add (hs1.mul_left 2)).tsum_add hs2]
        refine tsum_congr fun k ↦ ?_; rw [modeWeight_def]; ring
      have hm0 : (∑' k : Mode3, ‖a m k‖ ^ 2) ≤ M0 :=
        (Finset.single_le_sum (f := fun j ↦ ∑' k : Mode3, ‖a j k‖ ^ 2)
          (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ m)).trans hM0_le
      have hm1 : (∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a m k‖ ^ 2) ≤ C₁ :=
        (Finset.single_le_sum (f := fun j ↦ ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2)
          (fun _ _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _))
          (Finset.mem_univ m)).trans hG1_le
      have hm2 : (∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a m k‖ ^ 2) ≤ Y2 :=
        Finset.single_le_sum (f := fun j ↦ ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a j k‖ ^ 2)
          (fun _ _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (Finset.mem_univ m)
      linarith
    have hpt : ∀ x, (V m x * d2V i r s x) ^ 2 ≤
        (sobolevConst L₁ L₂ h * (M0 + 2 * C₁ + Y2)) * d2V i r s x ^ 2 := fun x ↦ by
      rw [mul_pow]
      have hv := (sq_fourierEval_le_sobolevConst_mul hL₁ hL₂ hh (ha_summ 2 m) x).trans
        (mul_le_mul_of_nonneg_left hH2_m hC)
      exact mul_le_mul_of_nonneg_right hv (sq_nonneg _)
    have hid2 : IntegrableOn (fun x ↦ d2V i r s x ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous ((hd2V_c i r s).pow 2)
    have hi := integral_mono
      (integrableOn_periodicBox_of_continuous (((hV_c m).mul (hd2V_c i r s)).pow 2))
      (show IntegrableOn (fun x ↦ sobolevConst L₁ L₂ h * (M0 + 2 * C₁ + Y2) * d2V i r s x ^ 2)
        (periodicBox L₁ L₂ h) volume from hid2.const_mul _) hpt
    rw [integral_const_mul] at hi
    simp only [Pi.pow_apply, Pi.mul_apply] at hi
    have hm := mul_le_mul_of_nonneg_left (hd2V_sq_le i r s)
      (show 0 ≤ sobolevConst L₁ L₂ h * (M0 + 2 * C₁ + Y2) by positivity)
    have hring : sobolevConst L₁ L₂ h * (M0 + 2 * C₁ + Y2) * (vol * Y2) =
        sobolevConst L₁ L₂ h * vol * ((M0 + 2 * C₁) * Y2 + Y2 * Y2) := by ring
    linarith
  have hterm5_vert : ∀ i : Fin 2,
      ∫ x in periodicBox L₁ L₂ h, (dWf 2 x * dV i 2 x) ^ 2 ≤
        8 * L6 * vol ^ 2 * (C₁ * G1 + Y2 * Y2) := fun i ↦ by
    have hpt : ∀ x, (dWf 2 x * dV i 2 x) ^ 2 ≤
        2 * ((dV 0 0 x * dV i 2 x) ^ 2 + (dV 1 1 x * dV i 2 x) ^ 2) := fun x ↦ by
      have hneg : fourierDerivCoeff L₁ L₂ h 2 w =
          fun k ↦ ((-1 : ℝ) : ℂ) *
            (fourierDerivCoeff L₁ L₂ h 0 (a 0) + fourierDerivCoeff L₁ L₂ h 1 (a 1)) k := by
        ext k; have hk := congrFun hdw_eq k; simp only [Pi.neg_apply, Pi.add_apply] at hk ⊢
        rw [hk]; push_cast; ring
      have heq : dWf 2 x = -(dV 0 0 x + dV 1 1 x) := by
        dsimp only [dWf, dV]
        rw [hneg, fourierEval_const_mul (-1) x,
          fourierEval_add (supp_l1 (supp_deriv L₁ L₂ h 0 (ha_supp 0)))
            (supp_l1 (supp_deriv L₁ L₂ h 1 (ha_supp 1))) x]
        ring
      rw [heq]; nlinarith [sq_nonneg (dV 0 0 x * dV i 2 x - dV 1 1 x * dV i 2 x)]
    have hi0 : IntegrableOn (fun x ↦ (dV 0 0 x * dV i 2 x) ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous (((hdV_c 0 0).mul (hdV_c i 2)).pow 2)
    have hi1 : IntegrableOn (fun x ↦ (dV 1 1 x * dV i 2 x) ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous (((hdV_c 1 1).mul (hdV_c i 2)).pow 2)
    have hi01 : IntegrableOn (fun x ↦ (dV 0 0 x * dV i 2 x) ^ 2 + (dV 1 1 x * dV i 2 x) ^ 2)
        (periodicBox L₁ L₂ h) volume := hi0.add hi1
    have hi01_2 : IntegrableOn
        (fun x ↦ 2 * ((dV 0 0 x * dV i 2 x) ^ 2 + (dV 1 1 x * dV i 2 x) ^ 2))
        (periodicBox L₁ L₂ h) volume := hi01.const_mul 2
    have hi := integral_mono
      (integrableOn_periodicBox_of_continuous (((hdW_c 2).mul (hdV_c i 2)).pow 2)) hi01_2 hpt
    rw [integral_const_mul, integral_add hi0 hi1] at hi
    simp only [Pi.pow_apply, Pi.mul_apply] at hi
    linarith [hL4_prod 0 0 i 2, hL4_prod 1 1 i 2]
  have hcr_int_le : ∀ (i : Fin 2) (r : Fin 3),
      let cr : Mode3 → ℂ :=
        fourierDerivCoeff L₁ L₂ h r (convect3DCoeff L₁ L₂ h a w (a i))
      ∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h cr x ^ 2 ≤
        6 * (4 * L6 * vol ^ 2 * (C₁ * G1 + Y2 * Y2) +
          2 * sobolevConst L₁ L₂ h * vol * ((M0 + 2 * C₁) * Y2 + Y2 * Y2) +
          (∫ x in periodicBox L₁ L₂ h, (dWf r x * dV i 2 x) ^ 2) +
          (η * D3 + (K3 * G1 + K4 * Y2) * Y2)) := fun i r ↦ by
    intro cr
    obtain ⟨_, hcr2, hcr_pt⟩ :=
      fourierDerivCoeff_convect3DCoeff_props hL₁ hL₂ hh ha_herm (ha_summ 4) i r
    have hcr_c : Continuous (fourierEval L₁ L₂ h cr) :=
      continuous_fourierEval (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hcr2)
    have h6sq : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ,
        (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) ^ 2 ≤
          6 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 + a₅ ^ 2 + a₆ ^ 2) := fun a₁ a₂ a₃ a₄ a₅ a₆ ↦ by
      have h3 : ((a₁ + a₂) + (a₃ + a₄) + (a₅ + a₆)) ^ 2 ≤
          3 * ((a₁ + a₂) ^ 2 + (a₃ + a₄) ^ 2 + (a₅ + a₆) ^ 2) := by
        nlinarith [sq_nonneg ((a₁ + a₂) - (a₃ + a₄)), sq_nonneg ((a₃ + a₄) - (a₅ + a₆)),
          sq_nonneg ((a₅ + a₆) - (a₁ + a₂))]
      nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₃ - a₄), sq_nonneg (a₅ - a₆)]
    have hi1 : IntegrableOn (fun x ↦ (dV 0 r x * dV i 0 x) ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous (((hdV_c 0 r).mul (hdV_c i 0)).pow 2)
    have hi2 : IntegrableOn (fun x ↦ (V 0 x * d2V i 0 r x) ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous (((hV_c 0).mul (hd2V_c i 0 r)).pow 2)
    have hi3 : IntegrableOn (fun x ↦ (dV 1 r x * dV i 1 x) ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous (((hdV_c 1 r).mul (hdV_c i 1)).pow 2)
    have hi4 : IntegrableOn (fun x ↦ (V 1 x * d2V i 1 r x) ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous (((hV_c 1).mul (hd2V_c i 1 r)).pow 2)
    have hi5 : IntegrableOn (fun x ↦ (dWf r x * dV i 2 x) ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous (((hdW_c r).mul (hdV_c i 2)).pow 2)
    have hi6 : IntegrableOn (fun x ↦ (Wf x * d2V i 2 r x) ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous ((hW_c.mul (hd2V_c i 2 r)).pow 2)
    have hi12 : IntegrableOn (fun x ↦ (dV 0 r x * dV i 0 x) ^ 2 + (V 0 x * d2V i 0 r x) ^ 2)
        (periodicBox L₁ L₂ h) volume := hi1.add hi2
    have hi123 : IntegrableOn (fun x ↦ (dV 0 r x * dV i 0 x) ^ 2 + (V 0 x * d2V i 0 r x) ^ 2 +
        (dV 1 r x * dV i 1 x) ^ 2) (periodicBox L₁ L₂ h) volume := hi12.add hi3
    have hi1234 : IntegrableOn (fun x ↦ (dV 0 r x * dV i 0 x) ^ 2 + (V 0 x * d2V i 0 r x) ^ 2 +
        (dV 1 r x * dV i 1 x) ^ 2 + (V 1 x * d2V i 1 r x) ^ 2)
        (periodicBox L₁ L₂ h) volume := hi123.add hi4
    have hi12345 : IntegrableOn (fun x ↦ (dV 0 r x * dV i 0 x) ^ 2 + (V 0 x * d2V i 0 r x) ^ 2 +
        (dV 1 r x * dV i 1 x) ^ 2 + (V 1 x * d2V i 1 r x) ^ 2 + (dWf r x * dV i 2 x) ^ 2)
        (periodicBox L₁ L₂ h) volume := hi1234.add hi5
    have hi_all : IntegrableOn (fun x ↦ (dV 0 r x * dV i 0 x) ^ 2 + (V 0 x * d2V i 0 r x) ^ 2 +
        (dV 1 r x * dV i 1 x) ^ 2 + (V 1 x * d2V i 1 r x) ^ 2 + (dWf r x * dV i 2 x) ^ 2 +
        (Wf x * d2V i 2 r x) ^ 2) (periodicBox L₁ L₂ h) volume := hi12345.add hi6
    have hi_6 : IntegrableOn (fun x ↦ 6 * ((dV 0 r x * dV i 0 x) ^ 2 + (V 0 x * d2V i 0 r x) ^ 2 +
        (dV 1 r x * dV i 1 x) ^ 2 + (V 1 x * d2V i 1 r x) ^ 2 + (dWf r x * dV i 2 x) ^ 2 +
        (Wf x * d2V i 2 r x) ^ 2)) (periodicBox L₁ L₂ h) volume := hi_all.const_mul 6
    have hpt : ∀ x, fourierEval L₁ L₂ h cr x ^ 2 ≤
        6 * ((dV 0 r x * dV i 0 x) ^ 2 + (V 0 x * d2V i 0 r x) ^ 2 +
          (dV 1 r x * dV i 1 x) ^ 2 + (V 1 x * d2V i 1 r x) ^ 2 +
          (dWf r x * dV i 2 x) ^ 2 + (Wf x * d2V i 2 r x) ^ 2) := fun x ↦ by
      rw [hcr_pt x]; exact h6sq _ _ _ _ _ _
    have hint := integral_mono (integrableOn_periodicBox_of_continuous (hcr_c.pow 2)) hi_6 hpt
    rw [integral_const_mul, integral_add hi12345 hi6, integral_add hi1234 hi5,
      integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2] at hint
    simp only [Pi.pow_apply] at hint
    have hd2_symm : d2V i 2 r = d2V i r 2 := by
      ext x; dsimp only [d2V]; congr 1; ext k; simp only [fourierDerivCoeff_def]; ring
    have h6_le := peStage4_term6_bound hL₁ hL₂ hh hη ha_supp ha_herm ha_even hdiv hG1_le i r
    have h6_eq : (∫ x in periodicBox L₁ L₂ h, (Wf x * d2V i 2 r x) ^ 2) =
        ∫ x in periodicBox L₁ L₂ h,
          (fourierEval L₁ L₂ h (baroclinicCoeff L₁ L₂ h a) x *
            fourierEval L₁ L₂ h
              (fourierDerivCoeff L₁ L₂ h 2 (fourierDerivCoeff L₁ L₂ h r (a i))) x) ^ 2 := by
      rw [hd2_symm]
    rw [h6_eq] at hint
    change ∫ x in periodicBox L₁ L₂ h,
        (fourierEval L₁ L₂ h (baroclinicCoeff L₁ L₂ h a) x *
          fourierEval L₁ L₂ h
            (fourierDerivCoeff L₁ L₂ h 2 (fourierDerivCoeff L₁ L₂ h r (a i))) x) ^ 2 ≤
      η * D3 + (K3 * G1 + K4 * Y2) * Y2 at h6_le
    have h1_le := hL4_prod 0 r i 0
    have h2_le := hLinf_prod 0 i 0 r
    have h3_le := hL4_prod 1 r i 1
    have h4_le := hLinf_prod 1 i 1 r
    linarith
  have hparseval : ∀ i : Fin 2,
      vol * (∑' k : Mode3, modeFreqSq L₁ L₂ h k *
        ‖convect3DCoeff L₁ L₂ h a w (a i) k‖ ^ 2) =
      ∑ r : Fin 3, ∫ x in periodicBox L₁ L₂ h,
        fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r (convect3DCoeff L₁ L₂ h a w (a i))) x ^
          2 := fun i ↦ by
    have hr_eq : ∀ r : Fin 3,
        ∫ x in periodicBox L₁ L₂ h,
          fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r (convect3DCoeff L₁ L₂ h a w (a i))) x ^
            2 =
          vol * ∑' k : Mode3,
            modeFreq L₁ L₂ h k r ^ 2 * ‖convect3DCoeff L₁ L₂ h a w (a i) k‖ ^ 2 := fun r ↦ by
      obtain ⟨hherm, hh2, _⟩ :=
        fourierDerivCoeff_convect3DCoeff_props hL₁ hL₂ hh ha_herm (ha_summ 4) i r
      rw [setIntegral_periodicBox_fourierEval_sq hL₁ hL₂ hh hherm hh2]
      congr 1; refine tsum_congr fun k ↦ ?_
      rw [norm_fourierDerivCoeff, mul_pow, sq_abs]
    have hs_r : ∀ r : Fin 3, Summable fun k : Mode3 ↦
        modeFreq L₁ L₂ h k r ^ 2 * ‖convect3DCoeff L₁ L₂ h a w (a i) k‖ ^ 2 := fun r ↦ by
      obtain ⟨_, hh2, _⟩ :=
        fourierDerivCoeff_convect3DCoeff_props hL₁ hL₂ hh ha_herm (ha_summ 4) i r
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun k ↦ ?_) hh2
      have hge := modeWeight_ge_one (L₁ := L₁) (L₂ := L₂) (h := h) 2 k
      rw [norm_fourierDerivCoeff, mul_pow, sq_abs]
      have hnn : 0 ≤ modeFreq L₁ L₂ h k r ^ 2 * ‖convect3DCoeff L₁ L₂ h a w (a i) k‖ ^ 2 := by
        positivity
      nlinarith [hge, hnn]
    simp_rw [hr_eq, ← Finset.mul_sum, Fin.sum_univ_three]
    congr 1
    rw [← (hs_r 0).tsum_add (hs_r 1), ← ((hs_r 0).add (hs_r 1)).tsum_add (hs_r 2)]
    refine tsum_congr fun k ↦ ?_
    rw [modeFreqSq_def, Fin.sum_univ_three]; ring
  have hsum_i : ∀ i : Fin 2,
      vol * (∑' k : Mode3, modeFreqSq L₁ L₂ h k *
        ‖convect3DCoeff L₁ L₂ h a w (a i) k‖ ^ 2) ≤
      6 * (20 * L6 * vol ^ 2 * C₁ * G1 +
        6 * sobolevConst L₁ L₂ h * vol * (M0 + 2 * C₁) * Y2 +
        ((2 * K1 + 3 * K3) * G1 +
          (20 * L6 * vol ^ 2 + 6 * sobolevConst L₁ L₂ h * vol + 2 * K2 + 3 * K4) * Y2) * Y2 +
        5 * η * D3) := fun i ↦ by
    rw [hparseval i, Fin.sum_univ_three]
    have h0 := hcr_int_le i 0
    have h1 := hcr_int_le i 1
    have h2 := hcr_int_le i 2
    have ht50 := peStage4_term5_horiz_bound hL₁ hL₂ hh hη ha_supp ha_herm ha_even hdiv hG1_le i 0
      (by decide)
    have ht51 := peStage4_term5_horiz_bound hL₁ hL₂ hh hη ha_supp ha_herm ha_even hdiv hG1_le i 1
      (by decide)
    change ∫ x in periodicBox L₁ L₂ h, (dWf 0 x * dV i 2 x) ^ 2 ≤
      η * D3 + (K1 * G1 + K2 * Y2) * Y2 at ht50
    change ∫ x in periodicBox L₁ L₂ h, (dWf 1 x * dV i 2 x) ^ 2 ≤
      η * D3 + (K1 * G1 + K2 * Y2) * Y2 at ht51
    have ht52 := hterm5_vert i
    have hcomb :
        6 * (4 * L6 * vol ^ 2 * (C₁ * G1 + Y2 * Y2) +
          2 * sobolevConst L₁ L₂ h * vol * ((M0 + 2 * C₁) * Y2 + Y2 * Y2) +
          (η * D3 + (K1 * G1 + K2 * Y2) * Y2) + (η * D3 + (K3 * G1 + K4 * Y2) * Y2)) +
        6 * (4 * L6 * vol ^ 2 * (C₁ * G1 + Y2 * Y2) +
          2 * sobolevConst L₁ L₂ h * vol * ((M0 + 2 * C₁) * Y2 + Y2 * Y2) +
          (η * D3 + (K1 * G1 + K2 * Y2) * Y2) + (η * D3 + (K3 * G1 + K4 * Y2) * Y2)) +
        6 * (4 * L6 * vol ^ 2 * (C₁ * G1 + Y2 * Y2) +
          2 * sobolevConst L₁ L₂ h * vol * ((M0 + 2 * C₁) * Y2 + Y2 * Y2) +
          (8 * L6 * vol ^ 2 * (C₁ * G1 + Y2 * Y2)) + (η * D3 + (K3 * G1 + K4 * Y2) * Y2)) =
        6 * (20 * L6 * vol ^ 2 * C₁ * G1 +
          6 * sobolevConst L₁ L₂ h * vol * (M0 + 2 * C₁) * Y2 +
          ((2 * K1 + 3 * K3) * G1 +
            (20 * L6 * vol ^ 2 + 6 * sobolevConst L₁ L₂ h * vol + 2 * K2 + 3 * K4) * Y2) * Y2 +
          5 * η * D3) := by ring
    linarith [h0, h1, h2, ht50, ht51, ht52, hcomb]
  have hsum_tot : vol * (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k *
      ‖convect3DCoeff L₁ L₂ h a w (a i) k‖ ^ 2) ≤
      6 * (40 * L6 * vol ^ 2 * C₁ * G1 +
        12 * sobolevConst L₁ L₂ h * vol * (M0 + 2 * C₁) * Y2 +
        ((4 * K1 + 6 * K3) * G1 +
          (40 * L6 * vol ^ 2 + 12 * sobolevConst L₁ L₂ h * vol + 4 * K2 + 6 * K4) * Y2) * Y2 +
        10 * η * D3) := by
    rw [Fin.sum_univ_two, mul_add]
    have h2x :
        6 * (20 * L6 * vol ^ 2 * C₁ * G1 +
          6 * sobolevConst L₁ L₂ h * vol * (M0 + 2 * C₁) * Y2 +
          ((2 * K1 + 3 * K3) * G1 +
            (20 * L6 * vol ^ 2 + 6 * sobolevConst L₁ L₂ h * vol + 2 * K2 + 3 * K4) * Y2) * Y2 +
          5 * η * D3) +
        6 * (20 * L6 * vol ^ 2 * C₁ * G1 +
          6 * sobolevConst L₁ L₂ h * vol * (M0 + 2 * C₁) * Y2 +
          ((2 * K1 + 3 * K3) * G1 +
            (20 * L6 * vol ^ 2 + 6 * sobolevConst L₁ L₂ h * vol + 2 * K2 + 3 * K4) * Y2) * Y2 +
          5 * η * D3) =
        6 * (40 * L6 * vol ^ 2 * C₁ * G1 +
          12 * sobolevConst L₁ L₂ h * vol * (M0 + 2 * C₁) * Y2 +
          ((4 * K1 + 6 * K3) * G1 +
            (40 * L6 * vol ^ 2 + 12 * sobolevConst L₁ L₂ h * vol + 4 * K2 + 6 * K4) * Y2) * Y2 +
          10 * η * D3) := by ring
    linarith [hsum_i 0, hsum_i 1, h2x]
  have hscale := mul_le_mul_of_nonneg_left hsum_tot (show 0 ≤ 2 / (νmin * vol) by positivity)
  have hlhs : 2 / (νmin * vol) * (vol * (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k *
      ‖convect3DCoeff L₁ L₂ h a w (a i) k‖ ^ 2)) =
      (2 / νmin) * (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k *
        ‖convect3DCoeff L₁ L₂ h a w (a i) k‖ ^ 2) := by
    field_simp [hνmin.ne', hvol.ne']
  have heta : 2 / (νmin * vol) * (6 * (10 * η * D3)) = (νmin / 2) * D3 := by
    dsimp only [η]; field_simp [hνmin.ne', hvol.ne']; ring
  have hrhs : 2 / (νmin * vol) * (6 * (40 * L6 * vol ^ 2 * C₁ * G1 +
      12 * sobolevConst L₁ L₂ h * vol * (M0 + 2 * C₁) * Y2 +
      ((4 * K1 + 6 * K3) * G1 +
        (40 * L6 * vol ^ 2 + 12 * sobolevConst L₁ L₂ h * vol + 4 * K2 + 6 * K4) * Y2) * Y2 +
      10 * η * D3)) =
      (νmin / 2) * D3 +
        (12 / (νmin * vol)) *
          ((40 * L6 * vol ^ 2 * C₁) * G1 +
            (12 * sobolevConst L₁ L₂ h * vol * (M0 + 2 * C₁)) * Y2 +
            ((4 * K1 + 6 * K3) * G1 +
              (40 * L6 * vol ^ 2 + 12 * sobolevConst L₁ L₂ h * vol + 4 * K2 + 6 * K4) * Y2) *
              Y2) := by
    calc _ = 2 / (νmin * vol) * (6 * (10 * η * D3)) +
            (12 / (νmin * vol)) *
              ((40 * L6 * vol ^ 2 * C₁) * G1 +
                (12 * sobolevConst L₁ L₂ h * vol * (M0 + 2 * C₁)) * Y2 +
                ((4 * K1 + 6 * K3) * G1 +
                  (40 * L6 * vol ^ 2 + 12 * sobolevConst L₁ L₂ h * vol + 4 * K2 + 6 * K4) * Y2) *
                  Y2) := by ring
      _ = _ := by rw [heta]
  rw [hlhs, hrhs] at hscale
  exact hscale

end Stage4H2

end TauCeti.PDE

end

end
