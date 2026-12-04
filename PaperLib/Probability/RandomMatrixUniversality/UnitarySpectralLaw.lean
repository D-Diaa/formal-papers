module

public import PaperLib.Probability.RandomMatrixUniversality.UnitaryWeylIntegration
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Spectral Density, Polar Haar Factorization, and Rational Independence

Derives from the Weyl integration formula (`UnitaryWeylIntegration`):
1. The induced symmetrized and Weyl-chamber spectral eigenvalue probability measures
   `spectralDensityMeasure d f` and `spectralChamberDensityMeasure d f` associated with a
   unitarily invariant density `f : SkewHermCoord d → ℝ`.
2. The polar Haar factorization `map_skewHermPolarMap_prod_spectralDensityMeasure` and
   `map_skewHermPolarMap_prod_spectralChamberDensityMeasure`, independence and marginal laws of
   eigenvector frames and eigenvalues (`indepFun_fst_snd_haarProdSpectralDensity`,
   `indepFun_fst_snd_haarProdSpectralChamberDensity`), and the eigenvalue law
   `map_skewHermIncreasingEigenvalues_withDensity`.
3. Almost sure `ℚ`-linear independence of eigenvalues under Lebesgue measure and any
   absolutely continuous spectral law (`ae_linearIndependent_rat_volume`,
   `ae_linearIndependent_rat_spectralDensityMeasure`,
   `ae_linearIndependent_rat_spectralChamberDensityMeasure`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix Pointwise

namespace ProbabilityTheory

/-- Induced spectral probability density on `Fin d → ℝ` associated with a unitarily invariant
density `f : SkewHermCoord d → ℝ`:
`ρ(ω) = weylUnitaryConst d * f(ω, 0) * ∏_{i < j} (ω_j - ω_i)^2`. -/
def spectralDensity (d : ℕ) (f : SkewHermCoord d → ℝ) (ω : Fin d → ℝ) : ℝ :=
  weylUnitaryConst d * f (ω, 0) *
    ∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2

/-- Definitional expansion of `ProbabilityTheory.spectralDensity`. -/
theorem spectralDensity_def (d : ℕ) (f : SkewHermCoord d → ℝ) (ω : Fin d → ℝ) :
    spectralDensity d f ω = weylUnitaryConst d * f (ω, 0) *
      ∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2 := (rfl)

/-- Nonnegativity of `spectralDensity d f` when `f` is nonnegative. -/
theorem spectralDensity_nonneg {d : ℕ} {f : SkewHermCoord d → ℝ} (hf : ∀ c, 0 ≤ f c)
    (ω : Fin d → ℝ) : 0 ≤ spectralDensity d f ω :=
  mul_nonneg (mul_nonneg (weylUnitaryConst_pos d).le (hf _))
    (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)

/-- Measurability of `spectralDensity d f` for measurable `f`. -/
theorem measurable_spectralDensity {d : ℕ} {f : SkewHermCoord d → ℝ} (hf : Measurable f) :
    Measurable (spectralDensity d f) :=
  (measurable_const.mul (hf.comp (measurable_id.prodMk measurable_const))).mul
    (continuous_finsetProd _ fun p _ ↦
      ((continuous_apply p.1.2).sub (continuous_apply p.1.1)).pow 2).measurable

/-- Symmetrized spectral eigenvalue probability measure on `Fin d → ℝ` associated with `f`. -/
def spectralDensityMeasure (d : ℕ) (f : SkewHermCoord d → ℝ) : Measure (Fin d → ℝ) :=
  volume.withDensity (fun ω ↦ ENNReal.ofReal (spectralDensity d f ω))

/-- Definitional expansion of `ProbabilityTheory.spectralDensityMeasure`. -/
theorem spectralDensityMeasure_def (d : ℕ) (f : SkewHermCoord d → ℝ) :
    spectralDensityMeasure d f =
      volume.withDensity (fun ω ↦ ENNReal.ofReal (spectralDensity d f ω)) := (rfl)

/-- Ordered Weyl-chamber spectral eigenvalue probability measure on `Fin d → ℝ` associated with
`f`. -/
def spectralChamberDensityMeasure (d : ℕ) (f : SkewHermCoord d → ℝ) : Measure (Fin d → ℝ) :=
  (d.factorial : ℝ≥0∞) • (spectralDensityMeasure d f).restrict (unitaryWeylChamber d)

/-- Definitional expansion of `ProbabilityTheory.spectralChamberDensityMeasure`. -/
theorem spectralChamberDensityMeasure_def (d : ℕ) (f : SkewHermCoord d → ℝ) :
    spectralChamberDensityMeasure d f =
      (d.factorial : ℝ≥0∞) • (spectralDensityMeasure d f).restrict (unitaryWeylChamber d) :=
  (rfl)

/-- Polar reconstruction map `(P, ω) ↦ coordOfSkewHerm (P * i diag(ω) * Pᴴ)`. -/
def skewHermPolarMap {d : ℕ} (Pω : Matrix.unitaryGroup (Fin d) ℂ × (Fin d → ℝ)) :
    SkewHermCoord d :=
  adSkewCLM Pω.1 (Pω.2, 0)

/-- Definitional expansion of `ProbabilityTheory.skewHermPolarMap`. -/
theorem skewHermPolarMap_def {d : ℕ} (Pω : Matrix.unitaryGroup (Fin d) ℂ × (Fin d → ℝ)) :
    skewHermPolarMap Pω = adSkewCLM Pω.1 (Pω.2, 0) := (rfl)

/-- Matrix-conjugation form of `skewHermPolarMap`. -/
@[simp]
theorem skewHermPolarMap_eq_coordOfSkewHerm {d : ℕ}
    (P : Matrix.unitaryGroup (Fin d) ℂ) (ω : Fin d → ℝ) :
    skewHermPolarMap (P, ω) =
      coordOfSkewHerm (P.1 * Matrix.diagonal (fun i ↦ (ω i : ℂ) * Complex.I) * P.1ᴴ) := by
  rw [skewHermPolarMap_def, adSkewCLM_def, skewHermOfCoord_pair_zero]

/-- Continuity of `skewHermPolarMap`. -/
@[continuity, fun_prop]
theorem continuous_skewHermPolarMap (d : ℕ) : Continuous (skewHermPolarMap (d := d)) := by
  rw [show (skewHermPolarMap (d := d)) = fun Pω ↦
      (fun i : Fin d ↦
        ((Pω.1.1 * Matrix.diagonal (fun j ↦ (Pω.2 j : ℂ) * Complex.I) * Pω.1.1ᴴ) i i).im,
       fun q : {ij : Fin d × Fin d // ij.1 < ij.2} ↦
        (Pω.1.1 * Matrix.diagonal (fun j ↦ (Pω.2 j : ℂ) * Complex.I) * Pω.1.1ᴴ) q.1.1 q.1.2) by
    funext ⟨P, ω⟩; rw [skewHermPolarMap_eq_coordOfSkewHerm, coordOfSkewHerm_def]]
  have hP : Continuous (fun Pω : Matrix.unitaryGroup (Fin d) ℂ × (Fin d → ℝ) ↦ Pω.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hdiag : Continuous (fun Pω : Matrix.unitaryGroup (Fin d) ℂ × (Fin d → ℝ) ↦
      Matrix.diagonal (fun j ↦ (Pω.2 j : ℂ) * Complex.I)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      by_cases hij : i = j
      · subst hij
        exact ((Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)).mul
          (continuous_const : Continuous fun _ :
            Matrix.unitaryGroup (Fin d) ℂ × (Fin d → ℝ) ↦ Complex.I)).congr
          fun Pω ↦ (Matrix.diagonal_apply_eq (fun j ↦ (Pω.2 j : ℂ) * Complex.I) i).symm
      · exact continuous_const.congr fun Pω ↦ (Matrix.diagonal_apply_ne _ hij).symm
  have hmat := (hP.mul hdiag).mul (continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hP)))
  exact (continuous_pi fun i ↦ Complex.continuous_im.comp
      ((continuous_apply i).comp ((continuous_apply i).comp hmat))).prodMk
    (continuous_pi fun q : {ij : Fin d × Fin d // ij.1 < ij.2} ↦
      (continuous_apply q.1.2).comp ((continuous_apply q.1.1).comp hmat))

private lemma ofReal_spectralDensity_eq {d : ℕ} {f : SkewHermCoord d → ℝ}
    (hf_nn : ∀ c, 0 ≤ f c) (ω : Fin d → ℝ) :
    ENNReal.ofReal (spectralDensity d f ω) =
      ENNReal.ofReal (weylUnitaryConst d) * (ENNReal.ofReal (f (ω, 0)) *
        ENNReal.ofReal (∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2)) := by
  rw [spectralDensity_def, ENNReal.ofReal_mul (mul_nonneg (weylUnitaryConst_pos d).le (hf_nn _)),
    ENNReal.ofReal_mul (weylUnitaryConst_pos d).le, mul_assoc]

private lemma integrable_of_integral_eq_one {d : ℕ} {f : SkewHermCoord d → ℝ}
    (hf_int : ∫ c, f c ∂volume = 1) : Integrable f volume := by
  by_contra hno; rw [integral_undef hno] at hf_int; exact zero_ne_one hf_int

private lemma setLIntegral_spectralDensity_mul {d : ℕ} {f : SkewHermCoord d → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ c, 0 ≤ f c) {S : Set (Fin d → ℝ)}
    {h : (Fin d → ℝ) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω in S, ENNReal.ofReal (spectralDensity d f ω) * h ω ∂volume =
      ENNReal.ofReal (weylUnitaryConst d) *
        ∫⁻ ω in S, (h ω * ENNReal.ofReal (f (ω, 0))) * ENNReal.ofReal
          (∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2) ∂volume := by
  rw [show (fun ω ↦ ENNReal.ofReal (spectralDensity d f ω) * h ω) =
      fun ω ↦ ENNReal.ofReal (weylUnitaryConst d) *
        ((h ω * ENNReal.ofReal (f (ω, 0))) * ENNReal.ofReal
          (∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2)) by
    funext ω; rw [ofReal_spectralDensity_eq hf_nn]; ring]
  exact lintegral_const_mul (ENNReal.ofReal (weylUnitaryConst d))
    ((hh.mul (ENNReal.continuous_ofReal.measurable.comp
        (hf_meas.comp (measurable_id.prodMk measurable_const)))).mul
      (ENNReal.continuous_ofReal.measurable.comp (continuous_finsetProd _
        fun (p : {ij : Fin d × Fin d // ij.1 < ij.2}) _ ↦
          ((continuous_apply p.1.2).sub (continuous_apply p.1.1)).pow 2).measurable))

private lemma lintegral_spectralDensityMeasure_mul {d : ℕ} {f : SkewHermCoord d → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ c, 0 ≤ f c)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d), f (adSkewCLM U c) = f c)
    {h : SkewHermCoord d → ℝ≥0∞} (hh : Measurable h)
    (hh_inv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d),
      h (adSkewCLM U c) = h c) :
    ∫⁻ ω, h (ω, 0) ∂(spectralDensityMeasure d f) =
      ∫⁻ c, h c * ENNReal.ofReal (f c) ∂volume := by
  have hd_meas : Measurable (fun ω ↦ ENNReal.ofReal (spectralDensity d f ω)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_spectralDensity hf_meas)
  have h0 : Measurable (fun ω : Fin d → ℝ ↦ h (ω, 0)) :=
    hh.comp (measurable_id.prodMk measurable_const)
  rw [spectralDensityMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hd_meas h0]
  have hrew := setLIntegral_spectralDensity_mul hf_meas hf_nn (S := Set.univ) h0
  simp only [Measure.restrict_univ] at hrew
  change ∫⁻ ω, ENNReal.ofReal (spectralDensity d f ω) * h (ω, 0) ∂volume = _
  rw [hrew, ← weylIntegration_lintegral (g := fun c ↦ h c * ENNReal.ofReal (f c))
      (hh.mul (ENNReal.continuous_ofReal.measurable.comp hf_meas))
      (fun U c ↦ by rw [hh_inv, hinv])]

private lemma lintegral_spectralChamberDensityMeasure_mul {d : ℕ} {f : SkewHermCoord d → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ c, 0 ≤ f c)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d), f (adSkewCLM U c) = f c)
    {h : SkewHermCoord d → ℝ≥0∞} (hh : Measurable h)
    (hh_inv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d),
      h (adSkewCLM U c) = h c) :
    ∫⁻ ω, h (ω, 0) ∂(spectralChamberDensityMeasure d f) =
      ∫⁻ c, h c * ENNReal.ofReal (f c) ∂volume := by
  have hd_meas : Measurable (fun ω ↦ ENNReal.ofReal (spectralDensity d f ω)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_spectralDensity hf_meas)
  have h0 : Measurable (fun ω : Fin d → ℝ ↦ h (ω, 0)) :=
    hh.comp (measurable_id.prodMk measurable_const)
  rw [spectralChamberDensityMeasure_def, lintegral_smul_measure, smul_eq_mul,
    spectralDensityMeasure_def, setLIntegral_withDensity_eq_setLIntegral_mul _ hd_meas h0
      (isOpen_unitaryWeylChamber d).measurableSet]
  change (d.factorial : ℝ≥0∞) * ∫⁻ ω in unitaryWeylChamber d,
      ENNReal.ofReal (spectralDensity d f ω) * h (ω, 0) ∂volume = _
  rw [setLIntegral_spectralDensity_mul hf_meas hf_nn h0, ofReal_weylUnitaryConst,
    weylUnitaryConstENN_def]
  have hf_pos : (0 : ℝ≥0∞) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  calc _ = ((d.factorial : ℝ≥0∞) * (d.factorial : ℝ≥0∞)⁻¹) *
          (cayleyComplexJacIntegral d * (weylComplexHaarFiberConst d)⁻¹ *
            ∫⁻ ω in unitaryWeylChamber d, (h (ω, 0) * ENNReal.ofReal (f (ω, 0))) *
              ENNReal.ofReal (∏ p : {ij : Fin d × Fin d // ij.1 < ij.2},
                (ω p.1.2 - ω p.1.1) ^ 2) ∂volume) := by ring
    _ = _ := by
        rw [ENNReal.mul_inv_cancel hf_pos.ne' (ENNReal.natCast_ne_top _), one_mul]
        exact (weylIntegration_chamber_lintegral (g := fun c ↦ h c * ENNReal.ofReal (f c))
          (hh.mul (ENNReal.continuous_ofReal.measurable.comp hf_meas))
          (fun U c ↦ by rw [hh_inv, hinv])).symm

/-- `spectralDensityMeasure d f` is a probability measure whenever `f` is a nonnegative
measurable unitarily invariant probability density on `SkewHermCoord d`. -/
theorem isProbabilityMeasure_spectralDensityMeasure {d : ℕ} {f : SkewHermCoord d → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ c, 0 ≤ f c)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d), f (adSkewCLM U c) = f c)
    (hf_int : ∫ c, f c ∂volume = 1) :
    IsProbabilityMeasure (spectralDensityMeasure d f) := by
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_spectralDensityMeasure_mul hf_meas hf_nn hinv measurable_const
    (fun _ _ ↦ rfl)]
  simp_rw [one_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hf_int)
    (ae_of_all _ hf_nn), hf_int, ENNReal.ofReal_one]

/-- `spectralChamberDensityMeasure d f` is a probability measure whenever `f` is a nonnegative
measurable unitarily invariant probability density on `SkewHermCoord d`. -/
theorem isProbabilityMeasure_spectralChamberDensityMeasure {d : ℕ} {f : SkewHermCoord d → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ c, 0 ≤ f c)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d), f (adSkewCLM U c) = f c)
    (hf_int : ∫ c, f c ∂volume = 1) :
    IsProbabilityMeasure (spectralChamberDensityMeasure d f) := by
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_spectralChamberDensityMeasure_mul hf_meas hf_nn hinv
    measurable_const (fun _ _ ↦ rfl)]
  simp_rw [one_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hf_int)
    (ae_of_all _ hf_nn), hf_int, ENNReal.ofReal_one]

/-- Under `spectralDensityMeasure d f`, almost every eigenvalue vector has distinct coordinates.
-/
theorem spectralDensityMeasure_not_injective_eq_zero (d : ℕ) (f : SkewHermCoord d → ℝ) :
    spectralDensityMeasure d f {ω : Fin d → ℝ | ¬ Function.Injective ω} = 0 := by
  rw [spectralDensityMeasure_def]
  exact withDensity_absolutelyContinuous _ _ (volume_not_injective_fin_eq_zero d)

private lemma measurePreserving_adSkewCLM_volume {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    MeasurePreserving (adSkewCLM U) volume volume := by
  have : (volume : Measure (SkewHermCoord d)).IsAddHaarMeasure :=
    isAddHaarMeasure_skewHermCoord d
  refine ⟨(adSkewCLM U).continuous.measurable, ?_⟩
  ext s hs; rw [Measure.map_apply (adSkewCLM U).continuous.measurable hs]
  have himg : adSkewCLM U '' (adSkewCLM U ⁻¹' s) = s := by
    ext y; exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hy ↦ ⟨adSkewCLM U⁻¹ y, by simpa using hy,
      adSkewCLM_apply_inv U y⟩⟩
  have hchg := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (SkewHermCoord d)) ((adSkewCLM U).continuous.measurable hs)
    (fun x _ ↦ (adSkewCLM U).hasFDerivAt.hasFDerivWithinAt)
    (fun a _ b _ h ↦ by have := congr_arg (adSkewCLM U⁻¹) h; simpa using this) (fun _ ↦ 1)
  rw [himg] at hchg; simp only [abs_det_adSkewCLM, ENNReal.ofReal_one, one_mul,
    setLIntegral_one] at hchg; exact hchg.symm

private lemma continuous_adSkew_uncurry (d : ℕ) :
    Continuous (fun p : Matrix.unitaryGroup (Fin d) ℂ × SkewHermCoord d ↦ adSkewCLM p.1 p.2) := by
  rw [show (fun p : Matrix.unitaryGroup (Fin d) ℂ × SkewHermCoord d ↦ adSkewCLM p.1 p.2) =
      fun p ↦ adSkewCLM (p.1⁻¹)⁻¹ p.2 from funext fun p ↦ by rw [inv_inv]]
  exact (continuous_adSkew_inv_uncurry d).comp (continuous_fst.inv.prodMk continuous_snd)

private lemma lintegral_haar_prod_avg {d : ℕ} {f : SkewHermCoord d → ℝ}
    (hf_meas : Measurable f) (hinv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d),
      f (adSkewCLM U c) = f c) {h : SkewHermCoord d → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ c, (∫⁻ P : Matrix.unitaryGroup (Fin d) ℂ, h (adSkewCLM P c)
        ∂(Matrix.UnitaryGroup.haarProbMeasure d)) * ENNReal.ofReal (f c) ∂volume =
      ∫⁻ c, ENNReal.ofReal (f c) * h c ∂volume := by
  have hact_swap : Measurable (fun p : SkewHermCoord d × Matrix.unitaryGroup (Fin d) ℂ ↦
      h (adSkewCLM p.2 p.1)) :=
    hh.comp ((continuous_adSkew_uncurry d).comp continuous_swap).measurable
  calc ∫⁻ c, (∫⁻ P : Matrix.unitaryGroup (Fin d) ℂ, h (adSkewCLM P c)
          ∂(Matrix.UnitaryGroup.haarProbMeasure d)) * ENNReal.ofReal (f c) ∂volume
      = ∫⁻ c, ∫⁻ P, h (adSkewCLM P c) * ENNReal.ofReal (f c)
          ∂(Matrix.UnitaryGroup.haarProbMeasure d) ∂volume := lintegral_congr fun c ↦
        (lintegral_mul_const _ (hact_swap.comp (measurable_const.prodMk measurable_id))).symm
    _ = ∫⁻ P, ∫⁻ c, h (adSkewCLM P c) * ENNReal.ofReal (f c) ∂volume
          ∂(Matrix.UnitaryGroup.haarProbMeasure d) := lintegral_lintegral_swap
        (hact_swap.mul ((ENNReal.continuous_ofReal.measurable.comp hf_meas).comp
          measurable_fst)).aemeasurable
    _ = ∫⁻ _P : Matrix.unitaryGroup (Fin d) ℂ, ∫⁻ c, h c * ENNReal.ofReal (f c) ∂volume
          ∂(Matrix.UnitaryGroup.haarProbMeasure d) := lintegral_congr fun P ↦ by
        rw [show (fun c ↦ h (adSkewCLM P c) * ENNReal.ofReal (f c)) =
            fun c ↦ h (adSkewCLM P c) * ENNReal.ofReal (f (adSkewCLM P c)) from
          funext fun c ↦ by rw [hinv]]
        exact (measurePreserving_adSkewCLM_volume P).lintegral_comp
          (hh.mul (ENNReal.continuous_ofReal.measurable.comp hf_meas))
    _ = _ := by
        rw [lintegral_const, measure_univ, mul_one]; exact lintegral_congr fun c ↦ mul_comm _ _

private lemma map_skewHermPolarMap_prod_aux {d : ℕ} {f : SkewHermCoord d → ℝ}
    (hf_meas : Measurable f)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d), f (adSkewCLM U c) = f c)
    {ν : Measure (Fin d → ℝ)} [SFinite ν]
    (hν : ∀ (h_avg : SkewHermCoord d → ℝ≥0∞), Measurable h_avg →
      (∀ U c, h_avg (adSkewCLM U c) = h_avg c) →
      (∫⁻ ω, h_avg (ω, 0) ∂ν) = ∫⁻ c, h_avg c * ENNReal.ofReal (f c) ∂volume) :
    ((Matrix.UnitaryGroup.haarProbMeasure d).prod ν).map skewHermPolarMap =
      volume.withDensity (fun c ↦ ENNReal.ofReal (f c)) := by
  ext s hs
  rw [Measure.map_apply (continuous_skewHermPolarMap d).measurable hs, withDensity_apply _ hs,
    ← lintegral_indicator_one ((continuous_skewHermPolarMap d).measurable hs)]
  let h : SkewHermCoord d → ℝ≥0∞ := s.indicator (fun _ ↦ 1)
  have hind_meas : Measurable h := measurable_const.indicator hs
  rw [show (skewHermPolarMap ⁻¹' s).indicator
        (1 : Matrix.unitaryGroup (Fin d) ℂ × (Fin d → ℝ) → ℝ≥0∞) = h ∘ skewHermPolarMap from
      funext fun p ↦ by
        change (skewHermPolarMap ⁻¹' s).indicator (fun _ ↦ 1) p = h (skewHermPolarMap p)
        by_cases hp : skewHermPolarMap p ∈ s
        · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hp)]
          change 1 = s.indicator (fun _ ↦ 1) (skewHermPolarMap p); rw [Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem (show p ∉ skewHermPolarMap ⁻¹' s from hp)]
          change 0 = s.indicator (fun _ ↦ 1) (skewHermPolarMap p)
          rw [Set.indicator_of_notMem hp],
    lintegral_prod_symm _
      (hind_meas.comp (continuous_skewHermPolarMap d).measurable).aemeasurable]
  let h_avg : SkewHermCoord d → ℝ≥0∞ := fun c ↦
    ∫⁻ P : Matrix.unitaryGroup (Fin d) ℂ, h (adSkewCLM P c)
      ∂(Matrix.UnitaryGroup.haarProbMeasure d)
  have havg_meas : Measurable h_avg :=
    (show Measurable (Function.uncurry fun P c ↦ h (adSkewCLM P c)) from
      hind_meas.comp (continuous_adSkew_uncurry d).measurable).lintegral_prod_left
  change ∫⁻ ω, h_avg (ω, 0) ∂ν = _
  rw [hν h_avg havg_meas (fun U c ↦ by
        dsimp only [h_avg]
        rw [show (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦ h (adSkewCLM P (adSkewCLM U c))) =
            fun P ↦ h (adSkewCLM (P * U) c) from funext fun P ↦ by rw [adSkewCLM_mul]]
        exact lintegral_mul_right_eq_self (fun P ↦ h (adSkewCLM P c)) U),
    lintegral_haar_prod_avg hf_meas hinv hind_meas, ← lintegral_indicator hs]
  refine lintegral_congr fun c ↦ ?_; by_cases hc : c ∈ s <;> simp [h, hc]

/-- **Polar Haar Factorization (Symmetrized Form)**:
Pushing forward `(haarProbMeasure d).prod (spectralDensityMeasure d f)` along `skewHermPolarMap`
reproduces the unitarily invariant matrix law `volume.withDensity (ofReal ∘ f)`. -/
theorem map_skewHermPolarMap_prod_spectralDensityMeasure {d : ℕ} {f : SkewHermCoord d → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ c, 0 ≤ f c)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d),
      f (adSkewCLM U c) = f c) :
    ((Matrix.UnitaryGroup.haarProbMeasure d).prod (spectralDensityMeasure d f)).map
        skewHermPolarMap =
      volume.withDensity (fun c ↦ ENNReal.ofReal (f c)) :=
  have : SFinite (spectralDensityMeasure d f) := by
    rw [spectralDensityMeasure_def]; infer_instance
  map_skewHermPolarMap_prod_aux hf_meas hinv fun _ hh hh_inv ↦
    lintegral_spectralDensityMeasure_mul hf_meas hf_nn hinv hh hh_inv

/-- **Polar Haar Factorization (Ordered Chamber Form)**:
Pushing forward `(haarProbMeasure d).prod (spectralChamberDensityMeasure d f)` along
`skewHermPolarMap` also reproduces `volume.withDensity (ofReal ∘ f)`. -/
theorem map_skewHermPolarMap_prod_spectralChamberDensityMeasure {d : ℕ}
    {f : SkewHermCoord d → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ c, 0 ≤ f c)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d),
      f (adSkewCLM U c) = f c) :
    ((Matrix.UnitaryGroup.haarProbMeasure d).prod (spectralChamberDensityMeasure d f)).map
        skewHermPolarMap =
      volume.withDensity (fun c ↦ ENNReal.ofReal (f c)) :=
  have : SFinite (spectralChamberDensityMeasure d f) := by
    rw [spectralChamberDensityMeasure_def, spectralDensityMeasure_def]; infer_instance
  map_skewHermPolarMap_prod_aux hf_meas hinv fun _ hh hh_inv ↦
    lintegral_spectralChamberDensityMeasure_mul hf_meas hf_nn hinv hh hh_inv

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun Prod.fst Prod.snd (μ.prod ν) ∧
      (μ.prod ν).map Prod.fst = μ ∧ (μ.prod ν).map Prod.snd = ν := by
  refine ⟨?_, by simp [Measure.map_fst_prod], by simp [Measure.map_snd_prod]⟩
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
  rw [show Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t from rfl,
    show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set β) by ext ⟨_, _⟩; simp,
    show Prod.snd ⁻¹' t = (Set.univ : Set α) ×ˢ t by ext ⟨_, _⟩; simp,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]; simp [measure_univ]

/-- Independence and marginal laws of `(P, ω)` under the polar product measure
`(haarProbMeasure d).prod (spectralDensityMeasure d f)`. -/
theorem indepFun_fst_snd_haarProdSpectralDensity {d : ℕ} {f : SkewHermCoord d → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ c, 0 ≤ f c)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d), f (adSkewCLM U c) = f c)
    (hf_int : ∫ c, f c ∂volume = 1) :
    let P := (Matrix.UnitaryGroup.haarProbMeasure d).prod (spectralDensityMeasure d f)
    IndepFun Prod.fst Prod.snd P ∧ P.map Prod.fst = Matrix.UnitaryGroup.haarProbMeasure d ∧
      P.map Prod.snd = spectralDensityMeasure d f :=
  have : IsProbabilityMeasure (spectralDensityMeasure d f) :=
    isProbabilityMeasure_spectralDensityMeasure hf_meas hf_nn hinv hf_int
  indepFun_fst_snd_prod (Matrix.UnitaryGroup.haarProbMeasure d) (spectralDensityMeasure d f)

/-- Independence and marginal laws of `(P, ω)` under the ordered chamber polar product measure
`(haarProbMeasure d).prod (spectralChamberDensityMeasure d f)`. -/
theorem indepFun_fst_snd_haarProdSpectralChamberDensity {d : ℕ} {f : SkewHermCoord d → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ c, 0 ≤ f c)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d), f (adSkewCLM U c) = f c)
    (hf_int : ∫ c, f c ∂volume = 1) :
    let P := (Matrix.UnitaryGroup.haarProbMeasure d).prod (spectralChamberDensityMeasure d f)
    IndepFun Prod.fst Prod.snd P ∧ P.map Prod.fst = Matrix.UnitaryGroup.haarProbMeasure d ∧
      P.map Prod.snd = spectralChamberDensityMeasure d f :=
  have : IsProbabilityMeasure (spectralChamberDensityMeasure d f) :=
    isProbabilityMeasure_spectralChamberDensityMeasure hf_meas hf_nn hinv hf_int
  indepFun_fst_snd_prod (Matrix.UnitaryGroup.haarProbMeasure d)
    (spectralChamberDensityMeasure d f)

/-- Under `volume.withDensity (ofReal ∘ f)`, the nondecreasing eigenvalues
`skewHermIncreasingEigenvalues (skewHermOfCoord c) ...` have distribution
`spectralChamberDensityMeasure d f`. -/
theorem map_skewHermIncreasingEigenvalues_withDensity {d : ℕ} {f : SkewHermCoord d → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ c, 0 ≤ f c)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d),
      f (adSkewCLM U c) = f c) :
    (volume.withDensity (fun c ↦ ENNReal.ofReal (f c))).map
        (fun c ↦ skewHermIncreasingEigenvalues (skewHermOfCoord c)
          (skewHermOfCoord_conjTranspose c)) =
      spectralChamberDensityMeasure d f := by
  rw [← map_skewHermPolarMap_prod_spectralChamberDensityMeasure hf_meas hf_nn hinv]
  have : SFinite (spectralChamberDensityMeasure d f) := by
    rw [spectralChamberDensityMeasure_def, spectralDensityMeasure_def]; infer_instance
  rw [Measure.map_map (continuous_skewHermIncreasingEigenvalues d).measurable
    (continuous_skewHermPolarMap d).measurable]
  ext s hs
  rw [Measure.map_apply ((continuous_skewHermIncreasingEigenvalues d).measurable.comp
    (continuous_skewHermPolarMap d).measurable) hs]
  have heig_polar (P : Matrix.unitaryGroup (Fin d) ℂ) {ω : Fin d → ℝ}
      (hω : ω ∈ unitaryWeylChamber d) :
      skewHermIncreasingEigenvalues (skewHermOfCoord (skewHermPolarMap (P, ω)))
        (skewHermOfCoord_conjTranspose _) = ω := by
    have h1 := skewHermIncreasingEigenvalues_conj
      (Matrix.diagonal fun i ↦ (ω i : ℂ) * Complex.I) (isSkewHermitian_diagonal_I ω) P
    rw [skewHermIncreasingEigenvalues_diagonal (mem_unitaryWeylChamber_iff.mp hω).monotone] at h1
    refine Eq.trans ?_ h1
    congr 1; rw [skewHermPolarMap_eq_coordOfSkewHerm, skewHermOfCoord_coordOfSkewHerm]
    exact conj_unitary_skewHerm (isSkewHermitian_diagonal_I ω) P
  have hpre : ((fun c ↦ skewHermIncreasingEigenvalues (skewHermOfCoord c)
        (skewHermOfCoord_conjTranspose c)) ∘ skewHermPolarMap) ⁻¹' s ∩
      (Set.univ ×ˢ unitaryWeylChamber d) = Set.univ ×ˢ (s ∩ unitaryWeylChamber d) := by
    ext ⟨P, ω⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, Set.mem_prod,
      Set.mem_univ, true_and]
    exact ⟨fun ⟨hmem, hω⟩ ↦ ⟨by rwa [heig_polar P hω] at hmem, hω⟩,
      fun ⟨hmem, hω⟩ ↦ ⟨by rwa [heig_polar P hω], hω⟩⟩
  have hfull : ((Matrix.UnitaryGroup.haarProbMeasure d).prod
      (spectralChamberDensityMeasure d f)) (Set.univ ×ˢ unitaryWeylChamber d)ᶜ = 0 := by
    rw [show (Set.univ ×ˢ unitaryWeylChamber d :
          Set (Matrix.unitaryGroup (Fin d) ℂ × (Fin d → ℝ)))ᶜ =
        Set.univ ×ˢ (unitaryWeylChamber d)ᶜ by ext ⟨_, _⟩; simp,
      Measure.prod_prod, spectralChamberDensityMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply (isOpen_unitaryWeylChamber d).measurableSet.compl]; simp
  rw [← measure_inter_add_sdiff _
      (MeasurableSet.univ.prod (isOpen_unitaryWeylChamber d).measurableSet),
    measure_mono_null (Set.sdiff_subset_compl _ _) hfull, add_zero, hpre, Measure.prod_prod,
    measure_univ, one_mul, spectralChamberDensityMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply (hs.inter (isOpen_unitaryWeylChamber d).measurableSet),
    Set.inter_assoc, Set.inter_self, ← Measure.restrict_apply hs]; rfl

/-- Lebesgue almost every vector `ω : Fin d → ℝ` is `ℚ`-linearly independent. -/
theorem ae_linearIndependent_rat_volume (d : ℕ) :
    ∀ᵐ ω : Fin d → ℝ ∂volume, LinearIndependent ℚ ω := by
  rw [ae_iff]
  have hsub : {ω : Fin d → ℝ | ¬ LinearIndependent ℚ ω} ⊆ ⋃ n : {n : Fin d → ℤ // n ≠ 0},
      {ω : Fin d → ℝ | ∑ i : Fin d, (n.1 i : ℝ) * ω i = 0} := fun ω hω ↦ by
    change ¬ LinearIndependent ℚ ω at hω
    rw [Fintype.not_linearIndependent_iff] at hω; obtain ⟨c, hsum, i₀, hi₀⟩ := hω
    let D : ℕ := ∏ i : Fin d, (c i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (c i).pos
    let n : Fin d → ℤ := fun i ↦ (c i).num * ((D / (c i).den : ℕ) : ℤ)
    have hni : n i₀ ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hi₀) (Int.natCast_ne_zero.mpr
      (Nat.div_pos (Nat.le_of_dvd hD_pos (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)))
        (c i₀).pos).ne')
    refine Set.mem_iUnion.mpr ⟨⟨n, fun h0 ↦ hni (congr_fun h0 i₀)⟩, ?_⟩
    have hcd (i : Fin d) : (n i : ℝ) = (D : ℝ) * (c i : ℝ) := by
      have hdvd : (c i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hden_ne : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
      exact_mod_cast mul_right_cancel₀ hden_ne <| by
        calc (n i : ℚ) * ((c i).den : ℚ)
            = (c i).num * ((((D / (c i).den : ℕ) * (c i).den : ℕ) : ℚ)) := by
              simp only [n, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_assoc]
          _ = (c i).num * (D : ℚ) := by rw [Nat.div_mul_cancel hdvd]
          _ = ((D : ℚ) * c i) * ((c i).den : ℚ) := by
              rw [mul_assoc (D : ℚ), Rat.mul_den_eq_num, mul_comm]
    change ∑ i : Fin d, (n i : ℝ) * ω i = 0
    simp_rw [hcd, mul_assoc, ← Finset.mul_sum, show ∑ i, (c i : ℝ) * ω i = 0 by
      simpa [Rat.smul_def] using hsum, mul_zero]
  refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
  let L : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun ω ↦ ∑ i : Fin d, (n.1 i : ℝ) * ω i
      map_add' := fun x y ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
  have hker : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, n.1 i₀ ≠ 0 := by
      by_contra h; push Not at h; exact n.2 (funext h)
    have hmem : (fun i : Fin d ↦ if i = i₀ then (1 : ℝ) else 0) ∈ LinearMap.ker L := by
      rw [htop]; exact Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    change ∑ i : Fin d, (n.1 i : ℝ) * (if i = i₀ then (1 : ℝ) else 0) = 0 at hmem
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hmem
    exact hi₀ (Int.cast_eq_zero.mp hmem)
  rw [show {ω : Fin d → ℝ | ∑ i : Fin d, (n.1 i : ℝ) * ω i = 0} =
      (LinearMap.ker L : Set (Fin d → ℝ)) by ext ω; exact (LinearMap.mem_ker (f := L)).symm]
  exact Measure.addHaar_submodule volume (LinearMap.ker L) hker

/-- Any measure on `Fin d → ℝ` absolutely continuous with respect to Lebesgue measure `volume`
gives full measure to `ℚ`-linearly independent eigenvalue tuples. -/
theorem ae_linearIndependent_rat_of_absolutelyContinuous {d : ℕ} {ν : Measure (Fin d → ℝ)}
    (hν : ν ≪ volume) : ∀ᵐ ω : Fin d → ℝ ∂ν, LinearIndependent ℚ ω :=
  hν.ae_le (ae_linearIndependent_rat_volume d)

/-- Under `spectralDensityMeasure d f`, almost every eigenvalue tuple `ω : Fin d → ℝ` is
`ℚ`-linearly independent. -/
theorem ae_linearIndependent_rat_spectralDensityMeasure (d : ℕ) (f : SkewHermCoord d → ℝ) :
    ∀ᵐ ω : Fin d → ℝ ∂(spectralDensityMeasure d f), LinearIndependent ℚ ω :=
  ae_linearIndependent_rat_of_absolutelyContinuous
    (by rw [spectralDensityMeasure_def]; exact withDensity_absolutelyContinuous _ _)

/-- Under `spectralChamberDensityMeasure d f`, almost every eigenvalue tuple `ω : Fin d → ℝ` is
`ℚ`-linearly independent. -/
theorem ae_linearIndependent_rat_spectralChamberDensityMeasure (d : ℕ)
    (f : SkewHermCoord d → ℝ) :
    ∀ᵐ ω : Fin d → ℝ ∂(spectralChamberDensityMeasure d f), LinearIndependent ℚ ω :=
  ae_linearIndependent_rat_of_absolutelyContinuous <| fun s hs ↦ by
    rw [spectralChamberDensityMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply' (isOpen_unitaryWeylChamber d).measurableSet,
      spectralDensityMeasure_def,
      withDensity_absolutelyContinuous _ _ (measure_mono_null Set.inter_subset_left hs), mul_zero]

end ProbabilityTheory
