module

public import PaperLib.Analysis.Fourier.QuaternionFourD.Basic
import Mathlib.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Four-Dimensional Two-Sided QFT: Plancherel, Polarization, and Inversion

This module constructs the unitary `L²` extension `Quaternion.twoSidedQFT4DL2` of the
four-dimensional two-sided Quaternionic Fourier Transform on
`WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))`, establishes Plancherel's
theorem and the real polarization identity on `L¹ ∩ L²`, and proves almost-everywhere and
continuous pointwise Fourier inversion.

## Main declarations

* `Quaternion.twoSidedQFT4DL2`: unitary `L²` extension as an `ℝ`-linear isometry equivalence
  `Lp ℍ 2 volume ≃ₗᵢ[ℝ] Lp ℍ 2 volume`.
* `Quaternion.norm_twoSidedQFT4DL2`, `Quaternion.twoSidedQFT4DL2_symm_twoSidedQFT4DL2`,
  `Quaternion.coeFn_twoSidedQFT4D_toLp`: `L²` norm preservation, inversion, and agreement with
  `Quaternion.twoSidedQFT4D` on `L¹ ∩ L²`.
* `Quaternion.eLpNorm_twoSidedQFT4D_two_eq`, `Quaternion.memLp_twoSidedQFT4D_two`,
  `Quaternion.integral_norm_twoSidedQFT4D_sq`, `Quaternion.quatL2Inner_twoSidedQFT4D_re`:
  Plancherel's theorem (`eLpNorm` and integral forms) and real polarization on `L¹ ∩ L²`.
* `Quaternion.twoSidedQFT4DInv_twoSidedQFT4D_ae`,
  `Quaternion.twoSidedQFT4DInv_twoSidedQFT4D_of_continuous`:
  almost-everywhere and continuous pointwise `L¹` inversion for `Quaternion.twoSidedQFT4D`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped Quaternion FourierTransform InnerProductSpace RealInnerProductSpace SchwartzMap ENNReal

namespace Quaternion

private abbrev E4 := WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))

private lemma eq_of_split4D_eq {p q : ℍ} (hP : splitPlusCLM p = splitPlusCLM q)
    (hM : splitMinusCLM p = splitMinusCLM q) : p = q := by
  apply splitEquiv.injective; apply WithLp.ofLp_injective 2; ext <;> simp [splitEquiv_apply, hP, hM]

private lemma finrank_e4 : Module.finrank ℝ E4 = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).finrank_eq,
    Module.finrank_prod, finrank_euclideanSpace_fin]

private lemma integral_norm_sq_eq_lp_norm_sq4D {E : Type*} [NormedAddCommGroup E]
    (f : Lp E 2 (volume : Measure E4)) : ∫ x, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
  have h1 : ‖f‖ = (∫ x, ‖f x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_rpow, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ by positivity)
      ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable]
    congr 2; refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
  rw [h1, integral_congr_ae (Eventually.of_forall fun x ↦ Real.rpow_two ‖f x‖),
    ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]; norm_num

private lemma splitCLM_compLp_recombine_add4D (S : ℍ →L[ℝ] ℂ)
    (a b c : Lp ℂ 2 (volume : Measure E4))
    (hpt : ∀ᵐ x ∂volume, S ((a x : ℍ) * basisPlus) + S ((b x : ℍ) * basisMinus) = c x) :
    S.compLp (recombinePlusCLM.compLp a + recombineMinusCLM.compLp b) = c := by
  ext1
  filter_upwards [S.coeFn_compLp (recombinePlusCLM.compLp a + recombineMinusCLM.compLp b),
    Lp.coeFn_add (recombinePlusCLM.compLp a) (recombineMinusCLM.compLp b),
    recombinePlusCLM.coeFn_compLp a, recombineMinusCLM.coeFn_compLp b, hpt]
    with x hs hadd hrP hrM hc
  rw [hs, hadd, Pi.add_apply, hrP, hrM, map_add, recombinePlusCLM_apply,
    recombineMinusCLM_apply, hc]

private lemma splitPlusCLM_coeComplex_mul_basisPlus4D (z : ℂ) :
    splitPlusCLM ((z : ℍ) * basisPlus) = z := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  rw [basisPlus_def]; apply Complex.ext <;> simp <;> field_simp [hne] <;> rw [hs] <;> ring

private lemma splitPlusCLM_coeComplex_mul_basisMinus4D (z : ℂ) :
    splitPlusCLM ((z : ℍ) * basisMinus) = 0 := by
  rw [basisMinus_def]; apply Complex.ext <;> simp

private lemma splitMinusCLM_coeComplex_mul_basisPlus4D (z : ℂ) :
    splitMinusCLM ((z : ℍ) * basisPlus) = 0 := by
  rw [basisPlus_def]; apply Complex.ext <;> simp

private lemma splitMinusCLM_coeComplex_mul_basisMinus4D (z : ℂ) :
    splitMinusCLM ((z : ℍ) * basisMinus) = z := by
  rw [basisMinus_def]; apply Complex.ext <;> simp

private noncomputable def splitLpEquiv4D :
    Lp ℍ 2 (volume : Measure E4) ≃ₗᵢ[ℝ]
      WithLp 2 (Lp ℂ 2 (volume : Measure E4) × Lp ℂ 2 (volume : Measure E4)) where
  toFun f := WithLp.toLp 2 (splitPlusCLM.compLp f, splitMinusCLM.compLp f)
  invFun p := recombinePlusCLM.compLp p.fst + recombineMinusCLM.compLp p.snd
  map_add' f g := WithLp.ofLp_injective 2 <| Prod.ext
    ((splitPlusCLM.compLpₗ 2 volume).map_add f g) ((splitMinusCLM.compLpₗ 2 volume).map_add f g)
  map_smul' r f := WithLp.ofLp_injective 2 <| Prod.ext
    ((splitPlusCLM.compLpₗ 2 volume).map_smul r f)
    ((splitMinusCLM.compLpₗ 2 volume).map_smul r f)
  left_inv f := by
    dsimp only [WithLp.fst, WithLp.snd, WithLp.ofLp_toLp]; ext1
    filter_upwards [Lp.coeFn_add (recombinePlusCLM.compLp (splitPlusCLM.compLp f))
      (recombineMinusCLM.compLp (splitMinusCLM.compLp f)),
      recombinePlusCLM.coeFn_compLp _, recombineMinusCLM.coeFn_compLp _,
      splitPlusCLM.coeFn_compLp f, splitMinusCLM.coeFn_compLp f] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, h4, h5, recombinePlusCLM_apply, recombineMinusCLM_apply]
    exact (eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus (f x)).symm
  right_inv p := WithLp.ofLp_injective 2 <| Prod.ext
    (splitCLM_compLp_recombine_add4D splitPlusCLM p.fst p.snd p.fst <| Eventually.of_forall
      fun _ ↦ by rw [splitPlusCLM_coeComplex_mul_basisPlus4D,
        splitPlusCLM_coeComplex_mul_basisMinus4D, add_zero])
    (splitCLM_compLp_recombine_add4D splitMinusCLM p.fst p.snd p.snd <| Eventually.of_forall
      fun _ ↦ by rw [splitMinusCLM_coeComplex_mul_basisPlus4D,
        splitMinusCLM_coeComplex_mul_basisMinus4D, zero_add])
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖WithLp.toLp 2 (splitPlusCLM.compLp f, splitMinusCLM.compLp f)‖ ^ 2 = ‖f‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]; dsimp only [WithLp.fst, WithLp.snd, WithLp.ofLp_toLp]
    rw [← integral_norm_sq_eq_lp_norm_sq4D, ← integral_norm_sq_eq_lp_norm_sq4D,
      ← integral_norm_sq_eq_lp_norm_sq4D,
      ← integral_add ((Lp.memLp _).integrable_norm_pow two_ne_zero)
        ((Lp.memLp _).integrable_norm_pow two_ne_zero)]
    refine integral_congr_ae ?_
    filter_upwards [splitPlusCLM.coeFn_compLp f, splitMinusCLM.coeFn_compLp f] with x h1 h2
    rw [h1, h2]; exact (norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (f x)).symm

private lemma compMeasurePreserving_reflectSnd4D_involutive (f : Lp ℂ 2 (volume : Measure E4)) :
    Lp.compMeasurePreserving reflectSnd4D measurePreserving_reflectSnd4D
      (Lp.compMeasurePreserving reflectSnd4D measurePreserving_reflectSnd4D f) = f := by
  rw [← Lp.compMeasurePreserving_comp_apply f measurePreserving_reflectSnd4D _]; ext1
  filter_upwards [Lp.coeFn_compMeasurePreserving f
    (measurePreserving_reflectSnd4D.comp measurePreserving_reflectSnd4D)] with x hx
  rw [hx]; dsimp only [Function.comp_apply]; rw [reflectSnd4D_involutive]

private noncomputable def reflectSnd4DLp :
    Lp ℂ 2 (volume : Measure E4) ≃ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure E4) where
  toLinearMap := Lp.compMeasurePreservingₗ ℝ reflectSnd4D measurePreserving_reflectSnd4D
  invFun := Lp.compMeasurePreserving reflectSnd4D measurePreserving_reflectSnd4D
  left_inv := compMeasurePreserving_reflectSnd4D_involutive
  right_inv := compMeasurePreserving_reflectSnd4D_involutive
  norm_map' f := Lp.norm_compMeasurePreserving f measurePreserving_reflectSnd4D

private lemma eLpNorm_scale4D_two (g : E4 → ℂ) :
    eLpNorm (fun ω ↦ (1 / (2 * Real.pi) ^ 2 : ℝ) • g ((1 / (2 * Real.pi)) • ω)) 2 volume =
      eLpNorm g 2 volume := by
  rw [eLpNorm_scale4DFun g 2, ENNReal.toReal_ofNat]; norm_num

private lemma eLpNorm_scale4DInv_two (h : E4 → ℂ) :
    eLpNorm (fun x ↦ ((2 * Real.pi) ^ 2 : ℝ) • h ((2 * Real.pi) • x)) 2 volume =
      eLpNorm h 2 volume := by
  let g : E4 → ℂ := fun x ↦ ((2 * Real.pi) ^ 2 : ℝ) • h ((2 * Real.pi) • x)
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hinv : h = fun ω ↦ (1 / (2 * Real.pi) ^ 2 : ℝ) • g ((1 / (2 * Real.pi)) • ω) := by
    ext ω
    simp only [g, smul_smul, one_div]
    rw [mul_inv_cancel₀ hpi, one_smul, inv_mul_cancel₀ (pow_ne_zero 2 hpi), one_smul]
  have hsc := eLpNorm_scale4DFun g 2
  rw [ENNReal.toReal_ofNat, show (4 : ℝ) / 2 - 2 = 0 by norm_num, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul] at hsc
  calc eLpNorm (fun x ↦ ((2 * Real.pi) ^ 2 : ℝ) • h ((2 * Real.pi) • x)) 2 volume
      = eLpNorm g 2 volume := rfl
    _ = eLpNorm (fun ω ↦ (1 / (2 * Real.pi) ^ 2 : ℝ) • g ((1 / (2 * Real.pi)) • ω)) 2 volume :=
        hsc.symm
    _ = eLpNorm h 2 volume := congrArg (eLpNorm · 2 volume) hinv.symm

private lemma memLp_scale4DFun (g : Lp ℂ 2 (volume : Measure E4)) :
    MemLp (fun ω ↦ (1 / (2 * Real.pi) ^ 2 : ℝ) • g ((1 / (2 * Real.pi)) • ω)) 2 volume :=
  memLp_iff.2 ((eLpNorm_scale4D_two g).symm ▸ (Lp.memLp g).eLpNorm_lt_top)

private lemma memLp_scale4DInvFun (h : Lp ℂ 2 (volume : Measure E4)) :
    MemLp (fun x ↦ ((2 * Real.pi) ^ 2 : ℝ) • h ((2 * Real.pi) • x)) 2 volume :=
  memLp_iff.2 ((eLpNorm_scale4DInv_two h).symm ▸ (Lp.memLp h).eLpNorm_lt_top)

private noncomputable def scale4DLp :
    Lp ℂ 2 (volume : Measure E4) ≃ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure E4) where
  toFun g := (memLp_scale4DFun g).toLp _
  invFun h := (memLp_scale4DInvFun h).toLp _
  map_add' f g := by
    ext1
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure E4)
      (by positivity : (1 / (2 * Real.pi) : ℝ) ≠ 0)
    filter_upwards [(memLp_scale4DFun (f + g)).coeFn_toLp, (memLp_scale4DFun f).coeFn_toLp,
      (memLp_scale4DFun g).coeFn_toLp, hqmp.ae_eq_comp (Lp.coeFn_add f g),
      Lp.coeFn_add ((memLp_scale4DFun f).toLp _) ((memLp_scale4DFun g).toLp _)]
      with ω h1 h2 h3 hadd1 hadd2
    dsimp only [Function.comp_apply] at hadd1
    rw [h1, hadd1, hadd2, Pi.add_apply, Pi.add_apply, smul_add, ← h2, ← h3]
  map_smul' r f := by
    ext1
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure E4)
      (by positivity : (1 / (2 * Real.pi) : ℝ) ≠ 0)
    filter_upwards [(memLp_scale4DFun (r • f)).coeFn_toLp, (memLp_scale4DFun f).coeFn_toLp,
      hqmp.ae_eq_comp (Lp.coeFn_smul r f), Lp.coeFn_smul r ((memLp_scale4DFun f).toLp _)]
      with ω h1 h2 hsm1 hsm2
    dsimp only [Function.comp_apply] at hsm1; dsimp only [RingHom.id_apply]
    rw [h1, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_comm, ← h2]
  left_inv g := by
    ext1
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure E4)
      (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    filter_upwards [(memLp_scale4DInvFun ((memLp_scale4DFun g).toLp _)).coeFn_toLp,
      hqmp.ae_eq_comp (memLp_scale4DFun g).coeFn_toLp] with x h1 h2
    dsimp only [Function.comp_apply] at h2; rw [h1, h2]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    simp only [smul_smul, one_div, inv_mul_cancel₀ hpi, one_smul]
    rw [mul_inv_cancel₀ (pow_ne_zero 2 hpi), one_smul]
  right_inv h := by
    ext1
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure E4)
      (by positivity : (1 / (2 * Real.pi) : ℝ) ≠ 0)
    filter_upwards [(memLp_scale4DFun ((memLp_scale4DInvFun h).toLp _)).coeFn_toLp,
      hqmp.ae_eq_comp (memLp_scale4DInvFun h).coeFn_toLp] with ω h1 h2
    dsimp only [Function.comp_apply] at h2; rw [h1, h2]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    simp only [smul_smul, one_div, mul_inv_cancel₀ hpi, one_smul]
    rw [inv_mul_cancel₀ (pow_ne_zero 2 hpi), one_smul]
  norm_map' g := by
    change ‖(memLp_scale4DFun g).toLp _‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def, ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _)
      (Lp.eLpNorm_ne_top _)]
    exact (eLpNorm_congr_ae (memLp_scale4DFun g).coeFn_toLp).trans (eLpNorm_scale4D_two g)

private lemma reflectSnd4DLp_eq (g : Lp ℂ 2 (volume : Measure E4)) :
    reflectSnd4DLp g = Lp.compMeasurePreserving reflectSnd4D measurePreserving_reflectSnd4D g := rfl

private lemma scale4DLp_eq (g : Lp ℂ 2 (volume : Measure E4)) :
    scale4DLp g = (memLp_scale4DFun g).toLp _ := rfl

private lemma fourier_real_smul4D (r : ℝ) (g : Lp ℂ 2 (volume : Measure E4)) :
    𝓕 (r • g) = r • 𝓕 g := by
  change 𝓕 ((algebraMap ℝ ℂ r) • g) = (algebraMap ℝ ℂ r) • 𝓕 g
  exact (Lp.fourierTransformₗᵢ E4 ℂ).map_smul (algebraMap ℝ ℂ r) g

private noncomputable def fourierL2_4D :
    Lp ℂ 2 (volume : Measure E4) ≃ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure E4) where
  toFun g := 𝓕 g
  invFun h := 𝓕⁻ h
  map_add' g₁ g₂ := FourierTransform.fourier_add g₁ g₂
  map_smul' r g := fourier_real_smul4D r g
  left_inv g := FourierTransform.fourierInv_fourier_eq g
  right_inv h := FourierTransform.fourier_fourierInv_eq h
  norm_map' g := Lp.norm_fourier_eq g

private noncomputable def plusL2_4D :
    Lp ℂ 2 (volume : Measure E4) ≃ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure E4) :=
  (fourierL2_4D.trans scale4DLp).trans reflectSnd4DLp

private noncomputable def minusL2_4D :
    Lp ℂ 2 (volume : Measure E4) ≃ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure E4) :=
  fourierL2_4D.trans scale4DLp

private lemma plusL2_4D_apply (g : Lp ℂ 2 (volume : Measure E4)) :
    plusL2_4D g = reflectSnd4DLp (scale4DLp (𝓕 g)) := rfl

private lemma minusL2_4D_apply (g : Lp ℂ 2 (volume : Measure E4)) :
    minusL2_4D g = scale4DLp (𝓕 g) := rfl

private lemma eq_of_sq_eq4D {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by nlinarith

private noncomputable def prodFourierL2_4D :
    WithLp 2 (Lp ℂ 2 (volume : Measure E4) × Lp ℂ 2 (volume : Measure E4)) ≃ₗᵢ[ℝ]
      WithLp 2 (Lp ℂ 2 (volume : Measure E4) × Lp ℂ 2 (volume : Measure E4)) where
  toFun p := WithLp.toLp 2 (plusL2_4D p.fst, minusL2_4D p.snd)
  invFun p := WithLp.toLp 2 (plusL2_4D.symm p.fst, minusL2_4D.symm p.snd)
  map_add' p q := WithLp.ofLp_injective 2 <| Prod.ext
    (plusL2_4D.map_add p.fst q.fst) (minusL2_4D.map_add p.snd q.snd)
  map_smul' r p := WithLp.ofLp_injective 2 <| Prod.ext
    (plusL2_4D.map_smul r p.fst) (minusL2_4D.map_smul r p.snd)
  left_inv p := WithLp.ofLp_injective 2 <| Prod.ext
    (plusL2_4D.left_inv p.fst) (minusL2_4D.left_inv p.snd)
  right_inv p := WithLp.ofLp_injective 2 <| Prod.ext
    (plusL2_4D.right_inv p.fst) (minusL2_4D.right_inv p.snd)
  norm_map' p := eq_of_sq_eq4D (norm_nonneg _) (norm_nonneg _) <| by
    change ‖WithLp.toLp 2 (plusL2_4D p.fst, minusL2_4D p.snd)‖ ^ 2 = ‖p‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 p]
    dsimp only [WithLp.fst, WithLp.snd, WithLp.ofLp_toLp]
    rw [plusL2_4D.norm_map, minusL2_4D.norm_map]

/-- The unitary `L²` extension of the 4D two-sided Quaternionic Fourier Transform as an
`ℝ`-linear isometry equivalence `Lp ℍ 2 volume ≃ₗᵢ[ℝ] Lp ℍ 2 volume`. -/
noncomputable def twoSidedQFT4DL2 :
    Lp ℍ 2 (volume : Measure
      (WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))) ≃ₗᵢ[ℝ]
      Lp ℍ 2 (volume : Measure
        (WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))) :=
  (splitLpEquiv4D.trans prodFourierL2_4D).trans splitLpEquiv4D.symm

/-- `twoSidedQFT4DL2` preserves the `L²` norm. -/
theorem norm_twoSidedQFT4DL2
    (f : Lp ℍ 2
      (volume : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))))) :
    ‖twoSidedQFT4DL2 f‖ = ‖f‖ := twoSidedQFT4DL2.norm_map f

/-- Left inverse identity for `twoSidedQFT4DL2` and `twoSidedQFT4DL2.symm`. -/
theorem twoSidedQFT4DL2_symm_twoSidedQFT4DL2
    (f : Lp ℍ 2
      (volume : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))))) :
    twoSidedQFT4DL2.symm (twoSidedQFT4DL2 f) = f := twoSidedQFT4DL2.symm_apply_apply f

private lemma compLp_toLp_eq4D {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : E4 → E} (hf : MemLp f 2 volume) :
    L.compLp (hf.toLp f) = (L.comp_memLp' hf).toLp (L ∘ f) := by
  ext1
  filter_upwards [L.coeFn_compLp (hf.toLp f), hf.coeFn_toLp, (L.comp_memLp' hf).coeFn_toLp]
    with x h1 h2 h3
  rw [h1, h2, h3, Function.comp_apply]

/-- On `L¹ ∩ L²`, `twoSidedQFT4DL2` agrees almost everywhere with `twoSidedQFT4D`. -/
theorem coeFn_twoSidedQFT4D_toLp
    {f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ⇑(twoSidedQFT4DL2 (hf₂.toLp f)) =ᵐ[volume] twoSidedQFT4D f := by
  have hP1 : splitPlusCLM.compLp (twoSidedQFT4DL2 (hf₂.toLp f)) =
      reflectSnd4DLp (scale4DLp (𝓕 (splitPlusCLM.compLp (hf₂.toLp f)))) := by
    rw [← plusL2_4D_apply]
    exact congrArg WithLp.fst
      (splitLpEquiv4D.apply_symm_apply (prodFourierL2_4D (splitLpEquiv4D (hf₂.toLp f))))
  have hM1 : splitMinusCLM.compLp (twoSidedQFT4DL2 (hf₂.toLp f)) =
      scale4DLp (𝓕 (splitMinusCLM.compLp (hf₂.toLp f))) := by
    rw [← minusL2_4D_apply]
    exact congrArg WithLp.snd
      (splitLpEquiv4D.apply_symm_apply (prodFourierL2_4D (splitLpEquiv4D (hf₂.toLp f))))
  rw [compLp_toLp_eq4D splitPlusCLM hf₂] at hP1
  rw [compLp_toLp_eq4D splitMinusCLM hf₂] at hM1
  have hqmp : QuasiMeasurePreserving (fun ω : E4 ↦ (1 / (2 * Real.pi)) • ω) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (by positivity)
  have hFP_ae := hqmp.ae_eq_comp
    ((splitPlusCLM.integrable_comp hf₁).coeFn_fourier_toLp (splitPlusCLM.comp_memLp' hf₂))
  have hFM_ae := hqmp.ae_eq_comp
    ((splitMinusCLM.integrable_comp hf₁).coeFn_fourier_toLp (splitMinusCLM.comp_memLp' hf₂))
  have hP_ae : (fun ω ↦ splitPlusCLM (twoSidedQFT4DL2 (hf₂.toLp f) ω)) =ᵐ[volume]
      fun ω ↦ splitPlusCLM (twoSidedQFT4D f ω) := by
    filter_upwards [splitPlusCLM.coeFn_compLp (twoSidedQFT4DL2 (hf₂.toLp f)),
      Lp.coeFn_compMeasurePreserving
        (scale4DLp (𝓕 ((splitPlusCLM.comp_memLp' hf₂).toLp (splitPlusCLM ∘ f))))
        measurePreserving_reflectSnd4D,
      measurePreserving_reflectSnd4D.quasiMeasurePreserving.ae_eq_comp
        (memLp_scale4DFun (𝓕 ((splitPlusCLM.comp_memLp' hf₂).toLp (splitPlusCLM ∘ f)))).coeFn_toLp,
      measurePreserving_reflectSnd4D.quasiMeasurePreserving.ae_eq_comp hFP_ae]
      with ω h1 h2 h3 h4
    rw [← h1, hP1, reflectSnd4DLp_eq, h2]; dsimp only [Function.comp_apply] at h3 h4 ⊢
    rw [scale4DLp_eq, h3]
    change (1 / (2 * Real.pi) ^ 2 : ℝ) •
        (𝓕 ((splitPlusCLM.comp_memLp' hf₂).toLp (fun x ↦ splitPlusCLM (f x))) :
          Lp ℂ 2 (volume : Measure E4)) ((1 / (2 * Real.pi)) • reflectSnd4D ω) =
      splitPlusCLM (twoSidedQFT4D f ω)
    rw [h4, splitPlusCLM_twoSidedQFT4D hf₁ ω]
    exact congrArg ((1 / (2 * Real.pi) ^ 2 : ℝ) • ·)
      (congrArg (𝓕 (fun x ↦ splitPlusCLM (f x))) (WithLp.ofLp_injective 2 <| by ext <;> simp))
  have hM_ae : (fun ω ↦ splitMinusCLM (twoSidedQFT4DL2 (hf₂.toLp f) ω)) =ᵐ[volume]
      fun ω ↦ splitMinusCLM (twoSidedQFT4D f ω) := by
    filter_upwards [splitMinusCLM.coeFn_compLp (twoSidedQFT4DL2 (hf₂.toLp f)),
      (memLp_scale4DFun (𝓕 ((splitMinusCLM.comp_memLp' hf₂).toLp (splitMinusCLM ∘ f)))).coeFn_toLp,
      hFM_ae] with ω h1 h2 h3
    rw [← h1, hM1, scale4DLp_eq, h2]; dsimp only [Function.comp_apply] at h3 ⊢
    change (1 / (2 * Real.pi) ^ 2 : ℝ) •
        (𝓕 ((splitMinusCLM.comp_memLp' hf₂).toLp (fun x ↦ splitMinusCLM (f x))) :
          Lp ℂ 2 (volume : Measure E4)) ((1 / (2 * Real.pi)) • ω) =
      splitMinusCLM (twoSidedQFT4D f ω)
    rw [h3, splitMinusCLM_twoSidedQFT4D hf₁ ω]
    exact congrArg ((1 / (2 * Real.pi) ^ 2 : ℝ) • ·)
      (congrArg (𝓕 (fun x ↦ splitMinusCLM (f x))) (WithLp.ofLp_injective 2 <| by ext <;> simp))
  filter_upwards [hP_ae, hM_ae] with ω hPω hMω; exact eq_of_split4D_eq hPω hMω

/-- Plancherel's theorem on `L¹ ∩ L²` (`eLpNorm` form): `twoSidedQFT4D` preserves `eLpNorm · 2`. -/
theorem eLpNorm_twoSidedQFT4D_two_eq
    {f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    eLpNorm (twoSidedQFT4D f) 2 volume = eLpNorm f 2 volume := by
  rw [← eLpNorm_congr_ae (coeFn_twoSidedQFT4D_toLp hf₁ hf₂), ← eLpNorm_congr_ae hf₂.coeFn_toLp,
    ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
    ← Lp.norm_def, ← Lp.norm_def, norm_twoSidedQFT4DL2]

/-- The 4D two-sided QFT of a function in `L¹ ∩ L²` lies in `L²`. -/
theorem memLp_twoSidedQFT4D_two
    {f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    MemLp (twoSidedQFT4D f) 2 volume :=
  memLp_iff.2 ((eLpNorm_twoSidedQFT4D_two_eq hf₁ hf₂).trans_lt hf₂.eLpNorm_lt_top)

/-- Plancherel's theorem on `L¹ ∩ L²` (integral form):
`∫ ω, ‖twoSidedQFT4D f ω‖ ^ 2 = ∫ x, ‖f x‖ ^ 2`. -/
theorem integral_norm_twoSidedQFT4D_sq
    {f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∫ ω, ‖twoSidedQFT4D f ω‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have hL2 : ∫ ω, ‖twoSidedQFT4DL2 (hf₂.toLp f) ω‖ ^ 2 = ∫ x, ‖hf₂.toLp f x‖ ^ 2 := by
    rw [integral_norm_sq_eq_lp_norm_sq4D, integral_norm_sq_eq_lp_norm_sq4D, norm_twoSidedQFT4DL2]
  calc ∫ ω, ‖twoSidedQFT4D f ω‖ ^ 2
      = ∫ ω, ‖twoSidedQFT4DL2 (hf₂.toLp f) ω‖ ^ 2 :=
        integral_congr_ae ((coeFn_twoSidedQFT4D_toLp hf₁ hf₂).mono fun _ h ↦ by dsimp; rw [h])
    _ = ∫ x, ‖hf₂.toLp f x‖ ^ 2 := hL2
    _ = ∫ x, ‖f x‖ ^ 2 := integral_congr_ae (hf₂.coeFn_toLp.mono fun _ h ↦ by dsimp; rw [h])

private noncomputable def quatReCLM : ℍ →L[ℝ] ℝ :=
  (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)).mkContinuous 1 fun q ↦ by
    rw [one_mul, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, norm_eq_sqrt_real_inner, inner_self,
      normSq_def']; simp only [QuaternionAlgebra.reₗ_apply]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK])

private lemma quatReCLM_apply (q : ℍ) : quatReCLM q = q.re := by simp [quatReCLM]

private lemma norm_sq_sub_norm_sq_eq_four_re {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {u v : α → ℍ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ∫ x, ‖u x + v x‖ ^ 2 ∂μ - ∫ x, ‖u x - v x‖ ^ 2 ∂μ = 4 * (quatL2Inner μ u v).re := by
  have hint1 : Integrable (fun x ↦ ‖u x + v x‖ ^ 2) μ := (hu.add hv).integrable_norm_pow two_ne_zero
  have hint2 : Integrable (fun x ↦ ‖u x - v x‖ ^ 2) μ := (hu.sub hv).integrable_norm_pow two_ne_zero
  have hint_uv : Integrable (fun x ↦ u x * star (v x)) μ :=
    (hu.norm.integrable_mul hv.norm).mono'
      (hu.aestronglyMeasurable.mul hv.aestronglyMeasurable.star)
      (Eventually.of_forall fun x ↦ by rw [norm_mul, norm_star]; rfl)
  rw [quatL2Inner_def μ u v, ← quatReCLM_apply, ← quatReCLM.integral_comp_comm hint_uv,
    ← integral_const_mul, ← integral_sub hint1 hint2]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only; rw [quatReCLM_apply]
  simp only [sq, ← normSq_eq_norm_mul_self, normSq_def']; simp; ring

/-- Polarization identity: the 4D two-sided QFT preserves the real part of the quaternionic `L²`
inner product on `L¹ ∩ L²`. -/
theorem quatL2Inner_twoSidedQFT4D_re
    {f g : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    (quatL2Inner volume (twoSidedQFT4D f) (twoSidedQFT4D g)).re =
      (quatL2Inner volume f g).re := by
  have hF₂ : MemLp (twoSidedQFT4D f) 2 volume := memLp_twoSidedQFT4D_two hf₁ hf₂
  have hG₂ : MemLp (twoSidedQFT4D g) 2 volume := memLp_twoSidedQFT4D_two hg₁ hg₂
  have hadd : ∫ ω, ‖twoSidedQFT4D f ω + twoSidedQFT4D g ω‖ ^ 2 = ∫ x, ‖f x + g x‖ ^ 2 := by
    rw [show (fun ω ↦ ‖twoSidedQFT4D f ω + twoSidedQFT4D g ω‖ ^ 2) =
        fun ω ↦ ‖twoSidedQFT4D (f + g) ω‖ ^ 2 from
      funext fun ω ↦ by rw [twoSidedQFT4D_add hf₁ hg₁ ω]]
    exact integral_norm_twoSidedQFT4D_sq (hf₁.add hg₁) (hf₂.add hg₂)
  have hsub : ∫ ω, ‖twoSidedQFT4D f ω - twoSidedQFT4D g ω‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 := by
    rw [show (fun ω ↦ ‖twoSidedQFT4D f ω - twoSidedQFT4D g ω‖ ^ 2) =
        fun ω ↦ ‖twoSidedQFT4D (f - g) ω‖ ^ 2 from funext fun ω ↦ by
      rw [sub_eq_add_neg (f : E4 → ℍ) g, twoSidedQFT4D_add hf₁ hg₁.neg ω,
        show (-g : E4 → ℍ) = (-1 : ℝ) • g from funext fun x ↦ (neg_one_smul ℝ (g x)).symm,
        twoSidedQFT4D_smul, neg_one_smul, ← sub_eq_add_neg]]
    exact integral_norm_twoSidedQFT4D_sq (hf₁.sub hg₁) (hf₂.sub hg₂)
  linarith [norm_sq_sub_norm_sq_eq_four_re volume hF₂ hG₂,
    norm_sq_sub_norm_sq_eq_four_re volume hf₂ hg₂]

private lemma fourierInv_fourier_ae4D {h : E4 → ℂ} (hh : Integrable h volume)
    (hH : Integrable (𝓕 h) volume) : 𝓕⁻ (𝓕 h) =ᵐ[volume] h := by
  let u : Lp ℂ 1 (volume : Measure E4) := hh.toL1 h
  let v : Lp ℂ 1 (volume : Measure E4) := hH.toL1 (𝓕 h)
  have hdist : 𝓕 (u : 𝓢'(E4, ℂ)) = v := by
    ext φ; rw [Lp.fourier_toTemperedDistribution_apply u hh hh.coeFn_toL1 φ,
      Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hH.coeFn_toL1.mono fun _ hx ↦ by dsimp only; rw [hx])
  filter_upwards [Lp.ae_eq_fourierInv_of_fourier_eq hdist, hh.coeFn_toL1] with x hx hu
  rw [← Real.fourierInv_congr_ae hH.coeFn_toL1 x, ← hx, hu]

private lemma integrable_fourier_of_scaled {h : E4 → ℂ}
    (hint : Integrable (fun ω : E4 ↦
      (1 / (2 * Real.pi) ^ 2 : ℝ) • 𝓕 h ((1 / (2 * Real.pi)) • ω)) volume) :
    Integrable (𝓕 h) volume := by
  rw [← memLp_one_iff_integrable]
  have hlt := (memLp_one_iff_integrable.2 hint).eLpNorm_lt_top
  rw [eLpNorm_scale4DFun (𝓕 h) 1] at hlt
  have hc_pos : 0 < ENNReal.ofReal ((2 * Real.pi) ^ (4 / (1 : ℝ≥0∞).toReal - 2)) :=
    ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by positivity) _)
  exact memLp_iff.2
    (lt_top_iff_ne_top.2 fun htop ↦ hlt.ne (by rw [htop, ENNReal.mul_top hc_pos.ne']))

private lemma integral_fourier_scale_eq_fourierInv {h : E4 → ℂ} (x : E4) :
    (1 / (2 * Real.pi) ^ 2 : ℝ) •
        𝓕 (fun ω : E4 ↦ (1 / (2 * Real.pi) ^ 2 : ℝ) • 𝓕 h ((1 / (2 * Real.pi)) • ω))
          ((1 / (2 * Real.pi)) • (-x)) =
      𝓕⁻ (𝓕 h) x := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  let e : E4 ≃ᵐ E4 := (Homeomorph.smul (isUnit_iff_ne_zero.2 hpi).unit).toMeasurableEquiv
  have hcoe : ∀ y : E4, e y = (2 * Real.pi) • y := fun _ ↦ rfl
  have hmap : Measure.map e (volume : Measure E4) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-4 : ℤ)) • (volume : Measure E4) := by
    rw [funext hcoe, Measure.map_addHaar_smul volume hpi, finrank_e4, abs_inv,
      abs_of_pos (pow_pos (show (0 : ℝ) < 2 * Real.pi by positivity) 4)]
    simp [zpow_neg]
  rw [Real.fourier_eq', Real.fourierInv_eq']
  let F : E4 → ℂ := fun ω ↦
    Complex.exp (((-2 * Real.pi * ⟪ω, (1 / (2 * Real.pi)) • (-x)⟫_ℝ : ℝ) : ℂ) * Complex.I) •
      ((1 / (2 * Real.pi) ^ 2 : ℝ) • 𝓕 h ((1 / (2 * Real.pi)) • ω))
  have hchange : ∫ ξ : E4, F (e ξ) = ((2 * Real.pi) ^ (-4 : ℤ) : ℝ) • ∫ ω : E4, F ω := by
    rw [← integral_map_equiv (μ := (volume : Measure E4)) e F, hmap, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity)]
  change (1 / (2 * Real.pi) ^ 2 : ℝ) • ∫ ω : E4, F ω = _
  rw [show ∫ ω : E4, F ω = ((2 * Real.pi) ^ (4 : ℤ) : ℝ) • ∫ ξ : E4, F (e ξ) by
    rw [hchange, smul_smul, ← zpow_add₀ hpi, add_neg_cancel, zpow_zero, one_smul]]
  simp only [F, smul_smul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [hcoe]
  have hinner : -2 * Real.pi * ⟪(2 * Real.pi) • ξ, (1 / (2 * Real.pi)) • (-x)⟫_ℝ =
      2 * Real.pi * ⟪ξ, x⟫_ℝ := by
    rw [inner_smul_left, inner_smul_right, inner_neg_right, conj_trivial]; field_simp
  rw [hinner, smul_smul, one_div_mul_cancel hpi, one_smul,
    Complex.real_smul, Complex.real_smul, smul_eq_mul, smul_eq_mul]
  push_cast
  have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hpi
  field_simp [hpiC]

/-- Almost-everywhere inversion for the 4D two-sided Quaternionic Fourier Transform. -/
theorem twoSidedQFT4DInv_twoSidedQFT4D_ae
    {f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ}
    (hf : Integrable f volume) (hF : Integrable (twoSidedQFT4D f) volume) :
    twoSidedQFT4DInv (twoSidedQFT4D f) =ᵐ[volume] f := by
  have hFP_eq : (fun ω ↦ splitPlusCLM (twoSidedQFT4D f ω)) =
      (fun ω ↦ (1 / (2 * Real.pi) ^ 2 : ℝ) •
        𝓕 (splitPlusCLM ∘ f) ((1 / (2 * Real.pi)) • ω)) ∘ reflectSnd4D := by
    ext ω; rw [splitPlusCLM_twoSidedQFT4D hf ω]
    exact congrArg ((1 / (2 * Real.pi) ^ 2 : ℝ) • ·)
      (congrArg (𝓕 (fun x ↦ splitPlusCLM (f x))) (WithLp.ofLp_injective 2 <| by ext <;> simp))
  have hFM_eq : (fun ω ↦ splitMinusCLM (twoSidedQFT4D f ω)) =
      fun ω ↦ (1 / (2 * Real.pi) ^ 2 : ℝ) •
        𝓕 (splitMinusCLM ∘ f) ((1 / (2 * Real.pi)) • ω) := by
    ext ω; rw [splitMinusCLM_twoSidedQFT4D hf ω]
    exact congrArg ((1 / (2 * Real.pi) ^ 2 : ℝ) • ·)
      (congrArg (𝓕 (fun x ↦ splitMinusCLM (f x))) (WithLp.ofLp_injective 2 <| by ext <;> simp))
  have hFP_scaled_int : Integrable (fun ω : E4 ↦
      (1 / (2 * Real.pi) ^ 2 : ℝ) • 𝓕 (splitPlusCLM ∘ f) ((1 / (2 * Real.pi)) • ω)) volume :=
    (measurePreserving_reflectSnd4D.integrable_comp_emb
      reflectSnd4D.toHomeomorph.measurableEmbedding).mp (hFP_eq ▸ splitPlusCLM.integrable_comp hF)
  have hFP_int : Integrable (𝓕 (splitPlusCLM ∘ f)) volume :=
    integrable_fourier_of_scaled hFP_scaled_int
  have hFM_int : Integrable (𝓕 (splitMinusCLM ∘ f)) volume :=
    integrable_fourier_of_scaled (hFM_eq ▸ splitMinusCLM.integrable_comp hF)
  filter_upwards [fourierInv_fourier_ae4D (splitPlusCLM.integrable_comp hf) hFP_int,
    fourierInv_fourier_ae4D (splitMinusCLM.integrable_comp hf) hFM_int] with x hxP hxM
  refine eq_of_split4D_eq ?_ ?_
  · rw [twoSidedQFT4DInv_eq_twoSidedQFT4D_neg, splitPlusCLM_twoSidedQFT4D hF (-x), hFP_eq,
      Real.fourier_comp_linearIsometry reflectSnd4D]
    have hpt : WithLp.toLp 2 ((1 / (2 * Real.pi)) • (-x).fst,
        (1 / (2 * Real.pi)) • -(-x).snd) = reflectSnd4D ((1 / (2 * Real.pi)) • (-x)) := by
      apply WithLp.ofLp_injective 2; ext <;> simp
    rw [hpt]
    change (1 / (2 * Real.pi) ^ 2 : ℝ) •
        𝓕 (fun ω ↦ (1 / (2 * Real.pi) ^ 2 : ℝ) • 𝓕 (splitPlusCLM ∘ f) ((1 / (2 * Real.pi)) • ω))
          (reflectSnd4D (reflectSnd4D ((1 / (2 * Real.pi)) • (-x)))) =
      splitPlusCLM (f x)
    rw [reflectSnd4D_involutive, integral_fourier_scale_eq_fourierInv x]; exact hxP
  · rw [twoSidedQFT4DInv_eq_twoSidedQFT4D_neg, splitMinusCLM_twoSidedQFT4D hF (-x), hFM_eq]
    have hpt : WithLp.toLp 2 ((1 / (2 * Real.pi)) • (-x).fst,
        (1 / (2 * Real.pi)) • (-x).snd) = (1 / (2 * Real.pi)) • (-x) := by
      apply WithLp.ofLp_injective 2; ext <;> simp
    rw [hpt, integral_fourier_scale_eq_fourierInv x]; exact hxM

/-- Pointwise inversion for the 4D two-sided Quaternionic Fourier Transform on continuous
integrable functions with integrable transform. -/
theorem twoSidedQFT4DInv_twoSidedQFT4D_of_continuous
    {f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ}
    (hcont : Continuous f) (hf : Integrable f volume)
    (hF : Integrable (twoSidedQFT4D f) volume)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    twoSidedQFT4DInv (twoSidedQFT4D f) x = f x :=
  congrFun (((continuous_twoSidedQFT4DInv hF).ae_eq_iff_eq volume hcont).mp
    (twoSidedQFT4DInv_twoSidedQFT4D_ae hf hF)) x

end Quaternion
