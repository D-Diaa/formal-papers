module

public import PaperLib.Analysis.Fourier.MalmquistTakenaka.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Complex.Arctan

/-!
# Unitary Cayley Equivalence and Malmquist–Takenaka Hilbert Basis

Unitary linear isometric equivalence `L²(𝕋) ≃ₗᵢ[ℂ] L²(ℝ)` induced by the Cayley coordinate map
`θ = 2 arctan(2x)` with Jacobian weight `√(2/π) (1 - 2ix)⁻¹`, identification of the phase-shifted
Fourier modes `i^n e_n` on `AddCircle (2π)` with the Malmquist–Takenaka rational modes `φ_n`,
orthonormality and Hilbert-basis completeness of `{φ_n}_{n ∈ ℤ}` in `L²(ℝ)`, Malmquist–Takenaka
coefficients and Parseval's identity, integral representation of differentiation matrix entries,
and completeness of the dilated Hilbert bases `{φ_n^ν}_{n ∈ ℤ}` for `ν > 0`.

## Main declarations

* `MeasureTheory.cayleyCircleL2Equiv`, `MeasureTheory.coeFn_cayleyCircleL2Equiv`,
  `MeasureTheory.coeFn_cayleyCircleL2Equiv_symm`, `MeasureTheory.cayleyCircleL2Equiv_fourier`:
  unitary Cayley equivalence `L²(𝕋) ≃ₗᵢ[ℂ] L²(ℝ)` and pullback of Fourier modes to `φ_n` under
  standard Lean axioms.
* `MeasureTheory.orthonormal_malmquistTakenakaLp`, `MeasureTheory.inner_malmquistTakenakaLp`,
  `MeasureTheory.integral_malmquistTakenaka_mul_conj`, `MeasureTheory.malmquistTakenakaBasis`,
  `MeasureTheory.coe_malmquistTakenakaBasis`, `MeasureTheory.norm_malmquistTakenakaLp`,
  `MeasureTheory.inner_malmquistTakenakaLp_zero_one`,
  `MeasureTheory.inner_malmquistTakenakaLp_neg_one_one`: orthonormality and Hilbert basis of
  `L²(ℝ)`.
* `MeasureTheory.mtCoeff`, `MeasureTheory.mtCoeff_def`, `MeasureTheory.mtCoeff_eq_integral`,
  `MeasureTheory.mtCoeff_malmquistTakenakaLp`, `MeasureTheory.hasSum_mtCoeff`,
  `MeasureTheory.hasSum_sq_mtCoeff`, `MeasureTheory.malmquistTakenakaDiffEntry_eq_integral`:
  spectral coefficients, `L²(ℝ)` expansion, Parseval's identity, and Galerkin derivative entries.
* `MeasureTheory.orthonormal_scaledMalmquistTakenakaLp`,
  `MeasureTheory.inner_scaledMalmquistTakenakaLp`,
  `MeasureTheory.integral_scaledMalmquistTakenaka_mul_conj`,
  `MeasureTheory.scaledMalmquistTakenakaBasis`, `MeasureTheory.coe_scaledMalmquistTakenakaBasis`:
  orthonormality and Hilbert-basis completeness of the scaled family `{φ_n^ν}_{n ∈ ℤ}` for `ν > 0`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Real Topology

namespace MeasureTheory

/-! ### 1. Cayley Unitary Isometry Between `L²(𝕋)` and `L²(ℝ)` -/

section CayleyBasis

local instance instFactTwoPiPosMTBasis : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma one_sub_two_mul_I_ne_zero (x : ℝ) : (1 : ℂ) - 2 * Complex.I * (x : ℂ) ≠ 0 :=
  fun h ↦ by have := congrArg Complex.re h; simp at this

private lemma norm_one_sub_two_mul_I (x : ℝ) :
    ‖(1 : ℂ) - 2 * Complex.I * (x : ℂ)‖ = Real.sqrt (1 + 4 * x ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]; simp; ring_nf

private def cayleyAngle (x : ℝ) : ℝ := 2 * Real.arctan (2 * x)

private lemma cayleyAngle_mem_Ioo (x : ℝ) : cayleyAngle x ∈ Ioo (-Real.pi) Real.pi :=
  let h := Real.arctan_mem_Ioo (2 * x)
  ⟨by rw [cayleyAngle]; linarith [h.1], by rw [cayleyAngle]; linarith [h.2]⟩

private lemma hasDerivAt_cayleyAngle (x : ℝ) :
    HasDerivAt cayleyAngle (4 / (1 + 4 * x ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa only [mul_one] using! (hasDerivAt_id x).const_mul 2
  exact (((Real.hasDerivAt_arctan (2 * x)).comp x h1).const_mul 2).congr_deriv (by ring)

private lemma cayleyAngle_strictMono : StrictMono cayleyAngle := fun _ _ h ↦
  mul_lt_mul_of_pos_left (Real.arctan_strictMono (mul_lt_mul_of_pos_left h two_pos)) two_pos

private lemma cayleyAngle_image_univ : cayleyAngle '' Set.univ = Ioo (-Real.pi) Real.pi := by
  ext θ; refine ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ cayleyAngle_mem_Ioo x, fun hθ ↦
    ⟨1 / 2 * Real.tan (θ / 2), mem_univ _, by
      simp only [cayleyAngle, show 2 * (1 / 2 * Real.tan (θ / 2)) = Real.tan (θ / 2) by ring]
      rw [Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2])]; ring⟩⟩

private def cayleyCircleMap (x : ℝ) : AddCircle (2 * Real.pi) :=
  (cayleyAngle x : AddCircle (2 * Real.pi))

private lemma quasiMeasurePreserving_cayleyCircleMap :
    QuasiMeasurePreserving cayleyCircleMap volume
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
  have hcont : Continuous cayleyCircleMap := (AddCircle.continuous_mk' (2 * Real.pi)).comp
    (continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id)))
  refine ⟨hcont.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hcont.measurable hs]
  have hs_vol : (volume : Measure (AddCircle (2 * Real.pi))) s = 0 := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, hs0, smul_zero]
  rw [AddCircle.add_projection_respects_measure (2 * Real.pi) (-Real.pi) hs,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hs_vol
  let t : Set ℝ := ((↑) : ℝ → AddCircle (2 * Real.pi)) ⁻¹' s ∩ Ioo (-Real.pi) Real.pi
  have ht_meas : MeasurableSet t :=
    ((AddCircle.measurable_mk' (a := 2 * Real.pi)) hs).inter measurableSet_Ioo
  have hint0 : (∫⁻ x : ℝ, ENNReal.ofReal (4 / (1 + 4 * x ^ 2)) *
      t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (cayleyAngle x)) = 0 := by
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun x _ ↦ (hasDerivAt_cayleyAngle x).hasDerivWithinAt)
      cayleyAngle_strictMono.injective.injOn (t.indicator fun _ ↦ (1 : ℝ≥0∞))
    have hpos : ∀ x : ℝ, |4 / (1 + 4 * x ^ 2)| = 4 / (1 + 4 * x ^ 2) :=
      fun _ ↦ abs_of_pos (by positivity)
    simp_rw [hpos, setLIntegral_univ, cayleyAngle_image_univ] at hcov; rw [← hcov]
    exact le_antisymm ((setLIntegral_le_lintegral _ _).trans_eq
      ((lintegral_indicator_one ht_meas).trans
        (measure_mono_null (inter_subset_inter_right _ Ioo_subset_Ioc_self) hs_vol))) bot_le
  have hmeas_int : Measurable fun x : ℝ ↦ ENNReal.ofReal (4 / (1 + 4 * x ^ 2)) *
      t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (cayleyAngle x) :=
    (Measurable.div measurable_const (measurable_const.add (measurable_const.mul
      (measurable_id.pow_const 2)))).ennreal_ofReal.mul ((measurable_one.indicator ht_meas).comp
      (continuous_const.mul (Real.continuous_arctan.comp
        (continuous_const.mul continuous_id))).measurable)
  rw [show cayleyCircleMap ⁻¹' s = cayleyAngle ⁻¹' t by
    ext x; simp [cayleyCircleMap, t, cayleyAngle_mem_Ioo x]]
  have hae : ∀ᵐ x ∂volume, x ∉ cayleyAngle ⁻¹' t :=
    ((lintegral_eq_zero_iff hmeas_int).mp hint0).mono fun x hx hmem ↦ by
      dsimp only [Pi.zero_apply] at hx; rw [Set.indicator_of_mem (mem_preimage.mp hmem), mul_one]
        at hx; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne' hx
  simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hae

private def cayleyForwardFun (g : AddCircle (2 * Real.pi) → ℂ) (x : ℝ) : ℂ :=
  (Real.sqrt (2 / Real.pi) : ℂ) / (1 - 2 * Complex.I * (x : ℂ)) * g (cayleyCircleMap x)

private lemma eLpNorm_eq_eLpNorm'_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ = eLpNorm' f 2 μ := by
  simpa only [ENNReal.toReal_ofNat] using eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf

private lemma eLpNorm'_cayleyForwardFun (g : AddCircle (2 * Real.pi) → ℂ) :
    eLpNorm' (cayleyForwardFun g) 2 volume =
      eLpNorm' g 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
  simp only [eLpNorm'_eq_lintegral_eNorm]; congr 1
  have hpt : (fun x : ℝ ↦ ‖cayleyForwardFun g x‖ₑ ^ (2 : ℝ)) = fun x : ℝ ↦
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        (ENNReal.ofReal |4 / (1 + 4 * x ^ 2)| * ‖g (cayleyCircleMap x)‖ₑ ^ (2 : ℝ)) := by
    ext x
    have hnorm : ‖(Real.sqrt (2 / Real.pi) : ℂ) / (1 - 2 * Complex.I * (x : ℂ))‖ =
        Real.sqrt (2 / Real.pi) / Real.sqrt (1 + 4 * x ^ 2) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        norm_one_sub_two_mul_I]
    rw [cayleyForwardFun, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ofReal_norm,
      hnorm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), div_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      abs_of_pos (by positivity : 0 < 4 / (1 + 4 * x ^ 2)), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp; ring
  rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← setLIntegral_univ]
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun x _ ↦ (hasDerivAt_cayleyAngle x).hasDerivWithinAt) cayleyAngle_strictMono.injective.injOn
    (fun θ : ℝ ↦ ‖g (θ : AddCircle (2 * Real.pi))‖ₑ ^ (2 : ℝ))
  rw [cayleyAngle_image_univ] at hcov
  have hcov' : (∫⁻ x in Set.univ, ENNReal.ofReal |4 / (1 + 4 * x ^ 2)| *
        ‖g (cayleyCircleMap x)‖ₑ ^ (2 : ℝ)) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ‖g (θ : AddCircle (2 * Real.pi))‖ₑ ^ (2 : ℝ) := hcov.symm
  have hpre := AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi) fun z ↦ ‖g z‖ₑ ^ (2 : ℝ)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hpre
  have hvol : ∫⁻ z : AddCircle (2 * Real.pi), ‖g z‖ₑ ^ (2 : ℝ) ∂volume =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ z : AddCircle (2 * Real.pi), ‖g z‖ₑ ^ (2 : ℝ) ∂AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, lintegral_smul_measure, smul_eq_mul]
  rw [hcov', setLIntegral_congr Ioo_ae_eq_Ioc, hpre, hvol, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ Real.two_pi_pos.ne',
    ENNReal.ofReal_one, one_mul]

private lemma memLp_cayleyForwardFun
    (g : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) :
    MemLp (cayleyForwardFun g) 2 (volume : Measure ℝ) := by
  have hasm : AEStronglyMeasurable (cayleyForwardFun g) volume :=
    (continuous_const.div (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))
      one_sub_two_mul_I_ne_zero).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
        quasiMeasurePreserving_cayleyCircleMap)
  rw [memLp_iff, eLpNorm_eq_eLpNorm'_two hasm, eLpNorm'_cayleyForwardFun,
    ← eLpNorm_eq_eLpNorm'_two (Lp.aestronglyMeasurable g)]
  exact Lp.eLpNorm_lt_top g

private def cayleyForwardLp :
    Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure ℝ) where
  toFun g := (memLp_cayleyForwardFun g).toLp (cayleyForwardFun g)
  map_add' g₁ g₂ := Lp.ext <| by
    filter_upwards [(memLp_cayleyForwardFun (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_cayleyForwardFun g₁).toLp _) ((memLp_cayleyForwardFun g₂).toLp _),
      (memLp_cayleyForwardFun g₁).coeFn_toLp, (memLp_cayleyForwardFun g₂).coeFn_toLp,
      quasiMeasurePreserving_cayleyCircleMap.ae_eq_comp (Lp.coeFn_add g₁ g₂)] with x h0 h1 h2 h3 h4
    simp only [Pi.add_apply, Function.comp_apply] at h1 h4 ⊢
    rw [h0, h1, h2, h3, cayleyForwardFun, cayleyForwardFun, cayleyForwardFun, h4, mul_add]
  map_smul' c g := Lp.ext <| by
    filter_upwards [(memLp_cayleyForwardFun (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_cayleyForwardFun g).toLp _), (memLp_cayleyForwardFun g).coeFn_toLp,
      quasiMeasurePreserving_cayleyCircleMap.ae_eq_comp (Lp.coeFn_smul c g)] with x h0 h1 h2 h3
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at h1 h3 ⊢
    rw [h0, h1, h2, cayleyForwardFun, cayleyForwardFun, h3]; ring
  norm_map' g := by
    change (eLpNorm (⇑((memLp_cayleyForwardFun g).toLp (cayleyForwardFun g))) 2 volume).toReal =
      (eLpNorm (⇑g) 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)).toReal
    rw [eLpNorm_congr_ae (memLp_cayleyForwardFun g).coeFn_toLp,
      eLpNorm_eq_eLpNorm'_two (memLp_cayleyForwardFun g).aestronglyMeasurable,
      eLpNorm'_cayleyForwardFun, ← eLpNorm_eq_eLpNorm'_two (Lp.aestronglyMeasurable g)]

private def cayleyInverseFun (f : ℝ → ℂ) : AddCircle (2 * Real.pi) → ℂ :=
  AddCircle.liftIoc (2 * Real.pi) (-Real.pi) fun θ ↦ (Real.sqrt (Real.pi / 2) : ℂ) *
    (1 - Complex.I * (Real.tan (θ / 2) : ℂ)) * f (1 / 2 * Real.tan (θ / 2))

private lemma cayleyForwardFun_cayleyInverseFun (f : ℝ → ℂ) (x : ℝ) :
    cayleyForwardFun (cayleyInverseFun f) x = f x := by
  have hmem : cayleyAngle x ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
    exact Ioo_subset_Ioc_self (cayleyAngle_mem_Ioo x)
  rw [cayleyForwardFun, cayleyInverseFun, cayleyCircleMap, AddCircle.liftIoc_coe_apply hmem,
    show Real.tan (cayleyAngle x / 2) = 2 * x by simp [cayleyAngle],
    show 1 / 2 * (2 * x) = x by ring]
  have hsqrt : (Real.sqrt (2 / Real.pi) : ℂ) * (Real.sqrt (Real.pi / 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
      show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp, Real.sqrt_one, Complex.ofReal_one]
  have hne : (1 : ℂ) - 2 * Complex.I * (x : ℂ) ≠ 0 := one_sub_two_mul_I_ne_zero x
  rw [show (1 : ℂ) - Complex.I * ((2 * x : ℝ) : ℂ) = 1 - 2 * Complex.I * (x : ℂ) by
    push_cast; ring]
  field_simp [hne]; rw [hsqrt, one_mul]

private lemma memLp_cayleyInverseFun (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (cayleyInverseFun f) 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
  have htan_meas : Measurable (fun θ : ℝ ↦ Real.tan (θ / 2)) := by
    rw [show Real.tan = fun t ↦ Real.sin t / Real.cos t from funext Real.tan_eq_sin_div_cos]
    exact (Real.continuous_sin.measurable.div Real.continuous_cos.measurable).comp
      (measurable_id.div_const 2)
  have hmeas_tan : Measurable (fun θ : ℝ ↦ 1 / 2 * Real.tan (θ / 2)) :=
    measurable_const.mul htan_meas
  have hqmp : QuasiMeasurePreserving (fun θ : ℝ ↦ 1 / 2 * Real.tan (θ / 2))
      (volume.restrict (Ioo (-Real.pi) Real.pi)) volume := by
    refine ⟨hmeas_tan.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
    rw [Measure.map_apply hmeas_tan hs, Measure.restrict_apply (hmeas_tan hs)]
    have himg : (fun θ : ℝ ↦ 1 / 2 * Real.tan (θ / 2)) ⁻¹' s ∩ Ioo (-Real.pi) Real.pi =
        cayleyAngle '' s := by
      ext θ; refine ⟨?_, fun ⟨x, hx, hx'⟩ ↦
        hx' ▸ ⟨by simpa [cayleyAngle] using hx, cayleyAngle_mem_Ioo x⟩⟩
      rintro ⟨hθs, hθI⟩; refine ⟨1 / 2 * Real.tan (θ / 2), hθs, ?_⟩
      simp only [cayleyAngle, show 2 * (1 / 2 * Real.tan (θ / 2)) = Real.tan (θ / 2) by ring]
      rw [Real.arctan_tan (by linarith [hθI.1]) (by linarith [hθI.2])]; ring
    rw [himg, ← show (∫⁻ _ in cayleyAngle '' s, (1 : ℝ≥0∞)) = volume (cayleyAngle '' s) by
      rw [setLIntegral_one], lintegral_image_eq_lintegral_abs_deriv_mul hs
      (fun x _ ↦ (hasDerivAt_cayleyAngle x).hasDerivWithinAt)
      cayleyAngle_strictMono.injective.injOn (fun _ ↦ (1 : ℝ≥0∞))]
    exact setLIntegral_measure_zero s _ hs0
  have hmp := (measurePreserving_subtype_coe measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc (2 * Real.pi) (a := -Real.pi))
  have hmeas_w : Measurable fun θ : ℝ ↦ (Real.sqrt (Real.pi / 2) : ℂ) *
      (1 - Complex.I * (Real.tan (θ / 2) : ℂ)) := measurable_const.mul
    (measurable_const.sub (measurable_const.mul (Complex.measurable_ofReal.comp htan_meas)))
  have hmeas_vol : AEStronglyMeasurable (cayleyInverseFun f)
      (volume : Measure (AddCircle (2 * Real.pi))) := by
    change AEStronglyMeasurable ((fun θ : ℝ ↦ (Real.sqrt (Real.pi / 2) : ℂ) *
      (1 - Complex.I * (Real.tan (θ / 2) : ℂ)) * f (1 / 2 * Real.tan (θ / 2))) ∘
      (Subtype.val ∘ AddCircle.equivIoc (2 * Real.pi) (-Real.pi))) _
    refine AEStronglyMeasurable.comp_measurePreserving ?_ hmp
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, ← Measure.restrict_congr_set
      (Ioo_ae_eq_Ioc : (Ioo (-Real.pi) Real.pi : Set ℝ) =ᵐ[volume] _)]
    exact hmeas_w.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hqmp)
  have hasm : AEStronglyMeasurable (cayleyInverseFun f)
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) :=
    hmeas_vol.mono_ac (Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
      rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul, mul_eq_zero] at hs
      exact hs.resolve_left (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne')
  rw [memLp_iff, eLpNorm_eq_eLpNorm'_two hasm, ← eLpNorm'_cayleyForwardFun,
    show cayleyForwardFun (cayleyInverseFun f) = ⇑f from
      funext (cayleyForwardFun_cayleyInverseFun f),
    ← eLpNorm_eq_eLpNorm'_two (Lp.aestronglyMeasurable f)]
  exact Lp.eLpNorm_lt_top f

private lemma surjective_cayleyForwardLp : Function.Surjective cayleyForwardLp := by
  intro f; refine ⟨(memLp_cayleyInverseFun f).toLp (cayleyInverseFun f), Lp.ext ?_⟩
  filter_upwards [(memLp_cayleyForwardFun _).coeFn_toLp,
    quasiMeasurePreserving_cayleyCircleMap.ae_eq_comp
      (memLp_cayleyInverseFun f).coeFn_toLp] with x hx1 hx2
  simp only [Function.comp_apply] at hx2
  change ⇑((memLp_cayleyForwardFun _).toLp (cayleyForwardFun _)) x = ⇑f x
  rw [hx1]; change (Real.sqrt (2 / Real.pi) : ℂ) / (1 - 2 * Complex.I * (x : ℂ)) *
    (⇑((memLp_cayleyInverseFun f).toLp _) (cayleyCircleMap x)) = ⇑f x
  rw [hx2]; exact cayleyForwardFun_cayleyInverseFun f x

/-- Unitary Cayley equivalence: linear isometric equivalence `L²(𝕋) ≃ₗᵢ[ℂ] L²(ℝ)` defined by
`(U g)(x) = √(2/π) (1 - 2ix)⁻¹ g(2 arctan(2x))`. -/
def cayleyCircleL2Equiv :
    Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure ℝ) :=
  LinearIsometryEquiv.ofSurjective cayleyForwardLp surjective_cayleyForwardLp

/-- Almost-everywhere formula for `cayleyCircleL2Equiv g`. -/
theorem coeFn_cayleyCircleL2Equiv
    (g : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) :
    ⇑(cayleyCircleL2Equiv g) =ᵐ[volume] fun x : ℝ ↦
      (Real.sqrt (2 / Real.pi) : ℂ) / (1 - 2 * Complex.I * (x : ℂ)) *
        g ((2 * Real.arctan (2 * x) : ℝ) : AddCircle (2 * Real.pi)) := by
  exact (memLp_cayleyForwardFun g).coeFn_toLp

/-- Almost-everywhere formula for `cayleyCircleL2Equiv.symm f`. -/
theorem coeFn_cayleyCircleL2Equiv_symm (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(cayleyCircleL2Equiv.symm f) =ᵐ[@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩]
      AddCircle.liftIoc (2 * Real.pi) (-Real.pi) fun θ ↦ (Real.sqrt (Real.pi / 2) : ℂ) *
        (1 - Complex.I * (Real.tan (θ / 2) : ℂ)) * f (1 / 2 * Real.tan (θ / 2)) := by
  let g₀ := (memLp_cayleyInverseFun f).toLp (cayleyInverseFun f)
  have hgf : cayleyCircleL2Equiv g₀ = f := by
    apply Lp.ext
    filter_upwards [coeFn_cayleyCircleL2Equiv g₀,
      quasiMeasurePreserving_cayleyCircleMap.ae_eq_comp
        (memLp_cayleyInverseFun f).coeFn_toLp] with x hx1 hx2
    simp only [Function.comp_apply] at hx2
    rw [hx1]; change _ * (⇑g₀ (cayleyCircleMap x)) = ⇑f x; rw [hx2]
    exact cayleyForwardFun_cayleyInverseFun f x
  rw [cayleyCircleL2Equiv.symm_apply_eq.mpr hgf.symm]; exact (memLp_cayleyInverseFun f).coeFn_toLp

/-- The Cayley equivalence sends `i^n • fourierLp 2 n` to `malmquistTakenakaLp n` for `n : ℤ`. -/
theorem cayleyCircleL2Equiv_fourier (n : ℤ) :
    cayleyCircleL2Equiv (Complex.I ^ n • fourierLp (T := 2 * Real.pi) 2 n) =
      malmquistTakenakaLp n := by
  apply Lp.ext
  filter_upwards [coeFn_cayleyCircleL2Equiv (Complex.I ^ n • fourierLp (T := 2 * Real.pi) 2 n),
    coeFn_malmquistTakenakaLp n,
    quasiMeasurePreserving_cayleyCircleMap.ae_eq_comp
      (Lp.coeFn_smul (Complex.I ^ n) (fourierLp (T := 2 * Real.pi) 2 n)),
    quasiMeasurePreserving_cayleyCircleMap.ae_eq_comp
      (coeFn_fourierLp (T := 2 * Real.pi) 2 n)] with x hx1 hx2 hx3 hx4
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, cayleyCircleMap,
    cayleyAngle] at hx3 hx4
  rw [hx1, hx2, hx3, hx4, malmquistTakenaka_def]
  have hfour :
      fourier (T := 2 * Real.pi) n ((2 * Real.arctan (2 * x) : ℝ) : AddCircle (2 * Real.pi)) =
        ((1 + 2 * Complex.I * (x : ℂ)) / (1 - 2 * Complex.I * (x : ℂ))) ^ n := by
    rw [fourier_coe_apply, show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
        ((2 * Real.arctan (2 * x) : ℝ) : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
      (n : ℂ) * (((2 * Real.arctan (2 * x) : ℝ) : ℂ) * Complex.I) by push_cast; field_simp,
      Complex.exp_int_mul, ← Complex.one_add_mul_I_div_one_sub_mul_I_eq_exp (2 * x)]
    congr 1; push_cast; ring
  have hne : (1 : ℂ) - 2 * Complex.I * (x : ℂ) ≠ 0 := one_sub_two_mul_I_ne_zero x
  rw [hfour, div_zpow, zpow_add_one₀ hne]; field_simp [hne]

/-! ### 2. Orthonormality, Hilbert Basis, Parseval's Identity, and Scaled Basis -/

/-- The Malmquist–Takenaka family `{malmquistTakenakaLp n}_{n ∈ ℤ}` is orthonormal in `L²(ℝ)`. -/
theorem orthonormal_malmquistTakenakaLp : Orthonormal ℂ malmquistTakenakaLp := by
  have hortho_smul :
      Orthonormal ℂ fun n : ℤ ↦ Complex.I ^ n • fourierLp (T := 2 * Real.pi) 2 n := by
    rw [orthonormal_iff_ite]; intro m n
    rw [inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp (orthonormal_fourier (T := 2 * Real.pi)) m n]
    split_ifs with h
    · subst h; simp [← mul_zpow]
    · simp
  rw [orthonormal_iff_ite]; intro m n
  rw [← cayleyCircleL2Equiv_fourier m, ← cayleyCircleL2Equiv_fourier n,
    cayleyCircleL2Equiv.inner_map_map]
  exact orthonormal_iff_ite.mp hortho_smul m n

/-- `L²(ℝ)` inner product: `⟪malmquistTakenakaLp m, malmquistTakenakaLp n⟫_ℂ = δ_{m, n}`. -/
@[simp] theorem inner_malmquistTakenakaLp (m n : ℤ) :
    ⟪malmquistTakenakaLp m, malmquistTakenakaLp n⟫_ℂ = if m = n then 1 else 0 :=
  orthonormal_iff_ite.mp orthonormal_malmquistTakenakaLp m n

/-- Pointwise integral orthogonality: `∫ x, φ_m(x) conj(φ_n(x)) dx = δ_{m, n}`. -/
theorem integral_malmquistTakenaka_mul_conj (m n : ℤ) :
    ∫ x : ℝ, malmquistTakenaka m x * starRingEnd ℂ (malmquistTakenaka n x) =
      if m = n then 1 else 0 := by
  have hinner : ⟪malmquistTakenakaLp n, malmquistTakenakaLp m⟫_ℂ = if m = n then 1 else 0 := by
    rw [inner_malmquistTakenakaLp]; split_ifs with h1 h2 <;> first | omega | simp
  rw [← hinner, MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_malmquistTakenakaLp n, coeFn_malmquistTakenakaLp m] with x hnx hmx
  simp [hnx, hmx, RCLike.inner_apply]

/-- The Malmquist–Takenaka Hilbert basis of `L²(ℝ)`. -/
def malmquistTakenakaBasis : HilbertBasis ℤ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_malmquistTakenakaLp <| by
    rw [Submodule.eq_bot_iff]; intro f hf; apply cayleyCircleL2Equiv.symm.injective
    rw [map_zero, ← fourierBasis.repr.injective.eq_iff, map_zero]; ext n
    rw [fourierBasis.repr_apply_apply, coe_fourierBasis, lp.coeFn_zero, Pi.zero_apply]
    have h0 : ⟪malmquistTakenakaLp n, f⟫_ℂ = 0 := inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal' _ _).mp hf _ (Submodule.subset_span ⟨n, rfl⟩))
    have hmap := cayleyCircleL2Equiv.inner_map_map
      (Complex.I ^ n • fourierLp (T := 2 * Real.pi) 2 n) (cayleyCircleL2Equiv.symm f)
    rw [cayleyCircleL2Equiv_fourier, LinearIsometryEquiv.apply_symm_apply] at hmap
    rw [hmap, inner_smul_left] at h0
    exact (mul_eq_zero.mp h0).resolve_left
      ((map_ne_zero (starRingEnd ℂ)).mpr (zpow_ne_zero _ Complex.I_ne_zero))

/-- The elements of `malmquistTakenakaBasis` are `malmquistTakenakaLp`. -/
@[simp] theorem coe_malmquistTakenakaBasis : ⇑malmquistTakenakaBasis = malmquistTakenakaLp := by
  exact HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Unit `L²(ℝ)` norm of every basis element `malmquistTakenakaLp n`. -/
@[simp] theorem norm_malmquistTakenakaLp (n : ℤ) : ‖malmquistTakenakaLp n‖ = 1 :=
  orthonormal_malmquistTakenakaLp.1 n

/-- Explicit orthogonality between `malmquistTakenakaLp 0` and `malmquistTakenakaLp 1`. -/
theorem inner_malmquistTakenakaLp_zero_one :
    ⟪malmquistTakenakaLp 0, malmquistTakenakaLp 1⟫_ℂ = 0 := by simp

/-- Explicit orthogonality between `malmquistTakenakaLp (-1)` and `malmquistTakenakaLp 1`. -/
theorem inner_malmquistTakenakaLp_neg_one_one :
    ⟪malmquistTakenakaLp (-1), malmquistTakenakaLp 1⟫_ℂ = 0 := by simp

/-- The `k`-th Malmquist–Takenaka coefficient `mtCoeff f k = ⟪φ_k, f⟫_ℂ` of `f ∈ L²(ℝ)`. -/
def mtCoeff (f : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) : ℂ :=
  ⟪malmquistTakenakaLp k, f⟫_ℂ

/-- Definitional unfolding of `MeasureTheory.mtCoeff`. -/
theorem mtCoeff_def (f : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) :
    mtCoeff f k = ⟪malmquistTakenakaLp k, f⟫_ℂ := by rfl

/-- Integral representation: `mtCoeff f k = ∫ x, f x * conj (malmquistTakenaka k x)`. -/
theorem mtCoeff_eq_integral (f : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) :
    mtCoeff f k = ∫ x : ℝ, f x * starRingEnd ℂ (malmquistTakenaka k x) := by
  rw [mtCoeff_def, MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_malmquistTakenakaLp k] with x hx; simp [hx, RCLike.inner_apply]

/-- `mtCoeff` evaluated on a basis vector `malmquistTakenakaLp m`. -/
@[simp, grind =] theorem mtCoeff_malmquistTakenakaLp (m k : ℤ) :
    mtCoeff (malmquistTakenakaLp m) k = if k = m then 1 else 0 := by
  rw [mtCoeff_def, inner_malmquistTakenakaLp]

/-- `L²(ℝ)` Malmquist–Takenaka series expansion of `f ∈ L²(ℝ)`. -/
theorem hasSum_mtCoeff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun k : ℤ ↦ mtCoeff f k • malmquistTakenakaLp k) f := by
  simpa only [malmquistTakenakaBasis.repr_apply_apply, coe_malmquistTakenakaBasis,
    ← mtCoeff_def] using malmquistTakenakaBasis.hasSum_repr f

/-- Parseval's identity for the Malmquist–Takenaka basis on `L²(ℝ)`. -/
theorem hasSum_sq_mtCoeff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun k : ℤ ↦ ‖mtCoeff f k‖ ^ 2) (‖f‖ ^ 2) := by
  have h : HasSum (fun k : ℤ ↦ ‖malmquistTakenakaBasis.repr f k‖ ^ 2)
      (‖malmquistTakenakaBasis.repr f‖ ^ 2) := by
    apply_mod_cast lp.hasSum_norm (by simp) (malmquistTakenakaBasis.repr f)
  simpa only [malmquistTakenakaBasis.repr_apply_apply, coe_malmquistTakenakaBasis,
    ← mtCoeff_def, LinearIsometryEquiv.norm_map] using h

/-- Integral evaluation of the differentiation matrix entry:
`∫ x, φ_k'(x) conj(φ_j(x)) dx = D_{j, k}`. -/
theorem malmquistTakenakaDiffEntry_eq_integral (j k : ℤ) :
    ∫ x : ℝ, deriv (malmquistTakenaka k) x * starRingEnd ℂ (malmquistTakenaka j x) =
      malmquistTakenakaDiffEntry j k := by
  have hint (m : ℤ) : Integrable (fun x : ℝ ↦
      malmquistTakenaka m x * starRingEnd ℂ (malmquistTakenaka j x)) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (malmquistTakenakaLp j) (malmquistTakenakaLp m)).congr <| by
      filter_upwards [coeFn_malmquistTakenakaLp j, coeFn_malmquistTakenakaLp m] with x hjx hmx
      simp [hjx, hmx, RCLike.inner_apply]
  have ha := (hint (k - 1)).const_mul (-(k : ℂ))
  have hb := (hint k).const_mul (Complex.I * (2 * (k : ℂ) + 1))
  have hc := (hint (k + 1)).const_mul ((k : ℂ) + 1)
  have hab : Integrable (fun x : ℝ ↦ -(k : ℂ) * (malmquistTakenaka (k - 1) x *
      starRingEnd ℂ (malmquistTakenaka j x)) + Complex.I * (2 * (k : ℂ) + 1) *
      (malmquistTakenaka k x * starRingEnd ℂ (malmquistTakenaka j x))) volume := ha.add hb
  rw [show (fun x : ℝ ↦ deriv (malmquistTakenaka k) x * starRingEnd ℂ (malmquistTakenaka j x)) =
      fun x : ℝ ↦ (-(k : ℂ) * (malmquistTakenaka (k - 1) x *
        starRingEnd ℂ (malmquistTakenaka j x)) + Complex.I * (2 * (k : ℂ) + 1) *
        (malmquistTakenaka k x * starRingEnd ℂ (malmquistTakenaka j x))) + ((k : ℂ) + 1) *
        (malmquistTakenaka (k + 1) x * starRingEnd ℂ (malmquistTakenaka j x)) from
      funext fun x ↦ by rw [deriv_malmquistTakenaka]; ring,
    integral_add hab hc, integral_add ha hb, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_malmquistTakenaka_mul_conj (k - 1) j,
    integral_malmquistTakenaka_mul_conj k j, integral_malmquistTakenaka_mul_conj (k + 1) j,
    malmquistTakenakaDiffEntry_def]
  simp only [eq_comm (b := j)]; split_ifs <;> ring

/-- Orthonormality of the scaled Malmquist–Takenaka family for `ν > 0`. -/
theorem orthonormal_scaledMalmquistTakenakaLp {ν : ℝ} (hν : 0 < ν) :
    Orthonormal ℂ (scaledMalmquistTakenakaLp hν) := by
  rw [orthonormal_iff_ite]; intro m n; rw [L2.inner_def]
  have hinv : (Real.sqrt ν : ℂ)⁻¹ * (Real.sqrt ν : ℂ)⁻¹ = (ν⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hν.le]
  have hpt : (fun x : ℝ ↦ ⟪scaledMalmquistTakenakaLp hν m x,
      scaledMalmquistTakenakaLp hν n x⟫_ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (ν⁻¹ : ℂ) * (starRingEnd ℂ (malmquistTakenaka m (x / ν)) *
        malmquistTakenaka n (x / ν)) := by
    filter_upwards [coeFn_scaledMalmquistTakenakaLp hν m,
      coeFn_scaledMalmquistTakenakaLp hν n] with x hm hn
    rw [hm, hn, RCLike.inner_apply, scaledMalmquistTakenaka_def, scaledMalmquistTakenaka_def,
      map_mul, map_inv₀, Complex.conj_ofReal]
    linear_combination (malmquistTakenaka n (x / ν) *
      starRingEnd ℂ (malmquistTakenaka m (x / ν))) * hinv
  rw [integral_congr_ae hpt, integral_const_mul, Measure.integral_comp_div (fun y : ℝ ↦
      starRingEnd ℂ (malmquistTakenaka m y) * malmquistTakenaka n y) ν, Complex.real_smul,
    abs_of_pos hν, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hν.ne', Complex.ofReal_one, one_mul,
    show ∫ y : ℝ, starRingEnd ℂ (malmquistTakenaka m y) * malmquistTakenaka n y =
      ⟪malmquistTakenakaLp m, malmquistTakenakaLp n⟫_ℂ from by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [coeFn_malmquistTakenakaLp m, coeFn_malmquistTakenakaLp n] with y hm hn
        rw [hm, hn, RCLike.inner_apply, mul_comm],
    inner_malmquistTakenakaLp]

/-- `L²(ℝ)` inner product of scaled Malmquist–Takenaka modes for `ν > 0`. -/
@[simp] theorem inner_scaledMalmquistTakenakaLp {ν : ℝ} (hν : 0 < ν) (m n : ℤ) :
    ⟪scaledMalmquistTakenakaLp hν m, scaledMalmquistTakenakaLp hν n⟫_ℂ =
      if m = n then 1 else 0 :=
  orthonormal_iff_ite.mp (orthonormal_scaledMalmquistTakenakaLp hν) m n

/-- Pointwise integral orthogonality of scaled Malmquist–Takenaka modes for `ν > 0`. -/
theorem integral_scaledMalmquistTakenaka_mul_conj {ν : ℝ} (hν : 0 < ν) (m n : ℤ) :
    ∫ x : ℝ, scaledMalmquistTakenaka ν m x *
        starRingEnd ℂ (scaledMalmquistTakenaka ν n x) =
      if m = n then 1 else 0 := by
  have hinner :
      ⟪scaledMalmquistTakenakaLp hν n, scaledMalmquistTakenakaLp hν m⟫_ℂ =
        if m = n then 1 else 0 := by
    rw [inner_scaledMalmquistTakenakaLp]; split_ifs with h1 h2 <;> first | omega | simp
  rw [← hinner, MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_scaledMalmquistTakenakaLp hν n,
    coeFn_scaledMalmquistTakenakaLp hν m] with x hnx hmx
  simp [hnx, hmx, RCLike.inner_apply]

/-- For `ν > 0`, the scaled Malmquist–Takenaka Hilbert basis of `L²(ℝ)`. -/
def scaledMalmquistTakenakaBasis {ν : ℝ} (hν : 0 < ν) :
    HilbertBasis ℤ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_scaledMalmquistTakenakaLp hν) <| by
    rw [Submodule.eq_bot_iff]; intro f hf
    have hqmp_mul : QuasiMeasurePreserving (fun y : ℝ ↦ ν * y) volume volume :=
      ⟨(measurable_const_mul ν).aemeasurable, Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
        rw [Real.map_volume_mul_left hν.ne', smul_apply, hs0, smul_zero]⟩
    have hqmp_div : QuasiMeasurePreserving (fun x : ℝ ↦ x / ν) volume volume :=
      ⟨(measurable_id.div_const ν).aemeasurable, Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
        rw [show (fun x : ℝ ↦ x / ν) = fun x : ℝ ↦ x * ν⁻¹ from funext fun x ↦ div_eq_mul_inv x ν,
          Real.map_volume_mul_right (inv_ne_zero hν.ne'), smul_apply, hs0, smul_zero]⟩
    have hasm : AEStronglyMeasurable (fun y : ℝ ↦ (Real.sqrt ν : ℂ) * f (ν * y)) volume :=
      aestronglyMeasurable_const.mul
        ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hqmp_mul)
    have hgMem : MemLp (fun y : ℝ ↦ (Real.sqrt ν : ℂ) * f (ν * y)) 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm hasm,
        show (fun y : ℝ ↦ ‖(Real.sqrt ν : ℂ) * f (ν * y)‖ ^ 2) = fun y ↦ ν * ‖f (ν * y)‖ ^ 2 from
          funext fun y ↦ by simp only [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hν.le]]
      exact (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp
        (Lp.memLp f)).comp_mul_left' hν.ne').const_mul ν
    let g := hgMem.toLp (fun y ↦ (Real.sqrt ν : ℂ) * f (ν * y))
    have hg0 : g = 0 := by
      rw [← malmquistTakenakaBasis.repr.injective.eq_iff, map_zero]; ext n
      rw [malmquistTakenakaBasis.repr_apply_apply, coe_malmquistTakenakaBasis, lp.coeFn_zero,
        Pi.zero_apply, L2.inner_def]
      have h1 : (fun y : ℝ ↦ ⟪malmquistTakenakaLp n y, g y⟫_ℂ) =ᵐ[volume]
          fun y : ℝ ↦ (Real.sqrt ν : ℂ) * (starRingEnd ℂ (malmquistTakenaka n y) * f (ν * y)) := by
        filter_upwards [coeFn_malmquistTakenakaLp n, hgMem.coeFn_toLp] with y hny hgy
        rw [hny, hgy, RCLike.inner_apply]; ring
      have hsqrt_mul : (ν⁻¹ : ℂ) * (Real.sqrt ν : ℂ) = (Real.sqrt ν : ℂ)⁻¹ := by
        have hr : ν⁻¹ * Real.sqrt ν = (Real.sqrt ν)⁻¹ := by
          nth_rw 1 [← Real.mul_self_sqrt hν.le]; field_simp [(Real.sqrt_pos.mpr hν).ne']
        simpa [Complex.ofReal_inv, Complex.ofReal_mul] using congrArg Complex.ofReal hr
      rw [integral_congr_ae h1, integral_const_mul,
        show ∫ y : ℝ, starRingEnd ℂ (malmquistTakenaka n y) * f (ν * y) =
          ∫ y : ℝ, starRingEnd ℂ (malmquistTakenaka n ((ν * y) / ν)) * f (ν * y) from
            integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
              dsimp only; rw [mul_div_cancel_left₀ _ hν.ne']),
        Measure.integral_comp_mul_left (fun x : ℝ ↦
          starRingEnd ℂ (malmquistTakenaka n (x / ν)) * f x) ν,
        Complex.real_smul, abs_of_pos (inv_pos.mpr hν), Complex.ofReal_inv, ← mul_assoc,
        mul_comm (Real.sqrt ν : ℂ), hsqrt_mul, ← integral_const_mul,
        show ∫ x : ℝ, (Real.sqrt ν : ℂ)⁻¹ * (starRingEnd ℂ (malmquistTakenaka n (x / ν)) * f x) =
          ⟪scaledMalmquistTakenakaLp hν n, f⟫_ℂ from by
            rw [L2.inner_def]; refine integral_congr_ae ?_
            filter_upwards [coeFn_scaledMalmquistTakenakaLp hν n] with x hx
            rw [hx, RCLike.inner_apply, scaledMalmquistTakenaka_def, map_mul, map_inv₀,
              Complex.conj_ofReal]; ring]
      exact inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal' _ _).mp hf _ (Submodule.subset_span ⟨n, rfl⟩))
    have hae_g : (fun y : ℝ ↦ (Real.sqrt ν : ℂ) * f (ν * y)) =ᵐ[volume] 0 := by
      filter_upwards [hgMem.coeFn_toLp,
        show ⇑g =ᵐ[volume] 0 from by rw [hg0]; exact Lp.coeFn_zero ℂ 2 volume] with y hy1 hy2
      exact hy1.symm.trans hy2
    apply Lp.ext
    filter_upwards [hqmp_div.ae_eq_comp hae_g, Lp.coeFn_zero ℂ 2 volume] with x hx1 hx2
    simp only [Function.comp_apply, mul_div_cancel₀ _ hν.ne', Pi.zero_apply] at hx1 hx2
    rw [hx2]; exact (mul_eq_zero.mp hx1).resolve_left
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hν).ne')

/-- The elements of `scaledMalmquistTakenakaBasis hν` are `scaledMalmquistTakenakaLp hν`. -/
@[simp] theorem coe_scaledMalmquistTakenakaBasis {ν : ℝ} (hν : 0 < ν) :
    ⇑(scaledMalmquistTakenakaBasis hν) = scaledMalmquistTakenakaLp hν := by
  exact HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end CayleyBasis

end MeasureTheory
