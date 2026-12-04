module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Equilibrium Riesz Potential on the Planar Unit Disk

This module establishes the radial normalization and Kahane's explicit equilibrium Riesz potential
identity on the closed unit disk `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` for
exponent `2 * β` with `0 < β < 1`.

## Main declarations

* `MeasureTheory.unitDiskRieszIntegrand`: the planar Riesz potential kernel
  `‖x - y‖ ^ (-2 * β) * (1 - ‖y‖ ^ 2) ^ (β - 1)`.
* `MeasureTheory.integrableOn_unitDisk_radialBeta` and
  `MeasureTheory.integral_unitDisk_radialBeta`: integrability and exact evaluation
  `∫ y in Metric.closedBall 0 1, (1 - ‖y‖ ^ 2) ^ (β - 1) = Real.pi / β`.
* `MeasureTheory.integrableOn_unitDisk_rieszPotential` and
  `MeasureTheory.integral_unitDisk_rieszPotential`: Kahane's unit-disk equilibrium potential
  `∫ y in Metric.closedBall 0 1, unitDiskRieszIntegrand β x y =`
  `Real.pi ^ 2 / Real.sin (β * Real.pi)` for every `x ∈ Metric.closedBall 0 1`.
* `MeasureTheory.integral_unitDisk_equilibriumDensity`: the normalized unit-mass equilibrium
  potential identity.
-/

public section

namespace MeasureTheory

open scoped Real

/-- The planar Riesz potential integrand `‖x - y‖ ^ (-2 * β) * (1 - ‖y‖ ^ 2) ^ (β - 1)` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def unitDiskRieszIntegrand (β : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x - y‖ ^ (-2 * β) * (1 - ‖y‖ ^ 2) ^ (β - 1)

@[simp]
theorem unitDiskRieszIntegrand_apply (β : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    unitDiskRieszIntegrand β x y = ‖x - y‖ ^ (-2 * β) * (1 - ‖y‖ ^ 2) ^ (β - 1) :=
  rfl

private noncomputable def euclid2ToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := Complex.equivRealProdCLM.symm (x 0, x 1)
  invFun z := !₂[z.re, z.im]
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv z := Complex.ext rfl rfl
  map_add' x y := by
    apply Complex.ext <;> simp
  map_smul' c x := by
    apply Complex.ext <;> simp
  norm_map' x := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]

private lemma integrableOn_euclid2_closedBall_iff (f : ℂ → ℝ) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (euclid2ToComplex y))
      (Metric.closedBall 0 1) volume ↔
    IntegrableOn f (Metric.closedBall 0 1) volume := by
  have hmp := euclid2ToComplex.measurePreserving
  have hpre : euclid2ToComplex ⁻¹' Metric.closedBall (0 : ℂ) 1 =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext y
    simp [Metric.mem_closedBall, dist_zero_right]
  rw [← hpre]
  exact hmp.integrableOn_comp_preimage euclid2ToComplex.toHomeomorph.measurableEmbedding

private lemma integral_euclid2_closedBall (f : ℂ → ℝ) :
    ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, f (euclid2ToComplex y) =
      ∫ w in Metric.closedBall (0 : ℂ) 1, f w := by
  have hmp := euclid2ToComplex.measurePreserving
  have hpre : euclid2ToComplex ⁻¹' Metric.closedBall (0 : ℂ) 1 =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext y
    simp [Metric.mem_closedBall, dist_zero_right]
  rw [← hpre]
  exact hmp.setIntegral_preimage_emb euclid2ToComplex.toHomeomorph.measurableEmbedding f
    (Metric.closedBall 0 1)

private noncomputable def rotEquiv (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun w := u * w
  invFun w := u⁻¹ * w
  left_inv w := by
    have hu0 : u ≠ 0 := by intro h; simp [h] at hu
    simp [hu0]
  right_inv w := by
    have hu0 : u ≠ 0 := by intro h; simp [h] at hu
    simp [hu0]
  map_add' _ _ := mul_add u _ _
  map_smul' c w := by
    simp only [RingHom.id_apply, Complex.real_smul]
    ring
  norm_map' w := by simp [hu]

private lemma exists_unit_mul_norm (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ z = u * (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · subst hz
    exact ⟨1, norm_one, by simp⟩
  · refine ⟨z / (‖z‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
    · rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

private lemma integrableOn_rot_closedBall_iff {u : ℂ} (hu : ‖u‖ = 1) (f : ℂ → ℝ) :
    IntegrableOn (fun w : ℂ ↦ f (u * w)) (Metric.closedBall 0 1) volume ↔
      IntegrableOn f (Metric.closedBall 0 1) volume := by
  let e := rotEquiv u hu
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hpre : e ⁻¹' Metric.closedBall (0 : ℂ) 1 = Metric.closedBall (0 : ℂ) 1 := by
    ext w
    simp [Metric.mem_closedBall, dist_zero_right]
  conv_lhs => rw [← hpre]
  exact hmp.integrableOn_comp_preimage (f := f) e.toHomeomorph.measurableEmbedding

private lemma integral_rot_closedBall {u : ℂ} (hu : ‖u‖ = 1) (f : ℂ → ℝ) :
    ∫ w in Metric.closedBall (0 : ℂ) 1, f (u * w) =
      ∫ w in Metric.closedBall (0 : ℂ) 1, f w := by
  let e := rotEquiv u hu
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hpre : e ⁻¹' Metric.closedBall (0 : ℂ) 1 = Metric.closedBall (0 : ℂ) 1 := by
    ext w
    simp [Metric.mem_closedBall, dist_zero_right]
  conv_lhs => rw [← hpre]
  exact hmp.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding f (Metric.closedBall 0 1)

private noncomputable def polarSector : Set (ℝ × ℝ) :=
  Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi

private lemma measurableSet_polarSector : MeasurableSet polarSector :=
  measurableSet_Ioo.prod measurableSet_Ioo

private lemma complex_polarCoord_symm_eq (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = Complex.measurableEquivRealProd.symm (polarCoord.symm p) := by
  apply Complex.ext
  · simp only [Complex.polarCoord_symm_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.I_re, Complex.I_im,
      Complex.measurableEquivRealProd_symm_apply, polarCoord_symm_apply]
    ring
  · simp only [Complex.polarCoord_symm_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.I_re, Complex.I_im,
      Complex.measurableEquivRealProd_symm_apply, polarCoord_symm_apply]
    ring

private lemma closedBall_ae_eq_polarSector_image :
    (Metric.closedBall (0 : ℂ) 1 : Set ℂ) =ᵐ[volume] (⇑Complex.polarCoord.symm '' polarSector) := by
  have himg : (⇑Complex.polarCoord.symm '' polarSector) =
      Metric.ball (0 : ℂ) 1 ∩ Complex.polarCoord.source := by
    ext z
    simp only [Set.mem_image, polarSector, Set.mem_prod, Set.mem_Ioo, Set.mem_inter_iff,
      Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨p, ⟨⟨hp10, hp11⟩, hp2⟩, rfl⟩
      have hpt : p ∈ Complex.polarCoord.target := by
        simp [Complex.polarCoord_target, hp10, hp2.1, hp2.2]
      refine ⟨?_, Complex.polarCoord.map_target hpt⟩
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp10]
      exact hp11
    · rintro ⟨hz1, hzs⟩
      have hpt := Complex.polarCoord.map_source hzs
      simp only [Complex.polarCoord_target, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo] at hpt
      refine ⟨Complex.polarCoord z, ⟨⟨hpt.1, ?_⟩, hpt.2⟩, Complex.polarCoord.left_inv hzs⟩
      simpa [Complex.polarCoord_apply] using hz1
  rw [himg, ae_eq_set]
  have him : volume {z : ℂ | z.im = 0} = 0 := by
    have hmp := Complex.volume_preserving_equiv_real_prod
    have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ ({0} : Set ℝ)) =
        {z : ℂ | z.im = 0} := by
      ext z
      simp [Complex.measurableEquivRealProd]
    rw [← hpre,
      hmp.measure_preimage (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hsrc : volume (Complex.polarCoord.sourceᶜ) = 0 := by
    refine measure_mono_null (fun z hz ↦ ?_) him
    simp only [Set.mem_compl_iff, Complex.polarCoord_source, Complex.mem_slitPlane_iff,
      not_or, not_not] at hz
    exact hz.2
  have hsphere : volume (Metric.sphere (0 : ℂ) 1) = 0 :=
    Measure.addHaar_sphere volume 0 1
  constructor
  · refine measure_mono_null (fun z hz ↦ ?_) (measure_union_null hsphere hsrc)
    simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, Set.mem_inter_iff,
      Metric.mem_ball, not_and] at hz
    by_cases hlt : ‖z‖ < 1
    · exact Or.inr (hz.2 hlt)
    · exact Or.inl (by simp [le_antisymm hz.1 (not_lt.mp hlt)])
  · refine measure_mono_null (fun z hz ↦ ?_) measure_empty
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Metric.mem_ball, Metric.mem_closedBall,
      dist_zero_right] at hz
    exact False.elim (hz.2 hz.1.1.le)

private lemma integrableOn_closedBall_polar_iff (f : ℂ → ℝ) :
    IntegrableOn f (Metric.closedBall 0 1) volume ↔
      IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * f (circleMap 0 p.1 p.2)) polarSector volume := by
  rw [integrableOn_congr_set_ae closedBall_ae_eq_polarSector_image]
  have hinj : Set.InjOn polarCoord.symm polarSector :=
    polarCoord.symm.injOn.mono fun p hp ↦ by
      simp [polarCoord_target, hp.1.1, hp.2.1, hp.2.2]
  have hcomp :
      IntegrableOn (fun p : ℝ × ℝ ↦ f (Complex.measurableEquivRealProd.symm p))
        (⇑polarCoord.symm '' polarSector) volume ↔
      IntegrableOn f (⇑Complex.polarCoord.symm '' polarSector) volume := by
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    have hemb := Complex.measurableEquivRealProd.symm.measurableEmbedding
    have hpre : Complex.measurableEquivRealProd.symm ⁻¹' (⇑Complex.polarCoord.symm '' polarSector) =
        (⇑polarCoord.symm '' polarSector) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_image, complex_polarCoord_symm_eq]
      exact ⟨fun ⟨q, hq, h⟩ ↦ ⟨q, hq, Complex.measurableEquivRealProd.symm.injective h⟩,
        fun ⟨q, hq, h⟩ ↦ ⟨q, hq, congr_arg _ h⟩⟩
    have h := hmp.integrableOn_comp_preimage (f := f)
      (s := (⇑Complex.polarCoord.symm '' polarSector)) hemb
    rwa [hpre] at h
  rw [← hcomp,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_polarSector
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) hinj]
  refine integrableOn_congr_fun (fun p hp ↦ ?_) measurableSet_polarSector
  rw [det_fderivPolarCoordSymm, abs_of_pos hp.1.1, smul_eq_mul,
    ← complex_polarCoord_symm_eq, ← TauCeti.add_polarCoord_symm_eq_circleMap 0 p, zero_add]

private lemma integral_closedBall_eq_polar (f : ℂ → ℝ) :
    ∫ z in Metric.closedBall (0 : ℂ) 1, f z =
      ∫ p in polarSector, p.1 * f (circleMap 0 p.1 p.2) := by
  have hset : {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1} = Metric.closedBall 0 1 := by
    ext z
    simp [Metric.mem_closedBall, dist_zero_right]
  rw [← hset, ← Complex.integral_comp_polarCoord_symm_Icc f 0 le_rfl, Set.Icc_prod_eq]
  have hae : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-Real.pi) Real.pi : Set (ℝ × ℝ)) =ᵐ[volume]
      polarSector :=
    (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc).symm
  rw [setIntegral_congr_set hae]
  refine setIntegral_congr_fun measurableSet_polarSector fun p _ ↦ ?_
  rw [smul_eq_mul, TauCeti.add_polarCoord_symm_eq_circleMap]

private lemma integrableOn_closedBall_of_polar_nonneg {f : ℂ → ℝ}
    (hf_meas : Measurable f)
    (hf_nonneg : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 ≤ f w)
    (h_ang : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      IntegrableOn (fun θ : ℝ ↦ f (circleMap 0 r θ)) (Set.Ioo (-Real.pi) Real.pi) volume)
    (h_rad : IntegrableOn (fun r : ℝ ↦ r * ∫ θ in Set.Ioo (-Real.pi) Real.pi, f (circleMap 0 r θ))
      (Set.Ioo (0 : ℝ) 1) volume) :
    IntegrableOn f (Metric.closedBall 0 1) volume := by
  rw [integrableOn_closedBall_polar_iff]
  change Integrable (fun p : ℝ × ℝ ↦ p.1 * f (circleMap 0 p.1 p.2))
    (volume.restrict polarSector)
  dsimp only [polarSector]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hP : Continuous (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) := by
    simp only [circleMap]
    fun_prop
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 * f (circleMap 0 p.1 p.2))
      ((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) :=
    (continuous_fst.measurable.mul (hf_meas.comp hP.measurable)).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (h_ang r hr).const_mul r
  · refine IntegrableOn.congr_fun h_rad (fun r hr ↦ ?_) measurableSet_Ioo
    have hnonneg_r : ∀ᵐ θ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
        0 ≤ f (circleMap 0 r θ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ _
      refine hf_nonneg _ ?_
      simp [Metric.mem_ball, dist_zero_right, abs_of_pos hr.1, hr.2]
    simp only [norm_mul, Real.norm_of_nonneg hr.1.le]
    rw [integral_const_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hnonneg_r] with θ hθ
    exact (Real.norm_of_nonneg hθ).symm

private lemma integral_closedBall_of_polar {f : ℂ → ℝ}
    (hf : IntegrableOn f (Metric.closedBall 0 1) volume) :
    ∫ z in Metric.closedBall (0 : ℂ) 1, f z =
      ∫ r in Set.Ioo (0 : ℝ) 1, r * ∫ θ in Set.Ioo (-Real.pi) Real.pi, f (circleMap 0 r θ) := by
  have hp : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * f (circleMap 0 p.1 p.2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrableOn_closedBall_polar_iff f).mp hf
  rw [integral_closedBall_eq_polar]
  dsimp only [polarSector]
  rw [Measure.volume_eq_prod, setIntegral_prod _ hp]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [integral_const_mul]

private lemma integral_Ioo_radialBeta {β : ℝ} (hβ₀ : 0 < β) :
    IntegrableOn (fun r : ℝ ↦ r * (1 - r ^ 2) ^ (β - 1)) (Set.Ioo (0 : ℝ) 1) volume ∧
      ∫ r in Set.Ioo (0 : ℝ) 1, r * (1 - r ^ 2) ^ (β - 1) = 1 / (2 * β) := by
  have hint_pow : IntervalIntegrable (fun r : ℝ ↦ (1 - r ^ 2) ^ (β - 1)) volume 0 1 := by
    have h := TauCeti.intervalIntegrable_one_sub_rpow_rpow (by norm_num : (0 : ℝ) < 2) hβ₀
    simpa [Real.rpow_two] using h
  have hint : IntervalIntegrable (fun r : ℝ ↦ r * (1 - r ^ 2) ^ (β - 1)) volume 0 1 :=
    hint_pow.continuousOn_mul continuousOn_id
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hint, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun r ↦ -(1 - r ^ 2) ^ β / (2 * β)
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
    have h1 : Continuous (fun r : ℝ ↦ (1 - r ^ 2) ^ β) :=
      (continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr hβ₀.le
    exact (h1.neg.div_const (2 * β)).continuousOn
  have hF_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (r * (1 - r ^ 2) ^ (β - 1)) r := by
    intro r hr
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r := by
      simpa using ((hasDerivAt_pow 2 r).const_sub (1 : ℝ))
    have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ β) (β * (1 - r ^ 2) ^ (β - 1)) (1 - r ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl h1r.ne')
    have hd3 := ((hd2.comp r hd1).neg).div_const (2 * β)
    refine hd3.congr_deriv ?_
    have hβne : β ≠ 0 := hβ₀.ne'
    field_simp [hβne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv hint]
  simp [F, Real.zero_rpow hβ₀.ne']
  ring

/-- The radial weight `y ↦ (1 - ‖y‖ ^ 2) ^ (β - 1)` is Lebesgue integrable on the planar closed
unit disk for `0 < β < 1`. -/
theorem integrableOn_unitDisk_radialBeta {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖y‖ ^ 2) ^ (β - 1))
      (Metric.closedBall 0 1) volume := by
  have htransfer :
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖y‖ ^ 2) ^ (β - 1)) =
      fun y ↦ (1 - ‖euclid2ToComplex y‖ ^ 2) ^ (β - 1) := by
    ext y
    rw [euclid2ToComplex.norm_map]
  rw [htransfer,
    integrableOn_euclid2_closedBall_iff (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ (β - 1))]
  have hmeas : Measurable (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ (β - 1)) := by
    fun_prop
  have hrad := (integral_Ioo_radialBeta hβ₀).1
  refine integrableOn_closedBall_of_polar_nonneg hmeas (fun w hw ↦ ?_) (fun r hr ↦ ?_) ?_
  · rw [Metric.mem_ball, dist_zero_right] at hw
    exact Real.rpow_nonneg (by nlinarith [norm_nonneg w]) _
  · simp only [norm_circleMap_zero, abs_of_pos hr.1]
    exact integrableOn_const (by simp)
  · refine IntegrableOn.congr_fun (hrad.const_mul (2 * Real.pi)) (fun r hr ↦ ?_) measurableSet_Ioo
    simp only [norm_circleMap_zero, abs_of_pos hr.1, integral_const,
      Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add, two_mul,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi + Real.pi), smul_eq_mul]
    ring

/-- Radial Beta normalization on the planar closed unit disk: for `0 < β < 1`,
`∫ y in Metric.closedBall 0 1, (1 - ‖y‖ ^ 2) ^ (β - 1) = Real.pi / β`. -/
theorem integral_unitDisk_radialBeta {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, (1 - ‖y‖ ^ 2) ^ (β - 1) =
      Real.pi / β := by
  have htransfer :
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖y‖ ^ 2) ^ (β - 1)) =
      fun y ↦ (1 - ‖euclid2ToComplex y‖ ^ 2) ^ (β - 1) := by
    ext y
    rw [euclid2ToComplex.norm_map]
  rw [htransfer, integral_euclid2_closedBall (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ (β - 1))]
  have hint :
      IntegrableOn (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ (β - 1)) (Metric.closedBall 0 1) volume := by
    rw [← integrableOn_euclid2_closedBall_iff (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ (β - 1))]
    simpa [euclid2ToComplex.norm_map] using integrableOn_unitDisk_radialBeta hβ₀ hβ₁
  rw [integral_closedBall_of_polar hint]
  have hstep : ∀ᵐ r ∂volume, r ∈ Set.Ioo (0 : ℝ) 1 →
      r * ∫ θ in Set.Ioo (-Real.pi) Real.pi, (1 - ‖circleMap 0 r θ‖ ^ 2) ^ (β - 1) =
        (2 * Real.pi) * (r * (1 - r ^ 2) ^ (β - 1)) := by
    refine Filter.Eventually.of_forall fun r hr ↦ ?_
    simp only [norm_circleMap_zero, abs_of_pos hr.1, integral_const,
      Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add, two_mul,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi + Real.pi), smul_eq_mul]
    ring
  rw [setIntegral_congr_ae measurableSet_Ioo hstep, integral_const_mul,
    (integral_Ioo_radialBeta hβ₀).2]
  have hβne : β ≠ 0 := hβ₀.ne'
  field_simp [hβne]

private lemma integral_Ioo_exp_int_mul_I (k : ℤ) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi]
  split_ifs with hk
  · subst hk
    simp [two_mul]
  · let c : ℂ := (k : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have hd1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) θ :=
        (hasDerivAt_id θ).ofReal_comp.const_mul c
      have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (θ : ℂ)) * (c * 1)) θ :=
        (Complex.hasDerivAt_exp _).comp θ hd1
      refine (hd2.div_const c).congr_deriv ?_
      rw [mul_one, mul_div_cancel_right₀ _ hc]
      dsimp only [c]
      ring_nf
    have hint : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : c * (Real.pi : ℂ) =
        c * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [c, Complex.ofReal_neg]
      ring
    rw [hper, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]

private lemma integral_Ioo_normSq_finset_sum_circleMap (c : ℕ → ℝ) (R : ℝ) (N : ℕ) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      ‖∑ n ∈ Finset.range N, (c n : ℂ) * circleMap 0 R θ ^ n‖ ^ 2 =
      2 * Real.pi * ∑ n ∈ Finset.range N, c n ^ 2 * R ^ (2 * n) := by
  let a : ℕ → ℝ → ℂ := fun n θ ↦ (c n : ℂ) * circleMap 0 R θ ^ n
  have hpoint : ∀ θ : ℝ,
      ‖∑ n ∈ Finset.range N, (c n : ℂ) * circleMap 0 R θ ^ n‖ ^ 2 =
        (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          ((c n * c m * R ^ (n + m) : ℝ) : ℂ) *
            Complex.exp (((n - m : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re := by
    intro θ
    change ‖∑ n ∈ Finset.range N, a n θ‖ ^ 2 = _
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, map_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [a, circleMap, zero_add]
    rw [map_mul, map_pow, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I, mul_pow, mul_pow,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Int.cast_sub, Int.cast_natCast]
    calc
      (c n : ℂ) * ((R : ℂ) ^ n * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))) *
          ((c m : ℂ) * ((R : ℂ) ^ m * Complex.exp ((m : ℂ) * ((θ : ℂ) * -Complex.I))))
        = ((c n : ℂ) * (c m : ℂ) * ((R : ℂ) ^ n * (R : ℂ) ^ m)) *
            (Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) *
              Complex.exp ((m : ℂ) * ((θ : ℂ) * -Complex.I))) := by ring
      _ = ((c n : ℂ) * (c m : ℂ) * (R : ℂ) ^ (n + m)) *
            Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I) := by
          rw [← pow_add, ← Complex.exp_add]
          congr 2
          ring
  simp_rw [hpoint]
  have hint_pair : ∀ n m : ℕ, IntegrableOn
      (fun θ : ℝ ↦ ((c n * c m * R ^ (n + m) : ℝ) : ℂ) *
        Complex.exp (((n - m : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
      (Set.Ioo (-Real.pi) Real.pi) volume := by
    intro n m
    exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
  have hint_inner : ∀ n ∈ Finset.range N, IntegrableOn
      (fun θ : ℝ ↦ ∑ m ∈ Finset.range N, ((c n * c m * R ^ (n + m) : ℝ) : ℂ) *
        Complex.exp (((n - m : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
      (Set.Ioo (-Real.pi) Real.pi) volume := by
    intro n _
    exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
  have hint_outer : IntegrableOn
      (fun θ : ℝ ↦ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ((c n * c m * R ^ (n + m) : ℝ) : ℂ) *
          Complex.exp (((n - m : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
      (Set.Ioo (-Real.pi) Real.pi) volume :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
  have hre1 :
      (∫ θ in Set.Ioo (-Real.pi) Real.pi,
        (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          ((c n * c m * R ^ (n + m) : ℝ) : ℂ) *
            Complex.exp (((n - m : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re) =
      (∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          ((c n * c m * R ^ (n + m) : ℝ) : ℂ) *
            Complex.exp (((n - m : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re :=
    Complex.reCLM.integral_comp_comm hint_outer
  rw [hre1, MeasureTheory.integral_finsetSum _ hint_inner, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hre2 :
      (∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ∑ m ∈ Finset.range N, ((c n * c m * R ^ (n + m) : ℝ) : ℂ) *
          Complex.exp (((n - m : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re =
      ∑ m ∈ Finset.range N,
        (∫ θ in Set.Ioo (-Real.pi) Real.pi,
          ((c n * c m * R ^ (n + m) : ℝ) : ℂ) *
            Complex.exp (((n - m : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re := by
    rw [MeasureTheory.integral_finsetSum _ (fun m _ ↦ hint_pair n m), Complex.re_sum]
  rw [hre2]
  have hdiag : ∀ m ∈ Finset.range N,
      (∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ((c n * c m * R ^ (n + m) : ℝ) : ℂ) *
          Complex.exp (((n - m : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re =
      if m = n then 2 * Real.pi * (c n ^ 2 * R ^ (2 * n)) else 0 := by
    intro m _
    rw [integral_const_mul, integral_Ioo_exp_int_mul_I]
    split_ifs with h1 h2 h2
    · subst h2
      norm_cast
      rw [← two_mul]
      ring
    · exact False.elim (h2 (by omega))
    · exact False.elim (h1 (by omega))
    · simp
  rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq' (Finset.range N) n,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn))]

private lemma integral_Ioo_normSq_powerSeries_circleMap {f : ℂ → ℂ} {c : ℕ → ℝ} {R : ℝ}
    (hR₀ : 0 ≤ R) (hR₁ : R < 1)
    (hf : HasFPowerSeriesOnBall f (.ofScalars ℂ fun n ↦ (c n : ℂ)) 0 1) :
    Summable (fun n : ℕ ↦ c n ^ 2 * R ^ (2 * n)) ∧
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖f (circleMap 0 R θ)‖ ^ 2 =
        2 * Real.pi * ∑' n : ℕ, c n ^ 2 * R ^ (2 * n) := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ (c n : ℂ)
  let rNN : NNReal := ⟨R, hR₀⟩
  have hr_lt : (rNN : ENNReal) < p.radius :=
    lt_of_lt_of_le (ENNReal.coe_lt_one_iff.mpr hR₁) hf.r_le
  have hsum_abs : Summable (fun n : ℕ ↦ |c n| * R ^ n) := by
    have h := p.summable_norm_mul_pow hr_lt
    refine h.congr fun n ↦ ?_
    simp only [p, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs]
    rfl
  let M : ℝ := ∑' n : ℕ, |c n| * R ^ n
  have hM_nonneg : 0 ≤ M := tsum_nonneg fun n ↦ by positivity
  have hsum_sq : Summable (fun n : ℕ ↦ c n ^ 2 * R ^ (2 * n)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      (hsum_abs.mul_left M)
    have hle : |c n| * R ^ n ≤ M :=
      hsum_abs.le_tsum n (fun k _ ↦ by positivity)
    calc
      c n ^ 2 * R ^ (2 * n) = (|c n| * R ^ n) * (|c n| * R ^ n) := by
        rw [mul_mul_mul_comm, ← sq, sq_abs, ← pow_add, two_mul]
      _ ≤ M * (|c n| * R ^ n) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
  refine ⟨hsum_sq, ?_⟩
  let S : ℕ → ℝ → ℂ := fun N θ ↦ ∑ n ∈ Finset.range N, (c n : ℂ) * circleMap 0 R θ ^ n
  have hbound : ∀ N : ℕ, ∀ᵐ θ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      ‖‖S N θ‖ ^ 2‖ ≤ M ^ 2 := by
    intro N
    refine Filter.Eventually.of_forall fun θ ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖S N θ‖ ≤ M := by
      calc
        ‖S N θ‖ ≤ ∑ n ∈ Finset.range N, ‖(c n : ℂ) * circleMap 0 R θ ^ n‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.range N, |c n| * R ^ n := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_circleMap_zero,
            abs_of_nonneg hR₀]
        _ ≤ M := hsum_abs.sum_le_tsum (Finset.range N) (fun k _ ↦ by positivity)
    nlinarith [norm_nonneg (S N θ)]
  have hlim : ∀ᵐ θ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      Filter.Tendsto (fun N : ℕ ↦ ‖S N θ‖ ^ 2) Filter.atTop
        (nhds (‖f (circleMap 0 R θ)‖ ^ 2)) := by
    refine Filter.Eventually.of_forall fun θ ↦ ?_
    have hz : circleMap 0 R θ ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_one_iff,
        ← NNReal.coe_lt_coe, coe_nnNorm, norm_circleMap_zero, abs_of_nonneg hR₀]
      exact hR₁
    have hsum := hf.hasSum hz
    rw [zero_add] at hsum
    have hsum' : HasSum (fun n : ℕ ↦ (c n : ℂ) * circleMap 0 R θ ^ n) (f (circleMap 0 R θ)) :=
      hsum.congr_fun fun n ↦
        (FormalMultilinearSeries.ofScalars_apply_eq (fun k ↦ (c k : ℂ)) (circleMap 0 R θ) n).symm
    exact ((hsum'.tendsto_sum_nat).norm.pow 2)
  have htend_int := tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2)
    (fun N ↦ (by fun_prop : Continuous (fun θ ↦ ‖S N θ‖ ^ 2)).aestronglyMeasurable)
    (integrableOn_const (by simp)) hbound hlim
  have htend_rhs : Filter.Tendsto
      (fun N : ℕ ↦ ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖S N θ‖ ^ 2) Filter.atTop
      (nhds (2 * Real.pi * ∑' n : ℕ, c n ^ 2 * R ^ (2 * n))) := by
    simp_rw [S, integral_Ioo_normSq_finset_sum_circleMap c R]
    exact (hsum_sq.hasSum.tendsto_sum_nat).const_mul (2 * Real.pi)
  exact tendsto_nhds_unique htend_int htend_rhs

private lemma ringChoose_eq_gamma_div {α : ℝ} (hα : 0 < α) (n : ℕ) :
    Ring.choose (α + n - 1) n = Real.Gamma (α + n) / ((n.factorial : ℝ) * Real.Gamma α) := by
  have hGammaα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  induction n with
  | zero =>
    simp [hGammaα]
  | succ n ih =>
    have h1 : (((n + 1).factorial : ℝ)) * Ring.choose (α + ↑(n + 1) - 1) (n + 1) =
        ((n.factorial : ℝ) * Ring.choose (α + n - 1) n) * (α + n) := by
      rw [← Ring.multichoose_eq, ← Ring.multichoose_eq, ← nsmul_eq_mul, ← nsmul_eq_mul,
        Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
        Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
        Polynomial.ascPochhammer_smeval_eq_eval, Polynomial.ascPochhammer_smeval_eq_eval,
        ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast]
    have h1' : (((n : ℝ) + 1) * (n.factorial : ℝ)) * Ring.choose (α + ↑(n + 1) - 1) (n + 1) =
        ((n.factorial : ℝ) * Ring.choose (α + n - 1) n) * (α + n) := by
      simpa [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h1
    rw [ih] at h1'
    have hGamma_step : Real.Gamma (α + ↑(n + 1)) = (α + n) * Real.Gamma (α + n) := by
      have heq : α + ↑(n + 1) = (α + n) + 1 := by push_cast; ring
      rw [heq, Real.Gamma_add_one (by positivity)]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hGamma_step]
    calc
      Ring.choose (α + ↑(n + 1) - 1) (n + 1)
        = (((n : ℝ) + 1) * (n.factorial : ℝ)) * Ring.choose (α + ↑(n + 1) - 1) (n + 1) /
            (((n : ℝ) + 1) * (n.factorial : ℝ)) := by
          field_simp [hn1, hfac]
      _ = ((n.factorial : ℝ) * (Real.Gamma (α + n) / ((n.factorial : ℝ) * Real.Gamma α)) *
            (α + n)) / (((n : ℝ) + 1) * (n.factorial : ℝ)) := by rw [h1']
      _ = (α + n) * Real.Gamma (α + n) / (((n + 1).factorial : ℝ) * Real.Gamma α) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          field_simp [hn1, hfac]

private lemma ringChoose_pos {α : ℝ} (hα : 0 < α) (n : ℕ) :
    0 < Ring.choose (α + n - 1) n := by
  rw [ringChoose_eq_gamma_div hα n]
  have h1 : 0 < Real.Gamma (α + n) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h3 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  positivity

private lemma gamma_mul_gamma_one_sub_eq_pi_div_sin (β : ℝ) :
    Real.Gamma (1 - β) * Real.Gamma β = Real.pi / Real.sin (β * Real.pi) := by
  rw [mul_comm, Real.Gamma_mul_Gamma_one_sub, mul_comm β Real.pi]

private lemma sq_image_Ioo_zero_one :
    (fun x : ℝ ↦ x ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
  ext y
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact ⟨sq_pos_of_pos hx0, by nlinarith⟩
  · rintro ⟨hy0, hy1⟩
    refine ⟨Real.sqrt y,
      ⟨Real.sqrt_pos.mpr hy0, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hy0.le hy1⟩,
      Real.sq_sqrt hy0.le⟩

private lemma integral_Ioo_rpow_mul_one_sub_sq_rpow {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) :
    IntegrableOn (fun ρ : ℝ ↦ ρ ^ (2 * s - 1) * (1 - ρ ^ 2) ^ (β - 1))
      (Set.Ioo (0 : ℝ) 1) volume ∧
    ∫ ρ in Set.Ioo (0 : ℝ) 1, ρ ^ (2 * s - 1) * (1 - ρ ^ 2) ^ (β - 1) =
      ProbabilityTheory.beta s β / 2 := by
  have hderiv : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * ρ) (Set.Ioo 0 1) ρ := by
    intro ρ _
    exact ((hasDerivAt_pow 2 ρ).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ ↦ x ^ 2) (Set.Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    nlinarith [hx.1, hy.1]
  have hsub : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      |(ContinuousLinearMap.toSpanSingleton ℝ (2 * ρ)).det| •
        ((ρ ^ 2) ^ (s - 1) * (1 - ρ ^ 2) ^ (β - 1)) =
        2 * (ρ ^ (2 * s - 1) * (1 - ρ ^ 2) ^ (β - 1)) := by
    intro ρ hr
    have hρ : 0 < ρ := hr.1
    rw [ContinuousLinearMap.det_toSpanSingleton, smul_eq_mul, abs_of_pos (by positivity),
      ← Real.rpow_two, ← Real.rpow_mul hρ.le]
    have hpow : ρ * ρ ^ (2 * (s - 1)) = ρ ^ (2 * s - 1) := by
      have heq : 2 * s - 1 = 1 + 2 * (s - 1) := by ring
      rw [heq, Real.rpow_add hρ, Real.rpow_one]
    calc
      2 * ρ * (ρ ^ (2 * (s - 1)) * (1 - ρ ^ (2 : ℝ)) ^ (β - 1))
        = 2 * ((ρ * ρ ^ (2 * (s - 1))) * (1 - ρ ^ (2 : ℝ)) ^ (β - 1)) := by ring
      _ = 2 * (ρ ^ (2 * s - 1) * (1 - ρ ^ (2 : ℝ)) ^ (β - 1)) := by rw [hpow]
  have hbase_int : IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * (1 - u) ^ (β - 1))
      (Set.Ioo (0 : ℝ) 1) volume :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hs, hβ⟩
  have hpull := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_Ioo
    hderiv hinj (fun u : ℝ ↦ u ^ (s - 1) * (1 - u) ^ (β - 1))).1
    (by rwa [sq_image_Ioo_zero_one])
  have hint_two : IntegrableOn (fun ρ : ℝ ↦ 2 * (ρ ^ (2 * s - 1) * (1 - ρ ^ 2) ^ (β - 1)))
      (Set.Ioo (0 : ℝ) 1) volume :=
    IntegrableOn.congr_fun hpull hsub measurableSet_Ioo
  have hint_one : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (2 * s - 1) * (1 - ρ ^ 2) ^ (β - 1))
      (Set.Ioo (0 : ℝ) 1) volume := by
    refine IntegrableOn.congr_fun (hint_two.const_mul (2 : ℝ)⁻¹) (fun ρ _ ↦ ?_) measurableSet_Ioo
    ring
  refine ⟨hint_one, ?_⟩
  have heq := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_Ioo hderiv hinj
    (fun u : ℝ ↦ u ^ (s - 1) * (1 - u) ^ (β - 1))
  rw [sq_image_Ioo_zero_one, setIntegral_congr_fun measurableSet_Ioo hsub, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow hs hβ] at heq
  linarith

private lemma tsum_ringChoose_div_add {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    Summable (fun n : ℕ ↦ Ring.choose (β + n - 1) n / (β + n)) ∧
      ∑' n : ℕ, Ring.choose (β + n - 1) n / (β + n) = Real.pi / Real.sin (β * Real.pi) := by
  let b : ℕ → ℝ := fun n ↦ Ring.choose (β + n - 1) n
  let g : ℕ → ℝ → ℝ := fun n t ↦ b n * t ^ (β + (n : ℝ) - 1)
  have hb_pos : ∀ n : ℕ, 0 < b n := fun n ↦ ringChoose_pos hβ₀ n
  have h_nonneg : ∀ n : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g n t := by
    intro n t ht
    have hb : 0 ≤ b n := (hb_pos n).le
    have ht0 : 0 ≤ t := ht.1.le
    positivity
  have h_sum_pt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ g n t) (t ^ (β - 1) * (1 - t) ^ (-β)) := by
    intro t ht
    have hps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero β
    have ht_ball : t ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_one_iff,
        ← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_of_nonneg ht.1.le]
      exact ht.2
    have hs1 := (hps.hasSum ht_ball).congr_fun fun n ↦
      (FormalMultilinearSeries.ofScalars_apply_eq (fun k ↦ b k) t n).symm
    rw [zero_add] at hs1
    have hs2 := hs1.mul_left (t ^ (β - 1))
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    rw [one_div, ← Real.rpow_neg h1t.le] at hs2
    refine hs2.congr_fun fun n ↦ ?_
    dsimp only [g]
    rw [← Real.rpow_natCast t n]
    have hexp : β + (n : ℝ) - 1 = (β - 1) + (n : ℝ) := by ring
    rw [hexp, Real.rpow_add ht.1]
    ring
  have h_int_term : ∀ n : ℕ, ∫ t in Set.Ioo (0 : ℝ) 1, g n t = b n / (β + n) := by
    intro n
    dsimp only [g]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hgt : -1 < β + (n : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [integral_rpow (Or.inl hgt)]
    have hexp : β + (n : ℝ) - 1 + 1 = β + (n : ℝ) := by ring
    rw [hexp, Real.zero_rpow (by positivity), Real.one_rpow, sub_zero, one_div, div_eq_mul_inv]
  have h_lint :
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (β - 1) * (1 - t) ^ (-β)) =
        ∑' n : ℕ, ENNReal.ofReal (b n / (β + n)) := by
    have h1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (t ^ (β - 1) * (1 - t) ^ (-β)) = ∑' n : ℕ, ENNReal.ofReal (g n t) := by
      intro t ht
      have hsumm : Summable (fun n : ℕ ↦ g n t) := (h_sum_pt t ht).summable
      rw [← (h_sum_pt t ht).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun n ↦ h_nonneg n t ht) hsumm]
    rw [setLIntegral_congr_fun measurableSet_Ioo h1,
      lintegral_tsum
        (fun n ↦ (by fun_prop : Measurable (fun t : ℝ ↦ ENNReal.ofReal (g n t))).aemeasurable)]
    refine tsum_congr fun n ↦ ?_
    have hint_g : IntegrableOn (g n) (Set.Ioo (0 : ℝ) 1) volume := by
      have hgt : -1 < β + (n : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' hgt)
      exact hi.const_mul (b n)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g
      (ae_restrict_of_forall_mem measurableSet_Ioo (h_nonneg n)), h_int_term n]
  have h_beta_val :
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (β - 1) * (1 - t) ^ (-β)) =
        ENNReal.ofReal (Real.pi / Real.sin (β * Real.pi)) := by
    have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
    have hint_b : IntegrableOn (fun t : ℝ ↦ t ^ (β - 1) * (1 - t) ^ (-β))
        (Set.Ioo (0 : ℝ) 1) volume := by
      simpa [sub_eq_add_neg, neg_add_rev] using
        TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hβ₀, h1β⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint_b
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
        have ht0 : 0 ≤ t := ht.1.le
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
        positivity)]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have heq : (fun t : ℝ ↦ t ^ (β - 1) * (1 - t) ^ (-β)) =
        fun t : ℝ ↦ t ^ (β - 1) * (1 - t) ^ ((1 - β) - 1) := by
      ext t
      ring_nf
    rw [heq, TauCeti.integral_rpow_mul_one_sub_rpow hβ₀ h1β, ProbabilityTheory.beta,
      add_sub_cancel, Real.Gamma_one, div_one, Real.Gamma_mul_Gamma_one_sub, mul_comm β Real.pi]
  have h_eq : ∑' n : ℕ, ENNReal.ofReal (b n / (β + n)) =
      ENNReal.ofReal (Real.pi / Real.sin (β * Real.pi)) := by
    rw [← h_lint, h_beta_val]
  have hsin : 0 < Real.sin (β * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hβ₀ Real.pi_pos) (mul_lt_of_lt_one_left Real.pi_pos hβ₁)
  have h_rhs_nonneg : 0 ≤ Real.pi / Real.sin (β * Real.pi) :=
    div_nonneg Real.pi_pos.le hsin.le
  have h_term_nonneg : ∀ n : ℕ, 0 ≤ b n / (β + n) := by
    intro n
    have hb : 0 ≤ b n := (hb_pos n).le
    positivity
  have hsum_terms : Summable (fun n : ℕ ↦ b n / (β + n)) := by
    refine summable_of_sum_le (c := Real.pi / Real.sin (β * Real.pi)) h_term_nonneg fun s ↦ ?_
    have hle : ∑ n ∈ s, ENNReal.ofReal (b n / (β + n)) ≤
        ∑' n : ℕ, ENNReal.ofReal (b n / (β + n)) :=
      sum_le_tsum s
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ h_term_nonneg n), h_eq] at hle
    exact (ENNReal.ofReal_le_ofReal_iff h_rhs_nonneg).mp hle
  refine ⟨hsum_terms, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg h_term_nonneg hsum_terms] at h_eq
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg h_term_nonneg) h_rhs_nonneg).mp h_eq

private lemma integrableOn_and_integral_Ioo_tsum_of_nonneg
    {term : ℕ → ℝ → ℝ} {radFn : ℝ → ℝ} {c_term : ℕ → ℝ} {val : ℝ}
    (h_term_meas : ∀ n : ℕ, AEStronglyMeasurable (term n) (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (h_term_nonneg : ∀ n : ℕ, ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ term n ρ)
    (h_rad_pt : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasSum (fun n : ℕ ↦ term n ρ) (radFn ρ))
    (h_term_int : ∀ n : ℕ, IntegrableOn (term n) (Set.Ioo (0 : ℝ) 1) volume ∧
      ∫ ρ in Set.Ioo (0 : ℝ) 1, term n ρ = c_term n)
    (h_sum_c : Summable c_term ∧ ∑' n : ℕ, c_term n = val)
    (hval : 0 ≤ val) :
    IntegrableOn radFn (Set.Ioo (0 : ℝ) 1) volume ∧
      ∫ ρ in Set.Ioo (0 : ℝ) 1, radFn ρ = val := by
  have hc_nonneg : ∀ n : ℕ, 0 ≤ c_term n := fun n ↦
    (h_term_int n).2 ▸ setIntegral_nonneg measurableSet_Ioo (h_term_nonneg n)
  have h_lint :
      ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (radFn ρ) = ENNReal.ofReal val := by
    have h1 : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (radFn ρ) = ∑' n : ℕ, ENNReal.ofReal (term n ρ) := fun ρ hρ ↦ by
      rw [← (h_rad_pt ρ hρ).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun n ↦ h_term_nonneg n ρ hρ) (h_rad_pt ρ hρ).summable]
    rw [setLIntegral_congr_fun measurableSet_Ioo h1,
      lintegral_tsum (fun n ↦ (h_term_meas n).aemeasurable.ennreal_ofReal)]
    have hterm_lint : ∀ n : ℕ,
        ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (term n ρ) = ENNReal.ofReal (c_term n) :=
      fun n ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (h_term_int n).1
          (ae_restrict_of_forall_mem measurableSet_Ioo (h_term_nonneg n)), (h_term_int n).2]
    simp_rw [hterm_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg hc_nonneg h_sum_c.1, h_sum_c.2]
  have h_meas : AEStronglyMeasurable radFn (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun N ↦ (Finset.aestronglyMeasurable_sum (Finset.range N) fun n _ ↦ h_term_meas n)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    simpa using (h_rad_pt ρ hρ).tendsto_sum_nat
  have h_nonneg : ∀ᵐ ρ ∂volume.restrict (Set.Ioo (0 : ℝ) 1), 0 ≤ radFn ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    rw [← (h_rad_pt ρ hρ).tsum_eq]
    exact tsum_nonneg fun n ↦ h_term_nonneg n ρ hρ
  have h_int : IntegrableOn radFn (Set.Ioo (0 : ℝ) 1) volume :=
    ⟨h_meas, by rw [hasFiniteIntegral_iff_ofReal h_nonneg, h_lint]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨h_int, ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal h_int h_nonneg
  rw [h_lint] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae h_nonneg) hval).mp h1

private noncomputable def mobiusDisk (r : ℝ) (w : ℂ) : ℂ :=
  ((r : ℂ) - w) / (1 - (r : ℂ) * w)

private lemma mobiusDisk_denom_ne_zero {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    1 - (r : ℂ) * w ≠ 0 := by
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hnorm : ‖(r : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀]
    nlinarith [norm_nonneg w]
  intro h
  have h1 : (1 : ℂ) = (r : ℂ) * w := sub_eq_zero.mp h
  rw [← h1, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma one_sub_norm_mobiusDisk_sq {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    1 - ‖mobiusDisk r w‖ ^ 2 = (1 - r ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - (r : ℂ) * w‖ ^ 2 := by
  have hd : 1 - (r : ℂ) * w ≠ 0 := mobiusDisk_denom_ne_zero hr₀ hr₁ hw
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  dsimp only [mobiusDisk]
  rw [map_div₀]
  have hdpos : 0 < Complex.normSq (1 - (r : ℂ) * w) := Complex.normSq_pos.mpr hd
  have hnum : Complex.normSq (1 - (r : ℂ) * w) - Complex.normSq ((r : ℂ) - w) =
      (1 - r ^ 2) * (1 - Complex.normSq w) := by
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_pow,
      ← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj]
    simp only [map_sub, map_mul, map_one, Complex.conj_ofReal]
    ring
  rw [one_sub_div hdpos.ne', hnum]

private lemma mobiusDisk_mem_ball {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    mobiusDisk r w ∈ Metric.ball (0 : ℂ) 1 := by
  have hd : 1 - (r : ℂ) * w ≠ 0 := mobiusDisk_denom_ne_zero hr₀ hr₁ hw
  have h1 := one_sub_norm_mobiusDisk_sq hr₀ hr₁ hw
  rw [Metric.mem_ball, dist_zero_right] at hw ⊢
  have hpos : 0 < 1 - ‖mobiusDisk r w‖ ^ 2 := by
    rw [h1]
    have h1r : 0 < 1 - r ^ 2 := by nlinarith
    have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hd2 : 0 < ‖1 - (r : ℂ) * w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
    positivity
  nlinarith [norm_nonneg (mobiusDisk r w)]

private lemma mobiusDisk_involutive {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    mobiusDisk r (mobiusDisk r w) = w := by
  have hd1 := mobiusDisk_denom_ne_zero hr₀ hr₁ hw
  have hr2 : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by nlinarith : (1 : ℝ) - r ^ 2 ≠ 0)
  dsimp only [mobiusDisk]
  have hd2 : 1 - (r : ℂ) * (((r : ℂ) - w) / (1 - (r : ℂ) * w)) ≠ 0 := by
    intro h
    rw [sub_eq_zero, ← mul_div_assoc, eq_div_iff hd1] at h
    apply hr2
    linear_combination h
  rw [div_eq_iff hd2]
  field_simp [hd1]
  ring

private lemma norm_sub_mobiusDisk {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖(r : ℂ) - mobiusDisk r w‖ = (1 - r ^ 2) * ‖w‖ / ‖1 - (r : ℂ) * w‖ := by
  have hd := mobiusDisk_denom_ne_zero hr₀ hr₁ hw
  have heq : (r : ℂ) - mobiusDisk r w = (((1 - r ^ 2 : ℝ) : ℂ) * w) / (1 - (r : ℂ) * w) := by
    dsimp only [mobiusDisk]; push_cast; field_simp [hd]; ring
  rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]

private lemma hasDerivAt_mobiusDisk {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (mobiusDisk r) (-((1 - (r : ℂ) ^ 2) / (1 - (r : ℂ) * w) ^ 2)) w := by
  have hd := mobiusDisk_denom_ne_zero hr₀ hr₁ hw
  have h1 : HasDerivAt (fun z : ℂ ↦ (r : ℂ) - z) (-1) w := by
    simpa using (hasDerivAt_id w).const_sub (r : ℂ)
  have h2 : HasDerivAt (fun z : ℂ ↦ 1 - (r : ℂ) * z) (-(r : ℂ)) w := by
    simpa using ((hasDerivAt_id w).const_mul (r : ℂ)).const_sub (1 : ℂ)
  refine (h1.div h2 hd).congr_deriv ?_
  field_simp [hd]; ring

private lemma det_fderiv_realChart_mobiusDisk {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) {p : ℝ × ℝ}
    (hw : Complex.equivRealProdCLM.symm p ∈ Metric.ball (0 : ℂ) 1) :
    (fderiv ℝ (TauCeti.Complex.realChart (mobiusDisk r)) p).det =
      (1 - r ^ 2) ^ 2 / ‖1 - (r : ℂ) * Complex.equivRealProdCLM.symm p‖ ^ 4 := by
  rw [TauCeti.Complex.det_fderiv_realChart (hasDerivAt_mobiusDisk hr₀ hr₁ hw),
    Complex.normSq_neg, Complex.normSq_div, map_pow Complex.normSq,
    ← Complex.sq_norm (1 - (r : ℂ) * Complex.equivRealProdCLM.symm p),
    ← Complex.sq_norm ((1 : ℂ) - (r : ℂ) ^ 2)]
  have h1r : ‖(1 : ℂ) - (r : ℂ) ^ 2‖ = 1 - r ^ 2 := by
    have hcast : ((1 - r ^ 2 : ℝ) : ℂ) = (1 : ℂ) - (r : ℂ) ^ 2 := by push_cast; ring
    rw [← hcast, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
  rw [h1r]; ring

private lemma closedBall_ae_eq_ball_complex :
    (Metric.closedBall (0 : ℂ) 1 : Set ℂ) =ᵐ[volume] Metric.ball (0 : ℂ) 1 := by
  have hsphere : volume (Metric.sphere (0 : ℂ) 1) = 0 := Measure.addHaar_sphere volume 0 1
  rw [ae_eq_set]
  constructor
  · refine measure_mono_null (fun z hz ↦ ?_) hsphere
    simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
      not_lt] at hz
    simp [le_antisymm hz.1 hz.2]
  · refine measure_mono_null (fun z hz ↦ ?_) measure_empty
    simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right] at hz
    exact False.elim (hz.2 hz.1.le)

private lemma mobius_integrand_transform {β r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ((1 - r ^ 2) ^ 2 / ‖1 - (r : ℂ) * w‖ ^ 4) *
      (‖(r : ℂ) - mobiusDisk r w‖ ^ (-2 * β) * (1 - ‖mobiusDisk r w‖ ^ 2) ^ (β - 1)) =
    (1 - r ^ 2) ^ (1 - β) *
      (‖1 - (r : ℂ) * w‖ ^ (-2 : ℝ) * ‖w‖ ^ (-2 * β) * (1 - ‖w‖ ^ 2) ^ (β - 1)) := by
  rw [norm_sub_mobiusDisk hr₀ hr₁ hw, one_sub_norm_mobiusDisk_sq hr₀ hr₁ hw]
  have hd : 1 - (r : ℂ) * w ≠ 0 := mobiusDisk_denom_ne_zero hr₀ hr₁ hw
  have hd_pos : 0 < ‖1 - (r : ℂ) * w‖ := norm_pos_iff.mpr hd
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by
    rw [Metric.mem_ball, dist_zero_right] at hw
    nlinarith [norm_nonneg w]
  rw [Real.div_rpow (by positivity) hd_pos.le, Real.mul_rpow h1r.le (norm_nonneg w),
    Real.div_rpow (by positivity) (sq_nonneg _), Real.mul_rpow h1r.le h1w.le,
    ← Real.rpow_natCast ‖1 - (r : ℂ) * w‖ 2, ← Real.rpow_mul hd_pos.le,
    ← Real.rpow_natCast (1 - r ^ 2) 2, ← Real.rpow_natCast ‖1 - (r : ℂ) * w‖ 4]
  have hp1 : (1 - r ^ 2) ^ (2 : ℝ) * (1 - r ^ 2) ^ (-2 * β) * (1 - r ^ 2) ^ (β - 1) =
      (1 - r ^ 2) ^ (1 - β) := by
    rw [← Real.rpow_add h1r, ← Real.rpow_add h1r]; congr 1; ring
  have hp2 : ‖1 - (r : ℂ) * w‖ ^ (-(4 : ℝ)) *
      (‖1 - (r : ℂ) * w‖ ^ (-2 * β))⁻¹ * (‖1 - (r : ℂ) * w‖ ^ ((2 : ℝ) * (β - 1)))⁻¹ =
      ‖1 - (r : ℂ) * w‖ ^ (-2 : ℝ) := by
    rw [← Real.rpow_neg hd_pos.le, ← Real.rpow_neg hd_pos.le, ← Real.rpow_add hd_pos,
      ← Real.rpow_add hd_pos]; congr 1; ring
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hd_pos.le, ← hp1, ← hp2]
  ring_nf

private lemma integrableOn_and_integral_mobius_pullback {β r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (IntegrableOn (fun y : ℂ ↦ ‖(r : ℂ) - y‖ ^ (-2 * β) * (1 - ‖y‖ ^ 2) ^ (β - 1))
        (Metric.closedBall 0 1) volume ↔
      IntegrableOn (fun w : ℂ ↦
          ‖1 - (r : ℂ) * w‖ ^ (-2 : ℝ) * ‖w‖ ^ (-2 * β) * (1 - ‖w‖ ^ 2) ^ (β - 1))
        (Metric.closedBall 0 1) volume) ∧
    (IntegrableOn (fun w : ℂ ↦
          ‖1 - (r : ℂ) * w‖ ^ (-2 : ℝ) * ‖w‖ ^ (-2 * β) * (1 - ‖w‖ ^ 2) ^ (β - 1))
        (Metric.closedBall 0 1) volume →
      ∫ y in Metric.closedBall (0 : ℂ) 1,
          ‖(r : ℂ) - y‖ ^ (-2 * β) * (1 - ‖y‖ ^ 2) ^ (β - 1) =
        (1 - r ^ 2) ^ (1 - β) * ∫ w in Metric.closedBall (0 : ℂ) 1,
          ‖1 - (r : ℂ) * w‖ ^ (-2 : ℝ) * ‖w‖ ^ (-2 * β) * (1 - ‖w‖ ^ 2) ^ (β - 1)) := by
  let g : ℂ → ℝ := fun y ↦ ‖(r : ℂ) - y‖ ^ (-2 * β) * (1 - ‖y‖ ^ 2) ^ (β - 1)
  let h : ℂ → ℝ := fun w ↦
    ‖1 - (r : ℂ) * w‖ ^ (-2 : ℝ) * ‖w‖ ^ (-2 * β) * (1 - ‖w‖ ^ 2) ^ (β - 1)
  let Sℝ : Set (ℝ × ℝ) := Complex.equivRealProdCLM '' Metric.ball (0 : ℂ) 1
  have hSℝ_meas : MeasurableSet Sℝ :=
    (Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ Metric.isOpen_ball).measurableSet
  let φℝ := TauCeti.Complex.realChart (mobiusDisk r)
  have himg_Sℝ : φℝ '' Sℝ = Sℝ := by
    ext p
    simp only [Sℝ, φℝ, Set.mem_image]
    constructor
    · rintro ⟨q, ⟨w, hw, rfl⟩, rfl⟩
      rw [TauCeti.Complex.realChart_equivRealProdCLM]
      exact ⟨mobiusDisk r w, mobiusDisk_mem_ball hr₀ hr₁ hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨Complex.equivRealProdCLM (mobiusDisk r w),
        ⟨mobiusDisk r w, mobiusDisk_mem_ball hr₀ hr₁ hw, rfl⟩, ?_⟩
      rw [TauCeti.Complex.realChart_equivRealProdCLM, mobiusDisk_involutive hr₀ hr₁ hw]
  have hinj_Sℝ : Set.InjOn φℝ Sℝ := by
    rintro p₁ ⟨w₁, hw₁, rfl⟩ p₂ ⟨w₂, hw₂, rfl⟩ heq
    dsimp only [φℝ] at heq
    rw [TauCeti.Complex.realChart_equivRealProdCLM,
      TauCeti.Complex.realChart_equivRealProdCLM] at heq
    have h2 := congr_arg (mobiusDisk r) (Complex.equivRealProdCLM.injective heq)
    rw [mobiusDisk_involutive hr₀ hr₁ hw₁, mobiusDisk_involutive hr₀ hr₁ hw₂] at h2
    rw [h2]
  have hderiv_Sℝ : ∀ p ∈ Sℝ, HasFDerivWithinAt φℝ (fderiv ℝ φℝ p) Sℝ p := by
    rintro p ⟨w, hw, rfl⟩
    have hhd : HasDerivAt (mobiusDisk r)
        (-((1 - (r : ℂ) ^ 2) / (1 - (r : ℂ) * Complex.equivRealProdCLM.symm
          (Complex.equivRealProdCLM w)) ^ 2))
        (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM w)) := by
      rw [Complex.equivRealProdCLM.symm_apply_apply]
      exact hasDerivAt_mobiusDisk hr₀ hr₁ hw
    have hfd := TauCeti.Complex.hasFDerivAt_realChart hhd
    dsimp only [φℝ]
    rw [hfd.fderiv]
    exact hfd.hasFDerivWithinAt
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hemb := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have hpre_ball : Complex.measurableEquivRealProd.symm ⁻¹' Metric.ball (0 : ℂ) 1 = Sℝ := by
    ext p
    simp only [Sℝ, Set.mem_preimage, Complex.measurableEquivRealProd_symm_apply, Set.mem_image]
    exact ⟨fun hp ↦ ⟨Complex.equivRealProdCLM.symm p, hp,
        Complex.equivRealProdCLM.apply_symm_apply p⟩,
      fun ⟨w, hw, hwp⟩ ↦ by simpa [← hwp] using hw⟩
  have hpull_eq : ∀ p ∈ Sℝ,
      |(fderiv ℝ φℝ p).det| • g (Complex.measurableEquivRealProd.symm (φℝ p)) =
        (1 - r ^ 2) ^ (1 - β) * h (Complex.measurableEquivRealProd.symm p) := by
    rintro p ⟨w, hw, rfl⟩
    have hw' :
        Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM w) ∈ Metric.ball (0 : ℂ) 1 := by
      rwa [Complex.equivRealProdCLM.symm_apply_apply]
    change |(fderiv ℝ φℝ (Complex.equivRealProdCLM w)).det| •
        g (Complex.equivRealProdCLM.symm (φℝ (Complex.equivRealProdCLM w))) =
      (1 - r ^ 2) ^ (1 - β) * h (Complex.measurableEquivRealProd.symm (Complex.equivRealProdCLM w))
    rw [det_fderiv_realChart_mobiusDisk hr₀ hr₁ hw',
      TauCeti.Complex.equivRealProdCLM_symm_realChart,
      Complex.equivRealProdCLM.symm_apply_apply, abs_of_nonneg (by positivity), smul_eq_mul]
    exact mobius_integrand_transform hr₀ hr₁ hw
  have h_iff_ball :
      IntegrableOn g (Metric.ball 0 1) volume ↔ IntegrableOn h (Metric.ball 0 1) volume := by
    rw [← hmp.integrableOn_comp_preimage hemb (s := Metric.ball 0 1),
      ← hmp.integrableOn_comp_preimage hemb (f := h) (s := Metric.ball 0 1),
      hpre_ball]
    conv_lhs => rw [← himg_Sℝ]
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hSℝ_meas hderiv_Sℝ hinj_Sℝ]
    dsimp only [Function.comp_apply]
    rw [integrableOn_congr_fun hpull_eq hSℝ_meas]
    have h1r : (1 - r ^ 2) ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos (by nlinarith) _).ne'
    exact integrable_const_mul_iff h1r.isUnit (fun p ↦ h (Complex.measurableEquivRealProd.symm p))
  have h_iff : IntegrableOn g (Metric.closedBall 0 1) volume ↔
      IntegrableOn h (Metric.closedBall 0 1) volume := by
    rw [integrableOn_congr_set_ae closedBall_ae_eq_ball_complex,
      integrableOn_congr_set_ae closedBall_ae_eq_ball_complex]
    exact h_iff_ball
  refine ⟨h_iff, fun _ ↦ ?_⟩
  rw [setIntegral_congr_set closedBall_ae_eq_ball_complex,
    setIntegral_congr_set closedBall_ae_eq_ball_complex,
    ← hmp.setIntegral_preimage_emb hemb g (Metric.ball 0 1),
    ← hmp.setIntegral_preimage_emb hemb h (Metric.ball 0 1),
    hpre_ball]
  conv_lhs => rw [← himg_Sℝ]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hSℝ_meas hderiv_Sℝ hinj_Sℝ
      (fun p ↦ g (Complex.measurableEquivRealProd.symm p)),
    setIntegral_congr_fun hSℝ_meas hpull_eq, integral_const_mul]

private lemma integrableOn_and_integral_unitDisk_riesz_of_lt_one {β r : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    IntegrableOn (fun y : ℂ ↦ ‖(r : ℂ) - y‖ ^ (-2 * β) * (1 - ‖y‖ ^ 2) ^ (β - 1))
        (Metric.closedBall 0 1) volume ∧
      ∫ y in Metric.closedBall (0 : ℂ) 1,
          ‖(r : ℂ) - y‖ ^ (-2 * β) * (1 - ‖y‖ ^ 2) ^ (β - 1) =
        Real.pi ^ 2 / Real.sin (β * Real.pi) := by
  let h : ℂ → ℝ := fun w ↦
    ‖1 - (r : ℂ) * w‖ ^ (-2 : ℝ) * ‖w‖ ^ (-2 * β) * (1 - ‖w‖ ^ 2) ^ (β - 1)
  have hps' : HasFPowerSeriesOnBall (fun z : ℂ ↦ 1 / (1 - z))
      (.ofScalars ℂ fun n : ℕ ↦ ((1 : ℝ) : ℂ)) 0 1 := by
    have hps := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (1 : ℂ)
    have hfun : (fun z : ℂ ↦ 1 / (1 - z) ^ (1 : ℂ)) = fun z : ℂ ↦ 1 / (1 - z) := by
      ext z; simp
    have hser : (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ Ring.choose ((1 : ℂ) + n - 1) n) =
        FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ ((1 : ℝ) : ℂ) := by
      congr 1; ext n
      rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
        ← Complex.ofReal_sub, ← Complex.ofReal_choose]
      congr 1
      have harg : (1 : ℝ) + (n : ℝ) - 1 = (n : ℝ) := by ring
      rw [harg, Ring.choose_natCast (R := ℝ) n n, Nat.choose_self, Nat.cast_one]
    rwa [hfun, hser] at hps
  have h_ang_eval : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      IntegrableOn (fun θ : ℝ ↦ h (circleMap 0 ρ θ)) (Set.Ioo (-Real.pi) Real.pi) volume ∧
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, h (circleMap 0 ρ θ) =
          (2 * Real.pi) * (ρ ^ (-2 * β) * (1 - ρ ^ 2) ^ (β - 1) * ∑' n : ℕ, (r * ρ) ^ (2 * n)) := by
    intro ρ hρ
    have hrρ₀ : 0 ≤ r * ρ := mul_nonneg hr₀ hρ.1.le
    have hrρ₁ : r * ρ < 1 := by nlinarith [hρ.1, hρ.2]
    have hparseval := integral_Ioo_normSq_powerSeries_circleMap hrρ₀ hrρ₁ hps'
    have h_eq_θ : ∀ θ : ℝ,
        h (circleMap 0 ρ θ) =
          (ρ ^ (-2 * β) * (1 - ρ ^ 2) ^ (β - 1)) *
            ‖(fun z : ℂ ↦ 1 / (1 - z)) (circleMap 0 (r * ρ) θ)‖ ^ 2 := by
      intro θ
      dsimp only [h]
      rw [norm_circleMap_zero, abs_of_pos hρ.1]
      have hcm : (r : ℂ) * circleMap 0 ρ θ = circleMap 0 (r * ρ) θ := by
        simp [circleMap, mul_assoc]
      rw [hcm, norm_div, norm_one, one_div, inv_pow, ← Real.rpow_natCast ‖_‖ 2,
        ← Real.rpow_neg (norm_nonneg _)]
      ring_nf
    have hint_θ : IntegrableOn (fun θ : ℝ ↦ h (circleMap 0 ρ θ))
        (Set.Ioo (-Real.pi) Real.pi) volume := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
      refine Continuous.continuousOn ?_
      have hne : ∀ θ : ℝ, 1 - (r : ℂ) * circleMap 0 ρ θ ≠ 0 := by
        intro θ hzero
        have hcm : (r : ℂ) * circleMap 0 ρ θ = circleMap 0 (r * ρ) θ := by
          simp [circleMap, mul_assoc]
        rw [hcm] at hzero
        have h1 : (1 : ℂ) = circleMap 0 (r * ρ) θ := sub_eq_zero.mp hzero
        have h2 := congr_arg norm h1
        rw [norm_circleMap_zero, abs_of_nonneg hrρ₀, norm_one] at h2
        linarith
      dsimp only [h]; simp only [norm_circleMap_zero, abs_of_pos hρ.1]
      have h1 : Continuous (fun θ : ℝ ↦ ‖1 - (r : ℂ) * circleMap 0 ρ θ‖ ^ (-2 : ℝ)) :=
        (by fun_prop : Continuous (fun θ : ℝ ↦ ‖1 - (r : ℂ) * circleMap 0 ρ θ‖)).rpow_const
          fun θ ↦ Or.inl (norm_ne_zero_iff.mpr (hne θ))
      exact (h1.mul continuous_const).mul continuous_const
    refine ⟨hint_θ, ?_⟩
    simp_rw [h_eq_θ, one_pow, one_mul] at hparseval ⊢
    rw [integral_const_mul, hparseval.2]; ring
  let term : ℕ → ℝ → ℝ := fun n ρ ↦
    (2 * Real.pi * r ^ (2 * n)) * (ρ ^ (2 * ((n : ℝ) + 1 - β) - 1) * (1 - ρ ^ 2) ^ (β - 1))
  let c_term : ℕ → ℝ := fun n ↦
    (Real.pi ^ 2 / Real.sin (β * Real.pi)) * (Ring.choose ((1 - β) + n - 1) n * (r ^ 2) ^ n)
  have h_term_int : ∀ n : ℕ,
      IntegrableOn (term n) (Set.Ioo (0 : ℝ) 1) volume ∧
        ∫ ρ in Set.Ioo (0 : ℝ) 1, term n ρ = c_term n := by
    intro n
    have hs : 0 < (n : ℝ) + 1 - β := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hbeta := integral_Ioo_rpow_mul_one_sub_sq_rpow hs hβ₀
    refine ⟨hbeta.1.const_mul _, ?_⟩
    dsimp only [term, c_term]
    rw [integral_const_mul, hbeta.2, ProbabilityTheory.beta,
      ringChoose_eq_gamma_div (sub_pos.mpr hβ₁) n]
    have hexp1 : (n : ℝ) + 1 - β + β = (n : ℝ) + 1 := by ring
    have hexp2 : 1 - β + (n : ℝ) = (n : ℝ) + 1 - β := by ring
    rw [hexp1, hexp2, Real.Gamma_nat_eq_factorial n, ← pow_mul, mul_comm 2 n]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hG1 : Real.Gamma (1 - β) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)).ne'
    have hrefl := gamma_mul_gamma_one_sub_eq_pi_div_sin β
    calc
      2 * Real.pi * r ^ (n * 2) *
          (Real.Gamma ((n : ℝ) + 1 - β) * Real.Gamma β / (n.factorial : ℝ) / 2)
        = Real.pi * (Real.Gamma (1 - β) * Real.Gamma β) *
            (Real.Gamma ((n : ℝ) + 1 - β) / ((n.factorial : ℝ) * Real.Gamma (1 - β)) *
              r ^ (n * 2)) := by
          field_simp [hfac, hG1]
      _ = Real.pi ^ 2 / Real.sin (β * Real.pi) *
            (Real.Gamma ((n : ℝ) + 1 - β) / ((n.factorial : ℝ) * Real.Gamma (1 - β)) *
              r ^ (n * 2)) := by
          rw [hrefl]; ring
  have h_sum_rad : Summable c_term ∧
      ∑' n : ℕ, c_term n = (Real.pi ^ 2 / Real.sin (β * Real.pi)) * (1 - r ^ 2) ^ (β - 1) := by
    have hps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 - β)
    have hr2_ball : r ^ 2 ∈ Metric.eball (0 : ℝ) 1 := by
      simp only [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_one_iff,
        ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one, Real.norm_of_nonneg (sq_nonneg r)]
      nlinarith
    have hs1 : HasSum (fun n : ℕ ↦ Ring.choose ((1 - β) + n - 1) n * (r ^ 2) ^ n)
        (1 / (1 - r ^ 2) ^ (1 - β)) := by
      have hsum0 := hps.hasSum hr2_ball
      rw [zero_add] at hsum0
      refine hsum0.congr_fun fun n ↦ ?_
      exact (FormalMultilinearSeries.ofScalars_apply_eq
        (fun k ↦ Ring.choose ((1 - β) + k - 1) k) (r ^ 2) n).symm
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hpow_eq : 1 / (1 - r ^ 2) ^ (1 - β) = (1 - r ^ 2) ^ (β - 1) := by
      rw [one_div, ← Real.rpow_neg h1r2.le]; congr 1; ring
    rw [hpow_eq] at hs1
    have hs2 := hs1.mul_left (Real.pi ^ 2 / Real.sin (β * Real.pi))
    exact ⟨hs2.summable, hs2.tsum_eq⟩
  let radFn : ℝ → ℝ := fun ρ ↦ ρ * ∫ θ in Set.Ioo (-Real.pi) Real.pi, h (circleMap 0 ρ θ)
  have h_rad_pt : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasSum (fun n : ℕ ↦ term n ρ) (radFn ρ) := by
    intro ρ hρ
    dsimp only [radFn]
    rw [(h_ang_eval ρ hρ).2, ← mul_assoc, ← mul_assoc]
    have hgeom : HasSum (fun n : ℕ ↦ (r * ρ) ^ (2 * n)) (∑' n : ℕ, (r * ρ) ^ (2 * n)) := by
      have hg : Summable (fun n : ℕ ↦ ((r * ρ) ^ 2) ^ n) := by
        refine summable_geometric_of_lt_one (sq_nonneg _) ?_
        have hlt : r * ρ < 1 := by nlinarith [hρ.1, hρ.2]
        nlinarith [mul_nonneg hr₀ hρ.1.le]
      simpa [pow_mul] using hg.hasSum
    have hmul := hgeom.mul_left (ρ * ((2 * Real.pi) * (ρ ^ (-2 * β) * (1 - ρ ^ 2) ^ (β - 1))))
    rw [← mul_assoc] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    dsimp only [term]
    rw [mul_pow, ← Real.rpow_natCast ρ (2 * n)]
    have hexp : 2 * ((n : ℝ) + 1 - β) - 1 = 1 + (-2 * β + (2 * n : ℕ)) := by push_cast; ring
    rw [hexp, Real.rpow_add hρ.1, Real.rpow_one, Real.rpow_add hρ.1]; ring
  have hsin : 0 < Real.sin (β * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hβ₀ Real.pi_pos) (mul_lt_of_lt_one_left Real.pi_pos hβ₁)
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have h_rad := integrableOn_and_integral_Ioo_tsum_of_nonneg
    (fun n ↦ (by fun_prop : Measurable (term n)).aestronglyMeasurable)
    (fun n ρ hρ ↦ by
      dsimp only [term]
      have hρ0 : 0 ≤ ρ := hρ.1.le
      have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
      positivity)
    h_rad_pt h_term_int h_sum_rad (by positivity)
  have h_h_int : IntegrableOn h (Metric.closedBall 0 1) volume := by
    refine integrableOn_closedBall_of_polar_nonneg (by fun_prop) (fun w hw ↦ ?_)
      (fun ρ hρ ↦ (h_ang_eval ρ hρ).1) h_rad.1
    dsimp only [h]; rw [Metric.mem_ball, dist_zero_right] at hw
    have h1w : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    positivity
  have hmob := integrableOn_and_integral_mobius_pullback (β := β) hr₀ hr₁
  refine ⟨hmob.1.mpr h_h_int, ?_⟩
  rw [hmob.2 h_h_int, integral_closedBall_of_polar h_h_int, h_rad.2]
  have hcancel : (1 - r ^ 2) ^ (1 - β) * (1 - r ^ 2) ^ (β - 1) = 1 := by
    rw [← Real.rpow_add h1r]; ring_nf; exact Real.rpow_zero _
  calc
    (1 - r ^ 2) ^ (1 - β) *
        ((Real.pi ^ 2 / Real.sin (β * Real.pi)) * (1 - r ^ 2) ^ (β - 1))
      = (Real.pi ^ 2 / Real.sin (β * Real.pi)) *
          ((1 - r ^ 2) ^ (1 - β) * (1 - r ^ 2) ^ (β - 1)) := by
        ring
    _ = Real.pi ^ 2 / Real.sin (β * Real.pi) := by rw [hcancel, mul_one]

private lemma integrableOn_and_integral_unitDisk_riesz_of_one {β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    IntegrableOn (fun y : ℂ ↦ ‖(1 : ℂ) - y‖ ^ (-2 * β) * (1 - ‖y‖ ^ 2) ^ (β - 1))
        (Metric.closedBall 0 1) volume ∧
      ∫ y in Metric.closedBall (0 : ℂ) 1,
          ‖(1 : ℂ) - y‖ ^ (-2 * β) * (1 - ‖y‖ ^ 2) ^ (β - 1) =
        Real.pi ^ 2 / Real.sin (β * Real.pi) := by
  let h : ℂ → ℝ := fun w ↦ ‖(1 : ℂ) - w‖ ^ (-2 * β) * (1 - ‖w‖ ^ 2) ^ (β - 1)
  let b : ℕ → ℝ := fun n ↦ Ring.choose (β + n - 1) n
  have hb_pos : ∀ n : ℕ, 0 < b n := fun n ↦ ringChoose_pos hβ₀ n
  have hps' : HasFPowerSeriesOnBall (fun z : ℂ ↦ 1 / (1 - z) ^ (β : ℂ))
      (.ofScalars ℂ fun n : ℕ ↦ (b n : ℂ)) 0 1 := by
    have hps := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (β : ℂ)
    have hser : (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ Ring.choose ((β : ℂ) + n - 1) n) =
        FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ (b n : ℂ) := by
      congr 1; ext n
      simp only [b, Complex.ofReal_choose, Complex.ofReal_sub, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one]
    rwa [hser] at hps
  have h_ang_eval : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      IntegrableOn (fun θ : ℝ ↦ h (circleMap 0 ρ θ)) (Set.Ioo (-Real.pi) Real.pi) volume ∧
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, h (circleMap 0 ρ θ) =
          (2 * Real.pi) * ((1 - ρ ^ 2) ^ (β - 1) * ∑' n : ℕ, b n ^ 2 * ρ ^ (2 * n)) := by
    intro ρ hρ
    have hparseval := integral_Ioo_normSq_powerSeries_circleMap hρ.1.le hρ.2 hps'
    have h_eq_θ : ∀ θ : ℝ,
        h (circleMap 0 ρ θ) =
          (1 - ρ ^ 2) ^ (β - 1) *
            ‖(fun z : ℂ ↦ 1 / (1 - z) ^ (β : ℂ)) (circleMap 0 ρ θ)‖ ^ 2 := by
      intro θ
      dsimp only [h]
      rw [norm_circleMap_zero, abs_of_pos hρ.1, norm_div, norm_one, Complex.norm_cpow_real,
        one_div, inv_pow, ← Real.rpow_natCast (‖1 - circleMap 0 ρ θ‖ ^ β) 2,
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
      ring_nf
    have hint_θ : IntegrableOn (fun θ : ℝ ↦ h (circleMap 0 ρ θ))
        (Set.Ioo (-Real.pi) Real.pi) volume := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
      refine Continuous.continuousOn ?_
      have hne : ∀ θ : ℝ, 1 - circleMap 0 ρ θ ≠ 0 := by
        intro θ hzero
        have h1 : (1 : ℂ) = circleMap 0 ρ θ := sub_eq_zero.mp hzero
        have h2 := congr_arg norm h1
        rw [norm_circleMap_zero, abs_of_pos hρ.1, norm_one] at h2
        linarith [hρ.2]
      dsimp only [h]; simp only [norm_circleMap_zero, abs_of_pos hρ.1]
      have h1 : Continuous (fun θ : ℝ ↦ ‖1 - circleMap 0 ρ θ‖ ^ (-2 * β)) :=
        (by fun_prop : Continuous (fun θ : ℝ ↦ ‖1 - circleMap 0 ρ θ‖)).rpow_const
          fun θ ↦ Or.inl (norm_ne_zero_iff.mpr (hne θ))
      exact h1.mul continuous_const
    refine ⟨hint_θ, ?_⟩
    simp_rw [h_eq_θ]
    rw [integral_const_mul, hparseval.2]; ring
  let term : ℕ → ℝ → ℝ := fun n ρ ↦
    (2 * Real.pi * b n ^ 2) * (ρ ^ (2 * ((n : ℝ) + 1) - 1) * (1 - ρ ^ 2) ^ (β - 1))
  let c_term : ℕ → ℝ := fun n ↦ Real.pi * (b n / (β + n))
  have h_term_int : ∀ n : ℕ,
      IntegrableOn (term n) (Set.Ioo (0 : ℝ) 1) volume ∧
        ∫ ρ in Set.Ioo (0 : ℝ) 1, term n ρ = c_term n := by
    intro n
    have hs : 0 < (n : ℝ) + 1 := by positivity
    have hbeta := integral_Ioo_rpow_mul_one_sub_sq_rpow hs hβ₀
    refine ⟨hbeta.1.const_mul _, ?_⟩
    dsimp only [term, c_term]
    rw [integral_const_mul, hbeta.2, ProbabilityTheory.beta]
    have hexp1 : (n : ℝ) + 1 + β = (β + n) + 1 := by ring
    rw [hexp1, Real.Gamma_nat_eq_factorial n, Real.Gamma_add_one (by positivity)]
    have hbn_def : b n = Real.Gamma (β + n) / ((n.factorial : ℝ) * Real.Gamma β) :=
      ringChoose_eq_gamma_div hβ₀ n
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ₀).ne'
    have hGn : Real.Gamma (β + n) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hβn : β + (n : ℝ) ≠ 0 := by positivity
    rw [hbn_def]
    field_simp [hfac, hGβ, hGn, hβn]
  have h_tsum := tsum_ringChoose_div_add hβ₀ hβ₁
  have h_sum_c : Summable c_term ∧
      ∑' n : ℕ, c_term n = Real.pi ^ 2 / Real.sin (β * Real.pi) := by
    refine ⟨h_tsum.1.mul_left Real.pi, ?_⟩
    dsimp only [c_term]; rw [tsum_mul_left, h_tsum.2]; ring
  let radFn : ℝ → ℝ := fun ρ ↦ ρ * ∫ θ in Set.Ioo (-Real.pi) Real.pi, h (circleMap 0 ρ θ)
  have h_rad_pt : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasSum (fun n : ℕ ↦ term n ρ) (radFn ρ) := by
    intro ρ hρ
    dsimp only [radFn]
    rw [(h_ang_eval ρ hρ).2, ← mul_assoc, ← mul_assoc]
    have hsum_sq := (integral_Ioo_normSq_powerSeries_circleMap hρ.1.le hρ.2 hps').1.hasSum
    have hmul := hsum_sq.mul_left (ρ * ((2 * Real.pi) * (1 - ρ ^ 2) ^ (β - 1)))
    rw [← mul_assoc] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    dsimp only [term]
    rw [← Real.rpow_natCast ρ (2 * n)]
    have hexp : 2 * ((n : ℝ) + 1) - 1 = 1 + (2 * n : ℕ) := by push_cast; ring
    rw [hexp, Real.rpow_add hρ.1, Real.rpow_one]; ring
  have hsin : 0 < Real.sin (β * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hβ₀ Real.pi_pos) (mul_lt_of_lt_one_left Real.pi_pos hβ₁)
  have h_rad := integrableOn_and_integral_Ioo_tsum_of_nonneg
    (fun n ↦ (by fun_prop : Measurable (term n)).aestronglyMeasurable)
    (fun n ρ hρ ↦ by
      dsimp only [term]
      have hb : 0 ≤ b n := (hb_pos n).le
      have hρ0 : 0 ≤ ρ := hρ.1.le
      have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
      positivity)
    h_rad_pt h_term_int h_sum_c (div_nonneg (sq_nonneg _) hsin.le)
  have h_h_int : IntegrableOn h (Metric.closedBall 0 1) volume := by
    refine integrableOn_closedBall_of_polar_nonneg (by fun_prop) (fun w hw ↦ ?_)
      (fun ρ hρ ↦ (h_ang_eval ρ hρ).1) h_rad.1
    dsimp only [h]; rw [Metric.mem_ball, dist_zero_right] at hw
    have h1w : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    positivity
  refine ⟨h_h_int, ?_⟩
  rw [integral_closedBall_of_polar h_h_int]
  exact h_rad.2

private lemma integrableOn_and_integral_unitDisk_riesz_complex {β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    IntegrableOn (fun w : ℂ ↦ ‖z - w‖ ^ (-2 * β) * (1 - ‖w‖ ^ 2) ^ (β - 1))
        (Metric.closedBall 0 1) volume ∧
      ∫ w in Metric.closedBall (0 : ℂ) 1,
          ‖z - w‖ ^ (-2 * β) * (1 - ‖w‖ ^ 2) ^ (β - 1) =
        Real.pi ^ 2 / Real.sin (β * Real.pi) := by
  obtain ⟨u, hu, hzu⟩ := exists_unit_mul_norm z
  let r : ℝ := ‖z‖
  have hr₀ : 0 ≤ r := norm_nonneg z
  have hrot_eq : ∀ w : ℂ,
      ‖u * (‖z‖ : ℂ) - u * w‖ ^ (-2 * β) * (1 - ‖u * w‖ ^ 2) ^ (β - 1) =
        ‖(r : ℂ) - w‖ ^ (-2 * β) * (1 - ‖w‖ ^ 2) ^ (β - 1) := by
    intro w
    dsimp only [r]
    rw [← mul_sub, norm_mul, norm_mul, hu, one_mul, one_mul]
  have h_step :
      IntegrableOn (fun w : ℂ ↦ ‖(r : ℂ) - w‖ ^ (-2 * β) * (1 - ‖w‖ ^ 2) ^ (β - 1))
          (Metric.closedBall 0 1) volume ∧
        ∫ w in Metric.closedBall (0 : ℂ) 1,
            ‖(r : ℂ) - w‖ ^ (-2 * β) * (1 - ‖w‖ ^ 2) ^ (β - 1) =
          Real.pi ^ 2 / Real.sin (β * Real.pi) := by
    rcases eq_or_lt_of_le hz with hr1 | hrlt
    · have hr1' : r = 1 := hr1
      rw [hr1', Complex.ofReal_one]
      exact integrableOn_and_integral_unitDisk_riesz_of_one hβ₀ hβ₁
    · exact integrableOn_and_integral_unitDisk_riesz_of_lt_one hβ₀ hβ₁ hr₀ hrlt
  rw [hzu]
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_rot_closedBall_iff hu]
    simpa only [hrot_eq] using h_step.1
  · rw [← integral_rot_closedBall hu]
    simp_rw [hrot_eq]
    exact h_step.2

/-- For `0 < β < 1` and any `x : EuclideanSpace ℝ (Fin 2)`, the Riesz potential kernel
`unitDiskRieszIntegrand β x` is Lebesgue integrable on `Metric.closedBall 0 1`. -/
theorem integrableOn_unitDisk_rieszPotential {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn (unitDiskRieszIntegrand β x) (Metric.closedBall 0 1) volume := by
  let z : ℂ := euclid2ToComplex x
  have htransfer :
      unitDiskRieszIntegrand β x =
        fun y : EuclideanSpace ℝ (Fin 2) ↦
          ‖z - euclid2ToComplex y‖ ^ (-2 * β) * (1 - ‖euclid2ToComplex y‖ ^ 2) ^ (β - 1) := by
    ext y
    simp only [unitDiskRieszIntegrand_apply, z, ← map_sub, euclid2ToComplex.norm_map]
  rw [htransfer, integrableOn_euclid2_closedBall_iff
    (fun w ↦ ‖z - w‖ ^ (-2 * β) * (1 - ‖w‖ ^ 2) ^ (β - 1))]
  by_cases hz : ‖z‖ ≤ 1
  · exact (integrableOn_and_integral_unitDisk_riesz_complex hβ₀ hβ₁ hz).1
  · push Not at hz
    have hrad : IntegrableOn (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ (β - 1))
        (Metric.closedBall 0 1) volume := by
      rw [← integrableOn_euclid2_closedBall_iff (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ (β - 1))]
      simpa [euclid2ToComplex.norm_map] using integrableOn_unitDisk_radialBeta hβ₀ hβ₁
    have hcont : ContinuousOn (fun w : ℂ ↦ ‖z - w‖ ^ (-2 * β)) (Metric.closedBall 0 1) := by
      refine ContinuousOn.rpow_const (by fun_prop) fun w hw ↦ Or.inl ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      have hpos : 0 < ‖z - w‖ := by
        have htri : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
        linarith
      exact hpos.ne'
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
    refine (hrad.const_mul (max C 0)).mono' ?_ ?_
    · exact (by fun_prop : Measurable (fun w : ℂ ↦
        ‖z - w‖ ^ (-2 * β) * (1 - ‖w‖ ^ 2) ^ (β - 1))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
      have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      have h1w : 0 ≤ (1 - ‖w‖ ^ 2) ^ (β - 1) :=
        Real.rpow_nonneg (by nlinarith [norm_nonneg w]) _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) h1w)]
      refine mul_le_mul_of_nonneg_right ?_ h1w
      calc
        ‖z - w‖ ^ (-2 * β) ≤ ‖‖z - w‖ ^ (-2 * β)‖ := le_abs_self _
        _ ≤ C := hC w hw
        _ ≤ max C 0 := le_max_left _ _

/-- Kahane's unit-disk equilibrium Riesz potential identity: for `0 < β < 1` and every
`x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`,
`∫ y in Metric.closedBall 0 1, unitDiskRieszIntegrand β x y =`
`Real.pi ^ 2 / Real.sin (β * Real.pi)`. -/
theorem integral_unitDisk_rieszPotential {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall 0 1) :
    ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, unitDiskRieszIntegrand β x y =
      Real.pi ^ 2 / Real.sin (β * Real.pi) := by
  let z : ℂ := euclid2ToComplex x
  have hz : ‖z‖ ≤ 1 := by
    rw [euclid2ToComplex.norm_map]
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have htransfer :
      unitDiskRieszIntegrand β x =
        fun y : EuclideanSpace ℝ (Fin 2) ↦
          ‖z - euclid2ToComplex y‖ ^ (-2 * β) * (1 - ‖euclid2ToComplex y‖ ^ 2) ^ (β - 1) := by
    ext y
    simp only [unitDiskRieszIntegrand_apply, z, ← map_sub, euclid2ToComplex.norm_map]
  rw [htransfer, integral_euclid2_closedBall
    (fun w ↦ ‖z - w‖ ^ (-2 * β) * (1 - ‖w‖ ^ 2) ^ (β - 1))]
  exact (integrableOn_and_integral_unitDisk_riesz_complex hβ₀ hβ₁ hz).2

/-- Normalized unit-mass equilibrium potential identity on `Metric.closedBall 0 1`: for
`0 < β < 1` and `x ∈ Metric.closedBall 0 1`, the probability density
`y ↦ (β / Real.pi) * (1 - ‖y‖ ^ 2) ^ (β - 1)` has constant Riesz potential
`Real.pi * β / Real.sin (β * Real.pi)`. -/
theorem integral_unitDisk_equilibriumDensity {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall 0 1) :
    ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖x - y‖ ^ (-2 * β) * ((β / Real.pi) * (1 - ‖y‖ ^ 2) ^ (β - 1)) =
      Real.pi * β / Real.sin (β * Real.pi) := by
  have h1 :
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ‖x - y‖ ^ (-2 * β) * ((β / Real.pi) * (1 - ‖y‖ ^ 2) ^ (β - 1))) =
      fun y ↦ (β / Real.pi) * unitDiskRieszIntegrand β x y := by
    ext y
    simp only [unitDiskRieszIntegrand_apply]
    ring
  rw [h1, MeasureTheory.integral_const_mul, integral_unitDisk_rieszPotential hβ₀ hβ₁ hx]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

end MeasureTheory
