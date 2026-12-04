module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.PiolaTransport

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Vertical Reflection of Piola-Transported Maxwell Fields to Whole Space

Given a globally $C^{1,1}$ graph profile $\varphi : \mathbb{R}^2 \to \mathbb{R}$ with bound
$M > 0$, this module combines the contravariant and covariant Piola transports
(`contravariant_piola_zeroNormalTrace` and `covariant_piola_weakCurl`) with vertical reflection
$\sigma(y', y_3) = (y', -y_3)$ across $\{y_3 = 0\}$ to obtain a whole-space anisotropic
curl--div system on $\mathbb{R}^3$:

* Even--odd reflection of $(V, G)$ with zero normal trace on $\mathbb{R}^3_+$ yields a whole-space
  weak divergence identity $\mathrm{div}\,\bar V = \bar G$ on $\mathbb{R}^3$.
* Even--odd reflection of $(W, H)$ with weak curl $\nabla \times W = H$ on $\mathbb{R}^3_+$ yields
  a whole-space weak curl identity $\nabla \times \bar W = \bar H$ on $\mathbb{R}^3$ (proved via
  smooth boundary cutoffs $\eta_n(y) = \mathrm{smoothTransition}((n+1) y_3 - 1)$ and dominated
  convergence, exploiting tangential vanishing of $\Phi - R(\Phi \circ \sigma)$ on $\{y_3 = 0\}$).
* Pointwise metric coupling $B(y)\,\bar W(y) = \bar V(y)$ for all $y \in \mathbb{R}^3$, where
  $B = \mathrm{orthoFlattenReflectedInvMetric}\,\varphi\,\delta$.
-/

noncomputable section

namespace MeasureTheory

open Filter Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal

section ReflectionMeasureAndLp

private def reflectLinearIsometryEquiv : Euclid3 ≃ₗᵢ[ℝ] Euclid3 where
  toFun := reflectVertical
  invFun := reflectVertical
  left_inv := reflectVertical_involutive
  right_inv := reflectVertical_involutive
  map_add' x y := by
    ext i; rw [reflectVertical_eq_mulVec]; fin_cases i <;>
      simp [reflectMatrix_mulVec_apply, reflectVertical_eq_mulVec]; ring
  map_smul' c x := by
    ext i; rw [reflectVertical_eq_mulVec]; fin_cases i <;>
      simp [reflectMatrix_mulVec_apply, reflectVertical_eq_mulVec]
  norm_map' x := by
    have h0 : reflectVertical 0 = 0 := by
      ext i; rw [reflectVertical_eq_mulVec]; fin_cases i <;>
        simp [reflectMatrix_mulVec_apply]
    simpa [h0] using norm_reflectVertical_sub x 0

private lemma measurePreserving_reflectVertical :
    MeasurePreserving reflectVertical volume volume :=
  reflectLinearIsometryEquiv.measurePreserving

private lemma verticalCoord_eq_two (y : Euclid3) : verticalCoord y = y 2 := by
  simp

private lemma volume_verticalCoord_eq_zero :
    volume {y : Euclid3 | verticalCoord y = 0} = 0 := by
  let S : Submodule ℝ Euclid3 := LinearMap.ker (EuclideanSpace.proj (2 : Fin 3)).toLinearMap
  have hS_eq : (S : Set Euclid3) = {y : Euclid3 | verticalCoord y = 0} := by
    ext y; simp [S]
  have hS_ne : S ≠ ⊤ := by
    intro h
    have hmem : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ S := h.symm ▸ Submodule.mem_top
    simp [S] at hmem
  rw [← hS_eq]
  exact Measure.addHaar_submodule volume S hS_ne

private lemma reflectVertical_preimage_Hpos :
    reflectVertical ⁻¹' euclideanUpperHalfSpace 3 = {y : Euclid3 | verticalCoord y < 0} := by
  ext y
  simp only [mem_preimage, mem_euclideanUpperHalfSpace, verticalCoord_reflectVertical,
    mem_ofPred_eq, Left.neg_pos_iff]

private lemma isOpen_lowerHalfSpace : IsOpen {y : Euclid3 | verticalCoord y < 0} :=
  isOpen_lt (continuous_verticalCoord 3) continuous_const

private lemma continuous_euclid3_of_coords {f : Euclid3 → Euclid3}
    (h : ∀ j : Fin 3, Continuous fun x ↦ f x j) : Continuous f := by
  have heq : f = fun x ↦ (f x 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      f x 1 • EuclideanSpace.single (1 : Fin 3) 1) +
      f x 2 • EuclideanSpace.single (2 : Fin 3) 1 := by
    funext x; ext j; fin_cases j <;> simp
  rw [heq]
  exact (((h 0).smul continuous_const).add ((h 1).smul continuous_const)).add
    ((h 2).smul continuous_const)

private lemma integrable_inner_euclid3_two {μ : Measure Euclid3} {f g : Euclid3 → Euclid3}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (f x) (g x))

private lemma hasCompactSupport_classicalGradReal {φ : Euclid3 → ℝ}
    (hφ : HasCompactSupport φ) :
    HasCompactSupport (classicalGradReal φ) :=
  HasCompactSupport.of_support_subset_isCompact hφ.isCompact fun _ hx ↦
    by_contra fun hnot ↦ hx (classicalGradReal_eq_zero_of_notMem_tsupport hnot)

private lemma hasCompactSupport_comp_reflectVertical {E : Type*} [Zero E] {f : Euclid3 → E}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ f (reflectVertical x)) := by
  simpa [Function.comp_def, reflectLinearIsometryEquiv] using
    hf.comp_homeomorph reflectLinearIsometryEquiv.toHomeomorph

private lemma memLp_of_isSmoothCompactRealVec3TestOn {Φ : Euclid3 → Euclid3}
    (hΦ : IsSmoothCompactRealVec3TestOn Set.univ Φ) : MemLp Φ 2 volume := by
  have hcont : Continuous Φ := continuous_euclid3_of_coords fun k ↦ (hΦ k).2.1.continuous
  have hcs : HasCompactSupport Φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (((hΦ 0).1.isCompact.union (hΦ 1).1.isCompact).union (hΦ 2).1.isCompact) fun y hy ↦ ?_
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    exact hy (by
      ext k; fin_cases k
      · exact image_eq_zero_of_notMem_tsupport (f := fun z ↦ Φ z 0) hnot.1.1
      · exact image_eq_zero_of_notMem_tsupport (f := fun z ↦ Φ z 1) hnot.1.2
      · exact image_eq_zero_of_notMem_tsupport (f := fun z ↦ Φ z 2) hnot.2)
  exact hcont.memLp_of_hasCompactSupport (p := 2) hcs

private lemma memLp_classicalCurlReal_of_isSmoothCompactRealVec3TestOn {Φ : Euclid3 → Euclid3}
    (hΦ : IsSmoothCompactRealVec3TestOn Set.univ Φ) : MemLp (classicalCurlReal Φ) 2 volume := by
  have hΦ1 : ∀ k : Fin 3, ContDiff ℝ 1 (fun z ↦ Φ z k) :=
    fun k ↦ (hΦ k).2.1.of_le (by simp)
  have hcont : Continuous (classicalCurlReal Φ) := by
    refine continuous_euclid3_of_coords fun j ↦ ?_
    have hpd_cont (a b : Fin 3) : Continuous (partialDerivReal a (fun z ↦ Φ z b)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1)).continuous.comp
        ((hΦ1 b).continuous_fderiv one_ne_zero)).congr fun z ↦
          (partialDerivReal_apply a _ z).symm
    fin_cases j
    · exact (hpd_cont 1 2).sub (hpd_cont 2 1)
    · exact (hpd_cont 2 0).sub (hpd_cont 0 2)
    · exact (hpd_cont 0 1).sub (hpd_cont 1 0)
  have hcs : HasCompactSupport (classicalCurlReal Φ) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (((hΦ 0).1.isCompact.union (hΦ 1).1.isCompact).union (hΦ 2).1.isCompact) fun y hy ↦ ?_
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    have hzero (a b : Fin 3) : partialDerivReal a (fun z ↦ Φ z b) y = 0 := by
      have hsub : tsupport (partialDerivReal a (fun z ↦ Φ z b)) ⊆
          tsupport (fun z ↦ Φ z b) := by
        have h1 := tsupport_fderiv_subset ℝ (f := fun z ↦ Φ z b)
        refine (closure_mono fun z hz ↦ ?_).trans h1
        intro hfd0; exact hz (by simp [partialDerivReal_apply, hfd0])
      refine image_eq_zero_of_notMem_tsupport (f := partialDerivReal a (fun z ↦ Φ z b))
        fun hmem ↦ ?_
      have hmem' := hsub hmem
      fin_cases b
      · exact hnot.1.1 hmem'
      · exact hnot.1.2 hmem'
      · exact hnot.2 hmem'
    exact hy (by
      ext j; match j with
      | 0 => rw [classicalCurlReal_apply_zero, hzero, hzero, sub_self]; rfl
      | 1 => rw [classicalCurlReal_apply_one, hzero, hzero, sub_self]; rfl
      | 2 => rw [classicalCurlReal_apply_two, hzero, hzero, sub_self]; rfl)
  exact hcont.memLp_of_hasCompactSupport (p := 2) hcs

private lemma integral_eq_add_reflectVertical {f : Euclid3 → ℝ} (hf : Integrable f volume) :
    (∫ y, f y) = (∫ y in euclideanUpperHalfSpace 3, f y) +
      ∫ y in euclideanUpperHalfSpace 3, f (reflectVertical y) := by
  let Hpos : Set Euclid3 := euclideanUpperHalfSpace 3
  let Hneg : Set Euclid3 := {y : Euclid3 | verticalCoord y < 0}
  have hAE : (Hpos ∪ Hneg : Set Euclid3) =ᵐ[volume] Set.univ := by
    rw [ae_eq_univ]
    have hcompl : (Hpos ∪ Hneg)ᶜ = {y : Euclid3 | verticalCoord y = 0} := by
      ext y
      simp only [mem_compl_iff, mem_union, Hpos, Hneg, mem_euclideanUpperHalfSpace,
        mem_ofPred_eq, not_or, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
    rw [hcompl]
    exact volume_verticalCoord_eq_zero
  have hdisj : Disjoint Hpos Hneg := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    rw [mem_euclideanUpperHalfSpace] at hy1
    exact absurd hy1 (not_lt.mpr (le_of_lt hy2))
  have hunion : (∫ y, f y) = (∫ y in Hpos, f y) + ∫ y in Hneg, f y := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hAE]
    exact setIntegral_union hdisj isOpen_lowerHalfSpace.measurableSet hf.integrableOn
      hf.integrableOn
  have hneg : (∫ y in Hneg, f y) = ∫ y in Hpos, f (reflectVertical y) := by
    have hchg := measurePreserving_reflectVertical.setIntegral_preimage_emb
      reflectLinearIsometryEquiv.toHomeomorph.measurableEmbedding
      (fun z ↦ f (reflectVertical z)) Hpos
    have hpre : reflectVertical ⁻¹' Hpos = Hneg := reflectVertical_preimage_Hpos
    rw [hpre] at hchg
    simpa only [reflectVertical_involutive] using hchg
  rw [hunion, hneg]

private lemma memLp_and_lpNorm_piecewise_reflect {E : Type*} [NormedAddCommGroup E]
    {fPos fNeg f : Euclid3 → E}
    (hfPos : MemLp fPos 2 (volume.restrict (euclideanUpperHalfSpace 3)))
    (hfNeg_meas : AEStronglyMeasurable fNeg (volume.restrict (euclideanUpperHalfSpace 3)))
    (hnorm_eq : ∀ y, ‖fNeg y‖ = ‖fPos y‖)
    (hpos : ∀ y, 0 < verticalCoord y → f y = fPos y)
    (hneg : ∀ y, verticalCoord y < 0 → f y = fNeg (reflectVertical y)) :
    MemLp f 2 volume ∧
      lpNorm f 2 volume ≤ 2 * lpNorm fPos 2 (volume.restrict (euclideanUpperHalfSpace 3)) := by
  let Hpos : Set Euclid3 := euclideanUpperHalfSpace 3
  let Hneg : Set Euclid3 := {y : Euclid3 | verticalCoord y < 0}
  have hHpos_meas : MeasurableSet Hpos := (isOpen_euclideanUpperHalfSpace 3).measurableSet
  have hHneg_meas : MeasurableSet Hneg := isOpen_lowerHalfSpace.measurableSet
  let gPos : Euclid3 → E := Hpos.indicator fPos
  let gNeg : Euclid3 → E := Hneg.indicator (fun y ↦ fNeg (reflectVertical y))
  have hfeq : f =ᵐ[volume] gPos + gNeg := by
    have hae_ne : ∀ᵐ (y : Euclid3) ∂volume, verticalCoord y ≠ 0 := by
      rw [ae_iff]
      simpa using volume_verticalCoord_eq_zero
    filter_upwards [hae_ne] with y hy
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · have hnp : y ∉ Hpos := by
        simp only [Hpos, mem_euclideanUpperHalfSpace, not_lt]; exact hlt.le
      have hn : y ∈ Hneg := hlt
      simp only [Pi.add_apply, gPos, gNeg, indicator_of_notMem hnp, indicator_of_mem hn, zero_add]
      exact hneg y hlt
    · have hp : y ∈ Hpos := by simpa [Hpos, mem_euclideanUpperHalfSpace] using hgt
      have hnn : y ∉ Hneg := not_lt.mpr hgt.le
      simp only [Pi.add_apply, gPos, gNeg, indicator_of_mem hp, indicator_of_notMem hnn, add_zero]
      exact hpos y hgt
  have hmp_res :
      MeasurePreserving reflectVertical (volume.restrict Hneg) (volume.restrict Hpos) := by
    have h := measurePreserving_reflectVertical.restrict_preimage_emb
      reflectLinearIsometryEquiv.toHomeomorph.measurableEmbedding Hpos
    rwa [reflectVertical_preimage_Hpos] at h
  have hgPos_elp : eLpNorm gPos 2 volume = eLpNorm fPos 2 (volume.restrict Hpos) :=
    eLpNorm_indicator_eq_eLpNorm_restrict hHpos_meas.nullMeasurableSet
  have hgNeg_elp : eLpNorm gNeg 2 volume = eLpNorm fPos 2 (volume.restrict Hpos) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hHneg_meas.nullMeasurableSet]
    have hcomp := eLpNorm_comp_measurePreserving (p := 2) hfNeg_meas hmp_res
    change eLpNorm (fNeg ∘ reflectVertical) 2 (volume.restrict Hneg) = _
    rw [hcomp]
    exact eLpNorm_congr_norm_ae hfNeg_meas hfPos.aestronglyMeasurable
      (Eventually.of_forall hnorm_eq)
  have help : eLpNorm f 2 volume ≤ 2 * eLpNorm fPos 2 (volume.restrict Hpos) := by
    rw [eLpNorm_congr_ae hfeq]
    calc eLpNorm (gPos + gNeg) 2 volume
        ≤ eLpNorm gPos 2 volume + eLpNorm gNeg 2 volume := eLpNorm_add_le one_le_two
      _ = 2 * eLpNorm fPos 2 (volume.restrict Hpos) := by rw [hgPos_elp, hgNeg_elp, two_mul]
  have hmem : MemLp f 2 volume :=
    lt_of_le_of_lt help (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hfPos.eLpNorm_lt_top)
  refine ⟨hmem, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfPos.eLpNorm_ne_top) help
  simpa [ENNReal.toReal_mul] using htr

end ReflectionMeasureAndLp

section ReflectedCalculusIdentities

private lemma reflectVertical_single (j : Fin 3) :
    reflectVertical (EuclideanSpace.single j (1 : ℝ)) =
      (if j = 2 then (-1 : ℝ) else 1) • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  rw [reflectVertical_eq_mulVec]
  fin_cases j <;> fin_cases i <;> simp [reflectMatrix_mulVec_apply]

private lemma partialDerivReal_comp_reflectVertical {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (j : Fin 3) (y : Euclid3) :
    partialDerivReal j (fun z ↦ φ (reflectVertical z)) y =
      (if j = 2 then (-1 : ℝ) else 1) * partialDerivReal j φ (reflectVertical y) := by
  have hfd_φ : HasFDerivAt φ (fderiv ℝ φ (reflectVertical y)) (reflectVertical y) :=
    (hφ.differentiable one_ne_zero (reflectVertical y)).hasFDerivAt
  have hfd_σ : HasFDerivAt reflectVertical
      reflectLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y :=
    reflectLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hcomp : HasFDerivAt (fun z ↦ φ (reflectVertical z))
      ((fderiv ℝ φ (reflectVertical y)).comp
        reflectLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap) y :=
    hfd_φ.comp y hfd_σ
  rw [partialDerivReal_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ φ (reflectVertical y)) (reflectVertical (EuclideanSpace.single j 1)) = _
  rw [reflectVertical_single, map_smul, smul_eq_mul, ← partialDerivReal_apply]

private lemma classicalGradReal_comp_reflectVertical {φ : Euclid3 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (y : Euclid3) :
    classicalGradReal (fun z ↦ φ (reflectVertical z)) y =
      WithLp.toLp 2
        (reflectMatrix *ᵥ WithLp.ofLp (classicalGradReal φ (reflectVertical y))) := by
  ext j
  simp only [classicalGradReal_apply, reflectMatrix_mulVec_apply,
    partialDerivReal_comp_reflectVertical hφ j y]
  fin_cases j <;> simp

private lemma classicalCurlReal_reflect {Φ : Euclid3 → Euclid3}
    (hΦ : ∀ k : Fin 3, ContDiff ℝ 1 (fun z ↦ Φ z k)) (y : Euclid3) :
    let Φ_R : Euclid3 → Euclid3 :=
      fun z ↦ WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp (Φ (reflectVertical z)))
    classicalCurlReal Φ_R y = -(WithLp.toLp 2
      (reflectMatrix *ᵥ WithLp.ofLp (classicalCurlReal Φ (reflectVertical y)))) := by
  intro Φ_R
  have hcoord (k : Fin 3) : (fun z ↦ Φ_R z k) =
      fun z ↦ (if k = 2 then (-1 : ℝ) else 1) * Φ (reflectVertical z) k := by
    ext z
    change (reflectMatrix *ᵥ WithLp.ofLp (Φ (reflectVertical z))) k = _
    rw [reflectMatrix_mulVec_apply]
    fin_cases k <;> simp
  have hpd (j k : Fin 3) : partialDerivReal j (fun z ↦ Φ_R z k) y =
      (if k = 2 then (-1 : ℝ) else 1) * (if j = 2 then (-1 : ℝ) else 1) *
        partialDerivReal j (fun z ↦ Φ z k) (reflectVertical y) := by
    rw [hcoord k]
    have hmul := partialDerivReal_mul (f := fun _ ↦ if k = 2 then (-1 : ℝ) else 1)
      (g := fun z ↦ Φ (reflectVertical z) k) contDiff_const
      ((hΦ k).comp reflectLinearIsometryEquiv.toContinuousLinearEquiv.contDiff) j y
    have hconst :
        partialDerivReal j (fun _ : Euclid3 ↦ if k = 2 then (-1 : ℝ) else 1) y = 0 := by
      simp [partialDerivReal_apply]
    rw [hmul, hconst, mul_zero, add_zero, partialDerivReal_comp_reflectVertical (hΦ k) j y]
    ring
  ext l
  fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.neg_apply,
      classicalCurlReal_apply_zero, classicalCurlReal_apply_one, classicalCurlReal_apply_two,
      reflectMatrix_mulVec_apply, hpd] <;>
    norm_num <;>
    ring

private lemma smoothTransition_deriv_bound :
    ∃ C_η : ℝ, 0 < C_η ∧
      (∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C_η) ∧
      (∀ t : ℝ, t < 0 ∨ 1 < t → deriv Real.smoothTransition t = 0) := by
  have hcd : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  have hcont : Continuous (deriv Real.smoothTransition) := (contDiff_one_iff_deriv.mp hcd).2
  have hzero : ∀ t : ℝ, t < 0 ∨ 1 < t → deriv Real.smoothTransition t = 0 := by
    intro t ht
    rcases ht with hlt | hgt
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [gt_mem_nhds hlt] with s hs
        exact Real.smoothTransition.zero_of_nonpos hs.le
      exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).deriv
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [lt_mem_nhds hgt] with s hs
        exact Real.smoothTransition.one_of_one_le hs.le
      exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev).deriv
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ↦ ?_, hzero⟩
  by_cases h0 : t < 0
  · rw [hzero t (Or.inl h0), abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
  · by_cases h1 : 1 < t
    · rw [hzero t (Or.inr h1), abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
    · have ht : t ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp h0, not_lt.mp h1⟩
      have hle : |deriv Real.smoothTransition t| ≤ C₀ := by
        simpa [Real.norm_eq_abs] using hC₀ t ht
      exact hle.trans (le_max_left _ _)

private lemma exists_bound_of_continuous_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    {f : Euclid3 → E} (hcont : Continuous f) (hcs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Euclid3, ‖f x‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := hcs.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC₀ x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

end ReflectedCalculusIdentities

section HalfSpaceReflectionTheorems

/-- Even--odd reflection of a vector field with homogeneous normal trace on $\mathbb{R}^3_+$
produces a whole-space weak divergence identity $\mathrm{div}\,\bar V = \bar G$ on
$\mathbb{R}^3$. -/
public theorem reflect_zeroNormalTrace_to_wholeSpace_div
    {V : Euclid3 → Euclid3} {G : Euclid3 → ℝ}
    (hnt : HasRealZeroNormalTraceOn (euclideanUpperHalfSpace 3) V G) :
    let V_bar : Euclid3 → Euclid3 := fun y ↦
      if 0 ≤ verticalCoord y then V y
      else WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp (V (reflectVertical y)))
    let G_bar : Euclid3 → ℝ := fun y ↦
      if 0 ≤ verticalCoord y then G y else G (reflectVertical y)
    HasRealWeakDivOn Set.univ V_bar G_bar ∧
      lpNorm V_bar 2 volume ≤ 2 * lpNorm V 2 (volume.restrict (euclideanUpperHalfSpace 3)) ∧
      lpNorm G_bar 2 volume ≤ 2 * lpNorm G 2 (volume.restrict (euclideanUpperHalfSpace 3)) := by
  dsimp only
  let Hpos : Set Euclid3 := euclideanUpperHalfSpace 3
  let V_bar : Euclid3 → Euclid3 := fun y ↦
    if 0 ≤ verticalCoord y then V y
    else WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp (V (reflectVertical y)))
  let G_bar : Euclid3 → ℝ := fun y ↦
    if 0 ≤ verticalCoord y then G y else G (reflectVertical y)
  have hVNeg_meas : AEStronglyMeasurable
      (fun y ↦ WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp (V y))) (volume.restrict Hpos) := by
    have hcont :
        Continuous (fun v : Euclid3 ↦ WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp v)) := by
      have heq : (fun v : Euclid3 ↦ WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp v)) =
          reflectVertical := funext fun v ↦ by
        ext i; rw [reflectVertical_eq_mulVec]
      rw [heq]
      exact reflectLinearIsometryEquiv.continuous
    exact hcont.comp_aestronglyMeasurable hnt.1.aestronglyMeasurable
  obtain ⟨hV_mem, hV_bd⟩ := memLp_and_lpNorm_piecewise_reflect (f := V_bar) hnt.1 hVNeg_meas
    (fun y ↦ norm_reflectMatrix_mulVec (V y))
    (fun y hy ↦ by simp only [V_bar, hy.le, ↓reduceIte])
    (fun y hy ↦ by simp only [V_bar, not_le.mpr hy, ↓reduceIte])
  obtain ⟨hG_mem, hG_bd⟩ := memLp_and_lpNorm_piecewise_reflect (f := G_bar) hnt.2.1
    hnt.2.1.aestronglyMeasurable
    (fun _ ↦ rfl)
    (fun y hy ↦ by simp only [G_bar, hy.le, ↓reduceIte])
    (fun y hy ↦ by simp only [G_bar, not_le.mpr hy, ↓reduceIte])
  refine ⟨⟨by rwa [Measure.restrict_univ], by rwa [Measure.restrict_univ],
    fun φ hφ ↦ ?_⟩, hV_bd, hG_bd⟩
  rw [Measure.restrict_univ]
  have hφ_cd1 : ContDiff ℝ 1 φ := hφ.2.1.of_le (by simp)
  have hgrad_mem : MemLp (classicalGradReal φ) 2 volume :=
    (continuous_classicalGradReal hφ_cd1).memLp_of_hasCompactSupport (p := 2)
      (hasCompactSupport_classicalGradReal hφ.1)
  have hφ_mem : MemLp φ 2 volume := hφ_cd1.continuous.memLp_of_hasCompactSupport (p := 2) hφ.1
  have hint_V : Integrable (fun y ↦ ⟪V_bar y, classicalGradReal φ y⟫_ℝ) volume :=
    integrable_inner_euclid3_two hV_mem hgrad_mem
  have hint_G : Integrable (fun y ↦ G_bar y * φ y) volume := hG_mem.integrable_mul hφ_mem
  let ψ : Euclid3 → ℝ := fun y ↦ φ y + φ (reflectVertical y)
  have hψ_cs : HasCompactSupport ψ :=
    hφ.1.add (hasCompactSupport_comp_reflectVertical hφ.1)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    hφ.2.1.add (hφ.2.1.comp reflectLinearIsometryEquiv.toContinuousLinearEquiv.contDiff)
  have hsplit_V : (∫ y, ⟪V_bar y, classicalGradReal φ y⟫_ℝ) =
      ∫ y in Hpos, ⟪V y, classicalGradReal ψ y⟫_ℝ := by
    rw [integral_eq_add_reflectVertical hint_V]
    have h1 : (∫ y in Hpos, ⟪V_bar y, classicalGradReal φ y⟫_ℝ) =
        ∫ y in Hpos, ⟪V y, classicalGradReal φ y⟫_ℝ :=
      setIntegral_congr_fun (isOpen_euclideanUpperHalfSpace 3).measurableSet fun y hy ↦ by
        rw [mem_euclideanUpperHalfSpace] at hy
        simp only [V_bar, hy.le, ↓reduceIte]
    have h2 :
        (∫ y in Hpos,
          ⟪V_bar (reflectVertical y), classicalGradReal φ (reflectVertical y)⟫_ℝ) =
          ∫ y in Hpos, ⟪V y, classicalGradReal (fun z ↦ φ (reflectVertical z)) y⟫_ℝ :=
      setIntegral_congr_fun (isOpen_euclideanUpperHalfSpace 3).measurableSet fun y hy ↦ by
        rw [mem_euclideanUpperHalfSpace] at hy
        have hneg : ¬ (0 ≤ verticalCoord (reflectVertical y)) := by
          rw [verticalCoord_reflectVertical]; linarith
        simp only [V_bar, hneg, ↓reduceIte, reflectVertical_involutive]
        rw [classicalGradReal_comp_reflectVertical hφ_cd1 y]
        have htr := inner_mulVec_transpose_right reflectMatrix (V y)
          (classicalGradReal φ (reflectVertical y))
        rw [reflectMatrix_transpose] at htr
        exact htr.symm
    rw [h1, h2]
    have hint1 : IntegrableOn (fun y ↦ ⟪V y, classicalGradReal φ y⟫_ℝ) Hpos volume :=
      integrable_inner_euclid3_two hnt.1 (hgrad_mem.mono_measure Measure.restrict_le_self)
    have hgrad_ref_mem : MemLp (classicalGradReal (fun z ↦ φ (reflectVertical z))) 2 volume :=
      (continuous_classicalGradReal (hφ_cd1.comp
        reflectLinearIsometryEquiv.toContinuousLinearEquiv.contDiff)).memLp_of_hasCompactSupport
          (p := 2) (hasCompactSupport_classicalGradReal
            (hasCompactSupport_comp_reflectVertical hφ.1))
    have hint2 :
        IntegrableOn (fun y ↦ ⟪V y, classicalGradReal (fun z ↦ φ (reflectVertical z)) y⟫_ℝ)
          Hpos volume :=
      integrable_inner_euclid3_two hnt.1 (hgrad_ref_mem.mono_measure Measure.restrict_le_self)
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun (isOpen_euclideanUpperHalfSpace 3).measurableSet fun y _ ↦ ?_
    have hgrad_add : classicalGradReal ψ y =
        classicalGradReal φ y + classicalGradReal (fun z ↦ φ (reflectVertical z)) y := by
      ext j
      have hfd1 := (hφ_cd1.differentiable one_ne_zero y).hasFDerivAt
      have hfd2 := ((hφ_cd1.comp
        reflectLinearIsometryEquiv.toContinuousLinearEquiv.contDiff).differentiable
          one_ne_zero y).hasFDerivAt
      have hfd_add : HasFDerivAt ψ
          (fderiv ℝ φ y + fderiv ℝ (fun z ↦ φ (reflectVertical z)) y) y := hfd1.add hfd2
      simp only [classicalGradReal_apply, partialDerivReal_apply, hfd_add.fderiv,
        add_apply, PiLp.add_apply]
    rw [hgrad_add, inner_add_right]
  have hsplit_G : (∫ y, G_bar y * φ y) = ∫ y in Hpos, G y * ψ y := by
    rw [integral_eq_add_reflectVertical hint_G]
    have h1 : (∫ y in Hpos, G_bar y * φ y) = ∫ y in Hpos, G y * φ y :=
      setIntegral_congr_fun (isOpen_euclideanUpperHalfSpace 3).measurableSet fun y hy ↦ by
        rw [mem_euclideanUpperHalfSpace] at hy
        simp only [G_bar, hy.le, ↓reduceIte]
    have h2 : (∫ y in Hpos, G_bar (reflectVertical y) * φ (reflectVertical y)) =
        ∫ y in Hpos, G y * φ (reflectVertical y) :=
      setIntegral_congr_fun (isOpen_euclideanUpperHalfSpace 3).measurableSet fun y hy ↦ by
        rw [mem_euclideanUpperHalfSpace] at hy
        have hneg : ¬ (0 ≤ verticalCoord (reflectVertical y)) := by
          rw [verticalCoord_reflectVertical]; linarith
        simp only [G_bar, hneg, ↓reduceIte, reflectVertical_involutive]
    rw [h1, h2]
    have hφ_ref_mem : MemLp (fun z ↦ φ (reflectVertical z)) 2 volume :=
      (hφ_cd1.continuous.comp reflectLinearIsometryEquiv.continuous).memLp_of_hasCompactSupport
        (p := 2) (hasCompactSupport_comp_reflectVertical hφ.1)
    have hint1 : IntegrableOn (fun y ↦ G y * φ y) Hpos volume :=
      hnt.2.1.integrable_mul (hφ_mem.mono_measure Measure.restrict_le_self)
    have hint2 : IntegrableOn (fun y ↦ G y * φ (reflectVertical y)) Hpos volume :=
      hnt.2.1.integrable_mul (hφ_ref_mem.mono_measure Measure.restrict_le_self)
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun (isOpen_euclideanUpperHalfSpace 3).measurableSet fun y _ ↦ ?_
    simp only [ψ]; ring
  rw [hsplit_V, hsplit_G]
  exact hnt.2.2 ψ hψ_cs hψ_cd

private lemma weakCurl_halfSpace_tangentialZero_test
    {W H Φ_tilde : Euclid3 → Euclid3}
    (hcurl : HasRealWeakCurlOn (euclideanUpperHalfSpace 3) W H)
    (hΦ : IsSmoothCompactRealVec3TestOn Set.univ Φ_tilde)
    (htan0 : ∀ y : Euclid3, verticalCoord y = 0 → Φ_tilde y 0 = 0 ∧ Φ_tilde y 1 = 0) :
    (∫ y in euclideanUpperHalfSpace 3, ⟪W y, classicalCurlReal Φ_tilde y⟫_ℝ) =
      ∫ y in euclideanUpperHalfSpace 3, ⟪H y, Φ_tilde y⟫_ℝ := by
  let Hpos : Set Euclid3 := euclideanUpperHalfSpace 3
  have hHpos_open : IsOpen Hpos := isOpen_euclideanUpperHalfSpace 3
  have hΦ_cd1 : ∀ k : Fin 3, ContDiff ℝ 1 (fun y ↦ Φ_tilde y k) :=
    fun k ↦ (hΦ k).2.1.of_le (by simp)
  let L_vert : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hL_vert : ∀ y : Euclid3, verticalCoord y = L_vert y := verticalCoord_eq_two
  let η : ℕ → Euclid3 → ℝ := fun n y ↦
    Real.smoothTransition (((n : ℝ) + 1) * verticalCoord y - 1)
  have hη_cd (n : ℕ) : ContDiff ℝ ∞ (η n) := by
    have haff : ContDiff ℝ ∞ (fun y : Euclid3 ↦ ((n : ℝ) + 1) * L_vert y - 1) :=
      (contDiff_const.mul L_vert.contDiff).sub contDiff_const
    have hfun : η n = fun y ↦ Real.smoothTransition (((n : ℝ) + 1) * L_vert y - 1) :=
      funext fun y ↦ by dsimp only [η]; rw [hL_vert]
    rw [hfun]
    exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp haff
  have hη_grad (n : ℕ) (y : Euclid3) (j : Fin 3) :
      partialDerivReal j (η n) y =
        if j = 2 then
          ((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * verticalCoord y - 1)
        else 0 := by
    have haff_fd : HasFDerivAt (fun z : Euclid3 ↦ ((n : ℝ) + 1) * L_vert z - 1)
        (((n : ℝ) + 1) • L_vert) y :=
      (L_vert.hasFDerivAt.const_mul ((n : ℝ) + 1)).sub_const 1
    have hst_fd : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (((n : ℝ) + 1) * L_vert y - 1))
        (((n : ℝ) + 1) * L_vert y - 1) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have hcomp := hst_fd.comp_hasFDerivAt y haff_fd
    have hfun : η n = Real.smoothTransition ∘
        fun z : Euclid3 ↦ ((n : ℝ) + 1) * L_vert z - 1 :=
      funext fun z ↦ by dsimp only [η, Function.comp_def]; rw [hL_vert]
    rw [partialDerivReal_apply, hfun, hcomp.fderiv, smul_apply, smul_eq_mul, smul_apply,
      smul_eq_mul, ← hL_vert]
    fin_cases j <;> simp [L_vert, mul_comm]
  have hηΦ_test (n : ℕ) :
      IsSmoothCompactRealVec3TestOn Hpos (fun y ↦ η n y • Φ_tilde y) := by
    intro k
    refine ⟨(hΦ k).1.mul_left, (hη_cd n).mul (hΦ k).2.1, ?_⟩
    have hsub : tsupport (fun y ↦ η n y * Φ_tilde y k) ⊆
        {y : Euclid3 | (1 / ((n : ℝ) + 1)) ≤ verticalCoord y} := by
      refine closure_minimal ?_ (isClosed_le continuous_const (continuous_verticalCoord 3))
      intro y hy
      by_contra hlt
      have hlt' : verticalCoord y < 1 / ((n : ℝ) + 1) := not_le.mp hlt
      have hle0 : ((n : ℝ) + 1) * verticalCoord y - 1 ≤ 0 := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hmul := (lt_div_iff₀' hpos).mp hlt'
        linarith
      have h0 : η n y = 0 := Real.smoothTransition.zero_of_nonpos hle0
      exact hy (by simp [h0])
    exact hsub.trans fun y hy ↦ by
      rw [mem_euclideanUpperHalfSpace]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact hpos.trans_le hy
  have heq_n (n : ℕ) :
      (∫ y in Hpos, ⟪W y, classicalCurlReal (fun z ↦ η n z • Φ_tilde z) y⟫_ℝ) =
        ∫ y in Hpos, ⟪H y, η n y • Φ_tilde y⟫_ℝ :=
    hcurl.2.2 _ (hηΦ_test n)
  obtain ⟨C_η, hCη_pos, hCη_bd, hCη_zero⟩ := smoothTransition_deriv_bound
  have hΦ_lip (k : Fin 3) (hk : k = 0 ∨ k = 1) :
      ∃ C_k : ℝ, 0 ≤ C_k ∧ ∀ y : Euclid3, |Φ_tilde y k| ≤ C_k * |verticalCoord y| := by
    have hf_cont : Continuous (fderiv ℝ (fun z ↦ Φ_tilde z k)) :=
      (hΦ_cd1 k).continuous_fderiv one_ne_zero
    have hf_cs : HasCompactSupport (fderiv ℝ (fun z ↦ Φ_tilde z k)) := (hΦ k).1.fderiv ℝ
    obtain ⟨C_k, hCk_nn, hCk_bd⟩ := exists_bound_of_continuous_hasCompactSupport hf_cont hf_cs
    refine ⟨C_k, hCk_nn, fun y ↦ ?_⟩
    let y₀ : Euclid3 := euclideanSplitJoin (tangentialCoord y) 0
    have hy₀_vert : verticalCoord y₀ = 0 := by simp [y₀]
    have hΦ₀ : Φ_tilde y₀ k = 0 := by
      rcases hk with rfl | rfl
      · exact (htan0 y₀ hy₀_vert).1
      · exact (htan0 y₀ hy₀_vert).2
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fun z ↦ Φ_tilde z k) (s := Set.univ)
      (fun z _ ↦ (hΦ_cd1 k).differentiable one_ne_zero z)
      (fun z _ ↦ hCk_bd z) convex_univ (mem_univ y₀) (mem_univ y)
    have hdist : ‖y - y₀‖ = |verticalCoord y| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three, sq_abs, verticalCoord_eq_two]
      have hy0 : y₀ 0 = y 0 := by simp [y₀, tangentialCoord_apply]
      have hy1 : y₀ 1 = y 1 := by simp [y₀, tangentialCoord_apply]
      have hy2 : y₀ 2 = 0 := by simp [y₀]
      simp [hy0, hy1, hy2]
    simpa only [hΦ₀, sub_zero, Real.norm_eq_abs, hdist] using hmvt
  obtain ⟨C₀, hC₀_nn, hC₀_lip⟩ := hΦ_lip 0 (Or.inl rfl)
  obtain ⟨C₁, hC₁_nn, hC₁_lip⟩ := hΦ_lip 1 (Or.inr rfl)
  let C_Φ : ℝ := max C₀ C₁
  let K_supp : Set Euclid3 :=
    tsupport (fun z ↦ Φ_tilde z 0) ∪ tsupport (fun z ↦ Φ_tilde z 1)
  have hK_compact : IsCompact K_supp := (hΦ 0).1.isCompact.union (hΦ 1).1.isCompact
  have hK_meas : MeasurableSet K_supp := hK_compact.isClosed.measurableSet
  have hcross_bd (n : ℕ) (y : Euclid3) (hy : y ∈ Hpos) :
      ‖crossReal (classicalGradReal (η n) y) (Φ_tilde y)‖ ≤
        K_supp.indicator (fun _ ↦ 4 * C_η * C_Φ) y := by
    by_cases hyK : y ∈ K_supp
    · rw [indicator_of_mem hyK]
      rw [mem_euclideanUpperHalfSpace] at hy
      let t : ℝ := ((n : ℝ) + 1) * verticalCoord y - 1
      by_cases ht : t < 0 ∨ 1 < t
      · have hgrad0 : classicalGradReal (η n) y = 0 := by
          ext j
          simp only [classicalGradReal_apply, hη_grad n y j, PiLp.zero_apply]
          split_ifs
          · rw [hCη_zero t ht, mul_zero]
          · rfl
        rw [hgrad0, crossReal_zero_left, norm_zero]
        have hCΦ_nn : 0 ≤ C_Φ := le_trans hC₀_nn (le_max_left _ _)
        positivity
      · push Not at ht
        have hny_le : ((n : ℝ) + 1) * verticalCoord y ≤ 2 := by dsimp only [t] at ht; linarith
        have h0_le : |Φ_tilde y 0| ≤ C_Φ * verticalCoord y := by
          calc |Φ_tilde y 0| ≤ C₀ * |verticalCoord y| := hC₀_lip y
            _ = C₀ * verticalCoord y := by rw [abs_of_pos hy]
            _ ≤ C_Φ * verticalCoord y :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) hy.le
        have h1_le : |Φ_tilde y 1| ≤ C_Φ * verticalCoord y := by
          calc |Φ_tilde y 1| ≤ C₁ * |verticalCoord y| := hC₁_lip y
            _ = C₁ * verticalCoord y := by rw [abs_of_pos hy]
            _ ≤ C_Φ * verticalCoord y :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) hy.le
        have hcross_eq : crossReal (classicalGradReal (η n) y) (Φ_tilde y) =
            (((n : ℝ) + 1) * deriv Real.smoothTransition t) •
              WithLp.toLp 2 ![-Φ_tilde y 1, Φ_tilde y 0, 0] := by
          ext i
          match i with
          | 0 =>
            rw [crossReal_apply_zero, classicalGradReal_apply, classicalGradReal_apply,
              hη_grad n y 1, hη_grad n y 2]
            simp [t]
          | 1 =>
            rw [crossReal_apply_one, classicalGradReal_apply, classicalGradReal_apply,
              hη_grad n y 2, hη_grad n y 0]
            simp [t]
          | 2 =>
            rw [crossReal_apply_two, classicalGradReal_apply, classicalGradReal_apply,
              hη_grad n y 0, hη_grad n y 1]
            simp
        rw [hcross_eq, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have hv_norm : ‖WithLp.toLp 2 ![-Φ_tilde y 1, Φ_tilde y 0, (0 : ℝ)]‖ ≤
            2 * (C_Φ * verticalCoord y) := by
          have hCΦ_nn : 0 ≤ C_Φ := le_trans hC₀_nn (le_max_left _ _)
          rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Real.norm_eq_abs, abs_neg, abs_zero, zero_pow two_ne_zero, add_zero]
          have h0sq : |Φ_tilde y 0| ^ 2 ≤ (C_Φ * verticalCoord y) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h0_le 2
          have h1sq : |Φ_tilde y 1| ^ 2 ≤ (C_Φ * verticalCoord y) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1_le 2
          nlinarith
        calc ((n : ℝ) + 1) * |deriv Real.smoothTransition t| *
              ‖WithLp.toLp 2 ![-Φ_tilde y 1, Φ_tilde y 0, (0 : ℝ)]‖
            ≤ ((n : ℝ) + 1) * C_η * (2 * (C_Φ * verticalCoord y)) := by
              have hCΦ_nn : 0 ≤ C_Φ := le_trans hC₀_nn (le_max_left _ _)
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left (hCη_bd t) (by positivity))
                hv_norm (norm_nonneg _) (by positivity)
          _ = 2 * C_η * C_Φ * (((n : ℝ) + 1) * verticalCoord y) := by ring
          _ ≤ 2 * C_η * C_Φ * 2 := by
              have hCΦ_nn : 0 ≤ C_Φ := le_trans hC₀_nn (le_max_left _ _)
              exact mul_le_mul_of_nonneg_left hny_le (by positivity)
          _ = 4 * C_η * C_Φ := by ring
    · rw [indicator_of_notMem hyK]
      have h0 : Φ_tilde y 0 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun z ↦ Φ_tilde z 0) fun h ↦ hyK (Or.inl h)
      have h1 : Φ_tilde y 1 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun z ↦ Φ_tilde z 1) fun h ↦ hyK (Or.inr h)
      have hc0 : crossReal (classicalGradReal (η n) y) (Φ_tilde y) = 0 := by
        ext i; match i with
        | 0 =>
          rw [crossReal_apply_zero, classicalGradReal_apply, classicalGradReal_apply,
            hη_grad n y 1, hη_grad n y 2, h1]; simp
        | 1 =>
          rw [crossReal_apply_one, classicalGradReal_apply, classicalGradReal_apply,
            hη_grad n y 2, hη_grad n y 0, h0]; simp
        | 2 =>
          rw [crossReal_apply_two, classicalGradReal_apply, classicalGradReal_apply,
            hη_grad n y 0, hη_grad n y 1]; simp
      rw [hc0, norm_zero]
  have hlim_L : Tendsto
      (fun n : ℕ ↦
        ∫ y in Hpos, ⟪W y, classicalCurlReal (fun z ↦ η n z • Φ_tilde z) y⟫_ℝ)
      atTop (nhds (∫ y in Hpos, ⟪W y, classicalCurlReal Φ_tilde y⟫_ℝ)) := by
    let bound : Euclid3 → ℝ := fun y ↦
      ‖W y‖ *
        (‖classicalCurlReal Φ_tilde y‖ + K_supp.indicator (fun _ ↦ 4 * C_η * C_Φ) y)
    have hcurl_mem : MemLp (classicalCurlReal Φ_tilde) 2 (volume.restrict Hpos) :=
      (memLp_classicalCurlReal_of_isSmoothCompactRealVec3TestOn hΦ).mono_measure
        Measure.restrict_le_self
    have hind_mem : MemLp (K_supp.indicator (fun _ : Euclid3 ↦ 4 * C_η * C_Φ)) 2
        (volume.restrict Hpos) := by
      have hfin : volume.restrict Hpos K_supp < ⊤ :=
        lt_of_le_of_lt (Measure.restrict_apply_le _ _) hK_compact.measure_lt_top
      exact memLp_indicator_const 2 hK_meas.nullMeasurableSet (4 * C_η * C_Φ) (Or.inr hfin.ne)
    have hbound_int : Integrable bound (volume.restrict Hpos) :=
      hcurl.1.norm.integrable_mul (hcurl_mem.norm.add hind_mem)
    refine tendsto_integral_of_dominated_convergence bound (fun n ↦ ?_) hbound_int
      (fun n ↦ ?_) ?_
    · have hcurln_mem : MemLp (classicalCurlReal (fun z ↦ η n z • Φ_tilde z)) 2
          (volume.restrict Hpos) := by
        have hsm_eq : classicalCurlReal (fun z ↦ η n z • Φ_tilde z) =
            fun y ↦ η n y • classicalCurlReal Φ_tilde y +
              crossReal (classicalGradReal (η n) y) (Φ_tilde y) :=
          funext fun y ↦ classicalCurlReal_smul ((hη_cd n).of_le (by simp)) hΦ_cd1 y
        rw [hsm_eq]
        have h1 :
            MemLp (fun y ↦ η n y • classicalCurlReal Φ_tilde y) 2 (volume.restrict Hpos) :=
          hcurl_mem.mono (((hη_cd n).continuous.aestronglyMeasurable).smul
            hcurl_mem.aestronglyMeasurable) (Eventually.of_forall fun y ↦ by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
              exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _))
        have h2 : MemLp (fun y ↦ crossReal (classicalGradReal (η n) y) (Φ_tilde y)) 2
            (volume.restrict Hpos) := by
          have hmeas : AEStronglyMeasurable
              (fun y ↦ crossReal (classicalGradReal (η n) y) (Φ_tilde y))
              (volume.restrict Hpos) :=
            (continuous_crossReal.comp
              ((continuous_classicalGradReal ((hη_cd n).of_le (by simp))).prodMk
                (continuous_euclid3_of_coords
                  fun k ↦ (hΦ_cd1 k).continuous))).aestronglyMeasurable
          refine hind_mem.mono' hmeas ?_
          filter_upwards [ae_restrict_mem hHpos_open.measurableSet] with y hy
          exact hcross_bd n y hy
        exact h1.add h2
      exact (integrable_inner_euclid3_two hcurl.1 hcurln_mem).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hHpos_open.measurableSet] with y hy
      rw [Real.norm_eq_abs, classicalCurlReal_smul ((hη_cd n).of_le (by simp)) hΦ_cd1 y]
      have h1 : |⟪W y, η n y • classicalCurlReal Φ_tilde y +
            crossReal (classicalGradReal (η n) y) (Φ_tilde y)⟫_ℝ| ≤
          ‖W y‖ * ‖η n y • classicalCurlReal Φ_tilde y +
            crossReal (classicalGradReal (η n) y) (Φ_tilde y)‖ := abs_real_inner_le_norm _ _
      have h2 : ‖η n y • classicalCurlReal Φ_tilde y +
            crossReal (classicalGradReal (η n) y) (Φ_tilde y)‖ ≤
          ‖classicalCurlReal Φ_tilde y‖ + K_supp.indicator (fun _ ↦ 4 * C_η * C_Φ) y := by
        calc _ ≤ ‖η n y • classicalCurlReal Φ_tilde y‖ +
              ‖crossReal (classicalGradReal (η n) y) (Φ_tilde y)‖ := norm_add_le _ _
          _ ≤ ‖classicalCurlReal Φ_tilde y‖ +
                K_supp.indicator (fun _ ↦ 4 * C_η * C_Φ) y := by
              refine add_le_add ?_ (hcross_bd n y hy)
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
              exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    · filter_upwards [ae_restrict_mem hHpos_open.measurableSet] with y hy
      rw [mem_euclideanUpperHalfSpace] at hy
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / verticalCoord y)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hgt1 : 1 < ((n : ℝ) + 1) * verticalCoord y - 1 := by
        have hlt : 2 / verticalCoord y < (n : ℝ) + 1 :=
          lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
        have hmul := (div_lt_iff₀ hy).mp hlt
        linarith
      have hη1 : η n y = 1 := Real.smoothTransition.one_of_one_le hgt1.le
      have hgrad0 : classicalGradReal (η n) y = 0 := by
        ext j
        simp only [classicalGradReal_apply, hη_grad n y j, PiLp.zero_apply]
        split_ifs
        · rw [hCη_zero _ (Or.inr hgt1), mul_zero]
        · rfl
      rw [classicalCurlReal_smul ((hη_cd n).of_le (by simp)) hΦ_cd1 y, hη1, one_smul, hgrad0,
        crossReal_zero_left, add_zero]
  have hlim_R : Tendsto (fun n : ℕ ↦ ∫ y in Hpos, ⟪H y, η n y • Φ_tilde y⟫_ℝ)
      atTop (nhds (∫ y in Hpos, ⟪H y, Φ_tilde y⟫_ℝ)) := by
    have hΦ_mem : MemLp Φ_tilde 2 (volume.restrict Hpos) :=
      (memLp_of_isSmoothCompactRealVec3TestOn hΦ).mono_measure Measure.restrict_le_self
    refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖H y‖ * ‖Φ_tilde y‖)
      (fun n ↦ ?_) (hcurl.2.1.norm.integrable_mul hΦ_mem.norm) (fun n ↦ ?_) ?_
    · have hm : MemLp (fun y ↦ η n y • Φ_tilde y) 2 (volume.restrict Hpos) :=
        hΦ_mem.mono
          (((hη_cd n).continuous.aestronglyMeasurable).smul hΦ_mem.aestronglyMeasurable)
          (Eventually.of_forall fun y ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
            exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _))
      exact (integrable_inner_euclid3_two hcurl.2.1 hm).aestronglyMeasurable
    · refine Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_eq_abs, inner_smul_right, abs_mul,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      calc η n y * |⟪H y, Φ_tilde y⟫_ℝ|
          ≤ 1 * (‖H y‖ * ‖Φ_tilde y‖) :=
            mul_le_mul (Real.smoothTransition.le_one _) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) zero_le_one
        _ = ‖H y‖ * ‖Φ_tilde y‖ := one_mul _
    · filter_upwards [ae_restrict_mem hHpos_open.measurableSet] with y hy
      rw [mem_euclideanUpperHalfSpace] at hy
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / verticalCoord y)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hgt1 : 1 < ((n : ℝ) + 1) * verticalCoord y - 1 := by
        have hlt : 2 / verticalCoord y < (n : ℝ) + 1 :=
          lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
        have hmul := (div_lt_iff₀ hy).mp hlt
        linarith
      dsimp only [η]
      rw [Real.smoothTransition.one_of_one_le hgt1.le, one_smul]
  exact tendsto_nhds_unique (hlim_L.congr heq_n) hlim_R

/-- Even--odd reflection of a vector field with weak curl $\nabla \times W = H$ on $\mathbb{R}^3_+$
produces a whole-space weak curl identity $\nabla \times \bar W = \bar H$ on $\mathbb{R}^3$. -/
public theorem reflect_weakCurl_to_wholeSpace
    {W H : Euclid3 → Euclid3}
    (hcurl : HasRealWeakCurlOn (euclideanUpperHalfSpace 3) W H) :
    let W_bar : Euclid3 → Euclid3 := fun y ↦
      if 0 ≤ verticalCoord y then W y
      else WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp (W (reflectVertical y)))
    let H_bar : Euclid3 → Euclid3 := fun y ↦
      if 0 ≤ verticalCoord y then H y
      else -(WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp (H (reflectVertical y))))
    HasRealWeakCurlOn Set.univ W_bar H_bar ∧
      lpNorm W_bar 2 volume ≤ 2 * lpNorm W 2 (volume.restrict (euclideanUpperHalfSpace 3)) ∧
      lpNorm H_bar 2 volume ≤ 2 * lpNorm H 2 (volume.restrict (euclideanUpperHalfSpace 3)) := by
  dsimp only
  let Hpos : Set Euclid3 := euclideanUpperHalfSpace 3
  let W_bar : Euclid3 → Euclid3 := fun y ↦
    if 0 ≤ verticalCoord y then W y
    else WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp (W (reflectVertical y)))
  let H_bar : Euclid3 → Euclid3 := fun y ↦
    if 0 ≤ verticalCoord y then H y
    else -(WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp (H (reflectVertical y))))
  have hR_cont :
      Continuous (fun v : Euclid3 ↦ WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp v)) := by
    have heq : (fun v : Euclid3 ↦ WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp v)) =
        reflectVertical := funext fun v ↦ by ext i; rw [reflectVertical_eq_mulVec]
    rw [heq]; exact reflectLinearIsometryEquiv.continuous
  obtain ⟨hW_mem, hW_bd⟩ := memLp_and_lpNorm_piecewise_reflect (f := W_bar) hcurl.1
    (hR_cont.comp_aestronglyMeasurable hcurl.1.aestronglyMeasurable)
    (fun y ↦ norm_reflectMatrix_mulVec (W y))
    (fun y hy ↦ by simp only [W_bar, hy.le, ↓reduceIte])
    (fun y hy ↦ by simp only [W_bar, not_le.mpr hy, ↓reduceIte])
  obtain ⟨hH_mem, hH_bd⟩ := memLp_and_lpNorm_piecewise_reflect (f := H_bar) hcurl.2.1
    (fNeg := fun y ↦ -(WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp (H y))))
    (hR_cont.neg.comp_aestronglyMeasurable hcurl.2.1.aestronglyMeasurable)
    (fun y ↦ by rw [norm_neg, norm_reflectMatrix_mulVec])
    (fun y hy ↦ by simp only [H_bar, hy.le, ↓reduceIte])
    (fun y hy ↦ by simp only [H_bar, not_le.mpr hy, ↓reduceIte])
  refine ⟨⟨by rwa [Measure.restrict_univ], by rwa [Measure.restrict_univ],
    fun Φ hΦ ↦ ?_⟩, hW_bd, hH_bd⟩
  rw [Measure.restrict_univ]
  have hΦ_cd1 : ∀ k : Fin 3, ContDiff ℝ 1 (fun z ↦ Φ z k) :=
    fun k ↦ (hΦ k).2.1.of_le (by simp)
  let Φ_R : Euclid3 → Euclid3 :=
    fun z ↦ WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp (Φ (reflectVertical z)))
  let Φ_tilde : Euclid3 → Euclid3 := fun z ↦ Φ z - Φ_R z
  have hΦ_R_test : IsSmoothCompactRealVec3TestOn Set.univ Φ_R := by
    intro k
    have heq : (fun z ↦ Φ_R z k) =
        fun z ↦ (if k = 2 then (-1 : ℝ) else 1) * Φ (reflectVertical z) k := by
      ext z
      change (reflectMatrix *ᵥ WithLp.ofLp (Φ (reflectVertical z))) k = _
      rw [reflectMatrix_mulVec_apply]
      fin_cases k <;> simp
    rw [heq]
    exact ⟨(hasCompactSupport_comp_reflectVertical (hΦ k).1).mul_left,
      contDiff_const.mul
        ((hΦ k).2.1.comp reflectLinearIsometryEquiv.toContinuousLinearEquiv.contDiff),
      subset_univ _⟩
  have hΦ_tilde_test : IsSmoothCompactRealVec3TestOn Set.univ Φ_tilde := fun k ↦
    ⟨(hΦ k).1.sub (hΦ_R_test k).1, (hΦ k).2.1.sub (hΦ_R_test k).2.1, subset_univ _⟩
  have hΦ_mem : MemLp Φ 2 volume := memLp_of_isSmoothCompactRealVec3TestOn hΦ
  have hΦ_R_mem : MemLp Φ_R 2 volume := memLp_of_isSmoothCompactRealVec3TestOn hΦ_R_test
  have hint_L : Integrable (fun y ↦ ⟪W_bar y, classicalCurlReal Φ y⟫_ℝ) volume :=
    integrable_inner_euclid3_two hW_mem
      (memLp_classicalCurlReal_of_isSmoothCompactRealVec3TestOn hΦ)
  have hint_R : Integrable (fun y ↦ ⟪H_bar y, Φ y⟫_ℝ) volume :=
    integrable_inner_euclid3_two hH_mem hΦ_mem
  have hL_eq : (∫ y, ⟪W_bar y, classicalCurlReal Φ y⟫_ℝ) =
      ∫ y in Hpos, ⟪W y, classicalCurlReal Φ_tilde y⟫_ℝ := by
    rw [integral_eq_add_reflectVertical hint_L]
    have h1 : (∫ y in Hpos, ⟪W_bar y, classicalCurlReal Φ y⟫_ℝ) =
        ∫ y in Hpos, ⟪W y, classicalCurlReal Φ y⟫_ℝ :=
      setIntegral_congr_fun (isOpen_euclideanUpperHalfSpace 3).measurableSet fun y hy ↦ by
        rw [mem_euclideanUpperHalfSpace] at hy
        simp only [W_bar, hy.le, ↓reduceIte]
    have h2 :
        (∫ y in Hpos,
          ⟪W_bar (reflectVertical y), classicalCurlReal Φ (reflectVertical y)⟫_ℝ) =
          ∫ y in Hpos, ⟪W y, -(classicalCurlReal Φ_R y)⟫_ℝ :=
      setIntegral_congr_fun (isOpen_euclideanUpperHalfSpace 3).measurableSet fun y hy ↦ by
        rw [mem_euclideanUpperHalfSpace] at hy
        have hneg : ¬ (0 ≤ verticalCoord (reflectVertical y)) := by
          rw [verticalCoord_reflectVertical]; linarith
        simp only [W_bar, hneg, ↓reduceIte, reflectVertical_involutive]
        have hcurlR := classicalCurlReal_reflect hΦ_cd1 y
        dsimp only at hcurlR
        have hnegR : -(classicalCurlReal Φ_R y) = WithLp.toLp 2
            (reflectMatrix *ᵥ WithLp.ofLp (classicalCurlReal Φ (reflectVertical y))) := by
          rw [hcurlR, neg_neg]
        rw [hnegR]
        have htr := inner_mulVec_transpose_right reflectMatrix (W y)
          (classicalCurlReal Φ (reflectVertical y))
        rw [reflectMatrix_transpose] at htr
        exact htr.symm
    rw [h1, h2]
    have hint1 : IntegrableOn (fun y ↦ ⟪W y, classicalCurlReal Φ y⟫_ℝ) Hpos volume :=
      integrable_inner_euclid3_two hcurl.1
        ((memLp_classicalCurlReal_of_isSmoothCompactRealVec3TestOn hΦ).mono_measure
          Measure.restrict_le_self)
    have hint2 : IntegrableOn (fun y ↦ ⟪W y, -(classicalCurlReal Φ_R y)⟫_ℝ) Hpos volume :=
      integrable_inner_euclid3_two hcurl.1
        ((memLp_classicalCurlReal_of_isSmoothCompactRealVec3TestOn hΦ_R_test).neg.mono_measure
          Measure.restrict_le_self)
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun (isOpen_euclideanUpperHalfSpace 3).measurableSet fun y _ ↦ ?_
    have hsub :
        classicalCurlReal Φ_tilde y = classicalCurlReal Φ y + -(classicalCurlReal Φ_R y) := by
      rw [← sub_eq_add_neg]
      have hpd_sub (a b : Fin 3) :
          partialDerivReal a (fun z ↦ Φ_tilde z b) y =
            partialDerivReal a (fun z ↦ Φ z b) y -
              partialDerivReal a (fun z ↦ Φ_R z b) y := by
        have h1 := ((hΦ_cd1 b).differentiable one_ne_zero y).hasFDerivAt
        have h2 := (((hΦ_R_test b).2.1.of_le (by simp)).differentiable
          one_ne_zero y).hasFDerivAt
        have hsub_fd : HasFDerivAt (fun z ↦ Φ_tilde z b)
            (fderiv ℝ (fun z ↦ Φ z b) y - fderiv ℝ (fun z ↦ Φ_R z b) y) y := h1.sub h2
        simp only [partialDerivReal_apply, hsub_fd.fderiv, sub_apply]
      ext l
      match l with
      | 0 =>
        rw [PiLp.sub_apply, classicalCurlReal_apply_zero, classicalCurlReal_apply_zero,
          classicalCurlReal_apply_zero, hpd_sub, hpd_sub]; ring
      | 1 =>
        rw [PiLp.sub_apply, classicalCurlReal_apply_one, classicalCurlReal_apply_one,
          classicalCurlReal_apply_one, hpd_sub, hpd_sub]; ring
      | 2 =>
        rw [PiLp.sub_apply, classicalCurlReal_apply_two, classicalCurlReal_apply_two,
          classicalCurlReal_apply_two, hpd_sub, hpd_sub]; ring
    rw [hsub, inner_add_right]
  have hR_eq : (∫ y, ⟪H_bar y, Φ y⟫_ℝ) = ∫ y in Hpos, ⟪H y, Φ_tilde y⟫_ℝ := by
    rw [integral_eq_add_reflectVertical hint_R]
    have h1 : (∫ y in Hpos, ⟪H_bar y, Φ y⟫_ℝ) = ∫ y in Hpos, ⟪H y, Φ y⟫_ℝ :=
      setIntegral_congr_fun (isOpen_euclideanUpperHalfSpace 3).measurableSet fun y hy ↦ by
        rw [mem_euclideanUpperHalfSpace] at hy
        simp only [H_bar, hy.le, ↓reduceIte]
    have h2 : (∫ y in Hpos, ⟪H_bar (reflectVertical y), Φ (reflectVertical y)⟫_ℝ) =
        ∫ y in Hpos, ⟪H y, -(Φ_R y)⟫_ℝ :=
      setIntegral_congr_fun (isOpen_euclideanUpperHalfSpace 3).measurableSet fun y hy ↦ by
        rw [mem_euclideanUpperHalfSpace] at hy
        have hneg : ¬ (0 ≤ verticalCoord (reflectVertical y)) := by
          rw [verticalCoord_reflectVertical]; linarith
        simp only [H_bar, hneg, ↓reduceIte, reflectVertical_involutive, inner_neg_left,
          inner_neg_right]
        congr 1
        have htr := inner_mulVec_transpose_right reflectMatrix (H y) (Φ (reflectVertical y))
        rw [reflectMatrix_transpose] at htr
        exact htr.symm
    rw [h1, h2]
    have hint1 : IntegrableOn (fun y ↦ ⟪H y, Φ y⟫_ℝ) Hpos volume :=
      integrable_inner_euclid3_two hcurl.2.1 (hΦ_mem.mono_measure Measure.restrict_le_self)
    have hint2 : IntegrableOn (fun y ↦ ⟪H y, -(Φ_R y)⟫_ℝ) Hpos volume :=
      integrable_inner_euclid3_two hcurl.2.1 (hΦ_R_mem.neg.mono_measure Measure.restrict_le_self)
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun (isOpen_euclideanUpperHalfSpace 3).measurableSet fun y _ ↦ ?_
    rw [← inner_add_right, ← sub_eq_add_neg]
  rw [hL_eq, hR_eq]
  refine weakCurl_halfSpace_tangentialZero_test hcurl hΦ_tilde_test fun y hy0 ↦ ?_
  have hsig : reflectVertical y = y := by
    rw [← euclideanSplitJoin_tangentialCoord_verticalCoord (reflectVertical y),
      tangentialCoord_reflectVertical, verticalCoord_reflectVertical, hy0, neg_zero, ← hy0,
      euclideanSplitJoin_tangentialCoord_verticalCoord]
  constructor <;> simp [Φ_tilde, Φ_R, hsig, reflectMatrix_mulVec_apply]

/-- Combined Piola transport + vertical reflection from the $C^{1,1}$ epigraph
$\Omega_\varphi = \{x_3 > \varphi(x')\}$ to the whole space $\mathbb{R}^3$: given
$(u, w, g)$ on $\Omega_\varphi$ with $\nabla \times u = w$ and $\mathrm{div}\,u = g$,
$u \cdot \nu = 0$ on $\partial\Omega_\varphi$, produces reflected fields
$(\bar W, \bar H, \bar G)$ on $\mathbb{R}^3$ satisfying $\nabla \times \bar W = \bar H$ and
$\mathrm{div}(B \bar W) = \bar G$ where
$B = \mathrm{orthoFlattenReflectedInvMetric}\,\varphi\,\delta$,
$\bar W(y) = J(y)^\top u(\Psi(y))$ on $\mathbb{R}^3_+$, and uniform $L^2$ bounds depending only
on $(\varphi, M)$. -/
public theorem reflect_piola_curl_div {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) :
    let δ := orthoFlattenDelta M
    let Ψ := orthoFlattenMap φ δ
    let J := orthoFlattenJacMatrix φ δ
    let B := orthoFlattenReflectedInvMetric φ δ
    let Ω_φ : Set Euclid3 := {x | φ (tangentialCoord x) < verticalCoord x}
    ∃ C_W C_H C_G : ℝ, 0 < C_W ∧ 0 < C_H ∧ 0 < C_G ∧
      ∀ (u w : Euclid3 → Euclid3) (g : Euclid3 → ℝ),
        HasRealWeakCurlOn Ω_φ u w →
        HasRealZeroNormalTraceOn Ω_φ u g →
        ∃ (W_bar H_bar : Euclid3 → Euclid3) (G_bar : Euclid3 → ℝ),
          (∀ y ∈ euclideanUpperHalfSpace 3,
            W_bar y = WithLp.toLp 2 ((J y)ᵀ *ᵥ WithLp.ofLp (u (Ψ y)))) ∧
          HasRealWeakCurlOn Set.univ W_bar H_bar ∧
          HasRealWeakDivOn Set.univ
            (fun y ↦ WithLp.toLp 2 (B y *ᵥ WithLp.ofLp (W_bar y))) G_bar ∧
          lpNorm W_bar 2 volume ≤ C_W * lpNorm u 2 (volume.restrict Ω_φ) ∧
          lpNorm H_bar 2 volume ≤ C_H * lpNorm w 2 (volume.restrict Ω_φ) ∧
          lpNorm G_bar 2 volume ≤ C_G * lpNorm g 2 (volume.restrict Ω_φ) := by
  dsimp only
  let δ := orthoFlattenDelta M
  let Ψ := orthoFlattenMap φ δ
  let J := orthoFlattenJacMatrix φ δ
  let A := orthoFlattenReflectedMetric φ δ
  let B := orthoFlattenReflectedInvMetric φ δ
  let Ω_φ : Set Euclid3 := {x | φ (tangentialCoord x) < verticalCoord x}
  obtain ⟨C_V, C_G, _, hCG, hcontra⟩ :=
    contravariant_piola_zeroNormalTrace hM hφ_cd hφ_bd hφ_lip
  obtain ⟨C_W, C_H, hCW, hCH, hcov⟩ :=
    covariant_piola_weakCurl hM hφ_cd hφ_bd hφ_lip
  refine ⟨2 * C_W, 2 * C_H, 2 * C_G, by positivity, by positivity, by positivity,
    fun u w g hcurl hnt ↦ ?_⟩
  obtain ⟨hnt_H, _, hG_bd⟩ := hcontra u g hnt
  obtain ⟨hcurl_H, hW_bd, hH_bd⟩ := hcov u w hcurl
  let V : Euclid3 → Euclid3 :=
    fun y ↦ WithLp.toLp 2 ((J y).det • ((J y)⁻¹ *ᵥ WithLp.ofLp (u (Ψ y))))
  let G : Euclid3 → ℝ := fun y ↦ (J y).det * g (Ψ y)
  let W : Euclid3 → Euclid3 := fun y ↦ WithLp.toLp 2 ((J y)ᵀ *ᵥ WithLp.ofLp (u (Ψ y)))
  let H : Euclid3 → Euclid3 :=
    fun y ↦ WithLp.toLp 2 ((J y).det • ((J y)⁻¹ *ᵥ WithLp.ofLp (w (Ψ y))))
  obtain ⟨hdiv_univ, _, hGbar_bd⟩ := reflect_zeroNormalTrace_to_wholeSpace_div hnt_H
  obtain ⟨hcurl_univ, hWbar_bd, hHbar_bd⟩ := reflect_weakCurl_to_wholeSpace hcurl_H
  let W_bar : Euclid3 → Euclid3 := fun y ↦
    if 0 ≤ verticalCoord y then W y
    else WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp (W (reflectVertical y)))
  let V_bar : Euclid3 → Euclid3 := fun y ↦
    if 0 ≤ verticalCoord y then V y
    else WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp (V (reflectVertical y)))
  let H_bar : Euclid3 → Euclid3 := fun y ↦
    if 0 ≤ verticalCoord y then H y
    else -(WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp (H (reflectVertical y))))
  let G_bar : Euclid3 → ℝ := fun y ↦
    if 0 ≤ verticalCoord y then G y else G (reflectVertical y)
  have hBW_pos (y : Euclid3) (hy : 0 ≤ verticalCoord y) :
      B y *ᵥ WithLp.ofLp (W y) = WithLp.ofLp (V y) := by
    have hdet_pos : 0 < (J y).det :=
      lt_of_lt_of_le (by norm_num) (det_orthoFlattenJacMatrix_ge hM hφ_cd hφ_bd hφ_lip y)
    have hunit : IsUnit (J y).det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
    have hAV : A y *ᵥ WithLp.ofLp (V y) = WithLp.ofLp (W y) := by
      have hA_eq : A y = (J y).det⁻¹ • ((J y)ᵀ * J y) := by
        dsimp only [A]
        rw [orthoFlattenReflectedMetric_of_nonneg φ δ hy, orthoFlattenMetric_eq]
      rw [hA_eq]
      change ((J y).det⁻¹ • ((J y)ᵀ * J y)) *ᵥ
          ((J y).det • ((J y)⁻¹ *ᵥ WithLp.ofLp (u (Ψ y)))) =
        (J y)ᵀ *ᵥ WithLp.ofLp (u (Ψ y))
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
        inv_mul_cancel₀ hdet_pos.ne', one_smul,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
    calc B y *ᵥ WithLp.ofLp (W y)
        = B y *ᵥ (A y *ᵥ WithLp.ofLp (V y)) := by rw [← hAV]
      _ = (B y * A y) *ᵥ WithLp.ofLp (V y) := Matrix.mulVec_mulVec _ _ _
      _ = WithLp.ofLp (V y) := by
          rw [orthoFlattenReflectedInvMetric_mul hM hφ_cd hφ_bd hφ_lip y, Matrix.one_mulVec]
  have hBW_eq : (fun y ↦ WithLp.toLp 2 (B y *ᵥ WithLp.ofLp (W_bar y))) = V_bar := by
    funext y
    by_cases hy : 0 ≤ verticalCoord y
    · simp only [W_bar, V_bar, hy, ↓reduceIte]
      ext i; exact congrFun (hBW_pos y hy) i
    · have hpos_sig : 0 ≤ verticalCoord (reflectVertical y) := by
        rw [verticalCoord_reflectVertical]; linarith
      have hB_sig : B y = reflectMatrix * B (reflectVertical y) * reflectMatrix := by
        have h :=
          orthoFlattenReflectedInvMetric_reflect hM hφ_cd hφ_bd hφ_lip (reflectVertical y)
        simpa only [reflectVertical_involutive] using h
      simp only [W_bar, V_bar, hy, ↓reduceIte]
      ext i
      change (B y *ᵥ (reflectMatrix *ᵥ WithLp.ofLp (W (reflectVertical y)))) i =
        (reflectMatrix *ᵥ WithLp.ofLp (V (reflectVertical y))) i
      rw [hB_sig, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        reflectMatrix_mul_self, Matrix.mul_one, ← Matrix.mulVec_mulVec,
        hBW_pos (reflectVertical y) hpos_sig]
  refine ⟨W_bar, H_bar, G_bar, fun y hy ↦ ?_, hcurl_univ, ?_, ?_, ?_, ?_⟩
  · rw [mem_euclideanUpperHalfSpace] at hy
    simp only [W_bar, hy.le, ↓reduceIte]
    rfl
  · rw [hBW_eq]
    exact hdiv_univ
  · calc lpNorm W_bar 2 volume
        ≤ 2 * lpNorm W 2 (volume.restrict (euclideanUpperHalfSpace 3)) := hWbar_bd
      _ ≤ 2 * (C_W * lpNorm u 2 (volume.restrict Ω_φ)) :=
          mul_le_mul_of_nonneg_left hW_bd (by norm_num)
      _ = 2 * C_W * lpNorm u 2 (volume.restrict Ω_φ) := by ring
  · calc lpNorm H_bar 2 volume
        ≤ 2 * lpNorm H 2 (volume.restrict (euclideanUpperHalfSpace 3)) := hHbar_bd
      _ ≤ 2 * (C_H * lpNorm w 2 (volume.restrict Ω_φ)) :=
          mul_le_mul_of_nonneg_left hH_bd (by norm_num)
      _ = 2 * C_H * lpNorm w 2 (volume.restrict Ω_φ) := by ring
  · calc lpNorm G_bar 2 volume
        ≤ 2 * lpNorm G 2 (volume.restrict (euclideanUpperHalfSpace 3)) := hGbar_bd
      _ ≤ 2 * (C_G * lpNorm g 2 (volume.restrict Ω_φ)) :=
          mul_le_mul_of_nonneg_left hG_bd (by norm_num)
      _ = 2 * C_G * lpNorm g 2 (volume.restrict Ω_φ) := by ring

end HalfSpaceReflectionTheorems

end MeasureTheory
