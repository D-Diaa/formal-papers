module

public import PaperLib.Optimization.Conic.SymmetricConeVolumes

import PaperLib.Optimization.Conic.LorentzJordan
import PaperLib.Optimization.Conic.SymmetricKronecker

/-!
# General-Dimension Interval Volumes and Volume Characteristic Property for Lorentz and PSD Cones

This module establishes the all-dimension Euclidean order-interval volume scaling formulas and the
volume characteristic property for every finite-dimensional Lorentz light cone
$\Lambda_d^1 = \mathcal{Q}(\mathbb{R}^d)$ and every real positive semidefinite cone
$\mathbb{S}_+^d$ ($d \in \mathbb{N}$), together with exact low-dimensional consistency identities
matching the explicit $d = 1$ and $d = 2$ formulas in `VolumeCharacteristic` and
`SymmetricConeVolumes`.

## Main declarations

- **General Lorentz cones $\Lambda_d^1$ (`d : ℕ`)**:
  - `ProperCone.lorentzVolume_eq_volume_coneInterval`: exact Lebesgue volume
    `volume.real (coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin d))) ρ) = lorentzVolume ρ`
    for all `ρ ∈ secondOrderCone (EuclideanSpace ℝ (Fin d))`
    (interior via `Matrix.socScaling` / `socCoordEquiv`, boundary via one-dimensional ray collapse).
  - `ProperCone.volumeCharLorentzIntegral`, `ProperCone.volumeCharLorentzIntegral_apply_one`,
    `ProperCone.hasVolumeCharacteristic_secondOrderCone`.
  - `ProperCone.volumeCharLorentzIntegral_one_eq`, `ProperCone.volumeCharLorentzIntegral_two_eq`.
- **General PSD cones $\mathbb{S}_+^d$ (`d : ℕ`)**:
  - `ProperCone.psdVolume_eq_volume_coneInterval`: exact Frobenius Haar-Lebesgue volume
    `volume.real (coneInterval (psdCone (Fin d)) ρ) = psdVolume ρ` for all `ρ ∈ psdCone (Fin d)`
    (interior via spectral square-root congruence and the AHO eigenbasis determinant of
    `Matrix.symmKronecker`, singular boundary via kernel rank-one hyperplane).
  - `ProperCone.volumeCharPsdIntegral`, `ProperCone.volumeCharPsdIntegral_apply_one`,
    `ProperCone.hasVolumeCharacteristic_psdCone`.
  - `ProperCone.volumeCharPsdIntegral_two_eq`.
- **Non-vacuity witnesses (`d = 3`)**:
  - `ProperCone.hasVolumeCharacteristic_secondOrderCone_three_witnesses`,
    `ProperCone.hasVolumeCharacteristic_psdCone_three_witnesses`.
-/

public section

namespace ProperCone

open scoped Matrix

open PaperLib.ProperCone (ConeLe coneLe_iff coneInterval mem_coneInterval_iff isClosed_coneInterval
  coneLe_secondOrderCone_iff HasVolumeCharacteristic)
open PaperLib.Optimization.Conic (lorentzUnitApex lorentzUnitApex_fst lorentzUnitApex_snd
  lorentzUnitApex_mem_secondOrderCone lorentzUnitVolume lorentzUnitVolume_def
  lorentzUnitVolume_pos lorentzVolume lorentzVolume_apply
  hasVolumeCharacteristic_secondOrderCone_one psdUnitApex psdUnitApex_toMatrix
  psdUnitApex_mem_psdCone psdUnitVolume psdUnitVolume_eq_volume_coneInterval psdUnitVolume_pos
  psdVolume psdVolume_apply volumeCharLorentz volumeCharPsd)

private lemma map_volume_conj_pi {E ι : Type*} [MeasureTheory.MeasureSpace E] [Fintype ι]
    (e : E ≃ᵐ (ι → ℝ))
    (he : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume)
    (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (hdet : LinearMap.det L ≠ 0) :
    MeasureTheory.Measure.map (fun x ↦ e.symm (L (e x))) MeasureTheory.volume =
      ENNReal.ofReal |(LinearMap.det L)⁻¹| • MeasureTheory.volume := by
  have hL : Measurable L := L.continuous_of_finiteDimensional.measurable
  calc MeasureTheory.Measure.map (fun x ↦ e.symm (L (e x))) MeasureTheory.volume
      = MeasureTheory.Measure.map e.symm
          (MeasureTheory.Measure.map L (MeasureTheory.Measure.map e MeasureTheory.volume)) := by
          rw [MeasureTheory.Measure.map_map hL e.measurable,
            MeasureTheory.Measure.map_map e.symm.measurable (hL.comp e.measurable)]; rfl
    _ = ENNReal.ofReal |(LinearMap.det L)⁻¹| • MeasureTheory.volume := by
          rw [he.map_eq, MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet,
            MeasureTheory.Measure.map_smul _ e.symm.measurable.aemeasurable, he.symm.map_eq]

private lemma setIntegral_rpow_change_of_vars {E : Type*} [TopologicalSpace E]
    [MeasureTheory.MeasureSpace E] [BorelSpace E] {Φ : E → E} {g : E → ℝ} {s t : Set E}
    {c J q : ℝ} (hc : 0 ≤ c) (hJ : 0 ≤ J) (hq : 0 ≤ q) (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hΦ_meas : Measurable Φ) (hg_cont : Continuous g)
    (hpre : Φ ⁻¹' t = s)
    (hmap : MeasureTheory.Measure.map Φ MeasureTheory.volume =
      ENNReal.ofReal J • MeasureTheory.volume)
    (hscale : ∀ x ∈ s, g x = c * g (Φ x) ∧ 0 ≤ g (Φ x)) :
    ∫ x in s, (g x) ^ q = (c ^ q * J) * ∫ y in t, (g y) ^ q := by
  have hfun_on : Set.EqOn (fun x ↦ (g x) ^ q) (fun x ↦ c ^ q * (g (Φ x)) ^ q) s := fun x hx ↦ by
    dsimp only; rw [(hscale x hx).1, Real.mul_rpow hc (hscale x hx).2]
  have hcont : Continuous fun y ↦ (g y) ^ q := (Real.continuous_rpow_const hq).comp hg_cont
  rw [MeasureTheory.setIntegral_congr_fun hs hfun_on, MeasureTheory.integral_const_mul, ← hpre,
    ← MeasureTheory.setIntegral_map ht hcont.aestronglyMeasurable hΦ_meas.aemeasurable,
    hmap, MeasureTheory.Measure.restrict_smul, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal hJ, smul_eq_mul, ← mul_assoc]

/-! ### General-dimension Lorentz cones $\Lambda_d^1$ -/

section LorentzGeneral

private noncomputable def lorentzCoordMeasEquiv (d : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ≃ᵐ (Fin (d + 1) → ℝ) :=
  (socCoordEquiv d).toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm

private lemma measurePreserving_lorentzCoordMeasEquiv (d : ℕ) :
    MeasureTheory.MeasurePreserving (lorentzCoordMeasEquiv d)
      MeasureTheory.volume MeasureTheory.volume :=
  (PiLp.volume_preserving_ofLp (Fin (d + 1))).comp (socCoordEquiv d).measurePreserving

private lemma lorentzCoordMeasEquiv_lorentzUnitApex (d : ℕ) :
    lorentzCoordMeasEquiv d (lorentzUnitApex d) = socJordanOne d := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
  · change socCoordEquiv d (lorentzUnitApex d) 0 = socJordanOne d 0; simp
  · change socCoordEquiv d (lorentzUnitApex d) j.succ = socJordanOne d j.succ; simp

private lemma lorentzQuadForm_lorentzCoordMeasEquiv (d : ℕ)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    lorentzQuadForm (lorentzCoordMeasEquiv d z) = z.fst ^ 2 - ‖z.snd‖ ^ 2 := by
  rw [lorentzQuadForm_eq_head_sq_sub_norm_sq]
  have h0 : lorentzCoordMeasEquiv d z 0 = z.fst := rfl
  have htail : WithLp.toLp 2 (socTail (lorentzCoordMeasEquiv d z)) = z.snd := by ext i; rfl
  rw [h0, htail]

private lemma mem_lorentzCone_lorentzCoordMeasEquiv_iff {d : ℕ}
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    lorentzCoordMeasEquiv d z ∈ lorentzCone d ↔
      z ∈ secondOrderCone (EuclideanSpace ℝ (Fin d)) := by
  rw [mem_lorentzCone_iff_mem_secondOrderCone]
  change (socCoordEquiv d).symm (WithLp.toLp 2 (socCoordEquiv d z).ofLp) ∈ _ ↔ _
  simp

private lemma socScaling_mulVec_lorentzQuadForm {d : ℕ} {ω : ℝ} {t : Fin (d + 1) → ℝ}
    (hω : ω ≠ 0) (ht0 : 1 + t 0 ≠ 0) (ht : lorentzQuadForm t = 1) (y : Fin (d + 1) → ℝ) :
    lorentzQuadForm (Matrix.socScaling ω t *ᵥ y) = ω ^ 2 * lorentzQuadForm y := by
  have h1 : Matrix.socScaling ω t *ᵥ y = y ᵥ* Matrix.socScaling ω t := by
    rw [← Matrix.mulVec_transpose, Matrix.socScaling_transpose]
  rw [lorentzQuadForm_def, lorentzBilinear_def]
  nth_rw 1 [h1]
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.socScaling_mul_lorentzSignature_mul_socScaling hω ht0 ht, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, ← lorentzBilinear_def, ← lorentzQuadForm_def]

private lemma socScaling_mulVec_mem_lorentzCone {d : ℕ} {ω : ℝ} {t : Fin (d + 1) → ℝ}
    (hω : 0 < ω) (ht_int : t ∈ lorentzConeInterior d) (ht : lorentzQuadForm t = 1)
    {y : Fin (d + 1) → ℝ} (hy : y ∈ lorentzCone d) :
    Matrix.socScaling ω t *ᵥ y ∈ lorentzCone d := by
  have ht0 : 1 + t 0 ≠ 0 := by
    linarith [(mem_lorentzConeInterior_iff_lorentzQuadForm.mp ht_int).1]
  rw [mem_lorentzCone_iff_lorentzQuadForm]
  refine ⟨?_, ?_⟩
  · have hhead : (Matrix.socScaling ω t *ᵥ y) 0 = ω * (t ⬝ᵥ y) := by
      rw [← socJordanOne_dotProduct (Matrix.socScaling ω t *ᵥ y), Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.socScaling_transpose,
        Matrix.socScaling_mulVec_socJordanOne ω ht0, smul_dotProduct, smul_eq_mul, dotProduct_comm]
    rw [hhead]
    exact mul_nonneg hω.le
      (dotProduct_nonneg_of_mem_lorentzCone (lorentzConeInterior_subset_lorentzCone ht_int) hy)
  · rw [socScaling_mulVec_lorentzQuadForm hω.ne' ht0 ht]
    exact mul_nonneg (sq_nonneg ω) (mem_lorentzCone_iff_lorentzQuadForm.mp hy).2

private lemma abs_det_socScalingInv {d : ℕ} {ω : ℝ} {t : Fin (d + 1) → ℝ}
    (hω : 0 < ω) (ht0 : 1 + t 0 ≠ 0) (ht : lorentzQuadForm t = 1) :
    |(Matrix.socScalingInv ω t).det| = (ω ^ (d + 1))⁻¹ := by
  have hsig := congrArg Matrix.det
    (Matrix.socScalingInv_mul_lorentzSignature_mul_socScalingInv hω.ne' ht0 ht)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at hsig
  have hJ_ne : (Matrix.lorentzSignature d).det ≠ 0 := by
    have h1 := congrArg Matrix.det (Matrix.lorentzSignature_mul_self d)
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact left_ne_zero_of_mul_eq_one h1
  have hsq : (Matrix.socScalingInv ω t).det ^ 2 = ((ω ^ (d + 1))⁻¹) ^ 2 := by
    refine mul_right_cancel₀ hJ_ne ?_
    calc (Matrix.socScalingInv ω t).det ^ 2 * (Matrix.lorentzSignature d).det
        = (Matrix.socScalingInv ω t).det * (Matrix.lorentzSignature d).det *
            (Matrix.socScalingInv ω t).det := by ring
      _ = (ω ^ 2)⁻¹ ^ (d + 1) * (Matrix.lorentzSignature d).det := hsig
      _ = ((ω ^ (d + 1))⁻¹) ^ 2 * (Matrix.lorentzSignature d).det := by
          rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm 2 (d + 1)]
  rw [← sq_abs] at hsq
  exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp hsq

private lemma lorentzGeneral_interior_integral {d : ℕ}
    {ξ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))}
    (hξ : ξ ∈ secondOrderCone (EuclideanSpace ℝ (Fin d)))
    (hpos : 0 < ξ.fst ^ 2 - ‖ξ.snd‖ ^ 2) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ρ in coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin d))) ξ,
        (ρ.fst ^ 2 - ‖ρ.snd‖ ^ 2) ^ ((((d : ℝ) + 1) / 2) * ((m - 1 : ℕ) : ℝ)) =
      ((ξ.fst ^ 2 - ‖ξ.snd‖ ^ 2) ^ (((d : ℝ) + 1) / 2)) ^ m *
        ∫ z in coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin d))) (lorentzUnitApex d),
          (z.fst ^ 2 - ‖z.snd‖ ^ 2) ^ ((((d : ℝ) + 1) / 2) * ((m - 1 : ℕ) : ℝ)) := by
  let x : Fin (d + 1) → ℝ := lorentzCoordMeasEquiv d ξ
  have hx_q : 0 < lorentzQuadForm x := by rwa [lorentzQuadForm_lorentzCoordMeasEquiv]
  have hx_int : x ∈ lorentzConeInterior d := by
    rw [mem_lorentzConeInterior_iff_lorentzQuadForm]
    have hx_mem : x ∈ lorentzCone d := (mem_lorentzCone_lorentzCoordMeasEquiv_iff ξ).mpr hξ
    refine ⟨lt_of_le_of_ne (mem_lorentzCone_iff_lorentzQuadForm.mp hx_mem).1 fun h0 ↦ ?_, hx_q⟩
    rw [lorentzQuadForm_eq_head_sq_sub_norm_sq, ← h0] at hx_q
    nlinarith [sq_nonneg ‖WithLp.toLp 2 (socTail x)‖]
  set ω : ℝ := lorentzGamma x
  have hω : 0 < ω := lorentzGamma_pos_of_mem_lorentzConeInterior hx_int
  have hω_sq : ω ^ 2 = ξ.fst ^ 2 - ‖ξ.snd‖ ^ 2 := by
    rw [show ω = lorentzGamma x from rfl, lorentzGamma_sq hx_q.le,
      lorentzQuadForm_lorentzCoordMeasEquiv]
  set t : Fin (d + 1) → ℝ := ω⁻¹ • x
  have ht_q : lorentzQuadForm t = 1 := by
    rw [lorentzQuadForm_smul, inv_pow, lorentzGamma_sq hx_q.le, inv_mul_cancel₀ hx_q.ne']
  have ht_int : t ∈ lorentzConeInterior d :=
    mem_lorentzConeInterior_iff_lorentzQuadForm.mpr ⟨(by
      simp only [t, Pi.smul_apply, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hω) (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hx_int).1),
      by linarith⟩
  have ht0 : 1 + t 0 ≠ 0 := by linarith [(mem_lorentzConeInterior_iff_lorentzQuadForm.mp ht_int).1]
  let Ginv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.socScalingInv ω t
  let L : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) := Matrix.toLin' Ginv
  have hL_det_abs : |LinearMap.det L| = (ω ^ (d + 1))⁻¹ := by
    rw [LinearMap.det_toLin']; exact abs_det_socScalingInv hω ht0 ht_q
  have hL_det_ne : LinearMap.det L ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hL_det_abs; exact (inv_ne_zero (pow_pos hω _).ne') hL_det_abs.symm
  let Φ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
    fun ρ ↦ (lorentzCoordMeasEquiv d).symm (L (lorentzCoordMeasEquiv d ρ))
  have hΦ_meas : Measurable Φ :=
    (lorentzCoordMeasEquiv d).symm.measurable.comp
      (L.continuous_of_finiteDimensional.measurable.comp (lorentzCoordMeasEquiv d).measurable)
  have hΦ_map : MeasureTheory.Measure.map Φ MeasureTheory.volume =
      ENNReal.ofReal (ω ^ (d + 1)) • MeasureTheory.volume := by
    rw [map_volume_conj_pi _ (measurePreserving_lorentzCoordMeasEquiv d) L hL_det_ne,
      abs_inv, hL_det_abs, inv_inv]
  have hΦ_mem : ∀ ρ, Φ ρ ∈ secondOrderCone (EuclideanSpace ℝ (Fin d)) ↔
      ρ ∈ secondOrderCone (EuclideanSpace ℝ (Fin d)) := fun ρ ↦ by
    rw [← mem_lorentzCone_lorentzCoordMeasEquiv_iff (Φ ρ),
      ← mem_lorentzCone_lorentzCoordMeasEquiv_iff ρ]
    simp only [Φ, MeasurableEquiv.apply_symm_apply, L, Matrix.toLin'_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ socScaling_mulVec_mem_lorentzCone (inv_pos.mpr hω)
      (lorentzSignature_mulVec_mem_lorentzConeInterior_iff.mpr ht_int) (by simpa using ht_q) h⟩
    have h1 := socScaling_mulVec_mem_lorentzCone hω ht_int ht_q h
    rwa [Matrix.mulVec_mulVec, Matrix.socScaling_mul_socScalingInv hω.ne' ht0 ht_q,
      Matrix.one_mulVec] at h1
  have hΦ_sub : ∀ ρ₁ ρ₂, Φ (ρ₁ - ρ₂) = Φ ρ₁ - Φ ρ₂ := fun ρ₁ ρ₂ ↦ by
    apply (lorentzCoordMeasEquiv d).injective
    have hsub : ∀ a b : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)),
        lorentzCoordMeasEquiv d (a - b) =
          lorentzCoordMeasEquiv d a - lorentzCoordMeasEquiv d b := fun a b ↦ by
      change (socCoordEquiv d (a - b)).ofLp = (socCoordEquiv d a).ofLp - (socCoordEquiv d b).ofLp
      simp
    simp only [Φ, MeasurableEquiv.apply_symm_apply, hsub, map_sub]
  have hΦ_ξ : Φ ξ = lorentzUnitApex d := by
    apply (lorentzCoordMeasEquiv d).injective
    rw [lorentzCoordMeasEquiv_lorentzUnitApex]
    simp only [Φ, MeasurableEquiv.apply_symm_apply, L, Matrix.toLin'_apply]
    exact socScalingInv_hkm_mulVec hx_int
  have hpre : Φ ⁻¹' (coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin d)))
      (lorentzUnitApex d)) = coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin d))) ξ := by
    ext ρ; simp only [Set.mem_preimage, mem_coneInterval_iff, coneLe_iff, hΦ_mem, ← hΦ_ξ, ← hΦ_sub]
  set q : ℝ := (((d : ℝ) + 1) / 2) * ((m - 1 : ℕ) : ℝ)
  rw [setIntegral_rpow_change_of_vars (g := fun z ↦ z.fst ^ 2 - ‖z.snd‖ ^ 2)
    (sq_nonneg ω) (pow_nonneg hω.le _) (by positivity)
    (isClosed_coneInterval _ _).measurableSet (isClosed_coneInterval _ _).measurableSet
    hΦ_meas (by fun_prop) hpre hΦ_map fun ρ hρ ↦ ⟨?_, ?_⟩]
  · congr 1
    rw [← hω_sq, ← Real.rpow_natCast ω 2, ← Real.rpow_mul hω.le, ← Real.rpow_natCast ω (d + 1),
      ← Real.rpow_add hω, ← Real.rpow_mul hω.le, ← Real.rpow_natCast _ m, ← Real.rpow_mul hω.le]
    congr 1; rw [show q = (((d : ℝ) + 1) / 2) * ((m - 1 : ℕ) : ℝ) from rfl, Nat.cast_sub hm]
    push_cast; ring
  · rw [← lorentzQuadForm_lorentzCoordMeasEquiv d ρ,
      ← lorentzQuadForm_lorentzCoordMeasEquiv d (Φ ρ)]
    simp only [Φ, MeasurableEquiv.apply_symm_apply, L, Matrix.toLin'_apply]
    have h1 := socScaling_mulVec_lorentzQuadForm (t := Matrix.lorentzSignature d *ᵥ t)
      (inv_ne_zero hω.ne') (by simpa using ht0) (by simpa using ht_q) (lorentzCoordMeasEquiv d ρ)
    change lorentzQuadForm (lorentzCoordMeasEquiv d ρ) =
      ω ^ 2 * lorentzQuadForm (Matrix.socScaling ω⁻¹ (Matrix.lorentzSignature d *ᵥ t) *ᵥ
        lorentzCoordMeasEquiv d ρ)
    rw [h1, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_pos hω 2).ne', one_mul]
  · nlinarith [mem_secondOrderCone_iff.mp ((hΦ_mem ρ).mpr hρ.1), norm_nonneg (Φ ρ).snd]

private lemma lorentzGeneral_boundary_volume_zero {d : ℕ}
    {ρ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))}
    (hρ : ρ ∈ secondOrderCone (EuclideanSpace ℝ (Fin d)))
    (hbdry : ρ.fst ^ 2 - ‖ρ.snd‖ ^ 2 = 0) :
    MeasureTheory.volume.real
      (coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin d))) ρ) = 0 := by
  have hfst_nn : 0 ≤ ρ.fst := (norm_nonneg ρ.snd).trans (mem_secondOrderCone_iff.mp hρ)
  have hnorm_eq : ‖ρ.snd‖ = ρ.fst := by nlinarith [norm_nonneg ρ.snd]
  have hsub : coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin d))) ρ ⊆
      (Submodule.span ℝ ({ρ} : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) : Set _) := by
    intro z ⟨hz, hle⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    have hzfst_nn : 0 ≤ z.fst := (norm_nonneg z.snd).trans (mem_secondOrderCone_iff.mp hz)
    have hdiff_le : ‖ρ.snd - z.snd‖ ≤ ρ.fst - z.fst := coneLe_secondOrderCone_iff.mp hle
    rcases eq_or_lt_of_le hfst_nn with h0 | hpos
    · have hρ0 : ρ = 0 := (WithLp.equiv 2 _).injective
        (Prod.ext h0.symm (norm_eq_zero.mp (hnorm_eq.trans h0.symm)))
      have hz_fst : z.fst = 0 := by linarith [norm_nonneg (ρ.snd - z.snd)]
      have hz_snd : z.snd = 0 := norm_le_zero_iff.mp (by linarith [mem_secondOrderCone_iff.mp hz])
      have hz0 : z = 0 := (WithLp.equiv 2 _).injective (Prod.ext hz_fst hz_snd)
      exact ⟨0, by simp [hρ0, hz0]⟩
    · have htri : ‖ρ.snd‖ ≤ ‖z.snd‖ + ‖ρ.snd - z.snd‖ := by
        simpa using norm_add_le z.snd (ρ.snd - z.snd)
      have hz_norm : ‖z.snd‖ = z.fst := by linarith [mem_secondOrderCone_iff.mp hz]
      have hd_norm : ‖ρ.snd - z.snd‖ = ρ.fst - z.fst := by linarith [mem_secondOrderCone_iff.mp hz]
      have hinner : inner ℝ z.snd ρ.snd = z.fst * ρ.fst := by
        have hsq := norm_sub_sq_real ρ.snd z.snd
        rw [hd_norm, hnorm_eq, hz_norm, real_inner_comm] at hsq; linarith
      have hcol : ρ.fst • z.snd - z.fst • ρ.snd = 0 := by
        refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hpos.le,
          Real.norm_of_nonneg hzfst_nn, inner_smul_left, inner_smul_right,
          conj_trivial, hinner, hnorm_eq, hz_norm]; ring
      refine ⟨z.fst / ρ.fst, (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)⟩
      · change (z.fst / ρ.fst) * ρ.fst = z.fst; exact div_mul_cancel₀ z.fst hpos.ne'
      · change (z.fst / ρ.fst) • ρ.snd = z.snd
        rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.mp hcol, inv_smul_smul₀ hpos.ne']
  have hne_top : Submodule.span ℝ ({ρ} : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) ≠ ⊤ := by
    intro htop
    rcases eq_or_ne ρ.fst 0 with h0 | hne
    · have hρ0 : ρ = 0 := (WithLp.equiv 2 _).injective
        (Prod.ext h0 (norm_eq_zero.mp (hnorm_eq.trans h0)))
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (show lorentzUnitApex d ∈ Submodule.span ℝ ({ρ} : Set _) by rw [htop]; trivial)
      have hfst := congrArg (fun x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ x.fst) hc
      simp [hρ0] at hfst
    · have hsnd_ne : ρ.snd ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at hnorm_eq; exact hne hnorm_eq.symm
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (show WithLp.toLp 2 ((0 : ℝ), ρ.snd) ∈ Submodule.span ℝ ({ρ} : Set _) by
          rw [htop]; trivial)
      have hc0 : c = 0 := (mul_eq_zero.mp
        (congrArg (fun x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ x.fst) hc)).resolve_right hne
      have hsnd : c • ρ.snd = ρ.snd :=
        congrArg (fun x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ x.snd) hc
      rw [hc0, zero_smul] at hsnd; exact hsnd_ne hsnd.symm
  rw [MeasureTheory.measureReal_def,
    MeasureTheory.measure_mono_null hsub
      (MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ hne_top),
    ENNReal.toReal_zero]

/-- **Exact Lebesgue order-interval volume for general Lorentz cones $\Lambda_d^1$**:
for every `d : ℕ` and `ρ ∈ secondOrderCone (EuclideanSpace ℝ (Fin d))`,
`volume.real (coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin d))) ρ) = lorentzVolume ρ`. -/
theorem lorentzVolume_eq_volume_coneInterval (d : ℕ)
    {ρ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))}
    (hρ : ρ ∈ secondOrderCone (EuclideanSpace ℝ (Fin d))) :
    MeasureTheory.volume.real
        (coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin d))) ρ) =
      lorentzVolume ρ := by
  have hnn : 0 ≤ ρ.fst ^ 2 - ‖ρ.snd‖ ^ 2 := by
    nlinarith [mem_secondOrderCone_iff.mp hρ, norm_nonneg ρ.snd]
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · rw [lorentzGeneral_boundary_volume_zero hρ h0.symm, lorentzVolume_apply, ← h0,
      Real.zero_rpow (by positivity), mul_zero]
  · have hint := lorentzGeneral_interior_integral hρ hpos (m := 1) le_rfl
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, Real.rpow_zero, pow_one,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one] at hint
    rw [hint, lorentzVolume_apply, lorentzUnitVolume_def, mul_comm]

/-- Integral-defined volume characteristic sequence $\gamma_m(\Lambda_d^1)$ of the
$(d + 1)$-dimensional Lorentz light cone $\Lambda_d^1$. -/
@[expose] noncomputable def volumeCharLorentzIntegral (d m : ℕ) : ℝ :=
  (lorentzUnitVolume d ^ m)⁻¹ *
    ∫ z in coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin d))) (lorentzUnitApex d),
      lorentzVolume z ^ (m - 1)

lemma volumeCharLorentzIntegral_def (d : ℕ) :
    volumeCharLorentzIntegral d = fun m : ℕ ↦
      (lorentzUnitVolume d ^ m)⁻¹ *
        ∫ z in coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin d))) (lorentzUnitApex d),
          lorentzVolume z ^ (m - 1) := rfl

@[simp, grind =] lemma volumeCharLorentzIntegral_apply (d m : ℕ) :
    volumeCharLorentzIntegral d m =
      (lorentzUnitVolume d ^ m)⁻¹ *
        ∫ z in coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin d))) (lorentzUnitApex d),
          lorentzVolume z ^ (m - 1) := rfl

/-- Normalization $\gamma_1(\Lambda_d^1) = 1$ for every `d : ℕ`. -/
theorem volumeCharLorentzIntegral_apply_one (d : ℕ) : volumeCharLorentzIntegral d 1 = 1 := by
  rw [volumeCharLorentzIntegral_apply]
  simp only [Nat.sub_self, pow_zero, pow_one, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  rw [← lorentzUnitVolume_def]
  exact inv_mul_cancel₀ (lorentzUnitVolume_pos d).ne'

/-- **General-dimension volume characteristic theorem for Lorentz cones $\Lambda_d^1$**:
for every `d : ℕ`, `secondOrderCone (EuclideanSpace ℝ (Fin d))` with Lebesgue measure and
`lorentzVolume` satisfies `HasVolumeCharacteristic` with sequence `volumeCharLorentzIntegral d`. -/
theorem hasVolumeCharacteristic_secondOrderCone (d : ℕ) :
    HasVolumeCharacteristic (secondOrderCone (EuclideanSpace ℝ (Fin d))) MeasureTheory.volume
      lorentzVolume (volumeCharLorentzIntegral d) := by
  refine ⟨⟨lorentzUnitApex d, lorentzUnitApex_mem_secondOrderCone d, ?_⟩,
    fun _ hρ ↦ (lorentzVolume_eq_volume_coneInterval d hρ).symm, ?_⟩
  · rw [lorentzVolume_apply, lorentzUnitApex_fst, lorentzUnitApex_snd, norm_zero]
    simp [lorentzUnitVolume_pos d]
  intro ξ hξ hvol m hm
  have hα : 0 < lorentzUnitVolume d := lorentzUnitVolume_pos d
  have hnn : 0 ≤ ξ.fst ^ 2 - ‖ξ.snd‖ ^ 2 := by
    nlinarith [mem_secondOrderCone_iff.mp hξ, norm_nonneg ξ.snd]
  have hpos : 0 < ξ.fst ^ 2 - ‖ξ.snd‖ ^ 2 := lt_of_le_of_ne hnn fun h0 ↦ by
    rw [lorentzVolume_apply, ← h0, Real.zero_rpow (by positivity), mul_zero] at hvol
    exact lt_irrefl 0 hvol
  have hpow : ∀ η z, z ∈ coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin d))) η →
      lorentzVolume z ^ (m - 1) =
        lorentzUnitVolume d ^ (m - 1) *
          (z.fst ^ 2 - ‖z.snd‖ ^ 2) ^ ((((d : ℝ) + 1) / 2) * ((m - 1 : ℕ) : ℝ)) := fun _ z hz ↦ by
    have hznn : 0 ≤ z.fst ^ 2 - ‖z.snd‖ ^ 2 := by
      nlinarith [mem_secondOrderCone_iff.mp hz.1, norm_nonneg z.snd]
    rw [lorentzVolume_apply, mul_pow]; congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hznn]
  rw [MeasureTheory.setIntegral_congr_fun (isClosed_coneInterval _ _).measurableSet (hpow ξ),
    MeasureTheory.integral_const_mul, lorentzGeneral_interior_integral hξ hpos hm,
    volumeCharLorentzIntegral_apply,
    MeasureTheory.setIntegral_congr_fun (isClosed_coneInterval _ _).measurableSet
      (hpow (lorentzUnitApex d)),
    MeasureTheory.integral_const_mul, lorentzVolume_apply, mul_pow, mul_inv]
  have hdet_ne : ((ξ.fst ^ 2 - ‖ξ.snd‖ ^ 2) ^ (((d : ℝ) + 1) / 2)) ^ m ≠ 0 :=
    (pow_pos (Real.rpow_pos_of_pos hpos _) m).ne'
  field_simp [hα.ne', hdet_ne]

/-- Consistency of `ProperCone.volumeCharLorentzIntegral 1` with
`PaperLib.Optimization.Conic.volumeCharLorentz 1` for all `m ≥ 1`. -/
theorem volumeCharLorentzIntegral_one_eq {m : ℕ} (hm : 1 ≤ m) :
    volumeCharLorentzIntegral 1 m = volumeCharLorentz 1 m := by
  have hval : lorentzVolume (lorentzUnitApex 1) = lorentzUnitVolume 1 := by
    rw [lorentzVolume_apply, lorentzUnitApex_fst, lorentzUnitApex_snd, norm_zero]; simp
  have h1 := hasVolumeCharacteristic_secondOrderCone_one.2.2 (lorentzUnitApex 1)
    (lorentzUnitApex_mem_secondOrderCone 1) (by rw [hval]; exact lorentzUnitVolume_pos 1) m hm
  rwa [hval, ← volumeCharLorentzIntegral_apply] at h1

/-- Consistency of `ProperCone.volumeCharLorentzIntegral 2` with
`PaperLib.Optimization.Conic.volumeCharLorentz 2` for all `m ≥ 1`. -/
theorem volumeCharLorentzIntegral_two_eq {m : ℕ} (hm : 1 ≤ m) :
    volumeCharLorentzIntegral 2 m = volumeCharLorentz 2 m := by
  have hval : lorentzVolume (lorentzUnitApex 2) = lorentzUnitVolume 2 := by
    rw [lorentzVolume_apply, lorentzUnitApex_fst, lorentzUnitApex_snd, norm_zero]; simp
  have h2 := hasVolumeCharacteristic_secondOrderCone_two.2.2 (lorentzUnitApex 2)
    (lorentzUnitApex_mem_secondOrderCone 2) (by rw [hval]; exact lorentzUnitVolume_pos 2) m hm
  rwa [hval, ← volumeCharLorentzIntegral_apply] at h2

end LorentzGeneral

/-! ### General-dimension positive semidefinite cones $\mathbb{S}_+^d$ -/

section PsdGeneral

private lemma prod_upperTriIdx_mul {d : ℕ} {f : Fin d → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∏ u : Matrix.UpperTriIdx d, (f u.1.1 * f u.1.2) = (∏ i : Fin d, f i) ^ (d + 1) := by
  let S_eq : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 = p.2
  let S_lt : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 < p.2
  let S_gt : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.2 < p.1
  let S_le : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  have hsub : (∏ u : Matrix.UpperTriIdx d, (f u.1.1 * f u.1.2)) = ∏ p ∈ S_le, (f p.1 * f p.2) :=
    (Finset.prod_subtype S_le (p := fun p : Fin d × Fin d ↦ p.1 ≤ p.2)
      (fun p ↦ by simp [S_le]) (fun p ↦ f p.1 * f p.2)).symm
  have hdisj_el : Disjoint S_eq S_lt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.ne h1
  have hle_eq : S_le = S_eq ∪ S_lt := by ext p; simp [S_le, S_eq, S_lt, le_iff_eq_or_lt]
  have hdisj_all : Disjoint (S_eq ∪ S_lt) S_gt := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp1 hp2
    exact hp1.elim (fun h ↦ hp2.ne h.symm) (fun h ↦ lt_asymm h hp2)
  have huniv : (Finset.univ : Finset (Fin d × Fin d)) = (S_eq ∪ S_lt) ∪ S_gt := by
    ext p; simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, true_iff]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have hprod_eq : ∏ p ∈ S_eq, (f p.1 * f p.2) = (∏ i : Fin d, f i) ^ 2 := by
    rw [show ∏ p ∈ S_eq, (f p.1 * f p.2) = ∏ i : Fin d, (f i * f i) from
      Finset.prod_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
          ((Finset.mem_filter.mp hp₁).2.symm.trans (h.trans (Finset.mem_filter.mp hp₂).2)))
        (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]), Finset.prod_mul_distrib, sq]
  have hprod_swap : ∏ p ∈ S_gt, (f p.1 * f p.2) = ∏ p ∈ S_lt, (f p.1 * f p.2) :=
    Finset.prod_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
      (fun p hp ↦ ⟨(p.2, p.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      (fun _ _ ↦ mul_comm _ _)
  have hprod_all : (∏ p : Fin d × Fin d, (f p.1 * f p.2)) = (∏ i : Fin d, f i) ^ (2 * d) := by
    rw [Fintype.prod_prod_type]
    calc (∏ i : Fin d, ∏ j : Fin d, (f i * f j))
        = ∏ i : Fin d, (f i ^ d * ∏ j : Fin d, f j) := Finset.prod_congr rfl fun i _ ↦ by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (∏ i : Fin d, f i ^ d) * (∏ j : Fin d, f j) ^ d := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (∏ i : Fin d, f i) ^ (2 * d) := by rw [Finset.prod_pow, two_mul, pow_add]
  have hsq : (∏ u : Matrix.UpperTriIdx d, (f u.1.1 * f u.1.2)) ^ 2 =
      ((∏ i : Fin d, f i) ^ (d + 1)) ^ 2 := by
    rw [hsub, hle_eq, Finset.prod_union hdisj_el]
    have hsplit : (∏ p ∈ S_eq, (f p.1 * f p.2)) * (∏ p ∈ S_lt, (f p.1 * f p.2)) *
        (∏ p ∈ S_gt, (f p.1 * f p.2)) = (∏ i : Fin d, f i) ^ (2 * d) := by
      rw [← Finset.prod_union hdisj_el, ← Finset.prod_union hdisj_all, ← huniv, hprod_all]
    calc ((∏ p ∈ S_eq, (f p.1 * f p.2)) * (∏ p ∈ S_lt, (f p.1 * f p.2))) ^ 2
        = (∏ p ∈ S_eq, (f p.1 * f p.2)) *
            ((∏ p ∈ S_eq, (f p.1 * f p.2)) * (∏ p ∈ S_lt, (f p.1 * f p.2)) *
              (∏ p ∈ S_gt, (f p.1 * f p.2))) := by rw [hprod_swap]; ring
      _ = (∏ i : Fin d, f i) ^ 2 * (∏ i : Fin d, f i) ^ (2 * d) := by rw [hsplit, hprod_eq]
      _ = ((∏ i : Fin d, f i) ^ (d + 1)) ^ 2 := by rw [← pow_add, ← pow_mul]; congr 1; ring
  exact (sq_eq_sq₀ (Finset.prod_nonneg fun u _ ↦ mul_nonneg (hf _) (hf _))
    (pow_nonneg (Finset.prod_nonneg fun i _ ↦ hf i) _)).mp hsq

private noncomputable def psdSvecMeasEquiv (d : ℕ) :
    Matrix.SymmFrobenius (Fin d) ≃ᵐ (Matrix.UpperTriIdx d → ℝ) :=
  (Matrix.SymmFrobenius.svecLinearIsometryEquiv d).toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (Matrix.UpperTriIdx d → ℝ)).symm

private lemma measurePreserving_psdSvecMeasEquiv (d : ℕ) :
    MeasureTheory.MeasurePreserving (psdSvecMeasEquiv d)
      MeasureTheory.volume MeasureTheory.volume :=
  (PiLp.volume_preserving_ofLp (Matrix.UpperTriIdx d)).comp
    (Matrix.SymmFrobenius.svecLinearIsometryEquiv d).measurePreserving

private lemma exists_psd_congruence_data {d : ℕ} {ξ : Matrix.SymmFrobenius (Fin d)}
    (hξ : ξ ∈ psdCone (Fin d)) (hdet : 0 < ξ.toMatrix.det) :
    ∃ R Rinv : Matrix (Fin d) (Fin d) ℝ,
      R.IsSymm ∧ Rinv.IsSymm ∧ R * Rinv = 1 ∧ Rinv * R = 1 ∧ R * R = ξ.toMatrix ∧
        (Matrix.symmKronecker Rinv Rinv).det = ((ξ.toMatrix.det) ^ (((d : ℝ) + 1) / 2))⁻¹ := by
  have hξ_herm : ξ.toMatrix.IsHermitian := ξ.isHermitian_toMatrix
  let U : Matrix (Fin d) (Fin d) ℝ := hξ_herm.eigenvectorUnitary
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hξ_herm.eigenvectorUnitary
  have hUt_mul : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hξ_herm.eigenvectorUnitary
  let ev : Fin d → ℝ := hξ_herm.eigenvalues
  have hev_nn : ∀ i, 0 ≤ ev i := (mem_psdCone_iff.mp hξ).eigenvalues_nonneg
  have hev_pos : ∀ i, 0 < ev i := fun i ↦ lt_of_le_of_ne (hev_nn i) fun h0 ↦ by
    have hdet_prod : ξ.toMatrix.det = ∏ j : Fin d, ev j := by
      simpa [ev] using hξ_herm.det_eq_prod_eigenvalues
    rw [hdet_prod, Finset.prod_eq_zero (Finset.mem_univ i) h0.symm] at hdet; exact lt_irrefl 0 hdet
  let μ : Fin d → ℝ := fun i ↦ Real.sqrt (ev i)
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ Real.sqrt_pos.mpr (hev_pos i)
  let R : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal μ * Uᵀ
  let Rinv : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Uᵀ
  have hR_symm : R.IsSymm := by simp [R, Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc]
  have hRinv_symm : Rinv.IsSymm := by
    simp [Rinv, Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc]
  have hR_mul_Rinv : R * Rinv = 1 := by
    calc R * Rinv
        = U * (Matrix.diagonal μ * Matrix.diagonal (fun i ↦ (μ i)⁻¹)) * Uᵀ := by
            simp only [R, Rinv, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uᵀ U, hUt_mul, Matrix.one_mul]
      _ = U * 1 * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [mul_inv_cancel₀ (hμ_pos i).ne']
            · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  have hRinv_mul_R : Rinv * R = 1 := by
    have h := congrArg Matrix.transpose hR_mul_Rinv
    rwa [Matrix.transpose_mul, hR_symm.eq, hRinv_symm.eq, Matrix.transpose_one] at h
  have hR_sq : R * R = ξ.toMatrix := by
    calc R * R
        = U * (Matrix.diagonal μ * Matrix.diagonal μ) * Uᵀ := by
            simp only [R, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uᵀ U, hUt_mul, Matrix.one_mul]
      _ = U * Matrix.diagonal ev * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [μ, Real.mul_self_sqrt (hev_nn i)]
            · simp [hij]
      _ = ξ.toMatrix := by
            simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
              Function.comp_def] using hξ_herm.spectral_theorem.symm
  let w : Fin d → Fin d → ℝ := fun i ↦ (hξ_herm.eigenvectorBasis i).ofLp
  have hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0 := fun i j ↦ by
    have hon := orthonormal_iff_ite.mp hξ_herm.eigenvectorBasis.orthonormal i j
    rw [PiLp.inner_apply] at hon; rw [← hon, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [w, RCLike.inner_apply, mul_comm]
  have hRinv_eig : ∀ i, Rinv *ᵥ w i = (μ i)⁻¹ • w i := fun i ↦ by
    have hUt_w : Uᵀ *ᵥ w i = Pi.single i 1 := by
      simpa [U, w, Matrix.star_eq_conjTranspose] using hξ_herm.star_eigenvectorUnitary_mulVec i
    have hU_e : U *ᵥ Pi.single i 1 = w i := by simp [U, w]
    calc Rinv *ᵥ w i
        = U *ᵥ (Matrix.diagonal (fun j ↦ (μ j)⁻¹) *ᵥ (Uᵀ *ᵥ w i)) := by
            rw [show Rinv = U * Matrix.diagonal (fun j ↦ (μ j)⁻¹) * Uᵀ from rfl,
              ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = U *ᵥ ((μ i)⁻¹ • Pi.single i 1) := by
            rw [hUt_w, Matrix.diagonal_mulVec_single, mul_one]
            congr 1; ext j; by_cases hj : j = i <;> simp [hj]
      _ = (μ i)⁻¹ • w i := by rw [Matrix.mulVec_smul, hU_e]
  have hR_det_prod : R.det = ∏ i : Fin d, μ i := by
    rw [show R = U * Matrix.diagonal μ * Uᵀ from rfl, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal]
    have hUdet : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
    calc U.det * (∏ i : Fin d, μ i) * Uᵀ.det
        = (U.det * Uᵀ.det) * ∏ i : Fin d, μ i := by ring
      _ = ∏ i : Fin d, μ i := by rw [hUdet, one_mul]
  have hR_det_pow : R.det ^ (d + 1) = (ξ.toMatrix.det) ^ (((d : ℝ) + 1) / 2) := by
    have hR_det_pos : 0 < R.det := by rw [hR_det_prod]; exact Finset.prod_pos fun i _ ↦ hμ_pos i
    have hR_det_sq : R.det ^ 2 = ξ.toMatrix.det := by rw [sq, ← Matrix.det_mul, hR_sq]
    rw [← hR_det_sq, ← Real.rpow_natCast R.det 2, ← Real.rpow_mul hR_det_pos.le,
      ← Real.rpow_natCast R.det (d + 1)]
    congr 1; push_cast; ring
  have hK_det : (Matrix.symmKronecker Rinv Rinv).det =
      ((ξ.toMatrix.det) ^ (((d : ℝ) + 1) / 2))⁻¹ := by
    let L := Matrix.toLin' (Matrix.symmKronecker Rinv Rinv)
    let b := (Matrix.svecOrthonormalBasis hw).toBasis.map
      (WithLp.linearEquiv 2 ℝ (Matrix.UpperTriIdx d → ℝ))
    have htoMat : LinearMap.toMatrix b b L =
        Matrix.diagonal fun u : Matrix.UpperTriIdx d ↦ (μ u.1.1)⁻¹ * (μ u.1.2)⁻¹ := by
      ext u v
      have hLv : L (b v) = ((μ v.1.1)⁻¹ * (μ v.1.2)⁻¹) • b v := by
        simpa [b, L] using Matrix.symmKronecker_mulVec_svecBasis hRinv_eig v
      rw [LinearMap.toMatrix_apply, hLv, map_smul, Finsupp.smul_apply, smul_eq_mul,
        b.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
      by_cases huv : v = u
      · subst huv; simp
      · simp [huv, Ne.symm huv]
    rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix b, htoMat, Matrix.det_diagonal,
      prod_upperTriIdx_mul (fun i ↦ (inv_pos.mpr (hμ_pos i)).le), Finset.prod_inv_distrib,
      inv_pow, ← hR_det_prod, hR_det_pow]
  exact ⟨R, Rinv, hR_symm, hRinv_symm, hR_mul_Rinv, hRinv_mul_R, hR_sq, hK_det⟩

private lemma psdGeneral_interior_integral {d : ℕ} {ξ : Matrix.SymmFrobenius (Fin d)}
    (hξ : ξ ∈ psdCone (Fin d)) (hdet : 0 < ξ.toMatrix.det) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ρ in coneInterval (psdCone (Fin d)) ξ,
        (ρ.toMatrix.det) ^ ((((d : ℝ) + 1) / 2) * ((m - 1 : ℕ) : ℝ)) =
      ((ξ.toMatrix.det) ^ (((d : ℝ) + 1) / 2)) ^ m *
        ∫ z in coneInterval (psdCone (Fin d)) (psdUnitApex (Fin d)),
          (z.toMatrix.det) ^ ((((d : ℝ) + 1) / 2) * ((m - 1 : ℕ) : ℝ)) := by
  obtain ⟨R, Rinv, hR_symm, hRinv_symm, hR_mul_Rinv, hRinv_mul_R, hR_sq, hK_det⟩ :=
    exists_psd_congruence_data hξ hdet
  let L : (Matrix.UpperTriIdx d → ℝ) →ₗ[ℝ] (Matrix.UpperTriIdx d → ℝ) :=
    Matrix.toLin' (Matrix.symmKronecker Rinv Rinv)
  have hL_det : LinearMap.det L = ((ξ.toMatrix.det) ^ (((d : ℝ) + 1) / 2))⁻¹ := by
    rw [LinearMap.det_toLin', hK_det]
  have hL_det_ne : LinearMap.det L ≠ 0 := by
    rw [hL_det]; exact inv_ne_zero (Real.rpow_pos_of_pos hdet _).ne'
  let Ψ : Matrix.SymmFrobenius (Fin d) → Matrix.SymmFrobenius (Fin d) :=
    fun X ↦ (psdSvecMeasEquiv d).symm (L (psdSvecMeasEquiv d X))
  have hΨ_toMatrix : ∀ X : Matrix.SymmFrobenius (Fin d),
      (Ψ X).toMatrix = Rinv * X.toMatrix * Rinv := fun X ↦ by
    rw [show (Ψ X).toMatrix = Matrix.svecInv (Matrix.symmKronecker Rinv Rinv *ᵥ X.toMatrix.svec)
      from rfl, Matrix.symmKronecker_self_mulVec_svec Rinv X.isSymm_toMatrix, hRinv_symm.eq]
    have hsymm : (Rinv * X.toMatrix * Rinv).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul (Rinv * X.toMatrix) Rinv,
        Matrix.transpose_mul Rinv X.toMatrix, hRinv_symm.eq, X.transpose_toMatrix, Matrix.mul_assoc]
    exact Matrix.svecInv_svec hsymm
  have hΨ_meas : Measurable Ψ :=
    (psdSvecMeasEquiv d).symm.measurable.comp
      (L.continuous_of_finiteDimensional.measurable.comp (psdSvecMeasEquiv d).measurable)
  have hΨ_map : MeasureTheory.Measure.map Ψ MeasureTheory.volume =
      ENNReal.ofReal ((ξ.toMatrix.det) ^ (((d : ℝ) + 1) / 2)) • MeasureTheory.volume := by
    rw [map_volume_conj_pi _ (measurePreserving_psdSvecMeasEquiv d) L hL_det_ne,
      hL_det, inv_inv, abs_of_pos (Real.rpow_pos_of_pos hdet _)]
  have hΨ_mem : ∀ X : Matrix.SymmFrobenius (Fin d),
      Ψ X ∈ psdCone (Fin d) ↔ X ∈ psdCone (Fin d) := fun X ↦ by
    rw [mem_psdCone_iff, mem_psdCone_iff, hΨ_toMatrix]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hconj := h.conjTranspose_mul_mul_same R
      have heq : Rᴴ * (Rinv * X.toMatrix * Rinv) * R = X.toMatrix := by
        rw [show Rᴴ = R from by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR_symm.eq]
        calc R * (Rinv * X.toMatrix * Rinv) * R
            = (R * Rinv) * X.toMatrix * (Rinv * R) := by simp only [Matrix.mul_assoc]
          _ = X.toMatrix := by rw [hR_mul_Rinv, hRinv_mul_R, Matrix.one_mul, Matrix.mul_one]
      rwa [heq] at hconj
    · have hconj := h.conjTranspose_mul_mul_same Rinv
      rwa [show Rinvᴴ = Rinv from by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hRinv_symm.eq] at hconj
  have hΨ_sub : ∀ X Y : Matrix.SymmFrobenius (Fin d), Ψ (X - Y) = Ψ X - Ψ Y := fun X Y ↦ by
    apply Matrix.SymmFrobenius.toMatrix_injective
    rw [map_sub, hΨ_toMatrix, hΨ_toMatrix, hΨ_toMatrix, map_sub, Matrix.mul_sub, Matrix.sub_mul]
  have hΨ_ξ : Ψ ξ = psdUnitApex (Fin d) := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    rw [hΨ_toMatrix, psdUnitApex_toMatrix, ← hR_sq, ← Matrix.mul_assoc Rinv R R, hRinv_mul_R,
      Matrix.one_mul, hR_mul_Rinv]
  have hpre : Ψ ⁻¹' (coneInterval (psdCone (Fin d)) (psdUnitApex (Fin d))) =
      coneInterval (psdCone (Fin d)) ξ := by
    ext X; simp only [Set.mem_preimage, mem_coneInterval_iff, coneLe_iff, hΨ_mem, ← hΨ_ξ, ← hΨ_sub]
  set q : ℝ := (((d : ℝ) + 1) / 2) * ((m - 1 : ℕ) : ℝ)
  rw [setIntegral_rpow_change_of_vars (g := fun Y : Matrix.SymmFrobenius (Fin d) ↦ Y.toMatrix.det)
    hdet.le (Real.rpow_nonneg hdet.le _) (by positivity)
    (isClosed_coneInterval _ _).measurableSet (isClosed_coneInterval _ _).measurableSet
    hΨ_meas (Continuous.matrix_det Matrix.SymmFrobenius.continuous_toMatrix) hpre hΨ_map
    fun X hX ↦ ⟨?_, (mem_psdCone_iff.mp ((hΨ_mem X).mpr hX.1)).det_nonneg⟩]
  · congr 1
    rw [← Real.rpow_add hdet, ← Real.rpow_natCast _ m, ← Real.rpow_mul hdet.le]
    congr 1; rw [show q = (((d : ℝ) + 1) / 2) * ((m - 1 : ℕ) : ℝ) from rfl, Nat.cast_sub hm]
    push_cast; ring
  · have hRinv_det : Rinv.det * R.det = 1 := by rw [← Matrix.det_mul, hRinv_mul_R, Matrix.det_one]
    have hR_det_sq : R.det ^ 2 = ξ.toMatrix.det := by rw [sq, ← Matrix.det_mul, hR_sq]
    rw [hΨ_toMatrix, Matrix.det_mul, Matrix.det_mul, ← hR_det_sq]
    calc X.toMatrix.det
        = (Rinv.det * R.det) * (Rinv.det * R.det) * X.toMatrix.det := by
            rw [hRinv_det, one_mul, one_mul]
      _ = R.det ^ 2 * (Rinv.det * X.toMatrix.det * Rinv.det) := by ring

private lemma psdGeneral_boundary_volume_zero {d : ℕ} {ρ : Matrix.SymmFrobenius (Fin d)}
    (hdet0 : ρ.toMatrix.det = 0) :
    MeasureTheory.volume.real (coneInterval (psdCone (Fin d)) ρ) = 0 := by
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let vLp : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hvLp_ne : vLp ≠ 0 := fun h0 ↦ hv_ne (congrArg WithLp.ofLp h0)
  let u : Matrix.SymmFrobenius (Fin d) := Matrix.SymmFrobenius.outerSelf vLp
  have hu_ne : u ≠ 0 := mt Matrix.SymmFrobenius.outerSelf_eq_zero_iff.mp hvLp_ne
  let W : Submodule ℝ (Matrix.SymmFrobenius (Fin d)) := (Submodule.span ℝ ({u} : Set _))ᗮ
  have hsub : coneInterval (psdCone (Fin d)) ρ ⊆ (W : Set (Matrix.SymmFrobenius (Fin d))) := by
    intro X ⟨hX, hle⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    have h1 : 0 ≤ inner ℝ u X := by
      rw [Matrix.SymmFrobenius.inner_outerSelf_eq_inner_toLp]
      exact Matrix.SymmFrobenius.posSemidef_toMatrix_iff.mp (mem_psdCone_iff.mp hX) vLp
    have h2 : 0 ≤ inner ℝ u (ρ - X) := by
      rw [Matrix.SymmFrobenius.inner_outerSelf_eq_inner_toLp]
      exact Matrix.SymmFrobenius.posSemidef_toMatrix_iff.mp (mem_psdCone_iff.mp hle) vLp
    have h3 : inner ℝ u ρ = 0 := by
      rw [Matrix.SymmFrobenius.inner_outerSelf_left]
      change v ⬝ᵥ (ρ.toMatrix *ᵥ v) = 0
      rw [hv_ker, dotProduct_zero]
    rw [inner_sub_right, h3] at h2; rw [real_inner_comm]; linarith
  have hW_ne_top : W ≠ ⊤ := fun htop ↦
    hu_ne (inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_left.mp
      (show u ∈ W by rw [htop]; trivial)))
  rw [MeasureTheory.measureReal_def,
    MeasureTheory.measure_mono_null hsub
      (MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume W hW_ne_top),
    ENNReal.toReal_zero]

/-- **Exact Frobenius Haar-Lebesgue order-interval volume for general PSD cones $\mathbb{S}_+^d$**:
for every `d : ℕ` and `ρ ∈ psdCone (Fin d)`,
`volume.real (coneInterval (psdCone (Fin d)) ρ) = psdVolume ρ`. -/
theorem psdVolume_eq_volume_coneInterval (d : ℕ) {ρ : Matrix.SymmFrobenius (Fin d)}
    (hρ : ρ ∈ psdCone (Fin d)) :
    MeasureTheory.volume.real (coneInterval (psdCone (Fin d)) ρ) = psdVolume ρ := by
  have hnn : 0 ≤ ρ.toMatrix.det := (mem_psdCone_iff.mp hρ).det_nonneg
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · rw [psdGeneral_boundary_volume_zero h0.symm, psdVolume_apply, ← h0,
      Real.zero_rpow (by positivity), mul_zero]
  · have hint := psdGeneral_interior_integral hρ hpos (m := 1) le_rfl
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, Real.rpow_zero, pow_one,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one] at hint
    rw [hint, psdVolume_apply, (psdUnitVolume_eq_volume_coneInterval (Fin d)).symm,
      Fintype.card_fin, mul_comm]

/-- Integral-defined volume characteristic sequence $\gamma_m(\mathbb{S}_+^d)$ of the $d \times d$
positive semidefinite cone $\mathbb{S}_+^d$. -/
@[expose] noncomputable def volumeCharPsdIntegral (d m : ℕ) : ℝ :=
  (psdUnitVolume (Fin d) ^ m)⁻¹ *
    ∫ z in coneInterval (psdCone (Fin d)) (psdUnitApex (Fin d)),
      psdVolume z ^ (m - 1)

lemma volumeCharPsdIntegral_def (d : ℕ) :
    volumeCharPsdIntegral d = fun m : ℕ ↦
      (psdUnitVolume (Fin d) ^ m)⁻¹ *
        ∫ z in coneInterval (psdCone (Fin d)) (psdUnitApex (Fin d)),
          psdVolume z ^ (m - 1) := rfl

@[simp, grind =] lemma volumeCharPsdIntegral_apply (d m : ℕ) :
    volumeCharPsdIntegral d m =
      (psdUnitVolume (Fin d) ^ m)⁻¹ *
        ∫ z in coneInterval (psdCone (Fin d)) (psdUnitApex (Fin d)),
          psdVolume z ^ (m - 1) := rfl

/-- Normalization $\gamma_1(\mathbb{S}_+^d) = 1$ for every `d : ℕ`. -/
theorem volumeCharPsdIntegral_apply_one (d : ℕ) : volumeCharPsdIntegral d 1 = 1 := by
  rw [volumeCharPsdIntegral_apply]
  simp only [Nat.sub_self, pow_zero, pow_one, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  rw [← psdUnitVolume_eq_volume_coneInterval (Fin d)]
  exact inv_mul_cancel₀ (psdUnitVolume_pos (Fin d)).ne'

/-- **General-dimension volume characteristic theorem for positive semidefinite cones
$\mathbb{S}_+^d$**: for every `d : ℕ`, `psdCone (Fin d)` with Frobenius Haar-Lebesgue measure and
`psdVolume` satisfies `HasVolumeCharacteristic` with sequence `volumeCharPsdIntegral d`. -/
theorem hasVolumeCharacteristic_psdCone (d : ℕ) :
    HasVolumeCharacteristic (psdCone (Fin d)) MeasureTheory.volume
      psdVolume (volumeCharPsdIntegral d) := by
  refine ⟨⟨psdUnitApex (Fin d), psdUnitApex_mem_psdCone (Fin d), ?_⟩,
    fun _ hρ ↦ (psdVolume_eq_volume_coneInterval d hρ).symm, ?_⟩
  · rw [psdVolume_apply, psdUnitApex_toMatrix, Matrix.det_one]
    simp [psdUnitVolume_pos (Fin d)]
  intro ξ hξ hvol m hm
  have hβ : 0 < psdUnitVolume (Fin d) := psdUnitVolume_pos (Fin d)
  have hnn : 0 ≤ ξ.toMatrix.det := (mem_psdCone_iff.mp hξ).det_nonneg
  have hpos : 0 < ξ.toMatrix.det := lt_of_le_of_ne hnn fun h0 ↦ by
    rw [psdVolume_apply, ← h0, Real.zero_rpow (by positivity), mul_zero] at hvol
    exact lt_irrefl 0 hvol
  have hpow : ∀ η z, z ∈ coneInterval (psdCone (Fin d)) η →
      psdVolume z ^ (m - 1) =
        psdUnitVolume (Fin d) ^ (m - 1) *
          (z.toMatrix.det) ^ ((((d : ℝ) + 1) / 2) * ((m - 1 : ℕ) : ℝ)) := fun _ z hz ↦ by
    have hznn : 0 ≤ z.toMatrix.det := (mem_psdCone_iff.mp hz.1).det_nonneg
    rw [psdVolume_apply, Fintype.card_fin, mul_pow]; congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hznn]
  rw [MeasureTheory.setIntegral_congr_fun (isClosed_coneInterval _ _).measurableSet (hpow ξ),
    MeasureTheory.integral_const_mul, psdGeneral_interior_integral hξ hpos hm,
    volumeCharPsdIntegral_apply,
    MeasureTheory.setIntegral_congr_fun (isClosed_coneInterval _ _).measurableSet
      (hpow (psdUnitApex (Fin d))),
    MeasureTheory.integral_const_mul, psdVolume_apply, Fintype.card_fin, mul_pow, mul_inv]
  have hdet_ne : ((ξ.toMatrix.det) ^ (((d : ℝ) + 1) / 2)) ^ m ≠ 0 :=
    (pow_pos (Real.rpow_pos_of_pos hpos _) m).ne'
  field_simp [hβ.ne', hdet_ne]

/-- Consistency of `ProperCone.volumeCharPsdIntegral 2` with
`PaperLib.Optimization.Conic.volumeCharPsd 2` for all `m ≥ 1`. -/
theorem volumeCharPsdIntegral_two_eq {m : ℕ} (hm : 1 ≤ m) :
    volumeCharPsdIntegral 2 m = volumeCharPsd 2 m := by
  have hval : psdVolume (psdUnitApex (Fin 2)) = psdUnitVolume (Fin 2) := by
    rw [psdVolume_apply, psdUnitApex_toMatrix, Matrix.det_one]; simp
  have h2 := hasVolumeCharacteristic_psdCone_two.2.2 (psdUnitApex (Fin 2))
    (psdUnitApex_mem_psdCone (Fin 2)) (by rw [hval]; exact psdUnitVolume_pos (Fin 2)) m hm
  rwa [hval, ← volumeCharPsdIntegral_apply] at h2

end PsdGeneral

/-! ### Non-vacuity and non-tautology witnesses on `Fin 3` -/

section GeneralSymmetricConeWitnesses

/-- Positive and negative witnesses for `HasVolumeCharacteristic` on $\Lambda_3^1$. -/
theorem hasVolumeCharacteristic_secondOrderCone_three_witnesses :
    HasVolumeCharacteristic (secondOrderCone (EuclideanSpace ℝ (Fin 3))) MeasureTheory.volume
        lorentzVolume (volumeCharLorentzIntegral 3) ∧
      ¬ HasVolumeCharacteristic (secondOrderCone (EuclideanSpace ℝ (Fin 3))) MeasureTheory.volume
        lorentzVolume (fun _ ↦ 0) := by
  refine ⟨hasVolumeCharacteristic_secondOrderCone 3, fun h ↦ ?_⟩
  have hvol : 0 < lorentzVolume (lorentzUnitApex 3) := by
    rw [lorentzVolume_apply, lorentzUnitApex_fst, lorentzUnitApex_snd, norm_zero]
    simpa using lorentzUnitVolume_pos 3
  have h0 := h.2.2 (lorentzUnitApex 3) (lorentzUnitApex_mem_secondOrderCone 3) hvol 1 le_rfl
  rw [(hasVolumeCharacteristic_secondOrderCone 3).2.2 (lorentzUnitApex 3)
    (lorentzUnitApex_mem_secondOrderCone 3) hvol 1 le_rfl,
    volumeCharLorentzIntegral_apply_one] at h0
  exact one_ne_zero h0

/-- Positive and negative witnesses for `HasVolumeCharacteristic` on $\mathbb{S}_+^3$. -/
theorem hasVolumeCharacteristic_psdCone_three_witnesses :
    HasVolumeCharacteristic (psdCone (Fin 3)) MeasureTheory.volume
        psdVolume (volumeCharPsdIntegral 3) ∧
      ¬ HasVolumeCharacteristic (psdCone (Fin 3)) MeasureTheory.volume
        psdVolume (fun _ ↦ 0) := by
  refine ⟨hasVolumeCharacteristic_psdCone 3, fun h ↦ ?_⟩
  have hvol : 0 < psdVolume (psdUnitApex (Fin 3)) := by
    rw [psdVolume_apply, psdUnitApex_toMatrix, Matrix.det_one]
    simpa using psdUnitVolume_pos (Fin 3)
  have h0 := h.2.2 (psdUnitApex (Fin 3)) (psdUnitApex_mem_psdCone (Fin 3)) hvol 1 le_rfl
  rw [(hasVolumeCharacteristic_psdCone 3).2.2 (psdUnitApex (Fin 3))
    (psdUnitApex_mem_psdCone (Fin 3)) hvol 1 le_rfl,
    volumeCharPsdIntegral_apply_one] at h0
  exact one_ne_zero h0

end GeneralSymmetricConeWitnesses

end ProperCone
