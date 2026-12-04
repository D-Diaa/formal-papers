module

public import PaperLib.Analysis.PDE.MongeAmpere.DomainBarriers
public import PaperLib.Analysis.PDE.MongeAmpere.GreenSpline
public import PaperLib.Analysis.PDE.MongeAmpere.HarnackEnergy
public import PaperLib.Analysis.PDE.MongeAmpere.SectionNormalize
public import PaperLib.Analysis.PDE.MongeAmpere.SectionStrictConvex

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Green's Function Step Lemma, Section Geometry, and Telescoping Recurrence

Under standard Lean axioms, building blocks for the interior `L^q` (`q > n / 2`, `n ≥ 2`) Green's
function maximum
principle on normalized Monge–Ampère sections (`LinearizedGreen.lean`):

* **Section 1**: Supporting hyperplane inequality, affine section pushforward measure and change of
  variables, section volume upper bound, exact closure/frontier characterization of sections, and
  local quadratic upper bound on `u`.
* **Section 2**: One-step ABP–Chebyshev oscillation step (`green_step_lemma`).
* **Section 3**: Pure-algebra telescoping recurrence (`dyadic_recurrence_bound`) and finite
  geometric sum bounds for `n = 2` and `n ≥ 3`.
* **Section 4**: Boundary maximum attainment (`green_max_attained_on_frontier`) and finite
  dyadic `lintegral` outer bound (`lintegral_outer_bound_real`).
-/

public section

noncomputable section

open PaperLib.PDE (det_mongeAmpereHessian mongeAmpereDet mongeAmpereHessian
  mongeAmpereHessian_posSemidef_of_convexOn)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix _root_.MeasureTheory Metric Module Set
open TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 1: Supporting planes, affine change of variables, and section geometry -/

section SectionGeometry

theorem supporting_gradient_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_conv : ConvexOn ℝ Ω u) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) :
    ∀ x ∈ Ω, u y + ⟪∇ u y, x - y⟫_ℝ ≤ u x := fun x hx ↦ by
  have hdiff : DifferentiableAt ℝ u y :=
    (hu_cd.contDiffAt (hΩ.mem_nhds hy)).differentiableAt two_ne_zero
  have hderiv : HasDerivAt (fun r : ℝ ↦ u (y + r • (x - y))) ⟪∇ u y, x - y⟫_ℝ 0 := by
    have hline : HasDerivAt (fun r : ℝ ↦ y + r • (x - y)) (x - y) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (x - y)).const_add y
    have hfd0 : HasFDerivAt u (InnerProductSpace.toDual ℝ _ (∇ u y))
        (y + (0 : ℝ) • (x - y)) := by
      simpa using hdiff.hasGradientAt.hasFDerivAt
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hfd0.comp_hasDerivAt 0 hline
  have hlim : Tendsto (fun r : ℝ ↦ (u (y + r • (x - y)) - u y) / r) (𝓝[>] 0)
      (𝓝 ⟪∇ u y, x - y⟫_ℝ) := by
    simpa [slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
  have hle : ⟪∇ u y, x - y⟫_ℝ ≤ u x - u y := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hcomb : y + r • (x - y) = (1 - r) • y + r • x := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hcv := hu_conv.2 hy hx (show (0 : ℝ) ≤ 1 - r by linarith [hr.2]) hr.1.le (by ring)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcv
    rw [div_le_iff₀ hr.1]
    linarith
  linarith

theorem sectionMap_homeomorph {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 < h)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
        mongeAmpereSectionMap y h A := by
  have hs_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    A.symm.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.sqrt h) hs_pos.ne'))
  refine ⟨L.toHomeomorph.trans (Homeomorph.addLeft y), funext fun z ↦ ?_⟩
  exact (mongeAmpereSectionMap_apply y h A z).symm

theorem measure_map_sectionMap {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 < h)
    {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hdetA : A.toLinearMap.det = 1) :
    Measure.map (mongeAmpereSectionMap y h A) volume =
      ENNReal.ofReal (((Real.sqrt h) ^ n)⁻¹) • volume := by
  set T := mongeAmpereSectionMap y h A
  have hs_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    A.symm.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.sqrt h) hs_pos.ne'))
  have hL_apply : ∀ z, L z = Real.sqrt h • A.symm z := fun _ ↦ rfl
  have hT_eq : ∀ z, T z = y + L z := fun z ↦ by
    rw [hL_apply]; exact mongeAmpereSectionMap_apply y h A z
  have hdetA_symm : A.symm.toLinearMap.det = 1 := by
    have hmul : A.toLinearMap.det * A.symm.toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp, show A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id by
        ext v; simp, LinearMap.det_id]
    rwa [hdetA, one_mul] at hmul
  have hdetL : L.toLinearMap.det = (Real.sqrt h) ^ n := by
    rw [show L.toLinearMap = Real.sqrt h • A.symm.toLinearMap from
        LinearMap.ext fun v ↦ hL_apply v,
      LinearMap.det_smul, finrank_euclideanSpace, Fintype.card_fin, hdetA_symm, mul_one]
  have hcomp : T = (fun w ↦ y + w) ∘ (L.toLinearMap : _ → _) := funext hT_eq
  rw [hcomp, ← Measure.map_map (measurable_const_add y)
      L.toLinearMap.continuous_of_finiteDimensional.measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdetL]; positivity),
    hdetL, abs_of_pos (by positivity), Measure.map_smul,
    Measure.IsAddLeftInvariant.map_add_left_eq_self]
  exact (measurable_const_add y).aemeasurable

theorem measure_preimage_sectionMap {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {h : ℝ}
    (hh : 0 < h) {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hdetA : A.toLinearMap.det = 1) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U) :
    volume (mongeAmpereSectionMap y h A ⁻¹' U) =
      ENNReal.ofReal (((Real.sqrt h) ^ n)⁻¹) * volume U := by
  obtain ⟨e, he⟩ := sectionMap_homeomorph y hh A
  have hT_meas : Measurable (mongeAmpereSectionMap y h A) := he ▸ e.continuous.measurable
  have hmap := measure_map_sectionMap y hh hdetA
  have h1 := congrArg (fun μ ↦ μ U) hmap
  simpa [Measure.map_apply hT_meas hU, smul_eq_mul] using h1

theorem setIntegral_comp_sectionMap {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {h : ℝ}
    (hh : 0 < h) {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hdetA : A.toLinearMap.det = 1) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : AEStronglyMeasurable g (volume.restrict U)) :
    ∫ z in mongeAmpereSectionMap y h A ⁻¹' U, g (mongeAmpereSectionMap y h A z) =
      ((Real.sqrt h) ^ n)⁻¹ * ∫ x in U, g x := by
  set T := mongeAmpereSectionMap y h A
  obtain ⟨e, he⟩ := sectionMap_homeomorph y hh A
  have hT_meas : Measurable T := by
    change Measurable (mongeAmpereSectionMap y h A)
    rw [← he]; exact e.continuous.measurable
  have hmap_res : Measure.map T (volume.restrict (T ⁻¹' U)) =
      ENNReal.ofReal (((Real.sqrt h) ^ n)⁻¹) • volume.restrict U := by
    ext s hs
    rw [Measure.map_apply hT_meas hs, Measure.restrict_apply (hT_meas hs),
      smul_apply, Measure.restrict_apply hs, ← Set.preimage_inter,
      measure_preimage_sectionMap y hh hdetA (hs.inter hU), smul_eq_mul]
  have hg' : AEStronglyMeasurable g (Measure.map T (volume.restrict (T ⁻¹' U))) := by
    rw [hmap_res]
    exact hg.smul_measure _
  have hint := MeasureTheory.integral_map hT_meas.aemeasurable hg'
  rw [hmap_res, integral_smul_measure] at hint
  rw [← hint, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem volume_real_convexSection_le {n : ℕ} {r₂' : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSo : IsOpen S)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_c : ContinuousOn u S)
    {y : EuclideanSpace ℝ (Fin n)} {h : ℝ} (hh : 0 < h)
    {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hdetA : A.toLinearMap.det = 1)
    (hsub : mongeAmpereSectionMap y h A ⁻¹'
      TauCeti.convexSection S u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h ⊆
      ball (0 : EuclideanSpace ℝ (Fin n)) r₂') :
    volume.real (TauCeti.convexSection S u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h) ≤
      (Real.sqrt h) ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₂') := by
  set Sec := TauCeti.convexSection S u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h
  have hSec_open : IsOpen Sec :=
    TauCeti.isOpen_convexSection hSo hu_c (innerₗ _ (∇ u y)).continuous_of_finiteDimensional
  have hmeas : ENNReal.ofReal (((Real.sqrt h) ^ n)⁻¹) * volume Sec ≤
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₂') := by
    rw [← measure_preimage_sectionMap y hh hdetA hSec_open.measurableSet]
    exact measure_mono hsub
  have hreal := ENNReal.toReal_mono measure_ball_lt_top.ne hmeas
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hsh_pos : 0 < (Real.sqrt h) ^ n := pow_pos (Real.sqrt_pos.mpr hh) n
  have := mul_le_mul_of_nonneg_left hreal hsh_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hsh_pos.ne', one_mul] at this
  exact this

theorem closure_and_frontier_convexSection {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSo : IsOpen S) (hSc : Convex ℝ S)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u S) (hu_conv : ConvexOn ℝ S u)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ S) {h : ℝ} (hh : 0 < h)
    (hcl : closure (TauCeti.convexSection S u x₀ (innerₗ _ (∇ u x₀)) h) ⊆ S) :
    let Sec := TauCeti.convexSection S u x₀ (innerₗ _ (∇ u x₀)) h
    (∀ z, z ∈ closure Sec ↔ z ∈ S ∧ u z - u x₀ - ⟪∇ u x₀, z - x₀⟫_ℝ ≤ h) ∧
    (∀ z, z ∈ frontier Sec ↔ z ∈ S ∧ u z - u x₀ - ⟪∇ u x₀, z - x₀⟫_ℝ = h) := by
  intro Sec
  set ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)
  let d : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ u z - u x₀ - ⟪∇ u x₀, z - x₀⟫_ℝ
  have hd_cont : ContinuousOn d S :=
    (hu_cd.continuousOn.sub continuousOn_const).sub
      ((continuous_const.inner (continuous_id.sub continuous_const)).continuousOn)
  have hSec_open : IsOpen Sec :=
    TauCeti.isOpen_convexSection hSo hu_cd.continuousOn ℓ.continuous_of_finiteDimensional
  have hmem_iff : ∀ z, z ∈ Sec ↔ z ∈ S ∧ d z < h := fun z ↦ by
    simp only [Sec, TauCeti.mem_convexSection_iff, innerₗ_apply_apply, d]
    constructor <;> intro ⟨hz, hlt⟩ <;> exact ⟨hz, by linarith⟩
  have hcl_iff : ∀ z, z ∈ closure Sec ↔ z ∈ S ∧ d z ≤ h := fun z ↦ by
    constructor
    · intro hz
      have hzS : z ∈ S := hcl hz
      refine ⟨hzS, ?_⟩
      by_contra hgt
      push Not at hgt
      have hU_open : IsOpen {w ∈ S | h < d w} :=
        hd_cont.isOpen_inter_preimage hSo isOpen_Ioi
      have hzU : z ∈ {w ∈ S | h < d w} := ⟨hzS, hgt⟩
      obtain ⟨w, hwU, hwSec⟩ := mem_closure_iff.mp hz {w ∈ S | h < d w} hU_open hzU
      have := (hmem_iff w).mp hwSec
      linarith [hwU.2, this.2]
    · rintro ⟨hzS, hdz⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      by_cases hdist : z = x₀
      · refine ⟨x₀, (hmem_iff x₀).mpr ⟨hx₀, by simp [d, hh]⟩, by simp [hdist, hε]⟩
      · have hnorm_pos : 0 < ‖z - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hdist)
        set τ : ℝ := max (1 / 2) (1 - ε / (2 * ‖z - x₀‖))
        have hτ_lt1 : τ < 1 := max_lt (by norm_num) (by
          have : 0 < ε / (2 * ‖z - x₀‖) := by positivity
          linarith)
        have hτ_pos : 0 < τ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        let w : EuclideanSpace ℝ (Fin n) := (1 - τ) • x₀ + τ • z
        have hwS : w ∈ S := hSc hx₀ hzS (by linarith) hτ_pos.le (by ring)
        have hdw : d w < h := by
          have hconv_u :=
            hu_conv.2 hx₀ hzS (show (0 : ℝ) ≤ 1 - τ by linarith) hτ_pos.le (by ring)
          have hsub : w - x₀ = τ • (z - x₀) := by
            simp only [w, sub_smul, one_smul, smul_sub]; abel
          have hlin : ⟪∇ u x₀, w - x₀⟫_ℝ = τ * ⟪∇ u x₀, z - x₀⟫_ℝ := by
            rw [hsub, real_inner_smul_right]
          have hcalc : d w ≤ τ * d z := by
            simp only [d, hlin, smul_eq_mul] at hconv_u ⊢
            linarith
          calc d w ≤ τ * d z := hcalc
            _ ≤ τ * h := mul_le_mul_of_nonneg_left hdz hτ_pos.le
            _ < 1 * h := mul_lt_mul_of_pos_right hτ_lt1 hh
            _ = h := one_mul h
        refine ⟨w, (hmem_iff w).mpr ⟨hwS, hdw⟩, ?_⟩
        rw [dist_eq_norm, show z - w = (1 - τ) • (z - x₀) by
            simp only [w, sub_smul, one_smul, smul_sub]; abel,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 - τ)]
        have h1mτ : 1 - τ ≤ ε / (2 * ‖z - x₀‖) := by
          have : 1 - ε / (2 * ‖z - x₀‖) ≤ τ := le_max_right _ _
          linarith
        calc (1 - τ) * ‖z - x₀‖ ≤ (ε / (2 * ‖z - x₀‖)) * ‖z - x₀‖ :=
              mul_le_mul_of_nonneg_right h1mτ hnorm_pos.le
          _ = ε / 2 := by field_simp [hnorm_pos.ne']
          _ < ε := half_lt_self hε
  refine ⟨hcl_iff, fun z ↦ ?_⟩
  rw [hSec_open.frontier_eq]
  constructor
  · intro hz
    have h1 := (hcl_iff z).mp hz.1
    refine ⟨h1.1, le_antisymm h1.2 ?_⟩
    by_contra hlt
    exact hz.2 ((hmem_iff z).mpr ⟨h1.1, not_le.mp hlt⟩)
  · rintro ⟨hzS, heq⟩
    refine ⟨(hcl_iff z).mpr ⟨hzS, heq.le⟩, fun h ↦ ?_⟩
    have := ((hmem_iff z).mp h).2
    linarith

theorem quadratic_upper_bound_on_ball {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSo : IsOpen S)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u S)
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hball : closedBall x₀ ρ₀ ⊆ S) :
    ∃ L₂ : ℝ, 0 ≤ L₂ ∧ ∀ z ∈ closedBall x₀ ρ₀,
      u z - u x₀ - ⟪∇ u x₀, z - x₀⟫_ℝ ≤ L₂ * ‖z - x₀‖ ^ 2 := by
  have hf1_cd : ContDiffOn ℝ 1 (fderiv ℝ u) S :=
    hu_cd.fderiv_of_isOpen hSo (by norm_num)
  have hf2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ u)) (closedBall x₀ ρ₀) :=
    (hf1_cd.continuousOn_fderiv_of_isOpen hSo (by norm_num)).mono hball
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall x₀ ρ₀).exists_bound_of_continuousOn hf2_cont
  refine ⟨max M₂ 0, le_max_right _ _, fun z hz ↦ ?_⟩
  set L₂ : ℝ := max M₂ 0
  have hL₂_nn : 0 ≤ L₂ := le_max_right _ _
  set r : ℝ := ‖z - x₀‖
  have hr_le : r ≤ ρ₀ := by simpa [r, mem_closedBall, dist_eq_norm] using hz
  have hsub_r : closedBall x₀ r ⊆ closedBall x₀ ρ₀ := closedBall_subset_closedBall hr_le
  have hgrad_lip : ∀ w ∈ closedBall x₀ r, ‖fderiv ℝ u w - fderiv ℝ u x₀‖ ≤ L₂ * r := by
    intro w hw
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ u) (C := L₂)
      (fun p hp ↦ (hf1_cd.contDiffAt (hSo.mem_nhds (hball (hsub_r hp)))).differentiableAt
        one_ne_zero)
      (fun p hp ↦ (hM₂ p (hsub_r hp)).trans (le_max_left _ _))
      (convex_closedBall x₀ r)
      (mem_closedBall_self (norm_nonneg _)) hw
    calc ‖fderiv ℝ u w - fderiv ℝ u x₀‖ ≤ L₂ * ‖w - x₀‖ := hlip
      _ ≤ L₂ * r := mul_le_mul_of_nonneg_left
          (by simpa [mem_closedBall, dist_eq_norm] using hw) hL₂_nn
  let ℓ₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fderiv ℝ u x₀
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ u w - u x₀ - ℓ₀ (w - x₀)
  have hg_hasFDeriv : ∀ w ∈ S, HasFDerivAt g (fderiv ℝ u w - ℓ₀) w := fun w hw ↦ by
    have hdu : HasFDerivAt u (fderiv ℝ u w) w :=
      ((hu_cd.contDiffAt (hSo.mem_nhds hw)).differentiableAt two_ne_zero).hasFDerivAt
    have hl : HasFDerivAt (fun p ↦ ℓ₀ (p - x₀)) ℓ₀ w := by
      have h1 := ℓ₀.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const x₀)
      rw [ContinuousLinearMap.comp_id] at h1
      exact h1
    exact (hdu.sub_const (u x₀)).sub hl
  have hg_lip := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := g) (C := L₂ * r) (y := z)
    (fun w hw ↦ (hg_hasFDeriv w (hball (hsub_r hw))).differentiableAt)
    (fun w hw ↦ by
      rw [(hg_hasFDeriv w (hball (hsub_r hw))).fderiv]
      exact hgrad_lip w hw)
    (convex_closedBall x₀ r)
    (mem_closedBall_self (norm_nonneg _))
    (by simp [r, mem_closedBall, dist_eq_norm])
  have hg0 : g x₀ = 0 := by simp [g]
  have hℓ₀_eq : ℓ₀ (z - x₀) = ⟪∇ u x₀, z - x₀⟫_ℝ := by
    have hx₀S : x₀ ∈ S := hball (mem_closedBall_self hρ₀.le)
    have hdu :=
      ((hu_cd.contDiffAt (hSo.mem_nhds hx₀S)).differentiableAt two_ne_zero).hasGradientAt
    rw [show ℓ₀ = InnerProductSpace.toDual ℝ _ (∇ u x₀) from hdu.hasFDerivAt.fderiv]
    exact InnerProductSpace.toDual_apply_apply
  have hgz : |g z| ≤ L₂ * r ^ 2 := by
    rw [hg0, sub_zero, Real.norm_eq_abs] at hg_lip
    calc |g z| ≤ (L₂ * r) * ‖z - x₀‖ := hg_lip
      _ = L₂ * r ^ 2 := by simp only [r]; ring
  calc u z - u x₀ - ⟪∇ u x₀, z - x₀⟫_ℝ = g z := by simp only [g, hℓ₀_eq]
    _ ≤ |g z| := le_abs_self _
    _ ≤ L₂ * ‖z - x₀‖ ^ 2 := hgz

theorem linearizedOp_section_barrier {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSo : IsOpen S)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u S)
    (x₀ : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    let b : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ u z - u x₀ - ⟪∇ u x₀, z - x₀⟫_ℝ - h
    ContDiffOn ℝ 2 b S ∧
    ∀ x ∈ S, linearizedMongeAmpereDriftOp u 0 b x = (n : ℝ) * mongeAmpereDet u x := by
  intro b
  let c₀ : ℝ := u x₀ - ⟪∇ u x₀, x₀⟫_ℝ + h
  let aff : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪∇ u x₀, z⟫_ℝ + c₀
  have hb_eq : b = u - aff := funext fun z ↦ by
    simp only [b, Pi.sub_apply, aff, c₀, inner_sub_right]
    ring
  have haff_cd : ContDiff ℝ 2 aff :=
    ((innerSL ℝ (∇ u x₀)).contDiff.of_le le_top).add contDiff_const
  refine ⟨hb_eq ▸ hu_cd.sub haff_cd.contDiffOn, fun x hx ↦ ?_⟩
  rw [hb_eq, linearizedMongeAmpereDriftOp_sub u 0 (hu_cd.contDiffAt (hSo.mem_nhds hx))
    haff_cd.contDiffAt, linearizedMongeAmpereDriftOp_self (hu_cd.contDiffAt (hSo.mem_nhds hx))]
  have h0 := (linearizedMongeAmpereDriftOp_affine u 0 (∇ u x₀) c₀ S).1 x
  simp only [Pi.zero_apply, inner_zero_left] at h0
  rw [h0, sub_zero]

theorem sublevel_props {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSo : IsOpen S) (hSc : Convex ℝ S)
    (hSb : Bornology.IsBounded S)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closure S))
    (hu_conv : ConvexOn ℝ S u) (hu_fr : ∀ z ∈ frontier S, u z = 1)
    {t : ℝ} (ht1 : t < 1) :
    let D := {x ∈ S | u x < t}
    IsOpen D ∧ Bornology.IsBounded D ∧ Convex ℝ D ∧ closure D ⊆ S ∧
    (∀ z ∈ closure D, u z ≤ t) ∧ (∀ z ∈ frontier D, u z = t) := by
  intro D
  have hDo : IsOpen D := (hu_cont.mono subset_closure).isOpen_inter_preimage hSo isOpen_Iio
  have hDS : D ⊆ S := fun _ hx ↦ hx.1
  have hDb : Bornology.IsBounded D := hSb.subset hDS
  have hDc : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    refine ⟨hSc hx.1 hy.1 ha hb hab, ?_⟩
    have hcv := hu_conv.2 hx.1 hy.1 ha hb hab
    have hux : u x < t := hx.2
    have huy : u y < t := hy.2
    simp only [smul_eq_mul] at hcv
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hcl_u : ∀ z ∈ closure D, u z ≤ t := fun z hz ↦ by
    have hz_clS : z ∈ closure S := closure_mono hDS hz
    by_contra hgt
    push Not at hgt
    -- direct metric check via `ContinuousWithinAt`:
    have hcu := Metric.continuousWithinAt_iff.mp (hu_cont z hz_clS) ((u z - t) / 2) (by linarith)
    obtain ⟨δ, hδ, hball⟩ := hcu
    obtain ⟨w, hwD, hwdist⟩ := Metric.mem_closure_iff.mp hz δ hδ
    have hw_clS : w ∈ closure S := subset_closure hwD.1
    have hdu := hball hw_clS (by rwa [dist_comm])
    rw [Real.dist_eq] at hdu
    have := (abs_lt.mp hdu).1
    linarith [hwD.2]
  have hDcl : closure D ⊆ S := fun z hz ↦ by
    have hz_clS : z ∈ closure S := closure_mono hDS hz
    by_contra hnotS
    have hfr : z ∈ frontier S := hSo.frontier_eq.symm ▸ ⟨hz_clS, hnotS⟩
    have := hu_fr z hfr
    have := hcl_u z hz
    linarith
  refine ⟨hDo, hDb, hDc, hDcl, hcl_u, fun z hz ↦ ?_⟩
  have hz_clD : z ∈ closure D := hz.1
  have hz_le : u z ≤ t := hcl_u z hz_clD
  have hzS : z ∈ S := hDcl hz_clD
  have hz_not : z ∉ D := (hDo.frontier_eq.symm ▸ hz).2
  refine le_antisymm hz_le ?_
  by_contra hlt
  exact hz_not ⟨hzS, not_le.mp hlt⟩

end SectionGeometry

/-! ### Section 2: One-step ABP–Chebyshev oscillation lemma -/

section GreenStep

/-- **One-step Green function ABP–Chebyshev estimate**: on a sublevel `D_t` and a normalized
interior section `S_u(y, r_h)` centered at `y ∈ D_t` where `G` is `L_{u, 0}`-harmonic
(`L_{u, 0} G = 0` on `U_loc = S_u(y, r_h) ∩ D_t`), `G ≤ M_hi` on `closure U_loc`, and
`∫_{U_loc} max (G - M_lo) 0 ≤ I`, for any `δ > 0`,
`G y - M_lo ≤ 2 * δ * (M_hi - M_lo) + (C_abp / δ ^ n) * (I / (√r_h) ^ n)`. -/
theorem green_step_lemma {n : ℕ} (hn : 1 ≤ n)
    {r₂' lam Lam : ℝ} (hr₂' : 0 < r₂') (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    {S D_t : Set (EuclideanSpace ℝ (Fin n))} (hSo : IsOpen S) (hSc : Convex ℝ S)
    (hDo : IsOpen D_t) (_hDb : Bornology.IsBounded D_t) (hDcl : closure D_t ⊆ S)
    {u G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u S) (hu_conv : ConvexOn ℝ S u)
    (hdet : ∀ x ∈ S, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam)
    (hG_cont : ContinuousOn G (closure D_t)) (hG_cd : ContDiffOn ℝ 2 G D_t)
    (hG_fr : ∀ z ∈ frontier D_t, G z = 0)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ D_t) {r_h : ℝ} (hr_h : 0 < r_h)
    (hSec_cl : closure (TauCeti.convexSection S u y (innerₗ _ (∇ u y)) r_h) ⊆ S)
    {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hdetA : A.toLinearMap.det = 1)
    (hSec_ball : mongeAmpereSectionMap y r_h A ⁻¹'
      TauCeti.convexSection S u y (innerₗ _ (∇ u y)) r_h ⊆
      ball (0 : EuclideanSpace ℝ (Fin n)) r₂')
    {M_lo M_hi I δ : ℝ} (hMlo_nn : 0 ≤ M_lo) (hMle : M_lo ≤ M_hi) (hI_nn : 0 ≤ I) (hδ : 0 < δ)
    (hG_harm : ∀ x ∈ TauCeti.convexSection S u y (innerₗ _ (∇ u y)) r_h ∩ D_t,
      linearizedMongeAmpereDriftOp u 0 G x = 0)
    (hG_hi : ∀ x ∈ closure (TauCeti.convexSection S u y (innerₗ _ (∇ u y)) r_h ∩ D_t),
      G x ≤ M_hi)
    (hG_int : ∫ x in TauCeti.convexSection S u y (innerₗ _ (∇ u y)) r_h ∩ D_t,
      max (G x - M_lo) 0 ≤ I) :
    G y - M_lo ≤ 2 * δ * (M_hi - M_lo) +
      (((2 * r₂') ^ n * Lam / volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) / δ ^ n) *
        (I / (Real.sqrt r_h) ^ n) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hn)
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  set volB : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hvolB_pos : 0 < volB :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set Δ : ℝ := M_hi - M_lo
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr hMle
  by_cases htriv : G y - M_lo ≤ 2 * δ * Δ
  · have h2_nn : 0 ≤ (((2 * r₂') ^ n * Lam / volB) / δ ^ n) * (I / (Real.sqrt r_h) ^ n) := by
      positivity
    linarith
  push Not at htriv
  set Sec := TauCeti.convexSection S u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) r_h
  set U_loc := Sec ∩ D_t
  have hSec_open : IsOpen Sec := TauCeti.isOpen_convexSection hSo hu_cd.continuousOn
    (innerₗ _ (∇ u y)).continuous_of_finiteDimensional
  have hyS : y ∈ S := hDcl (subset_closure hy)
  have hy_Sec : y ∈ Sec := TauCeti.mem_convexSection_iff.mpr ⟨hyS, by simp [hr_h]⟩
  have hy_U : y ∈ U_loc := ⟨hy_Sec, hy⟩
  have hGy_le : G y ≤ M_hi := hG_hi y (subset_closure hy_U)
  have hΔ_pos : 0 < Δ := by
    by_contra hle
    have h0 : Δ = 0 := le_antisymm (not_lt.mp hle) hΔ_nn
    rw [h0, mul_zero] at htriv
    linarith
  set T := mongeAmpereSectionMap y r_h A
  obtain ⟨eT, heT⟩ := sectionMap_homeomorph y hr_h A
  have hT_cont : Continuous T := by
    change Continuous (mongeAmpereSectionMap y r_h A)
    rw [← heT]; exact eT.continuous
  have hT_cd : ContDiff ℝ 2 T := by
    have hfun : T = fun z ↦ y + Real.sqrt r_h • A.symm z :=
      funext fun z ↦ mongeAmpereSectionMap_apply y r_h A z
    rw [hfun]
    exact contDiff_const.add ((A.symm.contDiff.of_le le_top).const_smul (Real.sqrt r_h))
  set U_tilde := T ⁻¹' U_loc
  have hUo : IsOpen U_loc := hSec_open.inter hDo
  have hUto : IsOpen U_tilde := hUo.preimage hT_cont
  have hUt_ball : U_tilde ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂' :=
    (preimage_mono inter_subset_left).trans hSec_ball
  have hT0 : T 0 = y := by simp [T, mongeAmpereSectionMap_apply]
  have h0_Ut : (0 : EuclideanSpace ℝ (Fin n)) ∈ U_tilde := by
    simpa [U_tilde, hT0] using hy_U
  set u' := mongeAmpereSectionPotential u y r_h A
  set g' := mongeAmpereSectionSol G y r_h A 0
  have hg'_eq : ∀ z, g' z = G (T z) := fun z ↦ by
    simp [g', mongeAmpereSectionSol_apply, T]
  obtain ⟨hu'0, -, hu'_cd_S, hu'_conv_S⟩ :=
    mongeAmpereSectionPotential_props hSo hyS hr_h A hu_cd hu_conv
  have hTS_open : IsOpen (T ⁻¹' S) := hSo.preimage hT_cont
  have hu'_nn : ∀ z ∈ T ⁻¹' S, 0 ≤ u' z := fun z hz ↦ by
    simp only [u', mongeAmpereSectionPotential_apply]
    have hsup := supporting_gradient_le hSo hu_cd hu_conv hyS (T z) hz
    have hsub : T z - y = Real.sqrt r_h • A.symm z := by
      simp [T, mongeAmpereSectionMap_apply]
    rw [← hsub]
    exact mul_nonneg (inv_nonneg.mpr hr_h.le) (by linarith)
  have hcl_Ut_eq : closure U_tilde = T ⁻¹' closure U_loc := by
    simp only [U_tilde, T, ← heT]; exact (eT.preimage_closure U_loc).symm
  have hfr_Ut_eq : frontier U_tilde = T ⁻¹' frontier U_loc := by
    simp only [U_tilde, T, ← heT]; exact (eT.preimage_frontier U_loc).symm
  have hcl_U_sub_S : closure U_loc ⊆ S := (closure_mono inter_subset_right).trans hDcl
  have hcl_U_sub_clD : closure U_loc ⊆ closure D_t := closure_mono inter_subset_right
  have hcl_U_sub_clSec : closure U_loc ⊆ closure Sec := closure_mono inter_subset_left
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (g' z - M_lo) - Δ * u' z - δ * Δ
  have hw0 : w 0 = G y - M_lo - δ * Δ := by simp [w, hg'_eq, hT0, u']
  have hw0_pos : 0 < w 0 := by rw [hw0]; linarith [mul_pos hδ hΔ_pos]
  have hw_cont : ContinuousOn w (closure U_tilde) := by
    have hg'_c : ContinuousOn g' (closure U_tilde) := by
      have : ContinuousOn (fun z ↦ G (T z)) (closure U_tilde) :=
        hG_cont.comp hT_cont.continuousOn fun z hz ↦ by
          rw [hcl_Ut_eq] at hz; exact hcl_U_sub_clD hz
      exact this.congr fun z _ ↦ hg'_eq z
    have hu'_c : ContinuousOn u' (closure U_tilde) :=
      hu'_cd_S.continuousOn.mono fun z hz ↦ by
        rw [hcl_Ut_eq] at hz; exact hcl_U_sub_S hz
    exact ((hg'_c.sub continuousOn_const).sub (continuousOn_const.mul hu'_c)).sub
      continuousOn_const
  have hSec_fr := (closure_and_frontier_convexSection hSo hSc hu_cd hu_conv hyS hr_h hSec_cl).2
  have hw_fr_Ut : ∀ z ∈ frontier U_tilde, w z ≤ 0 := fun z hz ↦ by
    rw [hfr_Ut_eq] at hz
    have hTz_cl : T z ∈ closure U_loc := hz.1
    have hTz_S : T z ∈ S := hcl_U_sub_S hTz_cl
    have hTz_not : T z ∉ U_loc := (hUo.frontier_eq.symm ▸ hz).2
    have hu'_z_nn : 0 ≤ u' z := hu'_nn z hTz_S
    by_cases hD : T z ∈ D_t
    · have hnotSec : T z ∉ Sec := fun hs ↦ hTz_not ⟨hs, hD⟩
      have hTz_frSec : T z ∈ frontier Sec :=
        hSec_open.frontier_eq.symm ▸ ⟨hcl_U_sub_clSec hTz_cl, hnotSec⟩
      have heq_r := ((hSec_fr (T z)).mp hTz_frSec).2
      have hu'1 : u' z = 1 := by
        simp only [u', mongeAmpereSectionPotential_apply]
        have hsub : T z - y = Real.sqrt r_h • A.symm z := by
          simp [T, mongeAmpereSectionMap_apply]
        rw [← hsub, heq_r, inv_mul_cancel₀ hr_h.ne']
      have hG_le : G (T z) ≤ M_hi := hG_hi (T z) hTz_cl
      simp only [w, hg'_eq, hu'1, mul_one]
      have : 0 < δ * Δ := mul_pos hδ hΔ_pos
      linarith
    · have hTz_frD : T z ∈ frontier D_t :=
        hDo.frontier_eq.symm ▸ ⟨hcl_U_sub_clD hTz_cl, hD⟩
      have hG0 : G (T z) = 0 := hG_fr (T z) hTz_frD
      simp only [w, hg'_eq, hG0]
      nlinarith [mul_pos hδ hΔ_pos]
  set V := {z ∈ U_tilde | 0 < w z}
  have hVo : IsOpen V :=
    (hw_cont.mono subset_closure).isOpen_inter_preimage hUto isOpen_Ioi
  have hV_sub_Ut : V ⊆ U_tilde := fun _ hz ↦ hz.1
  have hV_ball : V ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂' := hV_sub_Ut.trans hUt_ball
  have hVb : Bornology.IsBounded V := isBounded_ball.subset hV_ball
  have h0_V : (0 : EuclideanSpace ℝ (Fin n)) ∈ V := ⟨h0_Ut, hw0_pos⟩
  have hclV_sub : closure V ⊆ closure U_tilde := closure_mono hV_sub_Ut
  have hw_fr_V : ∀ z ∈ frontier V, w z ≤ 0 := fun z hz ↦ by
    have hz_clUt : z ∈ closure U_tilde := hclV_sub hz.1
    by_cases hz_Ut : z ∈ U_tilde
    · have hz_notV : z ∉ V := (hVo.frontier_eq.symm ▸ hz).2
      by_contra hpos
      exact hz_notV ⟨hz_Ut, not_le.mp hpos⟩
    · exact hw_fr_Ut z (hUto.frontier_eq.symm ▸ ⟨hz_clUt, hz_Ut⟩)
  have hUt_sub_S : U_tilde ⊆ T ⁻¹' S := fun z hz ↦ hDcl (subset_closure hz.2)
  have hV_sub_S : V ⊆ T ⁻¹' S := hV_sub_Ut.trans hUt_sub_S
  have hu'_psd_V : ∀ z ∈ V, (mongeAmpereHessian u' z).PosSemidef := fun z hz ↦
    mongeAmpereHessian_posSemidef_of_convexOn hTS_open hu'_conv_S hu'_cd_S (hV_sub_S hz)
  have hdet_u' : ∀ z ∈ V, 0 < mongeAmpereDet u' z ∧ mongeAmpereDet u' z ≤ Lam := fun z hz ↦ by
    have hTzS : T z ∈ S := hV_sub_S hz
    have hident := mongeAmpere_sectionPotential_identities hr_h hdetA
      (hu_cd.contDiffAt (hSo.mem_nhds hTzS))
    rw [hident.2.1]
    have hd := hdet (T z) hTzS
    exact ⟨lt_of_lt_of_le hlam hd.1, hd.2⟩
  have hg'_cd_Ut : ContDiffOn ℝ 2 g' U_tilde := by
    have h1 : ContDiffOn ℝ 2 (fun z ↦ G (T z)) U_tilde :=
      hG_cd.comp hT_cd.contDiffOn fun z hz ↦ hz.2
    exact h1.congr fun z _ ↦ hg'_eq z
  have hw_cd_V : ContDiffOn ℝ 2 w V :=
    (((hg'_cd_Ut.mono hV_sub_Ut).sub contDiffOn_const).sub
      (contDiffOn_const.mul (hu'_cd_S.mono hV_sub_S))).sub contDiffOn_const
  have hw_op : ∀ z ∈ V,
      -(Δ * (n : ℝ) * mongeAmpereDet u' z) ≤ linearizedMongeAmpereDriftOp u' 0 w z := fun z hz ↦ by
    have hzUt : z ∈ U_tilde := hV_sub_Ut hz
    have hTzS : T z ∈ S := hUt_sub_S hzUt
    have hTzD : T z ∈ D_t := hzUt.2
    have hg'_at : ContDiffAt ℝ 2 g' z := hg'_cd_Ut.contDiffAt (hUto.mem_nhds hzUt)
    have hu'_at : ContDiffAt ℝ 2 u' z := hu'_cd_S.contDiffAt (hTS_open.mem_nhds hTzS)
    have hresc := linearizedMongeAmpereDriftOp_sectionRescale (u := u) (v := G) (b := 0) y hr_h
      hdetA 0 (hu_cd.contDiffAt (hSo.mem_nhds hTzS)) (hG_cd.contDiffAt (hDo.mem_nhds hTzD))
    have hdrift0 : mongeAmpereSectionDrift (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        y r_h A = 0 := funext fun p ↦ by simp [mongeAmpereSectionDrift_apply]
    rw [hdrift0, hG_harm (T z) hzUt, mul_zero] at hresc
    have hw_eq : w = ((g' - fun _ ↦ M_lo) - (Δ • u')) - fun _ ↦ δ * Δ := funext fun p ↦ by
      simp [w, smul_eq_mul]
    have hcd1 : ContDiffAt ℝ 2 (g' - fun _ ↦ M_lo) z := hg'_at.sub contDiffAt_const
    have hcd2 : ContDiffAt ℝ 2 (Δ • u') z := hu'_at.const_smul Δ
    have hcd12 : ContDiffAt ℝ 2 ((g' - fun _ ↦ M_lo) - Δ • u') z := hcd1.sub hcd2
    have hc1 := (linearizedMongeAmpereDriftOp_const u' 0 M_lo V 1).1 z
    have hc2 := (linearizedMongeAmpereDriftOp_const u' 0 (δ * Δ) V 1).1 z
    have hsub1 := linearizedMongeAmpereDriftOp_sub u' 0 hcd12 (contDiffAt_const (c := δ * Δ))
    have hsub2 := linearizedMongeAmpereDriftOp_sub u' 0 hcd1 hcd2
    have hsub3 := linearizedMongeAmpereDriftOp_sub u' 0 hg'_at (contDiffAt_const (c := M_lo))
    have hsmul := linearizedMongeAmpereDriftOp_smul u' 0 Δ u' z
    have hself := linearizedMongeAmpereDriftOp_self hu'_at
    have hresc' : linearizedMongeAmpereDriftOp u' 0 g' z = 0 := hresc
    rw [hw_eq, hsub1, hc2, sub_zero, hsub2, hsub3, hc1, sub_zero, hresc', zero_sub, hsmul, hself]
    linarith
  have habp := driftless_abp_volume_bound hn hVo hVb hr₂' hLam hΔ_nn hV_ball
    hu'_psd_V hdet_u' (hw_cont.mono hclV_sub) hw_cd_V hw_fr_V hw_op h0_V hw0_pos
  have hmax_int_U : IntegrableOn (fun x ↦ max (G x - M_lo) 0) U_loc volume := by
    have hc : ContinuousOn (fun x ↦ max (G x - M_lo) 0) (closure U_loc) :=
      ((hG_cont.mono hcl_U_sub_clD).sub continuousOn_const).sup continuousOn_const
    have hUb : Bornology.IsBounded U_loc := _hDb.subset inter_subset_right
    exact (hc.integrableOn_compact hUb.isCompact_closure).mono_set subset_closure
  have hmax_int_Ut : IntegrableOn (fun z ↦ max (G (T z) - M_lo) 0) U_tilde volume := by
    have hc : ContinuousOn (fun z ↦ max (G (T z) - M_lo) 0) (closure U_tilde) := by
      have hGT : ContinuousOn (fun z ↦ G (T z)) (closure U_tilde) :=
        hG_cont.comp hT_cont.continuousOn fun z hz ↦ by
          rw [hcl_Ut_eq] at hz; exact hcl_U_sub_clD hz
      exact (hGT.sub continuousOn_const).sup continuousOn_const
    have hUtb : Bornology.IsBounded U_tilde := isBounded_ball.subset hUt_ball
    exact (hc.integrableOn_compact hUtb.isCompact_closure).mono_set subset_closure
  have hcheb : δ * Δ * volume.real V ≤ ((Real.sqrt r_h) ^ n)⁻¹ * I := by
    have h1 : δ * Δ * volume.real V = ∫ _ in V, (δ * Δ) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : ∫ _ in V, (δ * Δ) ≤ ∫ z in V, max (G (T z) - M_lo) 0 := by
      refine setIntegral_mono_on (integrableOn_const hVb.measure_lt_top.ne)
        (hmax_int_Ut.mono_set hV_sub_Ut) hVo.measurableSet fun z hz ↦ ?_
      have hpos : 0 < w z := hz.2
      have hu'_nn_z : 0 ≤ u' z := hu'_nn z (hV_sub_S hz)
      simp only [w, hg'_eq] at hpos
      have : δ * Δ ≤ G (T z) - M_lo := by nlinarith
      exact this.trans (le_max_left _ _)
    have h3 : ∫ z in V, max (G (T z) - M_lo) 0 ≤ ∫ z in U_tilde, max (G (T z) - M_lo) 0 :=
      setIntegral_mono_set hmax_int_Ut (ae_of_all _ fun _ ↦ le_max_right _ _)
        (Eventually.of_forall hV_sub_Ut)
    have h4 : ∫ z in U_tilde, max (G (T z) - M_lo) 0 =
        ((Real.sqrt r_h) ^ n)⁻¹ * ∫ x in U_loc, max (G x - M_lo) 0 :=
      setIntegral_comp_sectionMap y hr_h hdetA hUo.measurableSet hmax_int_U.aestronglyMeasurable
    calc δ * Δ * volume.real V = ∫ _ in V, (δ * Δ) := h1
      _ ≤ ∫ z in V, max (G (T z) - M_lo) 0 := h2
      _ ≤ ∫ z in U_tilde, max (G (T z) - M_lo) 0 := h3
      _ = ((Real.sqrt r_h) ^ n)⁻¹ * ∫ x in U_loc, max (G x - M_lo) 0 := h4
      _ ≤ ((Real.sqrt r_h) ^ n)⁻¹ * I := mul_le_mul_of_nonneg_left hG_int (by positivity)
  have hvolV : volume.real V ≤ I / (δ * Δ * (Real.sqrt r_h) ^ n) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hcheb (show 0 ≤ (Real.sqrt r_h) ^ n by positivity)
    have hsh_pos : 0 < (Real.sqrt r_h) ^ n := pow_pos (Real.sqrt_pos.mpr hr_h) n
    have heq : ((Real.sqrt r_h) ^ n)⁻¹ * I * (Real.sqrt r_h) ^ n = I := by
      field_simp [hsh_pos.ne']
    linarith
  set B : ℝ := ((2 * r₂') ^ n * Lam / volB) * (I / (δ * (Real.sqrt r_h) ^ n))
  have hB_nn : 0 ≤ B := by positivity
  have hpow : w 0 ^ n ≤ Δ ^ (n - 1) * B := by
    have h1 : volB * (w 0 / (2 * r₂')) ^ n ≤ Δ ^ n * Lam * (I / (δ * Δ * (Real.sqrt r_h) ^ n)) :=
      habp.trans (mul_le_mul_of_nonneg_left hvolV (by positivity))
    have h2 : (w 0 / (2 * r₂')) ^ n = w 0 ^ n / (2 * r₂') ^ n := div_pow _ _ _
    rw [h2] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 * r₂') ^ n / volB by positivity)
    have hlhs : ((2 * r₂') ^ n / volB) * (volB * (w 0 ^ n / (2 * r₂') ^ n)) = w 0 ^ n := by
      field_simp [hvolB_pos.ne', (pow_pos (show 0 < 2 * r₂' by positivity) n).ne']
    have hrhs : ((2 * r₂') ^ n / volB) * (Δ ^ n * Lam * (I / (δ * Δ * (Real.sqrt r_h) ^ n))) =
        Δ ^ (n - 1) * B := by
      have hΔ_split : Δ ^ n = Δ ^ (n - 1) * Δ := by rw [← pow_succ, Nat.sub_add_cancel hn]
      simp only [B, hΔ_split]
      field_simp [hvolB_pos.ne', hδ.ne', hΔ_pos.ne',
        (pow_pos (Real.sqrt_pos.mpr hr_h) n).ne']
    linarith
  have hyoung := le_mul_add_div_pow_of_pow_le hn hw0_pos.le hΔ_nn hB_nn hδ hpow
  have hB_div : B / δ ^ (n - 1) =
      (((2 * r₂') ^ n * Lam / volB) / δ ^ n) * (I / (Real.sqrt r_h) ^ n) := by
    have hδ_split : δ ^ n = δ ^ (n - 1) * δ := by rw [← pow_succ, Nat.sub_add_cancel hn]
    simp only [B, hδ_split]
    field_simp [hvolB_pos.ne', hδ.ne', (pow_pos hδ (n - 1)).ne',
      (pow_pos (Real.sqrt_pos.mpr hr_h) n).ne']
  rw [hw0, hB_div] at hyoung
  linarith

end GreenStep

/-! ### Section 3: Pure-algebra telescoping recurrence and finite geometric bounds -/

section AlgebraBounds

theorem geom_sum_le_inv_sub {β : ℝ} (hβ_nn : 0 ≤ β) (hβ_lt : β < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, β ^ j ≤ 1 / (1 - β) := by
  have hpos : 0 < 1 - β := sub_pos.mpr hβ_lt
  rw [le_div_iff₀ hpos]
  have hgeom : (∑ j ∈ Finset.range m, β ^ j) * (1 - β) = 1 - β ^ m := by
    have h := geom_sum_mul β m
    linarith [show (∑ j ∈ Finset.range m, β ^ j) * (1 - β) =
      -((∑ j ∈ Finset.range m, β ^ j) * (β - 1)) by ring, h]
  rw [hgeom]
  linarith [pow_nonneg hβ_nn m]

theorem sum_pow_le_of_gt_one {ρ : ℝ} (hρ : 1 < ρ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), ρ ^ j ≤ (ρ / (ρ - 1)) * ρ ^ k := by
  have hpos : 0 < ρ - 1 := sub_pos.mpr hρ
  have hgeom := geom_sum_mul ρ (k + 1)
  have hmul : (∑ j ∈ Finset.range (k + 1), ρ ^ j) * (ρ - 1) ≤ ρ ^ (k + 1) := by
    rw [hgeom]; linarith
  have hdiv : ∑ j ∈ Finset.range (k + 1), ρ ^ j ≤ ρ ^ (k + 1) / (ρ - 1) :=
    (le_div_iff₀ hpos).mpr hmul
  calc ∑ j ∈ Finset.range (k + 1), ρ ^ j ≤ ρ ^ (k + 1) / (ρ - 1) := hdiv
    _ = (ρ / (ρ - 1)) * ρ ^ k := by rw [pow_succ]; ring

theorem dyadic_recurrence_bound {M : ℕ → ℝ} {N : ℕ} {r B₀ ρ : ℝ}
    (hr_nn : 0 ≤ r) (hr_half : r ≤ 1 / 2) (hB₀ : 0 ≤ B₀) (hρ_ge : 1 ≤ ρ) (hrρ : r * ρ ≤ 1 / 2)
    (hM_nn : ∀ k, 0 ≤ M k)
    (hstep : ∀ k < N,
      M k - (if k = 0 then 0 else M (k - 1)) ≤ r * (M (k + 1) - M k) + B₀ * ρ ^ k) :
    ∀ k ≤ N,
      (ρ = 1 → M k ≤ 2 * B₀ * ((k : ℝ) + 1) + 2 * r ^ (N - k) * M N) ∧
      (1 < ρ → M k ≤ 2 * B₀ * (ρ / (ρ - 1)) * ρ ^ k + 2 * r ^ (N - k) * M N) := by
  let Δ : ℕ → ℝ := fun k ↦ M k - (if k = 0 then 0 else M (k - 1))
  have hΔ_bd : ∀ d ≤ N, Δ (N - d) ≤ r ^ d * M N + 2 * B₀ * ρ ^ (N - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, pow_zero, one_mul, Δ]
      have hprev : 0 ≤ (if N = 0 then 0 else M (N - 1)) := by
        split_ifs <;> [exact le_refl 0; exact hM_nn (N - 1)]
      have hterm : 0 ≤ 2 * B₀ * ρ ^ N := mul_nonneg (by linarith) (pow_nonneg (by linarith) N)
      linarith
    | succ d ih =>
      intro hd
      have hk_lt : N - (d + 1) < N := by omega
      have hsucc : N - (d + 1) + 1 = N - d := by omega
      have hk_step := hstep (N - (d + 1)) hk_lt
      have hΔ_next : Δ (N - d) = M (N - (d + 1) + 1) - M (N - (d + 1)) := by
        have hne : N - d ≠ 0 := by omega
        simp only [Δ, hne, ite_false, show N - d - 1 = N - (d + 1) by omega, hsucc]
      have hih := ih (by omega)
      rw [hΔ_next] at hih
      calc Δ (N - (d + 1)) ≤ r * (M (N - (d + 1) + 1) - M (N - (d + 1))) +
            B₀ * ρ ^ (N - (d + 1)) := hk_step
        _ ≤ r * (r ^ d * M N + 2 * B₀ * ρ ^ (N - d)) + B₀ * ρ ^ (N - (d + 1)) := by
            linarith [mul_le_mul_of_nonneg_left hih hr_nn]
        _ = r ^ (d + 1) * M N + (2 * (r * ρ) + 1) * B₀ * ρ ^ (N - (d + 1)) := by
            rw [← hsucc, pow_succ ρ (N - (d + 1)), pow_succ' r d]; ring
        _ ≤ r ^ (d + 1) * M N + 2 * B₀ * ρ ^ (N - (d + 1)) := by
            have hcoeff : 2 * (r * ρ) + 1 ≤ 2 := by linarith
            have hpow_nn : 0 ≤ B₀ * ρ ^ (N - (d + 1)) :=
              mul_nonneg hB₀ (pow_nonneg (by linarith) _)
            nlinarith
  have hΔ_k : ∀ k ≤ N, Δ k ≤ r ^ (N - k) * M N + 2 * B₀ * ρ ^ k := fun k hk ↦ by
    simpa [Nat.sub_sub_self hk] using hΔ_bd (N - k) (Nat.sub_le N k)
  have htele : ∀ k, ∑ j ∈ Finset.range (k + 1), Δ j = M k := by
    intro k
    induction k with
    | zero => simp [Δ]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp [Δ]
  intro k hk
  have hsum_le : M k ≤ (∑ j ∈ Finset.range (k + 1), r ^ (N - j) * M N) +
      2 * B₀ * (∑ j ∈ Finset.range (k + 1), ρ ^ j) := by
    rw [← htele k]
    calc ∑ j ∈ Finset.range (k + 1), Δ j
        ≤ ∑ j ∈ Finset.range (k + 1), (r ^ (N - j) * M N + 2 * B₀ * ρ ^ j) :=
          Finset.sum_le_sum fun j hj ↦ by
            have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact hΔ_k j (hj_le.trans hk)
      _ = (∑ j ∈ Finset.range (k + 1), r ^ (N - j) * M N) +
          ∑ j ∈ Finset.range (k + 1), (2 * B₀ * ρ ^ j) := Finset.sum_add_distrib
      _ = (∑ j ∈ Finset.range (k + 1), r ^ (N - j) * M N) +
          2 * B₀ * (∑ j ∈ Finset.range (k + 1), ρ ^ j) := by
          rw [Finset.mul_sum]
  have hMN_sum : ∑ j ∈ Finset.range (k + 1), r ^ (N - j) * M N ≤ 2 * r ^ (N - k) * M N := by
    have hsplit : ∑ j ∈ Finset.range (k + 1), r ^ (N - j) =
        r ^ (N - k) * ∑ i ∈ Finset.range (k + 1), r ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      · intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_range.mp hj₁
        have := Finset.mem_range.mp hj₂; omega
      · intro i hi
        have := Finset.mem_range.mp hi
        exact ⟨k - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← pow_add, show N - k + (k - j) = N - j by omega]
    rw [← Finset.sum_mul, hsplit]
    have hgeom : ∑ i ∈ Finset.range (k + 1), r ^ i ≤ 2 := by
      have h1 := geom_sum_le_inv_sub hr_nn (by linarith : r < 1) (k + 1)
      have h2 : 1 / (1 - r) ≤ 2 := by
        rw [div_le_iff₀ (by linarith : 0 < 1 - r)]; linarith
      exact h1.trans h2
    have hmul : r ^ (N - k) * (∑ i ∈ Finset.range (k + 1), r ^ i) ≤ r ^ (N - k) * 2 :=
      mul_le_mul_of_nonneg_left hgeom (pow_nonneg hr_nn _)
    calc r ^ (N - k) * (∑ i ∈ Finset.range (k + 1), r ^ i) * M N
        ≤ r ^ (N - k) * 2 * M N := mul_le_mul_of_nonneg_right hmul (hM_nn N)
      _ = 2 * r ^ (N - k) * M N := by ring
  constructor
  · intro hρ1
    have h1 : ∑ j ∈ Finset.range (k + 1), ρ ^ j = (k : ℝ) + 1 := by
      simp [hρ1]
    rw [h1] at hsum_le
    linarith
  · intro hρgt
    have h2 := sum_pow_le_of_gt_one hρgt k
    have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * B₀ by linarith)
    linarith

theorem nat_add_rpow_le_geom {a pr : ℝ} (ha : 1 < a) (hpr : 0 < pr) (j : ℕ) :
    ((j : ℝ) + 2) ^ pr ≤
      (a / (Real.log a / (2 * pr)) ^ pr) * (Real.sqrt a) ^ j := by
  have ha_pos : 0 < a := by linarith
  have hlog_pos : 0 < Real.log a := Real.log_pos ha
  set c : ℝ := Real.log a / (2 * pr)
  have hc_pos : 0 < c := by positivity
  have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hexp : c * ((j : ℝ) + 2) ≤ Real.exp (c * ((j : ℝ) + 2)) := by
    have := Real.add_one_le_exp (c * ((j : ℝ) + 2))
    linarith
  have hpow : (c * ((j : ℝ) + 2)) ^ pr ≤ (Real.exp (c * ((j : ℝ) + 2))) ^ pr :=
    Real.rpow_le_rpow (by positivity) hexp hpr.le
  rw [Real.mul_rpow hc_pos.le hj_pos.le, ← Real.exp_mul] at hpow
  have hexp_eq : Real.exp (c * ((j : ℝ) + 2) * pr) = a * (Real.sqrt a) ^ j := by
    have harg : c * ((j : ℝ) + 2) * pr = (Real.log a / 2) * ((j : ℝ) + 2) := by
      simp only [c]; field_simp [hpr.ne']
    rw [harg, show (Real.log a / 2) * ((j : ℝ) + 2) =
        Real.log a + (j : ℝ) * (Real.log a / 2) by ring,
      Real.exp_add, Real.exp_log ha_pos, Real.exp_nat_mul]
    congr 1
    rw [show Real.exp (Real.log a / 2) = Real.sqrt a from by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha_pos, div_eq_mul_inv]
      congr 1; ring]
  rw [hexp_eq] at hpow
  have hcpr_pos : 0 < c ^ pr := Real.rpow_pos_of_pos hc_pos pr
  rw [show (a / c ^ pr) * (Real.sqrt a) ^ j = (a * (Real.sqrt a) ^ j) / c ^ pr by ring,
    le_div_iff₀ hcpr_pos, mul_comm (((j : ℝ) + 2) ^ pr)]
  exact hpow

end AlgebraBounds

/-! ### Section 4: Green's function maximum attainment and sublevel `L^q` estimate -/

section SublevelEstimate

/-- When `G` is `L_{u, 0}`-harmonic outside `S_k` (`k < N`) and `0` on `frontier D_t`,
if `M_k = sup_{closure D_t \ S_k} G > 0`, then `G` attains `M_k` at some point
`y ∈ frontier S_k ∩ D_t`. -/
theorem green_max_attained_on_frontier {n : ℕ} (hn : 1 ≤ n)
    {S D_t S_k : Set (EuclideanSpace ℝ (Fin n))} (hSo : IsOpen S)
    (hDo : IsOpen D_t) (hDb : Bornology.IsBounded D_t) (hDcl : closure D_t ⊆ S)
    (hSko : IsOpen S_k)
    {u G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u S) (hu_conv : ConvexOn ℝ S u)
    (hdet_pos : ∀ x ∈ S, 0 < mongeAmpereDet u x)
    (hG_cont : ContinuousOn G (closure D_t)) (hG_cd : ContDiffOn ℝ 2 G D_t)
    (hG_fr : ∀ z ∈ frontier D_t, G z = 0)
    (hG_harm : ∀ x ∈ D_t \ closure S_k, linearizedMongeAmpereDriftOp u 0 G x = 0)
    (M_k : ℝ) (hMk_pos : 0 < M_k)
    (hne_out : (closure D_t \ S_k).Nonempty)
    (hMk_val : M_k = sSup (G '' (closure D_t \ S_k))) :
    ∃ y ∈ frontier S_k ∩ D_t, G y = M_k := by
  have hK_comp : IsCompact (closure D_t \ S_k) :=
    hDb.isCompact_closure.of_isClosed_subset
      (isClosed_closure.inter hSko.isClosed_compl) fun _ hx ↦ hx.1
  have hG_bdd : BddAbove (G '' (closure D_t \ S_k)) :=
    (hK_comp.image_of_continuousOn (hG_cont.mono fun _ hx ↦ hx.1)).bddAbove
  set K_bd := frontier S_k ∩ closure D_t
  have hKbd_comp : IsCompact K_bd :=
    hDb.isCompact_closure.of_isClosed_subset
      (isClosed_frontier.inter isClosed_closure) fun _ hx ↦ hx.2
  set W := D_t \ closure S_k
  have hWo : IsOpen W := hDo.sdiff isClosed_closure
  have hWb : Bornology.IsBounded W := hDb.subset sdiff_subset
  have hclW_sub : closure W ⊆ closure D_t := closure_mono sdiff_subset
  have hpd_W : ∀ x ∈ W, (mongeAmpereHessian u x).PosDef := fun x hx ↦ by
    have hxS : x ∈ S := hDcl (subset_closure hx.1)
    exact (mongeAmpereHessian_posSemidef_of_convexOn hSo hu_conv hu_cd hxS
      ).posDef_iff_det_ne_zero.mpr (by rw [det_mongeAmpereHessian]; exact (hdet_pos x hxS).ne')
  have hmax_principle : ∀ (m : ℝ), 0 ≤ m → (∀ z ∈ K_bd, G z ≤ m) → M_k ≤ m := fun m hm hKbd ↦ by
    have hfrW : ∀ z ∈ frontier W, G z ≤ m := fun z hz ↦ by
      have hz_clD : z ∈ closure D_t := hclW_sub hz.1
      by_cases hzD : z ∈ D_t
      · have hz_notW : z ∉ W := (hWo.frontier_eq.symm ▸ hz).2
        have hz_clSk : z ∈ closure S_k := by
          by_contra hnot
          exact hz_notW ⟨hzD, hnot⟩
        have hz_notSk : z ∉ S_k := by
          intro hzSk
          obtain ⟨w, hwSk, hwW⟩ := mem_closure_iff.mp hz.1 S_k hSko hzSk
          exact hwW.2 (subset_closure hwSk)
        have hz_frSk : z ∈ frontier S_k := hSko.frontier_eq.symm ▸ ⟨hz_clSk, hz_notSk⟩
        exact hKbd z ⟨hz_frSk, hz_clD⟩
      · have hz_frD : z ∈ frontier D_t := hDo.frontier_eq.symm ▸ ⟨hz_clD, hzD⟩
        rw [hG_fr z hz_frD]
        exact hm
    have hG_le_W : ∀ z ∈ closure W, G z ≤ m :=
      le_of_linearizedMongeAmpereDriftOp_ge hn hWo hWb hpd_W
        (hG_cont.mono hclW_sub) (hG_cd.mono sdiff_subset)
        continuousOn_const contDiffOn_const hfrW (fun x hx ↦ by
          rw [(linearizedMongeAmpereDriftOp_const u 0 m W 1).1 x, hG_harm x hx])
    rw [hMk_val]
    refine csSup_le (hne_out.image G) ?_
    rintro _ ⟨z, ⟨hz_clD, hz_notSk⟩, rfl⟩
    by_cases hzD : z ∈ D_t
    · by_cases hz_clSk : z ∈ closure S_k
      · exact hKbd z ⟨hSko.frontier_eq.symm ▸ ⟨hz_clSk, hz_notSk⟩, hz_clD⟩
      · exact hG_le_W z (subset_closure ⟨hzD, hz_clSk⟩)
    · rw [hG_fr z (hDo.frontier_eq.symm ▸ ⟨hz_clD, hzD⟩)]
      exact hm
  have hKbd_ne : K_bd.Nonempty := by
    by_contra h
    have hle0 : M_k ≤ 0 := hmax_principle 0 (le_refl 0) fun z hz ↦ (h ⟨z, hz⟩).elim
    linarith
  obtain ⟨y, hy_Kbd, hy_max⟩ := hKbd_comp.exists_isMaxOn hKbd_ne (hG_cont.mono fun _ hx ↦ hx.2)
  have hGy_le_Mk : G y ≤ M_k := by
    rw [hMk_val]
    have hy_notSk : y ∉ S_k := (hSko.frontier_eq.symm ▸ hy_Kbd.1).2
    exact le_csSup hG_bdd ⟨y, ⟨hy_Kbd.2, hy_notSk⟩, rfl⟩
  have hMk_le_max : M_k ≤ max 0 (G y) :=
    hmax_principle (max 0 (G y)) (le_max_left _ _) fun z hz ↦
      (hy_max hz).trans (le_max_right _ _)
  have hMk_le_Gy : M_k ≤ G y := by
    rcases le_total (G y) 0 with hle0 | hge0
    · rw [max_eq_left hle0] at hMk_le_max; linarith
    · rwa [max_eq_right hge0] at hMk_le_max
  have hGy_eq : G y = M_k := le_antisymm hGy_le_Mk hMk_le_Gy
  have hy_D : y ∈ D_t := by
    by_contra hnotD
    have hy_fr : y ∈ frontier D_t := hDo.frontier_eq.symm ▸ ⟨hy_Kbd.2, hnotD⟩
    have := hG_fr y hy_fr
    linarith
  exact ⟨y, ⟨hy_Kbd.1, hy_D⟩, hGy_eq⟩

theorem setLIntegral_sdiff_chain {n : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin n))) (Sseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (K : ℕ) :
    ∫⁻ x in D \ Sseq K, F x ≤
      (∫⁻ x in D \ Sseq 0, F x) +
        ∑ j ∈ Finset.range K, ∫⁻ x in (D ∩ Sseq j) \ Sseq (j + 1), F x := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    have hsub : D \ Sseq (K + 1) ⊆ (D \ Sseq K) ∪ ((D ∩ Sseq K) \ Sseq (K + 1)) := by
      intro x hx
      by_cases hxK : x ∈ Sseq K
      · exact Or.inr ⟨⟨hx.1, hxK⟩, hx.2⟩
      · exact Or.inl ⟨hx.1, hxK⟩
    calc ∫⁻ x in D \ Sseq (K + 1), F x
        ≤ ∫⁻ x in (D \ Sseq K) ∪ ((D ∩ Sseq K) \ Sseq (K + 1)), F x := lintegral_mono_set hsub
      _ ≤ (∫⁻ x in D \ Sseq K, F x) + ∫⁻ x in (D ∩ Sseq K) \ Sseq (K + 1), F x :=
          lintegral_union_le _ _ _
      _ ≤ _ := by gcongr

theorem lintegral_outer_bound_real {n : ℕ}
    {D_t : Set (EuclideanSpace ℝ (Fin n))} (hDm : MeasurableSet D_t) (hDt_lt : volume D_t ≠ ⊤)
    (Sseq : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hSm : ∀ k, MeasurableSet (Sseq k))
    (G : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℕ → ℝ) (Vseq : ℕ → ℝ)
    {pr C₀ C_tot : ℝ} (hpr : 0 < pr)
    (hG_nn : ∀ x ∈ D_t, 0 ≤ G x) (hM_nn : ∀ k, 0 ≤ M k) (hV_nn : ∀ j, 0 ≤ Vseq j)
    (hG_bd : ∀ k, ∀ x ∈ D_t \ Sseq k, G x ≤ M k)
    (hvol0 : volume.real (D_t \ Sseq 0) ≤ C₀) (hC0_nn : 0 ≤ C₀)
    (hvolj : ∀ j, volume.real ((D_t ∩ Sseq j) \ Sseq (j + 1)) ≤ Vseq j)
    (K : ℕ)
    (hsum : M 0 ^ pr * C₀ + ∑ j ∈ Finset.range K, M (j + 1) ^ pr * Vseq j ≤ C_tot) :
    ∫⁻ x in D_t \ Sseq K, ENNReal.ofReal (G x) ^ pr ≤ ENNReal.ofReal C_tot := by
  have hpiece : ∀ (A : Set (EuclideanSpace ℝ (Fin n))) (b v : ℝ),
      MeasurableSet A → A ⊆ D_t → 0 ≤ b → 0 ≤ v → (∀ x ∈ A, G x ≤ b) → volume.real A ≤ v →
      ∫⁻ x in A, ENNReal.ofReal (G x) ^ pr ≤ ENNReal.ofReal (b ^ pr * v) := by
    intro A b v hAm hAD hb hv hGb hAv
    have hA_ne : volume A ≠ ⊤ := ne_top_of_le_ne_top hDt_lt (measure_mono hAD)
    calc ∫⁻ x in A, ENNReal.ofReal (G x) ^ pr
        ≤ ∫⁻ _ in A, ENNReal.ofReal (b ^ pr) := by
          refine setLIntegral_mono' hAm fun x hxA ↦ ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (hG_nn x (hAD hxA)) hpr.le]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (hG_nn x (hAD hxA)) (hGb x hxA) hpr.le)
      _ = ENNReal.ofReal (b ^ pr) * volume A := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (b ^ pr) * ENNReal.ofReal v := by
          gcongr
          rw [← ENNReal.ofReal_toReal hA_ne]
          exact ENNReal.ofReal_le_ofReal hAv
      _ = ENNReal.ofReal (b ^ pr * v) := (ENNReal.ofReal_mul (Real.rpow_nonneg hb pr)).symm
  have h0 := hpiece (D_t \ Sseq 0) (M 0) C₀ (hDm.diff (hSm 0)) sdiff_subset (hM_nn 0) hC0_nn
    (hG_bd 0) hvol0
  have hj : ∀ j ∈ Finset.range K,
      ∫⁻ x in (D_t ∩ Sseq j) \ Sseq (j + 1), ENNReal.ofReal (G x) ^ pr ≤
        ENNReal.ofReal (M (j + 1) ^ pr * Vseq j) := fun j _ ↦
    hpiece ((D_t ∩ Sseq j) \ Sseq (j + 1)) (M (j + 1)) (Vseq j)
      ((hDm.inter (hSm j)).diff (hSm (j + 1))) (fun _ hx ↦ hx.1.1) (hM_nn (j + 1)) (hV_nn j)
      (fun x hx ↦ hG_bd (j + 1) x ⟨hx.1.1, hx.2⟩) (hvolj j)
  calc ∫⁻ x in D_t \ Sseq K, ENNReal.ofReal (G x) ^ pr
      ≤ (∫⁻ x in D_t \ Sseq 0, ENNReal.ofReal (G x) ^ pr) +
          ∑ j ∈ Finset.range K,
            ∫⁻ x in (D_t ∩ Sseq j) \ Sseq (j + 1), ENNReal.ofReal (G x) ^ pr :=
        setLIntegral_sdiff_chain D_t Sseq _ K
    _ ≤ ENNReal.ofReal (M 0 ^ pr * C₀) +
          ∑ j ∈ Finset.range K, ENNReal.ofReal (M (j + 1) ^ pr * Vseq j) :=
        add_le_add h0 (Finset.sum_le_sum hj)
    _ = ENNReal.ofReal (M 0 ^ pr * C₀ + ∑ j ∈ Finset.range K, M (j + 1) ^ pr * Vseq j) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦
            mul_nonneg (Real.rpow_nonneg (hM_nn _) _) (hV_nn j),
          ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg (hM_nn 0) _) hC0_nn)
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg (hM_nn _) _) (hV_nn j))]
    _ ≤ ENNReal.ofReal C_tot := ENNReal.ofReal_le_ofReal hsum

end SublevelEstimate

end TauCeti.PDE
