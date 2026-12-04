module

public import PaperLib.Analysis.CoronaCauchyBeltrami.AclWeyl
public import PaperLib.Analysis.CoronaCauchyBeltrami.CompactBeltrami
public import PaperLib.Analysis.CoronaCauchyBeltrami.MeasurableRiemann.Basic
import PaperLib.Analysis.CoronaCauchyBeltrami.BeurlingNorm
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Exterior Beltrami Decomposition via Complex Inversion

This module constructs the exterior Beltrami homeomorphism `h : ℂ ≃ₜ ℂ` for an arbitrary
global `k`-Beltrami coefficient `μ : ℂ → ℂ` (`0 ≤ k < 1`):

1. Pull `((ball 0 2)ᶜ).indicator μ` back under `ζ ↦ ζ⁻¹` to obtain a compactly supported
   `k`-Beltrami coefficient `ν₁` with `tsupport ν₁ ⊆ closedBall 0 (1 / 2)`.
2. Solve `ν₁` via `CompactBeltrami` to obtain a planar homeomorphism `g : ℂ ≃ₜ ℂ` with
   `C¹` `L¹_loc`-gradient approximants `u_g n → g`.
3. Conjugate by inversion (`h 0 = 0`, `h z = (g z⁻¹ - g 0)⁻¹` for `z ≠ 0`) to produce a
   planar homeomorphism `h : ℂ ≃ₜ ℂ` which is holomorphic with nonvanishing derivative on
   `ball 0 2`, ACL on `(closedBall 0 2)ᶜ`, and solves the Beltrami equation `∂̄h = μ ∂h`
   with positive Jacobian almost everywhere on `(closedBall 0 2)ᶜ`.
-/

open scoped ComplexConjugate ENNReal NNReal Topology
open Bornology Filter MeasureTheory Metric Set TopologicalSpace

namespace Complex

@[expose] public section

/-! ### Part 1: Inversion, holomorphic null-preimages, and local gradient integrability -/

/-- The `ℝ`-Fréchet derivative of `z ↦ z⁻¹` at `z ≠ 0` is
`mrWirtCLM (-(z ^ 2)⁻¹) 0`. -/
private lemma hasFDerivAt_inv_real {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ w⁻¹) (mrWirtCLM (-(z ^ 2)⁻¹) 0) z := by
  have h1 := (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
  have hclm : (ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ =
      mrWirtCLM (-(z ^ 2)⁻¹) 0 := by
    ext v
    simp [mr_wirtCLM_apply, mul_comm]
  rwa [hclm] at h1

/-- Complex inversion `z ↦ z⁻¹` is quasi-measure-preserving for planar Lebesgue measure. -/
private lemma quasiMeasurePreserving_inv :
    QuasiMeasurePreserving (fun z : ℂ ↦ z⁻¹)
      (volume : Measure ℂ) (volume : Measure ℂ) := by
  refine ⟨measurable_inv.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_⟩
  rw [Measure.map_apply measurable_inv hs]
  exact volume_preimage_inv_eq_zero hvol

/-- Local `L²` integrability of `‖fderiv ℝ f ·‖` implies finite `L¹` integral of
`‖fderiv ℝ f ·‖ₑ` on every closed ball `closedBall 0 R`. -/
theorem lintegral_enorm_fderiv_lt_top_of_locallyIntegrableOn_sq {f : ℂ → ℂ}
    (hf_loc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Set.univ volume)
    (R : ℝ) :
    ∫⁻ z in closedBall (0 : ℂ) R, ‖fderiv ℝ f z‖ₑ ∂volume < ⊤ := by
  have hsq :
      IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) (closedBall (0 : ℂ) R) volume :=
    (locallyIntegrableOn_univ.1 hf_loc).integrableOn_isCompact (isCompact_closedBall (0 : ℂ) R)
  have hdom : IntegrableOn (fun z : ℂ ↦ (1 : ℝ) + ‖fderiv ℝ f z‖ ^ 2)
      (closedBall (0 : ℂ) R) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).add hsq
  have hint : IntegrableOn (fderiv ℝ f) (closedBall (0 : ℂ) R) volume := by
    refine hdom.mono' (measurable_fderiv ℝ f).aestronglyMeasurable.restrict
      (Eventually.of_forall fun z ↦ ?_)
    nlinarith [sq_nonneg (‖fderiv ℝ f z‖ - 1)]
  exact hint.2

/-- A holomorphic injective map with nonvanishing derivative on an open set `U ⊆ ℂ` pulls back
planar Lebesgue-null sets to null subsets of `U`. -/
theorem volume_preimage_inter_eq_zero_of_holomorphic_injOn
    {U N : Set ℂ} {h : ℂ → ℂ} (hU : IsOpen U) (hh_cont : Continuous h)
    (hh_holo : DifferentiableOn ℂ h U) (hh_inj : Set.InjOn h U)
    (hh_ne : ∀ z ∈ U, deriv h z ≠ 0) (hN : volume N = 0) :
    volume (h ⁻¹' N ∩ U) = 0 := by
  set N' : Set ℂ := toMeasurable volume N
  have hN'_meas : MeasurableSet N' := measurableSet_toMeasurable volume N
  have hN'_vol : volume N' = 0 := by rwa [measure_toMeasurable]
  set s : Set ℂ := h ⁻¹' N' ∩ U
  have hs_meas : MeasurableSet s := (hh_cont.measurable hN'_meas).inter hU.measurableSet
  have hfd : ∀ z ∈ s, HasFDerivWithinAt h (fderiv ℝ h z) s z := fun z hz ↦
    ((hh_holo.differentiableAt
      (hU.mem_nhds hz.2)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hJac := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure ℂ))
    hs_meas hfd (hh_inj.mono inter_subset_right) (fun _ ↦ (1 : ℝ≥0∞))
  simp only [lintegral_one, Measure.restrict_apply_univ, mul_one] at hJac
  have himg_zero : volume (h '' s) = 0 :=
    measure_mono_null (fun w hw ↦ by rcases hw with ⟨z, hz, rfl⟩; exact hz.1) hN'_vol
  have hlint_zero : ∫⁻ z in s, ENNReal.ofReal |(fderiv ℝ h z).det| ∂volume = 0 := by
    rw [← hJac, himg_zero]
  have hdet_eq : (fun z : ℂ ↦ ENNReal.ofReal |(fderiv ℝ h z).det|) =
      fun z : ℂ ↦ ENNReal.ofReal |complexJacobian h z| :=
    funext fun z ↦ by rw [mr_det_fderiv_eq_cJac h z]
  have haemeas : AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal |(fderiv ℝ h z).det|)
      (volume.restrict s) := by
    rw [hdet_eq]
    exact ((continuous_abs.measurable.comp
      (measurable_complexJacobian h)).ennreal_ofReal).aemeasurable.restrict
  have hae_zero := (lintegral_eq_zero_iff' haemeas).1 hlint_zero
  have hpos_ae : ∀ᵐ z : ℂ ∂volume.restrict s,
      ENNReal.ofReal |(fderiv ℝ h z).det| ≠ 0 := by
    rw [ae_restrict_iff' hs_meas]
    refine Eventually.of_forall fun z hz ↦ ?_
    have hdiff : DifferentiableAt ℂ h z := hh_holo.differentiableAt (hU.mem_nhds hz.2)
    rw [mr_det_fderiv_eq_cJac h z, complexJacobian_apply,
      planarWirtingerDeriv_of_differentiableAt hdiff,
      planarWirtingerDerivBar_of_differentiableAt hdiff]
    have hsq_pos : 0 < ‖deriv h z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (hh_ne z hz.2))
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      abs_of_pos hsq_pos]
    exact (ENNReal.ofReal_pos.2 hsq_pos).ne'
  have hfalse : ∀ᵐ _ : ℂ ∂volume.restrict s, False := by
    filter_upwards [hae_zero, hpos_ae] with z hz0 hzpos
    exact hzpos hz0
  have hs_vol : volume s = 0 := by simpa using ae_iff.1 hfalse
  exact measure_mono_null (inter_subset_inter_left U (preimage_mono (subset_toMeasurable _ N)))
    hs_vol

/-- Continuity of `z ↦ if z = 0 then 0 else (e z⁻¹ - e 0)⁻¹` for any planar
homeomorphism `e : ℂ ≃ₜ ℂ`. -/
private lemma continuous_inv_conjugate_of_homeomorph (e : ℂ ≃ₜ ℂ) :
    Continuous (fun z : ℂ ↦ if z = 0 then (0 : ℂ) else (e z⁻¹ - e 0)⁻¹) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz0 : z = 0
  · subst hz0
    rw [Metric.continuousAt_iff]
    intro ε hε
    let R : ℝ := ε⁻¹ + ‖e 0‖ + 1
    have hK_comp : IsCompact (e.symm '' closedBall (0 : ℂ) R) :=
      (isCompact_closedBall (0 : ℂ) R).image e.symm.continuous
    obtain ⟨M₀, hM₀⟩ := hK_comp.isBounded.subset_ball (0 : ℂ)
    let M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨M⁻¹, inv_pos.2 hM_pos, fun w hw ↦ ?_⟩
    simp only [↓reduceIte, dist_zero_right] at hw ⊢
    by_cases hw0 : w = 0
    · simp [hw0, hε]
    · simp only [hw0, ↓reduceIte, norm_inv]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      have hinv_gt : M < ‖w⁻¹‖ := by
        rw [norm_inv]
        exact (lt_inv_comm₀ hw_pos hM_pos).1 hw
      have hnot_ball : w⁻¹ ∉ ball (0 : ℂ) M₀ := by
        rw [mem_ball_zero_iff, not_lt]
        exact (le_max_left M₀ 1).trans hinv_gt.le
      have hnot_img : w⁻¹ ∉ e.symm '' closedBall (0 : ℂ) R := fun hmem ↦
        hnot_ball (hM₀ hmem)
      have hgt_R : R < ‖e w⁻¹‖ := by
        by_contra hle
        rw [not_lt] at hle
        exact hnot_img ⟨e w⁻¹, by rwa [mem_closedBall_zero_iff], e.symm_apply_apply w⁻¹⟩
      have hsub_gt : ε⁻¹ < ‖e w⁻¹ - e 0‖ := by
        have htri : ‖e w⁻¹‖ ≤ ‖e w⁻¹ - e 0‖ + ‖e 0‖ := by
          simpa using norm_add_le (e w⁻¹ - e 0) (e 0)
        dsimp [R] at hgt_R
        linarith
      exact (inv_lt_comm₀ (lt_trans (inv_pos.2 hε) hsub_gt) hε).2 hsub_gt
  · have hcont : ContinuousAt (fun w : ℂ ↦ (e w⁻¹ - e 0)⁻¹) z := by
      have h1 : ContinuousAt (fun w : ℂ ↦ e w⁻¹ - e 0) z :=
        (e.continuous.continuousAt.comp (continuousAt_inv₀ hz0)).sub continuousAt_const
      have hne : e z⁻¹ - e 0 ≠ 0 :=
        sub_ne_zero.2 fun heq ↦ inv_ne_zero hz0 (e.injective heq)
      exact h1.inv₀ hne
    refine hcont.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with w hw
    simp [mem_compl_singleton_iff.1 hw]

/-! ### Part 2: Outer Beltrami solution via inversion conjugation -/

/-- Pointwise chain rule for `h z = (g z⁻¹ - g 0)⁻¹` on `(closedBall 0 2)ᶜ`: converts the
Beltrami equation for `g` with antipodal pushforward `ν₁` into the Beltrami equation for `h`
with `μ`, preserving `ℝ`-differentiability and Jacobian positivity. -/
private lemma inv_conjugate_beltrami_pointwise {μ : ℂ → ℂ} {g h : ℂ → ℂ} {z : ℂ}
    (hz_out : z ∈ (closedBall (0 : ℂ) 2)ᶜ)
    (hg_inj : Function.Injective g)
    (hh_eq : ∀ w : ℂ, w ≠ 0 → h w = (g w⁻¹ - g 0)⁻¹)
    (hg_diff : DifferentiableAt ℝ g z⁻¹)
    (hg_J : 0 < complexJacobian g z⁻¹)
    (hg_belt : planarWirtingerDerivBar g z⁻¹ =
      antipodalBeltramiPushforward ((ball (0 : ℂ) 2)ᶜ.indicator μ) z⁻¹ *
        planarWirtingerDeriv g z⁻¹) :
    DifferentiableAt ℝ h z ∧ 0 < complexJacobian h z ∧
      planarWirtingerDerivBar h z = μ z * planarWirtingerDeriv h z := by
  have hz_gt2 : 2 < ‖z‖ := by
    simpa [mem_compl_iff, mem_closedBall_zero_iff] using hz_out
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hinv0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
  have hdenom0 : g z⁻¹ - g 0 ≠ 0 := sub_ne_zero.2 fun heq ↦ hinv0 (hg_inj heq)
  let φ₁ : ℂ → ℂ := fun w ↦ w⁻¹
  let φ₂ : ℂ → ℂ := fun u ↦ (u - g 0)⁻¹
  have hφ₁_diffC : DifferentiableAt ℂ φ₁ z := (hasDerivAt_inv hz0).differentiableAt
  have hφ₁_deriv : deriv φ₁ z = -(z ^ 2)⁻¹ := (hasDerivAt_inv hz0).deriv
  have hφ₂_hasD : HasDerivAt φ₂ (-((g z⁻¹ - g 0) ^ 2)⁻¹) (g z⁻¹) := by
    have h1 := (hasDerivAt_inv hdenom0).comp (g z⁻¹)
      ((hasDerivAt_id (g z⁻¹)).sub_const (g 0))
    rw [mul_one] at h1
    exact h1
  have hφ₂_diffC : DifferentiableAt ℂ φ₂ ((g ∘ φ₁) z) := hφ₂_hasD.differentiableAt
  have hφ₂_deriv : deriv φ₂ (g z⁻¹) = -((g z⁻¹ - g 0) ^ 2)⁻¹ := hφ₂_hasD.deriv
  have hφ₂_deriv_ne : deriv φ₂ (g z⁻¹) ≠ 0 := by
    rw [hφ₂_deriv]; exact neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hdenom0))
  have hgφ₁_diff : DifferentiableAt ℝ (g ∘ φ₁) z :=
    hg_diff.comp z (hφ₁_diffC.restrictScalars ℝ)
  have hcomp_diff : DifferentiableAt ℝ (φ₂ ∘ (g ∘ φ₁)) z :=
    (hφ₂_diffC.restrictScalars ℝ).comp z hgφ₁_diff
  have hev : h =ᶠ[𝓝 z] (φ₂ ∘ (g ∘ φ₁)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with w hw
    exact hh_eq w hw
  have hh_diff : DifferentiableAt ℝ h z := hcomp_diff.congr_of_eventuallyEq hev
  have hfderiv_eq : fderiv ℝ h z = fderiv ℝ (φ₂ ∘ (g ∘ φ₁)) z := hev.fderiv_eq
  have hd_eq : planarWirtingerDeriv h z = planarWirtingerDeriv (φ₂ ∘ (g ∘ φ₁)) z := by
    simp only [planarWirtingerDeriv_eq_fderiv, hfderiv_eq]
  have hdbar_eq : planarWirtingerDerivBar h z =
      planarWirtingerDerivBar (φ₂ ∘ (g ∘ φ₁)) z := by
    simp only [planarWirtingerDerivBar_eq_fderiv, hfderiv_eq]
  have hd_gφ₁ : planarWirtingerDeriv (g ∘ φ₁) z =
      planarWirtingerDeriv g z⁻¹ * (-(z ^ 2)⁻¹) := by
    rw [planarWirtingerDeriv_comp hg_diff (hφ₁_diffC.restrictScalars ℝ),
      planarWirtingerDeriv_of_differentiableAt hφ₁_diffC,
      planarWirtingerDerivBar_of_differentiableAt hφ₁_diffC, hφ₁_deriv]
    simp
  have hdbar_gφ₁ : planarWirtingerDerivBar (g ∘ φ₁) z =
      planarWirtingerDerivBar g z⁻¹ * conj (-(z ^ 2)⁻¹) := by
    rw [planarWirtingerDerivBar_comp hg_diff (hφ₁_diffC.restrictScalars ℝ),
      planarWirtingerDeriv_of_differentiableAt hφ₁_diffC,
      planarWirtingerDerivBar_of_differentiableAt hφ₁_diffC, hφ₁_deriv]
    simp
  have hd_h : planarWirtingerDeriv h z =
      deriv φ₂ (g z⁻¹) * (planarWirtingerDeriv g z⁻¹ * (-(z ^ 2)⁻¹)) := by
    rw [hd_eq, planarWirtingerDeriv_comp_of_differentiableAt_left hφ₂_diffC hgφ₁_diff,
      hd_gφ₁]
    rfl
  have hdbar_h : planarWirtingerDerivBar h z =
      deriv φ₂ (g z⁻¹) * (planarWirtingerDerivBar g z⁻¹ * conj (-(z ^ 2)⁻¹)) := by
    rw [hdbar_eq, planarWirtingerDerivBar_comp_of_differentiableAt_left hφ₂_diffC hgφ₁_diff,
      hdbar_gφ₁]
    rfl
  refine ⟨hh_diff, ?_, ?_⟩
  · rw [complexJacobian_apply, hd_h, hdbar_h, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_conj, mul_pow, mul_pow, mul_pow, mul_pow]
    have hfac :
        ‖deriv φ₂ (g z⁻¹)‖ ^ 2 *
            (‖planarWirtingerDeriv g z⁻¹‖ ^ 2 * ‖-(z ^ 2)⁻¹‖ ^ 2) -
          ‖deriv φ₂ (g z⁻¹)‖ ^ 2 *
            (‖planarWirtingerDerivBar g z⁻¹‖ ^ 2 * ‖-(z ^ 2)⁻¹‖ ^ 2) =
        ‖deriv φ₂ (g z⁻¹)‖ ^ 2 * ‖-(z ^ 2)⁻¹‖ ^ 2 * complexJacobian g z⁻¹ := by
      rw [complexJacobian_apply]; ring
    rw [hfac]
    have hp1 : 0 < ‖deriv φ₂ (g z⁻¹)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 hφ₂_deriv_ne)
    have hp2 : 0 < ‖-(z ^ 2)⁻¹‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hz0))))
    exact mul_pos (mul_pos hp1 hp2) hg_J
  · have hz_not_ball : z ∈ (ball (0 : ℂ) 2)ᶜ := by
      simp only [mem_compl_iff, mem_ball_zero_iff, not_lt]; linarith
    have hν₁_val : antipodalBeltramiPushforward ((ball (0 : ℂ) 2)ᶜ.indicator μ) z⁻¹ =
        μ z * ((z ^ 2)⁻¹ / conj ((z ^ 2)⁻¹)) := by
      rw [antipodalBeltramiPushforward_of_ne_zero _ hinv0, inv_inv,
        indicator_of_mem hz_not_ball, inv_pow]
    have hconj_ne : conj ((z ^ 2)⁻¹) ≠ 0 :=
      (map_ne_zero_iff _ conjCLE.injective).2 (inv_ne_zero (pow_ne_zero 2 hz0))
    rw [hdbar_h, hd_h, hg_belt, hν₁_val, map_neg]
    have hcancel :
        ((z ^ 2)⁻¹ / conj ((z ^ 2)⁻¹)) * (-conj ((z ^ 2)⁻¹)) = -(z ^ 2)⁻¹ := by
      rw [mul_neg, div_mul_cancel₀ _ hconj_ne]
    calc deriv φ₂ (g z⁻¹) *
            (μ z * ((z ^ 2)⁻¹ / conj ((z ^ 2)⁻¹)) * planarWirtingerDeriv g z⁻¹ *
              -conj ((z ^ 2)⁻¹))
        = deriv φ₂ (g z⁻¹) * (μ z * planarWirtingerDeriv g z⁻¹ *
            (((z ^ 2)⁻¹ / conj ((z ^ 2)⁻¹)) * (-conj ((z ^ 2)⁻¹)))) := by ring
      _ = deriv φ₂ (g z⁻¹) * (μ z * planarWirtingerDeriv g z⁻¹ * -(z ^ 2)⁻¹) := by
          rw [hcancel]
      _ = μ z * (deriv φ₂ (g z⁻¹) * (planarWirtingerDeriv g z⁻¹ * -(z ^ 2)⁻¹)) := by
          ring

/-- ACL regularity of `h z = (g z⁻¹ - g 0)⁻¹` on `(closedBall 0 2)ᶜ`, deduced from `C¹`
`L¹_loc`-gradient approximants `u_g n → g`. -/
private theorem isACLOn_compl_closedBall_of_inv_approx {g h : ℂ ≃ₜ ℂ}
    {u_g : ℕ → ℂ → ℂ}
    (hh_eq : ∀ z : ℂ, z ≠ 0 → h z = (g z⁻¹ - g 0)⁻¹)
    (hg_loc : LocallyIntegrableOn (fun ζ : ℂ ↦ ‖fderiv ℝ g ζ‖ ^ 2) Set.univ volume)
    (hg_diff : ∀ᵐ ζ : ℂ ∂volume, DifferentiableAt ℝ g ζ)
    (hu_cd : ∀ n, ContDiff ℝ 1 (u_g n))
    (hu_unif : ∀ R : ℝ, TendstoUniformlyOn u_g g atTop (closedBall (0 : ℂ) R))
    (hu_L1 : ∀ R : ℝ, Tendsto (fun n ↦ ∫⁻ ζ in closedBall (0 : ℂ) R,
      ‖fderiv ℝ (u_g n) ζ - fderiv ℝ g ζ‖ₑ ∂volume) atTop (𝓝 0)) :
    IsACLOn (closedBall (0 : ℂ) 2)ᶜ h := by
  have hIg_lt : ∫⁻ ζ in closedBall (0 : ℂ) 1, ‖fderiv ℝ g ζ‖ₑ ∂volume < ⊤ :=
    lintegral_enorm_fderiv_lt_top_of_locallyIntegrableOn_sq hg_loc 1
  have hdiff_inv_ae : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ g z⁻¹ :=
    quasiMeasurePreserving_inv.ae hg_diff
  -- Prove `IsACLOn U_M h` for every bounded annulus `U_M = ball 0 M ∩ (closedBall 0 2)ᶜ`.
  have hacl_annulus : ∀ M : ℝ, 2 < M →
      IsACLOn (ball (0 : ℂ) M ∩ (closedBall (0 : ℂ) 2)ᶜ) h := by
    intro M hM
    set U_M : Set ℂ := ball (0 : ℂ) M ∩ (closedBall (0 : ℂ) 2)ᶜ
    have hU_open : IsOpen U_M := isOpen_ball.inter isClosed_closedBall.isOpen_compl
    set cl_M : Set ℂ := closedBall (0 : ℂ) M ∩ (ball (0 : ℂ) 2)ᶜ
    have hcl_comp : IsCompact cl_M :=
      (isCompact_closedBall (0 : ℂ) M).inter_right isOpen_ball.isClosed_compl
    have hcl_ne0 : ∀ z ∈ cl_M, z ≠ 0 := fun z hz ↦ by
      have hge : 2 ≤ ‖z‖ := by simpa [mem_compl_iff, mem_ball_zero_iff] using hz.2
      exact norm_pos_iff.1 (by linarith)
    set K_M : Set ℂ := (fun z : ℂ ↦ z⁻¹) '' cl_M
    have hK_comp : IsCompact K_M :=
      hcl_comp.image_of_continuousOn
        (continuousOn_inv₀.mono fun z hz ↦ hcl_ne0 z hz)
    have hK_ne : K_M.Nonempty := by
      refine ⟨((2 : ℂ))⁻¹, (2 : ℂ), ⟨?_, ?_⟩, rfl⟩
      · rw [mem_closedBall_zero_iff]; norm_num; linarith
      · rw [mem_compl_iff, mem_ball_zero_iff]; norm_num
    have hK_sub1 : K_M ⊆ closedBall (0 : ℂ) 1 := by
      rintro ζ ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff, norm_inv]
      have hge : 2 ≤ ‖z‖ := by simpa [mem_compl_iff, mem_ball_zero_iff] using hz.2
      exact inv_le_one_of_one_le₀ (by linarith)
    have hK_ne0 : ∀ ζ ∈ K_M, ζ ≠ 0 := by
      rintro ζ ⟨z, hz, rfl⟩; exact inv_ne_zero (hcl_ne0 z hz)
    obtain ⟨ζ₀, hζ₀_mem, hζ₀_min⟩ := hK_comp.exists_isMinOn hK_ne
      ((g.continuous.sub continuous_const).norm.continuousOn)
    let δ : ℝ := ‖g ζ₀ - g 0‖
    have hδ_pos : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 fun heq ↦
      hK_ne0 ζ₀ hζ₀_mem (g.injective heq))
    have hg_lb : ∀ ζ ∈ K_M, δ ≤ ‖g ζ - g 0‖ := fun ζ hζ ↦ hζ₀_min hζ
    obtain ⟨ζ₁, _, hζ₁_max⟩ := hK_comp.exists_isMaxOn hK_ne
      ((g.continuous.sub continuous_const).norm.continuousOn)
    let M_g : ℝ := ‖g ζ₁ - g 0‖
    have hMg_nn : 0 ≤ M_g := norm_nonneg _
    have hg_ub : ∀ ζ ∈ K_M, ‖g ζ - g 0‖ ≤ M_g := fun ζ hζ ↦ hζ₁_max hζ
    have hunif1 := Metric.tendstoUniformlyOn_iff.1 (hu_unif 1) (δ / 4) (by positivity)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hunif1
    have hclose : ∀ k : ℕ, ∀ ζ ∈ closedBall (0 : ℂ) 1,
        ‖u_g (k + N₀) ζ - g ζ‖ ≤ δ / 4 := fun k ζ hζ ↦ by
      have h1 := hN₀ (k + N₀) (Nat.le_add_left N₀ k) ζ hζ
      rw [dist_comm, dist_eq_norm] at h1
      exact h1.le
    let hₙ : ℕ → ℂ → ℂ := fun k z ↦ (u_g (k + N₀) z⁻¹ - u_g (k + N₀) 0)⁻¹
    have ha_lb : ∀ k : ℕ, ∀ ζ ∈ K_M,
        δ / 2 ≤ ‖u_g (k + N₀) ζ - u_g (k + N₀) 0‖ := fun k ζ hζ ↦ by
      have h1 := hclose k ζ (hK_sub1 hζ)
      have h2 := hclose k 0 (mem_closedBall_self zero_le_one)
      have h3 := hg_lb ζ hζ
      have htri : ‖g ζ - g 0‖ ≤
          ‖u_g (k + N₀) ζ - u_g (k + N₀) 0‖ +
            ‖u_g (k + N₀) ζ - g ζ‖ + ‖u_g (k + N₀) 0 - g 0‖ := by
        calc ‖g ζ - g 0‖
            = ‖(u_g (k + N₀) ζ - u_g (k + N₀) 0) -
                (u_g (k + N₀) ζ - g ζ) + (u_g (k + N₀) 0 - g 0)‖ := by ring_nf
          _ ≤ ‖(u_g (k + N₀) ζ - u_g (k + N₀) 0) -
                (u_g (k + N₀) ζ - g ζ)‖ + ‖u_g (k + N₀) 0 - g 0‖ := norm_add_le _ _
          _ ≤ ‖u_g (k + N₀) ζ - u_g (k + N₀) 0‖ +
                ‖u_g (k + N₀) ζ - g ζ‖ + ‖u_g (k + N₀) 0 - g 0‖ := by
              gcongr; exact norm_sub_le _ _
      linarith
    have ha_ub : ∀ k : ℕ, ∀ ζ ∈ K_M,
        ‖u_g (k + N₀) ζ - u_g (k + N₀) 0‖ ≤ M_g + δ := fun k ζ hζ ↦ by
      have h1 := hclose k ζ (hK_sub1 hζ)
      have h2 := hclose k 0 (mem_closedBall_self zero_le_one)
      have h3 := hg_ub ζ hζ
      calc ‖u_g (k + N₀) ζ - u_g (k + N₀) 0‖
          = ‖(g ζ - g 0) + (u_g (k + N₀) ζ - g ζ) - (u_g (k + N₀) 0 - g 0)‖ := by ring_nf
        _ ≤ ‖(g ζ - g 0) + (u_g (k + N₀) ζ - g ζ)‖ + ‖u_g (k + N₀) 0 - g 0‖ :=
            norm_sub_le _ _
        _ ≤ ‖g ζ - g 0‖ + ‖u_g (k + N₀) ζ - g ζ‖ + ‖u_g (k + N₀) 0 - g 0‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ M_g + δ := by linarith
    have hU_sub_cl : U_M ⊆ cl_M := fun z hz ↦
      ⟨ball_subset_closedBall hz.1, fun hb ↦ hz.2 (ball_subset_closedBall hb)⟩
    have hinv_U : ∀ z ∈ U_M, z⁻¹ ∈ K_M := fun z hz ↦ ⟨z, hU_sub_cl hz, rfl⟩
    let D_expr : ℂ → ℂ →L[ℝ] ℂ := fun z ↦
      (mrWirtCLM (-((g z⁻¹ - g 0) ^ 2)⁻¹) 0).comp
        ((fderiv ℝ g z⁻¹).comp (mrWirtCLM (-(z ^ 2)⁻¹) 0))
    have hfd_h_pt : ∀ z ∈ U_M, DifferentiableAt ℝ g z⁻¹ → fderiv ℝ h z = D_expr z := by
      intro z hz hdg
      have hz0 : z ≠ 0 := hcl_ne0 z (hU_sub_cl hz)
      have ha_ne : g z⁻¹ - g 0 ≠ 0 :=
        norm_pos_iff.1 (lt_of_lt_of_le hδ_pos (hg_lb z⁻¹ (hinv_U z hz)))
      have h1 := hasFDerivAt_inv_real hz0
      have h2 : HasFDerivAt (fun ζ : ℂ ↦ g ζ - g 0) (fderiv ℝ g z⁻¹) z⁻¹ :=
        hdg.hasFDerivAt.sub_const (g 0)
      have h3 := hasFDerivAt_inv_real ha_ne
      have hcomp : HasFDerivAt (fun w : ℂ ↦ (g w⁻¹ - g 0)⁻¹) (D_expr z) z :=
        h3.comp z (h2.comp z h1)
      have hev : h =ᶠ[𝓝 z] (fun w : ℂ ↦ (g w⁻¹ - g 0)⁻¹) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with w hw
        exact hh_eq w hw
      exact (hcomp.congr_of_eventuallyEq hev).fderiv
    have hfd_hₙ_pt : ∀ k : ℕ, ∀ z ∈ U_M,
        fderiv ℝ (hₙ k) z =
          (mrWirtCLM (-((u_g (k + N₀) z⁻¹ - u_g (k + N₀) 0) ^ 2)⁻¹) 0).comp
            ((fderiv ℝ (u_g (k + N₀)) z⁻¹).comp (mrWirtCLM (-(z ^ 2)⁻¹) 0)) := by
      intro k z hz
      have hz0 : z ≠ 0 := hcl_ne0 z (hU_sub_cl hz)
      have haₙ_ne : u_g (k + N₀) z⁻¹ - u_g (k + N₀) 0 ≠ 0 :=
        norm_pos_iff.1 (by linarith [ha_lb k z⁻¹ (hinv_U z hz)])
      have h1 := hasFDerivAt_inv_real hz0
      have h2 : HasFDerivAt (fun ζ : ℂ ↦ u_g (k + N₀) ζ - u_g (k + N₀) 0)
          (fderiv ℝ (u_g (k + N₀)) z⁻¹) z⁻¹ :=
        (((hu_cd (k + N₀)).differentiable one_ne_zero z⁻¹).hasFDerivAt).sub_const _
      have h3 := hasFDerivAt_inv_real haₙ_ne
      exact (h3.comp z (h2.comp z h1)).fderiv
    -- Change of variables under inversion on `R ⊆ U_M`.
    have hcov : ∀ (R : Set ℂ), MeasurableSet R → R ⊆ U_M →
        ∀ (Ψ : ℂ → ℝ≥0∞),
          ∫⁻ z in R, Ψ z⁻¹ ∂volume ≤
            ENNReal.ofReal (M ^ 4) * ∫⁻ ζ in closedBall (0 : ℂ) 1, Ψ ζ ∂volume := by
      intro R hR_meas hR_sub Ψ
      set K : Set ℂ := (fun z : ℂ ↦ z⁻¹) '' R
      have hK_meas : MeasurableSet K := by
        have heq : K = (fun ζ : ℂ ↦ ζ⁻¹) ⁻¹' R := by
          ext ζ; constructor
          · rintro ⟨z, hz, rfl⟩; simpa using hz
          · intro hζ; exact ⟨ζ⁻¹, hζ, inv_inv ζ⟩
        rw [heq]
        exact measurable_inv hR_meas
      have hK_img : (fun ζ : ℂ ↦ ζ⁻¹) '' K = R := by
        ext z; constructor
        · rintro ⟨ζ, ⟨z', hz', rfl⟩, rfl⟩; simpa using hz'
        · intro hz; exact ⟨z⁻¹, ⟨z, hz, rfl⟩, inv_inv z⟩
      have hK_sub1' : K ⊆ closedBall (0 : ℂ) 1 := by
        rintro ζ ⟨z, hz, rfl⟩; exact hK_sub1 (hinv_U z (hR_sub hz))
      have hK_lbM : ∀ ζ ∈ K, M⁻¹ ≤ ‖ζ‖ := by
        rintro ζ ⟨z, hz, rfl⟩
        have hzM : ‖z‖ < M := mem_ball_zero_iff.1 (hR_sub hz).1
        have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 (hcl_ne0 z (hU_sub_cl (hR_sub hz)))
        rw [norm_inv]
        exact (inv_le_inv₀ (by linarith) hz_pos).2 hzM.le
      have hfd_inv : ∀ ζ ∈ K,
          HasFDerivWithinAt (fun w : ℂ ↦ w⁻¹) (mrWirtCLM (-(ζ ^ 2)⁻¹) 0) K ζ := by
        rintro ζ ⟨z, hz, rfl⟩
        exact (hasFDerivAt_inv_real
          (inv_ne_zero (hcl_ne0 z (hU_sub_cl (hR_sub hz))))).hasFDerivWithinAt
      have hJac := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure ℂ))
        hK_meas hfd_inv (fun _ _ _ _ heq ↦ inv_injective heq) (fun z ↦ Ψ z⁻¹)
      rw [hK_img] at hJac
      rw [hJac]
      calc ∫⁻ ζ in K,
              ENNReal.ofReal |(mrWirtCLM (-(ζ ^ 2)⁻¹) 0).det| * Ψ (ζ⁻¹)⁻¹ ∂volume
          = ∫⁻ ζ in K, ENNReal.ofReal (‖ζ‖ ^ 4)⁻¹ * Ψ ζ ∂volume := by
              refine setLIntegral_congr_fun hK_meas fun ζ _ ↦ ?_
              rw [inv_inv, b_det_wirtCLM, norm_zero, zero_pow two_ne_zero, sub_zero,
                abs_of_nonneg (sq_nonneg _), norm_neg, norm_inv, norm_pow, inv_pow,
                ← pow_mul]
        _ ≤ ∫⁻ ζ in K, ENNReal.ofReal (M ^ 4) * Ψ ζ ∂volume := by
              refine setLIntegral_mono_ae' hK_meas (Eventually.of_forall fun ζ hζ ↦ ?_)
              gcongr
              have hpow : (M⁻¹) ^ 4 ≤ ‖ζ‖ ^ 4 :=
                pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (hK_lbM ζ hζ) 4
              rw [inv_pow] at hpow
              calc (‖ζ‖ ^ 4)⁻¹ ≤ ((M ^ 4)⁻¹)⁻¹ :=
                    inv_anti₀ (inv_pos.2 (pow_pos (by linarith) 4)) hpow
                _ = M ^ 4 := inv_inv _
        _ = ENNReal.ofReal (M ^ 4) * ∫⁻ ζ in K, Ψ ζ ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (M ^ 4) * ∫⁻ ζ in closedBall (0 : ℂ) 1, Ψ ζ ∂volume := by
              gcongr
    refine isACLOn_of_tendstoUniformlyOn_contDiff (u := hₙ) (f := h) (D := fderiv ℝ h)
      hU_open ?_ ?_ ?_ ?_
    · -- `ContDiffOn ℝ 1 (hₙ k) U_M`
      intro k
      have hinv_cd : ContDiffOn ℝ 1 (fun z : ℂ ↦ z⁻¹) U_M :=
        ((contDiffOn_inv (𝕜 := ℂ) (n := (1 : ℕ∞))).restrict_scalars ℝ).mono
          fun z hz ↦ hcl_ne0 z (hU_sub_cl hz)
      have hnum_cd :
          ContDiffOn ℝ 1 (fun z : ℂ ↦ u_g (k + N₀) z⁻¹ - u_g (k + N₀) 0) U_M :=
        ((hu_cd (k + N₀)).comp_contDiffOn hinv_cd).sub contDiffOn_const
      refine ((contDiffOn_inv (𝕜 := ℂ) (n := (1 : ℕ∞))).restrict_scalars ℝ).comp
        hnum_cd fun z hz ↦ ?_
      have hlb := ha_lb k z⁻¹ (hinv_U z hz)
      exact norm_pos_iff.1 (by linarith)
    · -- Uniform convergence `hₙ k → h` on closed rectangles `R ⊆ U_M`.
      intro a₁ b₁ a₂ b₂ _ _ hrect
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      set η : ℝ := ε * δ ^ 2 / 8
      have hη_pos : 0 < η := by positivity
      have hunif_η := Metric.tendstoUniformlyOn_iff.1 (hu_unif 1) η hη_pos
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hunif_η
      rw [eventually_atTop]
      refine ⟨N₁, fun k hk z hz ↦ ?_⟩
      have hzU : z ∈ U_M := hrect hz
      have hζ : z⁻¹ ∈ K_M := hinv_U z hzU
      have hz0 : z ≠ 0 := hcl_ne0 z (hU_sub_cl hzU)
      rw [hh_eq z hz0, dist_eq_norm]
      set a : ℂ := g z⁻¹ - g 0
      set aₙ : ℂ := u_g (k + N₀) z⁻¹ - u_g (k + N₀) 0
      have ha_ne : a ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hδ_pos (hg_lb z⁻¹ hζ))
      have haₙ_ne : aₙ ≠ 0 := norm_pos_iff.1 (by linarith [ha_lb k z⁻¹ hζ])
      have hdiff_id : a⁻¹ - aₙ⁻¹ = (aₙ - a) / (a * aₙ) := by
        field_simp [ha_ne, haₙ_ne]
      have hnum_lt : ‖aₙ - a‖ < 2 * η := by
        have h1 : ‖u_g (k + N₀) z⁻¹ - g z⁻¹‖ < η := by
          have := hN₁ (k + N₀) (hk.trans (Nat.le_add_right k N₀)) z⁻¹ (hK_sub1 hζ)
          rwa [dist_comm, dist_eq_norm] at this
        have h2 : ‖u_g (k + N₀) 0 - g 0‖ < η := by
          have := hN₁ (k + N₀) (hk.trans (Nat.le_add_right k N₀)) 0
            (mem_closedBall_self zero_le_one)
          rwa [dist_comm, dist_eq_norm] at this
        calc ‖aₙ - a‖
            = ‖(u_g (k + N₀) z⁻¹ - g z⁻¹) - (u_g (k + N₀) 0 - g 0)‖ := by
                simp only [aₙ, a]; ring_nf
          _ ≤ ‖u_g (k + N₀) z⁻¹ - g z⁻¹‖ + ‖u_g (k + N₀) 0 - g 0‖ :=
              norm_sub_le _ _
          _ < 2 * η := by linarith
      have hden_ge : δ ^ 2 / 2 ≤ ‖a * aₙ‖ := by
        rw [norm_mul]
        have h1 : δ ≤ ‖a‖ := hg_lb z⁻¹ hζ
        have h2 : δ / 2 ≤ ‖aₙ‖ := ha_lb k z⁻¹ hζ
        nlinarith
      change ‖a⁻¹ - aₙ⁻¹‖ < ε
      rw [hdiff_id, norm_div]
      calc ‖aₙ - a‖ / ‖a * aₙ‖
          < (2 * η) / (δ ^ 2 / 2) := by
            have h1 : ‖aₙ - a‖ / ‖a * aₙ‖ ≤ ‖aₙ - a‖ / (δ ^ 2 / 2) :=
              div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden_ge
            exact h1.trans_lt (div_lt_div_of_pos_right hnum_lt (by positivity))
        _ = ε / 2 := by dsimp [η]; field_simp [hδ_pos.ne']; ring
        _ < ε := half_lt_self hε
    · -- `IntegrableOn (fderiv ℝ h) R volume` for every closed rectangle `R ⊆ U_M`.
      intro a₁ b₁ a₂ b₂ _ _ hrect
      set R : Set ℂ := closedComplexRect a₁ b₁ a₂ b₂
      have hR_meas : MeasurableSet R :=
        (isCompact_closedComplexRect a₁ b₁ a₂ b₂).measurableSet
      refine ⟨(measurable_fderiv ℝ h).aestronglyMeasurable.restrict, ?_⟩
      change ∫⁻ z in R, ‖fderiv ℝ h z‖ₑ ∂volume < ⊤
      have hle_D : ∫⁻ z in R, ‖fderiv ℝ h z‖ₑ ∂volume ≤
          ENNReal.ofReal ((δ ^ 2)⁻¹ * (4 : ℝ)⁻¹) *
            ∫⁻ z in R, ‖fderiv ℝ g z⁻¹‖ₑ ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        rw [ae_restrict_iff' hR_meas]
        filter_upwards [hdiff_inv_ae] with z hdg hzR
        have hzU : z ∈ U_M := hrect hzR
        rw [hfd_h_pt z hzU hdg]
        have hnorm_le :
            ‖D_expr z‖ ≤ (δ ^ 2)⁻¹ * (4 : ℝ)⁻¹ * ‖fderiv ℝ g z⁻¹‖ := by
          have hA : ‖mrWirtCLM (-((g z⁻¹ - g 0) ^ 2)⁻¹) 0‖ ≤ (δ ^ 2)⁻¹ := by
            calc ‖mrWirtCLM (-((g z⁻¹ - g 0) ^ 2)⁻¹) 0‖
                ≤ ‖-((g z⁻¹ - g 0) ^ 2)⁻¹‖ + ‖(0 : ℂ)‖ := mr_norm_wirtCLM_le _ 0
              _ = (‖g z⁻¹ - g 0‖ ^ 2)⁻¹ := by simp [norm_inv, norm_pow]
              _ ≤ (δ ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hδ_pos)
                  (pow_le_pow_left₀ hδ_pos.le (hg_lb z⁻¹ (hinv_U z hzU)) 2)
          have hC : ‖mrWirtCLM (-(z ^ 2)⁻¹) 0‖ ≤ (4 : ℝ)⁻¹ := by
            have hz2 : 2 < ‖z‖ := by
              simpa [mem_compl_iff, mem_closedBall_zero_iff] using hzU.2
            calc ‖mrWirtCLM (-(z ^ 2)⁻¹) 0‖
                ≤ ‖-(z ^ 2)⁻¹‖ + ‖(0 : ℂ)‖ := mr_norm_wirtCLM_le _ 0
              _ = (‖z‖ ^ 2)⁻¹ := by simp [norm_inv, norm_pow]
              _ ≤ (2 ^ 2)⁻¹ :=
                  inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hz2.le 2)
              _ = (4 : ℝ)⁻¹ := by norm_num
          calc ‖D_expr z‖
              ≤ ‖mrWirtCLM (-((g z⁻¹ - g 0) ^ 2)⁻¹) 0‖ *
                  ‖(fderiv ℝ g z⁻¹).comp (mrWirtCLM (-(z ^ 2)⁻¹) 0)‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖mrWirtCLM (-((g z⁻¹ - g 0) ^ 2)⁻¹) 0‖ *
                  (‖fderiv ℝ g z⁻¹‖ * ‖mrWirtCLM (-(z ^ 2)⁻¹) 0‖) := by
                gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (δ ^ 2)⁻¹ * (‖fderiv ℝ g z⁻¹‖ * (4 : ℝ)⁻¹) := by
                gcongr
            _ = (δ ^ 2)⁻¹ * (4 : ℝ)⁻¹ * ‖fderiv ℝ g z⁻¹‖ := by ring
        calc ‖D_expr z‖ₑ
            = ENNReal.ofReal ‖D_expr z‖ := (ofReal_norm _).symm
          _ ≤ ENNReal.ofReal ((δ ^ 2)⁻¹ * (4 : ℝ)⁻¹ * ‖fderiv ℝ g z⁻¹‖) :=
              ENNReal.ofReal_le_ofReal hnorm_le
          _ = ENNReal.ofReal ((δ ^ 2)⁻¹ * (4 : ℝ)⁻¹) * ‖fderiv ℝ g z⁻¹‖ₑ := by
              rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
      calc ∫⁻ z in R, ‖fderiv ℝ h z‖ₑ ∂volume
          ≤ ENNReal.ofReal ((δ ^ 2)⁻¹ * (4 : ℝ)⁻¹) *
              ∫⁻ z in R, ‖fderiv ℝ g z⁻¹‖ₑ ∂volume := hle_D
        _ ≤ ENNReal.ofReal ((δ ^ 2)⁻¹ * (4 : ℝ)⁻¹) *
              (ENNReal.ofReal (M ^ 4) *
                ∫⁻ ζ in closedBall (0 : ℂ) 1, ‖fderiv ℝ g ζ‖ₑ ∂volume) := by
            gcongr; exact hcov R hR_meas hrect (fun ζ ↦ ‖fderiv ℝ g ζ‖ₑ)
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIg_lt)
    · -- `L¹(R)` derivative convergence `fderiv ℝ (hₙ k) → fderiv ℝ h`.
      intro a₁ b₁ a₂ b₂ _ _ hrect
      set R : Set ℂ := closedComplexRect a₁ b₁ a₂ b₂
      have hR_meas : MeasurableSet R :=
        (isCompact_closedComplexRect a₁ b₁ a₂ b₂).measurableSet
      rw [ENNReal.tendsto_atTop_zero]
      intro ε_e hε_e
      by_cases htop : ε_e = ⊤
      · subst htop; exact ⟨0, fun _ _ ↦ le_top⟩
      let ε : ℝ := ε_e.toReal
      have hε_pos : 0 < ε := ENNReal.toReal_pos hε_e.ne' htop
      have hε_eq : ENNReal.ofReal ε = ε_e := ENNReal.ofReal_toReal htop
      let C₁ : ℝ := (δ ^ 2)⁻¹
      let C₂ : ℝ := 2 * (2 * M_g + δ) / δ ^ 4
      have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
      have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
      let I_g : ℝ≥0∞ :=
        ∫⁻ ζ in closedBall (0 : ℂ) 1, ‖fderiv ℝ g ζ‖ₑ ∂volume
      have hIg_ne : I_g ≠ ⊤ := hIg_lt.ne
      let η : ℝ := ε / (2 * (C₂ * M ^ 4 * (I_g.toReal + 1) + 1))
      have hη_pos : 0 < η := by
        dsimp [η]
        have h1 : 0 ≤ I_g.toReal := ENNReal.toReal_nonneg
        have h2 : 0 < M ^ 4 := pow_pos (by linarith) 4
        have h3 : 0 < C₂ * M ^ 4 * (I_g.toReal + 1) + 1 := by positivity
        exact div_pos hε_pos (by positivity)
      let γ : ℝ := ε / (2 * (C₁ * M ^ 4 + 1))
      have hγ_pos : 0 < γ := by
        dsimp [γ]
        have h2 : 0 < M ^ 4 := pow_pos (by linarith) 4
        have h3 : 0 < C₁ * M ^ 4 + 1 := by positivity
        exact div_pos hε_pos (by positivity)
      have hunif_η := Metric.tendstoUniformlyOn_iff.1 (hu_unif 1) η hη_pos
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hunif_η
      obtain ⟨N₂, hN₂⟩ := (ENNReal.tendsto_atTop_zero.1 (hu_L1 1))
        (ENNReal.ofReal γ) (ENNReal.ofReal_pos.2 hγ_pos)
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have hk1 : N₁ ≤ k + N₀ :=
        (le_max_left N₁ N₂).trans (hk.trans (Nat.le_add_right k N₀))
      have hk2 : N₂ ≤ k + N₀ :=
        (le_max_right N₁ N₂).trans (hk.trans (Nat.le_add_right k N₀))
      have hpt_ae : ∀ᵐ z : ℂ ∂volume.restrict R,
          ‖fderiv ℝ (hₙ k) z - fderiv ℝ h z‖ₑ ≤
            ENNReal.ofReal C₁ *
                ‖fderiv ℝ (u_g (k + N₀)) z⁻¹ - fderiv ℝ g z⁻¹‖ₑ +
              ENNReal.ofReal (C₂ * η) * ‖fderiv ℝ g z⁻¹‖ₑ := by
        rw [ae_restrict_iff' hR_meas]
        filter_upwards [hdiff_inv_ae] with z hdg hzR
        have hzU : z ∈ U_M := hrect hzR
        have hζ : z⁻¹ ∈ K_M := hinv_U z hzU
        rw [hfd_h_pt z hzU hdg, hfd_hₙ_pt k z hzU]
        set a : ℂ := g z⁻¹ - g 0
        set aₙ : ℂ := u_g (k + N₀) z⁻¹ - u_g (k + N₀) 0
        have ha_ne : a ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hδ_pos (hg_lb z⁻¹ hζ))
        have haₙ_ne : aₙ ≠ 0 := norm_pos_iff.1 (by linarith [ha_lb k z⁻¹ hζ])
        let Aₙ : ℂ →L[ℝ] ℂ := mrWirtCLM (-(aₙ ^ 2)⁻¹) 0
        let A : ℂ →L[ℝ] ℂ := mrWirtCLM (-(a ^ 2)⁻¹) 0
        let Bₙ : ℂ →L[ℝ] ℂ := fderiv ℝ (u_g (k + N₀)) z⁻¹
        let B : ℂ →L[ℝ] ℂ := fderiv ℝ g z⁻¹
        let C : ℂ →L[ℝ] ℂ := mrWirtCLM (-(z ^ 2)⁻¹) 0
        have hsplit : Aₙ.comp (Bₙ.comp C) - A.comp (B.comp C) =
            Aₙ.comp ((Bₙ - B).comp C) + (Aₙ - A).comp (B.comp C) := by
          ext v
          simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
          abel
        have hC_le : ‖C‖ ≤ (4 : ℝ)⁻¹ := by
          have hz2 : 2 < ‖z‖ := by
            simpa [mem_compl_iff, mem_closedBall_zero_iff] using hzU.2
          calc ‖C‖ ≤ ‖-(z ^ 2)⁻¹‖ + ‖(0 : ℂ)‖ := mr_norm_wirtCLM_le _ 0
            _ = (‖z‖ ^ 2)⁻¹ := by simp [norm_inv, norm_pow]
            _ ≤ (2 ^ 2)⁻¹ :=
                inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hz2.le 2)
            _ = (4 : ℝ)⁻¹ := by norm_num
        have hAₙ_le : ‖Aₙ‖ ≤ 4 * (δ ^ 2)⁻¹ := by
          have hlb : δ / 2 ≤ ‖aₙ‖ := ha_lb k z⁻¹ hζ
          calc ‖Aₙ‖ ≤ ‖-(aₙ ^ 2)⁻¹‖ + ‖(0 : ℂ)‖ := mr_norm_wirtCLM_le _ 0
            _ = (‖aₙ‖ ^ 2)⁻¹ := by simp [norm_inv, norm_pow]
            _ ≤ ((δ / 2) ^ 2)⁻¹ :=
                inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hlb 2)
            _ = 4 * (δ ^ 2)⁻¹ := by field_simp [hδ_pos.ne']; norm_num
        have hdiff_a : ‖aₙ - a‖ ≤ 2 * η := by
          have h1 : ‖u_g (k + N₀) z⁻¹ - g z⁻¹‖ < η := by
            have := hN₁ (k + N₀) hk1 z⁻¹ (hK_sub1 hζ)
            rwa [dist_comm, dist_eq_norm] at this
          have h2 : ‖u_g (k + N₀) 0 - g 0‖ < η := by
            have := hN₁ (k + N₀) hk1 0 (mem_closedBall_self zero_le_one)
            rwa [dist_comm, dist_eq_norm] at this
          calc ‖aₙ - a‖
              = ‖(u_g (k + N₀) z⁻¹ - g z⁻¹) - (u_g (k + N₀) 0 - g 0)‖ := by
                  simp only [aₙ, a]; ring_nf
            _ ≤ ‖u_g (k + N₀) z⁻¹ - g z⁻¹‖ + ‖u_g (k + N₀) 0 - g 0‖ :=
                norm_sub_le _ _
            _ ≤ 2 * η := by linarith
        have hA_diff_le : ‖Aₙ - A‖ ≤ 4 * C₂ * η := by
          have hsub_clm : Aₙ - A = mrWirtCLM (-(aₙ ^ 2)⁻¹ - -(a ^ 2)⁻¹) 0 := by
            ext v; simp [Aₙ, A, mr_wirtCLM_apply]; ring
          have hcoeff_id : -(aₙ ^ 2)⁻¹ - -(a ^ 2)⁻¹ =
              (aₙ - a) * (aₙ + a) / (a ^ 2 * aₙ ^ 2) := by
            field_simp [ha_ne, haₙ_ne]; ring
          have hsum_le : ‖aₙ + a‖ ≤ 2 * M_g + δ := by
            have h1 : ‖aₙ‖ ≤ M_g + δ := ha_ub k z⁻¹ hζ
            have h2 : ‖a‖ ≤ M_g := hg_ub z⁻¹ hζ
            calc ‖aₙ + a‖ ≤ ‖aₙ‖ + ‖a‖ := norm_add_le _ _
              _ ≤ 2 * M_g + δ := by linarith
          have hden_ge : δ ^ 4 / 4 ≤ ‖a ^ 2 * aₙ ^ 2‖ := by
            rw [norm_mul, norm_pow, norm_pow]
            have h1 : δ ^ 2 ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ hδ_pos.le (hg_lb z⁻¹ hζ) 2
            have h2 : (δ / 2) ^ 2 ≤ ‖aₙ‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) (ha_lb k z⁻¹ hζ) 2
            have hmul : δ ^ 2 * (δ / 2) ^ 2 ≤ ‖a‖ ^ 2 * ‖aₙ‖ ^ 2 :=
              mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
            linarith
          calc ‖Aₙ - A‖
              = ‖mrWirtCLM (-(aₙ ^ 2)⁻¹ - -(a ^ 2)⁻¹) 0‖ := by rw [hsub_clm]
            _ ≤ ‖-(aₙ ^ 2)⁻¹ - -(a ^ 2)⁻¹‖ + ‖(0 : ℂ)‖ :=
                mr_norm_wirtCLM_le _ 0
            _ = ‖aₙ - a‖ * ‖aₙ + a‖ / ‖a ^ 2 * aₙ ^ 2‖ := by
                rw [hcoeff_id, norm_div, norm_mul, norm_zero, add_zero]
            _ ≤ (2 * η) * (2 * M_g + δ) / (δ ^ 4 / 4) := by
                have hnum : ‖aₙ - a‖ * ‖aₙ + a‖ ≤ (2 * η) * (2 * M_g + δ) :=
                  mul_le_mul hdiff_a hsum_le (norm_nonneg _) (by positivity)
                calc ‖aₙ - a‖ * ‖aₙ + a‖ / ‖a ^ 2 * aₙ ^ 2‖
                    ≤ ‖aₙ - a‖ * ‖aₙ + a‖ / (δ ^ 4 / 4) :=
                      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
                  _ ≤ (2 * η) * (2 * M_g + δ) / (δ ^ 4 / 4) :=
                      div_le_div_of_nonneg_right hnum (by positivity)
            _ = 4 * C₂ * η := by dsimp [C₂]; field_simp [hδ_pos.ne']
        have hnorm_total : ‖Aₙ.comp (Bₙ.comp C) - A.comp (B.comp C)‖ ≤
            C₁ * ‖Bₙ - B‖ + C₂ * η * ‖B‖ := by
          rw [hsplit]
          have ht1 : ‖Aₙ.comp ((Bₙ - B).comp C)‖ ≤ C₁ * ‖Bₙ - B‖ := by
            calc ‖Aₙ.comp ((Bₙ - B).comp C)‖
                ≤ ‖Aₙ‖ * ‖(Bₙ - B).comp C‖ := ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ ‖Aₙ‖ * (‖Bₙ - B‖ * ‖C‖) := by
                  gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ (4 * (δ ^ 2)⁻¹) * (‖Bₙ - B‖ * (4 : ℝ)⁻¹) := by gcongr
              _ = C₁ * ‖Bₙ - B‖ := by dsimp [C₁]; ring
          have ht2 : ‖(Aₙ - A).comp (B.comp C)‖ ≤ C₂ * η * ‖B‖ := by
            calc ‖(Aₙ - A).comp (B.comp C)‖
                ≤ ‖Aₙ - A‖ * ‖B.comp C‖ := ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ ‖Aₙ - A‖ * (‖B‖ * ‖C‖) := by
                  gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ (4 * C₂ * η) * (‖B‖ * (4 : ℝ)⁻¹) := by gcongr
              _ = C₂ * η * ‖B‖ := by ring
          exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
        change ‖Aₙ.comp (Bₙ.comp C) - A.comp (B.comp C)‖ₑ ≤
            ENNReal.ofReal C₁ * ‖Bₙ - B‖ₑ + ENNReal.ofReal (C₂ * η) * ‖B‖ₑ
        calc ‖Aₙ.comp (Bₙ.comp C) - A.comp (B.comp C)‖ₑ
            = ENNReal.ofReal ‖Aₙ.comp (Bₙ.comp C) - A.comp (B.comp C)‖ :=
              (ofReal_norm _).symm
          _ ≤ ENNReal.ofReal (C₁ * ‖Bₙ - B‖ + C₂ * η * ‖B‖) :=
              ENNReal.ofReal_le_ofReal hnorm_total
          _ = ENNReal.ofReal C₁ * ‖Bₙ - B‖ₑ +
                ENNReal.ofReal (C₂ * η) * ‖B‖ₑ := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul hC₁_pos.le, ENNReal.ofReal_mul (by positivity),
                ofReal_norm, ofReal_norm]
      have hterm1 : ENNReal.ofReal C₁ *
          ∫⁻ z in R,
            ‖fderiv ℝ (u_g (k + N₀)) z⁻¹ - fderiv ℝ g z⁻¹‖ₑ ∂volume ≤
          ENNReal.ofReal (ε / 2) := by
        have hL1_le := hN₂ (k + N₀) hk2
        calc ENNReal.ofReal C₁ *
              ∫⁻ z in R,
                ‖fderiv ℝ (u_g (k + N₀)) z⁻¹ - fderiv ℝ g z⁻¹‖ₑ ∂volume
            ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (M ^ 4) *
                ∫⁻ ζ in closedBall (0 : ℂ) 1,
                  ‖fderiv ℝ (u_g (k + N₀)) ζ - fderiv ℝ g ζ‖ₑ ∂volume) := by
              gcongr
              exact hcov R hR_meas hrect
                (fun ζ ↦ ‖fderiv ℝ (u_g (k + N₀)) ζ - fderiv ℝ g ζ‖ₑ)
          _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (M ^ 4) * ENNReal.ofReal γ) := by
              gcongr
          _ = ENNReal.ofReal (C₁ * M ^ 4 * γ) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁_pos.le,
                ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal (ε / 2) := by
              refine ENNReal.ofReal_le_ofReal ?_
              dsimp [γ]
              have hM4_pos : 0 < M ^ 4 := pow_pos (by linarith) 4
              have hden : 0 < C₁ * M ^ 4 + 1 := by positivity
              have hle1 : C₁ * M ^ 4 ≤ C₁ * M ^ 4 + 1 := le_add_of_nonneg_right zero_le_one
              calc C₁ * M ^ 4 * (ε / (2 * (C₁ * M ^ 4 + 1)))
                  = (ε / 2) * (C₁ * M ^ 4 / (C₁ * M ^ 4 + 1)) := by
                    field_simp [hden.ne']
                _ ≤ (ε / 2) * 1 := by
                    gcongr; exact (div_le_one hden).2 hle1
                _ = ε / 2 := mul_one _
      have hterm2 :
          ENNReal.ofReal (C₂ * η) * ∫⁻ z in R, ‖fderiv ℝ g z⁻¹‖ₑ ∂volume ≤
          ENNReal.ofReal (ε / 2) := by
        calc ENNReal.ofReal (C₂ * η) * ∫⁻ z in R, ‖fderiv ℝ g z⁻¹‖ₑ ∂volume
            ≤ ENNReal.ofReal (C₂ * η) * (ENNReal.ofReal (M ^ 4) * I_g) := by
              gcongr; exact hcov R hR_meas hrect (fun ζ ↦ ‖fderiv ℝ g ζ‖ₑ)
          _ = ENNReal.ofReal (C₂ * η * M ^ 4 * I_g.toReal) := by
              conv_lhs => rw [← ENNReal.ofReal_toReal hIg_ne]
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal (ε / 2) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hM4_pos : 0 < M ^ 4 := pow_pos (by linarith) 4
              have hIg_nn : 0 ≤ I_g.toReal := ENNReal.toReal_nonneg
              have hden : 0 < C₂ * M ^ 4 * (I_g.toReal + 1) + 1 := by positivity
              have hnum_le : C₂ * M ^ 4 * I_g.toReal ≤
                  C₂ * M ^ 4 * (I_g.toReal + 1) + 1 := by nlinarith
              dsimp [η]
              calc C₂ * (ε / (2 * (C₂ * M ^ 4 * (I_g.toReal + 1) + 1))) *
                      M ^ 4 * I_g.toReal
                  = (ε / 2) * (C₂ * M ^ 4 * I_g.toReal /
                      (C₂ * M ^ 4 * (I_g.toReal + 1) + 1)) := by
                    field_simp [hden.ne']
                _ ≤ (ε / 2) * 1 := by
                    gcongr; exact (div_le_one hden).2 hnum_le
                _ = ε / 2 := mul_one _
      have hmeas1 : AEMeasurable
          (fun z : ℂ ↦ ENNReal.ofReal C₁ *
            ‖fderiv ℝ (u_g (k + N₀)) z⁻¹ - fderiv ℝ g z⁻¹‖ₑ)
          (volume.restrict R) :=
        ((((measurable_fderiv ℝ (u_g (k + N₀))).comp measurable_inv).sub
          ((measurable_fderiv ℝ g).comp measurable_inv)).eNorm.const_mul
            _).aemeasurable.restrict
      calc ∫⁻ z in R, ‖fderiv ℝ (hₙ k) z - fderiv ℝ h z‖ₑ ∂volume
          ≤ ∫⁻ z in R, (ENNReal.ofReal C₁ *
                ‖fderiv ℝ (u_g (k + N₀)) z⁻¹ - fderiv ℝ g z⁻¹‖ₑ +
              ENNReal.ofReal (C₂ * η) * ‖fderiv ℝ g z⁻¹‖ₑ) ∂volume :=
            lintegral_mono_ae hpt_ae
        _ = ENNReal.ofReal C₁ *
              ∫⁻ z in R,
                ‖fderiv ℝ (u_g (k + N₀)) z⁻¹ - fderiv ℝ g z⁻¹‖ₑ ∂volume +
            ENNReal.ofReal (C₂ * η) * ∫⁻ z in R, ‖fderiv ℝ g z⁻¹‖ₑ ∂volume := by
            rw [lintegral_add_left' hmeas1,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hterm1 hterm2
        _ = ε_e := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, hε_eq]
  intro a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedComplexRect a₁ b₁ a₂ b₂).isBounded.subset_ball (0 : ℂ)
  set M : ℝ := max M₀ 3
  have hsub :
      closedComplexRect a₁ b₁ a₂ b₂ ⊆ ball (0 : ℂ) M ∩ (closedBall (0 : ℂ) 2)ᶜ :=
    subset_inter (hM₀.trans (ball_subset_ball (le_max_left _ _))) hrect
  exact hacl_annulus M (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    a₁ b₁ a₂ b₂ ha₁ ha₂ hsub

/-- Outer Beltrami decomposition step: for any global `k`-Beltrami coefficient `μ`, there exists
a planar homeomorphism `h : ℂ ≃ₜ ℂ` which is holomorphic with nonvanishing derivative on
`ball 0 2`, ACL on `(closedBall 0 2)ᶜ`, and satisfies `ℝ`-differentiability,
`0 < complexJacobian h`, and `planarWirtingerDerivBar h = μ * planarWirtingerDeriv h` a.e. on
`(closedBall 0 2)ᶜ`. -/
theorem exists_outer_beltrami_inversion {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ) :
    ∃ h : ℂ ≃ₜ ℂ,
      DifferentiableOn ℂ h (ball (0 : ℂ) 2) ∧
      (∀ z ∈ ball (0 : ℂ) 2, deriv h z ≠ 0) ∧
      IsACLOn (closedBall (0 : ℂ) 2)ᶜ h ∧
      ∀ᵐ z : ℂ ∂volume.restrict (closedBall (0 : ℂ) 2)ᶜ,
        DifferentiableAt ℝ h z ∧ 0 < complexJacobian h z ∧
          planarWirtingerDerivBar h z = μ z * planarWirtingerDeriv h z := by
  let μ_out : ℂ → ℂ := (ball (0 : ℂ) 2)ᶜ.indicator μ
  let ν₁ : ℂ → ℂ := antipodalBeltramiPushforward μ_out
  have hν₁_tsupp : tsupport ν₁ ⊆ closedBall (0 : ℂ) (1 / 2) := by
    refine closure_minimal (fun ζ hζ ↦ ?_) isClosed_closedBall
    by_contra hnot
    have hgt : (1 / 2 : ℝ) < ‖ζ‖ := by
      simpa [mem_closedBall_zero_iff] using hnot
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
    have hinv_lt : ‖ζ⁻¹‖ < 2 := by
      rw [norm_inv]
      exact (inv_lt_comm₀ (norm_pos_iff.2 hζ0) two_pos).2 (by linarith)
    have hmem_ball : ζ⁻¹ ∈ ball (0 : ℂ) 2 := by rwa [mem_ball_zero_iff]
    have hzero : ν₁ ζ = 0 := by
      dsimp [ν₁, μ_out]
      rw [antipodalBeltramiPushforward_of_ne_zero _ hζ0,
        indicator_of_notMem (by simp [hmem_ball]), zero_mul]
    exact hζ hzero
  have hν₁_coeff : IsCompactBeltramiCoeff k ν₁ := by
    refine ⟨hμ.isBeltramiCoeff, ?_, ?_, ?_⟩
    · have hμ_out_meas : AEStronglyMeasurable μ_out volume :=
        hμ.aestronglyMeasurable.indicator isOpen_ball.isClosed_compl.measurableSet
      have hcomp_meas : AEStronglyMeasurable (fun ζ : ℂ ↦ μ_out ζ⁻¹) volume :=
        hμ_out_meas.comp_quasiMeasurePreserving quasiMeasurePreserving_inv
      have hphase_meas : AEStronglyMeasurable (fun ζ : ℂ ↦ ζ ^ 2 / conj (ζ ^ 2)) volume :=
        ((measurable_id.pow_const 2).div
          (conjCLE.continuous.measurable.comp (measurable_id.pow_const 2))).aestronglyMeasurable
      have hν₁_eq : ν₁ = ({(0 : ℂ)}ᶜ : Set ℂ).indicator
          (fun ζ : ℂ ↦ μ_out ζ⁻¹ * (ζ ^ 2 / conj (ζ ^ 2))) := by
        ext ζ
        by_cases hζ : ζ = 0
        · simp [ν₁, hζ]
        · simp [ν₁, hζ]
      rw [hν₁_eq]
      exact (hcomp_meas.mul hphase_meas).indicator isOpen_compl_singleton.measurableSet
    · exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) (1 / 2))
        (isClosed_tsupport ν₁) hν₁_tsupp
    · filter_upwards [quasiMeasurePreserving_inv.ae hμ.ae_norm_le] with ζ hζ_le
      by_cases hζ0 : ζ = 0
      · simp [ν₁, hζ0, hμ.isBeltramiCoeff.nonneg]
      · dsimp [ν₁]
        rw [norm_antipodalBeltramiPushforward μ_out hζ0]
        by_cases hmem : ζ⁻¹ ∈ (ball (0 : ℂ) 2)ᶜ
        · simpa [μ_out, hmem] using hζ_le
        · simp [μ_out, hmem, hμ.isBeltramiCoeff.nonneg]
  obtain ⟨g, hg_sol, _, _, _, u_g, hu_cd, hu_unif, hu_L1⟩ :=
    exists_compactBeltrami_solution_with_area hν₁_coeff
  let h_toFun : ℂ → ℂ := fun z ↦ if z = 0 then 0 else (g z⁻¹ - g 0)⁻¹
  let h_invFun : ℂ → ℂ := fun w ↦ if w = 0 then 0 else (g.symm (w⁻¹ + g 0))⁻¹
  have h_left : Function.LeftInverse h_invFun h_toFun := by
    intro z
    by_cases hz : z = 0
    · simp [h_toFun, h_invFun, hz]
    · have hden : g z⁻¹ - g 0 ≠ 0 := sub_ne_zero.2 fun h ↦ inv_ne_zero hz (g.injective h)
      have hne : (g z⁻¹ - g 0)⁻¹ ≠ 0 := inv_ne_zero hden
      simp [h_toFun, h_invFun, hz, hne]
  have h_right : Function.RightInverse h_invFun h_toFun := by
    intro w
    by_cases hw : w = 0
    · simp [h_toFun, h_invFun, hw]
    · have hne_g : g.symm (w⁻¹ + g 0) ≠ 0 := by
        intro heq
        have h1 : w⁻¹ + g 0 = g 0 := by
          simpa using congrArg g heq
        have h2 : w⁻¹ = 0 := by
          simpa using congrArg (fun u : ℂ ↦ u - g 0) h1
        exact inv_ne_zero hw h2
      have hne : (g.symm (w⁻¹ + g 0))⁻¹ ≠ 0 := inv_ne_zero hne_g
      simp [h_toFun, h_invFun, hw, hne]
  have h_cont_to : Continuous h_toFun := continuous_inv_conjugate_of_homeomorph g
  have h_cont_inv : Continuous h_invFun := by
    let e₂ : ℂ ≃ₜ ℂ := (Homeomorph.addRight (g 0)).trans g.symm
    have heq : h_invFun = fun w : ℂ ↦ if w = 0 then 0 else (e₂ w⁻¹ - e₂ 0)⁻¹ := by
      ext w
      by_cases hw : w = 0
      · simp [h_invFun, hw]
      · simp [h_invFun, e₂, hw]
    rw [heq]
    exact continuous_inv_conjugate_of_homeomorph e₂
  let h : ℂ ≃ₜ ℂ :=
    { toFun := h_toFun
      invFun := h_invFun
      left_inv := h_left
      right_inv := h_right
      continuous_toFun := h_cont_to
      continuous_invFun := h_cont_inv }
  have hh_eq : ∀ z : ℂ, z ≠ 0 → h z = (g z⁻¹ - g 0)⁻¹ := fun z hz ↦ by
    change (if z = 0 then 0 else (g z⁻¹ - g 0)⁻¹) = _
    simp [hz]
  have hh_holo : DifferentiableOn ℂ h (ball (0 : ℂ) 2) := by
    rw [← differentiableOn_compl_singleton_and_continuousAt_iff (isOpen_ball.mem_nhds
      (mem_ball_self two_pos))]
    refine ⟨?_, h.continuous.continuousAt⟩
    intro z hz
    have hz_ball : z ∈ ball (0 : ℂ) 2 := hz.1
    have hz0 : z ≠ 0 := hz.2
    have hnorm_lt : ‖z‖ < 2 := mem_ball_zero_iff.1 hz_ball
    have hinv_gt : (1 / 2 : ℝ) < ‖z⁻¹‖ := by
      rw [norm_inv]
      exact (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) (norm_pos_iff.2 hz0)).2
        (by norm_num; linarith)
    have hinv_out : z⁻¹ ∈ (tsupport ν₁)ᶜ := fun hmem ↦ by
      have hle : ‖z⁻¹‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 (hν₁_tsupp hmem)
      linarith
    have hg_diffC : DifferentiableAt ℂ g z⁻¹ :=
      hg_sol.differentiableOn_compl_tsupport.differentiableAt
        ((isClosed_tsupport ν₁).isOpen_compl.mem_nhds hinv_out)
    have hden_ne : g z⁻¹ - g 0 ≠ 0 :=
      sub_ne_zero.2 fun heq ↦ inv_ne_zero hz0 (g.injective heq)
    have hcomp_diffC : DifferentiableAt ℂ (fun w : ℂ ↦ (g w⁻¹ - g 0)⁻¹) z :=
      ((hg_diffC.comp z (differentiableAt_inv hz0)).sub (differentiableAt_const (g 0))).inv hden_ne
    have hev : h =ᶠ[𝓝 z] (fun w : ℂ ↦ (g w⁻¹ - g 0)⁻¹) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with w hw
      exact hh_eq w hw
    exact (hcomp_diffC.congr_of_eventuallyEq hev).differentiableWithinAt
  have hh_ne : ∀ z ∈ ball (0 : ℂ) 2, deriv h z ≠ 0 := fun z hz ↦
    TauCeti.deriv_ne_zero_of_injOn hh_holo isOpen_ball h.injective.injOn hz
  have hg_diff : ∀ᵐ ζ : ℂ ∂volume, DifferentiableAt ℝ g ζ := by
    simpa using hg_sol.isQuasiconformalHomeomorphOn.ae_differentiableAt
  have hg_J : ∀ᵐ ζ : ℂ ∂volume, 0 < complexJacobian g ζ := by
    simpa using hg_sol.isQuasiconformalHomeomorphOn.ae_complexJacobian_pos
  have hh_acl : IsACLOn (closedBall (0 : ℂ) 2)ᶜ h :=
    isACLOn_compl_closedBall_of_inv_approx hh_eq
      hg_sol.isQuasiconformalHomeomorphOn.locallyIntegrableOn
      hg_diff hu_cd hu_unif hu_L1
  have hh_out : ∀ᵐ z : ℂ ∂volume.restrict (closedBall (0 : ℂ) 2)ᶜ,
      DifferentiableAt ℝ h z ∧ 0 < complexJacobian h z ∧
        planarWirtingerDerivBar h z = μ z * planarWirtingerDeriv h z := by
    have hg_all : ∀ᵐ ζ : ℂ ∂volume,
        DifferentiableAt ℝ g ζ ∧ 0 < complexJacobian g ζ ∧
          planarWirtingerDerivBar g ζ = ν₁ ζ * planarWirtingerDeriv g ζ := by
      filter_upwards [hg_diff, hg_J, hg_sol.ae_planarWirtingerDerivBar_eq] with ζ h1 h2 h3
      exact ⟨h1, h2, h3⟩
    rw [ae_restrict_iff' isClosed_closedBall.isOpen_compl.measurableSet]
    filter_upwards [quasiMeasurePreserving_inv.ae hg_all] with z hz hz_out
    exact inv_conjugate_beltrami_pointwise hz_out g.injective hh_eq hz.1 hz.2.1 hz.2.2
  exact ⟨h, hh_holo, hh_ne, hh_acl, hh_out⟩

end

end Complex
