module

public import PaperLib.Analysis.CoronaCauchyBeltrami.AclWeyl
public import PaperLib.Analysis.CoronaCauchyBeltrami.CompactBeltrami
public import PaperLib.Analysis.CoronaCauchyBeltrami.MeasurableRiemann.Basic
import PaperLib.Analysis.CoronaCauchyBeltrami.BeurlingNorm
import PaperLib.Analysis.CoronaCauchyBeltrami.OuterBeltrami
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Global Ahlfors–Bers–Morrey Existence Proof

This module proves the global measurable Riemann mapping existence and Weyl holomorphicity
theorem (`Complex.ahlforsBersMorrey_measurableRiemann_exists_proof`) for every global
`k`-Beltrami coefficient `μ : ℂ → ℂ` (`0 ≤ k < 1`).

Starting from the exterior Beltrami homeomorphism `h : ℂ ≃ₜ ℂ` provided by `OuterBeltrami`
(holomorphic with nonvanishing derivative on `ball 0 2`, solving `μ` on `(closedBall 0 2)ᶜ`), we:
1. Push `μ|_{ball 0 2}` forward along the conformal map `h` to a compactly supported `k`-Beltrami
   coefficient `σ` supported in `h '' closedBall 0 2`.
2. Solve `σ` via `CompactBeltrami` to obtain `f : ℂ ≃ₜ ℂ` with `C¹` `L¹_loc`-gradient
   approximants `u_f n → f`, and compose `F := h.trans f : ℂ ≃ₜ ℂ`.
3. Prove `IsACLOn (ball 0 2) F` from the `C¹` approximation and `IsACLOn (closedBall 0 2)ᶜ F`
   from `isACLOn_comp_left_contDiffOn`, patch across `sphere 0 2` via `AclWeyl`, deduce
   `W^{1,2}_loc` gradient energy, normalize `w z = (F z - F 0) / (F 1 - F 0)`, and establish
   Weyl holomorphicity on every open set where `μ = 0` almost everywhere.
-/

open scoped ComplexConjugate ENNReal NNReal Topology
open Bornology Filter MeasureTheory Metric Set TopologicalSpace

namespace Complex

@[expose] public section

/-! ### Part 1: Inner ACL composition with a holomorphic embedding -/

/-- If `h : ℂ ≃ₜ ℂ` is holomorphic with nonvanishing derivative on `ball 0 2` and
`f : ℂ ≃ₜ ℂ` admits `C¹` approximants `u_f n → f` uniformly on compact balls with
`fderiv ℝ (u_f n) → fderiv ℝ f` in `L¹_loc`, then `f ∘ h` is ACL on `ball 0 2`. -/
private theorem isACLOn_ball_comp_holomorphic {h f : ℂ ≃ₜ ℂ} {u_f : ℕ → ℂ → ℂ}
    (hh_holo : DifferentiableOn ℂ h (ball (0 : ℂ) 2))
    (hh_ne : ∀ z ∈ ball (0 : ℂ) 2, deriv h z ≠ 0)
    (hf_loc : LocallyIntegrableOn (fun w : ℂ ↦ ‖fderiv ℝ f w‖ ^ 2) Set.univ volume)
    (hf_diff : ∀ᵐ w : ℂ ∂volume, DifferentiableAt ℝ f w)
    (hu_cd : ∀ n, ContDiff ℝ 1 (u_f n))
    (hu_unif : ∀ R : ℝ, TendstoUniformlyOn u_f f atTop (closedBall (0 : ℂ) R))
    (hu_L1 : ∀ R : ℝ, Tendsto (fun n ↦ ∫⁻ w in closedBall (0 : ℂ) R,
      ‖fderiv ℝ (u_f n) w - fderiv ℝ f w‖ₑ ∂volume) atTop (𝓝 0)) :
    IsACLOn (ball (0 : ℂ) 2) (f ∘ h) := by
  have hh_cd : ContDiffOn ℝ 1 h (ball (0 : ℂ) 2) :=
    (hh_holo.contDiffOn isOpen_ball (n := (1 : ℕ∞))).restrict_scalars ℝ
  have hdiff_comp_ae : ∀ᵐ z : ℂ ∂volume.restrict (ball (0 : ℂ) 2),
      DifferentiableAt ℝ f (h z) := by
    have hN : volume {w : ℂ | ¬ DifferentiableAt ℝ f w} = 0 := by
      simpa [ae_iff] using hf_diff
    have hpre :
        volume (h ⁻¹' {w : ℂ | ¬ DifferentiableAt ℝ f w} ∩ ball (0 : ℂ) 2) = 0 :=
      volume_preimage_inter_eq_zero_of_holomorphic_injOn isOpen_ball h.continuous hh_holo
        h.injective.injOn hh_ne hN
    rw [ae_restrict_iff' isOpen_ball.measurableSet, ae_iff]
    refine measure_mono_null (fun z hz ↦ ?_) hpre
    exact ⟨fun hgood ↦ hz fun _ ↦ hgood,
      by by_contra hnot; exact hz fun hmem ↦ (hnot hmem).elim⟩
  -- For every closed rectangle `R ⊆ ball 0 2`, obtain uniform bounds on `‖deriv h‖` and
  -- change of variables `∫⁻ z in R, Ψ (h z) ≤ C * ∫⁻ w in closedBall 0 R₀, Ψ w`.
  have hrect_data : ∀ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ → a₂ ≤ b₂ →
      closedComplexRect a₁ b₁ a₂ b₂ ⊆ ball (0 : ℂ) 2 →
      ∃ (R₀ δ M_h : ℝ), 0 < δ ∧ 0 ≤ M_h ∧
        h '' closedComplexRect a₁ b₁ a₂ b₂ ⊆ closedBall (0 : ℂ) R₀ ∧
        (∀ z ∈ closedComplexRect a₁ b₁ a₂ b₂,
          δ ≤ ‖deriv h z‖ ∧ ‖deriv h z‖ ≤ M_h) ∧
        (∀ Ψ : ℂ → ℝ≥0∞,
          ∫⁻ z in closedComplexRect a₁ b₁ a₂ b₂, Ψ (h z) ∂volume ≤
            ENNReal.ofReal ((δ ^ 2)⁻¹) *
              ∫⁻ w in closedBall (0 : ℂ) R₀, Ψ w ∂volume) := by
    intro a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
    set R : Set ℂ := closedComplexRect a₁ b₁ a₂ b₂
    have hR_comp : IsCompact R := isCompact_closedComplexRect a₁ b₁ a₂ b₂
    have hR_meas : MeasurableSet R := hR_comp.measurableSet
    have hR_ne : R.Nonempty :=
      ⟨(a₁ : ℂ) + (a₂ : ℂ) * I, by simp [R, mem_closedComplexRect_iff, ha₁, ha₂]⟩
    obtain ⟨R₀, hR₀⟩ := (hR_comp.image h.continuous).isBounded.subset_closedBall (0 : ℂ)
    have hderiv_cont : ContinuousOn (fun z : ℂ ↦ ‖deriv h z‖) R :=
      ((hh_holo.deriv isOpen_ball).continuousOn.norm).mono hrect
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hR_comp.exists_isMinOn hR_ne hderiv_cont
    obtain ⟨z₁, _, hz₁_max⟩ := hR_comp.exists_isMaxOn hR_ne hderiv_cont
    let δ : ℝ := ‖deriv h z₀‖
    let M_h : ℝ := ‖deriv h z₁‖
    have hδ_pos : 0 < δ := norm_pos_iff.2 (hh_ne z₀ (hrect hz₀_mem))
    refine ⟨R₀, δ, M_h, hδ_pos, norm_nonneg _, hR₀,
      fun z hz ↦ ⟨hz₀_min hz, hz₁_max hz⟩, fun Ψ ↦ ?_⟩
    have hfd : ∀ z ∈ R, HasFDerivWithinAt h (fderiv ℝ h z) R z := fun z hz ↦
      ((hh_holo.differentiableAt
        (isOpen_ball.mem_nhds (hrect hz))).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
    have hJac := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure ℂ))
      hR_meas hfd h.injective.injOn Ψ
    have hlb : ENNReal.ofReal (δ ^ 2) * ∫⁻ z in R, Ψ (h z) ∂volume ≤
        ∫⁻ w in closedBall (0 : ℂ) R₀, Ψ w ∂volume := by
      calc ENNReal.ofReal (δ ^ 2) * ∫⁻ z in R, Ψ (h z) ∂volume
          = ∫⁻ z in R, ENNReal.ofReal (δ ^ 2) * Ψ (h z) ∂volume :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ ≤ ∫⁻ z in R, ENNReal.ofReal |(fderiv ℝ h z).det| * Ψ (h z) ∂volume := by
            refine setLIntegral_mono_ae' hR_meas (Eventually.of_forall fun z hz ↦ ?_)
            gcongr
            have hdiffC : DifferentiableAt ℂ h z :=
              hh_holo.differentiableAt (isOpen_ball.mem_nhds (hrect hz))
            rw [mr_det_fderiv_eq_cJac h z, complexJacobian_apply,
              planarWirtingerDeriv_of_differentiableAt hdiffC,
              planarWirtingerDerivBar_of_differentiableAt hdiffC]
            simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              sub_zero]
            rw [abs_of_nonneg (sq_nonneg ‖deriv h z‖)]
            exact pow_le_pow_left₀ hδ_pos.le (hz₀_min hz) 2
        _ = ∫⁻ w in h '' R, Ψ w ∂volume := hJac.symm
        _ ≤ ∫⁻ w in closedBall (0 : ℂ) R₀, Ψ w ∂volume := lintegral_mono_set hR₀
    calc ∫⁻ z in R, Ψ (h z) ∂volume
        = ENNReal.ofReal ((δ ^ 2)⁻¹) *
            (ENNReal.ofReal (δ ^ 2) * ∫⁻ z in R, Ψ (h z) ∂volume) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              inv_mul_cancel₀ (sq_pos_of_pos hδ_pos).ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal ((δ ^ 2)⁻¹) *
            ∫⁻ w in closedBall (0 : ℂ) R₀, Ψ w ∂volume := by
            gcongr
  refine isACLOn_of_tendstoUniformlyOn_contDiff (u := fun n z ↦ u_f n (h z)) (f := f ∘ h)
    (D := fderiv ℝ (f ∘ h)) isOpen_ball ?_ ?_ ?_ ?_
  · intro n
    exact (hu_cd n).comp_contDiffOn hh_cd
  · intro a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
    obtain ⟨R₀, _, _, _, _, hR₀, _, _⟩ := hrect_data a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
    exact ((hu_unif R₀).comp h).mono (fun z hz ↦ hR₀ ⟨z, hz, rfl⟩)
  · intro a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
    set R : Set ℂ := closedComplexRect a₁ b₁ a₂ b₂
    have hR_meas : MeasurableSet R :=
      (isCompact_closedComplexRect a₁ b₁ a₂ b₂).measurableSet
    obtain ⟨R₀, δ, M_h, hδ_pos, hMh_nn, _, hbounds, hcov⟩ :=
      hrect_data a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
    refine ⟨(measurable_fderiv ℝ (f ∘ h)).aestronglyMeasurable.restrict, ?_⟩
    change ∫⁻ z in R, ‖fderiv ℝ (f ∘ h) z‖ₑ ∂volume < ⊤
    have hle : ∫⁻ z in R, ‖fderiv ℝ (f ∘ h) z‖ₑ ∂volume ≤
        ENNReal.ofReal M_h * ∫⁻ z in R, ‖fderiv ℝ f (h z)‖ₑ ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      have hdiff_R : ∀ᵐ z : ℂ ∂volume.restrict R, DifferentiableAt ℝ f (h z) :=
        ae_restrict_of_ae_restrict_of_subset hrect hdiff_comp_ae
      rw [ae_restrict_iff' hR_meas] at hdiff_R ⊢
      filter_upwards [hdiff_R] with z hfz hzR
      have hdiffC : DifferentiableAt ℂ h z :=
        hh_holo.differentiableAt (isOpen_ball.mem_nhds (hrect hzR))
      have hfd_comp : fderiv ℝ (f ∘ h) z = (fderiv ℝ f (h z)).comp (fderiv ℝ h z) :=
        ((hfz hzR).hasFDerivAt.comp z (hdiffC.restrictScalars ℝ).hasFDerivAt).fderiv
      have hfd_h_norm : ‖fderiv ℝ h z‖ ≤ M_h := by
        rw [beurling_fderiv_wirt h z, planarWirtingerDeriv_of_differentiableAt hdiffC,
          planarWirtingerDerivBar_of_differentiableAt hdiffC]
        calc ‖mrWirtCLM (deriv h z) 0‖
            ≤ ‖deriv h z‖ + ‖(0 : ℂ)‖ := mr_norm_wirtCLM_le _ 0
          _ = ‖deriv h z‖ := by simp
          _ ≤ M_h := (hbounds z hzR).2
      have hnorm : ‖fderiv ℝ (f ∘ h) z‖ ≤ M_h * ‖fderiv ℝ f (h z)‖ := by
        rw [hfd_comp]
        calc ‖(fderiv ℝ f (h z)).comp (fderiv ℝ h z)‖
            ≤ ‖fderiv ℝ f (h z)‖ * ‖fderiv ℝ h z‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℝ f (h z)‖ * M_h := by gcongr
          _ = M_h * ‖fderiv ℝ f (h z)‖ := mul_comm _ _
      calc ‖fderiv ℝ (f ∘ h) z‖ₑ
          = ENNReal.ofReal ‖fderiv ℝ (f ∘ h) z‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal (M_h * ‖fderiv ℝ f (h z)‖) := ENNReal.ofReal_le_ofReal hnorm
        _ = ENNReal.ofReal M_h * ‖fderiv ℝ f (h z)‖ₑ := by
            rw [ENNReal.ofReal_mul hMh_nn, ofReal_norm]
    calc ∫⁻ z in R, ‖fderiv ℝ (f ∘ h) z‖ₑ ∂volume
        ≤ ENNReal.ofReal M_h * ∫⁻ z in R, ‖fderiv ℝ f (h z)‖ₑ ∂volume := hle
      _ ≤ ENNReal.ofReal M_h *
            (ENNReal.ofReal ((δ ^ 2)⁻¹) *
              ∫⁻ w in closedBall (0 : ℂ) R₀, ‖fderiv ℝ f w‖ₑ ∂volume) := by
          gcongr; exact hcov (fun w ↦ ‖fderiv ℝ f w‖ₑ)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (lintegral_enorm_fderiv_lt_top_of_locallyIntegrableOn_sq hf_loc R₀))
  · intro a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
    set R : Set ℂ := closedComplexRect a₁ b₁ a₂ b₂
    have hR_meas : MeasurableSet R :=
      (isCompact_closedComplexRect a₁ b₁ a₂ b₂).measurableSet
    obtain ⟨R₀, δ, M_h, hδ_pos, hMh_nn, _, hbounds, hcov⟩ :=
      hrect_data a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
    rw [ENNReal.tendsto_atTop_zero]
    intro ε_e hε_e
    by_cases htop : ε_e = ⊤
    · subst htop; exact ⟨0, fun _ _ ↦ le_top⟩
    let ε : ℝ := ε_e.toReal
    have hε_pos : 0 < ε := ENNReal.toReal_pos hε_e.ne' htop
    have hε_eq : ENNReal.ofReal ε = ε_e := ENNReal.ofReal_toReal htop
    let C : ℝ := M_h * (δ ^ 2)⁻¹ + 1
    have hC_pos : 0 < C := by dsimp [C]; positivity
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 (hu_L1 R₀))
      (ENNReal.ofReal (ε / C)) (ENNReal.ofReal_pos.2 (div_pos hε_pos hC_pos))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle :
        ∫⁻ z in R,
          ‖fderiv ℝ (fun z ↦ u_f n (h z)) z - fderiv ℝ (f ∘ h) z‖ₑ ∂volume ≤
        ENNReal.ofReal M_h *
          ∫⁻ z in R, ‖fderiv ℝ (u_f n) (h z) - fderiv ℝ f (h z)‖ₑ ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      have hdiff_R : ∀ᵐ z : ℂ ∂volume.restrict R, DifferentiableAt ℝ f (h z) :=
        ae_restrict_of_ae_restrict_of_subset hrect hdiff_comp_ae
      rw [ae_restrict_iff' hR_meas] at hdiff_R ⊢
      filter_upwards [hdiff_R] with z hfz hzR
      have hdiffC : DifferentiableAt ℂ h z :=
        hh_holo.differentiableAt (isOpen_ball.mem_nhds (hrect hzR))
      have hfd_u : fderiv ℝ (fun z ↦ u_f n (h z)) z =
          (fderiv ℝ (u_f n) (h z)).comp (fderiv ℝ h z) :=
        ((((hu_cd n).differentiable one_ne_zero (h z)).hasFDerivAt).comp z
          (hdiffC.restrictScalars ℝ).hasFDerivAt).fderiv
      have hfd_f : fderiv ℝ (f ∘ h) z = (fderiv ℝ f (h z)).comp (fderiv ℝ h z) :=
        ((hfz hzR).hasFDerivAt.comp z (hdiffC.restrictScalars ℝ).hasFDerivAt).fderiv
      have hfd_h_norm : ‖fderiv ℝ h z‖ ≤ M_h := by
        rw [beurling_fderiv_wirt h z, planarWirtingerDeriv_of_differentiableAt hdiffC,
          planarWirtingerDerivBar_of_differentiableAt hdiffC]
        calc ‖mrWirtCLM (deriv h z) 0‖
            ≤ ‖deriv h z‖ + ‖(0 : ℂ)‖ := mr_norm_wirtCLM_le _ 0
          _ = ‖deriv h z‖ := by simp
          _ ≤ M_h := (hbounds z hzR).2
      have hsub_clm : fderiv ℝ (fun z ↦ u_f n (h z)) z - fderiv ℝ (f ∘ h) z =
          (fderiv ℝ (u_f n) (h z) - fderiv ℝ f (h z)).comp (fderiv ℝ h z) := by
        rw [hfd_u, hfd_f]; ext v; simp
      have hnorm : ‖fderiv ℝ (fun z ↦ u_f n (h z)) z - fderiv ℝ (f ∘ h) z‖ ≤
          M_h * ‖fderiv ℝ (u_f n) (h z) - fderiv ℝ f (h z)‖ := by
        rw [hsub_clm]
        calc ‖(fderiv ℝ (u_f n) (h z) - fderiv ℝ f (h z)).comp (fderiv ℝ h z)‖
            ≤ ‖fderiv ℝ (u_f n) (h z) - fderiv ℝ f (h z)‖ * ‖fderiv ℝ h z‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℝ (u_f n) (h z) - fderiv ℝ f (h z)‖ * M_h := by gcongr
          _ = M_h * ‖fderiv ℝ (u_f n) (h z) - fderiv ℝ f (h z)‖ := mul_comm _ _
      calc ‖fderiv ℝ (fun z ↦ u_f n (h z)) z - fderiv ℝ (f ∘ h) z‖ₑ
          = ENNReal.ofReal ‖fderiv ℝ (fun z ↦ u_f n (h z)) z - fderiv ℝ (f ∘ h) z‖ :=
            (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal (M_h * ‖fderiv ℝ (u_f n) (h z) - fderiv ℝ f (h z)‖) :=
            ENNReal.ofReal_le_ofReal hnorm
        _ = ENNReal.ofReal M_h * ‖fderiv ℝ (u_f n) (h z) - fderiv ℝ f (h z)‖ₑ := by
            rw [ENNReal.ofReal_mul hMh_nn, ofReal_norm]
    have hn_le := hN n hn
    calc ∫⁻ z in R,
            ‖fderiv ℝ (fun z ↦ u_f n (h z)) z - fderiv ℝ (f ∘ h) z‖ₑ ∂volume
        ≤ ENNReal.ofReal M_h *
            ∫⁻ z in R, ‖fderiv ℝ (u_f n) (h z) - fderiv ℝ f (h z)‖ₑ ∂volume := hle
      _ ≤ ENNReal.ofReal M_h *
            (ENNReal.ofReal ((δ ^ 2)⁻¹) *
              ∫⁻ w in closedBall (0 : ℂ) R₀,
                ‖fderiv ℝ (u_f n) w - fderiv ℝ f w‖ₑ ∂volume) := by
          gcongr; exact hcov (fun w ↦ ‖fderiv ℝ (u_f n) w - fderiv ℝ f w‖ₑ)
      _ ≤ ENNReal.ofReal M_h * (ENNReal.ofReal ((δ ^ 2)⁻¹) * ENNReal.ofReal (ε / C)) := by
          gcongr
      _ = ENNReal.ofReal (M_h * (δ ^ 2)⁻¹ * (ε / C)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hMh_nn, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ε := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hleC : M_h * (δ ^ 2)⁻¹ ≤ C := by dsimp [C]; linarith
          calc M_h * (δ ^ 2)⁻¹ * (ε / C)
              = ε * (M_h * (δ ^ 2)⁻¹ / C) := by ring
            _ ≤ ε * 1 := by gcongr; exact (div_le_one hC_pos).2 hleC
            _ = ε := mul_one _
      _ = ε_e := hε_eq

/-! ### Part 2: Global Ahlfors–Bers–Morrey existence and Weyl holomorphicity -/

/-- **Ahlfors–Bers–Morrey measurable Riemann mapping theorem (existence & Weyl
holomorphicity)**: every global `k`-Beltrami coefficient `μ : ℂ → ℂ` (`0 ≤ k < 1`) admits a
`(0, 1, ∞)`-normalized spherical `k`-Beltrami solution `Φ : OnePoint ℂ ≃ₜ OnePoint ℂ`
whose planar restriction is holomorphic on every open set `U ⊆ ℂ` where `μ = 0` almost
everywhere. -/
theorem ahlforsBersMorrey_measurableRiemann_exists_proof {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ) :
    ∃ Φ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      IsNormalizedSphericalBeltramiSolution k μ Φ ∧
      ∀ U : Set ℂ, IsOpen U → (∀ᵐ z : ℂ ∂volume.restrict U, μ z = 0) →
        DifferentiableOn ℂ (planarRestriction Φ) U := by
  obtain ⟨h, hh_holo, hh_ne, hh_acl_out, hh_out_ae⟩ := exists_outer_beltrami_inversion hμ
  have hh_cd : ContDiffOn ℝ 1 h (ball (0 : ℂ) 2) :=
    (hh_holo.contDiffOn isOpen_ball (n := (1 : ℕ∞))).restrict_scalars ℝ
  let V : Set ℂ := h '' ball (0 : ℂ) 2
  have hV_open : IsOpen V := h.isOpenMap _ isOpen_ball
  let σ : ℂ → ℂ :=
    V.indicator (fun w ↦ μ (h.symm w) * (deriv h (h.symm w) / conj (deriv h (h.symm w))))
  have hqmp_symm : QuasiMeasurePreserving h.symm (volume.restrict V) (volume : Measure ℂ) := by
    refine ⟨h.symm.continuous.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_⟩
    rw [Measure.map_apply h.symm.continuous.measurable hs,
      Measure.restrict_apply (h.symm.continuous.measurable hs)]
    have heq : h.symm ⁻¹' s ∩ V = h '' (s ∩ ball (0 : ℂ) 2) := by
      ext w
      constructor
      · rintro ⟨hw_s, z, hz_ball, rfl⟩
        exact ⟨z, ⟨by simpa using hw_s, hz_ball⟩, rfl⟩
      · rintro ⟨z, ⟨hz_s, hz_ball⟩, rfl⟩
        exact ⟨by simpa using hz_s, z, hz_ball, rfl⟩
    rw [heq]
    exact volume_image_eq_zero_of_contDiffOn_injOn isOpen_ball hh_cd h.injective.injOn
      inter_subset_right (measure_mono_null inter_subset_left hvol)
  have hσ_tsupp : tsupport σ ⊆ h '' closedBall (0 : ℂ) 2 := by
    have hcomp_cl : IsCompact (h '' closedBall (0 : ℂ) 2) :=
      (isCompact_closedBall (0 : ℂ) 2).image h.continuous
    refine closure_minimal (fun w hw ↦ ?_) hcomp_cl.isClosed
    have hwV : w ∈ V := by
      by_contra hnot
      exact hw (indicator_of_notMem hnot _)
    exact image_mono ball_subset_closedBall hwV
  have hσ_coeff : IsCompactBeltramiCoeff k σ := by
    refine ⟨hμ.isBeltramiCoeff, ?_, ?_, ?_⟩
    · have hμ_symm : AEStronglyMeasurable (fun w : ℂ ↦ μ (h.symm w)) (volume.restrict V) :=
        hμ.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_symm
      have hderiv_m : Measurable (fun w : ℂ ↦ deriv h (h.symm w)) :=
        (measurable_deriv (h : ℂ → ℂ)).comp h.symm.continuous.measurable
      have hphase : AEStronglyMeasurable
          (fun w : ℂ ↦ deriv h (h.symm w) / conj (deriv h (h.symm w))) (volume.restrict V) :=
        ((hderiv_m.div (conjCLE.continuous.measurable.comp hderiv_m)).aestronglyMeasurable).restrict
      exact (aestronglyMeasurable_indicator_iff hV_open.measurableSet).2 (hμ_symm.mul hphase)
    · exact IsCompact.of_isClosed_subset ((isCompact_closedBall (0 : ℂ) 2).image h.continuous)
        (isClosed_tsupport σ) hσ_tsupp
    · have hbound_V : ∀ᵐ w : ℂ ∂volume.restrict V, ‖μ (h.symm w)‖ ≤ k :=
        hqmp_symm.ae hμ.ae_norm_le
      rw [ae_restrict_iff' hV_open.measurableSet] at hbound_V
      filter_upwards [hbound_V] with w hw
      by_cases hwV : w ∈ V
      · rcases hwV with ⟨z, hz_ball, rfl⟩
        have hne : deriv h z ≠ 0 := hh_ne z hz_ball
        have hmem : h z ∈ V := ⟨z, hz_ball, rfl⟩
        dsimp [σ]
        rw [indicator_of_mem hmem, h.symm_apply_apply, norm_mul, norm_div, norm_conj,
          div_self (norm_ne_zero_iff.2 hne), mul_one]
        simpa [h.symm_apply_apply] using hw hmem
      · simp [σ, hwV, hμ.isBeltramiCoeff.nonneg]
  obtain ⟨f, hf_sol, _, _, _, u_f, huf_cd, huf_unif, huf_L1⟩ :=
    exists_compactBeltrami_solution_with_area hσ_coeff
  let F : ℂ ≃ₜ ℂ := h.trans f
  have hF_eq : (F : ℂ → ℂ) = (f : ℂ → ℂ) ∘ (h : ℂ → ℂ) := rfl
  let Ω' : Set ℂ := (h '' closedBall (0 : ℂ) 2)ᶜ
  have hΩ'_open : IsOpen Ω' :=
    ((isCompact_closedBall (0 : ℂ) 2).image h.continuous).isClosed.isOpen_compl
  have hf_holo_out : DifferentiableOn ℂ f Ω' :=
    hf_sol.differentiableOn_compl_tsupport.mono (compl_subset_compl.2 hσ_tsupp)
  have hf_cd_out : ContDiffOn ℝ 1 f Ω' :=
    (hf_holo_out.contDiffOn hΩ'_open (n := (1 : ℕ∞))).restrict_scalars ℝ
  have hh_maps_out : MapsTo h (closedBall (0 : ℂ) 2)ᶜ Ω' := by
    intro z hz hmem
    rcases hmem with ⟨z', hz', heq⟩
    exact hz (h.injective heq ▸ hz')
  have hf_diff_ae : ∀ᵐ w : ℂ ∂volume, DifferentiableAt ℝ f w := by
    simpa using hf_sol.isQuasiconformalHomeomorphOn.ae_differentiableAt
  have hf_J_ae : ∀ᵐ w : ℂ ∂volume, 0 < complexJacobian f w := by
    simpa using hf_sol.isQuasiconformalHomeomorphOn.ae_complexJacobian_pos
  have hF_acl_in : IsACLOn (ball (0 : ℂ) 2) F := by
    rw [hF_eq]
    exact isACLOn_ball_comp_holomorphic hh_holo hh_ne
      hf_sol.isQuasiconformalHomeomorphOn.locallyIntegrableOn
      hf_diff_ae huf_cd huf_unif huf_L1
  have hF_acl_out : IsACLOn (closedBall (0 : ℂ) 2)ᶜ F := by
    rw [hF_eq]
    exact isACLOn_comp_left_contDiffOn hh_acl_out h.continuous.continuousOn hh_maps_out
      hf_cd_out hΩ'_open
  have hF_in_ae : ∀ᵐ z : ℂ ∂volume.restrict (ball (0 : ℂ) 2),
      DifferentiableAt ℝ F z ∧ 0 < complexJacobian F z ∧
        planarWirtingerDerivBar F z = μ z * planarWirtingerDeriv F z := by
    have hf_all : ∀ᵐ w : ℂ ∂volume,
        DifferentiableAt ℝ f w ∧ 0 < complexJacobian f w ∧
          planarWirtingerDerivBar f w = σ w * planarWirtingerDeriv f w := by
      filter_upwards [hf_diff_ae, hf_J_ae, hf_sol.ae_planarWirtingerDerivBar_eq] with w h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hN_vol : volume {w : ℂ | ¬ (DifferentiableAt ℝ f w ∧ 0 < complexJacobian f w ∧
        planarWirtingerDerivBar f w = σ w * planarWirtingerDeriv f w)} = 0 := by
      simpa [ae_iff] using hf_all
    have hpre_vol := volume_preimage_inter_eq_zero_of_holomorphic_injOn isOpen_ball h.continuous
      hh_holo h.injective.injOn hh_ne hN_vol
    have hpull : ∀ᵐ z : ℂ ∂volume.restrict (ball (0 : ℂ) 2),
        DifferentiableAt ℝ f (h z) ∧ 0 < complexJacobian f (h z) ∧
          planarWirtingerDerivBar f (h z) = σ (h z) * planarWirtingerDeriv f (h z) := by
      rw [ae_restrict_iff' isOpen_ball.measurableSet, ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) hpre_vol
      exact ⟨fun hgood ↦ hz fun _ ↦ hgood,
        by by_contra hnot; exact hz fun hmem ↦ (hnot hmem).elim⟩
    rw [ae_restrict_iff' isOpen_ball.measurableSet] at hpull ⊢
    filter_upwards [hpull] with z hz hz_ball
    obtain ⟨hf_d, hf_J, hf_b⟩ := hz hz_ball
    have hh_dC : DifferentiableAt ℂ h z := hh_holo.differentiableAt (isOpen_ball.mem_nhds hz_ball)
    have hne : deriv h z ≠ 0 := hh_ne z hz_ball
    have hdF : planarWirtingerDeriv F z = planarWirtingerDeriv f (h z) * deriv h z := by
      rw [hF_eq, planarWirtingerDeriv_comp hf_d (hh_dC.restrictScalars ℝ),
        planarWirtingerDeriv_of_differentiableAt hh_dC,
        planarWirtingerDerivBar_of_differentiableAt hh_dC]
      simp
    have hdbarF : planarWirtingerDerivBar F z =
        planarWirtingerDerivBar f (h z) * conj (deriv h z) := by
      rw [hF_eq, planarWirtingerDerivBar_comp hf_d (hh_dC.restrictScalars ℝ),
        planarWirtingerDeriv_of_differentiableAt hh_dC,
        planarWirtingerDerivBar_of_differentiableAt hh_dC]
      simp
    refine ⟨by rw [hF_eq]; exact hf_d.comp z (hh_dC.restrictScalars ℝ), ?_, ?_⟩
    · rw [complexJacobian_apply, hdF, hdbarF, norm_mul, norm_mul, norm_conj, mul_pow, mul_pow]
      have hfac : ‖planarWirtingerDeriv f (h z)‖ ^ 2 * ‖deriv h z‖ ^ 2 -
          ‖planarWirtingerDerivBar f (h z)‖ ^ 2 * ‖deriv h z‖ ^ 2 =
          ‖deriv h z‖ ^ 2 * complexJacobian f (h z) := by
        rw [complexJacobian_apply]; ring
      rw [hfac]
      exact mul_pos (sq_pos_of_pos (norm_pos_iff.2 hne)) hf_J
    · have hσ_val : σ (h z) = μ z * (deriv h z / conj (deriv h z)) := by
        have hmem : h z ∈ V := ⟨z, hz_ball, rfl⟩
        simp [σ, hmem]
      have hconj_ne : conj (deriv h z) ≠ 0 :=
        (map_ne_zero_iff _ conjCLE.injective).2 hne
      rw [hdbarF, hdF, hf_b, hσ_val]
      field_simp [hconj_ne]
  have hF_out_ae : ∀ᵐ z : ℂ ∂volume.restrict (closedBall (0 : ℂ) 2)ᶜ,
      DifferentiableAt ℝ F z ∧ 0 < complexJacobian F z ∧
        planarWirtingerDerivBar F z = μ z * planarWirtingerDeriv F z := by
    rw [ae_restrict_iff' isClosed_closedBall.isOpen_compl.measurableSet] at hh_out_ae ⊢
    filter_upwards [hh_out_ae] with z hz hz_out
    obtain ⟨hh_d, hh_J, hh_b⟩ := hz hz_out
    have hhz_mem : h z ∈ Ω' := hh_maps_out hz_out
    have hf_dC : DifferentiableAt ℂ f (h z) :=
      hf_holo_out.differentiableAt (hΩ'_open.mem_nhds hhz_mem)
    have hne : deriv f (h z) ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hf_holo_out hΩ'_open f.injective.injOn hhz_mem
    have hdF : planarWirtingerDeriv F z = deriv f (h z) * planarWirtingerDeriv h z := by
      rw [hF_eq]; exact planarWirtingerDeriv_comp_of_differentiableAt_left hf_dC hh_d
    have hdbarF : planarWirtingerDerivBar F z = deriv f (h z) * planarWirtingerDerivBar h z := by
      rw [hF_eq]; exact planarWirtingerDerivBar_comp_of_differentiableAt_left hf_dC hh_d
    refine ⟨by rw [hF_eq]; exact (hf_dC.restrictScalars ℝ).comp z hh_d, ?_, ?_⟩
    · rw [complexJacobian_apply, hdF, hdbarF, norm_mul, norm_mul, mul_pow, mul_pow]
      have hfac : ‖deriv f (h z)‖ ^ 2 * ‖planarWirtingerDeriv h z‖ ^ 2 -
          ‖deriv f (h z)‖ ^ 2 * ‖planarWirtingerDerivBar h z‖ ^ 2 =
          ‖deriv f (h z)‖ ^ 2 * complexJacobian h z := by
        rw [complexJacobian_apply]; ring
      rw [hfac]
      exact mul_pos (sq_pos_of_pos (norm_pos_iff.2 hne)) hh_J
    · rw [hdbarF, hdF, hh_b]; ring
  have hF_ae : ∀ᵐ z : ℂ ∂volume,
      DifferentiableAt ℝ F z ∧ 0 < complexJacobian F z ∧
        planarWirtingerDerivBar F z = μ z * planarWirtingerDeriv F z := by
    rw [ae_restrict_iff' isOpen_ball.measurableSet] at hF_in_ae
    rw [ae_restrict_iff' isClosed_closedBall.isOpen_compl.measurableSet] at hF_out_ae
    have hsphere : ∀ᵐ z : ℂ ∂volume, z ∉ sphere (0 : ℂ) 2 := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using
        Measure.addHaar_sphere (volume : Measure ℂ) (0 : ℂ) 2
    filter_upwards [hF_in_ae, hF_out_ae, hsphere] with z hin hout hns
    rcases lt_trichotomy ‖z‖ 2 with hlt | heq | hgt
    · exact hin (mem_ball_zero_iff.2 hlt)
    · exact (hns (mem_sphere_zero_iff_norm.2 heq)).elim
    · exact hout (by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hgt)
  have hF_diff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ F z := hF_ae.mono fun _ h ↦ h.1
  have hF_J_nn : ∀ᵐ z : ℂ ∂volume, 0 ≤ complexJacobian F z :=
    hF_ae.mono fun _ h ↦ h.2.1.le
  have hF_dil : ∀ᵐ z : ℂ ∂volume,
      ‖planarWirtingerDerivBar F z‖ ≤ k * ‖planarWirtingerDeriv F z‖ := by
    filter_upwards [hF_ae, hμ.ae_norm_le] with z hz hμz
    rw [hz.2.2, norm_mul]
    exact mul_le_mul_of_nonneg_right hμz (norm_nonneg _)
  have hF_loc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ F z‖ ^ 2) Set.univ volume :=
    locallyIntegrableOn_norm_fderiv_sq_of_quasiconformal_ae hμ.isBeltramiCoeff F.continuous
      F.injective hF_diff hF_J_nn hF_dil
  have hF_acl : IsACLOn Set.univ F :=
    isACLOn_univ_of_ball_and_compl_closedBall two_pos F.continuous hF_acl_in hF_acl_out
      hF_loc hF_diff
  -- Affine normalization `w z = (F z - F 0) / (F 1 - F 0)` fixing `0` and `1`.
  let c : ℂ := F 1 - F 0
  have hc_ne : c ≠ 0 := sub_ne_zero.2 (F.injective.ne one_ne_zero)
  let A : ℂ ≃ₜ ℂ :=
    { toFun := fun u ↦ (u - F 0) / c
      invFun := fun v ↦ c * v + F 0
      left_inv := fun u ↦ by field_simp [hc_ne]; ring
      right_inv := fun v ↦ by field_simp [hc_ne]; ring
      continuous_toFun := (continuous_id.sub continuous_const).div_const c
      continuous_invFun := (continuous_const.mul continuous_id).add continuous_const }
  let w : ℂ ≃ₜ ℂ := F.trans A
  have hw_eq : (w : ℂ → ℂ) = (A : ℂ → ℂ) ∘ (F : ℂ → ℂ) := rfl
  have hw0 : w 0 = 0 := by simp [w, A]
  have hw1 : w 1 = 1 := by simp [w, A, c, div_self hc_ne]
  have hA_hasD : ∀ u : ℂ, HasDerivAt (A : ℂ → ℂ) c⁻¹ u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℂ ↦ (x - F 0) / c) (1 / c) u :=
      ((hasDerivAt_id u).sub_const (F 0)).div_const c
    simpa [A, one_div] using h1
  have hA_cd : ContDiff ℝ 1 (A : ℂ → ℂ) :=
    (((contDiff_id.sub contDiff_const).div_const c :
      ContDiff ℂ 1 (A : ℂ → ℂ)).restrict_scalars ℝ)
  have hw_acl : IsACLOn Set.univ w := by
    rw [hw_eq]
    exact isACLOn_comp_left_contDiffOn hF_acl F.continuous.continuousOn (mapsTo_univ _ _)
      hA_cd.contDiffOn isOpen_univ
  have hw_ae : ∀ᵐ z : ℂ ∂volume,
      DifferentiableAt ℝ w z ∧ 0 < complexJacobian w z ∧
        planarWirtingerDerivBar w z = μ z * planarWirtingerDeriv w z := by
    filter_upwards [hF_ae] with z hz
    obtain ⟨hFd, hFJ, hFb⟩ := hz
    have hAdC : DifferentiableAt ℂ (A : ℂ → ℂ) (F z) := (hA_hasD (F z)).differentiableAt
    have hAd_eq : deriv (A : ℂ → ℂ) (F z) = c⁻¹ := (hA_hasD (F z)).deriv
    have hdw : planarWirtingerDeriv w z = c⁻¹ * planarWirtingerDeriv F z := by
      rw [hw_eq]
      have h1 := planarWirtingerDeriv_comp_of_differentiableAt_left hAdC hFd
      rwa [hAd_eq] at h1
    have hdbarw : planarWirtingerDerivBar w z = c⁻¹ * planarWirtingerDerivBar F z := by
      rw [hw_eq]
      have h1 := planarWirtingerDerivBar_comp_of_differentiableAt_left hAdC hFd
      rwa [hAd_eq] at h1
    refine ⟨by rw [hw_eq]; exact (hAdC.restrictScalars ℝ).comp z hFd, ?_, ?_⟩
    · rw [complexJacobian_apply, hdw, hdbarw, norm_mul, norm_mul, mul_pow, mul_pow]
      have hfac : ‖c⁻¹‖ ^ 2 * ‖planarWirtingerDeriv F z‖ ^ 2 -
          ‖c⁻¹‖ ^ 2 * ‖planarWirtingerDerivBar F z‖ ^ 2 =
          ‖c⁻¹‖ ^ 2 * complexJacobian F z := by
        rw [complexJacobian_apply]; ring
      rw [hfac]
      exact mul_pos (sq_pos_of_pos (norm_pos_iff.2 (inv_ne_zero hc_ne))) hFJ
    · rw [hdbarw, hdw, hFb]; ring
  have hw_diff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ w z := hw_ae.mono fun _ h ↦ h.1
  have hw_J : ∀ᵐ z : ℂ ∂volume, 0 < complexJacobian w z := hw_ae.mono fun _ h ↦ h.2.1
  have hw_belt : ∀ᵐ z : ℂ ∂volume,
      planarWirtingerDerivBar w z = μ z * planarWirtingerDeriv w z := hw_ae.mono fun _ h ↦ h.2.2
  have hw_dil : ∀ᵐ z : ℂ ∂volume,
      ‖planarWirtingerDerivBar w z‖ ≤ k * ‖planarWirtingerDeriv w z‖ := by
    filter_upwards [hw_belt, hμ.ae_norm_le] with z hzb hμz
    rw [hzb, norm_mul]
    exact mul_le_mul_of_nonneg_right hμz (norm_nonneg _)
  have hw_loc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ w z‖ ^ 2) Set.univ volume :=
    locallyIntegrableOn_norm_fderiv_sq_of_quasiconformal_ae hμ.isBeltramiCoeff w.continuous
      w.injective hw_diff (hw_J.mono fun _ h ↦ h.le) hw_dil
  have hw_qc : IsQuasiconformalHomeomorphOn (maximalDilatation k) w Set.univ Set.univ := by
    refine ⟨?_, ?_, hw_acl, hw_loc, by simpa using hw_diff, by simpa using hw_J, ?_⟩
    · rw [maximalDilatation_def, le_div_iff₀ (by linarith [hμ.isBeltramiCoeff.lt_one])]
      linarith [hμ.isBeltramiCoeff.nonneg]
    · exact ⟨(Homeomorph.Set.univ ℂ).trans
        (w.trans (Homeomorph.Set.univ ℂ).symm), fun _ ↦ rfl⟩
    · rw [Measure.restrict_univ, beltramiEccentricity_maximalDilatation hμ.isBeltramiCoeff.lt_one]
      exact hw_dil
  have hw_norm : IsNormalizedPlanarBeltramiSolution k μ w :=
    isNormalizedPlanarBeltramiSolution_iff_map_zero_one.2
      ⟨isPlanarBeltramiSolution_iff_univ.2 ⟨hμ.isBeltramiCoeff, hw_qc, hw_belt⟩, hw0, hw1⟩
  refine ⟨onePointHomeomorph w, hw_norm, fun U hU hzero ↦ ?_⟩
  have hw_bar_U : ∀ᵐ z : ℂ ∂volume.restrict U, planarWirtingerDerivBar w z = 0 := by
    filter_upwards [ae_restrict_of_ae hw_belt, hzero] with z hzb hz0
    rw [hzb, hz0, zero_mul]
  exact differentiableOn_of_isACLOn_ae_wirtingerBar_zero hU w.continuous hw_acl hw_loc
    hw_diff hw_bar_U

end

end Complex
