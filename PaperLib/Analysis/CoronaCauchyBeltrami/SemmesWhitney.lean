module

public import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesBeurling
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Localized Whitney Square Beurling–Mori Estimates

This module proves the localized Whitney square Beurling–Mori `L¹` and `L²` estimates for compactly
supported `k`-Beltrami solutions `ρ : ℂ ≃ₜ ℂ`: multiplying `ρ - ρ z_Q` by a rescaled smooth bump
function `χ`, combining the Gehring–Morrey Hölder bound with the scale-invariant Beurling–Schauder
bound and the `L²` contraction `‖beurlingL2 ℂ‖ ≤ 1` (`k < 1`), we obtain
`∫_Q ‖μ ∂ ρ‖ ≤ C_BM ∫_{B_Q} ‖μ‖` and `∫_Q ‖μ ∂ ρ‖² ≤ C_BM ∫_{B_Q} ‖μ‖` uniformly over all Whitney
squares `Q = axisSquare z_Q ℓ` with `|z_Q.im| ≤ 2 * ℓ`.
-/

public section

open MeasureTheory Set Filter Metric TopologicalSpace ComplexConjugate
open scoped ENNReal NNReal Topology Distributions ContDiff InnerProductSpace

namespace Complex

open PaperLib.Complex

/-! ### 3. Localized Whitney Square Beurling–Mori `L¹` and `L²` Bounds -/

section WhitneyBeurlingMori

/-- Fixed smooth bump function equal to `1` on `closedBall 0 (3 / 4)` and supported inside
`ball 0 (9 / 10)`. -/
private noncomputable def whitneyBump : ContDiffBump (0 : ℂ) where
  rIn := 3 / 4
  rOut := 9 / 10
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def whitneyBumpBar (u : ℂ) : ℂ :=
  planarWirtingerDerivBar (fun z ↦ (whitneyBump z : ℂ)) u

private noncomputable def whitneyBumpDz (u : ℂ) : ℂ :=
  planarWirtingerDeriv (fun z ↦ (whitneyBump z : ℂ)) u

private lemma axisSquare_subset_closedBall_three_fourths (z_Q : ℂ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    axisSquare z_Q ℓ ⊆ closedBall z_Q ((3 / 4 : ℝ) * ℓ) := by
  intro z hz
  rw [mem_axisSquare_iff] at hz
  rw [mem_closedBall, dist_eq_norm]
  have hsq : ‖z - z_Q‖ ^ 2 ≤ ((3 / 4 : ℝ) * ℓ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : (z - z_Q).re * (z - z_Q).re ≤ (ℓ / 2) ^ 2 := by
      rw [← sq, ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (z - z_Q).re]) hz.1
    have h2 : (z - z_Q).im * (z - z_Q).im ≤ (ℓ / 2) ^ 2 := by
      rw [← sq, ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (z - z_Q).im]) hz.2
    nlinarith
  nlinarith [norm_nonneg (z - z_Q)]

private lemma whitneyBumpBar_smooth : ContDiff ℝ ∞ whitneyBumpBar := by
  have h1 : ContDiff ℝ ∞ (fun z : ℂ ↦ (whitneyBump z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp whitneyBump.contDiff
  have hfd : ContDiff ℝ ∞ (fderiv ℝ (fun z : ℂ ↦ (whitneyBump z : ℂ))) :=
    h1.fderiv_right (by simp)
  have heq : whitneyBumpBar = fun z ↦
      (2 : ℂ)⁻¹ * (fderiv ℝ (fun w ↦ (whitneyBump w : ℂ)) z 1 +
        I * fderiv ℝ (fun w ↦ (whitneyBump w : ℂ)) z I) :=
    funext fun z ↦ planarWirtingerDerivBar_eq_fderiv _ z
  rw [heq]
  exact contDiff_const.mul
    (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp hfd).add
      (contDiff_const.mul ((ContinuousLinearMap.apply ℝ ℂ I).contDiff.comp hfd)))

private lemma whitneyBumpDz_smooth : ContDiff ℝ ∞ whitneyBumpDz := by
  have h1 : ContDiff ℝ ∞ (fun z : ℂ ↦ (whitneyBump z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp whitneyBump.contDiff
  have hfd : ContDiff ℝ ∞ (fderiv ℝ (fun z : ℂ ↦ (whitneyBump z : ℂ))) :=
    h1.fderiv_right (by simp)
  have heq : whitneyBumpDz = fun z ↦
      (2 : ℂ)⁻¹ * (fderiv ℝ (fun w ↦ (whitneyBump w : ℂ)) z 1 -
        I * fderiv ℝ (fun w ↦ (whitneyBump w : ℂ)) z I) :=
    funext fun z ↦ planarWirtingerDeriv_eq_fderiv _ z
  rw [heq]
  exact contDiff_const.mul
    (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp hfd).sub
      (contDiff_const.mul ((ContinuousLinearMap.apply ℝ ℂ I).contDiff.comp hfd)))

private lemma whitneyBumpBar_eq_zero_of_notMem {u : ℂ} (hu : u ∉ closedBall (0 : ℂ) (9 / 10)) :
    whitneyBumpBar u = 0 := by
  have hzero : (fun z : ℂ ↦ (whitneyBump z : ℂ)) =ᶠ[𝓝 u] fun _ ↦ 0 := by
    have hopen : IsOpen (closedBall (0 : ℂ) (9 / 10))ᶜ := isClosed_closedBall.isOpen_compl
    filter_upwards [hopen.mem_nhds hu] with z hz
    have hgt : whitneyBump.rOut ≤ dist z 0 := by
      simp only [whitneyBump, mem_compl_iff, mem_closedBall, not_le] at hz ⊢
      exact hz.le
    simp [whitneyBump.zero_of_le_dist hgt]
  rw [whitneyBumpBar, planarWirtingerDerivBar_eq_fderiv, hzero.fderiv_eq]
  simp

private lemma whitneyBumpDz_eq_zero_of_notMem {u : ℂ} (hu : u ∉ closedBall (0 : ℂ) (9 / 10)) :
    whitneyBumpDz u = 0 := by
  have hzero : (fun z : ℂ ↦ (whitneyBump z : ℂ)) =ᶠ[𝓝 u] fun _ ↦ 0 := by
    have hopen : IsOpen (closedBall (0 : ℂ) (9 / 10))ᶜ := isClosed_closedBall.isOpen_compl
    filter_upwards [hopen.mem_nhds hu] with z hz
    have hgt : whitneyBump.rOut ≤ dist z 0 := by
      simp only [whitneyBump, mem_compl_iff, mem_closedBall, not_le] at hz ⊢
      exact hz.le
    simp [whitneyBump.zero_of_le_dist hgt]
  rw [whitneyBumpDz, planarWirtingerDeriv_eq_fderiv, hzero.fderiv_eq]
  simp

private lemma exists_whitneyBump_bounds :
    ∃ B₀ B₁ L₀ : ℝ, 0 < B₀ ∧ 0 < B₁ ∧ 0 < L₀ ∧
      (∀ u : ℂ, ‖whitneyBumpBar u‖ ≤ B₀) ∧
      (∀ u : ℂ, ‖whitneyBumpDz u‖ ≤ B₁) ∧
      (∀ u v : ℂ, ‖whitneyBumpBar u - whitneyBumpBar v‖ ≤ L₀ * ‖u - v‖) := by
  obtain ⟨B₀', hB₀'⟩ := (isCompact_closedBall (0 : ℂ) (9 / 10)).exists_bound_of_continuousOn
    whitneyBumpBar_smooth.continuous.continuousOn
  obtain ⟨B₁', hB₁'⟩ := (isCompact_closedBall (0 : ℂ) (9 / 10)).exists_bound_of_continuousOn
    whitneyBumpDz_smooth.continuous.continuousOn
  have hfd_cont : Continuous (fderiv ℝ whitneyBumpBar) :=
    whitneyBumpBar_smooth.continuous_fderiv (by simp)
  obtain ⟨L₀', hL₀'⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hfd_cont.continuousOn
  set B₀ := max B₀' 1
  set B₁ := max B₁' 1
  set L₀ := max L₀' 1
  refine ⟨B₀, B₁, L₀, by positivity, by positivity, by positivity, fun u ↦ ?_, fun u ↦ ?_,
    fun u v ↦ ?_⟩
  · by_cases hu : u ∈ closedBall (0 : ℂ) (9 / 10)
    · exact (hB₀' u hu).trans (le_max_left _ _)
    · rw [whitneyBumpBar_eq_zero_of_notMem hu, norm_zero]; positivity
  · by_cases hu : u ∈ closedBall (0 : ℂ) (9 / 10)
    · exact (hB₁' u hu).trans (le_max_left _ _)
    · rw [whitneyBumpDz_eq_zero_of_notMem hu, norm_zero]; positivity
  · have hfd_bd : ∀ z : ℂ, ‖fderiv ℝ whitneyBumpBar z‖ ≤ L₀ := by
      intro z
      by_cases hz : z ∈ closedBall (0 : ℂ) 1
      · exact (hL₀' z hz).trans (le_max_left _ _)
      · have hopen : IsOpen (closedBall (0 : ℂ) (9 / 10))ᶜ := isClosed_closedBall.isOpen_compl
        have hz_out : z ∈ (closedBall (0 : ℂ) (9 / 10))ᶜ := fun hmem ↦
          hz (closedBall_subset_closedBall (by norm_num) hmem)
        have hzero : whitneyBumpBar =ᶠ[𝓝 z] fun _ ↦ 0 := by
          filter_upwards [hopen.mem_nhds hz_out] with w hw
          exact whitneyBumpBar_eq_zero_of_notMem hw
        rw [hzero.fderiv_eq, show fderiv ℝ (fun _ : ℂ ↦ (0 : ℂ)) z = 0 from fderiv_const_apply _,
          norm_zero]
        positivity
    have hlip := lipschitzWith_of_nnNorm_fderiv_le (C := Real.toNNReal L₀)
      (whitneyBumpBar_smooth.differentiable (by simp)) fun z ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L₀ (by positivity)]
        exact hfd_bd z
    simpa [dist_eq_norm, Real.coe_toNNReal L₀ (by positivity)] using hlip.dist_le_mul u v

/-- **Localized Whitney square Beurling–Mori `L¹` and `L²` bounds**: for any compactly supported
`k`-Beltrami solution `ρ` satisfying Gehring reverse Hölder, weak `H`-quasisymmetry, and
`L`-Lipschitz regularity on `ℝ`, there exists a constant `C_BM > 0` such that on every Whitney
square `Q = axisSquare z_Q ℓ` with `ℓ > 0` and `|z_Q.im| ≤ 2 * ℓ`, both `‖μ ∂ ρ‖` and `‖μ ∂ ρ‖²`
are integrable on `Q` and bounded by `C_BM * ∫_{B(z_Q, 19ℓ/20)} ‖μ‖`. -/
theorem exists_whitney_beurling_mori_L1_L2 {k p C_G H L : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ)
    (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hqs : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖)
    (hlip : ∀ s t : ℝ, ‖ρ s - ρ t‖ ≤ L * |s - t|) :
    ∃ C_BM : ℝ, 0 < C_BM ∧
      ∀ (z_Q : ℂ) {ℓ : ℝ}, 0 < ℓ → |z_Q.im| ≤ 2 * ℓ →
        IntegrableOn (fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖)
          (axisSquare z_Q ℓ) volume ∧
        IntegrableOn (fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖ ^ 2)
          (axisSquare z_Q ℓ) volume ∧
        (∫ z in axisSquare z_Q ℓ, ‖μ z * planarWirtingerDeriv ρ z‖) ≤
          C_BM * ∫ z in ball z_Q ((19 / 20 : ℝ) * ℓ), ‖μ z‖ ∧
        (∫ z in axisSquare z_Q ℓ, ‖μ z * planarWirtingerDeriv ρ z‖ ^ 2) ≤
          C_BM * ∫ z in ball z_Q ((19 / 20 : ℝ) * ℓ), ‖μ z‖ := by
  have hk : IsBeltramiCoeff k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff
  have hk_lt : k < 1 := hk.lt_one
  have hk_nn : 0 ≤ k := hk.nonneg
  have h1mk : 0 < 1 - k := sub_pos.mpr hk_lt
  have hp : 1 < p := hG.1
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hα_real_pos : 0 < 1 - 1 / p := by
    rw [sub_pos, div_lt_one hp_pos]; exact hp
  have hα_real_lt : 1 - 1 / p < 1 := by
    have : 0 < 1 / p := by positivity
    linarith
  set α : ℝ≥0 := Real.toNNReal (1 - 1 / p)
  have hα_coe : (α : ℝ) = 1 - 1 / p := Real.coe_toNNReal _ hα_real_pos.le
  have hα_pos : 0 < α := by rw [← NNReal.coe_pos, hα_coe]; exact hα_real_pos
  have hα_lt : α < 1 := by rw [← NNReal.coe_lt_coe, hα_coe]; exact hα_real_lt
  obtain ⟨C_H, hCH_pos, hHold_ρ⟩ := exists_holder_beltrami_closedBall hρ hG hH hL hqs hlip
  obtain ⟨C₀, hC₀_pos, hB_bd⟩ := exists_ae_norm_beurlingL2_le_of_rescaled_holder hα_pos hα_lt
  obtain ⟨B₀, B₁, L₀, hB₀_pos, hB₁_pos, hL₀_pos, hB₀, hB₁, hL₀⟩ := exists_whitneyBump_bounds
  have hwk_ρ : TauCeti.HasWeakFDerivOn volume ⊤ (ρ : ℂ → ℂ) (fderiv ℝ (ρ : ℂ → ℂ)) :=
    hasWeakFDerivOn_of_isQuasiconformalHomeomorphOn hρ.isQuasiconformalHomeomorphOn
  -- Uniform constants independent of `z_Q` and `ℓ`.
  set M_f : ℝ := B₀ * (3 * C_H)
  set H_1 : ℝ := B₀ * (3 * C_H) + (3 * C_H) * (L₀ * (2 : ℝ) ^ (1 / p))
  set H_f : ℝ := max H_1 (M_f * (10 : ℝ) ^ (1 - 1 / p))
  set C₃ : ℝ := C₀ * (H_f + M_f) + B₁ * (3 * C_H)
  have hMf_nn : 0 ≤ M_f := by positivity
  have hHf_nn : 0 ≤ H_f := by positivity
  have hC₃_nn : 0 ≤ C₃ := by positivity
  set C_BM : ℝ := max (C₃ / (1 - k)) ((C₃ / (1 - k)) ^ 2 * k) + 1
  have hCBM_pos : 0 < C_BM := by positivity
  refine ⟨C_BM, hCBM_pos, fun z_Q {ℓ} hℓ hzim ↦ ?_⟩
  have hℓ_ne : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ.ne'
  set B_Q : Set ℂ := ball z_Q ((19 / 20 : ℝ) * ℓ)
  set Q : Set ℂ := axisSquare z_Q ℓ
  -- Scaled cutoff `χ z = whitneyBump ((z - z_Q) / ℓ)` and localized `w z = χ z • (ρ z - ρ z_Q)`.
  let χ : ℂ → ℝ := fun z ↦ whitneyBump ((z - z_Q) / (ℓ : ℂ))
  let w : ℂ → ℂ := fun z ↦ χ z • (ρ z - ρ z_Q)
  let v : ℂ → ℂ := fun z ↦ (χ z : ℂ) * (μ z * planarWirtingerDeriv ρ z)
  let f : ℂ → ℂ := fun z ↦ planarWirtingerDerivBar (fun u ↦ (χ u : ℂ)) z * (ρ z - ρ z_Q)
  let g : ℂ → ℂ := fun z ↦ planarWirtingerDeriv (fun u ↦ (χ u : ℂ)) z * (ρ z - ρ z_Q)
  have hχ_smooth : ContDiff ℝ ∞ χ :=
    whitneyBump.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (ℓ : ℂ))
  have hχ_diff : Differentiable ℝ χ := hχ_smooth.differentiable (by simp)
  have hχ_one_Q : ∀ z ∈ Q, χ z = 1 := fun z hz ↦ by
    apply whitneyBump.one_of_mem_closedBall
    have hmem := axisSquare_subset_closedBall_three_fourths z_Q hℓ hz
    rw [mem_closedBall, dist_eq_norm] at hmem
    rw [mem_closedBall, dist_zero_right, norm_div, Complex.norm_of_nonneg hℓ.le, div_le_iff₀ hℓ]
    simpa [whitneyBump] using hmem
  have hχ_zero_out : ∀ z, z ∉ closedBall z_Q ((9 / 10 : ℝ) * ℓ) → χ z = 0 := fun z hz ↦ by
    apply whitneyBump.zero_of_le_dist
    rw [mem_closedBall, dist_eq_norm, not_le] at hz
    rw [dist_zero_right, norm_div, Complex.norm_of_nonneg hℓ.le, le_div_iff₀ hℓ]
    simpa [whitneyBump] using hz.le
  have hχ_bar_scale : ∀ z : ℂ, planarWirtingerDerivBar (fun u ↦ (χ u : ℂ)) z =
      (ℓ : ℂ)⁻¹ * whitneyBumpBar ((z - z_Q) / (ℓ : ℂ)) := by
    intro z
    have haff : HasFDerivAt (fun u : ℂ ↦ (u - z_Q) / (ℓ : ℂ))
        (ℓ⁻¹ • ContinuousLinearMap.id ℝ ℂ) z := by
      have h1 : (fun u : ℂ ↦ (u - z_Q) / (ℓ : ℂ)) = fun u : ℂ ↦ ℓ⁻¹ • (u - z_Q) := by
        funext u; rw [Complex.real_smul]; push_cast; ring
      rw [h1]
      exact ((hasFDerivAt_id z).sub_const z_Q).const_smul ℓ⁻¹
    have hwb_cd : ContDiff ℝ ∞ (fun u : ℂ ↦ (whitneyBump u : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp whitneyBump.contDiff
    have hwb : DifferentiableAt ℝ (fun u : ℂ ↦ (whitneyBump u : ℂ)) ((z - z_Q) / (ℓ : ℂ)) :=
      hwb_cd.differentiable (by simp) _
    have hcomp : fderiv ℝ (fun u ↦ (χ u : ℂ)) z =
        (fderiv ℝ (fun u ↦ (whitneyBump u : ℂ)) ((z - z_Q) / (ℓ : ℂ))).comp
          (ℓ⁻¹ • ContinuousLinearMap.id ℝ ℂ) :=
      (hwb.hasFDerivAt.comp z haff).fderiv
    rw [planarWirtingerDerivBar_eq_fderiv, whitneyBumpBar, planarWirtingerDerivBar_eq_fderiv, hcomp]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
    simp only [Complex.real_smul]
    push_cast; ring
  have hχ_dz_scale : ∀ z : ℂ, planarWirtingerDeriv (fun u ↦ (χ u : ℂ)) z =
      (ℓ : ℂ)⁻¹ * whitneyBumpDz ((z - z_Q) / (ℓ : ℂ)) := by
    intro z
    have haff : HasFDerivAt (fun u : ℂ ↦ (u - z_Q) / (ℓ : ℂ))
        (ℓ⁻¹ • ContinuousLinearMap.id ℝ ℂ) z := by
      have h1 : (fun u : ℂ ↦ (u - z_Q) / (ℓ : ℂ)) = fun u : ℂ ↦ ℓ⁻¹ • (u - z_Q) := by
        funext u; rw [Complex.real_smul]; push_cast; ring
      rw [h1]
      exact ((hasFDerivAt_id z).sub_const z_Q).const_smul ℓ⁻¹
    have hwb_cd : ContDiff ℝ ∞ (fun u : ℂ ↦ (whitneyBump u : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp whitneyBump.contDiff
    have hwb : DifferentiableAt ℝ (fun u ↦ (whitneyBump u : ℂ)) ((z - z_Q) / (ℓ : ℂ)) :=
      hwb_cd.differentiable (by simp) _
    have hcomp : fderiv ℝ (fun u ↦ (χ u : ℂ)) z =
        (fderiv ℝ (fun u ↦ (whitneyBump u : ℂ)) ((z - z_Q) / (ℓ : ℂ))).comp
          (ℓ⁻¹ • ContinuousLinearMap.id ℝ ℂ) :=
      (hwb.hasFDerivAt.comp z haff).fderiv
    rw [planarWirtingerDeriv_eq_fderiv, whitneyBumpDz, planarWirtingerDeriv_eq_fderiv, hcomp]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
    simp only [Complex.real_smul]
    push_cast; ring
  -- Hölder and sup-norm bounds on `ρ` over `closedBall z_Q ℓ`.
  have hρ_hold : ∀ x ∈ closedBall z_Q ℓ, ∀ y ∈ closedBall z_Q ℓ,
      ‖ρ x - ρ y‖ ≤ (3 * C_H) * ℓ ^ (1 / p) * ‖x - y‖ ^ (1 - 1 / p) := by
    intro x hx y hy
    have h := hHold_ρ z_Q hℓ x hx y hy
    have hsum : ℓ + |z_Q.im| ≤ 3 * ℓ := by linarith
    have hexp : ℓ ^ (1 / p - 1) * ℓ = ℓ ^ (1 / p) := by
      conv_lhs => arg 2; rw [← Real.rpow_one ℓ]
      rw [← Real.rpow_add hℓ]; ring_nf
    calc ‖ρ x - ρ y‖
        ≤ C_H * ℓ ^ (1 / p - 1) * (ℓ + |z_Q.im|) * ‖x - y‖ ^ (1 - 1 / p) := h
      _ ≤ C_H * ℓ ^ (1 / p - 1) * (3 * ℓ) * ‖x - y‖ ^ (1 - 1 / p) := by gcongr
      _ = (3 * C_H) * (ℓ ^ (1 / p - 1) * ℓ) * ‖x - y‖ ^ (1 - 1 / p) := by ring
      _ = (3 * C_H) * ℓ ^ (1 / p) * ‖x - y‖ ^ (1 - 1 / p) := by rw [hexp]
  have hρ_sup : ∀ x ∈ closedBall z_Q ℓ, ‖ρ x - ρ z_Q‖ ≤ (3 * C_H) * ℓ := by
    intro x hx
    have h := hρ_hold x hx z_Q (mem_closedBall_self hℓ.le)
    rw [mem_closedBall, dist_eq_norm] at hx
    have hpow : ‖x - z_Q‖ ^ (1 - 1 / p) ≤ ℓ ^ (1 - 1 / p) :=
      Real.rpow_le_rpow (norm_nonneg _) hx hα_real_pos.le
    have hmul : ℓ ^ (1 / p) * ℓ ^ (1 - 1 / p) = ℓ := by
      rw [← Real.rpow_add hℓ]; ring_nf; exact Real.rpow_one ℓ
    calc ‖ρ x - ρ z_Q‖
        ≤ (3 * C_H) * ℓ ^ (1 / p) * ‖x - z_Q‖ ^ (1 - 1 / p) := h
      _ ≤ (3 * C_H) * ℓ ^ (1 / p) * ℓ ^ (1 - 1 / p) := by gcongr
      _ = (3 * C_H) * (ℓ ^ (1 / p) * ℓ ^ (1 - 1 / p)) := by ring
      _ = (3 * C_H) * ℓ := by rw [hmul]
  -- Support, sup-norm, and rescaled Hölder bounds for `f`, plus sup-norm bound for `g`.
  have hf_supp : Function.support f ⊆ closedBall z_Q ℓ := by
    intro z hz
    by_contra hnot
    have hout : (z - z_Q) / (ℓ : ℂ) ∉ closedBall (0 : ℂ) (9 / 10) := by
      rw [mem_closedBall, dist_eq_norm, not_le] at hnot
      rw [mem_closedBall, dist_zero_right, norm_div, Complex.norm_of_nonneg hℓ.le, not_le,
        lt_div_iff₀ hℓ]
      linarith
    apply hz
    simp only [f, hχ_bar_scale z, whitneyBumpBar_eq_zero_of_notMem hout, mul_zero, zero_mul]
  have hftilde_eq : ∀ u : ℂ, f (z_Q + (ℓ : ℂ) * u) =
      whitneyBumpBar u * ((ρ (z_Q + (ℓ : ℂ) * u) - ρ z_Q) / (ℓ : ℂ)) := fun u ↦ by
    have hdiv : (z_Q + (ℓ : ℂ) * u - z_Q) / (ℓ : ℂ) = u := by field_simp [hℓ_ne]; ring
    simp only [f, hχ_bar_scale, hdiv]
    ring
  have hftilde_M : ∀ u : ℂ, ‖f (z_Q + (ℓ : ℂ) * u)‖ ≤ Real.toNNReal M_f := by
    intro u
    rw [Real.coe_toNNReal M_f hMf_nn, hftilde_eq u, norm_mul, norm_div,
      Complex.norm_of_nonneg hℓ.le]
    by_cases hu : u ∈ closedBall (0 : ℂ) (9 / 10)
    · have hmem : z_Q + (ℓ : ℂ) * u ∈ closedBall z_Q ℓ := by
        rw [mem_closedBall, dist_zero_right] at hu
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_of_nonneg hℓ.le]
        nlinarith
      have h1 := hρ_sup _ hmem
      have h2 : ‖ρ (z_Q + (ℓ : ℂ) * u) - ρ z_Q‖ / ℓ ≤ 3 * C_H := by
        rw [div_le_iff₀ hℓ]; linarith
      exact mul_le_mul (hB₀ u) h2 (by positivity) hB₀_pos.le
    · rw [whitneyBumpBar_eq_zero_of_notMem hu, norm_zero, zero_mul]; exact hMf_nn
  have hftilde_hold : HolderWith (Real.toNNReal H_f) α
      (fun u : ℂ ↦ f (z_Q + (ℓ : ℂ) * u)) := by
    rw [← holderOnWith_univ]
    refine HolderOnWith.of_dist_le fun u _ v_pt _ ↦ ?_
    rw [Real.coe_toNNReal H_f hHf_nn, hα_coe, dist_eq_norm, dist_eq_norm]
    have hball_case : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
        ‖f (z_Q + (ℓ : ℂ) * x) - f (z_Q + (ℓ : ℂ) * y)‖ ≤ H_1 * ‖x - y‖ ^ (1 - 1 / p) := by
      intro x hx y hy
      have hx' : z_Q + (ℓ : ℂ) * x ∈ closedBall z_Q ℓ := by
        rw [mem_closedBall, dist_zero_right] at hx
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_of_nonneg hℓ.le]
        nlinarith
      have hy' : z_Q + (ℓ : ℂ) * y ∈ closedBall z_Q ℓ := by
        rw [mem_closedBall, dist_zero_right] at hy
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_of_nonneg hℓ.le]
        nlinarith
      have hdiff_ρ : ‖(ρ (z_Q + (ℓ : ℂ) * x) - ρ (z_Q + (ℓ : ℂ) * y)) / (ℓ : ℂ)‖ ≤
          (3 * C_H) * ‖x - y‖ ^ (1 - 1 / p) := by
        rw [norm_div, Complex.norm_of_nonneg hℓ.le, div_le_iff₀ hℓ]
        have h1 := hρ_hold _ hx' _ hy'
        have hsub : (z_Q + (ℓ : ℂ) * x) - (z_Q + (ℓ : ℂ) * y) = (ℓ : ℂ) * (x - y) := by ring
        rw [hsub, norm_mul, Complex.norm_of_nonneg hℓ.le,
          Real.mul_rpow hℓ.le (norm_nonneg _)] at h1
        have hmul : ℓ ^ (1 / p) * ℓ ^ (1 - 1 / p) = ℓ := by
          rw [← Real.rpow_add hℓ]; ring_nf; exact Real.rpow_one ℓ
        calc ‖ρ (z_Q + (ℓ : ℂ) * x) - ρ (z_Q + (ℓ : ℂ) * y)‖
            ≤ (3 * C_H) * ℓ ^ (1 / p) * (ℓ ^ (1 - 1 / p) * ‖x - y‖ ^ (1 - 1 / p)) := h1
          _ = (3 * C_H) * (ℓ ^ (1 / p) * ℓ ^ (1 - 1 / p)) * ‖x - y‖ ^ (1 - 1 / p) := by ring
          _ = (3 * C_H) * ‖x - y‖ ^ (1 - 1 / p) * ℓ := by rw [hmul]; ring
      have hxy_le2 : ‖x - y‖ ≤ 2 := by
        rw [mem_closedBall, dist_zero_right] at hx hy
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          _ ≤ 1 + 1 := add_le_add hx hy
          _ = 2 := by norm_num
      have hlip_wb : ‖whitneyBumpBar x - whitneyBumpBar y‖ ≤
          L₀ * (2 : ℝ) ^ (1 / p) * ‖x - y‖ ^ (1 - 1 / p) := by
        have hpow_split : ‖x - y‖ = ‖x - y‖ ^ (1 / p) * ‖x - y‖ ^ (1 - 1 / p) := by
          by_cases hxy0 : ‖x - y‖ = 0
          · rw [hxy0, Real.zero_rpow (by positivity), zero_mul]
          · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy0))]
            ring_nf; exact (Real.rpow_one _).symm
        calc ‖whitneyBumpBar x - whitneyBumpBar y‖
            ≤ L₀ * ‖x - y‖ := hL₀ x y
          _ = L₀ * (‖x - y‖ ^ (1 / p) * ‖x - y‖ ^ (1 - 1 / p)) := by rw [← hpow_split]
          _ ≤ L₀ * ((2 : ℝ) ^ (1 / p) * ‖x - y‖ ^ (1 - 1 / p)) := by gcongr
          _ = L₀ * (2 : ℝ) ^ (1 / p) * ‖x - y‖ ^ (1 - 1 / p) := by ring
      have hsplit : f (z_Q + (ℓ : ℂ) * x) - f (z_Q + (ℓ : ℂ) * y) =
          whitneyBumpBar x * ((ρ (z_Q + (ℓ : ℂ) * x) - ρ (z_Q + (ℓ : ℂ) * y)) / (ℓ : ℂ)) +
          (whitneyBumpBar x - whitneyBumpBar y) * ((ρ (z_Q + (ℓ : ℂ) * y) - ρ z_Q) / (ℓ : ℂ)) := by
        rw [hftilde_eq x, hftilde_eq y]; ring
      have hy_sup : ‖(ρ (z_Q + (ℓ : ℂ) * y) - ρ z_Q) / (ℓ : ℂ)‖ ≤ 3 * C_H := by
        rw [norm_div, Complex.norm_of_nonneg hℓ.le, div_le_iff₀ hℓ]
        linarith [hρ_sup _ hy']
      calc ‖f (z_Q + (ℓ : ℂ) * x) - f (z_Q + (ℓ : ℂ) * y)‖
          ≤ ‖whitneyBumpBar x * ((ρ (z_Q + (ℓ : ℂ) * x) - ρ (z_Q + (ℓ : ℂ) * y)) / (ℓ : ℂ))‖ +
            ‖(whitneyBumpBar x - whitneyBumpBar y) *
              ((ρ (z_Q + (ℓ : ℂ) * y) - ρ z_Q) / (ℓ : ℂ))‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ = ‖whitneyBumpBar x‖ * ‖(ρ (z_Q + (ℓ : ℂ) * x) - ρ (z_Q + (ℓ : ℂ) * y)) / (ℓ : ℂ)‖ +
            ‖whitneyBumpBar x - whitneyBumpBar y‖ *
              ‖(ρ (z_Q + (ℓ : ℂ) * y) - ρ z_Q) / (ℓ : ℂ)‖ := by rw [norm_mul, norm_mul]
        _ ≤ B₀ * ((3 * C_H) * ‖x - y‖ ^ (1 - 1 / p)) +
            (L₀ * (2 : ℝ) ^ (1 / p) * ‖x - y‖ ^ (1 - 1 / p)) * (3 * C_H) :=
            add_le_add (mul_le_mul (hB₀ x) hdiff_ρ (norm_nonneg _) hB₀_pos.le)
              (mul_le_mul hlip_wb hy_sup (norm_nonneg _) (by positivity))
        _ = H_1 * ‖x - y‖ ^ (1 - 1 / p) := by simp only [H_1]; ring
    have hout_zero : ∀ x : ℂ, x ∉ closedBall (0 : ℂ) (9 / 10) → f (z_Q + (ℓ : ℂ) * x) = 0 :=
      fun x hx ↦ by rw [hftilde_eq x, whitneyBumpBar_eq_zero_of_notMem hx, zero_mul]
    by_cases hu1 : u ∈ closedBall (0 : ℂ) 1
    · by_cases hv1 : v_pt ∈ closedBall (0 : ℂ) 1
      · exact (hball_case u hu1 v_pt hv1).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
      · by_cases hu9 : u ∈ closedBall (0 : ℂ) (9 / 10)
        · have hv9 : v_pt ∉ closedBall (0 : ℂ) (9 / 10) := fun h ↦
            hv1 (closedBall_subset_closedBall (by norm_num) h)
          rw [hout_zero v_pt hv9, sub_zero]
          have hdist : (1 / 10 : ℝ) ≤ ‖u - v_pt‖ := by
            rw [mem_closedBall, dist_zero_right] at hu9 hv1
            push Not at hv1
            have htri : ‖v_pt‖ ≤ ‖u‖ + ‖u - v_pt‖ := by
              have h := norm_add_le u (v_pt - u)
              simpa [add_sub_cancel, norm_sub_rev] using h
            linarith
          have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ (1 - 1 / p) * ‖u - v_pt‖ ^ (1 - 1 / p) := by
            rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
            exact Real.one_le_rpow (by linarith) hα_real_pos.le
          have huM : ‖f (z_Q + (ℓ : ℂ) * u)‖ ≤ M_f := by
            simpa [Real.coe_toNNReal M_f hMf_nn] using hftilde_M u
          calc ‖f (z_Q + (ℓ : ℂ) * u)‖
              ≤ M_f * 1 := by linarith
            _ ≤ M_f * ((10 : ℝ) ^ (1 - 1 / p) * ‖u - v_pt‖ ^ (1 - 1 / p)) :=
                mul_le_mul_of_nonneg_left h10 hMf_nn
            _ = (M_f * (10 : ℝ) ^ (1 - 1 / p)) * ‖u - v_pt‖ ^ (1 - 1 / p) := by ring
            _ ≤ H_f * ‖u - v_pt‖ ^ (1 - 1 / p) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)
        · have hv9 : v_pt ∉ closedBall (0 : ℂ) (9 / 10) := fun h ↦
            hv1 (closedBall_subset_closedBall (by norm_num) h)
          rw [hout_zero u hu9, hout_zero v_pt hv9, sub_self, norm_zero]
          exact mul_nonneg hHf_nn (Real.rpow_nonneg (norm_nonneg _) _)
    · by_cases hv9 : v_pt ∈ closedBall (0 : ℂ) (9 / 10)
      · have hu9 : u ∉ closedBall (0 : ℂ) (9 / 10) := fun h ↦
          hu1 (closedBall_subset_closedBall (by norm_num) h)
        rw [hout_zero u hu9, zero_sub, norm_neg]
        have hdist : (1 / 10 : ℝ) ≤ ‖u - v_pt‖ := by
          rw [mem_closedBall, dist_zero_right] at hv9 hu1
          push Not at hu1
          have htri : ‖u‖ ≤ ‖v_pt‖ + ‖u - v_pt‖ := by
            have := norm_add_le v_pt (u - v_pt)
            simpa [add_sub_cancel] using this
          linarith
        have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ (1 - 1 / p) * ‖u - v_pt‖ ^ (1 - 1 / p) := by
          rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
          exact Real.one_le_rpow (by linarith) hα_real_pos.le
        have hvM : ‖f (z_Q + (ℓ : ℂ) * v_pt)‖ ≤ M_f := by
          simpa [Real.coe_toNNReal M_f hMf_nn] using hftilde_M v_pt
        calc ‖f (z_Q + (ℓ : ℂ) * v_pt)‖
            ≤ M_f * 1 := by linarith
          _ ≤ M_f * ((10 : ℝ) ^ (1 - 1 / p) * ‖u - v_pt‖ ^ (1 - 1 / p)) :=
              mul_le_mul_of_nonneg_left h10 hMf_nn
          _ = (M_f * (10 : ℝ) ^ (1 - 1 / p)) * ‖u - v_pt‖ ^ (1 - 1 / p) := by ring
          _ ≤ H_f * ‖u - v_pt‖ ^ (1 - 1 / p) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)
      · have hu9 : u ∉ closedBall (0 : ℂ) (9 / 10) := fun h ↦
          hu1 (closedBall_subset_closedBall (by norm_num) h)
        rw [hout_zero u hu9, hout_zero v_pt hv9, sub_self, norm_zero]
        exact mul_nonneg hHf_nn (Real.rpow_nonneg (norm_nonneg _) _)
  have hg_bd : ∀ z : ℂ, ‖g z‖ ≤ B₁ * (3 * C_H) := by
    intro z
    simp only [g, hχ_dz_scale z]
    by_cases hz : (z - z_Q) / (ℓ : ℂ) ∈ closedBall (0 : ℂ) (9 / 10)
    · have hmem : z ∈ closedBall z_Q ℓ := by
        rw [mem_closedBall, dist_zero_right, norm_div, Complex.norm_of_nonneg hℓ.le,
          div_le_iff₀ hℓ] at hz
        rw [mem_closedBall, dist_eq_norm]; linarith
      have h1 : ‖(ℓ : ℂ)⁻¹ * whitneyBumpDz ((z - z_Q) / (ℓ : ℂ)) * (ρ z - ρ z_Q)‖ =
          ‖whitneyBumpDz ((z - z_Q) / (ℓ : ℂ))‖ * (‖ρ z - ρ z_Q‖ / ℓ) := by
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_of_nonneg hℓ.le]; ring
      rw [h1]
      have h2 : ‖ρ z - ρ z_Q‖ / ℓ ≤ 3 * C_H := by
        rw [div_le_iff₀ hℓ]; linarith [hρ_sup z hmem]
      exact mul_le_mul (hB₁ _) h2 (by positivity) hB₁_pos.le
    · rw [whitneyBumpDz_eq_zero_of_notMem hz, mul_zero, zero_mul, norm_zero]; positivity
  -- Membership in `L²(ℂ)` for `w`, `fderiv ℝ w`, `v`, `f`, `g`, `χ * ∂ ρ`, and weak derivative.
  have hρ_sub_wk :
      TauCeti.HasWeakFDerivOn volume ⊤ (fun z ↦ ρ z - ρ z_Q) (fderiv ℝ (ρ : ℂ → ℂ)) := by
    have hconst : TauCeti.HasWeakFDerivOn volume ⊤ (fun _ : ℂ ↦ ρ z_Q) (fun _ ↦ 0) :=
      TauCeti.hasWeakFDerivOn_iff.mpr fun v ↦
        TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := (⊤ : Opens ℂ)) (v := v) (ρ z_Q)
    simpa only [Pi.sub_def, sub_zero] using hwk_ρ.sub hconst
  have hw_wk_raw := hasWeakFDerivOn_smul_of_contDiff hχ_smooth hρ_sub_wk
  have hw_fderiv_ae : fderiv ℝ w =ᵐ[volume]
      fun z ↦ (fderiv ℝ χ z).smulRight (ρ z - ρ z_Q) + χ z • fderiv ℝ (ρ : ℂ → ℂ) z := by
    have hae := hρ.isQuasiconformalHomeomorphOn.ae_differentiableAt
    rw [Measure.restrict_univ] at hae
    filter_upwards [hae] with z hz
    have h1 : HasFDerivAt χ (fderiv ℝ χ z) z := (hχ_diff z).hasFDerivAt
    have h2 : HasFDerivAt (fun u ↦ ρ u - ρ z_Q) (fderiv ℝ (ρ : ℂ → ℂ) z) z :=
      (hz.hasFDerivAt).sub_const (ρ z_Q)
    exact (h1.smul h2).fderiv.trans (add_comm _ _)
  have hw_wk : TauCeti.HasWeakFDerivOn volume ⊤ w (fderiv ℝ w) :=
    hw_wk_raw.congr_ae_deriv (by rw [Opens.coe_top, Measure.restrict_univ]; exact hw_fderiv_ae.symm)
  have hw_cpt : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z_Q ℓ) fun z hz ↦ by
      by_contra hnot
      apply hz
      have hout : z ∉ closedBall z_Q ((9 / 10 : ℝ) * ℓ) := fun h ↦
        hnot (closedBall_subset_closedBall (by linarith) h)
      simp [w, hχ_zero_out z hout]
  have hw_mem2 : MemLp w 2 volume :=
    (hχ_smooth.continuous.smul
      (ρ.continuous.sub continuous_const)).memLp_of_hasCompactSupport hw_cpt
  have hQ2_sub : closedBall z_Q ℓ ⊆ axisSquare z_Q (2 * ℓ) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_axisSquare_iff]
    exact ⟨(Complex.abs_re_le_norm (z - z_Q)).trans (by linarith),
      (Complex.abs_im_le_norm (z - z_Q)).trans (by linarith)⟩
  have hm_dz : Measurable (planarWirtingerDeriv (ρ : ℂ → ℂ)) := by
    have heq : planarWirtingerDeriv (ρ : ℂ → ℂ) = fun z ↦
        (2 : ℂ)⁻¹ * (fderiv ℝ (ρ : ℂ → ℂ) z 1 - I * fderiv ℝ (ρ : ℂ → ℂ) z I) :=
      funext fun z ↦ planarWirtingerDeriv_eq_fderiv _ z
    rw [heq]
    have hm1 : Measurable (fun z ↦ fderiv ℝ (ρ : ℂ → ℂ) z 1) :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.measurable.comp
        (measurable_fderiv ℝ (ρ : ℂ → ℂ))
    have hmI : Measurable (fun z ↦ fderiv ℝ (ρ : ℂ → ℂ) z I) :=
      (ContinuousLinearMap.apply ℝ ℂ I).continuous.measurable.comp
        (measurable_fderiv ℝ (ρ : ℂ → ℂ))
    exact (hm1.sub (measurable_const.mul hmI)).const_mul (2 : ℂ)⁻¹
  have hdz_L2_sq : IntegrableOn (fun z : ℂ ↦ ‖planarWirtingerDeriv ρ z‖ ^ 2)
      (axisSquare z_Q (2 * ℓ)) volume := by
    have h2p := integrableOn_rpow_planarWirtingerDeriv_of_satisfiesGehringReverseHolder hρ hG
      z_Q (2 * ℓ)
    have hdom : IntegrableOn (fun z : ℂ ↦ ‖planarWirtingerDeriv ρ z‖ ^ (2 * p) + 1)
        (axisSquare z_Q (2 * ℓ)) volume :=
      h2p.add (integrableOn_const (isCompact_axisSquare z_Q (2 * ℓ)).measure_lt_top.ne)
    refine hdom.mono' (hm_dz.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases h1 : ‖planarWirtingerDeriv ρ z‖ ≤ 1
    · have hsq : ‖planarWirtingerDeriv ρ z‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (planarWirtingerDeriv ρ z)]
      linarith [Real.rpow_nonneg (norm_nonneg (planarWirtingerDeriv ρ z)) (2 * p)]
    · push Not at h1
      have hpow : ‖planarWirtingerDeriv ρ z‖ ^ (2 : ℝ) ≤ ‖planarWirtingerDeriv ρ z‖ ^ (2 * p) :=
        Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
      rw [Real.rpow_two] at hpow
      linarith
  have hχdz_mem2 : MemLp (fun z ↦ (χ z : ℂ) * planarWirtingerDeriv ρ z) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun z ↦ (χ z : ℂ) * planarWirtingerDeriv ρ z) volume :=
      ((Complex.ofRealCLM.continuous.comp
        hχ_smooth.continuous).measurable.mul hm_dz).aestronglyMeasurable
    rw [← integrable_norm_rpow_iff hmeas two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hdom_on : IntegrableOn (fun z : ℂ ↦ ‖(χ z : ℂ) * planarWirtingerDeriv ρ z‖ ^ 2)
        (closedBall z_Q ℓ) volume := by
      refine (hdz_L2_sq.mono_set hQ2_sub).mono' (hmeas.restrict.norm.pow 2)
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg whitneyBump.nonneg, mul_pow]
      have hle1 : χ z ^ 2 ≤ 1 := by
        have h1 : 0 ≤ χ z := whitneyBump.nonneg
        have h2 : χ z ≤ 1 := whitneyBump.le_one
        nlinarith
      nlinarith [sq_nonneg ‖planarWirtingerDeriv ρ z‖]
    have hind : (fun z : ℂ ↦ ‖(χ z : ℂ) * planarWirtingerDeriv ρ z‖ ^ 2) =
        (closedBall z_Q ℓ).indicator (fun z : ℂ ↦ ‖(χ z : ℂ) * planarWirtingerDeriv ρ z‖ ^ 2) := by
      funext z
      by_cases hz : z ∈ closedBall z_Q ℓ
      · rw [indicator_of_mem hz]
      · have hout : z ∉ closedBall z_Q ((9 / 10 : ℝ) * ℓ) := fun h ↦
          hz (closedBall_subset_closedBall (by linarith) h)
        rw [indicator_of_notMem hz, hχ_zero_out z hout]
        simp
    rw [hind]
    exact (integrable_indicator_iff measurableSet_closedBall).mpr hdom_on
  have hv_mem2 : MemLp v 2 volume := by
    have hmeas : AEStronglyMeasurable v volume := by
      have heq : v = fun z ↦ μ z * ((χ z : ℂ) * planarWirtingerDeriv ρ z) :=
        funext fun z ↦ by simp only [v]; ring
      rw [heq]
      exact hρ.isCompactBeltramiCoeff.aestronglyMeasurable.mul hχdz_mem2.aestronglyMeasurable
    refine hχdz_mem2.norm.mono' hmeas ?_
    filter_upwards [hρ.isCompactBeltramiCoeff.ae_norm_le] with z hμ
    simp only [v, norm_mul]
    have h1 : ‖μ z‖ ≤ 1 := hμ.trans hk_lt.le
    calc ‖(χ z : ℂ)‖ * (‖μ z‖ * ‖planarWirtingerDeriv ρ z‖)
        = ‖μ z‖ * (‖(χ z : ℂ)‖ * ‖planarWirtingerDeriv ρ z‖) := by ring
      _ ≤ 1 * (‖(χ z : ℂ)‖ * ‖planarWirtingerDeriv ρ z‖) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ‖(χ z : ℂ)‖ * ‖planarWirtingerDeriv ρ z‖ := one_mul _
  have hf_cont : Continuous f := by
    have heq : f = fun z ↦ (ℓ : ℂ)⁻¹ * whitneyBumpBar ((z - z_Q) / (ℓ : ℂ)) * (ρ z - ρ z_Q) :=
      funext fun z ↦ by simp only [f, hχ_bar_scale z]
    rw [heq]
    exact (continuous_const.mul (whitneyBumpBar_smooth.continuous.comp
      ((continuous_id.sub continuous_const).div_const _))).mul (ρ.continuous.sub continuous_const)
  have hf_mem2 : MemLp f 2 volume :=
    hf_cont.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z_Q ℓ) hf_supp)
  have hg_cont : Continuous g := by
    have heq : g = fun z ↦ (ℓ : ℂ)⁻¹ * whitneyBumpDz ((z - z_Q) / (ℓ : ℂ)) * (ρ z - ρ z_Q) :=
      funext fun z ↦ by simp only [g, hχ_dz_scale z]
    rw [heq]
    exact (continuous_const.mul (whitneyBumpDz_smooth.continuous.comp
      ((continuous_id.sub continuous_const).div_const _))).mul (ρ.continuous.sub continuous_const)
  have hg_supp : Function.support g ⊆ closedBall z_Q ℓ := by
    intro z hz
    by_contra hnot
    have hout : (z - z_Q) / (ℓ : ℂ) ∉ closedBall (0 : ℂ) (9 / 10) := by
      rw [mem_closedBall, dist_eq_norm, not_le] at hnot
      rw [mem_closedBall, dist_zero_right, norm_div, Complex.norm_of_nonneg hℓ.le, not_le,
        lt_div_iff₀ hℓ]
      linarith
    apply hz
    simp only [g, hχ_dz_scale z, whitneyBumpDz_eq_zero_of_notMem hout, mul_zero, zero_mul]
  have hg_mem2 : MemLp g 2 volume :=
    hg_cont.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z_Q ℓ) hg_supp)
  have hbar_w_ae : planarWirtingerDerivBar w =ᵐ[volume] fun z ↦ v z + f z := by
    filter_upwards [hw_fderiv_ae, hρ.ae_planarWirtingerDerivBar_eq] with z hfd hbel
    have hχ_ofReal : fderiv ℝ (fun u ↦ (χ u : ℂ)) z = Complex.ofRealCLM.comp (fderiv ℝ χ z) :=
      (Complex.ofRealCLM.hasFDerivAt.comp z (hχ_diff z).hasFDerivAt).fderiv
    rw [planarWirtingerDerivBar_eq_fderiv, hfd]
    simp only [v, f, planarWirtingerDerivBar_eq_fderiv, hχ_ofReal, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, Complex.real_smul]
    rw [← hbel, planarWirtingerDerivBar_eq_fderiv]
    ring
  have hdz_w_ae : planarWirtingerDeriv w =ᵐ[volume]
      fun z ↦ (χ z : ℂ) * planarWirtingerDeriv ρ z + g z := by
    filter_upwards [hw_fderiv_ae] with z hfd
    have hχ_ofReal : fderiv ℝ (fun u ↦ (χ u : ℂ)) z = Complex.ofRealCLM.comp (fderiv ℝ χ z) :=
      (Complex.ofRealCLM.hasFDerivAt.comp z (hχ_diff z).hasFDerivAt).fderiv
    rw [planarWirtingerDeriv_eq_fderiv, hfd]
    simp only [g, planarWirtingerDeriv_eq_fderiv, hχ_ofReal, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, Complex.real_smul]
    ring
  have hbar_w_mem2 : MemLp (planarWirtingerDerivBar w) 2 volume :=
    (hv_mem2.add hf_mem2).ae_eq hbar_w_ae.symm
  have hdz_w_mem2 : MemLp (planarWirtingerDeriv w) 2 volume :=
    (hχdz_mem2.add hg_mem2).ae_eq hdz_w_ae.symm
  have hDw_mem2 : MemLp (fderiv ℝ w) 2 volume := by
    refine (hdz_w_mem2.norm.add hbar_w_mem2.norm).mono'
      (measurable_fderiv ℝ w).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    have h := norm_fderiv_le_add_wirtinger w z
    simpa [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using h
  -- Apply `beurlingL2 (bar∂ w) = ∂ w` in `L²`.
  have hBeurl_w := beurlingL2_planarWirtingerDerivBar_eq_planarWirtingerDeriv
    hw_mem2 hDw_mem2 hw_wk hbar_w_mem2 hdz_w_mem2
  have hbar_toLp : hbar_w_mem2.toLp (planarWirtingerDerivBar w) =
      hv_mem2.toLp v + hf_mem2.toLp f := by
    apply Lp.ext
    filter_upwards [hbar_w_mem2.coeFn_toLp, Lp.coeFn_add (hv_mem2.toLp v) (hf_mem2.toLp f),
      hv_mem2.coeFn_toLp, hf_mem2.coeFn_toLp, hbar_w_ae] with z h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5]
  have hdz_toLp : hdz_w_mem2.toLp (planarWirtingerDeriv w) =
      hχdz_mem2.toLp (fun z ↦ (χ z : ℂ) * planarWirtingerDeriv ρ z) + hg_mem2.toLp g := by
    apply Lp.ext
    filter_upwards [hdz_w_mem2.coeFn_toLp,
      Lp.coeFn_add (hχdz_mem2.toLp _) (hg_mem2.toLp g),
      hχdz_mem2.coeFn_toLp, hg_mem2.coeFn_toLp, hdz_w_ae] with z h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5]
  rw [hbar_toLp, hdz_toLp, map_add] at hBeurl_w
  -- Extract the a.e. identity `χ ∂ ρ = B(v) + (B(f) - g)` and bound `‖B(f) - g‖ ≤ C₃` on `B_Q`.
  have hBf_bd : ∀ᵐ z ∂volume, z ∈ closedBall z_Q (2 * ℓ) →
      ‖TauCeti.beurlingL2 ℂ (hf_mem2.toLp f) z‖ ≤ C₀ * (H_f + M_f) := by
    simpa [Real.coe_toNNReal H_f hHf_nn, Real.coe_toNNReal M_f hMf_nn] using
      hB_bd z_Q hℓ hf_supp hftilde_hold hftilde_M hf_mem2
  have hchi_dz_ae : ∀ᵐ z ∂volume,
      (χ z : ℂ) * planarWirtingerDeriv ρ z =
        TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z +
          (TauCeti.beurlingL2 ℂ (hf_mem2.toLp f) z - g z) := by
    have hEq_ae : (⇑(TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) + TauCeti.beurlingL2 ℂ (hf_mem2.toLp f)))
        =ᵐ[volume] ⇑(hχdz_mem2.toLp (fun z ↦ (χ z : ℂ) * planarWirtingerDeriv ρ z) +
          hg_mem2.toLp g) := by
      rw [hBeurl_w]
    filter_upwards [hEq_ae,
      Lp.coeFn_add (TauCeti.beurlingL2 ℂ (hv_mem2.toLp v)) (TauCeti.beurlingL2 ℂ (hf_mem2.toLp f)),
      Lp.coeFn_add (hχdz_mem2.toLp (fun z ↦ (χ z : ℂ) * planarWirtingerDeriv ρ z)) (hg_mem2.toLp g),
      hχdz_mem2.coeFn_toLp, hg_mem2.coeFn_toLp] with z hEq hL hR h1 h2
    rw [hL, hR, Pi.add_apply, Pi.add_apply, h1, h2] at hEq
    linear_combination -hEq
  -- Bound `‖v‖_{L²}` via `‖B‖_{L²→L²} ≤ 1` and `‖μ‖ ≤ k < 1`.
  have hμBQ_mem2 : MemLp (B_Q.indicator (fun z ↦ ‖μ z‖)) 2 volume := by
    have hmeas : AEStronglyMeasurable (B_Q.indicator (fun z ↦ ‖μ z‖)) volume :=
      hρ.isCompactBeltramiCoeff.aestronglyMeasurable.norm.indicator measurableSet_ball
    have hconst : MemLp (B_Q.indicator (fun _ : ℂ ↦ k)) 2 volume :=
      memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet k
        (Or.inr measure_ball_lt_top.ne)
    refine hconst.mono' hmeas ?_
    filter_upwards [hρ.isCompactBeltramiCoeff.ae_norm_le] with z hμ
    by_cases hz : z ∈ B_Q
    · simp [indicator_of_mem hz, hμ]
    · simp [indicator_of_notMem hz]
  have hv_pt_ae : ∀ᵐ z ∂volume,
      ‖v z‖ ≤ k * ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖ +
        C₃ * B_Q.indicator (fun w ↦ ‖μ w‖) z := by
    filter_upwards [hchi_dz_ae, hBf_bd, hρ.isCompactBeltramiCoeff.ae_norm_le] with z hdz hBf hμ
    by_cases hz : z ∈ B_Q
    · have hz2 : z ∈ closedBall z_Q (2 * ℓ) := by
        rw [mem_ball, dist_eq_norm] at hz
        rw [mem_closedBall, dist_eq_norm]; linarith
      have hHQ : ‖TauCeti.beurlingL2 ℂ (hf_mem2.toLp f) z - g z‖ ≤ C₃ := by
        calc ‖TauCeti.beurlingL2 ℂ (hf_mem2.toLp f) z - g z‖
            ≤ ‖TauCeti.beurlingL2 ℂ (hf_mem2.toLp f) z‖ + ‖g z‖ := norm_sub_le _ _
          _ ≤ C₀ * (H_f + M_f) + B₁ * (3 * C_H) := add_le_add (hBf hz2) (hg_bd z)
          _ = C₃ := rfl
      have hv_eq : v z = μ z * ((χ z : ℂ) * planarWirtingerDeriv ρ z) := by simp only [v]; ring
      rw [hv_eq, hdz, mul_add, indicator_of_mem hz]
      calc ‖μ z * TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z +
              μ z * (TauCeti.beurlingL2 ℂ (hf_mem2.toLp f) z - g z)‖
          ≤ ‖μ z * TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖ +
              ‖μ z * (TauCeti.beurlingL2 ℂ (hf_mem2.toLp f) z - g z)‖ := norm_add_le _ _
        _ = ‖μ z‖ * ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖ +
              ‖μ z‖ * ‖TauCeti.beurlingL2 ℂ (hf_mem2.toLp f) z - g z‖ := by rw [norm_mul, norm_mul]
        _ ≤ k * ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖ + C₃ * ‖μ z‖ := by
            have h1 := mul_le_mul_of_nonneg_right hμ
              (norm_nonneg (TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z))
            have h2 := mul_le_mul_of_nonneg_left hHQ (norm_nonneg (μ z))
            rw [mul_comm C₃]
            exact add_le_add h1 h2
    · have hout : z ∉ closedBall z_Q ((9 / 10 : ℝ) * ℓ) := fun h ↦ by
        rw [mem_closedBall, dist_eq_norm] at h
        apply hz
        rw [mem_ball, dist_eq_norm]; linarith
      rw [show v z = 0 by simp [v, hχ_zero_out z hout], norm_zero, indicator_of_notMem hz, mul_zero,
        add_zero]
      exact mul_nonneg hk_nn (norm_nonneg _)
  have hv_norm_le : ‖hv_mem2.toLp v‖ ≤ (C₃ / (1 - k)) * ‖hμBQ_mem2.toLp _‖ := by
    have h1 : eLpNorm v 2 volume ≤
        ENNReal.ofReal k * eLpNorm (TauCeti.beurlingL2 ℂ (hv_mem2.toLp v)) 2 volume +
        ENNReal.ofReal C₃ * eLpNorm (B_Q.indicator (fun w ↦ ‖μ w‖)) 2 volume := by
      have hmono : eLpNorm v 2 volume ≤
          eLpNorm ((fun z ↦ k * ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖) +
            fun z ↦ C₃ * B_Q.indicator (fun w ↦ ‖μ w‖) z) 2 volume :=
        eLpNorm_mono_ae_real hv_mem2.aestronglyMeasurable hv_pt_ae
      refine hmono.trans ((eLpNorm_add_le (p := 2) (by norm_num)).trans ?_)
      gcongr
      · rw [show (fun z ↦ k * ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖) =
            k • fun z ↦ ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖ from rfl,
          eLpNorm_const_smul, Real.eNorm_eq_ofReal hk_nn,
          eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
      · rw [show (fun z ↦ C₃ * B_Q.indicator (fun w ↦ ‖μ w‖) z) =
            C₃ • B_Q.indicator (fun w ↦ ‖μ w‖) from rfl,
          eLpNorm_const_smul, Real.eNorm_eq_ofReal hC₃_nn]
    have hB_le : ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v)‖ ≤ ‖hv_mem2.toLp v‖ := by
      simpa using ContinuousLinearMap.le_of_opNorm_le _
        (TauCeti.norm_beurlingL2_le (F := ℂ)) (hv_mem2.toLp v)
    have hrhs_ne :
        ENNReal.ofReal k * eLpNorm (TauCeti.beurlingL2 ℂ (hv_mem2.toLp v)) 2 volume +
        ENNReal.ofReal C₃ * eLpNorm (B_Q.indicator (fun w ↦ ‖μ w‖)) 2 volume ≠ (⊤ : ℝ≥0∞) :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _),
         ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμBQ_mem2.eLpNorm_ne_top⟩
    have htoReal : ‖hv_mem2.toLp v‖ ≤
        k * ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v)‖ + C₃ * ‖hμBQ_mem2.toLp _‖ := by
      rw [Lp.norm_toLp, Lp.norm_def, Lp.norm_toLp]
      calc (eLpNorm v 2 volume).toReal
          ≤ (ENNReal.ofReal k * eLpNorm (TauCeti.beurlingL2 ℂ (hv_mem2.toLp v)) 2 volume +
              ENNReal.ofReal C₃ * eLpNorm (B_Q.indicator (fun w ↦ ‖μ w‖)) 2 volume).toReal :=
            ENNReal.toReal_mono hrhs_ne h1
        _ = k * (eLpNorm (TauCeti.beurlingL2 ℂ (hv_mem2.toLp v)) 2 volume).toReal +
              C₃ * (eLpNorm (B_Q.indicator (fun w ↦ ‖μ w‖)) 2 volume).toReal := by
            rw [ENNReal.toReal_add
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμBQ_mem2.eLpNorm_ne_top),
              ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk_nn,
              ENNReal.toReal_ofReal hC₃_nn]
    have h2 : (1 - k) * ‖hv_mem2.toLp v‖ ≤ C₃ * ‖hμBQ_mem2.toLp _‖ := by
      have : k * ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v)‖ ≤ k * ‖hv_mem2.toLp v‖ :=
        mul_le_mul_of_nonneg_left hB_le hk_nn
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mk]
    linarith
  -- Compute `‖hμBQ_mem2.toLp _‖² = ∫_{B_Q} ‖μ‖²` and `‖hv_mem2.toLp v‖² = ∫ ‖v‖²`.
  have hμBQ_int : IntegrableOn (fun z : ℂ ↦ ‖μ z‖) B_Q volume := by
    refine (integrableOn_const (C := k) measure_ball_lt_top.ne).mono'
      hρ.isCompactBeltramiCoeff.aestronglyMeasurable.norm.restrict ?_
    filter_upwards [ae_restrict_of_ae hρ.isCompactBeltramiCoeff.ae_norm_le] with z hμ
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hμ
  have hμBQ_sq_int : IntegrableOn (fun z : ℂ ↦ ‖μ z‖ ^ 2) B_Q volume := by
    refine (hμBQ_int.const_mul k).mono'
      (hρ.isCompactBeltramiCoeff.aestronglyMeasurable.norm.restrict.pow 2) ?_
    filter_upwards [ae_restrict_of_ae hρ.isCompactBeltramiCoeff.ae_norm_le] with z hμ
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
  have hμBQ_norm_sq : ‖hμBQ_mem2.toLp _‖ ^ 2 = ∫ z in B_Q, ‖μ z‖ ^ 2 := by
    have hinner : ⟪hμBQ_mem2.toLp _, hμBQ_mem2.toLp _⟫_ℝ = ‖hμBQ_mem2.toLp _‖ ^ 2 :=
      real_inner_self_eq_norm_sq _
    rw [← hinner, L2.inner_def]
    calc ∫ z : ℂ, ⟪(hμBQ_mem2.toLp _ : ℂ → ℝ) z, (hμBQ_mem2.toLp _ : ℂ → ℝ) z⟫_ℝ
        = ∫ z : ℂ, B_Q.indicator (fun w ↦ ‖μ w‖ ^ 2) z := by
          refine integral_congr_ae ?_
          filter_upwards [hμBQ_mem2.coeFn_toLp] with z hz
          rw [hz, RCLike.inner_apply, conj_trivial]
          by_cases hmem : z ∈ B_Q
          · simp [indicator_of_mem hmem, sq]
          · simp [indicator_of_notMem hmem]
      _ = ∫ z in B_Q, ‖μ z‖ ^ 2 := integral_indicator measurableSet_ball
  have hμ_sq_le : ∫ z in B_Q, ‖μ z‖ ^ 2 ≤ k * ∫ z in B_Q, ‖μ z‖ := by
    rw [← integral_const_mul]
    refine integral_mono_ae hμBQ_sq_int (hμBQ_int.const_mul k) ?_
    filter_upwards [ae_restrict_of_ae hρ.isCompactBeltramiCoeff.ae_norm_le] with z hμ
    rw [sq]; exact mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
  have hv_sq_int : Integrable (fun z : ℂ ↦ ‖v z‖ ^ 2) volume := hv_mem2.norm.integrable_sq
  have hv_norm_sq : ‖hv_mem2.toLp v‖ ^ 2 = ∫ z : ℂ, ‖v z‖ ^ 2 := by
    have hvn : MemLp (fun z ↦ ‖v z‖) 2 volume := hv_mem2.norm
    have hnorm_eq : ‖hv_mem2.toLp v‖ = ‖hvn.toLp (fun z ↦ ‖v z‖)‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ hv_mem2.aestronglyMeasurable]
    rw [hnorm_eq, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hvn.coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply, conj_trivial, sq]
  have hv_eq_on_Q : ∀ z ∈ Q, ‖μ z * planarWirtingerDeriv ρ z‖ = ‖v z‖ := fun z hz ↦ by
    simp [v, hχ_one_Q z hz]
  have hL2_int_Q : IntegrableOn (fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖ ^ 2) Q volume := by
    refine hv_sq_int.integrableOn.congr_fun (fun z hz ↦ ?_) (measurableSet_axisSquare z_Q ℓ)
    dsimp only; rw [hv_eq_on_Q z hz]
  have hL1_int_Q : IntegrableOn (fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖) Q volume := by
    have hv_L1_Q : IntegrableOn (fun z ↦ ‖v z‖) Q volume := by
      have hfin : volume Q < (⊤ : ℝ≥0∞) := (isCompact_axisSquare z_Q ℓ).measure_lt_top
      have hdom : IntegrableOn (fun z : ℂ ↦ ‖v z‖ ^ 2 + 1) Q volume :=
        hv_sq_int.integrableOn.add (integrableOn_const hfin.ne)
      refine hdom.mono' hv_mem2.aestronglyMeasurable.norm.restrict (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      nlinarith [sq_nonneg (‖v z‖ - 1)]
    exact hv_L1_Q.congr_fun (fun z hz ↦ (hv_eq_on_Q z hz).symm) (measurableSet_axisSquare z_Q ℓ)
  have hQ_sub_BQ : Q ⊆ B_Q := by
    intro z hz
    have hmem := axisSquare_subset_closedBall_three_fourths z_Q hℓ hz
    rw [mem_closedBall, dist_eq_norm] at hmem
    rw [mem_ball, dist_eq_norm]
    linarith
  have hL2_bound : ∫ z in Q, ‖μ z * planarWirtingerDeriv ρ z‖ ^ 2 ≤
      C_BM * ∫ z in B_Q, ‖μ z‖ := by
    have h1 : ∫ z in Q, ‖μ z * planarWirtingerDeriv ρ z‖ ^ 2 = ∫ z in Q, ‖v z‖ ^ 2 :=
      setIntegral_congr_fun (measurableSet_axisSquare z_Q ℓ) fun z hz ↦ by
        rw [hv_eq_on_Q z hz]
    have h2 : ∫ z in Q, ‖v z‖ ^ 2 ≤ ∫ z : ℂ, ‖v z‖ ^ 2 :=
      setIntegral_le_integral hv_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have h3 : ∫ z : ℂ, ‖v z‖ ^ 2 ≤ (C₃ / (1 - k)) ^ 2 * ∫ z in B_Q, ‖μ z‖ ^ 2 := by
      rw [← hv_norm_sq, ← hμBQ_norm_sq, ← mul_pow]
      have hnn : 0 ≤ C₃ / (1 - k) * ‖hμBQ_mem2.toLp _‖ :=
        mul_nonneg (div_nonneg hC₃_nn h1mk.le) (norm_nonneg _)
      exact sq_le_sq' (by linarith [norm_nonneg (hv_mem2.toLp v)]) hv_norm_le
    have h4 : (C₃ / (1 - k)) ^ 2 * ∫ z in B_Q, ‖μ z‖ ^ 2 ≤
        (C₃ / (1 - k)) ^ 2 * k * ∫ z in B_Q, ‖μ z‖ := by
      have := mul_le_mul_of_nonneg_left hμ_sq_le (sq_nonneg (C₃ / (1 - k)))
      linarith
    have hμ_int_nn : 0 ≤ ∫ z in B_Q, ‖μ z‖ :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _
    have hC_le : (C₃ / (1 - k)) ^ 2 * k ≤ C_BM := by
      simp only [C_BM]; linarith [le_max_right (C₃ / (1 - k)) ((C₃ / (1 - k)) ^ 2 * k)]
    calc ∫ z in Q, ‖μ z * planarWirtingerDeriv ρ z‖ ^ 2
        = ∫ z in Q, ‖v z‖ ^ 2 := h1
      _ ≤ ∫ z : ℂ, ‖v z‖ ^ 2 := h2
      _ ≤ (C₃ / (1 - k)) ^ 2 * ∫ z in B_Q, ‖μ z‖ ^ 2 := h3
      _ ≤ (C₃ / (1 - k)) ^ 2 * k * ∫ z in B_Q, ‖μ z‖ := h4
      _ ≤ C_BM * ∫ z in B_Q, ‖μ z‖ := mul_le_mul_of_nonneg_right hC_le hμ_int_nn
  have hL1_bound : ∫ z in Q, ‖μ z * planarWirtingerDeriv ρ z‖ ≤
      C_BM * ∫ z in B_Q, ‖μ z‖ := by
    have hQ_pt : ∀ᵐ z ∂(volume.restrict Q),
        ‖μ z * planarWirtingerDeriv ρ z‖ ≤
          ‖μ z‖ * ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖ + C₃ * ‖μ z‖ := by
      filter_upwards [ae_restrict_of_ae hchi_dz_ae, ae_restrict_of_ae hBf_bd,
        ae_restrict_mem (measurableSet_axisSquare z_Q ℓ)] with z hdz hBf hzQ
      have hz2 : z ∈ closedBall z_Q (2 * ℓ) := by
        have hmem := axisSquare_subset_closedBall_three_fourths z_Q hℓ hzQ
        rw [mem_closedBall, dist_eq_norm] at hmem ⊢; linarith
      have hHQ : ‖TauCeti.beurlingL2 ℂ (hf_mem2.toLp f) z - g z‖ ≤ C₃ := by
        calc ‖TauCeti.beurlingL2 ℂ (hf_mem2.toLp f) z - g z‖
            ≤ ‖TauCeti.beurlingL2 ℂ (hf_mem2.toLp f) z‖ + ‖g z‖ := norm_sub_le _ _
          _ ≤ C₀ * (H_f + M_f) + B₁ * (3 * C_H) := add_le_add (hBf hz2) (hg_bd z)
          _ = C₃ := rfl
      have hdz' : planarWirtingerDeriv ρ z =
          TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z +
            (TauCeti.beurlingL2 ℂ (hf_mem2.toLp f) z - g z) := by
        simpa [hχ_one_Q z hzQ] using hdz
      rw [hdz', mul_add]
      calc ‖μ z * TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z +
              μ z * (TauCeti.beurlingL2 ℂ (hf_mem2.toLp f) z - g z)‖
          ≤ ‖μ z * TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖ +
              ‖μ z * (TauCeti.beurlingL2 ℂ (hf_mem2.toLp f) z - g z)‖ := norm_add_le _ _
        _ = ‖μ z‖ * ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖ +
              ‖μ z‖ * ‖TauCeti.beurlingL2 ℂ (hf_mem2.toLp f) z - g z‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖μ z‖ * ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖ + C₃ * ‖μ z‖ := by
            have := mul_le_mul_of_nonneg_left hHQ (norm_nonneg (μ z))
            rw [mul_comm C₃]; linarith
    have hprod_int : IntegrableOn
        (fun z : ℂ ↦ ‖μ z‖ * ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖) Q volume := by
      have h1 : MemLp (fun z : ℂ ↦ ‖μ z‖) 2 (volume.restrict Q) :=
        (memLp_congr_ae (by
          filter_upwards [ae_restrict_mem (measurableSet_axisSquare z_Q ℓ)] with z hz
          exact indicator_of_mem (hQ_sub_BQ hz) _)).mp (hμBQ_mem2.restrict Q)
      have h2 : MemLp (fun z : ℂ ↦ ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖) 2
          (volume.restrict Q) :=
        (Lp.memLp _).norm.restrict Q
      exact h1.integrable_mul h2
    have hμQ_int : IntegrableOn (fun z : ℂ ↦ ‖μ z‖) Q volume := hμBQ_int.mono_set hQ_sub_BQ
    have hcs : ∫ z in Q, ‖μ z‖ * ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖ ≤
        ‖hμBQ_mem2.toLp _‖ * ‖hv_mem2.toLp v‖ := by
      have hB_mem2 : MemLp (fun z : ℂ ↦ ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖) 2 volume :=
        (Lp.memLp _).norm
      have hmul_int : Integrable
          (fun z : ℂ ↦ B_Q.indicator (fun w ↦ ‖μ w‖) z *
            ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖) volume :=
        hμBQ_mem2.integrable_mul hB_mem2
      have hQ_le_all : ∫ z in Q, ‖μ z‖ * ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖ ≤
          ∫ z : ℂ, B_Q.indicator (fun w ↦ ‖μ w‖) z *
            ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖ := by
        have h1 : ∫ z in Q, ‖μ z‖ * ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖ =
            ∫ z in Q, B_Q.indicator (fun w ↦ ‖μ w‖) z *
              ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖ :=
          setIntegral_congr_fun (measurableSet_axisSquare z_Q ℓ) fun z hz ↦ by
            rw [indicator_of_mem (hQ_sub_BQ hz)]
        rw [h1]
        exact setIntegral_le_integral hmul_int (Eventually.of_forall fun z ↦
          mul_nonneg (indicator_nonneg (fun _ _ ↦ norm_nonneg _) z) (norm_nonneg _))
      have hcs_all : ∫ z : ℂ, B_Q.indicator (fun w ↦ ‖μ w‖) z *
            ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖ ≤
          ‖hμBQ_mem2.toLp _‖ * ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v)‖ := by
        have hinner := abs_real_inner_le_norm (hμBQ_mem2.toLp _) (hB_mem2.toLp _)
        have hinner_eq : ⟪hμBQ_mem2.toLp _, hB_mem2.toLp _⟫_ℝ =
            ∫ z : ℂ, B_Q.indicator (fun w ↦ ‖μ w‖) z *
              ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hμBQ_mem2.coeFn_toLp, hB_mem2.coeFn_toLp] with z h1 h2
          rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
        have hB_norm : ‖hB_mem2.toLp _‖ = ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v)‖ := by
          rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
        rw [hinner_eq, hB_norm] at hinner
        exact (le_abs_self _).trans hinner
      have hB_le : ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v)‖ ≤ ‖hv_mem2.toLp v‖ := by
        simpa using ContinuousLinearMap.le_of_opNorm_le _
          (TauCeti.norm_beurlingL2_le (F := ℂ)) (hv_mem2.toLp v)
      exact hQ_le_all.trans (hcs_all.trans (mul_le_mul_of_nonneg_left hB_le (norm_nonneg _)))
    have hμQ_le_BQ : ∫ z in Q, ‖μ z‖ ≤ ∫ z in B_Q, ‖μ z‖ :=
      setIntegral_mono_set hμBQ_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hQ_sub_BQ.eventuallySubset
    have hμ_int_nn : 0 ≤ ∫ z in B_Q, ‖μ z‖ :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _
    have hC_le : C₃ / (1 - k) ≤ C_BM := by
      simp only [C_BM]; linarith [le_max_left (C₃ / (1 - k)) ((C₃ / (1 - k)) ^ 2 * k)]
    have hcoef : C₃ / (1 - k) * k + C₃ = C₃ / (1 - k) := by
      have hne : 1 - k ≠ 0 := h1mk.ne'
      field_simp
      ring
    calc ∫ z in Q, ‖μ z * planarWirtingerDeriv ρ z‖
        ≤ ∫ z in Q, (‖μ z‖ * ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖ + C₃ * ‖μ z‖) :=
          integral_mono_ae hL1_int_Q (hprod_int.add (hμQ_int.const_mul C₃)) hQ_pt
      _ = (∫ z in Q, ‖μ z‖ * ‖TauCeti.beurlingL2 ℂ (hv_mem2.toLp v) z‖) +
            C₃ * ∫ z in Q, ‖μ z‖ := by
          rw [integral_add hprod_int (hμQ_int.const_mul C₃), integral_const_mul]
      _ ≤ ‖hμBQ_mem2.toLp _‖ * ‖hv_mem2.toLp v‖ + C₃ * (∫ z in B_Q, ‖μ z‖) :=
          add_le_add hcs (mul_le_mul_of_nonneg_left hμQ_le_BQ hC₃_nn)
      _ ≤ ‖hμBQ_mem2.toLp _‖ * ((C₃ / (1 - k)) * ‖hμBQ_mem2.toLp _‖) +
            C₃ * (∫ z in B_Q, ‖μ z‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hv_norm_le (norm_nonneg _)) le_rfl
      _ = (C₃ / (1 - k)) * (∫ z in B_Q, ‖μ z‖ ^ 2) + C₃ * (∫ z in B_Q, ‖μ z‖) := by
          rw [← hμBQ_norm_sq]; ring
      _ ≤ (C₃ / (1 - k)) * (k * ∫ z in B_Q, ‖μ z‖) + C₃ * (∫ z in B_Q, ‖μ z‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hμ_sq_le (div_nonneg hC₃_nn h1mk.le)) le_rfl
      _ = (C₃ / (1 - k)) * (∫ z in B_Q, ‖μ z‖) := by
          rw [← mul_assoc, ← add_mul, hcoef]
      _ ≤ C_BM * ∫ z in B_Q, ‖μ z‖ := mul_le_mul_of_nonneg_right hC_le hμ_int_nn
  exact ⟨hL1_int_Q, hL2_int_Q, hL1_bound, hL2_bound⟩

end WhitneyBeurlingMori

end Complex
