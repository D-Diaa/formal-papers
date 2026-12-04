module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.DomainBridge

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Zero-Slope Rotated $C^{1,1}$ Boundary Charts and Smooth Partitions of Unity

This module constructs zero-slope rotated $C^{1,1}$ local boundary charts and finite smooth
partitions of unity on bounded domains with uniform $C^{1,1}$ boundary regularity.
-/

public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology Manifold InnerProductSpace

/-! ### Helper Lemmas for Implicit $C^{1,1}$ Boundary Profiles -/

section RotatedChartHelpers

/-- Construct a linear isometry equivalence of `Euclid3` mapping $e_2 = (0,0,1)$ to a prescribed
unit vector $u \in \mathbb{R}^3$. -/
private lemma exists_linearIsometryEquiv_single_two (u : Euclid3) (hu : ‖u‖ = 1) :
    ∃ Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3, Q (EuclideanSpace.single 2 1) = u := by
  let e2 : Euclid3 := EuclideanSpace.single 2 1
  have he2 : ‖e2‖ = 1 := by simp [e2]
  by_cases h : u = e2
  · exact ⟨LinearIsometryEquiv.refl ℝ Euclid3, by simpa [e2] using h.symm⟩
  · let v : Euclid3 := u - e2
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr h
    let H : Submodule ℝ Euclid3 := (ℝ ∙ v)ᗮ
    let Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3 := H.reflection
    refine ⟨Q, ?_⟩
    have hv_sq : ‖v‖ ^ 2 = 2 - 2 * ⟪u, e2⟫_ℝ := by
      rw [norm_sub_sq_real, hu, he2]; ring
    have hinner : ⟪e2, v⟫_ℝ = -(‖v‖ ^ 2 / 2) := by
      rw [hv_sq, inner_sub_right, real_inner_comm, real_inner_self_eq_norm_sq, he2]; ring
    have hproj_span : (ℝ ∙ v).starProjection e2 = (⟪e2, v⟫_ℝ / ‖v‖ ^ 2) • v := by
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
      · intro w hw
        rw [Submodule.mem_span_singleton] at hw
        rcases hw with ⟨c, rfl⟩
        rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq]
        have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
        simp only [conj_trivial]
        field_simp [hvn]
        ring
    have hproj_orth : H.starProjection e2 = e2 - (ℝ ∙ v).starProjection e2 := by
      have hadd := (ℝ ∙ v).starProjection_add_starProjection_orthogonal e2
      exact eq_sub_of_add_eq' hadd
    have hQ_apply : Q e2 = e2 - (2 : ℝ) • ((ℝ ∙ v).starProjection e2) := by
      rw [Submodule.reflection_apply, hproj_orth]
      module
    rw [hQ_apply, hproj_span, hinner]
    have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
    rw [smul_smul, show (2 : ℝ) * (-(‖v‖ ^ 2 / 2) / ‖v‖ ^ 2) = -1 by field_simp [hvn]]
    simp [v]

/-- Mean-value lower bound: if $f'(s) \ge 1/2$ on $[a, b]$, then $(b - a) / 2 \le f(b) - f(a)$. -/
private lemma half_sub_le_of_deriv_ge_half {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Icc a b, ∃ d : ℝ, HasDerivAt f d s ∧ (1 : ℝ) / 2 ≤ d) :
    (1 / 2 : ℝ) * (b - a) ≤ f b - f a := by
  let h : ℝ → ℝ := fun s ↦ f s - (1 / 2 : ℝ) * s
  have hhd : ∀ s ∈ Icc a b, ∃ d : ℝ, HasDerivAt h (d - 1 / 2) s ∧ (1 : ℝ) / 2 ≤ d := by
    intro s hs
    obtain ⟨d, hd, hge⟩ := hf s hs
    refine ⟨d, ?_, hge⟩
    have hsub := hd.sub ((hasDerivAt_id s).const_mul (1 / 2 : ℝ))
    simpa only [h, Pi.sub_def, id_eq, mul_one] using hsub
  have hmono : MonotoneOn h (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun s hs ↦ (hhd s hs).choose_spec.1.continuousAt.continuousWithinAt)
      (fun s hs ↦
        (hhd s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        obtain ⟨d, hd, hge⟩ := hhd s (interior_subset hs)
        rw [hd.deriv]
        linarith)
  have hle := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  dsimp only [h] at hle
  linarith

/-- Radial projection onto a closed ball in a Hilbert space does not increase distances from
points inside the ball. -/
private lemma radial_proj_norm_sub_le {δ : ℝ} (hδ : 0 < δ) {a b : Euc2}
    (ha : ‖a‖ ≤ δ) (hb : δ ≤ ‖b‖) :
    ‖a - (δ / ‖b‖) • b‖ ≤ ‖a - b‖ := by
  have hb_pos : 0 < ‖b‖ := hδ.trans_le hb
  have hb'_norm : ‖(δ / ‖b‖) • b‖ = δ := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hδ hb_pos).le, div_mul_cancel₀ _ hb_pos.ne']
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real, hb'_norm]
  have hcs : ⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
  have hinner : ⟪a, (δ / ‖b‖) • b⟫_ℝ = (δ / ‖b‖) * ⟪a, b⟫_ℝ := by simp [inner_smul_right]
  rw [hinner]
  have hnonneg : 0 ≤ 1 - δ / ‖b‖ := by rw [sub_nonneg, div_le_one hb_pos]; exact hb
  have h1 : (1 - δ / ‖b‖) * ⟪a, b⟫_ℝ ≤ (1 - δ / ‖b‖) * (δ * ‖b‖) := by
    nlinarith [mul_le_mul_of_nonneg_right ha hb_pos.le]
  have h2 : (1 - δ / ‖b‖) * (δ * ‖b‖) = δ * ‖b‖ - δ ^ 2 := by field_simp [hb_pos.ne']
  have h3 : 2 * δ * ‖b‖ ≤ δ ^ 2 + ‖b‖ ^ 2 := by nlinarith [sq_nonneg (‖b‖ - δ)]
  nlinarith

/-- Smooth cutoff of a local $C^{1,1}$ zero-slope profile on `ball 0 ρ₁` producing a globally
compactly supported $C^{1,1}$ profile with slope $\le \varepsilon$ and a uniform Lipschitz constant
on its derivative independent of $\varepsilon$. -/
private lemma exists_cutoff_c11_profile {ρ₁ M L_d ε : ℝ}
    (hρ₁ : 0 < ρ₁) (hM : 0 < M) (hLd : 0 < L_d) (hε : 0 < ε)
    {ψ_loc : Euc2 → ℝ} {Dψ_loc : Euc2 → Euc2 →L[ℝ] ℝ}
    (hψ0 : ψ_loc 0 = 0) (hD0 : Dψ_loc 0 = 0)
    (hquad : ∀ w', ‖w'‖ ≤ ρ₁ → |ψ_loc w'| ≤ 2 * M * ‖w'‖ ^ 2)
    (hfd : ∀ w' ∈ ball (0 : Euc2) ρ₁, HasFDerivAt ψ_loc (Dψ_loc w') w')
    (hlip : ∀ a b : Euc2, ‖a‖ ≤ ρ₁ → ‖b‖ ≤ ρ₁ → ‖Dψ_loc a - Dψ_loc b‖ ≤ L_d * ‖a - b‖) :
    ∃ (δ M_lip : ℝ) (ψ : Euc2 → ℝ),
      0 < δ ∧ δ < ρ₁ ∧ 0 < M_lip ∧
      ψ 0 = 0 ∧ fderiv ℝ ψ 0 = 0 ∧
      ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      (∀ y' : Euc2, |ψ y'| ≤ ε * ‖y'‖) ∧
      (∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε) ∧
      (∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖) ∧
      (∀ y' : Euc2, ‖y'‖ ≤ δ / 2 → ψ y' = ψ_loc y') := by
  let bump : ContDiffBump (0 : Euc2) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hbump_cd : ContDiff ℝ ∞ (bump : Euc2 → ℝ) := bump.contDiff
  have hbump_cpt : HasCompactSupport (bump : Euc2 → ℝ) := bump.hasCompactSupport
  obtain ⟨C1, hC1_pos, hC1⟩ :
      ∃ C1 : ℝ, 0 < C1 ∧ ∀ x : Euc2, ‖fderiv ℝ (bump : Euc2 → ℝ) x‖ ≤ C1 := by
    have hcont : Continuous (fderiv ℝ (bump : Euc2 → ℝ)) :=
      hbump_cd.continuous_fderiv (by simp)
    obtain ⟨C1, hC1⟩ := (hbump_cpt.fderiv ℝ).exists_bound_of_continuous hcont
    exact ⟨max C1 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun x ↦ (hC1 x).trans (le_max_left _ _)⟩
  obtain ⟨C2, hC2_pos, hC2⟩ : ∃ C2 : ℝ, 0 < C2 ∧
      ∀ a b : Euc2,
        ‖fderiv ℝ (bump : Euc2 → ℝ) a - fderiv ℝ (bump : Euc2 → ℝ) b‖ ≤ C2 * ‖a - b‖ := by
    have hbump_df : ContDiff ℝ 1 (fderiv ℝ (bump : Euc2 → ℝ)) :=
      hbump_cd.fderiv_right (m := 1) (by simp)
    have hcont : Continuous (fderiv ℝ (fderiv ℝ (bump : Euc2 → ℝ))) :=
      hbump_df.continuous_fderiv one_ne_zero
    obtain ⟨C2, hC2⟩ := ((hbump_cpt.fderiv ℝ).fderiv ℝ).exists_bound_of_continuous hcont
    refine ⟨max C2 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun a b ↦ ?_⟩
    have hd : Differentiable ℝ (fderiv ℝ (bump : Euc2 → ℝ)) :=
      hbump_df.differentiable one_ne_zero
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hd x)
      (fun x _ ↦ (hC2 x).trans (le_max_left _ _)) (mem_univ b) (mem_univ a)
  let δ : ℝ := min (ρ₁ / 2) (ε / (2 * M * C1 + L_d + 1))
  have hδ_pos : 0 < δ := lt_min (half_pos hρ₁) (div_pos hε (by positivity))
  have hδ_lt_ρ₁ : δ < ρ₁ := (min_le_left _ _).trans_lt (half_lt_self hρ₁)
  let χ : Euc2 → ℝ := fun w' ↦ bump (δ⁻¹ • w')
  have hχ_one : ∀ w' : Euc2, ‖w'‖ ≤ δ / 2 → χ w' = 1 := fun w' hw' ↦ by
    apply bump.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδ_pos).le]
    have h1 := mul_le_mul_of_nonneg_left hw' (inv_pos.mpr hδ_pos).le
    rwa [show δ⁻¹ * (δ / 2) = 1 / 2 by field_simp [hδ_pos.ne']] at h1
  have hχ_zero : ∀ w' : Euc2, δ ≤ ‖w'‖ → χ w' = 0 := fun w' hw' ↦ by
    apply bump.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδ_pos).le]
    have h1 := mul_le_mul_of_nonneg_left hw' (inv_pos.mpr hδ_pos).le
    rwa [inv_mul_cancel₀ hδ_pos.ne'] at h1
  have hχ_cd : ContDiff ℝ ∞ χ := hbump_cd.comp (contDiff_id.const_smul δ⁻¹)
  have hχ_fderiv : ∀ w' : Euc2,
      fderiv ℝ χ w' = δ⁻¹ • fderiv ℝ (bump : Euc2 → ℝ) (δ⁻¹ • w') := by
    intro w'
    have hfd_χ : HasFDerivAt χ ((fderiv ℝ (bump : Euc2 → ℝ) (δ⁻¹ • w')).comp
        (δ⁻¹ • ContinuousLinearMap.id ℝ Euc2)) w' :=
      (hbump_cd.differentiable (by simp) _).hasFDerivAt.comp w'
        ((hasFDerivAt_id w').const_smul δ⁻¹)
    rw [hfd_χ.fderiv]
    ext v; simp
  have hχ_df_bd : ∀ w' : Euc2, ‖fderiv ℝ χ w'‖ ≤ C1 / δ := fun w' ↦ by
    rw [hχ_fderiv, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδ_pos).le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hC1 _) (inv_pos.mpr hδ_pos).le
  have hχ_df_lip : ∀ a b : Euc2, ‖fderiv ℝ χ a - fderiv ℝ χ b‖ ≤ (C2 / δ ^ 2) * ‖a - b‖ := by
    intro a b
    rw [hχ_fderiv, hχ_fderiv, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδ_pos).le]
    calc δ⁻¹ * ‖fderiv ℝ (bump : Euc2 → ℝ) (δ⁻¹ • a) -
            fderiv ℝ (bump : Euc2 → ℝ) (δ⁻¹ • b)‖
        ≤ δ⁻¹ * (C2 * ‖δ⁻¹ • a - δ⁻¹ • b‖) := by gcongr; exact hC2 _ _
      _ = δ⁻¹ * (C2 * (δ⁻¹ * ‖a - b‖)) := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδ_pos).le]
      _ = (C2 / δ ^ 2) * ‖a - b‖ := by ring
  have hχ_df_zero_out : ∀ w' : Euc2, δ ≤ ‖w'‖ → fderiv ℝ χ w' = 0 := by
    intro w' hw'
    by_cases hgt : δ < ‖w'‖
    · have hev : χ =ᶠ[𝓝 w'] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
        exact hχ_zero y hy.le
      rw [hev.fderiv_eq, fderiv_const_apply]
    · have heq : ‖w'‖ = δ := le_antisymm (not_lt.mp hgt) hw'
      have hcont : Continuous (fderiv ℝ χ) := hχ_cd.continuous_fderiv (by simp)
      have htend : Tendsto (fun n : ℕ ↦ (1 + (1 : ℝ) / (n + 1)) • w') atTop (𝓝 w') := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using h1.smul (tendsto_const_nhds (x := w'))
      have hlim := (hcont.tendsto w').comp htend
      have hzero_seq : ∀ n : ℕ, fderiv ℝ χ ((1 + (1 : ℝ) / (n + 1)) • w') = 0 := by
        intro n
        have hgt_n : δ < ‖(1 + (1 : ℝ) / (n + 1)) • w'‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), heq]
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          nlinarith
        have hev : χ =ᶠ[𝓝 ((1 + (1 : ℝ) / (n + 1)) • w')] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt_n] with y hy
          exact hχ_zero y hy.le
        rw [hev.fderiv_eq, fderiv_const_apply]
      simp_rw [Function.comp_def, hzero_seq] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
  let ψ : Euc2 → ℝ := fun w' ↦ χ w' * ψ_loc w'
  let Dψ : Euc2 → Euc2 →L[ℝ] ℝ := fun w' ↦
    ψ_loc w' • fderiv ℝ χ w' + χ w' • Dψ_loc w'
  have hψ_fderiv : ∀ w' : Euc2, HasFDerivAt ψ (Dψ w') w' := by
    intro w'
    by_cases hlt : ‖w'‖ < ρ₁
    · have h1 := (hχ_cd.differentiable (by simp) w').hasFDerivAt
      have h2 := hfd w' (mem_ball_zero_iff.mpr hlt)
      simpa [ψ, Dψ, add_comm] using h1.fun_mul h2
    · have hgt : δ < ‖w'‖ := hδ_lt_ρ₁.trans_le (not_lt.mp hlt)
      have hev : ψ =ᶠ[𝓝 w'] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
        simp [ψ, hχ_zero y hy.le]
      have hD0_out : Dψ w' = 0 := by
        simp [Dψ, hχ_zero w' hgt.le, hχ_df_zero_out w' hgt.le]
      rw [hD0_out]
      exact (hasFDerivAt_const (0 : ℝ) w').congr_of_eventuallyEq hev
  have hDψ_eq : fderiv ℝ ψ = Dψ := funext fun w' ↦ (hψ_fderiv w').fderiv
  have hDψ_bd : ∀ w' : Euc2, ‖Dψ w'‖ ≤ ε := by
    intro w'
    by_cases hw' : ‖w'‖ ≤ δ
    · have hw'1 : ‖w'‖ ≤ ρ₁ := hw'.trans hδ_lt_ρ₁.le
      have h1 : |ψ_loc w'| ≤ 2 * M * δ ^ 2 := (hquad w' hw'1).trans (by gcongr)
      have h2 : ‖Dψ_loc w'‖ ≤ L_d * δ := by
        have h := hlip w' 0 hw'1 (by simp [hρ₁.le])
        rw [hD0, sub_zero, sub_zero] at h
        exact h.trans (by gcongr)
      have hχ01 : 0 ≤ χ w' ∧ χ w' ≤ 1 := ⟨bump.nonneg, bump.le_one⟩
      calc ‖Dψ w'‖ ≤ ‖ψ_loc w' • fderiv ℝ χ w'‖ + ‖χ w' • Dψ_loc w'‖ := norm_add_le _ _
        _ = |ψ_loc w'| * ‖fderiv ℝ χ w'‖ + |χ w'| * ‖Dψ_loc w'‖ := by
            simp [norm_smul, Real.norm_eq_abs]
        _ ≤ (2 * M * δ ^ 2) * (C1 / δ) + 1 * (L_d * δ) := by
            gcongr
            · exact hχ_df_bd w'
            · rw [abs_of_nonneg hχ01.1]; exact hχ01.2
        _ = (2 * M * C1 + L_d) * δ := by field_simp [hδ_pos.ne']
        _ ≤ ε := by
            have hδ2 : δ ≤ ε / (2 * M * C1 + L_d + 1) := min_le_right _ _
            have hpos : (0 : ℝ) < 2 * M * C1 + L_d + 1 := by positivity
            calc (2 * M * C1 + L_d) * δ
                ≤ (2 * M * C1 + L_d + 1) * (ε / (2 * M * C1 + L_d + 1)) := by nlinarith
              _ = ε := mul_div_cancel₀ _ hpos.ne'
    · have hge : δ ≤ ‖w'‖ := le_of_not_ge hw'
      simp [Dψ, hχ_zero w' hge, hχ_df_zero_out w' hge, hε.le]
  let M_lip : ℝ := 2 * M * C2 + 2 * L_d * C1 + L_d + 1
  have hM_lip_pos : 0 < M_lip := by positivity
  have hDψ_lip_ball : ∀ a b : Euc2, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ‖Dψ a - Dψ b‖ ≤ M_lip * ‖a - b‖ := by
    intro a b ha hb
    have ha1 : ‖a‖ ≤ ρ₁ := ha.trans hδ_lt_ρ₁.le
    have hb1 : ‖b‖ ≤ ρ₁ := hb.trans hδ_lt_ρ₁.le
    have hsplit : Dψ a - Dψ b =
        (ψ_loc a - ψ_loc b) • fderiv ℝ χ a + ψ_loc b • (fderiv ℝ χ a - fderiv ℝ χ b) +
        (χ a - χ b) • Dψ_loc a + χ b • (Dψ_loc a - Dψ_loc b) := by
      ext v; simp only [Dψ, sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
    have hψ_mv : |ψ_loc a - ψ_loc b| ≤ (L_d * δ) * ‖a - b‖ := by
      have hd : ∀ x ∈ closedBall (0 : Euc2) δ, DifferentiableAt ℝ ψ_loc x := fun x hx ↦
        (hfd x (mem_ball_zero_iff.mpr
          ((mem_closedBall_zero_iff.mp hx).trans_lt hδ_lt_ρ₁))).differentiableAt
      have hbd_loc : ∀ x ∈ closedBall (0 : Euc2) δ, ‖fderiv ℝ ψ_loc x‖ ≤ L_d * δ := by
        intro x hx
        have hxδ : ‖x‖ ≤ δ := mem_closedBall_zero_iff.mp hx
        rw [(hfd x (mem_ball_zero_iff.mpr (hxδ.trans_lt hδ_lt_ρ₁))).fderiv]
        have h := hlip x 0 (hxδ.trans hδ_lt_ρ₁.le) (by simp [hρ₁.le])
        rw [hD0, sub_zero, sub_zero] at h
        exact h.trans (by gcongr)
      simpa [Real.norm_eq_abs] using
        (convex_closedBall (0 : Euc2) δ).norm_image_sub_le_of_norm_fderiv_le hd hbd_loc
          (mem_closedBall_zero_iff.mpr hb) (mem_closedBall_zero_iff.mpr ha)
    have hχ_mv : |χ a - χ b| ≤ (C1 / δ) * ‖a - b‖ := by
      simpa [Real.norm_eq_abs] using
        convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun x _ ↦ hχ_cd.differentiable (by simp) x)
          (fun x _ ↦ hχ_df_bd x) (mem_univ b) (mem_univ a)
    have hDψ_a : ‖Dψ_loc a‖ ≤ L_d * δ := by
      have h := hlip a 0 ha1 (by simp [hρ₁.le])
      rw [hD0, sub_zero, sub_zero] at h
      exact h.trans (by gcongr)
    have hψb_bd : |ψ_loc b| ≤ 2 * M * δ ^ 2 := (hquad b hb1).trans (by gcongr)
    have hχb : |χ b| ≤ 1 := by rw [abs_of_nonneg bump.nonneg]; exact bump.le_one
    rw [hsplit]
    have h1 : ‖(ψ_loc a - ψ_loc b) • fderiv ℝ χ a‖ ≤ (L_d * C1) * ‖a - b‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |ψ_loc a - ψ_loc b| * ‖fderiv ℝ χ a‖
          ≤ ((L_d * δ) * ‖a - b‖) * (C1 / δ) := by gcongr; exact hχ_df_bd a
        _ = (L_d * C1) * ‖a - b‖ := by field_simp [hδ_pos.ne']
    have h2 : ‖ψ_loc b • (fderiv ℝ χ a - fderiv ℝ χ b)‖ ≤ (2 * M * C2) * ‖a - b‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |ψ_loc b| * ‖fderiv ℝ χ a - fderiv ℝ χ b‖
          ≤ (2 * M * δ ^ 2) * ((C2 / δ ^ 2) * ‖a - b‖) := by gcongr; exact hχ_df_lip a b
        _ = (2 * M * C2) * ‖a - b‖ := by field_simp [hδ_pos.ne']
    have h3 : ‖(χ a - χ b) • Dψ_loc a‖ ≤ (L_d * C1) * ‖a - b‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |χ a - χ b| * ‖Dψ_loc a‖
          ≤ ((C1 / δ) * ‖a - b‖) * (L_d * δ) := by gcongr
        _ = (L_d * C1) * ‖a - b‖ := by field_simp [hδ_pos.ne']
    have h4 : ‖χ b • (Dψ_loc a - Dψ_loc b)‖ ≤ L_d * ‖a - b‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |χ b| * ‖Dψ_loc a - Dψ_loc b‖
          ≤ 1 * (L_d * ‖a - b‖) := by gcongr; exact hlip a b ha1 hb1
        _ = L_d * ‖a - b‖ := one_mul _
    calc ‖(ψ_loc a - ψ_loc b) • fderiv ℝ χ a + ψ_loc b • (fderiv ℝ χ a - fderiv ℝ χ b) +
            (χ a - χ b) • Dψ_loc a + χ b • (Dψ_loc a - Dψ_loc b)‖
        ≤ ‖(ψ_loc a - ψ_loc b) • fderiv ℝ χ a + ψ_loc b • (fderiv ℝ χ a - fderiv ℝ χ b) +
            (χ a - χ b) • Dψ_loc a‖ + ‖χ b • (Dψ_loc a - Dψ_loc b)‖ := norm_add_le _ _
      _ ≤ ‖(ψ_loc a - ψ_loc b) • fderiv ℝ χ a + ψ_loc b • (fderiv ℝ χ a - fderiv ℝ χ b)‖ +
            ‖(χ a - χ b) • Dψ_loc a‖ + ‖χ b • (Dψ_loc a - Dψ_loc b)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖(ψ_loc a - ψ_loc b) • fderiv ℝ χ a‖ + ‖ψ_loc b • (fderiv ℝ χ a - fderiv ℝ χ b)‖ +
            ‖(χ a - χ b) • Dψ_loc a‖ + ‖χ b • (Dψ_loc a - Dψ_loc b)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ M_lip * ‖a - b‖ := by dsimp only [M_lip]; linarith [norm_nonneg (a - b)]
  have hDψ_zero_out : ∀ w' : Euc2, δ ≤ ‖w'‖ → Dψ w' = 0 := fun w' hw' ↦ by
    simp [Dψ, hχ_zero w' hw', hχ_df_zero_out w' hw']
  have hDψ_lip_global : ∀ a b : Euc2, ‖Dψ a - Dψ b‖ ≤ M_lip * ‖a - b‖ := by
    intro a b
    by_cases ha : ‖a‖ ≤ δ
    · by_cases hb : ‖b‖ ≤ δ
      · exact hDψ_lip_ball a b ha hb
      · have hb_ge : δ ≤ ‖b‖ := le_of_not_ge hb
        have hb_pos : 0 < ‖b‖ := hδ_pos.trans_le hb_ge
        let b' : Euc2 := (δ / ‖b‖) • b
        have hb'_norm : ‖b'‖ = δ := by
          rw [norm_smul, Real.norm_of_nonneg (div_pos hδ_pos hb_pos).le,
            div_mul_cancel₀ _ hb_pos.ne']
        rw [hDψ_zero_out b hb_ge, ← hDψ_zero_out b' hb'_norm.ge]
        exact (hDψ_lip_ball a b' ha hb'_norm.le).trans
          (mul_le_mul_of_nonneg_left (radial_proj_norm_sub_le hδ_pos ha hb_ge) hM_lip_pos.le)
    · by_cases hb : ‖b‖ ≤ δ
      · rw [norm_sub_rev, norm_sub_rev a b]
        have ha_ge : δ ≤ ‖a‖ := le_of_not_ge ha
        have ha_pos : 0 < ‖a‖ := hδ_pos.trans_le ha_ge
        let a' : Euc2 := (δ / ‖a‖) • a
        have ha'_norm : ‖a'‖ = δ := by
          rw [norm_smul, Real.norm_of_nonneg (div_pos hδ_pos ha_pos).le,
            div_mul_cancel₀ _ ha_pos.ne']
        rw [hDψ_zero_out a ha_ge, ← hDψ_zero_out a' ha'_norm.ge]
        exact (hDψ_lip_ball b a' hb ha'_norm.le).trans
          (mul_le_mul_of_nonneg_left (radial_proj_norm_sub_le hδ_pos hb ha_ge) hM_lip_pos.le)
      · rw [hDψ_zero_out a (le_of_not_ge ha), hDψ_zero_out b (le_of_not_ge hb), sub_self, norm_zero]
        positivity
  have hψ_cd : ContDiff ℝ 1 ψ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun w' ↦ (hψ_fderiv w').differentiableAt, ?_⟩
    rw [hDψ_eq]
    exact (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M_lip) fun a b ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal M_lip hM_lip_pos.le] using
        hDψ_lip_global a b).continuous
  have hψ_cpt : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ) fun w' hw' ↦ by
      rw [Function.mem_support] at hw'
      rw [mem_closedBall_zero_iff]
      by_contra hgt
      exact hw' (by simp [ψ, hχ_zero w' (le_of_not_ge hgt)])
  have hψ_0 : ψ 0 = 0 := by simp [ψ, hψ0]
  have hψ_abs_le : ∀ y' : Euc2, |ψ y'| ≤ ε * ‖y'‖ := fun y' ↦ by
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (hψ_fderiv x).differentiableAt)
      (fun x _ ↦ by rw [hDψ_eq]; exact hDψ_bd x) (mem_univ 0) (mem_univ y')
    simpa [hψ_0, Real.norm_eq_abs] using hmv
  refine ⟨δ, M_lip, ψ, hδ_pos, hδ_lt_ρ₁, hM_lip_pos, hψ_0,
    by rw [hDψ_eq]; simp [Dψ, hψ0, hD0],
    hψ_cd, hψ_cpt, hψ_abs_le,
    fun y' ↦ by rw [hDψ_eq]; exact hDψ_bd y',
    fun a b ↦ by rw [hDψ_eq]; exact hDψ_lip_global a b,
    fun y' hy' ↦ by simp [ψ, hχ_one y' hy']⟩

/-- Fréchet differentiability and Lipschitz continuity of the implicit derivative for a rotated
$C^{1,1}$ graph profile $\psi_{\mathrm{loc}}$. -/
private lemma implicit_profile_fderiv_lip {M ρ₁ : ℝ} (hM : 0 < M)
    {prof : Euc2 → ℝ} (hcd : ContDiff ℝ 1 prof)
    (hbd : ∀ m ≤ 1, ∀ x : Euc2, ‖iteratedFDeriv ℝ m prof x‖ ≤ M)
    (hlip_df : ∀ a b : Euc2, ‖fderiv ℝ prof a - fderiv ℝ prof b‖ ≤ M * ‖a - b‖)
    {ν : Euclid3} (hν_norm : ‖ν‖ = 1)
    {R0 : Euclid3 ≃ₗᵢ[ℝ] Euclid3} (hR0 : R0 (EuclideanSpace.single 2 1) = ν)
    (hjoin_add : ∀ (w' : Euc2) (t : ℝ),
      @euclideanSplitJoin 3 w' t =
        @euclideanSplitJoin 3 w' 0 + t • EuclideanSpace.single 2 1)
    (hjoin_norm_le : ∀ (w' : Euc2) (t : ℝ), ‖@euclideanSplitJoin 3 w' t‖ ≤ ‖w'‖ + |t|)
    (J_tan : Euc2 →L[ℝ] Euclid3) (hJ_tan : ∀ w', J_tan w' = @euclideanSplitJoin 3 w' 0)
    (hJ_tan_norm : ∀ w', ‖J_tan w'‖ = ‖w'‖)
    {ψ_loc : Euc2 → ℝ}
    (hFw'_0 : ∀ h : Euc2,
      verticalCoord (R0 (J_tan h)) - fderiv ℝ prof 0 (tangentialCoord (R0 (J_tan h))) = 0)
    (hψ_loc_at0 : ψ_loc 0 = 0)
    (hψ_loc_zero : ∀ w', ‖w'‖ ≤ ρ₁ →
      verticalCoord (R0 (@euclideanSplitJoin 3 w' (ψ_loc w'))) -
        prof (tangentialCoord (R0 (@euclideanSplitJoin 3 w' (ψ_loc w')))) = 0)
    (hψ_loc_lip : ∀ a b : Euc2, ‖a‖ ≤ ρ₁ → ‖b‖ ≤ ρ₁ →
      |ψ_loc a - ψ_loc b| ≤ 2 * (1 + M) * ‖a - b‖)
    (hAt_ge : ∀ w', ‖w'‖ ≤ ρ₁ → (1 / 2 : ℝ) ≤
      verticalCoord ν -
        fderiv ℝ prof (tangentialCoord (R0 (@euclideanSplitJoin 3 w' (ψ_loc w'))))
          (tangentialCoord ν)) :
    ∃ (L_d : ℝ) (Dψ_loc : Euc2 → Euc2 →L[ℝ] ℝ),
      0 < L_d ∧ Dψ_loc 0 = 0 ∧
      (∀ w' ∈ ball (0 : Euc2) ρ₁, HasFDerivAt ψ_loc (Dψ_loc w') w') ∧
      (∀ a b : Euc2, ‖a‖ ≤ ρ₁ → ‖b‖ ≤ ρ₁ → ‖Dψ_loc a - Dψ_loc b‖ ≤ L_d * ‖a - b‖) := by
  let L_tan : Euclid3 →L[ℝ] Euc2 :=
    (WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearEquiv.toContinuousLinearMap
  let L_ver : Euclid3 →L[ℝ] ℝ :=
    (WithLp.fstL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearEquiv.toContinuousLinearMap
  have hL_tan : ∀ v, L_tan v = tangentialCoord v := fun _ ↦ rfl
  have hL_ver : ∀ v, L_ver v = verticalCoord v := fun _ ↦ rfl
  have h0j : @euclideanSplitJoin 3 0 0 = 0 := by
    ext i; fin_cases i <;> simp [euclideanSplitJoin_apply]
  let R0_prod : WithLp 2 (ℝ × Euc2) →L[ℝ] Euclid3 :=
    R0.toContinuousLinearEquiv.toContinuousLinearMap.comp
      tsEuc3ToProd.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let F_joint : WithLp 2 (ℝ × Euc2) → ℝ :=
    fun p ↦ L_ver (R0_prod p) - prof (L_tan (R0_prod p))
  let A_t : Euc2 → ℝ := fun w' ↦
    L_ver ν - fderiv ℝ prof (L_tan (R0 (@euclideanSplitJoin 3 w' (ψ_loc w')))) (L_tan ν)
  let B_w : Euc2 → Euc2 →L[ℝ] ℝ := fun w' ↦
    L_ver.comp (R0.toContinuousLinearEquiv.toContinuousLinearMap.comp J_tan) -
    (fderiv ℝ prof (L_tan (R0 (@euclideanSplitJoin 3 w' (ψ_loc w'))))).comp
      (L_tan.comp (R0.toContinuousLinearEquiv.toContinuousLinearMap.comp J_tan))
  let Dψ_loc : Euc2 → Euc2 →L[ℝ] ℝ := fun w' ↦ -(A_t w')⁻¹ • B_w w'
  have hψ_loc_fderiv : ∀ w' ∈ ball (0 : Euc2) ρ₁, HasFDerivAt ψ_loc (Dψ_loc w') w' := by
    intro w' hw'
    rw [mem_ball_zero_iff] at hw'
    have hw'_le : ‖w'‖ ≤ ρ₁ := hw'.le
    have hA_pos : 0 < A_t w' := lt_of_lt_of_le (by norm_num) (hAt_ge w' hw'_le)
    let p0 : WithLp 2 (ℝ × Euc2) := WithLp.toLp 2 (ψ_loc w', w')
    have hFj_fd : HasFDerivAt F_joint
        (A_t w' • WithLp.fstL 2 ℝ ℝ Euc2 + (B_w w').comp (WithLp.sndL 2 ℝ ℝ Euc2)) p0 := by
      have hfd1 : HasFDerivAt (fun p ↦ L_ver (R0_prod p)) (L_ver.comp R0_prod) p0 :=
        (L_ver.comp R0_prod).hasFDerivAt
      have hfd2 : HasFDerivAt (fun p ↦ prof (L_tan (R0_prod p)))
          ((fderiv ℝ prof (L_tan (R0_prod p0))).comp (L_tan.comp R0_prod)) p0 :=
        (hcd.differentiable one_ne_zero _).hasFDerivAt.comp p0 (L_tan.comp R0_prod).hasFDerivAt
      refine (hfd1.sub hfd2).congr_fderiv ?_
      ext q
      have hq : tsEuc3ToProd.symm q = J_tan q.snd + q.fst • EuclideanSpace.single 2 1 := by
        simpa [tsEuc3ToProd_symm_apply, hJ_tan] using hjoin_add q.snd q.fst
      have hRq : R0_prod q = R0 (J_tan q.snd) + q.fst • ν := by
        change R0 (tsEuc3ToProd.symm q) = _
        rw [hq, map_add, map_smul, hR0]
      have hRp0 : R0_prod p0 = R0 (@euclideanSplitJoin 3 w' (ψ_loc w')) := rfl
      simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
        WithLp.fstL_apply, WithLp.sndL_apply, smul_eq_mul, A_t, B_w, hRp0, hRq, map_add, map_smul]
      ring
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hFj_o := hasFDerivAt_iff_isLittleO_nhds_zero.mp hFj_fd
    let g : Euc2 → WithLp 2 (ℝ × Euc2) := fun h ↦
      WithLp.toLp 2 (ψ_loc (w' + h) - ψ_loc w', h)
    have hg_bound : ∀ᶠ h in 𝓝 (0 : Euc2), ‖g h‖ ≤ (2 * (1 + M) + 1) * ‖h‖ := by
      filter_upwards [Metric.ball_mem_nhds (0 : Euc2) (sub_pos.mpr hw')] with h hh
      rw [mem_ball_zero_iff] at hh
      have hwh_le : ‖w' + h‖ ≤ ρ₁ := (norm_add_le w' h).trans (by linarith)
      have hlip_h := hψ_loc_lip (w' + h) w' hwh_le hw'_le
      rw [add_sub_cancel_left] at hlip_h
      have hnorm_g : ‖g h‖ ≤ |ψ_loc (w' + h) - ψ_loc w'| + ‖h‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg (abs_nonneg _) (norm_nonneg _)),
          WithLp.prod_norm_sq_eq_of_L2]
        change ‖ψ_loc (w' + h) - ψ_loc w'‖ ^ 2 + ‖h‖ ^ 2 ≤ _
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_abs (ψ_loc (w' + h) - ψ_loc w'),
          abs_nonneg (ψ_loc (w' + h) - ψ_loc w'), norm_nonneg h]
      linarith
    have hg_O : g =O[𝓝 0] id := Asymptotics.isBigO_iff.mpr ⟨2 * (1 + M) + 1, hg_bound⟩
    have hg_tend : Tendsto g (𝓝 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have hpos : (0 : ℝ) < 2 * (1 + M) + 2 := by positivity
      filter_upwards [hg_bound, Metric.ball_mem_nhds (0 : Euc2) (div_pos hδ hpos)] with h hbd hhh
      rw [dist_zero_right]
      rw [mem_ball_zero_iff] at hhh
      calc ‖g h‖ ≤ (2 * (1 + M) + 1) * ‖h‖ := hbd
        _ ≤ (2 * (1 + M) + 2) * ‖h‖ := by nlinarith [norm_nonneg h]
        _ < (2 * (1 + M) + 2) * (δ / (2 * (1 + M) + 2)) := by gcongr
        _ = δ := mul_div_cancel₀ _ hpos.ne'
    have hcomp := (hFj_o.comp_tendsto hg_tend).trans_isBigO hg_O
    have hev : (fun h : Euc2 ↦ ψ_loc (w' + h) - ψ_loc w' - Dψ_loc w' h) =ᶠ[𝓝 0]
        fun h ↦ -(A_t w')⁻¹ * (F_joint (p0 + g h) - F_joint p0 -
          (A_t w' • WithLp.fstL 2 ℝ ℝ Euc2 +
            (B_w w').comp (WithLp.sndL 2 ℝ ℝ Euc2)) (g h)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Euc2) (sub_pos.mpr hw')] with h hh
      rw [mem_ball_zero_iff] at hh
      have hwh_le : ‖w' + h‖ ≤ ρ₁ := (norm_add_le w' h).trans (by linarith)
      have hp0g : p0 + g h = WithLp.toLp 2 (ψ_loc (w' + h), w' + h) := by
        apply (WithLp.ext_iff _).2
        exact Prod.ext (by simp [p0, g]) (by simp [p0, g])
      have hF1 : F_joint (p0 + g h) = 0 := by rw [hp0g]; exact hψ_loc_zero (w' + h) hwh_le
      have hF0 : F_joint p0 = 0 := hψ_loc_zero w' hw'_le
      have hfst : WithLp.fstL 2 ℝ ℝ Euc2 (g h) = ψ_loc (w' + h) - ψ_loc w' := rfl
      have hsnd : WithLp.sndL 2 ℝ ℝ Euc2 (g h) = h := rfl
      simp only [hF1, hF0, sub_zero, zero_sub, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, hfst, hsnd, smul_eq_mul, Dψ_loc]
      field_simp [hA_pos.ne']
      ring
    exact (hcomp.const_mul_left (-(A_t w')⁻¹)).congr' hev.symm EventuallyEq.rfl
  have hDψ_loc_0 : Dψ_loc 0 = 0 := by
    ext h
    have hB0 : B_w 0 h = 0 := by
      change L_ver (R0 (J_tan h)) -
        fderiv ℝ prof (L_tan (R0 (@euclideanSplitJoin 3 0 (ψ_loc 0)))) (L_tan (R0 (J_tan h))) = 0
      rw [hψ_loc_at0, h0j, map_zero, map_zero]
      exact hFw'_0 h
    change -(A_t 0)⁻¹ * B_w 0 h = 0
    rw [hB0, mul_zero]
  let L_d : ℝ := 4 * (1 + M) * M * (2 * (1 + M) + 1) + 2 * M * (2 * (1 + M) + 1)
  have hL_d_pos : 0 < L_d := by positivity
  have hDψ_loc_lip : ∀ a b : Euc2, ‖a‖ ≤ ρ₁ → ‖b‖ ≤ ρ₁ →
      ‖Dψ_loc a - Dψ_loc b‖ ≤ L_d * ‖a - b‖ := by
    intro a b ha hb
    have hAa : (1 / 2 : ℝ) ≤ A_t a := hAt_ge a ha
    have hAb : (1 / 2 : ℝ) ≤ A_t b := hAt_ge b hb
    have hp_dist : ‖L_tan (R0 (@euclideanSplitJoin 3 a (ψ_loc a))) -
        L_tan (R0 (@euclideanSplitJoin 3 b (ψ_loc b)))‖ ≤ (2 * (1 + M) + 1) * ‖a - b‖ := by
      rw [← map_sub, ← map_sub]
      refine (norm_tangentialCoord_le _).trans ?_
      rw [R0.norm_map]
      have hsub : @euclideanSplitJoin 3 a (ψ_loc a) - @euclideanSplitJoin 3 b (ψ_loc b) =
          @euclideanSplitJoin 3 (a - b) (ψ_loc a - ψ_loc b) := by
        ext i; simp [euclideanSplitJoin_apply]; split_ifs <;> rfl
      rw [hsub]
      linarith [hjoin_norm_le (a - b) (ψ_loc a - ψ_loc b), hψ_loc_lip a b ha hb]
    have hA_diff : |A_t a - A_t b| ≤ M * (2 * (1 + M) + 1) * ‖a - b‖ := by
      have heq : A_t a - A_t b =
          -(fderiv ℝ prof (L_tan (R0 (@euclideanSplitJoin 3 a (ψ_loc a)))) -
            fderiv ℝ prof (L_tan (R0 (@euclideanSplitJoin 3 b (ψ_loc b))))) (L_tan ν) := by
        simp [A_t]
      rw [heq, abs_neg, ← Real.norm_eq_abs]
      calc ‖(fderiv ℝ prof _ - fderiv ℝ prof _) (L_tan ν)‖
          ≤ ‖fderiv ℝ prof (L_tan (R0 (@euclideanSplitJoin 3 a (ψ_loc a)))) -
            fderiv ℝ prof (L_tan (R0 (@euclideanSplitJoin 3 b (ψ_loc b))))‖ * ‖L_tan ν‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * ((2 * (1 + M) + 1) * ‖a - b‖)) * 1 := by
            gcongr
            · exact (hlip_df _ _).trans (mul_le_mul_of_nonneg_left hp_dist hM.le)
            · exact (norm_tangentialCoord_le ν).trans hν_norm.le
        _ = M * (2 * (1 + M) + 1) * ‖a - b‖ := by ring
    have hB_diff : ‖B_w a - B_w b‖ ≤ M * (2 * (1 + M) + 1) * ‖a - b‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have heq : (B_w a - B_w b) v =
          -(fderiv ℝ prof (L_tan (R0 (@euclideanSplitJoin 3 a (ψ_loc a)))) -
            fderiv ℝ prof (L_tan (R0 (@euclideanSplitJoin 3 b (ψ_loc b)))))
              (L_tan (R0 (J_tan v))) := by
        simp [B_w]
      rw [heq, norm_neg]
      calc ‖(fderiv ℝ prof _ - fderiv ℝ prof _) (L_tan (R0 (J_tan v)))‖
          ≤ ‖fderiv ℝ prof _ - fderiv ℝ prof _‖ * ‖L_tan (R0 (J_tan v))‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * ((2 * (1 + M) + 1) * ‖a - b‖)) * ‖v‖ := by
            gcongr
            · exact (hlip_df _ _).trans (mul_le_mul_of_nonneg_left hp_dist hM.le)
            · exact (norm_tangentialCoord_le _).trans (by rw [R0.norm_map, hJ_tan_norm])
        _ = M * (2 * (1 + M) + 1) * ‖a - b‖ * ‖v‖ := by ring
    have hB_bd : ‖B_w b‖ ≤ 1 + M := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [B_w, sub_apply, ContinuousLinearMap.comp_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
      have h1 : ‖L_ver (R0 (J_tan v))‖ ≤ ‖v‖ := by
        rw [hL_ver, verticalCoord_apply_of_pos (by omega : 0 < 3)]
        exact (PiLp.norm_apply_le _ 2).trans (by rw [R0.norm_map, hJ_tan_norm])
      have h2 : ‖fderiv ℝ prof (L_tan (R0 (@euclideanSplitJoin 3 b (ψ_loc b))))
          (L_tan (R0 (J_tan v)))‖ ≤ M * ‖v‖ := by
        calc _ ≤ ‖fderiv ℝ prof _‖ * ‖L_tan (R0 (J_tan v))‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * ‖v‖ := by
              gcongr
              · rw [← norm_iteratedFDeriv_one]; exact hbd 1 le_rfl _
              · exact (norm_tangentialCoord_le _).trans (by rw [R0.norm_map, hJ_tan_norm])
      calc ‖L_ver (R0 (J_tan v)) - fderiv ℝ prof _ (L_tan (R0 (J_tan v)))‖
          ≤ ‖L_ver (R0 (J_tan v))‖ + ‖fderiv ℝ prof _ (L_tan (R0 (J_tan v)))‖ := norm_sub_le _ _
        _ ≤ (1 + M) * ‖v‖ := by linarith
    have hsplit : Dψ_loc a - Dψ_loc b =
        -((A_t a)⁻¹ - (A_t b)⁻¹) • B_w b - (A_t a)⁻¹ • (B_w a - B_w b) := by
      ext v
      simp only [Dψ_loc, sub_apply, smul_apply, smul_eq_mul]
      ring
    have hinv_diff : |(A_t a)⁻¹ - (A_t b)⁻¹| ≤ 4 * |A_t a - A_t b| := by
      rw [inv_sub_inv (by linarith : A_t a ≠ 0) (by linarith : A_t b ≠ 0), abs_div, abs_sub_comm,
        abs_mul, abs_of_pos (by linarith : 0 < A_t a), abs_of_pos (by linarith : 0 < A_t b),
        div_le_iff₀ (by positivity)]
      have hprod : (1 / 4 : ℝ) ≤ A_t a * A_t b := by nlinarith
      nlinarith [abs_nonneg (A_t a - A_t b), hprod]
    rw [hsplit]
    calc ‖-((A_t a)⁻¹ - (A_t b)⁻¹) • B_w b - (A_t a)⁻¹ • (B_w a - B_w b)‖
        ≤ ‖-((A_t a)⁻¹ - (A_t b)⁻¹) • B_w b‖ + ‖(A_t a)⁻¹ • (B_w a - B_w b)‖ := norm_sub_le _ _
      _ = |(A_t a)⁻¹ - (A_t b)⁻¹| * ‖B_w b‖ + (A_t a)⁻¹ * ‖B_w a - B_w b‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (by linarith : 0 < A_t a))]
      _ ≤ (4 * (M * (2 * (1 + M) + 1) * ‖a - b‖)) * (1 + M) +
            2 * (M * (2 * (1 + M) + 1) * ‖a - b‖) := by
          gcongr
          · exact hinv_diff.trans (mul_le_mul_of_nonneg_left hA_diff (by norm_num))
          · rw [inv_le_comm₀ (by linarith) two_pos]; norm_num; linarith
      _ = L_d * ‖a - b‖ := by dsimp only [L_d]; ring
  exact ⟨L_d, Dψ_loc, hL_d_pos, hDψ_loc_0, hψ_loc_fderiv, hDψ_loc_lip⟩

/-- Local implicit-function rotation of a single $C^{1,1}$ boundary graph chart so that the
rotated profile has zero slope at the origin and Lipschitz Fréchet derivative. -/
private lemma exists_zero_slope_local_profile {D : Set Euclid3} {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) {z : Euclid3} (C : BoundaryGraphChart 3)
    (hcent : C.center = z) (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 1 C.profile)
    (hbd : ∀ m ≤ 1, ∀ x : Euc2, ‖iteratedFDeriv ℝ m C.profile x‖ ≤ M)
    (hlip_df : ∀ a b : Euc2, ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M D) :
    ∃ (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ρ₀ ρ₁ L_d : ℝ)
      (ψ_loc : Euc2 → ℝ) (Dψ_loc : Euc2 → Euc2 →L[ℝ] ℝ),
      0 < ρ₀ ∧ 0 < ρ₁ ∧ ρ₁ ≤ ρ₀ ∧ 0 < L_d ∧
      ψ_loc 0 = 0 ∧ Dψ_loc 0 = 0 ∧
      (∀ w', ‖w'‖ ≤ ρ₁ → |ψ_loc w'| ≤ 2 * M * ‖w'‖ ^ 2) ∧
      (∀ w' ∈ ball (0 : Euc2) ρ₁, HasFDerivAt ψ_loc (Dψ_loc w') w') ∧
      (∀ a b : Euc2, ‖a‖ ≤ ρ₁ → ‖b‖ ≤ ρ₁ → ‖Dψ_loc a - Dψ_loc b‖ ≤ L_d * ‖a - b‖) ∧
      (∀ (w' : Euc2) (t : ℝ), ‖w'‖ ≤ ρ₁ → |t| ≤ ρ₀ →
        (z + Q (@euclideanSplitJoin 3 w' t) ∈ D ↔ ψ_loc w' < t)) := by
  let g0 : Euc2 :=
    WithLp.toLp 2 fun i : Fin 2 ↦ fderiv ℝ C.profile 0 (EuclideanSpace.single i 1)
  have hinner0 : fderiv ℝ C.profile 0 = innerSL ℝ g0 := by
    ext v
    have hv : v = ∑ i : Fin 2, v i • EuclideanSpace.single i (1 : ℝ) := by
      simpa using (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v |>.symm
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two, g0]
  have hg0_norm : ‖g0‖ = ‖fderiv ℝ C.profile 0‖ := by rw [hinner0, innerSL_apply_norm]
  let s0 : ℝ := Real.sqrt (1 + ‖g0‖ ^ 2)
  have hs0_ge1 : 1 ≤ s0 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖g0‖])
  have hs0_pos : 0 < s0 := lt_of_lt_of_le zero_lt_one hs0_ge1
  let ν : Euclid3 := s0⁻¹ • @euclideanSplitJoin 3 (-g0) 1
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs0_pos).le]
    have hsq : ‖@euclideanSplitJoin 3 (-g0) 1‖ ^ 2 = s0 ^ 2 := by
      rw [norm_sq_euclideanSplitJoin (by omega), norm_neg, one_pow, Real.sq_sqrt (by positivity)]
      ring
    have heq : ‖@euclideanSplitJoin 3 (-g0) 1‖ = s0 := by
      nlinarith [norm_nonneg (@euclideanSplitJoin 3 (-g0) 1), hs0_pos]
    rw [heq, inv_mul_cancel₀ hs0_pos.ne']
  obtain ⟨R0, hR0⟩ := exists_linearIsometryEquiv_single_two ν hν_norm
  let Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3 := R0.trans C.rotation.symm
  let F : Euc2 → ℝ → ℝ := fun w' t ↦
    let v := R0 (@euclideanSplitJoin 3 w' t)
    verticalCoord v - C.profile (tangentialCoord v)
  have h0j : @euclideanSplitJoin 3 (0 : Euc2) (0 : ℝ) = 0 := by
    ext i; simp [euclideanSplitJoin_apply]
  have hF_0 : F 0 0 = 0 := by
    simp [F, h0j, h0, show tangentialCoord (0 : Euclid3) = 0 by ext i; simp]
  let L_tan : Euclid3 →L[ℝ] Euc2 :=
    (WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearEquiv.toContinuousLinearMap
  let L_ver : Euclid3 →L[ℝ] ℝ :=
    (WithLp.fstL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearEquiv.toContinuousLinearMap
  have hL_tan : ∀ v, L_tan v = tangentialCoord v := fun _ ↦ rfl
  have hL_ver : ∀ v, L_ver v = verticalCoord v := fun _ ↦ rfl
  let e2 : Euclid3 := EuclideanSpace.single 2 1
  have hjoin_add : ∀ (w' : Euc2) (t : ℝ),
      @euclideanSplitJoin 3 w' t = @euclideanSplitJoin 3 w' 0 + t • e2 := by
    intro w' t; ext i; fin_cases i <;> simp [euclideanSplitJoin_apply, e2]
  have hjoin_norm_le : ∀ (w' : Euc2) (t : ℝ), ‖@euclideanSplitJoin 3 w' t‖ ≤ ‖w'‖ + |t| := by
    intro w' t
    have hsq := norm_sq_euclideanSplitJoin (n := 3) (by omega) w' t
    rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (abs_nonneg _)), hsq]
    nlinarith [sq_abs t, norm_nonneg w', abs_nonneg t]
  have hF_deriv_t : ∀ (w' : Euc2) (t : ℝ), HasDerivAt (F w')
      (L_ver ν - fderiv ℝ C.profile (L_tan (R0 (@euclideanSplitJoin 3 w' t))) (L_tan ν)) t := by
    intro w' t
    have hlin : HasDerivAt (fun s : ℝ ↦ R0 (@euclideanSplitJoin 3 w' s)) ν t := by
      have hfn : (fun s : ℝ ↦ R0 (@euclideanSplitJoin 3 w' s)) =
          fun s ↦ R0 (@euclideanSplitJoin 3 w' 0) + s • ν := by
        ext s; rw [hjoin_add, map_add, map_smul, hR0]
      rw [hfn]
      have h := (hasDerivAt_const t (R0 (@euclideanSplitJoin 3 w' 0))).add
        ((hasDerivAt_id t).smul_const ν)
      simpa only [Pi.add_def, zero_add, id_eq, one_smul] using h
    have h1 := L_ver.hasFDerivAt.comp_hasDerivAt t hlin
    have h2 := (hcd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (L_tan.hasFDerivAt.comp_hasDerivAt t hlin)
    exact h1.sub h2
  have hFt_0 : L_ver ν - fderiv ℝ C.profile 0 (L_tan ν) = s0 := by
    have hLver_ν : L_ver ν = s0⁻¹ := by simp [hL_ver, ν, euclideanSplitJoin_apply]
    have hLtan_ν : L_tan ν = s0⁻¹ • (-g0) := by
      ext i; simp [hL_tan, ν, tangentialCoord_apply, euclideanSplitJoin_apply, i.isLt]
    have hf_g0 : fderiv ℝ C.profile 0 g0 = ‖g0‖ ^ 2 := by
      rw [hinner0, innerSL_apply_apply, real_inner_self_eq_norm_sq]
    rw [hLver_ν, hLtan_ν, map_smul, map_neg, hf_g0, smul_eq_mul, mul_neg, sub_neg_eq_add]
    have hsq : s0 ^ 2 = 1 + ‖g0‖ ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [hs0_pos.ne']
    linarith
  let ρ₀ : ℝ := min (r₀ / 4) (1 / (8 * M + 4))
  have hρ₀_pos : 0 < ρ₀ := lt_min (by positivity) (by positivity)
  have hR0_cyl : ∀ (w' : Euc2) (t : ℝ), ‖w'‖ ≤ ρ₀ → |t| ≤ ρ₀ →
      R0 (@euclideanSplitJoin 3 w' t) ∈ boundaryCylinder 3 r₀ M := by
    intro w' t hw' ht
    have hnorm : ‖R0 (@euclideanSplitJoin 3 w' t)‖ ≤ 2 * ρ₀ := by
      rw [R0.norm_map]; linarith [hjoin_norm_le w' t]
    have h2ρ : 2 * ρ₀ < r₀ := by linarith [min_le_left (r₀ / 4) (1 / (8 * M + 4))]
    rw [mem_boundaryCylinder]
    refine ⟨(norm_tangentialCoord_le _).trans_lt (hnorm.trans_lt h2ρ), ?_⟩
    have hv_le : |verticalCoord (R0 (@euclideanSplitJoin 3 w' t))| ≤
        ‖R0 (@euclideanSplitJoin 3 w' t)‖ := by
      rw [verticalCoord_apply_of_pos (by omega : 0 < 3), ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le _ 2
    calc |verticalCoord (R0 (@euclideanSplitJoin 3 w' t))| ≤ 2 * ρ₀ := hv_le.trans hnorm
      _ < r₀ := h2ρ
      _ ≤ (2 * M + 2) * r₀ := by nlinarith
  have hFt_ge : ∀ (w' : Euc2) (t : ℝ), ‖w'‖ ≤ ρ₀ → |t| ≤ ρ₀ →
      (1 : ℝ) / 2 ≤ L_ver ν -
        fderiv ℝ C.profile (L_tan (R0 (@euclideanSplitJoin 3 w' t))) (L_tan ν) := by
    intro w' t hw' ht
    have hnorm : ‖L_tan (R0 (@euclideanSplitJoin 3 w' t))‖ ≤ 2 * ρ₀ := by
      refine (norm_tangentialCoord_le _).trans ?_
      rw [R0.norm_map]; linarith [hjoin_norm_le w' t]
    have hdiff : |fderiv ℝ C.profile (L_tan (R0 (@euclideanSplitJoin 3 w' t))) (L_tan ν) -
        fderiv ℝ C.profile 0 (L_tan ν)| ≤ 1 / 2 := by
      have heq : fderiv ℝ C.profile (L_tan (R0 (@euclideanSplitJoin 3 w' t))) (L_tan ν) -
          fderiv ℝ C.profile 0 (L_tan ν) =
          (fderiv ℝ C.profile (L_tan (R0 (@euclideanSplitJoin 3 w' t))) -
            fderiv ℝ C.profile 0) (L_tan ν) := rfl
      rw [heq, ← Real.norm_eq_abs]
      calc ‖(fderiv ℝ C.profile (L_tan (R0 (@euclideanSplitJoin 3 w' t))) -
            fderiv ℝ C.profile 0) (L_tan ν)‖
          ≤ ‖fderiv ℝ C.profile (L_tan (R0 (@euclideanSplitJoin 3 w' t))) -
            fderiv ℝ C.profile 0‖ * ‖L_tan ν‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * ‖L_tan (R0 (@euclideanSplitJoin 3 w' t)) - 0‖) * 1 := by
            gcongr
            · exact hlip_df _ 0
            · exact (norm_tangentialCoord_le ν).trans hν_norm.le
        _ ≤ M * (2 * ρ₀) := by rw [sub_zero, mul_one]; gcongr
        _ ≤ 1 / 2 := by
            have h1 : ρ₀ ≤ 1 / (8 * M + 4) := min_le_right _ _
            have hpos : (0 : ℝ) < 8 * M + 4 := by linarith
            have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * M)
            have h2 : 2 * M * (1 / (8 * M + 4)) ≤ 1 / 2 := by
              rw [mul_one_div, div_le_div_iff₀ hpos two_pos]; linarith
            linarith
    linarith [(abs_le.mp hdiff).2, hFt_0, hs0_ge1]
  have hF_step : ∀ (w' : Euc2) (a b : ℝ), ‖w'‖ ≤ ρ₀ → -ρ₀ ≤ a → b ≤ ρ₀ → a ≤ b →
      (1 / 2 : ℝ) * (b - a) ≤ F w' b - F w' a := fun w' a b hw' ha hb hab ↦
    half_sub_le_of_deriv_ge_half hab fun s hs ↦
      ⟨_, hF_deriv_t w' s, hFt_ge w' s hw' (abs_le.mpr ⟨ha.trans hs.1, hs.2.trans hb⟩)⟩
  let J_tan : Euc2 →L[ℝ] Euclid3 :=
    LinearMap.mkContinuous
      { toFun := fun w' ↦ @euclideanSplitJoin 3 w' 0
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp [euclideanSplitJoin_apply]
        map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp [euclideanSplitJoin_apply] }
      1 (fun w' ↦ by
        rw [one_mul]
        have hsq := norm_sq_euclideanSplitJoin (n := 3) (by omega) w' 0
        have heq : ‖@euclideanSplitJoin 3 w' 0‖ ^ 2 = ‖w'‖ ^ 2 := by linarith
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq.le)
  have hJ_tan : ∀ w', J_tan w' = @euclideanSplitJoin 3 w' 0 := fun _ ↦ rfl
  have hJ_tan_norm : ∀ w', ‖J_tan w'‖ = ‖w'‖ := fun w' ↦ by
    rw [hJ_tan, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sq_euclideanSplitJoin (by omega)]
    ring
  have hFw'_0 : ∀ h : Euc2,
      L_ver (R0 (J_tan h)) - fderiv ℝ C.profile 0 (L_tan (R0 (J_tan h))) = 0 := by
    intro h
    have horth : ⟪R0 (J_tan h), ν⟫_ℝ = 0 := by
      rw [← hR0, R0.inner_map_map, hJ_tan]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [euclideanSplitJoin_apply]
    have hinner_eq : ⟪R0 (J_tan h), @euclideanSplitJoin 3 (-g0) 1⟫_ℝ = 0 := by
      have h1 := congrArg (s0 * ·) horth
      simp only [ν, inner_smul_right, mul_zero] at h1
      rwa [← mul_assoc, mul_inv_cancel₀ hs0_pos.ne', one_mul] at h1
    have hinner_f : fderiv ℝ C.profile 0 (L_tan (R0 (J_tan h))) =
        ⟪L_tan (R0 (J_tan h)), g0⟫_ℝ := by
      rw [hinner0, innerSL_apply_apply, real_inner_comm]
    rw [hinner_f]
    have hexpand : ⟪R0 (J_tan h), @euclideanSplitJoin 3 (-g0) 1⟫_ℝ =
        L_ver (R0 (J_tan h)) - ⟪L_tan (R0 (J_tan h)), g0⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
      simp [hL_ver, hL_tan, tangentialCoord_apply, euclideanSplitJoin_apply]
      ring
    linarith
  have hF_zero_bound : ∀ w' : Euc2, |F w' 0| ≤ M * ‖w'‖ ^ 2 := by
    intro w'
    let φ1 : ℝ → ℝ := fun s ↦ F (s • w') 0
    have hφ1_deriv : ∀ s : ℝ, HasDerivAt φ1
        (L_ver (R0 (J_tan w')) -
          fderiv ℝ C.profile (L_tan (R0 (J_tan (s • w')))) (L_tan (R0 (J_tan w')))) s := by
      intro s
      have hlin : HasDerivAt (fun r : ℝ ↦ R0 (J_tan (r • w'))) (R0 (J_tan w')) s := by
        have hfn : (fun r : ℝ ↦ R0 (J_tan (r • w'))) = fun r ↦ r • R0 (J_tan w') := by
          ext r; simp [map_smul]
        rw [hfn]
        simpa using (hasDerivAt_id s).smul_const (R0 (J_tan w'))
      exact (L_ver.hasFDerivAt.comp_hasDerivAt s hlin).sub
        ((hcd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
          (L_tan.hasFDerivAt.comp_hasDerivAt s hlin))
    have hφ1_bd : ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv φ1 s‖ ≤ M * ‖w'‖ ^ 2 := by
      intro s hs
      rw [(hφ1_deriv s).deriv, Real.norm_eq_abs]
      have hsub := hFw'_0 w'
      have heq : L_ver (R0 (J_tan w')) -
            fderiv ℝ C.profile (L_tan (R0 (J_tan (s • w')))) (L_tan (R0 (J_tan w'))) =
          -(fderiv ℝ C.profile (L_tan (R0 (J_tan (s • w')))) - fderiv ℝ C.profile 0)
            (L_tan (R0 (J_tan w'))) := by
        simp only [sub_apply]; linarith
      rw [heq, abs_neg, ← Real.norm_eq_abs]
      calc ‖(fderiv ℝ C.profile (L_tan (R0 (J_tan (s • w')))) - fderiv ℝ C.profile 0)
            (L_tan (R0 (J_tan w')))‖
          ≤ ‖fderiv ℝ C.profile (L_tan (R0 (J_tan (s • w')))) - fderiv ℝ C.profile 0‖ *
            ‖L_tan (R0 (J_tan w'))‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * ‖L_tan (R0 (J_tan (s • w'))) - 0‖) * ‖w'‖ := by
            gcongr
            · exact hlip_df _ 0
            · exact (norm_tangentialCoord_le _).trans (by rw [R0.norm_map, hJ_tan_norm])
        _ ≤ (M * ‖w'‖) * ‖w'‖ := by
            rw [sub_zero]; gcongr
            calc ‖L_tan (R0 (J_tan (s • w')))‖ ≤ ‖R0 (J_tan (s • w'))‖ := norm_tangentialCoord_le _
              _ = |s| * ‖w'‖ := by rw [R0.norm_map, hJ_tan_norm, norm_smul, Real.norm_eq_abs]
              _ ≤ 1 * ‖w'‖ := by gcongr; rw [abs_of_nonneg hs.1]; exact hs.2
              _ = ‖w'‖ := one_mul _
        _ = M * ‖w'‖ ^ 2 := by ring
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun s _ ↦ (hφ1_deriv s).differentiableAt) hφ1_bd (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
    simpa [φ1, hF_0, Real.norm_eq_abs] using hmv
  let ρ₁ : ℝ := min ρ₀ (1 / (4 * M + 4))
  have hρ₁_pos : 0 < ρ₁ := lt_min hρ₀_pos (by positivity)
  have hρ₁_le : ρ₁ ≤ ρ₀ := min_le_left _ _
  have hF_sign : ∀ w' : Euc2, ‖w'‖ ≤ ρ₁ → F w' (-ρ₀) < 0 ∧ 0 < F w' ρ₀ := by
    intro w' hw'
    have hF0_bd : |F w' 0| ≤ M * ρ₁ * ρ₀ := by
      calc |F w' 0| ≤ M * ‖w'‖ ^ 2 := hF_zero_bound w'
        _ = M * ‖w'‖ * ‖w'‖ := by ring
        _ ≤ M * ρ₁ * ρ₀ := by gcongr; exact hw'.trans hρ₁_le
    have hMρ₁ : M * ρ₁ < 1 / 2 := by
      have h1 : ρ₁ ≤ 1 / (4 * M + 4) := min_le_right _ _
      have hpos : (0 : ℝ) < 4 * M + 4 := by linarith
      calc M * ρ₁ ≤ M * (1 / (4 * M + 4)) := by gcongr
        _ < 1 / 2 := by rw [mul_one_div, div_lt_div_iff₀ hpos two_pos]; linarith
    have hpos_part := hF_step w' 0 ρ₀ (hw'.trans hρ₁_le) (by linarith) le_rfl hρ₀_pos.le
    have hneg_part := hF_step w' (-ρ₀) 0 (hw'.trans hρ₁_le) le_rfl hρ₀_pos.le (by linarith)
    have hF0_abs := abs_le.mp hF0_bd
    constructor <;> nlinarith
  have hF_strictMono : ∀ w' : Euc2, ‖w'‖ ≤ ρ₀ → StrictMonoOn (F w') (Icc (-ρ₀) ρ₀) := by
    intro w' hw'
    refine strictMonoOn_of_deriv_pos (convex_Icc (-ρ₀) ρ₀)
      (fun s _ ↦ (hF_deriv_t w' s).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [(hF_deriv_t w' s).deriv]
    linarith [hFt_ge w' s hw' (abs_le.mpr (interior_subset hs))]
  have hexists_root : ∀ w' : Euc2, ‖w'‖ ≤ ρ₁ → ∃ t ∈ Ioo (-ρ₀) ρ₀, F w' t = 0 := by
    intro w' hw'
    have hcont : ContinuousOn (F w') (Icc (-ρ₀) ρ₀) :=
      fun s _ ↦ (hF_deriv_t w' s).continuousAt.continuousWithinAt
    have ⟨hneg, hpos⟩ := hF_sign w' hw'
    exact intermediate_value_Ioo (by linarith : -ρ₀ ≤ ρ₀) hcont ⟨hneg, hpos⟩
  classical
  let ψ_loc : Euc2 → ℝ := fun w' ↦ if h : ‖w'‖ ≤ ρ₁ then (hexists_root w' h).choose else 0
  have hψ_loc_mem : ∀ w', ‖w'‖ ≤ ρ₁ → ψ_loc w' ∈ Ioo (-ρ₀) ρ₀ := fun w' hw' ↦ by
    simp only [ψ_loc, hw', ↓reduceDIte]; exact (hexists_root w' hw').choose_spec.1
  have hψ_loc_zero : ∀ w', ‖w'‖ ≤ ρ₁ → F w' (ψ_loc w') = 0 := fun w' hw' ↦ by
    simp only [ψ_loc, hw', ↓reduceDIte]; exact (hexists_root w' hw').choose_spec.2
  have hψ_loc_at0 : ψ_loc 0 = 0 := by
    have h0le : ‖(0 : Euc2)‖ ≤ ρ₁ := by simp [hρ₁_pos.le]
    exact (hF_strictMono 0 (by simp [hρ₀_pos.le])).injOn
      (Ioo_subset_Icc_self (hψ_loc_mem 0 h0le)) ⟨by linarith, hρ₀_pos.le⟩
      ((hψ_loc_zero 0 h0le).trans hF_0.symm)
  have hψ_loc_quad : ∀ w', ‖w'‖ ≤ ρ₁ → |ψ_loc w'| ≤ 2 * M * ‖w'‖ ^ 2 := by
    intro w' hw'
    have ht_mem := hψ_loc_mem w' hw'
    have hF0 := abs_le.mp (hF_zero_bound w')
    have hFt0 := hψ_loc_zero w' hw'
    rcases le_total 0 (ψ_loc w') with hnonneg | hnonpos
    · have := hF_step w' 0 (ψ_loc w') (hw'.trans hρ₁_le) (by linarith) ht_mem.2.le hnonneg
      rw [abs_of_nonneg hnonneg]; linarith
    · have := hF_step w' (ψ_loc w') 0 (hw'.trans hρ₁_le) ht_mem.1.le hρ₀_pos.le hnonpos
      rw [abs_of_nonpos hnonpos]; linarith
  have hmatch_rot : ∀ (w' : Euc2) (t : ℝ), ‖w'‖ ≤ ρ₁ → |t| ≤ ρ₀ →
      (z + Q (@euclideanSplitJoin 3 w' t) ∈ D ↔ ψ_loc w' < t) := by
    intro w' t hw' ht
    have hcyl := hR0_cyl w' t (hw'.trans hρ₁_le) ht
    rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨h1, _⟩
    have h1y := Set.ext_iff.mp h1 (R0 (@euclideanSplitJoin 3 w' t))
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hcyl, and_true, true_and] at h1y
    have hfrom : C.fromCoord (R0 (@euclideanSplitJoin 3 w' t)) =
        z + Q (@euclideanSplitJoin 3 w' t) := by
      simp [BoundaryGraphChart.fromCoord_apply, hcent, Q]
    rw [← hfrom, h1y]
    have hlt_iff : C.profile (tangentialCoord (R0 (@euclideanSplitJoin 3 w' t))) <
        verticalCoord (R0 (@euclideanSplitJoin 3 w' t)) ↔ 0 < F w' t := by simp [F, sub_pos]
    rw [hlt_iff, ← hψ_loc_zero w' hw']
    exact (hF_strictMono w' (hw'.trans hρ₁_le)).lt_iff_lt
      (Ioo_subset_Icc_self (hψ_loc_mem w' hw')) (abs_le.mp ht)
  have hψ_loc_lip : ∀ a b : Euc2, ‖a‖ ≤ ρ₁ → ‖b‖ ≤ ρ₁ →
      |ψ_loc a - ψ_loc b| ≤ (2 * (1 + M)) * ‖a - b‖ := by
    intro a b ha hb
    have hF_w'_lip : ∀ t : ℝ, |F a t - F b t| ≤ (1 + M) * ‖a - b‖ := by
      intro t
      have hdiff_v : R0 (@euclideanSplitJoin 3 a t) - R0 (@euclideanSplitJoin 3 b t) =
          R0 (J_tan (a - b)) := by
        rw [← map_sub]; congr 1; ext i; simp [J_tan, euclideanSplitJoin_apply]; split_ifs <;> ring
      have hnorm_v : ‖R0 (@euclideanSplitJoin 3 a t) - R0 (@euclideanSplitJoin 3 b t)‖ =
          ‖a - b‖ := by rw [hdiff_v, R0.norm_map, hJ_tan_norm]
      have h1 : |L_ver (R0 (@euclideanSplitJoin 3 a t)) -
          L_ver (R0 (@euclideanSplitJoin 3 b t))| ≤ ‖a - b‖ := by
        rw [← map_sub, ← Real.norm_eq_abs, hL_ver, verticalCoord_apply_of_pos (by omega : 0 < 3)]
        exact (PiLp.norm_apply_le _ 2).trans hnorm_v.le
      have h2 : |C.profile (L_tan (R0 (@euclideanSplitJoin 3 a t))) -
          C.profile (L_tan (R0 (@euclideanSplitJoin 3 b t)))| ≤ M * ‖a - b‖ := by
        have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun x _ ↦ hcd.differentiable one_ne_zero x)
          (fun x _ ↦ by rw [← norm_iteratedFDeriv_one]; exact hbd 1 le_rfl x)
          (mem_univ (L_tan (R0 (@euclideanSplitJoin 3 b t))))
          (mem_univ (L_tan (R0 (@euclideanSplitJoin 3 a t))))
        rw [Real.norm_eq_abs, ← map_sub] at hmv
        exact hmv.trans
          (mul_le_mul_of_nonneg_left ((norm_tangentialCoord_le _).trans hnorm_v.le) hM.le)
      have htri : |F a t - F b t| ≤
          |L_ver (R0 (@euclideanSplitJoin 3 a t)) - L_ver (R0 (@euclideanSplitJoin 3 b t))| +
          |C.profile (L_tan (R0 (@euclideanSplitJoin 3 a t))) -
            C.profile (L_tan (R0 (@euclideanSplitJoin 3 b t)))| := by
        dsimp only [F, hL_ver, hL_tan]
        have hrew : (verticalCoord (R0 (@euclideanSplitJoin 3 a t)) -
              C.profile (tangentialCoord (R0 (@euclideanSplitJoin 3 a t)))) -
            (verticalCoord (R0 (@euclideanSplitJoin 3 b t)) -
              C.profile (tangentialCoord (R0 (@euclideanSplitJoin 3 b t)))) =
            (verticalCoord (R0 (@euclideanSplitJoin 3 a t)) -
              verticalCoord (R0 (@euclideanSplitJoin 3 b t))) -
            (C.profile (tangentialCoord (R0 (@euclideanSplitJoin 3 a t))) -
              C.profile (tangentialCoord (R0 (@euclideanSplitJoin 3 b t)))) := by ring
        rw [hrew]; exact abs_sub _ _
      linarith
    have hta := hψ_loc_mem a ha
    have htb := hψ_loc_mem b hb
    have hFa := hψ_loc_zero a ha
    have hFb := hψ_loc_zero b hb
    have hdiff_F := hF_w'_lip (ψ_loc b)
    rw [hFb, sub_zero] at hdiff_F
    rcases le_total (ψ_loc a) (ψ_loc b) with hle | hle
    · have := hF_step a (ψ_loc a) (ψ_loc b) (ha.trans hρ₁_le) hta.1.le htb.2.le hle
      rw [hFa, sub_zero] at this
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith [(abs_le.mp hdiff_F).2]
    · have := hF_step a (ψ_loc b) (ψ_loc a) (ha.trans hρ₁_le) htb.1.le hta.2.le hle
      rw [hFa, zero_sub] at this
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [(abs_le.mp hdiff_F).1]
  obtain ⟨L_d, Dψ_loc, hL_d_pos, hDψ_loc_0, hψ_loc_fderiv, hDψ_loc_lip⟩ :=
    implicit_profile_fderiv_lip hM hcd hbd hlip_df hν_norm hR0 hjoin_add hjoin_norm_le
      J_tan hJ_tan hJ_tan_norm hFw'_0 hψ_loc_at0 hψ_loc_zero hψ_loc_lip
      (fun w' hw' ↦ hFt_ge w' (ψ_loc w') (hw'.trans hρ₁_le)
        (abs_le.mpr (Ioo_subset_Icc_self (hψ_loc_mem w' hw'))))
  exact ⟨Q, ρ₀, ρ₁, L_d, ψ_loc, Dψ_loc, hρ₀_pos, hρ₁_pos, hρ₁_le, hL_d_pos,
    hψ_loc_at0, hDψ_loc_0, hψ_loc_quad, hψ_loc_fderiv, hDψ_loc_lip, hmatch_rot⟩

end RotatedChartHelpers

/-! ### Zero-Slope Rotated $C^{1,1}$ Charts and Smooth Partition of Unity -/

section RotatedCharts

/-- Zero-slope rotated $C^{1,1}$ boundary chart: for any boundary point $z \in \partial D$ of a
domain with `HasCkHolderBoundary 1 1 r₀ M D` and any prescribed slope bound $\varepsilon > 0$,
there exist a rigid frame `Q`, a radius $\rho > 0$, and a globally $C^{1,1}$ compactly supported
profile $\psi : \mathbb{R}^2 \to \mathbb{R}$ with $\psi(0) = 0$, $D\psi(0) = 0$,
$\|D\psi\|_\infty \le \varepsilon$, and a uniform Lipschitz constant on $D\psi$ depending only on
$M$, such that inside $B(z, \rho)$ the domain $D$ is the strict epigraph of $\psi$ in the rotated
frame. -/
theorem exists_zero_slope_c11_chart {D : Set Euclid3} {r₀ M : ℝ}
    (hD : HasCkHolderBoundary 1 1 r₀ M D) {z : Euclid3} (hz : z ∈ frontier D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ρ M_lip : ℝ) (ψ : Euc2 → ℝ),
      0 < ρ ∧ 0 < M_lip ∧
      ψ 0 = 0 ∧ fderiv ℝ ψ 0 = 0 ∧
      ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      (∀ y' : Euc2, |ψ y'| ≤ ε * ‖y'‖) ∧
      (∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε) ∧
      (∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖) ∧
      (∀ y : Euclid3, ‖y‖ < ρ →
        (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y)) := by
  rcases hasCkHolderBoundary_iff.mp hD with ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
  obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hcharts z hz
  have hlip_df : ∀ a b : Euc2, ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ ≤ M * ‖a - b‖ := by
    intro a b
    have h1 := hhold zero_lt_one a b
    rw [Real.rpow_one] at h1
    have heq : ∀ x, continuousMultilinearCurryFin1 ℝ Euc2 ℝ
        (iteratedFDeriv ℝ 1 C.profile x) = fderiv ℝ C.profile x := fun x ↦ by
      ext v; simp
    rw [← heq a, ← heq b, ← map_sub, (continuousMultilinearCurryFin1 ℝ Euc2 ℝ).norm_map]
    exact h1
  obtain ⟨Q, ρ₀, ρ₁, L_d, ψ_loc, Dψ_loc, hρ₀, hρ₁, hρ₁_le, hLd, hψ0, hD0,
      hquad, hfd, hlip, hmatch_rot⟩ :=
    exists_zero_slope_local_profile hr₀ hM C hcent h0 hcd hbd hlip_df hmatch
  obtain ⟨δ, M_lip, ψ, hδ_pos, hδ_lt_ρ₁, hM_lip_pos, hψ_0, hDψ_0, hψ_cd, hψ_cpt,
      hψ_abs, hDψ_bd, hDψ_lip, hψ_agree⟩ :=
    exists_cutoff_c11_profile hρ₁ hM hLd hε hψ0 hD0 hquad hfd hlip
  refine ⟨Q, δ / 2, M_lip, ψ, half_pos hδ_pos, hM_lip_pos, hψ_0, hDψ_0,
    hψ_cd, hψ_cpt, hψ_abs, hDψ_bd, hDψ_lip, fun y hy ↦ ?_⟩
  have htan : ‖tangentialCoord y‖ ≤ δ / 2 := (norm_tangentialCoord_le y).trans hy.le
  have htan_ρ₁ : ‖tangentialCoord y‖ ≤ ρ₁ := htan.trans ((half_le_self hδ_pos.le).trans hδ_lt_ρ₁.le)
  have hvor : |verticalCoord y| ≤ ρ₀ := by
    have hv_le : |verticalCoord y| ≤ ‖y‖ := by
      rw [verticalCoord_apply_of_pos (by omega : 0 < 3), ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le y 2
    exact hv_le.trans (hy.le.trans ((half_le_self hδ_pos.le).trans (hδ_lt_ρ₁.le.trans hρ₁_le)))
  rw [hψ_agree (tangentialCoord y) htan]
  have hy_eq : @euclideanSplitJoin 3 (tangentialCoord y) (verticalCoord y) = y :=
    euclideanSplitJoin_tangentialCoord_verticalCoord y
  have hm := hmatch_rot (tangentialCoord y) (verticalCoord y) htan_ρ₁ hvor
  rwa [hy_eq] at hm

/-- Finite smooth partition of unity on $\overline{D}$ subordinate to an interior open set and
finitely many zero-slope $C^{1,1}$ boundary charts with slope at most $\varepsilon$. -/
theorem exists_c11_partition_of_unity {D : Set Euclid3} {r₀ M : ℝ}
    (hD : HasCkHolderBoundary 1 1 r₀ M D) (hbdd : Bornology.IsBounded D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (z : Fin N → Euclid3) (Q : Fin N → Euclid3 ≃ₗᵢ[ℝ] Euclid3)
      (ρ M_lip : Fin N → ℝ) (ψ : Fin N → Euc2 → ℝ)
      (η₀ : Euclid3 → ℝ) (η : Fin N → Euclid3 → ℝ),
      (∀ i, z i ∈ frontier D ∧ 0 < ρ i ∧ 0 < M_lip i ∧
        ψ i 0 = 0 ∧ fderiv ℝ (ψ i) 0 = 0 ∧
        ContDiff ℝ 1 (ψ i) ∧ HasCompactSupport (ψ i) ∧
        (∀ y' : Euc2, |ψ i y'| ≤ ε * ‖y'‖) ∧
        (∀ y' : Euc2, ‖fderiv ℝ (ψ i) y'‖ ≤ ε) ∧
        (∀ a b : Euc2, ‖fderiv ℝ (ψ i) a - fderiv ℝ (ψ i) b‖ ≤ M_lip i * ‖a - b‖) ∧
        (∀ y : Euclid3, ‖y‖ < ρ i →
          (z i + Q i y ∈ D ↔ ψ i (tangentialCoord y) < verticalCoord y))) ∧
      (IsSmoothCompactSupportedOn D η₀ ∧ ∀ x, 0 ≤ η₀ x ∧ η₀ x ≤ 1) ∧
      (∀ i, IsSmoothCompactSupportedOn (ball (z i) (ρ i / 2)) (η i) ∧
        ∀ x, 0 ≤ η i x ∧ η i x ≤ 1) ∧
      (∀ x ∈ closure D, η₀ x + ∑ i : Fin N, η i x = 1) := by
  classical
  have hD_open : IsOpen D := hD.isOpen
  have hfr_cpt : IsCompact (frontier D) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose Q_of ρ_of M_of ψ_of hchart_of using
    fun z (hz : z ∈ frontier D) ↦ exists_zero_slope_c11_chart hD hz hε
  have hcover : frontier D ⊆ ⋃ (z : frontier D), ball z.1 (ρ_of z.1 z.2 / 2) := fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (half_pos (hchart_of z hz).1)⟩
  obtain ⟨s, hs⟩ := hfr_cpt.elim_finite_subcover
    (fun z : frontier D ↦ ball z.1 (ρ_of z.1 z.2 / 2))
    (fun _ ↦ isOpen_ball) hcover
  let eFin : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let N : ℕ := s.card
  let z : Fin N → Euclid3 := fun i ↦ (eFin i).1.1
  let hz : ∀ i, z i ∈ frontier D := fun i ↦ (eFin i).1.2
  let Q : Fin N → Euclid3 ≃ₗᵢ[ℝ] Euclid3 := fun i ↦ Q_of (z i) (hz i)
  let ρ : Fin N → ℝ := fun i ↦ ρ_of (z i) (hz i)
  let M_lip : Fin N → ℝ := fun i ↦ M_of (z i) (hz i)
  let ψ : Fin N → Euc2 → ℝ := fun i ↦ ψ_of (z i) (hz i)
  let U : Option (Fin N) → Set Euclid3 := fun j ↦
    j.elim D fun i ↦ ball (z i) (ρ i / 2)
  have hUo : ∀ j, IsOpen (U j) := by
    rintro (_ | i)
    · exact hD_open
    · exact isOpen_ball
  have hUb : ∀ j, Bornology.IsBounded (U j) := by
    rintro (_ | i)
    · exact hbdd
    · exact isBounded_ball
  have hUc : closure D ⊆ ⋃ j, U j := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact mem_iUnion.mpr ⟨none, hxD⟩
    · have hxfr : x ∈ frontier D := ⟨hx, by rwa [hD_open.interior_eq]⟩
      obtain ⟨w, hws, hxw⟩ := mem_iUnion₂.mp (hs hxfr)
      refine mem_iUnion.mpr ⟨some (eFin.symm ⟨w, hws⟩), ?_⟩
      simpa [U, z, ρ] using hxw
  obtain ⟨part, hpart⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Euclid3) isClosed_closure U hUo hUc
  have hsupp : ∀ j, IsSmoothCompactSupportedOn (U j) (part j) := fun j ↦
    ⟨isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hUb j).subset (hpart j)),
      (part j).contMDiff.contDiff, hpart j⟩
  refine ⟨N, z, Q, ρ, M_lip, ψ, part none, fun i ↦ part (some i),
    fun i ↦ ⟨hz i, hchart_of (z i) (hz i)⟩,
    ⟨hsupp none, fun x ↦ ⟨part.nonneg none x, part.le_one none x⟩⟩,
    fun i ↦ ⟨hsupp (some i), fun x ↦ ⟨part.nonneg (some i) x, part.le_one (some i) x⟩⟩,
    fun x hx ↦ ?_⟩
  rw [← part.sum_eq_one hx, finsum_eq_sum_of_fintype, Fintype.sum_option]

end RotatedCharts

end TauCeti.PDE
