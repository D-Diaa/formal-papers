/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization.SchwarzAlternating
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

@[expose] public section

noncomputable section

namespace Complex.Uniformization

open Complex Filter Function InnerProductSpace Metric OnePoint Real Set TauCeti Topology
open scoped ComplexConjugate Manifold

section ParabolicDipole

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]

omit [IsManifold 𝓘(ℂ) 1 S] in
private lemma chartSymm_mdiffAt {e : OpenPartialHomeomorph S ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) {z : ℂ} (hz : z ∈ e.target) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm z :=
  ((contMDiffOn_symm_of_mem_maximalAtlas he z hz).mdifferentiableWithinAt
    one_ne_zero).mdifferentiableAt (e.open_target.mem_nhds hz)

private lemma exists_parabolic_dipole [T2Space S] [SimplyConnectedSpace S]
    (hMP : ParabolicMaxPrinciple S) (p : S) :
    ∃ (F : S → OnePoint ℂ) (K : Set S) (B : ℝ),
      IsCompact K ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ F p = infty ∧
      (∀ x : S, x ≠ p → F x ≠ infty) ∧
      (∀ x ∉ K, x ≠ p ∧ ‖affineChart (F x)‖ ≤ B) ∧
      ∀ (F' : S → OnePoint ℂ) (a : ℂ), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F' → F' p ≠ infty →
        ∃ v : ℂ, ∀ f : S → ℂ, f p = v →
          (∀ᶠ x in 𝓝 p, x ≠ p →
            f x = (affineChart (F x) - a) * (affineChart (F' x) - affineChart (F' p))) →
          MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p := by
  classical
  obtain ⟨d, _⟩ := exists_coordDisc p univ_mem
  let s₀ : ℂ → ℂ → ℝ := fun c z ↦ (c / z - conj c * z).re
  have hdc : ContinuousOn d.chart (d.circle (1 / 2)) :=
    d.chart.continuousOn.mono ((d.circle_subset_closedDisc _).trans
      (d.closedDisc_subset_source (by norm_num)))
  have hd0 : ∀ x ∈ d.circle (1 / 2), d.chart x ≠ 0 := fun x hx h0 ↦ by
    have h := ((d.mem_circle_iff (by norm_num)).mp hx).2; rw [h0, norm_zero] at h; norm_num at h
  have hs_c : ∀ c, ContinuousOn (s₀ c ∘ d.chart) (d.circle (1 / 2)) := fun c ↦
    continuous_re.comp_continuousOn
      ((continuousOn_const.div hdc hd0).sub (continuousOn_const.mul hdc))
  obtain ⟨h₁, c₁, hh₁_c, hh₁_eq⟩ := exists_schwarz_solution hMP d
    ((extDirichlet_spec hMP d (hs_c 1)).2.1.mono (circle1_subset_ext d))
  obtain ⟨h₂, c₂, hh₂_c, hh₂_eq⟩ := exists_schwarz_solution hMP d
    ((extDirichlet_spec hMP d (hs_c (-I))).2.1.mono (circle1_subset_ext d))
  obtain ⟨a, b, hab, hab_c⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * c₁ + b * c₂ = 0 :=
    if hc₁ : c₁ = 0 then ⟨1, 0, .inl one_ne_zero, by simp [hc₁]⟩
    else ⟨-c₂, c₁, .inr hc₁, by ring⟩
  let lam : ℂ := a - b * I
  have hlam : lam ≠ 0 := fun h0 ↦ hab.elim
    (fun ha ↦ ha <| by simpa [lam] using congrArg Complex.re h0)
    (fun hb ↦ hb <| by simpa [lam] using congrArg Complex.im h0)
  have hs_lin : s₀ lam ∘ d.chart = a • (s₀ 1 ∘ d.chart) + b • (s₀ (-I) ∘ d.chart) := by
    ext x; dsimp only [s₀, comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lam]
    set z := d.chart x
    rw [show (a - b * I) / z - conj ((a : ℂ) - b * I) * z =
        (a : ℂ) * (1 / z - conj (1 : ℂ) * z) + (b : ℂ) * (-I / z - conj (-I) * z) by simp; ring,
      add_re, re_ofReal_mul, re_ofReal_mul]
  have hs_harm : HarmonicOnNhd (s₀ lam) ({(0 : ℂ)}ᶜ) := fun _ hz ↦
    ((analyticAt_const.div analyticAt_id hz).sub (analyticAt_const.mul analyticAt_id)).harmonicAt_re
  let h : S → ℝ := a • h₁ + b • h₂
  have hh_c : ContinuousOn h (d.circle 1) := (hh₁_c.const_smul a).add (hh₂_c.const_smul b)
  have hspec_dl := extDirichlet_spec hMP d
    ((continuousOn_discLift_closedDisc d hh_c).mono (circleHalf_subset_closedDisc1 d))
  have hspec_s := extDirichlet_spec hMP d (hs_c lam)
  have hdl_ball : HarmonicOnNhd (discLift d h ∘ d.chart.symm) (ball 0 1) :=
    ((discLift_harmonicOn d hh_c) d.chart d.mem_atlas).mono fun z hz ↦
      ⟨⟨z, hz, rfl⟩, d.ball_subset_target (r := 1) (by norm_num) hz⟩
  let u₁ : S → ℝ := fun x ↦ discLift d h x + s₀ lam (d.chart x)
  let u₂ : S → ℝ := fun x ↦ extDirichlet d (discLift d h) x + extDirichlet d (s₀ lam ∘ d.chart) x
  have hu_agree : ∀ x ∈ d.disc 1 \ d.closedDisc (1 / 2), u₂ x = u₁ x := by
    let K : Set ℂ := closedBall 0 1 \ ball 0 (1 / 2)
    let A : Set ℂ := ball 0 1 \ closedBall 0 (1 / 2)
    let w : ℂ → ℝ := fun z ↦ u₂ (d.chart.symm z) - discLift d h (d.chart.symm z) - s₀ lam z
    have hK : IsCompact K := (isCompact_closedBall 0 1).diff isOpen_ball
    have hint : interior K = A := by
      rw [show K = closedBall 0 1 ∩ (ball 0 (1 / 2))ᶜ from rfl, interior_inter,
        interior_closedBall _ one_ne_zero, interior_compl, closure_ball _ (by norm_num)]; rfl
    have hsub_t : K ⊆ d.chart.target :=
      sdiff_subset.trans (d.closedBall_subset_target (by norm_num))
    have hne0 : K ⊆ ({(0 : ℂ)}ᶜ : Set ℂ) := fun z hz h0 ↦
      hz.2 (by rw [mem_singleton_iff.mp h0]; exact mem_ball_self (by norm_num))
    have hu₂_h : HarmonicOnNhd (u₂ ∘ d.chart.symm) A :=
      ((hspec_dl.1.add hspec_s.1) d.chart d.mem_atlas).mono fun z ⟨hz1, hz2⟩ ↦
        have hzt := d.ball_subset_target (r := 1) (by norm_num) hz1
        ⟨fun hcl ↦ hz2 (mem_closedBall_zero_iff.mpr
          (d.chart.right_inv hzt ▸ ((d.mem_closedDisc_iff (by norm_num)).mp hcl).2)), hzt⟩
    have hw_h : HarmonicOnNhd w A := (hu₂_h.sub (hdl_ball.mono sdiff_subset)).sub
      (hs_harm.mono fun z hz ↦ hne0 ⟨ball_subset_closedBall hz.1,
        fun h ↦ hz.2 (ball_subset_closedBall h)⟩)
    have hw_c : ContinuousOn w K :=
      (((hspec_dl.2.1.add hspec_s.2.1).comp (d.chart.continuousOn_symm.mono hsub_t) fun z hz hD ↦
        hz.2 (mem_ball_zero_iff.mpr (d.chart.right_inv (hsub_t hz) ▸
          ((d.mem_disc_iff (by norm_num)).mp hD).2))).sub
        ((continuousOn_discLift_closedDisc d hh_c).comp (d.chart.continuousOn_symm.mono hsub_t)
          fun z hz ↦ ⟨z, hz.1, rfl⟩)).sub (hs_harm.continuousOn.mono hne0)
    have hfr : ∀ z ∈ frontier K, w z = 0 := fun z hz ↦ by
      rw [hK.isClosed.frontier_eq, hint] at hz
      simp only [K, A, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_and, not_lt,
        not_le] at hz
      by_cases h1 : ‖z‖ < 1
      · have hzs : z ∈ sphere (0 : ℂ) (1 / 2) :=
          mem_sphere_zero_iff_norm.mpr (le_antisymm (hz.2 h1) hz.1.2)
        dsimp only [w, u₂]
        rw [hspec_dl.2.2.1 _ ⟨z, hzs, rfl⟩, hspec_s.2.2.1 _ ⟨z, hzs, rfl⟩, comp_apply,
          d.chart.right_inv (d.closedBall_subset_target (r := 1 / 2) (by norm_num)
            (sphere_subset_closedBall hzs))]; ring
      · have hzs : z ∈ sphere (0 : ℂ) 1 :=
          mem_sphere_zero_iff_norm.mpr (le_antisymm hz.1.1 (not_lt.mp h1))
        set x := d.chart.symm z
        have hzt := d.closedBall_subset_target (r := 1) (by norm_num) (sphere_subset_closedBall hzs)
        have hxE := circle1_subset_ext d ⟨z, hzs, rfl⟩
        have heq1 := hh₁_eq x ⟨z, hzs, rfl⟩; have heq2 := hh₂_eq x ⟨z, hzs, rfl⟩
        have hsch : schwarzOp d h x = a * schwarzOp d h₁ x + b * schwarzOp d h₂ x := by
          rw [schwarzOp_add hMP d (hh₁_c.const_smul a) (hh₂_c.const_smul b) x hxE,
            schwarzOp_smul hMP d a hh₁_c x hxE, schwarzOp_smul hMP d b hh₂_c x hxE]
        simp only [schwarzOp_apply] at hsch heq1 heq2
        have hs0 : s₀ lam z = 0 := by
          dsimp only [s₀]
          rw [div_eq_mul_inv, inv_eq_conj (mem_sphere_zero_iff_norm.mp hzs),
            show conj lam * z = conj (lam * conj z) by simp [mul_comm], sub_re, conj_re, sub_self]
        dsimp only [w, u₂]
        rw [discLift_eq_of_notMem d h fun hD ↦ by
            have h' := ((d.mem_disc_iff (by norm_num)).mp hD).2
            rw [d.chart.right_inv hzt, mem_sphere_zero_iff_norm.mp hzs] at h'; exact lt_irrefl _ h',
          hs0, hsch, hs_lin, extDirichlet_add hMP d ((hs_c 1).const_smul a)
            ((hs_c (-I)).const_smul b) x hxE, extDirichlet_smul hMP d a (hs_c 1) x hxE,
          extDirichlet_smul hMP d b (hs_c (-I)) x hxE]
        dsimp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination a * heq1 + b * heq2 + hab_c
    intro x ⟨hxD, hxcl⟩
    have hxs := d.disc_subset_source (by norm_num) hxD
    have hzm : d.chart x ∈ K := interior_subset (hint.symm ▸
      ⟨mem_ball_zero_iff.mpr ((d.mem_disc_iff (by norm_num)).mp hxD).2, fun hle ↦
        hxcl ((d.mem_closedDisc_iff (by norm_num)).mpr ⟨hxs, mem_closedBall_zero_iff.mp hle⟩)⟩)
    have h0 : w (d.chart x) = 0 := le_antisymm
      (le_of_laplacian_nonneg_le_frontier hK hw_c (fun _ h ↦ (hw_h _ (hint ▸ h)).1)
        (fun _ h ↦ (hw_h _ (hint ▸ h)).2.self_of_nhds.ge) (fun _ h ↦ (hfr _ h).le) hzm)
      (ge_of_laplacian_nonpos_ge_frontier hK hw_c (fun _ h ↦ (hw_h _ (hint ▸ h)).1)
        (fun _ h ↦ (hw_h _ (hint ▸ h)).2.self_of_nhds.le) (fun _ h ↦ (hfr _ h).ge) hzm)
    dsimp only [w] at h0; rw [d.chart.left_inv hxs] at h0; dsimp only [u₁]; linarith
  have hcd_sub : d.closedDisc (1 / 2) ⊆ d.disc 1 := fun x hx ↦
    (d.mem_disc_iff (by norm_num)).mpr ⟨d.closedDisc_subset_source (by norm_num) hx,
      by linarith [((d.mem_closedDisc_iff (by norm_num)).mp hx).2]⟩
  let U : S → ℝ := fun x ↦ if x ∈ d.disc 1 then u₁ x else u₂ x
  have hU_eq_u₂ : ∀ x ∈ (d.closedDisc (1 / 2))ᶜ, U x = u₂ x := fun x hxW ↦ by
    dsimp only [U]; split_ifs with hxD
    · exact (hu_agree x ⟨hxD, hxW⟩).symm
    · rfl
  have hU_harm : SurfaceHarmonicOn U {p}ᶜ := by
    have hWo : IsOpen (d.closedDisc (1 / 2))ᶜ :=
      (d.isCompact_closedDisc (by norm_num)).isClosed.isOpen_compl
    have hDo : IsOpen (d.disc 1 \ {p}) := (d.isOpen_disc (by norm_num)).sdiff isClosed_singleton
    refine surfaceHarmonicOn_of_open_cover fun x hxp ↦ ?_
    by_cases hxD : x ∈ d.disc 1
    · refine ⟨_, hDo, ⟨hxD, hxp⟩, fun _ hy ↦ hy.2,
        (((discLift_harmonicOn d hh_c).mono sdiff_subset).add
          (surfaceHarmonicOn_of_locally fun y ⟨hyD, hyp⟩ ↦ ?_)).congr hDo fun _ hy ↦
            ite_eq_left hy.1⟩
      have hys := d.disc_subset_source (by norm_num) hyD
      refine ⟨d.chart, d.mem_atlas, hys, (harmonicAt_congr_nhds ?_).2
        (hs_harm _ fun h0 ↦ hyp ((d.chart_eq_zero_iff hys).mp h0))⟩
      filter_upwards [d.chart.open_target.mem_nhds (d.chart.map_source hys)] with z hz
      simp [d.chart.right_inv hz]
    · exact ⟨_, hWo, fun h ↦ hxD (hcd_sub h), fun y hy hyeq ↦ hy ((mem_singleton_iff.mp hyeq).symm ▸
        d.disc_subset_closedDisc _ (d.center_mem_disc (r := 1 / 2) (by norm_num))),
        (hspec_dl.1.add hspec_s.1).congr hWo hU_eq_u₂⟩
  have hp_harm : ∃ hp : ℂ → ℝ, HarmonicOnNhd hp (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0}, hp z = U (d.chart.symm z) - (lam / z).re :=
    ⟨fun z ↦ discLift d h (d.chart.symm z) - (conj lam * z).re,
      hdl_ball.sub fun _ _ ↦ (analyticAt_const.mul analyticAt_id).harmonicAt_re,
      fun z ⟨hz1, _⟩ ↦ by
        have hxD : d.chart.symm z ∈ d.disc 1 := ⟨z, hz1, rfl⟩
        dsimp only [U, u₁, s₀]
        rw [ite_eq_left hxD, d.chart.right_inv (d.ball_subset_target (r := 1) (by norm_num) hz1),
          sub_re]; ring⟩
  obtain ⟨F, hF_md, hFp, hF_ne, hF_re, g, hg_an, hF_laur⟩ :=
    exists_mdifferentiable_onePoint_re_eq d hlam hU_harm hp_harm
  let f : S → ℂ := affineChart ∘ F
  obtain ⟨B₁, hB₁⟩ := hspec_dl.2.2.2
  obtain ⟨B₂, hB₂⟩ := hspec_s.2.2.2
  let M : ℝ := max 0 (B₁ + B₂)
  have hM : 0 ≤ M := le_max_left _ _
  have hre_bdd : ∀ x ∈ (d.disc 1)ᶜ, |(f x).re| ≤ M := fun x hx ↦ by
    have hxW : x ∈ (d.closedDisc (1 / 2))ᶜ := fun h ↦ hx (hcd_sub h)
    have hxE : x ∈ (d.disc (1 / 2))ᶜ := fun h ↦ hxW (d.disc_subset_closedDisc _ h)
    dsimp only [f, comp_apply]
    rw [hF_re x fun h0 ↦ hx (h0 ▸ d.center_mem_disc one_pos), hU_eq_u₂ x hxW]
    exact ((abs_add_le _ _).trans (add_le_add (hB₁ x hxE) (hB₂ x hxE))).trans (le_max_right _ _)
  have hc1_compl : d.circle 1 ⊆ (d.disc 1)ᶜ := fun x hx hD ↦ by
    linarith [((d.mem_circle_iff (by norm_num)).mp hx).2, ((d.mem_disc_iff (by norm_num)).mp hD).2]
  let c : ℝ := π / (2 * (M + 1))
  have hc_pos : 0 < c := by positivity
  have him_bound : ∀ σ : ℝ, |σ| = 1 → ∃ C : ℝ, ∀ x ∈ (d.disc 1)ᶜ, σ * (f x).im ≤ C :=
      fun σ hσ ↦ by
    let α : ℝ := σ * c
    let ψ : S → ℂ := fun x ↦ 1 / (Complex.exp (I * α * f x) + 1)
    have hden : ∀ x ∈ (d.disc 1)ᶜ, 1 < ‖Complex.exp (I * α * f x) + 1‖ := fun x hx ↦ by
      have hle := re_le_norm (Complex.exp (I * α * f x) + 1)
      rw [add_re, one_re, exp_re, show (I * α * f x).re = -α * (f x).im by simp,
        show (I * α * f x).im = α * (f x).re by simp] at hle
      have hcM : |α| * M < π / 2 := by
        rw [abs_mul, hσ, one_mul, abs_of_pos hc_pos, div_mul_eq_mul_div,
          div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [pi_pos]
      linarith [mul_pos (Real.exp_pos (-α * (f x).im)) (cos_pos_of_mem_Ioo (abs_lt.mp <| by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hre_bdd x hx) (abs_nonneg α)).trans_lt hcM))]
    have hψ_lt1 : ∀ x ∈ (d.disc 1)ᶜ, ‖ψ x‖ < 1 := fun x hx ↦ by
      dsimp only [ψ]; rw [norm_div, norm_one, div_lt_one (by linarith [hden x hx])]; exact hden x hx
    have hψ_md : ∀ x ∈ (d.disc 1)ᶜ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ x := fun x hx ↦
      MDifferentiableAt.comp (g := fun ζ : ℂ ↦ 1 / (Complex.exp (I * α * ζ) + 1)) x
        (mdifferentiableAt_iff_differentiableAt.mpr ((differentiableAt_const 1).div
          (((differentiableAt_const _).mul differentiableAt_id).cexp.add (differentiableAt_const 1))
          (norm_pos_iff.mp (by linarith [hden x hx]))))
        (((mdifferentiableAt_iff_of_ne_infty
          (hF_ne x fun h0 ↦ hx (h0 ▸ d.center_mem_disc one_pos))).mp (hF_md x)).2)
    have hψ_c : ContinuousOn (fun x ↦ ‖ψ x‖) (d.disc 1)ᶜ := fun x hx ↦
      (hψ_md x hx).continuousAt.norm.continuousWithinAt
    obtain ⟨x₀, hx₀, hx₀_max⟩ := (d.isCompact_circle (by norm_num)).exists_isMaxOn
      ⟨d.chart.symm 1, 1, by simp, rfl⟩ (hψ_c.mono hc1_compl)
    let r : ℝ := ‖ψ x₀‖
    have hr_pos : 0 < r := by
      dsimp only [r, ψ]; rw [norm_div, norm_one]
      exact div_pos one_pos (by linarith [hden x₀ (hc1_compl hx₀)])
    have hle_r : ∀ x ∈ (d.disc 1)ᶜ, ‖ψ x‖ ≤ r :=
      hMP p d 1 one_pos (by norm_num) (fun x ↦ ‖ψ x‖)
        (surfaceSubharmonicOn_norm_of_mdifferentiableOn
          (d.isCompact_closedDisc (by norm_num)).isClosed.isOpen_compl fun x hx ↦
            (hψ_md x fun hD ↦ hx (d.disc_subset_closedDisc 1 hD)).mdifferentiableWithinAt)
        hψ_c ⟨1, fun x hx ↦ (hψ_lt1 x hx).le⟩ r fun _ hx ↦ hx₀_max hx
    refine ⟨-Real.log ((1 - r) / r) / c, fun x hx ↦ (le_div_iff₀ hc_pos).mpr ?_⟩
    set w := Complex.exp (I * α * f x)
    have hle := hle_r x hx
    dsimp only [ψ] at hle; rw [norm_div, norm_one, div_le_iff₀ (by linarith [hden x hx])] at hle
    have h2 : (1 - r) / r ≤ Real.exp (-α * (f x).im) := by
      rw [← show ‖w‖ = Real.exp (-α * (f x).im) by rw [norm_exp]; simp, div_le_iff₀ hr_pos]
      nlinarith [(norm_add_le w 1).trans (by simp : ‖w‖ + ‖(1 : ℂ)‖ ≤ ‖w‖ + 1)]
    have hlog := log_le_log (div_pos (by linarith [hψ_lt1 x₀ (hc1_compl hx₀)]) hr_pos) h2
    rw [Real.log_exp] at hlog; dsimp only [α] at hlog; linarith
  obtain ⟨C₁, hC₁⟩ := him_bound 1 abs_one
  obtain ⟨C₂, hC₂⟩ := him_bound (-1) (by simp)
  refine ⟨F, d.closedDisc 1, M + max C₁ C₂, d.isCompact_closedDisc (by norm_num), hF_md, hFp, hF_ne,
    fun x hx ↦ have hxD : x ∈ (d.disc 1)ᶜ := fun hD ↦ hx (d.disc_subset_closedDisc 1 hD)
      ⟨fun h0 ↦ hxD (h0 ▸ d.center_mem_disc one_pos),
        (norm_le_abs_re_add_abs_im (f x)).trans (add_le_add (hre_bdd x hxD) (abs_le.mpr
          ⟨by linarith [hC₂ x hxD, le_max_right C₁ C₂],
            by linarith [hC₁ x hxD, le_max_left C₁ C₂]⟩))⟩, fun F' a hF'_md hF'p ↦ ?_⟩
  let q : ℂ → ℂ := fun z ↦ affineChart (F' (d.chart.symm z)) - affineChart (F' p)
  let s : Set ℂ := ball 0 1 ∩ d.chart.symm ⁻¹' {x | F' x ≠ infty}
  have hs : s ∈ 𝓝 (0 : ℂ) := inter_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    ((d.chart.continuousAt_symm (d.map_center ▸ d.chart.map_source d.mem_source)).preimage_mem_nhds
      ((isOpen_ne.preimage hF'_md.continuous).mem_nhds (by rwa [d.symm_zero])))
  have hds : DifferentiableOn ℂ (dslope q 0) s :=
    (Complex.differentiableOn_dslope hs).mpr fun z ⟨hz1, hzne⟩ ↦
      ((mdifferentiableAt_iff_differentiableAt.mp
        (((mdifferentiableAt_iff_of_ne_infty hzne).mp (hF'_md _)).2.comp z
          (chartSymm_mdiffAt d.mem_atlas (d.ball_subset_target (r := 1) (by norm_num) hz1)))).sub
        (differentiableAt_const _)).differentiableWithinAt
  let loc : ℂ → ℂ := fun z ↦ (lam + z * (g z - a)) * dslope q 0 z
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (loc ∘ d.chart) p :=
    (show MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) loc (d.chart p) by
      rw [d.map_center]
      exact mdifferentiableAt_iff_differentiableAt.mpr
        (((differentiableAt_const lam).add (differentiableAt_id.mul
          ((hg_an 0 (mem_ball_self one_pos)).differentiableAt.sub (differentiableAt_const a)))).mul
          (hds.differentiableAt hs))).comp p
      (((contMDiffOn_of_mem_maximalAtlas d.mem_atlas p
        d.mem_source).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
        (d.chart.open_source.mem_nhds d.mem_source))
  refine ⟨lam * dslope q 0 0, fun K hKp hKev ↦ hmd.congr_of_eventuallyEq ?_⟩
  filter_upwards [(d.isOpen_disc (by norm_num)).mem_nhds (d.center_mem_disc one_pos), hKev]
    with w hw hKw
  by_cases hwp : w = p
  · subst w; simp [loc, d.map_center, hKp]
  · have hws := d.disc_subset_source (by norm_num) hw
    have hz0 : d.chart w ≠ 0 := fun h0 ↦ hwp ((d.chart_eq_zero_iff hws).mp h0)
    have h1 : affineChart (F w) = lam / d.chart w + g (d.chart w) := by
      simpa [d.chart.left_inv hws] using hF_laur (d.chart w)
        ⟨mem_ball_zero_iff.mpr ((d.mem_disc_iff (by norm_num)).mp hw).2, hz0⟩
    have h2 : affineChart (F' w) - affineChart (F' p) = d.chart w * dslope q 0 (d.chart w) := by
      simpa [q, d.symm_zero, d.chart.left_inv hws] using (sub_smul_dslope q 0 (d.chart w)).symm
    rw [hKw hwp, comp_apply, h1, h2]; dsimp only [loc]; field_simp [hz0]; ring

theorem exists_injective_mdifferentiable_onePoint [T2Space S] [SimplyConnectedSpace S] :
    ∃ F : S → OnePoint ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ Function.Injective F := by
  rcases hyperbolic_or_parabolic (S := S) with ⟨f, hmd, hinj⟩ | ⟨hL, hMP⟩
  · exact ⟨fun x ↦ (f x : OnePoint ℂ),
      fun x ↦ mdifferentiableAt_coe_comp_iff.mpr (hmd x),
      fun _ _ h ↦ hinj (OnePoint.coe_eq_coe.mp h)⟩
  classical
  obtain ⟨p⟩ := (inferInstance : Nonempty S)
  obtain ⟨F, K, B, hK, hF_md, hFp, hF_ne, hF_bdd, hF_pole⟩ := exists_parabolic_dipole hMP p
  refine ⟨F, hF_md, fun x₁ x₂ hFx ↦ ?_⟩
  by_contra hne
  have hx₁p : x₁ ≠ p := fun h0 ↦ by subst h0; exact hF_ne x₂ (Ne.symm hne) (hFx.symm.trans hFp)
  have hx₂p : x₂ ≠ p := fun h0 ↦ by subst h0; exact hF_ne x₁ hne (hFx.trans hFp)
  obtain ⟨F', K', B', hK', hF'_md, hF'p', hF'_ne, hF'_bdd, hF'_pole⟩ :=
    exists_parabolic_dipole hMP x₁
  let f : S → ℂ := affineChart ∘ F
  let f' : S → ℂ := affineChart ∘ F'
  let a : ℂ := f x₁
  let b : ℂ := f' p
  obtain ⟨v₁, hv₁⟩ := hF_pole F' a hF'_md (hF'_ne p hx₁p.symm)
  obtain ⟨v₂, hv₂⟩ := hF'_pole F b hF_md (hF_ne x₁ hx₁p)
  let H : S → ℂ := fun x ↦ if x = p then v₁ else if x = x₁ then v₂ else (f x - a) * (f' x - b)
  have hH_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H := fun x ↦ by
    by_cases hxp : x = p
    · subst x
      exact hv₁ H (ite_eq_left rfl) (eventually_of_mem (isOpen_ne.mem_nhds hx₁p.symm)
        fun w (hwp' : w ≠ x₁) hwp ↦ by simp [H, f, f', a, b, hwp, hwp'])
    · by_cases hxp' : x = x₁
      · subst x
        exact hv₂ H (by simp [H, hx₁p]) (eventually_of_mem (isOpen_ne.mem_nhds hx₁p)
          fun w (hwp : w ≠ p) hwp' ↦ by simp [H, f, f', a, b, hwp, hwp', mul_comm])
      · refine ((((mdifferentiableAt_iff_of_ne_infty (hF_ne x hxp)).mp (hF_md x)).2.sub
          (mdifferentiableAt_const (c := a))).mul (((mdifferentiableAt_iff_of_ne_infty
          (hF'_ne x hxp')).mp (hF'_md x)).2.sub
          (mdifferentiableAt_const (c := b)))).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne.mem_nhds hxp, isOpen_ne.mem_nhds hxp'] with w hwp hwp'
        simp [H, f, f', hwp, hwp']
  obtain ⟨M₁, hM₁⟩ := (hK.union hK').exists_bound_of_continuousOn hH_md.continuous.continuousOn
  let M_H : ℝ := max M₁ ((B + ‖a‖) * (B' + ‖b‖))
  have hMH : ∀ x : S, ‖H x‖ ≤ M_H := fun x ↦ by
    by_cases hxK : x ∈ K ∪ K'
    · exact (hM₁ x hxK).trans (le_max_left _ _)
    · rw [mem_union, not_or] at hxK
      have h1 : ‖f x - a‖ ≤ B + ‖a‖ :=
        (norm_sub_le _ _).trans (add_le_add (hF_bdd x hxK.1).2 le_rfl)
      simp only [H, ite_eq_right (hF_bdd x hxK.1).1, ite_eq_right (hF'_bdd x hxK.2).1, norm_mul]
      exact (mul_le_mul h1 ((norm_sub_le _ _).trans (add_le_add (hF'_bdd x hxK.2).2 le_rfl))
        (norm_nonneg _) ((norm_nonneg _).trans h1)).trans (le_max_right _ _)
  have hre_const : ∀ {G : S → ℂ}, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G → (∀ x, ‖G x‖ ≤ M_H) →
      ∀ x, (G x).re = (G x₂).re := fun {G} hG hM x ↦
    hL _ (surfaceHarmonicOn_of_locally (u := fun z ↦ (G z).re) fun z _ ↦
      let e := chartAt ℂ z
      ⟨e, IsManifold.chart_mem_maximalAtlas z, mem_chart_source ℂ z,
        (DifferentiableOn.analyticAt (fun w hw ↦ (mdifferentiableAt_iff_differentiableAt.mp
          ((hG _).comp w (chartSymm_mdiffAt (IsManifold.chart_mem_maximalAtlas z)
            hw))).differentiableWithinAt)
          (e.open_target.mem_nhds
            (e.map_source (mem_chart_source ℂ z)))).harmonicAt_re⟩).subharmonicOn
      ⟨M_H, fun z ↦ (re_le_norm _).trans (hM z)⟩ x x₂
  have hH_zero : ∀ x : S, H x = 0 := fun x ↦ (Complex.ext (hre_const hH_md hMH x) (by
    simpa using hre_const (fun y ↦ (mdifferentiableAt_iff_differentiableAt.mpr
      ((differentiableAt_const (-I)).mul differentiableAt_id)).comp y (hH_md y))
      (fun y ↦ by simpa using hMH y) x) : H x = H x₂).trans
    (by simp [H, hx₂p, Ne.symm hne, a, f, hFx])
  have hcoe : ∀ {y : OnePoint ℂ} {c : ℂ}, y ≠ infty →
      affineChart y = c → y = (c : OnePoint ℂ) := fun hne' heq ↦ by
    obtain ⟨z, rfl⟩ := ne_infty_iff_exists.mp hne'; rw [affineChart_coe] at heq; rw [heq]
  let U : Set S := {x | x ≠ p ∧ x ≠ x₁}
  have hUo : IsOpen U := isOpen_ne.inter isOpen_ne
  by_cases hex : ∃ y ∈ U, F y ≠ (a : OnePoint ℂ)
  · obtain ⟨y, hyU, hyne⟩ := hex
    exact RiemannSurface.not_eventuallyConst_of_ne hF'_md
      (show F' x₁ ≠ F' x₂ by rw [hF'p']; exact (hF'_ne x₂ (Ne.symm hne)).symm) y
      (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨b, mem_of_superset
        ((hUo.inter (isOpen_ne.preimage hF_md.continuous)).mem_nhds ⟨hyU, hyne⟩)
        fun w ⟨⟨h1, h2⟩, hwne⟩ ↦ by
          have h0 := hH_zero w
          simp only [H, ite_eq_right h1, ite_eq_right h2, mul_eq_zero, sub_eq_zero] at h0
          exact (h0.imp (hcoe (hF_ne w h1)) (hcoe (hF'_ne w h2))).resolve_left hwne⟩)
  · exact RiemannSurface.not_eventuallyConst_of_ne hF_md
      (show F p ≠ F x₂ by rw [hFp]; exact (hF_ne x₂ hx₂p).symm) x₂
      (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨a, mem_of_superset
        (hUo.mem_nhds ⟨hx₂p, Ne.symm hne⟩) fun w hw ↦ by_contra fun h ↦ hex ⟨w, hw, h⟩⟩)

end ParabolicDipole

end Complex.Uniformization

end
