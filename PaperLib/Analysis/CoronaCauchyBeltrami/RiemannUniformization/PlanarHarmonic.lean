/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral

public section

noncomputable section

namespace Complex.Uniformization

open Complex Filter Function InnerProductSpace MeasureTheory Metric Real Set Topology

theorem harmonicAt_comp_analyticAt {u : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hu : HarmonicAt u (g z)) (hg : AnalyticAt ℂ g z) :
    HarmonicAt (u ∘ g) z := by
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt u) (g z) hu
  obtain ⟨F, hFa, hFre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hru
  exact (harmonicAt_congr_nhds <| eventually_of_mem
    (hg.continuousAt.preimage_mem_nhds (ball_mem_nhds (g z) hr)) fun _ hw ↦ hFre hw).1
    ((hFa (g z) (mem_ball_self hr)).comp hg).harmonicAt_re

theorem harmonicOnNhd_comp_analyticOnNhd {u : ℂ → ℝ} {g : ℂ → ℂ} {U V : Set ℂ}
    (hu : HarmonicOnNhd u U) (hg : AnalyticOnNhd ℂ g V) (hmap : MapsTo g V U) :
    HarmonicOnNhd (u ∘ g) V :=
  fun z hz ↦ harmonicAt_comp_analyticAt (hu (g z) (hmap hz)) (hg z hz)

theorem subharmonicOn_of_forall_le_harmonic_ball {u : ℂ → ℝ} {U : Set ℂ}
    (huc : ContinuousOn u U)
    (hmaj : ∀ x ∈ U, ∃ R > 0, closedBall x R ⊆ U ∧ ∀ s ∈ Ioo 0 R,
      ∀ H : ℂ → ℝ, HarmonicOnNhd H (ball x s) → ContinuousOn H (closedBall x s) →
        EqOn H u (sphere x s) → u x ≤ H x) :
    TauCeti.SubharmonicOn u U := by
  refine ⟨huc, fun x hx ↦ ?_⟩
  obtain ⟨R, hR, hRU, hle⟩ := hmaj x hx
  refine (eventually_of_mem (Ioo_mem_nhdsGT hR) fun r hr ↦ ?_).frequently
  have hrU := (closedBall_subset_closedBall hr.2.le).trans hRU
  have hfc : ContinuousOn (fun y ↦ u (y + x)) (closedBall (0 : ℂ) r) :=
    (huc.mono hrU).comp (continuousOn_id.add continuousOn_const) fun _ hy ↦ by
      simpa [mem_closedBall, dist_eq_norm] using hy
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ (measureReal_def .. ▸
      ENNReal.toReal_pos (measure_ball_pos volume x hr.1).ne' measure_ball_lt_top.ne),
    Measure.addHaar_real_ball_center, TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add,
    TauCeti.setIntegral_ball_zero_eq_integral_Ioo
      ((hfc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall),
    ← TauCeti.integral_Ioo_pow_mul_toSphere_real_univ, mul_assoc, ← integral_mul_const]
  refine setIntegral_mono_on
    (((continuous_pow _).integrableOn_Icc (a := 0) (b := r)).mono_set
      Ioo_subset_Icc_self |>.mul_const _)
    ((((continuousOn_pow _).mul hfc.integral_toSphere_smul).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self) measurableSet_Ioo fun s hs ↦
    mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs.1.le _)
  obtain ⟨H, hH, hHc, hHu⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere <|
      huc.mono <| sphere_subset_closedBall.trans ((closedBall_subset_closedBall hs.2.le).trans hrU)
  exact (mul_le_mul_of_nonneg_left (hle s ⟨hs.1, hs.2.trans hr.2⟩ H hH hHc hHu)
    measureReal_nonneg).trans <|
    (TauCeti.mul_le_integral_toSphere_of_laplacian_nonneg hH.contDiffOn hHc
      (fun y hy ↦ (hH y hy).2.eq_of_nhds.symm.le) hs.1.le).trans_eq <|
    integral_congr_ae <| ae_of_all _ fun θ ↦ by
      simpa [add_comm] using hHu (by simp [abs_of_pos hs.1, norm_eq_of_mem_sphere θ])

theorem closure_image_ball_eq_image_closedBall {X Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {f : X → Y} {x : X} {s : ℝ} (hs : 0 < s) (hf : ContinuousOn f (closedBall x s)) :
    closure (f '' ball x s) = f '' closedBall x s :=
  subset_antisymm
    (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall x s).image_of_continuousOn hf).isClosed)
    (by rw [← closure_ball x hs.ne'] at hf ⊢; exact hf.image_closure)

theorem subharmonicOn_comp_biholomorph {u : ℂ → ℝ} {g : OpenPartialHomeomorph ℂ ℂ} {U V : Set ℂ}
    (hg : DifferentiableOn ℂ g g.source) (hV : IsOpen V) (hVg : V ⊆ g.source)
    (hmap : MapsTo g V U) (hu : TauCeti.SubharmonicOn u U) :
    TauCeti.SubharmonicOn (u ∘ g) V := by
  have hgsymm :=
    (TauCeti.OpenPartialHomeomorph.differentiableOn_symm hg).analyticOnNhd g.open_target
  refine subharmonicOn_of_forall_le_harmonic_ball
    (hu.continuousOn.comp (g.continuousOn.mono hVg) hmap) fun x hx ↦ ?_
  obtain ⟨R, hR, hRV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hx)
  refine ⟨R, hR, hRV, fun s hs H hH hHc hHu ↦ ?_⟩
  have hsV := (closedBall_subset_closedBall hs.2.le).trans hRV
  have hsS := hsV.trans hVg
  have hgS := g.continuousOn.mono hsS
  let W := g '' ball x s
  have hWo : IsOpen W :=
    g.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hsS)
  have hWc : closure W = g '' closedBall x s := closure_image_ball_eq_image_closedBall hs.1 hgS
  have hWt : closure W ⊆ g.target := hWc ▸ image_subset_iff.mpr (hsS.trans g.mapsTo)
  have hWU : closure W ⊆ U := hWc ▸ image_subset_iff.mpr (hsV.trans hmap)
  have hx0 := mem_closedBall_self (x := x) hs.1.le
  simpa [g.left_inv (hsS hx0)] using (hu.mono (subset_closure.trans hWU)).le_of_le_frontier hWo
    (((isCompact_closedBall x s).image_of_continuousOn hgS).isBounded.subset
      (image_mono ball_subset_closedBall))
    (hu.continuousOn.mono hWU)
    (harmonicOnNhd_comp_analyticOnNhd hH (hgsymm.mono (subset_closure.trans hWt))
      (by rintro _ ⟨y, hy, rfl⟩; rwa [g.left_inv (hsS (ball_subset_closedBall hy))]))
    (hHc.comp (g.continuousOn_symm.mono hWt)
      (hWc ▸ by rintro _ ⟨y, hy, rfl⟩; rwa [g.left_inv (hsS hy)]))
    (fun _ hw ↦ by
      rw [hWo.frontier_eq, hWc] at hw
      obtain ⟨⟨y, hy, rfl⟩, h2⟩ := hw
      simpa [g.left_inv (hsS hy)] using
        (hHu (closedBall_sdiff_ball (x := x) (ε := s) ▸ ⟨hy, fun h ↦ h2 ⟨y, h, rfl⟩⟩)).ge)
    (g x) (hWc ▸ ⟨x, hx0, rfl⟩)

theorem subharmonicOn_norm_of_analyticOnNhd {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) :
    TauCeti.SubharmonicOn (fun z ↦ ‖f z‖) U := by
  refine ⟨hf.continuousOn.norm, fun z hz ↦ ?_⟩
  let c := starRingEnd ℂ (f z) / (‖f z‖ : ℂ)
  have hc : ‖c‖ ≤ 1 := by simpa [c] using div_le_one_of_le₀ le_rfl (norm_nonneg (f z))
  exact (HarmonicOnNhd.subharmonicOn (u := fun w ↦ (c * f w).re) fun w hw ↦
    (analyticAt_const.mul (hf w hw)).harmonicAt_re).frequently_le_setAverage_of_le hU
      hf.continuousOn.norm (fun w _ ↦ (Complex.re_le_norm _).trans <|
        norm_mul c (f w) ▸ mul_le_of_le_one_left (norm_nonneg _) hc) hz <| by
    rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_div,
      Complex.ofReal_re, sq]
    by_cases h : f z = 0 <;> simp [h]

theorem subharmonicOn_le_of_le_sphere_punctured {u : ℂ → ℝ} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hu : TauCeti.SubharmonicOn u (ball c r \ {c}))
    (huc : ContinuousOn u (closedBall c r \ {c}))
    (hbdd : ∃ B : ℝ, ∀ z ∈ ball c r \ {c}, u z ≤ B)
    (hsph : ∀ z ∈ sphere c r, u z ≤ M) :
    ∀ z ∈ ball c r \ {c}, u z ≤ M := by
  obtain ⟨B, hB⟩ := hbdd
  intro z hz
  have hnp : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ))
    (by simpa using ((show Continuous fun ε : ℝ ↦ M + ε * (Real.log r - Real.log ‖z - c‖) by
      fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_)
  let δ := min (‖z - c‖ / 2) (r * Real.exp ((M - B) / ε))
  have hδ0 : 0 < δ := lt_min (half_pos hnp) (mul_pos hr (Real.exp_pos _))
  have hδz : δ < ‖z - c‖ := (min_le_left _ _).trans_lt (half_lt_self hnp)
  let A := ball c r \ closedBall c δ
  have hAo : IsOpen A := isOpen_ball.sdiff isClosed_closedBall
  have hAc : closure A ⊆ closedBall c r \ ball c δ := closure_minimal
    (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall)
    (isClosed_closedBall.sdiff isOpen_ball)
  have hAs := hAc.trans (sdiff_subset_sdiff_right (singleton_subset_iff.mpr (mem_ball_self hδ0)))
  have hne : ∀ w ∈ A, w ≠ c := fun _ hw h ↦ hw.2 (h ▸ mem_closedBall_self hδ0.le)
  refine (hu.mono (V := A) fun w hw ↦ ⟨hw.1, hne w hw⟩).le_of_le_frontier
    (h := fun w ↦ M + ε * (Real.log r - Real.log ‖w - c‖))
    hAo (isBounded_ball.subset sdiff_subset) (huc.mono hAs)
    (fun w hw ↦ (harmonicAt_const M).add (((harmonicAt_const _).sub
      ((analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
        (sub_ne_zero.mpr (hne w hw)))).const_smul))
    (by fun_prop (disch := exact fun w hw ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hAs hw).2)))
    (fun w hw ↦ ?_) z (subset_closure ⟨hz.1, mt mem_closedBall_iff_norm.mp hδz.not_ge⟩)
  obtain ⟨hwc, hwA⟩ := hAo.frontier_eq ▸ hw
  obtain ⟨hwr, hwδ⟩ := hAc hwc
  by_cases hb : w ∈ ball c r
  · have hn : ‖w - c‖ = δ := mem_sphere_iff_norm.mp
      (closedBall_sdiff_ball (x := c) (ε := δ) ▸ ⟨not_not.mp fun h ↦ hwA ⟨hb, h⟩, hwδ⟩)
    have hm := mul_le_mul_of_nonneg_left ((Real.log_le_log hδ0 (min_le_right _ _)).trans_eq
      (by rw [Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp])) hε.le
    rw [mul_add, mul_div_cancel₀ _ hε.ne'] at hm
    rw [hn]; linarith [hB w ⟨hb, (hAs hwc).2⟩]
  · have hws : w ∈ sphere c r := closedBall_sdiff_ball (x := c) (ε := r) ▸ ⟨hwr, hb⟩
    simpa [mem_sphere_iff_norm.mp hws] using hsph w hws

theorem harmonicOnNhd_removable_singularity {u : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hu : HarmonicOnNhd u (ball c r \ {c}))
    (hbdd : ∃ B : ℝ, ∀ z ∈ ball c r \ {c}, |u z| ≤ B) :
    ∃ v : ℂ → ℝ, HarmonicOnNhd v (ball c r) ∧ EqOn v u (ball c r \ {c}) := by
  obtain ⟨B, hB⟩ := hbdd
  have hρ := half_pos hr
  have hcb : closedBall c (r / 2) \ {c} ⊆ ball c r \ {c} :=
    sdiff_subset_sdiff_left (closedBall_subset_ball (half_lt_self hr))
  have hbl := (sdiff_subset_sdiff_left ball_subset_closedBall).trans hcb
  obtain ⟨H, hH, hHc, hHu⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere <|
      hu.continuousOn.mono fun z hz ↦ hcb ⟨sphere_subset_closedBall hz,
        fun (h : z = c) ↦ hρ.ne (by simpa [h] using hz)⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall c (r / 2)).exists_bound_of_continuousOn hHc
  have hd := (hu.mono hbl).sub (hH.mono sdiff_subset)
  have hdc := (hu.continuousOn.mono hcb).sub (hHc.mono sdiff_subset)
  have hle := subharmonicOn_le_of_le_sphere_punctured (M := 0) hρ
    (hd.subharmonicOn.sup hd.neg.subharmonicOn (isOpen_ball.sdiff isClosed_singleton))
    (hdc.sup hdc.neg)
    ⟨B + M, fun z hz ↦ by
      simpa only [Pi.sup_apply, Pi.neg_apply, Pi.sub_apply, ← abs_eq_max_neg] using
        (abs_sub (u z) (H z)).trans
          (add_le_add (hB z (hbl hz)) (Real.norm_eq_abs _ ▸ hM z (ball_subset_closedBall hz.1)))⟩
    fun z hz ↦ by simp [hHu hz]
  refine ⟨fun z ↦ if z = c then H c else u z, fun z hz ↦ ?_, fun _ hz ↦ ite_eq_right hz.2⟩
  by_cases hzc : z = c
  · subst hzc
    refine (harmonicAt_congr_nhds <| eventually_of_mem (ball_mem_nhds z hρ) fun w hw ↦ ?_).2
      (hH z (mem_ball_self hρ))
    by_cases hwc : w = z
    · simp [hwc]
    · obtain ⟨h1, h2⟩ : u w ≤ H w ∧ H w ≤ u w := by simpa using hle w ⟨hw, hwc⟩
      exact (ite_eq_right hwc).trans (le_antisymm h1 h2)
  · exact (harmonicAt_congr_nhds <| eventually_of_mem (isOpen_ne.mem_nhds hzc)
      fun _ hw ↦ ite_eq_right hw).2 (hu z ⟨hz, hzc⟩)

theorem planarPoissonIntegral_osc_le {g : ℂ → ℝ} {m M : ℝ}
    (hg : ContinuousOn g (sphere (0 : ℂ) 1))
    (hbounds : ∀ ζ ∈ sphere (0 : ℂ) 1, m ≤ g ζ ∧ g ζ ≤ M)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ sphere (0 : ℂ) (1 / 2 : ℝ))
    (hw₂ : w₂ ∈ sphere (0 : ℂ) (1 / 2 : ℝ)) :
    TauCeti.planarPoissonIntegral g 0 1 w₁ - TauCeti.planarPoissonIntegral g 0 1 w₂ ≤
      (2 / 3 : ℝ) * (M - m) := by
  have hlow : ∀ {f : ℂ → ℝ} (a : ℝ), ContinuousOn f (sphere (0 : ℂ) 1) →
      (∀ ζ ∈ sphere (0 : ℂ) 1, a ≤ f ζ) → ∀ w ∈ sphere (0 : ℂ) (1 / 2 : ℝ),
      (1 / 3 : ℝ) * (circleAverage f 0 1 - a) ≤ TauCeti.planarPoissonIntegral f 0 1 w - a := by
    intro f a hf ha w hw
    have hf' : ContinuousOn f (sphere (0 : ℂ) |(1 : ℝ)|) := by simpa using hf
    have hwb : w ∈ ball (0 : ℂ) |(1 : ℝ)| := by
      rw [abs_one, mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hw]; norm_num
    rw [TauCeti.planarPoissonIntegral_sub_const hf'.circleIntegrable' hwb a]
    conv_lhs => rw [← circleAverage_const a 0 1, ← circleAverage_sub hf'.circleIntegrable'
      (circleIntegrable_const a 0 1), ← smul_eq_mul, ← circleAverage_smul]
    have hfs := hf'.sub (continuousOn_const (c := a))
    refine circleAverage_mono (continuousOn_const.smul hfs).circleIntegrable'
      ((TauCeti.continuousOn_poissonKernel (disjoint_right.mp sphere_disjoint_ball hwb)).mul
        hfs).circleIntegrable' fun ζ hζ ↦
      mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (ha ζ (by simpa using hζ)))
    rw [abs_one] at hζ; rw [mem_sphere_zero_iff_norm] at hζ hw
    have hp : 0 < ‖ζ - w‖ := by linarith [norm_sub_norm_le ζ w]
    rw [poissonKernel_def, sub_zero, sub_zero, hζ, hw,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_sub_le ζ w]
  have h2 := hlow (-M) (hg.const_smul (-1 : ℝ)) (fun ζ hζ ↦ by simpa using (hbounds ζ hζ).2) w₁ hw₁
  simp only [circleAverage_smul, TauCeti.planarPoissonIntegral_smul, smul_eq_mul] at h2
  linarith [hlow m hg (fun ζ hζ ↦ (hbounds ζ hζ).1) w₂ hw₂]

end Complex.Uniformization

end
