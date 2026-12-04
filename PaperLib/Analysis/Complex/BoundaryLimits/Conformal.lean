/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BoundaryLimits.Lindelof

import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RadialLimit
import TauCeti.Analysis.Complex.Conformal.SquareRoots
import TauCeti.Analysis.Complex.RadialUniqueness

/-!
# Fatou, F. and M. Riesz, and Lehto–Virtanen Theorems for Conformal Maps on the Unit Disc

This module proves the boundary limit theorems for arbitrary conformal (holomorphic injective)
maps `φ : ℂ → ℂ` on `ball 0 1` (which automatically omit at least one complex value by Liouville's
theorem on the inverse, `Complex.image_ne_univ_of_differentiableOn_injOn`), using the Koebe
square-root / Möbius bounded reduction `φ z = a + (b + r / B z) ^ 2` where `B` is a bounded
conformal map from `ball 0 1` into `ball 0 1`.

## Main declarations

- `Complex.image_ne_univ_of_differentiableOn_injOn`: every conformal map on `ball 0 1` omits at
  least one complex value.
- `Complex.ae_hasRadialLimitAt_of_differentiableOn_injOn`: Fatou–Riesz a.e. existence of radial
  limits in `OnePoint ℂ` for conformal maps on `ball 0 1`.
- `Complex.ae_radialLimit_ne_of_differentiableOn_injOn`,
  `Complex.ae_finite_radialLimitAt_of_differentiableOn_injOn`: F. and M. Riesz uniqueness — for
  any fixed `v : OnePoint ℂ`, `unitCircleMeasure`-a.e. `ζ` has a radial limit distinct from `v`
  (in particular finite a.e.).
- `Complex.tendsto_stolz_of_injOn_of_tendsto_curve`,
  `Complex.hasAngularLimitAt_of_injOn_of_tendsto_curve`,
  `Complex.tendsto_genStolzAngle_of_injOn_of_tendsto_curve`: Lehto–Virtanen angular limit theorem
  for conformal maps on `ball 0 1`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate OnePoint Real

namespace Complex

/-- Every holomorphic injection on `ball (0 : ℂ) 1` omits at least one complex value (by
Liouville's theorem applied to its holomorphic inverse). -/
theorem image_ne_univ_of_differentiableOn_injOn {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hinj : InjOn φ (ball (0 : ℂ) 1)) :
    φ '' ball (0 : ℂ) 1 ≠ univ := by
  intro huniv
  let g : ℂ → ℂ := Function.invFunOn φ (ball (0 : ℂ) 1)
  have hg_diff : Differentiable ℂ g := by
    have hdiff := DifferentiableOn.invFunOn hφ isOpen_ball hinj
    rw [huniv] at hdiff
    exact differentiableOn_univ.mp hdiff
  have hg_bdd : ∀ w : ℂ, ‖g w‖ ≤ 1 := fun w ↦ by
    have hw : w ∈ φ '' ball (0 : ℂ) 1 := by rw [huniv]; exact mem_univ w
    exact (mem_ball_zero_iff.mp ((surjOn_image φ (ball 0 1)).mapsTo_invFunOn hw)).le
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hhalf_mem : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by norm_num)]; norm_num
  have heq : g (φ 0) = g (φ ((1 / 2 : ℝ) : ℂ)) :=
    hg_diff.apply_eq_apply_of_bounded
      (isBounded_iff_forall_norm_le.mpr ⟨1, forall_mem_range.mpr hg_bdd⟩)
      (φ 0) (φ ((1 / 2 : ℝ) : ℂ))
  dsimp [g] at heq
  rw [hinj.leftInvOn_invFunOn h0_mem, hinj.leftInvOn_invFunOn hhalf_mem] at heq
  have hre := congrArg Complex.re heq
  simp at hre

private lemma conformal_sq_mobius_decomp {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hinj : InjOn φ (ball (0 : ℂ) 1))
    {a : ℂ} (ha : a ∉ φ '' ball (0 : ℂ) 1) :
    ∃ (ψ B : ℂ → ℂ) (b : ℂ) (r : ℝ), 0 < r ∧
      DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧ InjOn ψ (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ψ z ^ 2 = φ z - a) ∧
      DifferentiableOn ℂ B (ball (0 : ℂ) 1) ∧ InjOn B (ball (0 : ℂ) 1) ∧
      MapsTo B (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, B z ≠ 0) ∧
      ball b r ⊆ (ψ '' ball (0 : ℂ) 1)ᶜ ∧
      (∀ z ∈ ball (0 : ℂ) 1, B z = (r : ℂ) / (ψ z - b)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, φ z = a + (b + (r : ℂ) / B z) ^ 2) := by
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have : ContractibleSpace (ball (0 : ℂ) 1) := contractibleSpace_ball one_pos
    exact SimplyConnectedSpace.ofContractible _
  have hsq_roots : TauCeti.HasHolomorphicSquareRoots (ball (0 : ℂ) 1) :=
    hsc.hasHolomorphicSquareRoots isOpen_ball
  have hnz : (0 : ℂ) ∉ (fun z ↦ φ z - a) '' ball (0 : ℂ) 1 := by
    rintro ⟨z, hz, hza⟩
    exact ha ⟨z, hz, sub_eq_zero.mp hza⟩
  obtain ⟨ψ, hψ_diff, hψ_sq⟩ := hsq_roots.exists_differentiableOn_sq_eq (hφ.sub_const a) hnz
  have hψ_inj : InjOn ψ (ball (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have h1 : ψ z₁ ^ 2 = φ z₁ - a := hψ_sq (x := z₁) hz₁
    have h2 : ψ z₂ ^ 2 = φ z₂ - a := hψ_sq (x := z₂) hz₂
    have hsq : φ z₁ - a = φ z₂ - a := by rw [← h1, ← h2, heq]
    exact hinj hz₁ hz₂ (sub_left_inj.mp hsq)
  have hψ_disj : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, ψ z ≠ -ψ w := fun z hz w hw heq ↦ by
    have h1 : ψ z ^ 2 = φ z - a := hψ_sq (x := z) hz
    have h2 : ψ w ^ 2 = φ w - a := hψ_sq (x := w) hw
    have hsq : φ z - a = φ w - a := by rw [← h1, ← h2, heq, neg_sq]
    have hzw : z = w := hinj hz hw (sub_left_inj.mp hsq)
    rw [hzw] at heq
    have h0 : ψ w = 0 := by
      have : 2 * ψ w = 0 := by linear_combination heq
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have hfa : φ w - a = 0 := by
      calc φ w - a = ψ w ^ 2 := h2.symm
        _ = 0 := by rw [h0]; ring
    exact hnz ⟨w, hw, hfa⟩
  let b : ℂ := -ψ 0
  have hb_in : b ∈ (-ψ) '' ball (0 : ℂ) 1 := ⟨0, mem_ball_self one_pos, rfl⟩
  have hneg_open : IsOpen ((-ψ) '' ball (0 : ℂ) 1) := by
    have hneg_diff : DifferentiableOn ℂ (-ψ) (ball (0 : ℂ) 1) := hψ_diff.neg
    have hneg_inj : InjOn (-ψ) (ball (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ h ↦
      hψ_inj hz₁ hz₂ (neg_inj.mp h)
    exact TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hneg_diff hneg_inj
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hneg_open b hb_in
  have hball_disj : ball b r ⊆ (ψ '' ball (0 : ℂ) 1)ᶜ := by
    intro w hw hwψ
    obtain ⟨z, hz, rfl⟩ := hwψ
    obtain ⟨u, hu, huw⟩ := hr_sub hw
    exact hψ_disj z hz u hu (by simpa using huw.symm)
  let B : ℂ → ℂ := fun z ↦ (r : ℂ) / (ψ z - b)
  have hψ_ne_b : ∀ z ∈ ball (0 : ℂ) 1, ψ z - b ≠ 0 := fun z hz h ↦ by
    have hzb : ψ z = b := sub_eq_zero.mp h
    exact hball_disj (mem_ball_self hr) ⟨z, hz, hzb⟩
  have hB_diff : DifferentiableOn ℂ B (ball (0 : ℂ) 1) :=
    (differentiableOn_const (r : ℂ)).div (hψ_diff.sub_const b) hψ_ne_b
  have hB_inj : InjOn B (ball (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hinv : (ψ z₁ - b)⁻¹ = (ψ z₂ - b)⁻¹ := by
      have := congrArg (· / (r : ℂ)) heq
      simpa [B, div_eq_mul_inv, hr0] using this
    exact hψ_inj hz₁ hz₂ (sub_left_inj.mp (inv_inj.mp hinv))
  have hψ_open : IsOpen (ψ '' ball (0 : ℂ) 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hψ_diff hψ_inj
  have hB_maps : MapsTo B (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hdist : r ≤ dist (ψ z) b := by
      by_contra hlt; push Not at hlt
      exact hball_disj hlt ⟨z, hz, rfl⟩
    have hnorm_ge : r ≤ ‖ψ z - b‖ := by simpa [Complex.dist_eq] using hdist
    have hden_pos : 0 < ‖ψ z - b‖ := lt_of_lt_of_le hr hnorm_ge
    rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hr.le, div_lt_one hden_pos]
    by_contra hle; push Not at hle
    have hnorm_eq : ‖ψ z - b‖ = r := le_antisymm hle hnorm_ge
    obtain ⟨u, hu, huw⟩ := Metric.isOpen_iff.mp hψ_open (ψ z) (mem_image_of_mem ψ hz)
    let t : ℝ := min (1 / 2) (u / (2 * r))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_lt_one : t < 1 := lt_of_le_of_lt ht_le_half (by norm_num)
    let w : ℂ := ψ z + (t : ℂ) * (b - ψ z)
    have hw_u : w ∈ ball (ψ z) u := by
      rw [mem_ball, Complex.dist_eq, show w - ψ z = (t : ℂ) * (b - ψ z) by dsimp [w]; ring,
        norm_mul, Complex.norm_of_nonneg ht_pos.le, norm_sub_rev, hnorm_eq]
      have htu : t ≤ u / (2 * r) := min_le_right _ _
      have h1 : t * r ≤ (u / (2 * r)) * r := mul_le_mul_of_nonneg_right htu hr.le
      have h2 : (u / (2 * r)) * r = u / 2 := by field_simp [hr.ne']
      linarith
    have hw_r : w ∈ ball b r := by
      rw [mem_ball, Complex.dist_eq,
        show w - b = ((1 - t : ℝ) : ℂ) * (ψ z - b) by dsimp [w]; push_cast; ring,
        norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ht_lt_one.le), hnorm_eq]
      nlinarith
    exact hball_disj hw_r (huw hw_u)
  have hB_nz : ∀ z ∈ ball (0 : ℂ) 1, B z ≠ 0 := fun z hz ↦
    div_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (hψ_ne_b z hz)
  have hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = a + (b + (r : ℂ) / B z) ^ 2 := fun z hz ↦ by
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hinv : (r : ℂ) / B z = ψ z - b := by
      dsimp [B]; field_simp [hr0, hψ_ne_b z hz]
    have hsq : ψ z ^ 2 = φ z - a := hψ_sq (x := z) hz
    rw [hinv, add_sub_cancel, hsq, add_sub_cancel]
  exact ⟨ψ, B, b, r, hr, hψ_diff, hψ_inj, hψ_sq, hB_diff, hB_inj, hB_maps, hB_nz,
    hball_disj, fun _ _ ↦ rfl, hφ_eq⟩

private lemma tendsto_coe_onePoint_of_tendsto_zero {f g : ℝ → ℂ} {l : Filter ℝ}
    {a b : ℂ} {r : ℝ} (hlim : Tendsto g l (𝓝 0)) (hg_ne : ∀ᶠ t in l, g t ≠ 0)
    (hfeq : ∀ᶠ t in l, f t = a + (b + (r : ℂ) / g t) ^ 2) (hr : 0 < r) :
    Tendsto (fun t ↦ (f t : OnePoint ℂ)) l (𝓝 (∞ : OnePoint ℂ)) := by
  have hnorm : Tendsto (fun t ↦ ‖g t‖) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hlim.norm, hg_ne.mono fun _ ht ↦ norm_pos_iff.mpr ht⟩
  have hdiv : Tendsto (fun t ↦ r / ‖g t‖) l atTop :=
    (tendsto_const_nhds.pos_mul_atTop hr (tendsto_inv_nhdsGT_zero.comp hnorm)).congr
      (fun t ↦ (div_eq_mul_inv _ _).symm)
  have hsq : Tendsto (fun t ↦ (r / ‖g t‖ - ‖b‖) ^ 2 - ‖a‖) l atTop := by
    have h1 : Tendsto (fun t ↦ r / ‖g t‖ - ‖b‖) l atTop :=
      Filter.tendsto_atTop.mpr fun M ↦
        (hdiv.eventually_ge_atTop (M + ‖b‖)).mono fun t ht ↦ by linarith
    have h2 : Tendsto (fun t ↦ (r / ‖g t‖ - ‖b‖) ^ 2) l atTop :=
      Filter.tendsto_atTop.mpr fun M ↦ by
        filter_upwards [h1.eventually_ge_atTop (max M 1)] with t ht
        have h1t : 1 ≤ r / ‖g t‖ - ‖b‖ := (le_max_right _ _).trans ht
        nlinarith [le_max_left M 1]
    exact Filter.tendsto_atTop.mpr fun M ↦
      (h2.eventually_ge_atTop (M + ‖a‖)).mono fun t ht ↦ by linarith
  have hnorm_top : Tendsto (fun t ↦ ‖f t‖) l atTop := by
    refine tendsto_atTop_mono' l ?_ hsq
    filter_upwards [hfeq, hdiv.eventually_ge_atTop ‖b‖] with t ht hge
    rw [ht]
    have htri : r / ‖g t‖ - ‖b‖ ≤ ‖b + (r : ℂ) / g t‖ := by
      have h1 := norm_sub_norm_le ((r : ℂ) / g t) (-b)
      rw [sub_neg_eq_add, norm_neg, norm_div, Complex.norm_of_nonneg hr.le, add_comm] at h1
      exact h1
    have hsq1 : (r / ‖g t‖ - ‖b‖) ^ 2 ≤ ‖(b + (r : ℂ) / g t) ^ 2‖ := by
      rw [norm_pow]; exact (sq_le_sq₀ (sub_nonneg.mpr hge) (norm_nonneg _)).mpr htri
    have htri3 : ‖(b + (r : ℂ) / g t) ^ 2‖ - ‖a‖ ≤ ‖a + (b + (r : ℂ) / g t) ^ 2‖ := by
      have h2 := norm_sub_norm_le ((b + (r : ℂ) / g t) ^ 2) (-a)
      rwa [sub_neg_eq_add, norm_neg, add_comm ((b + (r : ℂ) / g t) ^ 2) a] at h2
    linarith
  have hcocomp : Tendsto f l (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    filter_upwards [hnorm_top.eventually_gt_atTop R] with t ht hmem
    have hle := mem_closedBall_zero_iff.mp (hR hmem)
    linarith
  exact OnePoint.tendsto_coe_infty.comp hcocomp

private lemma ae_unitCircleMeasure_of_ae_angle {P : ℂ → Prop}
    (hP : MeasurableSet {ξ ∈ unitCircleSet | P ξ})
    (hae : ∀ᵐ θ : ℝ, P (circleMap 0 1 θ)) :
    ∀ᵐ ξ ∂unitCircleMeasure, P ξ := by
  have hae' : ∀ᵐ θ : ℝ ∂(volume.restrict (Ioc (0 : ℝ) (2 * π))), P (unitCircleParam θ) :=
    (ae_restrict_of_ae hae).mono fun θ hθ ↦ by rwa [unitCircleParam_eq_circleMap]
  have hzero : volume.restrict (Ioc (0 : ℝ) (2 * π))
      {θ : ℝ | ¬ P (unitCircleParam θ)} = 0 := ae_iff.mp hae'
  have hcompl_meas : MeasurableSet ({ξ ∈ unitCircleSet | P ξ}ᶜ) := hP.compl
  have hnull : unitCircleMeasure ({ξ ∈ unitCircleSet | P ξ}ᶜ ∩ unitCircleSet) = 0 := by
    rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_unitCircleParam (hcompl_meas.inter measurableSet_unitCircleSet)]
    have hpre : unitCircleParam ⁻¹' ({ξ ∈ unitCircleSet | P ξ}ᶜ ∩ unitCircleSet) =
        {θ : ℝ | ¬ P (unitCircleParam θ)} := by
      ext θ; simp
    rw [hpre, hzero, mul_zero]
  rw [ae_iff]
  have hsub :
      {ξ : ℂ | ¬ P ξ} ⊆ ({ξ ∈ unitCircleSet | P ξ}ᶜ ∩ unitCircleSet) ∪ unitCircleSetᶜ := by
    intro ξ hξ
    by_cases hs : ξ ∈ unitCircleSet
    · left; exact ⟨fun h ↦ hξ h.2, hs⟩
    · right; exact hs
  exact measure_mono_null hsub (measure_union_null hnull (ae_iff.mp ae_mem_unitCircleSet))

/-- **Fatou–Riesz theorem for conformal maps**: every conformal map `φ : ℂ → ℂ` on `ball 0 1`
admits radial limits in `OnePoint ℂ` at `unitCircleMeasure`-a.e. boundary point. -/
theorem ae_hasRadialLimitAt_of_differentiableOn_injOn {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hinj : InjOn φ (ball (0 : ℂ) 1)) :
    ∀ᵐ ξ ∂unitCircleMeasure,
      ∃ v : OnePoint ℂ, HasRadialLimitAt (fun z ↦ (φ z : OnePoint ℂ)) ξ v := by
  obtain ⟨a, ha⟩ := nonempty_compl.mpr (image_ne_univ_of_differentiableOn_injOn hφ hinj)
  obtain ⟨_, B, b, r, hr, _, _, _, hB_diff, hB_inj, hB_maps, hB_nz, _, _, hφ_eq⟩ :=
    conformal_sq_mobius_decomp hφ hinj ha
  have hvol : volume (B '' ball (0 : ℂ) 1) ≠ ⊤ := by
    have hle : volume (B '' ball (0 : ℂ) 1) ≤ volume (ball (0 : ℂ) 1) :=
      measure_mono hB_maps.image_subset
    exact ne_top_of_le_ne_top measure_ball_lt_top.ne hle
  have hae_B := TauCeti.ae_exists_tendsto_circleMap_of_injOn_of_volume_image_ne_top
    hB_diff one_pos hB_inj hvol
  have hmeas : MeasurableSet
      {ξ ∈ unitCircleSet | ∃ v : OnePoint ℂ, HasRadialLimitAt (fun z ↦ (φ z : OnePoint ℂ)) ξ v} :=
    measurableSet_hasRadialLimitAt (OnePoint.continuous_coe.comp_continuousOn hφ.continuousOn)
  refine ae_unitCircleMeasure_of_ae_angle hmeas (hae_B.mono fun θ ⟨L, hL⟩ ↦ ?_)
  have hlim_rad : Tendsto (fun s : ℝ ↦ B ((s : ℂ) * circleMap 0 1 θ)) (𝓝[<] 1) (𝓝 L) := by
    refine hL.congr' (Eventually.of_forall fun s ↦ ?_)
    simp [circleMap, mul_comm]
  have hev_ball : ∀ᶠ s : ℝ in 𝓝[<] 1, (s : ℂ) * circleMap 0 1 θ ∈ ball (0 : ℂ) 1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs.1.le,
      norm_circleMap_zero, abs_one, mul_one]
    exact hs.2
  have hfeq : ∀ᶠ s : ℝ in 𝓝[<] 1,
      φ ((s : ℂ) * circleMap 0 1 θ) = a + (b + (r : ℂ) / B ((s : ℂ) * circleMap 0 1 θ)) ^ 2 :=
    hev_ball.mono fun s hs ↦ hφ_eq _ hs
  have hg_ne : ∀ᶠ s : ℝ in 𝓝[<] 1, B ((s : ℂ) * circleMap 0 1 θ) ≠ 0 :=
    hev_ball.mono fun s hs ↦ hB_nz _ hs
  by_cases hL0 : L = 0
  · subst hL0
    exact ⟨∞, tendsto_coe_onePoint_of_tendsto_zero hlim_rad hg_ne hfeq hr⟩
  · refine ⟨((a + (b + (r : ℂ) / L) ^ 2 : ℂ) : OnePoint ℂ), ?_⟩
    have hφ_lim : Tendsto (fun s : ℝ ↦ φ ((s : ℂ) * circleMap 0 1 θ)) (𝓝[<] 1)
        (𝓝 (a + (b + (r : ℂ) / L) ^ 2)) := by
      have hquot :=
        ((tendsto_const_nhds (x := b)).add
          ((tendsto_const_nhds (x := (r : ℂ))).div hlim_rad hL0)).pow 2
      exact ((tendsto_const_nhds (x := a)).add hquot).congr' (hfeq.mono fun s hs ↦ hs.symm)
    exact OnePoint.continuous_coe.continuousAt.tendsto.comp hφ_lim

/-- **F. and M. Riesz uniqueness for conformal maps**: for any conformal map `φ : ℂ → ℂ` on
`ball 0 1` and any fixed target `v : OnePoint ℂ`, `unitCircleMeasure`-a.e. `ζ` has a radial limit
distinct from `v`. -/
theorem ae_radialLimit_ne_of_differentiableOn_injOn {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hinj : InjOn φ (ball (0 : ℂ) 1))
    (v : OnePoint ℂ) :
    ∀ᵐ ζ ∂unitCircleMeasure,
      (∃ w : OnePoint ℂ, HasRadialLimitAt (fun z ↦ (φ z : OnePoint ℂ)) ζ w) ∧
        radialLimit (fun z ↦ (φ z : OnePoint ℂ)) ζ ≠ v := by
  have hae_ex := ae_hasRadialLimitAt_of_differentiableOn_injOn hφ hinj
  have hmeas_v : MeasurableSet
      {ζ ∈ unitCircleSet | HasRadialLimitAt (fun z ↦ (φ z : OnePoint ℂ)) ζ v} := by
    have heq : {ζ ∈ unitCircleSet | HasRadialLimitAt (fun z ↦ (φ z : OnePoint ℂ)) ζ v} =
        {ζ ∈ unitCircleSet | ∃ w ∈ ({v} : Set (OnePoint ℂ)),
          HasRadialLimitAt (fun z ↦ (φ z : OnePoint ℂ)) ζ w} := by
      ext ζ; simp
    rw [heq]
    exact measurableSet_radialLimit_preimage
      (OnePoint.continuous_coe.comp_continuousOn hφ.continuousOn) (measurableSet_singleton v)
  suffices hzero : unitCircleMeasure
      {ζ ∈ unitCircleSet | HasRadialLimitAt (fun z ↦ (φ z : OnePoint ℂ)) ζ v} = 0 by
    have hnot : ∀ᵐ ζ ∂unitCircleMeasure,
        ¬ HasRadialLimitAt (fun z ↦ (φ z : OnePoint ℂ)) ζ v := by
      rw [ae_iff]
      refine measure_mono_null (fun ζ hζ ↦ ?_)
        (measure_union_null hzero (ae_iff.mp ae_mem_unitCircleSet))
      by_cases hs : ζ ∈ unitCircleSet
      · exact Or.inl ⟨hs, by simpa using hζ⟩
      · exact Or.inr hs
    filter_upwards [hae_ex, hnot] with ζ hex hnv
    refine ⟨hex, fun heq ↦ hnv ?_⟩
    rw [← heq]; exact hasRadialLimitAt_radialLimit hex
  by_contra hpos
  obtain ⟨a, ha⟩ := nonempty_compl.mpr (image_ne_univ_of_differentiableOn_injOn hφ hinj)
  obtain ⟨_, B, b, r, hr, _, _, _, hB_diff, hB_inj, hB_maps, hB_nz, _, _, hφ_eq⟩ :=
    conformal_sq_mobius_decomp hφ hinj ha
  have hE_Ioc : volume
      ({θ : ℝ | HasRadialLimitAt (fun z ↦ (φ z : OnePoint ℂ)) (circleMap 0 1 θ) v} ∩
        Ioc 0 (2 * π)) ≠ 0 := by
    intro h0
    apply hpos
    rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_unitCircleParam hmeas_v]
    have hsub : unitCircleParam ⁻¹'
        {ζ ∈ unitCircleSet | HasRadialLimitAt (fun z ↦ (φ z : OnePoint ℂ)) ζ v} ∩
        Ioc 0 (2 * π) ⊆
        {θ : ℝ | HasRadialLimitAt (fun z ↦ (φ z : OnePoint ℂ)) (circleMap 0 1 θ) v} ∩
        Ioc 0 (2 * π) := fun θ ⟨h1, h2⟩ ↦ by
      rw [mem_preimage, mem_ofPred_eq, unitCircleParam_eq_circleMap] at h1
      exact ⟨h1.2, h2⟩
    rw [Measure.restrict_apply (measurable_unitCircleParam hmeas_v),
      measure_mono_null hsub h0, mul_zero]
  let E : Set ℝ :=
    {θ : ℝ | HasRadialLimitAt (fun z ↦ (φ z : OnePoint ℂ)) (circleMap 0 1 θ) v} ∩ Ioc 0 (2 * π)
  have hB_const_of : ∀ w : ℂ,
      (∀ θ ∈ E, Tendsto (fun s : ℝ ↦ B (circleMap 0 s θ)) (𝓝[<] 1) (𝓝 w)) → False := by
    intro w hw
    have heq : EqOn B (fun _ ↦ w) (ball (0 : ℂ) 1) :=
      TauCeti.eqOn_const_ball_of_tendsto_circleMap hB_diff
        (fun z hz ↦ (mem_ball_zero_iff.mp (hB_maps hz)).le) hE_Ioc hw
    have h01 : (0 : ℂ) = 1 / 2 :=
      hB_inj (mem_ball_self one_pos) (by norm_num)
        ((heq (mem_ball_self one_pos)).trans (heq (by norm_num)).symm)
    norm_num at h01
  cases v using OnePoint.rec with
  | infty =>
    refine hB_const_of 0 fun θ hθ ↦ ?_
    have hlim_inf : Tendsto (fun s : ℝ ↦ (φ ((s : ℂ) * circleMap 0 1 θ) : OnePoint ℂ))
        (𝓝[<] 1) (𝓝 (∞ : OnePoint ℂ)) := hθ.1
    have hnorm_inf : Tendsto (fun s : ℝ ↦ ‖φ ((s : ℂ) * circleMap 0 1 θ)‖) (𝓝[<] 1) atTop := by
      have hcc : Tendsto (fun s : ℝ ↦ φ ((s : ℂ) * circleMap 0 1 θ))
          (𝓝[<] 1) (coclosedCompact ℂ) := by
        rw [← OnePoint.comap_coe_nhds_infty]
        exact tendsto_comap_iff.mpr hlim_inf
      rw [coclosedCompact_eq_cocompact] at hcc
      exact tendsto_norm_cocompact_atTop.comp hcc
    have hev_ball : ∀ᶠ s : ℝ in 𝓝[<] 1, (s : ℂ) * circleMap 0 1 θ ∈ ball (0 : ℂ) 1 := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs.1.le,
        norm_circleMap_zero, abs_one, mul_one]
      exact hs.2
    have hB_lim0 : Tendsto (fun s : ℝ ↦ B ((s : ℂ) * circleMap 0 1 θ)) (𝓝[<] 1) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let M : ℝ := ‖a‖ + (‖b‖ + r / ε) ^ 2 + 1
      filter_upwards [hnorm_inf.eventually_gt_atTop M, hev_ball] with s hs_gt hs_ball
      have hs_eq := hφ_eq _ hs_ball
      rw [dist_zero_right]
      by_contra hge; push Not at hge
      have hBz_ne : B ((s : ℂ) * circleMap 0 1 θ) ≠ 0 := hB_nz _ hs_ball
      have hdiv_le : r / ‖B ((s : ℂ) * circleMap 0 1 θ)‖ ≤ r / ε :=
        div_le_div_of_nonneg_left hr.le hε hge
      have htri : ‖φ ((s : ℂ) * circleMap 0 1 θ)‖ ≤ ‖a‖ + (‖b‖ + r / ε) ^ 2 := by
        rw [hs_eq]
        calc ‖a + (b + (r : ℂ) / B ((s : ℂ) * circleMap 0 1 θ)) ^ 2‖
            ≤ ‖a‖ + ‖(b + (r : ℂ) / B ((s : ℂ) * circleMap 0 1 θ)) ^ 2‖ := norm_add_le _ _
          _ = ‖a‖ + ‖b + (r : ℂ) / B ((s : ℂ) * circleMap 0 1 θ)‖ ^ 2 := by rw [norm_pow]
          _ ≤ ‖a‖ + (‖b‖ + r / ‖B ((s : ℂ) * circleMap 0 1 θ)‖) ^ 2 := by
              gcongr
              have hle := norm_add_le b ((r : ℂ) / B ((s : ℂ) * circleMap 0 1 θ))
              rwa [norm_div, Complex.norm_of_nonneg hr.le] at hle
          _ ≤ ‖a‖ + (‖b‖ + r / ε) ^ 2 := by gcongr
      dsimp [M] at hs_gt; linarith
    refine hB_lim0.congr' (Eventually.of_forall fun s ↦ ?_)
    simp [circleMap, mul_comm]
  | coe z₀ =>
    have hvol_B : volume
        {θ ∈ E | ∃ L : ℂ, Tendsto (fun s : ℝ ↦ B (circleMap 0 s θ)) (𝓝[<] 1) (𝓝 L)} ≠ 0 := by
      have hae_B := TauCeti.ae_exists_tendsto_circleMap_of_injOn_of_volume_image_ne_top hB_diff
        one_pos hB_inj
        (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hB_maps.image_subset))
      intro h0
      apply hE_Ioc
      have hsub : E ⊆ {θ ∈ E | ∃ L : ℂ,
          Tendsto (fun s : ℝ ↦ B (circleMap 0 s θ)) (𝓝[<] 1) (𝓝 L)} ∪
          {θ : ℝ | ¬ ∃ L : ℂ, Tendsto (fun s : ℝ ↦ B (circleMap 0 s θ)) (𝓝[<] 1) (𝓝 L)} := by
        intro θ hθ; by_cases hex : ∃ L, Tendsto (fun s : ℝ ↦ B (circleMap 0 s θ)) (𝓝[<] 1) (𝓝 L)
        · exact Or.inl ⟨hθ, hex⟩
        · exact Or.inr hex
      exact measure_mono_null hsub (measure_union_null h0 (ae_iff.mp hae_B))
    let E₀ := {θ ∈ E | ∃ L : ℂ, Tendsto (fun s : ℝ ↦ B (circleMap 0 s θ)) (𝓝[<] 1) (𝓝 L)}
    have hL_root : ∀ θ ∈ E₀, ∀ {L : ℂ},
        Tendsto (fun s : ℝ ↦ B (circleMap 0 s θ)) (𝓝[<] 1) (𝓝 L) →
        L ≠ 0 ∧ a + (b + (r : ℂ) / L) ^ 2 = z₀ := fun θ hθ L hL ↦ by
      have hlim_z₀ : Tendsto (fun s : ℝ ↦ (φ ((s : ℂ) * circleMap 0 1 θ) : OnePoint ℂ))
          (𝓝[<] 1) (𝓝 (z₀ : OnePoint ℂ)) := hθ.1.1
      have hrad_B : Tendsto (fun s : ℝ ↦ B ((s : ℂ) * circleMap 0 1 θ)) (𝓝[<] 1) (𝓝 L) :=
        hL.congr' (Eventually.of_forall fun s ↦ by simp [circleMap, mul_comm])
      have hev_ball : ∀ᶠ s : ℝ in 𝓝[<] 1, (s : ℂ) * circleMap 0 1 θ ∈ ball (0 : ℂ) 1 := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs.1.le,
          norm_circleMap_zero, abs_one, mul_one]
        exact hs.2
      have hfeq : ∀ᶠ s : ℝ in 𝓝[<] 1,
          φ ((s : ℂ) * circleMap 0 1 θ) = a + (b + (r : ℂ) / B ((s : ℂ) * circleMap 0 1 θ)) ^ 2 :=
        hev_ball.mono fun s hs ↦ hφ_eq _ hs
      have hg_ne : ∀ᶠ s : ℝ in 𝓝[<] 1, B ((s : ℂ) * circleMap 0 1 θ) ≠ 0 :=
        hev_ball.mono fun s hs ↦ hB_nz _ hs
      have hL0 : L ≠ 0 := by
        intro h0; subst h0
        have hinf := tendsto_coe_onePoint_of_tendsto_zero hrad_B hg_ne hfeq hr
        have : (z₀ : OnePoint ℂ) = ∞ := tendsto_nhds_unique hlim_z₀ hinf
        exact OnePoint.coe_ne_infty z₀ this
      have hφ_lim : Tendsto (fun s : ℝ ↦ φ ((s : ℂ) * circleMap 0 1 θ)) (𝓝[<] 1)
          (𝓝 (a + (b + (r : ℂ) / L) ^ 2)) := by
        have hquot :=
          ((tendsto_const_nhds (x := b)).add
            ((tendsto_const_nhds (x := (r : ℂ))).div hrad_B hL0)).pow 2
        exact ((tendsto_const_nhds (x := a)).add hquot).congr' (hfeq.mono fun s hs ↦ hs.symm)
      have hlim_coe := OnePoint.continuous_coe.continuousAt.tendsto.comp hφ_lim
      have heq1 : (a + (b + (r : ℂ) / L) ^ 2 : OnePoint ℂ) = (z₀ : OnePoint ℂ) :=
        tendsto_nhds_unique hlim_coe hlim_z₀
      exact ⟨hL0, OnePoint.coe_eq_coe.mp heq1⟩
    by_cases hz₀a : z₀ = a
    · have hw0 : r / (-b) ∈ ({w : ℂ | w = (r : ℂ) / (-b)} : Set ℂ) := rfl
      have hB_const : ∀ θ ∈ E₀, Tendsto (fun s : ℝ ↦ B (circleMap 0 s θ)) (𝓝[<] 1)
          (𝓝 ((r : ℂ) / (-b))) := fun θ hθ ↦ by
        obtain ⟨L, hL⟩ := hθ.2
        obtain ⟨hL0, hroot⟩ := hL_root θ hθ hL
        have hsq0 : (b + (r : ℂ) / L) ^ 2 = 0 := by rw [hz₀a] at hroot; linear_combination hroot
        have hsum0 : b + (r : ℂ) / L = 0 := sq_eq_zero_iff.mp hsq0
        have hdiv : (r : ℂ) / L = -b := eq_neg_of_add_eq_zero_right hsum0
        have hb0 : -b ≠ 0 := by
          rw [← hdiv]; exact div_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hL0
        have hLeq : L = (r : ℂ) / (-b) := by
          calc L = (r : ℂ) / ((r : ℂ) / L) := by field_simp [hL0, Complex.ofReal_ne_zero.mpr hr.ne']
            _ = (r : ℂ) / (-b) := by rw [hdiv]
        rwa [← hLeq]
      have heq : EqOn B (fun _ ↦ (r : ℂ) / (-b)) (ball (0 : ℂ) 1) :=
        TauCeti.eqOn_const_ball_of_tendsto_circleMap hB_diff
          (fun z hz ↦ (mem_ball_zero_iff.mp (hB_maps hz)).le) hvol_B hB_const
      have h01 : (0 : ℂ) = 1 / 2 :=
        hB_inj (mem_ball_self one_pos) (by norm_num)
          ((heq (mem_ball_self one_pos)).trans (heq (by norm_num)).symm)
      norm_num at h01
    · obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = z₀ - a := by
        obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (z₀ - a)
        exact ⟨s, by rw [← sq] at hs; exact hs.symm⟩
      have hs0 : s ≠ 0 := fun h ↦ hz₀a (sub_eq_zero.mp (by rw [← hs, h, zero_pow two_ne_zero]))
      let w₁ : ℂ := (r : ℂ) / (s - b)
      let w₂ : ℂ := (r : ℂ) / (-s - b)
      let E₁ : Set ℝ := {θ ∈ E₀ | Tendsto (fun s : ℝ ↦ B (circleMap 0 s θ)) (𝓝[<] 1) (𝓝 w₁)}
      let E₂ : Set ℝ := {θ ∈ E₀ | Tendsto (fun s : ℝ ↦ B (circleMap 0 s θ)) (𝓝[<] 1) (𝓝 w₂)}
      have hE₀_sub : E₀ ⊆ E₁ ∪ E₂ := fun θ hθ ↦ by
        obtain ⟨L, hL⟩ := hθ.2
        obtain ⟨hL0, hroot⟩ := hL_root θ hθ hL
        have hsq_eq : (b + (r : ℂ) / L) ^ 2 = s ^ 2 := by
          rw [hs]; linear_combination hroot
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos_s | hneg_s
        · left; refine ⟨hθ, ?_⟩
          have hdiv : (r : ℂ) / L = s - b := by linear_combination hpos_s
          have hsb0 : s - b ≠ 0 := by
            rw [← hdiv]; exact div_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hL0
          have hLeq : L = w₁ := by
            dsimp [w₁]; rw [← hdiv]
            field_simp [hL0, Complex.ofReal_ne_zero.mpr hr.ne']
          rwa [← hLeq]
        · right; refine ⟨hθ, ?_⟩
          have hdiv : (r : ℂ) / L = -s - b := by linear_combination hneg_s
          have hsb0 : -s - b ≠ 0 := by
            rw [← hdiv]; exact div_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hL0
          have hLeq : L = w₂ := by
            dsimp [w₂]; rw [← hdiv]
            field_simp [hL0, Complex.ofReal_ne_zero.mpr hr.ne']
          rwa [← hLeq]
      by_cases h1 : volume E₁ = 0
      · have h2 : volume E₂ ≠ 0 := fun h2 ↦
          hvol_B (measure_mono_null hE₀_sub (measure_union_null h1 h2))
        have heq : EqOn B (fun _ ↦ w₂) (ball (0 : ℂ) 1) :=
          TauCeti.eqOn_const_ball_of_tendsto_circleMap hB_diff
            (fun z hz ↦ (mem_ball_zero_iff.mp (hB_maps hz)).le) h2 (fun _ hθ ↦ hθ.2)
        have h01 : (0 : ℂ) = 1 / 2 :=
          hB_inj (mem_ball_self one_pos) (by norm_num)
            ((heq (mem_ball_self one_pos)).trans (heq (by norm_num)).symm)
        norm_num at h01
      · have heq : EqOn B (fun _ ↦ w₁) (ball (0 : ℂ) 1) :=
          TauCeti.eqOn_const_ball_of_tendsto_circleMap hB_diff
            (fun z hz ↦ (mem_ball_zero_iff.mp (hB_maps hz)).le) h1 (fun _ hθ ↦ hθ.2)
        have h01 : (0 : ℂ) = 1 / 2 :=
          hB_inj (mem_ball_self one_pos) (by norm_num)
            ((heq (mem_ball_self one_pos)).trans (heq (by norm_num)).symm)
        norm_num at h01

/-- **F. and M. Riesz finiteness for conformal maps**: for any conformal map `φ : ℂ → ℂ` on
`ball 0 1`, `unitCircleMeasure`-a.e. boundary point `ζ` admits a finite radial limit in `ℂ`. -/
theorem ae_finite_radialLimitAt_of_differentiableOn_injOn {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hinj : InjOn φ (ball (0 : ℂ) 1)) :
    ∀ᵐ ζ ∂unitCircleMeasure,
      ∃ L : ℂ, HasRadialLimitAt (fun z ↦ (φ z : OnePoint ℂ)) ζ (L : OnePoint ℂ) := by
  filter_upwards [ae_radialLimit_ne_of_differentiableOn_injOn hφ hinj ∞] with ζ ⟨hex, hne⟩
  have hrad := hasRadialLimitAt_radialLimit hex
  cases hrv : radialLimit (fun z ↦ (φ z : OnePoint ℂ)) ζ using OnePoint.rec with
  | infty => exact absurd hrv hne
  | coe L => exact ⟨L, hrv ▸ hrad⟩

/-- **Lehto–Virtanen theorem for conformal maps (`diskStolzAngle` form)**: if `φ : ℂ → ℂ` is
conformal on `ball 0 1` and converges to `L : ℂ` along a continuous curve `γ : [0, 1) → ball 0 1`
landing at `ξ ∈ sphere 0 1`, then `φ z → L` along every Stolz angle `diskStolzAngle α ρ ξ`. -/
theorem tendsto_stolz_of_injOn_of_tendsto_curve {φ : ℂ → ℂ} {ξ L : ℂ} {γ : ℝ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hinj : InjOn φ (ball (0 : ℂ) 1))
    (hξ : ξ ∈ sphere (0 : ℂ) 1)
    (hγ_cont : ContinuousOn γ (Ico 0 1)) (hγ_maps : MapsTo γ (Ico 0 1) (ball (0 : ℂ) 1))
    (hγ_lim : Tendsto γ (𝓝[<] 1) (𝓝 ξ))
    (hφγ : Tendsto (φ ∘ γ) (𝓝[<] 1) (𝓝 L)) :
    ∀ α ∈ Ioo 0 (π / 2), ∀ ρ > 0, Tendsto φ (𝓝[diskStolzAngle α ρ ξ] ξ) (𝓝 L) := by
  obtain ⟨a, ha⟩ := nonempty_compl.mpr (image_ne_univ_of_differentiableOn_injOn hφ hinj)
  obtain ⟨ψ, B, b, r, hr, hψ_diff, _, hψ_sq, hB_diff, _, hB_maps, _, hball_disj, hB_eq, hφ_eq⟩ :=
    conformal_sq_mobius_decomp hφ hinj ha
  have hB_bdd : ∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ ≤ 1 := fun z hz ↦
    (mem_ball_zero_iff.mp (hB_maps hz)).le
  have hψ_cont : ContinuousOn (ψ ∘ γ) (Ico 0 1) := hψ_diff.continuousOn.comp hγ_cont hγ_maps
  have hψγ_sq : Tendsto (fun t ↦ (ψ (γ t)) ^ 2) (𝓝[<] 1) (𝓝 (L - a)) := by
    have h1 : Tendsto (fun t ↦ φ (γ t) - a) (𝓝[<] 1) (𝓝 (L - a)) := hφγ.sub_const a
    refine h1.congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
    exact (hψ_sq (γ t) (hγ_maps ht)).symm
  have hB_tendsto : ∃ w₀ : ℂ, w₀ ≠ 0 ∧ a + (b + (r : ℂ) / w₀) ^ 2 = L ∧
      Tendsto (B ∘ γ) (𝓝[<] 1) (𝓝 w₀) := by
    have hdist_r : ∀ z ∈ ball (0 : ℂ) 1, r ≤ dist (ψ z) b := fun z hz ↦ by
      by_contra hlt; push Not at hlt
      exact hball_disj hlt ⟨z, hz, rfl⟩
    by_cases hLa : L = a
    · have hψ_lim : Tendsto (ψ ∘ γ) (𝓝[<] 1) (𝓝 0) := by
        rw [hLa, sub_self] at hψγ_sq
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
        filter_upwards [Metric.tendsto_nhds.mp hψγ_sq (ε ^ 2) hε2] with t ht
        rw [dist_zero_right, norm_pow] at ht
        rw [Function.comp_apply, dist_zero_right]
        exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ht
      have h0b : (0 : ℂ) - b ≠ 0 := by
        intro h
        have hb0 : b = 0 := by linear_combination -h
        have hdist_ev : ∀ᶠ t : ℝ in 𝓝[<] 1, r ≤ dist (ψ (γ t)) b := by
          filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
          exact hdist_r _ (hγ_maps ht)
        have hlim_dist : Tendsto (fun t ↦ dist (ψ (γ t)) b) (𝓝[<] 1) (𝓝 (dist (0 : ℂ) b)) :=
          (continuous_id.dist continuous_const).continuousAt.tendsto.comp hψ_lim
        have hle : r ≤ dist (0 : ℂ) b := ge_of_tendsto hlim_dist hdist_ev
        rw [hb0, dist_self] at hle
        linarith
      refine ⟨(r : ℂ) / (0 - b), div_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') h0b, ?_, ?_⟩
      · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        field_simp [hr0, h0b]; simp [hLa]
      · have hquot : Tendsto (fun t ↦ (r : ℂ) / (ψ (γ t) - b)) (𝓝[<] 1) (𝓝 ((r : ℂ) / (0 - b))) :=
          tendsto_const_nhds.div (hψ_lim.sub_const b) h0b
        refine hquot.congr' ?_
        filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
        exact (hB_eq _ (hγ_maps ht)).symm
    · obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = L - a := by
        obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (L - a)
        exact ⟨s, by rw [← sq] at hs; exact hs.symm⟩
      have hs0 : s ≠ 0 := fun h ↦ hLa (sub_eq_zero.mp (by rw [← hs, h, zero_pow two_ne_zero]))
      have hnorm_s : 0 < ‖s‖ := norm_pos_iff.mpr hs0
      have hprod_lim : Tendsto (fun t ↦ ‖ψ (γ t) - s‖ * ‖ψ (γ t) + s‖) (𝓝[<] 1) (𝓝 0) := by
        have h1 : (fun t ↦ ‖ψ (γ t) - s‖ * ‖ψ (γ t) + s‖) =
            fun t ↦ ‖(ψ (γ t)) ^ 2 - (L - a)‖ := by
          ext t; rw [← norm_mul, ← hs]; congr 1; ring
        rw [h1]
        simpa [sub_self, norm_zero] using (hψγ_sq.sub_const (L - a)).norm
      have hev_balls : ∀ᶠ t : ℝ in 𝓝[<] 1,
          ψ (γ t) ∈ ball s (‖s‖ / 2) ∨ ψ (γ t) ∈ ball (-s) (‖s‖ / 2) := by
        have hlt : (0 : ℝ) < (‖s‖ / 2) ^ 2 := by positivity
        filter_upwards [hprod_lim.eventually (Iio_mem_nhds hlt)] with t ht
        change ‖ψ (γ t) - s‖ * ‖ψ (γ t) + s‖ < (‖s‖ / 2) ^ 2 at ht
        by_contra hnot
        push Not at hnot
        have h1 : ‖s‖ / 2 ≤ ‖ψ (γ t) - s‖ := by simpa [mem_ball, Complex.dist_eq] using hnot.1
        have h2 : ‖s‖ / 2 ≤ ‖ψ (γ t) + s‖ := by
          simpa [mem_ball, Complex.dist_eq, sub_neg_eq_add] using hnot.2
        have hmul : (‖s‖ / 2) ^ 2 ≤ ‖ψ (γ t) - s‖ * ‖ψ (γ t) + s‖ := by
          rw [sq]; exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
        linarith
      obtain ⟨c, hc1, hc_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
        (hev_balls.and (Ico_mem_nhdsLT zero_lt_one))
      let t₀ : ℝ := max 0 ((c + 1) / 2)
      have ht₀_c : t₀ ∈ Ioo c 1 := ⟨lt_of_lt_of_le (by linarith [show c < 1 from hc1])
        (le_max_right _ _), max_lt zero_lt_one (by linarith [show c < 1 from hc1])⟩
      have hIco_sub : Ico t₀ 1 ⊆ Ioo c 1 := fun t ht ↦ ⟨ht₀_c.1.trans_le ht.1, ht.2⟩
      have hdisj : Disjoint (ball s (‖s‖ / 2)) (ball (-s) (‖s‖ / 2)) := by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        have h1 : dist z s < ‖s‖ / 2 := hz1
        have h2 : dist z (-s) < ‖s‖ / 2 := hz2
        have htri : dist s (-s) ≤ dist z s + dist z (-s) := by
          rw [dist_comm z s]; exact dist_triangle s z (-s)
        have hds : dist s (-s) = 2 * ‖s‖ := by
          rw [Complex.dist_eq, sub_neg_eq_add, ← two_smul ℂ s, norm_smul]; norm_num
        linarith
      have hIco_conn : IsPreconnected ((ψ ∘ γ) '' Ico t₀ 1) :=
        isPreconnected_Ico.image (ψ ∘ γ) (hψ_cont.mono fun t ht ↦ (hc_sub (hIco_sub ht)).2)
      have hsub_union : (ψ ∘ γ) '' Ico t₀ 1 ⊆ ball s (‖s‖ / 2) ∪ ball (-s) (‖s‖ / 2) := by
        rintro _ ⟨t, ht, rfl⟩
        exact (hc_sub (hIco_sub ht)).1
      have h_or := hIco_conn.subset_or_subset isOpen_ball isOpen_ball hdisj hsub_union
      have h_branch_lim : ∀ (u : ℂ), (u ^ 2 = L - a) →
          ((ψ ∘ γ) '' Ico t₀ 1 ⊆ ball u (‖s‖ / 2)) →
          Tendsto (ψ ∘ γ) (𝓝[<] 1) (𝓝 u) := fun u hu_sq hu_sub ↦ by
        have h_ge : ∀ᶠ t : ℝ in 𝓝[<] 1, ‖s‖ / 2 ≤ ‖ψ (γ t) + u‖ := by
          filter_upwards [Ico_mem_nhdsLT ht₀_c.2] with t ht
          have hmem : ψ (γ t) ∈ ball u (‖s‖ / 2) := hu_sub ⟨t, ht, rfl⟩
          have hu_norm : ‖u‖ = ‖s‖ := by
            have hsq_n : ‖u‖ ^ 2 = ‖s‖ ^ 2 := by
              rw [← norm_pow, ← norm_pow, hu_sq, hs]
            nlinarith [norm_nonneg u, norm_nonneg s]
          have htri : ‖(2 : ℂ) * u‖ ≤ ‖u - ψ (γ t)‖ + ‖ψ (γ t) + u‖ := by
            have heq : (2 : ℂ) * u = (u - ψ (γ t)) + (ψ (γ t) + u) := by ring
            rw [heq]; exact norm_add_le _ _
          have h2u : ‖(2 : ℂ) * u‖ = 2 * ‖s‖ := by
            rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, hu_norm]
          have hlt_u : ‖u - ψ (γ t)‖ < ‖s‖ / 2 := by
            simpa [mem_ball, Complex.dist_eq, dist_comm] using hmem
          linarith
        have hprod_u : Tendsto (fun t ↦ ‖ψ (γ t) - u‖ * ‖ψ (γ t) + u‖) (𝓝[<] 1) (𝓝 0) := by
          have h1 : (fun t ↦ ‖ψ (γ t) - u‖ * ‖ψ (γ t) + u‖) =
              fun t ↦ ‖(ψ (γ t)) ^ 2 - (L - a)‖ := by
            ext t; rw [← norm_mul, ← hu_sq]; congr 1; ring
          rw [h1]
          simpa [sub_self, norm_zero] using (hψγ_sq.sub_const (L - a)).norm
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hε' : 0 < ε * (‖s‖ / 2) := mul_pos hε (by positivity)
        filter_upwards [Metric.tendsto_nhds.mp hprod_u (ε * (‖s‖ / 2)) hε', h_ge] with t ht hge
        rw [dist_zero_right, norm_mul, norm_norm, norm_norm] at ht
        change dist (ψ (γ t)) u < ε
        rw [Complex.dist_eq]
        by_contra hge_ε; push Not at hge_ε
        have hmul_le : ε * (‖s‖ / 2) ≤ ‖ψ (γ t) - u‖ * ‖ψ (γ t) + u‖ :=
          mul_le_mul hge_ε hge (by positivity) (norm_nonneg _)
        linarith
      have h_finish : ∀ (u : ℂ), (u ^ 2 = L - a) →
          Tendsto (ψ ∘ γ) (𝓝[<] 1) (𝓝 u) →
          ∃ w₀ : ℂ, w₀ ≠ 0 ∧ a + (b + (r : ℂ) / w₀) ^ 2 = L ∧
            Tendsto (B ∘ γ) (𝓝[<] 1) (𝓝 w₀) := fun u hu_sq hu_lim ↦ by
        have hub : u - b ≠ 0 := by
          intro h
          have hub_eq : u = b := sub_eq_zero.mp h
          have hdist_ev : ∀ᶠ t : ℝ in 𝓝[<] 1, r ≤ dist (ψ (γ t)) b := by
            filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
            exact hdist_r _ (hγ_maps ht)
          have hlim_dist : Tendsto (fun t ↦ dist (ψ (γ t)) b) (𝓝[<] 1) (𝓝 (dist u b)) :=
            (continuous_id.dist continuous_const).continuousAt.tendsto.comp hu_lim
          have hle : r ≤ dist u b := ge_of_tendsto hlim_dist hdist_ev
          rw [hub_eq, dist_self] at hle
          linarith
        refine ⟨(r : ℂ) / (u - b), div_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hub, ?_, ?_⟩
        · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
          have hinv : (r : ℂ) / ((r : ℂ) / (u - b)) = u - b := by field_simp [hr0, hub]
          rw [hinv, add_sub_cancel, hu_sq, add_sub_cancel]
        · have hquot : Tendsto (fun t ↦ (r : ℂ) / (ψ (γ t) - b)) (𝓝[<] 1) (𝓝 ((r : ℂ) / (u - b))) :=
            tendsto_const_nhds.div (hu_lim.sub_const b) hub
          refine hquot.congr' ?_
          filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
          exact (hB_eq _ (hγ_maps ht)).symm
      rcases h_or with hS | hN
      · exact h_finish s hs (h_branch_lim s hs hS)
      · exact h_finish (-s) (by rw [neg_sq, hs]) (h_branch_lim (-s) (by rw [neg_sq, hs]) hN)
  obtain ⟨w₀, hw₀_ne, hLw₀, hB_lim⟩ := hB_tendsto
  intro α hα ρ hρ
  have hB_stolz : Tendsto B (𝓝[diskStolzAngle α ρ ξ] ξ) (𝓝 w₀) :=
    tendsto_stolz_of_bounded_of_tendsto_curve
      hB_diff hB_bdd hξ hγ_cont hγ_maps hγ_lim hB_lim α hα ρ hρ
  have hφ_lim :
      Tendsto (fun z ↦ a + (b + (r : ℂ) / B z) ^ 2) (𝓝[diskStolzAngle α ρ ξ] ξ) (𝓝 L) := by
    rw [← hLw₀]
    exact tendsto_const_nhds.add
      ((tendsto_const_nhds.add ((tendsto_const_nhds (x := (r : ℂ))).div hB_stolz hw₀_ne)).pow 2)
  refine hφ_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (hφ_eq z hz.1).symm

/-- **Lehto–Virtanen theorem for conformal maps (`OnePoint ℂ` angular-limit form)**: if
`φ : ℂ → ℂ` is conformal on `ball 0 1` and converges to `L : ℂ` along a continuous curve
`γ : [0, 1) → ball 0 1` landing at `ξ ∈ sphere 0 1`, then `(↑) ∘ φ` has angular limit
`(L : OnePoint ℂ)` at `ξ`. -/
theorem hasAngularLimitAt_of_injOn_of_tendsto_curve {φ : ℂ → ℂ} {ξ L : ℂ} {γ : ℝ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hinj : InjOn φ (ball (0 : ℂ) 1))
    (hξ : ξ ∈ sphere (0 : ℂ) 1)
    (hγ_cont : ContinuousOn γ (Ico 0 1)) (hγ_maps : MapsTo γ (Ico 0 1) (ball (0 : ℂ) 1))
    (hγ_lim : Tendsto γ (𝓝[<] 1) (𝓝 ξ))
    (hφγ : Tendsto (φ ∘ γ) (𝓝[<] 1) (𝓝 L)) :
    HasAngularLimitAt (fun z ↦ (φ z : OnePoint ℂ)) ξ (L : OnePoint ℂ) := fun α hα ρ hρ ↦
  OnePoint.continuous_coe.continuousAt.tendsto.comp
    (tendsto_stolz_of_injOn_of_tendsto_curve hφ hinj hξ hγ_cont hγ_maps hγ_lim hφγ α hα ρ hρ)

/-- **Lehto–Virtanen theorem along generalized Stolz angles**: under the hypotheses of
`tendsto_stolz_of_injOn_of_tendsto_curve`, `((↑) ∘ φ) z → (L : OnePoint ℂ)` along every
generalized Stolz angle `genStolzAngle α ρ ξ p` (`p ∈ closedBall 0 1`, `ξ ≠ p`). -/
theorem tendsto_genStolzAngle_of_injOn_of_tendsto_curve {φ : ℂ → ℂ} {p ξ L : ℂ} {γ : ℝ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hinj : InjOn φ (ball (0 : ℂ) 1))
    (hp : p ∈ closedBall (0 : ℂ) 1) (hξ : ξ ∈ sphere (0 : ℂ) 1) (hξp : ξ ≠ p)
    (hγ_cont : ContinuousOn γ (Ico 0 1)) (hγ_maps : MapsTo γ (Ico 0 1) (ball (0 : ℂ) 1))
    (hγ_lim : Tendsto γ (𝓝[<] 1) (𝓝 ξ))
    (hφγ : Tendsto (φ ∘ γ) (𝓝[<] 1) (𝓝 L)) :
    ∀ α ∈ Ioo 0 (π / 2), ∀ ρ > 0,
      Tendsto (fun z ↦ (φ z : OnePoint ℂ)) (𝓝[genStolzAngle α ρ ξ p] ξ) (𝓝 (L : OnePoint ℂ)) :=
  (hasAngularLimitAt_iff_genStolzAngle hp hξ hξp).mp
    (hasAngularLimitAt_of_injOn_of_tendsto_curve hφ hinj hξ hγ_cont hγ_maps hγ_lim hφγ)

end Complex
