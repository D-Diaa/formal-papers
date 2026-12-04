/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.GeometricFlowsMinMax.CoordinateLimits
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet

import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.IteratedFDeriv.SpatialJets

/-!
# Hyperplane `C^∞` Gluing and Coordinate Ricci-Flow Spatial-Jet Bootstrap

Provides the Euclidean analytic engine for gluing two smooth Ricci flows across a time slice
`t = b` (Morgan–Tian, Proposition 3.12):

1. `hasFDerivAt_of_continuousOn_off_hyperplane` and `hasDerivAt_of_continuousOn_off_point`:
   mean-value-theorem gluing of Fréchet and 1D derivatives across a hyperplane `{t = b}`.
2. `iteratedFDeriv_slice_eq_iteratedFDerivWithin_comp_inr`, `continuousOn_iteratedFDeriv_slice_Ico`,
   and `continuousOn_glue_of_tendstoUniformlyOn`: continuity of spatial jets across `t = b` from
   compact-uniform convergence as `t → b⁻` and one-sided smoothness on `[b, c)`.
3. `coordGram`, `coordRicciJet`, `nondegJetSet`, `contDiffOn_coordRicciJet`: smoothness (`C^∞`) of
   the coordinate Ricci-flow RHS `-2 Ric` on the open set of invertible 2-jets of bilinear forms.
4. `contDiffOn_glued_chartMetric_bootstrap`: inductive spatial-jet bootstrap using
   `TauCeti.Analysis.Calculus.IteratedFDeriv.SpatialJets` proving joint `C^∞` smoothness across
   `Ioo a c ×ˢ U` from continuous spatial jets and the coordinate Ricci-flow PDE off `{t = b}`.
-/

open Filter Metric Module Set
open scoped ContDiff Topology

public noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Hyperplane MVT Gluing and Slice-Derivative Continuity -/

section HyperplaneGluing

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Postcomposition of `q`-multilinear maps by a fixed continuous linear map `L : F →L[ℝ] G` as a
continuous linear map. -/
def postCompMultilinearL (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (q : ℕ) (L : F →L[ℝ] G) :
    (D [×q]→L[ℝ] F) →L[ℝ] (D [×q]→L[ℝ] G) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ L.compContinuousMultilinearMap f
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    ‖L‖ (fun f ↦ L.norm_compContinuousMultilinearMap_le f)

@[simp]
theorem postCompMultilinearL_apply (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (q : ℕ) (L : F →L[ℝ] G) (f : D [×q]→L[ℝ] F) :
    postCompMultilinearL D q L f = L.compContinuousMultilinearMap f :=
  LinearMap.mkContinuous_apply _ _ _ _

/-- Precomposition of continuous linear maps by a fixed continuous linear map `g : F →L[ℝ] G` as a
continuous linear map. -/
def preCompCLM {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : F →L[ℝ] G) : (G →L[ℝ] H) →L[ℝ] (F →L[ℝ] H) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.comp g
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    ‖g‖ (fun f ↦ by simpa [mul_comm] using f.opNorm_comp_le g)

@[simp]
theorem preCompCLM_apply {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : F →L[ℝ] G) (f : G →L[ℝ] H) : preCompCLM g f = f.comp g :=
  LinearMap.mkContinuous_apply _ _ _ _

/-- **Hyperplane MVT gluing for Fréchet derivatives**: if `f, f'` are continuous on an open
product `J ×ˢ U` (`J ⊆ ℝ`, `U ⊆ E`) and `HasFDerivAt f (f' p) p` holds whenever `p.1 ≠ b`, then
`HasFDerivAt f (f' p) p` holds at every `p ∈ J ×ˢ U` (including on `{t = b}`). -/
theorem hasFDerivAt_of_continuousOn_off_hyperplane
    {J : Set ℝ} {U : Set E} (hJ : IsOpen J) (hU : IsOpen U) {b : ℝ}
    {f : ℝ × E → W} {f' : ℝ × E → (ℝ × E →L[ℝ] W)}
    (hf_cont : ContinuousOn f (J ×ˢ U)) (hf'_cont : ContinuousOn f' (J ×ˢ U))
    (hdiff : ∀ p ∈ J ×ˢ U, p.1 ≠ b → HasFDerivAt f (f' p) p)
    {p : ℝ × E} (hp : p ∈ J ×ˢ U) :
    HasFDerivAt f (f' p) p := by
  by_cases hpb : p.1 = b
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hV_open : IsOpen (J ×ˢ U) := hJ.prod hU
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hV_open p hp
    have hf'_at : ContinuousAt f' p := hf'_cont.continuousAt (hV_open.mem_nhds hp)
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hf'_at c hc
    let r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × E) hr] with h hh
    have hh_lt : ‖h‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hball_sub (q : ℝ × E) (hq : dist q p < r) :
        q ∈ J ×ˢ U ∧ ‖f' q - f' p‖ ≤ c := by
      refine ⟨hball₁ (lt_of_lt_of_le hq (min_le_left _ _)), ?_⟩
      exact le_of_lt (by simpa [dist_eq_norm] using hball₂ (lt_of_lt_of_le hq (min_le_right _ _)))
    have hseg_est (p₀ : ℝ × E)
        (hseg : ∀ s ∈ Icc (0 : ℝ) 1, dist (p₀ + s • h) p < r)
        (hne : ∀ s ∈ Ioo (0 : ℝ) 1, (p₀ + s • h).1 ≠ b) :
        ‖f (p₀ + h) - f p₀ - f' p h‖ ≤ c * ‖h‖ := by
      let φ (s : ℝ) : W := f (p₀ + s • h) - f' p (s • h)
      have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) := by
        have hpath : Continuous (fun s : ℝ ↦ p₀ + s • h) :=
          continuous_const.add (continuous_id.smul continuous_const)
        refine (hf_cont.comp hpath.continuousOn fun s hs ↦ (hball_sub _ (hseg s hs)).1).sub ?_
        exact ((f' p).continuous.comp (continuous_id.smul continuous_const)).continuousOn
      have hφ_deriv (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
          HasDerivAt φ ((f' (p₀ + s • h) - f' p) h) s := by
        have hmem := (hball_sub _ (hseg s ⟨hs.1.le, hs.2.le⟩)).1
        have hsmul_fd : HasFDerivAt (fun r : ℝ ↦ r • h)
            ((ContinuousLinearMap.id ℝ ℝ).smulRight h) s :=
          ((ContinuousLinearMap.id ℝ ℝ).smulRight h).hasFDerivAt
        have hpath_fd : HasFDerivAt (fun r : ℝ ↦ p₀ + r • h)
            ((ContinuousLinearMap.id ℝ ℝ).smulRight h) s :=
          hsmul_fd.const_add p₀
        have hf_d : HasDerivAt (fun r : ℝ ↦ f (p₀ + r • h)) (f' (p₀ + s • h) h) s := by
          simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using
            ((hdiff _ hmem (hne s hs)).comp s hpath_fd).hasDerivAt
        have hlin_d : HasDerivAt (fun r : ℝ ↦ f' p (r • h)) (f' p h) s := by
          simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using
            ((f' p).hasFDerivAt.comp s hsmul_fd).hasDerivAt
        have hsub : HasDerivAt (fun r : ℝ ↦ f (p₀ + r • h) - f' p (r • h))
            (f' (p₀ + s • h) h - f' p h) s := hf_d.sub hlin_d
        exact hsub.congr_deriv (by simp)
      have hφ_bd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
          ‖(f' (p₀ + s • h) - f' p) h‖ ≤ c * ‖h‖ :=
        le_trans ((f' (p₀ + s • h) - f' p).le_opNorm h)
          (mul_le_mul_of_nonneg_right (hball_sub _ (hseg s ⟨hs.1.le, hs.2.le⟩)).2 (norm_nonneg h))
      -- Apply MVT on `[δ, 1 - δ] ⊂ (0, 1)` and pass `δ → 0⁺` via continuity of `φ` on `[0, 1]`.
      have hev_δ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ‖φ (1 - δ) - φ δ‖ ≤ c * ‖h‖ := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with δ hδ
        have hsub_oo : Icc δ (1 - δ) ⊆ Ioo (0 : ℝ) 1 :=
          fun s hs ↦ ⟨lt_of_lt_of_le hδ.1 hs.1, lt_of_le_of_lt hs.2 (by linarith [hδ.1])⟩
        have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ)
          (f' := fun s ↦ (f' (p₀ + s • h) - f' p) h) (a := δ) (b := 1 - δ) (C := c * ‖h‖)
          (fun s hs ↦ (hφ_deriv s (hsub_oo hs)).hasDerivWithinAt)
          (fun s hs ↦ hφ_bd s (hsub_oo ⟨hs.1, hs.2.le⟩))
          (1 - δ) (right_mem_Icc.mpr (by linarith [hδ.2]))
        have hlen : (1 - δ) - δ ≤ 1 := by linarith [hδ.1]
        exact le_trans hmvt (mul_le_of_le_one_right (by positivity) hlen)
      have hlim_δ : Tendsto (fun δ : ℝ ↦ ‖φ (1 - δ) - φ δ‖) (𝓝[>] 0) (𝓝 ‖φ 1 - φ 0‖) := by
        have h1 : Tendsto (fun δ : ℝ ↦ 1 - δ) (𝓝[>] 0) (𝓝[Icc (0 : ℝ) 1] 1) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hsub : Tendsto (fun δ : ℝ ↦ (1 : ℝ) - δ) (𝓝 0) (𝓝 ((1 : ℝ) - 0)) :=
              tendsto_const_nhds.sub tendsto_id
            simpa only [sub_zero] using hsub.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
            exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
        have h0 : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝[Icc (0 : ℝ) 1] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
          exact ⟨hδ.1.le, hδ.2.le⟩
        exact (((hφ_cont 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp h1).sub
          ((hφ_cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp h0)).norm
      have hbound : ‖φ 1 - φ 0‖ ≤ c * ‖h‖ := le_of_tendsto hlim_δ hev_δ
      have hφ_eq : φ 1 - φ 0 = f (p₀ + h) - f p₀ - f' p h := by
        simp only [φ, one_smul, zero_smul, map_zero, sub_zero, add_zero]
        exact sub_right_comm _ _ _
      rwa [hφ_eq] at hbound
    by_cases hht : h.1 = 0
    · let ε_max : ℝ := r - ‖h‖
      have hε_pos : 0 < ε_max := sub_pos.mpr hh_lt
      have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
          ‖f ((p.1 + δ, p.2) + h) - f (p.1 + δ, p.2) - f' p h‖ ≤ c * ‖h‖ := by
        filter_upwards [Ioo_mem_nhdsGT hε_pos] with δ hδ
        refine hseg_est (p.1 + δ, p.2) (fun s hs ↦ ?_) (fun s _ ↦ ?_)
        · have hsub : (p.1 + δ, p.2) + s • h - p = (δ, 0) + s • h := by
            ext <;> simp [hht]
          rw [dist_eq_norm, hsub]
          have h1 : ‖(δ, (0 : E))‖ = δ := by
            rw [Prod.norm_def, norm_zero, Real.norm_of_nonneg hδ.1.le, max_eq_left hδ.1.le]
          have h2 : ‖s • h‖ ≤ ‖h‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs.1]
            exact mul_le_of_le_one_left (norm_nonneg h) hs.2
          calc ‖(δ, (0 : E)) + s • h‖ ≤ ‖(δ, (0 : E))‖ + ‖s • h‖ := norm_add_le _ _
            _ ≤ δ + ‖h‖ := add_le_add h1.le h2
            _ < r := by dsimp only [ε_max] at hδ; linarith [hδ.2]
        · simp only [Prod.fst_add, Prod.smul_fst, hht, smul_zero, add_zero, hpb]
          linarith [hδ.1]
      have hlim : Tendsto (fun δ : ℝ ↦ ‖f ((p.1 + δ, p.2) + h) - f (p.1 + δ, p.2) - f' p h‖)
          (𝓝[>] 0) (𝓝 ‖f (p + h) - f p - f' p h‖) := by
        have hp_at : ContinuousAt f p := hf_cont.continuousAt (hV_open.mem_nhds hp)
        have hph_mem : p + h ∈ J ×ˢ U :=
          (hball_sub (p + h) (by simpa [dist_eq_norm] using hh_lt)).1
        have hph_at : ContinuousAt f (p + h) := hf_cont.continuousAt (hV_open.mem_nhds hph_mem)
        have h1 : Tendsto (fun δ : ℝ ↦ (p.1 + δ, p.2)) (𝓝[>] 0) (𝓝 p) := by
          have : Tendsto (fun δ : ℝ ↦ (p.1 + δ, p.2)) (𝓝 0) (𝓝 (p.1 + 0, p.2)) :=
            (continuousAt_const.add continuousAt_id).prodMk continuousAt_const
          simpa only [add_zero] using this.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun δ : ℝ ↦ (p.1 + δ, p.2) + h) (𝓝[>] 0) (𝓝 (p + h)) :=
          h1.add tendsto_const_nhds
        exact (((hph_at.tendsto.comp h2).sub (hp_at.tendsto.comp h1)).sub tendsto_const_nhds).norm
      exact le_of_tendsto hlim hev
    · refine hseg_est p (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg h) hs.2) hh_lt
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hpb]
        intro heq
        have : s * h.1 = 0 := by linarith
        exact (mul_ne_zero hs.1.ne' hht) this
  · exact hdiff p hp hpb

/-- 1D specialization of `hasFDerivAt_of_continuousOn_off_hyperplane`: if `f, f'` are continuous
on open `J ⊆ ℝ` and `HasDerivAt f (f' t) t` holds on `J \ {b}`, then `HasDerivAt f (f' b) b`. -/
theorem hasDerivAt_of_continuousOn_off_point
    {J : Set ℝ} (hJ : IsOpen J) {b : ℝ} (hb : b ∈ J)
    {f f' : ℝ → W} (hf : ContinuousOn f J) (hf' : ContinuousOn f' J)
    (hdiff : ∀ t ∈ J, t ≠ b → HasDerivAt f (f' t) t) :
    HasDerivAt f (f' b) b := by
  let F (p : ℝ × ℝ) : W := f p.1
  let L : W →L[ℝ] (ℝ × ℝ →L[ℝ] W) :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) W (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let F' (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] W := L (f' p.1)
  have hF_cont : ContinuousOn F (J ×ˢ (Set.univ : Set ℝ)) :=
    hf.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
  have hF'_cont : ContinuousOn F' (J ×ˢ (Set.univ : Set ℝ)) :=
    L.continuous.comp_continuousOn (hf'.comp continuous_fst.continuousOn fun p hp ↦ hp.1)
  have hF_diff : ∀ p ∈ J ×ˢ (Set.univ : Set ℝ), p.1 ≠ b → HasFDerivAt F (F' p) p := by
    rintro ⟨t, r⟩ ⟨ht, _⟩ hne
    have h1 := (hdiff t ht hne).hasFDerivAt.comp (t, r) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨dt, dr⟩; simp [F', L]
  have hFd := hasFDerivAt_of_continuousOn_off_hyperplane (E := ℝ) hJ isOpen_univ hF_cont hF'_cont
    hF_diff (p := (b, 0)) ⟨hb, mem_univ 0⟩
  have hpath_fd : HasFDerivAt (fun s : ℝ ↦ (s, (0 : ℝ)))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) b :=
    (hasFDerivAt_id b).prodMk (hasFDerivAt_const (0 : ℝ) b)
  have hcomp := (hFd.comp b hpath_fd).hasDerivAt
  refine hcomp.congr_deriv ?_
  simp [F', L]

/-- For a jointly smooth map `F` on `Ico b c ×ˢ U` (`b < c`, `U ⊆ E` open), the `q`-th spatial
iterated derivative `iteratedFDeriv ℝ q (fun w ↦ F (t, w)) z` equals the `inr`-restriction of
`iteratedFDerivWithin ℝ q F (Ico b c ×ˢ U) (t, z)`. -/
theorem iteratedFDeriv_slice_eq_iteratedFDerivWithin_comp_inr
    {b c : ℝ} {U : Set E} (hU : IsOpen U)
    {F : ℝ × E → W} (hF : ContDiffOn ℝ ∞ F (Ico b c ×ˢ U)) :
    ∀ (q : ℕ), ∀ t ∈ Ico b c, ∀ z ∈ U,
      iteratedFDeriv ℝ q (fun w ↦ F (t, w)) z =
        (iteratedFDerivWithin ℝ q F (Ico b c ×ˢ U) (t, z)).compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ E) := by
  have huniq : UniqueDiffOn ℝ (Ico b c ×ˢ U) := (uniqueDiffOn_Ico b c).prod hU.uniqueDiffOn
  intro q
  induction q with
  | zero =>
      intro t _ z _
      ext v; simp [iteratedFDerivWithin_zero_apply]
  | succ q ih =>
      intro t ht z hz
      have hslice_eq : (fun w ↦ iteratedFDeriv ℝ q (fun y ↦ F (t, y)) w) =ᶠ[𝓝 z]
          (fun w ↦ (iteratedFDerivWithin ℝ q F (Ico b c ×ˢ U) (t, w)).compContinuousLinearMap
            (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ E)) := by
        filter_upwards [hU.mem_nhds hz] with w hw
        exact ih t ht w hw
      let hL_inr : ((ℝ × E) [×q]→L[ℝ] W) →L[ℝ] (E [×q]→L[ℝ] W) :=
        ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin q ↦
          ContinuousLinearMap.inr ℝ ℝ E)
      have hFt : HasFTaylorSeriesUpToOn ∞ F (ftaylorSeriesWithin ℝ F (Ico b c ×ˢ U))
          (Ico b c ×ˢ U) :=
        hF.ftaylorSeriesWithin huniq
      have hder_within : HasFDerivWithinAt (iteratedFDerivWithin ℝ q F (Ico b c ×ˢ U))
          (iteratedFDerivWithin ℝ (q + 1) F (Ico b c ×ˢ U) (t, z)).curryLeft
          (Ico b c ×ˢ U) (t, z) := by
        have h := hFt.fderivWithin q (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top q)) (t, z)
          ⟨ht, hz⟩
        simpa only [ftaylorSeriesWithin] using h
      have hι : HasFDerivWithinAt (fun w : E ↦ (t, w)) (ContinuousLinearMap.inr ℝ ℝ E) U z :=
        ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)).hasFDerivWithinAt
      have hcomp := (hL_inr.hasFDerivAt.comp_hasFDerivWithinAt z
        (hder_within.comp z hι (fun w hw ↦ ⟨ht, hw⟩))).hasFDerivAt (hU.mem_nhds hz)
      have hslice_eq' : (fun w ↦ iteratedFDeriv ℝ q (fun y ↦ F (t, y)) w) =ᶠ[𝓝 z]
          (hL_inr ∘ iteratedFDerivWithin ℝ q F (Ico b c ×ˢ U) ∘ Prod.mk t) := by
        filter_upwards [hslice_eq] with w hw
        exact hw
      have hfd := (hcomp.congr_of_eventuallyEq hslice_eq').fderiv
      ext m
      rw [iteratedFDeriv_succ_apply_left, hfd]
      change (iteratedFDerivWithin ℝ (q + 1) F (Ico b c ×ˢ U) (t, z)).curryLeft (0, m 0)
        (fun i ↦ (0, Fin.tail m i)) = _
      rw [ContinuousMultilinearMap.curryLeft_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
      congr 1; exact funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

/-- Consequently, for `ContDiffOn ℝ ∞ F (Ico b c ×ˢ U)` (`U` open), every spatial iterated
derivative `(t, z) ↦ iteratedFDeriv ℝ q (fun w ↦ F (t, w)) z` is continuous on `Ico b c ×ˢ U`. -/
theorem continuousOn_iteratedFDeriv_slice_Ico
    {b c : ℝ} {U : Set E} (hU : IsOpen U)
    {F : ℝ × E → W} (hF : ContDiffOn ℝ ∞ F (Ico b c ×ˢ U)) (q : ℕ) :
    ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (fun w ↦ F (p.1, w)) p.2) (Ico b c ×ˢ U) := by
  have huniq : UniqueDiffOn ℝ (Ico b c ×ˢ U) := (uniqueDiffOn_Ico b c).prod hU.uniqueDiffOn
  let L : ((ℝ × E) [×q]→L[ℝ] W) →L[ℝ] (E [×q]→L[ℝ] W) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin q ↦
      ContinuousLinearMap.inr ℝ ℝ E)
  have hc : ContinuousOn (fun p : ℝ × E ↦ L (iteratedFDerivWithin ℝ q F (Ico b c ×ˢ U) p))
      (Ico b c ×ˢ U) :=
    L.continuous.comp_continuousOn (hF.continuousOn_iteratedFDerivWithin (by simp) huniq)
  exact hc.congr fun p hp ↦ iteratedFDeriv_slice_eq_iteratedFDerivWithin_comp_inr hU hF q
    p.1 hp.1 p.2 hp.2

omit [NormedSpace ℝ E] [NormedSpace ℝ W] in
/-- Gluing continuity across `t = b`: if `F₁` is continuous on `Ioo a b ×ˢ U`, `F₂` is continuous
on `Ico b c ×ˢ U`, and `F₁(t, ·) → F₂(b, ·)` uniformly on compact balls inside `U` as `t → b⁻`,
then the piecewise function `if t < b then F₁ else F₂` is continuous on `Ioo a c ×ˢ U`. -/
theorem continuousOn_glue_of_tendstoUniformlyOn
    {a b c : ℝ} (hab : a < b) (hbc : b < c) {U : Set E} (hU : IsOpen U)
    {F₁ F₂ : ℝ × E → W}
    (hF₁ : ContinuousOn F₁ (Ioo a b ×ˢ U))
    (hF₂ : ContinuousOn F₂ (Ico b c ×ˢ U))
    (hlim : ∀ z ∈ U, ∃ r > 0, Metric.closedBall z r ⊆ U ∧
      TendstoUniformlyOn (fun t w ↦ F₁ (t, w)) (fun w ↦ F₂ (b, w)) (𝓝[<] b)
        (Metric.closedBall z r)) :
    ContinuousOn (fun p : ℝ × E ↦ if p.1 < b then F₁ p else F₂ p) (Ioo a c ×ˢ U) := by
  intro ⟨t₀, z₀⟩ ⟨ht₀, hz₀⟩
  rcases lt_trichotomy t₀ b with hlt | heq | hgt
  · have hmem : Ioo a b ×ˢ U ∈ 𝓝 (t₀, z₀) := (isOpen_Ioo.prod hU).mem_nhds ⟨⟨ht₀.1, hlt⟩, hz₀⟩
    have hev : (fun p : ℝ × E ↦ if p.1 < b then F₁ p else F₂ p) =ᶠ[𝓝 (t₀, z₀)] F₁ := by
      filter_upwards [hmem] with p hp; simp [hp.1.2]
    exact ((hF₁.continuousAt hmem).congr hev.symm).continuousWithinAt
  · subst heq
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨r₁, hr₁, _, hunif⟩ := hlim z₀ hz₀
    have hF₂_at := Metric.continuousWithinAt_iff.mp (hF₂ (t₀, z₀) ⟨left_mem_Ico.mpr hbc, hz₀⟩)
      (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hF₂_bd⟩ := hF₂_at
    have hlim_ev := (Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε)
    obtain ⟨δ₁, hδ₁, hF₁_bd⟩ := Metric.mem_nhdsWithin_iff.mp hlim_ev
    let δ : ℝ := min (min δ₁ δ₂) (min r₁ (min (t₀ - a) (c - t₀)))
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hr₁ (lt_min (sub_pos.mpr hab)
      (sub_pos.mpr hbc)))
    refine ⟨δ, hδ, fun ⟨t, z⟩ ⟨ht, hz⟩ hdist ↦ ?_⟩
    have hdt : dist t t₀ < δ := lt_of_le_of_lt (le_max_left (dist t t₀) (dist z z₀)) hdist
    have hdz : dist z z₀ < δ := lt_of_le_of_lt (le_max_right (dist t t₀) (dist z z₀)) hdist
    have hval_b : (if t₀ < t₀ then F₁ (t₀, z₀) else F₂ (t₀, z₀)) = F₂ (t₀, z₀) := by simp
    rw [hval_b]
    by_cases hlt : t < t₀
    · simp only [hlt, ↓reduceIte]
      have hzK : z ∈ Metric.closedBall z₀ r₁ :=
        le_of_lt (lt_of_lt_of_le hdz (le_trans (min_le_right _ _) (min_le_left _ _)))
      have ht_ball : t ∈ Metric.ball t₀ δ₁ ∩ Iio t₀ :=
        ⟨lt_of_lt_of_le hdt (le_trans (min_le_left _ _) (min_le_left _ _)), hlt⟩
      have h1 : dist (F₂ (t₀, z)) (F₁ (t, z)) < ε / 2 := hF₁_bd ht_ball z hzK
      have h2 : dist (F₂ (t₀, z)) (F₂ (t₀, z₀)) < ε / 2 :=
        hF₂_bd ⟨left_mem_Ico.mpr hbc, hz⟩ (by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact lt_of_lt_of_le hdz (le_trans (min_le_left _ _) (min_le_right _ _)))
      calc dist (F₁ (t, z)) (F₂ (t₀, z₀))
          ≤ dist (F₁ (t, z)) (F₂ (t₀, z)) + dist (F₂ (t₀, z)) (F₂ (t₀, z₀)) := dist_triangle _ _ _
        _ = dist (F₂ (t₀, z)) (F₁ (t, z)) + dist (F₂ (t₀, z)) (F₂ (t₀, z₀)) := by rw [dist_comm]
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    · simp only [hlt, ↓reduceIte]
      have ht_ge : t₀ ≤ t := not_lt.mp hlt
      exact lt_trans (hF₂_bd ⟨⟨ht_ge, ht.2⟩, hz⟩
        (lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))))
        (half_lt_self hε)
  · have hmem : Ioo b c ×ˢ U ∈ 𝓝 (t₀, z₀) := (isOpen_Ioo.prod hU).mem_nhds ⟨⟨hgt, ht₀.2⟩, hz₀⟩
    have hev : (fun p : ℝ × E ↦ if p.1 < b then F₁ p else F₂ p) =ᶠ[𝓝 (t₀, z₀)] F₂ := by
      filter_upwards [hmem] with p hp; simp [not_lt.mpr hp.1.1.le]
    have hF₂_open : ContinuousOn F₂ (Ioo b c ×ˢ U) :=
      hF₂.mono (prod_mono Ioo_subset_Ico_self subset_rfl)
    exact ((hF₂_open.continuousAt hmem).congr hev.symm).continuousWithinAt

end HyperplaneGluing

/-! ### 2. Coordinate Ricci Jet Operator and Spatial-Jet Gluing Bootstrap -/

section CoordRicciBootstrap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Gram matrix of a continuous bilinear form `B : E →L[ℝ] E →L[ℝ] ℝ` in a finite basis `b`. -/
def coordGram {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ B (b i) (b j)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem coordGram_apply {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (i j : Fin n) : coordGram b B i j = B (b i) (b j) :=
  Matrix.of_apply _ i j

/-- Universal coordinate Ricci-flow RHS `-2 Ric` as a map on 2-jets of bilinear forms in a basis
`b : Module.Basis (Fin n) ℝ E`. Every input and output lives in the same universe as `E`, enabling
direct application of `TauCeti.contDiffOn_spatial_jets_comp`. -/
def coordRicciJet {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
      (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ j : Fin n, ∑ k : Fin n,
    (-2 * ∑ i : Fin n, riemannOfJet (coordGram b J.1)
      (fun q u v ↦ J.2.1 (b q) (b u) (b v))
      (fun r q u v ↦ J.2.2 (b r) (b q) (b u) (b v)) i j k i) •
    ((b.coord j).toContinuousLinearMap.smulRight (b.coord k).toContinuousLinearMap)

@[simp]
theorem coordRicciJet_apply_basis {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
      (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))) (j₀ k₀ : Fin n) :
    coordRicciJet b J (b j₀) (b k₀) =
      -2 * ∑ i : Fin n, riemannOfJet (coordGram b J.1)
        (fun q u v ↦ J.2.1 (b q) (b u) (b v))
        (fun r q u v ↦ J.2.2 (b r) (b q) (b u) (b v)) i j₀ k₀ i := by
  simp only [coordRicciJet, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j₀, Finset.sum_eq_single k₀]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ k₀) h
  · intro j _ hj
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ j₀) h

/-- The open set of nondegenerate 2-jets of bilinear forms in a basis `b`. -/
def nondegJetSet {n : ℕ} (b : Module.Basis (Fin n) ℝ E) :
    Set ((E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
      (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))) :=
  {J | (coordGram b J.1).det ≠ 0}

omit [FiniteDimensional ℝ E] in
@[simp]
theorem mem_nondegJetSet {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
      (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))) :
    J ∈ nondegJetSet b ↔ (coordGram b J.1).det ≠ 0 := Iff.rfl

omit [FiniteDimensional ℝ E] in
theorem isOpen_nondegJetSet {n : ℕ} (b : Module.Basis (Fin n) ℝ E) :
    IsOpen (nondegJetSet b) := by
  have hdet : Continuous (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
      (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ (coordGram b J.1).det) := by
    refine (ContDiff.matrix_det (𝕜 := ℝ) (n := ∞)
      (M := fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ coordGram b J.1) fun i j ↦ ?_).continuous
    have heq : (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ coordGram b J.1 i j) =
        fun J ↦ (ContinuousLinearMap.apply ℝ ℝ (b j))
          ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i)) J.1) :=
      funext fun J ↦ coordGram_apply b J.1 i j
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (b j)).contDiff.comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i)).contDiff.comp contDiff_fst)
  exact isOpen_ne.preimage hdet

/-- Smoothness (`C^∞`) of the coordinate Ricci-flow operator `coordRicciJet b` on the open set
of invertible 2-jets `nondegJetSet b`. -/
theorem contDiffOn_coordRicciJet {n : ℕ} (b : Module.Basis (Fin n) ℝ E) :
    ContDiffOn ℝ ∞ (coordRicciJet b) (nondegJetSet b) := by
  have hg_cd (i j : Fin n) :
      ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ coordGram b J.1 i j) := by
    have heq : (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ coordGram b J.1 i j) =
        fun J ↦ (ContinuousLinearMap.apply ℝ ℝ (b j))
          ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i)) J.1) :=
      funext fun J ↦ coordGram_apply b J.1 i j
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (b j)).contDiff.comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i)).contDiff.comp contDiff_fst)
  have hdg_cd (q u v : Fin n) :
      ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ J.2.1 (b q) (b u) (b v)) :=
    (ContinuousLinearMap.apply ℝ ℝ (b v)).contDiff.comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b u)).contDiff.comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E →L[ℝ] ℝ) (b q)).contDiff.comp
          (contDiff_fst.comp contDiff_snd)))
  have hddg_cd (r q u v : Fin n) :
      ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ J.2.2 (b r) (b q) (b u) (b v)) := by
    have h0 : ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ J.2.2) := contDiff_snd.comp contDiff_snd
    have h1 : ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ J.2.2 (b r)) := h0.clm_apply contDiff_const
    have h2 : ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ J.2.2 (b r) (b q)) := h1.clm_apply contDiff_const
    have h3 : ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ J.2.2 (b r) (b q) (b u)) :=
      h2.clm_apply contDiff_const
    exact h3.clm_apply contDiff_const
  have hdet_cd : ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
      (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ (coordGram b J.1).det) :=
    ContDiff.matrix_det (𝕜 := ℝ) (n := ∞) hg_cd
  have hinv_cd (k l : Fin n) :
      ContDiffOn ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ (coordGram b J.1)⁻¹ k l) (nondegJetSet b) := by
    have hadj : ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ (coordGram b J.1).adjugate k l) := by
      have hupd : ∀ i j : Fin n,
          ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
            (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦
            ((coordGram b J.1).updateRow l (Pi.single k 1)) i j) := by
        intro i j
        by_cases hil : i = l
        · subst hil; simp only [Matrix.updateRow_self]; exact contDiff_const
        · simp only [Matrix.updateRow_ne hil]; exact hg_cd i j
      have heq : (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
          (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ (coordGram b J.1).adjugate k l) =
          fun J ↦ ((coordGram b J.1).updateRow l (Pi.single k 1)).det :=
        funext fun J ↦ Matrix.adjugate_apply _ k l
      rw [heq]
      exact ContDiff.matrix_det (𝕜 := ℝ) (n := ∞) hupd
    have hmul := (hdet_cd.contDiffOn.inv (fun J (hJ : J ∈ nondegJetSet b) ↦ hJ)).mul
      hadj.contDiffOn
    refine hmul.congr fun J _ ↦ ?_
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, Pi.inv_apply]
  have hchr_cd (i j k : Fin n) :
      ContDiffOn ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ christoffelOfJet (coordGram b J.1)
        (fun q u v ↦ J.2.1 (b q) (b u) (b v)) i j k) (nondegJetSet b) := by
    simp only [christoffelOfJet_def]
    refine contDiffOn_const.mul (ContDiffOn.sum fun l _ ↦ (hinv_cd k l).mul ?_)
    exact (((hdg_cd i j l).add (hdg_cd j i l)).sub (hdg_cd l i j)).contDiffOn
  have hdchr_cd (m i j k : Fin n) :
      ContDiffOn ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ christoffelDerivOfJet (coordGram b J.1)
        (fun q u v ↦ J.2.1 (b q) (b u) (b v))
        (fun r q u v ↦ J.2.2 (b r) (b q) (b u) (b v)) m i j k) (nondegJetSet b) := by
    simp only [christoffelDerivOfJet_def]
    refine ContDiffOn.sum fun l _ ↦ (hinv_cd k l).mul ?_
    refine (contDiffOn_const.mul (((hddg_cd m i j l).add (hddg_cd m j i l)).sub
      (hddg_cd m l i j)).contDiffOn).sub ?_
    exact ContDiffOn.sum fun q _ ↦ (hdg_cd m q l).contDiffOn.mul (hchr_cd i j q)
  have hriem_cd (i j k l : Fin n) :
      ContDiffOn ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ riemannOfJet (coordGram b J.1)
        (fun q u v ↦ J.2.1 (b q) (b u) (b v))
        (fun r q u v ↦ J.2.2 (b r) (b q) (b u) (b v)) i j k l) (nondegJetSet b) := by
    simp only [riemannOfJet_def]
    exact ((hdchr_cd i j k l).sub (hdchr_cd j i k l)).add
      (ContDiffOn.sum fun m _ ↦ ((hchr_cd j k m).mul (hchr_cd i m l)).sub
        ((hchr_cd i k m).mul (hchr_cd j m l)))
  refine ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun k _ ↦ ?_
  exact (contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ hriem_cd i j k i)).smul contDiffOn_const

private theorem bilin_basis_decomp {n : ℕ} (b_E : Module.Basis (Fin n) ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    B = ∑ i : Fin n, ∑ j : Fin n, B (b_E i) (b_E j) •
      ((b_E.coord i).toContinuousLinearMap.smulRight (b_E.coord j).toContinuousLinearMap) := by
  let e_ij (i j : Fin n) : E →L[ℝ] E →L[ℝ] ℝ :=
    (b_E.coord i).toContinuousLinearMap.smulRight (b_E.coord j).toContinuousLinearMap
  apply ContinuousLinearMap.ext; intro u
  apply ContinuousLinearMap.ext; intro v
  have hev (i₀ j₀ : Fin n) :
      (∑ i : Fin n, ∑ j : Fin n, B (b_E i) (b_E j) • e_ij i j) (b_E i₀) (b_E j₀) =
      B (b_E i₀) (b_E j₀) := by
    simp only [e_ij, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ j₀) h
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  let S : E →L[ℝ] E →L[ℝ] ℝ := ∑ i : Fin n, ∑ j : Fin n, B (b_E i) (b_E j) • e_ij i j
  change B u v = S u v
  rw [← b_E.sum_repr u, ← b_E.sum_repr v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  rw [hev i₀ j₀]

private theorem iteratedFDeriv_bilin_sum_basis {n : ℕ} (b_E : Module.Basis (Fin n) ℝ E)
    {U : Set E} (hU : IsOpen U) {f : E → E →L[ℝ] E →L[ℝ] ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (q : ℕ) {z : E} (hz : z ∈ U) :
    iteratedFDeriv ℝ q f z = ∑ i : Fin n, ∑ j : Fin n,
      postCompMultilinearL E q ((ContinuousLinearMap.id ℝ ℝ).smulRight
        ((b_E.coord i).toContinuousLinearMap.smulRight (b_E.coord j).toContinuousLinearMap))
        (iteratedFDeriv ℝ q (fun w ↦ f w (b_E i) (b_E j)) z) := by
  let e_ij (i j : Fin n) : E →L[ℝ] E →L[ℝ] ℝ :=
    (b_E.coord i).toContinuousLinearMap.smulRight (b_E.coord j).toContinuousLinearMap
  have hf_fun : f = fun w ↦ ∑ i : Fin n, ∑ j : Fin n,
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (e_ij i j)) (f w (b_E i) (b_E j)) :=
    funext fun w ↦ by simpa only [ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply] using bilin_basis_decomp b_E (f w)
  have hcomp_cd (i j : Fin n) : ContDiffAt ℝ q (fun w ↦ f w (b_E i) (b_E j)) z := by
    let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ (b_E j)).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b_E i))
    exact ((ev.contDiff.comp_contDiffOn hf).contDiffAt (hU.mem_nhds hz)).of_le (by simp)
  have hterm_cd (i j : Fin n) :
      ContDiffAt ℝ q (fun w ↦ ((ContinuousLinearMap.id ℝ ℝ).smulRight (e_ij i j))
        (f w (b_E i) (b_E j))) z :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (e_ij i j)).contDiff.contDiffAt.comp z (hcomp_cd i j)
  conv_lhs => rw [hf_fun]
  rw [← iteratedFDerivWithin_univ,
    iteratedFDerivWithin_fun_sum_apply uniqueDiffOn_univ (mem_univ z)
      (fun i _ ↦ (ContDiffAt.sum fun j _ ↦ hterm_cd i j).contDiffWithinAt)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDerivWithin_fun_sum_apply uniqueDiffOn_univ (mem_univ z)
    (fun j _ ↦ (hterm_cd i j).contDiffWithinAt)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedFDerivWithin_univ, postCompMultilinearL_apply]
  exact ContinuousLinearMap.iteratedFDeriv_comp_left _ (hcomp_cd i j) le_rfl

private theorem hasDerivAt_iteratedFDeriv_bilin_off {n : ℕ} (b_E : Module.Basis (Fin n) ℝ E)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) {U : Set E} (hU : IsOpen U)
    {G : ℝ → E → (E →L[ℝ] E →L[ℝ] ℝ)}
    (hG_left : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (Ioo a b ×ˢ U))
    (hG_right : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (Ioo b c ×ˢ U))
    (hG_slice : ∀ t ∈ Ioo a c, ContDiffOn ℝ ∞ (G t) U)
    (hdet : ∀ t ∈ Ioo a c, ∀ z ∈ U, (coordGram b_E (G t z)).det ≠ 0)
    (hG_pde : ∀ t ∈ Ioo a c, t ≠ b → ∀ z ∈ U,
      HasDerivAt (fun s ↦ G s z)
        (coordRicciJet b_E (G t z, fderiv ℝ (G t) z, fderiv ℝ (fderiv ℝ (G t)) z)) t)
    (q : ℕ) {t : ℝ} (ht : t ∈ Ioo a c) (hne : t ≠ b) {z : E} (hz : z ∈ U) :
    HasDerivAt (fun s ↦ iteratedFDeriv ℝ q (G s) z)
      (iteratedFDeriv ℝ q
        (fun w ↦ coordRicciJet b_E (G t w, fderiv ℝ (G t) w, fderiv ℝ (fderiv ℝ (G t)) w)) z)
      t := by
  let R (s : ℝ) (w : E) : E →L[ℝ] E →L[ℝ] ℝ :=
    coordRicciJet b_E (G s w, fderiv ℝ (G s) w, fderiv ℝ (fderiv ℝ (G s)) w)
  let S : Set ℝ := if t < b then Ioo a b else Ioo b c
  have hS_open : IsOpen S := by dsimp only [S]; split_ifs <;> exact isOpen_Ioo
  have htS : t ∈ S := by
    dsimp only [S]
    by_cases hlt : t < b
    · simp only [hlt, ↓reduceIte]; exact ⟨ht.1, hlt⟩
    · simp only [hlt, ↓reduceIte]; exact ⟨lt_of_le_of_ne (not_lt.mp hlt) hne.symm, ht.2⟩
  have hS_sub : S ⊆ Ioo a c := by
    dsimp only [S]; split_ifs
    · exact fun s hs ↦ ⟨hs.1, lt_trans hs.2 hbc⟩
    · exact fun s hs ↦ ⟨lt_trans hab hs.1, hs.2⟩
  have hS_ne : ∀ s ∈ S, s ≠ b := by
    dsimp only [S]; split_ifs
    · exact fun s hs ↦ hs.2.ne
    · exact fun s hs ↦ hs.1.ne'
  have hG_S : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (S ×ˢ U) := by
    dsimp only [S]; split_ifs
    · exact hG_left
    · exact hG_right
  have hcomp_deriv (i j : Fin n) :
      HasDerivAt (fun s ↦ iteratedFDeriv ℝ q (fun w ↦ G s w (b_E i) (b_E j)) z)
        (iteratedFDeriv ℝ q (fun w ↦ R t w (b_E i) (b_E j)) z) t := by
    let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (b_E j)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b_E i))
    exact hasDerivAt_iteratedFDeriv_prod_right hS_open hU (ev.contDiff.comp_contDiffOn hG_S)
      (H := fun p ↦ R p.1 p.2 (b_E i) (b_E j))
      (fun s hs w hw ↦ ev.hasFDerivAt.comp_hasDerivAt s (hG_pde s (hS_sub hs) (hS_ne s hs) w hw))
      q htS hz
  let L_ij (i j : Fin n) : (E [×q]→L[ℝ] ℝ) →L[ℝ] (E [×q]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) :=
    postCompMultilinearL E q ((ContinuousLinearMap.id ℝ ℝ).smulRight
      ((b_E.coord i).toContinuousLinearMap.smulRight (b_E.coord j).toContinuousLinearMap))
  have hsum_d : HasDerivAt
      (fun s ↦ ∑ i : Fin n, ∑ j : Fin n,
        L_ij i j (iteratedFDeriv ℝ q (fun w ↦ G s w (b_E i) (b_E j)) z))
      (∑ i : Fin n, ∑ j : Fin n,
        L_ij i j (iteratedFDeriv ℝ q (fun w ↦ R t w (b_E i) (b_E j)) z)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (L_ij i j).hasFDerivAt.comp_hasDerivAt t (hcomp_deriv i j)
  have hR_sl : ContDiffOn ℝ ∞ (R t) U := by
    have hd1 : ContDiffOn ℝ ∞ (fderiv ℝ (G t)) U := (hG_slice t ht).fderiv_of_isOpen hU (by simp)
    have hd2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (G t))) U := hd1.fderiv_of_isOpen hU (by simp)
    exact (contDiffOn_coordRicciJet b_E).comp ((hG_slice t ht).prodMk (hd1.prodMk hd2))
      (fun w hw ↦ hdet t ht w hw)
  rw [iteratedFDeriv_bilin_sum_basis b_E hU hR_sl q hz]
  refine hsum_d.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact iteratedFDeriv_bilin_sum_basis b_E hU (hG_slice s hs) q hz

omit [FiniteDimensional ℝ E] in
private theorem differentiableAt_spatial_jet_off {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a b c : ℝ} {U : Set E} (hU : IsOpen U) {G : ℝ → E → W}
    (hG_left : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (Ioo a b ×ˢ U))
    (hG_right : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (Ioo b c ×ˢ U))
    (q : ℕ) {t : ℝ} (ht : t ∈ Ioo a c) (hne : t ≠ b) {z : E} (hz : z ∈ U) :
    DifferentiableAt ℝ (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (G p.1) p.2) (t, z) := by
  let S : Set ℝ := if t < b then Ioo a b else Ioo b c
  have hS_open : IsOpen S := by dsimp only [S]; split_ifs <;> exact isOpen_Ioo
  have htS : t ∈ S := by
    dsimp only [S]; by_cases hlt : t < b
    · simp only [hlt, ↓reduceIte]; exact ⟨ht.1, hlt⟩
    · simp only [hlt, ↓reduceIte]; exact ⟨lt_of_le_of_ne (not_lt.mp hlt) hne.symm, ht.2⟩
  have hG_S : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (S ×ˢ U) := by
    dsimp only [S]; split_ifs <;> assumption
  let L_inr : ((ℝ × E) [×q]→L[ℝ] W) →L[ℝ] (E [×q]→L[ℝ] W) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin q ↦
      ContinuousLinearMap.inr ℝ ℝ E)
  have hcd : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦
      L_inr (iteratedFDeriv ℝ q (fun r : ℝ × E ↦ G r.1 r.2) p)) (t, z) :=
    L_inr.contDiff.contDiffAt.comp (t, z)
      ((hG_S.contDiffAt ((hS_open.prod hU).mem_nhds ⟨htS, hz⟩)).iteratedFDeriv_right
        (m := ∞) (by simp))
  have hslice_eq_open : ∀ m : ℕ, ∀ s ∈ S, ∀ w ∈ U,
      iteratedFDeriv ℝ m (G s) w =
        (iteratedFDeriv ℝ m (fun r : ℝ × E ↦ G r.1 r.2) (s, w)).compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ E) := by
    intro m
    induction m with
    | zero => intro s _ w _; ext v; simp
    | succ m ih =>
        intro s hs w hw
        let Lm : ((ℝ × E) [×m]→L[ℝ] W) →L[ℝ] (E [×m]→L[ℝ] W) :=
          ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m ↦
            ContinuousLinearMap.inr ℝ ℝ E)
        have hloc : (fun y ↦ iteratedFDeriv ℝ m (G s) y) =ᶠ[𝓝 w]
            (Lm ∘ iteratedFDeriv ℝ m (fun r : ℝ × E ↦ G r.1 r.2) ∘ Prod.mk s) := by
          filter_upwards [hU.mem_nhds hw] with y hy
          exact ih s hs y hy
        have hopen : IsOpen (S ×ˢ U) := hS_open.prod hU
        have hFt := hG_S.ftaylorSeriesWithin hopen.uniqueDiffOn
        have hdw := hFt.fderivWithin m (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)) (s, w)
          ⟨hs, hw⟩
        have hev_m : iteratedFDerivWithin ℝ m (fun r : ℝ × E ↦ G r.1 r.2) (S ×ˢ U) =ᶠ[𝓝 (s, w)]
            iteratedFDeriv ℝ m (fun r : ℝ × E ↦ G r.1 r.2) := by
          filter_upwards [hopen.mem_nhds ⟨hs, hw⟩] with p hp
          exact iteratedFDerivWithin_of_isOpen m hopen hp
        have heq_m1 : iteratedFDerivWithin ℝ (m + 1) (fun r : ℝ × E ↦ G r.1 r.2) (S ×ˢ U) (s, w) =
            iteratedFDeriv ℝ (m + 1) (fun r : ℝ × E ↦ G r.1 r.2) (s, w) :=
          iteratedFDerivWithin_of_isOpen (m + 1) hopen ⟨hs, hw⟩
        have hder_m : HasFDerivAt (iteratedFDeriv ℝ m (fun r : ℝ × E ↦ G r.1 r.2))
            (iteratedFDeriv ℝ (m + 1) (fun r : ℝ × E ↦ G r.1 r.2) (s, w)).curryLeft (s, w) := by
          have hda := (hdw.hasFDerivAt (hopen.mem_nhds ⟨hs, hw⟩)).congr_of_eventuallyEq hev_m.symm
          simpa only [ftaylorSeriesWithin, heq_m1] using hda
        have hι : HasFDerivAt (fun y : E ↦ (s, y)) (ContinuousLinearMap.inr ℝ ℝ E) w :=
          (hasFDerivAt_const s w).prodMk (hasFDerivAt_id w)
        have hfd := ((Lm.hasFDerivAt.comp w (hder_m.comp w hι)).congr_of_eventuallyEq hloc).fderiv
        ext v
        rw [iteratedFDeriv_succ_apply_left, hfd]
        change (iteratedFDeriv ℝ (m + 1) (fun r : ℝ × E ↦ G r.1 r.2) (s, w)).curryLeft (0, v 0)
          (fun i ↦ (0, Fin.tail v i)) = _
        rw [ContinuousMultilinearMap.curryLeft_apply,
          ContinuousMultilinearMap.compContinuousLinearMap_apply]
        congr 1; exact funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (G p.1) p.2) (t, z) := by
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [(hS_open.prod hU).mem_nhds ⟨htS, hz⟩] with ⟨s, w⟩ ⟨hs, hw⟩
    exact hslice_eq_open q s hs w hw
  exact h1.differentiableAt (by simp)

omit [FiniteDimensional ℝ E] in
/-- One inductive step of spatial-jet bootstrap over an abstract Banach target `W`: upgrades joint
`C^k` smoothness of all spatial jets of `G` and `R = ∂_t G` (off `{t = b}`) to joint `C^{k+1}`
smoothness of all spatial jets of `G` across `Ioo a c ×ˢ U`. -/
private theorem contDiffOn_spatial_jet_step {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a b c : ℝ} {U : Set E} (hU : IsOpen U) {G R : ℝ → E → W} {k : ℕ}
    (hG_slice : ∀ t ∈ Ioo a c, ContDiffOn ℝ ∞ (G t) U)
    (hG_jets : ∀ q : ℕ,
      ContDiffOn ℝ k (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (G p.1) p.2) (Ioo a c ×ˢ U))
    (hR_jets : ∀ q : ℕ,
      ContDiffOn ℝ k (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (R p.1) p.2) (Ioo a c ×ˢ U))
    (hdiff_off : ∀ (q : ℕ) (t : ℝ), t ∈ Ioo a c → t ≠ b → ∀ (z : E), z ∈ U →
      DifferentiableAt ℝ (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (G p.1) p.2) (t, z))
    (hderiv_t : ∀ (q : ℕ) (t : ℝ), t ∈ Ioo a c → t ≠ b → ∀ (z : E), z ∈ U →
      HasDerivAt (fun s ↦ iteratedFDeriv ℝ q (G s) z) (iteratedFDeriv ℝ q (R t) z) t)
    (q : ℕ) :
    ContDiffOn ℝ (k + 1 : ℕ) (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (G p.1) p.2) (Ioo a c ×ˢ U) := by
  let Fq (p : ℝ × E) : E [×q]→L[ℝ] W := iteratedFDeriv ℝ q (G p.1) p.2
  let L_dt : (E [×q]→L[ℝ] W) →L[ℝ] (ℝ × E →L[ℝ] E [×q]→L[ℝ] W) :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × E) (E [×q]→L[ℝ] W) (ContinuousLinearMap.fst ℝ ℝ E)
  let L_snd : (E →L[ℝ] E [×q]→L[ℝ] W) →L[ℝ] (ℝ × E →L[ℝ] E [×q]→L[ℝ] W) :=
    preCompCLM (ContinuousLinearMap.snd ℝ ℝ E)
  let L_dz : (E [×(q + 1)]→L[ℝ] W) →L[ℝ] (ℝ × E →L[ℝ] E [×q]→L[ℝ] W) :=
    L_snd.comp (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) ↦ E) W
      ).toContinuousLinearEquiv.toContinuousLinearMap
  let Dq (p : ℝ × E) : ℝ × E →L[ℝ] E [×q]→L[ℝ] W :=
    L_dt (iteratedFDeriv ℝ q (R p.1) p.2) + L_dz (iteratedFDeriv ℝ (q + 1) (G p.1) p.2)
  have hDq_cd : ContDiffOn ℝ k Dq (Ioo a c ×ˢ U) :=
    (L_dt.contDiff.comp_contDiffOn (hR_jets q)).add
      (L_dz.contDiff.comp_contDiffOn (hG_jets (q + 1)))
  have hFq_diff (p : ℝ × E) (hp : p ∈ Ioo a c ×ˢ U) : HasFDerivAt Fq (Dq p) p := by
    refine hasFDerivAt_of_continuousOn_off_hyperplane (b := b) isOpen_Ioo hU
      (hG_jets q).continuousOn hDq_cd.continuousOn (fun ⟨t, z⟩ ⟨ht, hz⟩ hne ↦ ?_) hp
    have hFq_S_diff : DifferentiableAt ℝ Fq (t, z) := hdiff_off q t ht hne z hz
    have hfd_t : fderiv ℝ Fq (t, z) (1, 0) = iteratedFDeriv ℝ q (R t) z := by
      have hpath_fd : HasFDerivAt (fun s : ℝ ↦ (s, z))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) t :=
        (hasFDerivAt_id t).prodMk (hasFDerivAt_const z t)
      have h1 : HasDerivAt (fun s : ℝ ↦ Fq (s, z)) (fderiv ℝ Fq (t, z) (1, 0)) t := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using
          (hFq_S_diff.hasFDerivAt.comp t hpath_fd).hasDerivAt
      exact h1.unique (hderiv_t q t ht hne z hz)
    have hfd_z (dz : E) :
        fderiv ℝ Fq (t, z) (0, dz) = (iteratedFDeriv ℝ (q + 1) (G t) z).curryLeft dz := by
      have h1 : HasFDerivAt (fun w ↦ Fq (t, w))
          ((fderiv ℝ Fq (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) z :=
        hFq_S_diff.hasFDerivAt.comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
      have h2 : HasFDerivAt (fun w ↦ iteratedFDeriv ℝ q (G t) w)
          (iteratedFDeriv ℝ (q + 1) (G t) z).curryLeft z := by
        have hFt := (hG_slice t ht).ftaylorSeriesWithin hU.uniqueDiffOn
        have hdw := hFt.fderivWithin q (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top q)) z hz
        have hev : iteratedFDerivWithin ℝ q (G t) U =ᶠ[𝓝 z] iteratedFDeriv ℝ q (G t) := by
          filter_upwards [hU.mem_nhds hz] with w hw
          exact iteratedFDerivWithin_of_isOpen q hU hw
        have heq1 : iteratedFDerivWithin ℝ (q + 1) (G t) U z =
            iteratedFDeriv ℝ (q + 1) (G t) z :=
          iteratedFDerivWithin_of_isOpen (q + 1) hU hz
        have hda := (hdw.hasFDerivAt (hU.mem_nhds hz)).congr_of_eventuallyEq hev.symm
        simpa only [ftaylorSeriesWithin, heq1] using hda
      exact congrArg (fun L : E →L[ℝ] E [×q]→L[ℝ] W ↦ L dz) (h1.unique h2)
    refine hFq_S_diff.hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨dt, dz⟩
    have hsplit : (dt, dz) = dt • (1, (0 : E)) + (0, dz) := by ext <;> simp
    rw [hsplit, map_add, map_smul, hfd_t, hfd_z]
    simp [Dq, L_dt, L_dz, L_snd]
    rfl
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_Ioo.prod hU)]
  refine ⟨fun p hp ↦ (hFq_diff p hp).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  exact hDq_cd.congr fun p hp ↦ (hFq_diff p hp).fderiv

/-- **Coordinate Ricci-Flow Gluing Bootstrap (Morgan–Tian Prop. 3.12)**:
if a family of bilinear-form fields `G : ℝ → E → (E →L[ℝ] E →L[ℝ] ℝ)` is jointly `C^∞` on
`Ioo a b ×ˢ U` and on `Ioo b c ×ˢ U`, smooth in space at every `t ∈ Ioo a c`, nondegenerate,
satisfies the coordinate Ricci-flow PDE `∂_t G = coordRicciJet b (G, ∂G, ∂²G)` off `{t = b}`,
and has continuous spatial jets `(t, z) ↦ iteratedFDeriv ℝ q (G t) z` across `Ioo a c ×ˢ U` for
every `q : ℕ`, then `G` is jointly `C^∞` on the entire open slab `Ioo a c ×ˢ U`. -/
theorem contDiffOn_glued_chartMetric_bootstrap {n : ℕ} (b_E : Module.Basis (Fin n) ℝ E)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) {U : Set E} (hU : IsOpen U)
    {G : ℝ → E → (E →L[ℝ] E →L[ℝ] ℝ)}
    (hG_left : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (Ioo a b ×ˢ U))
    (hG_right : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (Ioo b c ×ˢ U))
    (hG_slice : ∀ t ∈ Ioo a c, ContDiffOn ℝ ∞ (G t) U)
    (hdet : ∀ t ∈ Ioo a c, ∀ z ∈ U, (coordGram b_E (G t z)).det ≠ 0)
    (hG_pde : ∀ t ∈ Ioo a c, t ≠ b → ∀ z ∈ U,
      HasDerivAt (fun s ↦ G s z)
        (coordRicciJet b_E (G t z, fderiv ℝ (G t) z, fderiv ℝ (fderiv ℝ (G t)) z)) t)
    (hG_cont_jets : ∀ q : ℕ,
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (G p.1) p.2) (Ioo a c ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (Ioo a c ×ˢ U) := by
  let R (t : ℝ) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
    coordRicciJet b_E (G t z, fderiv ℝ (G t) z, fderiv ℝ (fderiv ℝ (G t)) z)
  have hboot : ∀ k : ℕ, ∀ q : ℕ,
      ContDiffOn ℝ k (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (G p.1) p.2) (Ioo a c ×ˢ U) := by
    intro k
    induction k with
    | zero =>
        intro q
        exact contDiffOn_zero.mpr (hG_cont_jets q)
    | succ k ih =>
        have hG1_slice (t : ℝ) (ht : t ∈ Ioo a c) : ContDiffOn ℝ ∞ (fderiv ℝ (G t)) U :=
          (hG_slice t ht).fderiv_of_isOpen hU (by simp)
        have hG2_slice (t : ℝ) (ht : t ∈ Ioo a c) :
            ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (G t))) U :=
          (hG1_slice t ht).fderiv_of_isOpen hU (by simp)
        have hG1_jets := TauCeti.contDiffOn_spatial_jets_fderiv (k : ℕ∞) G ih
        have hG2_jets := TauCeti.contDiffOn_spatial_jets_fderiv (k : ℕ∞) (fun t ↦ fderiv ℝ (G t))
          hG1_jets
        have hpair2_jets := TauCeti.contDiffOn_spatial_jets_prodMk hU (k : ℕ∞)
          (fun t ↦ fderiv ℝ (G t)) (fun t ↦ fderiv ℝ (fderiv ℝ (G t)))
          hG1_slice hG2_slice hG1_jets hG2_jets
        have hjet2_jets := TauCeti.contDiffOn_spatial_jets_prodMk hU (k : ℕ∞) G
          (fun t z ↦ (fderiv ℝ (G t) z, fderiv ℝ (fderiv ℝ (G t)) z))
          hG_slice (fun t ht ↦ (hG1_slice t ht).prodMk (hG2_slice t ht)) ih hpair2_jets
        have hR_jets : ∀ q : ℕ, ContDiffOn ℝ k
            (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (R p.1) p.2) (Ioo a c ×ˢ U) :=
          TauCeti.contDiffOn_spatial_jets_comp hU (isOpen_nondegJetSet b_E) (k : ℕ∞)
            (fun t z ↦ (G t z, fderiv ℝ (G t) z, fderiv ℝ (fderiv ℝ (G t)) z))
            (coordRicciJet b_E)
            (fun t ht ↦ (hG_slice t ht).prodMk ((hG1_slice t ht).prodMk (hG2_slice t ht)))
            (contDiffOn_coordRicciJet b_E)
            (fun t ht z hz ↦ hdet t ht z hz) hjet2_jets
        exact contDiffOn_spatial_jet_step hU hG_slice ih hR_jets
          (fun q _ ht hne _ hz ↦ differentiableAt_spatial_jet_off hU hG_left hG_right q ht hne hz)
          (fun q _ ht hne _ hz ↦ hasDerivAt_iteratedFDeriv_bilin_off b_E hab hbc hU hG_left
            hG_right hG_slice hdet hG_pde q ht hne hz)
  rw [contDiffOn_infty]
  intro k
  let L0 : (E [×0]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    (continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] E →L[ℝ] ℝ)
      ).toContinuousLinearEquiv.toContinuousLinearMap
  exact ((L0.contDiff (n := k)).comp_contDiffOn (hboot k 0)).congr fun p _ ↦ by simp [L0]

end CoordRicciBootstrap

end TauCeti.Manifold
