/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.ClosingLemma.OrbitBoxes
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Straightened Orbit Flowboxes

This module constructs straightened $C^\infty$ flowboxes along nonperiodic orbit segments:

* **Straightened orbit flowboxes (`Dynamics.ClosingLemma.exists_flowbox_around_arc`)**:
  along any nonperiodic flow segment $\varphi([0, \tau_{\mathrm{box}}], p_0)$ inside a chart
  $(e, K, L)$ from `exists_finite_flow_chart_cover`, constructs a $C^\infty$ diffeomorphism
  $\Phi$ from $(-\tau_{\mathrm{box}}/8, 9\tau_{\mathrm{box}}/8) \times B(0, R_{\mathrm{box}})$
  onto an open neighborhood of the orbit segment, straightening `f` to `(1, 0)` and satisfying
  the $N$-independent transverse derivative bounds `B_φ` and `B_φ_inv + 1`.

## Main declarations

* `Dynamics.ClosingLemma.exists_flowbox_around_arc`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace Dynamics.ClosingLemma

/-! ### 1. Straightened Orbit Flowboxes -/

section FlowboxArc

private lemma isOpen_extend_target_fa {E' H : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H] (I : ModelWithCorners ℝ E' H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M H) :
    IsOpen (e.extend I).target := by
  rw [e.extend_target, I.range_eq_univ, inter_univ]
  exact e.open_target.preimage I.continuous_symm

private lemma extend_target_eq_image_fa {E' H : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H] (I : ModelWithCorners ℝ E' H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M H) :
    (e.extend I).target = I '' e.target := by
  rw [e.extend_target, I.image_eq, I.range_eq_univ, inter_univ]

private lemma comp_of_eventually_eq_id_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → E} {x₀ : E}
    (hf : DifferentiableAt ℝ f (g x₀)) (hg : DifferentiableAt ℝ g x₀)
    (heq : ∀ᶠ x in 𝓝 x₀, f (g x) = x) :
    (fderiv ℝ f (g x₀)).comp (fderiv ℝ g x₀) = ContinuousLinearMap.id ℝ E := by
  have h1 :
      HasFDerivAt (fun x ↦ f (g x)) ((fderiv ℝ f (g x₀)).comp (fderiv ℝ g x₀)) x₀ :=
    hf.hasFDerivAt.comp x₀ hg.hasFDerivAt
  have h2 : HasFDerivAt (fun x ↦ x) (ContinuousLinearMap.id ℝ E) x₀ := hasFDerivAt_id x₀
  exact (h1.congr_of_eventuallyEq (Filter.EventuallyEq.symm heq)).unique h2

/-- **Straightened $C^\infty$ flowbox along a nonperiodic orbit arc**: given a finite-cover chart
`(e, K, L)` with uniform time step `τ_box > 0` and flow bounds `B_φ, B_φ_inv`, a point
`p₀ ∈ interior K` with `f p₀ ≠ 0`, and a nonperiodic orbit arc
`φ([-τ_box/4, 5τ_box/4], p₀) ⊆ U_arc`, constructs a `C^\infty` flowbox
`Φ : OpenPartialHomeomorph (ℝ × E_perp) M` straightening `f` to `(1, 0)` on
`Ioo (-τ_box/8) (9τ_box/8) ×ˢ ball 0 R_box` with uniform transverse derivative bounds `B_φ` and
`B_φ_inv + 1`. -/
theorem exists_flowbox_around_arc
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [BoundarylessManifold I M]
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    (hfc : TauCeti.IsCompleteVectorField f)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    {K L : Set M} (hKL : K ⊆ interior L) (hLe : L ⊆ e.source)
    {τ_box : ℝ} (hτ_box : 0 < τ_box)
    (hstep : ∀ t ∈ Icc (-τ_box / 4) (5 * τ_box / 4), ∀ y ∈ K, TauCeti.globalFlow f
      (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hfc t y ∈ interior L)
    {B_φ B_φ_inv : ℝ} (hB_φ : 0 ≤ B_φ) (hB_φ_inv : 0 ≤ B_φ_inv)
    (hB_bounds : ∀ t ∈ Icc (-τ_box / 4) (5 * τ_box / 4), ∀ z ∈ e.extend I '' K,
      ‖fderiv ℝ (fun w : E' ↦ e.extend I
        (TauCeti.globalFlow f (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hfc t
          ((e.extend I).symm w))) z‖ ≤ B_φ ∧
      ‖fderiv ℝ (fun w : E' ↦ e.extend I (TauCeti.globalFlow f
        (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hfc (-t)
          ((e.extend I).symm w)))
        (e.extend I (TauCeti.globalFlow f
          (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hfc t
            ((e.extend I).symm z)))‖ ≤ B_φ_inv)
    {p₀ : M} (hp₀_K : p₀ ∈ interior K) (hf_p₀ : f p₀ ≠ 0)
    {U_arc : Set M} (hU_open : IsOpen U_arc)
    (harc_sub : ∀ t ∈ Icc (-τ_box / 4) (5 * τ_box / 4), TauCeti.globalFlow f
      (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hfc t p₀ ∈ U_arc)
    (hnonper : ∀ t₁ ∈ Icc (-τ_box / 4) (5 * τ_box / 4),
      ∀ t₂ ∈ Icc (-τ_box / 4) (5 * τ_box / 4), t₁ ≠ t₂ →
        TauCeti.globalFlow f
          (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hfc t₁ p₀ ≠
        TauCeti.globalFlow f
          (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hfc t₂ p₀) :
    let h1inf : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
    let φ := TauCeti.globalFlow f (hf.of_le h1inf) hfc
    let E_perp := EuclideanSpace ℝ (Fin (Module.finrank ℝ E' - 1))
    ∃ (Q : E_perp →ₗᵢ[ℝ] E') (Φ : OpenPartialHomeomorph (ℝ × E_perp) M)
      (R_box B_D B_DD B_inv : ℝ),
      0 < R_box ∧ 0 ≤ B_D ∧ 0 ≤ B_DD ∧ 0 ≤ B_inv ∧
      Φ.source = Ioo (-τ_box / 8) (9 * τ_box / 8) ×ˢ ball (0 : E_perp) R_box ∧
      ContMDiffOn 𝓘(ℝ, ℝ × E_perp) I ∞ Φ Φ.source ∧
      ContMDiffOn I 𝓘(ℝ, ℝ × E_perp) ∞ Φ.symm Φ.target ∧
      (∀ t ∈ Ioo (-τ_box / 8) (9 * τ_box / 8), ∀ y ∈ ball (0 : E_perp) R_box,
        Φ (t, y) = φ t ((e.extend I).symm (e.extend I p₀ + Q y))) ∧
      (∀ q ∈ Φ.source,
        mfderiv 𝓘(ℝ, ℝ × E_perp) I Φ q ((1 : ℝ), (0 : E_perp)) = f (Φ q)) ∧
      Φ '' (Icc (-τ_box / 16) (17 * τ_box / 16) ×ˢ closedBall (0 : E_perp) (R_box / 2)) ⊆
        U_arc ∩ interior L ∧
      (∀ q ∈ Icc (τ_box / 4) (3 * τ_box / 4) ×ˢ closedBall (0 : E_perp) (R_box / 2),
        ‖fderiv ℝ (fun y : E_perp ↦ e.extend I (Φ (q.1, y))) q.2‖ ≤ B_φ ∧
        ‖(ContinuousLinearMap.snd ℝ ℝ E_perp).comp
          (fderiv ℝ (fun z : E' ↦ Φ.symm ((e.extend I).symm z)) (e.extend I (Φ q)))‖ ≤
            B_φ_inv + 1 ∧
        ‖fderiv ℝ (fun p : ℝ × E_perp ↦ e.extend I (Φ p)) q‖ ≤ B_D ∧
        ‖fderiv ℝ (fun z : E' ↦
          fderiv ℝ (fun p : ℝ × E_perp ↦ e.extend I (Φ p)) (Φ.symm ((e.extend I).symm z)))
          (e.extend I (Φ q))‖ ≤ B_DD ∧
        ‖fderiv ℝ (fun z : E' ↦ Φ.symm ((e.extend I).symm z))
          (e.extend I (Φ q))‖ ≤ B_inv) := by
  classical
  intro h1inf φ E_perp
  have h2inf : (2 : ℕ∞ω) ≤ ∞ := by simp
  have : IsManifold I 1 M := IsManifold.of_le h1inf
  have : IsManifold I 2 M := IsManifold.of_le h2inf
  have hf1 : ContMDiff I I.tangent 1
      (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)) := hf.of_le h1inf
  have he1 : e ∈ IsManifold.maximalAtlas I 1 M := IsManifold.maximalAtlas_subset_of_le h1inf he
  have hφ_cont : Continuous (fun p : ℝ × M ↦ φ p.1 p.2) :=
    φ.continuous continuous_fst continuous_snd
  have hcont_ext : ContinuousOn (e.extend I) e.source := by
    simpa only [e.extend_source] using (e.contMDiffOn_extend (I := I) he1).continuousOn
  have hcont_symm : ContinuousOn (e.extend I).symm (e.extend I).target := by
    rw [extend_target_eq_image_fa I e]
    exact (contMDiffOn_extend_symm he1).continuousOn
  have hp₀_src : p₀ ∈ e.source := hLe (interior_subset (hKL (interior_subset hp₀_K)))
  have hp₀_ext_src : p₀ ∈ (e.extend I).source := by rwa [e.extend_source]
  set z₀ : E' := e.extend I p₀
  have hz₀_eq_symm : (e.extend I).symm z₀ = p₀ := (e.extend I).left_inv hp₀_ext_src
  have hz₀_tgt : z₀ ∈ (e.extend I).target := (e.extend I).map_source hp₀_ext_src
  have hv₀_ne : chartVecField e f z₀ ≠ 0 := by
    rw [chartVecField_eq_mfderiv he1 _ hz₀_tgt, hz₀_eq_symm]
    have hmd : MDifferentiableAt I 𝓘(ℝ, E') (e.extend I) p₀ :=
      ((e.contMDiffOn_extend (I := I) he1).mdifferentiableOn one_ne_zero p₀
        hp₀_src).mdifferentiableAt (e.open_source.mem_nhds hp₀_src)
    have hmd_inv : MDifferentiableAt 𝓘(ℝ, E') I (e.extend I).symm z₀ := by
      have h_tgt_nhds : I '' e.target ∈ 𝓝 z₀ := by
        rw [← extend_target_eq_image_fa I e]
        exact (isOpen_extend_target_fa I e).mem_nhds hz₀_tgt
      exact ((contMDiffOn_extend_symm he1).mdifferentiableOn one_ne_zero z₀
        (by rw [← extend_target_eq_image_fa]; exact hz₀_tgt)).mdifferentiableAt h_tgt_nhds
    intro h0
    apply hf_p₀
    have hid := mfderiv_comp p₀ hmd_inv hmd
    have hev : (e.extend I).symm ∘ (e.extend I) =ᶠ[𝓝 p₀] id :=
      Filter.eventually_of_mem (e.open_source.mem_nhds hp₀_src) fun x hx ↦
        (e.extend I).left_inv (by rwa [e.extend_source])
    have hcomp_id : (mfderiv 𝓘(ℝ, E') I (e.extend I).symm z₀).comp
        (mfderiv I 𝓘(ℝ, E') (e.extend I) p₀) =
        ContinuousLinearMap.id ℝ (TangentSpace I p₀) := by
      rw [← hid, hev.mfderiv_eq, mfderiv_id]
      rfl
    have hres := congrArg
      (fun T : TangentSpace I p₀ →L[ℝ] TangentSpace I ((e.extend I).symm z₀) ↦ T (f p₀))
      hcomp_id
    have h0' : (mfderiv I 𝓘(ℝ, E') (e.extend I) p₀) (f p₀) =
        (0 : TangentSpace 𝓘(ℝ, E') z₀) := h0
    rw [ContinuousLinearMap.comp_apply, h0', map_zero] at hres
    exact hres.symm
  obtain ⟨Q, L_lin, hL_eq, _, hL_inv_bound⟩ := exists_linearIsometry_orthogonal_span hv₀_ne
  let Ψ_fun : ℝ × E_perp → M := fun q ↦ φ q.1 ((e.extend I).symm (z₀ + Q q.2))
  let Θ₀ : ℝ × E_perp → E' := fun q ↦ e.extend I (Ψ_fun q)
  let W_Θ : Set (ℝ × E_perp) :=
    {q | z₀ + Q q.2 ∈ (e.extend I).target ∧ Ψ_fun q ∈ e.source}
  have hW_Θ_open : IsOpen W_Θ := by
    have h_add_cont : Continuous (fun q : ℝ × E_perp ↦ z₀ + Q q.2) :=
      continuous_const.add (Q.continuous.comp continuous_snd)
    have h1 : IsOpen {q : ℝ × E_perp | z₀ + Q q.2 ∈ (e.extend I).target} :=
      (isOpen_extend_target_fa I e).preimage h_add_cont
    have h2 : ContinuousOn Ψ_fun {q : ℝ × E_perp | z₀ + Q q.2 ∈ (e.extend I).target} :=
      hφ_cont.comp_continuousOn
        ((continuousOn_fst : ContinuousOn (Prod.fst : ℝ × E_perp → ℝ) _).prodMk
          (hcont_symm.comp h_add_cont.continuousOn fun _ hq ↦ hq))
    have hWeq : W_Θ = {q : ℝ × E_perp | z₀ + Q q.2 ∈ (e.extend I).target} ∩
        Ψ_fun ⁻¹' e.source := by
      ext q; rfl
    rw [hWeq]
    exact h2.isOpen_inter_preimage h1 e.open_source
  have hΨ_m_cd : ContMDiffOn 𝓘(ℝ, ℝ × E_perp) I ∞ Ψ_fun
      {q : ℝ × E_perp | z₀ + Q q.2 ∈ (e.extend I).target} := by
    have h_add : ContMDiff 𝓘(ℝ, ℝ × E_perp) 𝓘(ℝ, E') ∞
        (fun q : ℝ × E_perp ↦ z₀ + Q q.2) :=
      (contDiff_const.add (Q.toContinuousLinearMap.contDiff.comp contDiff_snd)).contMDiff
    have h_ext_inv : ContMDiffOn 𝓘(ℝ, E') I ∞ (e.extend I).symm (e.extend I).target := by
      rw [extend_target_eq_image_fa I e]
      exact contMDiffOn_extend_symm he
    have h_base : ContMDiffOn 𝓘(ℝ, ℝ × E_perp) I ∞
        (fun q : ℝ × E_perp ↦ (e.extend I).symm (z₀ + Q q.2))
        {q : ℝ × E_perp | z₀ + Q q.2 ∈ (e.extend I).target} :=
      h_ext_inv.comp h_add.contMDiffOn fun _ hq ↦ hq
    have hφ_cd : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2) :=
      TauCeti.contMDiff_globalFlow_uncurry hfc (le_top : (1 : ℕ∞) ≤ ⊤) hf
    exact hφ_cd.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk h_base)
  have hΘ₀_cinf : ContDiffOn ℝ ∞ Θ₀ W_Θ := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (e.contMDiffOn_extend (I := I) he).comp (hΨ_m_cd.mono fun _ hq ↦ hq.1)
      fun _ hq ↦ hq.2
  have h_intK_open : IsOpen (e.extend I '' interior K) := by
    have h1 : e.extend I '' interior K =
        (e.extend I).target ∩ (e.extend I).symm ⁻¹' interior K := by
      ext w; constructor
      · rintro ⟨x, hx, rfl⟩
        have hx_src : x ∈ (e.extend I).source := by
          rw [e.extend_source]; exact hLe (interior_subset (hKL (interior_subset hx)))
        refine ⟨(e.extend I).map_source hx_src, ?_⟩
        rwa [mem_preimage, (e.extend I).left_inv hx_src]
      · rintro ⟨hw, hxw⟩
        exact ⟨(e.extend I).symm w, hxw, (e.extend I).right_inv hw⟩
    rw [h1]
    exact hcont_symm.isOpen_inter_preimage (isOpen_extend_target_fa I e) isOpen_interior
  obtain ⟨r_K, hr_K_pos, hr_K_sub⟩ :=
    Metric.isOpen_iff.1 h_intK_open z₀ ⟨p₀, hp₀_K, rfl⟩
  have h_img_in_K : ∀ y : E_perp, ‖y‖ < r_K →
      (e.extend I).symm (z₀ + Q y) ∈ interior K ∧ z₀ + Q y ∈ (e.extend I).target := by
    intro y hy
    have hz : z₀ + Q y ∈ ball z₀ r_K := by
      simpa [mem_ball, dist_eq_norm, Q.norm_map] using hy
    obtain ⟨x, hxK, hxz⟩ := hr_K_sub hz
    have hx_src : x ∈ (e.extend I).source := by
      rw [e.extend_source]; exact hLe (interior_subset (hKL (interior_subset hxK)))
    have hwt : z₀ + Q y ∈ (e.extend I).target := hxz ▸ (e.extend I).map_source hx_src
    refine ⟨?_, hwt⟩
    rwa [← hxz, (e.extend I).left_inv hx_src]
  have hstrip_sub_W : Icc (-τ_box / 4) (5 * τ_box / 4) ×ˢ ball (0 : E_perp) r_K ⊆ W_Θ := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    rw [mem_ball, dist_zero_right] at hy
    obtain ⟨hyK, hyt⟩ := h_img_in_K y hy
    exact ⟨hyt, hLe (interior_subset (hstep t ht _ (interior_subset hyK)))⟩
  let F_flow : ℝ → E' → E' := fun t z ↦ e.extend I (φ t ((e.extend I).symm z))
  have hΘ₀_diff_at_0 : ∀ t ∈ Icc (-τ_box / 4) (5 * τ_box / 4),
      ∃ E_t : (ℝ × E_perp) ≃L[ℝ] E',
        HasFDerivAt Θ₀ (E_t : (ℝ × E_perp) →L[ℝ] E') (t, (0 : E_perp)) ∧
        ‖(ContinuousLinearMap.snd ℝ ℝ E_perp).comp
          (E_t.symm : E' →L[ℝ] ℝ × E_perp)‖ ≤ B_φ_inv := by
    intro t ht
    have ht0_W : (t, (0 : E_perp)) ∈ W_Θ :=
      hstrip_sub_W ⟨ht, mem_ball_self hr_K_pos⟩
    have hp₀_t_intL : φ t p₀ ∈ interior L := hstep t ht p₀ (interior_subset hp₀_K)
    have hp₀_t_esrc : φ t p₀ ∈ e.source := hLe (interior_subset hp₀_t_intL)
    have hF_c1 : ∀ s : ℝ, ∀ w : E', w ∈ (e.extend I).target →
        φ s ((e.extend I).symm w) ∈ e.source →
        ContDiffAt ℝ 1 (F_flow s) w := by
      intro s w hw hφw
      have hU_open' : IsOpen {z : E' | z ∈ (e.extend I).target ∧
          φ s ((e.extend I).symm z) ∈ e.source} := by
        have h2 : ContinuousOn (fun z : E' ↦ φ s ((e.extend I).symm z)) (e.extend I).target :=
          hφ_cont.comp_continuousOn (continuousOn_const.prodMk hcont_symm)
        have hEq :
            {z : E' | z ∈ (e.extend I).target ∧ φ s ((e.extend I).symm z) ∈ e.source} =
            (e.extend I).target ∩
              (fun z : E' ↦ φ s ((e.extend I).symm z)) ⁻¹' e.source := rfl
        rw [hEq]
        exact h2.isOpen_inter_preimage (isOpen_extend_target_fa I e) e.open_source
      have hcd : ContDiffOn ℝ 1 (F_flow s)
          {z : E' | z ∈ (e.extend I).target ∧ φ s ((e.extend I).symm z) ∈ e.source} := by
        rw [← contMDiffOn_iff_contDiffOn]
        have hφ_cd : ContMDiff I I 1 (fun x : M ↦ φ s x) :=
          TauCeti.contMDiff_globalFlow_apply hfc le_rfl hf1 s
        have h_ext_inv : ContMDiffOn 𝓘(ℝ, E') I 1 (e.extend I).symm (e.extend I).target := by
          rw [extend_target_eq_image_fa I e]
          exact contMDiffOn_extend_symm he1
        exact (e.contMDiffOn_extend (I := I) he1).comp
          (hφ_cd.comp_contMDiffOn (h_ext_inv.mono fun _ hz ↦ hz.1)) fun _ hz ↦ hz.2
      exact hcd.contDiffAt (hU_open'.mem_nhds ⟨hw, hφw⟩)
    have hFt_c1 : ContDiffAt ℝ 1 (F_flow t) z₀ :=
      hF_c1 t z₀ hz₀_tgt (by simpa only [hz₀_eq_symm] using hp₀_t_esrc)
    have hz_t_eq : F_flow t z₀ = e.extend I (φ t p₀) := by
      dsimp only [F_flow]; rw [hz₀_eq_symm]
    have hz_t_tgt : F_flow t z₀ ∈ (e.extend I).target := by
      rw [hz_t_eq]
      exact (e.extend I).map_source (by rwa [e.extend_source])
    have hFnt_c1 : ContDiffAt ℝ 1 (F_flow (-t)) (F_flow t z₀) := by
      refine hF_c1 (-t) (F_flow t z₀) hz_t_tgt ?_
      rw [hz_t_eq, (e.extend I).left_inv (by rwa [e.extend_source]), ← Flow.map_add,
        neg_add_cancel, Flow.map_zero_apply]
      exact hp₀_src
    have hFt_diff : DifferentiableAt ℝ (F_flow t) z₀ := hFt_c1.differentiableAt one_ne_zero
    have hFnt_diff : DifferentiableAt ℝ (F_flow (-t)) (F_flow t z₀) :=
      hFnt_c1.differentiableAt one_ne_zero
    have hev_left : (fun w ↦ F_flow (-t) (F_flow t w)) =ᶠ[𝓝 z₀] id := by
      have hU_open' : IsOpen {w : E' | w ∈ (e.extend I).target ∧
          φ t ((e.extend I).symm w) ∈ e.source} := by
        have h2 : ContinuousOn (fun z : E' ↦ φ t ((e.extend I).symm z)) (e.extend I).target :=
          hφ_cont.comp_continuousOn (continuousOn_const.prodMk hcont_symm)
        exact h2.isOpen_inter_preimage (isOpen_extend_target_fa I e) e.open_source
      filter_upwards [hU_open'.mem_nhds
        ⟨hz₀_tgt, by simpa only [hz₀_eq_symm] using hp₀_t_esrc⟩] with w hw
      have hφ_esrc : φ t ((e.extend I).symm w) ∈ (e.extend I).source := by
        rw [e.extend_source]; exact hw.2
      simp only [F_flow, id_eq, (e.extend I).left_inv hφ_esrc, ← Flow.map_add, neg_add_cancel,
        Flow.map_zero_apply, (e.extend I).right_inv hw.1]
    have hev_right : (fun w ↦ F_flow t (F_flow (-t) w)) =ᶠ[𝓝 (F_flow t z₀)] id := by
      have hU_open' : IsOpen {w : E' | w ∈ (e.extend I).target ∧
          φ (-t) ((e.extend I).symm w) ∈ e.source} := by
        have h2 : ContinuousOn (fun z : E' ↦ φ (-t) ((e.extend I).symm z)) (e.extend I).target :=
          hφ_cont.comp_continuousOn (continuousOn_const.prodMk hcont_symm)
        exact h2.isOpen_inter_preimage (isOpen_extend_target_fa I e) e.open_source
      have h_mem : F_flow t z₀ ∈ {w : E' | w ∈ (e.extend I).target ∧
          φ (-t) ((e.extend I).symm w) ∈ e.source} := by
        refine ⟨hz_t_tgt, ?_⟩
        rw [hz_t_eq, (e.extend I).left_inv (by rwa [e.extend_source]), ← Flow.map_add,
          neg_add_cancel, Flow.map_zero_apply]
        exact hp₀_src
      filter_upwards [hU_open'.mem_nhds h_mem] with w hw
      have hφ_esrc : φ (-t) ((e.extend I).symm w) ∈ (e.extend I).source := by
        rw [e.extend_source]; exact hw.2
      simp only [F_flow, id_eq, (e.extend I).left_inv hφ_esrc, ← Flow.map_add, add_neg_cancel,
        Flow.map_zero_apply, (e.extend I).right_inv hw.1]
    have hcomp_1 := comp_of_eventually_eq_id_deriv hFnt_diff hFt_diff hev_left
    have hFt_diff' : DifferentiableAt ℝ (F_flow t) (F_flow (-t) (F_flow t z₀)) := by
      have h_id : F_flow (-t) (F_flow t z₀) = z₀ := hev_left.eq_of_nhds
      rwa [h_id]
    have hcomp_2 := comp_of_eventually_eq_id_deriv hFt_diff' hFnt_diff hev_right
    have h_inv_eq : F_flow (-t) (F_flow t z₀) = z₀ := hev_left.eq_of_nhds
    let DFt_equiv : E' ≃L[ℝ] E' :=
      { toLinearEquiv :=
          { toFun := fderiv ℝ (F_flow t) z₀
            map_add' := map_add _
            map_smul' := map_smul _
            invFun := fderiv ℝ (F_flow (-t)) (F_flow t z₀)
            left_inv := fun v ↦ by
              simpa using congrArg (fun A : E' →L[ℝ] E' ↦ A v) hcomp_1
            right_inv := fun v ↦ by
              have h2 := congrArg (fun A : E' →L[ℝ] E' ↦ A v) hcomp_2
              simpa [h_inv_eq] using h2 }
        continuous_toFun := (fderiv ℝ (F_flow t) z₀).continuous
        continuous_invFun := (fderiv ℝ (F_flow (-t)) (F_flow t z₀)).continuous }
    let E_t : (ℝ × E_perp) ≃L[ℝ] E' := L_lin.trans DFt_equiv
    have hΘ₀_diff : DifferentiableAt ℝ Θ₀ (t, (0 : E_perp)) :=
      ((hΘ₀_cinf.contDiffAt (hW_Θ_open.mem_nhds ht0_W)).of_le (by simp)).differentiableAt
        one_ne_zero
    have h_t_curve : HasDerivAt (fun s : ℝ ↦ Θ₀ (s, (0 : E_perp)))
        (DFt_equiv (chartVecField e f z₀)) t := by
      have h_eq : (fun s : ℝ ↦ Θ₀ (s, (0 : E_perp))) =ᶠ[𝓝 t]
          fun s ↦ F_flow t (F_flow (s - t) z₀) := by
        have hpre : {s : ℝ | s - t ∈ Icc (-τ_box / 4) (τ_box / 4)} ∈ 𝓝 t := by
          have : Ioo (t - τ_box / 4) (t + τ_box / 4) ⊆
              {s : ℝ | s - t ∈ Icc (-τ_box / 4) (τ_box / 4)} := fun s hs ↦
            ⟨by linarith [hs.1], by linarith [hs.2]⟩
          exact mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) this
        filter_upwards [hpre] with s hs
        have hp_esrc : φ (s - t) p₀ ∈ (e.extend I).source := by
          rw [e.extend_source]
          exact hLe (interior_subset (hstep (s - t)
            ⟨hs.1, hs.2.trans (by linarith)⟩ p₀ (interior_subset hp₀_K)))
        simp only [Θ₀, Ψ_fun, F_flow, map_zero, add_zero, hz₀_eq_symm,
          (e.extend I).left_inv hp_esrc, ← Flow.map_add, add_sub_cancel]
      have h_δ : HasDerivAt (fun s : ℝ ↦ F_flow (s - t) z₀) (chartVecField e f z₀) t := by
        have h_ic : IsMIntegralCurve (fun u : ℝ ↦ φ u p₀) f :=
          TauCeti.isMIntegralCurve_globalFlow hf1 hfc p₀
        have hext_diff : MDifferentiableAt I 𝓘(ℝ, E') (e.extend I) (φ 0 p₀) := by
          rw [Flow.map_zero_apply]
          exact ((e.contMDiffOn_extend (I := I) he1).mdifferentiableOn one_ne_zero p₀
            hp₀_src).mdifferentiableAt (e.open_source.mem_nhds hp₀_src)
        have hd := TauCeti.Manifold.hasDerivAt_comp_curve hext_diff (h_ic 0)
        have h_vec :
            mvfderiv I (e.extend I) (φ 0 p₀) (f (φ 0 p₀)) = chartVecField e f z₀ := by
          rw [Flow.map_zero_apply, mvfderiv_apply_eq_mfderiv_apply,
            chartVecField_eq_mfderiv he1 _ hz₀_tgt, hz₀_eq_symm]
        have h_curve :
            HasDerivAt (fun u : ℝ ↦ e.extend I (φ u p₀)) (chartVecField e f z₀) 0 :=
          h_vec ▸ hd
        have h_ev0 :
            (fun u : ℝ ↦ F_flow u z₀) =ᶠ[𝓝 0] fun u ↦ e.extend I (φ u p₀) := by
          filter_upwards with u
          dsimp only [F_flow]
          rw [hz₀_eq_symm]
        have h0 : HasDerivAt (fun u : ℝ ↦ F_flow u z₀) (chartVecField e f z₀) 0 :=
          h_curve.congr_of_eventuallyEq h_ev0
        have h_sub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
        simpa only [Function.comp_def, one_smul] using h0.scomp_of_eq t h_sub (sub_self t).symm
      have hFt_diff_sub : DifferentiableAt ℝ (F_flow t) (F_flow (t - t) z₀) := by
        have h0 : F_flow (t - t) z₀ = z₀ := by
          dsimp only [F_flow]
          rw [sub_self, Flow.map_zero_apply, hz₀_eq_symm]
        rwa [h0]
      have h_comp := hFt_diff_sub.hasFDerivAt.comp_hasDerivAt t h_δ
      have h_eq_deriv : (fderiv ℝ (F_flow t) (F_flow (t - t) z₀)) (chartVecField e f z₀) =
          DFt_equiv (chartVecField e f z₀) := by
        have h0 : F_flow (t - t) z₀ = z₀ := by
          dsimp only [F_flow]
          rw [sub_self, Flow.map_zero_apply, hz₀_eq_symm]
        rw [h0]; rfl
      exact (h_comp.congr_of_eventuallyEq h_eq).congr_deriv h_eq_deriv
    have h_y_map : HasFDerivAt (fun y : E_perp ↦ Θ₀ (t, y))
        ((DFt_equiv : E' →L[ℝ] E').comp Q.toContinuousLinearMap) 0 := by
      have heq : (fun y : E_perp ↦ Θ₀ (t, y)) = fun y ↦ F_flow t (z₀ + Q y) := rfl
      rw [heq]
      have h_aff : HasFDerivAt (fun y : E_perp ↦ z₀ + Q y) Q.toContinuousLinearMap 0 :=
        Q.toContinuousLinearMap.hasFDerivAt.const_add z₀
      have hFt_diff_q : DifferentiableAt ℝ (F_flow t) (z₀ + Q 0) := by
        simpa [map_zero, add_zero] using hFt_diff
      have h1 := hFt_diff_q.hasFDerivAt.comp (0 : E_perp) h_aff
      have h_deriv_eq : (fderiv ℝ (F_flow t) (z₀ + Q 0)).comp Q.toContinuousLinearMap =
          (DFt_equiv : E' →L[ℝ] E').comp Q.toContinuousLinearMap := by
        rw [map_zero, add_zero]; rfl
      exact h1.congr_fderiv h_deriv_eq
    have h_fderiv_eq :
        fderiv ℝ Θ₀ (t, (0 : E_perp)) = (E_t : (ℝ × E_perp) →L[ℝ] E') := by
      refine ContinuousLinearMap.ext fun ⟨dt, dy⟩ ↦ ?_
      have h1 : (fderiv ℝ Θ₀ (t, (0 : E_perp))) (dt, (0 : E_perp)) =
          dt • DFt_equiv (chartVecField e f z₀) := by
        have h_path : HasDerivAt (fun s : ℝ ↦ (s, (0 : E_perp))) ((1 : ℝ), (0 : E_perp)) t :=
          ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : E_perp) t)).hasDerivAt
        have h_line := (hΘ₀_diff.hasFDerivAt.comp_hasDerivAt t h_path).unique
          (show HasDerivAt (Θ₀ ∘ fun s : ℝ ↦ (s, (0 : E_perp))) _ t from h_t_curve)
        have h1' := congrArg (fun v : E' ↦ dt • v) h_line
        rw [← map_smul] at h1'
        have h_dt : dt • ((1 : ℝ), (0 : E_perp)) = (dt, (0 : E_perp)) := by
          ext <;> simp [smul_eq_mul]
        rwa [h_dt] at h1'
      have h2 : (fderiv ℝ Θ₀ (t, (0 : E_perp))) ((0 : ℝ), dy) = DFt_equiv (Q dy) := by
        have h_slice := (hΘ₀_diff.hasFDerivAt.comp (0 : E_perp)
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (0 : E_perp))).unique h_y_map
        simpa using congrArg (fun A : E_perp →L[ℝ] E' ↦ A dy) h_slice
      calc (fderiv ℝ Θ₀ (t, (0 : E_perp))) (dt, dy)
          = (fderiv ℝ Θ₀ (t, (0 : E_perp))) ((dt, (0 : E_perp)) + ((0 : ℝ), dy)) := by simp
        _ = (fderiv ℝ Θ₀ (t, (0 : E_perp))) (dt, (0 : E_perp)) +
            (fderiv ℝ Θ₀ (t, (0 : E_perp))) ((0 : ℝ), dy) := map_add _ _ _
        _ = dt • DFt_equiv (chartVecField e f z₀) + DFt_equiv (Q dy) := by rw [h1, h2]
        _ = DFt_equiv (dt • chartVecField e f z₀ + Q dy) := by rw [map_add, map_smul]
        _ = E_t (dt, dy) := by simp [E_t, DFt_equiv, hL_eq]
    refine ⟨E_t, h_fderiv_eq ▸ hΘ₀_diff.hasFDerivAt, ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ hB_φ_inv fun w ↦ ?_
    have hw_eq : ((ContinuousLinearMap.snd ℝ ℝ E_perp).comp
        (E_t.symm : E' →L[ℝ] ℝ × E_perp)) w =
        (L_lin.symm (fderiv ℝ (F_flow (-t)) (F_flow t z₀) w)).2 := rfl
    rw [hw_eq]
    refine (hL_inv_bound _).trans ?_
    have h_bd := (hB_bounds t ht z₀ ⟨p₀, interior_subset hp₀_K, rfl⟩).2
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right h_bd (norm_nonneg _))
  choose E_t hE_t_deriv hE_t_inv_bd using fun t (ht : t ∈ Icc (-τ_box / 4) (5 * τ_box / 4)) ↦
    hΘ₀_diff_at_0 t ht
  let ψ_loc : ∀ t (ht : t ∈ Icc (-τ_box / 4) (5 * τ_box / 4)),
      OpenPartialHomeomorph (ℝ × E_perp) E' := fun t ht ↦
    (hΘ₀_cinf.contDiffAt (hW_Θ_open.mem_nhds
      (hstrip_sub_W ⟨ht, mem_ball_self hr_K_pos⟩))).toOpenPartialHomeomorph
      Θ₀ (hE_t_deriv t ht) (by simp)
  have hDF_Θ_cont : ContinuousOn (fderiv ℝ Θ₀) W_Θ :=
    (hΘ₀_cinf.of_le (by simp)).continuousOn_fderiv_of_isOpen hW_Θ_open le_rfl
  let O_loc : ∀ t (ht : t ∈ Icc (-τ_box / 4) (5 * τ_box / 4)), Set (ℝ × E_perp) :=
    fun t ht ↦ (ψ_loc t ht).source ∩ W_Θ ∩
      {q | ‖(1 : (ℝ × E_perp) →L[ℝ] ℝ × E_perp) -
        ((E_t t ht).symm : E' →L[ℝ] ℝ × E_perp).comp (fderiv ℝ Θ₀ q)‖ < 1 / 2}
  have hO_loc_open : ∀ t ht, IsOpen (O_loc t ht) := fun t ht ↦ by
    have h_cont_diff : ContinuousOn (fun q ↦ ‖(1 : (ℝ × E_perp) →L[ℝ] ℝ × E_perp) -
        ((E_t t ht).symm : E' →L[ℝ] ℝ × E_perp).comp (fderiv ℝ Θ₀ q)‖) W_Θ := by
      have hpost : Continuous fun A : (ℝ × E_perp) →L[ℝ] E' ↦
          ‖(1 : (ℝ × E_perp) →L[ℝ] ℝ × E_perp) -
            ((E_t t ht).symm : E' →L[ℝ] ℝ × E_perp).comp A‖ := by
        have hcomp : Continuous fun A : (ℝ × E_perp) →L[ℝ] E' ↦
            ((E_t t ht).symm : E' →L[ℝ] ℝ × E_perp).comp A :=
          (ContinuousLinearMap.compL ℝ (ℝ × E_perp) E' (ℝ × E_perp)
            ((E_t t ht).symm : E' →L[ℝ] ℝ × E_perp)).continuous
        exact (continuous_const.sub hcomp).norm
      exact hpost.comp_continuousOn hDF_Θ_cont
    dsimp only [O_loc]
    rw [Set.inter_assoc]
    exact (ψ_loc t ht).open_source.inter (h_cont_diff.isOpen_inter_preimage hW_Θ_open isOpen_Iio)
  have hI_comp : IsCompact (Icc (-τ_box / 8) (9 * τ_box / 8)) := isCompact_Icc
  have hcov : Icc (-τ_box / 8) (9 * τ_box / 8) ×ˢ ({(0 : E_perp)} : Set E_perp) ⊆
      ⋃ (t : ℝ) (ht : t ∈ Icc (-τ_box / 4) (5 * τ_box / 4)), O_loc t ht := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    rw [mem_singleton_iff] at hy; subst hy
    have ht' : t ∈ Icc (-τ_box / 4) (5 * τ_box / 4) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine mem_iUnion₂.2 ⟨t, ht',
      ⟨(hΘ₀_cinf.contDiffAt (hW_Θ_open.mem_nhds
        (hstrip_sub_W ⟨ht', mem_ball_self hr_K_pos⟩))).mem_toOpenPartialHomeomorph_source
        (hE_t_deriv t ht') (by simp),
       hstrip_sub_W ⟨ht', mem_ball_self hr_K_pos⟩⟩, ?_⟩
    have h1 : ((E_t t ht').symm : E' →L[ℝ] ℝ × E_perp).comp
        (fderiv ℝ Θ₀ (t, (0 : E_perp))) = 1 := by
      rw [(hE_t_deriv t ht').fderiv]
      ext p <;> simp
    change ‖(1 : (ℝ × E_perp) →L[ℝ] ℝ × E_perp) - _‖ < 1 / 2
    rw [h1, sub_self, norm_zero]; norm_num
  obtain ⟨U_t, V_y, _, hV_y_open, hIU, h0V, hUV_sub⟩ :=
    generalized_tube_lemma hI_comp isCompact_singleton
      (isOpen_iUnion fun t ↦ isOpen_iUnion fun ht ↦ hO_loc_open t ht) hcov
  obtain ⟨r_1, hr_1_pos, hr_1_sub⟩ := Metric.isOpen_iff.1 hV_y_open 0 (h0V rfl)
  have h_inj : ∃ r_inj > 0, r_inj < min r_1 r_K ∧
      InjOn Θ₀ (Icc (-τ_box / 8) (9 * τ_box / 8) ×ˢ closedBall (0 : E_perp) r_inj) := by
    by_contra! h_no
    let r_n : ℕ → ℝ := fun n ↦ min r_1 r_K / ((n : ℝ) + 2)
    have hr_n_pos : ∀ n, 0 < r_n n := fun n ↦ div_pos (lt_min hr_1_pos hr_K_pos) (by positivity)
    have hr_n_lt : ∀ n, r_n n < min r_1 r_K := fun n ↦
      div_lt_self (lt_min hr_1_pos hr_K_pos) (by linarith)
    have hpair : ∀ n, ∃ p q : ℝ × E_perp,
        p ∈ Icc (-τ_box / 8) (9 * τ_box / 8) ×ˢ closedBall (0 : E_perp) (r_n n) ∧
        q ∈ Icc (-τ_box / 8) (9 * τ_box / 8) ×ˢ closedBall (0 : E_perp) (r_n n) ∧
        Θ₀ p = Θ₀ q ∧ p ≠ q := by
      intro n
      have := h_no (r_n n) (hr_n_pos n) (hr_n_lt n)
      rw [InjOn] at this
      push Not at this
      rcases this with ⟨p, hp, q, hq, heq, hne⟩
      exact ⟨p, q, hp, hq, heq, hne⟩
    choose p_n q_n hp_n hq_n hΘ_eq hpq_ne using hpair
    have hp_in_0 : ∀ n, p_n n ∈ Icc (-τ_box / 8) (9 * τ_box / 8) ×ˢ
        closedBall (0 : E_perp) (r_n 0) := fun n ↦
      ⟨(hp_n n).1, closedBall_subset_closedBall (div_le_div_of_nonneg_left
        (lt_min hr_1_pos hr_K_pos).le (by norm_num) (by simp)) (hp_n n).2⟩
    have hq_in_0 : ∀ n, q_n n ∈ Icc (-τ_box / 8) (9 * τ_box / 8) ×ˢ
        closedBall (0 : E_perp) (r_n 0) := fun n ↦
      ⟨(hq_n n).1, closedBall_subset_closedBall (div_le_div_of_nonneg_left
        (lt_min hr_1_pos hr_K_pos).le (by norm_num) (by simp)) (hq_n n).2⟩
    have hcomp_prod : IsCompact ((Icc (-τ_box / 8) (9 * τ_box / 8) ×ˢ
        closedBall (0 : E_perp) (r_n 0)) ×ˢ
        (Icc (-τ_box / 8) (9 * τ_box / 8) ×ˢ closedBall (0 : E_perp) (r_n 0))) :=
      (hI_comp.prod (isCompact_closedBall 0 (r_n 0))).prod
        (hI_comp.prod (isCompact_closedBall 0 (r_n 0)))
    obtain ⟨⟨p_lim, q_lim⟩, _, φ_sub, hφ_strict, hφ_tend⟩ := hcomp_prod.tendsto_subseq
      (x := fun n ↦ (p_n n, q_n n)) (fun n ↦ ⟨hp_in_0 n, hq_in_0 n⟩)
    have hp_tend : Tendsto (fun k ↦ p_n (φ_sub k)) atTop (𝓝 p_lim) :=
      (continuous_fst.tendsto _).comp hφ_tend
    have hq_tend : Tendsto (fun k ↦ q_n (φ_sub k)) atTop (𝓝 q_lim) :=
      (continuous_snd.tendsto _).comp hφ_tend
    have hr_n_tend : Tendsto r_n atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hp_snd_0 : p_lim.2 = 0 := by
      have hnorm : Tendsto (fun k ↦ ‖(p_n (φ_sub k)).2‖) atTop (𝓝 ‖p_lim.2‖) :=
        (continuous_norm.comp continuous_snd).continuousAt.tendsto.comp hp_tend
      have hle : ∀ k, ‖(p_n (φ_sub k)).2‖ ≤ r_n (φ_sub k) := fun k ↦ by
        simpa [mem_closedBall, dist_zero_right] using (hp_n (φ_sub k)).2
      exact norm_le_zero_iff.1 (le_of_tendsto_of_tendsto hnorm
        (hr_n_tend.comp hφ_strict.tendsto_atTop) (Eventually.of_forall hle))
    have hq_snd_0 : q_lim.2 = 0 := by
      have hnorm : Tendsto (fun k ↦ ‖(q_n (φ_sub k)).2‖) atTop (𝓝 ‖q_lim.2‖) :=
        (continuous_norm.comp continuous_snd).continuousAt.tendsto.comp hq_tend
      have hle : ∀ k, ‖(q_n (φ_sub k)).2‖ ≤ r_n (φ_sub k) := fun k ↦ by
        simpa [mem_closedBall, dist_zero_right] using (hq_n (φ_sub k)).2
      exact norm_le_zero_iff.1 (le_of_tendsto_of_tendsto hnorm
        (hr_n_tend.comp hφ_strict.tendsto_atTop) (Eventually.of_forall hle))
    have hp_fst_mem : p_lim.1 ∈ Icc (-τ_box / 8) (9 * τ_box / 8) :=
      isClosed_Icc.mem_of_tendsto ((continuous_fst.tendsto _).comp hp_tend)
        (Eventually.of_forall fun k ↦ (hp_n (φ_sub k)).1)
    have hq_fst_mem : q_lim.1 ∈ Icc (-τ_box / 8) (9 * τ_box / 8) :=
      isClosed_Icc.mem_of_tendsto ((continuous_fst.tendsto _).comp hq_tend)
        (Eventually.of_forall fun k ↦ (hq_n (φ_sub k)).1)
    have hp_lim_eq : p_lim = (p_lim.1, (0 : E_perp)) := Prod.ext rfl hp_snd_0
    have hp_strip : p_lim ∈ Icc (-τ_box / 4) (5 * τ_box / 4) ×ˢ ball (0 : E_perp) r_K :=
      ⟨⟨by linarith [hp_fst_mem.1], by linarith [hp_fst_mem.2]⟩,
        by rw [hp_snd_0]; exact mem_ball_self hr_K_pos⟩
    have hq_strip : q_lim ∈ Icc (-τ_box / 4) (5 * τ_box / 4) ×ˢ ball (0 : E_perp) r_K :=
      ⟨⟨by linarith [hq_fst_mem.1], by linarith [hq_fst_mem.2]⟩,
        by rw [hq_snd_0]; exact mem_ball_self hr_K_pos⟩
    have hΘ_p_tend : Tendsto (fun k ↦ Θ₀ (p_n (φ_sub k))) atTop (𝓝 (Θ₀ p_lim)) :=
      (hΘ₀_cinf.continuousOn.continuousAt
        (hW_Θ_open.mem_nhds (hstrip_sub_W hp_strip))).tendsto.comp hp_tend
    have hΘ_q_tend : Tendsto (fun k ↦ Θ₀ (q_n (φ_sub k))) atTop (𝓝 (Θ₀ q_lim)) :=
      (hΘ₀_cinf.continuousOn.continuousAt
        (hW_Θ_open.mem_nhds (hstrip_sub_W hq_strip))).tendsto.comp hq_tend
    have hΘ_lim_eq : Θ₀ p_lim = Θ₀ q_lim :=
      tendsto_nhds_unique hΘ_p_tend (hΘ_q_tend.congr fun k ↦ (hΘ_eq (φ_sub k)).symm)
    have hφ_lim_eq : φ p_lim.1 p₀ = φ q_lim.1 p₀ := by
      have hp_esrc : φ p_lim.1 p₀ ∈ (e.extend I).source := by
        rw [e.extend_source]
        exact hLe (interior_subset (hstep p_lim.1 hp_strip.1 p₀ (interior_subset hp₀_K)))
      have hq_esrc : φ q_lim.1 p₀ ∈ (e.extend I).source := by
        rw [e.extend_source]
        exact hLe (interior_subset (hstep q_lim.1 hq_strip.1 p₀ (interior_subset hp₀_K)))
      have h1 : Θ₀ p_lim = e.extend I (φ p_lim.1 p₀) := by
        dsimp only [Θ₀, Ψ_fun]
        rw [hp_snd_0, map_zero, add_zero, hz₀_eq_symm]
      have h2 : Θ₀ q_lim = e.extend I (φ q_lim.1 p₀) := by
        dsimp only [Θ₀, Ψ_fun]
        rw [hq_snd_0, map_zero, add_zero, hz₀_eq_symm]
      rw [h1, h2] at hΘ_lim_eq
      have := congrArg (e.extend I).symm hΘ_lim_eq
      rwa [(e.extend I).left_inv hp_esrc, (e.extend I).left_inv hq_esrc] at this
    have ht_eq : p_lim.1 = q_lim.1 := by
      by_contra hne
      exact hnonper p_lim.1 hp_strip.1 q_lim.1 hq_strip.1 hne hφ_lim_eq
    have hpq_lim : p_lim = q_lim := Prod.ext ht_eq (hp_snd_0.trans hq_snd_0.symm)
    have h_src_nhds : (ψ_loc p_lim.1 hp_strip.1).source ∈ 𝓝 p_lim := by
      refine (ψ_loc p_lim.1 hp_strip.1).open_source.mem_nhds ?_
      have h_mem : (p_lim.1, (0 : E_perp)) ∈ (ψ_loc p_lim.1 hp_strip.1).source :=
        ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
      rwa [← hp_lim_eq] at h_mem
    have h_src_nhds' : (ψ_loc p_lim.1 hp_strip.1).source ∈ 𝓝 q_lim := hpq_lim ▸ h_src_nhds
    obtain ⟨k, hk_p, hk_q⟩ := ((hp_tend.eventually h_src_nhds).and
      (hq_tend.eventually h_src_nhds')).exists
    exact hpq_ne (φ_sub k) ((ψ_loc p_lim.1 hp_strip.1).injOn hk_p hk_q (hΘ_eq (φ_sub k)))
  obtain ⟨r_inj, hr_inj_pos, hr_inj_lt, hr_inj_on⟩ := h_inj
  -- Helper building an `OpenPartialHomeomorph` on `Ioo (-τ_box/8) (9τ_box/8) ×ˢ ball 0 r`
  -- for any `0 < r ≤ r_inj`
  have h_make_Φ : ∀ r : ℝ, 0 < r → r ≤ r_inj →
      ∃ Φ : OpenPartialHomeomorph (ℝ × E_perp) M,
        Φ.source = Ioo (-τ_box / 8) (9 * τ_box / 8) ×ˢ ball (0 : E_perp) r ∧
        (∀ q ∈ Φ.source, Φ q = Ψ_fun q) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × E_perp) I ∞ Φ Φ.source ∧
        ContMDiffOn I 𝓘(ℝ, ℝ × E_perp) ∞ Φ.symm Φ.target := by
    intro r hr hr_le
    let V_r : Set (ℝ × E_perp) := Ioo (-τ_box / 8) (9 * τ_box / 8) ×ˢ ball (0 : E_perp) r
    have hVr_open : IsOpen V_r := isOpen_Ioo.prod isOpen_ball
    have hVr_sub_strip : V_r ⊆
        Icc (-τ_box / 8) (9 * τ_box / 8) ×ˢ closedBall (0 : E_perp) r_inj :=
      Set.prod_mono Ioo_subset_Icc_self
        (ball_subset_closedBall.trans (closedBall_subset_closedBall hr_le))
    have hVr_sub_W : V_r ⊆ W_Θ := by
      refine Set.Subset.trans (Set.prod_mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith) (by linarith)))
        (ball_subset_ball (hr_le.trans_lt (hr_inj_lt.trans_le (min_le_right _ _))).le))
        hstrip_sub_W
    have hVr_sub_cov : V_r ⊆
        ⋃ (t : ℝ) (ht : t ∈ Icc (-τ_box / 4) (5 * τ_box / 4)), O_loc t ht := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      exact hUV_sub (mk_mem_prod (hIU ⟨ht.1.le, ht.2.le⟩)
        (hr_1_sub (ball_subset_ball
          (hr_le.trans_lt (hr_inj_lt.trans_le (min_le_left _ _))).le hy)))
    have hΨ_inj_r : InjOn Ψ_fun V_r := by
      intro p hp q hq hpq
      have hΘ_eq : Θ₀ p = Θ₀ q := by simp [Θ₀, hpq]
      exact hr_inj_on (hVr_sub_strip hp) (hVr_sub_strip hq) hΘ_eq
    have hΨ_cont_r : ContinuousOn Ψ_fun V_r :=
      (hΨ_m_cd.mono (fun _ hq ↦ (hVr_sub_W hq).1)).continuousOn
    have hΘ₀_open_r :
        ∀ U : Set (ℝ × E_perp), U ⊆ V_r → IsOpen U → IsOpen (Θ₀ '' U) := by
      intro U hU_sub hU_open
      rw [isOpen_iff_forall_mem_open]
      rintro z ⟨q, hqU, rfl⟩
      obtain ⟨t, ht, hqO⟩ := mem_iUnion₂.1 (hVr_sub_cov (hU_sub hqU))
      let W_q : Set (ℝ × E_perp) := U ∩ (ψ_loc t ht).source
      have hW_q_open : IsOpen W_q := hU_open.inter (ψ_loc t ht).open_source
      have hW_q_sub : W_q ⊆ (ψ_loc t ht).source := inter_subset_right
      have himg_open : IsOpen ((ψ_loc t ht) '' W_q) :=
        (ψ_loc t ht).isOpen_image_of_subset_source hW_q_open hW_q_sub
      have himg_eq : (ψ_loc t ht) '' W_q = Θ₀ '' W_q := by ext w; simp [ψ_loc]
      rw [himg_eq] at himg_open
      exact ⟨Θ₀ '' W_q, Set.image_mono inter_subset_left, himg_open,
        ⟨q, ⟨hqU, hqO.1.1⟩, rfl⟩⟩
    have hΨ_open_r : IsOpenMap (V_r.domRestrict Ψ_fun) := by
      intro U hU_open
      let U' : Set (ℝ × E_perp) := Subtype.val '' U
      have hU'_open : IsOpen U' := hVr_open.isOpenMap_subtype_val U hU_open
      have hU'_sub : U' ⊆ V_r := Subtype.coe_image_subset V_r U
      have h_eq_img : (V_r.domRestrict Ψ_fun) '' U = Ψ_fun '' U' := by
        ext x; simp [U', Set.domRestrict]
      rw [h_eq_img]
      have hΘ_open := hΘ₀_open_r U' hU'_sub hU'_open
      have hΘ_sub_tgt : Θ₀ '' U' ⊆ (e.extend I).target := by
        rintro _ ⟨q, hqU, rfl⟩
        exact (e.extend I).map_source (by rw [e.extend_source]; exact (hVr_sub_W (hU'_sub hqU)).2)
      have hΨ_img_eq : Ψ_fun '' U' = e.source ∩ (e.extend I) ⁻¹' (Θ₀ '' U') := by
        ext x; constructor
        · rintro ⟨q, hqU, rfl⟩
          exact ⟨(hVr_sub_W (hU'_sub hqU)).2, ⟨q, hqU, rfl⟩⟩
        · rintro ⟨hx_src, ⟨q, hqU, hq_eq⟩⟩
          have hq_src : Ψ_fun q ∈ (e.extend I).source := by
            rw [e.extend_source]; exact (hVr_sub_W (hU'_sub hqU)).2
          have hx_ext : x ∈ (e.extend I).source := by rwa [e.extend_source]
          have hx_eq : Ψ_fun q = x := by
            have := congrArg (e.extend I).symm hq_eq
            rwa [(e.extend I).left_inv hq_src, (e.extend I).left_inv hx_ext] at this
          exact ⟨q, hqU, hx_eq⟩
      rw [hΨ_img_eq]
      exact hcont_ext.isOpen_inter_preimage e.open_source hΘ_open
    let pe := hΨ_inj_r.toPartialEquiv Ψ_fun V_r
    let Φ := OpenPartialHomeomorph.ofContinuousOpenRestrict pe
      (by change ContinuousOn Ψ_fun V_r; exact hΨ_cont_r)
      (by change IsOpenMap (V_r.domRestrict Ψ_fun); exact hΨ_open_r) hVr_open
    refine ⟨Φ, rfl, fun q _ ↦ rfl, ?_, ?_⟩
    · have h_sub_tgt : Φ.source ⊆ {q : ℝ × E_perp | z₀ + Q q.2 ∈ (e.extend I).target} :=
        fun q hq ↦ (hVr_sub_W hq).1
      exact (hΨ_m_cd.mono h_sub_tgt).congr fun q _ ↦ rfl
    · intro x hx
      let q := Φ.symm x
      have hqV : q ∈ V_r := Φ.map_target hx
      have hqx : Φ q = x := Φ.right_inv hx
      have hq_esrc : x ∈ e.source := hqx ▸ (hVr_sub_W hqV).2
      obtain ⟨t, ht, hqO⟩ := mem_iUnion₂.1 (hVr_sub_cov hqV)
      let A_q := ((E_t t ht).symm : E' →L[ℝ] ℝ × E_perp).comp (fderiv ℝ Θ₀ q)
      have h_unit_A : IsUnit A_q := by
        have heq : A_q = 1 - (1 - A_q) := by abel
        rw [heq]
        exact isUnit_one_sub_of_norm_lt_one (lt_trans hqO.2 (by norm_num))
      obtain ⟨u_q, hu_q⟩ := h_unit_A
      let E_q : (ℝ × E_perp) ≃L[ℝ] E' :=
        { toLinearEquiv :=
            { toFun := fderiv ℝ Θ₀ q
              map_add' := map_add _
              map_smul' := map_smul _
              invFun := u_q.inv.comp ((E_t t ht).symm : E' →L[ℝ] ℝ × E_perp)
              left_inv := fun v ↦ by
                have h1 : (u_q.inv * A_q) v = v := by rw [← hu_q]; simp
                simpa [A_q] using h1
              right_inv := fun w ↦ by
                have hA_inv : ((E_t t ht).symm : E' →L[ℝ] ℝ × E_perp)
                    ((fderiv ℝ Θ₀ q)
                      (u_q.inv (((E_t t ht).symm : E' →L[ℝ] ℝ × E_perp) w))) =
                    ((E_t t ht).symm : E' →L[ℝ] ℝ × E_perp) w := by
                  have h1 : (A_q * u_q.inv) (((E_t t ht).symm : E' →L[ℝ] ℝ × E_perp) w) =
                      ((E_t t ht).symm : E' →L[ℝ] ℝ × E_perp) w := by
                    rw [← hu_q]; simp
                  simpa [A_q] using h1
                exact (E_t t ht).symm.injective hA_inv }
          continuous_toFun := (fderiv ℝ Θ₀ q).continuous
          continuous_invFun :=
            (u_q.inv.comp ((E_t t ht).symm : E' →L[ℝ] ℝ × E_perp)).continuous }
      have hΘ_q_cd : ContDiffAt ℝ ∞ Θ₀ q :=
        hΘ₀_cinf.contDiffAt (hW_Θ_open.mem_nhds (hVr_sub_W hqV))
      have hΘ_q_fd : HasFDerivAt Θ₀ (E_q : (ℝ × E_perp) →L[ℝ] E') q := by
        have hdiff : DifferentiableAt ℝ Θ₀ q :=
          (hΘ_q_cd.of_le (by simp)).differentiableAt one_ne_zero
        exact hdiff.hasFDerivAt
      let ψ_q := hΘ_q_cd.toOpenPartialHomeomorph Θ₀ hΘ_q_fd (by simp)
      have h_ev_symm : Φ.symm =ᶠ[𝓝 x] (ψ_q.symm ∘ e.extend I) := by
        let W_q := V_r ∩ ψ_q.source
        have hW_q_open : IsOpen W_q := hVr_open.inter ψ_q.open_source
        have hW_q_sub : W_q ⊆ Φ.source := inter_subset_left
        have h_nbhd : Φ '' W_q ∈ 𝓝 x := by
          refine (Φ.isOpen_image_of_subset_source hW_q_open hW_q_sub).mem_nhds ?_
          exact ⟨q, ⟨hqV, ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _⟩, hqx⟩
        filter_upwards [h_nbhd] with y hy
        obtain ⟨q', ⟨hq'V, hq'ψ⟩, rfl⟩ := hy
        rw [Φ.left_inv hq'V]
        have h_ext_eq : e.extend I (Φ q') = ψ_q q' := rfl
        rw [Function.comp_apply, h_ext_eq, ψ_q.left_inv hq'ψ]
      have h_ext_m : ContMDiffAt I 𝓘(ℝ, E') ∞ (e.extend I) x :=
        ((e.contMDiffOn_extend (I := I) he) x hq_esrc).contMDiffAt
          (e.open_source.mem_nhds hq_esrc)
      have h_loc_inv :
          ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, ℝ × E_perp) ∞ ψ_q.symm (e.extend I x) := by
        have h_cd := hΘ_q_cd.to_localInverse hΘ_q_fd (by simp)
        have h_ev_inv :
            ψ_q.symm =ᶠ[𝓝 (Θ₀ q)] hΘ_q_cd.localInverse hΘ_q_fd (by simp) := by
          filter_upwards with w; rfl
        have h_eq_z : e.extend I x = Θ₀ q := by rw [← hqx]; rfl
        rw [h_eq_z]
        exact (h_cd.congr_of_eventuallyEq h_ev_inv).contMDiffAt
      exact ((h_loc_inv.comp x h_ext_m).congr_of_eventuallyEq h_ev_symm).contMDiffWithinAt
  -- Shrink `r_UL` and `r_inv` and pick `R_box := min (r_inj / 2) (min r_UL r_inv)`
  have hΨ_sub_UL : ∃ r_UL > 0, r_UL ≤ r_inj ∧
      Ψ_fun '' (Icc (-τ_box / 16) (17 * τ_box / 16) ×ˢ closedBall (0 : E_perp) r_UL) ⊆
        U_arc ∩ interior L := by
    have hV_sub_W' : Ioo (-τ_box / 8) (9 * τ_box / 8) ×ˢ ball (0 : E_perp) r_inj ⊆ W_Θ :=
      Set.Subset.trans (Set.prod_mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith) (by linarith)))
        (ball_subset_ball (hr_inj_lt.trans_le (min_le_right _ _)).le)) hstrip_sub_W
    have hΨ_cont' : ContinuousOn Ψ_fun
        (Ioo (-τ_box / 8) (9 * τ_box / 8) ×ˢ ball (0 : E_perp) r_inj) :=
      (hΨ_m_cd.mono (fun _ hq ↦ (hV_sub_W' hq).1)).continuousOn
    have h_open_pre : IsOpen ((Ioo (-τ_box / 8) (9 * τ_box / 8) ×ˢ ball (0 : E_perp) r_inj) ∩
        Ψ_fun ⁻¹' (U_arc ∩ interior L)) :=
      hΨ_cont'.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_ball) (hU_open.inter isOpen_interior)
    have h_sub_0 : Icc (-τ_box / 16) (17 * τ_box / 16) ×ˢ ({(0 : E_perp)} : Set E_perp) ⊆
        (Ioo (-τ_box / 8) (9 * τ_box / 8) ×ˢ ball (0 : E_perp) r_inj) ∩
          Ψ_fun ⁻¹' (U_arc ∩ interior L) := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      rw [mem_singleton_iff] at hy; subst hy
      have ht' : t ∈ Icc (-τ_box / 4) (5 * τ_box / 4) :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_ball_self hr_inj_pos⟩, ?_⟩
      change Ψ_fun (t, (0 : E_perp)) ∈ U_arc ∩ interior L
      have hψ0 : Ψ_fun (t, (0 : E_perp)) = φ t p₀ := by
        dsimp only [Ψ_fun]
        rw [map_zero, add_zero, hz₀_eq_symm]
      rw [hψ0]
      exact ⟨harc_sub t ht', hstep t ht' p₀ (interior_subset hp₀_K)⟩
    obtain ⟨_, V_UL, _, hV_UL_open, hI_UL, h0_UL, hUV_UL⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton h_open_pre h_sub_0
    obtain ⟨r_UL, hr_UL_pos, hr_UL_sub⟩ := Metric.isOpen_iff.1 hV_UL_open 0 (h0_UL rfl)
    refine ⟨min (r_UL / 2) r_inj, lt_min (half_pos hr_UL_pos) hr_inj_pos, min_le_right _ _, ?_⟩
    rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    have hy_V : y ∈ V_UL := hr_UL_sub (closedBall_subset_ball
      ((min_le_left _ _).trans_lt (half_lt_self hr_UL_pos)) hy)
    exact (hUV_UL (mk_mem_prod (hI_UL ht) hy_V)).2
  obtain ⟨r_UL, hr_UL_pos, _, hr_UL_sub⟩ := hΨ_sub_UL
  -- Construct `Φ_big` on `r_inj` to bound
  -- `‖snd ∘ fderiv (Φ_big.symm ∘ (e.extend I).symm)‖` near `y = 0`
  obtain ⟨Φ_big, hΦ_big_src, hΦ_big_eq, hΦ_big_cd, hΦ_big_inv_cd⟩ :=
    h_make_Φ r_inj hr_inj_pos le_rfl
  have h_inv_y_tube : ∃ r_inv > 0, r_inv ≤ r_inj ∧
      ∀ q ∈ Icc (τ_box / 4) (3 * τ_box / 4) ×ˢ closedBall (0 : E_perp) r_inv,
        ‖(ContinuousLinearMap.snd ℝ ℝ E_perp).comp
          (fderiv ℝ (fun z : E' ↦ Φ_big.symm ((e.extend I).symm z))
            (e.extend I (Φ_big q)))‖ ≤ B_φ_inv + 1 := by
    let Θ_big : OpenPartialHomeomorph (ℝ × E_perp) E' :=
      Φ_big.trans (e.transHomeomorph I.toHomeomorph)
    have hΘ_big_src : Θ_big.source = Φ_big.source := by
      ext q; constructor
      · exact fun hq ↦ hq.1
      · intro hq
        have hq_src : q ∈ Φ_big.source := hq
        refine ⟨hq_src, ?_⟩
        rw [hΦ_big_src] at hq
        have hq' : q ∈ Icc (-τ_box / 4) (5 * τ_box / 4) ×ˢ ball (0 : E_perp) r_K :=
          ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
            ball_subset_ball (hr_inj_lt.trans_le (min_le_right _ _)).le hq.2⟩
        simpa [ModelWithCorners.toHomeomorph_apply, hΦ_big_eq q hq_src] using
          (hstrip_sub_W hq').2
    have hΘ_big_eq : ∀ q ∈ Φ_big.source, Θ_big q = Θ₀ q := fun q hq ↦ by
      simp [Θ_big, ModelWithCorners.toHomeomorph_apply, hΦ_big_eq q hq, Θ₀]
    have hΘ_big_symm_eq : ∀ w ∈ Θ_big.target,
        Θ_big.symm w = Φ_big.symm ((e.extend I).symm w) := fun w _ ↦ by
      simp [Θ_big, ModelWithCorners.toHomeomorph_symm_apply]
    have hΘ_big_inv_cd : ContDiffOn ℝ 2 Θ_big.symm Θ_big.target := by
      rw [← contMDiffOn_iff_contDiffOn]
      have h_tgt :
          Θ_big.target = (e.extend I).target ∩ (e.extend I).symm ⁻¹' Φ_big.target := by
        ext w; simp [Θ_big, I.range_eq_univ, ModelWithCorners.toHomeomorph_symm_apply]
      have h_ext_inv : ContMDiffOn 𝓘(ℝ, E') I 2 (e.extend I).symm (e.extend I).target := by
        rw [extend_target_eq_image_fa I e]
        exact (contMDiffOn_extend_symm he).of_le (by simp)
      rw [h_tgt]
      exact ((hΦ_big_inv_cd.of_le (by simp)).comp (h_ext_inv.mono inter_subset_left)
        fun w hw ↦ hw.2).congr fun w _ ↦ by simp [Θ_big]
    have h_inv_cont_on : ContinuousOn (fun q : ℝ × E_perp ↦
        ‖(ContinuousLinearMap.snd ℝ ℝ E_perp).comp
          (fderiv ℝ (fun z : E' ↦ Φ_big.symm ((e.extend I).symm z))
            (e.extend I (Φ_big q)))‖) Φ_big.source := by
      have heq : ∀ q ∈ Φ_big.source,
          fderiv ℝ (fun z : E' ↦ Φ_big.symm ((e.extend I).symm z)) (e.extend I (Φ_big q)) =
          fderiv ℝ Θ_big.symm (Θ_big q) := fun q hq ↦ by
        have hqt : Θ_big q ∈ Θ_big.target := Θ_big.map_source (hΘ_big_src ▸ hq)
        have hev : (fun z : E' ↦ Φ_big.symm ((e.extend I).symm z)) =ᶠ[𝓝 (Θ_big q)]
            Θ_big.symm := by
          filter_upwards [Θ_big.open_target.mem_nhds hqt] with w hw
          exact (hΘ_big_symm_eq w hw).symm
        simpa [Θ_big, ModelWithCorners.toHomeomorph_apply] using hev.fderiv_eq
      have h1 : ContinuousOn (fun q : ℝ × E_perp ↦
          ‖(ContinuousLinearMap.snd ℝ ℝ E_perp).comp (fderiv ℝ Θ_big.symm (Θ_big q))‖)
          Φ_big.source := by
        have hfd_cont : ContinuousOn (fderiv ℝ Θ_big.symm) Θ_big.target :=
          hΘ_big_inv_cd.continuousOn_fderiv_of_isOpen Θ_big.open_target (by norm_cast)
        have hpost : Continuous fun A : E' →L[ℝ] ℝ × E_perp ↦
            ‖(ContinuousLinearMap.snd ℝ ℝ E_perp).comp A‖ :=
          ((ContinuousLinearMap.compL ℝ E' (ℝ × E_perp) E_perp
            (ContinuousLinearMap.snd ℝ ℝ E_perp)).continuous).norm
        exact hpost.comp_continuousOn
          (hfd_cont.comp (Θ_big.continuousOn.mono (hΘ_big_src ▸ Subset.rfl))
            fun q hq ↦ Θ_big.map_source (hΘ_big_src ▸ hq))
      refine h1.congr fun q hq ↦ ?_
      rw [heq q hq]
    have h_open_inv : IsOpen (Φ_big.source ∩ {q : ℝ × E_perp |
        ‖(ContinuousLinearMap.snd ℝ ℝ E_perp).comp
          (fderiv ℝ (fun z : E' ↦ Φ_big.symm ((e.extend I).symm z))
            (e.extend I (Φ_big q)))‖ < B_φ_inv + 1}) :=
      h_inv_cont_on.isOpen_inter_preimage Φ_big.open_source isOpen_Iio
    have h_sub_0 : Icc (τ_box / 4) (3 * τ_box / 4) ×ˢ ({(0 : E_perp)} : Set E_perp) ⊆
        Φ_big.source ∩ {q : ℝ × E_perp |
          ‖(ContinuousLinearMap.snd ℝ ℝ E_perp).comp
            (fderiv ℝ (fun z : E' ↦ Φ_big.symm ((e.extend I).symm z))
              (e.extend I (Φ_big q)))‖ < B_φ_inv + 1} := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      rw [mem_singleton_iff] at hy; subst hy
      have ht_src : (t, (0 : E_perp)) ∈ Φ_big.source := by
        rw [hΦ_big_src]
        exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_ball_self hr_inj_pos⟩
      have ht' : t ∈ Icc (-τ_box / 4) (5 * τ_box / 4) :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨ht_src, ?_⟩
      change ‖(ContinuousLinearMap.snd ℝ ℝ E_perp).comp
        (fderiv ℝ (fun z : E' ↦ Φ_big.symm ((e.extend I).symm z))
          (e.extend I (Φ_big (t, (0 : E_perp)))))‖ < B_φ_inv + 1
      have hqt : Θ_big (t, (0 : E_perp)) ∈ Θ_big.target :=
        Θ_big.map_source (hΘ_big_src ▸ ht_src)
      have hev_comp :
          (fun z : E' ↦ Φ_big.symm ((e.extend I).symm z)) ∘ Θ_big =ᶠ[𝓝 (t, (0 : E_perp))]
          id := by
        filter_upwards [Θ_big.open_source.mem_nhds (hΘ_big_src ▸ ht_src)] with q hq
        simp only [Function.comp_apply, id_eq]
        rw [← hΘ_big_symm_eq (Θ_big q) (Θ_big.map_source hq), Θ_big.left_inv hq]
      have h_diff_inv : DifferentiableAt ℝ (fun z : E' ↦ Φ_big.symm ((e.extend I).symm z))
          (Θ_big (t, (0 : E_perp))) := by
        have hev :
            (fun z : E' ↦ Φ_big.symm ((e.extend I).symm z)) =ᶠ[𝓝 (Θ_big (t, (0 : E_perp)))]
            Θ_big.symm := by
          filter_upwards [Θ_big.open_target.mem_nhds hqt] with w hw
          exact (hΘ_big_symm_eq w hw).symm
        exact (((hΘ_big_inv_cd.differentiableOn (by decide) _ hqt).differentiableAt
          (Θ_big.open_target.mem_nhds hqt)).congr_of_eventuallyEq hev)
      have h_diff_fwd : DifferentiableAt ℝ Θ_big (t, (0 : E_perp)) := by
        have hev : Θ_big =ᶠ[𝓝 (t, (0 : E_perp))] Θ₀ := by
          filter_upwards [Φ_big.open_source.mem_nhds ht_src] with q hq
          exact hΘ_big_eq q hq
        exact ((hE_t_deriv t ht').differentiableAt.congr_of_eventuallyEq hev)
      have hcomp_deriv := h_diff_inv.hasFDerivAt.comp (t, (0 : E_perp)) h_diff_fwd.hasFDerivAt
      have hev_fderiv : fderiv ℝ ((fun z : E' ↦ Φ_big.symm ((e.extend I).symm z)) ∘ Θ_big)
          (t, (0 : E_perp)) = ContinuousLinearMap.id ℝ (ℝ × E_perp) := by
        have hid' : fderiv ℝ (fun x : ℝ × E_perp ↦ x) (t, (0 : E_perp)) =
            ContinuousLinearMap.id ℝ (ℝ × E_perp) := fderiv_fun_id
        rw [hev_comp.fderiv_eq]
        exact hid'
      have hΘ_fderiv :
          fderiv ℝ Θ_big (t, (0 : E_perp)) = (E_t t ht' : (ℝ × E_perp) →L[ℝ] E') := by
        have hev : Θ_big =ᶠ[𝓝 (t, (0 : E_perp))] Θ₀ := by
          filter_upwards [Φ_big.open_source.mem_nhds ht_src] with q hq
          exact hΘ_big_eq q hq
        rw [hev.fderiv_eq, (hE_t_deriv t ht').fderiv]
      have h_eq_inv : fderiv ℝ (fun z : E' ↦ Φ_big.symm ((e.extend I).symm z))
          (e.extend I (Φ_big (t, (0 : E_perp)))) =
          ((E_t t ht').symm : E' →L[ℝ] ℝ × E_perp) := by
        refine ContinuousLinearMap.ext fun w ↦ ?_
        have h_eq1 := congrArg (fun A : (ℝ × E_perp) →L[ℝ] ℝ × E_perp ↦
          A ((E_t t ht').symm w)) hcomp_deriv.fderiv
        rw [hev_fderiv] at h_eq1
        simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
          hΘ_fderiv, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply] at h_eq1
        simpa [Θ_big, ModelWithCorners.toHomeomorph_apply] using h_eq1.symm
      rw [h_eq_inv]
      exact (hE_t_inv_bd t ht').trans_lt (by linarith)
    obtain ⟨_, V_inv, _, hV_inv_open, hI_inv, h0_inv, hUV_inv⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton h_open_inv h_sub_0
    obtain ⟨r_inv, hr_inv_pos, hr_inv_sub⟩ := Metric.isOpen_iff.1 hV_inv_open 0 (h0_inv rfl)
    refine ⟨min (r_inv / 2) r_inj, lt_min (half_pos hr_inv_pos) hr_inj_pos,
      min_le_right _ _, ?_⟩
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    have hy_V : y ∈ V_inv := hr_inv_sub (closedBall_subset_ball
      ((min_le_left _ _).trans_lt (half_lt_self hr_inv_pos)) hy)
    exact le_of_lt (hUV_inv (mk_mem_prod (hI_inv ht) hy_V)).2
  obtain ⟨r_inv, hr_inv_pos, _, hr_inv_bd⟩ := h_inv_y_tube
  -- Final `R_box` and `Φ`
  let R_box : ℝ := min r_inj (min r_UL r_inv)
  have hR_box_pos : 0 < R_box := lt_min hr_inj_pos (lt_min hr_UL_pos hr_inv_pos)
  have hR_box_le_inj : R_box ≤ r_inj := min_le_left _ _
  have hR_box_half_UL : R_box / 2 ≤ r_UL :=
    (half_le_self hR_box_pos.le).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR_box_half_inv : R_box / 2 ≤ r_inv :=
    (half_le_self hR_box_pos.le).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Φ, hΦ_src, hΦ_eq, hΦ_cd, hΦ_inv_cd⟩ := h_make_Φ R_box hR_box_pos hR_box_le_inj
  have hΦ_sub_UL : Φ '' (Icc (-τ_box / 16) (17 * τ_box / 16) ×ˢ
      closedBall (0 : E_perp) (R_box / 2)) ⊆ U_arc ∩ interior L := by
    rintro _ ⟨q, hq, rfl⟩
    have hq_src : q ∈ Φ.source := by
      rw [hΦ_src]
      exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
        closedBall_subset_ball (half_lt_self hR_box_pos) hq.2⟩
    rw [hΦ_eq q hq_src]
    exact hr_UL_sub ⟨q, ⟨hq.1, closedBall_subset_closedBall hR_box_half_UL hq.2⟩, rfl⟩
  -- Derivative identity `mfderiv Φ q (1, 0) = f (Φ q)`
  have hΦ_vf : ∀ q ∈ Φ.source,
      mfderiv 𝓘(ℝ, ℝ × E_perp) I Φ q ((1 : ℝ), (0 : E_perp)) = f (Φ q) := by
    intro q hq
    have hq_V : q ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) ×ˢ ball (0 : E_perp) R_box := by
      rwa [← hΦ_src]
    have hq_y_K : (e.extend I).symm (z₀ + Q q.2) ∈ interior K ∧
        z₀ + Q q.2 ∈ (e.extend I).target :=
      h_img_in_K q.2 (by
        have : ‖q.2‖ < R_box := by simpa [mem_ball, dist_zero_right] using hq_V.2
        exact this.trans (hR_box_le_inj.trans_lt (hr_inj_lt.trans_le (min_le_right _ _))))
    have h_ev : (fun s : ℝ ↦ Φ (s, q.2)) =ᶠ[𝓝 q.1]
        fun s ↦ φ s ((e.extend I).symm (z₀ + Q q.2)) := by
      have h_nbhd : Ioo (-τ_box / 8) (9 * τ_box / 8) ∈ 𝓝 q.1 := isOpen_Ioo.mem_nhds hq_V.1
      filter_upwards [h_nbhd] with s hs
      exact hΦ_eq (s, q.2) (by rw [hΦ_src]; exact ⟨hs, hq_V.2⟩)
    have h_ic :
        HasMFDerivAt 𝓘(ℝ) I (fun s : ℝ ↦ φ s ((e.extend I).symm (z₀ + Q q.2))) q.1
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (f (φ q.1 ((e.extend I).symm (z₀ + Q q.2))))) :=
      TauCeti.isMIntegralCurve_globalFlow hf1 hfc _ q.1
    have h_line_mfd : HasMFDerivAt 𝓘(ℝ) I (fun s : ℝ ↦ Φ (s, q.2)) q.1
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f (Φ q))) := by
      have hΦq_eq : Φ q = φ q.1 ((e.extend I).symm (z₀ + Q q.2)) := hΦ_eq q hq
      have h_ic' :
          HasMFDerivAt 𝓘(ℝ) I (fun s : ℝ ↦ φ s ((e.extend I).symm (z₀ + Q q.2))) q.1
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f (Φ q))) := by
        rw [hΦq_eq]
        exact h_ic
      exact h_ic'.congr_of_eventuallyEq h_ev
    have hΦ_diff : MDifferentiableAt 𝓘(ℝ, ℝ × E_perp) I Φ q :=
      ((hΦ_cd q hq).mdifferentiableWithinAt (by positivity)).mdifferentiableAt
        (Φ.open_source.mem_nhds hq)
    have h_mk : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × E_perp) (fun s : ℝ ↦ (s, q.2)) q.1
        (ContinuousLinearMap.inl ℝ ℝ E_perp) := by
      simpa using ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)).hasMFDerivAt
    have h_comp := hΦ_diff.hasMFDerivAt.comp q.1 h_mk
    have h_eq_mfd := congrArg
      (fun A : TangentSpace 𝓘(ℝ) q.1 →L[ℝ] TangentSpace I (Φ q) ↦ A (1 : ℝ))
      (h_comp.mfderiv.symm.trans h_line_mfd.mfderiv)
    have h_lhs :
        (mfderiv 𝓘(ℝ, ℝ × E_perp) I Φ q ∘SL
          ContinuousLinearMap.inl ℝ ℝ E_perp) (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × E_perp) I Φ q ((1 : ℝ), (0 : E_perp)) := rfl
    have h_rhs : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f (Φ q))) (1 : ℝ) =
        f (Φ q) := by simp
    exact h_lhs.symm.trans (h_eq_mfd.trans h_rhs)
  -- Bounds `B_D, B_DD, B_inv` on compact `K_box`
  let K_box : Set (ℝ × E_perp) :=
    Icc (τ_box / 4) (3 * τ_box / 4) ×ˢ closedBall (0 : E_perp) (R_box / 2)
  have hK_box_comp : IsCompact K_box := isCompact_Icc.prod (isCompact_closedBall 0 (R_box / 2))
  have hK_box_sub : K_box ⊆ Φ.source := by
    intro q hq
    rw [hΦ_src]
    exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
      closedBall_subset_ball (half_lt_self hR_box_pos) hq.2⟩
  let Θ : OpenPartialHomeomorph (ℝ × E_perp) E' := Φ.trans (e.transHomeomorph I.toHomeomorph)
  have hK_box_Θ : K_box ⊆ Θ.source := by
    intro q hq
    change q ∈ Φ.source ∧ Φ q ∈ (e.transHomeomorph I.toHomeomorph).source
    refine ⟨hK_box_sub hq, ?_⟩
    have hq_UL : Φ q ∈ U_arc ∩ interior L := hΦ_sub_UL ⟨q,
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩, rfl⟩
    exact hLe (interior_subset hq_UL.2)
  have hΘ_c2 : ContDiffOn ℝ 2 Θ Θ.source := by
    rw [← contMDiffOn_iff_contDiffOn]
    have h_ext : ContMDiffOn I 𝓘(ℝ, E') 2 (e.extend I) e.source :=
      (e.contMDiffOn_extend (I := I) he).of_le (by simp)
    exact ((h_ext.comp ((hΦ_cd.of_le (by simp)).mono inter_subset_left)
      fun _ hq ↦ by simpa [e.extend_source] using hq.2)).congr fun q _ ↦ by
      simp [Θ, ModelWithCorners.toHomeomorph_apply]
  have hΘ_inv_c2 : ContDiffOn ℝ 2 Θ.symm Θ.target := by
    rw [← contMDiffOn_iff_contDiffOn]
    have h_tgt : Θ.target = (e.extend I).target ∩ (e.extend I).symm ⁻¹' Φ.target := by
      ext w; simp [Θ, I.range_eq_univ, ModelWithCorners.toHomeomorph_symm_apply]
    have h_ext_inv : ContMDiffOn 𝓘(ℝ, E') I 2 (e.extend I).symm (e.extend I).target := by
      rw [extend_target_eq_image_fa I e]
      exact (contMDiffOn_extend_symm he).of_le (by simp)
    rw [h_tgt]
    exact ((hΦ_inv_cd.of_le (by simp)).comp (h_ext_inv.mono inter_subset_left)
      fun w hw ↦ hw.2).congr fun w _ ↦ by simp [Θ]
  have hΘ_eq_fun : ∀ q, Θ q = e.extend I (Φ q) := fun q ↦ by
    simp [Θ, ModelWithCorners.toHomeomorph_apply]
  have hΘ_symm_eq_fun : ∀ w, Θ.symm w = Φ.symm ((e.extend I).symm w) := fun w ↦ by
    simp [Θ, ModelWithCorners.toHomeomorph_symm_apply]
  have h_eq1 : (fun p : ℝ × E_perp ↦ e.extend I (Φ p)) = Θ := funext hΘ_eq_fun
  have h_eq2 : (fun z : E' ↦ Φ.symm ((e.extend I).symm z)) = Θ.symm := funext hΘ_symm_eq_fun
  have hD_cont :
      ContinuousOn (fun q ↦
        ‖fderiv ℝ (fun p : ℝ × E_perp ↦ e.extend I (Φ p)) q‖) K_box := by
    rw [h_eq1]
    exact ((hΘ_c2.continuousOn_fderiv_of_isOpen Θ.open_source (by norm_cast)).mono hK_box_Θ).norm
  have hDD_cont : ContinuousOn (fun q ↦ ‖fderiv ℝ (fun z : E' ↦
      fderiv ℝ (fun p : ℝ × E_perp ↦ e.extend I (Φ p)) (Φ.symm ((e.extend I).symm z)))
      (e.extend I (Φ q))‖) K_box := by
    have h_comp_c1 : ContDiffOn ℝ 1 (fun z : E' ↦ fderiv ℝ Θ (Θ.symm z)) Θ.target :=
      (hΘ_c2.fderiv_of_isOpen Θ.open_source le_rfl).comp (hΘ_inv_c2.of_le (by norm_cast))
        fun _ hw ↦ Θ.map_target hw
    have h_fd_cont :
        ContinuousOn (fderiv ℝ (fun z : E' ↦ fderiv ℝ Θ (Θ.symm z))) Θ.target :=
      h_comp_c1.continuousOn_fderiv_of_isOpen Θ.open_target le_rfl
    have h_eq3 : (fun z : E' ↦ fderiv ℝ (fun p : ℝ × E_perp ↦ e.extend I (Φ p))
        (Φ.symm ((e.extend I).symm z))) = fun z : E' ↦ fderiv ℝ Θ (Θ.symm z) := by
      funext z
      simp only [h_eq1, hΘ_symm_eq_fun]
    have h_comp_cont : ContinuousOn
        (fun q ↦ fderiv ℝ (fun z : E' ↦ fderiv ℝ Θ (Θ.symm z)) (Θ q)) K_box :=
      h_fd_cont.comp (Θ.continuousOn.mono hK_box_Θ) fun q hq ↦ Θ.map_source (hK_box_Θ hq)
    exact ContinuousOn.congr
      (f := fun q ↦ ‖fderiv ℝ (fun z : E' ↦ fderiv ℝ Θ (Θ.symm z)) (Θ q)‖)
      h_comp_cont.norm fun q _ ↦ by dsimp only; rw [h_eq3, hΘ_eq_fun q]
  have hinv_cont : ContinuousOn
      (fun q ↦
        ‖fderiv ℝ (fun z : E' ↦ Φ.symm ((e.extend I).symm z))
          (e.extend I (Φ q))‖)
      K_box := by
    have h_fd_cont : ContinuousOn (fderiv ℝ Θ.symm) Θ.target :=
      hΘ_inv_c2.continuousOn_fderiv_of_isOpen Θ.open_target (by norm_cast)
    exact ((h_fd_cont.comp (Θ.continuousOn.mono hK_box_Θ)
      fun q hq ↦ Θ.map_source (hK_box_Θ hq)).norm).congr fun q _ ↦ by
      simp only [Function.comp_apply, hΘ_eq_fun, h_eq2]
  obtain ⟨B_D0, hB_D0⟩ := hK_box_comp.bddAbove_image hD_cont
  obtain ⟨B_DD0, hB_DD0⟩ := hK_box_comp.bddAbove_image hDD_cont
  obtain ⟨B_inv0, hB_inv0⟩ := hK_box_comp.bddAbove_image hinv_cont
  refine ⟨Q, Φ, R_box, max B_D0 0, max B_DD0 0, max B_inv0 0,
    hR_box_pos, le_max_right _ _, le_max_right _ _, le_max_right _ _, hΦ_src, hΦ_cd, hΦ_inv_cd,
    fun t ht y hy ↦ hΦ_eq (t, y) (by rw [hΦ_src]; exact ⟨ht, hy⟩),
    hΦ_vf, hΦ_sub_UL, fun q hq ↦ ?_⟩
  have hq_src : q ∈ Φ.source := hK_box_sub hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `‖fderiv ℝ (fun y ↦ e.extend I (Φ (q.1, y))) q.2‖ ≤ B_φ`
    have hq_V : q ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) ×ˢ ball (0 : E_perp) R_box := by
      rwa [← hΦ_src]
    have h_ev : (fun y : E_perp ↦ e.extend I (Φ (q.1, y))) =ᶠ[𝓝 q.2]
        fun y : E_perp ↦ F_flow q.1 (z₀ + Q y) := by
      filter_upwards [isOpen_ball.mem_nhds hq_V.2] with y hy
      rw [hΦ_eq (q.1, y) (by rw [hΦ_src]; exact ⟨hq_V.1, hy⟩)]
    have hy_norm : ‖q.2‖ < r_K :=
      (by simpa [mem_ball, dist_zero_right] using hq_V.2 : ‖q.2‖ < R_box).trans_le
        (hR_box_le_inj.trans_lt (hr_inj_lt.trans_le (min_le_right _ _))).le
    obtain ⟨hyK, hyt⟩ := h_img_in_K q.2 hy_norm
    have hqt' : q.1 ∈ Icc (-τ_box / 4) (5 * τ_box / 4) :=
      ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    have hF_diff : DifferentiableAt ℝ (F_flow q.1) (z₀ + Q q.2) := by
      have h_esrc : φ q.1 ((e.extend I).symm (z₀ + Q q.2)) ∈ e.source :=
        hLe (interior_subset (hstep q.1 hqt' _ (interior_subset hyK)))
      have hU_open' : IsOpen {z : E' | z ∈ (e.extend I).target ∧
          φ q.1 ((e.extend I).symm z) ∈ e.source} := by
        have h2 : ContinuousOn (fun z : E' ↦ φ q.1 ((e.extend I).symm z)) (e.extend I).target :=
          hφ_cont.comp_continuousOn (continuousOn_const.prodMk hcont_symm)
        exact h2.isOpen_inter_preimage (isOpen_extend_target_fa I e) e.open_source
      have hcd : ContDiffOn ℝ 1 (F_flow q.1)
          {z : E' | z ∈ (e.extend I).target ∧ φ q.1 ((e.extend I).symm z) ∈ e.source} := by
        rw [← contMDiffOn_iff_contDiffOn]
        have hφ_cd : ContMDiff I I 1 (fun x : M ↦ φ q.1 x) :=
          TauCeti.contMDiff_globalFlow_apply hfc le_rfl hf1 q.1
        have h_ext_inv : ContMDiffOn 𝓘(ℝ, E') I 1 (e.extend I).symm (e.extend I).target := by
          rw [extend_target_eq_image_fa I e]
          exact contMDiffOn_extend_symm he1
        exact (e.contMDiffOn_extend (I := I) he1).comp
          (hφ_cd.comp_contMDiffOn (h_ext_inv.mono fun _ hz ↦ hz.1)) fun _ hz ↦ hz.2
      exact (hcd.contDiffAt (hU_open'.mem_nhds ⟨hyt, h_esrc⟩)).differentiableAt one_ne_zero
    have h_aff : HasFDerivAt (fun y : E_perp ↦ z₀ + Q y) Q.toContinuousLinearMap q.2 :=
      Q.toContinuousLinearMap.hasFDerivAt.const_add z₀
    have h_comp_fd : fderiv ℝ (fun y : E_perp ↦ F_flow q.1 (z₀ + Q y)) q.2 =
        (fderiv ℝ (F_flow q.1) (z₀ + Q q.2)).comp Q.toContinuousLinearMap := by
      simpa only [Function.comp_def] using (hF_diff.hasFDerivAt.comp q.2 h_aff).fderiv
    rw [h_ev.fderiv_eq, h_comp_fd]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hz_in_K : z₀ + Q q.2 ∈ e.extend I '' K :=
      ⟨(e.extend I).symm (z₀ + Q q.2), interior_subset hyK, (e.extend I).right_inv hyt⟩
    have h_bd := (hB_bounds q.1 hqt' _ hz_in_K).1
    have hQ_op : ‖Q.toContinuousLinearMap‖ ≤ 1 := Q.norm_toContinuousLinearMap_le
    calc ‖fderiv ℝ (F_flow q.1) (z₀ + Q q.2)‖ * ‖Q.toContinuousLinearMap‖
        ≤ B_φ * 1 := mul_le_mul h_bd hQ_op (norm_nonneg _) hB_φ
      _ = B_φ := mul_one _
  · -- `‖snd ∘ fderiv (fun z ↦ Φ.symm ((e.extend I).symm z)) (e.extend I (Φ q))‖ ≤ ...`
    have h_big_src : q ∈ Φ_big.source := by
      rw [hΦ_big_src]
      exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
        closedBall_subset_ball ((half_lt_self hR_box_pos).trans_le hR_box_le_inj) hq.2⟩
    have hev_big : Φ.symm =ᶠ[𝓝 (Φ q)] Φ_big.symm := by
      filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hq_src)] with x hx
      have hx_q : Φ.symm x ∈ Φ.source := Φ.map_target hx
      have hx_big : Φ.symm x ∈ Φ_big.source := by
        rw [hΦ_big_src]; rw [hΦ_src] at hx_q
        exact ⟨hx_q.1, ball_subset_ball hR_box_le_inj hx_q.2⟩
      have h_eq_x : Φ_big (Φ.symm x) = x := by
        rw [hΦ_big_eq _ hx_big, ← hΦ_eq _ hx_q, Φ.right_inv hx]
      exact ((congrArg Φ_big.symm h_eq_x).symm.trans (Φ_big.left_inv hx_big)).symm
    have h_ext_cont : ContinuousAt (e.extend I).symm (e.extend I (Φ q)) :=
      hcont_symm.continuousAt ((isOpen_extend_target_fa I e).mem_nhds
        ((e.extend I).map_source (by rw [e.extend_source]; exact (hK_box_Θ hq).2)))
    have h_ext_symm_eq : (e.extend I).symm (e.extend I (Φ q)) = Φ q :=
      (e.extend I).left_inv (by rw [e.extend_source]; exact (hK_box_Θ hq).2)
    have hev_big' : ∀ᶠ y in 𝓝 ((e.extend I).symm (e.extend I (Φ q))),
        Φ.symm y = Φ_big.symm y := by
      rwa [h_ext_symm_eq]
    have hev_z : (fun z : E' ↦ Φ.symm ((e.extend I).symm z)) =ᶠ[𝓝 (e.extend I (Φ q))]
        fun z : E' ↦ Φ_big.symm ((e.extend I).symm z) :=
      h_ext_cont.tendsto.eventually hev_big'
    have hΦ_eq_big : Φ q = Φ_big q := (hΦ_eq q hq_src).trans (hΦ_big_eq q h_big_src).symm
    rw [hev_z.fderiv_eq, hΦ_eq_big]
    exact hr_inv_bd q ⟨hq.1, closedBall_subset_closedBall hR_box_half_inv hq.2⟩
  · exact (hB_D0 ⟨q, hq, rfl⟩).trans (le_max_left _ _)
  · exact (hB_DD0 ⟨q, hq, rfl⟩).trans (le_max_left _ _)
  · exact (hB_inv0 ⟨q, hq, rfl⟩).trans (le_max_left _ _)

end FlowboxArc

end Dynamics.ClosingLemma
