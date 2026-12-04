module

public import PaperLib.Geometry.StrebelDessinModuli.TetrahedralAtlas

import PaperLib.Geometry.StrebelDessinModuli.ComplexCompactness
import PaperLib.Geometry.StrebelDessinModuli.PoleDiskBounds
import PaperLib.Geometry.StrebelDessinModuli.RingEmbedRigidity
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.RiemannSurface.Degree

/-!
# Normal-Family Limit for Tetrahedral Strebel Surfaces

Establishes the Montel normal-family compactness theorem for the tetrahedral (`K₄`) family of
glued Strebel Riemann surfaces `GluedSurface (tetraGluedRibbon x)` (`x : openSimplex3`) and
Legendre four-pole quadratic differentials `fourPoleQuadDiff w μ`:

* `exists_biholomorph_gluedSurface_of_tendsto`: if `x n → x₀` in `openSimplex3`,
  `(w n, μ n) → (w₀, μ₀)` with `w₀ ∉ {0, 1}`, and `e n : GluedSurface (tetraGluedRibbon (x n)) ≃ₘ
  OnePoint ℂ` pulls back `fourPoleQuadDiff (w n) (μ n)` to `gluedStrebelDiff`, then there exists
  a limiting biholomorphism `e₀ : GluedSurface (tetraGluedRibbon x₀) ≃ₘ OnePoint ℂ` pulling back
  `fourPoleQuadDiff w₀ μ₀` to `gluedStrebelDiff (tetraGluedRibbon x₀)`.
-/

@[expose] public noncomputable section

open Complex Filter IsManifold Metric OnePoint Polynomial Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

open GluedSurface

section NormalFamilyLimit

private theorem mem_affineChart_source_iff {p : OnePoint ℂ} :
    p ∈ (affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source ↔ p ≠ (∞ : OnePoint ℂ) := by
  rw [OnePoint.affineChart_source]; rfl

private theorem mem_invChart_source_iff {p : OnePoint ℂ} :
    p ∈ (invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source ↔
      p ≠ ((0 : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.invChart_source]; rfl

/-- Pushforward of `gluedStrebelWitness (tetraGluedRibbon x)` to `OnePoint ℂ` along a
biholomorphism `e : GluedSurface (tetraGluedRibbon x) ≃ₘ OnePoint ℂ` pulling back
`fourPoleQuadDiff w μ`, together with its face-disk image formula. -/
private theorem exists_pushforwardFourPoleWitness (x : openSimplex3) {w μ : ℂ}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (e : GluedSurface (tetraGluedRibbon x) ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (he : (fourPoleQuadDiff w μ).pullback e = gluedStrebelDiff (tetraGluedRibbon x)) :
    ∃ W : StrebelWitness (fourPoleQuadDiff w μ) (fourPoleSet w) (fun _ ↦ 1),
      ∀ (f : tetrahedralRibbonGraph.Face) (p : fourPoleSet w),
        e (GluedSurface.polePoint (tetraGluedRibbon x) f) = p.1 →
        ∀ s : Set ℂ,
          W.φ p '' s = e '' ((gluedChart (tetraGluedRibbon x) (.face f)).symm '' s) := by
  let D := tetraGluedRibbon x
  have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := e.contMDiff.mdifferentiable (by simp)
  have hes_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := e.symm.contMDiff.mdifferentiable (by simp)
  have hq : (gluedStrebelDiff D).pullback e.symm = fourPoleQuadDiff w μ := by
    rw [← he, ← (fourPoleQuadDiff w μ).pullback_comp hes_md he_md,
      show (⇑e ∘ ⇑e.symm) = id from funext e.apply_symm_apply, QuadraticDifferential.pullback_id]
  have hP : (GluedSurface.polesFinset D).map e.symm.symm.toEquiv.toEmbedding = fourPoleSet w := by
    ext q
    simp only [Finset.mem_map, Diffeomorph.coe_toEquiv, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (poles_iff_pullback_fourPole D hw0 hw1 e he y).mpr hy
    · intro hp
      refine ⟨e.symm q, (poles_iff_pullback_fourPole D hw0 hw1 e he (e.symm q)).mp
        (by rwa [e.apply_symm_apply]), e.apply_symm_apply q⟩
  have hL : (GluedSurface.poleCircum D ∘ e.symm) = (fun _ ↦ (1 : ℝ)) := by
    funext q
    change GluedSurface.poleCircum D (e.symm q) = 1
    cases e.symm q with
    | face g _ _ => exact tetraGluedRibbon_facePerim x g
    | edge _ _ _ => rfl
    | vertex _ => rfl
  let W₀ := (GluedSurface.gluedStrebelWitness D).pullbackDiffeomorph e.symm
  have hW₀ : ∀ (f : tetrahedralRibbonGraph.Face)
      (p : (GluedSurface.polesFinset D).map e.symm.symm.toEquiv.toEmbedding),
      e (GluedSurface.polePoint D f) = p.1 →
      ∀ s : Set ℂ, W₀.φ p '' s = e '' ((gluedChart D (.face f)).symm '' s) := by
    intro f p hfp s
    have hmem : e.symm p.1 ∈ GluedSurface.polesFinset D := by
      rw [← hfp, e.symm_apply_apply]; exact (GluedSurface.mem_polesFinset_iff D).mpr ⟨f, rfl⟩
    have hf_eq : GluedSurface.faceOfPole D ⟨e.symm p.1, hmem⟩ = f := by
      apply GluedSurface.polePoint_injective D
      rw [GluedSurface.polePoint_faceOfPole D]
      change e.symm p.1 = GluedSurface.polePoint D f
      rw [← hfp, e.symm_apply_apply]
    have hφ : ∀ z : ℂ, W₀.φ p z = e ((gluedChart D (.face f)).symm z) := fun z ↦ by
      rw [StrebelWitness.pullbackDiffeomorph_φ (hp := hmem)]
      change e ((gluedChart D (.face (GluedSurface.faceOfPole D ⟨e.symm p.1, hmem⟩))).symm z) = _
      rw [hf_eq]
    ext u
    simp only [Set.mem_image, hφ]
    exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨(gluedChart D (.face f)).symm z, ⟨z, hz, rfl⟩, h⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨z, hz, h⟩⟩
  have hgoal : ∀ (q' : QuadraticDifferential (OnePoint ℂ)) (P' : Finset (OnePoint ℂ))
      (L' : OnePoint ℂ → ℝ) (W' : StrebelWitness q' P' L'),
      (∀ (f : tetrahedralRibbonGraph.Face) (p : P'),
        e (GluedSurface.polePoint D f) = p.1 →
        ∀ s : Set ℂ, W'.φ p '' s = e '' ((gluedChart D (.face f)).symm '' s)) →
      q' = fourPoleQuadDiff w μ → P' = fourPoleSet w → L' = (fun _ ↦ 1) →
      ∃ W : StrebelWitness (fourPoleQuadDiff w μ) (fourPoleSet w) (fun _ ↦ 1),
        ∀ (f : tetrahedralRibbonGraph.Face) (p : fourPoleSet w),
          e (GluedSurface.polePoint D f) = p.1 →
          ∀ s : Set ℂ, W.φ p '' s = e '' ((gluedChart D (.face f)).symm '' s) := by
    rintro _ _ _ W' hW' rfl rfl rfl; exact ⟨W', hW'⟩
  exact hgoal _ _ _ W₀ hW₀ hq hP hL

private theorem tetra_pullback_eq_of_limit
    {x'' : ℕ → openSimplex3} {x₀ : openSimplex3} {δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀) (hδ₀_flat : 2 * δ₀ ≤ (tetraGluedRibbon x₀).flatRad)
    (hsub_n : ∀ n idx,
      tetraChartDom x₀ δ₀ idx ⊆ (chartDom (tetraGluedRibbon (x'' n)) idx : Set ℂ))
    {w'' μ'' : ℕ → ℂ} {w₀ μ₀ : ℂ} (hw₀0 : w₀ ≠ 0) (hw₀1 : w₀ ≠ 1)
    (hw'' : Tendsto w'' atTop (𝓝 w₀)) (hμ'' : Tendsto μ'' atTop (𝓝 μ₀))
    (e'' : ∀ n, GluedSurface (tetraGluedRibbon (x'' n)) ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (he'' : ∀ n, (fourPoleQuadDiff (w'' n) (μ'' n)).pullback (e'' n) =
      gluedStrebelDiff (tetraGluedRibbon (x'' n)))
    {f_inf : tetrahedralRibbonGraph.Face} {tag₀ : tetrahedralRibbonGraph.Face → Fin 4}
    (hpole_val : ∀ n f,
      (tag₀ f = 0 → e'' n (GluedSurface.polePoint (tetraGluedRibbon (x'' n)) f) =
        (∞ : OnePoint ℂ)) ∧
      (tag₀ f = 1 → e'' n (GluedSurface.polePoint (tetraGluedRibbon (x'' n)) f) =
        ((0 : ℂ) : OnePoint ℂ)) ∧
      (tag₀ f = 2 → e'' n (GluedSurface.polePoint (tetraGluedRibbon (x'' n)) f) =
        ((1 : ℂ) : OnePoint ℂ)) ∧
      (tag₀ f = 3 → e'' n (GluedSurface.polePoint (tetraGluedRibbon (x'' n)) f) =
        (w'' n : OnePoint ℂ)))
    (hf_inf_eq : ∀ n, e'' n (GluedSurface.polePoint (tetraGluedRibbon (x'' n)) f_inf) =
      (∞ : OnePoint ℂ))
    (havoid : ∀ idx n, ∀ z ∈ tetraChartDom x₀ δ₀ idx,
      idx ≠ .face f_inf →
        e'' n ((gluedChart (tetraGluedRibbon (x'' n)) idx).symm z) ≠ (∞ : OnePoint ℂ))
    {F : GluedChartIdx tetrahedralRibbonGraph → ℕ → ℂ → ℂ}
    {G : GluedChartIdx tetrahedralRibbonGraph → ℂ → ℂ}
    (hF_inf : ∀ n z, F (.face f_inf) n z =
      invChart (e'' n ((gluedChart (tetraGluedRibbon (x'' n)) (.face f_inf)).symm z)))
    (hF_ne : ∀ idx n z, idx ≠ .face f_inf → F idx n z =
      affineChart (e'' n ((gluedChart (tetraGluedRibbon (x'' n)) idx).symm z)))
    (hF_diff : ∀ idx n, DifferentiableOn ℂ (F idx n) (tetraChartDom x₀ δ₀ idx))
    (hG_diff : ∀ idx, DifferentiableOn ℂ (G idx) (tetraChartDom x₀ δ₀ idx))
    (hG_tend : ∀ idx, TendstoLocallyUniformlyOn (F idx) (G idx) atTop (tetraChartDom x₀ δ₀ idx))
    (e₀ : GluedSurface (tetraGluedRibbon x₀) ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (he₀_chart_inf : ∀ z ∈ tetraChartDom x₀ δ₀ (.face f_inf),
      e₀ ((gluedChart (tetraGluedRibbon x₀) (.face f_inf)).symm z) =
        invChart.symm (G (.face f_inf) z))
    (he₀_chart_ne : ∀ idx, idx ≠ .face f_inf → ∀ z ∈ tetraChartDom x₀ δ₀ idx,
      e₀ ((gluedChart (tetraGluedRibbon x₀) idx).symm z) = (G idx z : OnePoint ℂ))
    (he₀_pole_inf : e₀ (GluedSurface.polePoint (tetraGluedRibbon x₀) f_inf) = (∞ : OnePoint ℂ)) :
    (fourPoleQuadDiff w₀ μ₀).pullback e₀ = gluedStrebelDiff (tetraGluedRibbon x₀) := by
  classical
  let D₀ := tetraGluedRibbon x₀
  let Dn : ℕ → GluedRibbon := fun n ↦ tetraGluedRibbon (x'' n)
  have hsub₀ := tetraChartDom_subset_chartDom hδ₀_pos hδ₀_flat
  have he₀_pole_mem : ∀ f : tetrahedralRibbonGraph.Face,
      e₀ (GluedSurface.polePoint D₀ f) ∈ fourPoleSet w₀ := by
    intro f
    by_cases hf : f = f_inf
    · subst f; rw [he₀_pole_inf]; simp
    · have h0_dom : (0 : ℂ) ∈ tetraChartDom x₀ δ₀ (.face f) := Metric.mem_ball_self zero_lt_one
      have hsymm : (gluedChart D₀ (.face f)).symm 0 = GluedSurface.polePoint D₀ f := by
        rw [GluedSurface.gluedChart_symm_apply D₀ (.face f) h0_dom]; rfl
      have hne_idx :
          (GluedChartIdx.face f : GluedChartIdx tetrahedralRibbonGraph) ≠ .face f_inf :=
        fun h ↦ hf (GluedChartIdx.face.inj h)
      rw [← hsymm, he₀_chart_ne (.face f) hne_idx 0 h0_dom]
      have ht0 := (hG_tend (.face f)).tendsto_at h0_dom
      have hF0 : ∀ n, F (.face f) n 0 =
          affineChart (e'' n (GluedSurface.polePoint (Dn n) f)) := fun n ↦ by
        rw [hF_ne (.face f) n 0 hne_idx,
          GluedSurface.gluedChart_symm_apply (Dn n) (.face f) h0_dom]
        rfl
      simp_rw [hF0] at ht0
      have htag_ne0 : tag₀ f ≠ 0 := fun h0 ↦ by
        have := (hpole_val 0 f).1 h0
        rw [← hf_inf_eq 0] at this
        exact hf (GluedSurface.polePoint_injective (Dn 0) ((e'' 0).injective this))
      generalize htf : tag₀ f = c; fin_cases c
      · exact absurd htf htag_ne0
      · have hconst : ∀ n, affineChart (e'' n (GluedSurface.polePoint (Dn n) f)) = 0 := fun n ↦ by
          rw [(hpole_val n f).2.1 htf, OnePoint.affineChart_coe]
        simp_rw [hconst] at ht0; rw [tendsto_nhds_unique ht0 tendsto_const_nhds]; simp
      · have hconst : ∀ n, affineChart (e'' n (GluedSurface.polePoint (Dn n) f)) = 1 := fun n ↦ by
          rw [(hpole_val n f).2.2.1 htf, OnePoint.affineChart_coe]
        simp_rw [hconst] at ht0; rw [tendsto_nhds_unique ht0 tendsto_const_nhds]; simp
      · have hvalw : ∀ n, affineChart (e'' n (GluedSurface.polePoint (Dn n) f)) = w'' n :=
          fun n ↦ by rw [(hpole_val n f).2.2.2 htf, OnePoint.affineChart_coe]
        simp_rw [hvalw] at ht0; rw [tendsto_nhds_unique ht0 hw'']; simp
  have he₀_pole_iff : ∀ p : GluedSurface D₀,
      e₀ p ∈ fourPoleSet w₀ ↔ p ∈ GluedSurface.polesFinset D₀ := by
    intro p; refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · have hsub : (GluedSurface.polesFinset D₀).image e₀ ⊆ fourPoleSet w₀ := by
        intro q hq
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨f, rfl⟩ := (GluedSurface.mem_polesFinset_iff D₀).mp hy; exact he₀_pole_mem f
      have hcard : ((GluedSurface.polesFinset D₀).image e₀).card = (fourPoleSet w₀).card := by
        rw [Finset.card_image_of_injective _ (show Function.Injective (⇑e₀) from e₀.injective),
          GluedSurface.card_polesFinset, tetraGluedRibbon_G, faceCount_tetrahedralRibbonGraph,
          card_fourPoleSet hw₀0 hw₀1]
      rw [← Finset.eq_of_subset_of_card_le hsub hcard.ge] at hp
      obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp hp; exact e₀.injective hye ▸ hy
    · obtain ⟨f, rfl⟩ := (GluedSurface.mem_polesFinset_iff D₀).mp hp; exact he₀_pole_mem f
  funext p
  by_cases hpole : p ∈ GluedSurface.polesFinset D₀
  · obtain ⟨f, rfl⟩ := (GluedSurface.mem_polesFinset_iff D₀).mp hpole
    have h1 : ((fourPoleQuadDiff w₀ μ₀).pullback e₀) (GluedSurface.polePoint D₀ f) = 0 :=
      ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp only [QuadraticDifferential.pullback_apply,
          fourPoleQuadDiff_apply_eq_zero (he₀_pole_mem f)]; rfl
    exact h1.trans (GluedSurface.gluedStrebelDiff_face_zero D₀ f).symm
  · obtain ⟨idx, z, hz, rfl⟩ := tetraChartDom_cover hδ₀_pos hδ₀_flat p
    have hne_pole : e₀ ((gluedChart D₀ idx).symm z) ∉ fourPoleSet w₀ :=
      fun h ↦ hpole ((he₀_pole_iff _).mp h)
    have hne_inf : e₀ ((gluedChart D₀ idx).symm z) ≠ (∞ : OnePoint ℂ) :=
      fun h ↦ hne_pole (by rw [h]; simp)
    have htgt : z ∈ (gluedChart D₀ idx).target := by
      rw [GluedSurface.gluedChart_target]; exact hsub₀ idx hz
    let h_n : ℕ → ℂ → ℂ := fun n u ↦ affineChart (e'' n ((gluedChart (Dn n) idx).symm u))
    let h₀ : ℂ → ℂ := fun u ↦ affineChart (e₀ ((gluedChart D₀ idx).symm u))
    have hloc : ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ⊆ tetraChartDom x₀ δ₀ idx ∧
        (∀ᶠ n in atTop, DifferentiableOn ℂ (h_n n) U) ∧
        TendstoLocallyUniformlyOn h_n h₀ atTop U := by
      by_cases hinf : idx = .face f_inf
      · subst hinf
        let fn : ℕ → ℂ → ℂ := F (.face f_inf)
        have hfn_diff : ∀ n, DifferentiableOn ℂ (fn n) (tetraChartDom x₀ δ₀ (.face f_inf)) :=
          hF_diff (.face f_inf)
        have hfn_tend : TendstoLocallyUniformlyOn fn (G (.face f_inf)) atTop
            (tetraChartDom x₀ δ₀ (.face f_inf)) := hG_tend (.face f_inf)
        have hGz_ne0 : G (.face f_inf) z ≠ 0 := fun h0 ↦ by
          apply hne_inf; rw [he₀_chart_inf z hz, h0, OnePoint.invChart_symm_zero]
        have hG_cont : ContinuousAt (G (.face f_inf)) z :=
          ((hG_diff (.face f_inf)).differentiableAt
            ((tetraChartDom_isOpen x₀ δ₀ (.face f_inf)).mem_nhds hz)).continuousAt
        let c := ‖G (.face f_inf) z‖ / 2
        have hc : 0 < c := half_pos (norm_pos_iff.mpr hGz_ne0)
        have hnhds_c : {u | c < ‖G (.face f_inf) u‖} ∈ 𝓝 z :=
          hG_cont.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hGz_ne0)))
        obtain ⟨ε₁, hε₁, hε₁_sub⟩ := Metric.mem_nhds_iff.mp
          (Filter.inter_mem ((tetraChartDom_isOpen x₀ δ₀ (.face f_inf)).mem_nhds hz) hnhds_c)
        let U : Set ℂ := Metric.ball z (ε₁ / 2)
        have hcl_sub : Metric.closedBall z (ε₁ / 2) ⊆ Metric.ball z ε₁ :=
          Metric.closedBall_subset_ball (half_lt_self hε₁)
        have hU_sub : U ⊆ tetraChartDom x₀ δ₀ (.face f_inf) :=
          Metric.ball_subset_closedBall.trans (hcl_sub.trans fun u hu ↦ (hε₁_sub hu).1)
        have hunif_cl : TendstoUniformlyOn fn (G (.face f_inf)) atTop
            (Metric.closedBall z (ε₁ / 2)) :=
          ((tendstoLocallyUniformlyOn_iff_forall_isCompact (tetraChartDom_isOpen x₀ δ₀ _)).mp
            hfn_tend) _ (hcl_sub.trans fun u hu ↦ (hε₁_sub hu).1) (isCompact_closedBall z (ε₁ / 2))
        have hev_lb : ∀ᶠ n in atTop, ∀ u ∈ Metric.closedBall z (ε₁ / 2),
            c / 2 ≤ ‖fn n u‖ := by
          filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_cl (c / 2) (half_pos hc)]
            with n hn u hu
          have hgu : c < ‖G (.face f_inf) u‖ := (hε₁_sub (hcl_sub hu)).2
          have hdiff : ‖G (.face f_inf) u - fn n u‖ < c / 2 := by
            rw [← dist_eq_norm]; exact hn u hu
          linarith [norm_sub_norm_le (G (.face f_inf) u) (fn n u)]
        have hh_eq : ∀ᶠ n in atTop, ∀ u ∈ U, h_n n u = (fn n u)⁻¹ := by
          filter_upwards [hev_lb] with n hn u hu
          have hne0 : fn n u ≠ 0 := fun h0 ↦ by
            have := hn u (Metric.ball_subset_closedBall hu)
            rw [h0, norm_zero] at this; linarith [half_pos hc]
          dsimp only [h_n, fn] at hne0 ⊢
          rw [hF_inf n u] at hne0 ⊢
          generalize hp : e'' n ((gluedChart (Dn n) (.face f_inf)).symm u) = p at hne0 ⊢
          cases p using OnePoint.rec with
          | infty => rw [OnePoint.invChart_infty] at hne0; exact absurd rfl hne0
          | coe v => rw [OnePoint.affineChart_coe, OnePoint.invChart_coe, inv_inv]
        have hh₀_eq : ∀ u ∈ U, h₀ u = (G (.face f_inf) u)⁻¹ := fun u hu ↦ by
          have hgu : G (.face f_inf) u ≠ 0 := fun h0 ↦ by
            have hcu : c < ‖G (.face f_inf) u‖ :=
              (hε₁_sub (hcl_sub (Metric.ball_subset_closedBall hu))).2
            rw [h0, norm_zero] at hcu; linarith
          dsimp only [h₀]
          rw [he₀_chart_inf u (hU_sub hu), OnePoint.invChart_symm_of_ne_zero hgu,
            OnePoint.affineChart_coe]
        refine ⟨U, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hε₁), hU_sub, ?_, ?_⟩
        · filter_upwards [hev_lb, hh_eq] with n hn hEq
          refine (((hfn_diff n).mono hU_sub).inv fun u hu h0 ↦ ?_).congr hEq
          have := hn u (Metric.ball_subset_closedBall hu)
          rw [h0, norm_zero] at this; linarith [half_pos hc]
        · refine TendstoUniformlyOn.tendstoLocallyUniformlyOn (Metric.tendstoUniformlyOn_iff.mpr
            fun δ hδ ↦ ?_)
          have hbound_eps : 0 < δ * (c * (c / 2)) := by positivity
          filter_upwards [hev_lb, hh_eq,
            Metric.tendstoUniformlyOn_iff.mp hunif_cl (δ * (c * (c / 2))) hbound_eps]
            with n hn hEq hdu u hu
          rw [hh₀_eq u hu, hEq u hu, dist_eq_norm]
          have hgu_pos : c < ‖G (.face f_inf) u‖ :=
            (hε₁_sub (hcl_sub (Metric.ball_subset_closedBall hu))).2
          have hfn_pos : c / 2 ≤ ‖fn n u‖ := hn u (Metric.ball_subset_closedBall hu)
          have hgu0 : G (.face f_inf) u ≠ 0 := norm_pos_iff.mp (hc.trans hgu_pos)
          have hfn0 : fn n u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hc) hfn_pos)
          have hsub_inv : (G (.face f_inf) u)⁻¹ - (fn n u)⁻¹ =
              (fn n u - G (.face f_inf) u) / (G (.face f_inf) u * fn n u) := by
            field_simp [hgu0, hfn0]
          rw [hsub_inv, norm_div, norm_mul, norm_sub_rev]
          have hnum : ‖G (.face f_inf) u - fn n u‖ < δ * (c * (c / 2)) := by
            rw [← dist_eq_norm]; exact hdu u (Metric.ball_subset_closedBall hu)
          have hden : c * (c / 2) ≤ ‖G (.face f_inf) u‖ * ‖fn n u‖ :=
            mul_le_mul hgu_pos.le hfn_pos (half_pos hc).le (norm_nonneg _)
          exact (div_lt_iff₀ (lt_of_lt_of_le (by positivity) hden)).mpr
            (hnum.trans_le (mul_le_mul_of_nonneg_left hden hδ.le))
      · refine ⟨tetraChartDom x₀ δ₀ idx, tetraChartDom_isOpen x₀ δ₀ idx, hz, Subset.rfl,
          Eventually.of_forall fun n ↦ (hF_diff idx n).congr fun u _ ↦ (hF_ne idx n u hinf).symm,
          ?_⟩
        exact ((hG_tend idx).congr fun n u _ ↦ hF_ne idx n u hinf).congr_right fun u hu ↦ by
          dsimp only [h₀]
          rw [he₀_chart_ne idx hinf u hu, OnePoint.affineChart_coe]
    obtain ⟨U, hU_open, hzU, _, hhn_diff, hhn_tend⟩ := hloc
    have hderiv_tend := (hhn_tend.deriv hhn_diff hU_open).tendsto_at hzU
    have hval_tend := hhn_tend.tendsto_at hzU
    have hh₀_ne_poles : h₀ z ≠ 0 ∧ h₀ z ≠ 1 ∧ h₀ z ≠ w₀ := by
      have hcoe : (h₀ z : OnePoint ℂ) = e₀ ((gluedChart D₀ idx).symm z) := by
        dsimp only [h₀]
        rw [← OnePoint.affineChart_symm_apply,
          affineChart.left_inv (mem_affineChart_source_iff.mpr hne_inf)]
      exact ⟨fun h0 ↦ hne_pole (by rw [← hcoe, h0]; simp),
        fun h1 ↦ hne_pole (by rw [← hcoe, h1]; simp),
        fun hwz ↦ hne_pole (by rw [← hcoe, hwz]; simp)⟩
    have hcoeff_tend :
        Tendsto (fun n ↦ (fourPoleQuadDiff (w'' n) (μ'' n)).coeff affineChart (h_n n z))
          atTop (𝓝 ((fourPoleQuadDiff w₀ μ₀).coeff affineChart (h₀ z))) := by
      have hev : ∀ w μ u : ℂ, (fourPoleNumerator w μ).eval u =
          (u - 1) ^ 2 * (u - w) ^ 2 + u ^ 2 * (u - w) ^ 2 + u ^ 2 * (u - 1) ^ 2 +
            (μ - 2 * u) * u * (u - 1) * (u - w) := fun w μ u ↦ by
        rw [fourPoleNumerator_def]; simp
      simp_rw [coeff_fourPoleQuadDiff_affineChart, hev]
      refine Tendsto.div ?_ ?_ ?_
      · refine tendsto_const_nhds.mul ((((((hval_tend.sub tendsto_const_nhds).pow 2).mul
          ((hval_tend.sub hw'').pow 2)).add
          ((hval_tend.pow 2).mul ((hval_tend.sub hw'').pow 2))).add
          ((hval_tend.pow 2).mul ((hval_tend.sub tendsto_const_nhds).pow 2))).add
          ((((hμ''.sub (tendsto_const_nhds.mul hval_tend)).mul hval_tend).mul
            (hval_tend.sub tendsto_const_nhds)).mul (hval_tend.sub hw'')))
      · exact ((hval_tend.pow 2).mul ((hval_tend.sub tendsto_const_nhds).pow 2)).mul
          ((hval_tend.sub hw'').pow 2)
      · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hh₀_ne_poles.1)
          (pow_ne_zero 2 (sub_ne_zero.mpr hh₀_ne_poles.2.1)))
          (pow_ne_zero 2 (sub_ne_zero.mpr hh₀_ne_poles.2.2))
    have hpb_n : ∀ᶠ n in atTop,
        (gluedStrebelDiff (Dn n)).coeff (gluedChart (Dn n) idx) z =
          (fourPoleQuadDiff (w'' n) (μ'' n)).coeff affineChart (h_n n z) * deriv (h_n n) z ^ 2 := by
      have hev_ne_inf : ∀ᶠ n in atTop,
          e'' n ((gluedChart (Dn n) idx).symm z) ≠ (∞ : OnePoint ℂ) := by
        by_cases hinf : idx = .face f_inf
        · subst hinf
          have hGz_ne0 : G (.face f_inf) z ≠ 0 := fun h0 ↦ by
            apply hne_inf; rw [he₀_chart_inf z hz, h0, OnePoint.invChart_symm_zero]
          filter_upwards [((hG_tend (.face f_inf)).tendsto_at hz).eventually
            (isOpen_ne.mem_nhds hGz_ne0)] with n hn hinf'
          rw [hF_inf n z, hinf', OnePoint.invChart_infty] at hn
          exact hn rfl
        · exact Eventually.of_forall fun n ↦ havoid idx n z hz hinf
      filter_upwards [hev_ne_inf] with n hne_inf_n
      have htgt_n : z ∈ (gluedChart (Dn n) idx).target := by
        rw [GluedSurface.gluedChart_target]; exact hsub_n n idx hz
      have hpb := (fourPoleQuadDiff (w'' n) (μ'' n)).coeff_pullback
        (GluedSurface.gluedChart_mem_maximalAtlas (Dn n) idx)
        (subset_maximalAtlas (OnePoint.mem_atlas_iff.mpr (Or.inl rfl)))
        ((gluedChart (Dn n) idx).map_target htgt_n)
        (mem_affineChart_source_iff.mpr hne_inf_n)
        ((e'' n).contMDiff.mdifferentiable (by simp) _)
      rwa [he'' n, (gluedChart (Dn n) idx).right_inv htgt_n] at hpb
    have hpb_0 : ((fourPoleQuadDiff w₀ μ₀).pullback e₀).coeff (gluedChart D₀ idx) z =
        (fourPoleQuadDiff w₀ μ₀).coeff affineChart (h₀ z) * deriv h₀ z ^ 2 := by
      have hpb := (fourPoleQuadDiff w₀ μ₀).coeff_pullback
        (GluedSurface.gluedChart_mem_maximalAtlas D₀ idx)
        (subset_maximalAtlas (OnePoint.mem_atlas_iff.mpr (Or.inl rfl)))
        ((gluedChart D₀ idx).map_target htgt) (mem_affineChart_source_iff.mpr hne_inf)
        (e₀.contMDiff.mdifferentiable (by simp) _)
      rwa [(gluedChart D₀ idx).right_inv htgt] at hpb
    have hcoeff_const : ∀ n,
        (gluedStrebelDiff (Dn n)).coeff (gluedChart (Dn n) idx) z =
          (gluedStrebelDiff D₀).coeff (gluedChart D₀ idx) z := fun n ↦ by
      cases idx with
      | face f =>
        rw [GluedSurface.coeff_gluedStrebelDiff_face (Dn n) f hz,
          GluedSurface.coeff_gluedStrebelDiff_face D₀ f hz,
          tetraGluedRibbon_facePerim, tetraGluedRibbon_facePerim]
      | edge ed =>
        rw [GluedSurface.coeff_gluedStrebelDiff_edge (Dn n) ed (hsub_n n (.edge ed) hz),
          GluedSurface.coeff_gluedStrebelDiff_edge D₀ ed (hsub₀ (.edge ed) hz)]
      | vert v =>
        rw [GluedSurface.coeff_gluedStrebelDiff_vert (Dn n) v (hsub_n n (.vert v) hz),
          GluedSurface.coeff_gluedStrebelDiff_vert D₀ v (hsub₀ (.vert v) hz)]
    have hcoeff_eq : ((fourPoleQuadDiff w₀ μ₀).pullback e₀).coeff (gluedChart D₀ idx) z =
        (gluedStrebelDiff D₀).coeff (gluedChart D₀ idx) z := by
      rw [hpb_0]
      exact tendsto_nhds_unique ((hcoeff_tend.mul (hderiv_tend.pow 2)).congr'
        (hpb_n.mono fun n hn ↦ by dsimp only [Function.comp_apply]; rw [← hn, hcoeff_const n]))
        tendsto_const_nhds
    have hmax := GluedSurface.gluedChart_mem_maximalAtlas D₀ idx
    rw [← (gluedStrebelDiff D₀).coeff_smul_mvfderiv_sq hmax htgt,
      ← ((fourPoleQuadDiff w₀ μ₀).pullback e₀).coeff_smul_mvfderiv_sq hmax htgt, hcoeff_eq]

/-- **Normal-family limit theorem for tetrahedral Strebel surfaces**: if `x n → x₀` in the open
simplex `openSimplex3`, `(w n, μ n) → (w₀, μ₀)` with `w₀ ∉ {0, 1}`, and each
`e n : GluedSurface (tetraGluedRibbon (x n)) ≃ₘ OnePoint ℂ` pulls back
`fourPoleQuadDiff (w n) (μ n)` to `gluedStrebelDiff (tetraGluedRibbon (x n))`, then there exists
a limiting biholomorphism `e₀ : GluedSurface (tetraGluedRibbon x₀) ≃ₘ OnePoint ℂ` pulling back
`fourPoleQuadDiff w₀ μ₀` to `gluedStrebelDiff (tetraGluedRibbon x₀)`. -/
theorem exists_biholomorph_gluedSurface_of_tendsto
    {x : ℕ → openSimplex3} {x₀ : openSimplex3}
    (hx : Tendsto (fun n ↦ (x n).1) atTop (𝓝 x₀.1))
    {w μ : ℕ → ℂ} {w₀ μ₀ : ℂ}
    (hw0 : ∀ n, w n ≠ 0) (hw1 : ∀ n, w n ≠ 1)
    (hw₀0 : w₀ ≠ 0) (hw₀1 : w₀ ≠ 1)
    (hw : Tendsto w atTop (𝓝 w₀)) (hμ : Tendsto μ atTop (𝓝 μ₀))
    (e : ∀ n, GluedSurface (tetraGluedRibbon (x n)) ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (he : ∀ n, (fourPoleQuadDiff (w n) (μ n)).pullback (e n) =
      gluedStrebelDiff (tetraGluedRibbon (x n))) :
    ∃ e₀ : GluedSurface (tetraGluedRibbon x₀) ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ,
      (fourPoleQuadDiff w₀ μ₀).pullback e₀ = gluedStrebelDiff (tetraGluedRibbon x₀) := by
  classical
  let D₀ := tetraGluedRibbon x₀
  -- Step 1: Fix uniform bounds `η, M, δ₀` and pass to a tail where all bounds hold.
  let η : ℝ := min (‖w₀‖ / 2) (‖w₀ - 1‖ / 2)
  have hη : 0 < η := lt_min (half_pos (norm_pos_iff.mpr hw₀0))
    (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw₀1)))
  let M : ℝ := max 1 (max (‖w₀‖ + 1) (‖μ₀‖ + 1))
  have hM : 1 ≤ M := le_max_left _ _
  let δ₀ : ℝ := min (D₀.flatRad / 2) (Real.log 2 / (4 * Real.pi))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos D₀.flatRad_pos) (by positivity)
  have hδ₀_flat : 2 * δ₀ ≤ D₀.flatRad := by
    linarith [min_le_left (D₀.flatRad / 2) (Real.log 2 / (4 * Real.pi))]
  have hδ₀_log : δ₀ ≤ Real.log 2 / (4 * Real.pi) := min_le_right _ _
  have htail : ∀ᶠ n in atTop,
      η ≤ ‖w n‖ ∧ η ≤ ‖w n - 1‖ ∧ ‖w n‖ ≤ M ∧ ‖μ n‖ ≤ M ∧
      (∀ ed : tetrahedralRibbonGraph.Edge,
        D₀.w ed - δ₀ < (tetraGluedRibbon (x n)).w ed ∧
        6 * δ₀ < (tetraGluedRibbon (x n)).w ed) := by
    have h1 : ∀ᶠ n in atTop, η ≤ ‖w n‖ :=
      hw.norm.eventually (le_mem_nhds
        ((min_le_left _ _).trans_lt (half_lt_self (norm_pos_iff.mpr hw₀0))))
    have h2 : ∀ᶠ n in atTop, η ≤ ‖w n - 1‖ :=
      (hw.sub tendsto_const_nhds).norm.eventually (le_mem_nhds
        ((min_le_right _ _).trans_lt (half_lt_self (norm_pos_iff.mpr (sub_ne_zero.mpr hw₀1)))))
    have h3 : ∀ᶠ n in atTop, ‖w n‖ ≤ M :=
      hw.norm.eventually (ge_mem_nhds
        ((lt_add_one _).trans_le ((le_max_left _ _).trans (le_max_right _ _))))
    have h4 : ∀ᶠ n in atTop, ‖μ n‖ ≤ M :=
      hμ.norm.eventually (ge_mem_nhds
        ((lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_right _ _))))
    have h5 : ∀ᶠ n in atTop, ∀ ed : tetrahedralRibbonGraph.Edge,
        D₀.w ed - δ₀ < (tetraGluedRibbon (x n)).w ed ∧
        6 * δ₀ < (tetraGluedRibbon (x n)).w ed := by
      rw [eventually_all]
      intro ed
      have htw := tendsto_tetra_w hx ed
      have hw_ed : 8 * δ₀ ≤ D₀.w ed := by linarith [D₀.four_mul_flatRad_le ed, hδ₀_flat]
      exact (htw.eventually (lt_mem_nhds (by linarith))).and
        (htw.eventually (lt_mem_nhds (by linarith)))
    exact h1.and (h2.and (h3.and (h4.and h5)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp htail
  -- Step 2: Extract a subsequence with constant pole-matching on the 4 faces.
  let poleTag : ℕ → tetrahedralRibbonGraph.Face → Fin 4 := fun n f ↦
    let p := e (n + N₀) (GluedSurface.polePoint (tetraGluedRibbon (x (n + N₀))) f)
    if p = (∞ : OnePoint ℂ) then 0
    else if p = ((0 : ℂ) : OnePoint ℂ) then 1
    else if p = ((1 : ℂ) : OnePoint ℂ) then 2
    else 3
  obtain ⟨tag₀, hinf_tag⟩ := Finite.exists_infinite_fiber poleTag
  have hfreq_tag : ∃ᶠ k in atTop, poleTag k = tag₀ :=
    Filter.frequently_atTop.mpr fun N ↦ by
      obtain ⟨k, hk_mem, hk_gt⟩ := (Set.infinite_coe_iff.mp hinf_tag).exists_gt N
      exact ⟨k, hk_gt.le, hk_mem⟩
  obtain ⟨τ₀, hτ₀_mono, hτ₀_tag⟩ := Filter.extraction_of_frequently_atTop hfreq_tag
  let τ₁ : ℕ → ℕ := fun n ↦ τ₀ n + N₀
  have hτ₁_mono : StrictMono τ₁ := hτ₀_mono.add_const N₀
  let x' : ℕ → openSimplex3 := fun n ↦ x (τ₁ n)
  let Dn : ℕ → GluedRibbon := fun n ↦ tetraGluedRibbon (x' n)
  let w' : ℕ → ℂ := fun n ↦ w (τ₁ n)
  let μ' : ℕ → ℂ := fun n ↦ μ (τ₁ n)
  let e' : ∀ n, GluedSurface (Dn n) ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
    fun n ↦ e (τ₁ n)
  have hx' : Tendsto (fun n ↦ (x' n).1) atTop (𝓝 x₀.1) := hx.comp hτ₁_mono.tendsto_atTop
  have hw' : Tendsto w' atTop (𝓝 w₀) := hw.comp hτ₁_mono.tendsto_atTop
  have hμ' : Tendsto μ' atTop (𝓝 μ₀) := hμ.comp hτ₁_mono.tendsto_atTop
  have hw'0 : ∀ n, w' n ≠ 0 := fun n ↦ hw0 (τ₁ n)
  have hw'1 : ∀ n, w' n ≠ 1 := fun n ↦ hw1 (τ₁ n)
  have he' : ∀ n, (fourPoleQuadDiff (w' n) (μ' n)).pullback (e' n) =
      gluedStrebelDiff (Dn n) := fun n ↦ he (τ₁ n)
  have hbd : ∀ n, η ≤ ‖w' n‖ ∧ η ≤ ‖w' n - 1‖ ∧ ‖w' n‖ ≤ M ∧ ‖μ' n‖ ≤ M ∧
      (∀ ed : tetrahedralRibbonGraph.Edge,
        D₀.w ed - δ₀ < (Dn n).w ed ∧ 6 * δ₀ < (Dn n).w ed) :=
    fun n ↦ hN₀ (τ₁ n) (Nat.le_add_left N₀ _)
  have hflat_n : ∀ n, 3 * δ₀ / 2 < (Dn n).flatRad := fun n ↦ by
    change 3 * δ₀ / 2 < (Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (Dn n).nonemptyEdge) (Dn n).w) / 4
    have hlt : 6 * δ₀ < Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr (Dn n).nonemptyEdge) (Dn n).w :=
      (Finset.lt_inf'_iff _).mpr fun ed _ ↦ ((hbd n).2.2.2.2 ed).2
    linarith
  have hpole_val : ∀ n f,
      (tag₀ f = 0 → e' n (GluedSurface.polePoint (Dn n) f) = (∞ : OnePoint ℂ)) ∧
      (tag₀ f = 1 → e' n (GluedSurface.polePoint (Dn n) f) = ((0 : ℂ) : OnePoint ℂ)) ∧
      (tag₀ f = 2 → e' n (GluedSurface.polePoint (Dn n) f) = ((1 : ℂ) : OnePoint ℂ)) ∧
      (tag₀ f = 3 → e' n (GluedSurface.polePoint (Dn n) f) = (w' n : OnePoint ℂ)) := by
    intro n f
    have htag : poleTag (τ₀ n) f = tag₀ f := congrFun (hτ₀_tag n) f
    dsimp only [poleTag] at htag
    change (if e' n (GluedSurface.polePoint (Dn n) f) = (∞ : OnePoint ℂ) then (0 : Fin 4)
      else if e' n (GluedSurface.polePoint (Dn n) f) = ((0 : ℂ) : OnePoint ℂ) then 1
      else if e' n (GluedSurface.polePoint (Dn n) f) = ((1 : ℂ) : OnePoint ℂ) then 2
      else 3) = tag₀ f at htag
    have hmem : e' n (GluedSurface.polePoint (Dn n) f) ∈ fourPoleSet (w' n) :=
      (poles_iff_pullback_fourPole (Dn n) (hw'0 n) (hw'1 n) (e' n) (he' n) _).mpr
        ((GluedSurface.mem_polesFinset_iff (Dn n)).mpr ⟨f, rfl⟩)
    rw [mem_fourPoleSet] at hmem
    split_ifs at htag with c0 c1 c2
    · exact ⟨fun _ ↦ c0, fun h ↦ absurd (htag.trans h) (by decide),
        fun h ↦ absurd (htag.trans h) (by decide), fun h ↦ absurd (htag.trans h) (by decide)⟩
    · exact ⟨fun h ↦ absurd (htag.trans h) (by decide), fun _ ↦ c1,
        fun h ↦ absurd (htag.trans h) (by decide), fun h ↦ absurd (htag.trans h) (by decide)⟩
    · exact ⟨fun h ↦ absurd (htag.trans h) (by decide), fun h ↦ absurd (htag.trans h) (by decide),
        fun _ ↦ c2, fun h ↦ absurd (htag.trans h) (by decide)⟩
    · refine ⟨fun h ↦ absurd (htag.trans h) (by decide),
        fun h ↦ absurd (htag.trans h) (by decide),
        fun h ↦ absurd (htag.trans h) (by decide), fun _ ↦ ?_⟩
      rcases hmem with h | h | h | h
      · exact absurd h c1
      · exact absurd h c2
      · exact h
      · exact absurd h c0
  have hex_face_of_pole : ∀ p ∈ fourPoleSet (w' 0),
      ∃ f : tetrahedralRibbonGraph.Face, e' 0 (GluedSurface.polePoint (Dn 0) f) = p := by
    intro p hp
    have hmem := (poles_iff_pullback_fourPole (Dn 0) (hw'0 0) (hw'1 0) (e' 0) (he' 0)
      ((e' 0).symm p)).mp (by rwa [(e' 0).apply_symm_apply])
    obtain ⟨f, hf⟩ := (GluedSurface.mem_polesFinset_iff (Dn 0)).mp hmem
    exact ⟨f, by rw [← hf, (e' 0).apply_symm_apply]⟩
  obtain ⟨f_inf, hf_inf0⟩ := hex_face_of_pole (∞ : OnePoint ℂ) (by simp)
  obtain ⟨f_0, hf_00⟩ := hex_face_of_pole ((0 : ℂ) : OnePoint ℂ) (by simp)
  have htag_inf : tag₀ f_inf = 0 := by
    have h : tag₀ f_inf = poleTag (τ₀ 0) f_inf := (congrFun (hτ₀_tag 0) f_inf).symm
    dsimp only [poleTag] at h
    change tag₀ f_inf =
      if e' 0 (GluedSurface.polePoint (Dn 0) f_inf) = (∞ : OnePoint ℂ) then 0 else _ at h
    rw [hf_inf0] at h; simpa using h
  have htag_0 : tag₀ f_0 = 1 := by
    have h : tag₀ f_0 = poleTag (τ₀ 0) f_0 := (congrFun (hτ₀_tag 0) f_0).symm
    dsimp only [poleTag] at h
    change tag₀ f_0 = if e' 0 (GluedSurface.polePoint (Dn 0) f_0) = (∞ : OnePoint ℂ) then 0
      else if e' 0 (GluedSurface.polePoint (Dn 0) f_0) = ((0 : ℂ) : OnePoint ℂ) then 1
      else _ at h
    simp only [hf_00, OnePoint.coe_ne_infty, ↓reduceIte] at h; exact h
  have hf_inf_eq : ∀ n, e' n (GluedSurface.polePoint (Dn n) f_inf) = (∞ : OnePoint ℂ) :=
    fun n ↦ (hpole_val n f_inf).1 htag_inf
  have hf_0_eq : ∀ n, e' n (GluedSurface.polePoint (Dn n) f_0) = ((0 : ℂ) : OnePoint ℂ) :=
    fun n ↦ (hpole_val n f_0).2.1 htag_0
  have hf_ne_inf_0 : f_0 ≠ f_inf := fun h ↦ by
    have := htag_0; rw [h, htag_inf] at this; exact absurd this (by decide)
  -- Step 3: Uniform pole-disk radius `r > 0` from `exists_uniform_fourPole_disks`.
  obtain ⟨r, hr_pos, hr_disks⟩ := exists_uniform_fourPole_disks hη hM
  have hdisk_both : ∀ n,
      (∀ z ∈ Metric.ball (0 : ℂ) r, (z : OnePoint ℂ) ∈
        e' n '' ((gluedChart (Dn n) (.face f_0)).symm '' Metric.ball 0 (1 / 2))) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, invChart.symm z ∈
        e' n '' ((gluedChart (Dn n) (.face f_inf)).symm '' Metric.ball 0 (1 / 2))) := by
    intro n
    obtain ⟨W, hW_img⟩ :=
      exists_pushforwardFourPoleWitness (x' n) (hw'0 n) (hw'1 n) (e' n) (he' n)
    have hW := hr_disks (w' n) (μ' n) (hw'0 n) (hw'1 n) W
      (hbd n).1 (hbd n).2.1 (hbd n).2.2.1 (hbd n).2.2.2.1
    exact ⟨fun z hz ↦ hW_img f_0 ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩ (hf_0_eq n) _ ▸ hW.1 z hz,
      fun z hz ↦ hW_img f_inf ⟨(∞ : OnePoint ℂ), by simp⟩ (hf_inf_eq n) _ ▸ hW.2.2.2 z hz⟩
  -- Step 4: Holomorphic coordinate maps `F idx n` bounded by `r⁻¹` on `tetraChartDom x₀ δ₀ idx`.
  have hsub₀ := tetraChartDom_subset_chartDom hδ₀_pos hδ₀_flat
  have hsub_n : ∀ n idx, tetraChartDom x₀ δ₀ idx ⊆ (chartDom (Dn n) idx : Set ℂ) :=
    fun n ↦ tetraChartDom_subset_chartDom_of_lt hδ₀_pos
      (fun ed ↦ ((hbd n).2.2.2.2 ed).1) (hflat_n n)
  let F : GluedChartIdx tetrahedralRibbonGraph → ℕ → ℂ → ℂ := fun idx n z ↦
    if idx = .face f_inf then invChart (e' n ((gluedChart (Dn n) idx).symm z))
    else affineChart (e' n ((gluedChart (Dn n) idx).symm z))
  have hF_avoid : ∀ idx n, ∀ z ∈ tetraChartDom x₀ δ₀ idx,
      (idx = .face f_inf → e' n ((gluedChart (Dn n) idx).symm z) ≠ ((0 : ℂ) : OnePoint ℂ)) ∧
      (idx ≠ .face f_inf → e' n ((gluedChart (Dn n) idx).symm z) ≠ (∞ : OnePoint ℂ)) := by
    intro idx n z hz
    constructor
    · rintro rfl h0
      have hmem := (hdisk_both n).1 0 (Metric.mem_ball_self hr_pos)
      rw [← h0] at hmem; obtain ⟨y, hy, hy_eq⟩ := hmem
      exact tetraChartDom_disjoint_face_halfBall hδ₀_pos hδ₀_log (hsub_n n)
        (fun h ↦ hf_ne_inf_0 (GluedChartIdx.face.inj h).symm) hz (((e' n).injective hy_eq) ▸ hy)
    · intro hne hinf
      have hmem := (hdisk_both n).2 0 (Metric.mem_ball_self hr_pos)
      rw [OnePoint.invChart_symm_zero, ← hinf] at hmem; obtain ⟨y, hy, hy_eq⟩ := hmem
      exact tetraChartDom_disjoint_face_halfBall hδ₀_pos hδ₀_log (hsub_n n) hne hz
        (((e' n).injective hy_eq) ▸ hy)
  have hF_bdd : ∀ idx n, ∀ z ∈ tetraChartDom x₀ δ₀ idx, ‖F idx n z‖ ≤ r⁻¹ := by
    intro idx n z hz
    by_cases hinf : idx = .face f_inf
    · subst hinf; simp only [F, ↓reduceIte]
      generalize hp : e' n ((gluedChart (Dn n) (.face f_inf)).symm z) = p
      cases p using OnePoint.rec with
      | infty => rw [OnePoint.invChart_infty, norm_zero]; positivity
      | coe u =>
        rw [OnePoint.invChart_coe, norm_inv]
        refine inv_anti₀ hr_pos ?_
        by_contra hlt
        have hmem := (hdisk_both n).1 u (mem_ball_zero_iff.mpr (not_le.mp hlt))
        rw [← hp] at hmem; obtain ⟨y, hy, hy_eq⟩ := hmem
        exact tetraChartDom_disjoint_face_halfBall hδ₀_pos hδ₀_log (hsub_n n)
          (fun h ↦ hf_ne_inf_0 (GluedChartIdx.face.inj h).symm) hz (((e' n).injective hy_eq) ▸ hy)
    · simp only [F, hinf, ↓reduceIte]
      have hne_inf := (hF_avoid idx n z hz).2 hinf
      generalize hp : e' n ((gluedChart (Dn n) idx).symm z) = p at hne_inf ⊢
      cases p using OnePoint.rec with
      | infty => exact absurd rfl hne_inf
      | coe u =>
        rw [OnePoint.affineChart_coe]
        by_contra hgt; push Not at hgt
        have hu0 : u ≠ 0 := fun h0 ↦ by
          rw [h0, norm_zero] at hgt; linarith [inv_pos.mpr hr_pos]
        have hinv_lt : ‖u⁻¹‖ < r := by
          rw [norm_inv]
          exact (inv_lt_iff_one_lt_mul₀ (norm_pos_iff.mpr hu0)).mpr
            (by rw [mul_comm]; exact (inv_lt_iff_one_lt_mul₀ hr_pos).mp hgt)
        have hmem := (hdisk_both n).2 u⁻¹ (mem_ball_zero_iff.mpr hinv_lt)
        rw [OnePoint.invChart_symm_of_ne_zero (inv_ne_zero hu0), inv_inv, ← hp] at hmem
        obtain ⟨y, hy, hy_eq⟩ := hmem
        exact tetraChartDom_disjoint_face_halfBall hδ₀_pos hδ₀_log (hsub_n n) hinf hz
          (((e' n).injective hy_eq) ▸ hy)
  have hF_diff : ∀ idx n, DifferentiableOn ℂ (F idx n) (tetraChartDom x₀ δ₀ idx) := by
    intro idx n z hz
    have htgt : z ∈ (gluedChart (Dn n) idx).target := by
      rw [GluedSurface.gluedChart_target]; exact hsub_n n idx hz
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((e' n) ∘ (gluedChart (Dn n) idx).symm) z :=
      ((e' n).contMDiff.mdifferentiable (by simp) _).comp z
        (mdifferentiableAt_symm_of_mem_maximalAtlas
          (GluedSurface.gluedChart_mem_maximalAtlas (Dn n) idx) htgt)
    by_cases hinf : idx = .face f_inf
    · subst hinf
      have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (invChart : OnePoint ℂ → ℂ)
          (e' n ((gluedChart (Dn n) (.face f_inf)).symm z)) :=
        mdifferentiableAt_atlas (OnePoint.mem_atlas_iff.mpr (Or.inr rfl))
          (mem_invChart_source_iff.mpr ((hF_avoid (.face f_inf) n z hz).1 rfl))
      have hfun : F (.face f_inf) n =
          invChart ∘ (e' n ∘ (gluedChart (Dn n) (.face f_inf)).symm) :=
        funext fun _ ↦ by dsimp only [F, Function.comp_apply]; simp
      rw [hfun]; exact (h3.comp z h2).differentiableAt.differentiableWithinAt
    · have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (affineChart : OnePoint ℂ → ℂ)
          (e' n ((gluedChart (Dn n) idx).symm z)) :=
        mdifferentiableAt_atlas (OnePoint.mem_atlas_iff.mpr (Or.inl rfl))
          (mem_affineChart_source_iff.mpr ((hF_avoid idx n z hz).2 hinf))
      have hfun : F idx n = affineChart ∘ (e' n ∘ (gluedChart (Dn n) idx).symm) :=
        funext fun _ ↦ by dsimp only [F, Function.comp_apply]; simp [hinf]
      rw [hfun]; exact (h3.comp z h2).differentiableAt.differentiableWithinAt
  -- Step 5: Simultaneous Montel subsequence across all 14 chart indices.
  let allIdx : List (GluedChartIdx tetrahedralRibbonGraph) :=
    (Finset.univ.toList.map GluedChartIdx.face) ++
    (Finset.univ.toList.map GluedChartIdx.edge) ++
    (Finset.univ.toList.map GluedChartIdx.vert)
  have hallIdx : ∀ idx : GluedChartIdx tetrahedralRibbonGraph, idx ∈ allIdx := fun idx ↦ by
    cases idx <;> simp [allIdx]
  obtain ⟨σ, G, hσ_mono, hG_diff_L, hG_tend_L⟩ := exists_subseq_montel_list allIdx
    (tetraChartDom x₀ δ₀) F r⁻¹ (inv_nonneg.mpr hr_pos.le)
    (fun idx _ ↦ tetraChartDom_isOpen x₀ δ₀ idx) (fun idx _ n ↦ hF_diff idx n)
    (fun idx _ n z hz ↦ hF_bdd idx n z hz)
  have hG_diff : ∀ idx, DifferentiableOn ℂ (G idx) (tetraChartDom x₀ δ₀ idx) :=
    fun idx ↦ hG_diff_L idx (hallIdx idx)
  have hG_tend : ∀ idx, TendstoLocallyUniformlyOn (fun n ↦ F idx (σ n)) (G idx) atTop
      (tetraChartDom x₀ δ₀ idx) := fun idx ↦ hG_tend_L idx (hallIdx idx)
  let Ψ : GluedChartIdx tetrahedralRibbonGraph → ℂ → OnePoint ℂ := fun idx z ↦
    if idx = .face f_inf then invChart.symm (G idx z) else (G idx z : OnePoint ℂ)
  -- Step 6: Overlap compatibility and global holomorphic gluing `Φ`.
  have hinv_aff_mul : ∀ {p : OnePoint ℂ},
      p ≠ ((0 : ℂ) : OnePoint ℂ) → p ≠ (∞ : OnePoint ℂ) → invChart p * affineChart p = 1 := by
    intro p hne0 hne_inf
    cases p using OnePoint.rec with
    | infty => exact absurd rfl hne_inf
    | coe u =>
      rw [OnePoint.invChart_coe, OnePoint.affineChart_coe,
        inv_mul_cancel₀ (fun h ↦ hne0 (congrArg _ h))]
  have hoverlap : ∀ {idx₁ idx₂ : GluedChartIdx tetrahedralRibbonGraph}
      {z₁ z₂ : ℕ → ℂ} {a₁ a₂ : ℂ},
      a₁ ∈ tetraChartDom x₀ δ₀ idx₁ → a₂ ∈ tetraChartDom x₀ δ₀ idx₂ →
      Tendsto z₁ atTop (𝓝 a₁) → Tendsto z₂ atTop (𝓝 a₂) →
      (∀ᶠ n in atTop,
        (gluedChart (Dn (σ n)) idx₁).symm (z₁ n) = (gluedChart (Dn (σ n)) idx₂).symm (z₂ n)) →
      Ψ idx₁ a₁ = Ψ idx₂ a₂ := by
    intro idx₁ idx₂ z₁ z₂ a₁ a₂ ha₁ ha₂ hz₁ hz₂ heq
    have ht1 := tendsto_apply_of_tendstoLocallyUniformlyOn (tetraChartDom_isOpen x₀ δ₀ idx₁) ha₁
      (hG_tend idx₁) (hG_diff idx₁).continuousOn hz₁
    have ht2 := tendsto_apply_of_tendstoLocallyUniformlyOn (tetraChartDom_isOpen x₀ δ₀ idx₂) ha₂
      (hG_tend idx₂) (hG_diff idx₂).continuousOn hz₂
    have hz1_mem := hz₁.eventually ((tetraChartDom_isOpen x₀ δ₀ idx₁).mem_nhds ha₁)
    have hz2_mem := hz₂.eventually ((tetraChartDom_isOpen x₀ δ₀ idx₂).mem_nhds ha₂)
    by_cases h1 : idx₁ = .face f_inf <;> by_cases h2 : idx₂ = .face f_inf
    · subst h1; subst h2; simp only [Ψ, ↓reduceIte]
      have hsame : ∀ᶠ n in atTop,
          F (.face f_inf) (σ n) (z₁ n) = F (.face f_inf) (σ n) (z₂ n) := by
        filter_upwards [heq] with n hn
        simp only [F, ↓reduceIte]; exact congrArg (fun p ↦ invChart (e' (σ n) p)) hn
      rw [tendsto_nhds_unique ht1 (ht2.congr' (hsame.mono fun _ h ↦ h.symm))]
    · subst h1; simp only [Ψ, h2, ↓reduceIte]
      have hprod : ∀ᶠ n in atTop, F (.face f_inf) (σ n) (z₁ n) * F idx₂ (σ n) (z₂ n) = 1 := by
        filter_upwards [heq, hz1_mem, hz2_mem] with n hn hm1 hm2
        simp only [F, h2, ↓reduceIte]
        change invChart (e' (σ n) ((gluedChart (Dn (σ n)) (.face f_inf)).symm (z₁ n))) *
            affineChart (e' (σ n) ((gluedChart (Dn (σ n)) idx₂).symm (z₂ n))) = 1
        rw [hn]
        exact hinv_aff_mul (hn ▸ (hF_avoid (.face f_inf) (σ n) (z₁ n) hm1).1 rfl)
          ((hF_avoid idx₂ (σ n) (z₂ n) hm2).2 h2)
      have hmul : G (.face f_inf) a₁ * G idx₂ a₂ = 1 :=
        tendsto_nhds_unique (ht1.mul ht2)
          (tendsto_const_nhds.congr' (hprod.mono fun _ h ↦ h.symm))
      have hne0 : G (.face f_inf) a₁ ≠ 0 := fun h ↦ by
        rw [h, zero_mul] at hmul; exact zero_ne_one hmul
      rw [OnePoint.invChart_symm_of_ne_zero hne0]
      exact congrArg _ (eq_inv_of_mul_eq_one_right hmul).symm
    · subst h2; simp only [Ψ, h1, ↓reduceIte]
      have hprod : ∀ᶠ n in atTop, F (.face f_inf) (σ n) (z₂ n) * F idx₁ (σ n) (z₁ n) = 1 := by
        filter_upwards [heq, hz1_mem, hz2_mem] with n hn hm1 hm2
        simp only [F, h1, ↓reduceIte]
        change invChart (e' (σ n) ((gluedChart (Dn (σ n)) (.face f_inf)).symm (z₂ n))) *
            affineChart (e' (σ n) ((gluedChart (Dn (σ n)) idx₁).symm (z₁ n))) = 1
        rw [← hn]
        exact hinv_aff_mul (hn.symm ▸ (hF_avoid (.face f_inf) (σ n) (z₂ n) hm2).1 rfl)
          ((hF_avoid idx₁ (σ n) (z₁ n) hm1).2 h1)
      have hmul : G (.face f_inf) a₂ * G idx₁ a₁ = 1 :=
        tendsto_nhds_unique (ht2.mul ht1)
          (tendsto_const_nhds.congr' (hprod.mono fun _ h ↦ h.symm))
      have hne0 : G (.face f_inf) a₂ ≠ 0 := fun h ↦ by
        rw [h, zero_mul] at hmul; exact zero_ne_one hmul
      rw [OnePoint.invChart_symm_of_ne_zero hne0]
      exact congrArg _ (eq_inv_of_mul_eq_one_right hmul)
    · simp only [Ψ, h1, h2, ↓reduceIte]
      have hsame : ∀ᶠ n in atTop, F idx₁ (σ n) (z₁ n) = F idx₂ (σ n) (z₂ n) := by
        filter_upwards [heq] with n hn
        simp only [F, h1, h2, ↓reduceIte]
        exact congrArg (fun p ↦ affineChart (e' (σ n) p)) hn
      rw [tendsto_nhds_unique ht1 (ht2.congr' (hsame.mono fun _ h ↦ h.symm))]
  have hcompat := tetra_chart_compat (hx'.comp hσ_mono.tendsto_atTop) hδ₀_pos hδ₀_flat
    (fun n ed ↦ (hbd (σ n)).2.2.2.2 ed) (fun n ↦ hflat_n (σ n)) hoverlap
  let Φ : GluedSurface D₀ → OnePoint ℂ := fun p ↦
    Ψ (tetraChartDom_cover hδ₀_pos hδ₀_flat p).choose
      (tetraChartDom_cover hδ₀_pos hδ₀_flat p).choose_spec.choose
  have hΦ_chart : ∀ idx, ∀ z ∈ tetraChartDom x₀ δ₀ idx,
      Φ ((gluedChart D₀ idx).symm z) = Ψ idx z := fun idx z hz ↦ by
    have hsp := (tetraChartDom_cover hδ₀_pos hδ₀_flat
      ((gluedChart D₀ idx).symm z)).choose_spec.choose_spec
    exact hcompat _ idx _ z hsp.1 hz hsp.2
  have hΦ_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Φ := by
    intro p
    obtain ⟨idx, z, hz, rfl⟩ := tetraChartDom_cover hδ₀_pos hδ₀_flat p
    have htgt : z ∈ (gluedChart D₀ idx).target := by
      rw [GluedSurface.gluedChart_target]; exact hsub₀ idx hz
    have hV_open : IsOpen ((gluedChart D₀ idx).symm '' tetraChartDom x₀ δ₀ idx) := by
      have hsub : tetraChartDom x₀ δ₀ idx ⊆ (gluedChart D₀ idx).target := by
        rw [GluedSurface.gluedChart_target]; exact hsub₀ idx
      have hpre : (gluedChart D₀ idx).symm '' tetraChartDom x₀ δ₀ idx =
          (gluedChart D₀ idx).source ∩ (gluedChart D₀ idx) ⁻¹' tetraChartDom x₀ δ₀ idx := by
        ext q; refine ⟨?_, fun ⟨hq, hqu⟩ ↦ ⟨_, hqu, (gluedChart D₀ idx).left_inv hq⟩⟩
        rintro ⟨u, hu, rfl⟩
        exact ⟨(gluedChart D₀ idx).map_target (hsub hu), by
          change (gluedChart D₀ idx) ((gluedChart D₀ idx).symm u) ∈ tetraChartDom x₀ δ₀ idx
          rwa [(gluedChart D₀ idx).right_inv (hsub hu)]⟩
      rw [hpre]
      exact (gluedChart D₀ idx).continuousOn_toFun.isOpen_inter_preimage
        (gluedChart D₀ idx).open_source (tetraChartDom_isOpen x₀ δ₀ idx)
    have hev : Φ =ᶠ[𝓝 ((gluedChart D₀ idx).symm z)]
        fun q ↦ Ψ idx (gluedChart D₀ idx q) := by
      filter_upwards [hV_open.mem_nhds ⟨z, hz, rfl⟩] with q ⟨u, hu, hqu⟩
      have hu_tgt : u ∈ (gluedChart D₀ idx).target := by
        rw [GluedSurface.gluedChart_target]; exact hsub₀ idx hu
      rw [← hqu, hΦ_chart idx u hu, (gluedChart D₀ idx).right_inv hu_tgt]
    have hG_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G idx) z :=
      ((hG_diff idx).differentiableAt
        ((tetraChartDom_isOpen x₀ δ₀ idx).mem_nhds hz)).mdifferentiableAt
    have hG_ch : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun q ↦ G idx (gluedChart D₀ idx q)) ((gluedChart D₀ idx).symm z) := by
      rw [← (gluedChart D₀ idx).right_inv htgt] at hG_at
      exact hG_at.comp _ (mdifferentiableAt_of_mem_maximalAtlas
        (GluedSurface.gluedChart_mem_maximalAtlas D₀ idx) ((gluedChart D₀ idx).map_target htgt))
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev
    by_cases hinf : idx = .face f_inf
    · have hΨ_eq : (fun q ↦ Ψ idx (gluedChart D₀ idx q)) =
          invChart.symm ∘ (fun q ↦ G idx (gluedChart D₀ idx q)) :=
        funext fun _ ↦ by simp [Ψ, hinf]
      rw [hΨ_eq]
      exact (mdifferentiableAt_symm_of_mem_maximalAtlas
        (subset_maximalAtlas (OnePoint.mem_atlas_iff.mpr (Or.inr rfl)))
        (by rw [OnePoint.invChart_target]; exact Set.mem_univ _)).comp _ hG_ch
    · have hΨ_eq : (fun q ↦ Ψ idx (gluedChart D₀ idx q)) =
          ((↑) : ℂ → OnePoint ℂ) ∘ (fun q ↦ G idx (gluedChart D₀ idx q)) :=
        funext fun _ ↦ by simp [Ψ, hinf]
      rw [hΨ_eq]
      exact (OnePoint.contMDiff_coe.mdifferentiable (by simp) _).comp _ hG_ch
  -- Step 7: Show `G (.face f_inf)` is nonconstant and injective, hence `degree Φ = 1`.
  have hinv_inj : Function.Injective (invChart.symm : ℂ → OnePoint ℂ) := fun a b h ↦ by
    have := congrArg invChart h
    rwa [invChart.right_inv (by rw [OnePoint.invChart_target]; exact Set.mem_univ _),
      invChart.right_inv (by rw [OnePoint.invChart_target]; exact Set.mem_univ _)] at this
  have hG_inf_zero : G (.face f_inf) 0 = 0 := by
    have ht0 := (hG_tend (.face f_inf)).tendsto_at (Metric.mem_ball_self zero_lt_one)
    have hF0 : ∀ n, F (.face f_inf) (σ n) 0 = 0 := fun n ↦ by
      simp only [F, ↓reduceIte]
      rw [GluedSurface.gluedChart_symm_apply (Dn (σ n)) (.face f_inf)
        (Metric.mem_ball_self zero_lt_one)]
      change invChart (e' (σ n) (GluedSurface.polePoint (Dn (σ n)) f_inf)) = 0
      rw [hf_inf_eq (σ n), OnePoint.invChart_infty]
    simp_rw [hF0] at ht0
    exact tendsto_nhds_unique ht0 tendsto_const_nhds
  have hG_inf_nc : ∃ z₁ ∈ tetraChartDom x₀ δ₀ (.face f_inf),
      ∃ z₂ ∈ tetraChartDom x₀ δ₀ (.face f_inf), G (.face f_inf) z₁ ≠ G (.face f_inf) z₂ := by
    have hex_z : ∀ n, ∃ z ∈ Metric.closedBall (0 : ℂ) (1 / 2),
        F (.face f_inf) (σ n) z = ((r / 2 : ℝ) : ℂ) := fun n ↦ by
      have hmem := (hdisk_both (σ n)).2 ((r / 2 : ℝ) : ℂ) (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hr_pos).le]
        exact half_lt_self hr_pos)
      obtain ⟨_, ⟨z, hz, rfl⟩, hzeq⟩ := hmem
      refine ⟨z, Metric.ball_subset_closedBall hz, ?_⟩
      simp only [F, ↓reduceIte]
      rw [hzeq, invChart.right_inv (by rw [OnePoint.invChart_target]; exact Set.mem_univ _)]
    choose zn hzn_mem hzn_eq using hex_z
    obtain ⟨z_lim, hz_lim_cl, τ, hτ_mono, hτ_tend⟩ :=
      (isCompact_closedBall (0 : ℂ) (1 / 2)).tendsto_subseq hzn_mem
    have hz_lim_ball : z_lim ∈ tetraChartDom x₀ δ₀ (.face f_inf) :=
      Metric.closedBall_subset_ball (by norm_num) hz_lim_cl
    have hval : G (.face f_inf) z_lim = ((r / 2 : ℝ) : ℂ) := by
      have hlim := tendsto_apply_of_tendstoLocallyUniformlyOn Metric.isOpen_ball hz_lim_ball
        (tendstoLocallyUniformlyOn_comp_strictMono (hG_tend (.face f_inf)) hτ_mono)
        (hG_diff (.face f_inf)).continuousOn hτ_tend
      exact tendsto_nhds_unique (hlim.congr fun n ↦ hzn_eq (τ n)) tendsto_const_nhds
    refine ⟨0, Metric.mem_ball_self zero_lt_one, z_lim, hz_lim_ball, ?_⟩
    rw [hG_inf_zero, hval]
    exact fun h ↦ (half_pos hr_pos).ne' (Complex.ofReal_eq_zero.mp h.symm)
  have hF_inf_inj :
      ∀ n, Set.InjOn (F (.face f_inf) (σ n)) (tetraChartDom x₀ δ₀ (.face f_inf)) := by
    intro n z₁ hz₁ z₂ hz₂ hEq
    simp only [F, ↓reduceIte] at hEq
    have h1 := congrArg invChart.symm hEq
    rw [invChart.left_inv
        (mem_invChart_source_iff.mpr ((hF_avoid (.face f_inf) (σ n) z₁ hz₁).1 rfl)),
      invChart.left_inv
        (mem_invChart_source_iff.mpr ((hF_avoid (.face f_inf) (σ n) z₂ hz₂).1 rfl))] at h1
    have h3 := congrArg (gluedChart (Dn (σ n)) (.face f_inf)) ((e' (σ n)).injective h1)
    rwa [(gluedChart (Dn (σ n)) (.face f_inf)).right_inv
        (by rw [GluedSurface.gluedChart_face_target]; exact hz₁),
      (gluedChart (Dn (σ n)) (.face f_inf)).right_inv
        (by rw [GluedSurface.gluedChart_face_target]; exact hz₂)] at h3
  have hG_inf_inj : Set.InjOn (G (.face f_inf)) (tetraChartDom x₀ δ₀ (.face f_inf)) :=
    hurwitz_injOn_of_tendstoLocallyUniformlyOn Metric.isOpen_ball
      (convex_ball (0 : ℂ) 1).isPreconnected (fun n ↦ hF_diff (.face f_inf) (σ n))
      hF_inf_inj (hG_tend (.face f_inf)) hG_inf_nc
  have hΦ_pole_inf : Φ (GluedSurface.polePoint D₀ f_inf) = (∞ : OnePoint ℂ) := by
    have h0_dom : (0 : ℂ) ∈ tetraChartDom x₀ δ₀ (.face f_inf) := Metric.mem_ball_self zero_lt_one
    have hsymm : (gluedChart D₀ (.face f_inf)).symm 0 = GluedSurface.polePoint D₀ f_inf := by
      rw [GluedSurface.gluedChart_symm_apply D₀ (.face f_inf) h0_dom]; rfl
    rw [← hsymm, hΦ_chart (.face f_inf) 0 h0_dom]
    simp only [Ψ, ↓reduceIte, hG_inf_zero, OnePoint.invChart_symm_zero]
  have hΦ_ne : ∃ p₁ p₂ : GluedSurface D₀, Φ p₁ ≠ Φ p₂ := by
    obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := hG_inf_nc
    refine ⟨(gluedChart D₀ (.face f_inf)).symm z₁, (gluedChart D₀ (.face f_inf)).symm z₂, ?_⟩
    rw [hΦ_chart (.face f_inf) z₁ hz₁, hΦ_chart (.face f_inf) z₂ hz₂]
    simp only [Ψ, ↓reduceIte]; exact fun hEq ↦ hne (hinv_inj hEq)
  let Φ_fin : FiniteHolomorphicMap (GluedSurface D₀) (OnePoint ℂ) :=
    FiniteHolomorphicMap.ofMDifferentiable hΦ_md hΦ_ne
  have hΦ_fin_coe : (⇑Φ_fin : GluedSurface D₀ → OnePoint ℂ) = Φ :=
    FiniteHolomorphicMap.coe_ofMDifferentiable hΦ_md hΦ_ne
  have hfiber : (Φ_fin.finite_fiber (∞ : OnePoint ℂ)).toFinset =
      {GluedSurface.polePoint D₀ f_inf} := by
    have hnonface_ne_inf : ∀ p : GluedSurface D₀,
        (∀ z hz, p ≠ GluedSurface.face f_inf z hz) → Φ p ≠ (∞ : OnePoint ℂ) := by
      intro p hnf hpinf
      obtain ⟨idx, z, hz, hsymm⟩ := tetraChartDom_cover hδ₀_pos hδ₀_flat p
      have hne_idx : idx ≠ .face f_inf := fun h ↦ by
        subst h
        rw [GluedSurface.gluedChart_symm_apply D₀ (.face f_inf) hz] at hsymm
        exact hnf z (mem_ball_zero_iff.mp hz) hsymm.symm
      rw [← hsymm, hΦ_chart idx z hz] at hpinf
      simp only [Ψ, hne_idx, ↓reduceIte] at hpinf
      exact OnePoint.coe_ne_infty _ hpinf
    ext p
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_singleton, hΦ_fin_coe]
    refine ⟨fun hpinf ↦ ?_, fun h ↦ h ▸ hΦ_pole_inf⟩
    cases p with
    | face f z hz =>
      by_cases hf : f = f_inf
      · subst f
        have hz_mem : z ∈ tetraChartDom x₀ δ₀ (.face f_inf) := mem_ball_zero_iff.mpr hz
        have hsymm : (gluedChart D₀ (.face f_inf)).symm z = GluedSurface.face f_inf z hz := by
          rw [GluedSurface.gluedChart_symm_apply D₀ (.face f_inf) hz_mem]; rfl
        rw [← hsymm, hΦ_chart (.face f_inf) z hz_mem] at hpinf
        simp only [Ψ, ↓reduceIte] at hpinf
        have hz0 := hG_inf_inj hz_mem (Metric.mem_ball_self zero_lt_one)
          ((hinv_inj (hpinf.trans OnePoint.invChart_symm_zero.symm)).trans hG_inf_zero.symm)
        subst hz0; rfl
      · exact absurd hpinf (hnonface_ne_inf _ fun _ _ h ↦ hf (GluedSurface.face.inj h).1)
    | edge _ _ _ => exact absurd hpinf (hnonface_ne_inf _ fun _ _ h ↦ by cases h)
    | vertex _ => exact absurd hpinf (hnonface_ne_inf _ fun _ _ h ↦ by cases h)
  have hmult1 : localMultiplicity Φ (GluedSurface.polePoint D₀ f_inf) = 1 := by
    rw [localMultiplicity_eq_one_iff (Eventually.of_forall hΦ_md)]
    refine ⟨(gluedChart D₀ (.face f_inf)).source,
      (gluedChart D₀ (.face f_inf)).open_source.mem_nhds (by
        rw [GluedSurface.gluedChart_source]
        exact ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, rfl⟩),
      fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_⟩
    have h1 : gluedChart D₀ (.face f_inf) p₁ ∈ tetraChartDom x₀ δ₀ (.face f_inf) := by
      have := (gluedChart D₀ (.face f_inf)).map_source hp₁
      rwa [GluedSurface.gluedChart_face_target] at this
    have h2 : gluedChart D₀ (.face f_inf) p₂ ∈ tetraChartDom x₀ δ₀ (.face f_inf) := by
      have := (gluedChart D₀ (.face f_inf)).map_source hp₂
      rwa [GluedSurface.gluedChart_face_target] at this
    rw [← (gluedChart D₀ (.face f_inf)).left_inv hp₁,
      ← (gluedChart D₀ (.face f_inf)).left_inv hp₂,
      hΦ_chart (.face f_inf) _ h1, hΦ_chart (.face f_inf) _ h2] at hEq
    simp only [Ψ, ↓reduceIte] at hEq
    have hzeq := hG_inf_inj h1 h2 (hinv_inj hEq)
    rw [← (gluedChart D₀ (.face f_inf)).left_inv hp₁,
      ← (gluedChart D₀ (.face f_inf)).left_inv hp₂, hzeq]
  have hdeg1 : degree Φ_fin = 1 := by
    rw [degree_eq_fiber_sum Φ_fin (∞ : OnePoint ℂ), hfiber, Finset.sum_singleton, hΦ_fin_coe]
    exact hmult1
  let e₀ : GluedSurface D₀ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
    biholomorphOfDegreeEqOne Φ_fin hdeg1
  have he₀_apply : ∀ p, e₀ p = Φ p := fun p ↦
    (congrFun (biholomorphOfDegreeEqOne_toFun Φ_fin hdeg1) p).trans (congrFun hΦ_fin_coe p)
  exact ⟨e₀, tetra_pullback_eq_of_limit hδ₀_pos hδ₀_flat (fun n ↦ hsub_n (σ n)) hw₀0 hw₀1
    (hw'.comp hσ_mono.tendsto_atTop) (hμ'.comp hσ_mono.tendsto_atTop) (fun n ↦ e' (σ n))
    (fun n ↦ he' (σ n)) (fun n ↦ hpole_val (σ n)) (fun n ↦ hf_inf_eq (σ n))
    (fun idx n z hz hne ↦ (hF_avoid idx (σ n) z hz).2 hne)
    (fun n z ↦ by simp [F, Dn]) (fun idx n z hne ↦ by simp [F, Dn, hne])
    (fun idx n ↦ hF_diff idx (σ n)) hG_diff hG_tend e₀
    (fun z hz ↦ (he₀_apply _).trans ((hΦ_chart (.face f_inf) z hz).trans (by simp [Ψ])))
    (fun idx hne z hz ↦ (he₀_apply _).trans ((hΦ_chart idx z hz).trans (by simp [Ψ, hne])))
    ((he₀_apply _).trans hΦ_pole_inf)⟩

end NormalFamilyLimit

end TauCeti.RiemannSurface
