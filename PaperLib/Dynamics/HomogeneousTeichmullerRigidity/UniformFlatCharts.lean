module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RadialPrimitive

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path

/-!
# Uniform Flat Charts and Small-Length Oscillation

Under standard Lean axioms, quantitative chart and oscillation tools for
`Dynamics.TranslationStructure`s:

1. **Uniform flat charts (`Dynamics.exists_uniform_flatChart_of_continuousFamily`)**: around any
   regular point `x₀` and parameter `t₀`, constructs a common regular open domain `U`, parameter
   neighborhood `U_T`, radius `r > 0`, and jointly continuous flat charts `Φ t` with jointly
   continuous inverses on `Metric.closedBall 0 r` pushing `areaMeasure (β t)` forward to `volume`.
2. **Small-length oscillation (`Dynamics.exists_small_oscillation_of_length_lt`)**: uniform small
   oscillation of continuous observables on `S₀` along arbitrary `C^1` curves of small `α`-length.
-/

@[expose] public section

noncomputable section

open Bundle Filter MeasureTheory Module Set Topology
open scoped ContDiff Dynamics ENNReal Manifold

namespace Dynamics

/-! ### 3. Uniform flat charts and small-length oscillation -/

section UniformFlatCharts

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- Quantitative inverse-function ball inclusion via Banach contraction mapping. -/
private lemma contraction_ball_subset_image {H : ℂ → ℂ} {w₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hLip : ∀ w₁ ∈ Metric.closedBall w₀ δ, ∀ w₂ ∈ Metric.closedBall w₀ δ,
      ‖H w₁ - H w₂‖ ≤ (1 / 3 : ℝ) * ‖w₁ - w₂‖) :
    Metric.closedBall (w₀ + H w₀) (δ / 2) ⊆ (fun w ↦ w + H w) '' Metric.ball w₀ δ := by
  intro y hy
  let s : Set ℂ := Metric.closedBall w₀ δ
  let T : ℂ → ℂ := fun w ↦ y - H w
  have hT_ball : ∀ w ∈ s, T w ∈ Metric.ball w₀ δ := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsplit : T w - w₀ = (y - (w₀ + H w₀)) + (H w₀ - H w) := by simp [T]; ring
    have hy' : ‖y - (w₀ + H w₀)‖ ≤ δ / 2 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hw' : ‖w₀ - w‖ ≤ δ := by
      rw [norm_sub_rev]; simpa [s, Metric.mem_closedBall, dist_eq_norm] using hw
    have hH : ‖H w₀ - H w‖ ≤ (1 / 3 : ℝ) * δ :=
      (hLip w₀ (Metric.mem_closedBall_self hδ.le) w hw).trans (by nlinarith)
    calc ‖T w - w₀‖ ≤ ‖y - (w₀ + H w₀)‖ + ‖H w₀ - H w‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ δ / 2 + (1 / 3 : ℝ) * δ := add_le_add hy' hH
      _ < δ := by linarith
  have hsf : Set.MapsTo T s s := fun w hw ↦ Metric.ball_subset_closedBall (hT_ball w hw)
  let K : NNReal := ⟨1 / 3, by norm_num⟩
  have hK : K < 1 := by change (1 / 3 : ℝ) < 1; norm_num
  have hcon : ContractingWith K (hsf.restrict T s s) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    change dist (T a.1) (T b.1) ≤ (1 / 3 : ℝ) * dist a.1 b.1
    rw [dist_eq_norm, dist_eq_norm]
    have heq : T a.1 - T b.1 = H b.1 - H a.1 := by simp [T]
    rw [heq, norm_sub_rev a.1 b.1]
    exact hLip b.1 b.2 a.1 a.2
  obtain ⟨w, hws, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
    (isCompact_closedBall w₀ δ).isComplete hsf hcon (Metric.mem_closedBall_self hδ.le)
    (edist_ne_top w₀ (T w₀))
  have hw_ball : w ∈ Metric.ball w₀ δ := by
    rw [← hfix]; exact hT_ball w hws
  refine ⟨w, hw_ball, ?_⟩
  have hfix' : y - H w = w := hfix
  linear_combination -hfix'

/-- Any `C^1` map `F : S₀ → ℂ` on a regular open set `U` whose derivative matches
`α.complexCovector` locally equals a flat chart `Ψ` shifted by a constant. -/
private lemma exists_local_flatChart_add_const [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) {U : Set S₀} (hU_open : IsOpen U)
    (hU_reg : U ⊆ (Set.range p₀)ᶜ) {F : S₀ → ℂ}
    (hF_cd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F U)
    (hF_deriv : ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x v = α.complexCovector x v)
    {x : S₀} (hx : x ∈ U) :
    ∃ (Ψ : OpenPartialHomeomorph S₀ ℂ) (δ : ℝ), 0 < δ ∧
      Metric.ball (0 : ℂ) δ ⊆ Ψ.target ∧
      Ψ.symm '' Metric.ball (0 : ℂ) δ ⊆ U ∧
      x ∈ Ψ.symm '' Metric.ball (0 : ℂ) δ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Ψ.symm Ψ.target ∧
      Measure.map Ψ ((areaMeasure α).restrict Ψ.source) = volume.restrict Ψ.target ∧
      ∀ y ∈ Ψ.symm '' Metric.ball (0 : ℂ) δ, F y = Ψ y + F x := by
  obtain ⟨Ψ, r, hr_pos, hxΨ, hΨx, _, hΨtgt, hΨcd, hΨsymmcd, hΨderiv, hΨmap⟩ :=
    exists_flatChart α (hU_reg hx)
  have hImg_open : IsOpen (Ψ '' (U ∩ Ψ.source)) :=
    Ψ.isOpen_image_of_subset_source (hU_open.inter Ψ.open_source) Set.inter_subset_right
  have h0_mem : (0 : ℂ) ∈ Ψ '' (U ∩ Ψ.source) := ⟨x, ⟨hx, hxΨ⟩, hΨx⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hImg_open 0 h0_mem
  let δ : ℝ := min r δ₁
  have hδ_pos : 0 < δ := lt_min hr_pos hδ₁_pos
  have hδ_tgt : Metric.ball (0 : ℂ) δ ⊆ Ψ.target := by
    rw [hΨtgt]; exact Metric.ball_subset_ball (min_le_left _ _)
  have hδ_img : Metric.ball (0 : ℂ) δ ⊆ Ψ '' (U ∩ Ψ.source) :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hδ₁_sub
  have hV_sub : Ψ.symm '' Metric.ball (0 : ℂ) δ ⊆ U := by
    rintro y ⟨w, hw, rfl⟩
    obtain ⟨z, ⟨hzU, hzΨ⟩, rfl⟩ := hδ_img hw
    rwa [Ψ.left_inv hzΨ]
  have hxV : x ∈ Ψ.symm '' Metric.ball (0 : ℂ) δ :=
    ⟨0, Metric.mem_ball_self hδ_pos, by rw [← hΨx, Ψ.left_inv hxΨ]⟩
  have hdiff_const : ∀ w ∈ Metric.ball (0 : ℂ) δ, F (Ψ.symm w) - w = F x := by
    let g : ℂ → ℂ := fun w ↦ F (Ψ.symm w) - w
    have hg_diff : ∀ w ∈ Metric.ball (0 : ℂ) δ, DifferentiableAt ℝ g w := fun w hw ↦ by
      have hsymm_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ.symm w :=
        ((hΨsymmcd w (hΨtgt ▸ hδ_tgt hw)).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
          (Metric.isOpen_ball.mem_nhds (hΨtgt ▸ hδ_tgt hw))
      have hF_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (Ψ.symm w) :=
        ((hF_cd (Ψ.symm w) (hV_sub ⟨w, hw, rfl⟩)).mdifferentiableWithinAt
          one_ne_zero).mdifferentiableAt (hU_open.mem_nhds (hV_sub ⟨w, hw, rfl⟩))
      exact (mdifferentiableAt_iff_differentiableAt.mp (hF_md.comp w hsymm_md)).sub
        differentiableAt_id
    have hg_fderiv : ∀ w ∈ Metric.ball (0 : ℂ) δ, fderiv ℝ g w = 0 := fun w hw ↦ by
      have hsymm_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ.symm w :=
        ((hΨsymmcd w (hΨtgt ▸ hδ_tgt hw)).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
          (Metric.isOpen_ball.mem_nhds (hΨtgt ▸ hδ_tgt hw))
      have hF_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (Ψ.symm w) :=
        ((hF_cd (Ψ.symm w) (hV_sub ⟨w, hw, rfl⟩)).mdifferentiableWithinAt
          one_ne_zero).mdifferentiableAt (hU_open.mem_nhds (hV_sub ⟨w, hw, rfl⟩))
      have hΨ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (Ψ.symm w) :=
        ((hΨcd (Ψ.symm w) (Ψ.map_target (hδ_tgt hw))).mdifferentiableWithinAt
          one_ne_zero).mdifferentiableAt (Ψ.open_source.mem_nhds (Ψ.map_target (hδ_tgt hw)))
      have hcomp_diff : DifferentiableAt ℝ (F ∘ Ψ.symm) w :=
        mdifferentiableAt_iff_differentiableAt.mp (hF_md.comp w hsymm_md)
      ext v
      have hsub := fderiv_sub hcomp_diff differentiableAt_id
      change (fderiv ℝ ((F ∘ Ψ.symm) - id) w) v = 0
      rw [hsub, sub_apply, fderiv_id, ContinuousLinearMap.id_apply]
      have h1 : fderiv ℝ (F ∘ Ψ.symm) w v =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (Ψ.symm w)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ.symm w
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)) := by
        have hc := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) w hF_md hsymm_md
        have h' := congrArg (fun L ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) (F (Ψ.symm w))
          (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v))) (mfderiv_eq_fderiv.symm.trans hc)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply] at h'
        exact h'
      have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (Ψ.symm w)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ.symm w ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)) =
          v := by
        have hev : (Ψ : S₀ → ℂ) ∘ (Ψ.symm : ℂ → S₀) =ᶠ[𝓝 w] id := by
          filter_upwards [Ψ.open_target.mem_nhds (hδ_tgt hw)] with z hz; exact Ψ.right_inv hz
        have hc := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ))
          (g := (Ψ : S₀ → ℂ)) (f := (Ψ.symm : ℂ → S₀)) w hΨ_md hsymm_md
        have h' := congrArg (fun L ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) w
          (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)))
          (hc.symm.trans (hev.mfderiv_eq.trans mfderiv_id))
        simp only [ContinuousLinearMap.comp_apply] at h'
        exact h'
      rw [h1, hF_deriv (Ψ.symm w) (hV_sub ⟨w, hw, rfl⟩),
        ← hΨderiv (Ψ.symm w) (Ψ.map_target (hδ_tgt hw)), h2, sub_self]
    intro w hw
    have hnorm : ‖g w - g 0‖ ≤ 0 * ‖w - 0‖ :=
      (convex_ball (0 : ℂ) δ).norm_image_sub_le_of_norm_fderiv_le hg_diff
        (fun z hz ↦ by rw [hg_fderiv z hz, norm_zero]) (Metric.mem_ball_self hδ_pos) hw
    have hgw : g w = g 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hnorm))
    have hg0 : g 0 = F x := by simp [g, ← hΨx, Ψ.left_inv hxΨ]
    exact hgw.trans hg0
  refine ⟨Ψ, δ, hδ_pos, hδ_tgt, hV_sub, hxV, hΨtgt ▸ hΨsymmcd, hΨtgt ▸ hΨmap, ?_⟩
  rintro y ⟨w, hw, rfl⟩
  have h1 := hdiff_const w hw
  rw [Ψ.right_inv (hδ_tgt hw)]
  linear_combination h1

/-- Any `C^1` chart `Φ : OpenPartialHomeomorph S₀ ℂ` on a regular open set whose derivative equals
`α.complexCovector` pushes forward `(areaMeasure α).restrict Φ.source` to
`volume.restrict Φ.target`. -/
private lemma map_flatChart_areaMeasure_eq_volume [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) (Φ : OpenPartialHomeomorph S₀ ℂ)
    (hreg : Φ.source ⊆ (Set.range p₀)ᶜ)
    (hcd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ Φ.source)
    (hderiv : ∀ x ∈ Φ.source, ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x v = α.complexCovector x v) :
    Measure.map Φ ((areaMeasure α).restrict Φ.source) = volume.restrict Φ.target := by
  by_cases hne : Φ.target.Nonempty
  · have hloc : ∀ y ∈ Φ.target,
        ∃ W : Set ℂ, IsOpen W ∧ y ∈ W ∧ W ⊆ Φ.target ∧
          ∀ E : Set S₀, MeasurableSet E → E ⊆ Φ.symm '' W →
            areaMeasure α E = volume (Φ '' E) := by
      intro y hy
      have hxU : Φ.symm y ∈ Φ.source := Φ.map_target hy
      obtain ⟨Ψ, δ, hδ, hδ_tgt, _, hxV, _, hΨmap, hF_eq⟩ :=
        exists_local_flatChart_add_const α Φ.open_source hreg hcd hderiv hxU
      let V₀ : Set S₀ := Ψ.symm '' Metric.ball (0 : ℂ) δ
      have hV₀_open : IsOpen V₀ := Ψ.symm.isOpen_image_of_subset_source Metric.isOpen_ball hδ_tgt
      let W : Set ℂ := Φ.target ∩ Φ.symm ⁻¹' V₀
      have hW_open : IsOpen W := Φ.continuousOn_symm.isOpen_inter_preimage Φ.open_target hV₀_open
      refine ⟨W, hW_open, ⟨hy, hxV⟩, Set.inter_subset_left, fun E hE hEW ↦ ?_⟩
      have hEV₀ : E ⊆ V₀ := by
        rintro x hx; obtain ⟨z, hz, rfl⟩ := hEW hx; exact hz.2
      have hE_src : E ⊆ Ψ.source := fun x hx ↦ by
        obtain ⟨z, hz, rfl⟩ := hEV₀ hx; exact Ψ.map_target (hδ_tgt hz)
      have hΨE_meas : MeasurableSet (Ψ '' E) := by
        have hEq : Ψ '' E = Ψ.symm ⁻¹' E ∩ Ψ.target := by
          ext z; constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨show Ψ.symm (Ψ x) ∈ E by rwa [Ψ.left_inv (hE_src hx)],
              Ψ.map_source (hE_src hx)⟩
          · rintro ⟨hz1, hz2⟩; exact ⟨Ψ.symm z, hz1, Ψ.right_inv hz2⟩
        rw [hEq]
        have hsub :
            Ψ.symm ⁻¹' E ∩ Ψ.target = Subtype.val '' (Ψ.target.domRestrict Ψ.symm ⁻¹' E) := by
          ext z; constructor
          · rintro ⟨h1, h2⟩; exact ⟨⟨z, h2⟩, h1, rfl⟩
          · rintro ⟨⟨z, h2⟩, h1, rfl⟩; exact ⟨h1, h2⟩
        rw [hsub]
        exact (MeasurableEmbedding.subtype_coe Ψ.open_target.measurableSet).measurableSet_image.mpr
          (hE.preimage Ψ.continuousOn_symm.domRestrict.measurable)
      have hΨ_aem : AEMeasurable Ψ ((areaMeasure α).restrict Ψ.source) :=
        Ψ.continuousOn.aemeasurable Ψ.open_source.measurableSet
      have h1 : areaMeasure α E = volume (Ψ '' E) := by
        have hpre : Ψ ⁻¹' (Ψ '' E) ∩ Ψ.source = E := by
          ext x; constructor
          · rintro ⟨⟨z, hz, hzy⟩, hx⟩; rwa [← Ψ.injOn (hE_src hz) hx hzy]
          · intro hx; exact ⟨⟨x, hx, rfl⟩, hE_src hx⟩
        have himg : Ψ '' E ∩ Ψ.target = Ψ '' E :=
          Set.inter_eq_left.mpr (by rintro _ ⟨x, hx, rfl⟩; exact Ψ.map_source (hE_src hx))
        calc areaMeasure α E
            = ((areaMeasure α).restrict Ψ.source) (Ψ ⁻¹' (Ψ '' E)) := by
              rw [Measure.restrict_apply' Ψ.open_source.measurableSet, hpre]
          _ = Measure.map Ψ ((areaMeasure α).restrict Ψ.source) (Ψ '' E) :=
              (Measure.map_apply_of_aemeasurable hΨ_aem hΨE_meas).symm
          _ = volume.restrict Ψ.target (Ψ '' E) := by rw [hΨmap]
          _ = volume (Ψ '' E) := by
              rw [Measure.restrict_apply' Ψ.open_target.measurableSet, himg]
      have h2 : Φ '' E = (fun z ↦ z - Φ (Φ.symm y)) ⁻¹' (Ψ '' E) := by
        ext z; constructor
        · rintro ⟨x, hx, rfl⟩
          rw [Set.mem_preimage, hF_eq x (hEV₀ hx), add_sub_cancel_right]
          exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, hxz⟩
          exact ⟨x, hx, by rw [hF_eq x (hEV₀ hx), hxz, sub_add_cancel]⟩
      rw [h1, h2]
      have h3 : (fun z ↦ z - Φ (Φ.symm y)) = fun z ↦ z + (-Φ (Φ.symm y)) := by funext z; ring
      rw [h3, MeasureTheory.measure_preimage_add_right]
    choose W hW_open hyW hW_sub hW_meas using hloc
    let W' : Φ.target → Set ℂ := fun p ↦ W p.1 p.2
    obtain ⟨I, hI_count, hI_cov⟩ :=
      TopologicalSpace.isOpen_iUnion_countable W' (fun p ↦ hW_open p.1 p.2)
    have hcov_tgt : Φ.target = ⋃ p ∈ I, W' p := by
      refine Set.Subset.antisymm ?_ ?_
      · intro y hy
        have : y ∈ ⋃ p : Φ.target, W' p := Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyW y hy⟩
        rwa [← hI_cov] at this
      · rw [hI_cov]; exact Set.iUnion_subset fun p ↦ hW_sub p.1 p.2
    have hI_ne : I.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      obtain ⟨y₀, hy₀⟩ := hne
      rw [hcov_tgt, h] at hy₀; simp at hy₀
    obtain ⟨seq, hseq_range⟩ := hI_count.exists_eq_range hI_ne
    let B : ℕ → Set ℂ := fun n ↦ W' (seq n)
    have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦ (hW_open (seq n).1 (seq n).2).measurableSet
    let D : ℕ → Set ℂ := disjointed B
    have hD_meas : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hB_meas
    have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed B
    have hD_union : ⋃ n, D n = Φ.target := by
      rw [iUnion_disjointed, hcov_tgt, hseq_range]
      ext z; simp [B]
    have hD_sub : ∀ n, D n ⊆ Φ.target := fun n ↦
      (disjointed_subset B n).trans (hW_sub (seq n).1 (seq n).2)
    let U_n : ℕ → Set S₀ := fun n ↦ Φ.symm '' D n
    have hUn_meas : ∀ n, MeasurableSet (U_n n) := fun n ↦ by
      have hEq : U_n n = Φ ⁻¹' D n ∩ Φ.source := by
        ext x; constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨show Φ (Φ.symm w) ∈ D n by rw [Φ.right_inv (hD_sub n hw)]; exact hw,
            Φ.map_target (hD_sub n hw)⟩
        · rintro ⟨h1, h2⟩; exact ⟨Φ x, h1, Φ.left_inv h2⟩
      rw [hEq]
      have hsub : Φ ⁻¹' D n ∩ Φ.source = Subtype.val '' (Φ.source.domRestrict Φ ⁻¹' D n) := by
        ext x; constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
        · rintro ⟨⟨x, h2⟩, h1, rfl⟩; exact ⟨h1, h2⟩
      rw [hsub]
      exact (MeasurableEmbedding.subtype_coe Φ.open_source.measurableSet).measurableSet_image.mpr
        ((hD_meas n).preimage Φ.continuousOn.domRestrict.measurable)
    have hUn_disj : Pairwise (Function.onFun Disjoint U_n) := fun i j hij ↦
      Set.disjoint_left.mpr fun x ⟨wi, hwi, hi⟩ ⟨wj, hwj, hj⟩ ↦ by
        have hweq : wi = wj := Φ.symm.injOn (hD_sub i hwi) (hD_sub j hwj) (hi.trans hj.symm)
        exact Set.disjoint_left.mp (hD_disj hij) hwi (hweq ▸ hwj)
    have hUn_union : ⋃ n, U_n n = Φ.source := by
      rw [← Set.image_iUnion, hD_union, Φ.symm_image_target_eq_source]
    have hΦ_aem : AEMeasurable Φ ((areaMeasure α).restrict Φ.source) :=
      Φ.continuousOn.aemeasurable Φ.open_source.measurableSet
    ext A hA
    rw [Measure.map_apply_of_aemeasurable hΦ_aem hA,
      Measure.restrict_apply' Φ.open_source.measurableSet,
      Measure.restrict_apply' Φ.open_target.measurableSet]
    have hpre_meas : ∀ n, MeasurableSet (Φ ⁻¹' A ∩ U_n n) := fun n ↦ by
      have hEq : Φ ⁻¹' A ∩ U_n n = (Φ ⁻¹' A ∩ Φ.source) ∩ U_n n := by
        ext x; constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hUn_union ▸ Set.mem_iUnion.mpr ⟨n, h2⟩⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      rw [hEq]
      have hpreU : MeasurableSet (Φ ⁻¹' A ∩ Φ.source) := by
        have hsub : Φ ⁻¹' A ∩ Φ.source = Subtype.val '' (Φ.source.domRestrict Φ ⁻¹' A) := by
          ext x; constructor
          · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
          · rintro ⟨⟨x, h2⟩, h1, rfl⟩; exact ⟨h1, h2⟩
        rw [hsub]
        exact (MeasurableEmbedding.subtype_coe Φ.open_source.measurableSet).measurableSet_image.mpr
          (hA.preimage Φ.continuousOn.domRestrict.measurable)
      exact hpreU.inter (hUn_meas n)
    have himg_meas : ∀ n, MeasurableSet (Φ '' (Φ ⁻¹' A ∩ U_n n)) := fun n ↦ by
      have hEq : Φ '' (Φ ⁻¹' A ∩ U_n n) = Φ.symm ⁻¹' (Φ ⁻¹' A ∩ U_n n) ∩ Φ.target := by
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩
          have hxU : x ∈ Φ.source := hUn_union ▸ Set.mem_iUnion.mpr ⟨n, hx.2⟩
          exact ⟨show Φ.symm (Φ x) ∈ Φ ⁻¹' A ∩ U_n n by rwa [Φ.left_inv hxU], Φ.map_source hxU⟩
        · rintro ⟨h1, h2⟩; exact ⟨Φ.symm y, h1, Φ.right_inv h2⟩
      rw [hEq]
      have hsub : Φ.symm ⁻¹' (Φ ⁻¹' A ∩ U_n n) ∩ Φ.target =
          Subtype.val '' (Φ.target.domRestrict Φ.symm ⁻¹' (Φ ⁻¹' A ∩ U_n n)) := by
        ext y; constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨y, h2⟩, h1, rfl⟩
        · rintro ⟨⟨y, h2⟩, h1, rfl⟩; exact ⟨h1, h2⟩
      rw [hsub]
      have hme := MeasurableEmbedding.subtype_coe Φ.open_target.measurableSet
      exact hme.measurableSet_image.mpr
        ((hpre_meas n).preimage Φ.continuousOn_symm.domRestrict.measurable)
    have hdisj_pre : Pairwise (Function.onFun Disjoint fun n ↦ Φ ⁻¹' A ∩ U_n n) := fun i j hij ↦
      (hUn_disj hij).mono Set.inter_subset_right Set.inter_subset_right
    have hdisj_img : Pairwise (Function.onFun Disjoint fun n ↦ Φ '' (Φ ⁻¹' A ∩ U_n n)) :=
      fun i j hij ↦ Set.disjoint_left.mpr fun y ⟨xi, hxi, hi⟩ ⟨xj, hxj, hj⟩ ↦ by
        have hxiU : xi ∈ Φ.source := hUn_union ▸ Set.mem_iUnion.mpr ⟨i, hxi.2⟩
        have hxjU : xj ∈ Φ.source := hUn_union ▸ Set.mem_iUnion.mpr ⟨j, hxj.2⟩
        have hxeq : xi = xj := Φ.injOn hxiU hxjU (hi.trans hj.symm)
        exact Set.disjoint_left.mp (hUn_disj hij) hxi.2 (hxeq ▸ hxj.2)
    have hlhs : Φ ⁻¹' A ∩ Φ.source = ⋃ n, (Φ ⁻¹' A ∩ U_n n) := by
      rw [← Set.inter_iUnion, hUn_union]
    have hrhs : A ∩ Φ.target = ⋃ n, Φ '' (Φ ⁻¹' A ∩ U_n n) := by
      rw [← Set.image_iUnion, ← hlhs]
      ext y; constructor
      · rintro ⟨hyA, hyT⟩
        exact ⟨Φ.symm y, ⟨show Φ (Φ.symm y) ∈ A by rwa [Φ.right_inv hyT], Φ.map_target hyT⟩,
          Φ.right_inv hyT⟩
      · rintro ⟨x, ⟨hxA, hxU⟩, rfl⟩; exact ⟨hxA, Φ.map_source hxU⟩
    rw [hlhs, hrhs, measure_iUnion hdisj_pre hpre_meas, measure_iUnion hdisj_img himg_meas]
    congr 1; funext n
    exact hW_meas (seq n).1 (seq n).2 (Φ ⁻¹' A ∩ U_n n) (hpre_meas n)
      (Set.inter_subset_right.trans (Set.image_mono (disjointed_subset B n)))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsrc : Φ.source = ∅ := by rw [← Φ.symm_image_target_eq_source, hne, Set.image_empty]
    rw [hsrc, hne, Measure.restrict_empty, Measure.restrict_empty, Measure.map_zero]

/-- On any set `U` mapped by an atlas chart `c` into `Metric.ball z₀ r_c ⊆ c.target`, the
composite `x ↦ radialPrimitive α c z₀ (c x)` is `C^1` and has manifold derivative
`α.complexCovector`. -/
private lemma radialPrimitive_comp_chart_contMDiff_and_deriv
    (α : TranslationStructure S₀ p₀ κ) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ atlas ℂ S₀) {z₀ : ℂ} {r_c : ℝ}
    (hr_c_ball : Metric.ball z₀ r_c ⊆ c.target) {U : Set S₀}
    (hU_c : ∀ x ∈ U, x ∈ c.source ∧ c x ∈ Metric.ball z₀ r_c) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun x ↦ radialPrimitive α c z₀ (c x)) U ∧
    ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x ↦ radialPrimitive α c z₀ (c x)) x v =
        α.complexCovector x v := by
  refine ⟨?_, ?_⟩
  · intro x hx
    have hrad_cd : ContDiffAt ℝ 1 (radialPrimitive α c z₀) (c x) :=
      contDiffAt_one_iff.mpr ⟨chartComplexCovector α c, Metric.ball z₀ r_c,
        Metric.isOpen_ball.mem_nhds (hU_c x hx).2,
        (continuousOn_chartComplexCovector α hc).mono hr_c_ball,
        fun z hz ↦ hasFDerivAt_radialPrimitive α hc hr_c_ball hz⟩
    have hc_cd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c x :=
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
        (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp) x (hU_c x hx).1).contMDiffAt
        (c.open_source.mem_nhds (hU_c x hx).1)
    exact ((contMDiffAt_iff_contDiffAt.mpr hrad_cd).comp x hc_cd).contMDiffWithinAt
  · intro x hx v
    obtain ⟨hsrc, hbal⟩ := hU_c x hx
    have hc_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c x :=
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
        (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp) x hsrc).mdifferentiableWithinAt
        one_ne_zero).mdifferentiableAt (c.open_source.mem_nhds hsrc)
    have hrad_hd := hasFDerivAt_radialPrimitive α hc hr_c_ball hbal
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) x
      hrad_hd.differentiableAt.mdifferentiableAt hc_md
    have h1 := congrArg
      (fun M ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) (radialPrimitive α c z₀ (c x)) (M v)) hcomp
    have h1' : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y ↦ radialPrimitive α c z₀ (c y)) x v =
        chartComplexCovector α c (c x)
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c x v)) := by
      change NormedSpace.fromTangentSpace (𝕜 := ℝ) (radialPrimitive α c z₀ (c x))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (radialPrimitive α c z₀ ∘ c) x v) = _
      rw [h1, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, hrad_hd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    rw [h1', chartComplexCovector_apply, ContinuousLinearEquiv.symm_apply_apply]
    have hcsymm_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c x) :=
      (((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
        (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp) (c x)
          (hr_c_ball hbal)).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
        (c.open_target.mem_nhds (hr_c_ball hbal))
    have hev : (c.symm : ℂ → S₀) ∘ (c : S₀ → ℂ) =ᶠ[𝓝 x] id := by
      filter_upwards [c.open_source.mem_nhds hsrc] with z hz; exact c.left_inv hz
    have hc2 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ))
      (g := (c.symm : ℂ → S₀)) (f := (c : S₀ → ℂ)) x hcsymm_md hc_md
    have hlr : c.symm (c x) = x := c.left_inv hsrc
    have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c x v) =
        cast (congrArg (TangentSpace 𝓘(ℝ, ℂ)) hlr.symm) v := by
      have h2' := congrArg (fun M ↦ M v) (hc2.symm.trans (hev.mfderiv_eq.trans mfderiv_id))
      simp only [ContinuousLinearMap.comp_apply] at h2'
      revert h2'
      generalize c.symm (c x) = y at hlr
      subst hlr
      intro h2'
      exact h2'
    have hpair : (⟨c.symm (c x),
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c x v)⟩ :
        (y : S₀) × TangentSpace 𝓘(ℝ, ℂ) y) = ⟨x, v⟩ :=
      Sigma.ext hlr (by dsimp only; rw [h2]; exact cast_heq _ _)
    exact congrArg (fun p : (y : S₀) × TangentSpace 𝓘(ℝ, ℂ) y ↦ α.complexCovector p.1 p.2) hpair

/-- Promote an injective `C^1` map `F : S₀ → ℂ` on a regular open set `U` whose derivative equals
`α.complexCovector` into an `OpenPartialHomeomorph S₀ ℂ` with `source = U` and `target = F '' U`. -/
private noncomputable def mkFlatChartOfInjective [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) {U : Set S₀} (hU : IsOpen U)
    (hreg : U ⊆ (Set.range p₀)ᶜ) {F : S₀ → ℂ}
    (hF_cd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F U)
    (hF_deriv : ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x v = α.complexCovector x v)
    (hF_inj : Set.InjOn F U) : OpenPartialHomeomorph S₀ ℂ where
  toFun := F
  invFun := Function.invFunOn F U
  source := U
  target := F '' U
  map_source' := fun x hx ↦ ⟨x, hx, rfl⟩
  map_target' := fun _ hy ↦ Function.invFunOn_mem hy
  left_inv' := fun x hx ↦
    hF_inj (Function.invFunOn_mem ⟨x, hx, rfl⟩) hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)
  right_inv' := fun _ hy ↦ Function.invFunOn_eq hy
  open_source := hU
  open_target := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hxU, rfl⟩
    obtain ⟨Ψ, δ, hδ, hδ_tgt, hV_sub, _, _, _, hF_eq⟩ :=
      exists_local_flatChart_add_const α hU hreg hF_cd hF_deriv hxU
    have hball_sub : Metric.ball (F x) δ ⊆ F '' U := by
      intro w hw
      have hsub0 : w - F x ∈ Metric.ball (0 : ℂ) δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hy_mem : Ψ.symm (w - F x) ∈ Ψ.symm '' Metric.ball (0 : ℂ) δ := ⟨w - F x, hsub0, rfl⟩
      refine ⟨Ψ.symm (w - F x), hV_sub hy_mem, ?_⟩
      rw [hF_eq _ hy_mem, Ψ.right_inv (hδ_tgt hsub0), sub_add_cancel]
    exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)) hball_sub
  continuousOn_toFun := hF_cd.continuousOn
  continuousOn_invFun := by
    intro y hy
    obtain ⟨x, hxU, rfl⟩ := hy
    obtain ⟨Ψ, δ, hδ, hδ_tgt, hV_sub, _, hΨsymmcd, _, hF_eq⟩ :=
      exists_local_flatChart_add_const α hU hreg hF_cd hF_deriv hxU
    have hev : Function.invFunOn F U =ᶠ[𝓝 (F x)] fun w ↦ Ψ.symm (w - F x) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with w hw
      have hsub0 : w - F x ∈ Metric.ball (0 : ℂ) δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hy_mem : Ψ.symm (w - F x) ∈ Ψ.symm '' Metric.ball (0 : ℂ) δ :=
        ⟨w - F x, hsub0, rfl⟩
      have hFw : F (Ψ.symm (w - F x)) = w := by
        rw [hF_eq _ hy_mem, Ψ.right_inv (hδ_tgt hsub0), sub_add_cancel]
      exact hF_inj (Function.invFunOn_mem ⟨_, hV_sub hy_mem, hFw⟩) (hV_sub hy_mem)
        ((Function.invFunOn_eq ⟨_, hV_sub hy_mem, hFw⟩).trans hFw.symm)
    have hcont : ContinuousAt (fun w ↦ Ψ.symm (w - F x)) (F x) := by
      have h0 : ContinuousAt Ψ.symm (0 : ℂ) :=
        (hΨsymmcd.continuousOn).continuousAt
          (Ψ.open_target.mem_nhds (hδ_tgt (Metric.mem_ball_self hδ)))
      have hsub_cont : ContinuousAt (fun w : ℂ ↦ w - F x) (F x) :=
        (continuous_id.sub continuous_const).continuousAt
      have h0' : ContinuousAt Ψ.symm (F x - F x) := by rwa [sub_self]
      exact ContinuousAt.comp (g := Ψ.symm) (f := fun w : ℂ ↦ w - F x) h0' hsub_cont
    exact (hcont.congr hev.symm).continuousWithinAt

/-- The inverse of `mkFlatChartOfInjective` is `C^1` on its target. -/
private lemma contMDiffOn_symm_mkFlatChartOfInjective [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) {U : Set S₀} (hU : IsOpen U)
    (hreg : U ⊆ (Set.range p₀)ᶜ) {F : S₀ → ℂ}
    (hF_cd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F U)
    (hF_deriv : ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x v = α.complexCovector x v)
    (hF_inj : Set.InjOn F U) :
    let Φ := mkFlatChartOfInjective α hU hreg hF_cd hF_deriv hF_inj
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ.symm Φ.target := by
  dsimp only
  set Φ := mkFlatChartOfInjective α hU hreg hF_cd hF_deriv hF_inj
  intro y hy
  have hxU : Φ.symm y ∈ U := Φ.map_target hy
  obtain ⟨Ψ, δ, hδ, hδ_tgt, hV_sub, _, hΨsymmcd, _, hF_eq⟩ :=
    exists_local_flatChart_add_const α hU hreg hF_cd hF_deriv hxU
  have hFy : F (Φ.symm y) = y := Φ.right_inv hy
  have hev : Φ.symm =ᶠ[𝓝 y] fun w ↦ Ψ.symm (w - y) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with w hw
    have hsub0 : w - y ∈ Metric.ball (0 : ℂ) δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hy_mem : Ψ.symm (w - y) ∈ Ψ.symm '' Metric.ball (0 : ℂ) δ := ⟨w - y, hsub0, rfl⟩
    have hFw : Φ (Ψ.symm (w - y)) = w := by
      change F (Ψ.symm (w - y)) = w
      rw [hF_eq _ hy_mem, hFy, Ψ.right_inv (hδ_tgt hsub0), sub_add_cancel]
    calc Φ.symm w = Φ.symm (Φ (Ψ.symm (w - y))) := by rw [hFw]
      _ = Ψ.symm (w - y) := Φ.left_inv (hV_sub hy_mem)
  have hcd0 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun w ↦ Ψ.symm (w - y)) y := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Ψ.symm 0 :=
      (hΨsymmcd 0 (hδ_tgt (Metric.mem_ball_self hδ))).contMDiffAt
        (Ψ.open_target.mem_nhds (hδ_tgt (Metric.mem_ball_self hδ)))
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun w : ℂ ↦ w - y) y :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.sub contDiffAt_const)
    have h1' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Ψ.symm ((fun w : ℂ ↦ w - y) y) := by
      simpa using h1
    exact ContMDiffAt.comp (g := Ψ.symm) (f := fun w : ℂ ↦ w - y) y h1' h2
  exact (hcd0.congr_of_eventuallyEq hev).contMDiffWithinAt

/-- **Uniform Flat Charts for a Continuous Family**: around any regular point `x₀ ∉ Set.range p₀`
and parameter `t₀`, a continuous family `β` admits a common regular open domain `U ∋ x₀`, an open
parameter neighborhood `U_T ∋ t₀`, a radius `r > 0`, and flat charts
`Φ t : OpenPartialHomeomorph S₀ ℂ` on `U` that are jointly continuous (together with their inverses
on `Metric.closedBall 0 r`), cover `Metric.closedBall 0 r`, have derivative
`(β t).complexCovector`, and push `areaMeasure (β t)` forward to Lebesgue measure. -/
theorem exists_uniform_flatChart_of_continuousFamily
    [MeasurableSpace S₀] [BorelSpace S₀]
    {T : Type*} [TopologicalSpace T]
    {β : T → TranslationStructure S₀ p₀ κ} (hβ : TranslationStructure.IsContinuousFamily β)
    (t₀ : T) {x₀ : S₀} (hx₀ : x₀ ∉ Set.range p₀) :
    ∃ U : Set S₀, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ (Set.range p₀)ᶜ ∧
    ∃ U_T : Set T, IsOpen U_T ∧ t₀ ∈ U_T ∧
    ∃ r : ℝ, 0 < r ∧
    ∃ Φ : T → OpenPartialHomeomorph S₀ ℂ,
      ContinuousOn (fun p : T × S₀ ↦ Φ p.1 p.2) (U_T ×ˢ U) ∧
      ContinuousOn (fun p : T × ℂ ↦ (Φ p.1).symm p.2) (U_T ×ˢ Metric.closedBall (0 : ℂ) r) ∧
      ∀ t ∈ U_T,
        (Φ t).source = U ∧
        Φ t x₀ = 0 ∧
        Metric.closedBall (0 : ℂ) r ⊆ (Φ t).target ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (Φ t) U ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (Φ t).symm (Φ t).target ∧
        (∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Φ t) x v = (β t).complexCovector x v) ∧
        Measure.map (Φ t) ((areaMeasure (β t)).restrict U) = volume.restrict (Φ t).target := by
  obtain ⟨Φ₀, R₀, hR₀_pos, hx₀Φ₀, hΦ₀x₀, hΦ₀reg, hΦ₀tgt, hΦ₀cd, hΦ₀symmcd, hΦ₀deriv, _⟩ :=
    exists_flatChart (β t₀) hx₀
  let c := chartAt ℂ x₀
  set z₀ : ℂ := c x₀
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ x₀
  have hz₀_tgt : z₀ ∈ c.target := c.map_source (mem_chart_source ℂ x₀)
  obtain ⟨r_c, hr_c_pos, hr_c_ball⟩ := Metric.isOpen_iff.mp c.open_target z₀ hz₀_tgt
  have hW_open : IsOpen (Φ₀.target ∩ Φ₀.symm ⁻¹' (c.source ∩ c ⁻¹' Metric.ball z₀ r_c)) :=
    Φ₀.continuousOn_symm.isOpen_inter_preimage Φ₀.open_target
      (c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball)
  have h0_W : (0 : ℂ) ∈ Φ₀.target ∩ Φ₀.symm ⁻¹' (c.source ∩ c ⁻¹' Metric.ball z₀ r_c) := by
    refine ⟨by rw [hΦ₀tgt]; exact Metric.mem_ball_self hR₀_pos, ?_, ?_⟩
    · simp only [← hΦ₀x₀, Φ₀.left_inv hx₀Φ₀]
      exact mem_chart_source ℂ x₀
    · simp [← hΦ₀x₀, Φ₀.left_inv hx₀Φ₀, z₀, Metric.mem_ball_self hr_c_pos]
  obtain ⟨R₁, hR₁_pos, hR₁_W⟩ := Metric.isOpen_iff.mp hW_open 0 h0_W
  have hR₁_tgt : Metric.ball (0 : ℂ) R₁ ⊆ Φ₀.target :=
    hR₁_W.trans Set.inter_subset_left
  let φ : ℂ → ℂ := fun w ↦ c (Φ₀.symm w)
  have hφ_cd : ContDiffOn ℝ 1 φ (Metric.ball (0 : ℂ) R₁) := by
    have hc_cd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c c.source :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
        (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp)
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ₀.symm (Metric.ball (0 : ℂ) R₁) :=
      hΦ₀symmcd.mono (hΦ₀tgt ▸ hR₁_tgt)
    exact contMDiffOn_iff_contDiffOn.mp
      (hc_cd.comp h1 (fun w hw ↦ (hR₁_W hw).2.1))
  let F : T → S₀ → ℂ := fun t x ↦ radialPrimitive (β t) c z₀ (c x)
  let G : T → ℂ → ℂ := fun t w ↦ F t (Φ₀.symm w)
  let L : T → ℂ → (ℂ →L[ℝ] ℂ) := fun t w ↦
    (chartComplexCovector (β t) c (φ w)).comp (fderiv ℝ φ w)
  have hG_hasFDeriv : ∀ t (w : ℂ), w ∈ Metric.ball (0 : ℂ) R₁ →
      HasFDerivAt (G t) (L t w) w := fun t w hw ↦ by
    have hφ_at : DifferentiableAt ℝ φ w :=
      ((hφ_cd w hw).contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt one_ne_zero
    exact (hasFDerivAt_radialPrimitive (β t) hc hr_c_ball (hR₁_W hw).2.2).comp w hφ_at.hasFDerivAt
  have hL_t₀ : ∀ w ∈ Metric.ball (0 : ℂ) R₁, L t₀ w = ContinuousLinearMap.id ℝ ℂ := fun w hw ↦ by
    ext v
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      chartComplexCovector_apply]
    have hsrc : Φ₀.symm w ∈ c.source := (hR₁_W hw).2.1
    have hcsymm_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (φ w) :=
      (((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
        (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp) (φ w)
          (hr_c_ball (hR₁_W hw).2.2)).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
        (c.open_target.mem_nhds (hr_c_ball (hR₁_W hw).2.2))
    have hφ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ w :=
      (((hφ_cd w hw).contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt
        one_ne_zero).mdifferentiableAt
    have hev : c.symm ∘ φ =ᶠ[𝓝 w] Φ₀.symm := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
      exact c.left_inv (hR₁_W hz).2.1
    have hc1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) w hcsymm_md hφ_md
    have hfv : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ w)).symm (fderiv ℝ φ w v) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ w ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v) := by
      rw [mfderiv_eq_fderiv]; simp
    have hmv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (φ w)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ w)).symm (fderiv ℝ φ w v)) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₀.symm w ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v) := by
      rw [hfv]
      have h1 := congrArg (fun M ↦ M ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v))
        (hev.mfderiv_eq.symm.trans hc1)
      simp only [ContinuousLinearMap.comp_apply] at h1
      exact h1.symm
    rw [hmv, c.left_inv hsrc, ← hΦ₀deriv (Φ₀.symm w) (Φ₀.map_target (hR₁_tgt hw))]
    have hΦ₀_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₀ (Φ₀.symm w) :=
      ((hΦ₀cd (Φ₀.symm w) (Φ₀.map_target (hR₁_tgt hw))).mdifferentiableWithinAt
        one_ne_zero).mdifferentiableAt (Φ₀.open_source.mem_nhds (Φ₀.map_target (hR₁_tgt hw)))
    have hΦ₀s_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₀.symm w :=
      ((hΦ₀symmcd w (hΦ₀tgt ▸ hR₁_tgt hw)).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
        (Metric.isOpen_ball.mem_nhds (hΦ₀tgt ▸ hR₁_tgt hw))
    have hev2 : (Φ₀ : S₀ → ℂ) ∘ (Φ₀.symm : ℂ → S₀) =ᶠ[𝓝 w] id := by
      filter_upwards [Φ₀.open_target.mem_nhds (hR₁_tgt hw)] with z hz; exact Φ₀.right_inv hz
    have hc2 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ))
      (g := (Φ₀ : S₀ → ℂ)) (f := (Φ₀.symm : ℂ → S₀)) w hΦ₀_md hΦ₀s_md
    have h2 := congrArg (fun M ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) w
      (M ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)))
      (hc2.symm.trans (hev2.mfderiv_eq.trans mfderiv_id))
    simp only [ContinuousLinearMap.comp_apply] at h2
    exact h2
  have hL_cont : ContinuousOn (fun p : T × ℂ ↦ L p.1 p.2)
      (Set.univ ×ˢ Metric.ball (0 : ℂ) R₁) := by
    have hcov := continuousOn_chartComplexCovector_of_continuousFamily hβ hc
    have hsnd : ContinuousOn (Prod.snd : T × ℂ → ℂ) (Set.univ ×ˢ Metric.ball (0 : ℂ) R₁) :=
      continuousOn_snd
    have h1 : ContinuousOn (fun p : T × ℂ ↦ chartComplexCovector (β p.1) c (φ p.2))
        (Set.univ ×ˢ Metric.ball (0 : ℂ) R₁) :=
      hcov.comp (continuousOn_fst.prodMk (hφ_cd.continuousOn.comp hsnd (fun p hp ↦ hp.2)))
        (fun p hp ↦ ⟨trivial, hr_c_ball (hR₁_W hp.2).2.2⟩)
    have h2 : ContinuousOn (fun p : T × ℂ ↦ fderiv ℝ φ p.2)
        (Set.univ ×ˢ Metric.ball (0 : ℂ) R₁) := by
      have hf : ContinuousOn (fderiv ℝ φ) (Metric.ball (0 : ℂ) R₁) := fun w hw ↦
        (((hφ_cd w hw).contDiffAt (Metric.isOpen_ball.mem_nhds hw)).continuousAt_fderiv
          one_ne_zero).continuousWithinAt
      exact hf.comp hsnd (fun p hp ↦ hp.2)
    have hcomp_cont : Continuous (fun q : (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) ↦ q.1.comp q.2) :=
      (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).continuous₂
    exact hcomp_cont.comp_continuousOn (h1.prodMk h2)
  let r : ℝ := R₁ / 5
  have hr_pos : 0 < r := by positivity
  have h2r_lt : 2 * r < R₁ := by simp [r]; linarith
  let good : Set (T × ℂ) := Set.univ ×ˢ Metric.ball (0 : ℂ) R₁ ∩
    {p : T × ℂ | ‖L p.1 p.2 - ContinuousLinearMap.id ℝ ℂ‖ < (1 / 3 : ℝ)}
  have hopen_good : IsOpen good := by
    have hnorm : ContinuousOn (fun p : T × ℂ ↦ ‖L p.1 p.2 - ContinuousLinearMap.id ℝ ℂ‖)
        (Set.univ ×ˢ Metric.ball (0 : ℂ) R₁) :=
      continuous_norm.comp_continuousOn (hL_cont.sub continuousOn_const)
    exact hnorm.isOpen_inter_preimage (isOpen_univ.prod Metric.isOpen_ball)
      (isOpen_Iio (a := (1 / 3 : ℝ)))
  have htube : {t₀} ×ˢ Metric.closedBall (0 : ℂ) (2 * r) ⊆ good := by
    rintro ⟨t, w⟩ ⟨ht, hw⟩
    rw [Set.mem_singleton_iff] at ht; subst ht
    have hw_ball : w ∈ Metric.ball (0 : ℂ) R₁ := Metric.closedBall_subset_ball h2r_lt hw
    refine ⟨⟨trivial, hw_ball⟩, ?_⟩
    change ‖L t w - ContinuousLinearMap.id ℝ ℂ‖ < (1 / 3 : ℝ)
    rw [hL_t₀ w hw_ball, sub_self, norm_zero]; norm_num
  obtain ⟨U_T, V, hU_T, _, ht₀U, hclV, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) (2 * r))
      hopen_good htube
  have hL_bound : ∀ t ∈ U_T, ∀ w ∈ Metric.closedBall (0 : ℂ) (2 * r),
      ‖L t w - ContinuousLinearMap.id ℝ ℂ‖ ≤ (1 / 3 : ℝ) := fun t ht w hw ↦
    (hprod (Set.mk_mem_prod ht (hclV hw))).2.le
  have hH_lip : ∀ t ∈ U_T, ∀ w₁ ∈ Metric.closedBall (0 : ℂ) (2 * r),
      ∀ w₂ ∈ Metric.closedBall (0 : ℂ) (2 * r),
      ‖(G t w₁ - w₁) - (G t w₂ - w₂)‖ ≤ (1 / 3 : ℝ) * ‖w₁ - w₂‖ := by
    intro t ht w₁ hw₁ w₂ hw₂
    have hdiff : ∀ w ∈ Metric.closedBall (0 : ℂ) (2 * r),
        DifferentiableAt ℝ (fun z ↦ G t z - z) w := fun w hw ↦
      ((hG_hasFDeriv t w (Metric.closedBall_subset_ball h2r_lt hw)).sub
        (hasFDerivAt_id w)).differentiableAt
    have hbd : ∀ w ∈ Metric.closedBall (0 : ℂ) (2 * r),
        ‖fderiv ℝ (fun z ↦ G t z - z) w‖ ≤ (1 / 3 : ℝ) := fun w hw ↦ by
      have hf : (fun z : ℂ ↦ G t z - z) = G t - id := rfl
      rw [hf, ((hG_hasFDeriv t w (Metric.closedBall_subset_ball h2r_lt hw)).sub
        (hasFDerivAt_id w)).fderiv]
      exact hL_bound t ht w hw
    rw [norm_sub_rev (G t w₁ - w₁), norm_sub_rev w₁ w₂]
    exact (convex_closedBall (0 : ℂ) (2 * r)).norm_image_sub_le_of_norm_fderiv_le
      hdiff hbd hw₁ hw₂
  have hG_bilip : ∀ t ∈ U_T, ∀ w₁ ∈ Metric.closedBall (0 : ℂ) (2 * r),
      ∀ w₂ ∈ Metric.closedBall (0 : ℂ) (2 * r),
      (2 / 3 : ℝ) * ‖w₁ - w₂‖ ≤ ‖G t w₁ - G t w₂‖ := fun t ht w₁ hw₁ w₂ hw₂ ↦ by
    have h1 : ‖w₁ - w₂‖ ≤ ‖G t w₁ - G t w₂‖ + ‖(G t w₁ - w₁) - (G t w₂ - w₂)‖ := by
      have heq : w₁ - w₂ = (G t w₁ - G t w₂) - ((G t w₁ - w₁) - (G t w₂ - w₂)) := by ring
      rw [heq]; exact norm_sub_le _ _
    have h2 := hH_lip t ht w₁ hw₁ w₂ hw₂
    linarith
  let U : Set S₀ := Φ₀.symm '' Metric.ball (0 : ℂ) (2 * r)
  have hU_sub_Φ₀ : U ⊆ Φ₀.source := by
    rintro _ ⟨w, hw, rfl⟩
    exact Φ₀.map_target (hR₁_tgt (Metric.ball_subset_ball h2r_lt.le hw))
  have hU_reg : U ⊆ (Set.range p₀)ᶜ := hU_sub_Φ₀.trans hΦ₀reg
  have hU_open : IsOpen U :=
    Φ₀.symm.isOpen_image_of_subset_source Metric.isOpen_ball
      ((Metric.ball_subset_ball h2r_lt.le).trans hR₁_tgt)
  have hx₀U : x₀ ∈ U :=
    ⟨0, Metric.mem_ball_self (by positivity), by rw [← hΦ₀x₀, Φ₀.left_inv hx₀Φ₀]⟩
  have hU_c : ∀ x ∈ U, x ∈ c.source ∧ c x ∈ Metric.ball z₀ r_c := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hR₁_W (Metric.ball_subset_ball h2r_lt.le hw)).2
  have hFt_cd : ∀ t, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (F t) U := fun t ↦
    (radialPrimitive_comp_chart_contMDiff_and_deriv (β t) hc hr_c_ball hU_c).1
  have hFt_deriv : ∀ t, ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F t) x v = (β t).complexCovector x v := fun t ↦
    (radialPrimitive_comp_chart_contMDiff_and_deriv (β t) hc hr_c_ball hU_c).2
  have hFt_inj : ∀ t ∈ U_T, Set.InjOn (F t) U := by
    intro t ht x₁ hx₁ x₂ hx₂ heq
    obtain ⟨w₁, hw₁, rfl⟩ := hx₁
    obtain ⟨w₂, hw₂, rfl⟩ := hx₂
    have h0 := hG_bilip t ht w₁ (Metric.ball_subset_closedBall hw₁) w₂
      (Metric.ball_subset_closedBall hw₂)
    have hGeq : G t w₁ - G t w₂ = 0 := sub_eq_zero.mpr heq
    rw [hGeq, norm_zero] at h0
    have hw_eq : w₁ = w₂ := sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
    rw [hw_eq]
  have hFt_ball : ∀ t ∈ U_T, Metric.closedBall (0 : ℂ) r ⊆ F t '' U := by
    intro t ht
    have hG0 : G t 0 = 0 := by
      simp [G, F, ← hΦ₀x₀, Φ₀.left_inv hx₀Φ₀, z₀, radialPrimitive_self]
    have hsub := contraction_ball_subset_image (H := fun w ↦ G t w - w) (w₀ := 0) (δ := 2 * r)
      (by positivity) (hH_lip t ht)
    have hEq : (fun w ↦ w + (G t w - w)) = G t := funext fun w ↦ by ring
    rw [hEq, hG0, sub_zero, add_zero, mul_div_cancel_left₀ r two_ne_zero] at hsub
    intro y hy
    obtain ⟨w, hw, rfl⟩ := hsub hy
    exact ⟨Φ₀.symm w, ⟨w, hw, rfl⟩, rfl⟩
  let Φ : T → OpenPartialHomeomorph S₀ ℂ := fun t ↦
    @dite _ (t ∈ U_T) (Classical.propDecidable _)
      (fun ht ↦ mkFlatChartOfInjective (β t) hU_open hU_reg (hFt_cd t) (hFt_deriv t) (hFt_inj t ht))
      (fun _ ↦ Φ₀)
  have hΦ_eq : ∀ t (ht : t ∈ U_T),
      Φ t = mkFlatChartOfInjective (β t) hU_open hU_reg (hFt_cd t) (hFt_deriv t) (hFt_inj t ht) :=
    fun t ht ↦ dite_eq_left ht
  have hΦ_cont : ContinuousOn (fun p : T × S₀ ↦ Φ p.1 p.2) (U_T ×ˢ U) := by
    have hrad := continuousOn_radialPrimitive_of_continuousFamily hβ hc hr_c_pos hr_c_ball
    have hc_cont : ContinuousOn c U := c.continuousOn.mono fun x hx ↦ (hU_c x hx).1
    have hsndU : ContinuousOn (Prod.snd : T × S₀ → S₀) (U_T ×ˢ U) := continuousOn_snd
    have hpair_cont : ContinuousOn (fun p : T × S₀ ↦ (p.1, c p.2)) (U_T ×ˢ U) :=
      continuousOn_fst.prodMk (hc_cont.comp hsndU (fun p hp ↦ hp.2))
    have hF_cont := hrad.comp hpair_cont (fun p hp ↦ ⟨trivial, (hU_c p.2 hp.2).2⟩)
    exact hF_cont.congr fun p hp ↦ by rw [hΦ_eq p.1 hp.1]; rfl
  have hΦ_symm_cont :
      ContinuousOn (fun p : T × ℂ ↦ (Φ p.1).symm p.2) (U_T ×ˢ Metric.closedBall (0 : ℂ) r) := by
    let W : T × ℂ → ℂ := fun p ↦ Φ₀ ((Φ p.1).symm p.2)
    have hW_mem : ∀ p ∈ U_T ×ˢ Metric.closedBall (0 : ℂ) r, W p ∈ Metric.ball (0 : ℂ) (2 * r) := by
      intro p hp
      have hsrc : (Φ p.1).symm p.2 ∈ U := by
        rw [hΦ_eq p.1 hp.1]
        exact Function.invFunOn_mem (hFt_ball p.1 hp.1 hp.2)
      obtain ⟨w, hw, hweq⟩ := hsrc
      have : W p = w := by
        simp only [W, ← hweq, Φ₀.right_inv (hR₁_tgt (Metric.ball_subset_ball h2r_lt.le hw))]
      rwa [this]
    have hGW : ∀ p ∈ U_T ×ˢ Metric.closedBall (0 : ℂ) r, G p.1 (W p) = p.2 := by
      intro p hp
      have hsrc : (Φ p.1).symm p.2 ∈ U := by
        rw [hΦ_eq p.1 hp.1]; exact Function.invFunOn_mem (hFt_ball p.1 hp.1 hp.2)
      have h1 : Φ₀.symm (W p) = (Φ p.1).symm p.2 := Φ₀.left_inv (hU_sub_Φ₀ hsrc)
      change F p.1 (Φ₀.symm (W p)) = p.2
      rw [h1]
      have h2 : Φ p.1 ((Φ p.1).symm p.2) = p.2 :=
        (Φ p.1).right_inv (by rw [hΦ_eq p.1 hp.1]; exact hFt_ball p.1 hp.1 hp.2)
      rw [hΦ_eq p.1 hp.1] at h2 ⊢
      exact h2
    have hW_cont : ContinuousOn W (U_T ×ˢ Metric.closedBall (0 : ℂ) r) := by
      intro p₀ hp₀
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      have hGt_cont : ContinuousAt (fun t ↦ G t (W p₀)) p₀.1 := by
        have hrad := continuousOn_radialPrimitive_of_continuousFamily hβ hc hr_c_pos hr_c_ball
        have hmem : (p₀.1, φ (W p₀)) ∈ Set.univ ×ˢ Metric.ball z₀ r_c :=
          ⟨trivial, (hR₁_W (Metric.ball_subset_ball h2r_lt.le (hW_mem p₀ hp₀))).2.2⟩
        have hc0 := hrad.continuousAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds hmem)
        exact ContinuousAt.comp
          (g := fun q : T × ℂ ↦ radialPrimitive (β q.1) c z₀ q.2)
          (f := fun t ↦ (t, φ (W p₀)))
          hc0 (continuous_id.prodMk continuous_const).continuousAt
      have hev_t : ∀ᶠ t in 𝓝 p₀.1, ‖G t (W p₀) - G p₀.1 (W p₀)‖ < ε / 3 := by
        filter_upwards [hGt_cont.tendsto.eventually
          (Metric.ball_mem_nhds _ (show 0 < ε / 3 by linarith))] with t ht
        simpa [Metric.mem_ball, dist_eq_norm] using ht
      have hev_y : ∀ᶠ y in 𝓝 p₀.2, ‖y - p₀.2‖ < ε / 3 := by
        filter_upwards [Metric.ball_mem_nhds p₀.2 (show 0 < ε / 3 by linarith)] with y hy
        simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hnhds : {p : T × ℂ | ‖G p.1 (W p₀) - G p₀.1 (W p₀)‖ < ε / 3 ∧ ‖p.2 - p₀.2‖ < ε / 3} ∈
          𝓝 p₀ :=
        Filter.inter_mem (continuous_fst.continuousAt.preimage_mem_nhds hev_t)
          (continuous_snd.continuousAt.preimage_mem_nhds hev_y)
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with p ⟨ht, hy⟩ hp
      have hbl := hG_bilip p.1 hp.1 (W p) (Metric.ball_subset_closedBall (hW_mem p hp))
        (W p₀) (Metric.ball_subset_closedBall (hW_mem p₀ hp₀))
      rw [hGW p hp] at hbl
      have htri : ‖p.2 - G p.1 (W p₀)‖ ≤ ‖p.2 - p₀.2‖ + ‖G p.1 (W p₀) - G p₀.1 (W p₀)‖ := by
        have : p.2 - G p.1 (W p₀) = (p.2 - p₀.2) - (G p.1 (W p₀) - G p₀.1 (W p₀)) := by
          rw [hGW p₀ hp₀]; ring
        rw [this]; exact norm_sub_le _ _
      rw [dist_eq_norm]
      linarith
    have hcomp : ContinuousOn (fun p : T × ℂ ↦ Φ₀.symm (W p))
        (U_T ×ˢ Metric.closedBall (0 : ℂ) r) :=
      Φ₀.continuousOn_symm.comp hW_cont
        (fun p hp ↦ hR₁_tgt (Metric.ball_subset_ball h2r_lt.le (hW_mem p hp)))
    refine hcomp.congr fun p hp ↦ ?_
    have hsrc : (Φ p.1).symm p.2 ∈ U := by
      rw [hΦ_eq p.1 hp.1]; exact Function.invFunOn_mem (hFt_ball p.1 hp.1 hp.2)
    exact (Φ₀.left_inv (hU_sub_Φ₀ hsrc)).symm
  refine ⟨U, hU_open, hx₀U, hU_reg, U_T, hU_T, ht₀U (Set.mem_singleton t₀), r, hr_pos, Φ,
    hΦ_cont, hΦ_symm_cont, fun t ht ↦ ?_⟩
  have hsrc_eq : (Φ t).source = U := by rw [hΦ_eq t ht]; rfl
  have hΦx₀ : Φ t x₀ = 0 := by
    rw [hΦ_eq t ht]; exact radialPrimitive_self (β t) c z₀
  have hball_sub : Metric.closedBall (0 : ℂ) r ⊆ (Φ t).target := by
    rw [hΦ_eq t ht]; exact hFt_ball t ht
  have hcd_to : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (Φ t) U := by
    rw [hΦ_eq t ht]; exact hFt_cd t
  have hcd_inv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (Φ t).symm (Φ t).target := by
    rw [hΦ_eq t ht]
    exact contMDiffOn_symm_mkFlatChartOfInjective (β t) hU_open hU_reg (hFt_cd t) (hFt_deriv t)
      (hFt_inj t ht)
  have hderiv : ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Φ t) x v = (β t).complexCovector x v := by
    rw [hΦ_eq t ht]; exact hFt_deriv t
  have hmap :
      Measure.map (Φ t) ((areaMeasure (β t)).restrict U) = volume.restrict (Φ t).target := by
    rw [← hsrc_eq]
    exact map_flatChart_areaMeasure_eq_volume (β t) (Φ t) (hsrc_eq.symm ▸ hU_reg)
      (hsrc_eq.symm ▸ hcd_to) (hsrc_eq.symm ▸ hderiv)
  exact ⟨hsrc_eq, hΦx₀, hball_sub, hcd_to, hcd_inv, hderiv, hmap⟩

end UniformFlatCharts

/-! ### 4. Small-length oscillation bound -/

section SmallOscillation

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- **Uniform Small-Length Oscillation**: for any continuous observable `f : S₀ → ℝ` and `ε > 0`,
there exists `δ > 0` such that along every `C^1` curve `γ` whose `α`-length on `[a, b]` is `< δ`,
the endpoints satisfy `|f (γ b) - f (γ a)| < ε`. -/
theorem exists_small_oscillation_of_length_lt (hp₀ : Function.Injective p₀)
    (α : TranslationStructure S₀ p₀ κ) {f : S₀ → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (γ : ℝ → S₀), ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ →
      ∀ {a b : ℝ}, a ≤ b →
      (∫ t in a..b,
        ‖α.complexCovector (γ t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t)‖) < δ →
      |f (γ b) - f (γ a)| < ε := by
  by_cases hne : Nonempty S₀
  · have hloc : ∀ x₀ : S₀,
        ∃ (r_max r₀ R₀ : ℝ), 0 < r₀ ∧ r₀ < r_max ∧
          Metric.ball (chartAt ℂ x₀ x₀) r_max ⊆ (chartAt ℂ x₀).target ∧
          (∀ z ∈ Metric.closedBall (chartAt ℂ x₀ x₀) r₀,
            |f ((chartAt ℂ x₀).symm z) - f x₀| < ε / 2) ∧
          0 < R₀ ∧
          (∀ z ∈ Metric.sphere (chartAt ℂ x₀ x₀) r₀,
            R₀ ≤ ‖radialPrimitive α (chartAt ℂ x₀) (chartAt ℂ x₀ x₀) z‖) := by
      intro x₀
      let c := chartAt ℂ x₀
      let W : Set S₀ := {y | |f y - f x₀| < ε / 2}
      have hW_open : IsOpen W :=
        (continuous_abs.comp (hf.sub continuous_const)).isOpen_preimage _ isOpen_Iio
      have hx₀W : x₀ ∈ W := by simp [W, half_pos hε]
      have hU_open : IsOpen (c.target ∩ c.symm ⁻¹' W) :=
        c.continuousOn_symm.isOpen_inter_preimage c.open_target hW_open
      have hc_mem : c x₀ ∈ c.target ∩ c.symm ⁻¹' W :=
        ⟨c.map_source (mem_chart_source ℂ x₀), by
          simpa [c.left_inv (mem_chart_source ℂ x₀)] using hx₀W⟩
      obtain ⟨r_max, hr_max_pos, hr_max_sub⟩ := Metric.isOpen_iff.mp hU_open (c x₀) hc_mem
      obtain ⟨r₀, hr₀_pos, hr₀_lt, _, R₀, hR₀_pos, hR₀⟩ :=
        exists_radialPrimitive_sphere_pos hp₀ α x₀ hr_max_pos
      refine ⟨r_max, r₀, R₀, hr₀_pos, hr₀_lt, hr_max_sub.trans Set.inter_subset_left,
        fun z hz ↦ (hr_max_sub (Metric.closedBall_subset_ball hr₀_lt hz)).2, hR₀_pos, hR₀⟩
    choose r_max r₀ R₀ hr₀_pos hr₀_lt hball_tgt hf_osc hR₀_pos hR₀ using hloc
    let V : S₀ → Set S₀ := fun x₀ ↦
      (chartAt ℂ x₀).source ∩ (chartAt ℂ x₀) ⁻¹'
        (Metric.ball (chartAt ℂ x₀ x₀) (r₀ x₀) ∩
          {z | ‖radialPrimitive α (chartAt ℂ x₀) (chartAt ℂ x₀ x₀) z‖ < R₀ x₀ / 2})
    have hV_open : ∀ x₀, IsOpen (V x₀) := fun x₀ ↦ by
      have hrad_cont : ContinuousOn (fun z ↦ ‖radialPrimitive α (chartAt ℂ x₀) (chartAt ℂ x₀ x₀) z‖)
          (Metric.ball (chartAt ℂ x₀ x₀) (r₀ x₀)) :=
        continuous_norm.comp_continuousOn fun z hz ↦
          (hasFDerivAt_radialPrimitive α (chart_mem_atlas ℂ x₀) (hball_tgt x₀)
            (Metric.ball_subset_ball (hr₀_lt x₀).le hz)).continuousAt.continuousWithinAt
      have hopen_inner : IsOpen (Metric.ball (chartAt ℂ x₀ x₀) (r₀ x₀) ∩
          {z | ‖radialPrimitive α (chartAt ℂ x₀) (chartAt ℂ x₀ x₀) z‖ < R₀ x₀ / 2}) :=
        hrad_cont.isOpen_inter_preimage Metric.isOpen_ball isOpen_Iio
      exact (chartAt ℂ x₀).continuousOn.isOpen_inter_preimage
        (chartAt ℂ x₀).open_source hopen_inner
    have hx₀V : ∀ x₀, x₀ ∈ V x₀ := fun x₀ ↦
      ⟨mem_chart_source ℂ x₀, Metric.mem_ball_self (hr₀_pos x₀), by
        change ‖radialPrimitive α (chartAt ℂ x₀) (chartAt ℂ x₀ x₀) (chartAt ℂ x₀ x₀)‖ < R₀ x₀ / 2
        rw [radialPrimitive_self, norm_zero]; exact half_pos (hR₀_pos x₀)⟩
    obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover V hV_open
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx₀V x⟩)
    have hF_ne : F.Nonempty := by
      obtain ⟨x⟩ := hne
      have hx := hF_cov (Set.mem_univ x)
      simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨x₀, hx₀F, _⟩ := hx
      exact ⟨x₀, hx₀F⟩
    let δ : ℝ := F.inf' hF_ne fun x₀ ↦ R₀ x₀ / 2
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun x₀ _ ↦ half_pos (hR₀_pos x₀)
    refine ⟨δ, hδ_pos, fun γ hγ a b hab hlen ↦ ?_⟩
    have hga := hF_cov (Set.mem_univ (γ a))
    simp only [Set.mem_iUnion, exists_prop] at hga
    obtain ⟨x₀, hx₀F, hgaV⟩ := hga
    have hδ_le : δ ≤ R₀ x₀ / 2 := Finset.inf'_le (fun y ↦ R₀ y / 2) hx₀F
    let c := chartAt ℂ x₀
    let B : Set S₀ := c.source ∩ c ⁻¹' Metric.ball (c x₀) (r₀ x₀)
    have hB_open : IsOpen B := c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
    have hstay : ∀ t ∈ Set.Icc a b, γ t ∈ B := by
      by_contra hnot
      push Not at hnot
      let E : Set ℝ := {t ∈ Set.Icc a b | γ t ∉ B}
      have hE_ne : E.Nonempty := hnot
      have hE_closed : IsClosed E :=
        isClosed_Icc.inter (hB_open.isClosed_compl.preimage hγ.continuous)
      have hE_bdd : BddBelow E := ⟨a, fun t ht ↦ ht.1.1⟩
      let t₁ : ℝ := sInf E
      have ht₁_mem : t₁ ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
      have ha_lt_t₁ : a < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun heq ↦ by
        rw [← heq] at ht₁_mem; exact ht₁_mem.2 ⟨hgaV.1, hgaV.2.1⟩
      have hIco_B : ∀ t ∈ Set.Ico a t₁, γ t ∈ B := fun t ht ↦ by
        by_contra htB
        exact not_lt.mpr (csInf_le hE_bdd ⟨⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩, htB⟩) ht.2
      let K : Set S₀ := c.symm '' Metric.closedBall (c x₀) (r₀ x₀)
      have hK_closed : IsClosed K :=
        ((isCompact_closedBall (c x₀) (r₀ x₀)).image_of_continuousOn
          (c.continuousOn_symm.mono ((Metric.closedBall_subset_ball (hr₀_lt x₀)).trans
            (hball_tgt x₀)))).isClosed
      have ht₁_K : γ t₁ ∈ K := by
        have htend : Tendsto (fun t ↦ γ t) (𝓝[<] t₁) (𝓝 (γ t₁)) :=
          hγ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hmem_K : ∀ᶠ t in 𝓝[<] t₁, γ t ∈ K := by
          filter_upwards [Ioo_mem_nhdsLT ha_lt_t₁] with t ht
          have hB := hIco_B t ⟨ht.1.le, ht.2⟩
          exact ⟨c (γ t), Metric.ball_subset_closedBall hB.2, c.left_inv hB.1⟩
        exact hK_closed.mem_of_tendsto htend hmem_K
      obtain ⟨z₁, hz₁_cl, hz₁_eq⟩ := ht₁_K
      have hz₁_src : γ t₁ ∈ c.source := by
        rw [← hz₁_eq]
        exact c.map_target ((Metric.closedBall_subset_ball (hr₀_lt x₀)).trans (hball_tgt x₀) hz₁_cl)
      have hcz₁ : c (γ t₁) = z₁ := by
        rw [← hz₁_eq]
        exact c.right_inv ((Metric.closedBall_subset_ball (hr₀_lt x₀)).trans (hball_tgt x₀) hz₁_cl)
      have hz₁_sph : c (γ t₁) ∈ Metric.sphere (c x₀) (r₀ x₀) := by
        rw [Metric.mem_sphere]
        refine le_antisymm (by simpa [Metric.mem_closedBall, hcz₁] using hz₁_cl) ?_
        by_contra hlt
        push Not at hlt
        exact ht₁_mem.2 ⟨hz₁_src, hlt⟩
      have hγ_mem : ∀ t ∈ Set.uIcc a t₁,
          γ t ∈ c.source ∧ c (γ t) ∈ Metric.ball (c x₀) (r_max x₀) := by
        intro t ht
        rw [Set.uIcc_of_le ha_lt_t₁.le] at ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact ⟨hz₁_src, Metric.closedBall_subset_ball (hr₀_lt x₀) (hcz₁ ▸ hz₁_cl)⟩
        · have hB := hIco_B t ⟨ht.1, hlt⟩
          exact ⟨hB.1, Metric.ball_subset_ball (hr₀_lt x₀).le hB.2⟩
      have hftc := radialPrimitive_sub_eq_pathIntegral α (chart_mem_atlas ℂ x₀) (hball_tgt x₀)
        hγ hγ_mem
      have hnorm_vel_int : IntervalIntegrable
          (fun t ↦ ‖α.complexCovector (γ t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t)‖)
          volume a b := by
        refine ContinuousOn.intervalIntegrable (continuous_norm.comp_continuousOn fun t _ ↦ ?_)
        let c_t := chartAt ℂ (γ t)
        have hsrc_t : γ t ∈ c_t.source := mem_chart_source ℂ (γ t)
        have hgt_cd : ContDiffAt ℝ 1 (c_t ∘ γ) t :=
          contMDiffAt_iff_contDiffAt.mp
            ((((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := γ t)
              (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp) (γ t) hsrc_t).contMDiffAt
              (c_t.open_source.mem_nhds hsrc_t)).comp t (hγ t))
        have hderiv_cont : ContinuousAt (deriv (c_t ∘ γ)) t :=
          ((hgt_cd.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).congr
            (Filter.Eventually.of_forall fun _ ↦ fderiv_apply_one_eq_deriv)
        have hcov_cont : ContinuousAt (fun s ↦ chartComplexCovector α c_t (c_t (γ s))) t :=
          ContinuousAt.comp (g := chartComplexCovector α c_t) (f := c_t ∘ γ)
            ((continuousOn_chartComplexCovector α (chart_mem_atlas ℂ (γ t))).continuousAt
              (c_t.open_target.mem_nhds (c_t.map_source hsrc_t)))
            hgt_cd.continuousAt
        have hev : (fun s ↦ chartComplexCovector α c_t (c_t (γ s)) (deriv (c_t ∘ γ) s)) =ᶠ[𝓝 t]
            fun s ↦ α.complexCovector (γ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ s) := by
          filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds
            (c_t.open_source.mem_nhds hsrc_t)] with s hs
          rw [chartComplexCovector_apply, c_t.left_inv hs]
          congr 1
          have hcs_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c_t.symm (c_t (γ s)) :=
            (((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := γ t)
              (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp) (c_t (γ s))
                (c_t.map_source hs)).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
              (c_t.open_target.mem_nhds (c_t.map_source hs))
          have hg_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (c_t ∘ γ) s :=
            ((((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := γ t)
              (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp) (γ s) hs).mdifferentiableWithinAt
              one_ne_zero).mdifferentiableAt (c_t.open_source.mem_nhds hs)).comp s
              ((hγ s).mdifferentiableAt one_ne_zero)
          have hev_s : c_t.symm ∘ (c_t ∘ γ) =ᶠ[𝓝 s] γ := by
            filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds
              (c_t.open_source.mem_nhds hs)] with u hu; exact c_t.left_inv hu
          have hch := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) s hcs_md hg_md
          have h1 := congrArg (fun M ↦ M ((NormedSpace.fromTangentSpace s).symm 1))
            (hev_s.mfderiv_eq.symm.trans hch)
          have hvel : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (c_t ∘ γ) s ((NormedSpace.fromTangentSpace s).symm 1) =
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c_t (γ s))).symm (deriv (c_t ∘ γ) s) := by
            rw [mfderiv_eq_fderiv]
            simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply,
              ContinuousLinearEquiv.apply_symm_apply]
            exact congrArg _ fderiv_apply_one_eq_deriv
          simp only [ContinuousLinearMap.comp_apply, hvel] at h1
          rw [TauCeti.Manifold.curveVelocity_apply]
          exact h1.symm
        exact ((hcov_cont.clm_apply hderiv_cont).congr hev).continuousWithinAt
      have hint_le :
          (∫ t in a..t₁,
            ‖α.complexCovector (γ t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t)‖) ≤
          (∫ t in a..b,
            ‖α.complexCovector (γ t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t)‖) := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hnorm_vel_int.mono_set (Set.uIcc_subset_uIcc_left (by
            rw [Set.uIcc_of_le hab]; exact ⟨ha_lt_t₁.le, ht₁_mem.1.2⟩)))
          (hnorm_vel_int.mono_set (Set.uIcc_subset_uIcc_right (by
            rw [Set.uIcc_of_le hab]; exact ⟨ha_lt_t₁.le, ht₁_mem.1.2⟩)))
        have hnn : 0 ≤ ∫ t in t₁..b,
            ‖α.complexCovector (γ t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t)‖ :=
          intervalIntegral.integral_nonneg ht₁_mem.1.2 fun _ _ ↦ norm_nonneg _
        linarith
      have hnorm_le : ‖radialPrimitive α c (c x₀) (c (γ t₁)) -
          radialPrimitive α c (c x₀) (c (γ a))‖ ≤
          ∫ t in a..t₁,
            ‖α.complexCovector (γ t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t)‖ := by
        rw [← hftc]
        exact intervalIntegral.norm_integral_le_integral_norm ha_lt_t₁.le
      have hR_le : R₀ x₀ ≤ ‖radialPrimitive α c (c x₀) (c (γ t₁))‖ := hR₀ x₀ (c (γ t₁)) hz₁_sph
      have hga_lt : ‖radialPrimitive α c (c x₀) (c (γ a))‖ < R₀ x₀ / 2 := hgaV.2.2
      have htri : ‖radialPrimitive α c (c x₀) (c (γ t₁))‖ ≤
          ‖radialPrimitive α c (c x₀) (c (γ a))‖ +
            ‖radialPrimitive α c (c x₀) (c (γ t₁)) - radialPrimitive α c (c x₀) (c (γ a))‖ := by
        simpa using norm_add_le (radialPrimitive α c (c x₀) (c (γ a)))
          (radialPrimitive α c (c x₀) (c (γ t₁)) - radialPrimitive α c (c x₀) (c (γ a)))
      linarith
    have hgbB : γ b ∈ B := hstay b ⟨hab, le_rfl⟩
    have hfa : |f (γ a) - f x₀| < ε / 2 := by
      have := hf_osc x₀ (c (γ a)) (Metric.ball_subset_closedBall hgaV.2.1)
      rwa [c.left_inv hgaV.1] at this
    have hfb : |f (γ b) - f x₀| < ε / 2 := by
      have := hf_osc x₀ (c (γ b)) (Metric.ball_subset_closedBall hgbB.2)
      rwa [c.left_inv hgbB.1] at this
    have htri : |f (γ b) - f (γ a)| ≤ |f (γ b) - f x₀| + |f (γ a) - f x₀| := by
      have : f (γ b) - f (γ a) = (f (γ b) - f x₀) - (f (γ a) - f x₀) := by ring
      rw [this]; exact abs_sub _ _
    linarith
  · exact ⟨1, zero_lt_one, fun γ _ a _ _ _ ↦ (hne ⟨γ a⟩).elim⟩

end SmallOscillation

end Dynamics
