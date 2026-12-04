module

public import PaperLib.Topology.SurfaceMappingClass.BigonElimination
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Examples
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.PantsGraph

import PaperLib.Topology.SurfaceMappingClass.AnnulusHomeomorph

/-!
# Planar Three-Hole Curve Dichotomy and Annular Radial Push-Out Isotopies

Open-embedding extension of local homeomorphisms from compact injective sets, planar classification
of simple closed curves inside annuli and three-holed spheres (`ℂ`), and radial push-out/push-in
ambient isotopies on Jordan annuli.

## Main declarations

- `TopologicalSpace.exists_isOpen_injOn_of_isCompact_injOn`
- `TopologicalSpace.nullhomotopic_of_filledHull_subset`
- `TopologicalSpace.exists_ambientIsotopy_complex_of_encloses_same_hole`
- `TopologicalSpace.exists_ambientIsotopy_complex_of_enclosed_by_same_outer`
- `TopologicalSpace.planarAnnulus_jordanCurve_dichotomy`
- `TopologicalSpace.planarThreeHole_jordanCurve_dichotomy`
- `TopologicalSpace.planarThreeHole_openEmbedding_essentialCurve_eq`
- `TopologicalSpace.subset_open_of_isConnected_disjoint_frontier`
- `TopologicalSpace.isConnected_inter_empty_of_disjoint_frontier`
- `TopologicalSpace.radialPushOut_annulus`
- `TopologicalSpace.radialPushIn_annulus`
-/

@[expose] public section

open Complex Filter Metric Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### Section 1: Open-Embedding Extension from Compact Injective Sets -/

section CompactInjOn

/-- A local homeomorphism from a proper metric space into a Hausdorff space that is injective on a
compact set `K` remains injective on a metric thickening `Metric.thickening δ K` (`δ > 0`), and
hence restricts to an open embedding there. -/
theorem exists_isOpen_injOn_of_isCompact_injOn {Y X : Type*} [MetricSpace Y] [ProperSpace Y]
    [TopologicalSpace X] [T2Space X] {p : Y → X} (hp : IsLocalHomeomorph p) {K : Set Y}
    (hK : IsCompact K) (hinj : Set.InjOn p K) :
    ∃ δ > 0, Set.InjOn p (Metric.thickening δ K) ∧
      Topology.IsOpenEmbedding ((Metric.thickening δ K).domRestrict p) := by
  by_cases hKne : K.Nonempty
  · have hex : ∃ δ > 0, Set.InjOn p (Metric.thickening δ K) := by
      by_contra hno
      push Not at hno
      have hbad : ∀ n : ℕ, ∃ x ∈ Metric.thickening (1 / ((n : ℝ) + 1)) K,
          ∃ y ∈ Metric.thickening (1 / ((n : ℝ) + 1)) K, p x = p y ∧ x ≠ y := fun n ↦ by
        have h1 := hno (1 / ((n : ℝ) + 1)) (by positivity)
        unfold Set.InjOn at h1
        push Not at h1
        exact h1
      choose x hx y hy hpxy hne using hbad
      have hcth : IsCompact (Metric.cthickening 1 K) := hK.cthickening
      have hx_mem : ∀ n : ℕ, x n ∈ Metric.cthickening 1 K := fun n ↦
        Metric.thickening_subset_cthickening_of_le
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)) _ (hx n)
      have hy_mem : ∀ n : ℕ, y n ∈ Metric.cthickening 1 K := fun n ↦
        Metric.thickening_subset_cthickening_of_le
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)) _ (hy n)
      obtain ⟨x₀, _, φ, hφ_mono, hxφ⟩ := hcth.tendsto_subseq hx_mem
      obtain ⟨y₀, _, ψ, hψ_mono, hyψ⟩ := hcth.tendsto_subseq (fun n ↦ hy_mem (φ n))
      have hx_sub : Tendsto (fun n ↦ x (φ (ψ n))) atTop (𝓝 x₀) :=
        hxφ.comp hψ_mono.tendsto_atTop
      have hinv_zero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcomp_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
      have hx0_K : x₀ ∈ K := by
        have hinf : ∀ n : ℕ, Metric.infDist (x (φ (ψ n))) K ≤ 1 / ((φ (ψ n) : ℝ) + 1) := fun n ↦
          (Metric.mem_thickening_iff_infDist_lt hKne).mp (hx (φ (ψ n))) |>.le
        have hlim : Tendsto (fun n ↦ Metric.infDist (x (φ (ψ n))) K) atTop
            (𝓝 (Metric.infDist x₀ K)) :=
          (Metric.continuous_infDist_pt K).continuousAt.tendsto.comp hx_sub
        have hle0 : Metric.infDist x₀ K ≤ 0 :=
          le_of_tendsto_of_tendsto hlim (hinv_zero.comp hcomp_mono.tendsto_atTop)
            (Eventually.of_forall hinf)
        have h0 : Metric.infDist x₀ K = 0 := le_antisymm hle0 Metric.infDist_nonneg
        rwa [← hK.isClosed.mem_iff_infDist_zero hKne] at h0
      have hy0_K : y₀ ∈ K := by
        have hinf : ∀ n : ℕ, Metric.infDist (y (φ (ψ n))) K ≤ 1 / ((φ (ψ n) : ℝ) + 1) := fun n ↦
          (Metric.mem_thickening_iff_infDist_lt hKne).mp (hy (φ (ψ n))) |>.le
        have hlim : Tendsto (fun n ↦ Metric.infDist (y (φ (ψ n))) K) atTop
            (𝓝 (Metric.infDist y₀ K)) :=
          (Metric.continuous_infDist_pt K).continuousAt.tendsto.comp hyψ
        have hle0 : Metric.infDist y₀ K ≤ 0 :=
          le_of_tendsto_of_tendsto hlim (hinv_zero.comp hcomp_mono.tendsto_atTop)
            (Eventually.of_forall hinf)
        have h0 : Metric.infDist y₀ K = 0 := le_antisymm hle0 Metric.infDist_nonneg
        rwa [← hK.isClosed.mem_iff_infDist_zero hKne] at h0
      have hpx0y0 : p x₀ = p y₀ := by
        have hx_p : Tendsto (fun n ↦ p (x (φ (ψ n)))) atTop (𝓝 (p x₀)) :=
          hp.continuous.continuousAt.tendsto.comp hx_sub
        have hy_p : Tendsto (fun n ↦ p (y (φ (ψ n)))) atTop (𝓝 (p y₀)) :=
          hp.continuous.continuousAt.tendsto.comp hyψ
        have heq_p : (fun n ↦ p (x (φ (ψ n)))) = (fun n ↦ p (y (φ (ψ n)))) :=
          funext fun n ↦ hpxy (φ (ψ n))
        rw [heq_p] at hx_p
        exact tendsto_nhds_unique hx_p hy_p
      have hxy0 : x₀ = y₀ := hinj hx0_K hy0_K hpx0y0
      obtain ⟨e, hx₀_src, hp_eq⟩ := hp x₀
      have hsrc_nhds : e.source ∈ 𝓝 x₀ := e.open_source.mem_nhds hx₀_src
      have hx_ev := hx_sub.eventually hsrc_nhds
      have hy_ev := (hxy0 ▸ hyψ).eventually hsrc_nhds
      obtain ⟨N, hN⟩ := (hx_ev.and hy_ev).exists
      have hEq : e (x (φ (ψ N))) = e (y (φ (ψ N))) := by
        have h1 : p (x (φ (ψ N))) = e (x (φ (ψ N))) := by
          have := congrFun hp_eq (x (φ (ψ N))); exact this
        have h2 : p (y (φ (ψ N))) = e (y (φ (ψ N))) := by
          have := congrFun hp_eq (y (φ (ψ N))); exact this
        rw [← h1, ← h2]; exact hpxy (φ (ψ N))
      exact hne (φ (ψ N)) (e.injOn hN.1 hN.2 hEq)
    obtain ⟨δ, hδ, hδ_inj⟩ := hex
    exact ⟨δ, hδ, hδ_inj,
      isOpenEmbedding_restrict_of_isLocalHomeomorph_injOn hp Metric.isOpen_thickening hδ_inj⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    refine ⟨1, zero_lt_one, ?_, ?_⟩
    · simp only [Metric.thickening_empty]; exact Set.injOn_empty p
    · exact isOpenEmbedding_restrict_of_isLocalHomeomorph_injOn hp Metric.isOpen_thickening
        (by simp only [Metric.thickening_empty]; exact Set.injOn_empty p)

end CompactInjOn

/-! ### Section 2: Planar Annulus and Three-Hole Sphere Curve Dichotomy -/

section PlanarHoleDichotomy

/-- If a Jordan curve `C ⊆ ℂ` has `filledHull C ⊆ U`, then the inclusion of `C` into `U` is
null-homotopic (via Schoenflies radial contraction inside the closed disk `filledHull C`). -/
theorem nullhomotopic_of_filledHull_subset {U C : Set ℂ} (hC : IsJordanCurve C)
    (hsub : filledHull C ⊆ U) :
    ∃ u₀ : U, (⟨fun z : C ↦ (⟨z.1, hsub (subset_filledHull z.2)⟩ : U),
      continuous_subtype_val.subtype_mk _⟩ : C(C, U)).Homotopic (ContinuousMap.const C u₀) := by
  obtain ⟨e, heS, -, heD⟩ := hC.exists_homeomorph_image_sphere
  have h0_mem : e 0 ∈ U := hsub (heD ▸ ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)
  have hrad_mem : ∀ (t : I) (z : C), e ((1 - (t : ℝ)) • e.symm z.1) ∈ U := fun t z ↦ by
    apply hsub
    rw [← heD]
    refine ⟨(1 - (t : ℝ)) • e.symm z.1, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)]
    have hz1 : ‖e.symm z.1‖ = 1 := by
      have : e.symm z.1 ∈ sphere (0 : ℂ) 1 := by
        obtain ⟨w, hw, hwz⟩ := heS.symm.subset z.2
        rw [← hwz, e.symm_apply_apply]; exact hw
      exact mem_sphere_zero_iff_norm.mp this
    rw [hz1, mul_one]; linarith [t.2.1]
  have hcont : Continuous (fun p : I × C ↦
      (⟨e ((1 - (p.1 : ℝ)) • e.symm p.2.1), hrad_mem p.1 p.2⟩ : U)) :=
    (e.continuous.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (e.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
  refine ⟨⟨e 0, h0_mem⟩, ⟨⟨⟨_, hcont⟩, fun z ↦ Subtype.ext ?_, fun z ↦ Subtype.ext ?_⟩⟩⟩
  · change e ((1 - (0 : ℝ)) • e.symm z.1) = z.1
    simp
  · change e ((1 - (1 : ℝ)) • e.symm z.1) = e 0
    simp

private lemma jordanStrictlyEncloses_sphere_of_lt {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) :
    JordanStrictlyEncloses (sphere (0 : ℂ) r₁) (sphere (0 : ℂ) r₂) := by
  rw [jordanStrictlyEncloses_iff]
  intro z hz
  rw [jordanInside_sphere 0 (hr₁.trans h12).le, Metric.mem_ball, dist_zero_right,
    mem_sphere_zero_iff_norm.mp hz]
  exact h12

private lemma jordanStrictlyEncloses_of_subset_jordanInside {C₁ C₂ : Set ℂ}
    (hsub : C₁ ⊆ jordanInside C₂) : JordanStrictlyEncloses C₁ C₂ :=
  jordanStrictlyEncloses_iff.mpr hsub

/-- **Same-hole isotopy (`ℂ`)**: if `C₁, C₂ ⊆ U` are Jordan curves strictly enclosing the same hole
`H` inside open `U ⊆ ℂ`, with `filledHull Cᵢ \ filledHull H ⊆ U`, then `C₁` is carried to `C₂` by
an ambient isotopy of `ℂ` compactly supported inside `U`. -/
theorem exists_ambientIsotopy_complex_of_encloses_same_hole {U H C₁ C₂ : Set ℂ}
    (hU : IsOpen U) (hH : IsJordanCurve H) (hC₁ : IsJordanCurve C₁) (hC₂ : IsJordanCurve C₂)
    (hEnc₁ : JordanStrictlyEncloses H C₁) (hEnc₂ : JordanStrictlyEncloses H C₂)
    (hsub₁ : filledHull C₁ \ filledHull H ⊆ U) (hsub₂ : filledHull C₂ \ filledHull H ⊆ U) :
    ∃ (K : Set ℂ) (Φ : AmbientIsotopy ℂ),
      IsCompact K ∧ K ⊆ U ∧
      (∀ (t : I) (z : ℂ), z ∉ K → Φ.toContinuousMap (t, z) = z) ∧
      Φ.finalHomeomorph '' C₁ = C₂ := by
  obtain ⟨e, heS, -, heD⟩ := hH.exists_homeomorph_image_sphere
  let V : Set ℂ := jordanInside C₁ ∩ jordanInside C₂
  have hV_open : IsOpen V := hC₁.isOpen_jordanInside.inter hC₂.isOpen_jordanInside
  have hDV : closedBall (0 : ℂ) 1 ⊆ e ⁻¹' V := fun z hz ↦ by
    have hez : e z ∈ filledHull H := heD ▸ ⟨z, hz, rfl⟩
    exact ⟨hEnc₁.filledHull_subset_jordanInside hH hC₁ hez,
      hEnc₂.filledHull_subset_jordanInside hH hC₂ hez⟩
  obtain ⟨ε, hε, hthick⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
      (hV_open.preimage e.continuous) hDV
  set r : ℝ := 1 + ε / 2
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hSr_sub : sphere (0 : ℂ) r ⊆ e ⁻¹' V := fun z hz ↦ hthick <| by
    rw [Metric.mem_thickening_iff]
    refine ⟨(r⁻¹ : ℝ) • z, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), mem_sphere_zero_iff_norm.mp hz,
        inv_mul_cancel₀ hr0.ne']
    · rw [dist_eq_norm, show z - (r⁻¹ : ℝ) • z = ((1 - r⁻¹ : ℝ) : ℝ) • z by
        rw [sub_smul, one_smul], norm_smul, mem_sphere_zero_iff_norm.mp hz,
        Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr1.le))]
      have hcalc : (1 - r⁻¹) * r = r - 1 := by field_simp [hr0.ne']
      rw [hcalc]; dsimp [r]; linarith
  let C₀ : Set ℂ := e '' sphere (0 : ℂ) r
  have hC₀ : IsJordanCurve C₀ :=
    (isJordanCurve_sphere 0 hr0).image e.continuous.continuousOn e.injective.injOn
  have hHC₀ : JordanStrictlyEncloses H C₀ := by
    rw [← heS]
    exact (jordanStrictlyEncloses_image_homeomorph_iff e).mpr
      (jordanStrictlyEncloses_sphere_of_lt zero_lt_one hr1)
  have hC₀C₁ : JordanStrictlyEncloses C₀ C₁ :=
    jordanStrictlyEncloses_of_subset_jordanInside fun z ⟨w, hw, hwz⟩ ↦
      hwz ▸ (hSr_sub hw).1
  have hC₀C₂ : JordanStrictlyEncloses C₀ C₂ :=
    jordanStrictlyEncloses_of_subset_jordanInside fun z ⟨w, hw, hwz⟩ ↦
      hwz ▸ (hSr_sub hw).2
  have hcl₁ : closure (jordanAnnulus C₀ C₁) ⊆ U := by
    rw [hC₀C₁.closure_jordanAnnulus hC₀ hC₁]
    intro z ⟨hz1, hz2⟩
    exact hsub₁ ⟨hz1, fun hH_mem ↦ hz2 (hHC₀.filledHull_subset_jordanInside hH hC₀ hH_mem)⟩
  have hcl₂ : closure (jordanAnnulus C₀ C₂) ⊆ U := by
    rw [hC₀C₂.closure_jordanAnnulus hC₀ hC₂]
    intro z ⟨hz1, hz2⟩
    exact hsub₂ ⟨hz1, fun hH_mem ↦ hz2 (hHC₀.filledHull_subset_jordanInside hH hC₀ hH_mem)⟩
  obtain ⟨K₁, Φ₁, hK₁_comp, hK₁_sub, hΦ₁_supp, hΦ₁_img⟩ :=
    exists_ambientIsotopy_complex_nested_jordan hU hC₀ hC₁ hC₀C₁ hcl₁
  obtain ⟨K₂, Φ₂, hK₂_comp, hK₂_sub, hΦ₂_supp, hΦ₂_img⟩ :=
    exists_ambientIsotopy_complex_nested_jordan hU hC₀ hC₂ hC₀C₂ hcl₂
  refine ⟨K₁ ∪ K₂, Φ₁.symm.trans Φ₂, hK₁_comp.union hK₂_comp, Set.union_subset hK₁_sub hK₂_sub,
    ?_, ?_⟩
  · intro t z hz
    have hz1 : z ∉ K₁ := fun h ↦ hz (Or.inl h)
    have hz2 : z ∉ K₂ := fun h ↦ hz (Or.inr h)
    have hsymm1 : Φ₁.symm.toContinuousMap (t, z) = z := by
      have := Φ₁.symm_apply_apply_slice t z
      rwa [hΦ₁_supp t z hz1] at this
    rw [AmbientIsotopy.trans_apply, hsymm1, hΦ₂_supp t z hz2]
  · rw [AmbientIsotopy.finalHomeomorph_trans, AmbientIsotopy.finalHomeomorph_symm]
    have hcomp :
        (⇑(Φ₁.finalHomeomorph.symm.trans Φ₂.finalHomeomorph) : ℂ → ℂ) =
          ⇑Φ₂.finalHomeomorph ∘ ⇑Φ₁.finalHomeomorph.symm :=
      funext fun x ↦ Homeomorph.trans_apply _ _ x
    have hid : (⇑Φ₁.finalHomeomorph.symm ∘ ⇑Φ₁.finalHomeomorph : ℂ → ℂ) = id :=
      funext fun x ↦ Φ₁.finalHomeomorph.symm_apply_apply x
    have hcancel : Φ₁.finalHomeomorph.symm '' (Φ₁.finalHomeomorph '' C₀) = C₀ := by
      rw [← Set.image_comp, hid, Set.image_id]
    rw [hcomp, Set.image_comp, ← hΦ₁_img, hcancel, hΦ₂_img]

/-- **Same-outer-boundary isotopy (`ℂ`)**: if `C₁, C₂ ⊆ U` are Jordan curves inside `jordanInside
Jout` such that `jordanInside Jout \ jordanInside Cᵢ ⊆ U`, then `C₁` is carried to `C₂` by an
ambient isotopy of `ℂ` compactly supported inside `U`. -/
theorem exists_ambientIsotopy_complex_of_enclosed_by_same_outer {U Jout C₁ C₂ : Set ℂ}
    (hU : IsOpen U) (hJout : IsJordanCurve Jout) (hC₁ : IsJordanCurve C₁) (hC₂ : IsJordanCurve C₂)
    (hEnc₁ : JordanStrictlyEncloses C₁ Jout) (hEnc₂ : JordanStrictlyEncloses C₂ Jout)
    (hsub₁ : jordanInside Jout \ jordanInside C₁ ⊆ U)
    (hsub₂ : jordanInside Jout \ jordanInside C₂ ⊆ U) :
    ∃ (K : Set ℂ) (Φ : AmbientIsotopy ℂ),
      IsCompact K ∧ K ⊆ U ∧
      (∀ (t : I) (z : ℂ), z ∉ K → Φ.toContinuousMap (t, z) = z) ∧
      Φ.finalHomeomorph '' C₁ = C₂ := by
  obtain ⟨e, heS, -, -⟩ := hJout.exists_homeomorph_image_sphere
  have hB_eq : e '' ball (0 : ℂ) 1 = jordanInside Jout := by
    rw [← heS, ← image_jordanInside_homeomorph e (sphere (0 : ℂ) 1),
      jordanInside_sphere 0 zero_le_one]
  let K_in : Set ℂ := e.symm '' (filledHull C₁ ∪ filledHull C₂)
  have hKin_comp : IsCompact K_in :=
    (hC₁.isCompact_filledHull.union hC₂.isCompact_filledHull).image e.symm.continuous
  have hKin_ne : K_in.Nonempty :=
    (hC₁.nonempty.mono (subset_filledHull.trans Set.subset_union_left)).image e.symm
  have hKin_ball : K_in ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨w, hw, rfl⟩
    have hw_in : w ∈ jordanInside Jout := by
      rcases hw with hw1 | hw2
      · exact hEnc₁.filledHull_subset_jordanInside hC₁ hJout hw1
      · exact hEnc₂.filledHull_subset_jordanInside hC₂ hJout hw2
    rw [← hB_eq] at hw_in
    obtain ⟨z, hz, hzw⟩ := hw_in
    rwa [← hzw, e.symm_apply_apply]
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hKin_comp.exists_isMaxOn hKin_ne continuous_norm.continuousOn
  have hz₀_lt : ‖z₀‖ < 1 := by
    have := hKin_ball hz₀_mem; rwa [Metric.mem_ball, dist_zero_right] at this
  set r : ℝ := (‖z₀‖ + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg z₀]
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hz₀_lt_r : ‖z₀‖ < r := by dsimp [r]; linarith
  let C₀ : Set ℂ := e '' sphere (0 : ℂ) r
  have hC₀ : IsJordanCurve C₀ :=
    (isJordanCurve_sphere 0 hr_pos).image e.continuous.continuousOn e.injective.injOn
  have hC₀J : JordanStrictlyEncloses C₀ Jout := by
    rw [← heS]
    exact (jordanStrictlyEncloses_image_homeomorph_iff e).mpr
      (jordanStrictlyEncloses_sphere_of_lt hr_pos hr_lt)
  have hC₀_in : jordanInside C₀ = e '' ball (0 : ℂ) r := by
    change jordanInside (e '' sphere (0 : ℂ) r) = _
    rw [← image_jordanInside_homeomorph e (sphere (0 : ℂ) r), jordanInside_sphere 0 hr_pos.le]
  have hC₁C₀ : JordanStrictlyEncloses C₁ C₀ := by
    apply jordanStrictlyEncloses_of_subset_jordanInside
    intro w hw
    rw [hC₀_in]
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hmem : e.symm w ∈ K_in := ⟨w, Or.inl (subset_filledHull hw), rfl⟩
    exact (hz₀_max hmem).trans_lt hz₀_lt_r
  have hC₂C₀ : JordanStrictlyEncloses C₂ C₀ := by
    apply jordanStrictlyEncloses_of_subset_jordanInside
    intro w hw
    rw [hC₀_in]
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hmem : e.symm w ∈ K_in := ⟨w, Or.inr (subset_filledHull hw), rfl⟩
    exact (hz₀_max hmem).trans_lt hz₀_lt_r
  have hcl₁ : closure (jordanAnnulus C₁ C₀) ⊆ U := by
    rw [hC₁C₀.closure_jordanAnnulus hC₁ hC₀]
    intro z ⟨hz1, hz2⟩
    exact hsub₁ ⟨hC₀J.filledHull_subset_jordanInside hC₀ hJout hz1, hz2⟩
  have hcl₂ : closure (jordanAnnulus C₂ C₀) ⊆ U := by
    rw [hC₂C₀.closure_jordanAnnulus hC₂ hC₀]
    intro z ⟨hz1, hz2⟩
    exact hsub₂ ⟨hC₀J.filledHull_subset_jordanInside hC₀ hJout hz1, hz2⟩
  obtain ⟨K₁, Φ₁, hK₁_comp, hK₁_sub, hΦ₁_supp, hΦ₁_img⟩ :=
    exists_ambientIsotopy_complex_nested_jordan hU hC₁ hC₀ hC₁C₀ hcl₁
  obtain ⟨K₂, Φ₂, hK₂_comp, hK₂_sub, hΦ₂_supp, hΦ₂_img⟩ :=
    exists_ambientIsotopy_complex_nested_jordan hU hC₂ hC₀ hC₂C₀ hcl₂
  refine ⟨K₁ ∪ K₂, Φ₁.trans Φ₂.symm, hK₁_comp.union hK₂_comp, Set.union_subset hK₁_sub hK₂_sub,
    ?_, ?_⟩
  · intro t z hz
    have hz1 : z ∉ K₁ := fun h ↦ hz (Or.inl h)
    have hz2 : z ∉ K₂ := fun h ↦ hz (Or.inr h)
    have hsymm2 : Φ₂.symm.toContinuousMap (t, z) = z := by
      have := Φ₂.symm_apply_apply_slice t z
      rwa [hΦ₂_supp t z hz2] at this
    rw [AmbientIsotopy.trans_apply, hΦ₁_supp t z hz1, hsymm2]
  · rw [AmbientIsotopy.finalHomeomorph_trans, AmbientIsotopy.finalHomeomorph_symm]
    have hcomp :
        (⇑(Φ₁.finalHomeomorph.trans Φ₂.finalHomeomorph.symm) : ℂ → ℂ) =
          ⇑Φ₂.finalHomeomorph.symm ∘ ⇑Φ₁.finalHomeomorph :=
      funext fun x ↦ Homeomorph.trans_apply _ _ x
    rw [hcomp, Set.image_comp, hΦ₁_img, ← hΦ₂_img, ← Set.image_comp]
    have hid : (⇑Φ₂.finalHomeomorph.symm ∘ ⇑Φ₂.finalHomeomorph : ℂ → ℂ) = id :=
      funext fun x ↦ Φ₂.finalHomeomorph.symm_apply_apply x
    rw [hid, Set.image_id]

/-- **Planar annulus curve dichotomy**: inside `U = jordanAnnulus Jin Jout`, every Jordan curve
`C ⊆ U` either bounds a disk inside `U` (`filledHull C ⊆ U`) or is ambiently isotopic (compactly
supported inside `U`) to any fixed core Jordan curve `J' ⊆ U` enclosing `Jin`. -/
theorem planarAnnulus_jordanCurve_dichotomy {Jin Jout J' C : Set ℂ}
    (hJin : IsJordanCurve Jin) (hJout : IsJordanCurve Jout) (hJ' : IsJordanCurve J')
    (hC : IsJordanCurve C)
    (hJ'_sub : J' ⊆ jordanAnnulus Jin Jout) (hJ'_enc : JordanStrictlyEncloses Jin J')
    (hC_sub : C ⊆ jordanAnnulus Jin Jout) :
    filledHull C ⊆ jordanAnnulus Jin Jout ∨
      ∃ (K : Set ℂ) (Φ : AmbientIsotopy ℂ),
        IsCompact K ∧ K ⊆ jordanAnnulus Jin Jout ∧
        (∀ (t : I) (z : ℂ), z ∉ K → Φ.toContinuousMap (t, z) = z) ∧
        Φ.finalHomeomorph '' C = J' := by
  have hU_open : IsOpen (jordanAnnulus Jin Jout) := hJin.isOpen_jordanAnnulus hJout
  have hC_out : JordanStrictlyEncloses C Jout :=
    jordanStrictlyEncloses_of_subset_jordanInside fun z hz ↦
      (mem_jordanAnnulus_iff.mp (hC_sub hz)).1
  have hJ'_out : JordanStrictlyEncloses J' Jout :=
    jordanStrictlyEncloses_of_subset_jordanInside fun z hz ↦
      (mem_jordanAnnulus_iff.mp (hJ'_sub hz)).1
  have hC_disj : Disjoint C Jin := Set.disjoint_left.mpr fun z hzC hzJin ↦
    (mem_jordanAnnulus_iff.mp (hC_sub hzC)).2 (subset_filledHull hzJin)
  rcases hC.disjoint_trichotomy hJin hC_disj with hCEnc | hJinEnc | hDisjFH
  · exfalso
    obtain ⟨z, hz⟩ := hC.nonempty
    exact (mem_jordanAnnulus_iff.mp (hC_sub hz)).2
      (mem_jordanInside_iff.mp (hCEnc.filledHull_subset_jordanInside hC hJin
        (subset_filledHull hz))).1
  · right
    refine exists_ambientIsotopy_complex_of_encloses_same_hole hU_open hJin hC hJ' hJinEnc hJ'_enc
      ?_ ?_
    · intro z ⟨hz1, hz2⟩
      exact mem_jordanAnnulus_iff.mpr ⟨hC_out.filledHull_subset_jordanInside hC hJout hz1, hz2⟩
    · intro z ⟨hz1, hz2⟩
      exact mem_jordanAnnulus_iff.mpr ⟨hJ'_out.filledHull_subset_jordanInside hJ' hJout hz1, hz2⟩
  · left
    intro z hz
    exact mem_jordanAnnulus_iff.mpr ⟨hC_out.filledHull_subset_jordanInside hC hJout hz,
      Set.disjoint_left.mp hDisjFH hz⟩

/-- **Planar three-hole sphere curve dichotomy**: inside
`U = jordanInside Jout \ (filledHull J₁ ∪ filledHull J₂)`, given three reference Jordan curves
`J₁', J₂', Jout' ⊆ U` around the three holes, every Jordan curve `C ⊆ U` either has
`filledHull C ⊆ U` (contractible in `U`) or is carried by an ambient isotopy of `ℂ` compactly
supported inside `U` onto `J₁'`, `J₂'`, or `Jout'`. -/
theorem planarThreeHole_jordanCurve_dichotomy {J₁ J₂ Jout J₁' J₂' Jout' C : Set ℂ}
    (hJ₁ : IsJordanCurve J₁) (hJ₂ : IsJordanCurve J₂) (hJout : IsJordanCurve Jout)
    (hJ₁' : IsJordanCurve J₁') (hJ₂' : IsJordanCurve J₂') (hJout' : IsJordanCurve Jout')
    (hC : IsJordanCurve C)
    (hJ₁'_sub : J₁' ⊆ jordanInside Jout \ (filledHull J₁ ∪ filledHull J₂))
    (hJ₁'_enc : JordanStrictlyEncloses J₁ J₁')
    (hJ₁'_disj : Disjoint (filledHull J₂) (filledHull J₁'))
    (hJ₂'_sub : J₂' ⊆ jordanInside Jout \ (filledHull J₁ ∪ filledHull J₂))
    (hJ₂'_enc : JordanStrictlyEncloses J₂ J₂')
    (hJ₂'_disj : Disjoint (filledHull J₁) (filledHull J₂'))
    (hJout'_sub : Jout' ⊆ jordanInside Jout \ (filledHull J₁ ∪ filledHull J₂))
    (hJout'_enc₁ : JordanStrictlyEncloses J₁ Jout')
    (hJout'_enc₂ : JordanStrictlyEncloses J₂ Jout')
    (hC_sub : C ⊆ jordanInside Jout \ (filledHull J₁ ∪ filledHull J₂)) :
    let U := jordanInside Jout \ (filledHull J₁ ∪ filledHull J₂)
    filledHull C ⊆ U ∨
      (∃ (K : Set ℂ) (Φ : AmbientIsotopy ℂ),
        IsCompact K ∧ K ⊆ U ∧
        (∀ (t : I) (z : ℂ), z ∉ K → Φ.toContinuousMap (t, z) = z) ∧
        (Φ.finalHomeomorph '' C = J₁' ∨ Φ.finalHomeomorph '' C = J₂' ∨
          Φ.finalHomeomorph '' C = Jout')) := by
  intro U
  have hU_open : IsOpen U :=
    hJout.isOpen_jordanInside.sdiff
      (hJ₁.isCompact_filledHull.isClosed.union hJ₂.isCompact_filledHull.isClosed)
  have hC_out : JordanStrictlyEncloses C Jout :=
    jordanStrictlyEncloses_of_subset_jordanInside fun z hz ↦ (hC_sub hz).1
  have hJ₁'_out : JordanStrictlyEncloses J₁' Jout :=
    jordanStrictlyEncloses_of_subset_jordanInside fun z hz ↦ (hJ₁'_sub hz).1
  have hJ₂'_out : JordanStrictlyEncloses J₂' Jout :=
    jordanStrictlyEncloses_of_subset_jordanInside fun z hz ↦ (hJ₂'_sub hz).1
  have hJout'_out : JordanStrictlyEncloses Jout' Jout :=
    jordanStrictlyEncloses_of_subset_jordanInside fun z hz ↦ (hJout'_sub hz).1
  have hC_disj₁ : Disjoint C J₁ := Set.disjoint_left.mpr fun z hzC hz1 ↦
    (hC_sub hzC).2 (Or.inl (subset_filledHull hz1))
  have hC_disj₂ : Disjoint C J₂ := Set.disjoint_left.mpr fun z hzC hz2 ↦
    (hC_sub hzC).2 (Or.inr (subset_filledHull hz2))
  have h1 : JordanStrictlyEncloses J₁ C ∨ Disjoint (filledHull J₁) (filledHull C) := by
    rcases hC.disjoint_trichotomy hJ₁ hC_disj₁ with hCEnc | hJEnc | hDisj
    · exfalso; obtain ⟨z, hz⟩ := hC.nonempty
      exact (hC_sub hz).2 (Or.inl
        (mem_jordanInside_iff.mp (hCEnc.filledHull_subset_jordanInside hC hJ₁
          (subset_filledHull hz))).1)
    · exact Or.inl hJEnc
    · exact Or.inr hDisj.symm
  have h2 : JordanStrictlyEncloses J₂ C ∨ Disjoint (filledHull J₂) (filledHull C) := by
    rcases hC.disjoint_trichotomy hJ₂ hC_disj₂ with hCEnc | hJEnc | hDisj
    · exfalso; obtain ⟨z, hz⟩ := hC.nonempty
      exact (hC_sub hz).2 (Or.inr
        (mem_jordanInside_iff.mp (hCEnc.filledHull_subset_jordanInside hC hJ₂
          (subset_filledHull hz))).1)
    · exact Or.inl hJEnc
    · exact Or.inr hDisj.symm
  rcases h1 with hEnc₁ | hDisj₁
  · rcases h2 with hEnc₂ | hDisj₂
    · right
      obtain ⟨K, Φ, hK_comp, hK_sub, hsupp, himg⟩ :=
        exists_ambientIsotopy_complex_of_enclosed_by_same_outer hU_open hJout hC hJout'
          hC_out hJout'_out
          (fun z ⟨hz1, hz2⟩ ↦ ⟨hz1, fun hz12 ↦ hz2 <| by
            rcases hz12 with h | h
            · exact hEnc₁.filledHull_subset_jordanInside hJ₁ hC h
            · exact hEnc₂.filledHull_subset_jordanInside hJ₂ hC h⟩)
          (fun z ⟨hz1, hz2⟩ ↦ ⟨hz1, fun hz12 ↦ hz2 <| by
            rcases hz12 with h | h
            · exact hJout'_enc₁.filledHull_subset_jordanInside hJ₁ hJout' h
            · exact hJout'_enc₂.filledHull_subset_jordanInside hJ₂ hJout' h⟩)
      exact ⟨K, Φ, hK_comp, hK_sub, hsupp, Or.inr (Or.inr himg)⟩
    · right
      obtain ⟨K, Φ, hK_comp, hK_sub, hsupp, himg⟩ :=
        exists_ambientIsotopy_complex_of_encloses_same_hole hU_open hJ₁ hC hJ₁' hEnc₁ hJ₁'_enc
          (fun z ⟨hz1, hz2⟩ ↦ ⟨hC_out.filledHull_subset_jordanInside hC hJout hz1,
            fun hz12 ↦ hz12.elim hz2 (fun h ↦ Set.disjoint_left.mp hDisj₂ h hz1)⟩)
          (fun z ⟨hz1, hz2⟩ ↦ ⟨hJ₁'_out.filledHull_subset_jordanInside hJ₁' hJout hz1,
            fun hz12 ↦ hz12.elim hz2 (fun h ↦ Set.disjoint_left.mp hJ₁'_disj h hz1)⟩)
      exact ⟨K, Φ, hK_comp, hK_sub, hsupp, Or.inl himg⟩
  · rcases h2 with hEnc₂ | hDisj₂
    · right
      obtain ⟨K, Φ, hK_comp, hK_sub, hsupp, himg⟩ :=
        exists_ambientIsotopy_complex_of_encloses_same_hole hU_open hJ₂ hC hJ₂' hEnc₂ hJ₂'_enc
          (fun z ⟨hz1, hz2⟩ ↦ ⟨hC_out.filledHull_subset_jordanInside hC hJout hz1,
            fun hz12 ↦ hz12.elim (fun h ↦ Set.disjoint_left.mp hDisj₁ h hz1) hz2⟩)
          (fun z ⟨hz1, hz2⟩ ↦ ⟨hJ₂'_out.filledHull_subset_jordanInside hJ₂' hJout hz1,
            fun hz12 ↦ hz12.elim (fun h ↦ Set.disjoint_left.mp hJ₂'_disj h hz1) hz2⟩)
      exact ⟨K, Φ, hK_comp, hK_sub, hsupp, Or.inr (Or.inl himg)⟩
    · left
      intro z hz
      exact ⟨hC_out.filledHull_subset_jordanInside hC hJout hz,
        fun hz12 ↦ hz12.elim (fun h ↦ Set.disjoint_left.mp hDisj₁ h hz)
          (fun h ↦ Set.disjoint_left.mp hDisj₂ h hz)⟩

/-- **Three-hole subsurface essential curve classification**: if a planar three-holed sphere
`U = jordanInside Jout \ (filledHull J₁ ∪ filledHull J₂)` embeds as an open subset of a Hausdorff
space `S` via `ψ : ℂ → S`, then every essential simple closed curve `D ⊆ ψ '' U` is ambiently
isotopic in `S` to one of the three reference boundary curves `ψ '' J₁'`, `ψ '' J₂'`, or
`ψ '' Jout'`. -/
theorem planarThreeHole_openEmbedding_essentialCurve_eq {S : Type*} [TopologicalSpace S]
    [T2Space S] {J₁ J₂ Jout J₁' J₂' Jout' : Set ℂ} {ψ : ℂ → S}
    (hJ₁ : IsJordanCurve J₁) (hJ₂ : IsJordanCurve J₂) (hJout : IsJordanCurve Jout)
    (hJ₁' : IsJordanCurve J₁') (hJ₂' : IsJordanCurve J₂') (hJout' : IsJordanCurve Jout')
    (hJ₁'_sub : J₁' ⊆ jordanInside Jout \ (filledHull J₁ ∪ filledHull J₂))
    (hJ₁'_enc : JordanStrictlyEncloses J₁ J₁')
    (hJ₁'_disj : Disjoint (filledHull J₂) (filledHull J₁'))
    (hJ₂'_sub : J₂' ⊆ jordanInside Jout \ (filledHull J₁ ∪ filledHull J₂))
    (hJ₂'_enc : JordanStrictlyEncloses J₂ J₂')
    (hJ₂'_disj : Disjoint (filledHull J₁) (filledHull J₂'))
    (hJout'_sub : Jout' ⊆ jordanInside Jout \ (filledHull J₁ ∪ filledHull J₂))
    (hJout'_enc₁ : JordanStrictlyEncloses J₁ Jout')
    (hJout'_enc₂ : JordanStrictlyEncloses J₂ Jout')
    (hψ : Topology.IsOpenEmbedding
      ((jordanInside Jout \ (filledHull J₁ ∪ filledHull J₂)).domRestrict ψ))
    {D : Set S} (hD : IsEssentialSimpleClosedCurve D)
    (hD_sub : D ⊆ ψ '' (jordanInside Jout \ (filledHull J₁ ∪ filledHull J₂))) :
    IsAmbientlyIsotopicSet D (ψ '' J₁') ∨ IsAmbientlyIsotopicSet D (ψ '' J₂') ∨
      IsAmbientlyIsotopicSet D (ψ '' Jout') := by
  let U : Set ℂ := jordanInside Jout \ (filledHull J₁ ∪ filledHull J₂)
  have hU_open : IsOpen U :=
    hJout.isOpen_jordanInside.sdiff
      (hJ₁.isCompact_filledHull.isClosed.union hJ₂.isCompact_filledHull.isClosed)
  let C : Set ℂ := U ∩ ψ ⁻¹' D
  have hC_sub : C ⊆ U := Set.inter_subset_left
  have hψC : ψ '' C = D := by
    ext x; constructor
    · rintro ⟨z, ⟨_, hzD⟩, rfl⟩; exact hzD
    · intro hx; obtain ⟨z, hzU, rfl⟩ := hD_sub hx; exact ⟨z, ⟨hzU, hx⟩, rfl⟩
  have hD_rng : ∀ x : D, x.1 ∈ Set.range (U.domRestrict ψ) := fun x ↦ by
    obtain ⟨z, hzU, hzx⟩ := hD_sub x.2
    exact ⟨⟨z, hzU⟩, hzx⟩
  let eUD : C ≃ₜ D :=
    { toFun := fun z ↦ ⟨ψ z.1, z.2.2⟩
      invFun := fun x ↦
        ⟨(hψ.isEmbedding.toHomeomorph.symm ⟨x.1, hD_rng x⟩).1,
          (hψ.isEmbedding.toHomeomorph.symm ⟨x.1, hD_rng x⟩).2, by
            change ψ (hψ.isEmbedding.toHomeomorph.symm ⟨x.1, hD_rng x⟩).1 ∈ D
            have hval : ψ (hψ.isEmbedding.toHomeomorph.symm ⟨x.1, hD_rng x⟩).1 = x.1 :=
              congrArg Subtype.val (hψ.isEmbedding.toHomeomorph.apply_symm_apply ⟨x.1, hD_rng x⟩)
            rw [hval]; exact x.2⟩
      left_inv := fun z ↦ Subtype.ext <| by
        dsimp only
        have h1 : hψ.isEmbedding.toHomeomorph.symm ⟨ψ z.1, ⟨⟨z.1, z.2.1⟩, rfl⟩⟩ = ⟨z.1, z.2.1⟩ :=
          hψ.isEmbedding.toHomeomorph.symm_apply_apply ⟨z.1, z.2.1⟩
        exact congrArg Subtype.val h1
      right_inv := fun x ↦ Subtype.ext <| by
        dsimp only
        exact congrArg Subtype.val (hψ.isEmbedding.toHomeomorph.apply_symm_apply ⟨x.1, hD_rng x⟩)
      continuous_toFun :=
        (hψ.continuous.comp (continuous_subtype_val.subtype_mk (fun z : C ↦ z.2.1))).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp (hψ.isEmbedding.toHomeomorph.symm.continuous.comp
          (continuous_subtype_val.subtype_mk hD_rng))).subtype_mk _ }
  have hC_J : IsJordanCurve C := by
    obtain ⟨φ⟩ := hD.1
    rw [isJordanCurve_iff]
    exact ⟨eUD.trans φ.symm⟩
  rcases planarThreeHole_jordanCurve_dichotomy hJ₁ hJ₂ hJout hJ₁' hJ₂' hJout' hC_J
      hJ₁'_sub hJ₁'_enc hJ₁'_disj hJ₂'_sub hJ₂'_enc hJ₂'_disj hJout'_sub hJout'_enc₁ hJout'_enc₂
      hC_sub with hnull | ⟨K, Φ, hK_comp, hK_sub, hsupp, himg⟩
  · exfalso
    obtain ⟨u₀, ⟨H⟩⟩ := nullhomotopic_of_filledHull_subset hC_J hnull
    have hD_null : ∃ x₀ : S,
        (⟨Subtype.val, continuous_subtype_val⟩ : C(D, S)).Homotopic
          (ContinuousMap.const D x₀) := by
      refine ⟨ψ u₀.1, ⟨⟨⟨fun p ↦ U.domRestrict ψ (H (p.1, eUD.symm p.2)),
        hψ.continuous.comp (H.continuous.comp (continuous_fst.prodMk
          (eUD.symm.continuous.comp continuous_snd)))⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩⟩
      · change U.domRestrict ψ (H (0, eUD.symm x)) = x.1
        rw [H.apply_zero]
        change ψ (eUD.symm x).1 = x.1
        exact congrArg Subtype.val (eUD.apply_symm_apply x)
      · change U.domRestrict ψ (H (1, eUD.symm x)) = ψ u₀.1
        rw [H.apply_one]; rfl
    exact hD.2 hD_null
  · let Ψ : AmbientIsotopy S := pushAmbientIsotopyOn hU_open hψ hK_comp hK_sub Φ hsupp
    have hΨ_img : Ψ.finalHomeomorph '' D = ψ '' (Φ.finalHomeomorph '' C) := by
      rw [← hψC, Set.image_image, Set.image_image]
      ext x; simp only [Set.mem_image]
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨z, hz, ?_⟩
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
          AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
        exact (pushAmbientIsotopyOn_apply_of_mem hU_open hψ hK_comp hK_sub Φ hsupp 1
          (hC_sub hz)).symm
      · rintro ⟨z, hz, rfl⟩
        refine ⟨z, hz, ?_⟩
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
          AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
        exact pushAmbientIsotopyOn_apply_of_mem hU_open hψ hK_comp hK_sub Φ hsupp 1 (hC_sub hz)
    rcases himg with h1 | h2 | h3
    · exact Or.inl ⟨Ψ, by rw [hΨ_img, h1]⟩
    · exact Or.inr (Or.inl ⟨Ψ, by rw [hΨ_img, h2]⟩)
    · exact Or.inr (Or.inr ⟨Ψ, by rw [hΨ_img, h3]⟩)

end PlanarHoleDichotomy

/-! ### Section 3: Connected-Frontier Separation and Annular Radial Push Isotopies -/

section AnnularRadialPush

/-- A connected set disjoint from the frontier of an open set `U` that meets `U` lies inside
`U`. -/
theorem subset_open_of_isConnected_disjoint_frontier {X : Type*} [TopologicalSpace X]
    {U K : Set X} (hU : IsOpen U) (hK : IsConnected K) (hdisj : Disjoint K (frontier U))
    (hinter : (K ∩ U).Nonempty) : K ⊆ U := by
  have hdisj_compl : Disjoint U (closure U)ᶜ :=
    Set.disjoint_left.mpr fun x hxU hxnc ↦ hxnc (subset_closure hxU)
  have hcov : K ⊆ U ∪ (closure U)ᶜ := fun x hxK ↦ by
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · right; intro hxcl
      exact Set.disjoint_left.mp hdisj hxK ⟨hxcl, by rwa [hU.interior_eq]⟩
  rcases hK.isPreconnected.subset_or_subset hU isClosed_closure.isOpen_compl hdisj_compl hcov with
      h1 | h2
  · exact h1
  · exfalso
    obtain ⟨x, hxK, hxU⟩ := hinter
    exact (h2 hxK) (subset_closure hxU)

/-- A connected set disjoint from the frontier of an open set `U` with a point outside `U` is
disjoint from `U`. -/
theorem isConnected_inter_empty_of_disjoint_frontier {X : Type*} [TopologicalSpace X]
    {U K : Set X} (hU : IsOpen U) (hK : IsConnected K) (hdisj : Disjoint K (frontier U))
    (hout : ∃ x ∈ K, x ∉ U) : Disjoint K U := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hsub := subset_open_of_isConnected_disjoint_frontier hU hK hdisj
    (Set.nonempty_iff_ne_empty.mpr hne)
  obtain ⟨x, hxK, hxU⟩ := hout
  exact hxU (hsub hxK)

/-- Radial ambient isotopy pushing compact `D` out of `jordanAnnulus C₁ C₂ ∪ C₂` past the outer
boundary `C₂` into an open neighborhood `V ⊇ C₂`, supported inside
`U ∩ (jordanAnnulus C₁ C₂ ∪ V)` and disjoint from `C₁`. -/
theorem radialPushOut_annulus {U : Set ℂ} (hU : IsOpen U) {V : Set ℂ} (hV : IsOpen V)
    {C₁ C₂ : Set ℂ} (hC₁ : IsJordanCurve C₁) (hC₂ : IsJordanCurve C₂)
    (hEnc : JordanStrictlyEncloses C₁ C₂) (hcl_sub : closure (jordanAnnulus C₁ C₂) ⊆ U)
    (hC₂V : C₂ ⊆ V) {D : Set ℂ} (hD_comp : IsCompact D) (hD_disj : Disjoint D C₁) :
    ∃ (K : Set ℂ) (Φ : AmbientIsotopy ℂ),
      IsCompact K ∧ K ⊆ U ∩ (jordanAnnulus C₁ C₂ ∪ V) ∧
      Disjoint K C₁ ∧
      (∀ (t : I) (z : ℂ), z ∉ K → Φ.toContinuousMap (t, z) = z) ∧
      (∀ z ∈ D ∩ (jordanAnnulus C₁ C₂ ∪ C₂),
        Φ.finalHomeomorph z ∈ V \ (jordanAnnulus C₁ C₂ ∪ C₂)) ∧
      (∀ z : ℂ, z ∉ jordanAnnulus C₁ C₂ ∪ C₂ →
        Φ.finalHomeomorph z ∉ jordanAnnulus C₁ C₂ ∪ C₂) := by
  obtain ⟨e, heS1, heS2, heOpen, heCl⟩ :=
    exists_homeomorph_annulus_of_jordanStrictlyEncloses hC₁ hC₂ hEnc zero_lt_one one_lt_two
  have hUV : IsOpen (e ⁻¹' (U ∩ V)) := (hU.inter hV).preimage e.continuous
  have hC₂_cl : C₂ ⊆ closure (jordanAnnulus C₁ C₂) := fun x hx ↦
    frontier_subset_closure (hEnc.frontier_jordanAnnulus hC₁ hC₂ ▸ Or.inr hx)
  have hS2_sub : sphere (0 : ℂ) 2 ⊆ e ⁻¹' (U ∩ V) := fun z hz ↦ by
    have hzC2 : e z ∈ C₂ := heS2 ▸ ⟨z, hz, rfl⟩
    exact ⟨hcl_sub (hC₂_cl hzC2), hC₂V hzC2⟩
  obtain ⟨ε₁, hε₁, hth₁⟩ :=
    (isCompact_sphere (0 : ℂ) 2).exists_thickening_subset_open hUV hS2_sub
  set η : ℝ := min (ε₁ / 4) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have h2η_lt : 2 * η < ε₁ := by
    have : η ≤ ε₁ / 4 := min_le_left _ _; linarith
  have hcl_in_V : closedAnnulus 2 (2 + 2 * η) ⊆ e ⁻¹' (U ∩ V) := fun z hz ↦ hth₁ <| by
    have hzn := mem_closedAnnulus.mp hz
    rw [Metric.mem_thickening_iff]
    have hz0 : 0 < ‖z‖ := by linarith
    refine ⟨((2 : ℝ) / ‖z‖) • z, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hz0.ne']
    · rw [dist_eq_norm, show z - ((2 : ℝ) / ‖z‖) • z = (1 - 2 / ‖z‖) • z by
        rw [sub_smul, one_smul], norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hz0).mpr hzn.1))]
      have : (1 - 2 / ‖z‖) * ‖z‖ = ‖z‖ - 2 := by field_simp [hz0.ne']
      rw [this]; linarith
  have hD_gap : ∃ δ > 0, δ < 1 / 2 ∧
      ∀ z ∈ e.symm '' (D ∩ (jordanAnnulus C₁ C₂ ∪ C₂)), 1 + δ ≤ ‖z‖ := by
    let KD : Set ℂ := e.symm '' (D ∩ closure (jordanAnnulus C₁ C₂))
    have hKD_comp : IsCompact KD :=
      (hD_comp.inter_right isClosed_closure).image e.symm.continuous
    by_cases hne : KD.Nonempty
    · obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hKD_comp.exists_isMinOn hne continuous_norm.continuousOn
      obtain ⟨x₀, ⟨hx₀D, hx₀cl⟩, hw₀_eq⟩ := hw₀_mem
      have hw₀_ann : 1 ≤ ‖w₀‖ ∧ ‖w₀‖ ≤ 2 := by
        rw [← heCl] at hx₀cl
        obtain ⟨u, hu, hux⟩ := hx₀cl
        have huw : u = w₀ := by rw [← hw₀_eq, ← hux, e.symm_apply_apply]
        rwa [← huw]
      have hw₀_gt : 1 < ‖w₀‖ := by
        rcases eq_or_lt_of_le hw₀_ann.1 with h1 | h1
        · exfalso
          have : x₀ ∈ C₁ := by
            rw [← heS1]
            exact ⟨w₀, mem_sphere_zero_iff_norm.mpr h1.symm, by rw [← hw₀_eq, e.apply_symm_apply]⟩
          exact Set.disjoint_left.mp hD_disj hx₀D this
        · exact h1
      set δ : ℝ := min ((‖w₀‖ - 1) / 2) (1 / 4)
      refine ⟨δ, lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
        fun z ⟨x, ⟨hxD, hxA⟩, hxz⟩ ↦ ?_⟩
      have hxcl : x ∈ closure (jordanAnnulus C₁ C₂) :=
        hxA.elim (fun hA ↦ subset_closure hA) (fun h2 ↦ hC₂_cl h2)
      have hle : ‖w₀‖ ≤ ‖z‖ := hw₀_min ⟨x, ⟨hxD, hxcl⟩, hxz⟩
      have : δ ≤ (‖w₀‖ - 1) / 2 := min_le_left _ _
      linarith
    · refine ⟨1 / 4, by norm_num, by norm_num, fun z ⟨x, ⟨hxD, hxA⟩, hxz⟩ ↦ ?_⟩
      exfalso; apply hne
      exact ⟨z, x, ⟨hxD, hxA.elim (fun hA ↦ subset_closure hA) (fun h2 ↦ hC₂_cl h2)⟩, hxz⟩
  obtain ⟨δ, hδ, hδ_lt, hD_lo⟩ := hD_gap
  have hr1 : 0 < 1 + δ / 2 := by linarith
  have h1a : 1 + δ / 2 < 1 + δ := by linarith
  have ha2 : 1 + δ < 2 + 2 * η := by linarith
  have h1b : 1 + δ / 2 < 2 + η := by linarith
  have hb2 : 2 + η < 2 + 2 * η := by linarith
  let R : AmbientIsotopy ℂ := radialBumpIsotopy hr1 h1a ha2 h1b hb2
  have hR_sph : R.finalHomeomorph '' sphere 0 (1 + δ) = sphere 0 (2 + η) :=
    radialBumpIsotopy_final_sphere hr1 h1a ha2 h1b hb2
  have hR_ball : R.finalHomeomorph '' ball (0 : ℂ) (1 + δ) = ball (0 : ℂ) (2 + η) := by
    rw [← jordanInside_sphere 0 (by linarith), ← jordanInside_sphere 0 (by linarith),
      ← hR_sph, image_jordanInside_homeomorph]
  have hR_ge : ∀ z : ℂ, 1 + δ ≤ ‖z‖ → 2 + η ≤ ‖R.finalHomeomorph z‖ := fun z hz ↦ by
    by_contra hlt; push Not at hlt
    have hmem : R.finalHomeomorph z ∈ ball (0 : ℂ) (2 + η) := by
      rwa [Metric.mem_ball, dist_zero_right]
    rw [← hR_ball] at hmem
    obtain ⟨w, hw, hwz⟩ := hmem
    have hweq : w = z := R.finalHomeomorph.injective hwz
    rw [hweq, Metric.mem_ball, dist_zero_right] at hw
    linarith
  have hR_le : ∀ z : ℂ, ‖z‖ ≤ 2 + 2 * η → ‖R.finalHomeomorph z‖ ≤ 2 + 2 * η := fun z hz ↦ by
    by_contra hgt; push Not at hgt
    have hfix : R.finalHomeomorph (R.finalHomeomorph z) = R.finalHomeomorph z := by
      rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      exact radialBumpIsotopy_fix hr1 h1a ha2 h1b hb2 1 (Or.inr hgt.le)
    have heq := R.finalHomeomorph.injective hfix
    rw [heq] at hgt; linarith
  let Kann : Set ℂ := closedAnnulus (1 + δ / 2) (2 + 2 * η)
  have hKann_comp : IsCompact Kann := by
    have : Kann = closedBall (0 : ℂ) (2 + 2 * η) \ ball (0 : ℂ) (1 + δ / 2) := by
      ext z; simp [Kann, and_comm]
    rw [this]; exact (isCompact_closedBall 0 _).diff isOpen_ball
  refine ⟨e '' Kann, R.conj e, hKann_comp.image e.continuous, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hzn := mem_closedAnnulus.mp hz
    by_cases h2 : ‖z‖ < 2
    · have hA : e z ∈ jordanAnnulus C₁ C₂ := heOpen ▸ ⟨z, ⟨by linarith, h2⟩, rfl⟩
      exact ⟨hcl_sub (subset_closure hA), Or.inl hA⟩
    · push Not at h2
      have hUVz := hcl_in_V (mem_closedAnnulus.mpr ⟨h2, hzn.2⟩)
      exact ⟨hUVz.1, Or.inr hUVz.2⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hz1
    rw [← heS1] at hz1
    obtain ⟨w, hw, hweq⟩ := hz1
    have hzw : z = w := e.injective hweq.symm
    have h1 := mem_sphere_zero_iff_norm.mp hw
    have h2 := (mem_closedAnnulus.mp hz).1
    rw [hzw, h1] at h2; linarith
  · intro t z hz
    have hnot : ‖e.symm z‖ ≤ 1 + δ / 2 ∨ 2 + 2 * η ≤ ‖e.symm z‖ := by
      by_contra h; push Not at h
      exact hz ⟨e.symm z, mem_closedAnnulus.mpr ⟨h.1.le, h.2.le⟩, e.apply_symm_apply z⟩
    rw [AmbientIsotopy.conj_apply, radialBumpIsotopy_fix hr1 h1a ha2 h1b hb2 t hnot,
      e.apply_symm_apply]
  · intro x ⟨hxD, hxA⟩
    have hlo : 1 + δ ≤ ‖e.symm x‖ := hD_lo (e.symm x) ⟨x, ⟨hxD, hxA⟩, rfl⟩
    have hhi : ‖e.symm x‖ ≤ 2 := by
      rcases hxA with hA | h2
      · rw [← heOpen] at hA; obtain ⟨w, hw, hwx⟩ := hA
        have : e.symm x = w := by rw [← hwx, e.symm_apply_apply]
        rw [this]; exact hw.2.le
      · rw [← heS2] at h2; obtain ⟨w, hw, hwx⟩ := h2
        have : e.symm x = w := by rw [← hwx, e.symm_apply_apply]
        rw [this]; exact (mem_sphere_zero_iff_norm.mp hw).le
    have hval : (R.conj e).finalHomeomorph x = e (R.finalHomeomorph (e.symm x)) := by
      rw [AmbientIsotopy.finalHomeomorph_conj]; rfl
    rw [hval]
    have hge := hR_ge (e.symm x) hlo
    have hle := hR_le (e.symm x) (by linarith)
    refine ⟨(hcl_in_V (mem_closedAnnulus.mpr ⟨by linarith, hle⟩)).2, ?_⟩
    rintro (hA | h2)
    · rw [← heOpen] at hA; obtain ⟨w, hw, hweq⟩ := hA
      have : R.finalHomeomorph (e.symm x) = w := e.injective hweq.symm
      rw [this] at hge; linarith [hw.2]
    · rw [← heS2] at h2; obtain ⟨w, hw, hweq⟩ := h2
      have : R.finalHomeomorph (e.symm x) = w := e.injective hweq.symm
      rw [this, mem_sphere_zero_iff_norm.mp hw] at hge; linarith
  · intro x hx
    have hval : (R.conj e).finalHomeomorph x = e (R.finalHomeomorph (e.symm x)) := by
      rw [AmbientIsotopy.finalHomeomorph_conj]; rfl
    rw [hval]
    have hcase : ‖e.symm x‖ ≤ 1 ∨ 2 < ‖e.symm x‖ := by
      by_contra h; push Not at h
      rcases eq_or_lt_of_le h.2 with h2 | h2
      · exact hx (Or.inr (heS2 ▸ ⟨e.symm x, mem_sphere_zero_iff_norm.mpr h2, e.apply_symm_apply x⟩))
      · exact hx (Or.inl (heOpen ▸ ⟨e.symm x, ⟨h.1, h2⟩, e.apply_symm_apply x⟩))
    rcases hcase with hle1 | hgt2
    · have hfix : R.finalHomeomorph (e.symm x) = e.symm x := by
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
        exact radialBumpIsotopy_fix hr1 h1a ha2 h1b hb2 1 (Or.inl (by linarith))
      rw [hfix, e.apply_symm_apply]; exact hx
    · have hge := hR_ge (e.symm x) (by linarith)
      rintro (hA | h2)
      · rw [← heOpen] at hA; obtain ⟨w, hw, hweq⟩ := hA
        have : R.finalHomeomorph (e.symm x) = w := e.injective hweq.symm
        rw [this] at hge; linarith [hw.2]
      · rw [← heS2] at h2; obtain ⟨w, hw, hweq⟩ := h2
        have : R.finalHomeomorph (e.symm x) = w := e.injective hweq.symm
        rw [this, mem_sphere_zero_iff_norm.mp hw] at hge; linarith

/-- Radial ambient isotopy pushing compact `D` out of `jordanAnnulus C₁ C₂ ∪ C₁` past the inner
boundary `C₁` into an open neighborhood `V ⊇ C₁`, supported inside
`U ∩ (jordanAnnulus C₁ C₂ ∪ V)` and disjoint from `C₂`. -/
theorem radialPushIn_annulus {U : Set ℂ} (hU : IsOpen U) {V : Set ℂ} (hV : IsOpen V)
    {C₁ C₂ : Set ℂ} (hC₁ : IsJordanCurve C₁) (hC₂ : IsJordanCurve C₂)
    (hEnc : JordanStrictlyEncloses C₁ C₂) (hcl_sub : closure (jordanAnnulus C₁ C₂) ⊆ U)
    (hC₁V : C₁ ⊆ V) {D : Set ℂ} (hD_comp : IsCompact D) (hD_disj : Disjoint D C₂) :
    ∃ (K : Set ℂ) (Φ : AmbientIsotopy ℂ),
      IsCompact K ∧ K ⊆ U ∩ (jordanAnnulus C₁ C₂ ∪ V) ∧
      Disjoint K C₂ ∧
      (∀ (t : I) (z : ℂ), z ∉ K → Φ.toContinuousMap (t, z) = z) ∧
      (∀ z ∈ D ∩ (jordanAnnulus C₁ C₂ ∪ C₁),
        Φ.finalHomeomorph z ∈ V \ (jordanAnnulus C₁ C₂ ∪ C₁)) ∧
      (∀ z : ℂ, z ∉ jordanAnnulus C₁ C₂ ∪ C₁ →
        Φ.finalHomeomorph z ∉ jordanAnnulus C₁ C₂ ∪ C₁) := by
  obtain ⟨e, heS1, heS2, heOpen, heCl⟩ :=
    exists_homeomorph_annulus_of_jordanStrictlyEncloses hC₁ hC₂ hEnc zero_lt_one one_lt_two
  have hUV : IsOpen (e ⁻¹' (U ∩ V)) := (hU.inter hV).preimage e.continuous
  have hC₁_cl : C₁ ⊆ closure (jordanAnnulus C₁ C₂) := fun x hx ↦
    frontier_subset_closure (hEnc.frontier_jordanAnnulus hC₁ hC₂ ▸ Or.inl hx)
  have hS1_sub : sphere (0 : ℂ) 1 ⊆ e ⁻¹' (U ∩ V) := fun z hz ↦ by
    have hzC1 : e z ∈ C₁ := heS1 ▸ ⟨z, hz, rfl⟩
    exact ⟨hcl_sub (hC₁_cl hzC1), hC₁V hzC1⟩
  obtain ⟨ε₁, hε₁, hth₁⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hUV hS1_sub
  set η : ℝ := min (ε₁ / 4) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have h2η_lt : 2 * η < ε₁ := by
    have : η ≤ ε₁ / 4 := min_le_left _ _; linarith
  have h1_sub_pos : 0 < 1 - 2 * η := by
    have : η ≤ 1 / 4 := min_le_right _ _; linarith
  have hcl_in_V : closedAnnulus (1 - 2 * η) 1 ⊆ e ⁻¹' (U ∩ V) := fun z hz ↦ hth₁ <| by
    have hzn := mem_closedAnnulus.mp hz
    rw [Metric.mem_thickening_iff]
    have hz0 : 0 < ‖z‖ := by linarith
    refine ⟨((1 : ℝ) / ‖z‖) • z, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hz0.ne']
    · rw [dist_eq_norm, show z - ((1 : ℝ) / ‖z‖) • z = (1 - 1 / ‖z‖) • z by
        rw [sub_smul, one_smul], norm_smul,
        show ‖(1 : ℝ) - 1 / ‖z‖‖ = 1 / ‖z‖ - 1 by
          rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((one_le_div hz0).mpr hzn.2))]; ring]
      have : (1 / ‖z‖ - 1) * ‖z‖ = 1 - ‖z‖ := by field_simp [hz0.ne']
      rw [this]; linarith
  have hD_gap : ∃ δ > 0, δ < 1 / 2 ∧
      ∀ z ∈ e.symm '' (D ∩ (jordanAnnulus C₁ C₂ ∪ C₁)), ‖z‖ ≤ 2 - δ := by
    let KD : Set ℂ := e.symm '' (D ∩ closure (jordanAnnulus C₁ C₂))
    have hKD_comp : IsCompact KD :=
      (hD_comp.inter_right isClosed_closure).image e.symm.continuous
    by_cases hne : KD.Nonempty
    · obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := hKD_comp.exists_isMaxOn hne continuous_norm.continuousOn
      obtain ⟨x₀, ⟨hx₀D, hx₀cl⟩, hw₀_eq⟩ := hw₀_mem
      have hw₀_ann : 1 ≤ ‖w₀‖ ∧ ‖w₀‖ ≤ 2 := by
        rw [← heCl] at hx₀cl
        obtain ⟨u, hu, hux⟩ := hx₀cl
        have huw : u = w₀ := by rw [← hw₀_eq, ← hux, e.symm_apply_apply]
        rwa [← huw]
      have hw₀_lt : ‖w₀‖ < 2 := by
        rcases eq_or_lt_of_le hw₀_ann.2 with h2 | h2
        · exfalso
          have : x₀ ∈ C₂ := by
            rw [← heS2]
            exact ⟨w₀, mem_sphere_zero_iff_norm.mpr h2, by rw [← hw₀_eq, e.apply_symm_apply]⟩
          exact Set.disjoint_left.mp hD_disj hx₀D this
        · exact h2
      set δ : ℝ := min ((2 - ‖w₀‖) / 2) (1 / 4)
      refine ⟨δ, lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
        fun z ⟨x, ⟨hxD, hxA⟩, hxz⟩ ↦ ?_⟩
      have hxcl : x ∈ closure (jordanAnnulus C₁ C₂) :=
        hxA.elim (fun hA ↦ subset_closure hA) (fun h1 ↦ hC₁_cl h1)
      have hle : ‖z‖ ≤ ‖w₀‖ := hw₀_max ⟨x, ⟨hxD, hxcl⟩, hxz⟩
      have : δ ≤ (2 - ‖w₀‖) / 2 := min_le_left _ _
      linarith
    · refine ⟨1 / 4, by norm_num, by norm_num, fun z ⟨x, ⟨hxD, hxA⟩, hxz⟩ ↦ ?_⟩
      exfalso; apply hne
      exact ⟨z, x, ⟨hxD, hxA.elim (fun hA ↦ subset_closure hA) (fun h1 ↦ hC₁_cl h1)⟩, hxz⟩
  obtain ⟨δ, hδ, hδ_lt, hD_hi⟩ := hD_gap
  have hr1 : 0 < 1 - 2 * η := h1_sub_pos
  have h1a : 1 - 2 * η < 2 - δ := by linarith
  have ha2 : 2 - δ < 2 - δ / 2 := by linarith
  have h1b : 1 - 2 * η < 1 - η := by linarith
  have hb2 : 1 - η < 2 - δ / 2 := by linarith
  let R : AmbientIsotopy ℂ := radialBumpIsotopy hr1 h1a ha2 h1b hb2
  have hR_sph : R.finalHomeomorph '' sphere 0 (2 - δ) = sphere 0 (1 - η) :=
    radialBumpIsotopy_final_sphere hr1 h1a ha2 h1b hb2
  have hR_cl : R.finalHomeomorph '' closedBall (0 : ℂ) (2 - δ) = closedBall (0 : ℂ) (1 - η) := by
    have hcl1 : filledHull (sphere (0 : ℂ) (2 - δ)) = closedBall (0 : ℂ) (2 - δ) := by
      have hball := jordanInside_sphere (0 : ℂ) (by linarith : (0 : ℝ) ≤ 2 - δ)
      ext w; simp only [Metric.mem_closedBall, dist_zero_right]
      constructor
      · intro hw
        by_cases hws : w ∈ sphere (0 : ℂ) (2 - δ)
        · exact (mem_sphere_zero_iff_norm.mp hws).le
        · have : w ∈ jordanInside (sphere (0 : ℂ) (2 - δ)) := mem_jordanInside_iff.mpr ⟨hw, hws⟩
          rw [hball, Metric.mem_ball, dist_zero_right] at this; exact this.le
      · intro hw
        rcases eq_or_lt_of_le hw with h | h
        · exact subset_filledHull (mem_sphere_zero_iff_norm.mpr h)
        · have : w ∈ jordanInside (sphere (0 : ℂ) (2 - δ)) := by
            rw [hball, Metric.mem_ball, dist_zero_right]; exact h
          exact (mem_jordanInside_iff.mp this).1
    have hcl2 : filledHull (sphere (0 : ℂ) (1 - η)) = closedBall (0 : ℂ) (1 - η) := by
      have hball := jordanInside_sphere (0 : ℂ) (by linarith : (0 : ℝ) ≤ 1 - η)
      ext w; simp only [Metric.mem_closedBall, dist_zero_right]
      constructor
      · intro hw
        by_cases hws : w ∈ sphere (0 : ℂ) (1 - η)
        · exact (mem_sphere_zero_iff_norm.mp hws).le
        · have : w ∈ jordanInside (sphere (0 : ℂ) (1 - η)) := mem_jordanInside_iff.mpr ⟨hw, hws⟩
          rw [hball, Metric.mem_ball, dist_zero_right] at this; exact this.le
      · intro hw
        rcases eq_or_lt_of_le hw with h | h
        · exact subset_filledHull (mem_sphere_zero_iff_norm.mpr h)
        · have : w ∈ jordanInside (sphere (0 : ℂ) (1 - η)) := by
            rw [hball, Metric.mem_ball, dist_zero_right]; exact h
          exact (mem_jordanInside_iff.mp this).1
    rw [← hcl1, ← hcl2, ← hR_sph, image_filledHull_homeomorph]
  have hR_le : ∀ z : ℂ, ‖z‖ ≤ 2 - δ → ‖R.finalHomeomorph z‖ ≤ 1 - η := fun z hz ↦ by
    have hmem : R.finalHomeomorph z ∈ closedBall (0 : ℂ) (1 - η) :=
      hR_cl ▸ ⟨z, by rwa [Metric.mem_closedBall, dist_zero_right], rfl⟩
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  have hR_ge : ∀ z : ℂ, 1 - 2 * η ≤ ‖z‖ → 1 - 2 * η ≤ ‖R.finalHomeomorph z‖ := fun z hz ↦ by
    by_contra hlt; push Not at hlt
    have hfix : R.finalHomeomorph (R.finalHomeomorph z) = R.finalHomeomorph z := by
      rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      exact radialBumpIsotopy_fix hr1 h1a ha2 h1b hb2 1 (Or.inl hlt.le)
    have heq := R.finalHomeomorph.injective hfix
    rw [heq] at hlt; linarith
  let Kann : Set ℂ := closedAnnulus (1 - 2 * η) (2 - δ / 2)
  have hKann_comp : IsCompact Kann := by
    have : Kann = closedBall (0 : ℂ) (2 - δ / 2) \ ball (0 : ℂ) (1 - 2 * η) := by
      ext z; simp [Kann, and_comm]
    rw [this]; exact (isCompact_closedBall 0 _).diff isOpen_ball
  refine ⟨e '' Kann, R.conj e, hKann_comp.image e.continuous, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hzn := mem_closedAnnulus.mp hz
    by_cases h1 : 1 < ‖z‖
    · have hA : e z ∈ jordanAnnulus C₁ C₂ := heOpen ▸ ⟨z, ⟨h1, by linarith⟩, rfl⟩
      exact ⟨hcl_sub (subset_closure hA), Or.inl hA⟩
    · push Not at h1
      have hUVz := hcl_in_V (mem_closedAnnulus.mpr ⟨hzn.1, h1⟩)
      exact ⟨hUVz.1, Or.inr hUVz.2⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hz2
    rw [← heS2] at hz2
    obtain ⟨w, hw, hweq⟩ := hz2
    have hzw : z = w := e.injective hweq.symm
    have h1 := mem_sphere_zero_iff_norm.mp hw
    have h2 := (mem_closedAnnulus.mp hz).2
    rw [hzw, h1] at h2; linarith
  · intro t z hz
    have hnot : ‖e.symm z‖ ≤ 1 - 2 * η ∨ 2 - δ / 2 ≤ ‖e.symm z‖ := by
      by_contra h; push Not at h
      exact hz ⟨e.symm z, mem_closedAnnulus.mpr ⟨h.1.le, h.2.le⟩, e.apply_symm_apply z⟩
    rw [AmbientIsotopy.conj_apply, radialBumpIsotopy_fix hr1 h1a ha2 h1b hb2 t hnot,
      e.apply_symm_apply]
  · intro x ⟨hxD, hxA⟩
    have hhi : ‖e.symm x‖ ≤ 2 - δ := hD_hi (e.symm x) ⟨x, ⟨hxD, hxA⟩, rfl⟩
    have hlo : 1 ≤ ‖e.symm x‖ := by
      rcases hxA with hA | h1
      · rw [← heOpen] at hA; obtain ⟨w, hw, hwx⟩ := hA
        have : e.symm x = w := by rw [← hwx, e.symm_apply_apply]
        rw [this]; exact hw.1.le
      · rw [← heS1] at h1; obtain ⟨w, hw, hwx⟩ := h1
        have : e.symm x = w := by rw [← hwx, e.symm_apply_apply]
        rw [this]; exact (mem_sphere_zero_iff_norm.mp hw).ge
    have hval : (R.conj e).finalHomeomorph x = e (R.finalHomeomorph (e.symm x)) := by
      rw [AmbientIsotopy.finalHomeomorph_conj]; rfl
    rw [hval]
    have hle := hR_le (e.symm x) hhi
    have hge := hR_ge (e.symm x) (by linarith)
    refine ⟨(hcl_in_V (mem_closedAnnulus.mpr ⟨hge, by linarith⟩)).2, ?_⟩
    rintro (hA | h1)
    · rw [← heOpen] at hA; obtain ⟨w, hw, hweq⟩ := hA
      have : R.finalHomeomorph (e.symm x) = w := e.injective hweq.symm
      rw [this] at hle; linarith [hw.1]
    · rw [← heS1] at h1; obtain ⟨w, hw, hweq⟩ := h1
      have : R.finalHomeomorph (e.symm x) = w := e.injective hweq.symm
      rw [this, mem_sphere_zero_iff_norm.mp hw] at hle; linarith
  · intro x hx
    have hval : (R.conj e).finalHomeomorph x = e (R.finalHomeomorph (e.symm x)) := by
      rw [AmbientIsotopy.finalHomeomorph_conj]; rfl
    rw [hval]
    have hcase : ‖e.symm x‖ < 1 ∨ 2 ≤ ‖e.symm x‖ := by
      by_contra h; push Not at h
      rcases eq_or_lt_of_le h.1 with h1 | h1
      · exact hx (Or.inr (heS1 ▸ ⟨e.symm x, mem_sphere_zero_iff_norm.mpr h1.symm,
          e.apply_symm_apply x⟩))
      · exact hx (Or.inl (heOpen ▸ ⟨e.symm x, ⟨h1, h.2⟩, e.apply_symm_apply x⟩))
    rcases hcase with hlt1 | hge2
    · have hle := hR_le (e.symm x) (by linarith)
      rintro (hA | h1)
      · rw [← heOpen] at hA; obtain ⟨w, hw, hweq⟩ := hA
        have : R.finalHomeomorph (e.symm x) = w := e.injective hweq.symm
        rw [this] at hle; linarith [hw.1]
      · rw [← heS1] at h1; obtain ⟨w, hw, hweq⟩ := h1
        have : R.finalHomeomorph (e.symm x) = w := e.injective hweq.symm
        rw [this, mem_sphere_zero_iff_norm.mp hw] at hle; linarith
    · have hfix : R.finalHomeomorph (e.symm x) = e.symm x := by
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
        exact radialBumpIsotopy_fix hr1 h1a ha2 h1b hb2 1 (Or.inr (by linarith))
      rw [hfix, e.apply_symm_apply]; exact hx


end AnnularRadialPush

end TopologicalSpace
