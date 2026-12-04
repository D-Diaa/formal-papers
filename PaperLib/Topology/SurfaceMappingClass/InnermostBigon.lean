module

public import PaperLib.Topology.SurfaceMappingClass.GeodesicBigon

/-!
# Innermost Bigon Extraction on Hyperbolic Surfaces

Given an essential simple closed curve `f : C(Circle, HyperbolicSurface g hg)` whose equivariant
lift `c : C(ℝ, ℍ)` is transverse to all deck translates of the closed geodesic axis `L` and meets
`closedGeodesicSet` finitely many times (and at least once), this file proves
`exists_innermost_bigon`: there exists an innermost bigon bounded by an arc `c '' Icc t₁ t₂` and a
geodesic segment on some translate `δ • L` whose open Jordan interior meets no translate `δ' • L`
and no translate `η • Set.range c`.
-/

@[expose] public section

open scoped Real Topology UpperHalfPlane unitInterval MatrixGroups Pointwise OnePoint
open Set Filter Metric UpperHalfPlane TauCeti TauCeti.UpperHalfPlane

namespace TopologicalSpace

section InnermostBigon

/-- **Innermost bigon extraction**: if a transversely lifted essential simple closed curve `c`
meets `closedGeodesicSet hg γ` finitely many times (and at least once), there exists an innermost
bigon `(δ, t₁, t₂, s₁, s₂)` whose open Jordan interior meets no deck translate of `hyperbolicAxis`
and no deck translate of `Set.range c`. -/
theorem exists_innermost_bigon {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t)
    (htrans : IsTransverseToGeodesicLifts hg γ.2 hne c)
    (hfin_int : (Set.range f ∩ closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne).Finite)
    (hne_int : (Set.range f ∩ closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne).Nonempty) :
    ∃ (δ : hyperbolicSurfaceGroup g hg) (t₁ t₂ s₁ s₂ : ℝ),
      t₁ < t₂ ∧
      c t₁ = geodesicLine ((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) s₁ ∧
      c t₂ = geodesicLine ((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) s₂ ∧
      (∀ t ∈ Set.Ioo t₁ t₂,
        c t ∉ (δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne) ∧
      (let J_ℍ : Set ℍ := c '' Set.Icc t₁ t₂ ∪
          geodesicLine ((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) ''
            Set.uIcc s₁ s₂
       (∀ δ' : hyperbolicSurfaceGroup g hg,
         Disjoint ((δ' : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne)
           (UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' J_ℍ))) ∧
       (∀ η : hyperbolicSurfaceGroup g hg,
         Disjoint ((η : PSL(2, ℝ)) • Set.range c)
           (UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' J_ℍ)))) := by
  classical
  set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
  set L := hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne
  set G := closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne
  have hc_inj : Function.Injective c :=
    injective_equivariant_lift_of_injective_circleMap hg hf_inj hne hproj hper
  have hax_disj := axis_disjoint_of_injective_circleMap hg hf_inj hne hproj hper
  let bigonJ (δ : hyperbolicSurfaceGroup g hg) (t₁ t₂ s₁ s₂ : ℝ) : Set ℍ :=
    c '' Set.Icc t₁ t₂ ∪ geodesicLine ((δ : PSL(2, ℝ)) * h) '' Set.uIcc s₁ s₂
  let crossings (δ : hyperbolicSurfaceGroup g hg) (t₁ t₂ s₁ s₂ : ℝ) : Set ℍ :=
    UpperHalfPlane.coe ⁻¹' filledHull (UpperHalfPlane.coe '' bigonJ δ t₁ t₂ s₁ s₂) ∩
      hyperbolicSurfaceProj g hg ⁻¹' (Set.range f ∩ G)
  have hcross_fin : ∀ δ t₁ t₂ s₁ s₂,
      IsJordanCurve (UpperHalfPlane.coe '' bigonJ δ t₁ t₂ s₁ s₂) →
      (crossings δ t₁ t₂ s₁ s₂).Finite := fun _ _ _ _ _ hJ ↦
    finite_compact_inter_preimage_finite hg (isCompact_preimage_filledHull hJ) hfin_int
  suffices hind : ∀ n : ℕ, ∀ (δ : hyperbolicSurfaceGroup g hg) (t₁ t₂ s₁ s₂ : ℝ),
      t₁ < t₂ →
      c t₁ = geodesicLine ((δ : PSL(2, ℝ)) * h) s₁ →
      c t₂ = geodesicLine ((δ : PSL(2, ℝ)) * h) s₂ →
      (∀ t ∈ Set.Ioo t₁ t₂, c t ∉ (δ : PSL(2, ℝ)) • L) →
      (crossings δ t₁ t₂ s₁ s₂).ncard ≤ n →
      ∃ (δ' : hyperbolicSurfaceGroup g hg) (a b u₁ u₂ : ℝ),
        a < b ∧
        c a = geodesicLine ((δ' : PSL(2, ℝ)) * h) u₁ ∧
        c b = geodesicLine ((δ' : PSL(2, ℝ)) * h) u₂ ∧
        (∀ t ∈ Set.Ioo a b, c t ∉ (δ' : PSL(2, ℝ)) • L) ∧
        (∀ δ'' : hyperbolicSurfaceGroup g hg,
          Disjoint ((δ'' : PSL(2, ℝ)) • L)
            (UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' bigonJ δ' a b u₁ u₂))) ∧
        (∀ η : hyperbolicSurfaceGroup g hg,
          Disjoint ((η : PSL(2, ℝ)) • Set.range c)
            (UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' bigonJ δ' a b u₁ u₂))) by
    obtain ⟨δ₀, t₁, t₂, ht, h1, h2, hopen⟩ :=
      exists_bigon_of_inter_nonempty hg hf_inj hne hproj hper htrans hne_int
    rw [smul_hyperbolicAxis_eq_range_geodesicLine] at h1 h2
    obtain ⟨s₁, hs₁⟩ := h1; obtain ⟨s₂, hs₂⟩ := h2
    exact hind (crossings δ₀ t₁ t₂ s₁ s₂).ncard δ₀ t₁ t₂ s₁ s₂ ht hs₁.symm hs₂.symm hopen le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro δ t₁ t₂ s₁ s₂ ht hs₁ hs₂ hopen hcard
    have hopen_rg : ∀ t ∈ Set.Ioo t₁ t₂, c t ∉ Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h)) := by
      intro t ht'; rw [← smul_hyperbolicAxis_eq_range_geodesicLine]; exact hopen t ht'
    obtain ⟨hJ, hhalf⟩ := isJordanCurve_bigon hc_inj ht hs₁ hs₂ hopen_rg
    have hK_comp : IsCompact
        (UpperHalfPlane.coe ⁻¹' filledHull (UpperHalfPlane.coe '' bigonJ δ t₁ t₂ s₁ s₂)) :=
      isCompact_preimage_filledHull hJ
    have hct₁_cross : c t₁ ∈ crossings δ t₁ t₂ s₁ s₂ := by
      refine ⟨subset_filledHull ⟨c t₁, Or.inl ⟨t₁, ⟨le_rfl, ht.le⟩, rfl⟩, rfl⟩,
        ⟨_, (hproj t₁).symm⟩, ?_⟩
      dsimp only [G]; rw [closedGeodesicSet_eq_image_hyperbolicAxis]
      refine ⟨(δ : PSL(2, ℝ))⁻¹ • c t₁, ?_,
        hyperbolicSurfaceProj_smul g hg δ⁻¹ (c t₁)⟩
      rw [← Set.mem_smul_set_iff_inv_smul_mem, smul_hyperbolicAxis_eq_range_geodesicLine]
      exact ⟨s₁, hs₁.symm⟩
    by_cases hgeo_hit : ∃ δ' : hyperbolicSurfaceGroup g hg,
        ¬ Disjoint ((δ' : PSL(2, ℝ)) • L)
          (UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' bigonJ δ t₁ t₂ s₁ s₂))
    · obtain ⟨δ', hnotdisj⟩ := hgeo_hit
      rw [Set.not_disjoint_iff] at hnotdisj
      obtain ⟨z₀, hz₀L', hz₀I⟩ := hnotdisj
      have hδ'_ne : (δ' : PSL(2, ℝ)) • L ≠ (δ : PSL(2, ℝ)) • L := by
        intro heq; rw [heq, smul_hyperbolicAxis_eq_range_geodesicLine] at hz₀L'
        rcases hhalf with ⟨hL, _⟩ | ⟨hR, _⟩
        · exact Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine _) (hL hz₀I) hz₀L'
        · exact Set.disjoint_left.mp (disjoint_rightHalfPlane_range_geodesicLine _) (hR hz₀I) hz₀L'
      have hdisj_axes : Disjoint ((δ' : PSL(2, ℝ)) • L) ((δ : PSL(2, ℝ)) • L) := by
        have hne1 : ((δ⁻¹ * δ' : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • L ≠ L := fun h2 ↦
          hδ'_ne (by
            have := congrArg ((δ : PSL(2, ℝ)) • ·) h2
            simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, smul_inv_smul] using this)
        have hd :=
          (hax_disj ((δ⁻¹ * δ' : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ))
            (δ⁻¹ * δ').2).resolve_left hne1
        rw [Set.disjoint_left]; rintro z ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, h2⟩
        have h2eq : (δ : PSL(2, ℝ)) • w₂ = (δ' : PSL(2, ℝ)) • w₁ := h2
        have h1 : (δ : PSL(2, ℝ))⁻¹ • ((δ' : PSL(2, ℝ)) • w₁) ∈
            ((δ⁻¹ * δ' : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) •
              hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne :=
          ⟨w₁, hw₁, by simp [Subgroup.coe_mul, mul_smul]⟩
        have h2' : (δ : PSL(2, ℝ))⁻¹ • ((δ' : PSL(2, ℝ)) • w₁) ∈
            hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne := by
          rw [← h2eq, inv_smul_smul]; exact hw₂
        exact Set.disjoint_left.mp hd h1 h2'
      have hgeo_escape : ∀ (K : Set ℍ), IsCompact K → ∀ u₀ : ℝ,
          ∃ U_lo U_hi : ℝ, U_lo < u₀ ∧ u₀ < U_hi ∧
            geodesicLine ((δ' : PSL(2, ℝ)) * h) U_lo ∉ K ∧
            geodesicLine ((δ' : PSL(2, ℝ)) * h) U_hi ∉ K := by
        intro K hKc u₀
        obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (geodesicLine ((δ' : PSL(2, ℝ)) * h) u₀)
        let M := max R 0 + 1
        refine ⟨u₀ - M, u₀ + M, by linarith [le_max_right R 0],
          by linarith [le_max_right R 0], ?_, ?_⟩
        · intro hmem; have hle := mem_closedBall.mp (hR hmem)
          rw [(isometry_geodesicLine _).dist_eq, Real.dist_eq, show u₀ - M - u₀ = -M by ring,
            abs_neg, abs_of_pos (by linarith [le_max_right R 0])] at hle
          linarith [le_max_left R 0]
        · intro hmem; have hle := mem_closedBall.mp (hR hmem)
          rw [(isometry_geodesicLine _).dist_eq, Real.dist_eq, show u₀ + M - u₀ = M by ring,
            abs_of_pos (by linarith [le_max_right R 0])] at hle
          linarith [le_max_left R 0]
      let φL' : C(ℝ, ℍ) :=
        ⟨geodesicLine ((δ' : PSL(2, ℝ)) * h), (isometry_geodesicLine _).continuous⟩
      let Chords : Set (ℝ × ℝ) := {p : ℝ × ℝ |
        t₁ < p.1 ∧ p.1 < p.2 ∧ p.2 < t₂ ∧
        ∃ u₁ u₂ : ℝ, φL' u₁ = c p.1 ∧ φL' u₂ = c p.2 ∧
          ∀ u ∈ Set.Ioo (min u₁ u₂) (max u₁ u₂),
            (φL' u : ℂ) ∈ jordanInside (UpperHalfPlane.coe '' bigonJ δ t₁ t₂ s₁ s₂)}
      have hChords_ne : Chords.Nonempty := by
        rw [smul_hyperbolicAxis_eq_range_geodesicLine] at hz₀L'
        obtain ⟨u₀, hu₀⟩ := hz₀L'
        obtain ⟨U_lo, U_hi, hU_lo_lt, hU_hi_gt, hU_lo, hU_hi⟩ := hgeo_escape _ hK_comp u₀
        have hu₀I : (φL' u₀ : ℂ) ∈ jordanInside (UpperHalfPlane.coe '' bigonJ δ t₁ t₂ s₁ s₂) := by
          change (geodesicLine ((δ' : PSL(2, ℝ)) * h) u₀ : ℂ) ∈ _; rw [hu₀]; exact hz₀I
        obtain ⟨u₁, u₂, _, hu₁₀, hu₀₂, _, hu_in, hu₁J, hu₂J⟩ :=
          exists_chord_in_jordanInside hJ (φ := φL') hu₀I hU_lo_lt hU_hi_gt hU_lo hU_hi
        have hnot_geo : ∀ u : ℝ, φL' u ∉ geodesicLine ((δ : PSL(2, ℝ)) * h) '' Set.uIcc s₁ s₂ := by
          rintro u ⟨s, _, hs⟩
          exact Set.disjoint_left.mp hdisj_axes
            (by rw [smul_hyperbolicAxis_eq_range_geodesicLine]; exact ⟨u, rfl⟩)
            (by rw [smul_hyperbolicAxis_eq_range_geodesicLine]; exact ⟨s, hs⟩)
        obtain ⟨a₀, ⟨ha₀1, ha₀2⟩, ha₀eq⟩ := hu₁J.resolve_right (hnot_geo u₁)
        obtain ⟨b₀, ⟨hb₀1, hb₀2⟩, hb₀eq⟩ := hu₂J.resolve_right (hnot_geo u₂)
        have ha₀_s : t₁ < a₀ ∧ a₀ < t₂ :=
          ⟨lt_of_le_of_ne ha₀1 fun h1 ↦
              hnot_geo u₁ ⟨s₁, Set.left_mem_uIcc, by rw [← hs₁, h1, ha₀eq]⟩,
           lt_of_le_of_ne ha₀2 fun h2 ↦
              hnot_geo u₁ ⟨s₂, Set.right_mem_uIcc, by rw [← hs₂, ← h2, ha₀eq]⟩⟩
        have hb₀_s : t₁ < b₀ ∧ b₀ < t₂ :=
          ⟨lt_of_le_of_ne hb₀1 fun h1 ↦
              hnot_geo u₂ ⟨s₁, Set.left_mem_uIcc, by rw [← hs₁, h1, hb₀eq]⟩,
           lt_of_le_of_ne hb₀2 fun h2 ↦
              hnot_geo u₂ ⟨s₂, Set.right_mem_uIcc, by rw [← hs₂, ← h2, hb₀eq]⟩⟩
        have hab_ne : a₀ ≠ b₀ := fun heq ↦ by
          have hequ : u₁ = u₂ :=
            (isometry_geodesicLine _).injective (show φL' u₁ = φL' u₂ by rw [← ha₀eq, ← hb₀eq, heq])
          linarith
        rcases lt_or_gt_of_ne hab_ne with hlt | hgt
        · exact ⟨(a₀, b₀), ha₀_s.1, hlt, hb₀_s.2, u₁, u₂, ha₀eq.symm, hb₀eq.symm,
            by rw [min_eq_left (by linarith), max_eq_right (by linarith)]; exact hu_in⟩
        · exact ⟨(b₀, a₀), hb₀_s.1, hgt, ha₀_s.2, u₂, u₁, hb₀eq.symm, ha₀eq.symm,
            by rw [min_eq_right (by linarith), max_eq_left (by linarith)]; exact hu_in⟩
      have hT_fin : (Set.Icc t₁ t₂ ∩ c ⁻¹' crossings δ t₁ t₂ s₁ s₂).Finite :=
        ((hcross_fin δ t₁ t₂ s₁ s₂ hJ).preimage hc_inj.injOn).subset Set.inter_subset_right
      have hChords_fin : Chords.Finite := by
        refine (hT_fin.prod hT_fin).subset fun p ⟨hp1, hp12, hp2, u₁, u₂, hu₁, hu₂, _⟩ ↦ ?_
        have hmem_cr : ∀ {t u : ℝ}, t ∈ Set.Icc t₁ t₂ → φL' u = c t →
            t ∈ Set.Icc t₁ t₂ ∩ c ⁻¹' crossings δ t₁ t₂ s₁ s₂ := fun {t u} htI hu ↦ by
          refine ⟨htI, subset_filledHull ⟨c t, Or.inl ⟨t, htI, rfl⟩, rfl⟩, ⟨_, (hproj t).symm⟩, ?_⟩
          dsimp only [G]; rw [closedGeodesicSet_eq_image_hyperbolicAxis]
          refine ⟨(δ' : PSL(2, ℝ))⁻¹ • c t, ?_, hyperbolicSurfaceProj_smul g hg δ'⁻¹ (c t)⟩
          rw [← Set.mem_smul_set_iff_inv_smul_mem, smul_hyperbolicAxis_eq_range_geodesicLine]
          exact ⟨u, hu⟩
        exact ⟨hmem_cr ⟨hp1.le, by linarith⟩ hu₁, hmem_cr ⟨by linarith, hp2.le⟩ hu₂⟩
      obtain ⟨⟨a, b⟩, hab_mem_fin, hmin_ab_fin⟩ :=
        hChords_fin.toFinset.exists_min_image (fun p : ℝ × ℝ ↦ p.2 - p.1)
          (by obtain ⟨p, hp⟩ := hChords_ne; exact ⟨p, hChords_fin.mem_toFinset.mpr hp⟩)
      obtain ⟨ha_gt, hab, hb_lt, u₁, u₂, hu₁, hu₂, hu_in⟩ := hChords_fin.mem_toFinset.mp hab_mem_fin
      have hmin_ab : ∀ p ∈ Chords, b - a ≤ p.2 - p.1 := fun p hp ↦
        hmin_ab_fin p (hChords_fin.mem_toFinset.mpr hp)
      have hu_ne : u₁ ≠ u₂ := fun h0 ↦ hab.ne (hc_inj (by rw [← hu₁, ← hu₂, h0]))
      have hu_oo_of : ∀ u ∈ Set.uIcc u₁ u₂, u ≠ u₁ → u ≠ u₂ →
          u ∈ Set.Ioo (min u₁ u₂) (max u₁ u₂) := by
        intro u hu h1 h2; rw [Set.mem_uIcc] at hu
        rcases lt_or_gt_of_ne hu_ne with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          rcases hu with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · exact ⟨lt_of_le_of_ne a1 (Ne.symm h1), lt_of_le_of_ne a2 h2⟩
          · linarith
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]
          rcases hu with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · linarith
          · exact ⟨lt_of_le_of_ne a1 (Ne.symm h2), lt_of_le_of_ne a2 h1⟩
      have hJ_ab : IsJordanCurve (UpperHalfPlane.coe '' bigonJ δ' a b u₁ u₂) := by
        refine isJordanCurve_union_Icc_uIcc hc_inj (isometry_geodesicLine _).injective hab
          hu₁.symm hu₂.symm ?_
        ext w
        simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨t, ⟨ht1, ht2⟩, rfl⟩, ⟨u, hu, heq⟩⟩
          by_cases h1 : u = u₁
          · left; rw [← heq, h1, hu₁]
          · by_cases h2 : u = u₂
            · right; rw [← heq, h2, hu₂]
            · exfalso
              exact (mem_jordanInside_iff.mp (hu_in u (hu_oo_of u hu h1 h2))).2
                ⟨c t, Or.inl ⟨t, ⟨by linarith, by linarith⟩, rfl⟩,
                  congrArg UpperHalfPlane.coe heq.symm⟩
        · rintro (rfl | rfl)
          · exact ⟨⟨a, ⟨le_rfl, hab.le⟩, rfl⟩, ⟨u₁, Set.left_mem_uIcc, hu₁⟩⟩
          · exact ⟨⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, ⟨u₂, Set.right_mem_uIcc, hu₂⟩⟩
      have hJ_ab_sub : UpperHalfPlane.coe '' bigonJ δ' a b u₁ u₂ ⊆
          filledHull (UpperHalfPlane.coe '' bigonJ δ t₁ t₂ s₁ s₂) := by
        rintro _ ⟨_, (⟨t, ⟨h1, h2⟩, rfl⟩ | ⟨u, hu, rfl⟩), rfl⟩
        · exact subset_filledHull ⟨c t, Or.inl ⟨t, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
        · by_cases h1 : u = u₁
          · rw [h1]; exact subset_filledHull
              ⟨c a, Or.inl ⟨a, ⟨ha_gt.le, by linarith⟩, rfl⟩, congrArg UpperHalfPlane.coe hu₁.symm⟩
          · by_cases h2 : u = u₂
            · rw [h2]; exact subset_filledHull
                ⟨c b, Or.inl ⟨b, ⟨by linarith, hb_lt.le⟩, rfl⟩,
                  congrArg UpperHalfPlane.coe hu₂.symm⟩
            · exact jordanInside_subset_filledHull _ (hu_in u (hu_oo_of u hu h1 h2))
      obtain ⟨hfill_ab, hin_ab, hnot_fill_ab⟩ :=
        jordanSubdisk_of_subset_filledHull hJ hJ_ab hJ_ab_sub
      have hL'_disj_ab : Disjoint ((δ' : PSL(2, ℝ)) • L)
          (UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' bigonJ δ' a b u₁ u₂)) := by
        rw [Set.disjoint_left]; intro z hzL' hzIab
        rw [smul_hyperbolicAxis_eq_range_geodesicLine] at hzL'
        obtain ⟨v₀, hv₀⟩ := hzL'
        obtain ⟨V_lo, V_hi, hV_lo_lt, hV_hi_gt, hV_lo, hV_hi⟩ :=
          hgeo_escape _ (isCompact_preimage_filledHull hJ_ab) v₀
        have hv₀I : (φL' v₀ : ℂ) ∈ jordanInside (UpperHalfPlane.coe '' bigonJ δ' a b u₁ u₂) := by
          change (geodesicLine ((δ' : PSL(2, ℝ)) * h) v₀ : ℂ) ∈ _; rw [hv₀]; exact hzIab
        obtain ⟨v₁, v₂, _, hv₁₀, hv₀₂, _, hv_in, hv₁J, hv₂J⟩ :=
          exists_chord_in_jordanInside hJ_ab (φ := φL') hv₀I hV_lo_lt hV_hi_gt hV_lo hV_hi
        have hv₀_not_uIcc : v₀ ∉ Set.uIcc u₁ u₂ := fun hmem ↦
          (mem_jordanInside_iff.mp hv₀I).2 ⟨φL' v₀, Or.inr ⟨v₀, hmem, rfl⟩, rfl⟩
        have hmax_mem : max u₁ u₂ ∈ Set.uIcc u₁ u₂ :=
          Set.mem_uIcc.mpr (by rcases le_total u₁ u₂ with h | h <;> simp [h])
        have hmin_mem : min u₁ u₂ ∈ Set.uIcc u₁ u₂ :=
          Set.mem_uIcc.mpr (by rcases le_total u₁ u₂ with h | h <;> simp [h])
        have hv_end : ∀ v : ℝ, v = v₁ ∨ v = v₂ → φL' v ∈ c '' Set.Icc a b := by
          intro v hv
          have hvJ : φL' v ∈ bigonJ δ' a b u₁ u₂ := by rcases hv with rfl | rfl <;> assumption
          rcases hvJ with hc_m | ⟨u, hu, hueq⟩
          · exact hc_m
          · have hvu : u = v := (isometry_geodesicLine _).injective hueq; subst hvu
            by_cases h1 : u = u₁
            · rw [h1, hu₁]; exact ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
            · by_cases h2 : u = u₂
              · rw [h2, hu₂]; exact ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩
              · exfalso
                have hu_oo := hu_oo_of u hu h1 h2
                rw [Set.mem_uIcc] at hv₀_not_uIcc; push Not at hv₀_not_uIcc
                rcases hv with rfl | rfl
                · have hmax_lt : max u₁ u₂ < v₀ := by
                    rcases lt_or_gt_of_ne hu_ne with hlt | hgt
                    · rw [max_eq_right hlt.le]
                      exact hv₀_not_uIcc.1 (by linarith [hu_oo.1, min_eq_left hlt.le, hv₁₀])
                    · rw [max_eq_left hgt.le]
                      exact hv₀_not_uIcc.2 (by linarith [hu_oo.1, min_eq_right hgt.le, hv₁₀])
                  exact (mem_jordanInside_iff.mp (hv_in (max u₁ u₂) ⟨hu_oo.2, by linarith⟩)).2
                    ⟨φL' (max u₁ u₂), Or.inr ⟨max u₁ u₂, hmax_mem, rfl⟩, rfl⟩
                · have hmin_gt : v₀ < min u₁ u₂ := by
                    rcases lt_or_gt_of_ne hu_ne with hlt | hgt
                    · rw [min_eq_left hlt.le]; by_contra hge; push Not at hge
                      have hgt2 : u₂ < v₀ := hv₀_not_uIcc.1 hge
                      linarith [hu_oo.2, max_eq_right hlt.le, hv₀₂]
                    · rw [min_eq_right hgt.le]; by_contra hge; push Not at hge
                      have hgt1 : u₁ < v₀ := hv₀_not_uIcc.2 hge
                      linarith [hu_oo.2, max_eq_left hgt.le, hv₀₂]
                  exact (mem_jordanInside_iff.mp (hv_in (min u₁ u₂) ⟨by linarith, hu_oo.1⟩)).2
                    ⟨φL' (min u₁ u₂), Or.inr ⟨min u₁ u₂, hmin_mem, rfl⟩, rfl⟩
        obtain ⟨a', ha'I, ha'eq⟩ := hv_end v₁ (Or.inl rfl)
        obtain ⟨b', hb'I, hb'eq⟩ := hv_end v₂ (Or.inr rfl)
        have ha'b'_ne : a' ≠ b' := fun heq ↦ by
          have heqv : v₁ = v₂ :=
            (isometry_geodesicLine _).injective (show φL' v₁ = φL' v₂ by rw [← ha'eq, ← hb'eq, heq])
          linarith
        have hnot_both : ¬ ({a', b'} : Set ℝ) = {a, b} := by
          intro hpair
          have h12 : (v₁ = u₁ ∧ v₂ = u₂) ∨ (v₁ = u₂ ∧ v₂ = u₁) := by
            have ha'm : a' = a ∨ a' = b := by
              have : a' ∈ ({a, b} : Set ℝ) := hpair ▸ Set.mem_insert a' {b'}
              simpa using this
            have hb'm : b' = a ∨ b' = b := by
              have : b' ∈ ({a, b} : Set ℝ) :=
                hpair ▸ Set.mem_insert_of_mem a' (Set.mem_singleton b')
              simpa using this
            rcases ha'm with ha'e | ha'e <;> rcases hb'm with hb'e | hb'e
            · exact absurd (ha'e.trans hb'e.symm) ha'b'_ne
            · exact Or.inl
                ⟨(isometry_geodesicLine _).injective (ha'eq.symm.trans (by rw [ha'e, ← hu₁]; rfl)),
                 (isometry_geodesicLine _).injective (hb'eq.symm.trans (by rw [hb'e, ← hu₂]; rfl))⟩
            · exact Or.inr
                ⟨(isometry_geodesicLine _).injective (ha'eq.symm.trans (by rw [ha'e, ← hu₂]; rfl)),
                 (isometry_geodesicLine _).injective (hb'eq.symm.trans (by rw [hb'e, ← hu₁]; rfl))⟩
            · exact absurd (ha'e.trans hb'e.symm) ha'b'_ne
          rcases h12 with ⟨h1e, h2e⟩ | ⟨h1e, h2e⟩
          · exact hv₀_not_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨h1e ▸ hv₁₀.le, h2e ▸ hv₀₂.le⟩))
          · exact hv₀_not_uIcc (Set.mem_uIcc.mpr (Or.inr ⟨h1e ▸ hv₁₀.le, h2e ▸ hv₀₂.le⟩))
        rcases lt_or_gt_of_ne ha'b'_ne with hlt | hgt
        · have hmem : (a', b') ∈ Chords :=
            ⟨by linarith [ha'I.1], hlt, by linarith [hb'I.2], v₁, v₂, ha'eq.symm, hb'eq.symm,
              by rw [min_eq_left (by linarith), max_eq_right (by linarith)]
                 exact fun u hu ↦ hin_ab (hv_in u hu)⟩
          have hle := hmin_ab (a', b') hmem
          have ha_eq : a' = a := by linarith [ha'I.1, hb'I.2]
          have hb_eq : b' = b := by linarith [ha'I.1, hb'I.2]
          exact hnot_both (by rw [ha_eq, hb_eq])
        · have hmem : (b', a') ∈ Chords :=
            ⟨by linarith [hb'I.1], hgt, by linarith [ha'I.2], v₂, v₁, hb'eq.symm, ha'eq.symm,
              by rw [min_eq_right (by linarith), max_eq_left (by linarith)]
                 exact fun u hu ↦ hin_ab (hv_in u hu)⟩
          have hle := hmin_ab (b', a') hmem
          have hb_eq : b' = a := by linarith [hb'I.1, ha'I.2]
          have ha_eq : a' = b := by linarith [hb'I.1, ha'I.2]
          exact hnot_both (by rw [ha_eq, hb_eq, Set.pair_comm])
      have hab_open : ∀ t ∈ Set.Ioo a b, c t ∉ (δ' : PSL(2, ℝ)) • L := by
        intro t ht hmem
        let I_ab : Set ℍ :=
          UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' bigonJ δ' a b u₁ u₂)
        have hIab_conn : IsConnected I_ab := isConnected_preimage_jordanInside hJ_ab
        have hIab_cov : I_ab ⊆
            leftHalfPlane ((δ' : PSL(2, ℝ)) * h) ∪ rightHalfPlane ((δ' : PSL(2, ℝ)) * h) := by
          intro w hw
          have hnotL' : w ∉ (δ' : PSL(2, ℝ)) • L := fun h1 ↦ Set.disjoint_left.mp hL'_disj_ab h1 hw
          rw [smul_hyperbolicAxis_eq_range_geodesicLine, mem_range_geodesicLine_iff] at hnotL'
          rcases lt_or_gt_of_ne hnotL' with hlt | hgt
          · exact Or.inl ((mem_leftHalfPlane_iff _ _).mpr hlt)
          · exact Or.inr ((mem_rightHalfPlane_iff _ _).mpr hgt)
        have hIab_side : I_ab ⊆ leftHalfPlane ((δ' : PSL(2, ℝ)) * h) ∨
            I_ab ⊆ rightHalfPlane ((δ' : PSL(2, ℝ)) * h) := by
          by_contra hboth; push Not at hboth
          obtain ⟨z₁, hz₁, hz₁nL⟩ := Set.not_subset.mp hboth.1
          obtain ⟨z₂, hz₂, hz₂nR⟩ := Set.not_subset.mp hboth.2
          obtain ⟨w, _, hwL, hwR⟩ := hIab_conn.isPreconnected _ _
            (isOpen_leftHalfPlane _) (isOpen_rightHalfPlane _) hIab_cov
            ⟨z₂, hz₂, (hIab_cov hz₂).resolve_right hz₂nR⟩
            ⟨z₁, hz₁, (hIab_cov hz₁).resolve_left hz₁nL⟩
          exact absurd ((mem_leftHalfPlane_iff _ w).mp hwL)
            (not_lt.mpr ((mem_rightHalfPlane_iff _ w).mp hwR).le)
        obtain ⟨ε', hε', hcr'⟩ :=
          exists_halfPlane_crossing_of_isTransverseToGeodesicLifts hg htrans hmem
        set ε'' : ℝ := min (ε' / 2) (min ((t - a) / 2) ((b - t) / 2))
        have hε'' : 0 < ε'' :=
          lt_min (by linarith) (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
        have hε''_1 : ε'' ≤ (t - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hε''_2 : ε'' ≤ (b - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
        have hcl_arc : ∀ r ∈ Set.Icc a b, c r ∈ closure I_ab := fun r hr ↦ by
          have hmem_fr : (c r : ℂ) ∈
              frontier (jordanInside (UpperHalfPlane.coe '' bigonJ δ' a b u₁ u₂)) := by
            rw [hJ_ab.frontier_jordanInside]; exact ⟨c r, Or.inl ⟨r, hr, rfl⟩, rfl⟩
          rw [_root_.mem_closure_iff]; intro V hV hrV
          obtain ⟨z, ⟨w, hwV, rfl⟩, hzI⟩ := _root_.mem_closure_iff.mp hmem_fr.1 _
            (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap V hV) ⟨c r, hrV, rfl⟩
          exact ⟨w, hwV, hzI⟩
        have htL : t - ε'' ∈ Set.Ioo (t - ε') t ∧ t - ε'' ∈ Set.Icc a b :=
          ⟨⟨by linarith [min_le_left (ε' / 2) (min ((t - a) / 2) ((b - t) / 2))], by linarith⟩,
           ⟨by linarith, by linarith [ht.2]⟩⟩
        have htR : t + ε'' ∈ Set.Ioo t (t + ε') ∧ t + ε'' ∈ Set.Icc a b :=
          ⟨⟨by linarith, by linarith [min_le_left (ε' / 2) (min ((t - a) / 2) ((b - t) / 2))]⟩,
           ⟨by linarith [ht.1], by linarith⟩⟩
        rcases hIab_side with hI_L | hI_R <;> rcases hcr' with ⟨hL, hR⟩ | ⟨hR, hL⟩
        · exact (mem_closure_leftHalfPlane_iff _ _).mp (closure_mono hI_L (hcl_arc _ htR.2))
            |>.not_gt ((mem_rightHalfPlane_iff _ _).mp (hR _ htR.1))
        · exact (mem_closure_leftHalfPlane_iff _ _).mp (closure_mono hI_L (hcl_arc _ htL.2))
            |>.not_gt ((mem_rightHalfPlane_iff _ _).mp (hR _ htL.1))
        · exact (mem_closure_rightHalfPlane_iff _ _).mp (closure_mono hI_R (hcl_arc _ htL.2))
            |>.not_gt ((mem_leftHalfPlane_iff _ _).mp (hL _ htL.1))
        · exact (mem_closure_rightHalfPlane_iff _ _).mp (closure_mono hI_R (hcl_arc _ htR.2))
            |>.not_gt ((mem_leftHalfPlane_iff _ _).mp (hL _ htR.1))
      have hct₁_not : c t₁ ∉ crossings δ' a b u₁ u₂ := fun hmem ↦ by
        have hnotJ : (c t₁ : ℂ) ∉ UpperHalfPlane.coe '' bigonJ δ' a b u₁ u₂ := by
          rintro ⟨_, (⟨t, ⟨ht1, _⟩, rfl⟩ | ⟨u, _, rfl⟩), heq2⟩
          · linarith [hc_inj (UpperHalfPlane.coe_injective heq2.symm)]
          · exact Set.disjoint_left.mp hdisj_axes
              (by rw [smul_hyperbolicAxis_eq_range_geodesicLine]
                  exact ⟨u, UpperHalfPlane.coe_injective heq2⟩)
              (by rw [smul_hyperbolicAxis_eq_range_geodesicLine]; exact ⟨s₁, hs₁.symm⟩)
        exact hnot_fill_ab (c t₁ : ℂ) ⟨c t₁, Or.inl ⟨t₁, ⟨le_rfl, ht.le⟩, rfl⟩, rfl⟩ hnotJ hmem.1
      have hssub : crossings δ' a b u₁ u₂ ⊂ crossings δ t₁ t₂ s₁ s₂ :=
        Set.ssubset_iff_subset_ne.mpr
          ⟨fun z hz ↦ ⟨hfill_ab hz.1, hz.2⟩, fun heq ↦ hct₁_not (heq ▸ hct₁_cross)⟩
      exact ih (crossings δ' a b u₁ u₂).ncard
        (lt_of_lt_of_le (Set.ncard_lt_ncard hssub (hcross_fin δ t₁ t₂ s₁ s₂ hJ)) hcard)
        δ' a b u₁ u₂ hab hu₁.symm hu₂.symm hab_open le_rfl
    · push Not at hgeo_hit
      by_cases hcur_hit : ∃ η : hyperbolicSurfaceGroup g hg,
          ¬ Disjoint ((η : PSL(2, ℝ)) • Set.range c)
            (UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' bigonJ δ t₁ t₂ s₁ s₂))
      · obtain ⟨η, hnotdisj⟩ := hcur_hit
        rw [Set.not_disjoint_iff] at hnotdisj
        obtain ⟨z₀, ⟨_, ⟨r₀, rfl⟩, rfl⟩, hz₀I⟩ := hnotdisj
        obtain ⟨R_lo, R_hi, hR_lo_lt, hR_hi_gt, hR_lo, hR_hi⟩ :=
          exists_escape_compact_equivariant hg hne hper η hK_comp r₀
        let φη : C(ℝ, ℍ) :=
          ⟨fun r ↦ (η : PSL(2, ℝ)) • c r, (continuous_const_smul _).comp c.continuous⟩
        obtain ⟨r₁, r₂, _, hr₁₀, hr₀₂, _, hr_in, hr₁J, hr₂J⟩ :=
          exists_chord_in_jordanInside hJ (φ := φη) hz₀I hR_lo_lt hR_hi_gt hR_lo hR_hi
        have hnot_arc : ∀ r : ℝ, r = r₁ ∨ r = r₂ → φη r ∉ c '' Set.Icc t₁ t₂ := by
          intro r hr ⟨t, ⟨ht1, ht2⟩, hteq⟩
          obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
            (mem_zpowers_of_smul_range_inter_nonempty hg hf_inj hproj hper
              ⟨φη r, ⟨c r, ⟨r, rfl⟩, rfl⟩, ⟨t, hteq⟩⟩)
          have hφη_eq : ∀ s : ℝ, φη s = c (s + (m : ℝ)) := fun s ↦ by
            dsimp only [φη]
            rw [← hm, eq_zpow_smul_of_add_one hper m s]
            rfl
          have hrm_eq : r + (m : ℝ) = t := hc_inj ((hφη_eq r).symm.trans hteq.symm)
          have hIoo_not : ∀ s ∈ Set.Ioo r₁ r₂, s + (m : ℝ) ∉ Set.Icc t₁ t₂ := fun s hs hmem ↦
            (mem_jordanInside_iff.mp (hr_in s hs)).2
              ⟨c (s + (m : ℝ)), Or.inl ⟨_, hmem, rfl⟩, congrArg UpperHalfPlane.coe (hφη_eq s).symm⟩
          have hdisj_LR : ∀ k : PSL(2, ℝ), Disjoint (leftHalfPlane k) (rightHalfPlane k) := fun k ↦
            Set.disjoint_left.mpr fun z hL hR ↦
              absurd ((mem_leftHalfPlane_iff k z).mp hL)
                (not_lt.mpr ((mem_rightHalfPlane_iff k z).mp hR).le)
          rcases hr with hr1 | hr2
          · subst hr1
            have ht_eq : t = t₂ := by
              by_contra hne2
              have hlt2 : r + (m : ℝ) < t₂ :=
                lt_of_le_of_ne (hrm_eq.symm ▸ ht2) (fun h ↦ hne2 (hrm_eq.symm.trans h))
              set s' := min ((r + r₂) / 2) (t₂ - (m : ℝ))
              have hs'_in : s' ∈ Set.Ioo r r₂ :=
                ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩
              exact hIoo_not s' hs'_in
                ⟨by linarith [hs'_in.1, ht1],
                 by linarith [min_le_right ((r + r₂) / 2) (t₂ - (m : ℝ))]⟩
            obtain ⟨ε', hε', hcr'⟩ :=
              exists_halfPlane_crossing_of_isTransverseToGeodesicLifts hg htrans
                (by rw [smul_hyperbolicAxis_eq_range_geodesicLine]; exact ⟨s₂, hs₂.symm⟩)
            set δs := min (ε' / 2) (min ((t₂ - t₁) / 2) ((r₂ - r) / 2))
            have hδs : 0 < δs := lt_min (by linarith) (lt_min (by linarith) (by linarith))
            have hδs_1 : δs ≤ (t₂ - t₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
            have hδs_2 : δs ≤ (r₂ - r) / 2 := (min_le_right _ _).trans (min_le_right _ _)
            have hleft_mem : t₂ - δs ∈ Set.Ioo t₁ t₂ := ⟨by linarith, by linarith⟩
            have hright_mem : r + δs ∈ Set.Ioo r r₂ := ⟨by linarith, by linarith⟩
            have hr_shift : r + δs + (m : ℝ) = t₂ + δs := by linarith
            have hleft_Ioo : t₂ - δs ∈ Set.Ioo (t₂ - ε') t₂ :=
              ⟨by linarith [min_le_left (ε' / 2) (min ((t₂ - t₁) / 2) ((r₂ - r) / 2))], by linarith⟩
            have hright_Ioo : t₂ + δs ∈ Set.Ioo t₂ (t₂ + ε') :=
              ⟨by linarith, by linarith [min_le_left (ε' / 2) (min ((t₂ - t₁) / 2) ((r₂ - r) / 2))]⟩
            rcases hhalf with ⟨hIL, hAL⟩ | ⟨hIR, hAR⟩ <;> rcases hcr' with ⟨hL, hR⟩ | ⟨hR, hL⟩
            · exact Set.disjoint_left.mp (hdisj_LR _)
                (by rw [← hr_shift, ← hφη_eq]; exact hIL (hr_in _ hright_mem)) (hR _ hright_Ioo)
            · exact Set.disjoint_left.mp (hdisj_LR _)
                (hAL ⟨_, hleft_mem, rfl⟩) (hR _ hleft_Ioo)
            · exact Set.disjoint_left.mp (hdisj_LR _)
                (hL _ hleft_Ioo) (hAR ⟨_, hleft_mem, rfl⟩)
            · exact Set.disjoint_left.mp (hdisj_LR _)
                (hL _ hright_Ioo) (by rw [← hr_shift, ← hφη_eq]; exact hIR (hr_in _ hright_mem))
          · subst hr2
            have ht_eq : t = t₁ := by
              by_contra hne1
              have hgt1 : t₁ < r + (m : ℝ) :=
                lt_of_le_of_ne (hrm_eq.symm ▸ ht1) (fun h ↦ hne1 (hrm_eq.symm.trans h.symm))
              set s' := max ((r₁ + r) / 2) (t₁ - (m : ℝ))
              have hs'_in : s' ∈ Set.Ioo r₁ r :=
                ⟨(le_max_left _ _).trans_lt' (by linarith), max_lt (by linarith) (by linarith)⟩
              exact hIoo_not s' hs'_in
                ⟨by linarith [le_max_right ((r₁ + r) / 2) (t₁ - (m : ℝ))],
                 by linarith [hs'_in.2, ht2]⟩
            obtain ⟨ε', hε', hcr'⟩ :=
              exists_halfPlane_crossing_of_isTransverseToGeodesicLifts hg htrans
                (by rw [smul_hyperbolicAxis_eq_range_geodesicLine]; exact ⟨s₁, hs₁.symm⟩)
            set δs := min (ε' / 2) (min ((t₂ - t₁) / 2) ((r - r₁) / 2))
            have hδs : 0 < δs := lt_min (by linarith) (lt_min (by linarith) (by linarith))
            have hδs_1 : δs ≤ (t₂ - t₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
            have hδs_2 : δs ≤ (r - r₁) / 2 := (min_le_right _ _).trans (min_le_right _ _)
            have hright_mem : t₁ + δs ∈ Set.Ioo t₁ t₂ := ⟨by linarith, by linarith⟩
            have hleft_mem : r - δs ∈ Set.Ioo r₁ r := ⟨by linarith, by linarith⟩
            have hl_shift : r - δs + (m : ℝ) = t₁ - δs := by linarith
            have hleft_Ioo : t₁ - δs ∈ Set.Ioo (t₁ - ε') t₁ :=
              ⟨by linarith [min_le_left (ε' / 2) (min ((t₂ - t₁) / 2) ((r - r₁) / 2))], by linarith⟩
            have hright_Ioo : t₁ + δs ∈ Set.Ioo t₁ (t₁ + ε') :=
              ⟨by linarith, by linarith [min_le_left (ε' / 2) (min ((t₂ - t₁) / 2) ((r - r₁) / 2))]⟩
            rcases hhalf with ⟨hIL, hAL⟩ | ⟨hIR, hAR⟩ <;> rcases hcr' with ⟨hL, hR⟩ | ⟨hR, hL⟩
            · exact Set.disjoint_left.mp (hdisj_LR _)
                (hAL ⟨_, hright_mem, rfl⟩) (hR _ hright_Ioo)
            · exact Set.disjoint_left.mp (hdisj_LR _)
                (by rw [← hl_shift, ← hφη_eq]; exact hIL (hr_in _ hleft_mem)) (hR _ hleft_Ioo)
            · exact Set.disjoint_left.mp (hdisj_LR _)
                (hL _ hleft_Ioo) (by rw [← hl_shift, ← hφη_eq]; exact hIR (hr_in _ hleft_mem))
            · exact Set.disjoint_left.mp (hdisj_LR _)
                (hL _ hright_Ioo) (hAR ⟨_, hright_mem, rfl⟩)
        obtain ⟨u₁, hu₁_uIcc, hu₁_eq⟩ := hr₁J.resolve_left (hnot_arc r₁ (Or.inl rfl))
        obtain ⟨u₂, hu₂_uIcc, hu₂_eq⟩ := hr₂J.resolve_left (hnot_arc r₂ (Or.inr rfl))
        let δ' : hyperbolicSurfaceGroup g hg := η⁻¹ * δ
        have hcr₁ : c r₁ = geodesicLine ((δ' : PSL(2, ℝ)) * h) u₁ := by
          have h1 : (η : PSL(2, ℝ))⁻¹ • ((η : PSL(2, ℝ)) • c r₁) =
              (η : PSL(2, ℝ))⁻¹ • geodesicLine ((δ : PSL(2, ℝ)) * h) u₁ :=
            congrArg ((η : PSL(2, ℝ))⁻¹ • ·) hu₁_eq.symm
          rw [inv_smul_smul, smul_geodesicLine] at h1
          simpa only [δ', Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] using h1
        have hcr₂ : c r₂ = geodesicLine ((δ' : PSL(2, ℝ)) * h) u₂ := by
          have h1 : (η : PSL(2, ℝ))⁻¹ • ((η : PSL(2, ℝ)) • c r₂) =
              (η : PSL(2, ℝ))⁻¹ • geodesicLine ((δ : PSL(2, ℝ)) * h) u₂ :=
            congrArg ((η : PSL(2, ℝ))⁻¹ • ·) hu₂_eq.symm
          rw [inv_smul_smul, smul_geodesicLine] at h1
          simpa only [δ', Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] using h1
        have hr_open : ∀ r ∈ Set.Ioo r₁ r₂, c r ∉ (δ' : PSL(2, ℝ)) • L := fun r hr ⟨w, hw, hweq⟩ ↦
          Set.disjoint_left.mp (hgeo_hit δ)
            ⟨w, hw, by
              change (δ : PSL(2, ℝ)) • w = (η : PSL(2, ℝ)) • c r
              rw [← hweq, ← mul_smul]; congr 1
              simp [δ', Subgroup.coe_mul]⟩
            (hr_in r hr)
        have hr_open_rg : ∀ r ∈ Set.Ioo r₁ r₂,
            c r ∉ Set.range (geodesicLine ((δ' : PSL(2, ℝ)) * h)) := by
          intro r hr; rw [← smul_hyperbolicAxis_eq_range_geodesicLine]; exact hr_open r hr
        obtain ⟨hJ', _⟩ := isJordanCurve_bigon hc_inj (hr₁₀.trans hr₀₂) hcr₁ hcr₂ hr_open_rg
        obtain ⟨hJη, _, hFη⟩ := smul_jordan_upperHalfPlane (η : PSL(2, ℝ)) hJ'
        have hsm_geo : ∀ u : ℝ, (η : PSL(2, ℝ)) • geodesicLine ((δ' : PSL(2, ℝ)) * h) u =
            geodesicLine ((δ : PSL(2, ℝ)) * h) u := fun u ↦ by
          rw [smul_geodesicLine]; congr 1
          simp [δ', Subgroup.coe_mul, mul_assoc]
        have hJη_sub : UpperHalfPlane.coe '' ((η : PSL(2, ℝ)) • bigonJ δ' r₁ r₂ u₁ u₂) ⊆
            filledHull (UpperHalfPlane.coe '' bigonJ δ t₁ t₂ s₁ s₂) := by
          rintro _ ⟨_, ⟨w, (⟨r, ⟨hr1, hr2⟩, rfl⟩ | ⟨u, hu, rfl⟩), rfl⟩, rfl⟩
          · rcases eq_or_lt_of_le hr1 with h1eq | h1
            · rw [← h1eq]; exact subset_filledHull ⟨φη r₁, hr₁J, rfl⟩
            · rcases eq_or_lt_of_le hr2 with h2eq | h2
              · rw [h2eq]; exact subset_filledHull ⟨φη r₂, hr₂J, rfl⟩
              · exact jordanInside_subset_filledHull _ (hr_in r ⟨h1, h2⟩)
          · change (((η : PSL(2, ℝ)) • geodesicLine ((δ' : PSL(2, ℝ)) * h) u : ℍ) : ℂ) ∈ _
            rw [hsm_geo u]
            exact subset_filledHull ⟨geodesicLine ((δ : PSL(2, ℝ)) * h) u,
              Or.inr ⟨u, Set.uIcc_subset_uIcc hu₁_uIcc hu₂_uIcc hu, rfl⟩, rfl⟩
        obtain ⟨hfillη, _, hnotη⟩ := jordanSubdisk_of_subset_filledHull hJ hJη hJη_sub
        have hct₁_not_Jη :
            (c t₁ : ℂ) ∉ UpperHalfPlane.coe '' ((η : PSL(2, ℝ)) • bigonJ δ' r₁ r₂ u₁ u₂) := by
          rintro ⟨_, ⟨w, (⟨r, ⟨hr1, hr2⟩, rfl⟩ | ⟨u, hu, rfl⟩), rfl⟩, heq⟩
          · rcases eq_or_lt_of_le hr1 with h1eq | h1
            · exact hnot_arc r₁ (Or.inl rfl) ⟨t₁, ⟨le_rfl, ht.le⟩,
                (UpperHalfPlane.coe_injective (h1eq ▸ heq)).symm⟩
            · rcases eq_or_lt_of_le hr2 with h2eq | h2
              · exact hnot_arc r₂ (Or.inr rfl) ⟨t₁, ⟨le_rfl, ht.le⟩,
                  (UpperHalfPlane.coe_injective (h2eq ▸ heq)).symm⟩
              · exact (mem_jordanInside_iff.mp (hr_in r ⟨h1, h2⟩)).2
                  ⟨c t₁, Or.inl ⟨t₁, ⟨le_rfl, ht.le⟩, rfl⟩, heq.symm⟩
          · have heq' : geodesicLine ((δ : PSL(2, ℝ)) * h) u =
                geodesicLine ((δ : PSL(2, ℝ)) * h) s₁ := by
              rw [← hsm_geo u, ← hs₁]; exact UpperHalfPlane.coe_injective heq
            have hu_eq_s₁ : u = s₁ := (isometry_geodesicLine _).injective heq'
            have h12 : s₁ = u₁ ∨ s₁ = u₂ := by
              rw [hu_eq_s₁] at hu; rw [Set.mem_uIcc] at hu hu₁_uIcc hu₂_uIcc
              rcases hu with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hu₁_uIcc with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
                rcases hu₂_uIcc with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
                first | (left; linarith) | (right; linarith)
            rcases h12 with rfl | rfl
            · exact hnot_arc r₁ (Or.inl rfl) ⟨t₁, ⟨le_rfl, ht.le⟩, hs₁.trans hu₁_eq⟩
            · exact hnot_arc r₂ (Or.inr rfl) ⟨t₁, ⟨le_rfl, ht.le⟩, hs₁.trans hu₂_eq⟩
        have hct₁_not_η : c t₁ ∉ (η : PSL(2, ℝ)) • crossings δ' r₁ r₂ u₁ u₂ := by
          rintro ⟨z, hz, hzeq⟩
          have hzF : (c t₁ : ℂ) ∈
              filledHull (UpperHalfPlane.coe '' ((η : PSL(2, ℝ)) • bigonJ δ' r₁ r₂ u₁ u₂)) := by
            rw [← hFη]; exact ⟨c t₁, ⟨z, hz.1, hzeq⟩, rfl⟩
          exact hnotη (c t₁ : ℂ) ⟨c t₁, Or.inl ⟨t₁, ⟨le_rfl, ht.le⟩, rfl⟩, rfl⟩ hct₁_not_Jη hzF
        have hssub : (η : PSL(2, ℝ)) • crossings δ' r₁ r₂ u₁ u₂ ⊂ crossings δ t₁ t₂ s₁ s₂ := by
          refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ hct₁_not_η (heq ▸ hct₁_cross)⟩
          rintro _ ⟨z, hz, rfl⟩
          refine ⟨hfillη (hFη ▸ ⟨(η : PSL(2, ℝ)) • z, ⟨z, hz.1, rfl⟩, rfl⟩), ?_⟩
          change hyperbolicSurfaceProj g hg (η • z) ∈ Set.range f ∩ G
          rw [hyperbolicSurfaceProj_smul]; exact hz.2
        have hcard_eq : ((η : PSL(2, ℝ)) • crossings δ' r₁ r₂ u₁ u₂).ncard =
            (crossings δ' r₁ r₂ u₁ u₂).ncard :=
          Set.ncard_image_of_injective _ (MulAction.injective (η : PSL(2, ℝ)))
        have hlt_n : (crossings δ' r₁ r₂ u₁ u₂).ncard < n := by
          rw [← hcard_eq]
          exact lt_of_lt_of_le (Set.ncard_lt_ncard hssub (hcross_fin δ t₁ t₂ s₁ s₂ hJ)) hcard
        exact ih (crossings δ' r₁ r₂ u₁ u₂).ncard hlt_n
          δ' r₁ r₂ u₁ u₂ (hr₁₀.trans hr₀₂) hcr₁ hcr₂ hr_open le_rfl
      · push Not at hcur_hit
        exact ⟨δ, t₁, t₂, s₁, s₂, ht, hs₁, hs₂, hopen, hgeo_hit, hcur_hit⟩

end InnermostBigon

end TopologicalSpace
