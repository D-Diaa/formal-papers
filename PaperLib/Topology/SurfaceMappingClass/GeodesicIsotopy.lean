module

public import PaperLib.Topology.SurfaceMappingClass.BigonStructure

/-!
# Geodesic Straightening, Uniqueness, and Disjointness on Hyperbolic Surfaces

This module establishes single-curve geodesic straightening and closed-geodesic rigidity on
`HyperbolicSurface g hg` (`2 ≤ g`):

1. **Relative bigon elimination**:
   - `exists_ambientIsotopy_bigon_reduce_fixing`: pushes `c` across an innermost bigon with compact
     support disjoint from a closed set `K_fix`, strictly reducing `(Set.range f ∩ G).ncard` while
     preserving transversality.
   - `exists_ambientIsotopy_disjoint_closedGeodesic_fixing`: eliminates all crossings while fixing
     `K_fix` pointwise.
2. **Single-curve geodesic straightening** (`exists_ambientIsotopy_to_closedGeodesic`):
   every essential simple closed curve is ambiently isotopic to a primitive simple closed geodesic.
3. **Closed-geodesic uniqueness and disjointness**:
   - `exists_equivariant_lift_of_ambientIsotopy_closedGeodesic`: lifting an ambient isotopy
     between closed geodesics to a `γ₁`-equivariant lift of the target geodesic.
   - `closedGeodesicSet_eq_of_isAmbientlyIsotopicSet`: ambiently isotopic simple closed geodesics
     are equal.
   - `closedGeodesicSet_eq_or_disjoint_of_disjoint_curves`: disjoint essential simple closed curves
     have equal or disjoint closed geodesic representatives.
-/

@[expose] public section

open scoped Real Topology UpperHalfPlane unitInterval MatrixGroups Pointwise OnePoint
open Set Filter Metric UpperHalfPlane TauCeti TauCeti.UpperHalfPlane
open Matrix.SpecialLinearGroup (dilation)

namespace TopologicalSpace

/-! ### Section 1: Relative Bigon Elimination -/

section BigonReduction

/-- **Single-step relative bigon elimination**: given a transversely lifted essential simple closed
curve `f` meeting `G = closedGeodesicSet hg γ` finitely many times, and a closed set `K_fix`
disjoint from the projection of every bigon filled hull, there is an ambient isotopy `Φ` fixing
`K_fix` pointwise at all times that strictly reduces `(Set.range f ∩ G).ncard` while preserving
transversality and producing a lifted curve `c'` equivariant under `γ`. -/
theorem exists_ambientIsotopy_bigon_reduce_fixing {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t)
    (htrans : IsTransverseToGeodesicLifts hg γ.2 hne c)
    (hfin : (Set.range f ∩ closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne).Finite)
    (hne_inter : (Set.range f ∩ closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne).Nonempty)
    {K_fix : Set (HyperbolicSurface g hg)} (hK_closed : IsClosed K_fix)
    (hK_disj_bigon : ∀ (δ : hyperbolicSurfaceGroup g hg) (t₁ t₂ s₁ s₂ : ℝ),
      t₁ < t₂ →
      c t₁ = geodesicLine ((δ : PSL(2, ℝ)) *
        hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) s₁ →
      c t₂ = geodesicLine ((δ : PSL(2, ℝ)) *
        hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) s₂ →
      (∀ t ∈ Set.Ioo t₁ t₂,
        c t ∉ (δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne) →
      Disjoint K_fix (hyperbolicSurfaceProj g hg '' (UpperHalfPlane.coe ⁻¹' filledHull
        (UpperHalfPlane.coe '' (c '' Set.Icc t₁ t₂ ∪
          geodesicLine ((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) ''
            Set.uIcc s₁ s₂))))) :
    ∃ (Φ : AmbientIsotopy (HyperbolicSurface g hg)) (c' : C(ℝ, ℍ)),
      (∀ (t : I) (x : HyperbolicSurface g hg), x ∈ K_fix → Φ.toContinuousMap (t, x) = x) ∧
      (∀ t : ℝ, hyperbolicSurfaceProj g hg (c' t) =
        Φ.finalHomeomorph (f (Circle.exp (2 * Real.pi * t)))) ∧
      (∀ t : ℝ, c' (t + 1) = γ • c' t) ∧
      IsTransverseToGeodesicLifts hg γ.2 hne c' ∧
      (Φ.finalHomeomorph '' Set.range f ∩
        closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne).Finite ∧
      (Φ.finalHomeomorph '' Set.range f ∩
        closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne).ncard <
        (Set.range f ∩ closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne).ncard := by
  classical
  set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
  set L := hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne
  set G := closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne
  have hc_inj : Function.Injective c :=
    injective_equivariant_lift_of_injective_circleMap hg hf_inj hne hproj hper
  have hax_disj := axis_disjoint_of_injective_circleMap hg hf_inj hne hproj hper
  -- Step 1: Extract an innermost bigon `(δ, t₁, t₂, s₁, s₂)` and its structural properties
  obtain ⟨δ, t₁, t₂, s₁, s₂, ht, hs₁, hs₂, hopen, hdisj_L, hdisj_c⟩ :=
    exists_innermost_bigon hg hf_inj hne hproj hper htrans hfin hne_inter
  obtain ⟨_, ht_diff, _, hFB_inj, hFB_f, hFB_G⟩ :=
    innermostBigon_structure hg hf_inj hne hproj hper htrans ht hs₁ hs₂ hopen hdisj_L hdisj_c
  let J_ℍ : Set ℍ := c '' Set.Icc t₁ t₂ ∪ geodesicLine ((δ : PSL(2, ℝ)) * h) '' Set.uIcc s₁ s₂
  let F_B : Set ℍ := UpperHalfPlane.coe ⁻¹' filledHull (UpperHalfPlane.coe '' J_ℍ)
  have hopen_rg : ∀ t ∈ Set.Ioo t₁ t₂, c t ∉ Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h)) := by
    intro t ht'; rw [← smul_hyperbolicAxis_eq_range_geodesicLine]; exact hopen t ht'
  obtain ⟨hJ, hhalf⟩ := isJordanCurve_bigon hc_inj ht hs₁ hs₂ hopen_rg
  have hFB_comp : IsCompact F_B := isCompact_preimage_filledHull hJ
  -- Step 2: Open injectivity neighborhood `W' ⊆ ℍ` around `F_B` disjoint from `p⁻¹(K_fix)`
  obtain ⟨W₀, hW₀_open, hFB_W₀, hW₀_inj⟩ :=
    exists_open_nhd_injOn_of_isLocalHomeomorph_injOn_compact
      (isCoveringMap_hyperbolicSurfaceProj g hg).isLocalHomeomorph hFB_comp hFB_inj
  let W' : Set ℍ := W₀ ∩ hyperbolicSurfaceProj g hg ⁻¹' K_fixᶜ
  have hW'_open : IsOpen W' :=
    hW₀_open.inter (hK_closed.isOpen_compl.preimage
      (isCoveringMap_hyperbolicSurfaceProj g hg).continuous)
  have hFB_W' : F_B ⊆ W' := fun z hz ↦
    ⟨hFB_W₀ hz, fun hmem ↦ Set.disjoint_left.mp (hK_disj_bigon δ t₁ t₂ s₁ s₂ ht hs₁ hs₂ hopen)
      hmem ⟨z, hz, rfl⟩⟩
  have hW'_inj : Set.InjOn (hyperbolicSurfaceProj g hg) W' := hW₀_inj.mono Set.inter_subset_left
  -- Step 3: Move to `k = ((δ : PSL(2, ℝ)) * h)⁻¹` coordinates in `ℂ`
  set k : PSL(2, ℝ) := ((δ : PSL(2, ℝ)) * h)⁻¹
  let cK : C(ℝ, ℂ) :=
    ⟨fun t ↦ ((k • c t : ℍ) : ℂ),
      UpperHalfPlane.continuous_coe.comp ((continuous_const_smul k).comp c.continuous)⟩
  have hcK_inj : Function.Injective cK := fun a b hab ↦
    hc_inj (MulAction.injective k (UpperHalfPlane.coe_injective hab))
  let JK : Set ℂ := UpperHalfPlane.coe '' (k • J_ℍ)
  obtain ⟨hJK, _, hFK⟩ := smul_jordan_upperHalfPlane k hJ
  have hFK_eq : filledHull JK = UpperHalfPlane.coe '' (k • F_B) := hFK.symm
  let U_ℂ : Set ℂ := UpperHalfPlane.coe '' (k • W')
  have hUℂ_open : IsOpen U_ℂ :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ (hW'_open.smul k)
  have hFK_Uℂ : filledHull JK ⊆ U_ℂ := by
    rw [hFK_eq]; exact Set.image_mono (Set.smul_set_mono hFB_W')
  let p_ℂ : ℂ → HyperbolicSurface g hg := fun z ↦
    if hz : 0 < z.im then hyperbolicSurfaceProj g hg (k⁻¹ • ⟨z, hz⟩) else f 1
  have hpℂ_eq : ∀ w : ℍ, p_ℂ ((k • w : ℍ) : ℂ) = hyperbolicSurfaceProj g hg w := fun w ↦ by
    dsimp only [p_ℂ]
    split_ifs with hz
    · congr 1
      rw [show (⟨((k • w : ℍ) : ℂ), hz⟩ : ℍ) = k • w from rfl, inv_smul_smul]
    · exact absurd (k • w).coe_im_pos hz
  have hpℂ_openEmb : Topology.IsOpenEmbedding (U_ℂ.domRestrict p_ℂ) := by
    let e_U : U_ℂ ≃ₜ W' :=
      { toFun := fun z ↦
          let hz_pos : 0 < z.1.im := by
            obtain ⟨w, _, hw⟩ := z.2; rw [← hw]; exact w.coe_im_pos
          ⟨k⁻¹ • ⟨z.1, hz_pos⟩, by
            obtain ⟨_, ⟨w, hwW, rfl⟩, hweq⟩ := z.2
            have h1 : (⟨z.1, hz_pos⟩ : ℍ) = k • w := UpperHalfPlane.coe_injective hweq.symm
            rw [h1, inv_smul_smul]; exact hwW⟩
        invFun := fun w ↦ ⟨((k • w.1 : ℍ) : ℂ), ⟨k • w.1, ⟨w.1, w.2, rfl⟩, rfl⟩⟩
        left_inv := fun z ↦ Subtype.ext <| by
          change ((k • (k⁻¹ • (⟨z.1, _⟩ : ℍ)) : ℍ) : ℂ) = z.1
          rw [smul_inv_smul]
        right_inv := fun w ↦ Subtype.ext <| by
          change k⁻¹ • (⟨((k • w.1 : ℍ) : ℂ), _⟩ : ℍ) = w.1
          rw [show (⟨((k • w.1 : ℍ) : ℂ), _⟩ : ℍ) = k • w.1 from rfl, inv_smul_smul]
        continuous_toFun := by
          refine Continuous.subtype_mk ((continuous_const_smul k⁻¹).comp ?_) _
          exact UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr continuous_subtype_val
        continuous_invFun := Continuous.subtype_mk
          (UpperHalfPlane.continuous_coe.comp ((continuous_const_smul k).comp
            continuous_subtype_val)) _ }
    have hW'_oe : Topology.IsOpenEmbedding (W'.domRestrict (hyperbolicSurfaceProj g hg)) :=
      Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        ((isCoveringMap_hyperbolicSurfaceProj g hg).continuous.comp continuous_subtype_val)
        (Set.injOn_iff_injective.mp hW'_inj)
        (fun U hU ↦ by
          have h1 : W'.domRestrict (hyperbolicSurfaceProj g hg) '' U =
              hyperbolicSurfaceProj g hg '' (Subtype.val '' U) := by
            ext x; simp [Set.mem_image]
          rw [h1]
          exact (isCoveringMap_hyperbolicSurfaceProj g hg).isLocalHomeomorph.isOpenMap _
            (hW'_open.isOpenMap_subtype_val _ hU))
    have hcomp : U_ℂ.domRestrict p_ℂ = W'.domRestrict (hyperbolicSurfaceProj g hg) ∘ e_U := by
      funext ⟨z, hz⟩
      change p_ℂ z = hyperbolicSurfaceProj g hg (e_U ⟨z, hz⟩).1
      obtain ⟨_, ⟨w, _, rfl⟩, hweq⟩ := hz
      dsimp only [p_ℂ, e_U]
      split_ifs with hpos
      · rfl
      · exact absurd (by rw [← hweq]; exact (k • w).coe_im_pos) hpos
    rw [hcomp]; exact hW'_oe.comp e_U.isOpenEmbedding
  have hpℂ_inj : Set.InjOn p_ℂ U_ℂ := fun a ha b hb hab ↦
    congrArg Subtype.val (hpℂ_openEmb.injective (show U_ℂ.domRestrict p_ℂ ⟨a, ha⟩ =
      U_ℂ.domRestrict p_ℂ ⟨b, hb⟩ from hab))
  -- Step 4: Half-plane sign `sg ∈ {1, -1}` and transversality at `t₁` and `t₂`
  have hcK_t₁_eq : cK t₁ = ((0 : ℝ) : ℂ) + (Real.exp s₁ : ℂ) * Complex.I := by
    change ((k • c t₁ : ℍ) : ℂ) = _
    rw [hs₁, smul_geodesicLine, inv_mul_cancel, geodesicLine_one_apply]
    simp [Complex.ext_iff, Complex.exp_ofReal_re]
  have hcK_t₂_eq : cK t₂ = ((0 : ℝ) : ℂ) + (Real.exp s₂ : ℂ) * Complex.I := by
    change ((k • c t₂ : ℍ) : ℂ) = _
    rw [hs₂, smul_geodesicLine, inv_mul_cancel, geodesicLine_one_apply]
    simp [Complex.ext_iff, Complex.exp_ofReal_re]
  have hcK_t₁_re : (cK t₁).re = 0 := by rw [hcK_t₁_eq]; simp
  have hcK_t₂_re : (cK t₂).re = 0 := by rw [hcK_t₂_eq]; simp
  set y₁ : ℝ := Real.exp s₁
  set y₂ : ℝ := Real.exp s₂
  have hcK_t₁_im : (cK t₁).im = y₁ := by rw [hcK_t₁_eq]; simp [y₁, Complex.exp_ofReal_re]
  have hcK_t₂_im : (cK t₂).im = y₂ := by rw [hcK_t₂_eq]; simp [y₂, Complex.exp_ofReal_re]
  have hy_ne : y₁ ≠ y₂ := fun h0 ↦ ht.ne (hc_inj (by rw [hs₁, hs₂, Real.exp_injective h0]))
  have htr_sign : ∃ (sg : ℝ) (ε_tr : ℝ), (sg = 1 ∨ sg = -1) ∧ 0 < ε_tr ∧
      (∀ t ∈ Set.Ioo t₁ t₂, sg * (cK t).re < 0) ∧
      (∀ t ∈ Set.Ioo (t₁ - ε_tr) t₁, 0 < sg * (cK t).re) ∧
      (∀ t ∈ Set.Ioo t₂ (t₂ + ε_tr), 0 < sg * (cK t).re) := by
    have hm₁ : c t₁ ∈ (δ : PSL(2, ℝ)) • L := by
      rw [smul_hyperbolicAxis_eq_range_geodesicLine]; exact ⟨s₁, hs₁.symm⟩
    have hm₂ : c t₂ ∈ (δ : PSL(2, ℝ)) • L := by
      rw [smul_hyperbolicAxis_eq_range_geodesicLine]; exact ⟨s₂, hs₂.symm⟩
    obtain ⟨ε₁, hε₁, hcr₁⟩ :=
      exists_halfPlane_crossing_of_isTransverseToGeodesicLifts hg htrans hm₁
    obtain ⟨ε₂, hε₂, hcr₂⟩ :=
      exists_halfPlane_crossing_of_isTransverseToGeodesicLifts hg htrans hm₂
    set ε_tr : ℝ := min (min ε₁ ε₂) ((t₂ - t₁) / 2)
    have hεtr : 0 < ε_tr := lt_min (lt_min hε₁ hε₂) (by linarith)
    have hεtr₁ : ε_tr ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hεtr₂ : ε_tr ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hεtr_m : ε_tr ≤ (t₂ - t₁) / 2 := min_le_right _ _
    rcases hhalf with ⟨_, hAL⟩ | ⟨_, hAR⟩
    · refine ⟨1, ε_tr, Or.inl rfl, hεtr,
        fun t htI ↦ by rw [one_mul]; exact (mem_leftHalfPlane_iff _ _).mp (hAL ⟨t, htI, rfl⟩),
        ?_, ?_⟩
      · rcases hcr₁ with ⟨_, hR⟩ | ⟨hR, _⟩
        · exfalso
          have hL' := (mem_leftHalfPlane_iff _ _).mp (hAL ⟨t₁ + ε_tr / 2,
            ⟨by linarith, by linarith⟩, rfl⟩)
          have hR' := (mem_rightHalfPlane_iff _ _).mp (hR (t₁ + ε_tr / 2)
            ⟨by linarith, by linarith⟩)
          linarith
        · intro t htI; rw [one_mul]
          exact (mem_rightHalfPlane_iff _ _).mp (hR t ⟨by linarith [htI.1], htI.2⟩)
      · rcases hcr₂ with ⟨_, hR⟩ | ⟨hR, _⟩
        · intro t htI; rw [one_mul]
          exact (mem_rightHalfPlane_iff _ _).mp (hR t ⟨htI.1, by linarith [htI.2]⟩)
        · exfalso
          have hL' := (mem_leftHalfPlane_iff _ _).mp (hAL ⟨t₂ - ε_tr / 2,
            ⟨by linarith, by linarith⟩, rfl⟩)
          have hR' := (mem_rightHalfPlane_iff _ _).mp (hR (t₂ - ε_tr / 2)
            ⟨by linarith, by linarith⟩)
          linarith
    · refine ⟨-1, ε_tr, Or.inr rfl, hεtr,
        fun t htI ↦ by
          have hre : 0 < (cK t).re := (mem_rightHalfPlane_iff _ _).mp (hAR ⟨t, htI, rfl⟩)
          linarith,
        ?_, ?_⟩
      · rcases hcr₁ with ⟨hL, _⟩ | ⟨_, hL⟩
        · intro t htI
          have hre : (cK t).re < 0 :=
            (mem_leftHalfPlane_iff _ _).mp (hL t ⟨by linarith [htI.1], htI.2⟩)
          linarith
        · exfalso
          have hR' := (mem_rightHalfPlane_iff _ _).mp (hAR ⟨t₁ + ε_tr / 2,
            ⟨by linarith, by linarith⟩, rfl⟩)
          have hL' := (mem_leftHalfPlane_iff _ _).mp (hL (t₁ + ε_tr / 2)
            ⟨by linarith, by linarith⟩)
          linarith
      · rcases hcr₂ with ⟨hL, _⟩ | ⟨_, hL⟩
        · exfalso
          have hR' := (mem_rightHalfPlane_iff _ _).mp (hAR ⟨t₂ - ε_tr / 2,
            ⟨by linarith, by linarith⟩, rfl⟩)
          have hL' := (mem_leftHalfPlane_iff _ _).mp (hL (t₂ - ε_tr / 2)
            ⟨by linarith, by linarith⟩)
          linarith
        · intro t htI
          have hre : (cK t).re < 0 :=
            (mem_leftHalfPlane_iff _ _).mp (hL t ⟨htI.1, by linarith [htI.2]⟩)
          linarith
  obtain ⟨sg, ε_tr, hsg, hεtr, hcK_Ioo_sg, htr_left_oo, htr_right_oo⟩ := htr_sign
  -- Step 5: Pick `ε₀ ∈ (0, ε_tr)` with `c '' [t₁ - ε₀, t₂ + ε₀] ⊆ W'`, and open buffer `U₀ ⊆ U_ℂ`
  have hε₀_ex : ∃ ε₀ > 0, ε₀ < ε_tr ∧ t₂ - t₁ + 2 * ε₀ < 1 ∧
      (∀ t ∈ Set.Icc (t₁ - ε₀) (t₂ + ε₀), c t ∈ W') ∧
      (∀ t ∈ Set.Icc (t₁ - ε₀) t₁, |(cK t).im - y₁| < |y₂ - y₁| / 4) ∧
      (∀ t ∈ Set.Icc t₂ (t₂ + ε₀), |(cK t).im - y₂| < |y₂ - y₁| / 4) := by
    have hgap : 0 < |y₂ - y₁| / 4 := by
      have : 0 < |y₂ - y₁| := abs_pos.mpr (sub_ne_zero.mpr hy_ne.symm); linarith
    obtain ⟨d₁, hd₁, hB₁⟩ := Metric.continuousAt_iff.mp
      ((Complex.continuous_im.comp cK.continuous).continuousAt (x := t₁)) (|y₂ - y₁| / 4) hgap
    obtain ⟨d₂, hd₂, hB₂⟩ := Metric.continuousAt_iff.mp
      ((Complex.continuous_im.comp cK.continuous).continuousAt (x := t₂)) (|y₂ - y₁| / 4) hgap
    have hW_pre : IsOpen (c ⁻¹' W') := hW'_open.preimage c.continuous
    have ht1W : t₁ ∈ c ⁻¹' W' := hFB_W' (subset_filledHull ⟨c t₁, Or.inl ⟨t₁, ⟨le_rfl, ht.le⟩, rfl⟩,
      rfl⟩)
    have ht2W : t₂ ∈ c ⁻¹' W' := hFB_W' (subset_filledHull ⟨c t₂, Or.inl ⟨t₂, ⟨ht.le, le_rfl⟩, rfl⟩,
      rfl⟩)
    obtain ⟨w₁, hw₁, hW₁⟩ := Metric.isOpen_iff.mp hW_pre t₁ ht1W
    obtain ⟨w₂, hw₂, hW₂⟩ := Metric.isOpen_iff.mp hW_pre t₂ ht2W
    set ε₀ : ℝ :=
      min (min (min (ε_tr / 2) ((1 - (t₂ - t₁)) / 4)) (min (d₁ / 2) (d₂ / 2)))
        (min (w₁ / 2) (w₂ / 2))
    have h1 : ε₀ ≤ ε_tr / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h2 : ε₀ ≤ (1 - (t₂ - t₁)) / 4 :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    have h3 : ε₀ ≤ d₁ / 2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h4 : ε₀ ≤ d₂ / 2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h5 : ε₀ ≤ w₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h6 : ε₀ ≤ w₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨ε₀, lt_min (lt_min (lt_min (by linarith) (by linarith))
        (lt_min (by linarith) (by linarith))) (lt_min (by linarith) (by linarith)),
      by linarith, by linarith, fun t htI ↦ ?_,
      fun t htI ↦ by
        have := @hB₁ t (by rw [Real.dist_eq, abs_lt]
                           exact ⟨by linarith [htI.1], by linarith [htI.2]⟩)
        simpa [Real.dist_eq, hcK_t₁_im] using this,
      fun t htI ↦ by
        have := @hB₂ t (by rw [Real.dist_eq, abs_lt]
                           exact ⟨by linarith [htI.1], by linarith [htI.2]⟩)
        simpa [Real.dist_eq, hcK_t₂_im] using this⟩
    by_cases ha : t ≤ t₁
    · exact hW₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                    exact ⟨by linarith [htI.1], by linarith⟩)
    · by_cases hb : t ≤ t₂
      · exact hFB_W' (subset_filledHull ⟨c t, Or.inl ⟨t, ⟨(not_le.mp ha).le, hb⟩, rfl⟩, rfl⟩)
      · exact hW₂ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                      exact ⟨by linarith, by linarith [htI.2]⟩)
  obtain ⟨ε₀, hε₀, hε₀_tr, hε₀_span, hε₀_W', hε₀_L, hε₀_R⟩ := hε₀_ex
  have htr_left : ∀ t ∈ Set.Ico (t₁ - ε₀) t₁, 0 < sg * (cK t).re := fun t htI ↦
    htr_left_oo t ⟨by linarith [htI.1], htI.2⟩
  have htr_right : ∀ t ∈ Set.Ioc t₂ (t₂ + ε₀), 0 < sg * (cK t).re := fun t htI ↦
    htr_right_oo t ⟨htI.1, by linarith [htI.2]⟩
  obtain ⟨r_buf, hr_buf, hcth_sub⟩ :=
    hJK.isCompact_filledHull.exists_cthickening_subset_open hUℂ_open hFK_Uℂ
  let K_buf : Set ℂ := Metric.cthickening r_buf (filledHull JK)
  have hKbuf_comp : IsCompact K_buf := hJK.isCompact_filledHull.cthickening
  have hKbuf_closed_pre : ∀ {S : Set (HyperbolicSurface g hg)}, IsClosed S →
      IsClosed (K_buf ∩ p_ℂ ⁻¹' S) := fun {S} hS ↦ by
    have hopen : IsOpen (K_buf ∩ p_ℂ ⁻¹' S)ᶜ := by
      rw [Set.compl_inter, ← Set.preimage_compl]
      rw [isOpen_iff_forall_mem_open]
      intro z hz
      rcases hz with hzK | hzS
      · exact ⟨K_bufᶜ, Set.subset_union_left, hKbuf_comp.isClosed.isOpen_compl, hzK⟩
      · by_cases hzk : z ∈ K_buf
        · have hpre := hS.isOpen_compl.preimage hpℂ_openEmb.continuous
          have hsub_u : Subtype.val '' (U_ℂ.domRestrict p_ℂ ⁻¹' Sᶜ) ⊆ K_bufᶜ ∪ p_ℂ ⁻¹' Sᶜ := by
            rintro _ ⟨⟨w, hwU⟩, hwS, rfl⟩; exact Or.inr hwS
          refine ⟨Subtype.val '' (U_ℂ.domRestrict p_ℂ ⁻¹' Sᶜ), hsub_u,
            hUℂ_open.isOpenMap_subtype_val _ hpre, ⟨⟨z, hcth_sub hzk⟩, hzS, rfl⟩⟩
        · exact ⟨K_bufᶜ, Set.subset_union_left, hKbuf_comp.isClosed.isOpen_compl, hzk⟩
    exact isOpen_compl_iff.mp hopen
  have hG_closed : IsClosed G := by
    rw [show G = Set.range (closedGeodesicMap hg (γ : PSL(2, ℝ)) γ.2 hne) from
      closedGeodesicSet_eq_range hg (γ : PSL(2, ℝ)) γ.2 hne]
    exact (isCompact_range (closedGeodesicMap hg (γ : PSL(2, ℝ)) γ.2 hne).continuous).isClosed
  let C_cl : Set ℂ := K_buf ∩ p_ℂ ⁻¹' Set.range f
  let L_cl : Set ℂ := K_buf ∩ p_ℂ ⁻¹' G
  have hCcl_closed : IsClosed C_cl := hKbuf_closed_pre (isCompact_range f.continuous).isClosed
  have hLcl_closed : IsClosed L_cl := hKbuf_closed_pre hG_closed
  -- `C_far = C_cl \ cK '' Ioo (t₁ - ε₀) (t₂ + ε₀)` is closed and disjoint from `filledHull JK`
  let C_far : Set ℂ := C_cl \ cK '' Set.Ioo (t₁ - ε₀) (t₂ + ε₀)
  have hCfar_eq : C_far = K_buf ∩ p_ℂ ⁻¹' (hyperbolicSurfaceProj g hg ''
      (c '' Set.Icc (t₂ + ε₀) (t₁ - ε₀ + 1))) := by
    ext z; simp only [C_far, C_cl, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨⟨hzK, ⟨u, hu⟩⟩, hznIoo⟩
      refine ⟨hzK, ?_⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      set r₀ := θ / (2 * Real.pi)
      set m : ℤ := Int.floor (r₀ - (t₁ - ε₀))
      set r := r₀ - (m : ℝ)
      have hr_ge : t₁ - ε₀ ≤ r := by
        have := Int.floor_le (r₀ - (t₁ - ε₀)); dsimp [r, m]; linarith
      have hr_lt : r < t₁ - ε₀ + 1 := by
        have := Int.lt_floor_add_one (r₀ - (t₁ - ε₀)); dsimp [r, m]; linarith
      have hpr : hyperbolicSurfaceProj g hg (c r) = p_ℂ z := by
        rw [hproj r, ← hu]; congr 1
        rw [show θ = 2 * Real.pi * r₀ by dsimp [r₀]; field_simp [h2pi]]
        apply circleExp2Pi_eq_iff.mpr; refine ⟨-m, ?_⟩
        dsimp [r]; push_cast; ring
      rcases lt_or_ge r (t₂ + ε₀) with hlt | hge
      · rcases eq_or_lt_of_le hr_ge with h_eq | h_gt
        · refine ⟨c (r + 1), ⟨r + 1, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
          rw [hper, hyperbolicSurfaceProj_smul, hpr]
        · exfalso
          have hcr_U : cK r ∈ U_ℂ := ⟨k • c r, ⟨c r, hε₀_W' r ⟨hr_ge, hlt.le⟩, rfl⟩, rfl⟩
          have hp_eq : p_ℂ (cK r) = p_ℂ z := by
            change p_ℂ ((k • c r : ℍ) : ℂ) = p_ℂ z; rw [hpℂ_eq, hpr]
          exact hznIoo ⟨r, ⟨h_gt, hlt⟩, hpℂ_inj hcr_U (hcth_sub hzK) hp_eq⟩
      · exact ⟨c r, ⟨r, ⟨hge, hr_lt.le⟩, rfl⟩, hpr⟩
    · rintro ⟨hzK, _, ⟨r, hrI, rfl⟩, hpr⟩
      refine ⟨⟨hzK, _, (hproj r).symm.trans hpr⟩, ?_⟩
      rintro ⟨r', hr'I, rfl⟩
      have hpr' : f (Circle.exp (2 * Real.pi * r)) = f (Circle.exp (2 * Real.pi * r')) := by
        rw [← hproj r, ← hproj r', hpr]; exact hpℂ_eq (c r')
      obtain ⟨m, hm⟩ := circleExp2Pi_eq_iff.mp (hf_inj hpr')
      have hm_gt : (0 : ℝ) < (m : ℝ) := by linarith [hrI.1, hr'I.2]
      have hm_lt : (m : ℝ) < 1 := by linarith [hrI.2, hr'I.1]
      have h1 : (0 : ℤ) < m := by exact_mod_cast hm_gt
      have h2 : m < (1 : ℤ) := by exact_mod_cast hm_lt
      omega
  have hCfar_cl : IsClosed C_far := by
    rw [hCfar_eq]
    exact hKbuf_closed_pre
      (((isCompact_Icc.image c.continuous).image
        (isCoveringMap_hyperbolicSurfaceProj g hg).continuous).isClosed)
  have hCfar_disj : Disjoint C_far (filledHull JK) := by
    rw [Set.disjoint_left]; intro z ⟨⟨hzK, hzf⟩, hznIoo⟩ hzF
    rw [hFK_eq] at hzF
    obtain ⟨_, ⟨w, hwFB, rfl⟩, rfl⟩ := hzF
    change p_ℂ ((k • w : ℍ) : ℂ) ∈ Set.range f at hzf
    rw [hpℂ_eq] at hzf
    have hw_c : w ∈ c '' Set.Icc t₁ t₂ := hFB_f ▸ ⟨hwFB, hzf⟩
    obtain ⟨t, htI, rfl⟩ := hw_c
    exact hznIoo ⟨t, ⟨by linarith [htI.1], by linarith [htI.2]⟩, rfl⟩
  -- `L_far = L_cl \ {z : ℂ | z.re = 0}` is closed and disjoint from `filledHull JK`
  let L_far : Set ℂ := L_cl \ {z : ℂ | z.re = 0}
  have hLfar_cl : IsClosed L_far := by
    obtain ⟨ρ₀, hρ₀, hsep⟩ :=
      exists_pos_dist_between_disjoint_axis_translates hg γ.2 hne hax_disj
    let M_far : Set ℍ := hyperbolicSurfaceProj g hg ⁻¹' G \ ((δ : PSL(2, ℝ)) • L)
    have hMfar_cl : IsClosed M_far := by
      rw [← closure_subset_iff_isClosed]; intro z hzcl
      have hzG : z ∈ hyperbolicSurfaceProj g hg ⁻¹' G :=
        closure_minimal Set.sdiff_subset
          (hG_closed.preimage (isCoveringMap_hyperbolicSurfaceProj g hg).continuous) hzcl
      refine ⟨hzG, fun hzδ ↦ ?_⟩
      obtain ⟨w, hwM, hwB⟩ := Metric.mem_closure_iff.mp hzcl ρ₀ hρ₀
      have hwG := hwM.1
      dsimp only [Set.mem_preimage, G] at hwG
      rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hwG
      obtain ⟨u, huL, hueq⟩ := hwG
      obtain ⟨δ', hδ'⟩ := (hyperbolicSurfaceProj_eq_iff g hg w u).mp hueq.symm
      have hwδ' : w ∈ (δ' : PSL(2, ℝ)) • L := ⟨u, huL, hδ'⟩
      have hne_ax : (δ : PSL(2, ℝ)) • L ≠ (δ' : PSL(2, ℝ)) • L := fun heq ↦ hwM.2 (heq ▸ hwδ')
      have hge := hsep δ δ' hne_ax z hzδ w hwδ'
      linarith [hwB, dist_comm z w]
    have hK_im_pos : ∀ z ∈ K_buf, 0 < z.im := fun z hz ↦ by
      obtain ⟨w, _, hw⟩ := hcth_sub hz; rw [← hw]; exact w.im_pos
    let toH : K_buf → ℍ := fun z ↦ ⟨z.1, hK_im_pos z.1 z.2⟩
    have htoH_cont : Continuous toH :=
      UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr continuous_subtype_val
    have hKℍ_comp : IsCompact (UpperHalfPlane.coe ⁻¹' K_buf) := by
      have heq : UpperHalfPlane.coe ⁻¹' K_buf = Set.range toH := by
        ext w; simp only [Set.mem_preimage, Set.mem_range, toH]
        exact ⟨fun hw ↦ ⟨⟨(w : ℂ), hw⟩, rfl⟩, fun ⟨⟨_, hz⟩, hw⟩ ↦ hw ▸ hz⟩
      rw [heq]
      have : CompactSpace K_buf := isCompact_iff_compactSpace.mp hKbuf_comp
      exact isCompact_range htoH_cont
    have hLfar_eq : L_far =
        UpperHalfPlane.coe '' ((UpperHalfPlane.coe ⁻¹' K_buf) ∩ (k • M_far)) := by
      ext z; simp only [L_far, L_cl, M_far, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨⟨hzK, hzG⟩, hre_ne⟩
        obtain ⟨_, ⟨w, _, rfl⟩, rfl⟩ := hcth_sub hzK
        rw [hpℂ_eq] at hzG
        refine ⟨k • w, ⟨hzK, ⟨w, ⟨hzG, fun hwδ ↦ hre_ne ?_⟩, rfl⟩⟩, rfl⟩
        rw [smul_hyperbolicAxis_eq_range_geodesicLine] at hwδ
        obtain ⟨s, rfl⟩ := hwδ
        change ((k • geodesicLine ((δ : PSL(2, ℝ)) * h) s : ℍ) : ℂ).re = 0
        rw [smul_geodesicLine, inv_mul_cancel, geodesicLine_one_apply]
      · rintro ⟨w, ⟨hwK, ⟨v, ⟨hvG, hv_not⟩, rfl⟩⟩, rfl⟩
        refine ⟨⟨hwK, by rw [hpℂ_eq]; exact hvG⟩, fun hre0 ↦ hv_not ?_⟩
        rw [smul_hyperbolicAxis_eq_range_geodesicLine, mem_range_geodesicLine_iff]
        exact hre0
    rw [hLfar_eq]
    exact ((hKℍ_comp.inter_right (hMfar_cl.smul k)).image UpperHalfPlane.continuous_coe).isClosed
  have hLfar_disj : Disjoint L_far (filledHull JK) := by
    rw [Set.disjoint_left]; intro z ⟨⟨_, hzG⟩, hre_ne⟩ hzF
    rw [hFK_eq] at hzF
    obtain ⟨_, ⟨w, hwFB, rfl⟩, rfl⟩ := hzF
    change p_ℂ ((k • w : ℍ) : ℂ) ∈ G at hzG
    rw [hpℂ_eq] at hzG
    have hw_geo : w ∈ geodesicLine ((δ : PSL(2, ℝ)) * h) '' Set.uIcc s₁ s₂ :=
      hFB_G ▸ ⟨hwFB, hzG⟩
    obtain ⟨s, _, rfl⟩ := hw_geo
    apply hre_ne
    change ((k • geodesicLine ((δ : PSL(2, ℝ)) * h) s : ℍ) : ℂ).re = 0
    rw [smul_geodesicLine, inv_mul_cancel, geodesicLine_one_apply]
  let U₀ : Set ℂ := Metric.thickening r_buf (filledHull JK) ∩ C_farᶜ ∩ L_farᶜ
  have hU₀_open : IsOpen U₀ :=
    (Metric.isOpen_thickening.inter hCfar_cl.isOpen_compl).inter hLfar_cl.isOpen_compl
  have hFK_U₀ : filledHull JK ⊆ U₀ := fun z hz ↦
    ⟨⟨Metric.self_subset_thickening hr_buf _ hz, fun h ↦ Set.disjoint_left.mp hCfar_disj h hz⟩,
     fun h ↦ Set.disjoint_left.mp hLfar_disj h hz⟩
  have hU₀_Kbuf : U₀ ⊆ K_buf := fun z hz ↦ Metric.thickening_subset_cthickening _ _ hz.1.1
  -- Step 6: Build enlarged Jordan bigon `α_s ∪ β_s` inside `U₀` via `exists_enlarged_bigon_complex`
  have harc_fill : ∀ t ∈ Set.Icc t₁ t₂, cK t ∈ filledHull JK := fun t htI ↦
    subset_filledHull ⟨k • c t, ⟨c t, Or.inl ⟨t, htI, rfl⟩, rfl⟩, rfl⟩
  have hvert_fill : ∀ y ∈ Set.Icc (min y₁ y₂) (max y₁ y₂),
      ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ filledHull JK := fun y hy ↦ by
    have hy_pos : 0 < y := lt_of_lt_of_le (lt_min (Real.exp_pos s₁) (Real.exp_pos s₂)) hy.1
    have hs_mem : Real.log y ∈ Set.uIcc s₁ s₂ := by
      rw [Set.mem_uIcc]
      rcases le_total s₁ s₂ with h12 | h21
      · left
        have h1 : y₁ ≤ y₂ := Real.exp_le_exp.mpr h12
        rw [min_eq_left h1, max_eq_right h1] at hy
        exact ⟨by rw [← Real.log_exp s₁]; exact Real.log_le_log (Real.exp_pos s₁) hy.1,
          by rw [← Real.log_exp s₂]; exact Real.log_le_log hy_pos hy.2⟩
      · right
        have h2 : y₂ ≤ y₁ := Real.exp_le_exp.mpr h21
        rw [min_eq_right h2, max_eq_left h2] at hy
        exact ⟨by rw [← Real.log_exp s₂]; exact Real.log_le_log (Real.exp_pos s₂) hy.1,
          by rw [← Real.log_exp s₁]; exact Real.log_le_log hy_pos hy.2⟩
    have hpt : ((k • geodesicLine ((δ : PSL(2, ℝ)) * h) (Real.log y) : ℍ) : ℂ) =
        ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
      rw [smul_geodesicLine, inv_mul_cancel, geodesicLine_one_apply]
      simp [Complex.ext_iff, Real.exp_log hy_pos]
    rw [← hpt]
    exact subset_filledHull ⟨k • geodesicLine ((δ : PSL(2, ℝ)) * h) (Real.log y),
      ⟨geodesicLine ((δ : PSL(2, ℝ)) * h) (Real.log y), Or.inr ⟨Real.log y, hs_mem, rfl⟩, rfl⟩,
      rfl⟩
  obtain ⟨a_s, b_s, δ_x, ha_oo, hb_oo, hδx, hpq_ne, hJs_J, hJs_hull_U₀, hαβ_inter, hβ_re,
      hC_cl_sdiff⟩ :=
    exists_enlarged_bigon_complex hcK_inj ht hε₀ hy_ne hsg hcK_t₁_re hcK_t₂_re hcK_t₁_im hcK_t₂_im
      hcK_Ioo_sg htr_left htr_right hε₀_L hε₀_R hJK hU₀_open hFK_U₀
      (harc_fill t₁ ⟨le_rfl, ht.le⟩) (harc_fill t₂ ⟨ht.le, le_rfl⟩) harc_fill hvert_fill
      hCcl_closed hCfar_cl (Set.disjoint_left.mpr fun _ hzU hzF ↦ hzU.1.2 hzF)
  let α_s : Set ℂ := cK '' Set.Icc a_s b_s
  let β_s : Set ℂ := segment ℝ (cK a_s) (cK b_s)
  have hL_disj_β : Disjoint L_cl β_s := by
    rw [Set.disjoint_left]; intro z hzL hzβ
    have hzU₀ : z ∈ U₀ := hJs_hull_U₀ (subset_filledHull (Or.inr hzβ))
    have hre0 : z.re = 0 := by
      by_contra hne0; exact hzU₀.2 ⟨hzL, hne0⟩
    have := hβ_re z hzβ; rw [hre0, mul_zero] at this; linarith
  -- Step 7: Apply `exists_ambientIsotopy_complex_bigon_eliminate` on `U₀`
  have hα_cl : IsClosed α_s := (isCompact_Icc.image cK.continuous).isClosed
  have hβ_cl : IsClosed β_s := by
    dsimp only [β_s]; rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop : Continuous fun t : ℝ ↦
      (1 - t) • cK a_s + t • cK b_s)).isClosed
  have hα_conn : IsConnected α_s :=
    (isConnected_Icc (by linarith [ha_oo.2, hb_oo.1])).image _ cK.continuous.continuousOn
  have hβ_conn : IsConnected β_s :=
    (convex_segment (cK a_s) (cK b_s)).isConnected ⟨cK a_s, left_mem_segment ℝ _ _⟩
  obtain ⟨K_ℂ, Φ_ℂ, hKℂ_comp, hKℂ_U₀, hΦℂ_fix, _, hΦℂ_αβ, hΦℂ_CL⟩ :=
    exists_ambientIsotopy_complex_bigon_eliminate hU₀_open hJs_J hJs_hull_U₀ hpq_ne hαβ_inter
      hα_cl hβ_cl hα_conn hβ_conn hC_cl_sdiff hLcl_closed hL_disj_β
  have hKℂ_Uℂ : K_ℂ ⊆ U_ℂ := hKℂ_U₀.trans (hU₀_Kbuf.trans hcth_sub)
  -- Step 8: Push `Φ_ℂ` down to `HyperbolicSurface g hg` via `pushAmbientIsotopyOn`
  let Φ_S : AmbientIsotopy (HyperbolicSurface g hg) :=
    pushAmbientIsotopyOn hUℂ_open hpℂ_openEmb hKℂ_comp hKℂ_Uℂ Φ_ℂ hΦℂ_fix
  have hΦS_fix_out : ∀ (t : I) (x : HyperbolicSurface g hg), x ∉ p_ℂ '' K_ℂ →
      Φ_S.toContinuousMap (t, x) = x := fun t x hx ↦
    pushAmbientIsotopyOn_apply_of_notMem hUℂ_open hpℂ_openEmb hKℂ_comp hKℂ_Uℂ Φ_ℂ hΦℂ_fix t hx
  have hΦS_on_U : ∀ (t : I) {z : ℂ}, z ∈ U_ℂ →
      Φ_S.toContinuousMap (t, p_ℂ z) = p_ℂ (Φ_ℂ.toContinuousMap (t, z)) := fun t {z} hz ↦
    pushAmbientIsotopyOn_apply_of_mem hUℂ_open hpℂ_openEmb hKℂ_comp hKℂ_Uℂ Φ_ℂ hΦℂ_fix t hz
  have hΦS_fix_K : ∀ (t : I) (x : HyperbolicSurface g hg), x ∈ K_fix →
      Φ_S.toContinuousMap (t, x) = x := fun t x hxK ↦ by
    apply hΦS_fix_out t x
    rintro ⟨z, hzK, rfl⟩
    obtain ⟨_, ⟨w, hwW', rfl⟩, rfl⟩ := hKℂ_Uℂ hzK
    rw [hpℂ_eq] at hxK; exact hwW'.2 hxK
  -- Step 9: Lift `Φ_S` along `c` to `c' : C(ℝ, ℍ)` equivariant under `γ`
  let H_surf : C(I × Circle, HyperbolicSurface g hg) :=
    ⟨fun p ↦ Φ_S.toContinuousMap (p.1, f p.2),
      Φ_S.toContinuousMap.continuous.comp
        (continuous_fst.prodMk (f.continuous.comp continuous_snd))⟩
  have hz0 : hyperbolicSurfaceProj g hg (c 0) = H_surf (0, 1) := by
    change hyperbolicSurfaceProj g hg (c 0) = Φ_S.toContinuousMap (0, f 1)
    rw [Φ_S.map_zero_left]
    simpa [mul_zero] using hproj 0
  obtain ⟨Ht, γ_H, hH0, hHp, hHper⟩ := exists_equivariant_lift_homotopy hg H_surf hz0
  have hHt0 : ∀ t : ℝ, Ht (0, t) = c t := fun t ↦ by
    have hcomp : hyperbolicSurfaceProj g hg ∘ (fun s ↦ Ht (0, s)) =
        hyperbolicSurfaceProj g hg ∘ c := by
      ext s; simp only [Function.comp_apply, hHp, hproj]
      change Φ_S.toContinuousMap (0, f _) = _
      exact Φ_S.map_zero_left _
    exact congrFun ((isCoveringMap_hyperbolicSurfaceProj g hg).eq_of_comp_eq
      (Ht.continuous.comp (continuous_const.prodMk continuous_id)) c.continuous hcomp 0 hH0) t
  have hγ_H : γ_H = γ := by
    have h1 : γ_H • c 0 = γ • c 0 := by
      rw [← hper 0, zero_add, ← hHt0 1, ← hHt0 0, ← hHper 0 0, zero_add]
    have h2 : (γ⁻¹ * γ_H) • c 0 = c 0 := by rw [mul_smul, h1, inv_smul_smul]
    have h3 : γ⁻¹ * γ_H = 1 :=
      (Subgroup.eq_bot_iff_forall _).mp
        (stabilizer_hyperbolicSurfaceGroup_eq_bot g hg (c 0)) _ h2
    exact (inv_mul_eq_one.mp h3).symm
  let c' : C(ℝ, ℍ) :=
    ⟨fun t ↦ Ht (1, t), Ht.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hc'_proj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c' t) =
      Φ_S.finalHomeomorph (f (Circle.exp (2 * Real.pi * t))) := fun t ↦ by
    simpa [c', H_surf, AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      using hHp 1 t
  have hc'_per : ∀ t : ℝ, c' (t + 1) = γ • c' t := fun t ↦ by
    simpa [c', hγ_H] using hHper 1 t
  have hc'_eq_of_notMem : ∀ t : ℝ, f (Circle.exp (2 * Real.pi * t)) ∉ p_ℂ '' K_ℂ →
      c' t = c t := fun t hnot ↦ by
    let α₁ : C(I, ℍ) := ⟨fun s ↦ Ht (s, t),
      Ht.continuous.comp (continuous_id.prodMk continuous_const)⟩
    let α₂ : C(I, ℍ) := ⟨fun _ ↦ c t, continuous_const⟩
    have heq_f : hyperbolicSurfaceProj g hg ∘ α₁ = hyperbolicSurfaceProj g hg ∘ α₂ := by
      ext s
      change hyperbolicSurfaceProj g hg (Ht (s, t)) = hyperbolicSurfaceProj g hg (c t)
      rw [hHp s t, hproj t]; exact hΦS_fix_out s _ hnot
    have h0 : α₁ 0 = α₂ 0 := hHt0 t
    exact congrFun ((isCoveringMap_hyperbolicSurfaceProj g hg).eq_of_comp_eq
      α₁.continuous α₂.continuous heq_f 0 h0) 1
  -- Step 10: Exact crossing identity `(Φ_S '' range f) ∩ G = (range f ∩ G) \ (p_ℂ '' K_ℂ)`
  have hΦℂ_fin_fix : ∀ z ∉ K_ℂ, Φ_ℂ.finalHomeomorph z = z := fun z hz ↦ by
    rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
    exact hΦℂ_fix 1 z hz
  have hΦS_fin_fix : ∀ x ∉ p_ℂ '' K_ℂ, Φ_S.finalHomeomorph x = x := fun x hx ↦ by
    rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
    exact hΦS_fix_out 1 x hx
  have hΦS_fin_on_U : ∀ {z : ℂ}, z ∈ U_ℂ →
      Φ_S.finalHomeomorph (p_ℂ z) = p_ℂ (Φ_ℂ.finalHomeomorph z) := fun {z} hz ↦ by
    rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
      AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
    exact hΦS_on_U 1 hz
  have hΦℂ_mem_K : ∀ {z : ℂ}, Φ_ℂ.finalHomeomorph z ∈ K_ℂ ↔ z ∈ K_ℂ := fun {z} ↦ by
    constructor
    · intro h; by_contra hz
      exact hz (by rwa [hΦℂ_fin_fix z hz] at h)
    · intro hz; by_contra hnot
      have h1 : Φ_ℂ.finalHomeomorph (Φ_ℂ.finalHomeomorph z) = Φ_ℂ.finalHomeomorph z :=
        hΦℂ_fin_fix (Φ_ℂ.finalHomeomorph z) hnot
      exact hnot ((Φ_ℂ.finalHomeomorph.injective h1).symm ▸ hz)
  have hΦS_mem_pK : ∀ {x : HyperbolicSurface g hg},
      Φ_S.finalHomeomorph x ∈ p_ℂ '' K_ℂ ↔ x ∈ p_ℂ '' K_ℂ := fun {x} ↦ by
    constructor
    · intro h; by_contra hx
      exact hx (by rwa [hΦS_fin_fix x hx] at h)
    · intro hx; by_contra hnot
      have h1 : Φ_S.finalHomeomorph (Φ_S.finalHomeomorph x) = Φ_S.finalHomeomorph x :=
        hΦS_fin_fix (Φ_S.finalHomeomorph x) hnot
      exact hnot ((Φ_S.finalHomeomorph.injective h1).symm ▸ hx)
  have hU₀_no_extra_cross : ∀ z ∈ U₀, z ∈ (C_cl \ α_s) ∩ L_cl → False := by
    intro z hzU₀ ⟨⟨hzC, hznα⟩, hzL⟩
    have hzIoo : z ∈ cK '' Set.Ioo (t₁ - ε₀) (t₂ + ε₀) := by
      by_contra hnot; exact hzU₀.1.2 ⟨hzC, hnot⟩
    have hre0 : z.re = 0 := by
      by_contra hne0; exact hzU₀.2 ⟨hzL, hne0⟩
    obtain ⟨t, htIoo, rfl⟩ := hzIoo
    rcases lt_trichotomy t t₁ with h1 | rfl | h1
    · have := htr_left t ⟨htIoo.1.le, h1⟩; rw [hre0, mul_zero] at this; exact lt_irrefl 0 this
    · exact hznα ⟨t, ⟨ha_oo.2.le, by linarith [hb_oo.1, ht]⟩, rfl⟩
    · rcases lt_trichotomy t t₂ with h2 | rfl | h2
      · have := hcK_Ioo_sg t ⟨h1, h2⟩; rw [hre0, mul_zero] at this; exact lt_irrefl 0 this
      · exact hznα ⟨t, ⟨by linarith [ha_oo.2, ht], hb_oo.1.le⟩, rfl⟩
      · have := htr_right t ⟨h2, htIoo.2.le⟩; rw [hre0, mul_zero] at this; exact lt_irrefl 0 this
  have hcross_eq : (Φ_S.finalHomeomorph '' Set.range f) ∩ G =
      (Set.range f ∩ G) \ (p_ℂ '' K_ℂ) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_image]
    constructor
    · rintro ⟨⟨y, hyf, rfl⟩, hxG⟩
      by_cases hyK : y ∈ p_ℂ '' K_ℂ
      · exfalso
        obtain ⟨z, hzK, rfl⟩ := hyK
        have hzU : z ∈ U_ℂ := hKℂ_Uℂ hzK
        have hz_eq : Φ_S.finalHomeomorph (p_ℂ z) = p_ℂ (Φ_ℂ.finalHomeomorph z) :=
          hΦS_fin_on_U hzU
        have hz'_K : Φ_ℂ.finalHomeomorph z ∈ K_ℂ := hΦℂ_mem_K.mpr hzK
        have hz'_C : Φ_ℂ.finalHomeomorph z ∈ Φ_ℂ.finalHomeomorph '' C_cl :=
          ⟨z, ⟨hU₀_Kbuf (hKℂ_U₀ hzK), hyf⟩, rfl⟩
        have hz'_L : Φ_ℂ.finalHomeomorph z ∈ L_cl :=
          ⟨hU₀_Kbuf (hKℂ_U₀ hz'_K), by change p_ℂ (Φ_ℂ.finalHomeomorph z) ∈ G; rwa [← hz_eq]⟩
        have hz'_sdiff : Φ_ℂ.finalHomeomorph z ∈ (C_cl \ α_s) ∩ L_cl := by
          rw [← hΦℂ_CL]; exact ⟨hz'_C, hz'_L⟩
        exact hU₀_no_extra_cross _ (hKℂ_U₀ hz'_K) hz'_sdiff
      · have hfix : Φ_S.finalHomeomorph y = y := hΦS_fin_fix y hyK
        rw [hfix] at hxG ⊢; exact ⟨⟨hyf, hxG⟩, hyK⟩
    · rintro ⟨⟨hxf, hxG⟩, hxnK⟩
      have hfix : Φ_S.finalHomeomorph x = x := hΦS_fin_fix x hxnK
      exact ⟨⟨x, hxf, hfix⟩, hxG⟩
  have hct1_K : cK t₁ ∈ K_ℂ := by
    by_contra hnot
    have hfix : Φ_ℂ.finalHomeomorph (cK t₁) = cK t₁ := hΦℂ_fin_fix (cK t₁) hnot
    have hmem_β : cK t₁ ∈ β_s := by
      dsimp only [β_s]
      rw [← hfix, ← hΦℂ_αβ]
      exact ⟨cK t₁, ⟨t₁, ⟨ha_oo.2.le, by linarith [hb_oo.1]⟩, rfl⟩, rfl⟩
    have hmem_L : cK t₁ ∈ L_cl := by
      refine ⟨hU₀_Kbuf (hFK_U₀ (harc_fill t₁ ⟨le_rfl, ht.le⟩)), ?_⟩
      change p_ℂ ((k • c t₁ : ℍ) : ℂ) ∈ G
      dsimp only [G]
      rw [hpℂ_eq, hs₁, closedGeodesicSet_eq_image_hyperbolicAxis]
      refine ⟨geodesicLine h s₁, ⟨s₁, rfl⟩, ?_⟩
      rw [← smul_geodesicLine]; exact (hyperbolicSurfaceProj_smul g hg δ _).symm
    exact Set.disjoint_left.mp hL_disj_β hmem_L hmem_β
  have hpt1_elim : p_ℂ (cK t₁) ∈ (Set.range f ∩ G) ∩ (p_ℂ '' K_ℂ) := by
    refine ⟨⟨?_, ?_⟩, ⟨cK t₁, hct1_K, rfl⟩⟩
    · change p_ℂ ((k • c t₁ : ℍ) : ℂ) ∈ Set.range f
      rw [hpℂ_eq]; exact ⟨_, (hproj t₁).symm⟩
    · change p_ℂ ((k • c t₁ : ℍ) : ℂ) ∈ G
      dsimp only [G]
      rw [hpℂ_eq, hs₁, closedGeodesicSet_eq_image_hyperbolicAxis]
      refine ⟨geodesicLine h s₁, ⟨s₁, rfl⟩, ?_⟩
      rw [← smul_geodesicLine]; exact (hyperbolicSurfaceProj_smul g hg δ _).symm
  have hfin' : (Φ_S.finalHomeomorph '' Set.range f ∩ G).Finite := by
    rw [hcross_eq]; exact hfin.subset Set.sdiff_subset
  have hcard_lt : (Φ_S.finalHomeomorph '' Set.range f ∩ G).ncard < (Set.range f ∩ G).ncard := by
    rw [hcross_eq]
    refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun heq ↦ ?_⟩) hfin
    have : p_ℂ (cK t₁) ∈ (Set.range f ∩ G) \ (p_ℂ '' K_ℂ) := heq.symm ▸ hpt1_elim.1
    exact this.2 hpt1_elim.2
  -- Step 11: Transversality of `c'` (every crossing of `c'` lies outside compact `p_ℂ '' K_ℂ`)
  have htrans' : IsTransverseToGeodesicLifts hg γ.2 hne c' := by
    rw [isTransverseToGeodesicLifts_iff]
    intro r δ' hr
    have hp_G : hyperbolicSurfaceProj g hg (c' r) ∈ (Φ_S.finalHomeomorph '' Set.range f) ∩ G := by
      refine ⟨⟨f (Circle.exp (2 * Real.pi * r)), ⟨_, rfl⟩, (hc'_proj r).symm⟩, ?_⟩
      dsimp only [G]; rw [closedGeodesicSet_eq_image_hyperbolicAxis]
      obtain ⟨w, hwL, hweq⟩ := hr
      exact ⟨w, hwL, by rw [← hweq]; exact (hyperbolicSurfaceProj_smul g hg δ' w).symm⟩
    rw [hcross_eq] at hp_G
    have hfr_notK : f (Circle.exp (2 * Real.pi * r)) ∉ p_ℂ '' K_ℂ := by
      intro hmem
      have := hΦS_mem_pK.mpr hmem
      rw [← hc'_proj r] at this
      exact hp_G.2 this
    have hpK_comp : IsCompact (p_ℂ '' K_ℂ) := by
      have heq : p_ℂ '' K_ℂ = U_ℂ.domRestrict p_ℂ '' (Subtype.val ⁻¹' K_ℂ) := by
        ext x; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
        exact ⟨fun ⟨z, hzK, hx⟩ ↦ ⟨z, hKℂ_Uℂ hzK, hzK, hx⟩, fun ⟨z, _, hzK, hx⟩ ↦ ⟨z, hzK, hx⟩⟩
      rw [heq]
      have hpre_comp : IsCompact (Subtype.val ⁻¹' K_ℂ : Set U_ℂ) :=
        (hUℂ_open.isOpenEmbedding_subtypeVal.isCompact_preimage_iff
          (by rwa [Subtype.range_coe])).mpr hKℂ_comp
      exact hpre_comp.image hpℂ_openEmb.continuous
    have ho_r : IsOpen {s : ℝ | f (Circle.exp (2 * Real.pi * s)) ∉ p_ℂ '' K_ℂ} :=
      hpK_comp.isClosed.isOpen_compl.preimage
        (f.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id)))
    obtain ⟨η, hη, hBη⟩ := Metric.isOpen_iff.mp ho_r r hfr_notK
    have hc'_eq_nbhd : ∀ s ∈ Set.Ioo (r - η) (r + η), c' s = c s := fun s hs ↦
      hc'_eq_of_notMem s (hBη (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                                  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    have hcr_mem : c r ∈ (δ' : PSL(2, ℝ)) • L := by
      rw [← hc'_eq_nbhd r ⟨by linarith, by linarith⟩]; exact hr
    obtain ⟨ε_r, hε_r, hcr_tr⟩ := (isTransverseToGeodesicLifts_iff hg γ.2 hne c).mp htrans r δ'
      hcr_mem
    set ε' := min ε_r η
    have hIoo_sub_η : Set.Ioo (r - ε') (r + ε') ⊆ Set.Ioo (r - η) (r + η) := fun s hs ↦
      ⟨by linarith [hs.1, min_le_right ε_r η], by linarith [hs.2, min_le_right ε_r η]⟩
    have hIoo_sub_ε : Set.Ioo (r - ε') (r + ε') ⊆ Set.Ioo (r - ε_r) (r + ε_r) := fun s hs ↦
      ⟨by linarith [hs.1, min_le_left ε_r η], by linarith [hs.2, min_le_left ε_r η]⟩
    refine ⟨ε', lt_min hε_r hη, ?_⟩
    rcases hcr_tr with hmono | hanti
    · left
      intro a ha b hb hab
      dsimp only
      rw [hc'_eq_nbhd a (hIoo_sub_η ha), hc'_eq_nbhd b (hIoo_sub_η hb)]
      exact hmono (hIoo_sub_ε ha) (hIoo_sub_ε hb) hab
    · right
      intro a ha b hb hab
      dsimp only
      rw [hc'_eq_nbhd a (hIoo_sub_η ha), hc'_eq_nbhd b (hIoo_sub_η hb)]
      exact hanti (hIoo_sub_ε ha) (hIoo_sub_ε hb) hab
  exact ⟨Φ_S, c', hΦS_fix_K, hc'_proj, hc'_per, htrans', hfin', hcard_lt⟩

/-- **Iterated relative bigon elimination**: given a transversely lifted essential simple closed
curve `f` meeting `G = closedGeodesicSet hg γ` finitely many times, and a finite family of
closed geodesics (whose union is `K_fix`) disjoint from `Set.range f ∪ G`, there is an ambient
isotopy `Φ` fixing `K_fix` pointwise at all times such that `Φ.finalHomeomorph '' Set.range f`
is disjoint from `G`. -/
theorem exists_ambientIsotopy_disjoint_closedGeodesic_fixing {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t)
    (htrans : IsTransverseToGeodesicLifts hg γ.2 hne c)
    (hfin : (Set.range f ∩ closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne).Finite)
    {K_fix : Set (HyperbolicSurface g hg)} (hK_closed : IsClosed K_fix)
    (hK_geod : ∀ x ∈ K_fix, ∃ (γ' : PSL(2, ℝ)) (hγ' : γ' ∈ hyperbolicSurfaceGroup g hg)
      (hne' : γ' ≠ 1), x ∈ closedGeodesicSet hg γ' hγ' hne' ∧
        closedGeodesicSet hg γ' hγ' hne' ⊆ K_fix)
    (hK_disj_f : Disjoint K_fix (Set.range f))
    (hK_disj_G : Disjoint K_fix (closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne)) :
    ∃ (Φ : AmbientIsotopy (HyperbolicSurface g hg)) (c' : C(ℝ, ℍ)),
      (∀ (t : I) (x : HyperbolicSurface g hg), x ∈ K_fix → Φ.toContinuousMap (t, x) = x) ∧
      (∀ t : ℝ, hyperbolicSurfaceProj g hg (c' t) =
        Φ.finalHomeomorph (f (Circle.exp (2 * Real.pi * t)))) ∧
      (∀ t : ℝ, c' (t + 1) = γ • c' t) ∧
      Disjoint (Φ.finalHomeomorph '' Set.range f)
        (closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne) := by
  set G := closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne
  suffices hmain : ∀ (n : ℕ) (f₀ : C(Circle, HyperbolicSurface g hg)) (c₀ : C(ℝ, ℍ)),
      Function.Injective f₀ →
      (∀ t : ℝ, hyperbolicSurfaceProj g hg (c₀ t) = f₀ (Circle.exp (2 * Real.pi * t))) →
      (∀ t : ℝ, c₀ (t + 1) = γ • c₀ t) →
      IsTransverseToGeodesicLifts hg γ.2 hne c₀ →
      (Set.range f₀ ∩ G).Finite →
      Disjoint K_fix (Set.range f₀) →
      (Set.range f₀ ∩ G).ncard ≤ n →
      ∃ (Φ : AmbientIsotopy (HyperbolicSurface g hg)) (c' : C(ℝ, ℍ)),
        (∀ (t : I) (x : HyperbolicSurface g hg), x ∈ K_fix → Φ.toContinuousMap (t, x) = x) ∧
        (∀ t : ℝ, hyperbolicSurfaceProj g hg (c' t) =
          Φ.finalHomeomorph (f₀ (Circle.exp (2 * Real.pi * t)))) ∧
        (∀ t : ℝ, c' (t + 1) = γ • c' t) ∧
        Disjoint (Φ.finalHomeomorph '' Set.range f₀) G by
    exact hmain _ f c hf_inj hproj hper htrans hfin hK_disj_f le_rfl
  intro n
  induction n with
  | zero =>
    intro f₀ c₀ _ hproj₀ hper₀ _ hfin₀ _ hle0
    have hemp : Set.range f₀ ∩ G = ∅ :=
      (Set.ncard_eq_zero hfin₀).mp (Nat.le_zero.mp hle0)
    refine ⟨AmbientIsotopy.refl (HyperbolicSurface g hg), c₀,
      fun t x _ ↦ AmbientIsotopy.refl_apply (t, x),
      fun t ↦ by rw [AmbientIsotopy.finalHomeomorph_refl, Homeomorph.refl_apply]; exact hproj₀ t,
      hper₀, ?_⟩
    rw [AmbientIsotopy.finalHomeomorph_refl, Set.disjoint_iff_inter_eq_empty]
    simpa using hemp
  | succ m ih =>
    intro f₀ c₀ hf₀_inj hproj₀ hper₀ htrans₀ hfin₀ hK_disj₀ hle
    by_cases hne₀ : (Set.range f₀ ∩ G).Nonempty
    · have hK_disj_bigon : ∀ (δ : hyperbolicSurfaceGroup g hg) (t₁ t₂ s₁ s₂ : ℝ),
          t₁ < t₂ →
          c₀ t₁ = geodesicLine ((δ : PSL(2, ℝ)) *
            hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) s₁ →
          c₀ t₂ = geodesicLine ((δ : PSL(2, ℝ)) *
            hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) s₂ →
          (∀ t ∈ Set.Ioo t₁ t₂,
            c₀ t ∉ (δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne) →
          Disjoint K_fix (hyperbolicSurfaceProj g hg '' (UpperHalfPlane.coe ⁻¹' filledHull
            (UpperHalfPlane.coe '' (c₀ '' Set.Icc t₁ t₂ ∪
              geodesicLine ((δ : PSL(2, ℝ)) *
                hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) '' Set.uIcc s₁ s₂)))) := by
        intro δ t₁ t₂ s₁ s₂ ht hs₁ hs₂ hopen
        have hc₀_inj :=
          injective_equivariant_lift_of_injective_circleMap hg hf₀_inj hne hproj₀ hper₀
        have hopen_rg : ∀ t ∈ Set.Ioo t₁ t₂, c₀ t ∉ Set.range (geodesicLine ((δ : PSL(2, ℝ)) *
            hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne)) := fun t htI ↦ by
          rw [← smul_hyperbolicAxis_eq_range_geodesicLine]; exact hopen t htI
        obtain ⟨hJ₀, _⟩ := isJordanCurve_bigon hc₀_inj ht hs₁ hs₂ hopen_rg
        rw [Set.disjoint_left]; intro x hxK hxB
        obtain ⟨γ', hγ', hne', hxG', hG'_sub⟩ := hK_geod x hxK
        exact Set.disjoint_left.mp
          (disjoint_closedGeodesic_filledHull_bigon hg hne hproj₀ hJ₀ hγ' hne'
            (hK_disj₀.mono_left hG'_sub) (hK_disj_G.mono_left hG'_sub)) hxG' hxB
      obtain ⟨Φ₁, c₁, hΦ₁_fix, hc₁_proj, hc₁_per, htrans₁, hfin₁, hlt₁⟩ :=
        exists_ambientIsotopy_bigon_reduce_fixing hg hf₀_inj hne hproj₀ hper₀ htrans₀ hfin₀ hne₀
          hK_closed hK_disj_bigon
      let f₁ : C(Circle, HyperbolicSurface g hg) := Φ₁.final.comp f₀
      have hf₁_eq : ∀ u : Circle, f₁ u = Φ₁.finalHomeomorph (f₀ u) := fun u ↦ by
        simp [f₁, AmbientIsotopy.finalHomeomorph_apply]
      have hf₁_inj : Function.Injective f₁ := fun a b hab ↦
        hf₀_inj (Φ₁.finalHomeomorph.injective (by rwa [← hf₁_eq, ← hf₁_eq]))
      have hrg₁ : Set.range f₁ = Φ₁.finalHomeomorph '' Set.range f₀ := by
        ext x; simp only [Set.mem_range, Set.mem_image, hf₁_eq]
        exact ⟨fun ⟨u, hu⟩ ↦ ⟨f₀ u, ⟨u, rfl⟩, hu⟩, fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, hu⟩⟩
      have hK_disj₁ : Disjoint K_fix (Set.range f₁) := by
        rw [hrg₁, Set.disjoint_left]; rintro _ hxK ⟨y, hyf, rfl⟩
        have hfix : Φ₁.finalHomeomorph (Φ₁.finalHomeomorph y) = Φ₁.finalHomeomorph y := by
          rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
          exact hΦ₁_fix 1 _ hxK
        have hyx : Φ₁.finalHomeomorph y = y := Φ₁.finalHomeomorph.injective hfix
        exact Set.disjoint_left.mp hK_disj₀ hxK (hyx.symm ▸ hyf)
      have hc₁_proj' : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c₁ t) =
          f₁ (Circle.exp (2 * Real.pi * t)) := fun t ↦ (hc₁_proj t).trans (hf₁_eq _).symm
      obtain ⟨Φ₂, c₂, hΦ₂_fix, hc₂_proj, hc₂_per, hΦ₂_disj⟩ := ih f₁ c₁ hf₁_inj hc₁_proj' hc₁_per
        htrans₁ (hrg₁ ▸ hfin₁) hK_disj₁ (Nat.le_of_lt_succ (lt_of_lt_of_le (hrg₁ ▸ hlt₁) hle))
      refine ⟨Φ₁.trans Φ₂, c₂, fun t x hxK ↦ ?_, fun t ↦ ?_, hc₂_per, ?_⟩
      · rw [AmbientIsotopy.trans_apply, hΦ₁_fix t x hxK, hΦ₂_fix t x hxK]
      · rw [hc₂_proj t, hf₁_eq, AmbientIsotopy.finalHomeomorph_trans, Homeomorph.trans_apply]
      · have hcomp : (Φ₁.trans Φ₂).finalHomeomorph '' Set.range f₀ =
            Φ₂.finalHomeomorph '' Set.range f₁ := by
          rw [hrg₁, AmbientIsotopy.finalHomeomorph_trans]
          exact Set.image_comp Φ₂.finalHomeomorph Φ₁.finalHomeomorph _
        rw [hcomp]; exact hΦ₂_disj
    · rw [Set.not_nonempty_iff_eq_empty] at hne₀
      refine ⟨AmbientIsotopy.refl (HyperbolicSurface g hg), c₀,
        fun t x _ ↦ AmbientIsotopy.refl_apply (t, x),
        fun t ↦ by rw [AmbientIsotopy.finalHomeomorph_refl, Homeomorph.refl_apply]; exact hproj₀ t,
        hper₀, ?_⟩
      rw [AmbientIsotopy.finalHomeomorph_refl, Set.disjoint_iff_inter_eq_empty]
      simpa using hne₀

end BigonReduction

/-! ### Section 2: Single-Curve Geodesic Straightening -/

section SingleCurveStraightening

/-- **Single-curve geodesic straightening**: every essential simple closed curve `C` on
`HyperbolicSurface g hg` (`2 ≤ g`) is ambiently isotopic to a primitive simple closed geodesic
`closedGeodesicSet hg γ hγ hne`. -/
theorem exists_ambientIsotopy_to_closedGeodesic {g : ℕ} (hg : 2 ≤ g)
    {C : Set (HyperbolicSurface g hg)} (hC : IsEssentialSimpleClosedCurve C) :
    ∃ (γ : PSL(2, ℝ)) (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1),
      IsPrimitiveHyp g hg γ ∧
      (∀ δ ∈ hyperbolicSurfaceGroup g hg,
        δ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne ∨
        Disjoint (δ • hyperbolicAxis g hg γ hγ hne) (hyperbolicAxis g hg γ hγ hne)) ∧
      IsAmbientlyIsotopicSet C (closedGeodesicSet hg γ hγ hne) := by
  obtain ⟨φ⟩ := hC.1
  let f : C(Circle, HyperbolicSurface g hg) :=
    ⟨fun u ↦ (φ u : HyperbolicSurface g hg), continuous_subtype_val.comp φ.continuous⟩
  have hf_inj : Function.Injective f := Subtype.val_injective.comp φ.injective
  have hf_rg : Set.range f = C := by
    ext x; simp only [f, Set.mem_range, ContinuousMap.coe_mk]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (φ u).2, fun hx ↦ ⟨φ.symm ⟨x, hx⟩,
      congrArg Subtype.val (φ.apply_symm_apply ⟨x, hx⟩)⟩⟩
  obtain ⟨z₀, hz₀⟩ := hyperbolicSurfaceProj_surjective g hg (f 1)
  obtain ⟨c, γ, _, hproj, hper⟩ := exists_equivariant_lift_circleMap hg f hz₀
  have hne : (γ : PSL(2, ℝ)) ≠ 1 := by
    intro h1
    obtain ⟨x, ⟨H⟩⟩ := (nullhomotopic_circleMap_iff_deck_eq_one hg hproj hper).mpr h1
    refine hC.2 ⟨x, ⟨⟨⟨fun p ↦ H (p.1, φ.symm p.2), ?_⟩, fun y ↦ ?_, fun y ↦ ?_⟩⟩⟩
    · exact H.continuous.comp (continuous_fst.prodMk (φ.symm.continuous.comp continuous_snd))
    · change H (0, φ.symm y) = y.1
      rw [H.apply_zero]; exact congrArg Subtype.val (φ.apply_symm_apply y)
    · exact H.apply_one _
  have hprim : IsPrimitiveHyp g hg (γ : PSL(2, ℝ)) :=
    isPrimitiveHyp_of_injective_circleMap hg hf_inj hne hproj hper
  have hax_disj := axis_disjoint_of_injective_circleMap hg hf_inj hne hproj hper
  -- Step 1: Tame `f` to be transverse to all lifts of `G` with finitely many crossings
  obtain ⟨Φ₁, c₁, hc₁_proj, hc₁_per, htrans₁, hfin₁⟩ :=
    exists_ambientlyIsotopic_transverse_to_closedGeodesic hg hf_inj hne hproj hper
  let f₁ : C(Circle, HyperbolicSurface g hg) := Φ₁.final.comp f
  have hf₁_eq : ∀ u : Circle, f₁ u = Φ₁.finalHomeomorph (f u) := fun u ↦ by
    simp [f₁, AmbientIsotopy.finalHomeomorph_apply]
  have hf₁_inj : Function.Injective f₁ := fun a b hab ↦
    hf_inj (Φ₁.finalHomeomorph.injective (by rwa [← hf₁_eq, ← hf₁_eq]))
  have hrg₁ : Set.range f₁ = Φ₁.finalHomeomorph '' C := by
    rw [← hf_rg]; ext x; simp only [Set.mem_range, Set.mem_image, hf₁_eq]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨f u, ⟨u, rfl⟩, hu⟩, fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, hu⟩⟩
  have hc₁_proj' : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c₁ t) =
      f₁ (Circle.exp (2 * Real.pi * t)) := fun t ↦ (hc₁_proj t).trans (hf₁_eq _).symm
  -- Step 2: Eliminate all bigons to make the curve disjoint from `G`
  obtain ⟨Φ₂, c₂, _, hc₂_proj, hc₂_per, hdisj₂⟩ :=
    exists_ambientIsotopy_disjoint_closedGeodesic_fixing hg hf₁_inj hne hc₁_proj' hc₁_per htrans₁
      (hrg₁ ▸ hf_rg ▸ hfin₁) isClosed_empty (fun _ h ↦ False.elim h) (Set.empty_disjoint _)
      (Set.empty_disjoint _)
  let f₂ : C(Circle, HyperbolicSurface g hg) := Φ₂.final.comp f₁
  have hf₂_eq : ∀ u : Circle, f₂ u = Φ₂.finalHomeomorph (f₁ u) := fun u ↦ by
    simp [f₂, AmbientIsotopy.finalHomeomorph_apply]
  have hf₂_inj : Function.Injective f₂ := fun a b hab ↦
    hf₁_inj (Φ₂.finalHomeomorph.injective (by rwa [← hf₂_eq, ← hf₂_eq]))
  have hrg₂ : Set.range f₂ = Φ₂.finalHomeomorph '' Set.range f₁ := by
    ext x; simp only [Set.mem_range, Set.mem_image, hf₂_eq]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨f₁ u, ⟨u, rfl⟩, hu⟩, fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, hu⟩⟩
  have hc₂_proj' : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c₂ t) =
      f₂ (Circle.exp (2 * Real.pi * t)) := fun t ↦ (hc₂_proj t).trans (hf₂_eq _).symm
  -- Step 3: Push the disjoint curve onto `G` across the embedded annulus
  have hiso₃ : IsAmbientlyIsotopicSet (Set.range f₂)
      (closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne) :=
    isAmbientlyIsotopicSet_closedGeodesicSet_of_disjoint hg hf₂_inj hne hc₂_proj' hc₂_per
      (hrg₂ ▸ hdisj₂)
  have hiso₁₂ : IsAmbientlyIsotopicSet C (Set.range f₂) :=
    ⟨Φ₁.trans Φ₂, by
      rw [hrg₂, hrg₁, AmbientIsotopy.finalHomeomorph_trans]
      exact Set.image_comp Φ₂.finalHomeomorph Φ₁.finalHomeomorph C⟩
  exact ⟨(γ : PSL(2, ℝ)), γ.2, hne, hprim, hax_disj, hiso₁₂.trans hiso₃⟩

end SingleCurveStraightening

/-! ### Section 3: Closed-Geodesic Uniqueness and Disjointness -/

section GeodesicUniqueness

/-- Given an ambient isotopy `Φ` carrying `closedGeodesicSet hg γ` onto a subset `S`,
there exists a circle parametrization `f` of `S` admitting a `γ`-equivariant lift `c : C(ℝ, ℍ)`. -/
theorem exists_equivariant_lift_of_ambientIsotopy_closedGeodesic {g : ℕ} (hg : 2 ≤ g)
    {γ : PSL(2, ℝ)} (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1)
    {S : Set (HyperbolicSurface g hg)}
    (Φ : AmbientIsotopy (HyperbolicSurface g hg))
    (hΦ : Φ.finalHomeomorph '' closedGeodesicSet hg γ hγ hne = S) :
    ∃ (f : C(Circle, HyperbolicSurface g hg)) (c : C(ℝ, ℍ)),
      Set.range f = S ∧
      (∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t))) ∧
      (∀ t : ℝ, c (t + 1) = (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) • c t) := by
  let gmap : C(Circle, HyperbolicSurface g hg) := closedGeodesicMap hg γ hγ hne
  let c₀ : C(ℝ, ℍ) :=
    ⟨fun t ↦ geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)
        (t * hyperbolicTranslationLength g hg γ hγ hne),
      (isometry_geodesicLine _).continuous.comp (continuous_id.mul continuous_const)⟩
  have hc₀_proj : ∀ t : ℝ,
      hyperbolicSurfaceProj g hg (c₀ t) = gmap (Circle.exp (2 * Real.pi * t)) := fun t ↦
    (closedGeodesicMap_apply_exp hg hγ hne t).symm
  have hc₀_per : ∀ t : ℝ, c₀ (t + 1) = (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) • c₀ t :=
    fun t ↦ by
      change geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)
          ((t + 1) * hyperbolicTranslationLength g hg γ hγ hne) =
        γ • geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)
          (t * hyperbolicTranslationLength g hg γ hγ hne)
      rw [add_mul, one_mul, smul_geodesicLine_hyperbolicAxisFrame]
  let H_surf : C(I × Circle, HyperbolicSurface g hg) :=
    ⟨fun p ↦ Φ.toContinuousMap (p.1, gmap p.2),
      Φ.toContinuousMap.continuous.comp
        (continuous_fst.prodMk (gmap.continuous.comp continuous_snd))⟩
  have hz0 : hyperbolicSurfaceProj g hg (c₀ 0) = H_surf (0, 1) := by
    change hyperbolicSurfaceProj g hg (c₀ 0) = Φ.toContinuousMap (0, gmap 1)
    rw [Φ.map_zero_left]
    simpa [mul_zero] using hc₀_proj 0
  obtain ⟨Ht, γ_H, hH0, hHp, hHper⟩ := exists_equivariant_lift_homotopy hg H_surf hz0
  have hHt0 : ∀ t : ℝ, Ht (0, t) = c₀ t := fun t ↦ by
    have hcomp : hyperbolicSurfaceProj g hg ∘ (fun s ↦ Ht (0, s)) =
        hyperbolicSurfaceProj g hg ∘ c₀ := by
      ext s; simp only [Function.comp_apply, hHp, hc₀_proj]
      change Φ.toContinuousMap (0, gmap _) = _
      exact Φ.map_zero_left _
    exact congrFun ((isCoveringMap_hyperbolicSurfaceProj g hg).eq_of_comp_eq
      (Ht.continuous.comp (continuous_const.prodMk continuous_id)) c₀.continuous hcomp 0 hH0) t
  have hγ_H : γ_H = (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) := by
    have h1 : γ_H • c₀ 0 = (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) • c₀ 0 := by
      rw [← hc₀_per 0, zero_add, ← hHt0 1, ← hHt0 0, ← hHper 0 0, zero_add]
    have h2 : ((⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg)⁻¹ * γ_H) • c₀ 0 = c₀ 0 := by
      rw [mul_smul, h1, inv_smul_smul]
    have h3 : (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg)⁻¹ * γ_H = 1 :=
      (Subgroup.eq_bot_iff_forall _).mp
        (stabilizer_hyperbolicSurfaceGroup_eq_bot g hg (c₀ 0)) _ h2
    exact (inv_mul_eq_one.mp h3).symm
  let c : C(ℝ, ℍ) := ⟨fun t ↦ Ht (1, t), Ht.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let f : C(Circle, HyperbolicSurface g hg) := Φ.final.comp gmap
  have hper : ∀ t : ℝ, c (t + 1) = (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) • c t := fun t ↦ by
    simpa [c, hγ_H] using hHper 1 t
  have hrg_f : Set.range f = S := by
    rw [← hΦ]; ext x
    simp only [f, Set.mem_range, ContinuousMap.comp_apply, AmbientIsotopy.finalHomeomorph_apply,
      Set.mem_image, closedGeodesicSet_eq_range, gmap]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨closedGeodesicMap hg γ hγ hne u, ⟨u, rfl⟩, hu⟩,
      fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, hu⟩⟩
  exact ⟨f, c, hrg_f, fun t ↦ (hHp 1 t).trans (by simp [H_surf, f, AmbientIsotopy.final_apply]),
    hper⟩

/-- **Uniqueness of simple closed geodesics in an ambient isotopy class**: if two simple closed
geodesics on `HyperbolicSurface g hg` are ambiently isotopic as sets, then they are equal. -/
theorem closedGeodesicSet_eq_of_isAmbientlyIsotopicSet {g : ℕ} (hg : 2 ≤ g)
    {γ₁ γ₂ : PSL(2, ℝ)}
    (hγ₁ : γ₁ ∈ hyperbolicSurfaceGroup g hg) (hne₁ : γ₁ ≠ 1)
    (hγ₂ : γ₂ ∈ hyperbolicSurfaceGroup g hg) (hne₂ : γ₂ ≠ 1)
    (hdisj₂ : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γ₂ hγ₂ hne₂ = hyperbolicAxis g hg γ₂ hγ₂ hne₂ ∨
      Disjoint (δ • hyperbolicAxis g hg γ₂ hγ₂ hne₂) (hyperbolicAxis g hg γ₂ hγ₂ hne₂))
    (hiso : IsAmbientlyIsotopicSet (closedGeodesicSet hg γ₁ hγ₁ hne₁)
      (closedGeodesicSet hg γ₂ hγ₂ hne₂)) :
    closedGeodesicSet hg γ₁ hγ₁ hne₁ = closedGeodesicSet hg γ₂ hγ₂ hne₂ := by
  obtain ⟨Φ, hΦ⟩ := hiso
  obtain ⟨f, c, hrg_f, hproj, hper⟩ :=
    exists_equivariant_lift_of_ambientIsotopy_closedGeodesic hg hγ₁ hne₁ Φ hΦ
  set L₂ := hyperbolicAxis g hg γ₂ hγ₂ hne₂
  have hc_in_G₂ : ∀ t : ℝ,
      hyperbolicSurfaceProj g hg (c t) ∈ closedGeodesicSet hg γ₂ hγ₂ hne₂ := fun t ↦ by
    rw [hproj t, ← hrg_f]; exact ⟨_, rfl⟩
  have h0_G₂ := hc_in_G₂ 0
  rw [closedGeodesicSet_eq_image_hyperbolicAxis] at h0_G₂
  obtain ⟨w₀, hw₀, hw₀_eq⟩ := h0_G₂
  obtain ⟨δ, hδ⟩ := (hyperbolicSurfaceProj_eq_iff g hg (c 0) w₀).mp hw₀_eq.symm
  have hc0_in : c 0 ∈ (δ : PSL(2, ℝ)) • L₂ := ⟨w₀, hw₀, hδ⟩
  obtain ⟨ρ₀, hρ₀, hsep⟩ := exists_pos_dist_between_disjoint_axis_translates hg hγ₂ hne₂ hdisj₂
  -- `{t : ℝ | c t ∈ δ • L₂}` is clopen in `ℝ` and contains `0`, hence equals `Set.univ`
  have hS_open : IsOpen {t : ℝ | c t ∈ (δ : PSL(2, ℝ)) • L₂} := by
    rw [Metric.isOpen_iff]; intro t ht
    obtain ⟨ε, hε, hB⟩ := Metric.continuousAt_iff.mp c.continuous.continuousAt ρ₀ hρ₀
    refine ⟨ε, hε, fun s hs ↦ ?_⟩
    have hs_G₂ := hc_in_G₂ s
    rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hs_G₂
    obtain ⟨w, hwL, hweq⟩ := hs_G₂
    obtain ⟨δ', hδ'⟩ := (hyperbolicSurfaceProj_eq_iff g hg (c s) w).mp hweq.symm
    have hcs_δ' : c s ∈ (δ' : PSL(2, ℝ)) • L₂ := ⟨w, hwL, hδ'⟩
    rcases hdisj₂ ((δ⁻¹ * δ' : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ))
        (δ⁻¹ * δ').2 with hst | hdj
    · have heqL : (δ' : PSL(2, ℝ)) • L₂ = (δ : PSL(2, ℝ)) • L₂ := by
        calc (δ' : PSL(2, ℝ)) • L₂
            = (δ : PSL(2, ℝ)) • (((δ⁻¹ * δ' : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • L₂) := by
              rw [← mul_smul]; simp [Subgroup.coe_mul]
          _ = (δ : PSL(2, ℝ)) • L₂ := by rw [hst]
      exact heqL ▸ hcs_δ'
    · exfalso
      have hneL : (δ : PSL(2, ℝ)) • L₂ ≠ (δ' : PSL(2, ℝ)) • L₂ := fun heq ↦ by
        have h1 : (δ : PSL(2, ℝ))⁻¹ • c s ∈
            ((δ⁻¹ * δ' : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • L₂ :=
          ⟨w, hwL, by
            change ((δ⁻¹ * δ' : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • w =
              (δ : PSL(2, ℝ))⁻¹ • c s
            rw [← hδ', Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]; rfl⟩
        have h2 : (δ : PSL(2, ℝ))⁻¹ • c s ∈ L₂ := by
          obtain ⟨u, huL, hueq⟩ := heq ▸ hcs_δ'; rw [← hueq, inv_smul_smul]; exact huL
        exact Set.disjoint_left.mp hdj h1 h2
      linarith [hB hs, hsep δ δ' hneL (c t) ht (c s) hcs_δ', dist_comm (c s) (c t)]
  have hS_closed : IsClosed {t : ℝ | c t ∈ (δ : PSL(2, ℝ)) • L₂} := by
    have hL₂_cl : IsClosed ((δ : PSL(2, ℝ)) • L₂) := by
      rw [smul_hyperbolicAxis_eq_range_geodesicLine]
      exact (isometry_geodesicLine _).isClosedEmbedding.isClosed_range
    exact hL₂_cl.preimage c.continuous
  have hS_univ : {t : ℝ | c t ∈ (δ : PSL(2, ℝ)) • L₂} = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, hc0_in⟩
  have hc1_in : c 1 ∈ (δ : PSL(2, ℝ)) • L₂ := by
    change (1 : ℝ) ∈ {t : ℝ | c t ∈ (δ : PSL(2, ℝ)) • L₂}
    rw [hS_univ]; trivial
  -- Since `c 1 = γ₁ • c 0`, the conjugate `μ = δ⁻¹ * γ₁ * δ` stabilizes `L₂`
  let μ : hyperbolicSurfaceGroup g hg := δ⁻¹ * ⟨γ₁, hγ₁⟩ * δ
  have hμ_stab : (μ : PSL(2, ℝ)) • L₂ = L₂ := by
    rcases hdisj₂ (μ : PSL(2, ℝ)) μ.2 with hst | hdj
    · exact hst
    · exfalso
      have h01 : c 1 = γ₁ • c 0 := by
        simpa [zero_add, Subgroup.smul_def] using hper 0
      have h1 : (δ : PSL(2, ℝ))⁻¹ • c 1 ∈ (μ : PSL(2, ℝ)) • L₂ :=
        ⟨w₀, hw₀, by
          rw [h01, ← hδ]
          change ((δ⁻¹ * ⟨γ₁, hγ₁⟩ * δ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • w₀ =
            (δ : PSL(2, ℝ))⁻¹ • (γ₁ • ((δ : PSL(2, ℝ)) • w₀))
          simp [Subgroup.coe_mul, mul_smul]⟩
      have h2 : (δ : PSL(2, ℝ))⁻¹ • c 1 ∈ L₂ := by
        obtain ⟨u, huL, hueq⟩ := hc1_in; rw [← hueq, inv_smul_smul]; exact huL
      exact Set.disjoint_left.mp hdj h1 h2
  -- Therefore `δ • L₂ = hyperbolicAxis γ₁`!
  have hμ_ne : (μ : PSL(2, ℝ)) ≠ 1 := fun h1 ↦ hne₁ <| by
    have := congrArg (fun x : PSL(2, ℝ) ↦ (δ : PSL(2, ℝ)) * x * (δ : PSL(2, ℝ))⁻¹) h1
    simpa [μ, Subgroup.coe_mul, mul_assoc] using this
  have hax_μ : hyperbolicAxis g hg (μ : PSL(2, ℝ)) μ.2 hμ_ne = L₂ :=
    (hyperbolicAxis_eq_of_smul_eq hg μ.2 hμ_ne
      (by rwa [← hyperbolicAxis_def])).symm
  have hax_γ₁ : hyperbolicAxis g hg γ₁ hγ₁ hne₁ = (δ : PSL(2, ℝ)) • L₂ := by
    have hconj : (δ : PSL(2, ℝ)) * (μ : PSL(2, ℝ)) * (δ : PSL(2, ℝ))⁻¹ = γ₁ := by
      simp [μ, Subgroup.coe_mul, mul_assoc]
    have h1 := smul_hyperbolicAxis_eq_conj hg μ.2 hμ_ne δ.2
    rw [hax_μ] at h1
    simpa only [hconj] using h1.symm
  rw [closedGeodesicSet_eq_image_hyperbolicAxis, closedGeodesicSet_eq_image_hyperbolicAxis, hax_γ₁]
  ext x; simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨u, huL, rfl⟩, rfl⟩
    exact ⟨u, huL, (hyperbolicSurfaceProj_smul g hg δ u).symm⟩
  · rintro ⟨u, huL, rfl⟩
    exact ⟨(δ : PSL(2, ℝ)) • u, ⟨u, huL, rfl⟩, hyperbolicSurfaceProj_smul g hg δ u⟩

/-- **Disjointness of geodesic representatives**: if two disjoint subsets `C₁, C₂` are ambiently
isotopic to closed geodesics `closedGeodesicSet hg γ₁` and `closedGeodesicSet hg γ₂`, then
either those two closed geodesics are equal or they are disjoint. -/
theorem closedGeodesicSet_eq_or_disjoint_of_disjoint_curves {g : ℕ} (hg : 2 ≤ g)
    {C₁ C₂ : Set (HyperbolicSurface g hg)} (hdisj : Disjoint C₁ C₂)
    {γ₁ γ₂ : PSL(2, ℝ)}
    (hγ₁ : γ₁ ∈ hyperbolicSurfaceGroup g hg) (hne₁ : γ₁ ≠ 1)
    (hγ₂ : γ₂ ∈ hyperbolicSurfaceGroup g hg) (hne₂ : γ₂ ≠ 1)
    (hiso₁ : IsAmbientlyIsotopicSet C₁ (closedGeodesicSet hg γ₁ hγ₁ hne₁))
    (hiso₂ : IsAmbientlyIsotopicSet C₂ (closedGeodesicSet hg γ₂ hγ₂ hne₂)) :
    closedGeodesicSet hg γ₁ hγ₁ hne₁ = closedGeodesicSet hg γ₂ hγ₂ hne₂ ∨
    Disjoint (closedGeodesicSet hg γ₁ hγ₁ hne₁) (closedGeodesicSet hg γ₂ hγ₂ hne₂) := by
  obtain ⟨Φ₁, hΦ₁⟩ := hiso₁.symm
  obtain ⟨Φ₂, hΦ₂⟩ := hiso₂.symm
  obtain ⟨f₁, c₁, hrg₁, hproj₁, hper₁⟩ :=
    exists_equivariant_lift_of_ambientIsotopy_closedGeodesic hg hγ₁ hne₁ Φ₁ hΦ₁
  obtain ⟨f₂, c₂, hrg₂, hproj₂, hper₂⟩ :=
    exists_equivariant_lift_of_ambientIsotopy_closedGeodesic hg hγ₂ hne₂ Φ₂ hΦ₂
  exact closedGeodesicSet_eq_or_disjoint_of_disjoint_ranges hg (hrg₁ ▸ hrg₂ ▸ hdisj)
    (γ₁ := ⟨γ₁, hγ₁⟩) (γ₂ := ⟨γ₂, hγ₂⟩) hne₁ hne₂ hproj₁ hproj₂ hper₁ hper₂

end GeodesicUniqueness

end TopologicalSpace
