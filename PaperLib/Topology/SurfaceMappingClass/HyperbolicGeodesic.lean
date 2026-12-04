module

public import PaperLib.Topology.SurfaceMappingClass.HyperbolicPrimitive
import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# Simplicity, Disjointness, Finiteness, and Minimal Intersection of Closed Geodesics

Builds on `HyperbolicAxis`, `HyperbolicEndpoint`, `HyperbolicCover`, and `HyperbolicPrimitive` to
prove the core hyperbolic-surface curve theorems on `HyperbolicSurface g hg` (`g ≥ 2`):
1. `axis_disjoint_of_injective_circleMap` — every essential simple closed curve lifts to a deck
   element whose invariant axis is disjoint from all non-stabilizer deck translates.
2. `exists_simple_closedGeodesic_freelyHomotopic` — every essential simple closed curve is freely
   homotopic to an essential simple closed geodesic.
3. `closedGeodesicSet_eq_or_disjoint_of_disjoint_ranges` — disjoint essential simple closed curves
   have disjoint or equal closed geodesic representatives.
4. `finite_inter_closedGeodesicSet` — any two distinct closed geodesics intersect in finitely many
   points.
5. `closedGeodesic_inter_encard_le` and `geomIntersectionNum_closedGeodesicSet` — distinct simple
   closed geodesics minimize intersection across their free homotopy and ambient isotopy classes,
   so `geomIntersectionNum [G₁] [G₂] = (G₁ ∩ G₂).encard`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Axis Disjointness, Simplicity, and Disjointness Preservation -/

section SimplicityAndDisjointness

private lemma zpow_smul_hyperbolicAxis {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (n : ℤ) :
    (γ ^ n) • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add, zpow_one, mul_smul, smul_hyperbolicAxis_self, ih]
  | pred k ih =>
    have hinv : γ⁻¹ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne :=
      inv_smul_eq_iff.mpr (smul_hyperbolicAxis_self g hg γ hγ hne).symm
    rw [zpow_sub, zpow_one, mul_smul, hinv, ih]

/-- **Axis disjointness for simple closed curves**: for any injective non-null-homotopic loop
`f : C(Circle, HyperbolicSurface g hg)` lifting to a `γ`-equivariant curve `c : C(ℝ, ℍ)`, every
deck translate `δ • hyperbolicAxis g hg γ` is either equal to or disjoint from
`hyperbolicAxis g hg γ`. -/
theorem axis_disjoint_of_injective_circleMap {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t) :
    ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne =
          hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne ∨
        Disjoint (δ • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne)
          (hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne) := by
  intro δ hδ
  by_cases heq : δ • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne =
      hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne
  · exact Or.inl heq
  · right
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne_inter
    have hinter : (δ • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne ∩
        hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hne_inter
    set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
    have hsmul_ax : δ • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne =
        Set.range (geodesicLine (δ * h)) := by
      rw [hyperbolicAxis_def]
      ext z; simp only [Set.mem_smul_set, Set.mem_range]
      exact ⟨fun ⟨_, ⟨t, rfl⟩, hz⟩ ↦ ⟨t, by rw [← hz, smul_geodesicLine]⟩,
        fun ⟨t, ht⟩ ↦ ⟨geodesicLine h t, ⟨t, rfl⟩, by rw [← ht, smul_geodesicLine]⟩⟩
    have hax_ne : Set.range (geodesicLine (δ * h)) ≠ Set.range (geodesicLine h) := by
      rw [← hsmul_ax, ← hyperbolicAxis_def]; exact heq
    have hlink : EndpointsLink
        (onePointCayleyEquiv ((δ * h) • ((0 : ℝ) : OnePoint ℝ)))
        (onePointCayleyEquiv ((δ * h) • (∞ : OnePoint ℝ)))
        (onePointCayleyEquiv (h • ((0 : ℝ) : OnePoint ℝ)))
        (onePointCayleyEquiv (h • (∞ : OnePoint ℝ))) :=
      (geodesicLine_inter_nonempty_iff_endpointsLink hax_ne).mp
        (by rw [← hsmul_ax, ← hyperbolicAxis_def]; exact hinter)
    let c' : C(ℝ, ℍ) := ⟨fun t ↦ δ • c t, (continuous_const_smul δ).comp c.continuous⟩
    have hc'_closed : IsClosed (Set.range c') := by
      have hrg : Set.range c' = (Homeomorph.smul δ) '' Set.range c := by
        ext z; simp only [Set.mem_range, Set.mem_image, Homeomorph.smul_apply, c',
          ContinuousMap.coe_mk]
        exact ⟨fun ⟨t, ht⟩ ↦ ⟨c t, ⟨t, rfl⟩, ht⟩, fun ⟨_, ⟨t, rfl⟩, ht⟩ ↦ ⟨t, ht⟩⟩
      rw [hrg]
      exact (Homeomorph.smul δ).isClosed_image.mpr (isClosed_range_of_equivariant hg hne hper)
    have hc'_end : closure (cayleyEmbed '' Set.range c') ∩ Metric.sphere (0 : ℂ) 1 =
        {(onePointCayleyEquiv ((δ * h) • ((0 : ℝ) : OnePoint ℝ)) : ℂ),
         (onePointCayleyEquiv ((δ * h) • (∞ : OnePoint ℝ)) : ℂ)} := by
      obtain ⟨M, hM0, hM⟩ := exists_bounded_dist_geodesicLine_of_equivariant hg hne hper
      set ℓ := hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne
      have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg (γ : PSL(2, ℝ)) γ.2 hne
      have hMδ : ∀ t : ℝ, dist (c' t) (geodesicLine (δ * h) (t * ℓ)) ≤ M := fun t ↦ by
        change dist (δ • c t) (geodesicLine (δ * h) (t * ℓ)) ≤ M
        rw [← smul_geodesicLine, dist_smul]; exact hM t
      have hM' : ∀ R : ℝ, dist (c' (R / ℓ)) (geodesicLine (δ * h) R) ≤ M := fun R ↦ by
        simpa [div_mul_cancel₀ R hℓ.ne'] using hMδ (R / ℓ)
      exact closure_cayleyEmbed_inter_sphere_of_bounded_dist hM0
        (fun _ ⟨t, ht⟩ ↦ ⟨t * ℓ, ht ▸ hMδ t⟩)
        (fun R ↦ ⟨c' (R / ℓ), ⟨R / ℓ, rfl⟩, R, le_rfl, hM' R⟩)
        (fun R ↦ ⟨c' (R / ℓ), ⟨R / ℓ, rfl⟩, R, le_rfl, hM' R⟩)
    obtain ⟨z, hz1, hz2⟩ := nonempty_inter_of_endpointsLink_of_isClosed hc'_closed
      (isClosed_range_of_equivariant hg hne hper) (isConnected_range c'.continuous)
      (isConnected_range c.continuous) hlink hc'_end
      (closure_cayleyEmbed_range_equivariant_inter_sphere hg hne hper)
    have hinter_c :
        ((⟨δ, hδ⟩ : hyperbolicSurfaceGroup g hg) • Set.range c ∩ Set.range c).Nonempty := by
      obtain ⟨t, rfl⟩ := hz1
      exact ⟨c' t, ⟨c t, ⟨t, rfl⟩, rfl⟩, hz2⟩
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
      (mem_zpowers_of_smul_range_inter_nonempty hg hf_inj hproj hper hinter_c)
    have hm' : (γ : PSL(2, ℝ)) ^ m = δ := hm
    exact heq (hm' ▸ zpow_smul_hyperbolicAxis hg γ.2 hne m)

/-- **Existence of simple closed geodesic representative**: every essential simple closed curve
`C ⊆ HyperbolicSurface g hg` is freely homotopic to an essential simple closed geodesic
`closedGeodesicSet hg γ hγ hne` with primitive deck element `γ`. -/
theorem exists_simple_closedGeodesic_freelyHomotopic {g : ℕ} (hg : 2 ≤ g)
    {C : Set (HyperbolicSurface g hg)} (hC : IsEssentialSimpleClosedCurve C) :
    ∃ (γ : PSL(2, ℝ)) (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1),
      IsPrimitiveHyp g hg γ ∧
      IsEssentialSimpleClosedCurve (closedGeodesicSet hg γ hγ hne) ∧
      ∃ (φ : Circle ≃ₜ C),
        (⟨fun u ↦ (φ u : HyperbolicSurface g hg),
          continuous_subtype_val.comp φ.continuous⟩ : C(Circle, HyperbolicSurface g hg)).Homotopic
          (closedGeodesicMap hg γ hγ hne) := by
  obtain ⟨φ⟩ := hC.1
  let f : C(Circle, HyperbolicSurface g hg) :=
    ⟨fun u ↦ (φ u : HyperbolicSurface g hg), continuous_subtype_val.comp φ.continuous⟩
  have hf_inj : Function.Injective f := Subtype.val_injective.comp φ.injective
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
  have hprim := isPrimitiveHyp_of_injective_circleMap hg hf_inj hne hproj hper
  have hdisj := axis_disjoint_of_injective_circleMap hg hf_inj hne hproj hper
  exact ⟨(γ : PSL(2, ℝ)), γ.2, hne, hprim,
    isEssentialSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint hg γ.2 hne hprim hdisj,
    φ, homotopic_closedGeodesicMap_of_equivariant_lift hg hne hproj hper⟩

/-- **Disjointness preservation**: if two continuous loops `f₁, f₂ : C(Circle, S)` with disjoint
ranges lift with nontrivial deck elements `γ₁, γ₂`, then their closed geodesics
`closedGeodesicSet γ₁` and `closedGeodesicSet γ₂` are either equal or disjoint. -/
theorem closedGeodesicSet_eq_or_disjoint_of_disjoint_ranges {g : ℕ} (hg : 2 ≤ g)
    {f₁ f₂ : C(Circle, HyperbolicSurface g hg)}
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    {c₁ c₂ : C(ℝ, ℍ)} {γ₁ γ₂ : hyperbolicSurfaceGroup g hg}
    (hne₁ : (γ₁ : PSL(2, ℝ)) ≠ 1) (hne₂ : (γ₂ : PSL(2, ℝ)) ≠ 1)
    (hproj₁ : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c₁ t) = f₁ (Circle.exp (2 * Real.pi * t)))
    (hproj₂ : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c₂ t) = f₂ (Circle.exp (2 * Real.pi * t)))
    (hper₁ : ∀ t : ℝ, c₁ (t + 1) = γ₁ • c₁ t)
    (hper₂ : ∀ t : ℝ, c₂ (t + 1) = γ₂ • c₂ t) :
    closedGeodesicSet hg (γ₁ : PSL(2, ℝ)) γ₁.2 hne₁ =
        closedGeodesicSet hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂ ∨
      Disjoint (closedGeodesicSet hg (γ₁ : PSL(2, ℝ)) γ₁.2 hne₁)
        (closedGeodesicSet hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂) := by
  by_cases heq : closedGeodesicSet hg (γ₁ : PSL(2, ℝ)) γ₁.2 hne₁ =
      closedGeodesicSet hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂
  · exact Or.inl heq
  · right
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne_inter
    obtain ⟨x, hx₁, hx₂⟩ := Set.nonempty_iff_ne_empty.mpr hne_inter
    rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hx₁ hx₂
    obtain ⟨z₁, hz₁, rfl⟩ := hx₁
    obtain ⟨z₂, hz₂, hz2eq⟩ := hx₂
    obtain ⟨δ, hδ⟩ := (hyperbolicSurfaceProj_eq_iff g hg z₁ z₂).mp hz2eq.symm
    set h₁ := hyperbolicAxisFrame g hg (γ₁ : PSL(2, ℝ)) γ₁.2 hne₁
    set h₂ := hyperbolicAxisFrame g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂
    have hsmul_ax : (δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂ =
        Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h₂)) := by
      rw [hyperbolicAxis_def]
      ext z; simp only [Set.mem_smul_set, Set.mem_range]
      exact ⟨fun ⟨_, ⟨t, rfl⟩, hz⟩ ↦ ⟨t, by rw [← hz, smul_geodesicLine]⟩,
        fun ⟨t, ht⟩ ↦ ⟨geodesicLine h₂ t, ⟨t, rfl⟩, by rw [← ht, smul_geodesicLine]⟩⟩
    have hax_ne : Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h₂)) ≠
        Set.range (geodesicLine h₁) := by
      intro hsame
      apply heq
      rw [closedGeodesicSet_eq_image_hyperbolicAxis, closedGeodesicSet_eq_image_hyperbolicAxis,
        hyperbolicAxis_def, ← hsame, ← hsmul_ax]
      ext y; simp only [Set.mem_image, Set.mem_smul_set]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, by rw [← Subgroup.smul_def, hyperbolicSurfaceProj_smul]⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(δ : PSL(2, ℝ)) • w, ⟨w, hw, rfl⟩,
          by rw [← Subgroup.smul_def, hyperbolicSurfaceProj_smul]⟩
    have hlink : EndpointsLink
        (onePointCayleyEquiv (((δ : PSL(2, ℝ)) * h₂) • ((0 : ℝ) : OnePoint ℝ)))
        (onePointCayleyEquiv (((δ : PSL(2, ℝ)) * h₂) • (∞ : OnePoint ℝ)))
        (onePointCayleyEquiv (h₁ • ((0 : ℝ) : OnePoint ℝ)))
        (onePointCayleyEquiv (h₁ • (∞ : OnePoint ℝ))) :=
      (geodesicLine_inter_nonempty_iff_endpointsLink hax_ne).mp
        ⟨z₁, hsmul_ax ▸ ⟨z₂, hz₂, hδ⟩, by rw [← hyperbolicAxis_def]; exact hz₁⟩
    let c₂' : C(ℝ, ℍ) := ⟨fun t ↦ δ • c₂ t, (continuous_const_smul δ).comp c₂.continuous⟩
    have hc₂'_closed : IsClosed (Set.range c₂') := by
      have hrg : Set.range c₂' = (Homeomorph.smul (δ : PSL(2, ℝ))) '' Set.range c₂ := by
        ext z; simp only [Set.mem_range, Set.mem_image, Homeomorph.smul_apply, c₂',
          ContinuousMap.coe_mk]
        exact ⟨fun ⟨t, ht⟩ ↦ ⟨c₂ t, ⟨t, rfl⟩, ht⟩, fun ⟨_, ⟨t, rfl⟩, ht⟩ ↦ ⟨t, ht⟩⟩
      rw [hrg]
      exact (Homeomorph.smul (δ : PSL(2, ℝ))).isClosed_image.mpr
        (isClosed_range_of_equivariant hg hne₂ hper₂)
    have hc₂'_end : closure (cayleyEmbed '' Set.range c₂') ∩ Metric.sphere (0 : ℂ) 1 =
        {(onePointCayleyEquiv (((δ : PSL(2, ℝ)) * h₂) • ((0 : ℝ) : OnePoint ℝ)) : ℂ),
         (onePointCayleyEquiv (((δ : PSL(2, ℝ)) * h₂) • (∞ : OnePoint ℝ)) : ℂ)} := by
      obtain ⟨M, hM0, hM⟩ := exists_bounded_dist_geodesicLine_of_equivariant hg hne₂ hper₂
      set ℓ₂ := hyperbolicTranslationLength g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂
      have hℓ₂ : 0 < ℓ₂ := hyperbolicTranslationLength_pos g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂
      have hMδ : ∀ t : ℝ, dist (c₂' t) (geodesicLine ((δ : PSL(2, ℝ)) * h₂) (t * ℓ₂)) ≤ M :=
        fun t ↦ by
          change dist ((δ : PSL(2, ℝ)) • c₂ t) (geodesicLine ((δ : PSL(2, ℝ)) * h₂) (t * ℓ₂)) ≤ M
          rw [← smul_geodesicLine, dist_smul]; exact hM t
      have hM' : ∀ R : ℝ, dist (c₂' (R / ℓ₂)) (geodesicLine ((δ : PSL(2, ℝ)) * h₂) R) ≤ M :=
        fun R ↦ by simpa [div_mul_cancel₀ R hℓ₂.ne'] using hMδ (R / ℓ₂)
      exact closure_cayleyEmbed_inter_sphere_of_bounded_dist hM0
        (fun _ ⟨t, ht⟩ ↦ ⟨t * ℓ₂, ht ▸ hMδ t⟩)
        (fun R ↦ ⟨c₂' (R / ℓ₂), ⟨R / ℓ₂, rfl⟩, R, le_rfl, hM' R⟩)
        (fun R ↦ ⟨c₂' (R / ℓ₂), ⟨R / ℓ₂, rfl⟩, R, le_rfl, hM' R⟩)
    obtain ⟨w, ⟨t₂, rfl⟩, ⟨t₁, ht₁⟩⟩ := nonempty_inter_of_endpointsLink_of_isClosed hc₂'_closed
      (isClosed_range_of_equivariant hg hne₁ hper₁) (isConnected_range c₂'.continuous)
      (isConnected_range c₁.continuous) hlink hc₂'_end
      (closure_cayleyEmbed_range_equivariant_inter_sphere hg hne₁ hper₁)
    have hpt : f₁ (Circle.exp (2 * Real.pi * t₁)) = f₂ (Circle.exp (2 * Real.pi * t₂)) := by
      rw [← hproj₁ t₁, ← hproj₂ t₂, ht₁]
      exact hyperbolicSurfaceProj_smul g hg δ (c₂ t₂)
    exact Set.disjoint_left.mp hdisj ⟨Circle.exp (2 * Real.pi * t₁), rfl⟩
      ⟨Circle.exp (2 * Real.pi * t₂), hpt.symm⟩

end SimplicityAndDisjointness

/-! ### Section 2: Intersection Finiteness and Minimal Geometric Intersection -/

section MinimalIntersection

/-- **Finiteness of intersection**: any two distinct closed geodesics on `HyperbolicSurface g hg`
intersect in finitely many points. -/
theorem finite_inter_closedGeodesicSet {g : ℕ} (hg : 2 ≤ g) {γ₁ γ₂ : PSL(2, ℝ)}
    (hγ₁ : γ₁ ∈ hyperbolicSurfaceGroup g hg) (hne₁ : γ₁ ≠ 1)
    (hγ₂ : γ₂ ∈ hyperbolicSurfaceGroup g hg) (hne₂ : γ₂ ≠ 1)
    (hneG : closedGeodesicSet hg γ₁ hγ₁ hne₁ ≠ closedGeodesicSet hg γ₂ hγ₂ hne₂) :
    (closedGeodesicSet hg γ₁ hγ₁ hne₁ ∩ closedGeodesicSet hg γ₂ hγ₂ hne₂).Finite := by
  set h₁ := hyperbolicAxisFrame g hg γ₁ hγ₁ hne₁
  set ℓ₁ := hyperbolicTranslationLength g hg γ₁ hγ₁ hne₁
  have hℓ₁ : 0 < ℓ₁ := hyperbolicTranslationLength_pos g hg γ₁ hγ₁ hne₁
  set h₂ := hyperbolicAxisFrame g hg γ₂ hγ₂ hne₂
  set ℓ₂ := hyperbolicTranslationLength g hg γ₂ hγ₂ hne₂
  have hℓ₂ : 0 < ℓ₂ := hyperbolicTranslationLength_pos g hg γ₂ hγ₂ hne₂
  let K₁ : Set ℍ := geodesicLine h₁ '' Set.Icc 0 ℓ₁
  let K₂ : Set ℍ := geodesicLine h₂ '' Set.Icc 0 ℓ₂
  have hK₁ : IsCompact K₁ := isCompact_Icc.image (isometry_geodesicLine h₁).continuous
  have hK₂ : IsCompact K₂ := isCompact_Icc.image (isometry_geodesicLine h₂).continuous
  let F : Set (hyperbolicSurfaceGroup g hg) := {δ | (δ • K₂ ∩ K₁).Nonempty}
  have hF_fin : F.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK₂ hK₁
  have hsub : closedGeodesicSet hg γ₁ hγ₁ hne₁ ∩ closedGeodesicSet hg γ₂ hγ₂ hne₂ ⊆
      hyperbolicSurfaceProj g hg '' (⋃ δ ∈ F, (K₁ ∩ δ • K₂)) := by
    intro x ⟨hx₁, hx₂⟩
    rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hx₁ hx₂
    obtain ⟨_, ⟨s₁, rfl⟩, rfl⟩ := hx₁
    obtain ⟨_, ⟨s₂, rfl⟩, hs₂⟩ := hx₂
    set n₁ : ℤ := ⌊s₁ / ℓ₁⌋; set u₁ : ℝ := s₁ - (n₁ : ℝ) * ℓ₁
    set n₂ : ℤ := ⌊s₂ / ℓ₂⌋; set u₂ : ℝ := s₂ - (n₂ : ℝ) * ℓ₂
    have hu₁ : u₁ ∈ Set.Icc 0 ℓ₁ := by
      have h1 : (n₁ : ℝ) * ℓ₁ ≤ s₁ := (le_div_iff₀ hℓ₁).mp (Int.floor_le (s₁ / ℓ₁))
      have h2 : s₁ < ((n₁ : ℝ) + 1) * ℓ₁ := (div_lt_iff₀ hℓ₁).mp (Int.lt_floor_add_one (s₁ / ℓ₁))
      exact ⟨by linarith, by linarith⟩
    have hu₂ : u₂ ∈ Set.Icc 0 ℓ₂ := by
      have h1 : (n₂ : ℝ) * ℓ₂ ≤ s₂ := (le_div_iff₀ hℓ₂).mp (Int.floor_le (s₂ / ℓ₂))
      have h2 : s₂ < ((n₂ : ℝ) + 1) * ℓ₂ := (div_lt_iff₀ hℓ₂).mp (Int.lt_floor_add_one (s₂ / ℓ₂))
      exact ⟨by linarith, by linarith⟩
    have hp₁ : hyperbolicSurfaceProj g hg (geodesicLine h₁ u₁) =
        hyperbolicSurfaceProj g hg (geodesicLine h₁ s₁) := by
      have hs : geodesicLine h₁ s₁ = (γ₁ ^ n₁) • geodesicLine h₁ u₁ := by
        rw [zpow_smul_geodesicLine_hyperbolicAxisFrame hg hγ₁ hne₁ n₁ u₁]
        congr 1; dsimp [u₁]; ring
      rw [hs]; exact (hyperbolicSurfaceProj_smul g hg (⟨γ₁, hγ₁⟩ ^ n₁) _).symm
    have hp₂ : hyperbolicSurfaceProj g hg (geodesicLine h₂ u₂) =
        hyperbolicSurfaceProj g hg (geodesicLine h₁ u₁) := by
      have hs : geodesicLine h₂ s₂ = (γ₂ ^ n₂) • geodesicLine h₂ u₂ := by
        rw [zpow_smul_geodesicLine_hyperbolicAxisFrame hg hγ₂ hne₂ n₂ u₂]
        congr 1; dsimp [u₂]; ring
      rw [hp₁, ← hs₂, hs]; exact (hyperbolicSurfaceProj_smul g hg (⟨γ₂, hγ₂⟩ ^ n₂) _).symm
    obtain ⟨δ, hδ⟩ := (hyperbolicSurfaceProj_eq_iff g hg (geodesicLine h₁ u₁)
      (geodesicLine h₂ u₂)).mp hp₂.symm
    refine ⟨geodesicLine h₁ u₁, Set.mem_biUnion
      ⟨geodesicLine h₁ u₁, ⟨geodesicLine h₂ u₂, ⟨u₂, hu₂, rfl⟩, hδ⟩, ⟨u₁, hu₁, rfl⟩⟩
      ⟨⟨u₁, hu₁, rfl⟩, ⟨geodesicLine h₂ u₂, ⟨u₂, hu₂, rfl⟩, hδ⟩⟩, hp₁⟩
  refine (Set.Finite.image (hyperbolicSurfaceProj g hg) (hF_fin.biUnion fun δ _ ↦ ?_)).subset hsub
  have hax_ne : Set.range (geodesicLine h₁) ≠
      Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h₂)) := by
    intro hsame
    apply hneG
    rw [closedGeodesicSet_eq_image_hyperbolicAxis, closedGeodesicSet_eq_image_hyperbolicAxis,
      hyperbolicAxis_def, hyperbolicAxis_def, hsame]
    ext y; simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      rw [← smul_geodesicLine]
      exact ⟨geodesicLine h₂ t, ⟨t, rfl⟩, (hyperbolicSurfaceProj_smul g hg δ _).symm⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨geodesicLine ((δ : PSL(2, ℝ)) * h₂) t, ⟨t, rfl⟩, by
        rw [← smul_geodesicLine]; exact hyperbolicSurfaceProj_smul g hg δ _⟩
  have hsub_ax : K₁ ∩ δ • K₂ ⊆
      Set.range (geodesicLine h₁) ∩ Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h₂)) := by
    rintro z ⟨⟨u₁, _, rfl⟩, ⟨_, ⟨u₂, _, rfl⟩, hδ⟩⟩
    exact ⟨⟨u₁, rfl⟩, ⟨u₂, by rw [← smul_geodesicLine]; exact hδ⟩⟩
  exact (geodesicLine_inter_subsingleton hax_ne).finite.subset hsub_ax

/-- **Minimal intersection of simple closed geodesics**: if `G₁, G₂` are distinct simple closed
geodesics associated to `γ₁, γ₂`, and `f₁, f₂ : C(Circle, S)` are any injective continuous loops
lifting with the same deck elements `γ₁, γ₂`, then
`(G₁ ∩ G₂).encard ≤ (Set.range f₁ ∩ Set.range f₂).encard`. -/
theorem closedGeodesic_inter_encard_le {g : ℕ} (hg : 2 ≤ g)
    {γ₁ γ₂ : hyperbolicSurfaceGroup g hg}
    (hne₁ : (γ₁ : PSL(2, ℝ)) ≠ 1) (hne₂ : (γ₂ : PSL(2, ℝ)) ≠ 1)
    (hneG : closedGeodesicSet hg (γ₁ : PSL(2, ℝ)) γ₁.2 hne₁ ≠
      closedGeodesicSet hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂)
    {f₁ f₂ : C(Circle, HyperbolicSurface g hg)}
    (hf₁_inj : Function.Injective f₁) (hf₂_inj : Function.Injective f₂)
    {c₁ c₂ : C(ℝ, ℍ)}
    (hproj₁ : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c₁ t) = f₁ (Circle.exp (2 * Real.pi * t)))
    (hproj₂ : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c₂ t) = f₂ (Circle.exp (2 * Real.pi * t)))
    (hper₁ : ∀ t : ℝ, c₁ (t + 1) = γ₁ • c₁ t)
    (hper₂ : ∀ t : ℝ, c₂ (t + 1) = γ₂ • c₂ t) :
    (closedGeodesicSet hg (γ₁ : PSL(2, ℝ)) γ₁.2 hne₁ ∩
        closedGeodesicSet hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂).encard ≤
      (Set.range f₁ ∩ Set.range f₂).encard := by
  set G₁ := closedGeodesicSet hg (γ₁ : PSL(2, ℝ)) γ₁.2 hne₁
  set G₂ := closedGeodesicSet hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂
  set h₁ := hyperbolicAxisFrame g hg (γ₁ : PSL(2, ℝ)) γ₁.2 hne₁
  set h₂ := hyperbolicAxisFrame g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂
  have hex : ∀ x : ↥(G₁ ∩ G₂), ∃ (z : ℍ) (δ : hyperbolicSurfaceGroup g hg) (w : ℍ),
      hyperbolicSurfaceProj g hg z = x.1 ∧
      z ∈ hyperbolicAxis g hg (γ₁ : PSL(2, ℝ)) γ₁.2 hne₁ ∧
      z ∈ (δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂ ∧
      w ∈ Set.range c₁ ∧ w ∈ (δ : PSL(2, ℝ)) • Set.range c₂ := by
    rintro ⟨x, hx₁, hx₂⟩
    dsimp only [G₁, G₂] at hx₁ hx₂
    rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hx₁ hx₂
    obtain ⟨z, hz₁, rfl⟩ := hx₁
    obtain ⟨z₂, hz₂, hz₂eq⟩ := hx₂
    obtain ⟨δ, hδ⟩ := (hyperbolicSurfaceProj_eq_iff g hg z z₂).mp hz₂eq.symm
    have hsmul_ax : (δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂ =
        Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h₂)) := by
      rw [hyperbolicAxis_def]
      ext u; simp only [Set.mem_smul_set, Set.mem_range]
      exact ⟨fun ⟨_, ⟨t, rfl⟩, hu⟩ ↦ ⟨t, by rw [← hu, smul_geodesicLine]⟩,
        fun ⟨t, ht⟩ ↦ ⟨geodesicLine h₂ t, ⟨t, rfl⟩, by rw [← ht, smul_geodesicLine]⟩⟩
    have hax_ne : Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h₂)) ≠
        Set.range (geodesicLine h₁) := by
      intro hsame
      apply hneG
      dsimp only [G₁, G₂]
      rw [closedGeodesicSet_eq_image_hyperbolicAxis, closedGeodesicSet_eq_image_hyperbolicAxis,
        hyperbolicAxis_def, ← hsame, ← hsmul_ax]
      ext y; simp only [Set.mem_image, Set.mem_smul_set]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, hu, by rw [← Subgroup.smul_def, hyperbolicSurfaceProj_smul]⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(δ : PSL(2, ℝ)) • u, ⟨u, hu, rfl⟩,
          by rw [← Subgroup.smul_def, hyperbolicSurfaceProj_smul]⟩
    have hlink : EndpointsLink
        (onePointCayleyEquiv (((δ : PSL(2, ℝ)) * h₂) • ((0 : ℝ) : OnePoint ℝ)))
        (onePointCayleyEquiv (((δ : PSL(2, ℝ)) * h₂) • (∞ : OnePoint ℝ)))
        (onePointCayleyEquiv (h₁ • ((0 : ℝ) : OnePoint ℝ)))
        (onePointCayleyEquiv (h₁ • (∞ : OnePoint ℝ))) :=
      (geodesicLine_inter_nonempty_iff_endpointsLink hax_ne).mp
        ⟨z, hsmul_ax ▸ ⟨z₂, hz₂, hδ⟩, by rw [← hyperbolicAxis_def]; exact hz₁⟩
    let c₂' : C(ℝ, ℍ) := ⟨fun t ↦ δ • c₂ t, (continuous_const_smul δ).comp c₂.continuous⟩
    have hc₂'_rg : Set.range c₂' = (δ : PSL(2, ℝ)) • Set.range c₂ := by
      ext u; simp only [Set.mem_range, Set.mem_smul_set, c₂', ContinuousMap.coe_mk]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨c₂ t, ⟨t, rfl⟩, ht⟩, fun ⟨_, ⟨t, rfl⟩, ht⟩ ↦ ⟨t, ht⟩⟩
    have hc₂'_closed : IsClosed (Set.range c₂') := by
      have hrg : Set.range c₂' = (Homeomorph.smul (δ : PSL(2, ℝ))) '' Set.range c₂ := by
        ext u; simp only [Set.mem_range, Set.mem_image, Homeomorph.smul_apply, c₂',
          ContinuousMap.coe_mk]
        exact ⟨fun ⟨t, ht⟩ ↦ ⟨c₂ t, ⟨t, rfl⟩, ht⟩, fun ⟨_, ⟨t, rfl⟩, ht⟩ ↦ ⟨t, ht⟩⟩
      rw [hrg]
      exact (Homeomorph.smul (δ : PSL(2, ℝ))).isClosed_image.mpr
        (isClosed_range_of_equivariant hg hne₂ hper₂)
    have hc₂'_end : closure (cayleyEmbed '' Set.range c₂') ∩ Metric.sphere (0 : ℂ) 1 =
        {(onePointCayleyEquiv (((δ : PSL(2, ℝ)) * h₂) • ((0 : ℝ) : OnePoint ℝ)) : ℂ),
         (onePointCayleyEquiv (((δ : PSL(2, ℝ)) * h₂) • (∞ : OnePoint ℝ)) : ℂ)} := by
      obtain ⟨M, hM0, hM⟩ := exists_bounded_dist_geodesicLine_of_equivariant hg hne₂ hper₂
      set ℓ₂ := hyperbolicTranslationLength g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂
      have hℓ₂ : 0 < ℓ₂ := hyperbolicTranslationLength_pos g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂
      have hMδ : ∀ t : ℝ, dist (c₂' t) (geodesicLine ((δ : PSL(2, ℝ)) * h₂) (t * ℓ₂)) ≤ M :=
        fun t ↦ by
          change dist ((δ : PSL(2, ℝ)) • c₂ t) (geodesicLine ((δ : PSL(2, ℝ)) * h₂) (t * ℓ₂)) ≤ M
          rw [← smul_geodesicLine, dist_smul]; exact hM t
      have hM' : ∀ R : ℝ, dist (c₂' (R / ℓ₂)) (geodesicLine ((δ : PSL(2, ℝ)) * h₂) R) ≤ M :=
        fun R ↦ by simpa [div_mul_cancel₀ R hℓ₂.ne'] using hMδ (R / ℓ₂)
      exact closure_cayleyEmbed_inter_sphere_of_bounded_dist hM0
        (fun _ ⟨t, ht⟩ ↦ ⟨t * ℓ₂, ht ▸ hMδ t⟩)
        (fun R ↦ ⟨c₂' (R / ℓ₂), ⟨R / ℓ₂, rfl⟩, R, le_rfl, hM' R⟩)
        (fun R ↦ ⟨c₂' (R / ℓ₂), ⟨R / ℓ₂, rfl⟩, R, le_rfl, hM' R⟩)
    obtain ⟨w, hw₂', hw₁⟩ := nonempty_inter_of_endpointsLink_of_isClosed hc₂'_closed
      (isClosed_range_of_equivariant hg hne₁ hper₁) (isConnected_range c₂'.continuous)
      (isConnected_range c₁.continuous) hlink hc₂'_end
      (closure_cayleyEmbed_range_equivariant_inter_sphere hg hne₁ hper₁)
    exact ⟨z, δ, w, rfl, hz₁, ⟨z₂, hz₂, hδ⟩, hw₁, hc₂'_rg ▸ hw₂'⟩
  choose zf δf wf hz_proj hz_ax₁ hz_ax₂ hw_c₁ hw_c₂ using hex
  let Ψ : ↥(G₁ ∩ G₂) → ↥(Set.range f₁ ∩ Set.range f₂) := fun x ↦
    ⟨hyperbolicSurfaceProj g hg (wf x), by
      obtain ⟨t₁, ht₁⟩ := hw_c₁ x
      obtain ⟨_, ⟨t₂, rfl⟩, ht₂⟩ := hw_c₂ x
      have ht₂' : (δf x) • c₂ t₂ = wf x := ht₂
      refine ⟨⟨Circle.exp (2 * Real.pi * t₁), by rw [← hproj₁ t₁, ht₁]⟩,
        ⟨Circle.exp (2 * Real.pi * t₂), ?_⟩⟩
      rw [← hproj₂ t₂, ← hyperbolicSurfaceProj_smul g hg (δf x) (c₂ t₂)]
      exact congrArg (hyperbolicSurfaceProj g hg) ht₂'⟩
  have hΨ_inj : Function.Injective Ψ := by
    intro x₁ x₂ hΨ
    have hp : hyperbolicSurfaceProj g hg (wf x₁) = hyperbolicSurfaceProj g hg (wf x₂) :=
      congrArg Subtype.val hΨ
    obtain ⟨η, hη⟩ := (hyperbolicSurfaceProj_eq_iff g hg (wf x₂) (wf x₁)).mp hp.symm
    have hη_z1 : (η : PSL(2, ℝ)) ∈ Subgroup.zpowers (γ₁ : PSL(2, ℝ)) :=
      mem_zpowers_of_smul_range_inter_nonempty hg hf₁_inj hproj₁ hper₁
        ⟨wf x₂, ⟨wf x₁, hw_c₁ x₁, hη⟩, hw_c₁ x₂⟩
    have hη_ax₁ : (η : PSL(2, ℝ)) • hyperbolicAxis g hg (γ₁ : PSL(2, ℝ)) γ₁.2 hne₁ =
        hyperbolicAxis g hg (γ₁ : PSL(2, ℝ)) γ₁.2 hne₁ := by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hη_z1
      exact hm ▸ zpow_smul_hyperbolicAxis hg γ₁.2 hne₁ m
    obtain ⟨u₁, hu₁, hu₁eq⟩ := hw_c₂ x₁
    obtain ⟨u₂, hu₂, hu₂eq⟩ := hw_c₂ x₂
    have hu₁' : (δf x₁ : PSL(2, ℝ)) • u₁ = wf x₁ := hu₁eq
    have hu₂' : (δf x₂ : PSL(2, ℝ)) • u₂ = wf x₂ := hu₂eq
    have hη' : (η : PSL(2, ℝ)) • wf x₁ = wf x₂ := hη
    have hconj_inter : (((δf x₂)⁻¹ * η * δf x₁) • Set.range c₂ ∩ Set.range c₂).Nonempty := by
      refine ⟨u₂, ⟨u₁, hu₁, ?_⟩, hu₂⟩
      change (((δf x₂)⁻¹ * η * δf x₁ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • u₁ = u₂
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
      rw [hu₁', hη', ← hu₂', inv_smul_smul]
    have hconj_z2 : (((δf x₂)⁻¹ * η * δf x₁ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) ∈
        Subgroup.zpowers (γ₂ : PSL(2, ℝ)) :=
      mem_zpowers_of_smul_range_inter_nonempty hg hf₂_inj hproj₂ hper₂ hconj_inter
    have hconj_ax₂ : (((δf x₂)⁻¹ * η * δf x₁ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) •
        hyperbolicAxis g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂ =
        hyperbolicAxis g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂ := by
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hconj_z2
      exact hn ▸ zpow_smul_hyperbolicAxis hg γ₂.2 hne₂ n
    have hη_ax₂ : (η : PSL(2, ℝ)) •
        ((δf x₁ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂) =
        (δf x₂ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂ := by
      have h1 := congrArg ((δf x₂ : PSL(2, ℝ)) • ·) hconj_ax₂
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, smul_inv_smul] using h1
    have hmem₁ : (η : PSL(2, ℝ)) • zf x₁ ∈
        hyperbolicAxis g hg (γ₁ : PSL(2, ℝ)) γ₁.2 hne₁ ∩
          (δf x₂ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂ := by
      refine ⟨?_, ?_⟩
      · rw [← hη_ax₁]; exact Set.smul_mem_smul_set (hz_ax₁ x₁)
      · rw [← hη_ax₂]; exact Set.smul_mem_smul_set (hz_ax₂ x₁)
    have hmem₂ : zf x₂ ∈
        hyperbolicAxis g hg (γ₁ : PSL(2, ℝ)) γ₁.2 hne₁ ∩
          (δf x₂ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂ :=
      ⟨hz_ax₁ x₂, hz_ax₂ x₂⟩
    have hsmul_ax₂ : (δf x₂ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂ =
        Set.range (geodesicLine ((δf x₂ : PSL(2, ℝ)) * h₂)) := by
      rw [hyperbolicAxis_def]
      ext u; simp only [Set.mem_smul_set, Set.mem_range]
      exact ⟨fun ⟨_, ⟨t, rfl⟩, hu⟩ ↦ ⟨t, by rw [← hu, smul_geodesicLine]⟩,
        fun ⟨t, ht⟩ ↦ ⟨geodesicLine h₂ t, ⟨t, rfl⟩, by rw [← ht, smul_geodesicLine]⟩⟩
    have hax_ne : Set.range (geodesicLine h₁) ≠
        Set.range (geodesicLine ((δf x₂ : PSL(2, ℝ)) * h₂)) := by
      intro hsame
      apply hneG
      dsimp only [G₁, G₂]
      rw [closedGeodesicSet_eq_image_hyperbolicAxis, closedGeodesicSet_eq_image_hyperbolicAxis,
        hyperbolicAxis_def, hsame, ← hsmul_ax₂]
      ext y; simp only [Set.mem_image, Set.mem_smul_set]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, hu, by rw [← Subgroup.smul_def, hyperbolicSurfaceProj_smul]⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(δf x₂ : PSL(2, ℝ)) • u, ⟨u, hu, rfl⟩,
          by rw [← Subgroup.smul_def, hyperbolicSurfaceProj_smul]⟩
    have hz_eq : (η : PSL(2, ℝ)) • zf x₁ = zf x₂ :=
      geodesicLine_inter_subsingleton hax_ne
        (by rw [← hyperbolicAxis_def, ← hsmul_ax₂]; exact hmem₁)
        (by rw [← hyperbolicAxis_def, ← hsmul_ax₂]; exact hmem₂)
    apply Subtype.ext
    rw [← hz_proj x₁, ← hz_proj x₂, ← hz_eq]
    exact (hyperbolicSurfaceProj_smul g hg η (zf x₁)).symm
  rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
  exact ENat.card_le_card_of_injective hΨ_inj

/-- **Exact geometric intersection number of distinct simple closed geodesics**:
`geomIntersectionNum [G₁] [G₂] = (G₁ ∩ G₂).encard`. -/
theorem geomIntersectionNum_closedGeodesicSet {g : ℕ} (hg : 2 ≤ g)
    {γ₁ γ₂ : PSL(2, ℝ)}
    (hγ₁ : γ₁ ∈ hyperbolicSurfaceGroup g hg) (hne₁ : γ₁ ≠ 1)
    (hγ₂ : γ₂ ∈ hyperbolicSurfaceGroup g hg) (hne₂ : γ₂ ≠ 1)
    (hprim₁ : IsPrimitiveHyp g hg γ₁) (hprim₂ : IsPrimitiveHyp g hg γ₂)
    (hdisj₁ : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γ₁ hγ₁ hne₁ = hyperbolicAxis g hg γ₁ hγ₁ hne₁ ∨
        Disjoint (δ • hyperbolicAxis g hg γ₁ hγ₁ hne₁) (hyperbolicAxis g hg γ₁ hγ₁ hne₁))
    (hdisj₂ : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γ₂ hγ₂ hne₂ = hyperbolicAxis g hg γ₂ hγ₂ hne₂ ∨
        Disjoint (δ • hyperbolicAxis g hg γ₂ hγ₂ hne₂) (hyperbolicAxis g hg γ₂ hγ₂ hne₂))
    (hneG : closedGeodesicSet hg γ₁ hγ₁ hne₁ ≠ closedGeodesicSet hg γ₂ hγ₂ hne₂) :
    let hE₁ := isEssentialSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint hg hγ₁ hne₁ hprim₁
      hdisj₁
    let hE₂ := isEssentialSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint hg hγ₂ hne₂ hprim₂
      hdisj₂
    geomIntersectionNum (EssentialCurveClass.mk (closedGeodesicSet hg γ₁ hγ₁ hne₁) hE₁)
        (EssentialCurveClass.mk (closedGeodesicSet hg γ₂ hγ₂ hne₂) hE₂) =
      (closedGeodesicSet hg γ₁ hγ₁ hne₁ ∩ closedGeodesicSet hg γ₂ hγ₂ hne₂).encard := by
  intro hE₁ hE₂
  apply le_antisymm
  · exact geomIntersectionNum_le_encard rfl rfl
  · rw [geomIntersectionNum_def]
    refine le_iInf fun C₁ ↦ le_iInf fun ⟨hC₁, hmk₁⟩ ↦ le_iInf fun C₂ ↦
      le_iInf fun ⟨hC₂, hmk₂⟩ ↦ ?_
    have hiso₁ : IsAmbientlyIsotopicSet (closedGeodesicSet hg γ₁ hγ₁ hne₁) C₁ :=
      (Quotient.exact hmk₁).symm
    have hiso₂ : IsAmbientlyIsotopicSet (closedGeodesicSet hg γ₂ hγ₂ hne₂) C₂ :=
      (Quotient.exact hmk₂).symm
    obtain ⟨Φ₁, hΦ₁⟩ := hiso₁
    obtain ⟨Φ₂, hΦ₂⟩ := hiso₂
    let g₁ := closedGeodesicMap hg γ₁ hγ₁ hne₁
    let g₂ := closedGeodesicMap hg γ₂ hγ₂ hne₂
    let f₁ : C(Circle, HyperbolicSurface g hg) :=
      ⟨fun u ↦ Φ₁.finalHomeomorph (g₁ u), Φ₁.finalHomeomorph.continuous.comp g₁.continuous⟩
    let f₂ : C(Circle, HyperbolicSurface g hg) :=
      ⟨fun u ↦ Φ₂.finalHomeomorph (g₂ u), Φ₂.finalHomeomorph.continuous.comp g₂.continuous⟩
    have hf₁_inj : Function.Injective f₁ :=
      Φ₁.finalHomeomorph.injective.comp
        (closedGeodesicMap_injective_of_axis_disjoint hg hγ₁ hne₁ hprim₁ hdisj₁)
    have hf₂_inj : Function.Injective f₂ :=
      Φ₂.finalHomeomorph.injective.comp
        (closedGeodesicMap_injective_of_axis_disjoint hg hγ₂ hne₂ hprim₂ hdisj₂)
    have hf₁_rg : Set.range f₁ = C₁ := by
      rw [← hΦ₁, closedGeodesicSet_eq_range]; ext x; simp [f₁, g₁]
    have hf₂_rg : Set.range f₂ = C₂ := by
      rw [← hΦ₂, closedGeodesicSet_eq_range]; ext x; simp [f₂, g₂]
    let H₁ : C(I × Circle, HyperbolicSurface g hg) :=
      ⟨fun p ↦ Φ₁.toContinuousMap (p.1, g₁ p.2),
       Φ₁.toContinuousMap.continuous.comp
         (continuous_fst.prodMk (g₁.continuous.comp continuous_snd))⟩
    let H₂ : C(I × Circle, HyperbolicSurface g hg) :=
      ⟨fun p ↦ Φ₂.toContinuousMap (p.1, g₂ p.2),
       Φ₂.toContinuousMap.continuous.comp
         (continuous_fst.prodMk (g₂.continuous.comp continuous_snd))⟩
    have hz₁0 :
        hyperbolicSurfaceProj g hg (geodesicLine (hyperbolicAxisFrame g hg γ₁ hγ₁ hne₁) 0) =
          H₁ (0, 1) := by
      change hyperbolicSurfaceProj g hg _ = Φ₁.toFun (0, g₁ 1)
      rw [Φ₁.map_zero_left']
      simpa [g₁, zero_mul] using (closedGeodesicMap_apply_exp hg hγ₁ hne₁ 0).symm
    have hz₂0 :
        hyperbolicSurfaceProj g hg (geodesicLine (hyperbolicAxisFrame g hg γ₂ hγ₂ hne₂) 0) =
          H₂ (0, 1) := by
      change hyperbolicSurfaceProj g hg _ = Φ₂.toFun (0, g₂ 1)
      rw [Φ₂.map_zero_left']
      simpa [g₂, zero_mul] using (closedGeodesicMap_apply_exp hg hγ₂ hne₂ 0).symm
    obtain ⟨Ht₁, δ₁, hH₁0, hH₁p, hH₁per⟩ := exists_equivariant_lift_homotopy hg H₁ hz₁0
    obtain ⟨Ht₂, δ₂, hH₂0, hH₂p, hH₂per⟩ := exists_equivariant_lift_homotopy hg H₂ hz₂0
    have hδ₁_eq : δ₁ = ⟨γ₁, hγ₁⟩ := by
      have h0eq : ∀ t : ℝ, Ht₁ (0, t) =
          geodesicLine (hyperbolicAxisFrame g hg γ₁ hγ₁ hne₁)
            (t * hyperbolicTranslationLength g hg γ₁ hγ₁ hne₁) := fun t ↦ by
        have hcomp : hyperbolicSurfaceProj g hg ∘ (fun u ↦ Ht₁ (0, u)) =
            hyperbolicSurfaceProj g hg ∘ (fun u ↦
              geodesicLine (hyperbolicAxisFrame g hg γ₁ hγ₁ hne₁)
                (u * hyperbolicTranslationLength g hg γ₁ hγ₁ hne₁)) := by
          ext u; simp only [Function.comp_apply, hH₁p]
          change Φ₁.toFun (0, g₁ (Circle.exp (2 * Real.pi * u))) = _
          rw [Φ₁.map_zero_left', closedGeodesicMap_apply_exp]
        exact congrFun ((isCoveringMap_hyperbolicSurfaceProj g hg).eq_of_comp_eq
          (Ht₁.continuous.comp (continuous_const.prodMk continuous_id))
          ((isometry_geodesicLine _).continuous.comp (continuous_id.mul continuous_const))
          hcomp 0 (by simpa [zero_mul] using hH₁0)) t
      have h1 : δ₁ • Ht₁ (0, 0) = (⟨γ₁, hγ₁⟩ : hyperbolicSurfaceGroup g hg) • Ht₁ (0, 0) := by
        rw [← hH₁per 0 0, zero_add, h0eq 1, h0eq 0, one_mul, zero_mul]
        simpa [zero_add, Subgroup.smul_def] using
          (smul_geodesicLine_hyperbolicAxisFrame g hg γ₁ hγ₁ hne₁ 0).symm
      have h2 : ((⟨γ₁, hγ₁⟩ : hyperbolicSurfaceGroup g hg)⁻¹ * δ₁) • Ht₁ (0, 0) = Ht₁ (0, 0) := by
        rw [mul_smul, h1, inv_smul_smul]
      have h3 : (⟨γ₁, hγ₁⟩ : hyperbolicSurfaceGroup g hg)⁻¹ * δ₁ = 1 :=
        (Subgroup.eq_bot_iff_forall _).mp (stabilizer_hyperbolicSurfaceGroup_eq_bot g hg _) _ h2
      exact (inv_mul_eq_one.mp h3).symm
    have hδ₂_eq : δ₂ = ⟨γ₂, hγ₂⟩ := by
      have h0eq : ∀ t : ℝ, Ht₂ (0, t) =
          geodesicLine (hyperbolicAxisFrame g hg γ₂ hγ₂ hne₂)
            (t * hyperbolicTranslationLength g hg γ₂ hγ₂ hne₂) := fun t ↦ by
        have hcomp : hyperbolicSurfaceProj g hg ∘ (fun u ↦ Ht₂ (0, u)) =
            hyperbolicSurfaceProj g hg ∘ (fun u ↦
              geodesicLine (hyperbolicAxisFrame g hg γ₂ hγ₂ hne₂)
                (u * hyperbolicTranslationLength g hg γ₂ hγ₂ hne₂)) := by
          ext u; simp only [Function.comp_apply, hH₂p]
          change Φ₂.toFun (0, g₂ (Circle.exp (2 * Real.pi * u))) = _
          rw [Φ₂.map_zero_left', closedGeodesicMap_apply_exp]
        exact congrFun ((isCoveringMap_hyperbolicSurfaceProj g hg).eq_of_comp_eq
          (Ht₂.continuous.comp (continuous_const.prodMk continuous_id))
          ((isometry_geodesicLine _).continuous.comp (continuous_id.mul continuous_const))
          hcomp 0 (by simpa [zero_mul] using hH₂0)) t
      have h1 : δ₂ • Ht₂ (0, 0) = (⟨γ₂, hγ₂⟩ : hyperbolicSurfaceGroup g hg) • Ht₂ (0, 0) := by
        rw [← hH₂per 0 0, zero_add, h0eq 1, h0eq 0, one_mul, zero_mul]
        simpa [zero_add, Subgroup.smul_def] using
          (smul_geodesicLine_hyperbolicAxisFrame g hg γ₂ hγ₂ hne₂ 0).symm
      have h2 : ((⟨γ₂, hγ₂⟩ : hyperbolicSurfaceGroup g hg)⁻¹ * δ₂) • Ht₂ (0, 0) = Ht₂ (0, 0) := by
        rw [mul_smul, h1, inv_smul_smul]
      have h3 : (⟨γ₂, hγ₂⟩ : hyperbolicSurfaceGroup g hg)⁻¹ * δ₂ = 1 :=
        (Subgroup.eq_bot_iff_forall _).mp (stabilizer_hyperbolicSurfaceGroup_eq_bot g hg _) _ h2
      exact (inv_mul_eq_one.mp h3).symm
    let c₁ : C(ℝ, ℍ) :=
      ⟨fun t ↦ Ht₁ (1, t), Ht₁.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let c₂ : C(ℝ, ℍ) :=
      ⟨fun t ↦ Ht₂ (1, t), Ht₂.continuous.comp (continuous_const.prodMk continuous_id)⟩
    rw [← hf₁_rg, ← hf₂_rg]
    exact closedGeodesic_inter_encard_le hg (γ₁ := ⟨γ₁, hγ₁⟩) (γ₂ := ⟨γ₂, hγ₂⟩) hne₁ hne₂ hneG
      hf₁_inj hf₂_inj (c₁ := c₁) (c₂ := c₂)
      (fun t ↦ by
        simpa [c₁, f₁, g₁, H₁, TauCeti.AmbientIsotopy.finalHomeomorph_apply] using hH₁p 1 t)
      (fun t ↦ by
        simpa [c₂, f₂, g₂, H₂, TauCeti.AmbientIsotopy.finalHomeomorph_apply] using hH₂p 1 t)
      (fun t ↦ by simpa [c₁, hδ₁_eq] using hH₁per 1 t)
      (fun t ↦ by simpa [c₂, hδ₂_eq] using hH₂per 1 t)

end MinimalIntersection

end TopologicalSpace
