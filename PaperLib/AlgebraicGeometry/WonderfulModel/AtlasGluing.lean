module

public import PaperLib.AlgebraicGeometry.WonderfulModel.BlowupHomology
public import PaperLib.AlgebraicGeometry.WonderfulModel.PermutohedralCharts
public import PaperLib.AlgebraicGeometry.Blowup.UniversalProperty

import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-!
# Open-Atlas Gluing and Permutohedral Complex Analytification Charts

This module develops two general tools for complex analytifications in the projective permutohedral
iterated blowup tower:

1. **Open-embedding atlas gluing via dense-open Hausdorff overlap (`glueOpenEmbeddings`,
   `overlap_of_dense_open_overlap`, `affineTorus`)**: glues continuous maps `C(X, Y)` along covering
   families of open embeddings `e i : A i → X`, extends overlap compatibility from dense open
   subsets `T i ⊆ A i` whenever `Y` is `T2Space`, and verifies openness and density of the complex
   algebraic torus `affineTorus σ`.
2. **Complex analytification open-subscheme homeomorphisms and stage chart embeddings
   (`opensAnalytificationHomeomorph`, `restrictAnalytificationHomeomorph`,
   `mvPolyAnalytificationHomeo`, `stageChartEmbed`, `projChartEmbed`)**: establishes separatedness
   and `T2Space` on `((permutohedralStage ℂ m r).scheme).Analytification ℂ`, constructs
   open-embedding polynomial chart atlases on
   `((permutohedralStage ℂ m r).scheme).Analytification ℂ` and
   `(projectiveSpace ℂ d).Analytification ℂ`, and characterizes chart overlaps over the projective
   torus by projective proportionality of `chartHomogCoords`.

## Main declarations

* `AlgebraicGeometry.glueOpenEmbeddings`, `AlgebraicGeometry.glueOpenEmbeddings_apply`,
  `AlgebraicGeometry.overlap_of_dense_open_overlap`, `AlgebraicGeometry.affineTorus`,
  `AlgebraicGeometry.isOpen_affineTorus`, `AlgebraicGeometry.dense_affineTorus`,
  `AlgebraicGeometry.dense_compl_zero_complex`, `AlgebraicGeometry.isOpen_unitInterval_ne_zero`,
  `AlgebraicGeometry.dense_unitInterval_ne_zero`
* `AlgebraicGeometry.isSeparated_permutohedralStage_over`,
  `AlgebraicGeometry.t2Space_permutohedralStage_analytification`,
  `AlgebraicGeometry.opensAnalytificationHomeomorph`,
  `AlgebraicGeometry.opensAnalytificationHomeomorph_coe`,
  `AlgebraicGeometry.restrictAnalytificationHomeomorph`,
  `AlgebraicGeometry.restrictAnalytificationHomeomorph_coe`,
  `AlgebraicGeometry.analytificationMap_injective_of_isIso_restrict`,
  `AlgebraicGeometry.mvPolyAnalytificationHomeo`,
  `AlgebraicGeometry.mvPolyAnalytificationHomeo_apply`,
  `AlgebraicGeometry.specMap_algHom_isOver`,
  `AlgebraicGeometry.specMap_algHom_analytificationMap_symm`,
  `AlgebraicGeometry.notMem_support_partialCoordIdealSheaf`, `AlgebraicGeometry.stageChartEmbed`,
  `AlgebraicGeometry.stageChartEmbed_apply`,
  `AlgebraicGeometry.isOpenEmbedding_stageChartEmbed`, `AlgebraicGeometry.range_stageChartEmbed`,
  `AlgebraicGeometry.exists_stageChartEmbed`, `AlgebraicGeometry.chartHomogCoords`,
  `AlgebraicGeometry.chartHomogCoords_of_eq`, `AlgebraicGeometry.chartHomogCoords_of_ne`,
  `AlgebraicGeometry.stageChartEmbed_eq_iff_of_homog_ne_zero`,
  `AlgebraicGeometry.chartHomogCoords_ne_zero_of_affineTorus`, `AlgebraicGeometry.projChartEmbed`,
  `AlgebraicGeometry.isOpenEmbedding_projChartEmbed`, `AlgebraicGeometry.exists_projChartEmbed`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite TopologicalSpace Topology
open HomogeneousLocalization TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

/-! ### 1. Open-embedding atlas gluing and dense-open Hausdorff overlap -/

section OpenAtlasGluing

/-- Continuous map `C(X, Y)` glued from local continuous maps `loc i : A i → Y` along a covering
family of open embeddings `e i : A i → X` compatible on overlaps
(`\label{prop:wond-open-atlas-gluing}`(i)). -/
noncomputable def glueOpenEmbeddings {ι : Type*} {A : ι → Type*} {X Y : Type*}
    [∀ i, TopologicalSpace (A i)] [TopologicalSpace X] [TopologicalSpace Y]
    (e : ∀ i, A i → X) (he : ∀ i, Topology.IsOpenEmbedding (e i))
    (hcover : ∀ x : X, ∃ (i : ι) (a : A i), e i a = x)
    (loc : ∀ i, A i → Y) (hloc : ∀ i, Continuous (loc i))
    (hoverlap : ∀ {i₁ i₂ : ι} {a₁ : A i₁} {a₂ : A i₂},
      e i₁ a₁ = e i₂ a₂ → loc i₁ a₁ = loc i₂ a₂) : C(X, Y) where
  toFun x := loc (hcover x).choose (hcover x).choose_spec.choose
  continuous_toFun := by
    refine continuous_def.mpr fun W hW ↦ ?_
    have hpre :
        (fun x : X ↦ loc (hcover x).choose (hcover x).choose_spec.choose) ⁻¹' W =
          ⋃ i : ι, e i '' (loc i ⁻¹' W) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      refine ⟨fun hx ↦ ⟨(hcover x).choose, (hcover x).choose_spec.choose, hx,
          (hcover x).choose_spec.choose_spec⟩, ?_⟩
      rintro ⟨i, a, ha, rfl⟩
      rw [hoverlap (hcover (e i a)).choose_spec.choose_spec]
      exact ha
    rw [hpre]
    exact isOpen_iUnion fun i ↦ (he i).isOpenMap _ (hW.preimage (hloc i))

/-- Evaluating `glueOpenEmbeddings` on a chart point `e i a` recovers `loc i a`
(`\label{prop:wond-open-atlas-gluing}`(i)). -/
theorem glueOpenEmbeddings_apply {ι : Type*} {A : ι → Type*} {X Y : Type*}
    [∀ i, TopologicalSpace (A i)] [TopologicalSpace X] [TopologicalSpace Y]
    (e : ∀ i, A i → X) (he : ∀ i, Topology.IsOpenEmbedding (e i))
    (hcover : ∀ x : X, ∃ (i : ι) (a : A i), e i a = x)
    (loc : ∀ i, A i → Y) (hloc : ∀ i, Continuous (loc i))
    (hoverlap : ∀ {i₁ i₂ : ι} {a₁ : A i₁} {a₂ : A i₂},
      e i₁ a₁ = e i₂ a₂ → loc i₁ a₁ = loc i₂ a₂)
    (i : ι) (a : A i) :
    glueOpenEmbeddings e he hcover loc hloc hoverlap (e i a) = loc i a :=
  hoverlap (hcover (e i a)).choose_spec.choose_spec

/-- **Dense-open Hausdorff overlap extension** (`\label{prop:wond-open-atlas-gluing}`(ii)): when
`Y` is `T2Space` and each `T i ⊆ A i` is dense and open, compatibility of continuous maps
`loc i : A i → Y` on dense-open overlaps implies full overlap compatibility along open embeddings
`e i : A i → X`. -/
theorem overlap_of_dense_open_overlap {ι : Type*} {A : ι → Type*} {X Y : Type*}
    [∀ i, TopologicalSpace (A i)] [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {e : ∀ i, A i → X} (he : ∀ i, Topology.IsOpenEmbedding (e i))
    {T : ∀ i, Set (A i)} (hTopen : ∀ i, IsOpen (T i)) (hTdense : ∀ i, Dense (T i))
    {loc : ∀ i, A i → Y} (hloc : ∀ i, Continuous (loc i))
    (htorus : ∀ {i₁ i₂ : ι} {a₁ : A i₁} {a₂ : A i₂},
      a₁ ∈ T i₁ → a₂ ∈ T i₂ → e i₁ a₁ = e i₂ a₂ → loc i₁ a₁ = loc i₂ a₂)
    {i₁ i₂ : ι} {a₁ : A i₁} {a₂ : A i₂} (hab : e i₁ a₁ = e i₂ a₂) :
    loc i₁ a₁ = loc i₂ a₂ := by
  by_contra hne
  obtain ⟨W₁, W₂, hW₁, hW₂, ha₁W₁, ha₂W₂, hdisj⟩ := t2_separation hne
  let O₂ : Set X := e i₂ '' (loc i₂ ⁻¹' W₂)
  have hO₂ : IsOpen O₂ := (he i₂).isOpenMap _ (hW₂.preimage (hloc i₂))
  let U₁ : Set (A i₁) := loc i₁ ⁻¹' W₁ ∩ e i₁ ⁻¹' O₂
  have hU₁ : IsOpen U₁ := (hW₁.preimage (hloc i₁)).inter (hO₂.preimage (he i₁).continuous)
  have ha₁U₁ : a₁ ∈ U₁ := ⟨ha₁W₁, a₂, ha₂W₂, hab.symm⟩
  obtain ⟨a₁', ha₁'U₁, ha₁'T₁⟩ := mem_closure_iff.mp (hTdense i₁ a₁) U₁ hU₁ ha₁U₁
  obtain ⟨b₂, hb₂W₂, hb₂eq⟩ := ha₁'U₁.2
  let O₁ : Set X := e i₁ '' (U₁ ∩ T i₁)
  have hO₁ : IsOpen O₁ := (he i₁).isOpenMap _ (hU₁.inter (hTopen i₁))
  let V₂ : Set (A i₂) := loc i₂ ⁻¹' W₂ ∩ e i₂ ⁻¹' O₁
  have hV₂ : IsOpen V₂ := (hW₂.preimage (hloc i₂)).inter (hO₁.preimage (he i₂).continuous)
  have hb₂V₂ : b₂ ∈ V₂ := ⟨hb₂W₂, a₁', ⟨ha₁'U₁, ha₁'T₁⟩, hb₂eq.symm⟩
  obtain ⟨a₂', ha₂'V₂, ha₂'T₂⟩ := mem_closure_iff.mp (hTdense i₂ b₂) V₂ hV₂ hb₂V₂
  obtain ⟨a₁'', ⟨ha₁''U₁, ha₁''T₁⟩, heq⟩ := ha₂'V₂.2
  have hloc_eq := htorus ha₁''T₁ ha₂'T₂ heq
  exact Set.disjoint_left.mp hdisj ha₁''U₁.1 (hloc_eq ▸ ha₂'V₂.1)

/-- The complex algebraic torus `{w : σ → ℂ | ∀ a, w a ≠ 0}` inside `σ → ℂ`
(`\label{prop:wond-open-atlas-gluing}`(iii)). -/
def affineTorus (σ : Type*) : Set (σ → ℂ) := {w | ∀ a, w a ≠ 0}

/-- When `σ` is finite, `affineTorus σ` is open in `σ → ℂ`
(`\label{prop:wond-open-atlas-gluing}`(iii)). -/
theorem isOpen_affineTorus (σ : Type*) [Finite σ] : IsOpen (affineTorus σ) := by
  have heq : affineTorus σ = Set.univ.pi fun _ ↦ ({0}ᶜ : Set ℂ) := by
    ext w
    simp [affineTorus]
  rw [heq]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_compl_singleton

/-- `{0}ᶜ` is dense in `ℂ` (`\label{prop:wond-open-atlas-gluing}`(iii)). -/
theorem dense_compl_zero_complex : Dense ({0}ᶜ : Set ℂ) := fun z ↦
  Metric.mem_closure_iff.mpr fun ε hε ↦ by
    by_cases hz : z = 0
    · subst hz
      refine ⟨((ε / 2 : ℝ) : ℂ), Complex.ofReal_ne_zero.mpr (ne_of_gt (half_pos hε)), ?_⟩
      rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (half_pos hε))]
      linarith
    · exact ⟨z, hz, by simpa using hε⟩

/-- For every index type `σ`, `affineTorus σ` is dense in `σ → ℂ`
(`\label{prop:wond-open-atlas-gluing}`(iii)). -/
theorem dense_affineTorus (σ : Type*) : Dense (affineTorus σ) := fun w ↦ by
  classical
  refine mem_closure_iff.mpr fun U hU hwU ↦ ?_
  obtain ⟨S, u, hu, hsub⟩ := isOpen_pi_iff.mp hU w hwU
  have hex (a : σ) : ∃ z : ℂ, z ≠ 0 ∧ (a ∈ S → z ∈ u a) := by
    by_cases ha : a ∈ S
    · obtain ⟨z, hzU, hz0⟩ :=
        mem_closure_iff.mp (dense_compl_zero_complex (w a)) (u a) (hu a ha).1 (hu a ha).2
      exact ⟨z, hz0, fun _ ↦ hzU⟩
    · exact ⟨1, one_ne_zero, fun h ↦ False.elim (ha h)⟩
  refine ⟨fun a ↦ (hex a).choose, hsub fun a ha ↦ (hex a).choose_spec.2 ha,
    fun a ↦ (hex a).choose_spec.1⟩

/-- `{t : unitInterval | (t : ℝ) ≠ 0}` is open in `unitInterval`
(`\label{prop:wond-open-atlas-gluing}`(iii)). -/
theorem isOpen_unitInterval_ne_zero : IsOpen {t : unitInterval | (t : ℝ) ≠ 0} :=
  isOpen_compl_singleton.preimage continuous_subtype_val

/-- `{t : unitInterval | (t : ℝ) ≠ 0}` is dense in `unitInterval`
(`\label{prop:wond-open-atlas-gluing}`(iii)). -/
theorem dense_unitInterval_ne_zero : Dense {t : unitInterval | (t : ℝ) ≠ 0} := fun t ↦
  Metric.mem_closure_iff.mpr fun ε hε ↦ by
    by_cases ht0 : (t : ℝ) = 0
    · let r : ℝ := min (ε / 2) 1
      have hr_pos : 0 < r := lt_min (half_pos hε) zero_lt_one
      have hr_le : r ≤ 1 := min_le_right _ _
      let u : unitInterval := ⟨r, ⟨le_of_lt hr_pos, hr_le⟩⟩
      refine ⟨u, ne_of_gt hr_pos, ?_⟩
      rw [Subtype.dist_eq, ht0, dist_zero_left, Real.norm_of_nonneg (le_of_lt hr_pos)]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · exact ⟨t, ht0, by simpa using hε⟩

end OpenAtlasGluing

/-! ### 2. Complex analytification open subschemes and stage polynomial chart embeddings -/

section StageAnalytificationAtlas

private local instance instIsOverMorphismRestrict {X Y : Scheme.{0}}
    [X.Over (Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
    (f : Y ⟶ X) [f.IsOver (Spec (.of ℂ))] (U : X.Opens) :
    (f ∣_ U).IsOver (Spec (.of ℂ)) where
  comp_over := by
    change (f ∣_ U) ≫ (U.ι ≫ (X ↘ Spec (.of ℂ))) = (f ⁻¹ᵁ U).ι ≫ (Y ↘ Spec (.of ℂ))
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc,
      HomIsOver.comp_over (f := f) (S := Spec (.of ℂ))]

private local instance instIsOverPermutohedralStageToProj (m r : ℕ) :
    ((permutohedralStage ℂ m r).toProj).IsOver (Spec (.of ℂ)) where
  comp_over := rfl

private lemma isSeparated_permutohedralStage_toProj_C (m : ℕ) :
    ∀ r : ℕ, IsSeparated (permutohedralStage ℂ m r).toProj
  | 0 => inferInstanceAs (IsSeparated (𝟙 (projectiveSpace ℂ m)))
  | r + 1 => by
    have ih := isSeparated_permutohedralStage_toProj_C m r
    rw [permutohedralStage_succ_toProj]
    exact MorphismProperty.comp_mem @IsSeparated _ _
      (Scheme.IdealSheafData.instIsSeparatedBlowupToBase
        (permutohedralCenter ℂ m r (permutohedralStage ℂ m r))) ih

/-- Every stage `(permutohedralStage ℂ m r).scheme` is separated over `Spec (.of ℂ)`
(`\label{prop:wond-stage-analytification-atlas}`). -/
theorem isSeparated_permutohedralStage_over (m r : ℕ) :
    IsSeparated ((permutohedralStage ℂ m r).scheme ↘ Spec (.of ℂ)) :=
  MorphismProperty.comp_mem @IsSeparated (permutohedralStage ℂ m r).toProj
    (projectiveSpace ℂ m ↘ Spec (.of ℂ)) (isSeparated_permutohedralStage_toProj_C m r) inferInstance

/-- The complex analytification `((permutohedralStage ℂ m r).scheme).Analytification ℂ` is
Hausdorff (`T2Space`, `\label{prop:wond-stage-analytification-atlas}`). -/
theorem t2Space_permutohedralStage_analytification (m r : ℕ) :
    T2Space (((permutohedralStage ℂ m r).scheme).Analytification ℂ) := by
  have := isSeparated_permutohedralStage_over m r
  exact Scheme.Analytification.instT2SpaceOfIsSeparated

private lemma opensAnalytification_mem_range {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (U : X.Opens) (p : {p : X.Analytification ℂ // p.toScheme ∈ U}) :
    p.1 ∈ Set.range (U.ι.analytificationMap (K := ℂ)) := by
  rw [U.ι.range_analytificationMap_of_isOpenImmersion]
  exact ⟨⟨p.1.toScheme, p.2⟩, rfl⟩

/-- Homeomorphism between the complex analytification of an open subscheme `U.toScheme` and the
preimage `{p : X.Analytification ℂ // p.toScheme ∈ U}`
(`\label{prop:wond-stage-analytification-atlas}`). -/
@[no_expose]
noncomputable def opensAnalytificationHomeomorph {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (U : X.Opens) :
    U.toScheme.Analytification ℂ ≃ₜ {p : X.Analytification ℂ // p.toScheme ∈ U} where
  toFun q := ⟨U.ι.analytificationMap q, by
    rw [Scheme.Analytification.toScheme_analytificationMap]
    exact q.toScheme.2⟩
  invFun p := (opensAnalytification_mem_range U p).choose
  left_inv q := U.ι.analytificationMap_injective
    (opensAnalytification_mem_range U _).choose_spec
  right_inv p := Subtype.ext (opensAnalytification_mem_range U p).choose_spec
  continuous_toFun := U.ι.continuous_analytificationMap.subtype_mk _
  continuous_invFun :=
    (U.ι.isOpenEmbedding_analytificationMap (K := ℂ)).toIsEmbedding.continuous_iff.mpr <| by
      have hcomp : U.ι.analytificationMap ∘
          (fun p : {p : X.Analytification ℂ // p.toScheme ∈ U} ↦
            (opensAnalytification_mem_range U p).choose) = Subtype.val :=
        funext fun p ↦ (opensAnalytification_mem_range U p).choose_spec
      rw [hcomp]
      exact continuous_subtype_val

/-- Underlying point of `opensAnalytificationHomeomorph U q` in `X.Analytification ℂ`
(`\label{prop:wond-stage-analytification-atlas}`). -/
theorem opensAnalytificationHomeomorph_coe {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (U : X.Opens) (q : U.toScheme.Analytification ℂ) :
    (opensAnalytificationHomeomorph U q : X.Analytification ℂ) = U.ι.analytificationMap q := by
  exact rfl

/-- Homeomorphism induced on complex analytification open subsets whenever `f ∣_ O` is an
isomorphism of schemes (`\label{prop:wond-stage-analytification-atlas}`). -/
@[no_expose]
noncomputable def restrictAnalytificationHomeomorph {X Y : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    (f : Y ⟶ X) [f.IsOver (Spec (.of ℂ))] (O : X.Opens) (hf : IsIso (f ∣_ O)) :
    {q : Y.Analytification ℂ // q.toScheme ∈ f ⁻¹ᵁ O} ≃ₜ
      {p : X.Analytification ℂ // p.toScheme ∈ O} :=
  let eRes : (f ⁻¹ᵁ O).toScheme ≅ O.toScheme := @asIso _ _ _ _ (f ∣_ O) hf
  (opensAnalytificationHomeomorph (f ⁻¹ᵁ O)).symm.trans
    ((@Scheme.Iso.analytificationHomeomorph ℂ _ _ _ _ _ _ eRes
      (instIsOverMorphismRestrict f O)).trans (opensAnalytificationHomeomorph O))

/-- Underlying point of `restrictAnalytificationHomeomorph f O hf q` in `X.Analytification ℂ`
(`\label{prop:wond-stage-analytification-atlas}`). -/
theorem restrictAnalytificationHomeomorph_coe {X Y : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    (f : Y ⟶ X) [f.IsOver (Spec (.of ℂ))] (O : X.Opens) (hf : IsIso (f ∣_ O))
    (q : {q : Y.Analytification ℂ // q.toScheme ∈ f ⁻¹ᵁ O}) :
    (restrictAnalytificationHomeomorph f O hf q : X.Analytification ℂ) =
      f.analytificationMap q.1 := by
  let q₀ := (opensAnalytificationHomeomorph (f ⁻¹ᵁ O)).symm q
  have hq₀ : (f ⁻¹ᵁ O).ι.analytificationMap q₀ = q.1 :=
    congrArg Subtype.val ((opensAnalytificationHomeomorph (f ⁻¹ᵁ O)).apply_symm_apply q)
  dsimp only [restrictAnalytificationHomeomorph, Homeomorph.trans_apply,
    Scheme.Iso.analytificationHomeomorph_apply]
  rw [opensAnalytificationHomeomorph_coe]
  change O.ι.analytificationMap ((f ∣_ O).analytificationMap q₀) = f.analytificationMap q.1
  rw [← Scheme.Hom.analytificationMap_comp, ← hq₀, ← Scheme.Hom.analytificationMap_comp]
  exact Scheme.Analytification.ext (congrArg (q₀.hom ≫ ·) (morphismRestrict_ι f O))

/-- When `f ∣_ O` is an isomorphism of `ℂ`-schemes, `f.analytificationMap` is injective on points
mapping into `O` (`\label{prop:wond-stage-analytification-atlas}`). -/
theorem analytificationMap_injective_of_isIso_restrict {X Y : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    (f : Y ⟶ X) [f.IsOver (Spec (.of ℂ))] (O : X.Opens) (hf : IsIso (f ∣_ O))
    {q₁ q₂ : Y.Analytification ℂ} (hq₁ : f q₁.toScheme ∈ O)
    (heq : f.analytificationMap q₁ = f.analytificationMap q₂) :
    q₁ = q₂ := by
  have hq₂ : f q₂.toScheme ∈ O := by
    have hto := congrArg Scheme.Analytification.toScheme heq
    rw [Scheme.Analytification.toScheme_analytificationMap f,
      Scheme.Analytification.toScheme_analytificationMap f] at hto
    exact hto ▸ hq₁
  have heq_sub : restrictAnalytificationHomeomorph f O hf ⟨q₁, hq₁⟩ =
      restrictAnalytificationHomeomorph f O hf ⟨q₂, hq₂⟩ := Subtype.ext <| by
    rw [restrictAnalytificationHomeomorph_coe f O hf ⟨q₁, hq₁⟩,
      restrictAnalytificationHomeomorph_coe f O hf ⟨q₂, hq₂⟩]
    exact heq
  exact congrArg Subtype.val ((restrictAnalytificationHomeomorph f O hf).injective heq_sub)

/-- Coordinate evaluation homeomorphism `(Spec (.of (MvPolynomial σ ℂ))).Analytification ℂ ≃ₜ
(σ → ℂ)` (`\label{prop:wond-stage-analytification-atlas}`). -/
noncomputable def mvPolyAnalytificationHomeo (σ : Type) :
    (Spec (.of (MvPolynomial σ ℂ))).Analytification ℂ ≃ₜ (σ → ℂ) where
  toFun p a := Spec.analytificationEquivAlgHom p (MvPolynomial.X a)
  invFun w := Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval w)
  left_inv p := Spec.analytificationEquivAlgHom.injective <| by
    rw [Equiv.apply_symm_apply]
    exact MvPolynomial.algHom_ext fun a ↦ MvPolynomial.aeval_X _ a
  right_inv w := funext fun a ↦ by
    change Spec.analytificationEquivAlgHom
      (Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval w)) (MvPolynomial.X a) = w a
    rw [Equiv.apply_symm_apply, MvPolynomial.aeval_X]
  continuous_toFun :=
    continuous_pi fun a ↦ (continuous_apply (MvPolynomial.X a)).comp
      (Spec.isEmbedding_analytificationEquivAlgHom (K := ℂ) (A := MvPolynomial σ ℂ)).continuous
  continuous_invFun := by
    rw [(Spec.isEmbedding_analytificationEquivAlgHom
      (K := ℂ) (A := MvPolynomial σ ℂ)).continuous_iff, continuous_pi_iff]
    have hcomp :
        ((fun p f ↦ Spec.analytificationEquivAlgHom p f) ∘
          fun w : σ → ℂ ↦ Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval w)) =
          fun w f ↦ MvPolynomial.aeval w f := by
      ext w f
      exact DFunLike.congr_fun
        (Spec.analytificationEquivAlgHom.apply_symm_apply (MvPolynomial.aeval w)) f
    intro P
    rw [hcomp]
    induction P using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      exact continuous_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p a hp =>
      simp only [map_mul, MvPolynomial.aeval_X]
      exact hp.mul (continuous_apply a)

/-- `Spec.map` of any `ℂ`-algebra homomorphism of polynomial rings is a morphism over
`Spec (.of ℂ)` (`\label{prop:wond-stage-analytification-atlas}`). -/
theorem specMap_algHom_isOver {τ σ : Type}
    (φ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) :
    (Spec.map (CommRingCat.ofHom φ.toRingHom)).IsOver (Spec (.of ℂ)) where
  comp_over := by
    rw [specOverSpec_over, specOverSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext φ.commutes))

/-- Action of `(Spec.map (CommRingCat.ofHom φ.toRingHom)).analytificationMap` in polynomial
coordinates (`\label{prop:wond-stage-analytification-atlas}`). -/
theorem specMap_algHom_analytificationMap_symm {τ σ : Type}
    (φ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) (w : σ → ℂ) :
    have := specMap_algHom_isOver φ
    (Spec.map (CommRingCat.ofHom φ.toRingHom)).analytificationMap
        ((mvPolyAnalytificationHomeo σ).symm w) =
      (mvPolyAnalytificationHomeo τ).symm (fun b ↦ MvPolynomial.aeval w (φ (MvPolynomial.X b))) :=
  by
  let _ := specMap_algHom_isOver φ
  apply Scheme.Analytification.ext
  change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval w).toRingHom) ≫
      Spec.map (CommRingCat.ofHom φ.toRingHom) =
    Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval fun b ↦ MvPolynomial.aeval w (φ (MvPolynomial.X b))).toRingHom)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun P ↦ ?_))
  have halg : (MvPolynomial.aeval w).comp φ =
      MvPolynomial.aeval fun b ↦ MvPolynomial.aeval w (φ (MvPolynomial.X b)) :=
    MvPolynomial.algHom_ext fun b ↦ by simp
  exact DFunLike.congr_fun halg P

/-- A polynomial point `w : σ → ℂ` with `w p₀ ≠ 0` for some `p₀ ∈ S` lies outside the support of
`partialCoordIdealSheaf ℂ S` (`\label{prop:wond-stage-analytification-atlas}`). -/
theorem notMem_support_partialCoordIdealSheaf {σ : Type} {S : Finset σ} {p₀ : σ}
    (hp₀ : p₀ ∈ S) {w : σ → ℂ} (hw : w p₀ ≠ 0) :
    ((mvPolyAnalytificationHomeo σ).symm w).toScheme ∉
      (partialCoordIdealSheaf ℂ S).support := by
  intro hmem
  have hhom : ((mvPolyAnalytificationHomeo σ).symm w).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval w).toRingHom) :=
    Spec.analytificationEquivAlgHom_symm_hom (MvPolynomial.aeval w)
  have hpt : IsLocalRing.closedPoint ℂ ∈
      ((partialCoordIdealSheaf ℂ S).comap ((mvPolyAnalytificationHomeo σ).symm w).hom).support :=
    (Scheme.IdealSheafData.support_comap _ _).symm ▸ hmem
  have heval : (MvPolynomial.aeval w).toRingHom (MvPolynomial.X p₀ : MvPolynomial σ ℂ) = w p₀ :=
    MvPolynomial.aeval_X w p₀
  have hmap_top : (partialCoordIdeal ℂ S).map (MvPolynomial.aeval w).toRingHom = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _
      (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨p₀, hp₀, rfl⟩))
      (heval ▸ isUnit_iff_ne_zero.mpr hw)
  have hcomap_top :
      (partialCoordIdealSheaf ℂ S).comap ((mvPolyAnalytificationHomeo σ).symm w).hom = ⊤ := by
    rw [hhom, partialCoordIdealSheaf_def, Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv,
      CommRingCat.hom_ofHom, hmap_top, Ideal.map_top]
    exact Scheme.IdealSheafData.ext_of_isAffine (by simp)
  rw [hcomap_top, Scheme.IdealSheafData.support_top] at hpt
  exact hpt

/-- Complex analytification chart embedding `(PermutohedralChartVar f → ℂ) →
((permutohedralStage ℂ m r).scheme).Analytification ℂ`
(`\label{prop:wond-stage-analytification-atlas}`). -/
noncomputable def stageChartEmbed {m r : ℕ} (hr : r ≤ m)
    (f : Fin (r + 1) ↪ Fin (m + 1)) :
    (PermutohedralChartVar f → ℂ) → ((permutohedralStage ℂ m r).scheme).Analytification ℂ :=
  (permutohedralChart ℂ m hr f).analytificationMap ∘
    (mvPolyAnalytificationHomeo (PermutohedralChartVar f)).symm

/-- Each `stageChartEmbed hr f` is an open embedding
(`\label{prop:wond-stage-analytification-atlas}`). -/
theorem isOpenEmbedding_stageChartEmbed {m r : ℕ} (hr : r ≤ m)
    (f : Fin (r + 1) ↪ Fin (m + 1)) :
    Topology.IsOpenEmbedding (stageChartEmbed hr f) :=
  ((permutohedralChart ℂ m hr f).isOpenEmbedding_analytificationMap (K := ℂ)).comp
    (mvPolyAnalytificationHomeo (PermutohedralChartVar f)).symm.isOpenEmbedding

/-- Range of `stageChartEmbed hr f` inside `((permutohedralStage ℂ m r).scheme).Analytification ℂ`
(`\label{prop:wond-stage-analytification-atlas}`). -/
theorem range_stageChartEmbed {m r : ℕ} (hr : r ≤ m) (f : Fin (r + 1) ↪ Fin (m + 1)) :
    Set.range (stageChartEmbed hr f) =
      {p | p.toScheme ∈ (permutohedralChart ℂ m hr f).opensRange} := by
  dsimp only [stageChartEmbed]
  rw [(mvPolyAnalytificationHomeo (PermutohedralChartVar f)).symm.surjective.range_comp,
    (permutohedralChart ℂ m hr f).range_analytificationMap_of_isOpenImmersion]

/-- The chart embeddings `stageChartEmbed hr f` cover
`((permutohedralStage ℂ m r).scheme).Analytification ℂ`
(`\label{prop:wond-stage-analytification-atlas}`). -/
theorem exists_stageChartEmbed {m r : ℕ} (hr : r ≤ m)
    (p : ((permutohedralStage ℂ m r).scheme).Analytification ℂ) :
    ∃ (f : Fin (r + 1) ↪ Fin (m + 1)) (w : PermutohedralChartVar f → ℂ),
      stageChartEmbed hr f w = p := by
  have hp : p.toScheme ∈ (⊤ : (permutohedralStage ℂ m r).scheme.Opens) := trivial
  rw [← iSup_opensRange_permutohedralChart ℂ m hr, Opens.mem_iSup] at hp
  obtain ⟨f, hpf⟩ := hp
  have hmem : p ∈ Set.range (stageChartEmbed hr f) := by
    rw [range_stageChartEmbed]
    exact hpf
  obtain ⟨w, hw⟩ := hmem
  exact ⟨f, w, hw⟩

/-- Homogeneous coordinate vector `Fin (m + 1) → ℂ` associated to `w : PermutohedralChartVar f → ℂ`
under `(permutohedralStage ℂ m r).toProj` (`\label{prop:wond-stage-analytification-atlas}`). -/
noncomputable def chartHomogCoords {m r : ℕ} (f : Fin (r + 1) ↪ Fin (m + 1))
    (w : PermutohedralChartVar f → ℂ) (x : Fin (m + 1)) : ℂ :=
  if hx : x = f ⟨0, Nat.zero_lt_succ r⟩ then 1
  else
    (∏ s ∈ Finset.univ.filter (fun s : Fin r ↦ ∀ t : Fin r, f t.succ = x → s ≤ t),
        w ⟨f s.succ, map_fin_succ_ne_zero f s⟩) *
      if x ∈ Finset.univ.image f then 1 else w ⟨x, hx⟩

/-- Value of `chartHomogCoords f w x` at `x = f ⟨0, _⟩`
(`\label{prop:wond-stage-analytification-atlas}`). -/
theorem chartHomogCoords_of_eq {m r : ℕ} (f : Fin (r + 1) ↪ Fin (m + 1))
    (w : PermutohedralChartVar f → ℂ) {x : Fin (m + 1)} (hx : x = f ⟨0, Nat.zero_lt_succ r⟩) :
    chartHomogCoords f w x = 1 := by
  dsimp only [chartHomogCoords]
  simp only [hx, ↓reduceDIte]

/-- Value of `chartHomogCoords f w x` for `x ≠ f ⟨0, _⟩`
(`\label{prop:wond-stage-analytification-atlas}`). -/
theorem chartHomogCoords_of_ne {m r : ℕ} (f : Fin (r + 1) ↪ Fin (m + 1))
    (w : PermutohedralChartVar f → ℂ) {x : Fin (m + 1)} (hx : x ≠ f ⟨0, Nat.zero_lt_succ r⟩) :
    chartHomogCoords f w x =
      (∏ s ∈ Finset.univ.filter (fun s : Fin r ↦ ∀ t : Fin r, f t.succ = x → s ≤ t),
          w ⟨f s.succ, map_fin_succ_ne_zero f s⟩) *
        if x ∈ Finset.univ.image f then 1 else w ⟨x, hx⟩ := by
  dsimp only [chartHomogCoords]
  simp only [hx, ↓reduceDIte]

private lemma insertNth_chartToProj_eq_chartHomogCoords {m r : ℕ} (f : Fin (r + 1) ↪ Fin (m + 1))
    (w : PermutohedralChartVar f → ℂ) :
    Fin.insertNth (α := fun _ ↦ ℂ) (f ⟨0, Nat.zero_lt_succ r⟩) 1
        (fun j : Fin m ↦
          MvPolynomial.aeval w (permutohedralChartToProjAlgHom ℂ m r f (MvPolynomial.X j))) =
      chartHomogCoords f w := by
  let i₀ := f ⟨0, Nat.zero_lt_succ r⟩
  ext x
  refine Fin.succAboveCases i₀ ?_ (fun j ↦ ?_) x
  · rw [Fin.insertNth_apply_same, chartHomogCoords_of_eq f w rfl]
  · rw [Fin.insertNth_apply_succAbove, permutohedralChartToProjAlgHom_X, map_mul, map_prod,
      chartHomogCoords_of_ne f w (i₀.succAbove_ne j)]
    congr 1
    · refine Finset.prod_congr rfl fun s _ ↦ ?_
      exact MvPolynomial.aeval_X w _
    · split_ifs
      · simp
      · exact MvPolynomial.aeval_X w _

private lemma toProj_stageChartEmbed {m r : ℕ} (hr : r ≤ m) (f : Fin (r + 1) ↪ Fin (m + 1))
    (w : PermutohedralChartVar f → ℂ) :
    ((permutohedralStage ℂ m r).toProj).analytificationMap (stageChartEmbed hr f w) =
      (projStandardChart ℂ m (f ⟨0, Nat.zero_lt_succ r⟩)).analytificationMap
        (Spec.analytificationEquivAlgHom.symm
          (MvPolynomial.aeval fun j : Fin m ↦
            MvPolynomial.aeval w (permutohedralChartToProjAlgHom ℂ m r f (MvPolynomial.X j)))) :=
  by
  let _ := specMap_algHom_isOver (permutohedralChartToProjAlgHom ℂ m r f)
  dsimp only [stageChartEmbed, Function.comp_apply]
  have hcomp :
      ((permutohedralStage ℂ m r).toProj).analytificationMap
          ((permutohedralChart ℂ m hr f).analytificationMap
            ((mvPolyAnalytificationHomeo (PermutohedralChartVar f)).symm w)) =
        (projStandardChart ℂ m (f ⟨0, Nat.zero_lt_succ r⟩)).analytificationMap
          ((Spec.map (CommRingCat.ofHom
            (permutohedralChartToProjAlgHom ℂ m r f).toRingHom)).analytificationMap
              ((mvPolyAnalytificationHomeo (PermutohedralChartVar f)).symm w)) := by
    rw [← Scheme.Hom.analytificationMap_comp, ← Scheme.Hom.analytificationMap_comp]
    exact Scheme.Analytification.ext
      (congrArg (((mvPolyAnalytificationHomeo _).symm w).hom ≫ ·)
        (permutohedralChart_comp_toProj ℂ m hr f))
  rw [hcomp, specMap_algHom_analytificationMap_symm]
  rfl

private lemma toProj_mem_projTorusOpen_of_chartHomogCoords_ne_zero {m r : ℕ} (hr : r ≤ m)
    {f : Fin (r + 1) ↪ Fin (m + 1)} {w : PermutohedralChartVar f → ℂ}
    (hw : ∀ x : Fin (m + 1), chartHomogCoords f w x ≠ 0) :
    (((permutohedralStage ℂ m r).toProj).analytificationMap (stageChartEmbed hr f w)).toScheme ∈
      projTorusOpen ℂ m := by
  let qProj := ((permutohedralStage ℂ m r).toProj).analytificationMap (stageChartEmbed hr f w)
  have hmem_each (x : Fin (m + 1)) : qProj.toScheme ∈ projectiveSpaceBasicOpen ℂ m x := by
    let y : Fin m → ℂ := fun j ↦ (chartHomogCoords f w x)⁻¹ * chartHomogCoords f w (x.succAbove j)
    have hins : Fin.insertNth (α := fun _ ↦ ℂ) x 1 y =
        (chartHomogCoords f w x)⁻¹ • chartHomogCoords f w := by
      ext b
      refine Fin.succAboveCases x ?_ (fun j ↦ ?_) b
      · simp [inv_mul_cancel₀ (hw x)]
      · simp [y]
    have hq_eq : qProj =
        (projStandardChart ℂ m x).analytificationMap
          (Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval y)) := by
      dsimp only [qProj]
      rw [toProj_stageChartEmbed hr f w]
      refine projStandardChart_analytificationMap_eq_iff.mpr
        ⟨chartHomogCoords f w x, hw x, ?_⟩
      rw [insertNth_chartToProj_eq_chartHomogCoords, hins, smul_smul,
        mul_inv_cancel₀ (hw x), one_smul]
    rw [← opensRange_projStandardChart ℂ m x]
    have hrange : qProj ∈ Set.range ((projStandardChart ℂ m x).analytificationMap (K := ℂ)) :=
      ⟨_, hq_eq.symm⟩
    rwa [(projStandardChart ℂ m x).range_analytificationMap_of_isOpenImmersion] at hrange
  have hinf : ∀ s : Finset (Fin (m + 1)),
      qProj.toScheme ∈ s.inf (projectiveSpaceBasicOpen ℂ m) := by
    intro s
    induction s using Finset.induction_on with
    | empty => trivial
    | insert a s _ ih =>
      rw [Finset.inf_insert]
      exact ⟨hmem_each a, ih⟩
  exact hinf Finset.univ

/-- Over points with nowhere-zero `chartHomogCoords f₁ w₁`, equality of `stageChartEmbed` points in
`((permutohedralStage ℂ m r).scheme).Analytification ℂ` is equivalent to nonzero scalar
proportionality of `chartHomogCoords` (`\label{prop:wond-stage-analytification-atlas}`). -/
theorem stageChartEmbed_eq_iff_of_homog_ne_zero {m r : ℕ} (hr : r ≤ m)
    {f₁ f₂ : Fin (r + 1) ↪ Fin (m + 1)}
    {w₁ : PermutohedralChartVar f₁ → ℂ} {w₂ : PermutohedralChartVar f₂ → ℂ}
    (hw₁ : ∀ x, chartHomogCoords f₁ w₁ x ≠ 0) :
    stageChartEmbed hr f₁ w₁ = stageChartEmbed hr f₂ w₂ ↔
      ∃ c : ℂ, c ≠ 0 ∧ chartHomogCoords f₁ w₁ = c • chartHomogCoords f₂ w₂ := by
  have hmem₁ : (permutohedralStage ℂ m r).toProj (stageChartEmbed hr f₁ w₁).toScheme ∈
      projTorusOpen ℂ m := by
    rw [← Scheme.Analytification.toScheme_analytificationMap]
    exact toProj_mem_projTorusOpen_of_chartHomogCoords_ne_zero hr hw₁
  constructor
  · intro heq
    have hproj := congrArg ((permutohedralStage ℂ m r).toProj).analytificationMap heq
    rw [toProj_stageChartEmbed, toProj_stageChartEmbed,
      projStandardChart_analytificationMap_eq_iff,
      insertNth_chartToProj_eq_chartHomogCoords,
      insertNth_chartToProj_eq_chartHomogCoords] at hproj
    exact hproj
  · rintro ⟨c, hc0, hrel⟩
    have hproj :
        ((permutohedralStage ℂ m r).toProj).analytificationMap (stageChartEmbed hr f₁ w₁) =
          ((permutohedralStage ℂ m r).toProj).analytificationMap (stageChartEmbed hr f₂ w₂) := by
      rw [toProj_stageChartEmbed, toProj_stageChartEmbed,
        projStandardChart_analytificationMap_eq_iff,
        insertNth_chartToProj_eq_chartHomogCoords,
        insertNth_chartToProj_eq_chartHomogCoords]
      exact ⟨c, hc0, hrel⟩
    exact analytificationMap_injective_of_isIso_restrict
      (permutohedralStage ℂ m r).toProj (projTorusOpen ℂ m)
      (isIso_permutohedralStage_toProj_restrict_torus ℂ m r) hmem₁ hproj

/-- At maximal stage `r = k`, every torus point `u ∈ affineTorus (PermutohedralChartVar g)` has
nowhere-zero `chartHomogCoords g u` (`\label{prop:wond-stage-analytification-atlas}`). -/
theorem chartHomogCoords_ne_zero_of_affineTorus {k : ℕ} (g : Fin (k + 1) ↪ Fin (k + 1))
    {u : PermutohedralChartVar g → ℂ} (hu : u ∈ affineTorus (PermutohedralChartVar g))
    (b : Fin (k + 1)) :
    chartHomogCoords g u b ≠ 0 := by
  dsimp only [chartHomogCoords]
  split_ifs with hb
  · exact one_ne_zero
  · rw [mul_one]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hu _
  · exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hu _) (hu ⟨b, hb⟩)

/-- Standard affine chart embedding `(Fin d → ℂ) → (projectiveSpace ℂ d).Analytification ℂ`
(`\label{prop:wond-stage-analytification-atlas}`). -/
noncomputable def projChartEmbed (d : ℕ) (r₀ : Fin (d + 1)) (w : Fin d → ℂ) :
    (projectiveSpace ℂ d).Analytification ℂ :=
  (projStandardChart ℂ d r₀).analytificationMap
    (Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval w))

/-- Each `projChartEmbed d r₀` is an open embedding
(`\label{prop:wond-stage-analytification-atlas}`). -/
theorem isOpenEmbedding_projChartEmbed (d : ℕ) (r₀ : Fin (d + 1)) :
    Topology.IsOpenEmbedding (projChartEmbed d r₀) :=
  ((projStandardChart ℂ d r₀).isOpenEmbedding_analytificationMap (K := ℂ)).comp
    (mvPolyAnalytificationHomeo (Fin d)).symm.isOpenEmbedding

/-- The chart embeddings `projChartEmbed d r₀` cover `(projectiveSpace ℂ d).Analytification ℂ`
(`\label{prop:wond-stage-analytification-atlas}`). -/
theorem exists_projChartEmbed (d : ℕ) (q : (projectiveSpace ℂ d).Analytification ℂ) :
    ∃ (r₀ : Fin (d + 1)) (w : Fin d → ℂ), projChartEmbed d r₀ w = q := by
  have hq : q.toScheme ∈ (⊤ : (projectiveSpace ℂ d).Opens) := trivial
  rw [← iSup_opensRange_projStandardChart ℂ d, Opens.mem_iSup] at hq
  obtain ⟨r₀, hr₀⟩ := hq
  have hmem : q ∈ Set.range ((projStandardChart ℂ d r₀).analytificationMap (K := ℂ)) := by
    rw [(projStandardChart ℂ d r₀).range_analytificationMap_of_isOpenImmersion]
    exact hr₀
  obtain ⟨u, rfl⟩ := hmem
  refine ⟨r₀, mvPolyAnalytificationHomeo (Fin d) u, ?_⟩
  change (projStandardChart ℂ d r₀).analytificationMap
      ((mvPolyAnalytificationHomeo (Fin d)).symm (mvPolyAnalytificationHomeo (Fin d) u)) = _
  rw [(mvPolyAnalytificationHomeo (Fin d)).symm_apply_apply]

end StageAnalytificationAtlas

/-- Evaluation of `mvPolyAnalytificationHomeo σ` at a coordinate variable `a`
(`\label{prop:wond-stage-analytification-atlas}`). -/
@[scoped simp]
theorem mvPolyAnalytificationHomeo_apply (σ : Type)
    (p : (Spec (.of (MvPolynomial σ ℂ))).Analytification ℂ) (a : σ) :
    mvPolyAnalytificationHomeo σ p a = Spec.analytificationEquivAlgHom p (MvPolynomial.X a) :=
  rfl

/-- Pointwise evaluation of `stageChartEmbed hr f`
(`\label{prop:wond-stage-analytification-atlas}`). -/
theorem stageChartEmbed_apply {m r : ℕ} (hr : r ≤ m)
    (f : Fin (r + 1) ↪ Fin (m + 1)) (w : PermutohedralChartVar f → ℂ) :
    stageChartEmbed hr f w =
      (permutohedralChart ℂ m hr f).analytificationMap
        ((mvPolyAnalytificationHomeo (PermutohedralChartVar f)).symm w) :=
  rfl

end AlgebraicGeometry

end
