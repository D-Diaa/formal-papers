module

public import PaperLib.Combinatorics.Tiling.DelaneyDress.Tiling
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Bases

import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Protosets, Congruence Classes, and Morphicity of Tilings

Reusable topological, metric, and Euclidean tiling theory extending
`PaperLib.TopologicalTiling` from `PaperLib.Combinatorics.Tiling.DelaneyDress.Tiling`.
All results are proved under standard Lean axioms:

* Functorial pushforward of topological tilings along homeomorphisms
  (`PaperLib.TopologicalTiling.mapHomeomorph`) and isometric equivalences
  (`PaperLib.TopologicalTiling.map`), preserving local finiteness.
* Protosets and admitted tilings (`PaperLib.TopologicalTiling.IsAdmittedBy`), congruence of
  tilings (`PaperLib.TopologicalTiling.Congruent`), the congruence setoid
  (`PaperLib.TopologicalTiling.congruenceSetoid`), and congruence classes
  (`PaperLib.TopologicalTiling.CongruenceClass`).
* Morphic cardinality (`PaperLib.TopologicalTiling.morphicCard`), $m$-morphicity
  (`PaperLib.TopologicalTiling.IsMMorphic`), and $\sigma$-morphicity
  (`PaperLib.TopologicalTiling.IsSigmaMorphic`), including the characterization of
  $\sigma$-morphicity as countable infinity of congruence classes and monotonicity in the
  protoset.
* Countability of tile collections in arbitrary separable topological spaces
  (`PaperLib.TopologicalTiling.countable_tiles`).
* Local finiteness of any tiling of $\mathbb{R}^d$ admitted by a finite collection of compact
  prototiles with nonempty interior
  (`PaperLib.TopologicalTiling.isLocallyFinite_of_finite_isCompact`).
* The continuum upper bound $\mu(\mathcal{P}) \le \mathfrak{c}$ for every protoset in
  second-countable pseudometric spaces and in $\mathbb{R}^d$
  (`PaperLib.TopologicalTiling.morphicCard_le_continuum_of_secondCountable`,
  `PaperLib.TopologicalTiling.morphicCard_le_continuum`).
* Concrete $0$-morphic, $1$-morphic, and $\ge 2$-morphic witnesses on $\mathbb{R}$
  (`PaperLib.TopologicalTiling.isMMorphic_empty`,
  `PaperLib.TopologicalTiling.isMMorphic_unitInterval`,
  `PaperLib.TopologicalTiling.two_le_morphicCard_unitAndDoubleInterval`).

## Main declarations

* `PaperLib.TopologicalTiling.mapHomeomorph`, `PaperLib.TopologicalTiling.map`
* `PaperLib.TopologicalTiling.IsAdmittedBy`, `PaperLib.TopologicalTiling.isAdmittedBy_def`,
  `PaperLib.TopologicalTiling.isAdmittedBy_iff`, `PaperLib.TopologicalTiling.IsAdmittedBy.mono`,
  `PaperLib.TopologicalTiling.IsAdmittedBy.image_isometryEquiv`,
  `PaperLib.TopologicalTiling.IsAdmittedBy.map_isometryEquiv`
* `PaperLib.TopologicalTiling.Congruent`, `PaperLib.TopologicalTiling.congruent_def`,
  `PaperLib.TopologicalTiling.congruent_iff`,
  `PaperLib.TopologicalTiling.congruent_equivalence`,
  `PaperLib.TopologicalTiling.congruenceSetoid`, `PaperLib.TopologicalTiling.CongruenceClass`
* `PaperLib.TopologicalTiling.morphicCard`, `PaperLib.TopologicalTiling.IsMMorphic`,
  `PaperLib.TopologicalTiling.IsSigmaMorphic`,
  `PaperLib.TopologicalTiling.isSigmaMorphic_iff_countable_infinite`,
  `PaperLib.TopologicalTiling.isMMorphic_one_iff`, `PaperLib.TopologicalTiling.morphicCard_mono`
* `PaperLib.TopologicalTiling.countable_tiles`
* `PaperLib.TopologicalTiling.volume_image_isometryEquiv`,
  `PaperLib.TopologicalTiling.isLocallyFinite_of_finite_isCompact`
* `PaperLib.TopologicalTiling.mk_topologicalTiling_le_continuum`,
  `PaperLib.TopologicalTiling.morphicCard_le_continuum_of_secondCountable`,
  `PaperLib.TopologicalTiling.morphicCard_le_continuum`
* `PaperLib.TopologicalTiling.isAdmittedBy_intIntervalTiling`,
  `PaperLib.TopologicalTiling.one_le_morphicCard_unitInterval`,
  `PaperLib.TopologicalTiling.isMMorphic_unitInterval`,
  `PaperLib.TopologicalTiling.isMMorphic_empty`,
  `PaperLib.TopologicalTiling.two_le_morphicCard_unitAndDoubleInterval`
-/

public section

open Set MeasureTheory Cardinal
open scoped ENNReal

universe u

namespace PaperLib.TopologicalTiling

/-! ### Functorial transport along homeomorphisms and isometries -/

section Map

/-- Push forward a topological tiling along a homeomorphism `e : X ≃ₜ Y`. -/
def mapHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (𝒯 : TopologicalTiling X) (e : X ≃ₜ Y) : TopologicalTiling Y where
  tiles := (fun T ↦ e '' T) '' 𝒯.tiles
  isClosed_mem := by
    rintro _ ⟨T, hT, rfl⟩
    exact e.isClosed_image.mpr (𝒯.isClosed_mem T hT)
  nonempty_interior_mem := by
    rintro _ ⟨T, hT, rfl⟩
    change (interior (e '' T)).Nonempty
    rw [← e.image_interior]
    exact (𝒯.nonempty_interior_mem T hT).image e
  sUnion_eq_univ := by
    change ⋃₀ (Set.image e '' 𝒯.tiles) = Set.univ
    rw [← Set.image_sUnion, 𝒯.sUnion_eq_univ, Set.image_univ, e.surjective.range_eq]
  pairwiseDisjoint_interior := by
    rintro _ ⟨T₁, h₁, rfl⟩ _ ⟨T₂, h₂, rfl⟩ hne
    have hTne : T₁ ≠ T₂ := fun h ↦ hne (by rw [h])
    change Disjoint (interior (e '' T₁)) (interior (e '' T₂))
    rw [← e.image_interior, ← e.image_interior]
    exact Set.disjoint_image_of_injective e.injective (𝒯.disjoint_interior h₁ h₂ hTne)

/-- The tile collection of `mapHomeomorph 𝒯 e` is the image of `𝒯.tiles` under `e '' ·`. -/
theorem mapHomeomorph_tiles {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (𝒯 : TopologicalTiling X) (e : X ≃ₜ Y) :
    (mapHomeomorph 𝒯 e).tiles = (fun T ↦ e '' T) '' 𝒯.tiles := by rfl

@[grind =]
theorem mem_mapHomeomorph_tiles_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (𝒯 : TopologicalTiling X) (e : X ≃ₜ Y) {S : Set Y} :
    S ∈ (mapHomeomorph 𝒯 e).tiles ↔ ∃ T ∈ 𝒯.tiles, e '' T = S := by rfl

@[simp]
theorem mapHomeomorph_refl {X : Type*} [TopologicalSpace X] (𝒯 : TopologicalTiling X) :
    mapHomeomorph 𝒯 (Homeomorph.refl X) = 𝒯 := by
  ext T
  simp [mem_mapHomeomorph_tiles_iff]

/-- Pushing a topological tiling forward along two composable homeomorphisms equals pushing forward
along their composition. -/
theorem mapHomeomorph_trans {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (𝒯 : TopologicalTiling X) (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    mapHomeomorph (mapHomeomorph 𝒯 e₁) e₂ = mapHomeomorph 𝒯 (e₁.trans e₂) := by
  ext S
  simp only [mem_mapHomeomorph_tiles_iff]
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨T, hT, by rw [Set.image_image]; rfl⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨e₁ '' T, ⟨T, hT, rfl⟩, by rw [Set.image_image]; rfl⟩

/-- Local finiteness is preserved under pushing forward by a homeomorphism. -/
theorem IsLocallyFinite.mapHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {𝒯 : TopologicalTiling X} (h : 𝒯.IsLocallyFinite) (e : X ≃ₜ Y) :
    (mapHomeomorph 𝒯 e).IsLocallyFinite := by
  rw [PaperLib.TopologicalTiling.isLocallyFinite_iff] at h ⊢
  intro y
  obtain ⟨U, hyU, hfin⟩ := h (e.symm y)
  have hUimg : e '' U ∈ nhds y := by
    have hpre : e.symm ⁻¹' U = e '' U := by
      ext z
      simp only [mem_preimage, mem_image]
      exact ⟨fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩,
        fun ⟨x, hx, hxz⟩ ↦ by rw [← hxz, e.symm_apply_apply]; exact hx⟩
    rw [← hpre]
    exact e.symm.continuous.continuousAt.preimage_mem_nhds hyU
  refine ⟨e '' U, hUimg, ?_⟩
  let φ : 𝒯.tiles → (TopologicalTiling.mapHomeomorph 𝒯 e).tiles :=
    fun T ↦ ⟨e '' (T : Set X), (mem_mapHomeomorph_tiles_iff 𝒯 e).mpr ⟨T.1, T.2, rfl⟩⟩
  have hsub :
      {S : (TopologicalTiling.mapHomeomorph 𝒯 e).tiles | ((S : Set Y) ∩ e '' U).Nonempty} ⊆
      φ '' {T : 𝒯.tiles | ((T : Set X) ∩ U).Nonempty} := by
    rintro ⟨_, ⟨T, hT, rfl⟩⟩ ⟨z, hzT, hzU⟩
    refine ⟨⟨T, hT⟩, ⟨e.symm z, ?_, ?_⟩, rfl⟩
    · rcases hzT with ⟨x, hxT, rfl⟩
      simpa only [e.symm_apply_apply] using hxT
    · rcases hzU with ⟨u, huU, rfl⟩
      simpa only [e.symm_apply_apply] using huU
  exact (hfin.image φ).subset hsub

/-- Push forward a topological tiling along an isometric equivalence `g : X ≃ᵢ Y`. -/
def map {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (𝒯 : TopologicalTiling X) (g : X ≃ᵢ Y) : TopologicalTiling Y :=
  mapHomeomorph 𝒯 g.toHomeomorph

theorem map_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (𝒯 : TopologicalTiling X) (g : X ≃ᵢ Y) :
    map 𝒯 g = mapHomeomorph 𝒯 g.toHomeomorph := by rfl

@[simp, grind =]
theorem map_tiles {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (𝒯 : TopologicalTiling X) (g : X ≃ᵢ Y) :
    (map 𝒯 g).tiles = (fun T ↦ g '' T) '' 𝒯.tiles := by rfl

@[simp]
theorem map_refl {X : Type*} [PseudoMetricSpace X] (𝒯 : TopologicalTiling X) :
    map 𝒯 (IsometryEquiv.refl X) = 𝒯 := by
  ext T
  rw [map_tiles]
  have hrefl : ∀ x : X, IsometryEquiv.refl X x = x := fun _ ↦ rfl
  simp only [hrefl, image_id']

/-- Pushing a topological tiling forward along two composable isometric equivalences equals pushing
forward along their composition. -/
theorem map_trans {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] (𝒯 : TopologicalTiling X) (g₁ : X ≃ᵢ Y) (g₂ : Y ≃ᵢ Z) :
    map (map 𝒯 g₁) g₂ = map 𝒯 (g₁.trans g₂) := by
  ext S
  rw [map_tiles, map_tiles, map_tiles]
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨T, hT, by rw [Set.image_image]; rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨g₁ '' T, ⟨T, hT, rfl⟩, by rw [Set.image_image]; rfl⟩

@[simp]
theorem map_symm_map {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (𝒯 : TopologicalTiling X) (e : X ≃ᵢ Y) : map (map 𝒯 e) e.symm = 𝒯 := by
  rw [map_trans]
  have h : e.trans e.symm = IsometryEquiv.refl X := by
    ext x
    exact e.symm_apply_apply x
  rw [h, map_refl]

@[simp]
theorem map_map_symm {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (𝒯 : TopologicalTiling Y) (e : X ≃ᵢ Y) : map (map 𝒯 e.symm) e = 𝒯 := by
  rw [map_trans]
  have h : e.symm.trans e = IsometryEquiv.refl Y := by
    ext y
    exact e.apply_symm_apply y
  rw [h, map_refl]

/-- Local finiteness is preserved under pushing forward by an isometric equivalence. -/
theorem IsLocallyFinite.map {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {𝒯 : TopologicalTiling X} (h : 𝒯.IsLocallyFinite) (g : X ≃ᵢ Y) :
    (map 𝒯 g).IsLocallyFinite :=
  IsLocallyFinite.mapHomeomorph h g.toHomeomorph

end Map

/-! ### Admitted tilings, congruence, and morphicity -/

section AdmittedAndCongruence

/-- A topological tiling `𝒯` of `X` is **admitted by** a protoset `ps : Set (Set X)` if every
tile of `𝒯` is isometric to some prototile `P ∈ ps` via a surjective ambient isometry. -/
def IsAdmittedBy {X : Type*} [PseudoMetricSpace X] (𝒯 : TopologicalTiling X)
    (ps : Set (Set X)) : Prop :=
  ∀ T ∈ 𝒯.tiles, ∃ P ∈ ps, ∃ g : X ≃ᵢ X, T = g '' P

theorem isAdmittedBy_def {X : Type*} [PseudoMetricSpace X] (𝒯 : TopologicalTiling X)
    (ps : Set (Set X)) :
    IsAdmittedBy 𝒯 ps = (∀ T ∈ 𝒯.tiles, ∃ P ∈ ps, ∃ g : X ≃ᵢ X, T = g '' P) := by rfl

@[grind =]
theorem isAdmittedBy_iff {X : Type*} [PseudoMetricSpace X] {𝒯 : TopologicalTiling X}
    {ps : Set (Set X)} :
    IsAdmittedBy 𝒯 ps ↔ ∀ T ∈ 𝒯.tiles, ∃ P ∈ ps, ∃ g : X ≃ᵢ X, T = g '' P := by rfl

/-- Admission by a protoset is monotone under inclusion of protosets. -/
theorem IsAdmittedBy.mono {X : Type*} [PseudoMetricSpace X] {𝒯 : TopologicalTiling X}
    {ps₁ ps₂ : Set (Set X)} (h : IsAdmittedBy 𝒯 ps₁) (hsub : ps₁ ⊆ ps₂) :
    IsAdmittedBy 𝒯 ps₂ := by
  intro T hT
  obtain ⟨P, hP, g, hg⟩ := h T hT
  exact ⟨P, hsub hP, g, hg⟩

/-- Pushing a tiling forward by an ambient isometry `g : X ≃ᵢ X` preserves admission by `ps`. -/
theorem IsAdmittedBy.image_isometryEquiv {X : Type*} [PseudoMetricSpace X]
    {𝒯 : TopologicalTiling X} {ps : Set (Set X)} (h : IsAdmittedBy 𝒯 ps) (g : X ≃ᵢ X) :
    IsAdmittedBy (map 𝒯 g) ps := by
  intro S hS
  rw [map_tiles] at hS
  rcases hS with ⟨T, hT, rfl⟩
  obtain ⟨P, hP, h₀, rfl⟩ := h T hT
  refine ⟨P, hP, h₀.trans g, ?_⟩
  change g '' (h₀ '' P) = (h₀.trans g) '' P
  rw [Set.image_image]
  rfl

/-- Pushing a tiling forward by `g : X ≃ᵢ Y` transports admission to the pushed-forward protoset. -/
theorem IsAdmittedBy.map_isometryEquiv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {𝒯 : TopologicalTiling X} {ps : Set (Set X)} (h : IsAdmittedBy 𝒯 ps) (g : X ≃ᵢ Y) :
    IsAdmittedBy (map 𝒯 g) ((fun P ↦ g '' P) '' ps) := by
  intro S hS
  rw [map_tiles] at hS
  rcases hS with ⟨T, hT, rfl⟩
  obtain ⟨P, hP, h₀, rfl⟩ := h T hT
  refine ⟨g '' P, ⟨P, hP, rfl⟩, (g.symm.trans h₀).trans g, ?_⟩
  change g '' (h₀ '' P) = ((g.symm.trans h₀).trans g) '' (g '' P)
  rw [Set.image_image, Set.image_image]
  ext y
  simp [IsometryEquiv.trans_apply]

/-- Two topological tilings `𝒯₁` and `𝒯₂` of `X` are **congruent** if an ambient isometric
equivalence carries `𝒯₁.tiles` onto `𝒯₂.tiles`. -/
def Congruent {X : Type*} [PseudoMetricSpace X] (𝒯₁ 𝒯₂ : TopologicalTiling X) : Prop :=
  ∃ g : X ≃ᵢ X, 𝒯₂.tiles = (fun T ↦ g '' T) '' 𝒯₁.tiles

theorem congruent_def {X : Type*} [PseudoMetricSpace X] (𝒯₁ 𝒯₂ : TopologicalTiling X) :
    Congruent 𝒯₁ 𝒯₂ = (∃ g : X ≃ᵢ X, 𝒯₂.tiles = (fun T ↦ g '' T) '' 𝒯₁.tiles) := by rfl

@[grind =]
theorem congruent_iff {X : Type*} [PseudoMetricSpace X] {𝒯₁ 𝒯₂ : TopologicalTiling X} :
    Congruent 𝒯₁ 𝒯₂ ↔ ∃ g : X ≃ᵢ X, 𝒯₂.tiles = (fun T ↦ g '' T) '' 𝒯₁.tiles := by rfl

/-- Characterization of tiling congruence in terms of `TopologicalTiling.map`. -/
theorem congruent_iff_exists_map {X : Type*} [PseudoMetricSpace X]
    {𝒯₁ 𝒯₂ : TopologicalTiling X} :
    Congruent 𝒯₁ 𝒯₂ ↔ ∃ g : X ≃ᵢ X, 𝒯₂ = map 𝒯₁ g := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, PaperLib.TopologicalTiling.ext ?_⟩
    rw [map_tiles]
    exact hg
  · rintro ⟨g, rfl⟩
    exact ⟨g, map_tiles 𝒯₁ g⟩

/-- Reflexivity of tiling congruence. -/
theorem Congruent.refl {X : Type*} [PseudoMetricSpace X] (𝒯 : TopologicalTiling X) :
    Congruent 𝒯 𝒯 :=
  congruent_iff_exists_map.mpr ⟨IsometryEquiv.refl X, (map_refl 𝒯).symm⟩

/-- Symmetry of tiling congruence. -/
theorem Congruent.symm {X : Type*} [PseudoMetricSpace X] {𝒯₁ 𝒯₂ : TopologicalTiling X}
    (h : Congruent 𝒯₁ 𝒯₂) : Congruent 𝒯₂ 𝒯₁ := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g.symm, ?_⟩
  rw [hg, Set.image_image]
  ext T
  simp only [mem_image]
  constructor
  · intro hT
    exact ⟨T, hT, by rw [Set.image_image]; simp⟩
  · rintro ⟨S, hS, hST⟩
    have himg : g.symm '' (g '' S) = S := by
      rw [Set.image_image]
      simp
    rw [← himg] at hS
    rwa [← hST]

/-- Transitivity of tiling congruence. -/
theorem Congruent.trans {X : Type*} [PseudoMetricSpace X] {𝒯₁ 𝒯₂ 𝒯₃ : TopologicalTiling X}
    (h₁ : Congruent 𝒯₁ 𝒯₂) (h₂ : Congruent 𝒯₂ 𝒯₃) : Congruent 𝒯₁ 𝒯₃ := by
  obtain ⟨g₁, hg₁⟩ := h₁
  obtain ⟨g₂, hg₂⟩ := h₂
  refine ⟨g₁.trans g₂, ?_⟩
  rw [hg₂, hg₁, Set.image_image]
  congr 1 with T
  rw [Set.image_image]
  rfl

/-- Tiling congruence is an equivalence relation on `TopologicalTiling X`. -/
theorem congruent_equivalence (X : Type*) [PseudoMetricSpace X] :
    Equivalence (Congruent (X := X)) :=
  ⟨Congruent.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Congruent tilings are admitted by the exact same protosets. -/
theorem Congruent.isAdmittedBy_iff {X : Type*} [PseudoMetricSpace X]
    {𝒯₁ 𝒯₂ : TopologicalTiling X} {ps : Set (Set X)} (hc : Congruent 𝒯₁ 𝒯₂) :
    IsAdmittedBy 𝒯₁ ps ↔ IsAdmittedBy 𝒯₂ ps := by
  constructor
  · intro h₁
    obtain ⟨g, rfl⟩ := congruent_iff_exists_map.mp hc
    exact h₁.image_isometryEquiv g
  · intro h₂
    obtain ⟨g, rfl⟩ := congruent_iff_exists_map.mp hc.symm
    exact h₂.image_isometryEquiv g

/-- Congruent tilings have the same local finiteness property. -/
theorem Congruent.isLocallyFinite_iff {X : Type*} [PseudoMetricSpace X]
    {𝒯₁ 𝒯₂ : TopologicalTiling X} (hc : Congruent 𝒯₁ 𝒯₂) :
    𝒯₁.IsLocallyFinite ↔ 𝒯₂.IsLocallyFinite := by
  constructor
  · intro h₁
    obtain ⟨g, rfl⟩ := congruent_iff_exists_map.mp hc
    exact IsLocallyFinite.map h₁ g
  · intro h₂
    obtain ⟨g, rfl⟩ := congruent_iff_exists_map.mp hc.symm
    exact IsLocallyFinite.map h₂ g

/-- The setoid of ambient congruence on tilings of `X` admitted by `ps`. -/
def congruenceSetoid (X : Type*) [PseudoMetricSpace X] (ps : Set (Set X)) :
    Setoid {𝒯 : TopologicalTiling X // IsAdmittedBy 𝒯 ps} where
  r 𝒯₁ 𝒯₂ := Congruent 𝒯₁.1 𝒯₂.1
  iseqv :=
    { refl := fun 𝒯 ↦ Congruent.refl 𝒯.1
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- The type of congruence classes of tilings of `X` admitted by a protoset `ps`. -/
abbrev CongruenceClass (X : Type*) [PseudoMetricSpace X] (ps : Set (Set X)) : Type _ :=
  Quotient (congruenceSetoid X ps)

/-- The **morphic cardinality** of a protoset `ps`: the cardinal number of congruence classes of
tilings of `X` admitted by `ps`. -/
noncomputable def morphicCard (X : Type*) [PseudoMetricSpace X] (ps : Set (Set X)) : Cardinal :=
  Cardinal.mk (CongruenceClass X ps)

theorem morphicCard_def (X : Type*) [PseudoMetricSpace X] (ps : Set (Set X)) :
    morphicCard X ps = Cardinal.mk (CongruenceClass X ps) := by rfl

/-- A protoset `ps` is **$m$-morphic** on `X` if `morphicCard X ps = m`. -/
def IsMMorphic (X : Type*) [PseudoMetricSpace X] (ps : Set (Set X)) (m : Cardinal) : Prop :=
  morphicCard X ps = m

theorem isMMorphic_def (X : Type*) [PseudoMetricSpace X] (ps : Set (Set X)) (m : Cardinal) :
    IsMMorphic X ps m = (morphicCard X ps = m) := by rfl

@[simp, grind =]
theorem isMMorphic_iff (X : Type*) [PseudoMetricSpace X] (ps : Set (Set X)) (m : Cardinal) :
    IsMMorphic X ps m ↔ morphicCard X ps = m := by rfl

/-- A protoset `ps` is **$\sigma$-morphic** (countably infinitely morphic) on `X` if
`morphicCard X ps = Cardinal.aleph0`. -/
def IsSigmaMorphic (X : Type*) [PseudoMetricSpace X] (ps : Set (Set X)) : Prop :=
  morphicCard X ps = Cardinal.aleph0

theorem isSigmaMorphic_def (X : Type*) [PseudoMetricSpace X] (ps : Set (Set X)) :
    IsSigmaMorphic X ps = (morphicCard X ps = Cardinal.aleph0) := by rfl

@[simp, grind =]
theorem isSigmaMorphic_iff (X : Type*) [PseudoMetricSpace X] (ps : Set (Set X)) :
    IsSigmaMorphic X ps ↔ morphicCard X ps = Cardinal.aleph0 := by rfl

/-- A protoset is $\sigma$-morphic if and only if its type of tiling congruence classes is
countably infinite. -/
theorem isSigmaMorphic_iff_countable_infinite (X : Type*) [PseudoMetricSpace X]
    (ps : Set (Set X)) :
    IsSigmaMorphic X ps ↔
      Countable (CongruenceClass X ps) ∧ Infinite (CongruenceClass X ps) := by
  rw [isSigmaMorphic_iff, morphicCard, le_antisymm_iff, Cardinal.mk_le_aleph0_iff,
    Cardinal.aleph0_le_mk_iff]

/-- A protoset is $1$-morphic (monomorphic) if and only if tilings admitted by it exist and are
pairwise congruent. -/
theorem isMMorphic_one_iff (X : Type*) [PseudoMetricSpace X] (ps : Set (Set X)) :
    IsMMorphic X ps 1 ↔
      Subsingleton (CongruenceClass X ps) ∧ Nonempty (CongruenceClass X ps) := by
  rw [isMMorphic_iff, morphicCard, Cardinal.eq_one_iff_unique]

/-- Morphic cardinality is monotone under inclusion of protosets. -/
theorem morphicCard_mono {X : Type*} [PseudoMetricSpace X] {ps₁ ps₂ : Set (Set X)}
    (hsub : ps₁ ⊆ ps₂) :
    morphicCard X ps₁ ≤ morphicCard X ps₂ := by
  let f : CongruenceClass X ps₁ → CongruenceClass X ps₂ :=
    Quotient.lift
      (fun 𝒯 ↦ Quotient.mk (congruenceSetoid X ps₂) ⟨𝒯.1, 𝒯.2.mono hsub⟩)
      (fun _ _ h ↦ Quotient.sound h)
  have hinj : Function.Injective f := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | h 𝒯₁ =>
      induction q₂ using Quotient.inductionOn with
      | h 𝒯₂ =>
        change Quotient.mk (congruenceSetoid X ps₂) ⟨𝒯₁.1, 𝒯₁.2.mono hsub⟩ =
          Quotient.mk (congruenceSetoid X ps₂) ⟨𝒯₂.1, 𝒯₂.2.mono hsub⟩ at hq
        exact Quotient.sound (Quotient.exact (s := congruenceSetoid X ps₂) hq)
  exact Cardinal.mk_le_of_injective hinj

/-- Equivalence between congruence classes of tilings across an isometric equivalence `X ≃ᵢ Y`. -/
noncomputable def congruenceClassEquiv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (ps : Set (Set X)) :
    CongruenceClass X ps ≃ CongruenceClass Y ((fun P ↦ e '' P) '' ps) where
  toFun := Quotient.lift
    (fun 𝒯 ↦ Quotient.mk _ ⟨map 𝒯.1 e, 𝒯.2.map_isometryEquiv e⟩)
    (fun _ _ ⟨g, hg⟩ ↦ Quotient.sound ⟨(e.symm.trans g).trans e, by
      rw [map_tiles, map_tiles, hg, Set.image_image, Set.image_image]
      congr 1 with T
      rw [Set.image_image]
      simp [IsometryEquiv.trans_apply]⟩)
  invFun := Quotient.lift
    (fun 𝒯' ↦ Quotient.mk _ ⟨map 𝒯'.1 e.symm, by
      have hadm := 𝒯'.2.map_isometryEquiv e.symm
      have hps : (fun P ↦ e.symm '' P) '' ((fun P ↦ e '' P) '' ps) = ps := by
        rw [Set.image_image]
        ext P
        simp [Set.image_image]
      rwa [hps] at hadm⟩)
    (fun _ _ ⟨g, hg⟩ ↦ Quotient.sound ⟨(e.trans g).trans e.symm, by
      rw [map_tiles, map_tiles, hg, Set.image_image, Set.image_image]
      congr 1 with T
      rw [Set.image_image]
      simp [IsometryEquiv.trans_apply]⟩)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h 𝒯 =>
      apply Quotient.sound
      exact congruent_iff_exists_map.mpr
        ⟨IsometryEquiv.refl X, by rw [map_refl]; exact (map_symm_map 𝒯.1 e).symm⟩
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h 𝒯' =>
      apply Quotient.sound
      exact congruent_iff_exists_map.mpr
        ⟨IsometryEquiv.refl Y, by rw [map_refl]; exact (map_map_symm 𝒯'.1 e).symm⟩

@[simp]
theorem congruenceClassEquiv_mk {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (ps : Set (Set X)) (𝒯 : {𝒯 : TopologicalTiling X // IsAdmittedBy 𝒯 ps}) :
    congruenceClassEquiv e ps (Quotient.mk (congruenceSetoid X ps) 𝒯) =
      Quotient.mk (congruenceSetoid Y ((fun P ↦ e '' P) '' ps))
        ⟨map 𝒯.1 e, 𝒯.2.map_isometryEquiv e⟩ := by rfl

@[simp]
theorem congruenceClassEquiv_symm_mk {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (ps : Set (Set X))
    (𝒯' : {𝒯' : TopologicalTiling Y // IsAdmittedBy 𝒯' ((fun P ↦ e '' P) '' ps)}) :
    (congruenceClassEquiv e ps).symm
        (Quotient.mk (congruenceSetoid Y ((fun P ↦ e '' P) '' ps)) 𝒯') =
      Quotient.mk (congruenceSetoid X ps) ⟨map 𝒯'.1 e.symm, by
        have hadm := 𝒯'.2.map_isometryEquiv e.symm
        have hps : (fun P ↦ e.symm '' P) '' ((fun P ↦ e '' P) '' ps) = ps := by
          rw [Set.image_image]
          ext P
          simp [Set.image_image]
        rwa [hps] at hadm⟩ := by rfl

/-- Morphic cardinality is invariant under isometric equivalences `e : X ≃ᵢ Y` within the same
universe. -/
theorem morphicCard_congr_isometryEquiv {X Y : Type u} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (ps : Set (Set X)) :
    morphicCard X ps = morphicCard Y ((fun P ↦ e '' P) '' ps) :=
  Cardinal.mk_congr (congruenceClassEquiv e ps)

end AdmittedAndCongruence

/-! ### Countability of tiles in separable spaces -/

section Separable

/-- Every topological tiling of a separable topological space has countably many tiles. -/
theorem countable_tiles {X : Type*} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    (𝒯 : TopologicalTiling X) : 𝒯.tiles.Countable := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  have hmem : ∀ T : 𝒯.tiles, ∃ d : D, (d : X) ∈ interior (T : Set X) := by
    intro T
    obtain ⟨d, hd_int, hd_D⟩ :=
      hD_dense.inter_open_nonempty (interior (T : Set X)) isOpen_interior
        (𝒯.nonempty_interior_mem T.1 T.2)
    exact ⟨⟨d, hd_D⟩, hd_int⟩
  choose f hf using hmem
  have hinj : Function.Injective f := by
    intro T₁ T₂ hfeq
    have hmem₂ : ((f T₁ : D) : X) ∈ interior (T₂ : Set X) := by
      rw [hfeq]
      exact hf T₂
    exact Subtype.ext (𝒯.eq_of_mem_interior T₁.2 T₂.2 (hf T₁) hmem₂)
  have : Countable D := hD_count.to_subtype
  exact Set.countable_coe_iff.mp hinj.countable

end Separable

/-! ### Local finiteness of Euclidean tilings from finite compact protosets -/

section EuclideanLocallyFinite

private theorem measurePreserving_isometryEquiv {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving g volume volume := by
  have hcomp : ((· + g 0) ∘ g.toRealLinearIsometryEquiv) = g := funext fun x ↦ by
    simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  rw [← hcomp]
  exact (measurePreserving_add_right volume (g 0)).comp
    g.toRealLinearIsometryEquiv.measurePreserving

/-- Every isometric equivalence of `EuclideanSpace ℝ (Fin d)` preserves Lebesgue measure. -/
theorem volume_image_isometryEquiv {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
    (s : Set (EuclideanSpace ℝ (Fin d))) : volume (g '' s) = volume s := by
  rw [← g.preimage_symm]
  exact (measurePreserving_isometryEquiv g.symm).measure_preimage_emb
    g.symm.toHomeomorph.measurableEmbedding s

/-- A topological tiling of `EuclideanSpace ℝ (Fin d)` admitted by a finite protoset `ps` of
compact sets with nonempty interior is locally finite. -/
theorem isLocallyFinite_of_finite_isCompact {d : ℕ}
    {ps : Set (Set (EuclideanSpace ℝ (Fin d)))} (hfin : ps.Finite)
    (hcpt : ∀ P ∈ ps, IsCompact P) (hnonempty : ∀ P ∈ ps, (interior P).Nonempty)
    {𝒯 : TopologicalTiling (EuclideanSpace ℝ (Fin d))} (hadm : IsAdmittedBy 𝒯 ps) :
    𝒯.IsLocallyFinite := by
  rw [PaperLib.TopologicalTiling.isLocallyFinite_iff]
  intro x
  refine ⟨Metric.ball x 1, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one), ?_⟩
  rcases ps.eq_empty_or_nonempty with rfl | hne_ps
  · have hempty : {T : 𝒯.tiles | ((T : Set (EuclideanSpace ℝ (Fin d))) ∩
        Metric.ball x 1).Nonempty} = ∅ := by
      ext T
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro _
      obtain ⟨P, hP, _⟩ := hadm T.1 T.2
      exact Set.notMem_empty P hP
    rw [hempty]
    exact Set.finite_empty
  · have hne_fin : hfin.toFinset.Nonempty := by
      obtain ⟨P, hP⟩ := hne_ps
      exact ⟨P, hfin.mem_toFinset.mpr hP⟩
    let D : ℝ := 1 + ∑ P ∈ hfin.toFinset, Metric.diam P
    have hdiam_le : ∀ P ∈ ps, Metric.diam P ≤ D := by
      intro P hP
      have hmem : P ∈ hfin.toFinset := hfin.mem_toFinset.mpr hP
      have hle : Metric.diam P ≤ ∑ Q ∈ hfin.toFinset, Metric.diam Q :=
        Finset.single_le_sum (f := fun Q : Set (EuclideanSpace ℝ (Fin d)) ↦ Metric.diam Q)
          (fun Q _ ↦ Metric.diam_nonneg) hmem
      linarith
    let v₀ : ℝ≥0∞ := hfin.toFinset.inf' hne_fin fun P ↦ volume (interior P)
    have hv₀_pos : 0 < v₀ := by
      rw [Finset.lt_inf'_iff]
      intro P hP
      have hP' : P ∈ ps := hfin.mem_toFinset.mp hP
      exact isOpen_interior.measure_pos volume (hnonempty P hP')
    have hv₀_le : ∀ P ∈ ps, v₀ ≤ volume (interior P) := fun P hP ↦
      Finset.inf'_le (fun Q ↦ volume (interior Q)) (hfin.mem_toFinset.mpr hP)
    let M : ℝ≥0∞ := volume (Metric.closedBall x (D + 1))
    have hM_lt : M < ⊤ := (isCompact_closedBall x (D + 1)).measure_lt_top
    obtain ⟨N, hN⟩ : ∃ N : ℕ, M < (N : ℝ≥0∞) * v₀ := by
      rcases eq_or_ne v₀ ⊤ with htop | hv₀_ne
      · refine ⟨1, ?_⟩
        rw [Nat.cast_one, one_mul, htop]
        exact hM_lt
      · have hv₀_real : 0 < v₀.toReal := ENNReal.toReal_pos hv₀_pos.ne' hv₀_ne
        obtain ⟨N, hN_real⟩ := exists_nat_gt (M.toReal / v₀.toReal)
        have hN_pos : 0 < (N : ℝ) := by
          have hdiv_nonneg : 0 ≤ M.toReal / v₀.toReal :=
            div_nonneg ENNReal.toReal_nonneg hv₀_real.le
          exact hdiv_nonneg.trans_lt hN_real
        refine ⟨N, ?_⟩
        rw [← ENNReal.ofReal_toReal hM_lt.ne, ← ENNReal.ofReal_toReal hv₀_ne,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
          ENNReal.ofReal_lt_ofReal_iff (mul_pos hN_pos hv₀_real)]
        exact (div_lt_iff₀ hv₀_real).mp hN_real
    have hcard_lt : ∀ F : Finset 𝒯.tiles,
        (F : Set 𝒯.tiles) ⊆ {T : 𝒯.tiles | ((T : Set _) ∩ Metric.ball x 1).Nonempty} →
        F.card < N := by
      intro F hF
      have hsub_ball : ∀ T ∈ F,
          (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall x (D + 1) := by
        intro T hTF
        obtain ⟨P, hP, g, hg⟩ := hadm T.1 T.2
        obtain ⟨y, hyT, hyB⟩ := hF hTF
        intro z hzT
        rw [Metric.mem_closedBall]
        have hTbdd : Bornology.IsBounded (T : Set (EuclideanSpace ℝ (Fin d))) := by
          rw [hg]
          exact ((hcpt P hP).image g.continuous).isBounded
        have hzy : dist z y ≤ Metric.diam (T : Set (EuclideanSpace ℝ (Fin d))) :=
          Metric.dist_le_diam_of_mem hTbdd hzT hyT
        have hdiamT : Metric.diam (T : Set (EuclideanSpace ℝ (Fin d))) = Metric.diam P := by
          rw [hg, g.diam_image]
        have hyx : dist y x < 1 := Metric.mem_ball.mp hyB
        linarith [dist_triangle z y x, hdiam_le P hP]
      have hvol_tile : ∀ T ∈ F,
          v₀ ≤ volume (interior (T : Set (EuclideanSpace ℝ (Fin d)))) := by
        intro T _
        obtain ⟨P, hP, g, hg⟩ := hadm T.1 T.2
        rw [hg]
        change v₀ ≤ volume (interior (g.toHomeomorph '' P))
        rw [← g.toHomeomorph.image_interior]
        change v₀ ≤ volume (g '' interior P)
        rw [volume_image_isometryEquiv]
        exact hv₀_le P hP
      have hdisj : (F : Set 𝒯.tiles).PairwiseDisjoint
          fun T : 𝒯.tiles ↦ interior (T : Set (EuclideanSpace ℝ (Fin d))) := by
        intro T₁ _ T₂ _ hne
        exact 𝒯.disjoint_interior T₁.2 T₂.2 (fun h ↦ hne (Subtype.ext h))
      have hUnion_sub : (⋃ T ∈ F, interior (T : Set (EuclideanSpace ℝ (Fin d)))) ⊆
          Metric.closedBall x (D + 1) :=
        iUnion₂_subset fun T hTF ↦ interior_subset.trans (hsub_ball T hTF)
      have hbound : (F.card : ℝ≥0∞) * v₀ ≤ M := by
        calc (F.card : ℝ≥0∞) * v₀
            = ∑ _T ∈ F, v₀ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ T ∈ F, volume (interior (T : Set (EuclideanSpace ℝ (Fin d)))) :=
              Finset.sum_le_sum hvol_tile
          _ = volume (⋃ T ∈ F, interior (T : Set (EuclideanSpace ℝ (Fin d)))) :=
              (measure_biUnion_finset hdisj fun _ _ ↦ isOpen_interior.measurableSet).symm
          _ ≤ M := measure_mono hUnion_sub
      by_contra! hge
      have hNle : (N : ℝ≥0∞) * v₀ ≤ (F.card : ℝ≥0∞) * v₀ :=
        mul_le_mul_left (Nat.cast_le.mpr hge) v₀
      exact absurd (hN.trans_le (hNle.trans hbound)) (lt_irrefl M)
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq N
    have := hcard_lt F hFsub
    omega

end EuclideanLocallyFinite

/-! ### Continuum upper bound on morphicity -/

section ContinuumBound

private theorem mk_setOf_isOpen_le_continuum (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] :
    Cardinal.mk {U : Set X | IsOpen U} ≤ Cardinal.continuum := by
  let B := TopologicalSpace.countableBasis X
  let φ : {U : Set X | IsOpen U} → Set B := fun U ↦ {b : B | (b : Set X) ⊆ U.1}
  have hinj : Function.Injective φ := by
    intro U₁ U₂ hφ
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      obtain ⟨b, hbB, hxb, hbU⟩ :=
        (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open hx U₁.2
      have hmem : (⟨b, hbB⟩ : B) ∈ φ U₁ := hbU
      rw [hφ] at hmem
      exact hmem hxb
    · intro hx
      obtain ⟨b, hbB, hxb, hbU⟩ :=
        (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open hx U₂.2
      have hmem : (⟨b, hbB⟩ : B) ∈ φ U₂ := hbU
      rw [← hφ] at hmem
      exact hmem hxb
  have hle1 : Cardinal.mk {U : Set X | IsOpen U} ≤ Cardinal.mk (Set B) :=
    Cardinal.mk_le_of_injective hinj
  have hB : Cardinal.mk B ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr (TopologicalSpace.countable_countableBasis X)
  calc Cardinal.mk {U : Set X | IsOpen U}
      ≤ Cardinal.mk (Set B) := hle1
    _ = (2 : Cardinal) ^ Cardinal.mk B := Cardinal.mk_set (α := B)
    _ ≤ (2 : Cardinal) ^ Cardinal.aleph0 := Cardinal.power_le_power_left (by norm_num) hB
    _ = Cardinal.continuum := Cardinal.two_power_aleph0

private theorem mk_setOf_isClosed_le_continuum (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] :
    Cardinal.mk {F : Set X | IsClosed F} ≤ Cardinal.continuum := by
  let ψ : {F : Set X | IsClosed F} → {U : Set X | IsOpen U} :=
    fun F ↦ ⟨F.1ᶜ, isOpen_compl_iff.mpr F.2⟩
  have hinj : Function.Injective ψ := fun F₁ F₂ h ↦
    Subtype.ext (compl_inj_iff.mp (congrArg Subtype.val h))
  exact (Cardinal.mk_le_of_injective hinj).trans (mk_setOf_isOpen_le_continuum X)

/-- Every second-countable topological space admits at most continuum many topological tilings. -/
theorem mk_topologicalTiling_le_continuum (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] :
    Cardinal.mk (TopologicalTiling X) ≤ Cardinal.continuum := by
  let C := {F : Set X | IsClosed F}
  have hex : ∀ 𝒯 : TopologicalTiling X, ∃ f : ULift.{u} ℕ → Option C,
      ∀ F : C, (F : Set X) ∈ 𝒯.tiles ↔ ∃ n : ULift.{u} ℕ, f n = some F := by
    intro 𝒯
    let S : Set C := {F : C | (F : Set X) ∈ 𝒯.tiles}
    have hS_count : S.Countable :=
      (TopologicalTiling.countable_tiles 𝒯).preimage Subtype.coe_injective
    rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
    · refine ⟨fun _ ↦ none, fun F ↦ ?_⟩
      have hF : F ∉ S := by rw [hS_empty]; exact Set.notMem_empty F
      simp only [mem_ofPred_eq, S] at hF
      simp [hF]
    · obtain ⟨g, hg⟩ := hS_count.exists_eq_range hS_ne
      refine ⟨fun n ↦ some (g n.down), fun F ↦ ?_⟩
      change F ∈ S ↔ _
      rw [hg]
      simp only [mem_range, Option.some.injEq]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k⟩, hk⟩, fun ⟨n, hn⟩ ↦ ⟨n.down, hn⟩⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro 𝒯₁ 𝒯₂ heq
    ext T
    constructor
    · intro hT
      have hF : ∃ n, f 𝒯₁ n = some ⟨T, 𝒯₁.isClosed_mem T hT⟩ :=
        (hf 𝒯₁ ⟨T, 𝒯₁.isClosed_mem T hT⟩).mp hT
      rw [heq] at hF
      exact (hf 𝒯₂ ⟨T, 𝒯₁.isClosed_mem T hT⟩).mpr hF
    · intro hT
      have hF : ∃ n, f 𝒯₂ n = some ⟨T, 𝒯₂.isClosed_mem T hT⟩ :=
        (hf 𝒯₂ ⟨T, 𝒯₂.isClosed_mem T hT⟩).mp hT
      rw [← heq] at hF
      exact (hf 𝒯₁ ⟨T, 𝒯₂.isClosed_mem T hT⟩).mpr hF
  have hC : Cardinal.mk C ≤ Cardinal.continuum := mk_setOf_isClosed_le_continuum X
  have hopt : Cardinal.mk (Option C) ≤ Cardinal.continuum := by
    calc Cardinal.mk (Option C)
        = Cardinal.mk C + 1 := Cardinal.mk_option (α := C)
      _ ≤ Cardinal.continuum + 1 := add_le_add_left hC 1
      _ = Cardinal.continuum := Cardinal.continuum_add_nat 1
  have hnat : Cardinal.mk (ULift.{u} ℕ) = Cardinal.aleph0 :=
    Cardinal.mk_eq_aleph0 (ULift.{u} ℕ)
  calc Cardinal.mk (TopologicalTiling X)
      ≤ Cardinal.mk (ULift.{u} ℕ → Option C) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.mk (Option C) ^ Cardinal.mk (ULift.{u} ℕ) := by simp
    _ = Cardinal.mk (Option C) ^ Cardinal.aleph0 := by rw [hnat]
    _ ≤ Cardinal.continuum ^ Cardinal.aleph0 := Cardinal.power_le_power_right hopt
    _ = Cardinal.continuum := Cardinal.continuum_power_aleph0

/-- Every protoset in a second-countable pseudometric space has morphic cardinality at most the
continuum. -/
theorem morphicCard_le_continuum_of_secondCountable (X : Type*) [PseudoMetricSpace X]
    [SecondCountableTopology X] (ps : Set (Set X)) :
    morphicCard X ps ≤ Cardinal.continuum := by
  calc morphicCard X ps
      = Cardinal.mk (CongruenceClass X ps) := rfl
    _ ≤ Cardinal.mk {𝒯 : TopologicalTiling X // IsAdmittedBy 𝒯 ps} :=
        Cardinal.mk_le_of_surjective Quotient.mk_surjective
    _ ≤ Cardinal.mk (TopologicalTiling X) :=
        Cardinal.mk_le_of_injective Subtype.coe_injective
    _ ≤ Cardinal.continuum := mk_topologicalTiling_le_continuum X

/-- Every protoset in `EuclideanSpace ℝ (Fin d)` has morphic cardinality at most the continuum. -/
theorem morphicCard_le_continuum (d : ℕ) (ps : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    morphicCard (EuclideanSpace ℝ (Fin d)) ps ≤ Cardinal.continuum :=
  morphicCard_le_continuum_of_secondCountable (EuclideanSpace ℝ (Fin d)) ps

end ContinuumBound

/-! ### Concrete morphicity witnesses on `ℝ` -/

section RealWitnesses

open scoped EquivariantTiling

private def realAddRight (c : ℝ) : ℝ ≃ᵢ ℝ where
  toEquiv := Equiv.addRight c
  isometry_toFun := isometry_add_right c

private theorem realAddRight_apply (c x : ℝ) : realAddRight c x = x + c := rfl

private def realNeg : ℝ ≃ᵢ ℝ where
  toEquiv := Equiv.neg ℝ
  isometry_toFun := isometry_neg

private theorem realNeg_apply (x : ℝ) : realNeg x = -x := rfl

/-- The integer unit-interval tiling `EquivariantTiling.intIntervalTiling` of `ℝ` is admitted by
the singleton protoset `{Set.Icc (0 : ℝ) 1}`. -/
theorem isAdmittedBy_intIntervalTiling :
    IsAdmittedBy EquivariantTiling.intIntervalTiling.toTopologicalTiling {Set.Icc (0 : ℝ) 1} := by
  intro T hT
  obtain ⟨n, rfl⟩ := EquivariantTiling.mem_intIntervalTiling_tiles_iff.mp hT
  refine ⟨Set.Icc (0 : ℝ) 1, rfl, realAddRight (n : ℝ), ?_⟩
  ext x
  simp only [mem_image, realAddRight_apply, mem_Icc]
  constructor
  · rintro ⟨hx₁, hx₂⟩
    exact ⟨x - (n : ℝ), ⟨by linarith, by linarith⟩, by ring⟩
  · rintro ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩

/-- The unit interval `[0, 1]` admits at least one tiling congruence class on `ℝ`. -/
theorem one_le_morphicCard_unitInterval :
    1 ≤ morphicCard ℝ {Set.Icc (0 : ℝ) 1} := by
  rw [morphicCard, Cardinal.one_le_iff_pos, pos_iff_ne_zero, Cardinal.mk_ne_zero_iff]
  exact ⟨Quotient.mk (congruenceSetoid ℝ {Set.Icc (0 : ℝ) 1})
    ⟨EquivariantTiling.intIntervalTiling.toTopologicalTiling, isAdmittedBy_intIntervalTiling⟩⟩

private theorem isometryEquiv_real_image_Icc (g : ℝ ≃ᵢ ℝ) :
    ∃ a : ℝ, g '' Set.Icc (0 : ℝ) 1 = Set.Icc a (a + 1) := by
  let u : ℝ := g 1 - g 0
  have hu_abs : |u| = 1 := by
    have hdist : dist (g 1) (g 0) = dist (1 : ℝ) 0 := g.dist_eq 1 0
    simpa [u, Real.dist_eq] using hdist
  have hsq : ∀ x : ℝ, (g x - g 0) ^ 2 = x ^ 2 ∧ (g x - g 1) ^ 2 = (x - 1) ^ 2 := by
    intro x
    have h0 : |g x - g 0| = |x| := by
      simpa [Real.dist_eq] using g.dist_eq x 0
    have h1 : |g x - g 1| = |x - 1| := by
      simpa [Real.dist_eq] using g.dist_eq x 1
    exact ⟨by rw [← sq_abs, h0, sq_abs], by rw [← sq_abs, h1, sq_abs]⟩
  have hlin : ∀ x : ℝ, g x = g 0 + u * x := by
    intro x
    obtain ⟨h0, h1⟩ := hsq x
    have hu2 : u ^ 2 = 1 := by
      rw [← sq_abs, hu_abs, one_pow]
    have hdiff : u * (g x - g 0) = x := by
      have : 2 * u * (g x - g 0) - u ^ 2 = 2 * x - 1 := by
        have hg1 : g 1 = g 0 + u := by simp [u]
        rw [hg1] at h1
        linarith
      rw [hu2] at this
      linarith
    have := congrArg (u * ·) hdiff
    have heq : u * (u * (g x - g 0)) = u ^ 2 * (g x - g 0) := by ring
    rw [heq, hu2, one_mul] at this
    linarith
  rcases abs_eq (zero_le_one' ℝ) |>.mp hu_abs with hu1 | hu1
  · refine ⟨g 0, ?_⟩
    ext y
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
      rw [hlin x, hu1]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy₁, hy₂⟩
      refine ⟨y - g 0, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hlin, hu1]
      ring
  · refine ⟨g 0 - 1, ?_⟩
    ext y
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
      rw [hlin x, hu1]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy₁, hy₂⟩
      refine ⟨g 0 - y, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hlin, hu1]
      ring

private theorem unitInterval_step_right {𝒯 : TopologicalTiling ℝ}
    (hadm : ∀ T ∈ 𝒯.tiles, ∃ a : ℝ, T = Set.Icc a (a + 1)) {b : ℝ}
    (hb : Set.Icc b (b + 1) ∈ 𝒯.tiles) :
    Set.Icc (b + 1) (b + 2) ∈ 𝒯.tiles := by
  have hmid_in : ∀ {T : Set ℝ} {z : ℝ}, T ∈ 𝒯.tiles → z ∈ T →
      b + 1 < z → z < b + 3 / 2 → b + 3 / 2 ∈ interior T := by
    intro T z hT hzT hz1 hz2
    obtain ⟨r, rfl⟩ := hadm T hT
    have hne : Set.Icc r (r + 1) ≠ Set.Icc b (b + 1) := by
      intro heq
      have hzb : z ∈ Set.Icc b (b + 1) := heq ▸ hzT
      linarith [hzb.2]
    have hdisj : Disjoint (interior (Set.Icc r (r + 1))) (interior (Set.Icc b (b + 1))) :=
      𝒯.disjoint_interior hT hb hne
    rw [interior_Icc, interior_Icc] at hdisj
    have hbr : b + 1 ≤ r := by
      by_contra! hlt
      have hzr := hzT
      have hmax_lt : max b r < min (b + 1) (r + 1) := by
        simp only [lt_min_iff, max_lt_iff]
        exact ⟨⟨by linarith, hlt⟩, ⟨by linarith [hzr.2], by linarith⟩⟩
      let w : ℝ := (max b r + min (b + 1) (r + 1)) / 2
      have hw_gt : max b r < w := by dsimp only [w]; linarith
      have hw_lt : w < min (b + 1) (r + 1) := by dsimp only [w]; linarith
      have hw1 : w ∈ Set.Ioo r (r + 1) :=
        ⟨(le_max_right b r).trans_lt hw_gt, hw_lt.trans_le (min_le_right _ _)⟩
      have hw2 : w ∈ Set.Ioo b (b + 1) :=
        ⟨(le_max_left b r).trans_lt hw_gt, hw_lt.trans_le (min_le_left _ _)⟩
      exact Set.disjoint_left.mp hdisj hw1 hw2
    rw [interior_Icc]
    exact ⟨by linarith [hzT.1], by linarith⟩
  obtain ⟨T₁, hT₁, hyT₁⟩ := 𝒯.exists_mem_tile (b + 5 / 4)
  have hmid₁ : b + 3 / 2 ∈ interior T₁ :=
    hmid_in hT₁ hyT₁ (by linarith) (by linarith)
  obtain ⟨c, rfl⟩ := hadm T₁ hT₁
  have hbc : b + 1 ≤ c := by
    have hne : Set.Icc c (c + 1) ≠ Set.Icc b (b + 1) := by
      intro heq
      have : b + 5 / 4 ∈ Set.Icc b (b + 1) := heq ▸ hyT₁
      linarith [this.2]
    have hdisj := 𝒯.disjoint_interior hT₁ hb hne
    rw [interior_Icc, interior_Icc] at hdisj
    by_contra! hlt
    have hmax_lt : max b c < min (b + 1) (c + 1) := by
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨by linarith, hlt⟩, ⟨by linarith [hyT₁.2], by linarith⟩⟩
    let w : ℝ := (max b c + min (b + 1) (c + 1)) / 2
    have hw_gt : max b c < w := by dsimp only [w]; linarith
    have hw_lt : w < min (b + 1) (c + 1) := by dsimp only [w]; linarith
    exact Set.disjoint_left.mp hdisj
      ⟨(le_max_right b c).trans_lt hw_gt, hw_lt.trans_le (min_le_right _ _)⟩
      ⟨(le_max_left b c).trans_lt hw_gt, hw_lt.trans_le (min_le_left _ _)⟩
  have hcb : c ≤ b + 1 := by
    by_contra! hlt
    let ε : ℝ := min ((c - (b + 1)) / 2) (1 / 4)
    have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε_lt : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨T₂, hT₂, hzT₂⟩ := 𝒯.exists_mem_tile (b + 1 + ε)
    have hmid₂ : b + 3 / 2 ∈ interior T₂ :=
      hmid_in hT₂ hzT₂ (by linarith) (by linarith)
    have heq : T₂ = Set.Icc c (c + 1) := 𝒯.eq_of_mem_interior hT₂ hT₁ hmid₂ hmid₁
    have hzT₁ : b + 1 + ε ∈ Set.Icc c (c + 1) := heq ▸ hzT₂
    have hle : ε ≤ (c - (b + 1)) / 2 := min_le_left _ _
    linarith [hzT₁.1]
  have hceq : c = b + 1 := le_antisymm hcb hbc
  rw [hceq] at hT₁
  have heq2 : b + 1 + 1 = b + 2 := by ring
  rwa [heq2] at hT₁

private theorem unitInterval_step_left {𝒯 : TopologicalTiling ℝ}
    (hadm : ∀ T ∈ 𝒯.tiles, ∃ a : ℝ, T = Set.Icc a (a + 1)) {b : ℝ}
    (hb : Set.Icc b (b + 1) ∈ 𝒯.tiles) :
    Set.Icc (b - 1) b ∈ 𝒯.tiles := by
  have hadm_neg : ∀ T ∈ (map 𝒯 realNeg).tiles, ∃ a : ℝ, T = Set.Icc a (a + 1) := by
    intro T hT
    rw [map_tiles] at hT
    rcases hT with ⟨S, hS, rfl⟩
    obtain ⟨a, rfl⟩ := hadm S hS
    refine ⟨-a - 1, ?_⟩
    ext x
    simp only [mem_image, realNeg_apply, mem_Icc]
    exact ⟨fun ⟨y, ⟨hy₁, hy₂⟩, hy⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hx₁, hx₂⟩ ↦ ⟨-x, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hb_neg : Set.Icc (-b - 1) ((-b - 1) + 1) ∈ (map 𝒯 realNeg).tiles := by
    rw [map_tiles]
    refine ⟨Set.Icc b (b + 1), hb, ?_⟩
    ext x
    simp only [mem_image, realNeg_apply, mem_Icc]
    exact ⟨fun ⟨y, ⟨hy₁, hy₂⟩, hy⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hx₁, hx₂⟩ ↦ ⟨-x, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hright := unitInterval_step_right hadm_neg hb_neg
  have himg : realNeg '' Set.Icc ((-b - 1) + 1) ((-b - 1) + 2) ∈
      (map (map 𝒯 realNeg) realNeg).tiles := by
    rw [map_tiles]
    exact ⟨_, hright, rfl⟩
  have hmap : map (map 𝒯 realNeg) realNeg = 𝒯 := by
    ext T
    rw [map_tiles, map_tiles]
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      have hss : realNeg '' (realNeg '' S) = S := by
        rw [Set.image_image]
        ext x
        simp [realNeg_apply]
      rwa [hss]
    · intro hT
      refine ⟨realNeg '' T, ⟨T, hT, rfl⟩, ?_⟩
      rw [Set.image_image]
      ext x
      simp [realNeg_apply]
  rw [hmap] at himg
  have heq : realNeg '' Set.Icc ((-b - 1) + 1) ((-b - 1) + 2) = Set.Icc (b - 1) b := by
    ext x
    simp only [mem_image, realNeg_apply, mem_Icc]
    exact ⟨fun ⟨y, ⟨hy₁, hy₂⟩, hy⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hx₁, hx₂⟩ ↦ ⟨-x, ⟨by linarith, by linarith⟩, by ring⟩⟩
  rwa [heq] at himg

/-- The singleton unit-interval protoset `{[0, 1]}` on `ℝ` is $1$-morphic (monomorphic). -/
theorem isMMorphic_unitInterval : IsMMorphic ℝ {Set.Icc (0 : ℝ) 1} 1 := by
  rw [isMMorphic_one_iff]
  refine ⟨⟨fun q₁ q₂ ↦ ?_⟩, ?_⟩
  · induction q₁ using Quotient.inductionOn with
    | h 𝒯₁ =>
      induction q₂ using Quotient.inductionOn with
      | h 𝒯₂ =>
        have hcongr : ∀ 𝒯 : TopologicalTiling ℝ, IsAdmittedBy 𝒯 {Set.Icc (0 : ℝ) 1} →
            Congruent 𝒯 EquivariantTiling.intIntervalTiling.toTopologicalTiling := by
          intro 𝒯 hadm
          have htile_form : ∀ T ∈ 𝒯.tiles, ∃ a : ℝ, T = Set.Icc a (a + 1) := by
            intro T hT
            obtain ⟨P, hP, g, rfl⟩ := hadm T hT
            rw [Set.mem_singleton_iff.mp hP]
            exact isometryEquiv_real_image_Icc g
          obtain ⟨T₀, hT₀, _⟩ := 𝒯.exists_mem_tile 0
          obtain ⟨a, ha⟩ := htile_form T₀ hT₀
          rw [ha] at hT₀
          have hall_int : ∀ n : ℤ, Set.Icc (a + n) (a + n + 1) ∈ 𝒯.tiles := by
            intro n
            induction n using Int.induction_on with
            | zero => simpa using hT₀
            | succ k ih =>
              have hstep := unitInterval_step_right htile_form ih
              have heq : Set.Icc (a + (((k : ℤ) + 1 : ℤ) : ℝ))
                  (a + (((k : ℤ) + 1 : ℤ) : ℝ) + 1) =
                  Set.Icc ((a + (k : ℝ)) + 1) ((a + (k : ℝ)) + 2) := by
                congr 1 <;> push_cast <;> ring
              rw [heq]
              exact hstep
            | pred k ih =>
              have hstep := unitInterval_step_left htile_form ih
              have heq : Set.Icc (a + (((-k : ℤ) - 1 : ℤ) : ℝ))
                  (a + (((-k : ℤ) - 1 : ℤ) : ℝ) + 1) =
                  Set.Icc ((a + (-k : ℤ)) - 1) (a + (-k : ℤ)) := by
                congr 1 <;> push_cast <;> ring
              rw [heq]
              exact hstep
          have htiles_eq : 𝒯.tiles = Set.range fun n : ℤ ↦ Set.Icc (a + n) (a + n + 1) := by
            ext T
            constructor
            · intro hT
              obtain ⟨c, rfl⟩ := htile_form T hT
              let n : ℤ := ⌊c - a⌋
              have hn_le : (n : ℝ) ≤ c - a := Int.floor_le (c - a)
              have hlt_n : c - a < (n : ℝ) + 1 := Int.lt_floor_add_one (c - a)
              let w : ℝ := (c + min (c + 1) (a + (n : ℝ) + 1)) / 2
              have hc_lt : c < min (c + 1) (a + (n : ℝ) + 1) :=
                lt_min (by linarith) (by linarith)
              have han_lt : a + (n : ℝ) < min (c + 1) (a + (n : ℝ) + 1) :=
                lt_min (by linarith) (by linarith)
              have hw_gt1 : c < w := by dsimp only [w]; linarith
              have hw_gt2 : a + (n : ℝ) < w := by dsimp only [w]; linarith
              have hw_lt : w < min (c + 1) (a + (n : ℝ) + 1) := by dsimp only [w]; linarith
              have hw₁ : w ∈ interior (Set.Icc c (c + 1)) := by
                rw [interior_Icc]
                exact ⟨hw_gt1, hw_lt.trans_le (min_le_left _ _)⟩
              have hw₂ : w ∈ interior (Set.Icc (a + n) (a + n + 1)) := by
                rw [interior_Icc]
                exact ⟨hw_gt2, hw_lt.trans_le (min_le_right _ _)⟩
              exact ⟨n, (𝒯.eq_of_mem_interior hT (hall_int n) hw₁ hw₂).symm⟩
            · rintro ⟨n, rfl⟩
              exact hall_int n
          refine ⟨realAddRight (-a), ?_⟩
          rw [htiles_eq]
          ext T
          simp only [mem_image, mem_range, realAddRight_apply]
          change (∃ n : ℤ, Set.Icc (n : ℝ) ((n : ℝ) + 1) = T) ↔
            ∃ S, (∃ n : ℤ, Set.Icc (a + n) (a + n + 1) = S) ∧ (fun y ↦ y + -a) '' S = T
          constructor
          · rintro ⟨n, rfl⟩
            refine ⟨Set.Icc (a + n) (a + n + 1), ⟨n, rfl⟩, ?_⟩
            ext x
            simp only [mem_image, mem_Icc]
            exact ⟨fun ⟨y, ⟨hy₁, hy₂⟩, hy⟩ ↦ ⟨by linarith, by linarith⟩,
              fun ⟨hx₁, hx₂⟩ ↦ ⟨x + a, ⟨by linarith, by linarith⟩, by ring⟩⟩
          · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
            refine ⟨n, ?_⟩
            ext x
            simp only [mem_image, mem_Icc]
            exact ⟨fun ⟨hx₁, hx₂⟩ ↦ ⟨x + a, ⟨by linarith, by linarith⟩, by ring⟩,
              fun ⟨y, ⟨hy₁, hy₂⟩, hy⟩ ↦ ⟨by linarith, by linarith⟩⟩
        exact Quotient.sound ((hcongr 𝒯₁.1 𝒯₁.2).trans (hcongr 𝒯₂.1 𝒯₂.2).symm)
  · exact ⟨Quotient.mk _ ⟨EquivariantTiling.intIntervalTiling.toTopologicalTiling,
      isAdmittedBy_intIntervalTiling⟩⟩

/-- The empty protoset on `ℝ` is $0$-morphic. -/
theorem isMMorphic_empty : IsMMorphic ℝ (∅ : Set (Set ℝ)) 0 := by
  rw [isMMorphic_iff, morphicCard, Cardinal.mk_eq_zero_iff]
  refine ⟨fun q ↦ ?_⟩
  induction q using Quotient.inductionOn with
  | h 𝒯 =>
    obtain ⟨T, hT⟩ := 𝒯.1.nonempty_tiles
    obtain ⟨P, hP, _⟩ := 𝒯.2 T hT
    exact Set.notMem_empty P hP

/-- The two-interval protoset `{[0, 1], [0, 2]}` on `ℝ` has morphic cardinality at least `2`. -/
theorem two_le_morphicCard_unitAndDoubleInterval :
    2 ≤ morphicCard ℝ {Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 2} := by
  let scaleTwo : ℝ ≃ₜ ℝ :=
    { toFun := fun x ↦ 2 * x
      invFun := fun x ↦ x / 2
      left_inv := fun x ↦ by ring
      right_inv := fun x ↦ by ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_id.div_const 2 }
  have hscaleTwo : ∀ x : ℝ, scaleTwo x = 2 * x := fun _ ↦ rfl
  let 𝒯₁ : TopologicalTiling ℝ := EquivariantTiling.intIntervalTiling.toTopologicalTiling
  let 𝒯₂ : TopologicalTiling ℝ := mapHomeomorph 𝒯₁ scaleTwo
  have h₁ : IsAdmittedBy 𝒯₁ {Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 2} :=
    isAdmittedBy_intIntervalTiling.mono (Set.singleton_subset_iff.mpr (by simp))
  have h₂ : IsAdmittedBy 𝒯₂ {Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 2} := by
    intro S hS
    rw [mem_mapHomeomorph_tiles_iff] at hS
    rcases hS with ⟨T, hT, rfl⟩
    change T ∈ EquivariantTiling.intIntervalTiling.tiles at hT
    obtain ⟨n, rfl⟩ := EquivariantTiling.mem_intIntervalTiling_tiles_iff.mp hT
    refine ⟨Set.Icc (0 : ℝ) 2, by simp, realAddRight (2 * (n : ℝ)), ?_⟩
    ext x
    simp only [hscaleTwo, realAddRight_apply, mem_image, mem_Icc]
    constructor
    · rintro ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
      exact ⟨2 * (y - (n : ℝ)), ⟨by linarith, by linarith⟩, by ring⟩
    · rintro ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
      exact ⟨(n : ℝ) + y / 2, ⟨by linarith, by linarith⟩, by ring⟩
  let q₁ : CongruenceClass ℝ {Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 2} := Quotient.mk _ ⟨𝒯₁, h₁⟩
  let q₂ : CongruenceClass ℝ {Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 2} := Quotient.mk _ ⟨𝒯₂, h₂⟩
  have hne : q₁ ≠ q₂ := by
    intro heq
    obtain ⟨g, hg⟩ := Quotient.exact heq
    have h01 : Set.Icc (0 : ℝ) 1 ∈ 𝒯₁.tiles := ⟨0, by simp⟩
    have himg : g '' Set.Icc (0 : ℝ) 1 ∈ 𝒯₂.tiles := by
      rw [hg]
      exact ⟨Set.Icc (0 : ℝ) 1, h01, rfl⟩
    rw [mem_mapHomeomorph_tiles_iff] at himg
    rcases himg with ⟨T, hT, hTeq⟩
    change T ∈ EquivariantTiling.intIntervalTiling.tiles at hT
    obtain ⟨n, rfl⟩ := EquivariantTiling.mem_intIntervalTiling_tiles_iff.mp hT
    have hdiam1 : Metric.diam (g '' Set.Icc (0 : ℝ) 1) = 1 := by
      rw [g.diam_image, Real.diam_Icc (zero_le_one' ℝ)]
      norm_num
    have hscale_img : scaleTwo '' Set.Icc (n : ℝ) ((n : ℝ) + 1) =
        Set.Icc (2 * (n : ℝ)) (2 * (n : ℝ) + 2) := by
      ext x
      simp only [hscaleTwo, mem_image, mem_Icc]
      exact ⟨fun ⟨y, ⟨hy₁, hy₂⟩, hy⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨hx₁, hx₂⟩ ↦ ⟨x / 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hdiam2 : Metric.diam (scaleTwo '' Set.Icc (n : ℝ) ((n : ℝ) + 1)) = 2 := by
      rw [hscale_img, Real.diam_Icc (by linarith)]
      ring
    rw [hTeq, hdiam1] at hdiam2
    norm_num at hdiam2
  have hinj : Function.Injective (fun b : Bool ↦ if b then q₁ else q₂) := by
    intro b₁ b₂ hb
    cases b₁ <;> cases b₂
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb
      exact absurd hb.symm hne
    · simp only [↓reduceIte] at hb
      exact absurd hb hne
    · rfl
  calc (2 : Cardinal)
      = Cardinal.mk Bool := by simp
    _ ≤ Cardinal.mk (CongruenceClass ℝ {Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 2}) :=
        Cardinal.mk_le_of_injective hinj

end RealWitnesses

end PaperLib.TopologicalTiling
