module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.Compactification.EndSpace
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Instances.CantorSet
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import TauCeti.Topology.Homotopy.Isotopy.Basic

/-!
# Noncompact Surface Genus, Planar Ends, and the Kerékjártó–Richards Classification

Topological invariants and classification theory for connected orientable boundaryless surfaces of
finite or infinite topological type:

1. **Embedded simple loops, nonseparating multicurves, and `noncompactSurfaceGenus`**:
   `TopologicalSpace.EmbeddedSimpleLoop`, `TopologicalSpace.IsNonseparatingLoopFamily`, and the
   `ℕ∞`-valued supremum genus `TopologicalSpace.noncompactSurfaceGenus`, with homeomorphism
   invariance (`Homeomorph.noncompactSurfaceGenus_eq`) and subsingleton vanishing
   (`TopologicalSpace.noncompactSurfaceGenus_eq_zero_of_subsingleton`).
2. **Planar vs. genus-accumulated ends (`planarEnds`, `nonPlanarEnds`)**:
   openness of `TopologicalSpace.planarEnds` and closedness/compactness of
   `TopologicalSpace.nonPlanarEnds` in `TauCeti.EndComponents`, cofinal preconnected-complement
   criterion for at most one end (`TopologicalSpace.subsingleton_endComponents_of_cofinal_compl`),
   and full homeomorphism invariance of the nested end pair
   (`Homeomorph.endComponentsHomeomorph`, `Homeomorph.image_nonPlanarEnds_eq`).
3. **Famous infinite-type surface classes and pairwise mutual exclusivity**:
   `TopologicalSpace.IsLochNessMonster`, `TopologicalSpace.IsJacobsLadder`,
   `TopologicalSpace.IsCantorTree`, and `TopologicalSpace.IsBloomingCantorTree`, proved pairwise
   mutually exclusive under standard Lean axioms (`TopologicalSpace.famous_surfaces_disjoint`).
4. **Kerékjártó–Richards classification (`megatheorem`) and Loch Ness uniqueness**:
   `TopologicalSpace.kerekjarto_richards_classification` (Richards 1963, *Trans. Amer. Math. Soc.*
   106, 259–269, Theorem 1) and `@[megatheorem_corollary]` uniqueness up to homeomorphism of each
   famous infinite-type surface class (`Homeomorph.nonempty_of_isLochNessMonster`).
-/

public section
noncomputable section

open CategoryTheory Filter Set Topology
open scoped unitInterval

universe u v

namespace TopologicalSpace

/-! ### 1. Embedded Simple Loops, Multicurves, and `noncompactSurfaceGenus` -/

/-- Embedded simple closed curve `Circle → S` recorded as a continuous topological embedding. -/
structure EmbeddedSimpleLoop (S : Type*) [TopologicalSpace S] where
  /-- Underlying continuous parametrization `Circle → S`. -/
  toContinuousMap : C(Circle, S)
  /-- Topological embedding property of `toContinuousMap`. -/
  isEmbedding : Topology.IsEmbedding toContinuousMap

namespace EmbeddedSimpleLoop

variable {S : Type*} [TopologicalSpace S] {S' : Type*} [TopologicalSpace S']

/-- Image subset `Set.range γ.toContinuousMap ⊆ S` of an embedded simple loop. -/
def image (γ : EmbeddedSimpleLoop S) : Set S :=
  Set.range γ.toContinuousMap

theorem image_def (γ : EmbeddedSimpleLoop S) : γ.image = Set.range γ.toContinuousMap := by rfl

/-- The image of any `EmbeddedSimpleLoop` is compact. -/
theorem isCompact_image (γ : EmbeddedSimpleLoop S) : IsCompact γ.image :=
  isCompact_range γ.toContinuousMap.continuous

/-- The image of any `EmbeddedSimpleLoop` is nonempty. -/
theorem image_nonempty (γ : EmbeddedSimpleLoop S) : γ.image.Nonempty :=
  Set.range_nonempty _

/-- Push forward an `EmbeddedSimpleLoop` along a homeomorphism `e : S ≃ₜ S'`. -/
def mapHomeomorph (e : S ≃ₜ S') (γ : EmbeddedSimpleLoop S) : EmbeddedSimpleLoop S' where
  toContinuousMap := (e : C(S, S')).comp γ.toContinuousMap
  isEmbedding := e.isEmbedding.comp γ.isEmbedding

@[simp]
theorem image_mapHomeomorph (e : S ≃ₜ S') (γ : EmbeddedSimpleLoop S) :
    (γ.mapHomeomorph e).image = e '' γ.image := by
  ext y
  simp [image, mapHomeomorph]

@[simp]
theorem mapHomeomorph_symm_mapHomeomorph (e : S ≃ₜ S') (γ : EmbeddedSimpleLoop S) :
    (γ.mapHomeomorph e).mapHomeomorph e.symm = γ := by
  cases γ
  simp only [mapHomeomorph, mk.injEq]
  ext z
  simp

/-- Isotopy relation (`TauCeti.Isotopic`) between two embedded simple loops in `S`. -/
def Isotopic (γ₁ γ₂ : EmbeddedSimpleLoop S) : Prop :=
  TauCeti.Isotopic γ₁.toContinuousMap γ₂.toContinuousMap

theorem isotopic_refl (γ : EmbeddedSimpleLoop S) : γ.Isotopic γ :=
  TauCeti.Isotopic.refl γ.toContinuousMap γ.isEmbedding

@[symm]
theorem isotopic_symm {γ₁ γ₂ : EmbeddedSimpleLoop S} (h : γ₁.Isotopic γ₂) : γ₂.Isotopic γ₁ :=
  h.symm

@[trans]
theorem isotopic_trans {γ₁ γ₂ γ₃ : EmbeddedSimpleLoop S}
    (h₁₂ : γ₁.Isotopic γ₂) (h₂₃ : γ₂.Isotopic γ₃) : γ₁.Isotopic γ₃ :=
  h₁₂.trans h₂₃

theorem isotopic_mapHomeomorph {γ₁ γ₂ : EmbeddedSimpleLoop S} (e : S ≃ₜ S')
    (h : γ₁.Isotopic γ₂) : (γ₁.mapHomeomorph e).Isotopic (γ₂.mapHomeomorph e) := by
  obtain ⟨F⟩ := TauCeti.isotopic_def.mp h
  refine TauCeti.isotopic_def.mpr
    ⟨⟨⟨⟨fun p ↦ e (F p), e.continuous.comp F.continuous⟩,
      fun z ↦ by change e (F (0, z)) = e (γ₁.toContinuousMap z); rw [F.apply_zero],
      fun z ↦ by change e (F (1, z)) = e (γ₂.toContinuousMap z); rw [F.apply_one]⟩,
      fun t ↦ e.isEmbedding.comp (F.isEmbedding_apply t)⟩⟩

@[simp]
theorem isotopic_mapHomeomorph_iff {γ₁ γ₂ : EmbeddedSimpleLoop S} (e : S ≃ₜ S') :
    (γ₁.mapHomeomorph e).Isotopic (γ₂.mapHomeomorph e) ↔ γ₁.Isotopic γ₂ := by
  refine ⟨fun h ↦ ?_, isotopic_mapHomeomorph e⟩
  have h' := isotopic_mapHomeomorph e.symm h
  simpa using h'

end EmbeddedSimpleLoop

/-- A finite or infinite family of embedded simple loops is a *nonseparating multicurve* if its
members have pairwise disjoint images, belong to pairwise distinct isotopy classes, and their union
has preconnected complement `S \ ⋃ i, (γ i).image`. -/
def IsNonseparatingLoopFamily {ι : Type*} {S : Type*} [TopologicalSpace S]
    (γ : ι → EmbeddedSimpleLoop S) : Prop :=
  (Pairwise fun i j ↦ Disjoint (γ i).image (γ j).image ∧ ¬ (γ i).Isotopic (γ j)) ∧
    IsPreconnected (⋃ i, (γ i).image)ᶜ

theorem IsNonseparatingLoopFamily.mapHomeomorph {ι : Type*} {S S' : Type*}
    [TopologicalSpace S] [TopologicalSpace S'] (e : S ≃ₜ S')
    {γ : ι → EmbeddedSimpleLoop S} (hγ : IsNonseparatingLoopFamily γ) :
    IsNonseparatingLoopFamily (fun i ↦ (γ i).mapHomeomorph e) := by
  refine ⟨fun i j hij ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [EmbeddedSimpleLoop.image_mapHomeomorph, EmbeddedSimpleLoop.image_mapHomeomorph]
    exact Set.disjoint_left.mpr fun _ ⟨x₁, hx₁, hy₁⟩ ⟨x₂, hx₂, hy₂⟩ ↦
      Set.disjoint_left.mp (hγ.1 hij).1 hx₁ (e.injective (hy₁.trans hy₂.symm) ▸ hx₂)
  · rw [EmbeddedSimpleLoop.isotopic_mapHomeomorph_iff]
    exact (hγ.1 hij).2
  · have himg : (⋃ i, ((γ i).mapHomeomorph e).image)ᶜ = e '' (⋃ i, (γ i).image)ᶜ := by
      ext y
      simp only [EmbeddedSimpleLoop.image_mapHomeomorph, ← Set.image_iUnion, Set.mem_compl_iff,
        Set.mem_image]
      constructor
      · intro hy
        refine ⟨e.symm y, fun hmem ↦ hy ⟨e.symm y, hmem, e.apply_symm_apply y⟩,
          e.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩ ⟨x', hx', heq⟩
        exact hx (e.injective heq ▸ hx')
    rw [himg]
    exact hγ.2.image e e.continuous.continuousOn

/-- Topological genus `g(S) ∈ ℕ∞` of a (possibly noncompact) surface `S`, defined as the supremum
of cardinalities `n : ℕ` of finite nonseparating multicurves `Fin n → EmbeddedSimpleLoop S`. -/
def noncompactSurfaceGenus (S : Type*) [TopologicalSpace S] : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∃ γ : Fin n → EmbeddedSimpleLoop S, IsNonseparatingLoopFamily γ), (n : ℕ∞)

theorem noncompactSurfaceGenus_def (S : Type*) [TopologicalSpace S] :
    noncompactSurfaceGenus S =
      ⨆ (n : ℕ) (_ : ∃ γ : Fin n → EmbeddedSimpleLoop S, IsNonseparatingLoopFamily γ),
        (n : ℕ∞) := by rfl

/-- Homeomorphic spaces have identical `noncompactSurfaceGenus`. -/
theorem _root_.Homeomorph.noncompactSurfaceGenus_eq {S : Type u} {S' : Type v}
    [TopologicalSpace S] [TopologicalSpace S'] (e : S ≃ₜ S') :
    noncompactSurfaceGenus S = noncompactSurfaceGenus S' := by
  have hex (n : ℕ) :
      (∃ γ : Fin n → EmbeddedSimpleLoop S, IsNonseparatingLoopFamily γ) ↔
        (∃ γ' : Fin n → EmbeddedSimpleLoop S', IsNonseparatingLoopFamily γ') :=
    ⟨fun ⟨γ, hγ⟩ ↦ ⟨fun i ↦ (γ i).mapHomeomorph e, hγ.mapHomeomorph e⟩,
      fun ⟨γ', hγ'⟩ ↦ ⟨fun i ↦ (γ' i).mapHomeomorph e.symm, hγ'.mapHomeomorph e.symm⟩⟩
  simp only [noncompactSurfaceGenus_def, hex]

/-- On any `Subsingleton` space (e.g. a point or empty space), no topological embedding
`Circle → S` exists, so `noncompactSurfaceGenus S = 0`. -/
theorem noncompactSurfaceGenus_eq_zero_of_subsingleton (S : Type*) [TopologicalSpace S]
    [Subsingleton S] : noncompactSurfaceGenus S = 0 := by
  rw [noncompactSurfaceGenus_def]
  refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun n ↦ ?_) fun r hr ↦ ?_
  · cases n with
    | zero => simp
    | succ m =>
      have hne : ¬ ∃ γ : Fin (m + 1) → EmbeddedSimpleLoop S, IsNonseparatingLoopFamily γ := by
        rintro ⟨γ, -⟩
        have hinj := (γ 0).isEmbedding.injective
        have h1 : (1 : Circle) = (-1 : Circle) := hinj (Subsingleton.elim _ _)
        have h1c : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg Subtype.val h1
        norm_num at h1c
      simp [hne]
  · exact absurd hr (not_lt_zero (a := r))

/-! ### 2. Planar vs. Genus-Accumulated Ends and Homeomorphism Invariance -/

/-- An end `e : TauCeti.EndComponents S` is *planar* if it admits a compact neighborhood complement
component `e.componentSet hK` of genus zero. -/
def IsPlanarEnd {S : Type*} [TopologicalSpace S] (e : TauCeti.EndComponents S) : Prop :=
  ∃ (K : Set S) (hK : IsCompact K), noncompactSurfaceGenus (e.componentSet hK) = 0

/-- Subspace `{e | IsPlanarEnd e}` of planar ends in `TauCeti.EndComponents S`. -/
def planarEnds (S : Type*) [TopologicalSpace S] : Set (TauCeti.EndComponents S) :=
  {e | IsPlanarEnd e}

/-- Subspace `Ends_∞(S) = (planarEnds S)ᶜ` of non-planar ends (ends accumulated by genus). -/
def nonPlanarEnds (S : Type*) [TopologicalSpace S] : Set (TauCeti.EndComponents S) :=
  (planarEnds S)ᶜ

@[simp]
theorem mem_planarEnds_iff {S : Type*} [TopologicalSpace S] {e : TauCeti.EndComponents S} :
    e ∈ planarEnds S ↔ IsPlanarEnd e := Iff.rfl

@[simp]
theorem mem_nonPlanarEnds_iff {S : Type*} [TopologicalSpace S] {e : TauCeti.EndComponents S} :
    e ∈ nonPlanarEnds S ↔ ¬ IsPlanarEnd e := Iff.rfl

/-- `planarEnds S` is open in the end-space topology on `TauCeti.EndComponents S`. -/
theorem isOpen_planarEnds (S : Type*) [TopologicalSpace S] : IsOpen (planarEnds S) := by
  rw [isOpen_iff_forall_mem_open]
  rintro e ⟨K, hK, hgen⟩
  refine ⟨TauCeti.EndComponents.cylinder hK (e.component hK), ?_,
    TauCeti.EndComponents.isOpen_cylinder hK (e.component hK), rfl⟩
  intro e' he'
  rw [TauCeti.EndComponents.mem_cylinder_iff] at he'
  have hset : e'.componentSet hK = e.componentSet hK :=
    Set.Subset.antisymm
      (TauCeti.EndComponents.componentSet_subset_componentSet_iff.mpr he')
      (TauCeti.EndComponents.componentSet_subset_componentSet_iff.mpr he'.symm)
  exact ⟨K, hK, (Homeomorph.setCongr hset).noncompactSurfaceGenus_eq.trans hgen⟩

/-- `nonPlanarEnds S` (`Ends_∞(S)`) is a closed subset of `TauCeti.EndComponents S`. -/
theorem isClosed_nonPlanarEnds (S : Type*) [TopologicalSpace S] : IsClosed (nonPlanarEnds S) :=
  (isOpen_planarEnds S).isClosed_compl

/-- On a preconnected, locally connected, weakly locally compact, σ-compact Hausdorff space `S`,
`nonPlanarEnds S` is compact. -/
theorem isCompact_nonPlanarEnds (S : Type*) [TopologicalSpace S] [T2Space S] [PreconnectedSpace S]
    [LocallyConnectedSpace S] [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S] :
    IsCompact (nonPlanarEnds S) :=
  (isClosed_nonPlanarEnds S).isCompact

/-- **Cofinal connected-complement criterion (`lem:CriterionInfiniteGenus`)**: if every compact set
`K ⊆ S` is contained in a compact set `K' ⊆ S` whose complement `K'ᶜ` is preconnected, then
`TauCeti.EndComponents S` has at most one element (`Subsingleton`). -/
theorem subsingleton_endComponents_of_cofinal_compl {S : Type*} [TopologicalSpace S]
    (hcof : ∀ K : Set S, IsCompact K → ∃ K' : Set S, IsCompact K' ∧ K ⊆ K' ∧ IsPreconnected K'ᶜ) :
    Subsingleton (TauCeti.EndComponents S) := by
  refine ⟨fun e₁ e₂ ↦ TauCeti.EndComponents.ext_component fun K hK ↦ ?_⟩
  obtain ⟨K', hK', hKK', hpre⟩ := hcof K hK
  have : PreconnectedSpace ↥K'ᶜ := isPreconnected_iff_preconnectedSpace.mp hpre
  have heq : e₁.component hK' = e₂.component hK' := Subsingleton.elim _ _
  rw [← e₁.connectedComponentsMap_component hK hK' hKK',
    ← e₂.connectedComponentsMap_component hK hK' hKK', heq]

private theorem componentSet_congr {S : Type*} [TopologicalSpace S] (e : TauCeti.EndComponents S)
    {K₁ K₂ : Set S} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂) (hEq : K₁ = K₂) :
    e.componentSet h₁ = e.componentSet h₂ := by
  subst hEq; rfl

/-- Homeomorphism on spaces of ends `TauCeti.EndComponents S ≃ₜ TauCeti.EndComponents S'` induced
by a homeomorphism `h : S ≃ₜ S'` between weakly locally compact σ-compact spaces. -/
def _root_.Homeomorph.endComponentsHomeomorph {S : Type u} {S' : Type v}
    [TopologicalSpace S] [TopologicalSpace S']
    [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S]
    [WeaklyLocallyCompactSpace S'] [SigmaCompactSpace S']
    (h : S ≃ₜ S') : TauCeti.EndComponents S ≃ₜ TauCeti.EndComponents S' where
  toFun e := e.map (h : C(S, S')) h.isProperMap
  invFun e' := e'.map (h.symm : C(S', S)) h.symm.isProperMap
  left_inv e := by
    dsimp only
    have hcomp : (h.symm : C(S', S)).comp (h : C(S, S')) = ContinuousMap.id S := by
      ext x; simp
    rw [TauCeti.EndComponents.map_comp]
    exact TauCeti.EndComponents.map_eq_of_proper_homotopy e _ (by simp)
      (ContinuousMap.Homotopy.refl _ |>.cast hcomp.symm rfl)
      (by
        have heq : (ContinuousMap.Homotopy.refl (ContinuousMap.id S) |>.cast hcomp.symm rfl :
            I × S → S) = Prod.snd := by ext p; simp
        rw [heq]
        exact isProperMap_snd_of_compactSpace) |>.trans (TauCeti.EndComponents.map_id e)
  right_inv e' := by
    dsimp only
    have hcomp : (h : C(S, S')).comp (h.symm : C(S', S)) = ContinuousMap.id S' := by
      ext y; simp
    rw [TauCeti.EndComponents.map_comp]
    exact TauCeti.EndComponents.map_eq_of_proper_homotopy e' _ (by simp)
      (ContinuousMap.Homotopy.refl _ |>.cast hcomp.symm rfl)
      (by
        have heq : (ContinuousMap.Homotopy.refl (ContinuousMap.id S') |>.cast hcomp.symm rfl :
            I × S' → S') = Prod.snd := by ext p; simp
        rw [heq]
        exact isProperMap_snd_of_compactSpace) |>.trans (TauCeti.EndComponents.map_id e')
  continuous_toFun := TauCeti.EndComponents.continuous_map (h : C(S, S')) h.isProperMap
  continuous_invFun := TauCeti.EndComponents.continuous_map (h.symm : C(S', S)) h.symm.isProperMap

@[simp]
theorem _root_.Homeomorph.endComponentsHomeomorph_apply {S : Type u} {S' : Type v}
    [TopologicalSpace S] [TopologicalSpace S']
    [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S]
    [WeaklyLocallyCompactSpace S'] [SigmaCompactSpace S']
    (h : S ≃ₜ S') (e : TauCeti.EndComponents S) :
    h.endComponentsHomeomorph e = e.map (h : C(S, S')) h.isProperMap := by rfl

@[simp]
theorem _root_.Homeomorph.endComponentsHomeomorph_symm {S : Type u} {S' : Type v}
    [TopologicalSpace S] [TopologicalSpace S']
    [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S]
    [WeaklyLocallyCompactSpace S'] [SigmaCompactSpace S']
    (h : S ≃ₜ S') :
    h.endComponentsHomeomorph.symm = h.symm.endComponentsHomeomorph := by
  ext e'; rfl

private theorem isPlanarEnd_endComponentsHomeomorph {S : Type u} {S' : Type v}
    [TopologicalSpace S] [TopologicalSpace S']
    [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S]
    [WeaklyLocallyCompactSpace S'] [SigmaCompactSpace S']
    (h : S ≃ₜ S') {e : TauCeti.EndComponents S} (he : IsPlanarEnd e) :
    IsPlanarEnd (h.endComponentsHomeomorph e) := by
  obtain ⟨K, hK, hgen⟩ := he
  let L : Set S' := h '' K
  have hL : IsCompact L := hK.image h.continuous
  refine ⟨L, hL, ?_⟩
  have hpre : (h : C(S, S')) ⁻¹' L = K := h.injective.preimage_image K
  have hsub1 : h '' e.componentSet hK ⊆ (h.endComponentsHomeomorph e).componentSet hL := by
    have hs := e.image_componentSet_subset_componentSet_map (h : C(S, S')) h.isProperMap hL
    rwa [componentSet_congr e _ hK hpre, ← Homeomorph.endComponentsHomeomorph_apply] at hs
  have hsub2 : h.symm '' (h.endComponentsHomeomorph e).componentSet hL ⊆
      e.componentSet hK := by
    have hpre2 : (h.symm : C(S', S)) ⁻¹' K = L := by
      ext y
      refine ⟨fun hy ↦ ⟨h.symm y, hy, h.apply_symm_apply y⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      change h.symm (h x) ∈ K
      rwa [h.symm_apply_apply]
    have hs := (h.endComponentsHomeomorph e).image_componentSet_subset_componentSet_map
      (h.symm : C(S', S)) h.symm.isProperMap hK
    rw [componentSet_congr _ _ hL hpre2, ← Homeomorph.endComponentsHomeomorph_apply,
      ← Homeomorph.endComponentsHomeomorph_symm, Homeomorph.symm_apply_apply] at hs
    exact hs
  have heq_set : (h.endComponentsHomeomorph e).componentSet hL = h '' e.componentSet hK := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_) hsub1
    exact ⟨h.symm y, hsub2 ⟨y, hy, rfl⟩, h.apply_symm_apply y⟩
  rw [(Homeomorph.setCongr heq_set).noncompactSurfaceGenus_eq,
    ← (h.image (e.componentSet hK)).noncompactSurfaceGenus_eq, hgen]

/-- Any homeomorphism `h : S ≃ₜ S'` maps `nonPlanarEnds S` bijectively onto `nonPlanarEnds S'`
(the "only if" direction of the Kerékjártó–Richards theorem). -/
theorem _root_.Homeomorph.image_nonPlanarEnds_eq {S : Type u} {S' : Type v}
    [TopologicalSpace S] [TopologicalSpace S']
    [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S]
    [WeaklyLocallyCompactSpace S'] [SigmaCompactSpace S']
    (h : S ≃ₜ S') :
    h.endComponentsHomeomorph '' nonPlanarEnds S = nonPlanarEnds S' := by
  ext e'
  simp only [Set.mem_image, mem_nonPlanarEnds_iff]
  constructor
  · rintro ⟨e, he, rfl⟩ hpl
    apply he
    have h1 := isPlanarEnd_endComponentsHomeomorph h.symm hpl
    rwa [← Homeomorph.endComponentsHomeomorph_symm, Homeomorph.symm_apply_apply] at h1
  · intro he'
    refine ⟨h.endComponentsHomeomorph.symm e', fun hpl ↦ he' ?_,
      h.endComponentsHomeomorph.apply_symm_apply e'⟩
    have h1 := isPlanarEnd_endComponentsHomeomorph h hpl
    rwa [Homeomorph.apply_symm_apply] at h1

/-! ### 3. Famous Infinite-Type Surfaces and Pairwise Mutual Exclusivity -/

/-- **Loch Ness monster**: an infinite-genus surface with a unique end (accumulated by genus). -/
def IsLochNessMonster (S : Type*) [TopologicalSpace S] : Prop :=
  noncompactSurfaceGenus S = ⊤ ∧
    Nonempty (Unique (TauCeti.EndComponents S)) ∧
    nonPlanarEnds S = Set.univ

/-- **Jacob's ladder**: an infinite-genus surface with exactly two ends, both accumulated by
genus. -/
def IsJacobsLadder (S : Type*) [TopologicalSpace S] : Prop :=
  noncompactSurfaceGenus S = ⊤ ∧
    Nat.card (TauCeti.EndComponents S) = 2 ∧
    nonPlanarEnds S = Set.univ

/-- **Cantor tree** (genus-zero Cantor surface): a genus-zero surface whose end space is
homeomorphic to the ternary Cantor set `↥cantorSet` and all of whose ends are planar. -/
def IsCantorTree (S : Type*) [TopologicalSpace S] : Prop :=
  noncompactSurfaceGenus S = 0 ∧
    Nonempty (TauCeti.EndComponents S ≃ₜ ↥cantorSet) ∧
    nonPlanarEnds S = ∅

/-- **Blooming Cantor tree**: an infinite-genus surface whose end space is homeomorphic to the
ternary Cantor set `↥cantorSet` and all of whose ends are accumulated by genus. -/
def IsBloomingCantorTree (S : Type*) [TopologicalSpace S] : Prop :=
  noncompactSurfaceGenus S = ⊤ ∧
    Nonempty (TauCeti.EndComponents S ≃ₜ ↥cantorSet) ∧
    nonPlanarEnds S = Set.univ

/-- Any space `E` homeomorphic to `↥cantorSet` contains at least three distinct points
(corresponding to `0`, `1/4`, `3/4 ∈ cantorSet`), so `Nat.card E ≠ 1` and `Nat.card E ≠ 2`. -/
theorem card_ne_one_and_ne_two_of_homeomorph_cantorSet {E : Type*} [TopologicalSpace E]
    (h : E ≃ₜ ↥cantorSet) : ¬ Nonempty (Unique E) ∧ Nat.card E ≠ 2 := by
  let c₀ : ↥cantorSet := ⟨0, zero_mem_cantorSet⟩
  let c₁ : ↥cantorSet := ⟨1 / 4, quarter_mem_cantorSet⟩
  let c₂ : ↥cantorSet := ⟨3 / 4, Set.mem_iInter.mpr fun n ↦ (quarters_mem_preCantorSet n).2⟩
  have hc₀₁ : c₀ ≠ c₁ := by intro heq; have h1 := congrArg Subtype.val heq; norm_num [c₀, c₁] at h1
  have hc₀₂ : c₀ ≠ c₂ := by intro heq; have h1 := congrArg Subtype.val heq; norm_num [c₀, c₂] at h1
  have hc₁₂ : c₁ ≠ c₂ := by intro heq; have h1 := congrArg Subtype.val heq; norm_num [c₁, c₂] at h1
  refine ⟨?_, ?_⟩
  · rintro ⟨hu⟩
    exact hc₀₁ (h.symm.injective (Subsingleton.elim (h.symm c₀) (h.symm c₁)))
  · intro hcard
    have : Finite E := Nat.finite_of_card_ne_zero (by omega)
    let f : Fin 3 → E := ![h.symm c₀, h.symm c₁, h.symm c₂]
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact absurd (by simpa [f] using congrArg h hij) (by assumption)
        | exact absurd (by simpa [f] using (congrArg h hij).symm) (by assumption)
    have hle := Nat.card_le_card_of_injective f hinj
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    omega

/-- **Pairwise mutual exclusivity of the four famous infinite-type surface classes**: none of
`IsLochNessMonster S`, `IsJacobsLadder S`, `IsCantorTree S`, and `IsBloomingCantorTree S` can hold
simultaneously on any topological space `S`. -/
theorem famous_surfaces_disjoint (S : Type*) [TopologicalSpace S] :
    (¬ (IsLochNessMonster S ∧ IsJacobsLadder S)) ∧
      (¬ (IsLochNessMonster S ∧ IsCantorTree S)) ∧
      (¬ (IsLochNessMonster S ∧ IsBloomingCantorTree S)) ∧
      (¬ (IsJacobsLadder S ∧ IsCantorTree S)) ∧
      (¬ (IsJacobsLadder S ∧ IsBloomingCantorTree S)) ∧
      (¬ (IsCantorTree S ∧ IsBloomingCantorTree S)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨_, ⟨hu⟩, _⟩, ⟨_, h2, _⟩⟩
    have h1 : Nat.card (TauCeti.EndComponents S) = 1 := Nat.card_unique
    omega
  · rintro ⟨⟨htop, _, _⟩, ⟨hzero, _, _⟩⟩
    exact ENat.top_ne_zero (htop.symm.trans hzero)
  · rintro ⟨⟨_, hu, _⟩, ⟨_, ⟨hc⟩, _⟩⟩
    exact (card_ne_one_and_ne_two_of_homeomorph_cantorSet hc).1 hu
  · rintro ⟨⟨htop, _, _⟩, ⟨hzero, _, _⟩⟩
    exact ENat.top_ne_zero (htop.symm.trans hzero)
  · rintro ⟨⟨_, h2, _⟩, ⟨_, ⟨hc⟩, _⟩⟩
    exact (card_ne_one_and_ne_two_of_homeomorph_cantorSet hc).2 h2
  · rintro ⟨⟨hzero, _, _⟩, ⟨htop, _, _⟩⟩
    exact ENat.top_ne_zero (htop.symm.trans hzero)

/-! ### 4. Kerékjártó–Richards Classification Theorem and Uniqueness Corollaries -/

/-- **Kerékjártó–Richards Classification of Orientable Surfaces** (B. v. Kerékjártó 1923;
I. Richards, *On the classification of noncompact surfaces*, Trans. Amer. Math. Soc. **106**
(1963), 259–269, Theorem 1): two connected, Hausdorff, second-countable, homologically orientable
boundaryless `2`-manifolds `S` and `S'` are homeomorphic whenever they have the same genus
`noncompactSurfaceGenus S = noncompactSurfaceGenus S'` and there exists a homeomorphism
`hE : TauCeti.EndComponents S ≃ₜ TauCeti.EndComponents S'` mapping `nonPlanarEnds S` onto
`nonPlanarEnds S'`. -/
megatheorem kerekjarto_richards_classification
    {S : Type u} {S' : Type v}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
    [ChartedSpace E S]
    [TopologicalSpace S'] [T2Space S'] [SecondCountableTopology S'] [ConnectedSpace S']
    [ChartedSpace E' S']
    (hdim : Module.finrank ℝ E = 2) (hdim' : Module.finrank ℝ E' = 2)
    (horient : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (horient' : Nonempty (TauCeti.HomologicalOrientation S' E' 2))
    (hgenus : noncompactSurfaceGenus S = noncompactSurfaceGenus S')
    (hends : ∃ hE : TauCeti.EndComponents S ≃ₜ TauCeti.EndComponents S',
      hE '' nonPlanarEnds S = nonPlanarEnds S') :
    Nonempty (S ≃ₜ S')

/-- Any two connected, Hausdorff, second-countable, homologically orientable boundaryless
`2`-manifolds that are Loch Ness monsters are homeomorphic. -/
@[megatheorem_corollary]
theorem _root_.Homeomorph.nonempty_of_isLochNessMonster
    {S : Type u} {S' : Type v}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
    [ChartedSpace E S]
    [TopologicalSpace S'] [T2Space S'] [SecondCountableTopology S'] [ConnectedSpace S']
    [ChartedSpace E' S']
    (hdim : Module.finrank ℝ E = 2) (hdim' : Module.finrank ℝ E' = 2)
    (horient : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (horient' : Nonempty (TauCeti.HomologicalOrientation S' E' 2))
    (hS : IsLochNessMonster S) (hS' : IsLochNessMonster S') :
    Nonempty (S ≃ₜ S') := by
  obtain ⟨hg, ⟨hu⟩, hnp⟩ := hS
  obtain ⟨hg', ⟨hu'⟩, hnp'⟩ := hS'
  refine kerekjarto_richards_classification hdim hdim' horient horient' (hg.trans hg'.symm) ?_
  let eqv : TauCeti.EndComponents S ≃ TauCeti.EndComponents S' :=
    { toFun := fun _ ↦ default
      invFun := fun _ ↦ default
      left_inv := fun x ↦ Subsingleton.elim _ x
      right_inv := fun y ↦ Subsingleton.elim _ y }
  let hE : TauCeti.EndComponents S ≃ₜ TauCeti.EndComponents S' :=
    { eqv with
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  refine ⟨hE, ?_⟩
  rw [hnp, hnp']
  exact Set.image_univ_of_surjective hE.surjective

end TopologicalSpace
