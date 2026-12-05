module

public import PaperLib.Combinatorics.SimpleGraph.Tangle.EdgeEnds
public import PaperLib.Combinatorics.SimpleGraph.Tangle.StronglyProper
public import PaperLib.Topology.Category.DirectedInverseLimit

import PaperLib.Combinatorics.SimpleGraph.Tangle.InfTangle
import PaperLib.Combinatorics.SimpleGraph.KonigRay

/-!
# Edge-Directions, Edge-Tangles, Line-Graph End Identification, and Line-Proper Maps

Under standard Lean axioms, this module develops `SimpleGraph.EdgeDirections G` and
`SimpleGraph.EdgeTangle G`, proves `G.EdgeTangle ≃ₜ G.EdgeDirections` for connected `G`,
establishes `G.EdgeDirections ≃ₜ G.lineGraph.GraphEnd` for all `G`, embeds `G.EdgeEnd` into
`G.EdgeDirections` and `G.lineGraph.GraphEnd` (a homeomorphism when `G` is locally finite), proves
the star-comb dichotomy for edge-directions, and characterizes strongly line-proper homomorphisms.

## Main declarations

* `SimpleGraph.EdgeDirectionComp`, `SimpleGraph.EdgeDirections`,
  `SimpleGraph.EdgeDirections.proj`, `SimpleGraph.EdgeTangle`,
  `SimpleGraph.edgeDirectionCylinder`, `SimpleGraph.edgeDirectionsSpaceBasis`,
  `SimpleGraph.edgeTangleHomeomorphEdgeDirections`,
  `SimpleGraph.compactSpace_edgeDirections_of_connected`,
  `SimpleGraph.edgeDirectionsHomeomorphLineEnd`, `SimpleGraph.edgeEndToDirections`,
  `SimpleGraph.isEmbedding_edgeEndToDirections`, `SimpleGraph.isEmbedding_edgeEndToLineGraphEnd`,
  `SimpleGraph.edgeEndHomeomorphEdgeDirectionsOfLocallyFinite`,
  `SimpleGraph.edgeDirections_ray_or_edgeDominate`, `SimpleGraph.lineGraphMap`,
  `SimpleGraph.Hom.IsStronglyLineProper`,
  `SimpleGraph.Hom.isStronglyLineProper_iff_forall_finite_preimage_of_connected`.
-/

public section
namespace SimpleGraph
open scoped PaperLib.SimpleGraph
universe u v w

/-! ### 1. Edge-Directions and Edge-Tangles -/

section EdgeDirectionsCore
variable {V : Type u} (G : SimpleGraph V)

/-- Discrete wrapper for an infinite connected component of `G \ F`. -/
@[ext] structure EdgeDirectionComp (F : Finset G.edgeSet) : Type u where
  /-- Underlying infinite edge-complement component. -/
  val : G.InfEdgeComponentCompl ↑F

variable {G}
/-- Membership in `G.EdgeDirectionComp F` via the underlying vertex support. -/
instance instSetLikeEdgeDirectionComp {F : Finset G.edgeSet} :
    SetLike (G.EdgeDirectionComp F) V where
  coe C := (C.val : Set V)
  coe_injective _ _ h := EdgeDirectionComp.ext (SetLike.coe_injective h)

lemma EdgeDirectionComp.coe_def {F : Finset G.edgeSet} (C : G.EdgeDirectionComp F) :
    (C : Set V) = (C.val : Set V) := rfl

@[simp, grind =] lemma EdgeDirectionComp.mem_iff {F : Finset G.edgeSet}
    {C : G.EdgeDirectionComp F} {v : V} : v ∈ C ↔ v ∈ C.val.1 := Iff.rfl

/-- Discrete topology on `G.EdgeDirectionComp F`. -/
instance instTopologicalSpaceEdgeDirectionComp {F : Finset G.edgeSet} :
    TopologicalSpace (G.EdgeDirectionComp F) := ⊥

/-- Every factor `G.EdgeDirectionComp F` carries the discrete topology. -/
instance instDiscreteTopologyEdgeDirectionComp {F : Finset G.edgeSet} :
    DiscreteTopology (G.EdgeDirectionComp F) := ⟨rfl⟩

/-- If `G` is connected, then `G.EdgeDirectionComp F` is finite for every finite `F`. -/
theorem finite_edgeDirectionComp_of_connected (hconn : G.Connected) (F : Finset G.edgeSet) :
    Finite (G.EdgeDirectionComp F) :=
  let _ := G.finite_infEdgeComponentCompl_of_connected hconn F.finite_toSet
  Finite.of_injective EdgeDirectionComp.val fun _ _ ↦ EdgeDirectionComp.ext

variable (G)
/-- Edge-directions space of `G`, the inverse limit of discrete spaces `G.EdgeDirectionComp F`. -/
abbrev EdgeDirections : Type u :=
  Topology.DirectedInverseLimit (fun F : Finset G.edgeSet ↦ G.EdgeDirectionComp F)
    (fun _ _ h C ↦ ⟨C.val.hom (Finset.coe_subset.mpr h)⟩)

/-- Ultrafilter edge-tangle space of `G` over finite edge sets `F : Finset G.edgeSet`. -/
abbrev EdgeTangle : Type u :=
  Topology.DirectedInverseLimit
    (fun F : Finset G.edgeSet ↦ Ultrafilter (G.InfEdgeComponentCompl ↑F))
    (fun _ _ h ↦ Ultrafilter.map (InfEdgeComponentCompl.hom (Finset.coe_subset.mpr h)))

variable {G}
/-- The infinite component of `G \ F` selected by an edge-direction `ρ` at `F`. -/
def EdgeDirections.proj (ρ : G.EdgeDirections) (F : Finset G.edgeSet) :
    G.InfEdgeComponentCompl ↑F := (ρ.1 F).val

lemma EdgeDirections.proj_def (ρ : G.EdgeDirections) (F : Finset G.edgeSet) :
    ρ.proj F = (ρ.1 F).val := by rw [proj]

/-- Membership in `ρ.proj F` agrees with membership in the coordinate `ρ.1 F`. -/
theorem EdgeDirections.mem_proj_iff {ρ : G.EdgeDirections} {F : Finset G.edgeSet} {v : V} :
    v ∈ ρ.proj F ↔ v ∈ ρ.1 F := by rw [proj_def]; rfl

/-- Compatibility of `EdgeDirections.proj` with restriction along `F₁ ⊆ F₂`. -/
theorem EdgeDirections.proj_hom (ρ : G.EdgeDirections) {F₁ F₂ : Finset G.edgeSet} (h : F₁ ⊆ F₂) :
    (ρ.proj F₂).hom (Finset.coe_subset.mpr h) = ρ.proj F₁ :=
  congrArg EdgeDirectionComp.val (ρ.bond h)

/-- Shrinking the separator enlarges the selected component support. -/
theorem EdgeDirections.proj_subset_of_subset (ρ : G.EdgeDirections) {F₁ F₂ : Finset G.edgeSet}
    (h : F₁ ⊆ F₂) : (ρ.proj F₂ : Set V) ⊆ (ρ.proj F₁ : Set V) := by
  rw [← ρ.proj_hom h, InfEdgeComponentCompl.coe_def, InfEdgeComponentCompl.coe_def,
    InfEdgeComponentCompl.coe_hom]
  exact (ρ.proj F₂).1.subset_hom (Finset.coe_subset.mpr h)

/-- Extensionality for edge-directions `G.EdgeDirections`. -/
@[ext] theorem EdgeDirections.ext {ρ₁ ρ₂ : G.EdgeDirections}
    (h : ∀ F : Finset G.edgeSet, ρ₁.proj F = ρ₂.proj F) : ρ₁ = ρ₂ :=
  Topology.DirectedInverseLimit.ext fun F ↦ EdgeDirectionComp.ext (h F)

variable (G)
/-- Basic cylinder set `{ρ : G.EdgeDirections | ρ.proj F = C}` in `G.EdgeDirections`. -/
def edgeDirectionCylinder (F : Finset G.edgeSet) (C : G.InfEdgeComponentCompl ↑F) :
    Set G.EdgeDirections := {ρ : G.EdgeDirections | ρ.proj F = C}

lemma edgeDirectionCylinder_def (F : Finset G.edgeSet) (C : G.InfEdgeComponentCompl ↑F) :
    G.edgeDirectionCylinder F C = {ρ : G.EdgeDirections | ρ.proj F = C} := by
  rw [edgeDirectionCylinder]
variable {G}
@[simp, grind =] lemma mem_edgeDirectionCylinder_iff {F : Finset G.edgeSet}
    {C : G.InfEdgeComponentCompl ↑F} {ρ : G.EdgeDirections} :
    ρ ∈ G.edgeDirectionCylinder F C ↔ ρ.proj F = C := by rw [edgeDirectionCylinder_def]; rfl
variable (G)
/-- Family of cylinder sets generating the topology on `G.EdgeDirections`. -/
def edgeDirectionsSpaceBasis : Set (Set G.EdgeDirections) :=
  {s | ∃ (F : Finset G.edgeSet) (C : G.InfEdgeComponentCompl ↑F), s = G.edgeDirectionCylinder F C}

lemma edgeDirectionsSpaceBasis_def : G.edgeDirectionsSpaceBasis =
    {s | ∃ (F : Finset G.edgeSet) (C : G.InfEdgeComponentCompl ↑F),
      s = G.edgeDirectionCylinder F C} := by rw [edgeDirectionsSpaceBasis]

private lemma preimage_coord_singleton (F : Finset G.edgeSet) (C : G.EdgeDirectionComp F) :
    (fun ρ : G.EdgeDirections ↦ ρ.1 F) ⁻¹' {C} = G.edgeDirectionCylinder F C.val := by
  ext ρ; simp [EdgeDirectionComp.ext_iff, EdgeDirections.proj_def]

/-- Every cylinder set `G.edgeDirectionCylinder F C` is open in `G.EdgeDirections`. -/
theorem isOpen_edgeDirectionCylinder (F : Finset G.edgeSet) (C : G.InfEdgeComponentCompl ↑F) :
    IsOpen (G.edgeDirectionCylinder F C) := G.preimage_coord_singleton F ⟨C⟩ ▸
  (isOpen_discrete _).preimage (Topology.DirectedInverseLimit.continuous_proj F)

/-- Every cylinder set `G.edgeDirectionCylinder F C` is closed in `G.EdgeDirections`. -/
theorem isClosed_edgeDirectionCylinder (F : Finset G.edgeSet) (C : G.InfEdgeComponentCompl ↑F) :
    IsClosed (G.edgeDirectionCylinder F C) := G.preimage_coord_singleton F ⟨C⟩ ▸
  isClosed_singleton.preimage (Topology.DirectedInverseLimit.continuous_proj F)

/-- Every cylinder set `G.edgeDirectionCylinder F C` is clopen in `G.EdgeDirections`. -/
theorem isClopen_edgeDirectionCylinder (F : Finset G.edgeSet) (C : G.InfEdgeComponentCompl ↑F) :
    IsClopen (G.edgeDirectionCylinder F C) :=
  ⟨G.isClosed_edgeDirectionCylinder F C, G.isOpen_edgeDirectionCylinder F C⟩

/-- The inverse-limit topology on `G.EdgeDirections` equals `generateFrom` of cylinders. -/
theorem topologicalSpace_edgeDirections_eq_generateFrom :
    (inferInstance : TopologicalSpace G.EdgeDirections) =
      TopologicalSpace.generateFrom G.edgeDirectionsSpaceBasis := by
  refine le_antisymm (le_generateFrom fun _ hs ↦ ?_) (continuous_id_iff_le.mp ?_)
  · rw [edgeDirectionsSpaceBasis_def] at hs; obtain ⟨F, C, rfl⟩ := hs
    exact G.isOpen_edgeDirectionCylinder F C
  · refine (continuous_induced_rng (f := Subtype.val) (g := id)
        (t₁ := TopologicalSpace.generateFrom G.edgeDirectionsSpaceBasis)).mpr <|
      @continuous_pi G.EdgeDirections _ _
        (TopologicalSpace.generateFrom G.edgeDirectionsSpaceBasis) _ _ fun F ↦
        (@continuous_discrete_rng _ G.EdgeDirections
          (TopologicalSpace.generateFrom G.edgeDirectionsSpaceBasis) _ _ _).mpr fun C ↦
      G.preimage_coord_singleton F C ▸ TopologicalSpace.isOpen_generateFrom_of_mem
        (by rw [edgeDirectionsSpaceBasis_def]; exact ⟨F, C.val, rfl⟩)

/-- The cylinder sets `G.edgeDirectionsSpaceBasis` form a basis for `G.EdgeDirections`. -/
theorem isTopologicalBasis_edgeDirectionsSpaceBasis :
    TopologicalSpace.IsTopologicalBasis G.edgeDirectionsSpaceBasis where
  exists_subset_inter := by
    classical
    rintro _ h₁ _ h₂ ρ ⟨hρ₁, hρ₂⟩; rw [edgeDirectionsSpaceBasis_def] at h₁ h₂
    obtain ⟨F₁, _, rfl⟩ := h₁; obtain ⟨F₂, _, rfl⟩ := h₂
    rw [mem_edgeDirectionCylinder_iff] at hρ₁ hρ₂
    refine ⟨G.edgeDirectionCylinder (F₁ ∪ F₂) (ρ.proj (F₁ ∪ F₂)),
      by rw [edgeDirectionsSpaceBasis_def]; exact ⟨_, _, rfl⟩,
      mem_edgeDirectionCylinder_iff.mpr rfl, fun ρ' hρ' ↦ ?_⟩
    simp only [Set.mem_inter_iff, mem_edgeDirectionCylinder_iff] at hρ' ⊢
    exact ⟨by rw [← hρ₁, ← ρ'.proj_hom Finset.subset_union_left, hρ',
        ρ.proj_hom Finset.subset_union_left],
      by rw [← hρ₂, ← ρ'.proj_hom Finset.subset_union_right, hρ',
        ρ.proj_hom Finset.subset_union_right]⟩
  sUnion_eq := Set.eq_univ_iff_forall.mpr fun ρ ↦ ⟨G.edgeDirectionCylinder ∅ (ρ.proj ∅),
    by rw [edgeDirectionsSpaceBasis_def]; exact ⟨∅, ρ.proj ∅, rfl⟩,
    mem_edgeDirectionCylinder_iff.mpr rfl⟩
  eq_generateFrom := G.topologicalSpace_edgeDirections_eq_generateFrom

/-- `G.EdgeDirections` is Hausdorff for every simple graph `G`. -/
theorem t2Space_edgeDirections : T2Space G.EdgeDirections := inferInstance

/-- `G.EdgeDirections` is totally disconnected for every simple graph `G`. -/
theorem totallyDisconnectedSpace_edgeDirections : TotallyDisconnectedSpace G.EdgeDirections :=
  inferInstanceAs (TotallyDisconnectedSpace (Topology.DirectedInverseLimitSet
    (fun F : Finset G.edgeSet ↦ G.EdgeDirectionComp F)
    (fun _ _ h C ↦ ⟨C.val.hom (Finset.coe_subset.mpr h)⟩)))

/-- `G.EdgeTangle` is compact for every simple graph `G`. -/
theorem compactSpace_edgeTangle : CompactSpace G.EdgeTangle :=
  Topology.compactSpace_directedInverseLimit fun _ _ _ ↦
    continuous_generateFrom_iff.mpr fun _ ⟨_, h𝒞⟩ ↦ h𝒞 ▸ ultrafilter_isOpen_basic _

variable {G}
/-- For a connected graph `G`, `G.EdgeDirections` is compact (hence a Stone space). -/
theorem compactSpace_edgeDirections_of_connected (hconn : G.Connected) :
    CompactSpace G.EdgeDirections :=
  let _ := fun F ↦ G.finite_edgeDirectionComp_of_connected hconn F
  Topology.compactSpace_directedInverseLimit fun _ _ _ ↦ continuous_of_discreteTopology

private noncomputable def edgeTangleCoordInv (hconn : G.Connected) (F : Finset G.edgeSet)
    (u : Ultrafilter (G.InfEdgeComponentCompl ↑F)) : G.EdgeDirectionComp F :=
  let _ := G.finite_infEdgeComponentCompl_of_connected hconn F.finite_toSet
  ⟨(Ultrafilter.eq_pure_of_finite u).choose⟩

private lemma pure_edgeTangleCoordInv (hconn : G.Connected) (F : Finset G.edgeSet)
    (u : Ultrafilter (G.InfEdgeComponentCompl ↑F)) :
    pure (edgeTangleCoordInv hconn F u).val = u :=
  let _ := G.finite_infEdgeComponentCompl_of_connected hconn F.finite_toSet
  (Ultrafilter.eq_pure_of_finite u).choose_spec.symm

private lemma edgeTangleCoordInv_pure (hconn : G.Connected) (F : Finset G.edgeSet)
    (C : G.EdgeDirectionComp F) : edgeTangleCoordInv hconn F (pure C.val) = C :=
  EdgeDirectionComp.ext
    (Ultrafilter.pure_injective (pure_edgeTangleCoordInv hconn F (pure C.val)))

/-- For connected `G`, every ultrafilter on `G.InfEdgeComponentCompl F` is principal, giving a
canonical homeomorphism `G.EdgeTangle ≃ₜ G.EdgeDirections`. -/
noncomputable def edgeTangleHomeomorphEdgeDirections (hconn : G.Connected) :
    G.EdgeTangle ≃ₜ G.EdgeDirections where
  toFun := Topology.DirectedInverseLimit.lift (fun F u ↦ edgeTangleCoordInv hconn F (u.1 F))
    fun _ _ h u ↦ EdgeDirectionComp.ext <| Ultrafilter.pure_injective <| by
      change pure ((edgeTangleCoordInv hconn _ (u.1 _)).val.hom (Finset.coe_subset.mpr h)) =
        pure (edgeTangleCoordInv hconn _ (u.1 _)).val
      rw [← Ultrafilter.map_pure, pure_edgeTangleCoordInv, pure_edgeTangleCoordInv, u.bond h]
  invFun := Topology.DirectedInverseLimit.lift (fun F ρ ↦ pure (ρ.proj F)) fun _ _ h ρ ↦ by
    rw [Ultrafilter.map_pure, ρ.proj_hom h]
  left_inv u := Topology.DirectedInverseLimit.ext fun F ↦ pure_edgeTangleCoordInv hconn F (u.1 F)
  right_inv ρ := EdgeDirections.ext fun F ↦
    congrArg EdgeDirectionComp.val (edgeTangleCoordInv_pure hconn F (ρ.1 F))
  continuous_toFun := Topology.DirectedInverseLimit.continuous_lift _ _ fun F ↦ by
    have hcont : Continuous (edgeTangleCoordInv hconn F) := continuous_discrete_rng.mpr fun C ↦ by
      have hpre : edgeTangleCoordInv hconn F ⁻¹' {C} =
          {u : Ultrafilter (G.InfEdgeComponentCompl ↑F) | {C.val} ∈ u} := by
        ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        refine ⟨fun h ↦ by rw [← pure_edgeTangleCoordInv hconn F u, h]; simp, fun h ↦ ?_⟩
        obtain ⟨_, hb, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton C.val) h
        rw [Set.mem_singleton_iff.mp hb, edgeTangleCoordInv_pure]
      exact hpre ▸ ultrafilter_isOpen_basic {C.val}
    exact hcont.comp (Topology.DirectedInverseLimit.continuous_proj F)
  continuous_invFun := Topology.DirectedInverseLimit.continuous_lift _ _ fun F ↦
    (continuous_of_discreteTopology (f := fun C : G.EdgeDirectionComp F ↦ pure C.val)).comp
      (Topology.DirectedInverseLimit.continuous_proj F)

@[simp, grind =] lemma edgeTangleHomeomorphEdgeDirections_symm_apply_proj (hconn : G.Connected)
    (ρ : G.EdgeDirections) (F : Finset G.edgeSet) :
    ((edgeTangleHomeomorphEdgeDirections hconn).symm ρ).1 F = pure (ρ.proj F) := by
  rw [edgeTangleHomeomorphEdgeDirections]; rfl

@[simp, grind =] lemma pure_proj_edgeTangleHomeomorphEdgeDirections (hconn : G.Connected)
    (u : G.EdgeTangle) (F : Finset G.edgeSet) :
    pure ((edgeTangleHomeomorphEdgeDirections hconn u).proj F) = u.1 F := by
  rw [← edgeTangleHomeomorphEdgeDirections_symm_apply_proj hconn _ F, Homeomorph.symm_apply_apply]

end EdgeDirectionsCore

/-! ### 2. Line-Graph End Identification, Embeddings, and Star-Comb Dichotomy -/

section LineGraphAndEdgeEnds
variable {V : Type u} (G : SimpleGraph V)

private lemma lineGraphEnd_hom_component (ω : G.lineGraph.GraphEnd) {F₁ F₂ : Finset G.edgeSet}
    (h : F₁ ⊆ F₂) : (ω.endComponent F₂.finite_toSet).hom (Finset.coe_subset.mpr h) =
      ω.endComponent F₁.finite_toSet := by
  rw [← GraphEnd.toEnd_component, ← GraphEnd.toEnd_component]; exact «end».hom_component ω.toEnd h

private lemma lineGraphEnd_eq_of_finset {ω₁ ω₂ : G.lineGraph.GraphEnd}
    (h : ∀ F : Finset G.edgeSet,
      ω₁.endComponent F.finite_toSet = ω₂.endComponent F.finite_toSet) : ω₁ = ω₂ :=
  GraphEnd.eq_iff_endComponent_eq.mpr fun K hK ↦ by
    let F := hK.toFinset; have hcoe : (F : Set G.edgeSet) = K := hK.coe_toFinset
    have hF := h F; revert hF; generalize F = X at hcoe ⊢; subst hcoe; exact id

private noncomputable def edgeDirectionsToLineEnd (ρ : G.EdgeDirections) : G.lineGraph.GraphEnd :=
  G.lineGraph.graphEndEquivEnd.symm ⟨fun K ↦ (G.infEdgeCompEquivInfLineComp K.unop
    (ρ.proj K.unop)).1, fun {L K} f ↦ by
      have hKL : K.unop ⊆ L.unop := CategoryTheory.le_of_op_hom f
      change (G.infEdgeCompEquivInfLineComp L.unop (ρ.proj L.unop)).1.hom
          (Finset.coe_subset.mpr hKL) = (G.infEdgeCompEquivInfLineComp K.unop (ρ.proj K.unop)).1
      rw [infEdgeCompEquivInfLineComp_hom (G := G) (Finset.coe_subset.mpr hKL), ρ.proj_hom hKL]⟩

private noncomputable def lineEndToEdgeDirections (ω : G.lineGraph.GraphEnd) : G.EdgeDirections :=
  ⟨fun F ↦ ⟨(G.infEdgeCompEquivInfLineComp F).symm
      ⟨ω.endComponent F.finite_toSet, «end».component_infinite ω.toEnd F⟩⟩, fun F₁ F₂ h ↦ by
    apply EdgeDirectionComp.ext; apply (G.infEdgeCompEquivInfLineComp F₁).injective
    apply Subtype.ext; dsimp only [InfEdgeComponentCompl.coe_hom]
    rw [← infEdgeCompEquivInfLineComp_hom (G := G) (Finset.coe_subset.mpr h),
      (G.infEdgeCompEquivInfLineComp F₂).apply_symm_apply,
      (G.infEdgeCompEquivInfLineComp F₁).apply_symm_apply]
    exact G.lineGraphEnd_hom_component ω h⟩

private lemma endComponent_edgeDirectionsToLineEnd (ρ : G.EdgeDirections) (F : Finset G.edgeSet) :
    (G.edgeDirectionsToLineEnd ρ).endComponent F.finite_toSet =
      (G.infEdgeCompEquivInfLineComp F (ρ.proj F)).1 := by
  rw [edgeDirectionsToLineEnd, endComponent_graphEndEquivEnd_symm]; rfl

/-- Canonical homeomorphism `G.EdgeDirections ≃ₜ G.lineGraph.GraphEnd` for every simple `G`. -/
noncomputable def edgeDirectionsHomeomorphLineEnd : G.EdgeDirections ≃ₜ G.lineGraph.GraphEnd where
  toFun := G.edgeDirectionsToLineEnd
  invFun := G.lineEndToEdgeDirections
  left_inv ρ := EdgeDirections.ext fun F ↦ (G.infEdgeCompEquivInfLineComp F).injective <|
    Subtype.ext <| by
      change (G.infEdgeCompEquivInfLineComp F ((G.infEdgeCompEquivInfLineComp F).symm
        ⟨(G.edgeDirectionsToLineEnd ρ).endComponent _,
          «end».component_infinite (G.edgeDirectionsToLineEnd ρ).toEnd F⟩)).1 = _
      rw [(G.infEdgeCompEquivInfLineComp F).apply_symm_apply]
      exact G.endComponent_edgeDirectionsToLineEnd ρ F
  right_inv ω := G.lineGraphEnd_eq_of_finset fun F ↦ by
    rw [G.endComponent_edgeDirectionsToLineEnd]
    exact congrArg Subtype.val ((G.infEdgeCompEquivInfLineComp F).apply_symm_apply _)
  continuous_toFun := continuous_generateFrom_iff.mpr <| by
    rintro _ ⟨F, D, rfl⟩
    by_cases hD : (D : Set G.edgeSet).Infinite
    · let C := (G.infEdgeCompEquivInfLineComp F).symm ⟨D, hD⟩
      have hpre : G.edgeDirectionsToLineEnd ⁻¹' G.lineGraph.endCylinder F D =
          G.edgeDirectionCylinder F C := by
        ext ρ; simp only [Set.mem_preimage, mem_endCylinder_iff, mem_edgeDirectionCylinder_iff,
          G.endComponent_edgeDirectionsToLineEnd]
        rw [show (G.infEdgeCompEquivInfLineComp F (ρ.proj F)).1 = D ↔
          G.infEdgeCompEquivInfLineComp F (ρ.proj F) = ⟨D, hD⟩ from
            (@Subtype.ext_iff _ _ _ ⟨D, hD⟩).symm,
          ← (G.infEdgeCompEquivInfLineComp F).eq_symm_apply]
      exact hpre ▸ G.isOpen_edgeDirectionCylinder F C
    · have hpre : G.edgeDirectionsToLineEnd ⁻¹' G.lineGraph.endCylinder F D = ∅ := by
        ext ρ; simp only [Set.mem_preimage, mem_endCylinder_iff, Set.mem_empty_iff_false,
          iff_false]
        exact fun h ↦ hD (h ▸ «end».component_infinite (G.edgeDirectionsToLineEnd ρ).toEnd F)
      exact hpre ▸ isOpen_empty
  continuous_invFun := by
    refine Topology.DirectedInverseLimit.isInducing_val.continuous_iff.mpr
      (continuous_pi fun F ↦ continuous_discrete_rng.mpr fun C ↦ ?_)
    change IsOpen ((fun ω ↦ (G.lineEndToEdgeDirections ω).1 F) ⁻¹' {C})
    have hpre : (fun ω ↦ (G.lineEndToEdgeDirections ω).1 F) ⁻¹' {C} =
        G.lineGraph.endCylinder F (G.infEdgeCompEquivInfLineComp F C.val).1 := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_endCylinder_iff]
      change (⟨(G.infEdgeCompEquivInfLineComp F).symm
          ⟨ω.endComponent F.finite_toSet, «end».component_infinite ω.toEnd F⟩⟩ :
          G.EdgeDirectionComp F) = C ↔ _
      rw [EdgeDirectionComp.ext_iff, (G.infEdgeCompEquivInfLineComp F).symm_apply_eq,
        Subtype.ext_iff]
    exact hpre ▸ G.lineGraph.isOpen_endCylinder F _

@[simp, grind =] theorem endComponent_edgeDirectionsHomeomorphLineEnd (ρ : G.EdgeDirections)
    (F : Finset G.edgeSet) : (G.edgeDirectionsHomeomorphLineEnd ρ).endComponent F.finite_toSet =
      (G.infEdgeCompEquivInfLineComp F (ρ.proj F)).1 := by
  rw [edgeDirectionsHomeomorphLineEnd]; exact G.endComponent_edgeDirectionsToLineEnd ρ F

@[simp, grind =] theorem proj_edgeDirectionsHomeomorphLineEnd_symm (ω : G.lineGraph.GraphEnd)
    (F : Finset G.edgeSet) : (G.edgeDirectionsHomeomorphLineEnd.symm ω).proj F =
      (G.infEdgeCompEquivInfLineComp F).symm
        ⟨ω.endComponent F.finite_toSet, «end».component_infinite ω.toEnd F⟩ := by
  rw [edgeDirectionsHomeomorphLineEnd, EdgeDirections.proj_def]; rfl

/-- Canonical map sending each edge-end `e : G.EdgeEnd` to its induced edge-direction. -/
noncomputable def edgeEndToDirections (e : G.EdgeEnd) : G.EdgeDirections :=
  ⟨fun F ↦ ⟨⟨e.edgeComponent F.finite_toSet, e.edgeComponent_infinite F.finite_toSet⟩⟩,
    fun _ _ h ↦ EdgeDirectionComp.ext (InfEdgeComponentCompl.ext ((InfEdgeComponentCompl.coe_hom
      _ _).trans (e.hom_edgeComponent (Finset.coe_subset.mpr h) _)))⟩

lemma edgeEndToDirections_def : G.edgeEndToDirections = fun e ↦
    ⟨fun F ↦ ⟨⟨e.edgeComponent F.finite_toSet, e.edgeComponent_infinite F.finite_toSet⟩⟩,
      fun _ _ h ↦ EdgeDirectionComp.ext (InfEdgeComponentCompl.ext ((InfEdgeComponentCompl.coe_hom
        _ _).trans (e.hom_edgeComponent (Finset.coe_subset.mpr h) _)))⟩ := by
  funext e; rw [edgeEndToDirections]

@[simp, grind =] lemma proj_edgeEndToDirections (e : G.EdgeEnd) (F : Finset G.edgeSet) :
    (G.edgeEndToDirections e).proj F =
      ⟨e.edgeComponent F.finite_toSet, e.edgeComponent_infinite F.finite_toSet⟩ := by
  rw [EdgeDirections.proj_def, edgeEndToDirections_def]

@[simp, grind =] theorem edgeDirectionsHomeomorphLineEnd_edgeEndToDirections (e : G.EdgeEnd) :
    G.edgeDirectionsHomeomorphLineEnd (G.edgeEndToDirections e) = e.toLineGraphEnd :=
  G.lineGraphEnd_eq_of_finset fun F ↦ by
    rw [endComponent_edgeDirectionsHomeomorphLineEnd, proj_edgeEndToDirections,
      e.toLineGraphEnd_endComponent F.finite_toSet]

/-- The canonical map `G.edgeEndToDirections : G.EdgeEnd → G.EdgeDirections` is injective. -/
theorem edgeEndToDirections_injective : Function.Injective G.edgeEndToDirections :=
  fun _ _ h ↦ EdgeEnd.toLineGraphEnd_injective <| by
    rw [← G.edgeDirectionsHomeomorphLineEnd_edgeEndToDirections,
      ← G.edgeDirectionsHomeomorphLineEnd_edgeEndToDirections, h]

/-- The canonical map `G.edgeEndToDirections : G.EdgeEnd → G.EdgeDirections` is continuous. -/
@[continuity, fun_prop]
theorem continuous_edgeEndToDirections : Continuous G.edgeEndToDirections := by
  refine Topology.DirectedInverseLimit.isInducing_val.continuous_iff.mpr
    (continuous_pi fun F ↦ continuous_discrete_rng.mpr fun C ↦ ?_)
  change IsOpen ((fun e : G.EdgeEnd ↦ (G.edgeEndToDirections e).1 F) ⁻¹' {C})
  have hpre : (fun e : G.EdgeEnd ↦ (G.edgeEndToDirections e).1 F) ⁻¹' {C} =
      G.edgeEndCylinder F C.val.1 := by
    ext e; simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_edgeEndCylinder_iff]
    rw [edgeEndToDirections_def]; exact EdgeDirectionComp.ext_iff.trans Subtype.ext_iff
  exact hpre ▸ G.isOpen_edgeEndCylinder F C.val.1
variable {G}
/-- `G.edgeEndToDirections : G.EdgeEnd → G.EdgeDirections` is a topological embedding. -/
theorem isEmbedding_edgeEndToDirections : Topology.IsEmbedding G.edgeEndToDirections := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp G.continuous_edgeEndToDirections)
      (le_generateFrom ?_)⟩, G.edgeEndToDirections_injective⟩
  intro s hs; rw [edgeEndSpaceBasis_def] at hs; obtain ⟨F, C, rfl⟩ := hs
  by_cases hC : (C : Set V).Infinite
  · let C' : G.InfEdgeComponentCompl ↑F := ⟨C, hC⟩
    refine ⟨G.edgeDirectionCylinder F C', G.isOpen_edgeDirectionCylinder F C', ?_⟩
    ext e; rw [Set.mem_preimage, mem_edgeDirectionCylinder_iff, proj_edgeEndToDirections,
      mem_edgeEndCylinder_iff]; exact Subtype.ext_iff
  · refine ⟨∅, isOpen_empty, ?_⟩
    ext e; simp only [Set.mem_preimage, Set.mem_empty_iff_false, mem_edgeEndCylinder_iff,
      false_iff]; exact fun heq ↦ hC (heq ▸ e.edgeComponent_infinite F.finite_toSet)

/-- `EdgeEnd.toLineGraphEnd : G.EdgeEnd → G.lineGraph.GraphEnd` is a topological embedding. -/
theorem isEmbedding_edgeEndToLineGraphEnd :
    Topology.IsEmbedding (EdgeEnd.toLineGraphEnd (G := G)) := by
  rw [show (EdgeEnd.toLineGraphEnd (G := G)) =
      G.edgeDirectionsHomeomorphLineEnd ∘ G.edgeEndToDirections from
    funext fun e ↦ (G.edgeDirectionsHomeomorphLineEnd_edgeEndToDirections e).symm]
  exact G.edgeDirectionsHomeomorphLineEnd.isEmbedding.comp isEmbedding_edgeEndToDirections

variable (G)
private def edgeEndpoints (S : Set G.edgeSet) : Set V := ⋃ e ∈ S, {v : V | v ∈ (e : Sym2 V)}

private lemma finite_edgeEndpoints {S : Set G.edgeSet} (hS : S.Finite) :
    (G.edgeEndpoints S).Finite :=
  hS.biUnion fun ⟨e', _⟩ _ ↦ by
    induction e' using Sym2.ind with
    | _ a b => exact ((Set.finite_singleton b).insert a).subset fun _ hx ↦ by simpa using hx

private lemma infinite_edgeEndpoints_of_infinite {E₀ : Set G.edgeSet} (hE₀ : E₀.Infinite) :
    (G.edgeEndpoints E₀).Infinite := by
  intro hfin; have : Finite (G.edgeEndpoints E₀) := hfin.to_subtype
  refine hE₀ ((Set.finite_univ.image (Sym2.map (Subtype.val : G.edgeEndpoints E₀ → V))).preimage
    Subtype.val_injective.injOn |>.subset ?_)
  rintro ⟨e, he⟩ hd; induction e using Sym2.ind with
  | _ a b => exact ⟨s(⟨a, Set.mem_biUnion hd (by simp)⟩, ⟨b, Set.mem_biUnion hd (by simp)⟩),
      trivial, rfl⟩

private lemma lineGraph_induce_reachable_of_walk_avoiding {F : Set G.edgeSet}
    {u w : V} (p : G.Walk u w) (hp : ∀ e ∈ F, e.1 ∉ p.edges) {e₁ e₂ : G.edgeSet}
    (he₁ : e₁ ∉ F) (he₂ : e₂ ∉ F) (hu : u ∈ (e₁ : Sym2 V)) (hw : w ∈ (e₂ : Sym2 V)) :
    (G.lineGraph.induce Fᶜ).Reachable ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ := by
  have hsh : ∀ {a b : G.edgeSet} (ha : a ∉ F) (hb : b ∉ F) {x : V}, x ∈ (a : Sym2 V) →
      x ∈ (b : Sym2 V) → (G.lineGraph.induce Fᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
    fun ha hb _ xa xb ↦ (eq_or_ne _ _).elim (fun h ↦ by subst h; exact Reachable.refl _)
      fun hne ↦ Adj.reachable (lineGraph_adj_iff_exists.mpr ⟨hne, _, xa, xb⟩)
  induction p generalizing e₁ with
  | nil => exact hsh he₁ he₂ hu hw
  | @cons a b _ hadj q ih =>
    let e' : G.edgeSet := ⟨s(a, b), hadj⟩
    exact (hsh he₁ (fun hF ↦ hp e' hF (by simp [e'])) hu (by simp [e'])).trans
      (ih (fun f hf hfq ↦ hp f hf (by simp [hfq])) _ (by simp [e']) hw)

private lemma exists_idx_avoiding {B : Set V} (hB : B.Finite) (P : V → ℕ → Prop)
    (hP : ∀ b ∈ B, {n : ℕ | P b n}.Subsingleton) (N₀ : ℕ) : ∃ n ≥ N₀, ∀ b ∈ B, ¬ P b n := by
  classical
  have hbad : {n : ℕ | ∃ b ∈ B, P b n}.Finite :=
    (hB.biUnion fun b hb ↦ (hP b hb).finite).subset fun _ ⟨b, hb, h⟩ ↦ Set.mem_biUnion hb h
  obtain ⟨N, hN⟩ := hbad.bddAbove
  exact ⟨max N₀ (N + 1), le_max_left _ _, fun b hb h ↦ by
    have := hN ⟨b, hb, h⟩; have := le_max_right N₀ (N + 1); omega⟩

private lemma comb_exists_tooth_avoiding (F : Finset G.edgeSet) (c : G.Comb)
    {P : Set V} (hP : P.Finite) (N₁ : ℕ) :
    ∃ n ≥ N₁, (∀ v ∈ (c.tooth n).support, v ∉ P ∧ v ∉ G.edgeEndpoints F) ∧
      ∀ f ∈ (F : Set G.edgeSet), f.1 ∉ (c.tooth n).edges := by
  classical
  obtain ⟨n, hn, h⟩ := exists_idx_avoiding (hP.union (G.finite_edgeEndpoints F.finite_toSet))
    (fun b k ↦ b ∈ (c.tooth k).support) (fun _ _ _ hm _ hn ↦
      by_contra fun hne ↦ Set.disjoint_left.mp (c.pairwise_disjoint_tooth hne) hm hn) N₁
  refine ⟨n, hn, fun v hv ↦ ⟨fun hvP ↦ h v (Or.inl hvP) hv, fun hvF ↦ h v (Or.inr hvF) hv⟩,
    fun f hf hfe ↦ ?_⟩
  rcases f with ⟨⟨a, _⟩, _⟩
  exact h a (Or.inr (Set.mem_biUnion hf (by simp))) (Walk.mem_support_of_mem_edges hfe (by simp))

private lemma starSubdiv_exists_leg_avoiding (F : Finset G.edgeSet) (st : G.StarSubdiv)
    {P : Set V} (hP : P.Finite) (N₁ : ℕ) :
    ∃ n ≥ N₁, (∀ v ∈ (st.leg n).support, v ≠ st.center → v ∉ P ∧ v ∉ G.edgeEndpoints F) ∧
      ∀ f ∈ (F : Set G.edgeSet), f.1 ∉ (st.leg n).edges := by
  classical
  obtain ⟨n, hn, h⟩ := exists_idx_avoiding (hP.union (G.finite_edgeEndpoints F.finite_toSet))
    (fun b k ↦ b ≠ st.center ∧ b ∈ (st.leg k).support) (fun _ _ _ ⟨hne, hm⟩ _ ⟨_, hn⟩ ↦
      by_contra fun hk ↦ hne (st.leg_inter_eq_center hk _ hm hn)) N₁
  refine ⟨n, hn, fun v hv hne ↦ ⟨fun hvP ↦ h v (Or.inl hvP) ⟨hne, hv⟩,
      fun hvF ↦ h v (Or.inr hvF) ⟨hne, hv⟩⟩, fun f hf hfe ↦ ?_⟩
  rcases f with ⟨⟨a, b⟩, hfG⟩
  by_cases hac : a = st.center
  · exact h b (Or.inr (Set.mem_biUnion hf (by simp)))
      ⟨hac ▸ (G.ne_of_adj hfG).symm, Walk.mem_support_of_mem_edges hfe (by simp)⟩
  · exact h a (Or.inr (Set.mem_biUnion hf (by simp)))
      ⟨hac, Walk.mem_support_of_mem_edges hfe (by simp)⟩

private lemma ray_tail_mem_edgeDirection {ρ : G.EdgeDirections} {s : G.lineGraph.Ray}
    (hs : s.toEnd = G.edgeDirectionsHomeomorphLineEnd ρ) (F : Finset G.edgeSet) :
    ∃ M : ℕ, (G.edgeEndpoints (s.1 '' Set.Iio M)).Finite ∧
      ∀ v : V, (∃ m ≥ M, v ∈ (s.1 m : Sym2 V)) → v ∈ (ρ.proj F).1 := by
  obtain ⟨M, hM⟩ := s.eventually_mem_endComponent F.finite_toSet
  refine ⟨M, G.finite_edgeEndpoints ((Set.finite_Iio M).image s.1), fun v ⟨m, hm, hvm⟩ ↦ ?_⟩
  have hs_eq : s.endComponent F.finite_toSet =
      (G.infEdgeCompEquivInfLineComp F (ρ.proj F)).1 := by
    rw [← GraphEnd.endComponent_toEnd, hs, endComponent_edgeDirectionsHomeomorphLineEnd]
  exact ((G.mem_infEdgeCompEquivInfLineComp_iff (ρ.proj F) (s.1 m)).mp (hs_eq ▸ hM m hm)).2 v hvm

private lemma comb_to_edgeDirection_eq {ρ : G.EdgeDirections} {s : G.lineGraph.Ray}
    (hs : s.toEnd = G.edgeDirectionsHomeomorphLineEnd ρ) (c : G.Comb)
    (hc : ∀ n, c.tip n ∈ ⋃ m : ℕ, {v : V | v ∈ (s.1 m : Sym2 V)}) :
    G.edgeEndToDirections c.spine.toEdgeEnd = ρ := by
  classical
  refine EdgeDirections.ext fun F ↦ InfEdgeComponentCompl.ext ?_
  rw [proj_edgeEndToDirections]
  change c.spine.toEdgeEnd.edgeComponent F.finite_toSet = (ρ.proj F).1
  rw [EdgeEnd.edgeComponent_toEdgeEnd]
  obtain ⟨N₁, hN₁⟩ := c.spine.eventually_mem_edgeEndComponent F.finite_toSet
  obtain ⟨M, hP_fin, htail⟩ := G.ray_tail_mem_edgeDirection hs F
  obtain ⟨n, hn_ge, havoid, htooth⟩ := G.comb_exists_tooth_avoiding F c hP_fin N₁
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hc n)
  have hmM : m ≥ M := by_contra fun hlt ↦
    (havoid _ (c.tooth n).end_mem_support).1 (Set.mem_biUnion ⟨m, Nat.lt_of_not_ge hlt, rfl⟩ hm)
  exact ConnectedComponent.eq_of_common_vertex (EdgeComponentCompl.mem_of_walk_avoiding
    (hN₁ _ (hn_ge.trans (c.strictMono_anchorIdx.id_le n))) (c.tooth n) htooth)
    (htail (c.tip n) ⟨m, hmM, hm⟩)

private lemma starSubdiv_to_edgeDirection_mem {ρ : G.EdgeDirections} {s : G.lineGraph.Ray}
    (hs : s.toEnd = G.edgeDirectionsHomeomorphLineEnd ρ) (st : G.StarSubdiv)
    (hst : ∀ n, st.tip n ∈ ⋃ m : ℕ, {v : V | v ∈ (s.1 m : Sym2 V)})
    (F : Finset G.edgeSet) : st.center ∈ ρ.proj F := by
  classical
  obtain ⟨M, hP_fin, htail⟩ := G.ray_tail_mem_edgeDirection hs F
  obtain ⟨n, _, havoid, hleg⟩ := G.starSubdiv_exists_leg_avoiding F st hP_fin 0
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hst n)
  have hmM : m ≥ M := by_contra fun hlt ↦
    (havoid _ (st.leg n).end_mem_support (st.tip_ne_center n)).1
      (Set.mem_biUnion ⟨m, Nat.lt_of_not_ge hlt, rfl⟩ hm)
  exact EdgeComponentCompl.mem_of_walk_avoiding (htail (st.tip n) ⟨m, hmM, hm⟩)
    (st.leg n).reverse fun e heF he_rev ↦ hleg e heF (by simpa [Walk.edges_reverse] using he_rev)

private lemma edgeDirections_dichotomy_aux (ρ : G.EdgeDirections) :
    (∃ r : G.Ray, G.edgeEndToDirections r.toEdgeEnd = ρ) ∨
      (∃ v : V, (G.neighborSet v).Infinite ∧ ∀ F : Finset G.edgeSet, v ∈ ρ.proj F) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : G.lineGraph.Ray, s.toEnd = G.edgeDirectionsHomeomorphLineEnd ρ :=
    GraphEnd.ind (fun s ↦ ⟨s, rfl⟩) (G.edgeDirectionsHomeomorphLineEnd ρ)
  let U : Set V := ⋃ m : ℕ, {v : V | v ∈ (s.1 m : Sym2 V)}
  obtain ⟨u₀, hu₀⟩ : ∃ v : V, v ∈ (s.1 0 : Sym2 V) := by
    rcases s.1 0 with ⟨⟨a, _⟩, _⟩; exact ⟨a, by simp⟩
  let C : Set V := (G.connectedComponentMk u₀).supp
  have adj_of_mem : ∀ {e : G.edgeSet} {x y : V},
      x ∈ (e : Sym2 V) → y ∈ (e : Sym2 V) → x ≠ y → G.Adj x y := fun {e x y} hx hy hne ↦ by
    rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl <;>
        first | exact absurd rfl hne | exact he' | exact he'.symm
  have hlevel : ∀ m : ℕ, ∀ v ∈ (s.1 m : Sym2 V), v ∈ C := by
    intro m; induction m with
    | zero =>
      exact fun v hv ↦ (eq_or_ne v u₀).elim
        (fun h ↦ h ▸ ConnectedComponent.connectedComponentMk_mem)
        fun hne ↦ (G.connectedComponentMk u₀).mem_supp_of_adj_mem_supp
          ConnectedComponent.connectedComponentMk_mem (adj_of_mem hu₀ hv hne.symm)
    | succ m ih =>
      obtain ⟨_, w, hwm, hwm1⟩ := lineGraph_adj_iff_exists.mp (s.adj m)
      exact fun v hv ↦ (eq_or_ne v w).elim (fun h ↦ h ▸ ih _ hwm)
        fun hne ↦ (G.connectedComponentMk u₀).mem_supp_of_adj_mem_supp (ih w hwm)
          (adj_of_mem hwm1 hv hne.symm)
  have hUC_inf : (Subtype.val ⁻¹' U : Set C).Infinite := Set.Infinite.of_image Subtype.val <| by
    rw [Set.image_preimage_eq_iff.mpr (by simpa [Set.subset_def] using fun v hv ↦
        let ⟨m, hm⟩ := Set.mem_iUnion.mp hv; hlevel m v hm),
      show U = G.edgeEndpoints (Set.range s.1) from by ext v; simp [U, edgeEndpoints]]
    exact G.infinite_edgeEndpoints_of_infinite (Set.infinite_range_of_injective s.injective)
  let ι : (G.connectedComponentMk u₀).toSimpleGraph →g G := ⟨Subtype.val, fun h ↦ h⟩
  rcases ((G.connectedComponentMk u₀).connected_toSimpleGraph).exists_comb_or_starSubdiv hUC_inf
    with ⟨cC, hcC⟩ | ⟨stC, hstC⟩
  · let c : G.Comb :=
      { spine := ⟨fun n ↦ (cC.spine.1 n).1, isRay_iff.mpr ⟨Subtype.val_injective.comp
          cC.spine.injective, fun n ↦ ι.map_rel (cC.spine.adj n)⟩⟩
        anchorIdx := cC.anchorIdx, strictMono_anchorIdx := cC.strictMono_anchorIdx
        tip := fun n ↦ (cC.tip n).1, tooth := fun n ↦ (cC.tooth n).map ι
        isPath_tooth := fun n ↦
          (Walk.isPath_map_iff_of_injective Subtype.val_injective).mpr (cC.isPath_tooth n)
        tooth_inter_spine := fun n _ hv ⟨k, hk⟩ ↦
          let ⟨w, hw, hwv⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ hv)
          hwv ▸ congrArg Subtype.val
            (cC.tooth_inter_spine n w hw ⟨k, Subtype.val_injective (hk.trans hwv.symm)⟩)
        pairwise_disjoint_tooth := fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
          let ⟨w₁, hw₁, h1v⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ h₁)
          let ⟨w₂, hw₂, h2v⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ h₂)
          Set.disjoint_left.mp (cC.pairwise_disjoint_tooth hne) hw₁
            (Subtype.val_injective (h2v.trans h1v.symm) ▸ hw₂) }
    exact Or.inl ⟨c.spine, G.comb_to_edgeDirection_eq hs c hcC⟩
  · let st : G.StarSubdiv :=
      { center := stC.center.1, tip := fun n ↦ (stC.tip n).1, leg := fun n ↦ (stC.leg n).map ι
        isPath_leg := fun n ↦
          (Walk.isPath_map_iff_of_injective Subtype.val_injective).mpr (stC.isPath_leg n)
        tip_ne_center := fun n h ↦ stC.tip_ne_center n (Subtype.ext h)
        leg_inter_eq_center := fun _ _ hne _ h₁ h₂ ↦
          let ⟨w₁, hw₁, h1v⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ h₁)
          let ⟨w₂, hw₂, h2v⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ h₂)
          h1v ▸ congrArg Subtype.val (stC.leg_inter_eq_center hne w₁ hw₁
            (Subtype.val_injective (h2v.trans h1v.symm) ▸ hw₂)) }
    exact Or.inr ⟨st.center, st.infinite_neighborSet_center,
      G.starSubdiv_to_edgeDirection_mem hs st hstC⟩

/-- **Star-comb dichotomy for edge-directions**: every edge-direction `ρ` of `G` is either
induced by a ray, or admits an infinite-degree vertex in every `ρ.proj F` edge-dominated by no
edge-end; moreover, these two cases are mutually exclusive. -/
theorem edgeDirections_ray_or_edgeDominate (ρ : G.EdgeDirections) :
    ((∃ r : G.Ray, G.edgeEndToDirections r.toEdgeEnd = ρ) ∨
      (∃ v : V, (G.neighborSet v).Infinite ∧
        (∀ e : G.EdgeEnd, ¬ e.edgeDominates v) ∧ ∀ F : Finset G.edgeSet, v ∈ ρ.proj F)) ∧
    ¬ ((∃ r : G.Ray, G.edgeEndToDirections r.toEdgeEnd = ρ) ∧
      (∃ v : V, (G.neighborSet v).Infinite ∧
        (∀ e : G.EdgeEnd, ¬ e.edgeDominates v) ∧ ∀ F : Finset G.edgeSet, v ∈ ρ.proj F)) := by
  have hexcl : ∀ (r : G.Ray) (v : V), G.edgeEndToDirections r.toEdgeEnd = ρ →
      (∀ F : Finset G.edgeSet, v ∈ ρ.proj F) → r.toEdgeEnd.edgeDominates v := fun r v hr hmem ↦
    EdgeEnd.edgeDominates_iff.mpr fun F ↦ by
      have hv := hmem F; rwa [InfEdgeComponentCompl.mem_iff, ← hr, proj_edgeEndToDirections] at hv
  refine ⟨?_, fun ⟨⟨r, hr⟩, ⟨v, _, hnodom, hmem⟩⟩ ↦ hnodom r.toEdgeEnd (hexcl r v hr hmem)⟩
  by_cases hray : ∃ r : G.Ray, G.edgeEndToDirections r.toEdgeEnd = ρ
  · exact Or.inl hray
  · rcases G.edgeDirections_dichotomy_aux ρ with hray' | ⟨v, hinf, hmem⟩
    · exact absurd hray' hray
    · refine Or.inr ⟨v, hinf, fun e hdom ↦ hray ?_, hmem⟩
      induction e using EdgeEnd.ind with
      | h r =>
        refine ⟨r, EdgeDirections.ext fun F ↦ InfEdgeComponentCompl.ext ?_⟩
        rw [proj_edgeEndToDirections]
        exact ConnectedComponent.eq_of_common_vertex
          (EdgeEnd.edgeDominates_iff.mp hdom F) (hmem F)

variable {G}
/-- For locally finite `G`, `G.edgeEndToDirections` upgrades to
`G.EdgeEnd ≃ₜ G.EdgeDirections`. -/
noncomputable def edgeEndHomeomorphEdgeDirectionsOfLocallyFinite
    (hloc : ∀ v : V, (G.neighborSet v).Finite) : G.EdgeEnd ≃ₜ G.EdgeDirections :=
  let hsurj : Function.Surjective G.edgeEndToDirections := fun ρ ↦
    (G.edgeDirections_ray_or_edgeDominate ρ).1.elim
      (fun ⟨r, hr⟩ ↦ ⟨r.toEdgeEnd, hr⟩) fun ⟨v, hinf, _⟩ ↦ absurd (hloc v) hinf
  let e := Equiv.ofBijective G.edgeEndToDirections ⟨G.edgeEndToDirections_injective, hsurj⟩
  { toEquiv := e, continuous_toFun := isEmbedding_edgeEndToDirections.continuous
    continuous_invFun := isEmbedding_edgeEndToDirections.isInducing.continuous_iff.mpr <| by
      change Continuous (G.edgeEndToDirections ∘ e.symm)
      rw [show G.edgeEndToDirections ∘ e.symm = id from funext fun ρ ↦ e.apply_symm_apply ρ]
      exact continuous_id }

lemma edgeEndHomeomorphEdgeDirectionsOfLocallyFinite_def
    (hloc : ∀ v : V, (G.neighborSet v).Finite) :
    (edgeEndHomeomorphEdgeDirectionsOfLocallyFinite hloc : G.EdgeEnd → G.EdgeDirections) =
      G.edgeEndToDirections := by rw [edgeEndHomeomorphEdgeDirectionsOfLocallyFinite]; rfl

@[simp, grind =] lemma edgeEndHomeomorphEdgeDirectionsOfLocallyFinite_apply
    (hloc : ∀ v : V, (G.neighborSet v).Finite) (e : G.EdgeEnd) :
    edgeEndHomeomorphEdgeDirectionsOfLocallyFinite hloc e = G.edgeEndToDirections e := by
  rw [edgeEndHomeomorphEdgeDirectionsOfLocallyFinite]; rfl

@[simp, grind =] lemma edgeEndToDirections_edgeEndHomeomorphEdgeDirectionsOfLocallyFinite_symm
    (hloc : ∀ v : V, (G.neighborSet v).Finite) (ρ : G.EdgeDirections) :
    G.edgeEndToDirections ((edgeEndHomeomorphEdgeDirectionsOfLocallyFinite hloc).symm ρ) = ρ :=
  (edgeEndHomeomorphEdgeDirectionsOfLocallyFinite hloc).apply_symm_apply ρ

end LineGraphAndEdgeEnds

/-! ### 3. Line-Graph Functor and Strongly Line-Proper Homomorphisms -/

section StronglyLineProper
variable {V : Type u} {W : Type v} {Z : Type w}
  {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph Z}

/-- Reflexive line-graph homomorphism `G.lineGraph →ᵣ H.lineGraph` induced by `φ : G →g H`. -/
def lineGraphMap (φ : G →g H) : G.lineGraph →ᵣ H.lineGraph where
  toFun e := ⟨Sym2.map φ e.1, Sym2.ind (fun _ _ ↦ φ.map_rel) e.1 e.2⟩
  map_rel' {e₁ e₂} h := by
    rcases adjOrEq_iff.mp h with hadj | rfl
    · obtain ⟨_, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp hadj
      by_cases heq : Sym2.map φ e₁.1 = Sym2.map φ e₂.1
      · exact adjOrEq_iff.mpr (Or.inr (Subtype.ext heq))
      · exact adjOrEq_iff.mpr (Or.inl (lineGraph_adj_iff_exists.mpr
          ⟨fun hsub ↦ heq (congrArg Subtype.val hsub), φ v,
            Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩, Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩⟩))
    · exact adjOrEq_refl _ _

lemma lineGraphMap_def (φ : G →g H) : (lineGraphMap φ : G.edgeSet → H.edgeSet) =
    fun e ↦ ⟨Sym2.map φ e.1, Sym2.ind (fun _ _ ↦ φ.map_rel) e.1 e.2⟩ := by rw [lineGraphMap]; rfl

@[simp, grind =] lemma lineGraphMap_apply (φ : G →g H) (e : G.edgeSet) :
    (lineGraphMap φ e).1 = Sym2.map φ e.1 := by rw [lineGraphMap]; rfl

@[simp, grind =] theorem lineGraphMap_id (G : SimpleGraph V) :
    lineGraphMap (Hom.id : G →g G) = PaperLib.SimpleGraph.ReflHom.id :=
  RelHom.ext fun e ↦ Subtype.ext <| by rw [lineGraphMap_apply, Hom.coe_id, Sym2.map_id]; rfl

@[simp, grind =] theorem lineGraphMap_comp (ψ : H →g K) (φ : G →g H) :
    lineGraphMap (ψ.comp φ) = (lineGraphMap ψ).comp (lineGraphMap φ) :=
  RelHom.ext fun e ↦ Subtype.ext <| by
    rw [lineGraphMap_apply]; change Sym2.map (ψ ∘ φ) e.1 = (lineGraphMap ψ (lineGraphMap φ e)).1
    rw [lineGraphMap_apply, lineGraphMap_apply, Sym2.map_map]

/-- `φ : G →g H` is *strongly line-proper* if `lineGraphMap φ` is strongly proper. -/
def Hom.IsStronglyLineProper (φ : G →g H) : Prop := ReflHom.IsStronglyProper (lineGraphMap φ)

lemma Hom.isStronglyLineProper_def (φ : G →g H) :
    φ.IsStronglyLineProper = ReflHom.IsStronglyProper (lineGraphMap φ) := by
  rw [IsStronglyLineProper]

@[simp, grind =] lemma Hom.isStronglyLineProper_iff {φ : G →g H} :
    φ.IsStronglyLineProper ↔ ReflHom.IsStronglyProper (lineGraphMap φ) := by
  rw [IsStronglyLineProper]

/-- Any homomorphism with finite edge preimages under `lineGraphMap` is strongly line-proper. -/
theorem Hom.IsStronglyLineProper.of_finite_preimage {φ : G →g H}
    (hφ : ∀ e : H.edgeSet, (lineGraphMap φ ⁻¹' {e}).Finite) : φ.IsStronglyLineProper :=
  ReflHom.IsStronglyProper.of_finite_preimage hφ

/-- The identity graph homomorphism is strongly line-proper. -/
theorem Hom.IsStronglyLineProper.id (G : SimpleGraph V) :
    (Hom.id : G →g G).IsStronglyLineProper := by
  rw [Hom.isStronglyLineProper_iff, lineGraphMap_id]
  exact ReflHom.IsStronglyProper.id G.lineGraph

/-- The composition of two strongly line-proper homomorphisms is strongly line-proper. -/
theorem Hom.IsStronglyLineProper.comp {ψ : H →g K} {φ : G →g H}
    (hψ : ψ.IsStronglyLineProper) (hφ : φ.IsStronglyLineProper) :
    (ψ.comp φ).IsStronglyLineProper := by
  rw [Hom.isStronglyLineProper_iff, lineGraphMap_comp]; exact ReflHom.IsStronglyProper.comp hψ hφ

private lemma starRay_adheresTo {E₀ : Set G.edgeSet} (st : G.StarSubdiv)
    (hst : ∀ n, st.tip n ∈ G.edgeEndpoints E₀) : ∃ rL : G.lineGraph.Ray, rL.AdheresTo E₀ := by
  classical
  let eSeq : ℕ → G.edgeSet := fun n ↦ ⟨s(st.center, (st.leg n).snd),
    (st.leg n).adj_snd (Walk.not_nil_of_ne (st.tip_ne_center n).symm)⟩
  have heSeq_inj : Function.Injective eSeq := fun m n hmn ↦ by_contra fun hne ↦ by
    have hadj := (st.leg m).adj_snd (Walk.not_nil_of_ne (st.tip_ne_center m).symm)
    have heq : (st.leg m).snd = (st.leg n).snd := (Sym2.eq_iff.mp (congrArg Subtype.val hmn)).elim
      (fun ⟨_, h⟩ ↦ h) fun ⟨_, h⟩ ↦ absurd h hadj.ne.symm
    exact hadj.ne (st.leg_inter_eq_center hne _ ((st.leg m).getVert_mem_support 1)
      (by have h2 : (st.leg m).snd ∈ (st.leg n).support := heq ▸ (st.leg n).getVert_mem_support 1
          exact h2)).symm
  let rL : G.lineGraph.Ray := ⟨eSeq, heSeq_inj, fun n ↦ lineGraph_adj_iff_exists.mpr
    ⟨heSeq_inj.ne (Nat.ne_of_lt (Nat.lt_succ_self n)), st.center,
      Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩⟩
  refine ⟨rL, Ray.adheresTo_iff_forall_endComponent_nonempty.mpr fun F ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := rL.eventually_mem_endComponent F.finite_toSet
  obtain ⟨n, hn_ge, havoid, hleg⟩ := G.starSubdiv_exists_leg_avoiding F st Set.finite_empty N₁
  obtain ⟨d, hdE₀, htip_d⟩ := Set.mem_iUnion₂.mp (hst n)
  have hd_notF : d ∉ (F : Set G.edgeSet) := fun hdF ↦
    (havoid _ (st.leg n).end_mem_support (st.tip_ne_center n)).2 (Set.mem_biUnion hdF htip_d)
  have he_mem := hN₁ n hn_ge
  have hreach := G.lineGraph_induce_reachable_of_walk_avoiding (st.leg n) hleg
    ((rL.endComponent F.finite_toSet).notMem_of_mem he_mem) hd_notF (Sym2.mem_mk_left _ _) htip_d
  exact ⟨d, hdE₀, hd_notF, (ConnectedComponent.eq.mpr hreach.symm).trans he_mem.2⟩

private lemma comb_adheresTo {E₀ : Set G.edgeSet} (c : G.Comb)
    (hc : ∀ n, c.tip n ∈ G.edgeEndpoints E₀) : c.spine.toLineRay.AdheresTo E₀ := by
  classical
  rw [Ray.adheresTo_iff_forall_endComponent_nonempty]; intro F
  obtain ⟨N₁, hN₁⟩ := c.spine.toLineRay.eventually_mem_endComponent F.finite_toSet
  obtain ⟨n, hn_ge, havoid, htooth⟩ := G.comb_exists_tooth_avoiding F c Set.finite_empty N₁
  obtain ⟨d, hdE₀, htip_d⟩ := Set.mem_iUnion₂.mp (hc n)
  have hd_notF : d ∉ (F : Set G.edgeSet) := fun hdF ↦
    (havoid _ (c.tooth n).end_mem_support).2 (Set.mem_biUnion hdF htip_d)
  have he_mem := hN₁ _ (hn_ge.trans (c.strictMono_anchorIdx.id_le n))
  have hreach := G.lineGraph_induce_reachable_of_walk_avoiding (c.tooth n) htooth
    ((c.spine.toLineRay.endComponent F.finite_toSet).notMem_of_mem he_mem) hd_notF
    (by rw [Ray.toLineRay_apply]; exact Sym2.mem_mk_left _ _) htip_d
  exact ⟨d, hdE₀, hd_notF, (ConnectedComponent.eq.mpr hreach.symm).trans he_mem.2⟩

/-- **Characterization of strongly line-proper homomorphisms on connected graphs**: for connected
`G`, `φ : G →g H` is strongly line-proper iff every edge of `H` has finite preimage. -/
theorem Hom.isStronglyLineProper_iff_forall_finite_preimage_of_connected
    (hG : G.Connected) (φ : G →g H) :
    φ.IsStronglyLineProper ↔ ∀ e : H.edgeSet, (lineGraphMap φ ⁻¹' {e}).Finite := by
  refine ⟨fun hφ e ↦ by_contra fun hinf ↦ ?_, Hom.IsStronglyLineProper.of_finite_preimage⟩
  rw [Hom.isStronglyLineProper_iff, ReflHom.isStronglyProper_iff] at hφ
  have hdisp := isAdherenceDispersed_iff.mp (hφ e)
  rcases hG.exists_comb_or_starSubdiv
      (G.infinite_edgeEndpoints_of_infinite (Set.not_finite.mp hinf)) with ⟨c, hc⟩ | ⟨st, hst⟩
  · exact hdisp _ (G.comb_adheresTo c hc)
  · obtain ⟨rL, hrL⟩ := G.starRay_adheresTo st hst; exact hdisp rL hrL
end StronglyLineProper

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `SimpleGraph.hasse ℕ` has a unique, compact edge-direction. -/
theorem unique_edgeDirections_hasse_nat :
    Nonempty (Unique (hasse ℕ).EdgeDirections) ∧ CompactSpace (hasse ℕ).EdgeDirections := by
  have hloc : ∀ v : ℕ, ((hasse ℕ).neighborSet v).Finite := fun v ↦
    ((Set.finite_singleton (v + 1)).insert (v - 1)).subset fun w hw ↦ by
      simp only [mem_neighborSet, hasse_adj, covBy_iff_lt_and_eq_or_eq] at hw
      rcases hw with ⟨_, c⟩ | ⟨_, c⟩ <;> [have := c (v + 1); have := c (v - 1)] <;> (simp; omega)
  have h0 : ∀ n : ℕ, (hasse ℕ).Reachable 0 n := Nat.rec (.refl 0) fun n ih ↦
    ih.trans (Adj.reachable (hasse_adj.mpr (Or.inl (Order.covBy_succ n))))
  have hconn : (hasse ℕ).Connected :=
    (connected_iff _).mpr ⟨fun a b ↦ (h0 a).symm.trans (h0 b), ⟨0⟩⟩
  obtain ⟨u⟩ := unique_edgeEnd_hasse_nat
  let h := edgeEndHomeomorphEdgeDirectionsOfLocallyFinite hloc
  exact ⟨⟨⟨h u.default⟩, fun ρ ↦ (h.apply_symm_apply ρ).symm.trans
    (congrArg h (u.eq_default (h.symm ρ)))⟩, compactSpace_edgeDirections_of_connected hconn⟩

/-- Positive/negative dichotomy witness: `SimpleGraph.optionStarGraph` has empty edge-end space
yet nonempty `EdgeDirections`, witnessing the vertex-dominated branch. -/
theorem exists_non_ray_edgeDirection_optionStarGraph :
    IsEmpty optionStarGraph.EdgeEnd ∧
      ∃ ρ : optionStarGraph.EdgeDirections,
        ¬ (∃ r : optionStarGraph.Ray, optionStarGraph.edgeEndToDirections r.toEdgeEnd = ρ) ∧
        ((optionStarGraph.neighborSet none).Infinite ∧
          (∀ e : optionStarGraph.EdgeEnd, ¬ e.edgeDominates none) ∧
          ∀ F : Finset optionStarGraph.edgeSet, none ∈ ρ.proj F) := by
  classical
  have hemp : IsEmpty optionStarGraph.EdgeEnd := ⟨fun e ↦ by
    induction e using EdgeEnd.ind with | h r => exact isRayless_optionStarGraph ⟨r.1, r.2⟩⟩
  let ρ : optionStarGraph.EdgeDirections :=
    ⟨fun F ↦ ⟨⟨(optionStarGraph.deleteEdges _).connectedComponentMk none,
      ((Set.infinite_range_of_injective (Option.some_injective ℕ)).sdiff
        (optionStarGraph.finite_edgeEndpoints F.finite_toSet)).mono <| by
      rintro _ ⟨⟨n, rfl⟩, hnB⟩
      exact EdgeComponentCompl.mem_of_adj ConnectedComponent.connectedComponentMk_mem
        ((optionStarGraph_adj none (some n)).mpr ⟨by simp, Or.inl rfl⟩)
        fun hf ↦ hnB (Set.mem_biUnion hf (by simp))⟩⟩,
      fun _ _ h ↦ EdgeDirectionComp.ext (InfEdgeComponentCompl.ext <| by
        rw [InfEdgeComponentCompl.coe_hom]; exact EdgeComponentCompl.hom_mk _ _)⟩
  exact ⟨hemp, ρ, fun ⟨r, _⟩ ↦ hemp.false r.toEdgeEnd, infinite_neighborSet_optionStarGraph_none,
    fun e ↦ (hemp.false e).elim,
    fun _ ↦ InfEdgeComponentCompl.mem_iff.mpr ConnectedComponent.connectedComponentMk_mem⟩

/-- Negative witness for strong line-properness: collapsing all leaves of
`SimpleGraph.optionStarGraph` onto `1 : Fin 2` is not strongly line-proper. -/
theorem not_isStronglyLineProper_optionStarGraph_to_fin2 :
    ∃ φ : optionStarGraph →g completeGraph (Fin 2), ¬ φ.IsStronglyLineProper := by
  let φ : optionStarGraph →g completeGraph (Fin 2) := ⟨fun v ↦ Option.elim v 0 fun _ ↦ 1,
    fun {u v} huv ↦ by rcases (optionStarGraph_adj u v).mp huv with ⟨_, rfl | rfl⟩ <;>
      [cases v; cases u] <;> simp at *⟩
  refine ⟨φ, fun h ↦ ?_⟩
  rw [Hom.isStronglyLineProper_iff_forall_finite_preimage_of_connected
    isStar_optionStarGraph.isTree.connected] at h
  have he_inj : Function.Injective (fun n : ℕ ↦ (⟨s(none, some n),
      (optionStarGraph_adj none (some n)).mpr ⟨by simp, Or.inl rfl⟩⟩ :
      optionStarGraph.edgeSet)) :=
    fun _ _ hmn ↦ (Sym2.eq_iff.mp (congrArg Subtype.val hmn)).elim
      (fun ⟨_, h⟩ ↦ Option.some.inj h) fun ⟨h, _⟩ ↦ absurd h (by simp)
  exact (Set.infinite_range_of_injective he_inj) <|
    (h ⟨s((0 : Fin 2), 1), by decide⟩).subset <| by
      rintro _ ⟨n, rfl⟩; apply Subtype.ext; rw [lineGraphMap_apply]; simp [φ]

/-- Positive sharpness witness for connectedness: on a disjoint union of isolated edges
`ℕ × Fin 2`, `Prod.snd` is strongly line-proper despite infinite edge preimages. -/
theorem exists_stronglyLineProper_infinite_preimage_disconnected :
    ∃ (G : SimpleGraph (ℕ × Fin 2)) (φ : G →g completeGraph (Fin 2)),
      φ.IsStronglyLineProper ∧ ∃ e : (completeGraph (Fin 2)).edgeSet,
        (lineGraphMap φ ⁻¹' {e}).Infinite := by
  let G : SimpleGraph (ℕ × Fin 2) :=
    { Adj := fun a b ↦ a.1 = b.1 ∧ a.2 ≠ b.2
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩, loopless := ⟨fun _ ⟨_, h⟩ ↦ h rfl⟩ }
  let φ : G →g completeGraph (Fin 2) := ⟨Prod.snd, fun ⟨_, h⟩ ↦ h⟩
  have hedge : ∀ (e : G.edgeSet) (v : ℕ × Fin 2), v ∈ (e : Sym2 (ℕ × Fin 2)) →
      e.1 = s((v.1, (0 : Fin 2)), (v.1, (1 : Fin 2))) := by
    rintro ⟨⟨⟨m₁, i₁⟩, ⟨m₂, i₂⟩⟩, ⟨hm, hne⟩⟩ v hv
    have hv1 : v.1 = m₁ :=
      (Sym2.mem_iff.mp hv).elim (congrArg Prod.fst) fun h ↦ (congrArg Prod.fst h).trans hm.symm
    obtain rfl : m₂ = m₁ := hm.symm; rw [hv1]
    fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd rfl hne | rfl | exact Sym2.eq_swap
  refine ⟨G, φ, (Hom.isStronglyLineProper_iff.mpr <| ReflHom.isStronglyProper_iff.mpr fun e ↦
      isAdherenceDispersed_iff.mpr fun r hr ↦ by
        rw [Ray.adheresTo_iff] at hr
        obtain ⟨c, _⟩ := hr
        obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp (c.spine.adj 0)
        exact hne (Subtype.ext ((hedge _ v hv₁).trans (hedge _ v hv₂).symm))),
    ⟨s((0 : Fin 2), 1), by decide⟩,
    (Set.infinite_range_of_injective (fun m n hmn ↦ (Sym2.eq_iff.mp
      (congrArg Subtype.val hmn)).elim (fun ⟨h, _⟩ ↦ congrArg Prod.fst h)
      fun ⟨h, _⟩ ↦ congrArg Prod.fst h : Function.Injective (fun n : ℕ ↦
        (⟨s((n, (0 : Fin 2)), (n, (1 : Fin 2))), ⟨rfl, Fin.zero_ne_one⟩⟩ : G.edgeSet)))).mono ?_⟩
  rintro _ ⟨n, rfl⟩; apply Subtype.ext; rw [lineGraphMap_apply]; simp [φ]

end Witnesses
end SimpleGraph
