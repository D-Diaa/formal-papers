module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.DegreeFormula
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.SimpleEmbedding
public import PaperLib.Combinatorics.SimpleGraph.GallaiTree
public import PaperLib.Combinatorics.GraphMinor.Treewidth

import Mathlib.Combinatorics.Hall.Basic

/-!
# Coupled List Coloring, Poincaré Duality Invariance, and IO-Graphs

This module develops coupled list coloring (list coloring of vertices and faces simultaneously)
for finite ribbon graphs (`PaperLib.RibbonGraph`):

1. **Vertex-face incidence** (`PaperLib.RibbonGraph.IncidentVertexFace`): a vertex `v` and face
   `f` are incident if some dart `d` satisfies `M.vertexOf d = v` and `M.faceOf d = f`
   (equivalently `M.vertexOf (M.edgeRev d) = v` and `M.faceOf d = f`), with computable decidability
   and isomorphism invariance.
2. **Coupled incidence-adjacency graph** (`PaperLib.RibbonGraph.coupledGraph`): the simple graph on
   `M.Vertex ⊕ M.Face` whose edges capture vertex adjacency in `M.toSimpleGraph`, face adjacency in
   `M.dual.toSimpleGraph`, and vertex-face incidence, together with computable adjacency
   decidability and isomorphism functoriality (`Iso.coupledGraphIso`).
3. **Coupled list coloring and coupled chromatic number**
   (`PaperLib.RibbonGraph.HasCoupledListColoring`, `PaperLib.RibbonGraph.IsCoupledChoosable`,
   `PaperLib.RibbonGraph.coupledChromaticNumber`): universe-polymorphic list coloring extraction
     from
   `ℕ`-lists, monotonicity, constant-size reduction, finite upper bound, isomorphism invariance,
   and strict positivity for nonempty dart sets.
4. **Poincaré duality invariance** (`PaperLib.RibbonGraph.coupledGraphIsoDual`,
   `PaperLib.RibbonGraph.isCoupledChoosable_dual_iff`,
   `PaperLib.RibbonGraph.coupledChromaticNumber_dual`): Poincaré duality induces a graph
   isomorphism `M.coupledGraph ≃g M.dual.coupledGraph`, leaving coupled choosability and the
   coupled chromatic number invariant.
5. **IO-graphs (`PaperLib.RibbonGraph.IsIOGraph`)**: simple planar ribbon graphs possessing a face
   `f₀` such that no two vertices outside `f₀` are adjacent, with isomorphism invariance.
6. **Concrete non-vacuity and sharpness witnesses**: exact coupled chromatic numbers
   `planarBouquet.coupledChromaticNumber = 3` and `planarTetrahedron.coupledChromaticNumber = 4`
   (where `planarTetrahedron` is a simple planar IO-graph with an interior vertex and treewidth at
   most `3`).
7. **Open conjectures (`CoupledColoring`)**:
   `CoupledColoring.PlanarPartialThreeTreeSixCoupledChoosableConjecture` and
   `CoupledColoring.IOGraphFiveCoupledChoosableConjecture`.

## Main declarations

* `PaperLib.RibbonGraph.IncidentVertexFace`, `PaperLib.RibbonGraph.incidentVertexFace_iff_edgeRev`,
  `PaperLib.RibbonGraph.Iso.incidentVertexFace_iff`.
* `PaperLib.RibbonGraph.coupledGraph`, `PaperLib.RibbonGraph.Iso.coupledGraphIso`.
* `PaperLib.RibbonGraph.HasCoupledListColoring`, `PaperLib.RibbonGraph.IsCoupledChoosable`,
  `PaperLib.RibbonGraph.IsCoupledChoosable.hasCoupledListColoring`,
  `PaperLib.RibbonGraph.coupledChromaticNumber`.
* `PaperLib.RibbonGraph.coupledGraphIsoDual`, `PaperLib.RibbonGraph.incidentVertexFace_dual_iff`,
  `PaperLib.RibbonGraph.isCoupledChoosable_dual_iff`,
  `PaperLib.RibbonGraph.coupledChromaticNumber_dual`.
* `PaperLib.RibbonGraph.IsIOGraph`, `PaperLib.RibbonGraph.Iso.isIOGraph_iff`.
* `PaperLib.RibbonGraph.coupledChromaticNumber_planarBouquet`,
  `PaperLib.RibbonGraph.planarTetrahedron`, `PaperLib.RibbonGraph.isIOGraph_planarTetrahedron`,
  `PaperLib.RibbonGraph.coupledChromaticNumber_planarTetrahedron`.
* `CoupledColoring.PlanarPartialThreeTreeSixCoupledChoosableConjecture`,
  `CoupledColoring.IOGraphFiveCoupledChoosableConjecture`.
-/

public section
open PaperLib TauCeti

namespace PaperLib.RibbonGraph
open TauCeti

universe u

/-! ### Part 1: Vertex-Face Incidence -/

section Incidence

variable (M : RibbonGraph.{u})

/-- A vertex `v` and a face `f` of a ribbon graph `M` are incident (`IncidentVertexFace v f`) if
some dart `d : M.D` satisfies both `M.vertexOf d = v` and `M.faceOf d = f`. -/
def IncidentVertexFace (v : M.Vertex) (f : M.Face) : Prop :=
  ∃ d : M.D, M.vertexOf d = v ∧ M.faceOf d = f

/-- Definitional expansion of `RibbonGraph.IncidentVertexFace`. -/
theorem incidentVertexFace_def (v : M.Vertex) (f : M.Face) :
    M.IncidentVertexFace v f = ∃ d : M.D, M.vertexOf d = v ∧ M.faceOf d = f := (rfl)

/-- Logical characterization of `RibbonGraph.IncidentVertexFace`. -/
@[simp, grind =]
theorem incidentVertexFace_iff {v : M.Vertex} {f : M.Face} :
    M.IncidentVertexFace v f ↔ ∃ d : M.D, M.vertexOf d = v ∧ M.faceOf d = f := Iff.rfl

/-- Alternative characterization of vertex-face incidence using the vertex of the reversed dart
`M.edgeRev d` together with `M.faceOf d`. -/
theorem incidentVertexFace_iff_edgeRev {v : M.Vertex} {f : M.Face} :
    M.IncidentVertexFace v f ↔ ∃ d : M.D, M.vertexOf (M.edgeRev d) = v ∧ M.faceOf d = f := by
  constructor
  · rintro ⟨d, rfl, rfl⟩
    refine ⟨M.facePerm⁻¹ d, ?_, ?_⟩
    · have hfp : M.facePerm⁻¹ d = M.edgeRev (M.rot d) := by
        rw [M.facePerm_def, inv_inv, Equiv.Perm.mul_apply]
      rw [hfp, M.edgeRev_apply_apply, M.vertexOf_rot]
    · simpa using (M.faceOf_facePerm (M.facePerm⁻¹ d)).symm
  · rintro ⟨d, rfl, rfl⟩
    refine ⟨M.facePerm d, ?_, M.faceOf_facePerm d⟩
    rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
    simpa using (M.vertexOf_rot (M.rot⁻¹ (M.edgeRev d))).symm

/-- Every dart witnesses incidence between its vertex and its face. -/
theorem incidentVertexFace_vertexOf (d : M.D) :
    M.IncidentVertexFace (M.vertexOf d) (M.faceOf d) :=
  ⟨d, rfl, rfl⟩

/-- Every dart witnesses incidence between the vertex of its reverse dart and its face. -/
theorem incidentVertexFace_vertexOf_edgeRev (d : M.D) :
    M.IncidentVertexFace (M.vertexOf (M.edgeRev d)) (M.faceOf d) :=
  M.incidentVertexFace_iff_edgeRev.mpr ⟨d, rfl, rfl⟩

/-- Computable decidability of vertex-face incidence. -/
instance instDecidableRelIncidentVertexFace : DecidableRel M.IncidentVertexFace := fun v f ↦
  decidable_of_iff (∃ d : M.D, M.vertexOf d = v ∧ M.faceOf d = f)
    (M.incidentVertexFace_iff).symm

end Incidence

/-- Ribbon-graph isomorphisms preserve and reflect vertex-face incidence. -/
theorem Iso.incidentVertexFace_iff {M N : RibbonGraph.{u}} (e : M.Iso N)
    {v : M.Vertex} {f : M.Face} :
    M.IncidentVertexFace v f ↔ N.IncidentVertexFace (e.vertexEquiv v) (e.faceEquiv f) := by
  constructor
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨e.dart d, (e.vertexEquiv_vertexOf d).symm, (e.faceEquiv_faceOf d).symm⟩
  · rintro ⟨d, hv, hf⟩
    refine ⟨e.dart.symm d, e.vertexEquiv.injective ?_, e.faceEquiv.injective ?_⟩
    · rwa [e.vertexEquiv_vertexOf, e.dart.apply_symm_apply]
    · rwa [e.faceEquiv_faceOf, e.dart.apply_symm_apply]

/-! ### Part 2: The Coupled Incidence-Adjacency Graph -/

section CoupledGraph

variable (M : RibbonGraph.{u})

/-- The **coupled incidence-adjacency graph** `X(M)` on `M.Vertex ⊕ M.Face`: two distinct
vertices are adjacent if joined by an edge in `M.toSimpleGraph`, two distinct faces are adjacent if
joined across an edge in `M.dual.toSimpleGraph`, and a vertex and a face are adjacent if they are
incident in `M`. -/
def coupledGraph : SimpleGraph (M.Vertex ⊕ M.Face) where
  Adj x y := match x, y with
    | .inl u, .inl v => M.toSimpleGraph.Adj u v
    | .inr f₁, .inr f₂ => M.dual.toSimpleGraph.Adj f₁ f₂
    | .inl v, .inr f => M.IncidentVertexFace v f
    | .inr f, .inl v => M.IncidentVertexFace v f
  symm := ⟨by
    rintro (u | f₁) (v | f₂) h
    · change M.toSimpleGraph.Adj u v at h
      exact h.symm
    · exact h
    · exact h
    · change M.dual.toSimpleGraph.Adj f₁ f₂ at h
      exact h.symm⟩
  loopless := ⟨by
    rintro (v | f) h
    · exact M.toSimpleGraph.loopless.irrefl v h
    · exact M.dual.toSimpleGraph.loopless.irrefl f h⟩

/-- Two vertices are adjacent in `M.coupledGraph` iff they are adjacent in `M.toSimpleGraph`. -/
@[simp, grind =]
theorem coupledGraph_adj_inl_inl (u v : M.Vertex) :
    M.coupledGraph.Adj (.inl u) (.inl v) ↔ M.toSimpleGraph.Adj u v := Iff.rfl

/-- Two faces are adjacent in `M.coupledGraph` iff they are adjacent as vertices of `M.dual`. -/
theorem coupledGraph_adj_inr_inr_iff_dual (f₁ f₂ : M.Face) :
    M.coupledGraph.Adj (.inr f₁) (.inr f₂) ↔ M.dual.toSimpleGraph.Adj f₁ f₂ := Iff.rfl

/-- Two faces are adjacent in `M.coupledGraph` iff they are distinct and separated by an edge. -/
@[simp, grind =]
theorem coupledGraph_adj_inr_inr (f₁ f₂ : M.Face) :
    M.coupledGraph.Adj (.inr f₁) (.inr f₂) ↔
      f₁ ≠ f₂ ∧ ∃ d : M.D, M.faceOf d = f₁ ∧ M.faceOf (M.edgeRev d) = f₂ :=
  M.dual.toSimpleGraph_adj f₁ f₂

/-- A vertex and a face are adjacent in `M.coupledGraph` iff they are incident. -/
@[simp, grind =]
theorem coupledGraph_adj_inl_inr (v : M.Vertex) (f : M.Face) :
    M.coupledGraph.Adj (.inl v) (.inr f) ↔ M.IncidentVertexFace v f := Iff.rfl

/-- A face and a vertex are adjacent in `M.coupledGraph` iff they are incident. -/
@[simp, grind =]
theorem coupledGraph_adj_inr_inl (f : M.Face) (v : M.Vertex) :
    M.coupledGraph.Adj (.inr f) (.inl v) ↔ M.IncidentVertexFace v f := Iff.rfl

/-- Computable decidability of adjacency in `M.coupledGraph`. -/
instance instDecidableRelCoupledGraphAdj : DecidableRel M.coupledGraph.Adj := by
  rintro (u | f₁) (v | f₂)
  · exact decidable_of_iff _ (M.coupledGraph_adj_inl_inl u v).symm
  · exact decidable_of_iff _ (M.coupledGraph_adj_inl_inr u f₂).symm
  · exact decidable_of_iff _ (M.coupledGraph_adj_inr_inl f₁ v).symm
  · exact decidable_of_iff _ (M.coupledGraph_adj_inr_inr f₁ f₂).symm

end CoupledGraph

/-- Every ribbon-graph isomorphism `e : M.Iso N` induces an isomorphism between coupled
incidence-adjacency graphs `M.coupledGraph ≃g N.coupledGraph`. -/
def Iso.coupledGraphIso {M N : RibbonGraph.{u}} (e : M.Iso N) :
    M.coupledGraph ≃g N.coupledGraph where
  toEquiv := Equiv.sumCongr e.vertexEquiv e.faceEquiv
  map_rel_iff' := by
    rintro (u | f₁) (v | f₂)
    · simpa [Equiv.sumCongr_apply] using e.toSimpleGraphIso.map_rel_iff' (a := u) (b := v)
    · simpa [Equiv.sumCongr_apply] using e.incidentVertexFace_iff.symm
    · simpa [Equiv.sumCongr_apply] using e.incidentVertexFace_iff.symm
    · simp only [Equiv.sumCongr_apply]
      change N.coupledGraph.Adj (.inr (e.faceEquiv f₁)) (.inr (e.faceEquiv f₂)) ↔ _
      rw [coupledGraph_adj_inr_inr, coupledGraph_adj_inr_inr, e.faceEquiv.injective.ne_iff]
      refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
      · rintro ⟨d, hd₁, hd₂⟩
        refine ⟨e.dart.symm d, e.faceEquiv.injective ?_, e.faceEquiv.injective ?_⟩
        · rwa [e.faceEquiv_faceOf, e.dart.apply_symm_apply]
        · rwa [e.faceEquiv_faceOf, e.map_edgeRev, e.dart.apply_symm_apply]
      · rintro ⟨d, rfl, rfl⟩
        exact ⟨e.dart d, (e.faceEquiv_faceOf d).symm,
          by rw [← e.map_edgeRev, ← e.faceEquiv_faceOf]⟩

/-- Action of `Iso.coupledGraphIso` on vertices. -/
@[simp, grind =]
theorem Iso.coupledGraphIso_apply_inl {M N : RibbonGraph.{u}} (e : M.Iso N) (v : M.Vertex) :
    e.coupledGraphIso (.inl v) = .inl (e.vertexEquiv v) := (rfl)

/-- Action of `Iso.coupledGraphIso` on faces. -/
@[simp, grind =]
theorem Iso.coupledGraphIso_apply_inr {M N : RibbonGraph.{u}} (e : M.Iso N) (f : M.Face) :
    e.coupledGraphIso (.inr f) = .inr (e.faceEquiv f) := (rfl)

/-! ### Part 3: Poincaré Duality Isomorphism on Coupled Graphs -/

section Duality

variable (M : RibbonGraph.{u})

/-- Poincaré duality characterization of vertex-face incidence: a dual vertex `v` and dual face
`f` are incident in `M.dual` iff the corresponding primal vertex `M.dualFaceEquivVertex f` and
primal face `M.dualVertexEquivFace v` are incident in `M`. -/
theorem incidentVertexFace_dual_iff {v : M.dual.Vertex} {f : M.dual.Face} :
    M.dual.IncidentVertexFace v f ↔
      M.IncidentVertexFace (M.dualFaceEquivVertex f) (M.dualVertexEquivFace v) := by
  rw [M.dual.incidentVertexFace_iff, M.incidentVertexFace_iff_edgeRev]
  constructor
  · rintro ⟨d, hv, hf⟩
    let d' : M.D := d
    change M.dual.vertexOf d' = v at hv
    change M.dual.faceOf d' = f at hf
    exact ⟨d', by rw [← M.dualFaceEquivVertex_faceOf d', hf],
      by rw [← M.dualVertexEquivFace_vertexOf d', hv]⟩
  · rintro ⟨d, hf, hv⟩
    exact ⟨d, M.dualVertexEquivFace.injective (by simpa using hv),
      M.dualFaceEquivVertex.injective (by simpa using hf)⟩

/-- Poincaré duality induces an isomorphism `M.coupledGraph ≃g M.dual.coupledGraph` exchanging
vertices with dual faces and faces with dual vertices. -/
def coupledGraphIsoDual : M.coupledGraph ≃g M.dual.coupledGraph where
  toFun
    | .inl v => .inr (M.dualFaceEquivVertex.symm v)
    | .inr f => .inl (M.dualVertexEquivFace.symm f)
  invFun
    | .inl v => .inr (M.dualVertexEquivFace v)
    | .inr f => .inl (M.dualFaceEquivVertex f)
  left_inv
    | .inl _ => by simp
    | .inr _ => by simp
  right_inv
    | .inl _ => by simp
    | .inr _ => by simp
  map_rel_iff' := by
    rintro (u | f₁) (v | f₂)
    · change M.dual.coupledGraph.Adj (.inr (M.dualFaceEquivVertex.symm u))
        (.inr (M.dualFaceEquivVertex.symm v)) ↔ M.coupledGraph.Adj (.inl u) (.inl v)
      rw [coupledGraph_adj_inr_inr, coupledGraph_adj_inl_inl, toSimpleGraph_adj,
        M.dualFaceEquivVertex.symm.injective.ne_iff]
      refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
      · rintro ⟨d, hd₁, hd₂⟩
        let d' : M.D := d
        change M.dual.faceOf d' = M.dualFaceEquivVertex.symm u at hd₁
        rw [M.edgeRev_dual] at hd₂
        change M.dual.faceOf (M.edgeRev d') = M.dualFaceEquivVertex.symm v at hd₂
        refine ⟨M.edgeRev d', ?_, ?_⟩
        · rw [← M.dualFaceEquivVertex_faceOf d', hd₁, Equiv.apply_symm_apply]
        · rw [← M.dualFaceEquivVertex_faceOf (M.edgeRev d'), hd₂, Equiv.apply_symm_apply]
      · rintro ⟨d, rfl, rfl⟩
        let d' : M.dual.D := M.edgeRev d
        refine ⟨d', ?_, ?_⟩
        · change M.dual.faceOf (M.edgeRev d) = M.dualFaceEquivVertex.symm (M.vertexOf d)
          rw [M.dualFaceEquivVertex_symm_vertexOf]
        · rw [M.edgeRev_dual]
          exact (M.dualFaceEquivVertex_symm_vertexOf (M.edgeRev d)).symm
    · change M.dual.coupledGraph.Adj (.inr (M.dualFaceEquivVertex.symm u))
        (.inl (M.dualVertexEquivFace.symm f₂)) ↔ M.coupledGraph.Adj (.inl u) (.inr f₂)
      rw [coupledGraph_adj_inr_inl, coupledGraph_adj_inl_inr, M.incidentVertexFace_dual_iff,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · change M.dual.coupledGraph.Adj (.inl (M.dualVertexEquivFace.symm f₁))
        (.inr (M.dualFaceEquivVertex.symm v)) ↔ M.coupledGraph.Adj (.inr f₁) (.inl v)
      rw [coupledGraph_adj_inl_inr, coupledGraph_adj_inr_inl, M.incidentVertexFace_dual_iff,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · change M.dual.coupledGraph.Adj (.inl (M.dualVertexEquivFace.symm f₁))
        (.inl (M.dualVertexEquivFace.symm f₂)) ↔ M.coupledGraph.Adj (.inr f₁) (.inr f₂)
      rw [coupledGraph_adj_inl_inl, toSimpleGraph_adj, coupledGraph_adj_inr_inr,
        M.dualVertexEquivFace.symm.injective.ne_iff]
      refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
      · rintro ⟨d, hd₁, hd₂⟩
        let d' : M.D := d
        change M.dual.vertexOf d' = M.dualVertexEquivFace.symm f₁ at hd₁
        rw [M.edgeRev_dual] at hd₂
        change M.dual.vertexOf (M.edgeRev d') = M.dualVertexEquivFace.symm f₂ at hd₂
        refine ⟨d', ?_, ?_⟩
        · rw [← M.dualVertexEquivFace_vertexOf d', hd₁, Equiv.apply_symm_apply]
        · rw [← M.dualVertexEquivFace_vertexOf (M.edgeRev d'), hd₂, Equiv.apply_symm_apply]
      · rintro ⟨d, rfl, rfl⟩
        let d' : M.dual.D := d
        refine ⟨d', ?_, ?_⟩
        · change M.dual.vertexOf d = M.dualVertexEquivFace.symm (M.faceOf d)
          rw [M.dualVertexEquivFace_symm_faceOf]
        · rw [M.edgeRev_dual]
          change M.dual.vertexOf (M.edgeRev d) =
            M.dualVertexEquivFace.symm (M.faceOf (M.edgeRev d))
          rw [M.dualVertexEquivFace_symm_faceOf]

/-- Action of `coupledGraphIsoDual` on primal vertices. -/
@[simp, grind =]
theorem coupledGraphIsoDual_apply_inl (v : M.Vertex) :
    M.coupledGraphIsoDual (.inl v) = .inr (M.dualFaceEquivVertex.symm v) := (rfl)

/-- Action of `coupledGraphIsoDual` on primal faces. -/
@[simp, grind =]
theorem coupledGraphIsoDual_apply_inr (f : M.Face) :
    M.coupledGraphIsoDual (.inr f) = .inl (M.dualVertexEquivFace.symm f) := (rfl)

/-- Action of `coupledGraphIsoDual.symm` on dual vertices. -/
@[simp, grind =]
theorem coupledGraphIsoDual_symm_apply_inl (v : M.dual.Vertex) :
    M.coupledGraphIsoDual.symm (.inl v) = .inr (M.dualVertexEquivFace v) := (rfl)

/-- Action of `coupledGraphIsoDual.symm` on dual faces. -/
@[simp, grind =]
theorem coupledGraphIsoDual_symm_apply_inr (f : M.dual.Face) :
    M.coupledGraphIsoDual.symm (.inr f) = .inl (M.dualFaceEquivVertex f) := (rfl)

end Duality

/-! ### Part 4: Coupled List Coloring and Coupled Chromatic Number -/

section ListColoring

variable (M : RibbonGraph.{u})

private theorem hasListColoring_of_iso {V W α : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {L : W → Finset α} :
    G.HasListColoring (fun v ↦ L (e v)) ↔ H.HasListColoring L := by
  simp only [SimpleGraph.hasListColoring_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun w ↦ c (e.symm w)) fun {u v} huv ↦
      c.valid (e.symm.map_adj_iff.mpr huv), fun w ↦ ?_⟩
    have hmem := hc (e.symm w)
    rwa [e.apply_symm_apply w] at hmem
  · rintro ⟨c, hc⟩
    exact ⟨c.comp e.toHom, fun v ↦ hc (e v)⟩

private theorem hasListColoring_fin_card :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ),
      (∀ i, n ≤ (L i).card) → G.HasListColoring L
  | 0, _, _ => fun _ ↦
    ⟨SimpleGraph.Coloring.mk Fin.elim0 fun {i} ↦ i.elim0, fun i ↦ i.elim0⟩
  | n + 1, G, L => fun hL ↦ by
    obtain ⟨c₀, hc₀⟩ := hasListColoring_fin_card n (G.comap Fin.castSucc)
      (fun i ↦ L i.castSucc) fun i ↦ Nat.le_of_succ_le (hL i.castSucc)
    have hlt : (Finset.univ.image c₀).card < (L (Fin.last n)).card :=
      lt_of_le_of_lt (Finset.card_image_le.trans (by simp)) (hL (Fin.last n))
    obtain ⟨y, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    let cfn : Fin (n + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) c₀ y
    refine ⟨SimpleGraph.Coloring.mk cfn fun {u v} huv ↦ ?_, Fin.lastCases ?_ fun i ↦ ?_⟩
    · rcases Fin.eq_castSucc_or_eq_last u with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last v with ⟨j, rfl⟩ | rfl
      · simpa [cfn] using c₀.valid huv
      · simpa [cfn] using fun h ↦ hy.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
      · simpa [cfn] using fun h ↦ hy.2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h.symm⟩)
      · exact (G.loopless.irrefl (Fin.last n) huv).elim
    · change cfn (Fin.last n) ∈ L (Fin.last n)
      dsimp only [cfn]
      rw [Fin.snoc_last]
      exact hy.1
    · change cfn i.castSucc ∈ L i.castSucc
      dsimp only [cfn]
      rw [Fin.snoc_castSucc]
      exact hc₀ i

/-- A ribbon graph `M` admits a coupled `L`-list coloring if its coupled graph `M.coupledGraph`
admits a proper `L`-list coloring for `L : M.Vertex ⊕ M.Face → Finset α`. -/
def HasCoupledListColoring {α : Type*} (L : M.Vertex ⊕ M.Face → Finset α) : Prop :=
  M.coupledGraph.HasListColoring L

/-- Definitional expansion of `RibbonGraph.HasCoupledListColoring`. -/
theorem hasCoupledListColoring_def {α : Type*} (L : M.Vertex ⊕ M.Face → Finset α) :
    M.HasCoupledListColoring L = M.coupledGraph.HasListColoring L := (rfl)

/-- Logical characterization of `RibbonGraph.HasCoupledListColoring`. -/
@[simp, grind =]
theorem hasCoupledListColoring_iff {α : Type*} {L : M.Vertex ⊕ M.Face → Finset α} :
    M.HasCoupledListColoring L ↔ ∃ c : M.coupledGraph.Coloring α, ∀ x, c x ∈ L x :=
  SimpleGraph.hasListColoring_iff

/-- Ribbon-graph isomorphisms preserve coupled list colorings. -/
theorem Iso.hasCoupledListColoring_iff {M N : RibbonGraph.{u}} (e : M.Iso N)
    {α : Type*} {L : N.Vertex ⊕ N.Face → Finset α} :
    M.HasCoupledListColoring (fun x ↦ L (e.coupledGraphIso x)) ↔ N.HasCoupledListColoring L :=
  hasListColoring_of_iso e.coupledGraphIso

/-- Poincaré duality preserves coupled list colorings. -/
theorem hasCoupledListColoring_iff_dual {α : Type*}
    {L : M.dual.Vertex ⊕ M.dual.Face → Finset α} :
    M.HasCoupledListColoring (fun x ↦ L (M.coupledGraphIsoDual x)) ↔
      M.dual.HasCoupledListColoring L :=
  hasListColoring_of_iso M.coupledGraphIsoDual

/-- A ribbon graph `M` is **coupled `k`-choosable** (`IsCoupledChoosable k`) if `M.coupledGraph`
admits a proper `L`-list coloring for every `ℕ`-valued list assignment `L` satisfying
`k ≤ (L x).card` for every vertex and face `x`. -/
def IsCoupledChoosable (k : ℕ) : Prop :=
  ∀ L : M.Vertex ⊕ M.Face → Finset ℕ, (∀ x, k ≤ (L x).card) → M.HasCoupledListColoring L

/-- Definitional expansion of `RibbonGraph.IsCoupledChoosable`. -/
theorem isCoupledChoosable_def (k : ℕ) :
    M.IsCoupledChoosable k =
      ∀ L : M.Vertex ⊕ M.Face → Finset ℕ, (∀ x, k ≤ (L x).card) → M.HasCoupledListColoring L :=
  (rfl)

/-- Logical characterization of `RibbonGraph.IsCoupledChoosable`. -/
@[simp, grind =]
theorem isCoupledChoosable_iff (k : ℕ) :
    M.IsCoupledChoosable k ↔
      ∀ L : M.Vertex ⊕ M.Face → Finset ℕ, (∀ x, k ≤ (L x).card) → M.HasCoupledListColoring L :=
  Iff.rfl

/-- Universe-polymorphic coloring extractor: if `M` is coupled `k`-choosable and
`L : M.Vertex ⊕ M.Face → Finset α` assigns lists of cardinality at least `k` in an arbitrary color
type `α`, then `M` admits a coupled `L`-list coloring. -/
theorem IsCoupledChoosable.hasCoupledListColoring {M : RibbonGraph.{u}} {k : ℕ} {α : Type*}
    {L : M.Vertex ⊕ M.Face → Finset α} (hM : M.IsCoupledChoosable k)
    (hL : ∀ x, k ≤ (L x).card) : M.HasCoupledListColoring L := by
  classical
  let S : Finset α := Finset.univ.biUnion L
  let e : S ≃ Fin S.card := S.equivFin
  let f : S → ℕ := fun s ↦ (e s).val
  have hf_inj : Function.Injective f := Fin.val_injective.comp e.injective
  let Lℕ : M.Vertex ⊕ M.Face → Finset ℕ := fun x ↦
    (L x).attach.image fun a ↦ f ⟨a.1, Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, a.2⟩⟩
  have hLℕ : ∀ x, k ≤ (Lℕ x).card := fun x ↦ by
    have hinj : Function.Injective (fun a : L x ↦
        f ⟨a.1, Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, a.2⟩⟩) := fun a b h ↦
      Subtype.ext (congrArg (Subtype.val : S → α) (hf_inj h))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    exact hL x
  obtain ⟨cℕ, hcℕ⟩ := (M.hasCoupledListColoring_iff).mp (hM Lℕ hLℕ)
  let c : M.Vertex ⊕ M.Face → α := fun x ↦ (Finset.mem_image.mp (hcℕ x)).choose.1
  have hc_mem : ∀ x, c x ∈ L x := fun x ↦ (Finset.mem_image.mp (hcℕ x)).choose.2
  have hc_eq : ∀ x, f ⟨c x, Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hc_mem x⟩⟩ = cℕ x :=
    fun x ↦ (Finset.mem_image.mp (hcℕ x)).choose_spec.2
  refine (M.hasCoupledListColoring_iff).mpr
    ⟨SimpleGraph.Coloring.mk c fun {x y} hadj heq ↦ ?_, hc_mem⟩
  have hS : (⟨c x, Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hc_mem x⟩⟩ : S) =
      ⟨c y, Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y, hc_mem y⟩⟩ := Subtype.ext heq
  exact cℕ.valid hadj ((hc_eq x).symm.trans ((congrArg f hS).trans (hc_eq y)))

/-- Monotonicity of coupled choosability: if `k₁ ≤ k₂` and `M` is coupled `k₁`-choosable, then
`M` is coupled `k₂`-choosable. -/
theorem IsCoupledChoosable.mono {M : RibbonGraph.{u}} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : M.IsCoupledChoosable k₁) : M.IsCoupledChoosable k₂ :=
  fun L hL ↦ h L fun x ↦ hk.trans (hL x)

/-- Coupled `k`-choosability is equivalent to list colorability for lists of exact size `k`. -/
theorem isCoupledChoosable_iff_card_eq (k : ℕ) :
    M.IsCoupledChoosable k ↔
      ∀ L : M.Vertex ⊕ M.Face → Finset ℕ, (∀ x, (L x).card = k) → M.HasCoupledListColoring L := by
  refine ⟨fun h L hL ↦ h L fun x ↦ (hL x).ge, fun h L hL ↦ ?_⟩
  have hex : ∀ x, ∃ L' ⊆ L x, L'.card = k := fun x ↦ Finset.exists_subset_card_eq (hL x)
  obtain ⟨c, hc⟩ := (M.hasCoupledListColoring_iff).mp
    (h (fun x ↦ (hex x).choose) fun x ↦ (hex x).choose_spec.2)
  exact (M.hasCoupledListColoring_iff).mpr ⟨c, fun x ↦ (hex x).choose_spec.1 (hc x)⟩

/-- Every finite ribbon graph `M` is coupled `k`-choosable for `k = card (M.Vertex ⊕ M.Face)`. -/
theorem exists_isCoupledChoosable : ∃ k : ℕ, M.IsCoupledChoosable k := by
  refine ⟨Fintype.card (M.Vertex ⊕ M.Face), fun L hL ↦ ?_⟩
  let e := Fintype.equivFin (M.Vertex ⊕ M.Face)
  let eG : M.coupledGraph.comap e.symm ≃g M.coupledGraph :=
    ⟨e.symm, fun {i j} ↦ Iff.rfl⟩
  exact (hasListColoring_of_iso eG).mp
    (hasListColoring_fin_card _ _ (fun i ↦ L (e.symm i)) fun i ↦ hL (e.symm i))

/-- Ribbon-graph isomorphisms preserve coupled `k`-choosability. -/
theorem Iso.isCoupledChoosable_iff {M N : RibbonGraph.{u}} (e : M.Iso N) (k : ℕ) :
    M.IsCoupledChoosable k ↔ N.IsCoupledChoosable k := by
  have hmp : ∀ {A B : RibbonGraph.{u}} (φ : A.Iso B),
      A.IsCoupledChoosable k → B.IsCoupledChoosable k := fun φ h L hL ↦
    φ.hasCoupledListColoring_iff.mp (h (fun x ↦ L (φ.coupledGraphIso x)) fun x ↦ hL _)
  exact ⟨hmp e, hmp e.symm⟩

/-- Poincaré duality preserves coupled `k`-choosability. -/
theorem isCoupledChoosable_dual_iff (k : ℕ) :
    M.dual.IsCoupledChoosable k ↔ M.IsCoupledChoosable k := by
  constructor
  · intro h L hL
    have h' := h (fun x ↦ L (M.coupledGraphIsoDual.symm x)) fun x ↦ hL _
    rw [← M.hasCoupledListColoring_iff_dual] at h'
    simpa using h'
  · intro h L hL
    exact M.hasCoupledListColoring_iff_dual.mp
      (h (fun x ↦ L (M.coupledGraphIsoDual x)) fun x ↦ hL _)

/-- The **list coupled chromatic number** $\chi_{l}''(M)$ (or coupled choice number), defined as
the least `k : ℕ` for which `M` is coupled `k`-choosable. -/
noncomputable def coupledChromaticNumber : ℕ :=
  sInf {k : ℕ | M.IsCoupledChoosable k}

/-- Definitional expansion of `RibbonGraph.coupledChromaticNumber`. -/
theorem coupledChromaticNumber_def :
    M.coupledChromaticNumber = sInf {k : ℕ | M.IsCoupledChoosable k} := (rfl)

/-- Every ribbon graph is coupled choosable with `M.coupledChromaticNumber` colors. -/
theorem isCoupledChoosable_coupledChromaticNumber :
    M.IsCoupledChoosable M.coupledChromaticNumber :=
  Nat.sInf_mem (show Set.Nonempty {k : ℕ | M.IsCoupledChoosable k} from M.exists_isCoupledChoosable)

/-- `M.coupledChromaticNumber ≤ k` if and only if `M` is coupled `k`-choosable. -/
theorem coupledChromaticNumber_le_iff {k : ℕ} :
    M.coupledChromaticNumber ≤ k ↔ M.IsCoupledChoosable k :=
  ⟨fun h ↦ M.isCoupledChoosable_coupledChromaticNumber.mono h, fun h ↦ Nat.sInf_le h⟩

/-- `k ≤ M.coupledChromaticNumber` if and only if `M` is not coupled `m`-choosable for any
`m < k`. -/
theorem le_coupledChromaticNumber_iff {k : ℕ} :
    k ≤ M.coupledChromaticNumber ↔ ∀ m < k, ¬ M.IsCoupledChoosable m := by
  refine ⟨fun hk m hm hM ↦ ?_, fun h ↦ ?_⟩
  · have hle : M.coupledChromaticNumber ≤ m := M.coupledChromaticNumber_le_iff.mpr hM
    omega
  · by_contra hlt
    push Not at hlt
    exact h _ hlt M.isCoupledChoosable_coupledChromaticNumber

/-- Characterization of `M.coupledChromaticNumber = k`. -/
theorem coupledChromaticNumber_eq_iff {k : ℕ} :
    M.coupledChromaticNumber = k ↔
      M.IsCoupledChoosable k ∧ ∀ m < k, ¬ M.IsCoupledChoosable m := by
  rw [le_antisymm_iff, M.coupledChromaticNumber_le_iff, M.le_coupledChromaticNumber_iff]

/-- Ribbon-graph isomorphisms preserve the list coupled chromatic number. -/
theorem Iso.coupledChromaticNumber_eq {M N : RibbonGraph.{u}} (e : M.Iso N) :
    M.coupledChromaticNumber = N.coupledChromaticNumber := by
  simp only [coupledChromaticNumber_def, e.isCoupledChoosable_iff]

/-- Poincaré duality preserves the list coupled chromatic number. -/
@[simp]
theorem coupledChromaticNumber_dual :
    M.dual.coupledChromaticNumber = M.coupledChromaticNumber := by
  simp only [coupledChromaticNumber_def, isCoupledChoosable_dual_iff]

/-- Every ribbon graph with at least one dart has list coupled chromatic number at least `2`
(since any dart induces an edge between its vertex and its face in `M.coupledGraph`). -/
theorem two_le_coupledChromaticNumber_of_nonempty (hD : Nonempty M.D) :
    2 ≤ M.coupledChromaticNumber := by
  refine M.le_coupledChromaticNumber_iff.mpr fun m hm hM ↦ ?_
  have h1 : M.IsCoupledChoosable 1 := hM.mono (by omega)
  obtain ⟨c, hc⟩ := (M.hasCoupledListColoring_iff).mp (h1 (fun _ ↦ ({0} : Finset ℕ)) fun _ ↦ rfl.le)
  obtain ⟨d⟩ := hD
  have hadj : M.coupledGraph.Adj (.inl (M.vertexOf d)) (.inr (M.faceOf d)) :=
    M.incidentVertexFace_vertexOf d
  exact c.valid hadj
    ((Finset.mem_singleton.mp (hc _)).trans (Finset.mem_singleton.mp (hc _)).symm)

/-- Every ribbon graph with at least one dart has strictly positive list coupled chromatic
number. -/
theorem coupledChromaticNumber_pos_of_nonempty (hD : Nonempty M.D) :
    0 < M.coupledChromaticNumber :=
  lt_of_lt_of_le (by decide) (M.two_le_coupledChromaticNumber_of_nonempty hD)

end ListColoring

/-! ### Part 5: IO-Graphs -/

section IOGraph

variable (M : RibbonGraph.{u})

/-- A ribbon graph `M` is an **IO-graph** (inner-outer graph) if it is planar and simple and
possesses an outer face `f₀` such that the vertices not incident to `f₀` (inner vertices) form an
independent set (every dart starting at an inner vertex ends at an outer vertex). -/
def IsIOGraph : Prop :=
  M.IsPlanar ∧ M.IsSimple ∧ ∃ f₀ : M.Face, ∀ d : M.D,
    ¬ M.IncidentVertexFace (M.vertexOf d) f₀ →
      M.IncidentVertexFace (M.vertexOf (M.edgeRev d)) f₀

/-- Definitional expansion of `RibbonGraph.IsIOGraph`. -/
theorem isIOGraph_def :
    M.IsIOGraph = (M.IsPlanar ∧ M.IsSimple ∧ ∃ f₀ : M.Face, ∀ d : M.D,
      ¬ M.IncidentVertexFace (M.vertexOf d) f₀ →
        M.IncidentVertexFace (M.vertexOf (M.edgeRev d)) f₀) := (rfl)

/-- Logical characterization of `RibbonGraph.IsIOGraph`. -/
@[grind =]
theorem isIOGraph_iff :
    M.IsIOGraph ↔ M.IsPlanar ∧ M.IsSimple ∧ ∃ f₀ : M.Face, ∀ d : M.D,
      ¬ M.IncidentVertexFace (M.vertexOf d) f₀ →
        M.IncidentVertexFace (M.vertexOf (M.edgeRev d)) f₀ := Iff.rfl

end IOGraph

/-- Ribbon-graph isomorphisms preserve and reflect `RibbonGraph.IsIOGraph`. -/
theorem Iso.isIOGraph_iff {M N : RibbonGraph.{u}} (e : M.Iso N) :
    M.IsIOGraph ↔ N.IsIOGraph := by
  have hmp : ∀ {A B : RibbonGraph.{u}} (φ : A.Iso B), A.IsIOGraph → B.IsIOGraph := by
    rintro A B φ ⟨hpl, hsi, f₀, hf₀⟩
    refine ⟨φ.isPlanar_iff.mp hpl, φ.isSimple_iff.mp hsi, φ.faceEquiv f₀, fun d hd ↦ ?_⟩
    have hnot : ¬ A.IncidentVertexFace (A.vertexOf (φ.dart.symm d)) f₀ := fun hinc ↦
      hd (by simpa [φ.vertexEquiv_vertexOf, φ.dart.apply_symm_apply] using
        φ.incidentVertexFace_iff.mp hinc)
    have hinc' := φ.incidentVertexFace_iff.mp (hf₀ (φ.dart.symm d) hnot)
    have hrev : φ.dart (A.edgeRev (φ.dart.symm d)) = B.edgeRev d := by
      rw [φ.map_edgeRev, φ.dart.apply_symm_apply]
    rw [φ.vertexEquiv_vertexOf, hrev] at hinc'
    exact hinc'
  exact ⟨hmp e, hmp e.symm⟩

/-! ### Part 6: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem quotient_lift_perm_eq {α β : Type*} (σ : Equiv.Perm α) (f : α → β)
    (hf : ∀ x, f (σ x) = f x) {a b : α} (hab : σ.SameCycle a b) : f a = f b := by
  obtain ⟨k, rfl⟩ := hab
  have hf_inv : ∀ x, f (σ⁻¹ x) = f x := fun x ↦ by
    have h := hf (σ⁻¹ x)
    have hinv : σ (σ⁻¹ x) = x := by
      change (σ * σ⁻¹) x = x
      simp
    rw [hinv] at h
    exact h.symm
  have hnat : ∀ (n : ℕ) (x : α), f ((σ ^ n) x) = f x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ i ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, hf, ih]
  have hneg : ∀ (n : ℕ) (x : α), f ((σ⁻¹ ^ n) x) = f x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ i ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, hf_inv, ih]
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact (hnat n a).symm
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact (hneg (n + 1) a).symm

private theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ d : Fin 4, P d
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3

private theorem planarBouquet_vertex_eq (v : planarBouquet.Vertex) :
    v = planarBouquet.vertexOf (0 : Fin 4) := by
  induction v using Quotient.inductionOn with
  | h d =>
    change planarBouquet.vertexOf (d : Fin 4) = planarBouquet.vertexOf (0 : Fin 4)
    fin_cases d <;> exact Quotient.sound (by
      change (finRotate 4).SameCycle _ _
      decide)

private theorem planarBouquet_face_cases (f : planarBouquet.Face) :
    f = planarBouquet.faceOf (0 : Fin 4) ∨ f = planarBouquet.faceOf (1 : Fin 4) ∨
      f = planarBouquet.faceOf (3 : Fin 4) := by
  induction f using Quotient.inductionOn with
  | h d =>
    revert d
    refine fin4_cases (Or.inl rfl) (Or.inr (Or.inl rfl)) ?_ (Or.inr (Or.inr rfl))
    exact Or.inl (Quotient.sound ⟨1, by
      rw [zpow_one, planarBouquet.facePerm_eq_rot_inv_mul_edgeRev]
      rfl⟩)

/-- Positive witness: `planarBouquet` is coupled `3`-choosable. -/
theorem isCoupledChoosable_planarBouquet_three : planarBouquet.IsCoupledChoosable 3 := by
  intro L hL
  let v : planarBouquet.Vertex := planarBouquet.vertexOf (0 : Fin 4)
  let f0 : planarBouquet.Face := planarBouquet.faceOf (0 : Fin 4)
  let f1 : planarBouquet.Face := planarBouquet.faceOf (1 : Fin 4)
  let f3 : planarBouquet.Face := planarBouquet.faceOf (3 : Fin 4)
  have hf01 : f0 ≠ f1 := by decide
  have hf03 : f0 ≠ f3 := by decide
  have hf13 : f1 ≠ f3 := by decide
  have hnadj13 : ¬ planarBouquet.coupledGraph.Adj (.inr f1) (.inr f3) := by decide
  obtain ⟨cv, hcv⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (hL (.inl v)))
  have hcard0 : 0 < ((L (.inr f0)).erase cv).card := by
    have := Finset.pred_card_le_card_erase (s := L (.inr f0)) (a := cv)
    have := hL (.inr f0); omega
  obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hcard0
  have hc0L : c0 ∈ L (.inr f0) := Finset.mem_of_mem_erase hc0
  have hc0v : c0 ≠ cv := Finset.ne_of_mem_erase hc0
  have hcard1 : 0 < (((L (.inr f1)).erase cv).erase c0).card := by
    have h1 := Finset.pred_card_le_card_erase (s := L (.inr f1)) (a := cv)
    have h2 := Finset.pred_card_le_card_erase (s := (L (.inr f1)).erase cv) (a := c0)
    have := hL (.inr f1); omega
  obtain ⟨c1, hc1⟩ := Finset.card_pos.mp hcard1
  have hc1L : c1 ∈ L (.inr f1) := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc1)
  have hc1_0 : c1 ≠ c0 := Finset.ne_of_mem_erase hc1
  have hc1_v : c1 ≠ cv := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc1)
  have hcard3 : 0 < (((L (.inr f3)).erase cv).erase c0).card := by
    have h1 := Finset.pred_card_le_card_erase (s := L (.inr f3)) (a := cv)
    have h2 := Finset.pred_card_le_card_erase (s := (L (.inr f3)).erase cv) (a := c0)
    have := hL (.inr f3); omega
  obtain ⟨c3, hc3⟩ := Finset.card_pos.mp hcard3
  have hc3L : c3 ∈ L (.inr f3) := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc3)
  have hc3_0 : c3 ≠ c0 := Finset.ne_of_mem_erase hc3
  have hc3_v : c3 ≠ cv := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc3)
  let col : planarBouquet.Vertex ⊕ planarBouquet.Face → ℕ
    | .inl _ => cv
    | .inr f => if f = f0 then c0 else if f = f1 then c1 else c3
  have hcol_v : ∀ w, col (.inl w) = cv := fun _ ↦ rfl
  have hcol_f0 : col (.inr f0) = c0 := by simp [col]
  have hcol_f1 : col (.inr f1) = c1 := by simp [col, hf01.symm]
  have hcol_f3 : col (.inr f3) = c3 := by simp [col, hf03.symm, hf13.symm]
  have hcol_mem : ∀ x, col x ∈ L x := by
    rintro (w | f)
    · rw [planarBouquet_vertex_eq w]; exact hcv
    · rcases planarBouquet_face_cases f with rfl | rfl | rfl
      · change col (.inr f0) ∈ L (.inr f0); rwa [hcol_f0]
      · change col (.inr f1) ∈ L (.inr f1); rwa [hcol_f1]
      · change col (.inr f3) ∈ L (.inr f3); rwa [hcol_f3]
  refine (planarBouquet.hasCoupledListColoring_iff).mpr
    ⟨SimpleGraph.Coloring.mk col fun {x y} hadj ↦ ?_, hcol_mem⟩
  rcases x with u | f <;> rcases y with w | g
  · rw [planarBouquet_vertex_eq u, planarBouquet_vertex_eq w] at hadj
    exact (planarBouquet.coupledGraph.loopless.irrefl _ hadj).elim
  · rcases planarBouquet_face_cases g with rfl | rfl | rfl
    · change col (.inl u) ≠ col (.inr f0); rw [hcol_v u, hcol_f0]; exact hc0v.symm
    · change col (.inl u) ≠ col (.inr f1); rw [hcol_v u, hcol_f1]; exact hc1_v.symm
    · change col (.inl u) ≠ col (.inr f3); rw [hcol_v u, hcol_f3]; exact hc3_v.symm
  · rcases planarBouquet_face_cases f with rfl | rfl | rfl
    · change col (.inr f0) ≠ col (.inl w); rw [hcol_v w, hcol_f0]; exact hc0v
    · change col (.inr f1) ≠ col (.inl w); rw [hcol_v w, hcol_f1]; exact hc1_v
    · change col (.inr f3) ≠ col (.inl w); rw [hcol_v w, hcol_f3]; exact hc3_v
  · rcases planarBouquet_face_cases f with rfl | rfl | rfl <;>
      rcases planarBouquet_face_cases g with rfl | rfl | rfl
    · exact (planarBouquet.coupledGraph.loopless.irrefl _ hadj).elim
    · change col (.inr f0) ≠ col (.inr f1); rw [hcol_f0, hcol_f1]; exact hc1_0.symm
    · change col (.inr f0) ≠ col (.inr f3); rw [hcol_f0, hcol_f3]; exact hc3_0.symm
    · change col (.inr f1) ≠ col (.inr f0); rw [hcol_f1, hcol_f0]; exact hc1_0
    · exact (planarBouquet.coupledGraph.loopless.irrefl _ hadj).elim
    · exact (hnadj13 hadj).elim
    · change col (.inr f3) ≠ col (.inr f0); rw [hcol_f3, hcol_f0]; exact hc3_0
    · exact (hnadj13 hadj.symm).elim
    · exact (planarBouquet.coupledGraph.loopless.irrefl _ hadj).elim

/-- Sharpness witness: `planarBouquet` is not coupled `2`-choosable, since its vertex together
with the outer face `faceOf 0` and inner face `faceOf 1` form a triangle in
`planarBouquet.coupledGraph`. -/
theorem not_isCoupledChoosable_planarBouquet_two : ¬ planarBouquet.IsCoupledChoosable 2 := by
  intro h
  obtain ⟨c, hc⟩ := (planarBouquet.hasCoupledListColoring_iff).mp
    (h (fun _ ↦ ({0, 1} : Finset ℕ)) fun _ ↦ by decide)
  let x : planarBouquet.Vertex ⊕ planarBouquet.Face := .inl (planarBouquet.vertexOf (0 : Fin 4))
  let y : planarBouquet.Vertex ⊕ planarBouquet.Face := .inr (planarBouquet.faceOf (0 : Fin 4))
  let z : planarBouquet.Vertex ⊕ planarBouquet.Face := .inr (planarBouquet.faceOf (1 : Fin 4))
  have hxy : c x ≠ c y := c.valid (by decide : planarBouquet.coupledGraph.Adj x y)
  have hxz : c x ≠ c z := c.valid (by decide : planarBouquet.coupledGraph.Adj x z)
  have hyz : c y ≠ c z := c.valid (by decide : planarBouquet.coupledGraph.Adj y z)
  have hx := hc x
  have hy := hc y
  have hz := hc z
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  omega

/-- The list coupled chromatic number of `planarBouquet` equals `3`. -/
theorem coupledChromaticNumber_planarBouquet : planarBouquet.coupledChromaticNumber = 3 := by
  refine planarBouquet.coupledChromaticNumber_eq_iff.mpr
    ⟨isCoupledChoosable_planarBouquet_three, fun m hm hM ↦ ?_⟩
  exact not_isCoupledChoosable_planarBouquet_two (hM.mono (by omega))

/-- The planar tetrahedral ribbon graph (`K₄`) on `Fin 12` darts, having `4` vertices (three
outer vertices `0, 1, 2` incident to the outer face `faceOf 2` and one interior vertex `3`),
`6` edges, and `4` triangular faces. -/
@[expose] def planarTetrahedron : RibbonGraph.{0} where
  D := Fin 12
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.mk
    (![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9] : Fin 12 → Fin 12)
    (![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10] : Fin 12 → Fin 12)
    (by decide) (by decide)
  edgeRev := Equiv.mk
    (![5, 9, 6, 8, 10, 0, 2, 11, 3, 1, 4, 7] : Fin 12 → Fin 12)
    (![5, 9, 6, 8, 10, 0, 2, 11, 3, 1, 4, 7] : Fin 12 → Fin 12)
    (by decide) (by decide)
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

private def td (k : Fin 12) : planarTetrahedron.D := k

private theorem fin12_cases {P : Fin 12 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5)
    (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) :
    ∀ d : Fin 12, P d
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7
  | ⟨8, _⟩ => h8 | ⟨9, _⟩ => h9 | ⟨10, _⟩ => h10 | ⟨11, _⟩ => h11

private theorem fin12_cases_D {P : planarTetrahedron.D → Prop}
    (h0 : P (td 0)) (h1 : P (td 1)) (h2 : P (td 2)) (h3 : P (td 3))
    (h4 : P (td 4)) (h5 : P (td 5)) (h6 : P (td 6)) (h7 : P (td 7))
    (h8 : P (td 8)) (h9 : P (td 9)) (h10 : P (td 10)) (h11 : P (td 11)) :
    ∀ d : planarTetrahedron.D, P d :=
  fun d ↦ fin12_cases h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 d

private def tetraVertexToFin : planarTetrahedron.Vertex → Fin 4 :=
  Quotient.lift (fun d : Fin 12 ↦ (⟨d.val / 3, by omega⟩ : Fin 4)) fun a b hab ↦
    quotient_lift_perm_eq planarTetrahedron.rot
      (fun d : Fin 12 ↦ (⟨d.val / 3, by omega⟩ : Fin 4)) (fun x ↦ by revert x; decide) hab

private theorem tetraVertexToFin_vertexOf (d : planarTetrahedron.D) :
    tetraVertexToFin (planarTetrahedron.vertexOf d) = ⟨d.val / 3, by omega⟩ := by
  rw [planarTetrahedron.vertexOf_def]
  rfl

private def tetraFinToVertex (i : Fin 4) : planarTetrahedron.Vertex :=
  match i with
  | 0 => planarTetrahedron.vertexOf (td 0)
  | 1 => planarTetrahedron.vertexOf (td 3)
  | 2 => planarTetrahedron.vertexOf (td 6)
  | 3 => planarTetrahedron.vertexOf (td 9)

private theorem tetra_rot_sameCycle_rep (d : Fin 12) :
    planarTetrahedron.rot.SameCycle d ⟨3 * (d.val / 3), by omega⟩ := by
  revert d
  refine fin12_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first
    | exact ⟨0, rfl⟩
    | exact ⟨1, by rw [zpow_one]; rfl⟩
    | exact ⟨-1, by rw [zpow_neg_one]; rfl⟩

private def tetraVertexEquiv : planarTetrahedron.Vertex ≃ Fin 4 where
  toFun := tetraVertexToFin
  invFun := tetraFinToVertex
  left_inv v := by
    induction v using Quotient.inductionOn with
    | h d =>
      have hs : planarTetrahedron.vertexOf d =
          planarTetrahedron.vertexOf (td ⟨3 * (d.val / 3), by omega⟩) :=
        Quotient.sound (s := Equiv.Perm.SameCycle.setoid planarTetrahedron.rot)
          (tetra_rot_sameCycle_rep d)
      revert d
      refine fin12_cases_D ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact fun h ↦ h.symm
  right_inv i := by
    fin_cases i <;> simp [tetraFinToVertex, tetraVertexToFin_vertexOf] <;> simp [td]

private def tetraFaceFun : Fin 12 → Fin 4 :=
  ![2, 1, 3, 0, 2, 3, 1, 0, 3, 2, 0, 1]

private def tetraFaceToFin : planarTetrahedron.Face → Fin 4 :=
  Quotient.lift tetraFaceFun fun a b hab ↦
    quotient_lift_perm_eq planarTetrahedron.facePerm tetraFaceFun
      (fun x ↦ by
        rw [planarTetrahedron.facePerm_eq_rot_inv_mul_edgeRev]
        revert x
        refine fin12_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl) hab

private theorem tetraFaceToFin_faceOf (d : planarTetrahedron.D) :
    tetraFaceToFin (planarTetrahedron.faceOf d) = tetraFaceFun d := by
  rw [planarTetrahedron.faceOf_def]
  rfl

private def tetraFinToFaceDart (i : Fin 4) : planarTetrahedron.D :=
  match i with
  | 0 => td 3
  | 1 => td 6
  | 2 => td 0
  | 3 => td 2

private def tetraFinToFace (i : Fin 4) : planarTetrahedron.Face :=
  planarTetrahedron.faceOf (tetraFinToFaceDart i)

private theorem tetra_face_sameCycle_rep (d : Fin 12) :
    planarTetrahedron.facePerm.SameCycle d (tetraFinToFaceDart (tetraFaceFun d)) := by
  revert d
  refine fin12_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first
    | exact ⟨0, rfl⟩
    | exact ⟨1, by
        rw [zpow_one, planarTetrahedron.facePerm_eq_rot_inv_mul_edgeRev]
        rfl⟩
    | exact ⟨-1, by
        rw [zpow_neg_one, planarTetrahedron.facePerm_def, inv_inv]
        rfl⟩

private def tetraFaceEquiv : planarTetrahedron.Face ≃ Fin 4 where
  toFun := tetraFaceToFin
  invFun := tetraFinToFace
  left_inv f := by
    induction f using Quotient.inductionOn with
    | h d =>
      exact (Quotient.sound (s := Equiv.Perm.SameCycle.setoid planarTetrahedron.facePerm)
        (tetra_face_sameCycle_rep d)).symm
  right_inv i := by
    fin_cases i <;> dsimp only [tetraFinToFace, tetraFinToFaceDart] <;>
      rw [tetraFaceToFin_faceOf] <;> rfl

/-- `planarTetrahedron` has `12` darts. -/
@[simp]
theorem card_D_planarTetrahedron : Fintype.card planarTetrahedron.D = 12 :=
  Fintype.card_fin 12

/-- `planarTetrahedron` has `4` vertices. -/
@[simp]
theorem vertexCount_planarTetrahedron : planarTetrahedron.vertexCount = 4 := by
  rw [planarTetrahedron.vertexCount_def, Fintype.card_congr tetraVertexEquiv, Fintype.card_fin]

/-- `planarTetrahedron` has `6` edges. -/
@[simp]
theorem edgeCount_planarTetrahedron : planarTetrahedron.edgeCount = 6 := by
  have h := planarTetrahedron.two_mul_edgeCount
  rw [card_D_planarTetrahedron] at h
  omega

/-- `planarTetrahedron` has `4` faces. -/
@[simp]
theorem faceCount_planarTetrahedron : planarTetrahedron.faceCount = 4 := by
  rw [planarTetrahedron.faceCount_def, Fintype.card_congr tetraFaceEquiv, Fintype.card_fin]

/-- `planarTetrahedron` has Euler characteristic `2`. -/
@[simp]
theorem eulerChar_planarTetrahedron : planarTetrahedron.eulerChar = 2 := by
  rw [planarTetrahedron.eulerChar_def, vertexCount_planarTetrahedron, edgeCount_planarTetrahedron,
    faceCount_planarTetrahedron]
  rfl

/-- `planarTetrahedron` has genus `0`. -/
@[simp]
theorem genus_planarTetrahedron : planarTetrahedron.genus = 0 := by
  rw [planarTetrahedron.genus_def, eulerChar_planarTetrahedron]
  rfl

/-- `planarTetrahedron` is connected. -/
@[simp]
theorem isConnected_planarTetrahedron : planarTetrahedron.IsConnected := by
  rw [planarTetrahedron.isConnected_iff]
  refine ⟨⟨td 0⟩, ?_⟩
  let r : planarTetrahedron.monodromyGroup :=
    ⟨planarTetrahedron.rot, planarTetrahedron.rot_mem_monodromyGroup⟩
  let e : planarTetrahedron.monodromyGroup :=
    ⟨planarTetrahedron.edgeRev, planarTetrahedron.edgeRev_mem_monodromyGroup⟩
  have horb : ∀ d : planarTetrahedron.D,
      ∃ g : planarTetrahedron.monodromyGroup, g • td 0 = d := by
    intro d
    revert d
    refine fin12_cases_D ⟨1, rfl⟩ ⟨r, rfl⟩ ⟨r * r, rfl⟩ ⟨r * e, rfl⟩ ⟨r * r * e, rfl⟩
      ⟨e, rfl⟩ ⟨e * (r * r), rfl⟩ ⟨r * (e * (r * r)), rfl⟩ ⟨r * r * (e * (r * r)), rfl⟩
      ⟨e * r, rfl⟩ ⟨r * (e * r), rfl⟩ ⟨r * r * (e * r), rfl⟩
  refine MulAction.IsPretransitive.mk fun x y ↦ ?_
  obtain ⟨gx, hgx⟩ := horb x
  obtain ⟨gy, hgy⟩ := horb y
  refine ⟨gy * gx⁻¹, ?_⟩
  rw [mul_smul, ← hgx, inv_smul_smul, hgy]

/-- `planarTetrahedron` is planar. -/
@[simp]
theorem isPlanar_planarTetrahedron : planarTetrahedron.IsPlanar :=
  planarTetrahedron.isPlanar_iff.mpr ⟨isConnected_planarTetrahedron, genus_planarTetrahedron⟩

/-- `planarTetrahedron` is simple (no loops or parallel edges). -/
theorem isSimple_planarTetrahedron : planarTetrahedron.IsSimple := by
  rw [planarTetrahedron.isSimple_iff]
  have hloop : ∀ a : Fin 12,
      (⟨a.val / 3, by omega⟩ : Fin 4) ≠
        ⟨(planarTetrahedron.edgeRev a).val / 3, by omega⟩ := by decide
  have hpar : ∀ a b : Fin 12,
      (⟨a.val / 3, by omega⟩ : Fin 4) = ⟨b.val / 3, by omega⟩ →
      (⟨(planarTetrahedron.edgeRev a).val / 3, by omega⟩ : Fin 4) =
        ⟨(planarTetrahedron.edgeRev b).val / 3, by omega⟩ → a = b := by decide
  refine ⟨fun d hd ↦ ?_, fun d₁ d₂ hsrc htgt ↦ ?_⟩
  · have h := congrArg tetraVertexToFin hd
    rw [tetraVertexToFin_vertexOf, tetraVertexToFin_vertexOf] at h
    exact hloop d h
  · have h1 := congrArg tetraVertexToFin hsrc
    have h2 := congrArg tetraVertexToFin htgt
    rw [tetraVertexToFin_vertexOf, tetraVertexToFin_vertexOf] at h1 h2
    exact hpar d₁ d₂ h1 h2

/-- `planarTetrahedron` is an IO-graph with outer face `faceOf 2` and an interior vertex
`vertexOf 9` not incident to `faceOf 2`. -/
theorem isIOGraph_planarTetrahedron :
    planarTetrahedron.IsIOGraph ∧
      ∃ (f₀ : planarTetrahedron.Face) (v : planarTetrahedron.Vertex),
        (∀ d : planarTetrahedron.D,
          ¬ planarTetrahedron.IncidentVertexFace (planarTetrahedron.vertexOf d) f₀ →
            planarTetrahedron.IncidentVertexFace (planarTetrahedron.vertexOf
              (planarTetrahedron.edgeRev d)) f₀) ∧
        ¬ planarTetrahedron.IncidentVertexFace v f₀ := by
  let f₀ : planarTetrahedron.Face := planarTetrahedron.faceOf (td 2)
  have himp : ∀ a b : Fin 12,
      (⟨b.val / 3, by omega⟩ : Fin 4) = ⟨a.val / 3, by omega⟩ →
        tetraFaceFun b = 3 → (⟨a.val / 3, by omega⟩ : Fin 4) ≠ 3 := by decide
  have hcase_fin : ∀ a : Fin 12, (⟨a.val / 3, by omega⟩ : Fin 4) ≠ 3 →
      (⟨a.val / 3, by omega⟩ : Fin 4) = 0 ∨ (⟨a.val / 3, by omega⟩ : Fin 4) = 1 ∨
        (⟨a.val / 3, by omega⟩ : Fin 4) = 2 := by decide
  have hf_val : ∀ d : planarTetrahedron.D,
      planarTetrahedron.IncidentVertexFace (planarTetrahedron.vertexOf d) f₀ ↔
        tetraVertexToFin (planarTetrahedron.vertexOf d) ≠ 3 := by
    intro d
    constructor
    · rintro ⟨d', hd', hf'⟩
      have hv := congrArg tetraVertexToFin hd'
      have hf := congrArg tetraFaceToFin hf'
      rw [tetraVertexToFin_vertexOf, tetraVertexToFin_vertexOf] at hv
      rw [tetraFaceToFin_faceOf] at hf
      have hf₀ : tetraFaceToFin f₀ = 3 := by
        change tetraFaceToFin (planarTetrahedron.faceOf (td 2)) = 3
        rw [tetraFaceToFin_faceOf]
        rfl
      rw [hf₀] at hf
      rw [tetraVertexToFin_vertexOf]
      exact himp d d' hv hf
    · intro hne
      rw [tetraVertexToFin_vertexOf] at hne
      rcases hcase_fin d hne with h0 | h1 | h2
      · refine ⟨td 2, tetraVertexEquiv.injective ?_, rfl⟩
        change tetraVertexToFin (planarTetrahedron.vertexOf (td 2)) =
          tetraVertexToFin (planarTetrahedron.vertexOf d)
        rw [tetraVertexToFin_vertexOf, tetraVertexToFin_vertexOf]
        exact h0.symm
      · refine ⟨td 5, tetraVertexEquiv.injective ?_, ?_⟩
        · change tetraVertexToFin (planarTetrahedron.vertexOf (td 5)) =
            tetraVertexToFin (planarTetrahedron.vertexOf d)
          rw [tetraVertexToFin_vertexOf, tetraVertexToFin_vertexOf]
          exact h1.symm
        · exact Quotient.sound (s := Equiv.Perm.SameCycle.setoid planarTetrahedron.facePerm)
            (tetra_face_sameCycle_rep 5)
      · refine ⟨td 8, tetraVertexEquiv.injective ?_, ?_⟩
        · change tetraVertexToFin (planarTetrahedron.vertexOf (td 8)) =
            tetraVertexToFin (planarTetrahedron.vertexOf d)
          rw [tetraVertexToFin_vertexOf, tetraVertexToFin_vertexOf]
          exact h2.symm
        · exact Quotient.sound (s := Equiv.Perm.SameCycle.setoid planarTetrahedron.facePerm)
            (tetra_face_sameCycle_rep 8)
  have hio_fin : ∀ a : Fin 12,
      (⟨a.val / 3, by omega⟩ : Fin 4) = 3 →
        (⟨(planarTetrahedron.edgeRev a).val / 3, by omega⟩ : Fin 4) ≠ 3 := by decide
  have hio : ∀ d : planarTetrahedron.D,
      ¬ planarTetrahedron.IncidentVertexFace (planarTetrahedron.vertexOf d) f₀ →
        planarTetrahedron.IncidentVertexFace (planarTetrahedron.vertexOf
          (planarTetrahedron.edgeRev d)) f₀ := by
    intro d hd
    rw [hf_val d, tetraVertexToFin_vertexOf] at hd
    push Not at hd
    rw [hf_val, tetraVertexToFin_vertexOf]
    exact hio_fin d hd
  have hint : ¬ planarTetrahedron.IncidentVertexFace
      (planarTetrahedron.vertexOf (td 9)) f₀ := by
    rw [hf_val, tetraVertexToFin_vertexOf]
    decide
  exact ⟨⟨isPlanar_planarTetrahedron, isSimple_planarTetrahedron, f₀, hio⟩,
    f₀, planarTetrahedron.vertexOf (td 9), hio, hint⟩

private theorem exists_listColoring_matching :
    ∀ (m : ℕ) {ι : Type} [Fintype ι] (L : ι × Bool → Finset ℕ),
      Fintype.card ι = m → (∀ x, m ≤ (L x).card) →
      ∃ c : ι × Bool → ℕ, (∀ x, c x ∈ L x) ∧ ∀ x y, x.1 ≠ y.1 → c x ≠ c y
  | 0, ι, _, L, hm, _ => by
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hm
    exact ⟨fun x ↦ isEmptyElim x.1, fun x ↦ isEmptyElim x.1, fun x ↦ isEmptyElim x.1⟩
  | n + 1, ι, _, L, hm, hL => by
    classical
    by_cases hshared : ∃ (i : ι) (col : ℕ), col ∈ L (i, false) ∧ col ∈ L (i, true)
    · obtain ⟨i, col, hcolF, hcolT⟩ := hshared
      let ι' := {j : ι // j ≠ i}
      have hm' : Fintype.card ι' = n := by
        have h := Fintype.card_subtype_compl (fun j : ι ↦ j = i)
        simp only [Fintype.card_unique] at h
        exact h.trans (by rw [hm]; rfl)
      let L' : ι' × Bool → Finset ℕ := fun x ↦ (L (x.1.1, x.2)).erase col
      have hL' : ∀ x, n ≤ (L' x).card := fun x ↦
        calc n = (n + 1) - 1 := by omega
          _ ≤ (L (x.1.1, x.2)).card - 1 := Nat.sub_le_sub_right (hL _) 1
          _ ≤ (L' x).card := Finset.pred_card_le_card_erase
      obtain ⟨c', hc'_mem, hc'_ne⟩ := exists_listColoring_matching n L' hm' hL'
      refine ⟨fun x ↦ if h : x.1 = i then col else c' (⟨x.1, h⟩, x.2), fun x ↦ ?_,
        fun x y hxy ↦ ?_⟩
      · by_cases hx : x.1 = i
        · simp only [hx, ↓reduceDIte]
          rcases x with ⟨a, b⟩
          dsimp only at hx
          subst hx
          cases b <;> assumption
        · simp only [hx, ↓reduceDIte]
          exact Finset.mem_of_mem_erase (hc'_mem (⟨x.1, hx⟩, x.2))
      · by_cases hx : x.1 = i <;> by_cases hy : y.1 = i
        · exact (hxy (hx.trans hy.symm)).elim
        · simp only [hx, hy, ↓reduceDIte]
          exact (Finset.ne_of_mem_erase (hc'_mem (⟨y.1, hy⟩, y.2))).symm
        · simp only [hx, hy, ↓reduceDIte]
          exact Finset.ne_of_mem_erase (hc'_mem (⟨x.1, hx⟩, x.2))
        · simp only [hx, hy, ↓reduceDIte]
          exact hc'_ne (⟨x.1, hx⟩, x.2) (⟨y.1, hy⟩, y.2) (fun h ↦ hxy (congrArg Subtype.val h))
    · push Not at hshared
      have hhall : ∀ s : Finset (ι × Bool), s.card ≤ (s.biUnion L).card := fun s ↦ by
        by_cases hle : s.card ≤ n + 1
        · rcases Nat.eq_zero_or_pos s.card with hs0 | hs_pos
          · rw [hs0]; exact Nat.zero_le _
          · obtain ⟨x, hx⟩ := Finset.card_pos.mp hs_pos
            exact hle.trans ((hL x).trans (Finset.card_le_card (Finset.subset_biUnion_of_mem L hx)))
        · have hnotinj : ¬ Set.InjOn Prod.fst (s : Set (ι × Bool)) := fun hinj ↦ by
            have hle_card : s.card ≤ Fintype.card ι := by
              rw [← Finset.card_image_of_injOn hinj]
              exact Finset.card_le_univ _
            omega
          simp only [Set.InjOn, Finset.mem_coe, not_forall] at hnotinj
          obtain ⟨x, hx, y, hy, hfst, hne⟩ := hnotinj
          have hdisj : Disjoint (L x) (L y) := Finset.disjoint_left.mpr fun col hcx hcy ↦ by
            rcases x with ⟨ix, bx⟩
            rcases y with ⟨iy, by_⟩
            dsimp only at hfst
            subst hfst
            have hbne : bx ≠ by_ := fun h ↦ hne (by rw [h])
            cases bx <;> cases by_
            · exact (hbne rfl).elim
            · exact hshared ix col hcx hcy
            · exact hshared ix col hcy hcx
            · exact (hbne rfl).elim
          have hunion : L x ∪ L y ⊆ s.biUnion L :=
            Finset.union_subset (Finset.subset_biUnion_of_mem L hx)
              (Finset.subset_biUnion_of_mem L hy)
          have h2n : 2 * (n + 1) ≤ (s.biUnion L).card := by
            calc 2 * (n + 1) = (n + 1) + (n + 1) := by omega
              _ ≤ (L x).card + (L y).card := Nat.add_le_add (hL x) (hL y)
              _ = (L x ∪ L y).card := (Finset.card_union_of_disjoint hdisj).symm
              _ ≤ (s.biUnion L).card := Finset.card_le_card hunion
          have hs_le : s.card ≤ 2 * (n + 1) := by
            calc s.card ≤ Fintype.card (ι × Bool) := Finset.card_le_univ s
              _ = Fintype.card ι * 2 := by rw [Fintype.card_prod, Fintype.card_bool]
              _ = 2 * (n + 1) := by omega
          exact hs_le.trans h2n
      obtain ⟨f, hfinj, hfmem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp hhall
      exact ⟨f, hfmem, fun x y hxy ↦ hfinj.ne (fun h ↦ hxy (congrArg Prod.fst h))⟩

/-- `planarTetrahedron` is coupled `4`-choosable (since its coupled graph is `K_{2,2,2,2}`, the
complete `4`-partite graph with parts of size `2`). -/
theorem isCoupledChoosable_planarTetrahedron_four : planarTetrahedron.IsCoupledChoosable 4 := by
  intro L hL
  let s : Fin 4 × Bool ≃ Fin 4 ⊕ Fin 4 :=
    { toFun := fun x ↦ if x.2 then .inr x.1 else .inl x.1
      invFun := fun y ↦ match y with | .inl i => (i, false) | .inr i => (i, true)
      left_inv := by rintro ⟨i, b⟩; cases b <;> rfl
      right_inv := by rintro (i | i) <;> rfl }
  let e : Fin 4 × Bool ≃ planarTetrahedron.Vertex ⊕ planarTetrahedron.Face :=
    s.trans (Equiv.sumCongr tetraVertexEquiv.symm tetraFaceEquiv.symm)
  have hdisj_fin : ∀ d : Fin 12,
      (⟨d.val / 3, by omega⟩ : Fin 4) ≠ tetraFaceFun d := by decide
  have hdisj_idx : ∀ d : planarTetrahedron.D,
      tetraVertexToFin (planarTetrahedron.vertexOf d) ≠
        tetraFaceToFin (planarTetrahedron.faceOf d) := fun d ↦ by
    rw [tetraVertexToFin_vertexOf, tetraFaceToFin_faceOf]
    exact hdisj_fin d
  obtain ⟨c', hc'_mem, hc'_ne⟩ :=
    exists_listColoring_matching 4 (fun x ↦ L (e x)) (Fintype.card_fin 4) (fun x ↦ hL (e x))
  refine (planarTetrahedron.hasCoupledListColoring_iff).mpr
    ⟨SimpleGraph.Coloring.mk (fun z ↦ c' (e.symm z)) fun {x y} hadj ↦ ?_, fun z ↦ by
      have hmem := hc'_mem (e.symm z)
      rwa [e.apply_symm_apply z] at hmem⟩
  apply hc'_ne
  intro hfst
  rcases x with u | f <;> rcases y with w | g
  · have hne : u ≠ w := fun h ↦ hadj.ne (congrArg Sum.inl h)
    have h3 : tetraVertexEquiv u = tetraVertexEquiv w := hfst
    exact hne (tetraVertexEquiv.injective h3)
  · rw [coupledGraph_adj_inl_inr, incidentVertexFace_iff] at hadj
    obtain ⟨d, rfl, rfl⟩ := hadj
    exact hdisj_idx d hfst
  · rw [coupledGraph_adj_inr_inl, incidentVertexFace_iff] at hadj
    obtain ⟨d, rfl, rfl⟩ := hadj
    exact (hdisj_idx d).symm hfst
  · have hne : f ≠ g := fun h ↦ hadj.ne (congrArg Sum.inr h)
    have h3 : tetraFaceEquiv f = tetraFaceEquiv g := hfst
    exact hne (tetraFaceEquiv.injective h3)

/-- Sharpness witness: `planarTetrahedron` is not coupled `3`-choosable, since its four vertices
form a `4`-clique in `planarTetrahedron.coupledGraph`. -/
theorem not_isCoupledChoosable_planarTetrahedron_three :
    ¬ planarTetrahedron.IsCoupledChoosable 3 := by
  intro h
  obtain ⟨c, hc⟩ := (planarTetrahedron.hasCoupledListColoring_iff).mp
    (h (fun _ ↦ ({0, 1, 2} : Finset ℕ)) fun _ ↦ by decide)
  have hv : ∀ a b : Fin 12, a.val / 3 = b.val / 3 →
      planarTetrahedron.vertexOf (td a) = planarTetrahedron.vertexOf (td b) := fun a b hab ↦
    tetraVertexEquiv.injective (Fin.ext (by
      change (tetraVertexToFin (planarTetrahedron.vertexOf (td a))).val =
        (tetraVertexToFin (planarTetrahedron.vertexOf (td b))).val
      rw [tetraVertexToFin_vertexOf, tetraVertexToFin_vertexOf]
      exact hab))
  have hadj : ∀ i j : Fin 4, i ≠ j →
      planarTetrahedron.coupledGraph.Adj
        (.inl (tetraFinToVertex i)) (.inl (tetraFinToVertex j)) := by
    intro i j hij
    rw [coupledGraph_adj_inl_inl, toSimpleGraph_adj]
    refine ⟨fun heq ↦ hij (tetraVertexEquiv.symm.injective heq), ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
    · exact ⟨td 0, rfl, hv 5 3 rfl⟩
    · exact ⟨td 2, hv 2 0 rfl, rfl⟩
    · exact ⟨td 1, hv 1 0 rfl, rfl⟩
    · exact ⟨td 5, hv 5 3 rfl, rfl⟩
    · exact ⟨td 3, rfl, hv 8 6 rfl⟩
    · exact ⟨td 4, hv 4 3 rfl, hv 10 9 rfl⟩
    · exact ⟨td 6, rfl, hv 2 0 rfl⟩
    · exact ⟨td 8, hv 8 6 rfl, rfl⟩
    · exact ⟨td 7, hv 7 6 rfl, hv 11 9 rfl⟩
    · exact ⟨td 9, rfl, hv 1 0 rfl⟩
    · exact ⟨td 10, hv 10 9 rfl, hv 4 3 rfl⟩
    · exact ⟨td 11, hv 11 9 rfl, hv 7 6 rfl⟩
  have hsub : (Finset.univ.image fun i : Fin 4 ↦ c (.inl (tetraFinToVertex i))) ⊆ {0, 1, 2} := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hc _
  have hinj : Function.Injective (fun i : Fin 4 ↦ c (.inl (tetraFinToVertex i))) :=
    fun i j heq ↦ by_contra fun hij ↦ c.valid (hadj i j hij) heq
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle
  have hcard3 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
  omega

/-- The list coupled chromatic number of `planarTetrahedron` equals `4`. -/
theorem coupledChromaticNumber_planarTetrahedron :
    planarTetrahedron.coupledChromaticNumber = 4 := by
  refine planarTetrahedron.coupledChromaticNumber_eq_iff.mpr
    ⟨isCoupledChoosable_planarTetrahedron_four, fun m hm hM ↦ ?_⟩
  exact not_isCoupledChoosable_planarTetrahedron_three (hM.mono (by omega))

/-- `planarTetrahedron` also satisfies treewidth at most `3` and coupled `6`-choosability (as well
as coupled `5`-choosability), witnessing the non-vacuity of the hypotheses of both open
conjectures. -/
theorem planarTetrahedron_treewidth_and_choosable_witness :
    planarTetrahedron.toSimpleGraph.HasTreewidthLe 3 ∧
      planarTetrahedron.IsCoupledChoosable 5 ∧ planarTetrahedron.IsCoupledChoosable 6 := by
  have htw : planarTetrahedron.toSimpleGraph.HasTreewidthLe 3 := by
    have h := planarTetrahedron.toSimpleGraph.hasTreewidthLe_natCard_sub_one
    rwa [Nat.card_eq_fintype_card, ← planarTetrahedron.vertexCount_def,
      vertexCount_planarTetrahedron] at h
  exact ⟨htw, isCoupledChoosable_planarTetrahedron_four.mono (by decide),
    isCoupledChoosable_planarTetrahedron_four.mono (by decide)⟩

end Witnesses

end PaperLib.RibbonGraph

/-! ### Part 7: Open Conjectures -/

namespace CoupledColoring

open TauCeti

universe u

/-- **Open Conjecture (Coupled List Coloring of Planar Partial $3$-Trees)**: every simple planar
ribbon graph `M` whose `1`-skeleton has treewidth at most `3` is coupled `6`-choosable. -/
def PlanarPartialThreeTreeSixCoupledChoosableConjecture : Prop :=
  ∀ M : RibbonGraph.{u}, M.IsPlanar → M.IsSimple → M.toSimpleGraph.HasTreewidthLe 3 →
    M.IsCoupledChoosable 6

/-- Definitional expansion of
`CoupledColoring.PlanarPartialThreeTreeSixCoupledChoosableConjecture`. -/
theorem planarPartialThreeTreeSixCoupledChoosableConjecture_def :
    PlanarPartialThreeTreeSixCoupledChoosableConjecture.{u} =
      ∀ M : RibbonGraph.{u}, M.IsPlanar → M.IsSimple → M.toSimpleGraph.HasTreewidthLe 3 →
        M.IsCoupledChoosable 6 := (rfl)

/-- Logical characterization of
`CoupledColoring.PlanarPartialThreeTreeSixCoupledChoosableConjecture`. -/
@[simp, grind =]
theorem planarPartialThreeTreeSixCoupledChoosableConjecture_iff :
    PlanarPartialThreeTreeSixCoupledChoosableConjecture.{u} ↔
      ∀ M : RibbonGraph.{u}, M.IsPlanar → M.IsSimple → M.toSimpleGraph.HasTreewidthLe 3 →
        M.IsCoupledChoosable 6 := Iff.rfl

/-- **Open Conjecture (Coupled List Coloring of IO-Graphs)**: every IO-graph `M` is coupled
`5`-choosable. -/
def IOGraphFiveCoupledChoosableConjecture : Prop :=
  ∀ M : RibbonGraph.{u}, M.IsIOGraph → M.IsCoupledChoosable 5

/-- Definitional expansion of `CoupledColoring.IOGraphFiveCoupledChoosableConjecture`. -/
theorem ioGraphFiveCoupledChoosableConjecture_def :
    IOGraphFiveCoupledChoosableConjecture.{u} =
      ∀ M : RibbonGraph.{u}, M.IsIOGraph → M.IsCoupledChoosable 5 := (rfl)

/-- Logical characterization of `CoupledColoring.IOGraphFiveCoupledChoosableConjecture`. -/
@[simp, grind =]
theorem ioGraphFiveCoupledChoosableConjecture_iff :
    IOGraphFiveCoupledChoosableConjecture.{u} ↔
      ∀ M : RibbonGraph.{u}, M.IsIOGraph → M.IsCoupledChoosable 5 := Iff.rfl

end CoupledColoring
