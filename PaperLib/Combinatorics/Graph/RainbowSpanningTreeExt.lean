/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Tree
public import PaperLib.Combinatorics.Matroid.BasisExchange

import PaperLib.Combinatorics.Graph.TreePacking
import PaperLib.Combinatorics.Matroid.Intersection
import Mathlib.Tactic.FinCases

/-!
# Rainbow Edge Sets and Rainbow Spanning Trees on Multigraphs

This module develops rainbow edge sets (`Graph.IsRainbowEdgeSet`), colour-restricted edge subsets
(`Graph.colorEdges`), colour-partition matroids (`Graph.colorPartitionMatroid`), and rainbow
spanning trees (`Graph.HasRainbowSpanningTree`, `Graph.HasRainbowSpanningTreeIn`) on arbitrary
multigraphs `G : Graph α β`, and proves the Fenner–Frieze–McKay–Suzuki characterization via
Edmonds' matroid intersection theorem (`Matroid.exists_common_indep_ncard_eq_iff`) and the graphic
cycle matroid (`Graph.cycleMatroid`):

For any finite nonempty multigraph `G` whose edges are coloured from a finite palette `Q`, `G`
contains a rainbow spanning tree if and only if for every subset `I ⊆ Q`, the subgraph induced by
the edges coloured in `I` has at most `|Q| + 1 - |I|` connected components.

## Main declarations

- `Graph.IsRainbowEdgeSet`: edge subset `S ⊆ E(G)` on which `c` is injective.
- `Graph.colorEdges`: edges of `G` whose colour lies in `K : Set κ`.
- `Graph.HasRainbowSpanningTree`, `Graph.HasRainbowSpanningTreeIn`: existence of a rainbow
  spanning tree of `G` (respectively, using colours in `Q`).
- `Graph.colorPartitionMatroid`: unit-capacity partition matroid on `E(G)` over colour fibres.
- `Graph.hasRainbowSpanningTree_iff`, `Graph.hasRainbowSpanningTree_iff_fintype`,
  `Graph.hasRainbowSpanningTreeIn_iff`: the Fenner–Frieze–McKay–Suzuki necessary and sufficient
  condition for a rainbow spanning tree.
- `Graph.exists_hasRainbowSpanningTree_banana_two`,
  `Graph.not_hasRainbowSpanningTree_path_three`: nontrivial non-vacuity and sharpness
  witnesses.
-/

@[expose] public section

open Set Function Matroid
open scoped Graph Matroid

universe u v u' v' w

namespace Graph

/-! ### Rainbow Edge Sets, Colour Fibres, and Rainbow Spanning Trees -/

section Definitions

variable {α : Type u} {β : Type v} {κ : Type w} {G H : Graph α β} {c : β → κ}

/-- An edge subset `S : Set β` is *rainbow* in `G` under a colouring `c : β → κ` if `S ⊆ E(G)`
and distinct edges in `S` receive distinct colours. -/
def IsRainbowEdgeSet (G : Graph α β) (c : β → κ) (S : Set β) : Prop :=
  S ⊆ E(G) ∧ S.InjOn c

/-- Unfolding characterization of `Graph.IsRainbowEdgeSet`. -/
theorem isRainbowEdgeSet_def (G : Graph α β) (c : β → κ) (S : Set β) :
    G.IsRainbowEdgeSet c S ↔ S ⊆ E(G) ∧ S.InjOn c := Iff.rfl

/-- Membership characterization of `Graph.IsRainbowEdgeSet`. -/
@[grind =]
theorem isRainbowEdgeSet_iff {S : Set β} :
    G.IsRainbowEdgeSet c S ↔ S ⊆ E(G) ∧ S.InjOn c := Iff.rfl

/-- Every empty edge set is rainbow. -/
@[simp]
theorem isRainbowEdgeSet_empty (G : Graph α β) (c : β → κ) : G.IsRainbowEdgeSet c ∅ :=
  ⟨empty_subset _, injOn_empty c⟩

/-- Every singleton edge `{e}` with `e ∈ E(G)` is rainbow. -/
@[simp]
theorem isRainbowEdgeSet_singleton {e : β} :
    G.IsRainbowEdgeSet c {e} ↔ e ∈ E(G) := by
  simp [isRainbowEdgeSet_iff]

/-- Every subset of a rainbow edge set is rainbow. -/
theorem IsRainbowEdgeSet.mono {S₁ S₂ : Set β} (h : G.IsRainbowEdgeSet c S₂) (hsub : S₁ ⊆ S₂) :
    G.IsRainbowEdgeSet c S₁ :=
  ⟨hsub.trans h.1, h.2.mono hsub⟩

/-- A rainbow edge set under an injective colour map has the same form after post-composition. -/
@[simp]
theorem isRainbowEdgeSet_comp_iff {κ' : Type*} {f : κ → κ'} (hf : Injective f) {S : Set β} :
    G.IsRainbowEdgeSet (f ∘ c) S ↔ G.IsRainbowEdgeSet c S := by
  refine and_congr Iff.rfl ⟨fun h x hx y hy hxy ↦ h hx hy (congrArg f hxy),
    fun h x hx y hy hxy ↦ h hx hy (hf hxy)⟩

/-- Any rainbow subset of `E(G)` contained in `c ⁻¹' Q` has `ncard` bounded by `Q.ncard`. -/
theorem IsRainbowEdgeSet.ncard_le_ncard_of_image_subset {S : Set β} {Q : Set κ}
    (hS : G.IsRainbowEdgeSet c S) (hQfin : Q.Finite) (himg : c '' S ⊆ Q) :
    S.ncard ≤ Q.ncard := by
  rw [← hS.2.ncard_image]
  exact ncard_le_ncard himg hQfin

/-- The set of actual edges of `G` whose colour lies in `K : Set κ`. -/
def colorEdges (G : Graph α β) (c : β → κ) (K : Set κ) : Set β :=
  {e ∈ E(G) | c e ∈ K}

/-- Unfolding characterization of `Graph.colorEdges`. -/
theorem colorEdges_def (G : Graph α β) (c : β → κ) (K : Set κ) :
    G.colorEdges c K = {e ∈ E(G) | c e ∈ K} := rfl

/-- Membership characterization of `Graph.colorEdges`. -/
@[simp, grind =]
theorem mem_colorEdges_iff {K : Set κ} {e : β} :
    e ∈ G.colorEdges c K ↔ e ∈ E(G) ∧ c e ∈ K := Iff.rfl

/-- `G.colorEdges c K` is contained in `E(G)`. -/
theorem colorEdges_subset_edgeSet (G : Graph α β) (c : β → κ) (K : Set κ) :
    G.colorEdges c K ⊆ E(G) := fun _ he ↦ he.1

/-- Monotonicity of `Graph.colorEdges` in the colour set `K`. -/
theorem colorEdges_mono (G : Graph α β) (c : β → κ) {K₁ K₂ : Set κ} (hK : K₁ ⊆ K₂) :
    G.colorEdges c K₁ ⊆ G.colorEdges c K₂ :=
  fun _ ⟨heE, heK⟩ ↦ ⟨heE, hK heK⟩

/-- Empty colour set produces empty edge subset. -/
@[simp]
theorem colorEdges_empty (G : Graph α β) (c : β → κ) : G.colorEdges c ∅ = ∅ := by
  ext e; simp

/-- Complement of `G.colorEdges c K` inside `E(G)` equals `G.colorEdges c Kᶜ`. -/
theorem edgeSet_sdiff_colorEdges (G : Graph α β) (c : β → κ) (K : Set κ) :
    E(G) \ G.colorEdges c K = G.colorEdges c Kᶜ := by
  ext e; simp only [mem_sdiff, mem_colorEdges_iff, mem_compl_iff]; tauto

/-- A multigraph `G` admits a *rainbow spanning tree* under edge colouring `c : β → κ` if there
exists a subset `T ⊆ E(G)` such that `G.restrict T` is a spanning tree of `G` and `c` is
injective on `T`. -/
def HasRainbowSpanningTree (G : Graph α β) (c : β → κ) : Prop :=
  ∃ T : Set β, G.IsRainbowEdgeSet c T ∧ (G.restrict T).IsSpanningTree G

/-- Unfolding characterization of `Graph.HasRainbowSpanningTree`. -/
theorem hasRainbowSpanningTree_def (G : Graph α β) (c : β → κ) :
    G.HasRainbowSpanningTree c ↔
      ∃ T : Set β, G.IsRainbowEdgeSet c T ∧ (G.restrict T).IsSpanningTree G := Iff.rfl

/-- A multigraph `G` admits a rainbow spanning tree using colours from `Q : Set κ` if there
exists `T ⊆ E(G)` with `c '' T ⊆ Q`, `T.InjOn c`, and `(G.restrict T).IsSpanningTree G`. -/
def HasRainbowSpanningTreeIn (G : Graph α β) (c : β → κ) (Q : Set κ) : Prop :=
  ∃ T : Set β, G.IsRainbowEdgeSet c T ∧ c '' T ⊆ Q ∧ (G.restrict T).IsSpanningTree G

/-- Unfolding characterization of `Graph.HasRainbowSpanningTreeIn`. -/
theorem hasRainbowSpanningTreeIn_def (G : Graph α β) (c : β → κ) (Q : Set κ) :
    G.HasRainbowSpanningTreeIn c Q ↔
      ∃ T : Set β, G.IsRainbowEdgeSet c T ∧ c '' T ⊆ Q ∧ (G.restrict T).IsSpanningTree G := Iff.rfl

/-- `G.HasRainbowSpanningTreeIn c Q` holds if and only if there is a spanning tree `T ⊆
G.colorEdges c Q` on which `c` is injective. -/
theorem hasRainbowSpanningTreeIn_iff_restrict (G : Graph α β) (c : β → κ) (Q : Set κ) :
    G.HasRainbowSpanningTreeIn c Q ↔
      ∃ T : Set β, T ⊆ G.colorEdges c Q ∧ T.InjOn c ∧ (G.restrict T).IsSpanningTree G := by
  refine ⟨fun ⟨T, hTrb, himg, hST⟩ ↦ ⟨T, fun e he ↦ ⟨hTrb.1 he, himg ⟨e, he, rfl⟩⟩,
      hTrb.2, hST⟩,
    fun ⟨T, hTQ, hinj, hST⟩ ↦ ⟨T, ⟨hTQ.trans (G.colorEdges_subset_edgeSet c Q), hinj⟩, ?_, hST⟩⟩
  rintro _ ⟨e, heT, rfl⟩
  exact (hTQ heT).2

/-- On a multigraph whose edges all have colours in `Q`, `HasRainbowSpanningTreeIn` agrees
with `HasRainbowSpanningTree`. -/
theorem hasRainbowSpanningTreeIn_iff_of_subset (G : Graph α β) (c : β → κ) {Q : Set κ}
    (hc : ∀ e ∈ E(G), c e ∈ Q) :
    G.HasRainbowSpanningTreeIn c Q ↔ G.HasRainbowSpanningTree c := by
  refine ⟨fun ⟨T, hTrb, _, hST⟩ ↦ ⟨T, hTrb, hST⟩, fun ⟨T, hTrb, hST⟩ ↦ ⟨T, hTrb, ?_, hST⟩⟩
  rintro _ ⟨e, heT, rfl⟩
  exact hc e (hTrb.1 heT)

/-- Post-composing a colouring with an injective map preserves `HasRainbowSpanningTree`. -/
@[simp]
theorem hasRainbowSpanningTree_comp_iff {κ' : Type*} {f : κ → κ'} (hf : Injective f) :
    G.HasRainbowSpanningTree (f ∘ c) ↔ G.HasRainbowSpanningTree c := by
  simp only [hasRainbowSpanningTree_def, isRainbowEdgeSet_comp_iff hf]

/-- On a singleton-vertex multigraph, `T = ∅` is always a rainbow spanning tree. -/
theorem hasRainbowSpanningTree_of_subsingleton (hV : V(G).Nonempty) (hsub : V(G).Subsingleton)
    (c : β → κ) : G.HasRainbowSpanningTree c := by
  obtain ⟨v, hv⟩ := hV
  have hVeq : V(G) = {v} := Set.eq_singleton_iff_unique_mem.mpr ⟨hv, fun w hw ↦ hsub hw hv⟩
  refine ⟨∅, G.isRainbowEdgeSet_empty c, (isSpanningTree_def _ _).mpr
    ⟨G.restrict_isSpanningSubgraph ∅, ?_⟩⟩
  have hres : G.restrict (∅ : Set β) = Graph.noEdge {v} β := by
    refine Graph.ext (by simp [hVeq]) fun e x y ↦ by simp
  rw [hres]
  exact isTree_noEdge_singleton v

end Definitions

/-! ### Isomorphism Invariance -/

section Isomorphism

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'} {κ : Type w}
variable {G : Graph α β} {H : Graph α' β'}

/-- Multigraph isomorphisms preserve and reflect rainbow edge sets when edge colours match across
`f.edgeEquiv`. -/
theorem Iso.isRainbowEdgeSet_iff (f : Iso G H) {cG : β → κ} {cH : β' → κ}
    (hc : ∀ e : E(G), cH (f.edgeEquiv e).1 = cG e.1) {S : Set β} (hSE : S ⊆ E(G)) :
    G.IsRainbowEdgeSet cG S ↔ H.IsRainbowEdgeSet cH (f.mapEdgeSet S) := by
  refine ⟨fun ⟨_, hinj⟩ ↦ ⟨f.mapEdgeSet_subset_edgeSet S, ?_⟩, fun ⟨_, hinj⟩ ↦ ⟨hSE, ?_⟩⟩
  · intro x₁ hx₁ x₂ hx₂ hceq
    have he₁ : x₁ ∈ E(H) := f.mapEdgeSet_subset_edgeSet S hx₁
    have he₂ : x₂ ∈ E(H) := f.mapEdgeSet_subset_edgeSet S hx₂
    have h₁ : (f.edgeEquiv.symm ⟨x₁, he₁⟩ : β) ∈ S := (f.mem_mapEdgeSet_iff S ⟨x₁, he₁⟩).mp hx₁
    have h₂ : (f.edgeEquiv.symm ⟨x₂, he₂⟩ : β) ∈ S := (f.mem_mapEdgeSet_iff S ⟨x₂, he₂⟩).mp hx₂
    have hc₁ : cH x₁ = cG (f.edgeEquiv.symm ⟨x₁, he₁⟩).1 := by
      simpa using hc (f.edgeEquiv.symm ⟨x₁, he₁⟩)
    have hc₂ : cH x₂ = cG (f.edgeEquiv.symm ⟨x₂, he₂⟩).1 := by
      simpa using hc (f.edgeEquiv.symm ⟨x₂, he₂⟩)
    have heq' : (f.edgeEquiv.symm ⟨x₁, he₁⟩ : β) = (f.edgeEquiv.symm ⟨x₂, he₂⟩ : β) :=
      hinj h₁ h₂ (hc₁.symm.trans (hceq.trans hc₂))
    have hsub : f.edgeEquiv.symm ⟨x₁, he₁⟩ = f.edgeEquiv.symm ⟨x₂, he₂⟩ := Subtype.ext heq'
    exact congrArg Subtype.val (f.edgeEquiv.symm.injective hsub)
  · intro e₁ he₁ e₂ he₂ hceq
    let e₁' : E(H) := f.edgeEquiv ⟨e₁, hSE he₁⟩
    let e₂' : E(H) := f.edgeEquiv ⟨e₂, hSE he₂⟩
    have hm₁ : e₁'.1 ∈ f.mapEdgeSet S :=
      (f.mem_mapEdgeSet_iff S e₁').mpr (by simpa [e₁'] using he₁)
    have hm₂ : e₂'.1 ∈ f.mapEdgeSet S :=
      (f.mem_mapEdgeSet_iff S e₂').mpr (by simpa [e₂'] using he₂)
    have hc₁ : cH e₁'.1 = cG e₁ := hc ⟨e₁, hSE he₁⟩
    have hc₂ : cH e₂'.1 = cG e₂ := hc ⟨e₂, hSE he₂⟩
    have heq' : e₁'.1 = e₂'.1 := hinj hm₁ hm₂ (hc₁.trans (hceq.trans hc₂.symm))
    exact congrArg Subtype.val (f.edgeEquiv.injective (Subtype.ext heq'))

private theorem Iso.isSpanningTree_restrict_iff (f : Iso G H) {T : Set β} (hTE : T ⊆ E(G)) :
    (G.restrict T).IsSpanningTree G ↔ (H.restrict (f.mapEdgeSet T)).IsSpanningTree H := by
  have hle_G : G.restrict T ≤s G := G.restrict_isSpanningSubgraph T
  have hle_H : H.restrict (f.mapEdgeSet T) ≤s H := H.restrict_isSpanningSubgraph (f.mapEdgeSet T)
  have hVG : V(G.restrict T) = V(G) := hle_G.vertexSet_eq
  have hVH : V(H.restrict (f.mapEdgeSet T)) = V(H) := hle_H.vertexSet_eq
  have hET : E(G.restrict T) = T := by rw [edgeSet_restrict, inter_eq_right.mpr hTE]
  have hEmap : E(H.restrict (f.mapEdgeSet T)) = f.mapEdgeSet T := by
    rw [edgeSet_restrict, inter_eq_right.mpr (f.mapEdgeSet_subset_edgeSet T)]
  let vEquiv : V(G.restrict T) ≃ V(H.restrict (f.mapEdgeSet T)) :=
    { toFun := fun v ↦
        let vG : V(G) := ⟨v.1, by rw [← hVG]; exact v.2⟩
        ⟨(f.vertexEquiv vG).1, by rw [hVH]; exact (f.vertexEquiv vG).2⟩
      invFun := fun v ↦
        let vH : V(H) := ⟨v.1, by rw [← hVH]; exact v.2⟩
        ⟨(f.vertexEquiv.symm vH).1, by rw [hVG]; exact (f.vertexEquiv.symm vH).2⟩
      left_inv := fun v ↦ Subtype.ext (by simp)
      right_inv := fun v ↦ Subtype.ext (by simp) }
  let eEquiv : E(G.restrict T) ≃ E(H.restrict (f.mapEdgeSet T)) :=
    { toFun := fun e ↦
        have heT : e.1 ∈ T := (Set.ext_iff.mp hET e.1).mp e.2
        let eH : E(H) := f.edgeEquiv ⟨e.1, hTE heT⟩
        ⟨eH.1, (Set.ext_iff.mp hEmap eH.1).mpr
          ((f.mem_mapEdgeSet_iff T eH).mpr (by simp [eH, heT]))⟩
      invFun := fun e ↦
        have heMap : e.1 ∈ f.mapEdgeSet T := (Set.ext_iff.mp hEmap e.1).mp e.2
        have heH : e.1 ∈ E(H) := f.mapEdgeSet_subset_edgeSet T heMap
        let eG : E(G) := f.edgeEquiv.symm ⟨e.1, heH⟩
        ⟨eG.1, (Set.ext_iff.mp hET eG.1).mpr ((f.mem_mapEdgeSet_iff T ⟨e.1, heH⟩).mp heMap)⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  let f_res : Iso (G.restrict T) (H.restrict (f.mapEdgeSet T)) :=
    { vertexEquiv := vEquiv
      edgeEquiv := eEquiv
      map_isLink_iff := fun e u v ↦ by
        have heT : e.1 ∈ T := (Set.ext_iff.mp hET e.1).mp e.2
        let eG : E(G) := ⟨e.1, hTE heT⟩
        let uG : V(G) := ⟨u.1, by rw [← hVG]; exact u.2⟩
        let vG : V(G) := ⟨v.1, by rw [← hVG]; exact v.2⟩
        have hm := f.map_isLink_iff eG uG vG
        simp only [restrict_isLink]
        constructor
        · rintro ⟨_, hlinkH⟩
          exact ⟨heT, hm.mp hlinkH⟩
        · rintro ⟨_, hlinkG⟩
          refine ⟨?_, hm.mpr hlinkG⟩
          exact (f.mem_mapEdgeSet_iff T (f.edgeEquiv eG)).mpr (by simp [eG, heT]) }
  rw [isSpanningTree_def, isSpanningTree_def, and_iff_right hle_G, and_iff_right hle_H]
  exact f_res.isTree_iff

/-- Multigraph isomorphisms preserve and reflect rainbow spanning tree existence when edge colours
match across `f.edgeEquiv`. -/
theorem Iso.hasRainbowSpanningTree_iff (f : Iso G H) {cG : β → κ} {cH : β' → κ}
    (hc : ∀ e : E(G), cH (f.edgeEquiv e).1 = cG e.1) :
    G.HasRainbowSpanningTree cG ↔ H.HasRainbowSpanningTree cH := by
  constructor
  · rintro ⟨T, hTrb, hST⟩
    exact ⟨f.mapEdgeSet T, (f.isRainbowEdgeSet_iff hc hTrb.1).mp hTrb,
      (f.isSpanningTree_restrict_iff hTrb.1).mp hST⟩
  · rintro ⟨T', hTrb', hST'⟩
    let T : Set β := f.symm.mapEdgeSet T'
    have hTE : T ⊆ E(G) := f.symm.mapEdgeSet_subset_edgeSet T'
    have hmapT : f.mapEdgeSet T = T' := by
      simpa [T] using f.symm.symm_mapEdgeSet_mapEdgeSet hTrb'.1
    have hTrb : G.IsRainbowEdgeSet cG T :=
      (f.isRainbowEdgeSet_iff hc hTE).mpr (by rw [hmapT]; exact hTrb')
    exact ⟨T, hTrb, (f.isSpanningTree_restrict_iff hTE).mpr (by rw [hmapT]; exact hST')⟩

end Isomorphism

/-! ### Colour Partition Matroid and Fenner–Frieze–McKay–Suzuki Criterion -/

section MatroidCriterion

variable {α : Type u} {β : Type v} {κ : Type w} {G : Graph α β}

/-- Pairwise disjointness of colour fibres `{e ∈ E(G) | c e = k}` indexed by `k : κ`. -/
theorem pairwise_disjoint_colorFibers (G : Graph α β) (c : β → κ) :
    Pairwise (Disjoint on fun k : κ ↦ {e ∈ E(G) | c e = k}) := by
  intro k₁ k₂ hne
  refine disjoint_left.mpr fun e he₁ he₂ ↦ hne ?_
  exact he₁.2.symm.trans he₂.2

/-- The unit-capacity colour partition matroid on `E(G)` associated to an edge colouring
`c : β → κ`, whose independent sets are the rainbow edge subsets `S ⊆ E(G)`. -/
noncomputable def colorPartitionMatroid (G : Graph α β) (c : β → κ) : Matroid β :=
  Matroid.partitionMatroid E(G) (fun k : κ ↦ {e ∈ E(G) | c e = k}) (fun _ ↦ 1)
    (pairwise_disjoint_colorFibers G c)

/-- Ground set of `G.colorPartitionMatroid c` is `E(G)`. -/
@[simp, grind =]
theorem colorPartitionMatroid_ground (G : Graph α β) (c : β → κ) :
    (G.colorPartitionMatroid c).E = E(G) := rfl

/-- Independence in `G.colorPartitionMatroid c` is equivalent to `G.IsRainbowEdgeSet c`. -/
@[simp, grind =]
theorem colorPartitionMatroid_indep_iff {c : β → κ} {S : Set β} :
    (G.colorPartitionMatroid c).Indep S ↔ G.IsRainbowEdgeSet c S := by
  have hcov : E(G) ⊆ ⋃ k : κ, {e ∈ E(G) | c e = k} :=
    fun e he ↦ mem_iUnion.mpr ⟨c e, show e ∈ {e' ∈ E(G) | c e' = c e} from ⟨he, rfl⟩⟩
  rw [colorPartitionMatroid, Matroid.partitionMatroid_indep_iff_of_subset hcov,
    isRainbowEdgeSet_iff]
  refine and_congr_right fun hSE ↦ ⟨fun hcap e₁ he₁ e₂ he₂ hc ↦ ?_, fun hinj k ↦ ?_⟩
  · have hle := hcap (c e₁)
    rw [Nat.cast_one, encard_le_one_iff] at hle
    exact hle e₁ e₂ ⟨he₁, hSE he₁, rfl⟩ ⟨he₂, hSE he₂, hc.symm⟩
  · rw [Nat.cast_one, encard_le_one_iff]
    rintro e₁ e₂ ⟨he₁S, _, hc₁⟩ ⟨he₂S, _, hc₂⟩
    exact hinj he₁S he₂S (hc₁.trans hc₂.symm)

private lemma componentCount_restrict_anti {H : Graph α β} {X Y : Set β} (hXY : X ⊆ Y)
    [Finite V(H)] :
    (H.restrict Y).componentCount ≤ (H.restrict X).componentCount := by
  have hle : H.restrict X ≤ H.restrict Y := H.restrict_mono_right hXY
  have hVX : Finite V(H.restrict X) := by rw [vertexSet_restrict]; infer_instance
  have hVY : Finite V(H.restrict Y) := by rw [vertexSet_restrict]; infer_instance
  have _ : Finite (H.restrict X).toSimpleGraph.ConnectedComponent :=
    Finite.of_equiv _ (H.restrict X).connectedComponentEquiv
  let φ : (H.restrict X).toSimpleGraph.ConnectedComponent →
      (H.restrict Y).toSimpleGraph.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (toSimpleGraphHomOfLE hle)
  have hsurj : Surjective φ := fun C ↦ C.ind fun v ↦
    ⟨(H.restrict X).toSimpleGraph.connectedComponentMk ⟨v.1, by simpa using v.2⟩, by
      dsimp [φ]
      exact congrArg (H.restrict Y).toSimpleGraph.connectedComponentMk
        (Subtype.ext (coe_toSimpleGraphHomOfLE_apply hle _))⟩
  rw [componentCount_eq_natCard_toSimpleGraph, componentCount_eq_natCard_toSimpleGraph]
  exact Nat.card_le_card_of_surjective φ hsurj

private lemma colorPartitionMatroid_rk_colorEdges_le [Finite E(G)]
    (c : β → κ) (J : Finset κ) :
    (G.colorPartitionMatroid c).rk (G.colorEdges c (J : Set κ)) ≤ J.card := by
  classical
  let M₂ := G.colorPartitionMatroid c
  have _ : M₂.Finite := ⟨by simpa [M₂] using Set.toFinite E(G)⟩
  obtain ⟨I, hI⟩ := M₂.exists_isBasis (G.colorEdges c (J : Set κ))
    (by simp [M₂, G.colorEdges_subset_edgeSet])
  have hI_rb : G.IsRainbowEdgeSet c I := colorPartitionMatroid_indep_iff.mp hI.indep
  have himg : c '' I ⊆ (J : Set κ) := by
    rintro _ ⟨e, heI, rfl⟩
    exact (hI.subset heI).2
  rw [hI.rk_eq_ncard, ← Set.ncard_coe_finset]
  exact hI_rb.ncard_le_ncard_of_image_subset J.finite_toSet himg

private lemma colorPartitionMatroid_rk_sdiff_eq_card_filter [Finite E(G)]
    {Q : Finset κ} {c : β → κ} (hc : ∀ e ∈ E(G), c e ∈ Q) (X : Set β)
    [DecidablePred fun k ↦ ∃ e ∈ E(G) \ X, c e = k] :
    (G.colorPartitionMatroid c).rk (E(G) \ X) =
      (Q.filter fun k ↦ ∃ e ∈ E(G) \ X, c e = k).card := by
  let J : Finset κ := Q.filter fun k ↦ ∃ e ∈ E(G) \ X, c e = k
  classical
  let M₂ := G.colorPartitionMatroid c
  have _ : M₂.Finite := ⟨by simpa [M₂] using Set.toFinite E(G)⟩
  have hle : M₂.rk (E(G) \ X) ≤ J.card := by
    have hsub : E(G) \ X ⊆ G.colorEdges c (J : Set κ) := fun e he ↦ by
      refine ⟨he.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hc e he.1, e, he, rfl⟩)⟩
    exact (M₂.rk_mono hsub).trans (colorPartitionMatroid_rk_colorEdges_le c J)
  have hge : J.card ≤ M₂.rk (E(G) \ X) := by
    have hex : ∀ k : J, ∃ e ∈ E(G) \ X, c e = k.1 :=
      fun k ↦ (Finset.mem_filter.mp k.2).2
    let rep : J → β := fun k ↦ (hex k).choose
    have hrep_mem (k : J) : rep k ∈ E(G) \ X := (hex k).choose_spec.1
    have hrep_col (k : J) : c (rep k) = k.1 := (hex k).choose_spec.2
    have hinj : Injective rep := fun k₁ k₂ heq ↦ Subtype.ext <| by
      rw [← hrep_col k₁, ← hrep_col k₂, heq]
    let S : Set β := range rep
    have hSX : S ⊆ E(G) \ X := by rintro _ ⟨k, rfl⟩; exact hrep_mem k
    have hSrb : G.IsRainbowEdgeSet c S := by
      refine ⟨hSX.trans sdiff_subset, ?_⟩
      rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hceq
      have hk : k₁ = k₂ := Subtype.ext (by rw [← hrep_col k₁, ← hrep_col k₂, hceq])
      rw [hk]
    have hS_ind : M₂.Indep S := colorPartitionMatroid_indep_iff.mpr hSrb
    have hS_card : S.ncard = J.card := by
      rw [ncard_def]
      exact (Nat.card_congr (Equiv.ofInjective rep hinj).symm).trans (by simp)
    rw [← hS_card, ← hS_ind.rk_eq_ncard]
    exact M₂.rk_mono hSX
  exact le_antisymm hle hge

/-- **Fenner–Frieze–McKay–Suzuki Rainbow Spanning Tree Theorem**: for any finite nonempty
multigraph `G` whose edges are coloured from a finite palette `Q`, `G` admits a rainbow spanning
tree if and only if `(G.restrict (G.colorEdges c I)).componentCount ≤ Q.card + 1 - I.card` for
every `I ⊆ Q`. -/
theorem hasRainbowSpanningTree_iff [Finite V(G)] [Finite E(G)]
    (hV : V(G).Nonempty) {Q : Finset κ} {c : β → κ} (hc : ∀ e ∈ E(G), c e ∈ Q) :
    G.HasRainbowSpanningTree c ↔
      ∀ I ⊆ Q,
        (G.restrict (G.colorEdges c (I : Set κ))).componentCount ≤ Q.card + 1 - I.card := by
  classical
  let M₁ := G.cycleMatroid
  let M₂ := G.colorPartitionMatroid c
  have _ : M₁.Finite := ⟨by simpa [M₁] using Set.toFinite E(G)⟩
  have _ : M₂.Finite := ⟨by simpa [M₂] using Set.toFinite E(G)⟩
  have hVpos : 1 ≤ V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr hV
  have htree_iff :
      G.HasRainbowSpanningTree c ↔
        ∃ T : Set β, M₁.Indep T ∧ M₂.Indep T ∧ T.ncard = V(G).ncard - 1 := by
    refine ⟨fun ⟨T, hTrb, hST⟩ ↦ ?_, fun ⟨T, hI₁, hI₂, hcard⟩ ↦ ?_⟩
    · refine ⟨T, ?_, colorPartitionMatroid_indep_iff.mpr hTrb, ?_⟩
      · exact G.cycleMatroid_indep_iff.mpr ⟨hTrb.1, hST.isTree.isForest⟩
      · have hVT : Finite V(G.restrict T) := by rw [vertexSet_restrict]; infer_instance
        have hVeq := hST.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
        rw [vertexSet_restrict, edgeSet_restrict, inter_eq_right.mpr hTrb.1] at hVeq
        omega
    · have hTE : T ⊆ E(G) := (G.cycleMatroid_indep_iff.mp hI₁).1
      have hTF : (G.restrict T).IsForest := (G.cycleMatroid_indep_iff.mp hI₁).2
      have hTrb : G.IsRainbowEdgeSet c T := colorPartitionMatroid_indep_iff.mp hI₂
      refine ⟨T, hTrb, (isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph T, ?_⟩⟩
      have hVT : Finite V(G.restrict T) := by rw [vertexSet_restrict]; infer_instance
      refine (@isTree_iff_isForest_and_ncard_vertexSet_eq _ _ (G.restrict T) hVT).mpr ⟨hTF, ?_⟩
      rw [vertexSet_restrict, edgeSet_restrict, inter_eq_right.mpr hTE]
      omega
  rw [htree_iff, Matroid.exists_common_indep_ncard_eq_iff M₁ M₂ (V(G).ncard - 1)]
  constructor
  · intro hcut I hIQ
    let X : Set β := G.colorEdges c (I : Set κ)
    have hXE : X ⊆ M₁.E := by rw [cycleMatroid_ground]; exact G.colorEdges_subset_edgeSet c _
    have hX := hcut X hXE
    rw [cycleMatroid_ground] at hX
    have hrk₁ : M₁.rk X = V(G).ncard - (G.restrict X).componentCount := G.cycleMatroid_rk_eq X
    have hrk₂ : M₂.rk (E(G) \ X) ≤ (Q \ I).card := by
      have hsdiff : E(G) \ X = G.colorEdges c ((Q \ I : Finset κ) : Set κ) := by
        ext e; simp only [X, mem_sdiff, mem_colorEdges_iff, Finset.mem_coe, Finset.mem_sdiff]
        exact ⟨fun ⟨heE, hnot⟩ ↦ ⟨heE, hc e heE, fun hI ↦ hnot ⟨heE, hI⟩⟩,
          fun ⟨heE, _, hnotI⟩ ↦ ⟨heE, fun h ↦ hnotI h.2⟩⟩
      rw [hsdiff]
      exact colorPartitionMatroid_rk_colorEdges_le c (Q \ I)
    have hcard_sdiff : (Q \ I).card = Q.card - I.card := Finset.card_sdiff_of_subset hIQ
    have hIle : I.card ≤ Q.card := Finset.card_le_card hIQ
    have hcomp_le : (G.restrict X).componentCount ≤ V(G).ncard := by
      have hVX : Finite V(G.restrict X) := by rw [vertexSet_restrict]; infer_instance
      simpa [vertexSet_restrict] using (G.restrict X).componentCount_le_ncard_vertexSet
    rw [hrk₁] at hX
    rw [hcard_sdiff] at hrk₂
    change (G.restrict X).componentCount ≤ Q.card + 1 - I.card
    omega
  · intro hall X hXE
    rw [cycleMatroid_ground] at hXE
    let J : Finset κ := Q.filter fun k ↦ ∃ e ∈ E(G) \ X, c e = k
    let I : Finset κ := Q \ J
    have hJQ : J ⊆ Q := Finset.filter_subset _ Q
    have hIQ : I ⊆ Q := Finset.sdiff_subset
    have hIcard : I.card = Q.card - J.card := Finset.card_sdiff_of_subset hJQ
    have hJle : J.card ≤ Q.card := Finset.card_le_card hJQ
    have hCIX : G.colorEdges c (I : Set κ) ⊆ X := fun e ⟨heE, heI⟩ ↦ by
      by_contra heX
      have heJ : c e ∈ J := Finset.mem_filter.mpr ⟨hc e heE, e, ⟨heE, heX⟩, rfl⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp heI)).2 heJ
    have hcomp_mono :
        (G.restrict X).componentCount ≤ (G.restrict (G.colorEdges c (I : Set κ))).componentCount :=
      componentCount_restrict_anti hCIX
    have hrk₁ : M₁.rk X = V(G).ncard - (G.restrict X).componentCount := G.cycleMatroid_rk_eq X
    have hrk₂ : M₂.rk (E(G) \ X) = J.card :=
      colorPartitionMatroid_rk_sdiff_eq_card_filter hc X
    have hcond := hall I hIQ
    have hcomp_le : (G.restrict X).componentCount ≤ V(G).ncard := by
      have hVX : Finite V(G.restrict X) := by rw [vertexSet_restrict]; infer_instance
      simpa [vertexSet_restrict] using (G.restrict X).componentCount_le_ncard_vertexSet
    rw [cycleMatroid_ground, hrk₁, hrk₂]
    omega

/-- Specialization of `Graph.hasRainbowSpanningTree_iff` when the colour type `κ` itself is finite
and `Q = Finset.univ`. -/
theorem hasRainbowSpanningTree_iff_fintype [Fintype κ] [Finite V(G)] [Finite E(G)]
    (hV : V(G).Nonempty) (c : β → κ) :
    G.HasRainbowSpanningTree c ↔
      ∀ I : Finset κ,
        (G.restrict (G.colorEdges c (I : Set κ))).componentCount ≤
          Fintype.card κ + 1 - I.card := by
  rw [hasRainbowSpanningTree_iff hV (Q := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  simp only [Finset.subset_univ, Finset.card_univ, forall_true_left]

/-- Restricted-palette version of the Fenner–Frieze–McKay–Suzuki theorem: for any finite nonempty
multigraph `G`, colouring `c : β → κ`, and finite colour palette `Q : Finset κ`, `G` has a rainbow
spanning tree using colours in `Q` if and only if every `I ⊆ Q` has
`(G.restrict (G.colorEdges c I)).componentCount ≤ Q.card + 1 - I.card`. -/
theorem hasRainbowSpanningTreeIn_iff [Finite V(G)] [Finite E(G)]
    (hV : V(G).Nonempty) (Q : Finset κ) (c : β → κ) :
    G.HasRainbowSpanningTreeIn c (Q : Set κ) ↔
      ∀ I ⊆ Q, (G.restrict (G.colorEdges c (I : Set κ))).componentCount ≤ Q.card + 1 - I.card := by
  classical
  let G_Q : Graph α β := G.restrict (G.colorEdges c (Q : Set κ))
  have hVQ : Finite V(G_Q) := by rw [vertexSet_restrict]; infer_instance
  have hEQ : Finite E(G_Q) :=
    Set.Finite.to_subtype ((Set.toFinite E(G)).subset (G.restrict_le.edgeSet_mono))
  have hcQ : ∀ e ∈ E(G_Q), c e ∈ Q := fun e he ↦ by
    rw [edgeSet_restrict] at he
    exact Finset.mem_coe.mp he.2.2
  have hiff_res : G.HasRainbowSpanningTreeIn c (Q : Set κ) ↔ G_Q.HasRainbowSpanningTree c := by
    constructor
    · rintro ⟨T, hTrb, himg, hST⟩
      have hTQ : T ⊆ G.colorEdges c (Q : Set κ) := fun e he ↦ ⟨hTrb.1 he, himg ⟨e, he, rfl⟩⟩
      have hT_GQ : T ⊆ E(G_Q) := by
        rw [edgeSet_restrict]
        exact subset_inter (hTQ.trans (G.colorEdges_subset_edgeSet c _)) hTQ
      have hres_eq : G_Q.restrict T = G.restrict T := by
        refine Graph.ext (by simp [G_Q]) fun e x y ↦ ?_
        simp only [G_Q, restrict_isLink]
        exact ⟨fun ⟨heT, _, hlink⟩ ↦ ⟨heT, hlink⟩, fun ⟨heT, hlink⟩ ↦ ⟨heT, hTQ heT, hlink⟩⟩
      refine ⟨T, ⟨hT_GQ, hTrb.2⟩, (isSpanningTree_def _ _).mpr
        ⟨G_Q.restrict_isSpanningSubgraph T, ?_⟩⟩
      rw [hres_eq]
      exact hST.isTree
    · rintro ⟨T, hTrb, hST⟩
      have hTE : T ⊆ E(G) := hTrb.1.trans (G.restrict_le.edgeSet_mono)
      have hTQ : T ⊆ G.colorEdges c (Q : Set κ) := fun e he ↦ by
        have hmem : e ∈ E(G_Q) := hTrb.1 he
        rw [edgeSet_restrict] at hmem
        exact hmem.2
      have hres_eq : G.restrict T = G_Q.restrict T := by
        refine Graph.ext (by simp [G_Q]) fun e x y ↦ ?_
        simp only [G_Q, restrict_isLink]
        exact ⟨fun ⟨heT, hlink⟩ ↦ ⟨heT, hTQ heT, hlink⟩, fun ⟨heT, _, hlink⟩ ↦ ⟨heT, hlink⟩⟩
      refine ⟨T, ⟨hTE, hTrb.2⟩, ?_, (isSpanningTree_def _ _).mpr
        ⟨G.restrict_isSpanningSubgraph T, ?_⟩⟩
      · rintro _ ⟨e, heT, rfl⟩; exact (hTQ heT).2
      · rw [hres_eq]; exact hST.isTree
  rw [hiff_res, hasRainbowSpanningTree_iff (by simpa [G_Q] using hV) hcQ]
  refine forall₂_congr fun I hIQ ↦ ?_
  have hcol_eq : G_Q.colorEdges c (I : Set κ) = G.colorEdges c (I : Set κ) := by
    ext e
    simp only [G_Q, mem_colorEdges_iff, edgeSet_restrict, mem_inter_iff, Finset.mem_coe]
    exact ⟨fun ⟨⟨heE, _⟩, heI⟩ ↦ ⟨heE, heI⟩,
      fun ⟨heE, heI⟩ ↦ ⟨⟨heE, heE, hIQ heI⟩, heI⟩⟩
  have hres_eq : G_Q.restrict (G_Q.colorEdges c (I : Set κ)) =
      G.restrict (G.colorEdges c (I : Set κ)) := by
    rw [hcol_eq]
    refine Graph.ext (by simp [G_Q]) fun e x y ↦ ?_
    simp only [G_Q, restrict_isLink, mem_colorEdges_iff, Finset.mem_coe]
    exact ⟨fun ⟨⟨heE, heI⟩, _, hlink⟩ ↦ ⟨⟨heE, heI⟩, hlink⟩,
      fun ⟨⟨heE, heI⟩, hlink⟩ ↦ ⟨⟨heE, heI⟩, ⟨heE, hIQ heI⟩, hlink⟩⟩
  rw [hres_eq]

end MatroidCriterion

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

variable {α : Type u} {β : Type v}

/-- Positive witness: on any nontrivial vertex type `α` and edge type `β` with at least two
distinct edges, a two-vertex banana multigraph admits a rainbow spanning tree under a two-colour
injection. -/
theorem exists_hasRainbowSpanningTree_banana_two [Nontrivial α] [Nontrivial β] :
    ∃ (G : Graph α β) (c : β → Bool), V(G).Nontrivial ∧ G.HasRainbowSpanningTree c := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  obtain ⟨e₁, e₂, he₁₂⟩ := exists_pair_ne β
  classical
  let G : Graph α β := Graph.banana u v {e₁, e₂}
  let c : β → Bool := fun e ↦ if e = e₁ then true else false
  refine ⟨G, c, ⟨u, by simp [G], v, by simp [G], huv⟩, {e₁}, ?_,
    (isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph {e₁}, ?_⟩⟩
  · simp [isRainbowEdgeSet_iff, G]
  · have hres : G.restrict ({e₁} : Set β) = Graph.banana u v {e₁} := by
      refine Graph.ext (by simp [G]) fun e x y ↦ ?_
      simp only [restrict_isLink, G, banana_isLink, mem_singleton_iff, mem_insert_iff]
      exact ⟨fun ⟨he, _, hxy⟩ ↦ ⟨he, hxy⟩, fun ⟨he, hxy⟩ ↦ ⟨he, Or.inl he, hxy⟩⟩
    rw [hres]
    exact isTree_banana_singleton huv e₁

/-- Negative witness: a connected three-vertex path on `Fin 3` whose two edges receive the same
colour admits no rainbow spanning tree, showing connectedness alone is insufficient. -/
theorem not_hasRainbowSpanningTree_path_three :
    ∃ (G : Graph (Fin 3) (Fin 2)) (c : Fin 2 → Bool),
      G.Connected ∧ ¬ G.HasRainbowSpanningTree c := by
  let G : Graph (Fin 3) (Fin 2) :=
    { vertexSet := Set.univ
      IsLink := fun e x y ↦
        (e = 0 ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) ∨
        (e = 1 ∧ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)))
      isLink_symm := fun _ _ ↦ ⟨fun x y hxy ↦ by
        rcases hxy with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;> tauto⟩
      eq_or_eq_of_isLink_of_isLink := by
        intro e x y x' y' h1 h2
        rcases h1 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
          rcases h2 with ⟨h', ⟨hxy1, hxy2⟩ | ⟨hxy1, hxy2⟩⟩ | ⟨h', ⟨hxy1, hxy2⟩ | ⟨hxy1, hxy2⟩⟩ <;>
          simp_all
      left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
  let c : Fin 2 → Bool := fun _ ↦ true
  have h01 : G.IsLink 0 0 1 := Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have h12 : G.IsLink 1 1 2 := Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hconn : G.Connected := by
    rw [connected_iff_forall_reachable]
    refine ⟨⟨0, Set.mem_univ _⟩, fun x y _ _ ↦ ?_⟩
    have hx0 : G.Reachable 0 x := by
      fin_cases x
      · exact Reachable.refl (Set.mem_univ _)
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
    have hy0 : G.Reachable 0 y := by
      fin_cases y
      · exact Reachable.refl (Set.mem_univ _)
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
    exact hx0.symm.trans hy0
  refine ⟨G, c, hconn, fun ⟨T, hTrb, hST⟩ ↦ ?_⟩
  have hVeq : V(G.restrict T) = Set.univ := by simp [G]
  have hTcard := hST.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
  rw [hVeq, Set.ncard_univ, Nat.card_fin] at hTcard
  have hTsub : T ⊆ E(G) := hTrb.1
  have himg : c '' T ⊆ ({true} : Set Bool) := by
    rintro _ ⟨e, _, rfl⟩; exact Set.mem_singleton true
  have hTle : E(G.restrict T).ncard ≤ ({true} : Set Bool).ncard := by
    rw [edgeSet_restrict, Set.inter_eq_right.mpr hTsub]
    exact hTrb.ncard_le_ncard_of_image_subset (Set.finite_singleton true) himg
  rw [Set.ncard_singleton] at hTle
  omega

end Witnesses

end Graph
