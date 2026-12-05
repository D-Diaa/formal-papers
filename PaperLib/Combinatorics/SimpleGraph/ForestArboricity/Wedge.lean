module

public import PaperLib.Combinatorics.SimpleGraph.ForestArboricity.Basic
public import PaperLib.Combinatorics.SimpleGraph.Gluing

/-!
# Arboricity of Graph Wedges and Bouquets

This module develops binary pointed wedges (`PaperLib.SimpleGraph.wedge`), arbitrary iterated
wedges (`PaperLib.SimpleGraph.multiWedge`), sequential binary iterated wedges
(`PaperLib.SimpleGraph.seqWedge`), and bouquets of cycles (`PaperLib.SimpleGraph.bouquet`), proving
the wedge and iterated-wedge forest arboricity formulas. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All public declarations live in `namespace PaperLib.SimpleGraph`.

## Main definitions

- **Binary pointed wedge**: `PaperLib.SimpleGraph.wedgePointBotIso`,
  `PaperLib.SimpleGraph.WedgeVertex`, `PaperLib.SimpleGraph.wedgeInl`,
  `PaperLib.SimpleGraph.wedgeInr`, `PaperLib.SimpleGraph.wedgeCenter`,
  `PaperLib.SimpleGraph.wedgeLift`, `PaperLib.SimpleGraph.wedge`,
  `PaperLib.SimpleGraph.wedgePointIso`, `PaperLib.SimpleGraph.wedgeIsoGlue`,
  `PaperLib.SimpleGraph.Embedding.wedgeInl`, `PaperLib.SimpleGraph.Embedding.wedgeInr`,
  `PaperLib.SimpleGraph.Iso.wedgeCongr`.
- **Iterated wedges and bouquets**: `PaperLib.SimpleGraph.PointedWedgeVertex`,
  `PaperLib.SimpleGraph.multiWedge`, `PaperLib.SimpleGraph.multiWedgeVertexMap`,
  `PaperLib.SimpleGraph.Embedding.multiWedgeIn`, `PaperLib.SimpleGraph.seqWedgeData`,
  `PaperLib.SimpleGraph.seqWedgeVertex`, `PaperLib.SimpleGraph.seqWedgeRoot`,
  `PaperLib.SimpleGraph.seqWedge`, `PaperLib.SimpleGraph.Embedding.seqWedgeIn`,
  `PaperLib.SimpleGraph.seqWedgeIsoMultiWedge`, `PaperLib.SimpleGraph.bouquet`,
  `PaperLib.SimpleGraph.bouquetSpanningTreeLeft`,
  `PaperLib.SimpleGraph.bouquetSpanningTreeRight`.

## Main results

- **Binary wedge structure and arboricity**: `PaperLib.SimpleGraph.wedgeInl_inj`,
  `PaperLib.SimpleGraph.wedgeInr_inj`, `PaperLib.SimpleGraph.wedgeInl_eq_wedgeInr_iff`,
  `PaperLib.SimpleGraph.wedgeInl_base_eq_wedgeInr_base`,
  `PaperLib.SimpleGraph.wedge_adj_inl_inl`, `PaperLib.SimpleGraph.wedge_adj_inr_inr`,
  `PaperLib.SimpleGraph.not_wedge_adj_inl_inr`, `PaperLib.SimpleGraph.wedge_mono`,
  `PaperLib.SimpleGraph.wedge_iSup`,
  `PaperLib.SimpleGraph.iso_wedge_of_union_inter_singleton`,
  `PaperLib.SimpleGraph.natCard_wedgeVertex_add_one`, `PaperLib.SimpleGraph.ncard_edgeSet_wedge`,
  `PaperLib.SimpleGraph.connected_wedge_iff`, `PaperLib.SimpleGraph.wedge_isAcyclic_iff`,
  `PaperLib.SimpleGraph.wedge_isTree_iff`, `PaperLib.SimpleGraph.reducedArboricity_wedge`.
- **Iterated wedge and bouquet arboricity**: `PaperLib.SimpleGraph.connected_multiWedge`,
  `PaperLib.SimpleGraph.connected_multiWedge_iff`,
  `PaperLib.SimpleGraph.multiWedge_isAcyclic_iff`,
  `PaperLib.SimpleGraph.multiWedge_isTree_iff`,
  `PaperLib.SimpleGraph.reducedArboricity_multiWedge`,
  `PaperLib.SimpleGraph.connected_seqWedge`,
  `PaperLib.SimpleGraph.reducedArboricity_seqWedge`,
  `PaperLib.SimpleGraph.connected_bouquet`,
  `PaperLib.SimpleGraph.reducedArboricity_bouquet`,
  `PaperLib.SimpleGraph.isTree_bouquetSpanningTreeLeft`,
  `PaperLib.SimpleGraph.isTree_bouquetSpanningTreeRight`,
  `PaperLib.SimpleGraph.bouquetSpanningTreeLeft_le_bouquet`,
  `PaperLib.SimpleGraph.bouquetSpanningTreeRight_le_bouquet`,
  `PaperLib.SimpleGraph.bouquetSpanningTreeLeft_sup_right_eq_bouquet`,
  `PaperLib.SimpleGraph.reducedArboricity_completeGraph_four_wedge_five`,
  `PaperLib.SimpleGraph.reducedArboricity_bouquet_three_four_five_six`.

## References

- C. St. J. A. Nash-Williams (1961), *Edge-disjoint spanning trees of finite graphs*, Journal of the
  London Mathematical Society **36**, 445–450, `doi:10.1112/jlms/s1-36.1.445`.
- C. St. J. A. Nash-Williams (1964), *Decomposition of finite graphs into forests*, Journal of the
  London Mathematical Society **39**, 12, `doi:10.1112/jlms/s1-39.1.12`.
- R. Diestel (2017), *Graph Theory*, 5th ed., Graduate Texts in Mathematics, Springer,
  `doi:10.1007/978-3-662-53622-3`.
- J. A. Bondy and U. S. R. Murty (2007), *Graph Theory*, Graduate Texts in Mathematics, Springer,
  `doi:10.1007/978-1-84628-970-5`.

## Tags

simple graph, pointed wedge, bouquet, iterated wedge, arboricity, reduced arboricity
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped Finset

/-! ### 1. Binary Pointed Wedge (`PaperLib.SimpleGraph.wedge`) -/
private lemma not_isCycle_of_support_subset_range {V W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} (hH : H.IsAcyclic) (f : H ↪g G) {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hmem : ∀ x ∈ c.support, x ∈ Set.range f) : False := by
  have hcInd : (c.induce (Set.range f) hmem).IsCycle :=
    (Walk.isCycle_map_iff_of_injective
      (f := (_root_.SimpleGraph.Embedding.induce (G := G) (Set.range f)).toHom)
      (_root_.SimpleGraph.Embedding.induce (G := G) (Set.range f)).injective).mp
      (by simpa [Walk.map_induce] using hc)
  exact (hH.embedding f.isoInduceRange.symm.toEmbedding) _ hcInd

private lemma exists_isCycle_support_subset_of_cover {V ι : Type*} {G : SimpleGraph V}
    (w : V) (S : ι → Set V) (hw : ∀ i, w ∈ S i) (huniv : ∀ x : V, ∃ i, x ∈ S i)
    (hadj : ∀ i {x y : V}, x ≠ w → y ≠ w → x ∈ S i → G.Adj x y → y ∈ S i)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ (u' : V) (c' : G.Walk u' u') (i : ι), c'.IsCycle ∧ ∀ x ∈ c'.support, x ∈ S i := by
  classical
  have stay : ∀ (i : ι) (k : ℕ) {a : V} (p : G.Walk a a) (j0 : ℕ), p.getVert j0 ∈ S i →
      (∀ j, j0 ≤ j → j ≤ j0 + k → p.getVert j ≠ w) → p.getVert (j0 + k) ∈ S i := by
    intro i k a p j0 hstart hne; induction k with
    | zero => simpa using hstart
    | succ k ih =>
      have hk := ih (fun j hj1 hj2 ↦ hne j hj1 (by omega))
      by_cases hlen : j0 + k < p.length
      · exact hadj i (hne (j0 + k) (by omega) (by omega))
          (hne (j0 + k + 1) (by omega) (by omega)) hk (p.adj_getVert_succ hlen)
      · rw [← add_assoc, p.getVert_of_length_le (by omega : p.length ≤ j0 + k + 1)]
        rwa [p.getVert_of_length_le (by omega : p.length ≤ j0 + k)] at hk
  by_cases hwc : w ∈ c.support
  · let c' := c.rotate w hwc; have hc' : c'.IsCycle := hc.rotate hwc
    have : 1 < c'.length := by have := hc'.three_le_length; omega
    obtain ⟨i, hi⟩ := huniv (c'.getVert 1); refine ⟨w, c', i, hc', fun x hx ↦ ?_⟩
    obtain ⟨j, rfl, hjlen⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simpa [Walk.getVert_zero] using hw i
    · rcases eq_or_lt_of_le hjlen with rfl | hjlt
      · simpa [Walk.getVert_length] using hw i
      · obtain ⟨k, rfl⟩ : ∃ k, j = 1 + k := ⟨j - 1, by omega⟩
        refine stay i k c' 1 hi fun m hm1 hm2 heq ↦ ?_
        have := (hc'.getVert_endpoint_iff (by omega)).mp heq; omega
  · obtain ⟨i, hi⟩ := huniv u; refine ⟨u, c, i, hc, fun x hx ↦ ?_⟩
    obtain ⟨j, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    simpa using stay i j c 0 (by simpa [Walk.getVert_zero] using hi)
      fun m _ _ heq ↦ hwc (heq ▸ c.getVert_mem_support m)
section WedgeDef
variable {V₁ V₂ : Type*}

/-- Canonical isomorphism between singleton induced subgraphs of `⊥` at `v₁` and `v₂`. -/
@[expose]
def wedgePointBotIso (v₁ : V₁) (v₂ : V₂) :
    (⊥ : SimpleGraph V₁).induce {v₁} ≃g (⊥ : SimpleGraph V₂).induce {v₂} where
  toFun _ := ⟨v₂, Set.mem_singleton v₂⟩; invFun _ := ⟨v₁, Set.mem_singleton v₁⟩
  left_inv x := Subtype.ext x.2.symm; right_inv y := Subtype.ext y.2.symm; map_rel_iff' := by simp

/-- Vertex type of the pointed wedge on `V₁` and `V₂` identifying `v₁` with `v₂`. -/
abbrev WedgeVertex (v₁ : V₁) (v₂ : V₂) : Type _ := GluingVertex (wedgePointBotIso v₁ v₂)

/-- Canonical inclusion of `V₁` into `WedgeVertex v₁ v₂`. -/
@[expose]
def wedgeInl (v₁ : V₁) (v₂ : V₂) (a : V₁) : WedgeVertex v₁ v₂ :=
  gluingInl (wedgePointBotIso v₁ v₂) a

/-- Canonical inclusion of `V₂` into `WedgeVertex v₁ v₂`. -/
@[expose]
def wedgeInr (v₁ : V₁) (v₂ : V₂) (b : V₂) : WedgeVertex v₁ v₂ :=
  gluingInr (wedgePointBotIso v₁ v₂) b

/-- The basepoint (center) vertex of `WedgeVertex v₁ v₂`. -/
@[expose]
def wedgeCenter (v₁ : V₁) (v₂ : V₂) : WedgeVertex v₁ v₂ := wedgeInl v₁ v₂ v₁

theorem wedgeInl_def (v₁ : V₁) (v₂ : V₂) (a : V₁) :
    wedgeInl v₁ v₂ a = gluingInl (wedgePointBotIso v₁ v₂) a := rfl

theorem wedgeInr_def (v₁ : V₁) (v₂ : V₂) (b : V₂) :
    wedgeInr v₁ v₂ b = gluingInr (wedgePointBotIso v₁ v₂) b := rfl

theorem wedgeCenter_def (v₁ : V₁) (v₂ : V₂) : wedgeCenter v₁ v₂ = wedgeInl v₁ v₂ v₁ := rfl

/-- Injectivity of `PaperLib.SimpleGraph.wedgeInl`. -/
theorem wedgeInl_injective (v₁ : V₁) (v₂ : V₂) : Function.Injective (wedgeInl v₁ v₂) :=
  gluingInl_injective (wedgePointBotIso v₁ v₂)

/-- Injectivity of `PaperLib.SimpleGraph.wedgeInr`. -/
theorem wedgeInr_injective (v₁ : V₁) (v₂ : V₂) : Function.Injective (wedgeInr v₁ v₂) :=
  gluingInr_injective (wedgePointBotIso v₁ v₂)

@[simp, grind =] theorem wedgeInl_inj {v₁ : V₁} {v₂ : V₂} {a₁ a₂ : V₁} :
    wedgeInl v₁ v₂ a₁ = wedgeInl v₁ v₂ a₂ ↔ a₁ = a₂ := (wedgeInl_injective v₁ v₂).eq_iff

@[simp, grind =] theorem wedgeInr_inj {v₁ : V₁} {v₂ : V₂} {b₁ b₂ : V₂} :
    wedgeInr v₁ v₂ b₁ = wedgeInr v₁ v₂ b₂ ↔ b₁ = b₂ := (wedgeInr_injective v₁ v₂).eq_iff

@[simp, grind =] theorem wedgeInl_eq_wedgeInr_iff {v₁ : V₁} {v₂ : V₂} {a : V₁} {b : V₂} :
    wedgeInl v₁ v₂ a = wedgeInr v₁ v₂ b ↔ a = v₁ ∧ b = v₂ := by
  rw [wedgeInl_def, wedgeInr_def, gluingInl_eq_gluingInr_iff]; simp only [Set.mem_singleton_iff]
  exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb, by subst ha hb; rfl⟩⟩

@[simp, grind =] theorem wedgeInr_eq_wedgeInl_iff {v₁ : V₁} {v₂ : V₂} {b : V₂} {a : V₁} :
    wedgeInr v₁ v₂ b = wedgeInl v₁ v₂ a ↔ a = v₁ ∧ b = v₂ := by
  rw [eq_comm, wedgeInl_eq_wedgeInr_iff]

/-- The two basepoints identify in `WedgeVertex v₁ v₂`. -/
theorem wedgeInl_base_eq_wedgeInr_base (v₁ : V₁) (v₂ : V₂) :
    wedgeInl v₁ v₂ v₁ = wedgeInr v₁ v₂ v₂ := wedgeInl_eq_wedgeInr_iff.mpr ⟨rfl, rfl⟩

/-- Every vertex of `WedgeVertex v₁ v₂` lies in the image of `V₁` or `V₂`. -/
theorem wedgeVertex_eq_inl_or_inr {v₁ : V₁} {v₂ : V₂} (u : WedgeVertex v₁ v₂) :
    (∃ a : V₁, wedgeInl v₁ v₂ a = u) ∨ (∃ b : V₂, wedgeInr v₁ v₂ b = u) :=
  gluingVertex_eq_inl_or_inr (wedgePointBotIso v₁ v₂) u

/-- Canonical eliminator out of `WedgeVertex v₁ v₂` from compatible maps on `V₁` and `V₂`. -/
@[expose]
def wedgeLift {α : Type*} {v₁ : V₁} {v₂ : V₂} (f : V₁ → α) (g : V₂ → α)
    (h : f v₁ = g v₂) : WedgeVertex v₁ v₂ → α :=
  Quotient.lift (fun x ↦ match x with | .inl a => f a | .inr b => g b) (by
    rintro (a₁ | b₁) (a₂ | b₂) hr
    · simp only [gluingSetoid_inl_inl] at hr; rw [hr]
    · rcases (gluingSetoid_inl_inr _ _ _).mp hr with ⟨ha, hb, _⟩
      rw [Set.mem_singleton_iff] at ha hb; rw [ha, hb]; exact h
    · rcases (gluingSetoid_inr_inl _ _ _).mp hr with ⟨ha, hb, _⟩
      rw [Set.mem_singleton_iff] at ha hb; rw [ha, hb]; exact h.symm
    · simp only [gluingSetoid_inr_inr] at hr; rw [hr])

@[simp] theorem wedgeLift_inl {α : Type*} {v₁ : V₁} {v₂ : V₂} (f : V₁ → α) (g : V₂ → α)
    (h : f v₁ = g v₂) (a : V₁) : wedgeLift f g h (wedgeInl v₁ v₂ a) = f a := by
  dsimp [wedgeLift]; rw [wedgeInl_def, gluingInl_def, Quotient.lift_mk]

@[simp] theorem wedgeLift_inr {α : Type*} {v₁ : V₁} {v₂ : V₂} (f : V₁ → α) (g : V₂ → α)
    (h : f v₁ = g v₂) (b : V₂) : wedgeLift f g h (wedgeInr v₁ v₂ b) = g b := by
  dsimp [wedgeLift]; rw [wedgeInr_def, gluingInr_def, Quotient.lift_mk]

/-- Binary pointed wedge `wedge K L v₁ v₂` identifying `v₁` with `v₂` on `WedgeVertex v₁ v₂`. -/
@[expose]
def wedge (K : SimpleGraph V₁) (L : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    SimpleGraph (WedgeVertex v₁ v₂) where
  Adj u w :=
    (∃ a₁ a₂ : V₁, wedgeInl v₁ v₂ a₁ = u ∧ wedgeInl v₁ v₂ a₂ = w ∧ K.Adj a₁ a₂) ∨
    (∃ b₁ b₂ : V₂, wedgeInr v₁ v₂ b₁ = u ∧ wedgeInr v₁ v₂ b₂ = w ∧ L.Adj b₁ b₂)
  symm := ⟨by rintro u w (⟨a₁, a₂, h₁, h₂, h⟩ | ⟨b₁, b₂, h₁, h₂, h⟩)
              · exact Or.inl ⟨a₂, a₁, h₂, h₁, h.symm⟩
              · exact Or.inr ⟨b₂, b₁, h₂, h₁, h.symm⟩⟩
  loopless := ⟨by rintro u (⟨a₁, a₂, h₁, h₂, h⟩ | ⟨b₁, b₂, h₁, h₂, h⟩)
                  · exact h.ne (wedgeInl_injective v₁ v₂ (h₁.trans h₂.symm))
                  · exact h.ne (wedgeInr_injective v₁ v₂ (h₁.trans h₂.symm))⟩

/-- Definitional expansion of adjacency in `PaperLib.SimpleGraph.wedge`. -/
theorem wedge_def {K : SimpleGraph V₁} {L : SimpleGraph V₂} {v₁ : V₁} {v₂ : V₂}
    {u w : WedgeVertex v₁ v₂} : (wedge K L v₁ v₂).Adj u w ↔
      (∃ a₁ a₂ : V₁, wedgeInl v₁ v₂ a₁ = u ∧ wedgeInl v₁ v₂ a₂ = w ∧ K.Adj a₁ a₂) ∨
      (∃ b₁ b₂ : V₂, wedgeInr v₁ v₂ b₁ = u ∧ wedgeInr v₁ v₂ b₂ = w ∧ L.Adj b₁ b₂) := Iff.rfl

/-- Canonical isomorphism between singleton induced subgraphs of `K` and `L`. -/
@[expose]
def wedgePointIso (K : SimpleGraph V₁) (L : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    K.induce {v₁} ≃g L.induce {v₂} where
  toFun _ := ⟨v₂, Set.mem_singleton v₂⟩; invFun _ := ⟨v₁, Set.mem_singleton v₁⟩
  left_inv x := Subtype.ext x.2.symm; right_inv y := Subtype.ext y.2.symm
  map_rel_iff' {x y} := by have hxy : x = y := Subtype.ext (x.2.trans y.2.symm); simp [hxy]

@[simp, grind =] theorem wedge_adj_inl_inl {K : SimpleGraph V₁} {L : SimpleGraph V₂}
    {v₁ : V₁} {v₂ : V₂} (a₁ a₂ : V₁) :
    (wedge K L v₁ v₂).Adj (wedgeInl v₁ v₂ a₁) (wedgeInl v₁ v₂ a₂) ↔ K.Adj a₁ a₂ := by
  refine ⟨?_, fun h ↦ Or.inl ⟨a₁, a₂, rfl, rfl, h⟩⟩
  rintro (⟨_, _, h₁, h₂, h⟩ | ⟨_, _, h₁, h₂, h⟩)
  · rw [wedgeInl_inj] at h₁ h₂; rwa [← h₁, ← h₂]
  · exact absurd ((wedgeInr_eq_wedgeInl_iff.mp h₁).2.trans (wedgeInr_eq_wedgeInl_iff.mp h₂).2.symm)
      h.ne

@[simp, grind =] theorem wedge_adj_inr_inr {K : SimpleGraph V₁} {L : SimpleGraph V₂}
    {v₁ : V₁} {v₂ : V₂} (b₁ b₂ : V₂) :
    (wedge K L v₁ v₂).Adj (wedgeInr v₁ v₂ b₁) (wedgeInr v₁ v₂ b₂) ↔ L.Adj b₁ b₂ := by
  refine ⟨?_, fun h ↦ Or.inr ⟨b₁, b₂, rfl, rfl, h⟩⟩
  rintro (⟨_, _, h₁, h₂, h⟩ | ⟨_, _, h₁, h₂, h⟩)
  · exact absurd ((wedgeInl_eq_wedgeInr_iff.mp h₁).1.trans (wedgeInl_eq_wedgeInr_iff.mp h₂).1.symm)
      h.ne
  · rw [wedgeInr_inj] at h₁ h₂; rwa [← h₁, ← h₂]

/-- Non-base vertices in opposite summands of a wedge are never adjacent. -/
theorem not_wedge_adj_inl_inr {K : SimpleGraph V₁} {L : SimpleGraph V₂} {v₁ : V₁} {v₂ : V₂}
    {a : V₁} {b : V₂} (ha : a ≠ v₁) (hb : b ≠ v₂) :
    ¬(wedge K L v₁ v₂).Adj (wedgeInl v₁ v₂ a) (wedgeInr v₁ v₂ b) := by
  rintro (⟨_, _, _, h₂, _⟩ | ⟨_, _, h₁, _, _⟩)
  · exact hb (wedgeInl_eq_wedgeInr_iff.mp h₂).2
  · exact ha (wedgeInr_eq_wedgeInl_iff.mp h₁).1

/-- Canonical isomorphism identifying `wedge K L v₁ v₂` with `glue (wedgePointIso K L v₁ v₂)`. -/
@[expose]
def wedgeIsoGlue (K : SimpleGraph V₁) (L : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    wedge K L v₁ v₂ ≃g glue (wedgePointIso K L v₁ v₂) := by
  let φ := wedgePointIso K L v₁ v₂
  have hbase : gluingInl φ v₁ = gluingInr φ v₂ := gluingInl_apply_eq_gluingInr φ ⟨v₁, rfl⟩
  let toFun := wedgeLift (v₁ := v₁) (v₂ := v₂) (gluingInl φ) (gluingInr φ) hbase
  let invFun : GluingVertex φ → WedgeVertex v₁ v₂ := Quotient.lift
    (fun x ↦ match x with | .inl a => wedgeInl v₁ v₂ a | .inr b => wedgeInr v₁ v₂ b) (by
      rintro (a₁ | b₁) (a₂ | b₂) h
      · simp only [gluingSetoid_inl_inl] at h; rw [h]
      · rcases (gluingSetoid_inl_inr _ _ _).mp h with ⟨ha, hb, _⟩
        rw [Set.mem_singleton_iff] at ha hb; rw [ha, hb]; exact wedgeInl_base_eq_wedgeInr_base v₁ v₂
      · rcases (gluingSetoid_inr_inl _ _ _).mp h with ⟨ha, hb, _⟩
        rw [Set.mem_singleton_iff] at ha hb; rw [ha, hb]
        exact (wedgeInl_base_eq_wedgeInr_base v₁ v₂).symm
      · simp only [gluingSetoid_inr_inr] at h; rw [h])
  have htl : ∀ a, toFun (wedgeInl v₁ v₂ a) = gluingInl φ a := fun a ↦ wedgeLift_inl _ _ _ a
  have htr : ∀ b, toFun (wedgeInr v₁ v₂ b) = gluingInr φ b := fun b ↦ wedgeLift_inr _ _ _ b
  have hl : Function.LeftInverse invFun toFun := fun u ↦ by
    rcases wedgeVertex_eq_inl_or_inr u with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [htl]; dsimp [invFun]; rw [gluingInl_def, Quotient.lift_mk]
    · rw [htr]; dsimp [invFun]; rw [gluingInr_def, Quotient.lift_mk]
  have hr : Function.RightInverse invFun toFun := fun u ↦ by
    rcases gluingVertex_eq_inl_or_inr φ u with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · dsimp [invFun]; rw [gluingInl_def, Quotient.lift_mk, htl, gluingInl_def]
    · dsimp [invFun]; rw [gluingInr_def, Quotient.lift_mk, htr, gluingInr_def]
  refine ⟨⟨toFun, invFun, hl, hr⟩, fun {u w} ↦ ?_⟩
  change (glue φ).Adj (toFun u) (toFun w) ↔ _; rw [glue_adj_def, wedge_def]
  simp only [← htl, ← htr, hl.injective.eq_iff]

/-- The canonical graph embedding of `K` into `wedge K L v₁ v₂`. -/
@[expose]
def Embedding.wedgeInl (K : SimpleGraph V₁) (L : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    K ↪g wedge K L v₁ v₂ where
  toFun := PaperLib.SimpleGraph.wedgeInl v₁ v₂
  inj' := PaperLib.SimpleGraph.wedgeInl_injective v₁ v₂
  map_rel_iff' := wedge_adj_inl_inl _ _

/-- The canonical graph embedding of `L` into `wedge K L v₁ v₂`. -/
@[expose]
def Embedding.wedgeInr (K : SimpleGraph V₁) (L : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    L ↪g wedge K L v₁ v₂ where
  toFun := PaperLib.SimpleGraph.wedgeInr v₁ v₂
  inj' := PaperLib.SimpleGraph.wedgeInr_injective v₁ v₂
  map_rel_iff' := wedge_adj_inr_inr _ _

@[simp, grind =] theorem Embedding.wedgeInl_apply (K : SimpleGraph V₁) (L : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (a : V₁) :
    Embedding.wedgeInl K L v₁ v₂ a = PaperLib.SimpleGraph.wedgeInl v₁ v₂ a := rfl

@[simp, grind =] theorem Embedding.wedgeInr_apply (K : SimpleGraph V₁) (L : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (b : V₂) :
    Embedding.wedgeInr K L v₁ v₂ b = PaperLib.SimpleGraph.wedgeInr v₁ v₂ b := rfl

/-- Monotonicity of `PaperLib.SimpleGraph.wedge` in both graph arguments. -/
theorem wedge_mono {K₁ K₂ : SimpleGraph V₁} {L₁ L₂ : SimpleGraph V₂} (hK : K₁ ≤ K₂) (hL : L₁ ≤ L₂)
    (v₁ : V₁) (v₂ : V₂) : wedge K₁ L₁ v₁ v₂ ≤ wedge K₂ L₂ v₁ v₂ := by
  rintro u w (⟨a₁, a₂, h₁, h₂, h⟩ | ⟨b₁, b₂, h₁, h₂, h⟩) <;>
    [exact Or.inl ⟨a₁, a₂, h₁, h₂, hK h⟩; exact Or.inr ⟨b₁, b₂, h₁, h₂, hL h⟩]

/-- `PaperLib.SimpleGraph.wedge` distributes over indexed suprema `⨆`. -/
theorem wedge_iSup {ι : Type*} (K : ι → SimpleGraph V₁) (L : ι → SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) :
    wedge (⨆ i, K i) (⨆ i, L i) v₁ v₂ = ⨆ i, wedge (K i) (L i) v₁ v₂ := by
  ext u w; rw [wedge_def, iSup_adj]; simp only [iSup_adj, wedge_def]
  exact ⟨by rintro (⟨a₁, a₂, h₁, h₂, i, h⟩ | ⟨b₁, b₂, h₁, h₂, i, h⟩) <;>
    [exact ⟨i, Or.inl ⟨a₁, a₂, h₁, h₂, h⟩⟩; exact ⟨i, Or.inr ⟨b₁, b₂, h₁, h₂, h⟩⟩],
    by rintro ⟨i, ⟨a₁, a₂, h₁, h₂, h⟩ | ⟨b₁, b₂, h₁, h₂, h⟩⟩ <;>
      [exact Or.inl ⟨a₁, a₂, h₁, h₂, i, h⟩; exact Or.inr ⟨b₁, b₂, h₁, h₂, i, h⟩]⟩
end WedgeDef
section WedgeIsoAndCount
variable {V₁ V₂ W₁ W₂ : Type*}
/-- Graph isomorphisms on the factors induce a graph isomorphism on their pointed wedge. -/
@[expose]
def Iso.wedgeCongr {K₁ : SimpleGraph V₁} {K₂ : SimpleGraph W₁} {L₁ : SimpleGraph V₂}
    {L₂ : SimpleGraph W₂} (e₁ : K₁ ≃g K₂) (e₂ : L₁ ≃g L₂) (v₁ : V₁) (v₂ : V₂) :
    wedge K₁ L₁ v₁ v₂ ≃g wedge K₂ L₂ (e₁ v₁) (e₂ v₂) := by
  let toFun := wedgeLift (v₁ := v₁) (v₂ := v₂) (fun a ↦ wedgeInl (e₁ v₁) (e₂ v₂) (e₁ a))
    (fun b ↦ wedgeInr (e₁ v₁) (e₂ v₂) (e₂ b)) (wedgeInl_base_eq_wedgeInr_base (e₁ v₁) (e₂ v₂))
  let invFun := wedgeLift (v₁ := e₁ v₁) (v₂ := e₂ v₂) (fun a ↦ wedgeInl v₁ v₂ (e₁.symm a))
    (fun b ↦ wedgeInr v₁ v₂ (e₂.symm b)) (by simp [wedgeInl_base_eq_wedgeInr_base])
  have hl : Function.LeftInverse invFun toFun := fun u ↦ by
    rcases wedgeVertex_eq_inl_or_inr u with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> simp [toFun, invFun]
  have hr : Function.RightInverse invFun toFun := fun u ↦ by
    rcases wedgeVertex_eq_inl_or_inr u with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> simp [toFun, invFun]
  refine ⟨⟨toFun, invFun, hl, hr⟩, fun {u w} ↦ ?_⟩
  change (wedge K₂ L₂ (e₁ v₁) (e₂ v₂)).Adj (toFun u) (toFun w) ↔ _; rw [wedge_def, wedge_def]
  refine ⟨?_, ?_⟩
  · rintro (⟨c₁, c₂, h₁, h₂, hadj⟩ | ⟨d₁, d₂, h₁, h₂, hadj⟩)
    · exact Or.inl ⟨e₁.symm c₁, e₁.symm c₂, hl.injective (by simp [toFun, wedgeLift_inl, h₁]),
        hl.injective (by simp [toFun, wedgeLift_inl, h₂]), e₁.symm.map_adj_iff.mpr hadj⟩
    · exact Or.inr ⟨e₂.symm d₁, e₂.symm d₂, hl.injective (by simp [toFun, wedgeLift_inr, h₁]),
        hl.injective (by simp [toFun, wedgeLift_inr, h₂]), e₂.symm.map_adj_iff.mpr hadj⟩
  · rintro (⟨a₁, a₂, h₁, h₂, hadj⟩ | ⟨b₁, b₂, h₁, h₂, hadj⟩)
    · exact Or.inl ⟨e₁ a₁, e₁ a₂, by rw [← h₁]; dsimp [toFun]; rw [wedgeLift_inl],
        by rw [← h₂]; dsimp [toFun]; rw [wedgeLift_inl], e₁.map_adj_iff.mpr hadj⟩
    · exact Or.inr ⟨e₂ b₁, e₂ b₂, by rw [← h₁]; dsimp [toFun]; rw [wedgeLift_inr],
        by rw [← h₂]; dsimp [toFun]; rw [wedgeLift_inr], e₂.map_adj_iff.mpr hadj⟩

@[simp] theorem Iso.wedgeCongr_inl {K₁ : SimpleGraph V₁} {K₂ : SimpleGraph W₁} {L₁ : SimpleGraph V₂}
    {L₂ : SimpleGraph W₂} (e₁ : K₁ ≃g K₂) (e₂ : L₁ ≃g L₂) (v₁ : V₁) (v₂ : V₂) (a : V₁) :
    Iso.wedgeCongr e₁ e₂ v₁ v₂ (wedgeInl v₁ v₂ a) = wedgeInl (e₁ v₁) (e₂ v₂) (e₁ a) := by
  dsimp [Iso.wedgeCongr]; exact wedgeLift_inl _ _ _ a

@[simp] theorem Iso.wedgeCongr_inr {K₁ : SimpleGraph V₁} {K₂ : SimpleGraph W₁} {L₁ : SimpleGraph V₂}
    {L₂ : SimpleGraph W₂} (e₁ : K₁ ≃g K₂) (e₂ : L₁ ≃g L₂) (v₁ : V₁) (v₂ : V₂) (b : V₂) :
    Iso.wedgeCongr e₁ e₂ v₁ v₂ (wedgeInr v₁ v₂ b) = wedgeInr (e₁ v₁) (e₂ v₂) (e₂ b) := by
  dsimp [Iso.wedgeCongr]; exact wedgeLift_inr _ _ _ b

/-- A graph decomposed into two internal subgraphs `H₁ ⊔ H₂ = ⊤` whose vertex sets meet at `{v}`
is isomorphic to the pointed wedge `wedge H₁.coe H₂.coe ⟨v, hv₁⟩ ⟨v, hv₂⟩`. -/
theorem iso_wedge_of_union_inter_singleton {V : Type*} {G : SimpleGraph V}
    {H₁ H₂ : G.Subgraph} {v : V} (hv₁ : v ∈ H₁.verts) (hv₂ : v ∈ H₂.verts)
    (hunion : H₁ ⊔ H₂ = ⊤) (hinter : H₁.verts ∩ H₂.verts = {v}) :
    Nonempty (G ≃g wedge H₁.coe H₂.coe ⟨v, hv₁⟩ ⟨v, hv₂⟩) := by
  classical
  have huniv : ∀ x : V, x ∈ H₁.verts ∨ x ∈ H₂.verts := fun x ↦ by
    have hx : x ∈ (H₁ ⊔ H₂).verts := hunion ▸ Set.mem_univ x; simpa [Subgraph.verts_sup] using hx
  let v₁ : H₁.verts := ⟨v, hv₁⟩; let v₂ : H₂.verts := ⟨v, hv₂⟩
  let toFun : V → WedgeVertex v₁ v₂ := fun x ↦
    if hx : x ∈ H₁.verts then wedgeInl v₁ v₂ ⟨x, hx⟩
    else wedgeInr v₁ v₂ ⟨x, (huniv x).resolve_left hx⟩
  let invFun : WedgeVertex v₁ v₂ → V :=
    wedgeLift (v₁ := v₁) (v₂ := v₂) (fun a : H₁.verts ↦ a.1) (fun b : H₂.verts ↦ b.1) rfl
  have htl : ∀ {x : V} (hx : x ∈ H₁.verts), toFun x = wedgeInl v₁ v₂ ⟨x, hx⟩ :=
    fun hx ↦ dite_eq_left hx
  have htr : ∀ {x : V} (hx : x ∈ H₂.verts), toFun x = wedgeInr v₁ v₂ ⟨x, hx⟩ := fun {x} hx ↦ by
    by_cases hx1 : x ∈ H₁.verts
    · obtain rfl : x = v := Set.mem_singleton_iff.mp (hinter ▸ ⟨hx1, hx⟩)
      rw [htl hx1]; exact wedgeInl_base_eq_wedgeInr_base v₁ v₂
    · exact dite_eq_right hx1
  have hl : Function.LeftInverse invFun toFun := fun x ↦ by
    by_cases hx : x ∈ H₁.verts
    · rw [htl hx]; dsimp [invFun]; exact wedgeLift_inl _ _ _ _
    · dsimp [toFun, invFun]; rw [dite_eq_right hx]; exact wedgeLift_inr _ _ _ _
  have hr : Function.RightInverse invFun toFun := fun u ↦ by
    rcases wedgeVertex_eq_inl_or_inr u with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · dsimp [invFun]; rw [wedgeLift_inl]; exact htl a.2
    · dsimp [invFun]; rw [wedgeLift_inr]; exact htr b.2
  refine ⟨⟨⟨toFun, invFun, hl, hr⟩, fun {x y} ↦ ?_⟩⟩
  change (wedge H₁.coe H₂.coe v₁ v₂).Adj (toFun x) (toFun y) ↔ _; refine ⟨?_, fun hxy ↦ ?_⟩
  · rintro (⟨a₁, a₂, h₁, h₂, hadj⟩ | ⟨b₁, b₂, h₁, h₂, hadj⟩)
    · have hx : x = a₁.1 := by rw [← hl x, ← h₁]; dsimp [invFun]; exact wedgeLift_inl _ _ _ _
      have hy : y = a₂.1 := by rw [← hl y, ← h₂]; dsimp [invFun]; exact wedgeLift_inl _ _ _ _
      exact hx ▸ hy ▸ H₁.adj_sub hadj
    · have hx : x = b₁.1 := by rw [← hl x, ← h₁]; dsimp [invFun]; exact wedgeLift_inr _ _ _ _
      have hy : y = b₂.1 := by rw [← hl y, ← h₂]; dsimp [invFun]; exact wedgeLift_inr _ _ _ _
      exact hx ▸ hy ▸ H₂.adj_sub hadj
  · rcases (show (H₁ ⊔ H₂).Adj x y from hunion ▸ hxy) with h1 | h2
    · rw [htl (H₁.edge_vert h1), htl (H₁.edge_vert h1.symm), wedge_adj_inl_inl]; exact h1
    · rw [htr (H₂.edge_vert h2), htr (H₂.edge_vert h2.symm), wedge_adj_inr_inr]; exact h2

/-- `WedgeVertex v₁ v₂` is finite whenever `V₁` and `V₂` are finite. -/
instance finite_wedgeVertex [Finite V₁] [Finite V₂] (v₁ : V₁) (v₂ : V₂) :
    Finite (WedgeVertex v₁ v₂) :=
  Finite.of_equiv _ (gluingVertexEquivSum (wedgePointBotIso v₁ v₂)).symm

/-- `WedgeVertex v₁ v₂` has decidable equality whenever `V₁` and `V₂` do. -/
instance decidableEqWedgeVertex [DecidableEq V₁] [DecidableEq V₂] (v₁ : V₁) (v₂ : V₂) :
    DecidableEq (WedgeVertex v₁ v₂) :=
  have _ : DecidableRel (gluingSetoid (wedgePointBotIso v₁ v₂)).r := fun
    | .inl a₁, .inl a₂ => decEq a₁ a₂
    | .inr b₁, .inr b₂ => decEq b₁ b₂
    | .inl a, .inr b =>
        decidable_of_iff (a = v₁ ∧ b = v₂)
          ⟨fun ⟨ha, hb⟩ ↦ ⟨ha, hb, by subst ha hb; rfl⟩, fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩⟩
    | .inr b, .inl a =>
        decidable_of_iff (a = v₁ ∧ b = v₂)
          ⟨fun ⟨ha, hb⟩ ↦ ⟨ha, hb, by subst ha hb; rfl⟩, fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩⟩
  inferInstanceAs (DecidableEq (Quotient (gluingSetoid (wedgePointBotIso v₁ v₂))))

/-- Vertex count identity: `Nat.card (WedgeVertex v₁ v₂) + 1 = Nat.card V₁ + Nat.card V₂`. -/
theorem natCard_wedgeVertex_add_one [Finite V₁] [Finite V₂] (v₁ : V₁) (v₂ : V₂) :
    Nat.card (WedgeVertex v₁ v₂) + 1 = Nat.card V₁ + Nat.card V₂ := by
  simpa using natCard_gluingVertex_add (wedgePointBotIso v₁ v₂)

/-- Edge count identity: `|(wedge K L v₁ v₂).edgeSet| = |K.edgeSet| + |L.edgeSet|`. -/
theorem ncard_edgeSet_wedge {K : SimpleGraph V₁} {L : SimpleGraph V₂}
    [Finite K.edgeSet] [Finite L.edgeSet] (v₁ : V₁) (v₂ : V₂) :
    (wedge K L v₁ v₂).edgeSet.ncard = K.edgeSet.ncard + L.edgeSet.ncard := by
  have hset : (wedge K L v₁ v₂).edgeSet =
      Sym2.map (wedgeInl v₁ v₂) '' K.edgeSet ∪ Sym2.map (wedgeInr v₁ v₂) '' L.edgeSet := by
    ext e; induction e using Sym2.ind with
    | _ u w =>
      rw [mem_edgeSet, wedge_def]; simp only [Set.mem_union, Set.mem_image]
      refine or_congr ⟨fun ⟨a₁, a₂, h1, h2, hadj⟩ ↦ ⟨s(a₁, a₂), hadj, by rw [← h1, ← h2]; rfl⟩,
        fun ⟨e', he', hm⟩ ↦ ?_⟩
        ⟨fun ⟨b₁, b₂, h1, h2, hadj⟩ ↦ ⟨s(b₁, b₂), hadj, by rw [← h1, ← h2]; rfl⟩,
        fun ⟨e', he', hm⟩ ↦ ?_⟩
      · induction e' using Sym2.ind with
        | _ a₁ a₂ => rw [Sym2.map_mk, Sym2.eq_iff] at hm; rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          [exact ⟨a₁, a₂, h1, h2, he'⟩; exact ⟨a₂, a₁, h2, h1, he'.symm⟩]
      · induction e' using Sym2.ind with
        | _ b₁ b₂ => rw [Sym2.map_mk, Sym2.eq_iff] at hm; rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          [exact ⟨b₁, b₂, h1, h2, he'⟩; exact ⟨b₂, b₁, h2, h1, he'.symm⟩]
  have hdisj : Disjoint (Sym2.map (wedgeInl v₁ v₂) '' K.edgeSet)
      (Sym2.map (wedgeInr v₁ v₂) '' L.edgeSet) := by
    rw [Set.disjoint_left]; rintro _ ⟨e₁, he₁, rfl⟩ ⟨e₂, _, heq⟩
    induction e₁ using Sym2.ind with
    | _ a₁ a₂ => induction e₂ using Sym2.ind with
      | _ b₁ b₂ =>
        rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq; rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact he₁.ne ((wedgeInr_eq_wedgeInl_iff.mp h1).1.trans
            (wedgeInr_eq_wedgeInl_iff.mp h2).1.symm)
        · exact he₁.ne' ((wedgeInr_eq_wedgeInl_iff.mp h1).1.trans
            (wedgeInr_eq_wedgeInl_iff.mp h2).1.symm)
  rw [hset, Set.ncard_union_eq hdisj ((Set.toFinite _).image _) ((Set.toFinite _).image _),
    Set.ncard_image_of_injective _ (Sym2.map.injective (wedgeInl_injective v₁ v₂)),
    Set.ncard_image_of_injective _ (Sym2.map.injective (wedgeInr_injective v₁ v₂))]
end WedgeIsoAndCount
section WedgeConnectivityAndArboricity
variable {V₁ V₂ : Type*}
private lemma wedge_walk_collapse {W : Type*} {K : SimpleGraph V₁} {L : SimpleGraph V₂}
    {M : SimpleGraph W} {v₁ : V₁} {v₂ : V₂} (f : V₁ → W) (g : V₂ → W) (hfg : f v₁ = g v₂)
    (hf : ∀ {a₁ a₂}, K.Adj a₁ a₂ → M.Reachable (f a₁) (f a₂))
    (hg : ∀ {b₁ b₂}, L.Adj b₁ b₂ → M.Reachable (g b₁) (g b₂))
    {u w : WedgeVertex v₁ v₂} (h : (wedge K L v₁ v₂).Reachable u w) :
    M.Reachable (wedgeLift f g hfg u) (wedgeLift f g hfg w) := by
  obtain ⟨p⟩ := h; induction p with
  | nil => exact Reachable.rfl
  | @cons _ _ _ hadj _ ih =>
    rcases hadj with ⟨x₁, x₂, rfl, rfl, hkx⟩ | ⟨y₁, y₂, rfl, rfl, hly⟩
    · rw [wedgeLift_inl] at *; exact (hf hkx).trans ih
    · rw [wedgeLift_inr] at *; exact (hg hly).trans ih

/-- A binary pointed wedge `wedge K L v₁ v₂` is connected iff both `K` and `L` are connected. -/
theorem connected_wedge_iff {K : SimpleGraph V₁} {L : SimpleGraph V₂} {v₁ : V₁} {v₂ : V₂} :
    (wedge K L v₁ v₂).Connected ↔ K.Connected ∧ L.Connected := by
  refine ⟨fun hconn ↦ ?_, fun ⟨hK, hL⟩ ↦ ?_⟩
  · have : Nonempty V₁ := ⟨v₁⟩; have : Nonempty V₂ := ⟨v₂⟩
    refine ⟨⟨fun a₁ a₂ ↦ ?_⟩, ⟨fun b₁ b₂ ↦ ?_⟩⟩
    · simpa using wedge_walk_collapse id (fun _ ↦ v₁) rfl Adj.reachable
        (fun _ ↦ Reachable.rfl) (hconn.preconnected (wedgeInl v₁ v₂ a₁) (wedgeInl v₁ v₂ a₂))
    · simpa using wedge_walk_collapse (fun _ ↦ v₂) id rfl (fun _ ↦ Reachable.rfl)
        Adj.reachable (hconn.preconnected (wedgeInr v₁ v₂ b₁) (wedgeInr v₁ v₂ b₂))
  · refine (connected_iff_exists_forall_reachable _).mpr ⟨wedgeCenter v₁ v₂, fun u ↦ ?_⟩
    rcases wedgeVertex_eq_inl_or_inr u with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact (hK.preconnected v₁ a).map (Embedding.wedgeInl K L v₁ v₂).toHom
    · rw [wedgeCenter_def, wedgeInl_base_eq_wedgeInr_base]
      exact (hL.preconnected v₂ b).map (Embedding.wedgeInr K L v₁ v₂).toHom

/-- A binary pointed wedge `wedge K L v₁ v₂` is acyclic iff both `K` and `L` are acyclic. -/
theorem wedge_isAcyclic_iff {K : SimpleGraph V₁} {L : SimpleGraph V₂} {v₁ : V₁} {v₂ : V₂} :
    (wedge K L v₁ v₂).IsAcyclic ↔ K.IsAcyclic ∧ L.IsAcyclic := by
  refine ⟨fun h ↦ ⟨h.embedding (Embedding.wedgeInl K L v₁ v₂),
    h.embedding (Embedding.wedgeInr K L v₁ v₂)⟩, fun ⟨hK, hL⟩ ↦ ?_⟩
  rw [isAcyclic_iff_forall_not_isCycle]; intro u c hc; let w := wedgeCenter v₁ v₂
  let S : Bool → Set (WedgeVertex v₁ v₂) := fun b ↦
    if b then Set.range (wedgeInl v₁ v₂) else Set.range (wedgeInr v₁ v₂)
  have hw : ∀ b, w ∈ S b := fun b ↦ by
    cases b <;> [exact ⟨v₂, (wedgeInl_base_eq_wedgeInr_base v₁ v₂).symm⟩; exact ⟨v₁, rfl⟩]
  have huniv : ∀ x : WedgeVertex v₁ v₂, ∃ b, x ∈ S b := fun x ↦ by
    rcases wedgeVertex_eq_inl_or_inr x with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      [exact ⟨true, ⟨a, rfl⟩⟩; exact ⟨false, ⟨b, rfl⟩⟩]
  have hadj : ∀ b {x y : WedgeVertex v₁ v₂}, x ≠ w → y ≠ w → x ∈ S b →
      (wedge K L v₁ v₂).Adj x y → y ∈ S b := fun b x y hxw hyw hx hxy ↦ by
    cases b
    · rcases hx with ⟨b₁, rfl⟩
      have hb₁ : b₁ ≠ v₂ := fun h ↦
        hxw (by rw [h]; exact (wedgeInl_base_eq_wedgeInr_base v₁ v₂).symm)
      rcases wedgeVertex_eq_inl_or_inr y with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
      · exact absurd hxy.symm (not_wedge_adj_inl_inr (fun h ↦ hyw (by rw [h]; rfl)) hb₁)
      · exact ⟨b₂, rfl⟩
    · rcases hx with ⟨a₁, rfl⟩; have ha₁ : a₁ ≠ v₁ := fun h ↦ hxw (by rw [h]; rfl)
      rcases wedgeVertex_eq_inl_or_inr y with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
      · exact ⟨a₂, rfl⟩
      · exact absurd hxy (not_wedge_adj_inl_inr ha₁
          (fun h ↦ hyw (by rw [h]; exact (wedgeInl_base_eq_wedgeInr_base v₁ v₂).symm)))
  obtain ⟨_, _, b, hc', hmem⟩ := exists_isCycle_support_subset_of_cover w S hw huniv hadj hc
  cases b
  · exact not_isCycle_of_support_subset_range hL (Embedding.wedgeInr K L v₁ v₂) hc' hmem
  · exact not_isCycle_of_support_subset_range hK (Embedding.wedgeInl K L v₁ v₂) hc' hmem

/-- A binary pointed wedge `wedge K L v₁ v₂` is a tree iff both `K` and `L` are trees. -/
theorem wedge_isTree_iff {K : SimpleGraph V₁} {L : SimpleGraph V₂} {v₁ : V₁} {v₂ : V₂} :
    (wedge K L v₁ v₂).IsTree ↔ K.IsTree ∧ L.IsTree := by
  simp only [isTree_iff, connected_wedge_iff, wedge_isAcyclic_iff]; tauto

/-- **Wedge arboricity formula**:
`reducedArboricity (wedge K L v₁ v₂) = max (reducedArboricity K) (reducedArboricity L)`. -/
theorem reducedArboricity_wedge [Finite V₁] [Finite V₂] (K : SimpleGraph V₁) (L : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) :
    reducedArboricity (wedge K L v₁ v₂) = max (reducedArboricity K) (reducedArboricity L) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨FK, hFK_acyc, hFK_le, hFK_sup, _⟩ :=
      reducedArboricity_le_iff.mp (le_max_left (reducedArboricity K) (reducedArboricity L))
    obtain ⟨FL, hFL_acyc, hFL_le, hFL_sup, _⟩ :=
      reducedArboricity_le_iff.mp (le_max_right (reducedArboricity K) (reducedArboricity L))
    refine reducedArboricity_le_of_cover (fun i ↦ wedge (FK i) (FL i) v₁ v₂)
      (fun i ↦ wedge_isAcyclic_iff.mpr ⟨hFK_acyc i, hFL_acyc i⟩)
      (fun i ↦ wedge_mono (hFK_le i) (hFL_le i) v₁ v₂) ?_
    rw [← wedge_iSup, hFK_sup, hFL_sup]
  · exact max_le
      (reducedArboricity_le_of_isContained (Embedding.wedgeInl K L v₁ v₂).toCopy.isContained)
      (reducedArboricity_le_of_isContained (Embedding.wedgeInr K L v₁ v₂).toCopy.isContained)
end WedgeConnectivityAndArboricity
/-! ### 2. Iterated Wedges (`multiWedge`, `seqWedge`) and Bouquets (`bouquet`) -/
section MultiWedge
variable {ι : Type*} {V : ι → Type*}
/-- Vertex type for an arbitrary iterated pointed wedge identifying `base i` across all `i : ι`. -/
abbrev PointedWedgeVertex (base : ∀ i, V i) : Type _ := Option (Σ i : ι, {x : V i // x ≠ base i})

/-- The arbitrary iterated pointed wedge `multiWedge G base` on `PointedWedgeVertex base`. -/
@[expose]
def multiWedge (G : ∀ i, SimpleGraph (V i)) (base : ∀ i, V i) :
    SimpleGraph (PointedWedgeVertex base) where
  Adj | none, none => False | none, some ⟨i, x⟩ => (G i).Adj (base i) x.1
      | some ⟨i, x⟩, none => (G i).Adj x.1 (base i)
      | some ⟨i, x⟩, some ⟨j, y⟩ => ∃ h : i = j, (G j).Adj (h ▸ x.1) y.1
  symm := ⟨by rintro (_ | ⟨i, x⟩) (_ | ⟨j, y⟩) h
              · exact h
              · exact h.symm
              · exact h.symm
              · obtain ⟨rfl, hadj⟩ := h; exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by rintro (_ | ⟨i, x⟩) h
                  · exact h
                  · exact (G i).irrefl h.2⟩

theorem multiWedge_def (G : ∀ i, SimpleGraph (V i)) (base : ∀ i, V i)
    (u w : PointedWedgeVertex base) : (multiWedge G base).Adj u w ↔ match u, w with
      | none, none => False | none, some ⟨i, x⟩ => (G i).Adj (base i) x.1
      | some ⟨i, x⟩, none => (G i).Adj x.1 (base i)
      | some ⟨i, x⟩, some ⟨j, y⟩ => ∃ h : i = j, (G j).Adj (h ▸ x.1) y.1 := by
  cases u <;> cases w <;> rfl

@[simp] theorem multiWedge_adj_none_some (G : ∀ i, SimpleGraph (V i)) (base : ∀ i, V i) (i : ι)
    (x : {x : V i // x ≠ base i}) :
    (multiWedge G base).Adj none (some ⟨i, x⟩) ↔ (G i).Adj (base i) x.1 := Iff.rfl

@[simp] theorem multiWedge_adj_some_none (G : ∀ i, SimpleGraph (V i)) (base : ∀ i, V i) (i : ι)
    (x : {x : V i // x ≠ base i}) :
    (multiWedge G base).Adj (some ⟨i, x⟩) none ↔ (G i).Adj x.1 (base i) := Iff.rfl

@[simp] theorem multiWedge_adj_some_some (G : ∀ i, SimpleGraph (V i)) (base : ∀ i, V i) (i j : ι)
    (x : {x : V i // x ≠ base i}) (y : {y : V j // y ≠ base j}) :
    (multiWedge G base).Adj (some ⟨i, x⟩) (some ⟨j, y⟩) ↔ ∃ h : i = j, (G j).Adj (h ▸ x.1) y.1 :=
  Iff.rfl

/-- Canonical vertex inclusion `V i → PointedWedgeVertex base` sending `base i` to `none`. -/
@[expose]
def multiWedgeVertexMap (base : ∀ i, V i) (i : ι) [DecidableEq (V i)] (x : V i) :
    PointedWedgeVertex base := if hx : x = base i then none else some ⟨i, ⟨x, hx⟩⟩

theorem multiWedgeVertexMap_def (base : ∀ i, V i) (i : ι) [DecidableEq (V i)] (x : V i) :
    multiWedgeVertexMap base i x = if hx : x = base i then none else some ⟨i, ⟨x, hx⟩⟩ := rfl

@[simp] theorem multiWedgeVertexMap_base (base : ∀ i, V i) (i : ι) [DecidableEq (V i)] :
    multiWedgeVertexMap base i (base i) = none := dite_eq_left rfl

@[simp] theorem multiWedgeVertexMap_of_ne (base : ∀ i, V i) (i : ι) [DecidableEq (V i)]
    {x : V i} (hx : x ≠ base i) :
    multiWedgeVertexMap base i x = some ⟨i, ⟨x, hx⟩⟩ := dite_eq_right hx

/-- Injectivity of `PaperLib.SimpleGraph.multiWedgeVertexMap`. -/
theorem multiWedgeVertexMap_injective (base : ∀ i, V i) (i : ι) [DecidableEq (V i)] :
    Function.Injective (multiWedgeVertexMap base i) := by
  intro x y h; by_cases hx : x = base i <;> by_cases hy : y = base i
  · exact hx.trans hy.symm
  · rw [multiWedgeVertexMap_def, dite_eq_left hx, multiWedgeVertexMap_def, dite_eq_right hy] at h
    exact absurd h (Option.some_ne_none _).symm
  · rw [multiWedgeVertexMap_def, dite_eq_right hx, multiWedgeVertexMap_def, dite_eq_left hy] at h
    exact absurd h (Option.some_ne_none _)
  · rw [multiWedgeVertexMap_def, dite_eq_right hx, multiWedgeVertexMap_def, dite_eq_right hy] at h
    injection h with hs; exact congrArg Subtype.val (eq_of_heq (Sigma.ext_iff.mp hs).2)

@[simp] theorem multiWedgeVertexMap_inj (base : ∀ i, V i) (i : ι) [DecidableEq (V i)]
    (x y : V i) : multiWedgeVertexMap base i x = multiWedgeVertexMap base i y ↔ x = y :=
  (multiWedgeVertexMap_injective base i).eq_iff

@[simp] theorem multiWedge_adj_map_map (G : ∀ i, SimpleGraph (V i)) (base : ∀ i, V i) (i : ι)
    [DecidableEq (V i)] (x y : V i) :
    (multiWedge G base).Adj (multiWedgeVertexMap base i x) (multiWedgeVertexMap base i y) ↔
      (G i).Adj x y := by by_cases hx : x = base i <;> by_cases hy : y = base i <;> simp [hx, hy]

/-- Non-base vertices from distinct wedge summands are never adjacent in `multiWedge`. -/
theorem not_multiWedge_adj_map_map_of_ne (G : ∀ i, SimpleGraph (V i)) (base : ∀ i, V i)
    {i j : ι} [DecidableEq (V i)] [DecidableEq (V j)] (hij : i ≠ j)
    {x : V i} {y : V j} (hx : x ≠ base i) (hy : y ≠ base j) :
    ¬(multiWedge G base).Adj (multiWedgeVertexMap base i x) (multiWedgeVertexMap base j y) := by
  simp only [multiWedgeVertexMap_of_ne _ _ hx, multiWedgeVertexMap_of_ne _ _ hy,
    multiWedge_adj_some_some]; rintro ⟨h, _⟩; exact hij h

/-- Canonical graph embedding of `G i` into `multiWedge G base`. -/
@[expose]
def Embedding.multiWedgeIn (G : ∀ i, SimpleGraph (V i)) (base : ∀ i, V i) (i : ι)
    [DecidableEq (V i)] : G i ↪g multiWedge G base where
  toFun := multiWedgeVertexMap base i; inj' := multiWedgeVertexMap_injective base i
  map_rel_iff' := multiWedge_adj_map_map G base i _ _

@[simp] theorem Embedding.multiWedgeIn_apply (G : ∀ i, SimpleGraph (V i)) (base : ∀ i, V i)
    (i : ι) [DecidableEq (V i)] (x : V i) :
    Embedding.multiWedgeIn G base i x = multiWedgeVertexMap base i x := rfl

/-- Monotonicity of `multiWedge` in the component graphs. -/
theorem multiWedge_mono {G H : ∀ i, SimpleGraph (V i)} {base : ∀ i, V i} (hGH : ∀ i, G i ≤ H i) :
    multiWedge G base ≤ multiWedge H base := by
  rintro (_ | ⟨i, x⟩) (_ | ⟨j, y⟩) h
  · exact False.elim h
  · exact hGH j h
  · exact hGH i h
  · obtain ⟨rfl, hadj⟩ := h; exact ⟨rfl, hGH i hadj⟩

/-- `multiWedge` distributes over indexed suprema `⨆`. -/
theorem multiWedge_iSup {κ : Type*} (F : κ → ∀ i, SimpleGraph (V i)) (base : ∀ i, V i) :
    multiWedge (fun i ↦ ⨆ k, F k i) base = ⨆ k, multiWedge (F k) base := by
  ext u w; rw [iSup_adj]; rcases u with _ | ⟨i, x⟩ <;> rcases w with _ | ⟨j, y⟩
  · simp
  · simp [iSup_adj]
  · simp [iSup_adj]
  · simp only [multiWedge_adj_some_some, iSup_adj]
    exact ⟨fun ⟨h, k, hadj⟩ ↦ ⟨k, h, hadj⟩, fun ⟨k, h, hadj⟩ ↦ ⟨h, k, hadj⟩⟩

/-- Binary supremum distribution for `multiWedge`. -/
theorem multiWedge_sup (G H : ∀ i, SimpleGraph (V i)) (base : ∀ i, V i) :
    multiWedge G base ⊔ multiWedge H base = multiWedge (fun i ↦ G i ⊔ H i) base := by
  ext u w; rcases u with _ | ⟨i, x⟩ <;> rcases w with _ | ⟨j, y⟩
  · simp
  · simp
  · simp
  · simp only [sup_adj, multiWedge_adj_some_some]
    exact ⟨by rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> [exact ⟨rfl, Or.inl h⟩; exact ⟨rfl, Or.inr h⟩],
      by rintro ⟨rfl, h | h⟩ <;> [exact Or.inl ⟨rfl, h⟩; exact Or.inr ⟨rfl, h⟩]⟩

/-- If every factor `G i` is connected, then `multiWedge G base` is connected. -/
theorem connected_multiWedge {G : ∀ i, SimpleGraph (V i)} {base : ∀ i, V i}
    (hG : ∀ i, (G i).Connected) : (multiWedge G base).Connected := by
  classical
  refine (connected_iff_exists_forall_reachable _).mpr ⟨none, fun u ↦ ?_⟩
  rcases u with _ | ⟨i, x, hx⟩; · rfl
  simpa [multiWedgeVertexMap_base, multiWedgeVertexMap_of_ne _ _ hx] using
    ((hG i).preconnected (base i) x).map (Embedding.multiWedgeIn G base i).toHom

/-- `multiWedge G base` is connected iff every factor `G i` is connected. -/
theorem connected_multiWedge_iff {G : ∀ i, SimpleGraph (V i)} {base : ∀ i, V i} :
    (multiWedge G base).Connected ↔ ∀ i, (G i).Connected := by
  classical
  refine ⟨fun hconn i ↦ ?_, connected_multiWedge⟩
  let col : PointedWedgeVertex base → V i := fun
    | none => base i | some ⟨j, y⟩ => if h : j = i then h ▸ y.1 else base i
  have : Nonempty (V i) := ⟨base i⟩; refine ⟨fun a b ↦ ?_⟩
  obtain ⟨p⟩ := hconn.preconnected (multiWedgeVertexMap base i a) (multiWedgeVertexMap base i b)
  have hreach : ∀ {u w : PointedWedgeVertex base}, (multiWedge G base).Walk u w →
      (G i).Reachable (col u) (col w) := fun q ↦ by
    induction q with
    | nil => exact Reachable.rfl
    | @cons u w z hadj _ ih =>
      have hstep : (G i).Reachable (col u) (col w) := by
        rcases u with _ | ⟨j₁, x₁⟩ <;> rcases w with _ | ⟨j₂, x₂⟩
        · exact False.elim hadj
        · change (G j₂).Adj (base j₂) x₂.1 at hadj
          by_cases hj : j₂ = i; · subst hj; simpa [col] using hadj.reachable
          simp [col, hj]
        · change (G j₁).Adj x₁.1 (base j₁) at hadj
          by_cases hj : j₁ = i; · subst hj; simpa [col] using hadj.reachable
          simp [col, hj]
        · obtain ⟨rfl, hadj'⟩ := hadj
          by_cases hj : j₁ = i; · subst hj; simpa [col] using hadj'.reachable
          simp [col, hj]
      exact hstep.trans ih
  have hcol : ∀ v : V i, col (multiWedgeVertexMap base i v) = v := fun v ↦ by
    by_cases hv : v = base i; · subst hv; simp [col]
    simp [col, hv]
  simpa [hcol] using hreach p

/-- `multiWedge G base` is acyclic iff every factor `G i` is acyclic. -/
theorem multiWedge_isAcyclic_iff {G : ∀ i, SimpleGraph (V i)} {base : ∀ i, V i} :
    (multiWedge G base).IsAcyclic ↔ ∀ i, (G i).IsAcyclic := by
  classical
  refine ⟨fun h i ↦ h.embedding (Embedding.multiWedgeIn G base i), fun hG ↦ ?_⟩
  rw [isAcyclic_iff_forall_not_isCycle]; intro u c hc
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : Subsingleton (PointedWedgeVertex base) := ⟨fun a b ↦ by
      cases a with
      | none => cases b with | none => rfl | some y => exact hι.elim y.1
      | some x => exact hι.elim x.1⟩
    exact (Walk.adj_snd hc.not_nil).ne (Subsingleton.elim _ _)
  · let S : ι → Set (PointedWedgeVertex base) := fun i ↦ Set.range (Embedding.multiWedgeIn G base i)
    have hw : ∀ i, (none : PointedWedgeVertex base) ∈ S i := fun i ↦ ⟨base i, by simp⟩
    have huniv : ∀ x : PointedWedgeVertex base, ∃ i, x ∈ S i := fun x ↦ by
      cases x with
      | none => exact ⟨Classical.arbitrary ι, hw _⟩
      | some y => rcases y with ⟨i, x, hx⟩; exact ⟨i, ⟨x, by simp [hx]⟩⟩
    have hadj : ∀ i {x y : PointedWedgeVertex base}, x ≠ none → y ≠ none → x ∈ S i →
        (multiWedge G base).Adj x y → y ∈ S i := by
      intro i x y hxn hyn hx hxy
      rcases x with _ | ⟨j₁, x₁, _⟩; · exact (hxn rfl).elim
      rcases y with _ | ⟨j₂, y₂, hy₂⟩; · exact (hyn rfl).elim
      obtain ⟨x', hx'⟩ := hx
      have hij : j₁ = i := by
        by_cases hx'0 : x' = base i; · simp [hx'0] at hx'
        simp only [Embedding.multiWedgeIn_apply, multiWedgeVertexMap_of_ne _ _ hx'0,
          Option.some.injEq] at hx'
        exact (Sigma.ext_iff.mp hx').1.symm
      subst hij; obtain ⟨rfl, _⟩ := hxy; exact ⟨y₂, by simp [hy₂]⟩
    obtain ⟨_, _, i, hc', hmem⟩ := exists_isCycle_support_subset_of_cover none S hw huniv hadj hc
    exact not_isCycle_of_support_subset_range (hG i) (Embedding.multiWedgeIn G base i) hc' hmem

/-- `multiWedge G base` is a tree iff every factor `G i` is a tree. -/
theorem multiWedge_isTree_iff {G : ∀ i, SimpleGraph (V i)} {base : ∀ i, V i} :
    (multiWedge G base).IsTree ↔ ∀ i, (G i).IsTree := by
  simp only [isTree_iff, connected_multiWedge_iff, multiWedge_isAcyclic_iff, forall_and]

/-- `PointedWedgeVertex base` is finite when `ι` and every `V i` are finite. -/
instance finite_pointedWedgeVertex [Finite ι] [∀ i, Finite (V i)] (base : ∀ i, V i) :
    Finite (PointedWedgeVertex base) := inferInstance

/-- `PointedWedgeVertex base` has decidable equality when `ι` and every `V i` do. -/
instance decidableEqPointedWedgeVertex [DecidableEq ι] [∀ i, DecidableEq (V i)] (base : ∀ i, V i) :
    DecidableEq (PointedWedgeVertex base) := inferInstance

/-- **Iterated wedge arboricity formula**:
`reducedArboricity (multiWedge G base) = Finset.univ.sup fun i ↦ reducedArboricity (G i)`. -/
theorem reducedArboricity_multiWedge [Fintype ι] [∀ i, Finite (V i)]
    (G : ∀ i, SimpleGraph (V i)) (base : ∀ i, V i) :
    reducedArboricity (multiWedge G base) = Finset.univ.sup fun i ↦ reducedArboricity (G i) := by
  classical
  refine le_antisymm ?_ ?_
  · set m := Finset.univ.sup fun i ↦ reducedArboricity (G i)
    have hpart : ∀ i : ι, ∃ F : Fin (m + 1) → SimpleGraph (V i),
        (∀ k, (F k).IsAcyclic) ∧ (∀ k, F k ≤ G i) ∧ (⨆ k, F k = G i) := fun i ↦ by
      obtain ⟨F, h1, h2, h3, _⟩ := reducedArboricity_le_iff.mp
        (Finset.le_sup (f := fun j ↦ reducedArboricity (G j)) (Finset.mem_univ i))
      exact ⟨F, h1, h2, h3⟩
    choose F hF_acyc hF_le hF_sup using hpart
    refine reducedArboricity_le_of_cover (fun k ↦ multiWedge (fun i ↦ F i k) base)
      (fun k ↦ multiWedge_isAcyclic_iff.mpr fun i ↦ hF_acyc i k)
      (fun k ↦ multiWedge_mono fun i ↦ hF_le i k) ?_
    rw [← multiWedge_iSup (fun k i ↦ F i k) base]; congr 1; funext i; exact hF_sup i
  · exact Finset.sup_le fun i _ ↦
      reducedArboricity_le_of_isContained (Embedding.multiWedgeIn G base i).toCopy.isContained
end MultiWedge
section SeqWedge
universe u
/-- Dependent carrier and root pair used to construct `seqWedgeVertex` and `seqWedgeRoot`. -/
@[expose]
def seqWedgeData : ∀ {m : ℕ} {V : Fin (m + 1) → Type u}, (∀ i, V i) → Σ T : Type u, T
  | 0, V, base => ⟨V 0, base 0⟩
  | _ + 1, _, base =>
    let prev := seqWedgeData (fun i ↦ base i.castSucc)
    ⟨WedgeVertex prev.2 (base (Fin.last _)), wedgeCenter prev.2 (base (Fin.last _))⟩

/-- Vertex type of the sequential binary iterated wedge of `V 0, ..., V m`. -/
abbrev seqWedgeVertex {m : ℕ} {V : Fin (m + 1) → Type u} (base : ∀ i, V i) : Type u :=
  (seqWedgeData base).1

/-- Distinguished root vertex of `seqWedgeVertex base`. -/
abbrev seqWedgeRoot {m : ℕ} {V : Fin (m + 1) → Type u} (base : ∀ i, V i) : seqWedgeVertex base :=
  (seqWedgeData base).2

/-- Sequential binary iterated wedge of graphs `G : ∀ i : Fin (m + 1), SimpleGraph (V i)`. -/
@[expose]
def seqWedge : ∀ {m : ℕ} {V : Fin (m + 1) → Type u},
    (∀ i, SimpleGraph (V i)) → ∀ (base : ∀ i, V i), SimpleGraph (seqWedgeVertex base)
  | 0, _, G, _ => G 0
  | _ + 1, _, G, base => wedge (seqWedge (fun i ↦ G i.castSucc) (fun i ↦ base i.castSucc))
      (G (Fin.last _)) (seqWedgeRoot (fun i ↦ base i.castSucc)) (base (Fin.last _))

/-- `seqWedgeVertex base` is finite whenever each factor `V i` is finite. -/
instance finite_seqWedgeVertex :
    ∀ {m : ℕ} {V : Fin (m + 1) → Type u} [∀ i, Finite (V i)] (base : ∀ i, V i),
      Finite (seqWedgeVertex base)
  | 0, V, _, _ => inferInstanceAs (Finite (V 0))
  | _ + 1, _, _, base => by
    have := finite_seqWedgeVertex (fun i ↦ base i.castSucc); exact finite_wedgeVertex _ _

/-- `seqWedgeVertex base` has decidable equality whenever each factor `V i` does. -/
instance decidableEqSeqWedgeVertex :
    ∀ {m : ℕ} {V : Fin (m + 1) → Type u} [∀ i, DecidableEq (V i)] (base : ∀ i, V i),
      DecidableEq (seqWedgeVertex base)
  | 0, V, _, _ => inferInstanceAs (DecidableEq (V 0))
  | _ + 1, _, _, base => by
    have := decidableEqSeqWedgeVertex (fun i ↦ base i.castSucc); exact decidableEqWedgeVertex _ _

/-- Canonical graph embedding of `G i` into `seqWedge G base`. -/
@[expose]
def Embedding.seqWedgeIn :
    ∀ {m : ℕ} {V : Fin (m + 1) → Type u} (G : ∀ i, SimpleGraph (V i)) (base : ∀ i, V i)
      (i : Fin (m + 1)), G i ↪g seqWedge G base
  | 0, _, _, _, ⟨0, _⟩ => RelEmbedding.refl _ | 0, _, _, _, ⟨_ + 1, hk⟩ => absurd hk (by omega)
  | n + 1, _, G, base, i => Fin.lastCases
      (motive := fun j ↦ G j ↪g (wedge (seqWedge (fun k ↦ G k.castSucc) (fun k ↦ base k.castSucc))
        (G (Fin.last (n + 1))) (seqWedgeRoot (fun k ↦ base k.castSucc)) (base (Fin.last (n + 1)))))
      (Embedding.wedgeInr _ _ _ _) (fun j ↦ (Embedding.seqWedgeIn (fun k ↦ G k.castSucc)
        (fun k ↦ base k.castSucc) j).trans (Embedding.wedgeInl _ _ _ _)) i

@[simp] theorem Embedding.seqWedgeIn_base :
    ∀ {m : ℕ} {V : Fin (m + 1) → Type u} (G : ∀ i, SimpleGraph (V i)) (base : ∀ i, V i)
      (i : Fin (m + 1)), Embedding.seqWedgeIn G base i (base i) = seqWedgeRoot base
  | 0, _, _, _, ⟨0, _⟩ => rfl | 0, _, _, _, ⟨_ + 1, hk⟩ => absurd hk (by omega)
  | _ + 1, _, G, base, i => by
    refine Fin.lastCases (motive := fun j ↦
        Embedding.seqWedgeIn G base j (base j) = seqWedgeRoot base) ?_ ?_ i
    · dsimp only [Embedding.seqWedgeIn]; rw [Fin.lastCases_last]
      exact (wedgeInl_base_eq_wedgeInr_base _ _).symm
    · intro j; dsimp only [Embedding.seqWedgeIn]; rw [Fin.lastCases_castSucc]
      exact congrArg (PaperLib.SimpleGraph.wedgeInl _ _) (Embedding.seqWedgeIn_base _ _ j)

private noncomputable def multiWedgeSnocIso {m : ℕ} {V : Fin (m + 2) → Type u}
    (G : ∀ i, SimpleGraph (V i)) (base : ∀ i, V i) :
    wedge (multiWedge (fun i : Fin (m + 1) ↦ G i.castSucc) (fun i ↦ base i.castSucc))
        (G (Fin.last (m + 1))) none (base (Fin.last (m + 1))) ≃g multiWedge G base := by
  classical
  let base' : ∀ i : Fin (m + 1), V i.castSucc := fun i ↦ base i.castSucc
  let G' : ∀ i : Fin (m + 1), SimpleGraph (V i.castSucc) := fun i ↦ G i.castSucc
  let bLast := base (Fin.last (m + 1))
  let toFun : WedgeVertex (none : PointedWedgeVertex base') bLast → PointedWedgeVertex base :=
    wedgeLift (fun | none => none | some ⟨i, x⟩ => some ⟨i.castSucc, x⟩)
      (multiWedgeVertexMap base (Fin.last (m + 1)))
      (multiWedgeVertexMap_base base (Fin.last (m + 1))).symm
  let invFun : PointedWedgeVertex base → WedgeVertex (none : PointedWedgeVertex base') bLast
    | none => wedgeCenter none bLast
    | some ⟨i, y⟩ => Fin.lastCases (motive := fun k ↦
          {x : V k // x ≠ base k} → WedgeVertex (none : PointedWedgeVertex base') bLast)
        (fun y ↦ wedgeInr none bLast y.1) (fun j y ↦ wedgeInl none bLast (some ⟨j, y⟩)) i y
  have htn : toFun (wedgeInl none bLast none) = none := wedgeLift_inl _ _ _ none
  have hts : ∀ (i : Fin (m + 1)) (x : {x : V i.castSucc // x ≠ base' i}),
      toFun (wedgeInl none bLast (some ⟨i, x⟩)) = some ⟨i.castSucc, x⟩ := fun i x ↦ by
    dsimp [toFun]
    exact wedgeLift_inl (v₁ := (none : PointedWedgeVertex base')) (v₂ := bLast) _ _ _ (some ⟨i, x⟩)
  have htr : ∀ y : V (Fin.last (m + 1)),
      toFun (wedgeInr none bLast y) = multiWedgeVertexMap base (Fin.last (m + 1)) y := fun y ↦ by
    dsimp [toFun]; exact wedgeLift_inr _ _ _ y
  have hl : Function.LeftInverse invFun toFun := fun u ↦ by
    rcases wedgeVertex_eq_inl_or_inr u with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rcases a with _ | ⟨i, x⟩
      · rw [htn]; rfl
      · rw [hts]; simp [invFun]
    · rw [htr]; by_cases hb : b = bLast
      · rw [hb, multiWedgeVertexMap_base]; exact wedgeInl_base_eq_wedgeInr_base _ _
      · rw [multiWedgeVertexMap_of_ne _ _ hb]; dsimp [invFun]; simp
  have hr : Function.RightInverse invFun toFun := fun u ↦ by
    rcases u with _ | ⟨i, y⟩; · exact htn
    refine Fin.lastCases (motive := fun k ↦ ∀ z : {x : V k // x ≠ base k},
        toFun (invFun (some ⟨k, z⟩)) = some ⟨k, z⟩)
      (fun z ↦ by simp [invFun, htr, z.2]) (fun j z ↦ by simp [invFun, hts]) i y
  have hinl_inr : ∀ (a₁ : PointedWedgeVertex base') (b₂ : V (Fin.last (m + 1))),
      (multiWedge G base).Adj (toFun (wedgeInl none bLast a₁)) (toFun (wedgeInr none bLast b₂)) ↔
        (wedge (multiWedge G' base') (G (Fin.last (m + 1))) none bLast).Adj
          (wedgeInl none bLast a₁) (wedgeInr none bLast b₂) := fun a₁ b₂ ↦ by
    rcases a₁ with _ | ⟨i₁, x₁⟩
    · rw [wedgeInl_base_eq_wedgeInr_base, wedge_adj_inr_inr, htr, htr, multiWedge_adj_map_map]
    · by_cases hb₂ : b₂ = bLast
      · subst hb₂; rw [← wedgeInl_base_eq_wedgeInr_base, wedge_adj_inl_inl, hts, htn]
        simp [G', base']
      · have h1 := not_wedge_adj_inl_inr (K := multiWedge G' base') (L := G (Fin.last (m + 1)))
          (Option.some_ne_none ⟨i₁, x₁⟩) hb₂
        have h2 : ¬(multiWedge G base).Adj (some ⟨i₁.castSucc, x₁⟩)
            (multiWedgeVertexMap base (Fin.last (m + 1)) b₂) := by
          rw [multiWedgeVertexMap_of_ne _ _ hb₂, multiWedge_adj_some_some]
          rintro ⟨h, _⟩; exact Fin.castSucc_ne_last i₁ h
        rw [hts, htr]; simp [h1, h2]
  refine ⟨⟨toFun, invFun, hl, hr⟩, fun {u w} ↦ ?_⟩
  change (multiWedge G base).Adj (toFun u) (toFun w) ↔ _
  rcases wedgeVertex_eq_inl_or_inr u with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
  rcases wedgeVertex_eq_inl_or_inr w with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
  · rw [wedge_adj_inl_inl]; rcases a₁ with _ | ⟨i₁, x₁⟩ <;> rcases a₂ with _ | ⟨i₂, x₂⟩
    · rw [htn]; simp
    · rw [htn, hts]; simp
    · rw [hts, htn]; simp
    · rw [hts]; simp only [multiWedge_adj_some_some]
      refine ⟨fun ⟨h, hadj⟩ ↦ ?_, fun ⟨h, hadj⟩ ↦ ?_⟩
      · obtain rfl : i₁ = i₂ := Fin.castSucc_inj.mp h; exact ⟨rfl, hadj⟩
      · obtain rfl := h; exact ⟨rfl, hadj⟩
  · exact hinl_inr a₁ b₂
  · rw [adj_comm, adj_comm (G := wedge (multiWedge G' base') (G (Fin.last (m + 1))) none bLast)]
    exact hinl_inr a₂ b₁
  · rw [wedge_adj_inr_inr, htr, htr, multiWedge_adj_map_map]

private lemma multiWedgeSnocIso_center {m : ℕ} {V : Fin (m + 2) → Type u}
    (G : ∀ i, SimpleGraph (V i)) (base : ∀ i, V i) :
    multiWedgeSnocIso G base (wedgeInl none (base (Fin.last (m + 1))) none) = none := by
  dsimp [multiWedgeSnocIso]; exact wedgeLift_inl _ _ _ none

private def wedgeIsoOfLeftEq {V₁ V₂ : Type*} {K : SimpleGraph V₁} {L : SimpleGraph V₂}
    {x x' : V₁} (hx : x = x') (v₂ : V₂) : wedge K L x v₂ ≃g wedge K L x' v₂ :=
  hx ▸ _root_.SimpleGraph.Iso.refl

private lemma wedgeIsoOfLeftEq_inl {V₁ V₂ : Type*} {K : SimpleGraph V₁} {L : SimpleGraph V₂}
    {x x' : V₁} (hx : x = x') (v₂ : V₂) (a : V₁) :
    wedgeIsoOfLeftEq (K := K) (L := L) hx v₂ (wedgeInl x v₂ a) = wedgeInl x' v₂ a := by
  subst hx; rfl

private noncomputable def seqWedgeIsoMultiWedgeAux :
    ∀ {m : ℕ} {V : Fin (m + 1) → Type u} (G : ∀ i, SimpleGraph (V i)) (base : ∀ i, V i),
      { e : seqWedge G base ≃g multiWedge G base // e (seqWedgeRoot base) = none }
  | 0, V, G, base => by
    classical
    let toFun : V 0 → PointedWedgeVertex base := multiWedgeVertexMap base 0
    let invFun : PointedWedgeVertex base → V 0 | none => base 0 | some ⟨i, x⟩ => Fin.eq_zero i ▸ x.1
    let e0 : G 0 ≃g multiWedge G base :=
      ⟨⟨toFun, invFun, fun a ↦ by
          by_cases ha : a = base 0; · dsimp [toFun]; rw [ha, multiWedgeVertexMap_base]
          dsimp [toFun]; rw [multiWedgeVertexMap_of_ne _ _ ha],
        fun u ↦ by
          rcases u with _ | ⟨i, x⟩; · simp [toFun, invFun]
          have hi : i = 0 := Fin.eq_zero i; subst hi; simp [toFun, invFun, x.2]⟩,
        fun {a b} ↦ multiWedge_adj_map_map G base 0 a b⟩
    exact ⟨e0, multiWedgeVertexMap_base base 0⟩
  | m + 1, _, G, base => by
    obtain ⟨e, he⟩ := seqWedgeIsoMultiWedgeAux (fun i : Fin (m + 1) ↦ G i.castSucc)
      (fun i ↦ base i.castSucc)
    let iso1 : seqWedge G base ≃g
        wedge (multiWedge (fun i : Fin (m + 1) ↦ G i.castSucc) (fun i ↦ base i.castSucc))
          (G (Fin.last (m + 1))) (e (seqWedgeRoot (fun i ↦ base i.castSucc)))
          (base (Fin.last (m + 1))) := Iso.wedgeCongr e _root_.SimpleGraph.Iso.refl _ _
    let iso2 := wedgeIsoOfLeftEq
      (K := multiWedge (fun i : Fin (m + 1) ↦ G i.castSucc) (fun i ↦ base i.castSucc))
      (L := G (Fin.last (m + 1))) he (base (Fin.last (m + 1)))
    refine ⟨iso1.trans (iso2.trans (multiWedgeSnocIso G base)), ?_⟩
    change (multiWedgeSnocIso G base) (iso2 (iso1 (wedgeCenter _ _))) = none
    rw [wedgeCenter_def, show iso1 (wedgeInl _ _ _) =
      wedgeInl (e (seqWedgeRoot (fun i ↦ base i.castSucc))) (base (Fin.last (m + 1)))
        (e (seqWedgeRoot (fun i ↦ base i.castSucc))) from Iso.wedgeCongr_inl _ _ _ _ _,
      wedgeIsoOfLeftEq_inl, he]
    exact multiWedgeSnocIso_center G base

/-- Canonical graph isomorphism between `seqWedge G base` and `multiWedge G base`. -/
noncomputable def seqWedgeIsoMultiWedge {m : ℕ} {V : Fin (m + 1) → Type u}
    (G : ∀ i, SimpleGraph (V i)) (base : ∀ i, V i) : seqWedge G base ≃g multiWedge G base :=
  (seqWedgeIsoMultiWedgeAux G base).1
end SeqWedge
section SeqWedgeProps
universe u
/-- A sequential binary iterated wedge is connected iff all factors are connected. -/
theorem connected_seqWedge {m : ℕ} {V : Fin (m + 1) → Type u} {G : ∀ i, SimpleGraph (V i)}
    {base : ∀ i, V i} (hG : ∀ i, (G i).Connected) : (seqWedge G base).Connected :=
  (seqWedgeIsoMultiWedge G base).connected_iff.mpr (connected_multiWedge hG)

/-- **Sequential iterated wedge arboricity formula**:
`reducedArboricity (seqWedge G base) = Finset.univ.sup fun i ↦ reducedArboricity (G i)`. -/
theorem reducedArboricity_seqWedge {m : ℕ} {V : Fin (m + 1) → Type u} [∀ i, Finite (V i)]
    (G : ∀ i, SimpleGraph (V i)) (base : ∀ i, V i) :
    reducedArboricity (seqWedge G base) = Finset.univ.sup fun i ↦ reducedArboricity (G i) :=
  (Iso.reducedArboricity_eq (seqWedgeIsoMultiWedge G base)).trans
    (reducedArboricity_multiWedge G base)
end SeqWedgeProps
section Bouquet
/-- A bouquet of `r` cycles of lengths `n 0, ..., n (r - 1)` wedged at vertex `0`. -/
@[expose]
def bouquet {r : ℕ} (n : Fin r → ℕ) [∀ i, NeZero (n i)] :
    SimpleGraph (PointedWedgeVertex (fun i : Fin r ↦ (0 : Fin (n i)))) :=
  multiWedge (fun i ↦ cycleGraph (n i)) (fun _ ↦ 0)

theorem bouquet_def {r : ℕ} (n : Fin r → ℕ) [∀ i, NeZero (n i)] :
    bouquet n = multiWedge (fun i ↦ cycleGraph (n i)) (fun _ ↦ 0) := rfl

/-- Every bouquet of cycles is connected. -/
theorem connected_bouquet {r : ℕ} (n : Fin r → ℕ) [∀ i, NeZero (n i)] : (bouquet n).Connected := by
  rw [bouquet_def]; refine connected_multiWedge fun i ↦ ?_
  have := NeZero.pos (n i); obtain ⟨m, hm⟩ : ∃ m, n i = m + 1 := ⟨n i - 1, by omega⟩
  rw [hm]; exact connected_cycleGraph_add_one

/-- For `1 ≤ r` and `∀ i, 3 ≤ n i`, a bouquet of cycles has reduced arboricity `1`. -/
theorem reducedArboricity_bouquet {r : ℕ} (hr : 1 ≤ r) (n : Fin r → ℕ) [∀ i, NeZero (n i)]
    (hn : ∀ i, 3 ≤ n i) : reducedArboricity (bouquet n) = 1 := by
  rw [bouquet_def, reducedArboricity_multiWedge]
  have hsup : ∀ i ∈ (Finset.univ : Finset (Fin r)), reducedArboricity (cycleGraph (n i)) = 1 :=
    fun i _ ↦ reducedArboricity_cycleGraph_of_three_le (hn i)
  refine le_antisymm (Finset.sup_le fun i hi ↦ (hsup i hi).le) ?_
  let i₀ : Fin r := ⟨0, hr⟩; have hi₀ : i₀ ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ i₀
  exact (hsup i₀ hi₀).symm.le.trans
    (Finset.le_sup (f := fun i ↦ reducedArboricity (cycleGraph (n i))) hi₀)

private lemma isTree_cycleGraph_deleteEdges_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n) :
    ((cycleGraph n).deleteEdges {s(u, u + 1)}).IsTree := by
  let G := (cycleGraph n).deleteEdges {s(u, u + 1)}
  have hreach_nat : ∀ (k : ℕ) (hk : k < n), G.Reachable (u + 1) (u + 1 + ⟨k, hk⟩) := by
    intro k hk; induction k with
    | zero => exact (show (u + 1 + ⟨0, hk⟩ : Fin n) = u + 1 from add_zero _).symm ▸ Reachable.rfl
    | succ k ih =>
      have hk' : k < n := by omega
      refine (ih hk').trans (Adj.reachable ?_); let x : Fin n := u + 1 + ⟨k, hk'⟩
      have hx_succ : u + 1 + ⟨k + 1, hk⟩ = x + 1 := by
        rw [show (⟨k + 1, hk⟩ : Fin n) = ⟨k, hk'⟩ + 1 from Fin.ext (by
          simp [Fin.val_add, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : 1 < n)])]
        exact (add_assoc (u + 1) ⟨k, hk'⟩ 1).symm
      rw [hx_succ, deleteEdges_adj]; refine ⟨TauCeti.cycleGraph_adj_add_one hn x, fun hmem ↦ ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem; rcases hmem with ⟨hx1, _⟩ | ⟨hx1, hx2⟩
      · have h1k := add_left_cancel (a := u) (by simpa [x, add_assoc] using hx1)
        have h1val : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
        have hval := congrArg Fin.val h1k; simp only [Fin.val_add, h1val, Fin.val_zero] at hval
        rw [Nat.mod_eq_of_lt (by omega : 1 + k < n)] at hval; omega
      · obtain rfl : k = 0 := congrArg Fin.val (by simpa [x] using hx1 : (⟨k, hk'⟩ : Fin n) = 0)
        have h11 : (1 : Fin n) + 1 = 2 := Fin.ext (by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
            Nat.mod_eq_of_lt (by omega : 2 < n)])
        have hx0 : x + 1 = u + 2 := by rw [show x = u + 1 + 0 from rfl, add_zero, add_assoc, h11]
        have h2 := congrArg Fin.val (add_left_cancel (a := u) (by simpa [hx0] using hx2))
        have h2val : (2 : Fin n).val = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < n)]
        rw [h2val, Fin.val_zero] at h2; omega
  refine ⟨⟨fun a b ↦ ?_⟩,
    isAcyclic_cycleGraph_deleteEdges_singleton hn (TauCeti.cycleGraph_adj_add_one hn u)⟩
  have ha : G.Reachable (u + 1) a := by
    simpa [add_sub_cancel] using hreach_nat (a - (u + 1)).val (a - (u + 1)).isLt
  have hb : G.Reachable (u + 1) b := by
    simpa [add_sub_cancel] using hreach_nat (b - (u + 1)).val (b - (u + 1)).isLt
  exact ha.symm.trans hb

/-- First explicit spanning tree of `bouquet n`, deleting `s(0, Fin.last _)` in each cycle. -/
@[expose]
def bouquetSpanningTreeLeft {r : ℕ} (n : Fin r → ℕ) [∀ i, NeZero (n i)] :
    SimpleGraph (PointedWedgeVertex (fun i : Fin r ↦ (0 : Fin (n i)))) :=
  multiWedge (fun i ↦ (cycleGraph (n i)).deleteEdges
    {s(0, Fin.cast (Nat.succ_pred_eq_of_pos (NeZero.pos (n i))) (Fin.last (n i - 1)))}) (fun _ ↦ 0)

/-- Second explicit spanning tree of `bouquet n`, deleting `s(0, 1)` in each cycle. -/
@[expose]
def bouquetSpanningTreeRight {r : ℕ} (n : Fin r → ℕ) [∀ i, NeZero (n i)] :
    SimpleGraph (PointedWedgeVertex (fun i : Fin r ↦ (0 : Fin (n i)))) :=
  multiWedge (fun i ↦ (cycleGraph (n i)).deleteEdges {s(0, 1)}) (fun _ ↦ 0)

theorem bouquetSpanningTreeLeft_def {r : ℕ} (n : Fin r → ℕ) [∀ i, NeZero (n i)] :
    bouquetSpanningTreeLeft n = multiWedge (fun i ↦ (cycleGraph (n i)).deleteEdges
      {s(0, Fin.cast (Nat.succ_pred_eq_of_pos (NeZero.pos (n i))) (Fin.last (n i - 1)))})
      (fun _ ↦ 0) := rfl

theorem bouquetSpanningTreeRight_def {r : ℕ} (n : Fin r → ℕ) [∀ i, NeZero (n i)] :
    bouquetSpanningTreeRight n = multiWedge (fun i ↦ (cycleGraph (n i)).deleteEdges {s(0, 1)})
      (fun _ ↦ 0) := rfl

private lemma fin_cast_last_eq_neg_one {m : ℕ} [NeZero m] :
    Fin.cast (Nat.succ_pred_eq_of_pos (NeZero.pos m)) (Fin.last (m - 1)) = (-1 : Fin m) := by
  ext; rw [Fin.val_cast, Fin.val_last, Fin.val_neg']
  rcases Nat.eq_or_lt_of_le (NeZero.pos m) with hm | hm <;>
    [simp [← hm]; simp [Nat.mod_eq_of_lt (by omega : 1 < m)]]

/-- When `∀ i, 3 ≤ n i`, `bouquetSpanningTreeLeft n` is a spanning tree of `bouquet n`. -/
theorem isTree_bouquetSpanningTreeLeft {r : ℕ} (n : Fin r → ℕ) [∀ i, NeZero (n i)]
    (hn : ∀ i, 3 ≤ n i) : (bouquetSpanningTreeLeft n).IsTree := by
  rw [bouquetSpanningTreeLeft_def, multiWedge_isTree_iff]; intro i
  rw [fin_cast_last_eq_neg_one, Sym2.eq_swap]
  simpa using isTree_cycleGraph_deleteEdges_add_one (hn i) (-1 : Fin (n i))

/-- When `∀ i, 3 ≤ n i`, `bouquetSpanningTreeRight n` is a spanning tree of `bouquet n`. -/
theorem isTree_bouquetSpanningTreeRight {r : ℕ} (n : Fin r → ℕ) [∀ i, NeZero (n i)]
    (hn : ∀ i, 3 ≤ n i) : (bouquetSpanningTreeRight n).IsTree := by
  rw [bouquetSpanningTreeRight_def, multiWedge_isTree_iff]; intro i
  simpa using isTree_cycleGraph_deleteEdges_add_one (hn i) (0 : Fin (n i))

/-- `bouquetSpanningTreeLeft n` is a spanning subgraph of `bouquet n`. -/
theorem bouquetSpanningTreeLeft_le_bouquet {r : ℕ} (n : Fin r → ℕ) [∀ i, NeZero (n i)] :
    bouquetSpanningTreeLeft n ≤ bouquet n := multiWedge_mono fun _ ↦ deleteEdges_le _

/-- `bouquetSpanningTreeRight n` is a spanning subgraph of `bouquet n`. -/
theorem bouquetSpanningTreeRight_le_bouquet {r : ℕ} (n : Fin r → ℕ) [∀ i, NeZero (n i)] :
    bouquetSpanningTreeRight n ≤ bouquet n := multiWedge_mono fun _ ↦ deleteEdges_le _

/-- When `∀ i, 3 ≤ n i`, the two explicit spanning trees cover `bouquet n`. -/
theorem bouquetSpanningTreeLeft_sup_right_eq_bouquet {r : ℕ} (n : Fin r → ℕ)
    [∀ i, NeZero (n i)] (hn : ∀ i, 3 ≤ n i) :
    bouquetSpanningTreeLeft n ⊔ bouquetSpanningTreeRight n = bouquet n := by
  rw [bouquetSpanningTreeLeft_def, bouquetSpanningTreeRight_def, bouquet_def, multiWedge_sup]
  congr 1; funext i; ext u w; rw [sup_adj, deleteEdges_adj, deleteEdges_adj]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hadj ↦ ?_⟩
  by_cases heq : s(u, w) = s(0, (1 : Fin (n i)))
  · refine Or.inl ⟨hadj, fun hmem ↦ ?_⟩
    rw [Set.mem_singleton_iff, fin_cast_last_eq_neg_one] at hmem
    have hpair : s((0 : Fin (n i)), 1) = s(0, -1) := heq.symm.trans hmem; rw [Sym2.eq_iff] at hpair
    have hv1 : (1 : Fin (n i)).val = 1 := by
      have hlt : 1 < n i := by have := hn i; omega
      simp [Nat.mod_eq_of_lt hlt]
    have hvm : (-1 : Fin (n i)).val = n i - 1 := by
      have := congrArg Fin.val (fin_cast_last_eq_neg_one (m := n i))
      rw [Fin.val_cast, Fin.val_last] at this; exact this.symm
    rcases hpair with ⟨_, h⟩ | ⟨h1, _⟩
    · have := congrArg Fin.val h; have := hn i; omega
    · have := congrArg Fin.val h1; rw [Fin.val_zero] at this; have := hn i; omega
  · exact Or.inr ⟨hadj, by simpa using heq⟩
end Bouquet
/-! ### 3. Concrete `[Nontrivial]` Witnesses -/
section Witnesses
/-- Concrete dense wedge witness: `wedge (completeGraph (Fin 4)) (completeGraph (Fin 5)) 0 0`
has reduced arboricity `2`. -/
theorem reducedArboricity_completeGraph_four_wedge_five :
    reducedArboricity (wedge (completeGraph (Fin 4)) (completeGraph (Fin 5)) 0 0) = 2 := by
  rw [reducedArboricity_wedge, reducedArboricity_completeGraph_four,
    reducedArboricity_completeGraph_five]; decide

/-- Concrete bouquet witness: for `n := ![3, 4, 5, 6]`, `reducedArboricity (bouquet n) = 1`. -/
theorem reducedArboricity_bouquet_three_four_five_six :
    let n : Fin 4 → ℕ := ![3, 4, 5, 6]
    let _ : ∀ i, NeZero (n i) := fun i ↦ ⟨by fin_cases i <;> decide⟩
    reducedArboricity (bouquet n) = 1 := by
  intro n _; exact reducedArboricity_bouquet (by decide) n (fun i ↦ by fin_cases i <;> decide)
end Witnesses
end PaperLib.SimpleGraph
