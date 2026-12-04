module

public import PaperLib.Combinatorics.Digraph.SubdigraphCount
public import PaperLib.Combinatorics.Digraph.Subgraph

/-!
# Subdigraph Pushforwards, Copy–Subgraph Correspondence, and Copy-Count Formulas

This module extends `Digraph.Subgraph` (`PaperLib/Combinatorics/Digraph/Subgraph.lean`) and
`Digraph.subdigraphCount` / `Digraph.ismCount`
(`PaperLib/Combinatorics/Digraph/SubdigraphCount.lean`) with:

1. **Subgraph pushforwards and top isomorphism**: `Digraph.Subgraph.topIso`,
   `Digraph.Subgraph.map`, functoriality (`map_id`, `map_comp`, `map_iso_top`,
   `map_toCopy_top`), and injectivity under injective homomorphisms
   (`map_injective_of_injective`).
2. **Copy–subgraph pushforward correspondence**: `Digraph.Copy.isoSubgraphMap`,
   `Digraph.Copy.toSubgraph_eq_map_top`, and `Digraph.Copy.range_toSubgraph`.
3. **Copy-count transport, bounds, monotonicity, and isolated vertices**:
   `Digraph.copyEquivOfIso`, freeness and containment characterizations
   (`ismCount_eq_zero_iff_isFree`, `ismCount_pos_iff_containsCopy`,
   `subdigraphCount_eq_zero_iff_isFree`), the upper bound `subdigraphCount_le_ismCount`,
   self-count `subdigraphCount_self`, monotonicity under copies, spanning inclusions, and induced
   restrictions (`ismCount_le_of_copy`, `subdigraphCount_le_of_copy`, `ismCount_le_of_le`,
   `subdigraphCount_le_of_le`, `ismCount_induce_le`, `subdigraphCount_induce_le`), and invariance
   under adjoining an isolated vertex (`copyAddIsoVertexEquiv`, `ismCount_addIsoVertex`,
   `subdigraphCount_addIsoVertex`).
4. **Exact automorphism and copy-count formulas**: exact formulas for `Digraph.singleArc`,
   directed cycles `Digraph.directedCycle`, and directed `k`-arc paths
   `Digraph.orientedPath k (fun _ ↦ true)`
   (`PaperLib/Combinatorics/Digraph/OrientedPathCycle.lean`), together with finite copy-count
   witnesses on `directedCycle 3`, `orientedPath 2 (fun _ ↦ true)`,
   `orientedPath 1 (fun _ ↦ true)`, and `⊥`.

## Main declarations

- `Digraph.Subgraph.topIso`, `Digraph.Subgraph.topIso_apply`,
  `Digraph.Subgraph.topIso_symm_apply`, `Digraph.Subgraph.map`, `Digraph.Subgraph.map_def`,
  `Digraph.Subgraph.map_verts`, `Digraph.Subgraph.map_adj`, `Digraph.Subgraph.map_id`,
  `Digraph.Subgraph.map_comp`, `Digraph.Subgraph.map_iso_top`,
  `Digraph.Subgraph.map_toCopy_top`, `Digraph.Subgraph.map_injective_of_injective`
- `Digraph.Copy.isoSubgraphMap`, `Digraph.Copy.isoSubgraphMap_apply_coe`,
  `Digraph.Copy.toSubgraph_eq_map_top`, `Digraph.Copy.range_toSubgraph`
- `Digraph.copyEquivOfIso`, `Digraph.copyEquivOfIso_apply`, `Digraph.copyEquivOfIso_symm_apply`,
  `Digraph.ismCount_eq_zero_iff_isFree`, `Digraph.ismCount_pos_iff_containsCopy`,
  `Digraph.subdigraphCount_eq_zero_iff_isFree`, `Digraph.subdigraphCount_le_ismCount`,
  `Digraph.subdigraphCount_self`
- `Digraph.ismCount_le_of_copy`, `Digraph.subdigraphCount_le_of_copy`,
  `Digraph.ismCount_le_of_le`, `Digraph.subdigraphCount_le_of_le`,
  `Digraph.ismCount_induce_le`, `Digraph.subdigraphCount_induce_le`,
  `Digraph.copyAddIsoVertexEquiv`, `Digraph.ismCount_addIsoVertex`,
  `Digraph.subdigraphCount_addIsoVertex`
- `Digraph.autCount_singleArc`, `Digraph.ismCount_singleArc_eq_loopless_arcCount`,
  `Digraph.subdigraphCount_singleArc_eq_loopless_arcCount`,
  `Digraph.ismCount_singleArc_eq_arcCount`, `Digraph.subdigraphCount_singleArc_eq_arcCount`,
  `Digraph.autCount_directedCycle`, `Digraph.ismCount_directedCycle`,
  `Digraph.directedOrientedPath_adj`, `Digraph.autCount_orientedPath_true`,
  `Digraph.subdigraphCount_orientedPath_true`, `Digraph.orientedPathOneIsoSingleArc`,
  `Digraph.orientedPathOneIsoSingleArc_apply`,
  `Digraph.subdigraphCount_orientedPath_one_eq_loopless_arcCount`,
  `Digraph.subdigraphCount_orientedPath_one_eq_arcCount`
- Finite witnesses: `Digraph.subdigraphCount_directedCycle_three_self`,
  `Digraph.subdigraphCount_orientedPath_two_directedCycle_three`,
  `Digraph.subdigraphCount_orientedPath_one_directedCycle_three`,
  `Digraph.subdigraphCount_directedCycle_three_orientedPath_two`,
  `Digraph.subdigraphCount_orientedPath_two_self`,
  `Digraph.subdigraphCount_orientedPath_one_orientedPath_two`,
  `Digraph.subdigraphCount_orientedPath_bot`
-/

public section

open Finset Function Relation

namespace Digraph

/-! ### Section 1: Subgraph Pushforwards and Top Isomorphism -/

section SubgraphMap
variable {U V W X : Type*} {D : Digraph V}

namespace Subgraph

/-- The canonical digraph isomorphism `(⊤ : D.Subgraph).coe.Iso D`. -/
@[expose]
def topIso : (⊤ : D.Subgraph).coe.Iso D where
  toFun := Subtype.val
  invFun v := ⟨v, Set.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := .rfl

/-- Evaluation of `Digraph.Subgraph.topIso`. -/
theorem topIso_apply (v : (⊤ : D.Subgraph).verts) :
    (topIso (D := D)) v = v.1 := rfl

/-- Evaluation of the inverse of `Digraph.Subgraph.topIso`. -/
theorem topIso_symm_apply (v : V) :
    (topIso (D := D)).symm v = ⟨v, Set.mem_univ v⟩ := rfl

/-- Pushforward of a subdigraph `D' : D.Subgraph` along a digraph homomorphism `φ : D.Hom E`. -/
@[expose]
protected def map {E : Digraph W} (φ : D.Hom E) (D' : D.Subgraph) : E.Subgraph where
  verts := φ '' D'.verts
  Adj x y := ∃ u v, D'.Adj u v ∧ φ u = x ∧ φ v = y
  adj_sub := by rintro _ _ ⟨u, v, huv, rfl, rfl⟩; exact φ.map_rel (D'.adj_sub huv)
  head_vert := by
    rintro _ _ ⟨u, _, huv, rfl, _⟩
    exact Set.mem_image_of_mem _ (D'.head_vert huv)
  tail_vert := by
    rintro _ _ ⟨_, v, huv, _, rfl⟩
    exact Set.mem_image_of_mem _ (D'.tail_vert huv)

/-- Definitional unfolding of `Digraph.Subgraph.map`. -/
lemma map_def {E : Digraph W} (φ : D.Hom E) (D' : D.Subgraph) :
    D'.map φ =
      { verts := φ '' D'.verts
        Adj := fun x y ↦ ∃ u v, D'.Adj u v ∧ φ u = x ∧ φ v = y
        adj_sub := by rintro _ _ ⟨u, v, huv, rfl, rfl⟩; exact φ.map_rel (D'.adj_sub huv)
        head_vert := by
          rintro _ _ ⟨u, _, huv, rfl, _⟩
          exact Set.mem_image_of_mem _ (D'.head_vert huv)
        tail_vert := by
          rintro _ _ ⟨_, v, huv, _, rfl⟩
          exact Set.mem_image_of_mem _ (D'.tail_vert huv) } :=
  rfl

@[simp, grind =] theorem map_verts {E : Digraph W} (φ : D.Hom E) (D' : D.Subgraph) :
    (D'.map φ).verts = φ '' D'.verts := rfl

@[simp, grind =] theorem map_adj {E : Digraph W} (φ : D.Hom E) (D' : D.Subgraph) {x y : W} :
    (D'.map φ).Adj x y ↔ ∃ u v, D'.Adj u v ∧ φ u = x ∧ φ v = y := .rfl

/-- Mapping a subdigraph along the identity homomorphism `RelHom.id D.Adj` fixes it. -/
@[simp] theorem map_id (D' : D.Subgraph) : D'.map (RelHom.id D.Adj) = D' := by
  ext <;> simp

/-- Mapping a subdigraph along a composition of homomorphisms equals iterated mapping. -/
theorem map_comp {E : Digraph W} {F : Digraph X} (D' : D.Subgraph)
    (φ : D.Hom E) (ψ : E.Hom F) : D'.map (ψ.comp φ) = (D'.map φ).map ψ := by
  ext x y
  · simp [Set.image_image]
  · simp only [map_adj, RelHom.comp_apply]
    refine ⟨fun ⟨u, v, huv, hx, hy⟩ ↦ ⟨φ u, φ v, ⟨u, v, huv, rfl, rfl⟩, hx, hy⟩, ?_⟩
    rintro ⟨_, _, ⟨u, v, huv, rfl, rfl⟩, hx, hy⟩
    exact ⟨u, v, huv, hx, hy⟩

/-- Pushing `⊤ : D.Subgraph` forward along a digraph isomorphism `e : D.Iso E` yields `⊤`. -/
@[simp] theorem map_iso_top {E : Digraph W} (e : D.Iso E) :
    (⊤ : D.Subgraph).map e.toRelEmbedding.toRelHom = ⊤ := by
  ext x y
  · simp only [map_verts, top_verts, Set.image_univ]
    exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ e.surjective x⟩
  · simp only [map_adj, top_adj, RelEmbedding.coe_toRelHom, RelIso.coe_toRelEmbedding]
    refine ⟨fun ⟨u, v, huv, hx, hy⟩ ↦ ?_, fun hxy ↦ ?_⟩
    · subst hx; subst hy; exact e.map_rel_iff.mpr huv
    · refine ⟨e.symm x, e.symm y, e.map_rel_iff.mp ?_, e.apply_symm_apply x,
        e.apply_symm_apply y⟩
      simpa only [e.apply_symm_apply] using hxy

/-- Pushing `⊤ : D'.coe.Subgraph` forward along `D'.toCopy.toHom` recovers `D'`. -/
@[simp] theorem map_toCopy_top (D' : D.Subgraph) :
    (⊤ : D'.coe.Subgraph).map D'.toCopy.toHom = D' := by
  ext x y
  · simp only [map_verts, top_verts, Set.image_univ, Copy.coe_toHom]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  · simp only [map_adj, top_adj, coe_adj, Copy.coe_toHom, toCopy_apply]
    refine ⟨fun ⟨u, v, huv, hx, hy⟩ ↦ ?_, fun hxy ↦ ?_⟩
    · subst hx; subst hy; exact huv
    · exact ⟨⟨x, D'.head_vert hxy⟩, ⟨y, D'.tail_vert hxy⟩, hxy, rfl, rfl⟩

/-- Mapping subdigraphs along an injective homomorphism `φ : D.Hom E` is injective. -/
theorem map_injective_of_injective {E : Digraph W} {φ : D.Hom E} (hφ : Injective φ) :
    Injective (Subgraph.map φ) := by
  intro D₁ D₂ h
  ext x y
  · exact Set.ext_iff.mp (Set.image_injective.mpr hφ (congrArg verts h)) x
  · have hadj : (D₁.map φ).Adj (φ x) (φ y) ↔ (D₂.map φ).Adj (φ x) (φ y) :=
      (congrArg (fun E' : E.Subgraph ↦ E'.Adj (φ x) (φ y)) h).to_iff
    simp only [map_adj] at hadj
    refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
    · rcases hadj.mp ⟨x, y, hxy, rfl, rfl⟩ with ⟨u, v, huv, hu, hv⟩
      exact hφ hu ▸ hφ hv ▸ huv
    · rcases hadj.mpr ⟨x, y, hxy, rfl, rfl⟩ with ⟨u, v, huv, hu, hv⟩
      exact hφ hu ▸ hφ hv ▸ huv

end Subgraph
end SubgraphMap

/-! ### Section 2: Copy–Subgraph Pushforward Correspondence -/

section CopySubgraphMap
variable {U V : Type*} {G : Digraph U} {H : Digraph V}

/-- A copy `f : G.Copy H` induces a digraph isomorphism from any subdigraph `G' : G.Subgraph`
onto its image subdigraph `G'.map f.toHom`. -/
@[expose]
noncomputable def Copy.isoSubgraphMap (f : G.Copy H) (G' : G.Subgraph) :
    G'.coe.Iso (G'.map f.toHom).coe where
  toEquiv := Equiv.Set.image f G'.verts f.injective
  map_rel_iff' := by
    intro u v
    change (G'.map f.toHom).Adj (f u.1) (f v.1) ↔ G'.Adj u.1 v.1
    rw [Subgraph.map_adj]
    refine ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ?_, fun huv ↦ ⟨u.1, v.1, huv, rfl, rfl⟩⟩
    exact f.injective (by simpa using ha) ▸ f.injective (by simpa using hb) ▸ hab

theorem Copy.isoSubgraphMap_apply_coe (f : G.Copy H) (G' : G.Subgraph)
    (u : G'.verts) : ((f.isoSubgraphMap G' u : (G'.map f.toHom).verts) : V) = f u.1 := rfl

/-- The image subdigraph `f.toSubgraph` coincides with the pushforward
`(⊤ : G.Subgraph).map f.toHom`. -/
theorem Copy.toSubgraph_eq_map_top (f : G.Copy H) :
    f.toSubgraph = (⊤ : G.Subgraph).map f.toHom := by
  ext <;> simp

/-- The range of `Copy.toSubgraph` consists precisely of those subdigraphs of `H` whose
coercion is isomorphic to `G`. -/
@[simp] theorem Copy.range_toSubgraph :
    Set.range (Copy.toSubgraph (G := G) (D := H)) =
      {H' : H.Subgraph | Nonempty (G.Iso H'.coe)} := by
  ext H'
  refine ⟨?_, ?_⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f.isoToSubgraphCoe⟩
  · rintro ⟨e⟩
    refine ⟨H'.toCopy.comp (Copy.ofIso e), ?_⟩
    have hhom : (H'.toCopy.comp (Copy.ofIso e)).toHom =
        H'.toCopy.toHom.comp e.toRelEmbedding.toRelHom := rfl
    rw [Copy.toSubgraph_eq_map_top, hhom, Subgraph.map_comp, Subgraph.map_iso_top,
      Subgraph.map_toCopy_top]

end CopySubgraphMap

/-! ### Section 3: Copy-Count Transport, Bounds, Monotonicity, and Isolated Vertices -/

section CopyCountBoundsMono

section Transport
variable {U₁ U₂ V₁ V₂ : Type*}
  {G₁ : Digraph U₁} {G₂ : Digraph U₂} {H₁ : Digraph V₁} {H₂ : Digraph V₂}

/-- Digraph isomorphisms `eH : H₁.Iso H₂` and `eG : G₁.Iso G₂` induce an equivalence between
copies of `H₁` in `G₁` and copies of `H₂` in `G₂`. -/
@[expose]
def copyEquivOfIso (eH : H₁.Iso H₂) (eG : G₁.Iso G₂) : H₁.Copy G₁ ≃ H₂.Copy G₂ where
  toFun f := (Copy.ofIso eG).comp (f.comp (Copy.ofIso eH.symm))
  invFun g := (Copy.ofIso eG.symm).comp (g.comp (Copy.ofIso eH))
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp

@[simp] lemma copyEquivOfIso_apply (eH : H₁.Iso H₂) (eG : G₁.Iso G₂)
    (f : H₁.Copy G₁) (x : V₂) :
    copyEquivOfIso eH eG f x = eG (f (eH.symm x)) := rfl

@[simp] lemma copyEquivOfIso_symm_apply (eH : H₁.Iso H₂) (eG : G₁.Iso G₂)
    (g : H₂.Copy G₂) (x : V₁) :
    (copyEquivOfIso eH eG).symm g x = eG.symm (g (eH x)) := rfl

end Transport

section BoundsAndMono
variable {U V W : Type*}

/-- A finite host digraph `G` has zero labelled copies of a finite pattern `H` if and only if
`G` is `H`-free. -/
theorem ismCount_eq_zero_iff_isFree [Finite U] [Finite V]
    (H : Digraph U) (G : Digraph V) : H.ismCount G = 0 ↔ H.IsFree G := by
  rw [ismCount_def, Nat.card_eq_zero, isFree_iff, containsCopy_iff, not_nonempty_iff]
  exact or_iff_left (not_infinite_iff_finite.mpr (finite_copy H G))

/-- A finite host digraph `G` has positive labelled copy count of a finite pattern `H` if and only
if `G` contains a copy of `H`. -/
theorem ismCount_pos_iff_containsCopy [Finite U] [Finite V]
    (H : Digraph U) (G : Digraph V) : 0 < H.ismCount G ↔ H.ContainsCopy G := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ismCount_eq_zero_iff_isFree, isFree_iff, not_not]

/-- A finite host digraph `G` has zero unlabelled subdigraph copies of `H` if and only if `G` is
`H`-free. -/
theorem subdigraphCount_eq_zero_iff_isFree [Finite V] (H : Digraph U) (G : Digraph V) :
    H.subdigraphCount G = 0 ↔ H.IsFree G := by
  have hfin : Finite G.Subgraph := finite_subgraph G
  rw [subdigraphCount_def, Nat.card_eq_zero, isFree_iff, containsCopy_iff_exists_subgraph_iso]
  rw [or_iff_left (not_infinite_iff_finite.mpr inferInstance), isEmpty_subtype, not_exists]
  exact forall_congr' fun G' ↦
    ⟨fun h ⟨φ⟩ ↦ h ⟨φ.symm⟩, fun h ⟨ψ⟩ ↦ h ⟨ψ.symm⟩⟩

/-- The number of unlabelled subdigraph copies of `H` in `G` is at most the number of labelled
copies. -/
theorem subdigraphCount_le_ismCount [Finite U] (H : Digraph U) (G : Digraph V) :
    H.subdigraphCount G ≤ H.ismCount G := by
  rw [← subdigraphCount_mul_autCount_eq_ismCount]
  exact Nat.le_mul_of_pos_right _ H.autCount_pos

/-- Every finite digraph `G` has a unique unlabelled subdigraph isomorphic to itself (namely
`⊤ : G.Subgraph`). -/
theorem subdigraphCount_self [Finite U] (G : Digraph U) : G.subdigraphCount G = 1 := by
  classical
  cases nonempty_fintype U
  rw [subdigraphCount_def]
  have huniq : Unique {G' : G.Subgraph // Nonempty (G'.coe.Iso G)} :=
    { default := ⟨⊤, ⟨Subgraph.topIso⟩⟩
      uniq := fun ⟨G', ⟨ψ⟩⟩ ↦ Subtype.ext <| by
        let φ : G.Iso G'.coe := ψ.symm
        have hverts : G'.verts = Set.univ := by
          let S : Finset U := Finset.univ.filter (fun u : U ↦ u ∈ G'.verts)
          have hle : #(Finset.univ : Finset U) ≤ #S := by
            refine Finset.card_le_card_of_injOn (fun u ↦ (φ u).1)
              (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (φ u).2⟩) ?_
            intro a _ b _ hab
            exact φ.injective (Subtype.ext hab)
          have hS : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ S) hle
          ext u
          simpa [S] using Finset.ext_iff.mp hS u
        have hadj : ∀ u v : U, G'.Adj u v ↔ G.Adj u v := by
          let E : Finset (U × U) := Finset.univ.filter (fun p : U × U ↦ G.Adj p.1 p.2)
          let E' : Finset (U × U) := Finset.univ.filter (fun p : U × U ↦ G'.Adj p.1 p.2)
          have hsub : E' ⊆ E := fun p hp ↦ by
            simp only [E, E', Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact G'.adj_sub hp
          have hle : #E ≤ #E' := by
            refine Finset.card_le_card_of_injOn (fun p ↦ ((φ p.1).1, (φ p.2).1)) ?_ ?_
            · intro p hp
              simp only [E, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.map_rel_iff.mpr hp⟩
            · intro a _ b _ hab
              exact Prod.ext (φ.injective (Subtype.ext (congrArg Prod.fst hab)))
                (φ.injective (Subtype.ext (congrArg Prod.snd hab)))
          have hE : E' = E := Finset.eq_of_subset_of_card_le hsub hle
          intro u v
          simpa [E, E'] using Finset.ext_iff.mp hE (u, v)
        exact Subgraph.ext hverts (funext₂ fun u v ↦ propext (hadj u v)) }
  exact Nat.card_unique

/-- Any copy `f : G₁.Copy G₂` gives `H.ismCount G₁ ≤ H.ismCount G₂`. -/
theorem ismCount_le_of_copy [Finite U] [Finite W]
    (H : Digraph U) {G₁ : Digraph V} {G₂ : Digraph W} (f : G₁.Copy G₂) :
    H.ismCount G₁ ≤ H.ismCount G₂ := by
  have : Finite (H.Copy G₂) := finite_copy H G₂
  rw [ismCount_def, ismCount_def]
  refine Nat.card_le_card_of_injective (fun g ↦ f.comp g) fun g₁ g₂ h ↦ ?_
  ext u
  exact f.injective (DFunLike.congr_fun h u)

/-- Any copy `f : G₁.Copy G₂` gives `H.subdigraphCount G₁ ≤ H.subdigraphCount G₂`. -/
theorem subdigraphCount_le_of_copy [Finite W]
    (H : Digraph U) {G₁ : Digraph V} {G₂ : Digraph W} (f : G₁.Copy G₂) :
    H.subdigraphCount G₁ ≤ H.subdigraphCount G₂ := by
  have : Finite G₂.Subgraph := finite_subgraph G₂
  rw [subdigraphCount_def, subdigraphCount_def]
  refine Nat.card_le_card_of_injective
    (fun G' ↦ ⟨G'.1.map f.toHom, G'.2.map fun φ ↦ (f.isoSubgraphMap G'.1).symm.trans φ⟩) ?_
  intro G'₁ G'₂ h
  exact Subtype.ext (Subgraph.map_injective_of_injective f.injective (congrArg Subtype.val h))

/-- Labelled copy counts are monotone under spanning subdigraph inclusion `G₁ ≤ G₂`. -/
theorem ismCount_le_of_le [Finite U] [Finite V]
    (H : Digraph U) {G₁ G₂ : Digraph V} (h : G₁ ≤ G₂) :
    H.ismCount G₁ ≤ H.ismCount G₂ :=
  ismCount_le_of_copy H (Copy.ofLE h)

/-- Unlabelled subdigraph copy counts are monotone under spanning subdigraph inclusion `G₁ ≤ G₂`.
-/
theorem subdigraphCount_le_of_le [Finite V]
    (H : Digraph U) {G₁ G₂ : Digraph V} (h : G₁ ≤ G₂) :
    H.subdigraphCount G₁ ≤ H.subdigraphCount G₂ :=
  subdigraphCount_le_of_copy H (Copy.ofLE h)

/-- Labelled copy counts in an induced subdigraph `G.induce S` are at most those in `G`. -/
theorem ismCount_induce_le [Finite U] [Finite V]
    (H : Digraph U) (G : Digraph V) (S : Set V) :
    H.ismCount (G.induce S) ≤ H.ismCount G :=
  ismCount_le_of_copy H (Copy.induce G S)

/-- Unlabelled subdigraph copy counts in an induced subdigraph `G.induce S` are at most those in
`G`. -/
theorem subdigraphCount_induce_le [Finite V]
    (H : Digraph U) (G : Digraph V) (S : Set V) :
    H.subdigraphCount (G.induce S) ≤ H.subdigraphCount G :=
  subdigraphCount_le_of_copy H (Copy.induce G S)

/-- When `H` has no isolated vertices, copies of `H` in `G` correspond bijectively to copies of
`H` in `G.addIsoVertex`. -/
def copyAddIsoVertexEquiv {H : Digraph U}
    (hiso : ∀ u : U,
      ¬ H.IsIsolatedVertex u) (G : Digraph V) : H.Copy G ≃ H.Copy G.addIsoVertex where
  toFun g :=
    ⟨⟨fun u ↦ some (g u), fun huv ↦ (addIsoVertex_adj_some_some G _ _).mpr (g.map_adj huv)⟩,
      (Option.some_injective V).comp g.injective⟩
  invFun f :=
    have hne : ∀ u : U, f u ≠ none := fun u hnone ↦ by
      have hu := hiso u
      rw [isIsolatedVertex_iff] at hu
      push Not at hu
      obtain ⟨w, hw⟩ := hu
      rcases Classical.em (H.Adj u w) with huw | hnuw
      · have hadj := f.map_adj huw
        rw [hnone] at hadj
        exact addIsoVertex_adj_none_left G (f w) hadj
      · have hwu : H.Adj w u := hw hnuw
        have hadj := f.map_adj hwu
        rw [hnone] at hadj
        exact addIsoVertex_adj_none_right G (f w) hadj
    ⟨⟨fun u ↦ (f u).get (Option.isSome_iff_ne_none.mpr (hne u)),
      fun {u v} huv ↦ by
        have hadj : G.addIsoVertex.Adj
            (some ((f u).get (Option.isSome_iff_ne_none.mpr (hne u))))
            (some ((f v).get (Option.isSome_iff_ne_none.mpr (hne v)))) := by
          rw [Option.some_get, Option.some_get]
          exact f.map_adj huv
        exact (addIsoVertex_adj_some_some G _ _).mp hadj⟩,
      fun u v huv ↦ by
        have hsome : some ((f u).get (Option.isSome_iff_ne_none.mpr (hne u))) =
            some ((f v).get (Option.isSome_iff_ne_none.mpr (hne v))) := congrArg some huv
        simp only [Option.some_get] at hsome
        exact f.injective hsome⟩
  left_inv g := by apply Copy.ext; intro u; rfl
  right_inv f := by apply Copy.ext; intro u; exact Option.some_get _

/-- Adjoining an isolated vertex to `G` does not change the labelled copy count of any pattern
`H` without isolated vertices. -/
theorem ismCount_addIsoVertex
    {H : Digraph U} (hiso : ∀ u : U, ¬ H.IsIsolatedVertex u) (G : Digraph V) :
    H.ismCount G.addIsoVertex = H.ismCount G :=
  Nat.card_congr (copyAddIsoVertexEquiv hiso G).symm

/-- Adjoining an isolated vertex to `G` does not change the unlabelled subdigraph copy count of any
pattern `H` without isolated vertices. -/
theorem subdigraphCount_addIsoVertex [Finite V]
    {H : Digraph U} (hiso : ∀ u : U, ¬ H.IsIsolatedVertex u) (G : Digraph V) :
    H.subdigraphCount G.addIsoVertex = H.subdigraphCount G := by
  by_cases hfin : Finite U
  · have hlab := ismCount_addIsoVertex hiso G
    rw [← subdigraphCount_mul_autCount_eq_ismCount,
      ← subdigraphCount_mul_autCount_eq_ismCount] at hlab
    exact Nat.mul_right_cancel H.autCount_pos hlab
  · have hfree₁ : H.IsFree G.addIsoVertex := by
      rw [isFree_iff, containsCopy_iff]
      rintro ⟨f⟩
      exact hfin (Finite.of_injective f f.injective)
    have hfree₂ : H.IsFree G := by
      rw [isFree_iff, containsCopy_iff]
      rintro ⟨f⟩
      exact hfin (Finite.of_injective f f.injective)
    rw [(subdigraphCount_eq_zero_iff_isFree H G.addIsoVertex).mpr hfree₁,
      (subdigraphCount_eq_zero_iff_isFree H G).mpr hfree₂]

end BoundsAndMono
end CopyCountBoundsMono

/-! ### Section 4: Single Arc, Directed Cycles, and Directed Paths -/

section SingleArcCyclePath

/-- The single-arc digraph `singleArc` has a unique automorphism (`1`). -/
theorem autCount_singleArc : singleArc.autCount = 1 := by
  rw [autCount_def]
  have huniq : Unique (singleArc.Iso singleArc) :=
    { default := RelIso.refl _
      uniq := fun φ ↦ by
        have hadj : singleArc.Adj (φ 0) (φ 1) := φ.map_rel_iff.mpr ⟨rfl, rfl⟩
        rw [singleArc_adj] at hadj
        ext x
        fin_cases x <;> simp [hadj.1, hadj.2] }
  exact Nat.card_unique

/-- Labelled copies of `singleArc` in any finite digraph `G` are counted by `G.loopless.arcCount`
(since copies are injective and exclude self-loops). -/
theorem ismCount_singleArc_eq_loopless_arcCount {U : Type*} [Fintype U]
    (G : Digraph U) : singleArc.ismCount G = G.loopless.arcCount := by
  rw [ismCount_def, arcCount_def, ← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun f ↦ ⟨(f 0, f 1), by
        rw [mem_arcSet_iff, loopless_adj]
        exact ⟨f.map_adj ⟨rfl, rfl⟩, f.injective.ne Fin.zero_ne_one⟩⟩
      invFun := fun p ↦
        { toHom :=
            { toFun := fun i ↦ if i = 0 then p.1.1 else p.1.2
              map_rel' := by
                rintro i j hij
                rw [singleArc_adj] at hij
                rcases hij with ⟨rfl, rfl⟩
                have hp := p.2
                rw [mem_arcSet_iff, loopless_adj] at hp
                exact hp.1 }
          injective' := fun i j h ↦ by
            have hp := p.2
            rw [mem_arcSet_iff, loopless_adj] at hp
            fin_cases i <;> fin_cases j <;> simp_all [hp.2, hp.2.symm] }
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

/-- Unlabelled subdigraph copies of `singleArc` in any finite digraph `G` are counted by
`G.loopless.arcCount`. -/
theorem subdigraphCount_singleArc_eq_loopless_arcCount {U : Type*} [Fintype U] (G : Digraph U) :
    singleArc.subdigraphCount G = G.loopless.arcCount := by
  have h := subdigraphCount_mul_autCount_eq_ismCount singleArc G
  rw [autCount_singleArc, mul_one, ismCount_singleArc_eq_loopless_arcCount] at h
  exact h

/-- Labelled copies of `singleArc` in any finite loopless digraph `G` are counted by
`G.arcCount`. -/
theorem ismCount_singleArc_eq_arcCount {U : Type*} [Fintype U] {G : Digraph U}
    (hG : G.IsLoopless) : singleArc.ismCount G = G.arcCount := by
  rw [ismCount_singleArc_eq_loopless_arcCount, isLoopless_iff_loopless_eq.mp hG]

/-- Unlabelled subdigraph copies of `singleArc` in any finite loopless digraph `G` are counted by
`G.arcCount`. -/
theorem subdigraphCount_singleArc_eq_arcCount {U : Type*} [Fintype U] {G : Digraph U}
    (hG : G.IsLoopless) : singleArc.subdigraphCount G = G.arcCount := by
  rw [subdigraphCount_singleArc_eq_loopless_arcCount, isLoopless_iff_loopless_eq.mp hG]

private lemma directedCycle_adj_iff_eq_add_one {m : ℕ} [NeZero m] (i j : Fin m) :
    (directedCycle m).Adj i j ↔ j = i + 1 := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [directedCycle_adj]
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · fin_cases i; fin_cases j; simp
  · have h1 : (1 : Fin m).val = 1 := by simp [Nat.mod_eq_of_lt hm2]
    rw [Fin.ext_iff, Fin.val_add, h1, eq_comm]

private def directedCycleRotIso (m : ℕ) [NeZero m] (a : Fin m) :
    (directedCycle m).Iso (directedCycle m) where
  toEquiv := Equiv.addLeft a
  map_rel_iff' := fun {i j} ↦ by
    change (directedCycle m).Adj (a + i) (a + j) ↔ (directedCycle m).Adj i j
    simp only [directedCycle_adj_iff_eq_add_one, add_assoc]
    exact ⟨fun h ↦ add_left_cancel h, fun h ↦ congrArg (a + ·) h⟩

/-- For `1 ≤ m`, the directed cycle `directedCycle m` has exactly `m` automorphisms (cyclic
rotations). -/
theorem autCount_directedCycle {m : ℕ} (hm : 1 ≤ m) :
    (directedCycle m).autCount = m := by
  rw [autCount_def]
  have : NeZero m := ⟨by omega⟩
  have hbij : Bijective (directedCycleRotIso m) := by
    refine ⟨fun a₁ a₂ h ↦ ?_, fun φ ↦ ?_⟩
    · have h0 := DFunLike.congr_fun h (0 : Fin m)
      change a₁ + (0 : Fin m) = a₂ + (0 : Fin m) at h0
      simpa only [add_zero] using h0
    · let a : Fin m := φ ⟨0, hm⟩
      refine ⟨a, ?_⟩
      have hval : ∀ k : ℕ, (hk : k < m) → φ ⟨k, hk⟩ = a + ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero => intro _; change a = a + (0 : Fin m); rw [add_zero]
        | succ k ih =>
          intro hk
          have hk' : k < m := by omega
          have hadj : (directedCycle m).Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ := by
            rw [directedCycle_adj]; exact Nat.mod_eq_of_lt hk
          have hφ := (directedCycle_adj_iff_eq_add_one _ _).mp (φ.map_rel_iff.mpr hadj)
          rw [ih hk'] at hφ
          have hsum : (⟨k, hk'⟩ : Fin m) + 1 = ⟨k + 1, hk⟩ := by
            rcases Nat.eq_or_lt_of_le hm with rfl | hm2
            · omega
            · have h1 : (1 : Fin m).val = 1 := by simp [Nat.mod_eq_of_lt hm2]
              ext; rw [Fin.val_add, h1, Nat.mod_eq_of_lt hk]
          rw [hφ, add_assoc, hsum]
      ext x
      exact congrArg Fin.val (hval x.val x.isLt).symm
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For `1 ≤ m`, the number of labelled copies of `directedCycle m` in any digraph `G` is `m`
times the number of unlabelled subdigraph copies. -/
theorem ismCount_directedCycle {m : ℕ} (hm : 1 ≤ m) {U : Type*} (G : Digraph U) :
    (directedCycle m).ismCount G = m * (directedCycle m).subdigraphCount G := by
  rw [← subdigraphCount_mul_autCount_eq_ismCount, autCount_directedCycle hm, mul_comm]

/-- Adjacency characterization for the all-forward directed `k`-arc path
`orientedPath k (fun _ ↦ true)` on `Fin (k + 1)`. -/
theorem directedOrientedPath_adj {k : ℕ} (i j : Fin (k + 1)) :
    (orientedPath k (fun _ ↦ true)).Adj i j ↔ i.val + 1 = j.val := by
  rw [orientedPath_adj]
  simp only [Bool.true_eq_false, and_false, exists_false, or_false, and_true]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨by have := j.isLt; omega, h.symm⟩⟩

/-- Every directed `k`-arc path `orientedPath k (fun _ ↦ true)` has a unique automorphism (`1`).
-/
theorem autCount_orientedPath_true (k : ℕ) :
    (orientedPath k (fun _ ↦ true)).autCount = 1 := by
  rw [autCount_def]
  have huniq : Unique ((orientedPath k (fun _ ↦ true)).Iso (orientedPath k (fun _ ↦ true))) :=
    { default := RelIso.refl _
      uniq := fun φ ↦ by
        have hval : ∀ m : ℕ, (hm : m < k + 1) → φ ⟨m, hm⟩ = ⟨m, hm⟩ := by
          intro m
          induction m with
          | zero =>
            intro hm
            ext
            by_contra hne
            obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hne
            have hadj :
                (orientedPath k (fun _ ↦ true)).Adj ⟨r, by omega⟩ (φ ⟨0, hm⟩) := by
              rw [directedOrientedPath_adj]; exact hr.symm
            have hback := φ.symm.map_rel_iff.mpr hadj
            rw [φ.symm_apply_apply, directedOrientedPath_adj] at hback
            change (φ.symm ⟨r, by omega⟩).val + 1 = 0 at hback
            omega
          | succ m ih =>
            intro hm
            have hm' : m < k + 1 := by omega
            have hadj : (orientedPath k (fun _ ↦ true)).Adj ⟨m, hm'⟩ ⟨m + 1, hm⟩ := by
              rw [directedOrientedPath_adj]
            have hφ := φ.map_rel_iff.mpr hadj
            rw [ih hm', directedOrientedPath_adj] at hφ
            exact Fin.ext hφ.symm
        ext x
        exact congrArg Fin.val (hval x.val x.isLt) }
  exact Nat.card_unique

/-- Unlabelled and labelled copy counts of `orientedPath k (fun _ ↦ true)` coincide in any
digraph `G`. -/
theorem subdigraphCount_orientedPath_true (k : ℕ) {U : Type*} (G : Digraph U) :
    (orientedPath k (fun _ ↦ true)).subdigraphCount G =
      (orientedPath k (fun _ ↦ true)).ismCount G := by
  have h := subdigraphCount_mul_autCount_eq_ismCount (orientedPath k (fun _ ↦ true)) G
  rw [autCount_orientedPath_true, mul_one] at h
  exact h

/-- `orientedPath 1 (fun _ ↦ true)` is isomorphic to `singleArc`. -/
@[expose]
def orientedPathOneIsoSingleArc : (orientedPath 1 (fun _ ↦ true)).Iso singleArc where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [singleArc_adj]

@[simp] theorem orientedPathOneIsoSingleArc_apply (i : Fin 2) :
    orientedPathOneIsoSingleArc i = i := rfl

/-- Unlabelled subdigraph copies of `orientedPath 1 (fun _ ↦ true)` in any finite digraph `G`
are counted by `G.loopless.arcCount`. -/
theorem subdigraphCount_orientedPath_one_eq_loopless_arcCount {U : Type*} [Fintype U]
    (G : Digraph U) : (orientedPath 1 (fun _ ↦ true)).subdigraphCount G = G.loopless.arcCount := by
  rw [orientedPathOneIsoSingleArc.subdigraphCount_eq_left G,
    subdigraphCount_singleArc_eq_loopless_arcCount]

/-- Unlabelled subdigraph copies of `orientedPath 1 (fun _ ↦ true)` in any finite loopless
digraph `G` are counted by `G.arcCount`. -/
theorem subdigraphCount_orientedPath_one_eq_arcCount {U : Type*} [Fintype U] {G : Digraph U}
    (hG : G.IsLoopless) : (orientedPath 1 (fun _ ↦ true)).subdigraphCount G = G.arcCount := by
  rw [subdigraphCount_orientedPath_one_eq_loopless_arcCount, isLoopless_iff_loopless_eq.mp hG]

end SingleArcCyclePath

/-! ### Section 5: Finite Witnesses -/

section Witnesses

/-- In `directedCycle 3`, the number of unlabelled subdigraph copies of `directedCycle 3` is `1`.
-/
theorem subdigraphCount_directedCycle_three_self :
    (directedCycle 3).subdigraphCount (directedCycle 3) = 1 :=
  subdigraphCount_self (directedCycle 3)

/-- In `directedCycle 3`, the number of unlabelled subdigraph copies of
`orientedPath 2 (fun _ ↦ true)` is `3`. -/
theorem subdigraphCount_orientedPath_two_directedCycle_three :
    (orientedPath 2 (fun _ ↦ true)).subdigraphCount (directedCycle 3) = 3 := by
  rw [subdigraphCount_orientedPath_true, ismCount_def]
  let e : (orientedPath 2 (fun _ ↦ true)).Copy (directedCycle 3) ≃ Fin 3 :=
    { toFun := fun f ↦ f 0
      invFun := fun a ↦
        { toHom :=
            { toFun := fun x ↦ a + x
              map_rel' := by
                intro i j hij
                rw [directedOrientedPath_adj] at hij
                rw [directedCycle_adj_iff_eq_add_one]
                have hij' : j = i + 1 := by
                  fin_cases i <;> fin_cases j <;> simp_all
                rw [hij', add_assoc] }
          injective' := fun _ _ h ↦ add_left_cancel h }
      left_inv := fun f ↦ by
        apply Copy.ext; intro x
        have h01 : f 1 = f 0 + 1 :=
          (directedCycle_adj_iff_eq_add_one _ _).mp (f.map_adj (by decide))
        have h12 : f 2 = f 1 + 1 :=
          (directedCycle_adj_iff_eq_add_one _ _).mp (f.map_adj (by decide))
        fin_cases x
        · exact add_zero (f 0)
        · exact h01.symm
        · change f 0 + 2 = f 2
          rw [h12, h01, add_assoc]
          rfl
      right_inv := fun a ↦ add_zero a }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- In `directedCycle 3`, the number of unlabelled subdigraph copies of
`orientedPath 1 (fun _ ↦ true)` is `3`. -/
theorem subdigraphCount_orientedPath_one_directedCycle_three :
    (orientedPath 1 (fun _ ↦ true)).subdigraphCount (directedCycle 3) = 3 := by
  let instDec : DecidableRel (directedCycle 3).Adj := fun i j ↦
    decidable_of_iff ((i.val + 1) % 3 = j.val) (directedCycle_adj i j).symm
  rw [subdigraphCount_orientedPath_one_eq_arcCount (isLoopless_directedCycle (by decide)),
    @arcCount_eq_card_filter _ _ (directedCycle 3) instDec]
  decide

/-- In `orientedPath 2 (fun _ ↦ true)`, the number of unlabelled subdigraph copies of
`directedCycle 3` is `0`. -/
theorem subdigraphCount_directedCycle_three_orientedPath_two :
    (directedCycle 3).subdigraphCount (orientedPath 2 (fun _ ↦ true)) = 0 := by
  rw [subdigraphCount_eq_zero_iff_isFree, isFree_iff, containsCopy_iff]
  rintro ⟨f⟩
  have h01 : (orientedPath 2 (fun _ ↦ true)).Adj (f 0) (f 1) :=
    f.map_adj ((directedCycle_adj 0 1).mpr rfl)
  have h12 : (orientedPath 2 (fun _ ↦ true)).Adj (f 1) (f 2) :=
    f.map_adj ((directedCycle_adj 1 2).mpr rfl)
  have h20 : (orientedPath 2 (fun _ ↦ true)).Adj (f 2) (f 0) :=
    f.map_adj ((directedCycle_adj 2 0).mpr rfl)
  rw [directedOrientedPath_adj] at h01 h12 h20
  omega

/-- In `orientedPath 2 (fun _ ↦ true)`, the number of unlabelled subdigraph copies of
`orientedPath 2 (fun _ ↦ true)` is `1`. -/
theorem subdigraphCount_orientedPath_two_self :
    (orientedPath 2 (fun _ ↦ true)).subdigraphCount (orientedPath 2 (fun _ ↦ true)) = 1 :=
  subdigraphCount_self (orientedPath 2 (fun _ ↦ true))

/-- In `orientedPath 2 (fun _ ↦ true)`, the number of unlabelled subdigraph copies of
`orientedPath 1 (fun _ ↦ true)` is `2`. -/
theorem subdigraphCount_orientedPath_one_orientedPath_two :
    (orientedPath 1 (fun _ ↦ true)).subdigraphCount (orientedPath 2 (fun _ ↦ true)) = 2 := by
  rw [subdigraphCount_orientedPath_one_eq_arcCount (orientedPath_isLoopless 2 (fun _ ↦ true)),
    arcCount_eq_card_filter]
  decide

/-- For `1 ≤ k`, the empty digraph `⊥` on any finite vertex type `V` contains `0` unlabelled
subdigraph copies of `orientedPath k (fun _ ↦ true)`. -/
theorem subdigraphCount_orientedPath_bot {k : ℕ} (hk : 1 ≤ k) (V : Type*) [Finite V] :
    (orientedPath k (fun _ ↦ true)).subdigraphCount (⊥ : Digraph V) = 0 := by
  rw [subdigraphCount_eq_zero_iff_isFree, isFree_iff, containsCopy_iff]
  rintro ⟨f⟩
  have hadj : (orientedPath k (fun _ ↦ true)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [directedOrientedPath_adj]
  exact f.map_adj hadj

end Witnesses

end Digraph
