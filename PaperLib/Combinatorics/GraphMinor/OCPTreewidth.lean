module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.GraphMinor.NearEmbedding
public import PaperLib.Combinatorics.GraphMinor.OddCyclePacking

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Odd-Cycle-Packing Treewidth

This module introduces *odd-cycle-packing tree decompositions* (OCP tree decompositions) and
*OCP treewidth* on canonical `SimpleGraph` carriers across arbitrary and finite vertex types:

1. **OCP tree decompositions (`SimpleGraph.IsOCPTreeDecomposition`)**: tree decompositions `(T, β)`
   equipped with a family of apex sets `α : I → Set V` satisfying `α t ⊆ β t` and the
   path-convexity condition that every path in `G - α t` with both endpoints in `β t` has all of
   its vertices in `β t`.
2. **Width bounds and OCP treewidth (`SimpleGraph.IsOCPTreeDecompositionOfWidthLe`,
   `SimpleGraph.HasOCPTreewidthLe`, `SimpleGraph.ocpTreewidth`)**: width-`≤ k` OCP tree
   decompositions requiring adhesion at most `k` and `|α t| + m ≤ k` for every odd cycle packing
   of size `m` in `G[β t \ α t]`, together with equivalence in terms of `oddCyclePackingNum` on
   finite graphs, finite-index reindexing, width monotonicity, subgraph antitonicity, isomorphism
   invariance, and the trivial one-bag upper bounds `ocpTreewidth ≤ oddCyclePackingNum ≤ |V|`.
3. **Concrete witnesses**: exact OCP treewidth values and separation witnesses on `cycleGraph 3`
   (`ocpTreewidth = 1`, `¬ HasOCPTreewidthLe 0`) and `cycleGraph 4` (`ocpTreewidth = 0`).

## Main declarations

* `SimpleGraph.IsOCPTreeDecomposition`, `SimpleGraph.isOCPTreeDecomposition_def`,
  `SimpleGraph.isOCPTreeDecomposition_iff`, `SimpleGraph.IsOCPTreeDecomposition.anti`,
  `SimpleGraph.IsOCPTreeDecomposition.comap_treeIso`.
* `SimpleGraph.IsOCPTreeDecompositionOfWidthLe`,
  `SimpleGraph.isOCPTreeDecompositionOfWidthLe_def`,
  `SimpleGraph.isOCPTreeDecompositionOfWidthLe_iff`,
  `SimpleGraph.forall_hasOddCyclePacking_le_iff_oddCyclePackingNum`,
  `SimpleGraph.isOCPTreeDecompositionOfWidthLe_iff_oddCyclePackingNum`.
* `SimpleGraph.HasOCPTreewidthLe`, `SimpleGraph.hasOCPTreewidthLe_def`,
  `SimpleGraph.hasOCPTreewidthLe_iff`, `SimpleGraph.HasOCPTreewidthLe.of_finite`,
  `SimpleGraph.HasOCPTreewidthLe.mono`, `SimpleGraph.HasOCPTreewidthLe.anti`,
  `SimpleGraph.Iso.hasOCPTreewidthLe_iff`.
* `SimpleGraph.ocpTreewidth`, `SimpleGraph.ocpTreewidth_def`,
  `SimpleGraph.hasOCPTreewidthLe_ocpTreewidth`, `SimpleGraph.ocpTreewidth_le_iff`,
  `SimpleGraph.ocpTreewidth_le_oddCyclePackingNum`, `SimpleGraph.ocpTreewidth_le_natCard`,
  `SimpleGraph.ocpTreewidth_mono`, `SimpleGraph.Iso.ocpTreewidth_eq`.
* `SimpleGraph.hasOCPTreewidthLe_cycleGraph_four_zero`,
  `SimpleGraph.hasOCPTreewidthLe_cycleGraph_three_one`,
  `SimpleGraph.not_hasOCPTreewidthLe_cycleGraph_three_zero`,
  `SimpleGraph.ocpTreewidth_cycleGraph_three`, `SimpleGraph.ocpTreewidth_cycleGraph_four`.
-/

@[expose] public section

namespace SimpleGraph

section OCPTreeDecomposition

universe u v
variable {V : Type u} {I : Type v} {W : Type*} {J : Type*}

/-- `(T, β, α)` is an *OCP tree decomposition* of `G` if `(T, β)` is a tree decomposition of
`G`, each apex set `α t` is contained in `β t`, and every path in `G - α t` with both endpoints in
`β t` stays completely inside `β t`. -/
def IsOCPTreeDecomposition (G : SimpleGraph V) (T : SimpleGraph I) (β α : I → Set V) : Prop :=
  G.IsTreeDecomposition T β ∧ (∀ t : I, α t ⊆ β t) ∧
    ∀ (t : I) ⦃u v : ↑(α t)ᶜ⦄, u.1 ∈ β t → v.1 ∈ β t →
      ∀ (p : (G.induce (α t)ᶜ).Walk u v), p.IsPath → ∀ w ∈ p.support, w.1 ∈ β t

/-- Definitional expansion of `SimpleGraph.IsOCPTreeDecomposition`. -/
lemma isOCPTreeDecomposition_def (G : SimpleGraph V) (T : SimpleGraph I) (β α : I → Set V) :
    G.IsOCPTreeDecomposition T β α =
      (G.IsTreeDecomposition T β ∧ (∀ t : I, α t ⊆ β t) ∧
        ∀ (t : I) ⦃u v : ↑(α t)ᶜ⦄, u.1 ∈ β t → v.1 ∈ β t →
          ∀ (p : (G.induce (α t)ᶜ).Walk u v), p.IsPath → ∀ w ∈ p.support, w.1 ∈ β t) :=
  rfl

/-- Unfolding characterization of `SimpleGraph.IsOCPTreeDecomposition`. -/
@[simp, grind =]
lemma isOCPTreeDecomposition_iff {G : SimpleGraph V} {T : SimpleGraph I} {β α : I → Set V} :
    G.IsOCPTreeDecomposition T β α ↔
      G.IsTreeDecomposition T β ∧ (∀ t : I, α t ⊆ β t) ∧
        ∀ (t : I) ⦃u v : ↑(α t)ᶜ⦄, u.1 ∈ β t → v.1 ∈ β t →
          ∀ (p : (G.induce (α t)ᶜ).Walk u v), p.IsPath → ∀ w ∈ p.support, w.1 ∈ β t :=
  Iff.rfl

/-- Underlying tree decomposition of an OCP tree decomposition. -/
theorem IsOCPTreeDecomposition.isTreeDecomposition {G : SimpleGraph V} {T : SimpleGraph I}
    {β α : I → Set V} (h : G.IsOCPTreeDecomposition T β α) : G.IsTreeDecomposition T β :=
  h.1

/-- Each apex set `α t` of an OCP tree decomposition is a subset of the bag `β t`. -/
theorem IsOCPTreeDecomposition.apex_subset {G : SimpleGraph V} {T : SimpleGraph I}
    {β α : I → Set V} (h : G.IsOCPTreeDecomposition T β α) (t : I) : α t ⊆ β t :=
  h.2.1 t

/-- Path-convexity of bags outside the apex set in an OCP tree decomposition. -/
theorem IsOCPTreeDecomposition.walk_mem_bag {G : SimpleGraph V} {T : SimpleGraph I}
    {β α : I → Set V} (h : G.IsOCPTreeDecomposition T β α) (t : I) ⦃u v : ↑(α t)ᶜ⦄
    (hu : u.1 ∈ β t) (hv : v.1 ∈ β t) (p : (G.induce (α t)ᶜ).Walk u v) (hp : p.IsPath)
    {w : ↑(α t)ᶜ} (hw : w ∈ p.support) : w.1 ∈ β t :=
  h.2.2 t hu hv p hp w hw

/-- Spanning-subgraph antitonicity of `SimpleGraph.IsOCPTreeDecomposition`. -/
theorem IsOCPTreeDecomposition.anti {G₁ G₂ : SimpleGraph V} {T : SimpleGraph I} {β α : I → Set V}
    (hle : G₁ ≤ G₂) (h : G₂.IsOCPTreeDecomposition T β α) :
    G₁.IsOCPTreeDecomposition T β α := by
  refine ⟨h.isTreeDecomposition.anti hle, h.apex_subset, fun t u v hu hv p hp w hw ↦ ?_⟩
  let φ : G₁.induce (α t)ᶜ →g G₂.induce (α t)ᶜ :=
    { toFun := id, map_rel' := fun hadj ↦ hle hadj }
  have hp' : (p.map φ).IsPath := hp.map Function.injective_id
  have hw' : w ∈ (p.map φ).support := by
    rw [Walk.support_map]
    exact List.mem_map_of_mem hw
  exact h.walk_mem_bag t hu hv (p.map φ) hp' hw'

/-- Reindexing the tree of an OCP tree decomposition along a graph isomorphism `e : T' ≃g T`. -/
theorem IsOCPTreeDecomposition.comap_treeIso {G : SimpleGraph V} {T : SimpleGraph I}
    {T' : SimpleGraph J} {β α : I → Set V} (h : G.IsOCPTreeDecomposition T β α)
    (e : T' ≃g T) : G.IsOCPTreeDecomposition T' (β ∘ e) (α ∘ e) :=
  ⟨h.isTreeDecomposition.comap_treeIso e, fun t ↦ h.apex_subset (e t),
    fun t _ _ hu hv p hp _ hw ↦ h.walk_mem_bag (e t) hu hv p hp hw⟩

private lemma Iso.isOCPTreeDecomposition_imp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {T : SimpleGraph I} {β α : I → Set V}
    (h : G.IsOCPTreeDecomposition T β α) :
    H.IsOCPTreeDecomposition T (fun t ↦ e '' β t) (fun t ↦ e '' α t) := by
  refine ⟨⟨h.isTreeDecomposition.isTree, ?_, ?_, ?_⟩,
    fun t ↦ Set.image_mono (h.apex_subset t), fun t u v hu hv p hp w hw ↦ ?_⟩
  · ext w'
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨t, ht⟩ := h.isTreeDecomposition.exists_mem_of_vertex (e.symm w')
    exact ⟨t, e.symm w', ht, e.apply_symm_apply w'⟩
  · intro x y hadj
    obtain ⟨t, hx, hy⟩ := h.isTreeDecomposition.exists_bag_of_adj (e.symm.map_adj_iff.mpr hadj)
    exact ⟨t, ⟨e.symm x, hx, e.apply_symm_apply x⟩, ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  · intro w'
    have hset : {t : I | w' ∈ e '' β t} = {t : I | e.symm w' ∈ β t} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨x, hx, hfx⟩ ↦ by rw [← hfx]; simpa using hx,
        fun hx ↦ ⟨e.symm w', hx, e.apply_symm_apply w'⟩⟩
    change (T.induce {t : I | w' ∈ e '' β t}).Preconnected
    rw [hset]
    exact h.isTreeDecomposition.preconnected_fiber (e.symm w')
  · have hnot : ∀ z : ↑(e '' α t)ᶜ, e.symm z.1 ∈ (α t)ᶜ := by
      intro z hz
      exact z.2 ⟨e.symm z.1, hz, e.apply_symm_apply z.1⟩
    let φ : H.induce (e '' α t)ᶜ →g G.induce (α t)ᶜ :=
      { toFun := fun z ↦ ⟨e.symm z.1, hnot z⟩
        map_rel' := fun hadj ↦ e.symm.map_rel_iff.mpr hadj }
    have hφ_inj : Function.Injective φ := fun z₁ z₂ heq ↦
      Subtype.ext (e.symm.injective (congrArg Subtype.val heq))
    obtain ⟨u₀, hu₀, hueq⟩ := hu
    obtain ⟨v₀, hv₀, hveq⟩ := hv
    have hu' : (φ u).1 ∈ β t := by
      change e.symm u.1 ∈ β t
      rw [← hueq, e.symm_apply_apply]
      exact hu₀
    have hv' : (φ v).1 ∈ β t := by
      change e.symm v.1 ∈ β t
      rw [← hveq, e.symm_apply_apply]
      exact hv₀
    have hw' : φ w ∈ (p.map φ).support := by
      rw [Walk.support_map]
      exact List.mem_map_of_mem hw
    have hmem : (φ w).1 ∈ β t := h.walk_mem_bag t hu' hv' (p.map φ) (hp.map hφ_inj) hw'
    exact ⟨e.symm w.1, hmem, e.apply_symm_apply w.1⟩

/-- Graph isomorphism transport for `SimpleGraph.IsOCPTreeDecomposition`. -/
theorem Iso.isOCPTreeDecomposition_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {T : SimpleGraph I} {β α : I → Set V} :
    G.IsOCPTreeDecomposition T β α ↔
      H.IsOCPTreeDecomposition T (fun t ↦ e '' β t) (fun t ↦ e '' α t) := by
  refine ⟨e.isOCPTreeDecomposition_imp, fun h ↦ ?_⟩
  have hback := e.symm.isOCPTreeDecomposition_imp h
  have hβ : (fun t ↦ e.symm '' (e '' β t)) = β := by
    ext t x
    simp
  have hα : (fun t ↦ e.symm '' (e '' α t)) = α := by
    ext t x
    simp
  rwa [hβ, hα] at hback

end OCPTreeDecomposition

section OCPWidthAndTreewidth

universe u v
variable {V : Type u} {I : Type v} {W : Type*} {J : Type*}

/-- An OCP tree decomposition `(T, β, α)` *has width at most `k`* if `(T, β)` has adhesion at
most `k` and every bag `t` has finite apex set `α t` satisfying `|α t| + m ≤ k` whenever
`G[β t \ α t]` admits an odd cycle packing of size `m`. -/
def IsOCPTreeDecompositionOfWidthLe (G : SimpleGraph V) (T : SimpleGraph I)
    (β α : I → Set V) (k : ℕ) : Prop :=
  G.IsOCPTreeDecomposition T β α ∧ HasAdhesionLe T β k ∧
    ∀ t : I, (α t).Finite ∧
      ∀ m : ℕ, (G.induce (β t \ α t)).HasOddCyclePacking m → (α t).ncard + m ≤ k

/-- Definitional expansion of `SimpleGraph.IsOCPTreeDecompositionOfWidthLe`. -/
lemma isOCPTreeDecompositionOfWidthLe_def (G : SimpleGraph V) (T : SimpleGraph I)
    (β α : I → Set V) (k : ℕ) :
    G.IsOCPTreeDecompositionOfWidthLe T β α k =
      (G.IsOCPTreeDecomposition T β α ∧ HasAdhesionLe T β k ∧
        ∀ t : I, (α t).Finite ∧
          ∀ m : ℕ, (G.induce (β t \ α t)).HasOddCyclePacking m → (α t).ncard + m ≤ k) :=
  rfl

/-- Unfolding characterization of `SimpleGraph.IsOCPTreeDecompositionOfWidthLe`. -/
@[simp, grind =]
lemma isOCPTreeDecompositionOfWidthLe_iff {G : SimpleGraph V} {T : SimpleGraph I}
    {β α : I → Set V} {k : ℕ} :
    G.IsOCPTreeDecompositionOfWidthLe T β α k ↔
      G.IsOCPTreeDecomposition T β α ∧ HasAdhesionLe T β k ∧
        ∀ t : I, (α t).Finite ∧
          ∀ m : ℕ, (G.induce (β t \ α t)).HasOddCyclePacking m → (α t).ncard + m ≤ k :=
  Iff.rfl

/-- On a finite vertex type, bounding `(α t).ncard + m ≤ k` over all odd cycle packings of size
`m` in `G[β t \ α t]` is equivalent to `(α t).ncard + (G.induce (β t \ α t)).oddCyclePackingNum ≤
  k`. -/
theorem forall_hasOddCyclePacking_le_iff_oddCyclePackingNum [Finite V] (G : SimpleGraph V)
    (B A : Set V) (k : ℕ) :
    (∀ m : ℕ, (G.induce (B \ A)).HasOddCyclePacking m → A.ncard + m ≤ k) ↔
      A.ncard + (G.induce (B \ A)).oddCyclePackingNum ≤ k := by
  refine ⟨fun h ↦ h _ (G.induce (B \ A)).hasOddCyclePacking_oddCyclePackingNum, fun h m hm ↦ ?_⟩
  have hle : m ≤ (G.induce (B \ A)).oddCyclePackingNum :=
    (G.induce (B \ A)).le_oddCyclePackingNum hm
  omega

/-- Finite-graph characterization of `SimpleGraph.IsOCPTreeDecompositionOfWidthLe` via
`oddCyclePackingNum`. -/
theorem isOCPTreeDecompositionOfWidthLe_iff_oddCyclePackingNum [Finite V] (G : SimpleGraph V)
    (T : SimpleGraph I) (β α : I → Set V) (k : ℕ) :
    G.IsOCPTreeDecompositionOfWidthLe T β α k ↔
      G.IsOCPTreeDecomposition T β α ∧ HasAdhesionLe T β k ∧
        ∀ t : I, (α t).Finite ∧
          (α t).ncard + (G.induce (β t \ α t)).oddCyclePackingNum ≤ k := by
  simp only [isOCPTreeDecompositionOfWidthLe_iff,
    forall_hasOddCyclePacking_le_iff_oddCyclePackingNum]

/-- Underlying OCP tree decomposition of a width-`≤ k` OCP tree decomposition. -/
theorem IsOCPTreeDecompositionOfWidthLe.isOCPTreeDecomposition {G : SimpleGraph V}
    {T : SimpleGraph I} {β α : I → Set V} {k : ℕ}
    (h : G.IsOCPTreeDecompositionOfWidthLe T β α k) : G.IsOCPTreeDecomposition T β α :=
  h.1

/-- Adhesion bound of a width-`≤ k` OCP tree decomposition. -/
theorem IsOCPTreeDecompositionOfWidthLe.hasAdhesionLe {G : SimpleGraph V} {T : SimpleGraph I}
    {β α : I → Set V} {k : ℕ} (h : G.IsOCPTreeDecompositionOfWidthLe T β α k) :
    HasAdhesionLe T β k :=
  h.2.1

/-- Finiteness of each apex set in a width-`≤ k` OCP tree decomposition. -/
theorem IsOCPTreeDecompositionOfWidthLe.finite_apex {G : SimpleGraph V} {T : SimpleGraph I}
    {β α : I → Set V} {k : ℕ} (h : G.IsOCPTreeDecompositionOfWidthLe T β α k) (t : I) :
    (α t).Finite :=
  (h.2.2 t).1

/-- Bag width bound `|α t| + m ≤ k` for every odd cycle packing of size `m` in `G[β t \ α t]`. -/
theorem IsOCPTreeDecompositionOfWidthLe.apex_add_packing_le {G : SimpleGraph V}
    {T : SimpleGraph I} {β α : I → Set V} {k : ℕ}
    (h : G.IsOCPTreeDecompositionOfWidthLe T β α k) (t : I) {m : ℕ}
    (hm : (G.induce (β t \ α t)).HasOddCyclePacking m) : (α t).ncard + m ≤ k :=
  (h.2.2 t).2 m hm

/-- Width monotonicity of `SimpleGraph.IsOCPTreeDecompositionOfWidthLe`. -/
theorem IsOCPTreeDecompositionOfWidthLe.mono {G : SimpleGraph V} {T : SimpleGraph I}
    {β α : I → Set V} {k m : ℕ} (h : G.IsOCPTreeDecompositionOfWidthLe T β α k)
    (hkm : k ≤ m) : G.IsOCPTreeDecompositionOfWidthLe T β α m :=
  ⟨h.1, h.2.1.mono hkm, fun t ↦ ⟨(h.2.2 t).1, fun r hr ↦ ((h.2.2 t).2 r hr).trans hkm⟩⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.IsOCPTreeDecompositionOfWidthLe`. -/
theorem IsOCPTreeDecompositionOfWidthLe.anti {G₁ G₂ : SimpleGraph V} {T : SimpleGraph I}
    {β α : I → Set V} {k : ℕ} (hle : G₁ ≤ G₂)
    (h : G₂.IsOCPTreeDecompositionOfWidthLe T β α k) :
    G₁.IsOCPTreeDecompositionOfWidthLe T β α k := by
  refine ⟨h.1.anti hle, h.2.1, fun t ↦ ⟨(h.2.2 t).1, fun m hm ↦ (h.2.2 t).2 m ?_⟩⟩
  exact hm.of_le (G₁ := G₁.induce (β t \ α t)) (G₂ := G₂.induce (β t \ α t))
    fun _ _ hadj ↦ hle hadj

/-- Reindexing a width-`≤ k` OCP tree decomposition along a tree isomorphism `e : T' ≃g T`. -/
theorem IsOCPTreeDecompositionOfWidthLe.comap_treeIso {G : SimpleGraph V} {T : SimpleGraph I}
    {T' : SimpleGraph J} {β α : I → Set V} {k : ℕ}
    (h : G.IsOCPTreeDecompositionOfWidthLe T β α k) (e : T' ≃g T) :
    G.IsOCPTreeDecompositionOfWidthLe T' (β ∘ e) (α ∘ e) k :=
  ⟨h.1.comap_treeIso e, fun _ _ hadj ↦ h.2.1 (e.map_rel_iff.mpr hadj), fun t ↦ h.2.2 (e t)⟩

/-- `G` *has OCP treewidth at most `k`* if it admits an OCP tree decomposition of width at most
`k` indexed by `Fin n` for some `n : ℕ`. -/
def HasOCPTreewidthLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (β α : Fin n → Set V),
    G.IsOCPTreeDecompositionOfWidthLe T β α k

/-- Definitional expansion of `SimpleGraph.HasOCPTreewidthLe`. -/
lemma hasOCPTreewidthLe_def (G : SimpleGraph V) (k : ℕ) :
    G.HasOCPTreewidthLe k =
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (β α : Fin n → Set V),
        G.IsOCPTreeDecompositionOfWidthLe T β α k :=
  rfl

/-- Unfolding characterization of `SimpleGraph.HasOCPTreewidthLe`. -/
@[simp, grind =]
lemma hasOCPTreewidthLe_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasOCPTreewidthLe k ↔
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (β α : Fin n → Set V),
        G.IsOCPTreeDecompositionOfWidthLe T β α k :=
  Iff.rfl

/-- Any width-`≤ k` OCP tree decomposition on a finite index type witnesses
`G.HasOCPTreewidthLe k`. -/
theorem HasOCPTreewidthLe.of_finite [Finite I] {G : SimpleGraph V} {T : SimpleGraph I}
    {β α : I → Set V} {k : ℕ} (h : G.IsOCPTreeDecompositionOfWidthLe T β α k) :
    G.HasOCPTreewidthLe k := by
  let _ : Fintype I := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  exact ⟨Fintype.card I, T.comap e, β ∘ e, α ∘ e,
    h.comap_treeIso { toEquiv := e, map_rel_iff' := Iff.rfl }⟩

/-- Width monotonicity of `SimpleGraph.HasOCPTreewidthLe`. -/
theorem HasOCPTreewidthLe.mono {G : SimpleGraph V} {k m : ℕ} (h : G.HasOCPTreewidthLe k)
    (hkm : k ≤ m) : G.HasOCPTreewidthLe m :=
  let ⟨n, T, β, α, hD⟩ := h
  ⟨n, T, β, α, hD.mono hkm⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.HasOCPTreewidthLe`. -/
theorem HasOCPTreewidthLe.anti {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {k : ℕ}
    (h : G₂.HasOCPTreewidthLe k) : G₁.HasOCPTreewidthLe k :=
  let ⟨n, T, β, α, hD⟩ := h
  ⟨n, T, β, α, hD.anti hle⟩

private lemma Iso.hasOCPTreewidthLe_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} (h : G.HasOCPTreewidthLe k) : H.HasOCPTreewidthLe k := by
  rcases h with ⟨n, T, β, α, hD⟩
  refine ⟨n, T, fun t ↦ e '' β t, fun t ↦ e '' α t,
    (e.isOCPTreeDecomposition_iff).mp hD.1, fun s t hadj ↦ ?_, fun t ↦ ?_⟩
  · have hinter : (e '' β s) ∩ (e '' β t) = e '' (β s ∩ β t) :=
      (Set.image_inter e.injective).symm
    rw [hinter]
    exact ⟨(hD.hasAdhesionLe hadj).1.image e,
      (Set.ncard_image_of_injective _ e.injective).symm ▸ (hD.hasAdhesionLe hadj).2⟩
  · refine ⟨(hD.finite_apex t).image e, fun m hm ↦ ?_⟩
    have hdiff : (e '' β t) \ (e '' α t) = e '' (β t \ α t) :=
      (Set.image_sdiff e.injective _ _).symm
    have he_sub : (G.induce (β t \ α t)) ≃g (H.induce ((e '' β t) \ (e '' α t))) :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨e x.1, hdiff ▸ ⟨x.1, x.2, rfl⟩⟩
            invFun := fun y ↦
              ⟨e.symm y.1, by
                have hy : y.1 ∈ e '' (β t \ α t) := hdiff ▸ y.2
                rcases hy with ⟨x, hx, hxy⟩
                simpa [← hxy] using hx⟩
            left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
        map_rel_iff' := fun {x₁ x₂} ↦ e.map_rel_iff }
    have hmG : (G.induce (β t \ α t)).HasOddCyclePacking m :=
      (he_sub.hasOddCyclePacking_iff).mpr hm
    rw [Set.ncard_image_of_injective _ e.injective]
    exact hD.apex_add_packing_le t hmG

/-- Graph isomorphism invariance of `SimpleGraph.HasOCPTreewidthLe`. -/
theorem Iso.hasOCPTreewidthLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : G.HasOCPTreewidthLe k ↔ H.HasOCPTreewidthLe k :=
  ⟨e.hasOCPTreewidthLe_imp, e.symm.hasOCPTreewidthLe_imp⟩

/-- Every simple graph admits the trivial one-bag OCP tree decomposition `(⊥, fun _ ↦ Set.univ,
fun _ ↦ ∅)` with empty apex set. -/
theorem isOCPTreeDecomposition_trivial (G : SimpleGraph V) :
    G.IsOCPTreeDecomposition (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ Set.univ) (fun _ ↦ ∅) :=
  ⟨G.isTreeDecomposition_trivial, fun _ ↦ Set.empty_subset _,
    fun _ _ _ _ _ _ _ _ _ ↦ trivial⟩

/-- Every finite simple graph `G` satisfies `G.HasOCPTreewidthLe G.oddCyclePackingNum` via the
trivial one-bag OCP tree decomposition with `α = ∅`. -/
theorem hasOCPTreewidthLe_oddCyclePackingNum [Finite V] (G : SimpleGraph V) :
    G.HasOCPTreewidthLe G.oddCyclePackingNum := by
  refine ⟨1, ⊥, fun _ ↦ Set.univ, fun _ ↦ ∅, G.isOCPTreeDecomposition_trivial,
    fun _ _ hadj ↦ False.elim hadj, fun _ ↦ ⟨Set.finite_empty, fun m hm ↦ ?_⟩⟩
  let e : G.induce (Set.univ \ (∅ : Set V)) ≃g G :=
    { toEquiv :=
        { toFun := fun x ↦ x.1
          invFun := fun v ↦ ⟨v, ⟨trivial, id⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  have hmG : G.HasOddCyclePacking m := (e.hasOddCyclePacking_iff).mp hm
  have hle : m ≤ G.oddCyclePackingNum := G.le_oddCyclePackingNum hmG
  simpa using hle

/-- The *OCP treewidth* `G.ocpTreewidth` of a finite simple graph `G` is the minimum `k : ℕ`
for which `G.HasOCPTreewidthLe k` holds. -/
noncomputable def ocpTreewidth [Finite V] (G : SimpleGraph V) : ℕ :=
  let _ := ‹Finite V›
  sInf {k : ℕ | G.HasOCPTreewidthLe k}

/-- Definitional expansion of `SimpleGraph.ocpTreewidth`. -/
lemma ocpTreewidth_def [Finite V] (G : SimpleGraph V) :
    G.ocpTreewidth = sInf {k : ℕ | G.HasOCPTreewidthLe k} :=
  rfl

/-- Every finite simple graph attains a width-`≤ G.ocpTreewidth` OCP tree decomposition. -/
theorem hasOCPTreewidthLe_ocpTreewidth [Finite V] (G : SimpleGraph V) :
    G.HasOCPTreewidthLe G.ocpTreewidth :=
  Nat.sInf_mem (s := {k : ℕ | G.HasOCPTreewidthLe k})
    ⟨G.oddCyclePackingNum, G.hasOCPTreewidthLe_oddCyclePackingNum⟩

/-- Characterization of `G.ocpTreewidth ≤ k` on a finite vertex type. -/
@[simp, grind =]
theorem ocpTreewidth_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.ocpTreewidth ≤ k ↔ G.HasOCPTreewidthLe k :=
  ⟨G.hasOCPTreewidthLe_ocpTreewidth.mono, fun hk ↦ Nat.sInf_le hk⟩

/-- The OCP treewidth of a finite graph is bounded above by its odd cycle packing number. -/
theorem ocpTreewidth_le_oddCyclePackingNum [Finite V] (G : SimpleGraph V) :
    G.ocpTreewidth ≤ G.oddCyclePackingNum :=
  ocpTreewidth_le_iff.mpr G.hasOCPTreewidthLe_oddCyclePackingNum

/-- The OCP treewidth of a finite graph is bounded above by `Nat.card V`. -/
theorem ocpTreewidth_le_natCard [Finite V] (G : SimpleGraph V) :
    G.ocpTreewidth ≤ Nat.card V := by
  have h1 : G.ocpTreewidth ≤ G.oddCyclePackingNum := G.ocpTreewidth_le_oddCyclePackingNum
  have h2 : 3 * G.oddCyclePackingNum ≤ Nat.card V := G.three_mul_oddCyclePackingNum_le_card
  omega

/-- Spanning-subgraph monotonicity of `SimpleGraph.ocpTreewidth`. -/
theorem ocpTreewidth_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    G₁.ocpTreewidth ≤ G₂.ocpTreewidth :=
  ocpTreewidth_le_iff.mpr (G₂.hasOCPTreewidthLe_ocpTreewidth.anti hle)

/-- Graph isomorphism invariance of `SimpleGraph.ocpTreewidth`. -/
theorem Iso.ocpTreewidth_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.ocpTreewidth = H.ocpTreewidth :=
  le_antisymm
    (ocpTreewidth_le_iff.mpr ((e.hasOCPTreewidthLe_iff).mpr H.hasOCPTreewidthLe_ocpTreewidth))
    (ocpTreewidth_le_iff.mpr ((e.hasOCPTreewidthLe_iff).mp G.hasOCPTreewidthLe_ocpTreewidth))

end OCPWidthAndTreewidth

section Witnesses

/-- Positive witness: `cycleGraph 4` has OCP treewidth at most `0`. -/
theorem hasOCPTreewidthLe_cycleGraph_four_zero : (cycleGraph 4).HasOCPTreewidthLe 0 := by
  have h := (cycleGraph 4).hasOCPTreewidthLe_oddCyclePackingNum
  rwa [oddCyclePackingNum_cycleGraph_four] at h

/-- Positive witness: `cycleGraph 3` has OCP treewidth at most `1`. -/
theorem hasOCPTreewidthLe_cycleGraph_three_one : (cycleGraph 3).HasOCPTreewidthLe 1 := by
  have h := (cycleGraph 3).hasOCPTreewidthLe_oddCyclePackingNum
  rwa [oddCyclePackingNum_cycleGraph_three] at h

private lemma isClique_univ_cycleGraph_three :
    (cycleGraph 3).IsClique (Set.univ : Set (Fin 3)) := by
  intro u _ v _ hne
  rw [cycleGraph_adj]
  fin_cases u <;> fin_cases v <;> first | exact (hne rfl).elim | decide

/-- Negative witness: `cycleGraph 3` does not have OCP treewidth at most `0`. -/
theorem not_hasOCPTreewidthLe_cycleGraph_three_zero : ¬ (cycleGraph 3).HasOCPTreewidthLe 0 := by
  rintro ⟨n, T, β, α, hTD, _, hbags⟩
  obtain ⟨t, hsub⟩ := hTD.isTreeDecomposition.exists_subset_bag_of_isClique
    Set.finite_univ isClique_univ_cycleGraph_three
  have hβ : β t = Set.univ := Set.eq_univ_of_univ_subset hsub
  have hα_card : (α t).ncard = 0 := by
    have h0 := (hbags t).2 0 (HasOddCyclePacking.zero _)
    omega
  have hα_empty : α t = ∅ := (Set.ncard_eq_zero (hbags t).1).mp hα_card
  have hdiff : β t \ α t = Set.univ := by rw [hβ, hα_empty, Set.sdiff_empty]
  have h1 : (cycleGraph 3).HasOddCyclePacking 1 :=
    (cycleGraph 3).le_oddCyclePackingNum_iff 1 |>.mp
      (by rw [oddCyclePackingNum_cycleGraph_three])
  let e : cycleGraph 3 ≃g (cycleGraph 3).induce (β t \ α t) :=
    { toEquiv :=
        { toFun := fun v ↦ ⟨v, hdiff ▸ trivial⟩
          invFun := fun x ↦ x.1
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      map_rel_iff' := Iff.rfl }
  have hm : ((cycleGraph 3).induce (β t \ α t)).HasOddCyclePacking 1 :=
    (e.hasOddCyclePacking_iff).mp h1
  have hle := (hbags t).2 1 hm
  omega

/-- Exact OCP treewidth witness: `(cycleGraph 3).ocpTreewidth = 1`. -/
theorem ocpTreewidth_cycleGraph_three : (cycleGraph 3).ocpTreewidth = 1 := by
  have h1 : (cycleGraph 3).ocpTreewidth ≤ 1 :=
    ocpTreewidth_le_iff.mpr hasOCPTreewidthLe_cycleGraph_three_one
  have h0 : ¬ (cycleGraph 3).ocpTreewidth ≤ 0 :=
    fun h ↦ not_hasOCPTreewidthLe_cycleGraph_three_zero (ocpTreewidth_le_iff.mp h)
  omega

/-- Exact OCP treewidth witness: `(cycleGraph 4).ocpTreewidth = 0`. -/
theorem ocpTreewidth_cycleGraph_four : (cycleGraph 4).ocpTreewidth = 0 :=
  Nat.eq_zero_of_le_zero (ocpTreewidth_le_iff.mpr hasOCPTreewidthLe_cycleGraph_four_zero)

end Witnesses

end SimpleGraph
