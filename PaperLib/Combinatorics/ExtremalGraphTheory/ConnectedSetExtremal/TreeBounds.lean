module

public import PaperLib.Combinatorics.SimpleGraph.ConnectedVertexSet.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Star Graph Connected Sets, Rooted Upper Bound, and Folklore Tree Maximization

Sharp upper bounds for rooted and unrooted connected vertex set counts on finite simple graphs
and finite trees:

1. **Star graphs (`starGraph r`)**: exact characterization of `connectedSets` on `starGraph r`,
   explicit closed forms `2 ^ (|V| - 1)` at the center, `1 + 2 ^ (|V| - 2)` at any leaf, and
   `2 ^ (|V| - 1) + |V| - 1` globally, together with canonical isomorphisms
   `starGraphCongr` and `starGraphFinIso`.
2. **General rooted upper bound (`upperTr`)**: every finite simple graph `G` satisfies
   `G.rootedConnectedSetCount v ≤ 2 ^ (|V| - 1)`, with equality if and only if `v` is universal
   in `G` (`G.IsUniversal v`), and strict inequality whenever `G.degree v < |V| - 1`. For a
   finite tree `T`, equality holds if and only if `T = starGraph v` (equivalently, `T` is
   isomorphic to `starGraph 0` via an isomorphism sending `v` to `0`).
3. **Folklore tree maximization theorem**: every finite tree `T` satisfies
   `T.connectedSetCount ≤ 2 ^ (|V| - 1) + |V| - 1`, with equality if and only if `T = starGraph c`
   for some center `c : V` (equivalently, `T ≃g starGraph 0`), proved by leaf deletion and
   reduction to the rooted upper bound.
4. **Concrete witnesses**: separation between `starGraph (0 : Fin 4)` (`N = 11`, `N_0 = 8`,
   `N_1 = 5`) and `pathGraph 4` (`N = 10 < 11`, `N_1 = 6 < 8`).

## Main declarations

- **Star graphs**: `PaperLib.SimpleGraph.starGraphCongr`,
  `PaperLib.SimpleGraph.starGraphCongr_apply`, `PaperLib.SimpleGraph.starGraphFinIso`,
  `PaperLib.SimpleGraph.starGraphFinIso_apply_self`,
  `PaperLib.SimpleGraph.mem_connectedSets_starGraph_iff`,
  `PaperLib.SimpleGraph.mem_rootedConnectedSets_starGraph_center`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_starGraph_center`,
  `PaperLib.SimpleGraph.connectedSetCount_starGraph`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_starGraph_of_ne`.
- **General rooted upper bound**: `PaperLib.SimpleGraph.rootedConnectedSets_mono`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_mono`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_le_two_pow`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_eq_two_pow_iff_isUniversal`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_lt_two_pow_iff_not_isUniversal`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_lt_two_pow_iff_degree_lt`,
  `PaperLib.SimpleGraph.IsTree.rootedConnectedSetCount_eq_two_pow_iff`,
  `PaperLib.SimpleGraph.IsTree.rootedConnectedSetCount_eq_two_pow_iff_exists_iso`.
- **Folklore tree maximization**:
  `PaperLib.SimpleGraph.IsTree.connectedSetCount_le_starGraph`,
  `PaperLib.SimpleGraph.IsTree.connectedSetCount_eq_starGraph_iff`,
  `PaperLib.SimpleGraph.IsTree.connectedSetCount_eq_starGraph_iff_nonempty_iso`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.connectedSetCount_starGraph_fin_four`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_starGraph_fin_four_zero`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_starGraph_fin_four_one`,
  `PaperLib.SimpleGraph.connectedSetCount_pathGraph_fin_four`,
  `PaperLib.SimpleGraph.connectedSetCount_pathGraph_four_lt_starGraph_four`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_pathGraph_fin_four_one`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_pathGraph_four_lt`.

## References

- B. Bollobás, *Modern Graph Theory*, GTM 184, Springer, 1998, DOI `10.1007/978-1-4612-0619-4`.
- R. Diestel, *Graph Theory*, GTM 173, Springer, 2025, DOI `10.1007/978-3-662-70107-2`.
- R. E. Jamison, *On the average number of nodes in a subtree of a tree*, J. Combin. Theory Ser. B
  (1983), DOI `10.1016/0095-8956(83)90049-7`.
- L. A. Székely and H. Wang, *On subtrees of trees*, Adv. in Appl. Math. (2004),
  DOI `10.1016/j.aam.2004.07.002`.
- W. Yan and Y.-N. Yeh, *Enumeration of subtrees of trees*, Theoret. Comput. Sci. (2006),
  DOI `10.1016/j.tcs.2006.09.002`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Connected Vertex Sets and Isomorphisms of Star Graphs -/

section StarGraphs

/-- An equivalence `e : V ≃ W` induces a graph isomorphism `starGraph r ≃g starGraph (e r)`. -/
@[expose] def starGraphCongr {V W : Type*} (e : V ≃ W) (r : V) :
    starGraph r ≃g starGraph (e r) where
  toEquiv := e
  map_rel_iff' := by simp [starGraph_adj, e.injective.eq_iff]

/-- Evaluation of `starGraphCongr e r` on vertices agrees with `e`. -/
@[simp]
theorem starGraphCongr_apply {V W : Type*} (e : V ≃ W) (r x : V) :
    starGraphCongr e r x = e x := rfl

/-- Canonical isomorphism from `starGraph v` to `starGraph (0 : Fin (Fintype.card V))` sending `v`
to `0`. -/
@[expose] noncomputable def starGraphFinIso {V : Type*} [Fintype V] [Nonempty V] (v : V) :
    starGraph v ≃g starGraph (0 : Fin (Fintype.card V)) :=
  let e : V ≃ Fin (Fintype.card V) :=
    (Fintype.equivFin V).trans (Equiv.swap (Fintype.equivFin V v) 0)
  { toEquiv := e
    map_rel_iff' := by
      intro a b
      have he : ∀ x : V, e x = 0 ↔ x = v := fun x ↦ by
        have h0 : e v = 0 := by simp [e]
        rw [← h0, e.apply_eq_iff_eq]
      simp only [starGraph_adj, e.injective.ne_iff, he] }

/-- `starGraphFinIso v` maps the center `v` to `0`. -/
@[simp]
theorem starGraphFinIso_apply_self {V : Type*} [Fintype V] [Nonempty V] (v : V) :
    starGraphFinIso v v = 0 := by
  simp [starGraphFinIso]

/-- On `starGraph r`, the connected vertex sets are precisely the subsets containing `r` together
with all singletons `{v}`. -/
theorem mem_connectedSets_starGraph_iff {V : Type*} [Fintype V] {r : V} {U : Finset V} :
    U ∈ connectedSets (starGraph r) ↔ r ∈ U ∨ ∃ v : V, U = {v} := by
  refine ⟨fun hU ↦ ?_, fun h ↦ ?_⟩
  · by_cases hr : r ∈ U
    · exact Or.inl hr
    · have hbot : (starGraph r).induce (U : Set V) = ⊥ := by
        ext ⟨u, hu⟩ ⟨v, hv⟩
        simp only [induce_adj, starGraph_adj, bot_adj, iff_false, not_and, not_or]
        exact fun _ ↦ ⟨fun hur ↦ hr (hur ▸ hu), fun hvr ↦ hr (hvr ▸ hv)⟩
      have hUbot : U ∈ connectedSets (⊥ : SimpleGraph V) := by
        rw [mem_connectedSets, induce_bot, ← hbot]
        exact mem_connectedSets.mp hU
      exact Or.inr (mem_connectedSets_bot_iff.mp hUbot)
  · rcases h with hr | ⟨v, rfl⟩
    · rw [mem_connectedSets]
      refine Connected.of_isUniversal (v := ⟨r, hr⟩) fun ⟨w, hw⟩ hne ↦ ?_
      exact starGraph_center_adj (fun heq ↦ hne (Subtype.ext heq))
    · exact singleton_mem_connectedSets (starGraph r) v

/-- A vertex subset belongs to `rootedConnectedSets (starGraph r) r` if and only if it contains
`r`. -/
theorem mem_rootedConnectedSets_starGraph_center {V : Type*} [Fintype V] {r : V} {U : Finset V} :
    U ∈ rootedConnectedSets (starGraph r) r ↔ r ∈ U := by
  rw [mem_rootedConnectedSets_iff_mem_connectedSets, mem_connectedSets_starGraph_iff]
  exact ⟨fun ⟨_, hr⟩ ↦ hr, fun hr ↦ ⟨Or.inl hr, hr⟩⟩

private lemma rootedConnectedSets_starGraph_center_eq_top {V : Type*} [Fintype V] (r : V) :
    rootedConnectedSets (starGraph r) r = rootedConnectedSets (⊤ : SimpleGraph V) r := by
  ext U
  rw [mem_rootedConnectedSets_starGraph_center, mem_rootedConnectedSets_iff_mem_connectedSets,
    mem_connectedSets_top_iff]
  exact ⟨fun hr ↦ ⟨⟨r, hr⟩, hr⟩, fun ⟨_, hr⟩ ↦ hr⟩

/-- The center `r` of `starGraph r` belongs to `2 ^ (|V| - 1)` connected vertex sets. -/
@[simp]
theorem rootedConnectedSetCount_starGraph_center {V : Type*} [Fintype V] (r : V) :
    rootedConnectedSetCount (starGraph r) r = 2 ^ (Fintype.card V - 1) := by
  rw [rootedConnectedSetCount_def, rootedConnectedSets_starGraph_center_eq_top r,
    ← rootedConnectedSetCount_def, rootedConnectedSetCount_top]

/-- The star graph `starGraph r` on `V` has `2 ^ (|V| - 1) + |V| - 1` connected vertex sets. -/
theorem connectedSetCount_starGraph {V : Type*} [Fintype V] (r : V) :
    connectedSetCount (starGraph r) = 2 ^ (Fintype.card V - 1) + Fintype.card V - 1 := by
  classical
  let leaves : Finset (Finset V) :=
    (Finset.univ.erase r).map ⟨fun v : V ↦ ({v} : Finset V), Finset.singleton_injective⟩
  have hdisj : Disjoint (rootedConnectedSets (starGraph r) r) leaves := by
    refine Finset.disjoint_left.mpr fun U hroot hleaf ↦ ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hleaf
    exact (Finset.mem_erase.mp hv).1 (Finset.mem_singleton.mp
      (mem_rootedConnectedSets_starGraph_center.mp hroot)).symm
  have heq : connectedSets (starGraph r) =
      (rootedConnectedSets (starGraph r) r).disjUnion leaves hdisj := by
    ext U
    rw [Finset.mem_disjUnion, mem_connectedSets_starGraph_iff,
      mem_rootedConnectedSets_starGraph_center, Finset.mem_map]
    refine ⟨?_, ?_⟩
    · rintro (hr | ⟨v, rfl⟩)
      · exact Or.inl hr
      · by_cases hvr : v = r
        · subst hvr; exact Or.inl (Finset.mem_singleton_self v)
        · exact Or.inr ⟨v, Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩, rfl⟩
    · rintro (hr | ⟨v, _, rfl⟩)
      · exact Or.inl hr
      · exact Or.inr ⟨v, rfl⟩
  have hcardV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [connectedSetCount_def, heq, Finset.card_disjUnion, ← rootedConnectedSetCount_def,
    rootedConnectedSetCount_starGraph_center r]
  have hleaves : leaves.card = Fintype.card V - 1 := by simp [leaves]
  rw [hleaves]
  exact (Nat.add_sub_assoc hcardV _).symm

/-- Every non-center vertex `v ≠ r` of `starGraph r` belongs to `1 + 2 ^ (|V| - 2)` connected
vertex sets. -/
theorem rootedConnectedSetCount_starGraph_of_ne {V : Type*} [Fintype V] {r v : V} (hvr : v ≠ r) :
    rootedConnectedSetCount (starGraph r) v = 1 + 2 ^ (Fintype.card V - 2) := by
  classical
  let rest : Finset V := (Finset.univ.erase r).erase v
  let starPairs : Finset (Finset V) := rest.powerset.image (fun W ↦ insert r (insert v W))
  have hdisj : Disjoint ({{v}} : Finset (Finset V)) starPairs := by
    refine Finset.disjoint_left.mpr fun U h1 h2 ↦ ?_
    rw [Finset.mem_singleton] at h1
    obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp h2
    have hr : r ∈ ({v} : Finset V) := h1 ▸ Finset.mem_insert_self r _
    exact hvr (Finset.mem_singleton.mp hr).symm
  have heq : rootedConnectedSets (starGraph r) v =
      ({{v}} : Finset (Finset V)).disjUnion starPairs hdisj := by
    ext U
    rw [Finset.mem_disjUnion, mem_rootedConnectedSets_iff_mem_connectedSets,
      mem_connectedSets_starGraph_iff, Finset.mem_singleton, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨hr | ⟨w, rfl⟩, hvU⟩
      · refine Or.inr ⟨(U.erase r).erase v, Finset.mem_powerset.mpr fun z hz ↦ ?_, ?_⟩
        · have hz1 := Finset.mem_erase.mp hz
          have hz2 := Finset.mem_erase.mp hz1.2
          exact Finset.mem_erase.mpr ⟨hz1.1, Finset.mem_erase.mpr ⟨hz2.1, Finset.mem_univ z⟩⟩
        · ext z
          simp only [Finset.mem_insert, Finset.mem_erase]
          by_cases hzr : z = r
          · subst hzr; simp [hr]
          · by_cases hzv : z = v
            · subst hzv; simp [hvU]
            · simp [hzr, hzv]
      · rw [Finset.mem_singleton.mp hvU]
        exact Or.inl rfl
    · rintro (rfl | ⟨W, _, rfl⟩)
      · exact ⟨Or.inr ⟨v, rfl⟩, Finset.mem_singleton_self v⟩
      · exact ⟨Or.inl (Finset.mem_insert_self r _),
          Finset.mem_insert_of_mem (Finset.mem_insert_self v _)⟩
  have hinj : Set.InjOn (fun W : Finset V ↦ insert r (insert v W))
      (rest.powerset : Set (Finset V)) := by
    intro A hA B hB hAB
    have hrA : r ∉ A := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_powerset.mp hA h)).2).1 rfl
    have hvA : v ∉ A := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hA h)).1 rfl
    have hrB : r ∉ B := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_powerset.mp hB h)).2).1 rfl
    have hvB : v ∉ B := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hB h)).1 rfl
    have h1 := congrArg (fun S : Finset V ↦ (S.erase r).erase v) hAB
    simpa [Finset.erase_insert_of_ne hvr, hrA, hvA, hrB, hvB] using h1
  have hrest : rest.card = Fintype.card V - 2 := by
    have hvmem : v ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩
    rw [Finset.card_erase_of_mem hvmem, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Nat.sub_sub]
  rw [rootedConnectedSetCount_def, heq, Finset.card_disjUnion, Finset.card_singleton,
    Finset.card_image_of_injOn hinj, Finset.card_powerset, hrest]

end StarGraphs

/-! ### 2. General Rooted Upper Bound and Star Rigidity for Trees -/

section RootedUpperBound

/-- Enlarging the edge set (`G ≤ H`) enlarges the rooted connected vertex set family at `v`. -/
theorem rootedConnectedSets_mono {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hle : G ≤ H) (v : V) : rootedConnectedSets G v ⊆ rootedConnectedSets H v := by
  intro U hU
  obtain ⟨hU', hv⟩ := mem_rootedConnectedSets_iff_mem_connectedSets.mp hU
  exact mem_rootedConnectedSets_iff_mem_connectedSets.mpr ⟨connectedSets_mono hle hU', hv⟩

/-- Enlarging the edge set (`G ≤ H`) can only increase `N(G, v)`. -/
theorem rootedConnectedSetCount_mono {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hle : G ≤ H) (v : V) : rootedConnectedSetCount G v ≤ rootedConnectedSetCount H v := by
  rw [rootedConnectedSetCount_def, rootedConnectedSetCount_def]
  exact Finset.card_le_card (rootedConnectedSets_mono hle v)

/-- Every vertex `v` of a finite simple graph `G` belongs to at most `2 ^ (|V| - 1)` connected
vertex sets. -/
theorem rootedConnectedSetCount_le_two_pow {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    rootedConnectedSetCount G v ≤ 2 ^ (Fintype.card V - 1) := by
  calc
    rootedConnectedSetCount G v ≤ rootedConnectedSetCount (⊤ : SimpleGraph V) v :=
      rootedConnectedSetCount_mono le_top v
    _ = 2 ^ (Fintype.card V - 1) := rootedConnectedSetCount_top v

/-- A vertex `v` of a finite simple graph `G` achieves `N(G, v) = 2 ^ (|V| - 1)` if and only if
`v` is universal in `G` (`G.IsUniversal v`). -/
theorem rootedConnectedSetCount_eq_two_pow_iff_isUniversal {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) :
    rootedConnectedSetCount G v = 2 ^ (Fintype.card V - 1) ↔ G.IsUniversal v := by
  classical
  refine ⟨fun heq ↦ fun w hvw ↦ ?_, fun hv ↦ ?_⟩
  · have hsub : rootedConnectedSets G v ⊆ rootedConnectedSets (⊤ : SimpleGraph V) v :=
      rootedConnectedSets_mono le_top v
    have hcard : (rootedConnectedSets (⊤ : SimpleGraph V) v).card ≤
        (rootedConnectedSets G v).card := by
      rw [← rootedConnectedSetCount_def, ← rootedConnectedSetCount_def, heq,
        rootedConnectedSetCount_top]
    have heq_sets : rootedConnectedSets G v = rootedConnectedSets (⊤ : SimpleGraph V) v :=
      Finset.eq_of_subset_of_card_le hsub hcard
    have hpair_top : ({v, w} : Finset V) ∈ rootedConnectedSets (⊤ : SimpleGraph V) v :=
      mem_rootedConnectedSets_iff_mem_connectedSets.mpr
        ⟨mem_connectedSets_top_iff.mpr ⟨v, Finset.mem_insert_self v _⟩,
          Finset.mem_insert_self v _⟩
    have hpair : ({v, w} : Finset V) ∈ rootedConnectedSets G v := heq_sets ▸ hpair_top
    let a : (({v, w} : Finset V) : Set V) := ⟨v, by simp⟩
    let b : (({v, w} : Finset V) : Set V) := ⟨w, by simp⟩
    obtain ⟨p⟩ := (mem_rootedConnectedSets.mp hpair).1 a b
    have hab : a ≠ b := fun h ↦ hvw (congrArg Subtype.val h)
    have hadj := p.adj_snd (Walk.not_nil_of_ne hab)
    have hp_mem : p.snd.1 ∈ ({v, w} : Finset V) := p.snd.2
    rcases Finset.mem_insert.mp hp_mem with hyv | hyw
    · exact absurd hyv.symm (fun h ↦ hadj.ne (Subtype.ext h))
    · rw [Finset.mem_singleton] at hyw
      exact hyw ▸ hadj
  · have hle := rootedConnectedSetCount_mono (starGraph_le_iff.mpr hv) v
    rw [rootedConnectedSetCount_starGraph_center] at hle
    exact le_antisymm (rootedConnectedSetCount_le_two_pow G v) hle

/-- A vertex `v` of a finite simple graph `G` satisfies `N(G, v) < 2 ^ (|V| - 1)` if and only if
`v` is not universal in `G`. -/
theorem rootedConnectedSetCount_lt_two_pow_iff_not_isUniversal {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) :
    rootedConnectedSetCount G v < 2 ^ (Fintype.card V - 1) ↔ ¬ G.IsUniversal v := by
  rw [lt_iff_le_and_ne, ne_eq, rootedConnectedSetCount_eq_two_pow_iff_isUniversal]
  exact ⟨fun ⟨_, hne⟩ ↦ hne, fun hne ↦ ⟨rootedConnectedSetCount_le_two_pow G v, hne⟩⟩

/-- A vertex `v` of a finite simple graph `G` satisfies `N(G, v) < 2 ^ (|V| - 1)` if and only if
`G.degree v < |V| - 1`. -/
theorem rootedConnectedSetCount_lt_two_pow_iff_degree_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    rootedConnectedSetCount G v < 2 ^ (Fintype.card V - 1) ↔ G.degree v < Fintype.card V - 1 := by
  rw [rootedConnectedSetCount_lt_two_pow_iff_not_isUniversal, degree_lt_card_sub_one]

/-- A finite tree `T` attains `N(T, v) = 2 ^ (|V| - 1)` at a vertex `v` if and only if `T` is
the star graph `starGraph v` centered at `v`. -/
theorem IsTree.rootedConnectedSetCount_eq_two_pow_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (v : V) :
    rootedConnectedSetCount T v = 2 ^ (Fintype.card V - 1) ↔ T = starGraph v := by
  refine ⟨fun heq ↦ ?_, fun hstar ↦ ?_⟩
  · have hv : T.IsUniversal v := (rootedConnectedSetCount_eq_two_pow_iff_isUniversal T v).mp heq
    exact eq_starGraph_of_isUniversal_of_cliqueFree_three hv hT.isAcyclic.cliqueFree_three
  · rw [hstar, rootedConnectedSetCount_starGraph_center]

/-- A finite tree `T` attains `N(T, v) = 2 ^ (|V| - 1)` at `v` if and only if there is an
isomorphism `T ≃g starGraph (0 : Fin |V|)` mapping `v` to `0`. -/
theorem IsTree.rootedConnectedSetCount_eq_two_pow_iff_exists_iso {V : Type*} [Fintype V]
    [Nonempty V] {T : SimpleGraph V} (hT : T.IsTree) (v : V) :
    rootedConnectedSetCount T v = 2 ^ (Fintype.card V - 1) ↔
      ∃ φ : T ≃g starGraph (0 : Fin (Fintype.card V)), φ v = 0 := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
  · have hstar : T = starGraph v := (IsTree.rootedConnectedSetCount_eq_two_pow_iff hT v).mp heq
    subst hstar
    exact ⟨starGraphFinIso v, starGraphFinIso_apply_self v⟩
  · rw [Iso.rootedConnectedSetCount_eq φ v, hφ, rootedConnectedSetCount_starGraph_center,
      Fintype.card_fin]

end RootedUpperBound

/-! ### 3. Folklore Tree Maximization Theorem -/

section FolkloreTreeMax

private lemma connectedSetCount_eq_induce_compl_add_rooted {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V) :
    connectedSetCount G =
      connectedSetCount (G.induce ({x}ᶜ : Set V)) + rootedConnectedSetCount G x := by
  classical
  have hdisj : Disjoint (rootedConnectedSets G x) ((connectedSets G).filter (x ∉ ·)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (mem_rootedConnectedSets.mp h1).2
  have heq : connectedSets G =
      (rootedConnectedSets G x).disjUnion ((connectedSets G).filter (x ∉ ·)) hdisj := by
    ext U
    rw [Finset.mem_disjUnion, mem_rootedConnectedSets_iff_mem_connectedSets, Finset.mem_filter]
    by_cases hx : x ∈ U <;> simp [hx]
  let eSub : {U : Finset V // U ∈ connectedSets G ∧ (U : Set V) ⊆ ({x}ᶜ : Set V)} ≃
      {U : Finset V // U ∈ (connectedSets G).filter (x ∉ ·)} :=
    Equiv.subtypeEquivRight fun U ↦ by
      rw [Finset.mem_filter, Set.subset_compl_singleton_iff, Finset.mem_coe]
  let eTot : connectedSets (G.induce ({x}ᶜ : Set V)) ≃
      {U : Finset V // U ∈ (connectedSets G).filter (x ∉ ·)} :=
    (connectedSetsInduceEquiv G ({x}ᶜ : Set V)).trans eSub
  have hcard : ((connectedSets G).filter (x ∉ ·)).card =
      connectedSetCount (G.induce ({x}ᶜ : Set V)) := by
    rw [connectedSetCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
    exact (Fintype.card_congr eTot).symm
  rw [connectedSetCount_def, heq, Finset.card_disjUnion, ← rootedConnectedSetCount_def, hcard,
    add_comm]

private lemma rootedConnectedSetCount_eq_one_add_of_degree_eq_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (hx : G.degree x = 1) (hxy : G.Adj x y) :
    rootedConnectedSetCount G x =
      1 + rootedConnectedSetCount (G.induce ({x}ᶜ : Set V)) ⟨y, hxy.ne.symm⟩ := by
  classical
  have hy_uniq : ∀ w : V, G.Adj x w → w = y := by
    obtain ⟨y₀, _, hy₀_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
    have hy_eq : y = y₀ := hy₀_uniq y hxy
    exact fun w hw ↦ (hy₀_uniq w hw).trans hy_eq.symm
  let emb : Finset ({z : V // z ∈ ({x}ᶜ : Set V)}) ↪ Finset V :=
    ⟨fun W ↦ insert x (W.map (Function.Embedding.subtype _)), fun A B hAB ↦ by
      have hxA : x ∉ A.map (Function.Embedding.subtype _) := fun h ↦ by
        obtain ⟨z, _, hzx⟩ := Finset.mem_map.mp h
        exact z.2 hzx
      have hxB : x ∉ B.map (Function.Embedding.subtype _) := fun h ↦ by
        obtain ⟨z, _, hzx⟩ := Finset.mem_map.mp h
        exact z.2 hzx
      have hmap := congrArg (fun S : Finset V ↦ S.erase x) hAB
      rw [Finset.erase_insert hxA, Finset.erase_insert hxB] at hmap
      exact Finset.map_injective _ hmap⟩
  let y' : ({x}ᶜ : Set V) := ⟨y, hxy.ne.symm⟩
  have hdisj : Disjoint ({{x}} : Finset (Finset V))
      ((rootedConnectedSets (G.induce ({x}ᶜ : Set V)) y').map emb) := by
    refine Finset.disjoint_left.mpr fun U h1 h2 ↦ ?_
    rw [Finset.mem_singleton] at h1
    obtain ⟨W, hW, rfl⟩ := Finset.mem_map.mp h2
    have hyW : y ∈ emb W := Finset.mem_insert_of_mem
      (Finset.mem_map.mpr ⟨y', (mem_rootedConnectedSets.mp hW).2, rfl⟩)
    rw [h1, Finset.mem_singleton] at hyW
    exact hxy.ne hyW.symm
  have heq : rootedConnectedSets G x =
      ({{x}} : Finset (Finset V)).disjUnion
        ((rootedConnectedSets (G.induce ({x}ᶜ : Set V)) y').map emb) hdisj := by
    ext U
    rw [Finset.mem_disjUnion, Finset.mem_singleton, Finset.mem_map]
    refine ⟨fun hU ↦ ?_, ?_⟩
    · obtain ⟨hUconn, hxU⟩ := mem_rootedConnectedSets.mp hU
      by_cases hUx : U = {x}
      · exact Or.inl hUx
      · have hne_mem : ∃ z ∈ U, z ≠ x := by
          by_contra hall
          push Not at hall
          exact hUx (Finset.eq_singleton_iff_unique_mem.mpr ⟨hxU, hall⟩)
        obtain ⟨z, hzU, hzx⟩ := hne_mem
        let ax : (U : Set V) := ⟨x, hxU⟩
        let az : (U : Set V) := ⟨z, hzU⟩
        obtain ⟨p⟩ := hUconn ax az
        have hxz : ax ≠ az := fun h ↦ hzx (congrArg Subtype.val h).symm
        have hadj := p.adj_snd (Walk.not_nil_of_ne hxz)
        have hyU : y ∈ U := (hy_uniq p.snd.1 hadj) ▸ p.snd.2
        let W : Finset ({z : V // z ∈ ({x}ᶜ : Set V)}) := Finset.univ.filter fun w ↦ w.1 ∈ U
        have hembW : emb W = U := by
          ext v
          change v ∈ insert x (W.map (Function.Embedding.subtype _)) ↔ v ∈ U
          rw [Finset.mem_insert, Finset.mem_map]
          refine ⟨?_, fun hvU ↦ ?_⟩
          · rintro (rfl | ⟨w, hwU, rfl⟩)
            · exact hxU
            · exact (Finset.mem_filter.mp hwU).2
          · by_cases hvx : v = x
            · exact Or.inl hvx
            · exact Or.inr ⟨⟨v, hvx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU⟩, rfl⟩
        refine Or.inr ⟨W, mem_rootedConnectedSets.mpr ⟨?_, ?_⟩, hembW⟩
        · let H : SimpleGraph (U : Set V) := G.induce (U : Set V)
          have hHdeg : H.degree ⟨x, hxU⟩ = 1 := by
            refine degree_eq_one_iff_existsUnique_adj.mpr ⟨⟨y, hyU⟩, hxy, fun w hw ↦ ?_⟩
            exact Subtype.ext (hy_uniq w.1 hw)
          have hHcompl : (H.induce ({⟨x, hxU⟩}ᶜ : Set (U : Set V))).Connected :=
            hUconn.induce_compl_singleton_of_degree_eq_one hHdeg
          have himg : Subtype.val '' ({⟨x, hxU⟩}ᶜ : Set (U : Set V)) =
              ((U.erase x : Finset V) : Set V) := by
            ext v
            simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff,
              Finset.mem_coe, Finset.mem_erase, Subtype.exists]
            refine ⟨?_, fun ⟨hvx, hvU⟩ ↦ ?_⟩
            · rintro ⟨w, hwU, hne, rfl⟩
              exact ⟨fun h ↦ hne (Subtype.ext h), hwU⟩
            · exact ⟨v, hvU, fun h ↦ hvx (congrArg Subtype.val h), rfl⟩
          have hUerase : (G.induce ((U.erase x : Finset V) : Set V)).Connected := by
            rw [← himg, ← induce_induce_connected_iff]
            exact hHcompl
          have hW_pre : (W : Set ({z : V // z ∈ ({x}ᶜ : Set V)})) =
              Subtype.val ⁻¹' ((U.erase x : Finset V) : Set V) := by
            ext ⟨v, hvx⟩
            simp [W]
          have hsub : ((U.erase x : Finset V) : Set V) ⊆ ({x}ᶜ : Set V) := fun v hv ↦
            (Finset.mem_erase.mp (Finset.mem_coe.mp hv)).1
          rw [hW_pre, ← induce_connected_iff_of_subset hsub]
          exact hUerase
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyU⟩
    · rintro (rfl | ⟨W, hW, rfl⟩)
      · exact singleton_mem_rootedConnectedSets_self G x
      · obtain ⟨hWconn, hyW⟩ := mem_rootedConnectedSets.mp hW
        refine mem_rootedConnectedSets.mpr ⟨?_, Finset.mem_insert_self x _⟩
        have hmap_conn :
            (G.induce ((W.map (Function.Embedding.subtype _) : Finset V) : Set V)).Connected := by
          rw [Finset.coe_map, Function.Embedding.coe_subtype, ← induce_induce_connected_iff]
          exact hWconn
        have hcoe : ((emb W : Finset V) : Set V) =
            ((W.map (Function.Embedding.subtype _) : Finset V) : Set V) ∪ {x} := by
          change ((insert x (W.map (Function.Embedding.subtype _)) : Finset V) : Set V) =
            ((W.map (Function.Embedding.subtype _) : Finset V) : Set V) ∪ {x}
          rw [Finset.coe_insert, Set.insert_eq, Set.union_comm]
        rw [hcoe]
        exact connected_induce_union hmap_conn.preconnected
          (isConnectedSet_iff.mp (isConnectedSet_singleton G x)).preconnected
          (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨y', hyW, rfl⟩)) rfl hxy.symm
  rw [rootedConnectedSetCount_def, heq, Finset.card_disjUnion, Finset.card_singleton,
    Finset.card_map, ← rootedConnectedSetCount_def]

private lemma connectedSetCount_eq_induce_compl_add_of_degree_eq_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (hx : G.degree x = 1) (hxy : G.Adj x y) :
    connectedSetCount G =
      connectedSetCount (G.induce ({x}ᶜ : Set V)) + 1 +
        rootedConnectedSetCount (G.induce ({x}ᶜ : Set V)) ⟨y, hxy.ne.symm⟩ := by
  rw [connectedSetCount_eq_induce_compl_add_rooted G x,
    rootedConnectedSetCount_eq_one_add_of_degree_eq_one hx hxy, add_assoc]

private lemma isTree_connectedSetCount_spec :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] {T : SimpleGraph V},
      Fintype.card V = n → T.IsTree →
        connectedSetCount T ≤ 2 ^ (n - 1) + n - 1 ∧
        (connectedSetCount T = 2 ^ (n - 1) + n - 1 → ∃ c : V, T = starGraph c) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ T hcard hT
    have hnonempty : Nonempty V := hT.connected.nonempty
    have hpos : 0 < n := hcard ▸ Fintype.card_pos
    rcases le_or_gt n 1 with hn1 | hn2
    · have hn_eq : n = 1 := by omega
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hc : ∃ c : V, T = starGraph c := ⟨hnonempty.some, by
        ext u v
        simp [Subsingleton.elim u v]⟩
      obtain ⟨c, hc_eq⟩ := hc
      have hcnt : connectedSetCount T = 1 := by
        rw [hc_eq, connectedSetCount_starGraph c, hcard, hn_eq]
        decide
      rw [hn_eq, hcnt]
      exact ⟨by decide, fun _ ↦ ⟨c, hc_eq⟩⟩
    · classical
      have hnontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x, hx⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨y, hxy, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
      let W : Set V := {x}ᶜ
      let T' : SimpleGraph W := T.induce W
      let y' : W := ⟨y, hxy.ne.symm⟩
      have hT' : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hx, hT.isAcyclic.induce W⟩
      have hcardW : Fintype.card W = n - 1 := by
        have hfin : Fintype.card W = (Finset.univ.erase x).card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr ⟨fun w ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩⟩,
            fun w ↦ ⟨w.1, (Finset.mem_erase.mp w.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [hfin, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]
      have hle' := (ih (n - 1) (by omega) hcardW hT').1
      have hroot' := rootedConnectedSetCount_le_two_pow T' y'
      rw [hcardW] at hroot'
      have hdecomp := connectedSetCount_eq_induce_compl_add_of_degree_eq_one hx hxy
      change connectedSetCount T =
          connectedSetCount T' + 1 + rootedConnectedSetCount T' y' at hdecomp
      have hpow : 2 ^ (n - 1) = 2 ^ (n - 2) + 2 ^ (n - 2) := by
        rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, mul_two]
      have hpow1 : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ _ (by norm_num)
      have hsub : n - 1 - 1 = n - 2 := by omega
      rw [hsub] at hle' hroot'
      refine ⟨by omega, fun heq ↦ ?_⟩
      have hroot_eq : rootedConnectedSetCount T' y' = 2 ^ (Fintype.card W - 1) := by
        rw [hcardW, hsub]
        omega
      have hT'_star : T' = starGraph y' :=
        (IsTree.rootedConnectedSetCount_eq_two_pow_iff hT' y').mp hroot_eq
      have hy_uni : T.IsUniversal y := by
        intro w hyw
        by_cases hwx : w = x
        · exact hwx ▸ hxy.symm
        · have hadj' : (starGraph y').Adj y' ⟨w, hwx⟩ :=
            starGraph_center_adj (fun heq_w ↦ hyw (congrArg Subtype.val heq_w))
          rw [← hT'_star] at hadj'
          exact hadj'
      exact ⟨y, eq_starGraph_of_isUniversal_of_cliqueFree_three hy_uni
        hT.isAcyclic.cliqueFree_three⟩

/-- Folklore tree maximization theorem: every finite tree `T` on `V` has at most
`2 ^ (|V| - 1) + |V| - 1` connected vertex sets. -/
theorem IsTree.connectedSetCount_le_starGraph {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    connectedSetCount T ≤ 2 ^ (Fintype.card V - 1) + Fintype.card V - 1 :=
  (isTree_connectedSetCount_spec (Fintype.card V) rfl hT).1

/-- A finite tree `T` on `V` attains the maximum connected vertex set count
`2 ^ (|V| - 1) + |V| - 1` if and only if `T = starGraph c` for some center vertex `c : V`. -/
theorem IsTree.connectedSetCount_eq_starGraph_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    connectedSetCount T = 2 ^ (Fintype.card V - 1) + Fintype.card V - 1 ↔
      ∃ c : V, T = starGraph c :=
  ⟨(isTree_connectedSetCount_spec (Fintype.card V) rfl hT).2,
    fun ⟨c, hc⟩ ↦ hc ▸ connectedSetCount_starGraph c⟩

/-- A finite tree `T` on `V` attains `N(T) = 2 ^ (|V| - 1) + |V| - 1` if and only if `T` is
isomorphic to `starGraph (0 : Fin |V|)`. -/
theorem IsTree.connectedSetCount_eq_starGraph_iff_nonempty_iso {V : Type*} [Fintype V] [Nonempty V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    connectedSetCount T = 2 ^ (Fintype.card V - 1) + Fintype.card V - 1 ↔
      Nonempty (T ≃g starGraph (0 : Fin (Fintype.card V))) := by
  rw [IsTree.connectedSetCount_eq_starGraph_iff hT]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨hc ▸ starGraphFinIso c⟩, fun ⟨φ⟩ ↦ ?_⟩
  have heq : connectedSetCount T = 2 ^ (Fintype.card V - 1) + Fintype.card V - 1 := by
    rw [Iso.connectedSetCount_eq φ, connectedSetCount_starGraph, Fintype.card_fin]
  exact (IsTree.connectedSetCount_eq_starGraph_iff hT).mp heq

end FolkloreTreeMax

/-! ### 4. Concrete Witnesses on Four Vertices -/

section Witnesses

/-- The `4`-vertex star graph `starGraph (0 : Fin 4)` has `11` connected vertex sets. -/
theorem connectedSetCount_starGraph_fin_four :
    connectedSetCount (starGraph (0 : Fin 4)) = 11 := by
  rw [connectedSetCount_starGraph, Fintype.card_fin]
  norm_num

/-- The center `0` of `starGraph (0 : Fin 4)` belongs to `8` connected vertex sets. -/
theorem rootedConnectedSetCount_starGraph_fin_four_zero :
    rootedConnectedSetCount (starGraph (0 : Fin 4)) 0 = 8 := by
  rw [rootedConnectedSetCount_starGraph_center, Fintype.card_fin]
  norm_num

/-- Every leaf (e.g. `1`) of `starGraph (0 : Fin 4)` belongs to `5` connected vertex sets. -/
theorem rootedConnectedSetCount_starGraph_fin_four_one :
    rootedConnectedSetCount (starGraph (0 : Fin 4)) 1 = 5 := by
  rw [rootedConnectedSetCount_starGraph_of_ne (by decide : (1 : Fin 4) ≠ 0), Fintype.card_fin]
  norm_num

/-- The `4`-vertex path graph `pathGraph 4` has `10` connected vertex sets. -/
theorem connectedSetCount_pathGraph_fin_four : connectedSetCount (pathGraph 4) = 10 := by
  rw [connectedSetCount_pathGraph 4]
  decide

/-- Among `4`-vertex trees, `pathGraph 4` has strictly fewer connected vertex sets than
`starGraph (0 : Fin 4)` (`10 < 11`). -/
theorem connectedSetCount_pathGraph_four_lt_starGraph_four :
    connectedSetCount (pathGraph 4) < connectedSetCount (starGraph (0 : Fin 4)) := by
  rw [connectedSetCount_pathGraph_fin_four, connectedSetCount_starGraph_fin_four]
  omega

/-- Vertex `1` of `pathGraph 4` belongs to `6` connected vertex sets. -/
theorem rootedConnectedSetCount_pathGraph_fin_four_one :
    rootedConnectedSetCount (pathGraph 4) 1 = 6 := by
  rw [rootedConnectedSetCount_pathGraph]
  norm_num

/-- At vertex `1` of `pathGraph 4`, `N(P_4, 1) = 6 < 8 = N(K_{1, 3}, 0)`. -/
theorem rootedConnectedSetCount_pathGraph_four_lt :
    rootedConnectedSetCount (pathGraph 4) 1 <
      rootedConnectedSetCount (starGraph (0 : Fin 4)) 0 := by
  rw [rootedConnectedSetCount_pathGraph_fin_four_one,
    rootedConnectedSetCount_starGraph_fin_four_zero]
  omega

end Witnesses

end PaperLib.SimpleGraph
