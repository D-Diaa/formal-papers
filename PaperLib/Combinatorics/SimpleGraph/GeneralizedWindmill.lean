module

public import PaperLib.Combinatorics.ExtremalGraphTheory.CycleMultiples
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Tactic.Ring

/-!
# Clique Unions and Generalized Windmill Graphs

This module develops spanning cliques on subsets of a vertex type (`SimpleGraph.cliqueOn`),
connectivity and distance bounds for overlapping clique unions, and the generalized windmill graph
of type 1 (`SimpleGraph.generalizedWindmill`, following Kooij, *Linear Algebra Appl.* 565 (2019),
25–46), together with its structural invariants, blade-clique decomposition, classical odd-order
windmill bridge, and intrinsic partition isomorphism.

## Main declarations

* `SimpleGraph.cliqueOn`, `SimpleGraph.cliqueOn_adj`, `SimpleGraph.induce_cliqueOn`,
  `SimpleGraph.sup_cliqueOn_adj`, `SimpleGraph.iSup_cliqueOn_adj`:
  spanning clique $K_S$ on a subset $S \subseteq V$ with vertices outside $S$ isolated, together
  with lattice and induced-subgraph identities.
* `SimpleGraph.edist_iSup_cliqueOn_le_two_of_hub`, `SimpleGraph.connected_iSup_cliqueOn_of_hub`,
  `SimpleGraph.edist_sup_iSup_cliqueOn_le_two`, `SimpleGraph.connected_sup_iSup_cliqueOn`:
  walk-length-two upper bounds and connectivity criteria for indexed and core-augmented clique
  unions sharing a hub.
* `SimpleGraph.generalizedWindmill`, `SimpleGraph.generalizedWindmill_adj`,
  `SimpleGraph.generalizedWindmillCongr`:
  canonical generalized windmill graph $W(K_P, C, \iota)$ on `C ⊕ (ι × P)` with central core `C`,
  blade index type `ι`, and blade-tip type `P`, together with congruence under equivalences.
* `SimpleGraph.isUniversal_generalizedWindmill_inl`, `SimpleGraph.connected_generalizedWindmill`,
  `SimpleGraph.edist_generalizedWindmill_le_two`,
  `SimpleGraph.edist_generalizedWindmill_inr_inr_of_ne`,
  `SimpleGraph.ediam_generalizedWindmill`, `SimpleGraph.diam_generalizedWindmill`,
  `SimpleGraph.not_connected_generalizedWindmill_of_isEmpty`:
  universal core vertices, connectivity whenever `C` is nonempty, exact distance and diameter $2$
  between distinct blades, and disconnectedness sharpness when `C` is empty.
* `SimpleGraph.windmillBladeSet`, `SimpleGraph.induce_windmillBladeSet`,
  `SimpleGraph.induceWindmillBladeSetIsoTop`,
  `SimpleGraph.windmillBladeSet_inter_of_ne`,
  `SimpleGraph.generalizedWindmill_eq_iSup_cliqueOn_windmillBladeSet`:
  blade vertex sets, induced complete subgraphs $K_{C \oplus P}$, pairwise core intersection, and
  presentation of `generalizedWindmill C ι P` as the supremum of its blade cliques.
* `SimpleGraph.generalizedWindmillUnitFinBoolIsoWindmillGraph`,
  `SimpleGraph.card_generalizedWindmill_verts`, `SimpleGraph.degree_generalizedWindmill_inl`,
  `SimpleGraph.degree_generalizedWindmill_inr`,
  `SimpleGraph.two_mul_card_edgeFinset_generalizedWindmill`,
  `SimpleGraph.card_edgeFinset_generalizedWindmill`:
  explicit isomorphism identifying `generalizedWindmill Unit (Fin t) Bool` with the classical
  windmill graph `windmillGraph (2 * t + 1)`, and exact finite vertex, degree, and edge counts.
* `SimpleGraph.generalizedWindmillIsoOfPartition`:
  intrinsic graph isomorphism `generalizedWindmill U ι P ≃g G` from a disjoint partition of `V`
  into a central core `U` and `P`-indexed blades `B i` with windmill adjacency.
-/

@[expose] public section

open scoped Function

namespace SimpleGraph

/-! ### Spanning cliques and overlapping clique unions -/

section CliqueOn

variable {V : Type*}

/-- The spanning clique $K_S$ on a subset `S : Set V`, viewed as a simple graph on `V` in which two
distinct vertices are adjacent if and only if both belong to `S` (and all vertices outside `S` are
isolated). -/
def cliqueOn (S : Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ∈ S ∧ v ∈ S
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `SimpleGraph.cliqueOn`. -/
theorem cliqueOn_def (S : Set V) :
    cliqueOn S =
      { Adj := fun u v ↦ u ≠ v ∧ u ∈ S ∧ v ∈ S
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } :=
  rfl

@[simp, grind =]
theorem cliqueOn_adj {S : Set V} {u v : V} :
    (cliqueOn S).Adj u v ↔ u ≠ v ∧ u ∈ S ∧ v ∈ S :=
  Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.cliqueOn`. -/
instance instDecidableRelCliqueOnAdj (S : Set V) [DecidableEq V] [DecidablePred (· ∈ S)] :
    DecidableRel (cliqueOn S).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u ∈ S ∧ v ∈ S))

@[simp]
theorem cliqueOn_univ : cliqueOn (Set.univ : Set V) = ⊤ := by
  ext u v
  simp

@[simp]
theorem cliqueOn_empty : cliqueOn (∅ : Set V) = ⊥ := by
  ext u v
  simp

/-- A subset `S` is a clique in `cliqueOn S`. -/
theorem isClique_cliqueOn_self (S : Set V) : (cliqueOn S).IsClique S :=
  fun _ hu _ hv hne ↦ ⟨hne, hu, hv⟩

@[simp]
theorem induce_cliqueOn (S : Set V) : (cliqueOn S).induce S = ⊤ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp [hu, hv, Subtype.ext_iff]

/-- Inclusion of vertex subsets induces subgraph inclusion of spanning cliques. -/
theorem cliqueOn_mono {S T : Set V} (h : S ⊆ T) : cliqueOn S ≤ cliqueOn T :=
  fun _ _ ⟨hne, hu, hv⟩ ↦ ⟨hne, h hu, h hv⟩

/-- Two vertices are adjacent in `cliqueOn S ⊔ cliqueOn T` if and only if they are distinct and
both lie in `S` or both lie in `T`. -/
@[grind =]
theorem sup_cliqueOn_adj {S T : Set V} {u v : V} :
    (cliqueOn S ⊔ cliqueOn T).Adj u v ↔ u ≠ v ∧ (u ∈ S ∧ v ∈ S ∨ u ∈ T ∧ v ∈ T) := by
  simp only [sup_adj, cliqueOn_adj]
  tauto

/-- Two vertices are adjacent in `⨆ i, cliqueOn (S i)` if and only if they are distinct and belong
to a common `S i`. -/
theorem iSup_cliqueOn_adj {ι : Type*} {S : ι → Set V} {u v : V} :
    (⨆ i, cliqueOn (S i)).Adj u v ↔ u ≠ v ∧ ∃ i, u ∈ S i ∧ v ∈ S i := by
  simp only [iSup_adj, cliqueOn_adj]
  exact ⟨fun ⟨i, hne, hu, hv⟩ ↦ ⟨hne, i, hu, hv⟩, fun ⟨hne, i, hu, hv⟩ ↦ ⟨i, hne, hu, hv⟩⟩

/-- In a covering family of cliques `(S i)` sharing a common hub `v₀`, every pair of vertices lies
at extended distance at most `2` in `⨆ i, cliqueOn (S i)`. -/
theorem edist_iSup_cliqueOn_le_two_of_hub {ι : Type*} {S : ι → Set V}
    (hcov : (⋃ i, S i) = Set.univ) {v₀ : V} (hhub : ∀ i, v₀ ∈ S i) (u v : V) :
    (⨆ i, cliqueOn (S i)).edist u v ≤ 2 := by
  by_cases huv : u = v
  · simp [huv]
  have hu : u ∈ ⋃ i, S i := hcov ▸ Set.mem_univ u
  have hv : v ∈ ⋃ i, S i := hcov ▸ Set.mem_univ v
  rcases Set.mem_iUnion.mp hu with ⟨i, hui⟩
  rcases Set.mem_iUnion.mp hv with ⟨j, hvj⟩
  by_cases hu0 : u = v₀
  · subst hu0
    have hadj : (⨆ k, cliqueOn (S k)).Adj u v :=
      iSup_cliqueOn_adj.mpr ⟨huv, j, hhub j, hvj⟩
    exact (edist_le hadj.toWalk).trans (show (1 : ℕ∞) ≤ 2 by decide)
  by_cases hv0 : v = v₀
  · subst hv0
    have hadj : (⨆ k, cliqueOn (S k)).Adj u v :=
      iSup_cliqueOn_adj.mpr ⟨huv, i, hui, hhub i⟩
    exact (edist_le hadj.toWalk).trans (show (1 : ℕ∞) ≤ 2 by decide)
  have hadj₁ : (⨆ k, cliqueOn (S k)).Adj u v₀ :=
    iSup_cliqueOn_adj.mpr ⟨hu0, i, hui, hhub i⟩
  have hadj₂ : (⨆ k, cliqueOn (S k)).Adj v₀ v :=
    iSup_cliqueOn_adj.mpr ⟨Ne.symm hv0, j, hhub j, hvj⟩
  exact edist_le (Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil))

/-- If a family of subsets `(S i)` covers `V` and shares a common hub `v₀ : V`, then the clique
union `⨆ i, cliqueOn (S i)` is connected. -/
theorem connected_iSup_cliqueOn_of_hub {ι : Type*} {S : ι → Set V}
    (hcov : (⋃ i, S i) = Set.univ) {v₀ : V} (hhub : ∀ i, v₀ ∈ S i) :
    (⨆ i, cliqueOn (S i)).Connected := by
  have : Nonempty V := ⟨v₀⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨v₀, fun v ↦ ?_⟩
  refine reachable_of_edist_ne_top ?_
  exact ne_top_of_le_ne_top (by decide) (edist_iSup_cliqueOn_le_two_of_hub hcov hhub v₀ v)

/-- In a binary union `cliqueOn S₀ ⊔ ⨆ i, cliqueOn (T i)` whose sets cover `V` and where a hub
`v₀ ∈ S₀` belongs to every `T i`, every pair of vertices has extended distance at most `2`. -/
theorem edist_sup_iSup_cliqueOn_le_two {ι : Type*} {S₀ : Set V} {T : ι → Set V}
    {v₀ : V} (hv₀ : v₀ ∈ S₀) (hhub : ∀ i, v₀ ∈ T i)
    (hcov : S₀ ∪ (⋃ i, T i) = Set.univ) (u v : V) :
    (cliqueOn S₀ ⊔ ⨆ i, cliqueOn (T i)).edist u v ≤ 2 := by
  let F : Option ι → Set V := Option.elim' S₀ T
  have hF_eq : cliqueOn S₀ ⊔ (⨆ i, cliqueOn (T i)) = ⨆ o, cliqueOn (F o) := by
    ext x y
    simp only [sup_adj, iSup_cliqueOn_adj, cliqueOn_adj, Option.exists, F, Option.elim'_none,
      Option.elim'_some]
    tauto
  have hcovF : (⋃ o, F o) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hx : x ∈ S₀ ∪ ⋃ i, T i := hcov ▸ Set.mem_univ x
    rcases hx with hx₀ | hxT
    · exact Set.mem_iUnion.mpr ⟨none, hx₀⟩
    · rcases Set.mem_iUnion.mp hxT with ⟨i, hxi⟩
      exact Set.mem_iUnion.mpr ⟨some i, hxi⟩
  have hhubF : ∀ o, v₀ ∈ F o
    | none => hv₀
    | some i => hhub i
  rw [hF_eq]
  exact edist_iSup_cliqueOn_le_two_of_hub hcovF hhubF u v

/-- If `v₀ ∈ S₀`, `v₀ ∈ T i` for every `i`, and `S₀ ∪ ⋃ i, T i = Set.univ`, then the core-augmented
clique union `cliqueOn S₀ ⊔ ⨆ i, cliqueOn (T i)` is connected. -/
theorem connected_sup_iSup_cliqueOn {ι : Type*} {S₀ : Set V} {T : ι → Set V}
    {v₀ : V} (hv₀ : v₀ ∈ S₀) (hhub : ∀ i, v₀ ∈ T i)
    (hcov : S₀ ∪ (⋃ i, T i) = Set.univ) :
    (cliqueOn S₀ ⊔ ⨆ i, cliqueOn (T i)).Connected := by
  have : Nonempty V := ⟨v₀⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨v₀, fun v ↦ ?_⟩
  refine reachable_of_edist_ne_top ?_
  exact ne_top_of_le_ne_top (by decide) (edist_sup_iSup_cliqueOn_le_two hv₀ hhub hcov v₀ v)

end CliqueOn

/-! ### Generalized windmill graphs of type 1 -/

section GeneralizedWindmill

/-- The generalized windmill graph of type 1 $W(K_P, C, \iota)$ (Kooij, *Linear Algebra Appl.*
565 (2019), 25–46) on `C ⊕ (ι × P)`, consisting of a central core clique on `C` together with an
`ι`-indexed family of blade cliques of tip type `P`, each joined completely to `C` and having no
edges between distinct blades outside `C`. -/
def generalizedWindmill (C ι P : Type*) : SimpleGraph (C ⊕ (ι × P)) where
  Adj
    | .inl c₁, .inl c₂ => c₁ ≠ c₂
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr x, .inr y => x.1 = y.1 ∧ x.2 ≠ y.2
  symm.symm u v h := by
    cases u <;> cases v
    · exact h.symm
    · trivial
    · trivial
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl u h := by
    cases u
    · exact h rfl
    · exact h.2 rfl

/-- Definitional expansion of adjacency in `SimpleGraph.generalizedWindmill`. -/
theorem generalizedWindmill_def (C ι P : Type*) :
    (generalizedWindmill C ι P).Adj = fun u v ↦
      match u, v with
      | .inl c₁, .inl c₂ => c₁ ≠ c₂
      | .inl _, .inr _ => True
      | .inr _, .inl _ => True
      | .inr x, .inr y => x.1 = y.1 ∧ x.2 ≠ y.2 :=
  rfl

@[simp, grind =]
theorem generalizedWindmill_adj_inl_inl {C ι P : Type*} (c₁ c₂ : C) :
    (generalizedWindmill C ι P).Adj (.inl c₁) (.inl c₂) ↔ c₁ ≠ c₂ :=
  Iff.rfl

@[simp, grind =]
theorem generalizedWindmill_adj_inl_inr {C ι P : Type*} (c : C) (x : ι × P) :
    (generalizedWindmill C ι P).Adj (.inl c) (.inr x) ↔ True :=
  Iff.rfl

@[simp, grind =]
theorem generalizedWindmill_adj_inr_inl {C ι P : Type*} (x : ι × P) (c : C) :
    (generalizedWindmill C ι P).Adj (.inr x) (.inl c) ↔ True :=
  Iff.rfl

@[simp, grind =]
theorem generalizedWindmill_adj_inr_inr {C ι P : Type*} (x y : ι × P) :
    (generalizedWindmill C ι P).Adj (.inr x) (.inr y) ↔ x.1 = y.1 ∧ x.2 ≠ y.2 :=
  Iff.rfl

/-- Characterization of adjacency in `SimpleGraph.generalizedWindmill` for arbitrary vertices. -/
theorem generalizedWindmill_adj {C ι P : Type*} (u v : C ⊕ (ι × P)) :
    (generalizedWindmill C ι P).Adj u v ↔
      u ≠ v ∧ (u.isLeft ∨ v.isLeft ∨ ∃ i p₁ p₂, u = .inr (i, p₁) ∧ v = .inr (i, p₂)) := by
  rcases u with c₁ | ⟨i₁, p₁⟩ <;> rcases v with c₂ | ⟨i₂, p₂⟩
  · simp
  · simp
  · simp
  · simp only [generalizedWindmill_adj_inr_inr, ne_eq, Sum.inr.injEq, Prod.mk.injEq, not_and,
      Sum.isLeft_inr, Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨rfl, hp⟩
      exact ⟨fun _ ↦ hp, i₁, p₁, p₂, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · rintro ⟨hne, i, q₁, q₂, ⟨rfl, rfl⟩, ⟨hi, rfl⟩⟩
      subst hi
      exact ⟨rfl, hne rfl⟩

/-- Decidable adjacency instance for `SimpleGraph.generalizedWindmill`. -/
instance instDecidableRelGeneralizedWindmillAdj (C ι P : Type*)
    [DecidableEq C] [DecidableEq ι] [DecidableEq P] :
    DecidableRel (generalizedWindmill C ι P).Adj
  | .inl c₁, .inl c₂ => inferInstanceAs (Decidable (c₁ ≠ c₂))
  | .inl _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isTrue trivial
  | .inr x, .inr y => inferInstanceAs (Decidable (x.1 = y.1 ∧ x.2 ≠ y.2))

/-- Functorial graph isomorphism between generalized windmill graphs induced by equivalences of the
core, blade-index, and blade-tip types. -/
def generalizedWindmillCongr {C₁ C₂ ι₁ ι₂ P₁ P₂ : Type*}
    (eC : C₁ ≃ C₂) (eI : ι₁ ≃ ι₂) (eP : P₁ ≃ P₂) :
    generalizedWindmill C₁ ι₁ P₁ ≃g generalizedWindmill C₂ ι₂ P₂ where
  toEquiv := Equiv.sumCongr eC (Equiv.prodCongr eI eP)
  map_rel_iff' {u v} := by
    rcases u with c₁ | ⟨i₁, p₁⟩ <;> rcases v with c₂ | ⟨i₂, p₂⟩ <;> simp

@[simp]
theorem generalizedWindmillCongr_apply {C₁ C₂ ι₁ ι₂ P₁ P₂ : Type*}
    (eC : C₁ ≃ C₂) (eI : ι₁ ≃ ι₂) (eP : P₁ ≃ P₂) (x : C₁ ⊕ (ι₁ × P₁)) :
    generalizedWindmillCongr eC eI eP x = Equiv.sumCongr eC (Equiv.prodCongr eI eP) x :=
  rfl

@[simp]
theorem generalizedWindmillCongr_symm_apply {C₁ C₂ ι₁ ι₂ P₁ P₂ : Type*}
    (eC : C₁ ≃ C₂) (eI : ι₁ ≃ ι₂) (eP : P₁ ≃ P₂) (y : C₂ ⊕ (ι₂ × P₂)) :
    (generalizedWindmillCongr eC eI eP).symm y =
      Equiv.sumCongr eC.symm (Equiv.prodCongr eI.symm eP.symm) y :=
  rfl

end GeneralizedWindmill

/-! ### Universal core vertices, connectivity, and metric properties -/

section Metric

/-- Every core vertex `Sum.inl c` is universal in `generalizedWindmill C ι P`. -/
theorem isUniversal_generalizedWindmill_inl {C ι P : Type*} (c : C) :
    (generalizedWindmill C ι P).IsUniversal (.inl c) := by
  rintro (c' | x) hne
  · exact fun h ↦ hne (congrArg Sum.inl h)
  · trivial

/-- When the central core `C` is nonempty, every pair of vertices in `generalizedWindmill C ι P`
lies at extended distance at most `2`. -/
theorem edist_generalizedWindmill_le_two {C ι P : Type*} [Nonempty C]
    (u v : C ⊕ (ι × P)) :
    (generalizedWindmill C ι P).edist u v ≤ 2 := by
  obtain ⟨c₀⟩ := ‹Nonempty C›
  by_cases huv : u = v
  · simp [huv]
  have huniv := isUniversal_generalizedWindmill_inl (ι := ι) (P := P) c₀
  by_cases hu : u = .inl c₀
  · subst hu
    exact (edist_le (huniv huv).toWalk).trans (show (1 : ℕ∞) ≤ 2 by decide)
  by_cases hv : v = .inl c₀
  · subst hv
    exact (edist_le (huniv (Ne.symm huv)).symm.toWalk).trans (show (1 : ℕ∞) ≤ 2 by decide)
  have hadj₁ : (generalizedWindmill C ι P).Adj u (.inl c₀) := (huniv (Ne.symm hu)).symm
  have hadj₂ : (generalizedWindmill C ι P).Adj (.inl c₀) v := huniv (Ne.symm hv)
  exact edist_le (Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil))

/-- When the central core `C` is nonempty, `generalizedWindmill C ι P` is connected for arbitrary
(possibly empty or infinite) `ι` and `P`. -/
theorem connected_generalizedWindmill (C ι P : Type*) [Nonempty C] :
    (generalizedWindmill C ι P).Connected := by
  obtain ⟨c₀⟩ := ‹Nonempty C›
  have : Nonempty (C ⊕ (ι × P)) := ⟨.inl c₀⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨.inl c₀, fun v ↦ ?_⟩
  exact reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (by decide) (edist_generalizedWindmill_le_two (.inl c₀) v))

/-- Blade-tip vertices in distinct blades of `generalizedWindmill C ι P` lie at extended distance
exactly `2` whenever `C` is nonempty. -/
theorem edist_generalizedWindmill_inr_inr_of_ne {C ι P : Type*} [Nonempty C]
    {i j : ι} (hij : i ≠ j) (p q : P) :
    (generalizedWindmill C ι P).edist (.inr (i, p)) (.inr (j, q)) = 2 := by
  obtain ⟨c₀⟩ := ‹Nonempty C›
  refine edist_eq_two_iff.mpr ⟨?_, ?_, .inl c₀, ?_⟩
  · intro h
    exact hij (congrArg Prod.fst (Sum.inr.inj h))
  · simp [hij]
  · simp [mem_commonNeighbors]

/-- Blade-tip vertices in distinct blades of `generalizedWindmill C ι P` have graph distance `2`
whenever `C` is nonempty. -/
theorem dist_generalizedWindmill_inr_inr_of_ne {C ι P : Type*} [Nonempty C]
    {i j : ι} (hij : i ≠ j) (p q : P) :
    (generalizedWindmill C ι P).dist (.inr (i, p)) (.inr (j, q)) = 2 := by
  rw [dist, edist_generalizedWindmill_inr_inr_of_ne hij p q]
  rfl

/-- When `C` is nonempty, `ι` has at least two elements, and `P` is nonempty, the extended diameter
of `generalizedWindmill C ι P` is `2`. -/
theorem ediam_generalizedWindmill (C ι P : Type*) [Nonempty C] [Nontrivial ι] [Nonempty P] :
    (generalizedWindmill C ι P).ediam = 2 := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨p⟩ := ‹Nonempty P›
  refine le_antisymm (ediam_le_of_edist_le edist_generalizedWindmill_le_two) ?_
  rw [← edist_generalizedWindmill_inr_inr_of_ne (C := C) hij p p]
  exact edist_le_ediam

/-- When `C` is nonempty, `ι` has at least two elements, and `P` is nonempty, the diameter of
`generalizedWindmill C ι P` is `2`. -/
theorem diam_generalizedWindmill (C ι P : Type*) [Nonempty C] [Nontrivial ι] [Nonempty P] :
    (generalizedWindmill C ι P).diam = 2 := by
  rw [diam, ediam_generalizedWindmill]
  rfl

/-- Sharpness of the nonemptiness hypothesis on `C`: if `C` is empty, `ι` is nontrivial, and `P` is
nonempty, then `generalizedWindmill C ι P` is disconnected. -/
theorem not_connected_generalizedWindmill_of_isEmpty (C ι P : Type*)
    [IsEmpty C] [Nontrivial ι] [Nonempty P] :
    ¬ (generalizedWindmill C ι P).Connected := by
  intro hconn
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨p⟩ := ‹Nonempty P›
  have hreach : (generalizedWindmill C ι P).Reachable (.inr (i, p)) (.inr (j, p)) :=
    hconn (.inr (i, p)) (.inr (j, p))
  obtain ⟨w⟩ := hreach
  have hblade : ∀ {u v : C ⊕ (ι × P)} (w : (generalizedWindmill C ι P).Walk u v)
      {k : ι} {q : P}, u = .inr (k, q) → ∃ r : P, v = .inr (k, r) := by
    intro u v w
    induction w with
    | nil =>
      intro k q hu
      exact ⟨q, hu⟩
    | @cons a b d hadj rest ih =>
      intro k q ha
      subst ha
      rcases b with c | ⟨k', q'⟩
      · exact isEmptyElim c
      · simp only [generalizedWindmill_adj_inr_inr] at hadj
        rcases hadj with ⟨rfl, _⟩
        exact ih rfl
  obtain ⟨r, hr⟩ := hblade w rfl
  exact hij (congrArg Prod.fst (Sum.inr.inj hr)).symm

end Metric

/-! ### Blade cliques and clique-union decomposition -/

section Blades

/-- The `i`-th blade vertex set `C ∪ ({i} × P)` in `generalizedWindmill C ι P`. -/
def windmillBladeSet (C : Type*) {ι : Type*} (P : Type*) (i : ι) : Set (C ⊕ (ι × P)) :=
  Set.range Sum.inl ∪ (fun p ↦ Sum.inr (i, p)) '' Set.univ

/-- Definitional expansion of `SimpleGraph.windmillBladeSet`. -/
theorem windmillBladeSet_def (C : Type*) {ι : Type*} (P : Type*) (i : ι) :
    windmillBladeSet C P i = Set.range Sum.inl ∪ (fun p ↦ Sum.inr (i, p)) '' Set.univ :=
  rfl

@[simp, grind .]
theorem mem_windmillBladeSet_inl {C ι P : Type*} (i : ι) (c : C) :
    Sum.inl c ∈ windmillBladeSet C P i :=
  Or.inl ⟨c, rfl⟩

@[simp, grind =]
theorem mem_windmillBladeSet_inr {C ι P : Type*} (i j : ι) (p : P) :
    Sum.inr (j, p) ∈ windmillBladeSet C P i ↔ j = i := by
  simp only [windmillBladeSet, Set.mem_union, Set.mem_range, reduceCtorEq, exists_false,
    Set.image_univ, Sum.inr.injEq, Prod.mk.injEq, false_or]
  exact ⟨fun ⟨q, hij, _⟩ ↦ hij.symm, fun h ↦ ⟨p, h.symm, rfl⟩⟩

/-- Membership characterization for `SimpleGraph.windmillBladeSet`. -/
theorem mem_windmillBladeSet_iff {C ι P : Type*} {i : ι} {x : C ⊕ (ι × P)} :
    x ∈ windmillBladeSet C P i ↔
      (∃ c : C, x = .inl c) ∨ ∃ p : P, x = .inr (i, p) := by
  rcases x with c | ⟨j, p⟩ <;> simp [eq_comm]

/-- Each blade `windmillBladeSet C P i` induces a complete subgraph in `generalizedWindmill C ι P`.
-/
@[simp]
theorem induce_windmillBladeSet (C : Type*) {ι : Type*} (P : Type*) (i : ι) :
    (generalizedWindmill C ι P).induce (windmillBladeSet C P i) = ⊤ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq]
  rcases u with c₁ | ⟨i₁, p₁⟩ <;> rcases v with c₂ | ⟨i₂, p₂⟩
  · simp
  · simp
  · simp
  · rw [mem_windmillBladeSet_inr] at hu hv
    subst hu hv
    simp

/-- Explicit graph isomorphism identifying the subgraph induced on the `i`-th blade
`windmillBladeSet C P i` with the complete graph `⊤ : SimpleGraph (C ⊕ P)`. -/
def induceWindmillBladeSetIsoTop (C : Type*) {ι : Type*} (P : Type*) (i : ι) :
    (generalizedWindmill C ι P).induce (windmillBladeSet C P i) ≃g (⊤ : SimpleGraph (C ⊕ P)) where
  toFun x :=
    match x.1, x.2 with
    | .inl c, _ => .inl c
    | .inr (_, p), _ => .inr p
  invFun
    | .inl c => ⟨.inl c, mem_windmillBladeSet_inl i c⟩
    | .inr p => ⟨.inr (i, p), (mem_windmillBladeSet_inr i i p).mpr rfl⟩
  left_inv := by
    rintro ⟨c | ⟨j, p⟩, hx⟩
    · rfl
    · have hj : j = i := (mem_windmillBladeSet_inr i j p).mp hx
      subst hj
      rfl
  right_inv := by
    rintro (c | p) <;> rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨c₁ | ⟨j₁, p₁⟩, hx⟩ <;> rcases y with ⟨c₂ | ⟨j₂, p₂⟩, hy⟩
    · simp
    · simp
    · simp
    · have hj₁ : j₁ = i := (mem_windmillBladeSet_inr i j₁ p₁).mp hx
      have hj₂ : j₂ = i := (mem_windmillBladeSet_inr i j₂ p₂).mp hy
      subst hj₁ hj₂
      simp

@[simp]
theorem induceWindmillBladeSetIsoTop_symm_apply_inl (C : Type*) {ι : Type*} (P : Type*) (i : ι)
    (c : C) :
    (induceWindmillBladeSetIsoTop C P i).symm (.inl c) =
      ⟨.inl c, mem_windmillBladeSet_inl i c⟩ :=
  rfl

@[simp]
theorem induceWindmillBladeSetIsoTop_symm_apply_inr (C : Type*) {ι : Type*} (P : Type*) (i : ι)
    (p : P) :
    (induceWindmillBladeSetIsoTop C P i).symm (.inr p) =
      ⟨.inr (i, p), (mem_windmillBladeSet_inr i i p).mpr rfl⟩ :=
  rfl

/-- Any two distinct blades intersect precisely in the central core `Set.range Sum.inl`. -/
theorem windmillBladeSet_inter_of_ne (C : Type*) {ι : Type*} (P : Type*) {i j : ι} (hij : i ≠ j) :
    windmillBladeSet C P i ∩ windmillBladeSet C P j = Set.range Sum.inl := by
  ext x
  rcases x with c | ⟨k, p⟩
  · simp
  · simp only [Set.mem_inter_iff, mem_windmillBladeSet_inr, Set.mem_range, reduceCtorEq,
      exists_false, iff_false, not_and]
    rintro rfl rfl
    exact hij rfl

/-- When the blade index type `ι` is nonempty, `generalizedWindmill C ι P` is the supremum of the
spanning cliques on its blades `windmillBladeSet C P i`. -/
theorem generalizedWindmill_eq_iSup_cliqueOn_windmillBladeSet (C ι P : Type*) [Nonempty ι] :
    generalizedWindmill C ι P = ⨆ i : ι, cliqueOn (windmillBladeSet C P i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  ext u v
  rw [iSup_cliqueOn_adj]
  rcases u with c₁ | ⟨i₁, p₁⟩ <;> rcases v with c₂ | ⟨i₂, p₂⟩
  · simp only [generalizedWindmill_adj_inl_inl, ne_eq, Sum.inl.injEq, mem_windmillBladeSet_inl,
      and_self, exists_const, and_true]
  · simp only [generalizedWindmill_adj_inl_inr, ne_eq, reduceCtorEq, not_false_eq_true,
      mem_windmillBladeSet_inl, mem_windmillBladeSet_inr, true_and, exists_eq']
  · simp only [generalizedWindmill_adj_inr_inl, ne_eq, reduceCtorEq, not_false_eq_true,
      mem_windmillBladeSet_inr, mem_windmillBladeSet_inl, and_true, exists_eq']
  · simp only [generalizedWindmill_adj_inr_inr, ne_eq, Sum.inr.injEq, Prod.mk.injEq, not_and,
      mem_windmillBladeSet_inr]
    constructor
    · rintro ⟨rfl, hp⟩
      exact ⟨fun _ ↦ hp, i₁, rfl, rfl⟩
    · rintro ⟨hne, k, rfl, rfl⟩
      exact ⟨rfl, hne rfl⟩

end Blades

/-! ### Classical friendship/windmill bridge and finite counting formulas -/

section FiniteAndClassicalBridge

/-- Explicit graph isomorphism identifying `generalizedWindmill Unit (Fin t) Bool` with the
classical odd-order windmill (friendship) graph `windmillGraph (2 * t + 1)`. -/
def generalizedWindmillUnitFinBoolIsoWindmillGraph (t : ℕ) :
    generalizedWindmill Unit (Fin t) Bool ≃g windmillGraph (2 * t + 1) where
  toFun
    | .inl _ => ⟨0, by omega⟩
    | .inr (i, b) => ⟨2 * i.val + b.toNat + 1, by have := b.toNat_le; omega⟩
  invFun x :=
    if hx : x.val = 0 then .inl ()
    else .inr (⟨(x.val - 1) / 2, by omega⟩, decide ((x.val - 1) % 2 = 1))
  left_inv := by
    rintro (u | ⟨i, b⟩)
    · simp [Subsingleton.elim u ()]
    · cases b <;>
        (simp only [Bool.toNat_false, Bool.toNat_true, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff,
          decide_eq_false_iff_not, decide_eq_true_eq, ↓reduceDIte, Nat.add_eq_zero_iff,
          one_ne_zero, and_false]; omega)
  right_inv x := by
    by_cases hx : x.val = 0
    · simp only [hx, ↓reduceDIte]
      exact Fin.ext hx.symm
    · simp only [hx, ↓reduceDIte]
      apply Fin.ext
      by_cases hmod : (x.val - 1) % 2 = 1 <;> simp [hmod] <;> omega
  map_rel_iff' {x y} := by
    rcases x with u | ⟨i₁, b₁⟩ <;> rcases y with v | ⟨i₂, b₂⟩
    · simp [Subsingleton.elim u v]
    · cases b₂ <;> simp
    · cases b₁ <;> simp
    · simp only [Equiv.coe_fn_mk, windmillGraph_adj, generalizedWindmill_adj_inr_inr, ne_eq,
        Fin.ext_iff]
      cases b₁ <;> cases b₂ <;> simp <;> omega

@[simp]
theorem generalizedWindmillUnitFinBoolIsoWindmillGraph_apply_inl (t : ℕ) (u : Unit) :
    generalizedWindmillUnitFinBoolIsoWindmillGraph t (.inl u) = ⟨0, by omega⟩ :=
  rfl

@[simp]
theorem generalizedWindmillUnitFinBoolIsoWindmillGraph_apply_inr (t : ℕ) (i : Fin t) (b : Bool) :
    generalizedWindmillUnitFinBoolIsoWindmillGraph t (.inr (i, b)) =
      ⟨2 * i.val + b.toNat + 1, by have := b.toNat_le; omega⟩ :=
  rfl

/-- Exact vertex count of a finite generalized windmill graph. -/
theorem card_generalizedWindmill_verts (C ι P : Type*) [Fintype C] [Fintype ι] [Fintype P] :
    Fintype.card (C ⊕ (ι × P)) = Fintype.card C + Fintype.card ι * Fintype.card P := by
  simp [Fintype.card_sum, Fintype.card_prod]

/-- Every core vertex `Sum.inl c` in a finite generalized windmill graph has degree
`(Fintype.card C - 1) + Fintype.card ι * Fintype.card P`. -/
theorem degree_generalizedWindmill_inl {C ι P : Type*}
    [Fintype C] [Fintype ι] [Fintype P] [DecidableEq C] [DecidableEq ι] [DecidableEq P] (c : C) :
    (generalizedWindmill C ι P).degree (.inl c) =
      (Fintype.card C - 1) + Fintype.card ι * Fintype.card P := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (generalizedWindmill C ι P).neighborFinset (.inl c) =
      (Finset.univ.erase c).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    rcases x with c' | y <;> simp [mem_neighborFinset, eq_comm]
  rw [hset, Finset.card_union_of_disjoint]
  · simp [Finset.card_erase_of_mem, Fintype.card_prod]
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨b, _, hb⟩
    cases hb

/-- Every blade-tip vertex `Sum.inr (i, p)` in a finite generalized windmill graph has degree
`Fintype.card C + (Fintype.card P - 1)`. -/
theorem degree_generalizedWindmill_inr {C ι P : Type*}
    [Fintype C] [Fintype ι] [Fintype P] [DecidableEq C] [DecidableEq ι] [DecidableEq P]
    (i : ι) (p : P) :
    (generalizedWindmill C ι P).degree (.inr (i, p)) =
      Fintype.card C + (Fintype.card P - 1) := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (generalizedWindmill C ι P).neighborFinset (.inr (i, p)) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ.erase p).map
          ⟨fun q ↦ Sum.inr (i, q), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩ := by
    ext x
    rcases x with c | ⟨j, q⟩
    · simp [mem_neighborFinset]
    · simp only [mem_neighborFinset, generalizedWindmill_adj_inr_inr, ne_eq, Finset.mem_union,
        Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, Finset.mem_erase, false_or]
      constructor
      · rintro ⟨rfl, hpq⟩
        exact ⟨q, ⟨Ne.symm hpq, trivial⟩, rfl⟩
      · rintro ⟨r, ⟨hrp, _⟩, hr⟩
        rcases Prod.mk.inj (Sum.inr.inj hr) with ⟨rfl, rfl⟩
        exact ⟨rfl, Ne.symm hrp⟩
  rw [hset, Finset.card_union_of_disjoint]
  · simp [Finset.card_erase_of_mem]
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨b, _, hb⟩
    cases hb

/-- Twice the number of edges in a finite generalized windmill graph equals
`|C|(|C| - 1) + 2|C||ι||P| + |ι||P|(|P| - 1)`. -/
theorem two_mul_card_edgeFinset_generalizedWindmill (C ι P : Type*)
    [Fintype C] [Fintype ι] [Fintype P] [DecidableEq C] [DecidableEq ι] [DecidableEq P] :
    2 * (generalizedWindmill C ι P).edgeFinset.card =
      Fintype.card C * (Fintype.card C - 1) +
        2 * Fintype.card C * Fintype.card ι * Fintype.card P +
        Fintype.card ι * (Fintype.card P * (Fintype.card P - 1)) := by
  rw [← sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [degree_generalizedWindmill_inl, degree_generalizedWindmill_inr, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  ring

/-- Exact edge count of a finite generalized windmill graph:
$\binom{|C|}{2} + |C| \cdot |\iota| \cdot |P| + |\iota| \binom{|P|}{2}$. -/
theorem card_edgeFinset_generalizedWindmill (C ι P : Type*)
    [Fintype C] [Fintype ι] [Fintype P] [DecidableEq C] [DecidableEq ι] [DecidableEq P] :
    (generalizedWindmill C ι P).edgeFinset.card =
      (Fintype.card C).choose 2 + Fintype.card C * Fintype.card ι * Fintype.card P +
        Fintype.card ι * (Fintype.card P).choose 2 := by
  have h2 := two_mul_card_edgeFinset_generalizedWindmill C ι P
  have hc : 2 * (Fintype.card C).choose 2 = Fintype.card C * (Fintype.card C - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  have hp : 2 * (Fintype.card P).choose 2 = Fintype.card P * (Fintype.card P - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  have hrhs : 2 * ((Fintype.card C).choose 2 + Fintype.card C * Fintype.card ι * Fintype.card P +
      Fintype.card ι * (Fintype.card P).choose 2) =
      2 * (generalizedWindmill C ι P).edgeFinset.card := by
    calc 2 * ((Fintype.card C).choose 2 + Fintype.card C * Fintype.card ι * Fintype.card P +
          Fintype.card ι * (Fintype.card P).choose 2)
        = 2 * (Fintype.card C).choose 2 +
            2 * Fintype.card C * Fintype.card ι * Fintype.card P +
            Fintype.card ι * (2 * (Fintype.card P).choose 2) := by ring
      _ = Fintype.card C * (Fintype.card C - 1) +
            2 * Fintype.card C * Fintype.card ι * Fintype.card P +
            Fintype.card ι * (Fintype.card P * (Fintype.card P - 1)) := by rw [hc, hp]
      _ = 2 * (generalizedWindmill C ι P).edgeFinset.card := h2.symm
  omega

end FiniteAndClassicalBridge

/-! ### Intrinsic partition isomorphism -/

section PartitionIso

/-- Injectivity of the forward map `Sum.elim Subtype.val (fun ip ↦ (e ip.1 ip.2 : V))` for a
disjoint core-and-blades vertex partition. -/
private lemma partitionForward_injective {V ι P : Type*} {U : Set V} {B : ι → Set V}
    (e : ∀ i, P ≃ B i) (hdisj_UB : ∀ i, Disjoint U (B i)) (hdisj_BB : Pairwise (Disjoint on B)) :
    Function.Injective (Sum.elim (Subtype.val : U → V) (fun ip : ι × P ↦ (e ip.1 ip.2 : V))) := by
  rintro (⟨u₁, hu₁⟩ | ⟨i₁, p₁⟩) (⟨u₂, hu₂⟩ | ⟨i₂, p₂⟩) h <;> dsimp at h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exfalso
    exact Set.disjoint_left.mp (hdisj_UB i₂) hu₁ (h ▸ (e i₂ p₂).2)
  · exfalso
    exact Set.disjoint_left.mp (hdisj_UB i₁) hu₂ (h.symm ▸ (e i₁ p₁).2)
  · by_cases hi : i₁ = i₂
    · subst hi
      have hp : p₁ = p₂ := (e i₁).injective (Subtype.ext h)
      subst hp
      rfl
    · exfalso
      exact Set.disjoint_left.mp (hdisj_BB hi) (e i₁ p₁).2 (h ▸ (e i₂ p₂).2)

/-- If the vertex set of a simple graph `G` admits a disjoint decomposition into a core subset `U`
and an `ι`-indexed family of pairwise disjoint blade-tip subsets `B i` equipped with bijections
`e i : P ≃ B i`, such that two distinct vertices are adjacent in `G` if and only if at least one
lies in `U` or both lie in the same `B i`, then `G` is canonically isomorphic to
`generalizedWindmill U ι P` via `Sum.inl u ↦ u` and `Sum.inr (i, p) ↦ e i p`. -/
noncomputable def generalizedWindmillIsoOfPartition {V ι P : Type*} {G : SimpleGraph V}
    (U : Set V) (B : ι → Set V) (e : ∀ i, P ≃ B i)
    (hdisj_UB : ∀ i, Disjoint U (B i))
    (hdisj_BB : Pairwise (Disjoint on B))
    (hcov : U ∪ (⋃ i, B i) = Set.univ)
    (hadj : ∀ x y : V, G.Adj x y ↔ x ≠ y ∧ (x ∈ U ∨ y ∈ U ∨ ∃ i, x ∈ B i ∧ y ∈ B i)) :
    generalizedWindmill U ι P ≃g G where
  toFun := Sum.elim Subtype.val (fun ip ↦ (e ip.1 ip.2 : V))
  invFun v :=
    @dite _ (v ∈ U) (Classical.propDecidable _)
      (fun hu ↦ .inl ⟨v, hu⟩)
      (fun hu ↦
        have hvB : ∃ i, v ∈ B i := by
          have hv : v ∈ U ∪ ⋃ i, B i := hcov ▸ Set.mem_univ v
          exact Set.mem_iUnion.mp (hv.resolve_left hu)
        .inr (hvB.choose, (e hvB.choose).symm ⟨v, hvB.choose_spec⟩))
  left_inv x := by
    refine partitionForward_injective e hdisj_UB hdisj_BB ?_
    let v : V := Sum.elim Subtype.val (fun ip ↦ (e ip.1 ip.2 : V)) x
    dsimp
    split_ifs with hu
    · rfl
    · dsimp
      have hvB : ∃ i, v ∈ B i := by
        have hv : v ∈ U ∪ ⋃ i, B i := hcov ▸ Set.mem_univ v
        exact Set.mem_iUnion.mp (hv.resolve_left hu)
      exact congrArg Subtype.val ((e hvB.choose).apply_symm_apply ⟨v, hvB.choose_spec⟩)
  right_inv v := by
    dsimp
    split_ifs with hu
    · rfl
    · dsimp
      have hvB : ∃ i, v ∈ B i := by
        have hv : v ∈ U ∪ ⋃ i, B i := hcov ▸ Set.mem_univ v
        exact Set.mem_iUnion.mp (hv.resolve_left hu)
      exact congrArg Subtype.val ((e hvB.choose).apply_symm_apply ⟨v, hvB.choose_spec⟩)
  map_rel_iff' {x y} := by
    let f : U ⊕ (ι × P) → V := Sum.elim Subtype.val (fun ip ↦ (e ip.1 ip.2 : V))
    have hinj : Function.Injective f := partitionForward_injective e hdisj_UB hdisj_BB
    change G.Adj (f x) (f y) ↔ (generalizedWindmill U ι P).Adj x y
    rw [hadj, hinj.ne_iff]
    rcases x with ⟨u₁, hu₁⟩ | ⟨i₁, p₁⟩ <;> rcases y with ⟨u₂, hu₂⟩ | ⟨i₂, p₂⟩
    · have hf₁ : f (.inl ⟨u₁, hu₁⟩) = u₁ := rfl
      rw [hf₁]
      simp [hu₁]
    · have hf₁ : f (.inl ⟨u₁, hu₁⟩) = u₁ := rfl
      rw [hf₁]
      simp [hu₁]
    · have hf₂ : f (.inl ⟨u₂, hu₂⟩) = u₂ := rfl
      rw [hf₂]
      simp [hu₂]
    · have hf₁ : f (.inr (i₁, p₁)) = (e i₁ p₁ : V) := rfl
      have hf₂ : f (.inr (i₂, p₂)) = (e i₂ p₂ : V) := rfl
      have hnu₁ : (e i₁ p₁ : V) ∉ U := Set.disjoint_right.mp (hdisj_UB i₁) (e i₁ p₁).2
      have hnu₂ : (e i₂ p₂ : V) ∉ U := Set.disjoint_right.mp (hdisj_UB i₂) (e i₂ p₂).2
      rw [hf₁, hf₂]
      simp only [ne_eq, Sum.inr.injEq, Prod.mk.injEq, not_and, hnu₁, hnu₂, false_or,
        generalizedWindmill_adj_inr_inr]
      constructor
      · rintro ⟨hne, k, hk₁, hk₂⟩
        have hi₁ : i₁ = k := by
          by_contra hne_k
          exact Set.disjoint_left.mp (hdisj_BB hne_k) (e i₁ p₁).2 hk₁
        have hi₂ : i₂ = k := by
          by_contra hne_k
          exact Set.disjoint_left.mp (hdisj_BB hne_k) (e i₂ p₂).2 hk₂
        have hi : i₁ = i₂ := hi₁.trans hi₂.symm
        exact ⟨hi, hne hi⟩
      · rintro ⟨rfl, hp⟩
        exact ⟨fun _ ↦ hp, i₁, (e i₁ p₁).2, (e i₁ p₂).2⟩

@[simp]
theorem generalizedWindmillIsoOfPartition_apply_inl {V ι P : Type*} {G : SimpleGraph V}
    (U : Set V) (B : ι → Set V) (e : ∀ i, P ≃ B i)
    (hdisj_UB : ∀ i, Disjoint U (B i)) (hdisj_BB : Pairwise (Disjoint on B))
    (hcov : U ∪ (⋃ i, B i) = Set.univ)
    (hadj : ∀ x y : V, G.Adj x y ↔ x ≠ y ∧ (x ∈ U ∨ y ∈ U ∨ ∃ i, x ∈ B i ∧ y ∈ B i))
    (u : U) :
    generalizedWindmillIsoOfPartition U B e hdisj_UB hdisj_BB hcov hadj (.inl u) = (u : V) :=
  rfl

@[simp]
theorem generalizedWindmillIsoOfPartition_apply_inr {V ι P : Type*} {G : SimpleGraph V}
    (U : Set V) (B : ι → Set V) (e : ∀ i, P ≃ B i)
    (hdisj_UB : ∀ i, Disjoint U (B i)) (hdisj_BB : Pairwise (Disjoint on B))
    (hcov : U ∪ (⋃ i, B i) = Set.univ)
    (hadj : ∀ x y : V, G.Adj x y ↔ x ≠ y ∧ (x ∈ U ∨ y ∈ U ∨ ∃ i, x ∈ B i ∧ y ∈ B i))
    (i : ι) (p : P) :
    generalizedWindmillIsoOfPartition U B e hdisj_UB hdisj_BB hcov hadj (.inr (i, p)) =
      (e i p : V) :=
  rfl

end PartitionIso

end SimpleGraph
