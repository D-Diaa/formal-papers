module

public import PaperLib.Combinatorics.StructuralDecomposition.SplitFactorGraph.TwoSwitch
public import PaperLib.Combinatorics.SimpleGraph.TwinQuotient

/-!
# Alternating Four-Cycle Graph and Vicinal Preorder

This module develops the alternating 4-cycle graph `A_4(G)` (also called the 2-switch
co-participation graph), Tyshkevich-prime and Tyshkevich-elementary graphs, the vicinal preorder
for 2-switch-free graphs, and the Barrus–West external-attachment lemma:

1. **Alternating 4-cycle graph `SimpleGraph.alternatingFourGraph`**: Two distinct vertices `u, v`
   are adjacent in `A_4(G)` iff they belong to a common active 2-switch quadruple in `G`. We prove
   complement invariance (`SimpleGraph.alternatingFourGraph_compl`), isomorphism functoriality
   (`SimpleGraph.Iso.alternatingFourGraphIso`), equivalence of vertex activity with non-isolation
   in `A_4(G)`, absence of crossing `A_4`-edges in a Tyshkevich join
   (`SimpleGraph.not_alternatingFourGraph_adj_tyshkevichJoin_inl_inr`), and the resulting
   sufficiency of preconnectedness of `A_4(G)` for Tyshkevich indecomposability
   (`SimpleGraph.isTyshkevichIndecomposable_of_preconnected_alternatingFourGraph`). We also define
   `SimpleGraph.IsTyshkevichPrime` and `SimpleGraph.IsTyshkevichElementary`.
2. **Vicinal preorder for 2-switch-free graphs**: In a graph without active 2-switch quadruples,
   open neighborhoods outside `{u, v}` are totally preordered by inclusion
   (`SimpleGraph.subset_sdiff_or_of_not_isTwoSwitchQuad`), forcing every nonempty finite
   2-switch-free graph to admit either a universal vertex or an isolated vertex
   (`SimpleGraph.exists_isUniversalVertex_or_isolated_of_not_isTwoSwitchQuad`).
3. **External-attachment lemma**: Connected components of `A_4(G)` induce Tyshkevich-indecomposable
   subgraphs (`SimpleGraph.isTyshkevichIndecomposable_induce_connectedComponent_supp`), and any
   external vertex split-attached to a connected component `c` of `A_4(G)` partitions `c.supp` into
   a clique and an independent set
   (`SimpleGraph.isClique_and_isIndepSet_of_splitAttached_connectedComponent`).
4. **Non-degenerate witnesses**: `pathGraph 4` is both Tyshkevich-prime and Tyshkevich-elementary,
   and `A_4(cycleGraph 4)` is connected.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `SimpleGraph.alternatingFourGraph`, `SimpleGraph.alternatingFourGraph_def`,
  `SimpleGraph.alternatingFourGraph_adj`, `SimpleGraph.alternatingFourGraph_compl`,
  `SimpleGraph.Iso.alternatingFourGraphIso`, `SimpleGraph.Iso.alternatingFourGraphIso_apply`,
  `SimpleGraph.Iso.alternatingFourGraphIso_symm_apply`,
  `SimpleGraph.isActiveVertex_iff_exists_alternatingFourGraph_adj`,
  `SimpleGraph.alternatingFourGraph_induce_eq_of_no_cross_adj`,
  `SimpleGraph.not_alternatingFourGraph_adj_tyshkevichJoin_inl_inr`,
  `SimpleGraph.isTyshkevichIndecomposable_of_preconnected_alternatingFourGraph`
* `SimpleGraph.IsTyshkevichPrime`, `SimpleGraph.isTyshkevichPrime_def`,
  `SimpleGraph.isTyshkevichPrime_iff`, `SimpleGraph.IsTyshkevichElementary`,
  `SimpleGraph.isTyshkevichElementary_def`, `SimpleGraph.isTyshkevichElementary_iff`
* `SimpleGraph.subset_sdiff_or_of_not_isTwoSwitchQuad`,
  `SimpleGraph.exists_isUniversalVertex_or_isolated_of_not_isTwoSwitchQuad`
* `SimpleGraph.preconnected_induce_connectedComponent_supp`,
  `SimpleGraph.alternatingFourGraph_induce_connectedComponent_supp`,
  `SimpleGraph.isTyshkevichIndecomposable_induce_connectedComponent_supp`,
  `SimpleGraph.isClique_and_isIndepSet_of_splitAttached_connectedComponent`
* `SimpleGraph.isTyshkevichPrime_pathGraph_four`,
  `SimpleGraph.isTyshkevichElementary_pathGraph_four`,
  `SimpleGraph.connected_alternatingFourGraph_cycleGraph_four`
-/

public section

universe u

namespace SimpleGraph

/-! ### 1. The alternating 4-cycle graph `A_4(G)` and prime/elementary graphs -/

section AlternatingFourGraph

variable {V W V₁ V₂ : Type*}

/-- The *alternating 4-cycle graph* `A_4(G)` on `V`: two distinct vertices `u` and `v` are
adjacent iff they both belong to some active 2-switch quadruple in `G`. -/
def alternatingFourGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v :=
    u ≠ v ∧ ∃ a b x y : V, G.IsTwoSwitchQuad a b x y ∧
      (u = a ∨ u = b ∨ u = x ∨ u = y) ∧ (v = a ∨ v = b ∨ v = x ∨ v = y)
  symm := ⟨fun _ _ ⟨hne, a, b, x, y, hq, hu, hv⟩ ↦ ⟨hne.symm, a, b, x, y, hq, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.alternatingFourGraph`. -/
theorem alternatingFourGraph_def (G : SimpleGraph V) :
    G.alternatingFourGraph =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ a b x y : V, G.IsTwoSwitchQuad a b x y ∧
          (u = a ∨ u = b ∨ u = x ∨ u = y) ∧ (v = a ∨ v = b ∨ v = x ∨ v = y)
        symm := ⟨fun _ _ ⟨hne, a, b, x, y, hq, hu, hv⟩ ↦ ⟨hne.symm, a, b, x, y, hq, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by rfl

/-- Adjacency characterization of `SimpleGraph.alternatingFourGraph`. -/
@[simp]
theorem alternatingFourGraph_adj {G : SimpleGraph V} {u v : V} :
    G.alternatingFourGraph.Adj u v ↔
      u ≠ v ∧ ∃ a b x y : V, G.IsTwoSwitchQuad a b x y ∧
        (u = a ∨ u = b ∨ u = x ∨ u = y) ∧ (v = a ∨ v = b ∨ v = x ∨ v = y) := by rfl

/-- Complementation preserves the alternating 4-cycle graph: `A_4(Gᶜ) = A_4(G)`. -/
@[simp]
theorem alternatingFourGraph_compl (G : SimpleGraph V) :
    Gᶜ.alternatingFourGraph = G.alternatingFourGraph := by
  ext u v
  simp only [alternatingFourGraph_adj]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨a, b, x, y, hq, hu, hv⟩
    refine ⟨a, x, b, y, by simpa only [compl_compl] using hq.compl, ?_, ?_⟩ <;> tauto
  · rintro ⟨a, b, x, y, hq, hu, hv⟩
    refine ⟨a, x, b, y, hq.compl, ?_, ?_⟩ <;> tauto

/-- A graph isomorphism `e : G ≃g H` induces an isomorphism `A_4(G) ≃g A_4(H)`. -/
def Iso.alternatingFourGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.alternatingFourGraph ≃g H.alternatingFourGraph where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [alternatingFourGraph_adj, RelIso.coe_fn_toEquiv, ne_eq,
      EmbeddingLike.apply_eq_iff_eq]
    refine and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨a, b, x, y, hq, hu, hv⟩
      refine ⟨e.symm a, e.symm b, e.symm x, e.symm y, ?_, ?_, ?_⟩
      · exact (e.isTwoSwitchQuad_iff).mp (by simpa only [e.apply_symm_apply] using hq)
      · rcases hu with h | h | h | h
        · exact Or.inl (e.injective (by simpa using h))
        · exact Or.inr (Or.inl (e.injective (by simpa using h)))
        · exact Or.inr (Or.inr (Or.inl (e.injective (by simpa using h))))
        · exact Or.inr (Or.inr (Or.inr (e.injective (by simpa using h))))
      · rcases hv with h | h | h | h
        · exact Or.inl (e.injective (by simpa using h))
        · exact Or.inr (Or.inl (e.injective (by simpa using h)))
        · exact Or.inr (Or.inr (Or.inl (e.injective (by simpa using h))))
        · exact Or.inr (Or.inr (Or.inr (e.injective (by simpa using h))))
    · rintro ⟨a, b, x, y, hq, hu, hv⟩
      refine ⟨e a, e b, e x, e y, (e.isTwoSwitchQuad_iff).mpr hq, ?_, ?_⟩
      · rcases hu with rfl | rfl | rfl | rfl <;> simp
      · rcases hv with rfl | rfl | rfl | rfl <;> simp

/-- Forward evaluation of `SimpleGraph.Iso.alternatingFourGraphIso`. -/
@[simp]
theorem Iso.alternatingFourGraphIso_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : e.alternatingFourGraphIso v = e v := by rfl

/-- Inverse evaluation of `SimpleGraph.Iso.alternatingFourGraphIso`. -/
@[simp]
theorem Iso.alternatingFourGraphIso_symm_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (w : W) : e.alternatingFourGraphIso.symm w = e.symm w := by rfl

/-- A vertex `v` is active in `G` iff it has at least one neighbor in `A_4(G)`. -/
theorem isActiveVertex_iff_exists_alternatingFourGraph_adj {G : SimpleGraph V} {v : V} :
    G.IsActiveVertex v ↔ ∃ w, G.alternatingFourGraph.Adj v w := by
  rw [isActiveVertex_iff]
  constructor
  · rintro ⟨a, b, x, y, hq, hv⟩
    rcases hv with h | h | h | h
    · exact ⟨b, h ▸ hq.ne_ab, a, b, x, y, hq, Or.inl h, Or.inr (Or.inl rfl)⟩
    · exact ⟨a, h ▸ hq.ne_ab.symm, a, b, x, y, hq, Or.inr (Or.inl h), Or.inl rfl⟩
    · exact ⟨a, h ▸ hq.ne_ax.symm, a, b, x, y, hq, Or.inr (Or.inr (Or.inl h)), Or.inl rfl⟩
    · exact ⟨a, h ▸ hq.ne_ay.symm, a, b, x, y, hq, Or.inr (Or.inr (Or.inr h)), Or.inl rfl⟩
  · rintro ⟨_, _, a, b, x, y, hq, hv, _⟩
    exact ⟨a, b, x, y, hq, hv⟩

/-- If no edge of `A_4(G)` crosses between `S` and `Sᶜ`, then `A_4(G[S])` coincides with the
induced subgraph `A_4(G)[S]`. -/
theorem alternatingFourGraph_induce_eq_of_no_cross_adj {G : SimpleGraph V} {S : Set V}
    (hcross : ∀ u ∈ S, ∀ v ∉ S, ¬ G.alternatingFourGraph.Adj u v) :
    (G.induce S).alternatingFourGraph = G.alternatingFourGraph.induce S := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [alternatingFourGraph_adj, induce_adj, ne_eq, Subtype.mk.injEq]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨a, b, x, y, hq, hu', hv'⟩
    refine ⟨a.1, b.1, x.1, y.1, ?_, ?_, ?_⟩
    · refine ⟨?_, hq.adj_ab, hq.adj_xy, hq.not_adj_ax, hq.not_adj_by⟩
      simp [Subtype.ext_iff.not.mp hq.ne_ab, Subtype.ext_iff.not.mp hq.ne_ax,
        Subtype.ext_iff.not.mp hq.ne_ay, Subtype.ext_iff.not.mp hq.ne_bx,
        Subtype.ext_iff.not.mp hq.ne_by, Subtype.ext_iff.not.mp hq.ne_xy]
    · rcases hu' with h | h | h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
      · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))
    · rcases hv' with h | h | h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
      · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))
  · rintro ⟨a, b, x, y, hq, hu', hv'⟩
    have hmem : ∀ z, (z = a ∨ z = b ∨ z = x ∨ z = y) → z ∈ S := by
      intro z hz
      by_cases hzu : z = u
      · exact hzu ▸ hu
      · by_contra hzS
        exact hcross u hu z hzS ⟨Ne.symm hzu, a, b, x, y, hq, hu', hz⟩
    refine ⟨⟨a, hmem a (Or.inl rfl)⟩, ⟨b, hmem b (Or.inr (Or.inl rfl))⟩,
      ⟨x, hmem x (Or.inr (Or.inr (Or.inl rfl)))⟩, ⟨y, hmem y (Or.inr (Or.inr (Or.inr rfl)))⟩,
      ?_, ?_, ?_⟩
    · refine ⟨?_, hq.adj_ab, hq.adj_xy, hq.not_adj_ax, hq.not_adj_by⟩
      simp [hq.ne_ab, hq.ne_ax, hq.ne_ay, hq.ne_bx, hq.ne_by, hq.ne_xy]
    · rcases hu' with rfl | rfl | rfl | rfl <;> simp
    · rcases hv' with rfl | rfl | rfl | rfl <;> simp

private lemma not_isTwoSwitchQuad_tyshkevichJoin_mixed {Sp : SimpleGraph V₁} {K I : Set V₁}
    (hKI : Sp.IsSplitPartition K I) (H : SimpleGraph V₂)
    {a b x y : V₁ ⊕ V₂} (hq : (Sp.tyshkevichJoin K H).IsTwoSwitchQuad a b x y)
    {u : V₁} {v : V₂}
    (hu : Sum.inl u = a ∨ Sum.inl u = b ∨ Sum.inl u = x ∨ Sum.inl u = y)
    (hv : Sum.inr v = a ∨ Sum.inr v = b ∨ Sum.inr v = x ∨ Sum.inr v = y) : False := by
  have hmemI : ∀ p : V₁, p ∉ K → p ∈ I := fun p hp ↦
    (Set.mem_union _ _ _).mp (hKI.union_eq_univ ▸ Set.mem_univ p) |>.resolve_left hp
  have hab := hq.adj_ab
  have hxy := hq.adj_xy
  have hax := hq.not_adj_ax
  have hby := hq.not_adj_by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      cases x with
      | inl x =>
        cases y with
        | inl y => simp at hv
        | inr y =>
          simp only [tyshkevichJoin_adj_inl_inl, tyshkevichJoin_adj_inl_inr] at hab hxy hax hby
          have hbI : b ∈ I := hmemI b hby
          have haK : a ∉ K := fun haK ↦
            hax (hKI.isClique haK hxy (fun heq ↦ hq.ne_ax (congrArg Sum.inl heq)))
          exact hKI.isIndepSet (hmemI a haK) hbI (fun heq ↦ hq.ne_ab (congrArg Sum.inl heq)) hab
      | inr x =>
        cases y with
        | inl y =>
          simp only [tyshkevichJoin_adj_inl_inl, tyshkevichJoin_adj_inl_inr,
            tyshkevichJoin_adj_inr_inl] at hab hxy hax hby
          have haI : a ∈ I := hmemI a hax
          have hbK : b ∉ K := fun hbK ↦
            hby (hKI.isClique hbK hxy (fun heq ↦ hq.ne_by (congrArg Sum.inl heq)))
          exact hKI.isIndepSet haI (hmemI b hbK) (fun heq ↦ hq.ne_ab (congrArg Sum.inl heq)) hab
        | inr y =>
          simp only [tyshkevichJoin_adj_inl_inl, tyshkevichJoin_adj_inl_inr] at hab hax hby
          exact hKI.isIndepSet (hmemI a hax) (hmemI b hby)
            (fun heq ↦ hq.ne_ab (congrArg Sum.inl heq)) hab
    | inr b =>
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          simp only [tyshkevichJoin_adj_inl_inl, tyshkevichJoin_adj_inl_inr,
            tyshkevichJoin_adj_inr_inl] at hab hxy hax hby
          have hyI : y ∈ I := hmemI y hby
          have hxK : x ∉ K := fun hxK ↦
            hax (hKI.isClique hab hxK (fun heq ↦ hq.ne_ax (congrArg Sum.inl heq)))
          exact hKI.isIndepSet (hmemI x hxK) hyI (fun heq ↦ hq.ne_xy (congrArg Sum.inl heq)) hxy
        | inr y =>
          simp only [tyshkevichJoin_adj_inl_inl, tyshkevichJoin_adj_inl_inr] at hab hxy hax
          exact hax (hKI.isClique hab hxy (fun heq ↦ hq.ne_ax (congrArg Sum.inl heq)))
      | inr x =>
        simp only [tyshkevichJoin_adj_inl_inr] at hab hax
        exact hax hab
  | inr a =>
    cases b with
    | inl b =>
      cases y with
      | inl y =>
        cases x with
        | inl x =>
          simp only [tyshkevichJoin_adj_inl_inl, tyshkevichJoin_adj_inr_inl] at hab hxy hax hby
          have hxI : x ∈ I := hmemI x hax
          have hyK : y ∉ K := fun hyK ↦
            hby (hKI.isClique hab hyK (fun heq ↦ hq.ne_by (congrArg Sum.inl heq)))
          exact hKI.isIndepSet hxI (hmemI y hyK) (fun heq ↦ hq.ne_xy (congrArg Sum.inl heq)) hxy
        | inr x =>
          simp only [tyshkevichJoin_adj_inl_inl, tyshkevichJoin_adj_inr_inl] at hab hxy hby
          exact hby (hKI.isClique hab hxy (fun heq ↦ hq.ne_by (congrArg Sum.inl heq)))
      | inr y =>
        simp only [tyshkevichJoin_adj_inr_inl, tyshkevichJoin_adj_inl_inr] at hab hby
        exact hby hab
    | inr b =>
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          simp only [tyshkevichJoin_adj_inl_inl, tyshkevichJoin_adj_inr_inl] at hxy hax hby
          exact hKI.isIndepSet (hmemI x hax) (hmemI y hby)
            (fun heq ↦ hq.ne_xy (congrArg Sum.inl heq)) hxy
        | inr y =>
          simp only [tyshkevichJoin_adj_inr_inl, tyshkevichJoin_adj_inl_inr] at hxy hax
          exact hax hxy
      | inr x =>
        cases y with
        | inl y =>
          simp only [tyshkevichJoin_adj_inr_inl] at hxy hby
          exact hby hxy
        | inr y => simp at hu

/-- No edge of the alternating 4-cycle graph `A_4(Sp ∘_K H)` crosses between the split factor `V₁`
and the base graph `V₂`. -/
theorem not_alternatingFourGraph_adj_tyshkevichJoin_inl_inr {Sp : SimpleGraph V₁} {K I : Set V₁}
    (hKI : Sp.IsSplitPartition K I) (H : SimpleGraph V₂) (u : V₁) (v : V₂) :
    ¬ (Sp.tyshkevichJoin K H).alternatingFourGraph.Adj (.inl u) (.inr v) := by
  rintro ⟨_, a, b, x, y, hq, hu, hv⟩
  exact not_isTwoSwitchQuad_tyshkevichJoin_mixed hKI H hq hu hv

private lemma exists_inl_inr_adj_of_walk {G : SimpleGraph (V₁ ⊕ V₂)} {u : V₁} {v : V₂}
    (p : G.Walk (.inl u) (.inr v)) : ∃ u' : V₁, ∃ v' : V₂, G.Adj (.inl u') (.inr v') := by
  generalize hx : (Sum.inl u : V₁ ⊕ V₂) = x at p
  generalize hy : (Sum.inr v : V₁ ⊕ V₂) = y at p
  induction p generalizing u v with
  | nil => exact absurd (hx.trans hy.symm) Sum.inl_ne_inr
  | @cons x z y hadj p ih =>
    subst hx
    cases z with
    | inl u' => exact ih rfl hy
    | inr v' => exact ⟨u, v', hadj⟩

/-- If `A_4(G)` is preconnected, then `G` is Tyshkevich-indecomposable. -/
theorem isTyshkevichIndecomposable_of_preconnected_alternatingFourGraph {V : Type u}
    {G : SimpleGraph V} (h : G.alternatingFourGraph.Preconnected) :
    G.IsTyshkevichIndecomposable := by
  rw [isTyshkevichIndecomposable_iff, isTyshkevichDecomposable_iff]
  rintro ⟨V₁, V₂, ⟨u⟩, ⟨v⟩, Sp, K, I, H, hKI, ⟨e⟩⟩
  have hpre : (Sp.tyshkevichJoin K H).alternatingFourGraph.Preconnected := by
    intro a b
    obtain ⟨p⟩ := h (e.alternatingFourGraphIso.symm a) (e.alternatingFourGraphIso.symm b)
    exact ⟨(p.map e.alternatingFourGraphIso.toHom).copy
      (e.alternatingFourGraphIso.apply_symm_apply a)
      (e.alternatingFourGraphIso.apply_symm_apply b)⟩
  obtain ⟨p⟩ := hpre (.inl u) (.inr v)
  obtain ⟨u', v', hadj⟩ := exists_inl_inr_adj_of_walk p
  exact not_alternatingFourGraph_adj_tyshkevichJoin_inl_inr hKI H u' v' hadj

/-- A simple graph `G` is *Tyshkevich-prime* if every vertex is active and `G` is
Tyshkevich-indecomposable. -/
def IsTyshkevichPrime {V : Type u} (G : SimpleGraph V) : Prop :=
  G.IsActiveGraph ∧ G.IsTyshkevichIndecomposable

/-- Definitional expansion of `SimpleGraph.IsTyshkevichPrime`. -/
theorem isTyshkevichPrime_def {V : Type u} (G : SimpleGraph V) :
    G.IsTyshkevichPrime = (G.IsActiveGraph ∧ G.IsTyshkevichIndecomposable) := by rfl

/-- Logical characterization of `SimpleGraph.IsTyshkevichPrime`. -/
@[simp]
theorem isTyshkevichPrime_iff {V : Type u} {G : SimpleGraph V} :
    G.IsTyshkevichPrime ↔ G.IsActiveGraph ∧ G.IsTyshkevichIndecomposable := by rfl

/-- A simple graph `G` is *Tyshkevich-elementary* if it is Tyshkevich-prime and twin-free. -/
def IsTyshkevichElementary {V : Type u} (G : SimpleGraph V) : Prop :=
  G.IsTyshkevichPrime ∧ G.HasNoTwins

/-- Definitional expansion of `SimpleGraph.IsTyshkevichElementary`. -/
theorem isTyshkevichElementary_def {V : Type u} (G : SimpleGraph V) :
    G.IsTyshkevichElementary = (G.IsTyshkevichPrime ∧ G.HasNoTwins) := by rfl

/-- Logical characterization of `SimpleGraph.IsTyshkevichElementary`. -/
@[simp]
theorem isTyshkevichElementary_iff {V : Type u} {G : SimpleGraph V} :
    G.IsTyshkevichElementary ↔ G.IsTyshkevichPrime ∧ G.HasNoTwins := by rfl

end AlternatingFourGraph

/-! ### 2. Vicinal preorder for 2-switch-free graphs -/

section VicinalPreorder

variable {V : Type*}

/-- In any 2-switch-free graph `G`, the neighborhoods of any two vertices `u, v` outside `{u, v}`
are comparable by inclusion (the vicinal preorder is total). -/
theorem subset_sdiff_or_of_not_isTwoSwitchQuad {G : SimpleGraph V}
    (h : ∀ a b x y, ¬ G.IsTwoSwitchQuad a b x y) (u v : V) :
    G.neighborSet u \ {v} ⊆ G.neighborSet v \ {u} ∨
      G.neighborSet v \ {u} ⊆ G.neighborSet u \ {v} := by
  by_contra hnot
  push Not at hnot
  obtain ⟨h1, h2⟩ := hnot
  obtain ⟨a, ha1, ha2⟩ := Set.not_subset.mp h1
  obtain ⟨b, hb1, hb2⟩ := Set.not_subset.mp h2
  simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff] at ha1 ha2 hb1 hb2
  have huv : u ≠ v := by
    rintro rfl
    exact ha2 ha1
  have hua : G.Adj u a := ha1.1
  have hav : a ≠ v := ha1.2
  have hvb : G.Adj v b := hb1.1
  have hbu : b ≠ u := hb1.2
  have hva : ¬ G.Adj v a := fun h' ↦ ha2 ⟨h', hua.ne.symm⟩
  have hub : ¬ G.Adj u b := fun h' ↦ hb2 ⟨h', hvb.ne.symm⟩
  have hab : a ≠ b := fun heq ↦ hub (heq ▸ hua)
  refine h u a b v ⟨?_, hua, hvb.symm, hub, fun h' ↦ hva h'.symm⟩
  simp [hua.ne, hbu.symm, huv, hab, hav, hvb.ne.symm]

private lemma card_sdiff_singleton_lt_of_ssubset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hsub : G.neighborSet u \ {v} ⊆ G.neighborSet v \ {u})
    {w : V} (hwv : w ∈ G.neighborSet v \ {u}) (hwu : w ∉ G.neighborSet u \ {v}) :
    G.degree u < G.degree v := by
  classical
  have hss : (G.neighborFinset u).erase v ⊂ (G.neighborFinset v).erase u := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
    · rw [Finset.mem_erase, mem_neighborFinset] at hz ⊢
      have hz' : z ∈ G.neighborSet u \ {v} := ⟨hz.2, hz.1⟩
      have hzv := hsub hz'
      exact ⟨hzv.2, hzv.1⟩
    · have hw1 : w ∈ (G.neighborFinset v).erase u :=
        Finset.mem_erase.mpr ⟨hwv.2, (mem_neighborFinset G v w).mpr hwv.1⟩
      rw [← heq, Finset.mem_erase, mem_neighborFinset] at hw1
      exact hwu ⟨hw1.2, hw1.1⟩
  have hlt := Finset.card_lt_card hss
  by_cases huv : G.Adj u v
  · have hv_mem : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr huv
    have hu_mem : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr huv.symm
    rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem hu_mem,
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hlt
    have hpos : 0 < G.degree u := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, hv_mem⟩
    omega
  · have hv_not : v ∉ G.neighborFinset u := fun h' ↦ huv ((mem_neighborFinset G u v).mp h')
    have hu_not : u ∉ G.neighborFinset v := fun h' ↦ huv ((mem_neighborFinset G v u).mp h').symm
    rw [Finset.erase_eq_of_notMem hv_not, Finset.erase_eq_of_notMem hu_not,
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hlt
    exact hlt

/-- Every nonempty finite 2-switch-free graph admits either a universal vertex or an isolated
vertex. -/
theorem exists_isUniversalVertex_or_isolated_of_not_isTwoSwitchQuad [Finite V] [Nonempty V]
    {G : SimpleGraph V} (h : ∀ a b x y, ¬ G.IsTwoSwitchQuad a b x y) :
    (∃ u, G.IsUniversalVertex u) ∨ (∃ v, G.neighborSet v = ∅) := by
  have : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨u, -, hu_max⟩ :=
    Finset.exists_max_image Finset.univ (fun x ↦ G.degree x) Finset.univ_nonempty
  by_cases hsub : Subsingleton V
  · exact Or.inl ⟨u, fun w hw ↦ absurd (Subsingleton.elim w u) hw⟩
  · have herase_ne : (Finset.univ.erase u).Nonempty := by
      rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨w, hwu⟩ := exists_ne u
      exact ⟨w, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩
    obtain ⟨v, hv_mem, hv_min⟩ :=
      Finset.exists_min_image (Finset.univ.erase u) (fun x ↦ G.degree x) herase_ne
    have hvu : v ≠ u := (Finset.mem_erase.mp hv_mem).1
    have hv_le : ∀ w : V, G.degree v ≤ G.degree w := by
      intro w
      by_cases hwu : w = u
      · exact hwu ▸ hu_max v (Finset.mem_univ v)
      · exact hv_min w (Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩)
    by_cases huv : G.Adj u v
    · left
      refine ⟨u, fun w hwu ↦ ?_⟩
      by_cases hwv : w = v
      · exact hwv ▸ huv
      · by_contra huw
        have hu_in : u ∈ G.neighborSet v \ {w} := ⟨huv.symm, hwu.symm⟩
        have hu_out : u ∉ G.neighborSet w \ {v} := fun h' ↦ huw h'.1.symm
        rcases subset_sdiff_or_of_not_isTwoSwitchQuad h w v with hsub' | hsub'
        · exact Nat.not_lt.mpr (hv_le w) (card_sdiff_singleton_lt_of_ssubset hsub' hu_in hu_out)
        · exact hu_out (hsub' hu_in)
    · right
      refine ⟨v, Set.eq_empty_iff_forall_notMem.mpr fun w hvw ↦ ?_⟩
      rw [mem_neighborSet] at hvw
      have hwu : w ≠ u := fun heq ↦ huv (heq ▸ hvw.symm)
      have hv_in : v ∈ G.neighborSet w \ {u} := ⟨hvw.symm, hvu⟩
      have hv_out : v ∉ G.neighborSet u \ {w} := fun h' ↦ huv h'.1
      rcases subset_sdiff_or_of_not_isTwoSwitchQuad h u w with hsub' | hsub'
      · exact Nat.not_lt.mpr (hu_max w (Finset.mem_univ w))
          (card_sdiff_singleton_lt_of_ssubset hsub' hv_in hv_out)
      · exact hv_out (hsub' hv_in)

end VicinalPreorder

/-! ### 3. Connected components of `A_4(G)` and external attachment -/

section ExternalAttachment

/-- The subgraph of `H` induced by the support of a connected component `c` is preconnected. -/
theorem preconnected_induce_connectedComponent_supp {V : Type*} (H : SimpleGraph V)
    (c : H.ConnectedComponent) : (H.induce c.supp).Preconnected := by
  intro ⟨u, hu⟩ ⟨v, hv⟩
  have hreach : H.Reachable u v := by
    have hcu : H.connectedComponentMk u = c := hu
    have hcv : H.connectedComponentMk v = c := hv
    exact ConnectedComponent.exact (hcu.trans hcv.symm)
  obtain ⟨p⟩ := hreach
  have lift : ∀ {a b : V} (ha : a ∈ c.supp) (q : H.Walk a b),
      (H.induce c.supp).Reachable ⟨a, ha⟩ ⟨b, by
        have h1 : H.connectedComponentMk a = H.connectedComponentMk b :=
          ConnectedComponent.sound ⟨q⟩
        exact h1.symm.trans ha⟩ := by
    intro a b ha q
    induction q with
    | nil => exact Reachable.refl _
    | @cons x y z hadj q ih =>
      have hy : y ∈ c.supp := (ConnectedComponent.sound hadj.reachable).symm.trans ha
      have hstep : (H.induce c.supp).Adj ⟨x, ha⟩ ⟨y, hy⟩ := hadj
      exact hstep.reachable.trans (ih hy)
  exact lift hu p

/-- For any connected component `c` of `A_4(G)`, `A_4(G[c.supp]) = A_4(G)[c.supp]`. -/
theorem alternatingFourGraph_induce_connectedComponent_supp {V : Type*} (G : SimpleGraph V)
    (c : G.alternatingFourGraph.ConnectedComponent) :
    (G.induce c.supp).alternatingFourGraph = G.alternatingFourGraph.induce c.supp := by
  refine alternatingFourGraph_induce_eq_of_no_cross_adj fun u hu v hv hadj ↦ hv ?_
  have h1 : G.alternatingFourGraph.connectedComponentMk u =
      G.alternatingFourGraph.connectedComponentMk v :=
    ConnectedComponent.sound hadj.reachable
  exact h1.symm.trans hu

/-- Every connected component `c` of `A_4(G)` induces a Tyshkevich-indecomposable subgraph of `G`.
-/
theorem isTyshkevichIndecomposable_induce_connectedComponent_supp {V : Type u}
    (G : SimpleGraph V) (c : G.alternatingFourGraph.ConnectedComponent) :
    (G.induce c.supp).IsTyshkevichIndecomposable := by
  apply isTyshkevichIndecomposable_of_preconnected_alternatingFourGraph
  rw [alternatingFourGraph_induce_connectedComponent_supp]
  exact preconnected_induce_connectedComponent_supp G.alternatingFourGraph c

private lemma isClique_of_splitAttached_connectedComponent {V : Type u} {G : SimpleGraph V}
    (c : G.alternatingFourGraph.ConnectedComponent) {v : V} (hv : v ∉ c.supp)
    (hB : (c.supp \ G.neighborSet v).Nonempty) :
    G.IsClique (G.neighborSet v ∩ c.supp) := by
  set A : Set V := G.neighborSet v ∩ c.supp
  set B : Set V := c.supp \ G.neighborSet v
  by_contra hnot_clique
  let K₀ : Set V := {a ∈ A | ∀ a' ∈ A, a' ≠ a → G.Adj a a'}
  let I₀ : Set V := A \ K₀
  have hI₀_ne : I₀.Nonempty := by
    rw [isClique_iff] at hnot_clique
    have hnot' : ¬ ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → G.Adj a₁ a₂ := fun hall ↦
      hnot_clique fun a₁ ha₁ a₂ ha₂ hne ↦ hall a₁ ha₁ a₂ ha₂ hne
    push Not at hnot'
    obtain ⟨a₁, ha₁, a₂, ha₂, hne, hnadj⟩ := hnot'
    exact ⟨a₁, ha₁, fun hK ↦ hnadj (hK.2 a₂ ha₂ hne.symm)⟩
  have hI₀_B : ∀ a₁ ∈ I₀, ∀ b ∈ B, ¬ G.Adj a₁ b := by
    intro a₁ ha₁ b hb hadj
    have ha₁_notK : ¬ ∀ a' ∈ A, a' ≠ a₁ → G.Adj a₁ a' := fun hall ↦ ha₁.2 ⟨ha₁.1, hall⟩
    push Not at ha₁_notK
    obtain ⟨a₂, ha₂, hne21, hnadj12⟩ := ha₁_notK
    have hq : G.IsTwoSwitchQuad v a₂ b a₁ := by
      have hva₂ : v ≠ a₂ := fun heq ↦ hv (heq ▸ ha₂.2)
      have hvb : v ≠ b := fun heq ↦ hv (heq ▸ hb.1)
      have hva₁ : v ≠ a₁ := fun heq ↦ hv (heq ▸ ha₁.1.2)
      have ha₂b : a₂ ≠ b := fun heq ↦ hb.2 (heq ▸ ha₂.1)
      have hba₁ : b ≠ a₁ := fun heq ↦ hb.2 (heq ▸ ha₁.1.1)
      refine ⟨?_, ha₂.1, hadj.symm, hb.2, fun h' ↦ hnadj12 h'.symm⟩
      simp [hva₂, hvb, hva₁, ha₂b, hne21, hba₁]
    have hadj4 : G.alternatingFourGraph.Adj v a₁ :=
      ⟨fun heq ↦ hv (heq ▸ ha₁.1.2), v, a₂, b, a₁, hq, Or.inl rfl, Or.inr (Or.inr (Or.inr rfl))⟩
    have hcomp : G.alternatingFourGraph.connectedComponentMk v =
        G.alternatingFourGraph.connectedComponentMk a₁ :=
      ConnectedComponent.sound hadj4.reachable
    exact hv (hcomp.trans ha₁.1.2)
  have hB_indep : G.IsIndepSet B := by
    intro b₁ hb₁ b₂ hb₂ hne hadj
    obtain ⟨a₁, ha₁⟩ := hI₀_ne
    have hq : G.IsTwoSwitchQuad v a₁ b₁ b₂ := by
      have hva₁ : v ≠ a₁ := fun heq ↦ hv (heq ▸ ha₁.1.2)
      have hvb₁ : v ≠ b₁ := fun heq ↦ hv (heq ▸ hb₁.1)
      have hvb₂ : v ≠ b₂ := fun heq ↦ hv (heq ▸ hb₂.1)
      have ha₁b₁ : a₁ ≠ b₁ := fun heq ↦ hb₁.2 (heq ▸ ha₁.1.1)
      have ha₁b₂ : a₁ ≠ b₂ := fun heq ↦ hb₂.2 (heq ▸ ha₁.1.1)
      refine ⟨?_, ha₁.1.1, hadj, hb₁.2, hI₀_B a₁ ha₁ b₂ hb₂⟩
      simp [hva₁, hvb₁, hvb₂, ha₁b₁, ha₁b₂, hne]
    have hadj4 : G.alternatingFourGraph.Adj v a₁ :=
      ⟨fun heq ↦ hv (heq ▸ ha₁.1.2), v, a₁, b₁, b₂, hq, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    have hcomp : G.alternatingFourGraph.connectedComponentMk v =
        G.alternatingFourGraph.connectedComponentMk a₁ :=
      ConnectedComponent.sound hadj4.reachable
    exact hv (hcomp.trans ha₁.1.2)
  let S₁ : Set V := K₀ ∪ B
  let S₂ : Set V := I₀
  have hS₁_sub : S₁ ⊆ c.supp := Set.union_subset (fun _ h ↦ h.1.2) (fun _ h ↦ h.1)
  have hS₂_sub : S₂ ⊆ c.supp := fun _ h ↦ h.1.2
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro x (hxK | hxB) hxI
    · exact hxI.2 hxK
    · exact hxB.2 hxI.1.1
  have hunion12 : S₁ ∪ S₂ = c.supp := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hS₁_sub hx
      · exact hS₂_sub hx
    · intro hx
      by_cases hxv : x ∈ G.neighborSet v
      · by_cases hxK : x ∈ K₀
        · exact Or.inl (Or.inl hxK)
        · exact Or.inr ⟨⟨hxv, hx⟩, hxK⟩
      · exact Or.inl (Or.inr ⟨hx, hxv⟩)
  let K₁ : Set ↥S₁ := {x | x.1 ∈ K₀}
  let I₁ : Set ↥S₁ := {x | x.1 ∈ B}
  have hKI₁ : (G.induce S₁).IsSplitPartition K₁ I₁ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro x hxK hxB
      exact hxB.2 hxK.1.1
    · ext ⟨x, hx⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, K₁, I₁]
      exact hx
    · intro x hx y hy hne
      exact hx.2 y.1 hy.1 (fun heq ↦ hne (Subtype.ext heq.symm))
    · intro x hx y hy hne
      exact hB_indep hx hy (fun heq ↦ hne (Subtype.ext heq))
  have hdec : (G.induce c.supp).IsTyshkevichDecomposable := by
    rw [isTyshkevichDecomposable_iff]
    have hS₁_ne : Nonempty ↥S₁ := by
      obtain ⟨b, hb⟩ := hB
      exact ⟨⟨b, Or.inr hb⟩⟩
    have hS₂_ne : Nonempty ↥S₂ := by
      obtain ⟨a, ha⟩ := hI₀_ne
      exact ⟨⟨a, ha⟩⟩
    refine ⟨↥S₁, ↥S₂, hS₁_ne, hS₂_ne, G.induce S₁, K₁, I₁, G.induce S₂, hKI₁, ⟨?_⟩⟩
    classical
    refine
      { toFun := fun x ↦
          if hx : x.1 ∈ S₁ then Sum.inl ⟨x.1, hx⟩
          else Sum.inr ⟨x.1, ((Set.mem_union _ _ _).mp (hunion12.symm ▸ x.2)).resolve_left hx⟩
        invFun := fun
          | Sum.inl x => ⟨x.1, hS₁_sub x.2⟩
          | Sum.inr x => ⟨x.1, hS₂_sub x.2⟩
        left_inv := fun ⟨x, hx⟩ ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun
          | Sum.inl ⟨x, hx⟩ => by simp [hx]
          | Sum.inr ⟨x, hx⟩ => by
            have hnot : x ∉ S₁ := fun hx1 ↦ Set.disjoint_left.mp hdisj12 hx1 hx
            simp [hnot]
        map_rel_iff' := by
          rintro ⟨x, hx⟩ ⟨y, hy⟩
          dsimp only [Equiv.coe_fn_mk]
          split_ifs with hx1 hy1 hy1
          · simp [tyshkevichJoin_adj_inl_inl]
          · simp only [tyshkevichJoin_adj_inl_inr, Set.mem_ofPred_eq, K₁, induce_adj]
            have hy2 : y ∈ I₀ := ((Set.mem_union _ _ _).mp (hunion12.symm ▸ hy)).resolve_left hy1
            constructor
            · intro hxK
              have hxy : y ≠ x := fun heq ↦ hy2.2 (heq ▸ hxK)
              exact hxK.2 y hy2.1 hxy
            · intro hadj
              rcases hx1 with hxK | hxB
              · exact hxK
              · exact absurd hadj.symm (hI₀_B y hy2 x hxB)
          · simp only [tyshkevichJoin_adj_inr_inl, Set.mem_ofPred_eq, K₁, induce_adj]
            have hx2 : x ∈ I₀ := ((Set.mem_union _ _ _).mp (hunion12.symm ▸ hx)).resolve_left hx1
            constructor
            · intro hyK
              have hyx : x ≠ y := fun heq ↦ hx2.2 (heq ▸ hyK)
              exact (hyK.2 x hx2.1 hyx).symm
            · intro hadj
              rcases hy1 with hyK | hyB
              · exact hyK
              · exact absurd hadj (hI₀_B x hx2 y hyB)
          · simp [tyshkevichJoin_adj_inr_inr] }
  exact isTyshkevichIndecomposable_induce_connectedComponent_supp G c hdec

/-- External-attachment lemma (Barrus–West): if an external vertex `v ∉ c.supp` is split-attached
to a connected component `c` of `A_4(G)` (having both a neighbor and a non-neighbor in `c.supp`),
then its neighbors in `c.supp` form a clique and its non-neighbors in `c.supp` form an independent
set. -/
theorem isClique_and_isIndepSet_of_splitAttached_connectedComponent {V : Type u} {G : SimpleGraph V}
    (c : G.alternatingFourGraph.ConnectedComponent) {v : V} (hv : v ∉ c.supp)
    (hA : (G.neighborSet v ∩ c.supp).Nonempty) (hB : (c.supp \ G.neighborSet v).Nonempty) :
    G.IsClique (G.neighborSet v ∩ c.supp) ∧ G.IsIndepSet (c.supp \ G.neighborSet v) := by
  refine ⟨isClique_of_splitAttached_connectedComponent c hv hB, ?_⟩
  obtain ⟨w, hw⟩ := c.nonempty_supp
  let c' : Gᶜ.alternatingFourGraph.ConnectedComponent :=
    Gᶜ.alternatingFourGraph.connectedComponentMk w
  have hsupp_eq : c'.supp = c.supp := by
    ext x
    simp only [ConnectedComponent.mem_supp_iff, c']
    have hreach : Gᶜ.alternatingFourGraph.Reachable x w ↔ G.alternatingFourGraph.Reachable x w := by
      rw [alternatingFourGraph_compl]
    constructor
    · intro hx
      exact (ConnectedComponent.sound (hreach.mp (ConnectedComponent.exact hx))).trans hw
    · intro hx
      exact ConnectedComponent.sound (hreach.mpr (ConnectedComponent.exact (hx.trans hw.symm)))
  have hN_compl : Gᶜ.neighborSet v ∩ c'.supp = c.supp \ G.neighborSet v := by
    ext x
    rw [hsupp_eq]
    simp only [Set.mem_inter_iff, mem_neighborSet, compl_adj, Set.mem_sdiff]
    constructor
    · rintro ⟨⟨_, hnadj⟩, hx⟩; exact ⟨hx, hnadj⟩
    · rintro ⟨hx, hnadj⟩; exact ⟨⟨fun heq ↦ hv (heq ▸ hx), hnadj⟩, hx⟩
  have hB_compl : c'.supp \ Gᶜ.neighborSet v = G.neighborSet v ∩ c.supp := by
    ext x
    rw [hsupp_eq]
    simp only [Set.mem_sdiff, mem_neighborSet, compl_adj, not_and, not_not, Set.mem_inter_iff]
    constructor
    · rintro ⟨hx, h⟩; exact ⟨h (fun heq ↦ hv (heq ▸ hx)), hx⟩
    · rintro ⟨hadj, hx⟩; exact ⟨hx, fun _ ↦ hadj⟩
  have hcl := isClique_of_splitAttached_connectedComponent c' (hsupp_eq.symm ▸ hv)
    (hB_compl.symm ▸ hA)
  rw [hN_compl] at hcl
  intro x hx y hy hne hadj
  exact (hcl hx hy hne).2 hadj

end ExternalAttachment

/-! ### 4. Non-degenerate witnesses -/

section Witnesses

/-- The path graph `P₄` is Tyshkevich-prime. -/
theorem isTyshkevichPrime_pathGraph_four : (pathGraph 4).IsTyshkevichPrime :=
  ⟨isActiveGraph_pathGraph_four, isTyshkevichIndecomposable_pathGraph_four⟩

/-- The path graph `P₄` is Tyshkevich-elementary. -/
theorem isTyshkevichElementary_pathGraph_four : (pathGraph 4).IsTyshkevichElementary :=
  ⟨isTyshkevichPrime_pathGraph_four, hasNoTwins_pathGraph_four⟩

/-- The alternating 4-cycle graph `A_4(C₄)` of the 4-cycle is connected. -/
theorem connected_alternatingFourGraph_cycleGraph_four :
    (cycleGraph 4).alternatingFourGraph.Connected := by
  have hq : (cycleGraph 4).IsTwoSwitchQuad 0 1 2 3 := by
    rw [isTwoSwitchQuad_iff]
    simp only [cycleGraph_adj]
    decide
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · exact huv ▸ Reachable.refl u
  · refine Adj.reachable ⟨huv, 0, 1, 2, 3, hq, ?_, ?_⟩
    · fin_cases u <;> simp
    · fin_cases v <;> simp

end Witnesses

end SimpleGraph
