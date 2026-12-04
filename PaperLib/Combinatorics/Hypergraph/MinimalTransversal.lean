module

public import PaperLib.Combinatorics.Hypergraph.Transversal

/-!
# Minimum-Cardinality Transversals, Singleton-Hit Sets, and Relative Shrinking

This module extends `PaperLib.Combinatorics.Hypergraph.Transversal` with minimum-cardinality
vertex covers, the `MCHS ⊆ MHS ⊆ HS` inclusion chain, critical-hyperedge deletion and
singleton-hit characterizations of the Murakami–Uno condition, unconditional relative shrinking and
the sharp interval criterion for minimal transversals, finite-ground-type `Finset` transversal
families, and strict separation witnesses on `Fin 2` and `Fin 3`.

## Main declarations

- `Hypergraph.IsMinCardVertexCover`, `Hypergraph.IsMinCardVertexCover.isMinimalVertexCover`,
  `Hypergraph.IsMinCardVertexCover.isMinimalVertexCover_of_finite`,
  `Hypergraph.setOf_isMinCardVertexCover_subset_isMinimalVertexCover`,
  `Hypergraph.setOf_isMinimalVertexCover_subset_isVertexCover`,
  `Hypergraph.exists_isMinCardVertexCover_iff_hasNonemptyEdges`: minimum-cardinality vertex covers,
  the `MCHS ⊆ MHS ⊆ HS` chain, and existence criterion.
- `Hypergraph.IsVertexCover.sdiff_singleton_iff_critEdges_eq_empty`,
  `Hypergraph.critEdges_anti`, `Hypergraph.singletonHitUnion`,
  `Hypergraph.mem_singletonHitUnion_iff`, `Hypergraph.singletonHitUnion_subset`,
  `Hypergraph.satisfiesMurakamiUno_iff_singletonHitUnion_eq`,
  `Hypergraph.critEdges_nonempty_iff_exists_ncard_eq_one`: critical-hyperedge deletion criterion,
  antitonicity of `critEdges`, and the singleton-hit-union characterization of
  `SatisfiesMurakamiUno`.
- `Hypergraph.IsVertexCover.exists_subset_between_critEdges_nonempty`,
  `Hypergraph.exists_isMinimalVertexCover_between_of_critEdges_nonempty`,
  `Hypergraph.exists_isMinimalVertexCover_between_iff`,
  `Hypergraph.claimFourCounterexampleHypergraph`: relative shrinking between `Z₀ ⊆ Z`, sharp
  interval criterion for minimal vertex covers, and the two-vertex sharpness counterexample.
- `Hypergraph.vertexCoversFinset`, `Hypergraph.minimalVertexCoversFinset`,
  `Hypergraph.minCardVertexCoversFinset`, `Hypergraph.murakamiUnoFinset`,
  `Hypergraph.minimalVertexCoversFinset_eq_inter`,
  `Hypergraph.minCardVertexCoversFinset_subset_minimalVertexCoversFinset`,
  `Hypergraph.minimalVertexCoversFinset_subset_vertexCoversFinset`,
  `Hypergraph.minimalVertexCoversFinset_nonempty_iff_hasNonemptyEdges`,
  `Hypergraph.exists_minimalVertexCoversFinset_subset_of_mem_vertexCoversFinset`: finite-ground-type
  `Finset` transversal families and their containment and shrinking API.
- `Hypergraph.isMinCardVertexCover_starHypergraphFinThree_iff`,
  `Hypergraph.isMinimalVertexCover_and_not_isMinCardVertexCover_starHypergraphFinThree`,
  `Hypergraph.strict_transversal_chain_starHypergraphFinThree`: strict separation witnesses for
  `MCHS ⊂ MHS ⊂ HS` on `starHypergraphFinThree`.
-/

@[expose] public section

namespace Hypergraph

section MinCardVertexCovers

variable {V : Type*}

/-- A subset `T : Set V` is a *minimum-cardinality vertex cover* (or *minimum transversal*) of `H`
if `T` is a vertex cover of `H` whose extended cardinality equals `H.vertexCoverNum`. -/
def IsMinCardVertexCover (H : Hypergraph V) (T : Set V) : Prop :=
  H.IsVertexCover T ∧ T.encard = H.vertexCoverNum

/-- Definitional unfolding of `Hypergraph.IsMinCardVertexCover`. -/
lemma isMinCardVertexCover_def (H : Hypergraph V) (T : Set V) :
    H.IsMinCardVertexCover T ↔ H.IsVertexCover T ∧ T.encard = H.vertexCoverNum := Iff.rfl

/-- Characterization of `Hypergraph.IsMinCardVertexCover` via vertex-cover feasibility and
extended-cardinality optimality. -/
@[grind =]
theorem isMinCardVertexCover_iff {H : Hypergraph V} {T : Set V} :
    H.IsMinCardVertexCover T ↔ H.IsVertexCover T ∧ T.encard = H.vertexCoverNum := Iff.rfl

/-- Every minimum-cardinality vertex cover of `H` is a vertex cover of `H`. -/
theorem IsMinCardVertexCover.isVertexCover {H : Hypergraph V} {T : Set V}
    (hT : H.IsMinCardVertexCover T) : H.IsVertexCover T :=
  hT.1

/-- Every minimum-cardinality vertex cover of `H` has extended cardinality `H.vertexCoverNum`. -/
theorem IsMinCardVertexCover.encard_eq {H : Hypergraph V} {T : Set V}
    (hT : H.IsMinCardVertexCover T) : T.encard = H.vertexCoverNum :=
  hT.2

/-- Every finite minimum-cardinality vertex cover of `H` is an inclusion-minimal vertex cover. -/
theorem IsMinCardVertexCover.isMinimalVertexCover {H : Hypergraph V} {T : Set V}
    (hT : H.IsMinCardVertexCover T) (hfin : T.Finite) : H.IsMinimalVertexCover T := by
  rw [isMinimalVertexCover_iff]
  refine ⟨hT.isVertexCover, fun T' hT' hsub ↦ ?_⟩
  by_contra hne
  have hlt : T'.encard < T.encard :=
    (hfin.subset hsub).encard_lt_encard (hsub.ssubset_of_ne (Ne.symm hne))
  rw [hT.encard_eq] at hlt
  exact not_lt_of_ge hT'.vertexCoverNum_le_encard hlt

/-- On a finite ground type `V`, every minimum-cardinality vertex cover of `H` is an
inclusion-minimal vertex cover. -/
theorem IsMinCardVertexCover.isMinimalVertexCover_of_finite [Finite V] {H : Hypergraph V}
    {T : Set V} (hT : H.IsMinCardVertexCover T) : H.IsMinimalVertexCover T :=
  hT.isMinimalVertexCover (Set.toFinite T)

/-- On a finite ground type `V`, the family of minimum-cardinality vertex covers of `H` is
contained in the family of inclusion-minimal vertex covers (`MCHS ⊆ MHS`). -/
theorem setOf_isMinCardVertexCover_subset_isMinimalVertexCover [Finite V] (H : Hypergraph V) :
    {T : Set V | H.IsMinCardVertexCover T} ⊆ {T : Set V | H.IsMinimalVertexCover T} :=
  fun _ hT ↦ hT.isMinimalVertexCover_of_finite

/-- The family of inclusion-minimal vertex covers of `H` is contained in the family of all vertex
covers (`MHS ⊆ HS`). -/
theorem setOf_isMinimalVertexCover_subset_isVertexCover (H : Hypergraph V) :
    {T : Set V | H.IsMinimalVertexCover T} ⊆ {T : Set V | H.IsVertexCover T} :=
  fun _ hT ↦ hT.isVertexCover

/-- A hypergraph `H` admits a minimum-cardinality vertex cover if and only if every hyperedge of
`H` is nonempty. -/
theorem exists_isMinCardVertexCover_iff_hasNonemptyEdges (H : Hypergraph V) :
    (∃ T, H.IsMinCardVertexCover T) ↔ H.HasNonemptyEdges := by
  constructor
  · rintro ⟨T, hT⟩
    exact (H.exists_isVertexCover_iff_hasNonemptyEdges).mp ⟨T, hT.isVertexCover⟩
  · intro hne
    have hS : (Set.encard '' {T : Set V | H.IsVertexCover T}).Nonempty :=
      ⟨V(H).encard, V(H), (H.isVertexCover_vertexSet_iff_hasNonemptyEdges).mpr hne, rfl⟩
    obtain ⟨T, hT, hTcard⟩ := csInf_mem hS
    exact ⟨T, hT, hTcard.trans H.vertexCoverNum_def.symm⟩

end MinCardVertexCovers

section CriticalEdgesAndSingletonHit

variable {V : Type*}

/-- **Critical-hyperedge deletion criterion.** Deleting a vertex `v` from a vertex cover `T` of `H`
yields a vertex cover of `H` if and only if `v` has no critical hyperedge relative to `T`. -/
theorem IsVertexCover.sdiff_singleton_iff_critEdges_eq_empty {H : Hypergraph V} {T : Set V} {v : V}
    (hT : H.IsVertexCover T) : H.IsVertexCover (T \ {v}) ↔ H.critEdges v T = ∅ := by
  rw [isVertexCover_iff, Set.eq_empty_iff_forall_notMem]
  simp only [mem_critEdges_iff, not_and]
  refine forall₂_congr fun e he ↦ ?_
  refine ⟨fun hne heT ↦ ?_, fun hne_eq ↦ ?_⟩
  · obtain ⟨w, hwe, hwT, hwv⟩ := hne
    have hw_sing : w ∈ ({v} : Set V) := heT ▸ ⟨hwe, hwT⟩
    exact hwv (Set.mem_singleton_iff.mp hw_sing)
  · by_contra hemp
    apply hne_eq
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      by_contra hxv
      exact hemp ⟨x, hx.1, hx.2, hxv⟩
    · obtain ⟨w, hw⟩ := hT e he
      have hwv : w = v := by
        by_contra hwv
        exact hemp ⟨w, hw.1, hw.2, hwv⟩
      rw [← hwv]
      exact Set.singleton_subset_iff.mpr hw

/-- **Antitonicity of critical hyperedges.** If `Y₁ ⊆ Y₂` and `v ∈ Y₁`, then every critical
hyperedge for `v` relative to `Y₂` remains critical for `v` relative to `Y₁`. -/
theorem critEdges_anti {H : Hypergraph V} {v : V} {Y₁ Y₂ : Set V} (hsub : Y₁ ⊆ Y₂) (hv : v ∈ Y₁) :
    H.critEdges v Y₂ ⊆ H.critEdges v Y₁ := by
  intro e he
  rw [mem_critEdges_iff] at he ⊢
  refine ⟨he.1, Set.Subset.antisymm ?_ ?_⟩
  · calc
      e ∩ Y₁ ⊆ e ∩ Y₂ := Set.inter_subset_inter_right e hsub
      _ = {v} := he.2
  · have hve : v ∈ e := (he.2.symm.subset (Set.mem_singleton v)).1
    exact Set.singleton_subset_iff.mpr ⟨hve, hv⟩

/-- The *singleton-hit union* of a vertex subset `X` in `H`: the union of all intersections
`e ∩ X` over hyperedges `e ∈ E(H)` that intersect `X` in at most one vertex. -/
def singletonHitUnion (H : Hypergraph V) (X : Set V) : Set V :=
  ⋃ e ∈ {e ∈ E(H) | (e ∩ X).Subsingleton}, (e ∩ X)

/-- Definitional unfolding of `Hypergraph.singletonHitUnion`. -/
lemma singletonHitUnion_def (H : Hypergraph V) (X : Set V) :
    H.singletonHitUnion X = ⋃ e ∈ {e ∈ E(H) | (e ∩ X).Subsingleton}, (e ∩ X) := rfl

/-- A vertex `v` has a critical hyperedge relative to `X` if and only if some hyperedge
`e ∈ E(H)` meets `X` in a subsingleton containing `v` (equivalently, `|e ∩ X| = 1` with
`v ∈ e ∩ X`). -/
theorem critEdges_nonempty_iff_exists_ncard_eq_one {H : Hypergraph V} {v : V} {X : Set V} :
    (H.critEdges v X).Nonempty ↔ ∃ e ∈ E(H), v ∈ e ∩ X ∧ (e ∩ X).Subsingleton := by
  constructor
  · rintro ⟨e, he⟩
    rw [mem_critEdges_iff] at he
    exact ⟨e, he.1, he.2.symm ▸ Set.mem_singleton v, he.2.symm ▸ Set.subsingleton_singleton⟩
  · rintro ⟨e, heH, hv, hsub⟩
    refine ⟨e, mem_critEdges_iff.mpr
      ⟨heH, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hv)⟩⟩
    intro x hx
    exact Set.mem_singleton_iff.mpr (hsub hx hv)

/-- Membership in `H.singletonHitUnion X` is equivalent to admitting a critical hyperedge relative
to `X`. -/
@[simp, grind =]
theorem mem_singletonHitUnion_iff {H : Hypergraph V} {X : Set V} {v : V} :
    v ∈ H.singletonHitUnion X ↔ (H.critEdges v X).Nonempty := by
  rw [singletonHitUnion_def, critEdges_nonempty_iff_exists_ncard_eq_one]
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  exact exists_congr fun _ ↦ ⟨fun ⟨⟨heH, hsub⟩, hv⟩ ↦ ⟨heH, hv, hsub⟩,
    fun ⟨heH, hv, hsub⟩ ↦ ⟨⟨heH, hsub⟩, hv⟩⟩

/-- Every vertex in `H.singletonHitUnion X` belongs to `X`. -/
theorem singletonHitUnion_subset (H : Hypergraph V) (X : Set V) :
    H.singletonHitUnion X ⊆ X :=
  Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right

/-- **Singleton-hit characterization of the Murakami–Uno condition.** A subset `X : Set V`
satisfies the Murakami–Uno minimality condition in `H` if and only if
`H.singletonHitUnion X = X`. -/
theorem satisfiesMurakamiUno_iff_singletonHitUnion_eq {H : Hypergraph V} {X : Set V} :
    H.SatisfiesMurakamiUno X ↔ H.singletonHitUnion X = X := by
  rw [satisfiesMurakamiUno_iff, Set.Subset.antisymm_iff]
  refine ⟨fun h ↦ ⟨H.singletonHitUnion_subset X, fun v hv ↦ mem_singletonHitUnion_iff.mpr (h v hv)⟩,
    fun h v hv ↦ mem_singletonHitUnion_iff.mp (h.2 hv)⟩

end CriticalEdgesAndSingletonHit

section RelativeShrinking

variable {V : Type*}

/-- **Unconditional relative shrinking.** Given a vertex cover `Z` of `H` and `Z₀ ⊆ Z` with
`Z \ Z₀` finite, there exists a vertex cover `Y` with `Z₀ ⊆ Y ⊆ Z` such that every vertex
`b ∈ Y \ Z₀` admits a critical hyperedge relative to `Y`. -/
theorem IsVertexCover.exists_subset_between_critEdges_nonempty {H : Hypergraph V} {Z₀ Z : Set V}
    (hZ : H.IsVertexCover Z) (hsub : Z₀ ⊆ Z) (hfin : (Z \ Z₀).Finite) :
    ∃ Y, Z₀ ⊆ Y ∧ Y ⊆ Z ∧ H.IsVertexCover Y ∧ ∀ b ∈ Y \ Z₀, (H.critEdges b Y).Nonempty := by
  let S : Set (Set V) := {Y : Set V | Z₀ ⊆ Y ∧ Y ⊆ Z ∧ H.IsVertexCover Y}
  have hSfin : S.Finite := (hfin.powerset.image (Z₀ ∪ ·)).subset fun Y hY ↦
    ⟨Y \ Z₀, Set.sdiff_subset_sdiff_left hY.2.1, Set.union_sdiff_cancel hY.1⟩
  have hSne : S.Nonempty := ⟨Z, hsub, Set.Subset.rfl, hZ⟩
  obtain ⟨Y, hY⟩ := hSfin.exists_minimal hSne
  refine ⟨Y, hY.prop.1, hY.prop.2.1, hY.prop.2.2, fun b hb ↦ ?_⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcov' : H.IsVertexCover (Y \ {b}) :=
    (hY.prop.2.2.sdiff_singleton_iff_critEdges_eq_empty).mpr hemp
  have hZ₀' : Z₀ ⊆ Y \ {b} := fun x hx ↦ ⟨hY.prop.1 hx, fun hxb ↦ hb.2 (hxb ▸ hx)⟩
  have hmem' : Y \ {b} ∈ S := ⟨hZ₀', Set.sdiff_subset.trans hY.prop.2.1, hcov'⟩
  have heq : Y = Y \ {b} := hY.eq_of_superset hmem' Set.sdiff_subset
  have hb_diff : b ∈ Y \ {b} := heq ▸ hb.1
  exact hb_diff.2 rfl

/-- **Sufficient condition for a minimal transversal in an interval `[Z₀, Z]`.** If `Z` is a vertex
cover of `H`, `Z₀ ⊆ Z` with `Z \ Z₀` finite, and every `a ∈ Z₀` has a critical hyperedge relative
to `Z`, then there exists an inclusion-minimal vertex cover `Y` with `Z₀ ⊆ Y ⊆ Z`. -/
theorem exists_isMinimalVertexCover_between_of_critEdges_nonempty {H : Hypergraph V} {Z₀ Z : Set V}
    (hZ : H.IsVertexCover Z) (hsub : Z₀ ⊆ Z) (hfin : (Z \ Z₀).Finite)
    (hcrit : ∀ a ∈ Z₀, (H.critEdges a Z).Nonempty) :
    ∃ Y, Z₀ ⊆ Y ∧ Y ⊆ Z ∧ H.IsMinimalVertexCover Y := by
  obtain ⟨Y, hZ₀Y, hYZ, hYcov, hYcrit⟩ :=
    hZ.exists_subset_between_critEdges_nonempty hsub hfin
  refine ⟨Y, hZ₀Y, hYZ, isMinimalVertexCover_iff_isVertexCover_and_satisfiesMurakamiUno.mpr
    ⟨hYcov, fun v hv ↦ ?_⟩⟩
  by_cases hv0 : v ∈ Z₀
  · exact (hcrit v hv0).mono (critEdges_anti hYZ hv)
  · exact hYcrit v ⟨hv, hv0⟩

/-- **Sharp interval characterization of minimal transversals.** Whenever `Z \ Z₀` is finite, there
exists an inclusion-minimal vertex cover `Y` of `H` with `Z₀ ⊆ Y ⊆ Z` if and only if there exists a
vertex cover `Y` of `H` with `Z₀ ⊆ Y ⊆ Z` such that every `a ∈ Z₀` has a critical hyperedge
relative to `Y`. -/
theorem exists_isMinimalVertexCover_between_iff {H : Hypergraph V} {Z₀ Z : Set V}
    (hfin : (Z \ Z₀).Finite) :
    (∃ Y, Z₀ ⊆ Y ∧ Y ⊆ Z ∧ H.IsMinimalVertexCover Y) ↔
      (∃ Y, Z₀ ⊆ Y ∧ Y ⊆ Z ∧ H.IsVertexCover Y ∧ ∀ a ∈ Z₀, (H.critEdges a Y).Nonempty) := by
  constructor
  · rintro ⟨Y, hZ₀Y, hYZ, hYmin⟩
    exact ⟨Y, hZ₀Y, hYZ, hYmin.isVertexCover, fun a ha ↦ hYmin.satisfiesMurakamiUno a (hZ₀Y ha)⟩
  · rintro ⟨Y', hZ₀Y', hY'Z, hY'cov, hY'crit⟩
    have hfin' : (Y' \ Z₀).Finite := hfin.subset (Set.sdiff_subset_sdiff_left hY'Z)
    obtain ⟨Y, hZ₀Y, hYY', hYmin⟩ :=
      exists_isMinimalVertexCover_between_of_critEdges_nonempty hY'cov hZ₀Y' hfin' hY'crit
    exact ⟨Y, hZ₀Y, hYY'.trans hY'Z, hYmin⟩

/-- The two-vertex hypergraph on `Fin 2` with vertex set `Set.univ` and hyperedges `{{0, 1}, {1}}`,
witnessing that `H.SatisfiesMurakamiUno Z₀` together with `H.IsVertexCover Z` and `Z₀ ⊆ Z` does not
suffice to guarantee an inclusion-minimal vertex cover in `[Z₀, Z]`. -/
def claimFourCounterexampleHypergraph : Hypergraph (Fin 2) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {1}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- The vertex set of `claimFourCounterexampleHypergraph` is `Set.univ`. -/
@[simp]
theorem claimFourCounterexampleHypergraph_vertexSet :
    V(claimFourCounterexampleHypergraph) = Set.univ := rfl

/-- The hyperedge set of `claimFourCounterexampleHypergraph` is `{{0, 1}, {1}}`. -/
@[simp]
theorem claimFourCounterexampleHypergraph_edgeSet :
    E(claimFourCounterexampleHypergraph) = {{0, 1}, {1}} := rfl

private lemma isVertexCover_claimFourCounterexampleHypergraph_iff (T : Set (Fin 2)) :
    claimFourCounterexampleHypergraph.IsVertexCover T ↔ (1 : Fin 2) ∈ T := by
  simp only [isVertexCover_iff, claimFourCounterexampleHypergraph_edgeSet, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Set.Nonempty, Set.mem_inter_iff]
  constructor
  · rintro ⟨-, x, rfl, hxT⟩
    exact hxT
  · intro h1
    exact ⟨⟨1, Or.inr rfl, h1⟩, ⟨1, rfl, h1⟩⟩

/-- In `claimFourCounterexampleHypergraph`, `{0}` satisfies the Murakami–Uno minimality condition
via the hyperedge `{0, 1}`. -/
theorem claimFourCounterexampleHypergraph_satisfiesMurakamiUno_zero :
    claimFourCounterexampleHypergraph.SatisfiesMurakamiUno {0} := by
  rw [satisfiesMurakamiUno_iff]
  intro v hv
  rw [Set.mem_singleton_iff.mp hv]
  refine ⟨{0, 1}, Or.inl rfl, ?_⟩
  ext x
  fin_cases x <;> simp

/-- In `claimFourCounterexampleHypergraph`, `{0, 1}` is a vertex cover. -/
theorem claimFourCounterexampleHypergraph_isVertexCover_univ :
    claimFourCounterexampleHypergraph.IsVertexCover {0, 1} :=
  (isVertexCover_claimFourCounterexampleHypergraph_iff {0, 1}).mpr (by simp)

/-- The unique inclusion-minimal vertex cover of `claimFourCounterexampleHypergraph` is `{1}`. -/
theorem claimFourCounterexampleHypergraph_isMinimalVertexCover_iff (T : Set (Fin 2)) :
    claimFourCounterexampleHypergraph.IsMinimalVertexCover T ↔ T = {1} := by
  simp only [isMinimalVertexCover_iff, isVertexCover_claimFourCounterexampleHypergraph_iff]
  constructor
  · rintro ⟨h1, hmin⟩
    exact hmin (Set.mem_singleton 1) (Set.singleton_subset_iff.mpr h1)
  · rintro rfl
    exact ⟨Set.mem_singleton 1, fun X h1 hsub ↦
      Set.Subset.antisymm (Set.singleton_subset_iff.mpr h1) hsub⟩

/-- **Sharpness counterexample for interval minimal transversals.** Although `{0}` satisfies the
Murakami–Uno condition and `{0, 1}` is a vertex cover containing `{0}`, no inclusion-minimal vertex
cover of `claimFourCounterexampleHypergraph` lies between `{0}` and `{0, 1}`. -/
theorem claimFourCounterexampleHypergraph_not_exists_minimal_between :
    ¬ ∃ Y, ({0} : Set (Fin 2)) ⊆ Y ∧ Y ⊆ {0, 1} ∧
      claimFourCounterexampleHypergraph.IsMinimalVertexCover Y := by
  rintro ⟨Y, h0Y, -, hYmin⟩
  rw [claimFourCounterexampleHypergraph_isMinimalVertexCover_iff] at hYmin
  have h01 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hYmin ▸ h0Y (Set.mem_singleton 0)
  simp at h01

end RelativeShrinking

section FinsetFamilies

variable {V : Type*} [Fintype V]

/-- The `Finset` of all vertex covers (`HS`) of `H` on a finite ground type `V`. -/
noncomputable def vertexCoversFinset (H : Hypergraph V) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun T ↦ H.IsVertexCover (T : Set V)) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Hypergraph.vertexCoversFinset`. -/
lemma vertexCoversFinset_def (H : Hypergraph V) :
    H.vertexCoversFinset =
      @Finset.filter (Finset V) (fun T ↦ H.IsVertexCover (T : Set V))
        (Classical.decPred _) Finset.univ := rfl

/-- Membership in `H.vertexCoversFinset` is equivalent to `H.IsVertexCover (T : Set V)`. -/
@[simp, grind =]
theorem mem_vertexCoversFinset_iff {H : Hypergraph V} {T : Finset V} :
    T ∈ H.vertexCoversFinset ↔ H.IsVertexCover (T : Set V) := by
  simp [vertexCoversFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- The `Finset` of all inclusion-minimal vertex covers (`MHS`) of `H` on a finite ground type `V`.
-/
noncomputable def minimalVertexCoversFinset (H : Hypergraph V) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun T ↦ H.IsMinimalVertexCover (T : Set V))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Hypergraph.minimalVertexCoversFinset`. -/
lemma minimalVertexCoversFinset_def (H : Hypergraph V) :
    H.minimalVertexCoversFinset =
      @Finset.filter (Finset V) (fun T ↦ H.IsMinimalVertexCover (T : Set V))
        (Classical.decPred _) Finset.univ := rfl

/-- Membership in `H.minimalVertexCoversFinset` is equivalent to
`H.IsMinimalVertexCover (T : Set V)`. -/
@[simp, grind =]
theorem mem_minimalVertexCoversFinset_iff {H : Hypergraph V} {T : Finset V} :
    T ∈ H.minimalVertexCoversFinset ↔ H.IsMinimalVertexCover (T : Set V) := by
  simp [minimalVertexCoversFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- The `Finset` of all minimum-cardinality vertex covers (`MCHS`) of `H` on a finite ground type
`V`. -/
noncomputable def minCardVertexCoversFinset (H : Hypergraph V) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun T ↦ H.IsMinCardVertexCover (T : Set V))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Hypergraph.minCardVertexCoversFinset`. -/
lemma minCardVertexCoversFinset_def (H : Hypergraph V) :
    H.minCardVertexCoversFinset =
      @Finset.filter (Finset V) (fun T ↦ H.IsMinCardVertexCover (T : Set V))
        (Classical.decPred _) Finset.univ := rfl

/-- Membership in `H.minCardVertexCoversFinset` is equivalent to
`H.IsMinCardVertexCover (T : Set V)`. -/
@[simp, grind =]
theorem mem_minCardVertexCoversFinset_iff {H : Hypergraph V} {T : Finset V} :
    T ∈ H.minCardVertexCoversFinset ↔ H.IsMinCardVertexCover (T : Set V) := by
  simp [minCardVertexCoversFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- The `Finset` of all subsets satisfying the Murakami–Uno minimality condition in `H` on a finite
ground type `V`. -/
noncomputable def murakamiUnoFinset (H : Hypergraph V) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun T ↦ H.SatisfiesMurakamiUno (T : Set V))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Hypergraph.murakamiUnoFinset`. -/
lemma murakamiUnoFinset_def (H : Hypergraph V) :
    H.murakamiUnoFinset =
      @Finset.filter (Finset V) (fun T ↦ H.SatisfiesMurakamiUno (T : Set V))
        (Classical.decPred _) Finset.univ := rfl

/-- Membership in `H.murakamiUnoFinset` is equivalent to `H.SatisfiesMurakamiUno (T : Set V)`. -/
@[simp, grind =]
theorem mem_murakamiUnoFinset_iff {H : Hypergraph V} {T : Finset V} :
    T ∈ H.murakamiUnoFinset ↔ H.SatisfiesMurakamiUno (T : Set V) := by
  simp [murakamiUnoFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- On a finite ground type `V`, the inclusion-minimal vertex covers of `H` are the intersection of
its vertex covers and its Murakami–Uno sets. -/
theorem minimalVertexCoversFinset_eq_inter [DecidableEq V] (H : Hypergraph V) :
    H.minimalVertexCoversFinset = H.vertexCoversFinset ∩ H.murakamiUnoFinset := by
  ext T
  simp [isMinimalVertexCover_iff_isVertexCover_and_satisfiesMurakamiUno]

/-- On a finite ground type `V`, `H.minCardVertexCoversFinset ⊆ H.minimalVertexCoversFinset`
(`MCHS ⊆ MHS`). -/
theorem minCardVertexCoversFinset_subset_minimalVertexCoversFinset (H : Hypergraph V) :
    H.minCardVertexCoversFinset ⊆ H.minimalVertexCoversFinset := by
  intro T hT
  exact mem_minimalVertexCoversFinset_iff.mpr
    (mem_minCardVertexCoversFinset_iff.mp hT).isMinimalVertexCover_of_finite

/-- On a finite ground type `V`, `H.minimalVertexCoversFinset ⊆ H.vertexCoversFinset`
(`MHS ⊆ HS`). -/
theorem minimalVertexCoversFinset_subset_vertexCoversFinset (H : Hypergraph V) :
    H.minimalVertexCoversFinset ⊆ H.vertexCoversFinset := by
  intro T hT
  exact mem_vertexCoversFinset_iff.mpr (mem_minimalVertexCoversFinset_iff.mp hT).isVertexCover

/-- On a finite ground type `V`, every vertex cover `T ∈ H.vertexCoversFinset` contains an
inclusion-minimal vertex cover `T' ∈ H.minimalVertexCoversFinset`. -/
theorem exists_minimalVertexCoversFinset_subset_of_mem_vertexCoversFinset {H : Hypergraph V}
    {T : Finset V} (hT : T ∈ H.vertexCoversFinset) :
    ∃ T' ∈ H.minimalVertexCoversFinset, T' ⊆ T := by
  have hcov : H.IsVertexCover (T : Set V) := mem_vertexCoversFinset_iff.mp hT
  obtain ⟨S, hSsub, hSmin⟩ := hcov.exists_isMinimalVertexCover_subset (Set.toFinite _)
  let T' : Finset V := (Set.toFinite S).toFinset
  have hT'_coe : (T' : Set V) = S := Set.Finite.coe_toFinset _
  refine ⟨T', mem_minimalVertexCoversFinset_iff.mpr (hT'_coe.symm ▸ hSmin), ?_⟩
  exact Finset.coe_subset.mp (hT'_coe.symm ▸ hSsub.trans Set.inter_subset_left)

/-- On a finite ground type `V`, `H.minimalVertexCoversFinset` is nonempty if and only if `H` has
nonempty hyperedges. -/
theorem minimalVertexCoversFinset_nonempty_iff_hasNonemptyEdges (H : Hypergraph V) :
    H.minimalVertexCoversFinset.Nonempty ↔ H.HasNonemptyEdges := by
  constructor
  · rintro ⟨T, hT⟩
    exact (H.exists_isVertexCover_iff_hasNonemptyEdges).mp
      ⟨T, (mem_minimalVertexCoversFinset_iff.mp hT).isVertexCover⟩
  · intro hne
    have huniv : (Finset.univ : Finset V) ∈ H.vertexCoversFinset := by
      rw [mem_vertexCoversFinset_iff, Finset.coe_univ]
      exact (H.isVertexCover_vertexSet_iff_hasNonemptyEdges.mpr hne).mono (Set.subset_univ _)
    obtain ⟨T', hT', -⟩ := exists_minimalVertexCoversFinset_subset_of_mem_vertexCoversFinset huniv
    exact ⟨T', hT'⟩

end FinsetFamilies

section SeparationWitnesses

/-- **Minimum-cardinality vertex covers of `starHypergraphFinThree`.** A subset `T : Set (Fin 3)`
is a minimum-cardinality vertex cover of `starHypergraphFinThree` if and only if `T = {0}`. -/
theorem isMinCardVertexCover_starHypergraphFinThree_iff (T : Set (Fin 3)) :
    starHypergraphFinThree.IsMinCardVertexCover T ↔ T = {0} := by
  rw [isMinCardVertexCover_iff, vertexCoverNum_starHypergraphFinThree]
  exact isVertexCover_and_encard_eq_one_starHypergraphFinThree_iff T

/-- **Strict separation between `IsMinCardVertexCover` and `IsMinimalVertexCover`.** On
`starHypergraphFinThree`, `{1, 2}` is an inclusion-minimal vertex cover that is not of minimum
cardinality. -/
theorem isMinimalVertexCover_and_not_isMinCardVertexCover_starHypergraphFinThree :
    starHypergraphFinThree.IsMinimalVertexCover {1, 2} ∧
      ¬ starHypergraphFinThree.IsMinCardVertexCover {1, 2} := by
  refine ⟨(isMinimalVertexCover_starHypergraphFinThree_iff {1, 2}).mpr (Or.inr rfl), ?_⟩
  rw [isMinCardVertexCover_starHypergraphFinThree_iff]
  intro h
  have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ (by simp : (1 : Fin 3) ∈ ({1, 2} : Set _))
  simp at h1

/-- **Strict `Finset` inclusion chain `MCHS ⊂ MHS ⊂ HS`.** On `starHypergraphFinThree`, both
inclusions in `minCardVertexCoversFinset ⊂ minimalVertexCoversFinset ⊂ vertexCoversFinset` are
strict. -/
theorem strict_transversal_chain_starHypergraphFinThree :
    starHypergraphFinThree.minCardVertexCoversFinset ⊂
        starHypergraphFinThree.minimalVertexCoversFinset ∧
      starHypergraphFinThree.minimalVertexCoversFinset ⊂
        starHypergraphFinThree.vertexCoversFinset := by
  refine ⟨Finset.ssubset_iff_subset_ne.mpr
      ⟨starHypergraphFinThree.minCardVertexCoversFinset_subset_minimalVertexCoversFinset, ?_⟩,
    Finset.ssubset_iff_subset_ne.mpr
      ⟨starHypergraphFinThree.minimalVertexCoversFinset_subset_vertexCoversFinset, ?_⟩⟩
  · intro heq
    have hmem : ({1, 2} : Finset (Fin 3)) ∈ starHypergraphFinThree.minimalVertexCoversFinset := by
      rw [mem_minimalVertexCoversFinset_iff]
      simpa using isMinimalVertexCover_and_not_isMinCardVertexCover_starHypergraphFinThree.1
    have hmin : ({1, 2} : Finset (Fin 3)) ∈ starHypergraphFinThree.minCardVertexCoversFinset :=
      heq ▸ hmem
    rw [mem_minCardVertexCoversFinset_iff] at hmin
    exact isMinimalVertexCover_and_not_isMinCardVertexCover_starHypergraphFinThree.2
      (by simpa using hmin)
  · intro heq
    have hmem : ({0, 1} : Finset (Fin 3)) ∈ starHypergraphFinThree.vertexCoversFinset := by
      rw [mem_vertexCoversFinset_iff]
      simpa using isVertexCover_and_not_isMinimalVertexCover_starHypergraphFinThree.1
    have hmin : ({0, 1} : Finset (Fin 3)) ∈ starHypergraphFinThree.minimalVertexCoversFinset :=
      heq ▸ hmem
    rw [mem_minimalVertexCoversFinset_iff] at hmin
    exact isVertexCover_and_not_isMinimalVertexCover_starHypergraphFinThree.2 (by simpa using hmin)

end SeparationWitnesses

end Hypergraph
