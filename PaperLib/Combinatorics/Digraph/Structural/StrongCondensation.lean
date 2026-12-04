module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle

/-!
# Induced Subdigraphs, Strong Condensation, Topological Sort, and Gallai–Hasse–Roy–Vitaver

This module develops structural foundations for directed graphs (`Digraph V`, permitting self-loops
unless excluded explicitly) on arbitrary universe-polymorphic and finite vertex types, extending
`PaperLib.Combinatorics.Digraph.{Basic,Acyclic,Components,Connectivity,DirectedPathCycle}`:

1. **Induced subdigraphs and reachability preservation**:
   lifting reflexive-transitive and positive-length reachability from `D.induce S` to `D`,
   exact reachability coincidence on out-closed and reachability-convex vertex sets, isomorphism
   transport of induced subdigraphs, and induced strong-connectivity characterizations.
2. **Mutual-reachability setoid and strongly connected condensation DAG**:
   the mutual-reachability equivalence relation `Digraph.Structural.mutualReachSetoid D`, quotient
   vertex type `Digraph.Structural.CondensationVert D`, quotient projection `condensationMk`,
   canonical bijection `condensationVertEquivSCC` with `Digraph.SCC`, strongly connected fibers
   `condensationFiber`, condensation digraph `Digraph.Structural.condensationDigraph D` with
   explicit digraph isomorphism to `Digraph.condensation`, proved acyclicity, converse duality,
   characterization of strong connectivity via subsingleton condensation, and source/sink SCC
   existence on finite nonempty digraphs.
3. **Topological orderings and finite topological sort**:
   strictly arc-increasing linear orders `Digraph.Structural.IsTopologicalOrder`, universal
   equivalence `Digraph.Structural.exists_topologicalOrder_iff`, finite bijective numbering
   `exists_topologicalOrder_fin_iff`, finite loopless topological vertex-list characterization
   `exists_topologicalList_iff`, and existence of topological orders and vertex lists on every
   condensation digraph.
4. **Gallai–Hasse–Roy–Vitaver chromatic-vs-longest-dipath theorem**:
   explicit correspondence between vertex-list simple directed paths (`Digraph.IsDirectedPath`)
   and simple arrow walks (`TauCeti.ArrowWalk.IsPath`), upper colorability and chromatic-number
   bounds (`gallai_hasse_roy_vitaver_colorable`, `gallai_hasse_roy_vitaver_chromaticNumber`),
   full colorability characterization (`gallai_hasse_roy_vitaver_iff`), and existence of a
   directed path on at least `G.chromaticNumber` vertices in every finite orientation.
5. **Non-vacuity and separating witnesses**:
   explicit four-vertex non-acyclic, non-strong digraph with nontrivial two-component condensation,
   one-vertex looped counterexample demonstrating sharpness of looplessness in topological list
   sorting, and tight `Fin 3` Gallai–Hasse–Roy–Vitaver witness on `K₃`.

## Main declarations

- `Digraph.Structural.induce_reflTransGen_imp`, `Digraph.Structural.induce_transGen_imp`,
  `Digraph.Structural.isClosedOut_induce_reflTransGen_iff`,
  `Digraph.Structural.isOrderConvex_induce_reflTransGen_iff`,
  `Digraph.Structural.induceIsoOfEquiv`
- `Digraph.Structural.mutualReachSetoid`, `Digraph.Structural.CondensationVert`,
  `Digraph.Structural.condensationMk`, `Digraph.Structural.condensationVertEquivSCC`,
  `Digraph.Structural.condensationFiber`, `Digraph.Structural.condensationDigraph`,
  `Digraph.Structural.condensationDigraphIsoCondensation`,
  `Digraph.Structural.condensationDigraph_isAcyclic`,
  `Digraph.Structural.exists_source_condensationVert`,
  `Digraph.Structural.exists_sink_condensationVert`
- `Digraph.Structural.IsTopologicalOrder`, `Digraph.Structural.exists_topologicalOrder_iff`,
  `Digraph.Structural.exists_topologicalOrder_fin_iff`,
  `Digraph.Structural.exists_topologicalList_iff`,
  `Digraph.Structural.exists_condensation_topologicalOrder`,
  `Digraph.Structural.exists_condensation_topologicalList`
- `Digraph.Structural.gallai_hasse_roy_vitaver_colorable`,
  `Digraph.Structural.gallai_hasse_roy_vitaver_iff`,
  `Digraph.Structural.gallai_hasse_roy_vitaver_chromaticNumber`,
  `Digraph.Structural.gallai_hasse_roy_vitaver_exists_longest_dipath`
- `Digraph.Structural.condensationWitnessFinFour`,
  `Digraph.Structural.loopedFinOne_topologicalList_not_isAcyclic`
-/

public section

open Function Relation

namespace Digraph.Structural

/-! ### 1. Induced Subdigraphs and Reachability Preservation -/

section InducedSubdigraphs
variable {V W : Type*}

/-- Reflexive-transitive reachability in an induced subdigraph `D.induce S` lifts directly to
reflexive-transitive reachability in `D`. -/
theorem induce_reflTransGen_imp {D : Digraph V} {S : Set V} {u v : S}
    (h : ReflTransGen (D.induce S).Adj u v) : ReflTransGen D.Adj u.1 v.1 := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail (induce_adj.mp hxy)

/-- Positive-length reachability in an induced subdigraph `D.induce S` lifts directly to
positive-length reachability in `D`. -/
theorem induce_transGen_imp {D : Digraph V} {S : Set V} {u v : S}
    (h : TransGen (D.induce S).Adj u v) : TransGen D.Adj u.1 v.1 := by
  induction h with
  | single hxy => exact .single (induce_adj.mp hxy)
  | tail _ hxy ih => exact ih.tail (induce_adj.mp hxy)

/-- On an out-closed vertex subset `S` (no arc leaves `S`), directed reachability in `D.induce S`
coincides with directed reachability in `D`. -/
theorem isClosedOut_induce_reflTransGen_iff {D : Digraph V} {S : Set V}
    (hclosed : ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, D.Adj u v → v ∈ S) {u v : S} :
    ReflTransGen (D.induce S).Adj u v ↔ ReflTransGen D.Adj u.1 v.1 := by
  refine ⟨induce_reflTransGen_imp, fun huv ↦ ?_⟩
  have haux : ∀ {x : V}, ReflTransGen D.Adj u.1 x → (hx : x ∈ S) →
      ReflTransGen (D.induce S).Adj u ⟨x, hx⟩ := by
    intro x hux
    induction hux with
    | refl => intro _; exact .refl
    | @tail y z huy hyz ih =>
      intro hz
      have hy : y ∈ S := by
        clear hz hyz ih
        induction huy with
        | refl => exact u.2
        | tail _ hstep ihy => exact hclosed ihy hstep
      exact (ih hy).tail (induce_adj.mpr hyz)
  exact haux huv v.2

/-- On a reachability-convex subset `S` (every intermediate vertex on any directed walk between two
vertices of `S` stays in `S`), directed reachability in `D.induce S` coincides with directed
reachability in `D`. -/
theorem isOrderConvex_induce_reflTransGen_iff {D : Digraph V} {S : Set V}
    (hconv : ∀ ⦃u v w : V⦄, u ∈ S → v ∈ S → ReflTransGen D.Adj u w →
      ReflTransGen D.Adj w v → w ∈ S) {u v : S} :
    ReflTransGen (D.induce S).Adj u v ↔ ReflTransGen D.Adj u.1 v.1 := by
  refine ⟨induce_reflTransGen_imp, fun huv ↦ ?_⟩
  have haux : ∀ {x : V}, ReflTransGen D.Adj u.1 x → ReflTransGen D.Adj x v.1 →
      (hx : x ∈ S) → ReflTransGen (D.induce S).Adj u ⟨x, hx⟩ := by
    intro x hux hxv
    induction hux with
    | refl => intro _; exact .refl
    | @tail y z huy hyz ih =>
      intro hz
      have hy : y ∈ S := hconv u.2 v.2 huy (ReflTransGen.head hyz hxv)
      exact (ih (ReflTransGen.head hyz hxv) hy).tail (induce_adj.mpr hyz)
  exact haux huv .refl v.2

/-- A digraph isomorphism `φ : D.Iso E` restricts to an isomorphism between the induced subdigraph
`D.induce S` and the induced subdigraph `E.induce (φ '' S)`. -/
noncomputable def induceIsoOfEquiv {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (S : Set V) :
    (D.induce S).Iso (E.induce (φ '' S)) where
  toEquiv := Equiv.Set.image φ S φ.injective
  map_rel_iff' := by
    intro u v
    simpa only [induce_adj, Equiv.Set.image_apply] using φ.map_rel_iff

/-- Evaluating `induceIsoOfEquiv` on a vertex `u : S` yields `φ u.1`. -/
@[simp] theorem induceIsoOfEquiv_apply_val {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (S : Set V) (u : S) : (induceIsoOfEquiv φ S u).1 = φ u.1 := by rfl

/-- Evaluating the inverse of `induceIsoOfEquiv` on a vertex `v : φ '' S` yields `φ.symm v.1`. -/
@[simp] theorem induceIsoOfEquiv_symm_apply_val {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (S : Set V) (v : ↑(φ '' S)) : ((induceIsoOfEquiv φ S).symm v).1 = φ.symm v.1 := by
  apply φ.injective
  rw [← induceIsoOfEquiv_apply_val φ S, RelIso.apply_symm_apply, RelIso.apply_symm_apply]

/-- An induced subdigraph `D.induce S` is strongly connected if and only if every pair of vertices
in `S` is mutually reachable via walks inside `D.induce S`. -/
theorem induce_isStronglyConnected_iff {D : Digraph V} {S : Set V} :
    (D.induce S).IsStronglyConnected ↔ ∀ u v : S, ReflTransGen (D.induce S).Adj u v :=
  isStronglyConnected_iff_forall_reflTransGen

end InducedSubdigraphs

/-! ### 2. Strong-Connectivity Equivalence Relation and Condensation DAG -/

section StrongCondensation
variable {V : Type*}

/-- The mutual-reachability equivalence relation on the vertices of a digraph `D`: two vertices
`u, v : V` are equivalent if `u` reaches `v` and `v` reaches `u` along
`Relation.ReflTransGen D.Adj`. -/
def mutualReachSetoid (D : Digraph V) : Setoid V where
  r u v := ReflTransGen D.Adj u v ∧ ReflTransGen D.Adj v u
  iseqv :=
    { refl := fun _ ↦ ⟨.refl, .refl⟩
      symm := fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩
      trans := fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ ↦ ⟨h₁.trans h₃, h₄.trans h₂⟩ }

/-- Definitional unfolding of `mutualReachSetoid`. -/
lemma mutualReachSetoid_def (D : Digraph V) :
    (mutualReachSetoid D).r = fun u v ↦ ReflTransGen D.Adj u v ∧ ReflTransGen D.Adj v u := by rfl

/-- Two vertices are related by `mutualReachSetoid D` if and only if each reaches the other along
`D.Adj`. -/
@[simp] theorem mutualReachSetoid_r (D : Digraph V) (u v : V) :
    (mutualReachSetoid D).r u v ↔ ReflTransGen D.Adj u v ∧ ReflTransGen D.Adj v u := by rfl

/-- Reversing all arcs of a digraph preserves its mutual-reachability equivalence relation. -/
theorem mutualReachSetoid_reverse (D : Digraph V) :
    mutualReachSetoid D.reverse = mutualReachSetoid D := by
  ext u v
  simp only [mutualReachSetoid_r, reflTransGen_reverse_iff, and_comm]

/-- The vertex type of the strongly connected condensation of `D`, defined as the quotient of `V`
by `mutualReachSetoid D`. -/
@[expose] def CondensationVert (D : Digraph V) : Type _ := Quotient (mutualReachSetoid D)

/-- The canonical quotient projection sending a vertex `v : V` to its strongly connected
component in `CondensationVert D`. -/
def condensationMk (D : Digraph V) (v : V) : CondensationVert D :=
  Quotient.mk (mutualReachSetoid D) v

/-- Definitional unfolding of `condensationMk`. -/
lemma condensationMk_def (D : Digraph V) (v : V) :
    condensationMk D v = Quotient.mk (mutualReachSetoid D) v := by rfl

/-- Every condensation vertex is the image of some vertex in `V`. -/
theorem condensationMk_surjective (D : Digraph V) : Surjective (condensationMk D) :=
  Quotient.mk_surjective

/-- Two vertices map to the same condensation vertex if and only if they are mutually reachable in
`D`. -/
@[simp, grind =] theorem condensationMk_eq_iff {D : Digraph V} {u v : V} :
    condensationMk D u = condensationMk D v ↔
      ReflTransGen D.Adj u v ∧ ReflTransGen D.Adj v u := by
  exact Quotient.eq (r := mutualReachSetoid D)

/-- Induction principle on `CondensationVert D` reducing a property to representatives in `V`. -/
theorem condensationVert_ind {D : Digraph V} {p : CondensationVert D → Prop}
    (h : ∀ v : V, p (condensationMk D v)) (c : CondensationVert D) : p c :=
  Quotient.ind h c

/-- Finiteness of `V` transfers to `CondensationVert D`. -/
instance instFiniteCondensationVert [Finite V] {D : Digraph V} : Finite (CondensationVert D) :=
  Finite.of_surjective (condensationMk D) (condensationMk_surjective D)

/-- Nonemptiness of `V` transfers to `CondensationVert D`. -/
instance instNonemptyCondensationVert [Nonempty V] {D : Digraph V} :
    Nonempty (CondensationVert D) :=
  Nonempty.map (condensationMk D) ‹Nonempty V›

/-- Canonical bijection between `CondensationVert D` and the quiver-based strongly connected
component type `D.SCC`. -/
noncomputable def condensationVertEquivSCC (D : Digraph V) : CondensationVert D ≃ D.SCC where
  toFun := Quotient.lift D.toSCC fun _ _ h ↦ toSCC_eq_iff.mpr h
  invFun C := condensationMk D (D.toSCC_surjective C).choose
  left_inv c := by
    refine condensationVert_ind (p := fun c ↦
      condensationMk D (D.toSCC_surjective (Quotient.lift D.toSCC _ c)).choose = c) (fun v ↦ ?_) c
    change condensationMk D (D.toSCC_surjective (D.toSCC v)).choose = condensationMk D v
    have hv : D.toSCC (D.toSCC_surjective (D.toSCC v)).choose = D.toSCC v :=
      (D.toSCC_surjective (D.toSCC v)).choose_spec
    exact condensationMk_eq_iff.mpr (toSCC_eq_iff.mp hv)
  right_inv C := by
    change D.toSCC (D.toSCC_surjective C).choose = C
    exact (D.toSCC_surjective C).choose_spec

/-- `condensationVertEquivSCC D` sends `condensationMk D v` to `D.toSCC v`. -/
@[simp, grind =] theorem condensationVertEquivSCC_mk (D : Digraph V) (v : V) :
    condensationVertEquivSCC D (condensationMk D v) = D.toSCC v := by rfl

/-- The inverse of `condensationVertEquivSCC D` sends `D.toSCC v` to `condensationMk D v`. -/
@[simp, grind =] theorem condensationVertEquivSCC_symm_toSCC (D : Digraph V) (v : V) :
    (condensationVertEquivSCC D).symm (D.toSCC v) = condensationMk D v :=
  (condensationVertEquivSCC D).injective (by simp)

/-- The vertex fiber (strongly connected component subset) of a condensation vertex
`c : CondensationVert D`. -/
def condensationFiber (D : Digraph V) (c : CondensationVert D) : Set V :=
  {v : V | condensationMk D v = c}

/-- Definitional unfolding of `condensationFiber`. -/
lemma condensationFiber_def (D : Digraph V) (c : CondensationVert D) :
    condensationFiber D c = {v : V | condensationMk D v = c} := by rfl

/-- Membership in `condensationFiber D c` means projecting to `c`. -/
@[simp, grind =] theorem mem_condensationFiber {D : Digraph V} {c : CondensationVert D} {v : V} :
    v ∈ condensationFiber D c ↔ condensationMk D v = c := by rfl

/-- Every vertex belongs to the fiber of its own condensation class. -/
theorem mem_condensationFiber_self (D : Digraph V) (v : V) :
    v ∈ condensationFiber D (condensationMk D v) := by
  rw [mem_condensationFiber]

/-- Every condensation fiber is nonempty. -/
theorem condensationFiber_nonempty (D : Digraph V) (c : CondensationVert D) :
    (condensationFiber D c).Nonempty :=
  condensationMk_surjective D c

/-- Distinct condensation vertices have disjoint vertex fibers. -/
theorem condensationFiber_pairwise_disjoint (D : Digraph V) :
    Pairwise fun c₁ c₂ : CondensationVert D ↦
      Disjoint (condensationFiber D c₁) (condensationFiber D c₂) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- The condensation fibers partition `Set.univ`. -/
theorem iUnion_condensationFiber (D : Digraph V) :
    (⋃ c : CondensationVert D, condensationFiber D c) = Set.univ := by
  ext v
  simp only [Set.mem_iUnion, mem_condensationFiber, Set.mem_univ, iff_true]
  exact ⟨condensationMk D v, rfl⟩

/-- Every condensation fiber is reachability-convex in `D`. -/
theorem condensationFiber_orderConvex (D : Digraph V) (c : CondensationVert D) {u v w : V}
    (hu : u ∈ condensationFiber D c) (hv : v ∈ condensationFiber D c)
    (huw : ReflTransGen D.Adj u w) (hwv : ReflTransGen D.Adj w v) :
    w ∈ condensationFiber D c := by
  rw [mem_condensationFiber] at hu hv ⊢
  have hvu : ReflTransGen D.Adj v u := (condensationMk_eq_iff.mp (hv.trans hu.symm)).1
  have hwu : ReflTransGen D.Adj w u := hwv.trans hvu
  exact (condensationMk_eq_iff.mpr ⟨hwu, huw⟩).trans hu

/-- The subdigraph induced on any condensation fiber is strongly connected. -/
theorem isStronglyConnected_induce_condensationFiber (D : Digraph V) (c : CondensationVert D) :
    (D.induce (condensationFiber D c)).IsStronglyConnected := by
  intro u v
  rw [isOrderConvex_induce_reflTransGen_iff (fun _ _ _ hu hv huw hwv ↦
    condensationFiber_orderConvex D c hu hv huw hwv)]
  have hu : condensationMk D u.1 = c := mem_condensationFiber.mp u.2
  have hv : condensationMk D v.1 = c := mem_condensationFiber.mp v.2
  exact (condensationMk_eq_iff.mp (hu.trans hv.symm)).1

/-- The condensation digraph of `D` on `CondensationVert D`: there is an arc `c₁ → c₂` iff
`c₁ ≠ c₂` and some arc of `D` runs from the fiber of `c₁` to the fiber of `c₂`. -/
def condensationDigraph (D : Digraph V) : Digraph (CondensationVert D) where
  Adj c₁ c₂ :=
    c₁ ≠ c₂ ∧ ∃ u v : V, condensationMk D u = c₁ ∧ condensationMk D v = c₂ ∧ D.Adj u v

/-- Definitional unfolding of `condensationDigraph`. -/
lemma condensationDigraph_def (D : Digraph V) :
    condensationDigraph D =
      ⟨fun c₁ c₂ ↦
        c₁ ≠ c₂ ∧ ∃ u v : V, condensationMk D u = c₁ ∧ condensationMk D v = c₂ ∧ D.Adj u v⟩ := by
  rfl

/-- Adjacency characterization for `condensationDigraph D`. -/
@[simp, grind =] theorem condensationDigraph_adj (D : Digraph V) (c₁ c₂ : CondensationVert D) :
    (condensationDigraph D).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ u v : V, condensationMk D u = c₁ ∧ condensationMk D v = c₂ ∧ D.Adj u v := by rfl

/-- Any arc `(u, v)` between distinct strongly connected components yields an arc in
`condensationDigraph D`. -/
theorem condensationDigraph_adj_of_adj_ne {D : Digraph V} {u v : V} (huv : D.Adj u v)
    (hne : condensationMk D u ≠ condensationMk D v) :
    (condensationDigraph D).Adj (condensationMk D u) (condensationMk D v) :=
  (condensationDigraph_adj D _ _).mpr ⟨hne, u, v, rfl, rfl, huv⟩

/-- The condensation digraph of any digraph is loopless. -/
theorem condensationDigraph_isLoopless (D : Digraph V) : (condensationDigraph D).IsLoopless :=
  fun _ h ↦ ((condensationDigraph_adj D _ _).mp h).1 rfl

/-- Explicit digraph isomorphism between `condensationDigraph D` and `D.condensation`. -/
noncomputable def condensationDigraphIsoCondensation (D : Digraph V) :
    (condensationDigraph D).Iso D.condensation where
  toEquiv := condensationVertEquivSCC D
  map_rel_iff' := by
    intro c₁ c₂
    rw [condensation_adj, condensationDigraph_adj]
    have hneq : condensationVertEquivSCC D c₁ ≠ condensationVertEquivSCC D c₂ ↔ c₁ ≠ c₂ :=
      (condensationVertEquivSCC D).injective.ne_iff
    refine and_congr hneq (exists₂_congr fun u v ↦ ?_)
    have hu : D.toSCC u = condensationVertEquivSCC D c₁ ↔ condensationMk D u = c₁ := by
      rw [← condensationVertEquivSCC_mk D u, Equiv.apply_eq_iff_eq]
    have hv : D.toSCC v = condensationVertEquivSCC D c₂ ↔ condensationMk D v = c₂ := by
      rw [← condensationVertEquivSCC_mk D v, Equiv.apply_eq_iff_eq]
    change (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u =
        condensationVertEquivSCC D c₁ ∧
      @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v =
        condensationVertEquivSCC D c₂ ∧ D.Adj u v) ↔
      (condensationMk D u = c₁ ∧ condensationMk D v = c₂ ∧ D.Adj u v)
    rw [← toSCC_def D u, ← toSCC_def D v, hu, hv]

/-- `condensationDigraphIsoCondensation D` maps `condensationMk D u` to `D.toSCC u`. -/
@[simp] theorem condensationDigraphIsoCondensation_mk (D : Digraph V) (u : V) :
    condensationDigraphIsoCondensation D (condensationMk D u) = D.toSCC u :=
  condensationVertEquivSCC_mk D u

/-- The inverse of `condensationDigraphIsoCondensation D` maps `D.toSCC u` to
`condensationMk D u`. -/
@[simp] theorem condensationDigraphIsoCondensation_symm_toSCC (D : Digraph V) (u : V) :
    (condensationDigraphIsoCondensation D).symm (D.toSCC u) = condensationMk D u := by
  rw [← condensationDigraphIsoCondensation_mk D u, RelIso.symm_apply_apply]

/-- The condensation digraph `condensationDigraph D` of any digraph `D` on an arbitrary vertex
type `V` is acyclic. -/
theorem condensationDigraph_isAcyclic (D : Digraph V) : (condensationDigraph D).IsAcyclic :=
  (condensationDigraphIsoCondensation D).isAcyclic_iff.mpr (isAcyclic_condensation D)

/-- The condensation digraph of any digraph is oriented (asymmetric). -/
theorem condensationDigraph_isOriented (D : Digraph V) : (condensationDigraph D).IsOriented :=
  (condensationDigraph_isAcyclic D).isOriented

/-- Reachability in `condensationDigraph D` between component classes coincides with directed
reachability in `D`. -/
theorem condensationDigraph_reflTransGen_iff {D : Digraph V} {u v : V} :
    ReflTransGen (condensationDigraph D).Adj (condensationMk D u) (condensationMk D v) ↔
      ReflTransGen D.Adj u v := by
  constructor
  · intro h
    let φ := condensationDigraphIsoCondensation D
    have hmap : ∀ {c₁ c₂ : CondensationVert D},
        ReflTransGen (condensationDigraph D).Adj c₁ c₂ →
          ReflTransGen D.condensation.Adj (φ c₁) (φ c₂) := by
      intro c₁ c₂ hrc
      induction hrc with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail (φ.map_rel_iff.mpr hstep)
    have h' : ReflTransGen D.condensation.Adj (D.toSCC u) (D.toSCC v) := by
      simpa only [φ, condensationDigraphIsoCondensation_mk] using hmap h
    exact toSCC_le_iff.mp (reflTransGen_condensation_iff_le.mp h')
  · intro huv
    induction huv with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      by_cases hEq : condensationMk D x = condensationMk D y
      · exact hEq ▸ ih
      · exact ih.tail (condensationDigraph_adj_of_adj_ne hxy hEq)

/-- Reversing all arcs of `D` corresponds to reversing the condensation digraph. -/
def condensationDigraphReverseIso (D : Digraph V) :
    (condensationDigraph D.reverse).Iso (condensationDigraph D).reverse where
  toEquiv :=
    { toFun := Quotient.lift (condensationMk D) fun _ _ h ↦
        condensationMk_eq_iff.mpr (by
          rw [← mutualReachSetoid_r, ← mutualReachSetoid_reverse D]; exact h)
      invFun := Quotient.lift (condensationMk D.reverse) fun _ _ h ↦
        condensationMk_eq_iff.mpr (by
          rw [← mutualReachSetoid_r, mutualReachSetoid_reverse D]; exact h)
      left_inv := Quotient.ind fun _ ↦ rfl
      right_inv := Quotient.ind fun _ ↦ rfl }
  map_rel_iff' := by
    intro c₁ c₂
    refine condensationVert_ind (p := fun c₁ ↦
      (condensationDigraph D).reverse.Adj
        (Quotient.lift (condensationMk D) _ c₁)
        (Quotient.lift (condensationMk D) _ c₂) ↔
      (condensationDigraph D.reverse).Adj c₁ c₂) (fun a ↦ ?_) c₁
    refine condensationVert_ind (p := fun c₂ ↦
      (condensationDigraph D).reverse.Adj
        (Quotient.lift (condensationMk D) _ (condensationMk D.reverse a))
        (Quotient.lift (condensationMk D) _ c₂) ↔
      (condensationDigraph D.reverse).Adj (condensationMk D.reverse a) c₂) (fun b ↦ ?_) c₂
    change (condensationDigraph D).Adj (condensationMk D b) (condensationMk D a) ↔
      (condensationDigraph D.reverse).Adj (condensationMk D.reverse a)
        (condensationMk D.reverse b)
    rw [condensationDigraph_adj, condensationDigraph_adj]
    have hneq : condensationMk D b ≠ condensationMk D a ↔
        condensationMk D.reverse a ≠ condensationMk D.reverse b := by
      simp only [ne_eq, condensationMk_eq_iff, reflTransGen_reverse_iff, and_comm]
    refine and_congr hneq ⟨?_, ?_⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      refine ⟨v, u, ?_, ?_, huv⟩
      · simpa only [condensationMk_eq_iff, reflTransGen_reverse_iff, and_comm] using
          condensationMk_eq_iff.mp hv
      · simpa only [condensationMk_eq_iff, reflTransGen_reverse_iff, and_comm] using
          condensationMk_eq_iff.mp hu
    · rintro ⟨u, v, hu, hv, hvu⟩
      refine ⟨v, u, ?_, ?_, hvu⟩
      · simpa only [condensationMk_eq_iff, reflTransGen_reverse_iff, and_comm] using
          condensationMk_eq_iff.mp hv
      · simpa only [condensationMk_eq_iff, reflTransGen_reverse_iff, and_comm] using
          condensationMk_eq_iff.mp hu

/-- `condensationDigraphReverseIso D` maps `condensationMk D.reverse u` to
`condensationMk D u`. -/
@[simp] theorem condensationDigraphReverseIso_mk (D : Digraph V) (u : V) :
    condensationDigraphReverseIso D (condensationMk D.reverse u) = condensationMk D u := by
  rfl

/-- The inverse of `condensationDigraphReverseIso D` maps `condensationMk D u` to
`condensationMk D.reverse u`. -/
@[simp] theorem condensationDigraphReverseIso_symm_mk (D : Digraph V) (u : V) :
    (condensationDigraphReverseIso D).symm (condensationMk D u) = condensationMk D.reverse u := by
  rfl

/-- `CondensationVert D` is a subsingleton if and only if `D` is strongly connected. -/
theorem subsingleton_condensationVert_iff_isStronglyConnected (D : Digraph V) :
    Subsingleton (CondensationVert D) ↔ D.IsStronglyConnected := by
  rw [isStronglyConnected_iff_forall_reflTransGen]
  constructor
  · intro hsub u v
    exact (condensationMk_eq_iff.mp (hsub.elim (condensationMk D u) (condensationMk D v))).1
  · intro hstrong
    refine ⟨fun c₁ c₂ ↦ ?_⟩
    refine condensationVert_ind (p := fun c₁ ↦ c₁ = c₂) (fun u ↦ ?_) c₁
    refine condensationVert_ind (p := fun c₂ ↦ condensationMk D u = c₂) (fun v ↦ ?_) c₂
    exact condensationMk_eq_iff.mpr ⟨hstrong u v, hstrong v u⟩

/-- Characterization of source components in `condensationDigraph D`: no arc of `D` enters `c`
from outside `c`. -/
theorem isSource_condensationVert_iff {D : Digraph V} {c : CondensationVert D} :
    (condensationDigraph D).IsSource c ↔
      ∀ u v : V, condensationMk D v = c → D.Adj u v → condensationMk D u = c := by
  rw [isSource_iff]
  constructor
  · intro h u v hv huv
    by_contra hne
    exact h (condensationMk D u)
      ((condensationDigraph_adj D _ _).mpr ⟨hv ▸ hne, u, v, rfl, hv, huv⟩)
  · intro h c' hadj
    obtain ⟨hne, u, v, hu, hv, huv⟩ := (condensationDigraph_adj D _ _).mp hadj
    exact hne (hu.symm.trans (h u v hv huv))

/-- Characterization of sink components in `condensationDigraph D`: no arc of `D` leaves `c` to
outside `c`. -/
theorem isSink_condensationVert_iff {D : Digraph V} {c : CondensationVert D} :
    (condensationDigraph D).IsSink c ↔
      ∀ u v : V, condensationMk D u = c → D.Adj u v → condensationMk D v = c := by
  rw [isSink_iff]
  constructor
  · intro h u v hu huv
    by_contra hne
    have hne' : c ≠ condensationMk D v := fun heq ↦ hne heq.symm
    exact h (condensationMk D v)
      ((condensationDigraph_adj D _ _).mpr ⟨hne', u, v, hu, rfl, huv⟩)
  · intro h c' hadj
    obtain ⟨hne, u, v, hu, hv, huv⟩ := (condensationDigraph_adj D _ _).mp hadj
    exact hne ((h u v hu huv).symm.trans hv)

/-- Every finite nonempty digraph possesses at least one source strongly connected component. -/
theorem exists_source_condensationVert [Finite V] [Nonempty V] (D : Digraph V) :
    ∃ c : CondensationVert D, (condensationDigraph D).IsSource c :=
  (condensationDigraph_isAcyclic D).exists_isSource

/-- Every finite nonempty digraph possesses at least one sink strongly connected component. -/
theorem exists_sink_condensationVert [Finite V] [Nonempty V] (D : Digraph V) :
    ∃ c : CondensationVert D, (condensationDigraph D).IsSink c :=
  (condensationDigraph_isAcyclic D).exists_isSink

end StrongCondensation

/-! ### 3. Topological Orderings and Finite Topological Sort -/

section TopologicalSort
variable {V : Type*}

/-- A linear order `l` on `V` is a topological order of a digraph `D` if every directed arc
`(u, v)` of `D` satisfies `u < v` under `l`. -/
def IsTopologicalOrder (D : Digraph V) (l : LinearOrder V) : Prop :=
  ∀ ⦃u v : V⦄, D.Adj u v → @LT.lt V l.toLT u v

/-- Definitional unfolding of `IsTopologicalOrder`. -/
lemma isTopologicalOrder_def (D : Digraph V) (l : LinearOrder V) :
    IsTopologicalOrder D l = ∀ ⦃u v : V⦄, D.Adj u v → @LT.lt V l.toLT u v := by rfl

/-- Characterization of `IsTopologicalOrder`. -/
@[simp, grind =] theorem isTopologicalOrder_iff {D : Digraph V} {l : LinearOrder V} :
    IsTopologicalOrder D l ↔ ∀ ⦃u v : V⦄, D.Adj u v → @LT.lt V l.toLT u v := by rfl

/-- **Topological-order characterization of acyclicity**: a digraph `D` on an arbitrary vertex
type `V` is acyclic if and only if it admits a linear order respecting all directed arcs. -/
theorem exists_topologicalOrder_iff {D : Digraph V} :
    D.IsAcyclic ↔ ∃ l : LinearOrder V, IsTopologicalOrder D l := by
  simpa only [isTopologicalOrder_iff] using isAcyclic_iff_exists_linearOrder (D := D)

/-- **Finite bijective topological numbering**: a finite digraph `D` is acyclic if and only if
there exists a bijection `σ : V ≃ Fin (Fintype.card V)` with `σ u < σ v` for every arc
`D.Adj u v`. -/
theorem exists_topologicalOrder_fin_iff [Fintype V] {D : Digraph V} :
    D.IsAcyclic ↔ ∃ σ : V ≃ Fin (Fintype.card V), ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v :=
  isAcyclic_iff_exists_equiv_fin

/-- **Finite topological sort via vertex lists**: a finite loopless digraph `D` is acyclic if and
only if its vertices admit a duplicate-free enumeration `L : List V` with no backward arcs
(`L.Pairwise (fun u v ↦ ¬ D.Adj v u)`). Looplessness is sharp because `Pairwise` only constrains
distinct list positions. -/
theorem exists_topologicalList_iff [Finite V] {D : Digraph V} (hloop : D.IsLoopless) :
    D.IsAcyclic ↔
      ∃ L : List V, L.Nodup ∧ (∀ v : V, v ∈ L) ∧ L.Pairwise (fun u v ↦ ¬ D.Adj v u) := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [exists_topologicalOrder_fin_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨List.ofFn σ.symm, ?_, ?_, ?_⟩
    · rw [List.nodup_ofFn]
      exact σ.symm.injective
    · intro v
      rw [List.mem_ofFn]
      exact ⟨σ v, σ.symm_apply_apply v⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij hba
      simp only [List.getElem_ofFn] at hba
      have hlt := hσ hba
      simp only [Equiv.apply_symm_apply] at hlt
      exact absurd hlt (not_lt_of_ge (le_of_lt hij))
  · rintro ⟨L, hnd, hmem, hpair⟩
    have hlen : L.length = Fintype.card V := by
      classical
      rw [← List.toFinset_card_of_nodup hnd]
      have huniv : L.toFinset = Finset.univ := by
        ext v; simp [hmem v]
      rw [huniv, Finset.card_univ]
    let eFin : Fin L.length ≃ V :=
      Equiv.ofBijective (fun i ↦ L[i.1])
        ⟨fun i j hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij),
         fun v ↦ let ⟨i, hi, hv⟩ := List.mem_iff_getElem.mp (hmem v); ⟨⟨i, hi⟩, hv⟩⟩
    let σ : V ≃ Fin (Fintype.card V) := eFin.symm.trans (finCongr hlen)
    refine ⟨σ, fun u v huv ↦ ?_⟩
    have hne : u ≠ v := hloop.ne_of_adj huv
    set i := eFin.symm u
    set j := eFin.symm v
    have hi : L[i.1] = u := eFin.apply_symm_apply u
    have hj : L[j.1] = v := eFin.apply_symm_apply v
    have hij_ne : i.1 ≠ j.1 := fun h ↦ by
      have heq : i = j := Fin.ext h
      exact hne (hi.symm.trans ((congrArg (fun k : Fin L.length ↦ L[k.1]) heq).trans hj))
    have hij_lt : i.1 < j.1 := by
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · exact hlt
      · exfalso
        have hno := (List.pairwise_iff_getElem.mp hpair) j.1 i.1 j.2 i.2 hgt
        exact hno (hi.symm ▸ hj.symm ▸ huv)
    simpa [σ, i, j] using hij_lt

/-- The condensation digraph of any digraph admits a topological linear order. -/
theorem exists_condensation_topologicalOrder (D : Digraph V) :
    ∃ l : LinearOrder (CondensationVert D), IsTopologicalOrder (condensationDigraph D) l :=
  exists_topologicalOrder_iff.mp (condensationDigraph_isAcyclic D)

/-- Every finite digraph admits a duplicate-free topological list ordering of its strongly connected
components with no backward inter-component arcs. -/
theorem exists_condensation_topologicalList [Finite V] (D : Digraph V) :
    ∃ L : List (CondensationVert D),
      L.Nodup ∧ (∀ c : CondensationVert D, c ∈ L) ∧
        L.Pairwise (fun c₁ c₂ ↦ ¬ (condensationDigraph D).Adj c₂ c₁) :=
  (exists_topologicalList_iff (condensationDigraph_isLoopless D)).mp
    (condensationDigraph_isAcyclic D)

end TopologicalSort

/-! ### 4. Gallai–Hasse–Roy–Vitaver Chromatic-vs-Longest-Dipath Bound -/

section GallaiHasseRoyVitaver
variable {V : Type*}

private lemma arrowWalk_vertices_getLast? {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : p.vertices.getLast? = some v := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction p with
  | nil => simp [TauCeti.ArrowWalk.vertices]
  | @cons x y q e _ =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.getLast?_append_of_ne_nil _
      (List.cons_ne_nil _ _)]
    simp

/-- Every simple `TauCeti.ArrowWalk` in `D` yields a vertex-list directed path
`D.IsDirectedPath p.vertices` with `p.vertices.length = p.length + 1`. -/
theorem arrowWalk_isPath_isDirectedPath {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) (hp : p.IsPath) :
    D.IsDirectedPath p.vertices ∧ p.vertices.length = p.length + 1 := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  have hlen : p.vertices.length = p.length + 1 := @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ _ _ p
  have hnd : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp
  have hne : p.vertices ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hlen
    omega
  have hchain : p.vertices.IsChain D.Adj := by
    induction p with
    | nil =>
      simp [TauCeti.ArrowWalk.vertices]
    | @cons x y q e ih =>
      have hq_nd : TauCeti.ArrowWalk.vertices q |>.Nodup := by
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append] at hnd
        exact (List.nodup_append.mp hnd).1
      have hq_path : TauCeti.ArrowWalk.IsPath q := (TauCeti.ArrowWalk.isPath_def q).mpr hq_nd
      have hq_len : (TauCeti.ArrowWalk.vertices q).length = TauCeti.ArrowWalk.length q + 1 :=
        @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ _ _ q
      have hq_ne : TauCeti.ArrowWalk.vertices q ≠ [] := by
        intro h; rw [h, List.length_nil] at hq_len; omega
      have hq_chain : (TauCeti.ArrowWalk.vertices q).IsChain D.Adj :=
        ih hq_path hq_len hq_nd hq_ne
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.isChain_append]
      refine ⟨hq_chain, List.isChain_singleton y, fun a ha b hb ↦ ?_⟩
      have hlast : (TauCeti.ArrowWalk.vertices q).getLast? = some x :=
        arrowWalk_vertices_getLast? q
      have ha' : a = x := by simpa [hlast] using ha.symm
      have hb' : b = y := by simpa using hb.symm
      rw [ha', hb']
      exact e.down
  exact ⟨⟨hne, hnd, hchain⟩, hlen⟩

/-- Every vertex-list directed path `P` in `D` arises from a simple `TauCeti.ArrowWalk` of arc
length `P.length - 1`. -/
theorem isDirectedPath_exists_arrowWalk_isPath {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) :
    ∃ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v),
      p.IsPath ∧ p.vertices = P ∧ p.length + 1 = P.length := by
  obtain ⟨hne, hnd, hchain⟩ := hP
  induction P using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton l y ih =>
    cases l with
    | nil =>
      refine ⟨y, y, .nil y, TauCeti.ArrowWalk.isPath_nil y, ?_, rfl⟩
      simp [TauCeti.ArrowWalk.vertices]
    | cons a t =>
      have hne' : a :: t ≠ [] := List.cons_ne_nil a t
      have hnd_pair := List.nodup_append.mp hnd
      have hnd' : (a :: t).Nodup := hnd_pair.1
      have hchain_pair := List.isChain_append.mp hchain
      have hchain' : (a :: t).IsChain D.Adj := hchain_pair.1
      obtain ⟨u, x, q, hq_path, hq_verts, hq_len⟩ := ih hne' hnd' hchain'
      have hx_last : (a :: t).getLast? = some x := by
        rw [← hq_verts]
        exact arrowWalk_vertices_getLast? q
      have hxy : D.Adj x y := hchain_pair.2.2 x (by simp [hx_last]) y (by simp)
      refine ⟨u, y, q.cons ⟨hxy⟩, ?_, ?_, ?_⟩
      · rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
          hq_verts]
        exact hnd
      · rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, hq_verts]
      · simp [hq_len]

/-- **Gallai–Hasse–Roy–Vitaver colorability bound**: if `G ≤ D.toSimpleGraphInclusive` and every
simple directed path `P : List V` in `D` has at most `k` vertices (`P.length ≤ k`), then `G` is
`k`-colorable. -/
theorem gallai_hasse_roy_vitaver_colorable {G : SimpleGraph V} {D : Digraph V} {k : ℕ}
    (hGD : G ≤ D.toSimpleGraphInclusive)
    (hlen : ∀ P : List V, D.IsDirectedPath P → P.length ≤ k) :
    G.Colorable k := by
  refine SimpleGraph.colorable_of_le_toSimpleGraphInclusive_of_forall_isPath_length_lt hGD ?_
  intro u v p hp
  obtain ⟨hP, hPlen⟩ := arrowWalk_isPath_isDirectedPath p hp
  have hle := hlen p.vertices hP
  omega

/-- **Gallai–Hasse–Roy–Vitaver characterization**: an arbitrary simple graph `G` is `k`-colorable
if and only if `G` admits an orientation in which every simple directed path has at most `k`
vertices. -/
theorem gallai_hasse_roy_vitaver_iff {G : SimpleGraph V} {k : ℕ} :
    G.Colorable k ↔
      ∃ D : Digraph V, D.IsOrientationOf G ∧ ∀ P : List V, D.IsDirectedPath P → P.length ≤ k := by
  rw [SimpleGraph.colorable_iff_exists_isOrientationOf_forall_isPath_length_lt]
  refine exists_congr fun D ↦ and_congr_right fun _ ↦ ⟨fun h P hP ↦ ?_, fun h u v p hp ↦ ?_⟩
  · obtain ⟨u, v, p, hp, _, hplen⟩ := isDirectedPath_exists_arrowWalk_isPath hP
    have := h u v p hp
    omega
  · obtain ⟨hP, hPlen⟩ := arrowWalk_isPath_isDirectedPath p hp
    have := h p.vertices hP
    omega

/-- **Gallai–Hasse–Roy–Vitaver chromatic-number bound**: if `G ≤ D.toSimpleGraphInclusive` and
every simple directed path in `D` has at most `k` vertices, then `G.chromaticNumber ≤ k`. -/
theorem gallai_hasse_roy_vitaver_chromaticNumber {G : SimpleGraph V} {D : Digraph V} {k : ℕ}
    (hGD : G ≤ D.toSimpleGraphInclusive)
    (hlen : ∀ P : List V, D.IsDirectedPath P → P.length ≤ k) :
    G.chromaticNumber ≤ k :=
  (gallai_hasse_roy_vitaver_colorable hGD hlen).chromaticNumber_le

/-- **Existence of a long directed path**: in any digraph `D` covering a finite nonempty simple
graph `G` (`G ≤ D.toSimpleGraphInclusive`), there exists a simple directed path `P` in `D` whose
vertex count is at least `G.chromaticNumber`. -/
theorem gallai_hasse_roy_vitaver_exists_longest_dipath [Finite V] [Nonempty V]
    {G : SimpleGraph V} {D : Digraph V} (hGD : G ≤ D.toSimpleGraphInclusive) :
    ∃ P : List V, D.IsDirectedPath P ∧ G.chromaticNumber ≤ P.length := by
  let _ : Fintype V := Fintype.ofFinite V
  have hcol : G.Colorable (Fintype.card V) := G.colorable_of_fintype
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcol.chromaticNumber_le
  set k : ℕ := G.chromaticNumber.toNat
  have hk_eq : (k : ℕ∞) = G.chromaticNumber := ENat.natCast_toNat hne_top
  have hk_pos : 0 < k := by
    by_contra hk0
    have hzero : G.chromaticNumber = 0 := by
      have : k = 0 := by omega
      rw [← hk_eq, this, Nat.cast_zero]
    have hc0 : G.Colorable 0 := SimpleGraph.chromaticNumber_le_iff_colorable.mp (by simp [hzero])
    exact not_isEmpty_of_nonempty V (G.colorable_zero_iff.mp hc0)
  by_contra hnone
  push Not at hnone
  have hbound : ∀ P : List V, D.IsDirectedPath P → P.length ≤ k - 1 := by
    intro P hP
    have hlt : (P.length : ℕ∞) < (k : ℕ∞) := hk_eq.symm ▸ hnone P hP
    have hlt_nat : P.length < k := Nat.cast_lt.mp hlt
    omega
  have hcol_prev : G.Colorable (k - 1) := gallai_hasse_roy_vitaver_colorable hGD hbound
  have hle : (k : ℕ∞) ≤ ((k - 1 : ℕ) : ℕ∞) := hk_eq.symm ▸ hcol_prev.chromaticNumber_le
  have hle_nat : k ≤ k - 1 := Nat.cast_le.mp hle
  omega

end GallaiHasseRoyVitaver

/-! ### 5. Non-Vacuity and Separating Witnesses -/

section Witnesses

/-- A four-vertex digraph with a directed 3-cycle `0 → 1 → 2 → 0` and an outgoing arc `2 → 3` to
a singleton sink vertex `3`. -/
def condensationWitnessFinFour : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3)

/-- Definitional unfolding of `condensationWitnessFinFour`. -/
lemma condensationWitnessFinFour_def :
    condensationWitnessFinFour =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3)⟩ := by
  rfl

/-- Adjacency characterization for `condensationWitnessFinFour`. -/
@[simp] theorem condensationWitnessFinFour_adj (u v : Fin 4) :
    condensationWitnessFinFour.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3) := by rfl

/-- `condensationWitnessFinFour` is neither acyclic nor strongly connected, while its condensation
digraph is nontrivial, acyclic, has `condensationMk _ 0` as a source (non-sink) SCC, and has
`condensationMk _ 3` as a sink (non-source) SCC. -/
theorem condensationWitnessFinFour_properties :
    ¬ condensationWitnessFinFour.IsAcyclic ∧
      ¬ condensationWitnessFinFour.IsStronglyConnected ∧
      (condensationDigraph condensationWitnessFinFour).IsAcyclic ∧
      (condensationDigraph condensationWitnessFinFour).IsSource
        (condensationMk condensationWitnessFinFour 0) ∧
      ¬ (condensationDigraph condensationWitnessFinFour).IsSink
        (condensationMk condensationWitnessFinFour 0) ∧
      (condensationDigraph condensationWitnessFinFour).IsSink
        (condensationMk condensationWitnessFinFour 3) ∧
      ¬ (condensationDigraph condensationWitnessFinFour).IsSource
        (condensationMk condensationWitnessFinFour 3) := by
  have h01 : condensationWitnessFinFour.Adj 0 1 := by simp
  have h12 : condensationWitnessFinFour.Adj 1 2 := by simp
  have h20 : condensationWitnessFinFour.Adj 2 0 := by simp
  have h23 : condensationWitnessFinFour.Adj 2 3 := by simp
  have hmk01 : condensationMk condensationWitnessFinFour 0 =
      condensationMk condensationWitnessFinFour 1 :=
    condensationMk_eq_iff.mpr ⟨.single h01, (ReflTransGen.single h12).tail h20⟩
  have hmk02 : condensationMk condensationWitnessFinFour 0 =
      condensationMk condensationWitnessFinFour 2 :=
    condensationMk_eq_iff.mpr ⟨(ReflTransGen.single h01).tail h12, .single h20⟩
  have h3_sink : ∀ w : Fin 4, ¬ condensationWitnessFinFour.Adj 3 w := by
    intro w hw; simp at hw
  have h3_only : ∀ w : Fin 4, ReflTransGen condensationWitnessFinFour.Adj 3 w → w = 3 := by
    intro w h3w
    exact (isSink_iff.mpr h3_sink).eq_of_reflTransGen h3w
  have hne03 : condensationMk condensationWitnessFinFour 0 ≠
      condensationMk condensationWitnessFinFour 3 := by
    intro heq
    have h30 := (condensationMk_eq_iff.mp heq).2
    have : (0 : Fin 4) = 3 := h3_only 0 h30
    omega
  have hadj03 : (condensationDigraph condensationWitnessFinFour).Adj
      (condensationMk condensationWitnessFinFour 0)
      (condensationMk condensationWitnessFinFour 3) :=
    (condensationDigraph_adj _ _ _).mpr ⟨hne03, 2, 3, hmk02.symm, rfl, h23⟩
  refine ⟨?_, ?_, condensationDigraph_isAcyclic _, ?_, ?_, ?_, ?_⟩
  · intro hacyc
    exact hacyc 0 (((TransGen.single h01).tail h12).tail h20)
  · intro hstrong
    have : (0 : Fin 4) = 3 := h3_only 0 (hstrong 3 0)
    omega
  · rw [isSource_condensationVert_iff]
    intro u v hv huv
    have hv3 : v ≠ 3 := fun hv3 ↦ hne03 (hv.symm.trans (congrArg _ hv3))
    rw [condensationWitnessFinFour_adj] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hmk01.symm
    · exact hmk02.symm
    · exact absurd rfl hv3
  · intro hsink
    exact (isSink_iff.mp hsink) _ hadj03
  · rw [isSink_condensationVert_iff]
    intro u v hu huv
    have hu3 : u = 3 := by
      have h3u := (condensationMk_eq_iff.mp hu.symm).1
      exact h3_only u h3u
    exact (h3_sink v (hu3 ▸ huv)).elim
  · intro hsrc
    exact (isSource_iff.mp hsrc) _ hadj03

/-- Sharpness witness for `exists_topologicalList_iff`: the complete looped digraph `⊤` on
`Fin 1` admits the duplicate-free covering list `[0]` satisfying `Pairwise (fun u v ↦ ¬ Adj v u)`
vacuously, yet is not acyclic because of the self-loop `(0, 0)`. -/
theorem loopedFinOne_topologicalList_not_isAcyclic :
    (∃ L : List (Fin 1), L.Nodup ∧ (∀ v : Fin 1, v ∈ L) ∧
      L.Pairwise (fun u v ↦ ¬ (⊤ : Digraph (Fin 1)).Adj v u)) ∧
      ¬ (⊤ : Digraph (Fin 1)).IsAcyclic := by
  refine ⟨⟨[0], List.nodup_singleton 0, fun v ↦ by fin_cases v; simp, List.pairwise_singleton _ _⟩,
    ?_⟩
  intro hacyc
  exact hacyc 0 (TransGen.single trivial)

/-- Tight Gallai–Hasse–Roy–Vitaver witness on `K₃` (`Fin 3`): the transitive orientation on `Fin 3`
contains the 3-vertex directed path `[0, 1, 2]` and admits no 4-vertex directed path, matching
`chromaticNumber (⊤ : SimpleGraph (Fin 3)) = 3`. -/
theorem gallai_hasse_roy_vitaver_witness_fin3 :
    let D : Digraph (Fin 3) := ⟨fun u v ↦ u < v⟩
    D.IsOrientationOf (⊤ : SimpleGraph (Fin 3)) ∧
      D.IsDirectedPath ([0, 1, 2] : List (Fin 3)) ∧
      ([0, 1, 2] : List (Fin 3)).length = 3 ∧
      (∀ P : List (Fin 3), D.IsDirectedPath P → P.length ≤ 3) ∧
      (⊤ : SimpleGraph (Fin 3)).chromaticNumber = 3 := by
  intro D
  have hD_or : D.IsOrientationOf (⊤ : SimpleGraph (Fin 3)) := by
    rw [isOrientationOf_iff_inf_reverse_and_sup_reverse]
    constructor
    · ext u v; simp only [inf_adj, reverse_adj, bot_adj, iff_false, not_and]
      exact fun h₁ h₂ ↦ lt_asymm h₁ h₂
    · ext u v; simp only [sup_adj, reverse_adj, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
      exact ⟨fun h ↦ h.elim ne_of_lt (fun h' ↦ (ne_of_lt h').symm), lt_or_gt_of_ne⟩
  have hP : D.IsDirectedPath ([0, 1, 2] : List (Fin 3)) := by
    refine ⟨by simp, by decide, ?_⟩
    simp [D]
  have hlen : ∀ P : List (Fin 3), D.IsDirectedPath P → P.length ≤ 3 := by
    intro P hP'
    simpa using hP'.nodup.length_le_card
  have hchi : (⊤ : SimpleGraph (Fin 3)).chromaticNumber = 3 := by
    simp
  exact ⟨hD_or, hP, rfl, hlen, hchi⟩

end Witnesses

end Digraph.Structural
