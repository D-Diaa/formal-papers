module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.LineGraphTree

/-!
# Maximal Clique Graphs and Iterated Clique Dynamics

This module develops maximal clique graphs $\kappa(G)$, universe-polymorphic iterated clique graphs
$\kappa^n(G)$, clique divergence and convergence, general embedding bounds for clique numbers and
locally finite vertex degrees, and concrete convergence witnesses:

1. **Maximal clique graph (`SimpleGraph.maximalCliqueGraph`)**: the simple graph whose vertices are
   nonempty inclusion-maximal cliques `{Q : Set V // Q.Nonempty ∧ Maximal G.IsClique Q}` and whose
   edges join distinct maximal cliques with nonempty intersection, together with
   `SimpleGraph.maximal_isClique_nonempty`, `SimpleGraph.IsClique.finite_of_locallyFinite`,
   `SimpleGraph.exists_ne_of_maximal_isClique_of_forall_not_isolated`,
   `SimpleGraph.two_le_ncard_of_maximal_isClique_of_finite`,
   `SimpleGraph.two_le_ncard_of_maximal_isClique_of_locallyFinite`, Zorn extension
   `SimpleGraph.exists_maximal_isClique_of_isClique` and
   `SimpleGraph.exists_nonempty_maximal_isClique_of_isClique`, the finite bridge
   `SimpleGraph.cliqueIntersectionGraphIsoMaximalCliqueGraph`, and functoriality
   `SimpleGraph.Iso.maximalCliqueGraph`.
2. **Iterated clique graphs (`SimpleGraph.iterCliquePair`, `SimpleGraph.iterCliqueVert`,
   `SimpleGraph.iterCliqueGraph`)**: universe-polymorphic iteration of `maximalCliqueGraph` at the
   same universe `u`, with `SimpleGraph.iterCliqueGraphZeroIso`,
   `SimpleGraph.iterCliqueGraphOneIso`, `SimpleGraph.iterCliqueGraphSuccIso`,
   `SimpleGraph.iterCliqueGraphAddIso`, and `SimpleGraph.Iso.iterCliqueGraph`.
3. **Clique divergence and convergence (`SimpleGraph.IsCliqueDivergent`,
   `SimpleGraph.IsCliqueConvergent`)**: pairwise non-isomorphism of all iterates $\kappa^n(G)$
   ($n \ge 1$) versus eventual periodicity, isomorphism invariance, periodicity criteria
   `SimpleGraph.isCliqueConvergent_of_iterCliqueGraph_iso` and
   `SimpleGraph.isCliqueConvergent_of_iterCliqueGraph_iso_self`, and invariance under $\kappa$
   (`SimpleGraph.isCliqueConvergent_maximalCliqueGraph_iff`).
4. **Embedding bounds for clique number and locally finite degree**: infinite-safe upper bounds
   `SimpleGraph.Embedding.cliqueFree`, `SimpleGraph.Embedding.cliqueNum_le_of_bddAbove`,
   `SimpleGraph.Embedding.cliqueNum_le_of_cliqueFree`, `SimpleGraph.Iso.cliqueNum_eq_of_iso`,
   `SimpleGraph.Embedding.finite_neighborSet`, `SimpleGraph.Embedding.locallyFinite`,
   `SimpleGraph.Embedding.ncard_neighborSet_le`, and `SimpleGraph.Embedding.degree_le`.
5. **Concrete convergence witnesses**: `SimpleGraph.botMaximalCliqueGraphIsoSelf`,
   `SimpleGraph.isCliqueConvergent_bot`, `SimpleGraph.topMaximalCliqueGraphIsoTopUnit`,
   `SimpleGraph.isCliqueConvergent_top`, `SimpleGraph.pathGraphThreeMaximalCliqueGraphIso`,
   `SimpleGraph.isCliqueConvergent_pathGraph_three`,
   `SimpleGraph.cycleGraphFourMaximalCliqueGraphIso`, and
   `SimpleGraph.isCliqueConvergent_cycleGraph_four`.

## Main declarations

- `SimpleGraph.maximalCliqueGraph`, `SimpleGraph.maximalCliqueGraph_def`,
  `SimpleGraph.maximalCliqueGraph_adj`, `SimpleGraph.maximal_isClique_nonempty`,
  `SimpleGraph.IsClique.finite_of_locallyFinite`,
  `SimpleGraph.exists_ne_of_maximal_isClique_of_forall_not_isolated`,
  `SimpleGraph.two_le_ncard_of_maximal_isClique_of_finite`,
  `SimpleGraph.two_le_ncard_of_maximal_isClique_of_locallyFinite`,
  `SimpleGraph.exists_maximal_isClique_of_isClique`,
  `SimpleGraph.exists_nonempty_maximal_isClique_of_isClique`,
  `SimpleGraph.cliqueIntersectionGraphIsoMaximalCliqueGraph`,
  `SimpleGraph.Iso.maximalCliqueGraph`
- `SimpleGraph.iterCliquePair`, `SimpleGraph.iterCliqueVert`, `SimpleGraph.iterCliqueGraph`,
  `SimpleGraph.iterCliqueVert_zero`, `SimpleGraph.iterCliqueGraph_zero_eq`,
  `SimpleGraph.iterCliqueGraphZeroIso`, `SimpleGraph.iterCliqueGraphOneIso`,
  `SimpleGraph.iterCliqueGraphSuccIso`, `SimpleGraph.iterCliqueGraphAddIso`,
  `SimpleGraph.Iso.iterCliqueGraph`
- `SimpleGraph.IsCliqueDivergent`, `SimpleGraph.IsCliqueConvergent`,
  `SimpleGraph.Iso.isCliqueDivergent_iff`, `SimpleGraph.Iso.isCliqueConvergent_iff`,
  `SimpleGraph.isCliqueConvergent_of_iterCliqueGraph_iso`,
  `SimpleGraph.isCliqueConvergent_of_iterCliqueGraph_iso_self`,
  `SimpleGraph.isCliqueDivergent_maximalCliqueGraph_iff`,
  `SimpleGraph.isCliqueConvergent_maximalCliqueGraph_iff`
- `SimpleGraph.Embedding.cliqueFree`, `SimpleGraph.Embedding.cliqueNum_le_of_bddAbove`,
  `SimpleGraph.Embedding.cliqueNum_le_of_cliqueFree`, `SimpleGraph.Iso.cliqueNum_eq_of_iso`,
  `SimpleGraph.Embedding.finite_neighborSet`, `SimpleGraph.Embedding.locallyFinite`,
  `SimpleGraph.Embedding.ncard_neighborSet_le`, `SimpleGraph.Embedding.degree_le`
- `SimpleGraph.botMaximalCliqueGraphIsoSelf`, `SimpleGraph.isCliqueConvergent_bot`,
  `SimpleGraph.topMaximalCliqueGraphIsoTopUnit`, `SimpleGraph.isCliqueConvergent_top`,
  `SimpleGraph.pathGraphThreeMaximalCliqueGraphIso`,
  `SimpleGraph.isCliqueConvergent_pathGraph_three`,
  `SimpleGraph.cycleGraphFourMaximalCliqueGraphIso`,
  `SimpleGraph.isCliqueConvergent_cycleGraph_four`
-/

@[expose] public section

namespace SimpleGraph

universe u v w

/-! ### 1. Maximal Clique Graphs, Zorn Extension, and Finite Bridge -/

section MaximalCliqueGraph

variable {V : Type u} {W : Type v} {X : Type w} {G : SimpleGraph V} {H : SimpleGraph W}
  {K : SimpleGraph X}

/-- The **maximal clique graph** $\kappa(G)$ of a simple graph `G`, whose vertices are the
nonempty inclusion-maximal cliques `{Q : Set V // Q.Nonempty ∧ Maximal G.IsClique Q}` and where
two distinct maximal cliques are adjacent iff their intersection is nonempty. -/
def maximalCliqueGraph (G : SimpleGraph V) :
    SimpleGraph {Q : Set V // Q.Nonempty ∧ Maximal G.IsClique Q} where
  Adj Q₁ Q₂ := Q₁ ≠ Q₂ ∧ (Q₁.1 ∩ Q₂.1).Nonempty
  symm.symm _ _ := fun ⟨hne, hinter⟩ ↦ ⟨hne.symm, by rwa [Set.inter_comm]⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equality for `SimpleGraph.maximalCliqueGraph` adjacency. -/
theorem maximalCliqueGraph_def (G : SimpleGraph V)
    (Q₁ Q₂ : {Q : Set V // Q.Nonempty ∧ Maximal G.IsClique Q}) :
    G.maximalCliqueGraph.Adj Q₁ Q₂ = (Q₁ ≠ Q₂ ∧ (Q₁.1 ∩ Q₂.1).Nonempty) := rfl

/-- Adjacency characterization for `SimpleGraph.maximalCliqueGraph`. -/
@[simp, grind =]
theorem maximalCliqueGraph_adj (G : SimpleGraph V)
    (Q₁ Q₂ : {Q : Set V // Q.Nonempty ∧ Maximal G.IsClique Q}) :
    G.maximalCliqueGraph.Adj Q₁ Q₂ ↔ Q₁ ≠ Q₂ ∧ (Q₁.1 ∩ Q₂.1).Nonempty := Iff.rfl

/-- Every inclusion-maximal clique in a graph on a nonempty vertex type is nonempty. -/
theorem maximal_isClique_nonempty [Nonempty V] {Q : Set V} (hQ : Maximal G.IsClique Q) :
    Q.Nonempty := by
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hv := hQ.le_of_ge (isClique_singleton v₀) (hEmpty.symm ▸ Set.empty_subset {v₀})
  rw [hEmpty] at hv
  exact hv (Set.mem_singleton v₀)

/-- Every clique in a locally finite simple graph is finite. -/
theorem IsClique.finite_of_locallyFinite [G.LocallyFinite] {S : Set V} (hS : G.IsClique S) :
    S.Finite := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact Set.finite_empty
  · refine ((Set.toFinite (G.neighborSet x)).insert x).subset fun y hy ↦ ?_
    rcases eq_or_ne y x with rfl | hne
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hS hx hy hne.symm)

/-- If every vertex of `G` has a neighbor, then every nonempty inclusion-maximal clique of `G`
contains at least two distinct vertices. -/
theorem exists_ne_of_maximal_isClique_of_forall_not_isolated
    (hno : ∀ v : V, ∃ w : V, G.Adj v w) {Q : Set V}
    (hne : Q.Nonempty) (hQ : Maximal G.IsClique Q) :
    ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x, hx⟩ := hne
  obtain ⟨w, hadj⟩ := hno x
  have hcl : G.IsClique (insert w Q) := isClique_insert.mpr ⟨hQ.prop, fun z hz _ ↦ by
    rw [← hnot x hx z hz]
    exact hadj.symm⟩
  have hwQ : w ∈ Q := hQ.le_of_ge hcl (Set.subset_insert w Q) (Set.mem_insert w Q)
  exact hadj.ne (hnot x hx w hwQ)

/-- If every vertex of `G` has a neighbor, then every finite nonempty inclusion-maximal clique of
`G` has cardinality at least `2`. -/
theorem two_le_ncard_of_maximal_isClique_of_finite
    (hno : ∀ v : V, ∃ w : V, G.Adj v w) {Q : Set V}
    (hne : Q.Nonempty) (hfin : Q.Finite) (hQ : Maximal G.IsClique Q) :
    2 ≤ Q.ncard := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_ne_of_maximal_isClique_of_forall_not_isolated hno hne hQ
  simpa [Set.ncard_pair hxy] using Set.ncard_le_ncard (Set.pair_subset hx hy) hfin

/-- If every vertex of a locally finite graph `G` has a neighbor, then every nonempty
inclusion-maximal clique of `G` has cardinality at least `2`. -/
theorem two_le_ncard_of_maximal_isClique_of_locallyFinite [G.LocallyFinite]
    (hno : ∀ v : V, ∃ w : V, G.Adj v w) {Q : Set V}
    (hne : Q.Nonempty) (hQ : Maximal G.IsClique Q) :
    2 ≤ Q.ncard :=
  two_le_ncard_of_maximal_isClique_of_finite hno hne hQ.prop.finite_of_locallyFinite hQ

/-- Every clique in an arbitrary simple graph extends to an inclusion-maximal clique (via Zorn's
lemma). -/
theorem exists_maximal_isClique_of_isClique {S : Set V} (hS : G.IsClique S) :
    ∃ Q : Set V, Maximal G.IsClique Q ∧ S ⊆ Q := by
  obtain ⟨Q, hSQ, hQ⟩ := zorn_subset_nonempty {T : Set V | G.IsClique T}
    (fun c hcS hchain _ ↦ ⟨⋃₀ c, (isClique_sUnion hchain.directedOn).mpr fun s hs ↦ hcS hs,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩)
    S hS
  exact ⟨Q, hQ, hSQ⟩

/-- Every nonempty clique in an arbitrary simple graph extends to a vertex of
`G.maximalCliqueGraph`. -/
theorem exists_nonempty_maximal_isClique_of_isClique {S : Set V}
    (hne : S.Nonempty) (hS : G.IsClique S) :
    ∃ Q : Set V, Q.Nonempty ∧ Maximal G.IsClique Q ∧ S ⊆ Q := by
  obtain ⟨Q, hQ, hSQ⟩ := exists_maximal_isClique_of_isClique hS
  exact ⟨Q, hne.mono hSQ, hQ, hSQ⟩

/-- On a finite nonempty vertex type, the finite `cliqueIntersectionGraph` is canonically isomorphic
to `G.maximalCliqueGraph`. -/
noncomputable def cliqueIntersectionGraphIsoMaximalCliqueGraph [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : G.cliqueIntersectionGraph ≃g G.maximalCliqueGraph where
  toFun C :=
    ⟨(C.1 : Set V), maximal_isClique_nonempty (maximal_isClique_of_mem_maximalCliquesFinset C.2),
      maximal_isClique_of_mem_maximalCliquesFinset C.2⟩
  invFun Q :=
    ⟨(Set.toFinite Q.1).toFinset,
      mem_maximalCliquesFinset_iff.mpr ((Set.Finite.coe_toFinset _).symm ▸ Q.2.2)⟩
  left_inv C := Subtype.ext (Finset.coe_injective (Set.Finite.coe_toFinset (Set.toFinite _)))
  right_inv Q := Subtype.ext (Set.Finite.coe_toFinset (Set.toFinite Q.1))
  map_rel_iff' {C₁ C₂} := by
    simp only [Equiv.coe_fn_mk, maximalCliqueGraph_adj, cliqueIntersectionGraph_adj, ne_eq,
      Finset.coe_inj, Subtype.ext_iff]

@[simp]
theorem cliqueIntersectionGraphIsoMaximalCliqueGraph_apply [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (C : {C : Finset V // C ∈ G.maximalCliquesFinset}) :
    G.cliqueIntersectionGraphIsoMaximalCliqueGraph C =
      ⟨(C.1 : Set V), maximal_isClique_nonempty (maximal_isClique_of_mem_maximalCliquesFinset C.2),
        maximal_isClique_of_mem_maximalCliquesFinset C.2⟩ := rfl

@[simp]
theorem cliqueIntersectionGraphIsoMaximalCliqueGraph_symm_apply [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (Q : {Q : Set V // Q.Nonempty ∧ Maximal G.IsClique Q}) :
    G.cliqueIntersectionGraphIsoMaximalCliqueGraph.symm Q =
      ⟨(Set.toFinite Q.1).toFinset,
        mem_maximalCliquesFinset_iff.mpr ((Set.Finite.coe_toFinset _).symm ▸ Q.2.2)⟩ := rfl

/-- A graph isomorphism `e : G ≃g H` induces an isomorphism
`G.maximalCliqueGraph ≃g H.maximalCliqueGraph` sending each maximal clique `Q` to `e '' Q.1`. -/
def Iso.maximalCliqueGraph (e : G ≃g H) :
    G.maximalCliqueGraph ≃g H.maximalCliqueGraph where
  toFun Q := ⟨e '' Q.1, Q.2.1.image e, e.maximal_isClique_image_iff.mpr Q.2.2⟩
  invFun R := ⟨e.symm '' R.1, R.2.1.image e.symm, e.symm.maximal_isClique_image_iff.mpr R.2.2⟩
  left_inv Q := Subtype.ext (by ext x; simp)
  right_inv R := Subtype.ext (by ext y; simp)
  map_rel_iff' {Q₁ Q₂} := by
    simp only [Equiv.coe_fn_mk, maximalCliqueGraph_adj, ne_eq, Set.image_eq_image e.injective,
      Subtype.ext_iff]
    rw [← Set.image_inter e.injective, Set.image_nonempty]

@[simp]
theorem Iso.maximalCliqueGraph_apply (e : G ≃g H)
    (Q : {Q : Set V // Q.Nonempty ∧ Maximal G.IsClique Q}) :
    e.maximalCliqueGraph Q = ⟨e '' Q.1, Q.2.1.image e, e.maximal_isClique_image_iff.mpr Q.2.2⟩ :=
  rfl

@[simp]
theorem Iso.maximalCliqueGraph_symm_apply (e : G ≃g H)
    (R : {R : Set W // R.Nonempty ∧ Maximal H.IsClique R}) :
    e.maximalCliqueGraph.symm R =
      ⟨e.symm '' R.1, R.2.1.image e.symm, e.symm.maximal_isClique_image_iff.mpr R.2.2⟩ :=
  rfl

@[simp]
theorem Iso.maximalCliqueGraph_refl (G : SimpleGraph V) :
    (Iso.refl : G ≃g G).maximalCliqueGraph = Iso.refl := by
  refine RelIso.ext fun Q ↦ Subtype.ext ?_
  simp

@[simp]
theorem Iso.maximalCliqueGraph_trans (e₁ : G ≃g H) (e₂ : H ≃g K) :
    Iso.maximalCliqueGraph (e₁.trans e₂ : G ≃g K) =
      e₁.maximalCliqueGraph.trans e₂.maximalCliqueGraph := by
  refine RelIso.ext fun Q ↦ Subtype.ext ?_
  simp [Set.image_image]

/-- Composition functoriality of `SimpleGraph.Iso.maximalCliqueGraph`. -/
theorem Iso.maximalCliqueGraph_comp (e₁ : G ≃g H) (e₂ : H ≃g K) :
    (e₂.comp e₁).maximalCliqueGraph = e₁.maximalCliqueGraph.trans e₂.maximalCliqueGraph :=
  Iso.maximalCliqueGraph_trans e₁ e₂

end MaximalCliqueGraph

/-! ### 2. Universe-Polymorphic Iterated Clique Graphs -/

section IteratedCliqueGraph

/-- The `n`-th iterated clique graph pair `(κ^n(V), κ^n(G))` living in the same universe `u` as
the base vertex type `V : Type u`. -/
def iterCliquePair {V : Type u} (G : SimpleGraph V) : ℕ → Σ W : Type u, SimpleGraph W
  | 0 => ⟨V, G⟩
  | n + 1 =>
    ⟨{Q : Set (iterCliquePair G n).1 //
        Q.Nonempty ∧ Maximal (iterCliquePair G n).2.IsClique Q},
      (iterCliquePair G n).2.maximalCliqueGraph⟩

/-- The vertex type of the `n`-th iterated clique graph of `G`. -/
abbrev iterCliqueVert {V : Type u} (G : SimpleGraph V) (n : ℕ) : Type u :=
  (G.iterCliquePair n).1

/-- The `n`-th iterated clique graph $\kappa^n(G)$ of `G`. -/
def iterCliqueGraph {V : Type u} (G : SimpleGraph V) (n : ℕ) :
    SimpleGraph (G.iterCliqueVert n) :=
  (G.iterCliquePair n).2

/-- At `n = 0`, the vertex type `G.iterCliqueVert 0` equals `V`. -/
theorem iterCliqueVert_zero {V : Type u} (G : SimpleGraph V) : G.iterCliqueVert 0 = V := rfl

/-- At `n = 0`, `G.iterCliqueGraph 0` equals `G`. -/
theorem iterCliqueGraph_zero_eq {V : Type u} (G : SimpleGraph V) :
    G.iterCliqueGraph 0 = G := rfl

/-- Canonical isomorphism `G.iterCliqueGraph 0 ≃g G`. -/
def iterCliqueGraphZeroIso {V : Type u} (G : SimpleGraph V) : G.iterCliqueGraph 0 ≃g G :=
  Iso.refl

@[simp]
theorem iterCliqueGraphZeroIso_apply {V : Type u} (G : SimpleGraph V) (v : G.iterCliqueVert 0) :
    G.iterCliqueGraphZeroIso v = v := rfl

@[simp]
theorem iterCliqueGraphZeroIso_symm_apply {V : Type u} (G : SimpleGraph V) (v : V) :
    G.iterCliqueGraphZeroIso.symm v = v := rfl

/-- Canonical isomorphism `G.iterCliqueGraph 1 ≃g G.maximalCliqueGraph`. -/
def iterCliqueGraphOneIso {V : Type u} (G : SimpleGraph V) :
    G.iterCliqueGraph 1 ≃g G.maximalCliqueGraph :=
  Iso.refl

@[simp]
theorem iterCliqueGraphOneIso_apply {V : Type u} (G : SimpleGraph V) (Q : G.iterCliqueVert 1) :
    G.iterCliqueGraphOneIso Q = Q := rfl

@[simp]
theorem iterCliqueGraphOneIso_symm_apply {V : Type u} (G : SimpleGraph V)
    (Q : {Q : Set V // Q.Nonempty ∧ Maximal G.IsClique Q}) :
    G.iterCliqueGraphOneIso.symm Q = Q := rfl

/-- Canonical isomorphism
`G.iterCliqueGraph (n + 1) ≃g (G.iterCliqueGraph n).maximalCliqueGraph`. -/
def iterCliqueGraphSuccIso {V : Type u} (G : SimpleGraph V) (n : ℕ) :
    G.iterCliqueGraph (n + 1) ≃g (G.iterCliqueGraph n).maximalCliqueGraph :=
  Iso.refl

@[simp]
theorem iterCliqueGraphSuccIso_apply {V : Type u} (G : SimpleGraph V) (n : ℕ)
    (Q : G.iterCliqueVert (n + 1)) :
    G.iterCliqueGraphSuccIso n Q = Q := rfl

@[simp]
theorem iterCliqueGraphSuccIso_symm_apply {V : Type u} (G : SimpleGraph V) (n : ℕ)
    (Q : {Q : Set (G.iterCliqueVert n) // Q.Nonempty ∧ Maximal (G.iterCliqueGraph n).IsClique Q}) :
    (G.iterCliqueGraphSuccIso n).symm Q = Q := rfl

/-- Semigroup isomorphism `(G.iterCliqueGraph m).iterCliqueGraph n ≃g G.iterCliqueGraph (m + n)`. -/
def iterCliqueGraphAddIso {V : Type u} (G : SimpleGraph V) (m : ℕ) :
    (n : ℕ) → (G.iterCliqueGraph m).iterCliqueGraph n ≃g G.iterCliqueGraph (m + n)
  | 0 => iterCliqueGraphZeroIso (G.iterCliqueGraph m)
  | n + 1 =>
    (iterCliqueGraphSuccIso (G.iterCliqueGraph m) n).trans
      (((iterCliqueGraphAddIso G m n).maximalCliqueGraph).trans
        (iterCliqueGraphSuccIso G (m + n)).symm)

/-- Functoriality of iterated clique graphs under graph isomorphism `e : G ≃g H`. -/
def Iso.iterCliqueGraph {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : (n : ℕ) → G.iterCliqueGraph n ≃g H.iterCliqueGraph n
  | 0 => e
  | n + 1 => (e.iterCliqueGraph n).maximalCliqueGraph

end IteratedCliqueGraph

/-! ### 3. Clique Divergence and Convergence -/

section CliqueDynamics

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is **clique-divergent** if all positive iterates `G.iterCliqueGraph n`
(`n ≥ 1`) are pairwise non-isomorphic. -/
def IsCliqueDivergent (G : SimpleGraph V) : Prop :=
  ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → m ≠ n → IsEmpty (G.iterCliqueGraph m ≃g G.iterCliqueGraph n)

/-- Definitional expansion of `SimpleGraph.IsCliqueDivergent`. -/
theorem isCliqueDivergent_def (G : SimpleGraph V) :
    G.IsCliqueDivergent =
      ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → m ≠ n → IsEmpty (G.iterCliqueGraph m ≃g G.iterCliqueGraph n) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsCliqueDivergent`. -/
@[simp, grind =]
theorem isCliqueDivergent_iff (G : SimpleGraph V) :
    G.IsCliqueDivergent ↔
      ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → m ≠ n → IsEmpty (G.iterCliqueGraph m ≃g G.iterCliqueGraph n) :=
  Iff.rfl

/-- A simple graph `G` is **clique-convergent** if it is not clique-divergent, i.e., two distinct
positive iterates of `G` are isomorphic. -/
def IsCliqueConvergent (G : SimpleGraph V) : Prop :=
  ¬ G.IsCliqueDivergent

/-- Definitional expansion of `SimpleGraph.IsCliqueConvergent`. -/
theorem isCliqueConvergent_def (G : SimpleGraph V) :
    G.IsCliqueConvergent = ¬ G.IsCliqueDivergent := rfl

/-- Characterization of clique convergence as the existence of `1 ≤ m < n` with
`G.iterCliqueGraph m ≃g G.iterCliqueGraph n`. -/
theorem isCliqueConvergent_iff (G : SimpleGraph V) :
    G.IsCliqueConvergent ↔
      ∃ m n : ℕ, 1 ≤ m ∧ m < n ∧ Nonempty (G.iterCliqueGraph m ≃g G.iterCliqueGraph n) := by
  simp only [IsCliqueConvergent, isCliqueDivergent_iff, not_forall, not_isEmpty_iff]
  constructor
  · rintro ⟨m, n, hm, hn, hne, ⟨φ⟩⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨m, n, hm, hlt, ⟨φ⟩⟩
    · exact ⟨n, m, hn, hlt, ⟨φ.symm⟩⟩
  · rintro ⟨m, n, hm, hlt, ⟨φ⟩⟩
    exact ⟨m, n, hm, by omega, by omega, ⟨φ⟩⟩

/-- Clique divergence is invariant under graph isomorphism. -/
theorem Iso.isCliqueDivergent_iff (e : G ≃g H) :
    G.IsCliqueDivergent ↔ H.IsCliqueDivergent := by
  simp only [SimpleGraph.isCliqueDivergent_iff]
  refine ⟨fun hG m n hm hn hne ↦ ⟨fun ψ ↦ (hG hm hn hne).false ?_⟩,
    fun hH m n hm hn hne ↦ ⟨fun φ ↦ (hH hm hn hne).false ?_⟩⟩
  · exact (e.iterCliqueGraph m).trans (ψ.trans (e.iterCliqueGraph n).symm)
  · exact (e.iterCliqueGraph m).symm.trans (φ.trans (e.iterCliqueGraph n))

/-- Clique convergence is invariant under graph isomorphism. -/
theorem Iso.isCliqueConvergent_iff (e : G ≃g H) :
    G.IsCliqueConvergent ↔ H.IsCliqueConvergent :=
  not_congr e.isCliqueDivergent_iff

/-- Periodicity criterion for clique convergence: if `G.iterCliqueGraph (m + p) ≃g
G.iterCliqueGraph m` for some `1 ≤ m` and `1 ≤ p`, then `G` is clique-convergent. -/
theorem isCliqueConvergent_of_iterCliqueGraph_iso {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (h : Nonempty (G.iterCliqueGraph (m + p) ≃g G.iterCliqueGraph m)) :
    G.IsCliqueConvergent := by
  obtain ⟨e⟩ := h
  exact (isCliqueConvergent_iff G).mpr ⟨m, m + p, hm, by omega, ⟨e.symm⟩⟩

/-- Fixed-point / self-periodicity criterion: if `G.iterCliqueGraph p ≃g G` for some `1 ≤ p`, then
`G` is clique-convergent. -/
theorem isCliqueConvergent_of_iterCliqueGraph_iso_self {p : ℕ} (hp : 1 ≤ p)
    (h : Nonempty (G.iterCliqueGraph p ≃g G)) :
    G.IsCliqueConvergent := by
  obtain ⟨e⟩ := h
  refine isCliqueConvergent_of_iterCliqueGraph_iso (m := 1) (p := p) le_rfl hp ⟨?_⟩
  rw [Nat.add_comm 1 p]
  exact ((iterCliqueGraphAddIso G p 1).symm.trans (e.iterCliqueGraph 1)).trans Iso.refl

/-- Clique convergence of `G.maximalCliqueGraph` is equivalent to clique convergence of `G`. -/
theorem isCliqueConvergent_maximalCliqueGraph_iff (G : SimpleGraph V) :
    G.maximalCliqueGraph.IsCliqueConvergent ↔ G.IsCliqueConvergent := by
  rw [isCliqueConvergent_iff, isCliqueConvergent_iff]
  constructor
  · rintro ⟨m, n, hm, hlt, ⟨φ⟩⟩
    have h1 : G.iterCliqueGraph (1 + m) ≃g G.maximalCliqueGraph.iterCliqueGraph m :=
      (iterCliqueGraphAddIso G 1 m).symm.trans ((iterCliqueGraphOneIso G).iterCliqueGraph m)
    have h2 : G.iterCliqueGraph (1 + n) ≃g G.maximalCliqueGraph.iterCliqueGraph n :=
      (iterCliqueGraphAddIso G 1 n).symm.trans ((iterCliqueGraphOneIso G).iterCliqueGraph n)
    exact ⟨1 + m, 1 + n, by omega, by omega, ⟨h1.trans (φ.trans h2.symm)⟩⟩
  · rintro ⟨m, n, hm, hlt, ⟨φ⟩⟩
    have h1 : G.maximalCliqueGraph.iterCliqueGraph m ≃g G.iterCliqueGraph (m + 1) := by
      have ha := iterCliqueGraphAddIso G 1 m
      have hb : (G.iterCliqueGraph 1).iterCliqueGraph m ≃g G.iterCliqueGraph (m + 1) := by
        rw [Nat.add_comm m 1]
        exact ha
      exact ((iterCliqueGraphOneIso G).symm.iterCliqueGraph m).trans hb
    have h2 : G.maximalCliqueGraph.iterCliqueGraph n ≃g G.iterCliqueGraph (n + 1) := by
      have ha := iterCliqueGraphAddIso G 1 n
      have hb : (G.iterCliqueGraph 1).iterCliqueGraph n ≃g G.iterCliqueGraph (n + 1) := by
        rw [Nat.add_comm n 1]
        exact ha
      exact ((iterCliqueGraphOneIso G).symm.iterCliqueGraph n).trans hb
    have hsucc : G.iterCliqueGraph (m + 1) ≃g G.iterCliqueGraph (n + 1) :=
      (iterCliqueGraphSuccIso G m).trans
        (φ.maximalCliqueGraph.trans (iterCliqueGraphSuccIso G n).symm)
    exact ⟨m, n, hm, hlt, ⟨h1.trans (hsucc.trans h2.symm)⟩⟩

/-- Clique divergence of `G.maximalCliqueGraph` is equivalent to clique divergence of `G`. -/
theorem isCliqueDivergent_maximalCliqueGraph_iff (G : SimpleGraph V) :
    G.maximalCliqueGraph.IsCliqueDivergent ↔ G.IsCliqueDivergent :=
  not_iff_not.mp (isCliqueConvergent_maximalCliqueGraph_iff G)

end CliqueDynamics

/-! ### 4. General Embedding Bounds for Clique Number and Locally Finite Degree -/

section EmbeddingBounds

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Induced graph embeddings preserve clique-freeness backwards. -/
theorem Embedding.cliqueFree {f : G ↪g H} {n : ℕ} (h : H.CliqueFree n) : G.CliqueFree n :=
  h.comap f.isContained

/-- Under an upper-boundedness hypothesis on the target's clique sizes (needed on infinite graphs
where `Nat.sSup` returns `0` on unbounded sets), an induced graph embedding `f : G ↪g H` yields
`G.cliqueNum ≤ H.cliqueNum`. -/
theorem Embedding.cliqueNum_le_of_bddAbove {f : G ↪g H}
    (hbdd : BddAbove {n : ℕ | ∃ s : Finset W, H.IsNClique n s}) :
    G.cliqueNum ≤ H.cliqueNum := by
  refine csSup_le ⟨0, ∅, isNClique_empty.mpr rfl⟩ fun n ⟨s, hs⟩ ↦ ?_
  exact le_csSup hbdd ⟨s.map f.toEmbedding, (hs.map (f := f.toEmbedding)).mono f.toHom.map_le⟩

/-- If `H` is `k`-clique-free, then any induced graph embedding `f : G ↪g H` satisfies
`G.cliqueNum ≤ H.cliqueNum`. -/
theorem Embedding.cliqueNum_le_of_cliqueFree {f : G ↪g H} {k : ℕ} (hk : H.CliqueFree k) :
    G.cliqueNum ≤ H.cliqueNum := by
  refine f.cliqueNum_le_of_bddAbove ⟨k, fun n ⟨s, hs⟩ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact (hk.mono hlt.le) s hs

/-- Graph isomorphisms preserve `cliqueNum`. -/
theorem Iso.cliqueNum_eq_of_iso {e : G ≃g H} : G.cliqueNum = H.cliqueNum :=
  cliqueNum_congr e

/-- Every vertex in a graph that embeds into a locally finite graph has a finite neighbor set. -/
theorem Embedding.finite_neighborSet {f : G ↪g H} [H.LocallyFinite] (v : V) :
    (G.neighborSet v).Finite := by
  rw [← f.preimage_neighborSet v]
  exact (Set.toFinite (H.neighborSet (f v))).preimage f.injective.injOn

/-- A graph admitting an induced embedding into a locally finite graph is locally finite. -/
@[instance_reducible]
noncomputable def Embedding.locallyFinite {f : G ↪g H} [H.LocallyFinite] : G.LocallyFinite :=
  fun v ↦ (f.finite_neighborSet v).fintype

/-- An induced embedding `f : G ↪g H` into a locally finite graph satisfies
`(G.neighborSet v).ncard ≤ H.degree (f v)` for every vertex `v`. -/
theorem Embedding.ncard_neighborSet_le {f : G ↪g H} [H.LocallyFinite] (v : V) :
    (G.neighborSet v).ncard ≤ H.degree (f v) := by
  rw [← H.ncard_neighborSet (f v), ← Set.ncard_image_of_injective (G.neighborSet v) f.injective]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨w, hw, rfl⟩
  exact f.apply_mem_neighborSet_iff.mpr hw

/-- An induced embedding `f : G ↪g H` between locally finite graphs satisfies
`G.degree v ≤ H.degree (f v)` for every vertex `v`. -/
theorem Embedding.degree_le {f : G ↪g H} [G.LocallyFinite] [H.LocallyFinite] (v : V) :
    G.degree v ≤ H.degree (f v) := by
  rw [← G.ncard_neighborSet v]
  exact f.ncard_neighborSet_le v

end EmbeddingBounds

/-! ### 5. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Every edgeless graph `(⊥ : SimpleGraph V)` is isomorphic to its own maximal clique graph. -/
noncomputable def botMaximalCliqueGraphIsoSelf {V : Type*} :
    (⊥ : SimpleGraph V).maximalCliqueGraph ≃g (⊥ : SimpleGraph V) where
  toFun Q := Classical.choose Q.2.1
  invFun v := ⟨{v}, Set.singleton_nonempty v, isClique_singleton v,
    fun _ hT hvT _ hx ↦ hT.subsingleton hx (hvT rfl)⟩
  left_inv Q := Subtype.ext <|
    (Q.2.2.prop.subsingleton.eq_singleton_of_mem (Classical.choose_spec Q.2.1)).symm
  right_inv v := Classical.choose_spec (Set.singleton_nonempty v)
  map_rel_iff' {Q₁ Q₂} := by
    simp only [bot_adj, maximalCliqueGraph_adj, false_iff, not_and]
    intro hne ⟨x, hx₁, hx₂⟩
    exact hne (Subtype.ext
      ((Q₁.2.2.prop.subsingleton.eq_singleton_of_mem hx₁).trans
        (Q₂.2.2.prop.subsingleton.eq_singleton_of_mem hx₂).symm))

/-- Every edgeless graph `(⊥ : SimpleGraph V)` is clique-convergent. -/
theorem isCliqueConvergent_bot {V : Type*} : (⊥ : SimpleGraph V).IsCliqueConvergent :=
  isCliqueConvergent_of_iterCliqueGraph_iso_self (p := 1) le_rfl
    ⟨(iterCliqueGraphOneIso _).trans botMaximalCliqueGraphIsoSelf⟩

/-- On any nonempty vertex type `V`, the maximal clique graph of `(⊤ : SimpleGraph V)` is
isomorphic to the `1`-vertex complete graph `(⊤ : SimpleGraph Unit)`. -/
def topMaximalCliqueGraphIsoTopUnit {V : Type*} [Nonempty V] :
    (⊤ : SimpleGraph V).maximalCliqueGraph ≃g (⊤ : SimpleGraph Unit) where
  toFun _ := ()
  invFun _ := ⟨Set.univ, Set.univ_nonempty, IsClique.top _, fun _ _ _ ↦ Set.subset_univ _⟩
  left_inv Q := Subtype.ext (Set.eq_univ_of_forall fun x ↦
    Q.2.2.le_of_ge (IsClique.top Set.univ) (Set.subset_univ Q.1) (Set.mem_univ x)).symm
  right_inv _ := rfl
  map_rel_iff' {Q₁ Q₂} := by
    have h1 : Q₁.1 = Set.univ := Set.eq_univ_of_forall fun x ↦
      Q₁.2.2.le_of_ge (IsClique.top Set.univ) (Set.subset_univ Q₁.1) (Set.mem_univ x)
    have h2 : Q₂.1 = Set.univ := Set.eq_univ_of_forall fun x ↦
      Q₂.2.2.le_of_ge (IsClique.top Set.univ) (Set.subset_univ Q₂.1) (Set.mem_univ x)
    have heq : Q₁ = Q₂ := Subtype.ext (h1.trans h2.symm)
    subst heq
    simp

/-- Every complete graph `(⊤ : SimpleGraph V)` on a nonempty vertex type is clique-convergent. -/
theorem isCliqueConvergent_top {V : Type*} [Nonempty V] :
    (⊤ : SimpleGraph V).IsCliqueConvergent := by
  refine isCliqueConvergent_of_iterCliqueGraph_iso (m := 1) (p := 1) le_rfl le_rfl ⟨?_⟩
  have h1 : (⊤ : SimpleGraph V).iterCliqueGraph 1 ≃g (⊤ : SimpleGraph Unit) :=
    (iterCliqueGraphOneIso _).trans topMaximalCliqueGraphIsoTopUnit
  have h2 : (⊤ : SimpleGraph V).iterCliqueGraph (1 + 1) ≃g (⊤ : SimpleGraph Unit) :=
    (iterCliqueGraphSuccIso _ 1).trans
      (h1.maximalCliqueGraph.trans topMaximalCliqueGraphIsoTopUnit)
  exact h2.trans h1.symm

/-- The maximal clique graph of `pathGraph 3` is isomorphic to `pathGraph 2`. -/
noncomputable def pathGraphThreeMaximalCliqueGraphIso :
    (pathGraph 3).maximalCliqueGraph ≃g pathGraph 2 := by
  classical
  have h01 : ({0, 1} : Finset (Fin 3)) ∈ (pathGraph 3).maximalCliquesFinset := by
    rw [maximalCliquesFinset_pathGraph_three]; simp
  have h12 : ({1, 2} : Finset (Fin 3)) ∈ (pathGraph 3).maximalCliquesFinset := by
    rw [maximalCliquesFinset_pathGraph_three]; simp
  let f : Fin 2 → {C : Finset (Fin 3) // C ∈ (pathGraph 3).maximalCliquesFinset}
    | 0 => ⟨{0, 1}, h01⟩
    | 1 => ⟨{1, 2}, h12⟩
  have hne01 : ({0, 1} : Finset (Fin 3)) ≠ {1, 2} := by decide
  have hinj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp only [f, Subtype.mk.injEq] at hab ⊢
    · exact (hne01 hab).elim
    · exact (hne01.symm hab).elim
  have hsurj : Function.Surjective f := by
    rintro ⟨C, hC⟩
    rw [maximalCliquesFinset_pathGraph_three] at hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  let iso : pathGraph 2 ≃g (pathGraph 3).cliqueIntersectionGraph :=
    { toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩
      map_rel_iff' := fun {a b} ↦ by
        change (pathGraph 3).cliqueIntersectionGraph.Adj (f a) (f b) ↔ (pathGraph 2).Adj a b
        rw [cliqueIntersectionGraph_adj]
        fin_cases a <;> fin_cases b <;> simp only [f, pathGraph_adj, Nat.zero_add,
          Nat.reduceAdd, ne_eq, Subtype.mk.injEq, not_true_eq_false, false_and,
          Nat.reduceEqDiff, or_self, or_true, true_or, iff_true]
        · exact ⟨hne01, ⟨1, by simp⟩⟩
        · exact ⟨hne01.symm, ⟨1, by simp⟩⟩ }
  exact (cliqueIntersectionGraphIsoMaximalCliqueGraph (pathGraph 3)).symm.trans iso.symm

/-- `pathGraph 3` is clique-convergent. -/
theorem isCliqueConvergent_pathGraph_three : (pathGraph 3).IsCliqueConvergent := by
  rw [← isCliqueConvergent_maximalCliqueGraph_iff,
    pathGraphThreeMaximalCliqueGraphIso.isCliqueConvergent_iff, pathGraph_two_eq_top]
  exact isCliqueConvergent_top

/-- The maximal clique graph of `cycleGraph 4` is isomorphic to `cycleGraph 4` itself. -/
noncomputable def cycleGraphFourMaximalCliqueGraphIso :
    (cycleGraph 4).maximalCliqueGraph ≃g cycleGraph 4 := by
  have hpair_max (i : Fin 4) : Maximal (cycleGraph 4).IsClique ({i, i + 1} : Set (Fin 4)) := by
    refine ⟨isClique_pair.mpr fun _ ↦ by simp [cycleGraph_adj], ?_⟩
    intro T hT hsub x hx
    fin_cases i <;> fin_cases x
    all_goals
      first
      | exact Set.mem_insert _ _
      | exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      | exact absurd (hT (hsub (Set.mem_insert _ _)) hx (by decide)) (by decide)
      | exact absurd (hT (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hx (by decide))
          (by decide)
  have hpair_inj {a b : Fin 4} (h : ({a, a + 1} : Set (Fin 4)) = {b, b + 1}) : a = b := by
    have hdec_pair : ∀ a b : Fin 4,
        (a = b ∨ a = b + 1) → (a + 1 = b ∨ a + 1 = b + 1) → a = b := by decide
    have ha : a = b ∨ a = b + 1 := by simpa using Set.ext_iff.mp h a
    have ha1 : a + 1 = b ∨ a + 1 = b + 1 := by simpa using Set.ext_iff.mp h (a + 1)
    exact hdec_pair a b ha ha1
  let f : Fin 4 → {Q : Set (Fin 4) // Q.Nonempty ∧ Maximal (cycleGraph 4).IsClique Q} :=
    fun i ↦ ⟨{i, i + 1}, ⟨i, by simp⟩, hpair_max i⟩
  have hinj : Function.Injective f := fun i j hij ↦
    hpair_inj (congrArg Subtype.val hij)
  have hsurj : Function.Surjective f := fun Q ↦ by
    obtain ⟨a, ha⟩ := Q.2.1
    by_cases ha1 : a + 1 ∈ Q.1
    · refine ⟨a, Subtype.ext ?_⟩
      exact ((hpair_max a).eq_of_ge Q.2.2.prop (Set.pair_subset ha ha1)).symm
    · by_cases ha3 : a + 3 ∈ Q.1
      · refine ⟨a + 3, Subtype.ext ?_⟩
        have h1 : (a + 3) + 1 = a := by fin_cases a <;> rfl
        have hsub : {(a + 3 : Fin 4), (a + 3) + 1} ⊆ Q.1 :=
          Set.pair_subset ha3 (show (a + 3) + 1 ∈ Q.1 by rwa [h1])
        exact ((hpair_max (a + 3)).eq_of_ge Q.2.2.prop hsub).symm
      · exfalso
        have hsub : Q.1 ⊆ {a} := by
          intro x hx
          fin_cases a <;> fin_cases x
          all_goals
            first
            | exact Set.mem_singleton _
            | exact (ha1 hx).elim
            | exact (ha3 hx).elim
            | exact absurd (Q.2.2.prop ha hx (by decide)) (by decide)
        have hmem : a + 1 ∈ Q.1 :=
          Q.2.2.le_of_ge (hpair_max a).prop
            (hsub.trans (Set.singleton_subset_iff.mpr (by simp))) (by simp)
        exact ha1 hmem
  have hdec : ∀ i j : Fin 4,
      (i ≠ j ∧ ∃ x : Fin 4, (x = i ∨ x = i + 1) ∧ (x = j ∨ x = j + 1)) ↔
        (cycleGraph 4).Adj i j := by decide
  let iso : cycleGraph 4 ≃g (cycleGraph 4).maximalCliqueGraph :=
    { toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩
      map_rel_iff' := fun {i j} ↦ by
        change (cycleGraph 4).maximalCliqueGraph.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j
        rw [maximalCliqueGraph_adj, hinj.ne_iff]
        have hinter : (({i, i + 1} : Set (Fin 4)) ∩ {j, j + 1}).Nonempty ↔
            ∃ x : Fin 4, (x = i ∨ x = i + 1) ∧ (x = j ∨ x = j + 1) := by
          simp [Set.Nonempty]
        change (i ≠ j ∧ (({i, i + 1} : Set (Fin 4)) ∩ {j, j + 1}).Nonempty) ↔
          (cycleGraph 4).Adj i j
        rw [hinter]
        exact hdec i j }
  exact iso.symm

/-- `cycleGraph 4` is clique-convergent. -/
theorem isCliqueConvergent_cycleGraph_four : (cycleGraph 4).IsCliqueConvergent :=
  isCliqueConvergent_of_iterCliqueGraph_iso_self (p := 1) le_rfl
    ⟨(iterCliqueGraphOneIso _).trans cycleGraphFourMaximalCliqueGraphIso⟩

end Witnesses

end SimpleGraph
