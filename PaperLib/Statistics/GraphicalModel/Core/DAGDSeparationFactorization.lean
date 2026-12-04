module

public import PaperLib.Probability.GraphicalModel.BayesianNetwork
public import PaperLib.Probability.GraphicalModel.DSeparation
public import PaperLib.Probability.GraphicalModel.DsepCompleteness
public import PaperLib.Statistics.Causal.DSeparation

/-!
# DAG d-Separation, Markov Blankets, Factorization Equivalences, and Verma–Pearl Equivalence

Unified core theory of directed graphical models over `Digraph V`:
1. DAG terminology (`parents`, `children`, `ancestors`, `descendants`, `nonDescendants`) and
   the Markov blanket (`markovBlanket`), its equality with neighborhood in the moral graph
   (`markovBlanket_eq_neighborSet_moralGraph`), and the DAG Markov blanket property
   (`dSeparated_markovBlanket`).
2. Active trails (`IsActiveTrail`), d-separation (`IsDSeparated`) including downward monotonicity
   under spanning subdigraph inclusion (`IsDSeparated.anti_digraph`), ancestral moral separation
   (`IsMoralGraphSeparated` and `dSeparated_iff_ancestralMoralSeparated`), and the graphoid
   axioms (`isCompositionalGraphoid_isDSeparated`, `isGraphoid_isDSeparated`,
   `isSemiGraphoid_isDSeparated`).
3. Lauritzen–Verma–Pearl Bayesian network factorization equivalences
   (`dagFactorizes_implies_globalMarkov`, `dag_localMarkov_iff_orderedMarkov_iff_factorizes`,
   `tfae_dag_markov_factorization`).
4. Verma–Pearl (1990) structural Markov equivalence theorem: two DAGs have the same
   d-separation relations if and only if they share the same undirected skeleton and the same
   immoralities (`vermaPearl_markovEquivalent_skeleton_vStructures`), together with
   distributional Markov equivalence (`isMarkovEquivalent_iff_same_bayesianFactorizations`).
5. Concrete non-vacuity and separation witnesses on `Fin 3` (`chainDigraphFinThree`,
   `forkDigraphFinThree`, `colliderDigraphFinThree`).

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Function MeasureTheory Relation ProbabilityTheory
open scoped BigOperators

namespace PaperLib.Statistics.GraphicalModel.Core

/-! ### 1. DAG Terminology and Markov Blanket -/

section DAGTerminology
variable {V : Type*}

/-- The set of parents `pa_D(v) = {u | D.Adj u v}` of `v` in `D`. -/
@[expose] def parents (D : Digraph V) (v : V) : Set V := D.inNeighborSet v

/-- Definitional equality for `parents`. -/
lemma parents_def (D : Digraph V) (v : V) : parents D v = D.inNeighborSet v := rfl

/-- Membership characterization for `parents`. -/
@[simp, grind =] theorem mem_parents_iff {D : Digraph V} {u v : V} :
    u ∈ parents D v ↔ D.Adj u v := .rfl

/-- `parents D v` is monotone in `D`. -/
theorem parents_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (v : V) :
    parents D₁ v ⊆ parents D₂ v := fun _ hu ↦ h hu

/-- The set of children `ch_D(v) = {w | D.Adj v w}` of `v` in `D`. -/
@[expose] def children (D : Digraph V) (v : V) : Set V := D.outNeighborSet v

/-- Definitional equality for `children`. -/
lemma children_def (D : Digraph V) (v : V) : children D v = D.outNeighborSet v := rfl

/-- Membership characterization for `children`. -/
@[simp, grind =] theorem mem_children_iff {D : Digraph V} {v w : V} :
    w ∈ children D v ↔ D.Adj v w := .rfl

/-- `children D v` is monotone in `D`. -/
theorem children_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (v : V) :
    children D₁ v ⊆ children D₂ v := fun _ hw ↦ h hw

/-- The ancestral closure `ancestors D S = {u | ∃ s ∈ S, ReflTransGen D.Adj u s}` of `S` in `D`. -/
@[expose] def ancestors (D : Digraph V) (S : Set V) : Set V := D.ancestralClosure S

/-- Definitional equality for `ancestors`. -/
lemma ancestors_def (D : Digraph V) (S : Set V) : ancestors D S = D.ancestralClosure S := rfl

/-- Membership characterization for `ancestors`. -/
@[grind =] theorem mem_ancestors_iff {D : Digraph V} {S : Set V} {u : V} :
    u ∈ ancestors D S ↔ ∃ s ∈ S, ReflTransGen D.Adj u s := .rfl

/-- `ancestors D` is monotone with respect to subset inclusion. -/
@[gcongr, mono] theorem ancestors_mono (D : Digraph V) {S T : Set V} (h : S ⊆ T) :
    ancestors D S ⊆ ancestors D T := D.ancestralClosure_mono h

/-- `ancestors D S` is monotone with respect to spanning subdigraph inclusion. -/
theorem ancestors_mono_digraph {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (S : Set V) :
    ancestors D₁ S ⊆ ancestors D₂ S :=
  fun _ ⟨s, hs, hus⟩ ↦ ⟨s, hs, ReflTransGen.mono (fun _ _ hadj ↦ h hadj) _ _ hus⟩

/-- The descendant closure `descendants D S` of `S` in `D`. -/
@[expose] def descendants (D : Digraph V) (S : Set V) : Set V := D.descendantSet S

/-- Definitional equality for `descendants`. -/
lemma descendants_def (D : Digraph V) (S : Set V) : descendants D S = D.descendantSet S := rfl

/-- Membership characterization for `descendants`. -/
@[grind =] theorem mem_descendants_iff {D : Digraph V} {S : Set V} {w : V} :
    w ∈ descendants D S ↔ ∃ s ∈ S, ReflTransGen D.Adj s w := .rfl

/-- `descendants D` is monotone with respect to subset inclusion. -/
@[gcongr, mono] theorem descendants_mono (D : Digraph V) {S T : Set V} (h : S ⊆ T) :
    descendants D S ⊆ descendants D T := D.descendantSet_mono h

/-- `descendants D S` is monotone with respect to spanning subdigraph inclusion. -/
theorem descendants_mono_digraph {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (S : Set V) :
    descendants D₁ S ⊆ descendants D₂ S :=
  fun _ ⟨s, hs, hsw⟩ ↦ ⟨s, hs, ReflTransGen.mono (fun _ _ hadj ↦ h hadj) _ _ hsw⟩

/-- The strict non-descendants `nonDescendants D v = {w | ¬ ReflTransGen D.Adj v w}` of `v`. -/
@[expose] def nonDescendants (D : Digraph V) (v : V) : Set V := D.nonDescendants v

/-- Definitional equality for `nonDescendants`. -/
lemma nonDescendants_def (D : Digraph V) (v : V) :
    nonDescendants D v = D.nonDescendants v := rfl

/-- Membership characterization for `nonDescendants`. -/
@[simp, grind =] theorem mem_nonDescendants_iff {D : Digraph V} {v w : V} :
    w ∈ nonDescendants D v ↔ ¬ ReflTransGen D.Adj v w := .rfl

/-- `nonDescendants D v` is antitone in `D`. -/
theorem nonDescendants_anti_digraph {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (v : V) :
    nonDescendants D₂ v ⊆ nonDescendants D₁ v :=
  fun _ h2 h1 ↦ h2 (ReflTransGen.mono (fun _ _ hadj ↦ h hadj) _ _ h1)

/-- The **Markov blanket** `mb_D(v)` of `v` in `D`: parents, children, and co-parents (spouses). -/
@[expose] def markovBlanket (D : Digraph V) (v : V) : Set V :=
  D.inNeighborSet v ∪ D.outNeighborSet v ∪ {u | u ≠ v ∧ ∃ c, D.Adj v c ∧ D.Adj u c}

/-- Definitional equality for `markovBlanket`. -/
lemma markovBlanket_def (D : Digraph V) (v : V) :
    markovBlanket D v =
      D.inNeighborSet v ∪ D.outNeighborSet v ∪ {u | u ≠ v ∧ ∃ c, D.Adj v c ∧ D.Adj u c} :=
  rfl

/-- Membership characterization of `markovBlanket D v`. -/
@[grind =] theorem mem_markovBlanket_iff {D : Digraph V} {v u : V} :
    u ∈ markovBlanket D v ↔
      D.Adj u v ∨ D.Adj v u ∨ (u ≠ v ∧ ∃ c, D.Adj v c ∧ D.Adj u c) := by
  simp only [markovBlanket, Set.mem_union, Digraph.mem_inNeighborSet_iff,
    Digraph.mem_outNeighborSet_iff, Set.mem_ofPred_eq, or_assoc]

/-- A vertex never belongs to its own Markov blanket when `D` is loopless. -/
theorem notMem_markovBlanket_self {D : Digraph V} (hD : D.IsLoopless) (v : V) :
    v ∉ markovBlanket D v := by
  rw [mem_markovBlanket_iff]
  rintro (h | h | ⟨hne, -⟩)
  · exact hD.not_adj_self v h
  · exact hD.not_adj_self v h
  · exact hne rfl

/-- On any loopless digraph `D`, the Markov blanket of `v` equals the neighbor set of `v`
in the moral graph `D.moralGraph`. -/
theorem markovBlanket_eq_neighborSet_moralGraph {D : Digraph V} (hD : D.IsLoopless) (v : V) :
    markovBlanket D v = D.moralGraph.neighborSet v := by
  ext u
  rw [mem_markovBlanket_iff, SimpleGraph.mem_neighborSet, D.moralGraph_adj]
  constructor
  · rintro (huv | hvu | ⟨hne, c, hvc, huc⟩)
    · exact ⟨(hD.ne_of_adj huv).symm, .inr (.inl huv)⟩
    · exact ⟨hD.ne_of_adj hvu, .inl hvu⟩
    · exact ⟨hne.symm, .inr (.inr ⟨c, hvc, huc⟩)⟩
  · rintro ⟨hne, hvu | huv | ⟨c, hvc, huc⟩⟩
    · exact .inr (.inl hvu)
    · exact .inl huv
    · exact .inr (.inr ⟨hne.symm, c, hvc, huc⟩)

/-- On any acyclic digraph `D`, `markovBlanket D v = D.moralGraph.neighborSet v`. -/
theorem IsAcyclic.markovBlanket_eq_neighborSet_moralGraph {D : Digraph V} (hD : D.IsAcyclic)
    (v : V) : markovBlanket D v = D.moralGraph.neighborSet v :=
  Core.markovBlanket_eq_neighborSet_moralGraph hD.isLoopless v

end DAGTerminology

/-! ### 2. Active Trails, d-Separation, Ancestral Moral Separation, and Graphoid Axioms -/

section DSeparationAndGraphoids
variable {V : Type*}

/-- An active trail in `D` given `S` from `a` to `b`. -/
@[expose] def IsActiveTrail (D : Digraph V) (S : Set V) {a b : V}
    (p : D.toSimpleGraphInclusive.Walk a b) : Prop :=
  D.IsActiveTrail S p

/-- Definitional equality for `IsActiveTrail`. -/
lemma isActiveTrail_def (D : Digraph V) (S : Set V) {a b : V}
    (p : D.toSimpleGraphInclusive.Walk a b) :
    IsActiveTrail D S p = D.IsActiveTrail S p := rfl

/-- Characterization of `IsActiveTrail` via `Digraph.IsActiveWalk` and `IsPath`. -/
@[simp, grind =] theorem isActiveTrail_iff {D : Digraph V} {S : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} :
    IsActiveTrail D S p ↔ D.IsActiveWalk S p ∧ p.IsPath := .rfl

/-- Reversal preserves `IsActiveTrail`. -/
theorem IsActiveTrail.reverse {D : Digraph V} {S : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : IsActiveTrail D S p) :
    IsActiveTrail D S p.reverse := Digraph.IsActiveTrail.reverse hp

/-- Every active trail is a simple path in `D.toSimpleGraphInclusive`. -/
theorem IsActiveTrail.isPath {D : Digraph V} {S : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : IsActiveTrail D S p) :
    p.IsPath := Digraph.IsActiveTrail.isPath hp

/-- The start vertex of an active trail avoids `S`. -/
theorem IsActiveTrail.start_notMem {D : Digraph V} {S : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : IsActiveTrail D S p) :
    a ∉ S := hp.isActiveWalk.start_notMem

/-- The end vertex of an active trail avoids `S`. -/
theorem IsActiveTrail.end_notMem {D : Digraph V} {S : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : IsActiveTrail D S p) :
    b ∉ S := hp.isActiveWalk.end_notMem

/-- d-separation `IsDSeparated D A B S` in `D`. -/
@[expose] def IsDSeparated (D : Digraph V) (A B S : Set V) : Prop := D.DSeparated A B S

/-- Definitional equality for `IsDSeparated`. -/
lemma isDSeparated_def (D : Digraph V) (A B S : Set V) :
    IsDSeparated D A B S = D.DSeparated A B S := rfl

/-- Active-trail characterization of `IsDSeparated`. -/
@[grind =] theorem isDSeparated_iff {D : Digraph V} {A B S : Set V} :
    IsDSeparated D A B S ↔
      ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B → ∀ p : D.toSimpleGraphInclusive.Walk a b,
        ¬ IsActiveTrail D S p := .rfl

/-- Symmetry of `IsDSeparated` in its first two set arguments. -/
@[symm] theorem IsDSeparated.symm {D : Digraph V} {A B S : Set V}
    (h : IsDSeparated D A B S) : IsDSeparated D B A S := Digraph.DSeparated.symm h

/-- Equivalence form of symmetry for `IsDSeparated`. -/
theorem isDSeparated_comm {D : Digraph V} {A B S : Set V} :
    IsDSeparated D A B S ↔ IsDSeparated D B A S := Digraph.dSeparated_comm

/-- Left subset monotonicity for `IsDSeparated`. -/
theorem IsDSeparated.mono_left {D : Digraph V} {A A' B S : Set V}
    (h : IsDSeparated D A B S) (hA : A' ⊆ A) : IsDSeparated D A' B S :=
  Digraph.DSeparated.mono_left hA h

/-- Right subset monotonicity for `IsDSeparated`. -/
theorem IsDSeparated.mono_right {D : Digraph V} {A B B' S : Set V}
    (h : IsDSeparated D A B S) (hB : B' ⊆ B) : IsDSeparated D A B' S :=
  Digraph.DSeparated.mono_right hB h

/-- Two-sided subset monotonicity for `IsDSeparated`. -/
theorem IsDSeparated.mono {D : Digraph V} {A A' B B' S : Set V}
    (h : IsDSeparated D A B S) (hA : A' ⊆ A) (hB : B' ⊆ B) : IsDSeparated D A' B' S :=
  Digraph.DSeparated.mono_left hA (Digraph.DSeparated.mono_right hB h)

private def mapSkeletonWalkOfLe {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {a b : V}
    (p : D₁.toSimpleGraphInclusive.Walk a b) : D₂.toSimpleGraphInclusive.Walk a b :=
  p.map ⟨id, fun {u v} huv ↦ by
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv ⊢
    exact ⟨huv.1, huv.2.imp (fun h ↦ hle h) (fun h ↦ hle h)⟩⟩

private lemma mapSkeletonWalkOfLe_length {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {a b : V}
    (p : D₁.toSimpleGraphInclusive.Walk a b) :
    (mapSkeletonWalkOfLe hle p).length = p.length :=
  SimpleGraph.Walk.length_map _ _

private lemma mapSkeletonWalkOfLe_getVert {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {a b : V}
    (p : D₁.toSimpleGraphInclusive.Walk a b) (k : ℕ) :
    (mapSkeletonWalkOfLe hle p).getVert k = p.getVert k :=
  SimpleGraph.Walk.getVert_map _ _ _

private lemma isActiveWalk_of_le {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (hD₂ : D₂.IsAcyclic)
    {S : Set V} {a b : V} {p : D₁.toSimpleGraphInclusive.Walk a b}
    (hp : D₁.IsActiveWalk S p) :
    D₂.IsActiveWalk S (mapSkeletonWalkOfLe hle p) := by
  rw [Digraph.isActiveWalk_iff] at hp ⊢
  refine ⟨hp.1, hp.2.1, fun k hk ↦ ?_⟩
  rw [mapSkeletonWalkOfLe_length] at hk
  simp only [mapSkeletonWalkOfLe_getVert]
  obtain ⟨hcol, hnon⟩ := hp.2.2 k hk
  refine ⟨fun ⟨h12, h32⟩ ↦ ?_, fun hnot ↦ hnon fun ⟨h1, h3⟩ ↦ hnot ⟨hle h1, hle h3⟩⟩
  have hadj1 : D₁.toSimpleGraphInclusive.Adj (p.getVert k) (p.getVert (k + 1)) :=
    p.adj_getVert_succ (by omega)
  have hadj2 : D₁.toSimpleGraphInclusive.Adj (p.getVert (k + 1)) (p.getVert (k + 2)) :=
    p.adj_getVert_succ hk
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj1 hadj2
  have h1 : D₁.Adj (p.getVert k) (p.getVert (k + 1)) :=
    hadj1.2.resolve_right fun hrev ↦ hD₂.isOriented.not_adj_symm h12 (hle hrev)
  have h3 : D₁.Adj (p.getVert (k + 2)) (p.getVert (k + 1)) :=
    hadj2.2.resolve_left fun hfwd ↦ hD₂.isOriented.not_adj_symm h32 (hle hfwd)
  exact ancestors_mono_digraph hle S (hcol ⟨h1, h3⟩)

/-- **Spanning subdigraph anti-monotonicity of d-separation**: if `D₁ ≤ D₂` and `D₂` is acyclic,
then any d-separation in `D₂` persists in `D₁`. -/
theorem IsDSeparated.anti_digraph {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (hD₂ : D₂.IsAcyclic)
    {A B S : Set V} (h : IsDSeparated D₂ A B S) :
    IsDSeparated D₁ A B S := by
  rw [isDSeparated_def, hD₂.dSeparated_iff_forall_not_isActiveWalk] at h
  rw [isDSeparated_def, (hD₂.anti hle).dSeparated_iff_forall_not_isActiveWalk]
  intro a ha b hb p hp
  exact h ha hb (mapSkeletonWalkOfLe hle p) (isActiveWalk_of_le hle hD₂ hp)

/-- Vertex separation in the moral graph of the ancestral subgraph induced by `A ∪ B ∪ S`. -/
@[expose] def IsMoralGraphSeparated (D : Digraph V) (A B S : Set V) : Prop :=
  (D.induce (D.ancestralClosure (A ∪ B ∪ S))).moralGraph.SetSeparates
    (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' S)

/-- Definitional equality for `IsMoralGraphSeparated`. -/
lemma isMoralGraphSeparated_def (D : Digraph V) (A B S : Set V) :
    IsMoralGraphSeparated D A B S =
      (D.induce (D.ancestralClosure (A ∪ B ∪ S))).moralGraph.SetSeparates
        (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' S) :=
  rfl

/-- Characterization of `IsMoralGraphSeparated` via `SimpleGraph.SetSeparates`. -/
@[simp, grind =] theorem isMoralGraphSeparated_iff {D : Digraph V} {A B S : Set V} :
    IsMoralGraphSeparated D A B S ↔
      (D.induce (D.ancestralClosure (A ∪ B ∪ S))).moralGraph.SetSeparates
        (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' S) :=
  .rfl

/-- Equivalence between `IsMoralGraphSeparated D A B S` and `D.IsMoralSeparated A B S`. -/
theorem isMoralGraphSeparated_iff_isMoralSeparated (D : Digraph V) (A B S : Set V) :
    IsMoralGraphSeparated D A B S ↔ D.IsMoralSeparated A B S := by
  rw [isMoralGraphSeparated_iff, SimpleGraph.setSeparates_iff, D.isMoralSeparated_iff]
  constructor
  · intro h a ha b hb hxA hyA p
    exact h (a := ⟨a, hxA⟩) ha (b := ⟨b, hyA⟩) hb p
  · intro h ⟨a, hxA⟩ ha ⟨b, hyA⟩ hb p
    exact h ha hb hxA hyA p

/-- **Lauritzen–Dawid–Larsen–Leimer theorem**: in any acyclic digraph `D`, d-separation
coincides with separation in the moral graph of the induced ancestral subgraph. -/
theorem dSeparated_iff_ancestralMoralSeparated {D : Digraph V} (hD : D.IsAcyclic)
    (A B S : Set V) :
    IsDSeparated D A B S ↔ IsMoralGraphSeparated D A B S :=
  hD.dSeparated_iff_separates_moralGraph_induce_ancestralClosure A B S

/-- **DAG Markov Blanket Theorem**: in any acyclic digraph `D`, every vertex `v` is d-separated
from all vertices outside `{v} ∪ markovBlanket D v` given `markovBlanket D v`. -/
theorem dSeparated_markovBlanket {D : Digraph V} (hD : D.IsAcyclic) (v : V) :
    IsDSeparated D {v} (Set.univ \ insert v (markovBlanket D v)) (markovBlanket D v) := by
  rw [isDSeparated_iff]
  intro a ha b hb p hp
  rw [Set.mem_singleton_iff] at ha
  subst a
  have hnot_mem : b ∉ insert v (markovBlanket D v) := hb.2
  have hne : v ≠ b := fun h ↦ hnot_mem (h ▸ Set.mem_insert v _)
  cases p with
  | nil => exact hne rfl
  | @cons _ u _ hadj rest =>
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj
    have hu_mb : u ∈ markovBlanket D v := by
      rw [mem_markovBlanket_iff]
      exact hadj.2.elim (fun h ↦ .inr (.inl h)) (fun h ↦ .inl h)
    cases rest with
    | nil => exact hnot_mem (Set.mem_insert_of_mem v hu_mb)
    | @cons _ w _ hadj2 rest2 =>
      have hact0 := (hp.isActiveWalk.2.2 0 (by simp)).2
      simp only [SimpleGraph.Walk.getVert, SimpleGraph.Walk.getVert_zero] at hact0
      have hcol0 : D.Adj v u ∧ D.Adj w u :=
        by_contra fun hnot ↦ hact0 hnot hu_mb
      have hvw_ne : v ≠ w := by
        have hnodup := hp.isPath.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
        exact fun h ↦ hnodup.1 (by simp [h])
      have hw_mb : w ∈ markovBlanket D v := by
        rw [mem_markovBlanket_iff]
        exact .inr (.inr ⟨hvw_ne.symm, u, hcol0.1, hcol0.2⟩)
      cases rest2 with
      | nil => exact hnot_mem (Set.mem_insert_of_mem v hw_mb)
      | @cons _ z _ hadj3 rest3 =>
        have hact1 := (hp.isActiveWalk.2.2 1 (by simp)).2
        simp only [SimpleGraph.Walk.getVert, SimpleGraph.Walk.getVert_zero] at hact1
        refine hact1 (fun hcol1 ↦ hD.isOriented.not_adj_symm hcol0.2 hcol1.1) hw_mb

/-- `IsDSeparated D` satisfies the compositional graphoid axioms on any acyclic digraph `D`. -/
theorem isCompositionalGraphoid_isDSeparated {D : Digraph V} (hD : D.IsAcyclic) :
    ProbabilityTheory.IsCompositionalGraphoid (IsDSeparated D) :=
  hD.isCompositionalGraphoid_dSeparated

/-- `IsDSeparated D` satisfies the graphoid axioms on any acyclic digraph `D`. -/
theorem isGraphoid_isDSeparated {D : Digraph V} (hD : D.IsAcyclic) :
    ProbabilityTheory.IsGraphoid (IsDSeparated D) :=
  hD.isGraphoid_dSeparated

/-- `IsDSeparated D` satisfies the semi-graphoid axioms on any acyclic digraph `D`. -/
theorem isSemiGraphoid_isDSeparated {D : Digraph V} (hD : D.IsAcyclic) :
    ProbabilityTheory.IsSemiGraphoid (IsDSeparated D) :=
  hD.isSemiGraphoid_dSeparated

end DSeparationAndGraphoids

/-! ### 3. Lauritzen–Verma–Pearl Bayesian Network Factorization Equivalences -/

section FactorizationEquivalences

/-- **Directed global Markov property from Bayesian factorization**: if `p` factorizes over an
acyclic digraph `D`, then `p` satisfies the directed global Markov property with respect to `D`. -/
theorem dagFactorizes_implies_globalMarkov {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {D : Digraph V} {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (hD : D.IsAcyclic) (hfac : HasBayesianFactorization D p) :
    IsDirectedGlobalMarkov D (configCondIndep hp) :=
  hfac.isDirectedGlobalMarkov hp hD

/-- Equivalence among directed local Markov, ordered Markov along any topological ordering `σ`,
and Bayesian network factorization over an acyclic digraph `D`. -/
theorem dag_localMarkov_iff_orderedMarkov_iff_factorizes {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {D : Digraph V} {σ : Fin (Fintype.card V) ≃ V}
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (hD : D.IsAcyclic)
    (hσ : D.IsTopologicalOrdering σ) :
    (IsDirectedLocalMarkov D (configCondIndep hp) ↔
        IsOrderedMarkov D σ (configCondIndep hp)) ∧
      (IsOrderedMarkov D σ (configCondIndep hp) ↔ HasBayesianFactorization D p) :=
  ⟨isDirectedLocalMarkov_iff_isOrderedMarkov hp hD hσ,
    (hasBayesianFactorization_iff_isOrderedMarkov hp hD hσ).symm⟩

/-- **Lauritzen–Verma–Pearl TFAE**: for any probability distribution `p` on finite configurations
over an acyclic digraph `D` with topological ordering `σ`, Bayesian factorization, directed
global Markov, directed local Markov, and ordered Markov are mutually equivalent. -/
theorem tfae_dag_markov_factorization {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {D : Digraph V} {σ : Fin (Fintype.card V) ≃ V}
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (hD : D.IsAcyclic)
    (hσ : D.IsTopologicalOrdering σ) :
    [HasBayesianFactorization D p,
      IsDirectedGlobalMarkov D (configCondIndep hp),
      IsDirectedLocalMarkov D (configCondIndep hp),
      IsOrderedMarkov D σ (configCondIndep hp)].TFAE :=
  tfae_lauritzen_verma_pearl hp hD hσ

/-- Bayesian factorization is equivalent to the directed global Markov property. -/
theorem dagFactorizes_iff_globalMarkov {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {D : Digraph V} {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (hD : D.IsAcyclic) :
    HasBayesianFactorization D p ↔ IsDirectedGlobalMarkov D (configCondIndep hp) :=
  hasBayesianFactorization_iff_isDirectedGlobalMarkov hp hD

/-- Bayesian factorization is equivalent to the directed local Markov property. -/
theorem dagFactorizes_iff_localMarkov {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {D : Digraph V} {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (hD : D.IsAcyclic) :
    HasBayesianFactorization D p ↔ IsDirectedLocalMarkov D (configCondIndep hp) :=
  hasBayesianFactorization_iff_isDirectedLocalMarkov hp hD

/-- Bayesian factorization is equivalent to the ordered Markov property along `σ`. -/
theorem dagFactorizes_iff_orderedMarkov {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {D : Digraph V} {σ : Fin (Fintype.card V) ≃ V}
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (hD : D.IsAcyclic)
    (hσ : D.IsTopologicalOrdering σ) :
    HasBayesianFactorization D p ↔ IsOrderedMarkov D σ (configCondIndep hp) :=
  hasBayesianFactorization_iff_isOrderedMarkov hp hD hσ

/-- Directed global Markov with respect to `D` is equivalent to global Markov with respect to
ancestral moral graph separation `IsMoralGraphSeparated D`. -/
theorem isDirectedGlobalMarkov_iff_isMoralGraphSeparated {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) (I : Set V → Set V → Set V → Prop) :
    IsDirectedGlobalMarkov D I ↔
      ∀ ⦃A B C : Set V⦄, Disjoint A B → Disjoint A C → Disjoint B C →
        IsMoralGraphSeparated D A B C → I A B C := by
  simp only [isDirectedGlobalMarkov_iff, ← isDSeparated_def,
    dSeparated_iff_ancestralMoralSeparated hD]

/-- **Soundness of d-separation**: every d-separation `IsDSeparated D A B C` in an acyclic
digraph `D` implies conditional independence `configCondIndep hp A B C` for any distribution `p`
that factorizes over `D`. -/
theorem dSeparated_soundness {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
    [Fintype (∀ v, α v)] {D : Digraph V} {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hD : D.IsAcyclic) (hfac : HasBayesianFactorization D p) {A B C : Set V}
    (hdsep : IsDSeparated D A B C) :
    configCondIndep hp A B C :=
  (isDirectedGlobalMarkov_configCondIndep_iff_forall_dSeparated hp D).mp
    (hfac.isDirectedGlobalMarkov hp hD) hdsep

end FactorizationEquivalences

/-! ### 4. Verma–Pearl Structural and Distributional Markov Equivalence -/

section MarkovEquivalence

/-- Two digraphs `D₁` and `D₂` on `V` have the same undirected skeleton when their symmetrized
simple graphs coincide. -/
@[expose] def HaveSameSkeleton {V : Type*} (D₁ D₂ : Digraph V) : Prop :=
  D₁.toSimpleGraphInclusive = D₂.toSimpleGraphInclusive

/-- Definitional equality for `HaveSameSkeleton`. -/
lemma haveSameSkeleton_def {V : Type*} (D₁ D₂ : Digraph V) :
    HaveSameSkeleton D₁ D₂ = (D₁.toSimpleGraphInclusive = D₂.toSimpleGraphInclusive) := rfl

/-- Characterization of `HaveSameSkeleton`. -/
@[simp, grind =] theorem haveSameSkeleton_iff {V : Type*} {D₁ D₂ : Digraph V} :
    HaveSameSkeleton D₁ D₂ ↔ D₁.toSimpleGraphInclusive = D₂.toSimpleGraphInclusive := .rfl

/-- Reflexivity of `HaveSameSkeleton`. -/
theorem HaveSameSkeleton.refl {V : Type*} (D : Digraph V) : HaveSameSkeleton D D := rfl

/-- Symmetry of `HaveSameSkeleton`. -/
@[symm] theorem HaveSameSkeleton.symm {V : Type*} {D₁ D₂ : Digraph V}
    (h : HaveSameSkeleton D₁ D₂) : HaveSameSkeleton D₂ D₁ := Eq.symm h

/-- Transitivity of `HaveSameSkeleton`. -/
theorem HaveSameSkeleton.trans {V : Type*} {D₁ D₂ D₃ : Digraph V}
    (h₁₂ : HaveSameSkeleton D₁ D₂) (h₂₃ : HaveSameSkeleton D₂ D₃) :
    HaveSameSkeleton D₁ D₃ := Eq.trans h₁₂ h₂₃

/-- Edgewise characterization of `HaveSameSkeleton`. -/
theorem haveSameSkeleton_iff_adj_or_adj {V : Type*} {D₁ D₂ : Digraph V} :
    HaveSameSkeleton D₁ D₂ ↔
      ∀ u v : V, u ≠ v → (D₁.Adj u v ∨ D₁.Adj v u ↔ D₂.Adj u v ∨ D₂.Adj v u) := by
  rw [haveSameSkeleton_iff, SimpleGraph.ext_iff]
  constructor
  · intro h u v hne
    have huv := congr_fun (congr_fun h u) v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq, hne,
      not_false_eq_true, true_and, eq_iff_iff] at huv
    exact huv
  · intro h; ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq]
    exact and_congr_right fun hne ↦ h u v hne

/-- Two digraphs `D₁` and `D₂` on `V` have the same immoralities (unshielded colliders
`u → w ← v` with `u` and `v` non-adjacent). -/
@[expose] def HaveSameImmoralities {V : Type*} (D₁ D₂ : Digraph V) : Prop :=
  ∀ u w v : V, D₁.IsImmorality u w v ↔ D₂.IsImmorality u w v

/-- Definitional equality for `HaveSameImmoralities`. -/
lemma haveSameImmoralities_def {V : Type*} (D₁ D₂ : Digraph V) :
    HaveSameImmoralities D₁ D₂ = (∀ u w v : V, D₁.IsImmorality u w v ↔ D₂.IsImmorality u w v) :=
  rfl

/-- Characterization of `HaveSameImmoralities`. -/
@[grind =] theorem haveSameImmoralities_iff {V : Type*} {D₁ D₂ : Digraph V} :
    HaveSameImmoralities D₁ D₂ ↔ ∀ u w v : V, D₁.IsImmorality u w v ↔ D₂.IsImmorality u w v := .rfl

/-- Reflexivity of `HaveSameImmoralities`. -/
theorem HaveSameImmoralities.refl {V : Type*} (D : Digraph V) :
    HaveSameImmoralities D D := fun _ _ _ ↦ .rfl

/-- Symmetry of `HaveSameImmoralities`. -/
@[symm] theorem HaveSameImmoralities.symm {V : Type*} {D₁ D₂ : Digraph V}
    (h : HaveSameImmoralities D₁ D₂) : HaveSameImmoralities D₂ D₁ := fun u w v ↦ (h u w v).symm

/-- Transitivity of `HaveSameImmoralities`. -/
theorem HaveSameImmoralities.trans {V : Type*} {D₁ D₂ D₃ : Digraph V}
    (h₁₂ : HaveSameImmoralities D₁ D₂) (h₂₃ : HaveSameImmoralities D₂ D₃) :
    HaveSameImmoralities D₁ D₃ := fun u w v ↦ (h₁₂ u w v).trans (h₂₃ u w v)

/-- Two digraphs `D₁` and `D₂` on `V` are **Markov equivalent** when they induce identical
d-separation relations for all triples of vertex subsets. -/
@[expose] def IsMarkovEquivalent {V : Type*} (D₁ D₂ : Digraph V) : Prop :=
  ∀ A B S : Set V, IsDSeparated D₁ A B S ↔ IsDSeparated D₂ A B S

/-- Definitional equality for `IsMarkovEquivalent`. -/
lemma isMarkovEquivalent_def {V : Type*} (D₁ D₂ : Digraph V) :
    IsMarkovEquivalent D₁ D₂ = (∀ A B S : Set V, IsDSeparated D₁ A B S ↔ IsDSeparated D₂ A B S) :=
  rfl

/-- Characterization of `IsMarkovEquivalent`. -/
@[grind =] theorem isMarkovEquivalent_iff {V : Type*} {D₁ D₂ : Digraph V} :
    IsMarkovEquivalent D₁ D₂ ↔ ∀ A B S : Set V, IsDSeparated D₁ A B S ↔ IsDSeparated D₂ A B S :=
  .rfl

/-- Reflexivity of `IsMarkovEquivalent`. -/
theorem IsMarkovEquivalent.refl {V : Type*} (D : Digraph V) :
    IsMarkovEquivalent D D := fun _ _ _ ↦ .rfl

/-- Symmetry of `IsMarkovEquivalent`. -/
@[symm] theorem IsMarkovEquivalent.symm {V : Type*} {D₁ D₂ : Digraph V}
    (h : IsMarkovEquivalent D₁ D₂) : IsMarkovEquivalent D₂ D₁ := fun A B S ↦ (h A B S).symm

/-- Transitivity of `IsMarkovEquivalent`. -/
theorem IsMarkovEquivalent.trans {V : Type*} {D₁ D₂ D₃ : Digraph V}
    (h₁₂ : IsMarkovEquivalent D₁ D₂) (h₂₃ : IsMarkovEquivalent D₂ D₃) :
    IsMarkovEquivalent D₁ D₃ := fun A B S ↦ (h₁₂ A B S).trans (h₂₃ A B S)

section VermaPearlHelpers

private lemma adj_or_adj_iff_not_exists_dSeparated {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) {u v : V} (huv : u ≠ v) :
    (D.Adj u v ∨ D.Adj v u) ↔
      ¬ ∃ S : Set V, u ∉ S ∧ v ∉ S ∧ IsDSeparated D {u} {v} S := by
  constructor
  · rintro hadj ⟨S, huS, hvS, hsep⟩
    have hadj' : D.toSimpleGraphInclusive.Adj u v := by
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      exact ⟨huv, hadj⟩
    have htrail : IsActiveTrail D S (.cons hadj' .nil) := by
      refine ⟨?_, ?_⟩
      · rw [Digraph.isActiveWalk_iff]
        exact ⟨huS, hvS, fun k hk ↦ by simp at hk⟩
      · simp [SimpleGraph.Walk.isPath_def, huv]
    exact hsep (Set.mem_singleton u) (Set.mem_singleton v) (.cons hadj' .nil) htrail
  · intro hnot
    by_contra hno
    push Not at hno
    by_cases hdesc : ReflTransGen D.Adj u v
    · have hndesc_u : u ∈ D.nonDescendants v := by
        rw [Digraph.mem_nonDescendants_iff]
        intro hv_u
        rcases Relation.ReflTransGen.cases_head hdesc with rfl | ⟨w, huw, hwv⟩
        · exact huv rfl
        · exact (Digraph.isAcyclic_iff.mp hD) u
            (Relation.TransGen.head' huw (Relation.ReflTransGen.trans hwv hv_u))
      have hsep : IsDSeparated D {u} {v} (D.inNeighborSet v) :=
        ((hD.dSeparated_singleton_nonDescendants v).symm.mono_left
          (fun _ hx ↦ by rcases hx with rfl; exact ⟨hndesc_u, hno.1⟩))
      exact hnot ⟨D.inNeighborSet v, hno.1, hD.isLoopless.not_adj_self v, hsep⟩
    · have hndesc_v : v ∈ D.nonDescendants u := hdesc
      have hsep : IsDSeparated D {u} {v} (D.inNeighborSet u) :=
        (hD.dSeparated_singleton_nonDescendants u).mono_right
          (fun _ hx ↦ by rcases hx with rfl; exact ⟨hndesc_v, hno.2⟩)
      exact hnot ⟨D.inNeighborSet u, hD.isLoopless.not_adj_self u, hno.2, hsep⟩

private lemma haveSameSkeleton_of_isMarkovEquivalent {V : Type*} {D₁ D₂ : Digraph V}
    (hD₁ : D₁.IsAcyclic) (hD₂ : D₂.IsAcyclic) (hME : IsMarkovEquivalent D₁ D₂) :
    HaveSameSkeleton D₁ D₂ := by
  rw [haveSameSkeleton_iff_adj_or_adj]
  intro u v huv
  rw [adj_or_adj_iff_not_exists_dSeparated hD₁ huv,
    adj_or_adj_iff_not_exists_dSeparated hD₂ huv]
  simp only [hME {u} {v}]

private lemma isImmorality_iff_not_exists_dSeparated_of_skeleton {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) {u w v : V} (huv : u ≠ v)
    (huw : D.Adj u w ∨ D.Adj w u) (hvw : D.Adj v w ∨ D.Adj w v)
    (hno_uv : ¬ D.Adj u v ∧ ¬ D.Adj v u) :
    D.IsImmorality u w v ↔
      ¬ ∃ S : Set V, u ∉ S ∧ v ∉ S ∧ w ∈ S ∧ IsDSeparated D {u} {v} S := by
  rw [Digraph.isImmorality_iff]
  constructor
  · rintro ⟨_, h1, h2, _, _⟩ ⟨S, huS, hvS, hwS, hsep⟩
    have h1' : D.toSimpleGraphInclusive.Adj u w := by
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      exact ⟨hD.isLoopless.ne_of_adj h1, .inl h1⟩
    have h2' : D.toSimpleGraphInclusive.Adj w v := by
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      exact ⟨(hD.isLoopless.ne_of_adj h2).symm, .inr h2⟩
    have htrail : IsActiveTrail D S (.cons h1' (.cons h2' .nil)) := by
      refine ⟨?_, ?_⟩
      · rw [Digraph.isActiveWalk_iff]
        refine ⟨huS, hvS, fun k hk ↦ ?_⟩
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        dsimp only [SimpleGraph.Walk.getVert, SimpleGraph.Walk.getVert_zero]
        exact ⟨fun _ ↦ D.subset_ancestralClosure S hwS, fun hnot ↦ False.elim (hnot ⟨h1, h2⟩)⟩
      · simp [SimpleGraph.Walk.isPath_def, huv, hD.isLoopless.ne_of_adj h1,
          (hD.isLoopless.ne_of_adj h2).symm]
    exact hsep (Set.mem_singleton u) (Set.mem_singleton v) (.cons h1' (.cons h2' .nil)) htrail
  · intro hnot
    by_contra hnot_imm
    have hnot_both : ¬ (D.Adj u w ∧ D.Adj v w) :=
      fun hboth ↦ hnot_imm ⟨huv, hboth.1, hboth.2, hno_uv.1, hno_uv.2⟩
    by_cases hdesc : ReflTransGen D.Adj u v
    · have hndesc_u : u ∈ D.nonDescendants v := by
        rw [Digraph.mem_nonDescendants_iff]
        intro hv_u
        rcases Relation.ReflTransGen.cases_head hdesc with rfl | ⟨z, huz, hzv⟩
        · exact huv rfl
        · exact (Digraph.isAcyclic_iff.mp hD) u
            (Relation.TransGen.head' huz (Relation.ReflTransGen.trans hzv hv_u))
      have hwv : D.Adj w v := by
        refine hvw.resolve_left fun hvw' ↦ ?_
        have h_uw : ReflTransGen D.Adj u w := hdesc.tail hvw'
        have h_not_wu : ¬ D.Adj w u := fun hwu ↦
          (Digraph.isAcyclic_iff.mp hD) u (Relation.TransGen.tail' h_uw hwu)
        exact hnot_both ⟨huw.resolve_right h_not_wu, hvw'⟩
      have hsep : IsDSeparated D {u} {v} (D.inNeighborSet v) :=
        ((hD.dSeparated_singleton_nonDescendants v).symm.mono_left
          (fun _ hx ↦ by rcases hx with rfl; exact ⟨hndesc_u, hno_uv.1⟩))
      exact hnot ⟨D.inNeighborSet v, hno_uv.1, hD.isLoopless.not_adj_self v, hwv, hsep⟩
    · have hwu : D.Adj w u := by
        refine huw.resolve_left fun huw' ↦ ?_
        have hwv' : D.Adj w v := hvw.resolve_left fun hvw' ↦ hnot_both ⟨huw', hvw'⟩
        exact hdesc (Relation.ReflTransGen.single huw' |>.tail hwv')
      have hsep : IsDSeparated D {u} {v} (D.inNeighborSet u) :=
        (hD.dSeparated_singleton_nonDescendants u).mono_right
          (fun _ hx ↦ by rcases hx with rfl; exact ⟨hdesc, hno_uv.2⟩)
      exact hnot ⟨D.inNeighborSet u, hD.isLoopless.not_adj_self u, hno_uv.2, hwu, hsep⟩

private lemma haveSameImmoralities_of_isMarkovEquivalent {V : Type*} {D₁ D₂ : Digraph V}
    (hD₁ : D₁.IsAcyclic) (hD₂ : D₂.IsAcyclic) (hME : IsMarkovEquivalent D₁ D₂) :
    HaveSameImmoralities D₁ D₂ := by
  have hskel := haveSameSkeleton_of_isMarkovEquivalent hD₁ hD₂ hME
  rw [haveSameSkeleton_iff_adj_or_adj] at hskel
  intro u w v
  by_cases huv : u = v
  · simp [Digraph.isImmorality_iff, huv]
  by_cases huw_ne : u = w
  · simp [Digraph.isImmorality_iff, huw_ne, hD₁.isLoopless.not_adj_self,
      hD₂.isLoopless.not_adj_self]
  by_cases hvw_ne : v = w
  · simp [Digraph.isImmorality_iff, hvw_ne, hD₁.isLoopless.not_adj_self,
      hD₂.isLoopless.not_adj_self]
  constructor
  · intro himm
    have h1 := (Digraph.isImmorality_iff.mp himm)
    have huw₂ : D₂.Adj u w ∨ D₂.Adj w u := (hskel u w huw_ne).mp (.inl h1.2.1)
    have hvw₂ : D₂.Adj v w ∨ D₂.Adj w v := (hskel v w hvw_ne).mp (.inl h1.2.2.1)
    have hno_uv₂ : ¬ D₂.Adj u v ∧ ¬ D₂.Adj v u := by
      have h := (hskel u v huv).not.mp (not_or.mpr ⟨h1.2.2.2.1, h1.2.2.2.2⟩)
      exact not_or.mp h
    rw [isImmorality_iff_not_exists_dSeparated_of_skeleton hD₁ huv (.inl h1.2.1)
      (.inl h1.2.2.1) ⟨h1.2.2.2.1, h1.2.2.2.2⟩] at himm
    rw [isImmorality_iff_not_exists_dSeparated_of_skeleton hD₂ huv huw₂ hvw₂ hno_uv₂]
    simpa only [hME {u} {v}] using himm
  · intro himm
    have h2 := (Digraph.isImmorality_iff.mp himm)
    have huw₁ : D₁.Adj u w ∨ D₁.Adj w u := (hskel u w huw_ne).mpr (.inl h2.2.1)
    have hvw₁ : D₁.Adj v w ∨ D₁.Adj w v := (hskel v w hvw_ne).mpr (.inl h2.2.2.1)
    have hno_uv₁ : ¬ D₁.Adj u v ∧ ¬ D₁.Adj v u := by
      have h := (hskel u v huv).symm.not.mp (not_or.mpr ⟨h2.2.2.2.1, h2.2.2.2.2⟩)
      exact not_or.mp h
    rw [isImmorality_iff_not_exists_dSeparated_of_skeleton hD₂ huv (.inl h2.2.1)
      (.inl h2.2.2.1) ⟨h2.2.2.2.1, h2.2.2.2.2⟩] at himm
    rw [isImmorality_iff_not_exists_dSeparated_of_skeleton hD₁ huv huw₁ hvw₁ hno_uv₁]
    simpa only [hME {u} {v}] using himm

/-- An edge `u → v` in `D` is covered if `pa_D(v) = {u} ∪ pa_D(u)`. -/
private def IsCoveredEdge {V : Type*} (D : Digraph V) (u v : V) : Prop :=
  D.Adj u v ∧ ∀ w : V, w ≠ u → (D.Adj w v ↔ D.Adj w u)

/-- Reversing the single directed edge `(u, v)` in `D`. -/
private def reverseEdge {V : Type*} (D : Digraph V) (u v : V) : Digraph V where
  Adj x y := (x = v ∧ y = u) ∨ (¬ (x = u ∧ y = v) ∧ D.Adj x y)

private lemma reverseEdge_haveSameSkeleton {V : Type*} {D : Digraph V} {u v : V}
    (hadj : D.Adj u v) :
    HaveSameSkeleton D (reverseEdge D u v) := by
  rw [haveSameSkeleton_iff_adj_or_adj]
  intro x y _
  simp only [reverseEdge]
  constructor
  · rintro (h | h)
    · by_cases hxu : x = u ∧ y = v
      · exact .inr (.inl ⟨hxu.2, hxu.1⟩)
      · exact .inl (.inr ⟨hxu, h⟩)
    · by_cases hyu : y = u ∧ x = v
      · exact .inl (.inl ⟨hyu.2, hyu.1⟩)
      · exact .inr (.inr ⟨hyu, h⟩)
  · rintro ((⟨rfl, rfl⟩ | ⟨_, h⟩) | (⟨rfl, rfl⟩ | ⟨_, h⟩))
    · exact .inr hadj
    · exact .inl h
    · exact .inl hadj
    · exact .inr h

private lemma reverseEdge_reverseEdge {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) {u v : V} (hadj : D.Adj u v) :
    reverseEdge (reverseEdge D u v) v u = D := by
  ext x y; simp only [reverseEdge]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨hnot, (⟨rfl, rfl⟩ | ⟨_, h⟩)⟩)
    · exact hadj
    · exact False.elim (hnot ⟨rfl, rfl⟩)
    · exact h
  · intro h
    by_cases hvu : x = v ∧ y = u
    · exact False.elim (hD.isOriented.not_adj_symm hadj (hvu.1 ▸ hvu.2 ▸ h))
    · by_cases huv : x = u ∧ y = v
      · exact .inl huv
      · exact .inr ⟨hvu, .inr ⟨huv, h⟩⟩

private lemma reverseEdge_isCoveredEdge {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) {u v : V} (hcov : IsCoveredEdge D u v) :
    IsCoveredEdge (reverseEdge D u v) v u := by
  refine ⟨.inl ⟨rfl, rfl⟩, fun w hwv ↦ ?_⟩
  simp only [reverseEdge]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨_, hwu⟩)
    · exact False.elim (hwv rfl)
    · have hwu_ne : w ≠ u := hD.isLoopless.ne_of_adj hwu
      exact .inr ⟨fun ⟨h1, _⟩ ↦ hwu_ne h1, (hcov.2 w hwu_ne).mpr hwu⟩
  · rintro (⟨rfl, _⟩ | ⟨hnot, hwv_adj⟩)
    · exact False.elim (hwv rfl)
    · have hwu_ne : w ≠ u := fun h ↦ hnot (by simp [h])
      exact .inr ⟨fun ⟨h1, _⟩ ↦ hwu_ne h1, (hcov.2 w hwu_ne).mp hwv_adj⟩

private lemma not_transGen_without_uv {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) {u v : V} (hcov : IsCoveredEdge D u v) :
    ¬ TransGen (fun x y ↦ ¬ (x = u ∧ y = v) ∧ D.Adj x y) u v := by
  intro h
  cases h with
  | single h1 => exact h1.1 ⟨rfl, rfl⟩
  | tail h_uw h_wv =>
    rename_i w
    have hwu : w ≠ u := fun heq ↦ h_wv.1 ⟨heq, rfl⟩
    exact hD.not_transGen_self u
      ((TransGen.mono (fun _ _ (h : _ ∧ _) ↦ h.2) _ _ h_uw).tail ((hcov.2 w hwu).mp h_wv.2))

private lemma transGen_reverseEdge_split {V : Type*} {D : Digraph V} {u v x y : V}
    (h : TransGen (reverseEdge D u v).Adj x y) :
    let R := fun a b ↦ ¬ (a = u ∧ b = v) ∧ D.Adj a b
    TransGen R x y ∨ ((x = v ∨ TransGen R x v) ∧ (y = u ∨ TransGen R u y)) := by
  intro R
  induction h with
  | single hxy =>
    rcases hxy with ⟨rfl, rfl⟩ | hR
    · exact .inr ⟨.inl rfl, .inl rfl⟩
    · exact .inl (.single hR)
  | @tail b c _ hbc ih =>
    rcases ih with hxb | ⟨hx, hb⟩
    · rcases hbc with ⟨rfl, rfl⟩ | hR
      · exact .inr ⟨.inr hxb, .inl rfl⟩
      · exact .inl (hxb.tail hR)
    · rcases hbc with ⟨rfl, rfl⟩ | hR
      · exact .inr ⟨hx, .inl rfl⟩
      · rcases hb with rfl | hub
        · exact .inr ⟨hx, .inr (.single hR)⟩
        · exact .inr ⟨hx, .inr (hub.tail hR)⟩

private lemma reverseEdge_isAcyclic {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) {u v : V} (hcov : IsCoveredEdge D u v) :
    (reverseEdge D u v).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro x hxx
  rcases transGen_reverseEdge_split hxx with hR | ⟨hx_v, hx_u⟩
  · exact hD.not_transGen_self x (TransGen.mono (fun _ _ (h : _ ∧ _) ↦ h.2) _ _ hR)
  · rcases hx_v with rfl | hxv <;> rcases hx_u with h_eq | hux
    · exact hD.isLoopless.ne_of_adj hcov.1 h_eq.symm
    · exact not_transGen_without_uv hD hcov hux
    · subst h_eq; exact not_transGen_without_uv hD hcov hxv
    · exact not_transGen_without_uv hD hcov (hux.trans hxv)

private lemma transGen_cases_of_reverseEdge {V : Type*} {D : Digraph V} {u v x y : V}
    (h : TransGen D.Adj x y) :
    TransGen (reverseEdge D u v).Adj x y ∨
      ((x = u ∨ TransGen (reverseEdge D u v).Adj x u) ∧
       (y = v ∨ TransGen (reverseEdge D u v).Adj v y) ∧
       ReflTransGen D.Adj v y) := by
  induction h with
  | @single b hxy =>
    by_cases hxu : x = u ∧ b = v
    · exact .inr ⟨.inl hxu.1, .inl hxu.2, hxu.2 ▸ .refl⟩
    · exact .inl (.single (.inr ⟨hxu, hxy⟩))
  | @tail b c _ hbc ih =>
    by_cases hbc_uv : b = u ∧ c = v
    · rcases ih with hxb | ⟨hx, _, _⟩
      · exact .inr ⟨.inr (hbc_uv.1 ▸ hxb), .inl hbc_uv.2, hbc_uv.2 ▸ .refl⟩
      · exact .inr ⟨hx, .inl hbc_uv.2, hbc_uv.2 ▸ .refl⟩
    · have hbc' : (reverseEdge D u v).Adj b c := .inr ⟨hbc_uv, hbc⟩
      rcases ih with hxb | ⟨hx, hb, hvb_D⟩
      · exact .inl (hxb.tail hbc')
      · rcases hb with rfl | hvb
        · exact .inr ⟨hx, .inr (.single hbc'), hvb_D.tail hbc⟩
        · exact .inr ⟨hx, .inr (hvb.tail hbc'), hvb_D.tail hbc⟩

private lemma ancestralClosure_diff_subset {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) {u v : V} (hcov : IsCoveredEdge D u v) (U : Set V) :
    D.ancestralClosure U \ (reverseEdge D u v).ancestralClosure U ⊆ {u} := by
  intro z ⟨⟨s, hs, hzs⟩, hz_not⟩
  rw [Set.mem_singleton_iff]
  rcases Relation.ReflTransGen.cases_head hzs with rfl | ⟨w, hzw, hws⟩
  · exact False.elim (hz_not ⟨z, hs, .refl⟩)
  · rcases transGen_cases_of_reverseEdge (u := u) (v := v) (Relation.TransGen.head' hzw hws) with
      h1 | ⟨hz_u, hs_v, _⟩
    · exact False.elim (hz_not ⟨s, hs, h1.to_reflTransGen⟩)
    · have hv_anc : v ∈ (reverseEdge D u v).ancestralClosure U :=
        ⟨s, hs, hs_v.elim (fun h ↦ h ▸ .refl) fun h ↦ h.to_reflTransGen⟩
      rcases hz_u with rfl | hzu
      · rfl
      · exfalso; apply hz_not
        have hstep : ∀ b, (reverseEdge D u v).Adj b u →
            b ∈ (reverseEdge D u v).ancestralClosure U := by
          rintro b (⟨rfl, _⟩ | ⟨_, hbu⟩)
          · exact hv_anc
          · have hbu_ne : b ≠ u := hD.isLoopless.ne_of_adj hbu
            exact ((reverseEdge D u v).isAncestral_ancestralClosure U)
              (.inr ⟨fun ⟨h1, _⟩ ↦ hbu_ne h1, (hcov.2 b hbu_ne).mpr hbu⟩) hv_anc
        cases hzu with
        | single h_zu => exact hstep z h_zu
        | tail h_zb h_bu =>
          obtain ⟨t, ht, hbt⟩ := hstep _ h_bu
          exact ⟨t, ht, h_zb.to_reflTransGen.trans hbt⟩

private lemma reverseEdge_haveSameImmoralities {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) {u v : V} (hcov : IsCoveredEdge D u v) :
    HaveSameImmoralities D (reverseEdge D u v) := by
  intro x z y
  simp only [Digraph.isImmorality_iff, reverseEdge]
  constructor
  · rintro ⟨hxy, hxz, hyz, hno1, hno2⟩
    have hxz_ne : ¬ (x = u ∧ z = v) := by rintro ⟨rfl, rfl⟩; exact hno2 ((hcov.2 y hxy.symm).mp hyz)
    have hyz_ne : ¬ (y = u ∧ z = v) := by rintro ⟨rfl, rfl⟩; exact hno1 ((hcov.2 x hxy).mp hxz)
    refine ⟨hxy, .inr ⟨hxz_ne, hxz⟩, .inr ⟨hyz_ne, hyz⟩,
      fun | .inl ⟨rfl, rfl⟩ => hno2 hcov.1 | .inr ⟨_, h⟩ => hno1 h,
      fun | .inl ⟨rfl, rfl⟩ => hno1 hcov.1 | .inr ⟨_, h⟩ => hno2 h⟩
  · rintro ⟨hxy, hxz', hyz', hno1', hno2'⟩
    have hxz : D.Adj x z := by
      rcases hxz' with ⟨h1, h2⟩ | ⟨_, h⟩
      · subst h1; subst h2
        have hyu : D.Adj y z := (hyz'.resolve_left fun ⟨h1, _⟩ ↦ hxy h1.symm).2
        have hyu_ne : y ≠ z := hD.isLoopless.ne_of_adj hyu
        exact False.elim (hno2' (.inr ⟨fun ⟨h1, _⟩ ↦ hyu_ne h1, (hcov.2 y hyu_ne).mpr hyu⟩))
      · exact h
    have hyz : D.Adj y z := by
      rcases hyz' with ⟨h1, h2⟩ | ⟨_, h⟩
      · subst h1; subst h2
        have hxu : D.Adj x z := (hxz'.resolve_left fun ⟨h1, _⟩ ↦ hxy h1).2
        have hxu_ne : x ≠ z := hD.isLoopless.ne_of_adj hxu
        exact False.elim (hno1' (.inr ⟨fun ⟨h1, _⟩ ↦ hxu_ne h1, (hcov.2 x hxu_ne).mpr hxu⟩))
      · exact h
    refine ⟨hxy, hxz, hyz, ?_, ?_⟩
    · intro hxy_adj; by_cases heq : x = u ∧ y = v
      · exact hno2' (.inl ⟨heq.2, heq.1⟩)
      · exact hno1' (.inr ⟨heq, hxy_adj⟩)
    · intro hyx_adj; by_cases heq : y = u ∧ x = v
      · exact hno1' (.inl ⟨heq.2, heq.1⟩)
      · exact hno2' (.inr ⟨heq, hyx_adj⟩)

private lemma moralGraph_le_reverseEdge {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) {u v : V} (hcov : IsCoveredEdge D u v) :
    D.moralGraph ≤ (reverseEdge D u v).moralGraph := by
  have huv : u ≠ v := hD.isLoopless.ne_of_adj hcov.1
  intro x y hxy; rw [Digraph.moralGraph_adj] at hxy ⊢; refine ⟨hxy.1, ?_⟩
  rcases hxy.2 with h1 | h2 | ⟨c, hxc, hyc⟩
  · rcases (haveSameSkeleton_iff_adj_or_adj.mp (reverseEdge_haveSameSkeleton hcov.1) x y hxy.1).mp
      (.inl h1) with h1' | h2'
    · exact .inl h1'
    · exact .inr (.inl h2')
  · rcases (haveSameSkeleton_iff_adj_or_adj.mp (reverseEdge_haveSameSkeleton hcov.1) x y hxy.1).mp
      (.inr h2) with h1' | h2'
    · exact .inl h1'
    · exact .inr (.inl h2')
  · by_cases hcv : c = v
    · subst hcv
      by_cases hxu : x = u
      · subst hxu
        exact .inr (.inl (.inr ⟨fun ⟨h1, _⟩ ↦ hxy.1.symm h1, (hcov.2 y hxy.1.symm).mp hyc⟩))
      · by_cases hyu : y = u
        · subst hyu; exact .inl (.inr ⟨fun ⟨h1, _⟩ ↦ hxy.1 h1, (hcov.2 x hxy.1).mp hxc⟩)
        · exact .inr (.inr ⟨u, .inr ⟨fun ⟨_, h2⟩ ↦ huv h2, (hcov.2 x hxu).mp hxc⟩,
            .inr ⟨fun ⟨_, h2⟩ ↦ huv h2, (hcov.2 y hyu).mp hyc⟩⟩)
    · exact .inr (.inr ⟨c, .inr ⟨fun ⟨_, h2⟩ ↦ hcv h2, hxc⟩, .inr ⟨fun ⟨_, h2⟩ ↦ hcv h2, hyc⟩⟩)

private lemma reverseEdge_moralGraph {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) {u v : V} (hcov : IsCoveredEdge D u v) :
    (reverseEdge D u v).moralGraph = D.moralGraph := by
  apply le_antisymm _ (moralGraph_le_reverseEdge hD hcov)
  have hle := moralGraph_le_reverseEdge (reverseEdge_isAcyclic hD hcov)
    (reverseEdge_isCoveredEdge hD hcov)
  rwa [reverseEdge_reverseEdge hD hcov.1] at hle

private lemma exists_walk_avoid_simplicial {W : Type*} {G : SimpleGraph W} {u : W}
    (hcl : G.IsClique (G.neighborSet u)) :
    ∀ {a b : W} (p : G.Walk a b), a ≠ u → b ≠ u →
      ∃ q : G.Walk a b, ∀ w ∈ q.support, w ≠ u ∧ w ∈ p.support
  | _, _, .nil, ha, _ => ⟨.nil, fun w hw ↦ by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst hw; exact ⟨ha, List.mem_singleton.mpr rfl⟩⟩
  | x, _, .cons (v := y) hxy rest, hx, hz => by
    by_cases hyu : y = u
    · subst hyu
      cases rest with
      | nil => exact False.elim (hz rfl)
      | @cons _ w _ hyw rest2 =>
        obtain ⟨q, hq⟩ := exists_walk_avoid_simplicial hcl rest2 hyw.ne.symm hz
        by_cases hxw : x = w
        · subst hxw
          exact ⟨q, fun t ht ↦ ⟨(hq t ht).1,
            List.mem_cons_of_mem x (List.mem_cons_of_mem y (hq t ht).2)⟩⟩
        · refine ⟨.cons (hcl hxy.symm hyw hxw) q, fun t ht ↦ ?_⟩
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
          rcases ht with rfl | ht'
          · exact ⟨hx, List.mem_cons_self⟩
          · exact ⟨(hq t ht').1, List.mem_cons_of_mem x (List.mem_cons_of_mem y (hq t ht').2)⟩
    · obtain ⟨q, hq⟩ := exists_walk_avoid_simplicial hcl rest hyu hz
      refine ⟨.cons hxy q, fun t ht ↦ ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | ht'
      · exact ⟨hx, List.mem_cons_self⟩
      · exact ⟨(hq t ht').1, List.mem_cons_of_mem x (hq t ht').2⟩

private def liftWalkNe {W : Type*} {G : SimpleGraph W} {u : W} :
    ∀ {a b : W} (q : G.Walk a b), (∀ w ∈ q.support, w ≠ u) →
      ∀ (ha : a ≠ u) (hb : b ≠ u), (G.induce {w : W | w ≠ u}).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | x, _, .cons (v := y) hxy rest, hq, _, hb =>
    .cons (v := ⟨y, hq y (List.mem_cons_of_mem x rest.start_mem_support)⟩)
      (by simpa [SimpleGraph.comap_adj] using hxy)
      (liftWalkNe rest (fun w hw ↦ hq w (List.mem_cons_of_mem x hw))
        (hq y (List.mem_cons_of_mem x rest.start_mem_support)) hb)

private lemma mem_support_of_liftWalkNe {W : Type*} {G : SimpleGraph W} {u : W} :
    ∀ {a b : W} (q : G.Walk a b) (hq : ∀ w ∈ q.support, w ≠ u)
      (ha : a ≠ u) (hb : b ≠ u) (w' : {w : W | w ≠ u}),
      w' ∈ (liftWalkNe q hq ha hb).support → w'.1 ∈ q.support
  | _, _, .nil, _, _, _, w', hw' => by
    simp only [liftWalkNe, SimpleGraph.Walk.support_nil, List.mem_singleton] at hw' ⊢
    exact congrArg Subtype.val hw'
  | x, _, .cons (v := y) hxy rest, hq, ha, hb, w', hw' => by
    simp only [liftWalkNe, SimpleGraph.Walk.support_cons, List.mem_cons] at hw' ⊢
    rcases hw' with rfl | hw''
    · exact .inl rfl
    · exact .inr (mem_support_of_liftWalkNe rest _ _ hb w' hw'')

private lemma separates_iff_induce_ne {W : Type*} {G : SimpleGraph W} {u : W}
    {A B S : Set W} (huA : u ∉ A) (huB : u ∉ B)
    (hcl : G.IsClique (G.neighborSet u)) :
    G.SetSeparates A B S ↔
      (G.induce {w : W | w ≠ u}).SetSeparates
        (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' S) := by
  rw [SimpleGraph.setSeparates_iff, SimpleGraph.setSeparates_iff]
  constructor
  · intro h ⟨a, _⟩ ha ⟨b, _⟩ hb p
    obtain ⟨w, hw_supp, hwS⟩ := h ha hb (p.map (SimpleGraph.Embedding.induce (G := G) _).toHom)
    have hw_map : w ∈ p.support.map
        (SimpleGraph.Embedding.induce (G := G) {w : W | w ≠ u}).toHom := by
      rwa [← SimpleGraph.Walk.support_map]
    obtain ⟨w', hw'_supp, rfl⟩ := List.mem_map.mp hw_map
    exact ⟨w', hw'_supp, hwS⟩
  · intro h a ha b hb p
    have haU : a ≠ u := fun h_eq ↦ huA (h_eq ▸ ha)
    have hbU : b ≠ u := fun h_eq ↦ huB (h_eq ▸ hb)
    obtain ⟨q, hq⟩ := exists_walk_avoid_simplicial hcl p haU hbU
    obtain ⟨w', hw'_supp, hw'S⟩ :=
      h (a := ⟨a, haU⟩) ha (b := ⟨b, hbU⟩) hb (liftWalkNe q (fun w hw ↦ (hq w hw).1) haU hbU)
    exact ⟨w'.1, (hq w'.1 (mem_support_of_liftWalkNe q _ haU hbU w' hw'_supp)).2, hw'S⟩

private lemma isMoralGraphSeparated_of_ancestralClosure_eq {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) {u v : V} (hcov : IsCoveredEdge D u v) {A B S : Set V}
    (hanc_eq : (reverseEdge D u v).ancestralClosure (A ∪ B ∪ S) =
      D.ancestralClosure (A ∪ B ∪ S)) :
    IsMoralGraphSeparated D A B S ↔ IsMoralGraphSeparated (reverseEdge D u v) A B S := by
  rw [isMoralGraphSeparated_iff, isMoralGraphSeparated_iff, hanc_eq]
  set Anc := D.ancestralClosure (A ∪ B ∪ S)
  have hmg : ((reverseEdge D u v).induce Anc).moralGraph = (D.induce Anc).moralGraph := by
    by_cases hv : v ∈ Anc
    · have hu : u ∈ Anc := (D.isAncestral_ancestralClosure (A ∪ B ∪ S)) hcov.1 hv
      have hcov_ind : IsCoveredEdge (D.induce Anc) ⟨u, hu⟩ ⟨v, hv⟩ :=
        ⟨(Digraph.induce_adj ..).mpr hcov.1, fun w hw ↦ by
          rw [Digraph.induce_adj, Digraph.induce_adj]
          exact hcov.2 w.1 (fun h ↦ hw (Subtype.ext h))⟩
      have hind_eq : (reverseEdge D u v).induce Anc =
          reverseEdge (D.induce Anc) ⟨u, hu⟩ ⟨v, hv⟩ := by
        ext a b; simp only [Digraph.induce_adj, reverseEdge, Subtype.ext_iff]
      rw [hind_eq]; exact reverseEdge_moralGraph (hD.induce Anc) hcov_ind
    · have hind_eq : (reverseEdge D u v).induce Anc = D.induce Anc := by
        ext a b; simp only [Digraph.induce_adj, reverseEdge]
        exact ⟨fun | .inl ⟨h1, _⟩ => False.elim (hv (h1 ▸ a.2)) | .inr ⟨_, h⟩ => h,
          fun h ↦ .inr ⟨fun ⟨_, h2⟩ ↦ hv (h2 ▸ b.2), h⟩⟩
      rw [hind_eq]
  rw [hmg]

private lemma isMoralGraphSeparated_of_insert_u {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) {u v : V} (hcov : IsCoveredEdge D u v) {A B S : Set V}
    (hu_mem : u ∈ D.ancestralClosure (A ∪ B ∪ S))
    (hu_not : u ∉ (reverseEdge D u v).ancestralClosure (A ∪ B ∪ S)) :
    IsMoralGraphSeparated D A B S ↔ IsMoralGraphSeparated (reverseEdge D u v) A B S := by
  have hD' : (reverseEdge D u v).IsAcyclic := reverseEdge_isAcyclic hD hcov
  set Anc := D.ancestralClosure (A ∪ B ∪ S)
  set Anc' := (reverseEdge D u v).ancestralClosure (A ∪ B ∪ S)
  have hu_not_U : u ∉ A ∪ B ∪ S :=
    fun h ↦ hu_not ((reverseEdge D u v).subset_ancestralClosure _ h)
  have hv_both : v ∈ Anc' ∧ v ∈ Anc := by
    obtain ⟨s, hs, hus⟩ := hu_mem
    rcases Relation.ReflTransGen.cases_head hus with rfl | ⟨w, huw, hws⟩
    · exact False.elim (hu_not_U hs)
    · rcases transGen_cases_of_reverseEdge (u := u) (v := v) (Relation.TransGen.head' huw hws) with
        h1 | ⟨_, hs_v, hvs_D⟩
      · exact False.elim (hu_not ⟨s, hs, h1.to_reflTransGen⟩)
      · exact ⟨⟨s, hs, hs_v.elim (fun h ↦ h ▸ .refl) fun h ↦ h.to_reflTransGen⟩, ⟨s, hs, hvs_D⟩⟩
  have hAnc_eq : Anc = insert u Anc' := by
    ext z
    refine ⟨fun hz ↦ by_cases Or.inl fun hzu ↦ Or.inr (by_contra fun hz' ↦
      hzu (ancestralClosure_diff_subset hD hcov _ ⟨hz, hz'⟩)), ?_⟩
    rintro (rfl | hz')
    · exact hu_mem
    · by_contra hz
      have hrev_diff := ancestralClosure_diff_subset hD' (reverseEdge_isCoveredEdge hD hcov)
        (A ∪ B ∪ S)
      rw [reverseEdge_reverseEdge hD hcov.1] at hrev_diff
      exact hz (hrev_diff ⟨hz', hz⟩ ▸ hv_both.2)
  have hcl : ((D.induce Anc).moralGraph).IsClique
      (((D.induce Anc).moralGraph).neighborSet ⟨u, hu_mem⟩) := by
    refine ((D.induce Anc).isClique_moralGraph_insert_inNeighborSet ⟨v, hv_both.2⟩).subset ?_
    rintro ⟨w, hw⟩ hwu
    rw [SimpleGraph.mem_neighborSet, Digraph.moralGraph_adj] at hwu
    have hwu_ne : w ≠ u := fun h ↦ hwu.1 (Subtype.ext h.symm)
    have hno_child : ∀ c ∈ Anc', c ≠ v → ¬ D.Adj u c := fun c hc hcv huc ↦
      hu_not (Digraph.isAncestral_ancestralClosure (reverseEdge D u v) (A ∪ B ∪ S)
        (.inr ⟨fun ⟨_, h2⟩ ↦ hcv h2, huc⟩) hc)
    rw [Set.mem_insert_iff, Subtype.mk.injEq, Digraph.mem_inNeighborSet_iff, Digraph.induce_adj]
    rcases hwu.2 with h1 | h2 | ⟨⟨c, hc⟩, huc, hwc⟩
    · rw [Digraph.induce_adj] at h1
      by_cases hwv : w = v
      · exact Or.inl hwv
      · exact False.elim (hno_child w ((hAnc_eq ▸ hw).resolve_left hwu_ne) hwv h1)
    · rw [Digraph.induce_adj] at h2; exact Or.inr ((hcov.2 w hwu_ne).mpr h2)
    · rw [Digraph.induce_adj] at huc hwc
      by_cases hcv : c = v
      · exact Or.inr (hcv ▸ hwc)
      · have hcu : c ≠ u := fun h ↦ hD.isLoopless.not_adj_self u (h ▸ huc)
        exact False.elim (hno_child c ((hAnc_eq ▸ hc).resolve_left hcu) hcv huc)
  rw [isMoralGraphSeparated_iff, isMoralGraphSeparated_iff]
  change (D.induce Anc).moralGraph.SetSeparates (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B)
      (Subtype.val ⁻¹' S) ↔
    ((reverseEdge D u v).induce Anc').moralGraph.SetSeparates (Subtype.val ⁻¹' A)
      (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' S)
  rw [separates_iff_induce_ne (u := ⟨u, hu_mem⟩) (fun h ↦ hu_not_U (.inl (.inl h)))
    (fun h ↦ hu_not_U (.inl (.inr h))) hcl]
  let e : (((D.induce Anc).moralGraph).induce {w : Anc | w ≠ ⟨u, hu_mem⟩}) ≃g
      ((reverseEdge D u v).induce Anc').moralGraph :=
    { toFun := fun w ↦ ⟨w.1.1,
        ((Set.ext_iff.mp hAnc_eq w.1.1).mp w.1.2).resolve_left fun h ↦ w.2 (Subtype.ext h)⟩
      invFun := fun w ↦ ⟨⟨w.1, (Set.ext_iff.mp hAnc_eq w.1).mpr (Or.inr w.2)⟩,
        fun h ↦ hu_not (by have hw : w.1 = u := congrArg Subtype.val h; exact hw ▸ w.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro a b
        have ha_u : a.1.1 ≠ u := fun h ↦ a.2 (Subtype.ext h)
        have hb_u : b.1.1 ≠ u := fun h ↦ b.2 (Subtype.ext h)
        rw [SimpleGraph.comap_adj]
        simp only [Equiv.coe_fn_mk, Function.Embedding.subtype_apply, Digraph.moralGraph_adj,
          reverseEdge, Digraph.induce_adj, ne_eq, Subtype.ext_iff]
        refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
        · rintro ((⟨_, h2⟩ | ⟨_, h1⟩) | (⟨_, h2⟩ | ⟨_, h2⟩) | ⟨⟨c, hc'⟩, hac', hbc'⟩)
          · exact False.elim (hb_u h2)
          · exact .inl h1
          · exact False.elim (ha_u h2)
          · exact .inr (.inl h2)
          · exact .inr (.inr ⟨⟨c, (Set.ext_iff.mp hAnc_eq c).mpr (Or.inr hc')⟩,
              (hac'.resolve_left fun ⟨_, h⟩ ↦ hu_not (h ▸ hc')).2,
              (hbc'.resolve_left fun ⟨_, h⟩ ↦ hu_not (h ▸ hc')).2⟩)
        · rintro (h1 | h2 | ⟨⟨c, hc⟩, hac, hbc⟩)
          · exact .inl (.inr ⟨fun ⟨h, _⟩ ↦ ha_u h, h1⟩)
          · exact .inr (.inl (.inr ⟨fun ⟨h, _⟩ ↦ hb_u h, h2⟩))
          · by_cases hcu : c = u
            · subst hcu
              exact .inr (.inr ⟨⟨v, hv_both.1⟩,
                .inr ⟨fun ⟨h, _⟩ ↦ ha_u h, (hcov.2 a.1.1 ha_u).mpr hac⟩,
                .inr ⟨fun ⟨h, _⟩ ↦ hb_u h, (hcov.2 b.1.1 hb_u).mpr hbc⟩⟩)
            · exact .inr (.inr ⟨⟨c, ((Set.ext_iff.mp hAnc_eq c).mp hc).resolve_left hcu⟩,
                .inr ⟨fun ⟨h, _⟩ ↦ ha_u h, hac⟩, .inr ⟨fun ⟨h, _⟩ ↦ hb_u h, hbc⟩⟩) }
  exact e.separates_preimage_iff (A := Subtype.val ⁻¹' A) (B := Subtype.val ⁻¹' B)
    (C := Subtype.val ⁻¹' S)

private lemma reverseEdge_isMarkovEquivalent {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) {u v : V} (hcov : IsCoveredEdge D u v) :
    IsMarkovEquivalent D (reverseEdge D u v) := by
  have hD' : (reverseEdge D u v).IsAcyclic := reverseEdge_isAcyclic hD hcov
  intro A B S
  rw [dSeparated_iff_ancestralMoralSeparated hD, dSeparated_iff_ancestralMoralSeparated hD']
  by_cases hu : u ∈ D.ancestralClosure (A ∪ B ∪ S) ∧
      u ∉ (reverseEdge D u v).ancestralClosure (A ∪ B ∪ S)
  · exact isMoralGraphSeparated_of_insert_u hD hcov hu.1 hu.2
  · by_cases hv : v ∈ (reverseEdge D u v).ancestralClosure (A ∪ B ∪ S) ∧
        v ∉ D.ancestralClosure (A ∪ B ∪ S)
    · have hrev_eq : reverseEdge (reverseEdge D u v) v u = D := reverseEdge_reverseEdge hD hcov.1
      have h := (isMoralGraphSeparated_of_insert_u hD' (reverseEdge_isCoveredEdge hD hcov)
        hv.1 (by rw [hrev_eq]; exact hv.2)).symm
      rwa [hrev_eq] at h
    · have hanc_eq : (reverseEdge D u v).ancestralClosure (A ∪ B ∪ S) =
          D.ancestralClosure (A ∪ B ∪ S) := by
        ext z
        refine ⟨fun hz' ↦ by_contra fun hz ↦ ?_, fun hz ↦ by_contra fun hz' ↦ ?_⟩
        · have hrev_diff := ancestralClosure_diff_subset hD' (reverseEdge_isCoveredEdge hD hcov)
            (A ∪ B ∪ S)
          rw [reverseEdge_reverseEdge hD hcov.1] at hrev_diff
          exact hv ⟨hrev_diff ⟨hz', hz⟩ ▸ hz', hrev_diff ⟨hz', hz⟩ ▸ hz⟩
        · have hzu := ancestralClosure_diff_subset hD hcov (A ∪ B ∪ S) ⟨hz, hz'⟩
          exact hu ⟨hzu ▸ hz, hzu ▸ hz'⟩
      exact isMoralGraphSeparated_of_ancestralClosure_eq hD hcov hanc_eq

private lemma exists_coveredEdge_disagree {V : Type*} [Finite V] {D₁ D₂ : Digraph V}
    (hD₁ : D₁.IsAcyclic) (hD₂ : D₂.IsAcyclic)
    (hskel : HaveSameSkeleton D₁ D₂) (himm : HaveSameImmoralities D₁ D₂)
    (hne : D₁ ≠ D₂) :
    ∃ u v : V, D₁.Adj u v ∧ D₂.Adj v u ∧ IsCoveredEdge D₁ u v := by
  classical
  let _ := Fintype.ofFinite V
  have hex_dis : ∃ u v : V, D₁.Adj u v ∧ D₂.Adj v u := by
    by_contra hall; push Not at hall; apply hne; ext x y
    exact ⟨fun h1 ↦ ((haveSameSkeleton_iff_adj_or_adj.mp hskel x y
        (hD₁.isLoopless.ne_of_adj h1)).mp (.inl h1)).resolve_right (hall x y h1),
      fun h2 ↦ ((haveSameSkeleton_iff_adj_or_adj.mp hskel x y
        (hD₂.isLoopless.ne_of_adj h2)).mpr (.inl h2)).resolve_right (fun h ↦ hall y x h h2)⟩
  obtain ⟨σ, hσ⟩ := hD₁.exists_isTopologicalOrdering
  have hσ_lt := hD₁.isTopologicalOrdering_iff_adj_imp_lt.mp hσ
  let S_v : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter fun i ↦ ∃ u : V, D₁.Adj u (σ i) ∧ D₂.Adj (σ i) u
  have hSv_ne : S_v.Nonempty := by
    obtain ⟨u, v, h1, h2⟩ := hex_dis
    exact ⟨σ.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, by simpa using h1,
      by simpa using h2⟩⟩
  let i₀ := S_v.min' hSv_ne
  let v := σ i₀
  let S_u : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter fun j ↦ D₁.Adj (σ j) v ∧ D₂.Adj v (σ j)
  have hSu_ne : S_u.Nonempty := by
    obtain ⟨u, h1, h2⟩ := (Finset.mem_filter.mp (Finset.min'_mem S_v hSv_ne)).2
    exact ⟨σ.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h1,
      by simpa using h2⟩⟩
  let j₀ := S_u.max' hSu_ne
  obtain ⟨huv₁, hvu₂⟩ := (Finset.mem_filter.mp (Finset.max'_mem S_u hSu_ne)).2
  let u := σ j₀
  have hju_lt_iv : j₀ < i₀ := by
    have h := hσ_lt huv₁; rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  refine ⟨u, v, huv₁, hvu₂, huv₁, fun w hwu ↦ ?_⟩
  by_cases hwv_eq : w = v
  · subst hwv_eq
    exact ⟨fun h ↦ (hD₁.isLoopless.not_adj_self _ h).elim,
      fun h ↦ (hD₁.isOriented.not_adj_symm huv₁ h).elim⟩
  have hwv_ne : w ≠ v := hwv_eq
  constructor
  · intro hwv₁
    by_cases hvw₂ : D₂.Adj v w
    · have hmem_u : σ.symm w ∈ S_u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hwv₁, by simpa using hvw₂⟩
      have hlt_j₀ : σ.symm w < j₀ := lt_of_le_of_ne (Finset.le_max' S_u _ hmem_u)
        (fun h ↦ hwu (by simpa [u] using congr_arg σ h))
      have hnot_uw₁ : ¬ D₁.Adj u w := fun huw₁ ↦
        not_lt_of_ge (le_of_lt hlt_j₀) (by have h := hσ_lt huw₁; rwa [Equiv.symm_apply_apply] at h)
      have hadj_uw₂ : D₂.Adj u w ∨ D₂.Adj w u := by
        by_contra hno; push Not at hno
        have himm₂ := (himm u v w).mp ⟨hwu.symm, huv₁, hwv₁, hnot_uw₁, fun hwu₁ ↦ hno.1
          (((haveSameSkeleton_iff_adj_or_adj.mp hskel w u hwu).mp (.inl hwu₁)).resolve_left hno.2)⟩
        exact hD₂.isOriented.not_adj_symm hvu₂ himm₂.2.1
      exact ((haveSameSkeleton_iff_adj_or_adj.mp hskel w u hwu).mpr
        hadj_uw₂.symm).resolve_right hnot_uw₁
    · have hwv₂ : D₂.Adj w v :=
        ((haveSameSkeleton_iff_adj_or_adj.mp hskel w v hwv_ne).mp (.inl hwv₁)).resolve_right hvw₂
      have hadj_wu₂ : D₂.Adj w u := by
        by_contra hnot_wu₂
        by_cases huw₂ : D₂.Adj u w
        · exact hD₂.not_transGen_self w (Relation.TransGen.single hwv₂ |>.tail hvu₂ |>.tail huw₂)
        · have himm₂ := (himm u v w).mp ⟨hwu.symm, huv₁, hwv₁,
            fun huw₁ ↦ absurd ((haveSameSkeleton_iff_adj_or_adj.mp hskel u w hwu.symm).mp
              (.inl huw₁)) (not_or.mpr ⟨huw₂, hnot_wu₂⟩),
            fun hwu₁ ↦ absurd ((haveSameSkeleton_iff_adj_or_adj.mp hskel w u hwu).mp
              (.inl hwu₁)) (not_or.mpr ⟨hnot_wu₂, huw₂⟩)⟩
          exact hD₂.isOriented.not_adj_symm hvu₂ himm₂.2.1
      refine ((haveSameSkeleton_iff_adj_or_adj.mp hskel w u hwu).mpr (.inl hadj_wu₂)).resolve_right
        fun huw₁ ↦ ?_
      have hmem_w : σ.symm w ∈ S_v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, by simpa using huw₁, by simpa using hadj_wu₂⟩
      exact not_lt_of_ge (Finset.min'_le S_v _ hmem_w)
        (by have h := hσ_lt hwv₁; rwa [Equiv.symm_apply_apply] at h)
  · intro hwu₁
    have hwu₂ : D₂.Adj w u := by
      refine ((haveSameSkeleton_iff_adj_or_adj.mp hskel w u hwu).mp (.inl hwu₁)).resolve_right
        fun huw₂ ↦ ?_
      have hmem_u : σ.symm u ∈ S_v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, by simpa using hwu₁, by simpa using huw₂⟩
      exact not_lt_of_ge (by simpa [u] using Finset.min'_le S_v _ hmem_u) hju_lt_iv
    have hadj_wv₂ : D₂.Adj w v ∨ D₂.Adj v w := by
      by_contra hno; push Not at hno
      have himm₁ := (himm w u v).mpr ⟨hwv_ne, hwu₂, hvu₂, hno.1, hno.2⟩
      exact hD₁.isOriented.not_adj_symm huv₁ himm₁.2.2.1
    refine ((haveSameSkeleton_iff_adj_or_adj.mp hskel w v hwv_ne).mpr hadj_wv₂).resolve_right
      fun hvw₁ ↦ ?_
    have h1 := hσ_lt hvw₁; have h2 := hσ_lt hwu₁
    rw [Equiv.symm_apply_apply] at h1 h2
    exact lt_irrefl i₀ (lt_trans (lt_trans h1 h2) hju_lt_iv)

private noncomputable def disagreeCount {V : Type*} [Fintype V] (D₁ D₂ : Digraph V) : ℕ := by
  classical exact (Finset.univ.filter fun e : V × V ↦ D₁.Adj e.1 e.2 ∧ D₂.Adj e.2 e.1).card

private lemma disagreeCount_reverseEdge_lt {V : Type*} [Fintype V] {D₁ D₂ : Digraph V}
    (hD₁ : D₁.IsAcyclic) (hD₂ : D₂.IsAcyclic) {u v : V}
    (huv₁ : D₁.Adj u v) (hvu₂ : D₂.Adj v u) :
    disagreeCount (reverseEdge D₁ u v) D₂ < disagreeCount D₁ D₂ := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp he
    simp only [reverseEdge] at h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨_, h1a⟩
    · exact False.elim (hD₂.isOriented.not_adj_symm hvu₂ h2)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1a, h2⟩
  · have hmem : (u, v) ∈ Finset.univ.filter fun e : V × V ↦
        D₁.Adj e.1 e.2 ∧ D₂.Adj e.2 e.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv₁, hvu₂⟩
    rw [← heq] at hmem
    obtain ⟨_, h1, _⟩ := Finset.mem_filter.mp hmem
    simp only [reverseEdge, and_self, not_true_eq_false, false_and, or_false] at h1
    exact hD₁.isLoopless.ne_of_adj huv₁ h1.1

private lemma isMarkovEquivalent_of_skeleton_immoralities_aux {V : Type*} [Fintype V] :
    ∀ (n : ℕ) {D₁ D₂ : Digraph V},
      disagreeCount D₁ D₂ ≤ n → D₁.IsAcyclic → D₂.IsAcyclic →
      HaveSameSkeleton D₁ D₂ → HaveSameImmoralities D₁ D₂ → IsMarkovEquivalent D₁ D₂
  | n, D₁, D₂, hcnt, hD₁, hD₂, hskel, himm => by
    by_cases heq : D₁ = D₂
    · subst heq; exact IsMarkovEquivalent.refl D₁
    · obtain ⟨u, v, huv₁, hvu₂, hcov⟩ := exists_coveredEdge_disagree hD₁ hD₂ hskel himm heq
      have hlt := disagreeCount_reverseEdge_lt hD₁ hD₂ huv₁ hvu₂
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact (reverseEdge_isMarkovEquivalent hD₁ hcov).trans
        (isMarkovEquivalent_of_skeleton_immoralities_aux m (by omega)
          (reverseEdge_isAcyclic hD₁ hcov) hD₂
          ((reverseEdge_haveSameSkeleton huv₁).symm.trans hskel)
          ((reverseEdge_haveSameImmoralities hD₁ hcov).symm.trans himm))

end VermaPearlHelpers

/-- **Verma–Pearl (1990) Structural Markov Equivalence Theorem**: two finite acyclic digraphs
`D₁` and `D₂` are Markov equivalent (`IsMarkovEquivalent D₁ D₂`) if and only if they have the
same undirected skeleton (`HaveSameSkeleton D₁ D₂`) and the same immoralities / unshielded
colliders (`HaveSameImmoralities D₁ D₂`). -/
theorem vermaPearl_markovEquivalent_skeleton_vStructures {V : Type*} [Finite V]
    {D₁ D₂ : Digraph V} (hD₁ : D₁.IsAcyclic) (hD₂ : D₂.IsAcyclic) :
    IsMarkovEquivalent D₁ D₂ ↔ HaveSameSkeleton D₁ D₂ ∧ HaveSameImmoralities D₁ D₂ := by
  let _ := Fintype.ofFinite V
  exact ⟨fun hME ↦ ⟨haveSameSkeleton_of_isMarkovEquivalent hD₁ hD₂ hME,
      haveSameImmoralities_of_isMarkovEquivalent hD₁ hD₂ hME⟩,
    fun ⟨hskel, himm⟩ ↦
      isMarkovEquivalent_of_skeleton_immoralities_aux (disagreeCount D₁ D₂)
        le_rfl hD₁ hD₂ hskel himm⟩

/-- **Verma–Pearl Distributional Markov Equivalence Theorem**: two finite acyclic digraphs
`D₁` and `D₂` are Markov equivalent if and only if they admit the exact same set of factorizing
probability distributions across all finite state spaces. -/
theorem isMarkovEquivalent_iff_same_bayesianFactorizations.{u, w} {V : Type u} [Fintype V]
    {D₁ D₂ : Digraph V} (hD₁ : D₁.IsAcyclic) (hD₂ : D₂.IsAcyclic) :
    IsMarkovEquivalent D₁ D₂ ↔
      ∀ (α : V → Type w) [∀ v, Fintype (α v)] [Fintype (∀ v, α v)]
        (p : (∀ v, α v) → ℝ), IsProbDist p →
        (HasBayesianFactorization D₁ p ↔ HasBayesianFactorization D₂ p) := by
  classical
  constructor
  · intro hME α _ _ p hp
    rw [dagFactorizes_iff_globalMarkov hp hD₁, dagFactorizes_iff_globalMarkov hp hD₂,
      isDirectedGlobalMarkov_iff, isDirectedGlobalMarkov_iff]
    have h1 : ∀ A B C : Set V, D₁.DSeparated A B C ↔ D₂.DSeparated A B C := hME
    simp only [h1]
  · intro hfac_eq
    have half : ∀ {G₁ G₂ : Digraph V}, G₁.IsAcyclic → G₂.IsAcyclic →
        (∀ (α : V → Type w) [∀ v, Fintype (α v)] [Fintype (∀ v, α v)]
          (p : (∀ v, α v) → ℝ), IsProbDist p →
          (HasBayesianFactorization G₁ p → HasBayesianFactorization G₂ p)) →
        ∀ A B S : Set V, IsDSeparated G₂ A B S → IsDSeparated G₁ A B S := by
      intro G₁ G₂ hG₁ hG₂ hmp A B S hsep₂
      by_contra hnot₁
      rw [isDSeparated_iff] at hnot₁
      push Not at hnot₁
      obtain ⟨a, ha, b, hb, p₀, hp₀⟩ := hnot₁
      by_cases hab : a = b
      · subst hab
        have hnil : IsActiveTrail G₂ S (.nil : G₂.toSimpleGraphInclusive.Walk a a) := by
          refine ⟨?_, SimpleGraph.Walk.IsPath.nil⟩
          rw [Digraph.isActiveWalk_iff]
          exact ⟨hp₀.start_notMem, hp₀.start_notMem, fun k hk ↦ by simp at hk⟩
        exact hsep₂ ha hb .nil hnil
      · have hnot_single : ¬ G₁.DSeparated {a} {b} S :=
          fun h ↦ h (Set.mem_singleton a) (Set.mem_singleton b) p₀ hp₀
        obtain ⟨K, hK, hnot_ci⟩ :=
          exists_isCondProbTableFamily_not_configCondIndep_of_not_dSeparated
            (α := fun _ : V ↦ ULift.{w} Bool) (fun _ ↦ by simp) hG₁ hab
            hp₀.start_notMem hp₀.end_notMem hnot_single
        have hp_dist : IsProbDist (bayesianJointDist (α := fun _ : V ↦ ULift.{w} Bool) G₁ K) :=
          isProbDist_bayesianJointDist hG₁ hK
        have hfac₁ : HasBayesianFactorization (α := fun _ : V ↦ ULift.{w} Bool) G₁
            (bayesianJointDist (α := fun _ : V ↦ ULift.{w} Bool) G₁ K) :=
          ⟨K, hK, rfl⟩
        have hfac₂ := hmp (fun _ : V ↦ ULift.{w} Bool) _ hp_dist hfac₁
        exact hnot_ci (dSeparated_soundness hp_dist hG₂ hfac₂
          (hsep₂.mono (Set.singleton_subset_iff.mpr ha) (Set.singleton_subset_iff.mpr hb)))
    intro A B S
    exact ⟨half hD₂ hD₁ (fun α _ _ p hp h ↦ (hfac_eq α p hp).mpr h) A B S,
      half hD₁ hD₂ (fun α _ _ p hp h ↦ (hfac_eq α p hp).mp h) A B S⟩

end MarkovEquivalence

/-! ### 5. Concrete Non-Vacuity and Separation Witnesses on `Fin 3` -/

section ConcreteWitnesses

/-- The directed chain `0 → 1 → 2` on `Fin 3`. -/
@[expose] def chainDigraphFinThree : Digraph (Fin 3) :=
  ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩

/-- Definitional equality for `chainDigraphFinThree`. -/
lemma chainDigraphFinThree_def :
    chainDigraphFinThree = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩ := rfl

/-- Adjacency characterization for `chainDigraphFinThree`. -/
@[simp, grind =] theorem chainDigraphFinThree_adj {u v : Fin 3} :
    chainDigraphFinThree.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := .rfl

/-- `chainDigraphFinThree` is acyclic. -/
theorem isAcyclic_chainDigraphFinThree : chainDigraphFinThree.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_isLoopless_and_exists_isTopologicalOrdering]
  refine ⟨fun v ↦ by fin_cases v <;> simp, Equiv.refl (Fin 3), fun {i j} hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> revert hij <;> simp only [chainDigraphFinThree_adj] <;> decide

/-- The directed fork `0 ← 1 → 2` on `Fin 3`. -/
@[expose] def forkDigraphFinThree : Digraph (Fin 3) :=
  ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)⟩

/-- Definitional equality for `forkDigraphFinThree`. -/
lemma forkDigraphFinThree_def :
    forkDigraphFinThree = ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)⟩ := rfl

/-- Adjacency characterization for `forkDigraphFinThree`. -/
@[simp, grind =] theorem forkDigraphFinThree_adj {u v : Fin 3} :
    forkDigraphFinThree.Adj u v ↔ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) := .rfl

/-- `forkDigraphFinThree` is acyclic. -/
theorem isAcyclic_forkDigraphFinThree : forkDigraphFinThree.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_isLoopless_and_exists_isTopologicalOrdering]
  refine ⟨fun v ↦ by fin_cases v <;> simp, Equiv.swap 0 1, fun {i j} hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> revert hij <;> simp only [forkDigraphFinThree_adj] <;> decide

/-- The directed collider `0 → 1 ← 2` on `Fin 3`. -/
@[expose] def colliderDigraphFinThree : Digraph (Fin 3) :=
  ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)⟩

/-- Definitional equality for `colliderDigraphFinThree`. -/
lemma colliderDigraphFinThree_def :
    colliderDigraphFinThree = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)⟩ := rfl

/-- Adjacency characterization for `colliderDigraphFinThree`. -/
@[simp, grind =] theorem colliderDigraphFinThree_adj {u v : Fin 3} :
    colliderDigraphFinThree.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) := .rfl

/-- `colliderDigraphFinThree` is acyclic. -/
theorem isAcyclic_colliderDigraphFinThree : colliderDigraphFinThree.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_isLoopless_and_exists_isTopologicalOrdering]
  refine ⟨fun v ↦ by fin_cases v <;> simp, Equiv.swap 1 2, fun {i j} hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> revert hij <;> simp only [colliderDigraphFinThree_adj] <;> decide

/-- In `chainDigraphFinThree`, the Markov blanket of `0` is `{1}`. -/
theorem markovBlanket_chainDigraphFinThree_zero :
    markovBlanket chainDigraphFinThree 0 = {1} := by
  ext u; fin_cases u <;> simp [mem_markovBlanket_iff]

/-- In `chainDigraphFinThree`, `{0}` and `{2}` are d-separated given `{1}`. -/
theorem dSeparated_chainDigraphFinThree_zero_two_given_one :
    IsDSeparated chainDigraphFinThree {0} {2} {1} := by
  have hmb := dSeparated_markovBlanket isAcyclic_chainDigraphFinThree 0
  rw [markovBlanket_chainDigraphFinThree_zero] at hmb
  exact hmb.mono_right (Set.singleton_subset_iff.mpr (by decide))

/-- In `chainDigraphFinThree`, `{0}` and `{2}` are not d-separated given `∅`. -/
theorem not_dSeparated_chainDigraphFinThree_zero_two_empty :
    ¬ IsDSeparated chainDigraphFinThree {0} {2} ∅ := by
  intro hsep
  have h01 : chainDigraphFinThree.toSimpleGraphInclusive.Adj 0 1 := by
    simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  have h12 : chainDigraphFinThree.toSimpleGraphInclusive.Adj 1 2 := by
    simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  have htrail : IsActiveTrail chainDigraphFinThree ∅ (.cons h01 (.cons h12 .nil)) := by
    refine ⟨?_, by simp [SimpleGraph.Walk.isPath_def]⟩
    rw [Digraph.isActiveWalk_iff]
    refine ⟨Set.notMem_empty 0, Set.notMem_empty 2, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; dsimp only [SimpleGraph.Walk.getVert, SimpleGraph.Walk.getVert_zero]
    exact ⟨fun ⟨_, h⟩ ↦ by simp at h, fun _ ↦ Set.notMem_empty 1⟩
  exact hsep (Set.mem_singleton 0) (Set.mem_singleton 2) (.cons h01 (.cons h12 .nil)) htrail

/-- The chain `0 → 1 → 2` and the fork `0 ← 1 → 2` on `Fin 3` are Markov equivalent. -/
theorem isMarkovEquivalent_chain_fork_finThree :
    IsMarkovEquivalent chainDigraphFinThree forkDigraphFinThree := by
  rw [vermaPearl_markovEquivalent_skeleton_vStructures
    isAcyclic_chainDigraphFinThree isAcyclic_forkDigraphFinThree]
  exact ⟨haveSameSkeleton_iff_adj_or_adj.mpr fun u v _ ↦ by fin_cases u <;> fin_cases v <;> simp,
    fun u w v ↦ by fin_cases u <;> fin_cases w <;> fin_cases v <;> simp [Digraph.isImmorality_iff]⟩

/-- The chain `0 → 1 → 2` and the collider `0 → 1 ← 2` on `Fin 3` are not Markov equivalent,
even though they share the same undirected skeleton. -/
theorem not_isMarkovEquivalent_chain_collider_finThree :
    ¬ IsMarkovEquivalent chainDigraphFinThree colliderDigraphFinThree := by
  intro hME
  have himm := ((vermaPearl_markovEquivalent_skeleton_vStructures
    isAcyclic_chainDigraphFinThree isAcyclic_colliderDigraphFinThree).mp hME).2 0 1 2
  have hc : colliderDigraphFinThree.IsImmorality 0 1 2 := by simp [Digraph.isImmorality_iff]
  have hn : ¬ chainDigraphFinThree.IsImmorality 0 1 2 := by simp [Digraph.isImmorality_iff]
  exact hn (himm.mpr hc)

/-- Combined non-vacuity and separation witness on `Fin 3`: distinct Markov-equivalent DAGs
(`chainDigraphFinThree` vs `forkDigraphFinThree`) and skeleton-identical non-Markov-equivalent
DAGs (`chainDigraphFinThree` vs `colliderDigraphFinThree`). -/
private theorem exists_nontrivial_dag_markov_equivalence_witnesses :
    ∃ D₁ D₂ D₃ : Digraph (Fin 3),
      D₁.IsAcyclic ∧ D₂.IsAcyclic ∧ D₃.IsAcyclic ∧ D₁ ≠ D₂ ∧
      IsMarkovEquivalent D₁ D₂ ∧ HaveSameSkeleton D₁ D₃ ∧ ¬ IsMarkovEquivalent D₁ D₃ := by
  refine ⟨chainDigraphFinThree, forkDigraphFinThree, colliderDigraphFinThree,
    isAcyclic_chainDigraphFinThree, isAcyclic_forkDigraphFinThree,
    isAcyclic_colliderDigraphFinThree,
    fun h ↦ by have := congr_arg (fun D ↦ D.Adj 0 1) h; simp at this,
    isMarkovEquivalent_chain_fork_finThree, ?_,
    not_isMarkovEquivalent_chain_collider_finThree⟩
  rw [haveSameSkeleton_iff_adj_or_adj]; intro u v _; fin_cases u <;> fin_cases v <;> simp

end ConcreteWitnesses

end PaperLib.Statistics.GraphicalModel.Core
