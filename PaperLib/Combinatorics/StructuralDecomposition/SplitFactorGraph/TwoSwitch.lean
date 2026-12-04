module

public import PaperLib.Combinatorics.StructuralDecomposition.SplitFactorGraph.Balance
public import PaperLib.Combinatorics.SimpleGraph.DegreeSequence
public import Mathlib.Combinatorics.Digraph.Basic

/-!
# Two-Switch Operations, Realization Graphs, Connectivity, and Split-Graph Invariance

Foundational theory of `2`-switch operations as functions on simple graphs, transition spaces,
realization graphs, dual degree sequences, the Berge / Fulkerson–Hoffman–McAndrew `2`-switch
connectivity theorem, `2`-switch degree, active parts, induced copies, flow digraphs, split-graph
specializations, and `2`-switch invariance of split partitions and split balance on canonical
`SimpleGraph` carriers:

1. **Two-switch operation as a function**: `SimpleGraph.TwoSwitch`, `SimpleGraph.TwoSwitch.inv`,
   `SimpleGraph.TwoSwitch.IsActive`, `SimpleGraph.TwoSwitch.apply`,
   `SimpleGraph.TwoSwitch.applySeq`, idempotence, inversion, complementation, and degree
   preservation.
2. **Transition spaces, realization graphs, and dual sequences**: `SimpleGraph.transitionGraph`,
   `SimpleGraph.realizationSet`, `SimpleGraph.realizationGraph`, `SimpleGraph.dualDegreeSeq`,
   `SimpleGraph.dualTransitionIso`, `SimpleGraph.dualRealizationIso`, and
   `SimpleGraph.exists_twoSwitchSeq_of_connected`.
3. **Berge / Fulkerson–Hoffman–McAndrew `2`-switch connectivity**:
   `SimpleGraph.reflTransGen_isTwoSwitchAdj_of_degree_eq`,
   `SimpleGraph.exists_twoSwitchSeq_of_degree_eq`, and
   `SimpleGraph.connected_realizationGraph`.
4. **`2`-switch degree, active part, induced copies, and split specializations**:
   `SimpleGraph.twoSwitchDegree`, `SimpleGraph.activeVertices`, `SimpleGraph.activePart`,
   `SimpleGraph.inducedCopies`, `SimpleGraph.splitFlowDigraph`, `SimpleGraph.IsNSimpleSplit`,
   `SimpleGraph.IsLinearSplit`, `SimpleGraph.IsHomogeneousSplit`, and
   `SimpleGraph.IsSquareFreeSplit`.
5. **Split-graph `2`-switch invariance**:
   `SimpleGraph.IsSplitPartition.twoSwitchSwap`,
   `SimpleGraph.IsSplitPartition.twoSwitch_apply`, `SimpleGraph.IsSplit.twoSwitchSwap`,
   `SimpleGraph.IsSplit.of_degree_eq`, `SimpleGraph.IsSplitBalanced.twoSwitchSwap`,
   `SimpleGraph.IsSplitBalanced.twoSwitch_apply`, and
   `SimpleGraph.IsSplitBalanced.of_degree_eq`.
6. **Concrete non-degenerate witnesses**: `SimpleGraph.twoSwitchDegree_pathGraph_four` and
   `SimpleGraph.twoSwitchDegree_diamondGraph`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `SimpleGraph.TwoSwitch`, `SimpleGraph.TwoSwitch.inv`, `SimpleGraph.TwoSwitch.IsActive`,
  `SimpleGraph.TwoSwitch.apply`, `SimpleGraph.TwoSwitch.apply_apply`,
  `SimpleGraph.TwoSwitch.inv_apply_apply_of_isActive`, `SimpleGraph.TwoSwitch.compl_apply`,
  `SimpleGraph.TwoSwitch.degree_apply`, `SimpleGraph.TwoSwitch.ncard_neighborSet_apply`,
  `SimpleGraph.TwoSwitch.applySeq`, `SimpleGraph.TwoSwitch.degree_applySeq`
- `SimpleGraph.transitionGraph`, `SimpleGraph.realizationSet`, `SimpleGraph.realizationGraph`,
  `SimpleGraph.dualDegreeSeq`, `SimpleGraph.dualTransitionIso`, `SimpleGraph.dualRealizationIso`,
  `SimpleGraph.exists_twoSwitchSeq_of_connected`
- `SimpleGraph.reflTransGen_isTwoSwitchAdj_of_degree_eq`,
  `SimpleGraph.exists_twoSwitchSeq_of_degree_eq`, `SimpleGraph.connected_realizationGraph`
- `SimpleGraph.twoSwitchDegree`, `SimpleGraph.twoSwitchDegree_compl`,
  `SimpleGraph.Iso.twoSwitchDegree_eq`, `SimpleGraph.activeVertices`, `SimpleGraph.activePart`,
  `SimpleGraph.inducedCopies`, `SimpleGraph.splitFlowDigraph`, `SimpleGraph.IsNSimpleSplit`,
  `SimpleGraph.IsLinearSplit`, `SimpleGraph.IsHomogeneousSplit`, `SimpleGraph.IsSquareFreeSplit`
- `SimpleGraph.IsSplitPartition.twoSwitchSwap`, `SimpleGraph.IsSplitPartition.twoSwitch_apply`,
  `SimpleGraph.IsSplit.twoSwitchSwap`, `SimpleGraph.IsSplit.of_degree_eq`,
  `SimpleGraph.IsSplitBalanced.twoSwitchSwap`, `SimpleGraph.IsSplitBalanced.twoSwitch_apply`,
  `SimpleGraph.IsSplitBalanced.of_degree_eq`
- `SimpleGraph.twoSwitchDegree_pathGraph_four`, `SimpleGraph.twoSwitchDegree_diamondGraph`
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Two-switch operations as functions on simple graphs -/

section TwoSwitchOp

variable {V W : Type*} {G H : SimpleGraph V}

/-- An ordered quadruple `(a, b, c, d)` of vertices encoding the 2-switch operation that replaces
edges `{a, b}` and `{c, d}` by `{a, c}` and `{b, d}` whenever `(a, b, c, d)` is active. -/
@[ext]
structure TwoSwitch (V : Type*) where
  /-- First endpoint of the first removed edge. -/
  a : V
  /-- Second endpoint of the first removed edge. -/
  b : V
  /-- First endpoint of the second removed edge. -/
  c : V
  /-- Second endpoint of the second removed edge. -/
  d : V

/-- The inverse 2-switch `(a, c, b, d)` of `τ = (a, b, c, d)`. -/
def TwoSwitch.inv (τ : TwoSwitch V) : TwoSwitch V :=
  ⟨τ.a, τ.c, τ.b, τ.d⟩

/-- Definitional expansion of `SimpleGraph.TwoSwitch.inv`. -/
lemma TwoSwitch.inv_def (τ : TwoSwitch V) : τ.inv = ⟨τ.a, τ.c, τ.b, τ.d⟩ := rfl

/-- First coordinate of `τ.inv`. -/
@[simp]
theorem TwoSwitch.inv_a (τ : TwoSwitch V) : τ.inv.a = τ.a := rfl

/-- Second coordinate of `τ.inv`. -/
@[simp]
theorem TwoSwitch.inv_b (τ : TwoSwitch V) : τ.inv.b = τ.c := rfl

/-- Third coordinate of `τ.inv`. -/
@[simp]
theorem TwoSwitch.inv_c (τ : TwoSwitch V) : τ.inv.c = τ.b := rfl

/-- Fourth coordinate of `τ.inv`. -/
@[simp]
theorem TwoSwitch.inv_d (τ : TwoSwitch V) : τ.inv.d = τ.d := rfl

/-- Inverting a 2-switch twice recovers the original 2-switch. -/
@[simp]
theorem TwoSwitch.inv_inv (τ : TwoSwitch V) : τ.inv.inv = τ := by
  ext <;> rfl

/-- A 2-switch `τ` is *active* on `G` if its quadruple `(τ.a, τ.b, τ.c, τ.d)` is a valid 2-switch
quadruple in `G`. -/
def TwoSwitch.IsActive (τ : TwoSwitch V) (G : SimpleGraph V) : Prop :=
  G.IsTwoSwitchQuad τ.a τ.b τ.c τ.d

/-- Definitional expansion of `SimpleGraph.TwoSwitch.IsActive`. -/
lemma TwoSwitch.isActive_def (τ : TwoSwitch V) (G : SimpleGraph V) :
    τ.IsActive G = G.IsTwoSwitchQuad τ.a τ.b τ.c τ.d := rfl

/-- Logical characterization of `SimpleGraph.TwoSwitch.IsActive`. -/
@[simp]
theorem TwoSwitch.isActive_iff {τ : TwoSwitch V} {G : SimpleGraph V} :
    τ.IsActive G ↔ G.IsTwoSwitchQuad τ.a τ.b τ.c τ.d := Iff.rfl

/-- `τ.inv` is active on `Gᶜ` if and only if `τ` is active on `G`. -/
theorem TwoSwitch.isActive_compl_iff {τ : TwoSwitch V} {G : SimpleGraph V} :
    τ.inv.IsActive Gᶜ ↔ τ.IsActive G := by
  constructor
  · intro h
    simpa only [TwoSwitch.isActive_iff, TwoSwitch.inv_a, TwoSwitch.inv_b, TwoSwitch.inv_c,
      TwoSwitch.inv_d, compl_compl] using h.compl
  · intro h
    simpa only [TwoSwitch.isActive_iff, TwoSwitch.inv_a, TwoSwitch.inv_b, TwoSwitch.inv_c,
      TwoSwitch.inv_d] using h.compl

private lemma twoSwitchSwap_compl_of_isTwoSwitchQuad {a b x y : V}
    (hq : G.IsTwoSwitchQuad a b x y) :
    (G.twoSwitchSwap a b x y)ᶜ = Gᶜ.twoSwitchSwap a x b y := by
  have h1 : s(a, x) ≠ s(a, b) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, hxb⟩ | ⟨_, hxa⟩
    · exact hq.ne_bx hxb.symm
    · exact hq.ne_ax hxa.symm
  have h2 : s(a, x) ≠ s(x, y) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨hax, _⟩ | ⟨hay, _⟩
    · exact hq.ne_ax hax
    · exact hq.ne_ay hay
  have h3 : s(b, y) ≠ s(a, b) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨hba, _⟩ | ⟨_, hya⟩
    · exact hq.ne_ab hba.symm
    · exact hq.ne_ay hya.symm
  have h4 : s(b, y) ≠ s(x, y) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨hbx, _⟩ | ⟨hby, _⟩
    · exact hq.ne_bx hbx
    · exact hq.ne_by hby
  ext u v
  simp only [compl_adj, twoSwitchSwap_adj]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ne_eq, not_false_eq_true, true_and]
    by_cases hax : s(u, v) = s(a, x)
    · simp [hax, h1, h2]
    · by_cases hby : s(u, v) = s(b, y)
      · simp [hby, h3, h4]
      · by_cases hab : s(u, v) = s(a, b)
        · simp [hab, h1.symm, h3.symm]
        · by_cases hxy : s(u, v) = s(x, y)
          · simp [hxy, h2.symm, h4.symm]
          · simp [hax, hby, hab, hxy]

/-- Complementing preserves 2-switch adjacency. -/
theorem IsTwoSwitchAdj.compl {G' : SimpleGraph V} (h : G.IsTwoSwitchAdj G') :
    Gᶜ.IsTwoSwitchAdj G'ᶜ := by
  rcases h with ⟨a, b, x, y, hq, rfl⟩
  exact ⟨a, x, b, y, hq.compl, twoSwitchSwap_compl_of_isTwoSwitchQuad hq⟩

/-- Two graphs are 2-switch adjacent if and only if their complements are 2-switch adjacent. -/
theorem isTwoSwitchAdj_compl_iff {G' : SimpleGraph V} :
    Gᶜ.IsTwoSwitchAdj G'ᶜ ↔ G.IsTwoSwitchAdj G' :=
  ⟨fun h ↦ by simpa only [compl_compl] using h.compl, IsTwoSwitchAdj.compl⟩

/-- Applying a 2-switch `τ` to a graph `G`: performs `G.twoSwitchSwap τ.a τ.b τ.c τ.d` if `τ` is
active on `G`, and returns `G` unchanged otherwise. -/
noncomputable def TwoSwitch.apply (τ : TwoSwitch V) (G : SimpleGraph V) : SimpleGraph V := by
  classical
  exact if τ.IsActive G then G.twoSwitchSwap τ.a τ.b τ.c τ.d else G

/-- Definitional expansion of `SimpleGraph.TwoSwitch.apply`. -/
lemma TwoSwitch.apply_def (τ : TwoSwitch V) (G : SimpleGraph V) [Decidable (τ.IsActive G)] :
    τ.apply G = if τ.IsActive G then G.twoSwitchSwap τ.a τ.b τ.c τ.d else G := by
  dsimp only [TwoSwitch.apply]
  split_ifs <;> rfl

/-- Applying an active 2-switch performs the corresponding `twoSwitchSwap`. -/
theorem TwoSwitch.apply_of_isActive {τ : TwoSwitch V} {G : SimpleGraph V} (h : τ.IsActive G) :
    τ.apply G = G.twoSwitchSwap τ.a τ.b τ.c τ.d := by
  classical
  rw [TwoSwitch.apply_def]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- Applying an inactive 2-switch leaves the graph unchanged. -/
theorem TwoSwitch.apply_of_not_isActive {τ : TwoSwitch V} {G : SimpleGraph V}
    (h : ¬ τ.IsActive G) : τ.apply G = G := by
  classical
  rw [TwoSwitch.apply_def]
  exact ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-- Applying `τ` changes `G` if and only if `τ` is active on `G`. -/
theorem TwoSwitch.apply_ne_iff_isActive {τ : TwoSwitch V} {G : SimpleGraph V} :
    τ.apply G ≠ G ↔ τ.IsActive G := by
  by_cases h : τ.IsActive G
  · rw [τ.apply_of_isActive h]
    exact ⟨fun _ ↦ h, fun _ ↦ h.twoSwitchSwap_ne⟩
  · rw [τ.apply_of_not_isActive h]
    exact ⟨fun hne ↦ absurd rfl hne, fun hp ↦ absurd hp h⟩

/-- Applying the same 2-switch twice is idempotent. -/
theorem TwoSwitch.apply_apply (τ : TwoSwitch V) (G : SimpleGraph V) :
    τ.apply (τ.apply G) = τ.apply G := by
  by_cases h : τ.IsActive G
  · rw [τ.apply_of_isActive h]
    apply TwoSwitch.apply_of_not_isActive
    intro h2
    exact h.isTwoSwitchQuad_twoSwitchSwap.not_adj_ax h2.adj_ab
  · rw [τ.apply_of_not_isActive h, τ.apply_of_not_isActive h]

/-- Applying `τ.inv` after an active 2-switch `τ` recovers the original graph `G`. -/
theorem TwoSwitch.inv_apply_apply_of_isActive {τ : TwoSwitch V} {G : SimpleGraph V}
    (h : τ.IsActive G) : τ.inv.apply (τ.apply G) = G := by
  rw [τ.apply_of_isActive h,
    τ.inv.apply_of_isActive (by simpa only [TwoSwitch.isActive_iff, TwoSwitch.inv_a,
      TwoSwitch.inv_b, TwoSwitch.inv_c, TwoSwitch.inv_d] using h.isTwoSwitchQuad_twoSwitchSwap)]
  exact h.twoSwitchSwap_twoSwitchSwap

/-- Complementation intertwines `τ.apply` with `τ.inv.apply`. -/
theorem TwoSwitch.compl_apply (τ : TwoSwitch V) (G : SimpleGraph V) :
    (τ.apply G)ᶜ = τ.inv.apply Gᶜ := by
  by_cases h : τ.IsActive G
  · rw [τ.apply_of_isActive h,
      τ.inv.apply_of_isActive (TwoSwitch.isActive_compl_iff.mpr h)]
    exact twoSwitchSwap_compl_of_isTwoSwitchQuad h
  · rw [τ.apply_of_not_isActive h,
      τ.inv.apply_of_not_isActive (fun h' ↦ h (TwoSwitch.isActive_compl_iff.mp h'))]

/-- Applying a 2-switch preserves every vertex degree. -/
theorem TwoSwitch.degree_apply [Fintype V] (τ : TwoSwitch V) (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (τ.apply G).Adj] (v : V) :
    (τ.apply G).degree v = G.degree v := by
  by_cases h : τ.IsActive G
  · have hadj : G.IsTwoSwitchAdj (τ.apply G) := by
      rw [τ.apply_of_isActive h]
      exact twoSwitchSwap_isTwoSwitchAdj h
    exact hadj.degree_eq v
  · classical
    have heq : τ.apply G = G := τ.apply_of_not_isActive h
    simp only [← ncard_neighborSet, heq]

/-- Applying a 2-switch preserves neighborhood cardinalities on finite vertex types. -/
theorem TwoSwitch.ncard_neighborSet_apply [Finite V] (τ : TwoSwitch V) (G : SimpleGraph V)
    (v : V) : ((τ.apply G).neighborSet v).ncard = (G.neighborSet v).ncard := by
  have : Fintype V := Fintype.ofFinite V
  classical
  rw [ncard_neighborSet, ncard_neighborSet]
  exact τ.degree_apply G v

/-- Sequential application of a list of 2-switches to a graph `G`, from head to tail. -/
noncomputable def TwoSwitch.applySeq (θ : List (TwoSwitch V)) (G : SimpleGraph V) :
    SimpleGraph V :=
  θ.foldl (fun H τ ↦ τ.apply H) G

/-- Definitional expansion of `SimpleGraph.TwoSwitch.applySeq`. -/
lemma TwoSwitch.applySeq_def (θ : List (TwoSwitch V)) (G : SimpleGraph V) :
    TwoSwitch.applySeq θ G = θ.foldl (fun H τ ↦ τ.apply H) G := rfl

/-- Applying the empty sequence of 2-switches leaves `G` unchanged. -/
@[simp]
theorem TwoSwitch.applySeq_nil (G : SimpleGraph V) : TwoSwitch.applySeq [] G = G := rfl

/-- Applying `τ :: θ` first applies `τ` and then applies `θ`. -/
@[simp]
theorem TwoSwitch.applySeq_cons (τ : TwoSwitch V) (θ : List (TwoSwitch V)) (G : SimpleGraph V) :
    TwoSwitch.applySeq (τ :: θ) G = TwoSwitch.applySeq θ (τ.apply G) := rfl

/-- Applying the concatenation `θ₁ ++ θ₂` applies `θ₁` followed by `θ₂`. -/
theorem TwoSwitch.applySeq_append (θ₁ θ₂ : List (TwoSwitch V)) (G : SimpleGraph V) :
    TwoSwitch.applySeq (θ₁ ++ θ₂) G = TwoSwitch.applySeq θ₂ (TwoSwitch.applySeq θ₁ G) :=
  List.foldl_append

/-- Sequential application of 2-switches preserves every vertex degree. -/
theorem TwoSwitch.degree_applySeq [Fintype V] (θ : List (TwoSwitch V)) (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (TwoSwitch.applySeq θ G).Adj] (v : V) :
    (TwoSwitch.applySeq θ G).degree v = G.degree v := by
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  have haux : ∀ (η : List (TwoSwitch V)) (K : SimpleGraph V),
      ((TwoSwitch.applySeq η K).neighborSet v).ncard = (K.neighborSet v).ncard := by
    intro η
    induction η with
    | nil => intro _; rfl
    | cons τ η ih =>
      intro K
      simp only [TwoSwitch.applySeq_cons]
      exact (ih (τ.apply K)).trans (τ.ncard_neighborSet_apply K v)
  exact haux θ G

end TwoSwitchOp

/-! ### 2. Transition spaces, realization graphs, and dual sequences -/

section TransitionSpace

variable {V : Type*}

/-- The *2-switch transition graph* on a family `X` of simple graphs on `V`, where two graphs in
`X` are adjacent iff they differ by a single valid 2-switch. -/
def transitionGraph (X : Set (SimpleGraph V)) : SimpleGraph X where
  Adj G H := G.1.IsTwoSwitchAdj H.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

/-- Definitional expansion of `SimpleGraph.transitionGraph`. -/
lemma transitionGraph_def (X : Set (SimpleGraph V)) :
    transitionGraph X =
      { Adj := fun G H ↦ G.1.IsTwoSwitchAdj H.1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h.ne rfl⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.transitionGraph`. -/
@[simp]
theorem transitionGraph_adj {X : Set (SimpleGraph V)} {G H : X} :
    (transitionGraph X).Adj G H ↔ G.1.IsTwoSwitchAdj H.1 := Iff.rfl

/-- The *realization set* `R(d)` of all simple graphs on `V` whose neighborhood cardinalities match
the degree function `d : V → ℕ`. -/
def realizationSet (d : V → ℕ) : Set (SimpleGraph V) :=
  {G | ∀ v, (G.neighborSet v).ncard = d v}

/-- Definitional expansion of `SimpleGraph.realizationSet`. -/
lemma realizationSet_def (d : V → ℕ) :
    realizationSet d = {G | ∀ v, (G.neighborSet v).ncard = d v} := rfl

/-- Membership characterization of `SimpleGraph.realizationSet`. -/
@[simp]
theorem mem_realizationSet_iff {d : V → ℕ} {G : SimpleGraph V} :
    G ∈ realizationSet d ↔ ∀ v, (G.neighborSet v).ncard = d v := Iff.rfl

/-- On a `Fintype` vertex set, membership in `realizationSet d` is equality of `SimpleGraph.degree`
with `d`. -/
theorem mem_realizationSet_iff_degree [Fintype V] {d : V → ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] : G ∈ realizationSet d ↔ ∀ v, G.degree v = d v := by
  simp only [mem_realizationSet_iff, ncard_neighborSet]

/-- The *realization graph* `G(d)` of a degree sequence `d`: the 2-switch transition graph on
`realizationSet d`. -/
def realizationGraph (d : V → ℕ) : SimpleGraph (realizationSet d) :=
  transitionGraph (realizationSet d)

/-- Definitional expansion of `SimpleGraph.realizationGraph`. -/
lemma realizationGraph_def (d : V → ℕ) :
    realizationGraph d = transitionGraph (realizationSet d) := rfl

/-- Adjacency characterization of `SimpleGraph.realizationGraph`. -/
@[simp]
theorem realizationGraph_adj {d : V → ℕ} {G H : realizationSet d} :
    (realizationGraph d).Adj G H ↔ G.1.IsTwoSwitchAdj H.1 := Iff.rfl

/-- The *dual degree sequence* `d̄(v) = |V| - 1 - d(v)` on a finite vertex type `V`. -/
def dualDegreeSeq [Fintype V] (d : V → ℕ) : V → ℕ :=
  fun v ↦ Fintype.card V - 1 - d v

/-- Definitional expansion of `SimpleGraph.dualDegreeSeq`. -/
lemma dualDegreeSeq_def [Fintype V] (d : V → ℕ) :
    dualDegreeSeq d = fun v ↦ Fintype.card V - 1 - d v := rfl

/-- Pointwise evaluation of `SimpleGraph.dualDegreeSeq`. -/
@[simp]
theorem dualDegreeSeq_apply [Fintype V] (d : V → ℕ) (v : V) :
    dualDegreeSeq d v = Fintype.card V - 1 - d v := rfl

private lemma degree_add_degree_compl [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] (v : V) :
    G.degree v + Gᶜ.degree v = Fintype.card V - 1 := by
  classical
  have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [mem_neighborFinset] at hw1 hw2
    exact hw2.2 hw1
  have hunion : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, mem_neighborFinset, compl_adj, Finset.mem_erase,
      Finset.mem_univ, and_true]
    by_cases hwv : w = v
    · subst hwv; simp
    · exact ⟨fun _ ↦ hwv, fun _ ↦ by
        by_cases h : G.Adj v w
        · exact Or.inl h
        · exact Or.inr ⟨Ne.symm hwv, h⟩⟩
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ]

/-- For a degree sequence bounded strictly below `Fintype.card V`, complementation bijects
`realizationSet d` with `realizationSet (dualDegreeSeq d)`. -/
theorem mem_realizationSet_dualDegreeSeq_iff [Fintype V] {d : V → ℕ}
    (hd : ∀ v, d v < Fintype.card V) {G : SimpleGraph V} :
    Gᶜ ∈ realizationSet (dualDegreeSeq d) ↔ G ∈ realizationSet d := by
  classical
  rw [mem_realizationSet_iff_degree, mem_realizationSet_iff_degree]
  refine forall_congr' fun v ↦ ?_
  have hsum := degree_add_degree_compl G v
  have hdv := hd v
  simp only [dualDegreeSeq_apply]
  omega

/-- Every 2-switch transition space `transitionGraph X` is isomorphic to its dual transition space
`transitionGraph (compl '' X)` via graph complementation. -/
def dualTransitionIso (X : Set (SimpleGraph V)) :
    transitionGraph X ≃g transitionGraph (compl '' X) where
  toFun G := ⟨G.1ᶜ, G.1, G.2, rfl⟩
  invFun H := ⟨H.1ᶜ, by
    rcases H.2 with ⟨G, hG, hEq⟩
    simpa only [← hEq, compl_compl] using hG⟩
  left_inv G := Subtype.ext (compl_compl G.1)
  right_inv H := Subtype.ext (compl_compl H.1)
  map_rel_iff' := isTwoSwitchAdj_compl_iff

/-- Forward evaluation of `SimpleGraph.dualTransitionIso`. -/
@[simp]
theorem dualTransitionIso_apply (X : Set (SimpleGraph V)) (G : X) :
    (dualTransitionIso X G : SimpleGraph V) = G.1ᶜ := rfl

/-- Inverse evaluation of `SimpleGraph.dualTransitionIso`. -/
@[simp]
theorem dualTransitionIso_symm_apply (X : Set (SimpleGraph V))
    (H : (compl '' X : Set (SimpleGraph V))) :
    ((dualTransitionIso X).symm H : SimpleGraph V) = H.1ᶜ := rfl

/-- For a degree sequence bounded strictly below `Fintype.card V`, the realization graph
`realizationGraph d` is isomorphic to `realizationGraph (dualDegreeSeq d)`. -/
def dualRealizationIso [Fintype V] {d : V → ℕ} (hd : ∀ v, d v < Fintype.card V) :
    realizationGraph d ≃g realizationGraph (dualDegreeSeq d) where
  toFun G := ⟨G.1ᶜ, (mem_realizationSet_dualDegreeSeq_iff hd).mpr G.2⟩
  invFun H := ⟨H.1ᶜ, (mem_realizationSet_dualDegreeSeq_iff hd).mp
    (by simpa only [compl_compl] using H.2)⟩
  left_inv G := Subtype.ext (compl_compl G.1)
  right_inv H := Subtype.ext (compl_compl H.1)
  map_rel_iff' := isTwoSwitchAdj_compl_iff

/-- Forward evaluation of `SimpleGraph.dualRealizationIso`. -/
@[simp]
theorem dualRealizationIso_apply [Fintype V] {d : V → ℕ} (hd : ∀ v, d v < Fintype.card V)
    (G : realizationSet d) : (dualRealizationIso hd G : SimpleGraph V) = G.1ᶜ := rfl

/-- Inverse evaluation of `SimpleGraph.dualRealizationIso`. -/
@[simp]
theorem dualRealizationIso_symm_apply [Fintype V] {d : V → ℕ} (hd : ∀ v, d v < Fintype.card V)
    (H : realizationSet (dualDegreeSeq d)) :
    ((dualRealizationIso hd).symm H : SimpleGraph V) = H.1ᶜ := rfl

private lemma exists_twoSwitchSeq_of_walk {X : Set (SimpleGraph V)} {G H : X}
    (p : (transitionGraph X).Walk G H) :
    ∃ θ : List (TwoSwitch V), TwoSwitch.applySeq θ G.1 = H.1 ∧
      ∀ i ≤ θ.length, TwoSwitch.applySeq (θ.take i) G.1 ∈ X := by
  induction p with
  | @nil u =>
    refine ⟨[], rfl, fun i hi ↦ ?_⟩
    simp only [List.length_nil, Nat.le_zero] at hi
    subst hi
    simpa only [List.take_zero, TwoSwitch.applySeq_nil] using u.2
  | @cons u v w hadj p ih =>
    rcases hadj with ⟨a, b, x, y, hq, hv⟩
    let τ : TwoSwitch V := ⟨a, b, x, y⟩
    have hτ : τ.apply u.1 = v.1 := by
      rw [τ.apply_of_isActive hq]
      exact hv.symm
    rcases ih with ⟨θ, hθ, hmem⟩
    refine ⟨τ :: θ, by simp only [TwoSwitch.applySeq_cons, hτ, hθ], fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      simpa only [List.take_zero, TwoSwitch.applySeq_nil] using u.2
    | succ k =>
      simp only [List.take_succ_cons, TwoSwitch.applySeq_cons, hτ]
      exact hmem k (Nat.le_of_succ_le_succ hi)

/-- In a connected transition space `transitionGraph X`, any two graphs `G, H ∈ X` are joined by
a sequence of 2-switches whose every intermediate graph remains in `X` (and which is nonempty
whenever `G ≠ H`). -/
theorem exists_twoSwitchSeq_of_connected {X : Set (SimpleGraph V)}
    (hX : (transitionGraph X).Connected) {G H : SimpleGraph V} (hG : G ∈ X) (hH : H ∈ X) :
    ∃ θ : List (TwoSwitch V), TwoSwitch.applySeq θ G = H ∧
      (∀ i ≤ θ.length, TwoSwitch.applySeq (θ.take i) G ∈ X) ∧
      (G ≠ H → θ ≠ []) := by
  obtain ⟨p⟩ := hX.preconnected ⟨G, hG⟩ ⟨H, hH⟩
  obtain ⟨θ, hθ, hmem⟩ := exists_twoSwitchSeq_of_walk p
  refine ⟨θ, hθ, hmem, fun hne hnil ↦ hne ?_⟩
  simpa only [hnil, TwoSwitch.applySeq_nil] using hθ

end TransitionSpace

/-! ### 3. Berge / Fulkerson–Hoffman–McAndrew 2-switch connectivity theorem -/

section Connectivity

private lemma twoSwitchSwap_adj_fst_local {V : Type*} {G : SimpleGraph V} {a b x y : V}
    (h : G.IsTwoSwitchQuad a b x y) {w : V} :
    (G.twoSwitchSwap a b x y).Adj a w ↔ w = x ∨ (G.Adj a w ∧ w ≠ b) := by
  simp only [twoSwitchSwap_adj]
  have hnb : s(a, w) ≠ s(b, y) := by
    intro heq; rcases Sym2.eq_iff.mp heq with ⟨hab, _⟩ | ⟨hay, _⟩
    · exact h.ne_ab hab
    · exact h.ne_ay hay
  have hnx : s(a, w) ≠ s(x, y) := by
    intro heq; rcases Sym2.eq_iff.mp heq with ⟨hax, _⟩ | ⟨hay, _⟩
    · exact h.ne_ax hax
    · exact h.ne_ay hay
  constructor
  · rintro ⟨_, (h1 | h2) | ⟨hadj, h3, _⟩⟩
    · rcases Sym2.eq_iff.mp h1 with ⟨_, rfl⟩ | ⟨hax, _⟩
      · exact Or.inl rfl
      · exact absurd hax h.ne_ax
    · exact absurd h2 hnb
    · exact Or.inr ⟨hadj, fun hwb ↦ h3 (hwb ▸ rfl)⟩
  · rintro (rfl | ⟨hadj, hwb⟩)
    · exact ⟨h.ne_ax, Or.inl (Or.inl rfl)⟩
    · refine ⟨hadj.ne, Or.inr ⟨hadj, fun heq ↦ ?_, hnx⟩⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hab, _⟩
      · exact hwb rfl
      · exact h.ne_ab hab

private lemma exists_top_target {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) (w : V) (hdw : d w < Fintype.card V) :
    ∃ T : Finset V, T ⊆ Finset.univ.erase w ∧ T.card = d w ∧
      ∀ u ∈ T, ∀ x ∈ Finset.univ.erase w, x ∉ T → d x ≤ d u := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let N : ℕ := Fintype.card V
  let key : V → ℕ := fun v ↦ d v * N + (e v).val
  have hkey_inj : Function.Injective key := by
    intro u v h
    have hu : (e u).val < N := (e u).isLt
    have hv : (e v).val < N := (e v).isLt
    have hev : (e u).val = (e v).val := by
      have h1 : key u % N = key v % N := congrArg (· % N) h
      simp only [key, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h1
      exact h1
    exact e.injective (Fin.ext hev)
  have hkey_mono : ∀ u v : V, key v < key u → d v ≤ d u := by
    intro u v h
    by_contra hlt
    push Not at hlt
    have hu : (e u).val < N := (e u).isLt
    have h1 : (d u + 1) * N ≤ d v * N := Nat.mul_le_mul_right N hlt
    rw [Nat.add_mul, Nat.one_mul] at h1
    dsimp only [key] at h
    omega
  let U : Finset V := Finset.univ.erase w
  let rank : V → ℕ := fun u ↦ (U.filter (fun z ↦ key u < key z)).card
  have hrank_lt : ∀ u ∈ U, rank u < U.card := by
    intro u hu
    have hss : U.filter (fun z ↦ key u < key z) ⊂ U := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
      have hmem : u ∈ U.filter (fun z ↦ key u < key z) := by rw [heq]; exact hu
      rw [Finset.mem_filter] at hmem
      exact Nat.lt_irrefl _ hmem.2
    exact Finset.card_lt_card hss
  have hrank_anti : ∀ u ∈ U, ∀ v ∈ U, key u < key v → rank v < rank u := by
    intro u _ v hv huv
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
    · rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, huv.trans hz.2⟩
    · have hvmem : v ∈ U.filter (fun z ↦ key u < key z) := Finset.mem_filter.mpr ⟨hv, huv⟩
      rw [← heq, Finset.mem_filter] at hvmem
      exact Nat.lt_irrefl _ hvmem.2
  have hrank_inj : Set.InjOn rank U := by
    intro u hu v hv hEq
    by_contra hne
    rcases lt_or_gt_of_ne (fun hk ↦ hne (hkey_inj hk)) with hlt | hgt
    · exact ne_of_lt (hrank_anti u hu v hv hlt) hEq.symm
    · exact ne_of_lt (hrank_anti v hv u hu hgt) hEq
  let f : ↥U → Fin U.card := fun u ↦ ⟨rank u.1, hrank_lt u.1 u.2⟩
  have hf_inj : Function.Injective f := by
    intro u v h
    exact Subtype.ext (hrank_inj u.2 v.2 (congrArg Fin.val h))
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by simp only [Fintype.card_coe, Fintype.card_fin]⟩
  let T : Finset V := U.filter (fun u ↦ rank u < d w)
  have hUcard : U.card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
  have hdw_le : d w ≤ U.card := by omega
  have hTcard : T.card = d w := by
    have himg : T.image rank = Finset.range (d w) := by
      ext r
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, T]
      constructor
      · rintro ⟨u, ⟨_, hru⟩, rfl⟩; exact hru
      · intro hr
        obtain ⟨⟨u, hu⟩, hfu⟩ := hf_bij.2 ⟨r, lt_of_lt_of_le hr hdw_le⟩
        have hval : rank u = r := congrArg Fin.val hfu
        exact ⟨u, ⟨hu, hval.symm ▸ hr⟩, hval⟩
    have hcard_eq : (T.image rank).card = T.card :=
      Finset.card_image_of_injOn (hrank_inj.mono (Finset.filter_subset _ _))
    rw [← hcard_eq, himg, Finset.card_range]
  refine ⟨T, Finset.filter_subset _ _, hTcard, fun u hu x hx hxT ↦ ?_⟩
  rw [Finset.mem_filter] at hu hxT
  have hru : rank u < d w := hu.2
  have hrx : d w ≤ rank x := by
    by_contra hlt; push Not at hlt; exact hxT ⟨hx, hlt⟩
  have hkxu : key x < key u := by
    by_contra hle
    push Not at hle
    have hsub : U.filter (fun z ↦ key x < key z) ⊆ U.filter (fun z ↦ key u < key z) := by
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_of_le_of_lt hle hz.2⟩
    have hcard : rank x ≤ rank u := Finset.card_le_card hsub
    omega
  exact hkey_mono u x hkxu

private lemma exists_twoSwitch_align_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (w : V) (T : Finset V) (hTU : T ⊆ Finset.univ.erase w)
    (d : V → ℕ) (hTcard : T.card = d w)
    (hTmax : ∀ u ∈ T, ∀ x ∈ Finset.univ.erase w, x ∉ T → d x ≤ d u) :
    ∀ (k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v = d v) →
      T.card - (G.neighborFinset w ∩ T).card ≤ k →
      ∃ (G' : SimpleGraph V), Relation.ReflTransGen IsTwoSwitchAdj G G' ∧
        ∀ v, G'.Adj w v ↔ v ∈ T := by
  intro k
  induction k with
  | zero =>
    intro G _ hdeg hk
    refine ⟨G, Relation.ReflTransGen.refl, fun v ↦ ?_⟩
    have hcard_le : T.card ≤ (G.neighborFinset w ∩ T).card :=
      Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hk)
    have hsub1 : G.neighborFinset w ∩ T ⊆ T := Finset.inter_subset_right
    have heq1 : G.neighborFinset w ∩ T = T := Finset.eq_of_subset_of_card_le hsub1 hcard_le
    have hsub2 : T ⊆ G.neighborFinset w := by
      rw [← heq1]; exact Finset.inter_subset_left
    have hcard2 : (G.neighborFinset w).card = T.card := by
      rw [card_neighborFinset_eq_degree, hdeg w, hTcard]
    have heq2 : T = G.neighborFinset w := Finset.eq_of_subset_of_card_le hsub2 hcard2.le
    rw [heq2, mem_neighborFinset]
  | succ k ih =>
    intro G _ hdeg hk
    by_cases hfull : G.neighborFinset w = T
    · refine ⟨G, Relation.ReflTransGen.refl, fun v ↦ ?_⟩
      rw [← hfull, mem_neighborFinset]
    · have hcardN : (G.neighborFinset w).card = T.card := by
        rw [card_neighborFinset_eq_degree, hdeg w, hTcard]
      have hnot_sub1 : ¬ G.neighborFinset w ⊆ T := fun hsub ↦
        hfull (Finset.eq_of_subset_of_card_le hsub hcardN.ge)
      have hnot_sub2 : ¬ T ⊆ G.neighborFinset w := fun hsub ↦
        hfull (Finset.eq_of_subset_of_card_le hsub hcardN.le).symm
      obtain ⟨x, hxN, hxT⟩ := Finset.not_subset.mp hnot_sub1
      obtain ⟨u, huT, huN⟩ := Finset.not_subset.mp hnot_sub2
      have hwx : G.Adj w x := (mem_neighborFinset G w x).mp hxN
      have hwu : ¬ G.Adj w u := fun h ↦ huN ((mem_neighborFinset G w u).mpr h)
      have hxU : x ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨hwx.ne.symm, Finset.mem_univ x⟩
      have huU : u ∈ Finset.univ.erase w := hTU huT
      have hwu_ne : w ≠ u := (Finset.mem_erase.mp huU).1.symm
      have hxu_ne : x ≠ u := fun h ↦ hxT (h ▸ huT)
      have hdx_le_du : G.degree x ≤ G.degree u := by
        rw [hdeg x, hdeg u]; exact hTmax u huT x hxU hxT
      let A : Finset V := (G.neighborFinset u).erase x
      let B : Finset V := (G.neighborFinset x).erase u
      have hB_le_A : B.card ≤ A.card := by
        by_cases hux : G.Adj u x
        · have hxAu : x ∈ G.neighborFinset u := (mem_neighborFinset G u x).mpr hux
          have huAx : u ∈ G.neighborFinset x := (mem_neighborFinset G x u).mpr hux.symm
          simp only [A, B, Finset.card_erase_of_mem hxAu, Finset.card_erase_of_mem huAx,
            card_neighborFinset_eq_degree]
          omega
        · have hxAu : x ∉ G.neighborFinset u := fun h ↦ hux ((mem_neighborFinset G u x).mp h)
          have huAx : u ∉ G.neighborFinset x := fun h ↦ hux ((mem_neighborFinset G x u).mp h).symm
          simp only [A, B, Finset.erase_eq_of_notMem hxAu, Finset.erase_eq_of_notMem huAx,
            card_neighborFinset_eq_degree]
          exact hdx_le_du
      have hwB : w ∈ B :=
        Finset.mem_erase.mpr ⟨hwu_ne, (mem_neighborFinset G x w).mpr hwx.symm⟩
      have hwA : w ∉ A := fun h ↦
        hwu ((mem_neighborFinset G u w).mp (Finset.mem_of_mem_erase h)).symm
      have hnot_AB : ¬ A ⊆ B := by
        intro hAB
        have hss : A ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hAB, fun heq ↦ hwA (heq ▸ hwB)⟩
        exact Nat.not_lt.mpr hB_le_A (Finset.card_lt_card hss)
      obtain ⟨y, hyA, hyB⟩ := Finset.not_subset.mp hnot_AB
      have hyx_ne : y ≠ x := (Finset.mem_erase.mp hyA).1
      have huy : G.Adj u y := (mem_neighborFinset G u y).mp (Finset.mem_of_mem_erase hyA)
      have hwy_ne : w ≠ y := fun h ↦ hwA (h ▸ hyA)
      have hxy : ¬ G.Adj x y := fun h ↦
        hyB (Finset.mem_erase.mpr ⟨huy.ne.symm, (mem_neighborFinset G x y).mpr h⟩)
      have hq : G.IsTwoSwitchQuad w x u y := by
        refine ⟨?_, hwx, huy, hwu, hxy⟩
        simp [hwx.ne, hwu_ne, hwy_ne, hxu_ne, hyx_ne.symm, huy.ne]
      let G₁ := G.twoSwitchSwap w x u y
      classical
      have hadj1 : G.IsTwoSwitchAdj G₁ := twoSwitchSwap_isTwoSwitchAdj hq
      have hdeg1 : ∀ v, G₁.degree v = d v := fun v ↦ (hadj1.degree_eq v).trans (hdeg v)
      have hN1 : G₁.neighborFinset w ∩ T = insert u (G.neighborFinset w ∩ T) := by
        ext v
        simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, G₁,
          twoSwitchSwap_adj_fst_local hq]
        constructor
        · rintro ⟨rfl | ⟨hadj, _⟩, hvT⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hadj, hvT⟩
        · rintro (rfl | ⟨hadj, hvT⟩)
          · exact ⟨Or.inl rfl, huT⟩
          · exact ⟨Or.inr ⟨hadj, fun hvx ↦ hxT (hvx ▸ hvT)⟩, hvT⟩
      have hu_not_inter : u ∉ G.neighborFinset w ∩ T := fun h ↦
        huN (Finset.mem_inter.mp h).1
      have hcard_inc : (G₁.neighborFinset w ∩ T).card = (G.neighborFinset w ∩ T).card + 1 := by
        rw [hN1, Finset.card_insert_of_notMem hu_not_inter]
      have hk1 : T.card - (G₁.neighborFinset w ∩ T).card ≤ k := by omega
      obtain ⟨G', hpath, hG'⟩ := ih G₁ hdeg1 hk1
      exact ⟨G', Relation.ReflTransGen.head hadj1 hpath, hG'⟩

private lemma lift_reflTransGen_induce {V : Type*} (w : V) {G₁ : SimpleGraph V}
    {K₂ : SimpleGraph {v : V // v ≠ w}}
    (hpath : Relation.ReflTransGen IsTwoSwitchAdj (G₁.induce {v | v ≠ w}) K₂) :
    ∃ G₂ : SimpleGraph V, Relation.ReflTransGen IsTwoSwitchAdj G₁ G₂ ∧
      (∀ v, G₂.Adj w v ↔ G₁.Adj w v) ∧ G₂.induce {v | v ≠ w} = K₂ := by
  induction hpath with
  | refl =>
    exact ⟨G₁, Relation.ReflTransGen.refl, fun _ ↦ Iff.rfl, rfl⟩
  | @tail K K' _ hstep ih =>
    rcases ih with ⟨Gm, hGm_path, hGm_w, hGm_ind⟩
    rw [← hGm_ind] at hstep
    rcases hstep with ⟨a, b, x, y, hq, rfl⟩
    have hq' : Gm.IsTwoSwitchQuad a.1 b.1 x.1 y.1 := by
      refine ⟨?_, hq.adj_ab, hq.adj_xy, hq.not_adj_ax, hq.not_adj_by⟩
      simp [Subtype.ext_iff.not.mp hq.ne_ab, Subtype.ext_iff.not.mp hq.ne_ax,
        Subtype.ext_iff.not.mp hq.ne_ay, Subtype.ext_iff.not.mp hq.ne_bx,
        Subtype.ext_iff.not.mp hq.ne_by, Subtype.ext_iff.not.mp hq.ne_xy]
    let Gn := Gm.twoSwitchSwap a.1 b.1 x.1 y.1
    refine ⟨Gn, hGm_path.tail (twoSwitchSwap_isTwoSwitchAdj hq'), fun v ↦ ?_, ?_⟩
    · exact (twoSwitchSwap_adj_of_notMem
        ⟨a.2.symm, b.2.symm, x.2.symm, y.2.symm⟩).trans (hGm_w v)
    · ext u v
      simp only [induce_adj, twoSwitchSwap_adj, Gn, ne_eq, Sym2.eq_iff, Subtype.ext_iff]

private lemma degree_induce_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (v : {u : V // u ≠ w})
    [DecidableRel (G.induce {u | u ≠ w}).Adj] :
    (G.induce {u | u ≠ w}).degree v + (if G.Adj w v.1 then 1 else 0) = G.degree v.1 := by
  classical
  let e : {u : V // u ≠ w} ↪ V := Function.Embedding.subtype _
  have himg : ((G.induce {u | u ≠ w}).neighborFinset v).map e =
      (G.neighborFinset v.1).erase w := by
    ext z
    simp only [Finset.mem_map, mem_neighborFinset, induce_adj, Finset.mem_erase, e,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨⟨z', hz'⟩, hadj, rfl⟩
      exact ⟨hz', hadj⟩
    · rintro ⟨hzw, hadj⟩
      exact ⟨⟨z, hzw⟩, hadj, rfl⟩
  have hcard : (G.induce {u | u ≠ w}).degree v = ((G.neighborFinset v.1).erase w).card := by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_map e, himg]
  rw [hcard]
  split_ifs with hadj
  · have hmem : w ∈ G.neighborFinset v.1 := (mem_neighborFinset G v.1 w).mpr hadj.symm
    rw [Finset.card_erase_of_mem hmem, card_neighborFinset_eq_degree]
    have hpos : 0 < G.degree v.1 := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, hmem⟩
    omega
  · have hnmem : w ∉ G.neighborFinset v.1 := fun h ↦
      hadj ((mem_neighborFinset G v.1 w).mp h).symm
    rw [Finset.erase_eq_of_notMem hnmem, card_neighborFinset_eq_degree, Nat.add_zero]

private lemma reflTransGen_isTwoSwitchAdj_symm {V : Type*} {G H : SimpleGraph V}
    (h : Relation.ReflTransGen IsTwoSwitchAdj G H) :
    Relation.ReflTransGen IsTwoSwitchAdj H G := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

private lemma reflTransGen_isTwoSwitchAdj_of_degree_eq_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V], Fintype.card V = n →
      ∀ {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj],
        (∀ v, G.degree v = H.degree v) → Relation.ReflTransGen IsTwoSwitchAdj G H := by
  intro n
  induction n with
  | zero =>
    intro V _ hcard G H _ _ _
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    have hEq : G = H := by ext u; exact isEmptyElim u
    rw [hEq]
  | succ n ih =>
    intro V _ hcard G H _ _ hdeg
    classical
    have hne : Nonempty V := Fintype.card_pos_iff.mp (hcard ▸ Nat.succ_pos n)
    obtain ⟨w⟩ := hne
    let d : V → ℕ := fun v ↦ G.degree v
    have hdw : d w < Fintype.card V := G.degree_lt_card_verts w
    obtain ⟨T, hTU, hTcard, hTmax⟩ := exists_top_target d w hdw
    obtain ⟨G', hGG', hG'w⟩ :=
      exists_twoSwitch_align_neighborFinset w T hTU d hTcard hTmax T.card G
        (fun _ ↦ rfl) (Nat.sub_le _ _)
    obtain ⟨H', hHH', hH'w⟩ :=
      exists_twoSwitch_align_neighborFinset w T hTU d hTcard hTmax T.card H
        (fun v ↦ (hdeg v).symm) (Nat.sub_le _ _)
    have hdeg_G' : ∀ v, G'.degree v = d v := by
      have haux : ∀ {A B : SimpleGraph V}, Relation.ReflTransGen IsTwoSwitchAdj A B →
          ∀ [DecidableRel A.Adj] [DecidableRel B.Adj] (v : V), B.degree v = A.degree v := by
        intro A B hpath
        induction hpath with
        | refl => intro _ _ v; simp only [← ncard_neighborSet]
        | tail _ hstep ihp =>
          intro _ _ v
          classical
          exact (hstep.degree_eq v).trans (ihp v)
      exact fun v ↦ haux hGG' v
    have hdeg_H' : ∀ v, H'.degree v = d v := by
      have haux : ∀ {A B : SimpleGraph V}, Relation.ReflTransGen IsTwoSwitchAdj A B →
          ∀ [DecidableRel A.Adj] [DecidableRel B.Adj] (v : V), B.degree v = A.degree v := by
        intro A B hpath
        induction hpath with
        | refl => intro _ _ v; simp only [← ncard_neighborSet]
        | tail _ hstep ihp =>
          intro _ _ v
          classical
          exact (hstep.degree_eq v).trans (ihp v)
      exact fun v ↦ (haux hHH' v).trans (hdeg v).symm
    have hcard_sub : Fintype.card {u : V // u ≠ w} = n := by
      rw [Fintype.card_subtype_compl, hcard, Fintype.card_unique]
      omega
    have hdeg_ind : ∀ v : {u : V // u ≠ w},
        (G'.induce {u | u ≠ w}).degree v = (H'.induce {u | u ≠ w}).degree v := by
      intro v
      have h1 := degree_induce_ne G' w v
      have h2 := degree_induce_ne H' w v
      have hw_iff : G'.Adj w v.1 ↔ H'.Adj w v.1 := (hG'w v.1).trans (hH'w v.1).symm
      rw [hdeg_G' v.1] at h1
      rw [hdeg_H' v.1] at h2
      simp only [hw_iff] at h1
      omega
    have hind_path := ih hcard_sub hdeg_ind
    obtain ⟨G'', hG'G'', hG''w, hG''ind⟩ := lift_reflTransGen_induce w hind_path
    have hEq : G'' = H' := by
      ext u v
      by_cases hu : u = w
      · subst hu
        exact (hG''w v).trans ((hG'w v).trans (hH'w v).symm)
      · by_cases hv : v = w
        · subst hv
          rw [G''.adj_comm, H'.adj_comm]
          exact (hG''w u).trans ((hG'w u).trans (hH'w u).symm)
        · have h1 := congrArg (fun K ↦ K.Adj ⟨u, hu⟩ ⟨v, hv⟩) hG''ind
          simpa only [induce_adj] using eq_iff_iff.mp h1
    rw [hEq] at hG'G''
    exact (hGG'.trans hG'G'').trans (reflTransGen_isTwoSwitchAdj_symm hHH')

/-- **Berge / Fulkerson–Hoffman–McAndrew 2-Switch Connectivity Theorem**: two finite simple graphs
on the same vertex set with identical degree sequences are connected by a finite chain of valid
2-switches. -/
theorem reflTransGen_isTwoSwitchAdj_of_degree_eq {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hdeg : ∀ v, G.degree v = H.degree v) :
    Relation.ReflTransGen IsTwoSwitchAdj G H :=
  reflTransGen_isTwoSwitchAdj_of_degree_eq_aux (Fintype.card V) rfl hdeg

/-- Any two finite simple graphs with the same vertex degrees can be transformed into one another
by a finite list of 2-switches (nonempty whenever the graphs are distinct). -/
theorem exists_twoSwitchSeq_of_degree_eq {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hdeg : ∀ v, G.degree v = H.degree v) :
    ∃ θ : List (TwoSwitch V), TwoSwitch.applySeq θ G = H ∧ (G ≠ H → θ ≠ []) := by
  have hpath := reflTransGen_isTwoSwitchAdj_of_degree_eq hdeg
  have hex : ∀ {A B : SimpleGraph V}, Relation.ReflTransGen IsTwoSwitchAdj A B →
      ∃ θ : List (TwoSwitch V), TwoSwitch.applySeq θ A = B := by
    intro A B h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | @tail B C _ hstep ih =>
      rcases ih with ⟨θ, rfl⟩
      rcases hstep with ⟨a, b, x, y, hq, rfl⟩
      refine ⟨θ ++ [⟨a, b, x, y⟩], ?_⟩
      rw [TwoSwitch.applySeq_append, TwoSwitch.applySeq_cons, TwoSwitch.applySeq_nil,
        TwoSwitch.apply_of_isActive (τ := ⟨a, b, x, y⟩) hq]
  obtain ⟨θ, hθ⟩ := hex hpath
  refine ⟨θ, hθ, fun hne hnil ↦ hne ?_⟩
  simpa only [hnil, TwoSwitch.applySeq_nil] using hθ

/-- For every graphical degree sequence `d` on a finite vertex set, the realization graph
`realizationGraph d` is connected. -/
theorem connected_realizationGraph {V : Type*} [Finite V] {d : V → ℕ} (hd : IsGraphical d) :
    (realizationGraph d).Connected := by
  have : Fintype V := Fintype.ofFinite V
  classical
  have hne : Nonempty (realizationSet d) := by
    obtain ⟨G, hG⟩ := (isGraphical_iff_exists_ncard_neighborSet d).mp hd
    exact ⟨⟨G, hG⟩⟩
  refine ⟨fun G H ↦ ?_⟩
  have hdeg : ∀ v, G.1.degree v = H.1.degree v := fun v ↦ by
    rw [← ncard_neighborSet, ← ncard_neighborSet, G.2 v, H.2 v]
  have hpath := reflTransGen_isTwoSwitchAdj_of_degree_eq hdeg
  have hreach : ∀ {A B : SimpleGraph V}, Relation.ReflTransGen IsTwoSwitchAdj A B →
      ∀ (hA : A ∈ realizationSet d) (hB : B ∈ realizationSet d),
        (realizationGraph d).Reachable ⟨A, hA⟩ ⟨B, hB⟩ := by
    intro A B hp
    induction hp with
    | refl => intro hA hB; exact Reachable.refl _
    | @tail B C hAB hBC ih =>
      intro hA hC
      have hB : B ∈ realizationSet d := by
        intro v
        classical
        rw [ncard_neighborSet, ← hBC.degree_eq v, ← ncard_neighborSet]
        exact hC v
      have hadj : (realizationGraph d).Adj ⟨B, hB⟩ ⟨C, hC⟩ := hBC
      exact (ih hA hB).trans hadj.reachable
  exact hreach hpath G.2 H.2

end Connectivity

/-! ### 4. Two-switch degree, active part, induced copies, and split specializations -/

section Carriers

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The *2-switch degree* of a graph `G`: the number of distinct simple graphs 2-switch adjacent
to `G`. -/
noncomputable def twoSwitchDegree (G : SimpleGraph V) : ℕ :=
  {G' : SimpleGraph V | G.IsTwoSwitchAdj G'}.ncard

/-- Definitional expansion of `SimpleGraph.twoSwitchDegree`. -/
lemma twoSwitchDegree_def (G : SimpleGraph V) :
    G.twoSwitchDegree = {G' : SimpleGraph V | G.IsTwoSwitchAdj G'}.ncard := rfl

/-- Complementation preserves 2-switch degree. -/
theorem twoSwitchDegree_compl (G : SimpleGraph V) : Gᶜ.twoSwitchDegree = G.twoSwitchDegree := by
  rw [twoSwitchDegree_def, twoSwitchDegree_def]
  have himg : {H : SimpleGraph V | Gᶜ.IsTwoSwitchAdj H} =
      compl '' {H : SimpleGraph V | G.IsTwoSwitchAdj H} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro h
      refine ⟨Hᶜ, ?_, compl_compl H⟩
      rw [← isTwoSwitchAdj_compl_iff, compl_compl]
      exact h
    · rintro ⟨K, hK, rfl⟩
      exact hK.compl
  rw [himg]
  exact Set.ncard_image_of_injective _ compl_injective

private lemma twoSwitchSwap_comap_equiv (e : V ≃ W) (G : SimpleGraph V) (a b x y : V) :
    (G.twoSwitchSwap a b x y).comap e.symm =
      (G.comap e.symm).twoSwitchSwap (e a) (e b) (e x) (e y) := by
  ext u v
  simp only [comap_adj, twoSwitchSwap_adj, ne_eq, Sym2.eq_iff, e.symm.injective.eq_iff,
    e.symm_apply_eq]

/-- Graph isomorphisms preserve 2-switch degree. -/
theorem Iso.twoSwitchDegree_eq (e : G ≃g H) : G.twoSwitchDegree = H.twoSwitchDegree := by
  rw [twoSwitchDegree_def, twoSwitchDegree_def]
  let Φ : SimpleGraph V → SimpleGraph W := fun G' ↦ G'.comap e.toEquiv.symm
  have hΦ_inj : Function.Injective Φ := by
    intro G₁ G₂ hEq
    ext u v
    have h := congrArg (fun K ↦ K.Adj (e.toEquiv u) (e.toEquiv v)) hEq
    simpa only [Φ, comap_adj, Equiv.symm_apply_apply] using eq_iff_iff.mp h
  have hΦG : G.comap e.toEquiv.symm = H := by
    ext u v
    exact e.symm.map_adj_iff
  have himg : {H' : SimpleGraph W | H.IsTwoSwitchAdj H'} =
      Φ '' {G' : SimpleGraph V | G.IsTwoSwitchAdj G'} := by
    ext H'
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨a, b, x, y, hq, rfl⟩
      have hqV : G.IsTwoSwitchQuad (e.symm a) (e.symm b) (e.symm x) (e.symm y) := by
        rw [← e.isTwoSwitchQuad_iff]
        simpa only [RelIso.apply_symm_apply] using hq
      refine ⟨G.twoSwitchSwap (e.symm a) (e.symm b) (e.symm x) (e.symm y),
        twoSwitchSwap_isTwoSwitchAdj hqV, ?_⟩
      change (G.twoSwitchSwap (e.symm a) (e.symm b) (e.symm x) (e.symm y)).comap e.toEquiv.symm = _
      rw [twoSwitchSwap_comap_equiv e.toEquiv, hΦG]
      simp only [RelIso.coe_fn_toEquiv, RelIso.apply_symm_apply]
    · rintro ⟨G', ⟨a, b, x, y, hq, rfl⟩, rfl⟩
      refine ⟨e a, e b, e x, e y, e.isTwoSwitchQuad_iff.mpr hq, ?_⟩
      change (G.twoSwitchSwap a b x y).comap e.toEquiv.symm = _
      rw [twoSwitchSwap_comap_equiv e.toEquiv, hΦG]
      rfl
  rw [himg]
  exact (Set.ncard_image_of_injective _ hΦ_inj).symm

/-- The set of active vertices of `G`. -/
def activeVertices (G : SimpleGraph V) : Set V :=
  {v : V | G.IsActiveVertex v}

/-- Definitional expansion of `SimpleGraph.activeVertices`. -/
lemma activeVertices_def (G : SimpleGraph V) : G.activeVertices = {v : V | G.IsActiveVertex v} :=
  rfl

/-- Membership characterization of `SimpleGraph.activeVertices`. -/
@[simp]
theorem mem_activeVertices {v : V} : v ∈ G.activeVertices ↔ G.IsActiveVertex v := Iff.rfl

/-- Complementation preserves the set of active vertices. -/
theorem activeVertices_compl (G : SimpleGraph V) : Gᶜ.activeVertices = G.activeVertices := by
  ext v
  simp only [mem_activeVertices, isActiveVertex_iff]
  constructor
  · rintro ⟨a, b, x, y, hq, hv⟩
    refine ⟨a, x, b, y, ?_, by tauto⟩
    simpa only [compl_compl] using hq.compl
  · rintro ⟨a, b, x, y, hq, hv⟩
    exact ⟨a, x, b, y, hq.compl, by tauto⟩

/-- The *active part* of `G`: the induced subgraph on its active vertices. -/
abbrev activePart (G : SimpleGraph V) : SimpleGraph G.activeVertices :=
  G.induce G.activeVertices

/-- Adjacency characterization of `SimpleGraph.activePart`. -/
theorem activePart_adj {u v : G.activeVertices} : G.activePart.Adj u v ↔ G.Adj u.1 v.1 := Iff.rfl

/-- The family of vertex subsets of `G` inducing a subgraph isomorphic to `F`. -/
def inducedCopies (G : SimpleGraph V) (F : SimpleGraph W) : Set (Set V) :=
  {S : Set V | Nonempty (G.induce S ≃g F)}

/-- Definitional expansion of `SimpleGraph.inducedCopies`. -/
lemma inducedCopies_def (G : SimpleGraph V) (F : SimpleGraph W) :
    G.inducedCopies F = {S : Set V | Nonempty (G.induce S ≃g F)} := rfl

/-- Membership characterization of `SimpleGraph.inducedCopies`. -/
@[simp]
theorem mem_inducedCopies {F : SimpleGraph W} {S : Set V} :
    S ∈ G.inducedCopies F ↔ Nonempty (G.induce S ≃g F) := Iff.rfl

/-- The *split-graph flow digraph* on `↥I`, whose directed arcs are given by
`SimpleGraph.splitFlowArc`. -/
def splitFlowDigraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (I : Set V) :
    Digraph ↥I :=
  ⟨G.splitFlowArc I⟩

/-- Definitional expansion of `SimpleGraph.splitFlowDigraph`. -/
lemma splitFlowDigraph_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (I : Set V) :
    G.splitFlowDigraph I = ⟨G.splitFlowArc I⟩ := rfl

/-- Directed adjacency characterization of `SimpleGraph.splitFlowDigraph`. -/
@[simp]
theorem splitFlowDigraph_adj [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {I : Set V}
    {u v : ↥I} : (G.splitFlowDigraph I).Adj u v ↔ G.splitFlowArc I u v := Iff.rfl

/-- A split graph `G` with independent set `I` is *`n`-simple* if `1 ≤ n` and every pair of
distinct vertices in `I` has split-factor multiplicity either `0` or `n`. -/
def IsNSimpleSplit (G : SimpleGraph V) (I : Set V) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ u ∈ I, ∀ v ∈ I, u ≠ v → G.splitFactorMult u v = 0 ∨ G.splitFactorMult u v = n

/-- Definitional expansion of `SimpleGraph.IsNSimpleSplit`. -/
lemma isNSimpleSplit_def (G : SimpleGraph V) (I : Set V) (n : ℕ) :
    G.IsNSimpleSplit I n =
      (1 ≤ n ∧ ∀ u ∈ I, ∀ v ∈ I, u ≠ v →
        G.splitFactorMult u v = 0 ∨ G.splitFactorMult u v = n) := rfl

/-- Logical characterization of `SimpleGraph.IsNSimpleSplit`. -/
theorem isNSimpleSplit_iff {I : Set V} {n : ℕ} :
    G.IsNSimpleSplit I n ↔
      1 ≤ n ∧ ∀ u ∈ I, ∀ v ∈ I, u ≠ v →
        G.splitFactorMult u v = 0 ∨ G.splitFactorMult u v = n := Iff.rfl

/-- A finite split graph `G` with independent set `I` is *`ε`-linear* if `0 < ε` and every pair
of vertices in `I` with positive split-factor multiplicity has degree difference exactly `ε`. -/
def IsLinearSplit [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (I : Set V) (ε : ℕ) :
    Prop :=
  0 < ε ∧ ∀ u ∈ I, ∀ v ∈ I, 0 < G.splitFactorMult u v →
    Int.natAbs ((G.degree u : ℤ) - (G.degree v : ℤ)) = ε

/-- Definitional expansion of `SimpleGraph.IsLinearSplit`. -/
lemma isLinearSplit_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (I : Set V) (ε : ℕ) :
    G.IsLinearSplit I ε =
      (0 < ε ∧ ∀ u ∈ I, ∀ v ∈ I, 0 < G.splitFactorMult u v →
        Int.natAbs ((G.degree u : ℤ) - (G.degree v : ℤ)) = ε) := rfl

/-- Logical characterization of `SimpleGraph.IsLinearSplit`. -/
theorem isLinearSplit_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {I : Set V}
    {ε : ℕ} :
    G.IsLinearSplit I ε ↔
      0 < ε ∧ ∀ u ∈ I, ∀ v ∈ I, 0 < G.splitFactorMult u v →
        Int.natAbs ((G.degree u : ℤ) - (G.degree v : ℤ)) = ε := Iff.rfl

/-- A finite split graph `G` with partition `(K, I)` is *homogeneous* if `(K, I)` is a split
partition, `G` is split-balanced, and all vertices of `I` have the same degree. -/
def IsHomogeneousSplit [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (K I : Set V) :
    Prop :=
  G.IsSplitPartition K I ∧ G.IsSplitBalanced ∧ ∀ u ∈ I, ∀ v ∈ I, G.degree u = G.degree v

/-- Definitional expansion of `SimpleGraph.IsHomogeneousSplit`. -/
lemma isHomogeneousSplit_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (K I : Set V) :
    G.IsHomogeneousSplit K I =
      (G.IsSplitPartition K I ∧ G.IsSplitBalanced ∧
        ∀ u ∈ I, ∀ v ∈ I, G.degree u = G.degree v) := rfl

/-- Logical characterization of `SimpleGraph.IsHomogeneousSplit`. -/
theorem isHomogeneousSplit_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {K I : Set V} :
    G.IsHomogeneousSplit K I ↔
      G.IsSplitPartition K I ∧ G.IsSplitBalanced ∧
        ∀ u ∈ I, ∀ v ∈ I, G.degree u = G.degree v := Iff.rfl

/-- A split graph `G` with independent set `I` is *square-free* if no pair of vertices in `I` has
a positive perfect square as its split-factor multiplicity. -/
def IsSquareFreeSplit (G : SimpleGraph V) (I : Set V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ∀ k : ℕ, 0 < k → G.splitFactorMult u v ≠ k * k

/-- Definitional expansion of `SimpleGraph.IsSquareFreeSplit`. -/
lemma isSquareFreeSplit_def (G : SimpleGraph V) (I : Set V) :
    G.IsSquareFreeSplit I =
      (∀ u ∈ I, ∀ v ∈ I, ∀ k : ℕ, 0 < k → G.splitFactorMult u v ≠ k * k) := rfl

/-- Logical characterization of `SimpleGraph.IsSquareFreeSplit`. -/
theorem isSquareFreeSplit_iff {I : Set V} :
    G.IsSquareFreeSplit I ↔
      ∀ u ∈ I, ∀ v ∈ I, ∀ k : ℕ, 0 < k → G.splitFactorMult u v ≠ k * k := Iff.rfl

end Carriers

/-! ### 5. Split-graph 2-switch invariance -/

section SplitInvariance

variable {V : Type*} {G : SimpleGraph V}

private lemma sym2_ne_cross_of_mem_same {K I : Set V} (hdisj : Disjoint K I)
    {u v p q : V} (hsame : (u ∈ K ∧ v ∈ K) ∨ (u ∈ I ∧ v ∈ I))
    (hcross : (p ∈ K ∧ q ∈ I) ∨ (p ∈ I ∧ q ∈ K)) : s(u, v) ≠ s(p, q) := by
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hsame with ⟨huK, hvK⟩ | ⟨huI, hvI⟩ <;>
      rcases hcross with ⟨hpK, hqI⟩ | ⟨hpI, hqK⟩
    · exact Set.disjoint_left.mp hdisj hvK hqI
    · exact Set.disjoint_left.mp hdisj huK hpI
    · exact Set.disjoint_left.mp hdisj hpK huI
    · exact Set.disjoint_left.mp hdisj hqK hvI
  · rcases hsame with ⟨huK, hvK⟩ | ⟨huI, hvI⟩ <;>
      rcases hcross with ⟨hpK, hqI⟩ | ⟨hpI, hqK⟩
    · exact Set.disjoint_left.mp hdisj huK hqI
    · exact Set.disjoint_left.mp hdisj hvK hpI
    · exact Set.disjoint_left.mp hdisj hpK hvI
    · exact Set.disjoint_left.mp hdisj hqK huI

/-- Every valid 2-switch preserves every split partition `(K, I)` of `G`. -/
theorem IsSplitPartition.twoSwitchSwap {K I : Set V} (hKI : G.IsSplitPartition K I)
    {a b x y : V} (hq : G.IsTwoSwitchQuad a b x y) :
    (G.twoSwitchSwap a b x y).IsSplitPartition K I := by
  have hcross_ab : (a ∈ K ∧ b ∈ I) ∨ (a ∈ I ∧ b ∈ K) := by
    rcases hKI.two_mem_indep_of_isTwoSwitchQuad hq with
      ⟨haI, _, hbK, _⟩ | ⟨hbI, _, haK, _⟩
    · exact Or.inr ⟨haI, hbK⟩
    · exact Or.inl ⟨haK, hbI⟩
  have hcross_xy : (x ∈ K ∧ y ∈ I) ∨ (x ∈ I ∧ y ∈ K) := by
    rcases hKI.two_mem_indep_of_isTwoSwitchQuad hq with
      ⟨_, hyI, _, hxK⟩ | ⟨_, hxI, _, hyK⟩
    · exact Or.inl ⟨hxK, hyI⟩
    · exact Or.inr ⟨hxI, hyK⟩
  have hcross_ax : (a ∈ K ∧ x ∈ I) ∨ (a ∈ I ∧ x ∈ K) := by
    rcases hKI.two_mem_indep_of_isTwoSwitchQuad hq with
      ⟨haI, _, _, hxK⟩ | ⟨_, hxI, haK, _⟩
    · exact Or.inr ⟨haI, hxK⟩
    · exact Or.inl ⟨haK, hxI⟩
  have hcross_by : (b ∈ K ∧ y ∈ I) ∨ (b ∈ I ∧ y ∈ K) := by
    rcases hKI.two_mem_indep_of_isTwoSwitchQuad hq with
      ⟨_, hyI, hbK, _⟩ | ⟨hbI, _, _, hyK⟩
    · exact Or.inl ⟨hbK, hyI⟩
    · exact Or.inr ⟨hbI, hyK⟩
  refine ⟨hKI.disjoint, hKI.union_eq_univ, ?_, ?_⟩
  · intro u huK v hvK huv
    have hsame : (u ∈ K ∧ v ∈ K) ∨ (u ∈ I ∧ v ∈ I) := Or.inl ⟨huK, hvK⟩
    rw [twoSwitchSwap_adj]
    exact ⟨huv, Or.inr ⟨hKI.isClique huK hvK huv,
      sym2_ne_cross_of_mem_same hKI.disjoint hsame hcross_ab,
      sym2_ne_cross_of_mem_same hKI.disjoint hsame hcross_xy⟩⟩
  · intro u huI v hvI huv hadj
    have hsame : (u ∈ K ∧ v ∈ K) ∨ (u ∈ I ∧ v ∈ I) := Or.inr ⟨huI, hvI⟩
    rw [twoSwitchSwap_adj] at hadj
    rcases hadj.2 with (h1 | h2) | ⟨hGadj, _, _⟩
    · exact sym2_ne_cross_of_mem_same hKI.disjoint hsame hcross_ax h1
    · exact sym2_ne_cross_of_mem_same hKI.disjoint hsame hcross_by h2
    · exact hKI.isIndepSet huI hvI huv hGadj

/-- Applying any 2-switch `τ` preserves every split partition `(K, I)` of `G`. -/
theorem IsSplitPartition.twoSwitch_apply {K I : Set V} (hKI : G.IsSplitPartition K I)
    (τ : TwoSwitch V) : (τ.apply G).IsSplitPartition K I := by
  by_cases h : τ.IsActive G
  · rw [τ.apply_of_isActive h]
    exact hKI.twoSwitchSwap h
  · rw [τ.apply_of_not_isActive h]
    exact hKI

/-- Valid 2-switches preserve the class of split graphs. -/
theorem IsSplit.twoSwitchSwap (hG : G.IsSplit) {a b x y : V} (hq : G.IsTwoSwitchQuad a b x y) :
    (G.twoSwitchSwap a b x y).IsSplit := by
  rcases hG with ⟨K, I, hKI⟩
  exact ⟨K, I, hKI.twoSwitchSwap hq⟩

/-- On a finite vertex set, being a split graph depends only on the degree sequence. -/
theorem IsSplit.of_degree_eq [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsSplit) (hdeg : ∀ v, G.degree v = H.degree v) : H.IsSplit := by
  have hpath := reflTransGen_isTwoSwitchAdj_of_degree_eq hdeg
  have hpres : ∀ {K : SimpleGraph V}, Relation.ReflTransGen IsTwoSwitchAdj G K → K.IsSplit := by
    intro K hp
    induction hp with
    | refl => exact hG
    | tail _ hstep ih =>
      rcases hstep with ⟨a, b, x, y, hq, rfl⟩
      exact ih.twoSwitchSwap hq
  exact hpres hpath

/-- On a finite vertex set, valid 2-switches preserve split-balanced graphs. -/
theorem IsSplitBalanced.twoSwitchSwap [Finite V] (hG : G.IsSplitBalanced)
    {a b x y : V} (hq : G.IsTwoSwitchQuad a b x y) :
    (G.twoSwitchSwap a b x y).IsSplitBalanced := by
  have hsplit : G.IsSplit := hG.isSplit
  have hsplit' : (G.twoSwitchSwap a b x y).IsSplit := hsplit.twoSwitchSwap hq
  rw [hsplit'.isSplitBalanced_iff_existsUnique_isSplitPartition]
  rw [hsplit.isSplitBalanced_iff_existsUnique_isSplitPartition] at hG
  have hiff : ∀ p : Set V × Set V,
      (G.twoSwitchSwap a b x y).IsSplitPartition p.1 p.2 ↔ G.IsSplitPartition p.1 p.2 := by
    intro ⟨K, I⟩
    refine ⟨fun hKI' ↦ ?_, fun hKI ↦ hKI.twoSwitchSwap hq⟩
    have hback := hKI'.twoSwitchSwap hq.isTwoSwitchQuad_twoSwitchSwap
    rwa [hq.twoSwitchSwap_twoSwitchSwap] at hback
  rcases hG with ⟨p, hp, huniq⟩
  exact ⟨p, (hiff p).mpr hp, fun q hq' ↦ huniq q ((hiff q).mp hq')⟩

/-- On a finite vertex set, applying any 2-switch preserves split-balanced graphs. -/
theorem IsSplitBalanced.twoSwitch_apply [Finite V] (hG : G.IsSplitBalanced) (τ : TwoSwitch V) :
    (τ.apply G).IsSplitBalanced := by
  by_cases h : τ.IsActive G
  · rw [τ.apply_of_isActive h]
    exact hG.twoSwitchSwap h
  · rw [τ.apply_of_not_isActive h]
    exact hG

/-- On a finite vertex set, being split-balanced depends only on the degree sequence. -/
theorem IsSplitBalanced.of_degree_eq [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsSplitBalanced) (hdeg : ∀ v, G.degree v = H.degree v) : H.IsSplitBalanced := by
  have hpath := reflTransGen_isTwoSwitchAdj_of_degree_eq hdeg
  have hpres : ∀ {K : SimpleGraph V},
      Relation.ReflTransGen IsTwoSwitchAdj G K → K.IsSplitBalanced := by
    intro K hp
    induction hp with
    | refl => exact hG
    | tail _ hstep ih =>
      rcases hstep with ⟨a, b, x, y, hq, rfl⟩
      exact ih.twoSwitchSwap hq
  exact hpres hpath

end SplitInvariance

/-! ### 6. Concrete non-degenerate witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 4`: `pathGraph 4` has 2-switch degree `1`. -/
theorem twoSwitchDegree_pathGraph_four : (pathGraph 4).twoSwitchDegree = 1 := by
  rw [twoSwitchDegree_def]
  have hset : {H : SimpleGraph (Fin 4) | (pathGraph 4).IsTwoSwitchAdj H} =
      {(pathGraph 4).twoSwitchSwap 0 1 2 3} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, b, x, y, hq, rfl⟩
      have hpart := isSplitPartition_pathGraph_four.two_mem_indep_of_isTwoSwitchQuad hq
      have hbad : ∀ u v : Fin 4, u ∈ ({0, 3} : Set (Fin 4)) → v ∈ ({0, 3} : Set (Fin 4)) →
          u ≠ v → (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) := by
        intro u v hu hv hne
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
      have hcl : ∀ u v : Fin 4, u ∈ ({1, 2} : Set (Fin 4)) → v ∈ ({1, 2} : Set (Fin 4)) →
          u ≠ v → (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
        intro u v hu hv hne
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
      rcases hpart with ⟨haI, hyI, hbK, hxK⟩ | ⟨hbI, hxI, haK, hyK⟩
      · rcases hbad a y haI hyI hq.ne_ay with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hcl b x hbK hxK hq.ne_bx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exfalso; exact absurd hq.adj_ab (by decide)
        · exfalso; exact absurd hq.adj_ab (by decide)
        · exact twoSwitchSwap_rev (pathGraph 4) 0 1 2 3
      · rcases hbad b x hbI hxI hq.ne_bx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hcl a y haK hyK hq.ne_ay with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact twoSwitchSwap_flip_edges (pathGraph 4) 0 1 2 3
        · exfalso; exact absurd hq.adj_ab (by decide)
        · exfalso; exact absurd hq.adj_ab (by decide)
        · exact twoSwitchSwap_swap_edges (pathGraph 4) 0 1 2 3
    · rintro rfl
      exact twoSwitchSwap_isTwoSwitchAdj isTwoSwitchQuad_pathGraph_four
  rw [hset, Set.ncard_singleton]

/-- Concrete `[Nontrivial]` witness on `Fin 4`: `diamondGraph` has 2-switch degree `0`. -/
theorem twoSwitchDegree_diamondGraph : diamondGraph.twoSwitchDegree = 0 := by
  rw [twoSwitchDegree_def]
  have hset : {H : SimpleGraph (Fin 4) | diamondGraph.IsTwoSwitchAdj H} = ∅ := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨a, b, x, y, hq, _⟩
    have hax : (a = 0 ∧ x = 3) ∨ (a = 3 ∧ x = 0) := by
      have h := hq.not_adj_ax
      rw [diamondGraph_adj] at h
      push Not at h
      exact h hq.ne_ax
    have hby : (b = 0 ∧ y = 3) ∨ (b = 3 ∧ y = 0) := by
      have h := hq.not_adj_by
      rw [diamondGraph_adj] at h
      push Not at h
      exact h hq.ne_by
    rcases hax with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hby with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hq.ne_ab rfl
    · exact hq.ne_ay rfl
    · exact hq.ne_ay rfl
    · exact hq.ne_ab rfl
  rw [hset, Set.ncard_empty]

end Witnesses

end SimpleGraph
