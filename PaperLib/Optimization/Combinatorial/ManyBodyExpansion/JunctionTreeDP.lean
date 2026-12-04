module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Exact Message-Passing and Junction-Tree Dynamic Programming

This module develops exact dynamic programming for pairwise graphical objectives on finite
graphs into arbitrary linearly ordered commutative monoids (covering `ℝ`, `ℤ`, `ℚ`, and `ℕ`):

1. **Pairwise objectives and bag cardinalities**
   (`PaperLib.Optimization.ManyBodyExpansion.IsGlobalMin`,
   `PaperLib.Optimization.ManyBodyExpansion.pairwiseObj`,
   `PaperLib.Optimization.ManyBodyExpansion.pairEdgeCost`,
   `PaperLib.Optimization.ManyBodyExpansion.bagStateCard`,
   `PaperLib.Optimization.ManyBodyExpansion.maxBagStateCard`): global optimality, canonical unary
   plus `Sym2` edge-potential objectives, symmetric `Sym2.lift` pairwise cost constructor, and
   bag product state-space bounds under treewidth hypotheses.
2. **Exact tree and forest message passing**
   (`PaperLib.Optimization.ManyBodyExpansion.treeSubtreeMin`,
   `PaperLib.Optimization.ManyBodyExpansion.treeMessage`,
   `PaperLib.Optimization.ManyBodyExpansion.treeBacktrack`,
   `PaperLib.Optimization.ManyBodyExpansion.forestBacktrack`): bottom-up response-function
   recursion on rooted trees via strict sector-size well-founded induction, top-down argmin
   backtracking, exact subtree optimality invariants, and connected-component decomposition for
   arbitrary forests.
3. **Exact junction-tree dynamic programming**
   (`PaperLib.Optimization.ManyBodyExpansion.jtBagVal`,
   `PaperLib.Optimization.ManyBodyExpansion.jtMessage`,
   `PaperLib.Optimization.ManyBodyExpansion.jtBacktrack`): bag-potential partitioning of
   arbitrary tree decompositions, running-intersection separation of strictly-below subtree
   vertex sets, bottom-up separator message passing, global consistency via connected vertex
   fibers, exact global optimality of top-down backtracking, and table-size bounds in terms of
   treewidth.
4. **Internal non-vacuity checks**: `[Nontrivial]` separations on `pathGraph 3` and
   `completeGraph (Fin 2)` with binary state spaces `Fin 2`.

## Main declarations

- `PaperLib.Optimization.ManyBodyExpansion.IsGlobalMin`,
  `PaperLib.Optimization.ManyBodyExpansion.isGlobalMin_def`,
  `PaperLib.Optimization.ManyBodyExpansion.isGlobalMin_iff`
- `PaperLib.Optimization.ManyBodyExpansion.pairwiseObj`,
  `PaperLib.Optimization.ManyBodyExpansion.pairwiseObj_def`,
  `PaperLib.Optimization.ManyBodyExpansion.pairEdgeCost`,
  `PaperLib.Optimization.ManyBodyExpansion.pairEdgeCost_mk`
- `PaperLib.Optimization.ManyBodyExpansion.bagStateCard`,
  `PaperLib.Optimization.ManyBodyExpansion.bagStateCard_eq_card_pi`,
  `PaperLib.Optimization.ManyBodyExpansion.maxBagStateCard`,
  `PaperLib.Optimization.ManyBodyExpansion.bagStateCard_le_pow_of_widthLe`
- `PaperLib.Optimization.ManyBodyExpansion.edgeAssign`,
  `PaperLib.Optimization.ManyBodyExpansion.treeSubtreeMin`,
  `PaperLib.Optimization.ManyBodyExpansion.treeMessage`,
  `PaperLib.Optimization.ManyBodyExpansion.treeSubtreeMin_eq`,
  `PaperLib.Optimization.ManyBodyExpansion.treeMessage_eq`,
  `PaperLib.Optimization.ManyBodyExpansion.treeSubtreeObj`,
  `PaperLib.Optimization.ManyBodyExpansion.treeSubtreeMin_le_treeSubtreeObj`,
  `PaperLib.Optimization.ManyBodyExpansion.treeBacktrack`,
  `PaperLib.Optimization.ManyBodyExpansion.treeBacktrack_isGlobalMin`,
  `PaperLib.Optimization.ManyBodyExpansion.treeSubtreeMin_root_eq_globalMin`,
  `PaperLib.Optimization.ManyBodyExpansion.forestBacktrack`,
  `PaperLib.Optimization.ManyBodyExpansion.forestBacktrack_isGlobalMin`
- `PaperLib.Optimization.ManyBodyExpansion.vBag`,
  `PaperLib.Optimization.ManyBodyExpansion.eBag`,
  `PaperLib.Optimization.ManyBodyExpansion.bagPotential`,
  `PaperLib.Optimization.ManyBodyExpansion.pairwiseObj_eq_sum_bagPotential`
- `PaperLib.Optimization.ManyBodyExpansion.separator`,
  `PaperLib.Optimization.ManyBodyExpansion.subtreeVerts`,
  `PaperLib.Optimization.ManyBodyExpansion.subtreeVerts_inter_bag_eq`,
  `PaperLib.Optimization.ManyBodyExpansion.disjoint_subtreeVerts_sdiff_of_isChild_ne`,
  `PaperLib.Optimization.ManyBodyExpansion.disjoint_subtreeVerts_sdiff_bag`
- `PaperLib.Optimization.ManyBodyExpansion.jtBagVal`,
  `PaperLib.Optimization.ManyBodyExpansion.jtMessage`,
  `PaperLib.Optimization.ManyBodyExpansion.jtBagVal_eq`,
  `PaperLib.Optimization.ManyBodyExpansion.jtMessage_eq`,
  `PaperLib.Optimization.ManyBodyExpansion.jtBacktrack`,
  `PaperLib.Optimization.ManyBodyExpansion.jtBacktrack_isGlobalMin`,
  `PaperLib.Optimization.ManyBodyExpansion.jtBagVal_root_eq_globalMin`,
  `PaperLib.Optimization.ManyBodyExpansion.sum_bagStateCard_le`,
  `PaperLib.Optimization.ManyBodyExpansion.sum_bagStateCard_le_of_widthLe`
-/

public section

namespace PaperLib.Optimization.ManyBodyExpansion

/-! ### Global Optimality, Pairwise Objectives, and Bag State Cardinalities -/

section GlobalMin

variable {Y R : Type*} [LE R]

/-- An assignment `x : Y` is a global minimizer of `f : Y → R` if `f x ≤ f y` for all `y : Y`. -/
@[expose] def IsGlobalMin (f : Y → R) (x : Y) : Prop :=
  ∀ y : Y, f x ≤ f y

/-- Definitional expansion of `IsGlobalMin`. -/
lemma isGlobalMin_def (f : Y → R) (x : Y) : IsGlobalMin f x = (∀ y : Y, f x ≤ f y) := rfl

/-- Characterization of `IsGlobalMin`. -/
@[grind =]
lemma isGlobalMin_iff {f : Y → R} {x : Y} : IsGlobalMin f x ↔ ∀ y : Y, f x ≤ f y := Iff.rfl

/-- Applying a global minimizer predicate to any point `y : Y`. -/
lemma IsGlobalMin.le {f : Y → R} {x : Y} (hx : IsGlobalMin f x) (y : Y) : f x ≤ f y := hx y

end GlobalMin

section PairwiseObjective

variable {V S R : Type*}

/-- Canonical pairwise objective over a finite graph `G : SimpleGraph V` combining unary vertex
potentials `unary` and edge potentials `edgeCost` indexed by `Sym2 V`. -/
noncomputable def pairwiseObj [Fintype V] {X : V → Type*} [AddCommMonoid R]
    (G : SimpleGraph V) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) (x : ∀ v, X v) : R := by
  classical
  exact ∑ v : V, unary v (x v) + ∑ e ∈ G.edgeFinset, edgeCost e (fun v _ ↦ x v)

/-- Definitional expansion of `pairwiseObj`. -/
lemma pairwiseObj_def [Fintype V] {X : V → Type*} [AddCommMonoid R] (G : SimpleGraph V)
    (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R)
    (x : ∀ v, X v) :
    pairwiseObj G unary edgeCost x = by
      classical
      exact ∑ v : V, unary v (x v) + ∑ e ∈ G.edgeFinset, edgeCost e (fun v _ ↦ x v) := by rfl

/-- Build an edge potential on `Sym2 V` with uniform state space `S` from a symmetric pairwise
cost function `B : V → V → S → S → R` via `Sym2.lift`. -/
noncomputable def pairEdgeCost [Zero R] (B : V → V → S → S → R)
    (hB : ∀ u v a b, B u v a b = B v u b a) (e : Sym2 V) (φ : ∀ v, v ∈ e → S) : R := by
  classical
  let f : V → V → (V → Option S) → R := fun u v ψ ↦
    match ψ u, ψ v with
    | some a, some b => B u v a b
    | _, _ => 0
  have hf : ∀ u v, f u v = f v u := by
    intro u v
    funext ψ
    cases hu : ψ u <;> cases hv : ψ v <;> simp [f, hu, hv, hB]
  exact Sym2.lift ⟨f, hf⟩ e (fun w ↦ if hw : w ∈ e then some (φ w hw) else none)

/-- Evaluation of `pairEdgeCost` on an unordered pair `s(u, v)`. -/
@[simp]
theorem pairEdgeCost_mk [Zero R] (B : V → V → S → S → R)
    (hB : ∀ u v a b, B u v a b = B v u b a) (u v : V) (φ : ∀ w, w ∈ s(u, v) → S) :
    pairEdgeCost B hB s(u, v) φ =
      B u v (φ u (Sym2.mem_mk_left u v)) (φ v (Sym2.mem_mk_right u v)) := by
  classical
  simp [pairEdgeCost]

end PairwiseObjective

section BagCardinality

variable {V I : Type*}

/-- Number of joint state assignments to the vertices in bag `B t`. -/
noncomputable def bagStateCard [Fintype V] (X : V → Type*) [∀ v, Fintype (X v)]
    (B : I → Set V) (t : I) : ℕ := by
  classical
  exact ∏ v ∈ (B t).toFinset, Fintype.card (X v)

/-- Definitional expansion of `bagStateCard`. -/
lemma bagStateCard_def [Fintype V] (X : V → Type*) [∀ v, Fintype (X v)]
    (B : I → Set V) (t : I) :
    bagStateCard X B t = by
      classical
      exact ∏ v ∈ (B t).toFinset, Fintype.card (X v) := by rfl

/-- `bagStateCard X B t` equals the cardinality of the dependent function space `∀ v : B t, X v.1`.
-/
theorem bagStateCard_eq_card_pi [Fintype V] (X : V → Type*) [∀ v, Fintype (X v)]
    (B : I → Set V) (t : I) :
    bagStateCard X B t = by classical exact Fintype.card (∀ v : B t, X v.1) := by
  classical
  rw [bagStateCard_def, Fintype.card_pi]
  refine Finset.prod_bij (fun v hv ↦ ⟨v, Set.mem_toFinset.mp hv⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun v _ ↦ ⟨v.1, Set.mem_toFinset.mpr v.2, Subtype.ext rfl⟩) (fun _ _ ↦ rfl)

/-- Maximum bag state-space cardinality over all bags `t : I`. -/
noncomputable def maxBagStateCard [Fintype I] [Nonempty I] [Fintype V] (X : V → Type*)
    [∀ v, Fintype (X v)] (B : I → Set V) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (bagStateCard X B)

/-- Every bag's state-space cardinality is bounded by `maxBagStateCard`. -/
theorem bagStateCard_le_maxBagStateCard [Fintype I] [Nonempty I] [Fintype V] (X : V → Type*)
    [∀ v, Fintype (X v)] (B : I → Set V) (t : I) :
    bagStateCard X B t ≤ maxBagStateCard X B :=
  Finset.le_sup' (bagStateCard X B) (Finset.mem_univ t)

/-- If `(T, B)` is a tree decomposition of width at most `τ` and each variable has at most `q > 0`
states, then every bag has at most `q ^ (τ + 1)` joint states. -/
theorem bagStateCard_le_pow_of_widthLe [Fintype V] {G : SimpleGraph V} {T : SimpleGraph I}
    {B : I → Set V} {τ q : ℕ} (X : V → Type*) [∀ v, Fintype (X v)]
    (hTD : G.IsTreeDecompositionOfWidthLe T B τ) (hq : ∀ v, Fintype.card (X v) ≤ q)
    (hq_pos : 0 < q) (t : I) :
    bagStateCard X B t ≤ q ^ (τ + 1) := by
  classical
  rw [bagStateCard_def]
  have hprod : ∏ v ∈ (B t).toFinset, Fintype.card (X v) ≤ ∏ _v ∈ (B t).toFinset, q := by
    gcongr with v _
    exact hq v
  rw [Finset.prod_const] at hprod
  have hcard : (B t).toFinset.card ≤ τ + 1 := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    exact (hTD.2 t).2
  exact hprod.trans (Nat.pow_le_pow_right hq_pos hcard)

/-- If `V` is nonempty and every state space `X v` is nonempty, `0 < q` is automatic in
`bagStateCard_le_pow_of_widthLe`. -/
theorem bagStateCard_le_pow_of_widthLe_of_nonempty [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {T : SimpleGraph I} {B : I → Set V} {τ q : ℕ} (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, Nonempty (X v)] (hTD : G.IsTreeDecompositionOfWidthLe T B τ)
    (hq : ∀ v, Fintype.card (X v) ≤ q) (t : I) :
    bagStateCard X B t ≤ q ^ (τ + 1) :=
  let v₀ : V := Classical.arbitrary V
  bagStateCard_le_pow_of_widthLe X hTD hq (Fintype.card_pos.trans_le (hq v₀)) t

end BagCardinality

/-! ### Edge Assignment and Tree Sector Helpers -/

section Helpers

variable {V : Type*}

/-- Construct a local edge assignment on `s(u, v)` from values `xu : X u` and `xv : X v` when
`u ≠ v`. -/
noncomputable def edgeAssign {X : V → Type*} {u v : V} (huv : u ≠ v) (xu : X u) (xv : X v) :
    ∀ w, w ∈ s(u, v) → X w := by
  classical
  exact fun w hw ↦
    if hwu : w = u then hwu ▸ xu
    else
      have hwv : w = v := by
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact (hwu rfl).elim
        · rfl
      hwv ▸ xv

@[simp]
lemma edgeAssign_left {X : V → Type*} {u v : V} (huv : u ≠ v) (xu : X u) (xv : X v) :
    edgeAssign huv xu xv u (Sym2.mem_mk_left u v) = xu := by
  classical
  simp [edgeAssign]

@[simp]
lemma edgeAssign_right {X : V → Type*} {u v : V} (huv : u ≠ v) (xu : X u) (xv : X v) :
    edgeAssign huv xu xv v (Sym2.mem_mk_right u v) = xv := by
  classical
  simp only [edgeAssign, huv.symm, ↓reduceDIte]

/-- Restricting a global assignment `y` to `{u, v}` agrees with `edgeAssign huv (y u) (y v)`. -/
lemma edgeAssign_eq_restrict {X : V → Type*} {u v : V} (huv : u ≠ v) (y : ∀ w, X w) :
    edgeAssign huv (y u) (y v) = fun w _ ↦ y w := by
  classical
  funext w hw
  rcases Sym2.mem_iff.mp hw with rfl | rfl
  · simp
  · simp

private lemma sector_ncard_lt_of_isChild [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {o p c : V} (hc : hT.IsChild o p c) :
    (hT.sector o c).ncard < (hT.sector o p).ncard := by
  refine Set.ncard_lt_ncard ⟨fun w hw ↦ ?_, fun hsub ↦ ?_⟩ (Set.toFinite _)
  · rw [hT.mem_sector_iff] at hw ⊢
    exact hT.isAncestor_trans hc.isAncestor hw
  · exact hT.notMem_sector_of_isChild hc (hsub (hT.self_mem_sector o p))

end Helpers

/-! ### Exact Message Passing on Trees and Forests -/

section TreeSubtreeObj

variable {V R : Type*} [Fintype V] {T : SimpleGraph V} {X : V → Type*} [AddCommMonoid R]

/-- Partial pairwise objective restricted to the rooted subtree `hT.sector o i`. -/
noncomputable def treeSubtreeObj (hT : T.IsTree) (o : V) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) (i : V) (y : ∀ v, X v) : R := by
  classical
  exact ∑ v ∈ (hT.sector o i).toFinset, unary v (y v) +
    ∑ e ∈ T.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ hT.sector o i),
      edgeCost e (fun v _ ↦ y v)

/-- At the root `o`, `treeSubtreeObj` coincides with the full `pairwiseObj`. -/
theorem treeSubtreeObj_root (hT : T.IsTree) (o : V) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) (y : ∀ v, X v) :
    treeSubtreeObj hT o unary edgeCost o y = pairwiseObj T unary edgeCost y := by
  classical
  rw [treeSubtreeObj, pairwiseObj]
  congr 1
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext v
    simp
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext e
    simp

omit [Fintype V] in
private lemma isChild_edge_case {T : SimpleGraph V} (hT : T.IsTree) {o i u v : V}
    (huv : hT.IsChild o u v) (hu : u ∈ hT.sector o i) :
    (v ∈ hT.children o i ∧ s(u, v) = s(v, i)) ∨
      (∃ c ∈ hT.children o i, u ∈ hT.sector o c ∧ v ∈ hT.sector o c) := by
  by_cases hui : u = i
  · subst hui
    exact Or.inl ⟨huv, Sym2.eq_swap⟩
  · obtain ⟨c, ⟨hic, huc⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := i)
      (v := u)).mp ⟨hu, hui⟩
    exact Or.inr ⟨c, hic, huc, hT.isAncestor_trans huc huv.isAncestor⟩

private lemma treeSubtreeObj_eq [T.LocallyFinite] (hT : T.IsTree) (o : V) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) (i : V) (y : ∀ v, X v) :
    treeSubtreeObj hT o unary edgeCost i y =
      unary i (y i) + ∑ c ∈ (hT.childrenFinset o i).attach,
        (edgeCost s(c.1, i) (fun v _ ↦ y v) +
          treeSubtreeObj hT o unary edgeCost c.1 y) := by
  classical
  have hdisj_vert : Set.PairwiseDisjoint (hT.childrenFinset o i : Set V)
      (fun c ↦ (hT.sector o c).toFinset) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.mem_coe, hT.mem_childrenFinset_iff] at hc₁ hc₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [Set.mem_toFinset] at hw₁ hw₂
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) hw₁ hw₂
  have hsec_eq : (hT.sector o i).toFinset = insert i
      ((hT.childrenFinset o i).biUnion fun c ↦ (hT.sector o c).toFinset) := by
    ext v
    simp only [Set.mem_toFinset, Finset.mem_insert, Finset.mem_biUnion,
      hT.mem_childrenFinset_iff]
    constructor
    · intro hv
      by_cases hvi : v = i
      · exact Or.inl hvi
      · obtain ⟨c, ⟨hic, hvc⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := i) (v := v)).mp ⟨hv, hvi⟩
        exact Or.inr ⟨c, hic, hvc⟩
    · rintro (hvi | ⟨c, hic, hvc⟩)
      · rw [hvi]; exact hT.self_mem_sector o i
      · exact hT.isAncestor_trans hic.isAncestor hvc
  have hi_not_biUnion : i ∉ (hT.childrenFinset o i).biUnion fun c ↦ (hT.sector o c).toFinset := by
    simp only [Finset.mem_biUnion, hT.mem_childrenFinset_iff, Set.mem_toFinset, not_exists,
      not_and]
    intro c hc
    exact hT.notMem_sector_of_isChild hc
  have hsum_vert : ∑ v ∈ (hT.sector o i).toFinset, unary v (y v) =
      unary i (y i) + ∑ c ∈ (hT.childrenFinset o i).attach,
        ∑ v ∈ (hT.sector o c.1).toFinset, unary v (y v) := by
    rw [hsec_eq, Finset.sum_insert hi_not_biUnion, Finset.sum_biUnion hdisj_vert,
      ← Finset.sum_attach (hT.childrenFinset o i) (fun c ↦ ∑ v ∈ (hT.sector o c).toFinset,
        unary v (y v))]
  let E (u : V) : Finset (Sym2 V) :=
    T.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ hT.sector o u
  let P : Finset (Sym2 V) := (hT.childrenFinset o i).image fun c ↦ s(c, i)
  have hdisj_edge : Set.PairwiseDisjoint (hT.childrenFinset o i : Set V) E := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.mem_coe, hT.mem_childrenFinset_iff] at hc₁ hc₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [E, Finset.mem_filter] at he₁ he₂
    obtain ⟨u, hu⟩ := Quot.exists_rep e
    have hu₁ : u.1 ∈ hT.sector o c₁ := he₁.2 u.1 (hu ▸ Sym2.mem_mk_left u.1 u.2)
    have hu₂ : u.1 ∈ hT.sector o c₂ := he₂.2 u.1 (hu ▸ Sym2.mem_mk_left u.1 u.2)
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) hu₁ hu₂
  have hP_disj : Disjoint P ((hT.childrenFinset o i).biUnion E) := by
    rw [Finset.disjoint_left]
    intro e heP heU
    simp only [P, Finset.mem_image, hT.mem_childrenFinset_iff] at heP
    simp only [Finset.mem_biUnion, E, Finset.mem_filter, hT.mem_childrenFinset_iff] at heU
    obtain ⟨c₁, _, rfl⟩ := heP
    obtain ⟨c₂, hc₂, _, hmem⟩ := heU
    exact hT.notMem_sector_of_isChild hc₂ (hmem i (Sym2.mem_mk_right c₁ i))
  have hE_eq : E i = P ∪ (hT.childrenFinset o i).biUnion E := by
    ext e
    simp only [Finset.mem_union, P, Finset.mem_image, Finset.mem_biUnion, E,
      Finset.mem_filter, hT.mem_childrenFinset_iff]
    constructor
    · intro ⟨heT, hesec⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : T.Adj u v := T.mem_edgeFinset.mp heT
        have hu : u ∈ hT.sector o i := hesec u (Sym2.mem_mk_left u v)
        have hv : v ∈ hT.sector o i := hesec v (Sym2.mem_mk_right u v)
        rcases hT.adj_iff_isChild_or_isChild (o := o) |>.mp hadj with huv | hvu
        · rcases isChild_edge_case hT huv hu with ⟨hc, heq⟩ | ⟨c, hc, huc, hvc⟩
          · exact Or.inl ⟨v, hc, heq.symm⟩
          · refine Or.inr ⟨c, hc, heT, fun w hw ↦ ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
        · rcases isChild_edge_case hT hvu hv with ⟨hc, heq⟩ | ⟨c, hc, hvc, huc⟩
          · exact Or.inl ⟨u, hc, heq.symm.trans Sym2.eq_swap⟩
          · refine Or.inr ⟨c, hc, heT, fun w hw ↦ ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, heT, hmem⟩)
      · refine ⟨T.mem_edgeFinset.mpr hc.adj.symm, fun w hw ↦ ?_⟩
        rcases Sym2.mem_iff.mp hw with hwc | hwi
        · rw [hwc]; exact hc.isAncestor
        · rw [hwi]; exact hT.self_mem_sector o i
      · exact ⟨heT, fun w hw ↦ hT.isAncestor_trans hc.isAncestor (hmem w hw)⟩
  have hinj_P : Set.InjOn (fun c : V ↦ s(c, i)) (hT.childrenFinset o i : Set V) := by
    intro c₁ hc₁ c₂ hc₂ heq
    rw [Finset.mem_coe, hT.mem_childrenFinset_iff] at hc₁ hc₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact (hc₁.ne h1.symm).elim
  have hsum_edge : ∑ e ∈ E i, edgeCost e (fun v _ ↦ y v) =
      (∑ c ∈ (hT.childrenFinset o i).attach, edgeCost s(c.1, i) (fun v _ ↦ y v)) +
        ∑ c ∈ (hT.childrenFinset o i).attach,
          ∑ e ∈ E c.1, edgeCost e (fun v _ ↦ y v) := by
    rw [hE_eq, Finset.sum_union hP_disj, Finset.sum_image hinj_P,
      Finset.sum_biUnion hdisj_edge,
      ← Finset.sum_attach (hT.childrenFinset o i) (fun c ↦ edgeCost s(c, i) (fun v _ ↦ y v)),
      ← Finset.sum_attach (hT.childrenFinset o i) (fun c ↦ ∑ e ∈ E c, edgeCost e (fun v _ ↦ y v))]
  have hobj_eq : treeSubtreeObj hT o unary edgeCost i y =
      ∑ v ∈ (hT.sector o i).toFinset, unary v (y v) + ∑ e ∈ E i, edgeCost e (fun v _ ↦ y v) := by
    rw [treeSubtreeObj]
  have hobj_c : ∀ c : (hT.childrenFinset o i),
      treeSubtreeObj hT o unary edgeCost c.1 y =
        ∑ v ∈ (hT.sector o c.1).toFinset, unary v (y v) +
          ∑ e ∈ E c.1, edgeCost e (fun v _ ↦ y v) := by
    intro c
    rw [treeSubtreeObj]
  rw [hobj_eq, hsum_vert, hsum_edge]
  simp_rw [hobj_c, Finset.sum_add_distrib]
  ac_rfl

end TreeSubtreeObj

section TreeDP

variable {V R : Type*} [Fintype V] {T : SimpleGraph V} {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)] [AddCommMonoid R] [LinearOrder R]

/-- Bottom-up optimal subtree value `treeSubtreeMin hT o unary edgeCost i xi` at vertex `i`
conditioned on `x i = xi` in the rooted tree `(T, o)`. -/
noncomputable def treeSubtreeMin (hT : T.IsTree) (o : V) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) (i : V) (xi : X i) : R := by
  classical
  exact unary i xi +
    ∑ c ∈ (@Finset.filter V (hT.IsChild o i) (Classical.decPred _) Finset.univ).attach,
      Finset.univ.inf' Finset.univ_nonempty fun xc : X c.1 ↦
        have hc : hT.IsChild o i c.1 := (Finset.mem_filter.mp c.2).2
        edgeCost s(c.1, i) (edgeAssign hc.adj.ne.symm xc xi) +
          treeSubtreeMin hT o unary edgeCost c.1 xc
termination_by (hT.sector o i).ncard
decreasing_by
  classical
  exact sector_ncard_lt_of_isChild hT ((Finset.mem_filter.mp c.2).2)

/-- Bottom-up response message sent from child `c` to parent `p` in the rooted tree `(T, o)`. -/
noncomputable def treeMessage (hT : T.IsTree) (o : V) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) (c p : V)
    (hc : hT.IsChild o p c) (xp : X p) : R :=
  Finset.univ.inf' Finset.univ_nonempty fun xc : X c ↦
    edgeCost s(c, p) (edgeAssign hc.adj.ne.symm xc xp) +
      treeSubtreeMin hT o unary edgeCost c xc

/-- Definitional equation for `treeMessage`. -/
theorem treeMessage_eq (hT : T.IsTree) (o : V) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) (c p : V)
    (hc : hT.IsChild o p c) (xp : X p) :
    treeMessage hT o unary edgeCost c p hc xp =
      Finset.univ.inf' Finset.univ_nonempty fun xc : X c ↦
        edgeCost s(c, p) (edgeAssign hc.adj.ne.symm xc xp) +
          treeSubtreeMin hT o unary edgeCost c xc := by rfl

/-- Bottom-up dynamic-programming recursion equation for `treeSubtreeMin` in terms of
`treeMessage` over `hT.childrenFinset o i`. -/
theorem treeSubtreeMin_eq [T.LocallyFinite] (hT : T.IsTree) (o : V) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) (i : V) (xi : X i) :
    treeSubtreeMin hT o unary edgeCost i xi =
      unary i xi + ∑ c ∈ (hT.childrenFinset o i).attach,
        treeMessage hT o unary edgeCost c.1 i (hT.mem_childrenFinset_iff.mp c.2) xi := by
  classical
  conv_lhs => unfold treeSubtreeMin
  congr 1
  refine Finset.sum_bij
    (fun c _ ↦ ⟨c.1, hT.mem_childrenFinset_iff.mpr (Finset.mem_filter.mp c.2).2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(hT.childrenFinset o i) → V) h))
    (fun c _ ↦ ⟨⟨c.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hT.mem_childrenFinset_iff.mp c.2⟩⟩, Finset.mem_attach _ _,
      Subtype.ext rfl⟩)
    (fun _ _ ↦ by simp only [treeMessage])

/-- Top-down argmin backtracking assignment on a rooted tree `(T, o)`. -/
noncomputable def treeBacktrack (hT : T.IsTree) (o : V) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) (v : V) : X v := by
  classical
  exact if hv : v = o then
    hv ▸ Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (treeSubtreeMin hT o unary edgeCost o))
  else
    let p := hT.treeParent o v
    let hc := hT.isChild_treeParent hv
    let xp := treeBacktrack hT o unary edgeCost p
    Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty fun xc : X v ↦
      edgeCost s(v, p) (edgeAssign hc.adj.ne.symm xc xp) +
        treeSubtreeMin hT o unary edgeCost v xc)
termination_by T.vertexLength o v
decreasing_by
  have := hT.vertexLength_treeParent_add_one hv
  omega

private lemma treeSubtreeMin_root_backtrack (hT : T.IsTree) (o : V) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) :
    Finset.univ.inf' Finset.univ_nonempty (treeSubtreeMin hT o unary edgeCost o) =
      treeSubtreeMin hT o unary edgeCost o (treeBacktrack hT o unary edgeCost o) := by
  classical
  have hbt : treeBacktrack hT o unary edgeCost o =
      Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (treeSubtreeMin hT o unary edgeCost o)) := by
    conv_lhs => unfold treeBacktrack
    simp
  rw [hbt]
  exact (Classical.choose_spec (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (treeSubtreeMin hT o unary edgeCost o))).2

private lemma treeBacktrack_child (hT : T.IsTree) (o : V) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) {c p : V} (hc : hT.IsChild o p c) :
    treeMessage hT o unary edgeCost c p hc (treeBacktrack hT o unary edgeCost p) =
      edgeCost s(c, p) (fun w _ ↦ treeBacktrack hT o unary edgeCost w) +
        treeSubtreeMin hT o unary edgeCost c (treeBacktrack hT o unary edgeCost c) := by
  classical
  have hcne : c ≠ o := hc.ne_root
  have hp_eq : hT.treeParent o c = p := hT.isAncestor_treeParent_of_isChild hc
  have hbt : treeBacktrack hT o unary edgeCost c =
      Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty fun xc : X c ↦
        edgeCost s(c, hT.treeParent o c)
          (edgeAssign (hT.isChild_treeParent hcne).adj.ne.symm xc
            (treeBacktrack hT o unary edgeCost (hT.treeParent o c))) +
          treeSubtreeMin hT o unary edgeCost c xc) := by
    conv_lhs => unfold treeBacktrack
    simp [hcne]
  have hspec := (Classical.choose_spec (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun xc : X c ↦ edgeCost s(c, hT.treeParent o c)
      (edgeAssign (hT.isChild_treeParent hcne).adj.ne.symm xc
        (treeBacktrack hT o unary edgeCost (hT.treeParent o c))) +
      treeSubtreeMin hT o unary edgeCost c xc)).2
  rw [← hbt, edgeAssign_eq_restrict] at hspec
  subst hp_eq
  exact hspec

private lemma treeSubtreeMin_eq_treeSubtreeObj_treeBacktrack (hT : T.IsTree) (o : V)
    (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) (i : V) :
    treeSubtreeMin hT o unary edgeCost i (treeBacktrack hT o unary edgeCost i) =
      treeSubtreeObj hT o unary edgeCost i (treeBacktrack hT o unary edgeCost) := by
  classical
  let _ : T.LocallyFinite := fun v ↦ Set.Finite.fintype (Set.toFinite _)
  have hmain : ∀ n : ℕ, ∀ i : V, (hT.sector o i).ncard ≤ n →
      treeSubtreeMin hT o unary edgeCost i (treeBacktrack hT o unary edgeCost i) =
        treeSubtreeObj hT o unary edgeCost i (treeBacktrack hT o unary edgeCost) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have hpos : 0 < (hT.sector o i).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨i, hT.self_mem_sector o i⟩
      omega
    | succ n ih =>
      intro i hi
      rw [treeSubtreeMin_eq, treeSubtreeObj_eq]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hc : hT.IsChild o i c.1 := hT.mem_childrenFinset_iff.mp c.2
      have hlt := sector_ncard_lt_of_isChild hT hc
      rw [treeBacktrack_child hT o unary edgeCost hc, ih c.1 (by omega)]
  exact hmain (hT.sector o i).ncard i le_rfl

/-- Exact root value identity: the infimum of `treeSubtreeMin` at the root equals the global
pairwise objective of `treeBacktrack`. -/
theorem treeSubtreeMin_root_eq_globalMin (hT : T.IsTree) (o : V) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) :
    Finset.univ.inf' Finset.univ_nonempty (treeSubtreeMin hT o unary edgeCost o) =
      pairwiseObj T unary edgeCost (treeBacktrack hT o unary edgeCost) := by
  rw [treeSubtreeMin_root_backtrack, treeSubtreeMin_eq_treeSubtreeObj_treeBacktrack,
    treeSubtreeObj_root]

end TreeDP

section TreeAndForestOptimality

variable {V R : Type*} [Fintype V] {T : SimpleGraph V} {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
  [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- Subtree optimality lower bound: for any vertex `i` and any global assignment `y`,
`treeSubtreeMin` at `(i, y i)` is at most the subtree objective of `y` on `hT.sector o i`. -/
theorem treeSubtreeMin_le_treeSubtreeObj (hT : T.IsTree) (o : V) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) (i : V) (y : ∀ v, X v) :
    treeSubtreeMin hT o unary edgeCost i (y i) ≤
      treeSubtreeObj hT o unary edgeCost i y := by
  classical
  let _ : T.LocallyFinite := fun v ↦ Set.Finite.fintype (Set.toFinite _)
  have hmain : ∀ n : ℕ, ∀ i : V, (hT.sector o i).ncard ≤ n →
      treeSubtreeMin hT o unary edgeCost i (y i) ≤
        treeSubtreeObj hT o unary edgeCost i y := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have hpos : 0 < (hT.sector o i).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨i, hT.self_mem_sector o i⟩
      omega
    | succ n ih =>
      intro i hi
      rw [treeSubtreeMin_eq, treeSubtreeObj_eq]
      refine add_le_add_right ?_ _
      refine Finset.sum_le_sum fun c _ ↦ ?_
      have hc : hT.IsChild o i c.1 := hT.mem_childrenFinset_iff.mp c.2
      have hlt := sector_ncard_lt_of_isChild hT hc
      have hih := ih c.1 (by omega)
      calc treeMessage hT o unary edgeCost c.1 i hc (y i)
        _ ≤ edgeCost s(c.1, i) (edgeAssign hc.adj.ne.symm (y c.1) (y i)) +
              treeSubtreeMin hT o unary edgeCost c.1 (y c.1) :=
          Finset.inf'_le _ (Finset.mem_univ (y c.1))
        _ = edgeCost s(c.1, i) (fun v _ ↦ y v) +
              treeSubtreeMin hT o unary edgeCost c.1 (y c.1) := by
          rw [edgeAssign_eq_restrict]
        _ ≤ edgeCost s(c.1, i) (fun v _ ↦ y v) +
              treeSubtreeObj hT o unary edgeCost c.1 y :=
          add_le_add_right hih _
  exact hmain (hT.sector o i).ncard i le_rfl

/-- `treeBacktrack` is a global minimizer of `pairwiseObj T unary edgeCost` on any finite tree
`T`. -/
theorem treeBacktrack_isGlobalMin (hT : T.IsTree) (o : V) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) :
    IsGlobalMin (pairwiseObj T unary edgeCost) (treeBacktrack hT o unary edgeCost) := by
  intro y
  rw [← treeSubtreeMin_root_eq_globalMin]
  calc Finset.univ.inf' Finset.univ_nonempty (treeSubtreeMin hT o unary edgeCost o)
    _ ≤ treeSubtreeMin hT o unary edgeCost o (y o) := Finset.inf'_le _ (Finset.mem_univ (y o))
    _ ≤ treeSubtreeObj hT o unary edgeCost o y :=
      treeSubtreeMin_le_treeSubtreeObj hT o unary edgeCost o y
    _ = pairwiseObj T unary edgeCost y := treeSubtreeObj_root hT o unary edgeCost y

/-- Pullback of an edge potential `edgeCost` on `V` to a connected component `C` of `G`. -/
noncomputable def componentEdgeCost {G : SimpleGraph V} (C : G.ConnectedComponent)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R)
    (e : Sym2 C) (φ : ∀ w, w ∈ e → X w.1) : R := by
  classical
  exact edgeCost (e.map Subtype.val) fun v hv ↦
    let h := Sym2.mem_map.mp hv
    (Classical.choose_spec h).2 ▸ φ (Classical.choose h) (Classical.choose_spec h).1

omit [Fintype V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)] [AddCommMonoid R] [LinearOrder R]
  [IsOrderedAddMonoid R] in
private lemma componentEdgeCost_restrict {G : SimpleGraph V} (C : G.ConnectedComponent)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) (e : Sym2 C) (y : ∀ v, X v) :
    componentEdgeCost C edgeCost e (fun w _ ↦ y w.1) =
      edgeCost (e.map Subtype.val) (fun v _ ↦ y v) := by
  classical
  rw [componentEdgeCost]
  congr 1
  funext v hv
  have h := Sym2.mem_map.mp hv
  have key : ∀ {a b : V} (hab : a = b), (hab ▸ y a) = y b := by
    rintro a _ rfl
    rfl
  exact key (Classical.choose_spec h).2

/-- Exact tree backtracking assignment on a single connected component `C` of an acyclic graph
`G`. -/
noncomputable def componentTreeBacktrack {G : SimpleGraph V} (hAcyc : G.IsAcyclic)
    (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R)
    (C : G.ConnectedComponent) (u : C) : X u.1 := by
  classical
  let _ : Fintype C := Fintype.ofFinite _
  exact treeBacktrack (hAcyc.isTree_connectedComponent C) ⟨C.out, C.out_eq⟩
    (fun w ↦ unary w.1) (componentEdgeCost C edgeCost) u

/-- Exact forest backtracking assignment obtained by decomposing an acyclic graph `G` into
connected-component trees and applying `treeBacktrack` on each component. -/
noncomputable def forestBacktrack {G : SimpleGraph V} (hAcyc : G.IsAcyclic)
    (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R)
    (v : V) : X v :=
  componentTreeBacktrack hAcyc unary edgeCost (G.connectedComponentMk v)
    ⟨v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩

omit [IsOrderedAddMonoid R] in
private lemma forestBacktrack_eq_component {G : SimpleGraph V} (hAcyc : G.IsAcyclic)
    (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R)
    (C : G.ConnectedComponent) (u : C) :
    forestBacktrack hAcyc unary edgeCost u.1 =
      componentTreeBacktrack hAcyc unary edgeCost C u := by
  have hC : G.connectedComponentMk u.1 = C :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff C u.1).mp u.2
  rw [forestBacktrack]
  have key : ∀ {C₁ C₂ : G.ConnectedComponent}, C₁ = C₂ →
      ∀ (v : V) (hv₁ : v ∈ C₁) (hv₂ : v ∈ C₂),
      componentTreeBacktrack hAcyc unary edgeCost C₁ ⟨v, hv₁⟩ =
        componentTreeBacktrack hAcyc unary edgeCost C₂ ⟨v, hv₂⟩ := by
    rintro C₁ _ rfl v hv₁ _
    rfl
  exact key hC u.1 SimpleGraph.ConnectedComponent.connectedComponentMk_mem u.2

omit [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)] [LinearOrder R] [IsOrderedAddMonoid R] in
private lemma pairwiseObj_eq_sum_connectedComponent {G : SimpleGraph V}
    (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R)
    (y : ∀ v, X v) :
    pairwiseObj G unary edgeCost y = by
      classical
      let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
      let _ : ∀ C : G.ConnectedComponent, Fintype C := fun _ ↦ Fintype.ofFinite _
      exact ∑ C : G.ConnectedComponent,
        pairwiseObj C.toSimpleGraph (fun u ↦ unary u.1) (componentEdgeCost C edgeCost)
          (fun u ↦ y u.1) := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let _ : ∀ C : G.ConnectedComponent, Fintype C := fun _ ↦ Fintype.ofFinite _
  have hvert : ∑ v : V, unary v (y v) =
      ∑ C : G.ConnectedComponent, ∑ u : C, unary u.1 (y u.1) := by
    rw [← Fintype.sum_sigma (f := fun p : Σ C : G.ConnectedComponent, C ↦ unary p.2.1 (y p.2.1))]
    exact Fintype.sum_equiv G.verticesEquivSigmaConnectedComponent
      (fun v ↦ unary v (y v)) (fun p ↦ unary p.2.1 (y p.2.1)) (fun _ ↦ rfl)
  have hedge : ∑ e ∈ G.edgeFinset, edgeCost e (fun v _ ↦ y v) =
      ∑ C : G.ConnectedComponent,
        ∑ e ∈ C.toSimpleGraph.edgeFinset,
          componentEdgeCost C edgeCost e (fun u _ ↦ y u.1) := by
    have h1 : ∑ e ∈ G.edgeFinset, edgeCost e (fun v _ ↦ y v) =
        ∑ e : G.edgeSet, edgeCost e.1 (fun v _ ↦ y v) := by
      refine Finset.sum_bij (fun e he ↦ ⟨e, G.mem_edgeFinset.mp he⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun e _ ↦ ⟨e.1, G.mem_edgeFinset.mpr e.2, Subtype.ext rfl⟩) (fun _ _ ↦ rfl)
    have h2 : ∑ C : G.ConnectedComponent,
          ∑ e ∈ C.toSimpleGraph.edgeFinset,
            componentEdgeCost C edgeCost e (fun u _ ↦ y u.1) =
        ∑ C : G.ConnectedComponent,
          ∑ e : C.toSimpleGraph.edgeSet,
            edgeCost (e.1.map Subtype.val) (fun v _ ↦ y v) := by
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      refine Finset.sum_bij (fun e he ↦ ⟨e, C.toSimpleGraph.mem_edgeFinset.mp he⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun e _ ↦ ⟨e.1, C.toSimpleGraph.mem_edgeFinset.mpr e.2, Subtype.ext rfl⟩)
        (fun e _ ↦ componentEdgeCost_restrict C edgeCost e y)
    rw [h1, h2, ← Fintype.sum_sigma (f := fun p : Σ C : G.ConnectedComponent,
        C.toSimpleGraph.edgeSet ↦ edgeCost (p.2.1.map Subtype.val) (fun v _ ↦ y v))]
    refine Fintype.sum_equiv G.edgeSetEquivSigmaConnectedComponent _ _ ?_
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => rfl
  rw [pairwiseObj, hvert, hedge, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [pairwiseObj]

/-- `forestBacktrack` is a global minimizer of `pairwiseObj G unary edgeCost` on any finite
acyclic graph (forest) `G`. -/
theorem forestBacktrack_isGlobalMin {G : SimpleGraph V} (hAcyc : G.IsAcyclic)
    (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) :
    IsGlobalMin (pairwiseObj G unary edgeCost) (forestBacktrack hAcyc unary edgeCost) := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let _ : ∀ C : G.ConnectedComponent, Fintype C := fun _ ↦ Fintype.ofFinite _
  intro y
  rw [pairwiseObj_eq_sum_connectedComponent, pairwiseObj_eq_sum_connectedComponent]
  refine Finset.sum_le_sum fun C _ ↦ ?_
  have hmin := treeBacktrack_isGlobalMin (hAcyc.isTree_connectedComponent C) ⟨C.out, C.out_eq⟩
    (fun u ↦ unary u.1) (componentEdgeCost C edgeCost) (fun u ↦ y u.1)
  have hcomp : (fun u : C ↦ forestBacktrack hAcyc unary edgeCost u.1) =
      componentTreeBacktrack hAcyc unary edgeCost C := by
    funext u
    exact forestBacktrack_eq_component hAcyc unary edgeCost C u
  rw [hcomp]
  exact hmin

end TreeAndForestOptimality

/-! ### Junction-Tree Dynamic Programming on Arbitrary Tree Decompositions -/

section BagPartitionAndRunningIntersection

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {B : I → Set V}

/-- Home bag assigned to vertex `v` in a tree decomposition `(T, B)`. -/
noncomputable def vBag (hTD : G.IsTreeDecomposition T B) (v : V) : I :=
  Classical.choose (hTD.exists_mem_of_vertex v)

/-- Every vertex `v` belongs to its assigned home bag `vBag hTD v`. -/
lemma mem_bag_vBag (hTD : G.IsTreeDecomposition T B) (v : V) : v ∈ B (vBag hTD v) :=
  Classical.choose_spec (hTD.exists_mem_of_vertex v)

/-- Every edge `e ∈ G.edgeSet` has both endpoints contained in some bag of a tree decomposition. -/
lemma exists_bag_of_mem_edgeSet (hTD : G.IsTreeDecomposition T B) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : ∃ t : I, ∀ v ∈ e, v ∈ B t := by
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨t, hu, hv⟩ := hTD.exists_bag_of_adj (G.mem_edgeSet.mp he)
    refine ⟨t, fun w hw ↦ ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption

/-- Home bag assigned to edge `e ∈ G.edgeSet` in a tree decomposition `(T, B)`. -/
noncomputable def eBag (hTD : G.IsTreeDecomposition T B) {e : Sym2 V} (he : e ∈ G.edgeSet) : I :=
  Classical.choose (exists_bag_of_mem_edgeSet hTD he)

/-- Both endpoints of edge `e ∈ G.edgeSet` belong to its assigned home bag `eBag hTD he`. -/
lemma mem_bag_eBag (hTD : G.IsTreeDecomposition T B) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∀ v ∈ e, v ∈ B (eBag hTD he) :=
  Classical.choose_spec (exists_bag_of_mem_edgeSet hTD he)

/-- Separator between bags `c` and `p`: their intersection `B c ∩ B p`. -/
@[expose] def separator (B : I → Set V) (c p : I) : Set V := B c ∩ B p

lemma separator_def (B : I → Set V) (c p : I) : separator B c p = B c ∩ B p := rfl

@[simp, grind =]
lemma mem_separator_iff {B : I → Set V} {c p : I} {v : V} :
    v ∈ separator B c p ↔ v ∈ B c ∧ v ∈ B p := Iff.rfl

/-- Union of all bags in the rooted subtree `hT.sector r t`. -/
@[expose] def subtreeVerts (hT : T.IsTree) (B : I → Set V) (r t : I) : Set V :=
  ⋃ s ∈ hT.sector r t, B s

lemma subtreeVerts_def (hT : T.IsTree) (B : I → Set V) (r t : I) :
    subtreeVerts hT B r t = ⋃ s ∈ hT.sector r t, B s := rfl

@[grind =]
lemma mem_subtreeVerts_iff (hT : T.IsTree) {B : I → Set V} {r t : I} {v : V} :
    v ∈ subtreeVerts hT B r t ↔ ∃ s ∈ hT.sector r t, v ∈ B s := by
  simp [subtreeVerts]

private lemma mem_support_of_mem_sector_of_notMem_sector (hT : T.IsTree) {r p c : I}
    (hc : hT.IsChild r p c) {a b : I} (q : T.Walk a b)
    (ha : a ∈ hT.sector r c) (hb : b ∉ hT.sector r c) :
    c ∈ q.support ∧ p ∈ q.support := by
  induction q with
  | nil => exact (hb ha).elim
  | @cons x y z hxy tail ih =>
    by_cases hy : y ∈ hT.sector r c
    · obtain ⟨hcs, hps⟩ := ih hy hb
      exact ⟨List.mem_cons_of_mem _ hcs, List.mem_cons_of_mem _ hps⟩
    · have hxc : x = c := by
        rcases hT.adj_iff_isChild_or_isChild (o := r) |>.mp hxy with hxyc | hyxc
        · exact (hy (hT.isAncestor_trans ha hxyc.isAncestor)).elim
        · by_contra hne
          have hx_ne_r : x ≠ r := fun h ↦ by
            rw [h, hT.mem_sector_iff, hT.isAncestor_root_iff] at ha
            exact hc.ne_root ha
          have hanc := (hT.isAncestor_iff_eq_or_isAncestor_treeParent (o := r) hx_ne_r).mp ha
          rcases hanc with rfl | hanc_par
          · exact hne rfl
          · rw [hT.isAncestor_treeParent_of_isChild hyxc] at hanc_par
            exact hy hanc_par
      have hyp : y = p := by
        rcases hT.adj_iff_isChild_or_isChild (o := r) |>.mp hxy with hxyc | hyxc
        · exact (hy (hT.isAncestor_trans ha hxyc.isAncestor)).elim
        · subst hxc
          exact hyxc.unique_parent hc
      subst hxc
      subst hyp
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ tail.start_mem_support⟩

private lemma mem_bag_of_mem_sector_of_notMem_sector (hTD : G.IsTreeDecomposition T B) {r p c : I}
    (hc : hTD.isTree.IsChild r p c) {s₁ s₂ : I} (hs₁ : s₁ ∈ hTD.isTree.sector r c)
    (hs₂ : s₂ ∉ hTD.isTree.sector r c) {v : V} (hv₁ : v ∈ B s₁) (hv₂ : v ∈ B s₂) :
    v ∈ B c ∧ v ∈ B p := by
  have hpath := hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
    (hTD.preconnected_fiber v) hv₁ hv₂ (hTD.isTree.uniquePath_isPath s₁ s₂)
  obtain ⟨hc_mem, hp_mem⟩ := mem_support_of_mem_sector_of_notMem_sector hTD.isTree hc
    (hTD.isTree.uniquePath s₁ s₂) hs₁ hs₂
  exact ⟨hpath hc_mem, hpath hp_mem⟩

/-- Running intersection at a parent–child step: `subtreeVerts` below child `c` meets `B p`
precisely along the separator `B c ∩ B p`. -/
theorem subtreeVerts_inter_bag_eq (hTD : G.IsTreeDecomposition T B) {r p c : I}
    (hc : hTD.isTree.IsChild r p c) :
    subtreeVerts hTD.isTree B r c ∩ B p = separator B c p := by
  ext v
  simp only [Set.mem_inter_iff, mem_subtreeVerts_iff, mem_separator_iff]
  constructor
  · rintro ⟨⟨s, hs, hvs⟩, hvp⟩
    exact ⟨(mem_bag_of_mem_sector_of_notMem_sector hTD hc hs
      (hTD.isTree.notMem_sector_of_isChild hc) hvs hvp).1, hvp⟩
  · rintro ⟨hvc, hvp⟩
    exact ⟨⟨c, hTD.isTree.self_mem_sector r c, hvc⟩, hvp⟩

/-- Distinct children `c₁ ≠ c₂` of `p` have disjoint strictly-below subtree vertex sets
`subtreeVerts ... c₁ \ B p` and `subtreeVerts ... c₂ \ B p`. -/
theorem disjoint_subtreeVerts_sdiff_of_isChild_ne (hTD : G.IsTreeDecomposition T B) {r p c₁ c₂ : I}
    (h₁ : hTD.isTree.IsChild r p c₁) (h₂ : hTD.isTree.IsChild r p c₂) (hne : c₁ ≠ c₂) :
    Disjoint (subtreeVerts hTD.isTree B r c₁ \ B p)
      (subtreeVerts hTD.isTree B r c₂ \ B p) := by
  rw [Set.disjoint_left]
  rintro v ⟨hv₁, hvp⟩ ⟨hv₂, -⟩
  rw [mem_subtreeVerts_iff] at hv₁ hv₂
  obtain ⟨s₁, hs₁, hvs₁⟩ := hv₁
  obtain ⟨s₂, hs₂, hvs₂⟩ := hv₂
  have hs₂_not : s₂ ∉ hTD.isTree.sector r c₁ :=
    Set.disjoint_right.mp (hTD.isTree.disjoint_sector_of_isChild_ne h₁ h₂ hne) hs₂
  exact hvp (mem_bag_of_mem_sector_of_notMem_sector hTD h₁ hs₁ hs₂_not hvs₁ hvs₂).2

/-- The strictly-below subtree vertex set `subtreeVerts ... c \ B p` is disjoint from `B p`. -/
theorem disjoint_subtreeVerts_sdiff_bag (hT : T.IsTree) (B : I → Set V) (r c p : I) :
    Disjoint (subtreeVerts hT B r c \ B p) (B p) :=
  disjoint_sdiff_self_left

end BagPartitionAndRunningIntersection

section BagPotentialAndTableBounds

variable {V I R : Type*}

/-- Bag potential at `t : I` summing unary potentials of vertices with `vBag v = t` and edge
potentials of edges with `eBag e = t`. -/
noncomputable def bagPotential [Fintype V] {G : SimpleGraph V} {T : SimpleGraph I}
    {B : I → Set V} {X : V → Type*} [AddCommMonoid R]
    (hTD : G.IsTreeDecomposition T B) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R)
    (t : I) (xt : ∀ v : B t, X v.1) : R := by
  classical
  exact (∑ v ∈ (@Finset.filter V (fun v ↦ vBag hTD v = t) (Classical.decPred _)
      Finset.univ).attach,
      unary v.1 (xt ⟨v.1, ((Finset.mem_filter.mp v.2).2).subst
        (motive := fun s ↦ v.1 ∈ B s) (mem_bag_vBag hTD v.1)⟩)) +
    ∑ e ∈ (@Finset.filter G.edgeSet (fun e ↦ eBag hTD e.2 = t) (Classical.decPred _)
        Finset.univ).attach,
      edgeCost e.1.1 (fun w hw ↦ xt ⟨w, ((Finset.mem_filter.mp e.2).2).subst
        (motive := fun s ↦ w ∈ B s) (mem_bag_eBag hTD e.1.2 w hw)⟩)

/-- Partition identity: the global `pairwiseObj` equals the sum of `bagPotential` over all
bags `t : I`. -/
theorem pairwiseObj_eq_sum_bagPotential [Fintype V] [Fintype I] {G : SimpleGraph V}
    {T : SimpleGraph I} {B : I → Set V} {X : V → Type*} [AddCommMonoid R]
    (hTD : G.IsTreeDecomposition T B) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) (y : ∀ v, X v) :
    pairwiseObj G unary edgeCost y =
      ∑ t : I, bagPotential hTD unary edgeCost t (fun v ↦ y v.1) := by
  classical
  have hvert : ∑ v : V, unary v (y v) =
      ∑ t : I, ∑ v ∈ (@Finset.filter V (fun v ↦ vBag hTD v = t)
        (Classical.decPred _) Finset.univ).attach, unary v.1 (y v.1) := by
    simp_rw [Finset.sum_attach _ (fun v ↦ unary v (y v))]
    rw [← Finset.sum_fiberwise Finset.univ (fun v ↦ vBag hTD v) (fun v ↦ unary v (y v))]
  have hedge : ∑ e ∈ G.edgeFinset, edgeCost e (fun v _ ↦ y v) =
      ∑ t : I, ∑ e ∈ (@Finset.filter G.edgeSet (fun e ↦ eBag hTD e.2 = t)
          (Classical.decPred _) Finset.univ).attach,
        edgeCost e.1.1 (fun w _ ↦ y w) := by
    have h1 : ∑ e ∈ G.edgeFinset, edgeCost e (fun v _ ↦ y v) =
        ∑ e : G.edgeSet, edgeCost e.1 (fun v _ ↦ y v) :=
      Finset.sum_bij (fun e he ↦ ⟨e, G.mem_edgeFinset.mp he⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun e _ ↦ ⟨e.1, G.mem_edgeFinset.mpr e.2, Subtype.ext rfl⟩) (fun _ _ ↦ rfl)
    rw [h1, ← Finset.sum_fiberwise Finset.univ (fun e : G.edgeSet ↦ eBag hTD e.2)
      (fun e ↦ edgeCost e.1 (fun v _ ↦ y v))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_attach _ (fun e : G.edgeSet ↦ edgeCost e.1 (fun w _ ↦ y w))]
  rw [pairwiseObj, hvert, hedge, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [bagPotential]

/-- Total DP table size across all bags is at most `Fintype.card I * maxBagStateCard X B`. -/
theorem sum_bagStateCard_le [Fintype I] [Nonempty I] [Fintype V] (X : V → Type*)
    [∀ v, Fintype (X v)] (B : I → Set V) :
    ∑ t : I, bagStateCard X B t ≤ Fintype.card I * maxBagStateCard X B := by
  calc ∑ t : I, bagStateCard X B t
    _ ≤ ∑ _t : I, maxBagStateCard X B :=
      Finset.sum_le_sum fun t _ ↦ bagStateCard_le_maxBagStateCard X B t
    _ = Fintype.card I * maxBagStateCard X B := by
      simp

/-- Under a tree decomposition of width at most `τ` and variable domain bound `q > 0`, the total
DP table size across all bags is at most `Fintype.card I * q ^ (τ + 1)`. -/
theorem sum_bagStateCard_le_of_widthLe [Fintype I] [Fintype V] {G : SimpleGraph V}
    {T : SimpleGraph I} {B : I → Set V} {τ q : ℕ} (X : V → Type*) [∀ v, Fintype (X v)]
    (hTD : G.IsTreeDecompositionOfWidthLe T B τ) (hq : ∀ v, Fintype.card (X v) ≤ q)
    (hq_pos : 0 < q) :
    ∑ t : I, bagStateCard X B t ≤ Fintype.card I * q ^ (τ + 1) := by
  calc ∑ t : I, bagStateCard X B t
    _ ≤ ∑ _t : I, q ^ (τ + 1) :=
      Finset.sum_le_sum fun t _ ↦ bagStateCard_le_pow_of_widthLe X hTD hq hq_pos t
    _ = Fintype.card I * q ^ (τ + 1) := by
      simp

/-- Variant of `sum_bagStateCard_le_of_widthLe` inferring `0 < q` from `[Nonempty V]` and
`[∀ v, Nonempty (X v)]`. -/
theorem sum_bagStateCard_le_of_widthLe_of_nonempty [Fintype I] [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {T : SimpleGraph I} {B : I → Set V} {τ q : ℕ} (X : V → Type*)
    [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)] (hTD : G.IsTreeDecompositionOfWidthLe T B τ)
    (hq : ∀ v, Fintype.card (X v) ≤ q) :
    ∑ t : I, bagStateCard X B t ≤ Fintype.card I * q ^ (τ + 1) :=
  let v₀ : V := Classical.arbitrary V
  sum_bagStateCard_le_of_widthLe X hTD hq (Fintype.card_pos.trans_le (hq v₀))

end BagPotentialAndTableBounds

section JunctionTreeDP

variable {V I R : Type*} [Fintype V] [Fintype I] {G : SimpleGraph V} {T : SimpleGraph I}
  {B : I → Set V} {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
  [AddCommMonoid R] [LinearOrder R]

omit [Fintype V] [Fintype I] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
  [AddCommMonoid R] [LinearOrder R] in
/-- Combine a parent bag assignment on `B p` with a complement assignment on `B c \ B p` to
obtain an assignment on `B c` consistent on the separator `B c ∩ B p`. -/
noncomputable def combineSepAssign (B : I → Set V) (c p : I)
    (xp : ∀ v : B p, X v.1) (xrem : ∀ v : ↑(B c \ B p), X v.1) : ∀ v : B c, X v.1 := by
  classical
  exact fun v ↦ if hv : v.1 ∈ B p then xp ⟨v.1, hv⟩ else xrem ⟨v.1, ⟨v.2, hv⟩⟩

omit [Fintype V] [Fintype I] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
  [AddCommMonoid R] [LinearOrder R] in
@[simp]
lemma combineSepAssign_of_mem {B : I → Set V} {c p : I} {xp : ∀ v : B p, X v.1}
    {xrem : ∀ v : ↑(B c \ B p), X v.1} {v : B c} (hv : v.1 ∈ B p) :
    combineSepAssign B c p xp xrem v = xp ⟨v.1, hv⟩ := by
  classical
  simp [combineSepAssign, hv]

omit [Fintype V] [Fintype I] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
  [AddCommMonoid R] [LinearOrder R] in
/-- Combining the restrictions of `y` to `B p` and `B c \ B p` recovers the restriction to `B c`. -/
lemma combineSepAssign_restrict (B : I → Set V) (c p : I) (y : ∀ v, X v) :
    combineSepAssign B c p (fun v : B p ↦ y v.1) (fun v : ↑(B c \ B p) ↦ y v.1) =
      fun v : B c ↦ y v.1 := by
  classical
  funext v
  by_cases hv : v.1 ∈ B p <;> simp [combineSepAssign, hv]

/-- Bottom-up junction-tree bag value `jtBagVal` at bag `t` conditioned on bag assignment `xt`
in a rooted tree decomposition `(T, B, r)`. -/
noncomputable def jtBagVal (hTD : G.IsTreeDecomposition T B) (r : I)
    (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R)
    (t : I) (xt : ∀ v : B t, X v.1) : R := by
  classical
  exact bagPotential hTD unary edgeCost t xt +
    ∑ c ∈ (@Finset.filter I (hTD.isTree.IsChild r t) (Classical.decPred _) Finset.univ).attach,
      Finset.univ.inf' Finset.univ_nonempty fun xrem : ∀ v : ↑(B c.1 \ B t), X v.1 ↦
        jtBagVal hTD r unary edgeCost c.1 (combineSepAssign B c.1 t xt xrem)
termination_by (hTD.isTree.sector r t).ncard
decreasing_by
  classical
  exact sector_ncard_lt_of_isChild hTD.isTree ((Finset.mem_filter.mp c.2).2)

/-- Bottom-up separator message sent from bag `c` to bag `p` minimizing over assignments on
`B c \ B p`. -/
noncomputable def jtMessage (hTD : G.IsTreeDecomposition T B) (r : I)
    (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R)
    (c p : I) (xp : ∀ v : B p, X v.1) : R := by
  classical
  exact Finset.univ.inf' Finset.univ_nonempty fun xrem : ∀ v : ↑(B c \ B p), X v.1 ↦
    jtBagVal hTD r unary edgeCost c (combineSepAssign B c p xp xrem)

/-- Definitional equation for `jtMessage`. -/
theorem jtMessage_eq (hTD : G.IsTreeDecomposition T B) (r : I)
    (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R)
    (c p : I) (xp : ∀ v : B p, X v.1) :
    jtMessage hTD r unary edgeCost c p xp = by
      classical
      exact Finset.univ.inf' Finset.univ_nonempty fun xrem : ∀ v : ↑(B c \ B p), X v.1 ↦
        jtBagVal hTD r unary edgeCost c (combineSepAssign B c p xp xrem) := by rfl

/-- Bottom-up junction-tree DP recursion equation for `jtBagVal` in terms of `jtMessage` over
`hTD.isTree.childrenFinset r t`. -/
theorem jtBagVal_eq [T.LocallyFinite]
    (hTD : G.IsTreeDecomposition T B) (r : I) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) (t : I) (xt : ∀ v : B t, X v.1) :
    jtBagVal hTD r unary edgeCost t xt =
      bagPotential hTD unary edgeCost t xt +
        ∑ c ∈ hTD.isTree.childrenFinset r t,
          jtMessage hTD r unary edgeCost c t xt := by
  classical
  conv_lhs => unfold jtBagVal
  congr 1
  rw [Finset.sum_attach _ (fun c ↦
    Finset.univ.inf' Finset.univ_nonempty fun xrem : ∀ v : ↑(B c \ B t), X v.1 ↦
      jtBagVal hTD r unary edgeCost c (combineSepAssign B c t xt xrem))]
  refine Finset.sum_congr (Finset.ext fun c ↦ by simp) fun c _ ↦ ?_
  rw [jtMessage_eq]

/-- Partial pairwise objective summed over all bags in the rooted sector `hTD.isTree.sector r t`.
-/
noncomputable def jtSubtreeObj (hTD : G.IsTreeDecomposition T B) (r : I)
    (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R)
    (t : I) (y : ∀ v, X v) : R := by
  classical
  exact ∑ s ∈ (hTD.isTree.sector r t).toFinset,
    bagPotential hTD unary edgeCost s (fun v ↦ y v.1)

omit [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)] [LinearOrder R] in
private lemma jtSubtreeObj_root (hTD : G.IsTreeDecomposition T B) (r : I)
    (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R)
    (y : ∀ v, X v) :
    jtSubtreeObj hTD r unary edgeCost r y = pairwiseObj G unary edgeCost y := by
  classical
  rw [jtSubtreeObj, pairwiseObj_eq_sum_bagPotential hTD]
  refine Finset.sum_congr (show (hTD.isTree.sector r r).toFinset = Finset.univ by ext s; simp)
    (fun _ _ ↦ rfl)

omit [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)] [LinearOrder R] in
private lemma jtSubtreeObj_eq [T.LocallyFinite]
    (hTD : G.IsTreeDecomposition T B) (r : I) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) (t : I) (y : ∀ v, X v) :
    jtSubtreeObj hTD r unary edgeCost t y =
      bagPotential hTD unary edgeCost t (fun v ↦ y v.1) +
        ∑ c ∈ hTD.isTree.childrenFinset r t,
          jtSubtreeObj hTD r unary edgeCost c y := by
  classical
  have hdisj : Set.PairwiseDisjoint (hTD.isTree.childrenFinset r t : Set I)
      (fun c ↦ (hTD.isTree.sector r c).toFinset) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.mem_coe, hTD.isTree.mem_childrenFinset_iff] at hc₁ hc₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [Set.mem_toFinset] at hs₁ hs₂
    exact Set.disjoint_left.mp
      (hTD.isTree.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) hs₁ hs₂
  have hsec_eq : (hTD.isTree.sector r t).toFinset = insert t
      ((hTD.isTree.childrenFinset r t).biUnion fun c ↦ (hTD.isTree.sector r c).toFinset) := by
    ext s
    simp only [Set.mem_toFinset, Finset.mem_insert, Finset.mem_biUnion,
      hTD.isTree.mem_childrenFinset_iff]
    constructor
    · intro hs
      by_cases hst : s = t
      · exact Or.inl hst
      · obtain ⟨c, ⟨htc, hsc⟩, -⟩ :=
          (hTD.isTree.mem_sector_ne_iff_existsUnique_child (o := r) (u := t) (v := s)).mp
            ⟨hs, hst⟩
        exact Or.inr ⟨c, htc, hsc⟩
    · rintro (hst | ⟨c, htc, hsc⟩)
      · rw [hst]; exact hTD.isTree.self_mem_sector r t
      · exact hTD.isTree.isAncestor_trans htc.isAncestor hsc
  have ht_not : t ∉ (hTD.isTree.childrenFinset r t).biUnion
      fun c ↦ (hTD.isTree.sector r c).toFinset := by
    simp only [Finset.mem_biUnion, hTD.isTree.mem_childrenFinset_iff, Set.mem_toFinset,
      not_exists, not_and]
    intro c hc
    exact hTD.isTree.notMem_sector_of_isChild hc
  rw [jtSubtreeObj, hsec_eq, Finset.sum_insert ht_not, Finset.sum_biUnion hdisj]
  rfl

/-- Top-down consistent bag assignment produced by junction-tree backtracking. -/
noncomputable def jtBagAssign (hTD : G.IsTreeDecomposition T B) (r : I)
    (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R)
    (t : I) : ∀ v : B t, X v.1 := by
  classical
  exact if ht : t = r then
    ht ▸ Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (jtBagVal hTD r unary edgeCost r))
  else
    let p := hTD.isTree.treeParent r t
    let xp := jtBagAssign hTD r unary edgeCost p
    let xrem := Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty
      fun xrem : ∀ v : ↑(B t \ B p), X v.1 ↦
        jtBagVal hTD r unary edgeCost t (combineSepAssign B t p xp xrem))
    combineSepAssign B t p xp xrem
termination_by T.vertexLength r t
decreasing_by
  have := hTD.isTree.vertexLength_treeParent_add_one ht
  omega

/-- Global variable assignment extracted from consistent junction-tree bag assignments. -/
noncomputable def jtBacktrack (hTD : G.IsTreeDecomposition T B) (r : I)
    (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) (v : V) : X v :=
  jtBagAssign hTD r unary edgeCost (vBag hTD v) ⟨v, mem_bag_vBag hTD v⟩

private lemma jtBagVal_root_assign (hTD : G.IsTreeDecomposition T B)
    (r : I) (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) :
    (by classical exact Finset.univ.inf' Finset.univ_nonempty (jtBagVal hTD r unary edgeCost r)) =
      jtBagVal hTD r unary edgeCost r (jtBagAssign hTD r unary edgeCost r) := by
  classical
  have hbt : jtBagAssign hTD r unary edgeCost r =
      Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (jtBagVal hTD r unary edgeCost r)) := by
    conv_lhs => unfold jtBagAssign
    simp only [↓reduceDIte]
  rw [hbt]
  exact (Classical.choose_spec (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (jtBagVal hTD r unary edgeCost r))).2

private lemma jtBagAssign_child_eq (hTD : G.IsTreeDecomposition T B)
    (r : I) (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R)
    {c p : I} (hc : hTD.isTree.IsChild r p c) :
    jtMessage hTD r unary edgeCost c p (jtBagAssign hTD r unary edgeCost p) =
      jtBagVal hTD r unary edgeCost c (jtBagAssign hTD r unary edgeCost c) ∧
      ∀ {v : V} (hvc : v ∈ B c) (hvp : v ∈ B p),
        jtBagAssign hTD r unary edgeCost c ⟨v, hvc⟩ =
          jtBagAssign hTD r unary edgeCost p ⟨v, hvp⟩ := by
  classical
  have hcne : c ≠ r := hc.ne_root
  have hp_eq : hTD.isTree.treeParent r c = p := hTD.isTree.isAncestor_treeParent_of_isChild hc
  have hbt : jtBagAssign hTD r unary edgeCost c =
      combineSepAssign B c (hTD.isTree.treeParent r c)
        (jtBagAssign hTD r unary edgeCost (hTD.isTree.treeParent r c))
        (Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty
          fun xrem : ∀ v : ↑(B c \ B (hTD.isTree.treeParent r c)), X v.1 ↦
            jtBagVal hTD r unary edgeCost c
              (combineSepAssign B c (hTD.isTree.treeParent r c)
                (jtBagAssign hTD r unary edgeCost (hTD.isTree.treeParent r c)) xrem))) := by
    conv_lhs => unfold jtBagAssign
    simp only [hcne, ↓reduceDIte]
  have hspec := (Classical.choose_spec (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun xrem : ∀ v : ↑(B c \ B (hTD.isTree.treeParent r c)), X v.1 ↦
      jtBagVal hTD r unary edgeCost c
        (combineSepAssign B c (hTD.isTree.treeParent r c)
          (jtBagAssign hTD r unary edgeCost (hTD.isTree.treeParent r c)) xrem))).2
  rw [← hbt] at hspec
  subst hp_eq
  refine ⟨?_, fun hvc hvp ↦ ?_⟩
  · rw [jtMessage_eq]
    convert hspec
  · rw [hbt]
    exact combineSepAssign_of_mem hvp

private lemma jtBagAssign_eq_of_walk (hTD : G.IsTreeDecomposition T B)
    (r : I) (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R)
    {v : V} {a₁ a₂ : {t | v ∈ B t}} (q : (T.induce {t | v ∈ B t}).Walk a₁ a₂) :
    jtBagAssign hTD r unary edgeCost a₁.1 ⟨v, a₁.2⟩ =
      jtBagAssign hTD r unary edgeCost a₂.1 ⟨v, a₂.2⟩ := by
  induction q with
  | nil => rfl
  | @cons a b d hab _ ih =>
    have hstep : jtBagAssign hTD r unary edgeCost a.1 ⟨v, a.2⟩ =
        jtBagAssign hTD r unary edgeCost b.1 ⟨v, b.2⟩ := by
      rcases (hTD.isTree.adj_iff_isChild_or_isChild (o := r)).mp hab with hba | hab'
      · exact ((jtBagAssign_child_eq hTD r unary edgeCost hba).2 b.2 a.2).symm
      · exact (jtBagAssign_child_eq hTD r unary edgeCost hab').2 a.2 b.2
    exact hstep.trans ih

private lemma jtBagAssign_eq_of_mem (hTD : G.IsTreeDecomposition T B)
    (r : I) (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R)
    {v : V} {t₁ t₂ : I} (ht₁ : v ∈ B t₁) (ht₂ : v ∈ B t₂) :
    jtBagAssign hTD r unary edgeCost t₁ ⟨v, ht₁⟩ =
      jtBagAssign hTD r unary edgeCost t₂ ⟨v, ht₂⟩ := by
  obtain ⟨q⟩ := hTD.preconnected_fiber v ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
  exact jtBagAssign_eq_of_walk hTD r unary edgeCost q

private lemma jtBacktrack_eq_jtBagAssign (hTD : G.IsTreeDecomposition T B)
    (r : I) (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) (t : I) :
    (fun v : B t ↦ jtBacktrack hTD r unary edgeCost v.1) =
      jtBagAssign hTD r unary edgeCost t := by
  funext v
  exact jtBagAssign_eq_of_mem hTD r unary edgeCost (mem_bag_vBag hTD v.1) v.2

private lemma jtBagVal_eq_jtSubtreeObj_jtBacktrack
    (hTD : G.IsTreeDecomposition T B) (r : I) (unary : ∀ v, X v → R)
    (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) (t : I) :
    jtBagVal hTD r unary edgeCost t (jtBagAssign hTD r unary edgeCost t) =
      jtSubtreeObj hTD r unary edgeCost t (jtBacktrack hTD r unary edgeCost) := by
  classical
  let _ : T.LocallyFinite := fun v ↦ Set.Finite.fintype (Set.toFinite _)
  have hmain : ∀ n : ℕ, ∀ t : I, (hTD.isTree.sector r t).ncard ≤ n →
      jtBagVal hTD r unary edgeCost t (jtBagAssign hTD r unary edgeCost t) =
        jtSubtreeObj hTD r unary edgeCost t (jtBacktrack hTD r unary edgeCost) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have hpos : 0 < (hTD.isTree.sector r t).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨t, hTD.isTree.self_mem_sector r t⟩
      omega
    | succ n ih =>
      intro t ht
      rw [jtBagVal_eq, jtSubtreeObj_eq, jtBacktrack_eq_jtBagAssign]
      congr 1
      refine Finset.sum_congr rfl fun c hc_mem ↦ ?_
      have hc : hTD.isTree.IsChild r t c := hTD.isTree.mem_childrenFinset_iff.mp hc_mem
      have hlt := sector_ncard_lt_of_isChild hTD.isTree hc
      rw [(jtBagAssign_child_eq hTD r unary edgeCost hc).1, ih c (by omega)]
  exact hmain (hTD.isTree.sector r t).ncard t le_rfl

/-- Exact root value identity for junction-tree dynamic programming: the infimum of `jtBagVal`
at the root bag equals the global pairwise objective of `jtBacktrack`. -/
theorem jtBagVal_root_eq_globalMin (hTD : G.IsTreeDecomposition T B)
    (r : I) (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) :
    (by classical
        exact Finset.univ.inf' Finset.univ_nonempty (jtBagVal hTD r unary edgeCost r)) =
      pairwiseObj G unary edgeCost (jtBacktrack hTD r unary edgeCost) := by
  rw [jtBagVal_root_assign, jtBagVal_eq_jtSubtreeObj_jtBacktrack, jtSubtreeObj_root]

end JunctionTreeDP

section JunctionTreeOptimality

variable {V I R : Type*} [Fintype V] [Fintype I] {G : SimpleGraph V} {T : SimpleGraph I}
  {B : I → Set V} {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
  [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

omit [IsOrderedAddMonoid R] in
private lemma jtMessage_le_jtBagVal (hTD : G.IsTreeDecomposition T B) (r : I)
    (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R)
    (c p : I) (y : ∀ v, X v) :
    jtMessage hTD r unary edgeCost c p (fun v ↦ y v.1) ≤
      jtBagVal hTD r unary edgeCost c (fun v ↦ y v.1) := by
  classical
  rw [jtMessage_eq]
  calc Finset.univ.inf' Finset.univ_nonempty
        (fun xrem : ∀ v : ↑(B c \ B p), X v.1 ↦
          jtBagVal hTD r unary edgeCost c (combineSepAssign B c p (fun v ↦ y v.1) xrem))
    _ ≤ jtBagVal hTD r unary edgeCost c
          (combineSepAssign B c p (fun v ↦ y v.1) (fun v ↦ y v.1)) :=
      Finset.inf'_le _ (Finset.mem_univ (fun v : ↑(B c \ B p) ↦ y v.1))
    _ = jtBagVal hTD r unary edgeCost c (fun v ↦ y v.1) := by
      rw [combineSepAssign_restrict]

private lemma jtBagVal_le_jtSubtreeObj (hTD : G.IsTreeDecomposition T B) (r : I)
    (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R)
    (t : I) (y : ∀ v, X v) :
    jtBagVal hTD r unary edgeCost t (fun v ↦ y v.1) ≤
      jtSubtreeObj hTD r unary edgeCost t y := by
  classical
  let _ : T.LocallyFinite := fun v ↦ Set.Finite.fintype (Set.toFinite _)
  have hmain : ∀ n : ℕ, ∀ t : I, (hTD.isTree.sector r t).ncard ≤ n →
      jtBagVal hTD r unary edgeCost t (fun v ↦ y v.1) ≤
        jtSubtreeObj hTD r unary edgeCost t y := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have hpos : 0 < (hTD.isTree.sector r t).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨t, hTD.isTree.self_mem_sector r t⟩
      omega
    | succ n ih =>
      intro t ht
      rw [jtBagVal_eq, jtSubtreeObj_eq]
      refine add_le_add_right ?_ _
      refine Finset.sum_le_sum fun c hc_mem ↦ ?_
      have hc : hTD.isTree.IsChild r t c := hTD.isTree.mem_childrenFinset_iff.mp hc_mem
      have hlt := sector_ncard_lt_of_isChild hTD.isTree hc
      exact (jtMessage_le_jtBagVal hTD r unary edgeCost c t y).trans (ih c (by omega))
  exact hmain (hTD.isTree.sector r t).ncard t le_rfl

/-- `jtBacktrack` is a global minimizer of `pairwiseObj G unary edgeCost` for any finite graph `G`
and any finite tree decomposition `(T, B)`. -/
theorem jtBacktrack_isGlobalMin (hTD : G.IsTreeDecomposition T B) (r : I)
    (unary : ∀ v, X v → R) (edgeCost : ∀ e : Sym2 V, (∀ v, v ∈ e → X v) → R) :
    IsGlobalMin (pairwiseObj G unary edgeCost) (jtBacktrack hTD r unary edgeCost) := by
  classical
  intro y
  rw [← jtBagVal_root_eq_globalMin]
  calc (by classical
          exact Finset.univ.inf' Finset.univ_nonempty (jtBagVal hTD r unary edgeCost r))
    _ ≤ jtBagVal hTD r unary edgeCost r (fun v ↦ y v.1) :=
      Finset.inf'_le _ (Finset.mem_univ (fun v : B r ↦ y v.1))
    _ ≤ jtSubtreeObj hTD r unary edgeCost r y :=
      jtBagVal_le_jtSubtreeObj hTD r unary edgeCost r y
    _ = pairwiseObj G unary edgeCost y := jtSubtreeObj_root hTD r unary edgeCost y

end JunctionTreeOptimality

/-! ### Non-Vacuity and Concrete Witnesses -/

section Witnesses

/-- `[Nontrivial]` tree message-passing witness on `SimpleGraph.pathGraph 3` with binary state
space `Fin 2` and integer potentials: `treeBacktrack` attains the exact global minimum `0` and
differs from the non-optimal constant-zero assignment (which has objective `4 > 0`). -/
private theorem exists_nontrivial_treeBacktrack_globalMin :
    let hT : (SimpleGraph.pathGraph 3).IsTree := SimpleGraph.isTree_pathGraph_add_one 2
    let unary : Fin 3 → Fin 2 → ℤ := fun
      | 0, s => if s = 0 then 0 else 2
      | 1, s => if s = 1 then 0 else 2
      | 2, s => if s = 0 then 0 else 2
    let B : Fin 3 → Fin 3 → Fin 2 → Fin 2 → ℤ := fun _ _ a b ↦ if a = b then 1 else 0
    let hB : ∀ u v a b, B u v a b = B v u b a := fun _ _ _ _ ↦ by
      simp only [B, eq_comm]
    let ec := pairEdgeCost B hB
    let x := treeBacktrack hT (0 : Fin 3) unary ec
    IsGlobalMin (pairwiseObj (SimpleGraph.pathGraph 3) unary ec) x ∧
      pairwiseObj (SimpleGraph.pathGraph 3) unary ec x = 0 ∧
      0 < pairwiseObj (SimpleGraph.pathGraph 3) unary ec (fun _ ↦ 0) ∧
      x ≠ fun _ ↦ 0 := by
  classical
  intro hT unary B hB ec x
  have hmin : IsGlobalMin (pairwiseObj (SimpleGraph.pathGraph 3) unary ec) x :=
    treeBacktrack_isGlobalMin hT 0 unary ec
  have hnonneg : ∀ y : Fin 3 → Fin 2, 0 ≤ pairwiseObj (SimpleGraph.pathGraph 3) unary ec y := by
    intro y
    rw [pairwiseObj_def]
    refine add_nonneg (Finset.sum_nonneg fun v _ ↦ ?_) (Finset.sum_nonneg fun e _ ↦ ?_)
    · fin_cases v <;> simp only [unary] <;> split_ifs <;> omega
    · induction e using Sym2.ind with
      | _ u v =>
        simp only [ec, pairEdgeCost_mk, B]
        split_ifs <;> omega
  let xOpt : Fin 3 → Fin 2 := ![0, 1, 0]
  have hOpt_zero : pairwiseObj (SimpleGraph.pathGraph 3) unary ec xOpt = 0 := by
    rw [pairwiseObj_def]
    have hu : ∑ v : Fin 3, unary v (xOpt v) = 0 := by decide
    rw [hu, zero_add]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.edgeFinset, Set.mem_toFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.pathGraph_adj] at he
      simp only [ec, pairEdgeCost_mk, B]
      revert he; fin_cases u <;> fin_cases v <;> decide
  have hx_zero : pairwiseObj (SimpleGraph.pathGraph 3) unary ec x = 0 :=
    le_antisymm ((hmin xOpt).trans hOpt_zero.le) (hnonneg x)
  have h01_val : (0 : ℤ) < ec s(0, 1) (fun _ _ ↦ 0) := by
    simp [ec, pairEdgeCost_mk, B]
  have hpos : 0 < pairwiseObj (SimpleGraph.pathGraph 3) unary ec (fun _ ↦ 0) := by
    rw [pairwiseObj_def]
    have hu : 0 ≤ ∑ v : Fin 3, unary v 0 := Finset.sum_nonneg fun v _ ↦ by
      fin_cases v <;> simp only [unary] <;> split_ifs <;> omega
    have he_le : ec s(0, 1) (fun _ _ ↦ 0) ≤
        ∑ e ∈ @SimpleGraph.edgeFinset (Fin 3) (SimpleGraph.pathGraph 3)
          (@SimpleGraph.fintypeEdgeSet _ _ Sym2.instFintype (Classical.decRel _)),
          ec e (fun _ _ ↦ 0) := by
      refine Finset.single_le_sum (f := fun e ↦ ec e (fun _ _ ↦ 0)) (fun e _ ↦ ?_) ?_
      · induction e using Sym2.ind with
        | _ u v => simp only [ec, pairEdgeCost_mk, B]; split_ifs <;> omega
      · simp only [SimpleGraph.edgeFinset, Set.mem_toFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.pathGraph_adj]
        decide
    exact add_pos_of_nonneg_of_pos hu (h01_val.trans_le he_le)
  refine ⟨hmin, hx_zero, hpos, fun heq ↦ ?_⟩
  rw [← heq, hx_zero] at hpos
  exact lt_irrefl 0 hpos

/-- `[Nontrivial]` junction-tree witness on `SimpleGraph.completeGraph (Fin 2)` with binary
state space `Fin 2` and width-`1` tree decomposition: `jtBacktrack` attains the exact global
minimum `0`, differs from the non-optimal identity assignment, and satisfies the treewidth
table-size bound `∑ t, bagStateCard X B t ≤ 1 * 2 ^ (1 + 1)`. -/
private theorem exists_nontrivial_jtBacktrack_globalMin :
    let G := SimpleGraph.completeGraph (Fin 2)
    let hTDw : G.IsTreeDecompositionOfWidthLe (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ Set.univ) 1 :=
      ⟨G.isTreeDecomposition_trivial, fun _ ↦ ⟨Set.finite_univ, by rw [Set.ncard_univ]; simp⟩⟩
    let unary : Fin 2 → Fin 2 → ℤ := fun _ _ ↦ 0
    let B : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℤ := fun _ _ a b ↦ if a = b then 0 else 1
    let hB : ∀ u v a b, B u v a b = B v u b a := fun _ _ _ _ ↦ by
      simp only [B, eq_comm]
    let ec := pairEdgeCost B hB
    let x := jtBacktrack hTDw.1 (0 : Fin 1) unary ec
    IsGlobalMin (pairwiseObj G unary ec) x ∧
      pairwiseObj G unary ec x = 0 ∧
      0 < pairwiseObj G unary ec (fun v ↦ v) ∧
      x ≠ (fun v ↦ v) ∧
      ∑ t : Fin 1, bagStateCard (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 1 ↦ Set.univ) t ≤
        Fintype.card (Fin 1) * 2 ^ (1 + 1) := by
  classical
  intro G hTDw unary B hB ec x
  have hmin : IsGlobalMin (pairwiseObj G unary ec) x := jtBacktrack_isGlobalMin hTDw.1 0 unary ec
  have hnonneg : ∀ y : Fin 2 → Fin 2, 0 ≤ pairwiseObj G unary ec y := by
    intro y
    rw [pairwiseObj_def]
    refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ by simp [unary])
      (Finset.sum_nonneg fun e _ ↦ ?_)
    induction e using Sym2.ind with
    | _ u v => simp only [ec, pairEdgeCost_mk, B]; split_ifs <;> omega
  have hOpt_zero : pairwiseObj G unary ec (fun _ ↦ 0) = 0 := by
    rw [pairwiseObj_def]
    have hu : ∑ v : Fin 2, unary v 0 = 0 := by simp [unary]
    rw [hu, zero_add]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v => simp [ec, B]
  have hx_zero : pairwiseObj G unary ec x = 0 :=
    le_antisymm ((hmin (fun _ ↦ 0)).trans hOpt_zero.le) (hnonneg x)
  have h01_val : (0 : ℤ) < ec s(0, 1) (fun v _ ↦ v) := by
    simp [ec, pairEdgeCost_mk, B]
  have hpos : 0 < pairwiseObj G unary ec (fun v ↦ v) := by
    rw [pairwiseObj_def]
    have hu : ∑ v : Fin 2, unary v v = 0 := by simp [unary]
    have he_le : ec s(0, 1) (fun v _ ↦ v) ≤
        ∑ e ∈ @SimpleGraph.edgeFinset (Fin 2) G
          (@SimpleGraph.fintypeEdgeSet _ _ Sym2.instFintype (Classical.decRel _)),
          ec e (fun v _ ↦ v) := by
      refine Finset.single_le_sum (f := fun e ↦ ec e (fun v _ ↦ v)) (fun e _ ↦ ?_) ?_
      · induction e using Sym2.ind with
        | _ u v => simp only [ec, pairEdgeCost_mk, B]; split_ifs <;> omega
      · simp only [SimpleGraph.edgeFinset, Set.mem_toFinset, SimpleGraph.mem_edgeSet]
        decide
    rw [hu, zero_add]
    exact h01_val.trans_le he_le
  have htbl : ∑ t : Fin 1, bagStateCard (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 1 ↦ Set.univ) t ≤
      Fintype.card (Fin 1) * 2 ^ (1 + 1) :=
    sum_bagStateCard_le_of_widthLe (fun _ : Fin 2 ↦ Fin 2) hTDw (fun _ ↦ by simp) (by omega)
  refine ⟨hmin, hx_zero, hpos, fun heq ↦ ?_, htbl⟩
  rw [← heq, hx_zero] at hpos
  exact lt_irrefl 0 hpos

end Witnesses

end PaperLib.Optimization.ManyBodyExpansion
