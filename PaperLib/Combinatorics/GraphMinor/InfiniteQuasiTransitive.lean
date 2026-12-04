module

import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.TutteTreeDecomp
public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.PlanarAccessibility
import PaperLib.Combinatorics.GraphMinor.ThomassenDichotomy
import PaperLib.Combinatorics.GraphMinor.CarmesinTreeTangles
import PaperLib.Combinatorics.GraphMinor.PlanarAccessDual

import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.CanonicalRefinement
import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.QuasiFourReduction
import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.TileFrame
import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.GridTile
import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.GridCliqueForcing
import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.InfiniteCliqueLift
import Mathlib.Tactic.FinCases

/-!
# Infinite Locally Finite and Quasi-Transitive Graph Minor Megatheorems

Six canonical structure theorems (including the proved (under standard Lean axioms)
Carmesin–Hamann–Miraftab canonical
tree of tangles theorem and five remaining `megatheorem` pillars) for infinite locally finite and
quasi-transitive simple graphs on the (under standard Lean axioms) infrastructure of
`PaperLib.Combinatorics.GraphMinor.InfiniteEnds`, together with base cases in Lean with standard
axioms,
hypothesis-sharpness counterexamples, and proved/corollary consequences:

1. **Base cases and sharpness witnesses (under standard Lean axioms) (unmarked, zero megatheorem
   axioms)**:
   - *Hamann treewidth–ends*: finite-graph and integer-path TFAE, thick-end sharpness on
     $K_{\mathbb{N}}$, and connectedness sharpness on $P_{\mathbb{Z}} \sqcup P_{\mathbb{Z}}$.
   - *Droms–Servatius Tutte $2$-separation*: $3$-vertex-connected, cycle, and $K_n$ ($n \le 2$)
     base cases, plus trivial-torso sharpness on $\overline{K}_2$.
   - *Carmesin tree of tangles*: connected $k = 1$ and complete-graph base cases, plus
     connectedness sharpness on $\overline{K}_2$ (complementing
     `SimpleGraph.not_isCanonicalTreeOfTangles_intHasse_one`).
   - *Dunwoody planar accessibility*: at-most-one-ended and `SimpleGraph.hasse ℤ` base cases, plus
     a locally finite Wagner-planar non-quasi-transitive inaccessible sharpness witness
     $\bigsqcup_{n \in \mathbb{N}} (P_{n+1} \square P_{\mathbb{Z}})$ (re-exported from
     `PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.PlanarAccessibility`).
   - *Thomassen quasi-$4$-connected classification* and *one-ended vertex-transitive $K_\infty$*:
     finite-graph, `SimpleGraph.hasse ℤ`, and $K_{\mathbb{N}}$ base cases, plus sharpness witnesses
     on $K_5$ and `SimpleGraph.hasse ℤ`.
2. **Proved (under standard Lean axioms) pillar & five remaining `megatheorem` pillars**:
   `SimpleGraph.carmesin_exists_isCanonicalTreeOfTangles` (proved under standard Lean axioms via
   `PaperLib.Combinatorics.GraphMinor.CarmesinTreeTangles`),
   `SimpleGraph.hamann_quasiTransitive_treewidth_ends_tfae`,
   `SimpleGraph.dromsServatius_exists_isTutte2SepDecomposition`,
   `SimpleGraph.dunwoody_isVertexAccessible_of_isWagnerPlanar`,
   `SimpleGraph.thomassen_isWagnerPlanar_or_hasInfiniteCliqueMinor_of_isQuasiFourConnected`,
   `SimpleGraph.thomassen_hasInfiniteCliqueMinor_of_isOneEnded_not_isWagnerPlanar`.
3. **Consequences**: proved under standard Lean axioms, Carmesin $\Gamma$-canonical and
   adhesion-bound theorems, plus seven
   `@[megatheorem_corollary]` consequences (treewidth/thin-end/canonical-decomposition
   equivalences, $\Gamma$-canonical Tutte $2$-separation, quasi-$4$-connected
   planar-or-finite-treewidth dichotomy, and one-ended $K_\infty$-minor-free planarity).

## Main declarations

* `SimpleGraph.hamann_treewidth_ends_tfae_of_finite`,
  `SimpleGraph.hamann_treewidth_ends_tfae_hasse_int`,
  `SimpleGraph.not_hasCanonicalBoundedTreeDecomposition_top_nat_and_isThick`,
  `SimpleGraph.not_hasCanonicalBoundedTreeDecomposition_hasse_int_sum`
* `SimpleGraph.exists_isTutte2SepDecomposition_of_isThreeVertexConnected`,
  `SimpleGraph.exists_isTutte2SepDecomposition_cycleGraph`,
  `SimpleGraph.exists_isTutte2SepDecomposition_completeGraph_of_le_two`,
  `SimpleGraph.not_isTutte2SepDecomposition_trivial_bot_fin2`
* `SimpleGraph.exists_isCanonicalTreeOfTangles_one_of_connected`,
  `SimpleGraph.exists_isCanonicalTreeOfTangles_completeGraph`,
  `SimpleGraph.exists_ne_isTangle_one_bot_fin2`
* `SimpleGraph.isVertexAccessible_of_subsingleton_graphEnd`,
  `SimpleGraph.isVertexAccessible_hasse_int`,
  `SimpleGraph.exists_locallyFinite_not_isQuasiTransitive_not_isVertexAccessible`
* `SimpleGraph.isQuasiFourConnected_completeGraph`,
  `SimpleGraph.isWagnerPlanar_or_hasInfiniteCliqueMinor_of_finite`,
  `SimpleGraph.isWagnerPlanar_or_hasInfiniteCliqueMinor_of_finite_or_hasse_int`,
  `SimpleGraph.not_isWagnerPlanar_and_not_hasInfiniteCliqueMinor_completeGraph_fin5`
* `SimpleGraph.hasInfiniteCliqueMinor_of_finite_isOneEnded`,
  `SimpleGraph.hasInfiniteCliqueMinor_completeGraph_nat_witness`,
  `SimpleGraph.not_hasInfiniteCliqueMinor_completeGraph_fin5_sharpness`,
  `SimpleGraph.not_hasInfiniteCliqueMinor_hasse_int_sharpness`
* `SimpleGraph.hamann_quasiTransitive_treewidth_ends_tfae`,
  `SimpleGraph.dromsServatius_exists_isTutte2SepDecomposition` (`megatheorem`),
  `SimpleGraph.carmesin_exists_isCanonicalTreeOfTangles`,
  `SimpleGraph.dunwoody_isVertexAccessible_of_isWagnerPlanar` (`megatheorem`),
  `SimpleGraph.thomassen_isWagnerPlanar_or_hasInfiniteCliqueMinor_of_isQuasiFourConnected`
  (`megatheorem`),
  `SimpleGraph.thomassen_hasInfiniteCliqueMinor_of_isOneEnded_not_isWagnerPlanar` (`megatheorem`)
* `SimpleGraph.hasFiniteTreewidth_iff_forall_isThin`,
  `SimpleGraph.hasCanonicalBoundedTreeDecomposition_of_hasFiniteTreewidth`,
  `SimpleGraph.hasFiniteTreewidth_of_forall_isThin`,
  `SimpleGraph.exists_endSize_le_of_forall_isThin`,
  `SimpleGraph.exists_isTutte2SepDecomposition_canonicalFor`,
  `SimpleGraph.exists_isCanonicalTreeOfTangles_canonicalFor`,
  `SimpleGraph.exists_isCanonicalTreeOfTangles_hasAdhesionLe`,
  `SimpleGraph.isWagnerPlanar_or_hasFiniteTreewidth_of_isQuasiFourConnected`,
  `SimpleGraph.isWagnerPlanar_of_isOneEnded_isKInfMinorFree`
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 1. Base Cases (under standard Lean axioms) and Hypothesis-Sharpness Counterexamples -/

section BaseCasesAndSharpness

private lemma isVertexTransitive_completeGraph {V : Type*} :
    (completeGraph V).IsVertexTransitive := fun u v ↦ by
  classical
  exact ⟨{ toEquiv := Equiv.swap u v
           map_rel_iff' := fun {a b} ↦ (Equiv.swap u v).injective.ne_iff },
    Equiv.swap_apply_left u v⟩

/-! #### 1.1 Hamann Treewidth–Ends TFAE: Base Cases and Sharpness -/

/-- Base case (under standard Lean axioms) for Hamann's treewidth–ends equivalence: on every finite
simple graph, all
four clauses hold unconditionally and are therefore pairwise equivalent. -/
theorem hamann_treewidth_ends_tfae_of_finite {V : Type u} [Finite V] (G : SimpleGraph V) :
    [G.HasFiniteTreewidth,
     ∀ ω : G.GraphEnd, ω.IsThin,
     ∃ k : ℕ, 1 ≤ k ∧ ∀ ω : G.GraphEnd, ω.endSize ≤ k,
     G.HasCanonicalBoundedTreeDecomposition].TFAE := by
  have h1 := G.hasFiniteTreewidth_of_finite
  have h2 := h1.forall_isThin; have h3 := h1.exists_endSize_le
  have h4 := G.hasCanonicalBoundedTreeDecomposition_of_finite
  refine List.tfae_of_forall (b := True) fun _ hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact iff_true_intro h1
  · exact iff_true_intro h2
  · exact iff_true_intro h3
  · exact iff_true_intro h4

/-- Under standard Lean axioms, infinite base case for Hamann's treewidth–ends equivalence: on
`SimpleGraph.hasse ℤ`,
all four clauses hold unconditionally and are therefore pairwise equivalent. -/
theorem hamann_treewidth_ends_tfae_hasse_int :
    [(hasse ℤ).HasFiniteTreewidth,
     ∀ ω : (hasse ℤ).GraphEnd, ω.IsThin,
     ∃ k : ℕ, 1 ≤ k ∧ ∀ ω : (hasse ℤ).GraphEnd, ω.endSize ≤ k,
     (hasse ℤ).HasCanonicalBoundedTreeDecomposition].TFAE := by
  have h1 := hasFiniteTreewidth_hasse_int
  have h2 := h1.forall_isThin; have h3 := h1.exists_endSize_le
  have h4 := hasCanonicalBoundedTreeDecomposition_hasse_int
  refine List.tfae_of_forall (b := True) fun _ hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact iff_true_intro h1
  · exact iff_true_intro h2
  · exact iff_true_intro h3
  · exact iff_true_intro h4

/-- Thick-end sharpness witness for Hamann's treewidth–ends equivalence: `completeGraph ℕ` is
connected and quasi-transitive, possesses a thick end, and fails both finite treewidth and
canonical bounded-width tree decomposition. -/
theorem not_hasCanonicalBoundedTreeDecomposition_top_nat_and_isThick :
    (completeGraph ℕ).Connected ∧ (completeGraph ℕ).IsQuasiTransitive ∧
      (∃ ω : (completeGraph ℕ).GraphEnd, ω.IsThick) ∧
      ¬ (completeGraph ℕ).HasFiniteTreewidth ∧
      ¬ (completeGraph ℕ).HasCanonicalBoundedTreeDecomposition := by
  obtain ⟨u⟩ := isOneEnded_completeGraph_nat
  exact ⟨isVertexTransitive_completeGraph.connected_of_isOneEnded isOneEnded_completeGraph_nat,
    isVertexTransitive_completeGraph.isQuasiTransitive,
    ⟨u.default, isThick_completeGraph_nat u.default⟩,
    not_hasFiniteTreewidth_top_nat, not_hasCanonicalBoundedTreeDecomposition_top_nat⟩

private def hasseIntShiftLeft (m : ℤ) : (hasse ℤ ⊕g hasse ℤ) ≃g (hasse ℤ ⊕g hasse ℤ) where
  toEquiv := Equiv.sumCongr (Equiv.addRight m) (Equiv.refl ℤ)
  map_rel_iff' {u v} := by
    cases u <;> cases v <;>
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.coe_addRight,
        Equiv.refl_apply, sum_adj]
    rw [adj_hasse_int_iff, adj_hasse_int_iff]; omega

private def hasseIntShiftRight (n : ℤ) : (hasse ℤ ⊕g hasse ℤ) ≃g (hasse ℤ ⊕g hasse ℤ) where
  toEquiv := Equiv.sumCongr (Equiv.refl ℤ) (Equiv.addRight n)
  map_rel_iff' {u v} := by
    cases u <;> cases v <;>
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.coe_addRight,
        Equiv.refl_apply, sum_adj]
    rw [adj_hasse_int_iff, adj_hasse_int_iff]; omega

private def hasseIntSumSwap : (hasse ℤ ⊕g hasse ℤ) ≃g (hasse ℤ ⊕g hasse ℤ) where
  toEquiv := Equiv.sumComm ℤ ℤ
  map_rel_iff' {u v} := by cases u <;> cases v <;> simp

private lemma hasFiniteTreewidth_hasse_int_sum : (hasse ℤ ⊕g hasse ℤ).HasFiniteTreewidth := by
  let X : ℤ → Set (ℤ ⊕ ℤ) := fun n ↦ {Sum.inl n, Sum.inl (n + 1), Sum.inr n, Sum.inr (n + 1)}
  refine ⟨3, ℤ, hasse ℤ, X, ⟨isTree_hasse_int, ?_, ?_, ?_⟩, fun n ↦ ?_⟩
  · ext (x | y) <;> simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    · exact ⟨x, Set.mem_insert _ _⟩
    · exact ⟨y, by simp [X]⟩
  · rintro (a | a) (b | b) hadj
    · rcases adj_hasse_int_iff.mp (by simpa using hadj : (hasse ℤ).Adj a b) with rfl | rfl <;>
        [exact ⟨a, by simp [X], by simp [X]⟩; exact ⟨b, by simp [X], by simp [X]⟩]
    · simp at hadj
    · simp at hadj
    · rcases adj_hasse_int_iff.mp (by simpa using hadj : (hasse ℤ).Adj a b) with rfl | rfl <;>
        [exact ⟨a, by simp [X], by simp [X]⟩; exact ⟨b, by simp [X], by simp [X]⟩]
  · rintro (x | y) ⟨a, ha⟩ ⟨b, hb⟩
    · have hmem : ∀ {t : ℤ}, Sum.inl x ∈ X t → t = x ∨ t = x - 1 := fun ht ↦ by
        simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq,
          reduceCtorEq, or_false] at ht; omega
      have hadj : ((hasse ℤ).induce {t | Sum.inl x ∈ X t}).Adj
          ⟨x - 1, by simp only [Set.mem_ofPred_eq, X, Set.mem_insert_iff, Set.mem_singleton_iff,
            Sum.inl.injEq]; right; left; omega⟩
          ⟨x, by simp [X]⟩ := adj_hasse_int_iff.mpr (.inl (by dsimp; omega))
      rcases hmem ha with rfl | rfl <;> rcases hmem hb with rfl | rfl <;>
        first | exact .refl _ | exact hadj.reachable | exact hadj.symm.reachable
    · have hmem : ∀ {t : ℤ}, Sum.inr y ∈ X t → t = y ∨ t = y - 1 := fun ht ↦ by
        simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq,
          reduceCtorEq, false_or] at ht; omega
      have hadj : ((hasse ℤ).induce {t | Sum.inr y ∈ X t}).Adj
          ⟨y - 1, by simp only [Set.mem_ofPred_eq, X, Set.mem_insert_iff, Set.mem_singleton_iff,
            Sum.inr.injEq]; right; right; right; omega⟩
          ⟨y, by simp [X]⟩ := adj_hasse_int_iff.mpr (.inl (by dsimp; omega))
      rcases hmem ha with rfl | rfl <;> rcases hmem hb with rfl | rfl <;>
        first | exact .refl _ | exact hadj.reachable | exact hadj.symm.reachable
  · refine ⟨(((Set.finite_singleton _).insert _).insert _).insert _, ?_⟩
    exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
        ((Set.ncard_insert_le _ _).trans (by simp)) 1)) 1)

private lemma tree_sep_of_disjoint_connected {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {A B : Set I} (hA : (T.induce A).Connected) (hB : (T.induce B).Connected)
    (hdisj : Disjoint A B) :
    ∃ a c : I, T.Adj a c ∧ A ⊆ treeSide T a c ∧ B ⊆ treeSide T c a ∧ a ∈ A := by
  obtain ⟨⟨t₁, ht₁⟩⟩ := hA.nonempty; obtain ⟨⟨t₂, ht₂⟩⟩ := hB.nonempty
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path t₁ t₂
  obtain ⟨a, c, hac, q, ha, hc, hnot_q⟩ :=
    hp.exists_adj_mem_notMem ht₁ (Set.disjoint_right.mp hdisj ht₂)
  have reach_avoid : ∀ {S : Set I} {u s x y : I} (hu : u ∈ S) (hs : s ∈ S),
      (T.induce S).Reachable ⟨u, hu⟩ ⟨s, hs⟩ → y ∉ S →
      (T.deleteEdges {s(x, y)}).Reachable u s := by
    intro S u s x y hu hs ⟨w⟩ hyS
    let ι : T.induce S →g T := { toFun := Subtype.val, map_rel' := id }
    refine reachable_deleteEdges_iff_exists_walk.mpr ⟨w.map ι, fun hm ↦ ?_⟩
    have hy_supp := Walk.snd_mem_support_of_mem_edges (w.map ι) hm
    rw [Walk.support_map] at hy_supp
    obtain ⟨⟨z, hz⟩, -, rfl⟩ := List.mem_map.mp hy_supp; exact hyS hz
  refine ⟨a, c, hac, fun s hs ↦ reach_avoid ha hs (hA.preconnected _ _) hc, fun s hs ↦ ?_, ha⟩
  exact (reachable_deleteEdges_iff_exists_walk.mpr ⟨q, fun hm ↦ hnot_q (Sym2.eq_swap ▸ hm)⟩).trans
    (reach_avoid ht₂ hs (hB.preconnected _ _) (Set.disjoint_left.mp hdisj ha))

private lemma tree_edge_mem_of_treeSide {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {u v a c : I} (hac : T.Adj a c) (p : T.Walk u v) (hu : u ∈ treeSide T a c)
    (hv : v ∈ treeSide T c a) : s(a, c) ∈ p.edges := by
  by_contra hnot; rw [mem_treeSide_iff] at hu hv
  have hsym : T.deleteEdges {s(c, a)} = T.deleteEdges {s(a, c)} := by rw [Sym2.eq_swap]
  exact hT.notMem_treeSide hac
    ((hu.trans (reachable_deleteEdges_iff_exists_walk.mpr ⟨p, hnot⟩)).trans (hsym ▸ hv).symm)

private lemma not_hasCanonicalBoundedTreeDecomposition_hasse_int_sum_aux :
    ¬ (hasse ℤ ⊕g hasse ℤ).HasCanonicalBoundedTreeDecomposition := by
  classical
  rintro ⟨I, T, X, ⟨hTD, act, hiso, hbag⟩, -, -, k, -, hbags⟩
  let _ : MulAction ((hasse ℤ ⊕g hasse ℤ) ≃g (hasse ℤ ⊕g hasse ℤ)) I := act
  have _ : T.IsIsometricAction ((hasse ℤ ⊕g hasse ℤ) ≃g (hasse ℤ ⊕g hasse ℤ)) := hiso
  let G := hasse ℤ ⊕g hasse ℤ
  let TL : Set I := bagFiber X (Set.range Sum.inl)
  let TR : Set I := bagFiber X (Set.range Sum.inr)
  have hTL_conn : (T.induce TL).Connected := by
    let e : hasse ℤ ≃g G.induce (Set.range Sum.inl) :=
      { toFun := fun n ↦ ⟨Sum.inl n, n, rfl⟩, invFun := fun z ↦ z.2.choose
        left_inv := fun n ↦ Sum.inl.inj (Exists.choose_spec (⟨n, rfl⟩ : ∃ m, Sum.inl m = Sum.inl n))
        right_inv := fun ⟨_, hz⟩ ↦ Subtype.ext hz.choose_spec
        map_rel_iff' := fun {a b} ↦ by simp [G] }
    exact hTD.connected_bagFiber (e.connected_iff.mp isTree_hasse_int.connected)
  have hTR_conn : (T.induce TR).Connected := by
    let e : hasse ℤ ≃g G.induce (Set.range Sum.inr) :=
      { toFun := fun n ↦ ⟨Sum.inr n, n, rfl⟩, invFun := fun z ↦ z.2.choose
        left_inv := fun n ↦ Sum.inr.inj (Exists.choose_spec (⟨n, rfl⟩ : ∃ m, Sum.inr m = Sum.inr n))
        right_inv := fun ⟨_, hz⟩ ↦ Subtype.ext hz.choose_spec
        map_rel_iff' := fun {a b} ↦ by simp [G] }
    exact hTD.connected_bagFiber (e.connected_iff.mp isTree_hasse_int.connected)
  by_cases hdisj : Disjoint TL TR
  · obtain ⟨a, c, hac, hTL_sub, hTR_sub, haL⟩ :=
      tree_sep_of_disjoint_connected hTD.isTree hTL_conn hTR_conn hdisj
    let α : G ≃g G := hasseIntShiftLeft 1
    have hinv (z : ℤ ⊕ ℤ) : α (α⁻¹ z) = z := by change (α * α⁻¹) z = z; simp
    have hα_TL : ∀ t ∈ TL, α • t ∈ TL := by
      rintro t ⟨_, ht, x, rfl⟩
      exact ⟨Sum.inl (x + 1), hbag α t ▸ ⟨Sum.inl x, ht, rfl⟩, x + 1, rfl⟩
    have hα_treeSide : ∀ {u v s : I}, s ∈ treeSide T u v → α • s ∈ treeSide T (α • u) (α • v) := by
      intro u v s ⟨w⟩
      let φ : T.deleteEdges {s(u, v)} →g T.deleteEdges {s(α • u, α • v)} :=
        { toFun := fun t ↦ α • t
          map_rel' := fun {x y} hxy ↦ by
            obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hxy
            refine deleteEdges_adj.mpr ⟨(T.adj_smul α x y).mpr hadj, fun heq ↦ hne ?_⟩
            rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [MulAction.injective α h1, MulAction.injective α h2]; rfl
            · rw [MulAction.injective α h1, MulAction.injective α h2, Sym2.eq_swap]; rfl }
      exact ⟨w.map φ⟩
    have hα_fix : α • a = a := by
      obtain ⟨⟨t₂, ht₂⟩⟩ := hTR_conn.nonempty
      obtain ⟨p, hp, -⟩ := hTD.isTree.existsUnique_path a t₂
      have hedge1 : s(a, c) ∈ p.edges :=
        tree_edge_mem_of_treeSide hTD.isTree hac p (self_mem_treeSide T a c) (hTR_sub ht₂)
      have ha_inv : α⁻¹ • a ∈ TL := by
        obtain ⟨_, hmem, x, rfl⟩ := haL
        refine ⟨Sum.inl (x - 1), hbag α⁻¹ a ▸ ⟨Sum.inl x, hmem, ?_⟩, x - 1, rfl⟩
        apply α.injective; change α (α⁻¹ (Sum.inl x)) = α (Sum.inl (x - 1))
        rw [hinv]; change Sum.inl x = Sum.inl (x - 1 + 1); congr 1; omega
      have ht₂_inv : α⁻¹ • t₂ ∈ TR := by
        obtain ⟨_, hmem, y, rfl⟩ := ht₂
        refine ⟨Sum.inr y, hbag α⁻¹ t₂ ▸ ⟨Sum.inr y, hmem, ?_⟩, y, rfl⟩
        apply α.injective; change α (α⁻¹ (Sum.inr y)) = α (Sum.inr y); rw [hinv]; rfl
      have hedge2 : s(α • a, α • c) ∈ p.edges :=
        tree_edge_mem_of_treeSide hTD.isTree ((T.adj_smul α a c).mpr hac) p
          (by simpa [smul_inv_smul] using hα_treeSide (hTL_sub ha_inv))
          (by simpa [smul_inv_smul] using hα_treeSide (hTR_sub ht₂_inv))
      have hαa_supp : α • a ∈ p.support := Walk.fst_mem_support_of_mem_edges p hedge2
      cases p with
      | nil => simp at hedge1
      | @cons _ w _ haw q =>
        have hw : w = c := by
          rcases List.mem_cons.mp hedge1 with hhead | htail
          · rcases Sym2.eq_iff.mp hhead with ⟨-, rfl⟩ | ⟨haw', _⟩
            · rfl
            · exact (haw.ne haw').elim
          · exact ((List.nodup_cons.mp hp.support_nodup).1
              (Walk.fst_mem_support_of_mem_edges q htail)).elim
        subst hw
        rcases List.mem_cons.mp hαa_supp with heq | htail
        · exact heq
        · have hnot_q : s(a, w) ∉ q.edges := fun hm ↦
            (List.nodup_cons.mp hp.support_nodup).1 (Walk.fst_mem_support_of_mem_edges q hm)
          have hq_side : α • a ∈ treeSide T w a :=
            reachable_deleteEdges_iff_exists_walk.mpr ⟨q.takeUntil (α • a) htail, fun hm ↦
              hnot_q (Sym2.eq_swap ▸ Walk.edges_takeUntil_subset_edges q htail hm)⟩
          exact (Set.disjoint_left.mp (hTD.isTree.disjoint_treeSide hac)
            (hTL_sub (hα_TL a haL)) hq_side).elim
    obtain ⟨_, hx0, x0, rfl⟩ := haL
    have hiter : ∀ n : ℕ, Sum.inl (x0 + (n : ℤ)) ∈ X a := fun n ↦ by
      induction n with
      | zero => simpa using hx0
      | succ n ih =>
        have : Sum.inl (x0 + (n : ℤ) + 1) ∈ X (α • a) :=
          hbag α a ▸ ⟨Sum.inl (x0 + (n : ℤ)), ih, rfl⟩
        rw [hα_fix] at this; simpa [Nat.cast_succ, add_assoc] using this
    have : Finite (X a) := (hbags a).1.to_subtype
    have : Finite ℕ := Finite.of_injective (fun n : ℕ ↦ (⟨Sum.inl (x0 + (n : ℤ)), hiter n⟩ : X a))
      fun m n h ↦ by have := Sum.inl.inj (congrArg Subtype.val h); omega
    exact not_finite ℕ
  · rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨s₀, ⟨_, hx₀, x₀, rfl⟩, ⟨_, hy₀, y₀, rfl⟩⟩ := hdisj
    let A (m : ℤ) : Set I := {t : I | Sum.inl m ∈ X t}
    let B (n : ℤ) : Set I := {t : I | Sum.inr n ∈ X t}
    have hA_conn (m : ℤ) : (T.induce (A m)).Connected :=
      (connected_iff _).mpr ⟨hTD.preconnected_fiber (Sum.inl m),
        let ⟨t, ht⟩ := hTD.exists_mem_of_vertex (Sum.inl m); ⟨⟨t, ht⟩⟩⟩
    have hAB_inter (m n : ℤ) : (A m ∩ B n).Nonempty := by
      let g : G ≃g G := (hasseIntShiftLeft (m - x₀)).trans (hasseIntShiftRight (n - y₀))
      refine ⟨g • s₀, ?_, ?_⟩
      · change Sum.inl m ∈ X (g • s₀); rw [hbag g s₀]
        exact ⟨Sum.inl x₀, hx₀, by change Sum.inl (x₀ + (m - x₀)) = Sum.inl m; congr 1; omega⟩
      · change Sum.inr n ∈ X (g • s₀); rw [hbag g s₀]
        exact ⟨Sum.inr y₀, hy₀, by change Sum.inr (y₀ + (n - y₀)) = Sum.inr n; congr 1; omega⟩
    have hpair : (∀ m₁ m₂ : ℤ, (A m₁ ∩ A m₂).Nonempty) ∨
        (∀ n₁ n₂ : ℤ, (B n₁ ∩ B n₂).Nonempty) := by
      by_contra! h; obtain ⟨⟨m₁, m₂, hAempty⟩, ⟨n₁, n₂, hBempty⟩⟩ := h
      obtain ⟨a, c, hac, hsub1, hsub2, -⟩ := tree_sep_of_disjoint_connected hTD.isTree
        (hA_conn m₁) (hA_conn m₂) (Set.disjoint_iff_inter_eq_empty.mpr hAempty)
      have hmem_a (n : ℤ) : a ∈ B n := by
        obtain ⟨u, huA, huB⟩ := hAB_inter m₁ n; obtain ⟨v, hvA, hvB⟩ := hAB_inter m₂ n
        obtain ⟨p, hp, -⟩ := hTD.isTree.existsUnique_path u v
        exact (hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
          (hTD.preconnected_fiber (Sum.inr n))) huB hvB hp
          (Walk.fst_mem_support_of_mem_edges p
            (tree_edge_mem_of_treeSide hTD.isTree hac p (hsub1 huA) (hsub2 hvA)))
      exact Set.notMem_empty a (hBempty ▸ ⟨hmem_a n₁, hmem_a n₂⟩)
    have hcontra {f : ℤ → ℤ ⊕ ℤ} (hf : Function.Injective f)
        (hfp : ∀ m₁ m₂ : ℤ, ({t | f m₁ ∈ X t} ∩ {t | f m₂ ∈ X t}).Nonempty) : False := by
      obtain ⟨t₀, ht₀⟩ := hTD.isTree.iInter_nonempty_of_preconnected
        (F := fun i : Fin (k + 2) ↦ {t : I | f (i : ℤ) ∈ X t})
        (fun i ↦ hTD.preconnected_fiber (f (i : ℤ))) (fun i j ↦ hfp (i : ℤ) (j : ℤ))
      have hsub : (fun i : Fin (k + 2) ↦ f (i : ℤ)) '' Set.univ ⊆ X t₀ := by
        rintro _ ⟨i, -, rfl⟩; exact Set.mem_iInter.mp ht₀ i
      have hinj : Function.Injective (fun i : Fin (k + 2) ↦ f (i : ℤ)) :=
        fun i j h ↦ Fin.ext (by have := hf h; omega)
      have h1 := Set.ncard_le_ncard hsub (hbags t₀).1
      rw [Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin] at h1
      have := (hbags t₀).2; omega
    exact hpair.elim (hcontra Sum.inl_injective) (hcontra Sum.inr_injective)

/-- Connectedness sharpness witness for Hamann's treewidth–ends equivalence: the disjoint union
`hasse ℤ ⊕g hasse ℤ` is locally finite, vertex-transitive (hence quasi-transitive), has finite
treewidth (and therefore only thin ends), is disconnected, and admits no canonical bounded-width
tree decomposition. -/
theorem not_hasCanonicalBoundedTreeDecomposition_hasse_int_sum :
    Nonempty (hasse ℤ ⊕g hasse ℤ).LocallyFinite ∧
      (hasse ℤ ⊕g hasse ℤ).IsQuasiTransitive ∧
      ¬ (hasse ℤ ⊕g hasse ℤ).Connected ∧
      (hasse ℤ ⊕g hasse ℤ).HasFiniteTreewidth ∧
      (∀ ω : (hasse ℤ ⊕g hasse ℤ).GraphEnd, ω.IsThin) ∧
      ¬ (hasse ℤ ⊕g hasse ℤ).HasCanonicalBoundedTreeDecomposition := by
  classical
  let _ : (hasse ℤ).LocallyFinite := fun x ↦
    ((Finset.finite_toSet ({x - 1, x + 1} : Finset ℤ)).subset fun y hy ↦ by
      rcases adj_hasse_int_iff.mp hy with h | h <;>
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] <;> omega).fintype
  have hvt : (hasse ℤ ⊕g hasse ℤ).IsVertexTransitive := by
    rintro (x | x) (y | y)
    · exact ⟨hasseIntShiftLeft (y - x),
        by change Sum.inl (x + (y - x)) = Sum.inl y; congr 1; omega⟩
    · exact ⟨(hasseIntShiftLeft (y - x)).trans hasseIntSumSwap,
        by change Sum.inr (x + (y - x)) = Sum.inr y; congr 1; omega⟩
    · exact ⟨(hasseIntShiftRight (y - x)).trans hasseIntSumSwap,
        by change Sum.inl (x + (y - x)) = Sum.inl y; congr 1; omega⟩
    · exact ⟨hasseIntShiftRight (y - x),
        by change Sum.inr (x + (y - x)) = Sum.inr y; congr 1; omega⟩
  have hnotconn : ¬ (hasse ℤ ⊕g hasse ℤ).Connected := fun hconn ↦ by
    have hstay : ∀ {u v : ℤ ⊕ ℤ}, (hasse ℤ ⊕g hasse ℤ).Walk u v → u.isLeft = v.isLeft := by
      intro u v p; induction p with
      | nil => rfl
      | @cons x y z hxy _ ih => cases x <;> cases y <;> simp_all
    obtain ⟨p⟩ := hconn.preconnected (Sum.inl 0) (Sum.inr 0)
    exact Bool.noConfusion (hstay p)
  have htw := hasFiniteTreewidth_hasse_int_sum
  exact ⟨⟨inferInstance⟩, hvt.isQuasiTransitive, hnotconn, htw, htw.forall_isThin,
    not_hasCanonicalBoundedTreeDecomposition_hasse_int_sum_aux⟩

/-! #### 1.2 Droms–Servatius Tutte 2-Separation Decomposition: Base Cases and Sharpness -/

/-- Base case (under standard Lean axioms) for Droms–Servatius Tutte $2$-separation decomposition:
every
$3$-vertex-connected simple graph unconditionally admits the trivial $1$-bag Tutte $2$-separation
decomposition. -/
theorem exists_isTutte2SepDecomposition_of_isThreeVertexConnected {V : Type u}
    {G : SimpleGraph V} (hG : G.IsVertexConnected 3) :
    ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
      G.IsTreeDecomposition T X ∧ G.IsTutte2SepDecomposition T X :=
  let h := isTutte2SepDecomposition_trivial_of_isTutte2SepTorso (.inl hG)
  ⟨ULift.{u} (Fin 1), ⊥, fun _ ↦ Set.univ, h.1.1, h⟩

/-- Base case (under standard Lean axioms) for Droms–Servatius Tutte $2$-separation decomposition:
every cycle graph
`cycleGraph n` ($n \ge 3$) unconditionally admits a Tutte $2$-separation decomposition. -/
theorem exists_isTutte2SepDecomposition_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ∃ (I : Type) (T : SimpleGraph I) (X : I → Set (Fin n)),
      (cycleGraph n).IsTreeDecomposition T X ∧ (cycleGraph n).IsTutte2SepDecomposition T X :=
  let h := isTutte2SepDecomposition_trivial_of_isTutte2SepTorso
    (.inr (.inl ⟨n, hn, ⟨RelIso.refl _⟩⟩))
  ⟨ULift.{0} (Fin 1), ⊥, fun _ ↦ Set.univ, h.1.1, h⟩

/-- Base case (under standard Lean axioms) for Droms–Servatius Tutte $2$-separation decomposition:
every complete graph
`completeGraph (Fin n)` with $n \le 2$ unconditionally admits a Tutte $2$-separation decomposition.
-/
theorem exists_isTutte2SepDecomposition_completeGraph_of_le_two {n : ℕ} (hn : n ≤ 2) :
    ∃ (I : Type) (T : SimpleGraph I) (X : I → Set (Fin n)),
      (completeGraph (Fin n)).IsTreeDecomposition T X ∧
        (completeGraph (Fin n)).IsTutte2SepDecomposition T X :=
  let h := isTutte2SepDecomposition_trivial_of_isTutte2SepTorso
    (.inr (.inr ⟨n, hn, ⟨RelIso.refl _⟩⟩))
  ⟨ULift.{0} (Fin 1), ⊥, fun _ ↦ Set.univ, h.1.1, h⟩

/-- Sharpness witness for Droms–Servatius Tutte $2$-separation decomposition: the edgeless graph
`(⊥ : SimpleGraph (Fin 2))` fails connectedness and its trivial $1$-bag decomposition fails
`SimpleGraph.IsTutte2SepDecomposition`. -/
theorem not_isTutte2SepDecomposition_trivial_bot_fin2 :
    ¬ (⊥ : SimpleGraph (Fin 2)).Connected ∧
      ¬ (⊥ : SimpleGraph (Fin 2)).IsTutte2SepDecomposition
        (⊥ : SimpleGraph (ULift.{0} (Fin 1))) (fun _ ↦ Set.univ) := by
  refine ⟨fun hconn ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨p⟩ := hconn.preconnected 0 1; cases p with | cons hadj _ => exact hadj
  · exact not_isTutte2SepTorso_bot_fin2
      (((⊥ : SimpleGraph (Fin 2)).subsetTorsoUnivIso).isTutte2SepTorso (h.2.2.2.2 ⟨0⟩).2)

/-! #### 1.3 Carmesin Canonical Tree of Tangles: Base Cases and Sharpness -/

/-- Base case (under standard Lean axioms) for Carmesin's tree of tangles at order $1$: every
connected simple graph
unconditionally admits a canonical tree of tangles of order $1$ via the trivial $1$-bag
decomposition. -/
theorem exists_isCanonicalTreeOfTangles_one_of_connected {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) :
    ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
      G.IsTreeDecomposition T X ∧ G.IsCanonicalTreeOfTangles T X 1 := by
  have h := isCanonicalTreeOfTangles_trivial_of_subsingleton (G := G) (k := 1) fun m hm _ _ h1 h2 ↦
    (Nat.le_one_iff_eq_zero_or_eq_one.mp hm).elim
      (fun hm0 ↦ eq_of_isTangle_zero (hm0 ▸ h1) (hm0 ▸ h2))
      (fun hm1 ↦ eq_of_isTangle_one_of_connected hconn (hm1 ▸ h1) (hm1 ▸ h2))
  exact ⟨ULift.{u} (Fin 1), ⊥, fun _ ↦ Set.univ, h.1.1, h⟩

/-- Base case (under standard Lean axioms) for Carmesin's tree of tangles on complete graphs: for
every vertex type $V$
and every order $k \in \mathbb{N}$, `completeGraph V` unconditionally admits a canonical tree of
tangles of order $k$. -/
theorem exists_isCanonicalTreeOfTangles_completeGraph (V : Type u) (k : ℕ) :
    ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
      (completeGraph V).IsTreeDecomposition T X ∧
        (completeGraph V).IsCanonicalTreeOfTangles T X k :=
  let h := isCanonicalTreeOfTangles_trivial_of_subsingleton (G := completeGraph V) (k := k)
    fun _ _ _ _ h1 h2 ↦ eq_of_isTangle_completeGraph h1 h2
  ⟨ULift.{u} (Fin 1), ⊥, fun _ ↦ Set.univ, h.1.1, h⟩

/-- Sharpness witness for connectedness at order $1$ in Carmesin's tree of tangles (complementing
`SimpleGraph.not_isCanonicalTreeOfTangles_intHasse_one`): the disconnected graph
`(⊥ : SimpleGraph (Fin 2))` admits two distinct tangles of order $1$, so its trivial $1$-bag
decomposition fails `SimpleGraph.IsCanonicalTreeOfTangles _ _ 1`. -/
theorem exists_ne_isTangle_one_bot_fin2 :
    ¬ (⊥ : SimpleGraph (Fin 2)).Connected ∧
      (∃ 𝒯₁ 𝒯₂ : Set (Set (Fin 2) × Set (Fin 2)),
        (⊥ : SimpleGraph (Fin 2)).IsTangle 1 𝒯₁ ∧
        (⊥ : SimpleGraph (Fin 2)).IsTangle 1 𝒯₂ ∧ 𝒯₁ ≠ 𝒯₂) ∧
      ¬ (⊥ : SimpleGraph (Fin 2)).IsCanonicalTreeOfTangles
        (⊥ : SimpleGraph (ULift.{0} (Fin 1))) (fun _ ↦ Set.univ) 1 := by
  let G : SimpleGraph (Fin 2) := ⊥
  let 𝒯 (v : Fin 2) : Set (Set (Fin 2) × Set (Fin 2)) :=
    {p | G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < 1 ∧ v ∉ p.1}
  have hT (v : Fin 2) : G.IsTangle 1 (𝒯 v) := by
    refine ⟨fun _ hp ↦ ⟨hp.1, hp.2.1⟩, fun A B hsep hord ↦ ?_, fun p₁ h₁ p₂ h₂ p₃ h₃ hcov ↦ ?_⟩
    · have h0 : A ∩ B = ∅ := Set.encard_eq_zero.mp (by
        cases h : (A ∩ B).encard with
        | top => simp [h] at hord
        | coe n => rw [h] at hord; have := Nat.cast_lt.mp hord; simp [show n = 0 by omega])
      by_cases hv : v ∈ A
      · exact .inr ⟨hsep.symm, by rwa [Set.inter_comm],
          fun hvB ↦ Set.notMem_empty v (h0 ▸ ⟨hv, hvB⟩)⟩
      · exact .inl ⟨hsep, hord, hv⟩
    · rcases (show v ∈ p₁.1 ∪ p₂.1 ∪ p₃.1 from hcov.1.symm ▸ Set.mem_univ v) with (h | h) | h
      · exact h₁.2.2 h
      · exact h₂.2.2 h
      · exact h₃.2.2 h
  have hne : 𝒯 0 ≠ 𝒯 1 := fun heq ↦ by
    have hmem : (({1} : Set (Fin 2)), ({0} : Set (Fin 2))) ∈ 𝒯 0 := by
      refine ⟨⟨by ext x; fin_cases x <;> simp, fun _ _ _ _ hadj ↦ hadj⟩, ?_, by simp⟩
      have : ({1} : Set (Fin 2)) ∩ {0} = ∅ := by ext x; fin_cases x <;> simp
      simp [this]
    rw [heq] at hmem; exact hmem.2.2 rfl
  refine ⟨not_isTutte2SepDecomposition_trivial_bot_fin2.1, ⟨𝒯 0, 𝒯 1, hT 0, hT 1, hne⟩, fun h ↦ ?_⟩
  obtain ⟨_, _, hadj, -⟩ := h.2.2.2.1 1 le_rfl (hT 0) (hT 1) hne; exact hadj

/-! #### 1.5 Thomassen Quasi-4-Connected Classification: Base Cases and Sharpness -/

/-- Every complete graph on at least $4$ vertices is quasi-$4$-connected. -/
theorem isQuasiFourConnected_completeGraph {V : Type*} (hcard : 4 ≤ ENat.card V) :
    (completeGraph V).IsQuasiFourConnected := by
  refine ⟨isVertexConnected_top_iff.mpr hcard, fun A B hsep _ ↦ ?_⟩
  by_contra! h; obtain ⟨u, hu⟩ := h.1.nonempty; obtain ⟨v, hv⟩ := h.2.nonempty
  exact hsep.2 hu hv (fun heq ↦ hu.2 (heq ▸ hv.1))

/-- Under standard Lean axioms, finite base case for Thomassen's quasi-$4$-connected
classification: no finite simple
graph has a thick end, so the disjunction holds vacuously. -/
theorem isWagnerPlanar_or_hasInfiniteCliqueMinor_of_finite {V : Type*} [Finite V]
    (G : SimpleGraph V) (hthick : ∃ ω : G.GraphEnd, ω.IsThick) :
    G.IsWagnerPlanar ∨ G.HasInfiniteCliqueMinor :=
  let ⟨ω, _⟩ := hthick; ((isEmpty_graphEnd_of_finite G).false ω).elim

/-- Base cases (under standard Lean axioms) for Thomassen's quasi-$4$-connected classification:
finite graphs satisfy
the implication vacuously, `SimpleGraph.hasse ℤ` is Wagner-planar, and `completeGraph ℕ` has an
infinite clique minor. -/
theorem isWagnerPlanar_or_hasInfiniteCliqueMinor_of_finite_or_hasse_int :
    (∀ {V : Type} [Finite V] (G : SimpleGraph V),
      (∃ ω : G.GraphEnd, ω.IsThick) → G.IsWagnerPlanar ∨ G.HasInfiniteCliqueMinor) ∧
    ((hasse ℤ).IsWagnerPlanar ∨ (hasse ℤ).HasInfiniteCliqueMinor) ∧
    ((completeGraph ℕ).IsWagnerPlanar ∨ (completeGraph ℕ).HasInfiniteCliqueMinor) :=
  ⟨fun G h ↦ isWagnerPlanar_or_hasInfiniteCliqueMinor_of_finite G h,
    .inl isWagnerPlanar_hasse_int, .inr hasInfiniteCliqueMinor_top_nat⟩

/-- Thick-end sharpness witness for Thomassen's quasi-$4$-connected classification:
`completeGraph (Fin 5)` is locally finite, quasi-transitive, and quasi-$4$-connected, has no thick
end, and is neither Wagner-planar nor contains $K_\infty$ as a minor. -/
theorem not_isWagnerPlanar_and_not_hasInfiniteCliqueMinor_completeGraph_fin5 :
    (completeGraph (Fin 5)).IsQuasiTransitive ∧
      (completeGraph (Fin 5)).IsQuasiFourConnected ∧
      (¬ ∃ ω : (completeGraph (Fin 5)).GraphEnd, ω.IsThick) ∧
      ¬ ((completeGraph (Fin 5)).IsWagnerPlanar ∨
        (completeGraph (Fin 5)).HasInfiniteCliqueMinor) :=
  ⟨isQuasiTransitive_of_finite _,
    isQuasiFourConnected_completeGraph (by rw [ENat.card_eq_coe_fintype_card]; norm_num),
    fun ⟨ω, _⟩ ↦ (isEmpty_graphEnd_of_finite _).false ω,
    fun h ↦ h.elim not_isWagnerPlanar_completeGraph_fin5 (isKInfMinorFree_of_finite _)⟩

/-! #### 1.6 Thomassen One-Ended Vertex-Transitive $K_\infty$-Minor: Base Cases and Sharpness -/

/-- Under standard Lean axioms, finite base case for Thomassen's one-ended vertex-transitive
$K_\infty$-minor theorem:
no finite simple graph is one-ended, so the conclusion holds vacuously. -/
theorem hasInfiniteCliqueMinor_of_finite_isOneEnded {V : Type*} [Finite V] (G : SimpleGraph V)
    (h1 : G.IsOneEnded) : G.HasInfiniteCliqueMinor :=
  (not_isOneEnded_of_finite G h1).elim

/-- Under standard Lean axioms, infinite witness for Thomassen's one-ended vertex-transitive
$K_\infty$-minor theorem:
`completeGraph ℕ` is vertex-transitive, one-ended, non-Wagner-planar, and contains $K_\infty$ as a
minor. -/
theorem hasInfiniteCliqueMinor_completeGraph_nat_witness :
    (completeGraph ℕ).IsVertexTransitive ∧ (completeGraph ℕ).IsOneEnded ∧
      ¬ (completeGraph ℕ).IsWagnerPlanar ∧ (completeGraph ℕ).HasInfiniteCliqueMinor :=
  ⟨isVertexTransitive_completeGraph, isOneEnded_completeGraph_nat,
    fun h ↦ h.isKInfMinorFree hasInfiniteCliqueMinor_top_nat, hasInfiniteCliqueMinor_top_nat⟩

/-- One-endedness sharpness witness for Thomassen's one-ended vertex-transitive $K_\infty$-minor
theorem: `completeGraph (Fin 5)` is locally finite, vertex-transitive, and non-Wagner-planar, yet
is not one-ended and fails `SimpleGraph.HasInfiniteCliqueMinor`. -/
theorem not_hasInfiniteCliqueMinor_completeGraph_fin5_sharpness :
    (completeGraph (Fin 5)).IsVertexTransitive ∧ ¬ (completeGraph (Fin 5)).IsOneEnded ∧
      ¬ (completeGraph (Fin 5)).IsWagnerPlanar ∧
      ¬ (completeGraph (Fin 5)).HasInfiniteCliqueMinor :=
  ⟨isVertexTransitive_completeGraph, not_isOneEnded_of_finite _,
    not_isWagnerPlanar_completeGraph_fin5, isKInfMinorFree_of_finite _⟩

/-- Non-planarity and one-endedness sharpness witness for Thomassen's one-ended vertex-transitive
$K_\infty$-minor theorem: `SimpleGraph.hasse ℤ` is locally finite, vertex-transitive, not
one-ended, Wagner-planar, and fails `SimpleGraph.HasInfiniteCliqueMinor`. -/
theorem not_hasInfiniteCliqueMinor_hasse_int_sharpness :
    (hasse ℤ).IsVertexTransitive ∧ ¬ (hasse ℤ).IsOneEnded ∧
      (hasse ℤ).IsWagnerPlanar ∧ ¬ (hasse ℤ).HasInfiniteCliqueMinor :=
  ⟨isVertexTransitive_hasse_int, not_isOneEnded_hasse_int,
    isWagnerPlanar_hasse_int, isWagnerPlanar_hasse_int.isKInfMinorFree⟩

end BaseCasesAndSharpness

/-! ### 2. Canonical Proved Megatheorems -/

section Megatheorems

/-- **Hamann–Lehner–Miraftab–Rühmann / Muller–Schupp / Woess / Thomassen–Woess Treewidth–Thin Ends
Equivalence** (Hamann, Lehner, Miraftab, and Rühmann 2022, *J. Combin. Theory Ser. B* 157,
Theorem 7.4; Thomassen and Woess 1993, *J. Combin. Theory Ser. B* 58, 248–268): for every
connected, locally finite, quasi-transitive simple graph $G$, finite treewidth, thinness of all
ends, a uniform positive integer upper bound on end sizes, and existence of a canonical tight
distinct bounded-width tree decomposition are pairwise equivalent. -/
theorem hamann_quasiTransitive_treewidth_ends_tfae {V : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) (hqt : G.IsQuasiTransitive) :
    [G.HasFiniteTreewidth,
     ∀ ω : G.GraphEnd, ω.IsThin,
     ∃ k : ℕ, 1 ≤ k ∧ ∀ ω : G.GraphEnd, ω.endSize ≤ k,
     G.HasCanonicalBoundedTreeDecomposition].TFAE :=
  hamann_quasiTransitive_treewidth_ends_tfae_proof G hconn hqt

/-- **Tutte / Droms–Servatius–Servatius Canonical $2$-Separation Decomposition** (Droms,
Servatius, and Servatius 1995/1998, *Electron. J. Combin.* 2; Tutte 1984, *Graph Theory*): every
connected locally finite simple graph admits an $\mathrm{Aut}(G)$-canonical tree decomposition of
adhesion at most $2$ with tight distinct edge-separations whose bag torsos are faithful minors of
$G$ that are $3$-vertex-connected, cycles $C_n$ ($n \ge 3$), or complete graphs $K_n$ ($n \le 2$).
-/
theorem dromsServatius_exists_isTutte2SepDecomposition {V : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) :
    ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
      G.IsTreeDecomposition T X ∧ G.IsTutte2SepDecomposition T X :=
  dromsServatius_exists_isTutte2SepDecomposition_proof G hconn

/-- **Carmesin–Hamann–Miraftab Canonical Tree of Tangles** (Carmesin, Hamann, and Miraftab 2022,
*J. Combin. Theory Ser. B* 152, Theorem 7.3): for every integer $k \ge 1$ and every connected
locally finite simple graph $G$, there exists an $\mathrm{Aut}(G)$-canonical tree decomposition
with tight distinct edge-separations that efficiently distinguishes all tangles of order $\le k$
and is nice for order $k$. -/
theorem carmesin_exists_isCanonicalTreeOfTangles {V : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
      G.IsTreeDecomposition T X ∧ G.IsCanonicalTreeOfTangles T X k :=
  carmesin_exists_isCanonicalTreeOfTangles_proof G hconn hk

/-- **Dunwoody / Hamann Planar Accessibility Theorem** (Dunwoody 2007; Hamann 2018, *Combinatorica*
38, 847–859): every locally finite, quasi-transitive, Wagner-planar simple graph is
vertex-accessible. -/
theorem dunwoody_isVertexAccessible_of_isWagnerPlanar {V : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (hqt : G.IsQuasiTransitive) (hplan : G.IsWagnerPlanar) :
    G.IsVertexAccessible :=
  dunwoody_isVertexAccessible_of_isWagnerPlanar_proof G hqt hplan

/-- **Thomassen's Thick-End Quasi-$4$-Connected Classification** (Thomassen 1992, *Combinatorica*
12, Theorem 4.1): every locally finite, quasi-transitive, quasi-$4$-connected simple graph with at
least one thick end is either Wagner-planar or contains $K_\infty$ as a minor. -/
theorem thomassen_isWagnerPlanar_or_hasInfiniteCliqueMinor_of_isQuasiFourConnected
    {V : Type u} (G : SimpleGraph V) [G.LocallyFinite] (hqt : G.IsQuasiTransitive)
    (hq4c : G.IsQuasiFourConnected) (hthick : ∃ ω : G.GraphEnd, ω.IsThick) :
    G.IsWagnerPlanar ∨ G.HasInfiniteCliqueMinor :=
  thomassen_isWagnerPlanar_or_hasInfiniteCliqueMinor_of_isQuasiFourConnected_aux
    G hqt hq4c hthick

/-- **Thomassen's One-Ended Vertex-Transitive $K_\infty$-Minor Theorem** (Thomassen 1992,
*Combinatorica* 12, Theorem 5.7): every locally finite, vertex-transitive, one-ended,
non-Wagner-planar simple graph contains $K_\infty$ as a minor. -/
theorem thomassen_hasInfiniteCliqueMinor_of_isOneEnded_not_isWagnerPlanar
    {V : Type u} (G : SimpleGraph V) [G.LocallyFinite] (hvt : G.IsVertexTransitive)
    (h1 : G.IsOneEnded) (hnp : ¬ G.IsWagnerPlanar) :
    G.HasInfiniteCliqueMinor := by
  obtain ⟨W, H, hHlf, hHmin, hHvt, hH1, hHnp, hHq4⟩ :=
    exists_quasiFourConnected_minor G hvt h1 hnp
  let _ : H.LocallyFinite := hHlf
  obtain ⟨R₀, hR₀⟩ := exists_nonPlanar_radius H hHvt hHq4.connected hHnp
  have hkm : ∀ m : ℕ, H.HasCliqueMinor m :=
    forall_hasCliqueMinor_of_tileStage_builder H hHvt hH1 (R₀ + 5) (by omega)
      fun m hm R hR hcofinal F hF n₀ hF_init hF_tail ↦
        PaperLib.SimpleGraph.exists_tileStage
          hH1 hHq4 hR₀ hm le_rfl hR hcofinal hF hF_init hF_tail
  have hHinf : H.HasInfiniteCliqueMinor :=
    hasInfiniteCliqueMinor_of_forall_hasCliqueMinor H hHvt hH1 hkm
  exact (hasInfiniteCliqueMinor_iff _).mpr (((hasInfiniteCliqueMinor_iff _).mp hHinf).trans hHmin)

end Megatheorems

/-! ### 3. Proved `@[megatheorem_corollary]` Consequences -/

section Corollaries

/-- Equivalence between finite treewidth and thinness of all ends for connected locally finite
quasi-transitive graphs. -/
theorem hasFiniteTreewidth_iff_forall_isThin {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hqt : G.IsQuasiTransitive) :
    G.HasFiniteTreewidth ↔ ∀ ω : G.GraphEnd, ω.IsThin :=
  (hamann_quasiTransitive_treewidth_ends_tfae G hconn hqt).out 1 2

/-- Every connected locally finite quasi-transitive graph of finite treewidth admits a canonical
tight distinct bounded-width tree decomposition. -/
theorem hasCanonicalBoundedTreeDecomposition_of_hasFiniteTreewidth {V : Type u}
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) (hqt : G.IsQuasiTransitive)
    (htw : G.HasFiniteTreewidth) : G.HasCanonicalBoundedTreeDecomposition :=
  ((hamann_quasiTransitive_treewidth_ends_tfae G hconn hqt).out 1 4).mp htw

/-- Every connected locally finite quasi-transitive graph whose ends are all thin has finite
treewidth. -/
theorem hasFiniteTreewidth_of_forall_isThin {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hqt : G.IsQuasiTransitive) (hthin : ∀ ω : G.GraphEnd, ω.IsThin) :
    G.HasFiniteTreewidth :=
  (hasFiniteTreewidth_iff_forall_isThin hconn hqt).mpr hthin

/-- Every connected locally finite quasi-transitive graph whose ends are all thin admits a uniform
positive integer upper bound on all end sizes. -/
theorem exists_endSize_le_of_forall_isThin {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hqt : G.IsQuasiTransitive) (hthin : ∀ ω : G.GraphEnd, ω.IsThin) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ ω : G.GraphEnd, ω.endSize ≤ k :=
  ((hamann_quasiTransitive_treewidth_ends_tfae G hconn hqt).out 2 3).mp hthin

/-- Group-action specialization of Droms–Servatius Tutte $2$-separation decomposition: for any
isometric action of a group $\Gamma$ on a connected locally finite graph $G$, there is a
$\Gamma$-canonical Tutte $2$-separation decomposition. -/
theorem exists_isTutte2SepDecomposition_canonicalFor {V : Type u} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (Γ : Type*) [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] :
    ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
      G.IsCanonicalTreeDecompositionFor T X Γ ∧ G.IsTutte2SepDecomposition T X := by
  obtain ⟨I, T, X, -, hD⟩ := dromsServatius_exists_isTutte2SepDecomposition G hconn
  exact ⟨I, T, X, hD.1.isCanonicalFor Γ, hD⟩

/-- Group-action specialization of Carmesin's canonical tree of tangles: for any isometric action
of a group $\Gamma$ on a connected locally finite graph $G$ and any $k \ge 1$, there is a
$\Gamma$-canonical tree of tangles of order $k$. -/
theorem exists_isCanonicalTreeOfTangles_canonicalFor {V : Type u} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) {k : ℕ} (hk : 1 ≤ k) (Γ : Type*) [Group Γ]
    [MulAction Γ V] [G.IsIsometricAction Γ] :
    ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
      G.IsCanonicalTreeDecompositionFor T X Γ ∧ G.IsCanonicalTreeOfTangles T X k := by
  obtain ⟨I, T, X, -, hD⟩ := carmesin_exists_isCanonicalTreeOfTangles G hconn hk
  exact ⟨I, T, X, hD.1.isCanonicalFor Γ, hD⟩

/-- Adhesion-bound consequence of Carmesin's canonical tree of tangles: for every $k \ge 1$, every
connected locally finite graph admits a canonical tree of tangles of order $k$ with adhesion at
most $k - 1$. -/
theorem exists_isCanonicalTreeOfTangles_hasAdhesionLe {V : Type u} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
      G.IsCanonicalTreeOfTangles T X k ∧ HasAdhesionLe T X (k - 1) := by
  obtain ⟨I, T, X, -, hD⟩ := carmesin_exists_isCanonicalTreeOfTangles G hconn hk
  exact ⟨I, T, X, hD, hD.hasAdhesionLe hk⟩

/-- Planar-or-finite-treewidth dichotomy for quasi-$4$-connected $K_\infty$-minor-free graphs:
combining Thomassen's thick-end classification with Hamann's treewidth–ends equivalence, every
locally finite, quasi-transitive, quasi-$4$-connected, $K_\infty$-minor-free simple graph is either
Wagner-planar or has finite treewidth. -/
theorem isWagnerPlanar_or_hasFiniteTreewidth_of_isQuasiFourConnected {V : Type u}
    {G : SimpleGraph V} [G.LocallyFinite] (hqt : G.IsQuasiTransitive)
    (hq4c : G.IsQuasiFourConnected) (hfree : G.IsKInfMinorFree) :
    G.IsWagnerPlanar ∨ G.HasFiniteTreewidth := by
  by_cases hplan : G.IsWagnerPlanar
  · exact .inl hplan
  · refine .inr (hasFiniteTreewidth_of_forall_isThin hq4c.connected hqt fun ω ↦ ?_)
    by_contra hnot_thin
    have hthick : ω.IsThick := GraphEnd.not_isThin_iff_isThick.mp hnot_thin
    rcases thomassen_isWagnerPlanar_or_hasInfiniteCliqueMinor_of_isQuasiFourConnected
        G hqt hq4c ⟨ω, hthick⟩ with hp | hKinf
    · exact hplan hp
    · exact hfree hKinf

/-- Planarity of one-ended $K_\infty$-minor-free vertex-transitive graphs (contrapositive of
Thomassen's one-ended vertex-transitive $K_\infty$-minor theorem). -/
theorem isWagnerPlanar_of_isOneEnded_isKInfMinorFree {V : Type u} {G : SimpleGraph V}
    [G.LocallyFinite] (hvt : G.IsVertexTransitive) (h1 : G.IsOneEnded) (hfree : G.IsKInfMinorFree) :
    G.IsWagnerPlanar := by
  by_contra hnp
  exact hfree (thomassen_hasInfiniteCliqueMinor_of_isOneEnded_not_isWagnerPlanar G hvt h1 hnp)

end Corollaries

end SimpleGraph
