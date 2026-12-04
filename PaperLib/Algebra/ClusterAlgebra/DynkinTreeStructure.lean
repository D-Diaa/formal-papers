module

public import PaperLib.Algebra.ClusterAlgebra.CycleArcReduction
public import PaperLib.Algebra.ClusterAlgebra.FiniteTypeForward
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Tactic.FinCases

/-!
# Dynkin Tree Branch Structure and Sign-Invariant Reduction Helpers

Develops the combinatorial tree-branch decomposition of simply-laced Dynkin trees (`A_n`, `D_n`,
`E_6`, `E_7`, `E_8`), non-cut vertex existence for finite connected graphs, edge-count splitting
under vertex removal, embedding equivariance of matrix mutation words, and the signed wrapper
`cycle_arc_tail_reduce_pm` for `cycle_arc_tail_reduce`.

## Main declarations

* `PaperLib.ClusterAlgebra.matMutWord_submatrix_emb`: matrix mutation words commute with induced
  submatrix restriction along an embedding.
* `PaperLib.ClusterAlgebra.cycle_arc_tail_reduce_pm`: signed version of `cycle_arc_tail_reduce`
  accepting either orientation `σ ∈ {1, -1}` of the chordless cycle.
* `PaperLib.ClusterAlgebra.exists_noncut_vertex`: every finite connected graph with at least two
  vertices admits a non-cut vertex.
* `PaperLib.ClusterAlgebra.edgeCard_eq_induce_add_degree`: edge cardinality decomposes into the
  induced graph on `{x | x ≠ v₀}` plus the degree of `v₀`.
* `PaperLib.ClusterAlgebra.treeBranch`, `PaperLib.ClusterAlgebra.armCard`,
  `PaperLib.ClusterAlgebra.treeBranch_adj_disjoint`, `PaperLib.ClusterAlgebra.extract_path_tail`:
  branch components of a tree behind a directed edge and pure path-tail extraction when all branch
  vertices have degree at most `2`.
* `PaperLib.ClusterAlgebra.simplyLaced_dynkin_tree_structure`: degree bound `≤ 3`, uniqueness of
  a degree-`3` branch vertex, and arm-cardinality constraints for simply-laced Dynkin trees.
-/

public section

namespace PaperLib.ClusterAlgebra

open Matrix

section SignFlipAndNoncut

/-- Matrix mutation words commute with induced submatrix restriction along an embedding. -/
theorem matMutWord_submatrix_emb {K K' : Type*} [DecidableEq K] [DecidableEq K']
    (f : K' ↪ K) (B : Matrix K K ℤ) (w : List K') :
    (matMutWord B (w.map f)).submatrix f f = matMutWord (B.submatrix f f) w := by
  induction w generalizing B with
  | nil => rfl
  | cons k ws ih =>
    simp only [List.map_cons, matMutWord_cons]
    have hstep : (TauCeti.matrixMutation (Function.Embedding.refl K) B (f k)).submatrix f f =
        TauCeti.matrixMutation (Function.Embedding.refl K') (B.submatrix f f) k := by
      ext i j
      simp only [Matrix.submatrix_apply, TauCeti.matrixMutation_apply,
        Function.Embedding.refl_apply, f.injective.eq_iff]
    rw [ih, hstep]

/-- Signed wrapper for `cycle_arc_tail_reduce` accepting either cycle orientation `σ ∈ {1, -1}`. -/
theorem cycle_arc_tail_reduce_pm {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    {L s : ℕ} (hL : 3 ≤ L) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (c : Fin L → K) (hc_inj : Function.Injective c)
    (t : Fin s → K) (ht_inj : Function.Injective t)
    (hdisj : ∀ i : Fin L, ∀ j : Fin s, c i ≠ t j)
    (hcyc : ∀ i : Fin L, B (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = σ)
    (ht0 : ∀ hs : 0 < s, B (c ⟨0, by omega⟩) (t ⟨0, hs⟩) ≠ 0)
    (htstep : ∀ i : Fin s, ∀ hi : i.val + 1 < s, B (t i) (t ⟨i.val + 1, hi⟩) ≠ 0)
    (hc0_adj : ∀ x : K, B (c ⟨0, by omega⟩) x ≠ 0 ↔
      x = c ⟨1, by omega⟩ ∨ x = c ⟨L - 1, by omega⟩ ∨ ∃ hs : 0 < s, x = t ⟨0, hs⟩)
    (hcarc_adj : ∀ i : Fin L, 3 ≤ i.val → ∀ x : K, B (c i) x ≠ 0 ↔
      x = c ⟨i.val - 1, by omega⟩ ∨ x = c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
    (ht_adj : ∀ i : Fin s, ∀ x : K, B (t i) x ≠ 0 ↔
      (if h : 0 < i.val then x = t ⟨i.val - 1, by omega⟩ else x = c ⟨0, by omega⟩) ∨
      ∃ hi : i.val + 1 < s, x = t ⟨i.val + 1, hi⟩) :
    ∃ w : List K,
      let B' := matMutWord B w
      (TauCeti.diagramGraph B').edgeFinset.card + 1 =
        (TauCeti.diagramGraph B).edgeFinset.card ∧
      (∀ x : K, B' (c ⟨1, by omega⟩) x ≠ 0 ↔
        (B (c ⟨1, by omega⟩) x ≠ 0 ∧ x ≠ c ⟨0, by omega⟩ ∧ x ≠ c ⟨2, by omega⟩) ∨
        x = (if h : 3 < L then c ⟨3, h⟩ else c ⟨0, by omega⟩)) ∧
      (((TauCeti.diagramGraph B).induce {x : K | x ≠ c ⟨1, by omega⟩}).IsTree →
        ((TauCeti.diagramGraph B').induce {x : K | x ≠ c ⟨1, by omega⟩}).IsTree) := by
  rcases hσ with rfl | rfl
  · exact cycle_arc_tail_reduce hSkew h1b hL c hc_inj t ht_inj hdisj hcyc ht0 htstep
      hc0_adj hcarc_adj ht_adj
  · have hSkN : (-B)ᵀ = -(-B) := by rw [Matrix.transpose_neg, hSkew]
    have h1bN : IsMutationOneBounded (-B) := isMutationOneBounded_neg h1b
    obtain ⟨w, hcard, hdeg, htree⟩ := cycle_arc_tail_reduce hSkN h1bN hL c hc_inj t ht_inj hdisj
      (fun i ↦ by rw [Matrix.neg_apply, hcyc i]; rfl)
      (fun hs ↦ by simpa using ht0 hs)
      (fun i hi ↦ by simpa using htstep i hi)
      (fun x ↦ by simpa using hc0_adj x)
      (fun i hi x ↦ by simpa using hcarc_adj i hi x)
      (fun i x ↦ by simpa using ht_adj i x)
    have hdg1 : TauCeti.diagramGraph (matMutWord (-B) w) =
        TauCeti.diagramGraph (matMutWord B w) := by
      rw [matMutWord_neg, diagramGraph_neg]
    have hdg2 : TauCeti.diagramGraph (-B) = TauCeti.diagramGraph B := diagramGraph_neg B
    have hedge_congr : ∀ {G₁ G₂ : SimpleGraph K} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
        G₁ = G₂ → G₁.edgeFinset.card = G₂.edgeFinset.card := fun h ↦ by subst h; convert rfl
    refine ⟨w, ?_, ?_, ?_⟩
    · rw [← hedge_congr hdg1, ← hedge_congr hdg2]
      exact hcard
    · intro x; simpa [matMutWord_neg] using hdeg x
    · simp only [hdg1, hdg2] at htree
      exact htree

/-- Every finite connected graph on at least two vertices has a non-cut vertex `v₀` whose removal
leaves a connected induced subgraph. -/
theorem exists_noncut_vertex {K : Type*} [Fintype K]
    {G : SimpleGraph K} (hConn : G.Connected) (hcard : 2 ≤ Fintype.card K) :
    ∃ v₀ : K, (G.induce {x : K | x ≠ v₀}).Connected := by
  classical
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card K)
  have huniv : (Finset.univ : Finset K).Nonempty := ⟨r, Finset.mem_univ r⟩
  obtain ⟨v₀, _, hv₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset K) (fun v ↦ G.dist r v) huniv
  have hv₀_ne_r : v₀ ≠ r := by
    obtain ⟨u, hu⟩ : ∃ u : K, u ≠ r := by
      by_contra h; push Not at h
      have h1 : Fintype.card K ≤ 1 :=
        Fintype.card_le_one_iff.mpr (fun a b ↦ (h a).trans (h b).symm)
      omega
    have hpos : 0 < G.dist r u := by
      rcases Nat.eq_zero_or_pos (G.dist r u) with h0 | hp
      · exfalso
        obtain ⟨p, hp⟩ := hConn.exists_walk_length_eq_dist r u
        rw [h0] at hp
        exact hu (SimpleGraph.Walk.eq_of_length_eq_zero hp).symm
      · exact hp
    have hle := hv₀_max u (Finset.mem_univ u)
    intro heq
    rw [heq, SimpleGraph.dist_self] at hle
    omega
  refine ⟨v₀, ?_⟩
  let r' : {x : K // x ≠ v₀} := ⟨r, hv₀_ne_r.symm⟩
  have hne : Nonempty {x : K // x ≠ v₀} := ⟨r'⟩
  have hreach : ∀ x : {x : K // x ≠ v₀}, (G.induce {v : K | v ≠ v₀}).Reachable r' x := by
    intro x
    obtain ⟨p, hp_len⟩ := hConn.exists_walk_length_eq_dist r x.val
    have hv₀_not : v₀ ∉ p.support := by
      intro hmem
      have hlt : (p.takeUntil v₀ hmem).length < p.length :=
        p.length_takeUntil_lt_length hmem x.2.symm
      have hdist : G.dist r v₀ ≤ (p.takeUntil v₀ hmem).length :=
        SimpleGraph.dist_le (p.takeUntil v₀ hmem)
      have hmax := hv₀_max x.val (Finset.mem_univ x.val)
      omega
    exact ⟨p.induce {v : K | v ≠ v₀} (fun z hz hzv ↦ hv₀_not (hzv ▸ hz))⟩
  exact ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩

/-- Edge cardinality of a finite graph equals the edge cardinality after removing `v₀` plus the
degree of `v₀`. -/
theorem edgeCard_eq_induce_add_degree {K : Type*} [Fintype K] [DecidableEq K]
    (G : SimpleGraph K) [DecidableRel G.Adj] (v₀ : K) :
    G.edgeFinset.card =
      (G.induce {x : K | x ≠ v₀}).edgeFinset.card + G.degree v₀ := by
  classical
  have hpart : G.edgeFinset =
      (G.edgeFinset.filter (fun e ↦ v₀ ∉ e)) ∪ (G.edgeFinset.filter (fun e ↦ v₀ ∈ e)) := by
    ext e
    by_cases h : v₀ ∈ e <;> simp [h]
  have hdisj : Disjoint (G.edgeFinset.filter (fun e ↦ v₀ ∉ e))
      (G.edgeFinset.filter (fun e ↦ v₀ ∈ e)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 ↦ h1 h2)
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  · symm
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]
        revert he
        refine Sym2.ind (fun a b hab ↦ ?_) e
        simpa [SimpleGraph.mem_edgeSet] using hab
      · simp only [Sym2.mem_map, not_exists, not_and]
        intro z _ hz
        exact z.2 hz
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, hv⟩
      rw [SimpleGraph.mem_edgeFinset] at heG
      revert heG hv
      refine Sym2.ind (fun a b hab hv ↦ ?_) e
      simp only [Sym2.mem_iff, not_or] at hv
      refine ⟨s(⟨a, Ne.symm hv.1⟩, ⟨b, Ne.symm hv.2⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact hab
  · symm
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ ↦ s(v₀, u)) ?_ ?_ ?_
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      refine Finset.mem_filter.mpr ⟨?_, by simp⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact hu
    · intro u₁ _ u₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, hv⟩
      rw [SimpleGraph.mem_edgeFinset] at heG
      revert heG hv
      refine Sym2.ind (fun a b hab hv ↦ ?_) e
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact ⟨b, (SimpleGraph.mem_neighborFinset G v₀ b).mpr hab, rfl⟩
      · exact ⟨a, (SimpleGraph.mem_neighborFinset G v₀ a).mpr hab.symm, Sym2.eq_swap⟩

end SignFlipAndNoncut

section TreeBranches

/-- The branch of a graph `T` behind a directed edge `(b, u)`: all vertices `x ≠ b` reachable
from `u` without passing through `b`. -/
def treeBranch {V : Type*} (T : SimpleGraph V) (b u : V) : Set V :=
  {x : V | ∃ hx : x ≠ b, ∃ hu : u ≠ b, (T.induce {v : V | v ≠ b}).Reachable ⟨u, hu⟩ ⟨x, hx⟩}

/-- Cardinality of `treeBranch T b u` in a finite graph. -/
noncomputable def armCard {V : Type*} [Fintype V] (T : SimpleGraph V) (b u : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : V ↦ x ∈ treeBranch T b u)).card

/-- `armCard T b u` equals the cardinality of the filtered finset of `treeBranch T b u`. -/
theorem armCard_eq_card_filter {V : Type*} [Fintype V] (T : SimpleGraph V) (b u : V)
    [DecidablePred (fun x : V ↦ x ∈ treeBranch T b u)] :
    armCard T b u = (Finset.univ.filter (fun x : V ↦ x ∈ treeBranch T b u)).card := by
  unfold armCard; convert rfl

/-- For any edge `T.Adj b u`, `u` lies in `treeBranch T b u`. -/
theorem mem_treeBranch_self {V : Type*} {T : SimpleGraph V} {b u : V} (hbu : T.Adj b u) :
    u ∈ treeBranch T b u :=
  ⟨hbu.ne.symm, hbu.ne.symm, SimpleGraph.Reachable.refl _⟩

/-- The root `b` never lies in `treeBranch T b u`. -/
theorem not_mem_treeBranch_root {V : Type*} {T : SimpleGraph V} (b u : V) :
    b ∉ treeBranch T b u :=
  fun ⟨hb, _, _⟩ ↦ hb rfl

/-- `treeBranch T b u` is closed under edges that avoid `b`. -/
theorem mem_treeBranch_of_adj {V : Type*} {T : SimpleGraph V} {b u x y : V}
    (hx : x ∈ treeBranch T b u) (hxy : T.Adj x y) (hy : y ≠ b) :
    y ∈ treeBranch T b u := by
  rcases hx with ⟨hxne, hune, hreach⟩
  exact ⟨hy, hune, hreach.trans (SimpleGraph.Adj.reachable hxy)⟩

/-- In a tree, branches behind two distinct neighbors `u₁ ≠ u₂` of `b` are disjoint. -/
theorem treeBranch_disjoint {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {b u₁ u₂ : V} (h₁ : T.Adj b u₁) (h₂ : T.Adj b u₂) (hne : u₁ ≠ u₂) :
    ∀ x : V, x ∈ treeBranch T b u₁ → x ∉ treeBranch T b u₂ := by
  classical
  intro x hx₁ hx₂
  rcases hx₁ with ⟨hx, hu₁, hr₁⟩
  rcases hx₂ with ⟨_, hu₂, hr₂⟩
  obtain ⟨w⟩ := hr₁.trans hr₂.symm
  let w' := w.map (SimpleGraph.Embedding.induce {v : V | v ≠ b}).toHom
  let p := w'.toPath
  have hb_not : b ∉ p.1.support := by
    intro hmem
    have hsup := SimpleGraph.Walk.support_toPath_subset_support w' hmem
    dsimp only [w'] at hsup
    rw [SimpleGraph.Walk.support_map] at hsup
    rcases List.mem_map.mp hsup with ⟨z, _, hzb⟩
    exact z.2 hzb
  have hcons_path : (SimpleGraph.Walk.cons h₁ p.1).IsPath :=
    SimpleGraph.Walk.IsPath.cons p.2 hb_not
  have h1_path : (SimpleGraph.Walk.cons h₂ SimpleGraph.Walk.nil).IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]
    exact ⟨SimpleGraph.Walk.IsPath.nil, by simp [h₂.ne]⟩
  have hEq : (⟨SimpleGraph.Walk.cons h₁ p.1, hcons_path⟩ : T.Path b u₂) =
      ⟨SimpleGraph.Walk.cons h₂ SimpleGraph.Walk.nil, h1_path⟩ :=
    (SimpleGraph.isAcyclic_iff_subsingleton_path.mp hTree.isAcyclic b u₂).elim _ _
  have hlen := congrArg (fun q : T.Path b u₂ ↦ q.1.length) hEq
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
  have hp0 : p.1.length = 0 := Nat.succ_inj.mp hlen
  exact hne (SimpleGraph.Walk.eq_of_length_eq_zero hp0)

/-- In a tree, opposite branches `treeBranch T a b` and `treeBranch T b a` across an edge
`T.Adj a b` are disjoint. -/
theorem treeBranch_adj_disjoint {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {a b : V} (hab : T.Adj a b) :
    ∀ x : V, x ∈ treeBranch T a b → x ∉ treeBranch T b a := by
  classical
  intro x h1 h2
  rcases h1 with ⟨_, _, ⟨w₂⟩⟩
  rcases h2 with ⟨_, _, ⟨w₁⟩⟩
  let w1' := w₁.map (SimpleGraph.Embedding.induce {v : V | v ≠ b}).toHom
  let w2' := w₂.map (SimpleGraph.Embedding.induce {v : V | v ≠ a}).toHom
  let p1 := w1'.toPath
  have hb_not : b ∉ p1.1.support := by
    intro hmem
    have hsup := SimpleGraph.Walk.support_toPath_subset_support w1' hmem
    dsimp only [w1'] at hsup
    rw [SimpleGraph.Walk.support_map] at hsup
    rcases List.mem_map.mp hsup with ⟨z, _, hzb⟩
    exact z.2 hzb
  let p2 := w2'.toPath
  have ha_not : a ∉ p2.1.support := by
    intro hmem
    have hsup := SimpleGraph.Walk.support_toPath_subset_support w2' hmem
    dsimp only [w2'] at hsup
    rw [SimpleGraph.Walk.support_map] at hsup
    rcases List.mem_map.mp hsup with ⟨z, _, hza⟩
    exact z.2 hza
  have hEq : (⟨SimpleGraph.Walk.cons hab.symm p1.1,
      SimpleGraph.Walk.IsPath.cons p1.2 hb_not⟩ : T.Path b x) = p2 :=
    (SimpleGraph.isAcyclic_iff_subsingleton_path.mp hTree.isAcyclic b x).elim _ _
  have ha_in : a ∈ (SimpleGraph.Walk.cons hab.symm p1.1).support := by simp
  rw [show (SimpleGraph.Walk.cons hab.symm p1.1) = p2.1 from congrArg Subtype.val hEq] at ha_in
  exact ha_not ha_in

/-- In a tree, every vertex `x ≠ b` belongs to `treeBranch T b u` for some neighbor `u` of `b`. -/
theorem exists_neighbor_mem_treeBranch {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {b x : V} (hxb : x ≠ b) :
    ∃ u : V, T.Adj b u ∧ x ∈ treeBranch T b u := by
  obtain ⟨p, hp⟩ := hTree.existsUnique_path b x
  cases p with
  | nil => exact absurd rfl hxb
  | @cons _ u _ hbu q =>
    dsimp only at hp
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    refine ⟨u, hbu, hxb, hbu.ne.symm, ?_⟩
    exact ⟨q.induce {v : V | v ≠ b} (fun z hz hzb ↦ hp.1.2 (hzb ▸ hz))⟩

/-- Stepping from `(prev, curr)` to `(curr, nxt)` (`nxt ≠ prev`) embeds the new branch strictly
inside the old branch (omitting `curr`). -/
theorem treeBranch_sub_strict {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {prev curr nxt : V} (h1 : T.Adj prev curr) (h2 : T.Adj curr nxt) (hne : nxt ≠ prev) :
    ∀ x : V, x ∈ treeBranch T curr nxt → x ∈ treeBranch T prev curr ∧ x ≠ curr := by
  classical
  intro x hx
  rcases hx with ⟨hxne, hnxtne, ⟨w⟩⟩
  have hprev_not : ∀ z ∈ w.support, z.val ≠ prev := by
    intro z hz hzp
    have hz_in : z.val ∈ treeBranch T curr nxt :=
      ⟨z.2, hnxtne, ⟨w.takeUntil z hz⟩⟩
    rw [hzp] at hz_in
    exact treeBranch_disjoint hTree h2 h1.symm hne prev hz_in (mem_treeBranch_self h1.symm)
  let w' := w.map (SimpleGraph.Embedding.induce {v : V | v ≠ curr}).toHom
  have hprev_not' : ∀ y ∈ w'.support, y ≠ prev := by
    intro y hy
    dsimp only [w'] at hy
    rw [SimpleGraph.Walk.support_map] at hy
    rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
    exact hprev_not z hz
  have hpx : x ≠ prev := hprev_not' x (SimpleGraph.Walk.end_mem_support w')
  have hcn : curr ≠ prev := h1.ne.symm
  have hstep : (T.induce {v : V | v ≠ prev}).Adj ⟨curr, hcn⟩ ⟨nxt, hprev_not' nxt
      (SimpleGraph.Walk.start_mem_support w')⟩ := h2
  have hwalk : (T.induce {v : V | v ≠ prev}).Walk ⟨nxt, hprev_not' nxt
      (SimpleGraph.Walk.start_mem_support w')⟩ ⟨x, hpx⟩ :=
    w'.induce {v : V | v ≠ prev} hprev_not'
  exact ⟨⟨hpx, hcn, ⟨SimpleGraph.Walk.cons hstep hwalk⟩⟩, hxne⟩

/-- Graph isomorphisms preserve `treeBranch`. -/
theorem treeBranch_iso_iff {V W : Type*} {T : SimpleGraph V} {G : SimpleGraph W}
    (φ : T ≃g G) (b u x : V) :
    x ∈ treeBranch T b u ↔ φ x ∈ treeBranch G (φ b) (φ u) := by
  constructor
  · rintro ⟨hx, hu, ⟨w⟩⟩
    refine ⟨φ.injective.ne hx, φ.injective.ne hu, ?_⟩
    let f : {v : V // v ≠ b} → {v : W // v ≠ φ b} := fun z ↦ ⟨φ z.val, φ.injective.ne z.2⟩
    let hom : T.induce {v : V | v ≠ b} →g G.induce {v : W | v ≠ φ b} :=
      ⟨f, fun hab ↦ (φ.map_adj_iff).mpr hab⟩
    exact ⟨w.map hom⟩
  · rintro ⟨hx, hu, ⟨w⟩⟩
    refine ⟨fun h ↦ hx (congrArg φ h), fun h ↦ hu (congrArg φ h), ?_⟩
    let f : {v : W // v ≠ φ b} → {v : V // v ≠ b} :=
      fun z ↦ ⟨φ.symm z.val, fun h ↦ z.2 (by have h' := congrArg φ h; simpa using h')⟩
    let hom : G.induce {v : W | v ≠ φ b} →g T.induce {v : V | v ≠ b} :=
      ⟨f, fun hab ↦ (φ.symm.map_adj_iff).mpr hab⟩
    have hw := w.map hom
    have h1 : f ⟨φ u, hu⟩ = ⟨u, fun h ↦ hu (congrArg φ h)⟩ := Subtype.ext (φ.symm_apply_apply u)
    have h2 : f ⟨φ x, hx⟩ = ⟨x, fun h ↦ hx (congrArg φ h)⟩ := Subtype.ext (φ.symm_apply_apply x)
    exact ⟨hw.copy h1 h2⟩

/-- Graph isomorphisms preserve `armCard`. -/
theorem armCard_iso {V W : Type*} [Fintype V] [Fintype W] {T : SimpleGraph V} {G : SimpleGraph W}
    (φ : T ≃g G) (b u : V) :
    armCard T b u = armCard G (φ b) (φ u) := by
  classical
  simp only [armCard]
  refine Finset.card_bij (fun x _ ↦ φ x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, (treeBranch_iso_iff φ b u x).mp hx.2⟩
  · intro x₁ _ x₂ _ h; exact φ.injective h
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨φ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply y⟩
    exact (treeBranch_iso_iff φ b u (φ.symm y)).mpr (by simpa using hy.2)

/-- A leaf neighbor `u` of `b` (`T.degree u = 1`) has `armCard T b u = 1`. -/
theorem armCard_eq_one_of_degree_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {b u : V}
    (hbu : T.Adj b u) (hdeg : T.degree u = 1) :
    armCard T b u = 1 := by
  classical
  have huniq : ∀ y : V, T.Adj u y → y = b := by
    intro y huy
    have hmem_b : b ∈ T.neighborFinset u := (SimpleGraph.mem_neighborFinset T u b).mpr hbu.symm
    have hmem_y : y ∈ T.neighborFinset u := (SimpleGraph.mem_neighborFinset T u y).mpr huy
    have hcard : (T.neighborFinset u).card = 1 := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    rw [hz, Finset.mem_singleton] at hmem_b hmem_y
    exact hmem_y.trans hmem_b.symm
  have hfilt : Finset.univ.filter (fun x : V ↦ x ∈ treeBranch T b u) = {u} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hu, ⟨w⟩⟩
      cases w with
      | nil => rfl
      | @cons _ z _ huz _ =>
        exact absurd (huniq z.val huz) z.2
    · rintro rfl; exact mem_treeBranch_self hbu
  simp only [armCard]
  rw [hfilt, Finset.card_singleton]

/-- In a tree, if `T.Adj prev curr` and every vertex in `treeBranch T prev curr` has `T.degree ≤ 2`,
then `treeBranch T prev curr` is a pure path starting at `curr` followed by a tail `t : Fin s → V`.
-/
theorem extract_path_tail {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hTree : T.IsTree) :
    ∀ (N : ℕ) (prev curr : V),
      T.Adj prev curr →
      armCard T prev curr ≤ N →
      (∀ x : V, x ∈ treeBranch T prev curr → T.degree x ≤ 2) →
      ∃ (s : ℕ) (t : Fin s → V),
        Function.Injective t ∧
        (∀ i : Fin s, t i ∈ treeBranch T prev curr ∧ t i ≠ curr) ∧
        (∀ x : V, x ∈ treeBranch T prev curr ↔ x = curr ∨ x ∈ Set.range t) ∧
        (∀ x : V, T.Adj curr x ↔ x = prev ∨ ∃ hs : 0 < s, x = t ⟨0, hs⟩) ∧
        (∀ i : Fin s, ∀ x : V, T.Adj (t i) x ↔
          (if h : 0 < i.val then x = t ⟨i.val - 1, by omega⟩ else x = curr) ∨
          ∃ hi : i.val + 1 < s, x = t ⟨i.val + 1, hi⟩) ∧
        armCard T prev curr = s + 1 := by
  classical
  intro N
  induction N with
  | zero =>
    intro prev curr hpc hle _
    exfalso
    have hpos : 0 < armCard T prev curr := by
      simp only [armCard]
      exact Finset.card_pos.mpr ⟨curr, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, mem_treeBranch_self hpc⟩⟩
    omega
  | succ N ih =>
    intro prev curr hpc hle hdeg
    have hcurr_deg : T.degree curr ≤ 2 := hdeg curr (mem_treeBranch_self hpc)
    by_cases hnext : ∃ nxt : V, T.Adj curr nxt ∧ nxt ≠ prev
    · obtain ⟨nxt, hcn, hne⟩ := hnext
      have hcurr_adj : ∀ x : V, T.Adj curr x ↔ x = prev ∨ x = nxt := by
        intro x
        refine ⟨fun hcx ↦ ?_, ?_⟩
        · by_contra hnor; push Not at hnor
          have hsub : ({prev, nxt, x} : Finset V) ⊆ T.neighborFinset curr := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [SimpleGraph.mem_neighborFinset]
            rcases hz with rfl | rfl | rfl
            · exact hpc.symm
            · exact hcn
            · exact hcx
          have hcard3 : ({prev, nxt, x} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hnor.2.symm]
            · simp [hne.symm, hnor.1.symm]
          have h3le := Finset.card_le_card hsub
          rw [hcard3, SimpleGraph.card_neighborFinset_eq_degree] at h3le
          omega
        · rintro (rfl | rfl) <;> [exact hpc.symm; exact hcn]
      have hsub_br := treeBranch_sub_strict hTree hpc hcn hne
      have hcard_lt : armCard T curr nxt < armCard T prev curr := by
        simp only [armCard]
        refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
        · rw [Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ _, (hsub_br x hx.2).1⟩
        · have hc_mem : curr ∈ Finset.univ.filter (fun x ↦ x ∈ treeBranch T prev curr) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_treeBranch_self hpc⟩
          have := (Finset.mem_filter.mp (hsub hc_mem)).2
          exact not_mem_treeBranch_root curr nxt this
      have hbr_eq : ∀ x : V, x ∈ treeBranch T prev curr ↔ x = curr ∨ x ∈ treeBranch T curr nxt := by
        intro x
        constructor
        · intro hx
          by_cases hxc : x = curr
          · exact Or.inl hxc
          · right
            obtain ⟨u, hcu, hxu⟩ := exists_neighbor_mem_treeBranch hTree hxc
            rcases (hcurr_adj u).mp hcu with hu_eq | hu_eq
            · rw [hu_eq] at hxu
              exact (treeBranch_adj_disjoint hTree hpc x hx hxu).elim
            · rwa [hu_eq] at hxu
        · rintro (rfl | hx)
          · exact mem_treeBranch_self hpc
          · exact (hsub_br x hx).1
      obtain ⟨s', t', ht'_inj, ht'_in, ht'_cov, ht'_adj0, ht'_adj, hcard'⟩ :=
        ih curr nxt hcn (by omega) (fun x hx ↦ hdeg x (hsub_br x hx).1)
      let t : Fin (s' + 1) → V := fun i ↦
        if h : i.val = 0 then nxt else t' ⟨i.val - 1, by omega⟩
      have htsucc_eq : ∀ j : Fin s', t j.succ = t' j := fun j ↦ by
        simp only [t, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
        congr 1
      refine ⟨s' + 1, t, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        dsimp [t] at hab
        split_ifs at hab with ha hb hb'
        · exact Fin.ext (by omega)
        · exact absurd hab.symm (ht'_in _).2
        · exact absurd hab (ht'_in _).2
        · have := congrArg Fin.val (ht'_inj hab); exact Fin.ext (by dsimp at this; omega)
      · intro i
        dsimp [t]
        split_ifs with hi
        · exact ⟨(hsub_br nxt (mem_treeBranch_self hcn)).1, hcn.ne.symm⟩
        · exact hsub_br _ (ht'_in _).1
      · intro x
        rw [hbr_eq, ht'_cov]
        constructor
        · rintro (rfl | rfl | ⟨j, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨0, by omega⟩, rfl⟩
          · exact Or.inr ⟨j.succ, htsucc_eq j⟩
        · rintro (rfl | ⟨i, rfl⟩)
          · exact Or.inl rfl
          · by_cases hi : i.val = 0
            · exact Or.inr (Or.inl (by simp only [t, hi, ↓reduceDIte]))
            · exact Or.inr (Or.inr ⟨⟨i.val - 1, by omega⟩, by simp only [t, hi, ↓reduceDIte]⟩)
      · intro x
        rw [hcurr_adj]
        exact ⟨fun h ↦ h.imp id (fun hx ↦ ⟨by omega, hx⟩),
          fun h ↦ h.imp id (fun ⟨_, hx⟩ ↦ hx)⟩
      · intro i x
        by_cases hi : i.val = 0
        · have hti : t i = nxt := by simp only [t, hi, ↓reduceDIte]
          rw [hti, dite_eq_right (by omega : ¬(0 < i.val)), ht'_adj0]
          constructor
          · rintro (rfl | ⟨hs', rfl⟩)
            · exact Or.inl rfl
            · refine Or.inr ⟨by omega, ?_⟩
              simp only [t, hi, zero_add, one_ne_zero, ↓reduceDIte]
          · rintro (rfl | ⟨hi', rfl⟩)
            · exact Or.inl rfl
            · refine Or.inr ⟨by omega, ?_⟩
              simp only [t, hi, zero_add, one_ne_zero, ↓reduceDIte]
        · have hti : t i = t' ⟨i.val - 1, by omega⟩ := by simp only [t, hi, ↓reduceDIte]
          rw [hti, dite_eq_left (by omega : 0 < i.val), ht'_adj ⟨i.val - 1, by omega⟩ x]
          have hleft : (if h : 0 < (⟨i.val - 1, by omega⟩ : Fin s').val
              then x = t' ⟨(⟨i.val - 1, by omega⟩ : Fin s').val - 1, by omega⟩
              else x = nxt) ↔ x = t ⟨i.val - 1, by omega⟩ := by
            by_cases h1 : i.val = 1
            · rw [dite_eq_right (by dsimp; omega)]
              simp only [t, h1, Nat.sub_self, ↓reduceDIte]
            · rw [dite_eq_left (by dsimp; omega)]
              have ht_prev : t ⟨i.val - 1, by omega⟩ = t' ⟨i.val - 1 - 1, by omega⟩ := by
                simp only [t, show i.val - 1 ≠ 0 by omega, ↓reduceDIte]
              rw [ht_prev]
          have hright : (∃ hi' : (⟨i.val - 1, by omega⟩ : Fin s').val + 1 < s',
              x = t' ⟨(⟨i.val - 1, by omega⟩ : Fin s').val + 1, hi'⟩) ↔
              ∃ hi' : i.val + 1 < s' + 1, x = t ⟨i.val + 1, hi'⟩ := by
            constructor
            · rintro ⟨hi', rfl⟩
              refine ⟨by dsimp at hi'; omega, ?_⟩
              simp only [t, show i.val + 1 ≠ 0 by omega, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; omega)
            · rintro ⟨hi', rfl⟩
              refine ⟨by dsimp; omega, ?_⟩
              simp only [t, show i.val + 1 ≠ 0 by omega, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; omega)
          exact or_congr hleft hright
      · have hfilt_eq : Finset.univ.filter (fun x ↦ x ∈ treeBranch T prev curr) =
            insert curr (Finset.univ.filter (fun x ↦ x ∈ treeBranch T curr nxt)) := by
          ext x; simp [hbr_eq]
        have hnot_in : curr ∉ Finset.univ.filter (fun x ↦ x ∈ treeBranch T curr nxt) := by
          simp [not_mem_treeBranch_root]
        have hcard_eq : armCard T prev curr = armCard T curr nxt + 1 := by
          simp only [armCard]
          rw [hfilt_eq, Finset.card_insert_of_notMem hnot_in]
        omega
    · push Not at hnext
      have hcurr_adj : ∀ x : V, T.Adj curr x ↔ x = prev := fun x ↦
        ⟨hnext x, fun h ↦ h ▸ hpc.symm⟩
      have hdeg1 : T.degree curr = 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hnf : T.neighborFinset curr = {prev} := by
          ext x; simp [SimpleGraph.mem_neighborFinset, hcurr_adj]
        rw [hnf, Finset.card_singleton]
      have hcard1 : armCard T prev curr = 1 := armCard_eq_one_of_degree_one hpc hdeg1
      have hbr1 : ∀ x : V, x ∈ treeBranch T prev curr ↔ x = curr := fun x ↦ by
        constructor
        · rintro ⟨_, _, ⟨w⟩⟩
          cases w with
          | nil => rfl
          | @cons _ z _ hcz _ => exact absurd ((hcurr_adj z.val).mp hcz) z.2
        · rintro rfl; exact mem_treeBranch_self hpc
      refine ⟨0, Fin.elim0, fun a ↦ Fin.elim0 a, fun i ↦ Fin.elim0 i,
        fun x ↦ by simp [hbr1], fun x ↦ by simp [hcurr_adj], fun i ↦ Fin.elim0 i, hcard1⟩

end TreeBranches

section DynkinTreeStructure

/-- Explicit computable graph for `E_6`, `E_7`, `E_8` in Bourbaki `0`-indexed numbering. -/
private def eGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) ∨
    (i.val = 1 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 1) ∨
    (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) ∨
    (3 ≤ i.val ∧ i.val + 1 = j.val) ∨ (3 ≤ j.val ∧ j.val + 1 = i.val)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h | h | h | h | h | h | h <;> omega⟩

private instance (n : ℕ) : DecidableRel (eGraph n).Adj := fun i j ↦ by
  unfold eGraph; infer_instance

private lemma diagramGraph_E6_eq :
    TauCeti.diagramGraph (CartanMatrix.E 6) = eGraph 6 := by
  ext i j
  rw [TauCeti.diagramGraph_adj]
  fin_cases i <;> fin_cases j <;> decide

private lemma diagramGraph_E7_eq :
    TauCeti.diagramGraph (CartanMatrix.E 7) = eGraph 7 := by
  ext i j
  rw [TauCeti.diagramGraph_adj]
  fin_cases i <;> fin_cases j <;> decide

private lemma diagramGraph_E8_eq :
    TauCeti.diagramGraph (CartanMatrix.E 8) = eGraph 8 := by
  ext i j
  rw [TauCeti.diagramGraph_adj]
  fin_cases i <;> fin_cases j <;> decide

private lemma e_family_tree_structure {n : ℕ} (hn : n = 6 ∨ n = 7 ∨ n = 8) :
    (∀ x : Fin n, (eGraph n).degree x ≤ 3) ∧
    (∀ x y : Fin n, (eGraph n).degree x = 3 → (eGraph n).degree y = 3 → x = y) ∧
    (∀ b u₁ u₂ u₃ : Fin n, (eGraph n).Adj b u₁ → (eGraph n).Adj b u₂ → (eGraph n).Adj b u₃ →
      u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
      let a₁ := armCard (eGraph n) b u₁
      let a₂ := armCard (eGraph n) b u₂
      let a₃ := armCard (eGraph n) b u₃
      a₁ + a₂ + a₃ ≤ 7 ∧
      ((a₁ = 1 ∧ (a₂ = 2 ∨ a₃ = 2)) ∨
       (a₂ = 1 ∧ (a₁ = 2 ∨ a₃ = 2)) ∨
       (a₃ = 1 ∧ (a₁ = 2 ∨ a₂ = 2)))) := by
  let G := eGraph n
  have h3_adj : ∀ u : Fin n, G.Adj ⟨3, by omega⟩ u ↔ u.val = 1 ∨ u.val = 2 ∨ u.val = 4 := by
    intro u; dsimp only [G, eGraph]; constructor <;> intro h <;> omega
  have h2_adj : ∀ u : Fin n, G.Adj ⟨2, by omega⟩ u ↔ u.val = 0 ∨ u.val = 3 := by
    intro u; dsimp only [G, eGraph]; constructor <;> intro h <;> omega
  have h1_adj : ∀ u : Fin n, G.Adj ⟨1, by omega⟩ u ↔ u.val = 3 := by
    intro u; dsimp only [G, eGraph]; constructor <;> intro h <;> omega
  have h0_adj : ∀ u : Fin n, G.Adj ⟨0, by omega⟩ u ↔ u.val = 2 := by
    intro u; dsimp only [G, eGraph]; constructor <;> intro h <;> omega
  have h1_deg : G.degree ⟨1, by omega⟩ = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset ⟨1, by omega⟩ = {⟨3, by omega⟩} := by
      ext u; simp [SimpleGraph.mem_neighborFinset, h1_adj, Fin.ext_iff]
    rw [hnf, Finset.card_singleton]
  have h0_deg : G.degree ⟨0, by omega⟩ = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset ⟨0, by omega⟩ = {⟨2, by omega⟩} := by
      ext u; simp [SimpleGraph.mem_neighborFinset, h0_adj, Fin.ext_iff]
    rw [hnf, Finset.card_singleton]
  have hdeg : ∀ x : Fin n, G.degree x ≤ 3 ∧ (G.degree x = 3 → x.val = 3) := by
    intro x
    by_cases hx3 : x.val = 3
    · have hsub : G.neighborFinset x ⊆ {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩} := by
        intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        have hx' : x = ⟨3, by omega⟩ := Fin.ext hx3
        rw [hx', h3_adj] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        exact hu
      have hle3 : G.degree x ≤ 3 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        calc (G.neighborFinset x).card
            ≤ ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩} : Finset (Fin n)).card :=
              Finset.card_le_card hsub
          _ ≤ ({⟨2, by omega⟩, ⟨4, by omega⟩} : Finset (Fin n)).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ (({⟨4, by omega⟩} : Finset (Fin n)).card + 1) + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by rw [Finset.card_singleton]
      exact ⟨hle3, fun _ ↦ hx3⟩
    · have hle2 : G.degree x ≤ 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        by_cases hx0 : x.val = 0
        · rw [show x = ⟨0, by omega⟩ from Fin.ext hx0, SimpleGraph.card_neighborFinset_eq_degree,
            h0_deg]; omega
        · by_cases hx1 : x.val = 1
          · rw [show x = ⟨1, by omega⟩ from Fin.ext hx1, SimpleGraph.card_neighborFinset_eq_degree,
              h1_deg]; omega
          · by_cases hx2 : x.val = 2
            · have hsub : G.neighborFinset x ⊆ {⟨0, by omega⟩, ⟨3, by omega⟩} := by
                intro u hu
                rw [SimpleGraph.mem_neighborFinset, show x = ⟨2, by omega⟩ from Fin.ext hx2,
                  h2_adj] at hu
                simp [Fin.ext_iff, hu]
              calc (G.neighborFinset x).card
                  ≤ ({⟨0, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n)).card :=
                    Finset.card_le_card hsub
                _ ≤ ({⟨3, by omega⟩} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
                _ = 2 := by rw [Finset.card_singleton]
            · let S1 := Finset.univ.filter (fun y : Fin n ↦ y.val + 1 = x.val)
              let S2 := Finset.univ.filter (fun y : Fin n ↦ x.val + 1 = y.val)
              have hsub : G.neighborFinset x ⊆ S1 ∪ S2 := by
                intro u hu
                rw [SimpleGraph.mem_neighborFinset] at hu
                dsimp only [G, eGraph] at hu
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1, S2]
                omega
              have hc1 : S1.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb ↦ Fin.ext (by
                have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
              have hc2 : S2.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb ↦ Fin.ext (by
                have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
              exact le_trans (Finset.card_le_card hsub)
                (le_trans (Finset.card_union_le _ _) (by omega))
      exact ⟨le_trans hle2 (by omega), fun h3 ↦ by omega⟩
  have hdeg_le : ∀ x : Fin n, G.degree x ≤ 3 := fun x ↦ (hdeg x).1
  have hdeg_uniq : ∀ x y : Fin n, G.degree x = 3 → G.degree y = 3 → x = y := fun x y hx hy ↦
    Fin.ext (((hdeg x).2 hx).trans ((hdeg y).2 hy).symm)
  refine ⟨hdeg_le, hdeg_uniq, fun b u₁ u₂ u₃ h1 h2 h3 h12 h13 h23 ↦ ?_⟩
  have hb_deg3 : G.degree b = 3 := by
    have hle3 := hdeg_le b
    have hsub : ({u₁, u₂, u₃} : Finset (Fin n)) ⊆ G.neighborFinset b := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl <;> assumption
    have hc3 : ({u₁, u₂, u₃} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    have := Finset.card_le_card hsub
    rw [hc3, SimpleGraph.card_neighborFinset_eq_degree] at this
    omega
  have hb3 : b = ⟨3, by omega⟩ := Fin.ext ((hdeg b).2 hb_deg3)
  rw [hb3] at h1 h2 h3 ⊢
  have ha1 : armCard G ⟨3, by omega⟩ ⟨1, by omega⟩ = 1 :=
    armCard_eq_one_of_degree_one ((h3_adj _).mpr (Or.inl rfl)) h1_deg
  have ha2 : armCard G ⟨3, by omega⟩ ⟨2, by omega⟩ = 2 := by
    classical
    have h32 : G.Adj ⟨3, by omega⟩ ⟨2, by omega⟩ := (h3_adj _).mpr (Or.inr (Or.inl rfl))
    have h20 : G.Adj ⟨2, by omega⟩ ⟨0, by omega⟩ := (h2_adj _).mpr (Or.inl rfl)
    have hfilt : Finset.univ.filter (fun x : Fin n ↦ x ∈ treeBranch G ⟨3, by omega⟩ ⟨2, by omega⟩) =
        {⟨2, by omega⟩, ⟨0, by omega⟩} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, _, ⟨w⟩⟩
        have hstay : ∀ {a c : {v : Fin n // v ≠ ⟨3, by omega⟩}},
            (a.val = ⟨2, by omega⟩ ∨ a.val = ⟨0, by omega⟩) →
            (G.induce {v : Fin n | v ≠ ⟨3, by omega⟩}).Walk a c →
            c.val = ⟨2, by omega⟩ ∨ c.val = ⟨0, by omega⟩ := by
          intro a c ha ww
          induction ww with
          | nil => exact ha
          | @cons u v _ huv _ ihw =>
            apply ihw
            rcases ha with hu2 | hu0
            · rcases (h2_adj v.val).mp (hu2 ▸ huv) with hv0 | hv3
              · exact Or.inr (Fin.ext hv0)
              · exact absurd (Fin.ext hv3) v.2
            · exact Or.inl (Fin.ext ((h0_adj v.val).mp (hu0 ▸ huv)))
        exact hstay (Or.inl rfl) w
      · rintro (rfl | rfl)
        · exact mem_treeBranch_self h32
        · exact mem_treeBranch_of_adj (mem_treeBranch_self h32) h20 (by intro h; simp at h)
    have hc2 : ({⟨2, by omega⟩, ⟨0, by omega⟩} : Finset (Fin n)).card = 2 := by
      rw [Finset.card_pair]; intro h; simp [Fin.ext_iff] at h
    simp only [armCard]
    rw [hfilt, hc2]
  have ha4 : armCard G ⟨3, by omega⟩ ⟨4, by omega⟩ ≤ 4 := by
    classical
    have hsub : Finset.univ.filter (fun x : Fin n ↦ x ∈ treeBranch G ⟨3, by omega⟩ ⟨4, by omega⟩) ⊆
        Finset.univ.filter (fun x : Fin n ↦ 4 ≤ x.val) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨_, _, ⟨w⟩⟩
      have hstay : ∀ {a c : {v : Fin n // v ≠ ⟨3, by omega⟩}}, 4 ≤ a.val.val →
          (G.induce {v : Fin n | v ≠ ⟨3, by omega⟩}).Walk a c → 4 ≤ c.val.val := by
        intro a c ha ww
        induction ww with
        | nil => exact ha
        | @cons u v _ huv _ ihw =>
          apply ihw
          have hv3 : v.val.val ≠ 3 := fun h ↦ v.2 (Fin.ext h)
          have hge : 4 ≤ u.val.val := ha
          change (eGraph n).Adj u.val v.val at huv
          dsimp only [eGraph] at huv
          omega
      exact hstay (by dsimp; omega) w
    have hle_four : (Finset.univ.filter (fun x : Fin n ↦ 4 ≤ x.val)).card ≤ 4 := by
      let f : {x : Fin n // 4 ≤ x.val} → Fin 4 := fun x ↦ ⟨x.val.val - 4, by omega⟩
      have hf : Function.Injective f := fun a b hab ↦ Subtype.ext (Fin.ext (by
        have ha := a.2; have hb := b.2
        have hval := congrArg Fin.val hab; dsimp [f] at hval; omega))
      calc (Finset.univ.filter (fun x : Fin n ↦ 4 ≤ x.val)).card
          = Fintype.card {x : Fin n // 4 ≤ x.val} := (Fintype.card_subtype _).symm
        _ ≤ Fintype.card (Fin 4) := Fintype.card_le_of_injective f hf
        _ = 4 := Fintype.card_fin 4
    simp only [armCard]
    exact le_trans (Finset.card_le_card hsub) hle_four
  have hval : ∀ u : Fin n,
      (u.val = 1 → armCard (eGraph n) ⟨3, by omega⟩ u = 1) ∧
      (u.val = 2 → armCard (eGraph n) ⟨3, by omega⟩ u = 2) ∧
      (u.val = 4 → armCard (eGraph n) ⟨3, by omega⟩ u ≤ 4) := fun u ↦
    ⟨fun h ↦ by
        have heq : u = ⟨1, by omega⟩ := Fin.ext h
        rw [heq]; exact ha1,
     fun h ↦ by
        have heq : u = ⟨2, by omega⟩ := Fin.ext h
        rw [heq]; exact ha2,
     fun h ↦ by
        have heq : u = ⟨4, by omega⟩ := Fin.ext h
        rw [heq]; exact ha4⟩
  have h12' : u₁.val ≠ u₂.val := fun h ↦ h12 (Fin.ext h)
  have h13' : u₁.val ≠ u₃.val := fun h ↦ h13 (Fin.ext h)
  have h23' : u₂.val ≠ u₃.val := fun h ↦ h23 (Fin.ext h)
  rcases (h3_adj u₁).mp h1 with hu1 | hu1 | hu1 <;>
  rcases (h3_adj u₂).mp h2 with hu2 | hu2 | hu2 <;>
  rcases (h3_adj u₃).mp h3 with hu3 | hu3 | hu3
  all_goals
    first
    | omega
    | ( dsimp only [G]
        have c1 := hval u₁; have c2 := hval u₂; have c3 := hval u₃
        refine ⟨by omega, ?_⟩
        first
        | exact Or.inl ⟨c1.1 hu1, Or.inl (c2.2.1 hu2)⟩
        | exact Or.inl ⟨c1.1 hu1, Or.inr (c3.2.1 hu3)⟩
        | exact Or.inr (Or.inl ⟨c2.1 hu2, Or.inl (c1.2.1 hu1)⟩)
        | exact Or.inr (Or.inl ⟨c2.1 hu2, Or.inr (c3.2.1 hu3)⟩)
        | exact Or.inr (Or.inr ⟨c3.1 hu3, Or.inl (c1.2.1 hu1)⟩)
        | exact Or.inr (Or.inr ⟨c3.1 hu3, Or.inr (c2.2.1 hu2)⟩) )

private lemma dynkin_structure_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} [DecidableRel T.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]
    (φ : T ≃g G)
    (hG : (∀ x : W, G.degree x ≤ 3) ∧
      (∀ x y : W, G.degree x = 3 → G.degree y = 3 → x = y) ∧
      (∀ b u₁ u₂ u₃ : W, G.Adj b u₁ → G.Adj b u₂ → G.Adj b u₃ →
        u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
        let a₁ := armCard G b u₁
        let a₂ := armCard G b u₂
        let a₃ := armCard G b u₃
        ((a₁ = 1 ∧ a₂ = 1) ∨ (a₁ = 1 ∧ a₃ = 1) ∨ (a₂ = 1 ∧ a₃ = 1)) ∨
        (a₁ + a₂ + a₃ ≤ 7 ∧
          ((a₁ = 1 ∧ (a₂ = 2 ∨ a₃ = 2)) ∨
           (a₂ = 1 ∧ (a₁ = 2 ∨ a₃ = 2)) ∨
           (a₃ = 1 ∧ (a₁ = 2 ∨ a₂ = 2)))))) :
    (∀ x : V, T.degree x ≤ 3) ∧
    (∀ x y : V, T.degree x = 3 → T.degree y = 3 → x = y) ∧
    (∀ b u₁ u₂ u₃ : V, T.Adj b u₁ → T.Adj b u₂ → T.Adj b u₃ →
      u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
      let a₁ := armCard T b u₁
      let a₂ := armCard T b u₂
      let a₃ := armCard T b u₃
      ((a₁ = 1 ∧ a₂ = 1) ∨ (a₁ = 1 ∧ a₃ = 1) ∨ (a₂ = 1 ∧ a₃ = 1)) ∨
      (a₁ + a₂ + a₃ ≤ 7 ∧
        ((a₁ = 1 ∧ (a₂ = 2 ∨ a₃ = 2)) ∨
         (a₂ = 1 ∧ (a₁ = 2 ∨ a₃ = 2)) ∨
         (a₃ = 1 ∧ (a₁ = 2 ∨ a₂ = 2))))) := by
  have hdeg_iso : ∀ x : V, T.degree x = G.degree (φ x) := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ ↦ φ y) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact (φ.map_adj_iff).mpr hy
    · intro y₁ _ y₂ _ h; exact φ.injective h
    · intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      refine ⟨φ.symm z, (SimpleGraph.mem_neighborFinset T x (φ.symm z)).mpr ?_,
        φ.apply_symm_apply z⟩
      exact (φ.map_adj_iff).mp (by simpa using hz)
  refine ⟨fun x ↦ by rw [hdeg_iso]; exact hG.1 (φ x),
    fun x y hx hy ↦ φ.injective (hG.2.1 (φ x) (φ y) (by rwa [← hdeg_iso]) (by rwa [← hdeg_iso])),
    fun b u₁ u₂ u₃ h1 h2 h3 h12 h13 h23 ↦ ?_⟩
  simpa only [armCard_iso φ] using hG.2.2 (φ b) (φ u₁) (φ u₂) (φ u₃)
    ((φ.map_adj_iff).mpr h1) ((φ.map_adj_iff).mpr h2) ((φ.map_adj_iff).mpr h3)
    (φ.injective.ne h12) (φ.injective.ne h13) (φ.injective.ne h23)

private def aGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private instance (n : ℕ) : DecidableRel (aGraph n).Adj := fun i j ↦ by
  unfold aGraph; infer_instance

private def dGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    (i.val + 1 = j.val ∧ j.val ≤ n - 3) ∨
    (j.val + 1 = i.val ∧ i.val ≤ n - 3) ∨
    (i.val = n - 3 ∧ n - 3 < j.val) ∨
    (j.val = n - 3 ∧ n - 3 < i.val)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h | h | h <;> omega⟩

private instance (n : ℕ) : DecidableRel (dGraph n).Adj := fun i j ↦ by
  unfold dGraph; infer_instance

/-- Structural degree and branch-size theorem for any simply-laced Dynkin tree `T`:
1. Every vertex has `T.degree x ≤ 3`.
2. At most one vertex `b` has `T.degree b = 3`.
3. If `b` has three distinct neighbors `u₁, u₂, u₃`, their arm cardinalities `(a₁, a₂, a₃)`
   satisfy either the `D_n` condition (at least two arms have size `1`) or the `E_6`/`E_7`/`E_8`
   condition (`a₁ + a₂ + a₃ ≤ 7` with one arm of size `1` and another of size `2`). -/
theorem simplyLaced_dynkin_tree_structure {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    {t : TauCeti.DynkinType} (ht : t.Valid) (hsl : t.IsSimplyLaced)
    (φ : T ≃g TauCeti.diagramGraph t.cartanMatrix) :
    (∀ x : V, T.degree x ≤ 3) ∧
    (∀ x y : V, T.degree x = 3 → T.degree y = 3 → x = y) ∧
    (∀ b u₁ u₂ u₃ : V, T.Adj b u₁ → T.Adj b u₂ → T.Adj b u₃ →
      u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
      let a₁ := armCard T b u₁
      let a₂ := armCard T b u₂
      let a₃ := armCard T b u₃
      ((a₁ = 1 ∧ a₂ = 1) ∨ (a₁ = 1 ∧ a₃ = 1) ∨ (a₂ = 1 ∧ a₃ = 1)) ∨
      (a₁ + a₂ + a₃ ≤ 7 ∧
        ((a₁ = 1 ∧ (a₂ = 2 ∨ a₃ = 2)) ∨
         (a₂ = 1 ∧ (a₁ = 2 ∨ a₃ = 2)) ∨
         (a₃ = 1 ∧ (a₁ = 2 ∨ a₂ = 2))))) := by
  cases t with
  | B n => exact absurd hsl (TauCeti.DynkinType.not_isSimplyLaced_B n)
  | C n => exact absurd hsl (TauCeti.DynkinType.not_isSimplyLaced_C n)
  | F4 => exact absurd hsl TauCeti.DynkinType.not_isSimplyLaced_F4
  | G2 => exact absurd hsl TauCeti.DynkinType.not_isSimplyLaced_G2
  | A n =>
    let ψ : TauCeti.diagramGraph (TauCeti.DynkinType.A n).cartanMatrix ≃g aGraph n :=
      { toEquiv := Equiv.refl (Fin n)
        map_rel_iff' := fun {a b} ↦ (TauCeti.diagramGraph_A_adj (n := n) a b).symm }
    refine dynkin_structure_of_iso (φ.trans ψ) ?_
    have hdeg2 : ∀ x : Fin n, (aGraph n).degree x ≤ 2 := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      let S1 := Finset.univ.filter (fun y : Fin n ↦ y.val + 1 = x.val)
      let S2 := Finset.univ.filter (fun y : Fin n ↦ x.val + 1 = y.val)
      have hsub : (aGraph n).neighborFinset x ⊆ S1 ∪ S2 := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        dsimp only [aGraph] at hy
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1, S2]
        exact hy.symm
      have hc1 : S1.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb ↦ Fin.ext (by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
      have hc2 : S2.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb ↦ Fin.ext (by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
    refine ⟨fun x ↦ le_trans (hdeg2 x) (by omega),
      fun x _ hx ↦ by have := hdeg2 x; omega,
      fun b u₁ u₂ u₃ h1 h2 h3 h12 h13 h23 ↦ ?_⟩
    exfalso
    have hsub : ({u₁, u₂, u₃} : Finset (Fin n)) ⊆ (aGraph n).neighborFinset b := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl | rfl <;> assumption
    have hc3 : ({u₁, u₂, u₃} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    have := Finset.card_le_card hsub
    rw [hc3, SimpleGraph.card_neighborFinset_eq_degree] at this
    have := hdeg2 b; omega
  | D n =>
    have hn : 4 ≤ n := TauCeti.DynkinType.valid_D.mp ht
    let ψ : TauCeti.diagramGraph (TauCeti.DynkinType.D n).cartanMatrix ≃g dGraph n :=
      { toEquiv := Equiv.refl (Fin n)
        map_rel_iff' := fun {a b} ↦
          (TauCeti.diagramGraph_D_adj (n := n) (by omega) a b).symm }
    refine dynkin_structure_of_iso (φ.trans ψ) ?_
    have hdeg_D : ∀ x : Fin n, (dGraph n).degree x ≤ 3 ∧
        ((dGraph n).degree x = 3 → x.val = n - 3) := by
      intro x
      by_cases hxb : x.val = n - 3
      · have hsub : (dGraph n).neighborFinset x ⊆
            {⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
          intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          dsimp only [dGraph] at hy
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          have := y.isLt; omega
        have hle3 : (dGraph n).degree x ≤ 3 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          calc ((dGraph n).neighborFinset x).card
              ≤ ({⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)).card :=
                Finset.card_le_card hsub
            _ ≤ ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ (({⟨n - 1, by omega⟩} : Finset (Fin n)).card + 1) + 1 :=
                Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by rw [Finset.card_singleton]
        exact ⟨hle3, fun _ ↦ hxb⟩
      · have hle2 : (dGraph n).degree x ≤ 2 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          by_cases hlt : x.val < n - 3
          · let S1 := Finset.univ.filter (fun y : Fin n ↦ y.val + 1 = x.val)
            let S2 := Finset.univ.filter (fun y : Fin n ↦ x.val + 1 = y.val)
            have hsub : (dGraph n).neighborFinset x ⊆ S1 ∪ S2 := by
              intro y hy
              rw [SimpleGraph.mem_neighborFinset] at hy
              dsimp only [dGraph] at hy
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1, S2]
              omega
            have hc1 : S1.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb ↦ Fin.ext (by
              have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
            have hc2 : S2.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb ↦ Fin.ext (by
              have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
            exact le_trans (Finset.card_le_card hsub)
              (le_trans (Finset.card_union_le _ _) (by omega))
          · have hsub : (dGraph n).neighborFinset x ⊆ {⟨n - 3, by omega⟩} := by
              intro y hy
              rw [SimpleGraph.mem_neighborFinset] at hy
              dsimp only [dGraph] at hy
              simp only [Finset.mem_singleton, Fin.ext_iff]
              omega
            exact le_trans (Finset.card_le_card hsub) (by simp)
        exact ⟨le_trans hle2 (by omega), fun h3 ↦ by omega⟩
    have hleaf : ∀ u : Fin n, n - 3 < u.val → (dGraph n).degree u = 1 := by
      intro u hu
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnf : (dGraph n).neighborFinset u = {⟨n - 3, by omega⟩} := by
        ext y
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Fin.ext_iff]
        dsimp only [dGraph]
        have := u.isLt; have := y.isLt
        constructor
        · intro h; omega
        · intro h; right; right; right; exact ⟨h, hu⟩
      rw [hnf, Finset.card_singleton]
    refine ⟨fun x ↦ (hdeg_D x).1,
      fun x y hx hy ↦ Fin.ext (((hdeg_D x).2 hx).trans ((hdeg_D y).2 hy).symm),
      fun b u₁ u₂ u₃ h1 h2 h3 h12 h13 h23 ↦ ?_⟩
    have hb_deg3 : (dGraph n).degree b = 3 := by
      have hsub : ({u₁, u₂, u₃} : Finset (Fin n)) ⊆ (dGraph n).neighborFinset b := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl | rfl <;> assumption
      have hc3 : ({u₁, u₂, u₃} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h23]
        · simp [h12, h13]
      have := Finset.card_le_card hsub
      rw [hc3, SimpleGraph.card_neighborFinset_eq_degree] at this
      have := (hdeg_D b).1; omega
    have hb_val : b.val = n - 3 := (hdeg_D b).2 hb_deg3
    have hbu_val : ∀ u : Fin n, (dGraph n).Adj b u →
        u.val = n - 4 ∨ u.val = n - 2 ∨ u.val = n - 1 := fun u hu ↦ by
      dsimp only [dGraph] at hu; have := u.isLt; omega
    have ha_leaf : ∀ u : Fin n, (dGraph n).Adj b u → n - 3 < u.val →
        armCard (dGraph n) b u = 1 :=
      fun u hbu hu ↦ armCard_eq_one_of_degree_one hbu (hleaf u hu)
    left
    have h12' : u₁.val ≠ u₂.val := fun h ↦ h12 (Fin.ext h)
    have h13' : u₁.val ≠ u₃.val := fun h ↦ h13 (Fin.ext h)
    have h23' : u₂.val ≠ u₃.val := fun h ↦ h23 (Fin.ext h)
    rcases hbu_val u₁ h1 with hu1 | hu1 | hu1 <;>
    rcases hbu_val u₂ h2 with hu2 | hu2 | hu2 <;>
    rcases hbu_val u₃ h3 with hu3 | hu3 | hu3
    all_goals
      first
      | omega
      | exact Or.inr (Or.inr ⟨ha_leaf u₂ h2 (by omega), ha_leaf u₃ h3 (by omega)⟩)
      | exact Or.inr (Or.inl ⟨ha_leaf u₁ h1 (by omega), ha_leaf u₃ h3 (by omega)⟩)
      | exact Or.inl ⟨ha_leaf u₁ h1 (by omega), ha_leaf u₂ h2 (by omega)⟩
  | E6 =>
    let ψ : TauCeti.diagramGraph TauCeti.DynkinType.E6.cartanMatrix ≃g eGraph 6 :=
      { toEquiv := Equiv.refl (Fin 6)
        map_rel_iff' := fun {a b} ↦ by
          change (eGraph 6).Adj a b ↔
            (TauCeti.diagramGraph TauCeti.DynkinType.E6.cartanMatrix).Adj a b
          rw [TauCeti.DynkinType.cartanMatrix_E6]
          exact Iff.of_eq
            (congrFun (congrFun (congrArg SimpleGraph.Adj diagramGraph_E6_eq.symm) a) b) }
    have hE := e_family_tree_structure (n := 6) (Or.inl rfl)
    exact dynkin_structure_of_iso (φ.trans ψ)
      ⟨hE.1, hE.2.1, fun b u₁ u₂ u₃ h1 h2 h3 h12 h13 h23 ↦
        Or.inr (hE.2.2 b u₁ u₂ u₃ h1 h2 h3 h12 h13 h23)⟩
  | E7 =>
    let ψ : TauCeti.diagramGraph TauCeti.DynkinType.E7.cartanMatrix ≃g eGraph 7 :=
      { toEquiv := Equiv.refl (Fin 7)
        map_rel_iff' := fun {a b} ↦ by
          change (eGraph 7).Adj a b ↔
            (TauCeti.diagramGraph TauCeti.DynkinType.E7.cartanMatrix).Adj a b
          rw [TauCeti.DynkinType.cartanMatrix_E7]
          exact Iff.of_eq
            (congrFun (congrFun (congrArg SimpleGraph.Adj diagramGraph_E7_eq.symm) a) b) }
    have hE := e_family_tree_structure (n := 7) (Or.inr (Or.inl rfl))
    exact dynkin_structure_of_iso (φ.trans ψ)
      ⟨hE.1, hE.2.1, fun b u₁ u₂ u₃ h1 h2 h3 h12 h13 h23 ↦
        Or.inr (hE.2.2 b u₁ u₂ u₃ h1 h2 h3 h12 h13 h23)⟩
  | E8 =>
    let ψ : TauCeti.diagramGraph TauCeti.DynkinType.E8.cartanMatrix ≃g eGraph 8 :=
      { toEquiv := Equiv.refl (Fin 8)
        map_rel_iff' := fun {a b} ↦ by
          change (eGraph 8).Adj a b ↔
            (TauCeti.diagramGraph TauCeti.DynkinType.E8.cartanMatrix).Adj a b
          rw [TauCeti.DynkinType.cartanMatrix_E8]
          exact Iff.of_eq
            (congrFun (congrFun (congrArg SimpleGraph.Adj diagramGraph_E8_eq.symm) a) b) }
    have hE := e_family_tree_structure (n := 8) (Or.inr (Or.inr rfl))
    exact dynkin_structure_of_iso (φ.trans ψ)
      ⟨hE.1, hE.2.1, fun b u₁ u₂ u₃ h1 h2 h3 h12 h13 h23 ↦
        Or.inr (hE.2.2 b u₁ u₂ u₃ h1 h2 h3 h12 h13 h23)⟩

end DynkinTreeStructure

end PaperLib.ClusterAlgebra
