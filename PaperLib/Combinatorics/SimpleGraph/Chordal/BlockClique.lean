module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import Mathlib.Combinatorics.SimpleGraph.Ends.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Block-Clique Graphs, Forbidden Induced Diamonds, and Leaf-Clique Decompositions

This module develops the structural graph theory of block-clique simple graphs in terms of
biconnected blocks, chordality, forbidden induced diamonds, and leaf-clique decompositions under
standard Lean axioms:

1. **Block-clique graphs and the chordal leaf-clique / diamond dichotomy**:
   `SimpleGraph.IsBlockClique` (requiring every biconnected block `G.IsBlock B` to be a clique in
   `G`), the induced-diamond embedding characterization
   `SimpleGraph.nonempty_diamondGraph_embedding_iff`, and the dichotomy
   `SimpleGraph.IsChordal.exists_leaf_clique_or_diamond` showing that every nonempty finite chordal
   graph is either complete, disconnected, admits a cut vertex separating a clique component, or
   contains an induced four-vertex diamond.
2. **Chordal / diamond-free characterization, hereditary closure, and leaf-clique decomposition**:
   `SimpleGraph.isBlockClique_iff_isChordal_and_diamondFree` for finite simple graphs, induced
   subgraph closure `SimpleGraph.IsBlockClique.induce`, forbidden induced cycle / diamond
   extractions (`SimpleGraph.not_isBlockClique_iff`,
   `SimpleGraph.exists_cycleGraph_or_diamondGraph_of_not_isBlockClique`,
   `SimpleGraph.exists_isChordless_cycle_or_diamond_of_not_isBlockClique`), and the leaf-clique
   decomposition `SimpleGraph.IsBlockClique.exists_leaf_clique`.
3. **Concrete block-clique families and chordal separation witness**:
   complete graphs (`SimpleGraph.isBlockClique_top`), forests and path graphs
   (`SimpleGraph.IsAcyclic.isBlockClique`, `SimpleGraph.isBlockClique_pathGraph`), and the
   chordal non-block-clique diamond graph (`SimpleGraph.not_isBlockClique_diamondGraph`).

## Main declarations

- `SimpleGraph.IsBlockClique`, `SimpleGraph.isBlockClique_def`,
  `SimpleGraph.isBlockClique_iff_forall_isBlock`.
- `SimpleGraph.nonempty_diamondGraph_embedding_iff`,
  `SimpleGraph.IsChordal.exists_leaf_clique_or_diamond`,
  `SimpleGraph.isBlockClique_iff_isChordal_and_diamondFree`.
- `SimpleGraph.IsBlockClique.induce`, `SimpleGraph.not_isBlockClique_iff`,
  `SimpleGraph.exists_cycleGraph_or_diamondGraph_of_not_isBlockClique`,
  `SimpleGraph.exists_isChordless_cycle_or_diamond_of_not_isBlockClique`,
  `SimpleGraph.IsBlockClique.exists_leaf_clique`.
- `SimpleGraph.isBlockClique_top`, `SimpleGraph.IsAcyclic.isBlockClique`,
  `SimpleGraph.isBlockClique_pathGraph`, `SimpleGraph.not_isBlockClique_diamondGraph`.

## Formalization notes

None.
-/

public section

namespace SimpleGraph

/-! ### Block-clique graphs, chordal / diamond-free characterization, and leaf cliques -/

/-- A simple graph `G` is *block-clique* (`IsBlockClique`) if every block of `G` (every maximal
connected induced subgraph without cut vertices) is a clique in `G`. -/
def IsBlockClique {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ B : Set V, G.IsBlock B → G.IsClique B

/-- Definitional expansion of `SimpleGraph.IsBlockClique`. -/
theorem isBlockClique_def {V : Type*} (G : SimpleGraph V) :
    G.IsBlockClique = ∀ B : Set V, G.IsBlock B → G.IsClique B :=
  propext .rfl

/-- Logical characterization of `SimpleGraph.IsBlockClique` in terms of `SimpleGraph.IsBlock`. -/
@[simp, grind =] theorem isBlockClique_iff_forall_isBlock {V : Type*} (G : SimpleGraph V) :
    G.IsBlockClique ↔ ∀ B : Set V, G.IsBlock B → G.IsClique B := .rfl

/-- Existence of a four-vertex induced diamond in `G` is equivalent to
`Nonempty (diamondGraph ↪g G)`. -/
theorem nonempty_diamondGraph_embedding_iff {V : Type*} (G : SimpleGraph V) :
    Nonempty (diamondGraph ↪g G) ↔
      ∃ a b c d : V,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ ¬ G.Adj c d := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd,
      eab, eac, ead, ebc, ebd, ecd⟩ ↦ ?_⟩
  · refine ⟨f 1, f 2, f 0, f 3,
      f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide),
      f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide),
      f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
      f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
      fun hadj ↦ not_adj_diamondGraph_zero_three (f.map_adj_iff.mp hadj)⟩
  · let f : Fin 4 → V := ![c, a, b, d]
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
        first | rfl | exact False.elim (by tauto)
    refine ⟨⟨⟨f, hinj⟩, fun {i j} ↦ ?_⟩⟩
    fin_cases i <;> fin_cases j <;>
      simp only [f, Function.Embedding.coeFn_mk, diamondGraph_adj, ne_eq, not_true_eq_false]
    all_goals
      first
      | exact iff_of_true eab (by decide)
      | exact iff_of_true eab.symm (by decide)
      | exact iff_of_true eac (by decide)
      | exact iff_of_true eac.symm (by decide)
      | exact iff_of_true ead (by decide)
      | exact iff_of_true ead.symm (by decide)
      | exact iff_of_true ebc (by decide)
      | exact iff_of_true ebc.symm (by decide)
      | exact iff_of_true ebd (by decide)
      | exact iff_of_true ebd.symm (by decide)
      | exact iff_of_false ecd (by decide)
      | exact iff_of_false (fun h ↦ ecd h.symm) (by decide)
      | exact iff_of_false (G.loopless.irrefl _) (by decide)

private lemma support_drop_sublist {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (k : ℕ), List.Sublist (p.drop k).support p.support
  | _, _, _, 0 => by simp
  | _, _, .nil, _ + 1 => List.Sublist.refl _
  | _, _, .cons _ q, k + 1 => List.Sublist.cons _ (support_drop_sublist q k)

private lemma support_take_append_drop_sublist {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {ix iy : ℕ}, ix < iy → iy ≤ p.length →
      List.Sublist ((p.take ix).support ++ (p.drop iy).support) p.support
  | _, _, .nil, _, _, _, h2 => by simp at h2; omega
  | u, _, .cons _ q, 0, iy + 1, _, _ =>
    List.Sublist.cons_cons u (support_drop_sublist q iy)
  | u, _, .cons _ q, ix + 1, iy + 1, _, h2 =>
    List.Sublist.cons_cons u
      (support_take_append_drop_sublist q (by omega) (Nat.le_of_succ_le_succ h2))

private lemma exists_adj_mem_sep_component {V : Type*} {G : SimpleGraph V} {u v x : V}
    {S : Set V} (hS : G.IsMinVertexSep u v S) (hx : x ∈ S) :
    ∃ y ∉ S, G.Adj y x ∧ ∃ r : G.Walk u y, ∀ w ∈ r.support, w ∉ S := by
  classical
  rw [isMinVertexSep_iff] at hS
  have hS1 := isVertexSep_iff.mp hS.1
  have hwalk : ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S \ {x} := by
    by_contra! hall
    exact ((Set.mem_sdiff x).mp (hS.2 Set.sdiff_subset
      (isVertexSep_iff.mpr ⟨fun h ↦ hS1.1 h.1, fun h ↦ hS1.2.1 h.1, hall⟩) ▸ hx)).2 rfl
  obtain ⟨p₀, hp₀⟩ := hwalk
  let p := p₀.bypass
  have hp_supp : ∀ w ∈ p.support, w ∉ S \ {x} :=
    fun w hw ↦ hp₀ w (p₀.support_bypass_subset_support hw)
  obtain ⟨x', hx', hx'S⟩ := hS1.2.2 p
  have hx'eq : x' = x := by by_contra hne; exact hp_supp x' hx' ⟨hx'S, hne⟩
  subst x'
  let q := p.takeUntil x hx'
  have hq_not_nil : ¬ q.Nil := Walk.not_nil_of_ne fun h ↦ hS1.1 (h ▸ hx)
  have hlen_pos : 0 < q.length := Walk.not_nil_iff_lt_length.mp hq_not_nil
  have hy_ne : q.penultimate ≠ x := by
    change (p.takeUntil x hx').getVert (q.length - 1) ≠ x
    rw [p.getVert_takeUntil hx' (Nat.sub_le _ _)]
    exact p.getVert_lt_length_takeUntil_ne hx' (Nat.sub_lt hlen_pos Nat.one_pos)
  have hyS : q.penultimate ∉ S := fun hyS ↦ hp_supp q.penultimate
    (p.support_takeUntil_subset_support hx' (q.getVert_mem_support (q.length - 1))) ⟨hyS, hy_ne⟩
  refine ⟨q.penultimate, hyS, q.adj_penultimate hq_not_nil, q.take (q.length - 1), fun w hw ↦ ?_⟩
  obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  have hi_le' : i ≤ q.length - 1 := by rw [Walk.take_length] at hi_le; omega
  have hi_lt : i < q.length := by omega
  have hi_eq' : (p.takeUntil x hx').getVert i = w := by
    rw [q.take_getVert (q.length - 1) i, min_eq_right hi_le'] at hi_eq; exact hi_eq
  have hw_ne : w ≠ x := by
    rw [← hi_eq', p.getVert_takeUntil hx' hi_lt.le]
    exact p.getVert_lt_length_takeUntil_ne hx' hi_lt
  exact fun hwS ↦ hp_supp w
    (p.support_takeUntil_subset_support hx' (hi_eq' ▸ q.getVert_mem_support i)) ⟨hwS, hw_ne⟩

private lemma exists_common_neighbor_in_sep_component {V : Type*} {G : SimpleGraph V}
    (hG : G.IsChordal) {u v a b : V} {S : Set V} (hS : G.IsMinVertexSep u v S)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hadj : G.Adj a b) :
    ∃ c ∉ S, G.Adj a c ∧ G.Adj b c ∧ ∃ r : G.Walk u c, ∀ w ∈ r.support, w ∉ S := by
  classical
  let Cu : Set V := {z | z ∉ S ∧ ∃ r : G.Walk u z, ∀ w ∈ r.support, w ∉ S}
  obtain ⟨a₁, ha₁S, ha₁_adj, ra, hra⟩ := exists_adj_mem_sep_component hS ha
  obtain ⟨b₁, hb₁S, hb₁_adj, rb, hrb⟩ := exists_adj_mem_sep_component hS hb
  let q₀ : G.Walk a b := (Walk.cons ha₁_adj.symm (ra.reverse.append rb)).concat hb₁_adj
  have hq₀_supp : ∀ w ∈ q₀.support, w = a ∨ w = b ∨ w ∈ Cu := by
    intro w hw
    dsimp only [q₀] at hw
    rw [Walk.concat_eq_append _ hb₁_adj, Walk.mem_support_append_iff, Walk.support_cons,
      List.mem_cons, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
      Walk.support_cons, Walk.support_nil] at hw
    rcases hw with (rfl | hwa | hwb) | hw_end
    · exact .inl rfl
    · exact .inr (.inr ⟨fun hwS ↦ hra w hwa hwS, ra.takeUntil w hwa,
        fun z hz ↦ hra z (ra.support_takeUntil_subset_support hwa hz)⟩)
    · exact .inr (.inr ⟨fun hwS ↦ hrb w hwb hwS, rb.takeUntil w hwb,
        fun z hz ↦ hrb z (rb.support_takeUntil_subset_support hwb hz)⟩)
    · simp only [List.mem_cons] at hw_end
      rcases hw_end with rfl | rfl | hnil
      · exact .inr (.inr ⟨hb₁S, rb, hrb⟩)
      · exact .inr (.inl rfl)
      · exact False.elim (List.not_mem_nil hnil)
  let q := q₀.bypass
  have hsab_notMem : s(a, b) ∉ q₀.edges := by
    intro hmem
    dsimp only [q₀] at hmem
    rw [Walk.concat_eq_append _ hb₁_adj, Walk.edges_append, List.mem_append, Walk.edges_cons,
      List.mem_cons, Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse,
      Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at hmem
    rcases hmem with (h1 | h2 | h3) | h4
    · rcases Sym2.eq_iff.mp h1 with ⟨_, h⟩ | ⟨_, h⟩
      · exact ha₁S (h ▸ hb)
      · exact hab h.symm
    · obtain ⟨k, _, heq⟩ := ra.mk_mem_edges_iff_exists.mp h2
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact hra _ (ra.getVert_mem_support k) (h.symm ▸ ha)
      · exact hra _ (ra.getVert_mem_support k) (h.symm ▸ hb)
    · obtain ⟨k, _, heq⟩ := rb.mk_mem_edges_iff_exists.mp h3
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact hrb _ (rb.getVert_mem_support k) (h.symm ▸ ha)
      · exact hrb _ (rb.getVert_mem_support k) (h.symm ▸ hb)
    · rcases Sym2.eq_iff.mp h4 with ⟨h, _⟩ | ⟨h, _⟩
      · exact hb₁S (h ▸ ha)
      · exact hab h
  have hq_len2 : 2 ≤ q.length := by
    have aux : ∀ {u v : V} (w : G.Walk u v), u ≠ v → s(u, v) ∉ w.edges → 2 ≤ w.length := by
      rintro u v (_ | ⟨h1, _ | ⟨h2, w2⟩⟩) huv hedge
      · exact False.elim (huv rfl)
      · exact False.elim (hedge (by simp))
      · simp
    exact aux q hab fun h ↦ hsab_notMem (q₀.edges_bypass_subset_edges h)
  let P : ℕ → Prop := fun n ↦
    ∃ p : G.Walk a b, p.IsPath ∧ 2 ≤ p.length ∧ p.length = n ∧
      ∀ w ∈ p.support, w = a ∨ w = b ∨ w ∈ Cu
  have hP0 : ∃ n, P n :=
    ⟨q.length, q, q₀.bypass_isPath, hq_len2, rfl,
      fun w hw ↦ hq₀_supp w (q₀.support_bypass_subset_support hw)⟩
  obtain ⟨p, hp_path, hp_len2, hp_len, hp_supp⟩ := Nat.find_spec hP0
  have hp_min : ∀ r : G.Walk a b,
      r.IsPath → 2 ≤ r.length → (∀ w ∈ r.support, w = a ∨ w = b ∨ w ∈ Cu) →
        p.length ≤ r.length :=
    fun r hr1 hr2 hr3 ↦ hp_len ▸ Nat.find_min' hP0 ⟨r, hr1, hr2, rfl, hr3⟩
  have hp_len_eq : p.length = 2 := by
    by_contra hne2
    have hp_len3 : 3 ≤ p.length := by omega
    let cyc : G.Walk b b := Walk.cons hadj.symm p
    have hsab_p : s(a, b) ∉ p.edges := by
      intro hmem
      obtain ⟨k, _, heq⟩ := p.mk_mem_edges_iff_exists.mp hmem
      rcases Sym2.eq_iff.mp heq with ⟨hka, hkb⟩ | ⟨hkb, _⟩
      · have hk0 : k = 0 :=
          hp_path.getVert_injOn (by simp; omega) (by simp) (hka.trans p.getVert_zero.symm)
        have hkl : k + 1 = p.length :=
          hp_path.getVert_injOn (by simp; omega) (by simp) (hkb.trans p.getVert_length.symm)
        omega
      · have hkl : k = p.length :=
          hp_path.getVert_injOn (by simp; omega) (by simp) (hkb.trans p.getVert_length.symm)
        omega
    have hcyc_cycle : cyc.IsCycle :=
      (Walk.cons_isCycle_iff p hadj.symm).mpr ⟨hp_path, by simpa [Sym2.eq_swap] using hsab_p⟩
    refine (isChordal_iff.mp hG) hcyc_cycle (by simp [cyc]; omega)
      (Walk.isChordless_iff_forall_mem_edges.mpr fun x y hx hy hxy ↦ ?_)
    by_contra hnotMem
    have hx' : x ∈ p.support := (List.mem_cons.mp hx).elim (fun h ↦ h ▸ p.end_mem_support) id
    have hy' : y ∈ p.support := (List.mem_cons.mp hy).elim (fun h ↦ h ▸ p.end_mem_support) id
    obtain ⟨ix, hix_eq, hix_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx'
    obtain ⟨iy, hiy_eq, hiy_le⟩ := Walk.mem_support_iff_exists_getVert.mp hy'
    wlog hle : ix ≤ iy generalizing x y ix iy
    · rw [Sym2.eq_swap] at hnotMem
      exact @this y x hy hx hxy.symm hnotMem hy' hx' iy hiy_eq hiy_le ix hix_eq hix_le (by omega)
    have hix_iy_lt : ix + 1 < iy := by
      rcases eq_or_lt_of_le hle with rfl | _
      · exact False.elim (hxy.ne (hix_eq.symm.trans hiy_eq))
      · by_cases heq : ix + 1 = iy
        · exact False.elim (hnotMem (List.mem_cons_of_mem _
            (hix_eq ▸ hiy_eq ▸ heq ▸ p.mk_mem_edges_iff_exists.mpr ⟨ix, by omega, rfl⟩)))
        · omega
    have hnot_ends : ¬ (ix = 0 ∧ iy = p.length) := by
      rintro ⟨rfl, rfl⟩
      have hx_eq : x = a := hix_eq.symm.trans p.getVert_zero
      have hy_eq : y = b := hiy_eq.symm.trans p.getVert_length
      exact hnotMem (List.mem_cons.mpr (.inl (by simp [hx_eq, hy_eq, Sym2.eq_swap])))
    let p' : G.Walk a b :=
      ((p.take ix).copy rfl hix_eq).append (Walk.cons hxy ((p.drop iy).copy hiy_eq rfl))
    have hp'_supp : ∀ w ∈ p'.support, w = a ∨ w = b ∨ w ∈ Cu := by
      intro w hw
      rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hw
      rcases hw with hw1 | hwx | hw2
      · exact hp_supp w ((p.isSubwalk_take ix).support_subset (by simpa using hw1))
      · exact hwx ▸ hp_supp x hx'
      · exact hp_supp w ((p.isSubwalk_drop iy).support_subset (by simpa using hw2))
    have hp'_sublist : List.Sublist p'.support p.support := by
      have hsupp_eq : p'.support = (p.take ix).support ++ (p.drop iy).support := by
        simp only [p']
        rw [Walk.support_append, Walk.support_copy, Walk.support_cons, Walk.support_copy,
          List.tail_cons]
      rw [hsupp_eq]
      exact support_take_append_drop_sublist p (by omega) hiy_le
    have hp'_path : p'.IsPath := Walk.IsPath.mk' (hp'_sublist.nodup hp_path.support_nodup)
    have hp'_len : p'.length = ix + 1 + (p.length - iy) := by
      simp [p', Walk.length_append, Walk.length_cons, Walk.length_copy, Walk.take_length,
        Walk.drop_length]; omega
    exact absurd (hp_min p' hp'_path (by omega) hp'_supp) (by omega)
  let c := p.getVert 1
  have hc_ne_a : c ≠ a := fun h ↦ by
    have : 1 = 0 := hp_path.getVert_injOn (by simp; omega) (by simp) (h.trans p.getVert_zero.symm)
    omega
  have hc_ne_b : c ≠ b := fun h ↦ by
    have : 1 = p.length :=
      hp_path.getVert_injOn (by simp; omega) (by simp) (h.trans p.getVert_length.symm)
    omega
  have hcCu : c ∈ Cu :=
    ((hp_supp c (p.getVert_mem_support 1)).resolve_left hc_ne_a).resolve_left hc_ne_b
  have hadj_ac : G.Adj a c := by
    simpa only [Walk.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
  have hadj_bc : G.Adj b c := by
    have h2 := p.adj_getVert_succ (i := 1) (by omega)
    have hp2 : p.getVert 2 = b := by rw [← hp_len_eq, p.getVert_length]
    exact (hp2 ▸ h2).symm
  exact ⟨c, hcCu.1, hadj_ac, hadj_bc, hcCu.2⟩

private lemma exists_cutVertex_of_isChordal_of_diamondFree {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) (hdiam : ¬ Nonempty (diamondGraph ↪g G))
    (hconn : G.Connected) (hne_top : G ≠ ⊤) : ∃ v : V, G.IsCutVertex v := by
  obtain ⟨u, v, huv_ne, huv_nadj⟩ := ne_top_iff_exists_not_adj.mp hne_top
  obtain ⟨S, hS⟩ := G.exists_isMinVertexSep_of_ne_of_not_adj huv_ne huv_nadj
  have hScl : G.IsClique S := hG.isClique_of_isMinVertexSep hS
  have hS_sep := (isMinVertexSep_iff.mp hS).1
  have hS_sep_iff := isVertexSep_iff.mp hS_sep
  obtain ⟨p₀⟩ := hconn u v
  obtain ⟨v₀, _, hv₀S⟩ := hS_sep_iff.2.2 p₀
  have hsub : S.Subsingleton := by
    intro a ha b hb
    by_contra hab
    obtain ⟨c, hcS, hac, hbc', rc, hrc⟩ :=
      exists_common_neighbor_in_sep_component hG hS ha hb hab (hScl ha hb hab)
    obtain ⟨d, hdS, had, hbd, rd, hrd⟩ :=
      exists_common_neighbor_in_sep_component hG hS.symm ha hb hab (hScl ha hb hab)
    have hcd_ne : c ≠ d := by
      rintro rfl
      obtain ⟨w, hw, hwS⟩ := hS_sep_iff.2.2 (rc.append rd.reverse)
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
      exact hw.elim (fun h ↦ hrc w h hwS) (fun h ↦ hrd w h hwS)
    have hcd_nadj : ¬ G.Adj c d := by
      intro hcd
      obtain ⟨w, hw, hwS⟩ := hS_sep_iff.2.2 (rc.append (Walk.cons hcd rd.reverse))
      rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons,
        Walk.support_reverse, List.mem_reverse] at hw
      exact hw.elim (fun h ↦ hrc w h hwS) fun h ↦
        h.elim (fun h ↦ hrc w (h ▸ rc.end_mem_support) hwS) (fun h ↦ hrd w h hwS)
    exact hdiam ((nonempty_diamondGraph_embedding_iff G).mpr
      ⟨a, b, c, d, hab, fun h ↦ hcS (h ▸ ha), fun h ↦ hdS (h ▸ ha),
        fun h ↦ hcS (h ▸ hb), fun h ↦ hdS (h ▸ hb), hcd_ne,
        hScl ha hb hab, hac, had, hbc', hbd, hcd_nadj⟩)
  have hSeq : S = {v₀} := Set.eq_singleton_iff_unique_mem.mpr ⟨hv₀S, fun x hx ↦ hsub hx hv₀S⟩
  have hS' : G.IsVertexSep u v {v₀} := hSeq ▸ hS_sep
  have hS'_iff := isVertexSep_iff.mp hS'
  refine ⟨v₀, isCutVertex_iff_exists_forall_walk_mem_support.mpr
    ⟨u, v, hS'_iff.1, hS'_iff.2.1, hconn u v, fun p ↦ ?_⟩⟩
  obtain ⟨w, hw, hwv⟩ := hS'_iff.2.2 p
  exact (Set.mem_singleton_iff.mp hwv) ▸ hw

private lemma isCutVertex_of_componentCompl_ne {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {v : V} (C : G.ComponentCompl ({v} : Set V))
    {w : V} (hwv : w ≠ v) (hwC : w ∉ C) : G.IsCutVertex v := by
  obtain ⟨u, hu, rfl⟩ := C.exists_eq_mk
  have huv : u ≠ v := Set.mem_singleton_iff.not.mp hu
  have hw : w ∉ ({v} : Set V) := Set.mem_singleton_iff.not.mpr hwv
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨u, w, huv, hwv, hconn u w, fun p ↦ ?_⟩
  by_contra hvp
  have hreach : (G.induce ({v}ᶜ : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩ :=
    ⟨p.induce ({v}ᶜ : Set V) fun z hz hzv ↦ hvp ((Set.mem_singleton_iff.mp hzv) ▸ hz)⟩
  exact hwC ⟨hw, (ConnectedComponent.eq.mpr hreach).symm⟩

private lemma connected_induce_componentCompl {V : Type*} {G : SimpleGraph V}
    {K : Set V} (C : G.ComponentCompl K) : (G.induce (C : Set V)).Connected := by
  classical
  obtain ⟨u, hu, rfl⟩ := C.exists_eq_mk
  have : Nonempty ↥(G.componentComplMk hu : Set V) := ⟨⟨u, G.componentComplMk_mem hu⟩⟩
  refine Connected.mk (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_)
  obtain ⟨_, hx_eq⟩ := hx
  obtain ⟨_, hy_eq⟩ := hy
  obtain ⟨p⟩ := ConnectedComponent.exact (hx_eq.trans hy_eq.symm)
  let q : G.Walk x y := p.map (SimpleGraph.Embedding.induce Kᶜ).toHom
  have hq : ∀ w ∈ q.support, w ∈ (G.componentComplMk hu : Set V) := by
    intro w hw
    rcases List.mem_map.mp (Walk.support_map _ p ▸ hw) with ⟨z, hz, rfl⟩
    have hmk : (G.induce Kᶜ).connectedComponentMk z =
        (G.induce Kᶜ).connectedComponentMk ⟨u, hu⟩ :=
      ConnectedComponent.eq.mpr ((p.takeUntil z hz).reachable.symm.trans
        (ConnectedComponent.exact hx_eq))
    exact ⟨z.2, hmk⟩
  exact ⟨q.induce (G.componentComplMk hu : Set V) hq⟩

private lemma connected_induce_insert_componentCompl {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {v : V} (C : G.ComponentCompl ({v} : Set V)) :
    (G.induce (insert v (C : Set V))).Connected := by
  obtain ⟨⟨a, k⟩, haC, hk, hadj⟩ :=
    ComponentCompl.exists_adj_boundary_pair hconn.preconnected (Set.singleton_nonempty v) C
  subst hk
  have hCconn := connected_induce_componentCompl C
  let f : G.induce (C : Set V) →g G.induce (insert k (C : Set V)) :=
    { toFun := fun z ↦ ⟨z.1, Set.mem_insert_of_mem k z.2⟩
      map_rel' := fun h ↦ h }
  have hreach_v : ∀ x : ↥(insert k (C : Set V)),
      (G.induce (insert k (C : Set V))).Reachable x ⟨k, Set.mem_insert k _⟩ := by
    rintro ⟨x, rfl | hxC⟩
    · exact Reachable.refl _
    · obtain ⟨p⟩ := hCconn ⟨x, hxC⟩ ⟨a, haC⟩
      exact ⟨(p.map f).concat (show (G.induce (insert k (C : Set V))).Adj
        ⟨a, Set.mem_insert_of_mem k haC⟩ ⟨k, Set.mem_insert k _⟩ from hadj)⟩
  exact Connected.mk fun x y ↦ (hreach_v x).trans (hreach_v y).symm

private lemma walk_mem_sub_componentCompl {V : Type*} {G : SimpleGraph V}
    {v₀ : V} (C : G.ComponentCompl ({v₀} : Set V))
    (hv₀S : v₀ ∈ insert v₀ (C : Set V))
    {v₁ : ↥(insert v₀ (C : Set V))} (hv₁_ne : v₁.1 ≠ v₀)
    (C₁ : (G.induce (insert v₀ (C : Set V))).ComponentCompl ({v₁} : Set _))
    (hv₀_not : ⟨v₀, hv₀S⟩ ∉ C₁)
    {a b : V} (haS : a ∈ insert v₀ (C : Set V)) (haC₁ : (⟨a, haS⟩ : _) ∈ C₁)
    (p : G.Walk a b) (hp : ∀ w ∈ p.support, w ≠ v₁.1) :
    ∃ hbS : b ∈ insert v₀ (C : Set V), (⟨b, hbS⟩ : _) ∈ C₁ := by
  induction p with
  | nil => exact ⟨haS, haC₁⟩
  | @cons x y _ hadj q ih =>
    have hx_ne_v₀ : x ≠ v₀ := fun h ↦
      hv₀_not ((Subtype.ext h : (⟨x, haS⟩ : _) = ⟨v₀, hv₀S⟩) ▸ haC₁)
    have hxC : x ∈ C := haS.resolve_left hx_ne_v₀
    have hy_ne_v₀ : y ≠ v₀ := by
      intro hy_eq
      have hv₀_ne_v₁ : (⟨v₀, hv₀S⟩ : ↥(insert v₀ (C : Set V))) ≠ v₁ :=
        fun h ↦ hv₁_ne (congrArg Subtype.val h).symm
      exact hv₀_not (C₁.mem_of_adj ⟨x, haS⟩ ⟨v₀, hv₀S⟩ haC₁
        (Set.mem_singleton_iff.not.mpr hv₀_ne_v₁) (hy_eq ▸ hadj))
    have hyS : y ∈ insert v₀ (C : Set V) :=
      Set.mem_insert_of_mem v₀ (C.mem_of_adj x y hxC (Set.mem_singleton_iff.not.mpr hy_ne_v₀) hadj)
    have hy_sub_ne : (⟨y, hyS⟩ : ↥(insert v₀ (C : Set V))) ≠ v₁ :=
      fun h ↦ hp y (List.mem_cons_of_mem x (Walk.start_mem_support q)) (congrArg Subtype.val h)
    exact ih hyS (C₁.mem_of_adj ⟨x, haS⟩ ⟨y, hyS⟩ haC₁
      (Set.mem_singleton_iff.not.mpr hy_sub_ne) hadj)
      fun w hw ↦ hp w (List.mem_cons_of_mem x hw)

private lemma exists_cutVertex_clique_compl_avoiding :
    ∀ n : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      Nat.card V = n → G.IsChordal → ¬ Nonempty (diamondGraph ↪g G) →
      G.Connected → G ≠ ⊤ → ∀ r : V,
        ∃ (v : V) (C : G.ComponentCompl ({v} : Set V)),
          G.IsCutVertex v ∧ G.IsClique (insert v (C : Set V)) ∧ r ∉ C := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G hn hch hdiam hconn hne_top r
    classical
    obtain ⟨v₀, hv₀_cut⟩ :=
      exists_cutVertex_of_isChordal_of_diamondFree hch hdiam hconn hne_top
    obtain ⟨u, w, huv₀, hwv₀, _, hall⟩ :=
      isCutVertex_iff_exists_forall_walk_mem_support.mp hv₀_cut
    have hu : u ∉ ({v₀} : Set V) := Set.mem_singleton_iff.not.mpr huv₀
    have hw : w ∉ ({v₀} : Set V) := Set.mem_singleton_iff.not.mpr hwv₀
    let Cu : G.ComponentCompl ({v₀} : Set V) := G.componentComplMk hu
    let Cw : G.ComponentCompl ({v₀} : Set V) := G.componentComplMk hw
    have hCuCw : Cu ≠ Cw := by
      intro heq
      obtain ⟨q⟩ := ConnectedComponent.exact heq
      obtain ⟨w', _, hw'⟩ := List.mem_map.mp
        (Walk.support_map _ q ▸ hall (q.map (SimpleGraph.Embedding.induce ({v₀}ᶜ : Set V)).toHom))
      exact w'.2 (Set.mem_singleton_iff.mpr hw')
    have hdisj : Disjoint (Cu : Set V) (Cw : Set V) := ComponentCompl.pairwise_disjoint hCuCw
    obtain ⟨C, z₀, hz₀_notMem, hrC⟩ :
        ∃ (C : G.ComponentCompl ({v₀} : Set V)) (z₀ : V),
          z₀ ∉ insert v₀ (C : Set V) ∧ r ∉ C := by
      by_cases hrCu : r ∈ Cu
      · refine ⟨Cw, u, ?_, Set.disjoint_left.mp hdisj hrCu⟩
        rintro (rfl | huCw)
        · exact huv₀ rfl
        · exact Set.disjoint_left.mp hdisj (G.componentComplMk_mem hu) huCw
      · refine ⟨Cu, w, ?_, hrCu⟩
        rintro (rfl | hwCu)
        · exact hwv₀ rfl
        · exact Set.disjoint_left.mp hdisj hwCu (G.componentComplMk_mem hw)
    let S₁ : Set V := insert v₀ (C : Set V)
    have hv₀S₁ : v₀ ∈ S₁ := Set.mem_insert v₀ (C : Set V)
    cases nonempty_fintype S₁
    cases nonempty_fintype V
    have hcard₁ : Nat.card S₁ < n := by
      rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : S₁ → V)
        Subtype.coe_injective (by rwa [Subtype.range_coe])
    have hG₁_conn : (G.induce S₁).Connected := connected_induce_insert_componentCompl hconn C
    have hdiam₁ : ¬ Nonempty (diamondGraph ↪g G.induce S₁) :=
      fun ⟨f⟩ ↦ hdiam ⟨(SimpleGraph.Embedding.induce S₁).comp f⟩
    by_cases hG₁_top : G.induce S₁ = ⊤
    · refine ⟨v₀, C, hv₀_cut, fun x hx y hy hxy ↦ ?_, hrC⟩
      have hadj : (G.induce S₁).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
        rw [hG₁_top, top_adj]; exact fun h ↦ hxy (congrArg Subtype.val h)
      exact hadj
    · obtain ⟨v₁, C₁, hv₁_cut, hC₁_clique, hv₀_not_C₁⟩ :=
        ih (Nat.card S₁) hcard₁ (G.induce S₁) rfl (hch.induce S₁) hdiam₁
          hG₁_conn hG₁_top ⟨v₀, hv₀S₁⟩
      have hv₁_ne_v₀ : v₁.1 ≠ v₀ := by
        intro hv₁_eq
        have hv₁_sub : v₁ = ⟨v₀, hv₀S₁⟩ := Subtype.ext hv₁_eq
        obtain ⟨a, b, hav₁, hbv₁, _, hall₁⟩ :=
          isCutVertex_iff_exists_forall_walk_mem_support.mp hv₁_cut
        have haC : a.1 ∈ C := (a.2).resolve_left (fun h ↦ hav₁ (hv₁_sub ▸ Subtype.ext h))
        have hbC : b.1 ∈ C := (b.2).resolve_left (fun h ↦ hbv₁ (hv₁_sub ▸ Subtype.ext h))
        obtain ⟨p⟩ := (connected_induce_componentCompl C) ⟨a.1, haC⟩ ⟨b.1, hbC⟩
        have hv₁_mem := hall₁
          ((p.map ⟨fun z ↦ ⟨z.1, Set.mem_insert_of_mem v₀ z.2⟩, fun h ↦ h⟩).copy rfl rfl)
        rw [Walk.support_copy, Walk.support_map, List.mem_map] at hv₁_mem
        obtain ⟨⟨z, hzS⟩, _, hz_eq⟩ := hv₁_mem
        have hzv₀ : z = v₀ := (congrArg (Subtype.val : S₁ → V) hz_eq).trans hv₁_eq
        exact C.notMem_of_mem hzS (hzv₀ ▸ Set.mem_singleton v₀)
      obtain ⟨⟨x₀, hx₀S⟩, hx₀⟩ := C₁.nonempty
      have hx₀_ne : x₀ ≠ v₁.1 := fun h ↦
        C₁.notMem_of_mem hx₀ (Subtype.ext h : (⟨x₀, hx₀S⟩ : S₁) = v₁)
      have hx₀_not : x₀ ∉ ({v₁.1} : Set V) := Set.mem_singleton_iff.not.mpr hx₀_ne
      let C' : G.ComponentCompl ({v₁.1} : Set V) := G.componentComplMk hx₀_not
      have hC'_eq : (C' : Set V) = Subtype.val '' (C₁ : Set S₁) := by
        ext y
        constructor
        · rintro ⟨_, hy_eq⟩
          obtain ⟨q⟩ := (ConnectedComponent.exact hy_eq).symm
          have hq : ∀ w ∈ (q.map (SimpleGraph.Embedding.induce ({v₁.1}ᶜ : Set V)).toHom).support,
              w ≠ v₁.1 := by
            intro w hw hweq
            obtain ⟨w', _, hw'w⟩ := List.mem_map.mp (Walk.support_map _ q ▸ hw)
            exact w'.2 (Set.mem_singleton_iff.mpr (hw'w.trans hweq))
          obtain ⟨hyS, hyC₁⟩ := walk_mem_sub_componentCompl C hv₀S₁ hv₁_ne_v₀ C₁ hv₀_not_C₁
            hx₀S hx₀ (q.map (SimpleGraph.Embedding.induce ({v₁.1}ᶜ : Set V)).toHom) hq
          exact ⟨⟨y, hyS⟩, hyC₁, rfl⟩
        · rintro ⟨⟨y, hyS⟩, hyC₁, rfl⟩
          have hy_ne_sub : (⟨y, hyS⟩ : S₁) ≠ v₁ :=
            fun h ↦ C₁.notMem_of_mem hyC₁ (h ▸ Set.mem_singleton v₁)
          have hy_ne : y ≠ v₁.1 := fun h ↦ hy_ne_sub (Subtype.ext h)
          have hy_not : y ∉ ({v₁.1} : Set V) := Set.mem_singleton_iff.not.mpr hy_ne
          refine ⟨hy_not, ConnectedComponent.eq.mpr ?_⟩
          obtain ⟨_, hy_eq₁⟩ := ComponentCompl.mem_supp_iff.mp hyC₁
          obtain ⟨_, hx_eq₁⟩ := ComponentCompl.mem_supp_iff.mp hx₀
          obtain ⟨p₁⟩ := ConnectedComponent.exact (hy_eq₁.trans hx_eq₁.symm)
          let f : (G.induce S₁).induce ({v₁}ᶜ : Set S₁) →g G.induce ({v₁.1}ᶜ : Set V) :=
            { toFun := fun z ↦ ⟨z.1.1, fun h ↦ z.2 (Subtype.ext (Set.mem_singleton_iff.mp h))⟩
              map_rel' := fun h ↦ h }
          exact (p₁.map f).reachable
      have hv₀_not_C' : v₀ ∉ C' := by
        rw [← SetLike.mem_coe, hC'_eq]
        rintro ⟨⟨z, hzS⟩, hzC₁, hz_eq⟩
        exact hv₀_not_C₁ ((Subtype.ext hz_eq : (⟨z, hzS⟩ : S₁) = ⟨v₀, hv₀S₁⟩) ▸ hzC₁)
      have hC'_clique : G.IsClique (insert v₁.1 (C' : Set V)) := by
        intro a ha b hb hab
        rw [Set.mem_insert_iff, hC'_eq] at ha hb
        rcases ha with rfl | ⟨⟨a, haS⟩, haC₁, rfl⟩ <;>
          rcases hb with rfl | ⟨⟨b, hbS⟩, hbC₁, rfl⟩
        · exact False.elim (hab rfl)
        · exact hC₁_clique (Set.mem_insert v₁ _) (Set.mem_insert_of_mem v₁ hbC₁)
            (fun h ↦ hab (congrArg Subtype.val h))
        · exact hC₁_clique (Set.mem_insert_of_mem v₁ haC₁) (Set.mem_insert v₁ _)
            (fun h ↦ hab (congrArg Subtype.val h))
        · exact hC₁_clique (Set.mem_insert_of_mem v₁ haC₁) (Set.mem_insert_of_mem v₁ hbC₁)
            (fun h ↦ hab (congrArg Subtype.val h))
      have hrC' : r ∉ C' := by
        rw [← SetLike.mem_coe, hC'_eq]
        rintro ⟨⟨z, hzS⟩, hzC₁, rfl⟩
        have hz_ne : z ≠ v₀ := fun h ↦
          hv₀_not_C₁ ((Subtype.ext h : (⟨z, hzS⟩ : S₁) = ⟨v₀, hv₀S₁⟩) ▸ hzC₁)
        exact hrC (hzS.resolve_left hz_ne)
      exact ⟨v₁.1, C', isCutVertex_of_componentCompl_ne hconn C' hv₁_ne_v₀.symm hv₀_not_C',
        hC'_clique, hrC'⟩

/-- **Leaf-Clique / Induced-Diamond Dichotomy for Chordal Graphs**: every nonempty finite chordal
simple graph `G` is either a clique, disconnected, possesses a cut vertex `v` separating a
component `C` of `G \ {v}` such that `insert v C` is a clique, or contains a four-vertex induced
diamond. -/
theorem IsChordal.exists_leaf_clique_or_diamond {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsChordal) :
    G.IsClique (Set.univ : Set V) ∨ ¬ G.Connected ∨
      (∃ (v : V) (C : G.ComponentCompl ({v} : Set V)),
        G.IsCutVertex v ∧ G.IsClique (insert v (C : Set V))) ∨
      (∃ a b c d : V,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ ¬ G.Adj c d) := by
  by_cases hdiam : Nonempty (diamondGraph ↪g G)
  · exact .inr (.inr (.inr ((nonempty_diamondGraph_embedding_iff G).mp hdiam)))
  · by_cases htop : G = ⊤
    · exact .inl (htop ▸ isClique_univ.mpr rfl)
    · by_cases hconn : G.Connected
      · obtain ⟨r⟩ := ‹Nonempty V›
        obtain ⟨v, C, hv, hcl, -⟩ :=
          exists_cutVertex_clique_compl_avoiding (Nat.card V) G rfl hG hdiam hconn htop r
        exact .inr (.inr (.inl ⟨v, C, hv, hcl⟩))
      · exact .inr (.inl hconn)

private lemma fin_add_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) (x : Fin m) (hx : x.val + 1 < m) :
    (x + 1).val = x.val + 1 := by
  have h1 : (1 : Fin m).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt hx]

private lemma exists_cycle_arc_avoiding {V : Type*} {G : SimpleGraph V} {m : ℕ} [NeZero m]
    (hm : 4 ≤ m) (f : cycleGraph m ↪g G) (i₀ : Fin m) :
    ∀ k : ℕ, (hk : k + 1 < m) →
      ∃ p : G.Walk (f (i₀ + 1)) (f (i₀ + ⟨k + 1, hk⟩)),
        ∀ y ∈ p.support, y ∈ Set.range f ∧ y ≠ f i₀
  | 0, hk => by
    have h1 : (⟨1, hk⟩ : Fin m) = 1 :=
      Fin.ext (by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)])
    refine ⟨(Walk.nil : G.Walk (f (i₀ + 1)) (f (i₀ + 1))).copy rfl (by rw [h1]), fun y hy ↦ ?_⟩
    rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hy
    subst hy
    refine ⟨⟨i₀ + 1, rfl⟩, f.injective.ne fun h ↦ ?_⟩
    have h0 : (1 : Fin m) = 0 := add_left_cancel (h.trans (add_zero i₀).symm)
    have hv := congrArg Fin.val h0
    rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  | k + 1, hk => by
    obtain ⟨p, hp⟩ := exists_cycle_arc_avoiding hm f i₀ k (by omega)
    have hstep : (⟨k + 1, by omega⟩ : Fin m) + 1 = ⟨k + 2, hk⟩ :=
      Fin.ext (fin_add_one_val (by omega) ⟨k + 1, by omega⟩ hk)
    have hadj : G.Adj (f (i₀ + ⟨k + 1, by omega⟩)) (f (i₀ + ⟨k + 2, hk⟩)) := by
      have hcyc := TauCeti.cycleGraph_adj_add_one (m := m) (by omega) (i₀ + ⟨k + 1, by omega⟩)
      rw [add_assoc, hstep] at hcyc
      exact f.map_adj_iff.mpr hcyc
    refine ⟨p.concat hadj, fun y hy ↦ ?_⟩
    rw [Walk.concat_eq_append, Walk.mem_support_append_iff, Walk.support_cons,
      Walk.support_nil, List.mem_cons, List.mem_singleton] at hy
    rcases hy with hyp | (rfl | rfl)
    · exact hp y hyp
    · exact hp _ p.end_mem_support
    · refine ⟨⟨i₀ + ⟨k + 2, hk⟩, rfl⟩, f.injective.ne fun h ↦ ?_⟩
      have h0 : (⟨k + 2, hk⟩ : Fin m) = 0 := add_left_cancel (h.trans (add_zero i₀).symm)
      have hv := congrArg Fin.val h0
      rw [Fin.val_zero] at hv
      dsimp at hv
      omega

private lemma exists_walk_cycle_range_avoiding {V : Type*} {G : SimpleGraph V} {m : ℕ} [NeZero m]
    (hm : 4 ≤ m) (f : cycleGraph m ↪g G) (i₀ i₁ i₂ : Fin m) (h₁ : i₁ ≠ i₀) (h₂ : i₂ ≠ i₀) :
    ∃ p : G.Walk (f i₁) (f i₂), ∀ y ∈ p.support, y ∈ Set.range f ∧ y ≠ f i₀ := by
  let d₁ : Fin m := i₁ - i₀
  let d₂ : Fin m := i₂ - i₀
  have hd₁_pos : 1 ≤ d₁.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne (sub_ne_zero.mpr h₁))
  have hd₂_pos : 1 ≤ d₂.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne (sub_ne_zero.mpr h₂))
  obtain ⟨p₁, hp₁⟩ := exists_cycle_arc_avoiding hm f i₀ (d₁.val - 1) (by omega)
  obtain ⟨p₂, hp₂⟩ := exists_cycle_arc_avoiding hm f i₀ (d₂.val - 1) (by omega)
  have heq₁ : i₀ + ⟨d₁.val - 1 + 1, by omega⟩ = i₁ := by
    have hd : (⟨d₁.val - 1 + 1, by omega⟩ : Fin m) = d₁ := Fin.ext (by dsimp; omega)
    rw [hd, add_sub_cancel]
  have heq₂ : i₀ + ⟨d₂.val - 1 + 1, by omega⟩ = i₂ := by
    have hd : (⟨d₂.val - 1 + 1, by omega⟩ : Fin m) = d₂ := Fin.ext (by dsimp; omega)
    rw [hd, add_sub_cancel]
  let q : G.Walk (f i₁) (f i₂) :=
    (p₁.copy rfl (congrArg f heq₁)).reverse.append (p₂.copy rfl (congrArg f heq₂))
  refine ⟨q, fun y hy ↦ ?_⟩
  dsimp only [q] at hy
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse, Walk.support_copy,
    Walk.support_copy] at hy
  exact hy.elim (hp₁ y) (hp₂ y)

/-- **Characterization of Finite Block-Clique Graphs**: a finite simple graph `G` has every block
a clique (`G.IsBlockClique`) if and only if `G` is chordal and diamond-free. -/
theorem isBlockClique_iff_isChordal_and_diamondFree {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsBlockClique ↔
      G.IsChordal ∧ ¬ ∃ a b c d : V,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ ¬ G.Adj c d := by
  refine ⟨fun hBC ↦ ⟨?_, ?_⟩, fun ⟨hch, hdiam⟩ B hB ↦ ?_⟩
  · rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
    intro m hm
    have : NeZero m := ⟨by omega⟩
    refine ⟨fun f ↦ ?_⟩
    let C : Set V := Set.range f
    have hconn : (G.induce C).Connected := by
      have : Nonempty C := ⟨⟨f ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩⟩
      refine Connected.mk fun ⟨u, i, hi⟩ ⟨v, j, hj⟩ ↦ ?_
      subst hi hj
      rcases eq_or_ne i j with rfl | hij
      · exact Reachable.refl _
      · have hcard_pos : 0 < ((Finset.univ.erase i).erase j).card := by
          have h1 := Finset.card_erase_of_mem (Finset.mem_univ i)
          have h2 := Finset.card_erase_le (s := Finset.univ.erase i) (a := j)
          have h3 : (Finset.univ.erase i).card - 1 ≤ ((Finset.univ.erase i).erase j).card :=
            Finset.pred_card_le_card_erase
          rw [Finset.card_fin] at h1
          omega
        obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard_pos
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        obtain ⟨p, hp⟩ := exists_walk_cycle_range_avoiding hm f k i j hk.2.1.symm hk.1.symm
        exact ⟨p.induce C fun y hy ↦ (hp y hy).1⟩
    have hcut : ∀ v : C, ¬ (G.induce C).IsCutVertex v :=
      not_isCutVertex_induce_of_exists_walk fun x ⟨i₀, hi₀⟩ a ⟨i₁, hi₁⟩ b ⟨i₂, hi₂⟩ hax hbx ↦ by
        subst hi₀ hi₁ hi₂
        exact exists_walk_cycle_range_avoiding hm f i₀ i₁ i₂
          (fun h ↦ hax (congrArg f h)) (fun h ↦ hbx (congrArg f h))
    obtain ⟨B, hB, hCB⟩ := exists_isBlock_superset hconn hcut
    have hcl := hBC B hB
    have h02_ne : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hadj02 : (cycleGraph m).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ :=
      f.map_adj_iff.mp (hcl (hCB ⟨⟨0, by omega⟩, rfl⟩) (hCB ⟨⟨2, by omega⟩, rfl⟩)
        (f.injective.ne h02_ne))
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj02 with h1 | h2
    · have hv := congrArg Fin.val h1
      rw [fin_add_one_val (by omega) ⟨0, by omega⟩ (by dsimp; omega)] at hv
      dsimp at hv; omega
    · have hv := congrArg Fin.val h2
      rw [fin_add_one_val (by omega) ⟨2, by omega⟩ (by dsimp; omega)] at hv
      dsimp at hv; omega
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, eab, eac, ead, ebc, ebd, ecd⟩
    let D : Set V := {a, b, c, d}
    have haD : a ∈ D := by simp [D]
    have hbD : b ∈ D := by simp [D]
    have hcD : c ∈ D := by simp [D]
    have hdD : d ∈ D := by simp [D]
    have hwalk_via_a : ∀ z ∈ D, ∃ p : G.Walk a z, ∀ y ∈ p.support, y = a ∨ y = z := by
      intro z hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨.nil, fun y hy ↦ .inl (List.mem_singleton.mp hy)⟩
      · exact ⟨Walk.cons eab .nil, fun y hy ↦ by simpa using hy⟩
      · exact ⟨Walk.cons eac .nil, fun y hy ↦ by simpa using hy⟩
      · exact ⟨Walk.cons ead .nil, fun y hy ↦ by simpa using hy⟩
    have hwalk_via_b : ∀ z ∈ D, z ≠ a → ∃ p : G.Walk b z, ∀ y ∈ p.support, y = b ∨ y = z := by
      intro z hz hza
      rcases hz with rfl | rfl | rfl | rfl
      · exact False.elim (hza rfl)
      · exact ⟨.nil, fun y hy ↦ .inl (List.mem_singleton.mp hy)⟩
      · exact ⟨Walk.cons ebc .nil, fun y hy ↦ by simpa using hy⟩
      · exact ⟨Walk.cons ebd .nil, fun y hy ↦ by simpa using hy⟩
    have hconn : (G.induce D).Connected := by
      have : Nonempty D := ⟨⟨a, haD⟩⟩
      have hreach : ∀ x : D, (G.induce D).Reachable ⟨a, haD⟩ x := fun ⟨z, hz⟩ ↦ by
        obtain ⟨p, hp⟩ := hwalk_via_a z hz
        exact ⟨p.induce D fun y hy ↦ (hp y hy).elim (fun h ↦ h ▸ haD) (fun h ↦ h ▸ hz)⟩
      exact Connected.mk fun x y ↦ (hreach x).symm.trans (hreach y)
    have hcut : ∀ v : D, ¬ (G.induce D).IsCutVertex v :=
      not_isCutVertex_induce_of_exists_walk fun x _ u hu w hw hux hwx ↦ by
        by_cases hax : a = x
        · subst hax
          obtain ⟨p₁, hp₁⟩ := hwalk_via_b u hu hux
          obtain ⟨p₂, hp₂⟩ := hwalk_via_b w hw hwx
          refine ⟨p₁.reverse.append p₂, fun y hy ↦ ?_⟩
          rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hy
          rcases hy with hy1 | hy2
          · rcases hp₁ y hy1 with rfl | rfl <;> [exact ⟨hbD, hab.symm⟩; exact ⟨hu, hux⟩]
          · rcases hp₂ y hy2 with rfl | rfl <;> [exact ⟨hbD, hab.symm⟩; exact ⟨hw, hwx⟩]
        · obtain ⟨p₁, hp₁⟩ := hwalk_via_a u hu
          obtain ⟨p₂, hp₂⟩ := hwalk_via_a w hw
          refine ⟨p₁.reverse.append p₂, fun y hy ↦ ?_⟩
          rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hy
          rcases hy with hy1 | hy2
          · rcases hp₁ y hy1 with rfl | rfl <;> [exact ⟨haD, hax⟩; exact ⟨hu, hux⟩]
          · rcases hp₂ y hy2 with rfl | rfl <;> [exact ⟨haD, hax⟩; exact ⟨hw, hwx⟩]
    obtain ⟨B, hB, hDB⟩ := exists_isBlock_superset hconn hcut
    exact ecd (hBC B hB (hDB hcD) (hDB hdD) hcd)
  · have : Nonempty B := hB.nonempty.to_subtype
    rcases (hch.induce B).exists_leaf_clique_or_diamond with hcl | hnc | ⟨v, _, hv, _⟩ |
        ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, e1, e2, e3, e4, e5, e6⟩
    · intro u hu v hv huv
      exact hcl (Set.mem_univ (⟨u, hu⟩ : B)) (Set.mem_univ (⟨v, hv⟩ : B))
        fun h ↦ huv (congrArg Subtype.val h)
    · exact False.elim (hnc hB.connected)
    · exact False.elim (hB.not_isCutVertex v hv)
    · exact False.elim (hdiam ⟨a.1, b.1, c.1, d.1,
        Subtype.coe_ne_coe.mpr h1, Subtype.coe_ne_coe.mpr h2, Subtype.coe_ne_coe.mpr h3,
        Subtype.coe_ne_coe.mpr h4, Subtype.coe_ne_coe.mpr h5, Subtype.coe_ne_coe.mpr h6,
        e1, e2, e3, e4, e5, e6⟩)

/-- Being block-clique is hereditary on induced subgraphs of a finite graph. -/
theorem IsBlockClique.induce {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsBlockClique) (S : Set V) : (G.induce S).IsBlockClique := by
  obtain ⟨hch, hdiam⟩ := (isBlockClique_iff_isChordal_and_diamondFree G).mp hG
  rw [isBlockClique_iff_isChordal_and_diamondFree]
  refine ⟨hch.induce S, fun ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, e1, e2, e3, e4, e5, e6⟩ ↦ ?_⟩
  exact hdiam ⟨a.1, b.1, c.1, d.1, Subtype.coe_ne_coe.mpr h1, Subtype.coe_ne_coe.mpr h2,
    Subtype.coe_ne_coe.mpr h3, Subtype.coe_ne_coe.mpr h4, Subtype.coe_ne_coe.mpr h5,
    Subtype.coe_ne_coe.mpr h6, e1, e2, e3, e4, e5, e6⟩

/-- Failure of `G.IsBlockClique` on a finite graph is equivalent to containing either an induced
cycle of length `≥ 4` or an induced diamond. -/
theorem not_isBlockClique_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    ¬ G.IsBlockClique ↔
      (∃ m : ℕ, 4 ≤ m ∧ Nonempty (cycleGraph m ↪g G)) ∨ Nonempty (diamondGraph ↪g G) := by
  rw [isBlockClique_iff_isChordal_and_diamondFree, not_and_or, Classical.not_not,
    isChordal_iff_forall_isEmpty_cycleGraph_embedding, nonempty_diamondGraph_embedding_iff]
  push Not
  simp only

/-- Induced cycle or diamond extraction from `¬ G.IsBlockClique` on a finite graph. -/
theorem exists_cycleGraph_or_diamondGraph_of_not_isBlockClique {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : ¬ G.IsBlockClique) :
    (∃ m : ℕ, 4 ≤ m ∧ Nonempty (cycleGraph m ↪g G)) ∨ Nonempty (diamondGraph ↪g G) :=
  (not_isBlockClique_iff G).mp hG

/-- Explicit walk-cycle or four-vertex induced diamond extraction from `¬ G.IsBlockClique` on a
finite graph. -/
theorem exists_isChordless_cycle_or_diamond_of_not_isBlockClique {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : ¬ G.IsBlockClique) :
    (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ 4 ≤ c.length ∧ c.IsChordless) ∨
      (∃ a b c d : V,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ ¬ G.Adj c d) := by
  rw [isBlockClique_iff_isChordal_and_diamondFree, not_and_or, Classical.not_not] at hG
  refine hG.imp (fun hnc ↦ ?_) id
  by_contra! hall
  exact hnc (isChordal_iff.mpr fun u c hc hlen hcl ↦ hall u c hc hlen hcl)

/-- **Leaf-Clique Decomposition for Block-Clique Graphs**: every nonempty finite block-clique
graph `G` is either a clique, disconnected, or possesses a cut vertex `v` separating a component
`C` of `G \ {v}` such that `insert v C` is a clique. -/
theorem IsBlockClique.exists_leaf_clique {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsBlockClique) :
    G.IsClique (Set.univ : Set V) ∨ ¬ G.Connected ∨
      ∃ (v : V) (C : G.ComponentCompl ({v} : Set V)),
        G.IsCutVertex v ∧ G.IsClique (insert v (C : Set V)) := by
  obtain ⟨hch, hdiam⟩ := (isBlockClique_iff_isChordal_and_diamondFree G).mp hG
  rcases hch.exists_leaf_clique_or_diamond with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact False.elim (hdiam h)

/-! ### Concrete block-clique families and chordal separation witness -/

/-- Every complete graph `(⊤ : SimpleGraph V)` is block-clique. -/
theorem isBlockClique_top {V : Type*} : (⊤ : SimpleGraph V).IsBlockClique :=
  fun _ _ _ _ _ _ hne ↦ by rwa [top_adj]

/-- Every acyclic simple graph (forest) is block-clique, since every nontrivial block of a forest
is a single edge. -/
theorem IsAcyclic.isBlockClique {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.IsBlockClique := by
  intro B hB
  rcases B.subsingleton_or_nontrivial with hsub | hnt
  · exact fun x hx y hy hxy ↦ False.elim (hxy (hsub hx hy))
  · obtain ⟨u, v, hadj, rfl⟩ := hG.exists_adj_pair_of_isBlock hB hnt
    rintro x (rfl | rfl) y (rfl | rfl) hxy
    · exact False.elim (hxy rfl)
    · exact hadj
    · exact hadj.symm
    · exact False.elim (hxy rfl)

/-- For every `n : ℕ`, the path graph `pathGraph n` on `Fin n` is block-clique. -/
theorem isBlockClique_pathGraph (n : ℕ) : (pathGraph n).IsBlockClique :=
  (isAcyclic_pathGraph n).isBlockClique

/-- The four-vertex diamond graph `diamondGraph` is chordal yet not block-clique. -/
theorem not_isBlockClique_diamondGraph :
    diamondGraph.IsChordal ∧ ¬ diamondGraph.IsBlockClique :=
  ⟨isChordal_diamondGraph,
    (not_isBlockClique_iff diamondGraph).mpr (.inr ⟨Embedding.refl⟩)⟩

end SimpleGraph
