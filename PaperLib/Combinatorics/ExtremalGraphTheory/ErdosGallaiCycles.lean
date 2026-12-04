module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Dirac's Two-Connected Circumference Bound and the Erdős–Gallai Long-Cycle Theorem

This module establishes Dirac's ($1952$) circumference lower bound $\min(|V(G)|, 2d)$ for finite
$2$-vertex-connected graphs of minimum degree at least $d \ge 2$, the containment bridge between
`SimpleGraph.IsLongCycleFree` and `SimpleGraph.cycleGraph`-freeness, and the Erdős–Gallai ($1959$)
extremal edge bound $2|E(G)| \le (k - 1)(|V(G)| - 1)$ for nonempty finite graphs containing no
cycle of length at least $k \ge 3$, together with sharpness and cut-vertex counterexample witnesses
on `Fin 3`, `Fin 4`, and `Fin 5`.

## Main declarations

* `SimpleGraph.cycleGraph_isContained_iff_exists_isCycle_length_eq`,
  `SimpleGraph.isLongCycleFree_iff_forall_free_cycleGraph`: equivalence between `cycleGraph i`
  containment (`3 ≤ i`) and simple cycles of length `i`, and between `G.IsLongCycleFree k`
  (`3 ≤ k`) and `(cycleGraph i).Free G` for all `i ≥ k`.
* `SimpleGraph.Walk.IsPath.exists_isPath_end_block`,
  `SimpleGraph.Walk.IsPath.exists_isPath_end_block_right`: end-block long-path lemmas producing
  simple paths of length at least `d` inside the left and right endpoint chord blocks of a simple
  path.
* `SimpleGraph.exists_isCycle_length_ge_min_of_not_isCutVertex`,
  `SimpleGraph.IsVertexConnected.exists_isCycle_length_ge_min`: Dirac's ($1952$) circumference
  theorem for finite connected graphs on at least `3` vertices with no cut vertices (equivalently
  `2`-vertex-connected graphs) and minimum degree at least `d ≥ 2`.
* `SimpleGraph.IsLongCycleFree.two_mul_card_edgeFinset_le`,
  `SimpleGraph.IsLongCycleFree.card_edgeFinset_le`,
  `SimpleGraph.exists_cycleGraph_isContained_of_lt_two_mul_card_edgeFinset`,
  `SimpleGraph.exists_cycleGraph_isContained_of_lt_card_edgeFinset`: the Erdős–Gallai ($1959$)
  long-cycle edge bound in integer and real forms, together with its contrapositive cycle-existence
  corollaries.
* `SimpleGraph.isLongCycleFree_four_and_eq_bound_top_fin_three`,
  `SimpleGraph.exists_connected_isLongCycleFree_three_eq_bound_fin_four`,
  `SimpleGraph.exists_connected_cutVertex_isLongCycleFree_four_eq_bound_fin_five`: sharpness
  witnesses ($K_3$ at $k = 4$, $K_{1, 3}$ at $k = 3$, and the $5$-vertex bowtie at $k = 4$, which
  also shows that the cut-vertex hypothesis in Dirac's theorem cannot be omitted).
-/

public section

open Finset

namespace SimpleGraph

/-! ### Cycle-graph containment and `IsLongCycleFree` -/

section CycleGraphContainment

variable {V : Type*} {G : SimpleGraph V}

/-- For `3 ≤ i`, `G` contains a copy of `cycleGraph i` if and only if `G` contains a simple cycle
of length `i`. -/
theorem cycleGraph_isContained_iff_exists_isCycle_length_eq {i : ℕ} (hi : 3 ≤ i) :
    cycleGraph i ⊑ G ↔ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = i :=
  cycleGraph_isContained_iff (by omega)

/-- For `3 ≤ k`, `G` is `IsLongCycleFree k` if and only if `G` is `(cycleGraph i)`-free for every
`i ≥ k`. -/
theorem isLongCycleFree_iff_forall_free_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    G.IsLongCycleFree k ↔ ∀ i ≥ k, (cycleGraph i).Free G := by
  rw [isLongCycleFree_def]
  refine ⟨fun hG i hik hcont ↦ ?_, fun hfree u c hc ↦ ?_⟩
  · obtain ⟨u, c, hc, hlen⟩ :=
      (cycleGraph_isContained_iff_exists_isCycle_length_eq (by omega)).mp hcont
    exact (hlen ▸ hG c hc).not_ge hik
  · by_contra hnotlt
    exact hfree c.length (Nat.le_of_not_lt hnotlt)
      ((cycleGraph_isContained_iff_exists_isCycle_length_eq (by omega)).mpr ⟨u, c, hc, rfl⟩)

end CycleGraphContainment

/-! ### Indexed subpath helpers and end-block long-path lemmas -/

section EndBlockPath

variable {V : Type*} {G : SimpleGraph V}

private lemma getVert_inj {u v : V} {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (h : p.getVert i = p.getVert j) : i = j :=
  hp.getVert_injOn hi hj h

private def subpath {u v : V} (p : G.Walk u v) (i j : ℕ) (hij : i ≤ j) (_hj : j ≤ p.length) :
    G.Walk (p.getVert i) (p.getVert j) :=
  ((p.take j).drop i).copy (by rw [Walk.take_getVert, Nat.min_eq_right hij]) rfl

private lemma subpath_isPath {u v : V} {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) : (subpath p i j hij hj).IsPath :=
  (Walk.isPath_copy _ _ _).mpr ((hp.take j).drop i)

private lemma subpath_length {u v : V} (p : G.Walk u v) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) : (subpath p i j hij hj).length = j - i := by
  simp [subpath, Nat.min_eq_left hj]

private lemma mem_support_subpath_iff {u v : V} (p : G.Walk u v) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) (w : V) :
    w ∈ (subpath p i j hij hj).support ↔ ∃ t, i ≤ t ∧ t ≤ j ∧ p.getVert t = w := by
  simp only [subpath, Walk.support_copy, Walk.mem_support_iff_exists_getVert, Walk.drop_length,
    Walk.take_length, Nat.min_eq_left hj, Walk.drop_getVert, Walk.take_getVert]
  refine ⟨fun ⟨s, hgs, hs⟩ ↦ ⟨i + s, by omega, by omega,
      by rw [← hgs, Nat.min_eq_right (by omega)]⟩, ?_⟩
  rintro ⟨t, hit, htj, rfl⟩
  exact ⟨t - i, by rw [show i + (t - i) = t by omega, Nat.min_eq_right htj], by omega⟩

private lemma isPath_append_of_inter_eq {a b c : V} {p : G.Walk a b} {q : G.Walk b c}
    (hp : p.IsPath) (hq : q.IsPath) (hinter : ∀ w ∈ p.support, w ∈ q.support → w = b) :
    (p.append q).IsPath :=
  (Walk.isPath_append p q).mpr ⟨hp, hq.tail, fun w hwp hwq ↦
    hq.start_notMem_tail_support (hinter w hwp (List.mem_of_mem_tail hwq) ▸ hwq)⟩

/-- **End-block long-path lemma (left block)**: if `p : G.Walk u v` is a simple path and `N₀` is a
subset of `Finset.Icc 1 a` (`a ≤ p.length`) of size at least `d` whose indices are all adjacent in
`G` to `u` together with `G.Adj u (p.getVert a)`, then every `i < a` admits a simple path from
`p.getVert i` to `p.getVert a` of length at least `d` supported inside `{p.getVert 0, ...,
p.getVert a}`. -/
theorem Walk.IsPath.exists_isPath_end_block {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {N₀ : Finset ℕ} {d a i : ℕ} (ha : a ≤ p.length) (hN₀_sub : N₀ ⊆ Finset.Icc 1 a)
    (hN₀_card : d ≤ N₀.card) (ha_adj : G.Adj u (p.getVert a))
    (hN₀_adj : ∀ r ∈ N₀, G.Adj u (p.getVert r)) (hi : i < a) :
    ∃ q : G.Walk (p.getVert i) (p.getVert a),
      q.IsPath ∧ d ≤ q.length ∧ ∀ w ∈ q.support, ∃ t ≤ a, p.getVert t = w := by
  have hda : d ≤ a := (hN₀_card.trans (card_le_card hN₀_sub)).trans_eq (by simp [Nat.card_Icc])
  by_cases hi0 : i = 0
  · subst hi0
    refine ⟨subpath p 0 a (Nat.zero_le a) ha, subpath_isPath hp (Nat.zero_le a) ha,
      by rw [subpath_length]; omega, fun w hw ↦ ?_⟩
    obtain ⟨t, _, hta, rfl⟩ := (mem_support_subpath_iff p (Nat.zero_le a) ha w).mp hw
    exact ⟨t, hta, rfl⟩
  · by_cases hdi : d ≤ i
    · let q₀ : G.Walk u (p.getVert i) :=
        (subpath p 0 i (Nat.zero_le i) (by omega)).copy (by simp) rfl
      have hnotMem : p.getVert a ∉ q₀.support := fun hmem ↦ by
        simp only [q₀, Walk.support_copy] at hmem
        obtain ⟨t, _, hti, heq⟩ := (mem_support_subpath_iff p (Nat.zero_le i) (by omega) _).mp hmem
        have := getVert_inj hp (by omega) ha heq; omega
      let q : G.Walk (p.getVert i) (p.getVert a) := (Walk.cons ha_adj.symm q₀).reverse
      have hq₀_p : q₀.IsPath :=
        (Walk.isPath_copy ..).mpr (subpath_isPath hp (Nat.zero_le i) (by omega))
      refine ⟨q, (hq₀_p.cons hnotMem).reverse, ?_, fun w hw ↦ ?_⟩
      · simp only [q, q₀, Walk.length_reverse, Walk.length_cons, Walk.length_copy, subpath_length]
        omega
      · simp only [q, q₀, Walk.support_reverse, List.mem_reverse, Walk.support_cons,
          List.mem_cons, Walk.support_copy] at hw
        rcases hw with rfl | hw
        · exact ⟨a, le_rfl, rfl⟩
        · obtain ⟨t, _, hti, rfl⟩ := (mem_support_subpath_iff p (Nat.zero_le i) (by omega) w).mp hw
          exact ⟨t, by omega, rfl⟩
    · have hle_card : (N₀.filter (· ≤ i)).card ≤ i := by
        refine (card_le_card (show N₀.filter (· ≤ i) ⊆ Finset.Icc 1 i from fun r hr ↦ ?_)).trans_eq
          (by simp [Nat.card_Icc])
        exact mem_Icc.mpr ⟨(mem_Icc.mp (hN₀_sub (mem_filter.mp hr).1)).1, (mem_filter.mp hr).2⟩
      let S : Finset ℕ := N₀.filter (fun r ↦ ¬ r ≤ i)
      have hsplit := card_filter_add_card_filter_not (s := N₀) (p := (· ≤ i))
      have hS_card : d - i ≤ S.card := by dsimp [S]; omega
      have hS_ne : S.Nonempty := card_pos.mp (by omega)
      let r := S.min' hS_ne
      have hrS : r ∈ S := min'_mem S hS_ne
      have hrN₀ : r ∈ N₀ := (mem_filter.mp hrS).1
      have hir : i < r := by have := (mem_filter.mp hrS).2; omega
      have hra : r ≤ a := (mem_Icc.mp (hN₀_sub hrN₀)).2
      have hcard_Icc : S.card ≤ a + 1 - r := by
        have hle := card_le_card (show S ⊆ Finset.Icc r a from fun t ht ↦
          mem_Icc.mpr ⟨min'_le S t ht, (mem_Icc.mp (hN₀_sub (mem_filter.mp ht).1)).2⟩)
        rwa [Nat.card_Icc] at hle
      let q₁ : G.Walk (p.getVert i) u :=
        (subpath p 0 i (Nat.zero_le i) (by omega)).reverse.copy rfl (by simp)
      let q₂ : G.Walk (p.getVert r) (p.getVert a) := subpath p r a hra ha
      have hu_notMem : u ∉ q₂.support := fun hmem ↦ by
        obtain ⟨t, _, _, heq⟩ := (mem_support_subpath_iff p hra ha u).mp hmem
        have := getVert_inj hp (by omega) (Nat.zero_le _) (heq.trans p.getVert_zero.symm); omega
      let q₂' : G.Walk u (p.getVert a) := Walk.cons (hN₀_adj r hrN₀) q₂
      have hq₁_p : q₁.IsPath :=
        (Walk.isPath_copy ..).mpr (subpath_isPath hp (Nat.zero_le i) (by omega)).reverse
      have hinter : ∀ w ∈ q₁.support, w ∈ q₂'.support → w = u := fun w hw₁ hw₂ ↦ by
        simp only [q₁, Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hw₁
        obtain ⟨t₁, _, ht₁i, rfl⟩ := (mem_support_subpath_iff p (Nat.zero_le i) (by omega) w).mp hw₁
        simp only [q₂', Walk.support_cons, List.mem_cons] at hw₂
        rcases hw₂ with heq | hw₂
        · exact heq
        · obtain ⟨t₂, _, _, heq⟩ := (mem_support_subpath_iff p hra ha _).mp hw₂
          have := getVert_inj hp (by omega) (by omega) heq; omega
      refine ⟨q₁.append q₂',
        isPath_append_of_inter_eq hq₁_p ((subpath_isPath hp hra ha).cons hu_notMem) hinter,
        ?_, fun w hw ↦ ?_⟩
      · simp only [q₁, q₂', q₂, Walk.length_append, Walk.length_copy, Walk.length_reverse,
          Walk.length_cons, subpath_length]; omega
      · rw [Walk.mem_support_append_iff] at hw
        rcases hw with hw | hw
        · simp only [q₁, Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hw
          obtain ⟨t, _, hti, rfl⟩ := (mem_support_subpath_iff p (Nat.zero_le i) (by omega) w).mp hw
          exact ⟨t, by omega, rfl⟩
        · simp only [q₂', Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact ⟨0, Nat.zero_le a, by simp⟩
          · obtain ⟨t, _, hta, rfl⟩ := (mem_support_subpath_iff p hra ha w).mp hw
            exact ⟨t, hta, rfl⟩

/-- **End-block long-path lemma (right block)**: symmetric counterpart of
`SimpleGraph.Walk.IsPath.exists_isPath_end_block` at the terminal endpoint `v` of `p`, producing a
simple path from `p.getVert b` to `p.getVert j` (`b < j ≤ p.length`) of length at least `d`
supported inside `{p.getVert b, ..., p.getVert p.length}`. -/
theorem Walk.IsPath.exists_isPath_end_block_right {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {N_L : Finset ℕ} {d b j : ℕ} (hj : j ≤ p.length)
    (hNL_sub : N_L ⊆ Finset.Icc b (p.length - 1)) (hNL_card : d ≤ N_L.card)
    (hb_adj : G.Adj v (p.getVert b)) (hNL_adj : ∀ s ∈ N_L, G.Adj v (p.getVert s))
    (hbj : b < j) :
    ∃ q : G.Walk (p.getVert b) (p.getVert j),
      q.IsPath ∧ d ≤ q.length ∧
        ∀ w ∈ q.support, ∃ t, b ≤ t ∧ t ≤ p.length ∧ p.getVert t = w := by
  let L := p.length
  let N₀' : Finset ℕ := N_L.image (fun s ↦ L - s)
  have hN₀'_sub : N₀' ⊆ Finset.Icc 1 (L - b) := fun r hr ↦ by
    rcases mem_image.mp hr with ⟨s, hs, rfl⟩
    have := mem_Icc.mp (hNL_sub hs); exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hN₀'_card : d ≤ N₀'.card :=
    hNL_card.trans_eq (card_image_of_injOn fun s₁ hs₁ s₂ hs₂ heq ↦ by
      have := mem_Icc.mp (hNL_sub hs₁); have := mem_Icc.mp (hNL_sub hs₂); omega).symm
  have ha'_adj : G.Adj v (p.reverse.getVert (L - b)) := by
    rw [Walk.getVert_reverse, show L - (L - b) = b by omega]; exact hb_adj
  have hN₀'_adj : ∀ r ∈ N₀', G.Adj v (p.reverse.getVert r) := fun r hr ↦ by
    rcases mem_image.mp hr with ⟨s, hs, rfl⟩
    have := mem_Icc.mp (hNL_sub hs)
    rw [Walk.getVert_reverse, show L - (L - s) = s by omega]; exact hNL_adj s hs
  obtain ⟨q', hq'p, hq'len, hq'supp⟩ :=
    hp.reverse.exists_isPath_end_block (by rw [Walk.length_reverse]; omega) hN₀'_sub hN₀'_card
      ha'_adj hN₀'_adj (i := L - j) (by omega)
  let q : G.Walk (p.getVert b) (p.getVert j) :=
    q'.reverse.copy (by rw [Walk.getVert_reverse, show L - (L - b) = b by omega])
      (by rw [Walk.getVert_reverse, show L - (L - j) = j by omega])
  refine ⟨q, (Walk.isPath_copy ..).mpr hq'p.reverse, by simpa [q] using hq'len, fun w hw ↦ ?_⟩
  simp only [q, Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hw
  obtain ⟨t', ht', rfl⟩ := hq'supp w hw
  rw [Walk.getVert_reverse]; exact ⟨L - t', by omega, by omega, rfl⟩

end EndBlockPath

/-! ### Dirac's 1952 two-connected circumference theorem -/

section DiracTwoConnected

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_longest_isPath [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
      ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length := by
  classical
  have := Fintype.ofFinite V
  let P : ℕ → Prop := fun l ↦ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = l
  have h0 : P 0 := let ⟨v₀⟩ := ‹Nonempty V›; ⟨v₀, v₀, .nil, .nil, rfl⟩
  have hle : ∀ l, P l → l ≤ Fintype.card V := fun l ⟨_, _, p, hp, hlen⟩ ↦ by
    have hcard : p.support.toFinset.card ≤ Fintype.card V := card_le_univ _
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at hcard; omega
  obtain ⟨u, v, p, hp, hlen⟩ := Nat.findGreatest_spec (P := P) (m := 0) (Nat.zero_le _) h0
  exact ⟨u, v, p, hp, fun a b q hq ↦
    hlen ▸ Nat.le_findGreatest (hle q.length ⟨a, b, q, hq, rfl⟩) ⟨a, b, q, hq, rfl⟩⟩

private lemma mem_support_of_adj_start_longest {u v w : V} {p : G.Walk u v} (hp : p.IsPath)
    (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length)
    (hadj : G.Adj u w) : w ∈ p.support := by
  by_contra hw
  have hlen := hmax (Walk.cons hadj.symm p) (hp.cons hw)
  rw [Walk.length_cons] at hlen; omega

private lemma mem_support_of_adj_end_longest {u v w : V} {p : G.Walk u v} (hp : p.IsPath)
    (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length)
    (hadj : G.Adj v w) : w ∈ p.support := by
  simpa using mem_support_of_adj_start_longest hp.reverse
    (fun a b q hq ↦ by simpa using hmax q hq) hadj

private lemma card_eq_of_longest_isPath_cycle [Fintype V] (hconn : G.Connected)
    {u v a : V} {p : G.Walk u v} {c : G.Walk a a} (hp : p.IsPath) (hc : c.IsCycle)
    (hlen : c.length = p.length + 1) (hsupp : ∀ z, z ∈ c.support ↔ z ∈ p.support)
    (hmax : ∀ ⦃x y : V⦄ (q : G.Walk x y), q.IsPath → q.length ≤ p.length) :
    Fintype.card V = c.length := by
  classical
  have hall : ∀ w : V, w ∈ p.support := fun w ↦ by
    by_contra hw
    have hwc : w ∉ c.support := fun h ↦ hw ((hsupp w).mp h)
    obtain ⟨W⟩ := hconn.preconnected w a
    obtain ⟨b, B, _, _, hbF, hBF, _⟩ :=
      Walk.exists_eq_append_of_exists_mem_support c.support.toFinset W
        ⟨a, W.end_mem_support, List.mem_toFinset.mpr c.start_mem_support⟩
    have hbc : b ∈ c.support := List.mem_toFinset.mp hbF
    have hBne : ¬ B.Nil := fun hnil ↦ hwc (hnil.eq ▸ hbc)
    have hadj : G.Adj B.penultimate b := B.adj_penultimate hBne
    have hxc : B.penultimate ∉ c.support := fun h ↦
      hBF _ (List.mem_of_mem_dropLast (Walk.penultimate_mem_dropLast_support hBne))
        hadj.ne (List.mem_toFinset.mpr h)
    obtain ⟨z, q, hq, hqlen, hqsupp⟩ := hc.exists_isPath_from_mem_support hbc
    have hle := hmax (Walk.cons hadj q) (hq.cons fun h ↦ hxc ((hqsupp _).mp h))
    rw [Walk.length_cons, hqlen, hlen] at hle; omega
  have huniv : p.support.toFinset = Finset.univ := by ext w; simp [hall w]
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ = p.support.toFinset.card := by rw [huniv]
    _ = p.support.length := List.toFinset_card_of_nodup hp.support_nodup
    _ = p.length + 1 := Walk.length_support p
    _ = c.length := hlen.symm

private lemma exists_isCycle_of_crossing_chords {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {j i : ℕ} (hj0 : 0 < j) (hji : j < i) (hiL : i < p.length)
    (hadjU : G.Adj u (p.getVert i)) (hadjV : G.Adj v (p.getVert j)) :
    ∃ (a : V) (c : G.Walk a a), c.IsCycle ∧ c.length = (j + 1) + (p.length - i + 1) ∧
      ∀ z, z ∈ c.support ↔
        (∃ t ≤ j, p.getVert t = z) ∨ (∃ t, i ≤ t ∧ t ≤ p.length ∧ p.getVert t = z) := by
  let P₁ : G.Walk u (p.getVert j) := (subpath p 0 j (Nat.zero_le j) (by omega)).copy (by simp) rfl
  let P₂ : G.Walk (p.getVert i) v := (subpath p i p.length hiL.le le_rfl).copy rfl (by simp)
  have hP₁ : P₁.IsPath := (Walk.isPath_copy ..).mpr (subpath_isPath hp (Nat.zero_le j) (by omega))
  have hP₂ : P₂.IsPath := (Walk.isPath_copy ..).mpr (subpath_isPath hp hiL.le le_rfl)
  have hP₁_mem : ∀ z, z ∈ P₁.support ↔ ∃ t ≤ j, p.getVert t = z := fun z ↦ by
    simp only [P₁, Walk.support_copy, mem_support_subpath_iff, Nat.zero_le, true_and]
  have hP₂_mem : ∀ z, z ∈ P₂.support ↔ ∃ t, i ≤ t ∧ t ≤ p.length ∧ p.getVert t = z := fun z ↦ by
    simp only [P₂, Walk.support_copy, mem_support_subpath_iff]
  have hdisj : P₁.support.Disjoint P₂.support := fun z hz₁ hz₂ ↦ by
    obtain ⟨t₁, ht₁j, rfl⟩ := (hP₁_mem z).mp hz₁
    obtain ⟨t₂, hit₂, ht₂L, heq⟩ := (hP₂_mem _).mp hz₂
    have := getVert_inj hp ht₂L (by omega) heq; omega
  have hne_edge : s(u, p.getVert i) ≠ s(v, p.getVert j) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨huv, _⟩ | ⟨huj, _⟩
    · have := getVert_inj hp (Nat.zero_le _) le_rfl
        (p.getVert_zero.trans (huv.trans p.getVert_length.symm)); omega
    · have := getVert_inj hp (Nat.zero_le _) (by omega) (p.getVert_zero.trans huj); omega
  let c : G.Walk u u := Walk.cons hadjU (P₂.append (Walk.cons hadjV P₁.reverse))
  refine ⟨u, c, hP₁.isCycle_cons_append_cons_reverse hP₂ hdisj hadjU hadjV hne_edge, ?_, fun z ↦ ?_⟩
  · simp only [c, P₁, P₂, Walk.length_cons, Walk.length_append, Walk.length_reverse,
      Walk.length_copy, subpath_length]; omega
  · simp only [c, Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff,
      Walk.support_reverse, List.mem_reverse, hP₁_mem, hP₂_mem]
    refine ⟨?_, fun h ↦ h.elim (fun h₁ ↦ Or.inr (Or.inr (Or.inr h₁)))
      (fun h₂ ↦ Or.inr (Or.inl h₂))⟩
    rintro (rfl | h₂ | rfl | h₁)
    · exact Or.inl ⟨0, Nat.zero_le j, by simp⟩
    · exact Or.inr h₂
    · exact Or.inr ⟨p.length, hiL.le, le_rfl, by simp⟩
    · exact Or.inl h₁

private lemma exists_isCycle_of_lt_extremal_chords {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {N₀ N_L : Finset ℕ} {d a b : ℕ}
    (hN₀_sub : N₀ ⊆ Finset.Icc 1 (p.length - 1)) (hNL_sub : N_L ⊆ Finset.Icc 1 (p.length - 1))
    (hN₀_card : d ≤ N₀.card) (hNL_card : d ≤ N_L.card)
    (hN₀_adj : ∀ r ∈ N₀, G.Adj u (p.getVert r)) (hNL_adj : ∀ s ∈ N_L, G.Adj v (p.getVert s))
    (hno_cross : ∀ s < p.length, ¬ (s + 1 ∈ N₀ ∧ s ∈ N_L))
    (ha_mem : a ∈ N₀) (hb_mem : b ∈ N_L) (hb_min : ∀ s ∈ N_L, b ≤ s) (hba : b < a) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ 2 * d ≤ c.length := by
  let L := p.length
  have hS₀_ne : (N₀.filter (fun r ↦ b < r)).Nonempty := ⟨a, mem_filter.mpr ⟨ha_mem, hba⟩⟩
  let i₀ := (N₀.filter (fun r ↦ b < r)).min' hS₀_ne
  have hi₀_mem : i₀ ∈ N₀ := (mem_filter.mp (min'_mem _ hS₀_ne)).1
  have hbi₀ : b < i₀ := (mem_filter.mp (min'_mem _ hS₀_ne)).2
  have hi₀_min : ∀ r ∈ N₀, b < r → i₀ ≤ r := fun r hr hbr ↦ min'_le _ r (mem_filter.mpr ⟨hr, hbr⟩)
  have hSL_ne : (N_L.filter (fun s ↦ s < i₀)).Nonempty := ⟨b, mem_filter.mpr ⟨hb_mem, hbi₀⟩⟩
  let j₀ := (N_L.filter (fun s ↦ s < i₀)).max' hSL_ne
  have hj₀_mem : j₀ ∈ N_L := (mem_filter.mp (max'_mem _ hSL_ne)).1
  have hj₀i₀ : j₀ < i₀ := (mem_filter.mp (max'_mem _ hSL_ne)).2
  have hbj₀ : b ≤ j₀ := hb_min j₀ hj₀_mem
  have hj₀_max : ∀ s ∈ N_L, s < i₀ → s ≤ j₀ := fun s hs hsi ↦ le_max' _ s (mem_filter.mpr ⟨hs, hsi⟩)
  have hj₀_pos : 0 < j₀ := by have := (mem_Icc.mp (hNL_sub hj₀_mem)).1; omega
  have hi₀_lt : i₀ < L := by have := mem_Icc.mp (hN₀_sub hi₀_mem); omega
  obtain ⟨w, c, hc, hclen, _⟩ := exists_isCycle_of_crossing_chords hp hj₀_pos hj₀i₀ hi₀_lt
    (hN₀_adj i₀ hi₀_mem) (hNL_adj j₀ hj₀_mem)
  refine ⟨w, c, hc, ?_⟩
  let f : ℕ → ℕ := fun r ↦ if r ≤ j₀ then r - 1 else r
  let g : ℕ → ℕ := fun s ↦ if s ≤ j₀ then s else s + 1
  let I : Finset ℕ := Finset.Icc 0 j₀ ∪ Finset.Icc i₀ L
  have hI_card : I.card = (j₀ + 1) + (L - i₀ + 1) := by
    have hdisjI : Disjoint (Finset.Icc 0 j₀) (Finset.Icc i₀ L) :=
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        have := mem_Icc.mp hx₁; have := mem_Icc.mp hx₂; omega
    rw [card_union_of_disjoint hdisjI, Nat.card_Icc, Nat.card_Icc]; omega
  have hf_sub : N₀.image f ⊆ I := fun x hx ↦ by
    rcases mem_image.mp hx with ⟨r, hr, rfl⟩
    have := mem_Icc.mp (hN₀_sub hr)
    by_cases hrj : r ≤ j₀
    · exact mem_union_left _ (mem_Icc.mpr ⟨by simp [f, hrj], by simp [f, hrj]; omega⟩)
    · have := hi₀_min r hr (by omega)
      exact mem_union_right _ (mem_Icc.mpr ⟨by simp [f, hrj]; omega, by simp [f, hrj]; omega⟩)
  have hg_sub : N_L.image g ⊆ I := fun x hx ↦ by
    rcases mem_image.mp hx with ⟨s, hs, rfl⟩
    have := mem_Icc.mp (hNL_sub hs)
    by_cases hsj : s ≤ j₀
    · exact mem_union_left _ (mem_Icc.mpr ⟨by simp [g, hsj], by simp [g, hsj]⟩)
    · have : i₀ ≤ s := by by_contra hlt; exact hsj (hj₀_max s hs (by omega))
      exact mem_union_right _ (mem_Icc.mpr ⟨by simp [g, hsj]; omega, by simp [g, hsj]; omega⟩)
  have hf_inj : Set.InjOn f N₀ := fun r₁ hr₁ r₂ hr₂ heq ↦ by
    have := mem_Icc.mp (hN₀_sub hr₁); have := mem_Icc.mp (hN₀_sub hr₂)
    by_cases hc₁ : r₁ ≤ j₀ <;> by_cases hc₂ : r₂ ≤ j₀ <;>
      simp only [f, hc₁, hc₂, ↓reduceIte] at heq
    · omega
    · have := hi₀_min r₂ hr₂ (by omega); omega
    · have := hi₀_min r₁ hr₁ (by omega); omega
    · exact heq
  have hg_inj : Set.InjOn g N_L := fun s₁ hs₁ s₂ hs₂ heq ↦ by
    by_cases hc₁ : s₁ ≤ j₀ <;> by_cases hc₂ : s₂ ≤ j₀ <;>
      simp only [g, hc₁, hc₂, ↓reduceIte] at heq
    · exact heq
    · have : i₀ ≤ s₂ := by by_contra hlt; exact hc₂ (hj₀_max s₂ hs₂ (by omega))
      omega
    · have : i₀ ≤ s₁ := by by_contra hlt; exact hc₁ (hj₀_max s₁ hs₁ (by omega))
      omega
    · omega
  have hdisj_fg : Disjoint (N₀.image f) (N_L.image g) := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    rcases mem_image.mp hx₁ with ⟨r, hr, rfl⟩
    rcases mem_image.mp hx₂ with ⟨s, hs, heq⟩
    have := mem_Icc.mp (hN₀_sub hr); have := mem_Icc.mp (hNL_sub hs)
    by_cases hrc : r ≤ j₀ <;> by_cases hsc : s ≤ j₀ <;>
      simp only [f, g, hrc, hsc, ↓reduceIte] at heq
    · have hrs : r = s + 1 := by omega
      exact hno_cross s (by omega) ⟨hrs ▸ hr, hs⟩
    · have : i₀ ≤ s := by by_contra hlt; exact hsc (hj₀_max s hs (by omega))
      omega
    · have := hi₀_min r hr (by omega); omega
    · exact hno_cross s (by omega) ⟨heq ▸ hr, hs⟩
  have hcard_fg := card_le_card (union_subset hf_sub hg_sub)
  rw [card_union_of_disjoint hdisj_fg, card_image_of_injOn hf_inj,
    card_image_of_injOn hg_inj, hI_card] at hcard_fg
  omega

private structure ExtBridge {u v : V} (p : G.Walk u v) where
  s : ℕ
  k : ℕ
  walk : G.Walk (p.getVert s) (p.getVert k)
  hs_lt_k : s < k
  hk_le : k ≤ p.length
  isPath : walk.IsPath
  pos_len : 1 ≤ walk.length
  internal_notMem : ∀ w ∈ walk.support, w ∈ p.support → w = p.getVert s ∨ w = p.getVert k

private lemma exists_extBridge_across (hconn : G.Connected) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {r : ℕ} (hr0 : 0 < r) (hrL : r < p.length)
    (hncut : ¬ G.IsCutVertex (p.getVert r)) :
    ∃ B : ExtBridge p, B.s < r ∧ r < B.k := by
  classical
  have hur : u ≠ p.getVert r := fun h ↦ by
    have := getVert_inj hp (Nat.zero_le _) hrL.le (p.getVert_zero.trans h); omega
  have hvr : v ≠ p.getVert r := fun h ↦ by
    have := getVert_inj hp le_rfl hrL.le (p.getVert_length.trans h); omega
  obtain ⟨W, hW_path, hrW⟩ := exists_isPath_notMem_support_iff.mpr
    ((hconn.preconnected u v).exists_walk_notMem_support_of_not_isCutVertex hncut hur hvr)
  let F_hi : Finset V := (Finset.Icc (r + 1) p.length).image p.getVert
  obtain ⟨y, W₁, W₂, hW_eq, hy_hi, hW₁_hi, _⟩ :=
    Walk.exists_eq_append_of_exists_mem_support F_hi W
      ⟨v, W.end_mem_support, mem_image.mpr ⟨p.length, mem_Icc.mpr ⟨by omega, le_rfl⟩, by simp⟩⟩
  rcases mem_image.mp hy_hi with ⟨k, hk_Icc, hpk⟩
  have hrk : r < k := by have := (mem_Icc.mp hk_Icc).1; omega
  have hkL : k ≤ p.length := (mem_Icc.mp hk_Icc).2
  have hW₁_path : W₁.IsPath := ((Walk.isPath_append W₁ W₂).mp (hW_eq ▸ hW_path)).1
  let F_lo : Finset V := (Finset.range r).image p.getVert
  obtain ⟨x, B₀, W₀, hW₁_rev, hx_lo, hB₀_lo, _⟩ :=
    Walk.exists_eq_append_of_exists_mem_support F_lo W₁.reverse
      ⟨u, by simp, mem_image.mpr ⟨0, mem_range.mpr hr0, by simp⟩⟩
  rcases mem_image.mp hx_lo with ⟨s, hs_range, hps⟩
  have hsr : s < r := mem_range.mp hs_range
  have hB₀_path : B₀.IsPath := ((Walk.isPath_append B₀ W₀).mp (hW₁_rev ▸ hW₁_path.reverse)).1
  let Q : G.Walk (p.getVert s) (p.getVert k) := B₀.reverse.copy hps.symm hpk.symm
  have hsk_ne : p.getVert s ≠ p.getVert k := fun heq ↦ by
    have := getVert_inj hp (by omega) hkL heq; omega
  have hQ_pos : 1 ≤ Q.length := by
    by_contra h0
    exact hsk_ne (Walk.length_eq_zero_iff.mp (show Q.length = 0 by omega)).eq
  refine ⟨⟨s, k, Q, by omega, hkL, (Walk.isPath_copy ..).mpr hB₀_path.reverse, hQ_pos, ?_⟩,
    hsr, hrk⟩
  intro w hw hwp
  simp only [Q, Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hw
  have hw_W₁ : w ∈ W₁.support := by
    have hw_rev : w ∈ W₁.reverse.support := by
      rw [hW₁_rev, Walk.mem_support_append_iff]; exact Or.inl hw
    simpa using hw_rev
  have hw_W : w ∈ W.support := by rw [hW_eq, Walk.mem_support_append_iff]; exact Or.inl hw_W₁
  obtain ⟨t, rfl, htL⟩ := Walk.mem_support_iff_exists_getVert.mp hwp
  rcases lt_or_gt_of_ne (show t ≠ r from fun h ↦ hrW (h ▸ hw_W)) with hlt | hgt
  · exact Or.inl (by_contra fun hne ↦
      hB₀_lo _ hw (fun h ↦ hne (h.trans hps.symm)) (mem_image.mpr ⟨t, mem_range.mpr hlt, rfl⟩))
  · exact Or.inr (by_contra fun hne ↦
      hW₁_hi _ hw_W₁ (fun h ↦ hne (h.trans hpk.symm))
        (mem_image.mpr ⟨t, mem_Icc.mpr ⟨by omega, htL⟩, rfl⟩))

private def IsLadder {u v : V} (p : G.Walk u v) (a b M : ℕ) (f : ℕ → ExtBridge p) : Prop :=
  (f 0).s < a ∧ b < (f M).k ∧ ∀ t < M, (f (t + 1)).s < (f t).k

private lemma exists_isLadder (hconn : G.Connected) {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {a b : ℕ} (ha0 : 0 < a) (hab : a ≤ b) (hbL : b < p.length)
    (hncut : ∀ x : V, ¬ G.IsCutVertex x) :
    ∃ (M : ℕ) (f : ℕ → ExtBridge p), IsLadder p a b M f := by
  suffices ∀ r, a ≤ r → r ≤ b → ∃ (M : ℕ) (f : ℕ → ExtBridge p), IsLadder p a r M f from
    this b hab le_rfl
  intro r har
  induction r, har using Nat.le_induction with
  | base =>
    intro _
    obtain ⟨B₀, hs₀, hk₀⟩ := exists_extBridge_across hconn hp ha0 (by omega) (hncut _)
    exact ⟨0, fun _ ↦ B₀, hs₀, hk₀, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim⟩
  | succ r har ih =>
    intro hrb
    obtain ⟨M, f, hstart, hend, hstep⟩ := ih (by omega)
    by_cases hlt : r + 1 < (f M).k
    · exact ⟨M, f, hstart, hlt, hstep⟩
    · obtain ⟨B', hs', hk'⟩ :=
        exists_extBridge_across hconn hp (r := r + 1) (by omega) (by omega) (hncut _)
      let f' : ℕ → ExtBridge p := fun i ↦ if i ≤ M then f i else B'
      refine ⟨M + 1, f', by simpa [f'] using hstart, by simpa [f'] using hk', fun t ht ↦ ?_⟩
      by_cases htM : t + 1 ≤ M
      · simp only [f', htM, show t ≤ M by omega, ↓reduceIte]; exact hstep t (by omega)
      · have ht_eq : t = M := by omega
        rw [ht_eq]; simp only [f', show ¬ M + 1 ≤ M by omega, le_rfl, ↓reduceIte]; omega

private lemma ladder_min_le_s_one {u v : V} {p : G.Walk u v} {a b M : ℕ} {f : ℕ → ExtBridge p}
    (hL : IsLadder p a b M f) (hmin : ∀ M' < M, ∀ f', ¬ IsLadder p a b M' f') (hM : 1 ≤ M) :
    a ≤ (f 1).s := by
  by_contra hlt
  refine hmin (M - 1) (by omega) (fun i ↦ f (i + 1)) ⟨Nat.lt_of_not_ge hlt, ?_, fun t ht ↦ ?_⟩
  · simpa [show M - 1 + 1 = M by omega] using hL.2.1
  · exact hL.2.2 (t + 1) (by omega)

private lemma ladder_min_k_le_b {u v : V} {p : G.Walk u v} {a b M : ℕ} {f : ℕ → ExtBridge p}
    (hL : IsLadder p a b M f) (hmin : ∀ M' < M, ∀ f', ¬ IsLadder p a b M' f')
    {t : ℕ} (ht : t < M) : (f t).k ≤ b := by
  by_contra hgt
  exact hmin t ht f ⟨hL.1, Nat.lt_of_not_ge hgt, fun i hi ↦ hL.2.2 i (hi.trans ht)⟩

private lemma ladder_min_k_le_s_add_two {u v : V} {p : G.Walk u v} {a b M : ℕ}
    {f : ℕ → ExtBridge p} (hL : IsLadder p a b M f) (hmin : ∀ M' < M, ∀ f', ¬ IsLadder p a b M' f')
    {t : ℕ} (ht : t + 2 ≤ M) : (f t).k ≤ (f (t + 2)).s := by
  by_contra hgt
  let f' : ℕ → ExtBridge p := fun i ↦ if i ≤ t then f i else f (i + 1)
  refine hmin (M - 1) (by omega) f' ⟨by simpa [f'] using hL.1, ?_, fun i hi ↦ ?_⟩
  · simp only [f', show ¬ M - 1 ≤ t by omega, ↓reduceIte, show M - 1 + 1 = M by omega]
    exact hL.2.1
  · by_cases h1 : i + 1 ≤ t
    · simp only [f', h1, show i ≤ t by omega, ↓reduceIte]; exact hL.2.2 i (by omega)
    · by_cases h0 : i ≤ t
      · have hi_eq : i = t := by omega
        rw [hi_eq]; simp only [f', show ¬ t + 1 ≤ t by omega, le_rfl, ↓reduceIte]
        rw [show t + 1 + 1 = t + 2 by omega]; omega
      · simp only [f', h1, h0, ↓reduceIte]; exact hL.2.2 (i + 1) (by omega)

private lemma ladder_min_k_lt_succ {u v : V} {p : G.Walk u v} {a b M : ℕ} {f : ℕ → ExtBridge p}
    (hL : IsLadder p a b M f) (hmin : ∀ M' < M, ∀ f', ¬ IsLadder p a b M' f')
    {t : ℕ} (ht : t < M) : (f t).k < (f (t + 1)).k := by
  by_cases ht2 : t + 2 ≤ M
  · exact (ladder_min_k_le_s_add_two hL hmin ht2).trans_lt (hL.2.2 (t + 1) (by omega))
  · have ht_eq : t + 1 = M := by omega
    rw [ht_eq]; exact (ladder_min_k_le_b hL hmin ht).trans_lt hL.2.1

private lemma ladder_min_k_strictMono {u v : V} {p : G.Walk u v} {a b M : ℕ}
    {f : ℕ → ExtBridge p} (hL : IsLadder p a b M f) (hmin : ∀ M' < M, ∀ f', ¬ IsLadder p a b M' f')
    {α β : ℕ} (hαβ : α < β) (hβ : β ≤ M) : (f α).k < (f β).k := by
  induction β, hαβ using Nat.le_induction with
  | base => exact ladder_min_k_lt_succ hL hmin hβ
  | succ β _ ih => exact (ih (by omega)).trans (ladder_min_k_lt_succ hL hmin hβ)

private lemma ladder_min_disjoint_external {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {a b M : ℕ} {f : ℕ → ExtBridge p} (hL : IsLadder p a b M f)
    (hmin : ∀ M' < M, ∀ f', ¬ IsLadder p a b M' f') {α β : ℕ} (hαβ : α < β) (hβ : β ≤ M)
    {w : V} (hwp : w ∉ p.support) (hwα : w ∈ (f α).walk.support)
    (hwβ : w ∈ (f β).walk.support) : False := by
  classical
  have hsβk : (f α).s < (f β).k :=
    (f α).hs_lt_k.trans (ladder_min_k_strictMono hL hmin hαβ hβ)
  let Q := (((f α).walk.takeUntil w hwα).append ((f β).walk.dropUntil w hwβ)).bypass
  have hsk_ne : p.getVert (f α).s ≠ p.getVert (f β).k := fun heq ↦ by
    have := getVert_inj hp (by have := (f β).hk_le; omega) (f β).hk_le heq; omega
  have hQ_pos : 1 ≤ Q.length := by
    by_contra h0
    exact hsk_ne (Walk.length_eq_zero_iff.mp (show Q.length = 0 by omega)).eq
  have hQ_int : ∀ z ∈ Q.support, z ∈ p.support →
      z = p.getVert (f α).s ∨ z = p.getVert (f β).k := by
    intro z hz hzp
    have hz_app := Walk.support_bypass_subset_support _ hz
    rw [Walk.mem_support_append_iff] at hz_app
    rcases hz_app with hz₁ | hz₂
    · rcases (f α).internal_notMem z (Walk.support_takeUntil_subset_support _ _ hz₁) hzp with
        rfl | hzk
      · exact Or.inl rfl
      · exfalso
        have hpath_α :
            (((f α).walk.takeUntil w hwα).append ((f α).walk.dropUntil w hwα)).IsPath := by
          rw [Walk.take_spec]; exact (f α).isPath
        have hend_tail : p.getVert (f α).k ∈ ((f α).walk.dropUntil w hwα).support.tail :=
          Walk.end_mem_tail_support fun hnil ↦ hwp (hnil.eq ▸ p.getVert_mem_support _)
        exact ((Walk.isPath_append ..).mp hpath_α).2.2 (hzk ▸ hz₁) hend_tail
    · rcases (f β).internal_notMem z (Walk.support_dropUntil_subset_support _ _ hz₂) hzp with
        hzs | rfl
      · exfalso
        have hpath_β :
            (((f β).walk.takeUntil w hwβ).append ((f β).walk.dropUntil w hwβ)).IsPath := by
          rw [Walk.take_spec]; exact (f β).isPath
        have hw_ne_start : p.getVert (f β).s ≠ w := fun heq ↦ hwp (heq ▸ p.getVert_mem_support _)
        have hzs_tail : p.getVert (f β).s ∈ ((f β).walk.dropUntil w hwβ).support.tail := by
          have hmem : p.getVert (f β).s ∈ w :: ((f β).walk.dropUntil w hwβ).support.tail := by
            rw [Walk.cons_tail_support]; exact hzs ▸ hz₂
          exact (List.mem_cons.mp hmem).resolve_left hw_ne_start
        exact ((Walk.isPath_append ..).mp hpath_β).2.2
          ((f β).walk.takeUntil w hwβ).start_mem_support hzs_tail
      · exact Or.inr rfl
  let B_new : ExtBridge p :=
    ⟨(f α).s, (f β).k, Q, hsβk, (f β).hk_le, Walk.bypass_isPath _, hQ_pos, hQ_int⟩
  let f' : ℕ → ExtBridge p := fun i ↦
    if i < α then f i else if i = α then B_new else f (i + (β - α))
  refine hmin (M - (β - α)) (by omega) f' ⟨?_, ?_, fun i hi ↦ ?_⟩
  · by_cases h0 : 0 < α
    · simp only [f', h0, ↓reduceIte]; exact hL.1
    · have hα0 : α = 0 := by omega
      subst hα0; simp only [f', lt_irrefl, ↓reduceIte, B_new]; exact hL.1
  · by_cases htop : M - (β - α) = α
    · have hβM : β = M := by omega
      subst hβM; simp only [f', htop, lt_irrefl, ↓reduceIte, B_new]; exact hL.2.1
    · simp only [f', show ¬ M - (β - α) < α by omega, htop, ↓reduceIte,
        show M - (β - α) + (β - α) = M by omega]
      exact hL.2.1
  · by_cases h1 : i + 1 < α
    · simp only [f', h1, show i < α by omega, ↓reduceIte]; exact hL.2.2 i (by omega)
    · by_cases h1_eq : i + 1 = α
      · simp only [f', h1_eq, lt_irrefl, show i < α by omega, ↓reduceIte, B_new]
        rw [← h1_eq]; exact hL.2.2 i (by omega)
      · by_cases h0_eq : i = α
        · subst h0_eq
          simp only [f', h1, h1_eq, lt_irrefl, ↓reduceIte, B_new,
            show i + 1 + (β - i) = β + 1 by omega]
          exact hL.2.2 β (by omega)
        · simp only [f', h1, h1_eq, show ¬ i < α by omega, h0_eq, ↓reduceIte,
            show i + 1 + (β - α) = i + (β - α) + 1 by omega]
          exact hL.2.2 (i + (β - α)) (by omega)

private abbrev ladderLo {u v : V} {p : G.Walk u v} (a : ℕ) (f : ℕ → ExtBridge p) (t : ℕ) : ℕ :=
  if t = 0 then a else (f (t - 1)).k

private lemma ladder_step_paths {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {a b M : ℕ} (hab : a ≤ b) (hbL : b < p.length) {f : ℕ → ExtBridge p}
    (hL : IsLadder p a b M f) (hmin : ∀ M' < M, ∀ f', ¬ IsLadder p a b M' f') :
    ∀ t ≤ M, ∃ (uA uC : V),
      ((uA = p.getVert a ∧ uC = p.getVert (f 0).s) ∨
        (uA = p.getVert (f 0).s ∧ uC = p.getVert a)) ∧
      (t = 0 → uA = p.getVert a) ∧
      ∃ (A : G.Walk uA (p.getVert (ladderLo a f t))) (C : G.Walk uC (p.getVert (f t).k)),
        A.IsPath ∧ C.IsPath ∧ A.support.Disjoint C.support ∧ 1 ≤ A.length + C.length ∧
        (∀ w, w ∈ A.support ∨ w ∈ C.support → w ∉ p.support → ∃ α ≤ t, w ∈ (f α).walk.support) ∧
        (∀ j ≤ p.length, p.getVert j ∈ A.support ∨ p.getVert j ∈ C.support →
          j = (f 0).s ∨ (a ≤ j ∧ j ≤ ladderLo a f t) ∨ j = (f t).k) := by
  have hs0_lt_a : (f 0).s < a := hL.1
  have hb_lt_kM : b < (f M).k := hL.2.1
  have ha_lt_k0 : a < (f 0).k :=
    if hM : 1 ≤ M then (ladder_min_le_s_one hL hmin hM).trans_lt (hL.2.2 0 hM)
    else hab.trans_lt ((show M = 0 by omega) ▸ hb_lt_kM)
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨p.getVert a, p.getVert (f 0).s, Or.inl ⟨rfl, rfl⟩, fun _ ↦ rfl,
      .nil, (f 0).walk, .nil, (f 0).isPath, ?_, ?_, ?_, ?_⟩
    · intro w hwA hwC; rw [Walk.support_nil, List.mem_singleton] at hwA; subst hwA
      rcases (f 0).internal_notMem _ hwC (p.getVert_mem_support _) with heq | heq
      · have := getVert_inj hp (by omega) (by omega) heq; omega
      · have := getVert_inj hp (by omega) (f 0).hk_le heq; omega
    · simp only [Walk.length_nil, zero_add]; exact (f 0).pos_len
    · intro w hw hnotp
      rcases hw with hw | hw
      · rw [Walk.support_nil, List.mem_singleton] at hw
        exact (hnotp (hw ▸ p.getVert_mem_support _)).elim
      · exact ⟨0, le_rfl, hw⟩
    · intro j hj hw
      rcases hw with hw | hw
      · rw [Walk.support_nil, List.mem_singleton] at hw
        have hja : j = a := getVert_inj hp hj (by omega) hw
        exact Or.inr (Or.inl ⟨by omega, by simp [ladderLo, hja]⟩)
      · rcases (f 0).internal_notMem _ hw (p.getVert_mem_support _) with heq | heq
        · exact Or.inl (getVert_inj hp hj (by omega) heq)
        · exact Or.inr (Or.inr (getVert_inj hp hj (f 0).hk_le heq))
  | succ t ih =>
    intro ht
    obtain ⟨uA, uC, hstarts, _, A, C, hA, hC, hdisj, hlen, hext, hp_idx⟩ := ih (by omega)
    have hpLo_a : a ≤ ladderLo a f t := by
      by_cases ht0 : t = 0
      · simp [ladderLo, ht0]
      · have hk0 : (f 0).k ≤ (f (t - 1)).k :=
          if ht1 : t - 1 = 0 then by simp [ht1]
          else (ladder_min_k_strictMono hL hmin (by omega) (by omega)).le
        simp only [ladderLo, ht0, ↓reduceIte]; omega
    have hpLo_le_s : ladderLo a f t ≤ (f (t + 1)).s := by
      by_cases ht0 : t = 0
      · subst ht0; simpa [ladderLo] using ladder_min_le_s_one hL hmin ht
      · simp only [ladderLo, ht0, ↓reduceIte]
        simpa [show t - 1 + 2 = t + 1 by omega] using
          ladder_min_k_le_s_add_two hL hmin (t := t - 1) (by omega)
    have hs_lt_kt : (f (t + 1)).s < (f t).k := hL.2.2 t ht
    have hkt_lt_kt1 : (f t).k < (f (t + 1)).k := ladder_min_k_lt_succ hL hmin ht
    have hs_le_L : (f (t + 1)).s ≤ p.length := by have := (f (t + 1)).hk_le; omega
    let seg := subpath p (ladderLo a f t) (f (t + 1)).s hpLo_le_s hs_le_L
    let extWalk := seg.append (f (t + 1)).walk
    have hext_path : extWalk.IsPath := by
      refine isPath_append_of_inter_eq (subpath_isPath hp hpLo_le_s hs_le_L) (f (t + 1)).isPath ?_
      intro w hw_seg hw_br
      obtain ⟨j, _, hj₂, rfl⟩ := (mem_support_subpath_iff p hpLo_le_s hs_le_L w).mp hw_seg
      rcases (f (t + 1)).internal_notMem _ hw_br (p.getVert_mem_support _) with heq | heq
      · exact heq
      · have := getVert_inj hp (by omega) (f (t + 1)).hk_le heq; omega
    have hext_tail_fresh : ∀ w ∈ extWalk.support.tail, w ∉ A.support ∧ w ∉ C.support := by
      intro w hw_tl
      have hw_ne_start : w ≠ p.getVert (ladderLo a f t) := fun heq ↦
        hext_path.start_notMem_tail_support (heq ▸ hw_tl)
      have hw_mem : w ∈ extWalk.support := List.mem_of_mem_tail hw_tl
      by_cases hwp : w ∈ p.support
      · obtain ⟨j, rfl, hjL⟩ := Walk.mem_support_iff_exists_getVert.mp hwp
        have hj_range : (ladderLo a f t < j ∧ j ≤ (f (t + 1)).s) ∨ j = (f (t + 1)).k := by
          rw [Walk.mem_support_append_iff] at hw_mem
          rcases hw_mem with hw_seg | hw_br
          · obtain ⟨j', hj'₁, hj'₂, heq⟩ :=
              (mem_support_subpath_iff p hpLo_le_s hs_le_L _).mp hw_seg
            have hjj' := getVert_inj hp (by omega) hjL heq; subst hjj'
            exact Or.inl ⟨lt_of_le_of_ne hj'₁ (fun h ↦ hw_ne_start (h ▸ rfl)), hj'₂⟩
          · rcases (f (t + 1)).internal_notMem _ hw_br (p.getVert_mem_support _) with heq | heq
            · have hjs := getVert_inj hp hjL hs_le_L heq
              exact Or.inl ⟨lt_of_le_of_ne (hjs ▸ hpLo_le_s) (fun h ↦ hw_ne_start (h ▸ rfl)),
                by omega⟩
            · exact Or.inr (getVert_inj hp hjL (f (t + 1)).hk_le heq)
        have hnot_AC : ¬ (p.getVert j ∈ A.support ∨ p.getVert j ∈ C.support) := fun hAC ↦ by
          have := hp_idx j hjL hAC; rcases hj_range with ⟨_, _⟩ | rfl <;> omega
        exact ⟨fun h ↦ hnot_AC (Or.inl h), fun h ↦ hnot_AC (Or.inr h)⟩
      · have hw_br : w ∈ (f (t + 1)).walk.support := by
          rw [Walk.mem_support_append_iff] at hw_mem
          rcases hw_mem with hw_seg | hw_br
          · obtain ⟨j, _, _, rfl⟩ := (mem_support_subpath_iff p hpLo_le_s hs_le_L w).mp hw_seg
            exact (hwp (p.getVert_mem_support _)).elim
          · exact hw_br
        have hnot_AC : ¬ (w ∈ A.support ∨ w ∈ C.support) := fun hAC ↦ by
          obtain ⟨α, hαt, hwα⟩ := hext w hAC hwp
          exact ladder_min_disjoint_external hp hL hmin (α := α) (β := t + 1) (by omega) ht
            hwp hwα hw_br
        exact ⟨fun h ↦ hnot_AC (Or.inl h), fun h ↦ hnot_AC (Or.inr h)⟩
    let C_next : G.Walk uA (p.getVert (f (t + 1)).k) := A.append extWalk
    have hC_next_path : C_next.IsPath :=
      (Walk.isPath_append A extWalk).mpr ⟨hA, hext_path.tail, fun w hwA hwtl ↦
        (hext_tail_fresh w hwtl).1 hwA⟩
    have hdisj_next : C.support.Disjoint C_next.support := fun w hwC hwCn ↦ by
      rw [Walk.support_append, List.mem_append] at hwCn
      exact hwCn.elim (fun hwA ↦ hdisj hwA hwC) (fun hwtl ↦ (hext_tail_fresh w hwtl).2 hwC)
    have hpLo_succ : ladderLo a f (t + 1) = (f t).k := by simp [ladderLo]
    let A_next : G.Walk uC (p.getVert (ladderLo a f (t + 1))) := C.copy rfl (by rw [hpLo_succ])
    refine ⟨uC, uA, by tauto, fun h ↦ (Nat.succ_ne_zero t h).elim, A_next, C_next,
      (Walk.isPath_copy ..).mpr hC, hC_next_path, by simpa [A_next] using hdisj_next,
      ?_, ?_, ?_⟩
    · have hAlen : A_next.length = C.length := Walk.length_copy _ _ _
      have hClen : C_next.length = A.length + extWalk.length := Walk.length_append _ _
      omega
    · intro w hw hwp
      simp only [A_next, Walk.support_copy] at hw
      rcases hw with hwC | hwCn
      · obtain ⟨α, hα, hwα⟩ := hext w (Or.inr hwC) hwp; exact ⟨α, by omega, hwα⟩
      · rw [Walk.mem_support_append_iff] at hwCn; rcases hwCn with hwA | hw_ext
        · obtain ⟨α, hα, hwα⟩ := hext w (Or.inl hwA) hwp; exact ⟨α, by omega, hwα⟩
        · rw [Walk.mem_support_append_iff] at hw_ext; rcases hw_ext with hw_seg | hw_br
          · obtain ⟨j, _, _, rfl⟩ := (mem_support_subpath_iff p hpLo_le_s hs_le_L w).mp hw_seg
            exact (hwp (p.getVert_mem_support _)).elim
          · exact ⟨t + 1, le_rfl, hw_br⟩
    · intro j hj hw
      rw [hpLo_succ]; simp only [A_next, Walk.support_copy] at hw
      rcases hw with hwC | hwCn
      · rcases hp_idx j hj (Or.inr hwC) with h₁ | ⟨ha_j, _⟩ | h₃
        · exact Or.inl h₁
        · exact Or.inr (Or.inl ⟨ha_j, by omega⟩)
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · rw [Walk.mem_support_append_iff] at hwCn; rcases hwCn with hwA | hw_ext
        · rcases hp_idx j hj (Or.inl hwA) with h₁ | ⟨ha_j, _⟩ | h₃
          · exact Or.inl h₁
          · exact Or.inr (Or.inl ⟨ha_j, by omega⟩)
          · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · rw [Walk.mem_support_append_iff] at hw_ext; rcases hw_ext with hw_seg | hw_br
          · obtain ⟨j', hj'₁, hj'₂, heq⟩ :=
              (mem_support_subpath_iff p hpLo_le_s hs_le_L _).mp hw_seg
            have hjj' := getVert_inj hp (by omega) hj heq; subst hjj'
            exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · rcases (f (t + 1)).internal_notMem _ hw_br (p.getVert_mem_support _) with heq | heq
            · have := getVert_inj hp hj hs_le_L heq
              exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            · exact Or.inr (Or.inr (getVert_inj hp hj (f (t + 1)).hk_le heq))

private lemma exists_disjoint_paths_of_min_ladder {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {a b M : ℕ} (hab : a ≤ b) (hbL : b < p.length) {f : ℕ → ExtBridge p}
    (hL : IsLadder p a b M f) (hmin : ∀ M' < M, ∀ f', ¬ IsLadder p a b M' f') :
    ∃ (uA uC : V),
      ((uA = p.getVert a ∧ uC = p.getVert (f 0).s) ∨
        (uA = p.getVert (f 0).s ∧ uC = p.getVert a)) ∧
      ∃ (A : G.Walk uA (p.getVert b)) (C : G.Walk uC (p.getVert (f M).k)),
        A.IsPath ∧ C.IsPath ∧ A.support.Disjoint C.support ∧
        1 ≤ A.length + C.length ∧ (a = b → uA = p.getVert a) ∧
        ∀ j ≤ p.length, p.getVert j ∈ A.support ∨ p.getVert j ∈ C.support →
          j = (f 0).s ∨ (a ≤ j ∧ j ≤ b) ∨ j = (f M).k := by
  have hs0_lt_a : (f 0).s < a := hL.1
  have hb_lt_kM : b < (f M).k := hL.2.1
  obtain ⟨uA, uC, hstarts, ht0_uA, A, C, hA, hC, hdisj, hlen, _, hp_idx⟩ :=
    ladder_step_paths hp hab hbL hL hmin M le_rfl
  have hpLo_a : a ≤ ladderLo a f M := by
    by_cases hM0 : M = 0
    · simp [ladderLo, hM0]
    · have ha_lt_k0 : a < (f 0).k :=
        (ladder_min_le_s_one hL hmin (by omega)).trans_lt (hL.2.2 0 (by omega))
      have hk0 : (f 0).k ≤ (f (M - 1)).k :=
        if hM1 : M - 1 = 0 then by simp [hM1]
        else (ladder_min_k_strictMono hL hmin (by omega) (by omega)).le
      simp only [ladderLo, hM0, ↓reduceIte]; omega
  have hpLo_le_b : ladderLo a f M ≤ b :=
    if hM0 : M = 0 then by simpa [ladderLo, hM0] using hab
    else by simp only [ladderLo, hM0, ↓reduceIte]; exact ladder_min_k_le_b hL hmin (by omega)
  let seg_end := subpath p (ladderLo a f M) b hpLo_le_b hbL.le
  have hseg_tail_fresh : ∀ w ∈ seg_end.support.tail, w ∉ A.support ∧ w ∉ C.support := by
    intro w hw_tl
    have hw_ne : w ≠ p.getVert (ladderLo a f M) := fun heq ↦
      (subpath_isPath hp hpLo_le_b hbL.le).start_notMem_tail_support (heq ▸ hw_tl)
    obtain ⟨j, hj₁, hj₂, rfl⟩ :=
      (mem_support_subpath_iff p hpLo_le_b hbL.le w).mp (List.mem_of_mem_tail hw_tl)
    have hj_gt : ladderLo a f M < j := lt_of_le_of_ne hj₁ (fun h ↦ hw_ne (h ▸ rfl))
    have hnot : ¬ (p.getVert j ∈ A.support ∨ p.getVert j ∈ C.support) := fun hAC ↦ by
      have := hp_idx j (by omega) hAC; omega
    exact ⟨fun h ↦ hnot (Or.inl h), fun h ↦ hnot (Or.inr h)⟩
  let A_end := A.append seg_end
  have hA_end_path : A_end.IsPath :=
    (Walk.isPath_append A seg_end).mpr
      ⟨hA, (subpath_isPath hp hpLo_le_b hbL.le).tail, fun w hwA hwtl ↦
        (hseg_tail_fresh w hwtl).1 hwA⟩
  have hdisj_end : A_end.support.Disjoint C.support := fun w hwAe hwC ↦ by
    rw [Walk.support_append, List.mem_append] at hwAe
    exact hwAe.elim (fun hwA ↦ hdisj hwA hwC) (fun hwtl ↦ (hseg_tail_fresh w hwtl).2 hwC)
  refine ⟨uA, uC, hstarts, A_end, C, hA_end_path, hC, hdisj_end, ?_, ?_, ?_⟩
  · have hAelen : A_end.length = A.length + seg_end.length := Walk.length_append _ _
    omega
  · intro hab_eq
    refine ht0_uA (by_contra fun hM_ne ↦ ?_)
    have := ladder_min_le_s_one hL hmin (by omega)
    have : (f 1).s < (f 0).k := hL.2.2 0 (by omega)
    have := ladder_min_k_le_b hL hmin (t := 0) (by omega); omega
  · intro j hj hw
    rcases hw with hwAe | hwC
    · rw [Walk.mem_support_append_iff] at hwAe; rcases hwAe with hwA | hw_seg
      · rcases hp_idx j hj (Or.inl hwA) with h₁ | ⟨ha_j, _⟩ | h₃
        · exact Or.inl h₁
        · exact Or.inr (Or.inl ⟨ha_j, by omega⟩)
        · exact Or.inr (Or.inr h₃)
      · obtain ⟨j', hj'₁, hj'₂, heq⟩ := (mem_support_subpath_iff p hpLo_le_b hbL.le _).mp hw_seg
        have hjj' := getVert_inj hp (by omega) hj heq; subst hjj'
        exact Or.inr (Or.inl ⟨by omega, hj'₂⟩)
    · rcases hp_idx j hj (Or.inr hwC) with h₁ | ⟨ha_j, _⟩ | h₃
      · exact Or.inl h₁
      · exact Or.inr (Or.inl ⟨ha_j, by omega⟩)
      · exact Or.inr (Or.inr h₃)

private lemma exists_isCycle_of_le_extremal_chords (hconn : G.Connected)
    (hncut : ∀ x : V, ¬ G.IsCutVertex x) {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {N₀ N_L : Finset ℕ} {d a b : ℕ} (hd : 2 ≤ d)
    (hN₀_sub : N₀ ⊆ Finset.Icc 1 a) (hNL_sub : N_L ⊆ Finset.Icc b (p.length - 1))
    (hN₀_card : d ≤ N₀.card) (hNL_card : d ≤ N_L.card)
    (ha_adj : G.Adj u (p.getVert a)) (hb_adj : G.Adj v (p.getVert b))
    (hN₀_adj : ∀ r ∈ N₀, G.Adj u (p.getVert r)) (hNL_adj : ∀ s ∈ N_L, G.Adj v (p.getVert s))
    (ha0 : 0 < a) (hab : a ≤ b) (hbL : b < p.length) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ 2 * d + 1 ≤ c.length := by
  classical
  have hex : ∃ M, ∃ f : ℕ → ExtBridge p, IsLadder p a b M f :=
    exists_isLadder hconn hp ha0 hab hbL hncut
  obtain ⟨f, hL⟩ := Nat.find_spec hex
  have hmin : ∀ M' < Nat.find hex, ∀ f', ¬ IsLadder p a b M' f' := fun M' hlt f' hL' ↦
    Nat.find_min hex hlt ⟨f', hL'⟩
  obtain ⟨uA, uC, hstarts, A, C, hA, hC, hdisj, hAC_len, hab_uA, hp_idx⟩ :=
    exists_disjoint_paths_of_min_ladder hp hab hbL hL hmin
  obtain ⟨U₁, hU₁_path, hU₁_len, hU₁_supp⟩ :=
    hp.exists_isPath_end_block (by omega) hN₀_sub hN₀_card ha_adj hN₀_adj hL.1
  obtain ⟨U₂, hU₂_path, hU₂_len, hU₂_supp⟩ :=
    hp.exists_isPath_end_block_right (f (Nat.find hex)).hk_le hNL_sub hNL_card hb_adj hNL_adj hL.2.1
  obtain ⟨U₁', hU₁'_path, hU₁'_len, hU₁'_supp⟩ :
      ∃ U₁' : G.Walk uA uC, U₁'.IsPath ∧ d ≤ U₁'.length ∧
        ∀ w ∈ U₁'.support, ∃ t ≤ a, p.getVert t = w := by
    rcases hstarts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨U₁.reverse, hU₁_path.reverse, by simpa using hU₁_len,
        fun w hw ↦ hU₁_supp w (by simpa using hw)⟩
    · exact ⟨U₁, hU₁_path, hU₁_len, hU₁_supp⟩
  have hstart_in_left : ∀ {z : V}, z = uA ∨ z = uC ↔ z = p.getVert (f 0).s ∨ z = p.getVert a := by
    intro z; rcases hstarts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hs0_lt_a : (f 0).s < a := hL.1
  have hb_lt_kM : b < (f (Nat.find hex)).k := hL.2.1
  let topPath := A.append U₂
  let botPath := U₁'.append C
  have htop_path : topPath.IsPath := by
    refine isPath_append_of_inter_eq hA hU₂_path fun w hwA hwU₂ ↦ ?_
    obtain ⟨j, hbj, hjL, rfl⟩ := hU₂_supp w hwU₂
    rcases hp_idx j hjL (Or.inl hwA) with hjs | ⟨_, hjb⟩ | hjk
    · omega
    · congr 1; omega
    · exact (hdisj hwA (hjk ▸ C.end_mem_support)).elim
  have hbot_path : botPath.IsPath := by
    refine isPath_append_of_inter_eq hU₁'_path hC fun w hwU₁ hwC ↦ ?_
    obtain ⟨j, hja, rfl⟩ := hU₁'_supp w hwU₁
    have hjs_or_a : p.getVert j = uA ∨ p.getVert j = uC := by
      rw [hstart_in_left]
      rcases hp_idx j (by omega) (Or.inr hwC) with hjs | ⟨haj, _⟩ | hjk
      · exact Or.inl (congrArg p.getVert hjs)
      · exact Or.inr (congrArg p.getVert (by omega))
      · omega
    exact hjs_or_a.elim (fun h_uA ↦ (hdisj (h_uA.symm ▸ A.start_mem_support) hwC).elim) id
  have hinter_tb : ∀ w ∈ topPath.support, w ∈ botPath.support →
      w = uA ∨ w = p.getVert (f (Nat.find hex)).k := by
    intro w htop hbot
    rw [Walk.mem_support_append_iff] at htop hbot
    rcases htop with hwA | hwU₂ <;> rcases hbot with hwU₁ | hwC
    · obtain ⟨j, hja, rfl⟩ := hU₁'_supp w hwU₁
      have hjs_or_a : p.getVert j = uA ∨ p.getVert j = uC := by
        rw [hstart_in_left]
        rcases hp_idx j (by omega) (Or.inl hwA) with hjs | ⟨haj, _⟩ | hjk
        · exact Or.inl (congrArg p.getVert hjs)
        · exact Or.inr (congrArg p.getVert (by omega))
        · omega
      exact hjs_or_a.elim Or.inl fun h_uC ↦ (hdisj hwA (h_uC.symm ▸ C.start_mem_support)).elim
    · exact (hdisj hwA hwC).elim
    · obtain ⟨j₁, hj₁a, rfl⟩ := hU₁'_supp w hwU₁
      obtain ⟨j₂, hbj₂, hj₂L, heq⟩ := hU₂_supp _ hwU₂
      have hjj : j₂ = j₁ := getVert_inj hp hj₂L (by omega) heq
      exact Or.inl ((show j₁ = a by omega) ▸ (hab_uA (by omega)).symm)
    · obtain ⟨j, hbj, hjL, rfl⟩ := hU₂_supp w hwU₂
      rcases hp_idx j hjL (Or.inr hwC) with hjs | ⟨_, hjb⟩ | hjk
      · omega
      · exact (hdisj ((show j = b by omega) ▸ A.end_mem_support) hwC).elim
      · exact Or.inr (congrArg p.getVert hjk)
  let cyc := topPath.append botPath.reverse
  have hcyc : cyc.IsCycle := by
    refine htop_path.isCycle_append hbot_path.reverse (fun w hwt hwb ↦ ?_) (.inl ?_)
    · rcases hinter_tb w (List.mem_of_mem_tail hwt)
          (by simpa using List.mem_of_mem_tail hwb) with rfl | rfl
      · exact htop_path.start_notMem_tail_support hwt
      · exact hbot_path.reverse.start_notMem_tail_support hwb
    · simp only [topPath, Walk.length_append]; omega
  refine ⟨uA, cyc, hcyc, ?_⟩
  simp only [cyc, topPath, botPath, Walk.length_append, Walk.length_reverse]; omega

/-- **Dirac's two-connected circumference theorem ($1952$)**: every finite connected graph `G` on at
least `3` vertices having no cut vertices and minimum degree at least `d ≥ 2` contains a simple
cycle of length at least `min (Fintype.card V) (2 * d)`. -/
theorem exists_isCycle_length_ge_min_of_not_isCutVertex [Fintype V] [DecidableRel G.Adj] {d : ℕ}
    (hn : 3 ≤ Fintype.card V) (hconn : G.Connected) (hncut : ∀ x : V, ¬ G.IsCutVertex x)
    (hd : 2 ≤ d) (hdeg : ∀ v : V, d ≤ G.degree v) :
    ∃ (a : V) (c : G.Walk a a), c.IsCycle ∧ min (Fintype.card V) (2 * d) ≤ c.length := by
  classical
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, v, p, hp, hmax⟩ := exists_longest_isPath G
  let L := p.length
  let N₀ : Finset ℕ := (Finset.Icc 1 L).filter (fun i ↦ G.Adj u (p.getVert i))
  let N_L : Finset ℕ := (Finset.range L).filter (fun j ↦ G.Adj v (p.getVert j))
  have hN₀_card_eq : G.degree u = N₀.card := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_bij (fun i _ ↦ p.getVert i)
      (fun i hi ↦ (mem_neighborFinset G u _).mpr (mem_filter.mp hi).2)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ getVert_inj hp (mem_Icc.mp (mem_filter.mp hi₁).1).2
        (mem_Icc.mp (mem_filter.mp hi₂).1).2 heq) ?_).symm
    intro w hw; rw [mem_neighborFinset] at hw
    obtain ⟨i, rfl, hiL⟩ :=
      Walk.mem_support_iff_exists_getVert.mp (mem_support_of_adj_start_longest hp hmax hw)
    have hi0 : i ≠ 0 := fun h0 ↦ hw.ne (by simp [h0])
    exact ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hiL⟩, hw⟩, rfl⟩
  have hNL_card_eq : G.degree v = N_L.card := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_bij (fun j _ ↦ p.getVert j)
      (fun j hj ↦ (mem_neighborFinset G v _).mpr (mem_filter.mp hj).2)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ getVert_inj hp (mem_range.mp (mem_filter.mp hj₁).1).le
        (mem_range.mp (mem_filter.mp hj₂).1).le heq) ?_).symm
    intro w hw; rw [mem_neighborFinset] at hw
    obtain ⟨j, rfl, hjL⟩ :=
      Walk.mem_support_iff_exists_getVert.mp (mem_support_of_adj_end_longest hp hmax hw)
    have hj_ne : j ≠ L := fun hL ↦ hw.ne (by simp [hL, L])
    exact ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), hw⟩, rfl⟩
  have hN₀_card : d ≤ N₀.card := hN₀_card_eq ▸ hdeg u
  have hNL_card : d ≤ N_L.card := hNL_card_eq ▸ hdeg v
  have hL_ge : d ≤ L := (hN₀_card.trans (card_filter_le _ _)).trans_eq (by simp [Nat.card_Icc])
  by_cases huv : G.Adj u v
  · let c : G.Walk v v := Walk.cons huv.symm p
    have hc : c.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simpa [c] using hp, by simp only [c, Walk.length_cons]; omega⟩
    have hsupp : ∀ z, z ∈ c.support ↔ z ∈ p.support := fun z ↦ by
      simp only [c, Walk.support_cons, List.mem_cons]
      exact ⟨fun h ↦ h.elim (fun hz ↦ hz ▸ p.end_mem_support) id, Or.inr⟩
    exact ⟨v, c, hc, (Nat.min_le_left _ _).trans
      (card_eq_of_longest_isPath_cycle hconn hp hc rfl hsupp hmax).le⟩
  · by_cases hcross : ∃ s < L, s + 1 ∈ N₀ ∧ s ∈ N_L
    · obtain ⟨s, hsL, hsN₀, hsNL⟩ := hcross
      have hadjU : G.Adj u (p.getVert (s + 1)) := (mem_filter.mp hsN₀).2
      have hadjV : G.Adj v (p.getVert s) := (mem_filter.mp hsNL).2
      have hs0 : 0 < s := by
        by_contra h0; rw [show s = 0 by omega, Walk.getVert_zero] at hadjV; exact huv hadjV.symm
      have hs1_lt : s + 1 < L := by
        by_contra hge
        rw [show s + 1 = L by omega, show p.getVert L = v from Walk.getVert_length p] at hadjU
        exact huv hadjU
      obtain ⟨w, c, hc, hclen, hcsupp⟩ :=
        exists_isCycle_of_crossing_chords hp hs0 (Nat.lt_succ_self s) hs1_lt hadjU hadjV
      have hsupp_c : ∀ z, z ∈ c.support ↔ z ∈ p.support := fun z ↦ by
        rw [hcsupp, Walk.mem_support_iff_exists_getVert]
        refine ⟨?_, ?_⟩
        · rintro (⟨t, hts, rfl⟩ | ⟨t, _, htL, rfl⟩)
          · exact ⟨t, rfl, by omega⟩
          · exact ⟨t, rfl, htL⟩
        · rintro ⟨t, rfl, htL⟩
          exact if hts : t ≤ s then Or.inl ⟨t, hts, rfl⟩ else Or.inr ⟨t, by omega, htL, rfl⟩
      exact ⟨w, c, hc, (Nat.min_le_left _ _).trans
        (card_eq_of_longest_isPath_cycle hconn hp hc (by omega) hsupp_c hmax).le⟩
    · push Not at hcross
      have hN₀_sub_all : N₀ ⊆ Finset.Icc 1 (L - 1) := fun r hr ↦ by
        obtain ⟨hr_Icc, hadj⟩ := mem_filter.mp hr
        have hr_ne : r ≠ L := fun h ↦ huv (by simpa [h, L] using hadj)
        exact mem_Icc.mpr ⟨(mem_Icc.mp hr_Icc).1, by have := (mem_Icc.mp hr_Icc).2; omega⟩
      have hNL_sub_all : N_L ⊆ Finset.Icc 1 (L - 1) := fun s hs ↦ by
        obtain ⟨hs_rg, hadj⟩ := mem_filter.mp hs
        have hs_ne : s ≠ 0 := fun h ↦ huv (by simpa [h] using hadj.symm)
        exact mem_Icc.mpr ⟨by omega, by have := mem_range.mp hs_rg; omega⟩
      have hN₀_ne : N₀.Nonempty := card_pos.mp (by omega)
      have hNL_ne : N_L.Nonempty := card_pos.mp (by omega)
      let a := N₀.max' hN₀_ne
      let b := N_L.min' hNL_ne
      have ha_mem : a ∈ N₀ := max'_mem N₀ hN₀_ne
      have hb_mem : b ∈ N_L := min'_mem N_L hNL_ne
      rcases lt_or_ge b a with hba | hab
      · obtain ⟨w, c, hc, hlen⟩ :=
          exists_isCycle_of_lt_extremal_chords hp hN₀_sub_all hNL_sub_all hN₀_card hNL_card
            (fun r hr ↦ (mem_filter.mp hr).2) (fun s hs ↦ (mem_filter.mp hs).2)
            (fun s hsL ⟨h₁, h₂⟩ ↦ hcross s hsL h₁ h₂) ha_mem hb_mem (fun s hs ↦ min'_le N_L s hs)
            hba
        exact ⟨w, c, hc, (Nat.min_le_right _ _).trans hlen⟩
      · obtain ⟨w, c, hc, hlen⟩ :=
          exists_isCycle_of_le_extremal_chords hconn hncut hp hd
            (fun r hr ↦ mem_Icc.mpr ⟨(mem_Icc.mp (hN₀_sub_all hr)).1, le_max' N₀ r hr⟩)
            (fun s hs ↦ mem_Icc.mpr ⟨min'_le N_L s hs, (mem_Icc.mp (hNL_sub_all hs)).2⟩)
            hN₀_card hNL_card (mem_filter.mp ha_mem).2 (mem_filter.mp hb_mem).2
            (fun r hr ↦ (mem_filter.mp hr).2) (fun s hs ↦ (mem_filter.mp hs).2)
            (by have := (mem_Icc.mp (hN₀_sub_all ha_mem)).1; omega) hab
            (by have := (mem_Icc.mp (hNL_sub_all hb_mem)).2; omega)
        exact ⟨w, c, hc, (Nat.min_le_right _ _).trans (by omega)⟩

/-- **Dirac's two-connected circumference theorem** (`IsVertexConnected 2` form): every finite
`2`-vertex-connected graph of minimum degree at least `d ≥ 2` contains a simple cycle of length at
least `min (Fintype.card V) (2 * d)`. -/
theorem IsVertexConnected.exists_isCycle_length_ge_min [Fintype V] [DecidableRel G.Adj] {d : ℕ}
    (h2 : G.IsVertexConnected 2) (hd : 2 ≤ d) (hdeg : ∀ v : V, d ≤ G.degree v) :
    ∃ (a : V) (c : G.Walk a a), c.IsCycle ∧ min (Fintype.card V) (2 * d) ≤ c.length := by
  obtain ⟨hcard, hconn, hncut⟩ := isVertexConnected_two_iff.mp h2
  rw [ENat.card_eq_coe_fintype_card] at hcard
  exact exists_isCycle_length_ge_min_of_not_isCutVertex (by exact_mod_cast hcard) hconn hncut hd
    hdeg

end DiracTwoConnected

/-! ### Erdős–Gallai 1959 circumference / long-cycle theorem -/

section ErdosGallaiCycles

variable {V : Type*}

private lemma ncard_edgeSet_le_add_induce [Finite V] (G : SimpleGraph V) (A B : Set V)
    (hcov : ∀ ⦃u w : V⦄, G.Adj u w → (u ∈ A ∧ w ∈ A) ∨ (u ∈ B ∧ w ∈ B)) :
    G.edgeSet.ncard ≤ (G.induce A).edgeSet.ncard + (G.induce B).edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  rw [Set.ncard_eq_toFinset_card' G.edgeSet, Set.ncard_eq_toFinset_card' _,
    Set.ncard_eq_toFinset_card' _]
  change G.edgeFinset.card ≤ (G.induce A).edgeFinset.card + (G.induce B).edgeFinset.card
  let EA : Finset (Sym2 V) := (G.induce A).edgeFinset.image (Sym2.map Subtype.val)
  let EB : Finset (Sym2 V) := (G.induce B).edgeFinset.image (Sym2.map Subtype.val)
  have hsub : G.edgeFinset ⊆ EA ∪ EB := fun e he ↦ by
    rw [mem_edgeFinset] at he; rcases e with ⟨u, w⟩
    rcases hcov he with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · exact mem_union_left _ (mem_image.mpr ⟨s(⟨u, hu⟩, ⟨w, hw⟩), by simpa using he, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨s(⟨u, hu⟩, ⟨w, hw⟩), by simpa using he, rfl⟩)
  exact (card_le_card hsub).trans ((card_union_le EA EB).trans
    (Nat.add_le_add card_image_le card_image_le))

private lemma ncard_edgeSet_le_induce_ne_add_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    G.edgeSet.ncard ≤ (G.induce {y : V | y ≠ x}).edgeSet.ncard + G.degree x := by
  classical
  rw [Set.ncard_eq_toFinset_card' G.edgeSet, Set.ncard_eq_toFinset_card' _,
    ← card_neighborFinset_eq_degree]
  change G.edgeFinset.card ≤
    (G.induce {y : V | y ≠ x}).edgeFinset.card + (G.neighborFinset x).card
  let ES : Finset (Sym2 V) := (G.induce {y : V | y ≠ x}).edgeFinset.image (Sym2.map Subtype.val)
  let EX : Finset (Sym2 V) := (G.neighborFinset x).image (fun y ↦ s(x, y))
  have hsub : G.edgeFinset ⊆ ES ∪ EX := fun e he ↦ by
    rw [mem_edgeFinset] at he; rcases e with ⟨a, b⟩
    by_cases hax : a = x
    · exact mem_union_right _ (mem_image.mpr ⟨b, (mem_neighborFinset G x b).mpr (hax ▸ he),
        by simp [hax]⟩)
    · by_cases hbx : b = x
      · exact mem_union_right _ (mem_image.mpr ⟨a, (mem_neighborFinset G x a).mpr (hbx ▸ he.symm),
          by simp [hbx, Sym2.eq_swap]⟩)
      · exact mem_union_left _ (mem_image.mpr ⟨s(⟨a, hax⟩, ⟨b, hbx⟩), by simpa using he, rfl⟩)
  exact (card_le_card hsub).trans ((card_union_le ES EX).trans
    (Nat.add_le_add card_image_le card_image_le))

private lemma exists_cutVertex_cover [Fintype V] {G : SimpleGraph V} {x : V}
    (hx : G.IsCutVertex x) :
    ∃ (V₁ V₂ : Set V) (_ : Fintype V₁) (_ : Fintype V₂), Nonempty V₁ ∧ Nonempty V₂ ∧
      2 ≤ Fintype.card V₁ ∧ Fintype.card V₁ < Fintype.card V ∧
      2 ≤ Fintype.card V₂ ∧ Fintype.card V₂ < Fintype.card V ∧
      Fintype.card V₁ + Fintype.card V₂ = Fintype.card V + 1 ∧
      ∀ ⦃a b : V⦄, G.Adj a b → (a ∈ V₁ ∧ b ∈ V₁) ∨ (a ∈ V₂ ∧ b ∈ V₂) := by
  classical
  obtain ⟨u, w, hux, hwx, _, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hx
  let S : Set V := {y : V | y ≠ x}
  let G' := G.induce S
  let u' : S := ⟨u, hux⟩
  let w' : S := ⟨w, hwx⟩
  have hnot_reach : ¬ G'.Reachable u' w' := fun ⟨q⟩ ↦ by
    have hxp : x ∈ (q.map (Embedding.induce S).toHom).support := hall _
    rw [Walk.support_map, List.mem_map] at hxp
    rcases hxp with ⟨⟨z, hzx⟩, _, hzx_eq⟩; exact hzx hzx_eq
  let C' := G'.connectedComponentMk u'
  have hu'C : u' ∈ C'.supp := rfl
  have hw'C : w' ∉ C'.supp := fun hwC ↦ hnot_reach (C'.reachable_of_mem_supp hu'C hwC)
  let V₁ : Set V := {y : V | y = x ∨ ∃ hy : y ≠ x, (⟨y, hy⟩ : S) ∈ C'.supp}
  let V₂ : Set V := {y : V | y = x ∨ ∃ hy : y ≠ x, (⟨y, hy⟩ : S) ∉ C'.supp}
  have hxV₁ : x ∈ V₁ := Or.inl rfl
  have hxV₂ : x ∈ V₂ := Or.inl rfl
  have hw_not_V₁ : w ∉ V₁ := fun h ↦ h.elim hwx fun ⟨_, hwC⟩ ↦ hw'C hwC
  have hu_not_V₂ : u ∉ V₂ := fun h ↦ h.elim hux fun ⟨_, huC⟩ ↦ huC hu'C
  refine ⟨V₁, V₂, inferInstance, inferInstance, ⟨⟨x, hxV₁⟩⟩, ⟨⟨x, hxV₂⟩⟩,
    Fintype.one_lt_card_iff.mpr ⟨⟨x, hxV₁⟩, ⟨u, Or.inr ⟨hux, hu'C⟩⟩,
      fun h ↦ hux (congrArg Subtype.val h).symm⟩,
    Fintype.card_subtype_lt hw_not_V₁,
    Fintype.one_lt_card_iff.mpr ⟨⟨x, hxV₂⟩, ⟨w, Or.inr ⟨hwx, hw'C⟩⟩,
      fun h ↦ hwx (congrArg Subtype.val h).symm⟩,
    Fintype.card_subtype_lt hu_not_V₂, ?_, ?_⟩
  · have hunion : V₁.toFinset ∪ V₂.toFinset = Finset.univ := by
      ext y; simp only [mem_union, Set.mem_toFinset, mem_univ, iff_true, V₁, V₂, Set.mem_ofPred_eq]
      exact if hyx : y = x then Or.inl (Or.inl hyx)
        else if hyC : (⟨y, hyx⟩ : S) ∈ C'.supp then Or.inl (Or.inr ⟨hyx, hyC⟩)
        else Or.inr (Or.inr ⟨hyx, hyC⟩)
    have hinter : V₁.toFinset ∩ V₂.toFinset = {x} := by
      ext y; simp only [mem_inter, Set.mem_toFinset, mem_singleton, V₁, V₂, Set.mem_ofPred_eq]
      refine ⟨?_, fun hy ↦ ⟨Or.inl hy, Or.inl hy⟩⟩
      rintro ⟨hy₁ | ⟨_, hyC⟩, hy₂ | ⟨_, hnyC⟩⟩
      · exact hy₁
      · exact hy₁
      · exact hy₂
      · exact (hnyC hyC).elim
    have hadd := card_union_add_card_inter V₁.toFinset V₂.toFinset
    rw [hunion, hinter, card_univ, card_singleton, Set.toFinset_card, Set.toFinset_card] at hadd
    exact hadd.symm
  · intro a b hab
    by_cases hax : a = x
    · exact if hbx : b = x then Or.inl ⟨hax ▸ hxV₁, hbx ▸ hxV₁⟩
        else if hbC : (⟨b, hbx⟩ : S) ∈ C'.supp then Or.inl ⟨hax ▸ hxV₁, Or.inr ⟨hbx, hbC⟩⟩
        else Or.inr ⟨hax ▸ hxV₂, Or.inr ⟨hbx, hbC⟩⟩
    · by_cases hbx : b = x
      · exact if haC : (⟨a, hax⟩ : S) ∈ C'.supp then Or.inl ⟨Or.inr ⟨hax, haC⟩, hbx ▸ hxV₁⟩
          else Or.inr ⟨Or.inr ⟨hax, haC⟩, hbx ▸ hxV₂⟩
      · have hiff := C'.mem_supp_congr_adj (show G'.Adj ⟨a, hax⟩ ⟨b, hbx⟩ from hab)
        exact if haC : (⟨a, hax⟩ : S) ∈ C'.supp then
            Or.inl ⟨Or.inr ⟨hax, haC⟩, Or.inr ⟨hbx, hiff.mp haC⟩⟩
          else Or.inr ⟨Or.inr ⟨hax, haC⟩, Or.inr ⟨hbx, fun hbC ↦ haC (hiff.mpr hbC)⟩⟩

private lemma isLongCycleFree_two_mul_ncard_edgeSet_le_aux (n : ℕ) :
    ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) {k : ℕ},
      Fintype.card V = n → 3 ≤ k → G.IsLongCycleFree k →
      2 * G.edgeSet.ncard ≤ (k - 1) * (Fintype.card V - 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ G k hn hk hG
    classical
    have hn_pos : 1 ≤ n := hn ▸ Fintype.card_pos
    by_cases hnk : n ≤ k - 1
    · rw [Set.ncard_eq_toFinset_card' G.edgeSet]
      change 2 * G.edgeFinset.card ≤ (k - 1) * (Fintype.card V - 1)
      calc 2 * G.edgeFinset.card = ∑ v : V, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
        _ ≤ ∑ _v : V, (Fintype.card V - 1) :=
            Finset.sum_le_sum fun v _ ↦ by have := G.degree_lt_card_verts v; omega
        _ = n * (Fintype.card V - 1) := by simp [hn]
        _ ≤ (k - 1) * (Fintype.card V - 1) := Nat.mul_le_mul_right _ hnk
    · have hkn : k ≤ n := by omega
      by_cases hconn : G.Connected
      · by_cases hcut : ∃ x : V, G.IsCutVertex x
        · obtain ⟨x, hx⟩ := hcut
          obtain ⟨V₁, V₂, _, _, hne₁, hne₂, hcard₁_ge, hcard₁_lt, hcard₂_ge, hcard₂_lt,
            hcard_sum, hcov⟩ := exists_cutVertex_cover hx
          have hedge := ncard_edgeSet_le_add_induce G V₁ V₂ hcov
          have hih₁ := ih (Fintype.card V₁) (hn ▸ hcard₁_lt) (G.induce V₁) rfl hk (hG.induce V₁)
          have hih₂ := ih (Fintype.card V₂) (hn ▸ hcard₂_lt) (G.induce V₂) rfl hk (hG.induce V₂)
          calc 2 * G.edgeSet.ncard
              ≤ 2 * (G.induce V₁).edgeSet.ncard + 2 * (G.induce V₂).edgeSet.ncard := by omega
            _ ≤ (k - 1) * (Fintype.card V₁ - 1) + (k - 1) * (Fintype.card V₂ - 1) :=
              Nat.add_le_add hih₁ hih₂
            _ = (k - 1) * ((Fintype.card V₁ - 1) + (Fintype.card V₂ - 1)) :=
              (Nat.mul_add _ _ _).symm
            _ = (k - 1) * (Fintype.card V - 1) := by congr 1; omega
        · push Not at hcut
          by_cases hlow : ∃ x : V, 2 * G.degree x ≤ k - 1
          · obtain ⟨x, hx⟩ := hlow
            let S : Set V := {y : V | y ≠ x}
            have hcardS : Fintype.card S = Fintype.card V - 1 := by
              rw [Fintype.card_of_subtype (Finset.univ.erase x) (by simp [S]),
                card_erase_of_mem (mem_univ x), card_univ]
            have hneS : Nonempty S := Fintype.card_pos_iff.mp (by omega)
            have hihS := ih (Fintype.card S) (by omega) (G.induce S) rfl hk (hG.induce S)
            have hedge : G.edgeSet.ncard ≤ (G.induce S).edgeSet.ncard + G.degree x :=
              ncard_edgeSet_le_induce_ne_add_degree G x
            calc 2 * G.edgeSet.ncard
                ≤ 2 * (G.induce S).edgeSet.ncard + 2 * G.degree x := by omega
              _ ≤ (k - 1) * (Fintype.card S - 1) + (k - 1) := Nat.add_le_add hihS hx
              _ = (k - 1) * ((Fintype.card S - 1) + 1) := (Nat.mul_add_one _ _).symm
              _ = (k - 1) * (Fintype.card V - 1) := by congr 1; omega
          · push Not at hlow; exfalso
            let d := (k + 1) / 2
            obtain ⟨a, c, hc, hclen⟩ :=
              exists_isCycle_length_ge_min_of_not_isCutVertex (d := d) (by omega) hconn hcut
                (by omega) (fun v ↦ by have := hlow v; omega)
            have hlt : c.length < k := (isLongCycleFree_def G k).mp hG c hc
            have hmin_ge : k ≤ min (Fintype.card V) (2 * d) := le_min (by omega) (by omega)
            omega
      · obtain ⟨x, y, hxy⟩ : ∃ x y : V, ¬ G.Reachable x y := by
          by_contra hall; push Not at hall; exact hconn ⟨hall⟩
        let C := G.connectedComponentMk x
        let A : Set V := C.supp
        let B : Set V := Aᶜ
        have hxA : x ∈ A := rfl
        have hyB : y ∈ B := fun hyA ↦ hxy (C.reachable_of_mem_supp hxA hyA)
        have hneA : Nonempty A := ⟨⟨x, hxA⟩⟩
        have hneB : Nonempty B := ⟨⟨y, hyB⟩⟩
        have hcardA_lt : Fintype.card A < n := hn ▸ Fintype.card_subtype_lt (show y ∉ A from hyB)
        have hcardB_lt : Fintype.card B < n :=
          hn ▸ Fintype.card_subtype_lt (show x ∉ B from fun h ↦ h hxA)
        have hcard_sum : Fintype.card A + Fintype.card B = n := by
          have hadd := card_add_card_compl A.toFinset
          have hc : A.toFinsetᶜ = B.toFinset := by ext z; simp [B]
          rw [hc, Set.toFinset_card, Set.toFinset_card, hn] at hadd; exact hadd
        have hcov : ∀ ⦃u w : V⦄, G.Adj u w → (u ∈ A ∧ w ∈ A) ∨ (u ∈ B ∧ w ∈ B) := fun u w huw ↦
          if huA : u ∈ A then Or.inl ⟨huA, (C.mem_supp_congr_adj huw).mp huA⟩
          else Or.inr ⟨huA, fun hwA ↦ huA ((C.mem_supp_congr_adj huw).mpr hwA)⟩
        have hedge := ncard_edgeSet_le_add_induce G A B hcov
        have hihA := ih (Fintype.card A) hcardA_lt (G.induce A) rfl hk (hG.induce A)
        have hihB := ih (Fintype.card B) hcardB_lt (G.induce B) rfl hk (hG.induce B)
        have hA_pos : 1 ≤ Fintype.card A := Fintype.card_pos
        have hB_pos : 1 ≤ Fintype.card B := Fintype.card_pos
        calc 2 * G.edgeSet.ncard
            ≤ 2 * (G.induce A).edgeSet.ncard + 2 * (G.induce B).edgeSet.ncard := by omega
          _ ≤ (k - 1) * (Fintype.card A - 1) + (k - 1) * (Fintype.card B - 1) :=
            Nat.add_le_add hihA hihB
          _ = (k - 1) * ((Fintype.card A - 1) + (Fintype.card B - 1)) :=
            (Nat.mul_add _ _ _).symm
          _ ≤ (k - 1) * (Fintype.card V - 1) := Nat.mul_le_mul_left _ (by omega)

/-- **Erdős–Gallai long-cycle theorem ($1959$)** (integer form): every nonempty finite graph `G`
having no cycle of length at least `k` (`3 ≤ k`) satisfies
`2 * |E(G)| ≤ (k - 1) * (|V(G)| - 1)`. -/
theorem IsLongCycleFree.two_mul_card_edgeFinset_le [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hk : 3 ≤ k) (hG : G.IsLongCycleFree k) :
    2 * G.edgeFinset.card ≤ (k - 1) * (Fintype.card V - 1) := by
  have hncard : G.edgeFinset.card = G.edgeSet.ncard := by
    classical rw [Set.ncard_eq_toFinset_card' G.edgeSet]; congr 1
  rw [hncard]
  exact isLongCycleFree_two_mul_ncard_edgeSet_le_aux (Fintype.card V) G rfl hk hG

/-- **Erdős–Gallai long-cycle theorem ($1959$)** (real form): every nonempty finite graph `G`
having no cycle of length at least `k` (`3 ≤ k`) has at most
`((k - 1) * (|V(G)| - 1)) / 2` edges. -/
theorem IsLongCycleFree.card_edgeFinset_le [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hk : 3 ≤ k) (hG : G.IsLongCycleFree k) :
    (G.edgeFinset.card : ℝ) ≤ ((k : ℝ) - 1) * ((Fintype.card V : ℝ) - 1) / 2 := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have h : (2 * G.edgeFinset.card : ℝ) ≤
      ((k - 1 : ℕ) : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) := by
    exact_mod_cast hG.two_mul_card_edgeFinset_le hk
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hpos, Nat.cast_one] at h; linarith

/-- Contrapositive integer form of the **Erdős–Gallai long-cycle theorem**: if a nonempty finite
graph `G` satisfies `(k - 1) * (|V(G)| - 1) < 2 * |E(G)|` (`3 ≤ k`), then `G` contains a copy of
`cycleGraph i` for some `i ≥ k`. -/
theorem exists_cycleGraph_isContained_of_lt_two_mul_card_edgeFinset [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} (hk : 3 ≤ k)
    (hlt : (k - 1) * (Fintype.card V - 1) < 2 * G.edgeFinset.card) :
    ∃ i ≥ k, cycleGraph i ⊑ G := by
  by_contra hnone
  have hfree : G.IsLongCycleFree k :=
    (isLongCycleFree_iff_forall_free_cycleGraph hk).mpr fun i hi hcont ↦ hnone ⟨i, hi, hcont⟩
  exact hlt.not_ge (hfree.two_mul_card_edgeFinset_le hk)

/-- Contrapositive real form of the **Erdős–Gallai long-cycle theorem**: if a nonempty finite
graph `G` has strictly more than `((k - 1) * (|V(G)| - 1)) / 2` edges (`3 ≤ k`), then `G` contains
a copy of `cycleGraph i` for some `i ≥ k`. -/
theorem exists_cycleGraph_isContained_of_lt_card_edgeFinset [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} (hk : 3 ≤ k)
    (hlt : ((k : ℝ) - 1) * ((Fintype.card V : ℝ) - 1) / 2 < (G.edgeFinset.card : ℝ)) :
    ∃ i ≥ k, cycleGraph i ⊑ G := by
  by_contra hnone
  have hfree : G.IsLongCycleFree k :=
    (isLongCycleFree_iff_forall_free_cycleGraph hk).mpr fun i hi hcont ↦ hnone ⟨i, hi, hcont⟩
  exact hlt.not_ge (hfree.card_edgeFinset_le hk)

end ErdosGallaiCycles

/-! ### Sharpness and cut-vertex counterexample witnesses -/

section SharpnessWitnesses

/-- Sharpness on `Fin 3` at `k = 4`: the triangle `K_3` is `IsLongCycleFree 4` and attains exact
equality `2 * |E(K_3)| = (4 - 1) * (3 - 1) = 6`. -/
theorem isLongCycleFree_four_and_eq_bound_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsLongCycleFree 4 ∧
      2 * (⊤ : SimpleGraph (Fin 3)).edgeFinset.card =
        (4 - 1) * (Fintype.card (Fin 3) - 1) := by
  refine ⟨(isLongCycleFree_def _ 4).mpr fun u c hc ↦ ?_, by decide⟩
  have hp : c.dropLast.IsPath := (Walk.isCycle_iff_isPath_dropLast_and_le_length.mp hc).1
  have hcard : c.dropLast.support.toFinset.card ≤ Fintype.card (Fin 3) := card_le_univ _
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, Walk.length_dropLast,
    Fintype.card_fin] at hcard
  have := hc.three_le_length; omega

private def starFinFour : SimpleGraph (Fin 4) where
  Adj x y := x ≠ y ∧ (x = 0 ∨ y = 0)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance instDecidableRelStarFinFourAdj : DecidableRel starFinFour.Adj := fun _ _ ↦ by
  dsimp [starFinFour]; infer_instance

/-- Sharpness on `Fin 4` at `k = 3`: the star `K_{1, 3}` is connected, `IsLongCycleFree 3`
(acyclic), and attains exact equality `2 * |E(G)| = (3 - 1) * (4 - 1) = 6`. -/
theorem exists_connected_isLongCycleFree_three_eq_bound_fin_four :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsLongCycleFree 3 ∧
        2 * G.edgeFinset.card = (3 - 1) * (Fintype.card (Fin 4) - 1) := by
  have hreach0 : ∀ v : Fin 4, starFinFour.Reachable 0 v := fun v ↦
    if hv : v = 0 then hv ▸ Reachable.rfl
    else Adj.reachable (G := starFinFour) ⟨Ne.symm hv, Or.inl rfl⟩
  have hpf : starFinFour.IsPathGraphFree 3 :=
    (isPathGraphFree_def starFinFour 3).mpr fun _ _ p hp ↦ by
      match p with
      | .nil | .cons _ .nil | .cons _ (.cons _ .nil) => simp
      | .cons h₁ (.cons h₂ (.cons h₃ q)) =>
        exfalso
        have hnd := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        rcases h₁.2 with rfl | rfl
        · rcases h₂.2 with h0 | rfl
          · exact h₁.1 h0.symm
          · exact hnd.1.2.1 rfl
        · rcases h₃.2 with rfl | rfl
          · exact h₂.1 rfl
          · exact hnd.2.1.2 q.start_mem_support
  have hno_tri : ∀ a b d : Fin 4,
      starFinFour.Adj a b → starFinFour.Adj b d → starFinFour.Adj d a → False := by decide
  have hcf : starFinFour.IsLongCycleFree 3 :=
    (isLongCycleFree_def starFinFour 3).mpr fun u c hc ↦ by
      exfalso
      have h4 : c.length < 4 := (isLongCycleFree_def starFinFour 4).mp hpf.isLongCycleFree c hc
      have h3 : 3 ≤ c.length := hc.three_le_length
      have hlen3 : c.length = 3 := by omega
      match c with
      | .cons h₁ (.cons h₂ (.cons h₃ .nil)) => exact hno_tri _ _ _ h₁ h₂ h₃
      | .cons _ (.cons _ (.cons _ (.cons _ _))) => simp only [Walk.length_cons] at hlen3; omega
  exact ⟨starFinFour, inferInstance,
    { preconnected := fun x y ↦ (hreach0 x).symm.trans (hreach0 y), nonempty := ⟨0⟩ },
    hcf, by decide⟩

private def bowtieFinFive : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u.1 ≤ 2 ∧ v.1 ≤ 2) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance instDecidableRelBowtieFinFiveAdj : DecidableRel bowtieFinFive.Adj := fun _ _ ↦ by
  dsimp [bowtieFinFive]; infer_instance

private lemma bowtieFinFive_two_mem_support {a b : Fin 5} (q : bowtieFinFive.Walk a b)
    (ha : a.1 < 2) (hb : 2 < b.1) : (2 : Fin 5) ∈ q.support := by
  induction q with
  | nil => omega
  | @cons a m b ham rest ih =>
    by_cases hm2 : m = 2
    · subst hm2; exact List.mem_cons_of_mem _ rest.start_mem_support
    · have hm_lt : m.1 < 2 := by
        rcases ham.2 with ⟨_, hm⟩ | ⟨ha2, _⟩
        · have : m.1 ≠ 2 := fun h ↦ hm2 (Fin.ext h); omega
        · omega
      exact List.mem_cons_of_mem _ (ih hm_lt hb)

/-- Sharpness and cut-vertex counterexample on `Fin 5` at `k = 4`, `d = 2`: the bowtie graph of
two triangles sharing a cut vertex is connected, has minimum degree `2`, has a cut vertex, is
`IsLongCycleFree 4` (so every cycle has length `< min 5 (2 * 2) = 4`, showing that the
no-cut-vertex hypothesis cannot be dropped in
`SimpleGraph.exists_isCycle_length_ge_min_of_not_isCutVertex`), and attains exact equality
`2 * |E(G)| = (4 - 1) * (5 - 1) = 12`. -/
theorem exists_connected_cutVertex_isLongCycleFree_four_eq_bound_fin_five :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj),
      G.Connected ∧ (∃ x : Fin 5, G.IsCutVertex x) ∧
        (∀ v : Fin 5, 2 ≤ G.degree v) ∧ G.IsLongCycleFree 4 ∧
        2 * G.edgeFinset.card = (4 - 1) * (Fintype.card (Fin 5) - 1) := by
  have hto2 : ∀ x : Fin 5, bowtieFinFive.Reachable x 2 := fun x ↦
    if hx : x = 2 then hx ▸ Reachable.rfl else Adj.reachable (G := bowtieFinFive) ⟨hx, by omega⟩
  have hconn : bowtieFinFive.Connected :=
    { preconnected := fun x y ↦ (hto2 x).trans (hto2 y).symm, nonempty := ⟨2⟩ }
  have hcut : bowtieFinFive.IsCutVertex 2 :=
    isCutVertex_iff_exists_forall_walk_mem_support.mpr
      ⟨0, 4, by decide, by decide, (hto2 0).trans (hto2 4).symm,
        fun p ↦ bowtieFinFive_two_mem_support p (by decide) (by decide)⟩
  have hcf : bowtieFinFive.IsLongCycleFree 4 :=
    (isLongCycleFree_def bowtieFinFive 4).mpr fun u c hc ↦ by
      by_contra hnotlt
      have hlen4 : 4 ≤ c.length := Nat.le_of_not_lt hnotlt
      have hp : c.dropLast.IsPath := (Walk.isCycle_iff_isPath_dropLast_and_le_length.mp hc).1
      let S : Finset (Fin 5) := c.dropLast.support.toFinset
      have hS_card : 4 ≤ S.card := by
        rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, Walk.length_dropLast]
        omega
      have hS_sub_c : ∀ z ∈ S, z ∈ c.support := fun z hz ↦ by
        have hsupp : c.support = c.dropLast.support ++ [u] := by
          rw [Walk.support_dropLast hc.not_nil, Walk.dropLast_support_concat]
        rw [hsupp, List.mem_append]; exact Or.inl (List.mem_toFinset.mp hz)
      obtain ⟨x, hxS, hx_lt⟩ : ∃ x ∈ S, x.1 < 2 := by
        by_contra hno; push Not at hno
        have hsub : S ⊆ ({2, 3, 4} : Finset (Fin 5)) := fun z hz ↦ by
          have := hno z hz; fin_cases z <;> simp_all
        have hle := card_le_card hsub
        have : ({2, 3, 4} : Finset (Fin 5)).card = 3 := by decide
        omega
      obtain ⟨y, hyS, hy_gt⟩ : ∃ y ∈ S, 2 < y.1 := by
        by_contra hno; push Not at hno
        have hsub : S ⊆ ({0, 1, 2} : Finset (Fin 5)) := fun z hz ↦ by
          have := hno z hz; fin_cases z <;> simp_all
        have hle := card_le_card hsub
        have : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
        omega
      let c' := c.rotate x (hS_sub_c x hxS)
      have hc' : c'.IsCycle := hc.rotate (hS_sub_c x hxS)
      have hyc' : y ∈ c'.support :=
        (Walk.mem_support_rotate_iff c x (hS_sub_c x hxS)).mpr (hS_sub_c y hyS)
      let W₁ := c'.takeUntil y hyc'
      let W₂ := c'.dropUntil y hyc'
      have h2_W₁ : (2 : Fin 5) ∈ W₁.support := bowtieFinFive_two_mem_support W₁ hx_lt hy_gt
      have h2_W₂ : (2 : Fin 5) ∈ W₂.support := by
        simpa using bowtieFinFive_two_mem_support W₂.reverse hx_lt hy_gt
      have h2_tl₁ : (2 : Fin 5) ∈ W₁.support.tail :=
        (List.mem_cons.mp (Walk.cons_tail_support W₁ ▸ h2_W₁)).resolve_left
          (fun h ↦ by rw [← h] at hx_lt; simp at hx_lt)
      have h2_tl₂ : (2 : Fin 5) ∈ W₂.support.tail :=
        (List.mem_cons.mp (Walk.cons_tail_support W₂ ▸ h2_W₂)).resolve_left
          (fun h ↦ by rw [← h] at hy_gt; simp at hy_gt)
      have hnd : c'.support.tail.Nodup := hc'.support_nodup
      rw [← Walk.take_spec c' hyc', Walk.tail_support_append] at hnd
      exact List.disjoint_of_nodup_append hnd h2_tl₁ h2_tl₂
  exact ⟨bowtieFinFive, inferInstance, hconn, ⟨2, hcut⟩, by decide, hcf, by decide⟩

end SharpnessWitnesses

end SimpleGraph
