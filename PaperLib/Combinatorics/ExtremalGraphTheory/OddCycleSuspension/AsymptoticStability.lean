module

public import PaperLib.Combinatorics.ExtremalGraphTheory.OddCycleSuspension.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.OddCycleSuspension.CorePathParity
import PaperLib.Combinatorics.ExtremalGraphTheory.OddCycleSuspension.SpectralBound

/-!
# Asymptotic Strong Edge Stability for Odd-Cycle-Free Graphs

Proves the asymptotic form of the Zou–Li–Peng strong edge-stability theorem for
`cycleGraph (2 * ℓ + 1)`-free finite simple graphs in Lean under standard Lean axioms.

## Main results

* `exists_isBipartiteCoreSuspension_or_isSuspendedTuranClique_of_free_cycleGraph_odd`
  (in `PaperLib.SimpleGraph`): for `2 ≤ ℓ` and `2 ≤ r ≤ 2 * ℓ - 1`, every sufficiently large
  `cycleGraph (2 * ℓ + 1)`-free finite simple graph `G` with at least
  `(Fintype.card V - r) ^ 2 / 4 + (r + 1).choose 2` edges belongs to
  `IsBipartiteCoreSuspension (r + 1)` or `IsSuspendedTuranClique (r + 1)`.

## References

* Z. Yan and Y. Peng, *A strong structural stability of $C_{2k+1}$-free graphs*,
  J. Graph Theory **112** (2026), 151–160.
* L. Zou, Y. Li, and Y. Peng, *Strong spectral stabilities for $C_{2k+1}$-free graphs*,
  arXiv:2508.13643 (2025), Theorem 2.1.
-/

public section

namespace PaperLib

namespace SimpleGraph

open Finset _root_.SimpleGraph

/-! ### 1. Walk, Cycle, and Bipartite Turán Helpers -/

section Helpers

private lemma isPath_append_of_inter_eq {V : Type*} {G : _root_.SimpleGraph V} {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ w ∈ p.support, w ∈ q.support → w = b) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun w hwp w' hwq heq ↦ ?_⟩
  subst heq; have hwb := hinter w hwp (List.mem_of_mem_tail hwq); subst hwb
  rcases q with _ | ⟨_, q'⟩; · simp at hwq
  · have hnd := hq.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd
    rw [Walk.support_cons, List.tail_cons] at hwq; exact hnd.1 hwq

private lemma three_le_length_of_isCycle {V : Type*} {G : _root_.SimpleGraph V}
    {v : V} {c : G.Walk v v} (hc : c.IsCycle) : 3 ≤ c.length := by
  rcases c with _ | ⟨h₁, _ | ⟨h₂, c'⟩⟩
  · exact False.elim (hc.ne_nil rfl)
  · exact False.elim (h₁.ne rfl)
  · rcases c' with _ | ⟨h₃, c''⟩
    · have hnd := hc.edges_nodup
      simp [Walk.edges, Sym2.eq_swap] at hnd
    · simp

private lemma cycle_two_paths_between {V : Type*} {G : _root_.SimpleGraph V}
    {v₀ x y : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (hx : x ∈ c.support)
    (hy : y ∈ c.support) (hxy : x ≠ y) :
    ∃ a₁ a₂ : G.Walk x y, a₁.IsPath ∧ a₂.IsPath ∧
      a₁.length + a₂.length = c.length ∧ a₁.support ⊆ c.support ∧ a₂.support ⊆ c.support := by
  classical
  let c' : G.Walk x x := c.rotate x hx
  have hc' : c'.IsCycle := hc.rotate hx
  have hy' : y ∈ c'.support := (Walk.mem_support_rotate_iff c x hx).mpr hy
  let a₁ : G.Walk x y := c'.takeUntil y hy'
  let w₂ : G.Walk y x := c'.dropUntil y hy'
  have ha₁ : a₁.IsPath := hc'.isPath_takeUntil hy'
  have hspec : a₁.append w₂ = c' := c'.take_spec hy'
  have hw₂ : w₂.IsPath := by
    rw [Walk.isPath_def]
    rcases ha₁_eq : a₁ with _ | ⟨_, a₁'⟩; · exact False.elim (hxy rfl)
    rcases hw₂_eq : w₂ with _ | ⟨_, w₂'⟩; · exact False.elim (hxy rfl)
    have hnd := hc'.support_nodup
    have htail : c'.support.tail = a₁'.support ++ w₂'.support := by
      have hsup : c'.support = (a₁.append w₂).support := congrArg Walk.support hspec.symm
      rw [Walk.support_append, ha₁_eq, hw₂_eq, Walk.support_cons, Walk.support_cons] at hsup
      simpa using congrArg List.tail hsup
    rw [htail, List.nodup_append] at hnd
    have hy_a₁' : y ∈ a₁'.support := by
      have hy_end : y ∈ a₁.support := a₁.end_mem_support
      rw [ha₁_eq, Walk.support_cons, List.mem_cons] at hy_end
      exact hy_end.resolve_left hxy.symm
    rw [Walk.support_cons, List.nodup_cons]
    exact ⟨fun hy_w ↦ hnd.2.2 y hy_a₁' y hy_w rfl, hnd.2.1⟩
  refine ⟨a₁, w₂.reverse, ha₁, hw₂.reverse, ?_, ?_, ?_⟩
  · have hlen : a₁.length + w₂.length = c'.length := by rw [← Walk.length_append, hspec]
    rw [Walk.length_reverse, hlen, Walk.length_rotate]
  · intro z hz
    exact (Walk.mem_support_rotate_iff c x hx).mp (c'.support_takeUntil_subset_support hy' hz)
  · intro z hz
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact (Walk.mem_support_rotate_iff c x hx).mp (c'.support_dropUntil_subset_support hy' hz)

private lemma mem_support_take_iff {V : Type*} {G : _root_.SimpleGraph V} {a b : V}
    (p : G.Walk a b) {i : ℕ} (hi : i ≤ p.length) {z : V} :
    z ∈ (p.take i).support ↔ ∃ j ≤ i, p.getVert j = z := by
  have hlen : (p.take i).length = i := by rw [Walk.take_length, Nat.min_eq_left hi]
  rw [Walk.mem_support_iff_exists_getVert]
  constructor
  · rintro ⟨j, hj_eq, hj_le⟩
    rw [hlen] at hj_le
    refine ⟨j, hj_le, ?_⟩
    rwa [Walk.take_getVert, Nat.min_eq_right hj_le] at hj_eq
  · rintro ⟨j, hj_le, hj_eq⟩
    refine ⟨j, ?_, by rwa [hlen]⟩
    rwa [Walk.take_getVert, Nat.min_eq_right hj_le]

private lemma mem_support_drop_iff {V : Type*} {G : _root_.SimpleGraph V} {a b : V}
    (p : G.Walk a b) {i : ℕ} (hi : i ≤ p.length) {z : V} :
    z ∈ (p.drop i).support ↔ ∃ j, i ≤ j ∧ j ≤ p.length ∧ p.getVert j = z := by
  rw [Walk.mem_support_iff_exists_getVert, Walk.drop_length]
  constructor
  · rintro ⟨k, hk_eq, hk_le⟩
    refine ⟨i + k, Nat.le_add_right i k, by omega, ?_⟩
    rwa [Walk.drop_getVert] at hk_eq
  · rintro ⟨j, hij, hj_le, hj_eq⟩
    refine ⟨j - i, ?_, by omega⟩
    rw [Walk.drop_getVert, Nat.add_sub_cancel' hij, hj_eq]

private lemma mem_support_of_mem_take {V : Type*} {G : _root_.SimpleGraph V} {a b : V}
    {p : G.Walk a b} {i : ℕ} {z : V} (hz : z ∈ (p.take i).support) : z ∈ p.support :=
  List.mem_of_mem_take (Walk.support_take p i ▸ hz)

private lemma mem_support_of_mem_drop {V : Type*} {G : _root_.SimpleGraph V} {a b : V}
    {p : G.Walk a b} {i : ℕ} {z : V} (hz : z ∈ (p.drop i).support) : z ∈ p.support :=
  List.mem_of_mem_drop (Walk.drop_support_eq_support_drop_min p i ▸ hz)

private lemma notMem_drop_of_mem_take_of_lt {V : Type*} {G : _root_.SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {i₁ i₂ : ℕ} (hlt : i₁ < i₂) (hi₂ : i₂ ≤ p.length)
    {z : V} (hz₁ : z ∈ (p.take i₁).support) : z ∉ (p.drop i₂).support := by
  rw [mem_support_take_iff p (by omega : i₁ ≤ p.length)] at hz₁
  rw [mem_support_drop_iff p hi₂]
  rintro ⟨j₂, hj₂_ge, hj₂_le, hj₂_eq⟩
  obtain ⟨j₁, hj₁_le, hj₁_eq⟩ := hz₁
  have := hp.getVert_injOn (by simp; omega) (by simp; omega) (hj₁_eq.trans hj₂_eq.symm)
  omega

private lemma eq_getVert_of_mem_take_of_mem_drop {V : Type*} {G : _root_.SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {i : ℕ} (hi : i ≤ p.length) {z : V}
    (hz₁ : z ∈ (p.take i).support) (hz₂ : z ∈ (p.drop i).support) : z = p.getVert i := by
  rw [mem_support_take_iff p hi] at hz₁
  rw [mem_support_drop_iff p hi] at hz₂
  obtain ⟨j₁, hj₁_le, hj₁_eq⟩ := hz₁
  obtain ⟨j₂, hj₂_ge, hj₂_le, hj₂_eq⟩ := hz₂
  have := hp.getVert_injOn (by simp; omega) (by simp; omega) (hj₁_eq.trans hj₂_eq.symm)
  have hij : j₁ = i := by omega
  rw [← hj₁_eq, hij]

private lemma isPath_copy {V : Type*} {G : _root_.SimpleGraph V} {a b a' b' : V}
    {p : G.Walk a b} (hp : p.IsPath) (ha : a = a') (hb : b = b') :
    (p.copy ha hb).IsPath := by
  subst ha hb; exact hp

private lemma exists_min_index_hit {V : Type*} {G : _root_.SimpleGraph V}
    {a b : V} (p : G.Walk a b) (P : V → Prop) (hhit : ∃ z ∈ p.support, P z) :
    ∃ k ≤ p.length, P (p.getVert k) ∧ ∀ j < k, ¬ P (p.getVert j) := by
  classical
  let idx : Finset ℕ := (Finset.range (p.length + 1)).filter (fun k ↦ P (p.getVert k))
  have hne : idx.Nonempty := by
    obtain ⟨z, hz, hPz⟩ := hhit
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq.symm ▸ hPz⟩⟩
  let k := idx.min' hne
  have hk_mem := Finset.mem_filter.mp (idx.min'_mem hne)
  refine ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem.1), hk_mem.2, fun j hj hPj ↦ ?_⟩
  have hj_mem : j ∈ idx := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk_mem.1; omega), hPj⟩
  exact absurd (idx.min'_le j hj_mem) (Nat.not_le_of_lt hj)

private lemma exists_max_index_hit {V : Type*} {G : _root_.SimpleGraph V}
    {a b : V} (p : G.Walk a b) (P : V → Prop) (hhit : ∃ z ∈ p.support, P z) :
    ∃ k ≤ p.length, P (p.getVert k) ∧ ∀ j, k < j → j ≤ p.length → ¬ P (p.getVert j) := by
  classical
  let idx : Finset ℕ := (Finset.range (p.length + 1)).filter (fun k ↦ P (p.getVert k))
  have hne : idx.Nonempty := by
    obtain ⟨z, hz, hPz⟩ := hhit
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq.symm ▸ hPz⟩⟩
  let k := idx.max' hne
  have hk_mem := Finset.mem_filter.mp (idx.max'_mem hne)
  refine ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem.1), hk_mem.2, fun j hkj hjL hPj ↦ ?_⟩
  have hj_mem : j ∈ idx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hPj⟩
  exact absurd (idx.le_max' j hj_mem) (Nat.not_le_of_lt hkj)

private lemma isBipartite_of_forall_not_odd_isCycle {V : Type*} (H : _root_.SimpleGraph V)
    (hno : ∀ {v : V} (c : H.Walk v v), c.IsCycle → Even c.length) : H.IsBipartite := by
  classical
  have hwalk_even : ∀ {v : V} (p : H.Walk v v), Even p.length := fun p ↦ by
    by_contra hnot
    obtain ⟨u, c, hc, hc_odd⟩ := exists_isCycle_odd_of_walk_odd p (Nat.not_even_iff_odd.mp hnot)
    exact (Nat.not_even_iff_odd.mpr hc_odd) (hno c hc)
  let rep : H.ConnectedComponent → V := fun K ↦ K.nonempty_supp.some
  have hrep_eq : ∀ K : H.ConnectedComponent, H.connectedComponentMk (rep K) = K := fun K ↦
    (ConnectedComponent.mem_supp_iff K (rep K)).mp K.nonempty_supp.some_mem
  have hreach : ∀ v : V, H.Reachable (rep (H.connectedComponentMk v)) v := fun v ↦
    ConnectedComponent.eq.mp (hrep_eq (H.connectedComponentMk v))
  let w_to : ∀ v : V, H.Walk (rep (H.connectedComponentMk v)) v :=
    fun v ↦ Classical.choice (hreach v)
  refine ⟨Coloring.mk (fun v ↦ ⟨(w_to v).length % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro u v hadj heq
  have hcomp : H.connectedComponentMk u = H.connectedComponentMk v :=
    ConnectedComponent.sound (Adj.reachable hadj)
  let wu := w_to u
  let wv : H.Walk (rep (H.connectedComponentMk u)) v := (w_to v).copy (congrArg rep hcomp.symm) rfl
  let closed : H.Walk (rep (H.connectedComponentMk u)) (rep (H.connectedComponentMk u)) :=
    (wu.append (Walk.cons hadj Walk.nil)).append wv.reverse
  have hev := hwalk_even closed
  have hlen_c : closed.length = wu.length + 1 + wv.length := by
    simp [closed, Walk.length_append, Walk.length_reverse]
  have hwv_len : wv.length = (w_to v).length := Walk.length_copy _ _ _
  have hmod_eq : (w_to u).length % 2 = (w_to v).length % 2 := by
    simpa [Fin.ext_iff] using heq
  obtain ⟨m, hm⟩ := hev
  rw [hlen_c, hwv_len] at hm
  change (w_to u).length + 1 + (w_to v).length = m + m at hm
  omega

private lemma card_edgeFinset_le_turanTwo_of_isBipartite {V : Type*} [Fintype V]
    {H : _root_.SimpleGraph V} [DecidableRel H.Adj] (hH : H.IsBipartite) :
    H.edgeFinset.card ≤ Fintype.card V ^ 2 / 4 ∧
      (H.edgeFinset.card = Fintype.card V ^ 2 / 4 →
        Nonempty (H ≃g turanGraph (Fintype.card V) 2)) := by
  have htop : (⊤ : _root_.SimpleGraph (Fin 3)).Free H := by
    obtain ⟨c⟩ := hH
    rintro ⟨f⟩
    have hinj := Hom.injective_of_top_hom (c.comp f.toHom)
    have hle := Fintype.card_le_of_injective _ hinj
    simp at hle
  have hex : extremalNumber (Fintype.card V) (⊤ : _root_.SimpleGraph (Fin 3)) =
      Fintype.card V ^ 2 / 4 := by
    rw [extremalNumber_top, Fintype.card_fin]
    exact turanNumber_two
  refine ⟨hex ▸ card_edgeFinset_le_extremalNumber htop, fun heq ↦ ?_⟩
  have hiff :=
    card_edgeFinset_eq_extremalNumber_top_iff_nonempty_iso_turanGraph (α := Fin 3) (G := H)
  rw [hex, Fintype.card_fin] at hiff
  exact hiff.mp ⟨htop, heq⟩

end Helpers

/-! ### 2. Bipartite Extension and Suspension-Map Structure -/

section CoreExtension

private def IsSPath {V : Type*} (G : _root_.SimpleGraph V) (W S : Finset V)
    {x y : V} (q : G.Walk x y) : Prop :=
  x ∈ W ∧ y ∈ W ∧ x ≠ y ∧ q.IsPath ∧ ∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ S

private lemma IsSPath.reverse {V : Type*} {G : _root_.SimpleGraph V} {W S : Finset V}
    {x y : V} {q : G.Walk x y} (hq : IsSPath G W S q) : IsSPath G W S q.reverse :=
  ⟨hq.2.1, hq.1, hq.2.2.1.symm, hq.2.2.2.1.reverse, fun z hz hzy hzx ↦
    hq.2.2.2.2 z (List.mem_reverse.mp (Walk.support_reverse q ▸ hz)) hzx hzy⟩

private structure ParityCtx {V : Type*} [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] where
  W : Finset V
  A : Finset V
  B : Finset V
  S : Finset V
  hAB_disj : Disjoint A B
  hAB_union : A ∪ B = W
  hS_disj : Disjoint W S
  hWS_union : ∀ v : V, v ∈ W ∨ v ∈ S
  hparity : ∀ {x y : V}, x ∈ W → y ∈ W → x ≠ y → ∀ {q : G.Walk x y}, q.IsPath →
    (∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ S) →
    (((x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) → Even q.length) ∧
    (((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) → Odd q.length)

private def ParityCtx.side {V : Type*} [DecidableEq V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] (ctx : ParityCtx G) (x : V) : ℕ :=
  if x ∈ ctx.A then 0 else 1

private lemma ParityCtx.sPath_length_mod_two {V : Type*} [DecidableEq V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] (ctx : ParityCtx G) {x y : V} {q : G.Walk x y}
    (hq : IsSPath G ctx.W ctx.S q) :
    q.length % 2 = (ctx.side x + ctx.side y) % 2 := by
  have hxW := hq.1; have hyW := hq.2.1
  have hp := ctx.hparity hxW hyW hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2
  rcases Finset.mem_union.mp (ctx.hAB_union.symm ▸ hxW) with hxA | hxB <;>
    rcases Finset.mem_union.mp (ctx.hAB_union.symm ▸ hyW) with hyA | hyB
  · obtain ⟨m, hm⟩ := hp.1 (Or.inl ⟨hxA, hyA⟩); simp [ParityCtx.side, hxA, hyA]; omega
  · have hodd := hp.2 (Or.inl ⟨hxA, hyB⟩)
    have hyA : y ∉ ctx.A := Finset.disjoint_right.mp ctx.hAB_disj hyB
    obtain ⟨m, hm⟩ := hodd; simp [ParityCtx.side, hxA, hyA]; omega
  · have hodd := hp.2 (Or.inr ⟨hxB, hyA⟩)
    have hxA : x ∉ ctx.A := Finset.disjoint_right.mp ctx.hAB_disj hxB
    obtain ⟨m, hm⟩ := hodd; simp [ParityCtx.side, hxA, hyA]; omega
  · have hev := hp.1 (Or.inr ⟨hxB, hyB⟩)
    have hxA : x ∉ ctx.A := Finset.disjoint_right.mp ctx.hAB_disj hxB
    have hyA : y ∉ ctx.A := Finset.disjoint_right.mp ctx.hAB_disj hyB
    obtain ⟨m, hm⟩ := hev; simp [ParityCtx.side, hxA, hyA]; omega

private noncomputable def ParityCtx.extSet {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (ctx : ParityCtx G) : Finset V := by
  classical
  exact ctx.S.filter
    (fun u ↦ ∃ (x y : V) (q : G.Walk x y), IsSPath G ctx.W ctx.S q ∧ u ∈ q.support)

private lemma ParityCtx.mem_extSet {V : Type*} [DecidableEq V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] (ctx : ParityCtx G) {u : V} :
    u ∈ ctx.extSet ↔ u ∈ ctx.S ∧ ∃ (x y : V) (q : G.Walk x y),
      IsSPath G ctx.W ctx.S q ∧ u ∈ q.support := by
  classical
  simp [ParityCtx.extSet]

private lemma ParityCtx.extSet_subset_S {V : Type*} [DecidableEq V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] (ctx : ParityCtx G) : ctx.extSet ⊆ ctx.S := fun _ hu ↦
  (ctx.mem_extSet.mp hu).1

private lemma ParityCtx.sPath_support_subset_core {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (ctx : ParityCtx G)
    {x y : V} {q : G.Walk x y} (hq : IsSPath G ctx.W ctx.S q) :
    ∀ z ∈ q.support, z ∈ ctx.W ∪ ctx.extSet := by
  intro z hz
  by_cases hzx : z = x; · exact Finset.mem_union_left _ (hzx ▸ hq.1)
  by_cases hzy : z = y; · exact Finset.mem_union_left _ (hzy ▸ hq.2.1)
  have hzS : z ∈ ctx.S := hq.2.2.2.2 z hz hzx hzy
  exact Finset.mem_union_right _ (ctx.mem_extSet.mpr ⟨hzS, x, y, q, hq, hz⟩)

private lemma ParityCtx.absurd_of_cycle_bridges {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (ctx : ParityCtx G)
    {v₀ x₁ x₂ u₁ u₂ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (hc_odd : Odd c.length)
    (hc_S : ∀ z ∈ c.support, z ≠ x₁ → z ≠ x₂ → z ∈ ctx.S)
    (hu₁ : u₁ ∈ c.support) (hu₂ : u₂ ∈ c.support) (hu₁₂ : u₁ ≠ u₂)
    (hx₁ : x₁ ∈ ctx.W) (hx₂ : x₂ ∈ ctx.W) (hx₁₂ : x₁ ≠ x₂)
    {p₁ : G.Walk x₁ u₁} {p₂ : G.Walk u₂ x₂} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hp₁_c : ∀ z ∈ p₁.support, z ∈ c.support → z = u₁)
    (hp₂_c : ∀ z ∈ p₂.support, z ∈ c.support → z = u₂)
    (hdisj : ∀ z ∈ p₁.support, z ∉ p₂.support)
    (hp₁_S : ∀ z ∈ p₁.support, z ≠ x₁ → z ∈ ctx.S)
    (hp₂_S : ∀ z ∈ p₂.support, z ≠ x₂ → z ∈ ctx.S) : False := by
  obtain ⟨a₁, a₂, ha₁, ha₂, ha_len, ha₁_sub, ha₂_sub⟩ :=
    cycle_two_paths_between hc hu₁ hu₂ hu₁₂
  have makeSPath : ∀ (a : G.Walk u₁ u₂), a.IsPath → a.support ⊆ c.support →
      IsSPath G ctx.W ctx.S ((p₁.append a).append p₂) := fun a ha ha_sub ↦ by
    have hpa : (p₁.append a).IsPath :=
      isPath_append_of_inter_eq hp₁ ha fun w hw₁ hwa ↦ hp₁_c w hw₁ (ha_sub hwa)
    have hpap : ((p₁.append a).append p₂).IsPath :=
      isPath_append_of_inter_eq hpa hp₂ fun w hwa hw₂ ↦ by
        rw [Walk.support_append] at hwa
        rcases List.mem_append.mp hwa with hw₁ | hwa'
        · exact False.elim (hdisj w hw₁ hw₂)
        · exact hp₂_c w hw₂ (ha_sub (List.mem_of_mem_tail hwa'))
    refine ⟨hx₁, hx₂, hx₁₂, hpap, fun z hz hzx₁ hzx₂ ↦ ?_⟩
    rw [Walk.support_append] at hz
    rcases List.mem_append.mp hz with hpa_z | hp₂_z
    · rw [Walk.support_append] at hpa_z
      rcases List.mem_append.mp hpa_z with hz₁ | hza
      · exact hp₁_S z hz₁ hzx₁
      · exact hc_S z (ha_sub (List.mem_of_mem_tail hza)) hzx₁ hzx₂
    · exact hp₂_S z (List.mem_of_mem_tail hp₂_z) hzx₂
  have hm₁ := ctx.sPath_length_mod_two (makeSPath a₁ ha₁ ha₁_sub)
  have hm₂ := ctx.sPath_length_mod_two (makeSPath a₂ ha₂ ha₂_sub)
  simp only [Walk.length_append] at hm₁ hm₂
  obtain ⟨k, hk⟩ := hc_odd
  omega

private lemma ParityCtx.isPath_C_length_mod_two {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (ctx : ParityCtx G) :
    ∀ (m : ℕ) {a b : V} (p : G.Walk a b), p.length = m → a ∈ ctx.W → b ∈ ctx.W → a ≠ b →
      p.IsPath → (∀ z ∈ p.support, z ∈ ctx.W ∪ ctx.extSet) →
      p.length % 2 = (ctx.side a + ctx.side b) % 2 := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro a b p hpm ha hb hab hp hp_sub
    by_cases hno_int : ∀ z ∈ p.support, z ≠ a → z ≠ b → z ∉ ctx.W
    · have hp_S : IsSPath G ctx.W ctx.S p := ⟨ha, hb, hab, hp, fun z hz hza hzb ↦ by
        rcases Finset.mem_union.mp (hp_sub z hz) with hzW | hzU
        · exact False.elim (hno_int z hz hza hzb hzW)
        · exact ctx.extSet_subset_S hzU⟩
      exact ctx.sPath_length_mod_two hp_S
    · push Not at hno_int
      obtain ⟨w, hw, hwa, hwb, hwW⟩ := hno_int
      let p₁ := p.takeUntil w hw
      let p₂ := p.dropUntil w hw
      have hspec := p.take_spec hw
      have hp₁_len : 0 < p₁.length := by
        rcases hp₁_eq : p₁ with _ | _
        · exact False.elim (hwa rfl)
        · simp
      have hp₂_len : 0 < p₂.length := by
        rcases hp₂_eq : p₂ with _ | _
        · exact False.elim (hwb rfl)
        · simp
      have hsum : p₁.length + p₂.length = p.length := by rw [← Walk.length_append, hspec]
      have hm₁ := ih p₁.length (by omega) p₁ rfl ha hwW hwa.symm (hp.takeUntil hw)
        fun z hz ↦ hp_sub z (p.support_takeUntil_subset_support hw hz)
      have hm₂ := ih p₂.length (by omega) p₂ rfl hwW hb hwb (hp.dropUntil hw)
        fun z hz ↦ hp_sub z (p.support_dropUntil_subset_support hw hz)
      omega

private lemma ParityCtx.not_odd_cycle_two_W {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (ctx : ParityCtx G)
    {v₀ x y : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (hc_odd : Odd c.length)
    (hc_sub : ∀ z ∈ c.support, z ∈ ctx.W ∪ ctx.extSet)
    (hx : x ∈ c.support) (hy : y ∈ c.support) (hxW : x ∈ ctx.W) (hyW : y ∈ ctx.W)
    (hxy : x ≠ y) : False := by
  obtain ⟨a₁, a₂, ha₁, ha₂, ha_len, ha₁_sub, ha₂_sub⟩ :=
    cycle_two_paths_between hc hx hy hxy
  have hm₁ := ctx.isPath_C_length_mod_two a₁.length a₁ rfl hxW hyW hxy ha₁
    fun z hz ↦ hc_sub z (ha₁_sub hz)
  have hm₂ := ctx.isPath_C_length_mod_two a₂.length a₂ rfl hxW hyW hxy ha₂
    fun z hz ↦ hc_sub z (ha₂_sub hz)
  obtain ⟨k, hk⟩ := hc_odd
  omega

private lemma ParityCtx.not_odd_cycle_one_W {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (ctx : ParityCtx G)
    {v₀ x : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (hc_odd : Odd c.length)
    (hc_sub : ∀ z ∈ c.support, z ∈ ctx.W ∪ ctx.extSet)
    (hx : x ∈ c.support) (hxW : x ∈ ctx.W)
    (honly : ∀ z ∈ c.support, z ∈ ctx.W → z = x) : False := by
  let c' : G.Walk x x := c.rotate x hx
  have hc' : c'.IsCycle := hc.rotate hx
  have hc'_odd : Odd c'.length := (Walk.length_rotate c x hx).symm ▸ hc_odd
  have hc'_len : 3 ≤ c'.length := three_le_length_of_isCycle hc'
  have hc'_sub : ∀ z ∈ c'.support, z ∈ ctx.W ∪ ctx.extSet := fun z hz ↦
    hc_sub z ((Walk.mem_support_rotate_iff c x hx).mp hz)
  have honly' : ∀ z ∈ c'.support, z ∈ ctx.W → z = x := fun z hz ↦
    honly z ((Walk.mem_support_rotate_iff c x hx).mp hz)
  let u : V := c'.getVert 1
  have hu_mem : u ∈ c'.support := c'.getVert_mem_support 1
  have hu_ne_x : u ≠ x := by
    have hadj := c'.adj_getVert_succ (by omega : 0 < c'.length)
    rw [Walk.getVert_zero] at hadj
    exact hadj.ne'
  have hu_not_W : u ∉ ctx.W := fun hW ↦ hu_ne_x (honly' u hu_mem hW)
  have hu_U : u ∈ ctx.extSet := (Finset.mem_union.mp (hc'_sub u hu_mem)).resolve_left hu_not_W
  obtain ⟨-, x₀, y₀, q₀, hq₀, hu_q₀⟩ := ctx.mem_extSet.mp hu_U
  obtain ⟨x₁, y₁, q, hq, hu_q, hy₁_ne⟩ :
      ∃ x₁ y₁ : V, ∃ q : G.Walk x₁ y₁, IsSPath G ctx.W ctx.S q ∧ u ∈ q.support ∧ y₁ ≠ x := by
    by_cases hy₀x : y₀ = x
    · exact ⟨y₀, x₀, q₀.reverse, hq₀.reverse,
        Walk.support_reverse q₀ ▸ List.mem_reverse.mpr hu_q₀, hy₀x ▸ hq₀.2.2.1⟩
    · exact ⟨x₀, y₀, q₀, hq₀, hu_q₀, hy₀x⟩
  obtain ⟨i, hi_le, hqi_mem, hi_max⟩ := exists_max_index_hit q (· ∈ c'.support) ⟨u, hu_q, hu_mem⟩
  have hqi_ne_x : q.getVert i ≠ x := by
    by_cases hx₁x : x₁ = x
    · have hi0 : 0 < i := by
        obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu_q
        have hj0 : 0 < j := by
          rcases Nat.eq_zero_or_pos j with rfl | hpos
          · rw [Walk.getVert_zero] at hj_eq
            exact False.elim (hu_ne_x (hj_eq.symm.trans hx₁x))
          · exact hpos
        by_contra h0
        have hi_eq0 : i = 0 := by omega
        exact hi_max j (by omega) hj_le (hj_eq.symm ▸ hu_mem)
      intro heq
      have h0_eq : q.getVert 0 = q.getVert i := (Walk.getVert_zero q).trans (hx₁x.trans heq.symm)
      have := hq.2.2.2.1.getVert_injOn (by simp) (by simp; omega) h0_eq
      omega
    · intro heq
      have hx_supp : x ∈ q.support := heq ▸ q.getVert_mem_support i
      have hxS : x ∈ ctx.S := hq.2.2.2.2 x hx_supp (Ne.symm hx₁x) hy₁_ne.symm
      exact Finset.disjoint_left.mp ctx.hS_disj hxW hxS
  have hc'_S : ∀ z ∈ c'.support, z ≠ x → z ≠ y₁ → z ∈ ctx.S := fun z hz hzx _ ↦ by
    rcases Finset.mem_union.mp (hc'_sub z hz) with hzW | hzU
    · exact False.elim (hzx (honly' z hz hzW))
    · exact ctx.extSet_subset_S hzU
  have hp₂_c : ∀ z ∈ (q.drop i).support, z ∈ c'.support → z = q.getVert i := fun z hz hzc ↦ by
    rw [mem_support_drop_iff q hi_le] at hz
    obtain ⟨j, hij, hj_le, hj_eq⟩ := hz
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact hj_eq.symm
    · exact False.elim (hi_max j hlt hj_le (hj_eq.symm ▸ hzc))
  have hx_not_drop : x ∉ (q.drop i).support := fun h ↦
    hqi_ne_x (hp₂_c x h (Walk.start_mem_support c')).symm
  have hx₁_not_drop : x₁ ∉ (q.drop i).support := by
    by_cases hx₁x : x₁ = x
    · exact hx₁x ▸ hx_not_drop
    · intro h
      have hx₁c : x₁ ∈ c'.support → False := fun hx₁c ↦ hx₁x (honly' x₁ hx₁c hq.1)
      rw [mem_support_drop_iff q hi_le] at h
      obtain ⟨j, hij, hj_le, hj_eq⟩ := h
      rcases Nat.eq_or_lt_of_le (Nat.zero_le i) with hi0 | hi_pos
      · rw [← hi0, Walk.getVert_zero] at hqi_mem; exact hx₁c hqi_mem
      · have := hq.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
          (hj_eq.trans (Walk.getVert_zero q).symm)
        omega
  refine ctx.absurd_of_cycle_bridges hc' hc'_odd hc'_S (Walk.start_mem_support c') hqi_mem
    hqi_ne_x.symm hxW hq.2.1 hy₁_ne.symm Walk.IsPath.nil (hq.2.2.2.1.drop i) ?_ hp₂_c ?_ ?_ ?_
  · intro z hz _; simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz
  · intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hx_not_drop
  · intro z hz hzx; simp only [Walk.support_nil, List.mem_singleton] at hz
    exact False.elim (hzx hz)
  · intro z hz hzy₁
    have hzx₁ : z ≠ x₁ := fun h ↦ hx₁_not_drop (h ▸ hz)
    exact hq.2.2.2.2 z (mem_support_of_mem_drop hz) hzx₁ hzy₁

private lemma ParityCtx.not_odd_cycle_zero_W {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (ctx : ParityCtx G)
    {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (hc_odd : Odd c.length)
    (hc_sub : ∀ z ∈ c.support, z ∈ ctx.W ∪ ctx.extSet)
    (hnone : ∀ z ∈ c.support, z ∉ ctx.W) : False := by
  have hc_S : ∀ z ∈ c.support, z ∈ ctx.S := fun z hz ↦
    ctx.extSet_subset_S ((Finset.mem_union.mp (hc_sub z hz)).resolve_left (hnone z hz))
  have hc_U : ∀ z ∈ c.support, z ∈ ctx.extSet := fun z hz ↦
    (Finset.mem_union.mp (hc_sub z hz)).resolve_left (hnone z hz)
  have hc_len : 3 ≤ c.length := three_le_length_of_isCycle hc
  let u₀ : V := c.getVert 0
  let w₀ : V := c.getVert 1
  have hu₀_mem : u₀ ∈ c.support := c.getVert_mem_support 0
  have hw₀_mem : w₀ ∈ c.support := c.getVert_mem_support 1
  have huw : u₀ ≠ w₀ := (c.adj_getVert_succ (by omega : 0 < c.length)).ne
  by_cases hmult : ∃ (x y : V) (q : G.Walk x y), IsSPath G ctx.W ctx.S q ∧
      ∃ z₁ ∈ q.support, ∃ z₂ ∈ q.support, z₁ ∈ c.support ∧ z₂ ∈ c.support ∧ z₁ ≠ z₂
  · obtain ⟨x, y, q, hq, z₁, hz₁q, z₂, hz₂q, hz₁c, hz₂c, hz₁₂⟩ := hmult
    obtain ⟨i₁, hi₁_le, hqi₁_c, hi₁_min⟩ :=
      exists_min_index_hit q (· ∈ c.support) ⟨z₁, hz₁q, hz₁c⟩
    obtain ⟨i₂, hi₂_le, hqi₂_c, hi₂_max⟩ :=
      exists_max_index_hit q (· ∈ c.support) ⟨z₂, hz₂q, hz₂c⟩
    have hi₁₂ : i₁ < i₂ := by
      obtain ⟨j₁, hj₁_eq, hj₁_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz₁q
      obtain ⟨j₂, hj₂_eq, hj₂_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz₂q
      have h1 : i₁ ≤ j₁ := by
        by_contra h; exact hi₁_min j₁ (by omega) (hj₁_eq.symm ▸ hz₁c)
      have h2 : j₁ ≤ i₂ := by
        by_contra h; exact hi₂_max j₁ (by omega) hj₁_le (hj₁_eq.symm ▸ hz₁c)
      have h3 : i₁ ≤ j₂ := by
        by_contra h; exact hi₁_min j₂ (by omega) (hj₂_eq.symm ▸ hz₂c)
      have h4 : j₂ ≤ i₂ := by
        by_contra h; exact hi₂_max j₂ (by omega) hj₂_le (hj₂_eq.symm ▸ hz₂c)
      have hne : j₁ ≠ j₂ := fun h ↦ hz₁₂ (hj₁_eq.symm.trans (h ▸ hj₂_eq))
      omega
    have hv₁₂ : q.getVert i₁ ≠ q.getVert i₂ := fun h ↦ by
      have := hq.2.2.2.1.getVert_injOn (by simp; omega) (by simp; omega) h
      omega
    have hi₁_pos : 0 < i₁ := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Walk.getVert_zero] at hqi₁_c; exact hnone x hqi₁_c hq.1
    have hi₂_lt : i₂ < q.length := Nat.lt_of_le_of_ne hi₂_le fun hL ↦ by
      rw [hL, Walk.getVert_length] at hqi₂_c; exact hnone y hqi₂_c hq.2.1
    refine ctx.absurd_of_cycle_bridges hc hc_odd (fun z hz _ _ ↦ hc_S z hz) hqi₁_c hqi₂_c
      hv₁₂ hq.1 hq.2.1 hq.2.2.1 (hq.2.2.2.1.take i₁) (hq.2.2.2.1.drop i₂) ?_ ?_ ?_ ?_ ?_
    · intro z hz hzc
      rw [mem_support_take_iff q hi₁_le] at hz
      obtain ⟨j, hj_le, hj_eq⟩ := hz
      rcases Nat.eq_or_lt_of_le hj_le with rfl | hlt
      · exact hj_eq.symm
      · exact False.elim (hi₁_min j hlt (hj_eq.symm ▸ hzc))
    · intro z hz hzc
      rw [mem_support_drop_iff q hi₂_le] at hz
      obtain ⟨j, hij, hj_le, hj_eq⟩ := hz
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact hj_eq.symm
      · exact False.elim (hi₂_max j hlt hj_le (hj_eq.symm ▸ hzc))
    · intro z hz
      exact notMem_drop_of_mem_take_of_lt hq.2.2.2.1 hi₁₂ hi₂_le hz
    · intro z hz hzx
      have hzy : z ≠ y := fun h ↦ by
        rw [h, mem_support_take_iff q hi₁_le] at hz
        obtain ⟨j, hj_le, hj_eq⟩ := hz
        have := hq.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
          (hj_eq.trans (Walk.getVert_length q).symm)
        omega
      exact hq.2.2.2.2 z (mem_support_of_mem_take hz) hzx hzy
    · intro z hz hzy
      have hzx : z ≠ x := fun h ↦ by
        rw [h, mem_support_drop_iff q hi₂_le] at hz
        obtain ⟨j, hij, hj_le, hj_eq⟩ := hz
        have := hq.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
          (hj_eq.trans (Walk.getVert_zero q).symm)
        omega
      exact hq.2.2.2.2 z (mem_support_of_mem_drop hz) hzx hzy
  · obtain ⟨-, x₀, y₀, q₀, hq₀, hu₀_q₀⟩ := ctx.mem_extSet.mp (hc_U u₀ hu₀_mem)
    obtain ⟨-, x₁', y₁', q₁', hq₁', hw₀_q₁'⟩ := ctx.mem_extSet.mp (hc_U w₀ hw₀_mem)
    obtain ⟨x₁, y₁, q₁, hq₁, hw₀_q₁, hx₁₀⟩ :
        ∃ x₁ y₁ : V, ∃ q₁ : G.Walk x₁ y₁, IsSPath G ctx.W ctx.S q₁ ∧ w₀ ∈ q₁.support ∧
          x₁ ≠ x₀ := by
      by_cases hxeq : x₁' = x₀
      · exact ⟨y₁', x₁', q₁'.reverse, hq₁'.reverse,
          Walk.support_reverse q₁' ▸ List.mem_reverse.mpr hw₀_q₁',
          hxeq ▸ hq₁'.2.2.1.symm⟩
      · exact ⟨x₁', y₁', q₁', hq₁', hw₀_q₁', hxeq⟩
    obtain ⟨i₀, hi₀_eq, hi₀_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu₀_q₀
    obtain ⟨j₀, hj₀_eq, hj₀_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw₀_q₁
    have huniq₀ : ∀ z ∈ q₀.support, z ∈ c.support → z = u₀ := fun z hzq hzc ↦ by
      by_contra hne
      exact hmult ⟨x₀, y₀, q₀, hq₀, u₀, hu₀_q₀, z, hzq, hu₀_mem, hzc, Ne.symm hne⟩
    have huniq₁ : ∀ z ∈ q₁.support, z ∈ c.support → z = w₀ := fun z hzq hzc ↦ by
      by_contra hne
      exact hmult ⟨x₁, y₁, q₁, hq₁, w₀, hw₀_q₁, z, hzq, hw₀_mem, hzc, Ne.symm hne⟩
    have hi₀_pos : 0 < i₀ := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Walk.getVert_zero] at hi₀_eq; exact hnone u₀ hu₀_mem (hi₀_eq ▸ hq₀.1)
    have hi₀_lt : i₀ < q₀.length := Nat.lt_of_le_of_ne hi₀_le fun hL ↦ by
      rw [hL, Walk.getVert_length] at hi₀_eq; exact hnone u₀ hu₀_mem (hi₀_eq ▸ hq₀.2.1)
    have hj₀_pos : 0 < j₀ := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Walk.getVert_zero] at hj₀_eq; exact hnone w₀ hw₀_mem (hj₀_eq ▸ hq₁.1)
    have hj₀_lt : j₀ < q₁.length := Nat.lt_of_le_of_ne hj₀_le fun hL ↦ by
      rw [hL, Walk.getVert_length] at hj₀_eq; exact hnone w₀ hw₀_mem (hj₀_eq ▸ hq₁.2.1)
    let p₁_fwd : G.Walk x₀ u₀ := (q₀.take i₀).copy rfl hi₀_eq
    have hp₁_fwd_path : p₁_fwd.IsPath := isPath_copy (hq₀.2.2.2.1.take i₀) rfl hi₀_eq
    let p₁ : G.Walk u₀ x₀ := p₁_fwd.reverse
    have hp₁_path : p₁.IsPath := hp₁_fwd_path.reverse
    have hp₁_sub_q₀ : ∀ z ∈ p₁.support, z ∈ q₀.support := fun z hz ↦ by
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
      exact mem_support_of_mem_take hz
    have hy₀_not_p₁ : y₀ ∉ p₁.support := fun hy ↦ by
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy,
        mem_support_take_iff q₀ hi₀_le] at hy
      obtain ⟨j, hj_le, hj_eq⟩ := hy
      have := hq₀.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
        (hj_eq.trans (Walk.getVert_length q₀).symm)
      omega
    by_cases hhit : ∃ z ∈ p₁.support, z ∈ q₁.support
    · obtain ⟨k, hk_le, hpk_q₁, hk_min⟩ := exists_min_index_hit p₁ (· ∈ q₁.support) hhit
      let a : V := p₁.getVert k
      obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hpk_q₁
      have ha_c : a ∈ c.support → False := fun ha_c ↦ by
        have hau : a = u₀ := huniq₀ a (hp₁_sub_q₀ a (p₁.getVert_mem_support k)) ha_c
        have haw : a = w₀ := huniq₁ a hpk_q₁ ha_c
        exact huw (hau.symm.trans haw)
      have ha_ne_w₀ : a ≠ w₀ := fun h ↦ ha_c (h ▸ hw₀_mem)
      have hm_ne_j₀ : m ≠ j₀ := fun h ↦ ha_ne_w₀ (hm_eq.symm.trans (h ▸ hj₀_eq))
      let t : G.Walk u₀ a := p₁.take k
      have ht_path : t.IsPath := hp₁_path.take k
      have ht_q₁ : ∀ z ∈ t.support, z ∈ q₁.support → z = a := fun z hz hzq₁ ↦ by
        rw [mem_support_take_iff p₁ hk_le] at hz
        obtain ⟨j, hj_le, hj_eq⟩ := hz
        rcases Nat.eq_or_lt_of_le hj_le with rfl | hlt
        · exact hj_eq.symm
        · exact False.elim (hk_min j hlt (hj_eq.symm ▸ hzq₁))
      have ht_c : ∀ z ∈ t.support, z ∈ c.support → z = u₀ := fun z hz hzc ↦
        huniq₀ z (hp₁_sub_q₀ z (mem_support_of_mem_take hz)) hzc
      rcases Nat.lt_or_gt_of_ne hm_ne_j₀ with hmj | hjm
      · let b₁ : G.Walk a x₁ := ((q₁.take m).copy rfl hm_eq).reverse
        have hb₁_path : b₁.IsPath := (isPath_copy (hq₁.2.2.2.1.take m) rfl hm_eq).reverse
        let p_top : G.Walk x₁ u₀ := (t.append b₁).reverse
        have htb₁ : (t.append b₁).IsPath := isPath_append_of_inter_eq ht_path hb₁_path
          fun z hzt hzb ↦ by
            rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hzb
            exact ht_q₁ z hzt (mem_support_of_mem_take hzb)
        let p_bot : G.Walk w₀ y₁ := (q₁.drop j₀).copy hj₀_eq rfl
        have hp_bot_path : p_bot.IsPath := isPath_copy (hq₁.2.2.2.1.drop j₀) hj₀_eq rfl
        have hdisj_tb : ∀ z ∈ p_top.support, z ∉ p_bot.support := fun z hz hzb ↦ by
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_append] at hz
          rw [Walk.support_copy] at hzb
          rcases List.mem_append.mp hz with hzt | hzb₁
          · have hza : z = a := ht_q₁ z hzt (mem_support_of_mem_drop hzb)
            rw [hza, mem_support_drop_iff q₁ hj₀_le] at hzb
            obtain ⟨j, hjj₀, hjL, hj_eq⟩ := hzb
            have := hq₁.2.2.2.1.getVert_injOn (by simp; omega) (by simp; omega)
              (hm_eq.trans hj_eq.symm)
            omega
          · have hzb₁' := List.mem_of_mem_tail hzb₁
            rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hzb₁'
            exact notMem_drop_of_mem_take_of_lt hq₁.2.2.2.1 hmj hj₀_le hzb₁' hzb
        have htop_c : ∀ z ∈ p_top.support, z ∈ c.support → z = u₀ := fun z hz hzc ↦ by
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_append] at hz
          rcases List.mem_append.mp hz with hzt | hzb₁
          · exact ht_c z hzt hzc
          · have hzb₁' := List.mem_of_mem_tail hzb₁
            rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hzb₁'
            have hzw : z = w₀ := huniq₁ z (mem_support_of_mem_take hzb₁') hzc
            have hw_not := notMem_drop_of_mem_take_of_lt hq₁.2.2.2.1 hmj hj₀_le hzb₁'
            exact False.elim (hw_not (hzw ▸ hj₀_eq ▸ (q₁.drop j₀).start_mem_support))
        have hbot_c : ∀ z ∈ p_bot.support, z ∈ c.support → z = w₀ := fun z hz hzc ↦ by
          rw [Walk.support_copy] at hz
          exact huniq₁ z (mem_support_of_mem_drop hz) hzc
        have htop_S : ∀ z ∈ p_top.support, z ≠ x₁ → z ∈ ctx.S := fun z hz hzx₁ ↦ by
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_append] at hz
          rcases List.mem_append.mp hz with hzt | hzb₁
          · have hzx₀ : z ≠ x₀ := fun h ↦ by
              have hzt' := hzt
              rw [h, mem_support_take_iff p₁ hk_le] at hzt'
              obtain ⟨j, hj_le, hj_eq⟩ := hzt'
              have hp₁_end : p₁.getVert p₁.length = x₀ := Walk.getVert_length p₁
              have hjp : j = p₁.length := hp₁_path.getVert_injOn (by simp; omega) (by simp)
                (hj_eq.trans hp₁_end.symm)
              have hkp : k = p₁.length := by omega
              have hax₀ : a = x₀ := by rw [← hkp] at hp₁_end; exact hp₁_end
              rcases Nat.eq_zero_or_pos m with rfl | hm_pos
              · rw [Walk.getVert_zero] at hm_eq
                exact hx₁₀ (hm_eq.trans hax₀)
              · have haS : a ∈ ctx.S := hq₁.2.2.2.2 a hpk_q₁
                  (fun h' ↦ by
                    have := hq₁.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
                      (hm_eq.trans (h'.trans (Walk.getVert_zero q₁).symm))
                    omega)
                  (fun h' ↦ by
                    have := hq₁.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
                      (hm_eq.trans (h'.trans (Walk.getVert_length q₁).symm))
                    omega)
                exact Finset.disjoint_left.mp ctx.hS_disj (hax₀ ▸ hq₀.1) haS
            exact hq₀.2.2.2.2 z (hp₁_sub_q₀ z (mem_support_of_mem_take hzt)) hzx₀
              (fun h ↦ hy₀_not_p₁ (h ▸ mem_support_of_mem_take hzt))
          · have hzt' := List.mem_of_mem_tail hzb₁
            rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hzt'
            have hzy₁ : z ≠ y₁ := fun h ↦ by
              have hzt'' := hzt'
              rw [h, mem_support_take_iff q₁ (by omega : m ≤ q₁.length)] at hzt''
              obtain ⟨j, hj_le, hj_eq⟩ := hzt''
              have := hq₁.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
                (hj_eq.trans (Walk.getVert_length q₁).symm)
              omega
            exact hq₁.2.2.2.2 z (mem_support_of_mem_take hzt') hzx₁ hzy₁
        have hbot_S : ∀ z ∈ p_bot.support, z ≠ y₁ → z ∈ ctx.S := fun z hz hzy₁ ↦ by
          rw [Walk.support_copy] at hz
          have hzx₁ : z ≠ x₁ := fun h ↦ by
            rw [h, mem_support_drop_iff q₁ hj₀_le] at hz
            obtain ⟨j, hj₀j, hjL, hj_eq⟩ := hz
            have := hq₁.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
              (hj_eq.trans (Walk.getVert_zero q₁).symm)
            omega
          exact hq₁.2.2.2.2 z (mem_support_of_mem_drop hz) hzx₁ hzy₁
        exact ctx.absurd_of_cycle_bridges hc hc_odd (fun z hz _ _ ↦ hc_S z hz)
          hu₀_mem hw₀_mem huw hq₁.1 hq₁.2.1 hq₁.2.2.1 htb₁.reverse hp_bot_path
          htop_c hbot_c hdisj_tb htop_S hbot_S
      · let b₂ : G.Walk a y₁ := (q₁.drop m).copy hm_eq rfl
        have hb₂_path : b₂.IsPath := isPath_copy (hq₁.2.2.2.1.drop m) hm_eq rfl
        let p_bot : G.Walk y₁ u₀ := (t.append b₂).reverse
        have htb₂ : (t.append b₂).IsPath := isPath_append_of_inter_eq ht_path hb₂_path
          fun z hzt hzb ↦ by
            rw [Walk.support_copy] at hzb
            exact ht_q₁ z hzt (mem_support_of_mem_drop hzb)
        let p_top : G.Walk w₀ x₁ := ((q₁.take j₀).copy rfl hj₀_eq).reverse
        have hp_top_path : p_top.IsPath := (isPath_copy (hq₁.2.2.2.1.take j₀) rfl hj₀_eq).reverse
        have hdisj_bt : ∀ z ∈ p_bot.support, z ∉ p_top.support := fun z hz hztp ↦ by
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_append] at hz
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hztp
          rcases List.mem_append.mp hz with hzt | hzb₂
          · have hza : z = a := ht_q₁ z hzt (mem_support_of_mem_take hztp)
            rw [hza, mem_support_take_iff q₁ hj₀_le] at hztp
            obtain ⟨j, hj_le, hj_eq⟩ := hztp
            have := hq₁.2.2.2.1.getVert_injOn (by simp; omega) (by simp; omega)
              (hm_eq.trans hj_eq.symm)
            omega
          · rw [Walk.support_copy] at hzb₂
            exact notMem_drop_of_mem_take_of_lt hq₁.2.2.2.1 hjm hm_le hztp
              (List.mem_of_mem_tail hzb₂)
        have hbot_c : ∀ z ∈ p_bot.support, z ∈ c.support → z = u₀ := fun z hz hzc ↦ by
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_append] at hz
          rcases List.mem_append.mp hz with hzt | hzb₂
          · exact ht_c z hzt hzc
          · rw [Walk.support_copy] at hzb₂
            have hzw : z = w₀ := huniq₁ z (mem_support_of_mem_drop (List.mem_of_mem_tail hzb₂)) hzc
            have hw₀_take : w₀ ∈ (q₁.take j₀).support := by
              rw [← hj₀_eq]; exact (q₁.take j₀).end_mem_support
            have hw_not := notMem_drop_of_mem_take_of_lt hq₁.2.2.2.1 hjm hm_le hw₀_take
            exact False.elim (hw_not (hzw ▸ List.mem_of_mem_tail hzb₂))
        have htop_c : ∀ z ∈ p_top.support, z ∈ c.support → z = w₀ := fun z hz hzc ↦ by
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
          exact huniq₁ z (mem_support_of_mem_take hz) hzc
        have hbot_S : ∀ z ∈ p_bot.support, z ≠ y₁ → z ∈ ctx.S := fun z hz hzy₁ ↦ by
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_append] at hz
          rcases List.mem_append.mp hz with hzt | hzb₂
          · have hzx₀ : z ≠ x₀ := fun h ↦ by
              have hzt' := hzt
              rw [h, mem_support_take_iff p₁ hk_le] at hzt'
              obtain ⟨j, hj_le, hj_eq⟩ := hzt'
              have hp₁_end : p₁.getVert p₁.length = x₀ := Walk.getVert_length p₁
              have hjp : j = p₁.length := hp₁_path.getVert_injOn (by simp; omega) (by simp)
                (hj_eq.trans hp₁_end.symm)
              have hkp : k = p₁.length := by omega
              have hax₀ : a = x₀ := by rw [← hkp] at hp₁_end; exact hp₁_end
              rcases Nat.eq_or_lt_of_le hm_le with hmL | hm_lt
              · rw [hmL, Walk.getVert_length] at hm_eq
                exact hzy₁ (h.trans (hax₀.symm.trans hm_eq.symm))
              · have haS : a ∈ ctx.S := hq₁.2.2.2.2 a hpk_q₁
                  (fun h' ↦ by
                    have := hq₁.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
                      (hm_eq.trans (h'.trans (Walk.getVert_zero q₁).symm))
                    omega)
                  (fun h' ↦ by
                    have := hq₁.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
                      (hm_eq.trans (h'.trans (Walk.getVert_length q₁).symm))
                    omega)
                exact Finset.disjoint_left.mp ctx.hS_disj (hax₀ ▸ hq₀.1) haS
            exact hq₀.2.2.2.2 z (hp₁_sub_q₀ z (mem_support_of_mem_take hzt)) hzx₀
              (fun h ↦ hy₀_not_p₁ (h ▸ mem_support_of_mem_take hzt))
          · rw [Walk.support_copy] at hzb₂
            have hzx₁ : z ≠ x₁ := fun h ↦ by
              have hzd := List.mem_of_mem_tail hzb₂
              rw [h, mem_support_drop_iff q₁ hm_le] at hzd
              obtain ⟨j, hmj', hjL, hj_eq⟩ := hzd
              have := hq₁.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
                (hj_eq.trans (Walk.getVert_zero q₁).symm)
              omega
            exact hq₁.2.2.2.2 z (mem_support_of_mem_drop (List.mem_of_mem_tail hzb₂)) hzx₁ hzy₁
        have htop_S : ∀ z ∈ p_top.support, z ≠ x₁ → z ∈ ctx.S := fun z hz hzx₁ ↦ by
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
          have hzy₁ : z ≠ y₁ := fun h ↦ by
            rw [h, mem_support_take_iff q₁ hj₀_le] at hz
            obtain ⟨j, hj_le, hj_eq⟩ := hz
            have := hq₁.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
              (hj_eq.trans (Walk.getVert_length q₁).symm)
            omega
          exact hq₁.2.2.2.2 z (mem_support_of_mem_take hz) hzx₁ hzy₁
        exact ctx.absurd_of_cycle_bridges hc hc_odd (fun z hz _ _ ↦ hc_S z hz)
          hu₀_mem hw₀_mem huw hq₁.2.1 hq₁.1 hq₁.2.2.1.symm htb₂.reverse hp_top_path
          hbot_c htop_c hdisj_bt hbot_S htop_S
    · let p₂ : G.Walk w₀ x₁ := ((q₁.take j₀).copy rfl hj₀_eq).reverse
      have hp₂_path : p₂.IsPath := (isPath_copy (hq₁.2.2.2.1.take j₀) rfl hj₀_eq).reverse
      have hdisj_12 : ∀ z ∈ p₁_fwd.support, z ∉ p₂.support := fun z hz hzp₂ ↦ by
        rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hzp₂
        have hzp₁ : z ∈ p₁.support := by
          rw [Walk.support_reverse, List.mem_reverse]; exact hz
        exact hhit ⟨z, hzp₁, mem_support_of_mem_take hzp₂⟩
      have hp₁_c : ∀ z ∈ p₁_fwd.support, z ∈ c.support → z = u₀ := fun z hz hzc ↦ by
        rw [Walk.support_copy] at hz
        exact huniq₀ z (mem_support_of_mem_take hz) hzc
      have hp₂_c : ∀ z ∈ p₂.support, z ∈ c.support → z = w₀ := fun z hz hzc ↦ by
        rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
        exact huniq₁ z (mem_support_of_mem_take hz) hzc
      have hp₁_S : ∀ z ∈ p₁_fwd.support, z ≠ x₀ → z ∈ ctx.S := fun z hz hzx₀ ↦ by
        rw [Walk.support_copy] at hz
        have hzy₀ : z ≠ y₀ := fun h ↦ by
          rw [h, mem_support_take_iff q₀ hi₀_le] at hz
          obtain ⟨j, hj_le, hj_eq⟩ := hz
          have := hq₀.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
            (hj_eq.trans (Walk.getVert_length q₀).symm)
          omega
        exact hq₀.2.2.2.2 z (mem_support_of_mem_take hz) hzx₀ hzy₀
      have hp₂_S : ∀ z ∈ p₂.support, z ≠ x₁ → z ∈ ctx.S := fun z hz hzx₁ ↦ by
        rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
        have hzy₁ : z ≠ y₁ := fun h ↦ by
          rw [h, mem_support_take_iff q₁ hj₀_le] at hz
          obtain ⟨j, hj_le, hj_eq⟩ := hz
          have := hq₁.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
            (hj_eq.trans (Walk.getVert_length q₁).symm)
          omega
        exact hq₁.2.2.2.2 z (mem_support_of_mem_take hz) hzx₁ hzy₁
      exact ctx.absurd_of_cycle_bridges hc hc_odd (fun z hz _ _ ↦ hc_S z hz)
        hu₀_mem hw₀_mem huw hq₀.1 hq₁.1 hx₁₀.symm hp₁_fwd_path hp₂_path
        hp₁_c hp₂_c hdisj_12 hp₁_S hp₂_S

private lemma ParityCtx.isBipartite_induce_core {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (ctx : ParityCtx G) :
    (G.induce ((ctx.W ∪ ctx.extSet : Finset V) : Set V)).IsBipartite := by
  refine isBipartite_of_forall_not_odd_isCycle _ fun {v₀} c₀ hc₀ ↦ ?_
  by_contra hnot_even
  have hodd₀ : Odd c₀.length := Nat.not_even_iff_odd.mp hnot_even
  let f := (Embedding.induce (G := G) ((ctx.W ∪ ctx.extSet : Finset V) : Set V)).toHom
  let c : G.Walk v₀.1 v₀.1 := c₀.map f
  have hc : c.IsCycle := hc₀.map Subtype.val_injective
  have hc_odd : Odd c.length := (Walk.length_map f c₀).symm ▸ hodd₀
  have hc_sub : ∀ z ∈ c.support, z ∈ ctx.W ∪ ctx.extSet := fun z hz ↦ by
    have hz' : z ∈ (c₀.map f).support := hz
    rw [Walk.support_map, List.mem_map] at hz'
    obtain ⟨w, _, rfl⟩ := hz'
    exact w.2
  by_cases hW : ∃ x ∈ c.support, x ∈ ctx.W
  · obtain ⟨x, hx_c, hxW⟩ := hW
    by_cases htwo : ∃ y ∈ c.support, y ∈ ctx.W ∧ y ≠ x
    · obtain ⟨y, hy_c, hyW, hyx⟩ := htwo
      exact ctx.not_odd_cycle_two_W hc hc_odd hc_sub hx_c hy_c hxW hyW hyx.symm
    · push Not at htwo
      exact ctx.not_odd_cycle_one_W hc hc_odd hc_sub hx_c hxW htwo
  · push Not at hW
    exact ctx.not_odd_cycle_zero_W hc hc_odd hc_sub hW

private lemma ParityCtx.not_sPath_through_compl {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (ctx : ParityCtx G)
    {c₁ c₂ u : V} (hc₁ : c₁ ∈ ctx.W ∪ ctx.extSet) (hc₂ : c₂ ∈ ctx.W ∪ ctx.extSet)
    (hc₁₂ : c₁ ≠ c₂) {p : G.Walk c₁ c₂} (hp : p.IsPath)
    (hp_int : ∀ z ∈ p.support, z ≠ c₁ → z ≠ c₂ → z ∈ ctx.S \ ctx.extSet)
    (hu : u ∈ p.support) (huc₁ : u ≠ c₁) (huc₂ : u ≠ c₂) : False := by
  have hu_S' : u ∈ ctx.S \ ctx.extSet := hp_int u hu huc₁ huc₂
  have hu_not_U : u ∉ ctx.extSet := (Finset.mem_sdiff.mp hu_S').2
  have kill_with : ∀ {x y : V} (q : G.Walk x y), IsSPath G ctx.W ctx.S q → u ∈ q.support →
      False := fun q hq huq ↦ by
    have huS : u ∈ ctx.S := (Finset.mem_sdiff.mp hu_S').1
    exact hu_not_U (ctx.mem_extSet.mpr ⟨huS, _, _, q, hq, huq⟩)
  have one_in_U_one_in_W : ∀ {a b : V} (haU : a ∈ ctx.extSet) (hbW : b ∈ ctx.W)
      {r : G.Walk a b}, r.IsPath → (∀ z ∈ r.support, z ≠ a → z ≠ b → z ∈ ctx.S \ ctx.extSet) →
      u ∈ r.support → False := fun {a b} haU hbW {r} hr hr_int hur ↦ by
    have hab : a ≠ b :=
      fun h ↦ Finset.disjoint_left.mp ctx.hS_disj hbW (h ▸ ctx.extSet_subset_S haU)
    obtain ⟨-, x₀, y₀, q₀, hq₀, ha_q₀⟩ := ctx.mem_extSet.mp haU
    obtain ⟨x₁, y₁, q, hq, ha_q, hx₁_ne⟩ :
        ∃ x₁ y₁ : V, ∃ q : G.Walk x₁ y₁, IsSPath G ctx.W ctx.S q ∧ a ∈ q.support ∧ x₁ ≠ b := by
      by_cases hx₀b : x₀ = b
      · exact ⟨y₀, x₀, q₀.reverse, hq₀.reverse,
          Walk.support_reverse q₀ ▸ List.mem_reverse.mpr ha_q₀, hx₀b ▸ hq₀.2.2.1.symm⟩
      · exact ⟨x₀, y₀, q₀, hq₀, ha_q₀, hx₀b⟩
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha_q
    have hi_lt : i < q.length := Nat.lt_of_le_of_ne hi_le fun hL ↦ by
      rw [hL, Walk.getVert_length] at hi_eq
      exact Finset.disjoint_left.mp ctx.hS_disj (hi_eq ▸ hq.2.1) (ctx.extSet_subset_S haU)
    let q_pre : G.Walk x₁ a := (q.take i).copy rfl hi_eq
    have hq_pre : q_pre.IsPath := isPath_copy (hq.2.2.2.1.take i) rfl hi_eq
    have hinter : ∀ z ∈ q_pre.support, z ∈ r.support → z = a := fun z hz hzr ↦ by
      by_contra hza
      rw [Walk.support_copy] at hz
      have hzq : z ∈ q.support := mem_support_of_mem_take hz
      have hzc : z ∈ ctx.W ∪ ctx.extSet := ctx.sPath_support_subset_core hq z hzq
      have hzb : z ≠ b := fun h ↦ by
        subst h
        by_cases hzx₁ : z = x₁; · exact hx₁_ne hzx₁.symm
        by_cases hzy₁ : z = y₁
        · rw [hzy₁, mem_support_take_iff q hi_le] at hz
          obtain ⟨j, hj_le, hj_eq⟩ := hz
          have := hq.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
            (hj_eq.trans (Walk.getVert_length q).symm)
          omega
        · exact Finset.disjoint_left.mp ctx.hS_disj hbW (hq.2.2.2.2 z hzq hzx₁ hzy₁)
      have hz_S' := hr_int z hzr hza hzb
      have hz_C' : z ∉ ctx.W ∪ ctx.extSet := fun h ↦
        (Finset.mem_union.mp h).elim
          (Finset.disjoint_left.mp ctx.hS_disj · (Finset.mem_sdiff.mp hz_S').1)
          (Finset.mem_sdiff.mp hz_S').2
      exact hz_C' hzc
    have happ_path : (q_pre.append r).IsPath := isPath_append_of_inter_eq hq_pre hr hinter
    have happ_S : IsSPath G ctx.W ctx.S (q_pre.append r) := by
      refine ⟨hq.1, hbW, hx₁_ne, happ_path, fun z hz hzx₁ hzb ↦ ?_⟩
      rw [Walk.support_append] at hz
      rcases List.mem_append.mp hz with hzq_pre | hzr
      · rw [Walk.support_copy] at hzq_pre
        have hzy₁ : z ≠ y₁ := fun h ↦ by
          rw [h, mem_support_take_iff q hi_le] at hzq_pre
          obtain ⟨j, hj_le, hj_eq⟩ := hzq_pre
          have := hq.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
            (hj_eq.trans (Walk.getVert_length q).symm)
          omega
        exact hq.2.2.2.2 z (mem_support_of_mem_take hzq_pre) hzx₁ hzy₁
      · by_cases hza : z = a
        · exact hza ▸ ctx.extSet_subset_S haU
        · exact (Finset.mem_sdiff.mp (hr_int z (List.mem_of_mem_tail hzr) hza hzb)).1
    refine kill_with (q_pre.append r) happ_S ?_
    rw [Walk.support_append]
    refine List.mem_append_right _ ?_
    rcases hr_eq : r with _ | ⟨_, r'⟩
    · exact False.elim (hab rfl)
    · rw [hr_eq, Walk.support_cons, List.mem_cons] at hur
      rw [Walk.support_cons, List.tail_cons]
      exact hur.resolve_left (fun h ↦ hu_not_U (h ▸ haU))
  rcases Finset.mem_union.mp hc₁ with hc₁W | hc₁U <;>
    rcases Finset.mem_union.mp hc₂ with hc₂W | hc₂U
  · exact kill_with p ⟨hc₁W, hc₂W, hc₁₂, hp, fun z hz h₁ h₂ ↦
      (Finset.mem_sdiff.mp (hp_int z hz h₁ h₂)).1⟩ hu
  · exact one_in_U_one_in_W hc₂U hc₁W hp.reverse
      (fun z hz h₂ h₁ ↦ hp_int z (List.mem_reverse.mp (Walk.support_reverse p ▸ hz)) h₁ h₂)
      (Walk.support_reverse p ▸ List.mem_reverse.mpr hu)
  · exact one_in_U_one_in_W hc₁U hc₂W hp hp_int hu
  · obtain ⟨-, x₁, y₁, q₁, hq₁, hc₁_q₁⟩ := ctx.mem_extSet.mp hc₁U
    obtain ⟨-, x₂', y₂', q₂', hq₂', hc₂_q₂'⟩ := ctx.mem_extSet.mp hc₂U
    obtain ⟨x₂, y₂, q₂, hq₂, hc₂_q₂, hx₂₁⟩ :
        ∃ x₂ y₂ : V, ∃ q₂ : G.Walk x₂ y₂, IsSPath G ctx.W ctx.S q₂ ∧ c₂ ∈ q₂.support ∧
          x₂ ≠ x₁ := by
      by_cases hxeq : x₂' = x₁
      · exact ⟨y₂', x₂', q₂'.reverse, hq₂'.reverse,
          Walk.support_reverse q₂' ▸ List.mem_reverse.mpr hc₂_q₂',
          hxeq ▸ hq₂'.2.2.1.symm⟩
      · exact ⟨x₂', y₂', q₂', hq₂', hc₂_q₂', hxeq⟩
    obtain ⟨i₁, hi₁_eq, hi₁_le⟩ := Walk.mem_support_iff_exists_getVert.mp hc₁_q₁
    obtain ⟨j₀, hj₀_eq, hj₀_le⟩ := Walk.mem_support_iff_exists_getVert.mp hc₂_q₂
    have hi₁_pos : 0 < i₁ := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Walk.getVert_zero] at hi₁_eq
      exact Finset.disjoint_left.mp ctx.hS_disj (hi₁_eq ▸ hq₁.1) (ctx.extSet_subset_S hc₁U)
    have hi₁_lt : i₁ < q₁.length := Nat.lt_of_le_of_ne hi₁_le fun hL ↦ by
      rw [hL, Walk.getVert_length] at hi₁_eq
      exact Finset.disjoint_left.mp ctx.hS_disj (hi₁_eq ▸ hq₁.2.1) (ctx.extSet_subset_S hc₁U)
    have hj₀_pos : 0 < j₀ := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Walk.getVert_zero] at hj₀_eq
      exact Finset.disjoint_left.mp ctx.hS_disj (hj₀_eq ▸ hq₂.1) (ctx.extSet_subset_S hc₂U)
    have hj₀_lt : j₀ < q₂.length := Nat.lt_of_le_of_ne hj₀_le fun hL ↦ by
      rw [hL, Walk.getVert_length] at hj₀_eq
      exact Finset.disjoint_left.mp ctx.hS_disj (hj₀_eq ▸ hq₂.2.1) (ctx.extSet_subset_S hc₂U)
    let b₁_fwd : G.Walk x₁ c₁ := (q₁.take i₁).copy rfl hi₁_eq
    have hb₁_fwd_path : b₁_fwd.IsPath := isPath_copy (hq₁.2.2.2.1.take i₁) rfl hi₁_eq
    let b₁ : G.Walk c₁ x₁ := b₁_fwd.reverse
    have hb₁_path : b₁.IsPath := hb₁_fwd_path.reverse
    have hb₁_sub_C : ∀ z ∈ b₁.support, z ∈ ctx.W ∪ ctx.extSet := fun z hz ↦ by
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
      exact ctx.sPath_support_subset_core hq₁ z (mem_support_of_mem_take hz)
    have hp_avoid_C : ∀ z ∈ p.support, z ∈ ctx.W ∪ ctx.extSet → z = c₁ ∨ z = c₂ :=
      fun z hz hzc ↦ by
        by_contra hnot
        push Not at hnot
        have hzS' := hp_int z hz hnot.1 hnot.2
        exact (Finset.mem_union.mp hzc).elim
          (Finset.disjoint_left.mp ctx.hS_disj · (Finset.mem_sdiff.mp hzS').1)
          (Finset.mem_sdiff.mp hzS').2
    have splice : ∀ (x y : V), x ∈ ctx.W → y ∈ ctx.W → x ≠ y →
        ∀ (r₁ : G.Walk x c₁) (r₂ : G.Walk c₂ y),
        r₁.IsPath → r₂.IsPath →
        (∀ z ∈ r₁.support, z ∈ ctx.W ∪ ctx.extSet) →
        (∀ z ∈ r₂.support, z ∈ ctx.W ∪ ctx.extSet) →
        (∀ z ∈ r₁.support, z ∉ r₂.support) →
        (∀ z ∈ r₁.support, z ≠ x → z ∈ ctx.S) →
        (∀ z ∈ r₂.support, z ≠ y → z ∈ ctx.S) → False :=
      fun x y hxW hyW hxy r₁ r₂ hr₁ hr₂ hr₁_C hr₂_C hdisj hr₁_S hr₂_S ↦ by
        have hc₂_not : c₂ ∉ r₁.support := fun h ↦ hdisj c₂ h r₂.start_mem_support
        have hc₁_not : c₁ ∉ r₂.support := fun h ↦ hdisj c₁ r₁.end_mem_support h
        have hr₁p : (r₁.append p).IsPath := isPath_append_of_inter_eq hr₁ hp fun z hz₁ hzp ↦
          (hp_avoid_C z hzp (hr₁_C z hz₁)).resolve_right (fun h ↦ hc₂_not (h ▸ hz₁))
        have hr₁pr₂ : ((r₁.append p).append r₂).IsPath :=
          isPath_append_of_inter_eq hr₁p hr₂ fun z hzp hz₂ ↦ by
            rw [Walk.support_append] at hzp
            rcases List.mem_append.mp hzp with hz₁ | hzp'
            · exact False.elim (hdisj z hz₁ hz₂)
            · exact (hp_avoid_C z (List.mem_of_mem_tail hzp') (hr₂_C z hz₂)).resolve_left
                (fun h ↦ hc₁_not (h ▸ hz₂))
        have hs_path : IsSPath G ctx.W ctx.S ((r₁.append p).append r₂) := by
          refine ⟨hxW, hyW, hxy, hr₁pr₂, fun z hz hzx hzy ↦ ?_⟩
          rw [Walk.support_append] at hz
          rcases List.mem_append.mp hz with hz₁p | hz₂
          · rw [Walk.support_append] at hz₁p
            rcases List.mem_append.mp hz₁p with hz₁ | hzp
            · exact hr₁_S z hz₁ hzx
            · have hzp' := List.mem_of_mem_tail hzp
              by_cases hzc₂ : z = c₂
              · exact hzc₂ ▸ ctx.extSet_subset_S hc₂U
              · by_cases hzc₁ : z = c₁
                · exact hzc₁ ▸ ctx.extSet_subset_S hc₁U
                · exact (Finset.mem_sdiff.mp (hp_int z hzp' hzc₁ hzc₂)).1
          · exact hr₂_S z (List.mem_of_mem_tail hz₂) hzy
        have hu_mem : u ∈ ((r₁.append p).append r₂).support := by
          rw [Walk.support_append, Walk.support_append]
          refine List.mem_append_left _ (List.mem_append_right _ ?_)
          rcases hp_eq : p with _ | ⟨_, p'⟩
          · exact False.elim (hc₁₂ rfl)
          · rw [hp_eq, Walk.support_cons, List.mem_cons] at hu
            rw [Walk.support_cons, List.tail_cons]
            exact hu.resolve_left huc₁
        exact kill_with ((r₁.append p).append r₂) hs_path hu_mem
    have hb₁_S : ∀ z ∈ b₁.support, z ≠ x₁ → z ∈ ctx.S := fun z hz hzx₁ ↦ by
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
      have hzy₁ : z ≠ y₁ := fun h ↦ by
        rw [h, mem_support_take_iff q₁ (by omega : i₁ ≤ q₁.length)] at hz
        obtain ⟨j, hj_le, hj_eq⟩ := hz
        have := hq₁.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
          (hj_eq.trans (Walk.getVert_length q₁).symm)
        omega
      exact hq₁.2.2.2.2 z (mem_support_of_mem_take hz) hzx₁ hzy₁
    by_cases hhit : ∃ z ∈ b₁.support, z ∈ q₂.support
    · obtain ⟨k, hk_le, hbk_q₂, hk_min⟩ := exists_min_index_hit b₁ (· ∈ q₂.support) hhit
      let a : V := b₁.getVert k
      obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hbk_q₂
      let t : G.Walk c₁ a := b₁.take k
      have ht_path : t.IsPath := hb₁_path.take k
      have ht_q₂ : ∀ z ∈ t.support, z ∈ q₂.support → z = a := fun z hz hzq₂ ↦ by
        rw [mem_support_take_iff b₁ hk_le] at hz
        obtain ⟨j, hj_le, hj_eq⟩ := hz
        rcases Nat.eq_or_lt_of_le hj_le with rfl | hlt
        · exact hj_eq.symm
        · exact False.elim (hk_min j hlt (hj_eq.symm ▸ hzq₂))
      have ht_C : ∀ z ∈ t.support, z ∈ ctx.W ∪ ctx.extSet := fun z hz ↦
        hb₁_sub_C z (mem_support_of_mem_take hz)
      have hx₁_t : x₁ ∈ t.support → a = x₁ := fun hx₁ ↦ by
        rw [mem_support_take_iff b₁ hk_le] at hx₁
        obtain ⟨j, hj_le, hj_eq⟩ := hx₁
        have hjp := hb₁_path.getVert_injOn (by simp; omega) (by simp)
          (hj_eq.trans (Walk.getVert_length b₁).symm)
        have hkL : k = b₁.length := by omega
        change b₁.getVert k = x₁
        rw [hkL, Walk.getVert_length]
      rcases Nat.lt_trichotomy m j₀ with hmj | rfl | hjm
      · let b₁' : G.Walk a x₂ := ((q₂.take m).copy rfl hm_eq).reverse
        have hb₁'_path : b₁'.IsPath := (isPath_copy (hq₂.2.2.2.1.take m) rfl hm_eq).reverse
        have htb₁' : (t.append b₁').IsPath := isPath_append_of_inter_eq ht_path hb₁'_path
          fun z hzt hzb ↦ by
            rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hzb
            exact ht_q₂ z hzt (mem_support_of_mem_take hzb)
        let r₁ : G.Walk x₂ c₁ := (t.append b₁').reverse
        let r₂ : G.Walk c₂ y₂ := (q₂.drop j₀).copy hj₀_eq rfl
        have hdisj : ∀ z ∈ r₁.support, z ∉ r₂.support := fun z hz₁ hz₂ ↦ by
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_append] at hz₁
          rw [Walk.support_copy] at hz₂
          rcases List.mem_append.mp hz₁ with hzt | hzb
          · have hza := ht_q₂ z hzt (mem_support_of_mem_drop hz₂)
            rw [hza, mem_support_drop_iff q₂ hj₀_le] at hz₂
            obtain ⟨j, hj₀j, hjL, hj_eq⟩ := hz₂
            have := hq₂.2.2.2.1.getVert_injOn (by simp; omega) (by simp; omega)
              (hm_eq.trans hj_eq.symm)
            omega
          · have hzb' := List.mem_of_mem_tail hzb
            rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hzb'
            exact notMem_drop_of_mem_take_of_lt hq₂.2.2.2.1 hmj hj₀_le hzb' hz₂
        refine splice x₂ y₂ hq₂.1 hq₂.2.1 hq₂.2.2.1 r₁ r₂ htb₁'.reverse
          (isPath_copy (hq₂.2.2.2.1.drop j₀) hj₀_eq rfl) ?_ ?_ hdisj ?_ ?_
        · intro z hz
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_append] at hz
          rcases List.mem_append.mp hz with hzt | hzb
          · exact ht_C z hzt
          · have hzb' := List.mem_of_mem_tail hzb
            rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hzb'
            exact ctx.sPath_support_subset_core hq₂ z (mem_support_of_mem_take hzb')
        · intro z hz; rw [Walk.support_copy] at hz
          exact ctx.sPath_support_subset_core hq₂ z (mem_support_of_mem_drop hz)
        · intro z hz hzx₂
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_append] at hz
          rcases List.mem_append.mp hz with hzt | hzb
          · have hzx₁ : z ≠ x₁ := fun h ↦ by
              have hax₁ : a = x₁ := hx₁_t (h ▸ hzt)
              rcases Nat.eq_zero_or_pos m with rfl | hm_pos
              · rw [Walk.getVert_zero] at hm_eq
                exact hx₂₁ (hm_eq.trans hax₁)
              · have haS : a ∈ ctx.S := hq₂.2.2.2.2 a hbk_q₂
                  (fun h' ↦ by
                    have := hq₂.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
                      (hm_eq.trans (h'.trans (Walk.getVert_zero q₂).symm))
                    omega)
                  (fun h' ↦ by
                    have := hq₂.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
                      (hm_eq.trans (h'.trans (Walk.getVert_length q₂).symm))
                    omega)
                exact Finset.disjoint_left.mp ctx.hS_disj (hax₁ ▸ hq₁.1) haS
            exact hb₁_S z (mem_support_of_mem_take hzt) hzx₁
          · have hzb' := List.mem_of_mem_tail hzb
            rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hzb'
            have hzy₂ : z ≠ y₂ := fun h ↦ by
              have hzb'' := hzb'
              rw [h, mem_support_take_iff q₂ (by omega : m ≤ q₂.length)] at hzb''
              obtain ⟨j, hj_le, hj_eq⟩ := hzb''
              have := hq₂.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
                (hj_eq.trans (Walk.getVert_length q₂).symm)
              omega
            exact hq₂.2.2.2.2 z (mem_support_of_mem_take hzb') hzx₂ hzy₂
        · intro z hz hzy₂; rw [Walk.support_copy] at hz
          have hzx₂ : z ≠ x₂ := fun h ↦ by
            rw [h, mem_support_drop_iff q₂ hj₀_le] at hz
            obtain ⟨j, hj₀j, hjL, hj_eq⟩ := hz
            have := hq₂.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
              (hj_eq.trans (Walk.getVert_zero q₂).symm)
            omega
          exact hq₂.2.2.2.2 z (mem_support_of_mem_drop hz) hzx₂ hzy₂
      · have ha_c₂ : a = c₂ := hm_eq.symm.trans hj₀_eq
        have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
          have : b₁.getVert k = c₁ := by rw [hk0, Walk.getVert_zero]
          exact hc₁₂ (this.symm.trans ha_c₂)
        let r₁ : G.Walk y₁ c₁ := ((q₁.drop i₁).copy hi₁_eq rfl).reverse
        let r₂ : G.Walk c₂ x₁ := (b₁.drop k).copy ha_c₂ rfl
        have hdisj : ∀ z ∈ r₁.support, z ∉ r₂.support := fun z hz₁ hz₂ ↦ by
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz₁
          rw [Walk.support_copy] at hz₂
          have hzb₁ : z ∈ b₁.support := mem_support_of_mem_drop hz₂
          have hztake : z ∈ (q₁.take i₁).support := by
            rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hzb₁; exact hzb₁
          have hzc₁ : z = c₁ := by
            rw [← hi₁_eq]; exact eq_getVert_of_mem_take_of_mem_drop hq₁.2.2.2.1 hi₁_le hztake hz₁
          rw [hzc₁, mem_support_drop_iff b₁ hk_le] at hz₂
          obtain ⟨j, hkj, hjL, hj_eq⟩ := hz₂
          have := hb₁_path.getVert_injOn (by simp; omega) (by simp)
            (hj_eq.trans (Walk.getVert_zero b₁).symm)
          omega
        refine splice y₁ x₁ hq₁.2.1 hq₁.1 hq₁.2.2.1.symm r₁ r₂
          (isPath_copy (hq₁.2.2.2.1.drop i₁) hi₁_eq rfl).reverse
          (isPath_copy (hb₁_path.drop k) ha_c₂ rfl) ?_ ?_ hdisj ?_ ?_
        · intro z hz
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
          exact ctx.sPath_support_subset_core hq₁ z (mem_support_of_mem_drop hz)
        · intro z hz; rw [Walk.support_copy] at hz
          exact hb₁_sub_C z (mem_support_of_mem_drop hz)
        · intro z hz hzy₁
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
          have hzx₁ : z ≠ x₁ := fun h ↦ by
            rw [h, mem_support_drop_iff q₁ hi₁_le] at hz
            obtain ⟨j, hij, hjL, hj_eq⟩ := hz
            have := hq₁.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
              (hj_eq.trans (Walk.getVert_zero q₁).symm)
            omega
          exact hq₁.2.2.2.2 z (mem_support_of_mem_drop hz) hzx₁ hzy₁
        · intro z hz hzx₁; rw [Walk.support_copy] at hz
          exact hb₁_S z (mem_support_of_mem_drop hz) hzx₁
      · let b₂' : G.Walk a y₂ := (q₂.drop m).copy hm_eq rfl
        have hb₂'_path : b₂'.IsPath := isPath_copy (hq₂.2.2.2.1.drop m) hm_eq rfl
        have htb₂' : (t.append b₂').IsPath := isPath_append_of_inter_eq ht_path hb₂'_path
          fun z hzt hzb ↦ by
            rw [Walk.support_copy] at hzb; exact ht_q₂ z hzt (mem_support_of_mem_drop hzb)
        let r₁ : G.Walk y₂ c₁ := (t.append b₂').reverse
        let r₂ : G.Walk c₂ x₂ := ((q₂.take j₀).copy rfl hj₀_eq).reverse
        have hdisj : ∀ z ∈ r₁.support, z ∉ r₂.support := fun z hz₁ hz₂ ↦ by
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_append] at hz₁
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz₂
          rcases List.mem_append.mp hz₁ with hzt | hzb
          · have hza := ht_q₂ z hzt (mem_support_of_mem_take hz₂)
            rw [hza, mem_support_take_iff q₂ hj₀_le] at hz₂
            obtain ⟨j, hj_le, hj_eq⟩ := hz₂
            have := hq₂.2.2.2.1.getVert_injOn (by simp; omega) (by simp; omega)
              (hm_eq.trans hj_eq.symm)
            omega
          · rw [Walk.support_copy] at hzb
            exact notMem_drop_of_mem_take_of_lt hq₂.2.2.2.1 hjm hm_le hz₂ (List.mem_of_mem_tail hzb)
        refine splice y₂ x₂ hq₂.2.1 hq₂.1 hq₂.2.2.1.symm r₁ r₂ htb₂'.reverse
          (isPath_copy (hq₂.2.2.2.1.take j₀) rfl hj₀_eq).reverse ?_ ?_ hdisj ?_ ?_
        · intro z hz
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_append] at hz
          rcases List.mem_append.mp hz with hzt | hzb
          · exact ht_C z hzt
          · rw [Walk.support_copy] at hzb
            exact ctx.sPath_support_subset_core hq₂ z
              (mem_support_of_mem_drop (List.mem_of_mem_tail hzb))
        · intro z hz
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
          exact ctx.sPath_support_subset_core hq₂ z (mem_support_of_mem_take hz)
        · intro z hz hzy₂
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_append] at hz
          rcases List.mem_append.mp hz with hzt | hzb
          · have hzx₁ : z ≠ x₁ := fun h ↦ by
              have hax₁ : a = x₁ := hx₁_t (h ▸ hzt)
              rcases Nat.eq_or_lt_of_le hm_le with hmL | hm_lt
              · rw [hmL, Walk.getVert_length] at hm_eq
                exact hzy₂ (h.trans (hax₁.symm.trans hm_eq.symm))
              · have haS : a ∈ ctx.S := hq₂.2.2.2.2 a hbk_q₂
                  (fun h' ↦ by
                    have := hq₂.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
                      (hm_eq.trans (h'.trans (Walk.getVert_zero q₂).symm))
                    omega)
                  (fun h' ↦ by
                    have := hq₂.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
                      (hm_eq.trans (h'.trans (Walk.getVert_length q₂).symm))
                    omega)
                exact Finset.disjoint_left.mp ctx.hS_disj (hax₁ ▸ hq₁.1) haS
            exact hb₁_S z (mem_support_of_mem_take hzt) hzx₁
          · rw [Walk.support_copy] at hzb
            have hzx₂ : z ≠ x₂ := fun h ↦ by
              have hzb' := List.mem_of_mem_tail hzb
              rw [h, mem_support_drop_iff q₂ hm_le] at hzb'
              obtain ⟨j, hmj', hjL, hj_eq⟩ := hzb'
              have := hq₂.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
                (hj_eq.trans (Walk.getVert_zero q₂).symm)
              omega
            exact hq₂.2.2.2.2 z (mem_support_of_mem_drop (List.mem_of_mem_tail hzb)) hzx₂ hzy₂
        · intro z hz hzx₂
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
          have hzy₂ : z ≠ y₂ := fun h ↦ by
            rw [h, mem_support_take_iff q₂ hj₀_le] at hz
            obtain ⟨j, hj_le, hj_eq⟩ := hz
            have := hq₂.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
              (hj_eq.trans (Walk.getVert_length q₂).symm)
            omega
          exact hq₂.2.2.2.2 z (mem_support_of_mem_take hz) hzx₂ hzy₂
    · let r₂ : G.Walk c₂ x₂ := ((q₂.take j₀).copy rfl hj₀_eq).reverse
      have hdisj : ∀ z ∈ b₁_fwd.support, z ∉ r₂.support := fun z hz₁ hz₂ ↦ by
        rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz₂
        exact hhit ⟨z, Walk.support_reverse b₁_fwd ▸ List.mem_reverse.mpr hz₁,
          mem_support_of_mem_take hz₂⟩
      refine splice x₁ x₂ hq₁.1 hq₂.1 hx₂₁.symm b₁_fwd r₂ hb₁_fwd_path
        (isPath_copy (hq₂.2.2.2.1.take j₀) rfl hj₀_eq).reverse ?_ ?_ hdisj ?_ ?_
      · intro z hz; exact hb₁_sub_C z (Walk.support_reverse b₁_fwd ▸ List.mem_reverse.mpr hz)
      · intro z hz
        rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
        exact ctx.sPath_support_subset_core hq₂ z (mem_support_of_mem_take hz)
      · intro z hz hzx₁
        exact hb₁_S z (Walk.support_reverse b₁_fwd ▸ List.mem_reverse.mpr hz) hzx₁
      · intro z hz hzx₂
        rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
        have hzy₂ : z ≠ y₂ := fun h ↦ by
          rw [h, mem_support_take_iff q₂ hj₀_le] at hz
          obtain ⟨j, hj_le, hj_eq⟩ := hz
          have := hq₂.2.2.2.1.getVert_injOn (by simp; omega) (by simp)
            (hj_eq.trans (Walk.getVert_length q₂).symm)
          omega
        exact hq₂.2.2.2.2 z (mem_support_of_mem_take hz) hzx₂ hzy₂

private lemma ParityCtx.exists_suspension_map {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (ctx : ParityCtx G) (hW : ctx.W.Nonempty) :
    let C := ctx.W ∪ ctx.extSet
    ∃ σ : V → V,
      (∀ u ∉ C, σ u ∈ C) ∧
      (∀ u ∉ C, ∀ z ∈ C, G.Adj u z → z = σ u) ∧
      (∀ u ∉ C, ∀ v ∉ C, G.Adj u v → σ u = σ v) := by
  classical
  let C : Finset V := ctx.W ∪ ctx.extSet
  let S' : Finset V := ctx.S \ ctx.extSet
  have hCS'_disj : Disjoint C S' := Finset.disjoint_left.mpr fun z hzC hzS' ↦ by
    have hz := Finset.mem_sdiff.mp hzS'
    exact (Finset.mem_union.mp hzC).elim
      (fun hW' ↦ Finset.disjoint_left.mp ctx.hS_disj hW' hz.1) hz.2
  have hv_mem : ∀ v : V, v ∉ C → v ∈ S' := fun v hvC ↦ by
    rcases ctx.hWS_union v with hvW | hvS
    · exact False.elim (hvC (Finset.mem_union_left _ hvW))
    · exact Finset.mem_sdiff.mpr ⟨hvS, fun hvU ↦ hvC (Finset.mem_union_right _ hvU)⟩
  let H := G.induce (S' : Set V)
  have hcomp_uniq : ∀ {u₁ u₂ : V} (hu₁ : u₁ ∈ S') (hu₂ : u₂ ∈ S')
      (hreach : H.Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩) {c₁ c₂ : V} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
      (hadj₁ : G.Adj c₁ u₁) (hadj₂ : G.Adj u₂ c₂), c₁ = c₂ := by
    intro u₁ u₂ hu₁ hu₂ hreach c₁ c₂ hc₁ hc₂ hadj₁ hadj₂
    by_contra hc₁₂
    let qH : H.Walk ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ := (Classical.choice hreach).bypass
    have hqH_path : qH.IsPath := Walk.bypass_isPath _
    let f := (Embedding.induce (G := G) (S' : Set V)).toHom
    let q : G.Walk u₁ u₂ := qH.map f
    have hq_path : q.IsPath := hqH_path.map Subtype.val_injective
    have hq_S' : ∀ z ∈ q.support, z ∈ S' := fun z hz ↦ by
      have hz' : z ∈ (qH.map f).support := hz
      rw [Walk.support_map, List.mem_map] at hz'; obtain ⟨w, _, rfl⟩ := hz'; exact w.2
    have hc₁_not_q : c₁ ∉ q.support := fun h ↦ Finset.disjoint_left.mp hCS'_disj hc₁ (hq_S' c₁ h)
    have hc₂_not_q : c₂ ∉ q.support := fun h ↦ Finset.disjoint_left.mp hCS'_disj hc₂ (hq_S' c₂ h)
    let p : G.Walk c₁ c₂ := Walk.cons hadj₁ (q.concat hadj₂)
    have hp_path : p.IsPath := by
      have hconcat : (q.concat hadj₂).IsPath := hq_path.concat hc₂_not_q hadj₂
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      refine ⟨fun hc₁_mem ↦ ?_, hconcat.support_nodup⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hc₁_mem
      exact hc₁_mem.elim hc₁_not_q hc₁₂
    have hp_int : ∀ z ∈ p.support, z ≠ c₁ → z ≠ c₂ → z ∈ S' := fun z hz hzc₁ hzc₂ ↦ by
      rw [Walk.support_cons, List.mem_cons, Walk.support_concat, List.mem_append,
        List.mem_singleton] at hz
      rcases hz with rfl | hzq | rfl
      · exact False.elim (hzc₁ rfl)
      · exact hq_S' z hzq
      · exact False.elim (hzc₂ rfl)
    have hu₁_p : u₁ ∈ p.support := by
      rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (q.concat hadj₂).start_mem_support
    have hu₁_c₁ : u₁ ≠ c₁ := fun h ↦ Finset.disjoint_left.mp hCS'_disj hc₁ (h ▸ hu₁)
    have hu₁_c₂ : u₁ ≠ c₂ := fun h ↦ Finset.disjoint_left.mp hCS'_disj hc₂ (h ▸ hu₁)
    exact ctx.not_sPath_through_compl hc₁ hc₂ hc₁₂ hp_path hp_int hu₁_p hu₁_c₁ hu₁_c₂
  obtain ⟨c₀, hc₀W⟩ := hW
  have hc₀C : c₀ ∈ C := Finset.mem_union_left _ hc₀W
  let σComp : H.ConnectedComponent → V := fun K ↦
    if h : ∃ c ∈ C, ∃ w : {x : V // x ∈ S'}, H.connectedComponentMk w = K ∧ G.Adj w.1 c
    then Classical.choose h else c₀
  have hσComp_mem : ∀ K, σComp K ∈ C := fun K ↦ by
    dsimp [σComp]; split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact hc₀C
  let σ : V → V := fun u ↦ if hu : u ∈ S' then σComp (H.connectedComponentMk ⟨u, hu⟩) else c₀
  refine ⟨σ, fun u huC ↦ ?_, fun u huC z hzC hadj ↦ ?_, fun u huC v hvC hadj ↦ ?_⟩
  · have huS' := hv_mem u huC; simp only [σ, dite_eq_left huS']; exact hσComp_mem _
  · have huS' := hv_mem u huC
    have hex : ∃ c ∈ C, ∃ w : {x : V // x ∈ S'},
        H.connectedComponentMk w = H.connectedComponentMk ⟨u, huS'⟩ ∧ G.Adj w.1 c :=
      ⟨z, hzC, ⟨u, huS'⟩, rfl, hadj⟩
    simp only [σ, dite_eq_left huS', σComp, dite_eq_left hex]
    obtain ⟨hc'C, w, hwK, hwadj⟩ := Classical.choose_spec hex
    exact hcomp_uniq huS' w.2 (ConnectedComponent.eq.mp hwK.symm) hzC hc'C hadj.symm hwadj
  · have huS' := hv_mem u huC; have hvS' := hv_mem v hvC
    have hcomp : H.connectedComponentMk ⟨u, huS'⟩ = H.connectedComponentMk ⟨v, hvS'⟩ :=
      ConnectedComponent.sound (Adj.reachable hadj)
    simp only [σ, dite_eq_left huS', dite_eq_left hvS', hcomp]

end CoreExtension

/-- Asymptotic form of the Zou–Li–Peng strong edge-stability theorem for odd-cycle-free graphs:
for `2 ≤ ℓ` and `2 ≤ r ≤ 2 * ℓ - 1`, every sufficiently large `cycleGraph (2 * ℓ + 1)`-free
finite simple graph with at least `(Fintype.card V - r) ^ 2 / 4 + (r + 1).choose 2` edges belongs
either to `IsBipartiteCoreSuspension (r + 1)` or to `IsSuspendedTuranClique (r + 1)`. -/
theorem exists_isBipartiteCoreSuspension_or_isSuspendedTuranClique_of_free_cycleGraph_odd.{u}
    {ℓ r : ℕ} (hℓ : 2 ≤ ℓ) (hr : 2 ≤ r) (hrℓ : r ≤ 2 * ℓ - 1) :
    ∃ n₀ : ℕ, ∀ ⦃V : Type u⦄ [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V → (_root_.SimpleGraph.cycleGraph (2 * ℓ + 1)).Free G →
      (Fintype.card V - r) ^ 2 / 4 + (r + 1).choose 2 ≤ G.edgeFinset.card →
      G.IsBipartiteCoreSuspension (r + 1) ∨ G.IsSuspendedTuranClique (r + 1) := by
  classical
  obtain ⟨n_core, hcore⟩ := exists_bipartite_core_of_free_cycleGraph_odd_nat.{u} hℓ hr
  refine ⟨max n_core (100000 * r ^ 2 + 1000 * ℓ + 1000), fun V _ G _ hn hfree hedges ↦ ?_⟩
  let n : ℕ := Fintype.card V
  have hn_core : n_core ≤ n := le_trans (le_max_left _ _) hn
  have hn_big : 100000 * r ^ 2 + 1000 * ℓ + 1000 ≤ n := le_trans (le_max_right _ _) hn
  have hchoose3 : 3 ≤ (r + 1).choose 2 := by
    have : 3 = (2 + 1).choose 2 := by decide
    rw [this]; exact Nat.choose_le_choose 2 (Nat.add_le_add_right hr 1)
  have h4edges : (n - r) ^ 2 ≤ 4 * G.edgeFinset.card := by
    change (n - r) ^ 2 / 4 + (r + 1).choose 2 ≤ G.edgeFinset.card at hedges
    have hdiv : (n - r) ^ 2 < 4 * ((n - r) ^ 2 / 4) + 4 := by omega
    omega
  obtain ⟨W, hW_bip, hW_card, _, hW_in, hW_out⟩ := hcore G hn_core hfree h4edges
  obtain ⟨A, B, hAB_disj, hAB_union, hA_indep, hB_indep, hW_edges⟩ :=
    bipartite_partition_of_isBipartite hW_bip
  obtain ⟨hS_le, hA_big, _, hparity⟩ := sPath_parity_of_bipartite_core_of_free_cycleGraph_odd
    hℓ hr hrℓ hn_big hfree hedges hAB_disj hAB_union hA_indep hB_indep hW_card hW_in hW_out hW_edges
  let S : Finset V := Finset.univ \ W
  have hW_ne : W.Nonempty := by
    have hA_pos : 0 < A.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hA_pos
    exact ⟨a, hAB_union ▸ Finset.mem_union_left _ ha⟩
  let ctx : ParityCtx G :=
    ⟨W, A, B, S, hAB_disj, hAB_union, disjoint_sdiff_self_right,
      fun v ↦ by
        by_cases hv : v ∈ W
        · exact Or.inl hv
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩),
      hparity⟩
  let C : Finset V := ctx.W ∪ ctx.extSet
  let S' : Finset V := Finset.univ \ C
  have hbip_C : (G.induce (C : Set V)).IsBipartite := ctx.isBipartite_induce_core
  obtain ⟨σ, hσ_mem, hσ_uniq, hσ_const⟩ := ctx.exists_suspension_map hW_ne
  have hS'_sub_S : S' ⊆ S := Finset.sdiff_subset_sdiff Subset.rfl Finset.subset_union_left
  have hS'_le : S'.card ≤ r := le_trans (Finset.card_le_card hS'_sub_S) hS_le
  by_cases hlt : S'.card < r
  · refine Or.inl ((isBipartiteCoreSuspension_iff_exists_map_sdiff (r + 1) G).mpr ⟨by omega, C, σ,
      fun _ ↦ hW_ne.mono Finset.subset_union_left, hbip_C, by change S'.card ≤ r + 1 - 2; omega,
      hσ_mem, hσ_uniq, hσ_const⟩)
  · have hS'_eq : S'.card = r := by omega
    have hC_card : C.card = n - r := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
      simp only [Finset.card_univ] at this
      change S'.card + C.card = n at this
      omega
    have hcut_le : G.cutEdgeCount C S' ≤ r := by
      rw [cutEdgeCount_eq_sum_degreeIn_right]
      calc ∑ u ∈ S', G.degreeIn C u
          ≤ ∑ _u ∈ S', 1 := Finset.sum_le_sum fun u hu ↦ by
            rw [degreeIn_def]
            refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_
            have hz₁' := (mem_neighborFinsetIn).mp hz₁
            have hz₂' := (mem_neighborFinsetIn).mp hz₂
            have huC : u ∉ C := (Finset.mem_sdiff.mp hu).2
            exact (hσ_uniq u huC z₁ hz₁'.1 hz₁'.2).trans (hσ_uniq u huC z₂ hz₂'.1 hz₂'.2).symm
        _ = S'.card := by simp
        _ = r := hS'_eq
    have hC_fintype : Fintype.card (C : Set V) = C.card := by simp
    have hC_edge_le : (G.induce (C : Set V)).edgeFinset.card ≤ (n - r) ^ 2 / 4 := by
      have h := (card_edgeFinset_le_turanTwo_of_isBipartite hbip_C).1
      rwa [hC_fintype, hC_card] at h
    have hS'_edge_le : (G.induce (S' : Set V)).edgeFinset.card ≤ r.choose 2 := by
      have h := card_edgeFinset_induce_le_choose_two G S'
      rwa [hS'_eq] at h
    have hsum_edges : G.cutEdgeCount C S' + (G.induce (C : Set V)).edgeFinset.card +
        (G.induce (S' : Set V)).edgeFinset.card = G.edgeFinset.card :=
      cutEdgeCount_compl_add_eq G C
    have hchoose_add : r.choose 2 + r = (r + 1).choose 2 := by
      have h : (r + 1).choose 2 = r + r.choose 2 := by
        simpa [Nat.choose_one_right] using Nat.choose_succ_succ r 1
      omega
    have hedges' : (n - r) ^ 2 / 4 + (r.choose 2 + r) ≤ G.edgeFinset.card := by
      change (n - r) ^ 2 / 4 + (r + 1).choose 2 ≤ G.edgeFinset.card at hedges
      omega
    have hcut_eq : G.cutEdgeCount C S' = r := by omega
    have hC_edge_eq : (G.induce (C : Set V)).edgeFinset.card = (n - r) ^ 2 / 4 := by omega
    have hS'_edge_eq : (G.induce (S' : Set V)).edgeFinset.card = r.choose 2 := by omega
    have hiso : Nonempty (G.induce (C : Set V) ≃g turanGraph (n - (r + 1) + 1) 2) := by
      have h := (card_edgeFinset_le_turanTwo_of_isBipartite hbip_C).2
      rw [hC_fintype, hC_card] at h
      have hnr : n - (r + 1) + 1 = n - r := by omega
      rw [hnr]
      exact h hC_edge_eq
    have hclique_S' : G.IsClique (S' : Set V) :=
      isClique_of_card_edgeFinset_induce_eq_choose_two (hS'_eq ▸ hS'_edge_eq)
    have hdeg_one : ∀ u ∈ S', G.degreeIn C u = 1 := by
      rw [cutEdgeCount_eq_sum_degreeIn_right] at hcut_eq
      have hsum1 : ∑ u ∈ S', G.degreeIn C u = ∑ _u ∈ S', 1 := by simpa [hS'_eq] using hcut_eq
      exact (Finset.sum_eq_sum_iff_of_le fun u hu ↦ by
        rw [degreeIn_def]
        refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_
        have hz₁' := (mem_neighborFinsetIn).mp hz₁
        have hz₂' := (mem_neighborFinsetIn).mp hz₂
        have huC : u ∉ C := (Finset.mem_sdiff.mp hu).2
        exact (hσ_uniq u huC z₁ hz₁'.1 hz₁'.2).trans
          (hσ_uniq u huC z₂ hz₂'.1 hz₂'.2).symm).mp hsum1
    have hadj_σ : ∀ u ∉ C, G.Adj u (σ u) := fun u huC ↦ by
      have huS' : u ∈ S' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huC⟩
      have hpos : 0 < (G.neighborFinsetIn C u).card := by
        rw [← degreeIn_def, hdeg_one u huS']; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      have hw' := (mem_neighborFinsetIn).mp hw
      exact (hσ_uniq u huC w hw'.1 hw'.2) ▸ hw'.2
    obtain ⟨u₀, hu₀S'⟩ := Finset.card_pos.mp (by omega : 0 < S'.card)
    have hu₀C : u₀ ∉ C := (Finset.mem_sdiff.mp hu₀S').2
    let x₀ : V := σ u₀
    have hx₀C : x₀ ∈ C := hσ_mem u₀ hu₀C
    have hσ_eq_x₀ : ∀ u ∉ C, σ u = x₀ := fun u huC ↦ by
      by_cases hu : u = u₀
      · subst hu; rfl
      · have huS' : u ∈ S' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huC⟩
        exact hσ_const u huC u₀ hu₀C (hclique_S' huS' hu₀S' hu)
    refine Or.inr ((isSuspendedTuranClique_def (r + 1) G).mpr ⟨by omega,
      by change r + 1 ≤ n; omega, C, x₀, hx₀C, by change C.card = n - (r + 1) + 1; omega,
      hiso, fun v₁ hv₁ v₂ hv₂ hv₁₂ ↦ ?_, fun u huC z hzC ↦ ?_⟩)
    · rcases hv₁ with rfl | hv₁C <;> rcases hv₂ with rfl | hv₂C
      · exact False.elim (hv₁₂ rfl)
      · exact (hσ_eq_x₀ v₂ hv₂C ▸ hadj_σ v₂ hv₂C).symm
      · exact hσ_eq_x₀ v₁ hv₁C ▸ hadj_σ v₁ hv₁C
      · exact hclique_S' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₁, hv₁C⟩)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₂, hv₂C⟩) hv₁₂
    · constructor
      · intro hadj; exact (hσ_uniq u huC z hzC hadj).trans (hσ_eq_x₀ u huC)
      · rintro rfl; exact hσ_eq_x₀ u huC ▸ hadj_σ u huC

end SimpleGraph

end PaperLib
