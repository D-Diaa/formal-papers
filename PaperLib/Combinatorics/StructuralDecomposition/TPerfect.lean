module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectPolytope

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith

/-!
# t-Perfect and h-Perfect Graphs

This module defines the odd-cycle-constrained polytope $\mathrm{TSTAB}(G)$ and the
clique-and-odd-cycle-constrained polytope $\mathrm{HSTAB}(G)$ of a simple graph $G$ on an
arbitrary (possibly infinite) vertex type, together with the properties
`PaperLib.SimpleGraph.IsTPerfect` and `PaperLib.SimpleGraph.IsHPerfect`, proved entirely under
standard Lean axioms.

## Main declarations

* `PaperLib.SimpleGraph.tStableSetPolytope`, `PaperLib.SimpleGraph.hStableSetPolytope`: the
  polytopes $\mathrm{TSTAB}(G)$ and $\mathrm{HSTAB}(G)$.
* `PaperLib.SimpleGraph.IsTPerfect`, `PaperLib.SimpleGraph.IsHPerfect`: predicates asserting
  $\mathrm{STAB}(G) = \mathrm{TSTAB}(G)$ and $\mathrm{STAB}(G) = \mathrm{HSTAB}(G)$.
* `PaperLib.SimpleGraph.convex_tStableSetPolytope`,
  `PaperLib.SimpleGraph.convex_hStableSetPolytope`: convexity over $\mathbb{R}$.
* `PaperLib.SimpleGraph.stableSetPolytope_subset_hStableSetPolytope`,
  `PaperLib.SimpleGraph.hStableSetPolytope_subset_tStableSetPolytope`,
  `PaperLib.SimpleGraph.stableSetPolytope_subset_tStableSetPolytope`,
  `PaperLib.SimpleGraph.hStableSetPolytope_eq_tStableSetPolytope_of_cliqueFree_three`: inclusions
  and coincidence on triangle-free graphs.
* `PaperLib.SimpleGraph.Embedding.isTPerfect`, `PaperLib.SimpleGraph.IsTPerfect.induce`,
  `PaperLib.SimpleGraph.Iso.isTPerfect_iff`, `PaperLib.SimpleGraph.Embedding.isHPerfect`,
  `PaperLib.SimpleGraph.IsHPerfect.induce`, `PaperLib.SimpleGraph.Iso.isHPerfect_iff`: hereditary
  and isomorphism invariance.
* `PaperLib.SimpleGraph.IsHPerfect.isTPerfect_of_cliqueFree_three`,
  `PaperLib.SimpleGraph.isHPerfect_of_stableSetPolytope_eq_fractionalStableSetPolytope`.
* `PaperLib.SimpleGraph.isTPerfect_top_fin_three`, `PaperLib.SimpleGraph.isHPerfect_top_fin_four`,
  `PaperLib.SimpleGraph.not_isTPerfect_top_fin_four`: separating witnesses on $K_3$ and $K_4$.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Cycle Summation and Walk-Lifting Helpers -/

section CycleHelpers

variable {V W : Type*} {G : SimpleGraph V}

private lemma walk_support_tail_length {u v : V} (p : G.Walk u v) :
    p.support.tail.length = p.length := by
  rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]

private lemma walk_support_isChain {a b : V} (p : G.Walk a b) :
    p.support.IsChain G.Adj := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    rw [Walk.support_cons, List.isChain_cons]
    refine ⟨?_, ih⟩
    intro z hz
    rw [List.head?_eq_some_head (Walk.support_ne_nil q), q.head_support] at hz
    cases hz
    exact hadj

private lemma walk_support_tail_isChain_of_isCycle {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    c.support.tail.IsChain G.Adj := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | cons _ q =>
    simp only [Walk.support_cons, List.tail_cons]
    exact walk_support_isChain q

private lemma walk_support_tail_ne_nil_of_isCycle {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    c.support.tail ≠ [] := by
  intro hnil
  have hlen := walk_support_tail_length c
  rw [hnil, List.length_nil] at hlen
  have := hc.three_le_length
  omega

private lemma walk_support_tail_getLast_of_isCycle {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    c.support.tail.getLast (walk_support_tail_ne_nil_of_isCycle hc) = u := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | cons _ q =>
    simp only [Walk.support_cons, List.tail_cons]
    exact q.getLast_support

private lemma mem_walk_support_iff_mem_tail_of_isCycle {u x : V} {c : G.Walk u u}
    (hc : c.IsCycle) : x ∈ c.support ↔ x ∈ c.support.tail := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | cons _ q =>
    simp only [Walk.support_cons, List.mem_cons, List.tail_cons]
    exact ⟨fun hx ↦ hx.elim (fun hxu ↦ hxu ▸ q.end_mem_support) id, Or.inr⟩

private lemma walk_support_tail_perm_rotate [DecidableEq V] {u w : V} {c : G.Walk u u}
    (hw : w ∈ c.support) :
    (c.rotate w hw).support.tail.Perm c.support.tail :=
  (Walk.support_rotate c w hw).perm

private lemma isChain_tail {α : Type*} {r : α → α → Prop} {L : List α} (h : L.IsChain r) :
    L.tail.IsChain r := by
  cases L with
  | nil => simp
  | cons _ l => simpa using h.tail

private lemma sum_list_map_even_of_chain {L : List V} (hchain : L.IsChain G.Adj)
    (heven : Even L.length) {x : V → ℝ} (hx_edge : ∀ a b : V, G.Adj a b → x a + x b ≤ 1) :
    2 * (L.map x).sum ≤ (L.length : ℝ) := by
  match L with
  | [] => simp
  | [_] => simp at heven
  | a :: b :: rest =>
    rw [List.isChain_cons_cons] at hchain
    have heven' : Even rest.length := by
      simp only [List.length_cons] at heven
      obtain ⟨k, hk⟩ := heven
      exact ⟨k - 1, by omega⟩
    have ih := sum_list_map_even_of_chain (isChain_tail hchain.2) heven' hx_edge
    simp only [List.tail_cons] at ih
    have hab : x a + x b ≤ 1 := hx_edge a b hchain.1
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma sum_cycle_le_of_zero_mem {u w₀ : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hodd : Odd c.length) (hw₀ : w₀ ∈ c.support) {x : V → ℝ} (hx0 : x w₀ = 0)
    (hx_edge : ∀ a b : V, G.Adj a b → x a + x b ≤ 1) :
    (c.support.tail.map x).sum ≤ ((c.length - 1 : ℕ) : ℝ) / 2 := by
  classical
  let c' := c.rotate w₀ hw₀
  have hc' : c'.IsCycle := (Walk.isCycle_rotate hw₀).mpr hc
  have hlen' : c'.length = c.length := Walk.length_rotate c w₀ hw₀
  have hperm := walk_support_tail_perm_rotate hw₀
  have hsum_eq : (c.support.tail.map x).sum = (c'.support.tail.map x).sum :=
    (hperm.map x).sum_eq.symm
  rw [hsum_eq]
  let L := c'.support.tail.dropLast
  have hne := walk_support_tail_ne_nil_of_isCycle hc'
  have hconcat : c'.support.tail = L ++ [c'.support.tail.getLast hne] :=
    (List.dropLast_append_getLast hne).symm
  have hlast : c'.support.tail.getLast hne = w₀ := walk_support_tail_getLast_of_isCycle hc'
  have hchainL : L.IsChain G.Adj := (walk_support_tail_isChain_of_isCycle hc').dropLast
  have hlenL : L.length = c.length - 1 := by
    rw [List.length_dropLast, walk_support_tail_length, hlen']
  have hevenL : Even L.length := by
    rw [hlenL]
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have hbound := sum_list_map_even_of_chain hchainL hevenL hx_edge
  have hsumL : (c'.support.tail.map x).sum = (L.map x).sum := by
    conv_lhs => rw [hconcat]
    simp [hlast, hx0]
  rw [hsumL]
  rw [hlenL] at hbound
  linarith

private lemma nat_sum_list_tail_cycle_le {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hodd : Odd c.length) {f : V → ℕ} (hf_edge : ∀ a b : V, G.Adj a b → f a + f b ≤ 1) :
    (c.support.tail.map f).sum ≤ (c.length - 1) / 2 := by
  obtain ⟨k, hk⟩ := hodd
  have hlen : c.length = 2 * k + 1 := hk
  have : NeZero c.length := ⟨by omega⟩
  have hperm : c.support.tail.Perm (List.ofFn fun i : Fin c.length ↦ c.getVert i.1) := by
    refine (List.perm_ext_iff_of_nodup hc.support_nodup ?_).mpr fun x ↦ ?_
    · rw [List.nodup_ofFn]
      intro i j hij
      exact Fin.ext (hc.getVert_injOn' (Nat.le_pred_of_lt i.2) (Nat.le_pred_of_lt j.2) hij)
    · simp only [← mem_walk_support_iff_mem_tail_of_isCycle hc,
        Walk.mem_support_iff_exists_getVert, List.mem_ofFn]
      constructor
      · rintro ⟨i, rfl, hi⟩
        rcases lt_or_eq_of_le hi with hlt | rfl
        · exact ⟨⟨i, hlt⟩, rfl⟩
        · exact ⟨⟨0, by omega⟩, by simp⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, rfl, i.2.le⟩
  have hsum_fn : (c.support.tail.map f).sum = ∑ i : Fin c.length, f (c.getVert i.1) := by
    rw [(hperm.map f).sum_eq, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hsum_fn]
  have hlt1 : 1 < c.length := by have := hc.three_le_length; omega
  have hpair : ∀ i : Fin c.length, f (c.getVert i.1) + f (c.getVert (i + 1).1) ≤ 1 := fun i ↦ by
    apply hf_edge
    have hlt : i.1 < c.length := i.2
    have hadj := c.adj_getVert_succ hlt
    have h1val : (1 : Fin c.length).1 = 1 := by simp [Nat.mod_eq_of_lt hlt1]
    by_cases hlast : i.1 + 1 = c.length
    · have h0 : (i + 1).1 = 0 := by
        rw [Fin.val_add, h1val, hlast, Nat.mod_self]
      rw [h0, Walk.getVert_zero]
      rwa [hlast, Walk.getVert_length] at hadj
    · have h1 : (i + 1).1 = i.1 + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
      rwa [h1]
  have hsum_add :
      ∑ i : Fin c.length, (f (c.getVert i.1) + f (c.getVert (i + 1).1)) =
        2 * ∑ i : Fin c.length, f (c.getVert i.1) := by
    rw [Finset.sum_add_distrib]
    have hshift :
        ∑ i : Fin c.length, f (c.getVert (i + 1).1) =
          ∑ i : Fin c.length, f (c.getVert i.1) :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
    omega
  have hsum_le :
      ∑ i : Fin c.length, (f (c.getVert i.1) + f (c.getVert (i + 1).1)) ≤ c.length := by
    calc ∑ i : Fin c.length, (f (c.getVert i.1) + f (c.getVert (i + 1).1))
        ≤ ∑ _i : Fin c.length, 1 := Finset.sum_le_sum fun i _ ↦ hpair i
      _ = c.length := by simp
  omega

private lemma sum_indicator_isCycle_le_of_isIndepSet {I : Set V} (hI : G.IsIndepSet I)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (hodd : Odd c.length) :
    (c.support.tail.map (Set.indicator I (1 : V → ℝ))).sum ≤ ((c.length - 1 : ℕ) : ℝ) / 2 := by
  classical
  let f : V → ℕ := fun v ↦ if v ∈ I then 1 else 0
  have hsum_eq :
      (c.support.tail.map (Set.indicator I (1 : V → ℝ))).sum =
        ((c.support.tail.map f).sum : ℝ) := by
    induction c.support.tail with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      by_cases ha : a ∈ I <;> simp [f, ha]
  have hf_edge : ∀ a b : V, G.Adj a b → f a + f b ≤ 1 := fun a b hab ↦ by
    by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
    · exact absurd hab (hI ha hb (G.ne_of_adj hab))
    · simp [f, ha, hb]
    · simp [f, ha, hb]
    · simp [f, ha, hb]
  rw [hsum_eq]
  have hle := nat_sum_list_tail_cycle_le hc hodd hf_edge
  obtain ⟨k, hk⟩ := hodd
  have hdiv : ((c.length - 1 : ℕ) : ℝ) / 2 = (((c.length - 1) / 2 : ℕ) : ℝ) := by
    rw [show c.length - 1 = 2 * k by omega, Nat.mul_div_cancel_left k (by omega)]
    push_cast
    ring
  rw [hdiv]
  exact_mod_cast hle

private lemma exists_walk_lift_of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {w₁ w₂ : W} (p : H.Walk w₁ w₂) :
    (∀ w ∈ p.support, w ∈ Set.range f) →
      ∀ {a b : V} (ha : f a = w₁) (hb : f b = w₂),
        ∃ q : G.Walk a b, q.map f.toHom = p.copy ha.symm hb.symm := by
  induction p with
  | nil =>
    intro _ a b ha hb
    obtain rfl := f.injective (ha.trans hb.symm)
    subst ha
    exact ⟨.nil, rfl⟩
  | @cons x y z hadj p' ih =>
    intro hp a b ha hb
    obtain ⟨a', rfl⟩ := hp y (by simp)
    obtain ⟨q', hq'⟩ := ih (fun w hw ↦ hp w (by simp [hw])) rfl hb
    have hadj' : G.Adj a a' := f.map_adj_iff.mp (ha ▸ hadj)
    refine ⟨.cons hadj' q', ?_⟩
    subst ha hb
    simpa [Walk.map_cons] using hq'

private lemma isCycle_of_isCycle_map {H : SimpleGraph W} (φ : G →g H)
    {u : V} {q : G.Walk u u} (hc : (q.map φ).IsCycle) :
    q.IsCycle where
  ne_nil := fun hnil ↦ by
    have := hc.ne_nil
    simp_all
  edges_nodup := by
    have hnod : (q.edges.map (Sym2.map φ)).Nodup := by
      rw [← Walk.edges_map]
      exact hc.edges_nodup
    exact List.Nodup.of_map _ hnod
  support_nodup := by
    have hnod : (q.support.tail.map φ).Nodup := by
      have : (q.map φ).support.tail = q.support.tail.map φ := by
        rw [Walk.support_map, List.map_tail]
      rw [← this]
      exact hc.support_nodup
    exact List.Nodup.of_map _ hnod

end CycleHelpers

/-! ### 2. t-Constrained and h-Constrained Stable-Set Polytopes -/

section Polytopes

variable {V W : Type*}

/-- The **odd-cycle and edge-constrained polytope** $\mathrm{TSTAB}(G) \subseteq \mathbb{R}^V$ of
a simple graph $G$, consisting of vectors $x \in [0, 1]^V$ satisfying $x_u + x_v \le 1$ for every
edge $uv \in E(G)$ and $\sum_{v \in V(C)} x_v \le \frac{|V(C)| - 1}{2}$ for every odd cycle $C$
of $G$. -/
def tStableSetPolytope (G : SimpleGraph V) : Set (V → ℝ) :=
  {x : V → ℝ |
    (∀ v : V, 0 ≤ x v ∧ x v ≤ 1) ∧
    (∀ u v : V, G.Adj u v → x u + x v ≤ 1) ∧
    (∀ (u : V) (c : G.Walk u u), c.IsCycle → Odd c.length →
      (c.support.tail.map x).sum ≤ ((c.length - 1 : ℕ) : ℝ) / 2)}

/-- Definitional expansion of `PaperLib.SimpleGraph.tStableSetPolytope`. -/
lemma tStableSetPolytope_def (G : SimpleGraph V) :
    (tStableSetPolytope G) =
      {x : V → ℝ |
        (∀ v : V, 0 ≤ x v ∧ x v ≤ 1) ∧
        (∀ u v : V, G.Adj u v → x u + x v ≤ 1) ∧
        (∀ (u : V) (c : G.Walk u u), c.IsCycle → Odd c.length →
          (c.support.tail.map x).sum ≤ ((c.length - 1 : ℕ) : ℝ) / 2)} := by
  unfold tStableSetPolytope
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.tStableSetPolytope`. -/
@[grind =]
lemma mem_tStableSetPolytope_iff (G : SimpleGraph V) (x : V → ℝ) :
    x ∈ tStableSetPolytope G ↔
      (∀ v : V, 0 ≤ x v ∧ x v ≤ 1) ∧
      (∀ u v : V, G.Adj u v → x u + x v ≤ 1) ∧
      (∀ (u : V) (c : G.Walk u u), c.IsCycle → Odd c.length →
        (c.support.tail.map x).sum ≤ ((c.length - 1 : ℕ) : ℝ) / 2) := by
  rw [tStableSetPolytope_def]
  exact Iff.rfl

/-- The **clique and odd-cycle constrained polytope** $\mathrm{HSTAB}(G) \subseteq \mathbb{R}^V$
of a simple graph $G$, consisting of all vectors in $\mathrm{QSTAB}(G)$ satisfying all odd-cycle
inequalities $\sum_{v \in V(C)} x_v \le \frac{|V(C)| - 1}{2}$. -/
def hStableSetPolytope (G : SimpleGraph V) : Set (V → ℝ) :=
  {x : V → ℝ |
    x ∈ fractionalStableSetPolytope G ∧
    ∀ (u : V) (c : G.Walk u u), c.IsCycle → Odd c.length →
      (c.support.tail.map x).sum ≤ ((c.length - 1 : ℕ) : ℝ) / 2}

/-- Definitional expansion of `PaperLib.SimpleGraph.hStableSetPolytope`. -/
lemma hStableSetPolytope_def (G : SimpleGraph V) :
    (hStableSetPolytope G) =
      {x : V → ℝ |
        x ∈ fractionalStableSetPolytope G ∧
        ∀ (u : V) (c : G.Walk u u), c.IsCycle → Odd c.length →
          (c.support.tail.map x).sum ≤ ((c.length - 1 : ℕ) : ℝ) / 2} := by
  unfold hStableSetPolytope
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.hStableSetPolytope`. -/
@[grind =]
lemma mem_hStableSetPolytope_iff (G : SimpleGraph V) (x : V → ℝ) :
    x ∈ hStableSetPolytope G ↔
      x ∈ fractionalStableSetPolytope G ∧
      ∀ (u : V) (c : G.Walk u u), c.IsCycle → Odd c.length →
        (c.support.tail.map x).sum ≤ ((c.length - 1 : ℕ) : ℝ) / 2 := by
  rw [hStableSetPolytope_def]
  exact Iff.rfl

private lemma list_map_add_smul_sum (L : List V) (x y : V → ℝ) (a b : ℝ) :
    (L.map (a • x + b • y)).sum = a * (L.map x).sum + b * (L.map y).sum := by
  induction L with
  | nil => simp
  | cons v rest ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
    ring

/-- The polytope `G.tStableSetPolytope` is convex over $\mathbb{R}$. -/
theorem convex_tStableSetPolytope (G : SimpleGraph V) : Convex ℝ (tStableSetPolytope G) := by
  intro x hx y hy a b ha hb hab
  rw [mem_tStableSetPolytope_iff] at hx hy ⊢
  refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_, fun u c hc hodd ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hx.1 v).1, (hy.1 v).1], by nlinarith [(hx.1 v).2, (hy.1 v).2]⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.2.1 u v huv, hy.2.1 u v huv]
  · rw [list_map_add_smul_sum]
    have hsum1 : a * (((c.length - 1 : ℕ) : ℝ) / 2) + b * (((c.length - 1 : ℕ) : ℝ) / 2) =
        ((c.length - 1 : ℕ) : ℝ) / 2 := by
      rw [← add_mul, hab, one_mul]
    nlinarith [hx.2.2 u c hc hodd, hy.2.2 u c hc hodd]

/-- The polytope `G.hStableSetPolytope` is convex over $\mathbb{R}$. -/
theorem convex_hStableSetPolytope (G : SimpleGraph V) : Convex ℝ (hStableSetPolytope G) := by
  intro x hx y hy a b ha hb hab
  rw [mem_hStableSetPolytope_iff] at hx hy ⊢
  refine ⟨convex_fractionalStableSetPolytope G hx.1 hy.1 ha hb hab, fun u c hc hodd ↦ ?_⟩
  rw [list_map_add_smul_sum]
  have hsum1 : a * (((c.length - 1 : ℕ) : ℝ) / 2) + b * (((c.length - 1 : ℕ) : ℝ) / 2) =
      ((c.length - 1 : ℕ) : ℝ) / 2 := by
    rw [← add_mul, hab, one_mul]
  nlinarith [hx.2 u c hc hodd, hy.2 u c hc hodd]

/-- Every characteristic vector $\mathbf{1}_I$ of an independent set belongs to
`(hStableSetPolytope G)`. -/
lemma indicator_mem_hStableSetPolytope {G : SimpleGraph V} {I : Set V} (hI : G.IsIndepSet I) :
    Set.indicator I (1 : V → ℝ) ∈ hStableSetPolytope G :=
  (mem_hStableSetPolytope_iff G _).mpr ⟨indicator_mem_fractionalStableSetPolytope hI,
    fun _ _ hc hodd ↦ sum_indicator_isCycle_le_of_isIndepSet hI hc hodd⟩

/-- Every characteristic vector $\mathbf{1}_I$ of an independent set belongs to
`(tStableSetPolytope G)`. -/
lemma indicator_mem_tStableSetPolytope {G : SimpleGraph V} {I : Set V} (hI : G.IsIndepSet I) :
    Set.indicator I (1 : V → ℝ) ∈ tStableSetPolytope G := by
  rw [mem_tStableSetPolytope_iff]
  refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_,
    fun _ _ hc hodd ↦ sum_indicator_isCycle_le_of_isIndepSet hI hc hodd⟩
  · by_cases hv : v ∈ I <;> simp [hv]
  · by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
    · exact absurd huv (hI hu hv (G.ne_of_adj huv))
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]

/-- For every simple graph $G$, $\mathrm{STAB}(G) \subseteq \mathrm{HSTAB}(G)$. -/
theorem stableSetPolytope_subset_hStableSetPolytope (G : SimpleGraph V) :
    (stableSetPolytope G) ⊆ hStableSetPolytope G := by
  refine convexHull_min ?_ (convex_hStableSetPolytope G)
  rintro _ ⟨I, hI, rfl⟩
  exact indicator_mem_hStableSetPolytope hI

/-- For every simple graph $G$, $\mathrm{HSTAB}(G) \subseteq \mathrm{TSTAB}(G)$. -/
theorem hStableSetPolytope_subset_tStableSetPolytope (G : SimpleGraph V) :
    (hStableSetPolytope G) ⊆ tStableSetPolytope G := by
  classical
  intro x hx
  rw [mem_hStableSetPolytope_iff] at hx
  rw [mem_tStableSetPolytope_iff]
  rcases hx with ⟨hfrac, hcyc⟩
  refine ⟨fun v ↦ ⟨hfrac.1 v, le_one_of_mem_fractionalStableSetPolytope hfrac v⟩,
    fun u v huv ↦ ?_, hcyc⟩
  have hne : u ≠ v := G.ne_of_adj huv
  have hK : G.IsClique (({u, v} : Finset V) : Set V) := by
    simp [isClique_iff, Set.Pairwise, hne, huv, huv.symm]
  have hsum := hfrac.2 {u, v} hK
  rwa [Finset.sum_pair hne] at hsum

/-- For every simple graph $G$, $\mathrm{STAB}(G) \subseteq \mathrm{TSTAB}(G)$. -/
theorem stableSetPolytope_subset_tStableSetPolytope (G : SimpleGraph V) :
    (stableSetPolytope G) ⊆ tStableSetPolytope G :=
  (stableSetPolytope_subset_hStableSetPolytope G).trans
    (hStableSetPolytope_subset_tStableSetPolytope G)

/-- On any triangle-free graph $G$, $\mathrm{HSTAB}(G) = \mathrm{TSTAB}(G)$. -/
theorem hStableSetPolytope_eq_tStableSetPolytope_of_cliqueFree_three {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) : hStableSetPolytope G = tStableSetPolytope G := by
  classical
  refine Set.Subset.antisymm (hStableSetPolytope_subset_tStableSetPolytope G) fun x hx ↦ ?_
  rw [mem_tStableSetPolytope_iff] at hx
  rw [mem_hStableSetPolytope_iff]
  refine ⟨⟨fun v ↦ (hx.1 v).1, fun K hK ↦ ?_⟩, hx.2.2⟩
  have hcard : K.card ≤ 2 := by
    by_contra! hgt
    obtain ⟨S, hSK, hS3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ K.card)
    exact hcf S ⟨hK.subset hSK, hS3⟩
  rcases (by omega : K.card = 0 ∨ K.card = 1 ∨ K.card = 2) with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0]
    norm_num
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    simpa using (hx.1 v).2
  · obtain ⟨u, v, huv, hKeq⟩ := Finset.card_eq_two.mp h2
    rw [hKeq, Finset.sum_pair huv]
    exact hx.2.1 u v (hK (hKeq ▸ Finset.mem_insert_self u {v})
      (hKeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv)

/-- A simple graph $G$ is **t-perfect** if $\mathrm{STAB}(G) = \mathrm{TSTAB}(G)$. -/
def IsTPerfect (G : SimpleGraph V) : Prop :=
  (stableSetPolytope G) = tStableSetPolytope G

/-- Definitional expansion of `PaperLib.SimpleGraph.IsTPerfect`. -/
lemma isTPerfect_def (G : SimpleGraph V) :
    (IsTPerfect G) = ((stableSetPolytope G) = tStableSetPolytope G) := by
  unfold IsTPerfect
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsTPerfect`. -/
@[simp, grind =]
lemma isTPerfect_iff (G : SimpleGraph V) :
    (IsTPerfect G) ↔ stableSetPolytope G = tStableSetPolytope G := by
  rw [isTPerfect_def]

/-- A simple graph $G$ is **h-perfect** if $\mathrm{STAB}(G) = \mathrm{HSTAB}(G)$. -/
def IsHPerfect (G : SimpleGraph V) : Prop :=
  (stableSetPolytope G) = hStableSetPolytope G

/-- Definitional expansion of `PaperLib.SimpleGraph.IsHPerfect`. -/
lemma isHPerfect_def (G : SimpleGraph V) :
    (IsHPerfect G) = ((stableSetPolytope G) = hStableSetPolytope G) := by
  unfold IsHPerfect
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsHPerfect`. -/
@[simp, grind =]
lemma isHPerfect_iff (G : SimpleGraph V) :
    (IsHPerfect G) ↔ stableSetPolytope G = hStableSetPolytope G := by
  rw [isHPerfect_def]

/-- Every triangle-free h-perfect graph is t-perfect. -/
theorem IsHPerfect.isTPerfect_of_cliqueFree_three {G : SimpleGraph V} (hG : IsHPerfect G)
    (hcf : G.CliqueFree 3) : IsTPerfect G := by
  rw [isTPerfect_iff, ← hStableSetPolytope_eq_tStableSetPolytope_of_cliqueFree_three hcf]
  exact hG

/-- Every graph satisfying $\mathrm{STAB}(G) = \mathrm{QSTAB}(G)$ is h-perfect. -/
theorem isHPerfect_of_stableSetPolytope_eq_fractionalStableSetPolytope {G : SimpleGraph V}
    (hG : stableSetPolytope G = fractionalStableSetPolytope G) : IsHPerfect G := by
  rw [isHPerfect_iff]
  refine Set.Subset.antisymm (stableSetPolytope_subset_hStableSetPolytope G) ?_
  intro x hx
  rw [mem_hStableSetPolytope_iff] at hx
  rw [hG]
  exact hx.1

private lemma image_funLeft_stableSetPolytope_subset {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) : (LinearMap.funLeft ℝ ℝ f) '' (stableSetPolytope H) ⊆ stableSetPolytope G := by
  rw [stableSetPolytope_def, stableSetPolytope_def, LinearMap.image_convexHull, ← Set.image_comp]
  refine convexHull_mono ?_
  rintro _ ⟨J, hJ, rfl⟩
  refine ⟨f ⁻¹' J, fun u hu v hv huv hadj ↦ hJ hu hv (f.injective.ne huv) (f.map_adj_iff.mpr hadj),
    ?_⟩
  ext v
  by_cases hv : f v ∈ J <;> simp [LinearMap.funLeft, hv]

private lemma extend_cycle_ineq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) {x : V → ℝ}
    (hx_01 : ∀ v : V, 0 ≤ x v ∧ x v ≤ 1)
    (hx_edge : ∀ u v : V, G.Adj u v → x u + x v ≤ 1)
    (hx_cyc : ∀ (a : V) (q : G.Walk a a), q.IsCycle → Odd q.length →
      (q.support.tail.map x).sum ≤ ((q.length - 1 : ℕ) : ℝ) / 2) :
    let y : W → ℝ := Function.extend f x 0
    ∀ (u : W) (c : H.Walk u u), c.IsCycle → Odd c.length →
      (c.support.tail.map y).sum ≤ ((c.length - 1 : ℕ) : ℝ) / 2 := by
  classical
  intro y u c hc hodd
  have hy_apply : ∀ v : V, y (f v) = x v := fun v ↦ f.injective.extend_apply x 0 v
  by_cases hall : ∀ w ∈ c.support, w ∈ Set.range f
  · obtain ⟨a, ha⟩ := hall u c.start_mem_support
    obtain ⟨q, hq⟩ := exists_walk_lift_of_embedding f c hall ha ha
    have hq_map_cyc : (q.map f.toHom).IsCycle := by
      rw [hq]
      exact (Walk.isCycle_copy c ha.symm).mpr hc
    have hq_cyc : q.IsCycle := isCycle_of_isCycle_map f.toHom hq_map_cyc
    have hq_len : q.length = c.length := by
      rw [← q.length_map f.toHom, hq, Walk.length_copy]
    have hq_odd : Odd q.length := hq_len.symm ▸ hodd
    have hsum_eq : (c.support.tail.map y).sum = (q.support.tail.map x).sum := by
      have h1 : (q.map f.toHom).support.tail = (c.copy ha.symm ha.symm).support.tail :=
        congrArg (fun p ↦ p.support.tail) hq
      have h2 : (q.map f.toHom).support.tail = q.support.tail.map f := by
        rw [Walk.support_map, List.map_tail]
        rfl
      have h3 : (c.copy ha.symm ha.symm).support.tail = c.support.tail := by
        subst ha
        rfl
      rw [← h3, ← h1, h2, List.map_map]
      congr 1
      refine List.map_congr_left fun v _ ↦ ?_
      exact hy_apply v
    rw [hsum_eq, ← hq_len]
    exact hx_cyc a q hq_cyc hq_odd
  · push Not at hall
    obtain ⟨w₀, hw₀, hnw₀⟩ := hall
    have hy0 : y w₀ = 0 := Function.extend_apply' _ _ _ hnw₀
    refine sum_cycle_le_of_zero_mem hc hodd hw₀ hy0 fun a b hadj ↦ ?_
    by_cases h1 : a ∈ Set.range f <;> by_cases h2 : b ∈ Set.range f
    · obtain ⟨v₁, rfl⟩ := h1; obtain ⟨v₂, rfl⟩ := h2
      rw [hy_apply, hy_apply]
      exact hx_edge v₁ v₂ (f.map_adj_iff.mp hadj)
    · obtain ⟨v₁, rfl⟩ := h1
      rw [hy_apply]
      simp only [y, Function.extend_apply' _ _ _ h2, Pi.zero_apply, add_zero]
      exact (hx_01 v₁).2
    · obtain ⟨v₂, rfl⟩ := h2
      rw [hy_apply]
      simp only [y, Function.extend_apply' _ _ _ h1, Pi.zero_apply, zero_add]
      exact (hx_01 v₂).2
    · simp only [y, Function.extend_apply' _ _ _ h1, Function.extend_apply' _ _ _ h2, Pi.zero_apply]
      norm_num

/-- t-Perfection is hereditary under induced graph embeddings. -/
theorem Embedding.isTPerfect {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (hH : IsTPerfect H) : IsTPerfect G := by
  rw [isTPerfect_iff]
  refine Set.Subset.antisymm (stableSetPolytope_subset_tStableSetPolytope G) fun x hx ↦ ?_
  rw [mem_tStableSetPolytope_iff] at hx
  classical
  let y : W → ℝ := Function.extend f x 0
  have hy_apply : ∀ v : V, y (f v) = x v := fun v ↦ f.injective.extend_apply x 0 v
  have hy_mem : y ∈ tStableSetPolytope H := by
    rw [mem_tStableSetPolytope_iff]
    refine ⟨fun w ↦ ?_, fun w₁ w₂ hadj ↦ ?_, extend_cycle_ineq f hx.1 hx.2.1 hx.2.2⟩
    · by_cases hw : w ∈ Set.range f
      · obtain ⟨v, rfl⟩ := hw
        rw [hy_apply]
        exact hx.1 v
      · simp [y, Function.extend_apply' _ _ _ hw]
    · by_cases h1 : w₁ ∈ Set.range f <;> by_cases h2 : w₂ ∈ Set.range f
      · obtain ⟨v₁, rfl⟩ := h1; obtain ⟨v₂, rfl⟩ := h2
        rw [hy_apply, hy_apply]
        exact hx.2.1 v₁ v₂ (f.map_adj_iff.mp hadj)
      · obtain ⟨v₁, rfl⟩ := h1
        rw [hy_apply]
        simp only [y, Function.extend_apply' _ _ _ h2, Pi.zero_apply, add_zero]
        exact (hx.1 v₁).2
      · obtain ⟨v₂, rfl⟩ := h2
        rw [hy_apply]
        simp only [y, Function.extend_apply' _ _ _ h1, Pi.zero_apply, zero_add]
        exact (hx.1 v₂).2
      · simp only [y, Function.extend_apply' _ _ _ h1, Function.extend_apply' _ _ _ h2,
          Pi.zero_apply]
        norm_num
  rw [isTPerfect_iff] at hH
  rw [← hH] at hy_mem
  have hpull : LinearMap.funLeft ℝ ℝ f y = x := funext hy_apply
  exact hpull ▸ image_funLeft_stableSetPolytope_subset f ⟨y, hy_mem, rfl⟩

/-- Every induced subgraph of a t-perfect graph is t-perfect. -/
theorem IsTPerfect.induce {G : SimpleGraph V} (hG : IsTPerfect G) (S : Set V) :
    (IsTPerfect (G.induce S)) :=
  Embedding.isTPerfect (Embedding.induce S) hG

/-- Graph isomorphisms preserve t-perfection. -/
theorem Iso.isTPerfect_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (IsTPerfect G) ↔ IsTPerfect H :=
  ⟨Embedding.isTPerfect e.symm.toEmbedding, Embedding.isTPerfect e.toEmbedding⟩

/-- h-Perfection is hereditary under induced graph embeddings. -/
theorem Embedding.isHPerfect {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (hH : IsHPerfect H) : IsHPerfect G := by
  rw [isHPerfect_iff]
  refine Set.Subset.antisymm (stableSetPolytope_subset_hStableSetPolytope G) fun x hx ↦ ?_
  rw [mem_hStableSetPolytope_iff] at hx
  classical
  let y : W → ℝ := Function.extend f x 0
  have hy_apply : ∀ v : V, y (f v) = x v := fun v ↦ f.injective.extend_apply x 0 v
  have hx_01 : ∀ v : V, 0 ≤ x v ∧ x v ≤ 1 :=
    fun v ↦ ⟨hx.1.1 v, le_one_of_mem_fractionalStableSetPolytope hx.1 v⟩
  have hx_edge : ∀ u v : V, G.Adj u v → x u + x v ≤ 1 := fun u v huv ↦ by
    have hne := G.ne_of_adj huv
    have hK : G.IsClique (({u, v} : Finset V) : Set V) := by
      simp [isClique_iff, Set.Pairwise, hne, huv, huv.symm]
    have hsum := hx.1.2 {u, v} hK
    rwa [Finset.sum_pair hne] at hsum
  have hy_mem : y ∈ hStableSetPolytope H := by
    rw [mem_hStableSetPolytope_iff]
    refine ⟨⟨fun w ↦ ?_, fun K hK ↦ ?_⟩, extend_cycle_ineq f hx_01 hx_edge hx.2⟩
    · by_cases hw : w ∈ Set.range f
      · obtain ⟨v, rfl⟩ := hw
        rw [hy_apply]
        exact hx.1.1 v
      · simp [y, Function.extend_apply' _ _ _ hw]
    · let K' : Finset V := K.preimage f f.injective.injOn
      have hK' : G.IsClique (K' : Set V) := by
        intro u hu v hv huv
        rw [Finset.mem_coe, Finset.mem_preimage] at hu hv
        exact f.map_adj_iff.mp (hK hu hv (f.injective.ne huv))
      have hsum : ∑ w ∈ K, y w = ∑ v ∈ K', x v := by
        have hfilt : ∑ w ∈ K, y w = ∑ w ∈ K.filter (· ∈ Set.range f), y w := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw ↦ ?_
          exact Function.extend_apply' _ _ _ (fun h ↦ hw (Finset.mem_filter.mpr ⟨‹_›, h⟩))
        rw [hfilt]
        have himg : K'.image f = K.filter (· ∈ Set.range f) := by
          ext w
          simp only [K', Finset.mem_image, Finset.mem_preimage, Finset.mem_filter, Set.mem_range]
          exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨h ▸ hv, v, h⟩, fun ⟨hwK, v, h⟩ ↦ ⟨v, h.symm ▸ hwK, h⟩⟩
        rw [← himg, Finset.sum_image (fun a _ b _ h ↦ f.injective h)]
        exact Finset.sum_congr rfl fun v _ ↦ hy_apply v
      rw [hsum]
      exact hx.1.2 K' hK'
  rw [isHPerfect_iff] at hH
  rw [← hH] at hy_mem
  have hpull : LinearMap.funLeft ℝ ℝ f y = x := funext hy_apply
  exact hpull ▸ image_funLeft_stableSetPolytope_subset f ⟨y, hy_mem, rfl⟩

/-- Every induced subgraph of an h-perfect graph is h-perfect. -/
theorem IsHPerfect.induce {G : SimpleGraph V} (hG : IsHPerfect G) (S : Set V) :
    (IsHPerfect (G.induce S)) :=
  Embedding.isHPerfect (Embedding.induce S) hG

/-- Graph isomorphisms preserve h-perfection. -/
theorem Iso.isHPerfect_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (IsHPerfect G) ↔ IsHPerfect H :=
  ⟨Embedding.isHPerfect e.symm.toEmbedding, Embedding.isHPerfect e.toEmbedding⟩

end Polytopes

/-! ### 3. Concrete Separating Witnesses -/

section Witnesses

private lemma mem_stableSetPolytope_top_of_sum_le_one {n : ℕ} {x : Fin n → ℝ}
    (hx0 : ∀ i : Fin n, 0 ≤ x i) (hxsum : ∑ i : Fin n, x i ≤ 1) :
    x ∈ stableSetPolytope (⊤ : SimpleGraph (Fin n)) := by
  classical
  let ι := Option (Fin n)
  let w : ι → ℝ
    | none => 1 - ∑ i : Fin n, x i
    | some i => x i
  let z : ι → (Fin n → ℝ)
    | none => Set.indicator (∅ : Set (Fin n)) (1 : Fin n → ℝ)
    | some i => Set.indicator ({i} : Set (Fin n)) (1 : Fin n → ℝ)
  have hw0 : ∀ a : ι, 0 ≤ w a := by
    intro a
    cases a with
    | none => simpa [w] using hxsum
    | some i => exact hx0 i
  have hw1 : ∑ a : ι, w a = 1 := by
    rw [Fintype.sum_option]
    simp [w]
  have hz : ∀ a : ι, z a ∈ (fun I : Set (Fin n) ↦ Set.indicator I (1 : Fin n → ℝ)) ''
      {I : Set (Fin n) | (⊤ : SimpleGraph (Fin n)).IsIndepSet I} := by
    intro a
    cases a with
    | none => exact ⟨∅, by simp, rfl⟩
    | some i => exact ⟨{i}, by simp [IsIndepSet], rfl⟩
  have hcomb : ∑ a : ι, w a • z a = x := by
    ext j
    rw [Finset.sum_apply, Fintype.sum_option]
    simp only [w, z, Pi.smul_apply, smul_eq_mul, Set.indicator_empty, mul_zero, zero_add]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Set.indicator, hkj.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [stableSetPolytope_def]
  exact mem_convexHull_of_exists_fintype w z hw0 hw1 hz hcomb

/-- The triangle $K_3$ on `Fin 3` is t-perfect. -/
theorem isTPerfect_top_fin_three : IsTPerfect (⊤ : SimpleGraph (Fin 3)) := by
  rw [isTPerfect_iff]
  refine Set.Subset.antisymm
    (stableSetPolytope_subset_tStableSetPolytope (⊤ : SimpleGraph (Fin 3)))
    fun x hx ↦ ?_
  rw [mem_tStableSetPolytope_iff] at hx
  let c : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (v := 0) (by decide) .nil))
  have hc : c.IsCycle :=
    { ne_nil := by simp [c]
      edges_nodup := by decide
      support_nodup := by decide }
  have hcyc := hx.2.2 0 c hc (by decide)
  have hsum : x 0 + x 1 + x 2 ≤ 1 := by
    have hcyc' : x 1 + (x 2 + x 0) ≤ 1 := by simpa [c] using hcyc
    linarith
  have hxsum : ∑ i : Fin 3, x i ≤ 1 := by
    rw [Fin.sum_univ_three]
    exact hsum
  exact mem_stableSetPolytope_top_of_sum_le_one (fun i ↦ (hx.1 i).1) hxsum

/-- The complete graph $K_4$ on `Fin 4` is h-perfect. -/
theorem isHPerfect_top_fin_four : IsHPerfect (⊤ : SimpleGraph (Fin 4)) := by
  rw [isHPerfect_iff]
  refine Set.Subset.antisymm
    (stableSetPolytope_subset_hStableSetPolytope (⊤ : SimpleGraph (Fin 4)))
    fun x hx ↦ ?_
  rw [mem_hStableSetPolytope_iff] at hx
  have hK : (⊤ : SimpleGraph (Fin 4)).IsClique (Finset.univ : Finset (Fin 4)) := by
    intro a _ b _ hab
    exact hab
  exact mem_stableSetPolytope_top_of_sum_le_one hx.1.1 (hx.1.2 Finset.univ hK)

/-- The complete graph $K_4$ on `Fin 4` is not t-perfect, witnessing strict containment
$\mathrm{HSTAB}(K_4) \subsetneq \mathrm{TSTAB}(K_4)$. -/
theorem not_isTPerfect_top_fin_four : ¬ IsTPerfect (⊤ : SimpleGraph (Fin 4)) := by
  classical
  intro hT
  rw [isTPerfect_iff] at hT
  let x : Fin 4 → ℝ := fun _ ↦ 1 / 3
  have hx : x ∈ tStableSetPolytope (⊤ : SimpleGraph (Fin 4)) := by
    rw [mem_tStableSetPolytope_iff]
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ _ _ ↦ by norm_num, fun u c hc hodd ↦ ?_⟩
    have hle4 : c.length ≤ 4 := by
      have hsub := hc.support_nodup.length_le_card
      rw [walk_support_tail_length, Fintype.card_fin] at hsub
      exact hsub
    have h3 : 3 ≤ c.length := hc.three_le_length
    have hlen3 : c.length = 3 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    have hlist : (c.support.tail.map x).sum = (c.support.tail.length : ℝ) * (1 / 3 : ℝ) := by
      simp [x, List.map_const', List.sum_replicate]
    rw [hlist, walk_support_tail_length, hlen3]
    norm_num
  have hxS : x ∈ stableSetPolytope (⊤ : SimpleGraph (Fin 4)) := hT ▸ hx
  have hconv : Convex ℝ {y : Fin 4 → ℝ | ∑ v : Fin 4, y v ≤ 1} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hy₁ hy₂ ⊢
    have hsum1 : a * 1 + b * 1 = 1 := by linarith
    nlinarith
  have hsub :
      (stableSetPolytope (⊤ : SimpleGraph (Fin 4))) ⊆ {y : Fin 4 → ℝ | ∑ v : Fin 4, y v ≤ 1} := by
    rw [stableSetPolytope_def]
    refine convexHull_min ?_ hconv
    rintro _ ⟨I, hI, rfl⟩
    have hsub1 : (Finset.univ.filter (· ∈ I)).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ by
        by_contra hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact hI ha hb hab ((top_adj a b).mpr hab)
    have hsum_eq : ∑ v : Fin 4, Set.indicator I (1 : Fin 4 → ℝ) v =
        ((Finset.univ.filter (· ∈ I)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ I <;> simp [hv]
    rw [Set.mem_ofPred_eq, hsum_eq]
    exact_mod_cast hsub1
  have hle : ∑ v : Fin 4, x v ≤ 1 := hsub hxS
  norm_num [x] at hle

end Witnesses

end PaperLib.SimpleGraph
