module

public import PaperLib.Computability.Complexity.ThreeColoring
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import Mathlib.Tactic.FinCases

/-!
# Edge Enumeration, Port Ordering, and Low-Degree Walk Obstructions

Defines the canonical row-major edge enumeration (`Computability.finGraphEdges`), endpoint port
projections and ordering predicates (`Computability.FinGraphEdgeIdx`,
`Computability.finGraphPortVertex`, `Computability.finGraphIncList`,
`Computability.IsFirstFinGraphPort`, `Computability.IsLastFinGraphPort`,
`Computability.IsNextFinGraphPort`), and low-degree path-forcing / chain-concatenation lemmas
used by Hamiltonian path reductions.

## Main declarations

- **Row-major edge enumeration & adjacency entry access**:
  `Computability.encodeFinGraph_getD_entry_eq`, `Computability.isEdgePairBool`,
  `Computability.finGraphEdges`, `Computability.mem_finGraphEdges_iff`,
  `Computability.finGraphEdges_eq_nil_iff`.
- **Port numbering & incident-port ordering**:
  `Computability.FinGraphEdgeIdx`, `Computability.finGraphPortVertex`,
  `Computability.adj_finGraphPortVertex`, `Computability.finGraphPortNum`,
  `Computability.finGraphAllPorts`, `Computability.mem_finGraphAllPorts`,
  `Computability.nodup_finGraphAllPorts`, `Computability.pairwise_finGraphPortNum_allPorts`,
  `Computability.finGraphIncList`, `Computability.mem_finGraphIncList_iff`,
  `Computability.nodup_finGraphIncList`, `Computability.pairwise_finGraphPortNum_incList`,
  `Computability.IsFirstFinGraphPort`, `Computability.IsLastFinGraphPort`,
  `Computability.IsNextFinGraphPort`, `Computability.finGraphIncList_getElem_lt_iff`.
- **Low-degree walk forcing & chain concatenation**:
  `SimpleGraph.Walk.getVert_ne_of_lt`,
  `SimpleGraph.Walk.eq_zero_or_eq_length_of_unique_neighbor`,
  `SimpleGraph.Walk.path_internal_bounds`, `SimpleGraph.Walk.deg2_step`,
  `SimpleGraph.Walk.not_deg3_with_two_blocked`, `SimpleGraph.Walk.not_deg2_with_blocked`,
  `List.isChain_append_of_getLast_head`, `List.isChain_flatMap_of_adj`,
  `List.getLast_flatMap_of_ne_nil`.
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Canonical Edge Enumeration and Adjacency Lookup -/

private lemma getElem?_flatMap_const_len {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_len hf as k j hj

/-- Entry `(i, j)` of `SimpleGraph.encodeFinGraph G` at row-major index `i.1 * G.1 + j.1`
decides adjacency `G.2.Adj i j`. -/
lemma encodeFinGraph_getD_entry_eq (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const_len (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

/-- Boolean predicate testing whether row-major pair `pair` is an ordered edge `u < w` of `G`. -/
noncomputable def isEdgePairBool (G : SimpleGraph.FinGraph) (pair : ℕ) : Bool :=
  decide (pair / G.1 < pair % G.1) && (SimpleGraph.encodeFinGraph G).getD pair false

/-- Canonical row-major list of ordered edges `u * G.1 + w` (`u < w`) of `G`. -/
noncomputable def finGraphEdges (G : SimpleGraph.FinGraph) : List ℕ :=
  (List.range (G.1 * G.1)).filter fun pair ↦ isEdgePairBool G pair

/-- Membership characterization for `Computability.finGraphEdges`: `pair ∈ finGraphEdges G` iff
`pair < G.1 * G.1`, `pair / G.1 < pair % G.1`, and the corresponding vertices are adjacent. -/
lemma mem_finGraphEdges_iff {G : SimpleGraph.FinGraph} {pair : ℕ} :
    pair ∈ finGraphEdges G ↔ ∃ (h : pair < G.1 * G.1),
        pair / G.1 < pair % G.1 ∧ G.2.Adj ⟨pair / G.1, Nat.div_lt_of_lt_mul h⟩
          ⟨pair % G.1, Nat.mod_lt pair (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h)⟩ := by
  classical
  dsimp only [finGraphEdges, isEdgePairBool]
  rw [List.mem_filter, List.mem_range]
  have hget : ∀ (hlt : pair < G.1 * G.1), (SimpleGraph.encodeFinGraph G).getD pair false =
      decide (G.2.Adj ⟨pair / G.1, Nat.div_lt_of_lt_mul hlt⟩
        ⟨pair % G.1, Nat.mod_lt pair (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hlt)⟩) := by
    intro hlt
    let u : Fin G.1 := ⟨pair / G.1, Nat.div_lt_of_lt_mul hlt⟩
    let w : Fin G.1 :=
      ⟨pair % G.1, Nat.mod_lt pair (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hlt)⟩
    have huv : u.1 * G.1 + w.1 = pair := by
      dsimp only [u, w]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod pair G.1
    conv_lhs => rw [← huv]
    simpa [u, w] using encodeFinGraph_getD_entry_eq G u w
  exact ⟨fun ⟨hlt, hrest⟩ ↦ ⟨hlt, by
      rw [hget hlt, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hrest
      exact hrest⟩,
    fun ⟨hlt, hrest⟩ ↦ ⟨hlt, by
      rw [hget hlt, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact hrest⟩⟩

/-- `Computability.finGraphEdges G` is empty if and only if `G.2` has no edges. -/
lemma finGraphEdges_eq_nil_iff (G : SimpleGraph.FinGraph) :
    finGraphEdges G = [] ↔ ∀ u w : Fin G.1, ¬ G.2.Adj u w := by
  refine ⟨fun hnil u w hadj ↦ ?_, fun hno ↦ ?_⟩
  · have hmem_pair : ∀ (a b : Fin G.1),
        a.1 < b.1 → G.2.Adj a b → a.1 * G.1 + b.1 ∈ finGraphEdges G := fun a b hlt hab ↦ by
      have hd : (a.1 * G.1 + b.1) / G.1 = a.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (Fin.pos a), Nat.div_eq_of_lt b.2, add_zero]
      have hm : (a.1 * G.1 + b.1) % G.1 = b.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
      refine mem_finGraphEdges_iff.mpr ⟨by nlinarith [a.2, b.2], by simpa [hd, hm] using hlt, ?_⟩
      convert hab
    rcases Nat.lt_or_gt_of_ne (fun h ↦ G.2.loopless.irrefl u (by
        have h' : u = w := Fin.ext h; subst h'; exact hadj)) with hlt | hgt
    · have hm := hmem_pair u w hlt hadj; rw [hnil] at hm; cases hm
    · have hm := hmem_pair w u hgt hadj.symm; rw [hnil] at hm; cases hm
  · rw [List.eq_nil_iff_forall_not_mem]
    intro pair hp
    obtain ⟨_, _, hadj⟩ := mem_finGraphEdges_iff.mp hp
    exact hno _ _ hadj

/-! ### Section 2: Incident Port Ordering -/

/-- Edge index `Fin (finGraphEdges G).length` into the canonical edge list of `G`. -/
abbrev FinGraphEdgeIdx (G : SimpleGraph.FinGraph) := Fin (finGraphEdges G).length

/-- Endpoint vertex `u` (`side = 0`) or `w` (`side = 1`) of edge `idx` in `G`. -/
noncomputable def finGraphPortVertex (G : SimpleGraph.FinGraph)
    (idx : FinGraphEdgeIdx G) (side : Fin 2) : Fin G.1 :=
  let pair := (finGraphEdges G)[idx]
  have hp : pair < G.1 * G.1 := (mem_finGraphEdges_iff.mp (List.getElem_mem idx.2)).1
  have hn : 0 < G.1 := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hp
  if side = 0 then ⟨pair / G.1, Nat.div_lt_of_lt_mul hp⟩ else ⟨pair % G.1, Nat.mod_lt pair hn⟩

/-- The two endpoint ports `(idx, 0)` and `(idx, 1)` of any edge index `idx` are adjacent in
`G.2`. -/
lemma adj_finGraphPortVertex (G : SimpleGraph.FinGraph) (idx : FinGraphEdgeIdx G) :
    G.2.Adj (finGraphPortVertex G idx 0) (finGraphPortVertex G idx 1) := by
  simpa [finGraphPortVertex] using (mem_finGraphEdges_iff.mp (List.getElem_mem idx.2)).2.2

/-- Linear port rank `2 * idx + side` for an edge-endpoint pair `(idx, side)`. -/
def finGraphPortNum {E : ℕ} (idx : Fin E) (side : Fin 2) : ℕ := idx.1 * 2 + side.1

/-- Lexicographically ordered list of all `2 * E` edge-endpoint ports `(idx, side)`. -/
def finGraphAllPorts (E : ℕ) : List (Fin E × Fin 2) :=
  (List.finRange E).flatMap fun idx ↦ [(idx, (0 : Fin 2)), (idx, (1 : Fin 2))]

/-- Every edge-endpoint port pair `(idx, side)` belongs to `Computability.finGraphAllPorts E`. -/
@[simp]
lemma mem_finGraphAllPorts {E : ℕ} (p : Fin E × Fin 2) : p ∈ finGraphAllPorts E := by
  simp only [finGraphAllPorts, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false]
  rcases p with ⟨idx, side⟩
  refine ⟨idx, ?_⟩
  fin_cases side <;> simp

/-- `Computability.finGraphAllPorts E` is duplicate-free (`List.Nodup`). -/
@[simp]
lemma nodup_finGraphAllPorts (E : ℕ) : (finGraphAllPorts E).Nodup := by
  dsimp only [finGraphAllPorts]
  rw [List.nodup_flatMap]
  refine ⟨fun _ _ ↦ by simp, ?_⟩
  refine (List.nodup_finRange E).pairwise_of_forall_ne fun i₁ _ i₂ _ hne p hp₁ hp₂ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
  rcases hp₁ with rfl | rfl <;> rcases hp₂ with h | h <;> cases h <;> exact hne rfl

/-- `Computability.finGraphAllPorts E` is pairwise strictly increasing in `finGraphPortNum`. -/
lemma pairwise_finGraphPortNum_allPorts (E : ℕ) :
    (finGraphAllPorts E).Pairwise fun p₁ p₂ ↦
      finGraphPortNum p₁.1 p₁.2 < finGraphPortNum p₂.1 p₂.2 := by
  dsimp only [finGraphAllPorts]
  rw [List.pairwise_flatMap]
  refine ⟨fun _ _ ↦ by simp [finGraphPortNum], ?_⟩
  refine (List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by simp [hab] :
    (List.finRange E).Pairwise (· < ·)).imp_of_mem fun {i₁ i₂} _ _ hlt p₁ hp₁ p₂ hp₂ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
  rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;>
    simp only [finGraphPortNum, Fin.val_zero, Fin.val_one] <;> omega

/-- Ordered list of ports `(idx, side)` in `G` incident to vertex `v`. -/
noncomputable def finGraphIncList (G : SimpleGraph.FinGraph) (v : Fin G.1) :
    List (FinGraphEdgeIdx G × Fin 2) :=
  (finGraphAllPorts (finGraphEdges G).length).filter fun p ↦
    decide (finGraphPortVertex G p.1 p.2 = v)

/-- Membership in `Computability.finGraphIncList G v` characterizes incidence to vertex `v`. -/
@[simp, grind =]
lemma mem_finGraphIncList_iff {G : SimpleGraph.FinGraph} {v : Fin G.1}
    {p : FinGraphEdgeIdx G × Fin 2} :
    p ∈ finGraphIncList G v ↔ finGraphPortVertex G p.1 p.2 = v := by
  simp [finGraphIncList]

/-- `Computability.finGraphIncList G v` is duplicate-free (`List.Nodup`). -/
@[simp]
lemma nodup_finGraphIncList (G : SimpleGraph.FinGraph) (v : Fin G.1) :
    (finGraphIncList G v).Nodup := (nodup_finGraphAllPorts _).filter _

/-- `Computability.finGraphIncList G v` is pairwise strictly increasing in `finGraphPortNum`. -/
lemma pairwise_finGraphPortNum_incList (G : SimpleGraph.FinGraph) (v : Fin G.1) :
    (finGraphIncList G v).Pairwise fun p₁ p₂ ↦
      finGraphPortNum p₁.1 p₁.2 < finGraphPortNum p₂.1 p₂.2 :=
  (pairwise_finGraphPortNum_allPorts _).filter _

/-- Predicate that `(idx, side)` is the earliest incident port of its endpoint vertex in `G`. -/
noncomputable def IsFirstFinGraphPort (G : SimpleGraph.FinGraph)
    (idx : FinGraphEdgeIdx G) (side : Fin 2) : Prop :=
  ∀ idx' side', finGraphPortNum idx' side' < finGraphPortNum idx side →
    finGraphPortVertex G idx' side' ≠ finGraphPortVertex G idx side

/-- Predicate that `(idx, side)` is the latest incident port of its endpoint vertex in `G`. -/
noncomputable def IsLastFinGraphPort (G : SimpleGraph.FinGraph)
    (idx : FinGraphEdgeIdx G) (side : Fin 2) : Prop :=
  ∀ idx' side', finGraphPortNum idx side < finGraphPortNum idx' side' →
    finGraphPortVertex G idx' side' ≠ finGraphPortVertex G idx side

/-- Predicate that `(idx₂, side₂)` immediately follows `(idx₁, side₁)` at their shared vertex. -/
noncomputable def IsNextFinGraphPort (G : SimpleGraph.FinGraph)
    (idx₁ : FinGraphEdgeIdx G) (side₁ : Fin 2) (idx₂ : FinGraphEdgeIdx G) (side₂ : Fin 2) : Prop :=
  finGraphPortNum idx₁ side₁ < finGraphPortNum idx₂ side₂ ∧
    finGraphPortVertex G idx₁ side₁ = finGraphPortVertex G idx₂ side₂ ∧
    ∀ idx' side', finGraphPortNum idx₁ side₁ < finGraphPortNum idx' side' →
      finGraphPortNum idx' side' < finGraphPortNum idx₂ side₂ →
      finGraphPortVertex G idx' side' ≠ finGraphPortVertex G idx₁ side₁

/-- Order equivalence between `finGraphPortNum` and list positions in `finGraphIncList G v`. -/
lemma finGraphIncList_getElem_lt_iff {G : SimpleGraph.FinGraph} {v : Fin G.1}
    {i j : ℕ} (hi : i < (finGraphIncList G v).length) (hj : j < (finGraphIncList G v).length) :
    finGraphPortNum (finGraphIncList G v)[i].1 (finGraphIncList G v)[i].2 <
      finGraphPortNum (finGraphIncList G v)[j].1 (finGraphIncList G v)[j].2 ↔ i < j := by
  refine ⟨fun hlt ↦ ?_,
    List.pairwise_iff_getElem.mp (pairwise_finGraphPortNum_incList G v) i j hi hj⟩
  by_contra hge
  rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hge) with rfl | hgt
  · omega
  · have := List.pairwise_iff_getElem.mp (pairwise_finGraphPortNum_incList G v) j i hj hi hgt
    omega

end Computability

/-! ### Section 3: Low-Degree Path Forcing and Chain Concatenation -/

namespace SimpleGraph.Walk

/-- Distinct indices along a simple path `p` yield distinct vertices. -/
lemma getVert_ne_of_lt {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {a b : ℕ} (hab : a < b) (hb : b ≤ p.length) :
    p.getVert a ≠ p.getVert b := fun heq ↦ by
  have := hp.getVert_injOn (by simp; omega : a ∈ {k | k ≤ p.length})
    (by simp; omega : b ∈ {k | k ≤ p.length}) heq
  omega

/-- A vertex `x` with at most one neighbor `y` in `G` can appear along a simple path `p` only at
index `0` or `p.length`. -/
lemma eq_zero_or_eq_length_of_unique_neighbor {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {x y : V}
    (huniq : ∀ z : V, G.Adj x z → z = y) {i : ℕ} (hi : i ≤ p.length) (hxi : p.getVert i = x) :
    i = 0 ∨ i = p.length := by
  by_contra hnot
  push Not at hnot
  have hadj1 : G.Adj x (p.getVert (i - 1)) := by
    rw [← hxi, show i = i - 1 + 1 by omega]
    exact (p.adj_getVert_succ (by omega : i - 1 < p.length)).symm
  exact getVert_ne_of_lt hp (by omega) (by omega)
    ((huniq _ hadj1).trans (huniq _ (hxi ▸ p.adj_getVert_succ (lt_of_le_of_ne hi hnot.2))).symm)

/-- Any vertex `x` visited on `p` that differs from both endpoints `u` and `v` occurs at a
strictly interior index `0 < t < p.length`. -/
lemma path_internal_bounds {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} {x : V} (hxu : x ≠ u) (hxv : x ≠ v)
    {t : ℕ} (ht : t ≤ p.length) (hxt : p.getVert t = x) : 0 < t ∧ t < p.length := by
  refine ⟨?_, ?_⟩
  · by_contra h0
    obtain rfl : t = 0 := by omega
    simp only [getVert_zero] at hxt
    exact hxu hxt.symm
  · by_contra hlen
    obtain rfl : t = p.length := by omega
    simp only [getVert_length] at hxt
    exact hxv hxt.symm

/-- On a simple path `p`, if an internal vertex `x = p.getVert t` has only neighbors `{a, b}` and
its predecessor `p.getVert (t - 1)` equals `a`, then its successor `p.getVert (t + 1)` equals
`b`. -/
lemma deg2_step {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {x a b : V} (hxu : x ≠ u) (hxv : x ≠ v)
    (hadj2 : ∀ z : V, G.Adj x z → z = a ∨ z = b)
    {t : ℕ} (ht : t ≤ p.length) (hxt : p.getVert t = x) (hpred : p.getVert (t - 1) = a) :
    p.getVert (t + 1) = b := by
  have ⟨_, htl⟩ := path_internal_bounds hxu hxv ht hxt
  rcases hadj2 _ (hxt ▸ p.adj_getVert_succ htl) with h1 | h2
  · exact absurd (hpred.trans h1.symm) (getVert_ne_of_lt hp (by omega) (by omega))
  · exact h2

/-- Obstruction lemma: in a Hamiltonian path `p`, an internal vertex `x` whose neighbors lie in
`{a₁, a₂, b}` cannot have both `a₁` and `a₂` blocked from appearing adjacent to `x`. -/
lemma not_deg3_with_two_blocked {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsHamiltonian) {x a₁ a₂ b : V} (hxu : x ≠ u) (hxv : x ≠ v)
    (hadj3 : ∀ z : V, G.Adj x z → z = a₁ ∨ z = a₂ ∨ z = b)
    {t₁ : ℕ} (ht₁ : t₁ ≤ p.length) (ha₁ : p.getVert t₁ = a₁)
    (hb₁_prev : 0 < t₁ → p.getVert (t₁ - 1) ≠ x)
    (hb₁_next : t₁ < p.length → p.getVert (t₁ + 1) ≠ x)
    {t₂ : ℕ} (ht₂ : t₂ ≤ p.length) (ha₂ : p.getVert t₂ = a₂)
    (hb₂_prev : 0 < t₂ → p.getVert (t₂ - 1) ≠ x)
    (hb₂_next : t₂ < p.length → p.getVert (t₂ + 1) ≠ x) : False := by
  obtain ⟨t, hxt, htle⟩ := mem_support_iff_exists_getVert.mp (hp.mem_support x)
  have ⟨_, htl⟩ := path_internal_bounds hxu hxv htle hxt
  have hadj_p : G.Adj x (p.getVert (t - 1)) := by
    rw [← hxt, show t = t - 1 + 1 by omega]
    exact (p.adj_getVert_succ (by omega : t - 1 < p.length)).symm
  have hnot_blk : ∀ (a : V) (ta : ℕ), ta ≤ p.length → p.getVert ta = a →
      (0 < ta → p.getVert (ta - 1) ≠ x) → (ta < p.length → p.getVert (ta + 1) ≠ x) →
      ∀ s : ℕ, s ≤ p.length → p.getVert s = a → s ≠ t - 1 ∧ s ≠ t + 1 :=
    fun a ta hta hata hbp hbn s hs has ↦ by
      obtain rfl : s = ta := hp.isPath.getVert_injOn hs hta (has.trans hata.symm)
      exact ⟨fun _ ↦ hbn (by omega) (by rw [show s + 1 = t by omega, hxt]),
        fun _ ↦ hbp (by omega) (by rw [show s - 1 = t by omega, hxt])⟩
  rcases hadj3 _ hadj_p with hp1 | hp2 | hpb
  · exact (hnot_blk a₁ t₁ ht₁ ha₁ hb₁_prev hb₁_next (t - 1) (by omega) hp1).1 rfl
  · exact (hnot_blk a₂ t₂ ht₂ ha₂ hb₂_prev hb₂_next (t - 1) (by omega) hp2).1 rfl
  · rcases hadj3 _ (hxt ▸ p.adj_getVert_succ htl) with hs1 | hs2 | hsb
    · exact (hnot_blk a₁ t₁ ht₁ ha₁ hb₁_prev hb₁_next (t + 1) (by omega) hs1).2 rfl
    · exact (hnot_blk a₂ t₂ ht₂ ha₂ hb₂_prev hb₂_next (t + 1) (by omega) hs2).2 rfl
    · exact getVert_ne_of_lt hp.isPath (by omega) (by omega) (hpb.trans hsb.symm)

/-- Obstruction lemma: in a Hamiltonian path `p`, an internal vertex `x` whose neighbors lie in
`{a, b}` cannot have `a` blocked from appearing adjacent to `x`. -/
lemma not_deg2_with_blocked {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsHamiltonian) {x a b : V} (hxu : x ≠ u) (hxv : x ≠ v)
    (hadj2 : ∀ z : V, G.Adj x z → z = a ∨ z = b)
    {t₀ : ℕ} (ht₀ : t₀ ≤ p.length) (hat₀ : p.getVert t₀ = a)
    (hbp : 0 < t₀ → p.getVert (t₀ - 1) ≠ x) (hbn : t₀ < p.length → p.getVert (t₀ + 1) ≠ x) :
    False :=
  not_deg3_with_two_blocked hp hxu hxv (fun z hz ↦ (hadj2 z hz).elim Or.inl (Or.inr ∘ Or.inr))
    ht₀ hat₀ hbp hbn ht₀ hat₀ hbp hbn

end SimpleGraph.Walk

namespace List

/-- Concatenation of two nonempty `IsChain R` lists linked from `l₁.getLast` to `l₂.head`
forms an `IsChain R` list. -/
lemma isChain_append_of_getLast_head {α : Type*} {R : α → α → Prop}
    {l₁ l₂ : List α} (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hn₁ : l₁ ≠ []) (hn₂ : l₂ ≠ []) (hadj : R (l₁.getLast hn₁) (l₂.head hn₂)) :
    (l₁ ++ l₂).IsChain R := by
  rw [isChain_append]
  refine ⟨h₁, h₂, fun x hx y hy ↦ ?_⟩
  rw [getLast?_eq_some_getLast hn₁, Option.mem_some_iff] at hx
  rw [head?_eq_some_head hn₂, Option.mem_some_iff] at hy
  subst hx hy
  exact hadj

/-- `L.flatMap f` forms an `R`-chain whenever `L` is an `R_adj`-chain of nonempty `R`-chain
blocks `f a` linked at consecutive boundaries. -/
lemma isChain_flatMap_of_adj {α β : Type*} {R : β → β → Prop}
    (f : α → List β) (hf_ne : ∀ a, f a ≠ []) (hf_chain : ∀ a, (f a).IsChain R)
    (R_adj : α → α → Prop)
    (hf_link : ∀ a b, R_adj a b → R ((f a).getLast (hf_ne a)) ((f b).head (hf_ne b))) :
    ∀ {L : List α}, L.IsChain R_adj → (L.flatMap f).IsChain R
  | [], _ => .nil
  | [a], _ => by simpa using hf_chain a
  | a :: b :: tl, hL => by
    rw [isChain_cons_cons] at hL
    simp only [flatMap_cons]
    have hrest_ne : (b :: tl).flatMap f ≠ [] := by
      simp only [flatMap_cons, ne_eq, append_eq_nil_iff, not_and]
      exact fun hb ↦ (hf_ne b hb).elim
    refine isChain_append_of_getLast_head (hf_chain a)
      (isChain_flatMap_of_adj f hf_ne hf_chain R_adj hf_link hL.2) (hf_ne a) hrest_ne ?_
    simp only [head_append_of_ne_nil (hf_ne b)]
    exact hf_link a b hL.1

/-- `getLast?` of `L.flatMap f` when `L ≠ []` and each block `f a` is nonempty. -/
private lemma getLast?_flatMap_of_ne_nil {α β : Type*} (f : α → List β) (hf : ∀ a, f a ≠ []) :
    ∀ {L : List α} (hL : L ≠ []),
      (L.flatMap f).getLast? = some ((f (L.getLast hL)).getLast (hf (L.getLast hL)))
  | [], hL => (hL rfl).elim
  | [a], _ => by simp [getLast?_eq_some_getLast (hf a)]
  | a :: b :: tl, _ => by
    have htl : (b :: tl).flatMap f ≠ [] := by
      simp only [flatMap_cons, ne_eq, append_eq_nil_iff, not_and]
      exact fun hb ↦ (hf b hb).elim
    rw [flatMap_cons, getLast?_append_of_ne_nil (f a) htl]
    exact getLast?_flatMap_of_ne_nil f hf (cons_ne_nil b tl)

/-- `getLast` of `L.flatMap f` when `L ≠ []` and each block `f a` is nonempty. -/
lemma getLast_flatMap_of_ne_nil {α β : Type*} (f : α → List β) (hf : ∀ a, f a ≠ [])
    {L : List α} (hL : L ≠ []) (hF : L.flatMap f ≠ []) :
    (L.flatMap f).getLast hF = (f (L.getLast hL)).getLast (hf (L.getLast hL)) :=
  Option.some.inj ((getLast?_eq_some_getLast hF).symm.trans
    (getLast?_flatMap_of_ne_nil f hf hL))

end List
