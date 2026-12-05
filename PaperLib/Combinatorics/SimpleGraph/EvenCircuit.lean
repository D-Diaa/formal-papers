module

public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Even Closed Walks, Even Circuits, and Indecomposability

General simple-graph theory of cyclic indexing on `Fin t`, walk-parity predicates, indexed even
closed walks `SimpleGraph.EvenClosedWalk`, alternating odd/even edge collections, conversions
to and from `SimpleGraph.Walk`, primitivity, walk-splice indecomposability, edge-set
indecomposability, and strictness witnesses.

## Main declarations

* `finCyclicSucc`, `finCyclicPred`: cyclic successor and predecessor on `Fin t`.
* `SimpleGraph.Walk.IsEven`, `SimpleGraph.Walk.IsOdd`, `SimpleGraph.Walk.IsEvenClosed`,
  `SimpleGraph.Walk.IsEvenCircuit`, `SimpleGraph.Walk.IsEvenCycle`: walk-parity and closed-walk
  predicates on `SimpleGraph.Walk`.
* `SimpleGraph.EvenClosedWalk`: indexed even closed walks of half-length `t`, with alternating
  edge maps `oddEdge`, `evenEdge`, `oddEdgeElem`, `evenEdgeElem`, sets `oddEdges`, `evenEdges`,
  `edgeSet`, operations `swap`, `reverse`, `rotate`, and walk conversions `toWalk` / `ofWalk`.
* `SimpleGraph.EvenClosedWalk.IsPrimitive`, `SimpleGraph.EvenClosedWalk.IsCircuit`,
  `SimpleGraph.EvenClosedWalk.IsWalkSpliceIndecomposable`,
  `SimpleGraph.EvenClosedWalk.IsEdgeSetIndecomposable`, `SimpleGraph.EvenClosedWalk.IsCycle`,
  `SimpleGraph.EvenClosedWalk.isCircuit_iff_toWalk_isCircuit`,
  `SimpleGraph.EvenClosedWalk.isCycle_iff_toWalk_isCycle`,
  `SimpleGraph.EvenClosedWalk.IsCycle.isEdgeSetIndecomposable`, and
  `SimpleGraph.EvenClosedWalk.IsEdgeSetIndecomposable.isWalkSpliceIndecomposable`.
* Separation and non-vacuity witnesses on `Fin 4`, `Fin 5`, and `Fin 6`, including the
  $8$-circuit in $K_6$ that is walk-splice indecomposable yet not edge-set indecomposable.
-/

@[expose] public section

/-! ### Cyclic indexing on `Fin t` -/

section CyclicIndexing

/-- Cyclic successor on `Fin t`: `(i + 1) mod t`. -/
def finCyclicSucc {t : ℕ} (i : Fin t) : Fin t := ⟨(i.val + 1) % t, Nat.mod_lt _ i.pos⟩

/-- Cyclic predecessor on `Fin t`: `(i + t - 1) mod t`. -/
def finCyclicPred {t : ℕ} (i : Fin t) : Fin t := ⟨(i.val + t - 1) % t, Nat.mod_lt _ i.pos⟩

lemma finCyclicSucc_def {t : ℕ} (i : Fin t) :
    finCyclicSucc i = ⟨(i.val + 1) % t, Nat.mod_lt _ i.pos⟩ := rfl

lemma finCyclicPred_def {t : ℕ} (i : Fin t) :
    finCyclicPred i = ⟨(i.val + t - 1) % t, Nat.mod_lt _ i.pos⟩ := rfl

@[simp, grind =] lemma val_finCyclicSucc {t : ℕ} (i : Fin t) :
    (finCyclicSucc i).val = (i.val + 1) % t := rfl

@[simp, grind =] lemma val_finCyclicPred {t : ℕ} (i : Fin t) :
    (finCyclicPred i).val = (i.val + t - 1) % t := rfl

@[simp, grind =] lemma finCyclicSucc_finCyclicPred {t : ℕ} (i : Fin t) :
    finCyclicSucc (finCyclicPred i) = i := by
  ext; simp only [val_finCyclicSucc, val_finCyclicPred, Nat.mod_add_mod]
  rw [show i.val + t - 1 + 1 = i.val + t by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

@[simp, grind =] lemma finCyclicPred_finCyclicSucc {t : ℕ} (i : Fin t) :
    finCyclicPred (finCyclicSucc i) = i := by
  ext; simp only [val_finCyclicPred, val_finCyclicSucc]
  rcases Nat.lt_or_ge (i.val + 1) t with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + t - 1 = i.val + t by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · rw [show i.val + 1 = t by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega),
      show t - 1 = i.val by omega]

/-- `finCyclicSucc` is bijective on `Fin t`. -/
lemma finCyclicSucc_bijective (t : ℕ) : Function.Bijective (finCyclicSucc (t := t)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨finCyclicPred, finCyclicPred_finCyclicSucc, finCyclicSucc_finCyclicPred⟩

/-- `finCyclicSucc` is injective on `Fin t`. -/
lemma finCyclicSucc_injective (t : ℕ) : Function.Injective (finCyclicSucc (t := t)) :=
  (finCyclicSucc_bijective t).injective

/-- `finCyclicPred` is bijective on `Fin t`. -/
lemma finCyclicPred_bijective (t : ℕ) : Function.Bijective (finCyclicPred (t := t)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨finCyclicSucc, finCyclicSucc_finCyclicPred, finCyclicPred_finCyclicSucc⟩

/-- `finCyclicPred` is injective on `Fin t`. -/
lemma finCyclicPred_injective (t : ℕ) : Function.Injective (finCyclicPred (t := t)) :=
  (finCyclicPred_bijective t).injective

@[simp] lemma finCyclicSucc_ne_self {t : ℕ} (ht : 2 ≤ t) (i : Fin t) : finCyclicSucc i ≠ i := by
  intro h; have hval := congrArg Fin.val h; simp only [val_finCyclicSucc] at hval
  rcases Nat.lt_or_ge (i.val + 1) t with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · rw [show i.val + 1 = t by omega, Nat.mod_self] at hval; omega

@[simp] lemma finCyclicSucc_last (t : ℕ) : finCyclicSucc (Fin.last t) = 0 := by ext; simp

@[simp] lemma finCyclicSucc_castSucc {t : ℕ} (i : Fin t) : finCyclicSucc i.castSucc = i.succ := by
  ext; simp [Nat.mod_eq_of_lt (by omega : i.val + 1 < t + 1)]

@[simp] lemma finCyclicPred_zero (t : ℕ) : finCyclicPred (0 : Fin (t + 1)) = Fin.last t := by
  ext; simp [Nat.mod_eq_of_lt (by omega : t < t + 1)]

@[simp] lemma finCyclicPred_succ {t : ℕ} (i : Fin t) : finCyclicPred i.succ = i.castSucc := by
  rw [← finCyclicSucc_castSucc, finCyclicPred_finCyclicSucc]

@[simp] lemma rev_finCyclicSucc {t : ℕ} (i : Fin t) :
    (finCyclicSucc i).rev = finCyclicPred i.rev := by
  ext; simp only [Fin.val_rev, val_finCyclicSucc, val_finCyclicPred]; have hi := i.isLt
  rcases Nat.lt_or_ge (i.val + 1) t with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt, show t - (i.val + 1) + t - 1 = (t - (i.val + 1 + 1)) + t by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [show i.val + 1 = t by omega, Nat.mod_self, show t - (0 + 1) = t - 1 by omega,
      show t - t + t - 1 = t - 1 by omega, Nat.mod_eq_of_lt (by omega)]

@[simp] lemma rev_finCyclicPred {t : ℕ} (i : Fin t) :
    (finCyclicPred i).rev = finCyclicSucc i.rev := by
  have h := congrArg Fin.rev (rev_finCyclicSucc i.rev); rwa [Fin.rev_rev, Fin.rev_rev, eq_comm] at h

end CyclicIndexing

namespace SimpleGraph

/-! ### Walk parity and even closed walks -/

namespace Walk

section WalkParity

variable {V : Type*} {G : SimpleGraph V}

/-- A walk is *even* if its length is even. -/
def IsEven {u v : V} (p : G.Walk u v) : Prop := Even p.length

/-- A walk is *odd* if its length is odd. -/
def IsOdd {u v : V} (p : G.Walk u v) : Prop := Odd p.length

/-- A closed walk at `u` is an *even closed walk* if its length is even and positive. -/
def IsEvenClosed {u : V} (p : G.Walk u u) : Prop := p.IsEven ∧ 0 < p.length

/-- A closed walk at `u` is an *even circuit* if it is a circuit of even length. -/
def IsEvenCircuit {u : V} (p : G.Walk u u) : Prop := p.IsCircuit ∧ p.IsEven

/-- A closed walk at `u` is an *even cycle* if it is a simple cycle of even length. -/
def IsEvenCycle {u : V} (p : G.Walk u u) : Prop := p.IsCycle ∧ p.IsEven

lemma isEven_def {u v : V} (p : G.Walk u v) : p.IsEven = Even p.length := rfl

lemma isOdd_def {u v : V} (p : G.Walk u v) : p.IsOdd = Odd p.length := rfl

lemma isEvenClosed_def {u : V} (p : G.Walk u u) : p.IsEvenClosed = (p.IsEven ∧ 0 < p.length) := rfl

lemma isEvenCircuit_def {u : V} (p : G.Walk u u) : p.IsEvenCircuit = (p.IsCircuit ∧ p.IsEven) := rfl

lemma isEvenCycle_def {u : V} (p : G.Walk u u) : p.IsEvenCycle = (p.IsCycle ∧ p.IsEven) := rfl

@[simp, grind =] lemma isEven_iff {u v : V} (p : G.Walk u v) : p.IsEven ↔ Even p.length := .rfl

@[simp, grind =] lemma isOdd_iff {u v : V} (p : G.Walk u v) : p.IsOdd ↔ Odd p.length := .rfl

@[simp, grind =] lemma isEvenClosed_iff {u : V} (p : G.Walk u u) :
    p.IsEvenClosed ↔ p.IsEven ∧ 0 < p.length := .rfl

@[simp, grind =] lemma isEvenCircuit_iff {u : V} (p : G.Walk u u) :
    p.IsEvenCircuit ↔ p.IsCircuit ∧ p.IsEven := .rfl

@[simp, grind =] lemma isEvenCycle_iff {u : V} (p : G.Walk u u) :
    p.IsEvenCycle ↔ p.IsCycle ∧ p.IsEven := .rfl

/-- A walk is even if and only if it is not odd. -/
lemma isEven_iff_not_isOdd {u v : V} (p : G.Walk u v) : p.IsEven ↔ ¬ p.IsOdd := by
  simp [Nat.not_odd_iff_even]

/-- A walk is odd if and only if it is not even. -/
lemma isOdd_iff_not_isEven {u v : V} (p : G.Walk u v) : p.IsOdd ↔ ¬ p.IsEven := by
  simp [Nat.not_even_iff_odd]

lemma isEven_nil {u : V} : (nil : G.Walk u u).IsEven := by simp

lemma not_isOdd_nil {u : V} : ¬ (nil : G.Walk u u).IsOdd := by simp

lemma isEven_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (cons h p).IsEven ↔ p.IsOdd := by simp [Nat.even_add_one, Nat.not_even_iff_odd]

lemma isOdd_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (cons h p).IsOdd ↔ p.IsEven := by simp [Nat.odd_add_one, Nat.not_odd_iff_even]

lemma IsEven.append {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsEven) (hq : q.IsEven) : (p.append q).IsEven := by simpa using hp.add hq

lemma isEven_reverse {u v : V} (p : G.Walk u v) : p.reverse.IsEven ↔ p.IsEven := by simp

lemma isOdd_reverse {u v : V} (p : G.Walk u v) : p.reverse.IsOdd ↔ p.IsOdd := by simp

/-- Every even cycle is an even circuit. -/
lemma IsEvenCycle.isEvenCircuit {u : V} {p : G.Walk u u} (h : p.IsEvenCycle) : p.IsEvenCircuit :=
  ⟨h.1.isCircuit, h.2⟩

/-- Every even circuit is an even closed walk. -/
lemma IsEvenCircuit.isEvenClosed {u : V} {p : G.Walk u u} (h : p.IsEvenCircuit) : p.IsEvenClosed :=
  ⟨h.2, Walk.not_nil_iff_lt_length.mp h.1.not_nil⟩

/-- Every even closed walk has length at least `2`. -/
lemma IsEvenClosed.two_le_length {u : V} {p : G.Walk u u} (h : p.IsEvenClosed) : 2 ≤ p.length := by
  rcases h with ⟨⟨t, ht⟩, hpos⟩; omega

/-- Every even closed walk has length `2 * t` for some integer `t ≥ 1`. -/
lemma IsEvenClosed.exists_length_eq_two_mul {u : V} {p : G.Walk u u} (h : p.IsEvenClosed) :
    ∃ t : ℕ, 1 ≤ t ∧ p.length = 2 * t := by
  rcases h with ⟨⟨t, ht⟩, hpos⟩; exact ⟨t, by omega, by omega⟩

/-- Every even circuit has length at least `4`. -/
lemma IsEvenCircuit.four_le_length {u : V} {p : G.Walk u u} (h : p.IsEvenCircuit) :
    4 ≤ p.length := by have := h.1.three_le_length; rcases h.2 with ⟨t, ht⟩; omega

/-- Every even cycle has length at least `4`. -/
lemma IsEvenCycle.four_le_length {u : V} {p : G.Walk u u} (h : p.IsEvenCycle) : 4 ≤ p.length :=
  h.isEvenCircuit.four_le_length

end WalkParity

end Walk

/-! ### Indexed even closed walks and correspondence with graph walks -/

/-- An indexed even closed walk of half-length `t` in a simple graph `G`: two vertex maps
`x, y : Fin t → V` with `x i ~ y i` and `y i ~ x (finCyclicSucc i)` for every `i : Fin t`. -/
@[ext]
structure EvenClosedWalk {V : Type*} (G : SimpleGraph V) (t : ℕ) where
  /-- The even-position vertices `x_0, ..., x_{t-1}` along the walk. -/
  x : Fin t → V
  /-- The odd-position vertices `y_0, ..., y_{t-1}` along the walk. -/
  y : Fin t → V
  /-- Adjacency of the odd-indexed steps `x_i ~ y_i`. -/
  adj_odd : ∀ i : Fin t, G.Adj (x i) (y i)
  /-- Adjacency of the even-indexed steps `y_i ~ x_{(i+1) mod t}`. -/
  adj_even : ∀ i : Fin t, G.Adj (y i) (x (finCyclicSucc i))

namespace EvenClosedWalk

section BasicAndSymmetries

variable {V : Type*} {G : SimpleGraph V} {t : ℕ} (W : G.EvenClosedWalk t)

/-- The `i`-th odd edge `{x_i, y_i}` of an indexed even closed walk `W`. -/
def oddEdge (i : Fin t) : Sym2 V := s(W.x i, W.y i)

/-- The `i`-th even edge `{y_i, x_{(i+1) mod t}}` of an indexed even closed walk `W`. -/
def evenEdge (i : Fin t) : Sym2 V := s(W.y i, W.x (finCyclicSucc i))

/-- The `i`-th odd edge of `W` as an element of `G.edgeSet`. -/
def oddEdgeElem (i : Fin t) : G.edgeSet := ⟨W.oddEdge i, W.adj_odd i⟩

/-- The `i`-th even edge of `W` as an element of `G.edgeSet`. -/
def evenEdgeElem (i : Fin t) : G.edgeSet := ⟨W.evenEdge i, W.adj_even i⟩

/-- The set of odd-indexed edges of `W`. -/
def oddEdges : Set (Sym2 V) := Set.range W.oddEdge

/-- The set of even-indexed edges of `W`. -/
def evenEdges : Set (Sym2 V) := Set.range W.evenEdge

/-- The total edge set `oddEdges W ∪ evenEdges W` of `W`. -/
def edgeSet : Set (Sym2 V) := W.oddEdges ∪ W.evenEdges

lemma oddEdge_def (i : Fin t) : W.oddEdge i = s(W.x i, W.y i) := rfl

lemma evenEdge_def (i : Fin t) : W.evenEdge i = s(W.y i, W.x (finCyclicSucc i)) := rfl

lemma oddEdgeElem_def (i : Fin t) : W.oddEdgeElem i = ⟨W.oddEdge i, W.adj_odd i⟩ := rfl

lemma evenEdgeElem_def (i : Fin t) : W.evenEdgeElem i = ⟨W.evenEdge i, W.adj_even i⟩ := rfl

@[simp, grind =] lemma coe_oddEdgeElem (i : Fin t) : (W.oddEdgeElem i : Sym2 V) = W.oddEdge i := rfl

@[simp, grind =] lemma coe_evenEdgeElem (i : Fin t) :
    (W.evenEdgeElem i : Sym2 V) = W.evenEdge i := rfl

@[simp] lemma oddEdge_mem_edgeSet_graph (i : Fin t) : W.oddEdge i ∈ G.edgeSet := W.adj_odd i

@[simp] lemma evenEdge_mem_edgeSet_graph (i : Fin t) : W.evenEdge i ∈ G.edgeSet := W.adj_even i

@[simp] lemma oddEdge_mem_edgeSet (i : Fin t) : W.oddEdge i ∈ W.edgeSet := Or.inl ⟨i, rfl⟩

@[simp] lemma evenEdge_mem_edgeSet (i : Fin t) : W.evenEdge i ∈ W.edgeSet := Or.inr ⟨i, rfl⟩

lemma edgeSet_subset_graph_edgeSet : W.edgeSet ⊆ G.edgeSet := by
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩); exacts [W.adj_odd i, W.adj_even i]

/-- Half-step swap `(y, x ∘ finCyclicSucc)` of an indexed even closed walk `W`. -/
def swap : G.EvenClosedWalk t where
  x := W.y; y i := W.x (finCyclicSucc i)
  adj_odd := W.adj_even; adj_even i := W.adj_odd (finCyclicSucc i)

@[simp, grind =] lemma swap_x (i : Fin t) : W.swap.x i = W.y i := rfl

@[simp, grind =] lemma swap_y (i : Fin t) : W.swap.y i = W.x (finCyclicSucc i) := rfl

@[simp, grind =] lemma oddEdge_swap (i : Fin t) : W.swap.oddEdge i = W.evenEdge i := rfl

@[simp, grind =] lemma evenEdge_swap (i : Fin t) :
    W.swap.evenEdge i = W.oddEdge (finCyclicSucc i) := rfl

@[simp] lemma oddEdges_swap : W.swap.oddEdges = W.evenEdges := rfl

@[simp] lemma evenEdges_swap : W.swap.evenEdges = W.oddEdges :=
  (finCyclicSucc_bijective t).surjective.range_comp W.oddEdge

@[simp] lemma edgeSet_swap : W.swap.edgeSet = W.edgeSet := by
  rw [edgeSet, oddEdges_swap, evenEdges_swap, Set.union_comm, edgeSet]

/-- Reversal `(x ∘ Fin.rev, y ∘ finCyclicPred ∘ Fin.rev)` of an indexed even closed walk `W`. -/
def reverse : G.EvenClosedWalk t where
  x i := W.x i.rev; y i := W.y (finCyclicPred i.rev)
  adj_odd i := by simpa using (W.adj_even (finCyclicPred i.rev)).symm
  adj_even i := by rw [rev_finCyclicSucc]; exact (W.adj_odd (finCyclicPred i.rev)).symm

@[simp, grind =] lemma reverse_x (i : Fin t) : W.reverse.x i = W.x i.rev := rfl

@[simp, grind =] lemma reverse_y (i : Fin t) : W.reverse.y i = W.y (finCyclicPred i.rev) := rfl

/-- Reversing an indexed even closed walk twice recovers the original walk. -/
@[simp] lemma reverse_reverse : W.reverse.reverse = W := by ext i <;> simp

@[simp, grind =] lemma oddEdge_reverse (i : Fin t) :
    W.reverse.oddEdge i = W.evenEdge (finCyclicPred i.rev) := by
  simp [oddEdge, evenEdge, Sym2.eq_swap]

@[simp, grind =] lemma evenEdge_reverse (i : Fin t) :
    W.reverse.evenEdge i = W.oddEdge (finCyclicPred i.rev) := by
  simp [evenEdge, oddEdge, Sym2.eq_swap]

private lemma finCyclicPred_comp_rev_bijective (t : ℕ) :
    Function.Bijective (fun i : Fin t ↦ finCyclicPred i.rev) :=
  (finCyclicPred_bijective t).comp Fin.rev_bijective

@[simp] lemma oddEdges_reverse : W.reverse.oddEdges = W.evenEdges := by
  rw [oddEdges, funext W.oddEdge_reverse]
  exact (finCyclicPred_comp_rev_bijective t).surjective.range_comp W.evenEdge

@[simp] lemma evenEdges_reverse : W.reverse.evenEdges = W.oddEdges := by
  rw [evenEdges, funext W.evenEdge_reverse]
  exact (finCyclicPred_comp_rev_bijective t).surjective.range_comp W.oddEdge

@[simp] lemma edgeSet_reverse : W.reverse.edgeSet = W.edgeSet := by
  rw [edgeSet, oddEdges_reverse, evenEdges_reverse, Set.union_comm, edgeSet]

private lemma finRotateIdx_bijective (t k : ℕ) :
    Function.Bijective (fun i : Fin t ↦ (⟨(i.val + k) % t, Nat.mod_lt _ i.pos⟩ : Fin t)) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun j ↦ ⟨(j.val + t - k % t) % t, Nat.mod_lt _ j.pos⟩, fun i ↦ ?_, fun j ↦ ?_⟩
  · ext; have hi := i.isLt; have hk := Nat.mod_lt k i.pos; dsimp only
    rw [show (i.val + k) % t + t - k % t = (i.val + k) % t + (t - k % t) by omega,
      Nat.mod_add_mod, show i.val + k + (t - k % t) = i.val + t + t * (k / t) by
        have := Nat.div_add_mod k t; omega,
      Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · ext; have hj := j.isLt; have hk := Nat.mod_lt k j.pos; have hle := Nat.mod_le k t; dsimp only
    rw [Nat.mod_add_mod, show j.val + t - k % t + k = j.val + t + (k - k % t) by omega,
      show k - k % t = t * (k / t) by have := Nat.div_add_mod k t; omega,
      Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma finRotateIdx_succ_eq {t : ℕ} (k : ℕ) (i : Fin t) :
    (⟨((finCyclicSucc i).val + k) % t, Nat.mod_lt _ (finCyclicSucc i).pos⟩ : Fin t) =
      finCyclicSucc ⟨(i.val + k) % t, Nat.mod_lt _ i.pos⟩ := by
  ext; simp only [val_finCyclicSucc, Nat.mod_add_mod]; congr 1; omega

/-- Cyclic rotation of an indexed even closed walk `W` by `k` half-steps. -/
def rotate (k : ℕ) : G.EvenClosedWalk t where
  x i := W.x ⟨(i.val + k) % t, Nat.mod_lt _ i.pos⟩
  y i := W.y ⟨(i.val + k) % t, Nat.mod_lt _ i.pos⟩
  adj_odd i := W.adj_odd ⟨(i.val + k) % t, Nat.mod_lt _ i.pos⟩
  adj_even i := by
    rw [finRotateIdx_succ_eq k i]; exact W.adj_even ⟨(i.val + k) % t, Nat.mod_lt _ i.pos⟩

@[simp, grind =] lemma rotate_x (k : ℕ) (i : Fin t) :
    (W.rotate k).x i = W.x ⟨(i.val + k) % t, Nat.mod_lt _ i.pos⟩ := rfl

@[simp, grind =] lemma rotate_y (k : ℕ) (i : Fin t) :
    (W.rotate k).y i = W.y ⟨(i.val + k) % t, Nat.mod_lt _ i.pos⟩ := rfl

@[simp] lemma rotate_zero : W.rotate 0 = W := by ext i <;> simp [Nat.mod_eq_of_lt i.isLt]

@[simp, grind =] lemma oddEdge_rotate (k : ℕ) (i : Fin t) :
    (W.rotate k).oddEdge i = W.oddEdge ⟨(i.val + k) % t, Nat.mod_lt _ i.pos⟩ := rfl

@[simp, grind =] lemma evenEdge_rotate (k : ℕ) (i : Fin t) :
    (W.rotate k).evenEdge i = W.evenEdge ⟨(i.val + k) % t, Nat.mod_lt _ i.pos⟩ := by
  simp only [evenEdge, rotate_y, rotate_x, ← finRotateIdx_succ_eq]

@[simp] lemma oddEdges_rotate (k : ℕ) : (W.rotate k).oddEdges = W.oddEdges :=
  (finRotateIdx_bijective t k).surjective.range_comp W.oddEdge

@[simp] lemma evenEdges_rotate (k : ℕ) : (W.rotate k).evenEdges = W.evenEdges := by
  rw [evenEdges, funext (W.evenEdge_rotate k)]
  exact (finRotateIdx_bijective t k).surjective.range_comp W.evenEdge

@[simp] lemma edgeSet_rotate (k : ℕ) : (W.rotate k).edgeSet = W.edgeSet := by
  rw [edgeSet, oddEdges_rotate, evenEdges_rotate, edgeSet]

end BasicAndSymmetries

section WalkCorrespondence

variable {V : Type*} {G : SimpleGraph V} {t : ℕ}

private lemma length_flatMap_pair {α β : Type*} (l : List α) (f g : α → β) :
    (l.flatMap fun a ↦ [f a, g a]).length = 2 * l.length := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]; omega

private lemma getElem_flatMap_pair {α β : Type*} :
    ∀ (l : List α) (f g : α → β) (k : ℕ) (hk : k < l.length),
      ((l.flatMap fun a ↦ [f a, g a])[2 * k]'(by rw [length_flatMap_pair]; omega) = f l[k]) ∧
      ((l.flatMap fun a ↦ [f a, g a])[2 * k + 1]'(by rw [length_flatMap_pair]; omega) = g l[k])
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, _, 0, _ => by simp
  | _ :: tl, f, g, k + 1, hk => by
    have ih := getElem_flatMap_pair tl f g k (by simpa using hk)
    exact ⟨by simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using ih.1,
      by simpa [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega] using ih.2⟩

private lemma getElem_flatMap_pair_finRange {β : Type*} (f g : Fin t → β) (i : Fin t) :
    (((List.finRange t).flatMap fun a ↦ [f a, g a])[2 * i.val]'(by
      rw [length_flatMap_pair, List.length_finRange]; omega) = f i) ∧
    (((List.finRange t).flatMap fun a ↦ [f a, g a])[2 * i.val + 1]'(by
      rw [length_flatMap_pair, List.length_finRange]; omega) = g i) := by
  have h := getElem_flatMap_pair (List.finRange t) f g i.val (by simp)
  exact ⟨h.1.trans (by simp), h.2.trans (by simp)⟩

/-- The closed graph walk based at `W.x ⟨0, _⟩` of length `2 * t` induced by `W` (`t ≥ 1`). -/
def toWalk (W : G.EvenClosedWalk t) (ht : 1 ≤ t) :
    G.Walk (W.x ⟨0, by omega⟩) (W.x ⟨0, by omega⟩) :=
  let l := ((List.finRange t).flatMap fun i : Fin t ↦ [W.x i, W.y i]) ++ [W.x ⟨0, by omega⟩]
  have hne : l ≠ [] := by simp [l]
  have hhead : l.head hne = W.x ⟨0, by omega⟩ := by
    obtain ⟨_, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : t ≠ 0)
    simp [l, List.finRange_succ]
  have hchain : l.IsChain G.Adj := by
    have hlen : l.length = 2 * t + 1 := by
      rw [List.length_append, length_flatMap_pair, List.length_finRange, List.length_singleton]
    have hge : ∀ i : Fin t, l[2 * i.val]'(by omega) = W.x i := fun i ↦ by
      simp only [l]; rw [List.getElem_append_left (by rw [length_flatMap_pair]; simp)]
      exact (getElem_flatMap_pair_finRange W.x W.y i).1
    have hgo : ∀ i : Fin t, l[2 * i.val + 1]'(by omega) = W.y i := fun i ↦ by
      simp only [l]; rw [List.getElem_append_left (by rw [length_flatMap_pair]; simp; omega)]
      exact (getElem_flatMap_pair_finRange W.x W.y i).2
    have hgl : l[2 * t]'(by omega) = W.x ⟨0, by omega⟩ := by
      simp only [l]; rw [List.getElem_append_right (by rw [length_flatMap_pair]; simp)]; simp
    rw [List.isChain_iff_getElem]; intro n hn; rw [hlen] at hn
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact hge ⟨k, by omega⟩ ▸ hgo ⟨k, by omega⟩ ▸ W.adj_odd ⟨k, by omega⟩
    · have hk : k < t := by omega
      rw [hgo ⟨k, hk⟩]
      rcases Nat.lt_or_ge (k + 1) t with hlt | hge'
      · rw [show l[2 * k + 1 + 1] = l[2 * (⟨k + 1, hlt⟩ : Fin t).val]'(by simp; omega) by congr 1,
          hge ⟨k + 1, hlt⟩, show (⟨k + 1, hlt⟩ : Fin t) = finCyclicSucc ⟨k, hk⟩ by
            ext; simp [Nat.mod_eq_of_lt hlt]]
        exact W.adj_even ⟨k, hk⟩
      · rw [show l[2 * k + 1 + 1] = l[2 * t]'(by omega) by congr 1; omega, hgl,
          show (⟨0, by omega⟩ : Fin t) = finCyclicSucc ⟨k, hk⟩ by
            ext; simp [show k + 1 = t by omega]]
        exact W.adj_even ⟨k, hk⟩
  (Walk.ofSupport l hne hchain).copy hhead (by simp [l])

/-- Explicit vertex support list of `W.toWalk ht`. -/
lemma support_toWalk (W : G.EvenClosedWalk t) (ht : 1 ≤ t) :
    (W.toWalk ht).support =
      ((List.finRange t).flatMap fun i : Fin t ↦ [W.x i, W.y i]) ++ [W.x ⟨0, by omega⟩] := by
  simp [toWalk]

/-- The walk `W.toWalk ht` has length `2 * t`. -/
@[simp, grind =] lemma length_toWalk (W : G.EvenClosedWalk t) (ht : 1 ≤ t) :
    (W.toWalk ht).length = 2 * t := by
  have h := (W.toWalk ht).length_support
  rw [support_toWalk, List.length_append, length_flatMap_pair] at h; simp at h; omega

/-- The walk `W.toWalk ht` is an even closed walk. -/
lemma isEvenClosed_toWalk (W : G.EvenClosedWalk t) (ht : 1 ≤ t) :
    (W.toWalk ht).IsEvenClosed := ⟨⟨t, by rw [length_toWalk]; omega⟩, by rw [length_toWalk]; omega⟩

@[simp] lemma getVert_toWalk_two_mul (W : G.EvenClosedWalk t) (ht : 1 ≤ t) (i : Fin t) :
    (W.toWalk ht).getVert (2 * i.val) = W.x i := by
  rw [Walk.getVert_eq_support_getElem _ (by rw [length_toWalk]; omega)]; simp only [support_toWalk]
  rw [List.getElem_append_left (by rw [length_flatMap_pair]; simp)]
  exact (getElem_flatMap_pair_finRange W.x W.y i).1

@[simp] lemma getVert_toWalk_two_mul_add_one (W : G.EvenClosedWalk t) (ht : 1 ≤ t) (i : Fin t) :
    (W.toWalk ht).getVert (2 * i.val + 1) = W.y i := by
  rw [Walk.getVert_eq_support_getElem _ (by rw [length_toWalk]; omega)]; simp only [support_toWalk]
  rw [List.getElem_append_left (by rw [length_flatMap_pair]; simp; omega)]
  exact (getElem_flatMap_pair_finRange W.x W.y i).2

/-- Explicit alternating edge list of `W.toWalk ht`. -/
lemma edges_toWalk (W : G.EvenClosedWalk t) (ht : 1 ≤ t) :
    (W.toWalk ht).edges =
      (List.finRange t).flatMap fun i : Fin t ↦ [W.oddEdge i, W.evenEdge i] := by
  apply List.ext_getElem
  · rw [Walk.length_edges, length_toWalk, length_flatMap_pair, List.length_finRange]
  · intro n hn₁ _; rw [Walk.getElem_edges]
    have hn_lt : n < 2 * t := by rwa [Walk.length_edges, length_toWalk] at hn₁
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> have hk : k < t := by omega
    · rw [(getElem_flatMap_pair_finRange W.oddEdge W.evenEdge ⟨k, hk⟩).1,
        W.getVert_toWalk_two_mul ht ⟨k, hk⟩, W.getVert_toWalk_two_mul_add_one ht ⟨k, hk⟩, oddEdge]
    · rw [(getElem_flatMap_pair_finRange W.oddEdge W.evenEdge ⟨k, hk⟩).2,
        W.getVert_toWalk_two_mul_add_one ht ⟨k, hk⟩]
      rcases Nat.lt_or_ge (k + 1) t with hlt | hge
      · rw [show 2 * k + 1 + 1 = 2 * (⟨k + 1, hlt⟩ : Fin t).val by simp; omega,
          W.getVert_toWalk_two_mul ht ⟨k + 1, hlt⟩, evenEdge,
          show finCyclicSucc ⟨k, hk⟩ = ⟨k + 1, hlt⟩ by ext; simp [Nat.mod_eq_of_lt hlt]]
      · rw [show 2 * k + 1 + 1 = (W.toWalk ht).length by rw [length_toWalk]; omega,
          Walk.getVert_length, evenEdge,
          show finCyclicSucc ⟨k, hk⟩ = ⟨0, by omega⟩ by ext; simp [show k + 1 = t by omega]]

/-- The underlying edge set of `W.toWalk ht` coincides with `W.edgeSet`. -/
@[simp] lemma edgeSet_toWalk (W : G.EvenClosedWalk t) (ht : 1 ≤ t) :
    (W.toWalk ht).edgeSet = W.edgeSet := by
  ext e; simp only [Walk.mem_edgeSet, edges_toWalk, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, edgeSet, oddEdges, evenEdges, Set.mem_union,
    Set.mem_range]
  exact ⟨by rintro ⟨i, rfl | rfl⟩; exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩],
    by rintro (⟨i, rfl⟩ | ⟨i, rfl⟩); exacts [⟨i, Or.inl rfl⟩, ⟨i, Or.inr rfl⟩]⟩

/-- Construct an indexed even closed walk of half-length `t` from a closed walk `p` of length
`2 * t`, sampling `x i = p.getVert (2 * i)` and `y i = p.getVert (2 * i + 1)`. -/
def ofWalk {u : V} (p : G.Walk u u) (hp : p.length = 2 * t) : G.EvenClosedWalk t where
  x i := p.getVert (2 * i.val); y i := p.getVert (2 * i.val + 1)
  adj_odd i := p.adj_getVert_succ (by omega)
  adj_even i := by
    have hi := i.isLt; have hadj := p.adj_getVert_succ (i := 2 * i.val + 1) (by omega)
    rcases Nat.lt_or_ge (i.val + 1) t with hlt | hge
    · simpa [finCyclicSucc, Nat.mod_eq_of_lt hlt, Nat.mul_add] using hadj
    · simpa [finCyclicSucc, show i.val + 1 = t by omega, Nat.mod_self,
        show 2 * i.val + 2 = p.length by omega] using hadj

@[simp, grind =] lemma ofWalk_x {u : V} (p : G.Walk u u) (hp : p.length = 2 * t) (i : Fin t) :
    (ofWalk p hp).x i = p.getVert (2 * i.val) := rfl

@[simp, grind =] lemma ofWalk_y {u : V} (p : G.Walk u u) (hp : p.length = 2 * t) (i : Fin t) :
    (ofWalk p hp).y i = p.getVert (2 * i.val + 1) := rfl

/-- Converting an indexed even closed walk to a graph walk and back recovers the indexed walk. -/
@[simp] lemma ofWalk_toWalk (W : G.EvenClosedWalk t) (ht : 1 ≤ t) :
    ofWalk (W.toWalk ht) (W.length_toWalk ht) = W := by
  ext i; exacts [W.getVert_toWalk_two_mul ht i, W.getVert_toWalk_two_mul_add_one ht i]

/-- Converting a closed graph walk of length `2 * t` (`t ≥ 1`) to an indexed even closed walk and
back recovers the original graph walk up to endpoint identification. -/
@[simp] lemma toWalk_ofWalk {u : V} (p : G.Walk u u) (hp : p.length = 2 * t) (ht : 1 ≤ t) :
    ((ofWalk p hp).toWalk ht).copy
      ((ofWalk_x p hp ⟨0, by omega⟩).trans p.getVert_zero)
      ((ofWalk_x p hp ⟨0, by omega⟩).trans p.getVert_zero) = p := by
  apply Walk.support_injective; apply List.ext_getElem
  · rw [Walk.length_support, Walk.length_copy, length_toWalk, Walk.length_support, hp]
  · intro n _ hn₂
    rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert, Walk.getVert_copy]
    rcases Nat.lt_or_eq_of_le (by rw [Walk.length_support, hp] at hn₂; omega : n ≤ 2 * t) with
      hlt | rfl
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      exacts [(ofWalk p hp).getVert_toWalk_two_mul ht ⟨k, by omega⟩,
        (ofWalk p hp).getVert_toWalk_two_mul_add_one ht ⟨k, by omega⟩]
    · rw [((ofWalk p hp).toWalk ht).getVert_of_length_le ((length_toWalk _ ht).le),
        p.getVert_of_length_le hp.le, ofWalk_x, mul_zero, p.getVert_zero]

end WalkCorrespondence

/-! ### Circuits, cycles, primitivity, and indecomposability -/

section PredicatesAndCharacterizations

variable {V : Type*} {G : SimpleGraph V} {t : ℕ}

/-- An indexed even closed walk `W` is *primitive* if `W.x` and `W.y` are injective. -/
def IsPrimitive (W : G.EvenClosedWalk t) : Prop := Function.Injective W.x ∧ Function.Injective W.y

/-- An indexed even closed walk `W` is an *even circuit* if its odd and even edge maps are
injective with disjoint ranges. -/
def IsCircuit (W : G.EvenClosedWalk t) : Prop :=
  Function.Injective W.oddEdge ∧ Function.Injective W.evenEdge ∧ Disjoint W.oddEdges W.evenEdges

/-- An indexed even closed walk `W` is *walk-splice indecomposable* if it is a primitive circuit. -/
def IsWalkSpliceIndecomposable (W : G.EvenClosedWalk t) : Prop := W.IsCircuit ∧ W.IsPrimitive

/-- An indexed even closed walk `W` is *edge-set indecomposable* if it is an even circuit whose
edge set cannot be partitioned into the edge sets of two nonempty indexed even circuits. -/
def IsEdgeSetIndecomposable (W : G.EvenClosedWalk t) : Prop :=
  W.IsCircuit ∧ ¬ ∃ (t₁ t₂ : ℕ) (_ : 1 ≤ t₁) (_ : 1 ≤ t₂)
    (W₁ : G.EvenClosedWalk t₁) (W₂ : G.EvenClosedWalk t₂),
    W₁.IsCircuit ∧ W₂.IsCircuit ∧ Disjoint W₁.edgeSet W₂.edgeSet ∧
    W.edgeSet = W₁.edgeSet ∪ W₂.edgeSet

/-- An indexed even closed walk `W` is an *even cycle* if `t ≥ 2` and `W.x`, `W.y` are injective
with disjoint images. -/
def IsCycle (W : G.EvenClosedWalk t) : Prop :=
  2 ≤ t ∧ Function.Injective W.x ∧ Function.Injective W.y ∧
    Disjoint (Set.range W.x) (Set.range W.y)

@[simp, grind =] lemma isPrimitive_iff (W : G.EvenClosedWalk t) :
    W.IsPrimitive ↔ Function.Injective W.x ∧ Function.Injective W.y := .rfl

@[simp, grind =] lemma isCircuit_iff (W : G.EvenClosedWalk t) :
    W.IsCircuit ↔ Function.Injective W.oddEdge ∧ Function.Injective W.evenEdge ∧
      Disjoint W.oddEdges W.evenEdges := .rfl

@[simp, grind =] lemma isWalkSpliceIndecomposable_iff (W : G.EvenClosedWalk t) :
    W.IsWalkSpliceIndecomposable ↔ W.IsCircuit ∧ W.IsPrimitive := .rfl

@[simp, grind =] lemma isEdgeSetIndecomposable_iff (W : G.EvenClosedWalk t) :
    W.IsEdgeSetIndecomposable ↔ W.IsCircuit ∧ ¬ ∃ (t₁ t₂ : ℕ) (_ : 1 ≤ t₁) (_ : 1 ≤ t₂)
      (W₁ : G.EvenClosedWalk t₁) (W₂ : G.EvenClosedWalk t₂),
      W₁.IsCircuit ∧ W₂.IsCircuit ∧ Disjoint W₁.edgeSet W₂.edgeSet ∧
      W.edgeSet = W₁.edgeSet ∪ W₂.edgeSet := .rfl

@[simp, grind =] lemma isCycle_iff (W : G.EvenClosedWalk t) :
    W.IsCycle ↔ 2 ≤ t ∧ Function.Injective W.x ∧ Function.Injective W.y ∧
      Disjoint (Set.range W.x) (Set.range W.y) := .rfl

private lemma nodup_flatMap_pair_finRange_iff {β : Type*} (f g : Fin t → β) :
    ((List.finRange t).flatMap fun i : Fin t ↦ [f i, g i]).Nodup ↔
      Function.Injective f ∧ Function.Injective g ∧ Disjoint (Set.range f) (Set.range g) := by
  have hlen : ((List.finRange t).flatMap fun i : Fin t ↦ [f i, g i]).length = 2 * t := by
    rw [length_flatMap_pair, List.length_finRange]
  have hget := getElem_flatMap_pair_finRange f g
  rw [List.nodup_iff_injective_get, Set.disjoint_left]; constructor
  · intro hinj; refine ⟨fun i j h ↦ ?_, fun i j h ↦ ?_, ?_⟩
    · have h1 := Fin.val_eq_of_eq (hinj (a₁ := ⟨2 * i.val, by omega⟩) (a₂ := ⟨2 * j.val, by omega⟩)
        (by simpa [(hget i).1, (hget j).1] using h)); dsimp only at h1; ext; omega
    · have h1 := Fin.val_eq_of_eq (hinj (a₁ := ⟨2 * i.val + 1, by omega⟩)
        (a₂ := ⟨2 * j.val + 1, by omega⟩) (by simpa [(hget i).2, (hget j).2] using h))
      dsimp only at h1; ext; omega
    · rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      have h1 := Fin.val_eq_of_eq (hinj (a₁ := ⟨2 * i.val, by omega⟩)
        (a₂ := ⟨2 * j.val + 1, by omega⟩) (by simpa [(hget i).1, (hget j).2] using hj.symm))
      dsimp only at h1; omega
  · rintro ⟨hf, hg, hdisj⟩ ⟨a, ha⟩ ⟨b, hb⟩ hab; simp only [List.get_eq_getElem] at hab
    rcases Nat.even_or_odd' a with ⟨i, rfl | rfl⟩ <;> rcases Nat.even_or_odd' b with ⟨j, rfl | rfl⟩
    · rw [(hget ⟨i, by omega⟩).1, (hget ⟨j, by omega⟩).1] at hab
      have h1 := Fin.val_eq_of_eq (hf hab); dsimp only at h1; ext; dsimp only; omega
    · rw [(hget ⟨i, by omega⟩).1, (hget ⟨j, by omega⟩).2] at hab
      exact False.elim (hdisj ⟨⟨i, by omega⟩, rfl⟩ ⟨⟨j, by omega⟩, hab.symm⟩)
    · rw [(hget ⟨i, by omega⟩).2, (hget ⟨j, by omega⟩).1] at hab
      exact False.elim (hdisj ⟨⟨j, by omega⟩, rfl⟩ ⟨⟨i, by omega⟩, hab⟩)
    · rw [(hget ⟨i, by omega⟩).2, (hget ⟨j, by omega⟩).2] at hab
      have h1 := Fin.val_eq_of_eq (hg hab); dsimp only at h1; ext; dsimp only; omega

/-- Characterization of `W.IsCircuit` via `oddEdgeElem` and `evenEdgeElem`. -/
theorem isCircuit_iff_injective_and_disjoint_edgeElem (W : G.EvenClosedWalk t) :
    W.IsCircuit ↔ Function.Injective W.oddEdgeElem ∧ Function.Injective W.evenEdgeElem ∧
      Disjoint (Set.range W.oddEdgeElem) (Set.range W.evenEdgeElem) := by
  have hodd : W.oddEdge = Subtype.val ∘ W.oddEdgeElem := rfl
  have heven : W.evenEdge = Subtype.val ∘ W.evenEdgeElem := rfl
  rw [isCircuit_iff, oddEdges, evenEdges, hodd, heven,
    Subtype.val_injective.of_comp_iff W.oddEdgeElem,
    Subtype.val_injective.of_comp_iff W.evenEdgeElem, Set.range_comp, Set.range_comp,
    Set.disjoint_image_iff Subtype.val_injective]

/-- For `t ≥ 1`, `W` is an indexed even circuit if and only if `W.toWalk ht` is a graph circuit. -/
theorem isCircuit_iff_toWalk_isCircuit (W : G.EvenClosedWalk t) (ht : 1 ≤ t) :
    W.IsCircuit ↔ (W.toWalk ht).IsCircuit := by
  have hne : W.toWalk ht ≠ Walk.nil := by
    intro h; have hlen := congrArg Walk.length h; rw [length_toWalk] at hlen; simp at hlen; omega
  rw [Walk.isCircuit_def, Walk.isTrail_def, and_iff_left hne, edges_toWalk,
    nodup_flatMap_pair_finRange_iff, isCircuit_iff, oddEdges, evenEdges]

/-- For `t ≥ 1`, `W` is an indexed even circuit iff `W.toWalk ht` is an even graph circuit. -/
theorem isCircuit_iff_toWalk_isEvenCircuit (W : G.EvenClosedWalk t) (ht : 1 ≤ t) :
    W.IsCircuit ↔ (W.toWalk ht).IsEvenCircuit := by
  rw [Walk.isEvenCircuit_iff, ← isCircuit_iff_toWalk_isCircuit,
    and_iff_left (W.isEvenClosed_toWalk ht).1]

/-- Every indexed even cycle is an indexed even circuit. -/
theorem IsCycle.isCircuit {W : G.EvenClosedWalk t} (hW : W.IsCycle) : W.IsCircuit := by
  rcases hW with ⟨ht, hx, hy, hdisj⟩
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, Set.disjoint_left.mpr ?_⟩
  · rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩
    exacts [hx h1, False.elim (Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j, h1.symm⟩)]
  · rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩
    exacts [hy h1, False.elim (Set.disjoint_left.mp hdisj ⟨finCyclicSucc j, h1.symm⟩ ⟨i, rfl⟩)]
  · rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; rcases Sym2.eq_iff.mp hj.symm with ⟨h1, _⟩ | ⟨h1, h2⟩
    exacts [Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j, h1.symm⟩,
      finCyclicSucc_ne_self ht j ((hx h1).symm.trans (hy h2))]

/-- Every indexed even cycle is primitive. -/
theorem IsCycle.isPrimitive {W : G.EvenClosedWalk t} (hW : W.IsCycle) : W.IsPrimitive :=
  ⟨hW.2.1, hW.2.2.1⟩

/-- Every indexed even cycle is walk-splice indecomposable. -/
theorem IsCycle.isWalkSpliceIndecomposable {W : G.EvenClosedWalk t} (hW : W.IsCycle) :
    W.IsWalkSpliceIndecomposable := ⟨hW.isCircuit, hW.isPrimitive⟩

/-- For `t ≥ 1`, `W` is an indexed even cycle if and only if `W.toWalk ht` is a simple cycle. -/
theorem isCycle_iff_toWalk_isCycle (W : G.EvenClosedWalk t) (ht : 1 ≤ t) :
    W.IsCycle ↔ (W.toWalk ht).IsCycle := by
  have hdrop : (W.toWalk ht).support.dropLast =
      (List.finRange t).flatMap fun i : Fin t ↦ [W.x i, W.y i] := by
    rw [support_toWalk, List.dropLast_append_of_ne_nil (by simp)]; simp
  constructor
  · intro hW; refine ⟨(W.isCircuit_iff_toWalk_isCircuit ht).mp hW.isCircuit, ?_⟩
    rw [(W.toWalk ht).tail_support_perm_dropLast_support.nodup_iff, hdrop,
      nodup_flatMap_pair_finRange_iff]; exact hW.2
  · intro hC
    have hlen := hC.three_le_length; rw [length_toWalk] at hlen
    have hnd := hC.nodup_dropLast_support; rw [hdrop, nodup_flatMap_pair_finRange_iff] at hnd
    exact ⟨by omega, hnd⟩

/-- Every indexed even circuit of positive half-length `t ≥ 1` satisfies `t ≥ 2`. -/
theorem IsCircuit.two_le {W : G.EvenClosedWalk t} (hW : W.IsCircuit) (ht : 1 ≤ t) : 2 ≤ t := by
  have h4 := ((W.isCircuit_iff_toWalk_isEvenCircuit ht).mp hW).four_le_length
  rw [length_toWalk] at h4; omega

private lemma finite_range_fin {β : Type*} (f : Fin t → β) : (Set.range f).Finite := by
  rw [← Set.image_univ]; exact Set.finite_univ.image f

lemma finite_edgeSet (W : G.EvenClosedWalk t) : W.edgeSet.Finite :=
  (finite_range_fin W.oddEdge).union (finite_range_fin W.evenEdge)

/-- Every indexed even circuit `W` has `|E(W)| = 2 * t` edges. -/
theorem IsCircuit.ncard_edgeSet {W : G.EvenClosedWalk t} (hW : W.IsCircuit) :
    W.edgeSet.ncard = 2 * t := by
  rcases hW with ⟨hodd, heven, hdisj⟩
  rw [edgeSet, Set.ncard_union_eq hdisj (finite_range_fin _) (finite_range_fin _), oddEdges,
    evenEdges, Set.ncard_range_of_injective hodd, Set.ncard_range_of_injective heven,
    Nat.card_eq_fintype_card, Fintype.card_fin]; omega

private lemma inj_comp_iff {α β γ : Type*} {e : α → β} (he : Function.Bijective e) (f : β → γ) :
    Function.Injective (f ∘ e) ↔ Function.Injective f :=
  ⟨fun h x y hxy ↦ by
    obtain ⟨a, rfl⟩ := he.2 x; obtain ⟨b, rfl⟩ := he.2 y; exact congrArg e (h hxy),
   fun h ↦ h.comp he.1⟩

lemma isCircuit_swap (W : G.EvenClosedWalk t) : W.swap.IsCircuit ↔ W.IsCircuit := by
  rw [isCircuit_iff, isCircuit_iff, oddEdges_swap, evenEdges_swap, disjoint_comm]
  change Function.Injective W.evenEdge ∧ Function.Injective (W.oddEdge ∘ finCyclicSucc) ∧ _ ↔ _
  rw [inj_comp_iff (finCyclicSucc_bijective t)]; tauto

lemma isEdgeSetIndecomposable_swap (W : G.EvenClosedWalk t) :
    W.swap.IsEdgeSetIndecomposable ↔ W.IsEdgeSetIndecomposable := by
  rw [IsEdgeSetIndecomposable, IsEdgeSetIndecomposable, isCircuit_swap, edgeSet_swap]

lemma isCircuit_rotate (W : G.EvenClosedWalk t) (k : ℕ) :
    (W.rotate k).IsCircuit ↔ W.IsCircuit := by
  rw [isCircuit_iff, isCircuit_iff, funext (W.evenEdge_rotate k), oddEdges_rotate, evenEdges_rotate]
  change Function.Injective (W.oddEdge ∘ _) ∧ Function.Injective (W.evenEdge ∘ _) ∧ _ ↔ _
  rw [inj_comp_iff (finRotateIdx_bijective t k), inj_comp_iff (finRotateIdx_bijective t k)]

lemma isEdgeSetIndecomposable_rotate (W : G.EvenClosedWalk t) (k : ℕ) :
    (W.rotate k).IsEdgeSetIndecomposable ↔ W.IsEdgeSetIndecomposable := by
  rw [IsEdgeSetIndecomposable, IsEdgeSetIndecomposable, isCircuit_rotate, edgeSet_rotate]

end PredicatesAndCharacterizations

/-! ### Edge-set and walk-splice indecomposability -/

section Indecomposability

variable {V : Type*} {G : SimpleGraph V} {t : ℕ}

/-- Every indexed even circuit of half-length `t ≤ 3` is edge-set indecomposable. -/
theorem IsCircuit.isEdgeSetIndecomposable_of_le_three {W : G.EvenClosedWalk t}
    (hW : W.IsCircuit) (ht : t ≤ 3) : W.IsEdgeSetIndecomposable := by
  refine ⟨hW, fun ⟨t₁, t₂, ht₁, ht₂, W₁, W₂, hC₁, hC₂, hdisj, hunion⟩ ↦ ?_⟩
  have h1 := hC₁.two_le ht₁; have h2 := hC₂.two_le ht₂; have hcard := hW.ncard_edgeSet
  rw [hunion, Set.ncard_union_eq hdisj W₁.finite_edgeSet W₂.finite_edgeSet,
    hC₁.ncard_edgeSet, hC₂.ncard_edgeSet] at hcard; omega

private lemma IsCircuit.exists_ne_edge_mem_of_mem {C : G.EvenClosedWalk t} (hC : C.IsCircuit)
    {e : Sym2 V} (he : e ∈ C.edgeSet) {v : V} (hv : v ∈ e) :
    ∃ e' ∈ C.edgeSet, e' ≠ e ∧ v ∈ e' := by
  rcases hC with ⟨_, _, hdisj⟩
  rcases he with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact ⟨C.evenEdge (finCyclicPred j), C.evenEdge_mem_edgeSet _,
      fun h ↦ Set.disjoint_left.mp hdisj ⟨j, rfl⟩ ⟨finCyclicPred j, h⟩, by simp [evenEdge]⟩
  · exact ⟨C.evenEdge j, C.evenEdge_mem_edgeSet _,
      fun h ↦ Set.disjoint_left.mp hdisj ⟨j, rfl⟩ ⟨j, h⟩, by simp [evenEdge]⟩
  · exact ⟨C.oddEdge j, C.oddEdge_mem_edgeSet _,
      fun h ↦ Set.disjoint_left.mp hdisj ⟨j, h⟩ ⟨j, rfl⟩, by simp [oddEdge]⟩
  · exact ⟨C.oddEdge (finCyclicSucc j), C.oddEdge_mem_edgeSet _,
      fun h ↦ Set.disjoint_left.mp hdisj ⟨finCyclicSucc j, h⟩ ⟨j, rfl⟩, by simp [oddEdge]⟩

/-- Every indexed even cycle is edge-set indecomposable. -/
theorem IsCycle.isEdgeSetIndecomposable {W : G.EvenClosedWalk t} (hW : W.IsCycle) :
    W.IsEdgeSetIndecomposable := by
  refine ⟨hW.isCircuit, ?_⟩; rcases hW with ⟨ht, hx, hy, hdisjV⟩
  rintro ⟨t₁, t₂, ht₁, ht₂, W₁, W₂, hC₁, hC₂, hdisjE, hunion⟩
  have hsub₁ : W₁.edgeSet ⊆ W.edgeSet := hunion ▸ Set.subset_union_left
  have hsub₂ : W₂.edgeSet ⊆ W.edgeSet := hunion ▸ Set.subset_union_right
  have hy_u : ∀ (i : Fin t) {e}, e ∈ W.edgeSet → W.y i ∈ e →
      e = W.oddEdge i ∨ e = W.evenEdge i := by
    rintro i _ (⟨j, rfl⟩ | ⟨j, rfl⟩) hmem <;> rcases Sym2.mem_iff.mp hmem with h | h
    exacts [False.elim (Set.disjoint_left.mp hdisjV ⟨j, h.symm⟩ ⟨i, rfl⟩),
      Or.inl (congrArg W.oddEdge (hy h.symm)), Or.inr (congrArg W.evenEdge (hy h.symm)),
      False.elim (Set.disjoint_left.mp hdisjV ⟨finCyclicSucc j, h.symm⟩ ⟨i, rfl⟩)]
  have hx_u : ∀ (i : Fin t) {e}, e ∈ W.edgeSet → W.x (finCyclicSucc i) ∈ e →
      e = W.evenEdge i ∨ e = W.oddEdge (finCyclicSucc i) := by
    rintro i _ (⟨j, rfl⟩ | ⟨j, rfl⟩) hmem <;> rcases Sym2.mem_iff.mp hmem with h | h
    exacts [Or.inr (congrArg W.oddEdge (hx h.symm)),
      False.elim (Set.disjoint_left.mp hdisjV ⟨finCyclicSucc i, rfl⟩ ⟨j, h.symm⟩),
      False.elim (Set.disjoint_left.mp hdisjV ⟨finCyclicSucc i, rfl⟩ ⟨j, h.symm⟩),
      Or.inl (congrArg W.evenEdge (finCyclicSucc_injective t (hx h.symm)))]
  have hstep_oe : ∀ i : Fin t, W.oddEdge i ∈ W₁.edgeSet → W.evenEdge i ∈ W₁.edgeSet := fun i hi ↦ by
    obtain ⟨e', he', hne, hm⟩ := hC₁.exists_ne_edge_mem_of_mem hi (v := W.y i) (by simp [oddEdge])
    rcases hy_u i (hsub₁ he') hm with rfl | rfl; exacts [absurd rfl hne, he']
  have hstep_eo : ∀ i : Fin t, W.evenEdge i ∈ W₁.edgeSet →
      W.oddEdge (finCyclicSucc i) ∈ W₁.edgeSet := fun i hi ↦ by
    obtain ⟨e', he', hne, hm⟩ :=
      hC₁.exists_ne_edge_mem_of_mem hi (v := W.x (finCyclicSucc i)) (by simp [evenEdge])
    rcases hx_u i (hsub₁ he') hm with rfl | rfl; exacts [absurd rfl hne, he']
  have hiter : ∀ (i : Fin t) (n : ℕ), W.oddEdge i ∈ W₁.edgeSet →
      W.oddEdge ⟨(i.val + n) % t, Nat.mod_lt _ i.pos⟩ ∈ W₁.edgeSet := by
    intro i n hi; induction n with
    | zero => simpa [Nat.mod_eq_of_lt i.isLt] using hi
    | succ n ih =>
      have h1 := hstep_eo _ (hstep_oe _ ih)
      rwa [show finCyclicSucc ⟨(i.val + n) % t, Nat.mod_lt _ i.pos⟩ =
        ⟨(i.val + (n + 1)) % t, Nat.mod_lt _ i.pos⟩ by
        ext; simp only [val_finCyclicSucc, Nat.mod_add_mod, Nat.add_assoc]] at h1
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin t, W.oddEdge i₀ ∈ W₁.edgeSet := by
    rcases hsub₁ (W₁.oddEdge_mem_edgeSet ⟨0, by omega⟩) with ⟨i, hi⟩ | ⟨i, hi⟩
    exacts [⟨i, hi ▸ W₁.oddEdge_mem_edgeSet ⟨0, by omega⟩⟩,
      ⟨finCyclicSucc i, hstep_eo i (hi ▸ W₁.oddEdge_mem_edgeSet ⟨0, by omega⟩)⟩]
  have hall_odd : ∀ j : Fin t, W.oddEdge j ∈ W₁.edgeSet := fun j ↦ by
    have h := hiter i₀ (j.val + t - i₀.val) hi₀
    rwa [show (⟨(i₀.val + (j.val + t - i₀.val)) % t, Nat.mod_lt _ i₀.pos⟩ : Fin t) = j by
      ext; dsimp; rw [show i₀.val + (j.val + t - i₀.val) = j.val + t by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]] at h
  have hall : W.edgeSet ⊆ W₁.edgeSet := by
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩); exacts [hall_odd j, hstep_oe j (hall_odd j)]
  exact Set.disjoint_left.mp hdisjE (hall (hsub₂ (W₂.oddEdge_mem_edgeSet ⟨0, by omega⟩)))
    (W₂.oddEdge_mem_edgeSet ⟨0, by omega⟩)

/-- If an indexed even circuit `W` repeats an even-position vertex `W.x i = W.x j` (`i ≠ j`), then
`W` splits into two nonempty edge-disjoint indexed even circuits whose half-lengths sum to `t`. -/
theorem IsCircuit.exists_edgeDisjoint_split_of_x_eq {W : G.EvenClosedWalk t}
    (hW : W.IsCircuit) {i j : Fin t} (hij : i ≠ j) (hx : W.x i = W.x j) :
    ∃ (t₁ t₂ : ℕ) (_ : 1 ≤ t₁) (_ : 1 ≤ t₂)
      (W₁ : G.EvenClosedWalk t₁) (W₂ : G.EvenClosedWalk t₂),
      t₁ + t₂ = t ∧ W₁.IsCircuit ∧ W₂.IsCircuit ∧ Disjoint W₁.edgeSet W₂.edgeSet ∧
      W.edgeSet = W₁.edgeSet ∪ W₂.edgeSet := by
  let W' := W.rotate i.val; have hW' : W'.IsCircuit := (W.isCircuit_rotate i.val).mpr hW
  let t₁ := (j.val + t - i.val) % t; have ht₁_lt : t₁ < t := Nat.mod_lt _ i.pos
  have ht₁_pos : 1 ≤ t₁ := by
    by_contra h; have hz : t₁ = 0 := by omega
    have hi := i.isLt; have hj := j.isLt
    rcases Nat.lt_or_ge j.val i.val with hlt | hge
    · have := Nat.mod_eq_of_lt (a := j.val + t - i.val) (b := t) (by omega); omega
    · have : t₁ = j.val - i.val := by
        dsimp [t₁]; rw [show j.val + t - i.val = (j.val - i.val) + t by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      exact hij (Fin.ext (by omega))
  let t₂ := t - t₁
  have hjoin : W'.x ⟨0, by omega⟩ = W'.x ⟨t₁, ht₁_lt⟩ := by
    simp only [W', rotate_x, zero_add]
    rw [show (⟨i.val % t, Nat.mod_lt _ i.pos⟩ : Fin t) = i from Fin.ext (Nat.mod_eq_of_lt i.isLt),
      show (⟨(t₁ + i.val) % t, Nat.mod_lt _ i.pos⟩ : Fin t) = j by
        ext; dsimp [t₁]; rw [Nat.mod_add_mod, show j.val + t - i.val + i.val = j.val + t by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt], hx]
  let f₁ : Fin t₁ → Fin t := fun a ↦ ⟨a.val, by omega⟩
  let f₂ : Fin t₂ → Fin t := fun b ↦ ⟨t₁ + b.val, by omega⟩
  have hf₁_inj : Function.Injective f₁ := fun _ _ h ↦
    Fin.ext (by simpa [f₁] using Fin.val_eq_of_eq h)
  have hf₂_inj : Function.Injective f₂ := fun _ _ h ↦ by
    have := Fin.val_eq_of_eq h; dsimp [f₂] at this; exact Fin.ext (by omega)
  have hf₁_x : ∀ a : Fin t₁, W'.x (f₁ (finCyclicSucc a)) = W'.x (finCyclicSucc (f₁ a)) := fun a ↦ by
    rcases Nat.lt_or_ge (a.val + 1) t₁ with hlt | hge
    · congr 1; ext; simp [f₁, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : a.val + 1 < t)]
    · rw [show f₁ (finCyclicSucc a) = ⟨0, by omega⟩ by ext; simp [f₁, show a.val + 1 = t₁ by omega],
        show finCyclicSucc (f₁ a) = ⟨t₁, ht₁_lt⟩ by
          ext; simp [f₁, show a.val + 1 = t₁ by omega, Nat.mod_eq_of_lt ht₁_lt], hjoin]
  have hf₂_x : ∀ b : Fin t₂, W'.x (f₂ (finCyclicSucc b)) = W'.x (finCyclicSucc (f₂ b)) := fun b ↦ by
    rcases Nat.lt_or_ge (b.val + 1) t₂ with hlt | hge
    · congr 1; ext; simp [f₂, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (by omega : t₁ + b.val + 1 < t),
        show t₁ + (b.val + 1) = t₁ + b.val + 1 by omega]
    · rw [show f₂ (finCyclicSucc b) = ⟨t₁, ht₁_lt⟩ by ext; simp [f₂, show b.val + 1 = t₂ by omega],
        show finCyclicSucc (f₂ b) = ⟨0, by omega⟩ by
          ext; simp [f₂, show t₁ + b.val + 1 = t by omega], hjoin]
  let W₁ : G.EvenClosedWalk t₁ := ⟨W'.x ∘ f₁, W'.y ∘ f₁, fun a ↦ W'.adj_odd (f₁ a),
    fun a ↦ by dsimp only [Function.comp_apply]; rw [hf₁_x]; exact W'.adj_even (f₁ a)⟩
  let W₂ : G.EvenClosedWalk t₂ := ⟨W'.x ∘ f₂, W'.y ∘ f₂, fun b ↦ W'.adj_odd (f₂ b),
    fun b ↦ by dsimp only [Function.comp_apply]; rw [hf₂_x]; exact W'.adj_even (f₂ b)⟩
  have h1e : ∀ a, W₁.evenEdge a = W'.evenEdge (f₁ a) := fun a ↦ by simp [evenEdge, W₁, hf₁_x]
  have h2e : ∀ b, W₂.evenEdge b = W'.evenEdge (f₂ b) := fun b ↦ by simp [evenEdge, W₂, hf₂_x]
  rcases hW' with ⟨ho', he', hd'⟩
  refine ⟨t₁, t₂, ht₁_pos, by omega, W₁, W₂, by omega, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ _ h ↦ hf₁_inj (ho' h), fun _ _ h ↦ hf₁_inj (he' (by rwa [← h1e, ← h1e])),
      Set.disjoint_left.mpr fun _ ⟨a, ha⟩ ⟨b, hb⟩ ↦
        Set.disjoint_left.mp hd' ⟨f₁ a, ha⟩ ⟨f₁ b, (h1e b).symm.trans hb⟩⟩
  · exact ⟨fun _ _ h ↦ hf₂_inj (ho' h), fun _ _ h ↦ hf₂_inj (he' (by rwa [← h2e, ← h2e])),
      Set.disjoint_left.mpr fun _ ⟨a, ha⟩ ⟨b, hb⟩ ↦
        Set.disjoint_left.mp hd' ⟨f₂ a, ha⟩ ⟨f₂ b, (h2e b).symm.trans hb⟩⟩
  · rw [Set.disjoint_left]; rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) (⟨b, hb⟩ | ⟨b, hb⟩)
    · have := Fin.val_eq_of_eq (ho' hb); dsimp [f₁, f₂] at this; omega
    · exact Set.disjoint_left.mp hd' ⟨f₁ a, rfl⟩ ⟨f₂ b, (h2e b).symm.trans hb⟩
    · exact Set.disjoint_left.mp hd' ⟨f₂ b, hb⟩ ⟨f₁ a, (h1e a).symm⟩
    · have := Fin.val_eq_of_eq (he' ((h2e b).symm.trans (hb.trans (h1e a))))
      dsimp [f₁, f₂] at this; omega
  · rw [← W.edgeSet_rotate i.val]; ext e; constructor
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> rcases Nat.lt_or_ge k.val t₁ with hlt | hge
      · exact Or.inl (Or.inl ⟨⟨k.val, hlt⟩, rfl⟩)
      · exact Or.inr (Or.inl ⟨⟨k.val - t₁, by omega⟩,
          congrArg W'.oddEdge (Fin.ext (by dsimp [f₂]; omega))⟩)
      · exact Or.inl (Or.inr ⟨⟨k.val, hlt⟩, h1e ⟨k.val, hlt⟩⟩)
      · exact Or.inr (Or.inr ⟨⟨k.val - t₁, by omega⟩, (h2e ⟨k.val - t₁, by omega⟩).trans
          (congrArg W'.evenEdge (Fin.ext (by dsimp [f₂]; omega)))⟩)
    · rintro ((⟨a, rfl⟩ | ⟨a, rfl⟩) | (⟨b, rfl⟩ | ⟨b, rfl⟩))
      exacts [Or.inl ⟨f₁ a, rfl⟩, Or.inr ⟨f₁ a, (h1e a).symm⟩,
        Or.inl ⟨f₂ b, rfl⟩, Or.inr ⟨f₂ b, (h2e b).symm⟩]

/-- Every edge-set indecomposable indexed even circuit is walk-splice indecomposable. -/
theorem IsEdgeSetIndecomposable.isWalkSpliceIndecomposable {W : G.EvenClosedWalk t}
    (hW : W.IsEdgeSetIndecomposable) : W.IsWalkSpliceIndecomposable := by
  refine ⟨hW.1, fun i j hx ↦ ?_, fun i j hy ↦ ?_⟩
  · by_contra hij
    obtain ⟨t₁, t₂, ht₁, ht₂, W₁, W₂, _, h1, h2, hd, hu⟩ :=
      hW.1.exists_edgeDisjoint_split_of_x_eq hij hx
    exact hW.2 ⟨t₁, t₂, ht₁, ht₂, W₁, W₂, h1, h2, hd, hu⟩
  · by_contra hij
    have hsw : W.swap.IsEdgeSetIndecomposable := (isEdgeSetIndecomposable_swap W).mpr hW
    obtain ⟨t₁, t₂, ht₁, ht₂, W₁, W₂, _, h1, h2, hd, hu⟩ :=
      hsw.1.exists_edgeDisjoint_split_of_x_eq hij hy
    exact hsw.2 ⟨t₁, t₂, ht₁, ht₂, W₁, W₂, h1, h2, hd, hu⟩

/-- Every edge-set indecomposable indexed even circuit is primitive. -/
theorem IsEdgeSetIndecomposable.isPrimitive {W : G.EvenClosedWalk t}
    (hW : W.IsEdgeSetIndecomposable) : W.IsPrimitive := hW.isWalkSpliceIndecomposable.2

end Indecomposability

end EvenClosedWalk

/-! ### Non-vacuity and strictness witnesses -/

section StrictnessWitnesses

private lemma fin_isCircuit_of_forall {n t : ℕ} (W : (⊤ : SimpleGraph (Fin n)).EvenClosedWalk t)
    (h1 : ∀ i j : Fin t, W.oddEdge i = W.oddEdge j → i = j)
    (h2 : ∀ i j : Fin t, W.evenEdge i = W.evenEdge j → i = j)
    (h3 : ∀ i j : Fin t, W.oddEdge i ≠ W.evenEdge j) : W.IsCircuit :=
  ⟨h1, h2, Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨j, hj⟩ ↦ h3 i j (hi.trans hj.symm)⟩

private lemma fin_isCycle_of_forall {n t : ℕ} (W : (⊤ : SimpleGraph (Fin n)).EvenClosedWalk t)
    (ht : 2 ≤ t) (h1 : ∀ i j : Fin t, W.x i = W.x j → i = j)
    (h2 : ∀ i j : Fin t, W.y i = W.y j → i = j)
    (h3 : ∀ i j : Fin t, W.x i ≠ W.y j) : W.IsCycle :=
  ⟨ht, h1, h2, Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨j, hj⟩ ↦ h3 i j (hi.trans hj.symm)⟩

/-- The canonical $4$-cycle `0 - 1 - 2 - 3 - 0` in `K₄` as an indexed even closed walk. -/
def fourCycleEvenClosedWalk : (⊤ : SimpleGraph (Fin 4)).EvenClosedWalk 2 :=
  ⟨fun i ↦ if i.val = 0 then 0 else 2, fun i ↦ if i.val = 0 then 1 else 3, by decide, by decide⟩

/-- `fourCycleEvenClosedWalk` is an even cycle (hence edge-set and walk-splice indecomposable). -/
theorem fourCycleEvenClosedWalk_isCycle : fourCycleEvenClosedWalk.IsCycle :=
  fin_isCycle_of_forall _ (by omega) (by decide) (by decide) (by decide)

/-- For `t ≥ 1`, the edgeless graph `⊥` on any vertex type admits no indexed even closed walk. -/
theorem not_exists_evenClosedWalk_bot {V : Type*} {t : ℕ} (ht : 1 ≤ t) :
    ¬ Nonempty ((⊥ : SimpleGraph V).EvenClosedWalk t) := by
  rintro ⟨W⟩; exact W.adj_odd ⟨0, by omega⟩

/-- A figure-eight $6$-circuit `0 - 1 - 2 - 0 - 3 - 4 - 0` in `K₅` that is edge-set indecomposable
yet not a simple cycle. -/
def bowtieSixEvenCircuit : (⊤ : SimpleGraph (Fin 5)).EvenClosedWalk 3 :=
  ⟨fun i ↦ match i.val with | 0 => 0 | 1 => 2 | _ => 3,
   fun i ↦ match i.val with | 0 => 1 | 1 => 0 | _ => 4, by decide, by decide⟩

/-- `bowtieSixEvenCircuit` is edge-set indecomposable and not an even cycle. -/
theorem bowtieSixEvenCircuit_isEdgeSetIndecomposable_and_not_isCycle :
    bowtieSixEvenCircuit.IsEdgeSetIndecomposable ∧ ¬ bowtieSixEvenCircuit.IsCycle := by
  have hC := fin_isCircuit_of_forall bowtieSixEvenCircuit (by decide) (by decide) (by decide)
  exact ⟨hC.isEdgeSetIndecomposable_of_le_three (by omega),
    fun hcyc ↦ Set.disjoint_left.mp hcyc.2.2.2 ⟨0, rfl⟩ ⟨1, rfl⟩⟩

/-- The $8$-circuit `0 - 1 - 2 - 0 - 3 - 2 - 4 - 5 - 0` in `K₆` separating walk-splice
indecomposability from edge-set indecomposability. -/
def eightCircuitK6 : (⊤ : SimpleGraph (Fin 6)).EvenClosedWalk 4 :=
  ⟨fun i ↦ match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 4,
   fun i ↦ match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 5, by decide, by decide⟩

/-- `eightCircuitK6` is walk-splice indecomposable (both an even circuit and primitive). -/
theorem eightCircuitK6_isWalkSpliceIndecomposable : eightCircuitK6.IsWalkSpliceIndecomposable :=
  ⟨fin_isCircuit_of_forall _ (by decide) (by decide) (by decide), by decide, by decide⟩

/-- `eightCircuitK6` is not edge-set indecomposable: its edge set partitions into two edge-disjoint
$4$-cycles `(0, 1, 2, 3)` and `(0, 2, 4, 5)` in `K₆`. -/
theorem not_eightCircuitK6_isEdgeSetIndecomposable : ¬ eightCircuitK6.IsEdgeSetIndecomposable := by
  let W₁ : (⊤ : SimpleGraph (Fin 6)).EvenClosedWalk 2 :=
    ⟨fun i ↦ if i.val = 0 then 0 else 2, fun i ↦ if i.val = 0 then 1 else 3, by decide, by decide⟩
  let W₂ : (⊤ : SimpleGraph (Fin 6)).EvenClosedWalk 2 :=
    ⟨fun i ↦ if i.val = 0 then 0 else 4, fun i ↦ if i.val = 0 then 2 else 5, by decide, by decide⟩
  have h1 := (fin_isCycle_of_forall W₁ (by omega) (by decide) (by decide) (by decide)).isCircuit
  have h2 := (fin_isCycle_of_forall W₂ (by omega) (by decide) (by decide) (by decide)).isCircuit
  have hdisj : Disjoint W₁.edgeSet W₂.edgeSet := by
    have h : ∀ (i j : Fin 2), W₁.oddEdge i ≠ W₂.oddEdge j ∧ W₁.oddEdge i ≠ W₂.evenEdge j ∧
        W₁.evenEdge i ≠ W₂.oddEdge j ∧ W₁.evenEdge i ≠ W₂.evenEdge j := by decide
    rw [Set.disjoint_left]; rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) (⟨j, hj⟩ | ⟨j, hj⟩)
    exacts [(h i j).1 hj.symm, (h i j).2.1 hj.symm, (h i j).2.2.1 hj.symm, (h i j).2.2.2 hj.symm]
  have hunion : eightCircuitK6.edgeSet = W₁.edgeSet ∪ W₂.edgeSet := by
    have hmem : ∀ e : Sym2 (Fin 6),
        ((∃ i, eightCircuitK6.oddEdge i = e) ∨ (∃ i, eightCircuitK6.evenEdge i = e)) ↔
        (((∃ i, W₁.oddEdge i = e) ∨ (∃ i, W₁.evenEdge i = e)) ∨
          ((∃ i, W₂.oddEdge i = e) ∨ (∃ i, W₂.evenEdge i = e))) := by decide
    ext e; exact hmem e
  exact fun h ↦ h.2 ⟨2, 2, by omega, by omega, W₁, W₂, h1, h2, hdisj, hunion⟩

/-- A non-primitive $8$-circuit `0 - 1 - 2 - 3 - 0 - 2 - 4 - 5 - 0` in `K₆` repeating vertex `0`
with even parity (`x 0 = x 2 = 0`). -/
def nonPrimitiveEightCircuitK6 : (⊤ : SimpleGraph (Fin 6)).EvenClosedWalk 4 :=
  ⟨fun i ↦ match i.val with | 0 => 0 | 1 => 2 | 2 => 0 | _ => 4,
   fun i ↦ match i.val with | 0 => 1 | 1 => 3 | 2 => 2 | _ => 5, by decide, by decide⟩

/-- `nonPrimitiveEightCircuitK6` is an even circuit that is not primitive. -/
theorem nonPrimitiveEightCircuitK6_isCircuit_and_not_isPrimitive :
    nonPrimitiveEightCircuitK6.IsCircuit ∧ ¬ nonPrimitiveEightCircuitK6.IsPrimitive :=
  ⟨fin_isCircuit_of_forall _ (by decide) (by decide) (by decide),
    fun h ↦ absurd (h.1 (a₁ := 0) (a₂ := 2) rfl) (by decide)⟩

end StrictnessWitnesses

end SimpleGraph
