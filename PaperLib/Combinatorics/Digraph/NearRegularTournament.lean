module

public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Near-Regular Tournaments and Incident Edge Partitions

This module develops the theory of near-regular tournaments (`Digraph.IsNearRegularTournament`) on
finite vertex types and the incident edge partition of the complete simple graph
`⊤ : SimpleGraph V` induced by outgoing arcs of a tournament, building on
`PaperLib.Combinatorics.Digraph.Tournament`:

1. **Near-regular tournaments and degree balance**:
   `Digraph.IsNearRegularTournament` requiring `D.IsTournament` together with the outdegree bounds
   `(Fintype.card V - 1) / 2 ≤ D.outDegree v ≤ Fintype.card V / 2` for every vertex `v : V`;
   automatic indegree balance (`IsNearRegularTournament.inDegree_ge`,
   `IsNearRegularTournament.inDegree_le`) via `d⁺(v) + d⁻(v) = |V| - 1`; exact regularity
   `d⁺(v) = d⁻(v) = |V| / 2` in odd orders (`IsNearRegularTournament.outDegree_eq_of_odd`,
   `IsNearRegularTournament.inDegree_eq_of_odd`); closure under `Digraph.reverse`; and invariance
   under digraph isomorphism (`Digraph.Iso.isNearRegularTournament_iff`).
2. **Canonical construction and universal finite existence**:
   explicit construction `Digraph.nearRegularTournament n` on `Fin n` for every `n : ℕ` (using the
   circulant step tournament for odd `n = 2m + 1`, the empty digraph `⊥` for `n = 0`, and an apex
   extension of the `(n - 1)`-vertex odd circulant tournament for positive even `n = 2k + 2`),
   proof that `nearRegularTournament n` is always a near-regular tournament
   (`Digraph.isNearRegularTournament_nearRegularTournament`), and universal existence on every
   finite vertex type (`Digraph.exists_isNearRegularTournament`).
3. **Incident edge partition of `⊤ : SimpleGraph V`**:
   the outgoing edge finset `Digraph.outEdgeFinset D v` in `Finset (Sym2 V)`, membership and
   incidence characterizations (`Digraph.mem_outEdgeFinset_iff`,
   `Digraph.mem_outEdgeFinset_incident`), cardinality equality
   `#(D.outEdgeFinset v) = D.outDegree v` for loopless digraphs (`Digraph.card_outEdgeFinset`),
   pairwise disjointness across vertices for oriented digraphs
   (`Digraph.pairwiseDisjoint_outEdgeFinset`), exact partition
   `Finset.univ.biUnion D.outEdgeFinset = (⊤ : SimpleGraph V).edgeFinset` for tournaments
   (`Digraph.biUnion_outEdgeFinset_eq_edgeFinset_top`), and the binomial edge-sum identity
   `∑ v, #(D.outEdgeFinset v) = (Fintype.card V).choose 2` (`Digraph.sum_card_outEdgeFinset`).
4. **Nontrivial positive and negative witnesses on `Fin 3` and `Fin 4`**:
   `Digraph.cycTournamentFinThree` is near-regular
   (`isNearRegularTournament_cycTournamentFinThree`), near-regular tournaments exist on `Fin 4`
   (`exists_fin_four_isNearRegularTournament`), and the transitive linear-order tournament on
   `Fin 3` is not near-regular (`not_isNearRegularTournament_ofLinearOrder_fin_three`).

### Boundary regimes
On an empty vertex type (`Fintype.card V = 0`), `(0 - 1) / 2 = 0` and `0 / 2 = 0` in `ℕ`, so the
unique tournament `⊥ : Digraph V` is near-regular vacuously (`nearRegularTournament 0 = ⊥`). For
odd `Fintype.card V = 2m + 1`, `(2m + 1 - 1) / 2 = m = (2m + 1) / 2`, so near-regular tournaments
are strictly regular with `d⁺(v) = d⁻(v) = m` at every vertex. For even `Fintype.card V = 2k + 2`,
the bounds `k ≤ d⁺(v) ≤ k + 1` permit outdegrees `k` and `k + 1` simultaneously.

## Main declarations

- `Digraph.IsNearRegularTournament`, `Digraph.IsNearRegularTournament.isTournament`,
  `Digraph.IsNearRegularTournament.outDegree_ge`, `Digraph.IsNearRegularTournament.outDegree_le`,
  `Digraph.IsNearRegularTournament.inDegree_ge`, `Digraph.IsNearRegularTournament.inDegree_le`,
  `Digraph.IsNearRegularTournament.outDegree_eq_of_odd`,
  `Digraph.IsNearRegularTournament.inDegree_eq_of_odd`,
  `Digraph.IsNearRegularTournament.reverse`, `Digraph.Iso.isNearRegularTournament_iff`
- `Digraph.nearRegularTournament`, `Digraph.isNearRegularTournament_nearRegularTournament`,
  `Digraph.exists_isNearRegularTournament`
- `Digraph.outEdgeFinset`, `Digraph.mem_outEdgeFinset_iff`, `Digraph.card_outEdgeFinset`,
  `Digraph.outEdgeFinset_subset_edgeFinset_top`, `Digraph.mem_outEdgeFinset_incident`,
  `Digraph.pairwiseDisjoint_outEdgeFinset`, `Digraph.biUnion_outEdgeFinset_eq_edgeFinset_top`,
  `Digraph.sum_card_outEdgeFinset`
- `Digraph.isNearRegularTournament_cycTournamentFinThree`,
  `Digraph.exists_fin_four_isNearRegularTournament`,
  `Digraph.not_isNearRegularTournament_ofLinearOrder_fin_three`
-/

public section

namespace Digraph

open Finset Function

/-! ### 1. Near-Regular Tournaments and Degree Balance -/

section NearRegularDefinition
variable {V : Type*}

/-- A digraph `D` on a finite vertex type `V` is a near-regular tournament if `D` is a tournament
and every vertex `v` has outdegree satisfying `(Fintype.card V - 1) / 2 ≤ D.outDegree v` and
`D.outDegree v ≤ Fintype.card V / 2`. -/
def IsNearRegularTournament [Fintype V] (D : Digraph V) : Prop :=
  D.IsTournament ∧
    ∀ v : V, (Fintype.card V - 1) / 2 ≤ D.outDegree v ∧ D.outDegree v ≤ Fintype.card V / 2

/-- Definitional unfolding of `Digraph.IsNearRegularTournament`. -/
lemma isNearRegularTournament_def [Fintype V] (D : Digraph V) :
    D.IsNearRegularTournament =
      (D.IsTournament ∧
        ∀ v : V,
          (Fintype.card V - 1) / 2 ≤ D.outDegree v ∧ D.outDegree v ≤ Fintype.card V / 2) := by
  rfl

/-- Characterization of `Digraph.IsNearRegularTournament` by tournament structure and vertex
outdegree bounds. -/
theorem isNearRegularTournament_iff [Fintype V] {D : Digraph V} :
    D.IsNearRegularTournament ↔
      D.IsTournament ∧
        ∀ v : V, (Fintype.card V - 1) / 2 ≤ D.outDegree v ∧ D.outDegree v ≤ Fintype.card V / 2 :=
  .rfl

/-- Every near-regular tournament is a tournament. -/
theorem IsNearRegularTournament.isTournament [Fintype V] {D : Digraph V}
    (h : D.IsNearRegularTournament) : D.IsTournament := h.1

/-- Lower outdegree bound at every vertex of a near-regular tournament. -/
theorem IsNearRegularTournament.outDegree_ge [Fintype V] {D : Digraph V}
    (h : D.IsNearRegularTournament) (v : V) :
    (Fintype.card V - 1) / 2 ≤ D.outDegree v := (h.2 v).1

/-- Upper outdegree bound at every vertex of a near-regular tournament. -/
theorem IsNearRegularTournament.outDegree_le [Fintype V] {D : Digraph V}
    (h : D.IsNearRegularTournament) (v : V) :
    D.outDegree v ≤ Fintype.card V / 2 := (h.2 v).2

/-- Lower indegree bound at every vertex of a near-regular tournament. -/
theorem IsNearRegularTournament.inDegree_ge [Fintype V] {D : Digraph V}
    (h : D.IsNearRegularTournament) (v : V) :
    (Fintype.card V - 1) / 2 ≤ D.inDegree v := by
  have hsum := h.isTournament.outDegree_add_inDegree v
  have hge := h.outDegree_ge v
  have hle := h.outDegree_le v
  omega

/-- Upper indegree bound at every vertex of a near-regular tournament. -/
theorem IsNearRegularTournament.inDegree_le [Fintype V] {D : Digraph V}
    (h : D.IsNearRegularTournament) (v : V) :
    D.inDegree v ≤ Fintype.card V / 2 := by
  have hsum := h.isTournament.outDegree_add_inDegree v
  have hge := h.outDegree_ge v
  have hle := h.outDegree_le v
  omega

/-- In a near-regular tournament on an odd number of vertices, every vertex has outdegree equal to
`Fintype.card V / 2`. -/
theorem IsNearRegularTournament.outDegree_eq_of_odd [Fintype V] {D : Digraph V}
    (h : D.IsNearRegularTournament) (hodd : Fintype.card V % 2 = 1) (v : V) :
    D.outDegree v = Fintype.card V / 2 := by
  have hge := h.outDegree_ge v
  have hle := h.outDegree_le v
  omega

/-- In a near-regular tournament on an odd number of vertices, every vertex has indegree equal to
`Fintype.card V / 2`. -/
theorem IsNearRegularTournament.inDegree_eq_of_odd [Fintype V] {D : Digraph V}
    (h : D.IsNearRegularTournament) (hodd : Fintype.card V % 2 = 1) (v : V) :
    D.inDegree v = Fintype.card V / 2 := by
  have hge := h.inDegree_ge v
  have hle := h.inDegree_le v
  omega

/-- Reversing all arcs of a near-regular tournament yields a near-regular tournament. -/
theorem IsNearRegularTournament.reverse [Fintype V] {D : Digraph V}
    (h : D.IsNearRegularTournament) : D.reverse.IsNearRegularTournament := by
  refine ⟨isTournament_reverse_iff.mpr h.isTournament, fun v ↦ ?_⟩
  rw [outDegree_reverse]
  exact ⟨h.inDegree_ge v, h.inDegree_le v⟩

/-- Arc reversal preserves and reflects near-regularity of tournaments. -/
@[simp] theorem isNearRegularTournament_reverse_iff [Fintype V] {D : Digraph V} :
    D.reverse.IsNearRegularTournament ↔ D.IsNearRegularTournament :=
  ⟨fun h ↦ reverse_reverse D ▸ h.reverse, IsNearRegularTournament.reverse⟩

/-- Digraph isomorphisms preserve and reflect near-regular tournaments. -/
theorem Iso.isNearRegularTournament_iff {W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsNearRegularTournament ↔ E.IsNearRegularTournament := by
  have hcard : Fintype.card V = Fintype.card W :=
    Fintype.card_eq.mpr ⟨Equiv.ofBijective φ φ.bijective⟩
  refine and_congr φ.isTournament_iff ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w
    rw [← hcard, φ.outDegree_eq v]
    exact h v
  · rw [hcard, ← φ.outDegree_eq v]
    exact h (φ v)

end NearRegularDefinition

/-! ### 2. Canonical Construction and Universal Finite Existence -/

section CanonicalConstruction

/-- Opposite cyclic distances `(b + n - a) % n` and `(a + n - b) % n` between distinct residues
`a, b < n` sum to `n`. -/
private lemma mod_sub_add_symm {n a b : ℕ} (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    (b + n - a) % n + (a + n - b) % n = n := by
  have hlt_case {x y : ℕ} (hx : x < n) (hy : y < n) (hxy : x < y) :
      (y + n - x) % n + (x + n - y) % n = n := by
    have h1 : y + n - x = n + (y - x) := by omega
    have h2 : (y + n - x) % n = y - x := by
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have h3 : (x + n - y) % n = x + n - y := Nat.mod_eq_of_lt (by omega)
    omega
  rcases Nat.lt_or_gt_of_ne hne with hab | hba
  · exact hlt_case ha hb hab
  · rw [add_comm]
    exact hlt_case hb ha hba

/-- The cyclic forward distance `(b + n - a) % n` between distinct residues `a, b < n` is at
least `1`. -/
private lemma one_le_mod_sub_of_ne {n a b : ℕ} (ha : a < n) (hb : b < n) (hne : b ≠ a) :
    1 ≤ (b + n - a) % n := by
  by_cases hab : a ≤ b
  · have h1 : b + n - a = n + (b - a) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- In `Fin n`, for any `i < n` and `m < n`, there are exactly `m` elements `j ≠ i` with
`(j.val + n - i) % n ≤ m`. -/
private lemma card_filter_mod_sub_le {n i m : ℕ} (hi : i < n) (hm : m < n) :
    #{j : Fin n | j.val ≠ i ∧ (j.val + n - i) % n ≤ m} = m := by
  suffices h : #{j : Fin n | j.val ≠ i ∧ (j.val + n - i) % n ≤ m} =
      #(Finset.univ : Finset (Fin m)) by
    simpa using h
  refine Finset.card_bij
    (fun j (hj : j ∈ univ.filter fun j : Fin n ↦ j.val ≠ i ∧ (j.val + n - i) % n ≤ m) ↦
      ⟨(j.val + n - i) % n - 1, by
        have hmem := (mem_filter.mp hj).2
        have hpos := one_le_mod_sub_of_ne hi j.2 hmem.1
        omega⟩)
    (fun _ _ ↦ mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    (fun r _ ↦ ?_)
  · have h₁ := (mem_filter.mp hj₁).2
    have h₂ := (mem_filter.mp hj₂).2
    have hpos₁ := one_le_mod_sub_of_ne hi j₁.2 h₁.1
    have hpos₂ := one_le_mod_sub_of_ne hi j₂.2 h₂.1
    have hmod_eq : (j₁.val + n - i) % n = (j₂.val + n - i) % n := by
      have hv : (j₁.val + n - i) % n - 1 = (j₂.val + n - i) % n - 1 := Fin.mk.inj heq
      omega
    by_cases hij₁ : i ≤ j₁.val <;> by_cases hij₂ : i ≤ j₂.val
    · have heq₁ : (j₁.val + n - i) % n = j₁.val - i := by
        have h1 : j₁.val + n - i = n + (j₁.val - i) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have heq₂ : (j₂.val + n - i) % n = j₂.val - i := by
        have h2 : j₂.val + n - i = n + (j₂.val - i) := by omega
        rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      exact Fin.ext (by omega)
    · have heq₁ : (j₁.val + n - i) % n = j₁.val - i := by
        have h1 : j₁.val + n - i = n + (j₁.val - i) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have heq₂ : (j₂.val + n - i) % n = j₂.val + n - i := Nat.mod_eq_of_lt (by omega)
      omega
    · have heq₁ : (j₁.val + n - i) % n = j₁.val + n - i := Nat.mod_eq_of_lt (by omega)
      have heq₂ : (j₂.val + n - i) % n = j₂.val - i := by
        have h2 : j₂.val + n - i = n + (j₂.val - i) := by omega
        rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · have heq₁ : (j₁.val + n - i) % n = j₁.val + n - i := Nat.mod_eq_of_lt (by omega)
      have heq₂ : (j₂.val + n - i) % n = j₂.val + n - i := Nat.mod_eq_of_lt (by omega)
      exact Fin.ext (by omega)
  · set k : ℕ := r.val + 1
    have hk_le : k ≤ m := r.2
    have hk_lt : k < n := lt_of_le_of_lt hk_le hm
    refine ⟨⟨(i + k) % n, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
    · by_cases hik : i + k < n
      · have hjval : (i + k) % n = i + k := Nat.mod_eq_of_lt hik
        have hdiff : (i + k + n - i) % n = k := by
          have h1 : i + k + n - i = n + k := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hk_lt]
        simp only [mem_filter, mem_univ, true_and, hjval, hdiff]
        exact ⟨by omega, by omega⟩
      · have hjval : (i + k) % n = i + k - n := by
          have h1 : (i + k) % n = (n + (i + k - n)) % n := by congr 1; omega
          have hlt_sub : i + k - n < n := by dsimp only [k]; omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt_sub]
        have hdiff : (i + k - n + n - i) % n = k := by
          have h1 : i + k - n + n - i = k := by omega
          rw [h1, Nat.mod_eq_of_lt hk_lt]
        simp only [mem_filter, mem_univ, true_and, hjval, hdiff]
        exact ⟨by omega, by omega⟩
    · by_cases hik : i + k < n
      · have hjval : (i + k) % n = i + k := Nat.mod_eq_of_lt hik
        have hdiff : (i + k + n - i) % n = k := by
          have h1 : i + k + n - i = n + k := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hk_lt]
        ext; simp only [hjval, hdiff]; dsimp only [k]; omega
      · have hjval : (i + k) % n = i + k - n := by
          have h1 : (i + k) % n = (n + (i + k - n)) % n := by congr 1; omega
          have hlt_sub : i + k - n < n := by dsimp only [k]; omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt_sub]
        have hdiff : (i + k - n + n - i) % n = k := by
          have h1 : i + k - n + n - i = k := by omega
          rw [h1, Nat.mod_eq_of_lt hk_lt]
        ext; simp only [hjval, hdiff]; dsimp only [k]; omega

/-- Canonical near-regular tournament on `Fin n`:
- for odd `n = 2m + 1`, the circulant tournament with arcs `i → j` when
  `0 < (j - i) mod n ≤ m`;
- for `n = 0`, the empty digraph `⊥`;
- for positive even `n = 2k + 2`, the `(n - 1)`-vertex odd circulant tournament on
  `{0, ..., n - 2}` extended by vertex `n - 1` beating `{0, ..., k}` and losing to
  `{k + 1, ..., n - 2}`. -/
def nearRegularTournament (n : ℕ) : Digraph (Fin n) :=
  if n % 2 = 1 then
    ⟨fun i j ↦ i ≠ j ∧ (j.val + n - i.val) % n ≤ n / 2⟩
  else if n = 0 then
    ⊥
  else
    ⟨fun i j ↦
      if i.val < n - 1 then
        if j.val < n - 1 then
          i ≠ j ∧ (j.val + (n - 1) - i.val) % (n - 1) ≤ n / 2 - 1
        else
          n / 2 - 1 + 1 ≤ i.val
      else if j.val < n - 1 then
        j.val < n / 2 - 1 + 1
      else
        False⟩

/-- Definitional unfolding of `Digraph.nearRegularTournament`. -/
lemma nearRegularTournament_def (n : ℕ) :
    nearRegularTournament n =
      if n % 2 = 1 then
        ⟨fun i j ↦ i ≠ j ∧ (j.val + n - i.val) % n ≤ n / 2⟩
      else if n = 0 then
        ⊥
      else
        ⟨fun i j ↦
          if i.val < n - 1 then
            if j.val < n - 1 then
              i ≠ j ∧ (j.val + (n - 1) - i.val) % (n - 1) ≤ n / 2 - 1
            else
              n / 2 - 1 + 1 ≤ i.val
          else if j.val < n - 1 then
            j.val < n / 2 - 1 + 1
          else
            False⟩ := by
  rfl

/-- On zero vertices, `nearRegularTournament 0` is the empty digraph `⊥`. -/
@[simp] theorem nearRegularTournament_zero : nearRegularTournament 0 = ⊥ := by rfl

/-- Adjacency characterization of `nearRegularTournament n` when `n` is odd. -/
theorem nearRegularTournament_adj_of_odd {n : ℕ} (hn : n % 2 = 1) (i j : Fin n) :
    (nearRegularTournament n).Adj i j ↔ i ≠ j ∧ (j.val + n - i.val) % n ≤ n / 2 := by
  simp [nearRegularTournament, hn]

/-- Adjacency characterization of `nearRegularTournament n` when `n` is positive and even. -/
theorem nearRegularTournament_adj_of_even_pos {n : ℕ} (hn : n % 2 = 0) (hn0 : 0 < n)
    (i j : Fin n) :
    (nearRegularTournament n).Adj i j ↔
      if i.val < n - 1 then
        if j.val < n - 1 then
          i ≠ j ∧ (j.val + (n - 1) - i.val) % (n - 1) ≤ n / 2 - 1
        else
          n / 2 - 1 + 1 ≤ i.val
      else if j.val < n - 1 then
        j.val < n / 2 - 1 + 1
      else
        False := by
  have hodd : ¬ n % 2 = 1 := by omega
  have hne0 : n ≠ 0 := by omega
  simp [nearRegularTournament, hodd, hne0]

/-- For every `n : ℕ`, `nearRegularTournament n` is a near-regular tournament on `Fin n`. -/
theorem isNearRegularTournament_nearRegularTournament (n : ℕ) :
    (nearRegularTournament n).IsNearRegularTournament := by
  classical
  by_cases hodd : n % 2 = 1
  · set m : ℕ := n / 2
    have hn_eq : n = 2 * m + 1 := by omega
    rw [isNearRegularTournament_iff, isTournament_iff_isLoopless_and_forall_ne, Fintype.card_fin]
    refine ⟨⟨fun i hi ↦ ((nearRegularTournament_adj_of_odd hodd i i).mp hi).1 rfl, ?_⟩, ?_⟩
    · intro i j hne
      rw [nearRegularTournament_adj_of_odd hodd, nearRegularTournament_adj_of_odd hodd]
      have hsum := mod_sub_add_symm i.2 j.2 (Fin.val_ne_of_ne hne)
      refine ⟨fun ⟨_, hij⟩ ⟨_, hji⟩ ↦ by omega, fun hnot ↦ ⟨hne, ?_⟩⟩
      have hgt : ¬ (i.val + n - j.val) % n ≤ m := fun hle ↦ hnot ⟨hne.symm, hle⟩
      omega
    · intro i
      have hout : (nearRegularTournament n).outDegree i = m := by
        rw [outDegree_eq_card_filter]
        have hfilter : (univ.filter fun j : Fin n ↦ (nearRegularTournament n).Adj i j) =
            univ.filter fun j : Fin n ↦ j.val ≠ i.val ∧ (j.val + n - i.val) % n ≤ m := by
          ext j
          simp only [mem_filter, mem_univ, true_and, nearRegularTournament_adj_of_odd hodd]
          exact ⟨fun ⟨hne, hle⟩ ↦ ⟨Fin.val_ne_of_ne hne.symm, hle⟩,
            fun ⟨hne, hle⟩ ↦ ⟨fun heq ↦ hne (congrArg Fin.val heq.symm), hle⟩⟩
        rw [hfilter]
        exact card_filter_mod_sub_le i.2 (by omega)
      omega
  · have heven : n % 2 = 0 := by omega
    by_cases hn0 : n = 0
    · subst hn0
      rw [nearRegularTournament_zero, isNearRegularTournament_iff,
        isTournament_iff_isLoopless_and_forall_ne]
      exact ⟨⟨isLoopless_bot, fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i⟩
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      let k : ℕ := n / 2 - 1
      have hn_eq : n = 2 * k + 2 := by omega
      have hn'_eq : n - 1 = 2 * k + 1 := by omega
      rw [isNearRegularTournament_iff, isTournament_iff_isLoopless_and_forall_ne,
        Fintype.card_fin]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i hi
        rw [nearRegularTournament_adj_of_even_pos heven hnpos] at hi
        split_ifs at hi with hi_lt
        exact hi.1 rfl
      · intro i j hne
        rw [nearRegularTournament_adj_of_even_pos heven hnpos,
          nearRegularTournament_adj_of_even_pos heven hnpos]
        by_cases hi_lt : i.val < n - 1 <;> by_cases hj_lt : j.val < n - 1
        · simp only [hi_lt, hj_lt, ↓reduceIte]
          have hsum := mod_sub_add_symm hi_lt hj_lt (Fin.val_ne_of_ne hne)
          refine ⟨fun ⟨_, hij⟩ ⟨_, hji⟩ ↦ by omega, fun hnot ↦ ⟨hne, ?_⟩⟩
          have hgt : ¬ (i.val + (n - 1) - j.val) % (n - 1) ≤ k := fun hle ↦ hnot ⟨hne.symm, hle⟩
          omega
        · simp only [hi_lt, hj_lt, ↓reduceIte]
          omega
        · simp only [hi_lt, hj_lt, ↓reduceIte]
          omega
        · have hij_eq : i = j := Fin.ext (by omega)
          exact (hne hij_eq).elim
      · intro i
        by_cases hi_lt : i.val < n - 1
        · have hout_split : (nearRegularTournament n).outDegree i =
              #{j : Fin n | (nearRegularTournament n).Adj i j ∧ j.val < n - 1} +
                #{j : Fin n | (nearRegularTournament n).Adj i j ∧ ¬ j.val < n - 1} := by
            rw [outDegree_eq_card_filter,
              ← Finset.card_filter_add_card_filter_not (fun j : Fin n ↦ j.val < n - 1)]
            simp [Finset.filter_filter]
          have hcard₁ : #{j : Fin n | (nearRegularTournament n).Adj i j ∧ j.val < n - 1} = k := by
            rw [← card_filter_mod_sub_le (n := n - 1) (i := i.val) (m := k) hi_lt (by omega)]
            refine Finset.card_bij
              (fun j hj ↦ ⟨j.val, (mem_filter.mp hj).2.2⟩)
              (fun j hj ↦ by
                rcases (mem_filter.mp hj).2 with ⟨hadj, hj_lt⟩
                rw [nearRegularTournament_adj_of_even_pos heven hnpos] at hadj
                simp only [hi_lt, hj_lt, ↓reduceIte] at hadj
                simp only [mem_filter, mem_univ, true_and]
                exact ⟨Fin.val_ne_of_ne hadj.1.symm, hadj.2⟩)
              (fun j₁ _ j₂ _ heq ↦ Fin.ext (Fin.mk.inj heq))
              (fun j' hj' ↦ by
                rcases (mem_filter.mp hj').2 with ⟨hne', hle'⟩
                have hj'_lt : j'.val < n - 1 := j'.2
                refine ⟨⟨j'.val, by omega⟩, ?_, rfl⟩
                simp only [mem_filter, mem_univ, true_and,
                  nearRegularTournament_adj_of_even_pos heven hnpos, hi_lt, hj'_lt, ↓reduceIte]
                exact ⟨⟨fun heq ↦ hne' (congrArg Fin.val heq.symm), hle'⟩, trivial⟩)
          have hcard₂ :
              #{j : Fin n | (nearRegularTournament n).Adj i j ∧ ¬ j.val < n - 1} ≤ 1 := by
            refine Finset.card_le_one.mpr ?_
            intro j₁ hj₁ j₂ hj₂
            have hj₁_ge := (mem_filter.mp hj₁).2.2
            have hj₂_ge := (mem_filter.mp hj₂).2.2
            exact Fin.ext (by omega)
          omega
        · have hout_apex : (nearRegularTournament n).outDegree i = k + 1 := by
            rw [outDegree_eq_card_filter]
            suffices h : #{j : Fin n | (nearRegularTournament n).Adj i j} =
                #(Finset.univ : Finset (Fin (k + 1))) by
              simpa using h
            refine Finset.card_bij
              (fun j hj ↦ ⟨j.val, by
                have hadj := (mem_filter.mp hj).2
                rw [nearRegularTournament_adj_of_even_pos heven hnpos] at hadj
                simp only [hi_lt, ↓reduceIte] at hadj
                split_ifs at hadj with hj_lt
                exact hadj⟩)
              (fun _ _ ↦ mem_univ _)
              (fun j₁ _ j₂ _ heq ↦ Fin.ext (Fin.mk.inj heq))
              (fun r _ ↦ by
                have hr_lt : r.val < n - 1 := by omega
                refine ⟨⟨r.val, by omega⟩, ?_, rfl⟩
                simp only [mem_filter, mem_univ, true_and,
                  nearRegularTournament_adj_of_even_pos heven hnpos, hi_lt, hr_lt, ↓reduceIte]
                exact r.2)
          omega

/-- Every finite vertex type admits a near-regular tournament. -/
theorem exists_isNearRegularTournament (V : Type*) [Fintype V] :
    ∃ D : Digraph V, D.IsNearRegularTournament := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let D : Digraph V := ⟨fun u v ↦ (nearRegularTournament (Fintype.card V)).Adj (e u) (e v)⟩
  let φ : D.Iso (nearRegularTournament (Fintype.card V)) :=
    { toEquiv := e, map_rel_iff' := .rfl }
  exact ⟨D, φ.isNearRegularTournament_iff.mpr
    (isNearRegularTournament_nearRegularTournament (Fintype.card V))⟩

end CanonicalConstruction

/-! ### 3. Incident Edge Partition of the Complete Simple Graph -/

section IncidentEdgePartition
variable {V : Type*}

/-- The finite set of undirected edges `s(v, w)` of the complete simple graph on `V`
corresponding to outgoing arcs `(v, w)` from `v` in `D`. -/
noncomputable def outEdgeFinset [Fintype V] [DecidableEq V] (D : Digraph V) (v : V) :
    Finset (Sym2 V) := by
  classical exact (Finset.univ.filter fun w ↦ D.Adj v w).image (fun w ↦ s(v, w))

/-- Definitional unfolding of `Digraph.outEdgeFinset`. -/
lemma outEdgeFinset_def [Fintype V] [DecidableEq V] (D : Digraph V) (v : V) :
    D.outEdgeFinset v = by
      classical exact (Finset.univ.filter fun w ↦ D.Adj v w).image (fun w ↦ s(v, w)) := by
  rfl

/-- An unordered vertex pair `e : Sym2 V` belongs to `D.outEdgeFinset v` if and only if
`e = s(v, w)` for some out-neighbor `w` of `v` in `D`. -/
@[simp, grind =] theorem mem_outEdgeFinset_iff [Fintype V] [DecidableEq V] {D : Digraph V}
    {v : V} {e : Sym2 V} :
    e ∈ D.outEdgeFinset v ↔ ∃ w, D.Adj v w ∧ s(v, w) = e := by
  classical
  simp [outEdgeFinset]

/-- The empty digraph `⊥` has empty outgoing edge finset at every vertex. -/
@[simp] theorem outEdgeFinset_bot [Fintype V] [DecidableEq V] (v : V) :
    (⊥ : Digraph V).outEdgeFinset v = ∅ := by
  ext e; simp

/-- Every edge in `D.outEdgeFinset v` is incident to `v`. -/
theorem mem_outEdgeFinset_incident [Fintype V] [DecidableEq V] {D : Digraph V}
    {v : V} {e : Sym2 V} (h : e ∈ D.outEdgeFinset v) : v ∈ e := by
  rcases mem_outEdgeFinset_iff.mp h with ⟨w, _, rfl⟩
  exact Sym2.mem_mk_left v w

/-- The number of outgoing edges at `v` never exceeds `D.outDegree v`. -/
theorem card_outEdgeFinset_le [Fintype V] [DecidableEq V] (D : Digraph V) (v : V) :
    #(D.outEdgeFinset v) ≤ D.outDegree v := by
  classical
  rw [outDegree_eq_card_filter]
  exact Finset.card_image_le

/-- In a loopless digraph `D`, `#(D.outEdgeFinset v)` equals `D.outDegree v`. -/
theorem card_outEdgeFinset [Fintype V] [DecidableEq V] {D : Digraph V}
    (h : D.IsLoopless) (v : V) :
    #(D.outEdgeFinset v) = D.outDegree v := by
  classical
  rw [outDegree_eq_card_filter]
  refine (Finset.card_bij
    (fun w _ ↦ s(v, w))
    (fun w hw ↦ mem_outEdgeFinset_iff.mpr ⟨w, (mem_filter.mp hw).2, rfl⟩)
    (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
    (fun e he ↦ ?_)).symm
  · rcases Sym2.eq_iff.mp heq with ⟨_, h12⟩ | ⟨hv2, _⟩
    · exact h12
    · exact (h.ne_of_adj (mem_filter.mp hw₂).2 hv2).elim
  · obtain ⟨w, hw, rfl⟩ := mem_outEdgeFinset_iff.mp he
    exact ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩, rfl⟩

/-- In a loopless digraph `D`, every edge in `D.outEdgeFinset v` belongs to
`(⊤ : SimpleGraph V).edgeFinset`. -/
theorem outEdgeFinset_subset_edgeFinset_top [Fintype V] [DecidableEq V] {D : Digraph V}
    (h : D.IsLoopless) (v : V) :
    D.outEdgeFinset v ⊆ (⊤ : SimpleGraph V).edgeFinset := by
  intro e he
  obtain ⟨w, hw, rfl⟩ := mem_outEdgeFinset_iff.mp he
  rw [SimpleGraph.mem_edgeFinset]
  exact h.ne_of_adj hw

/-- In an oriented digraph `D`, the outgoing edge finsets `D.outEdgeFinset v` are pairwise
disjoint across distinct vertices `v`. -/
theorem pairwiseDisjoint_outEdgeFinset [Fintype V] [DecidableEq V] {D : Digraph V}
    (h : D.IsOriented) :
    (Set.univ : Set V).PairwiseDisjoint D.outEdgeFinset := by
  intro u _ v _ huv
  refine Finset.disjoint_left.mpr fun e heu hev ↦ ?_
  obtain ⟨w₁, huw₁, rfl⟩ := mem_outEdgeFinset_iff.mp heu
  obtain ⟨w₂, hvw₂, heq⟩ := mem_outEdgeFinset_iff.mp hev
  rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨huw₂, hw₁v⟩
  · exact huv rfl
  · subst huw₂
    subst hw₁v
    exact h.not_adj_symm huw₁ hvw₂

/-- The outgoing edge finsets of a finite tournament `D` partition the edge set of the complete
simple graph `⊤ : SimpleGraph V`. -/
theorem biUnion_outEdgeFinset_eq_edgeFinset_top [Fintype V] [DecidableEq V] {D : Digraph V}
    (h : D.IsTournament) :
    Finset.univ.biUnion D.outEdgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
  refine Finset.Subset.antisymm
    (Finset.biUnion_subset.mpr fun v _ ↦ outEdgeFinset_subset_edgeFinset_top h.isLoopless v)
    fun e he ↦ ?_
  induction e with
  | h u v =>
    have huv : u ≠ v := SimpleGraph.mem_edgeFinset.mp he
    rcases h.adj_or_adj huv with hadj | hadj
    · exact Finset.mem_biUnion.mpr ⟨u, mem_univ u, mem_outEdgeFinset_iff.mpr ⟨v, hadj, rfl⟩⟩
    · exact Finset.mem_biUnion.mpr
        ⟨v, mem_univ v, mem_outEdgeFinset_iff.mpr ⟨u, hadj, Sym2.eq_swap⟩⟩

/-- Summing `#(D.outEdgeFinset v)` over all vertices `v` of a finite tournament `D` yields
`(Fintype.card V).choose 2`. -/
theorem sum_card_outEdgeFinset [Fintype V] [DecidableEq V] {D : Digraph V}
    (h : D.IsTournament) :
    ∑ v : V, #(D.outEdgeFinset v) = (Fintype.card V).choose 2 := by
  calc
    ∑ v : V, #(D.outEdgeFinset v)
        = #(Finset.univ.biUnion D.outEdgeFinset) :=
          (Finset.card_biUnion fun u _ v _ huv ↦
            pairwiseDisjoint_outEdgeFinset h.isOriented
              (Set.mem_univ u) (Set.mem_univ v) huv).symm
    _ = #(⊤ : SimpleGraph V).edgeFinset := by rw [biUnion_outEdgeFinset_eq_edgeFinset_top h]
    _ = (Fintype.card V).choose 2 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two

end IncidentEdgePartition

/-! ### 4. Nontrivial Positive and Negative Witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- The cyclic `3`-tournament `cycTournamentFinThree` on `Fin 3` is a near-regular tournament
(regular of outdegree `1`). -/
theorem isNearRegularTournament_cycTournamentFinThree :
    cycTournamentFinThree.IsNearRegularTournament := by
  refine ⟨isTournament_cycTournamentFinThree, fun v ↦ ?_⟩
  rw [Fintype.card_fin]
  have hout : cycTournamentFinThree.outDegree v = 1 := by
    fin_cases v <;> rw [outDegree_eq_card_filter] <;> decide
  omega

/-- Near-regular tournaments exist on `Fin 4` (an even-order vertex type with outdegrees in
`{1, 2}`). -/
theorem exists_fin_four_isNearRegularTournament :
    ∃ D : Digraph (Fin 4), D.IsNearRegularTournament :=
  ⟨nearRegularTournament 4, isNearRegularTournament_nearRegularTournament 4⟩

/-- The transitive linear-order tournament on `Fin 3` is not near-regular (`0` has outdegree `2`,
exceeding `3 / 2 = 1`). -/
theorem not_isNearRegularTournament_ofLinearOrder_fin_three :
    ¬ (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).IsNearRegularTournament := by
  intro h
  have hle := h.outDegree_le 0
  rw [Fintype.card_fin] at hle
  have hout0 : (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).outDegree 0 = 2 := by
    rw [@outDegree_eq_card_filter (Fin 3) _ (ofLinearOrder (inferInstance : LinearOrder (Fin 3)))
      (fun u v ↦ inferInstanceAs (Decidable (u < v))) 0]
    decide
  omega

end Witnesses

end Digraph
