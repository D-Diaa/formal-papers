module

public import PaperLib.Combinatorics.Digraph.Geodetic

/-!
# Directed Girth, Degree Sums, and the Bermond–Germa–Heydemann–Sotteau Theorem

This module develops arc-count upper bounds for strongly connected finite directed graphs
(`Digraph V`) of given extended directed girth (`Digraph.egirth`), culminating in the
Bermond–Germa–Heydemann–Sotteau (1980) theorem and its sharpness family:

1. **Cardinality and vertex degree-sum bounds under high girth and strong connectivity**:
   - `Digraph.one_lt_egirth_iff_isLoopless` and `Digraph.two_lt_egirth_iff_isOriented`;
   - `Digraph.IsStronglyConnected.egirth_le_card`,
     `Digraph.IsStronglyConnected.egirth_ne_top_of_nontrivial`, and
     `Digraph.IsStronglyConnected.card_ge_succ_of_lt_egirth` (`k + 1 ≤ Fintype.card V` when
     `(k : ℕ∞) < D.egirth`);
   - `Digraph.IsStronglyConnected.outDegree_add_inDegree_add_le_of_lt_egirth` and
     `Digraph.IsStronglyConnected.outDegree_add_inDegree_le_of_lt_egirth`
     (`D.outDegree x + D.inDegree x ≤ Fintype.card V - k + 1` for `2 ≤ k`).
2. **Bermond–Germa–Heydemann–Sotteau (1980) theorem**:
   - `Digraph.IsStronglyConnected.two_mul_arcCount_add_le_of_lt_egirth` (underflow-free `ℕ` bound
     `2 * D.arcCount + 2 * k * |V| + k + 2 ≤ |V| ^ 2 + 3 * |V| + k ^ 2`) and
     `Digraph.IsStronglyConnected.two_mul_arcCount_le_of_lt_egirth` (`ℤ` form);
   - direct digirth and bounded-cycle corollaries
     `Digraph.IsStronglyConnected.egirth_le_of_le_two_mul_arcCount`,
     `Digraph.IsStronglyConnected.egirth_le_of_div_two_le_arcCount`, and
     `Digraph.IsStronglyConnected.hasDirectedCycleOfLengthLe_of_le_two_mul_arcCount`.
3. **Extremal digraph family `Digraph.bghsExtremalDigraph`**:
   digraphs on `Fin n` with arcs `(i, i + 1)` and backward arcs `(i, j)` (`j + k ≤ i`), together
   with decidable adjacency, looplessness (`1 ≤ k`), asymmetry (`2 ≤ k`), strong connectivity
   (`k + 1 ≤ n`), girth lower and exact bounds (`lt_egirth_bghsExtremalDigraph` and
   `egirth_bghsExtremalDigraph`), and exact arc-count formulas `arcCount_bghsExtremalDigraph` and
   `two_mul_arcCount_bghsExtremalDigraph`.
4. **Sharpness and boundary witnesses**:
   exact sharpness on `bghsExtremalDigraph 6 3` and necessity of `2 ≤ k` on
   `(⊤ : Digraph (Fin 4)).loopless`.

## Main declarations

- `Digraph.one_lt_egirth_iff_isLoopless`, `Digraph.two_lt_egirth_iff_isOriented`,
  `Digraph.IsStronglyConnected.egirth_le_card`,
  `Digraph.IsStronglyConnected.egirth_ne_top_of_nontrivial`,
  `Digraph.IsStronglyConnected.card_ge_succ_of_lt_egirth`,
  `Digraph.IsStronglyConnected.outDegree_add_inDegree_add_le_of_lt_egirth`,
  `Digraph.IsStronglyConnected.outDegree_add_inDegree_le_of_lt_egirth`
- `Digraph.IsStronglyConnected.two_mul_arcCount_add_le_of_lt_egirth`,
  `Digraph.IsStronglyConnected.two_mul_arcCount_le_of_lt_egirth`,
  `Digraph.IsStronglyConnected.egirth_le_of_le_two_mul_arcCount`,
  `Digraph.IsStronglyConnected.egirth_le_of_div_two_le_arcCount`,
  `Digraph.IsStronglyConnected.hasDirectedCycleOfLengthLe_of_le_two_mul_arcCount`
- `Digraph.bghsExtremalDigraph`, `Digraph.isLoopless_bghsExtremalDigraph`,
  `Digraph.isOriented_bghsExtremalDigraph`, `Digraph.isStronglyConnected_bghsExtremalDigraph`,
  `Digraph.lt_egirth_bghsExtremalDigraph`, `Digraph.egirth_bghsExtremalDigraph`,
  `Digraph.arcCount_bghsExtremalDigraph`, `Digraph.two_mul_arcCount_bghsExtremalDigraph`
- `Digraph.bghsExtremalDigraph_six_three_witness`, `Digraph.loopless_top_fin_four_k_one_witness`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

section DegreeSumBound
variable {V : Type*}

/-- A digraph has extended digirth strictly greater than `1` if and only if it is loopless. -/
theorem one_lt_egirth_iff_isLoopless {D : Digraph V} : (1 : ℕ∞) < D.egirth ↔ D.IsLoopless := by
  refine ⟨fun h v hv ↦ ?_, fun h ↦ lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) h.two_le_egirth⟩
  have hc := egirth_le_length_of_isCycle (TauCeti.ArrowWalk.isCycle_loop (Q := D.AdjHom) ⟨hv⟩)
  exact not_lt_of_ge hc (by simpa using h)

/-- A digraph has extended digirth strictly greater than `2` if and only if it is oriented
(asymmetric). -/
theorem two_lt_egirth_iff_isOriented {D : Digraph V} : (2 : ℕ∞) < D.egirth ↔ D.IsOriented := by
  constructor
  · intro h u v huv hvu
    have hle := (egirth_le_one_add_edist_of_adj huv).trans
      (add_le_add le_rfl (edist_le_of_adj hvu))
    exact not_lt_of_ge hle (by simpa [one_add_one_eq_two] using h)
  · intro h
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by rfl, lt_egirth_iff]
    intro v c hc
    have h2 : 2 ≤ c.length := h.isLoopless.two_le_length_of_isCycle hc
    by_contra! hle
    have hlen : c.length = 2 := by omega
    cases c with
    | nil => simp at hlen
    | @cons x _ q e₁ =>
      cases q with
      | nil => simp at hlen
      | @cons y _ r e₂ =>
        have hr : TauCeti.ArrowWalk.length r = 0 := by
          change TauCeti.ArrowWalk.length r + 1 + 1 = 2 at hlen
          omega
        have hvy : v = y := @Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ v y r hr
        exact h (hvy ▸ e₂.down) e₁.down

private lemma exists_isCycle_length_le_card [Fintype V] [Nontrivial V] {D : Digraph V}
    (hsc : D.IsStronglyConnected) :
    ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ c.length ≤ Fintype.card V := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hsc u v)
  obtain ⟨q⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hsc v u)
  have hp_pos : 0 < p.length := Nat.pos_of_ne_zero fun hp0 ↦
    huv (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u v p hp0)
  have hcomp_pos : 0 < (p.comp q).length := by
    simp only [TauCeti.ArrowWalk.length, TauCeti.ArrowWalk.comp,
      Quiver.Path.length_comp] at hp_pos ⊢
    omega
  obtain ⟨c, hc, -⟩ := exists_isCycle_length_le_of_closed_walk (p.comp q) hcomp_pos
  have hnd : c.vertices.tail.Nodup := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).2
  have hlen : c.vertices.tail.length = c.length := by
    rw [List.length_tail, @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u u c, Nat.add_sub_cancel]
  exact ⟨u, c, hc, hlen ▸ hnd.length_le_card⟩

/-- In a strongly connected finite digraph on at least two vertices, `D.egirth ≤ Fintype.card V`. -/
theorem IsStronglyConnected.egirth_le_card [Fintype V] [Nontrivial V] {D : Digraph V}
    (hsc : D.IsStronglyConnected) : D.egirth ≤ Fintype.card V := by
  obtain ⟨_, c, hc, hle⟩ := exists_isCycle_length_le_card hsc
  exact (egirth_le_length_of_isCycle hc).trans (Nat.cast_le.mpr hle)

/-- A strongly connected finite digraph on at least two vertices has finite extended digirth. -/
theorem IsStronglyConnected.egirth_ne_top_of_nontrivial [Finite V] [Nontrivial V] {D : Digraph V}
    (hsc : D.IsStronglyConnected) : D.egirth ≠ ⊤ := by
  cases nonempty_fintype V
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hsc.egirth_le_card

/-- If `D` is strongly connected on a finite nontrivial vertex type `V` and `(k : ℕ∞) < D.egirth`,
then `k + 1 ≤ Fintype.card V`. -/
theorem IsStronglyConnected.card_ge_succ_of_lt_egirth [Fintype V] [Nontrivial V] {D : Digraph V}
    {k : ℕ} (hsc : D.IsStronglyConnected) (heg : (k : ℕ∞) < D.egirth) :
    k + 1 ≤ Fintype.card V :=
  Nat.succ_le_of_lt (Nat.cast_lt.mp (heg.trans_le hsc.egirth_le_card))

private lemma exists_inNeighbor_of_isStronglyConnected [Nontrivial V] {D : Digraph V}
    (hsc : D.IsStronglyConnected) (x : V) : ∃ y : V, D.Adj y x := by
  obtain ⟨z, hzx⟩ := exists_ne x
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hsc z x)
  cases p with
  | nil => exact (hzx rfl).elim
  | @cons y _ _ e => exact ⟨y, e.down⟩

private lemma natCast_le_of_lt_one_add_enat {k : ℕ} {d : ℕ∞} (h : (k : ℕ∞) < 1 + d) :
    (k : ℕ∞) ≤ d := by
  rcases eq_or_ne d ⊤ with rfl | hd
  · exact le_top
  · lift d to ℕ using hd
    have hlt : k < 1 + d := by exact_mod_cast h
    exact Nat.cast_le.mpr (by omega)

/-- If `2 ≤ k`, `D` is strongly connected on a finite nontrivial vertex type `V`, and
`(k : ℕ∞) < D.egirth`, then every vertex `x : V` satisfies
`D.outDegree x + D.inDegree x + k ≤ Fintype.card V + 1`. -/
theorem IsStronglyConnected.outDegree_add_inDegree_add_le_of_lt_egirth [Fintype V] [Nontrivial V]
    {D : Digraph V} {k : ℕ} (hk : 2 ≤ k) (hsc : D.IsStronglyConnected)
    (heg : (k : ℕ∞) < D.egirth) (x : V) :
    D.outDegree x + D.inDegree x + k ≤ Fintype.card V + 1 := by
  classical
  have hloop : D.IsLoopless := one_lt_egirth_iff_isLoopless.mp
    ((by exact_mod_cast (by omega : 1 < k) : (1 : ℕ∞) < k).trans heg)
  have hin_ge : ∀ y ∈ D.inNeighborSet x, (k : ℕ∞) ≤ D.edist x y := fun y hy ↦
    natCast_le_of_lt_one_add_enat (heg.trans_le (egirth_le_one_add_edist_of_adj hy))
  obtain ⟨y₀, hy₀⟩ := exists_inNeighbor_of_isStronglyConnected hsc x
  have hky₀ : k ≤ D.dist x y₀ := by
    rw [← Nat.cast_le (α := ℕ∞), hsc.natCast_dist_eq_edist]
    exact hin_ge y₀ hy₀
  have hkecc : k ≤ D.ecc x := hky₀.trans (hsc.dist_le_ecc x y₀)
  let f : ℕ → Finset V := fun j ↦
    if j < k then (D.distLayer x j).toFinset else (D.inNeighborSet x).toFinset
  have hdisj : ((Finset.range (k + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint f := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    change Disjoint (f i) (f j)
    rw [Finset.disjoint_left]
    intro w hwi hwj
    by_cases hik : i < k <;> by_cases hjk : j < k
    · simp only [f, hik, hjk, ↓reduceIte, Set.mem_toFinset] at hwi hwj
      exact Set.disjoint_left.mp (D.pairwise_disjoint_distLayer x hij) hwi hwj
    · simp only [f, hik, hjk, ↓reduceIte, Set.mem_toFinset, mem_distLayer_iff] at hwi hwj
      have hle := hin_ge w hwj
      rw [hwi] at hle
      exact absurd (Nat.cast_le.mp hle) (by omega)
    · simp only [f, hik, hjk, ↓reduceIte, Set.mem_toFinset, mem_distLayer_iff] at hwi hwj
      have hle := hin_ge w hwi
      rw [hwj] at hle
      exact absurd (Nat.cast_le.mp hle) (by omega)
    · omega
  have hsum_le : ∑ j ∈ Finset.range (k + 1), #(f j) ≤ Fintype.card V := by
    rw [← Finset.card_biUnion hdisj]
    simpa [Finset.card_univ] using Finset.card_le_univ _
  have h0 : #(f 0) = 1 := by
    have hk0 : 0 < k := by omega
    simp [f, hk0, distLayer_zero]
  have h1 : #(f 1) = D.outDegree x := by
    have hk1 : 1 < k := by omega
    have hset : D.distLayer x 1 = D.outNeighborSet x := by
      ext w
      simp [mem_distLayer_iff, hloop.edist_eq_one_iff_adj, mem_outNeighborSet_iff]
    simp [f, hk1, hset, outDegree_eq_ncard, Set.ncard_eq_toFinset_card']
  have hk_card : #(f k) = D.inDegree x := by
    simp [f, inDegree_eq_ncard, Set.ncard_eq_toFinset_card']
  have hmid : k - 2 ≤ ∑ j ∈ Finset.Ico 2 k, #(f j) := by
    calc
      k - 2 = ∑ _j ∈ Finset.Ico 2 k, 1 := by simp
      _ ≤ ∑ j ∈ Finset.Ico 2 k, #(f j) := Finset.sum_le_sum fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        simp only [f, hj.2, ↓reduceIte]
        exact Finset.one_le_card.mpr (Set.toFinset_nonempty.mpr
          (hsc.distLayer_nonempty_of_le_ecc (hj.2.le.trans hkecc)))
  have hsplit : ∑ j ∈ Finset.range (k + 1), #(f j) =
      #(f 0) + #(f 1) + (∑ j ∈ Finset.Ico 2 k, #(f j)) + #(f k) := by
    rw [Finset.sum_range_succ, add_assoc]
    have hrange : Finset.range k = insert 0 (insert 1 (Finset.Ico 2 k)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    ring
  rw [hsplit, h0, h1, hk_card] at hsum_le
  omega

/-- If `2 ≤ k`, `D` is strongly connected on a finite nontrivial vertex type `V`, and
`(k : ℕ∞) < D.egirth`, then every vertex `x : V` satisfies
`D.outDegree x + D.inDegree x ≤ Fintype.card V - k + 1`. -/
theorem IsStronglyConnected.outDegree_add_inDegree_le_of_lt_egirth [Fintype V] [Nontrivial V]
    {D : Digraph V} {k : ℕ} (hk : 2 ≤ k) (hsc : D.IsStronglyConnected)
    (heg : (k : ℕ∞) < D.egirth) (x : V) :
    D.outDegree x + D.inDegree x ≤ Fintype.card V - k + 1 := by
  have hcard : k + 1 ≤ Fintype.card V := hsc.card_ge_succ_of_lt_egirth heg
  have hle := hsc.outDegree_add_inDegree_add_le_of_lt_egirth hk heg x
  omega

end DegreeSumBound

section BGHS
variable {V : Type*}

private lemma card_pairs_add_le (n k : ℕ) :
    #{p : Fin n × Fin n | p.2.val + k ≤ p.1.val} = (n - k + 1).choose 2 := by
  by_cases hkn : k ≤ n
  · rw [← Finset.card_range (n - k + 1), ← Finset.card_powersetCard 2 (Finset.range (n - k + 1))]
    refine Finset.card_bij (fun p _ ↦ {p.2.val, p.1.val - k + 1}) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, Finset.card_pair (by omega)⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rw [Finset.mem_range] <;> omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 : p₁.2.val ∈ ({p₂.2.val, p₂.1.val - k + 1} : Finset ℕ) :=
        heq ▸ Finset.mem_insert_self _ _
      have h2 : p₁.1.val - k + 1 ∈ ({p₂.2.val, p₂.1.val - k + 1} : Finset ℕ) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have h3 : p₂.2.val ∈ ({p₁.2.val, p₁.1.val - k + 1} : Finset ℕ) :=
        heq.symm ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      have ha : a ∈ Finset.range (n - k + 1) := hs.1 (Finset.mem_insert_self _ _)
      have hb : b ∈ Finset.range (n - k + 1) :=
        hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [Finset.mem_range] at ha hb
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · refine ⟨(⟨b + k - 1, by omega⟩, ⟨a, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      · refine ⟨(⟨a + k - 1, by omega⟩, ⟨b, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · have h0 : n - k = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h0, Nat.zero_add, show Nat.choose 1 2 = 0 by decide, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro p _ h; omega

private lemma edist_le_sub_of_isChain {D : Digraph V} {R : List V} (hR : R.IsChain D.Adj)
    {j i : ℕ} (hj : j ≤ i) (hi : i < R.length) :
    D.edist (R[j]'(lt_of_le_of_lt hj hi)) (R[i]'hi) ≤ (i - j : ℕ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => simp
  | succ d ih =>
    have hadj : D.Adj (R[j + d]'(by omega)) (R[j + d + 1]'hi) :=
      List.isChain_iff_getElem.mp hR (j + d) hi
    calc
      D.edist (R[j]'(by omega)) (R[j + (d + 1)]'hi)
          ≤ D.edist (R[j]'(by omega)) (R[j + d]'(by omega)) +
              D.edist (R[j + d]'(by omega)) (R[j + d + 1]'hi) := D.edist_triangle _ _ _
      _ ≤ (j + d - j : ℕ) + 1 := add_le_add (ih (by omega) (by omega)) (edist_le_of_adj hadj)
      _ = ((j + (d + 1) - j : ℕ) : ℕ∞) := by
        rw [← Nat.cast_one, ← Nat.cast_add]; congr 1; omega

private lemma edist_indexedCycle_le {D : Digraph V} {n : ℕ} (hn : 0 < n) (C : D.IndexedCycle n)
    (j : Fin n) : ∀ m : ℕ,
    D.edist (C.vertex j) (C.vertex ⟨(j.val + m) % n, Nat.mod_lt _ hn⟩) ≤ m
  | 0 => by
    have hidx : (⟨(j.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = j :=
      Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])
    rw [hidx]; simp
  | m + 1 => by
    have hstep : D.Adj (C.vertex ⟨(j.val + m) % n, Nat.mod_lt _ hn⟩)
        (C.vertex ⟨(j.val + (m + 1)) % n, Nat.mod_lt _ hn⟩) := by
      have hm := C.adj_step ⟨(j.val + m) % n, Nat.mod_lt _ hn⟩
      have hidx : (⟨((j.val + m) % n + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
          ⟨(j.val + (m + 1)) % n, Nat.mod_lt _ hn⟩ := by
        ext; simp [Nat.mod_add_mod, add_assoc]
      rwa [hidx] at hm
    calc
      D.edist (C.vertex j) (C.vertex ⟨(j.val + (m + 1)) % n, Nat.mod_lt _ hn⟩)
          ≤ D.edist (C.vertex j) (C.vertex ⟨(j.val + m) % n, Nat.mod_lt _ hn⟩) +
              D.edist (C.vertex ⟨(j.val + m) % n, Nat.mod_lt _ hn⟩)
                (C.vertex ⟨(j.val + (m + 1)) % n, Nat.mod_lt _ hn⟩) :=
            D.edist_triangle _ _ _
      _ ≤ (m : ℕ∞) + 1 := add_le_add (edist_indexedCycle_le hn C j m) (edist_le_of_adj hstep)
      _ = ((m + 1 : ℕ) : ℕ∞) := by simp

private lemma arcCount_le_card_of_egirth_eq_card [Fintype V] {D : Digraph V}
    (hn : 2 ≤ Fintype.card V) (heg : D.egirth = Fintype.card V) :
    D.arcCount ≤ Fintype.card V := by
  classical
  have hne_top : D.egirth ≠ ⊤ := by rw [heg]; exact ENat.natCast_ne_top _
  obtain ⟨v, c, hc, hclen⟩ := exists_isCycle_length_eq_egirth_of_ne_top hne_top
  have hclen_nat : c.length = Fintype.card V := Nat.cast_injective (hclen.trans heg)
  have hn1 : 1 ≤ Fintype.card V := by omega
  obtain ⟨C⟩ := (exists_isCycle_length_eq_iff_nonempty_indexedCycle hn1).mp ⟨v, c, hc, hclen_nat⟩
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective C.vertex
    ((Fintype.bijective_iff_injective_and_card C.vertex).mpr ⟨C.injective, by simp⟩)
  have hadj_succ : ∀ ⦃u w : V⦄, D.Adj u w →
      w = C.vertex ⟨((e.symm u).val + 1) % Fintype.card V, Nat.mod_lt _ hn1⟩ := by
    intro u w huw
    let i := e.symm u
    let j := e.symm w
    have hiu : C.vertex i = u := e.apply_symm_apply u
    have hjw : C.vertex j = w := e.apply_symm_apply w
    by_contra hne
    have hj_ne : j.val ≠ (i.val + 1) % Fintype.card V := fun h ↦
      hne (hjw.symm.trans (congrArg C.vertex (Fin.ext h)))
    let d : ℕ := (Fintype.card V + i.val - j.val) % Fintype.card V
    have hd_lt : d < Fintype.card V := Nat.mod_lt _ hn1
    have hd_ne : d ≠ Fintype.card V - 1 := by
      intro hd_eq
      have hmod : (j.val + d) % Fintype.card V = i.val := by
        dsimp only [d]
        rw [Nat.add_mod_mod, show j.val + (Fintype.card V + i.val - j.val) =
          Fintype.card V + i.val by have := j.isLt; omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt i.isLt]
      rw [hd_eq] at hmod
      apply hj_ne
      have hi_lt := i.isLt
      have hj_lt := j.isLt
      by_cases hj0 : j.val = 0
      · have hi_eq : i.val = Fintype.card V - 1 := by
          simpa [hj0, Nat.mod_eq_of_lt (by omega : Fintype.card V - 1 < Fintype.card V)] using
            hmod.symm
        rw [hi_eq, show Fintype.card V - 1 + 1 = Fintype.card V by omega, Nat.mod_self, hj0]
      · have hmod' : j.val + (Fintype.card V - 1) = Fintype.card V + (j.val - 1) := by omega
        rw [hmod', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
        rw [← hmod, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj_lt]
    have hd_le : d ≤ Fintype.card V - 2 := by omega
    have hed_le : D.edist w u ≤ d := by
      have hidx : (⟨(j.val + d) % Fintype.card V, Nat.mod_lt _ hn1⟩ : Fin (Fintype.card V)) = i :=
        Fin.ext (by
          dsimp only [d]
          rw [Nat.add_mod_mod, show j.val + (Fintype.card V + i.val - j.val) =
            Fintype.card V + i.val by have := j.isLt; omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt i.isLt])
      simpa [hiu, hjw, hidx] using edist_indexedCycle_le hn1 C j d
    have heg_le : D.egirth ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
      calc
        D.egirth ≤ 1 + D.edist w u := egirth_le_one_add_edist_of_adj huw
        _ ≤ 1 + (d : ℕ∞) := add_le_add le_rfl hed_le
        _ = ((1 + d : ℕ) : ℕ∞) := by norm_cast
        _ ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
    rw [heg] at heg_le
    have hnat := Nat.cast_le.mp heg_le
    omega
  rw [arcCount_eq_card_filter]
  calc
    #{p : V × V | D.Adj p.1 p.2}
        ≤ #Finset.univ := Finset.card_le_card_of_injOn Prod.fst
          (fun _ _ ↦ Finset.mem_univ _) (fun p₁ hp₁ p₂ hp₂ hfst ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            exact Prod.ext hfst ((hadj_succ hp₁).trans (hfst ▸ (hadj_succ hp₂).symm)))
    _ = Fintype.card V := Finset.card_univ

private lemma exists_proper_induce_isStronglyConnected [Fintype V] {D : Digraph V} {k : ℕ}
    (hk : 2 ≤ k) (heg : (k : ℕ∞) < D.egirth) (hltn : D.egirth < Fintype.card V) :
    ∃ S : Finset V, 2 ≤ S.card ∧ S.card < Fintype.card V ∧
      (D.induce (S : Set V)).IsStronglyConnected := by
  classical
  have hne_top : D.egirth ≠ ⊤ := ne_top_of_lt hltn
  obtain ⟨v, c, hc, hclen⟩ := exists_isCycle_length_eq_egirth_of_ne_top hne_top
  have hc_lt : c.length < Fintype.card V := Nat.cast_lt.mp (hclen.symm ▸ hltn)
  have hc_gt : k < c.length := Nat.cast_lt.mp (heg.trans_eq hclen.symm)
  have hc1 : 1 ≤ c.length := by omega
  obtain ⟨C⟩ := (exists_isCycle_length_eq_iff_nonempty_indexedCycle hc1).mp ⟨v, c, hc, rfl⟩
  let S : Finset V := Finset.univ.image C.vertex
  have hScard : S.card = c.length := by
    rw [Finset.card_image_of_injective _ C.injective, Finset.card_univ, Fintype.card_fin]
  refine ⟨S, by omega, by omega, fun x y ↦ ?_⟩
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.mem_coe.mp x.2)
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.mem_coe.mp y.2)
  have hreach : ∀ m : ℕ, ∀ a : Fin c.length,
      ReflTransGen (D.induce (S : Set V)).Adj
        ⟨C.vertex a, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
        ⟨C.vertex ⟨(a.val + m) % c.length, Nat.mod_lt _ hc1⟩,
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩ := by
    intro m a
    induction m with
    | zero => simpa only [Nat.add_zero, Nat.mod_eq_of_lt a.isLt] using ReflTransGen.refl
    | succ m ih =>
      have hadj : (D.induce (S : Set V)).Adj
          ⟨C.vertex ⟨(a.val + m) % c.length, Nat.mod_lt _ hc1⟩,
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
          ⟨C.vertex ⟨(a.val + (m + 1)) % c.length, Nat.mod_lt _ hc1⟩,
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩ := by
        rw [induce_adj]
        have hm := C.adj_step ⟨(a.val + m) % c.length, Nat.mod_lt _ hc1⟩
        have hidx : (⟨((a.val + m) % c.length + 1) % c.length, Nat.mod_lt _ hc1⟩ : Fin c.length) =
            ⟨(a.val + (m + 1)) % c.length, Nat.mod_lt _ hc1⟩ := by
          ext; simp [Nat.mod_add_mod, add_assoc]
        rwa [hidx] at hm
      exact ih.tail hadj
  let memS : ∀ i : Fin c.length, C.vertex i ∈ (S : Set V) := fun i ↦
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hx_eq : x = ⟨C.vertex i, memS i⟩ := Subtype.ext hi.symm
  have hy_eq : y = ⟨C.vertex j, memS j⟩ := Subtype.ext hj.symm
  rw [hx_eq, hy_eq]
  let d : ℕ := (c.length + j.val - i.val) % c.length
  have hidx : (⟨(i.val + d) % c.length, Nat.mod_lt _ hc1⟩ : Fin c.length) = j := by
    ext; dsimp only [d]
    rw [Nat.add_mod_mod, show i.val + (c.length + j.val - i.val) = c.length + j.val by
      have := i.isLt; omega, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
  simpa [hidx] using hreach d i

private lemma reflTransGen_induce_of_isChain {D : Digraph V} {U : Set V} {L : List V}
    (hLchain : L.IsChain D.Adj) (hLU : ∀ w ∈ L, w ∈ U) :
    ∀ {i j : ℕ} (hij : i ≤ j) (hj : j < L.length),
      ReflTransGen (D.induce U).Adj
        ⟨L[i]'(lt_of_le_of_lt hij hj), hLU _ (List.getElem_mem (lt_of_le_of_lt hij hj))⟩
        ⟨L[j]'hj, hLU _ (List.getElem_mem hj)⟩ := by
  intro i j hij hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact .refl
  | succ d ih =>
    have hadj : (D.induce U).Adj
        ⟨L[i + d]'(by omega), hLU _ (List.getElem_mem (by omega))⟩
        ⟨L[i + d + 1]'hj, hLU _ (List.getElem_mem hj)⟩ :=
      induce_adj.mpr (List.isChain_iff_getElem.mp hLchain (i + d) hj)
    exact (ih (by omega) (by omega)).tail hadj

private lemma isStronglyConnected_induce_union_path [DecidableEq V] {D : Digraph V}
    {S : Finset V} (hSsc : (D.induce (S : Set V)).IsStronglyConnected)
    {L : List V} (hLne : L ≠ []) (hLchain : L.IsChain D.Adj)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxL : D.Adj x (L.head hLne)) (hLy : D.Adj (L.getLast hLne) y) :
    (D.induce ((S ∪ L.toFinset : Finset V) : Set V)).IsStronglyConnected := by
  let S' : Finset V := S ∪ L.toFinset
  have hS_sub : ∀ z ∈ S, z ∈ (S' : Set V) := fun z hz ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ hz)
  have hL_sub : ∀ w ∈ L, w ∈ (S' : Set V) := fun w hw ↦
    Finset.mem_coe.mpr (Finset.mem_union_right _ (List.mem_toFinset.mpr hw))
  have hlift : ∀ a b : (S : Set V), ReflTransGen (D.induce (S : Set V)).Adj a b →
      ReflTransGen (D.induce (S' : Set V)).Adj
        ⟨a.1, hS_sub a.1 a.2⟩ ⟨b.1, hS_sub b.1 b.2⟩ := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | @tail c d _ hcd ih =>
      have hcd' : D.Adj c.1 d.1 := induce_adj.mp hcd
      exact ih.tail (induce_adj.mpr hcd')
  have hLlen : 0 < L.length := List.length_pos_iff.mpr hLne
  let u₀ : (S' : Set V) := ⟨L[0]'hLlen, hL_sub _ (List.getElem_mem hLlen)⟩
  let u₁ : (S' : Set V) := ⟨L[L.length - 1]'(by omega), hL_sub _ (List.getElem_mem (by omega))⟩
  have hx_u₀ : ReflTransGen (D.induce (S' : Set V)).Adj ⟨x, hS_sub x hx⟩ u₀ :=
    .single (induce_adj.mpr (by simpa [u₀, List.head_eq_getElem_zero] using hxL))
  have hu₁_y : ReflTransGen (D.induce (S' : Set V)).Adj u₁ ⟨y, hS_sub y hy⟩ :=
    .single (induce_adj.mpr (by simpa [u₁, List.getLast_eq_getElem] using hLy))
  intro p q
  have hp_S : ∃ a : (S : Set V), ReflTransGen (D.induce (S' : Set V)).Adj p
      ⟨a.1, hS_sub a.1 a.2⟩ := by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp p.2) with hpS | hpL
    · exact ⟨⟨p.1, hpS⟩, ReflTransGen.refl⟩
    · obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem (List.mem_toFinset.mp hpL)
      have h1 : ReflTransGen (D.induce (S' : Set V)).Adj p u₁ := by
        simpa [Subtype.ext_iff, hpi] using reflTransGen_induce_of_isChain hLchain hL_sub
          (show i ≤ L.length - 1 by omega) (by omega)
      exact ⟨⟨y, hy⟩, h1.trans hu₁_y⟩
  have hS_q : ∃ b : (S : Set V), ReflTransGen (D.induce (S' : Set V)).Adj
      ⟨b.1, hS_sub b.1 b.2⟩ q := by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp q.2) with hqS | hqL
    · exact ⟨⟨q.1, hqS⟩, ReflTransGen.refl⟩
    · obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem (List.mem_toFinset.mp hqL)
      have h1 : ReflTransGen (D.induce (S' : Set V)).Adj u₀ q := by
        simpa [Subtype.ext_iff, hqj] using reflTransGen_induce_of_isChain hLchain hL_sub
          (Nat.zero_le j) hj
      exact ⟨⟨x, hx⟩, hx_u₀.trans h1⟩
  obtain ⟨a, hpa⟩ := hp_S
  obtain ⟨b, hbq⟩ := hS_q
  exact (hpa.trans (hlift a b (hSsc a b))).trans hbq

private lemma not_exists_path_shortcut [Fintype V] {D : Digraph V}
    {S : Finset V} (hS2 : 2 ≤ S.card)
    (hSsc : (D.induce (S : Set V)).IsStronglyConnected)
    (hSmax : ∀ S' : Finset V, 2 ≤ S'.card → S'.card < Fintype.card V →
      (D.induce (S' : Set V)).IsStronglyConnected → S'.card ≤ S.card)
    {L : List V} (hLne : L ≠ []) (hLchain : L.IsChain D.Adj)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxL : D.Adj x (L.head hLne)) (hLy : D.Adj (L.getLast hLne) y)
    {w₀ : V} (hw₀L : w₀ ∈ L) (hw₀S : w₀ ∉ S)
    {z₀ : V} (hz₀S : z₀ ∉ S) (hz₀L : z₀ ∉ L) : False := by
  classical
  let S' : Finset V := S ∪ L.toFinset
  have hS'sc := isStronglyConnected_induce_union_path hSsc hLne hLchain hx hy hxL hLy
  have hw₀S' : w₀ ∈ S' := Finset.mem_union_right _ (List.mem_toFinset.mpr hw₀L)
  have hlt_card : S.card < S'.card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦ hw₀S (heq ▸ hw₀S')⟩)
  have hz₀S' : z₀ ∉ S' := by simp [S', hz₀S, List.mem_toFinset, hz₀L]
  have hlt_univ : S'.card < Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun heq ↦ hz₀S' (heq ▸ Finset.mem_univ _)⟩)
  have hle := hSmax S' (hS2.trans hlt_card.le) hlt_univ hS'sc
  omega

private lemma exists_path_cover_compl_of_maximal [Fintype V] {D : Digraph V}
    (hsc : D.IsStronglyConnected) {S : Finset V} (hS2 : 2 ≤ S.card) (hSn : S.card < Fintype.card V)
    (hSsc : (D.induce (S : Set V)).IsStronglyConnected)
    (hSmax : ∀ S' : Finset V, 2 ≤ S'.card → S'.card < Fintype.card V →
      (D.induce (S' : Set V)).IsStronglyConnected → S'.card ≤ S.card) :
    ∃ (R : List V) (hRne : R ≠ []) (a b : V),
      a ∈ S ∧ b ∈ S ∧ R.Nodup ∧ R.IsChain D.Adj ∧
      (∀ w, w ∈ R ↔ w ∉ S) ∧
      D.Adj a (R.head hRne) ∧ D.Adj (R.getLast hRne) b := by
  classical
  have hSnu : (S : Set V) ≠ Set.univ := fun heq ↦ by
    have : S = Finset.univ := Finset.coe_injective (by simpa using heq)
    rw [this, Finset.card_univ] at hSn; omega
  obtain ⟨a, haS, u, huS, hau⟩ := hsc.exists_adj_mem_notMem (Finset.card_pos.mp (by omega)) hSnu
  obtain ⟨w⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hsc u a)
  obtain ⟨u', hu', b, hbS, q, hqpath, _, _, hqint⟩ :=
    w.exists_isPath_interior_notMem (A := ({u} : Set V)) (B := (S : Set V))
      rfl (Finset.mem_coe.mpr haS)
  rw [Set.mem_singleton_iff] at hu'
  rcases hu' with rfl
  have hbS' : b ∈ S := Finset.mem_coe.mp hbS
  have huS' : u' ∉ S := fun h ↦ huS (Finset.mem_coe.mpr h)
  cases q with
  | nil => exact (huS' hbS').elim
  | @cons z _ q' e =>
    change TauCeti.ArrowWalk D.AdjHom u' z at q'
    change D.AdjHom z b at e
    let R : List V := q'.vertices
    have hRne : R ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ u' z q'
    have hRnd : R.Nodup := (TauCeti.ArrowWalk.isPath_def q').mp hqpath.of_cons
    have hRchain : R.IsChain D.Adj := isChain_vertices q'
    have hR_not_S : ∀ v ∈ R, v ∉ S := by
      intro v hv hvS
      have hvq : v ∈ (q'.cons e).vertices := by
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
        exact .inl hv
      have hvb : v ≠ b := fun h ↦ hqpath.target_notMem_vertices_of_cons (h ▸ hv)
      by_cases hvu : v = u'
      · exact huS' (hvu ▸ hvS)
      · exact (hqint v hvq hvu hvb).2 (Finset.mem_coe.mpr hvS)
    have hRhead : R.head hRne = u' := @Quiver.Path.vertices_head_eq V ⟨D.AdjHom⟩ u' z q' hRne
    have hRlast : R.getLast hRne = z := @Quiver.Path.vertices_getLast V ⟨D.AdjHom⟩ u' z q' hRne
    have huR : u' ∈ R := hRhead ▸ List.head_mem hRne
    let S' : Finset V := S ∪ R.toFinset
    have hS'sc := isStronglyConnected_induce_union_path hSsc hRne hRchain haS hbS'
      (hRhead.symm ▸ hau) (hRlast.symm ▸ e.down)
    have hlt_card : S.card < S'.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦
        huS' (heq ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr huR))⟩)
    have hS'univ : S' = Finset.univ := by
      by_contra hne
      have hlt : S'.card < Fintype.card V := by
        rw [← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩)
      have hle := hSmax S' (hS2.trans hlt_card.le) hlt hS'sc
      omega
    have hRmem : ∀ v, v ∈ R ↔ v ∉ S := fun v ↦ ⟨hR_not_S v, fun hvS ↦ by
      have hvS' : v ∈ S' := by rw [hS'univ]; exact Finset.mem_univ v
      exact List.mem_toFinset.mp ((Finset.mem_union.mp hvS').resolve_left hvS)⟩
    exact ⟨R, hRne, a, b, haS, hbS', hRnd, hRchain, hRmem,
      hRhead.symm ▸ hau, hRlast.symm ▸ e.down⟩

private lemma arcCount_eq_induce_add [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (S : Finset V) :
    D.arcCount = (D.induce (S : Set V)).arcCount +
      #{p : V × V | D.Adj p.1 p.2 ∧ (p.1 ∉ S ∨ p.2 ∉ S)} := by
  classical
  rw [arcCount_eq_card_filter, arcCount_eq_card_filter]
  have hpart : (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2) =
      (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S) ∪
      (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 ∧ (p.1 ∉ S ∨ p.2 ∉ S)) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hdisj : Disjoint
      (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S)
      (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 ∧ (p.1 ∉ S ∨ p.2 ∉ S)) := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; tauto
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  refine Finset.card_bij (fun p hp ↦
    ((⟨p.1, Finset.mem_coe.mpr (Finset.mem_filter.mp hp).2.2.1⟩ : (S : Set V)),
     (⟨p.2, Finset.mem_coe.mpr (Finset.mem_filter.mp hp).2.2.2⟩ : (S : Set V))))
    ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, induce_adj] at hp ⊢
    exact hp.1
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (congrArg (Subtype.val ∘ Prod.fst) heq)
      (congrArg (Subtype.val ∘ Prod.snd) heq)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, induce_adj] at hq
    exact ⟨(q.1.1, q.2.1), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hq, Finset.mem_coe.mp q.1.2, Finset.mem_coe.mp q.2.2⟩, rfl⟩

private lemma not_adj_compl_path_of_maximal [Fintype V] {D : Digraph V}
    {S : Finset V} (hS2 : 2 ≤ S.card) (hSsc : (D.induce (S : Set V)).IsStronglyConnected)
    (hSmax : ∀ S' : Finset V, 2 ≤ S'.card → S'.card < Fintype.card V →
      (D.induce (S' : Set V)).IsStronglyConnected → S'.card ≤ S.card)
    {R : List V} (hRne : R ≠ []) {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hRnd : R.Nodup) (hRchain : R.IsChain D.Adj) (hRmem : ∀ w, w ∈ R ↔ w ∉ S)
    (haR : D.Adj a (R.head hRne)) (hRb : D.Adj (R.getLast hRne) b) (ht2 : 2 ≤ R.length) :
    (∀ x ∈ S, ∀ j : ℕ, (hj : j < R.length) → 0 < j → ¬ D.Adj x (R[j]'hj)) ∧
      (∀ i : ℕ, (hi : i < R.length) → i + 1 < R.length → ∀ y ∈ S, ¬ D.Adj (R[i]'hi) y) ∧
      (∀ i j : ℕ, (hi : i < R.length) → (hj : j < R.length) → i + 1 < j →
        ¬ D.Adj (R[i]'hi) (R[j]'hj)) := by
  let t : ℕ := R.length
  have ht0 : 0 < t := by omega
  let r₀ : V := R[0]'ht0
  let r₁ : V := R[t - 1]'(by omega)
  have hr₀_eq : R.head hRne = r₀ := List.head_eq_getElem_zero hRne
  refine ⟨?_, ?_, ?_⟩
  · intro x hx j hj hj0 hxj
    let L : List V := R.drop j
    have hLne : L ≠ [] := List.ne_nil_of_length_pos (by simp [L]; omega)
    have hLhead : L.head hLne = R[j]'hj := by simp [L, List.head_drop]
    have hLlast : L.getLast hLne = R.getLast hRne := by simp [L, List.getLast_drop hLne]
    exact not_exists_path_shortcut hS2 hSsc hSmax hLne (hRchain.drop j) hx hb
      (hLhead ▸ hxj) (hLlast ▸ hRb) (w₀ := R[j]'hj)
      (hLhead ▸ List.head_mem hLne) ((hRmem _).mp (List.getElem_mem hj))
      (z₀ := r₀) ((hRmem _).mp (List.getElem_mem ht0)) fun hzL ↦ by
        obtain ⟨m, hm, hm_eq⟩ := List.getElem_of_mem hzL
        have hm' : m < L.length := hm
        simp only [L, List.getElem_drop] at hm_eq
        have hidx := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hRnd)
          (a₁ := ⟨j + m, by simp only [L, List.length_drop] at hm'; omega⟩)
          (a₂ := ⟨0, ht0⟩) (by simpa [r₀] using hm_eq))
        omega
  · intro i hi hit y hy hiy
    let L : List V := R.take (i + 1)
    have hLne : L ≠ [] := List.ne_nil_of_length_pos (by simp [L]; omega)
    have hLhead : L.head hLne = R.head hRne := by
      rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [L]
    have hLlast : L.getLast hLne = R[i]'hi := by
      rw [List.getLast_eq_getElem]
      have hLlen : L.length = i + 1 := by simp [L]; omega
      simp [L, hLlen]
    exact not_exists_path_shortcut hS2 hSsc hSmax hLne (hRchain.take (i + 1)) ha hy
      (hLhead ▸ haR) (hLlast ▸ hiy) (w₀ := R[i]'hi)
      (hLlast ▸ List.getLast_mem hLne) ((hRmem _).mp (List.getElem_mem hi))
      (z₀ := r₁) ((hRmem _).mp (List.getElem_mem (by omega : t - 1 < t))) fun hzL ↦ by
        obtain ⟨m, hm, hm_eq⟩ := List.getElem_of_mem hzL
        have hm' : m < i + 1 := by simp only [L, List.length_take] at hm; omega
        simp only [L, List.getElem_take] at hm_eq
        have hidx := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hRnd)
          (a₁ := ⟨m, by omega⟩) (a₂ := ⟨t - 1, by omega⟩) (by simpa [r₁] using hm_eq))
        omega
  · intro i j hi hj hij h_adj
    let A : List V := R.take (i + 1)
    let B : List V := R.drop j
    let L : List V := A ++ B
    have hAne : A ≠ [] := List.ne_nil_of_length_pos (by simp [A]; omega)
    have hBne : B ≠ [] := List.ne_nil_of_length_pos (by simp [B]; omega)
    have hLne : L ≠ [] := List.append_ne_nil_of_left_ne_nil hAne B
    have hLchain : L.IsChain D.Adj := by
      rw [List.isChain_append]
      refine ⟨hRchain.take (i + 1), hRchain.drop j, fun u hu v hv ↦ ?_⟩
      have hu' : u = R[i]'hi := by
        rw [List.getLast?_eq_some_getLast hAne, Option.mem_def, Option.some.injEq] at hu
        rw [← hu, List.getLast_eq_getElem]
        have hAlen : A.length = i + 1 := by simp [A]; omega
        simp [A, hAlen]
      have hv' : v = R[j]'hj := by
        rw [List.head?_eq_some_head hBne, Option.mem_def, Option.some.injEq] at hv
        rw [← hv, List.head_drop]
      rw [hu', hv']; exact h_adj
    have hLhead : L.head hLne = R.head hRne := by
      rw [List.head_append_of_ne_nil hAne, List.head_eq_getElem_zero, List.head_eq_getElem_zero]
      simp [A]
    have hLlast : L.getLast hLne = R.getLast hRne := by
      have hlastA : (A ++ B).getLast hLne = B.getLast hBne :=
        List.getLast_append_of_ne_nil hLne hBne
      simpa [L, B, List.getLast_drop hBne] using hlastA
    have hr₀L : r₀ ∈ L := hr₀_eq ▸ hLhead ▸ List.head_mem hLne
    exact not_exists_path_shortcut hS2 hSsc hSmax hLne hLchain ha hb
      (hLhead ▸ haR) (hLlast ▸ hRb) hr₀L ((hRmem _).mp (List.getElem_mem ht0))
      (z₀ := R[i + 1]'(by omega)) ((hRmem _).mp (List.getElem_mem (by omega : i + 1 < t)))
      fun hzL ↦ by
        rw [List.mem_append] at hzL
        rcases hzL with hzA | hzB
        · obtain ⟨m, hm, hm_eq⟩ := List.getElem_of_mem hzA
          have hm' : m < i + 1 := by simp only [A, List.length_take] at hm; omega
          simp only [A, List.getElem_take] at hm_eq
          have hidx := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hRnd)
            (a₁ := ⟨m, by omega⟩) (a₂ := ⟨i + 1, by omega⟩) hm_eq)
          omega
        · obtain ⟨m, hm, hm_eq⟩ := List.getElem_of_mem hzB
          have hm' : m < B.length := hm
          simp only [B, List.getElem_drop] at hm_eq
          have hidx := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hRnd)
            (a₁ := ⟨j + m, by simp only [B, List.length_drop] at hm'; omega⟩)
            (a₂ := ⟨i + 1, by omega⟩) hm_eq)
          omega

private lemma extra_arcCount_le [Fintype V] [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    {k : ℕ} (heg : (k : ℕ∞) < D.egirth) (hloop : D.IsLoopless) {S : Finset V} (hS2 : 2 ≤ S.card)
    (hSsc : (D.induce (S : Set V)).IsStronglyConnected)
    (hSmax : ∀ S' : Finset V, 2 ≤ S'.card → S'.card < Fintype.card V →
      (D.induce (S' : Set V)).IsStronglyConnected → S'.card ≤ S.card)
    {R : List V} (hRne : R ≠ []) {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hRnd : R.Nodup) (hRchain : R.IsChain D.Adj) (hRmem : ∀ w, w ∈ R ↔ w ∉ S)
    (haR : D.Adj a (R.head hRne)) (hRb : D.Adj (R.getLast hRne) b) (ht2 : 2 ≤ R.length) :
    #{p : V × V | D.Adj p.1 p.2 ∧ (p.1 ∉ S ∨ p.2 ∉ S)} ≤
      #(S.filter fun x ↦ D.Adj x (R[0]'(by omega))) +
      #(S.filter fun y ↦ D.Adj (R[R.length - 1]'(by omega)) y) +
      (R.length - 1) + (R.length - k + 1).choose 2 := by
  let t : ℕ := R.length
  have ht0 : 0 < t := by omega
  let r₀ : V := R[0]'ht0
  let r₁ : V := R[t - 1]'(by omega)
  obtain ⟨not_adj_S_R, not_adj_R_S, not_adj_R_lt⟩ := not_adj_compl_path_of_maximal
    hS2 hSsc hSmax hRne ha hb hRnd hRchain hRmem haR hRb ht2
  have le_of_adj_R_gt : ∀ i j : ℕ, (hi : i < t) → (hj : j < t) → j < i →
      D.Adj (R[i]'hi) (R[j]'hj) → j + k ≤ i := by
    intro i j hi hj hji hadj
    have hed : D.edist (R[j]'hj) (R[i]'hi) ≤ (i - j : ℕ) :=
      edist_le_sub_of_isChain hRchain hji.le hi
    have heg_le := (heg.trans_le (egirth_le_one_add_edist_of_adj hadj)).trans_le
      (add_le_add le_rfl hed)
    have hnat : k < 1 + (i - j) := by exact_mod_cast heg_le
    omega
  let X : Finset V := S.filter fun x ↦ D.Adj x r₀
  let Y : Finset V := S.filter fun y ↦ D.Adj r₁ y
  let F₁ : Finset (V × V) := X ×ˢ {r₀}
  let F₂ : Finset (V × V) := {r₁} ×ˢ Y
  let F₃ : Finset (V × V) := (Finset.univ : Finset (Fin (t - 1))).image
    fun m ↦ (R[m.val]'(by omega), R[m.val + 1]'(by omega))
  let B : Finset (Fin t × Fin t) := Finset.univ.filter fun q ↦ q.2.val + k ≤ q.1.val
  let F₄ : Finset (V × V) := B.image fun q ↦ (R[q.1.val]'q.1.isLt, R[q.2.val]'q.2.isLt)
  have hsub : (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 ∧ (p.1 ∉ S ∨ p.2 ∉ S)) ⊆
      F₁ ∪ F₂ ∪ F₃ ∪ F₄ := by
    intro ⟨v, w⟩ hvw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvw
    rcases hvw with ⟨hadj, hnotS⟩
    by_cases hvS : v ∈ S <;> by_cases hwS : w ∈ S
    · exact (hnotS.elim (fun h ↦ h hvS) (fun h ↦ h hwS)).elim
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hRmem w).mpr hwS)
      have hj0 : j = 0 := by
        by_contra hne; exact not_adj_S_R v hvS j hj (Nat.pos_of_ne_zero hne) hadj
      subst hj0
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hvS, hadj⟩, Finset.mem_singleton_self _⟩)))
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hRmem v).mpr hvS)
      have hi1 : i = t - 1 := by
        by_contra hne; exact not_adj_R_S i hi (by omega) w hwS hadj
      subst hi1
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr ⟨hwS, hadj⟩⟩)))
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hRmem v).mpr hvS)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hRmem w).mpr hwS)
      rcases lt_trichotomy i j with hij | rfl | hij
      · have hj_eq : j = i + 1 := by
          by_contra hne; exact not_adj_R_lt i j hi hj (by omega) hadj
        subst hj_eq
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, rfl⟩))
      · exact (hloop.not_adj_self _ hadj).elim
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(⟨i, hi⟩, ⟨j, hj⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_adj_R_gt i j hi hj hij hadj⟩, rfl⟩)
  calc
    #{p : V × V | D.Adj p.1 p.2 ∧ (p.1 ∉ S ∨ p.2 ∉ S)}
        ≤ #(F₁ ∪ F₂ ∪ F₃ ∪ F₄) := Finset.card_le_card hsub
    _ ≤ #F₁ + #F₂ + #F₃ + #F₄ := by
      have h1 := Finset.card_union_le (F₁ ∪ F₂ ∪ F₃) F₄
      have h2 := Finset.card_union_le (F₁ ∪ F₂) F₃
      have h3 := Finset.card_union_le F₁ F₂
      omega
    _ ≤ #X + #Y + (t - 1) + (t - k + 1).choose 2 := by
      have hc1 : #F₁ = #X := by simp [F₁]
      have hc2 : #F₂ = #Y := by simp [F₂]
      have hc3 : #F₃ ≤ t - 1 := by
        simpa [F₃] using Finset.card_image_le
          (s := (Finset.univ : Finset (Fin (t - 1))))
          (f := fun m : Fin (t - 1) ↦ (R[m.val]'(by omega), R[m.val + 1]'(by omega)))
      have hc4 : #F₄ ≤ (t - k + 1).choose 2 := by
        simpa [F₄, B, card_pairs_add_le t k] using Finset.card_image_le (s := B)
          (f := fun q : Fin t × Fin t ↦ (R[q.1.val]'q.1.isLt, R[q.2.val]'q.2.isLt))
      omega

private lemma exists_dist_eq_on_walk {D : Digraph V} (d : V → ℕ)
    (hstep : ∀ ⦃a b : V⦄, D.Adj a b → d b ≤ d a + 1) :
    ∀ {u v : V}, TauCeti.ArrowWalk D.AdjHom u v →
      ∀ j : ℕ, d u ≤ j → j ≤ d v → ∃ w : V, d w = j
  | u, _, @Quiver.Path.nil _ .(_) _, j, h1, h2 => ⟨u, (le_antisymm h2 h1).symm⟩
  | u, _, @Quiver.Path.cons _ .(_) _ a b q e, j, h1, h2 => by
    by_cases hja : j ≤ d a
    · exact exists_dist_eq_on_walk d hstep q j h1 hja
    · have hle : d b ≤ d a + 1 := hstep e.down
      exact ⟨b, by omega⟩

private lemma card_add_card_le_of_lt_k {D : Digraph V}
    [DecidableRel D.Adj] {k : ℕ} (heg : (k : ℕ∞) < D.egirth) {S : Finset V}
    (hSsc : (D.induce (S : Set V)).IsStronglyConnected)
    {R : List V} (hRchain : R.IsChain D.Adj) (ht2 : 2 ≤ R.length) (htk : R.length < k)
    (hXne : (S.filter fun x ↦ D.Adj x (R[0]'(by omega))).Nonempty)
    (hYne : (S.filter fun y ↦ D.Adj (R[R.length - 1]'(by omega)) y).Nonempty) :
    #(S.filter fun x ↦ D.Adj x (R[0]'(by omega))) +
      #(S.filter fun y ↦ D.Adj (R[R.length - 1]'(by omega)) y) + (k - R.length - 1) ≤ S.card := by
  classical
  let t : ℕ := R.length
  have ht0 : 0 < t := by omega
  let r₀ : V := R[0]'ht0
  let r₁ : V := R[t - 1]'(by omega)
  let D_S : Digraph ↥(S : Set V) := D.induce (S : Set V)
  let X_S : Finset ↥(S : Set V) := Finset.univ.filter fun x ↦ D.Adj x.1 r₀
  let Y_S : Finset ↥(S : Set V) := Finset.univ.filter fun y ↦ D.Adj r₁ y.1
  have hXcard : #X_S = #(S.filter fun x ↦ D.Adj x r₀) := by
    refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ?_)
    · simp only [X_S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp x.2, hx⟩
    · simp only [Finset.mem_filter] at hx
      exact ⟨⟨x, Finset.mem_coe.mpr hx.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩, rfl⟩
  have hYcard : #Y_S = #(S.filter fun y ↦ D.Adj r₁ y) := by
    refine Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ?_)
    · simp only [Y_S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp y.2, hy⟩
    · simp only [Finset.mem_filter] at hy
      exact ⟨⟨y, Finset.mem_coe.mpr hy.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩, rfl⟩
  have hX_Sne : X_S.Nonempty := by
    obtain ⟨x, hx⟩ := hXne; simp only [Finset.mem_filter] at hx
    exact ⟨⟨x, Finset.mem_coe.mpr hx.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩⟩
  have hY_Sne : Y_S.Nonempty := by
    obtain ⟨y, hy⟩ := hYne; simp only [Finset.mem_filter] at hy
    exact ⟨⟨y, Finset.mem_coe.mpr hy.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩⟩
  let dY : ↥(S : Set V) → ℕ := fun z ↦ Y_S.inf' hY_Sne (fun y ↦ D_S.dist y z)
  have hdY_Y : ∀ y ∈ Y_S, dY y = 0 := fun y hy ↦ Nat.eq_zero_of_le_zero
    ((Finset.inf'_le (f := fun w ↦ D_S.dist w y) hy).trans_eq (D_S.dist_self y))
  have hed_R : D.edist r₀ r₁ ≤ ((t - 1 : ℕ) : ℕ∞) := by
    simpa [r₀, r₁] using edist_le_sub_of_isChain hRchain (Nat.zero_le (t - 1)) (by omega)
  have hdY_X : ∀ x ∈ X_S, k - t ≤ dY x := by
    intro x hx
    simp only [X_S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.le_inf'_iff]
    intro y hy
    simp only [Y_S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    let ι : D_S.Hom D := ⟨Subtype.val, fun hadj ↦ induce_adj.mp hadj⟩
    have hDyx : D.edist y.1 x.1 ≤ D_S.dist y x := by
      rw [hSsc.natCast_dist_eq_edist y x]; exact ι.edist_le y x
    have hD_r₀x : D.edist r₀ x.1 ≤ ((t + D_S.dist y x : ℕ) : ℕ∞) := by
      calc
        D.edist r₀ x.1 ≤ D.edist r₀ r₁ + D.edist r₁ x.1 := D.edist_triangle _ _ _
        _ ≤ D.edist r₀ r₁ + (D.edist r₁ y.1 + D.edist y.1 x.1) :=
          add_le_add le_rfl (D.edist_triangle r₁ y.1 x.1)
        _ ≤ ((t - 1 : ℕ) : ℕ∞) + (1 + (D_S.dist y x : ℕ∞)) :=
          add_le_add hed_R (add_le_add (edist_le_of_adj hy) hDyx)
        _ = ((t + D_S.dist y x : ℕ) : ℕ∞) := by norm_cast; omega
    have heg_lt := (heg.trans_le (egirth_le_one_add_edist_of_adj hx)).trans_le
      (add_le_add le_rfl hD_r₀x)
    have hnat : k < 1 + (t + D_S.dist y x) := by exact_mod_cast heg_lt
    omega
  have hdY_step : ∀ ⦃a b : ↥(S : Set V)⦄, D_S.Adj a b → dY b ≤ dY a + 1 := by
    intro a b hab
    obtain ⟨y₀, hy₀, hdy₀⟩ := Finset.exists_mem_eq_inf' hY_Sne (fun y ↦ D_S.dist y a)
    calc
      dY b ≤ D_S.dist y₀ b := Finset.inf'_le (f := fun y ↦ D_S.dist y b) hy₀
      _ ≤ D_S.dist y₀ a + D_S.dist a b := hSsc.dist_triangle y₀ a b
      _ ≤ dY a + 1 := add_le_add hdy₀.symm.le (hSsc.dist_le_of_adj hab)
  let g : ℕ → Finset ↥(S : Set V) := fun j ↦
    if j = 0 then Y_S else if j < k - t then Finset.univ.filter fun w ↦ dY w = j else X_S
  have hdisj : ((Finset.range (k - t + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint g := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    change Disjoint (g i) (g j)
    rw [Finset.disjoint_left]
    intro w hwi hwj
    have hval : ∀ {m : ℕ}, m < k - t + 1 → w ∈ g m →
        (m = 0 ∧ dY w = 0) ∨ (1 ≤ m ∧ m < k - t ∧ dY w = m) ∨ (m = k - t ∧ k - t ≤ dY w) := by
      intro m hm hwm
      by_cases hm0 : m = 0
      · subst hm0; simp only [g, ↓reduceIte] at hwm; exact .inl ⟨rfl, hdY_Y w hwm⟩
      · by_cases hmlt : m < k - t
        · simp only [g, hm0, hmlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hwm
          exact .inr (.inl ⟨by omega, hmlt, hwm⟩)
        · simp only [g, hm0, hmlt, ↓reduceIte] at hwm
          exact .inr (.inr ⟨by omega, hdY_X w hwm⟩)
    rcases hval hi hwi with ⟨rfl, hdi⟩ | ⟨_, hilt, hdi⟩ | ⟨rfl, hdi⟩ <;>
      rcases hval hj hwj with ⟨rfl, hdj⟩ | ⟨_, hjlt, hdj⟩ | ⟨rfl, hdj⟩ <;> omega
  have hsum_le : ∑ j ∈ Finset.range (k - t + 1), #(g j) ≤ S.card := by
    rw [← Finset.card_biUnion hdisj]
    simpa [Fintype.card_coe] using Finset.card_le_univ ((Finset.range (k - t + 1)).biUnion g)
  obtain ⟨x₀, hx₀⟩ := hX_Sne
  obtain ⟨y₀, hy₀⟩ := hY_Sne
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hSsc y₀ x₀)
  have hmid : k - t - 1 ≤ ∑ j ∈ Finset.Ico 1 (k - t), #(g j) := by
    calc
      k - t - 1 = ∑ _j ∈ Finset.Ico 1 (k - t), 1 := by simp
      _ ≤ ∑ j ∈ Finset.Ico 1 (k - t), #(g j) := Finset.sum_le_sum fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        have hj0 : j ≠ 0 := by omega
        simp only [g, hj0, hj.2, ↓reduceIte]
        obtain ⟨w, hw⟩ := exists_dist_eq_on_walk dY hdY_step p j
          (by rw [hdY_Y y₀ hy₀]; exact Nat.zero_le j) (by have := hdY_X x₀ hx₀; omega)
        exact Finset.one_le_card.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  have h0 : #(g 0) = #Y_S := by simp [g]
  have hlast : #(g (k - t)) = #X_S := by
    have hne : k - t ≠ 0 := by omega
    simp [g, hne]
  have hsplit : ∑ j ∈ Finset.range (k - t + 1), #(g j) =
      #(g 0) + (∑ j ∈ Finset.Ico 1 (k - t), #(g j)) + #(g (k - t)) := by
    rw [Finset.sum_range_succ, add_assoc]
    have hrange : Finset.range (k - t) = insert 0 (Finset.Ico 1 (k - t)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    ring
  rw [hsplit, h0, hlast, hXcard, hYcard] at hsum_le
  change #(S.filter fun x ↦ D.Adj x r₀) + #(S.filter fun y ↦ D.Adj r₁ y) + (k - t - 1) ≤ S.card
  omega

private lemma bghs_alg_lt (s t k : ℤ) (ht : 2 ≤ t) (hks : k + 1 ≤ s) :
    s ^ 2 + (3 - 2 * k) * s + k ^ 2 - k - 2 + 2 * (s - k + 2 * t) ≤
      (s + t) ^ 2 + (3 - 2 * k) * (s + t) + k ^ 2 - k - 2 := by
  have hdiff : (s + t) ^ 2 + (3 - 2 * k) * (s + t) + k ^ 2 - k - 2 -
      (s ^ 2 + (3 - 2 * k) * s + k ^ 2 - k - 2 + 2 * (s - k + 2 * t)) =
      (t - 1) * (2 * s + t - 2 * k) := by ring
  have hp : 0 ≤ (t - 1) * (2 * s + t - 2 * k) := mul_nonneg (by omega) (by omega)
  linarith

private lemma bghs_alg_ge (s t k : ℤ) (hk : 2 ≤ k) (hks : k + 1 ≤ s) (hkt : k ≤ t) :
    s ^ 2 + (3 - 2 * k) * s + k ^ 2 - k - 2 + (4 * s + 2 * (t - 1) + (t - k + 1) * (t - k)) ≤
      (s + t) ^ 2 + (3 - 2 * k) * (s + t) + k ^ 2 - k - 2 := by
  have hdiff : (s + t) ^ 2 + (3 - 2 * k) * (s + t) + k ^ 2 - k - 2 -
      (s ^ 2 + (3 - 2 * k) * s + k ^ 2 - k - 2 +
        (4 * s + 2 * (t - 1) + (t - k + 1) * (t - k))) =
      2 * (s - (k + 1)) * (t - 2) + 2 * (k + 1) * (t - k) + (k - 2) * (k + 1) := by ring
  have hp1 : 0 ≤ (s - (k + 1)) * (t - 2) := mul_nonneg (by omega) (by omega)
  have hp2 : 0 ≤ (k + 1) * (t - k) := mul_nonneg (by omega) (by omega)
  have hp3 : 0 ≤ (k - 2) * (k + 1) := mul_nonneg (by omega) (by omega)
  linarith

private lemma extra_arcCount_le_of_compl_singleton [Fintype V] [DecidableEq V] {D : Digraph V}
    [DecidableRel D.Adj] {S : Finset V} {u : V} (hu : Finset.univ \ S = {u}) :
    #{p : V × V | D.Adj p.1 p.2 ∧ (p.1 ∉ S ∨ p.2 ∉ S)} ≤ D.outDegree u + D.inDegree u := by
  rw [outDegree_eq_card_filter, inDegree_eq_card_filter]
  let A₁ : Finset (V × V) := (Finset.univ.filter fun w ↦ D.Adj u w).image fun w ↦ (u, w)
  let A₂ : Finset (V × V) := (Finset.univ.filter fun v ↦ D.Adj v u).image fun v ↦ (v, u)
  have hsub : (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 ∧ (p.1 ∉ S ∨ p.2 ∉ S)) ⊆
      A₁ ∪ A₂ := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hu_mem : ∀ w : V, w ∉ S → w = u := fun w hw ↦ by
      have hmem : w ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩
      rw [hu, Finset.mem_singleton] at hmem; exact hmem
    rcases hp.2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hu_mem p.1 h1) ▸ hp.1⟩,
          Prod.ext (hu_mem p.1 h1).symm rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hu_mem p.2 h2) ▸ hp.1⟩,
          Prod.ext rfl (hu_mem p.2 h2).symm⟩)
  calc
    #{p : V × V | D.Adj p.1 p.2 ∧ (p.1 ∉ S ∨ p.2 ∉ S)}
        ≤ #(A₁ ∪ A₂) := Finset.card_le_card hsub
    _ ≤ #A₁ + #A₂ := Finset.card_union_le A₁ A₂
    _ ≤ #{w : V | D.Adj u w} + #{v : V | D.Adj v u} :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le

private lemma bghs_ind (k : ℕ) (hk : 2 ≤ k) :
    ∀ (n : ℕ) (V : Type*) [Fintype V] (D : Digraph V),
      Fintype.card V = n → D.IsStronglyConnected → (k : ℕ∞) < D.egirth →
        2 * (D.arcCount : ℤ) ≤
          (n : ℤ) ^ 2 + (3 - 2 * (k : ℤ)) * n + (k : ℤ) ^ 2 - k - 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ D hn hsc heg
    have hloop : D.IsLoopless := one_lt_egirth_iff_isLoopless.mp
      ((by exact_mod_cast (by omega : 1 < k) : (1 : ℕ∞) < k).trans heg)
    by_cases hn1 : n ≤ 1
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hD : D = ⊥ := by
        ext u v
        exact iff_of_false (fun hadj ↦ hloop.ne_of_adj hadj (Subsingleton.elim u v)) False.elim
      rw [hD, arcCount_bot]
      have hk_int : (2 : ℤ) ≤ k := by exact_mod_cast hk
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
      · have hp : 0 ≤ ((k : ℤ) - 2) * ((k : ℤ) + 1) := mul_nonneg (by omega) (by omega)
        simp only [Nat.cast_zero, mul_zero, add_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true]
        linarith
      · have hp : 0 ≤ ((k : ℤ) - 1) * ((k : ℤ) - 2) := mul_nonneg (by omega) (by omega)
        simp only [Nat.cast_one, mul_one, one_pow, Nat.cast_zero, mul_zero]
        linarith
    have hn2 : 2 ≤ n := by omega
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hkn : k + 1 ≤ n := hn ▸ hsc.card_ge_succ_of_lt_egirth heg
    have heg_le : D.egirth ≤ n := hn ▸ hsc.egirth_le_card
    by_cases heg_eq : D.egirth = (n : ℕ∞)
    · have harc : D.arcCount ≤ n := hn ▸ arcCount_le_card_of_egirth_eq_card (by omega) (hn ▸ heg_eq)
      have h1 : (D.arcCount : ℤ) ≤ n := by exact_mod_cast harc
      have hkn_int : (k : ℤ) + 1 ≤ n := by exact_mod_cast hkn
      have hprod : 0 ≤ ((n : ℤ) - k - 1) * ((n : ℤ) - k + 2) := mul_nonneg (by omega) (by omega)
      nlinarith
    have heg_lt : D.egirth < n := lt_of_le_of_ne heg_le heg_eq
    classical
    obtain ⟨S₀, hS₀2, hS₀n, hS₀sc⟩ := exists_proper_induce_isStronglyConnected hk heg (hn ▸ heg_lt)
    let P : Finset (Finset V) := Finset.univ.filter fun S ↦
      2 ≤ S.card ∧ S.card < n ∧ (D.induce (S : Set V)).IsStronglyConnected
    have hPne : P.Nonempty :=
      ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀2, hn ▸ hS₀n, hS₀sc⟩⟩
    obtain ⟨S, hSP, hSmax_mem⟩ := Finset.exists_max_image P Finset.card hPne
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hSP
    rcases hSP with ⟨hS2, hSn, hSsc⟩
    have hSmax : ∀ S' : Finset V, 2 ≤ S'.card → S'.card < Fintype.card V →
        (D.induce (S' : Set V)).IsStronglyConnected → S'.card ≤ S.card :=
      fun S' h1 h2 h3 ↦ hSmax_mem S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hn ▸ h2, h3⟩)
    let s : ℕ := S.card
    let t : ℕ := (Finset.univ \ S).card
    have hst : s + t = n := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) S
      simp only [Finset.univ_inter, Finset.card_univ] at this
      omega
    have ht1 : 1 ≤ t := by omega
    have heg_S : (k : ℕ∞) < (D.induce (S : Set V)).egirth :=
      heg.trans_le (D.egirth_le_egirth_induce (S : Set V))
    have hnt_S : Nontrivial (S : Set V) := Fintype.one_lt_card_iff_nontrivial.mp
      (by simpa [Fintype.card_coe] using Nat.lt_of_lt_of_le (by decide) hS2)
    have hks : k + 1 ≤ s := by
      simpa [Fintype.card_coe] using
        @IsStronglyConnected.card_ge_succ_of_lt_egirth _ _ hnt_S _ _ hSsc heg_S
    have hIH := ih s hSn (S : Set V) (D.induce (S : Set V)) (by simp [s]) hSsc heg_S
    have harc_total := arcCount_eq_induce_add D S
    by_cases ht_eq : t = 1
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp ht_eq
      have hdeg := hn ▸ hsc.outDegree_add_inDegree_le_of_lt_egirth hk heg u
      have harc_extra := extra_arcCount_le_of_compl_singleton (D := D) hu
      have h_eq : n = s + 1 := by omega
      have h1 : (D.arcCount : ℤ) ≤ ((D.induce (S : Set V)).arcCount : ℤ) + (s + 2 - k) := by
        have : D.arcCount ≤ (D.induce (S : Set V)).arcCount + (n - k + 1) := by omega
        have hk_n : k ≤ n := by omega
        zify [hk_n] at this
        have hns : (n : ℤ) = (s : ℤ) + 1 := by exact_mod_cast h_eq
        linarith
      have hns : (n : ℤ) = (s : ℤ) + 1 := by exact_mod_cast h_eq
      rw [hns]; linarith
    have ht2 : 2 ≤ t := by omega
    obtain ⟨R, hRne, a, b, haS, hbS, hRnd, hRchain, hRmem, haR, hRb⟩ :=
      exists_path_cover_compl_of_maximal hsc hS2 (hn ▸ hSn) hSsc (hn ▸ hSmax)
    have hRt : R.length = t := by
      have hfin : R.toFinset = Finset.univ \ S := by ext w; simp [List.mem_toFinset, hRmem]
      rw [← List.toFinset_card_of_nodup hRnd, hfin]
    have hht2 : 2 ≤ R.length := hRt ▸ ht2
    have harc_extra := extra_arcCount_le heg hloop hS2 hSsc (hn ▸ hSmax) hRne haS hbS hRnd
      hRchain hRmem haR hRb hht2
    have harc_extra' : #{p : V × V | D.Adj p.1 p.2 ∧ (p.1 ∉ S ∨ p.2 ∉ S)} ≤
        #(S.filter fun x ↦ D.Adj x (R[0]'(by omega))) +
        #(S.filter fun y ↦ D.Adj (R[R.length - 1]'(by omega)) y) +
        (t - 1) + (t - k + 1).choose 2 := by
      simpa [show R.length - 1 = t - 1 by omega, show R.length - k + 1 = t - k + 1 by omega] using
        harc_extra
    let X : Finset V := S.filter fun x ↦ D.Adj x (R[0]'(by omega))
    let Y : Finset V := S.filter fun y ↦ D.Adj (R[R.length - 1]'(by omega)) y
    have hn_int : (n : ℤ) = s + t := by exact_mod_cast hst.symm
    have hks_int : (k : ℤ) + 1 ≤ s := by exact_mod_cast hks
    by_cases htk : t < k
    · have hXne : X.Nonempty := ⟨a, Finset.mem_filter.mpr
        ⟨haS, by simpa [List.head_eq_getElem_zero] using haR⟩⟩
      have hYne : Y.Nonempty := ⟨b, Finset.mem_filter.mpr
        ⟨hbS, by simpa [List.getLast_eq_getElem] using hRb⟩⟩
      have hXY := card_add_card_le_of_lt_k heg hSsc hRchain hht2 (hRt ▸ htk) hXne hYne
      have hXY' : #X + #Y + (k - t - 1) ≤ s := by
        simpa [X, Y, show k - R.length - 1 = k - t - 1 by omega] using hXY
      have hch0 : (t - k + 1).choose 2 = 0 := by
        rw [Nat.sub_eq_zero_of_le htk.le, Nat.zero_add]; decide
      rw [hch0, Nat.add_zero] at harc_extra'
      have harc_extra'' : #{p : V × V | D.Adj p.1 p.2 ∧ (p.1 ∉ S ∨ p.2 ∉ S)} ≤ #X + #Y + (t - 1) :=
        harc_extra'
      have h_extra_le : D.arcCount + k ≤ (D.induce (S : Set V)).arcCount + s + 2 * t := by omega
      have h_extra_int : 2 * (D.arcCount : ℤ) ≤
          2 * ((D.induce (S : Set V)).arcCount : ℤ) + 2 * ((s : ℤ) - k + 2 * t) := by
        zify at h_extra_le; linarith
      have halg := bghs_alg_lt s t k (by exact_mod_cast ht2) hks_int
      rw [hn_int]; linarith
    · have hkt : k ≤ t := by omega
      have hXs : #X ≤ s := Finset.card_filter_le _ _
      have hYs : #Y ≤ s := Finset.card_filter_le _ _
      have hch : 2 * (t - k + 1).choose 2 = (t - k + 1) * (t - k) := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (t - k + 1)).two_dvd
      have h_extra_nat : 2 * D.arcCount ≤
          2 * (D.induce (S : Set V)).arcCount + 4 * s + 2 * (t - 1) + (t - k + 1) * (t - k) := by
        change #{p : V × V | D.Adj p.1 p.2 ∧ (p.1 ∉ S ∨ p.2 ∉ S)} ≤
          #X + #Y + (t - 1) + (t - k + 1).choose 2 at harc_extra'
        omega
      have h_extra_int : 2 * (D.arcCount : ℤ) ≤
          2 * ((D.induce (S : Set V)).arcCount : ℤ) + 4 * s + 2 * ((t : ℤ) - 1) +
            ((t : ℤ) - k + 1) * ((t : ℤ) - k) := by
        zify [ht1, hkt] at h_extra_nat; linarith
      have halg := bghs_alg_ge s t k (by exact_mod_cast hk) hks_int (by exact_mod_cast hkt)
      rw [hn_int]; linarith

/-- **Bermond–Germa–Heydemann–Sotteau (1980) theorem (`ℤ` form)**: if `2 ≤ k` and `D` is a
strongly connected finite digraph with `(k : ℕ∞) < D.egirth`, then
`2 * (D.arcCount : ℤ) ≤ (Fintype.card V : ℤ) ^ 2 + (3 - 2 * k) * Fintype.card V + k ^ 2 - k - 2`. -/
theorem IsStronglyConnected.two_mul_arcCount_le_of_lt_egirth [Fintype V] {D : Digraph V} {k : ℕ}
    (hk : 2 ≤ k) (hsc : D.IsStronglyConnected) (heg : (k : ℕ∞) < D.egirth) :
    2 * (D.arcCount : ℤ) ≤ (Fintype.card V : ℤ) ^ 2 + (3 - 2 * (k : ℤ)) * Fintype.card V +
      (k : ℤ) ^ 2 - k - 2 :=
  bghs_ind k hk (Fintype.card V) V D rfl hsc heg

/-- **Bermond–Germa–Heydemann–Sotteau (1980) theorem (underflow-free `ℕ` form)**: if `2 ≤ k` and
`D` is a strongly connected finite digraph with `(k : ℕ∞) < D.egirth`, then
`2 * D.arcCount + 2 * k * Fintype.card V + k + 2 ≤ Fintype.card V ^ 2 + 3 * Fintype.card V + k ^ 2`.
-/
theorem IsStronglyConnected.two_mul_arcCount_add_le_of_lt_egirth [Fintype V] {D : Digraph V}
    {k : ℕ} (hk : 2 ≤ k) (hsc : D.IsStronglyConnected) (heg : (k : ℕ∞) < D.egirth) :
    2 * D.arcCount + 2 * k * Fintype.card V + k + 2 ≤
      Fintype.card V ^ 2 + 3 * Fintype.card V + k ^ 2 := by
  have h := hsc.two_mul_arcCount_le_of_lt_egirth hk heg
  zify; linarith

/-- If `2 ≤ k`, `D` is strongly connected on a finite vertex type `V`, and
`Fintype.card V ^ 2 + (3 - 2 * k) * Fintype.card V + k ^ 2 - k ≤ 2 * D.arcCount`, then
`D.egirth ≤ k`. -/
theorem IsStronglyConnected.egirth_le_of_le_two_mul_arcCount [Fintype V] {D : Digraph V} {k : ℕ}
    (hk : 2 ≤ k) (hsc : D.IsStronglyConnected)
    (harc : (Fintype.card V : ℤ) ^ 2 + (3 - 2 * (k : ℤ)) * Fintype.card V + (k : ℤ) ^ 2 - k ≤
      2 * (D.arcCount : ℤ)) :
    D.egirth ≤ k := by
  by_contra! hlt
  have hle := hsc.two_mul_arcCount_le_of_lt_egirth hk hlt
  omega

private lemma two_dvd_bghs_numer (n k : ℤ) :
    2 ∣ n ^ 2 + (3 - 2 * k) * n + k ^ 2 - k := by
  rcases Int.even_or_odd n with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Int.even_or_odd k with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨2 * a ^ 2 + 3 * a - 4 * a * b + 2 * b ^ 2 - b, by ring⟩
  · exact ⟨2 * a ^ 2 + 3 * a - 4 * a * b - 2 * a + 2 * b ^ 2 + b, by ring⟩
  · exact ⟨2 * a ^ 2 + 5 * a + 2 - 4 * a * b - 2 * b + 2 * b ^ 2 - b, by ring⟩
  · exact ⟨2 * a ^ 2 + 5 * a + 2 - 4 * a * b - 2 * a - 2 * b + 2 * b ^ 2 + b - 1, by ring⟩

/-- If `2 ≤ k`, `D` is strongly connected on a finite vertex type `V`, and
`(Fintype.card V ^ 2 + (3 - 2 * k) * Fintype.card V + k ^ 2 - k) / 2 ≤ D.arcCount`, then
`D.egirth ≤ k`. -/
theorem IsStronglyConnected.egirth_le_of_div_two_le_arcCount [Fintype V] {D : Digraph V} {k : ℕ}
    (hk : 2 ≤ k) (hsc : D.IsStronglyConnected)
    (harc : ((Fintype.card V : ℤ) ^ 2 + (3 - 2 * (k : ℤ)) * Fintype.card V +
      (k : ℤ) ^ 2 - k) / 2 ≤ (D.arcCount : ℤ)) :
    D.egirth ≤ k := by
  obtain ⟨m, hm⟩ := two_dvd_bghs_numer (Fintype.card V : ℤ) (k : ℤ)
  rw [hm, Int.mul_ediv_cancel_left m (by decide)] at harc
  exact hsc.egirth_le_of_le_two_mul_arcCount hk (by rw [hm]; omega)

/-- If `2 ≤ k`, `D` is strongly connected on a finite vertex type `V`, and
`Fintype.card V ^ 2 + (3 - 2 * k) * Fintype.card V + k ^ 2 - k ≤ 2 * D.arcCount`, then `D`
contains a directed cycle of length at most `k` (`Digraph.HasDirectedCycleOfLengthLe`). -/
theorem IsStronglyConnected.hasDirectedCycleOfLengthLe_of_le_two_mul_arcCount [Fintype V]
    {D : Digraph V} {k : ℕ} (hk : 2 ≤ k) (hsc : D.IsStronglyConnected)
    (harc : (Fintype.card V : ℤ) ^ 2 + (3 - 2 * (k : ℤ)) * Fintype.card V + (k : ℤ) ^ 2 - k ≤
      2 * (D.arcCount : ℤ)) :
    D.HasDirectedCycleOfLengthLe k :=
  egirth_le_natCast_iff_hasDirectedCycleOfLengthLe.mp
    (hsc.egirth_le_of_le_two_mul_arcCount hk harc)

end BGHS

section ExtremalConstruction

/-- The Bermond–Germa–Heydemann–Sotteau extremal digraph `B(n, k)` on `Fin n`, having forward
arcs `(i, i + 1)` and backward arcs `(i, j)` whenever `j + k ≤ i`. -/
def bghsExtremalDigraph (n k : ℕ) : Digraph (Fin n) where
  Adj i j := i.val + 1 = j.val ∨ j.val + k ≤ i.val

/-- Definitional unfolding of `Digraph.bghsExtremalDigraph`. -/
lemma bghsExtremalDigraph_def (n k : ℕ) :
    bghsExtremalDigraph n k = ⟨fun i j : Fin n ↦ i.val + 1 = j.val ∨ j.val + k ≤ i.val⟩ := rfl

/-- Adjacency characterization for `Digraph.bghsExtremalDigraph`. -/
@[simp, grind =] theorem bghsExtremalDigraph_adj {n k : ℕ} (i j : Fin n) :
    (bghsExtremalDigraph n k).Adj i j ↔ i.val + 1 = j.val ∨ j.val + k ≤ i.val := .rfl

/-- Adjacency in `bghsExtremalDigraph n k` is decidable. -/
instance instDecidableRelBghsExtremalDigraphAdj (n k : ℕ) :
    DecidableRel (bghsExtremalDigraph n k).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + k ≤ i.val))

/-- For `1 ≤ k`, `bghsExtremalDigraph n k` is loopless. -/
theorem isLoopless_bghsExtremalDigraph {n k : ℕ} (hk : 1 ≤ k) :
    (bghsExtremalDigraph n k).IsLoopless := by
  intro i hi; rw [bghsExtremalDigraph_adj] at hi; omega

/-- For `2 ≤ k`, `bghsExtremalDigraph n k` is oriented (asymmetric). -/
theorem isOriented_bghsExtremalDigraph {n k : ℕ} (hk : 2 ≤ k) :
    (bghsExtremalDigraph n k).IsOriented := by
  intro i j hij hji; rw [bghsExtremalDigraph_adj] at hij hji; omega

/-- For `k + 1 ≤ n`, `bghsExtremalDigraph n k` is strongly connected. -/
theorem isStronglyConnected_bghsExtremalDigraph {n k : ℕ} (hkn : k + 1 ≤ n) :
    (bghsExtremalDigraph n k).IsStronglyConnected := by
  have hup : ∀ {a b : Fin n}, a.val ≤ b.val →
      ReflTransGen (bghsExtremalDigraph n k).Adj a b := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d generalizing a with
    | zero => exact Fin.ext (by omega) ▸ .refl
    | succ d ih =>
      let a' : Fin n := ⟨a.val + 1, by omega⟩
      have hadj : (bghsExtremalDigraph n k).Adj a a' := (bghsExtremalDigraph_adj _ _).mpr (.inl rfl)
      exact .head hadj (ih (a := a') (by dsimp [a']; omega))
  intro i j
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨n - 1, by omega⟩
  have hi_v₁ : ReflTransGen (bghsExtremalDigraph n k).Adj i v₁ :=
    hup (show i.val ≤ v₁.val by dsimp [v₁]; have := i.isLt; omega)
  have hv₁_v₀ : (bghsExtremalDigraph n k).Adj v₁ v₀ :=
    (bghsExtremalDigraph_adj _ _).mpr (.inr (by dsimp [v₀, v₁]; omega))
  have hv₀_j : ReflTransGen (bghsExtremalDigraph n k).Adj v₀ j := hup (Nat.zero_le _)
  exact (hi_v₁.tail hv₁_v₀).trans hv₀_j

private lemma bghsExtremalDigraph_walk_le {n k : ℕ} {u : Fin n} :
    ∀ {v : Fin n} (p : TauCeti.ArrowWalk (bghsExtremalDigraph n k).AdjHom u v),
      v.val ≤ u.val + p.length
  | _, @Quiver.Path.nil _ .(_) _ => Nat.le_add_right _ _
  | _, @Quiver.Path.cons _ .(_) _ a b q e => by
    have ih := bghsExtremalDigraph_walk_le q
    rcases (bghsExtremalDigraph_adj a b).mp e.down with h1 | h2 <;>
      · change b.val ≤ u.val + (TauCeti.ArrowWalk.length q + 1); omega

private lemma bghsExtremalDigraph_walk_eq_of_no_back {n k : ℕ} (hk : 1 ≤ k) {u : Fin n} :
    ∀ {v : Fin n} (p : TauCeti.ArrowWalk (bghsExtremalDigraph n k).AdjHom u v),
      (∀ a ∈ p.arrows, ¬ a.2.1.val + k ≤ a.1.val) → v.val = u.val + p.length
  | _, @Quiver.Path.nil _ .(_) _, _ => rfl
  | _, @Quiver.Path.cons _ .(_) _ a b q e, hno => by
    have hq : ∀ c ∈ TauCeti.ArrowWalk.arrows q, ¬ c.2.1.val + k ≤ c.1.val := fun c hc ↦
      hno c (by rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append]; exact .inl hc)
    have he : ¬ b.val + k ≤ a.val := hno ⟨a, b, e⟩
      (by rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]; exact .inr rfl)
    have h1 : a.val + 1 = b.val := ((bghsExtremalDigraph_adj a b).mp e.down).resolve_right he
    have ih := bghsExtremalDigraph_walk_eq_of_no_back hk q hq
    change b.val = u.val + (TauCeti.ArrowWalk.length q + 1)
    omega

/-- For `1 ≤ k`, every directed cycle in `bghsExtremalDigraph n k` has length strictly greater
than `k`, i.e., `(k : ℕ∞) < (bghsExtremalDigraph n k).egirth`. -/
theorem lt_egirth_bghsExtremalDigraph {n k : ℕ} (hk : 1 ≤ k) :
    (k : ℕ∞) < (bghsExtremalDigraph n k).egirth := by
  rw [lt_egirth_iff]
  intro v c hc
  have hpos : 0 < c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
  have hex : ∃ a ∈ c.arrows, a.2.1.val + k ≤ a.1.val := by
    by_contra! hno
    have heq := bghsExtremalDigraph_walk_eq_of_no_back hk c (fun a ha ↦ Nat.not_le.mpr (hno a ha))
    omega
  obtain ⟨⟨x, y, e⟩, ha, hback⟩ := hex
  dsimp only at hback
  obtain ⟨p₁, p₂, rfl⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
  have hlen_c : (p₁.comp (((TauCeti.ArrowWalk.nil x).cons e).comp p₂)).length =
      p₁.length + (1 + p₂.length) := by
    simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_comp, Quiver.Path.length_cons,
      Quiver.Path.length_nil]
  have hle : x.val ≤ y.val + (p₂.comp p₁).length := bghsExtremalDigraph_walk_le (p₂.comp p₁)
  have hlen_p : (p₂.comp p₁).length = p₂.length + p₁.length := by
    simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_comp]
  omega

/-- For `1 ≤ k` and `k + 1 ≤ n`, `(bghsExtremalDigraph n k).egirth = k + 1`. -/
theorem egirth_bghsExtremalDigraph {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    (bghsExtremalDigraph n k).egirth = k + 1 := by
  refine le_antisymm ?_ (Order.add_one_le_of_lt (lt_egirth_bghsExtremalDigraph hk))
  let C : (bghsExtremalDigraph n k).IndexedCycle (k + 1) :=
    { vertex := fun i ↦ ⟨i.val, by omega⟩
      injective := fun i j h ↦ Fin.ext (Fin.mk.inj h)
      adj_step := fun i ↦ by
        rw [bghsExtremalDigraph_adj]
        by_cases hi : i.val + 1 < k + 1
        · left; dsimp; rw [Nat.mod_eq_of_lt hi]
        · right; dsimp; have hieq : i.val = k := by omega
          rw [hieq, Nat.mod_self, Nat.zero_add] }
  exact_mod_cast egirth_le_natCast_iff_hasDirectedCycleOfLengthLe.mpr
    ⟨k + 1, by omega, le_rfl, ⟨C⟩⟩

/-- For `2 ≤ k` and `k + 1 ≤ n`, `bghsExtremalDigraph n k` has exact arc count
`(n - 1) + (n - k + 1).choose 2`. -/
theorem arcCount_bghsExtremalDigraph {n k : ℕ} (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    (bghsExtremalDigraph n k).arcCount = (n - 1) + (n - k + 1).choose 2 := by
  rw [arcCount_eq_card_filter]
  have hpart : (Finset.univ.filter fun p : Fin n × Fin n ↦ (bghsExtremalDigraph n k).Adj p.1 p.2) =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.val + 1 = p.2.val) ∪
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2.val + k ≤ p.1.val) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      bghsExtremalDigraph_adj]
  have hdisj : Disjoint
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.val + 1 = p.2.val)
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2.val + k ≤ p.1.val) := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
  rw [hpart, Finset.card_union_of_disjoint hdisj, card_pairs_add_le n k]
  congr 1
  rw [← Fintype.card_fin (n - 1), ← Finset.card_univ]
  refine (Finset.card_bij (fun i _ ↦ (⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)) ?_ ?_ ?_).symm
  · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · intro i₁ _ i₂ _ heq; exact Fin.ext (Fin.mk.inj (congrArg Prod.fst heq))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨⟨p.1.val, by have := p.2.isLt; omega⟩, Finset.mem_univ _,
      Prod.ext rfl (Fin.ext hp)⟩

/-- For `2 ≤ k` and `k + 1 ≤ n`, `bghsExtremalDigraph n k` attains equality in the
Bermond–Germa–Heydemann–Sotteau bound. -/
theorem two_mul_arcCount_bghsExtremalDigraph {n k : ℕ} (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    2 * ((bghsExtremalDigraph n k).arcCount : ℤ) =
      (n : ℤ) ^ 2 + (3 - 2 * (k : ℤ)) * n + (k : ℤ) ^ 2 - k - 2 := by
  rw [arcCount_bghsExtremalDigraph hk hkn]
  have hch : 2 * (n - k + 1).choose 2 = (n - k + 1) * (n - k) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - k + 1)).two_dvd
  have hnat : 2 * ((n - 1) + (n - k + 1).choose 2) = 2 * (n - 1) + (n - k + 1) * (n - k) := by
    omega
  have hn1 : 1 ≤ n := by omega
  have hkn' : k ≤ n := by omega
  calc
    2 * (((n - 1) + (n - k + 1).choose 2 : ℕ) : ℤ)
        = ((2 * ((n - 1) + (n - k + 1).choose 2) : ℕ) : ℤ) := by norm_cast
    _ = ((2 * (n - 1) + (n - k + 1) * (n - k) : ℕ) : ℤ) := congrArg Nat.cast hnat
    _ = (n : ℤ) ^ 2 + (3 - 2 * (k : ℤ)) * n + (k : ℤ) ^ 2 - k - 2 := by
      zify [hn1, hkn']; ring

end ExtremalConstruction

section Witnesses

/-- Active sharpness witness on `Fin 6`: `bghsExtremalDigraph 6 3` is strongly connected, has
extended digirth `4`, has `11` arcs, and attains equality in the BGHS bound (`22 = 22`). -/
theorem bghsExtremalDigraph_six_three_witness :
    (bghsExtremalDigraph 6 3).IsStronglyConnected ∧
      (bghsExtremalDigraph 6 3).egirth = 4 ∧
      (bghsExtremalDigraph 6 3).arcCount = 11 ∧
      2 * ((bghsExtremalDigraph 6 3).arcCount : ℤ) =
        (6 : ℤ) ^ 2 + (3 - 2 * (3 : ℤ)) * 6 + (3 : ℤ) ^ 2 - 3 - 2 := by
  have hsc := isStronglyConnected_bghsExtremalDigraph (n := 6) (k := 3) (by decide)
  have heg : (bghsExtremalDigraph 6 3).egirth = 4 :=
    (egirth_bghsExtremalDigraph (n := 6) (k := 3) (by decide) (by decide)).trans (by norm_num)
  have harc : (bghsExtremalDigraph 6 3).arcCount = 11 := by
    rw [arcCount_bghsExtremalDigraph (by decide) (by decide)]; decide
  have h2 : 2 * ((bghsExtremalDigraph 6 3).arcCount : ℤ) =
      (6 : ℤ) ^ 2 + (3 - 2 * (3 : ℤ)) * 6 + (3 : ℤ) ^ 2 - 3 - 2 :=
    two_mul_arcCount_bghsExtremalDigraph (by decide) (by decide)
  exact ⟨hsc, heg, harc, h2⟩

/-- Boundary sharpness witness at `k = 1`: `(⊤ : Digraph (Fin 4)).loopless` is strongly connected
and has extended digirth `2 > 1`, yet `2 * arcCount = 24 > 18`, demonstrating that `2 ≤ k` cannot
be dropped in the Bermond–Germa–Heydemann–Sotteau bound. -/
theorem loopless_top_fin_four_k_one_witness :
    ((⊤ : Digraph (Fin 4)).loopless).IsStronglyConnected ∧
      (1 : ℕ∞) < ((⊤ : Digraph (Fin 4)).loopless).egirth ∧
      ((⊤ : Digraph (Fin 4)).loopless).egirth = 2 ∧
      2 * (((⊤ : Digraph (Fin 4)).loopless).arcCount : ℤ) = 24 ∧
      (4 : ℤ) ^ 2 + (3 - 2 * (1 : ℤ)) * 4 + (1 : ℤ) ^ 2 - 1 - 2 = 18 := by
  let D : Digraph (Fin 4) := (⊤ : Digraph (Fin 4)).loopless
  have hsc : D.IsStronglyConnected := by
    intro u v
    rcases eq_or_ne u v with rfl | hne
    · exact .refl
    · exact .single ((loopless_adj ⊤ u v).mpr ⟨trivial, hne⟩)
  have heg : D.egirth = 2 := by
    refine le_antisymm ?_ (isLoopless_loopless ⊤).two_le_egirth
    let C : D.IndexedCycle 2 :=
      { vertex := fun i ↦ ⟨i.val, by omega⟩
        injective := fun i j h ↦ Fin.ext (Fin.mk.inj h)
        adj_step := fun i ↦ by
          rw [loopless_adj]; refine ⟨trivial, ?_⟩; fin_cases i <;> decide }
    exact_mod_cast egirth_le_natCast_iff_hasDirectedCycleOfLengthLe.mpr
      ⟨2, by decide, le_rfl, ⟨C⟩⟩
  have hlt : (1 : ℕ∞) < D.egirth := by rw [heg]; decide
  have harc : D.arcCount = 12 := by
    classical
    rw [arcCount_eq_card_filter]
    have hcard : #{p : Fin 4 × Fin 4 | p.1 ≠ p.2} = 12 := by decide
    simpa [D, loopless_adj] using hcard
  exact ⟨hsc, hlt, heg, by rw [harc]; decide, by decide⟩

end Witnesses

end Digraph
