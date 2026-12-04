/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ConnectivityTangle.Basic
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.PairCutCapacity

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Weighted Graphs, Edge-Connectivity Functions, and Clique Tangles

This module lifts `TauCeti.pairCutCapacity` from `Finset V` to `Set V`, defines the induced
pair-weight restriction and minimum active clique edge weight `PaperLib.minEdgeWeight`, defines the
candidate clique tangle `PaperLib.cliqueTangle`, and proves that every clique of size at least `2`
in the positive support graph `TauCeti.capacitySupport c` induces a `PaperLib.edgeConn c`-tangle of
order `(2 * (W.ncard : ℝ) ^ 2 / 9) * minEdgeWeight c W`, together with a `Fin 3` sharpness witness
showing that `2 / 9` cannot be replaced by any larger constant.

## Main declarations

* `PaperLib.edgeConn`, `PaperLib.edgeConn_def`, `PaperLib.edgeConn_empty`,
  `PaperLib.edgeConn_univ`, `PaperLib.edgeConn_compl`, `PaperLib.isConnectivityFn_edgeConn`,
  `PaperLib.edgeConn_eq_sum_ordered`, `PaperLib.edgeConn_eq_sum_indicator`:
  edge-connectivity function on `Set V`, connectivity axioms, and ordered double-sum formulas.
* `PaperLib.inducePairWeight`, `PaperLib.inducePairWeight_apply`,
  `PaperLib.edgeConn_induce_le`, `PaperLib.minEdgeWeight`,
  `PaperLib.minEdgeWeight_eq_one_of_no_edges`, `PaperLib.minEdgeWeight_pos`,
  `PaperLib.minEdgeWeight_le_of_mem`, `PaperLib.le_minEdgeWeight_of_isClique`,
  `PaperLib.minEdgeWeight_eq_of_forall_eq`, `PaperLib.minEdgeWeight_eq_one_of_forall_eq_one`:
  induced subgraph restriction, monotonicity under vertex restriction, and minimum positive edge
  weight on `capacitySupport c` within `W`.
* `PaperLib.cliqueTangle`, `PaperLib.cliqueTangle_def`, `PaperLib.mem_cliqueTangle_iff`,
  `PaperLib.isConnectivityTangle_cliqueTangle`:
  the clique tangle construction and main proof that `(2 / 9) * |W| ^ 2 * w_W` is a valid tangle
  order.
* `PaperLib.unitWeightK3`, `PaperLib.not_isConnectivityTangle_cliqueCandidate_fin_three`:
  sharpness witness on `K_3` showing that any threshold strictly above `2` violates (T.2).

## References

* B. Bollobás, *Modern Graph Theory*, Springer, 1998, doi:10.1007/978-1-4612-0619-4.
* N. Robertson and P. D. Seymour, *Graph minors. X. Obstructions to tree-decomposition*,
  J. Combin. Theory Ser. B 52 (1991), no. 2, 153–190, doi:10.1016/0095-8956(91)90061-n.
* B. A. Reed, *Tree Width and Tangles: A New Connectivity Measure and Some Applications*,
  in Surveys in Combinatorics, 1997, Cambridge Univ. Press, 87–162,
  doi:10.1017/cbo9780511662119.006.
-/

public section

open Finset

namespace PaperLib

open TauCeti (isSubmodular_def pairCutCapacity pairCutCapacity_def pairCutCapacity_compl
  pairCutCapacity_zero isSubmodular_pairCutCapacity capacitySupport capacitySupport_adj)

/-! ### 1. Edge-connectivity functions and ordered double sums -/

section EdgeConn

variable {V : Type*}

/-- The edge-connectivity function `edgeConn c : Set V → ℝ` of pair capacities `c : Sym2 V → ℝ`,
obtained by lifting `TauCeti.pairCutCapacity` to `Set V`. -/
noncomputable def edgeConn [Fintype V] (c : Sym2 V → ℝ) (S : Set V) : ℝ := by
  classical exact pairCutCapacity c S.toFinset

/-- Definitional expansion of `PaperLib.edgeConn`. -/
theorem edgeConn_def [Fintype V] (c : Sym2 V → ℝ) (S : Set V) [Fintype S] :
    edgeConn c S = pairCutCapacity c S.toFinset := by
  classical
  dsimp only [edgeConn]
  congr 1
  ext x
  simp

/-- `edgeConn c` vanishes on the empty set. -/
@[simp]
theorem edgeConn_empty [Fintype V] (c : Sym2 V → ℝ) : edgeConn c ∅ = 0 := by
  classical
  rw [edgeConn_def, Set.toFinset_empty, pairCutCapacity_def]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  induction p using Sym2.inductionOn with
  | _ x y => simp

/-- `edgeConn c` vanishes on the full vertex set. -/
@[simp]
theorem edgeConn_univ [Fintype V] (c : Sym2 V → ℝ) : edgeConn c Set.univ = 0 := by
  classical
  rw [edgeConn_def, Set.toFinset_univ, pairCutCapacity_def]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  induction p using Sym2.inductionOn with
  | _ x y => simp

/-- `edgeConn c` is invariant under set complementation. -/
@[simp]
theorem edgeConn_compl [Fintype V] (c : Sym2 V → ℝ) (S : Set V) :
    edgeConn c Sᶜ = edgeConn c S := by
  classical
  have htoFinset : Sᶜ.toFinset = (S.toFinset)ᶜ := by
    ext x
    simp
  rw [edgeConn_def, edgeConn_def, htoFinset, pairCutCapacity_compl]

/-- `edgeConn c` vanishes when `c = 0`. -/
@[simp]
theorem edgeConn_zero [Fintype V] : edgeConn (0 : Sym2 V → ℝ) = 0 := by
  funext S
  classical
  rw [edgeConn_def, pairCutCapacity_zero]
  rfl

/-- For pair capacities nonnegative off the diagonal, `PaperLib.edgeConn c` is a connectivity
function on `V`. -/
theorem isConnectivityFn_edgeConn [Fintype V] (c : Sym2 V → ℝ)
    (hc : ∀ u v, u ≠ v → 0 ≤ c s(u, v)) : IsConnectivityFn (edgeConn c) := by
  classical
  refine isConnectivityFn_of_isSymmSubmodular_of_map_empty ⟨edgeConn_compl c, ?_⟩
    (edgeConn_empty c)
  rw [isSubmodular_def]
  intro S T
  have hsub := (isSubmodular_pairCutCapacity c hc).apply S.toFinset T.toFinset
  have hunion : (S ∪ T).toFinset = S.toFinset ∪ T.toFinset := by
    ext x
    simp
  have hinter : (S ∩ T).toFinset = S.toFinset ∩ T.toFinset := by
    ext x
    simp
  rw [edgeConn_def, edgeConn_def, edgeConn_def, edgeConn_def, hunion, hinter]
  exact hsub

private lemma ordered_sum_pair_eq {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (S : Set V) [DecidablePred (· ∈ S)] {a b : V} (hab : a ≠ b) :
    (∑ u : V, ∑ v : V, if s(u, v) = s(a, b) ∧ u ∈ S ∧ v ∉ S then w u v else 0) =
      (if a ∈ S ∧ b ∉ S then w a b else 0) + (if b ∈ S ∧ a ∉ S then w b a else 0) := by
  have heq : ∀ u v : V,
      (if s(u, v) = s(a, b) ∧ u ∈ S ∧ v ∉ S then w u v else 0) =
        (if u = a ∧ v = b then if a ∈ S ∧ b ∉ S then w a b else 0 else 0) +
          (if u = b ∧ v = a then if b ∈ S ∧ a ∉ S then w b a else 0 else 0) := by
    intro u v
    by_cases h1 : u = a ∧ v = b
    · have h2 : ¬ (u = b ∧ v = a) := fun h ↦ hab (h1.1.symm.trans h.1)
      rcases h1 with ⟨rfl, rfl⟩
      simp [h2]
    · by_cases h2 : u = b ∧ v = a
      · rcases h2 with ⟨rfl, rfl⟩
        simp [h1, Sym2.eq_swap]
      · have hne : s(u, v) ≠ s(a, b) := by
          rw [ne_eq, Sym2.eq_iff]
          tauto
        simp [h1, h2, hne]
  simp_rw [heq, Finset.sum_add_distrib]
  congr 1
  · have hinner (u : V) :
        (∑ v : V, if u = a ∧ v = b then (if a ∈ S ∧ b ∉ S then w a b else 0) else 0) =
          if u = a then (if a ∈ S ∧ b ∉ S then w a b else 0) else 0 := by
      by_cases hu : u = a <;> simp [hu]
    simp_rw [hinner, Finset.sum_ite_eq']
    simp
  · have hinner (u : V) :
        (∑ v : V, if u = b ∧ v = a then (if b ∈ S ∧ a ∉ S then w b a else 0) else 0) =
          if u = b then (if b ∈ S ∧ a ∉ S then w b a else 0) else 0 := by
      by_cases hu : u = b <;> simp [hu]
    simp_rw [hinner, Finset.sum_ite_eq']
    simp

/-- Ordered double-sum formula for `edgeConn` of a symmetric vertex-pair weight `w`: each
crossing unordered pair `{u, v}` with `u ∈ S` and `v ∉ S` contributes `w u v` once. -/
theorem edgeConn_eq_sum_ordered [Fintype V] (w : V → V → ℝ) (hw_symm : ∀ u v, w u v = w v u)
    (S : Set V) [DecidablePred (· ∈ S)] :
    edgeConn (Sym2.lift ⟨w, hw_symm⟩) S =
      ∑ u : V, ∑ v : V, if u ∈ S ∧ v ∉ S then w u v else 0 := by
  classical
  rw [edgeConn_def, pairCutCapacity_def]
  have h_half : ∀ p : Sym2 V,
      (if p.Crosses ((S.toFinset : Finset V) : Set V) then Sym2.lift ⟨w, hw_symm⟩ p else 0) =
        (∑ u : V, ∑ v : V, if s(u, v) = p ∧ u ∈ S ∧ v ∉ S then w u v else 0) := by
    intro p
    induction p using Sym2.inductionOn with
    | _ x y =>
      by_cases hxy : x = y
      · subst y
        have hcross : ¬ s(x, x).Crosses ((S.toFinset : Finset V) : Set V) :=
          Sym2.not_crosses_diag x _
        simp only [hcross, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
        split_ifs with h
        · exfalso
          have huv : u = v := by
            have := Sym2.eq_iff.mp h.1
            rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
          exact h.2.2 (huv ▸ h.2.1)
        · rfl
      · rw [ordered_sum_pair_eq w S hxy]
        have hcross : s(x, y).Crosses ((S.toFinset : Finset V) : Set V) ↔
            (x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S) := by
          simp [Sym2.crosses_mk_iff]
        rw [hcross]
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy, hw_symm y x]
        · simp [hx, hy]
  calc
    ∑ p : Sym2 V,
        (if p.Crosses ((S.toFinset : Finset V) : Set V) then Sym2.lift ⟨w, hw_symm⟩ p else 0) =
      ∑ p : Sym2 V, ∑ u : V, ∑ v : V, if s(u, v) = p ∧ u ∈ S ∧ v ∉ S then w u v else 0 := by
        refine Finset.sum_congr rfl fun p _ ↦ h_half p
    _ = ∑ u : V, ∑ v : V, ∑ p : Sym2 V, if s(u, v) = p ∧ u ∈ S ∧ v ∉ S then w u v else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    _ = ∑ u : V, ∑ v : V, if u ∈ S ∧ v ∉ S then w u v else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases huv : u ∈ S ∧ v ∉ S
        · simp [huv]
        · simp [huv]

/-- Indicator form of the ordered double-sum formula for `edgeConn`:
`edgeConn (Sym2.lift ⟨w, hw_symm⟩) S` equals
`∑ u : V, ∑ v : V, w u v * S.indicator 1 u * Sᶜ.indicator 1 v`. -/
theorem edgeConn_eq_sum_indicator [Fintype V] (w : V → V → ℝ) (hw_symm : ∀ u v, w u v = w v u)
    (S : Set V) :
    edgeConn (Sym2.lift ⟨w, hw_symm⟩) S =
      ∑ u : V, ∑ v : V, w u v * S.indicator 1 u * Sᶜ.indicator 1 v := by
  classical
  rw [edgeConn_eq_sum_ordered w hw_symm S]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

end EdgeConn

/-! ### 2. Induced pair weights and minimum active edge weights -/

section InduceAndMinWeight

variable {V : Type*}

/-- Restricting a pair-capacity function `c : Sym2 V → ℝ` to a subset `W : Set V`. -/
def inducePairWeight (c : Sym2 V → ℝ) (W : Set V) : Sym2 W → ℝ :=
  fun e ↦ c (e.map Subtype.val)

/-- Definitional evaluation of `PaperLib.inducePairWeight` on a pair `s(u, v)` in `W`. -/
@[simp, grind =]
theorem inducePairWeight_apply (c : Sym2 V → ℝ) (W : Set V) (u v : W) :
    inducePairWeight c W s(u, v) = c s(u.1, v.1) := by
  unfold inducePairWeight
  rfl

/-- When pair weights are nonnegative off the diagonal, restricting to the induced subgraph on
`W` cannot increase the cut capacity of any vertex subset `S`. -/
theorem edgeConn_induce_le [Fintype V] (c : Sym2 V → ℝ) (hc : ∀ u v, u ≠ v → 0 ≤ c s(u, v))
    (W S : Set V) [Fintype W] :
    edgeConn (inducePairWeight c W) {u : W | (u : V) ∈ S} ≤ edgeConn c S := by
  classical
  rw [edgeConn_def, pairCutCapacity_def, edgeConn_def, pairCutCapacity_def]
  let φ : Sym2 W ↪ Sym2 V := Function.Embedding.sym2Map ⟨Subtype.val, Subtype.val_injective⟩
  have hsum :
      (∑ p : Sym2 W,
          if p.Crosses (({u : W | (u : V) ∈ S}.toFinset : Finset W) : Set W)
          then inducePairWeight c W p else 0) ≤
        ∑ p ∈ (Finset.univ : Finset (Sym2 W)).map φ,
          if p.Crosses ((S.toFinset : Finset V) : Set V) then c p else 0 := by
    rw [Finset.sum_map]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    induction p using Sym2.inductionOn with
    | _ u v =>
      have hcross :
          s(u, v).Crosses (({w : W | (w : V) ∈ S}.toFinset : Finset W) : Set W) ↔
            (φ s(u, v)).Crosses ((S.toFinset : Finset V) : Set V) := by
        simp [φ, Sym2.crosses_mk_iff]
      rw [hcross]
      simp [φ, inducePairWeight_apply]
  refine hsum.trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ ↦ ?_
  induction p using Sym2.inductionOn with
  | _ x y =>
    split_ifs with hcross
    · have hne : x ≠ y := by
        rintro rfl
        exact Sym2.not_crosses_diag x _ hcross
      exact hc x y hne
    · exact le_rfl

private noncomputable def activeEdgesIn [Fintype V] (c : Sym2 V → ℝ) (W : Set V) :
    Finset (Sym2 V) := by
  classical exact Finset.univ.filter fun e ↦ ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ W) ∧ 0 < c e

private lemma mem_activeEdgesIn_iff [Fintype V] {c : Sym2 V → ℝ} {W : Set V} {e : Sym2 V} :
    e ∈ activeEdgesIn c W ↔ ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ W) ∧ 0 < c e := by
  classical
  simp [activeEdgesIn]

/-- Minimum positive edge weight among edges of `capacitySupport c` with both endpoints in `W`
(defaulting to `1` when no such edge exists). -/
noncomputable def minEdgeWeight [Fintype V] (c : Sym2 V → ℝ) (W : Set V) : ℝ := by
  classical
  exact if h : (Finset.univ.filter fun e : Sym2 V ↦
      ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ W) ∧ 0 < c e).Nonempty then
    ((Finset.univ.filter fun e : Sym2 V ↦
      ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ W) ∧ 0 < c e).image c).min' (h.image c)
  else 1

private theorem minEdgeWeight_eq_min' [Fintype V] (c : Sym2 V → ℝ) (W : Set V)
    (h : (activeEdgesIn c W).Nonempty) :
    minEdgeWeight c W = ((activeEdgesIn c W).image c).min' (h.image c) := by
  classical
  dsimp only [minEdgeWeight]
  have h' : (Finset.univ.filter fun e : Sym2 V ↦
      ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ W) ∧ 0 < c e).Nonempty := by
    simpa [activeEdgesIn] using h
  simp [h', activeEdgesIn]

private theorem minEdgeWeight_eq_one_of_not_nonempty [Fintype V] (c : Sym2 V → ℝ) (W : Set V)
    (h : ¬ (activeEdgesIn c W).Nonempty) : minEdgeWeight c W = 1 := by
  classical
  dsimp only [minEdgeWeight]
  have h' : ¬ (Finset.univ.filter fun e : Sym2 V ↦
      ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ W) ∧ 0 < c e).Nonempty := by
    simpa [activeEdgesIn] using h
  simp [h']

/-- When `W` spans no edges of `capacitySupport c`, `minEdgeWeight c W` equals `1`. -/
theorem minEdgeWeight_eq_one_of_no_edges [Fintype V] (c : Sym2 V → ℝ) (W : Set V)
    (h : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → c s(u, v) ≤ 0) :
    minEdgeWeight c W = 1 := by
  have hempty : ¬ (activeEdgesIn c W).Nonempty := by
    rintro ⟨e, he⟩
    rw [mem_activeEdgesIn_iff] at he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : u ≠ v := by simpa using he.1
      have hle := h u (he.2.1 u (Sym2.mem_mk_left u v)) v (he.2.1 v (Sym2.mem_mk_right u v)) huv
      linarith [he.2.2]
  exact minEdgeWeight_eq_one_of_not_nonempty c W hempty

/-- `minEdgeWeight c W` is always strictly positive. -/
theorem minEdgeWeight_pos [Fintype V] (c : Sym2 V → ℝ) (W : Set V) :
    0 < minEdgeWeight c W := by
  by_cases h : (activeEdgesIn c W).Nonempty
  · rw [minEdgeWeight_eq_min' c W h, Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
    exact (mem_activeEdgesIn_iff.mp he).2.2
  · rw [minEdgeWeight_eq_one_of_not_nonempty c W h]
    norm_num

/-- Every active edge inside `W` has weight at least `minEdgeWeight c W`. -/
theorem minEdgeWeight_le_of_mem [Fintype V] (c : Sym2 V → ℝ) {W : Set V} {u v : V}
    (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v) (hpos : 0 < c s(u, v)) :
    minEdgeWeight c W ≤ c s(u, v) := by
  have he : s(u, v) ∈ activeEdgesIn c W := by
    rw [mem_activeEdgesIn_iff]
    refine ⟨by simpa using hne, fun w hw ↦ ?_, hpos⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
  have hne_fin : (activeEdgesIn c W).Nonempty := ⟨s(u, v), he⟩
  rw [minEdgeWeight_eq_min' c W hne_fin]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem c he)

/-- If `W` has cardinality at least `2`, induces a clique in `capacitySupport c`, and every edge
inside `W` has weight at least `b`, then `b ≤ minEdgeWeight c W`. -/
theorem le_minEdgeWeight_of_isClique [Fintype V] (c : Sym2 V → ℝ) {W : Set V}
    (hW : 2 ≤ W.ncard) (hclique : (capacitySupport c).IsClique W) (b : ℝ)
    (hb : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → b ≤ c s(u, v)) :
    b ≤ minEdgeWeight c W := by
  have h1lt : 1 < W.ncard := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := (Set.one_lt_ncard (Set.toFinite W)).mp h1lt
  have hadj := hclique hu hv huv
  rw [capacitySupport_adj] at hadj
  have he : s(u, v) ∈ activeEdgesIn c W := by
    rw [mem_activeEdgesIn_iff]
    refine ⟨by simpa using huv, fun w hw ↦ ?_, hadj.2⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
  have hne_fin : (activeEdgesIn c W).Nonempty := ⟨s(u, v), he⟩
  rw [minEdgeWeight_eq_min' c W hne_fin]
  refine Finset.le_min' _ _ _ fun y hy ↦ ?_
  rcases Finset.mem_image.mp hy with ⟨e, he', rfl⟩
  rw [mem_activeEdgesIn_iff] at he'
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact hb x (he'.2.1 x (Sym2.mem_mk_left x y)) y (he'.2.1 y (Sym2.mem_mk_right x y))
      (by simpa using he'.1)

/-- If `W` has cardinality at least `2`, induces a clique in `capacitySupport c`, and every pair of
distinct vertices in `W` has constant positive weight `b`, then `minEdgeWeight c W = b`. -/
theorem minEdgeWeight_eq_of_forall_eq [Fintype V] (c : Sym2 V → ℝ) {W : Set V}
    (hW : 2 ≤ W.ncard) (hclique : (capacitySupport c).IsClique W) {b : ℝ}
    (hb : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → c s(u, v) = b) :
    minEdgeWeight c W = b := by
  have h1lt : 1 < W.ncard := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := (Set.one_lt_ncard (Set.toFinite W)).mp h1lt
  have hadj := hclique hu hv huv
  rw [capacitySupport_adj] at hadj
  have hpos : 0 < c s(u, v) := hadj.2
  have hle : minEdgeWeight c W ≤ b := by
    rw [← hb u hu v hv huv]
    exact minEdgeWeight_le_of_mem c hu hv huv hpos
  have hge : b ≤ minEdgeWeight c W :=
    le_minEdgeWeight_of_isClique c hW hclique b fun x hx y hy hxy ↦ (hb x hx y hy hxy).ge
  exact le_antisymm hle hge

/-- Specialization of `minEdgeWeight_eq_of_forall_eq` to unit-weight cliques (`b = 1`). -/
theorem minEdgeWeight_eq_one_of_forall_eq_one [Fintype V] (c : Sym2 V → ℝ) {W : Set V}
    (hW : 2 ≤ W.ncard) (hclique : (capacitySupport c).IsClique W)
    (hb : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → c s(u, v) = 1) :
    minEdgeWeight c W = 1 :=
  minEdgeWeight_eq_of_forall_eq c hW hclique hb

end InduceAndMinWeight

/-! ### 3. Clique tangles and sharpness on K₃ -/

section CliqueTangle

variable {V : Type*}

/-- The candidate clique tangle induced by a vertex subset `W` in a weighted graph with pair
weights `c : Sym2 V → ℝ`: all vertex subsets `S` with cut capacity strictly less than
`(2 / 9) * |W|^2 * minEdgeWeight c W` that capture strictly more than half of `W`. -/
noncomputable def cliqueTangle [Fintype V] (c : Sym2 V → ℝ) (W : Set V) : Set (Set V) :=
  {S : Set V | edgeConn c S < 2 * (W.ncard : ℝ) ^ 2 / 9 * minEdgeWeight c W ∧
    (W \ S).ncard < (S ∩ W).ncard}

/-- Definitional unfolding of `PaperLib.cliqueTangle`. -/
theorem cliqueTangle_def [Fintype V] (c : Sym2 V → ℝ) (W : Set V) :
    cliqueTangle c W =
      {S : Set V | edgeConn c S < 2 * (W.ncard : ℝ) ^ 2 / 9 * minEdgeWeight c W ∧
        (W \ S).ncard < (S ∩ W).ncard} := by
  unfold cliqueTangle
  rfl

/-- Membership characterization for `PaperLib.cliqueTangle`. -/
@[grind =]
theorem mem_cliqueTangle_iff [Fintype V] {c : Sym2 V → ℝ} {W S : Set V} :
    S ∈ cliqueTangle c W ↔
      edgeConn c S < 2 * (W.ncard : ℝ) ^ 2 / 9 * minEdgeWeight c W ∧
        (W \ S).ncard < (S ∩ W).ncard := by
  simp [cliqueTangle]

private theorem mul_minEdgeWeight_le_edgeConn_of_isClique [Fintype V] (c : Sym2 V → ℝ)
    (hc : ∀ u v, u ≠ v → 0 ≤ c s(u, v)) {W : Set V} (hclique : (capacitySupport c).IsClique W)
    (S : Set V) :
    ((S ∩ W).ncard : ℝ) * ((W \ S).ncard : ℝ) * minEdgeWeight c W ≤ edgeConn c S := by
  classical
  let w : V → V → ℝ := fun u v ↦ c s(u, v)
  have hw_symm : ∀ u v, w u v = w v u := fun u v ↦ by simp [w, Sym2.eq_swap]
  have hc_eq : c = Sym2.lift ⟨w, hw_symm⟩ := by
    ext p
    induction p using Sym2.inductionOn with
    | _ u v => simp [w]
  have hedge : edgeConn c S =
      ∑ u : V, ∑ v : V, if u ∈ S ∧ v ∉ S then w u v else 0 := by
    conv_lhs => rw [hc_eq]
    exact edgeConn_eq_sum_ordered w hw_symm S
  rw [hedge]
  let A : Finset V := (S ∩ W).toFinset
  let B : Finset V := (W \ S).toFinset
  have hA_card : (A.card : ℝ) = ((S ∩ W).ncard : ℝ) := by
    simp [A, Set.ncard_eq_toFinset_card']
  have hB_card : (B.card : ℝ) = ((W \ S).ncard : ℝ) := by
    simp [B, Set.ncard_eq_toFinset_card']
  have hle_sum :
      (A.card : ℝ) * (B.card : ℝ) * minEdgeWeight c W ≤
        ∑ u ∈ A, ∑ v ∈ B, w u v := by
    have hconst : (A.card : ℝ) * (B.card : ℝ) * minEdgeWeight c W =
        ∑ _u ∈ A, ∑ _v ∈ B, minEdgeWeight c W := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [hconst]
    refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ ?_
    have huSW : u ∈ S ∩ W := (Set.mem_toFinset).mp hu
    have hvWS : v ∈ W \ S := (Set.mem_toFinset).mp hv
    have huv : u ≠ v := by
      rintro rfl
      exact hvWS.2 huSW.1
    have hadj := hclique huSW.2 hvWS.1 huv
    rw [capacitySupport_adj] at hadj
    exact minEdgeWeight_le_of_mem c huSW.2 hvWS.1 huv hadj.2
  have hsum_le :
      (∑ u ∈ A, ∑ v ∈ B, w u v) ≤
        ∑ u : V, ∑ v : V, if u ∈ S ∧ v ∉ S then w u v else 0 := by
    have h1 : (∑ u ∈ A, ∑ v ∈ B, w u v) ≤
        ∑ u ∈ A, ∑ v : V, if u ∈ S ∧ v ∉ S then w u v else 0 := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have huS : u ∈ S := ((Set.mem_toFinset).mp hu).1
      calc
        ∑ v ∈ B, w u v = ∑ v ∈ B, (if u ∈ S ∧ v ∉ S then w u v else 0) := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hvS : v ∉ S := ((Set.mem_toFinset).mp hv).2
          simp [huS, hvS]
        _ ≤ ∑ v : V, (if u ∈ S ∧ v ∉ S then w u v else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ ?_
          split_ifs with huv
          · have hne : u ≠ v := by
              rintro rfl
              exact huv.2 huv.1
            exact hc u v hne
          · exact le_rfl
    refine h1.trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ ↦ ?_
    refine Finset.sum_nonneg fun v _ ↦ ?_
    split_ifs with huv
    · have hne : u ≠ v := by
        rintro rfl
        exact huv.2 huv.1
      exact hc u v hne
    · exact le_rfl
  rw [← hA_card, ← hB_card]
  exact hle_sum.trans hsum_le

private lemma ncard_inter_add_ncard_sdiff {V : Type*} [Finite V] (W S : Set V) :
    (S ∩ W).ncard + (W \ S).ncard = W.ncard := by
  have hdisj : Disjoint (S ∩ W) (W \ S) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx2.2 hx1.1
  have hunion : (S ∩ W) ∪ (W \ S) = W := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]

private lemma two_mul_sq_div_nine_le_mul_of_mid {a m : ℝ} (ha1 : m / 2 ≤ a) (ha2 : a ≤ 2 * m / 3) :
    2 * m ^ 2 / 9 ≤ a * (m - a) := by
  nlinarith

/-- Main theorem: for a finite vertex type `V`, pair weights `c` nonnegative off the diagonal, and
any subset `W` of cardinality at least `2` that is a clique in `capacitySupport c`, the family
`PaperLib.cliqueTangle c W` is a `PaperLib.edgeConn c`-tangle of order
`(2 * (W.ncard : ℝ) ^ 2 / 9) * minEdgeWeight c W`. -/
theorem isConnectivityTangle_cliqueTangle [Fintype V] (c : Sym2 V → ℝ)
    (hc : ∀ u v, u ≠ v → 0 ≤ c s(u, v)) {W : Set V}
    (hW : 2 ≤ W.ncard) (hclique : (capacitySupport c).IsClique W) :
    IsConnectivityTangle (edgeConn c) (2 * (W.ncard : ℝ) ^ 2 / 9 * minEdgeWeight c W)
      (cliqueTangle c W) := by
  set k : ℝ := 2 * (W.ncard : ℝ) ^ 2 / 9 * minEdgeWeight c W
  have hw_pos : 0 < minEdgeWeight c W := minEdgeWeight_pos c W
  have hk_nonneg : 0 ≤ k := by
    dsimp [k]
    positivity
  have hcut_lb : ∀ S : Set V,
      ((S ∩ W).ncard : ℝ) * ((W \ S).ncard : ℝ) * minEdgeWeight c W ≤ edgeConn c S :=
    fun S ↦ mul_minEdgeWeight_le_edgeConn_of_isClique c hc hclique S
  have h_gt_two_thirds : ∀ S : Set V,
      edgeConn c S < k → (W \ S).ncard < (S ∩ W).ncard →
        2 * (W.ncard : ℝ) / 3 < ((S ∩ W).ncard : ℝ) := by
    intro S hSk hmaj
    by_contra hnot
    have ha2 : ((S ∩ W).ncard : ℝ) ≤ 2 * (W.ncard : ℝ) / 3 := not_lt.mp hnot
    have hsplit : (S ∩ W).ncard + (W \ S).ncard = W.ncard := ncard_inter_add_ncard_sdiff W S
    have hsplitR : ((S ∩ W).ncard : ℝ) + ((W \ S).ncard : ℝ) = (W.ncard : ℝ) := by
      exact_mod_cast hsplit
    have ha1 : (W.ncard : ℝ) / 2 ≤ ((S ∩ W).ncard : ℝ) := by
      have hmajR : ((W \ S).ncard : ℝ) < ((S ∩ W).ncard : ℝ) := by exact_mod_cast hmaj
      linarith
    have hmid : 2 * (W.ncard : ℝ) ^ 2 / 9 ≤
        ((S ∩ W).ncard : ℝ) * ((W.ncard : ℝ) - ((S ∩ W).ncard : ℝ)) :=
      two_mul_sq_div_nine_le_mul_of_mid ha1 ha2
    have hm_sub : (W.ncard : ℝ) - ((S ∩ W).ncard : ℝ) = ((W \ S).ncard : ℝ) := by linarith
    rw [hm_sub] at hmid
    have hmul : k ≤ ((S ∩ W).ncard : ℝ) * ((W \ S).ncard : ℝ) * minEdgeWeight c W := by
      dsimp [k]
      exact mul_le_mul_of_nonneg_right hmid hw_pos.le
    linarith [hcut_lb S]
  rw [isConnectivityTangle_iff]
  refine ⟨hk_nonneg, ?_, ?_, ?_, ?_⟩
  · -- (T.0)
    intro S hS
    exact (mem_cliqueTangle_iff.mp hS).1
  · -- (T.1)
    intro S hSk
    have hsplit : (S ∩ W).ncard + (W \ S).ncard = W.ncard := ncard_inter_add_ncard_sdiff W S
    have hcompl_inter : Sᶜ ∩ W = W \ S := by
      ext x
      simp [and_comm]
    have hcompl_sdiff : W \ Sᶜ = S ∩ W := by
      ext x
      simp [and_comm]
    rcases lt_trichotomy (W \ S).ncard (S ∩ W).ncard with hlt | heq | hgt
    · exact Or.inl ⟨hSk, hlt⟩
    · exfalso
      have hhalf : ((S ∩ W).ncard : ℝ) = (W.ncard : ℝ) / 2 := by
        have hsplitR : ((S ∩ W).ncard : ℝ) + ((W \ S).ncard : ℝ) = (W.ncard : ℝ) := by
          exact_mod_cast hsplit
        have heqR : ((W \ S).ncard : ℝ) = ((S ∩ W).ncard : ℝ) := by exact_mod_cast heq
        linarith
      have hprod : ((S ∩ W).ncard : ℝ) * ((W \ S).ncard : ℝ) = (W.ncard : ℝ) ^ 2 / 4 := by
        have heqR : ((W \ S).ncard : ℝ) = ((S ∩ W).ncard : ℝ) := by exact_mod_cast heq
        rw [heqR, hhalf]
        ring
      have hge_k : k < ((S ∩ W).ncard : ℝ) * ((W \ S).ncard : ℝ) * minEdgeWeight c W := by
        rw [hprod]
        dsimp [k]
        have hWpos : (0 : ℝ) < (W.ncard : ℝ) ^ 2 := by
          have hW2 : (2 : ℝ) ≤ (W.ncard : ℝ) := by exact_mod_cast hW
          nlinarith
        nlinarith
      linarith [hcut_lb S]
    · refine Or.inr ⟨?_, ?_⟩
      · rwa [edgeConn_compl]
      · rwa [hcompl_inter, hcompl_sdiff]
  · -- (T.2)
    intro S₁ S₂ S₃ h₁ h₂ h₃
    obtain ⟨h₁c, h₁m⟩ := mem_cliqueTangle_iff.mp h₁
    obtain ⟨h₂c, h₂m⟩ := mem_cliqueTangle_iff.mp h₂
    obtain ⟨h₃c, h₃m⟩ := mem_cliqueTangle_iff.mp h₃
    have ha₁ : 2 * (W.ncard : ℝ) / 3 < ((S₁ ∩ W).ncard : ℝ) := h_gt_two_thirds S₁ h₁c h₁m
    have ha₂ : 2 * (W.ncard : ℝ) / 3 < ((S₂ ∩ W).ncard : ℝ) := h_gt_two_thirds S₂ h₂c h₂m
    have ha₃ : 2 * (W.ncard : ℝ) / 3 < ((S₃ ∩ W).ncard : ℝ) := h_gt_two_thirds S₃ h₃c h₃m
    have hs₁ : ((W \ S₁).ncard : ℝ) < (W.ncard : ℝ) / 3 := by
      have hsp : ((S₁ ∩ W).ncard : ℝ) + ((W \ S₁).ncard : ℝ) = (W.ncard : ℝ) := by
        exact_mod_cast ncard_inter_add_ncard_sdiff W S₁
      linarith
    have hs₂ : ((W \ S₂).ncard : ℝ) < (W.ncard : ℝ) / 3 := by
      have hsp : ((S₂ ∩ W).ncard : ℝ) + ((W \ S₂).ncard : ℝ) = (W.ncard : ℝ) := by
        exact_mod_cast ncard_inter_add_ncard_sdiff W S₂
      linarith
    have hs₃ : ((W \ S₃).ncard : ℝ) < (W.ncard : ℝ) / 3 := by
      have hsp : ((S₃ ∩ W).ncard : ℝ) + ((W \ S₃).ncard : ℝ) = (W.ncard : ℝ) := by
        exact_mod_cast ncard_inter_add_ncard_sdiff W S₃
      linarith
    have hsum_sdiff : (W \ S₁).ncard + (W \ S₂).ncard + (W \ S₃).ncard < W.ncard := by
      have hsumR : ((W \ S₁).ncard : ℝ) + ((W \ S₂).ncard : ℝ) + ((W \ S₃).ncard : ℝ) <
          (W.ncard : ℝ) := by linarith
      exact_mod_cast hsumR
    have hunion_le : ((W \ S₁) ∪ (W \ S₂) ∪ (W \ S₃)).ncard ≤
        (W \ S₁).ncard + (W \ S₂).ncard + (W \ S₃).ncard := by
      have h12 : ((W \ S₁) ∪ (W \ S₂)).ncard ≤ (W \ S₁).ncard + (W \ S₂).ncard :=
        Set.ncard_union_le _ _
      have h123 : ((W \ S₁) ∪ (W \ S₂) ∪ (W \ S₃)).ncard ≤
          ((W \ S₁) ∪ (W \ S₂)).ncard + (W \ S₃).ncard :=
        Set.ncard_union_le _ _
      omega
    have hunion_lt : ((W \ S₁) ∪ (W \ S₂) ∪ (W \ S₃)).ncard < W.ncard :=
      lt_of_le_of_lt hunion_le hsum_sdiff
    have hne : (W \ ((W \ S₁) ∪ (W \ S₂) ∪ (W \ S₃))).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hle := Set.ncard_le_ncard hempty (Set.toFinite _)
      omega
    obtain ⟨w, hwW, hwn⟩ := hne
    simp only [Set.mem_union, Set.mem_sdiff, not_or, not_and, not_not] at hwn
    exact ⟨w, ⟨hwn.1.1 hwW, hwn.1.2 hwW⟩, hwn.2 hwW⟩
  · -- (T.3)
    intro x hx
    obtain ⟨_, hmaj⟩ := mem_cliqueTangle_iff.mp hx
    have hsplit : ({x} ∩ W).ncard + (W \ {x}).ncard = W.ncard :=
      ncard_inter_add_ncard_sdiff W {x}
    have hle1 : ({x} ∩ W).ncard ≤ 1 := Set.ncard_singleton_inter x W
    omega

/-- Unit weights on the complete graph `K_3` (`Fin 3`). -/
def unitWeightK3 : Sym2 (Fin 3) → ℝ := fun _ ↦ 1

/-- Sharpness witness for `2 / 9` on `K_3` (`Fin 3`) with unit weights: here
`2 * |V|^2 / 9 * w = 2`, and for any strictly larger threshold `k > 2` the clique-majority
candidate `{S | edgeConn unitWeightK3 S < k ∧ (Set.univ \ S).ncard < S.ncard}` fails (T.2) and is
not a tangle. -/
theorem not_isConnectivityTangle_cliqueCandidate_fin_three {k : ℝ} (hk : 2 < k) :
    ¬ IsConnectivityTangle (edgeConn unitWeightK3) k
      {S : Set (Fin 3) | edgeConn unitWeightK3 S < k ∧ (Set.univ \ S).ncard < S.ncard} := by
  intro h𝒯
  have hcut : ∀ S : Set (Fin 3), S.ncard = 2 → edgeConn unitWeightK3 S = 2 := by
    intro S hS
    classical
    have hc : unitWeightK3 = Sym2.lift ⟨fun _ _ ↦ (1 : ℝ), fun _ _ ↦ rfl⟩ := by
      funext p
      induction p using Sym2.inductionOn with
      | _ u v => rfl
    rw [hc, edgeConn_eq_sum_ordered (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) S]
    have hsum :
        (∑ u : Fin 3, ∑ v : Fin 3, if u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) =
          (S.toFinset.card : ℝ) * (Sᶜ.toFinset.card : ℝ) := by
      have h1 : ∀ u : Fin 3,
          (∑ v : Fin 3, if u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) =
            if u ∈ S then (Sᶜ.toFinset.card : ℝ) else 0 := by
        intro u
        by_cases hu : u ∈ S
        · simp only [hu, true_and, ↓reduceIte]
          have hcard : (∑ v : Fin 3, if v ∉ S then (1 : ℝ) else 0) =
              (Sᶜ.toFinset.card : ℝ) := by
            have hfilt : Sᶜ.toFinset = Finset.univ.filter (fun v : Fin 3 ↦ v ∉ S) := by
              ext v
              simp
            rw [hfilt, Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            split_ifs <;> simp
          exact hcard
        · simp [hu]
      simp_rw [h1]
      have hfilt2 : S.toFinset = Finset.univ.filter (fun u : Fin 3 ↦ u ∈ S) := by
        ext u
        simp
      rw [← Finset.sum_filter, ← hfilt2, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have hcardS : S.toFinset.card = 2 := by
      simpa [Set.ncard_eq_toFinset_card'] using hS
    have hcardSc : Sᶜ.toFinset.card = 1 := by
      have htot := Finset.card_add_card_compl S.toFinset
      have hcompl : (S.toFinset)ᶜ = Sᶜ.toFinset := by
        ext v
        simp
      rw [hcompl, hcardS, Fintype.card_fin] at htot
      omega
    rw [hcardS, hcardSc]
    norm_num
  have hmem_pair : ∀ S : Set (Fin 3), S.ncard = 2 →
      S ∈ {S : Set (Fin 3) | edgeConn unitWeightK3 S < k ∧ (Set.univ \ S).ncard < S.ncard} := by
    intro S hS
    refine ⟨(hcut S hS).symm ▸ hk, ?_⟩
    have hcompl : (Set.univ \ S).ncard = 1 := by
      have hsp := ncard_inter_add_ncard_sdiff (Set.univ : Set (Fin 3)) S
      rw [Set.inter_univ, Set.ncard_univ, Nat.card_fin, hS] at hsp
      omega
    omega
  have h01 : ({0, 1} : Set (Fin 3)) ∈
      {S : Set (Fin 3) | edgeConn unitWeightK3 S < k ∧ (Set.univ \ S).ncard < S.ncard} :=
    hmem_pair {0, 1} (Set.ncard_pair (by decide))
  have h02 : ({0, 2} : Set (Fin 3)) ∈
      {S : Set (Fin 3) | edgeConn unitWeightK3 S < k ∧ (Set.univ \ S).ncard < S.ncard} :=
    hmem_pair {0, 2} (Set.ncard_pair (by decide))
  have h12 : ({1, 2} : Set (Fin 3)) ∈
      {S : Set (Fin 3) | edgeConn unitWeightK3 S < k ∧ (Set.univ \ S).ncard < S.ncard} :=
    hmem_pair {1, 2} (Set.ncard_pair (by decide))
  obtain ⟨x, hx⟩ := h𝒯.inter_nonempty h01 h02 h12
  fin_cases x <;> simp at hx

end CliqueTangle

end PaperLib
