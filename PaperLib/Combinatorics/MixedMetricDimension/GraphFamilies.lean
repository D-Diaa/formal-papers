module

public import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
public import PaperLib.Combinatorics.MixedMetricDimension.PathCharacterization

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Exact Mixed Metric Dimension of Cycles, Complete Bipartite Graphs, Trees, and Grids

This module evaluates the exact mixed metric dimension of four fundamental families of graphs:

1. **Cycle graphs (`SimpleGraph.cycleGraph n`)**: for every `3 ≤ n`,
   `(cycleGraph n).mixedMetricDim = 3`, witnessed for `4 ≤ n` by the three-vertex basis
   `SimpleGraph.cycleMixedBasis n hn = {0, 1, (n + 1) / 2}`.
2. **Complete bipartite graphs (`SimpleGraph.completeBipartiteGraph α β`)**: for finite parts
   with `2 ≤ Fintype.card α` and `2 ≤ Fintype.card β`, the mixed metric dimension equals
   `Fintype.card α + Fintype.card β - 1` when `Fintype.card α = 2 ∨ Fintype.card β = 2`, and
   `Fintype.card α + Fintype.card β - 2` when `3 ≤ Fintype.card α` and `3 ≤ Fintype.card β`.
3. **Finite trees (`SimpleGraph.IsTree`)**: for every finite tree `G`, the set `G.leafSet` of
   degree-`1` leaves is a minimum mixed metric generator and `G.mixedMetricDim = G.leafFinset.card`.
4. **Cartesian grid graphs (`(pathGraph r).boxProd (pathGraph t)`)**: for `2 ≤ r` and `2 ≤ t`,
   the mixed metric dimension equals `3`, witnessed by the three-corner basis
   `SimpleGraph.gridMixedBasis r t hr ht = {(0, 0), (0, t - 1), (r - 1, 0)}`.

## Main declarations

* `SimpleGraph.cycleMixedBasis`, `SimpleGraph.isMixedMetricGenerator_cycleMixedBasis`,
  `SimpleGraph.two_mul_dist_cycleGraph_le`,
  `SimpleGraph.exists_mem_cycleMixedBasis_two_mul_dist_add_one_lt`,
  `SimpleGraph.mixedMetricDim_cycleGraph`.
* `SimpleGraph.mixedMetricDim_completeBipartiteGraph`,
  `SimpleGraph.mixedMetricDim_completeBipartiteGraph_two_left`,
  `SimpleGraph.mixedMetricDim_completeBipartiteGraph_two_right`,
  `SimpleGraph.mixedMetricDim_completeBipartiteGraph_of_three_le`,
  `SimpleGraph.mixedMetricDim_completeBipartiteGraph_fin`.
* `SimpleGraph.IsTree.isMixedMetricGenerator_leafSet`,
  `SimpleGraph.IsTree.mixedMetricDim_eq_card_leafFinset`,
  `SimpleGraph.IsTree.mixedMetricDim_eq_ncard_leafSet`.
* `SimpleGraph.gridMixedBasis`, `SimpleGraph.isMixedMetricGenerator_gridMixedBasis`,
  `SimpleGraph.mixedMetricDim_boxProd_pathGraph`.
-/

public section

namespace SimpleGraph

/-! ### 1. Cycle graphs -/

section CycleGraphs

private def natCircDist (n a b : ℕ) : ℕ :=
  min (Int.natAbs ((a : ℤ) - (b : ℤ))) (n - Int.natAbs ((a : ℤ) - (b : ℤ)))

private lemma val_add_one_fin {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : Fin n) :
    (x + 1).val = if x.val + 1 < n then x.val + 1 else 0 := by
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega : 1 < n)
  rw [Fin.val_add, h1]
  by_cases h : x.val + 1 < n
  · simp [h, Nat.mod_eq_of_lt h]
  · have hlast : x.val + 1 = n := by omega
    simp [hlast]

private lemma natCircDist_le_walk_length {n : ℕ} (hn : 3 ≤ n) {i j : Fin n}
    (w : (cycleGraph n).Walk i j) : natCircDist n i.val j.val ≤ w.length := by
  induction w with
  | nil => simp [natCircDist]
  | @cons a b c hadj w' ih =>
    rw [Walk.length_cons]
    have : NeZero n := ⟨by omega⟩
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · have hval := val_add_one_fin (by omega) a
      have ha := a.2; have hc := c.2
      dsimp only [natCircDist] at ih ⊢
      rw [hval] at ih
      split_ifs at ih <;> omega
    · have hval := val_add_one_fin (by omega) b
      have hb := b.2; have hc := c.2
      dsimp only [natCircDist] at ih ⊢
      rw [hval]
      split_ifs <;> omega

private lemma exists_walk_cycleGraph_step {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∀ (k : ℕ) (i : Fin n), ∃ w : (cycleGraph n).Walk i (i + Fin.ofNat n k), w.length = k
  | 0, i => ⟨Walk.nil.copy rfl (by ext; simp), by simp⟩
  | k + 1, i => by
    obtain ⟨w', hw'⟩ := exists_walk_cycleGraph_step hn k (i + 1)
    have hadj : (cycleGraph n).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one hn i
    have h1 : (1 : Fin n).val = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega : 1 < n)
    have hEq : i + 1 + Fin.ofNat n k = i + Fin.ofNat n (k + 1) := by
      rw [add_assoc]; congr 1; ext
      simp only [Fin.val_add, Fin.val_ofNat, h1, Nat.add_mod_mod, Nat.add_comm 1 k]
    exact ⟨(Walk.cons hadj w').copy rfl hEq, by simp [hw']⟩

private lemma edist_cycleGraph_eq_natCircDist {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).edist i j = (natCircDist n i.val j.val : ℕ) := by
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ (le_iInf fun w ↦ Nat.cast_le.mpr (natCircDist_le_walk_length hn w))
  have h1 : (cycleGraph n).edist i j ≤ (j - i).val := by
    obtain ⟨w, hw⟩ := exists_walk_cycleGraph_step hn (j - i).val i
    have hEq : i + Fin.ofNat n (j - i).val = j := by
      have hfin : Fin.ofNat n (j - i).val = j - i := by ext; simp
      rw [hfin, add_sub_cancel]
    exact (edist_le (w.copy rfl hEq)).trans_eq (by simp [hw])
  have h2 : (cycleGraph n).edist i j ≤ (i - j).val := by
    obtain ⟨w, hw⟩ := exists_walk_cycleGraph_step hn (i - j).val j
    have hEq : j + Fin.ofNat n (i - j).val = i := by
      have hfin : Fin.ofNat n (i - j).val = i - j := by ext; simp
      rw [hfin, add_sub_cancel]
    exact (edist_le (w.copy rfl hEq).reverse).trans_eq (by simp [hw])
  have hmin : min (j - i).val (i - j).val = natCircDist n i.val j.val := by
    have hi2 := i.2; have hj2 := j.2
    dsimp [natCircDist]
    rcases eq_or_ne i j with rfl | hne
    · simp
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [Fin.coe_sub_iff_le.mpr hlt.le, Fin.coe_sub_iff_lt.mpr hlt]
        have : i.val < j.val := hlt
        omega
      · rw [Fin.coe_sub_iff_lt.mpr hgt, Fin.coe_sub_iff_le.mpr hgt.le]
        have : j.val < i.val := hgt
        omega
  rcases le_total (j - i).val (i - j).val with hle | hle
  · exact h1.trans_eq (by rw [← hmin, min_eq_left hle])
  · exact h2.trans_eq (by rw [← hmin, min_eq_right hle])

private lemma dist_cycleGraph_eq_natCircDist {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).dist i j = natCircDist n i.val j.val := by
  rw [dist, edist_cycleGraph_eq_natCircDist hn, ENat.toNat_natCast]

private lemma exists_edge_cycleGraph_add_one {n : ℕ} [NeZero n] (e : (cycleGraph n).edgeSet) :
    ∃ x : Fin n, e.1 = s(x, x + 1) := by
  have key : ∀ s : Sym2 (Fin n), s ∈ (cycleGraph n).edgeSet → ∃ x : Fin n, s = s(x, x + 1) :=
    Sym2.ind fun u v hs ↦ by
      rw [mem_edgeSet] at hs
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hs with h1 | h2
      · rw [h1]; exact ⟨u, rfl⟩
      · rw [h2]; exact ⟨v, Sym2.eq_swap⟩
  exact key e.1 e.2

/-- Twice the shortest-path distance between any two vertices of `SimpleGraph.cycleGraph n`
(`3 ≤ n`) is at most `n`. -/
theorem two_mul_dist_cycleGraph_le {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    2 * (cycleGraph n).dist i j ≤ n := by
  rw [dist_cycleGraph_eq_natCircDist hn]
  dsimp [natCircDist]
  have := i.2; have := j.2
  omega

/-- The canonical three-vertex mixed metric basis `{0, 1, (n + 1) / 2}` of
`SimpleGraph.cycleGraph n` for `4 ≤ n`. -/
def cycleMixedBasis (n : ℕ) (hn : 4 ≤ n) : Finset (Fin n) :=
  {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨(n + 1) / 2, by omega⟩}

/-- Unfolding identity for `SimpleGraph.cycleMixedBasis`. -/
theorem cycleMixedBasis_def (n : ℕ) (hn : 4 ≤ n) :
    cycleMixedBasis n hn = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨(n + 1) / 2, by omega⟩} := by rfl

/-- For `4 ≤ n`, `SimpleGraph.cycleMixedBasis n hn` has cardinality `3`. -/
@[simp]
theorem card_cycleMixedBasis {n : ℕ} (hn : 4 ≤ n) : (cycleMixedBasis n hn).card = 3 := by
  rw [cycleMixedBasis_def]
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h0m : (⟨0, by omega⟩ : Fin n) ≠ ⟨(n + 1) / 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h1m : (⟨1, by omega⟩ : Fin n) ≠ ⟨(n + 1) / 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [Finset.card_insert_of_notMem (by simp [h01, h0m]),
    Finset.card_insert_of_notMem (by simp [h1m]), Finset.card_singleton]

/-- Every vertex `y` outside `SimpleGraph.cycleMixedBasis n hn` (`4 ≤ n`) lies at circular distance
strictly less than `(n - 1) / 2 + 1` from some basis vertex `v ∈ cycleMixedBasis n hn`, satisfying
`2 * (cycleGraph n).dist v y + 1 < n`. -/
theorem exists_mem_cycleMixedBasis_two_mul_dist_add_one_lt {n : ℕ} (hn : 4 ≤ n) (y : Fin n)
    (hy : y ∉ cycleMixedBasis n hn) :
    ∃ v ∈ cycleMixedBasis n hn, 2 * (cycleGraph n).dist v y + 1 < n := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let vₘ : Fin n := ⟨(n + 1) / 2, by omega⟩
  have hy_val : y.val ≠ 0 ∧ y.val ≠ 1 ∧ y.val ≠ (n + 1) / 2 := by
    refine ⟨fun h ↦ hy ?_, fun h ↦ hy ?_, fun h ↦ hy ?_⟩
    · have heq : y = v₀ := Fin.ext h; simp [heq, v₀, cycleMixedBasis_def]
    · have heq : y = v₁ := Fin.ext h; simp [heq, v₁, cycleMixedBasis_def]
    · have heq : y = vₘ := Fin.ext h; simp [heq, vₘ, cycleMixedBasis_def]
  have hn3 : 3 ≤ n := by omega
  have hy2 := y.2
  by_contra hnot
  push Not at hnot
  have h0 := hnot v₀ (by simp [v₀, cycleMixedBasis_def])
  have h1 := hnot v₁ (by simp [v₁, cycleMixedBasis_def])
  have hm := hnot vₘ (by simp [vₘ, cycleMixedBasis_def])
  simp only [dist_cycleGraph_eq_natCircDist hn3, v₀, v₁, vₘ, natCircDist] at h0 h1 hm
  dsimp at h0 h1 hm
  omega

private lemma cycleGraph_basis_vert_dists {n : ℕ} (hn : 4 ≤ n) (u : Fin n) :
    (cycleGraph n).dist ⟨0, by omega⟩ u = min u.val (n - u.val) ∧
    (cycleGraph n).dist ⟨1, by omega⟩ u =
      (if u.val = 0 then 1 else min (u.val - 1) (n + 1 - u.val)) ∧
    (cycleGraph n).dist ⟨(n + 1) / 2, by omega⟩ u =
      (if u.val ≤ (n + 1) / 2 then min ((n + 1) / 2 - u.val) (n + u.val - (n + 1) / 2)
       else min (u.val - (n + 1) / 2) (n + (n + 1) / 2 - u.val)) := by
  have hn3 : 3 ≤ n := by omega
  have hu := u.2
  simp only [dist_cycleGraph_eq_natCircDist hn3, natCircDist]
  dsimp
  refine ⟨by omega, ?_, ?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega

private lemma cycleGraph_basis_edge_dists {n : ℕ} [NeZero n] (hn : 4 ≤ n) (x : Fin n) :
    (cycleGraph n).edgeDist ⟨0, by omega⟩ s(x, x + 1) = min x.val (n - 1 - x.val) ∧
    (cycleGraph n).edgeDist ⟨1, by omega⟩ s(x, x + 1) =
      (if x.val = 0 then 0 else min (x.val - 1) (n - x.val)) ∧
    (cycleGraph n).edgeDist ⟨(n + 1) / 2, by omega⟩ s(x, x + 1) =
      (if x.val < (n + 1) / 2 then min ((n + 1) / 2 - 1 - x.val) (n + x.val - (n + 1) / 2)
       else min (x.val - (n + 1) / 2) (n + (n + 1) / 2 - 1 - x.val)) := by
  have hn3 : 3 ≤ n := by omega
  have hx := x.2
  simp only [edgeDist_mk, dist_cycleGraph_eq_natCircDist hn3, val_add_one_fin (by omega) x,
    natCircDist]
  dsimp
  refine ⟨?_, ?_, ?_⟩ <;> (split_ifs <;> omega)

/-- For `4 ≤ n`, `SimpleGraph.cycleMixedBasis n hn` is a mixed metric generator of
`SimpleGraph.cycleGraph n`. -/
theorem isMixedMetricGenerator_cycleMixedBasis {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n).IsMixedMetricGenerator (cycleMixedBasis n hn : Set (Fin n)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have : NeZero (k + 4) := ⟨by omega⟩
  have hconn : (cycleGraph (k + 4)).Connected := connected_cycleGraph_add_one
  rw [hconn.isMixedMetricGenerator_iff_dist]
  let v₀ : Fin (k + 4) := ⟨0, by omega⟩
  let v₁ : Fin (k + 4) := ⟨1, by omega⟩
  let vₘ : Fin (k + 4) := ⟨(k + 4 + 1) / 2, by omega⟩
  have hv₀ : v₀ ∈ (cycleMixedBasis (k + 4) hn : Set (Fin (k + 4))) := by
    simp [v₀, cycleMixedBasis_def]
  have hv₁ : v₁ ∈ (cycleMixedBasis (k + 4) hn : Set (Fin (k + 4))) := by
    simp [v₁, cycleMixedBasis_def]
  have hvₘ : vₘ ∈ (cycleMixedBasis (k + 4) hn : Set (Fin (k + 4))) := by
    simp [vₘ, cycleMixedBasis_def]
  have sep_ve : ∀ (u : Fin (k + 4)) (e : (cycleGraph (k + 4)).edgeSet),
      ∃ v ∈ (cycleMixedBasis (k + 4) hn : Set (Fin (k + 4))),
        (cycleGraph (k + 4)).elemDist v (.inl u) ≠
          (cycleGraph (k + 4)).elemDist v (.inr e) := by
    intro u e
    obtain ⟨x, hx⟩ := exists_edge_cycleGraph_add_one e
    obtain ⟨du0, du1, dum⟩ := cycleGraph_basis_vert_dists hn u
    obtain ⟨dx0, dx1, dxm⟩ := cycleGraph_basis_edge_dists hn x
    have hu := u.2; have hx2 := x.2
    by_contra hnot
    push Not at hnot
    have h0 := hnot v₀ hv₀
    have h1 := hnot v₁ hv₁
    have hm := hnot vₘ hvₘ
    simp only [elemDist_inl, elemDist_inr, hx, v₀, v₁, vₘ, du0, du1, dum, dx0, dx1, dxm] at h0 h1 hm
    have hrel : (u.val = 0 ∧ x.val + 1 = k + 4) ∨
        (1 ≤ u.val ∧ x.val = u.val ∧ 2 * u.val < k + 4) ∨
        (x.val + 1 = u.val ∧ k + 5 < 2 * u.val) := by
      clear hm dum dxm vₘ hvₘ
      split_ifs at h1 <;> omega
    clear h0 h1 du0 du1 dum dx0 dx1 dxm v₀ v₁ vₘ hv₀ hv₁ hvₘ
    by_cases hu_le : u.val ≤ (k + 4 + 1) / 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hu_le)] at hm
      by_cases hx_lt : x.val < (k + 4 + 1) / 2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hx_lt)] at hm; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hx_lt)] at hm; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hu_le)] at hm
      by_cases hx_lt : x.val < (k + 4 + 1) / 2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hx_lt)] at hm; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hx_lt)] at hm; omega
  rintro (u | e₁) (w | e₂) hne
  · obtain ⟨du0, du1, -⟩ := cycleGraph_basis_vert_dists hn u
    obtain ⟨dw0, dw1, -⟩ := cycleGraph_basis_vert_dists hn w
    have hu := u.2; have hw := w.2
    have huw : u.val ≠ w.val := fun h ↦ hne (congrArg Sum.inl (Fin.ext h))
    by_contra hnot
    push Not at hnot
    have h0 := hnot v₀ hv₀
    have h1 := hnot v₁ hv₁
    simp only [elemDist_inl, v₀, v₁, du0, du1, dw0, dw1] at h0 h1
    split_ifs at h1 <;> omega
  · exact sep_ve u e₂
  · obtain ⟨v, hv, hd⟩ := sep_ve w e₁
    exact ⟨v, hv, hd.symm⟩
  · obtain ⟨x, hx⟩ := exists_edge_cycleGraph_add_one e₁
    obtain ⟨y, hy⟩ := exists_edge_cycleGraph_add_one e₂
    obtain ⟨dx0, dx1, -⟩ := cycleGraph_basis_edge_dists hn x
    obtain ⟨dy0, dy1, -⟩ := cycleGraph_basis_edge_dists hn y
    have hx2 := x.2; have hy2 := y.2
    have hxy : x.val ≠ y.val := fun h ↦ hne (congrArg Sum.inr (Subtype.ext (by
      rw [hx, hy, Fin.ext h])))
    by_contra hnot
    push Not at hnot
    have h0 := hnot v₀ hv₀
    have h1 := hnot v₁ hv₁
    simp only [elemDist_inr, hx, hy, v₀, v₁, dx0, dx1, dy0, dy1] at h0 h1
    split_ifs at h1 <;> omega

/-- For every `3 ≤ n`, the mixed metric dimension of `SimpleGraph.cycleGraph n` equals `3`. -/
theorem mixedMetricDim_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).mixedMetricDim = 3 := by
  apply le_antisymm
  · by_cases hn4 : 4 ≤ n
    · exact (mixedMetricDim_le_of_isMixedMetricGenerator
        (isMixedMetricGenerator_cycleMixedBasis hn4)).trans_eq (card_cycleMixedBasis hn4)
    · have hn3 : n = 3 := by omega
      subst hn3
      exact (mixedMetricDim_le_card (cycleGraph 3)).trans_eq (by simp)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have hconn : (cycleGraph (k + 3)).Connected := connected_cycleGraph_add_one
    have hcard : 2 ≤ Fintype.card (Fin (k + 3)) := by simp
    have hnt : Nontrivial (Fin (k + 3)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp)
    have hle := hconn.two_le_and_mixedMetricDim_le_card.1
    by_contra hlt
    have heq2 : (cycleGraph (k + 3)).mixedMetricDim = 2 := by omega
    obtain ⟨f⟩ := (hconn.mixedMetricDim_eq_two_iff_nonempty_iso_pathGraph hcard).mp heq2
    exact not_isAcyclic_cycleGraph hn (f.isAcyclic_iff.mpr (isAcyclic_pathGraph _))

end CycleGraphs

/-! ### 2. Complete bipartite graphs -/

section CompleteBipartite

variable {α β : Type*}

private lemma edist_completeBipartite_cases [Nonempty α] [Nonempty β] :
    (∀ a : α, ∀ b : β, (completeBipartiteGraph α β).edist (.inl a) (.inr b) = 1) ∧
    (∀ b : β, ∀ a : α, (completeBipartiteGraph α β).edist (.inr b) (.inl a) = 1) ∧
    (∀ a₁ a₂ : α, a₁ ≠ a₂ → (completeBipartiteGraph α β).edist (.inl a₁) (.inl a₂) = 2) ∧
    (∀ b₁ b₂ : β, b₁ ≠ b₂ → (completeBipartiteGraph α β).edist (.inr b₁) (.inr b₂) = 2) := by
  refine ⟨fun a b ↦ edist_eq_one_iff_adj.mpr (Or.inl ⟨rfl, rfl⟩),
    fun b a ↦ edist_eq_one_iff_adj.mpr (Or.inr ⟨rfl, rfl⟩),
    fun a₁ a₂ hne ↦ ?_, fun b₁ b₂ hne ↦ ?_⟩
  · obtain ⟨b₀⟩ := ‹Nonempty β›
    exact edist_eq_two_iff.mpr
      ⟨Sum.inl_injective.ne hne, by simp, ⟨.inr b₀, by simp [mem_commonNeighbors]⟩⟩
  · obtain ⟨a₀⟩ := ‹Nonempty α›
    exact edist_eq_two_iff.mpr
      ⟨Sum.inr_injective.ne hne, by simp, ⟨.inl a₀, by simp [mem_commonNeighbors]⟩⟩

private lemma exists_edge_completeBipartite (e : (completeBipartiteGraph α β).edgeSet) :
    ∃ (a : α) (b : β), e.1 = s(.inl a, .inr b) := by
  have key : ∀ s : Sym2 (α ⊕ β), s ∈ (completeBipartiteGraph α β).edgeSet →
      ∃ (a : α) (b : β), s = s(.inl a, .inr b) :=
    Sym2.ind fun u v hs ↦ by
      rw [mem_edgeSet, completeBipartiteGraph_adj] at hs
      rcases u with a | b <;> rcases v with a' | b'
      · simp at hs
      · exact ⟨a, b', rfl⟩
      · exact ⟨a', b, Sym2.eq_swap⟩
      · simp at hs
  exact key e.1 e.2

private lemma areFalseTwins_completeBipartite_inl {a₁ a₂ : α} (hne : a₁ ≠ a₂) :
    (completeBipartiteGraph α β).AreFalseTwins (.inl a₁) (.inl a₂) := by
  rw [areFalseTwins_def]
  refine ⟨Sum.inl_injective.ne hne, ?_⟩
  ext x
  cases x <;> simp [completeBipartiteGraph_adj]

private lemma areFalseTwins_completeBipartite_inr {b₁ b₂ : β} (hne : b₁ ≠ b₂) :
    (completeBipartiteGraph α β).AreFalseTwins (.inr b₁) (.inr b₂) := by
  rw [areFalseTwins_def]
  refine ⟨Sum.inr_injective.ne hne, ?_⟩
  ext x
  cases x <;> simp [completeBipartiteGraph_adj]

private lemma not_isMixedMetricGenerator_compl_pair_of_card_left_eq_two [Fintype α] [Nonempty β]
    (hα : Fintype.card α = 2) (a₀ : α) (b₀ : β) :
    ¬ (completeBipartiteGraph α β).IsMixedMetricGenerator
      (({Sum.inl a₀, Sum.inr b₀} : Set (α ⊕ β))ᶜ) := by
  classical
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a₁, ha₁₀⟩ := exists_ne a₀
  have huniv : ∀ a : α, a = a₀ ∨ a = a₁ := by
    have hcard_pair : ({a₀, a₁} : Finset α).card = 2 := Finset.card_pair ha₁₀.symm
    have hpair : ({a₀, a₁} : Finset α) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, hα, hcard_pair])
    intro a
    have ha : a ∈ ({a₀, a₁} : Finset α) := hpair ▸ Finset.mem_univ a
    simpa using ha
  obtain ⟨hd_lr, hd_rl, hd_ll, hd_rr⟩ := edist_completeBipartite_cases (α := α) (β := β)
  intro hgen
  let e : (completeBipartiteGraph α β).edgeSet :=
    ⟨s(.inl a₁, .inr b₀), by simp [completeBipartiteGraph_adj]⟩
  obtain ⟨w, hw, hdiff⟩ := hgen (Sum.inl_ne_inr (a := Sum.inl a₁) (b := e))
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
  rcases w with a | b
  · rcases huniv a with rfl | rfl
    · exact hw.1 rfl
    · apply hdiff
      simp [elemEDist_inl, elemEDist_inr, e, edgeEDist_mk]
  · have hbb₀ : b ≠ b₀ := fun h ↦ hw.2 (congrArg Sum.inr h)
    apply hdiff
    simp [elemEDist_inl, elemEDist_inr, e, edgeEDist_mk, hd_rl, hd_rr b b₀ hbb₀]

private lemma isMixedMetricGenerator_compl_inr_completeBipartite [Fintype α]
    (hα : 2 ≤ Fintype.card α) (b₀ : β) :
    (completeBipartiteGraph α β).IsMixedMetricGenerator ({(Sum.inr b₀ : α ⊕ β)}ᶜ) := by
  rw [isMixedMetricGenerator_compl_singleton_iff_not_exists_isMaximalNeighbor]
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rintro ⟨a | b, hmax⟩
  · obtain ⟨a₁, ha₁⟩ := exists_ne a
    rw [isMaximalNeighbor_def] at hmax
    have hadj : (completeBipartiteGraph α β).Adj (.inr b₀) (.inl a₁) := Or.inr ⟨rfl, rfl⟩
    rcases hmax.2 (.inl a₁) hadj with h1 | h2
    · exact ha₁ (Sum.inl.inj h1)
    · simp [completeBipartiteGraph_adj] at h2
  · rw [isMaximalNeighbor_def] at hmax
    simp [completeBipartiteGraph_adj] at hmax

private lemma isMixedMetricGenerator_compl_pair_completeBipartite [Fintype α] [Fintype β]
    (hα : 3 ≤ Fintype.card α) (hβ : 3 ≤ Fintype.card β) (a₀ : α) (b₀ : β) :
    (completeBipartiteGraph α β).IsMixedMetricGenerator
      (({Sum.inl a₀, Sum.inr b₀} : Set (α ⊕ β))ᶜ) := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hd_lr, hd_rl, hd_ll, hd_rr⟩ := edist_completeBipartite_cases (α := α) (β := β)
  have hexA : ∀ x : α, ∃ a : α, a ≠ a₀ ∧ a ≠ x := fun x ↦ by
    have hlt : ({a₀, x} : Finset α).card < (Finset.univ : Finset α).card := by
      have h2 := Finset.card_le_two (a := a₀) (b := x)
      rw [Finset.card_univ]; omega
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha.1, ha.2⟩
  have hexB : ∀ y : β, ∃ b : β, b ≠ b₀ ∧ b ≠ y := fun y ↦ by
    have hlt : ({b₀, y} : Finset β).card < (Finset.univ : Finset β).card := by
      have h2 := Finset.card_le_two (a := b₀) (b := y)
      rw [Finset.card_univ]; omega
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact ⟨b, hb.1, hb.2⟩
  have memL : ∀ {a : α}, a ≠ a₀ →
      (Sum.inl a : α ⊕ β) ∈ (({Sum.inl a₀, Sum.inr b₀} : Set (α ⊕ β))ᶜ) := by
    intro a ha; simp [ha]
  have memR : ∀ {b : β}, b ≠ b₀ →
      (Sum.inr b : α ⊕ β) ∈ (({Sum.inl a₀, Sum.inr b₀} : Set (α ⊕ β))ᶜ) := by
    intro b hb; simp [hb]
  have sep_ve : ∀ (u : α ⊕ β) (e : (completeBipartiteGraph α β).edgeSet),
      ∃ w ∈ (({Sum.inl a₀, Sum.inr b₀} : Set (α ⊕ β))ᶜ),
        (completeBipartiteGraph α β).elemEDist w (.inl u) ≠
          (completeBipartiteGraph α β).elemEDist w (.inr e) := by
    intro u e
    obtain ⟨x, y, he⟩ := exists_edge_completeBipartite e
    rcases u with x' | y'
    · obtain ⟨a, ha₀, hax⟩ := hexA x
      by_cases hax' : a = x'
      · subst hax'
        refine ⟨.inl a, memL ha₀, ?_⟩
        simp [elemEDist_inl, elemEDist_inr, he, edgeEDist_mk, hd_ll a x hax, hd_lr]
      · refine ⟨.inl a, memL ha₀, ?_⟩
        simp [elemEDist_inl, elemEDist_inr, he, edgeEDist_mk, hd_ll a x' hax', hd_ll a x hax,
          hd_lr]
    · obtain ⟨b, hb₀, hby⟩ := hexB y
      by_cases hby' : b = y'
      · subst hby'
        refine ⟨.inr b, memR hb₀, ?_⟩
        simp [elemEDist_inl, elemEDist_inr, he, edgeEDist_mk, hd_rr b y hby, hd_rl]
      · refine ⟨.inr b, memR hb₀, ?_⟩
        simp [elemEDist_inl, elemEDist_inr, he, edgeEDist_mk, hd_rr b y' hby', hd_rr b y hby,
          hd_rl]
  rintro (u | e₁) (v | e₂) hne
  · rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
    · have hx : x₁ ≠ x₂ := fun h ↦ hne (h ▸ rfl)
      by_cases hx₁ : x₁ = a₀
      · subst hx₁
        exact ⟨.inl x₂, memL (Ne.symm hx),
          by simp [elemEDist_inl, hd_ll x₂ x₁ (Ne.symm hx)]⟩
      · exact ⟨.inl x₁, memL hx₁, by simp [elemEDist_inl, hd_ll x₁ x₂ hx]⟩
    · obtain ⟨a, ha₀, hax₁⟩ := hexA x₁
      exact ⟨.inl a, memL ha₀, by simp [elemEDist_inl, hd_ll a x₁ hax₁, hd_lr]⟩
    · obtain ⟨a, ha₀, hax₂⟩ := hexA x₂
      exact ⟨.inl a, memL ha₀, by simp [elemEDist_inl, hd_ll a x₂ hax₂, hd_lr]⟩
    · have hy : y₁ ≠ y₂ := fun h ↦ hne (h ▸ rfl)
      by_cases hy₁ : y₁ = b₀
      · subst hy₁
        exact ⟨.inr y₂, memR (Ne.symm hy),
          by simp [elemEDist_inl, hd_rr y₂ y₁ (Ne.symm hy)]⟩
      · exact ⟨.inr y₁, memR hy₁, by simp [elemEDist_inl, hd_rr y₁ y₂ hy]⟩
  · exact sep_ve u e₂
  · obtain ⟨w, hw, hd⟩ := sep_ve v e₁
    exact ⟨w, hw, hd.symm⟩
  · obtain ⟨x₁, y₁, he₁⟩ := exists_edge_completeBipartite e₁
    obtain ⟨x₂, y₂, he₂⟩ := exists_edge_completeBipartite e₂
    by_cases hx : x₁ = x₂
    · subst hx
      have hy : y₁ ≠ y₂ := fun h ↦ hne (congrArg Sum.inr (Subtype.ext (by rw [he₁, he₂, h])))
      by_cases hy₁ : y₁ = b₀
      · subst hy₁
        refine ⟨.inr y₂, memR (Ne.symm hy), ?_⟩
        simp [elemEDist_inr, he₁, he₂, edgeEDist_mk, hd_rl, hd_rr y₂ y₁ (Ne.symm hy)]
      · refine ⟨.inr y₁, memR hy₁, ?_⟩
        simp [elemEDist_inr, he₁, he₂, edgeEDist_mk, hd_rl, hd_rr y₁ y₂ hy]
    · by_cases hx₁ : x₁ = a₀
      · subst hx₁
        refine ⟨.inl x₂, memL (Ne.symm hx), ?_⟩
        simp [elemEDist_inr, he₁, he₂, edgeEDist_mk, hd_lr, hd_ll x₂ x₁ (Ne.symm hx)]
      · refine ⟨.inl x₁, memL hx₁, ?_⟩
        simp [elemEDist_inr, he₁, he₂, edgeEDist_mk, hd_lr, hd_ll x₁ x₂ hx]

/-- **Mixed metric dimension of complete bipartite graphs**: for finite vertex types `α` and `β`
with `2 ≤ Fintype.card α` and `2 ≤ Fintype.card β`, `(completeBipartiteGraph α β).mixedMetricDim`
equals `Fintype.card α + Fintype.card β - 1` when `Fintype.card α = 2 ∨ Fintype.card β = 2`, and
`Fintype.card α + Fintype.card β - 2` otherwise. -/
theorem mixedMetricDim_completeBipartiteGraph [Fintype α] [Fintype β]
    (hα : 2 ≤ Fintype.card α) (hβ : 2 ≤ Fintype.card β) :
    (completeBipartiteGraph α β).mixedMetricDim =
      if Fintype.card α = 2 ∨ Fintype.card β = 2 then
        Fintype.card α + Fintype.card β - 1
      else
        Fintype.card α + Fintype.card β - 2 := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨b₀⟩ := ‹Nonempty β›
  obtain ⟨S, hcard, hS⟩ := (completeBipartiteGraph α β).exists_finset_card_eq_mixedMetricDim
  have hcomplA : (Finset.univ.filter fun a : α ↦ Sum.inl a ∉ S).card ≤ 1 :=
    Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      by_contra hne
      have htw := areFalseTwins_completeBipartite_inl (β := β) hne
      rcases htw.mem_or_mem_of_isMixedMetricGenerator hS with h | h
      · exact ha₁ h
      · exact ha₂ h
  have hcomplB : (Finset.univ.filter fun b : β ↦ Sum.inr b ∉ S).card ≤ 1 :=
    Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      by_contra hne
      have htw := areFalseTwins_completeBipartite_inr (α := α) hne
      rcases htw.mem_or_mem_of_isMixedMetricGenerator hS with h | h
      · exact hb₁ h
      · exact hb₂ h
  have hcompl_eq : Sᶜ.card =
      (Finset.univ.filter fun a : α ↦ Sum.inl a ∉ S).card +
        (Finset.univ.filter fun b : β ↦ Sum.inr b ∉ S).card := by
    have hbij : Sᶜ = (Finset.univ.filter fun a : α ↦ Sum.inl a ∉ S).map
        ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ.filter fun b : β ↦ Sum.inr b ∉ S).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x; cases x <;> simp
    rw [hbij, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
    rw [Finset.disjoint_left]
    rintro x hx₁ hx₂
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hx₁ hx₂
    obtain ⟨a, -, rfl⟩ := hx₁
    obtain ⟨b, -, hab⟩ := hx₂
    exact Sum.inr_ne_inl hab
  have hsum_univ : S.card + Sᶜ.card = Fintype.card α + Fintype.card β := by
    rw [Finset.card_add_card_compl, Fintype.card_sum]
  have hlb2 : Fintype.card α + Fintype.card β - 2 ≤ (completeBipartiteGraph α β).mixedMetricDim :=
    by omega
  split_ifs with htwo
  · apply le_antisymm
    · let T : Finset (α ⊕ β) := Finset.univ.erase (.inr b₀)
      have hTcoe : (T : Set (α ⊕ β)) = {Sum.inr b₀}ᶜ := by ext x; simp [T]
      have hTcard : T.card = Fintype.card α + Fintype.card β - 1 := by
        simp [T, Finset.card_erase_of_mem, Fintype.card_sum]
      exact (mixedMetricDim_le_of_isMixedMetricGenerator (hTcoe ▸
        isMixedMetricGenerator_compl_inr_completeBipartite hα b₀)).trans_eq hTcard
    · by_contra hlt
      have hSc2 : Sᶜ.card = 2 := by omega
      have hcA1 : (Finset.univ.filter fun a : α ↦ Sum.inl a ∉ S).card = 1 := by omega
      have hcB1 : (Finset.univ.filter fun b : β ↦ Sum.inr b ∉ S).card = 1 := by omega
      obtain ⟨a', ha'⟩ := Finset.card_eq_one.mp hcA1
      obtain ⟨b', hb'⟩ := Finset.card_eq_one.mp hcB1
      have hSset : (S : Set (α ⊕ β)) = ({Sum.inl a', Sum.inr b'} : Set (α ⊕ β))ᶜ := by
        ext x
        cases x with
        | inl a =>
          have : a ∈ Finset.univ.filter (fun x : α ↦ Sum.inl x ∉ S) ↔ a = a' := by
            rw [ha', Finset.mem_singleton]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
          simp [← this]
        | inr b =>
          have : b ∈ Finset.univ.filter (fun x : β ↦ Sum.inr x ∉ S) ↔ b = b' := by
            rw [hb', Finset.mem_singleton]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
          simp [← this]
      rw [hSset] at hS
      rcases htwo with hα2 | hβ2
      · exact not_isMixedMetricGenerator_compl_pair_of_card_left_eq_two hα2 a' b' hS
      · let swapIso : completeBipartiteGraph β α ≃g completeBipartiteGraph α β :=
          { toEquiv := Equiv.sumComm β α
            map_rel_iff' := by
              intro x y; cases x <;> cases y <;> simp [completeBipartiteGraph_adj] }
        have himg : swapIso '' (({Sum.inl b', Sum.inr a'} : Set (β ⊕ α))ᶜ) =
            (({Sum.inl a', Sum.inr b'} : Set (α ⊕ β))ᶜ) := by
          ext x
          refine ⟨?_, ?_⟩
          · rintro ⟨y, hy, rfl⟩
            cases y <;> simp [swapIso] at hy ⊢ <;> tauto
          · intro hx
            cases x with
            | inl a =>
              refine ⟨.inr a, ?_, rfl⟩
              simp at hx ⊢; tauto
            | inr b =>
              refine ⟨.inl b, ?_, rfl⟩
              simp at hx ⊢; tauto
        have hS' : (completeBipartiteGraph β α).IsMixedMetricGenerator
            (({Sum.inl b', Sum.inr a'} : Set (β ⊕ α))ᶜ) :=
          swapIso.isMixedMetricGenerator_iff.mp (himg.symm ▸ hS)
        exact not_isMixedMetricGenerator_compl_pair_of_card_left_eq_two hβ2 b' a' hS'
  · apply le_antisymm ?_ hlb2
    push Not at htwo
    let T : Finset (α ⊕ β) := (Finset.univ.erase (.inl a₀)).erase (.inr b₀)
    have hTcoe : (T : Set (α ⊕ β)) = ({Sum.inl a₀, Sum.inr b₀} : Set (α ⊕ β))ᶜ := by
      ext x; simp [T]
    have hTcard : T.card = Fintype.card α + Fintype.card β - 2 := by
      have hmem : (Sum.inr b₀ : α ⊕ β) ∈ Finset.univ.erase (Sum.inl a₀) := by simp
      rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_sum]
      omega
    exact (mixedMetricDim_le_of_isMixedMetricGenerator (hTcoe ▸
      isMixedMetricGenerator_compl_pair_completeBipartite (by omega) (by omega) a₀ b₀)).trans_eq
      hTcard

/-- Specialization of `SimpleGraph.mixedMetricDim_completeBipartiteGraph` when the left part has
cardinality `2` (`K_{2, t}` with `2 ≤ t`). -/
theorem mixedMetricDim_completeBipartiteGraph_two_left [Fintype α] [Fintype β]
    (hα : Fintype.card α = 2) (hβ : 2 ≤ Fintype.card β) :
    (completeBipartiteGraph α β).mixedMetricDim = Fintype.card β + 1 := by
  rw [mixedMetricDim_completeBipartiteGraph (by omega) hβ]
  split_ifs with h
  · omega
  · exact (h (Or.inl hα)).elim

/-- Specialization of `SimpleGraph.mixedMetricDim_completeBipartiteGraph` when the right part has
cardinality `2` (`K_{r, 2}` with `2 ≤ r`). -/
theorem mixedMetricDim_completeBipartiteGraph_two_right [Fintype α] [Fintype β]
    (hα : 2 ≤ Fintype.card α) (hβ : Fintype.card β = 2) :
    (completeBipartiteGraph α β).mixedMetricDim = Fintype.card α + 1 := by
  rw [mixedMetricDim_completeBipartiteGraph hα (by omega)]
  split_ifs with h
  · omega
  · exact (h (Or.inr hβ)).elim

/-- Specialization of `SimpleGraph.mixedMetricDim_completeBipartiteGraph` when both parts have
cardinality at least `3` (`K_{r, t}` with `3 ≤ r` and `3 ≤ t`). -/
theorem mixedMetricDim_completeBipartiteGraph_of_three_le [Fintype α] [Fintype β]
    (hα : 3 ≤ Fintype.card α) (hβ : 3 ≤ Fintype.card β) :
    (completeBipartiteGraph α β).mixedMetricDim = Fintype.card α + Fintype.card β - 2 := by
  rw [mixedMetricDim_completeBipartiteGraph (by omega) (by omega)]
  split_ifs with h <;> omega

/-- Canonical `Fin r` / `Fin t` formulation of `SimpleGraph.mixedMetricDim_completeBipartiteGraph`
for `2 ≤ r` and `2 ≤ t`. -/
theorem mixedMetricDim_completeBipartiteGraph_fin {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) :
    (completeBipartiteGraph (Fin r) (Fin t)).mixedMetricDim =
      if r = 2 ∨ t = 2 then r + t - 1 else r + t - 2 := by
  simpa using mixedMetricDim_completeBipartiteGraph (α := Fin r) (β := Fin t)
    (by simpa using hr) (by simpa using ht)

end CompleteBipartite

/-! ### 3. Trees -/

section Trees

variable {V : Type*}

private lemma IsTree.dist_eq_add_one_add_of_lt_dist {G : SimpleGraph V} (hG : G.IsTree)
    {a b ℓ x : V} (hab : G.Adj a b) (hℓ : G.dist ℓ b < G.dist ℓ a)
    (hx : G.dist x a < G.dist x b) :
    G.dist ℓ x = G.dist ℓ b + 1 + G.dist a x := by
  classical
  obtain ⟨p, hp, hp_len⟩ := hG.connected.exists_path_of_dist ℓ b
  obtain ⟨q, hq, hq_len⟩ := hG.connected.exists_path_of_dist a x
  have hp_side : ∀ y ∈ p.support, G.dist y b < G.dist y a := fun y hy ↦ by
    have hsplit : (p.takeUntil y hy).length + (p.dropUntil y hy).length = p.length := by
      simpa only [Walk.length_append] using congrArg Walk.length (Walk.take_spec p hy)
    have h1 : G.dist ℓ y ≤ (p.takeUntil y hy).length := G.dist_le _
    have h2 : G.dist y b ≤ (p.dropUntil y hy).length := G.dist_le _
    have htri := (hG.connected ℓ y).dist_triangle_left a
    omega
  have hq_side : ∀ z ∈ q.support, G.dist z a < G.dist z b := fun z hz ↦ by
    have hsplit : (q.takeUntil z hz).length + (q.dropUntil z hz).length = q.length := by
      simpa only [Walk.length_append] using congrArg Walk.length (Walk.take_spec q hz)
    have h1 : G.dist z a ≤ (q.takeUntil z hz).length := by
      rw [dist_comm (u := z) (v := a)]; exact G.dist_le _
    have h2 : G.dist x z ≤ (q.dropUntil z hz).length := by
      rw [dist_comm (u := x) (v := z)]; exact G.dist_le _
    have htri := (hG.connected x z).dist_triangle_left b
    have hax : G.dist a x = G.dist x a := dist_comm
    omega
  let w : G.Walk ℓ x := p.append (Walk.cons hab.symm q)
  have hw_supp : w.support = p.support ++ q.support := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons]
  have hw_path : w.IsPath := by
    rw [Walk.isPath_def, hw_supp, List.nodup_append]
    refine ⟨hp.support_nodup, hq.support_nodup, fun y hy z hz hyz ↦ ?_⟩
    subst hyz
    exact Nat.lt_asymm (hp_side y hy) (hq_side y hz)
  obtain ⟨r, hr, hr_len⟩ := hG.connected.exists_path_of_dist ℓ x
  have huniq : (⟨w, hw_path⟩ : G.Path ℓ x) = ⟨r, hr⟩ :=
    (hG.isAcyclic.subsingleton_path ℓ x).elim _ _
  have hlen_eq : w.length = r.length := congrArg (fun P : G.Path ℓ x ↦ P.1.length) huniq
  rw [← hr_len, ← hlen_eq]
  simp [w, hp_len, hq_len]
  omega

private lemma IsTree.exists_isLeaf_lt_dist_of_adj [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    {a b : V} (hab : G.Adj a b) :
    ∃ ℓ ∈ G.leafSet, G.dist ℓ a < G.dist ℓ b := by
  cases nonempty_fintype V
  classical
  let A : Finset V := Finset.univ.filter fun x : V ↦ G.dist x a < G.dist x b
  have haA : a ∈ A := by simp [A, dist_eq_one_iff_adj.mpr hab]
  obtain ⟨ℓ, hℓA, hmax⟩ := A.exists_max_image (fun x ↦ G.dist x b) ⟨a, haA⟩
  have hℓ_lt : G.dist ℓ a < G.dist ℓ b := (Finset.mem_filter.mp hℓA).2
  have hℓ_ne_b : ℓ ≠ b := fun h ↦ by subst h; simp at hℓ_lt
  obtain ⟨p, hp, hp_len⟩ := hG.connected.exists_path_of_dist ℓ b
  cases p with
  | nil => exact (hℓ_ne_b rfl).elim
  | @cons _ z _ hℓz q =>
    refine ⟨ℓ, ⟨z, hℓz, fun z' hℓz' ↦ ?_⟩, hℓ_lt⟩
    have hz'_step : G.dist ℓ b = G.dist z' b + 1 := by
      rcases hG.dist_eq_dist_add_one_of_adj b hℓz' with h1 | h2
      · rw [dist_comm (u := b) (v := ℓ), dist_comm (u := b) (v := z')] at h1
        exact h1
      · rw [dist_comm (u := b) (v := z'), dist_comm (u := b) (v := ℓ)] at h2
        have htri := (hG.connected z' ℓ).dist_triangle_left a
        rw [dist_eq_one_iff_adj.mpr hℓz'.symm] at htri
        have hz'A : z' ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hle := hmax z' hz'A
        omega
    obtain ⟨q', hq', hq'_len⟩ := hG.connected.exists_path_of_dist z' b
    have hnotMem : ℓ ∉ q'.support := fun hmem ↦ by
      have hle : G.dist ℓ b ≤ (q'.dropUntil ℓ hmem).length := G.dist_le _
      have hsub : (q'.takeUntil ℓ hmem).length + (q'.dropUntil ℓ hmem).length = q'.length := by
        simpa only [Walk.length_append] using congrArg Walk.length (Walk.take_spec q' hmem)
      omega
    have hp' : (Walk.cons hℓz' q').IsPath := (Walk.cons_isPath_iff hℓz' q').mpr ⟨hq', hnotMem⟩
    have heq : (⟨Walk.cons hℓz' q', hp'⟩ : G.Path ℓ b) = ⟨Walk.cons hℓz q, hp⟩ :=
      (hG.isAcyclic.subsingleton_path ℓ b).elim _ _
    have hget := congrArg (fun P : G.Path ℓ b ↦ P.1.getVert 1) heq
    simpa using hget

/-- For every finite tree `G`, the set `G.leafSet` of leaves is a mixed metric generator of `G`. -/
theorem IsTree.isMixedMetricGenerator_leafSet [Finite V] {G : SimpleGraph V} (hG : G.IsTree) :
    G.IsMixedMetricGenerator G.leafSet := by
  rw [hG.connected.isMixedMetricGenerator_iff_dist]
  have sep_ve : ∀ (u : V) (e : G.edgeSet), ∃ ℓ ∈ G.leafSet,
      G.elemDist ℓ (.inl u) ≠ G.elemDist ℓ (.inr e) := by
    intro u e
    have key : ∀ (s : Sym2 V) (hs : s ∈ G.edgeSet), ∃ ℓ ∈ G.leafSet,
        G.elemDist ℓ (.inl u) ≠ G.elemDist ℓ (.inr ⟨s, hs⟩) :=
      Sym2.ind fun a b hs ↦ by
        rw [mem_edgeSet] at hs
        have hne_ab := hG.dist_ne_of_adj u hs
        rcases lt_or_gt_of_ne hne_ab with hlt | hgt
        · obtain ⟨ℓ, hℓ, hℓb⟩ := hG.exists_isLeaf_lt_dist_of_adj hs.symm
          have hdu := hG.dist_eq_add_one_add_of_lt_dist hs hℓb hlt
          refine ⟨ℓ, hℓ, ?_⟩
          simp only [elemDist_inl, elemDist_inr, edgeDist_mk]
          omega
        · obtain ⟨ℓ, hℓ, hℓa⟩ := hG.exists_isLeaf_lt_dist_of_adj hs
          have hdu := hG.dist_eq_add_one_add_of_lt_dist hs.symm hℓa hgt
          refine ⟨ℓ, hℓ, ?_⟩
          simp only [elemDist_inl, elemDist_inr, edgeDist_mk]
          omega
    exact key e.1 e.2
  rintro (u | e₁) (v | e₂) hne
  · have huv : u ≠ v := fun h ↦ hne (h ▸ rfl)
    obtain ⟨p, hp, hp_len⟩ := hG.connected.exists_path_of_dist u v
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ huw q =>
      rw [Walk.length_cons] at hp_len
      have hq_le : G.dist w v ≤ q.length := G.dist_le q
      have hvw : G.dist v w < G.dist v u := by
        rw [dist_comm (u := v) (v := w), dist_comm (u := v) (v := u)]; omega
      obtain ⟨ℓ, hℓ, hℓu⟩ := hG.exists_isLeaf_lt_dist_of_adj huw
      have hdv := hG.dist_eq_add_one_add_of_lt_dist huw.symm hℓu hvw
      exact ⟨ℓ, hℓ, by simp only [elemDist_inl]; omega⟩
  · exact sep_ve u e₂
  · obtain ⟨ℓ, hℓ, hd⟩ := sep_ve v e₁
    exact ⟨ℓ, hℓ, hd.symm⟩
  · have sep_ee : ∀ (s₁ s₂ : Sym2 V) (hs₁ : s₁ ∈ G.edgeSet) (hs₂ : s₂ ∈ G.edgeSet),
        s₁ ≠ s₂ → ∃ ℓ ∈ G.leafSet, G.edgeDist ℓ s₁ ≠ G.edgeDist ℓ s₂ :=
      Sym2.ind fun a b ↦ Sym2.ind fun c d hs₁ hs₂ hs_ne ↦ by
        rw [mem_edgeSet] at hs₁ hs₂
        rcases lt_or_gt_of_ne (hG.dist_ne_of_adj c hs₁) with hc | hc <;>
          rcases lt_or_gt_of_ne (hG.dist_ne_of_adj d hs₁) with hd | hd
        · obtain ⟨ℓ, hℓ, hℓb⟩ := hG.exists_isLeaf_lt_dist_of_adj hs₁.symm
          have hdc := hG.dist_eq_add_one_add_of_lt_dist hs₁ hℓb hc
          have hdd := hG.dist_eq_add_one_add_of_lt_dist hs₁ hℓb hd
          exact ⟨ℓ, hℓ, by simp only [edgeDist_mk]; omega⟩
        · have hd_eq := hG.dist_eq_add_one_add_of_lt_dist hs₁ hd hc
          rw [dist_eq_one_iff_adj.mpr hs₂.symm] at hd_eq
          have hdb : d = b := (hG.connected d b).dist_eq_zero_iff.mp (by omega)
          have hac : a = c := (hG.connected a c).dist_eq_zero_iff.mp (by omega)
          exact (hs_ne (by rw [hac, hdb])).elim
        · have hc_eq := hG.dist_eq_add_one_add_of_lt_dist hs₁ hc hd
          rw [dist_eq_one_iff_adj.mpr hs₂] at hc_eq
          have hcb : c = b := (hG.connected c b).dist_eq_zero_iff.mp (by omega)
          have had : a = d := (hG.connected a d).dist_eq_zero_iff.mp (by omega)
          exact (hs_ne (by rw [had, hcb, Sym2.eq_swap])).elim
        · obtain ⟨ℓ, hℓ, hℓa⟩ := hG.exists_isLeaf_lt_dist_of_adj hs₁
          have hdc := hG.dist_eq_add_one_add_of_lt_dist hs₁.symm hℓa hc
          have hdd := hG.dist_eq_add_one_add_of_lt_dist hs₁.symm hℓa hd
          exact ⟨ℓ, hℓ, by simp only [edgeDist_mk]; omega⟩
    obtain ⟨ℓ, hℓ, hd⟩ := sep_ee e₁.1 e₂.1 e₁.2 e₂.2
      (fun h ↦ hne (congrArg Sum.inr (Subtype.ext h)))
    exact ⟨ℓ, hℓ, by simpa [elemDist_inr] using hd⟩

/-- **Mixed metric dimension of finite trees**: for every finite tree `G`, `G.mixedMetricDim`
equals the number `G.leafFinset.card` of degree-`1` leaves of `G`. -/
theorem IsTree.mixedMetricDim_eq_card_leafFinset [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) :
    G.mixedMetricDim = G.leafFinset.card := by
  apply le_antisymm
  · exact mixedMetricDim_le_of_isMixedMetricGenerator
      (by simpa [coe_leafFinset] using hG.isMixedMetricGenerator_leafSet)
  · obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_mixedMetricDim
    rw [← hScard]
    exact Finset.card_le_card fun v hv ↦ (mem_leafFinset.mp hv).mem_of_isMixedMetricGenerator hS

/-- Set-cardinality (`Set.ncard`) formulation of
`SimpleGraph.IsTree.mixedMetricDim_eq_card_leafFinset`. -/
theorem IsTree.mixedMetricDim_eq_ncard_leafSet [Finite V] {G : SimpleGraph V} (hG : G.IsTree) :
    G.mixedMetricDim = G.leafSet.ncard := by
  cases nonempty_fintype V
  rw [hG.mixedMetricDim_eq_card_leafFinset, card_leafFinset_eq_ncard_leafSet]

end Trees

/-! ### 4. Cartesian grid graphs -/

section GridGraphs

private lemma dist_boxProd_pathGraph {r t : ℕ} (u v : Fin r × Fin t) :
    ((pathGraph r).boxProd (pathGraph t)).dist u v =
      Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) +
        Int.natAbs ((u.2.val : ℤ) - (v.2.val : ℤ)) := by
  rw [dist, edist_boxProd, edist_pathGraph, edist_pathGraph, ← Nat.cast_add, ENat.toNat_natCast]

private lemma exists_edge_boxProd_pathGraph {r t : ℕ}
    (e : ((pathGraph r).boxProd (pathGraph t)).edgeSet) :
    (∃ (x : ℕ) (hx : x + 1 < r) (y : Fin t), e.1 = s((⟨x, by omega⟩, y), (⟨x + 1, hx⟩, y))) ∨
      (∃ (x : Fin r) (y : ℕ) (hy : y + 1 < t), e.1 = s((x, ⟨y, by omega⟩), (x, ⟨y + 1, hy⟩))) := by
  have key : ∀ s : Sym2 (Fin r × Fin t), s ∈ ((pathGraph r).boxProd (pathGraph t)).edgeSet →
      (∃ (x : ℕ) (hx : x + 1 < r) (y : Fin t), s = s((⟨x, by omega⟩, y), (⟨x + 1, hx⟩, y))) ∨
      (∃ (x : Fin r) (y : ℕ) (hy : y + 1 < t), s = s((x, ⟨y, by omega⟩), (x, ⟨y + 1, hy⟩))) :=
    Sym2.ind fun u v hs ↦ by
      rcases u with ⟨u₁, u₂⟩
      rcases v with ⟨v₁, v₂⟩
      rw [mem_edgeSet, boxProd_adj, pathGraph_adj, pathGraph_adj] at hs
      dsimp only at hs
      rcases hs with ⟨h1 | h1, h2_eq⟩ | ⟨h2 | h2, h1_eq⟩
      · subst h2_eq
        left
        refine ⟨u₁.val, by omega, u₂, ?_⟩
        exact congrArg₂ (fun a b ↦ s((a, u₂), (b, u₂))) rfl (Fin.ext h1.symm)
      · subst h2_eq
        left
        refine ⟨v₁.val, by omega, u₂, ?_⟩
        exact Sym2.eq_swap.trans
          (congrArg₂ (fun a b ↦ s((a, u₂), (b, u₂))) rfl (Fin.ext h1.symm))
      · subst h1_eq
        right
        refine ⟨u₁, u₂.val, by omega, ?_⟩
        exact congrArg₂ (fun a b ↦ s((u₁, a), (u₁, b))) rfl (Fin.ext h2.symm)
      · subst h1_eq
        right
        refine ⟨u₁, v₂.val, by omega, ?_⟩
        exact Sym2.eq_swap.trans
          (congrArg₂ (fun a b ↦ s((u₁, a), (u₁, b))) rfl (Fin.ext h2.symm))
  exact key e.1 e.2

private lemma not_isAcyclic_boxProd_pathGraph {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) :
    ¬ ((pathGraph r).boxProd (pathGraph t)).IsAcyclic := by
  let p00 : Fin r × Fin t := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p01 : Fin r × Fin t := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let p11 : Fin r × Fin t := (⟨1, by omega⟩, ⟨1, by omega⟩)
  let p10 : Fin r × Fin t := (⟨1, by omega⟩, ⟨0, by omega⟩)
  have h1 : ((pathGraph r).boxProd (pathGraph t)).Adj p00 p01 := by
    simp [boxProd_adj, pathGraph_adj, p00, p01]
  have h2 : ((pathGraph r).boxProd (pathGraph t)).Adj p01 p11 := by
    simp [boxProd_adj, pathGraph_adj, p01, p11]
  have h3 : ((pathGraph r).boxProd (pathGraph t)).Adj p11 p10 := by
    simp [boxProd_adj, pathGraph_adj, p11, p10]
  have h4 : ((pathGraph r).boxProd (pathGraph t)).Adj p10 p00 := by
    simp [boxProd_adj, pathGraph_adj, p10, p00]
  have hne10_00 : p10 ≠ p00 := by simp [p10, p00]
  have hne11_10 : p11 ≠ p10 := by simp [p11, p10]
  have hne11_00 : p11 ≠ p00 := by simp [p11, p00]
  have hne01_11 : p01 ≠ p11 := by simp [p01, p11]
  have hne01_10 : p01 ≠ p10 := by simp [p01, p10]
  have hne01_00 : p01 ≠ p00 := by simp [p01, p00]
  have hpath : (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil))).IsPath := by
    rw [Walk.isPath_def]
    simp [hne01_11, hne01_10, hne01_00, hne11_10, hne11_00, hne10_00]
  have hc : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))).IsCycle := by
    refine (Walk.cons_isCycle_iff _ h1).mpr ⟨hpath, ?_⟩
    intro hedge
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff, Prod.mk.injEq, Fin.ext_iff, p00, p01, p11, p10] at hedge
    omega
  exact fun hacyc ↦ hacyc _ hc

/-- The three-corner mixed metric basis `{(0, 0), (0, t - 1), (r - 1, 0)}` of the Cartesian grid
graph `(pathGraph r).boxProd (pathGraph t)` (`2 ≤ r`, `2 ≤ t`). -/
def gridMixedBasis (r t : ℕ) (hr : 2 ≤ r) (ht : 2 ≤ t) : Finset (Fin r × Fin t) :=
  {(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨t - 1, by omega⟩),
    (⟨r - 1, by omega⟩, ⟨0, by omega⟩)}

/-- Unfolding identity for `SimpleGraph.gridMixedBasis`. -/
theorem gridMixedBasis_def (r t : ℕ) (hr : 2 ≤ r) (ht : 2 ≤ t) :
    gridMixedBasis r t hr ht =
      {(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨t - 1, by omega⟩),
        (⟨r - 1, by omega⟩, ⟨0, by omega⟩)} := by rfl

/-- For `2 ≤ r` and `2 ≤ t`, `SimpleGraph.gridMixedBasis r t hr ht` has cardinality `3`. -/
@[simp]
theorem card_gridMixedBasis {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) :
    (gridMixedBasis r t hr ht).card = 3 := by
  rw [gridMixedBasis_def]
  have h12 : ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin r × Fin t) ≠
      (⟨0, by omega⟩, ⟨t - 1, by omega⟩) := by
    intro h; have := congrArg (fun p : Fin r × Fin t ↦ p.2.val) h; dsimp at this; omega
  have h13 : ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin r × Fin t) ≠
      (⟨r - 1, by omega⟩, ⟨0, by omega⟩) := by
    intro h; have := congrArg (fun p : Fin r × Fin t ↦ p.1.val) h; dsimp at this; omega
  have h23 : ((⟨0, by omega⟩, ⟨t - 1, by omega⟩) : Fin r × Fin t) ≠
      (⟨r - 1, by omega⟩, ⟨0, by omega⟩) := by
    intro h; have := congrArg (fun p : Fin r × Fin t ↦ p.1.val) h; dsimp at this; omega
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

/-- For `2 ≤ r` and `2 ≤ t`, `SimpleGraph.gridMixedBasis r t hr ht` is a mixed metric generator of
`(pathGraph r).boxProd (pathGraph t)`. -/
theorem isMixedMetricGenerator_gridMixedBasis {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) :
    ((pathGraph r).boxProd (pathGraph t)).IsMixedMetricGenerator
      (gridMixedBasis r t hr ht : Set (Fin r × Fin t)) := by
  have hconn : ((pathGraph r).boxProd (pathGraph t)).Connected :=
    connected_boxProd.mpr ⟨connected_pathGraph.mpr (by omega), connected_pathGraph.mpr (by omega)⟩
  rw [hconn.isMixedMetricGenerator_iff_dist]
  let c₀₀ : Fin r × Fin t := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let c₀₁ : Fin r × Fin t := (⟨0, by omega⟩, ⟨t - 1, by omega⟩)
  let c₁₀ : Fin r × Fin t := (⟨r - 1, by omega⟩, ⟨0, by omega⟩)
  have hc₀₀ : c₀₀ ∈ (gridMixedBasis r t hr ht : Set (Fin r × Fin t)) := by
    simp [c₀₀, gridMixedBasis_def]
  have hc₀₁ : c₀₁ ∈ (gridMixedBasis r t hr ht : Set (Fin r × Fin t)) := by
    simp [c₀₁, gridMixedBasis_def]
  have hc₁₀ : c₁₀ ∈ (gridMixedBasis r t hr ht : Set (Fin r × Fin t)) := by
    simp [c₁₀, gridMixedBasis_def]
  rintro (u | e₁) (v | e₂) hne
  · by_contra hnot
    push Not at hnot
    have h0 := hnot c₀₀ hc₀₀
    have h1 := hnot c₀₁ hc₀₁
    have h2 := hnot c₁₀ hc₁₀
    simp only [elemDist_inl, dist_boxProd_pathGraph, c₀₀, c₀₁, c₁₀] at h0 h1 h2
    dsimp at h0 h1 h2
    have hu1 := u.1.2; have hu2 := u.2.2; have hv1 := v.1.2; have hv2 := v.2.2
    have huv : u.1.val ≠ v.1.val ∨ u.2.val ≠ v.2.val := by
      by_contra hall; push Not at hall
      exact hne (congrArg Sum.inl (Prod.ext (Fin.ext hall.1) (Fin.ext hall.2)))
    omega
  · by_contra hnot
    push Not at hnot
    have h0 := hnot c₀₀ hc₀₀
    have h1 := hnot c₀₁ hc₀₁
    have h2 := hnot c₁₀ hc₁₀
    have hu1 := u.1.2; have hu2 := u.2.2
    rcases exists_edge_boxProd_pathGraph e₂ with ⟨x, hx, y, he⟩ | ⟨x, y, hy, he⟩
    · simp only [elemDist_inl, elemDist_inr, he, edgeDist_mk, dist_boxProd_pathGraph,
        c₀₀, c₀₁, c₁₀] at h0 h1 h2
      dsimp at h0 h1 h2
      have hy2 := y.2
      omega
    · simp only [elemDist_inl, elemDist_inr, he, edgeDist_mk, dist_boxProd_pathGraph,
        c₀₀, c₀₁, c₁₀] at h0 h1 h2
      dsimp at h0 h1 h2
      have hx2 := x.2
      omega
  · by_contra hnot
    push Not at hnot
    have h0 := hnot c₀₀ hc₀₀
    have h1 := hnot c₀₁ hc₀₁
    have h2 := hnot c₁₀ hc₁₀
    have hv1 := v.1.2; have hv2 := v.2.2
    rcases exists_edge_boxProd_pathGraph e₁ with ⟨x, hx, y, he⟩ | ⟨x, y, hy, he⟩
    · simp only [elemDist_inl, elemDist_inr, he, edgeDist_mk, dist_boxProd_pathGraph,
        c₀₀, c₀₁, c₁₀] at h0 h1 h2
      dsimp at h0 h1 h2
      have hy2 := y.2
      omega
    · simp only [elemDist_inl, elemDist_inr, he, edgeDist_mk, dist_boxProd_pathGraph,
        c₀₀, c₀₁, c₁₀] at h0 h1 h2
      dsimp at h0 h1 h2
      have hx2 := x.2
      omega
  · by_contra hnot
    push Not at hnot
    have h0 := hnot c₀₀ hc₀₀
    have h1 := hnot c₀₁ hc₀₁
    have h2 := hnot c₁₀ hc₁₀
    rcases exists_edge_boxProd_pathGraph e₁ with ⟨x₁, hx₁, y₁, he₁⟩ | ⟨x₁, y₁, hy₁, he₁⟩ <;>
      rcases exists_edge_boxProd_pathGraph e₂ with ⟨x₂, hx₂, y₂, he₂⟩ | ⟨x₂, y₂, hy₂, he₂⟩
    · have hne' : x₁ ≠ x₂ ∨ y₁.val ≠ y₂.val := by
        by_contra hall; push Not at hall
        rcases hall with ⟨rfl, hy_eq⟩
        exact hne (congrArg Sum.inr (Subtype.ext (by rw [he₁, he₂, Fin.ext hy_eq])))
      simp only [elemDist_inr, he₁, he₂, edgeDist_mk, dist_boxProd_pathGraph,
        c₀₀, c₀₁, c₁₀] at h0 h1 h2
      dsimp at h0 h1 h2
      have := y₁.2; have := y₂.2
      omega
    · simp only [elemDist_inr, he₁, he₂, edgeDist_mk, dist_boxProd_pathGraph,
        c₀₀, c₀₁, c₁₀] at h0 h1 h2
      dsimp at h0 h1 h2
      have := y₁.2; have := x₂.2
      omega
    · simp only [elemDist_inr, he₁, he₂, edgeDist_mk, dist_boxProd_pathGraph,
        c₀₀, c₀₁, c₁₀] at h0 h1 h2
      dsimp at h0 h1 h2
      have := x₁.2; have := y₂.2
      omega
    · have hne' : x₁.val ≠ x₂.val ∨ y₁ ≠ y₂ := by
        by_contra hall; push Not at hall
        rcases hall with ⟨hx_eq, rfl⟩
        exact hne (congrArg Sum.inr (Subtype.ext (by rw [he₁, he₂, Fin.ext hx_eq])))
      simp only [elemDist_inr, he₁, he₂, edgeDist_mk, dist_boxProd_pathGraph,
        c₀₀, c₀₁, c₁₀] at h0 h1 h2
      dsimp at h0 h1 h2
      have := x₁.2; have := x₂.2
      omega

/-- **Mixed metric dimension of Cartesian grid graphs**: for `2 ≤ r` and `2 ≤ t`,
`((pathGraph r).boxProd (pathGraph t)).mixedMetricDim = 3`. -/
theorem mixedMetricDim_boxProd_pathGraph {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) :
    ((pathGraph r).boxProd (pathGraph t)).mixedMetricDim = 3 := by
  have hconn : ((pathGraph r).boxProd (pathGraph t)).Connected :=
    connected_boxProd.mpr ⟨connected_pathGraph.mpr (by omega), connected_pathGraph.mpr (by omega)⟩
  apply le_antisymm
  · exact (mixedMetricDim_le_of_isMixedMetricGenerator
      (isMixedMetricGenerator_gridMixedBasis hr ht)).trans_eq (card_gridMixedBasis hr ht)
  · have hcard : 2 ≤ Fintype.card (Fin r × Fin t) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul hr ht)
    have hnt : Nontrivial (Fin r × Fin t) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hle := hconn.two_le_and_mixedMetricDim_le_card.1
    by_contra hlt
    have heq2 : ((pathGraph r).boxProd (pathGraph t)).mixedMetricDim = 2 := by omega
    obtain ⟨f⟩ := (hconn.mixedMetricDim_eq_two_iff_nonempty_iso_pathGraph hcard).mp heq2
    exact not_isAcyclic_boxProd_pathGraph hr ht (f.isAcyclic_iff.mpr (isAcyclic_pathGraph _))

end GridGraphs

end SimpleGraph
