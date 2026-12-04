module

public import PaperLib.Combinatorics.SimpleGraph.GeodesicLeech.Basic
public import PaperLib.Combinatorics.VertexSpan.Metric
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Geodesic Path Numbers of Cycles, Complete Bipartite Graphs, and Wheels

This module evaluates the geodesic path number $t_{\mathrm{gp}}(G)$, edge-transitivity, and
edge geodesic incidence counts $k_G(e)$ for three canonical graph families:

1. **Cycle graphs** `cycleGraph n` ($3 \le n$): classification of positive-length geodesic paths,
   $t_{\mathrm{gp}}(C_{2k+1}) = k(2k + 1)$ and $t_{\mathrm{gp}}(C_{2k}) = 2k^2$, edge-transitivity,
   and $k_{C_n}(e) = d(d + 1) / 2$ where $d = \lfloor n / 2 \rfloor$.
2. **Complete bipartite graphs** `completeBipartiteGraph (Fin a) (Fin b)`:
   classification of geodesic paths of length $1$ and $2$,
   $t_{\mathrm{gp}}(K_{a, b}) = ab + b \binom{a}{2} + a \binom{b}{2}$ (so $t_{\mathrm{gp}}(K_{n, n})
   = n^3$), edge-transitivity, and $k_{K_{a, b}}(e) = a + b - 1$ (so $k_{K_{n, n}}(e) = 2n - 1$).
3. **Wheel graphs** `wheelGraph (n - 1)` ($5 \le n$): classification of geodesic paths of length
   $1$ and $2$, $t_{\mathrm{gp}}(W_n) = (n - 1)(n + 2) / 2$, and the open problem
   `PaperLib.SimpleGraph.WheelNonGeodesicLeechConjecture`.

## Main definitions

- `PaperLib.SimpleGraph.cycleStep`, `PaperLib.SimpleGraph.cycleGraphFwdWalk`,
  `PaperLib.SimpleGraph.cycleGraphBwdWalk`, `PaperLib.SimpleGraph.cycleGraphFwdGeodesic`,
  `PaperLib.SimpleGraph.geodesicPathCycleGraphEquiv`.
- `PaperLib.SimpleGraph.cbGeodesicSum`,
  `PaperLib.SimpleGraph.geodesicPathCompleteBipartiteGraphEquiv`.
- `PaperLib.SimpleGraph.wheelGeodesicClass`, `PaperLib.SimpleGraph.geodesicPathWheelGraphEquiv`,
  `PaperLib.SimpleGraph.WheelNonGeodesicLeechConjecture`.

## Main results

- `PaperLib.SimpleGraph.geodesicPathNum_cycleGraph`,
  `PaperLib.SimpleGraph.geodesicPathNum_cycleGraph_odd`,
  `PaperLib.SimpleGraph.geodesicPathNum_cycleGraph_even`,
  `PaperLib.SimpleGraph.isEdgeTransitive_cycleGraph`,
  `PaperLib.SimpleGraph.edgeGeodesicCount_cycleGraph`,
  `PaperLib.SimpleGraph.cycleGraph_edge_sum_of_isGeodesicLeechLabeling`.
- `PaperLib.SimpleGraph.geodesicPathNum_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.geodesicPathNum_completeBipartiteGraph_self`,
  `PaperLib.SimpleGraph.isEdgeTransitive_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.edgeGeodesicCount_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.edgeGeodesicCount_completeBipartiteGraph_self`.
- `PaperLib.SimpleGraph.geodesicPathNum_wheelGraph`,
  `PaperLib.SimpleGraph.geodesicPathNum_wheelGraph_four_ne`.

## References

- R. Diestel, *Graph Theory*, Springer, 2025. DOI: 10.1007/978-3-662-70107-2.
- J. A. Gallian, *A Dynamic Survey of Graph Labeling*, Electron. J. Combin., 2022.
  DOI: 10.37236/11668.
- S. Varghese, A. Lakshmanan, and S. Arumugam, *Geodesic Leech Graphs*, Algorithms and Discrete
  Applied Mathematics, Springer, 2024. DOI: 10.1007/978-3-031-62166-6_16.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Cycle Graphs $C_n$ ($n \ge 3$) -/

section CycleGraphs

/-- Modular step `k mod n` in `Fin n` under `3 ≤ n`. -/
@[expose] def cycleStep {n : ℕ} (hn : 3 ≤ n) (k : ℕ) : Fin n :=
  ⟨k % n, Nat.mod_lt k (by omega)⟩

@[simp, grind =]
theorem val_cycleStep {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (cycleStep hn k).val = k % n := rfl

private theorem cycleStep_zero_add {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    i + cycleStep hn 0 = i := by
  have : NeZero n := ⟨by omega⟩
  have h0 : cycleStep hn 0 = 0 := by ext; simp
  rw [h0, add_zero]

private theorem cycleStep_zero_sub {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    i - cycleStep hn 0 = i := by
  have : NeZero n := ⟨by omega⟩
  have h0 : cycleStep hn 0 = 0 := by ext; simp
  rw [h0, sub_zero]

private theorem one_add_cycleStep {n : ℕ} (hn : 3 ≤ n) [NeZero n] (k : ℕ) :
    (1 : Fin n) + cycleStep hn k = cycleStep hn (k + 1) := by
  ext
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.add_comm 1 k]

/-- Canonical clockwise (`+1` step) walk of length `ℓ` starting at `i` in `cycleGraph n`
for `3 ≤ n`. -/
def cycleGraphFwdWalk {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ∀ ℓ : ℕ, (cycleGraph n).Walk i (i + cycleStep hn ℓ)
  | 0 => Walk.nil.copy rfl (cycleStep_zero_add hn i).symm
  | ℓ + 1 =>
    have : NeZero n := ⟨by omega⟩
    have hadj : (cycleGraph n).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one hn i
    have hfin : i + 1 + cycleStep hn ℓ = i + cycleStep hn (ℓ + 1) := by
      rw [add_assoc, one_add_cycleStep hn ℓ]
    (Walk.cons hadj (cycleGraphFwdWalk hn (i + 1) ℓ)).copy rfl hfin

@[simp, grind =]
theorem length_cycleGraphFwdWalk {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (ℓ : ℕ) :
    (cycleGraphFwdWalk hn i ℓ).length = ℓ := by
  induction ℓ generalizing i with
  | zero => simp [cycleGraphFwdWalk]
  | succ ℓ ih => simp only [cycleGraphFwdWalk, Walk.length_copy, Walk.length_cons, ih]

@[simp, grind =]
theorem edges_cycleGraphFwdWalk_zero {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraphFwdWalk hn i 0).edges = [] := by simp [cycleGraphFwdWalk]

@[simp, grind =]
theorem edges_cycleGraphFwdWalk_succ {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i : Fin n) (ℓ : ℕ) :
    (cycleGraphFwdWalk hn i (ℓ + 1)).edges =
      s(i, i + 1) :: (cycleGraphFwdWalk hn (i + 1) ℓ).edges := by
  simp [cycleGraphFwdWalk]

/-- Vertex at step `k ≤ ℓ` along `cycleGraphFwdWalk hn i ℓ`. -/
theorem getVert_cycleGraphFwdWalk {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (ℓ k : ℕ) (hk : k ≤ ℓ) :
    (cycleGraphFwdWalk hn i ℓ).getVert k = i + cycleStep hn k := by
  induction ℓ generalizing i k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [cycleGraphFwdWalk, cycleStep_zero_add]
  | succ ℓ ih =>
    cases k with
    | zero =>
      simp [cycleGraphFwdWalk, cycleStep_zero_add]
    | succ k =>
      have : NeZero n := ⟨by omega⟩
      rw [cycleGraphFwdWalk, Walk.getVert_copy, Walk.getVert_cons_succ,
        ih (i + 1) k (by omega), add_assoc, one_add_cycleStep hn k]

/-- Canonical counterclockwise (`-1` step) walk of length `ℓ` starting at `i` in `cycleGraph n`
for `3 ≤ n`. -/
def cycleGraphBwdWalk {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ∀ ℓ : ℕ, (cycleGraph n).Walk i (i - cycleStep hn ℓ)
  | 0 => Walk.nil.copy rfl (cycleStep_zero_sub hn i).symm
  | ℓ + 1 =>
    have : NeZero n := ⟨by omega⟩
    have hadj : (cycleGraph n).Adj i (i - 1) := by
      have h := (TauCeti.cycleGraph_adj_add_one hn (i - 1)).symm
      rwa [sub_add_cancel] at h
    have hfin : i - 1 - cycleStep hn ℓ = i - cycleStep hn (ℓ + 1) := by
      rw [sub_sub, one_add_cycleStep hn ℓ]
    (Walk.cons hadj (cycleGraphBwdWalk hn (i - 1) ℓ)).copy rfl hfin

@[simp, grind =]
theorem length_cycleGraphBwdWalk {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (ℓ : ℕ) :
    (cycleGraphBwdWalk hn i ℓ).length = ℓ := by
  induction ℓ generalizing i with
  | zero => simp [cycleGraphBwdWalk]
  | succ ℓ ih =>
    simp only [cycleGraphBwdWalk, Walk.length_copy, Walk.length_cons, ih]

/-- Vertex at step `k ≤ ℓ` along `cycleGraphBwdWalk hn i ℓ`. -/
theorem getVert_cycleGraphBwdWalk {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (ℓ k : ℕ) (hk : k ≤ ℓ) :
    (cycleGraphBwdWalk hn i ℓ).getVert k = i - cycleStep hn k := by
  induction ℓ generalizing i k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [cycleGraphBwdWalk, cycleStep_zero_sub]
  | succ ℓ ih =>
    cases k with
    | zero =>
      simp [cycleGraphBwdWalk, cycleStep_zero_sub]
    | succ k =>
      have : NeZero n := ⟨by omega⟩
      rw [cycleGraphBwdWalk, Walk.getVert_copy, Walk.getVert_cons_succ,
        ih (i - 1) k (by omega), sub_sub, one_add_cycleStep hn k]

private theorem cycleGraph_step_of_geodesic {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    {w : (cycleGraph n).Walk u v} (hg : w.IsGeodesic) (hpos : 0 < w.length) :
    (∀ k ≤ w.length, w.getVert k = u + cycleStep hn k) ∨
      (∀ k ≤ w.length, w.getVert k = u - cycleStep hn k) := by
  have : NeZero n := ⟨by omega⟩
  have h1_step : cycleStep hn 1 = 1 := by
    ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  cases w with
  | nil => simp at hpos
  | @cons _ b _ hadj w' =>
    have hstep := TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj
    rcases hstep with rfl | hprev
    · refine Or.inl ?_
      intro k hk
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        match k with
        | 0 => simp [cycleStep_zero_add]
        | 1 => simp [h1_step]
        | k + 2 =>
          have ih0 := ih k (by omega) (by omega)
          have ih1 := ih (k + 1) (by omega) (by omega)
          have hadjk : (cycleGraph n).Adj ((Walk.cons hadj w').getVert (k + 1))
              ((Walk.cons hadj w').getVert (k + 2)) :=
            Walk.adj_getVert_succ (Walk.cons hadj w') (by omega)
          have hd_prev : (cycleGraph n).dist u ((Walk.cons hadj w').getVert k) = k := by
            simpa using hg.dist_getVert (Nat.zero_le k) (by omega)
          have hd_next : (cycleGraph n).dist u ((Walk.cons hadj w').getVert (k + 2)) = k + 2 := by
            simpa using hg.dist_getVert (Nat.zero_le (k + 2)) hk
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadjk with hadd | hsub
          · rw [hadd, ih1, add_assoc]
            congr 1
            rw [add_comm, one_add_cycleStep hn (k + 1)]
          · exfalso
            have heq_prev : (Walk.cons hadj w').getVert (k + 2) =
                (Walk.cons hadj w').getVert k := by
              have hplus : (Walk.cons hadj w').getVert (k + 2) + 1 =
                  (Walk.cons hadj w').getVert (k + 1) := hsub.symm
              have hstep0 : (Walk.cons hadj w').getVert k + 1 =
                  (Walk.cons hadj w').getVert (k + 1) := by
                rw [ih0, ih1, add_assoc]
                congr 1
                rw [add_comm, one_add_cycleStep hn k]
              exact add_right_cancel (hplus.trans hstep0.symm)
            rw [heq_prev, hd_prev] at hd_next
            omega
    · have hb : b = u - 1 := by rw [hprev]; simp
      subst hb
      refine Or.inr ?_
      intro k hk
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        match k with
        | 0 => simp [cycleStep_zero_sub]
        | 1 => simp [h1_step]
        | k + 2 =>
          have ih0 := ih k (by omega) (by omega)
          have ih1 := ih (k + 1) (by omega) (by omega)
          have hadjk : (cycleGraph n).Adj ((Walk.cons hadj w').getVert (k + 1))
              ((Walk.cons hadj w').getVert (k + 2)) :=
            Walk.adj_getVert_succ (Walk.cons hadj w') (by omega)
          have hd_prev : (cycleGraph n).dist u ((Walk.cons hadj w').getVert k) = k := by
            simpa using hg.dist_getVert (Nat.zero_le k) (by omega)
          have hd_next : (cycleGraph n).dist u ((Walk.cons hadj w').getVert (k + 2)) = k + 2 := by
            simpa using hg.dist_getVert (Nat.zero_le (k + 2)) hk
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadjk with hadd | hsub
          · exfalso
            have heq_prev : (Walk.cons hadj w').getVert (k + 2) =
                (Walk.cons hadj w').getVert k := by
              have hstep0 : (Walk.cons hadj w').getVert k - 1 =
                  (Walk.cons hadj w').getVert (k + 1) := by
                rw [ih0, ih1, sub_sub]
                congr 1
                rw [add_comm, one_add_cycleStep hn k]
              rw [hadd, ← hstep0, sub_add_cancel]
            rw [heq_prev, hd_prev] at hd_next
            omega
          · have hsub' : (Walk.cons hadj w').getVert (k + 2) =
                (Walk.cons hadj w').getVert (k + 1) - 1 := by
              rw [hsub]; simp
            rw [hsub', ih1, sub_sub]
            congr 1
            rw [add_comm, one_add_cycleStep hn (k + 1)]

private theorem isGeodesic_cycleGraphFwdWalk {n : ℕ} (hn : 3 ≤ n) (i : Fin n)
    {ℓ : ℕ} (hℓ : ℓ ≤ n / 2) : (cycleGraphFwdWalk hn i ℓ).IsGeodesic := by
  have : NeZero n := ⟨by omega⟩
  rw [Walk.isGeodesic_iff, length_cycleGraphFwdWalk, dist_cycleGraph, cycleDist_def,
    add_sub_cancel_left]
  have hlt : ℓ < n := by omega
  have hv1 : (cycleStep hn ℓ).val = ℓ := by simp [Nat.mod_eq_of_lt hlt]
  have hv2 : (i - (i + cycleStep hn ℓ)).val = (-cycleStep hn ℓ).val := by
    congr 1; abel
  rw [hv1, hv2, Fin.val_neg, hv1]
  split_ifs with h0
  · have hℓ0 : ℓ = 0 := by rw [← hv1, h0]; rfl
    subst hℓ0; simp
  · exact (min_eq_left (by omega)).symm

private theorem isGeodesic_cycleGraphBwdWalk {n : ℕ} (hn : 3 ≤ n) (i : Fin n)
    {ℓ : ℕ} (hℓ : ℓ ≤ n / 2) : (cycleGraphBwdWalk hn i ℓ).IsGeodesic := by
  have : NeZero n := ⟨by omega⟩
  rw [Walk.isGeodesic_iff, length_cycleGraphBwdWalk, dist_cycleGraph, cycleDist_def]
  have hlt : ℓ < n := by omega
  have hv1 : (i - (i - cycleStep hn ℓ)).val = ℓ := by
    rw [sub_sub_cancel]; simp [Nat.mod_eq_of_lt hlt]
  have hv2 : (i - cycleStep hn ℓ - i).val = (-cycleStep hn ℓ).val := by
    congr 1; abel
  rw [hv1, hv2, Fin.val_neg, val_cycleStep, Nat.mod_eq_of_lt hlt]
  split_ifs with h0
  · have hℓ0 : ℓ = 0 := by
      have := congrArg Fin.val h0
      simpa [Nat.mod_eq_of_lt hlt] using this
    subst hℓ0; simp
  · exact (min_eq_right (by omega)).symm

/-- Canonical clockwise directed geodesic of length `ℓ ∈ [1, n / 2]` starting at `i` in
`cycleGraph n`. -/
def cycleGraphFwdGeodesic {n : ℕ} (hn : 3 ≤ n) (i : Fin n)
    (ℓ : Finset.Icc 1 (n / 2)) : DirectedGeodesic (cycleGraph n) where
  fst := i
  snd := i + cycleStep hn ℓ.1
  walk := cycleGraphFwdWalk hn i ℓ.1
  isGeodesic := isGeodesic_cycleGraphFwdWalk hn i (Finset.mem_Icc.mp ℓ.2).2
  length_pos := by rw [length_cycleGraphFwdWalk]; exact (Finset.mem_Icc.mp ℓ.2).1

@[simp, grind =]
theorem edges_cycleGraphFwdGeodesic {n : ℕ} (hn : 3 ≤ n) (i : Fin n)
    (ℓ : Finset.Icc 1 (n / 2)) :
    (cycleGraphFwdGeodesic hn i ℓ).walk.edges = (cycleGraphFwdWalk hn i ℓ.1).edges := by
  rfl

/-- Every undirected geodesic path in `cycleGraph n` (`3 ≤ n`) is uniquely represented by its
canonical clockwise walk `cycleGraphFwdWalk hn i ℓ` with `i : Fin n` and `1 ≤ ℓ ≤ n / 2`. -/
noncomputable def geodesicPathCycleGraphEquiv {n : ℕ} (hn : 3 ≤ n) :
    GeodesicPath (cycleGraph n) ≃ (Fin n × Finset.Icc 1 (n / 2)) := by
  have : NeZero n := ⟨by omega⟩
  let toPath : Fin n × Finset.Icc 1 (n / 2) → GeodesicPath (cycleGraph n) :=
    fun ⟨i, ℓ⟩ ↦ GeodesicPath.mk (cycleGraphFwdGeodesic hn i ℓ)
  have hinj : Function.Injective toPath := by
    rintro ⟨i₁, ⟨ℓ₁, hℓ₁⟩⟩ ⟨i₂, ⟨ℓ₂, hℓ₂⟩⟩ heq
    have h1 := Finset.mem_Icc.mp hℓ₁
    have h2 := Finset.mem_Icc.mp hℓ₂
    have hlen : ℓ₁ = ℓ₂ := by
      have := congrArg GeodesicPath.length heq
      simpa [toPath, cycleGraphFwdGeodesic] using this
    subst hlen
    dsimp [toPath, cycleGraphFwdGeodesic] at heq
    rw [GeodesicPath.mk_eq_mk_iff] at heq
    rcases heq with heq | heq
    · have hfst : i₁ = i₂ := congrArg DirectedGeodesic.fst heq
      subst hfst; rfl
    · exfalso
      have hv1 : (cycleGraphFwdWalk hn i₁ ℓ₁).getVert 1 = i₁ + 1 := by
        have h1s : cycleStep hn 1 = 1 := by ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
        rw [getVert_cycleGraphFwdWalk hn i₁ ℓ₁ 1 h1.1, h1s]
      have hv2 : (cycleGraphFwdWalk hn i₂ ℓ₁).reverse.getVert 1 =
          i₂ + cycleStep hn ℓ₁ - 1 := by
        rw [Walk.getVert_reverse, length_cycleGraphFwdWalk,
          getVert_cycleGraphFwdWalk hn i₂ ℓ₁ (ℓ₁ - 1) (Nat.sub_le _ _)]
        have hstep : i₂ + cycleStep hn (ℓ₁ - 1) + 1 = i₂ + cycleStep hn ℓ₁ := by
          rw [add_assoc]; congr 1
          rw [add_comm, one_add_cycleStep hn (ℓ₁ - 1), Nat.sub_add_cancel h1.1]
        rw [← hstep, add_sub_cancel_right]
      have h0 := congrArg (fun p : DirectedGeodesic (cycleGraph n) ↦ p.walk.getVert 0) heq
      have h0' : i₁ = i₂ + cycleStep hn ℓ₁ := by simpa [DirectedGeodesic.reverse_walk] using h0
      have hget1 := congrArg (fun p : DirectedGeodesic (cycleGraph n) ↦ p.walk.getVert 1) heq
      have hget1' : (cycleGraphFwdWalk hn i₁ ℓ₁).getVert 1 =
          (cycleGraphFwdWalk hn i₂ ℓ₁).reverse.getVert 1 := by
        simpa [DirectedGeodesic.reverse_walk] using hget1
      rw [hv1, hv2, ← h0'] at hget1'
      have h20 : (1 : Fin n) + 1 = 0 := by
        calc (1 : Fin n) + 1 = (i₁ + 1) - (i₁ - 1) := by abel
          _ = (i₁ - 1) - (i₁ - 1) := by rw [hget1']
          _ = 0 := sub_self _
      have h20v := congrArg Fin.val h20
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt (by omega : 2 < n)] at h20v
  have hsurj : Function.Surjective toPath := by
    intro P
    induction P using GeodesicPath.ind with
    | h p =>
      have hle_half : p.walk.length ≤ n / 2 := by
        have := p.isGeodesic
        change p.walk.length = (cycleGraph n).dist p.fst p.snd at this
        rw [dist_cycleGraph] at this
        exact this ▸ cycleDist_le_half p.fst p.snd
      rcases cycleGraph_step_of_geodesic hn p.isGeodesic p.length_pos with hfwd | hbwd
      · refine ⟨⟨p.fst, ⟨p.walk.length, Finset.mem_Icc.mpr ⟨p.length_pos, hle_half⟩⟩⟩, ?_⟩
        dsimp [toPath, cycleGraphFwdGeodesic]; congr 1
        apply DirectedGeodesic.ext_support
        apply List.ext_getElem (by simp [p.walk.length_support])
        intro k hk1 hk2
        simp only [Walk.support_getElem_eq_getVert]
        have hk : k ≤ p.walk.length := by rw [Walk.length_support] at hk2; omega
        rw [getVert_cycleGraphFwdWalk hn p.fst p.walk.length k hk, hfwd k hk]
      · refine ⟨⟨p.snd, ⟨p.walk.length, Finset.mem_Icc.mpr ⟨p.length_pos, hle_half⟩⟩⟩, ?_⟩
        dsimp [toPath, cycleGraphFwdGeodesic]
        rw [GeodesicPath.mk_eq_mk_iff]; right
        apply DirectedGeodesic.ext_support
        rw [DirectedGeodesic.support_reverse_walk]
        apply List.ext_getElem (by simp [p.walk.length_support])
        intro k hk1 hk2
        simp only [Walk.support_getElem_eq_getVert]
        have hk : k ≤ p.walk.length := by
          rw [Walk.length_support, Walk.length_reverse] at hk2; omega
        have hpsnd : p.snd = p.fst - cycleStep hn p.walk.length := by
          simpa using hbwd p.walk.length le_rfl
        rw [Walk.getVert_reverse, getVert_cycleGraphFwdWalk hn p.snd p.walk.length k hk,
          hbwd (p.walk.length - k) (Nat.sub_le _ _)]
        have hsum_step : cycleStep hn (p.walk.length - k) + cycleStep hn k =
            cycleStep hn p.walk.length := by
          ext
          simp only [Fin.val_add, val_cycleStep, Nat.mod_eq_of_lt (by omega : p.walk.length < n),
            Nat.mod_eq_of_lt (by omega : k < n),
            Nat.mod_eq_of_lt (by omega : p.walk.length - k < n)]
          rw [Nat.sub_add_cancel hk, Nat.mod_eq_of_lt (by omega : p.walk.length < n)]
        calc p.snd + cycleStep hn k
            = (p.fst - cycleStep hn p.walk.length) + cycleStep hn k := congrArg (· + _) hpsnd
          _ = p.fst - cycleStep hn (p.walk.length - k) := by rw [← hsum_step]; abel
  exact (Equiv.ofBijective toPath ⟨hinj, hsurj⟩).symm

@[simp, grind =]
theorem geodesicPathCycleGraphEquiv_symm_apply {n : ℕ} (hn : 3 ≤ n)
    (x : Fin n × Finset.Icc 1 (n / 2)) :
    (geodesicPathCycleGraphEquiv hn).symm x =
      GeodesicPath.mk (cycleGraphFwdGeodesic hn x.1 x.2) := by
  change (Equiv.ofBijective _ _).symm.symm x = _
  rfl

/-- Geodesic path number of `cycleGraph n` for `3 ≤ n`:
$t_{\mathrm{gp}}(C_n) = n \lfloor n / 2 \rfloor$. -/
theorem geodesicPathNum_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    geodesicPathNum (cycleGraph n) = n * (n / 2) := by
  rw [geodesicPathNum_def, Nat.card_congr (geodesicPathCycleGraphEquiv hn),
    Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_coe, Nat.card_Icc]
  have hsub : n / 2 + 1 - 1 = n / 2 := by omega
  rw [hsub]

/-- For an odd cycle $C_{2k + 1}$ ($k \ge 1$), $t_{\mathrm{gp}}(C_{2k + 1}) = k(2k + 1)$. -/
theorem geodesicPathNum_cycleGraph_odd {k : ℕ} (hk : 1 ≤ k) :
    geodesicPathNum (cycleGraph (2 * k + 1)) = k * (2 * k + 1) := by
  rw [geodesicPathNum_cycleGraph (by omega)]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv, mul_comm]

/-- For an even cycle $C_{2k}$ ($k \ge 2$), $t_{\mathrm{gp}}(C_{2k}) = 2k^2$. -/
theorem geodesicPathNum_cycleGraph_even {k : ℕ} (hk : 2 ≤ k) :
    geodesicPathNum (cycleGraph (2 * k)) = 2 * k ^ 2 := by
  rw [geodesicPathNum_cycleGraph (by omega)]
  have hdiv : (2 * k) / 2 = k := by omega
  rw [hdiv]
  ring

/-- For `n ≥ 3`, `cycleGraph n` is edge-transitive. -/
theorem isEdgeTransitive_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).IsEdgeTransitive := by
  have : NeZero n := ⟨by omega⟩
  have hrep : ∀ u v : Fin n, (cycleGraph n).Adj u v →
      ∃ σ : cycleGraph n ≃g cycleGraph n, s(σ u, σ v) = s(0, 1) := by
    intro u v huv
    let rot (c : Fin n) : cycleGraph n ≃g cycleGraph n :=
      { toEquiv := Equiv.addRight c
        map_rel_iff' := by
          intro a b
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
          simp [cycleGraph_adj] }
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | hu
    · exact ⟨rot (-u), by simp [rot]⟩
    · refine ⟨rot (-v), ?_⟩
      rw [hu]; simp [rot, Sym2.eq_swap]
  intro u₁ v₁ u₂ v₂ h₁ h₂
  obtain ⟨σ₁, hσ₁⟩ := hrep u₁ v₁ h₁
  obtain ⟨σ₂, hσ₂⟩ := hrep u₂ v₂ h₂
  refine ⟨σ₁.trans σ₂.symm, ?_⟩
  have hmap1 : s(σ₂.symm (σ₁ u₁), σ₂.symm (σ₁ v₁)) = Sym2.map σ₂.symm s(σ₁ u₁, σ₁ v₁) := rfl
  have hmap2 : Sym2.map σ₂.symm s(σ₂ u₂, σ₂ v₂) = s(u₂, v₂) := by
    simp [Sym2.map_mk]
  change s(σ₂.symm (σ₁ u₁), σ₂.symm (σ₁ v₁)) = s(u₂, v₂)
  rw [hmap1, hσ₁, ← hσ₂, hmap2]

/-- Every edge of `cycleGraph n` (`3 ≤ n`) belongs to `(n / 2) * (n / 2 + 1) / 2` geodesic
paths. -/
theorem edgeGeodesicCount_cycleGraph {n : ℕ} (hn : 3 ≤ n) (e : (cycleGraph n).edgeSet) :
    edgeGeodesicCount (cycleGraph n) e = (n / 2) * (n / 2 + 1) / 2 := by
  classical
  have : NeZero n := ⟨by omega⟩
  have := Fintype.ofFinite (GeodesicPath (cycleGraph n))
  let f1 : (cycleGraph n).EdgeLabeling ℕ := fun _ ↦ 1
  have hsum :
      ∑ x : (cycleGraph n).edgeSet, edgeGeodesicCount (cycleGraph n) x =
        ∑ P : GeodesicPath (cycleGraph n), P.length := by
    have h1 := sum_weight_eq_sum_edgeGeodesicCount (G := cycleGraph n) f1
    have h1' : ∑ P : GeodesicPath (cycleGraph n), P.weight f1 =
        ∑ x : (cycleGraph n).edgeSet, edgeGeodesicCount (cycleGraph n) x := by
      simpa [f1] using h1
    rw [← h1']
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [GeodesicPath.weight_def]
    simp [f1, P.card_edgeFinset]
  have hlen_sum :
      ∑ P : GeodesicPath (cycleGraph n), P.length =
        n * ∑ ℓ ∈ Finset.Icc 1 (n / 2), ℓ := by
    let φ := geodesicPathCycleGraphEquiv hn
    have hφ_len : ∀ P : GeodesicPath (cycleGraph n), P.length = ((φ P).2 : ℕ) := by
      intro P
      have hP : (geodesicPathCycleGraphEquiv hn).symm (φ P) = P := φ.left_inv P
      conv_lhs => rw [← hP]
      simp [geodesicPathCycleGraphEquiv_symm_apply, cycleGraphFwdGeodesic]
    rw [Fintype.sum_equiv φ _ (fun x : Fin n × Finset.Icc 1 (n / 2) ↦ (x.2 : ℕ)) hφ_len]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    congr 1
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach (Finset.Icc 1 (n / 2)) (fun ℓ ↦ ℓ)
  have htri : 2 * ∑ ℓ ∈ Finset.Icc 1 (n / 2), ℓ = (n / 2) * (n / 2 + 1) := by
    have hs : Finset.Icc 0 (n / 2) = insert 0 (Finset.Icc 1 (n / 2)) := by
      ext x; simp [Finset.mem_Icc]; omega
    have heq : Finset.Icc 0 (n / 2) = Finset.range (n / 2 + 1) := by
      ext x; simp [Finset.mem_Icc, Finset.mem_range]
    have h0 : ∑ ℓ ∈ Finset.Icc 1 (n / 2), ℓ = ∑ ℓ ∈ Finset.range (n / 2 + 1), ℓ := by
      rw [← heq, hs, Finset.sum_insert (by simp), zero_add]
    rw [h0]
    induction (n / 2) with
    | zero => simp
    | succ d ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hcard_e : Fintype.card (cycleGraph n).edgeSet = n := by
    rw [← edgeFinset_card]
    have h2m := (cycleGraph n).sum_degrees_eq_twice_card_edges.symm
    have hdeg : ∀ v : Fin n, (cycleGraph n).degree v = 2 := fun v ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      exact cycleGraph_degree_three_le
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2m
    omega
  have hconst : ∀ x : (cycleGraph n).edgeSet,
      edgeGeodesicCount (cycleGraph n) x = edgeGeodesicCount (cycleGraph n) e :=
    fun x ↦ IsEdgeTransitive.edgeGeodesicCount_eq (isEdgeTransitive_cycleGraph hn) x e
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, hcard_e, smul_eq_mul] at hsum
  have h2eq : 2 * (n * edgeGeodesicCount (cycleGraph n) e) = n * ((n / 2) * (n / 2 + 1)) := by
    rw [hsum, hlen_sum, ← htri]; ring
  have hmul_div : 2 * edgeGeodesicCount (cycleGraph n) e = (n / 2) * (n / 2 + 1) :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by linarith)
  omega

/-- Edge-sum identity for a geodesic Leech labeling of `cycleGraph n` (`3 ≤ n`):
`((n / 2) * (n / 2 + 1) / 2) * ∑ e, f e = n * (n / 2) * (n * (n / 2) + 1) / 2`. -/
theorem cycleGraph_edge_sum_of_isGeodesicLeechLabeling {n : ℕ} (hn : 3 ≤ n)
    {f : (cycleGraph n).EdgeLabeling ℕ} (hf : IsGeodesicLeechLabeling (cycleGraph n) f) :
    ((n / 2) * (n / 2 + 1) / 2) * ∑ e : (cycleGraph n).edgeSet, f e =
      geodesicPathNum (cycleGraph n) * (geodesicPathNum (cycleGraph n) + 1) / 2 := by
  classical
  have : NeZero n := ⟨by omega⟩
  let e₀ : (cycleGraph n).edgeSet := ⟨s(0, 1), by simpa using TauCeti.cycleGraph_adj_add_one hn 0⟩
  have hsum := IsEdgeTransitive.mul_sum_eq_half_of_isGeodesicLeechLabeling
    (isEdgeTransitive_cycleGraph hn) hf e₀
  rwa [edgeGeodesicCount_cycleGraph hn e₀] at hsum

end CycleGraphs

/-! ### 2. Complete Bipartite Graphs $K_{a, b}$ -/

section CompleteBipartiteGraphs

private theorem cbAdj_inl_inr {a b : ℕ} (i : Fin a) (j : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).Adj (.inl i) (.inr j) := by simp

private theorem cbAdj_inr_inl {a b : ℕ} (j : Fin b) (i : Fin a) :
    (completeBipartiteGraph (Fin a) (Fin b)).Adj (.inr j) (.inl i) := by simp

/-- Index sum type classifying geodesic paths in `completeBipartiteGraph (Fin a) (Fin b)`:
edges (`Fin a × Fin b`), length-2 paths with endpoints in `Fin a`, and length-2 paths with
endpoints in `Fin b`. -/
abbrev cbGeodesicSum (a b : ℕ) : Type :=
  (Fin a × Fin b) ⊕ (Fin b × { p : Fin a × Fin a // p.1 < p.2 }) ⊕
    (Fin a × { q : Fin b × Fin b // q.1 < q.2 })

/-- Classification of undirected geodesic paths in `completeBipartiteGraph (Fin a) (Fin b)`:
edges (`Fin a × Fin b`), length-2 left-part paths (`Fin b × { p : Fin a × Fin a // p.1 < p.2 }`),
and length-2 right-part paths (`Fin a × { q : Fin b × Fin b // q.1 < q.2 }`). -/
noncomputable def geodesicPathCompleteBipartiteGraphEquiv (a b : ℕ) :
    GeodesicPath (completeBipartiteGraph (Fin a) (Fin b)) ≃ cbGeodesicSum a b := by
  let G := completeBipartiteGraph (Fin a) (Fin b)
  let mkLen2L (j : Fin b) (i₁ i₂ : Fin a) (h : i₁ < i₂) : GeodesicPath G :=
    let h1 : G.Adj (.inl i₁) (.inr j) := cbAdj_inl_inr i₁ j
    let h2 : G.Adj (.inr j) (.inl i₂) := cbAdj_inr_inl j i₂
    let w : G.Walk (.inl i₁) (.inl i₂) := Walk.cons h1 (Walk.cons h2 Walk.nil)
    have hg : w.IsGeodesic := by
      rw [Walk.isGeodesic_iff]
      have : Nonempty (Fin b) := ⟨j⟩
      rw [dist_completeBipartiteGraph_inl_inl_of_ne h.ne]
      simp [w]
    GeodesicPath.mk ⟨.inl i₁, .inl i₂, w, hg, by simp [w]⟩
  let mkLen2R (i : Fin a) (j₁ j₂ : Fin b) (h : j₁ < j₂) : GeodesicPath G :=
    let h1 : G.Adj (.inr j₁) (.inl i) := cbAdj_inr_inl j₁ i
    let h2 : G.Adj (.inl i) (.inr j₂) := cbAdj_inl_inr i j₂
    let w : G.Walk (.inr j₁) (.inr j₂) := Walk.cons h1 (Walk.cons h2 Walk.nil)
    have hg : w.IsGeodesic := by
      rw [Walk.isGeodesic_iff]
      have : Nonempty (Fin a) := ⟨i⟩
      rw [dist_completeBipartiteGraph_inr_inr_of_ne h.ne]
      simp [w]
    GeodesicPath.mk ⟨.inr j₁, .inr j₂, w, hg, by simp [w]⟩
  let fromSum : cbGeodesicSum a b → GeodesicPath G
    | .inl (i, j) => GeodesicPath.ofEdge ⟨s(.inl i, .inr j), cbAdj_inl_inr i j⟩
    | .inr (.inl (j, ⟨(i₁, i₂), h⟩)) => mkLen2L j i₁ i₂ h
    | .inr (.inr (i, ⟨(j₁, j₂), h⟩)) => mkLen2R i j₁ j₂ h
  have hinj : Function.Injective fromSum := by
    intro x₁ x₂ hx
    rcases x₁ with ⟨i₁, j₁⟩ | ⟨j₁, ⟨⟨i₁, i₁'⟩, h₁⟩⟩ | ⟨i₁, ⟨⟨j₁, j₁'⟩, h₁⟩⟩ <;>
      rcases x₂ with ⟨i₂, j₂⟩ | ⟨j₂, ⟨⟨i₂, i₂'⟩, h₂⟩⟩ | ⟨i₂, ⟨⟨j₂, j₂'⟩, h₂⟩⟩
    · simp only [fromSum] at hx
      have he := GeodesicPath.ofEdge_injective hx
      have hs : s((.inl i₁ : Fin a ⊕ Fin b), .inr j₁) = s(.inl i₂, .inr j₂) :=
        congrArg Subtype.val he
      rcases Sym2.eq_iff.mp hs with ⟨hi, hj⟩ | ⟨hi, _⟩
      · cases hi; cases hj; rfl
      · cases hi
    · exfalso
      have hl := congrArg GeodesicPath.length hx
      simp only [fromSum, mkLen2L, GeodesicPath.length_ofEdge, GeodesicPath.length_mk,
        Walk.length_cons, Walk.length_nil] at hl
      omega
    · exfalso
      have hl := congrArg GeodesicPath.length hx
      simp only [fromSum, mkLen2R, GeodesicPath.length_ofEdge, GeodesicPath.length_mk,
        Walk.length_cons, Walk.length_nil] at hl
      omega
    · exfalso
      have hl := congrArg GeodesicPath.length hx
      simp only [fromSum, mkLen2L, GeodesicPath.length_ofEdge, GeodesicPath.length_mk,
        Walk.length_cons, Walk.length_nil] at hl
      omega
    · simp only [fromSum, mkLen2L, GeodesicPath.mk_eq_mk_iff] at hx
      rcases hx with hx | hx
      · have hf := congrArg DirectedGeodesic.fst hx
        have hs := congrArg DirectedGeodesic.snd hx
        have hmid := congrArg (fun p : DirectedGeodesic G ↦ p.walk.getVert 1) hx
        cases hf; cases hs
        simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at hmid
        cases hmid; rfl
      · exfalso
        have hf := congrArg DirectedGeodesic.fst hx
        have hs := congrArg DirectedGeodesic.snd hx
        simp only [DirectedGeodesic.reverse_fst, DirectedGeodesic.reverse_snd] at hf hs
        have hi1 : i₁ = i₂' := Sum.inl.inj hf
        have hi2 : i₁' = i₂ := Sum.inl.inj hs
        subst hi1; subst hi2
        exact absurd (lt_trans h₁ h₂) (lt_irrefl _)
    · exfalso
      simp only [fromSum, mkLen2L, mkLen2R, GeodesicPath.mk_eq_mk_iff] at hx
      rcases hx with hx | hx
      · have hf := congrArg DirectedGeodesic.fst hx
        simp at hf
      · have hf := congrArg DirectedGeodesic.fst hx
        simp at hf
    · exfalso
      have hl := congrArg GeodesicPath.length hx
      simp only [fromSum, mkLen2R, GeodesicPath.length_ofEdge, GeodesicPath.length_mk,
        Walk.length_cons, Walk.length_nil] at hl
      omega
    · exfalso
      simp only [fromSum, mkLen2L, mkLen2R, GeodesicPath.mk_eq_mk_iff] at hx
      rcases hx with hx | hx
      · have hf := congrArg DirectedGeodesic.fst hx
        simp at hf
      · have hf := congrArg DirectedGeodesic.fst hx
        simp at hf
    · simp only [fromSum, mkLen2R, GeodesicPath.mk_eq_mk_iff] at hx
      rcases hx with hx | hx
      · have hf := congrArg DirectedGeodesic.fst hx
        have hs := congrArg DirectedGeodesic.snd hx
        have hmid := congrArg (fun p : DirectedGeodesic G ↦ p.walk.getVert 1) hx
        cases hf; cases hs
        simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at hmid
        cases hmid; rfl
      · exfalso
        have hf := congrArg DirectedGeodesic.fst hx
        have hs := congrArg DirectedGeodesic.snd hx
        simp only [DirectedGeodesic.reverse_fst, DirectedGeodesic.reverse_snd] at hf hs
        have hj1 : j₁ = j₂' := Sum.inr.inj hf
        have hj2 : j₁' = j₂ := Sum.inr.inj hs
        subst hj1; subst hj2
        exact absurd (lt_trans h₁ h₂) (lt_irrefl _)
  have hsurj : Function.Surjective fromSum := by
    intro P
    induction P using GeodesicPath.ind with
    | h p =>
      obtain ⟨u, v, w, hg, hpos⟩ := p
      have hlen2 : w.length ≤ 2 := by
        change w.length = G.dist u v at hg
        cases u with
        | inl i =>
          cases v with
          | inl i' =>
            have hne : i ≠ i' := fun h ↦ by
              subst h
              exact (⟨_, _, w, hg, hpos⟩ : DirectedGeodesic G).fst_ne_snd rfl
            have hadj : ∃ j : Fin b, G.Adj (.inl i) (.inr j) := by
              cases w with
              | nil => simp at hpos
              | @cons _ z _ h1 _ =>
                cases z with
                | inl _ => simp [G] at h1
                | inr j => exact ⟨j, h1⟩
            obtain ⟨j, _⟩ := hadj
            have : Nonempty (Fin b) := ⟨j⟩
            rw [dist_completeBipartiteGraph_inl_inl_of_ne hne] at hg; omega
          | inr j =>
            rw [dist_completeBipartiteGraph_inl_inr] at hg; omega
        | inr j =>
          cases v with
          | inl i =>
            rw [dist_completeBipartiteGraph_inr_inl] at hg; omega
          | inr j' =>
            have hne : j ≠ j' := fun h ↦ by
              subst h
              exact (⟨_, _, w, hg, hpos⟩ : DirectedGeodesic G).fst_ne_snd rfl
            have hadj : ∃ i : Fin a, G.Adj (.inr j) (.inl i) := by
              cases w with
              | nil => simp at hpos
              | @cons _ z _ h1 _ =>
                cases z with
                | inl i => exact ⟨i, h1⟩
                | inr _ => simp [G] at h1
            obtain ⟨i, _⟩ := hadj
            have : Nonempty (Fin a) := ⟨i⟩
            rw [dist_completeBipartiteGraph_inr_inr_of_ne hne] at hg; omega
      cases w with
      | nil => simp at hpos
      | @cons _ z _ h1 w1 =>
        cases w1 with
        | nil =>
          cases u with
          | inl i =>
            cases v with
            | inl _ => simp [G] at h1
            | inr j =>
              refine ⟨.inl (i, j), ?_⟩
              dsimp [fromSum]
              rw [GeodesicPath.ofEdge_s, GeodesicPath.mk_eq_mk_iff]
              left; apply DirectedGeodesic.ext_support
              simp
          | inr j =>
            cases v with
            | inl i =>
              refine ⟨.inl (i, j), ?_⟩
              dsimp [fromSum]
              rw [GeodesicPath.ofEdge_s, GeodesicPath.mk_eq_mk_iff]
              right; apply DirectedGeodesic.ext_support
              simp
            | inr _ => simp [G] at h1
        | @cons _ _ _ h2 w2 =>
          cases w2 with
          | nil =>
            have hne : u ≠ v := fun h ↦ by
              cases h
              rw [Walk.isGeodesic_iff, dist_self] at hg
              simp at hg
            cases u with
            | inl i₁ =>
              cases z with
              | inl _ => simp [G] at h1
              | inr j =>
                cases v with
                | inl i₂ =>
                  rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg Sum.inl h)) with hlt | hgt
                  · exact ⟨.inr (.inl (j, ⟨(i₁, i₂), hlt⟩)), rfl⟩
                  · refine ⟨.inr (.inl (j, ⟨(i₂, i₁), hgt⟩)), ?_⟩
                    dsimp [fromSum, mkLen2L]
                    rw [GeodesicPath.mk_eq_mk_iff]; right
                    apply DirectedGeodesic.ext_support; simp [DirectedGeodesic.reverse_walk]
                | inr _ => simp [G] at h2
            | inr j₁ =>
              cases z with
              | inl i =>
                cases v with
                | inl _ => simp [G] at h2
                | inr j₂ =>
                  rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg Sum.inr h)) with hlt | hgt
                  · exact ⟨.inr (.inr (i, ⟨(j₁, j₂), hlt⟩)), rfl⟩
                  · refine ⟨.inr (.inr (i, ⟨(j₂, j₁), hgt⟩)), ?_⟩
                    dsimp [fromSum, mkLen2R]
                    rw [GeodesicPath.mk_eq_mk_iff]; right
                    apply DirectedGeodesic.ext_support; simp [DirectedGeodesic.reverse_walk]
              | inr _ => simp [G] at h1
          | cons _ _ => simp at hlen2
  exact (Equiv.ofBijective fromSum ⟨hinj, hsurj⟩).symm

private theorem card_ordered_pairs (n : ℕ) :
    Fintype.card { p : Fin n × Fin n // p.1 < p.2 } = n.choose 2 := by
  have h1 :
      { p : Fin n × Fin n // p.1 < p.2 } ≃ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)) :=
    { toFun := fun ⟨(a, b), h⟩ ↦ ⟨{a, b}, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair h.ne⟩⟩
      invFun := fun ⟨s, hs⟩ ↦
        have hc : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
        let a := s.min' (Finset.card_pos.mp (by omega))
        let b := (s.erase a).min' (Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]; omega))
        ⟨(a, b), by
          have hb_mem : b ∈ s.erase a := Finset.min'_mem _ _
          have hba : b ≠ a := (Finset.mem_erase.mp hb_mem).1
          have hb_s : b ∈ s := (Finset.mem_erase.mp hb_mem).2
          have ha_le : a ≤ b := Finset.min'_le _ _ hb_s
          exact lt_of_le_of_ne ha_le hba.symm⟩
      left_inv := fun ⟨(a, b), h⟩ ↦ by
        apply Subtype.ext
        have hmin : ({a, b} : Finset (Fin n)).min' (by simp) = a := by
          apply le_antisymm
          · exact Finset.min'_le _ a (by simp)
          · apply Finset.le_min'; intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact le_rfl
            · exact h.le
        have herase : ({a, b} : Finset (Fin n)).erase a = {b} := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun hx ↦ by
            subst hx; exact ⟨h.ne.symm, Or.inr rfl⟩⟩
        ext1
        · exact hmin
        · simp [hmin, herase]
      right_inv := fun ⟨s, hs⟩ ↦ by
        apply Subtype.ext
        have hc : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
        let a := s.min' (Finset.card_pos.mp (by omega))
        let b := (s.erase a).min' (Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]; omega))
        have hsub : {a, b} ⊆ s := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.min'_mem _ _
          · exact (Finset.mem_erase.mp (Finset.min'_mem _ _)).2
        have hne : a ≠ b := (Finset.mem_erase.mp (Finset.min'_mem _ _)).1.symm
        exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hc]) }
  rw [Fintype.card_congr h1, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Geodesic path number of `completeBipartiteGraph (Fin a) (Fin b)`:
$t_{\mathrm{gp}}(K_{a, b}) = ab + b\binom{a}{2} + a\binom{b}{2}$. -/
theorem geodesicPathNum_completeBipartiteGraph (a b : ℕ) :
    geodesicPathNum (completeBipartiteGraph (Fin a) (Fin b)) =
      a * b + b * a.choose 2 + a * b.choose 2 := by
  rw [geodesicPathNum_def, Nat.card_congr (geodesicPathCompleteBipartiteGraphEquiv a b),
    Nat.card_eq_fintype_card]
  simp only [cbGeodesicSum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    card_ordered_pairs]
  ring

/-- For balanced complete bipartite graphs $K_{n, n}$, $t_{\mathrm{gp}}(K_{n, n}) = n^3$. -/
theorem geodesicPathNum_completeBipartiteGraph_self (n : ℕ) :
    geodesicPathNum (completeBipartiteGraph (Fin n) (Fin n)) = n ^ 3 := by
  rw [geodesicPathNum_completeBipartiteGraph]
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  cases n with
  | zero => simp
  | succ m =>
    have hmul : (m + 1) * (m + 1) + (m + 1) * (m + 1).choose 2 + (m + 1) * (m + 1).choose 2 =
        (m + 1) * (m + 1) + (m + 1) * (2 * (m + 1).choose 2) := by ring
    simp only [Nat.add_sub_cancel_right] at h2
    rw [hmul, h2]
    ring

/-- Every complete bipartite graph `completeBipartiteGraph α β` is edge-transitive. -/
theorem isEdgeTransitive_completeBipartiteGraph {α β : Type*} :
    (completeBipartiteGraph α β).IsEdgeTransitive := by
  classical
  intro u₁ v₁ u₂ v₂ h₁ h₂
  have normalize : ∀ u v : α ⊕ β, (completeBipartiteGraph α β).Adj u v →
      ∃ a : α, ∃ b : β, s(u, v) = s(.inl a, .inr b) := fun u v huv ↦ by
    cases u with
    | inl a =>
      cases v with
      | inl _ => simp at huv
      | inr b => exact ⟨a, b, rfl⟩
    | inr b =>
      cases v with
      | inl a => exact ⟨a, b, Sym2.eq_swap⟩
      | inr _ => simp at huv
  obtain ⟨a₁, b₁, he₁⟩ := normalize u₁ v₁ h₁
  obtain ⟨a₂, b₂, he₂⟩ := normalize u₂ v₂ h₂
  refine ⟨completeBipartiteGraphCongr (Equiv.swap a₁ a₂) (Equiv.swap b₁ b₂), ?_⟩
  have hmap : ∀ x y : α ⊕ β,
      s(completeBipartiteGraphCongr (Equiv.swap a₁ a₂) (Equiv.swap b₁ b₂) x,
        completeBipartiteGraphCongr (Equiv.swap a₁ a₂) (Equiv.swap b₁ b₂) y) =
        Sym2.map (completeBipartiteGraphCongr (Equiv.swap a₁ a₂) (Equiv.swap b₁ b₂)) s(x, y) :=
    fun _ _ ↦ rfl
  rw [hmap, he₁, he₂]
  simp [Sym2.map_mk]

/-- Every edge of `completeBipartiteGraph (Fin a) (Fin b)` belongs to `a + b - 1` geodesic
paths. -/
theorem edgeGeodesicCount_completeBipartiteGraph {a b : ℕ}
    (e : (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :
    edgeGeodesicCount (completeBipartiteGraph (Fin a) (Fin b)) e = a + b - 1 := by
  classical
  let G := completeBipartiteGraph (Fin a) (Fin b)
  obtain ⟨p, hp⟩ := e
  induction p using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := hp
    have hnorm : ∃ i : Fin a, ∃ j : Fin b, s(u, v) = s(.inl i, .inr j) := by
      cases u with
      | inl i =>
        cases v with
        | inl _ => simp [G] at huv
        | inr j => exact ⟨i, j, rfl⟩
      | inr j =>
        cases v with
        | inl i => exact ⟨i, j, Sym2.eq_swap⟩
        | inr _ => simp [G] at huv
    obtain ⟨i₀, j₀, hsym⟩ := hnorm
    have ha : 0 < a := Fin.pos i₀
    have hb : 0 < b := Fin.pos j₀
    have := Fintype.ofFinite G.edgeSet
    have := Fintype.ofFinite (GeodesicPath G)
    have hfib_sum :
        edgeGeodesicCount G ⟨s(u, v), hp⟩ =
          (Finset.univ.filter fun x : cbGeodesicSum a b ↦ s(u, v) ∈
            ((geodesicPathCompleteBipartiteGraphEquiv a b).symm x).edgeFinset).card := by
      rw [edgeGeodesicCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_bij
        (fun P _ ↦ geodesicPathCompleteBipartiteGraphEquiv a b P) ?_ ?_ ?_
      · intro P hP
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
        simpa using hP
      · intro P₁ _ P₂ _ h
        exact (geodesicPathCompleteBipartiteGraphEquiv a b).injective h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨(geodesicPathCompleteBipartiteGraphEquiv a b).symm x,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
          (geodesicPathCompleteBipartiteGraphEquiv a b).right_inv x⟩
    rw [hfib_sum]
    have hsymm_eq : ∀ x : cbGeodesicSum a b,
        (geodesicPathCompleteBipartiteGraphEquiv a b).symm x =
          match x with
          | .inl (i, j) =>
            GeodesicPath.ofEdge (G := G) ⟨s(.inl i, .inr j), cbAdj_inl_inr i j⟩
          | .inr (.inl (j, ⟨(i₁, i₂), h⟩)) =>
            GeodesicPath.mk ⟨.inl i₁, .inl i₂,
              Walk.cons (cbAdj_inl_inr i₁ j) (Walk.cons (cbAdj_inr_inl j i₂) Walk.nil),
              by
                rw [Walk.isGeodesic_iff]
                have : Nonempty (Fin b) := ⟨j⟩
                rw [dist_completeBipartiteGraph_inl_inl_of_ne h.ne]; simp,
              by simp⟩
          | .inr (.inr (i, ⟨(j₁, j₂), h⟩)) =>
            GeodesicPath.mk ⟨.inr j₁, .inr j₂,
              Walk.cons (cbAdj_inr_inl j₁ i) (Walk.cons (cbAdj_inl_inr i j₂) Walk.nil),
              by
                rw [Walk.isGeodesic_iff]
                have : Nonempty (Fin a) := ⟨i⟩
                rw [dist_completeBipartiteGraph_inr_inr_of_ne h.ne]; simp,
              by simp⟩ := fun _ ↦ rfl
    have hpred : ∀ x : cbGeodesicSum a b,
        (s(u, v) ∈ ((geodesicPathCompleteBipartiteGraphEquiv a b).symm x).edgeFinset) ↔
          match x with
          | .inl (i, j) => i = i₀ ∧ j = j₀
          | .inr (.inl (j, ⟨(i₁, i₂), _⟩)) => j = j₀ ∧ (i₁ = i₀ ∨ i₂ = i₀)
          | .inr (.inr (i, ⟨(j₁, j₂), _⟩)) => i = i₀ ∧ (j₁ = j₀ ∨ j₂ = j₀) := by
      intro x
      rw [hsym, hsymm_eq x]
      rcases x with ⟨i, j⟩ | ⟨j, ⟨⟨i₁, i₂⟩, hlt⟩⟩ | ⟨i, ⟨⟨j₁, j₂⟩, hlt⟩⟩
      · rw [GeodesicPath.edgeFinset_ofEdge, Finset.mem_singleton, Sym2.eq_iff]
        simp [Sum.inl_injective.eq_iff, Sum.inr_injective.eq_iff, eq_comm]
      · rw [GeodesicPath.mem_edgeFinset_mk]
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
          Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false]
        tauto
      · rw [GeodesicPath.mem_edgeFinset_mk]
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
          Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false]
        tauto
    let filt := Finset.univ.filter fun x : cbGeodesicSum a b ↦
      match x with
      | .inl (i, j) => i = i₀ ∧ j = j₀
      | .inr (.inl (j, ⟨(i₁, i₂), _⟩)) => j = j₀ ∧ (i₁ = i₀ ∨ i₂ = i₀)
      | .inr (.inr (i, ⟨(j₁, j₂), _⟩)) => i = i₀ ∧ (j₁ = j₀ ∨ j₂ = j₀)
    have hfilt_eq :
        (Finset.univ.filter fun x : cbGeodesicSum a b ↦
            s(u, v) ∈ ((geodesicPathCompleteBipartiteGraphEquiv a b).symm x).edgeFinset) =
          filt := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, filt]; exact hpred x
    rw [hfilt_eq]
    have heq :
        { x : cbGeodesicSum a b // x ∈ filt } ≃
          Unit ⊕ { i : Fin a // i ≠ i₀ } ⊕ { j : Fin b // j ≠ j₀ } :=
      { toFun := fun s ↦
          match s.1 with
          | .inl _ => .inl ()
          | .inr (.inl (_, ⟨(i₁, i₂), hlt⟩)) =>
            if hi : i₁ = i₀ then .inr (.inl ⟨i₂, by subst hi; exact hlt.ne.symm⟩)
            else .inr (.inl ⟨i₁, hi⟩)
          | .inr (.inr (_, ⟨(j₁, j₂), hlt⟩)) =>
            if hj : j₁ = j₀ then .inr (.inr ⟨j₂, by subst hj; exact hlt.ne.symm⟩)
            else .inr (.inr ⟨j₁, hj⟩)
        invFun := fun
          | .inl () => ⟨.inl (i₀, j₀), by simp [filt]⟩
          | .inr (.inl ⟨i, hi⟩) =>
            if hlt : i < i₀ then ⟨.inr (.inl (j₀, ⟨(i, i₀), hlt⟩)), by simp [filt]⟩
            else ⟨.inr (.inl (j₀, ⟨(i₀, i), lt_of_le_of_ne (not_lt.mp hlt) hi.symm⟩)),
              by simp [filt]⟩
          | .inr (.inr ⟨j, hj⟩) =>
            if hlt : j < j₀ then ⟨.inr (.inr (i₀, ⟨(j, j₀), hlt⟩)), by simp [filt]⟩
            else ⟨.inr (.inr (i₀, ⟨(j₀, j), lt_of_le_of_ne (not_lt.mp hlt) hj.symm⟩)),
              by simp [filt]⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with ⟨i, j⟩ | ⟨j, ⟨⟨i₁, i₂⟩, h⟩⟩ | ⟨i, ⟨⟨j₁, j₂⟩, h⟩⟩
          · simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases hx with ⟨rfl, rfl⟩; rfl
          · simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases hx with ⟨rfl, rfl | rfl⟩
            · simp [not_lt.mpr h.le]
            · simp [h.ne, h]
          · simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases hx with ⟨rfl, rfl | rfl⟩
            · simp [not_lt.mpr h.le]
            · simp [h.ne, h]
        right_inv := fun
          | .inl () => rfl
          | .inr (.inl ⟨i, hi⟩) => by
            by_cases hlt : i < i₀
            · simp [hlt, hi]
            · simp [hlt]
          | .inr (.inr ⟨j, hj⟩) => by
            by_cases hlt : j < j₀
            · simp [hlt, hj]
            · simp [hlt] }
    rw [← Fintype.card_coe, Fintype.card_congr heq]
    have hca : Fintype.card { i : Fin a // i ≠ i₀ } = a - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have h1 : Fintype.card { x : Fin a // x = i₀ } = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨i₀, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
      rw [h1]
    have hcb : Fintype.card { j : Fin b // j ≠ j₀ } = b - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have h1 : Fintype.card { x : Fin b // x = j₀ } = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨j₀, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
      rw [h1]
    simp only [Fintype.card_sum, Fintype.card_unit, hca, hcb]
    omega

/-- Every edge of $K_{n, n}$ ($1 \le n$) belongs to $2n - 1$ geodesic paths. -/
theorem edgeGeodesicCount_completeBipartiteGraph_self {n : ℕ}
    (e : (completeBipartiteGraph (Fin n) (Fin n)).edgeSet) :
    edgeGeodesicCount (completeBipartiteGraph (Fin n) (Fin n)) e = 2 * n - 1 := by
  rw [edgeGeodesicCount_completeBipartiteGraph]
  omega

end CompleteBipartiteGraphs

/-! ### 3. Wheel Graphs $W_n$ ($n \ge 5$) -/

section WheelGraphs

/-- Index sum type classifying undirected geodesic paths in `wheelGraph m` (`4 ≤ m`):
`m` spokes, `m` rim edges, `m` clockwise rim length-2 paths, and hub-centered length-2 paths
between non-adjacent rim vertices `i < j`. -/
abbrev wheelGeodesicClass (m : ℕ) : Type :=
  Fin m ⊕ Fin m ⊕ Fin m ⊕ { p : Fin m × Fin m // p.1 < p.2 ∧ ¬ (cycleGraph m).Adj p.1 p.2 }

/-- Classification equivalence for undirected geodesic paths in `wheelGraph m` (`4 ≤ m`). -/
noncomputable def geodesicPathWheelGraphEquiv {m : ℕ} (hm : 4 ≤ m) :
    GeodesicPath (wheelGraph m) ≃ wheelGeodesicClass m := by
  have : NeZero m := ⟨by omega⟩
  have hm3 : 3 ≤ m := by omega
  let W := wheelGraph m
  have hdist_rim_nonadj : ∀ {i j : Fin m}, ¬ (cycleGraph m).Adj i j → i ≠ j →
      W.dist (.some i) (.some j) = 2 := by
    intro i j hna hne
    have hed : W.edist (.some i) (.some j) = 2 := by
      rw [edist_eq_two_iff]
      refine ⟨by simpa using hne, by simpa [W], ⟨none, by simp [W, mem_commonNeighbors]⟩⟩
    rw [_root_.SimpleGraph.dist, hed]; rfl
  let mkSpoke (i : Fin m) : GeodesicPath W :=
    GeodesicPath.ofEdge
      ⟨s(none, some i), show W.Adj none (some i) from wheelGraph_adj.mpr trivial⟩
  let mkRimEdge (i : Fin m) : GeodesicPath W :=
    GeodesicPath.ofEdge ⟨s(some i, some (i + 1)),
      show W.Adj (some i) (some (i + 1)) from
        wheelGraph_adj.mpr (TauCeti.cycleGraph_adj_add_one hm3 i)⟩
  have h11 : (1 : Fin m) + 1 = 2 := by
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : 2 < m)]
  have h21 : (2 : Fin m) + 1 = 3 := by
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : 2 < m),
      Nat.mod_eq_of_lt (by omega : 3 < m)]
  let mkRimLen2 (i : Fin m) : GeodesicPath W :=
    let h1 : W.Adj (some i) (some (i + 1)) :=
      wheelGraph_adj.mpr (TauCeti.cycleGraph_adj_add_one hm3 i)
    let h2 : W.Adj (some (i + 1)) (some (i + 2)) := by
      refine wheelGraph_adj.mpr ?_
      simpa [add_assoc, h11] using TauCeti.cycleGraph_adj_add_one hm3 (i + 1)
    have hne : i ≠ i + 2 := by
      intro h
      have h20 : (2 : Fin m) = 0 := by
        calc (2 : Fin m) = (i + 2) - i := by abel
          _ = i - i := by rw [← h]
          _ = 0 := sub_self _
      have h2v := congrArg Fin.val h20
      simp [Nat.mod_eq_of_lt (by omega : 2 < m)] at h2v
    have hna : ¬ (cycleGraph m).Adj i (i + 2) := by
      intro hadj
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h1' | h2'
      · have : (1 : Fin m) = 0 := by
          calc (1 : Fin m) = (i + 1 + 1) - (i + 1) := by abel
            _ = (i + 2) - (i + 1) := by rw [add_assoc, h11]
            _ = (i + 1) - (i + 1) := by rw [← h1']
            _ = 0 := sub_self _
        have hv := congrArg Fin.val this
        simp [Nat.mod_eq_of_lt (by omega : 1 < m)] at hv
      · have h30 : (3 : Fin m) = 0 := by
          calc (3 : Fin m) = (i + (2 + 1)) - i := by rw [h21]; abel
            _ = (i + 2 + 1) - i := by rw [add_assoc]
            _ = i - i := by rw [← h2']
            _ = 0 := sub_self _
        have hv := congrArg Fin.val h30
        simp [Nat.mod_eq_of_lt (by omega : 3 < m)] at hv
    let w : W.Walk (some i) (some (i + 2)) := Walk.cons h1 (Walk.cons h2 Walk.nil)
    GeodesicPath.mk ⟨some i, some (i + 2), w, by
      rw [Walk.isGeodesic_iff, hdist_rim_nonadj hna hne]; simp [w], by simp [w]⟩
  let mkHubLen2 (i j : Fin m) (hlt : i < j) (hna : ¬ (cycleGraph m).Adj i j) : GeodesicPath W :=
    let h1 : W.Adj (some i) none := wheelGraph_adj.mpr trivial
    let h2 : W.Adj none (some j) := wheelGraph_adj.mpr trivial
    let w : W.Walk (some i) (some j) := Walk.cons h1 (Walk.cons h2 Walk.nil)
    GeodesicPath.mk ⟨some i, some j, w, by
      rw [Walk.isGeodesic_iff, hdist_rim_nonadj hna hlt.ne]; simp [w], by simp [w]⟩
  let fromClass : wheelGeodesicClass m → GeodesicPath W
    | .inl i => mkSpoke i
    | .inr (.inl i) => mkRimEdge i
    | .inr (.inr (.inl i)) => mkRimLen2 i
    | .inr (.inr (.inr ⟨(i, j), hlt, hna⟩)) => mkHubLen2 i j hlt hna
  have hinj : Function.Injective fromClass := by
    intro x₁ x₂ hx
    have hlen_ne : ∀ {P Q : GeodesicPath W}, P.length = 1 → Q.length = 2 → P ≠ Q := by
      intro P Q hP hQ h; rw [h, hQ] at hP; exact absurd hP (by decide)
    rcases x₁ with i₁ | i₁ | i₁ | ⟨⟨i₁, j₁⟩, hlt₁, hna₁⟩ <;>
      rcases x₂ with i₂ | i₂ | i₂ | ⟨⟨i₂, j₂⟩, hlt₂, hna₂⟩
    · have hs : s((none : Option (Fin m)), some i₁) = s(none, some i₂) :=
        congrArg Subtype.val (GeodesicPath.ofEdge_injective hx)
      rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h, _⟩
      · cases h; rfl
      · cases h
    · have hs := congrArg Subtype.val (GeodesicPath.ofEdge_injective hx)
      rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · exact (hlen_ne (GeodesicPath.length_ofEdge _) (by simp [fromClass, mkRimLen2]) hx).elim
    · exact (hlen_ne (GeodesicPath.length_ofEdge _) (by simp [fromClass, mkHubLen2]) hx).elim
    · have hs := congrArg Subtype.val (GeodesicPath.ofEdge_injective hx)
      rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
    · have hs := congrArg Subtype.val (GeodesicPath.ofEdge_injective hx)
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h1; rfl
      · exfalso
        have hi1 : i₁ = i₂ + 1 := Option.some.inj h1
        have hi2 : i₁ + 1 = i₂ := Option.some.inj h2
        have h20 : (2 : Fin m) = 0 := by
          calc (2 : Fin m) = (i₂ + (1 + 1)) - i₂ := by rw [h11]; abel
            _ = (i₂ + 1 + 1) - i₂ := by rw [add_assoc]
            _ = i₂ - i₂ := by rw [← hi1, hi2]
            _ = 0 := sub_self _
        have hv := congrArg Fin.val h20
        simp [Nat.mod_eq_of_lt (by omega : 2 < m)] at hv
    · exact (hlen_ne (GeodesicPath.length_ofEdge _) (by simp [fromClass, mkRimLen2]) hx).elim
    · exact (hlen_ne (GeodesicPath.length_ofEdge _) (by simp [fromClass, mkHubLen2]) hx).elim
    · exact (hlen_ne (GeodesicPath.length_ofEdge _) (by simp [fromClass, mkRimLen2]) hx.symm).elim
    · exact (hlen_ne (GeodesicPath.length_ofEdge _) (by simp [fromClass, mkRimLen2]) hx.symm).elim
    · simp only [fromClass, mkRimLen2, GeodesicPath.mk_eq_mk_iff] at hx
      rcases hx with hx | hx
      · have h1 := congrArg (fun p : DirectedGeodesic W ↦ p.walk.support[1]?) hx
        simp only [Walk.support_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at h1
        exact congrArg (fun x ↦ Sum.inr (Sum.inr (Sum.inl x))) (add_right_cancel h1)
      · exfalso
        have hf : i₁ = i₂ + 2 := by simpa using congrArg DirectedGeodesic.fst hx
        have h1 : i₁ + 1 = i₂ + 1 := by
          simpa using congrArg (fun p : DirectedGeodesic W ↦ p.walk.support.tail.head?) hx
        have h20 : (2 : Fin m) = 0 := by
          calc (2 : Fin m) = (i₂ + 2) - i₂ := by abel
            _ = i₁ - i₂ := by rw [← hf]
            _ = (i₁ + 1) - (i₂ + 1) := by abel
            _ = 0 := by rw [h1, sub_self]
        have hv := congrArg Fin.val h20
        simp [Nat.mod_eq_of_lt (by omega : 2 < m)] at hv
    · exfalso
      simp only [fromClass, mkRimLen2, mkHubLen2, GeodesicPath.mk_eq_mk_iff] at hx
      rcases hx with hx | hx
      · have h1 := congrArg (fun p : DirectedGeodesic W ↦ p.walk.support[1]?) hx; simp at h1
      · have h1 := congrArg (fun p : DirectedGeodesic W ↦ p.walk.support[1]?) hx; simp at h1
    · exact (hlen_ne (GeodesicPath.length_ofEdge _) (by simp [fromClass, mkHubLen2]) hx.symm).elim
    · exact (hlen_ne (GeodesicPath.length_ofEdge _) (by simp [fromClass, mkHubLen2]) hx.symm).elim
    · exfalso
      simp only [fromClass, mkRimLen2, mkHubLen2, GeodesicPath.mk_eq_mk_iff] at hx
      rcases hx with hx | hx
      · have h1 := congrArg (fun p : DirectedGeodesic W ↦ p.walk.support[1]?) hx; simp at h1
      · have h1 := congrArg (fun p : DirectedGeodesic W ↦ p.walk.support[1]?) hx; simp at h1
    · simp only [fromClass, mkHubLen2, GeodesicPath.mk_eq_mk_iff] at hx
      rcases hx with hx | hx
      · have hf := congrArg DirectedGeodesic.fst hx
        have hs := congrArg DirectedGeodesic.snd hx
        cases Option.some.inj hf; cases Option.some.inj hs; rfl
      · exfalso
        have hf := congrArg DirectedGeodesic.fst hx
        have hs := congrArg DirectedGeodesic.snd hx
        simp only [DirectedGeodesic.reverse_fst, DirectedGeodesic.reverse_snd] at hf hs
        have hi : i₁ = j₂ := Option.some.inj hf
        have hj : j₁ = i₂ := Option.some.inj hs
        subst hi; subst hj
        exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
  have hsurj : Function.Surjective fromClass := by
    intro P
    induction P using GeodesicPath.ind with
    | h p =>
      obtain ⟨u, v, w, hg, hpos⟩ := p
      have hlen2 : w.length ≤ 2 := by
        change w.length = W.dist u v at hg
        have hub_adj : ∀ x : Option (Fin m), x ≠ none → W.Adj x none := fun x hx ↦ by
          cases x with
          | none => exact (hx rfl).elim
          | some _ => exact wheelGraph_adj.mpr trivial
        have hd : W.dist u v ≤ 2 := by
          by_cases hu : u = none
          · by_cases hv : v = none
            · subst hu hv; simp
            · subst hu; rw [dist_eq_one_iff_adj.mpr (hub_adj v hv).symm]; decide
          · by_cases hv : v = none
            · subst hv; rw [dist_eq_one_iff_adj.mpr (hub_adj u hu)]; decide
            · let hw2 := Walk.cons (hub_adj u hu) (Walk.cons (hub_adj v hv).symm Walk.nil)
              exact (dist_le hw2).trans (by simp [hw2])
        omega
      cases w with
      | nil => simp at hpos
      | @cons _ z _ h1 w1 =>
        cases w1 with
        | nil =>
          cases u with
          | none =>
            cases v with
            | none => simp [W] at h1
            | some i =>
              refine ⟨.inl i, ?_⟩
              dsimp [fromClass, mkSpoke]
              rw [GeodesicPath.ofEdge_s, GeodesicPath.mk_eq_mk_iff]
              left; apply DirectedGeodesic.ext_support; simp
          | some i =>
            cases v with
            | none =>
              refine ⟨.inl i, ?_⟩
              dsimp [fromClass, mkSpoke]
              rw [GeodesicPath.ofEdge_s, GeodesicPath.mk_eq_mk_iff]
              right; apply DirectedGeodesic.ext_support; simp
            | some j =>
              have hcj : (cycleGraph m).Adj i j := by simpa [W] using h1
              rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcj with rfl | rfl
              · refine ⟨.inr (.inl i), ?_⟩
                dsimp [fromClass, mkRimEdge]
                rw [GeodesicPath.ofEdge_s, GeodesicPath.mk_eq_mk_iff]
                left; apply DirectedGeodesic.ext_support; simp
              · refine ⟨.inr (.inl j), ?_⟩
                dsimp [fromClass, mkRimEdge]
                rw [GeodesicPath.ofEdge_s, GeodesicPath.mk_eq_mk_iff]
                right; apply DirectedGeodesic.ext_support; simp
        | @cons _ _ _ h2 w2 =>
          cases w2 with
          | nil =>
            have hne : u ≠ v := fun h ↦ by
              cases h; rw [Walk.isGeodesic_iff, _root_.SimpleGraph.dist_self] at hg; simp at hg
            have hu_none : u ≠ none := fun hu ↦ by
              cases hu
              have hd : W.dist none v = 1 := by
                cases v with
                | none => exact (hne rfl).elim
                | some _ => exact dist_eq_one_iff_adj.mpr (wheelGraph_adj.mpr trivial)
              rw [Walk.isGeodesic_iff, hd] at hg; simp at hg
            have hv_none : v ≠ none := fun hv ↦ by
              cases hv
              have hd : W.dist u none = 1 := by
                cases u with
                | none => exact (hu_none rfl).elim
                | some _ => exact dist_eq_one_iff_adj.mpr (wheelGraph_adj.mpr trivial)
              rw [Walk.isGeodesic_iff, hd] at hg; simp at hg
            cases u with
            | none => exact (hu_none rfl).elim
            | some i =>
              cases v with
              | none => exact (hv_none rfl).elim
              | some j =>
                have hna : ¬ (cycleGraph m).Adj i j := fun hadj ↦ by
                  have hd : W.dist (some i) (some j) = 1 :=
                    dist_eq_one_iff_adj.mpr (wheelGraph_adj.mpr hadj)
                  rw [Walk.isGeodesic_iff, hd] at hg; simp at hg
                cases z with
                | none =>
                  rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg some h)) with hlt | hgt
                  · exact ⟨.inr (.inr (.inr ⟨(i, j), hlt, hna⟩)), rfl⟩
                  · refine ⟨.inr (.inr (.inr ⟨(j, i), hgt, mt Adj.symm hna⟩)), ?_⟩
                    dsimp [fromClass, mkHubLen2]
                    rw [GeodesicPath.mk_eq_mk_iff]; right
                    apply DirectedGeodesic.ext_support; simp [DirectedGeodesic.reverse_walk]
                | some k =>
                  have h1' : (cycleGraph m).Adj i k := by simpa [W] using h1
                  have h2' : (cycleGraph m).Adj k j := by simpa [W] using h2
                  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h1' with rfl | hik
                  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h2' with rfl | hkj
                    · refine ⟨.inr (.inr (.inl i)), ?_⟩
                      dsimp [fromClass, mkRimLen2]
                      rw [GeodesicPath.mk_eq_mk_iff]; left
                      apply DirectedGeodesic.ext_support
                      simp [add_assoc, h11]
                    · exact (hne (congrArg some (add_right_cancel hkj))).elim
                  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h2' with rfl | hkj
                    · exact (hne (congrArg some hik)).elim
                    · refine ⟨.inr (.inr (.inl j)), ?_⟩
                      dsimp [fromClass, mkRimLen2]
                      rw [GeodesicPath.mk_eq_mk_iff]; right
                      apply DirectedGeodesic.ext_support
                      have hi2 : i = j + 2 := by rw [hik, hkj, add_assoc, h11]
                      simp [DirectedGeodesic.reverse_walk, hkj, hi2]
          | cons _ _ => simp at hlen2
  exact (Equiv.ofBijective fromClass ⟨hinj, hsurj⟩).symm

/-- Edge sets of the canonical geodesic path representatives in `wheelGraph m` (`4 ≤ m`). -/
theorem edgeFinset_geodesicPathWheelGraphEquiv_symm {m : ℕ} (hm : 4 ≤ m) [NeZero m]
    (x : wheelGeodesicClass m) :
    ((geodesicPathWheelGraphEquiv hm).symm x).edgeFinset =
      match x with
      | .inl i => {s(none, some i)}
      | .inr (.inl i) => {s(some i, some (i + 1))}
      | .inr (.inr (.inl i)) => {s(some i, some (i + 1)), s(some (i + 1), some (i + 2))}
      | .inr (.inr (.inr ⟨(i, j), _, _⟩)) => {s(some i, none), s(none, some j)} := by
  rcases x with i | i | i | ⟨⟨i, j⟩, hlt, hna⟩
  · let e₀ : (wheelGraph m).edgeSet :=
      ⟨s(none, some i), show (wheelGraph m).Adj none (some i) from wheelGraph_adj.mpr trivial⟩
    change (GeodesicPath.ofEdge e₀).edgeFinset = {s(none, some i)}
    exact GeodesicPath.edgeFinset_ofEdge e₀
  · let e₀ : (wheelGraph m).edgeSet := ⟨s(some i, some (i + 1)),
      show (wheelGraph m).Adj (some i) (some (i + 1)) from
        wheelGraph_adj.mpr (TauCeti.cycleGraph_adj_add_one (by omega) i)⟩
    change (GeodesicPath.ofEdge e₀).edgeFinset = {s(some i, some (i + 1))}
    exact GeodesicPath.edgeFinset_ofEdge e₀
  · ext e; change e ∈ (GeodesicPath.mk _).edgeFinset ↔ _; simp
  · ext e; change e ∈ (GeodesicPath.mk _).edgeFinset ↔ _; simp

/-- Geodesic path number of the wheel graph $W_n = \mathrm{wheelGraph}\;(n - 1)$ on $n \ge 5$
vertices: $t_{\mathrm{gp}}(W_n) = \frac{(n - 1)(n + 2)}{2}$. -/
theorem geodesicPathNum_wheelGraph {n : ℕ} (hn : 5 ≤ n) :
    geodesicPathNum (wheelGraph (n - 1)) = (n - 1) * (n + 2) / 2 := by
  classical
  obtain ⟨m, hm_eq⟩ : ∃ m, n - 1 = m := ⟨n - 1, rfl⟩
  have hm : 4 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  rw [hm_eq]
  have h1 : geodesicPathNum (wheelGraph m) = Nat.card (wheelGeodesicClass m) := by
    rw [geodesicPathNum_def, Nat.card_congr (geodesicPathWheelGraphEquiv hm)]
  rw [h1, wheelGeodesicClass, Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_fin]
  have hnonadj_card :
      Fintype.card { p : Fin m × Fin m // p.1 < p.2 ∧ ¬ (cycleGraph m).Adj p.1 p.2 } =
        m * (m - 3) / 2 := by
    let allPairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 < p.2
    let adjPairs : Finset (Fin m × Fin m) := allPairs.filter fun p ↦ (cycleGraph m).Adj p.1 p.2
    let nonadjPairs : Finset (Fin m × Fin m) :=
      allPairs.filter fun p ↦ ¬ (cycleGraph m).Adj p.1 p.2
    have hcard_all : allPairs.card = m.choose 2 := by
      have heq : { p : Fin m × Fin m // p ∈ allPairs } ≃ { p : Fin m × Fin m // p.1 < p.2 } :=
        ⟨fun ⟨p, hp⟩ ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩,
         fun ⟨p, hp⟩ ↦ ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩,
         fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      rw [← Fintype.card_coe, Fintype.card_congr heq, card_ordered_pairs]
    have hcard_adj : adjPairs.card = m := by
      let toEdge : { p : Fin m × Fin m // p ∈ adjPairs } → (cycleGraph m).edgeSet :=
        fun ⟨p, hp⟩ ↦ ⟨s(p.1, p.2), (Finset.mem_filter.mp hp).2⟩
      have hinj_e : Function.Injective toEdge := by
        rintro ⟨⟨u₁, v₁⟩, hp₁⟩ ⟨⟨u₂, v₂⟩, hp₂⟩ he
        have hlt₁ : u₁ < v₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
        have hlt₂ : u₂ < v₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
        rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
      have hsurj_e : Function.Surjective toEdge := by
        rintro ⟨p, hp⟩
        induction p using Sym2.ind with
        | _ u v =>
          have hadj : (cycleGraph m).Adj u v := hp
          rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
          · exact ⟨⟨(u, v), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hadj⟩⟩, rfl⟩
          · refine ⟨⟨(v, u), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hadj.symm⟩⟩, ?_⟩
            exact Subtype.ext Sym2.eq_swap
      rw [← Fintype.card_coe, Fintype.card_congr (Equiv.ofBijective toEdge ⟨hinj_e, hsurj_e⟩),
        ← edgeFinset_card]
      have h2m : 2 * (cycleGraph m).edgeFinset.card = ∑ v : Fin m, (cycleGraph m).degree v :=
        (cycleGraph m).sum_degrees_eq_twice_card_edges.symm
      have hdeg : ∀ v : Fin m, (cycleGraph m).degree v = 2 := by
        intro v
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        exact cycleGraph_degree_three_le
      simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2m
      omega
    have hsplit : adjPairs.card + nonadjPairs.card = allPairs.card :=
      Finset.card_filter_add_card_filter_not _
    have hnonadj_eq :
        Fintype.card { p : Fin m × Fin m // p.1 < p.2 ∧ ¬ (cycleGraph m).Adj p.1 p.2 } =
          nonadjPairs.card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        ⟨fun ⟨p, h1, h2⟩ ↦
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h2⟩⟩,
         fun ⟨p, hp⟩ ↦ ⟨p, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,
           (Finset.mem_filter.mp hp).2⟩,
         fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [hnonadj_eq]
    have h2c : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have hmul : 2 * nonadjPairs.card = m * (m - 3) := by
      have : 2 * nonadjPairs.card + 2 * m = m * (m - 1) := by omega
      have h3 : m * (m - 1) = m * (m - 3) + 2 * m := by
        zify [show 1 ≤ m by omega, show 3 ≤ m by omega]; ring
      omega
    omega
  rw [hnonadj_card]
  obtain ⟨q, hq⟩ : ∃ q, m * (m - 3) = 2 * q := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]; exact ⟨k * (k + k - 3), by ring⟩
    · refine ⟨(2 * k + 1) * (k - 1), ?_⟩
      have hsub : m - 3 = 2 * (k - 1) := by omega
      rw [hsub, hk]; ring
  have hprod : m * (n + 2) = 2 * (3 * m + q) := by
    have hn2 : n + 2 = m + 3 := by omega
    rw [hn2]
    have hid : m * (m + 3) = 6 * m + m * (m - 3) := by
      zify [show 3 ≤ m by omega]; ring
    rw [hid, hq]; ring
  rw [hq, hprod]
  omega

/-- Edge-case remark: `W_4` (`wheelGraph 3 ≃g K_4`) has
`t_{gp}(W_4) = 6 ≠ (4 - 1) * (4 + 2) / 2`. -/
theorem geodesicPathNum_wheelGraph_four_ne :
    geodesicPathNum (wheelGraph 3) = 6 ∧
      geodesicPathNum (wheelGraph 3) ≠ (4 - 1) * (4 + 2) / 2 := by
  classical
  have hiso : wheelGraph 3 ≃g (⊤ : SimpleGraph (Fin 4)) :=
    { toEquiv :=
        { toFun := fun | none => 3 | some i => ⟨i.val, by omega⟩
          invFun := fun j ↦ if h : j.val < 3 then some ⟨j.val, h⟩ else none
          left_inv := fun | none => by simp | some i => by simp
          right_inv := fun j ↦ by fin_cases j <;> simp }
      map_rel_iff' := by
        intro a b; rcases a with _ | a <;> rcases b with _ | b
        · simp
        · simp [wheelGraph_adj, Fin.ext_iff]; omega
        · simp [wheelGraph_adj, Fin.ext_iff]; omega
        · simp only [wheelGraph_adj, top_adj, Equiv.coe_fn_mk, ne_eq, Fin.ext_iff]
          fin_cases a <;> fin_cases b <;> decide }
  have hlen1 : ∀ P : GeodesicPath (⊤ : SimpleGraph (Fin 4)), P.length = 1 := fun P ↦ by
    induction P using GeodesicPath.ind with
    | h p =>
      have hg := p.isGeodesic
      change p.walk.length = (⊤ : SimpleGraph (Fin 4)).dist p.fst p.snd at hg
      rw [GeodesicPath.length_mk]
      rwa [dist_eq_one_iff_adj.mpr p.fst_ne_snd] at hg
  have htgp : geodesicPathNum (wheelGraph 3) = 6 := by
    rw [← Iso.geodesicPathNum_eq hiso]
    have hequiv : GeodesicPath (⊤ : SimpleGraph (Fin 4)) ≃ (⊤ : SimpleGraph (Fin 4)).edgeSet :=
      { toFun := fun P ↦ (GeodesicPath.exists_ofEdge_of_length_eq_one (hlen1 P)).choose
        invFun := GeodesicPath.ofEdge
        left_inv := fun P ↦
          ((GeodesicPath.exists_ofEdge_of_length_eq_one (hlen1 P)).choose_spec).symm
        right_inv := fun e ↦ GeodesicPath.ofEdge_injective
          ((GeodesicPath.exists_ofEdge_of_length_eq_one
            (GeodesicPath.length_ofEdge e)).choose_spec).symm }
    rw [geodesicPathNum_def, Nat.card_congr hequiv, Nat.card_eq_fintype_card,
      ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  exact ⟨htgp, by omega⟩

/-- **Open Problem** (Aparna Lakshmanan S. and Arun J. Manattu, *On Geodesic Leech Labeling of
Some Graph Classes*, 2025): for every $n \ge 7$, the $n$-vertex wheel graph
$W_n = \mathrm{wheelGraph}\;(n - 1)$ is not a geodesic Leech graph. -/
def WheelNonGeodesicLeechConjecture : Prop :=
  ∀ n : ℕ, 7 ≤ n → ¬ IsGeodesicLeech (wheelGraph (n - 1))

/-- Definitional unfolding of `PaperLib.SimpleGraph.WheelNonGeodesicLeechConjecture`. -/
theorem wheelNonGeodesicLeechConjecture_def :
    WheelNonGeodesicLeechConjecture ↔
      ∀ n : ℕ, 7 ≤ n → ¬ IsGeodesicLeech (wheelGraph (n - 1)) :=
  Iff.rfl

end WheelGraphs

end PaperLib.SimpleGraph

end
