module

public import PaperLib.Combinatorics.Ramsey.MultipartiteRamsey.Defs
public import PaperLib.Combinatorics.Ramsey.StahlMatching
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exact Size Multipartite Ramsey Numbers for Cliques Versus Matchings

This module determines the two-color size multipartite Ramsey number
`PaperLib.SimpleGraph.multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin m))`
`(cliqueUnion (fun _ : Fin n ↦ 2))` for a complete graph $K_m$ ($m \ge 2$) against an $n$-matching
(or $n$-stripe) $n K_2$ ($n \ge 1$) across all part counts $j \in \mathbb{N}$:
$$m_j(K_m, n K_2) = \begin{cases}
  \infty, & \text{if } j < m, \\
  \left\lceil \dfrac{2n}{j + 2 - m} \right\rceil, & \text{if } j \ge m.
\end{cases}$$

Along the way, we record $1$-regularity, non-isolated copy embeddings, and maximum-matching
extraction for $n K_2$; establish the block-coloring lower bound for $j \ge m$ and the transversal
peeling induction along the diagonal $j = m$; prove reusable augmenting-edge neighborhood bounds,
global unsaturated-vertex lower bounds, and three-part pigeonhole bounds on $K_{j \times t}$; prove
the off-diagonal upper bound for $j \ge m + 1$; deduce the subdiagonal ceiling-floor identity
$\lceil 2n / 3 \rceil = n - \lfloor n / 3 \rfloor = n - \lfloor n / 3 \rfloor_{\mathbb{N}}$ and the
classical Cockayne–Lorimer formula $R(K_m, n K_2) = 2n + m - 2$; and evaluate concrete diagonal,
off-diagonal, and unit-clique boundary benchmarks.

## Main results

- `PaperLib.SimpleGraph.isRegularOfDegree_cliqueUnion_two`,
  `PaperLib.SimpleGraph.exists_adj_of_copy_cliqueUnion_two`,
  `PaperLib.SimpleGraph.exists_max_cliqueUnion_two_of_not_isContained`,
  `PaperLib.SimpleGraph.isIndepSet_of_forall_ne_of_not_cliqueUnion_succ`:
  $1$-regularity, non-isolated vertex embeddings, finite maximum-matching existence below $n$, and
  independence of unsaturated vertex sets for `cliqueUnion (fun _ : Fin n ↦ 2)`.
- `PaperLib.SimpleGraph.ceil_two_mul_div_le_multipartiteRamseyNumber₂_top_cliqueUnion_two`:
  block-coloring lower bound $\lceil 2n / (j + 2 - m) \rceil \le m_j(K_m, n K_2)$ for
  $2 \le m \le j$ and $1 \le n$.
- `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_self_top_cliqueUnion_two`:
  diagonal evaluation $m_j(K_j, n K_2) = n$ for $2 \le j$ and $1 \le n$.
- `PaperLib.SimpleGraph.eq_of_mem_neighborFinset_inter_of_not_cliqueUnion_succ`,
  `PaperLib.SimpleGraph.neighborFinset_inter_eq_empty_of_two_le_of_not_cliqueUnion_succ`,
  `PaperLib.SimpleGraph.neighborFinset_inter_left_eq_empty_of_two_le_of_not_cliqueUnion_succ`,
  `PaperLib.SimpleGraph.card_neighborFinset_inter_le_one_and_eq_of_eq_one_of_not_cliqueUnion_succ`,
  `PaperLib.SimpleGraph.min_card_neighborFinset_inter_le_one_of_not_cliqueUnion_succ`,
  `PaperLib.SimpleGraph.card_neighborFinset_inter_le_one_or_of_not_cliqueUnion_succ`:
  matched-edge unsaturated-neighborhood bounds in $(k + 1) K_2$-free finite graphs.
- `PaperLib.SimpleGraph.mul_ceil_two_mul_div_sub_two_mul_pred_ge_two`,
  `PaperLib.SimpleGraph.card_sdiff_ge_mul_add_two_of_card_le`,
  `PaperLib.SimpleGraph.card_three_parts_sdiff_ge`:
  global unsaturated-vertex lower bounds and three-part pigeonhole unsaturated bound.
- `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_top_cliqueUnion_two_le_ceil`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_top_cliqueUnion_two_of_le`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_top_cliqueUnion_two`,
  `PaperLib.SimpleGraph.ceil_two_mul_div_three_eq_sub_div`,
  `PaperLib.SimpleGraph.ceil_two_mul_div_three_eq_sub_floor`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_add_one_top_cliqueUnion_two`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_sub_one_top_cliqueUnion_two`:
  off-diagonal upper bound, master exact clique–matching formula, and first off-diagonal
  ($j = m + 1$) ceiling-floor evaluations.
- `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_top_cliqueUnion_two_eq_one_iff`,
  `PaperLib.SimpleGraph.edgeRamseyNumber₂_top_cliqueUnion_two`:
  unit-part saturation threshold and classical Cockayne–Lorimer Ramsey number
  $R(K_m, n K_2) = 2n + m - 2$.
- `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_three_top_three_cliqueUnion_two`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_five_top_four_cliqueUnion_six`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_six_top_five_cliqueUnion_nine`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_two_top_one_cliqueUnion_two`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_two_top_one_cliqueUnion_two_ne_ceil`:
  concrete diagonal/off-diagonal evaluations $m_3(K_3, 2 K_2) = 2$, $m_5(K_4, 6 K_2) = 4$,
  $m_6(K_5, 9 K_2) = 6$, and the $m = 1$ boundary sharpness witness $m_2(K_1, n K_2) = 1$.

## References

- Alewyn P. Burger and Jan H. van Vuuren, *Ramsey numbers in complete balanced multipartite
  graphs. Part I: Set numbers*, Discrete Mathematics 283 (2004), no. 1-3, 37–43.
  DOI: `10.1016/j.disc.2004.02.004`.
- Alewyn P. Burger and Jan H. van Vuuren, *Ramsey numbers in complete balanced multipartite
  graphs. Part II: Size numbers*, Discrete Mathematics 283 (2004), no. 1-3, 45–49.
  DOI: `10.1016/j.disc.2004.02.003`.
- Tomasz Łuczak and Joanna Polcyn, *The multipartite Ramsey number for the 3-path of length
  three*, Discrete Mathematics 341 (2018), no. 5, 1270–1274.
  DOI: `10.1016/j.disc.2018.01.015`.
- Yusheng Li and Qizhong Lin, *Elementary Methods of Graph Ramsey Theory*, Springer, 2022.
  DOI: `10.1007/978-3-031-12762-5`.
- Colton Magnant and Pouria Salehi Nowbandegani, *Topics in Gallai-Ramsey Theory*, Springer,
  2020. DOI: `10.1007/978-3-030-48897-0`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Stripe Graph Regularity, Non-Isolated Copies, and Maximum Matchings -/

section StripeProperties

/-- Every `n`-stripe graph `cliqueUnion (fun _ : Fin n ↦ 2)` is `1`-regular. -/
theorem isRegularOfDegree_cliqueUnion_two (n : ℕ) :
    (cliqueUnion (fun _ : Fin n ↦ 2)).IsRegularOfDegree 1 :=
  fun u ↦ degree_cliqueUnion (fun _ : Fin n ↦ 2) u

/-- Every vertex in the image of a copy `c : Copy (cliqueUnion (fun _ : Fin n ↦ 2)) G` has at least
one neighbor in `G`. -/
theorem exists_adj_of_copy_cliqueUnion_two {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (c : Copy (cliqueUnion (fun _ : Fin n ↦ 2)) G) (x : Σ _ : Fin n, Fin 2) :
    ∃ y : V, G.Adj (c x) y := by
  rcases x with ⟨i, b⟩
  refine ⟨c ⟨i, 1 - b⟩, c.toHom.map_adj ?_⟩
  rw [cliqueUnion_adj_mk_self]
  fin_cases b <;> decide

private lemma cliqueUnion_two_isContained_succ_of_disjoint_edge {V : Type*}
    {G : SimpleGraph V} {k : ℕ} {f g : Fin k → V} {u₀ v₀ : V}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ r s, f r ≠ g s) (hadj : ∀ r, G.Adj (f r) (g r))
    (hu₀ : ∀ r, u₀ ≠ f r ∧ u₀ ≠ g r) (hv₀ : ∀ r, v₀ ≠ f r ∧ v₀ ≠ g r)
    (huv₀ : G.Adj u₀ v₀) :
    cliqueUnion (fun _ : Fin (k + 1) ↦ 2) ⊑ G := by
  let f' : Fin (k + 1) → V := fun r ↦ if h : r.val < k then f ⟨r.val, h⟩ else u₀
  let g' : Fin (k + 1) → V := fun r ↦ if h : r.val < k then g ⟨r.val, h⟩ else v₀
  refine cliqueUnion_two_isContained_iff.mpr ⟨f', g', ?_, ?_, ?_, ?_⟩
  · intro r s hrs
    by_cases hr : r.val < k <;> by_cases hs : s.val < k <;>
      simp only [f', hr, hs, ↓reduceDIte] at hrs
    · exact Fin.ext (Fin.mk.inj (hf hrs))
    · exact False.elim ((hu₀ ⟨r.val, hr⟩).1 hrs.symm)
    · exact False.elim ((hu₀ ⟨s.val, hs⟩).1 hrs)
    · exact Fin.ext (by omega)
  · intro r s hrs
    by_cases hr : r.val < k <;> by_cases hs : s.val < k <;>
      simp only [g', hr, hs, ↓reduceDIte] at hrs
    · exact Fin.ext (Fin.mk.inj (hg hrs))
    · exact False.elim ((hv₀ ⟨r.val, hr⟩).2 hrs.symm)
    · exact False.elim ((hv₀ ⟨s.val, hs⟩).2 hrs)
    · exact Fin.ext (by omega)
  · intro r s hrs
    by_cases hr : r.val < k <;> by_cases hs : s.val < k <;>
      simp only [f', g', hr, hs, ↓reduceDIte] at hrs
    · exact hfg ⟨r.val, hr⟩ ⟨s.val, hs⟩ hrs
    · exact (hv₀ ⟨r.val, hr⟩).1 hrs.symm
    · exact (hu₀ ⟨s.val, hs⟩).2 hrs
    · exact G.ne_of_adj huv₀ hrs
  · intro r
    by_cases hr : r.val < k <;> simp only [f', g', hr, ↓reduceDIte]
    exacts [hadj ⟨r.val, hr⟩, huv₀]

/-- If a simple graph `G` avoids `n K_2` with `1 ≤ n`, then there exists a maximum matching size
`k ≤ n - 1` such that `G` contains `k K_2` and avoids `(k + 1) K_2`. -/
theorem exists_max_cliqueUnion_two_of_not_isContained {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hn : 1 ≤ n) (hG : ¬ cliqueUnion (fun _ : Fin n ↦ 2) ⊑ G) :
    ∃ k : ℕ, k ≤ n - 1 ∧
      cliqueUnion (fun _ : Fin k ↦ 2) ⊑ G ∧
      ¬ cliqueUnion (fun _ : Fin (k + 1) ↦ 2) ⊑ G := by
  classical
  have hEx : ∃ r : ℕ, ¬ cliqueUnion (fun _ : Fin r ↦ 2) ⊑ G := ⟨n, hG⟩
  let r₀ : ℕ := Nat.find hEx
  have hr₀_spec : ¬ cliqueUnion (fun _ : Fin r₀ ↦ 2) ⊑ G := Nat.find_spec hEx
  have hr₀_le : r₀ ≤ n := Nat.find_min' hEx hG
  have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ hr₀_spec (h0 ▸ cliqueUnion_two_isContained_zero G)
  refine ⟨r₀ - 1, by omega, not_not.mp (Nat.find_min hEx (by omega : r₀ - 1 < r₀)), ?_⟩
  rwa [show r₀ - 1 + 1 = r₀ by omega]

/-- In a graph `G` avoiding `(k + 1) K_2`, any vertex subset `Y : Set V` disjoint from the endpoints
`f, g : Fin k → V` of a `k`-matching is an independent set in `G`. -/
theorem isIndepSet_of_forall_ne_of_not_cliqueUnion_succ {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {f g : Fin k → V} {Y : Set V}
    (hG : ¬ cliqueUnion (fun _ : Fin (k + 1) ↦ 2) ⊑ G)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ r s, f r ≠ g s) (hadj : ∀ r, G.Adj (f r) (g r))
    (hY : ∀ r, f r ∉ Y ∧ g r ∉ Y) :
    G.IsIndepSet Y := by
  intro u hu v hv _ huv
  exact hG (cliqueUnion_two_isContained_succ_of_disjoint_edge hf hg hfg hadj
    (fun r ↦ ⟨fun h ↦ (hY r).1 (h ▸ hu), fun h ↦ (hY r).2 (h ▸ hu)⟩)
    (fun r ↦ ⟨fun h ↦ (hY r).1 (h ▸ hv), fun h ↦ (hY r).2 (h ▸ hv)⟩)
    huv)

private lemma labelGraph_zero_adj_of_adj_of_not_adj {V : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling (Fin 2)} {x y : V} (hG : G.Adj x y)
    (h1 : ¬ (C.labelGraph 1).Adj x y) : (C.labelGraph 0).Adj x y := by
  rw [EdgeLabeling.labelGraph_adj] at h1 ⊢
  exact ⟨hG, by have hne : C ⟨s(x, y), hG⟩ ≠ 1 := fun hEq ↦ h1 ⟨hG, hEq⟩; omega⟩

end StripeProperties

/-! ### 2. Block-Coloring Lower Bound and Diagonal Evaluation -/

section LowerBoundAndDiagonal

private lemma cast_add_two_sub_eq {j m : ℕ} (hjm : m ≤ j) :
    ((j + 2 - m : ℕ) : ℚ) = (j : ℚ) + 2 - m := by
  have hle : m ≤ j + 2 := by omega
  rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_ofNat]

private lemma add_two_sub_pos {j m : ℕ} (hjm : m ≤ j) :
    (0 : ℚ) < (j : ℚ) + 2 - m := by
  rw [← cast_add_two_sub_eq hjm]
  exact Nat.cast_pos.mpr (by omega)

private lemma mul_ceil_two_mul_div_ge {j m n : ℕ} (hm : 2 ≤ m) (hjm : m ≤ j) :
    2 * n ≤ (j + 2 - m) * ⌈(2 * n : ℚ) / ((j : ℚ) + 2 - m)⌉₊ := by
  set t := ⌈(2 * n : ℚ) / ((j : ℚ) + 2 - m)⌉₊
  have hceil : (2 * n : ℚ) / ((j : ℚ) + 2 - m) ≤ (t : ℚ) := Nat.le_ceil _
  have hmul : (2 * n : ℚ) ≤ ((j : ℚ) + 2 - m) * (t : ℚ) := by
    linarith [(div_le_iff₀ (add_two_sub_pos hjm)).mp hceil]
  have hcast : ((2 * n : ℕ) : ℚ) ≤ (((j + 2 - m) * t : ℕ) : ℚ) := by
    simpa [cast_add_two_sub_eq hjm] using hmul
  have hblock : j + 2 - m = j - (m - 2) := by omega
  have hnat := Nat.cast_le.mp hcast
  omega

/-- Block-coloring lower bound for cliques versus matchings: for `2 ≤ m`, `m ≤ j`, and `1 ≤ n`,
`(⌈(2 * n : ℚ) / ((j : ℚ) + 2 - m)⌉₊ : ℕ∞)` is at most
`multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin m)) (cliqueUnion (fun _ : Fin n ↦ 2))`. -/
theorem ceil_two_mul_div_le_multipartiteRamseyNumber₂_top_cliqueUnion_two {j m n : ℕ}
    (hm : 2 ≤ m) (hjm : m ≤ j) (hn : 1 ≤ n) :
    (⌈(2 * n : ℚ) / ((j : ℚ) + 2 - m)⌉₊ : ℕ∞) ≤
      multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin m)) (cliqueUnion (fun _ : Fin n ↦ 2)) := by
  set t : ℕ := ⌈(2 * n : ℚ) / ((j : ℚ) + 2 - m)⌉₊ with ht_def
  have hd_pos : (0 : ℚ) < (j : ℚ) + 2 - m := add_two_sub_pos hjm
  have ht_pos : 0 < t := Nat.ceil_pos.mpr (div_pos (by positivity) hd_pos)
  let t₀ : ℕ := t - 1
  have ht₀_lt : (j + 2 - m) * t₀ < 2 * n := by
    have hlt_ceil : t₀ < ⌈(2 * n : ℚ) / ((j : ℚ) + 2 - m)⌉₊ := by rw [← ht_def]; omega
    have hq : (t₀ : ℚ) < (2 * n : ℚ) / ((j : ℚ) + 2 - m) := Nat.lt_ceil.mp hlt_ceil
    have hmul : ((j : ℚ) + 2 - m) * (t₀ : ℚ) < (2 * n : ℚ) := by
      rwa [lt_div_iff₀ hd_pos, mul_comm] at hq
    have hcast : (((j + 2 - m) * t₀ : ℕ) : ℚ) < ((2 * n : ℕ) : ℚ) := by
      simpa [cast_add_two_sub_eq hjm] using hmul
    exact Nat.cast_lt.mp hcast
  have hnotR : ¬ (completeEquipartiteGraph j t₀).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin m)) (cliqueUnion (fun _ : Fin n ↦ 2)) := by
    rw [isEdgeRamsey₂_iff, not_forall]
    let C : (completeEquipartiteGraph j t₀).EdgeLabeling (Fin 2) :=
      EdgeLabeling.mk
        (fun u v _ ↦ if m - 2 ≤ u.1.val ∧ m - 2 ≤ v.1.val then 1 else 0)
        (fun u v _ ↦ by simp [and_comm])
    refine ⟨C, ?_⟩
    rw [not_or]
    constructor
    · have hcol : (C.labelGraph 0).Colorable (m - 1) := by
        refine ⟨Coloring.mk (fun u ↦ (⟨min u.1.val (m - 2), by omega⟩ : Fin (m - 1))) ?_⟩
        intro u v huv
        obtain ⟨hadj, hC⟩ := (EdgeLabeling.labelGraph_adj u v).mp huv
        change C.get u v hadj = 0 at hC
        rw [EdgeLabeling.get_mk] at hC
        have hnotU : ¬ (m - 2 ≤ u.1.val ∧ m - 2 ≤ v.1.val) := fun hU ↦ by simp [hU] at hC
        have hne1 : u.1.val ≠ v.1.val := Fin.val_ne_of_ne (completeEquipartiteGraph_adj.mp hadj)
        intro hEq
        have hmin : min u.1.val (m - 2) = min v.1.val (m - 2) := congrArg Fin.val hEq
        omega
      rw [← not_cliqueFree_iff_top_isContained, not_not]
      exact hcol.cliqueFree (by omega)
    · rintro ⟨c⟩
      have hmemU : ∀ x : Σ _ : Fin n, Fin 2, m - 2 ≤ (c x).1.val := by
        rintro ⟨i, b⟩
        have hpartner : (cliqueUnion (fun _ : Fin n ↦ 2)).Adj ⟨i, b⟩ ⟨i, 1 - b⟩ := by
          rw [cliqueUnion_adj_mk_self]; fin_cases b <;> decide
        have hadj1 : (C.labelGraph 1).Adj (c ⟨i, b⟩) (c ⟨i, 1 - b⟩) := c.toHom.map_adj hpartner
        obtain ⟨hadj, hC⟩ := (EdgeLabeling.labelGraph_adj _ _).mp hadj1
        change C.get _ _ hadj = 1 at hC
        rw [EdgeLabeling.get_mk] at hC
        by_contra hlt
        simp [hlt] at hC
      let φ : (Σ _ : Fin n, Fin 2) → Fin (j + 2 - m) × Fin t₀ :=
        fun x ↦ (⟨(c x).1.val - (m - 2), by omega⟩, (c x).2)
      have hφ_inj : Function.Injective φ := by
        intro x y hxy
        have h1 : (c x).1.val - (m - 2) = (c y).1.val - (m - 2) :=
          congrArg (fun p : Fin (j + 2 - m) × Fin t₀ ↦ p.1.val) hxy
        have h2 : (c x).2 = (c y).2 :=
          congrArg (fun p : Fin (j + 2 - m) × Fin t₀ ↦ p.2) hxy
        have hval_eq : (c x).1.val = (c y).1.val := by
          rw [← Nat.sub_add_cancel (hmemU x), ← Nat.sub_add_cancel (hmemU y), h1]
        exact c.injective (Prod.ext (Fin.ext hval_eq) h2)
      have hcard := Fintype.card_le_of_injective φ hφ_inj
      simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, Fintype.card_prod] at hcard
      omega
  have hltM := coe_lt_multipartiteRamseyNumber₂_iff.mpr hnotR
  rw [show (t : ℕ∞) = ((t₀ + 1 : ℕ) : ℕ∞) from congrArg Nat.cast (by omega),
    Nat.cast_add, Nat.cast_one]
  exact Order.add_one_le_of_lt hltM

private lemma top_isContained_labelGraph_zero_of_forall_not_adj {j t : ℕ} (ht : 1 ≤ t)
    {C : (completeEquipartiteGraph j t).EdgeLabeling (Fin 2)}
    (hno : ∀ u v, ¬ (C.labelGraph 1).Adj u v) :
    (⊤ : SimpleGraph (Fin j)) ⊑ C.labelGraph 0 :=
  ⟨⟨⟨fun a ↦ (a, ⟨0, ht⟩), fun hne ↦ labelGraph_zero_adj_of_adj_of_not_adj
    (completeEquipartiteGraph_adj.mpr hne) (hno _ _)⟩, fun _ _ hEq ↦ congrArg Prod.fst hEq⟩⟩

private lemma ceil_two_mul_div_self_eq (j n : ℕ) :
    ⌈(2 * n : ℚ) / ((j : ℚ) + 2 - j)⌉₊ = n := by
  have hq : (2 * n : ℚ) / ((j : ℚ) + 2 - j) = (n : ℚ) := by ring
  rw [hq, Nat.ceil_natCast]

/-- Diagonal evaluation of the clique–matching size multipartite Ramsey number: for `2 ≤ j` and
`1 ≤ n`, `multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin j)) (cliqueUnion (fun _ : Fin n ↦ 2))`
equals `(n : ℕ∞)`. -/
theorem multipartiteRamseyNumber₂_self_top_cliqueUnion_two {j n : ℕ} (hj : 2 ≤ j) (hn : 1 ≤ n) :
    multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin j)) (cliqueUnion (fun _ : Fin n ↦ 2)) =
      (n : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · rw [multipartiteRamseyNumber₂_le_coe_iff]
    induction n, hn using Nat.le_induction with
    | base =>
      rw [isEdgeRamsey₂_iff]
      intro C
      by_cases h1 : ∃ u v, (C.labelGraph 1).Adj u v
      · exact Or.inr (cliqueUnion_two_isContained_one_iff.mpr h1)
      · push Not at h1
        exact Or.inl (top_isContained_labelGraph_zero_of_forall_not_adj le_rfl h1)
    | succ n hn ih =>
      rw [isEdgeRamsey₂_iff]
      intro C
      by_cases h1 : ∃ u v, (C.labelGraph 1).Adj u v
      · rcases h1 with ⟨u₀, v₀, huv₀⟩
        have hpart_ne : u₀.1 ≠ v₀.1 :=
          completeEquipartiteGraph_adj.mp (C.labelGraph_le huv₀)
        let d : Fin j → Fin (n + 1) :=
          fun a ↦ if a = u₀.1 then u₀.2 else if a = v₀.1 then v₀.2 else 0
        let φ : Fin j × Fin n → Fin j × Fin (n + 1) :=
          fun p ↦ (p.1, (d p.1).succAbove p.2)
        have hφ_inj : Function.Injective φ := by
          rintro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ hEq
          rcases Prod.ext_iff.mp hEq with ⟨rfl, hx⟩
          exact Prod.ext rfl ((Fin.succAbove_right_injective (p := d a₁)) hx)
        let emb : Copy (completeEquipartiteGraph j n) (completeEquipartiteGraph j (n + 1)) :=
          ⟨⟨φ, fun hpq ↦ completeEquipartiteGraph_adj.mpr
              (completeEquipartiteGraph_adj.mp hpq)⟩, hφ_inj⟩
        have hφ_ne_u₀ : ∀ p : Fin j × Fin n, φ p ≠ u₀ := by
          rintro ⟨a, x⟩ hEq
          rcases Prod.ext_iff.mp hEq with ⟨ha, hx⟩
          dsimp only [φ] at ha hx
          subst ha
          have hd : d u₀.1 = u₀.2 := by simp [d]
          exact Fin.succAbove_ne u₀.2 x (hd ▸ hx)
        have hφ_ne_v₀ : ∀ p : Fin j × Fin n, φ p ≠ v₀ := by
          rintro ⟨a, x⟩ hEq
          rcases Prod.ext_iff.mp hEq with ⟨ha, hx⟩
          dsimp only [φ] at ha hx
          subst ha
          have hd : d v₀.1 = v₀.2 := by simp [d, hpart_ne.symm]
          exact Fin.succAbove_ne v₀.2 x (hd ▸ hx)
        rcases isEdgeRamsey₂_iff.mp ih (C.pullback emb.toHom) with hK | hM
        · exact Or.inl (hK.trans (emb.isContained_labelGraph_pullback C 0))
        · rcases cliqueUnion_two_isContained_iff.mp hM with ⟨f, g, hf, hg, hfg, hadj⟩
          have hadj' : ∀ r : Fin n, (C.labelGraph 1).Adj (φ (f r)) (φ (g r)) := by
            intro r
            obtain ⟨hfr, hCr⟩ := (EdgeLabeling.labelGraph_adj _ _).mp (hadj r)
            exact (EdgeLabeling.labelGraph_adj _ _).mpr ⟨emb.toHom.map_adj hfr, hCr⟩
          exact Or.inr (cliqueUnion_two_isContained_succ_of_disjoint_edge
            (hφ_inj.comp hf) (hφ_inj.comp hg)
            (fun r s hEq ↦ hfg r s (hφ_inj hEq)) hadj'
            (fun r ↦ ⟨(hφ_ne_u₀ (f r)).symm, (hφ_ne_u₀ (g r)).symm⟩)
            (fun r ↦ ⟨(hφ_ne_v₀ (f r)).symm, (hφ_ne_v₀ (g r)).symm⟩)
            huv₀)
      · push Not at h1
        exact Or.inl (top_isContained_labelGraph_zero_of_forall_not_adj (by omega) h1)
  · have hlow := ceil_two_mul_div_le_multipartiteRamseyNumber₂_top_cliqueUnion_two hj le_rfl hn
    rwa [ceil_two_mul_div_self_eq] at hlow

end LowerBoundAndDiagonal

/-! ### 3. Augmenting-Edge Neighborhood Bounds, Unsaturated Counts, and Three-Part Pigeonhole -/

section AugmentingAndUnsaturated

/-- Disjoint-neighbor obstruction on a matched edge: in a finite graph `G` avoiding `(k + 1) K_2`,
if `f, g : Fin k → V` form a `k`-matching and `Y : Finset V` is disjoint from all matched vertices,
then any unsaturated neighbor `u₁ ∈ G.neighborFinset (f i) ∩ Y` of `f i` and any unsaturated
neighbor `u₂ ∈ G.neighborFinset (g i) ∩ Y` of `g i` must coincide (`u₁ = u₂`). -/
theorem eq_of_mem_neighborFinset_inter_of_not_cliqueUnion_succ
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {f g : Fin k → V} {Y : Finset V} {i : Fin k} {u₁ u₂ : V}
    (hG : ¬ cliqueUnion (fun _ : Fin (k + 1) ↦ 2) ⊑ G)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ r s, f r ≠ g s) (hadj : ∀ r, G.Adj (f r) (g r))
    (hY : ∀ r, f r ∉ Y ∧ g r ∉ Y)
    (hu₁ : u₁ ∈ G.neighborFinset (f i) ∩ Y)
    (hu₂ : u₂ ∈ G.neighborFinset (g i) ∩ Y) :
    u₁ = u₂ := by
  by_contra hne
  rcases Finset.mem_inter.mp hu₁ with ⟨hu₁_adj, hu₁_Y⟩
  rcases Finset.mem_inter.mp hu₂ with ⟨hu₂_adj, hu₂_Y⟩
  rw [mem_neighborFinset] at hu₁_adj hu₂_adj
  have hu₁_not : ∀ r, u₁ ≠ f r ∧ u₁ ≠ g r :=
    fun r ↦ ⟨fun h ↦ (hY r).1 (h ▸ hu₁_Y), fun h ↦ (hY r).2 (h ▸ hu₁_Y)⟩
  have hu₂_not : ∀ r, u₂ ≠ f r ∧ u₂ ≠ g r :=
    fun r ↦ ⟨fun h ↦ (hY r).1 (h ▸ hu₂_Y), fun h ↦ (hY r).2 (h ▸ hu₂_Y)⟩
  let g₁ : Fin k → V := Function.update g i u₁
  have hg₁_inj : Function.Injective g₁ := by
    intro r s hrs
    by_cases hr : r = i <;> by_cases hs : s = i
    · exact hr.trans hs.symm
    · subst hr
      simp only [g₁, Function.update_self, Function.update_of_ne hs] at hrs
      exact False.elim ((hu₁_not s).2 hrs)
    · subst hs
      simp only [g₁, Function.update_self, Function.update_of_ne hr] at hrs
      exact False.elim ((hu₁_not r).2 hrs.symm)
    · simp only [g₁, Function.update_of_ne hr, Function.update_of_ne hs] at hrs
      exact hg hrs
  have hfg₁ : ∀ r s, f r ≠ g₁ s := fun r s ↦ by
    by_cases hs : s = i
    · subst hs; simpa [g₁] using (hu₁_not r).1.symm
    · simpa [g₁, hs] using hfg r s
  have hadj₁ : ∀ r, G.Adj (f r) (g₁ r) := fun r ↦ by
    by_cases hr : r = i
    · subst hr; simpa [g₁] using hu₁_adj
    · simpa [g₁, hr] using hadj r
  have hgi_disj : ∀ r, g i ≠ f r ∧ g i ≠ g₁ r := fun r ↦ by
    refine ⟨(hfg r i).symm, ?_⟩
    by_cases hr : r = i
    · subst hr; simpa [g₁] using (hu₁_not r).2.symm
    · simpa [g₁, hr] using fun hEq ↦ hr (hg hEq).symm
  have hu₂_disj : ∀ r, u₂ ≠ f r ∧ u₂ ≠ g₁ r := fun r ↦ by
    refine ⟨(hu₂_not r).1, ?_⟩
    by_cases hr : r = i
    · subst hr; simpa [g₁] using Ne.symm hne
    · simpa [g₁, hr] using (hu₂_not r).2
  exact hG (cliqueUnion_two_isContained_succ_of_disjoint_edge
    hf hg₁_inj hfg₁ hadj₁ hgi_disj hu₂_disj hu₂_adj)

/-- Matched-edge neighborhood exclusion (right endpoint): if `G` avoids `(k + 1) K_2`, `(f, g)` is a
`k`-matching, `Y` is disjoint from all matched vertices, and `f i` has at least `2` neighbors in
`Y`, then `G.neighborFinset (g i) ∩ Y = ∅`. -/
theorem neighborFinset_inter_eq_empty_of_two_le_of_not_cliqueUnion_succ
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {f g : Fin k → V} {Y : Finset V} {i : Fin k}
    (hG : ¬ cliqueUnion (fun _ : Fin (k + 1) ↦ 2) ⊑ G)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ r s, f r ≠ g s) (hadj : ∀ r, G.Adj (f r) (g r))
    (hY : ∀ r, f r ∉ Y ∧ g r ∉ Y)
    (hcard : 2 ≤ (G.neighborFinset (f i) ∩ Y).card) :
    G.neighborFinset (g i) ∩ Y = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u₂ hu₂
  have h1lt : 1 < (G.neighborFinset (f i) ∩ Y).card := by omega
  obtain ⟨u₁, hu₁, hne⟩ := (Finset.one_lt_card_iff_nontrivial.mp h1lt).exists_ne u₂
  exact hne (eq_of_mem_neighborFinset_inter_of_not_cliqueUnion_succ
    hG hf hg hfg hadj hY hu₁ hu₂)

/-- Matched-edge neighborhood exclusion (left endpoint): if `G` avoids `(k + 1) K_2`, `(f, g)` is a
`k`-matching, `Y` is disjoint from all matched vertices, and `g i` has at least `2` neighbors in
`Y`, then `G.neighborFinset (f i) ∩ Y = ∅`. -/
theorem neighborFinset_inter_left_eq_empty_of_two_le_of_not_cliqueUnion_succ
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {f g : Fin k → V} {Y : Finset V} {i : Fin k}
    (hG : ¬ cliqueUnion (fun _ : Fin (k + 1) ↦ 2) ⊑ G)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ r s, f r ≠ g s) (hadj : ∀ r, G.Adj (f r) (g r))
    (hY : ∀ r, f r ∉ Y ∧ g r ∉ Y)
    (hcard : 2 ≤ (G.neighborFinset (g i) ∩ Y).card) :
    G.neighborFinset (f i) ∩ Y = ∅ :=
  neighborFinset_inter_eq_empty_of_two_le_of_not_cliqueUnion_succ
    hG hg hf (fun r s ↦ (hfg s r).symm) (fun r ↦ (hadj r).symm)
    (fun r ↦ (hY r).symm) hcard

/-- Matched-edge singleton-neighborhood bound: if `G` avoids `(k + 1) K_2`, `(f, g)` is a
`k`-matching, `Y` is disjoint from all matched vertices, and
`(G.neighborFinset (f i) ∩ Y).card = 1`, then `(G.neighborFinset (g i) ∩ Y).card ≤ 1`, with equality
forcing `G.neighborFinset (f i) ∩ Y = G.neighborFinset (g i) ∩ Y`. -/
theorem card_neighborFinset_inter_le_one_and_eq_of_eq_one_of_not_cliqueUnion_succ
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {f g : Fin k → V} {Y : Finset V} {i : Fin k}
    (hG : ¬ cliqueUnion (fun _ : Fin (k + 1) ↦ 2) ⊑ G)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ r s, f r ≠ g s) (hadj : ∀ r, G.Adj (f r) (g r))
    (hY : ∀ r, f r ∉ Y ∧ g r ∉ Y)
    (hcard : (G.neighborFinset (f i) ∩ Y).card = 1) :
    (G.neighborFinset (g i) ∩ Y).card ≤ 1 ∧
      ((G.neighborFinset (g i) ∩ Y).card = 1 →
        G.neighborFinset (f i) ∩ Y = G.neighborFinset (g i) ∩ Y) := by
  refine ⟨?_, fun hcard₂ ↦ ?_⟩
  · by_contra! hlt
    have hempty := neighborFinset_inter_left_eq_empty_of_two_le_of_not_cliqueUnion_succ
      hG hf hg hfg hadj hY hlt
    simp [hempty] at hcard
  · obtain ⟨u₁, hu₁⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨u₂, hu₂⟩ := Finset.card_eq_one.mp hcard₂
    have hEq : u₁ = u₂ :=
      eq_of_mem_neighborFinset_inter_of_not_cliqueUnion_succ hG hf hg hfg hadj hY
        (hu₁ ▸ Finset.mem_singleton_self u₁) (hu₂ ▸ Finset.mem_singleton_self u₂)
    rw [hu₁, hu₂, hEq]

/-- Matched-edge minimum unsaturated-degree bound: in a finite graph `G` avoiding `(k + 1) K_2`, for
every matched edge `(f i, g i)` and every `Y : Finset V` disjoint from the matching,
`min (G.neighborFinset (f i) ∩ Y).card (G.neighborFinset (g i) ∩ Y).card ≤ 1`. -/
theorem min_card_neighborFinset_inter_le_one_of_not_cliqueUnion_succ
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {f g : Fin k → V} {Y : Finset V}
    (hG : ¬ cliqueUnion (fun _ : Fin (k + 1) ↦ 2) ⊑ G)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ r s, f r ≠ g s) (hadj : ∀ r, G.Adj (f r) (g r))
    (hY : ∀ r, f r ∉ Y ∧ g r ∉ Y) (i : Fin k) :
    min (G.neighborFinset (f i) ∩ Y).card (G.neighborFinset (g i) ∩ Y).card ≤ 1 := by
  by_cases h2 : 2 ≤ (G.neighborFinset (f i) ∩ Y).card
  · rw [neighborFinset_inter_eq_empty_of_two_le_of_not_cliqueUnion_succ hG hf hg hfg hadj hY h2]
    simp
  · exact min_le_of_left_le (by omega)

/-- Disjunctive form of the matched-edge unsaturated-degree bound: at least one endpoint of
`(f i, g i)` has at most `1` neighbor in `Y`. -/
theorem card_neighborFinset_inter_le_one_or_of_not_cliqueUnion_succ
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {f g : Fin k → V} {Y : Finset V}
    (hG : ¬ cliqueUnion (fun _ : Fin (k + 1) ↦ 2) ⊑ G)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ r s, f r ≠ g s) (hadj : ∀ r, G.Adj (f r) (g r))
    (hY : ∀ r, f r ∉ Y ∧ g r ∉ Y) (i : Fin k) :
    (G.neighborFinset (f i) ∩ Y).card ≤ 1 ∨ (G.neighborFinset (g i) ∩ Y).card ≤ 1 :=
  min_le_iff.mp (min_card_neighborFinset_inter_le_one_of_not_cliqueUnion_succ
    hG hf hg hfg hadj hY i)

/-- Arithmetic residual lower bound for the block ceiling: for `2 ≤ m`, `m ≤ j`, and `1 ≤ n`,
`2 ≤ (j + 2 - m) * ⌈(2 * n : ℚ) / ((j : ℚ) + 2 - m)⌉₊ - 2 * (n - 1)`. -/
theorem mul_ceil_two_mul_div_sub_two_mul_pred_ge_two {j m n : ℕ}
    (hm : 2 ≤ m) (hjm : m ≤ j) (hn : 1 ≤ n) :
    2 ≤ (j + 2 - m) * ⌈(2 * n : ℚ) / ((j : ℚ) + 2 - m)⌉₊ - 2 * (n - 1) := by
  have hge := mul_ceil_two_mul_div_ge (n := n) hm hjm
  omega

/-- Global unsaturated-vertex lower bound on a finite vertex type `V` of cardinality `j * t` with
`t = ⌈(2 * n : ℚ) / ((j : ℚ) + 2 - m)⌉₊`: removing any subset `S : Finset V` of cardinality at most
`2 * (n - 1)` leaves at least `(m - 2) * t + 2` vertices in `Finset.univ \ S`. -/
theorem card_sdiff_ge_mul_add_two_of_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {j m n t : ℕ} (hm : 2 ≤ m) (hjm : m ≤ j) (hn : 1 ≤ n)
    (hV : Fintype.card V = j * t)
    (ht : t = ⌈(2 * n : ℚ) / ((j : ℚ) + 2 - m)⌉₊)
    {S : Finset V} (hS : S.card ≤ 2 * (n - 1)) :
    (m - 2) * t + 2 ≤ (Finset.univ \ S).card := by
  have hres : 2 ≤ (j + 2 - m) * t - 2 * (n - 1) :=
    ht ▸ mul_ceil_two_mul_div_sub_two_mul_pred_ge_two hm hjm hn
  have hjt : j * t = (m - 2) * t + (j + 2 - m) * t := by
    rw [← Nat.add_mul, show m - 2 + (j + 2 - m) = j by omega]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hV, hjt]
  omega

/-- Three-part pigeonhole unsaturated bound on `Fin j × Fin t`: for any three pairwise distinct
part indices `a₁, a₂, a₃ : Fin j` and any vertex subset `S : Finset (Fin j × Fin t)`, removing `S`
from the union of those three parts leaves at least `3 * t - S.card` vertices. -/
theorem card_three_parts_sdiff_ge {j t : ℕ} {a₁ a₂ a₃ : Fin j}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (S : Finset (Fin j × Fin t)) :
    3 * t - S.card ≤
      ((Finset.univ.filter fun u : Fin j × Fin t ↦ u.1 = a₁ ∨ u.1 = a₂ ∨ u.1 = a₃) \ S).card := by
  set A : Finset (Fin j × Fin t) :=
    Finset.univ.filter fun u : Fin j × Fin t ↦ u.1 = a₁ ∨ u.1 = a₂ ∨ u.1 = a₃
  have hA_eq : A = ({a₁, a₂, a₃} : Finset (Fin j)) ×ˢ (Finset.univ : Finset (Fin t)) := by
    ext ⟨a, x⟩; simp [A]
  have hA_card : A.card = 3 * t := by
    rw [hA_eq, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hnot1 : a₁ ∉ ({a₂, a₃} : Finset (Fin j)) := by simp [h12, h13]
    have hnot2 : a₂ ∉ ({a₃} : Finset (Fin j)) := by simp [h23]
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_singleton]
  have hsub : A ⊆ (A \ S) ∪ S := fun x hx ↦ by
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_right _ hxS
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
  have hle : A.card ≤ (A \ S).card + S.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

end AugmentingAndUnsaturated

/-! ### 4. Off-Diagonal Upper Bound, Master Exact Formula, and Cockayne–Lorimer Corollary -/

section ExactFormula

/-- Off-diagonal upper bound for cliques versus matchings: for `2 ≤ m`, `m + 1 ≤ j`, and `1 ≤ n`,
`multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin m)) (cliqueUnion (fun _ : Fin n ↦ 2))` is at most
`(⌈(2 * n : ℚ) / ((j : ℚ) + 2 - m)⌉₊ : ℕ∞)`. -/
theorem multipartiteRamseyNumber₂_top_cliqueUnion_two_le_ceil {j m n : ℕ}
    (hm : 2 ≤ m) (hjm : m + 1 ≤ j) (hn : 1 ≤ n) :
    multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin m)) (cliqueUnion (fun _ : Fin n ↦ 2)) ≤
      (⌈(2 * n : ℚ) / ((j : ℚ) + 2 - m)⌉₊ : ℕ∞) := by
  classical
  set t : ℕ := ⌈(2 * n : ℚ) / ((j : ℚ) + 2 - m)⌉₊ with ht_def
  rw [multipartiteRamseyNumber₂_le_coe_iff, isEdgeRamsey₂_iff]
  intro C
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨h0, h1⟩
  let G₀ := C.labelGraph 0
  let G₁ := C.labelGraph 1
  obtain ⟨k, hk_le, hk_in, hk_not⟩ := exists_max_cliqueUnion_two_of_not_isContained hn h1
  rcases cliqueUnion_two_isContained_iff.mp hk_in with ⟨f, g, hf, hg, hfg, hadj⟩
  let S : Finset (Fin j × Fin t) := Finset.univ.image f ∪ Finset.univ.image g
  let Y : Finset (Fin j × Fin t) := Finset.univ \ S
  have hdisj_fg : Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
    rw [Finset.disjoint_left]
    intro u huf hug
    rcases Finset.mem_image.mp huf with ⟨r, -, rfl⟩
    rcases Finset.mem_image.mp hug with ⟨s, -, hgs⟩
    exact hfg r s hgs.symm
  have hS_card : S.card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj_fg, Finset.card_image_of_injective _ hf,
      Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
    omega
  have hY_disj : ∀ r : Fin k, f r ∉ Y ∧ g r ∉ Y := fun r ↦ by
    simp only [Y, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, S, Finset.mem_union]
    exact ⟨Or.inl (Finset.mem_image_of_mem f (Finset.mem_univ r)),
      Or.inr (Finset.mem_image_of_mem g (Finset.mem_univ r))⟩
  have hY_indep : G₁.IsIndepSet (Y : Set (Fin j × Fin t)) :=
    isIndepSet_of_forall_ne_of_not_cliqueUnion_succ hk_not hf hg hfg hadj
      (fun r ↦ ⟨by simpa using (hY_disj r).1, by simpa using (hY_disj r).2⟩)
  have hY_adj0 : ∀ {u v : Fin j × Fin t}, u ∈ Y → v ∈ Y → u.1 ≠ v.1 → G₀.Adj u v :=
    fun hu hv hne1 ↦ labelGraph_zero_adj_of_adj_of_not_adj
      (completeEquipartiteGraph_adj.mpr hne1)
      (hY_indep hu hv fun hEq ↦ hne1 (congrArg Prod.fst hEq))
  let Ypart : Fin j → Finset (Fin j × Fin t) := fun a ↦ Y.filter (fun u ↦ u.1 = a)
  let P : Finset (Fin j) := Finset.univ.filter (fun a ↦ (Ypart a).Nonempty)
  have hP_le : P.card ≤ m - 1 := by
    by_contra! hmP
    obtain ⟨P₀, hP₀_sub, hP₀_card⟩ := Finset.exists_subset_card_eq (by omega : m ≤ P.card)
    let eP : Fin m ≃ P₀ := finCongr hP₀_card.symm |>.trans P₀.equivFin.symm
    have hne_part : ∀ r : Fin m, (Ypart (eP r).1).Nonempty :=
      fun r ↦ (Finset.mem_filter.mp (hP₀_sub (eP r).2)).2
    let ψ : Fin m → Fin j × Fin t := fun r ↦ (hne_part r).choose
    have hψ_mem : ∀ r : Fin m, ψ r ∈ Y ∧ (ψ r).1 = (eP r).1 :=
      fun r ↦ by simpa [Ypart] using Finset.mem_filter.mp (hne_part r).choose_spec
    have hψ_adj : ∀ {r₁ r₂ : Fin m}, r₁ ≠ r₂ → G₀.Adj (ψ r₁) (ψ r₂) := fun {r₁ r₂} hne ↦ by
      refine hY_adj0 (hψ_mem r₁).1 (hψ_mem r₂).1 ?_
      rw [(hψ_mem r₁).2, (hψ_mem r₂).2]
      exact fun hEq ↦ hne (eP.injective (Subtype.ext hEq))
    exact h0 ⟨⟨⟨ψ, fun hne ↦ hψ_adj hne⟩,
      fun _ _ hEq ↦ by_contra fun hne ↦ (G₀.ne_of_adj (hψ_adj hne)) hEq⟩⟩
  have hY_ge : (m - 2) * t + 2 ≤ Y.card :=
    card_sdiff_ge_mul_add_two_of_card_le hm (by omega) hn
      (by simp [Fintype.card_prod]) ht_def (by omega)
  have hYpart_le : ∀ a : Fin j, (Ypart a).card ≤ t := fun a ↦ by
    have hsub : Ypart a ⊆ ({a} : Finset (Fin j)) ×ˢ (Finset.univ : Finset (Fin t)) := by
      intro u hu; rcases Finset.mem_filter.mp hu with ⟨-, rfl⟩; simp
    exact (Finset.card_le_card hsub).trans_eq (by simp)
  have hY_sum : Y.card = ∑ a ∈ P, (Ypart a).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := Prod.fst) (s := Y) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine (Finset.sum_subset (Finset.subset_univ P) ?_).symm
    intro a _ haP
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_nonempty_iff_eq_empty]
      at haP
    simp [Ypart, haP]
  have hY_upper : Y.card ≤ P.card * t := by
    rw [hY_sum]
    exact (Finset.sum_le_sum fun a _ ↦ hYpart_le a).trans_eq (by simp)
  have ht_ge_two : 2 ≤ t := by
    have h1' : (m - 2) * t + 2 ≤ (m - 1) * t :=
      (hY_ge.trans hY_upper).trans (Nat.mul_le_mul_right t hP_le)
    have h2' : (m - 1) * t = (m - 2) * t + t := by
      rw [show m - 1 = (m - 2) + 1 by omega, Nat.add_mul, one_mul]
    omega
  have hP_card : P.card = m - 1 := by
    by_contra hneP
    have hcontr : (m - 2) * t + 2 ≤ (m - 2) * t :=
      (hY_ge.trans hY_upper).trans (Nat.mul_le_mul_right t (by omega : P.card ≤ m - 2))
    omega
  have hYpart_ge_two : ∀ a ∈ P, 2 ≤ (Ypart a).card := fun a haP ↦ by
    have hsplit : (Ypart a).card + ∑ b ∈ P.erase a, (Ypart b).card = Y.card :=
      hY_sum ▸ Finset.add_sum_erase P (fun b ↦ (Ypart b).card) haP
    have herase_le : ∑ b ∈ P.erase a, (Ypart b).card ≤ (m - 2) * t := by
      calc ∑ b ∈ P.erase a, (Ypart b).card
          ≤ ∑ _ ∈ P.erase a, t := Finset.sum_le_sum fun b _ ↦ hYpart_le b
        _ = (m - 2) * t := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem haP, hP_card]
          exact congrArg (· * t) (by omega)
    omega
  let Q : Finset (Fin j) := Finset.univ \ P
  let Z : Finset (Fin j × Fin t) := Q ×ˢ (Finset.univ : Finset (Fin t))
  have hQ_card : Q.card = j + 1 - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, Fintype.card_fin,
      hP_card]
    omega
  have hZ_card : Z.card = (j + 1 - m) * t := by
    rw [Finset.card_product, hQ_card, Finset.card_univ, Fintype.card_fin]
  have hZ_sub_S : Z ⊆ S := by
    intro u huZ
    have hu_notP : u.1 ∉ P := (Finset.mem_sdiff.mp (Finset.mem_product.mp huZ).1).2
    by_contra hu_notS
    have huY : u ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notS⟩
    have huP : u.1 ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, ⟨u, Finset.mem_filter.mpr ⟨huY, rfl⟩⟩⟩
    exact hu_notP huP
  have hZ_gt_n : n + 1 ≤ Z.card := by
    have h2n : 2 * n ≤ (j + 2 - m) * t := ht_def ▸ mul_ceil_two_mul_div_ge hm (by omega)
    have hmul_part : ((j + 2 - m) + 1) * t ≤ (2 * (j + 1 - m)) * t :=
      Nat.mul_le_mul_right t (by omega)
    rw [Nat.add_mul, one_mul, Nat.mul_assoc, ← hZ_card] at hmul_part
    omega
  have hex_internal : ∃ i : Fin k, (f i).1 ∈ Q ∧ (g i).1 ∈ Q := by
    by_contra! hno_int
    let Af : Finset (Fin k) := Finset.univ.filter (fun r ↦ (f r).1 ∈ Q)
    let Ag : Finset (Fin k) := Finset.univ.filter (fun r ↦ (g r).1 ∈ Q)
    have hZ_sub : Z ⊆ Af.image f ∪ Ag.image g := by
      intro u huZ
      have huQ : u.1 ∈ Q := (Finset.mem_product.mp huZ).1
      rcases Finset.mem_union.mp (hZ_sub_S huZ) with huf | hug
      · rcases Finset.mem_image.mp huf with ⟨r, -, rfl⟩
        exact Finset.mem_union_left _
          (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ r, huQ⟩))
      · rcases Finset.mem_image.mp hug with ⟨r, -, rfl⟩
        exact Finset.mem_union_right _
          (Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ r, huQ⟩))
    have hdisjA : Disjoint Af Ag := Finset.disjoint_left.mpr fun r hrAf hrAg ↦
      hno_int r (Finset.mem_filter.mp hrAf).2 (Finset.mem_filter.mp hrAg).2
    have hA_le_k : Af.card + Ag.card ≤ k := by
      rw [← Finset.card_union_of_disjoint hdisjA]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    have hZ_le_k : Z.card ≤ k :=
      (Finset.card_le_card hZ_sub).trans
        ((Finset.card_union_le _ _).trans
          ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans hA_le_k))
    omega
  obtain ⟨i₀, hfi₀, hgi₀⟩ := hex_internal
  have hex_w : ∃ w : Fin j × Fin t, w.1 ∈ Q ∧ (G₁.neighborFinset w ∩ Y).card ≤ 1 := by
    rcases card_neighborFinset_inter_le_one_or_of_not_cliqueUnion_succ
        hk_not hf hg hfg hadj hY_disj i₀ with hle_f | hle_g
    exacts [⟨f i₀, hfi₀, hle_f⟩, ⟨g i₀, hgi₀, hle_g⟩]
  obtain ⟨w, hwQ, hw_deg⟩ := hex_w
  have hw_notP : w.1 ∉ P := (Finset.mem_sdiff.mp hwQ).2
  let eP : Fin (m - 1) ≃ P := finCongr hP_card.symm |>.trans P.equivFin.symm
  have hex_u : ∀ r : Fin (m - 1),
      ∃ y ∈ Ypart (eP r).1, y ∉ G₁.neighborFinset w ∩ Y := fun r ↦
    Finset.exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt hw_deg (by have := hYpart_ge_two (eP r).1 (eP r).2; omega))
  let u : Fin (m - 1) → Fin j × Fin t := fun r ↦ (hex_u r).choose
  have hu_spec : ∀ r : Fin (m - 1),
      u r ∈ Y ∧ (u r).1 = (eP r).1 ∧ ¬ G₁.Adj w (u r) := fun r ↦ by
    obtain ⟨hu_part, hu_notN⟩ := (hex_u r).choose_spec
    rcases Finset.mem_filter.mp hu_part with ⟨huY, hu1⟩
    exact ⟨huY, hu1, fun hadj_wu ↦
      hu_notN (Finset.mem_inter.mpr ⟨(mem_neighborFinset G₁ w (u r)).mpr hadj_wu, huY⟩)⟩
  let κ_map : Fin m → Fin j × Fin t :=
    fun r ↦ if hr : r.val < m - 1 then u ⟨r.val, hr⟩ else w
  have hκ_adj : ∀ {r₁ r₂ : Fin m}, r₁ ≠ r₂ → G₀.Adj (κ_map r₁) (κ_map r₂) := by
    intro r₁ r₂ hne
    by_cases hr₁ : r₁.val < m - 1 <;> by_cases hr₂ : r₂.val < m - 1 <;>
      simp only [κ_map, hr₁, hr₂, ↓reduceDIte]
    · refine hY_adj0 (hu_spec ⟨r₁.val, hr₁⟩).1 (hu_spec ⟨r₂.val, hr₂⟩).1 ?_
      rw [(hu_spec ⟨r₁.val, hr₁⟩).2.1, (hu_spec ⟨r₂.val, hr₂⟩).2.1]
      exact fun hEq ↦ hne (Fin.ext (Fin.mk.inj (eP.injective (Subtype.ext hEq))))
    · have hne1 : (u ⟨r₁.val, hr₁⟩).1 ≠ w.1 := by
        rw [(hu_spec ⟨r₁.val, hr₁⟩).2.1]
        exact fun hEq ↦ hw_notP (hEq ▸ (eP ⟨r₁.val, hr₁⟩).2)
      exact labelGraph_zero_adj_of_adj_of_not_adj
        (completeEquipartiteGraph_adj.mpr hne1)
        (fun hadj1 ↦ (hu_spec ⟨r₁.val, hr₁⟩).2.2 hadj1.symm)
    · have hne1 : w.1 ≠ (u ⟨r₂.val, hr₂⟩).1 := by
        rw [(hu_spec ⟨r₂.val, hr₂⟩).2.1]
        exact fun hEq ↦ hw_notP (hEq.symm ▸ (eP ⟨r₂.val, hr₂⟩).2)
      exact labelGraph_zero_adj_of_adj_of_not_adj
        (completeEquipartiteGraph_adj.mpr hne1) (hu_spec ⟨r₂.val, hr₂⟩).2.2
    · exact False.elim (hne (Fin.ext (by omega)))
  exact h0 ⟨⟨⟨κ_map, fun hne ↦ hκ_adj hne⟩,
    fun _ _ hEq ↦ by_contra fun hne ↦ (G₀.ne_of_adj (hκ_adj hne)) hEq⟩⟩

/-- Exact finite-regime evaluation of `m_j(K_m, n K_2)`: for `2 ≤ m`, `m ≤ j`, and `1 ≤ n`,
`multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin m)) (cliqueUnion (fun _ : Fin n ↦ 2))` equals
`(⌈(2 * n : ℚ) / ((j : ℚ) + 2 - m)⌉₊ : ℕ∞)`. -/
theorem multipartiteRamseyNumber₂_top_cliqueUnion_two_of_le {j m n : ℕ}
    (hm : 2 ≤ m) (hjm : m ≤ j) (hn : 1 ≤ n) :
    multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin m)) (cliqueUnion (fun _ : Fin n ↦ 2)) =
      (⌈(2 * n : ℚ) / ((j : ℚ) + 2 - m)⌉₊ : ℕ∞) := by
  rcases eq_or_lt_of_le hjm with rfl | hlt
  · rw [multipartiteRamseyNumber₂_self_top_cliqueUnion_two hm hn, ceil_two_mul_div_self_eq]
  · exact le_antisymm
      (multipartiteRamseyNumber₂_top_cliqueUnion_two_le_ceil hm hlt hn)
      (ceil_two_mul_div_le_multipartiteRamseyNumber₂_top_cliqueUnion_two hm hjm hn)

/-- Master dichotomy for the two-color size multipartite Ramsey number of a clique against a
matching: for `2 ≤ m`, `1 ≤ n`, and all `j : ℕ`,
`multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin m)) (cliqueUnion (fun _ : Fin n ↦ 2))` equals `⊤`
when `j < m` and `(⌈(2 * n : ℚ) / ((j : ℚ) + 2 - m)⌉₊ : ℕ∞)` when `m ≤ j`. -/
theorem multipartiteRamseyNumber₂_top_cliqueUnion_two {j m n : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) :
    multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin m)) (cliqueUnion (fun _ : Fin n ↦ 2)) =
      if j < m then ⊤ else (⌈(2 * n : ℚ) / ((j : ℚ) + 2 - m)⌉₊ : ℕ∞) := by
  split_ifs with hlt
  · exact multipartiteRamseyNumber₂_top_eq_top_of_lt hlt
      ⟨⟨⟨0, hn⟩, 0⟩, ⟨⟨0, hn⟩, 1⟩, cliqueUnion_adj_mk_self.mpr (by decide)⟩
  · exact multipartiteRamseyNumber₂_top_cliqueUnion_two_of_le hm (not_lt.mp hlt) hn

/-- Subdiagonal ceiling-quotient identity: for every `n : ℕ`,
`⌈(2 * n : ℚ) / 3⌉₊ = n - n / 3`. -/
theorem ceil_two_mul_div_three_eq_sub_div (n : ℕ) :
    ⌈(2 * n : ℚ) / 3⌉₊ = n - n / 3 := by
  let q := n / 3
  let r := n % 3
  have hdiv : n = 3 * q + r := (Nat.div_add_mod n 3).symm
  have hr : r < 3 := Nat.mod_lt n (by decide)
  rw [show n - q = 2 * q + r by omega]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr0 | hr1 | hr2
  · have hq_eq : (2 * n : ℚ) / 3 = ((2 * q : ℕ) : ℚ) := by rw [hdiv, hr0]; push_cast; ring
    rw [hq_eq, Nat.ceil_natCast, hr0, add_zero]
  · refine (Nat.ceil_eq_iff (by omega : 2 * q + r ≠ 0)).mpr ⟨?_, ?_⟩
    · rw [show 2 * q + r - 1 = 2 * q by omega, hdiv, hr1]; push_cast; linarith
    · rw [hdiv, hr1]; push_cast; linarith
  · refine (Nat.ceil_eq_iff (by omega : 2 * q + r ≠ 0)).mpr ⟨?_, ?_⟩
    · rw [show 2 * q + r - 1 = 2 * q + 1 by omega, hdiv, hr2]; push_cast; linarith
    · rw [hdiv, hr2]; push_cast; linarith

/-- Subdiagonal ceiling-floor identity: for every `n : ℕ`,
`⌈(2 * n : ℚ) / 3⌉₊ = n - ⌊(n : ℚ) / 3⌋₊`. -/
theorem ceil_two_mul_div_three_eq_sub_floor (n : ℕ) :
    ⌈(2 * n : ℚ) / 3⌉₊ = n - ⌊(n : ℚ) / 3⌋₊ := by
  have hfl : ⌊(n : ℚ) / 3⌋₊ = n / 3 := by
    let q := n / 3
    let r := n % 3
    have hdiv : n = 3 * q + r := (Nat.div_add_mod n 3).symm
    have hr : r < 3 := Nat.mod_lt n (by decide)
    have hdiv_q : (n : ℚ) = 3 * (q : ℚ) + (r : ℚ) := by exact_mod_cast hdiv
    refine (Nat.floor_eq_iff (by positivity : (0 : ℚ) ≤ (n : ℚ) / 3)).mpr ⟨?_, ?_⟩
    · rw [hdiv_q]
      have hr0 : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
      linarith
    · rw [hdiv_q]
      have hr3 : (r : ℚ) < 3 := by exact_mod_cast hr
      linarith
  rw [hfl, ceil_two_mul_div_three_eq_sub_div]

/-- First off-diagonal evaluation ($j = m + 1$): for `2 ≤ m` and `1 ≤ n`,
`multipartiteRamseyNumber₂ (m + 1) (⊤ : SimpleGraph (Fin m)) (cliqueUnion (fun _ : Fin n ↦ 2))`
equals `((n - ⌊(n : ℚ) / 3⌋₊ : ℕ) : ℕ∞)`. -/
theorem multipartiteRamseyNumber₂_add_one_top_cliqueUnion_two {m n : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) :
    multipartiteRamseyNumber₂ (m + 1) (⊤ : SimpleGraph (Fin m))
      (cliqueUnion (fun _ : Fin n ↦ 2)) = ((n - ⌊(n : ℚ) / 3⌋₊ : ℕ) : ℕ∞) := by
  rw [multipartiteRamseyNumber₂_top_cliqueUnion_two_of_le hm (by omega) hn]
  have hden : ((m + 1 : ℕ) : ℚ) + 2 - m = 3 := by push_cast; ring
  rw [hden, ceil_two_mul_div_three_eq_sub_floor]

/-- Subdiagonal evaluation in terms of `j` ($m = j - 1$): for `3 ≤ j` and `1 ≤ n`,
`multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin (j - 1))) (cliqueUnion (fun _ : Fin n ↦ 2))`
equals `((n - ⌊(n : ℚ) / 3⌋₊ : ℕ) : ℕ∞)`. -/
theorem multipartiteRamseyNumber₂_sub_one_top_cliqueUnion_two {j n : ℕ}
    (hj : 3 ≤ j) (hn : 1 ≤ n) :
    multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin (j - 1)))
      (cliqueUnion (fun _ : Fin n ↦ 2)) = ((n - ⌊(n : ℚ) / 3⌋₊ : ℕ) : ℕ∞) := by
  have hj_eq : j = (j - 1) + 1 := by omega
  conv_lhs => rw [hj_eq]
  exact multipartiteRamseyNumber₂_add_one_top_cliqueUnion_two (by omega) hn

/-- Unit-part saturation threshold for `m_j(K_m, n K_2)`: for `2 ≤ m` and `1 ≤ n`,
`multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin m)) (cliqueUnion (fun _ : Fin n ↦ 2)) = 1`
if and only if `2 * n + m - 2 ≤ j`. -/
theorem multipartiteRamseyNumber₂_top_cliqueUnion_two_eq_one_iff {j m n : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) :
    multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin m))
      (cliqueUnion (fun _ : Fin n ↦ 2)) = 1 ↔ 2 * n + m - 2 ≤ j := by
  rw [multipartiteRamseyNumber₂_top_cliqueUnion_two hm hn]
  split_ifs with hlt
  · exact ⟨fun h ↦ absurd h (by simp), fun _ ↦ by omega⟩
  · have hjm : m ≤ j := not_lt.mp hlt
    have hd_eq := cast_add_two_sub_eq hjm
    have hd_pos := add_two_sub_pos hjm
    have ht_pos : 0 < ⌈(2 * n : ℚ) / ((j : ℚ) + 2 - m)⌉₊ :=
      Nat.ceil_pos.mpr (div_pos (by positivity) hd_pos)
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Nat.cast_inj]
    refine ⟨fun hEq ↦ ?_, fun hle ↦ ?_⟩
    · have hdiv_le : (2 * n : ℚ) / ((j : ℚ) + 2 - m) ≤ 1 := by
        simpa using (Nat.ceil_le.mp hEq.le)
      have hq : (2 * n : ℚ) ≤ (j : ℚ) + 2 - m := (div_le_one hd_pos).mp hdiv_le
      have hcast : ((2 * n : ℕ) : ℚ) ≤ ((j + 2 - m : ℕ) : ℚ) := by simpa [hd_eq] using hq
      have hnat : 2 * n ≤ j + 2 - m := Nat.cast_le.mp hcast
      omega
    · refine le_antisymm (Nat.ceil_le.mpr ?_) ht_pos
      rw [Nat.cast_one, div_le_one hd_pos, ← hd_eq]
      have hnat : 2 * n ≤ j + 2 - m := by omega
      exact_mod_cast hnat

/-- Classical Cockayne–Lorimer clique–matching Ramsey theorem recovered from the unit-part
threshold of `multipartiteRamseyNumber₂`: for `2 ≤ m` and `1 ≤ n`,
`edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin m)) (cliqueUnion (fun _ : Fin n ↦ 2)) = 2 * n + m - 2`. -/
theorem edgeRamseyNumber₂_top_cliqueUnion_two {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin m)) (cliqueUnion (fun _ : Fin n ↦ 2)) =
      2 * n + m - 2 := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Σ _ : Fin n, Fin 2) := ⟨⟨⟨0, hn⟩, 0⟩⟩
  have hiff : ∀ j : ℕ,
      edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin m)) (cliqueUnion (fun _ : Fin n ↦ 2)) ≤ j ↔
        2 * n + m - 2 ≤ j := fun j ↦ by
    rw [edgeRamseyNumber₂_le_iff, ← multipartiteRamseyNumber₂_eq_one_iff,
      multipartiteRamseyNumber₂_top_cliqueUnion_two_eq_one_iff hm hn]
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

end ExactFormula

/-! ### 5. Concrete Benchmarks and Unit-Clique Boundary Sharpness -/

section Benchmarks

/-- Concrete diagonal evaluation: `m_3(K_3, 2 K_2) = 2`. -/
theorem multipartiteRamseyNumber₂_three_top_three_cliqueUnion_two :
    multipartiteRamseyNumber₂ 3 (⊤ : SimpleGraph (Fin 3))
      (cliqueUnion (fun _ : Fin 2 ↦ 2)) = 2 :=
  multipartiteRamseyNumber₂_self_top_cliqueUnion_two (by decide) (by decide)

/-- Concrete off-diagonal evaluation: `m_5(K_4, 6 K_2) = 4`. -/
theorem multipartiteRamseyNumber₂_five_top_four_cliqueUnion_six :
    multipartiteRamseyNumber₂ 5 (⊤ : SimpleGraph (Fin 4))
      (cliqueUnion (fun _ : Fin 6 ↦ 2)) = 4 := by
  rw [multipartiteRamseyNumber₂_top_cliqueUnion_two_of_le (by decide) (by decide) (by decide)]
  have hq : (2 * (6 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) + 2 - (4 : ℕ)) = ((4 : ℕ) : ℚ) := by norm_num
  rw [hq, Nat.ceil_natCast]
  rfl

/-- Concrete off-diagonal evaluation: `m_6(K_5, 9 K_2) = 6`. -/
theorem multipartiteRamseyNumber₂_six_top_five_cliqueUnion_nine :
    multipartiteRamseyNumber₂ 6 (⊤ : SimpleGraph (Fin 5))
      (cliqueUnion (fun _ : Fin 9 ↦ 2)) = 6 := by
  rw [multipartiteRamseyNumber₂_top_cliqueUnion_two_of_le (by decide) (by decide) (by decide)]
  have hq : (2 * (9 : ℕ) : ℚ) / (((6 : ℕ) : ℚ) + 2 - (5 : ℕ)) = ((6 : ℕ) : ℚ) := by norm_num
  rw [hq, Nat.ceil_natCast]
  rfl

/-- Unit-clique boundary evaluation at `j = 2, m = 1`: for every `1 ≤ n`,
`m_2(K_1, n K_2) = 1`. -/
theorem multipartiteRamseyNumber₂_two_top_one_cliqueUnion_two {n : ℕ} (hn : 1 ≤ n) :
    multipartiteRamseyNumber₂ 2 (⊤ : SimpleGraph (Fin 1))
      (cliqueUnion (fun _ : Fin n ↦ 2)) = 1 := by
  have : Nonempty (Σ _ : Fin n, Fin 2) := ⟨⟨⟨0, hn⟩, 0⟩⟩
  exact multipartiteRamseyNumber₂_top_one_left (by decide) (cliqueUnion (fun _ : Fin n ↦ 2))

/-- Sharpness of the hypothesis `2 ≤ m` in the subdiagonal formula: for every `2 ≤ n`,
`m_2(K_1, n K_2) = 1` differs strictly from `(⌈(2 * n : ℚ) / 3⌉₊ : ℕ∞)`. -/
theorem multipartiteRamseyNumber₂_two_top_one_cliqueUnion_two_ne_ceil {n : ℕ} (hn : 2 ≤ n) :
    multipartiteRamseyNumber₂ 2 (⊤ : SimpleGraph (Fin 1))
      (cliqueUnion (fun _ : Fin n ↦ 2)) ≠ (⌈(2 * n : ℚ) / 3⌉₊ : ℕ∞) := by
  rw [multipartiteRamseyNumber₂_two_top_one_cliqueUnion_two (by omega)]
  have hge : 2 ≤ ⌈(2 * n : ℚ) / 3⌉₊ := by
    rw [ceil_two_mul_div_three_eq_sub_div]
    omega
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, ne_eq, Nat.cast_inj]
  omega

end Benchmarks

end PaperLib.SimpleGraph
