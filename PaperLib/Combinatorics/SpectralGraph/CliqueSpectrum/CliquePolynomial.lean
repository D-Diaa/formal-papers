module

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import PaperLib.Combinatorics.SpectralGraph.CliqueSpectrum.MoonMoser
public import PaperLib.Combinatorics.SpectralGraph.CliqueSpectrum.WalkRadius

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.SpectralTuran

/-!
# Clique–Eigenvalue Polynomial Hierarchy, Multipartite Rigidity, and Spectral Supersaturation

Develops Nikiforov's walk–clique recursion, the Bollobás–Nikiforov clique–eigenvalue polynomial
hierarchy, complete $\omega$-partite rigidity at the clique number, and the quantitative spectral
clique lower bound:

1. **Walk–clique recursion**: `PaperLib.SimpleGraph.sum_incidentClique_vertexWalk_sub_le` and
   telescoped walk bound `PaperLib.SimpleGraph.vertexWalkCount_sub_sum_clique_le`.
2. **Clique–eigenvalue polynomial hierarchy & rigidity**:
   - `PaperLib.SimpleGraph.adjSpectralRadius_pow_succ_le_clique_sum`: for all $r \ge 2$,
     $\mu(G)^{r+1} \le (r + 1) k_{r+1}(G) + \sum_{s=2}^r (s - 1) k_s(G) \mu(G)^{r+1-s}$.
   - `PaperLib.SimpleGraph.adjSpectralRadius_pow_cliqueNum_le_sum` and
     `PaperLib.SimpleGraph.adjSpectralRadius_pow_cliqueNum_eq_sum_iff`: on any nonempty finite
     simple graph $G$ with $\omega = \omega(G)$,
     $\mu(G)^\omega \le \sum_{s=2}^\omega (s - 1) k_s(G) \mu(G)^{\omega-s}$,
     with equality if and only if `(G.induce G.support).IsCompleteMultipartite`.
3. **Spectral clique supersaturation**:
   `PaperLib.SimpleGraph.clique_count_ge_of_adjSpectralRadius`, proving
   $k_{r+1}(G) \ge (\frac{\mu(G)}{|V|} - 1 + \frac{1}{r}) \frac{r(r - 1)}{r + 1}
   (\frac{|V|}{r})^{r+1}$
   for every nonempty finite simple graph $G$ and $r \ge 2$.

## Main results

* `PaperLib.SimpleGraph.sum_incidentClique_adjMatrix_sub_le`,
  `PaperLib.SimpleGraph.sum_incidentClique_vertexWalk_sub_le`,
  `PaperLib.SimpleGraph.vertexWalkCount_sub_sum_clique_le`.
* `PaperLib.SimpleGraph.adjSpectralRadius_pow_succ_le_clique_sum`,
  `PaperLib.SimpleGraph.adjSpectralRadius_pow_cliqueNum_le_sum`,
  `PaperLib.SimpleGraph.adjSpectralRadius_pow_cliqueNum_eq_sum_iff`.
* `PaperLib.SimpleGraph.clique_count_ge_of_adjSpectralRadius`.

## References

* Béla Bollobás and Vladimir Nikiforov, *Cliques and the spectral radius*,
  Journal of Combinatorial Theory Series B (2007). DOI: 10.1016/j.jctb.2006.12.002.
* Vladimir Nikiforov, *Some Inequalities for the Largest Eigenvalue of a Graph*,
  Combinatorics, Probability and Computing (2002). DOI: 10.1017/s0963548301004928.
* Béla Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer (1998),
  Chapter IV & Chapter VIII. DOI: 10.1007/978-1-4612-0619-4.
-/

public section

open Finset _root_.SimpleGraph
open scoped BigOperators Matrix

namespace PaperLib.SimpleGraph

/-! ### 1. Weighted Incident-Clique Recursion and Walk–Clique Bounds -/

section WalkCliqueRecursion

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma neighbor_clique_sub_ext_le_and_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : ℕ} (hs : 1 ≤ s) {C : Finset V} (hC : C ∈ G.cliqueFinset s) (v : V) :
    let term : ℝ :=
      (#(G.neighborFinset v ∩ C) : ℝ) - (if v ∈ cliqueExtFinset G C then 1 else 0)
    term ≤ ((s - 1 : ℕ) : ℝ) ∧
      (term = ((s - 1 : ℕ) : ℝ) ↔ #(C \ G.neighborFinset v) ≤ 1) := by
  intro term
  rcases G.mem_cliqueFinset_iff.mp hC with ⟨_, hcardC⟩
  have hpart : #(G.neighborFinset v ∩ C) + #(C \ G.neighborFinset v) = s := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff, hcardC]
  have hs1_cast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs, Nat.cast_one]
  by_cases hv_ext : v ∈ cliqueExtFinset G C
  · rcases mem_cliqueExtFinset_iff.mp hv_ext with ⟨_, hadj⟩
    have hsdiff : C \ G.neighborFinset v = ∅ := by
      ext u
      simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.notMem_empty, iff_false,
        not_and, not_not]
      intro huC; exact (hadj u huC).symm
    have hint : #(G.neighborFinset v ∩ C) = s := by
      rw [hsdiff, Finset.card_empty, add_zero] at hpart; exact hpart
    have hterm_eq : term = ((s - 1 : ℕ) : ℝ) := by
      dsimp [term]; simp [hv_ext, hint, hs1_cast]
    exact ⟨hterm_eq.le, by simp [hterm_eq, hsdiff]⟩
  · have hsdiff_pos : 1 ≤ #(C \ G.neighborFinset v) := by
      by_cases hvC : v ∈ C
      · exact Finset.card_pos.mpr ⟨v, Finset.mem_sdiff.mpr
          ⟨hvC, fun hn ↦ G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hn)⟩⟩
      · have hnot_all : ¬ ∀ u ∈ C, G.Adj u v := fun hall ↦
          hv_ext (mem_cliqueExtFinset_iff.mpr ⟨hvC, hall⟩)
        push Not at hnot_all
        rcases hnot_all with ⟨u₀, hu₀C, hnadj⟩
        exact Finset.card_pos.mpr ⟨u₀, Finset.mem_sdiff.mpr
          ⟨hu₀C, fun hn ↦ hnadj ((G.mem_neighborFinset v u₀).mp hn).symm⟩⟩
    have hint_le : #(G.neighborFinset v ∩ C) ≤ s - 1 := by omega
    have hterm_val : term = (#(G.neighborFinset v ∩ C) : ℝ) := by dsimp [term]; simp [hv_ext]
    refine ⟨hterm_val ▸ (by exact_mod_cast hint_le), ?_⟩
    rw [hterm_val]
    constructor
    · intro heq
      have hnat : #(G.neighborFinset v ∩ C) = s - 1 := by exact_mod_cast heq
      omega
    · intro hle1
      have hnat : #(G.neighborFinset v ∩ C) = s - 1 := by omega
      exact_mod_cast hnat

private lemma sum_incidentClique_adjMatrix_sub_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ) (w : V → ℝ) :
    (∑ u : V, (incidentCliqueCount G s u : ℝ) * (G.adjMatrix ℝ *ᵥ w) u) -
        ∑ v : V, (incidentCliqueCount G (s + 1) v : ℝ) * w v =
      ∑ C ∈ G.cliqueFinset s, ∑ v : V,
        ((#(G.neighborFinset v ∩ C) : ℝ) - (if v ∈ cliqueExtFinset G C then 1 else 0)) * w v := by
  have hlhs1 :
      (∑ u : V, (incidentCliqueCount G s u : ℝ) * (G.adjMatrix ℝ *ᵥ w) u) =
        ∑ C ∈ G.cliqueFinset s, ∑ v : V, (#(G.neighborFinset v ∩ C) : ℝ) * w v := by
    have hmul : ∀ u : V, (G.adjMatrix ℝ *ᵥ w) u = ∑ v : V, if G.Adj u v then w v else 0 := by
      intro u; simp [Matrix.mulVec, dotProduct, adjMatrix_apply]
    have hinc : ∀ u : V, (incidentCliqueCount G s u : ℝ) =
        ∑ C ∈ G.cliqueFinset s, if u ∈ C then 1 else 0 := fun u ↦ by
      rw [incidentCliqueCount_def, Finset.card_filter, Nat.cast_sum]; simp
    simp_rw [hinc, hmul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hcard : (#(G.neighborFinset v ∩ C) : ℝ) =
        ∑ u : V, if u ∈ C ∧ G.Adj u v then 1 else 0 := by
      have hnat : #(G.neighborFinset v ∩ C) =
          #(Finset.univ.filter fun u : V ↦ u ∈ C ∧ G.Adj u v) := by
        congr 1; ext u; simp [Finset.mem_inter, mem_neighborFinset, G.adj_comm, and_comm]
      rw [hnat, Finset.card_filter, Nat.cast_sum]; simp
    rw [hcard, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases huC : u ∈ C <;> by_cases hadj : G.Adj u v <;> simp [huC, hadj]
  have hlhs2 :
      (∑ v : V, (incidentCliqueCount G (s + 1) v : ℝ) * w v) =
        ∑ C ∈ G.cliqueFinset s, ∑ v : V,
          (if v ∈ cliqueExtFinset G C then (1 : ℝ) else 0) * w v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    -- Bijection between `incidentCliqueFinset G (s + 1) v` and
    -- `(G.cliqueFinset s).filter (v ∈ cliqueExtFinset G ·)` via `D ↦ D.erase v`:
    have hbij : incidentCliqueCount G (s + 1) v =
        #((G.cliqueFinset s).filter fun C ↦ v ∈ cliqueExtFinset G C) := by
      rw [incidentCliqueCount_def, ← incidentCliqueFinset_def]
      refine Finset.card_bij (fun D _ ↦ D.erase v) ?_ ?_ ?_
      · intro D hD
        rcases mem_incidentCliqueFinset_iff.mp hD with ⟨⟨hclD, hcardD⟩, hvD⟩
        refine Finset.mem_filter.mpr ⟨G.mem_cliqueFinset_iff.mpr ⟨hclD.subset ?_, ?_⟩, ?_⟩
        · intro x hx; exact Finset.mem_of_mem_erase hx
        · rw [Finset.card_erase_of_mem hvD, hcardD, Nat.add_sub_cancel]
        · exact mem_cliqueExtFinset_iff.mpr ⟨Finset.notMem_erase v D,
            fun u hu ↦ hclD (Finset.mem_of_mem_erase hu) hvD (Finset.ne_of_mem_erase hu)⟩
      · intro D₁ hD₁ D₂ hD₂ heq
        have hv1 : v ∈ D₁ := (mem_incidentCliqueFinset_iff.mp hD₁).2
        have hv2 : v ∈ D₂ := (mem_incidentCliqueFinset_iff.mp hD₂).2
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
      · intro C hC
        rcases Finset.mem_filter.mp hC with ⟨hCs, hv_ext⟩
        rcases mem_cliqueExtFinset_iff.mp hv_ext with ⟨hvC, hadj⟩
        rcases G.mem_cliqueFinset_iff.mp hCs with ⟨hclC, hcardC⟩
        refine ⟨insert v C, mem_incidentCliqueFinset_iff.mpr ⟨⟨?_, ?_⟩,
          Finset.mem_insert_self v C⟩, Finset.erase_insert hvC⟩
        · rw [Finset.coe_insert]
          exact hclC.insert fun b hb _ ↦ (hadj b hb).symm
        · rw [Finset.card_insert_of_notMem hvC, hcardC]
    rw [hbij, Finset.card_filter, Nat.cast_sum]
    simp
  rw [hlhs1, hlhs2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ (sub_mul _ _ _).symm

/-- **Weighted Incident-Clique Adjacency Inequality**: for every $s \ge 1$ and entrywise
nonnegative vector $w : V \to \mathbb{R}$,
$\sum_{u \in V} k_s(G, u) (A(G) w)_u - \sum_{u \in V} k_{s+1}(G, u) w_u \le
(s - 1) k_s(G) \sum_{u \in V} w_u$. -/
theorem sum_incidentClique_adjMatrix_sub_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : ℕ} (hs : 1 ≤ s) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    (∑ u : V, (incidentCliqueCount G s u : ℝ) * (G.adjMatrix ℝ *ᵥ w) u) -
        ∑ u : V, (incidentCliqueCount G (s + 1) u : ℝ) * w u ≤
      ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) * ∑ u : V, w u := by
  rw [sum_incidentClique_adjMatrix_sub_eq G s w]
  calc ∑ C ∈ G.cliqueFinset s, ∑ v : V,
          ((#(G.neighborFinset v ∩ C) : ℝ) - (if v ∈ cliqueExtFinset G C then 1 else 0)) * w v
      ≤ ∑ _C ∈ G.cliqueFinset s, ∑ v : V, ((s - 1 : ℕ) : ℝ) * w v := by
        refine Finset.sum_le_sum fun C hC ↦ Finset.sum_le_sum fun v _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (neighbor_clique_sub_ext_le_and_eq_iff G hs hC v).1 (hw v)
    _ = ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) * ∑ v : V, w v := by
        simp_rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring

/-- **Nikiforov's Walk–Clique Inequality**: for every $s \ge 1$ and $l \ge 1$,
$\sum_{u \in V} (k_s(G, u) w_{l+1}(G, u) - k_{s+1}(G, u) w_l(G, u)) \le
(s - 1) k_s(G) w_l(G)$. -/
theorem sum_incidentClique_vertexWalk_sub_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {s l : ℕ} (hs : 1 ≤ s) (hl : 1 ≤ l) :
    (∑ u : V, ((incidentCliqueCount G s u : ℝ) * (vertexWalkCountAt G (l + 1) u : ℝ) -
        (incidentCliqueCount G (s + 1) u : ℝ) * (vertexWalkCountAt G l u : ℝ))) ≤
      ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) * (vertexWalkCount G l : ℝ) := by
  have hw := sum_incidentClique_adjMatrix_sub_le G hs
    (w := fun v ↦ (vertexWalkCountAt G l v : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
  rw [adjMatrix_mulVec_vertexWalkCountAt G hl, ← Finset.sum_sub_distrib,
    ← Nat.cast_sum, ← vertexWalkCount_def] at hw
  exact hw

/-- **Telescoped Walk–Clique Bound**: for $r \ge 2$ and $l \ge 2$,
$w_{l+r}(G) - \sum_{s=2}^r (s - 1) k_s(G) w_{l+r-s}(G) \le (r + 1) k_{r+1}(G) w_{l-1}(G)$. -/
theorem vertexWalkCount_sub_sum_clique_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {r l : ℕ} (hr : 2 ≤ r) (hl : 2 ≤ l) :
    (vertexWalkCount G (l + r) : ℝ) -
        ∑ s ∈ Finset.Icc 2 r,
          ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) *
            (vertexWalkCount G (l + r - s) : ℝ) ≤
      ((r + 1 : ℕ) : ℝ) * (#(G.cliqueFinset (r + 1)) : ℝ) *
        (vertexWalkCount G (l - 1) : ℝ) := by
  -- Prove by induction on `m ≥ 2` uniformly in `l' ≥ 1`:
  have htele_gen : ∀ m, 2 ≤ m → ∀ l', 1 ≤ l' →
      (∑ u : V, (incidentCliqueCount G 2 u : ℝ) * (vertexWalkCountAt G (l' + m - 1) u : ℝ)) -
          ∑ u : V, (incidentCliqueCount G (m + 1) u : ℝ) * (vertexWalkCountAt G l' u : ℝ) ≤
        ∑ s ∈ Finset.Icc 2 m,
          ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) *
            (vertexWalkCount G (l' + m - s) : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro l' hl'
      rw [Finset.Icc_self, Finset.sum_singleton, show l' + 2 - 2 = l' by omega,
        show l' + 2 - 1 = l' + 1 by omega, ← Finset.sum_sub_distrib]
      exact sum_incidentClique_vertexWalk_sub_le G (by omega) hl'
    | succ m hm ih =>
      intro l' hl'
      have ihm := ih (l' + 1) (by omega)
      have hlast := sum_incidentClique_vertexWalk_sub_le G (s := m + 1) (l := l') (by omega) hl'
      rw [Finset.sum_sub_distrib] at hlast
      have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hidx1 : l' + 1 + m - 1 = l' + (m + 1) - 1 := by omega
      have hidx2 : l' + (m + 1) - (m + 1) = l' := by omega
      have hsum_eq :
          ∑ s ∈ Finset.Icc 2 m,
              ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) *
                (vertexWalkCount G (l' + 1 + m - s) : ℝ) =
            ∑ s ∈ Finset.Icc 2 m,
              ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) *
                (vertexWalkCount G (l' + (m + 1) - s) : ℝ) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsm : s ≤ m := (Finset.mem_Icc.mp hs).2
        rw [show l' + 1 + m - s = l' + (m + 1) - s by omega]
      rw [hidx1, hsum_eq] at ihm
      rw [hidx2]
      linarith
  have h1 := htele_gen r hr l (by omega)
  have hhead :
      (∑ u : V, (incidentCliqueCount G 2 u : ℝ) * (vertexWalkCountAt G (l + r - 1) u : ℝ)) =
        (vertexWalkCount G (l + r) : ℝ) := by
    simp_rw [incidentCliqueCount_two G]
    have hnat := vertexWalkCount_succ_eq_sum_degree_mul G (k := l + r - 1) (by omega)
    rw [show l + r - 1 + 1 = l + r by omega] at hnat
    exact_mod_cast hnat.symm
  have htail :
      (∑ u : V, (incidentCliqueCount G (r + 1) u : ℝ) * (vertexWalkCountAt G l u : ℝ)) ≤
        ((r + 1 : ℕ) : ℝ) * (#(G.cliqueFinset (r + 1)) : ℝ) *
          (vertexWalkCount G (l - 1) : ℝ) := by
    calc ∑ u : V, (incidentCliqueCount G (r + 1) u : ℝ) * (vertexWalkCountAt G l u : ℝ)
        ≤ ∑ u : V, (incidentCliqueCount G (r + 1) u : ℝ) * (vertexWalkCount G (l - 1) : ℝ) := by
          refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact_mod_cast vertexWalkCountAt_le_vertexWalkCount G hl u
      _ = (∑ u : V, (incidentCliqueCount G (r + 1) u : ℝ)) *
            (vertexWalkCount G (l - 1) : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = ((r + 1 : ℕ) : ℝ) * (#(G.cliqueFinset (r + 1)) : ℝ) *
            (vertexWalkCount G (l - 1) : ℝ) := by
          congr 1; exact_mod_cast sum_incidentCliqueCount G (r + 1)
  linarith

end WalkCliqueRecursion

/-! ### 2. Clique–Eigenvalue Polynomial Hierarchy and Multipartite Rigidity -/

section PolynomialHierarchy

private lemma exists_simplex_nonneg_eigenvector_adjSpectralRadius {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧ ∑ v : V, x v = 1 ∧
      G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x := by
  classical
  obtain ⟨v, hv_nn, hv_unit, hv_eig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_unit
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hv_ne
  have hs_pos : 0 < ∑ u : V, v u :=
    Finset.sum_pos' (fun u _ ↦ hv_nn u) ⟨u₀, Finset.mem_univ u₀,
      lt_of_le_of_ne (hv_nn u₀) (Ne.symm hu₀)⟩
  let s := ∑ u : V, v u
  refine ⟨s⁻¹ • v, fun u ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hv_nn u), ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs_pos.ne'
  · rw [Matrix.mulVec_smul, hv_eig, smul_comm]

private lemma eig_adj_eq_zero_of_eq_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {μ : ℝ} {x : V → ℝ}
    (hx_nn : ∀ w, 0 ≤ x w) (hx_eig : G.adjMatrix ℝ *ᵥ x = μ • x)
    {u w : V} (hx0 : x u = 0) (hadj : G.Adj u w) : x w = 0 := by
  classical
  have hrow := congrFun hx_eig u
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply,
    smul_eq_mul, hx0, mul_zero] at hrow
  have hterm : (if G.Adj u w then (1 : ℝ) else 0) * x w = x w := by simp [hadj]
  have hle : x w ≤ ∑ z : V, (if G.Adj u z then (1 : ℝ) else 0) * x z := by
    rw [← hterm]
    exact Finset.single_le_sum (f := fun z ↦ (if G.Adj u z then (1 : ℝ) else 0) * x z)
      (fun z _ ↦ mul_nonneg (by split_ifs <;> norm_num) (hx_nn z)) (Finset.mem_univ w)
  exact le_antisymm (by linarith [hle, hrow]) (hx_nn w)

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_incidentCliqueCount_two_mul_eigenvector (G : SimpleGraph V)
    [DecidableRel G.Adj] {μ : ℝ} {x : V → ℝ} (hx_sum : ∑ v : V, x v = 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = μ • x) :
    ∑ u : V, (incidentCliqueCount G 2 u : ℝ) * x u = μ := by
  simp_rw [incidentCliqueCount_two G]
  have hsym : (G.adjMatrix ℝ).IsSymm := G.isSymm_adjMatrix (α := ℝ)
  have h1 : G.adjMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ)) = fun u ↦ (G.degree u : ℝ) := by
    ext u
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum,
      Matrix.mulVec, dotProduct]
    simp only [adjMatrix_apply, mul_one, ← Finset.sum_filter, Nat.cast_one]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v; simp [mem_neighborFinset]
  calc ∑ u : V, (G.degree u : ℝ) * x u
      = (G.adjMatrix ℝ *ᵥ fun _ ↦ (1 : ℝ)) ⬝ᵥ x := by rw [h1, dotProduct]
    _ = (fun _ ↦ (1 : ℝ)) ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq,
          dotProduct_comm]
    _ = μ := by rw [hx_eig]; simp [dotProduct, ← Finset.mul_sum, hx_sum]

private lemma mul_sum_clique_poly_Icc (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : ℝ) (m : ℕ) :
    μ * (∑ s ∈ Finset.Icc 2 m,
        ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) * μ ^ (m - s)) =
      ∑ s ∈ Finset.Icc 2 m,
        ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) * μ ^ (m + 1 - s) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsm : s ≤ m := (Finset.mem_Icc.mp hs).2
  rw [show m + 1 - s = (m - s) + 1 by omega, pow_succ']
  ring

private lemma sum_clique_poly_Icc_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    ∑ s ∈ Finset.Icc 2 (m + 1),
        ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) * μ ^ (m + 1 - s) =
      ((m + 1 - 1 : ℕ) : ℝ) * (#(G.cliqueFinset (m + 1)) : ℝ) +
        μ * ∑ s ∈ Finset.Icc 2 m,
          ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) * μ ^ (m - s) := by
  have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, mul_one,
    mul_sum_clique_poly_Icc]

private lemma simplex_eigenvector_clique_recursion (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx_sum : ∑ v : V, x v = 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) {r : ℕ} (hr : 2 ≤ r) :
    G.adjSpectralRadius ^ r ≤
      (∑ u : V, (incidentCliqueCount G (r + 1) u : ℝ) * x u) +
        ∑ s ∈ Finset.Icc 2 r,
          ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) * G.adjSpectralRadius ^ (r - s) := by
  set μ := G.adjSpectralRadius
  have hμ_nn : 0 ≤ μ := G.adjSpectralRadius_nonneg
  have hstep : ∀ s ≥ 1,
      μ * (∑ u : V, (incidentCliqueCount G s u : ℝ) * x u) -
          ∑ u : V, (incidentCliqueCount G (s + 1) u : ℝ) * x u ≤
        ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) := by
    intro s hs
    have h := sum_incidentClique_adjMatrix_sub_le G hs hx_nn
    rw [hx_eig, hx_sum, mul_one] at h
    have hmul : (∑ u : V, (incidentCliqueCount G s u : ℝ) * (μ • x) u) =
        μ * ∑ u : V, (incidentCliqueCount G s u : ℝ) * x u := by
      simp_rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext u; ring
    linarith
  have hk2 : ∑ u : V, (incidentCliqueCount G 2 u : ℝ) * x u = μ :=
    sum_incidentCliqueCount_two_mul_eigenvector G hx_sum hx_eig
  induction r, hr using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one]
    have h2 := hstep 2 (by omega)
    rw [hk2, ← sq] at h2
    linarith
  | succ m hm ih =>
    have hmul_ih := mul_le_mul_of_nonneg_left ih hμ_nn
    have hm_step := hstep (m + 1) (by omega)
    rw [sum_clique_poly_Icc_succ G μ hm, pow_succ']
    linarith

/-- **Clique–Eigenvalue Polynomial Inequality**: for every finite simple graph $G$ and every
integer $r \ge 2$,
$\mu(G)^{r+1} \le (r + 1) k_{r+1}(G) + \sum_{s=2}^r (s - 1) k_s(G) \mu(G)^{r+1-s}$. -/
theorem adjSpectralRadius_pow_succ_le_clique_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hr : 2 ≤ r) :
    G.adjSpectralRadius ^ (r + 1) ≤
      ((r + 1 : ℕ) : ℝ) * (#(G.cliqueFinset (r + 1)) : ℝ) +
        ∑ s ∈ Finset.Icc 2 r,
          ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) *
            G.adjSpectralRadius ^ (r + 1 - s) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [G.adjSpectralRadius_isEmpty, zero_pow (by omega)]
    exact add_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (by positivity))
  · obtain ⟨x, hx_nn, hx_sum, hx_eig⟩ :=
      exists_simplex_nonneg_eigenvector_adjSpectralRadius G
    set μ := G.adjSpectralRadius
    have hrec := simplex_eigenvector_clique_recursion G hx_nn hx_sum hx_eig hr
    have hμx_le_one : ∀ u : V, μ * x u ≤ 1 := fun u ↦ by
      have hrow := congrFun hx_eig u
      simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply,
        smul_eq_mul, ite_mul, one_mul, zero_mul] at hrow
      rw [← hrow, ← hx_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      split_ifs <;> [exact le_rfl; exact hx_nn v]
    have hmul := mul_le_mul_of_nonneg_left hrec G.adjSpectralRadius_nonneg
    have hlead :
        μ * (∑ u : V, (incidentCliqueCount G (r + 1) u : ℝ) * x u) ≤
          ((r + 1 : ℕ) : ℝ) * (#(G.cliqueFinset (r + 1)) : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ u : V, μ * ((incidentCliqueCount G (r + 1) u : ℝ) * x u)
          = ∑ u : V, (incidentCliqueCount G (r + 1) u : ℝ) * (μ * x u) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ u : V, (incidentCliqueCount G (r + 1) u : ℝ) * 1 :=
            Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hμx_le_one u)
              (Nat.cast_nonneg _)
        _ = ((r + 1 : ℕ) : ℝ) * (#(G.cliqueFinset (r + 1)) : ℝ) := by
            simp only [mul_one]; exact_mod_cast sum_incidentCliqueCount G (r + 1)
    have hsum_pow := mul_sum_clique_poly_Icc G μ r
    rw [pow_succ']
    linarith

/-- **Nikiforov's Clique Polynomial Inequality at $\omega(G)$**: for every nonempty finite simple
graph $G$ with $\omega = \omega(G)$,
$\mu(G)^\omega \le \sum_{s=2}^\omega (s - 1) k_s(G) \mu(G)^{\omega - s}$. -/
theorem adjSpectralRadius_pow_cliqueNum_le_sum [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjSpectralRadius ^ G.cliqueNum ≤
      ∑ s ∈ Finset.Icc 2 G.cliqueNum,
        ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) *
          G.adjSpectralRadius ^ (G.cliqueNum - s) := by
  have hω1 : 1 ≤ G.cliqueNum := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  rcases eq_or_lt_of_le hω1 with hω_eq1 | hω_gt1
  · -- When `ω = 1`, `G` has no edges, so `G.adjSpectralRadius = 0`:
    have hcf2 : G.CliqueFree 2 := by simpa [← hω_eq1] using cliqueFree_cliqueNum_succ G
    have hk2 : #(G.cliqueFinset 2) = 0 := Finset.card_eq_zero.mpr
      (G.cliqueFinset_eq_empty_iff.mpr hcf2)
    rw [card_cliqueFinset_two G] at hk2
    have hμ0 : G.adjSpectralRadius = 0 := by
      have hsq := hcf2.adjSpectralRadius_sq_le le_rfl
      rw [hk2] at hsq; simp at hsq
      exact le_antisymm (by nlinarith [G.adjSpectralRadius_nonneg]) G.adjSpectralRadius_nonneg
    rw [← hω_eq1, hμ0, pow_one]; simp
  · obtain ⟨x, hx_nn, hx_sum, hx_eig⟩ :=
      exists_simplex_nonneg_eigenvector_adjSpectralRadius G
    have hrec := simplex_eigenvector_clique_recursion G hx_nn hx_sum hx_eig hω_gt1
    have hcf : G.CliqueFree (G.cliqueNum + 1) := cliqueFree_cliqueNum_succ G
    have hemp : G.cliqueFinset (G.cliqueNum + 1) = ∅ := G.cliqueFinset_eq_empty_iff.mpr hcf
    have hzero : ∀ u, incidentCliqueCount G (G.cliqueNum + 1) u = 0 := fun u ↦ by
      rw [incidentCliqueCount_def, hemp]; simp
    simpa [hzero] using hrec

private lemma eq_clique_poly_of_isCompleteMultipartite_support [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmp : (G.induce G.support).IsCompleteMultipartite) :
    G.adjSpectralRadius ^ G.cliqueNum =
      ∑ s ∈ Finset.Icc 2 G.cliqueNum,
        ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) *
          G.adjSpectralRadius ^ (G.cliqueNum - s) := by
  have hω1 : 1 ≤ G.cliqueNum := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  rcases eq_or_lt_of_le hω1 with hω_eq1 | hω_gt1
  · refine le_antisymm (adjSpectralRadius_pow_cliqueNum_le_sum G) ?_
    rw [← hω_eq1]; simp [G.adjSpectralRadius_nonneg]
  · obtain ⟨x, _, hx_sum, hx_eig⟩ :=
      exists_simplex_nonneg_eigenvector_adjSpectralRadius G
    set μ := G.adjSpectralRadius
    have hμ_pos : 0 < μ := by
      obtain ⟨D, hD⟩ := G.exists_isNClique_cliqueNum
      obtain ⟨C, hCD, hcardC⟩ := Finset.exists_subset_card_eq (s := D) (n := 2)
        (by rw [hD.2]; omega)
      have hC2 : C ∈ G.cliqueFinset 2 :=
        G.mem_cliqueFinset_iff.mpr ⟨hD.1.subset (Finset.coe_subset.mpr hCD), hcardC⟩
      have he_pos : 0 < #G.edgeFinset := by
        rw [← card_cliqueFinset_two G]; exact Finset.card_pos.mpr ⟨C, hC2⟩
      exact lt_of_lt_of_le zero_lt_one (G.one_le_adjSpectralRadius_of_card_edgeFinset_pos he_pos)
    have hx_zero_outside : ∀ v : V, v ∉ G.support → x v = 0 := by
      intro v hv
      have hrow := congrFun hx_eig v
      simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul] at hrow
      have hsum0 : (∑ w : V, (if G.Adj v w then (1 : ℝ) else 0) * x w) = 0 :=
        Finset.sum_eq_zero fun w _ ↦ by
          have hn : ¬ G.Adj v w := fun ha ↦ hv ⟨w, ha⟩
          simp [hn]
      rw [hsum0] at hrow
      exact (mul_eq_zero.mp hrow.symm).resolve_left hμ_pos.ne'
    have hstep_eq : ∀ s, 2 ≤ s →
        μ * (∑ u : V, (incidentCliqueCount G s u : ℝ) * x u) -
            ∑ u : V, (incidentCliqueCount G (s + 1) u : ℝ) * x u =
          ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) := by
      intro s hs
      have hid := sum_incidentClique_adjMatrix_sub_eq G s x
      have hmul : (∑ u : V, (incidentCliqueCount G s u : ℝ) * (G.adjMatrix ℝ *ᵥ x) u) =
          μ * ∑ u : V, (incidentCliqueCount G s u : ℝ) * x u := by
        rw [hx_eig]; simp_rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext u; ring
      rw [← hmul, hid]
      have hC_eq : ∀ C ∈ G.cliqueFinset s,
          (∑ v : V,
            ((#(G.neighborFinset v ∩ C) : ℝ) - (if v ∈ cliqueExtFinset G C then 1 else 0)) * x v) =
          ((s - 1 : ℕ) : ℝ) * ∑ v : V, x v := by
        intro C hC
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hv_supp : v ∈ G.support
        · congr 1
          refine (neighbor_clique_sub_ext_le_and_eq_iff G (by omega) hC v).2.mpr ?_
          by_contra hgt
          obtain ⟨S₂, hS₂_sub, hcard2⟩ := Finset.exists_subset_card_eq (n := 2)
            (not_le.mp hgt : 2 ≤ #(C \ G.neighborFinset v))
          rcases Finset.card_eq_two.mp hcard2 with ⟨a, b, hab, rfl⟩
          have ha : a ∈ C \ G.neighborFinset v := hS₂_sub (by simp)
          have hb : b ∈ C \ G.neighborFinset v := hS₂_sub (by simp)
          rcases G.mem_cliqueFinset_iff.mp hC with ⟨hclC, _⟩
          have hadj_ab : G.Adj a b := hclC (Finset.mem_sdiff.mp ha).1
            (Finset.mem_sdiff.mp hb).1 hab
          have ha_supp : a ∈ G.support := ⟨b, hadj_ab⟩
          have hb_supp : b ∈ G.support := ⟨a, hadj_ab.symm⟩
          have hnva : ¬ G.Adj a v := fun h ↦
            (Finset.mem_sdiff.mp ha).2 ((G.mem_neighborFinset v a).mpr h.symm)
          have hnvb : ¬ G.Adj v b := fun h ↦
            (Finset.mem_sdiff.mp hb).2 ((G.mem_neighborFinset v b).mpr h)
          have htrans := (isCompleteMultipartite_iff_forall (G.induce G.support)).mp hmp
            (u := ⟨a, ha_supp⟩) (v := ⟨v, hv_supp⟩) (w := ⟨b, hb_supp⟩) hnva hnvb
          exact htrans hadj_ab
        · rw [hx_zero_outside v hv_supp, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hC_eq, hx_sum, mul_one, Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Telescope equality `s = 2 .. ω`:
    have hk2 : ∑ u : V, (incidentCliqueCount G 2 u : ℝ) * x u = μ :=
      sum_incidentCliqueCount_two_mul_eigenvector G hx_sum hx_eig
    have htele : ∀ r, 2 ≤ r →
        μ ^ r =
          (∑ u : V, (incidentCliqueCount G (r + 1) u : ℝ) * x u) +
            ∑ s ∈ Finset.Icc 2 r,
              ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) * μ ^ (r - s) := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base =>
        rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one]
        have h2 := hstep_eq 2 le_rfl
        rw [hk2, ← sq] at h2; linarith
      | succ m hm ih =>
        have hmul := congrArg (μ * ·) ih
        have hm_eq := hstep_eq (m + 1) (by omega)
        rw [sum_clique_poly_Icc_succ G μ hm, pow_succ']
        linarith
    have hω_eq := htele G.cliqueNum hω_gt1
    have hemp : G.cliqueFinset (G.cliqueNum + 1) = ∅ :=
      G.cliqueFinset_eq_empty_iff.mpr (cliqueFree_cliqueNum_succ G)
    have hzero : ∀ u, incidentCliqueCount G (G.cliqueNum + 1) u = 0 := fun u ↦ by
      rw [incidentCliqueCount_def, hemp]; simp
    simpa [hzero] using hω_eq

private lemma eq_step_two_of_eq_clique_poly (G : SimpleGraph V) [DecidableRel G.Adj]
    (hω_gt1 : 1 < G.cliqueNum)
    (heq : G.adjSpectralRadius ^ G.cliqueNum =
      ∑ s ∈ Finset.Icc 2 G.cliqueNum,
        ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) *
          G.adjSpectralRadius ^ (G.cliqueNum - s))
    {x : V → ℝ} (hx_nn : ∀ u, 0 ≤ x u) (hx_sum : ∑ u : V, x u = 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hμ_pos : 0 < G.adjSpectralRadius) :
    G.adjSpectralRadius * (∑ u : V, (incidentCliqueCount G 2 u : ℝ) * x u) -
        ∑ u : V, (incidentCliqueCount G 3 u : ℝ) * x u =
      ((2 - 1 : ℕ) : ℝ) * (#(G.cliqueFinset 2) : ℝ) := by
  set μ := G.adjSpectralRadius
  by_contra hne_s2
  have hstep : ∀ s ≥ 1,
      μ * (∑ u : V, (incidentCliqueCount G s u : ℝ) * x u) -
          ∑ u : V, (incidentCliqueCount G (s + 1) u : ℝ) * x u ≤
        ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) := by
    intro s hs
    have h := sum_incidentClique_adjMatrix_sub_le G hs hx_nn
    rw [hx_eig, hx_sum, mul_one] at h
    have hmul : (∑ u : V, (incidentCliqueCount G s u : ℝ) * (μ • x) u) =
        μ * ∑ u : V, (incidentCliqueCount G s u : ℝ) * x u := by
      simp_rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext u; ring
    linarith
  have hs2_lt :
      μ * (∑ u : V, (incidentCliqueCount G 2 u : ℝ) * x u) -
          ∑ u : V, (incidentCliqueCount G 3 u : ℝ) * x u <
        ((2 - 1 : ℕ) : ℝ) * (#(G.cliqueFinset 2) : ℝ) :=
    lt_of_le_of_ne (hstep 2 (by omega)) hne_s2
  have hk2 : ∑ u : V, (incidentCliqueCount G 2 u : ℝ) * x u = μ :=
    sum_incidentCliqueCount_two_mul_eigenvector G hx_sum hx_eig
  have hstrict : ∀ r, 2 ≤ r →
      μ ^ r <
        (∑ u : V, (incidentCliqueCount G (r + 1) u : ℝ) * x u) +
          ∑ s ∈ Finset.Icc 2 r,
            ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) * μ ^ (r - s) := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one]
      rw [hk2, ← sq] at hs2_lt; linarith
    | succ m hm ih =>
      have hmul_lt := mul_lt_mul_of_pos_left ih hμ_pos
      have hm_step := hstep (m + 1) (by omega)
      rw [sum_clique_poly_Icc_succ G μ hm, pow_succ']
      linarith
  have hlt_ω := hstrict G.cliqueNum hω_gt1
  have hemp : G.cliqueFinset (G.cliqueNum + 1) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun C hC ↦
      cliqueFree_cliqueNum_succ G C (G.mem_cliqueFinset_iff.mp hC)
  have hzero : ∀ u, incidentCliqueCount G (G.cliqueNum + 1) u = 0 := fun u ↦ by
    rw [incidentCliqueCount_def, hemp]; simp
  simp only [hzero, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add] at hlt_ω
  linarith [heq]

private lemma isCompleteMultipartite_support_of_eq_clique_poly [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heq :
      G.adjSpectralRadius ^ G.cliqueNum =
        ∑ s ∈ Finset.Icc 2 G.cliqueNum,
          ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) *
            G.adjSpectralRadius ^ (G.cliqueNum - s)) :
    (G.induce G.support).IsCompleteMultipartite := by
  have hω1 : 1 ≤ G.cliqueNum := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  rcases eq_or_lt_of_le hω1 with hω_eq1 | hω_gt1
  · -- When `ω = 1`, `G` has no edges, so `G.support = ∅`:
    have hcf2 : G.CliqueFree 2 := by simpa [← hω_eq1] using cliqueFree_cliqueNum_succ G
    rw [isCompleteMultipartite_iff_forall]
    rintro ⟨u, w, hadj⟩
    exfalso
    exact hcf2 {u, w} ⟨by rw [Finset.coe_pair]; exact isClique_pair.mpr fun _ ↦ hadj,
      Finset.card_pair hadj.ne⟩
  · obtain ⟨x, hx_nn, hx_sum, hx_eig⟩ :=
      exists_simplex_nonneg_eigenvector_adjSpectralRadius G
    set μ := G.adjSpectralRadius
    have hμ_pos : 0 < μ := by
      obtain ⟨D, hD⟩ := G.exists_isNClique_cliqueNum
      obtain ⟨C, hCD, hcardC⟩ := Finset.exists_subset_card_eq (s := D) (n := 2)
        (by rw [hD.2]; omega)
      have hC2 : C ∈ G.cliqueFinset 2 :=
        G.mem_cliqueFinset_iff.mpr ⟨hD.1.subset (Finset.coe_subset.mpr hCD), hcardC⟩
      have he_pos : 0 < #G.edgeFinset := by
        rw [← card_cliqueFinset_two G]; exact Finset.card_pos.mpr ⟨C, hC2⟩
      exact lt_of_lt_of_le zero_lt_one (G.one_le_adjSpectralRadius_of_card_edgeFinset_pos he_pos)
    have hs2_eq :=
      eq_step_two_of_eq_clique_poly G hω_gt1 heq hx_nn hx_sum hx_eig hμ_pos
    -- From `hs2_eq`, every `v` with `0 < x v` meets every edge `{a, b}` of `G`:
    have hid2 := sum_incidentClique_adjMatrix_sub_eq G 2 x
    have hmul2 : (∑ u : V, (incidentCliqueCount G 2 u : ℝ) * (G.adjMatrix ℝ *ᵥ x) u) =
        μ * ∑ u : V, (incidentCliqueCount G 2 u : ℝ) * x u := by
      rw [hx_eig]; simp_rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext u; ring
    rw [hmul2, hs2_eq] at hid2
    have hrhs2 :
        ((2 - 1 : ℕ) : ℝ) * (#(G.cliqueFinset 2) : ℝ) =
          ∑ _C ∈ G.cliqueFinset 2, ∑ v : V, ((2 - 1 : ℕ) : ℝ) * x v := by
      have h1 : (∑ v : V, ((2 - 1 : ℕ) : ℝ) * x v) = ((2 - 1 : ℕ) : ℝ) := by
        rw [← Finset.mul_sum, hx_sum, mul_one]
      rw [Finset.sum_congr rfl fun _ _ ↦ h1, Finset.sum_const, nsmul_eq_mul]
      ring
    have hdiff0 :
        ∑ C ∈ G.cliqueFinset 2, ∑ v : V,
          (((2 - 1 : ℕ) : ℝ) -
            ((#(G.neighborFinset v ∩ C) : ℝ) - (if v ∈ cliqueExtFinset G C then 1 else 0))) *
            x v = 0 := by
      have hsplit :
          (∑ C ∈ G.cliqueFinset 2, ∑ v : V,
            (((2 - 1 : ℕ) : ℝ) -
              ((#(G.neighborFinset v ∩ C) : ℝ) - (if v ∈ cliqueExtFinset G C then 1 else 0))) *
              x v) =
          (∑ _C ∈ G.cliqueFinset 2, ∑ v : V, ((2 - 1 : ℕ) : ℝ) * x v) -
            ∑ C ∈ G.cliqueFinset 2, ∑ v : V,
              ((#(G.neighborFinset v ∩ C) : ℝ) - (if v ∈ cliqueExtFinset G C then 1 else 0)) *
                x v := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ sub_mul _ _ _
      linarith [hsplit, hid2, hrhs2]
    have hpt_eq : ∀ C ∈ G.cliqueFinset 2, ∀ v : V, 0 < x v → #(C \ G.neighborFinset v) ≤ 1 := by
      intro C hC v hxv
      have hall_C := (Finset.sum_eq_zero_iff_of_nonneg fun C' hC' ↦
        Finset.sum_nonneg fun w _ ↦ mul_nonneg
          (sub_nonneg.mpr (neighbor_clique_sub_ext_le_and_eq_iff G (by omega) hC' w).1)
          (hx_nn w)).mp hdiff0 C hC
      have hvw := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ mul_nonneg
        (sub_nonneg.mpr (neighbor_clique_sub_ext_le_and_eq_iff G (by omega) hC w).1)
        (hx_nn w)).mp hall_C v (Finset.mem_univ v)
      have hsub0 := (mul_eq_zero.mp hvw).resolve_right hxv.ne'
      exact (neighbor_clique_sub_ext_le_and_eq_iff G (by omega) hC v).2.mp
        (sub_eq_zero.mp hsub0).symm
    -- Show `G.support = {v | 0 < x v}`:
    have hv₀_ex : ∃ v₀ : V, x v₀ ≠ 0 := by
      by_contra! hall
      have h0 : ∑ v : V, x v = 0 := Finset.sum_eq_zero fun v _ ↦ hall v
      linarith [hx_sum]
    obtain ⟨v₀, hxv₀⟩ := hv₀_ex
    have hxv₀_pos : 0 < x v₀ := lt_of_le_of_ne (hx_nn v₀) (Ne.symm hxv₀)
    have hsupp_pos : ∀ a : V, a ∈ G.support → 0 < x a := by
      intro a ⟨b, hadj_ab⟩
      by_contra hxa_le
      have hxa0 : x a = 0 := le_antisymm (not_lt.mp hxa_le) (hx_nn a)
      have hxb0 : x b = 0 := eig_adj_eq_zero_of_eq_zero hx_nn hx_eig hxa0 hadj_ab
      have hC_ab : ({a, b} : Finset V) ∈ G.cliqueFinset 2 := by
        refine G.mem_cliqueFinset_iff.mpr ⟨?_, Finset.card_pair hadj_ab.ne⟩
        rw [Finset.coe_pair]
        exact isClique_pair.mpr fun _ ↦ hadj_ab
      have hsdiff_v0 := hpt_eq {a, b} hC_ab v₀ hxv₀_pos
      have hnva : ¬ G.Adj v₀ a := fun hva ↦
        hxv₀ (eig_adj_eq_zero_of_eq_zero hx_nn hx_eig hxa0 hva.symm)
      have hnvb : ¬ G.Adj v₀ b := fun hvb ↦
        hxv₀ (eig_adj_eq_zero_of_eq_zero hx_nn hx_eig hxb0 hvb.symm)
      have hsdiff_eq : ({a, b} : Finset V) \ G.neighborFinset v₀ = {a, b} := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, mem_neighborFinset]
        rcases eq_or_ne u a with rfl | hua
        · simp [hnva]
        · rcases eq_or_ne u b with rfl | hub
          · simp [hnvb]
          · simp [hua, hub]
      rw [hsdiff_eq, Finset.card_pair hadj_ab.ne] at hsdiff_v0
      omega
    -- Now non-adjacency on `G.support` is transitive!
    rw [isCompleteMultipartite_iff_forall]
    rintro ⟨a, ha⟩ ⟨v, hv⟩ ⟨b, hb⟩ hnva hnvb hadj_ab
    have hadj_G : G.Adj a b := hadj_ab
    have hC_ab : ({a, b} : Finset V) ∈ G.cliqueFinset 2 := by
      refine G.mem_cliqueFinset_iff.mpr ⟨?_, Finset.card_pair hadj_G.ne⟩
      rw [Finset.coe_pair]
      exact isClique_pair.mpr fun _ ↦ hadj_G
    have hle1 := hpt_eq {a, b} hC_ab v (hsupp_pos v hv)
    have hsdiff_eq : ({a, b} : Finset V) \ G.neighborFinset v = {a, b} := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, mem_neighborFinset]
      rcases eq_or_ne u a with rfl | hua
      · exact ⟨fun h ↦ h.1, fun _ ↦ ⟨Or.inl rfl, fun h ↦ hnva h.symm⟩⟩
      · rcases eq_or_ne u b with rfl | hub
        · exact ⟨fun h ↦ h.1, fun _ ↦ ⟨Or.inr rfl, hnvb⟩⟩
        · simp [hua, hub]
    rw [hsdiff_eq, Finset.card_pair hadj_G.ne] at hle1
    omega

/-- **Nikiforov's Clique Polynomial Equality Characterization**: on a nonempty finite simple graph
$G$ with $\omega = \omega(G)$, equality
$\mu(G)^\omega = \sum_{s=2}^\omega (s - 1) k_s(G) \mu(G)^{\omega - s}$ holds if and only if
`(G.induce G.support).IsCompleteMultipartite` (i.e. the non-isolated vertices induce a complete
$\omega$-partite graph when $\omega \ge 2$, or $G$ is edgeless when $\omega = 1$). -/
theorem adjSpectralRadius_pow_cliqueNum_eq_sum_iff [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.adjSpectralRadius ^ G.cliqueNum =
      ∑ s ∈ Finset.Icc 2 G.cliqueNum,
        ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) *
          G.adjSpectralRadius ^ (G.cliqueNum - s)) ↔
      (G.induce G.support).IsCompleteMultipartite :=
  ⟨isCompleteMultipartite_support_of_eq_clique_poly G,
    eq_clique_poly_of_isCompleteMultipartite_support G⟩

/-! ### 3. Bollobás–Nikiforov Spectral Lower Bound on Clique Counts -/

private lemma normalized_clique_poly_telescope_eq {r : ℕ} (hr : 2 ≤ r) (μBar : ℝ) :
    let α := μBar - 1 + 1 / (r : ℝ)
    let factor (t : ℕ) : ℝ := ((r - t : ℕ) : ℝ) / ((r : ℝ) * t) + α
    ∀ k, 2 ≤ k → k ≤ r →
      μBar ^ (r + 1) -
          ∑ s ∈ Finset.Icc 2 r,
            (((s - 1 : ℕ) : ℝ) / (s : ℝ)) * μBar ^ (r + 1 - s) *
              (∏ t ∈ Finset.Icc 1 (s - 1), factor t) =
        μBar ^ (r + 1 - k) * (∏ t ∈ Finset.Icc 1 k, factor t) -
          ∑ s ∈ Finset.Icc (k + 1) r,
            (((s - 1 : ℕ) : ℝ) / (s : ℝ)) * μBar ^ (r + 1 - s) *
              (∏ t ∈ Finset.Icc 1 (s - 1), factor t) := by
  intro α factor k hk2
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  induction k, hk2 using Nat.le_induction with
  | base =>
    intro h2r
    have hIcc : Finset.Icc 2 r = insert 2 (Finset.Icc 3 r) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [show (2 - 1 : ℕ) = 1 by rfl, Finset.Icc_self, Finset.prod_singleton,
      hIcc2, Finset.prod_pair (by decide)]
    have hpow : μBar ^ (r + 1) = μBar ^ (r + 1 - 2) * μBar ^ 2 := by
      rw [← pow_add, show r + 1 - 2 + 2 = r + 1 by omega]
    have hf1 : factor 1 = μBar := by
      dsimp [factor, α]
      rw [Nat.cast_one, mul_one, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have : (r : ℝ) ≠ 0 := hr_pos.ne'; field_simp; ring
    have hf2 : μBar - 1 / 2 = factor 2 := by
      dsimp [factor, α]
      rw [Nat.cast_sub h2r]
      push_cast
      have : (r : ℝ) ≠ 0 := hr_pos.ne'; field_simp; ring
    rw [hpow, hf1]
    have halg : μBar ^ (r + 1 - 2) * μBar ^ 2 -
        (1 / 2 : ℝ) * μBar ^ (r + 1 - 2) * μBar =
        μBar ^ (r + 1 - 2) * (μBar * (μBar - 1 / 2)) := by ring
    simp only [Nat.cast_one, Nat.cast_ofNat]
    rw [← hf2]
    linarith [halg]
  | succ k hk2 ih =>
    intro hkr
    rw [ih (by omega)]
    have hIcc_s : Finset.Icc (k + 1) r = insert (k + 1) (Finset.Icc (k + 2) r) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc_p : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_s, Finset.sum_insert (by simp), hIcc_p, Finset.prod_insert (by simp),
      show k + 1 - 1 = k by omega]
    have hpow : μBar ^ (r + 1 - k) = μBar ^ (r + 1 - (k + 1)) * μBar := by
      rw [← pow_succ, show r + 1 - (k + 1) + 1 = r + 1 - k by omega]
    have hfk : μBar - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = factor (k + 1) := by
      dsimp [factor, α]
      rw [Nat.cast_sub hkr, Nat.cast_add_one]
      have : (r : ℝ) ≠ 0 := hr_pos.ne'
      have : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [hpow, mul_comm (factor (k + 1)), ← hfk]
    ring

/-- **Bollobás–Nikiforov Spectral Clique Lower Bound**: for every nonempty finite simple graph $G$
of order $n = |V| \ge 1$ and every $r \ge 2$,
$k_{r+1}(G) \ge (\frac{\mu(G)}{n} - 1 + \frac{1}{r}) \frac{r(r - 1)}{r + 1} (\frac{n}{r})^{r+1}$. -/
theorem clique_count_ge_of_adjSpectralRadius [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) :
    (G.adjSpectralRadius / (Fintype.card V : ℝ) - 1 + 1 / (r : ℝ)) *
        (((r : ℝ) * ((r : ℝ) - 1)) / ((r + 1 : ℕ) : ℝ)) *
        ((Fintype.card V : ℝ) / (r : ℝ)) ^ (r + 1) ≤
      (#(G.cliqueFinset (r + 1)) : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  set μBar : ℝ := G.adjSpectralRadius / n
  set α : ℝ := μBar - 1 + 1 / (r : ℝ)
  by_cases hα_le : α ≤ 0
  · refine le_trans ?_ (Nat.cast_nonneg #(G.cliqueFinset (r + 1)))
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hα_le (by positivity)) (by positivity)
  · have hα_pos : 0 < α := not_le.mp hα_le
    -- Wilf's inequality `μ(G) ≤ (1 - 1 / ω) n` forces `r < ω(G)`:
    have hrω : r < G.cliqueNum := by
      have hω1 : 1 ≤ G.cliqueNum := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
      have hwilf := (cliqueFree_cliqueNum_succ G).adjSpectralRadius_le_one_sub_inv_mul_card hω1
      have hdiv_wilf : μBar ≤ 1 - 1 / (G.cliqueNum : ℝ) :=
        (div_le_iff₀ hn_pos).mpr hwilf
      have hlt_inv : 1 / (G.cliqueNum : ℝ) < 1 / (r : ℝ) := by
        have : 1 - 1 / (r : ℝ) < μBar := by dsimp [α] at hα_pos; linarith
        linarith
      have hω_pos : (0 : ℝ) < G.cliqueNum := Nat.cast_pos.mpr hω1
      have hlt_real : (r : ℝ) < G.cliqueNum := (one_div_lt_one_div hω_pos hr_pos).mp hlt_inv
      exact Nat.cast_lt.mp hlt_real
    let factor (t : ℕ) : ℝ := ((r - t : ℕ) : ℝ) / ((r : ℝ) * t) + α
    by_cases hex_s : ∃ s ∈ Finset.Icc 2 r,
        n ^ s * (∏ t ∈ Finset.Icc 1 (s - 1), factor t) ≤
          (s : ℝ) * #(G.cliqueFinset s)
    · rcases hex_s with ⟨s, hs_mem, hs_cond⟩
      rcases Finset.mem_Icc.mp hs_mem with ⟨hs2, hsr⟩
      have hsup := clique_supersat_of_clique_lower G (s := s - 1) (r := r)
        (by omega) (by omega) hrω hα_pos.le
        (by simpa [show s - 1 + 1 = s by omega] using hs_cond)
      refine le_trans ?_ hsup
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith
    · push Not at hex_s
      have hpoly := adjSpectralRadius_pow_succ_le_clique_sum G hr
      have hn_pow_pos : 0 < n ^ (r + 1) := pow_pos hn_pos _
      -- Normalize `hpoly` by `n^{r+1}` and apply the upper bounds from `hex_s`:
      have hdiv_poly :
          μBar ^ (r + 1) -
              ∑ s ∈ Finset.Icc 2 r,
                (((s - 1 : ℕ) : ℝ) / (s : ℝ)) * μBar ^ (r + 1 - s) *
                  (∏ t ∈ Finset.Icc 1 (s - 1), factor t) ≤
            (((r + 1 : ℕ) : ℝ) * #(G.cliqueFinset (r + 1))) / n ^ (r + 1) := by
        have hstep_s :
            ∑ s ∈ Finset.Icc 2 r,
                ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) *
                  G.adjSpectralRadius ^ (r + 1 - s) ≤
              n ^ (r + 1) * ∑ s ∈ Finset.Icc 2 r,
                (((s - 1 : ℕ) : ℝ) / (s : ℝ)) * μBar ^ (r + 1 - s) *
                  (∏ t ∈ Finset.Icc 1 (s - 1), factor t) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun s hs ↦ ?_
          rcases Finset.mem_Icc.mp hs with ⟨hs2, hsr⟩
          have hs_pos : (0 : ℝ) < s := by positivity
          have hks_ub : (#(G.cliqueFinset s) : ℝ) ≤
              (n ^ s / (s : ℝ)) * ∏ t ∈ Finset.Icc 1 (s - 1), factor t := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hs_pos, mul_comm]
            exact (hex_s s hs).le
          have hμ_eq : G.adjSpectralRadius = μBar * n := (div_mul_cancel₀ _ hn_pos.ne').symm
          calc ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) *
                  G.adjSpectralRadius ^ (r + 1 - s)
              ≤ ((s - 1 : ℕ) : ℝ) *
                  ((n ^ s / (s : ℝ)) * ∏ t ∈ Finset.Icc 1 (s - 1), factor t) *
                  (μBar * n) ^ (r + 1 - s) := by
                rw [hμ_eq]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hks_ub (Nat.cast_nonneg _))
                  (pow_nonneg (mul_nonneg G.adjSpectralRadius_nonneg hn_pos.le |> fun _ ↦ by
                    have : 0 ≤ μBar := div_nonneg G.adjSpectralRadius_nonneg hn_pos.le
                    positivity) _)
            _ = n ^ (r + 1) * ((((s - 1 : ℕ) : ℝ) / (s : ℝ)) * μBar ^ (r + 1 - s) *
                  ∏ t ∈ Finset.Icc 1 (s - 1), factor t) := by
                rw [mul_pow]
                have hnpow : n ^ s * n ^ (r + 1 - s) = n ^ (r + 1) := by
                  rw [← pow_add, show s + (r + 1 - s) = r + 1 by omega]
                calc ((s - 1 : ℕ) : ℝ) *
                      ((n ^ s / (s : ℝ)) * ∏ t ∈ Finset.Icc 1 (s - 1), factor t) *
                      (μBar ^ (r + 1 - s) * n ^ (r + 1 - s))
                    = (n ^ s * n ^ (r + 1 - s)) *
                        ((((s - 1 : ℕ) : ℝ) / (s : ℝ)) * μBar ^ (r + 1 - s) *
                          ∏ t ∈ Finset.Icc 1 (s - 1), factor t) := by ring
                  _ = _ := by rw [hnpow]
        rw [le_div_iff₀ hn_pow_pos]
        have hμ_pow : μBar ^ (r + 1) * n ^ (r + 1) = G.adjSpectralRadius ^ (r + 1) := by
          rw [← mul_pow, div_mul_cancel₀ _ hn_pos.ne']
        linarith [sub_mul (μBar ^ (r + 1))
          (∑ s ∈ Finset.Icc 2 r, (((s - 1 : ℕ) : ℝ) / (s : ℝ)) * μBar ^ (r + 1 - s) *
            ∏ t ∈ Finset.Icc 1 (s - 1), factor t) (n ^ (r + 1))]
      have hind_id := normalized_clique_poly_telescope_eq hr μBar
      rw [hind_id r hr le_rfl, show r + 1 - r = 1 by omega, pow_one] at hdiv_poly
      have hemp : Finset.Icc (r + 1) r = ∅ := by simp
      rw [hemp, Finset.sum_empty, sub_zero] at hdiv_poly
      -- Lower bound `μBar * ∏_{t=1}^r factor t ≥ ((r - 1)/r) * α / r^{r-1}`:
      have hμBar_lb : ((r : ℝ) - 1) / (r : ℝ) ≤ μBar := by
        have : μBar = 1 - 1 / (r : ℝ) + α := by dsimp [α]; ring
        have : ((r : ℝ) - 1) / (r : ℝ) = 1 - 1 / (r : ℝ) := by
          have : (r : ℝ) ≠ 0 := hr_pos.ne'; field_simp
        linarith
      have hIcc_r : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hfac_r : factor r = α := by dsimp [factor]; simp
      have hprod_lb : α * (1 / (r : ℝ) ^ (r - 1)) ≤ ∏ t ∈ Finset.Icc 1 r, factor t := by
        rw [hIcc_r, Finset.prod_insert (by simp; omega), hfac_r,
          ← prod_turan_step_zero (by omega : 1 ≤ r)]
        refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
        gcongr with t _
        dsimp [factor]; linarith
      have hcomb_lb :
          (((r : ℝ) - 1) / (r : ℝ)) * (α * (1 / (r : ℝ) ^ (r - 1))) ≤
            μBar * ∏ t ∈ Finset.Icc 1 r, factor t :=
        mul_le_mul hμBar_lb hprod_lb (by positivity)
          (div_nonneg G.adjSpectralRadius_nonneg hn_pos.le)
      have hr1_pos : (0 : ℝ) < (r + 1 : ℕ) := by positivity
      have hid_final :
          ((((r : ℝ) - 1) / (r : ℝ)) * (α * (1 / (r : ℝ) ^ (r - 1)))) *
              (n ^ (r + 1) / ((r + 1 : ℕ) : ℝ)) =
            α * (((r : ℝ) * ((r : ℝ) - 1)) / ((r + 1 : ℕ) : ℝ)) * (n / r) ^ (r + 1) := by
        have hr_pow : (r : ℝ) ^ (r + 1) = (r : ℝ) ^ (r - 1) * (r : ℝ) ^ 2 := by
          rw [← pow_add, show r - 1 + 2 = r + 1 by omega]
        rw [div_pow, hr_pow]
        have : (r : ℝ) ≠ 0 := hr_pos.ne'
        have : (r : ℝ) ^ (r - 1) ≠ 0 := (pow_pos hr_pos _).ne'
        have : (r : ℝ) ^ 2 ≠ 0 := (pow_pos hr_pos _).ne'
        have : ((r + 1 : ℕ) : ℝ) ≠ 0 := hr1_pos.ne'
        field_simp
      rw [← hid_final]
      have hle_k := mul_le_mul_of_nonneg_right (hcomb_lb.trans hdiv_poly)
        (div_nonneg hn_pow_pos.le hr1_pos.le)
      have hrhs_simp :
          (((r + 1 : ℕ) : ℝ) * #(G.cliqueFinset (r + 1)) / n ^ (r + 1)) *
              (n ^ (r + 1) / ((r + 1 : ℕ) : ℝ)) =
            (#(G.cliqueFinset (r + 1)) : ℝ) := by
        have : n ^ (r + 1) ≠ 0 := hn_pow_pos.ne'
        have : ((r + 1 : ℕ) : ℝ) ≠ 0 := hr1_pos.ne'
        field_simp
      rwa [hrhs_simp] at hle_k

private theorem clique_polynomial_witness_octahedron :
    let G := turanGraph 6 3
    Nontrivial (Fin 6) ∧
      (G.induce G.support).IsCompleteMultipartite ∧
      G.adjSpectralRadius ^ G.cliqueNum =
        ∑ s ∈ Finset.Icc 2 G.cliqueNum,
          ((s - 1 : ℕ) : ℝ) * (#(G.cliqueFinset s) : ℝ) *
            G.adjSpectralRadius ^ (G.cliqueNum - s) ∧
      0 < (G.adjSpectralRadius / (Fintype.card (Fin 6) : ℝ) - 1 + 1 / (2 : ℝ)) ∧
      (G.adjSpectralRadius / (Fintype.card (Fin 6) : ℝ) - 1 + 1 / (2 : ℝ)) *
          (((2 : ℝ) * ((2 : ℝ) - 1)) / ((2 + 1 : ℕ) : ℝ)) *
          ((Fintype.card (Fin 6) : ℝ) / (2 : ℝ)) ^ 3 ≤
        (#(G.cliqueFinset 3) : ℝ) := by
  intro G
  have hnt : Nontrivial (Fin 6) := inferInstance
  have hmp_supp : (G.induce G.support).IsCompleteMultipartite := by
    rw [isCompleteMultipartite_iff_forall]
    rintro ⟨u, _⟩ ⟨v, _⟩ ⟨w, _⟩ h1 h2
    simp only [G, comap_adj, Function.Embedding.coe_subtype, turanGraph_adj, not_not] at h1 h2 ⊢
    exact h1.trans h2
  have hdvd : 3 ∣ Fintype.card (Fin 6) := by norm_num
  have hiso : Nonempty (G ≃g turanGraph (Fintype.card (Fin 6)) 3) := by
    rw [Fintype.card_fin]; exact ⟨Iso.refl⟩
  have hμ : G.adjSpectralRadius = 4 := by
    have h := adjSpectralRadius_eq_of_dvd_card_of_iso_turanGraph (G := G) (r := 3)
      (by omega) hdvd hiso
    rw [Fintype.card_fin] at h; linarith
  refine ⟨hnt, hmp_supp,
    (adjSpectralRadius_pow_cliqueNum_eq_sum_iff G).mpr hmp_supp, ?_,
    clique_count_ge_of_adjSpectralRadius G (r := 2) le_rfl⟩
  rw [hμ, Fintype.card_fin]; norm_num

end PolynomialHierarchy

end PaperLib.SimpleGraph
