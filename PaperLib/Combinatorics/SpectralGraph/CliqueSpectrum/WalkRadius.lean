module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum

/-!
# Vertex-Counted Walks and Nikiforov's Walk–Spectral-Radius Inequality

Develops the combinatorial and spectral calculus of $k$-vertex walks on finite simple graphs and
establishes Nikiforov's walk–spectral-radius theorem together with the equivalence cycle between
the $2$-walk spectral bound, Turán's concise edge inequality, and the Motzkin–Straus quadratic
program:

1. **Vertex-counted walks**: `PaperLib.SimpleGraph.vertexWalkCountAt G k u` ($w_k(G, u)$) and
   `PaperLib.SimpleGraph.vertexWalkCount G k` ($w_k(G)$), with exact bridges to vertex sequences
   `Fin k → V` and powers of `G.adjMatrix`, base cases $w_1(G) = |V|$ and $w_2(G) = 2|E(G)|$,
   degree recurrence $w_{k+1}(G) = \sum_u d_G(u) w_k(G, u)$, upper bound $w_l(G, u) \le w_{l-1}(G)$
   for $l \ge 2$, and bilinear decompositions for $w_{2k-1}(G)$ and $w_{2k}(G)$.
2. **Stationary Perron log-concavity & walk–spectral-radius bound**: for any constant $\gamma \ge 0$
   bounding $x^{\mathsf{T}} A(G) x \le \gamma (\sum_v x_v)^2$ on $\mathbb{R}_{\ge 0}^V$, every
   $s \ge 1$ satisfies $\mu(G)^s \le \gamma w_s(G)$. Specializing to $K_{r+1}$-free graphs yields
   $\mu(G)^s \le \frac{r - 1}{r} w_s(G)$ and $\mu(G)^s \le \frac{\omega - 1}{\omega} w_s(G)$.
3. **Three-way extremal equivalence cycle**: parameterized implications showing how the $2$-walk
   spectral bound implies the concise edge bound, how the concise edge bound on induced cliques
   implies the Motzkin–Straus quadratic bound, and how the Motzkin–Straus bound implies the
   $s$-walk spectral bound for all $s \ge 1$.

## Main definitions

* `PaperLib.SimpleGraph.vertexWalkCountAt`: number $w_k(G, u)$ of $k$-vertex walks starting at $u$.
* `PaperLib.SimpleGraph.vertexWalkCount`: total number $w_k(G) = \sum_{u \in V} w_k(G, u)$ of
  $k$-vertex walks in $G$.

## Main results

* `PaperLib.SimpleGraph.vertexWalkCount_eq_card_seqs`,
  `PaperLib.SimpleGraph.vertexWalkCountAt_eq_sum_adjMatrix_pow`,
  `PaperLib.SimpleGraph.vertexWalkCount_one`, `PaperLib.SimpleGraph.vertexWalkCount_two`,
  `PaperLib.SimpleGraph.vertexWalkCount_succ_eq_sum_degree_mul`,
  `PaperLib.SimpleGraph.vertexWalkCountAt_le_vertexWalkCount`,
  `PaperLib.SimpleGraph.vertexWalkCount_odd_eq_sum_sq`,
  `PaperLib.SimpleGraph.vertexWalkCount_even_eq_quadForm`.
* `PaperLib.SimpleGraph.adjSpectralRadius_pow_le_vertexWalkCount_of_quad_bound`,
  `PaperLib.SimpleGraph.CliqueFree.adjSpectralRadius_pow_le_vertexWalkCount`,
  `PaperLib.SimpleGraph.cliqueFree_cliqueNum_succ`,
  `PaperLib.SimpleGraph.adjSpectralRadius_pow_le_cliqueNum_vertexWalkCount`.
* `PaperLib.SimpleGraph.card_edgeFinset_le_of_adjSpectralRadius_sq_le`,
  `PaperLib.SimpleGraph.dotProduct_adjMatrix_mulVec_le_of_clique_edges_le`.

## References

* Béla Bollobás and Vladimir Nikiforov, *Cliques and the spectral radius*,
  Journal of Combinatorial Theory Series B (2007). DOI: 10.1016/j.jctb.2006.12.002.
* Vladimir Nikiforov, *Walks and the spectral radius of graphs*,
  Linear Algebra and its Applications (2006). DOI: 10.1016/j.laa.2006.02.003.
* Herbert S. Wilf, *Spectral bounds for the clique and independence numbers of graphs*,
  Journal of Combinatorial Theory Series B (1986). DOI: 10.1016/0095-8956(86)90069-9.
* Theodore S. Motzkin and Ernst G. Straus, *Maxima for Graphs and a New Proof of a Theorem of
  Turán*, Canadian Journal of Mathematics (1965). DOI: 10.4153/cjm-1965-053-6.
* Dragoš M. Cvetković, Michael Doob, and Horst Sachs, *Spectra of graphs*, 1980.
-/

public section

open Finset _root_.SimpleGraph
open scoped BigOperators Matrix

namespace PaperLib.SimpleGraph

/-! ### 1. Vertex-Counted Walks and Adjacency-Power Identities -/

section VertexWalks

variable {V : Type*} [Fintype V]

/-- Number of $k$-vertex walks $(v_0, \dots, v_{k-1})$ in $G$ starting at $v_0 = u$ (with
convention `0` when $k = 0$). -/
@[expose] def vertexWalkCountAt (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → V → ℕ
  | 0, _ => 0
  | 1, _ => 1
  | k + 2, u => ∑ v ∈ G.neighborFinset u, vertexWalkCountAt G (k + 1) v

/-- Total number of $k$-vertex walks $(v_0, \dots, v_{k-1})$ in $G$ (with convention `0` when
$k = 0$). -/
@[expose] def vertexWalkCount (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  ∑ u : V, vertexWalkCountAt G k u

/-- Definitional unfolding of `PaperLib.SimpleGraph.vertexWalkCount`. -/
theorem vertexWalkCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    vertexWalkCount G k = ∑ u : V, vertexWalkCountAt G k u :=
  rfl

@[simp]
theorem vertexWalkCountAt_zero (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    vertexWalkCountAt G 0 u = 0 :=
  rfl

@[simp]
theorem vertexWalkCount_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    vertexWalkCount G 0 = 0 := by
  simp [vertexWalkCount_def]

@[simp]
theorem vertexWalkCountAt_one (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    vertexWalkCountAt G 1 u = 1 :=
  rfl

/-- Every finite simple graph has $w_1(G) = |V|$ walks on $1$ vertex. -/
@[simp]
theorem vertexWalkCount_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    vertexWalkCount G 1 = Fintype.card V := by
  simp [vertexWalkCount_def]

/-- Step recurrence $w_{k+1}(G, u) = \sum_{v \in N_G(u)} w_k(G, v)$ for $k \ge 1$. -/
theorem vertexWalkCountAt_succ (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (u : V) :
    vertexWalkCountAt G (k + 1) u = ∑ v ∈ G.neighborFinset u, vertexWalkCountAt G k v := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rfl

/-- At $k = 2$, $w_2(G, u) = d_G(u)$ for every vertex $u \in V$. -/
@[simp]
theorem vertexWalkCountAt_two (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    vertexWalkCountAt G 2 u = G.degree u := by
  simp only [vertexWalkCountAt_succ G le_rfl u, vertexWalkCountAt_one, Finset.sum_const,
    smul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]

/-- Every finite simple graph has $w_2(G) = 2 |E(G)|$ walks on $2$ vertices. -/
theorem vertexWalkCount_two (G : SimpleGraph V) [DecidableRel G.Adj] :
    vertexWalkCount G 2 = 2 * #G.edgeFinset := by
  simp only [vertexWalkCount_def, vertexWalkCountAt_two, G.sum_degrees_eq_twice_card_edges]

/-- Real adjacency-matrix action on vertex walk counts: for $k \ge 1$, the vector
$u \mapsto w_{k+1}(G, u)$ equals $A(G) \cdot (v \mapsto w_k(G, v))$. -/
theorem adjMatrix_mulVec_vertexWalkCountAt (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) :
    G.adjMatrix ℝ *ᵥ (fun v ↦ (vertexWalkCountAt G k v : ℝ)) =
      fun u ↦ (vertexWalkCountAt G (k + 1) u : ℝ) := by
  classical
  ext u
  rw [vertexWalkCountAt_succ G hk u, Nat.cast_sum, Matrix.mulVec, dotProduct]
  simp only [_root_.SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v
  simp [_root_.SimpleGraph.mem_neighborFinset]

/-- Degree-weighted walk sum identity: for $k \ge 1$,
$w_{k+1}(G) = \sum_{u \in V} d_G(u) w_k(G, u)$. -/
theorem vertexWalkCount_succ_eq_sum_degree_mul (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) :
    vertexWalkCount G (k + 1) = ∑ u : V, G.degree u * vertexWalkCountAt G k u := by
  classical
  simp_rw [vertexWalkCount_def, vertexWalkCountAt_succ G hk, ← G.card_neighborFinset_eq_degree,
    Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
  have h1 : (∑ u : V, ∑ v ∈ G.neighborFinset u, vertexWalkCountAt G k v) =
      ∑ u : V, ∑ v : V, if G.Adj u v then vertexWalkCountAt G k v else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp [_root_.SimpleGraph.mem_neighborFinset]
  have h2 : (∑ u : V, ∑ _v ∈ G.neighborFinset u, vertexWalkCountAt G k u) =
      ∑ v : V, ∑ u : V, if G.Adj v u then vertexWalkCountAt G k u else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp [_root_.SimpleGraph.mem_neighborFinset, G.adj_comm]
  rw [h1, h2]

/-- Single-vertex walk bound: for $l \ge 2$ and every $u \in V$, $w_l(G, u) \le w_{l-1}(G)$. -/
theorem vertexWalkCountAt_le_vertexWalkCount (G : SimpleGraph V) [DecidableRel G.Adj] {l : ℕ}
    (hl : 2 ≤ l) (u : V) :
    vertexWalkCountAt G l u ≤ vertexWalkCount G (l - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
  rw [vertexWalkCountAt_succ G (Nat.succ_le_succ (Nat.zero_le k)) u,
    show k + 2 - 1 = k + 1 by omega, vertexWalkCount_def]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Bridge to powers of the adjacency matrix: for $k \ge 1$ and $u \in V$,
$w_k(G, u) = \sum_{v \in V} ((A(G))^{k-1})_{u, v}$. -/
theorem vertexWalkCountAt_eq_sum_adjMatrix_pow [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (u : V) :
    vertexWalkCountAt G k u = ∑ v : V, ((G.adjMatrix ℕ) ^ (k - 1)) u v := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  simp only [Nat.add_sub_cancel]
  induction m generalizing u with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [vertexWalkCountAt_succ G (Nat.succ_le_succ (Nat.zero_le m)) u]
    simp_rw [ih, pow_succ', Matrix.mul_apply]
    calc ∑ v ∈ G.neighborFinset u, ∑ w : V, ((G.adjMatrix ℕ) ^ m) v w
        = ∑ v : V, ∑ w : V, G.adjMatrix ℕ u v * ((G.adjMatrix ℕ) ^ m) v w := by
            rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))]
            · refine Finset.sum_congr rfl fun v hv ↦ ?_
              have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
              simp [_root_.SimpleGraph.adjMatrix_apply, hadj]
            · intro v _ hv
              have hnadj : ¬ G.Adj u v := fun h ↦ hv ((G.mem_neighborFinset u v).mpr h)
              simp [_root_.SimpleGraph.adjMatrix_apply, hnadj]
      _ = ∑ w : V, ∑ v : V, G.adjMatrix ℕ u v * ((G.adjMatrix ℕ) ^ m) v w := Finset.sum_comm

/-- Combinatorial sequence characterization: for $k \ge 1$,
`PaperLib.SimpleGraph.vertexWalkCount G k` equals the cardinality of
$\{w : \mathrm{Fin}\,k \to V \mid \forall i : \mathrm{Fin}\,(k - 1),\;
G.\mathrm{Adj}\,(w\,\langle i, \dots \rangle)\,(w\,\langle i + 1, \dots \rangle)\}$. -/
theorem vertexWalkCount_eq_card_seqs (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    vertexWalkCount G k =
      #(Finset.univ.filter fun w : Fin k → V ↦
        ∀ i : Fin (k - 1), G.Adj (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hAt : ∀ d : ℕ, ∀ u : V,
      vertexWalkCountAt G (d + 1) u =
        #(Finset.univ.filter fun w : Fin (d + 1) → V ↦
          w 0 = u ∧ ∀ i : Fin d, G.Adj (w i.castSucc) (w i.succ)) := by
    intro d
    induction d with
    | zero =>
      intro u
      rw [vertexWalkCountAt_one]
      have hcard : #(Finset.univ.filter fun w : Fin 1 → V ↦ w 0 = u ∧
          ∀ i : Fin 0, G.Adj (w i.castSucc) (w i.succ)) = #({fun _ : Fin 1 ↦ u} : Finset _) := by
        congr 1; ext w; simp [funext_iff]
      rw [hcard, Finset.card_singleton]
    | succ d ih =>
      intro u
      rw [vertexWalkCountAt_succ G (Nat.succ_le_succ (Nat.zero_le d)) u]
      simp_rw [ih]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ Fin.cons u p.2) ?_ ?_ ?_
      · rintro ⟨v, w⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hv, hw⟩
        rcases (Finset.mem_filter.mp hw).2 with ⟨hw0, hwadj⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun i ↦ ?_⟩
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · dsimp at hv hw0
          change G.Adj u (w 0)
          rw [hw0]
          exact (G.mem_neighborFinset u v).mp hv
        · simpa [Fin.cons_succ] using hwadj j
      · rintro ⟨v₁, w₁⟩ hp₁ ⟨v₂, w₂⟩ hp₂ heq
        rcases Finset.mem_sigma.mp hp₁ with ⟨_, hw₁⟩
        rcases Finset.mem_sigma.mp hp₂ with ⟨_, hw₂⟩
        have hw10 : w₁ 0 = v₁ := (Finset.mem_filter.mp hw₁).2.1
        have hw20 : w₂ 0 = v₂ := (Finset.mem_filter.mp hw₂).2.1
        have htail : w₁ = w₂ := by
          ext j; simpa [Fin.cons_succ] using congrFun heq j.succ
        have hv12 : v₁ = v₂ := by rw [← hw10, ← hw20, htail]
        subst hv12 htail; rfl
      · intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨hw0, hwadj⟩
        refine ⟨⟨w 1, Fin.tail w⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
        · have h01 : G.Adj (w 0) (w 1) := hwadj 0
          rw [hw0] at h01
          exact (G.mem_neighborFinset u (w 1)).mpr h01
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun j ↦ hwadj j.succ⟩
        · ext i; refine Fin.cases ?_ (fun j ↦ rfl) i; exact hw0.symm
  rw [vertexWalkCount_def]
  simp_rw [hAt m]
  rw [← Finset.card_biUnion]
  · congr 1
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun ⟨_, _, hw⟩ ↦ hw, fun hw ↦ ⟨w 0, rfl, hw⟩⟩
  · intro u₁ _ u₂ _ hne
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
    rw [← (Finset.mem_filter.mp hw₁).2.1, ← (Finset.mem_filter.mp hw₂).2.1]

private lemma adjMatrix_iterate_vertexWalkCountAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (fun x ↦ G.adjMatrix ℝ *ᵥ x)^[m] (fun v ↦ (vertexWalkCountAt G k v : ℝ)) =
      fun u ↦ (vertexWalkCountAt G (k + m) u : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih,
      adjMatrix_mulVec_vertexWalkCountAt G (by omega : 1 ≤ k + m)]
    simp [Nat.add_assoc]

private lemma adjMatrix_iterate_dotProduct_comm (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (x y : V → ℝ) :
    x ⬝ᵥ (fun z ↦ G.adjMatrix ℝ *ᵥ z)^[d] y =
      ((fun z ↦ G.adjMatrix ℝ *ᵥ z)^[d] x) ⬝ᵥ y := by
  have hsym : (G.adjMatrix ℝ).IsSymm := G.isSymm_adjMatrix (α := ℝ)
  induction d generalizing x y with
  | zero => rfl
  | succ d ih =>
    calc x ⬝ᵥ (fun z ↦ G.adjMatrix ℝ *ᵥ z)^[d + 1] y
        = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ (fun z ↦ G.adjMatrix ℝ *ᵥ z)^[d] y) := by
            rw [Function.iterate_succ_apply']
      _ = (G.adjMatrix ℝ *ᵥ x) ⬝ᵥ (fun z ↦ G.adjMatrix ℝ *ᵥ z)^[d] y := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq]
      _ = ((fun z ↦ G.adjMatrix ℝ *ᵥ z)^[d + 1] x) ⬝ᵥ y := by
            rw [ih, Function.iterate_succ_apply]

/-- Odd walk decomposition: for $k \ge 1$, $w_{2k-1}(G) = \sum_{u \in V} w_k(G, u)^2$. -/
theorem vertexWalkCount_odd_eq_sum_sq (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) :
    (vertexWalkCount G (2 * k - 1) : ℝ) = ∑ u : V, (vertexWalkCountAt G k u : ℝ) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let oneVec : V → ℝ := fun _ ↦ 1
  have h1 : (vertexWalkCount G (2 * (m + 1) - 1) : ℝ) =
      oneVec ⬝ᵥ (fun z ↦ G.adjMatrix ℝ *ᵥ z)^[2 * m] oneVec := by
    have hidx : 2 * (m + 1) - 1 = 1 + 2 * m := by omega
    rw [hidx, vertexWalkCount_def, Nat.cast_sum]
    have hit := adjMatrix_iterate_vertexWalkCountAt G (2 * m) le_rfl
    simp only [vertexWalkCountAt_one, Nat.cast_one] at hit
    change (∑ u : V, (vertexWalkCountAt G (1 + 2 * m) u : ℝ)) = _
    rw [← hit, dotProduct]
    simp [oneVec]
  have hsplit : (fun z ↦ G.adjMatrix ℝ *ᵥ z)^[2 * m] oneVec =
      (fun z ↦ G.adjMatrix ℝ *ᵥ z)^[m] ((fun z ↦ G.adjMatrix ℝ *ᵥ z)^[m] oneVec) := by
    rw [← Function.iterate_add_apply, two_mul]
  rw [h1, hsplit, adjMatrix_iterate_dotProduct_comm G m oneVec]
  have hitm := adjMatrix_iterate_vertexWalkCountAt G m le_rfl
  simp only [vertexWalkCountAt_one, Nat.cast_one] at hitm
  change ((fun z ↦ G.adjMatrix ℝ *ᵥ z)^[m] oneVec) ⬝ᵥ
    ((fun z ↦ G.adjMatrix ℝ *ᵥ z)^[m] oneVec) = _
  rw [hitm, show 1 + m = m + 1 by omega, dotProduct]
  simp [sq]

/-- Even walk bilinear decomposition: for $k \ge 1$,
$w_{2k}(G) = w_k(G, \cdot)^{\mathsf{T}} A(G) w_k(G, \cdot)$. -/
theorem vertexWalkCount_even_eq_quadForm (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) :
    (vertexWalkCount G (2 * k) : ℝ) =
      (fun u ↦ (vertexWalkCountAt G k u : ℝ)) ⬝ᵥ
        (G.adjMatrix ℝ *ᵥ fun v ↦ (vertexWalkCountAt G k v : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let oneVec : V → ℝ := fun _ ↦ 1
  have hitm := adjMatrix_iterate_vertexWalkCountAt G m le_rfl
  simp only [vertexWalkCountAt_one, Nat.cast_one, show 1 + m = m + 1 by omega] at hitm
  have hit2m := adjMatrix_iterate_vertexWalkCountAt G (2 * m + 1) le_rfl
  simp only [vertexWalkCountAt_one, Nat.cast_one, show 1 + (2 * m + 1) = 2 * (m + 1) by omega]
    at hit2m
  calc (vertexWalkCount G (2 * (m + 1)) : ℝ)
      = oneVec ⬝ᵥ (fun u ↦ (vertexWalkCountAt G (2 * (m + 1)) u : ℝ)) := by
          simp [vertexWalkCount_def, dotProduct, oneVec]
    _ = oneVec ⬝ᵥ (fun z ↦ G.adjMatrix ℝ *ᵥ z)^[2 * m + 1] oneVec := by rw [hit2m]
    _ = oneVec ⬝ᵥ (fun z ↦ G.adjMatrix ℝ *ᵥ z)^[m]
          (G.adjMatrix ℝ *ᵥ (fun z ↦ G.adjMatrix ℝ *ᵥ z)^[m] oneVec) := by
          rw [show 2 * m + 1 = m + (1 + m) by omega, Function.iterate_add_apply,
            Function.iterate_add_apply, Function.iterate_one]
    _ = ((fun z ↦ G.adjMatrix ℝ *ᵥ z)^[m] oneVec) ⬝ᵥ
          (G.adjMatrix ℝ *ᵥ (fun z ↦ G.adjMatrix ℝ *ᵥ z)^[m] oneVec) :=
          adjMatrix_iterate_dotProduct_comm G m _ _
    _ = _ := by rw [hitm]

end VertexWalks

/-! ### 2. Stationary Perron Log-Concavity and Nikiforov's Walk–Spectral-Radius Theorem -/

section WalkSpectralBound

private lemma weighted_log_sum_le {ι : Type*} (s : Finset ι) {p z : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hpsum : ∑ i ∈ s, p i = 1) (hz : ∀ i ∈ s, 0 < z i) :
    ∑ i ∈ s, p i * Real.log (z i) ≤ Real.log (∑ i ∈ s, p i * z i) := by
  have hZ_pos : 0 < ∑ i ∈ s, p i * z i := by
    by_contra hle
    have h0 : ∑ i ∈ s, p i * z i = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hp i hi) (hz i hi).le)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      fun i hi ↦ mul_nonneg (hp i hi) (hz i hi).le).mp h0
    have hp0 : ∀ i ∈ s, p i = 0 := fun i hi ↦
      (mul_eq_zero.mp (hall i hi)).resolve_right (hz i hi).ne'
    linarith [Finset.sum_eq_zero hp0]
  set Z := ∑ i ∈ s, p i * z i
  have hpt : ∀ i ∈ s, p i * Real.log (z i) ≤ p i * Real.log Z + p i * (z i / Z - 1) := by
    intro i hi
    have hlog : Real.log (z i / Z) ≤ z i / Z - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (hz i hi) hZ_pos)
    rw [Real.log_div (hz i hi).ne' hZ_pos.ne'] at hlog
    linarith [mul_le_mul_of_nonneg_left hlog (hp i hi)]
  calc ∑ i ∈ s, p i * Real.log (z i)
      ≤ ∑ i ∈ s, (p i * Real.log Z + p i * (z i / Z - 1)) := Finset.sum_le_sum hpt
    _ = (∑ i ∈ s, p i) * Real.log Z + (∑ i ∈ s, p i * z i) / Z - ∑ i ∈ s, p i := by
        have hlin : ∀ i, p i * Real.log Z + p i * (z i / Z - 1) =
            p i * Real.log Z + p i * z i / Z - p i := fun _ ↦ by ring
        simp_rw [hlin]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    _ = Real.log Z := by rw [hpsum, one_mul, div_self hZ_pos.ne', add_sub_cancel_right]

private lemma exp_weighted_sum_le {ι : Type*} (s : Finset ι) {q y : ι → ℝ}
    (hq : ∀ i ∈ s, 0 ≤ q i) (hqsum : ∑ i ∈ s, q i = 1) :
    Real.exp (∑ i ∈ s, q i * y i) ≤ ∑ i ∈ s, q i * Real.exp (y i) := by
  set Y := ∑ i ∈ s, q i * y i
  have hpt : ∀ i ∈ s, q i * Real.exp Y * (1 + y i - Y) ≤ q i * Real.exp (y i) := by
    intro i hi
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y i - Y))
      (mul_nonneg (hq i hi) (Real.exp_pos Y).le)
    have hrhs : q i * Real.exp Y * Real.exp (y i - Y) = q i * Real.exp (y i) := by
      rw [mul_assoc, ← Real.exp_add, add_sub_cancel]
    linarith
  have hsum_lhs : ∑ i ∈ s, q i * Real.exp Y * (1 + y i - Y) = Real.exp Y := by
    have h1 : ∀ i, q i * Real.exp Y * (1 + y i - Y) =
        Real.exp Y * (q i * (1 - Y) + q i * y i) := fun _ ↦ by ring
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hqsum]
    change Real.exp Y * (1 * (1 - Y) + Y) = Real.exp Y
    ring
  exact hsum_lhs ▸ Finset.sum_le_sum hpt

private lemma eig_neighbor_sum_on_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ} {x : V → ℝ}
    (hx_nn : ∀ u, 0 ≤ x u) (hx_eig : G.adjMatrix ℝ *ᵥ x = μ • x) (u : V) :
    let U := Finset.univ.filter fun w : V ↦ 0 < x w
    ∑ v ∈ G.neighborFinset u ∩ U, x v = μ * x u := by
  intro U
  have hx_zero : ∀ w, w ∉ U → x w = 0 := fun w hw ↦
    le_antisymm (not_lt.mp fun h ↦ hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)) (hx_nn w)
  have hrow := congrFun hx_eig u
  simp only [Matrix.mulVec, dotProduct, _root_.SimpleGraph.adjMatrix_apply, Pi.smul_apply,
    smul_eq_mul, ite_mul, one_mul, zero_mul] at hrow
  rw [← hrow, ← Finset.sum_filter]
  refine Finset.sum_subset ?_ ?_
  · intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hvn, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (G.mem_neighborFinset u v).mp hvn⟩
  · intro v hv hnot
    have hadj : G.Adj u v := (Finset.mem_filter.mp hv).2
    exact hx_zero v fun hvU ↦
      hnot (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hadj, hvU⟩)

private lemma stationary_walk_log_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ} (hμ : 0 < μ)
    {x : V → ℝ} (hx_nn : ∀ u, 0 ≤ x u) (hx_unit : x ⬝ᵥ x = 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = μ • x) (k : ℕ) (hk : 1 ≤ k) :
    let U := Finset.univ.filter fun u : V ↦ 0 < x u
    (∀ u ∈ U, 1 ≤ vertexWalkCountAt G k u) ∧
      ((k - 1 : ℕ) : ℝ) * Real.log μ ≤
        ∑ u ∈ U, x u ^ 2 * Real.log (vertexWalkCountAt G k u : ℝ) := by
  classical
  intro U
  have hx_zero : ∀ u, u ∉ U → x u = 0 := fun u hu ↦
    le_antisymm (not_lt.mp fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)) (hx_nn u)
  have hsum_U_sq : ∑ u ∈ U, x u ^ 2 = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ U) fun u _ hu ↦ by simp [hx_zero u hu]]
    simpa [dotProduct, sq] using hx_unit
  have heig_u : ∀ u : V, ∑ v ∈ G.neighborFinset u ∩ U, x v = μ * x u :=
    eig_neighbor_sum_on_pos G hx_nn hx_eig
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => exact ⟨fun _ _ ↦ le_rfl, by simp⟩
  | succ m ih =>
    rcases ih with ⟨hw_pos, hlog_m⟩
    have hw_succ_pos : ∀ u ∈ U, 1 ≤ vertexWalkCountAt G (m + 2) u := by
      intro u hu
      have hu_pos : 0 < x u := (Finset.mem_filter.mp hu).2
      have hsum_pos : 0 < ∑ v ∈ G.neighborFinset u ∩ U, x v := by rw [heig_u u]; positivity
      obtain ⟨v, hv⟩ : (G.neighborFinset u ∩ U).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hsum_pos
      rcases Finset.mem_inter.mp hv with ⟨hvn, hvU⟩
      rw [vertexWalkCountAt_succ G (Nat.succ_le_succ (Nat.zero_le m)) u]
      exact (hw_pos v hvU).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hvn)
    refine ⟨hw_succ_pos, ?_⟩
    have hu_step : ∀ u ∈ U,
        ∑ v ∈ G.neighborFinset u ∩ U,
          (x u * x v / μ) *
            (Real.log μ + Real.log (x u) - Real.log (x v) +
              Real.log (vertexWalkCountAt G (m + 1) v : ℝ)) ≤
          x u ^ 2 * Real.log (vertexWalkCountAt G (m + 2) u : ℝ) := by
      intro u hu
      have hxu : 0 < x u := (Finset.mem_filter.mp hu).2
      let Nu := G.neighborFinset u ∩ U
      let p : V → ℝ := fun v ↦ x v / (μ * x u)
      let z : V → ℝ := fun v ↦ μ * x u / x v * (vertexWalkCountAt G (m + 1) v : ℝ)
      have hp_nn : ∀ v ∈ Nu, 0 ≤ p v := fun v _ ↦ div_nonneg (hx_nn v) (mul_pos hμ hxu).le
      have hp_sum : ∑ v ∈ Nu, p v = 1 := by
        dsimp [p]; rw [← Finset.sum_div, heig_u u, div_self (mul_pos hμ hxu).ne']
      have hz_pos : ∀ v ∈ Nu, 0 < z v := fun v hv ↦ by
        have hxv : 0 < x v := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
        have hwv : (0 : ℝ) < vertexWalkCountAt G (m + 1) v :=
          Nat.cast_pos.mpr (hw_pos v (Finset.mem_inter.mp hv).2)
        dsimp [z]; positivity
      have hjens := weighted_log_sum_le Nu hp_nn hp_sum hz_pos
      have hZ_eq : ∑ v ∈ Nu, p v * z v = ∑ v ∈ Nu, (vertexWalkCountAt G (m + 1) v : ℝ) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hxv : (x v : ℝ) ≠ 0 := ((Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2).ne'
        have hμu : μ * x u ≠ 0 := (mul_pos hμ hxu).ne'
        dsimp [p, z]; field_simp [hμu]
      have hZ_le : ∑ v ∈ Nu, p v * z v ≤ (vertexWalkCountAt G (m + 2) u : ℝ) := by
        rw [hZ_eq, vertexWalkCountAt_succ G (Nat.succ_le_succ (Nat.zero_le m)) u, Nat.cast_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
          fun _ _ _ ↦ Nat.cast_nonneg _
      have hZ_pos : 0 < ∑ v ∈ Nu, p v * z v := by
        refine Finset.sum_pos (fun v hv ↦ mul_pos ?_ (hz_pos v hv)) ?_
        · have hxv : 0 < x v := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
          dsimp [p]; positivity
        · have hs : 0 < ∑ v ∈ Nu, x v := by rw [heig_u u]; positivity
          exact Finset.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hs
      have hmul_u := mul_le_mul_of_nonneg_left
        (hjens.trans (Real.log_le_log hZ_pos hZ_le)) (sq_nonneg (x u))
      rw [Finset.mul_sum] at hmul_u
      refine le_trans ?_ hmul_u
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hxv : 0 < x v := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
      have hwv : (0 : ℝ) < vertexWalkCountAt G (m + 1) v :=
        Nat.cast_pos.mpr (hw_pos v (Finset.mem_inter.mp hv).2)
      have hlog_z : Real.log (z v) = Real.log μ + Real.log (x u) - Real.log (x v) +
          Real.log (vertexWalkCountAt G (m + 1) v : ℝ) := by
        dsimp [z]
        rw [Real.log_mul (div_pos (mul_pos hμ hxu) hxv).ne' hwv.ne',
          Real.log_div (mul_pos hμ hxu).ne' hxv.ne', Real.log_mul hμ.ne' hxu.ne']
      have hcoef : x u ^ 2 * p v = x u * x v / μ := by
        dsimp [p]; have : x u ≠ 0 := hxu.ne'; field_simp
      rw [hlog_z, ← mul_assoc, hcoef]
    have hsum_step := Finset.sum_le_sum hu_step
    have hmarg_left : ∀ f : V → ℝ,
        (∑ u ∈ U, ∑ v ∈ G.neighborFinset u ∩ U, (x u * x v / μ) * f u) =
          ∑ u ∈ U, x u ^ 2 * f u := by
      intro f
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have h1 : ∀ v, (x u * x v / μ) * f u = (x u * f u / μ) * x v := fun _ ↦ by ring
      simp_rw [h1, ← Finset.mul_sum, heig_u u]
      have : μ ≠ 0 := hμ.ne'; field_simp
    have hswap : ∀ g : V → V → ℝ,
        (∑ u ∈ U, ∑ v ∈ G.neighborFinset u ∩ U, g u v) =
          ∑ v ∈ U, ∑ u ∈ G.neighborFinset v ∩ U, g u v := by
      intro g
      have hrw : ∀ u ∈ U, (∑ v ∈ G.neighborFinset u ∩ U, g u v) =
          ∑ v ∈ U, if G.Adj u v then g u v else 0 := fun u _ ↦ by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext v; simp [Finset.mem_inter, _root_.SimpleGraph.mem_neighborFinset, and_comm]
      rw [Finset.sum_congr rfl hrw, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u; simp [Finset.mem_inter, _root_.SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
    have hmarg_right : ∀ f : V → ℝ,
        (∑ u ∈ U, ∑ v ∈ G.neighborFinset u ∩ U, (x u * x v / μ) * f v) =
          ∑ v ∈ U, x v ^ 2 * f v := by
      intro f; rw [hswap]; simpa [mul_comm (x _) (x _)] using hmarg_left f
    have hlhs_eval :
        (∑ u ∈ U, ∑ v ∈ G.neighborFinset u ∩ U,
          (x u * x v / μ) *
            (Real.log μ + Real.log (x u) - Real.log (x v) +
              Real.log (vertexWalkCountAt G (m + 1) v : ℝ))) =
        Real.log μ + ∑ v ∈ U, x v ^ 2 * Real.log (vertexWalkCountAt G (m + 1) v : ℝ) := by
      have hsplit_term : ∀ u v : V,
          (x u * x v / μ) *
            (Real.log μ + Real.log (x u) - Real.log (x v) +
              Real.log (vertexWalkCountAt G (m + 1) v : ℝ)) =
          (x u * x v / μ) * Real.log μ +
            (x u * x v / μ) * Real.log (x u) -
            (x u * x v / μ) * Real.log (x v) +
            (x u * x v / μ) * Real.log (vertexWalkCountAt G (m + 1) v : ℝ) := fun _ _ ↦ by ring
      have hc0 := hmarg_left (fun _ ↦ Real.log μ)
      simp only [hsplit_term, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hc0, hmarg_left (fun u ↦ Real.log (x u)), hmarg_right (fun v ↦ Real.log (x v)),
        hmarg_right (fun v ↦ Real.log (vertexWalkCountAt G (m + 1) v : ℝ)),
        ← Finset.sum_mul, hsum_U_sq, one_mul]
      ring
    rw [hlhs_eval] at hsum_step
    push_cast
    linarith

private lemma even_walk_spectral_step {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {γ : ℝ}
    (hquad : ∀ x : V → ℝ, (∀ v, 0 ≤ x v) →
      x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ γ * (∑ v : V, x v) ^ 2)
    {μ : ℝ} (hμ : 0 < μ) {x : V → ℝ} (hx_nn : ∀ u, 0 ≤ x u) (hx_unit : x ⬝ᵥ x = 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = μ • x) {k : ℕ} (hk : 1 ≤ k) :
    μ ^ (2 * k) ≤ γ * (vertexWalkCount G (2 * k) : ℝ) := by
  classical
  let U := Finset.univ.filter fun u : V ↦ 0 < x u
  obtain ⟨hw_pos, hlog_ge⟩ := stationary_walk_log_ge G hμ hx_nn hx_unit hx_eig k hk
  have hx_zero : ∀ u, u ∉ U → x u = 0 := fun u hu ↦
    le_antisymm (not_lt.mp fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)) (hx_nn u)
  have hsum_U_sq : ∑ u ∈ U, x u ^ 2 = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ U) fun u _ hu ↦ by simp [hx_zero u hu]]
    simpa [dotProduct, sq] using hx_unit
  have heig_u : ∀ u : V, ∑ v ∈ G.neighborFinset u ∩ U, x v = μ * x u :=
    eig_neighbor_sum_on_pos G hx_nn hx_eig
  let E_U := (U ×ˢ U).filter fun p : V × V ↦ G.Adj p.1 p.2
  let q : V × V → ℝ := fun p ↦ x p.1 * x p.2 / μ
  let y : V × V → ℝ := fun p ↦
    (Real.log (vertexWalkCountAt G k p.1 : ℝ) + Real.log (vertexWalkCountAt G k p.2 : ℝ)) / 2
  have hsum_EU : ∀ g : V → V → ℝ,
      (∑ p ∈ E_U, g p.1 p.2) = ∑ u ∈ U, ∑ v ∈ G.neighborFinset u ∩ U, g u v := by
    intro g
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v; simp [Finset.mem_inter, _root_.SimpleGraph.mem_neighborFinset, and_comm]
  have hq_nn : ∀ p ∈ E_U, 0 ≤ q p := fun p _ ↦ by
    dsimp [q]; have := hx_nn p.1; have := hx_nn p.2; positivity
  have hq_sum : ∑ p ∈ E_U, q p = 1 := by
    refine (hsum_EU (fun a b ↦ x a * x b / μ)).trans ?_
    have hr : ∀ u ∈ U, (∑ v ∈ G.neighborFinset u ∩ U, x u * x v / μ) = x u ^ 2 := fun u _ ↦ by
      simp_rw [show ∀ v, x u * x v / μ = (x u / μ) * x v from fun _ ↦ by ring,
        ← Finset.mul_sum, heig_u u]
      have : μ ≠ 0 := hμ.ne'; field_simp
    rw [Finset.sum_congr rfl hr, hsum_U_sq]
  have hjens := exp_weighted_sum_le E_U hq_nn hq_sum (y := y)
  have hqy_sum : ∑ p ∈ E_U, q p * y p =
      ∑ u ∈ U, x u ^ 2 * Real.log (vertexWalkCountAt G k u : ℝ) := by
    have hdir : (∑ u ∈ U, ∑ v ∈ G.neighborFinset u ∩ U,
        (x u * x v / μ) * Real.log (vertexWalkCountAt G k u : ℝ)) =
        ∑ u ∈ U, x u ^ 2 * Real.log (vertexWalkCountAt G k u : ℝ) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hf : ∀ v, (x u * x v / μ) * Real.log (vertexWalkCountAt G k u : ℝ) =
          (x u * Real.log (vertexWalkCountAt G k u : ℝ) / μ) * x v := fun _ ↦ by ring
      simp_rw [hf, ← Finset.mul_sum, heig_u u]
      have : μ ≠ 0 := hμ.ne'; field_simp
    have hswap : (∑ u ∈ U, ∑ v ∈ G.neighborFinset u ∩ U,
        (x u * x v / μ) * Real.log (vertexWalkCountAt G k v : ℝ)) =
        ∑ v ∈ U, x v ^ 2 * Real.log (vertexWalkCountAt G k v : ℝ) := by
      have hrw : ∀ a ∈ U, ∀ h : V → ℝ, (∑ b ∈ G.neighborFinset a ∩ U, h b) =
          ∑ b ∈ U, if G.Adj a b then h b else 0 := fun a _ h ↦ by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext b; simp [Finset.mem_inter, _root_.SimpleGraph.mem_neighborFinset, and_comm]
      have hcomm : (∑ u ∈ U, ∑ v ∈ G.neighborFinset u ∩ U,
          (x u * x v / μ) * Real.log (vertexWalkCountAt G k v : ℝ)) =
          ∑ v ∈ U, ∑ u ∈ G.neighborFinset v ∩ U,
            (x u * x v / μ) * Real.log (vertexWalkCountAt G k v : ℝ) := by
        trans ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then
          (x u * x v / μ) * Real.log (vertexWalkCountAt G k v : ℝ) else 0
        · exact Finset.sum_congr rfl fun u hu ↦ hrw u hu _
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v hv ↦ ?_
          simpa [G.adj_comm] using (hrw v hv _).symm
      rw [hcomm]
      simpa [mul_comm (x _) (x _)] using hdir
    refine (hsum_EU (fun a b ↦ q (a, b) * y (a, b))).trans ?_
    have hhalf : ∀ u v : V, q (u, v) * y (u, v) =
        ((x u * x v / μ) * Real.log (vertexWalkCountAt G k u : ℝ) +
          (x u * x v / μ) * Real.log (vertexWalkCountAt G k v : ℝ)) / 2 :=
      fun _ _ ↦ by dsimp [q, y]; ring
    simp_rw [hhalf, ← Finset.sum_div, Finset.sum_add_distrib, hdir, hswap]
    ring
  rw [hqy_sum] at hjens
  have hexp_lb : μ ^ (k - 1) ≤ Real.exp (∑ u ∈ U, x u ^ 2 *
      Real.log (vertexWalkCountAt G k u : ℝ)) := by
    calc μ ^ (k - 1) = Real.exp (((k - 1 : ℕ) : ℝ) * Real.log μ) := by
          rw [← Real.log_pow, Real.exp_log (pow_pos hμ _)]
      _ ≤ _ := Real.exp_le_exp.mpr hlog_ge
  let E_all := (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2
  have hsum_sqrt : μ ^ k ≤
      ∑ p ∈ E_all, x p.1 * x p.2 *
        Real.sqrt ((vertexWalkCountAt G k p.1 : ℝ) * (vertexWalkCountAt G k p.2 : ℝ)) := by
    have hmul_μ := mul_le_mul_of_nonneg_left (hexp_lb.trans hjens) hμ.le
    have hμk : μ * μ ^ (k - 1) = μ ^ k := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; simp [pow_succ']
    rw [hμk, Finset.mul_sum] at hmul_μ
    refine hmul_μ.trans ?_
    have hsub_E : E_U ⊆ E_all := fun p hp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        (Finset.mem_filter.mp hp).2⟩
    refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_E fun p _ _ ↦
        mul_nonneg (mul_nonneg (hx_nn p.1) (hx_nn p.2)) (Real.sqrt_nonneg _))
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hp1, hp2⟩
    have hw1 : (0 : ℝ) < vertexWalkCountAt G k p.1 := Nat.cast_pos.mpr (hw_pos p.1 hp1)
    have hw2 : (0 : ℝ) < vertexWalkCountAt G k p.2 := Nat.cast_pos.mpr (hw_pos p.2 hp2)
    have hexp_eq : Real.exp (y p) =
        Real.sqrt ((vertexWalkCountAt G k p.1 : ℝ) * (vertexWalkCountAt G k p.2 : ℝ)) := by
      dsimp [y]
      rw [← Real.log_mul hw1.ne' hw2.ne', Real.sqrt_eq_rpow,
        Real.rpow_def_of_pos (mul_pos hw1 hw2)]
      ring_nf
    have hμq : μ * (q p * Real.exp (y p)) = x p.1 * x p.2 * Real.exp (y p) := by
      dsimp [q]; have : μ ≠ 0 := hμ.ne'; field_simp
    rw [hμq, hexp_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq E_all
    (fun p ↦ x p.1 * x p.2)
    (fun p ↦ Real.sqrt ((vertexWalkCountAt G k p.1 : ℝ) * (vertexWalkCountAt G k p.2 : ℝ)))
  have hsq_sqrt : ∑ p ∈ E_all,
      (Real.sqrt ((vertexWalkCountAt G k p.1 : ℝ) * (vertexWalkCountAt G k p.2 : ℝ))) ^ 2 =
      (vertexWalkCount G (2 * k) : ℝ) := by
    have h1 : ∀ p : V × V,
        (Real.sqrt ((vertexWalkCountAt G k p.1 : ℝ) * (vertexWalkCountAt G k p.2 : ℝ))) ^ 2 =
          (vertexWalkCountAt G k p.1 : ℝ) * (vertexWalkCountAt G k p.2 : ℝ) :=
      fun _ ↦ Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    simp_rw [h1]
    rw [vertexWalkCount_even_eq_quadForm G hk, Finset.sum_filter, Finset.sum_product]
    simp [Matrix.mulVec, dotProduct, _root_.SimpleGraph.adjMatrix_apply, Finset.mul_sum, mul_ite]
  have hsq_x : ∑ p ∈ E_all, (x p.1 * x p.2) ^ 2 ≤ γ := by
    have heq_quad : ∑ p ∈ E_all, (x p.1 * x p.2) ^ 2 =
        (fun u ↦ x u ^ 2) ⬝ᵥ (G.adjMatrix ℝ *ᵥ fun v ↦ x v ^ 2) := by
      rw [Finset.sum_filter, Finset.sum_product]
      simp [Matrix.mulVec, dotProduct, _root_.SimpleGraph.adjMatrix_apply, Finset.mul_sum,
        mul_ite, mul_pow]
    have hsum_sq_one : ∑ v : V, x v ^ 2 = 1 := by simpa [dotProduct, sq] using hx_unit
    rw [heq_quad]
    simpa [hsum_sq_one] using hquad (fun v ↦ x v ^ 2) (fun _ ↦ sq_nonneg _)
  calc μ ^ (2 * k) = (μ ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
    _ ≤ (∑ p ∈ E_all, x p.1 * x p.2 *
          Real.sqrt ((vertexWalkCountAt G k p.1 : ℝ) * (vertexWalkCountAt G k p.2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsum_sqrt 2
    _ ≤ (∑ p ∈ E_all, (x p.1 * x p.2) ^ 2) * (vertexWalkCount G (2 * k) : ℝ) := by
        rwa [hsq_sqrt] at hcs
    _ ≤ γ * (vertexWalkCount G (2 * k) : ℝ) :=
        mul_le_mul_of_nonneg_right hsq_x (Nat.cast_nonneg _)

/-- **Parameterized Walk–Spectral-Radius Bound**: if $\gamma \ge 0$ and every entrywise
nonnegative vector $x : V \to \mathbb{R}$ satisfies
$x^{\mathsf{T}} A(G) x \le \gamma (\sum_v x_v)^2$, then $\mu(G)^s \le \gamma \, w_s(G)$ for every
$s \ge 1$. -/
theorem adjSpectralRadius_pow_le_vertexWalkCount_of_quad_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {γ : ℝ} (hγ : 0 ≤ γ) {s : ℕ} (hs : 1 ≤ s)
    (hquad : ∀ x : V → ℝ, (∀ v, 0 ≤ x v) →
      x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ γ * (∑ v : V, x v) ^ 2) :
    G.adjSpectralRadius ^ s ≤ γ * (vertexWalkCount G s : ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [G.adjSpectralRadius_isEmpty, zero_pow (by omega : s ≠ 0)]
    exact mul_nonneg hγ (Nat.cast_nonneg _)
  · rcases eq_or_lt_of_le G.adjSpectralRadius_nonneg with hμ0 | hμ_pos
    · rw [← hμ0, zero_pow (by omega : s ≠ 0)]
      exact mul_nonneg hγ (Nat.cast_nonneg _)
    · obtain ⟨x, hx_nn, hx_unit, hx_eig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
      rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul]
        exact even_walk_spectral_step G hquad hμ_pos hx_nn hx_unit hx_eig (by omega : 1 ≤ k)
      · have hiter_eig : ∀ m : ℕ,
            (fun z ↦ G.adjMatrix ℝ *ᵥ z)^[m] x = G.adjSpectralRadius ^ m • x := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Function.iterate_succ_apply', ih, Matrix.mulVec_smul, hx_eig, smul_smul,
              pow_succ, mul_comm]
        let oneVec : V → ℝ := fun _ ↦ 1
        have hitk := adjMatrix_iterate_vertexWalkCountAt G k le_rfl
        simp only [vertexWalkCountAt_one, Nat.cast_one, show 1 + k = k + 1 by omega] at hitk
        have hinner : G.adjSpectralRadius ^ k * (∑ v : V, x v) =
            ∑ v : V, x v * (vertexWalkCountAt G (k + 1) v : ℝ) := by
          calc G.adjSpectralRadius ^ k * (∑ v : V, x v)
              = (G.adjSpectralRadius ^ k • x) ⬝ᵥ oneVec := by
                  simp [dotProduct, oneVec, Finset.mul_sum]
            _ = ((fun z ↦ G.adjMatrix ℝ *ᵥ z)^[k] x) ⬝ᵥ oneVec := by rw [hiter_eig k]
            _ = x ⬝ᵥ ((fun z ↦ G.adjMatrix ℝ *ᵥ z)^[k] oneVec) :=
                  (adjMatrix_iterate_dotProduct_comm G k x oneVec).symm
            _ = ∑ v : V, x v * (vertexWalkCountAt G (k + 1) v : ℝ) := by rw [hitk]; rfl
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x
          (fun v ↦ (vertexWalkCountAt G (k + 1) v : ℝ))
        have hunit_sum : ∑ v : V, x v ^ 2 = 1 := by simpa [dotProduct, sq] using hx_unit
        have hodd_walk : ∑ v : V, (vertexWalkCountAt G (k + 1) v : ℝ) ^ 2 =
            (vertexWalkCount G (2 * k + 1) : ℝ) := by
          simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using
            (vertexWalkCount_odd_eq_sum_sq G (Nat.succ_le_succ (Nat.zero_le k))).symm
        rw [← hinner, hunit_sum, one_mul, hodd_walk, mul_pow, ← pow_mul, mul_comm k 2] at hcs
        have hms : G.adjSpectralRadius ≤ γ * (∑ v : V, x v) ^ 2 := by
          have h1 : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.adjSpectralRadius := by
            rw [hx_eig, dotProduct_smul, smul_eq_mul, hx_unit, mul_one]
          exact h1 ▸ hquad x hx_nn
        calc G.adjSpectralRadius ^ (2 * k + 1)
            = G.adjSpectralRadius ^ (2 * k) * G.adjSpectralRadius := pow_succ _ _
          _ ≤ G.adjSpectralRadius ^ (2 * k) * (γ * (∑ v : V, x v) ^ 2) :=
              mul_le_mul_of_nonneg_left hms (pow_nonneg hμ_pos.le _)
          _ = γ * (G.adjSpectralRadius ^ (2 * k) * (∑ v : V, x v) ^ 2) := by ring
          _ ≤ γ * (vertexWalkCount G (2 * k + 1) : ℝ) :=
              mul_le_mul_of_nonneg_left hcs hγ

private lemma twice_card_edgeFinset_induce_of_isClique {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hSne : S.Nonempty)
    (hcl : G.IsClique (S : Set V)) :
    2 * (#(G.induce (S : Set V)).edgeFinset : ℝ) = (#S : ℝ) * ((#S : ℝ) - 1) := by
  classical
  have hcard_ind : Fintype.card (S : Set V) = #S := Fintype.card_coe S
  have hdeg_ind : ∀ u : (S : Set V), (G.induce (S : Set V)).degree u = #S - 1 := by
    intro u
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (G.induce (S : Set V)).neighborFinset u = Finset.univ.erase u := by
      ext w
      simp only [_root_.SimpleGraph.mem_neighborFinset, comap_adj, Function.Embedding.coe_subtype,
        Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ Subtype.coe_ne_coe.mp (G.ne_of_adj h).symm,
        fun hne ↦ hcl u.2 w.2 (Subtype.coe_ne_coe.mpr hne.symm)⟩
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard_ind]
  have hsum := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
  simp only [hdeg_ind, Finset.sum_const, Finset.card_univ, hcard_ind, smul_eq_mul] at hsum
  obtain ⟨m, hm⟩ : ∃ m, #S = m + 1 := ⟨#S - 1, by have := hSne.card_pos; omega⟩
  have hcast : ((2 * #(G.induce (S : Set V)).edgeFinset : ℕ) : ℝ) =
      ((#S * (#S - 1) : ℕ) : ℝ) := congrArg Nat.cast hsum.symm
  rw [hm] at hcast ⊢
  push_cast at hcast ⊢
  linarith

private lemma dotProduct_adjMatrix_le_on_clique {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {γ : ℝ}
    (hclique_edge : ∀ S : Finset V, S.Nonempty → G.IsClique (S : Set V) →
      (#(G.induce (S : Set V)).edgeFinset : ℝ) ≤ (γ / 2) * (#S : ℝ) ^ 2)
    {y : V → ℝ} (hysum : ∑ v : V, y v = 1)
    {S : Finset V} (hy0 : ∀ v, v ∉ S → y v = 0) (hSne : S.Nonempty)
    (hcl : G.IsClique (S : Set V)) :
    y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ γ := by
  classical
  have hsumS : ∑ v ∈ S, y v = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ hy0 v hv, hysum]
  have hedge_S := twice_card_edgeFinset_induce_of_isClique G hSne hcl
  have hle_edge := hclique_edge S hSne hcl
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hSne.card_pos
  have hγ_lb : 1 - 1 / (#S : ℝ) ≤ γ := by
    have h1 : (#S : ℝ) * ((#S : ℝ) - 1) ≤ γ * (#S : ℝ) ^ 2 := by linarith
    have h2 : (#S : ℝ) - 1 ≤ γ * (#S : ℝ) :=
      le_of_mul_le_mul_left (by linarith [h1] : (#S : ℝ) * ((#S : ℝ) - 1) ≤ (#S : ℝ) * (γ * #S))
        hS_pos
    have hdiv : ((#S : ℝ) - 1) / (#S : ℝ) ≤ γ := (div_le_iff₀ hS_pos).mpr h2
    have heq : 1 - 1 / (#S : ℝ) = ((#S : ℝ) - 1) / (#S : ℝ) := by
      have : (#S : ℝ) ≠ 0 := hS_pos.ne'; field_simp
    linarith
  have hquad_cl : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = 1 - ∑ v ∈ S, y v ^ 2 := by
    have hfull : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) =
        ∑ u ∈ S, ∑ v ∈ S, if u ≠ v then y u * y v else 0 := by
      simp only [dotProduct, Matrix.mulVec, _root_.SimpleGraph.adjMatrix_apply, Finset.mul_sum,
        ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          by_cases huv : u = v
          · subst huv; simp
          · simp [huv, hcl hu hv huv]
        · intro v _ hv; simp [hy0 v hv]
      · intro u _ hu; simp [hy0 u hu]
    have hsq1 : (∑ u ∈ S, y u) ^ 2 =
        (∑ u ∈ S, y u ^ 2) + ∑ u ∈ S, ∑ v ∈ S, if u ≠ v then y u * y v else 0 := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [← Finset.add_sum_erase _ _ hu]
      congr 1
      · ring
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext v; simp [Finset.mem_erase, eq_comm, and_comm]
    rw [hsumS, one_pow] at hsq1
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) y
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsumS] at hcs
  have hinvS : 1 / (#S : ℝ) ≤ ∑ v ∈ S, y v ^ 2 := (div_le_iff₀ hS_pos).mpr (by linarith)
  linarith

/-- **Equivalence Cycle Step (Concise Clique-Edge Bound $\implies$ Motzkin–Straus)**: if every
nonempty clique $S \subseteq V$ of $G$ satisfies $|E(G[S])| \le \frac{\gamma}{2} |S|^2$, then
$x^{\mathsf{T}} A(G) x \le \gamma (\sum_v x_v)^2$ for every entrywise nonnegative vector
$x : V \to \mathbb{R}$. -/
theorem dotProduct_adjMatrix_mulVec_le_of_clique_edges_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {γ : ℝ}
    (hclique_edge : ∀ S : Finset V, S.Nonempty → G.IsClique (S : Set V) →
      (#(G.induce (S : Set V)).edgeFinset : ℝ) ≤ (γ / 2) * (#S : ℝ) ^ 2)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ γ * (∑ v : V, x v) ^ 2 := by
  classical
  have hsimplex : ∀ k : ℕ, ∀ y : V → ℝ, (∀ v, 0 ≤ y v) → ∑ v : V, y v = 1 →
      #(Finset.univ.filter fun v ↦ 0 < y v) = k →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ γ := by
    intro k
    induction k using Nat.strong_induction_on with | _ k ih => ?_
    intro y hy hysum hcard
    let S := Finset.univ.filter fun v ↦ 0 < y v
    have hy0 : ∀ v, v ∉ S → y v = 0 := fun v hv ↦
      le_antisymm (not_lt.mp fun hp ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩)) (hy v)
    have hsumS : ∑ v ∈ S, y v = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ hy0 v hv, hysum]
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hsumS
    by_cases hcl : G.IsClique (S : Set V)
    · exact dotProduct_adjMatrix_le_on_clique G hclique_edge hysum hy0 hSne hcl
    · simp only [IsClique, Set.Pairwise, Finset.mem_coe, not_forall] at hcl
      obtain ⟨u₀, hu₀, w₀, hw₀, hne₀, hnadj₀⟩ := hcl
      obtain ⟨u, w, hu, hw, hne, hnadj, hle_Aw⟩ :
          ∃ u w, u ∈ S ∧ w ∈ S ∧ u ≠ w ∧ ¬ G.Adj u w ∧
            (G.adjMatrix ℝ *ᵥ y) w ≤ (G.adjMatrix ℝ *ᵥ y) u :=
        (le_total ((G.adjMatrix ℝ *ᵥ y) w₀) ((G.adjMatrix ℝ *ᵥ y) u₀)).elim
          (fun h ↦ ⟨u₀, w₀, hu₀, hw₀, hne₀, hnadj₀, h⟩)
          (fun h ↦ ⟨w₀, u₀, hw₀, hu₀, hne₀.symm, fun ha ↦ hnadj₀ ha.symm, h⟩)
      have hyu : 0 < y u := (Finset.mem_filter.mp hu).2
      have hyw : 0 < y w := (Finset.mem_filter.mp hw).2
      let d : V → ℝ := Pi.single u 1 - Pi.single w 1
      let y' : V → ℝ := y + y w • d
      have hy'_apply : ∀ v, y' v = if v = u then y u + y w else if v = w then 0 else y v := by
        intro v
        by_cases hvu : v = u; · subst hvu; simp [y', d, hne]
        by_cases hvw : v = w; · subst hvw; simp [y', d, hvu]
        simp [y', d, hvu, hvw]
      have hy'_nn : ∀ v, 0 ≤ y' v := fun v ↦ by
        rw [hy'_apply]; split_ifs <;> linarith [hy v]
      have hy'_sum : ∑ v : V, y' v = 1 := by
        have hd0 : ∑ v : V, d v = 0 := by simp [d]
        simp [y', Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
          hd0, hysum]
      have hsupp_eq : (Finset.univ.filter fun v ↦ 0 < y' v) = S.erase w := by
        ext v
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hy'_apply]
        by_cases hvu : v = u
        · subst hvu; simp [hne, hyu, add_pos hyu hyw]
        · by_cases hvw : v = w <;> simp_all
      have hlt_k : #(Finset.univ.filter fun v ↦ 0 < y' v) < k := by
        rw [hsupp_eq, Finset.card_erase_of_mem hw, ← hcard]
        exact Nat.sub_lt (Finset.card_pos.mpr ⟨w, hw⟩) zero_lt_one
      have hsym : (G.adjMatrix ℝ).IsSymm := G.isSymm_adjMatrix (α := ℝ)
      have hd_dot : ∀ z : V → ℝ, d ⬝ᵥ z = z u - z w := fun z ↦ by simp [d, sub_dotProduct]
      have hdd : d ⬝ᵥ (G.adjMatrix ℝ *ᵥ d) = 0 := by
        rw [hd_dot]
        have h1 : (G.adjMatrix ℝ *ᵥ d) u = 0 := by simp [d, hnadj]
        have h2 : (G.adjMatrix ℝ *ᵥ d) w = 0 := by
          have hnwu : ¬ G.Adj w u := fun h ↦ hnadj h.symm
          simp [d, hnwu]
        rw [h1, h2, sub_zero]
      have hquad_inc : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ y' ⬝ᵥ (G.adjMatrix ℝ *ᵥ y') := by
        have hyAd : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ d) =
            (G.adjMatrix ℝ *ᵥ y) u - (G.adjMatrix ℝ *ᵥ y) w := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq, dotProduct_comm,
            hd_dot]
        have hexp : y' ⬝ᵥ (G.adjMatrix ℝ *ᵥ y') =
            y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) +
              2 * y w * ((G.adjMatrix ℝ *ᵥ y) u - (G.adjMatrix ℝ *ᵥ y) w) := by
          simp only [y', add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
            Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
          rw [hd_dot (G.adjMatrix ℝ *ᵥ y), hyAd, hdd]
          ring
        rw [hexp]; nlinarith
      exact hquad_inc.trans (ih _ hlt_k y' hy'_nn hy'_sum rfl)
  let s : ℝ := ∑ v : V, x v
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun v _ ↦ hx v : 0 ≤ s) with hs0 | hs_pos
  · have hx0 : x = 0 := funext fun v ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hx u).mp hs0.symm v (Finset.mem_univ v)
    rw [hx0]; simp
  · have hs_ne : s ≠ 0 := hs_pos.ne'
    let y : V → ℝ := s⁻¹ • x
    have hy_nn : ∀ v, 0 ≤ y v := fun v ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hx v)
    have hy_sum : ∑ v : V, y v = 1 := by
      simp only [y, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hs_ne
    have hle := hsimplex _ y hy_nn hy_sum rfl
    have hscale : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = s ^ 2 * (y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) := by
      have hx_eq : x = s • y := funext fun v ↦ (mul_inv_cancel_left₀ hs_ne (x v)).symm
      conv_lhs => rw [hx_eq]
      simp only [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    rw [hscale]
    nlinarith [sq_nonneg s]

/-- **Nikiforov's Walk–Spectral-Radius Inequality for $K_{r+1}$-Free Graphs**: if $r \ge 1$,
$s \ge 1$, and `G.CliqueFree (r + 1)`, then
$\mu(G)^s \le \frac{r - 1}{r} \, w_s(G)$. -/
theorem CliqueFree.adjSpectralRadius_pow_le_vertexWalkCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hcf : G.CliqueFree (r + 1)) :
    G.adjSpectralRadius ^ s ≤ (((r : ℝ) - 1) / (r : ℝ)) * (vertexWalkCount G s : ℝ) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have hγ_nn : 0 ≤ ((r : ℝ) - 1) / (r : ℝ) := div_nonneg (by linarith) hr_pos.le
  refine adjSpectralRadius_pow_le_vertexWalkCount_of_quad_bound G hγ_nn hs fun x hx ↦
    dotProduct_adjMatrix_mulVec_le_of_clique_edges_le G (fun S hSne hcl ↦ ?_) hx
  have hcard_le : #S ≤ r := by
    by_contra hgt
    obtain ⟨t, htS, hcard⟩ := Finset.exists_subset_card_eq (show r + 1 ≤ #S by omega)
    exact hcf t ⟨hcl.subset (Finset.coe_subset.mpr htS), hcard⟩
  have hedge := twice_card_edgeFinset_induce_of_isClique G hSne hcl
  have hS_le : (#S : ℝ) ≤ r := Nat.cast_le.mpr hcard_le
  have hS_nn : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  have hmul : (#S : ℝ) * ((#S : ℝ) - 1) * (r : ℝ) ≤ ((r : ℝ) - 1) * (#S : ℝ) ^ 2 := by
    nlinarith [hS_nn]
  have hdiv : (#S : ℝ) * ((#S : ℝ) - 1) ≤ (((r : ℝ) - 1) / (r : ℝ)) * (#S : ℝ) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]
    exact hmul
  linarith

/-- Every finite simple graph $G$ is $(G.\mathrm{cliqueNum} + 1)$-clique-free. -/
theorem cliqueFree_cliqueNum_succ {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.CliqueFree (G.cliqueNum + 1) := by
  intro t ht
  have hle : #t ≤ G.cliqueNum := ht.1.card_le_cliqueNum
  have hcard : #t = G.cliqueNum + 1 := ht.2
  omega

/-- **Nikiforov's Walk–Spectral-Radius Inequality in Terms of $\omega(G)$**: for every nonempty
finite simple graph $G$ and $s \ge 1$,
$\mu(G)^s \le \frac{\omega(G) - 1}{\omega(G)} \, w_s(G)$. -/
theorem adjSpectralRadius_pow_le_cliqueNum_vertexWalkCount {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ} (hs : 1 ≤ s) :
    G.adjSpectralRadius ^ s ≤
      (((G.cliqueNum : ℝ) - 1) / (G.cliqueNum : ℝ)) * (vertexWalkCount G s : ℝ) := by
  have hω : 1 ≤ G.cliqueNum := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  exact CliqueFree.adjSpectralRadius_pow_le_vertexWalkCount hω hs (cliqueFree_cliqueNum_succ G)

/-- **Equivalence Cycle Step ($2$-Walk Spectral Bound $\implies$ Concise Edge Bound)**: if
$\gamma \ge 0$ and $\mu(G)^2 \le \gamma \, w_2(G)$ on a nonempty finite simple graph $G$, then
$|E(G)| \le \frac{\gamma}{2} |V|^2$. -/
theorem card_edgeFinset_le_of_adjSpectralRadius_sq_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {γ : ℝ} (hγ : 0 ≤ γ)
    (hwalk2 : G.adjSpectralRadius ^ 2 ≤ γ * (vertexWalkCount G 2 : ℝ)) :
    (#G.edgeFinset : ℝ) ≤ (γ / 2) * (Fintype.card V : ℝ) ^ 2 := by
  have havg := G.avgDegree_le_adjSpectralRadius
  have hsum_deg : (∑ v : V, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hsum_deg] at havg
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : (2 * (#G.edgeFinset : ℝ) / Fintype.card V) ^ 2 ≤ G.adjSpectralRadius ^ 2 :=
    pow_le_pow_left₀ (by positivity) havg 2
  rw [vertexWalkCount_two G, Nat.cast_mul, Nat.cast_ofNat] at hwalk2
  have hcomb := hsq.trans hwalk2
  rcases eq_or_lt_of_le (Nat.cast_nonneg #G.edgeFinset : (0 : ℝ) ≤ #G.edgeFinset) with hm0 | hm_pos
  · rw [← hm0]; positivity
  · have hn2 : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    have hm := mul_le_mul_of_nonneg_right hcomb hn2.le
    have hl : (2 * (#G.edgeFinset : ℝ) / Fintype.card V) ^ 2 * (Fintype.card V : ℝ) ^ 2 =
        4 * (#G.edgeFinset : ℝ) ^ 2 := by
      have : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'; field_simp; ring
    nlinarith

/-- Concrete `[Nontrivial]` sharpness witness for Nikiforov's walk–spectral-radius bound: on the
asymmetric complete bipartite graph $K_{1, 2}$ (`turanGraph 3 2` on `Fin 3`),
$\omega(K_{1, 2}) = 2$, $w_2(K_{1, 2}) = 4$, $w_3(K_{1, 2}) = 6$, $w_4(K_{1, 2}) = 8$, equality
$\mu(K_{1, 2})^{2k} = \frac{1}{2} w_{2k}(K_{1, 2})$ holds at $2k = 2, 4$, and strict inequality
$\mu(K_{1, 2})^3 < \frac{1}{2} w_3(K_{1, 2})$ holds at odd $s = 3$. -/
private theorem vertexWalk_spectral_witness_bipartite :
    Nontrivial (Fin 3) ∧
      (turanGraph 3 2).CliqueFree 3 ∧
      (turanGraph 3 2).adjSpectralRadius ^ 2 =
        (1 / 2 : ℝ) * (vertexWalkCount (turanGraph 3 2) 2 : ℝ) ∧
      (turanGraph 3 2).adjSpectralRadius ^ 4 =
        (1 / 2 : ℝ) * (vertexWalkCount (turanGraph 3 2) 4 : ℝ) ∧
      (turanGraph 3 2).adjSpectralRadius ^ 3 <
        (1 / 2 : ℝ) * (vertexWalkCount (turanGraph 3 2) 3 : ℝ) := by
  let G := turanGraph 3 2
  have hnt : Nontrivial (Fin 3) := inferInstance
  have hcf : G.CliqueFree 3 := by
    intro t ⟨hcl, hcard⟩
    have ht : t = Finset.univ := Finset.eq_univ_of_card t (by simpa using hcard)
    have h02 : G.Adj 0 2 := hcl (by simp [ht]) (by simp [ht]) (by decide)
    exact absurd h02 (by decide)
  let e : G ≃g pathGraph 3 :=
    { Equiv.refl (Fin 3) with
      map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide }
  have hμ_sq : G.adjSpectralRadius ^ 2 = 2 := by
    rw [e.adjSpectralRadius_eq, adjSpectralRadius_pathGraph_three, Real.sq_sqrt (by norm_num)]
  have hw2 : vertexWalkCount G 2 = 4 := by decide
  have hw3 : vertexWalkCount G 3 = 6 := by decide
  have hw4 : vertexWalkCount G 4 = 8 := by decide
  refine ⟨hnt, hcf, ?_, ?_, ?_⟩
  · change G.adjSpectralRadius ^ 2 = (1 / 2 : ℝ) * (vertexWalkCount G 2 : ℝ)
    rw [hμ_sq, hw2]; norm_num
  · change G.adjSpectralRadius ^ 4 = (1 / 2 : ℝ) * (vertexWalkCount G 4 : ℝ)
    calc G.adjSpectralRadius ^ 4 = (G.adjSpectralRadius ^ 2) ^ 2 := by ring
      _ = (1 / 2 : ℝ) * (vertexWalkCount G 4 : ℝ) := by rw [hμ_sq, hw4]; norm_num
  · change G.adjSpectralRadius ^ 3 < (1 / 2 : ℝ) * (vertexWalkCount G 3 : ℝ)
    have hnn : 0 ≤ G.adjSpectralRadius := G.adjSpectralRadius_nonneg
    have hsq6 : (G.adjSpectralRadius ^ 3) ^ 2 < 9 := by
      calc (G.adjSpectralRadius ^ 3) ^ 2 = (G.adjSpectralRadius ^ 2) ^ 3 := by ring
        _ = 8 := by rw [hμ_sq]; norm_num
        _ < 9 := by norm_num
    rw [hw3]
    nlinarith [hsq6, pow_nonneg hnn 3]

end WalkSpectralBound

end PaperLib.SimpleGraph
