module

public import PaperLib.Combinatorics.SimpleGraph.BipartiteAugmentingPath
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality
public import TauCeti.MeasureTheory.OptimalTransport.Finite.TransportMatrix

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Neighborhood Ollivier–Ricci Curvature on Simple Graphs

This module develops closed-neighborhood Ollivier–Ricci curvature on locally finite simple graphs
using finite optimal transport (`TauCeti.TransportMatrix`) and Birkhoff–von Neumann assignment
reduction (`PaperLib.BipartiteMatching.minAssignmentCost`).

## Main definitions

- `PaperLib.SimpleGraph.bipartiteEMD`: earth mover's distance over a finite edge-weighted complete
  bipartite graph via `TauCeti.TransportMatrix`.
- `PaperLib.SimpleGraph.closedNeighborFinset`, `PaperLib.SimpleGraph.closedNeighborUniformPMF`,
  `PaperLib.SimpleGraph.closedNeighborUniformSubPMF`: closed-neighborhood finset `N_G[v]` and its
  uniform probability mass functions.
- `PaperLib.SimpleGraph.closedNeighborEMD`, `PaperLib.SimpleGraph.closedOllivierRicci`,
  `PaperLib.SimpleGraph.edgeClosedOllivierRicci`,
  `PaperLib.SimpleGraph.vertexClosedOllivierRicci`,
  `PaperLib.SimpleGraph.avgClosedOllivierRicci`: closed-neighborhood EMD and edge, vertex, and
  graph-average Ollivier–Ricci curvatures.
- `PaperLib.SimpleGraph.commonNeighborCard`, `PaperLib.SimpleGraph.exclNeighborFinset`,
  `PaperLib.SimpleGraph.closedNeighborTVD`: common-neighbor cardinality, exclusive closed
  neighborhoods, and total variation distance.

## Main results

- `PaperLib.SimpleGraph.exists_transportMatrix_cost_eq_bipartiteEMD`,
  `PaperLib.SimpleGraph.bipartiteEMD_eq_sSup_finiteDualValue`: primal attainment and strong
  Kantorovich duality for finite bipartite earth mover's distance.
- `PaperLib.SimpleGraph.neg_two_le_closedOllivierRicci_of_adj`,
  `PaperLib.SimpleGraph.closedOllivierRicci_le_one_of_adj`,
  `PaperLib.SimpleGraph.vertexClosedOllivierRicci_bounds`,
  `PaperLib.SimpleGraph.avgClosedOllivierRicci_bounds`: global `[-2, 1]` curvature bounds.
- `PaperLib.SimpleGraph.exists_optimal_transportMatrix_closedNeighbor_of_degree_eq`,
  `PaperLib.SimpleGraph.closedNeighborEMD_eq_minAssignmentCost_div`,
  `PaperLib.SimpleGraph.closedOllivierRicci_eq_one_sub_minAssignmentCost_div`:
  equal-degree Birkhoff–von Neumann assignment reduction.
- `PaperLib.SimpleGraph.closedNeighborTVD_of_adj_of_degree_le`,
  `PaperLib.SimpleGraph.closedNeighborTVD_le_closedNeighborEMD`,
  `PaperLib.SimpleGraph.closedNeighborEMD_le_three_mul_closedNeighborTVD`,
  `PaperLib.SimpleGraph.closedOllivierRicci_lower_bound_of_degree_le`,
  `PaperLib.SimpleGraph.closedOllivierRicci_upper_bound_of_degree_le`:
  total variation distance formula, `TVD ≤ EMD ≤ 3 * TVD` sandwich, and degree-overlap bounds.
- `PaperLib.SimpleGraph.closedOllivierRicci_of_no_short_cycle`,
  `PaperLib.SimpleGraph.closedOllivierRicci_of_isAcyclic`:
  exact short-cycle-free curvature formula `-2 + 3 / (deg u + 1) + 3 / (deg v + 1)`.

## References

- Y. Ollivier, *Ricci curvature of Markov chains on metric spaces*, J. Funct. Anal. 256 (2009),
  810–864, doi:10.1016/j.jfa.2008.11.001.
- A. L. Gibbs and F. E. Su, *On choosing and bounding probability metrics*, Int. Stat. Rev.
  70 (2002), 419–435, doi:10.2307/1403865.
- N. Azarhooshang, P. Sengupta, and B. DasGupta, *A review of and some results for Ollivier–Ricci
  network curvature*, Mathematics 8 (2020), 1416, doi:10.3390/math8091416.
-/

public section

open scoped ENNReal BigOperators

namespace PaperLib.SimpleGraph

/-! ### 1. Finite Bipartite Earth Mover's Distance -/

section BipartiteEMD

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Earth mover's distance (minimum linear-programming transport cost) between finite probability
mass functions `μ : PMF ι` and `ν : PMF κ` under edge-weight function `c : ι × κ → ℝ`. -/
noncomputable def bipartiteEMD (c : ι × κ → ℝ) (μ : PMF ι) (ν : PMF κ) : ℝ :=
  sInf {r : ℝ | ∃ A : TauCeti.TransportMatrix μ ν, A.cost c = r}

/-- Every transport matrix `A` upper-bounds `bipartiteEMD c μ ν`. -/
theorem bipartiteEMD_le_cost (c : ι × κ → ℝ) (μ : PMF ι) (ν : PMF κ)
    (A : TauCeti.TransportMatrix μ ν) :
    bipartiteEMD c μ ν ≤ A.cost c := by
  classical
  obtain ⟨Aopt, _, _, hmin, _, _⟩ := TauCeti.exists_cost_eq_finiteDualValue c μ ν
  refine csInf_le ⟨Aopt.cost c, ?_⟩ ⟨A, rfl⟩
  rintro r ⟨B, rfl⟩; exact hmin B

/-- Primal LP attainment: some transport matrix attains `bipartiteEMD c μ ν`. -/
theorem exists_transportMatrix_cost_eq_bipartiteEMD (c : ι × κ → ℝ) (μ : PMF ι) (ν : PMF κ) :
    ∃ A : TauCeti.TransportMatrix μ ν, A.cost c = bipartiteEMD c μ ν := by
  classical
  obtain ⟨Aopt, _, _, hmin, _, _⟩ := TauCeti.exists_cost_eq_finiteDualValue c μ ν
  refine ⟨Aopt, le_antisymm ?_ (bipartiteEMD_le_cost c μ ν Aopt)⟩
  exact le_csInf ⟨Aopt.cost c, Aopt, rfl⟩ (by rintro r ⟨B, rfl⟩; exact hmin B)

/-- Strong Kantorovich duality for finite `bipartiteEMD`: some optimal transport matrix `A` and
feasible dual potentials `(φ, ψ)` attain `bipartiteEMD c μ ν`. -/
theorem exists_optimal_transportMatrix_and_dual_bipartiteEMD (c : ι × κ → ℝ) (μ : PMF ι)
    (ν : PMF κ) :
    ∃ (A : TauCeti.TransportMatrix μ ν) (φ : ι → ℝ) (ψ : κ → ℝ),
      A.cost c = bipartiteEMD c μ ν ∧
      (∀ i j, φ i + ψ j ≤ c (i, j)) ∧
      TauCeti.finiteDualValue μ ν φ ψ = bipartiteEMD c μ ν := by
  classical
  obtain ⟨A, φ, ψ, hmin, hfeas, heq⟩ := TauCeti.exists_cost_eq_finiteDualValue c μ ν
  have hA : A.cost c = bipartiteEMD c μ ν :=
    le_antisymm (le_csInf ⟨A.cost c, A, rfl⟩ (by rintro r ⟨B, rfl⟩; exact hmin B))
      (bipartiteEMD_le_cost c μ ν A)
  exact ⟨A, φ, ψ, hA, hfeas, heq.symm.trans hA⟩

/-- Weak duality: every dual-feasible pair `(φ, ψ)` satisfies
`finiteDualValue μ ν φ ψ ≤ bipartiteEMD c μ ν`. -/
theorem finiteDualValue_le_bipartiteEMD {c : ι × κ → ℝ} {μ : PMF ι} {ν : PMF κ}
    {φ : ι → ℝ} {ψ : κ → ℝ} (hfeas : ∀ i j, φ i + ψ j ≤ c (i, j)) :
    TauCeti.finiteDualValue μ ν φ ψ ≤ bipartiteEMD c μ ν := by
  obtain ⟨A, hA⟩ := exists_transportMatrix_cost_eq_bipartiteEMD c μ ν
  exact hA ▸ A.finiteDualValue_le_cost hfeas

private lemma bipartiteEMD_comm_le {α β : Type*} [Fintype α] [Fintype β]
    (w : α × β → ℝ) (p : PMF α) (q : PMF β) :
    bipartiteEMD (fun r : β × α ↦ w (r.2, r.1)) q p ≤ bipartiteEMD w p q := by
  classical
  obtain ⟨A, hA⟩ := exists_transportMatrix_cost_eq_bipartiteEMD w p q
  let f : β × α → ℝ := fun r ↦ A.toRealFun (r.2, r.1)
  have hf : f ∈ TauCeti.RealPlans q p :=
    ⟨fun r ↦ A.toRealFun_nonneg (r.2, r.1),
     fun j ↦ A.sum_toRealFun_col j, fun i ↦ A.sum_toRealFun_row i⟩
  have hcost : (TauCeti.TransportMatrix.ofRealFun hf).cost (fun r ↦ w (r.2, r.1)) = A.cost w := by
    rw [TauCeti.TransportMatrix.cost_ofRealFun, A.cost_def, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.sum_comm]
  exact hA ▸ hcost ▸ bipartiteEMD_le_cost _ q p (TauCeti.TransportMatrix.ofRealFun hf)

/-- Symmetry of `bipartiteEMD` under swapping the two parts. -/
theorem bipartiteEMD_comm (c : ι × κ → ℝ) (μ : PMF ι) (ν : PMF κ) :
    bipartiteEMD c μ ν = bipartiteEMD (fun q : κ × ι ↦ c (q.2, q.1)) ν μ :=
  le_antisymm (by simpa using bipartiteEMD_comm_le (fun r : κ × ι ↦ c (r.2, r.1)) ν μ)
    (bipartiteEMD_comm_le c μ ν)

/-- Pointwise monotonicity of `bipartiteEMD` in the cost function. -/
theorem bipartiteEMD_mono {c₁ c₂ : ι × κ → ℝ} {μ : PMF ι} {ν : PMF κ}
    (h : ∀ p, c₁ p ≤ c₂ p) : bipartiteEMD c₁ μ ν ≤ bipartiteEMD c₂ μ ν := by
  obtain ⟨A, hA⟩ := exists_transportMatrix_cost_eq_bipartiteEMD c₂ μ ν
  refine (bipartiteEMD_le_cost c₁ μ ν A).trans (hA ▸ ?_)
  rw [A.cost_def, A.cost_def]
  exact Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (h q) (A.toRealFun_nonneg q)

/-- Constant-bound upper estimate on `bipartiteEMD`. -/
theorem bipartiteEMD_le_const {c : ι × κ → ℝ} {μ : PMF ι} {ν : PMF κ} {B : ℝ}
    (hB : ∀ p, c p ≤ B) : bipartiteEMD c μ ν ≤ B := by
  obtain ⟨A, hA⟩ := exists_transportMatrix_cost_eq_bipartiteEMD c μ ν
  rw [← hA, A.cost_def]
  calc ∑ q, c q * A.toRealFun q
      ≤ ∑ q, B * A.toRealFun q :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (hB q) (A.toRealFun_nonneg q)
    _ = B * ∑ q, A.toRealFun q := (Finset.mul_sum _ _ _).symm
    _ = B := by rw [A.sum_toRealFun, mul_one]

/-- Constant lower bound on `bipartiteEMD`. -/
theorem const_le_bipartiteEMD {c : ι × κ → ℝ} {μ : PMF ι} {ν : PMF κ} {B : ℝ}
    (hB : ∀ p, B ≤ c p) : B ≤ bipartiteEMD c μ ν := by
  obtain ⟨A, hA⟩ := exists_transportMatrix_cost_eq_bipartiteEMD c μ ν
  rw [← hA, A.cost_def]
  calc B = B * ∑ q, A.toRealFun q := by rw [A.sum_toRealFun, mul_one]
    _ = ∑ q, B * A.toRealFun q := Finset.mul_sum _ _ _
    _ ≤ ∑ q, c q * A.toRealFun q :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (hB q) (A.toRealFun_nonneg q)

/-- Nonnegativity of `bipartiteEMD` for nonnegative costs. -/
theorem bipartiteEMD_nonneg {c : ι × κ → ℝ} {μ : PMF ι} {ν : PMF κ}
    (hc : ∀ p, 0 ≤ c p) : 0 ≤ bipartiteEMD c μ ν := const_le_bipartiteEMD hc

end BipartiteEMD

/-! ### 2. Closed-Neighborhood Uniform Laws and Curvature Definitions -/

section ClosedNeighborDefs

variable {V : Type*} (G : _root_.SimpleGraph V) [G.LocallyFinite]

/-- Closed neighborhood finset `N_G[v] = {v} ∪ N_G(v)` of a vertex `v` in a locally finite simple
graph `G`, defined classically without requiring `DecidableEq V` on callers. -/
noncomputable def closedNeighborFinset (v : V) : Finset V := by
  classical exact insert v (G.neighborFinset v)

/-- Under `[DecidableEq V]`, `closedNeighborFinset G v` equals `insert v (G.neighborFinset v)`. -/
theorem closedNeighborFinset_eq_insert [DecidableEq V] (v : V) :
    closedNeighborFinset G v = insert v (G.neighborFinset v) := by
  ext w; simp [closedNeighborFinset]

/-- Membership in `closedNeighborFinset G v`. -/
@[simp]
theorem mem_closedNeighborFinset {v w : V} : w ∈ closedNeighborFinset G v ↔ w = v ∨ G.Adj v w := by
  classical simp [closedNeighborFinset]

/-- Every vertex belongs to its own closed neighborhood finset. -/
theorem self_mem_closedNeighborFinset (v : V) : v ∈ closedNeighborFinset G v :=
  (mem_closedNeighborFinset G).2 (Or.inl rfl)

/-- Every neighbor of `v` belongs to `closedNeighborFinset G v`. -/
theorem adj_mem_closedNeighborFinset {v w : V} (h : G.Adj v w) : w ∈ closedNeighborFinset G v :=
  (mem_closedNeighborFinset G).2 (Or.inr h)

/-- The closed neighborhood finset of any vertex is nonempty. -/
theorem closedNeighborFinset_nonempty (v : V) : (closedNeighborFinset G v).Nonempty :=
  ⟨v, self_mem_closedNeighborFinset G v⟩

/-- The closed neighborhood finset `N_G[v]` has cardinality `G.degree v + 1`. -/
@[simp]
theorem card_closedNeighborFinset (v : V) : (closedNeighborFinset G v).card = G.degree v + 1 := by
  classical
  rw [closedNeighborFinset_eq_insert, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree]

/-- Uniform probability mass function on the finite subtype `closedNeighborFinset G v`. -/
noncomputable def closedNeighborUniformSubPMF (v : V) : PMF (closedNeighborFinset G v) :=
  PMF.ofFintype (fun _ ↦ ((G.degree v : ℝ≥0∞) + 1)⁻¹) <| by
    simp [Finset.sum_const, nsmul_eq_mul, card_closedNeighborFinset, Nat.cast_add, Nat.cast_one,
      ENNReal.mul_inv_cancel (show ((G.degree v : ℝ≥0∞) + 1) ≠ 0 by positivity)
        (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)]

@[simp]
theorem closedNeighborUniformSubPMF_apply (v : V) (w : closedNeighborFinset G v) :
    closedNeighborUniformSubPMF G v w = ((G.degree v : ℝ≥0∞) + 1)⁻¹ := by rfl

theorem closedNeighborUniformSubPMF_toReal (v : V) (w : closedNeighborFinset G v) :
    (closedNeighborUniformSubPMF G v w).toReal = ((G.degree v : ℝ) + 1)⁻¹ := by
  rw [closedNeighborUniformSubPMF_apply, ENNReal.toReal_inv,
    ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one]

/-- Uniform closed-neighborhood probability mass function on `V` at vertex `v`. -/
noncomputable def closedNeighborUniformPMF (v : V) : PMF V :=
  (closedNeighborUniformSubPMF G v).map Subtype.val

/-- Evaluation of `closedNeighborUniformPMF G v` at `w ∈ closedNeighborFinset G v`. -/
theorem closedNeighborUniformPMF_apply_of_mem {v w : V} (hw : w ∈ closedNeighborFinset G v) :
    closedNeighborUniformPMF G v w = ((G.degree v : ℝ≥0∞) + 1)⁻¹ := by
  rw [closedNeighborUniformPMF, PMF.map_apply,
    tsum_eq_single (⟨w, hw⟩ : closedNeighborFinset G v) fun ⟨x, _⟩ hne ↦ by
      simp [show w ≠ x from fun h ↦ hne (Subtype.ext h.symm)]]; simp

/-- Evaluation of `closedNeighborUniformPMF G v` at `w ∉ closedNeighborFinset G v`. -/
theorem closedNeighborUniformPMF_apply_of_notMem {v w : V} (hw : w ∉ closedNeighborFinset G v) :
    closedNeighborUniformPMF G v w = 0 := by
  rw [closedNeighborUniformPMF, PMF.map_apply]
  exact tsum_eq_zero_iff.2 fun ⟨x, hx⟩ ↦ by simp [show w ≠ x from fun h ↦ hw (h ▸ hx)]

/-- Earth mover's distance between the closed-neighborhood uniform distributions at `u` and `v`
with shortest-path graph-distance cost. -/
@[expose] noncomputable def closedNeighborEMD (u v : V) : ℝ :=
  bipartiteEMD (fun p : closedNeighborFinset G u × closedNeighborFinset G v ↦
    (G.dist p.1.1 p.2.1 : ℝ)) (closedNeighborUniformSubPMF G u) (closedNeighborUniformSubPMF G v)

/-- Symmetry of `closedNeighborEMD`. -/
theorem closedNeighborEMD_comm (u v : V) : closedNeighborEMD G u v = closedNeighborEMD G v u := by
  rw [closedNeighborEMD, closedNeighborEMD, bipartiteEMD_comm]
  congr 1; ext q; exact_mod_cast _root_.SimpleGraph.dist_comm (G := G)

/-- **Closed-neighborhood Ollivier–Ricci curvature** between `u` and `v`:
`κ̄(u, v) = 1 - EMD(μ̄_u, μ̄_v) / d_G(u, v)`. -/
noncomputable def closedOllivierRicci (u v : V) : ℝ :=
  1 - closedNeighborEMD G u v / (G.dist u v : ℝ)

/-- Symmetry of `closedOllivierRicci`. -/
theorem closedOllivierRicci_comm (u v : V) :
    closedOllivierRicci G u v = closedOllivierRicci G v u := by
  simp only [closedOllivierRicci, closedNeighborEMD_comm, _root_.SimpleGraph.dist_comm]

/-- Edge-level closed-neighborhood Ollivier–Ricci curvature `Sym2 V → ℝ`. -/
noncomputable def edgeClosedOllivierRicci (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨closedOllivierRicci G, closedOllivierRicci_comm G⟩ e

@[simp]
theorem edgeClosedOllivierRicci_mk (u v : V) :
    edgeClosedOllivierRicci G s(u, v) = closedOllivierRicci G u v := by rfl

/-- Across an edge `G.Adj u v`, `closedOllivierRicci G u v = 1 - closedNeighborEMD G u v`. -/
theorem closedOllivierRicci_of_adj {u v : V} (huv : G.Adj u v) :
    closedOllivierRicci G u v = 1 - closedNeighborEMD G u v := by
  rw [closedOllivierRicci, _root_.SimpleGraph.dist_eq_one_iff_adj.2 huv, Nat.cast_one, div_one]

/-- **Vertex closed-neighborhood Ollivier–Ricci curvature**: average of `closedOllivierRicci G v u`
over all neighbors `u ∈ G.neighborFinset v` (`0` if `v` is isolated). -/
noncomputable def vertexClosedOllivierRicci (v : V) : ℝ :=
  (G.degree v : ℝ)⁻¹ * ∑ u ∈ G.neighborFinset v, closedOllivierRicci G v u

/-- The sum of `edgeClosedOllivierRicci` over edges incident to `v` equals the neighbor sum. -/
theorem sum_incidenceFinset_edgeClosedOllivierRicci (v : V) :
    ∑ e ∈ G.incidenceFinset v, edgeClosedOllivierRicci G e =
      ∑ u ∈ G.neighborFinset v, closedOllivierRicci G v u := by
  classical
  refine Finset.sum_bij'
    (fun e he ↦ (G.incidenceSetEquivNeighborSet v ⟨e, G.mem_incidenceFinset.1 he⟩).1)
    (fun u _ ↦ s(v, u)) ?_ ?_ ?_ ?_ ?_
  · intro e he
    exact (G.mem_neighborFinset v _).2
      (G.incidenceSetEquivNeighborSet v ⟨e, G.mem_incidenceFinset.1 he⟩).2
  · intro u hu
    exact G.mem_incidenceFinset.2
      ⟨G.mem_edgeSet.2 ((G.mem_neighborFinset v u).1 hu), Sym2.mem_mk_left v u⟩
  · intro e he
    exact congrArg Subtype.val
      ((G.incidenceSetEquivNeighborSet v).symm_apply_apply ⟨e, G.mem_incidenceFinset.1 he⟩)
  · intro u hu
    exact congrArg Subtype.val
      ((G.incidenceSetEquivNeighborSet v).apply_symm_apply ⟨u, (G.mem_neighborFinset v u).1 hu⟩)
  · intro e he
    have heq : s(v, (G.incidenceSetEquivNeighborSet v ⟨e, G.mem_incidenceFinset.1 he⟩).1) = e :=
      congrArg Subtype.val
        ((G.incidenceSetEquivNeighborSet v).symm_apply_apply ⟨e, G.mem_incidenceFinset.1 he⟩)
    conv_lhs => rw [← heq]
    rw [edgeClosedOllivierRicci_mk]

/-- Incident-edge average reformulation of `vertexClosedOllivierRicci`. -/
theorem vertexClosedOllivierRicci_eq_sum_incidenceFinset (v : V) :
    vertexClosedOllivierRicci G v =
      ((G.incidenceFinset v).card : ℝ)⁻¹ *
        ∑ e ∈ G.incidenceFinset v, edgeClosedOllivierRicci G e := by
  rw [vertexClosedOllivierRicci, G.card_incidenceFinset_eq_degree,
    sum_incidenceFinset_edgeClosedOllivierRicci]

/-- Multiplying `vertexClosedOllivierRicci G v` by `G.degree v` recovers the neighbor sum. -/
theorem degree_mul_vertexClosedOllivierRicci (v : V) :
    (G.degree v : ℝ) * vertexClosedOllivierRicci G v =
      ∑ u ∈ G.neighborFinset v, closedOllivierRicci G v u := by
  by_cases hv : G.degree v = 0
  · have hempty : G.neighborFinset v = ∅ :=
      Finset.card_eq_zero.1 (by rwa [G.card_neighborFinset_eq_degree])
    simp [vertexClosedOllivierRicci, hv, hempty]
  · rw [vertexClosedOllivierRicci, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hv), one_mul]

end ClosedNeighborDefs

section AvgClosedOllivier

variable {V : Type*} (G : _root_.SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- **Graph-average closed-neighborhood Ollivier–Ricci curvature**: average of
`edgeClosedOllivierRicci` over all edges of a finite graph (`0` if edgeless). -/
noncomputable def avgClosedOllivierRicci : ℝ :=
  (G.edgeFinset.card : ℝ)⁻¹ * ∑ e ∈ G.edgeFinset, edgeClosedOllivierRicci G e

/-- Degree-weighted sum of `vertexClosedOllivierRicci` equals twice the edge sum. -/
theorem sum_degree_mul_vertexClosedOllivierRicci :
    ∑ v : V, (G.degree v : ℝ) * vertexClosedOllivierRicci G v =
      2 * ∑ e ∈ G.edgeFinset, edgeClosedOllivierRicci G e := by
  classical
  simp_rw [degree_mul_vertexClosedOllivierRicci]
  have hdart1 : (∑ d : G.Dart, edgeClosedOllivierRicci G d.edge) =
      ∑ v : V, ∑ u ∈ G.neighborFinset v, closedOllivierRicci G v u := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (Finset.univ : Finset V))
      (g := fun d : G.Dart ↦ d.fst) (f := fun d : G.Dart ↦ edgeClosedOllivierRicci G d.edge)
      (fun _ _ ↦ Finset.mem_univ _)
    rw [← hfib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [G.dart_fst_fiber v, Finset.sum_image (fun _ _ _ _ h ↦ G.dartOfNeighborSet_injective v h)]
    refine Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ (G.mem_neighborFinset v u.1).2 u.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, (G.mem_neighborFinset v u).1 hu⟩, Finset.mem_univ _, rfl⟩)
      fun u _ ↦ by simp [_root_.SimpleGraph.dartOfNeighborSet, _root_.SimpleGraph.Dart.edge]
  have hdart2 : (∑ d : G.Dart, edgeClosedOllivierRicci G d.edge) =
      2 * ∑ e ∈ G.edgeFinset, edgeClosedOllivierRicci G e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := _root_.SimpleGraph.Dart.edge) (t := G.edgeFinset)
      (fun d _ ↦ G.mem_edgeFinset.2 d.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.sum_congr rfl (fun d hd ↦ by rw [(Finset.mem_filter.1 hd).2]),
      Finset.sum_const, G.dart_edge_fiber_card e (G.mem_edgeFinset.1 he), nsmul_eq_mul,
      Nat.cast_ofNat]
  linarith

/-- On a finite graph with at least one edge, `avgClosedOllivierRicci` equals the degree-weighted
average of `vertexClosedOllivierRicci`. -/
theorem avgClosedOllivierRicci_eq_sum_degree_mul (hne : G.edgeFinset.Nonempty) :
    avgClosedOllivierRicci G =
      (∑ v : V, (G.degree v : ℝ) * vertexClosedOllivierRicci G v) /
        (∑ v : V, (G.degree v : ℝ)) := by
  have hpos : 0 < G.edgeFinset.card := Finset.card_pos.2 hne
  have hdeg_sum : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [avgClosedOllivierRicci, sum_degree_mul_vertexClosedOllivierRicci, hdeg_sum]
  have hneR : (G.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
  field_simp [hneR]

end AvgClosedOllivier

/-! ### 3. Closed-Ball Distance Bounds and Global Curvature Bounds -/

section ClosedBallBounds

variable {V : Type*} (G : _root_.SimpleGraph V) [G.LocallyFinite]

/-- Across an edge `G.Adj u v`, every `x ∈ N_G[u]` and `y ∈ N_G[v]` are reachable in `G`. -/
theorem reachable_of_mem_closedNeighborFinset {u v x y : V} (huv : G.Adj u v)
    (hx : x ∈ closedNeighborFinset G u) (hy : y ∈ closedNeighborFinset G v) :
    G.Reachable x y := by
  have hxu : G.Reachable x u := by
    rcases (mem_closedNeighborFinset G).1 hx with rfl | hux
    · exact _root_.SimpleGraph.Reachable.refl _
    · exact hux.symm.reachable
  have hvy : G.Reachable v y := by
    rcases (mem_closedNeighborFinset G).1 hy with rfl | hvy
    · exact _root_.SimpleGraph.Reachable.refl _
    · exact hvy.reachable
  exact hxu.trans (huv.reachable.trans hvy)

/-- Across an edge `G.Adj u v`, every `x ∈ N_G[u]` and `y ∈ N_G[v]` satisfy `G.dist x y ≤ 3`. -/
theorem dist_le_three_of_mem_closedNeighborFinset {u v x y : V} (huv : G.Adj u v)
    (hx : x ∈ closedNeighborFinset G u) (hy : y ∈ closedNeighborFinset G v) :
    G.dist x y ≤ 3 := by
  rcases (mem_closedNeighborFinset G).1 hx with rfl | hux <;>
    rcases (mem_closedNeighborFinset G).1 hy with rfl | hvy
  · exact (G.dist_le (_root_.SimpleGraph.Walk.cons huv .nil)).trans (by simp)
  · exact (G.dist_le (.cons huv (.cons hvy .nil))).trans (by simp)
  · exact (G.dist_le (.cons hux.symm (.cons huv .nil))).trans (by simp)
  · exact (G.dist_le (.cons hux.symm (.cons huv (.cons hvy .nil)))).trans (by simp)

/-- Across an edge `G.Adj u v`, distinct `x ∈ N_G[u]` and `y ∈ N_G[v]` have `1 ≤ G.dist x y`. -/
theorem one_le_dist_of_mem_closedNeighborFinset_of_ne {u v x y : V} (huv : G.Adj u v)
    (hx : x ∈ closedNeighborFinset G u) (hy : y ∈ closedNeighborFinset G v) (hne : x ≠ y) :
    1 ≤ G.dist x y :=
  (reachable_of_mem_closedNeighborFinset G huv hx hy).pos_dist_of_ne hne

/-- Across an edge `G.Adj u v`, `0 ≤ closedNeighborEMD G u v ≤ 3`. -/
theorem closedNeighborEMD_bounds {u v : V} (huv : G.Adj u v) :
    0 ≤ closedNeighborEMD G u v ∧ closedNeighborEMD G u v ≤ 3 :=
  ⟨bipartiteEMD_nonneg (fun _ ↦ Nat.cast_nonneg _),
   bipartiteEMD_le_const fun p ↦ by
     exact_mod_cast dist_le_three_of_mem_closedNeighborFinset G huv p.1.2 p.2.2⟩

/-- Every edge has closed-neighborhood Ollivier–Ricci curvature at least `-2`. -/
theorem neg_two_le_closedOllivierRicci_of_adj {u v : V} (huv : G.Adj u v) :
    -2 ≤ closedOllivierRicci G u v := by
  rw [closedOllivierRicci_of_adj G huv]; linarith [(closedNeighborEMD_bounds G huv).2]

/-- Every edge has closed-neighborhood Ollivier–Ricci curvature at most `1`. -/
theorem closedOllivierRicci_le_one_of_adj {u v : V} (huv : G.Adj u v) :
    closedOllivierRicci G u v ≤ 1 := by
  rw [closedOllivierRicci_of_adj G huv]; linarith [(closedNeighborEMD_bounds G huv).1]

private lemma avg_bounds_of_forall {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ S, -2 ≤ f i ∧ f i ≤ 1) :
    -2 ≤ (S.card : ℝ)⁻¹ * ∑ i ∈ S, f i ∧ (S.card : ℝ)⁻¹ * ∑ i ∈ S, f i ≤ 1 := by
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  have hlo : -2 * (S.card : ℝ) ≤ ∑ i ∈ S, f i :=
    (by rw [Finset.sum_const, nsmul_eq_mul]; ring :
      -2 * (S.card : ℝ) = ∑ _i ∈ S, (-2 : ℝ)).trans_le (Finset.sum_le_sum fun i hi ↦ (hf i hi).1)
  have hhi : ∑ i ∈ S, f i ≤ (S.card : ℝ) :=
    (Finset.sum_le_sum fun i hi ↦ (hf i hi).2).trans_eq (by simp)
  constructor
  · have h := mul_le_mul_of_nonneg_left hlo (inv_nonneg.2 hpos.le)
    have hmul : (S.card : ℝ)⁻¹ * (-2 * (S.card : ℝ)) = -2 := by field_simp [hpos.ne']
    linarith
  · have h := mul_le_mul_of_nonneg_left hhi (inv_nonneg.2 hpos.le)
    rwa [inv_mul_cancel₀ hpos.ne'] at h

/-- Every vertex of positive degree has `vertexClosedOllivierRicci` in `[-2, 1]`. -/
theorem vertexClosedOllivierRicci_bounds {v : V} (hv : 0 < G.degree v) :
    -2 ≤ vertexClosedOllivierRicci G v ∧ vertexClosedOllivierRicci G v ≤ 1 := by
  rw [vertexClosedOllivierRicci, ← G.card_neighborFinset_eq_degree]
  exact avg_bounds_of_forall (G.neighborFinset v)
    (Finset.card_pos.1 (by rwa [G.card_neighborFinset_eq_degree])) _ fun u hu ↦
    ⟨neg_two_le_closedOllivierRicci_of_adj G ((G.mem_neighborFinset v u).1 hu),
     closedOllivierRicci_le_one_of_adj G ((G.mem_neighborFinset v u).1 hu)⟩

omit [G.LocallyFinite] in
/-- Every finite graph with at least one edge has `avgClosedOllivierRicci` in `[-2, 1]`. -/
theorem avgClosedOllivierRicci_bounds [Fintype V] [DecidableRel G.Adj]
    (hne : G.edgeFinset.Nonempty) :
    -2 ≤ avgClosedOllivierRicci G ∧ avgClosedOllivierRicci G ≤ 1 := by
  rw [avgClosedOllivierRicci]
  exact avg_bounds_of_forall G.edgeFinset hne _ fun e he ↦ by
    rcases Sym2.mk_surjective e with ⟨⟨u, v⟩, rfl⟩
    have huv : G.Adj u v := G.mem_edgeFinset.1 he
    change -2 ≤ edgeClosedOllivierRicci G s(u, v) ∧ edgeClosedOllivierRicci G s(u, v) ≤ 1
    rw [edgeClosedOllivierRicci_mk]
    exact ⟨neg_two_le_closedOllivierRicci_of_adj G huv, closedOllivierRicci_le_one_of_adj G huv⟩

end ClosedBallBounds

/-! ### 4. Equal-Degree Birkhoff–von Neumann Assignment Reduction -/

section EqualDegreeAssignment

variable {V : Type*} (G : _root_.SimpleGraph V) [G.LocallyFinite]

/-- Number of common open neighbors `|N_G(u) ∩ N_G(v)|` of `u` and `v`. -/
noncomputable def commonNeighborCard (u v : V) : ℕ := by
  classical exact (G.neighborFinset u ∩ G.neighborFinset v).card

@[simp]
theorem commonNeighborCard_eq_card_inter [DecidableEq V] (u v : V) :
    commonNeighborCard G u v = (G.neighborFinset u ∩ G.neighborFinset v).card := by
  classical
  unfold commonNeighborCard; congr 1; ext w; simp

/-- Symmetry of `commonNeighborCard`. -/
theorem commonNeighborCard_comm (u v : V) :
    commonNeighborCard G u v = commonNeighborCard G v u := by
  classical
  rw [commonNeighborCard_eq_card_inter, commonNeighborCard_eq_card_inter, Finset.inter_comm]

/-- `commonNeighborCard G u v = 0` iff `u` and `v` share no common neighbor. -/
theorem commonNeighborCard_eq_zero_iff (u v : V) :
    commonNeighborCard G u v = 0 ↔ ∀ w, ¬ (G.Adj u w ∧ G.Adj v w) := by
  classical
  rw [commonNeighborCard_eq_card_inter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp

/-- Exclusive closed neighborhood finset `N_G[u] \ N_G[v]`. -/
noncomputable def exclNeighborFinset (u v : V) : Finset V := by
  classical exact closedNeighborFinset G u \ closedNeighborFinset G v

/-- Under `[DecidableEq V]`, `exclNeighborFinset G u v` equals `N_G[u] \ N_G[v]`. -/
theorem exclNeighborFinset_eq_sdiff [DecidableEq V] (u v : V) :
    exclNeighborFinset G u v = closedNeighborFinset G u \ closedNeighborFinset G v := by
  ext w; simp [exclNeighborFinset]

@[simp]
theorem mem_exclNeighborFinset {u v w : V} :
    w ∈ exclNeighborFinset G u v ↔ (w = u ∨ G.Adj u w) ∧ w ≠ v ∧ ¬ G.Adj v w := by
  classical simp [exclNeighborFinset, not_or]

/-- Across an edge `G.Adj u v`, `w ∈ exclNeighborFinset G u v` iff
`G.Adj u w ∧ ¬ G.Adj v w ∧ w ≠ v`. -/
theorem mem_exclNeighborFinset_of_adj {u v w : V} (huv : G.Adj u v) :
    w ∈ exclNeighborFinset G u v ↔ G.Adj u w ∧ ¬ G.Adj v w ∧ w ≠ v := by
  rw [mem_exclNeighborFinset]
  refine ⟨fun ⟨hu, hnv, hnadj⟩ ↦ ⟨hu.resolve_left fun hwu ↦ hnadj (hwu ▸ huv.symm), hnadj, hnv⟩,
    fun ⟨huw, hnadj, hnv⟩ ↦ ⟨Or.inr huw, hnv, hnadj⟩⟩

/-- Across `G.Adj u v`, `|N_G[u] ∩ N_G[v]| = |N_G(u) ∩ N_G(v)| + 2`. -/
theorem card_closedNeighborFinset_inter_of_adj [DecidableEq V] {u v : V} (huv : G.Adj u v) :
    (closedNeighborFinset G u ∩ closedNeighborFinset G v).card =
      (G.neighborFinset u ∩ G.neighborFinset v).card + 2 := by
  have heq : closedNeighborFinset G u ∩ closedNeighborFinset G v =
      insert u (insert v (G.neighborFinset u ∩ G.neighborFinset v)) := by
    ext w; simp only [Finset.mem_inter, mem_closedNeighborFinset, Finset.mem_insert,
      G.mem_neighborFinset]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ Or.inl h) fun huw ↦
        h2.elim (fun h ↦ Or.inr (Or.inl h)) fun hvw ↦ Or.inr (Or.inr ⟨huw, hvw⟩),
      fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, Or.inr (h ▸ huv.symm)⟩) fun h ↦
        h.elim (fun h ↦ ⟨Or.inr (h ▸ huv), Or.inl h⟩) fun ⟨huw, hvw⟩ ↦ ⟨Or.inr huw, Or.inr hvw⟩⟩
  have hnu : u ∉ insert v (G.neighborFinset u ∩ G.neighborFinset v) := by simp [huv.ne]
  have hnv : v ∉ G.neighborFinset u ∩ G.neighborFinset v := by simp
  rw [heq, Finset.card_insert_of_notMem hnu, Finset.card_insert_of_notMem hnv]

/-- Across `G.Adj u v`, `|exclNeighborFinset G u v| + commonNeighborCard G u v + 1 = G.degree u`. -/
theorem card_exclNeighborFinset_add_commonNeighborCard_of_adj {u v : V} (huv : G.Adj u v) :
    (exclNeighborFinset G u v).card + commonNeighborCard G u v + 1 = G.degree u := by
  classical
  have hsdiff := Finset.card_sdiff_add_card_inter
    (closedNeighborFinset G u) (closedNeighborFinset G v)
  rw [← exclNeighborFinset_eq_sdiff, card_closedNeighborFinset_inter_of_adj G huv,
    ← commonNeighborCard_eq_card_inter, card_closedNeighborFinset] at hsdiff
  omega

/-- Across `G.Adj u v`, `|exclNeighborFinset G u v| = G.degree u - 1 - commonNeighborCard G u v`. -/
theorem card_exclNeighborFinset_of_adj {u v : V} (huv : G.Adj u v) :
    (exclNeighborFinset G u v).card = G.degree u - 1 - commonNeighborCard G u v := by
  have := card_exclNeighborFinset_add_commonNeighborCard_of_adj G huv; omega

/-- When `G.Adj u v` and `G.degree u = G.degree v`, `exclNeighborFinset G u v` and
`exclNeighborFinset G v u` have equal cardinality and admit a bijection. -/
theorem nonempty_equiv_exclNeighborFinset_of_degree_eq {u v : V} (huv : G.Adj u v)
    (hdeg : G.degree u = G.degree v) :
    Nonempty (exclNeighborFinset G u v ≃ exclNeighborFinset G v u) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_coe, Fintype.card_coe, card_exclNeighborFinset_of_adj G huv,
    card_exclNeighborFinset_of_adj G huv.symm, hdeg, commonNeighborCard_comm]

private lemma mem_excl_of_notMem {u v x : V} (hxL : x ∈ closedNeighborFinset G u)
    (hxR : x ∉ closedNeighborFinset G v) : x ∈ exclNeighborFinset G u v := by
  classical rw [exclNeighborFinset_eq_sdiff]; exact Finset.mem_sdiff.2 ⟨hxL, hxR⟩

private lemma mem_left_of_mem_excl {u v x : V} (hx : x ∈ exclNeighborFinset G u v) :
    x ∈ closedNeighborFinset G u := by
  classical rw [exclNeighborFinset_eq_sdiff] at hx; exact (Finset.mem_sdiff.1 hx).1

private lemma notMem_right_of_mem_excl {u v x : V} (hx : x ∈ exclNeighborFinset G u v) :
    x ∉ closedNeighborFinset G v := by
  classical rw [exclNeighborFinset_eq_sdiff] at hx; exact (Finset.mem_sdiff.1 hx).2

private noncomputable def closedNeighborEquivOfExcl {u v : V}
    (σ : exclNeighborFinset G u v ≃ exclNeighborFinset G v u) :
    closedNeighborFinset G u ≃ closedNeighborFinset G v := by
  classical
  refine
    { toFun x := if hxR : x.1 ∈ closedNeighborFinset G v then ⟨x.1, hxR⟩
        else ⟨(σ ⟨x.1, mem_excl_of_notMem G x.2 hxR⟩).1,
          mem_left_of_mem_excl G (σ ⟨x.1, mem_excl_of_notMem G x.2 hxR⟩).2⟩
      invFun y := if hyL : y.1 ∈ closedNeighborFinset G u then ⟨y.1, hyL⟩
        else ⟨(σ.symm ⟨y.1, mem_excl_of_notMem G y.2 hyL⟩).1,
          mem_left_of_mem_excl G (σ.symm ⟨y.1, mem_excl_of_notMem G y.2 hyL⟩).2⟩
      left_inv x := by
        dsimp only; by_cases hxR : x.1 ∈ closedNeighborFinset G v
        · simp only [hxR, ↓reduceDIte, x.2]
        · have h1 := notMem_right_of_mem_excl G (σ ⟨x.1, mem_excl_of_notMem G x.2 hxR⟩).2
          simp only [hxR, ↓reduceDIte, h1]; exact Subtype.ext (by simp)
      right_inv y := by
        dsimp only; by_cases hyL : y.1 ∈ closedNeighborFinset G u
        · simp only [hyL, ↓reduceDIte, y.2]
        · have h1 := notMem_right_of_mem_excl G (σ.symm ⟨y.1, mem_excl_of_notMem G y.2 hyL⟩).2
          simp only [hyL, ↓reduceDIte, h1]; exact Subtype.ext (by simp) }

private lemma closedNeighborEquivOfExcl_of_mem {u v : V}
    (σ : exclNeighborFinset G u v ≃ exclNeighborFinset G v u)
    {x : closedNeighborFinset G u} (hxR : x.1 ∈ closedNeighborFinset G v) :
    (closedNeighborEquivOfExcl G σ x).1 = x.1 := by
  classical simp only [closedNeighborEquivOfExcl, Equiv.coe_fn_mk, hxR, ↓reduceDIte]

private lemma closedNeighborEquivOfExcl_of_notMem {u v : V}
    (σ : exclNeighborFinset G u v ≃ exclNeighborFinset G v u)
    {x : closedNeighborFinset G u} (hxR : x.1 ∉ closedNeighborFinset G v)
    (hx_ex : x.1 ∈ exclNeighborFinset G u v) :
    (closedNeighborEquivOfExcl G σ x).1 = (σ ⟨x.1, hx_ex⟩).1 := by
  classical simp only [closedNeighborEquivOfExcl, Equiv.coe_fn_mk, hxR, ↓reduceDIte]

private noncomputable def extendExclPerm {u v : V}
    (τ : Equiv.Perm (exclNeighborFinset G u v)) :
    Equiv.Perm (closedNeighborFinset G u) := by
  classical
  refine
    { toFun x := if hxR : x.1 ∈ closedNeighborFinset G v then x
        else ⟨(τ ⟨x.1, mem_excl_of_notMem G x.2 hxR⟩).1,
          mem_left_of_mem_excl G (τ ⟨x.1, mem_excl_of_notMem G x.2 hxR⟩).2⟩
      invFun x := if hxR : x.1 ∈ closedNeighborFinset G v then x
        else ⟨(τ.symm ⟨x.1, mem_excl_of_notMem G x.2 hxR⟩).1,
          mem_left_of_mem_excl G (τ.symm ⟨x.1, mem_excl_of_notMem G x.2 hxR⟩).2⟩
      left_inv x := by
        dsimp only; by_cases hxR : x.1 ∈ closedNeighborFinset G v
        · simp only [hxR, ↓reduceDIte]
        · have h1 := notMem_right_of_mem_excl G (τ ⟨x.1, mem_excl_of_notMem G x.2 hxR⟩).2
          simp only [hxR, ↓reduceDIte, h1]; exact Subtype.ext (by simp)
      right_inv x := by
        dsimp only; by_cases hxR : x.1 ∈ closedNeighborFinset G v
        · simp only [hxR, ↓reduceDIte]
        · have h1 := notMem_right_of_mem_excl G (τ.symm ⟨x.1, mem_excl_of_notMem G x.2 hxR⟩).2
          simp only [hxR, ↓reduceDIte, h1]; exact Subtype.ext (by simp) }

private noncomputable def transportMatrixOfEquiv {u v : V} (hdeg : G.degree u = G.degree v)
    (π : closedNeighborFinset G u ≃ closedNeighborFinset G v) :
    TauCeti.TransportMatrix (closedNeighborUniformSubPMF G u)
      (closedNeighborUniformSubPMF G v) := by
  classical
  refine
    { matrix x y := if y = π x then ((G.degree v : ℝ≥0∞) + 1)⁻¹ else 0
      row_sum x := by simp [hdeg]
      col_sum y := by
        have hrew : ∀ x, (if y = π x then ((G.degree v : ℝ≥0∞) + 1)⁻¹ else 0) =
            if x = π.symm y then ((G.degree v : ℝ≥0∞) + 1)⁻¹ else 0 := fun x ↦ by
          by_cases h : x = π.symm y
          · subst h; simp
          · have h2 : y ≠ π x := fun hy ↦ h (by simp [hy])
            simp [h, h2]
        simp [hrew] }

private lemma transportMatrixOfEquiv_toRealFun {u v : V} (hdeg : G.degree u = G.degree v)
    (π : closedNeighborFinset G u ≃ closedNeighborFinset G v)
    (p : closedNeighborFinset G u × closedNeighborFinset G v) :
    (transportMatrixOfEquiv G hdeg π).toRealFun p = 0 ∨
      (transportMatrixOfEquiv G hdeg π).toRealFun p = ((G.degree v : ℝ) + 1)⁻¹ := by
  classical
  rw [TauCeti.TransportMatrix.toRealFun_apply]
  dsimp only [transportMatrixOfEquiv]
  split_ifs
  · right
    rw [ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one]
  · left; simp

private lemma transportMatrixOfEquiv_cost {u v : V} (hdeg : G.degree u = G.degree v)
    (π : closedNeighborFinset G u ≃ closedNeighborFinset G v) :
    (transportMatrixOfEquiv G hdeg π).cost (fun p ↦ (G.dist p.1.1 p.2.1 : ℝ)) =
      (∑ x : closedNeighborFinset G u, (G.dist x.1 (π x).1 : ℝ)) / ((G.degree v : ℝ) + 1) := by
  classical
  rw [TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hterm : ∀ y : closedNeighborFinset G v,
      (G.dist x.1 y.1 : ℝ) * (transportMatrixOfEquiv G hdeg π).toRealFun (x, y) =
        if y = π x then (G.dist x.1 (π x).1 : ℝ) * ((G.degree v : ℝ) + 1)⁻¹ else 0 := fun y ↦ by
    rw [TauCeti.TransportMatrix.toRealFun_apply]
    dsimp only [transportMatrixOfEquiv]
    split_ifs with hy
    · subst hy
      rw [ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
        ENNReal.toReal_natCast, ENNReal.toReal_one]
    · simp
  simp_rw [hterm]; simp

private lemma minAssignmentCost_excl_le_full {u v : V} (huv : G.Adj u v)
    (σ : exclNeighborFinset G u v ≃ exclNeighborFinset G v u) :
    BipartiteMatching.minAssignmentCost
        (fun x y : exclNeighborFinset G u v ↦ (G.dist x.1 (σ y).1 : ℝ)) ≤
      BipartiteMatching.minAssignmentCost
        (fun x y : closedNeighborFinset G u ↦
          (G.dist x.1 (closedNeighborEquivOfExcl G σ y).1 : ℝ)) := by
  classical
  let e₀ := closedNeighborEquivOfExcl G σ
  let w_ex : exclNeighborFinset G u v → exclNeighborFinset G u v → ℝ :=
    fun x y ↦ (G.dist x.1 (σ y).1 : ℝ)
  let w_full : closedNeighborFinset G u → closedNeighborFinset G u → ℝ :=
    fun x y ↦ (G.dist x.1 (e₀ y).1 : ℝ)
  let badSet (ρ : Equiv.Perm (closedNeighborFinset G u)) : Finset (closedNeighborFinset G u) :=
    Finset.univ.filter fun z ↦ z.1 ∈ closedNeighborFinset G v ∧ ρ z ≠ z
  suffices hmain : ∀ (n : ℕ) (ρ : Equiv.Perm (closedNeighborFinset G u)),
      (badSet ρ).card = n →
      BipartiteMatching.minAssignmentCost w_ex ≤ BipartiteMatching.matchingCost w_full ρ by
    rw [BipartiteMatching.le_minAssignmentCost_iff]
    exact fun ρ ↦ hmain (badSet ρ).card ρ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ρ hcard
    by_cases hne : (badSet ρ).Nonempty
    · obtain ⟨z, hz⟩ := hne
      obtain ⟨hzR, hρz⟩ := (Finset.mem_filter.1 hz).2
      let x'' := ρ.symm z
      have hx''z : x'' ≠ z := fun h ↦ hρz (by simpa [x''] using congrArg ρ h.symm)
      let ρ' : Equiv.Perm (closedNeighborFinset G u) := ρ.trans (Equiv.swap z (ρ z))
      have hρ'_z : ρ' z = z := by simp [ρ']
      have hρ'_x : ρ' x'' = ρ z := by simp [ρ', x'']
      have hρ'_other : ∀ a, a ≠ z → a ≠ x'' → ρ' a = ρ a := fun a haz hax ↦ by
        have h1 : ρ a ≠ z := fun h ↦ hax (by simp [x'', ← h])
        have h2 : ρ a ≠ ρ z := ρ.injective.ne haz
        simp [ρ', Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hsub : badSet ρ' ⊆ (badSet ρ).erase z := fun a ha ↦ by
        obtain ⟨haR, hρ'a⟩ := (Finset.mem_filter.1 ha).2
        have haz : a ≠ z := fun h ↦ hρ'a (h ▸ hρ'_z)
        refine Finset.mem_erase.2 ⟨haz, Finset.mem_filter.2 ⟨Finset.mem_univ a, haR, ?_⟩⟩
        intro hρa
        by_cases hax : a = x''
        · exact hx''z ((hax ▸ hρa).symm.trans (by simp [x'']))
        · exact hρ'a ((hρ'_other a haz hax).trans hρa)
      have hlt : (badSet ρ').card < n := by
        rw [← hcard]; exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hz)
      refine (ih _ hlt ρ' rfl).trans ?_
      rw [BipartiteMatching.matchingCost_apply, BipartiteMatching.matchingCost_apply]
      have hpair : ∀ f : closedNeighborFinset G u → ℝ,
          ∑ a : closedNeighborFinset G u, f a =
            f z + f x'' + ∑ a ∈ (Finset.univ.erase z).erase x'', f a := fun f ↦ by
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ z),
          ← Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨hx''z, Finset.mem_univ x''⟩), add_assoc]
      rw [hpair (fun a ↦ w_full a (ρ' a)), hpair (fun a ↦ w_full a (ρ a))]
      have hrest : ∑ a ∈ (Finset.univ.erase z).erase x'', w_full a (ρ' a) =
          ∑ a ∈ (Finset.univ.erase z).erase x'', w_full a (ρ a) :=
        Finset.sum_congr rfl fun a ha ↦ by
          have hax : a ≠ x'' := (Finset.mem_erase.1 ha).1
          have haz : a ≠ z := (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1
          rw [hρ'_other a haz hax]
      rw [hrest, hρ'_z, hρ'_x]
      have hzz : w_full z z = 0 := by
        dsimp only [w_full, e₀]
        rw [closedNeighborEquivOfExcl_of_mem G σ hzR, _root_.SimpleGraph.dist_self, Nat.cast_zero]
      have hxz : w_full x'' z = (G.dist x''.1 z.1 : ℝ) := by
        dsimp only [w_full, e₀]; rw [closedNeighborEquivOfExcl_of_mem G σ hzR]
      have htri : (G.dist x''.1 (e₀ (ρ z)).1 : ℝ) ≤
          (G.dist x''.1 z.1 : ℝ) + (G.dist z.1 (e₀ (ρ z)).1 : ℝ) := by
        exact_mod_cast (reachable_of_mem_closedNeighborFinset G huv x''.2 hzR).dist_triangle_left
          (e₀ (ρ z)).1
      have hρx : ρ x'' = z := by simp [x'']
      rw [hρx, hzz, hxz]; dsimp only [w_full]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hfix : ∀ z : closedNeighborFinset G u, z.1 ∈ closedNeighborFinset G v → ρ z = z :=
        fun z hzR ↦ by
          by_contra hnz
          exact Finset.notMem_empty z (hne ▸ Finset.mem_filter.2 ⟨Finset.mem_univ z, hzR, hnz⟩)
      have hmap : ∀ (π : Equiv.Perm (closedNeighborFinset G u)),
          (∀ z : closedNeighborFinset G u, z.1 ∈ closedNeighborFinset G v → π z = z) →
          ∀ x : exclNeighborFinset G u v,
            (π ⟨x.1, mem_left_of_mem_excl G x.2⟩).1 ∈ exclNeighborFinset G u v := fun π hπ x ↦
        mem_excl_of_notMem G (π ⟨x.1, mem_left_of_mem_excl G x.2⟩).2 fun hR ↦
          notMem_right_of_mem_excl G x.2 (congrArg Subtype.val (π.injective (hπ _ hR)) ▸ hR)
      have hfix_inv : ∀ z : closedNeighborFinset G u, z.1 ∈ closedNeighborFinset G v →
          ρ.symm z = z := fun z hzR ↦ by simpa using congrArg ρ.symm (hfix z hzR).symm
      let τ : Equiv.Perm (exclNeighborFinset G u v) :=
        { toFun x := ⟨_, hmap ρ hfix x⟩
          invFun x := ⟨_, hmap ρ.symm hfix_inv x⟩
          left_inv x := Subtype.ext (by simp)
          right_inv x := Subtype.ext (by simp) }
      refine (BipartiteMatching.minAssignmentCost_le_matchingCost w_ex τ).trans_eq ?_
      rw [BipartiteMatching.matchingCost_apply, BipartiteMatching.matchingCost_apply]
      let emb : exclNeighborFinset G u v → closedNeighborFinset G u :=
        fun x ↦ ⟨x.1, mem_left_of_mem_excl G x.2⟩
      have hemb_inj : Function.Injective emb := fun _ _ h ↦
        Subtype.ext (congrArg (Subtype.val : closedNeighborFinset G u → V) h)
      have hzero : ∀ x : closedNeighborFinset G u, x ∈ Finset.univ →
          x ∉ Finset.univ.image emb → w_full x (ρ x) = 0 := fun x _ hx ↦ by
        have hxR : x.1 ∈ closedNeighborFinset G v := by
          by_contra hxR
          exact hx (Finset.mem_image.2
            ⟨⟨x.1, mem_excl_of_notMem G x.2 hxR⟩, Finset.mem_univ _, rfl⟩)
        dsimp only [w_full, e₀]
        rw [hfix x hxR, closedNeighborEquivOfExcl_of_mem G σ hxR, _root_.SimpleGraph.dist_self,
          Nat.cast_zero]
      rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_image hemb_inj.injOn]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hρx_ex : (ρ (emb x)).1 ∈ exclNeighborFinset G u v := hmap ρ hfix x
      have hρx_notR := notMem_right_of_mem_excl G hρx_ex
      dsimp only [w_full, w_ex, e₀]
      rw [closedNeighborEquivOfExcl_of_notMem G σ hρx_notR hρx_ex]; rfl

private lemma minAssignmentCost_full_div_le_closedNeighborEMD {u v : V}
    (hdeg : G.degree u = G.degree v)
    (σ : exclNeighborFinset G u v ≃ exclNeighborFinset G v u) :
    BipartiteMatching.minAssignmentCost
        (fun x y : closedNeighborFinset G u ↦
          (G.dist x.1 (closedNeighborEquivOfExcl G σ y).1 : ℝ)) /
        ((G.degree v : ℝ) + 1) ≤
      closedNeighborEMD G u v := by
  classical
  let e₀ := closedNeighborEquivOfExcl G σ
  obtain ⟨A, hA⟩ := exists_transportMatrix_cost_eq_bipartiteEMD
    (fun p : closedNeighborFinset G u × closedNeighborFinset G v ↦ (G.dist p.1.1 p.2.1 : ℝ))
    (closedNeighborUniformSubPMF G u) (closedNeighborUniformSubPMF G v)
  rw [closedNeighborEMD, ← hA]
  let M : Matrix (closedNeighborFinset G u) (closedNeighborFinset G u) ℝ :=
    fun x y ↦ ((G.degree v : ℝ) + 1) * A.toRealFun (x, e₀ y)
  have hM : M ∈ doublyStochastic ℝ (closedNeighborFinset G u) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun x y ↦ mul_nonneg (by positivity) (A.toRealFun_nonneg _), fun x ↦ ?_, fun y ↦ ?_⟩
    · simp only [M, ← Finset.mul_sum]
      rw [Equiv.sum_comp e₀ (fun y' ↦ A.toRealFun (x, y')), A.sum_toRealFun_row,
        closedNeighborUniformSubPMF_toReal, hdeg]
      exact mul_inv_cancel₀ (by positivity)
    · simp only [M, ← Finset.mul_sum]
      rw [A.sum_toRealFun_col, closedNeighborUniformSubPMF_toReal]
      exact mul_inv_cancel₀ (by positivity)
  have hle := BipartiteMatching.minAssignmentCost_le_sum_of_mem_doublyStochastic
    (fun x y : closedNeighborFinset G u ↦ (G.dist x.1 (e₀ y).1 : ℝ)) hM
  have hsum : (∑ x : closedNeighborFinset G u, ∑ y : closedNeighborFinset G u,
      (G.dist x.1 (e₀ y).1 : ℝ) * M x y) =
      ((G.degree v : ℝ) + 1) * A.cost (fun p ↦ (G.dist p.1.1 p.2.1 : ℝ)) := by
    rw [A.cost_def, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, ← Equiv.sum_comp e₀ (fun y' ↦
      ((G.degree v : ℝ) + 1) * ((G.dist x.1 y'.1 : ℝ) * A.toRealFun (x, y')))]
    exact Finset.sum_congr rfl fun y _ ↦ by dsimp only [M]; ring
  rw [hsum] at hle
  exact (div_le_iff₀ (by positivity)).2 (by linarith)

private lemma transportMatrixOfEquiv_extendExcl_cost {u v : V} (hdeg : G.degree u = G.degree v)
    (σ : exclNeighborFinset G u v ≃ exclNeighborFinset G v u)
    (τ : Equiv.Perm (exclNeighborFinset G u v)) :
    (transportMatrixOfEquiv G hdeg
        ((extendExclPerm G τ).trans (closedNeighborEquivOfExcl G σ))).cost
        (fun p ↦ (G.dist p.1.1 p.2.1 : ℝ)) =
      BipartiteMatching.matchingCost
        (fun x y : exclNeighborFinset G u v ↦ (G.dist x.1 (σ y).1 : ℝ)) τ /
        ((G.degree v : ℝ) + 1) := by
  classical
  let π := (extendExclPerm G τ).trans (closedNeighborEquivOfExcl G σ)
  rw [transportMatrixOfEquiv_cost G hdeg π, BipartiteMatching.matchingCost_apply]
  congr 1
  let emb : exclNeighborFinset G u v → closedNeighborFinset G u :=
    fun x ↦ ⟨x.1, mem_left_of_mem_excl G x.2⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : closedNeighborFinset G u → V) h)
  have hzero : ∀ x : closedNeighborFinset G u, x ∈ Finset.univ →
      x ∉ Finset.univ.image emb → (G.dist x.1 (π x).1 : ℝ) = 0 := fun x _ hx ↦ by
    have hxR : x.1 ∈ closedNeighborFinset G v := by
      by_contra hxR
      exact hx (Finset.mem_image.2 ⟨⟨x.1, mem_excl_of_notMem G x.2 hxR⟩, Finset.mem_univ _, rfl⟩)
    have hπ : (π x).1 = x.1 := by
      simp only [π, Equiv.trans_apply, extendExclPerm, closedNeighborEquivOfExcl, Equiv.coe_fn_mk,
        hxR, ↓reduceDIte]
    rw [hπ, _root_.SimpleGraph.dist_self, Nat.cast_zero]
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_image hemb_inj.injOn]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hxR := notMem_right_of_mem_excl G x.2
  have hτx_notR := notMem_right_of_mem_excl G (τ x).2
  have hπ : (π (emb x)).1 = (σ (τ x)).1 := by
    simp only [π, emb, Equiv.trans_apply, extendExclPerm, closedNeighborEquivOfExcl,
      Equiv.coe_fn_mk, hxR, ↓reduceDIte, hτx_notR]
  rw [hπ]

/-- **Equal-degree Birkhoff–von Neumann assignment reduction for `closedNeighborEMD`.** -/
theorem closedNeighborEMD_eq_minAssignmentCost_div {u v : V}
    (huv : G.Adj u v) (hdeg : G.degree u = G.degree v)
    (σ : exclNeighborFinset G u v ≃ exclNeighborFinset G v u) :
    closedNeighborEMD G u v =
      BipartiteMatching.minAssignmentCost
        (fun x y : exclNeighborFinset G u v ↦ (G.dist x.1 (σ y).1 : ℝ)) /
        ((G.degree v : ℝ) + 1) := by
  classical
  obtain ⟨τ, hτ⟩ := BipartiteMatching.exists_matchingCost_eq_minAssignmentCost
    (fun x y : exclNeighborFinset G u v ↦ (G.dist x.1 (σ y).1 : ℝ))
  let π := (extendExclPerm G τ).trans (closedNeighborEquivOfExcl G σ)
  apply le_antisymm
  · exact (bipartiteEMD_le_cost _ _ _ (transportMatrixOfEquiv G hdeg π)).trans_eq
      (by rw [transportMatrixOfEquiv_extendExcl_cost G hdeg σ τ, hτ])
  · exact (div_le_div_of_nonneg_right (minAssignmentCost_excl_le_full G huv σ)
      (by positivity)).trans (minAssignmentCost_full_div_le_closedNeighborEMD G hdeg σ)

/-- **Optimal binary transport matrix fixing `N_G[u] ∩ N_G[v]` diagonally** under equal degrees. -/
theorem exists_optimal_transportMatrix_closedNeighbor_of_degree_eq {u v : V}
    (huv : G.Adj u v) (hdeg : G.degree u = G.degree v) :
    ∃ A : TauCeti.TransportMatrix
        (closedNeighborUniformSubPMF G u) (closedNeighborUniformSubPMF G v),
      A.cost (fun p ↦ (G.dist p.1.1 p.2.1 : ℝ)) = closedNeighborEMD G u v ∧
      (∀ p, A.toRealFun p = 0 ∨ A.toRealFun p = ((G.degree v : ℝ) + 1)⁻¹) ∧
      ∀ (z : V) (hzL : z ∈ closedNeighborFinset G u) (hzR : z ∈ closedNeighborFinset G v),
        A.toRealFun (⟨z, hzL⟩, ⟨z, hzR⟩) = ((G.degree v : ℝ) + 1)⁻¹ := by
  classical
  obtain ⟨σ⟩ := nonempty_equiv_exclNeighborFinset_of_degree_eq G huv hdeg
  obtain ⟨τ, hτ⟩ := BipartiteMatching.exists_matchingCost_eq_minAssignmentCost
    (fun x y : exclNeighborFinset G u v ↦ (G.dist x.1 (σ y).1 : ℝ))
  let π := (extendExclPerm G τ).trans (closedNeighborEquivOfExcl G σ)
  refine ⟨transportMatrixOfEquiv G hdeg π, ?_, transportMatrixOfEquiv_toRealFun G hdeg π,
    fun z hzL hzR ↦ ?_⟩
  · rw [closedNeighborEMD_eq_minAssignmentCost_div G huv hdeg σ,
      transportMatrixOfEquiv_extendExcl_cost G hdeg σ τ, hτ]
  · have hπz : π ⟨z, hzL⟩ = ⟨z, hzR⟩ := Subtype.ext <| by
      simp only [π, Equiv.trans_apply, extendExclPerm, closedNeighborEquivOfExcl, Equiv.coe_fn_mk,
        hzR, ↓reduceDIte]
    rw [TauCeti.TransportMatrix.toRealFun_apply]
    dsimp only [transportMatrixOfEquiv]
    simp only [hπz, ↓reduceIte, ENNReal.toReal_inv,
      ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one]

/-- **Equal-degree assignment formula for `closedOllivierRicci`.** -/
theorem closedOllivierRicci_eq_one_sub_minAssignmentCost_div {u v : V}
    (huv : G.Adj u v) (hdeg : G.degree u = G.degree v)
    (σ : exclNeighborFinset G u v ≃ exclNeighborFinset G v u) :
    closedOllivierRicci G u v =
      1 - BipartiteMatching.minAssignmentCost
        (fun x y : exclNeighborFinset G u v ↦ (G.dist x.1 (σ y).1 : ℝ)) /
        ((G.degree v : ℝ) + 1) := by
  rw [closedOllivierRicci_of_adj G huv,
    closedNeighborEMD_eq_minAssignmentCost_div G huv hdeg σ]

/-- Lower bound `|exclNeighborFinset G u v| ≤ minAssignmentCost` across `G.Adj u v`. -/
theorem card_exclNeighborFinset_le_minAssignmentCost {u v : V} (huv : G.Adj u v)
    (σ : exclNeighborFinset G u v ≃ exclNeighborFinset G v u) :
    ((exclNeighborFinset G u v).card : ℝ) ≤
      BipartiteMatching.minAssignmentCost
        (fun x y : exclNeighborFinset G u v ↦ (G.dist x.1 (σ y).1 : ℝ)) := by
  rw [BipartiteMatching.le_minAssignmentCost_iff]; intro τ
  rw [BipartiteMatching.matchingCost_apply]
  refine (by simp :
      ((exclNeighborFinset G u v).card : ℝ) = ∑ _x : exclNeighborFinset G u v, 1).trans_le
    (Finset.sum_le_sum fun x _ ↦ ?_)
  have hxL := adj_mem_closedNeighborFinset G ((mem_exclNeighborFinset_of_adj G huv).1 x.2).1
  have hyR := adj_mem_closedNeighborFinset G
    ((mem_exclNeighborFinset_of_adj G huv.symm).1 (σ (τ x)).2).1
  have hne : x.1 ≠ (σ (τ x)).1 := fun h ↦ by
    have hR : x.1 ∈ closedNeighborFinset G v := h ▸ hyR
    rcases (mem_closedNeighborFinset G).1 hR with hx_eq | hvx
    · exact ((mem_exclNeighborFinset_of_adj G huv).1 x.2).2.2 hx_eq
    · exact ((mem_exclNeighborFinset_of_adj G huv).1 x.2).2.1 hvx
  exact_mod_cast one_le_dist_of_mem_closedNeighborFinset_of_ne G huv hxL hyR hne

/-- Upper bound `minAssignmentCost ≤ 3 * |exclNeighborFinset G u v|` across `G.Adj u v`. -/
theorem minAssignmentCost_le_three_mul_card_exclNeighborFinset {u v : V} (huv : G.Adj u v)
    (σ : exclNeighborFinset G u v ≃ exclNeighborFinset G v u) :
    BipartiteMatching.minAssignmentCost
        (fun x y : exclNeighborFinset G u v ↦ (G.dist x.1 (σ y).1 : ℝ)) ≤
      3 * ((exclNeighborFinset G u v).card : ℝ) := by
  refine (BipartiteMatching.minAssignmentCost_le_sum_diag _).trans <|
    (Finset.sum_le_sum (g := fun _ ↦ (3 : ℝ)) fun x _ ↦ ?_).trans_eq
      (by simp [mul_comm])
  exact_mod_cast dist_le_three_of_mem_closedNeighborFinset G huv
    (adj_mem_closedNeighborFinset G ((mem_exclNeighborFinset_of_adj G huv).1 x.2).1)
    (adj_mem_closedNeighborFinset G ((mem_exclNeighborFinset_of_adj G huv.symm).1 (σ x).2).1)

end EqualDegreeAssignment

/-! ### 5. Total Variation Sandwich and Exact Short-Cycle-Free Formula -/

section TVDAndGirth

variable {V : Type*} (G : _root_.SimpleGraph V) [G.LocallyFinite]

/-- Total variation distance `2⁻¹ ∑_{w ∈ N_G[u] ∪ N_G[v]} |p̄_u(w) - p̄_v(w)|` between the closed
neighborhood uniform distributions at `u` and `v`. -/
noncomputable def closedNeighborTVD (u v : V) : ℝ := by
  classical
  exact 2⁻¹ * ∑ w ∈ closedNeighborFinset G u ∪ closedNeighborFinset G v,
    |(closedNeighborUniformPMF G u w).toReal - (closedNeighborUniformPMF G v w).toReal|

/-- Under `[DecidableEq V]`, `closedNeighborTVD` unfolds to the half-`ℓ¹` sum. -/
theorem closedNeighborTVD_eq_sum_union [DecidableEq V] (u v : V) :
    closedNeighborTVD G u v =
      2⁻¹ * ∑ w ∈ closedNeighborFinset G u ∪ closedNeighborFinset G v,
        |(closedNeighborUniformPMF G u w).toReal - (closedNeighborUniformPMF G v w).toReal| := by
  classical unfold closedNeighborTVD; congr 2; ext w; simp

/-- Symmetry of `closedNeighborTVD`. -/
theorem closedNeighborTVD_comm (u v : V) : closedNeighborTVD G u v = closedNeighborTVD G v u := by
  classical
  rw [closedNeighborTVD_eq_sum_union, closedNeighborTVD_eq_sum_union, Finset.union_comm]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

@[simp]
theorem closedNeighborTVD_self (v : V) : closedNeighborTVD G v v = 0 := by
  classical simp [closedNeighborTVD_eq_sum_union]

/-- Nonnegativity of `closedNeighborTVD`. -/
theorem closedNeighborTVD_nonneg (u v : V) : 0 ≤ closedNeighborTVD G u v := by
  classical
  rw [closedNeighborTVD_eq_sum_union]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma sum_union_closedNeighborUniformPMF_toReal [DecidableEq V] (u v : V) (f : V → ℝ) :
    ∑ w ∈ closedNeighborFinset G u ∪ closedNeighborFinset G v,
        (closedNeighborUniformPMF G u w).toReal * f w =
      ((G.degree u : ℝ) + 1)⁻¹ * ∑ x ∈ closedNeighborFinset G u, f x := by
  rw [← Finset.sum_subset Finset.subset_union_left (fun w _ hw ↦ by
    rw [closedNeighborUniformPMF_apply_of_notMem G hw, ENNReal.toReal_zero, zero_mul]),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [closedNeighborUniformPMF_apply_of_mem G hx, ENNReal.toReal_inv,
    ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one]

/-- Exact total variation formula across `G.Adj u v` when `G.degree u ≤ G.degree v`. -/
theorem closedNeighborTVD_of_adj_of_degree_le {u v : V} (huv : G.Adj u v)
    (hdeg : G.degree u ≤ G.degree v) :
    closedNeighborTVD G u v =
      1 - ((commonNeighborCard G u v : ℝ) + 2) / ((G.degree v : ℝ) + 1) := by
  classical
  rw [closedNeighborTVD_eq_sum_union]
  let S := closedNeighborFinset G u ∪ closedNeighborFinset G v
  have hp_le : ((G.degree v : ℝ) + 1)⁻¹ ≤ ((G.degree u : ℝ) + 1)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hdeg 1)
  have h1 : ∀ a b : ℝ, |a - b| = a + b - 2 * min a b := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.2 h), min_eq_right h]; ring
  have hsum_u : ∑ w ∈ S, (closedNeighborUniformPMF G u w).toReal = 1 := by
    simpa [Finset.sum_const, nsmul_eq_mul, card_closedNeighborFinset, Nat.cast_add, Nat.cast_one,
      inv_mul_cancel₀ (show ((G.degree u : ℝ) + 1) ≠ 0 by positivity)] using
      sum_union_closedNeighborUniformPMF_toReal G u v (fun _ ↦ 1)
  have hsum_v : ∑ w ∈ S, (closedNeighborUniformPMF G v w).toReal = 1 := by
    dsimp only [S]; rw [Finset.union_comm]
    simpa [Finset.sum_const, nsmul_eq_mul, card_closedNeighborFinset, Nat.cast_add, Nat.cast_one,
      inv_mul_cancel₀ (show ((G.degree v : ℝ) + 1) ≠ 0 by positivity)] using
      sum_union_closedNeighborUniformPMF_toReal G v u (fun _ ↦ 1)
  have hsum_min : ∑ w ∈ S,
      min (closedNeighborUniformPMF G u w).toReal (closedNeighborUniformPMF G v w).toReal =
      ((commonNeighborCard G u v : ℝ) + 2) / ((G.degree v : ℝ) + 1) := by
    rw [← Finset.sum_subset (Finset.inter_subset_union :
        closedNeighborFinset G u ∩ closedNeighborFinset G v ⊆ S) fun w _ hw ↦ by
      rcases not_and_or.1 (Finset.mem_inter.not.1 hw) with h | h
      · rw [closedNeighborUniformPMF_apply_of_notMem G h, ENNReal.toReal_zero,
          min_eq_left ENNReal.toReal_nonneg]
      · rw [closedNeighborUniformPMF_apply_of_notMem G h, ENNReal.toReal_zero,
          min_eq_right ENNReal.toReal_nonneg]]
    rw [Finset.sum_congr rfl fun w hw ↦ by
      obtain ⟨hwu, hwv⟩ := Finset.mem_inter.1 hw
      rw [closedNeighborUniformPMF_apply_of_mem G hwu, closedNeighborUniformPMF_apply_of_mem G hwv,
        ENNReal.toReal_inv, ENNReal.toReal_inv,
        ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
        ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_one, min_eq_right hp_le],
      Finset.sum_const, nsmul_eq_mul, card_closedNeighborFinset_inter_of_adj G huv,
      ← commonNeighborCard_eq_card_inter, Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_u, hsum_v, hsum_min]; ring

/-- **Lower Wasserstein–TVD bound**: `closedNeighborTVD G u v ≤ closedNeighborEMD G u v`. -/
theorem closedNeighborTVD_le_closedNeighborEMD {u v : V} (huv : G.Adj u v) :
    closedNeighborTVD G u v ≤ closedNeighborEMD G u v := by
  classical
  let φ : closedNeighborFinset G u → ℝ := fun x ↦
    if (closedNeighborUniformPMF G v x.1).toReal ≤ (closedNeighborUniformPMF G u x.1).toReal then
      (2⁻¹ : ℝ) else -(2⁻¹ : ℝ)
  let ψ : closedNeighborFinset G v → ℝ := fun y ↦
    if (closedNeighborUniformPMF G v y.1).toReal ≤ (closedNeighborUniformPMF G u y.1).toReal then
      -(2⁻¹ : ℝ) else (2⁻¹ : ℝ)
  have hfeas : ∀ x y, φ x + ψ y ≤ (G.dist x.1 y.1 : ℝ) := fun x y ↦ by
    by_cases hxy : x.1 = y.1
    · dsimp only [φ, ψ]; rw [hxy]; split_ifs <;> norm_num
    · have h1 : (1 : ℝ) ≤ (G.dist x.1 y.1 : ℝ) := by
        exact_mod_cast one_le_dist_of_mem_closedNeighborFinset_of_ne G huv x.2 y.2 hxy
      dsimp only [φ, ψ]; split_ifs <;> linarith
  refine (finiteDualValue_le_bipartiteEMD hfeas).trans_eq' ?_
  rw [TauCeti.finiteDualValue_def, closedNeighborTVD_eq_sum_union]
  simp_rw [closedNeighborUniformSubPMF_toReal]
  dsimp only [φ, ψ]
  rw [Finset.sum_coe_sort (closedNeighborFinset G u) (fun w ↦ ((G.degree u : ℝ) + 1)⁻¹ *
      (if (closedNeighborUniformPMF G v w).toReal ≤ (closedNeighborUniformPMF G u w).toReal then
        (2⁻¹ : ℝ) else -(2⁻¹ : ℝ))),
    Finset.sum_coe_sort (closedNeighborFinset G v) (fun w ↦ ((G.degree v : ℝ) + 1)⁻¹ *
      (if (closedNeighborUniformPMF G v w).toReal ≤ (closedNeighborUniformPMF G u w).toReal then
        -(2⁻¹ : ℝ) else (2⁻¹ : ℝ))),
    ← Finset.mul_sum, ← Finset.mul_sum,
    ← sum_union_closedNeighborUniformPMF_toReal G u v,
    Finset.union_comm (closedNeighborFinset G u),
    ← sum_union_closedNeighborUniformPMF_toReal G v u,
    Finset.union_comm (closedNeighborFinset G v)]
  rw [show (∑ w ∈ closedNeighborFinset G u ∪ closedNeighborFinset G v,
      (closedNeighborUniformPMF G u w).toReal * (if (closedNeighborUniformPMF G v w).toReal ≤
        (closedNeighborUniformPMF G u w).toReal then (2⁻¹ : ℝ) else -(2⁻¹ : ℝ))) +
      ∑ w ∈ closedNeighborFinset G u ∪ closedNeighborFinset G v,
      (closedNeighborUniformPMF G v w).toReal * (if (closedNeighborUniformPMF G v w).toReal ≤
        (closedNeighborUniformPMF G u w).toReal then -(2⁻¹ : ℝ) else (2⁻¹ : ℝ)) =
      2⁻¹ * ∑ w ∈ closedNeighborFinset G u ∪ closedNeighborFinset G v,
        |(closedNeighborUniformPMF G u w).toReal - (closedNeighborUniformPMF G v w).toReal| by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]; ring
    · rw [abs_of_neg (sub_neg.2 (lt_of_not_ge h))]; ring]

/-- **Upper Wasserstein–TVD bound**: `closedNeighborEMD G u v ≤ 3 * closedNeighborTVD G u v`. -/
theorem closedNeighborEMD_le_three_mul_closedNeighborTVD {u v : V} (huv : G.Adj u v) :
    closedNeighborEMD G u v ≤ 3 * closedNeighborTVD G u v := by
  classical
  obtain ⟨A, φ, ψ, _, hfeas, hdual⟩ := exists_optimal_transportMatrix_and_dual_bipartiteEMD
    (fun p : closedNeighborFinset G u × closedNeighborFinset G v ↦ (G.dist p.1.1 p.2.1 : ℝ))
    (closedNeighborUniformSubPMF G u) (closedNeighborUniformSubPMF G v)
  rw [closedNeighborEMD, ← hdual, closedNeighborTVD_eq_sum_union]
  have : Nonempty (closedNeighborFinset G v) := ⟨⟨v, self_mem_closedNeighborFinset G v⟩⟩
  -- Define a 1-Lipschitz potential on `N_G[u] ∪ N_G[v]` via inf-convolution from `ψ`
  let f : V → ℝ := fun w ↦
    Finset.univ.inf' Finset.univ_nonempty fun y : closedNeighborFinset G v ↦
      (G.dist w y.1 : ℝ) - ψ y
  have hf_le : ∀ (x : closedNeighborFinset G u), φ x ≤ f x.1 := fun x ↦
    Finset.le_inf' _ _ fun y _ ↦ by linarith [hfeas x y]
  have hf_neg : ∀ (y : closedNeighborFinset G v), ψ y ≤ -f y.1 := fun y ↦ by
    have hle := Finset.inf'_le (fun z : closedNeighborFinset G v ↦ (G.dist y.1 z.1 : ℝ) - ψ z)
      (Finset.mem_univ y)
    simp only [_root_.SimpleGraph.dist_self, Nat.cast_zero, zero_sub] at hle; linarith
  have hstep : ∀ {a b : V}, G.Adj a b → f a ≤ f b + 1 := fun {a b} hab ↦ by
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun z : closedNeighborFinset G v ↦ (G.dist b z.1 : ℝ) - ψ z)
    calc f a ≤ (G.dist a z.1 : ℝ) - ψ z :=
          Finset.inf'_le (fun w : closedNeighborFinset G v ↦ (G.dist a w.1 : ℝ) - ψ w)
            (Finset.mem_univ z)
      _ ≤ ((G.dist b z.1 : ℝ) + 1) - ψ z := by
          have htri : G.dist a z.1 ≤ G.dist b z.1 + 1 := by
            by_cases hreach : G.Reachable b z.1
            · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
              exact (G.dist_le (.cons hab p)).trans (by simp [hp, add_comm])
            · have hna : ¬ G.Reachable a z.1 := fun h ↦ hreach (hab.symm.reachable.trans h)
              rw [_root_.SimpleGraph.dist_eq_zero_of_not_reachable hna,
                _root_.SimpleGraph.dist_eq_zero_of_not_reachable hreach]; omega
          have htriR : (G.dist a z.1 : ℝ) ≤ (G.dist b z.1 : ℝ) + 1 := by exact_mod_cast htri
          linarith
      _ = f b + 1 := by dsimp only [f]; rw [hz]; ring
  have hfl : ∀ x y : V, G.Adj x y → |f x - f y| ≤ 1 := fun x y hxy ↦ by
    rw [abs_le]; constructor <;> linarith [hstep hxy, hstep hxy.symm]
  let c : ℝ := (f u + f v) / 2
  have hbound : ∀ w ∈ closedNeighborFinset G u ∪ closedNeighborFinset G v,
      |f w - c| ≤ 3 / 2 := fun w hw ↦ by
    have huv_abs := abs_le.1 (hfl u v huv)
    rcases Finset.mem_union.1 hw with hwu | hwv
    · rcases (mem_closedNeighborFinset G).1 hwu with rfl | huw
      · rw [abs_le]; dsimp only [c]; constructor <;> linarith
      · have := abs_le.1 (hfl u w huw); rw [abs_le]; dsimp only [c]; constructor <;> linarith
    · rcases (mem_closedNeighborFinset G).1 hwv with rfl | hvw
      · rw [abs_le]; dsimp only [c]; constructor <;> linarith
      · have := abs_le.1 (hfl v w hvw); rw [abs_le]; dsimp only [c]; constructor <;> linarith
  have hdual_le : TauCeti.finiteDualValue
      (closedNeighborUniformSubPMF G u) (closedNeighborUniformSubPMF G v) φ ψ ≤
      ((G.degree u : ℝ) + 1)⁻¹ * ∑ x ∈ closedNeighborFinset G u, f x -
        ((G.degree v : ℝ) + 1)⁻¹ * ∑ y ∈ closedNeighborFinset G v, f y := by
    rw [TauCeti.finiteDualValue_def]; simp_rw [closedNeighborUniformSubPMF_toReal]
    have h1 : ∑ x : closedNeighborFinset G u, ((G.degree u : ℝ) + 1)⁻¹ * φ x ≤
        ((G.degree u : ℝ) + 1)⁻¹ * ∑ x ∈ closedNeighborFinset G u, f x := by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort (closedNeighborFinset G u)]
      exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf_le x) (by positivity)
    have h2 : ∑ y : closedNeighborFinset G v, ((G.degree v : ℝ) + 1)⁻¹ * ψ y ≤
        -(((G.degree v : ℝ) + 1)⁻¹ * ∑ y ∈ closedNeighborFinset G v, f y) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_coe_sort (closedNeighborFinset G v)]
      exact Finset.sum_le_sum fun y _ ↦ by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (hf_neg y) (by positivity)
    linarith
  have hshift : ∀ {a b : V} (g : V → ℝ),
      ((G.degree a : ℝ) + 1)⁻¹ * ∑ x ∈ closedNeighborFinset G a, g x =
      (∑ w ∈ closedNeighborFinset G a ∪ closedNeighborFinset G b,
        (closedNeighborUniformPMF G a w).toReal * (g w - c)) + c := fun {a b} g ↦ by
    have h1 := sum_union_closedNeighborUniformPMF_toReal G a b (fun w ↦ g w - c)
    have h2 : ((G.degree a : ℝ) + 1)⁻¹ * ∑ x ∈ closedNeighborFinset G a, (g x - c) =
        ((G.degree a : ℝ) + 1)⁻¹ * (∑ x ∈ closedNeighborFinset G a, g x) - c := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_closedNeighborFinset, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, mul_sub, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    linarith
  have hshift_v := hshift (a := v) (b := u) f; rw [Finset.union_comm] at hshift_v
  refine hdual_le.trans ?_
  rw [hshift (a := u) (b := v) f, hshift_v, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib,
    show (3 : ℝ) * (2⁻¹ * ∑ w ∈ closedNeighborFinset G u ∪ closedNeighborFinset G v,
      |(closedNeighborUniformPMF G u w).toReal - (closedNeighborUniformPMF G v w).toReal|) =
      ∑ w ∈ closedNeighborFinset G u ∪ closedNeighborFinset G v, (3 / 2) *
        |(closedNeighborUniformPMF G u w).toReal - (closedNeighborUniformPMF G v w).toReal| by
      rw [← Finset.mul_sum]; ring]
  refine Finset.sum_le_sum fun w hw ↦ ?_
  have hrew : (closedNeighborUniformPMF G u w).toReal * (f w - c) -
      (closedNeighborUniformPMF G v w).toReal * (f w - c) =
      ((closedNeighborUniformPMF G u w).toReal - (closedNeighborUniformPMF G v w).toReal) *
        (f w - c) := by ring
  rw [hrew]
  calc _ ≤ |((closedNeighborUniformPMF G u w).toReal - (closedNeighborUniformPMF G v w).toReal) *
          (f w - c)| := le_abs_self _
    _ = |f w - c| * |(closedNeighborUniformPMF G u w).toReal -
          (closedNeighborUniformPMF G v w).toReal| := by rw [abs_mul, mul_comm]
    _ ≤ (3 / 2) * |(closedNeighborUniformPMF G u w).toReal -
          (closedNeighborUniformPMF G v w).toReal| :=
        mul_le_mul_of_nonneg_right (hbound w hw) (abs_nonneg _)

/-- Degree-overlap lower bound `-2 + (3 * ℓ + 6) / (deg v + 1) ≤ closedOllivierRicci G u v`. -/
theorem closedOllivierRicci_lower_bound_of_degree_le {u v : V} (huv : G.Adj u v)
    (hdeg : G.degree u ≤ G.degree v) :
    -2 + (3 * (commonNeighborCard G u v : ℝ) + 6) / ((G.degree v : ℝ) + 1) ≤
      closedOllivierRicci G u v := by
  rw [closedOllivierRicci_of_adj G huv]
  have h := closedNeighborEMD_le_three_mul_closedNeighborTVD G huv
  rw [closedNeighborTVD_of_adj_of_degree_le G huv hdeg] at h
  have hrew : 1 - 3 * (1 - ((commonNeighborCard G u v : ℝ) + 2) / ((G.degree v : ℝ) + 1)) =
      -2 + (3 * (commonNeighborCard G u v : ℝ) + 6) / ((G.degree v : ℝ) + 1) := by
    field_simp [show ((G.degree v : ℝ) + 1) ≠ 0 by positivity]; ring
  linarith

/-- Degree-overlap upper bound `closedOllivierRicci G u v ≤ (ℓ + 2) / (deg v + 1)`. -/
theorem closedOllivierRicci_upper_bound_of_degree_le {u v : V} (huv : G.Adj u v)
    (hdeg : G.degree u ≤ G.degree v) :
    closedOllivierRicci G u v ≤ ((commonNeighborCard G u v : ℝ) + 2) / ((G.degree v : ℝ) + 1) := by
  rw [closedOllivierRicci_of_adj G huv]
  have h := closedNeighborTVD_le_closedNeighborEMD G huv
  rw [closedNeighborTVD_of_adj_of_degree_le G huv hdeg] at h; linarith

/-! #### Exact Short-Cycle-Free Formula -/

/-- If no cycle of length at most `5` contains `s(u, v)`, then `u` and `v` share no neighbor. -/
theorem commonNeighborCard_eq_zero_of_no_short_cycle {u v : V} (huv : G.Adj u v)
    (hno5 : ∀ ⦃w : V⦄ (p : G.Walk w w), p.IsCycle → p.length ≤ 5 → s(u, v) ∉ p.edges) :
    commonNeighborCard G u v = 0 := by
  rw [commonNeighborCard_eq_zero_iff]
  rintro w ⟨huw, hvw⟩
  let c : G.Walk u u := .cons huv (.cons hvw (.cons huw.symm .nil))
  have hc : c.IsCycle := by
    rw [_root_.SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨by simp [c, _root_.SimpleGraph.Walk.isPath_def, hvw.ne, huv.ne.symm, huw.ne.symm],
      by simp [c]⟩
  exact hno5 c hc (by simp [c]) (by simp [c])

/-- If no cycle of length at most `5` contains `s(u, v)`, every `x ∈ exclNeighborFinset G u v`
and `y ∈ exclNeighborFinset G v u` sit at shortest-path distance `3`. -/
theorem dist_eq_three_of_mem_exclNeighborFinset_of_no_short_cycle {u v : V} (huv : G.Adj u v)
    (hno5 : ∀ ⦃w : V⦄ (p : G.Walk w w), p.IsCycle → p.length ≤ 5 → s(u, v) ∉ p.edges) :
    ∀ x ∈ exclNeighborFinset G u v, ∀ y ∈ exclNeighborFinset G v u, G.dist x y = 3 := by
  intro x hx y hy
  obtain ⟨hux, hnvx, hxv⟩ := (mem_exclNeighborFinset_of_adj G huv).1 hx
  obtain ⟨hvy, hnuy, hyu⟩ := (mem_exclNeighborFinset_of_adj G huv.symm).1 hy
  have hxL := adj_mem_closedNeighborFinset G hux
  have hyR := adj_mem_closedNeighborFinset G hvy
  have hxy_ne : x ≠ y := fun h ↦ hnvx (h ▸ hvy)
  have hle3 := dist_le_three_of_mem_closedNeighborFinset G huv hxL hyR
  have hreach := reachable_of_mem_closedNeighborFinset G huv hxL hyR
  have hnot_adj : ¬ G.Adj x y := fun hxy ↦ by
    let c₄ : G.Walk u u := .cons huv (.cons hvy (.cons hxy.symm (.cons hux.symm .nil)))
    have hc₄ : c₄.IsCycle := by
      rw [_root_.SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
      exact ⟨by
        simp [c₄, _root_.SimpleGraph.Walk.isPath_def, hvy.ne, hxv.symm, huv.ne.symm, hxy_ne.symm,
          hyu, hux.ne.symm], by simp [c₄]⟩
    exact hno5 c₄ hc₄ (by simp [c₄]) (by simp [c₄])
  have hgt1 : 1 < G.dist x y := hreach.one_lt_dist_of_ne_of_not_adj hxy_ne hnot_adj
  have hne2 : G.dist x y ≠ 2 := fun hd2 ↦ by
    have hed2 : G.edist x y = 2 := by rw [← hreach.coe_dist_eq_edist, hd2]; rfl
    obtain ⟨_, _, ⟨z, hz⟩⟩ := G.edist_eq_two_iff.1 hed2
    obtain ⟨hxz, hyz⟩ := G.mem_commonNeighbors.1 hz
    have hzu : z ≠ u := fun h ↦ hnuy (h ▸ hyz.symm)
    have hzv : z ≠ v := fun h ↦ hnvx (h ▸ hxz.symm)
    let c₅ : G.Walk u u :=
      .cons huv (.cons hvy (.cons hyz (.cons hxz.symm (.cons hux.symm .nil))))
    have hc₅ : c₅.IsCycle := by
      rw [_root_.SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
      exact ⟨by
        simp [c₅, _root_.SimpleGraph.Walk.isPath_def, hvy.ne, hzv.symm, hxv.symm, huv.ne.symm,
          hyz.ne, hxy_ne.symm, hyu, hxz.ne.symm, hzu, hux.ne.symm], by simp [c₅]⟩
    exact hno5 c₅ hc₅ (by simp [c₅]) (by simp [c₅])
  omega

private lemma closedNeighborEMD_of_degree_le_of_dist_three {u v : V}
    (huv : G.Adj u v) (hdeg : G.degree u ≤ G.degree v)
    (hcn : commonNeighborCard G u v = 0)
    (hdist3 : ∀ x ∈ exclNeighborFinset G u v, ∀ y ∈ exclNeighborFinset G v u, G.dist x y = 3) :
    closedNeighborEMD G u v = 3 - 3 / ((G.degree u : ℝ) + 1) - 3 / ((G.degree v : ℝ) + 1) := by
  classical
  have hmem : ∀ {a b : V}, G.Adj a b → commonNeighborCard G a b = 0 →
      ∀ x ∈ closedNeighborFinset G a, x = a ∨ x = b ∨ x ∈ exclNeighborFinset G a b :=
    fun {a b} hab hcab x hx ↦ by
      by_cases hxa : x = a; · exact Or.inl hxa
      by_cases hxb : x = b; · exact Or.inr (Or.inl hxb)
      refine Or.inr (Or.inr ((mem_exclNeighborFinset_of_adj G hab).2 ⟨?_, ?_, hxb⟩))
      · exact ((mem_closedNeighborFinset G).1 hx).resolve_left hxa
      · exact fun hbx ↦ (commonNeighborCard_eq_zero_iff G a b).1 hcab x
          ⟨((mem_closedNeighborFinset G).1 hx).resolve_left hxa, hbx⟩
  have hmemL := hmem huv hcn
  have hmemR : ∀ y ∈ closedNeighborFinset G v, y = u ∨ y = v ∨ y ∈ exclNeighborFinset G v u :=
    fun y hy ↦ by
      rcases hmem huv.symm (by rwa [commonNeighborCard_comm]) y hy with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  have hdeg_pos : ∀ {a b : V}, G.Adj a b → 1 ≤ G.degree a := fun hab ↦
    Finset.card_pos.2 ⟨_, (G.mem_neighborFinset _ _).2 hab⟩
  have hpart : ∀ {a b : V}, G.Adj a b → commonNeighborCard G a b = 0 →
      closedNeighborFinset G a = insert a (insert b (exclNeighborFinset G a b)) :=
    fun {a b} hab hcab ↦ by
      ext x; simp only [Finset.mem_insert]; refine ⟨hmem hab hcab x, ?_⟩
      rintro (hxa | hxb | hx)
      · rw [hxa]; exact self_mem_closedNeighborFinset G a
      · rw [hxb]; exact adj_mem_closedNeighborFinset G hab
      · exact adj_mem_closedNeighborFinset G ((mem_exclNeighborFinset_of_adj G hab).1 hx).1
  have hpartL := hpart huv hcn
  have hpartR : closedNeighborFinset G v = insert u (insert v (exclNeighborFinset G v u)) := by
    rw [hpart huv.symm (by rwa [commonNeighborCard_comm]), Finset.insert_comm]
  let α : V → ℝ := fun x ↦ if x = u then 1 / 2 else if x = v then -1 / 2 else 3 / 2
  let β : V → ℝ := fun y ↦ if y = u then -1 / 2 else if y = v then 1 / 2 else 3 / 2
  have hpot : ∀ (x : closedNeighborFinset G u) (y : closedNeighborFinset G v),
      α x.1 + β y.1 ≤ (G.dist x.1 y.1 : ℝ) ∧
        ((x.1 = v ∧ y.1 = u) ∨ α x.1 + β y.1 = (G.dist x.1 y.1 : ℝ)) := fun x y ↦ by
    rcases hmemL x.1 x.2 with hx1 | hx1 | hx1 <;> rcases hmemR y.1 y.2 with hy1 | hy1 | hy1
    · rw [hx1, hy1]; simp [α, β, huv.ne]; norm_num
    · rw [hx1, hy1, _root_.SimpleGraph.dist_eq_one_iff_adj.2 huv]
      simp [α, β, huv.ne, huv.ne.symm]; norm_num
    · obtain ⟨hvy, hnuy, hyu⟩ := (mem_exclNeighborFinset_of_adj G huv.symm).1 hy1
      have hd : G.dist u y.1 = 2 := le_antisymm
        ((G.dist_le (.cons huv (.cons hvy .nil))).trans (by simp))
        ((huv.reachable.trans hvy.reachable).one_lt_dist_of_ne_of_not_adj hyu.symm hnuy)
      rw [hx1, hd]; simp [α, β, hyu, hvy.ne.symm]; norm_num
    · rw [hx1, hy1, _root_.SimpleGraph.dist_eq_one_iff_adj.2 huv.symm]
      simp [α, β, huv.ne.symm]
    · rw [hx1, hy1]; simp [α, β, huv.ne.symm]; norm_num
    · obtain ⟨hvy, _, hyu⟩ := (mem_exclNeighborFinset_of_adj G huv.symm).1 hy1
      rw [hx1, _root_.SimpleGraph.dist_eq_one_iff_adj.2 hvy]
      simp [α, β, huv.ne.symm, hyu, hvy.ne.symm]; norm_num
    · obtain ⟨hux, _, hxv⟩ := (mem_exclNeighborFinset_of_adj G huv).1 hx1
      rw [hy1, _root_.SimpleGraph.dist_comm, _root_.SimpleGraph.dist_eq_one_iff_adj.2 hux]
      simp [α, β, hux.ne.symm, hxv]; norm_num
    · obtain ⟨hux, hnvx, hxv⟩ := (mem_exclNeighborFinset_of_adj G huv).1 hx1
      have hd : G.dist x.1 v = 2 := le_antisymm
        ((G.dist_le (.cons hux.symm (.cons huv .nil))).trans (by simp))
        ((hux.symm.reachable.trans huv.reachable).one_lt_dist_of_ne_of_not_adj hxv
          (fun h ↦ hnvx h.symm))
      rw [hy1, hd]; simp [α, β, hux.ne.symm, hxv, huv.ne.symm]; norm_num
    · obtain ⟨hux, _, hxv⟩ := (mem_exclNeighborFinset_of_adj G huv).1 hx1
      obtain ⟨hvy, _, hyu⟩ := (mem_exclNeighborFinset_of_adj G huv.symm).1 hy1
      rw [hdist3 x.1 hx1 y.1 hy1]; simp [α, β, hux.ne.symm, hxv, hyu, hvy.ne.symm]
  have hu_notL : u ∉ insert v (exclNeighborFinset G u v) := by
    simp [huv.ne, mem_exclNeighborFinset_of_adj G huv]
  have hv_notL : v ∉ exclNeighborFinset G u v := by simp [mem_exclNeighborFinset_of_adj G huv]
  have hu_notR : u ∉ insert v (exclNeighborFinset G v u) := by
    simp [huv.ne, mem_exclNeighborFinset_of_adj G huv.symm]
  have hv_notR : v ∉ exclNeighborFinset G v u := by
    simp [mem_exclNeighborFinset_of_adj G huv.symm]
  have hcardL : ((exclNeighborFinset G u v).card : ℝ) = (G.degree u : ℝ) - 1 := by
    rw [card_exclNeighborFinset_of_adj G huv, hcn, Nat.sub_zero,
      Nat.cast_sub (hdeg_pos huv), Nat.cast_one]
  have hcardR : ((exclNeighborFinset G v u).card : ℝ) = (G.degree v : ℝ) - 1 := by
    rw [card_exclNeighborFinset_of_adj G huv.symm, commonNeighborCard_comm, hcn, Nat.sub_zero,
      Nat.cast_sub (hdeg_pos huv.symm), Nat.cast_one]
  have hsum_αβ : ∀ B : TauCeti.TransportMatrix
      (closedNeighborUniformSubPMF G u) (closedNeighborUniformSubPMF G v),
      (∑ q : closedNeighborFinset G u × closedNeighborFinset G v,
        (α q.1.1 + β q.2.1) * B.toRealFun q) =
      3 - 3 / ((G.degree u : ℝ) + 1) - 3 / ((G.degree v : ℝ) + 1) := fun B ↦ by
    rw [Fintype.sum_prod_type]
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, B.sum_toRealFun_row,
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun x y ↦ β y.1 * B.toRealFun (x, y)),
      ← Finset.mul_sum, B.sum_toRealFun_col, closedNeighborUniformSubPMF_toReal]
    rw [Finset.sum_coe_sort (closedNeighborFinset G u) (fun x ↦ α x * ((G.degree u : ℝ) + 1)⁻¹),
      Finset.sum_coe_sort (closedNeighborFinset G v) (fun y ↦ β y * ((G.degree v : ℝ) + 1)⁻¹),
      ← Finset.sum_mul, ← Finset.sum_mul]
    have hsα : ∑ x ∈ closedNeighborFinset G u, α x = (3 / 2) * ((G.degree u : ℝ) - 1) := by
      rw [hpartL, Finset.sum_insert hu_notL, Finset.sum_insert hv_notL,
        Finset.sum_congr rfl (g := fun _ ↦ (3 / 2 : ℝ)) (fun x hx ↦ by
          obtain ⟨hux, _, hxv⟩ := (mem_exclNeighborFinset_of_adj G huv).1 hx
          simp [α, hux.ne.symm, hxv]), Finset.sum_const, nsmul_eq_mul, hcardL]
      simp [α, huv.ne.symm]; ring
    have hsβ : ∑ y ∈ closedNeighborFinset G v, β y = (3 / 2) * ((G.degree v : ℝ) - 1) := by
      rw [hpartR, Finset.sum_insert hu_notR, Finset.sum_insert hv_notR,
        Finset.sum_congr rfl (g := fun _ ↦ (3 / 2 : ℝ)) (fun y hy ↦ by
          obtain ⟨hvy, _, hyu⟩ := (mem_exclNeighborFinset_of_adj G huv.symm).1 hy
          simp [β, hyu, hvy.ne.symm]), Finset.sum_const, nsmul_eq_mul, hcardR]
      simp [β, huv.ne.symm]; ring
    rw [hsα, hsβ]; field_simp [show ((G.degree u : ℝ) + 1) ≠ 0 by positivity,
      show ((G.degree v : ℝ) + 1) ≠ 0 by positivity]; ring
  apply le_antisymm
  · let pu : ℝ := ((G.degree u : ℝ) + 1)⁻¹; let pv : ℝ := ((G.degree v : ℝ) + 1)⁻¹
    have hp_le : pv ≤ pu :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hdeg 1)
    by_cases hdv1 : G.degree v ≤ 1
    · have hdu1 : G.degree u = 1 := le_antisymm (hdeg.trans hdv1) (hdeg_pos huv)
      have hdv_eq : G.degree v = 1 := le_antisymm hdv1 (hdeg_pos huv.symm)
      have htvd0 : closedNeighborTVD G u v = 0 := by
        rw [closedNeighborTVD_of_adj_of_degree_le G huv hdeg, hcn, hdv_eq]; norm_num
      exact ((closedNeighborEMD_le_three_mul_closedNeighborTVD G huv).trans_eq
        (by rw [htvd0, mul_zero])).trans_eq (by rw [hdu1, hdv_eq]; norm_num)
    · have hdv_gt1 : (0 : ℝ) < (G.degree v : ℝ) - 1 := by
        have : (2 : ℝ) ≤ G.degree v := by exact_mod_cast (by omega : 2 ≤ G.degree v)
        linarith
      let rem : V → ℝ := fun x ↦ if x = u ∨ x = v then pu - pv else pu
      let g : V → V → ℝ := fun x y ↦ if y = u then (if x = u then pv else 0)
        else if y = v then (if x = v then pv else 0) else rem x / ((G.degree v : ℝ) - 1)
      let f : closedNeighborFinset G u × closedNeighborFinset G v → ℝ := fun q ↦ g q.1.1 q.2.1
      have hf : f ∈ TauCeti.RealPlans (closedNeighborUniformSubPMF G u)
          (closedNeighborUniformSubPMF G v) := by
        refine ⟨fun q ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
        · dsimp only [f, g, rem]; split_ifs <;> positivity
        · rw [closedNeighborUniformSubPMF_toReal,
            Finset.sum_coe_sort (closedNeighborFinset G v) (fun y ↦ g x.1 y),
            hpartR, Finset.sum_insert hu_notR, Finset.sum_insert hv_notR]
          have hex_sum : ∑ y ∈ exclNeighborFinset G v u, g x.1 y = rem x.1 := by
            rw [Finset.sum_congr rfl (g := fun _ ↦ rem x.1 / ((G.degree v : ℝ) - 1)) (fun y hy ↦ by
                obtain ⟨hvy, _, hyu⟩ := (mem_exclNeighborFinset_of_adj G huv.symm).1 hy
                simp [g, hyu, hvy.ne.symm]), Finset.sum_const, nsmul_eq_mul, hcardR,
              mul_div_cancel₀ _ hdv_gt1.ne']
          rw [hex_sum]
          rcases hmemL x.1 x.2 with hx1 | hx1 | hx1
          · simp [g, rem, hx1, huv.ne, huv.ne.symm, pu]
          · simp [g, rem, hx1, huv.ne.symm, pu]
          · obtain ⟨hux, _, hxv⟩ := (mem_exclNeighborFinset_of_adj G huv).1 hx1
            simp [g, rem, hux.ne.symm, hxv, pu]
        · rw [closedNeighborUniformSubPMF_toReal,
            Finset.sum_coe_sort (closedNeighborFinset G u) (fun x ↦ g x y.1),
            hpartL, Finset.sum_insert hu_notL, Finset.sum_insert hv_notL]
          rcases hmemR y.1 y.2 with hy1 | hy1 | hy1
          · rw [hy1, Finset.sum_eq_zero (fun x hx ↦ by
              simp [g, ((mem_exclNeighborFinset_of_adj G huv).1 hx).1.ne.symm])]
            simp [g, huv.ne.symm, pv]
          · rw [hy1, Finset.sum_eq_zero (fun x hx ↦ by
              simp [g, huv.ne.symm, ((mem_exclNeighborFinset_of_adj G huv).1 hx).2.2])]
            simp [g, huv.ne, huv.ne.symm, pv]
          · obtain ⟨hvy, _, hyu⟩ := (mem_exclNeighborFinset_of_adj G huv.symm).1 hy1
            rw [Finset.sum_congr rfl (g := fun _ ↦ pu / ((G.degree v : ℝ) - 1)) (fun x hx ↦ by
                obtain ⟨hux, _, hxv⟩ := (mem_exclNeighborFinset_of_adj G huv).1 hx
                simp [g, rem, hyu, hvy.ne.symm, hux.ne.symm, hxv]),
              Finset.sum_const, nsmul_eq_mul, hcardL]
            simp [g, rem, hyu, hvy.ne.symm]
            dsimp only [pu, pv]
            field_simp [show ((G.degree u : ℝ) + 1) ≠ 0 by positivity,
              show ((G.degree v : ℝ) + 1) ≠ 0 by positivity, hdv_gt1.ne']; ring
      refine (bipartiteEMD_le_cost _ _ _ (TauCeti.TransportMatrix.ofRealFun hf)).trans_eq ?_
      rw [← hsum_αβ (TauCeti.TransportMatrix.ofRealFun hf), TauCeti.TransportMatrix.cost_def]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rcases (hpot q.1 q.2).2 with ⟨hxv, hyu⟩ | heq
      · rw [TauCeti.TransportMatrix.toRealFun_ofRealFun]; dsimp only [f, g]
        simp only [hxv, hyu, ↓reduceIte, huv.ne.symm, mul_zero]
      · rw [heq]
  · obtain ⟨A, hA⟩ := exists_transportMatrix_cost_eq_bipartiteEMD
      (fun p : closedNeighborFinset G u × closedNeighborFinset G v ↦ (G.dist p.1.1 p.2.1 : ℝ))
      (closedNeighborUniformSubPMF G u) (closedNeighborUniformSubPMF G v)
    rw [closedNeighborEMD, ← hA, ← hsum_αβ A, A.cost_def]
    exact Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (hpot q.1 q.2).1
      (A.toRealFun_nonneg q)

/-- **Exact short-cycle-free closed-neighborhood Ollivier–Ricci curvature formula**: if `G.Adj u v`
and no cycle of length at most `5` contains `s(u, v)`, then
`closedOllivierRicci G u v = -2 + 3 / (deg u + 1) + 3 / (deg v + 1)`. -/
theorem closedOllivierRicci_of_no_short_cycle {u v : V} (huv : G.Adj u v)
    (hno5 : ∀ ⦃w : V⦄ (p : G.Walk w w), p.IsCycle → p.length ≤ 5 → s(u, v) ∉ p.edges) :
    closedOllivierRicci G u v =
      -2 + 3 / ((G.degree u : ℝ) + 1) + 3 / ((G.degree v : ℝ) + 1) := by
  have haux : ∀ {a b : V}, G.Adj a b → G.degree a ≤ G.degree b →
      (∀ ⦃w : V⦄ (p : G.Walk w w), p.IsCycle → p.length ≤ 5 → s(a, b) ∉ p.edges) →
      closedOllivierRicci G a b =
        -2 + 3 / ((G.degree a : ℝ) + 1) + 3 / ((G.degree b : ℝ) + 1) := fun hab hdeg hno ↦ by
    rw [closedOllivierRicci_of_adj G hab, closedNeighborEMD_of_degree_le_of_dist_three G hab hdeg
      (commonNeighborCard_eq_zero_of_no_short_cycle G hab hno)
      (dist_eq_three_of_mem_exclNeighborFinset_of_no_short_cycle G hab hno)]; ring
  rcases le_total (G.degree u) (G.degree v) with hdeg | hdeg
  · exact haux huv hdeg hno5
  · rw [closedOllivierRicci_comm, haux huv.symm hdeg (by simpa [Sym2.eq_swap] using hno5)]; ring

/-- Exact closed-neighborhood Ollivier–Ricci curvature on every edge of an acyclic graph. -/
theorem closedOllivierRicci_of_isAcyclic (hacyc : G.IsAcyclic) {u v : V} (huv : G.Adj u v) :
    closedOllivierRicci G u v = -2 + 3 / ((G.degree u : ℝ) + 1) + 3 / ((G.degree v : ℝ) + 1) :=
  closedOllivierRicci_of_no_short_cycle G huv fun _ p hp _ _ ↦ hacyc p hp

end TVDAndGirth

end PaperLib.SimpleGraph
