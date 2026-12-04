/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatrixTree.OutArborescence

/-!
# Directed Incidence-Weight Factorization and Out-Arborescence Reachability

Extends `PaperLib.Combinatorics.MatrixTree.OutArborescence` with the vertex-edge directed
incidence matrix (`DirectedMultigraph.incidenceMatrix`), target-weighted edge-vertex matrix
(`DirectedMultigraph.targetWeightMatrix`), the factorization
`G.incidenceMatrix R * G.targetWeightMatrix w = G.inLaplacianMatrix w`, simplified diagonal and
off-diagonal entry formulas for `inLaplacianMatrix`, the tree-and-reachability characterization of
out-arborescences (`isOutArborescence_iff_isTree_and_reaches`), and arc-endpoint mutual
reachability (`mutuallyReachable_src_tgt_iff_reaches_tgt_src`), all proved under standard Lean
axioms.

## Main declarations

- `DirectedMultigraph.inLaplacianMatrix_apply_self_of_isLoopless`,
  `DirectedMultigraph.inLaplacianMatrix_apply_of_ne`: diagonal formula for loopless graphs and
  off-diagonal entry formula for `inLaplacianMatrix`.
- `DirectedMultigraph.incidenceMatrix`, `DirectedMultigraph.incidenceMatrix_def`,
  `DirectedMultigraph.incidenceMatrix_apply`, `DirectedMultigraph.targetWeightMatrix`,
  `DirectedMultigraph.targetWeightMatrix_def`, `DirectedMultigraph.targetWeightMatrix_apply`,
  `DirectedMultigraph.incidenceMatrix_mul_targetWeightMatrix`: directed incidence matrix `M`,
  target-weighted matrix `W`, and the factorization `M * W = L^in`.
- `DirectedMultigraph.isOutArborescence_iff_isTree_and_reaches`: characterization of `r`-rooted
  out-arborescences via underlying undirected trees and reachability from `r`.
- `DirectedMultigraph.mutuallyReachable_src_tgt_iff_reaches_tgt_src`: an arc's endpoints are
  mutually reachable if and only if its target reaches its source.
- `DirectedMultigraph.witness_fin_three_incidenceFactorization`: non-vacuity witness on `Fin 3`.
-/

public section

open scoped BigOperators Matrix

namespace DirectedMultigraph

/-! ### Incoming Laplacian Entry Formulas and Incidence-Weight Factorization -/

section IncidenceAndFactorization

variable {V E R : Type*}

/-- For a loopless directed multigraph `G`, the diagonal entry `G.inLaplacianMatrix w v v` is the
sum of weights of all edges incoming to `v`. -/
theorem inLaplacianMatrix_apply_self_of_isLoopless [Fintype E] [DecidableEq V] [CommRing R]
    {G : DirectedMultigraph V E} (hG : G.IsLoopless) (w : E → R) (v : V) :
    G.inLaplacianMatrix w v v = ∑ e ∈ G.inEdges v, w e := by
  rw [inLaplacianMatrix_apply]
  have hempty : (G.inEdges v).filter (fun e ↦ G.src e = v) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e he hsrc
    exact hG e (hsrc.trans ((G.mem_inEdges v e).mp he).symm)
  simp only [↓reduceIte, hempty, Finset.sum_empty, sub_zero]

/-- For distinct vertices `u ≠ v`, `G.inLaplacianMatrix w u v` is minus the sum of weights of edges
from `u` to `v`. -/
theorem inLaplacianMatrix_apply_of_ne [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) {u v : V} (huv : u ≠ v) :
    G.inLaplacianMatrix w u v = -∑ e ∈ (G.inEdges v).filter (fun e ↦ G.src e = u), w e := by
  rw [inLaplacianMatrix_apply]
  simp only [huv, ↓reduceIte, zero_sub]

/-- Directed vertex-edge incidence matrix of `G` over `R`: entry `(v, e)` is `1` if `G.tgt e = v`
minus `1` if `G.src e = v` (and `0` for loops). -/
def incidenceMatrix [DecidableEq V] (G : DirectedMultigraph V E)
    (R : Type*) [CommRing R] : Matrix V E R :=
  Matrix.of fun v e ↦ (if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0)

/-- Definitional expansion of `DirectedMultigraph.incidenceMatrix`. -/
theorem incidenceMatrix_def [DecidableEq V] (G : DirectedMultigraph V E)
    (R : Type*) [CommRing R] :
    G.incidenceMatrix R =
      Matrix.of fun v e ↦ (if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0) := by
  rfl

@[simp, grind =]
theorem incidenceMatrix_apply [DecidableEq V] (G : DirectedMultigraph V E)
    (R : Type*) [CommRing R] (v : V) (e : E) :
    G.incidenceMatrix R v e = (if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0) := by
  rfl

/-- Target-weighted edge-vertex incidence matrix of `G` with weights `w : E → R`: entry `(e, v)`
is `w e` if `G.tgt e = v` and `0` otherwise. -/
def targetWeightMatrix [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) : Matrix E V R :=
  Matrix.of fun e v ↦ if G.tgt e = v then w e else 0

/-- Definitional expansion of `DirectedMultigraph.targetWeightMatrix`. -/
theorem targetWeightMatrix_def [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) :
    G.targetWeightMatrix w = Matrix.of fun e v ↦ if G.tgt e = v then w e else 0 := by rfl

@[simp, grind =]
theorem targetWeightMatrix_apply [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (e : E) (v : V) :
    G.targetWeightMatrix w e v = if G.tgt e = v then w e else 0 := by rfl

/-- The weighted incoming Laplacian factors as the product of the directed incidence matrix and the
target-weighted edge-vertex matrix: `G.incidenceMatrix R * G.targetWeightMatrix w =
G.inLaplacianMatrix w`. -/
theorem incidenceMatrix_mul_targetWeightMatrix [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) :
    G.incidenceMatrix R * G.targetWeightMatrix w = G.inLaplacianMatrix w := by
  ext u v
  rw [Matrix.mul_apply, inLaplacianMatrix_apply]
  have hterm : ∀ e : E, G.incidenceMatrix R u e * G.targetWeightMatrix w e v =
      if G.tgt e = v then
        (if u = v then w e else 0) - (if G.src e = u then w e else 0)
      else 0 := fun e ↦ by
    rw [incidenceMatrix_apply, targetWeightMatrix_apply]
    by_cases ht : G.tgt e = v
    · subst ht
      simp only [ite_true]
      by_cases huv : u = G.tgt e
      · subst huv
        by_cases hs : G.src e = G.tgt e <;> simp [hs]
      · have hne : G.tgt e ≠ u := Ne.symm huv
        by_cases hs : G.src e = u <;> simp [huv, hne, hs]
    · simp [ht]
  simp_rw [hterm]
  rw [← Finset.sum_filter, ← inEdges_def, Finset.sum_sub_distrib]
  congr 1
  · by_cases huv : u = v <;> simp [huv]
  · rw [Finset.sum_filter]

end IncidenceAndFactorization

/-! ### Tree-and-Reachability Characterization and Arc Mutual Reachability -/

section Reachability

variable {V E : Type*}

/-- An edge set `T` is an `r`-rooted out-arborescence of `G` if and only if its underlying
undirected graph `G.restrictGraph T` is a tree and `r` reaches every vertex along `T`. -/
theorem isOutArborescence_iff_isTree_and_reaches (G : DirectedMultigraph V E) (r : V)
    (T : Finset E) :
    G.IsOutArborescence r T ↔ (G.restrictGraph T).IsTree ∧ ∀ v : V, G.ReachesIn T r v := by
  rw [isOutArborescence_iff_reverse, isInArborescence_iff_isTree_and_reaches,
    restrictGraph_reverse]
  simp only [reachesIn_reverse_iff]

/-- The endpoints of an arc `e` are mutually reachable in `G` if and only if `G.tgt e` reaches
`G.src e` in `G`. -/
theorem mutuallyReachable_src_tgt_iff_reaches_tgt_src (G : DirectedMultigraph V E) (e : E) :
    G.MutuallyReachable (G.src e) (G.tgt e) ↔ G.Reaches (G.tgt e) (G.src e) :=
  ⟨fun h ↦ ((G.mutuallyReachable_def _ _).mp h).2,
    fun h ↦ (G.mutuallyReachable_def _ _).mpr ⟨Reaches.single e, h⟩⟩

end Reachability

/-! ### Three-Vertex Non-Vacuity Witness -/

section Witnesses

/-- Three-vertex DAG witness on `Fin 3` (`0 : 0 → 1`, `1 : 0 → 2`, `2 : 1 → 2`) over any
commutative ring `R`: verifies looplessness, the incidence-weight factorization of
`inLaplacianMatrix`, diagonal and off-diagonal Laplacian entry formulas, the tree-and-reachability
out-arborescence characterization, and absence of mutual reachability across arc `2 : 1 → 2`. -/
theorem witness_fin_three_incidenceFactorization (R : Type*) [CommRing R] (w : Fin 3 → R) :
    let G : DirectedMultigraph (Fin 3) (Fin 3) := ⟨![0, 0, 1], ![1, 2, 2]⟩
    G.IsLoopless ∧
    G.incidenceMatrix R * G.targetWeightMatrix w = G.inLaplacianMatrix w ∧
    G.inLaplacianMatrix w 1 1 = w 0 ∧
    G.inLaplacianMatrix w 2 2 = w 1 + w 2 ∧
    G.inLaplacianMatrix w 1 2 = -w 2 ∧
    G.IsOutArborescence 0 {0, 1} ∧
    ((G.restrictGraph {0, 1}).IsTree ∧ ∀ v : Fin 3, G.ReachesIn {0, 1} 0 v) ∧
    ¬ G.MutuallyReachable 1 2 := by
  intro G
  have hloopless : G.IsLoopless := fun e ↦ by fin_cases e <;> decide
  have h11 : G.inLaplacianMatrix w 1 1 = w 0 := by
    rw [inLaplacianMatrix_apply_self_of_isLoopless hloopless w 1]
    have hin : G.inEdges 1 = {0} := by
      ext e
      fin_cases e <;> simp [mem_inEdges, G]
    rw [hin, Finset.sum_singleton]
  have h22 : G.inLaplacianMatrix w 2 2 = w 1 + w 2 := by
    rw [inLaplacianMatrix_apply_self_of_isLoopless hloopless w 2]
    have hin : G.inEdges 2 = {1, 2} := by
      ext e
      fin_cases e <;> simp [mem_inEdges, G]
    rw [hin, Finset.sum_pair (by decide)]
  have h12 : G.inLaplacianMatrix w 1 2 = -w 2 := by
    rw [inLaplacianMatrix_apply_of_ne G w (by decide)]
    have hfilt : (G.inEdges 2).filter (fun e ↦ G.src e = 1) = {2} := by
      ext e
      fin_cases e <;> simp [mem_inEdges, G]
    rw [hfilt, Finset.sum_singleton]
  have harb : G.IsOutArborescence 0 {0, 1} := by
    rw [isOutArborescence_def]
    refine ⟨fun e he ↦ ?_, fun v hv ↦ ?_, fun v ↦ ?_⟩
    · rcases Finset.mem_insert.mp he with rfl | h1
      · decide
      · rw [Finset.mem_singleton.mp h1]; decide
    · fin_cases v
      · exact absurd rfl hv
      · exact ⟨0, ⟨by simp, rfl⟩, fun e ⟨he, ht⟩ ↦ by
          rcases Finset.mem_insert.mp he with rfl | h1
          · rfl
          · rw [Finset.mem_singleton.mp h1] at ht; exact absurd ht (by decide)⟩
      · exact ⟨1, ⟨by simp, rfl⟩, fun e ⟨he, ht⟩ ↦ by
          rcases Finset.mem_insert.mp he with rfl | h1
          · exact absurd ht (by decide)
          · exact Finset.mem_singleton.mp h1⟩
    · fin_cases v
      · exact ReachesIn.refl G {0, 1} 0
      · exact ReachesIn.single (G := G) (e := 0) (by simp)
      · exact ReachesIn.single (G := G) (e := 1) (by simp)
  have htree := (G.isOutArborescence_iff_isTree_and_reaches 0 {0, 1}).mp harb
  have hno2 : ∀ v : Fin 3, G.Reaches 2 v → v = 2 := fun v hv ↦ by
    rw [reaches_def] at hv
    induction hv with
    | refl => rfl
    | @tail _ _ _ hbd ih =>
      obtain ⟨e, hs, _⟩ := (G.toDigraph_adj _ _).mp hbd
      have hs2 : G.src e = 2 := hs.trans ih
      fin_cases e <;> exact absurd hs2 (by decide)
  have hnmr : ¬ G.MutuallyReachable 1 2 := fun h ↦ by
    have hrev := (G.mutuallyReachable_src_tgt_iff_reaches_tgt_src 2).mp h
    exact absurd (hno2 1 hrev) (by decide)
  exact ⟨hloopless, G.incidenceMatrix_mul_targetWeightMatrix w, h11, h22, h12, harb, htree, hnmr⟩

end Witnesses

end DirectedMultigraph
