/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.ConnectivityBounds
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh

/-!
# Laplacian Degree Bounds, Quadratic Spectral Regularity, and Complete-Graph Spectral Squeeze

This module establishes extremal degree bounds and spectral characterizations for the combinatorial
graph Laplacian `SimpleGraph.lapMatrix`, `SimpleGraph.algebraicConnectivity`, and
`SimpleGraph.maxLapEigenvalue` on finite simple graphs, building on
`PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh` and
`Mathlib.Combinatorics.SimpleGraph.Finite`:

1. **Squared-Laplacian diagonal & quadratic spectral regularity**: proves over any ring `R` that
   `(G.lapMatrix R ^ 2) v v = (G.degree v : R) ^ 2 + (G.degree v : R)`, deduces that
   `G.lapMatrix ℝ ^ 2 = A • G.lapMatrix ℝ` forces `(G.degree v : ℝ) = A - 1` on positive-degree
   vertices and regularity on nontrivial connected graphs, and exhibits the `Fin 3` single-edge
   witness showing positive degree and connectivity cannot be dropped.
2. **Grone–Merris lower bounds on `maxLapEigenvalue`**: proves edgeless, subsingleton, and subgraph
   monotonicity properties of `maxLapEigenvalue`, establishes the vertexwise Grone–Merris bound
   `(G.degree v : ℝ) + 1 ≤ G.maxLapEigenvalue` (`1 ≤ G.degree v`) and maximum-degree bounds for
   non-edgeless and nontrivial connected graphs, and proves sharpness on `Fin 1`.
3. **Fiedler upper bounds on `algebraicConnectivity`**: proves on any nontrivial finite vertex set
   that `(|V| - 1) * a(G) ≤ |V| * d_G(v)` and `a(G) ≤ (|V| / (|V| - 1)) * d_G(v)` for every vertex
   `v` as well as for `G.minDegree`.
4. **Complete-graph spectrum, spectral squeeze & `Fin 3` witness**: identifies
   `(⊤ : SimpleGraph V).lapMatrix ℝ = |V| • Matrix.centeringProj V` and `L(K_V)^2 = |V| L(K_V)`,
   characterizes `K_V` by the spectral squeeze `λ_max(G) = a(G)` on nontrivial connected graphs,
   and proves `a(P_3) < λ_max(P_3)`.

## Main declarations

- **Squared-Laplacian diagonal & quadratic spectral regularity**:
  `SimpleGraph.lapMatrix_sq_diag`, `SimpleGraph.degree_eq_sub_one_of_lapMatrix_sq_eq_smul`,
  `SimpleGraph.degree_eq_of_lapMatrix_sq_eq_smul`,
  `SimpleGraph.Connected.degree_eq_sub_one_of_lapMatrix_sq_eq_smul`,
  `SimpleGraph.Connected.isRegularOfDegree_of_lapMatrix_sq_eq_smul`,
  `SimpleGraph.Connected.exists_isRegularOfDegree_of_lapMatrix_sq_eq_smul`,
  `SimpleGraph.lapMatrix_sq_edge_fin_three_zero_one`.
- **Grone–Merris lower bounds**: `SimpleGraph.maxLapEigenvalue_bot`,
  `SimpleGraph.maxLapEigenvalue_of_subsingleton`, `SimpleGraph.maxLapEigenvalue_mono`,
  `SimpleGraph.degree_add_one_le_maxLapEigenvalue`,
  `SimpleGraph.maxDegree_add_one_le_maxLapEigenvalue_of_ne_bot`,
  `SimpleGraph.Connected.maxDegree_add_one_le_maxLapEigenvalue`,
  `SimpleGraph.connected_bot_fin_one_and_maxLapEigenvalue_lt`.
- **Fiedler upper bounds**: `SimpleGraph.mul_algebraicConnectivity_le_card_mul_degree`,
  `SimpleGraph.algebraicConnectivity_le_card_div_pred_mul_degree`,
  `SimpleGraph.mul_algebraicConnectivity_le_card_mul_minDegree`,
  `SimpleGraph.algebraicConnectivity_le_card_div_pred_mul_minDegree`.
- **Complete-graph Laplacian, spectral squeeze & `Fin 3` witness**:
  `SimpleGraph.lapMatrix_top_eq_card_smul_centeringProj`, `SimpleGraph.lapMatrix_top_sq`,
  `SimpleGraph.eq_top_of_ne_bot_of_maxLapEigenvalue_le_algebraicConnectivity`,
  `SimpleGraph.Connected.eq_top_iff_maxLapEigenvalue_eq_algebraicConnectivity`,
  `SimpleGraph.algebraicConnectivity_lt_maxLapEigenvalue_pathGraph_three`.
-/

public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Squared-Laplacian Diagonal and Quadratic Spectral Regularity -/

section SquaredLaplacianRegularity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Over any ring `R`, the `(v, v)` diagonal entry of `(G.lapMatrix R) ^ 2` equals
`(G.degree v : R) ^ 2 + (G.degree v : R)`. -/
theorem lapMatrix_sq_diag (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Ring R] (v : V) :
    (G.lapMatrix R ^ 2) v v = (G.degree v : R) ^ 2 + (G.degree v : R) := by
  rw [sq, Matrix.mul_apply,
    ← Finset.add_sum_erase Finset.univ (fun u ↦ G.lapMatrix R v u * G.lapMatrix R u v)
      (Finset.mem_univ v),
    ← sq]
  have hdiag : G.lapMatrix R v v = (G.degree v : R) := by
    simp [lapMatrix, degMatrix, adjMatrix_apply]
  rw [hdiag]
  congr 1
  have hoff :
      ∑ u ∈ Finset.univ.erase v, G.lapMatrix R v u * G.lapMatrix R u v =
        ∑ u : V, if G.Adj v u then (1 : R) else 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun u ↦ if G.Adj v u then (1 : R) else 0)
      (Finset.mem_univ v),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (G.loopless.irrefl v h)), zero_add]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hne : u ≠ v := (Finset.mem_erase.mp hu).1
    have hne' : v ≠ u := hne.symm
    simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply, hne, hne',
      ↓reduceIte, zero_sub, adjMatrix_apply, G.adj_comm u v]
    split_ifs <;> simp
  rw [hoff, ← G.degree_eq_sum_if_adj]

/-- If `G.lapMatrix ℝ ^ 2 = A • G.lapMatrix ℝ`, then every vertex `v` with `1 ≤ G.degree v`
satisfies `(G.degree v : ℝ) = A - 1`. -/
theorem degree_eq_sub_one_of_lapMatrix_sq_eq_smul (G : SimpleGraph V) [DecidableRel G.Adj]
    {A : ℝ} (hL : G.lapMatrix ℝ ^ 2 = A • G.lapMatrix ℝ) {v : V} (hv : 1 ≤ G.degree v) :
    (G.degree v : ℝ) = A - 1 := by
  have hentry := congr_fun (congr_fun hL v) v
  rw [G.lapMatrix_sq_diag ℝ v, Matrix.smul_apply, smul_eq_mul] at hentry
  have hdiag : G.lapMatrix ℝ v v = (G.degree v : ℝ) := by
    simp [lapMatrix, degMatrix, adjMatrix_apply]
  rw [hdiag] at hentry
  have hd_ne : (G.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : ((G.degree v : ℝ) - (A - 1)) * (G.degree v : ℝ) = 0 := by linear_combination hentry
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hd_ne)

/-- If `G.lapMatrix ℝ ^ 2 = A • G.lapMatrix ℝ`, then any two vertices `u, v` with positive degree
satisfy `G.degree u = G.degree v`. -/
theorem degree_eq_of_lapMatrix_sq_eq_smul (G : SimpleGraph V) [DecidableRel G.Adj] {A : ℝ}
    (hL : G.lapMatrix ℝ ^ 2 = A • G.lapMatrix ℝ) {u v : V} (hu : 1 ≤ G.degree u)
    (hv : 1 ≤ G.degree v) :
    G.degree u = G.degree v := by
  have hu' := G.degree_eq_sub_one_of_lapMatrix_sq_eq_smul hL hu
  have hv' := G.degree_eq_sub_one_of_lapMatrix_sq_eq_smul hL hv
  exact Nat.cast_injective (R := ℝ) (hu'.trans hv'.symm)

/-- On a connected graph on a nontrivial finite vertex set satisfying
`G.lapMatrix ℝ ^ 2 = A • G.lapMatrix ℝ`, every vertex `v` satisfies `(G.degree v : ℝ) = A - 1`. -/
theorem Connected.degree_eq_sub_one_of_lapMatrix_sq_eq_smul [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {A : ℝ}
    (hL : G.lapMatrix ℝ ^ 2 = A • G.lapMatrix ℝ) (v : V) :
    (G.degree v : ℝ) = A - 1 :=
  G.degree_eq_sub_one_of_lapMatrix_sq_eq_smul hL (hconn.preconnected.degree_pos_of_nontrivial v)

/-- On a connected graph on a nontrivial finite vertex set satisfying
`G.lapMatrix ℝ ^ 2 = A • G.lapMatrix ℝ`, `G` is regular of degree `G.degree v₀` for every vertex
`v₀ : V`. -/
theorem Connected.isRegularOfDegree_of_lapMatrix_sq_eq_smul [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {A : ℝ}
    (hL : G.lapMatrix ℝ ^ 2 = A • G.lapMatrix ℝ) (v₀ : V) :
    G.IsRegularOfDegree (G.degree v₀) :=
  fun v ↦ G.degree_eq_of_lapMatrix_sq_eq_smul hL
    (hconn.preconnected.degree_pos_of_nontrivial v)
    (hconn.preconnected.degree_pos_of_nontrivial v₀)

/-- On a connected graph on a nontrivial finite vertex set satisfying
`G.lapMatrix ℝ ^ 2 = A • G.lapMatrix ℝ`, there exists `d ≥ 1` with `(d : ℝ) = A - 1` such that
`G.IsRegularOfDegree d`. -/
theorem Connected.exists_isRegularOfDegree_of_lapMatrix_sq_eq_smul [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {A : ℝ}
    (hL : G.lapMatrix ℝ ^ 2 = A • G.lapMatrix ℝ) :
    ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) = A - 1 ∧ G.IsRegularOfDegree d := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  exact ⟨G.degree v₀, hconn.preconnected.degree_pos_of_nontrivial v₀,
    hconn.degree_eq_sub_one_of_lapMatrix_sq_eq_smul hL v₀,
    hconn.isRegularOfDegree_of_lapMatrix_sq_eq_smul hL v₀⟩

end SquaredLaplacianRegularity

/-- Sharpness witness on `Fin 3` for positive-degree and connectivity hypotheses in quadratic
Laplacian regularity: the single-edge graph `edge 0 1` on `Fin 3` (with isolated vertex `2`)
satisfies `(edge 0 1).lapMatrix ℝ ^ 2 = (2 : ℝ) • (edge 0 1).lapMatrix ℝ`, while
`(edge 0 1).degree 0 = 1` and `(edge 0 1).degree 2 = 0` (`1 ≠ 0`). -/
theorem lapMatrix_sq_edge_fin_three_zero_one :
    (edge (0 : Fin 3) 1).lapMatrix ℝ ^ 2 = (2 : ℝ) • (edge (0 : Fin 3) 1).lapMatrix ℝ ∧
      (edge (0 : Fin 3) 1).degree 0 = 1 ∧
      (edge (0 : Fin 3) 1).degree 2 = 0 ∧
      (edge (0 : Fin 3) 1).degree 0 ≠ (edge (0 : Fin 3) 1).degree 2 := by
  have hnb0 : (edge (0 : Fin 3) 1).neighborFinset 0 = {1} := by
    ext w; simp only [mem_neighborFinset, Finset.mem_singleton, edge_adj]
    fin_cases w <;> decide
  have hnb1 : (edge (0 : Fin 3) 1).neighborFinset 1 = {0} := by
    ext w; simp only [mem_neighborFinset, Finset.mem_singleton, edge_adj]
    fin_cases w <;> decide
  have hnb2 : (edge (0 : Fin 3) 1).neighborFinset 2 = ∅ := by
    ext w; simp only [mem_neighborFinset, Finset.notMem_empty, iff_false, edge_adj]
    fin_cases w <;> decide
  have hd0 : (edge (0 : Fin 3) 1).degree 0 = 1 := by
    rw [← card_neighborFinset_eq_degree, hnb0]; rfl
  have hd1 : (edge (0 : Fin 3) 1).degree 1 = 1 := by
    rw [← card_neighborFinset_eq_degree, hnb1]; rfl
  have hd2 : (edge (0 : Fin 3) 1).degree 2 = 0 := by
    rw [← card_neighborFinset_eq_degree, hnb2]; rfl
  refine ⟨?_, hd0, hd2, by omega⟩
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]
  have h2_eta : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, h2_eta, lapMatrix, Matrix.sub_apply, degMatrix,
      Matrix.diagonal_apply, adjMatrix_apply, edge_adj, hd0, hd1, hd2, ne_eq, not_true_eq_false,
      and_false, ↓reduceIte] <;>
    norm_num

/-! ### 2. Grone–Merris Lower Bounds on `SimpleGraph.maxLapEigenvalue` -/

section Helpers

private lemma Connected.ne_bot_of_nontrivial {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) : G ≠ ⊥ := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  rintro rfl
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact huv rfl
  | cons hadj _ => exact hadj

private lemma sum_incident_pairs_adj {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (c : ℝ) :
    (∑ u : V, ∑ w : V,
      ((if u = v ∧ G.Adj v w then c else 0) + (if w = v ∧ G.Adj u v then c else 0))) =
      2 * (G.degree v : ℝ) * c := by
  have hdeg_sum : (∑ w : V, if G.Adj v w then c else 0) = (G.degree v : ℝ) * c := by
    rw [G.degree_eq_sum_if_adj (R := ℝ) v, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
  have hleft :
      (∑ u : V, ∑ w : V, if u = v ∧ G.Adj v w then c else 0) = (G.degree v : ℝ) * c := by
    have h1 : ∀ u : V,
        (∑ w : V, if u = v ∧ G.Adj v w then c else 0) =
          if u = v then ∑ w : V, if G.Adj v w then c else 0 else 0 := fun u ↦ by
      by_cases huv : u = v <;> simp [huv]
    simp_rw [h1]
    rw [Finset.sum_ite_eq']
    simp [hdeg_sum]
  have hright :
      (∑ u : V, ∑ w : V, if w = v ∧ G.Adj u v then c else 0) = (G.degree v : ℝ) * c := by
    have h2 : ∀ u : V,
        (∑ w : V, if w = v ∧ G.Adj u v then c else 0) = if G.Adj v u then c else 0 := fun u ↦ by
      have hite : ∀ w : V,
          (if w = v ∧ G.Adj u v then c else 0) =
            if w = v then (if G.Adj u v then c else 0) else 0 := fun w ↦ by
        by_cases hwv : w = v <;> simp [hwv]
      simp_rw [hite]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      exact if_congr (G.adj_comm u v) rfl rfl
    simp_rw [h2]
    exact hdeg_sum
  simp_rw [Finset.sum_add_distrib]
  rw [hleft, hright]; ring

end Helpers

section GroneMerrisBounds

variable {V : Type*} [Fintype V]

/-- The edgeless graph `⊥` on any finite vertex set has maximum Laplacian eigenvalue `0`. -/
@[simp]
theorem maxLapEigenvalue_bot : (⊥ : SimpleGraph V).maxLapEigenvalue = 0 := by
  refine le_antisymm ?_ (maxLapEigenvalue_nonneg _)
  have h := maxLapEigenvalue_le_two_mul_of_forall_degree_le (⊥ : SimpleGraph V) (d := 0)
    (fun _ ↦ by simp)
  simpa using h

/-- On any subsingleton finite vertex set, `SimpleGraph.maxLapEigenvalue` equals `0`. -/
theorem maxLapEigenvalue_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.maxLapEigenvalue = 0 := by
  classical
  refine le_antisymm ?_ (maxLapEigenvalue_nonneg _)
  have h := maxLapEigenvalue_le_two_mul_of_forall_degree_le G (d := 0) (fun _ ↦ by simp)
  simpa using h

/-- Subgraph monotonicity of `SimpleGraph.maxLapEigenvalue`: adding edges can only increase the
maximum Laplacian eigenvalue. -/
theorem maxLapEigenvalue_mono {G H : SimpleGraph V} (hle : G ≤ H) :
    G.maxLapEigenvalue ≤ H.maxLapEigenvalue := by
  classical
  by_cases hne : Nonempty V
  · have hpos : 0 < Fintype.card V := Fintype.card_pos
    let hG := G.isHermitian_lapMatrix ℝ
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let i₀ : V := e ⟨0, hpos⟩
    let y : V → ℝ := ⇑(hG.eigenvectorBasis i₀)
    have hy1 : y ⬝ᵥ y = 1 := by
      have hnorm : ‖hG.eigenvectorBasis i₀‖ ^ 2 = 1 := by
        rw [hG.eigenvectorBasis.orthonormal.1 i₀, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, y, Real.norm_eq_abs, sq_abs] using hnorm
    have hymax : G.maxLapEigenvalue = y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) := by
      rw [hG.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hy1, mul_one,
        maxLapEigenvalue_def]
      simp [hpos, Matrix.IsHermitian.eigenvalues, i₀, e]
    have hquad_le : y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) ≤ y ⬝ᵥ (H.lapMatrix ℝ *ᵥ y) := by
      rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ y,
        ← Matrix.toLinearMap₂'_apply', H.lapMatrix_toLinearMap₂' ℝ y]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦ ?_)
        (by norm_num)
      split_ifs with hGuw hHuw
      · exact le_rfl
      · exact False.elim (hHuw (hle hGuw))
      · positivity
      · exact le_rfl
    have hH_top := dotProduct_lapMatrix_mulVec_le_maxLapEigenvalue H y
    rw [hy1, mul_one] at hH_top
    exact (hymax.trans_le hquad_le).trans hH_top
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [maxLapEigenvalue_isEmpty, maxLapEigenvalue_isEmpty]

/-- **Grone–Merris vertexwise lower bound**: for every vertex `v` of a finite simple graph `G` with
`1 ≤ G.degree v`, `(G.degree v : ℝ) + 1 ≤ G.maxLapEigenvalue`. -/
theorem degree_add_one_le_maxLapEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (hv : 1 ≤ G.degree v) :
    (G.degree v : ℝ) + 1 ≤ G.maxLapEigenvalue := by
  let _ : DecidableEq V := Classical.decEq V
  set d : ℝ := (G.degree v : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  let y : V → ℝ := fun u ↦ if u = v then d else if G.Adj v u then -1 else 0
  have hy_dot : y ⬝ᵥ y = d * (d + 1) := by
    rw [dotProduct,
      ← Finset.add_sum_erase Finset.univ (fun u ↦ y u * y u) (Finset.mem_univ v)]
    have hy_v : y v * y v = d * d := by simp [y]
    have hy_off :
        ∑ u ∈ Finset.univ.erase v, y u * y u = ∑ u : V, if G.Adj v u then (1 : ℝ) else 0 := by
      rw [← Finset.add_sum_erase Finset.univ (fun u ↦ if G.Adj v u then (1 : ℝ) else 0)
        (Finset.mem_univ v),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (G.loopless.irrefl v h)), zero_add]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hne : u ≠ v := (Finset.mem_erase.mp hu).1
      simp only [y, hne, ↓reduceIte]
      split_ifs <;> ring
    rw [hy_v, hy_off, ← G.degree_eq_sum_if_adj (R := ℝ) v]
    dsimp [d]; ring
  have hy_pos : 0 < y ⬝ᵥ y := by rw [hy_dot]; positivity
  have hquad : y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) =
      (∑ u : V, ∑ w : V, if G.Adj u w then (y u - y w) ^ 2 else 0) / 2 := by
    rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ y]
  have hpointwise : ∀ u w : V,
      (if u = v ∧ G.Adj v w then (d + 1) ^ 2 else 0) +
          (if w = v ∧ G.Adj u v then (d + 1) ^ 2 else 0) ≤
        if G.Adj u w then (y u - y w) ^ 2 else 0 := fun u w ↦ by
    by_cases h1 : u = v ∧ G.Adj v w
    · rcases h1 with ⟨rfl, hvw⟩
      have hwv : w ≠ u := hvw.ne.symm
      rw [ite_eq_left ⟨rfl, hvw⟩, ite_eq_right (fun h ↦ hwv h.1), add_zero, ite_eq_left hvw]
      simp only [y, ↓reduceIte, hwv, hvw]
      exact le_of_eq (by ring)
    · by_cases h2 : w = v ∧ G.Adj u v
      · rcases h2 with ⟨rfl, huv⟩
        have huw : u ≠ w := huv.ne
        have hwu : G.Adj w u := huv.symm
        rw [ite_eq_right h1, ite_eq_left ⟨rfl, huv⟩, zero_add, ite_eq_left huv]
        simp only [y, huw, ↓reduceIte, hwu]
        exact le_of_eq (by ring)
      · rw [ite_eq_right h1, ite_eq_right h2, add_zero]
        split_ifs <;> positivity
  have hsum_ge :
      (d + 1) * (y ⬝ᵥ y) ≤ y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) := by
    have hle_sum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦
      Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hpointwise u w
    rw [sum_incident_pairs_adj G v ((d + 1) ^ 2)] at hle_sum
    rw [hquad, hy_dot]
    have hd_eq : (G.degree v : ℝ) = d := rfl
    rw [hd_eq] at hle_sum
    linarith
  exact le_of_mul_le_mul_right
    (hsum_ge.trans (dotProduct_lapMatrix_mulVec_le_maxLapEigenvalue G y)) hy_pos

/-- **Grone–Merris maximum-degree lower bound**: if `G ≠ ⊥`, then
`(G.maxDegree : ℝ) + 1 ≤ G.maxLapEigenvalue`. -/
theorem maxDegree_add_one_le_maxLapEigenvalue_of_ne_bot (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G ≠ ⊥) :
    (G.maxDegree : ℝ) + 1 ≤ G.maxLapEigenvalue := by
  have hmax_pos : 0 < G.maxDegree := Nat.pos_of_ne_zero (G.maxDegree_eq_zero_iff.not.mpr hG)
  have : Nonempty V := by
    by_contra hne
    have : IsEmpty V := not_nonempty_iff.mp hne
    simp at hmax_pos
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  rw [hv]
  exact G.degree_add_one_le_maxLapEigenvalue (hv ▸ hmax_pos)

/-- On a connected graph on a nontrivial finite vertex set,
`(G.maxDegree : ℝ) + 1 ≤ G.maxLapEigenvalue`. -/
theorem Connected.maxDegree_add_one_le_maxLapEigenvalue [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) :
    (G.maxDegree : ℝ) + 1 ≤ G.maxLapEigenvalue :=
  G.maxDegree_add_one_le_maxLapEigenvalue_of_ne_bot hconn.ne_bot_of_nontrivial

end GroneMerrisBounds

/-- Sharpness witness on `Fin 1` for `[Nontrivial V]` in
`SimpleGraph.Connected.maxDegree_add_one_le_maxLapEigenvalue`: `(⊥ : SimpleGraph (Fin 1))` is
connected, yet its `maxLapEigenvalue` (`0`) is strictly less than `maxDegree + 1` (`1`). -/
theorem connected_bot_fin_one_and_maxLapEigenvalue_lt :
    (⊥ : SimpleGraph (Fin 1)).Connected ∧
      (⊥ : SimpleGraph (Fin 1)).maxLapEigenvalue <
        ((⊥ : SimpleGraph (Fin 1)).maxDegree : ℝ) + 1 := by
  refine ⟨⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩, ?_⟩
  rw [maxLapEigenvalue_bot, maxDegree_bot_eq_zero]
  norm_num

/-! ### 3. Fiedler Upper Bounds on `SimpleGraph.algebraicConnectivity` -/

section FiedlerDegreeBounds

variable {V : Type*} [Fintype V] [Nontrivial V]

/-- **Fiedler vertexwise upper bound (multiplicative form)**: on any nontrivial finite vertex set,
`((Fintype.card V : ℝ) - 1) * G.algebraicConnectivity ≤ (Fintype.card V : ℝ) * (G.degree v : ℝ)`
for every vertex `v : V`. -/
theorem mul_algebraicConnectivity_le_card_mul_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    ((Fintype.card V : ℝ) - 1) * G.algebraicConnectivity ≤
      (Fintype.card V : ℝ) * (G.degree v : ℝ) := by
  let _ : DecidableEq V := Classical.decEq V
  set N : ℝ := (Fintype.card V : ℝ)
  have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hN_pos : 0 < N := Nat.cast_pos.mpr (by omega)
  have hcard_erase : ((Finset.univ.erase v).card : ℝ) = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Nat.cast_sub (by omega),
      Nat.cast_one]
  let y : V → ℝ := fun u ↦ if u = v then N - 1 else -1
  have hy_sum : ∑ u : V, y u = 0 := by
    rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ v)]
    have hy_v : y v = N - 1 := by simp [y]
    have hy_off : ∑ u ∈ Finset.univ.erase v, y u = -(N - 1) := by
      have hcongr : ∑ u ∈ Finset.univ.erase v, y u = ∑ _u ∈ Finset.univ.erase v, (-1 : ℝ) :=
        Finset.sum_congr rfl fun u hu ↦ by simp [y, (Finset.mem_erase.mp hu).1]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard_erase]; ring
    rw [hy_v, hy_off]; ring
  have hy_dot : y ⬝ᵥ y = N * (N - 1) := by
    rw [dotProduct, ← Finset.add_sum_erase Finset.univ (fun u ↦ y u * y u) (Finset.mem_univ v)]
    have hy_v : y v * y v = (N - 1) ^ 2 := by simp [y, sq]
    have hy_off : ∑ u ∈ Finset.univ.erase v, y u * y u = N - 1 := by
      have hcongr : ∑ u ∈ Finset.univ.erase v, y u * y u = ∑ _u ∈ Finset.univ.erase v, (1 : ℝ) :=
        Finset.sum_congr rfl fun u hu ↦ by simp [y, (Finset.mem_erase.mp hu).1]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_erase]
    rw [hy_v, hy_off]; ring
  have hquad : y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) = N ^ 2 * (G.degree v : ℝ) := by
    rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ y]
    have hpointwise : ∀ u w : V,
        (if G.Adj u w then (y u - y w) ^ 2 else 0) =
          (if u = v ∧ G.Adj v w then N ^ 2 else 0) +
            (if w = v ∧ G.Adj u v then N ^ 2 else 0) := fun u w ↦ by
      by_cases huv : u = v <;> by_cases hwv : w = v
      · subst huv; subst hwv; simp
      · subst huv
        simp only [true_and, hwv, false_and, ↓reduceIte, add_zero, y]
        split_ifs <;> ring
      · subst hwv
        simp only [huv, false_and, true_and, ↓reduceIte, zero_add, y]
        split_ifs <;> ring
      · simp [huv, hwv, y]
    simp_rw [hpointwise]
    rw [sum_incident_pairs_adj G v (N ^ 2)]; ring
  have hray := (SimpleGraph.lapMatrix_rayleigh_sandwich G hy_sum).1
  rw [hy_dot, hquad] at hray
  exact le_of_mul_le_mul_left (by nlinarith : N * ((N - 1) * G.algebraicConnectivity) ≤
    N * (N * (G.degree v : ℝ))) hN_pos

/-- **Fiedler vertexwise upper bound (ratio form)**: on any nontrivial finite vertex set,
`G.algebraicConnectivity ≤ ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) * (G.degree v : ℝ)`
for every vertex `v : V`. -/
theorem algebraicConnectivity_le_card_div_pred_mul_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    G.algebraicConnectivity ≤
      ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) * (G.degree v : ℝ) := by
  have hcard2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hpos : 0 < (Fintype.card V : ℝ) - 1 := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀' hpos]
  exact G.mul_algebraicConnectivity_le_card_mul_degree v

/-- **Fiedler minimum-degree upper bound (multiplicative form)**: on any nontrivial finite vertex
set, `(|V| - 1) * G.algebraicConnectivity ≤ |V| * (G.minDegree : ℝ)`. -/
theorem mul_algebraicConnectivity_le_card_mul_minDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((Fintype.card V : ℝ) - 1) * G.algebraicConnectivity ≤
      (Fintype.card V : ℝ) * (G.minDegree : ℝ) := by
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  exact G.mul_algebraicConnectivity_le_card_mul_degree v

/-- **Fiedler minimum-degree upper bound (ratio form)**: on any nontrivial finite vertex set,
`G.algebraicConnectivity ≤ ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) * (G.minDegree : ℝ)`.
-/
theorem algebraicConnectivity_le_card_div_pred_mul_minDegree (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.algebraicConnectivity ≤
      ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) * (G.minDegree : ℝ) := by
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  exact G.algebraicConnectivity_le_card_div_pred_mul_degree v

end FiedlerDegreeBounds

/-! ### 4. Complete-Graph Spectrum, Spectral Squeeze, and `Fin 3` Witnesses -/

section CompleteGraphSpectrum

/-- On any nonempty finite vertex set, the Laplacian of the complete graph `⊤` equals
`(Fintype.card V : ℝ) • Matrix.centeringProj V`. -/
theorem lapMatrix_top_eq_card_smul_centeringProj {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] :
    (⊤ : SimpleGraph V).lapMatrix ℝ = (Fintype.card V : ℝ) • Matrix.centeringProj V := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext u v
  rw [lapMatrix_top, Matrix.sub_apply, Matrix.of_apply, Pi.one_apply, Matrix.smul_apply,
    Matrix.centeringProj_apply, smul_eq_mul, mul_sub, mul_inv_cancel₀ hne]
  by_cases huv : u = v
  · subst huv; simp [Matrix.natCast_apply]
  · simp [Matrix.natCast_apply, huv]

/-- On any finite vertex set, `(⊤ : SimpleGraph V).lapMatrix ℝ ^ 2` equals
`(Fintype.card V : ℝ) • (⊤ : SimpleGraph V).lapMatrix ℝ`. -/
theorem lapMatrix_top_sq {V : Type*} [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).lapMatrix ℝ ^ 2 =
      (Fintype.card V : ℝ) • (⊤ : SimpleGraph V).lapMatrix ℝ := by
  by_cases hne : Nonempty V
  · rw [sq, lapMatrix_top_eq_card_smul_centeringProj, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.centeringProj_mul_centeringProj, smul_smul]
  · have : IsEmpty V := not_nonempty_iff.mp hne
    ext u; exact IsEmpty.elim ‹_› u

/-- **Complete-graph spectral squeeze**: on a nontrivial finite vertex set, if `G ≠ ⊥` and
`G.maxLapEigenvalue ≤ G.algebraicConnectivity`, then `G = ⊤`. -/
theorem eq_top_of_ne_bot_of_maxLapEigenvalue_le_algebraicConnectivity {V : Type*} [Fintype V]
    [Nontrivial V] (G : SimpleGraph V) (hG : G ≠ ⊥)
    (hle : G.maxLapEigenvalue ≤ G.algebraicConnectivity) :
    G = ⊤ := by
  classical
  have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hgm := G.maxDegree_add_one_le_maxLapEigenvalue_of_ne_bot hG
  have hfied := G.mul_algebraicConnectivity_le_card_mul_minDegree
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard2
    linarith
  have hmul :
      ((Fintype.card V : ℝ) - 1) * ((G.maxDegree : ℝ) + 1) ≤
        (Fintype.card V : ℝ) * (G.minDegree : ℝ) :=
    (mul_le_mul_of_nonneg_left (hgm.trans hle) hN1_nonneg).trans hfied
  have hmin_le_max : (G.minDegree : ℝ) ≤ (G.maxDegree : ℝ) :=
    Nat.cast_le.mpr G.minDegree_le_maxDegree
  have hmax_le_pred : (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have hlt : G.maxDegree ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt G.maxDegree_lt_card_verts
    have hcast : (G.maxDegree : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hlt
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hident :
      (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) +
          ((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) =
        ((Fintype.card V : ℝ) - 1) * ((G.maxDegree : ℝ) + 1) -
          (Fintype.card V : ℝ) * (G.minDegree : ℝ) := by ring
  have hmin_eq_pred : (G.minDegree : ℝ) = (Fintype.card V : ℝ) - 1 := by nlinarith
  have hmin_nat : G.minDegree = Fintype.card V - 1 := by
    apply Nat.cast_injective (R := ℝ)
    rw [hmin_eq_pred, Nat.cast_sub (by omega), Nat.cast_one]
  refine G.eq_top_iff_forall_isUniversal.mpr fun v ↦ (G.degree_eq_card_sub_one v).mp ?_
  exact le_antisymm (Nat.le_sub_one_of_lt (G.degree_lt_card_verts v))
    (hmin_nat ▸ G.minDegree_le_degree v)

/-- On a connected simple graph `G` on a nontrivial finite vertex set,
`G.maxLapEigenvalue = G.algebraicConnectivity ↔ G = ⊤`. -/
theorem Connected.eq_top_iff_maxLapEigenvalue_eq_algebraicConnectivity {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} (hconn : G.Connected) :
    G.maxLapEigenvalue = G.algebraicConnectivity ↔ G = ⊤ :=
  ⟨fun heq ↦ G.eq_top_of_ne_bot_of_maxLapEigenvalue_le_algebraicConnectivity
      hconn.ne_bot_of_nontrivial heq.le,
    fun htop ↦ by rw [htop, maxLapEigenvalue_top, algebraicConnectivity_top]⟩

end CompleteGraphSpectrum

section FinThreeWitnesses

/-- Concrete `[Nontrivial]` connected non-complete separation witness on `Fin 3`: `pathGraph 3` is
connected and satisfies `(pathGraph 3).algebraicConnectivity < (pathGraph 3).maxLapEigenvalue`. -/
theorem algebraicConnectivity_lt_maxLapEigenvalue_pathGraph_three :
    (pathGraph 3).Connected ∧
      (pathGraph 3).algebraicConnectivity < (pathGraph 3).maxLapEigenvalue := by
  refine ⟨connected_pathGraph.mpr (by decide), ?_⟩
  rw [algebraicConnectivity_pathGraph_three, maxLapEigenvalue_pathGraph_three]
  norm_num

end FinThreeWitnesses

end SimpleGraph
