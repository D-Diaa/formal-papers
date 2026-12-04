/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianKernel

import PaperLib.Combinatorics.SpectralGraph.PseudorandomGraph
import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds

/-!
# Signless Laplacian and Adjacency Spectral Bounds for Graph Cuts and Induced Edges

This module bridges the minimum signless Laplacian eigenvalue
(`SimpleGraph.minSignlessLapEigenvalue`) and the extreme adjacency eigenvalues
(`SimpleGraph.adjEigenvalues`) to bipartite edit distance (`SimpleGraph.bipartiteDist`) and induced
subgraph edge counts:

1. **De Lima–Nikiforov–Oliveira bipartite edit bound
   (`PaperLib.SimpleGraph.bipartiteDist_ge_minSignlessLapEigenvalue_mul_card`)**: for every finite
   simple graph `G` on `n` vertices, `(G.minSignlessLapEigenvalue / 4) * n ≤ G.bipartiteDist`.
2. **Regular signless Laplacian minimum eigenvalue formula**: for any `d`-regular graph `G` on a
   nonempty finite vertex set `V`, `G.minSignlessLapEigenvalue = d + λₙ(G) = λ₁(G) + λₙ(G)`,
   yielding Brandt's (1998) regular bipartite edit distance bound
   `((λ₁(G) + λₙ(G)) / 4) * n ≤ G.bipartiteDist`.
3. **Bussemaker–Cvetković–Seidel / Alon–Chung induced-edge lower bound
   (`PaperLib.SimpleGraph.IsRegularOfDegree.card_edgeFinset_induce_ge`)**: for every `d`-regular
   graph `G` on `n` vertices (`1 ≤ n`) and every vertex subset `S : Finset V`,
   `e(G[S]) ≥ |S| * (|S| * d + (n - |S|) * λₙ(G)) / (2 * n)`.
4. **Sharpness and non-vacuity checks**: private exact verifications on
   `K_3 = ⊤ : SimpleGraph (Fin 3)` and `C_4 = cycleGraph 4` (attaining equality in both Brandt's
   cut bound and Alon–Chung's induced-edge bound).

## Main declarations

- `PaperLib.SimpleGraph.bipartiteDist_ge_minSignlessLapEigenvalue_mul_card`.
- `PaperLib.SimpleGraph.IsRegularOfDegree.minSignlessLapEigenvalue_eq_add_adjEigenvalues_last`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.minSignlessLapEigenvalue_eq_adjEigenvalues_zero_add_last`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.bipartiteDist_ge_adjEigenvalue_sum`.
- `PaperLib.SimpleGraph.IsRegularOfDegree.card_edgeFinset_induce_ge`.
- Private sharpness and non-vacuity checks on `K_3` and `C_4`.
-/

public section

open Finset
open scoped Matrix
open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. De Lima–Nikiforov–Oliveira Bipartite Edit Distance Bound -/

section BipartiteCutBound

private lemma sum_sum_ite_adj_eq_two_mul_induce {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ i ∈ S, ∑ j ∈ S, (if G.Adj i j then (1 : ℝ) else 0) =
      2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by
  classical
  have hdeg : ∀ i ∈ S, ∑ j ∈ S, (if G.Adj i j then (1 : ℝ) else 0) = (G.degreeIn S i : ℝ) := by
    intro i _
    rw [degreeIn_def, neighborFinsetIn_def, Finset.card_filter]
    simp
  calc ∑ i ∈ S, ∑ j ∈ S, (if G.Adj i j then (1 : ℝ) else 0)
      = ∑ i ∈ S, (G.degreeIn S i : ℝ) := Finset.sum_congr rfl hdeg
    _ = 2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by
        exact_mod_cast G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce S

/-- **De Lima–Nikiforov–Oliveira signless Laplacian bipartite edit bound**: for every finite simple
graph `G` on `n = Fintype.card V` vertices,
`(G.minSignlessLapEigenvalue / 4) * n ≤ G.bipartiteDist`. -/
theorem bipartiteDist_ge_minSignlessLapEigenvalue_mul_card {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minSignlessLapEigenvalue / 4 * (Fintype.card V : ℝ) ≤ (G.bipartiteDist : ℝ) := by
  obtain ⟨X, Y, hXY⟩ := G.exists_isMaxCut
  let x : V → ℝ := fun v ↦ if v ∈ X then 1 else -1
  have hx_dot : x ⬝ᵥ x = (Fintype.card V : ℝ) := by
    simp only [dotProduct, x]
    have h1 : ∀ v : V, (if v ∈ X then (1 : ℝ) else -1) * (if v ∈ X then 1 else -1) = 1 := by
      intro v
      split_ifs <;> norm_num
    simp [h1]
  have hY_eq : Xᶜ = Y := hXY.1.compl_eq
  have hsplit_sum : ∀ f : V → ℝ, ∑ v : V, f v = (∑ v ∈ X, f v) + ∑ v ∈ Y, f v := fun f ↦ by
    rw [← hY_eq]
    exact (Finset.sum_add_sum_compl X f).symm
  have hquad_term : ∀ i j : V,
      (if G.Adj i j then (x i + x j) ^ 2 else (0 : ℝ)) =
        if (i ∈ X ∧ j ∈ X) ∨ (i ∈ Y ∧ j ∈ Y) then
          if G.Adj i j then (4 : ℝ) else 0
        else 0 := by
    intro i j
    have hi : i ∈ X ∨ i ∈ Y := hXY.1.mem_or_mem i
    have hj : j ∈ X ∨ j ∈ Y := hXY.1.mem_or_mem j
    have hdisj := Finset.disjoint_left.mp hXY.1.1
    rcases hi with hiX | hiY <;> rcases hj with hjX | hjY
    · have hiY' : i ∉ Y := hdisj hiX
      simp [x, hiX, hjX, hiY']
      split_ifs <;> norm_num
    · have hjX' : j ∉ X := fun h ↦ hdisj h hjY
      have hiY' : i ∉ Y := hdisj hiX
      simp [x, hiX, hjX', hiY', hjY]
    · have hiX' : i ∉ X := fun h ↦ hdisj h hiY
      have hjY' : j ∉ Y := hdisj hjX
      simp [x, hiX', hjX, hiY, hjY']
    · have hiX' : i ∉ X := fun h ↦ hdisj h hiY
      have hjX' : j ∉ X := fun h ↦ hdisj h hjY
      simp [x, hiX', hjX', hiY, hjY]
      split_ifs <;> norm_num
  have hsum_same :
      ∑ i : V, ∑ j : V, (if G.Adj i j then (x i + x j) ^ 2 else (0 : ℝ)) =
        4 * (2 * ((G.induce (X : Set V)).edgeFinset.card : ℝ) +
          2 * ((G.induce (Y : Set V)).edgeFinset.card : ℝ)) := by
    have h1 : ∀ i : V,
        ∑ j : V, (if G.Adj i j then (x i + x j) ^ 2 else (0 : ℝ)) =
          (if i ∈ X then ∑ j ∈ X, if G.Adj i j then (4 : ℝ) else 0 else 0) +
            (if i ∈ Y then ∑ j ∈ Y, if G.Adj i j then (4 : ℝ) else 0 else 0) := by
      intro i
      rw [hsplit_sum]
      have hdisj := Finset.disjoint_left.mp hXY.1.1
      by_cases hiX : i ∈ X
      · have hiY : i ∉ Y := hdisj hiX
        have hY0 : ∑ j ∈ Y, (if G.Adj i j then (x i + x j) ^ 2 else (0 : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun j hjY ↦ ?_
          have hjX : j ∉ X := fun h ↦ hdisj h hjY
          rw [hquad_term]
          simp [hiX, hjX, hiY, hjY]
        have hXeq : ∑ j ∈ X, (if G.Adj i j then (x i + x j) ^ 2 else (0 : ℝ)) =
            ∑ j ∈ X, if G.Adj i j then (4 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun j hjX ↦ ?_
          rw [hquad_term]
          simp [hiX, hjX]
        simp only [hXeq, hY0, add_zero, hiX, hiY, ↓reduceIte]
      · have hiY : i ∈ Y := (hXY.1.mem_or_mem i).resolve_left hiX
        have hX0 : ∑ j ∈ X, (if G.Adj i j then (x i + x j) ^ 2 else (0 : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun j hjX ↦ ?_
          have hjY : j ∉ Y := hdisj hjX
          rw [hquad_term]
          simp [hiX, hjX, hiY, hjY]
        have hYeq' : ∑ j ∈ Y, (if G.Adj i j then (x i + x j) ^ 2 else (0 : ℝ)) =
            ∑ j ∈ Y, if G.Adj i j then (4 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun j hjY ↦ ?_
          rw [hquad_term]
          simp [hiX, hiY, hjY]
        simp only [hX0, hYeq', zero_add, hiX, hiY, ↓reduceIte]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    have h4 : ∀ S : Finset V,
        ∑ i ∈ S, ∑ j ∈ S, (if G.Adj i j then (4 : ℝ) else 0) =
          4 * ∑ i ∈ S, ∑ j ∈ S, (if G.Adj i j then (1 : ℝ) else 0) := fun S ↦ by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      split_ifs <;> ring
    rw [h4 X, h4 Y, sum_sum_ite_adj_eq_two_mul_induce G X,
      sum_sum_ite_adj_eq_two_mul_induce G Y, mul_add]
  have hQx : x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) = 4 * (G.bipartiteDist : ℝ) := by
    rw [G.dotProduct_signlessLapMatrix_mulVec x, hsum_same]
    have hdist : ((G.induce (X : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (Y : Set V)).edgeFinset.card : ℝ) = (G.bipartiteDist : ℝ) := by
      exact_mod_cast hXY.card_edgeFinset_induce_add_eq_bipartiteDist
    linarith
  have hray := G.minSignlessLapEigenvalue_mul_dotProduct_le x
  rw [hx_dot, hQx] at hray
  linarith

end BipartiteCutBound

/-! ### 2. Regular Graph Minimum Signless Laplacian Eigenvalue and Brandt Cut Bound -/

section RegularSignlessAndBrandt

private lemma adjEigenvalues_last_eq_minEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue := by
  rw [(G.isSymm_adjMatrix (α := ℝ)).minEigenvalue_def]
  let hH : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix_real
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let k : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hleast : IsLeast (Set.range hH.eigenvalues) (G.adjEigenvalues k) := by
    refine ⟨⟨e k, ?_⟩, ?_⟩
    · rw [G.adjEigenvalues_def]
      simp [Matrix.IsHermitian.eigenvalues, e]
    · rintro _ ⟨i, rfl⟩
      rw [G.adjEigenvalues_def]
      exact Matrix.IsHermitian.eigenvalues₀_antitone hH (Nat.le_sub_one_of_lt (e.symm i).isLt)
  rw [← hleast.csInf_eq]
  congr!

/-- For any `d`-regular simple graph `G` on a nonempty finite vertex type `V`, the minimum
signless Laplacian eigenvalue equals `d + λₙ(G)`, where `λₙ(G)` is the smallest adjacency
eigenvalue. -/
theorem IsRegularOfDegree.minSignlessLapEigenvalue_eq_add_adjEigenvalues_last {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    G.minSignlessLapEigenvalue =
      (d : ℝ) + G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hQ_mulVec : ∀ x : V → ℝ,
      G.signlessLapMatrix ℝ *ᵥ x = (d : ℝ) • x + G.adjMatrix ℝ *ᵥ x := fun x ↦ by
    ext v
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, G.signlessLapMatrix_mulVec_apply,
      G.adjMatrix_mulVec_apply, hreg.degree_eq v]
  have hQ_dot : ∀ x : V → ℝ,
      x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) =
        (d : ℝ) * (x ⬝ᵥ x) + x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := fun x ↦ by
    rw [hQ_mulVec x, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [adjEigenvalues_last_eq_minEigenvalue]
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx1, heig⟩ := (G.isSymm_adjMatrix (α := ℝ)).exists_unit_eigenvector_minEigenvalue
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
    have hQe : G.signlessLapMatrix ℝ *ᵥ x =
        ((d : ℝ) + (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue) • x := by
      rw [hQ_mulVec x, heig, add_smul]
    exact G.minSignlessLapEigenvalue_le_of_eigenvector hx_ne hQe
  · refine G.le_minSignlessLapEigenvalue_of_dotProduct_mulVec fun x ↦ ?_
    have hray := (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue_mul_dotProduct_le x
    rw [hQ_dot x]
    linarith

/-- For any `d`-regular simple graph `G` on a nonempty finite vertex type `V`, the minimum
signless Laplacian eigenvalue equals `λ₁(G) + λₙ(G)`. -/
theorem IsRegularOfDegree.minSignlessLapEigenvalue_eq_adjEigenvalues_zero_add_last {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    G.minSignlessLapEigenvalue =
      G.adjEigenvalues ⟨0, Fintype.card_pos⟩ +
        G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [IsRegularOfDegree.minSignlessLapEigenvalue_eq_add_adjEigenvalues_last hreg,
    IsRegularOfDegree.adjEigenvalues_zero_eq hreg]

/-- **Brandt's spectral bipartite edit distance bound (1998)**: for any `d`-regular simple graph `G`
on a nonempty finite vertex set `V` of size `n = Fintype.card V`,
`((λ₁(G) + λₙ(G)) / 4) * n ≤ G.bipartiteDist`. -/
theorem IsRegularOfDegree.bipartiteDist_ge_adjEigenvalue_sum {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    (G.adjEigenvalues ⟨0, Fintype.card_pos⟩ +
        G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) / 4 *
      (Fintype.card V : ℝ) ≤ (G.bipartiteDist : ℝ) := by
  rw [← IsRegularOfDegree.minSignlessLapEigenvalue_eq_adjEigenvalues_zero_add_last hreg]
  exact bipartiteDist_ge_minSignlessLapEigenvalue_mul_card G

end RegularSignlessAndBrandt

/-! ### 3. Bussemaker–Cvetković–Seidel / Alon–Chung Induced-Edge Lower Bound -/

section AlonChungInduce

/-- **Bussemaker–Cvetković–Seidel / Alon–Chung induced-edge lower bound**: for any `d`-regular
simple graph `G` on a nonempty finite vertex set `V` of size `n = Fintype.card V` and any subset
`S : Finset V`,
`e(G[S]) ≥ |S| * (|S| * d + (n - |S|) * λₙ(G)) / (2 * n)`. -/
theorem IsRegularOfDegree.card_edgeFinset_induce_ge {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (S : Finset V) :
    (S.card : ℝ) * ((S.card : ℝ) * (d : ℝ) + ((Fintype.card V : ℝ) - (S.card : ℝ)) *
        G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) /
      (2 * (Fintype.card V : ℝ)) ≤ ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by
  let n : ℝ := Fintype.card V
  let s : ℝ := S.card
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  let f : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
  let c : ℝ := s / n
  let y : V → ℝ := fun v ↦ f v - c
  let ones : V → ℝ := 1
  have hy_sum : ∑ v : V, y v = 0 := by
    simp only [y, f, c, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change s - (Fintype.card V : ℝ) * (s / n) = 0
    dsimp only [n]
    field_simp [hn_ne]
    ring
  have hy_dot_ones : y ⬝ᵥ ones = 0 := by
    simpa [dotProduct, ones] using hy_sum
  have hA_ones : G.adjMatrix ℝ *ᵥ ones = (d : ℝ) • ones :=
    G.adjMatrix_mulVec_one_of_regular hreg
  have hones_dot_Ay : ones ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = 0 := by
    rw [Matrix.IsSymm.dotProduct_mulVec_comm (G.isSymm_adjMatrix (α := ℝ)), hA_ones,
      dotProduct_smul, smul_eq_mul, hy_dot_ones, mul_zero]
  have hones_dot_ones : ones ⬝ᵥ ones = n := by simp [dotProduct, ones, n]
  have hf_eq : f = y + c • ones := funext fun v ↦ by simp [y, ones]
  have hf_quad : f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) =
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) + c ^ 2 * (d : ℝ) * n := by
    have hAf : G.adjMatrix ℝ *ᵥ (y + c • ones) = G.adjMatrix ℝ *ᵥ y + (c * (d : ℝ)) • ones := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hA_ones, smul_smul]
    rw [hf_eq, hAf, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_dotProduct, hones_dot_Ay, hy_dot_ones,
      hones_dot_ones]
    ring
  have hf_edges : f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) =
      2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by
    have hdot : f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) =
        ∑ i ∈ S, ∑ j ∈ S, (if G.Adj i j then (1 : ℝ) else 0) := by
      simp only [dotProduct, Matrix.mulVec, G.adjMatrix_apply, f]
      have hterm : ∀ i j : V,
          (if G.Adj i j then (1 : ℝ) else 0) * (if j ∈ S then 1 else 0) =
            if j ∈ S then (if G.Adj i j then (1 : ℝ) else 0) else 0 := fun i j ↦ by
        split_ifs <;> simp
      have h1 : ∀ i : V, (if i ∈ S then (1 : ℝ) else 0) *
          ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * (if j ∈ S then 1 else 0) =
          if i ∈ S then ∑ j ∈ S, (if G.Adj i j then (1 : ℝ) else 0) else 0 := fun i ↦ by
        simp_rw [hterm i, Finset.sum_ite_mem, Finset.univ_inter]
        split_ifs <;> simp
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hdot, sum_sum_ite_adj_eq_two_mul_induce G S]
  have hy_dot_y : y ⬝ᵥ y = s * (n - s) / n := by
    have hexp : ∀ v : V, y v * y v = f v - 2 * c * f v + c * c := fun v ↦ by
      dsimp only [y, f]
      split_ifs <;> ring
    simp only [dotProduct, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      f, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    dsimp only [c, s, n]
    field_simp [hn_ne]
    ring
  have hray := (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue_mul_dotProduct_le y
  rw [← adjEigenvalues_last_eq_minEigenvalue G, hy_dot_y] at hray
  have hlower :
      s * (s * (d : ℝ) + (n - s) * G.adjEigenvalues
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) / n ≤
        2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by
    have hc2 : c ^ 2 * (d : ℝ) * n = s ^ 2 * (d : ℝ) / n := by
      dsimp only [c]
      field_simp [hn_ne]
    have hsum_eq :
        s * (s * (d : ℝ) + (n - s) * G.adjEigenvalues
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) / n =
          G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
            (s * (n - s) / n) + c ^ 2 * (d : ℝ) * n := by
      rw [hc2]
      ring
    rw [hsum_eq, ← hf_edges, hf_quad]
    linarith
  have hdiv2 :
      s * (s * (d : ℝ) + (n - s) * G.adjEigenvalues
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) / (2 * n) =
        (s * (s * (d : ℝ) + (n - s) * G.adjEigenvalues
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) / n) / 2 := by
    ring
  change s * (s * (d : ℝ) + (n - s) * G.adjEigenvalues
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) / (2 * n) ≤ _
  rw [hdiv2]
  linarith

end AlonChungInduce

/-! ### 4. Concrete Sharpness and Non-Vacuity Witnesses -/

section Witnesses

private lemma adjEigenvalues_completeGraph_fin_three :
    (⊤ : SimpleGraph (Fin 3)).adjEigenvalues = ![2, -1, -1] := by
  have h2 := eigenvalues₀_normAdjMatrix_completeGraph_fin_three
  ext i
  have hnorm :=
    (⊤ : SimpleGraph (Fin 3)).eigenvalues₀_normAdjMatrix_eq (by norm_num : (0 : ℝ) < 2) i
  have hval := congrFun h2 i
  rw [hnorm, ← (⊤ : SimpleGraph (Fin 3)).adjEigenvalues_def] at hval
  fin_cases i
  · change _ = (2 : ℝ); change _ / 2 = (1 : ℝ) at hval; linarith
  · change _ = (-1 : ℝ); change _ / 2 = (-1 / 2 : ℝ) at hval; linarith
  · change _ = (-1 : ℝ); change _ / 2 = (-1 / 2 : ℝ) at hval; linarith

private lemma adjEigenvalues_cycleGraph_four :
    (cycleGraph 4).adjEigenvalues = ![2, 0, 0, -2] := by
  have h2 := eigenvalues₀_normAdjMatrix_cycleGraph_four
  ext i
  have hnorm := (cycleGraph 4).eigenvalues₀_normAdjMatrix_eq (by norm_num : (0 : ℝ) < 2) i
  have hval := congrFun h2 i
  rw [hnorm, ← (cycleGraph 4).adjEigenvalues_def] at hval
  fin_cases i
  · change _ = (2 : ℝ); change _ / 2 = (1 : ℝ) at hval; linarith
  · change _ = (0 : ℝ); change _ / 2 = (0 : ℝ) at hval; linarith
  · change _ = (0 : ℝ); change _ / 2 = (0 : ℝ) at hval; linarith
  · change _ = (-2 : ℝ); change _ / 2 = (-1 : ℝ) at hval; linarith

-- Concrete witness on `K_3 = ⊤ : SimpleGraph (Fin 3)`: `minSignlessLapEigenvalue = 1`,
-- `bipartiteDist = 1`, satisfying `1 / 4 * 3 ≤ 1` in both the signless Laplacian and regular
-- Brandt cut bounds.
private lemma signlessLapCut_completeGraph_fin_three_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    G.minSignlessLapEigenvalue = 1 ∧ G.bipartiteDist = 1 ∧
      G.minSignlessLapEigenvalue / 4 * (Fintype.card (Fin 3) : ℝ) < (G.bipartiteDist : ℝ) := by
  intro G
  have hreg : G.IsRegularOfDegree 2 := by simpa using IsRegularOfDegree.top (V := Fin 3)
  have hq : G.minSignlessLapEigenvalue = 1 := by
    rw [IsRegularOfDegree.minSignlessLapEigenvalue_eq_add_adjEigenvalues_last hreg,
      adjEigenvalues_completeGraph_fin_three]
    change (2 : ℝ) + (-1 : ℝ) = 1
    norm_num
  have hdist : G.bipartiteDist = 1 := by
    refine le_antisymm ?_ ?_
    · rw [← G.isCloseToBipartite_iff_bipartiteDist_le 1]
      refine ⟨{s(0, 1)}, by simp, ⟨Coloring.mk ![0, 0, 1] ?_⟩⟩
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp at huv ⊢
    · by_contra! hlt
      have h0 : G.bipartiteDist = 0 := by omega
      rw [G.bipartiteDist_eq_zero_iff_isBipartite] at h0
      obtain ⟨c⟩ := h0
      have h01 := c.valid (by decide : G.Adj 0 1)
      have h12 := c.valid (by decide : G.Adj 1 2)
      have h02 := c.valid (by decide : G.Adj 0 2)
      omega
  refine ⟨hq, hdist, ?_⟩
  rw [hq, hdist, Fintype.card_fin]
  norm_num

-- Concrete sharpness witness on `C_4 = cycleGraph 4`: attains exact equality `0 = 0` in
-- `minSignlessLapEigenvalue`, `bipartiteDist`, Brandt's regular cut bound, and the
-- Bussemaker–Cvetković–Seidel / Alon–Chung induced-edge bound on the independent pair `{0, 2}`.
private lemma signlessLapCut_cycleGraph_four_witness :
    let G := cycleGraph 4
    let S : Finset (Fin 4) := {0, 2}
    G.minSignlessLapEigenvalue = 0 ∧ G.bipartiteDist = 0 ∧
      ((G.induce (S : Set (Fin 4))).edgeFinset.card : ℝ) =
        (S.card : ℝ) * ((S.card : ℝ) * (2 : ℝ) + ((Fintype.card (Fin 4) : ℝ) - (S.card : ℝ)) *
          G.adjEigenvalues ⟨3, by norm_num⟩) / (2 * (Fintype.card (Fin 4) : ℝ)) := by
  intro G S
  have hreg : G.IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le (n := 1)
  have hq : G.minSignlessLapEigenvalue = 0 := by
    rw [IsRegularOfDegree.minSignlessLapEigenvalue_eq_add_adjEigenvalues_last hreg,
      adjEigenvalues_cycleGraph_four]
    change (2 : ℝ) + (-2 : ℝ) = 0
    norm_num
  have hbip : G.IsBipartite := by
    refine ⟨Coloring.mk (fun i : Fin 4 ↦ ⟨i.1 % 2, by omega⟩) ?_⟩
    intro u v huv
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  have hdist : G.bipartiteDist = 0 := (G.bipartiteDist_eq_zero_iff_isBipartite).mpr hbip
  have hedge : (G.induce (S : Set (Fin 4))).edgeFinset.card = 0 := by decide
  refine ⟨hq, hdist, ?_⟩
  rw [hedge, adjEigenvalues_cycleGraph_four]
  have hcardS : S.card = 2 := by decide
  rw [hcardS]
  change ((0 : ℕ) : ℝ) = (2 : ℝ) * ((2 : ℝ) * 2 + (↑(Fintype.card (Fin 4)) - 2) * (-2)) /
    (2 * ↑(Fintype.card (Fin 4)))
  rw [Fintype.card_fin]
  norm_num

end Witnesses

end PaperLib.SimpleGraph
