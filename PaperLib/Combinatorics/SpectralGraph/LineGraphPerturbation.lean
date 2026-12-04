/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.SpectralGraph.Nosal
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Line-Graph Incidence Spectra and Perturbation Bounds

This module develops the spectral theory of unoriented vertex–edge incidence matrices of finite
simple graphs, establishes the classical upper bound relating the adjacency spectral radius of a
graph to that of its line graph, and proves the Li–Wang–Van Mieghem (2012) spectral-radius
perturbation bounds under edge addition, vertex deletion, edge relocation, and pendant-vertex
merging:

1. **Restricted vertex–edge incidence matrix (`SimpleGraph.edgeSetIncMatrix`)**: restricts
   Mathlib's `SimpleGraph.incMatrix` to columns indexed by `G.edgeSet`, proving the Gram
   identities `B * Bᵀ = D(G) + A(G)` and `Bᵀ * B = A(L(G)) + 2 I` over any semiring `R`.
2. **Line-graph spectral radius bound**: using the equality `‖B‖₂² = ‖Bᵀ‖₂²` of squared Euclidean
   operator norms and Rayleigh-quotient comparison `v ⬝ᵥ (A(G) *ᵥ v) ≤ v ⬝ᵥ ((B * Bᵀ) *ᵥ v)`,
   proves `ρ(G) ≤ ρ(L(G)) + 2`, along with the multiplicative corollaries `ρ(G) ≤ 2 ρ(L(G))`
   when `2 ≤ ρ(L(G))` or when `ρ(G) ≤ 2` and `1 ≤ ρ(L(G))`.
3. **Li–Wang–Van Mieghem (2012) perturbation bounds**:
   - **Edge addition**: for `F₂ = F₁ ⊔ fromEdgeSet {s(i, j)}` (`i ≠ j`, `¬ F₁.Adj i j`),
     `0 < 2 w_i w_j ≤ ρ(F₂) - ρ(F₁) ≤ 2 x_i x_j ≤ 1` for unit Perron eigenvectors `w` of `F₁`
     and `x` of `F₂`.
   - **Vertex deletion**: for connected `F` with `|V| ≥ 2` and positive unit Perron eigenvector
     `x`, `(1 - 2 x_i^2) ρ(F) ≤ ρ(F - i) ≤ ρ(F)`.
   - **Edge relocation and vertex merge**: relocating a single edge changes `ρ` by at most `1`,
     and merging a vertex of degree at most `1` into a non-adjacent vertex changes `ρ` by at
     most `1`.
4. **Concrete `[Nontrivial]` witnesses**: verifies `Bᵀ * B = A(L(G)) + 2 I` and `L(K_{1,3}) ≃g K_3`
   on `starGraph (0 : Fin 4)`, and verifies strict Li–Wang–Van Mieghem inequalities
   `0 < 1/2 < 2 - √2 < 2/3 < 1` on `pathGraph 3 < completeGraph (Fin 3)`.

## Main declarations

- **Restricted edge-incidence matrix**: `SimpleGraph.edgeSetIncMatrix`,
  `SimpleGraph.edgeSetIncMatrix_def`, `SimpleGraph.edgeSetIncMatrix_apply`,
  `SimpleGraph.edgeSetIncMatrix_apply_eq_one_iff`,
  `SimpleGraph.edgeSetIncMatrix_apply_eq_zero_iff`,
  `SimpleGraph.edgeSetIncMatrix_mul_transpose`,
  `SimpleGraph.edgeSetIncMatrix_mul_transpose_eq_diagonal_add_adjMatrix`,
  `SimpleGraph.transpose_mul_edgeSetIncMatrix`,
  `SimpleGraph.lineGraph_adjMatrix_eq_transpose_mul_edgeSetIncMatrix_sub_two_smul_one`.
- **Line-graph spectral radius bounds**:
  `SimpleGraph.adjSpectralRadius_le_adjSpectralRadius_lineGraph_add_two`,
  `SimpleGraph.adjSpectralRadius_le_two_mul_adjSpectralRadius_lineGraph_of_two_le`,
  `SimpleGraph.adjSpectralRadius_le_two_mul_adjSpectralRadius_lineGraph_of_le_two_of_one_le`.
- **Li–Wang–Van Mieghem perturbation bounds**:
  `SimpleGraph.adjSpectralRadius_edge_add_upper_bound`,
  `SimpleGraph.adjSpectralRadius_edge_add_lower_bound`,
  `SimpleGraph.Connected.exists_edge_add_spectralRadius_bounds`,
  `SimpleGraph.adjSpectralRadius_induce_ne_le`,
  `SimpleGraph.Connected.adjSpectralRadius_induce_ne_bounds`,
  `SimpleGraph.adjSpectralRadius_abs_sub_le_one_of_edge_relocate`,
  `SimpleGraph.adjSpectralRadius_abs_sub_le_one_of_vertex_merge`.
- **Concrete `[Nontrivial]` witnesses**: `SimpleGraph.starGraphFinFourEdgeOfFin`,
  `SimpleGraph.starGraphFinFourLineGraphIsoTop`,
  `SimpleGraph.starGraphFinFourLineGraphIsoTop_symm_apply_coe`,
  `SimpleGraph.transpose_mul_edgeSetIncMatrix_starGraph_fin_four`,
  `SimpleGraph.completeGraph_fin_three_eq_pathGraph_three_sup_edge`,
  `SimpleGraph.strict_edge_add_spectralRadius_bounds_pathGraph_three`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace SimpleGraph

/-! ### 1. Restricted Vertex–Edge Incidence Matrix -/

section EdgeSetIncMatrix

variable {V : Type*}

/-- The restricted unoriented vertex–edge incidence matrix `B ∈ M_{V, E(G)}(R)` of a simple graph
`G`, whose `(v, e)`-entry is `1` if `v ∈ e` and `0` otherwise. -/
def edgeSetIncMatrix (G : SimpleGraph V) (R : Type*) [Zero R] [One R] [DecidableEq V]
    [DecidableRel G.Adj] : Matrix V G.edgeSet R :=
  Matrix.of fun v e ↦ G.incMatrix R v e.1

/-- Definitional unfolding of `SimpleGraph.edgeSetIncMatrix`. -/
theorem edgeSetIncMatrix_def (G : SimpleGraph V) (R : Type*) [Zero R] [One R] [DecidableEq V]
    [DecidableRel G.Adj] :
    G.edgeSetIncMatrix R = Matrix.of fun v e ↦ G.incMatrix R v e.1 :=
  rfl

/-- Entrywise evaluation of `SimpleGraph.edgeSetIncMatrix`. -/
@[simp]
theorem edgeSetIncMatrix_apply (G : SimpleGraph V) (R : Type*) [Zero R] [One R] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) (e : G.edgeSet) :
    G.edgeSetIncMatrix R v e = G.incMatrix R v e.1 :=
  rfl

/-- An entry `(v, e)` of `G.edgeSetIncMatrix R` over a nontrivial `MulZeroOneClass` equals `1` if
and only if `v` is an endpoint of `e`. -/
theorem edgeSetIncMatrix_apply_eq_one_iff (G : SimpleGraph V) (R : Type*) [MulZeroOneClass R]
    [Nontrivial R] [DecidableEq V] [DecidableRel G.Adj] (v : V) (e : G.edgeSet) :
    G.edgeSetIncMatrix R v e = 1 ↔ v ∈ e.1 := by
  rw [edgeSetIncMatrix_apply, G.incMatrix_apply_eq_one_iff, G.edge_mem_incidenceSet_iff]

/-- An entry `(v, e)` of `G.edgeSetIncMatrix R` over a nontrivial `MulZeroOneClass` equals `0` if
and only if `v` is not an endpoint of `e`. -/
theorem edgeSetIncMatrix_apply_eq_zero_iff (G : SimpleGraph V) (R : Type*) [MulZeroOneClass R]
    [Nontrivial R] [DecidableEq V] [DecidableRel G.Adj] (v : V) (e : G.edgeSet) :
    G.edgeSetIncMatrix R v e = 0 ↔ v ∉ e.1 := by
  rw [edgeSetIncMatrix_apply, G.incMatrix_apply_eq_zero_iff, G.edge_mem_incidenceSet_iff]

/-- Entrywise expansion of `G.edgeSetIncMatrix R * (G.edgeSetIncMatrix R)ᵀ`: diagonal entries
equal vertex degrees and off-diagonal entries equal `1` on edges and `0` on non-edges. -/
theorem edgeSetIncMatrix_mul_transpose [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] (R : Type*) [Semiring R] :
    G.edgeSetIncMatrix R * (G.edgeSetIncMatrix R)ᵀ =
      Matrix.of fun u v ↦ if u = v then (G.degree u : R) else if G.Adj u v then 1 else 0 := by
  rw [← G.incMatrix_mul_transpose (R := R)]
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeSetIncMatrix_apply]
  have hsub :
      (∑ e : G.edgeSet, G.incMatrix R u e.1 * G.incMatrix R v e.1) =
        ∑ e ∈ Finset.univ.filter (· ∈ G.edgeSet), G.incMatrix R u e * G.incMatrix R v e := by
    refine Finset.sum_bij (fun (e : G.edgeSet) _ ↦ e.1)
      (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ hnot ↦ ?_
  have hnot_edge : e ∉ G.edgeSet := by simpa using hnot
  rw [G.incMatrix_of_notMem_incidenceSet (fun he ↦ hnot_edge he.1), zero_mul]

/-- Vertex Gram identity `B * Bᵀ = D(G) + A(G)` expressing the product of `G.edgeSetIncMatrix R`
and its transpose as the sum of the diagonal degree matrix and the adjacency matrix. -/
theorem edgeSetIncMatrix_mul_transpose_eq_diagonal_add_adjMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (R : Type*) [Semiring R] :
    G.edgeSetIncMatrix R * (G.edgeSetIncMatrix R)ᵀ =
      Matrix.diagonal (fun v ↦ (G.degree v : R)) + G.adjMatrix R := by
  rw [G.edgeSetIncMatrix_mul_transpose R]
  ext u v
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.diagonal_apply, adjMatrix_apply]
  by_cases huv : u = v
  · subst huv
    simp
  · simp [huv]

private lemma sum_edgeSetIncMatrix_mul_endpoints {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {R : Type*} [Semiring R] {a b : V} (hab : G.Adj a b) (e₂ : G.edgeSet) :
    ∑ v : V, G.incMatrix R v s(a, b) * G.incMatrix R v e₂.1 =
      G.incMatrix R a e₂.1 + G.incMatrix R b e₂.1 := by
  have hne : a ≠ b := G.ne_of_adj hab
  have hsum :
      ∑ v : V, G.incMatrix R v s(a, b) * G.incMatrix R v e₂.1 =
        ∑ v ∈ ({a, b} : Finset V), G.incMatrix R v s(a, b) * G.incMatrix R v e₂.1 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_).symm
    have hnot : s(a, b) ∉ G.incidenceSet v := by
      rw [G.mk'_mem_incidenceSet_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      tauto
    rw [G.incMatrix_of_notMem_incidenceSet hnot, zero_mul]
  rw [hsum, Finset.sum_pair hne,
    G.incMatrix_of_mem_incidenceSet (G.mk'_mem_incidenceSet_left_iff.mpr hab),
    G.incMatrix_of_mem_incidenceSet (G.mk'_mem_incidenceSet_right_iff.mpr hab),
    one_mul, one_mul]

/-- Edge Gram identity `Bᵀ * B = A(L(G)) + 2 I` expressing the product of `(G.edgeSetIncMatrix R)ᵀ`
and `G.edgeSetIncMatrix R` in terms of the line-graph adjacency matrix. -/
theorem transpose_mul_edgeSetIncMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] (R : Type*) [Semiring R] :
    (G.edgeSetIncMatrix R)ᵀ * G.edgeSetIncMatrix R =
      G.lineGraph.adjMatrix R + 2 • (1 : Matrix G.edgeSet G.edgeSet R) := by
  ext e₁ e₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeSetIncMatrix_apply, Matrix.add_apply,
    adjMatrix_apply, Matrix.smul_apply, Matrix.one_apply]
  rcases e₁ with ⟨p₁, hp₁⟩
  induction p₁ using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp hp₁
    have hne_ab : a ≠ b := G.ne_of_adj hab
    rw [sum_edgeSetIncMatrix_mul_endpoints hab e₂]
    by_cases heq : (⟨s(a, b), hp₁⟩ : G.edgeSet) = e₂
    · subst heq
      have hnl : ¬ G.lineGraph.Adj ⟨s(a, b), hp₁⟩ ⟨s(a, b), hp₁⟩ :=
        G.lineGraph.loopless.irrefl _
      rw [G.incMatrix_of_mem_incidenceSet (G.mk'_mem_incidenceSet_left_iff.mpr hab),
        G.incMatrix_of_mem_incidenceSet (G.mk'_mem_incidenceSet_right_iff.mpr hab)]
      simp only [hnl, ↓reduceIte, zero_add]
      rw [two_nsmul]
    · simp only [heq, ↓reduceIte, nsmul_zero, add_zero]
      rcases e₂ with ⟨p₂, hp₂⟩
      induction p₂ using Sym2.ind with
      | _ c d =>
        have hne_s : s(a, b) ≠ s(c, d) := fun hs ↦ heq (Subtype.ext hs)
        by_cases ha : a ∈ s(c, d)
        · have hb : b ∉ s(c, d) := by
            intro hb
            apply hne_s
            simp only [Sym2.mem_iff] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hne_ab
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hne_ab
          have hadjL : G.lineGraph.Adj ⟨s(a, b), hp₁⟩ ⟨s(c, d), hp₂⟩ :=
            lineGraph_adj_iff_exists.mpr ⟨heq, a, Sym2.mem_mk_left a b, ha⟩
          rw [G.incMatrix_of_mem_incidenceSet (G.edge_mem_incidenceSet_iff.mpr ha),
            G.incMatrix_of_notMem_incidenceSet (fun h ↦ hb (G.edge_mem_incidenceSet_iff.mp h)),
            add_zero]
          simp only [hadjL, ↓reduceIte]
        · by_cases hb : b ∈ s(c, d)
          · have hadjL : G.lineGraph.Adj ⟨s(a, b), hp₁⟩ ⟨s(c, d), hp₂⟩ :=
              lineGraph_adj_iff_exists.mpr ⟨heq, b, Sym2.mem_mk_right a b, hb⟩
            rw [G.incMatrix_of_notMem_incidenceSet (fun h ↦ ha (G.edge_mem_incidenceSet_iff.mp h)),
              G.incMatrix_of_mem_incidenceSet (G.edge_mem_incidenceSet_iff.mpr hb),
              zero_add]
            simp only [hadjL, ↓reduceIte]
          · have hnadL : ¬ G.lineGraph.Adj ⟨s(a, b), hp₁⟩ ⟨s(c, d), hp₂⟩ := by
              rw [lineGraph_adj_iff_exists]
              rintro ⟨_, v, hv1, hv2⟩
              simp only [Sym2.mem_iff] at hv1
              rcases hv1 with rfl | rfl
              · exact ha hv2
              · exact hb hv2
            rw [G.incMatrix_of_notMem_incidenceSet (fun h ↦ ha (G.edge_mem_incidenceSet_iff.mp h)),
              G.incMatrix_of_notMem_incidenceSet (fun h ↦ hb (G.edge_mem_incidenceSet_iff.mp h)),
              add_zero]
            simp only [hnadL, ↓reduceIte]

/-- Formula expressing `G.lineGraph.adjMatrix R` over any ring `R` as `(Bᵀ * B) - 2 I`. -/
theorem lineGraph_adjMatrix_eq_transpose_mul_edgeSetIncMatrix_sub_two_smul_one [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj]
    (R : Type*) [Ring R] :
    G.lineGraph.adjMatrix R =
      (G.edgeSetIncMatrix R)ᵀ * G.edgeSetIncMatrix R -
        2 • (1 : Matrix G.edgeSet G.edgeSet R) := by
  rw [G.transpose_mul_edgeSetIncMatrix R, add_sub_cancel_right]

end EdgeSetIncMatrix

/-! ### 2. Line-Graph Spectral Radius Bounds -/

section LineGraphBounds

variable {V : Type*} [Fintype V]

/-- **Line-graph spectral radius upper bound**: for every finite simple graph `G`,
`G.adjSpectralRadius ≤ G.lineGraph.adjSpectralRadius + 2`. -/
theorem adjSpectralRadius_le_adjSpectralRadius_lineGraph_add_two (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] :
    G.adjSpectralRadius ≤ G.lineGraph.adjSpectralRadius + 2 := by
  classical
  rcases isEmpty_or_nonempty G.edgeSet with hE | hE
  · have hbot : G = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro hadj
      exact hE.false ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
    have h0 : G.adjSpectralRadius = 0 := by
      rw [adjSpectralRadius_def, show G.adjMatrix ℝ = (⊥ : SimpleGraph V).adjMatrix ℝ by
        ext u v; simp [adjMatrix_apply, hbot], ← adjSpectralRadius_def]
      exact adjSpectralRadius_bot
    linarith [G.lineGraph.adjSpectralRadius_nonneg]
  · obtain ⟨e₀⟩ := hE
    let _ : Nonempty G.edgeSet := ⟨e₀⟩
    let _ : Nonempty V := by
      rcases e₀ with ⟨p₀, _⟩
      induction p₀ using Sym2.ind with
      | _ a _ => exact ⟨a⟩
    let B : Matrix V G.edgeSet ℝ := G.edgeSetIncMatrix ℝ
    have hB_conj : Bᴴ = Bᵀ := rfl
    have hBt_conj : (Bᵀ)ᴴ = B := rfl
    have hsymm_BtB : (Bᵀ * B).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hsymm_BBt : (B * Bᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hnorm_BtB : ‖B‖ ^ 2 = hsymm_BtB.maxEigenvalue := by
      rw [Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self B,
        hsymm_BtB.maxEigenvalue_eq_eigenvalues₀_zero]
      congr 1
    have hnorm_BBt : ‖Bᵀ‖ ^ 2 = hsymm_BBt.maxEigenvalue := by
      rw [Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self Bᵀ,
        hsymm_BBt.maxEigenvalue_eq_eigenvalues₀_zero]
      congr 1
    have hnorm_eq : ‖Bᵀ‖ = ‖B‖ := by
      rw [← hB_conj, Matrix.l2_opNorm_conjTranspose]
    have hmax_eq : hsymm_BBt.maxEigenvalue = hsymm_BtB.maxEigenvalue := by
      rw [← hnorm_BBt, ← hnorm_BtB, hnorm_eq]
    have hBtB_le : hsymm_BtB.maxEigenvalue ≤ G.lineGraph.adjSpectralRadius + 2 := by
      obtain ⟨v, hv1, heig⟩ := hsymm_BtB.exists_unit_eigenvector_maxEigenvalue
      have hgram : Bᵀ * B = G.lineGraph.adjMatrix ℝ + 2 • (1 : Matrix G.edgeSet G.edgeSet ℝ) :=
        G.transpose_mul_edgeSetIncMatrix ℝ
      have hval : hsymm_BtB.maxEigenvalue = v ⬝ᵥ ((Bᵀ * B) *ᵥ v) := by
        rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
      have hexp :
          v ⬝ᵥ ((Bᵀ * B) *ᵥ v) = v ⬝ᵥ (G.lineGraph.adjMatrix ℝ *ᵥ v) + 2 := by
        rw [hgram, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
          two_nsmul, dotProduct_add, hv1]
        norm_num
      have hray := G.lineGraph.adjSpectralRadius_dotProduct_mulVec_le v
      rw [hv1, mul_one] at hray
      linarith
    obtain ⟨u, _, hu1, heig_u⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    have hgram_V : B * Bᵀ = Matrix.diagonal (fun v ↦ (G.degree v : ℝ)) + G.adjMatrix ℝ :=
      G.edgeSetIncMatrix_mul_transpose_eq_diagonal_add_adjMatrix ℝ
    have hu_val : G.adjSpectralRadius = u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) := by
      rw [heig_u, dotProduct_smul, smul_eq_mul, hu1, mul_one]
    have hdiag_nn : 0 ≤ u ⬝ᵥ (Matrix.diagonal (fun v ↦ (G.degree v : ℝ)) *ᵥ u) := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_nonneg fun v _ ↦ ?_
      have hsq : u v * ((G.degree v : ℝ) * u v) = (G.degree v : ℝ) * u v ^ 2 := by ring
      rw [hsq]
      exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hu_le_BBt : u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) ≤ u ⬝ᵥ ((B * Bᵀ) *ᵥ u) := by
      rw [hgram_V, Matrix.add_mulVec, dotProduct_add]
      linarith
    have hBBt_ray : u ⬝ᵥ ((B * Bᵀ) *ᵥ u) ≤ hsymm_BBt.maxEigenvalue := by
      simpa [hu1] using hsymm_BBt.dotProduct_mulVec_le_maxEigenvalue_mul u
    linarith

/-- If `2 ≤ G.lineGraph.adjSpectralRadius`, then
`G.adjSpectralRadius ≤ 2 * G.lineGraph.adjSpectralRadius`. -/
theorem adjSpectralRadius_le_two_mul_adjSpectralRadius_lineGraph_of_two_le {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdec : DecidableRel G.lineGraph.Adj)
    (h : 2 ≤ G.lineGraph.adjSpectralRadius) :
    G.adjSpectralRadius ≤ 2 * G.lineGraph.adjSpectralRadius := by
  let _ := hdec
  linarith [G.adjSpectralRadius_le_adjSpectralRadius_lineGraph_add_two]

/-- If `G.adjSpectralRadius ≤ 2` and `1 ≤ G.lineGraph.adjSpectralRadius`, then
`G.adjSpectralRadius ≤ 2 * G.lineGraph.adjSpectralRadius`. -/
theorem adjSpectralRadius_le_two_mul_adjSpectralRadius_lineGraph_of_le_two_of_one_le
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdec : DecidableRel G.lineGraph.Adj)
    (hG : G.adjSpectralRadius ≤ 2) (hL : 1 ≤ G.lineGraph.adjSpectralRadius) :
    G.adjSpectralRadius ≤ 2 * G.lineGraph.adjSpectralRadius := by
  let _ := hdec
  linarith

end LineGraphBounds

/-! ### 3. Li–Wang–Van Mieghem (2012) Perturbation Bounds -/

section LiWangVanMieghem

variable {V : Type*} [Fintype V]

private lemma edgeFinset_sdiff_of_eq_sup_edge [DecidableEq V] {F₁ F₂ : SimpleGraph V}
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj] {i j : V} (hij : i ≠ j) (hadj : ¬ F₁.Adj i j)
    (hF₂ : F₂ = F₁ ⊔ SimpleGraph.fromEdgeSet {s(i, j)}) :
    F₂.edgeFinset \ F₁.edgeFinset = {s(i, j)} ∧ F₁.edgeFinset \ F₂.edgeFinset = ∅ := by
  have hle : F₁ ≤ F₂ := hF₂ ▸ le_sup_left
  refine ⟨?_, Finset.sdiff_eq_empty_iff_subset.mpr (edgeFinset_mono hle)⟩
  ext e
  simp only [Finset.mem_sdiff, mem_edgeFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨he2, he1⟩
    rw [hF₂] at he2
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff] at he2
      rcases he2 with hab | ⟨hab, _⟩
      · exact absurd hab he1
      · exact hab
  · rintro rfl
    refine ⟨?_, hadj⟩
    rw [hF₂, mem_edgeSet, sup_adj, fromEdgeSet_adj]
    exact Or.inr ⟨Set.mem_singleton _, hij⟩

private lemma dotProduct_adjMatrix_sub_of_eq_sup_edge {F₁ F₂ : SimpleGraph V}
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj] {i j : V} (hij : i ≠ j) (hadj : ¬ F₁.Adj i j)
    (hF₂ : F₂ = F₁ ⊔ SimpleGraph.fromEdgeSet {s(i, j)}) (z : V → ℝ) :
    z ⬝ᵥ ((F₂.adjMatrix ℝ - F₁.adjMatrix ℝ) *ᵥ z) = 2 * z i * z j := by
  classical
  obtain ⟨hsdiff1, hsdiff2⟩ := edgeFinset_sdiff_of_eq_sup_edge hij hadj hF₂
  rw [dotProduct_adjMatrix_sub_mulVec_self_eq_two_mul_sum_sdiff_edgeFinset F₁ F₂ z,
    hsdiff1, hsdiff2, Finset.sum_singleton, Finset.sum_empty, sub_zero, Sym2.lift_mk]
  ring

/-- **Li–Wang–Van Mieghem (2012) edge-addition upper bound**: if `F₂` is obtained from `F₁` by
adding a single non-edge `s(i, j)` (`i ≠ j`, `¬ F₁.Adj i j`) and `x` is a unit eigenvector of `F₂`
for `F₂.adjSpectralRadius`, then
`0 ≤ ρ(F₂) - ρ(F₁) ≤ 2 x_i x_j ≤ 1`. -/
theorem adjSpectralRadius_edge_add_upper_bound {F₁ F₂ : SimpleGraph V}
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj] {i j : V} (hij : i ≠ j) (hadj : ¬ F₁.Adj i j)
    (hF₂ : F₂ = F₁ ⊔ SimpleGraph.fromEdgeSet {s(i, j)}) {x : V → ℝ} (hx1 : x ⬝ᵥ x = 1)
    (heig : F₂.adjMatrix ℝ *ᵥ x = F₂.adjSpectralRadius • x) :
    0 ≤ F₂.adjSpectralRadius - F₁.adjSpectralRadius ∧
      F₂.adjSpectralRadius - F₁.adjSpectralRadius ≤ 2 * x i * x j ∧
      2 * x i * x j ≤ 1 := by
  classical
  have hle : F₁ ≤ F₂ := hF₂ ▸ le_sup_left
  have hmono : F₁.adjSpectralRadius ≤ F₂.adjSpectralRadius := adjSpectralRadius_mono hle
  have hquad := dotProduct_adjMatrix_sub_of_eq_sup_edge hij hadj hF₂ x
  have hxF₂ : x ⬝ᵥ (F₂.adjMatrix ℝ *ᵥ x) = F₂.adjSpectralRadius := by
    rw [heig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
  have hxF₁ : x ⬝ᵥ (F₁.adjMatrix ℝ *ᵥ x) ≤ F₁.adjSpectralRadius := by
    simpa [hx1] using F₁.adjSpectralRadius_dotProduct_mulVec_le x
  have hdiff :
      F₂.adjSpectralRadius - F₁.adjSpectralRadius ≤ 2 * x i * x j := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hxF₂] at hquad
    linarith
  have hpair : x i ^ 2 + x j ^ 2 ≤ 1 := by
    have hsub : ∑ k ∈ ({i, j} : Finset V), x k ^ 2 ≤ ∑ k : V, x k ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ sq_nonneg (x k)
    rw [Finset.sum_pair hij] at hsub
    have hsq_eq : ∑ k : V, x k ^ 2 = x ⬝ᵥ x := by
      simp only [dotProduct, sq]
    linarith
  have h2ij : 2 * x i * x j ≤ 1 := by
    nlinarith [sq_nonneg (x i - x j)]
  exact ⟨sub_nonneg.mpr hmono, hdiff, h2ij⟩

/-- **Li–Wang–Van Mieghem (2012) edge-addition lower bound**: if `F₂` is obtained from `F₁` by
adding a single non-edge `s(i, j)` (`i ≠ j`, `¬ F₁.Adj i j`) and `w` is a strictly positive unit
eigenvector of `F₁` for `F₁.adjSpectralRadius`, then
`0 < 2 w_i w_j ≤ ρ(F₂) - ρ(F₁)`. -/
theorem adjSpectralRadius_edge_add_lower_bound {F₁ F₂ : SimpleGraph V}
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj] {i j : V} (hij : i ≠ j) (hadj : ¬ F₁.Adj i j)
    (hF₂ : F₂ = F₁ ⊔ SimpleGraph.fromEdgeSet {s(i, j)}) {w : V → ℝ} (hw_pos : ∀ k, 0 < w k)
    (hw1 : w ⬝ᵥ w = 1) (heig : F₁.adjMatrix ℝ *ᵥ w = F₁.adjSpectralRadius • w) :
    0 < 2 * w i * w j ∧ 2 * w i * w j ≤ F₂.adjSpectralRadius - F₁.adjSpectralRadius := by
  have hquad := dotProduct_adjMatrix_sub_of_eq_sup_edge hij hadj hF₂ w
  have hwF₁ : w ⬝ᵥ (F₁.adjMatrix ℝ *ᵥ w) = F₁.adjSpectralRadius := by
    rw [heig, dotProduct_smul, smul_eq_mul, hw1, mul_one]
  have hwF₂ : w ⬝ᵥ (F₂.adjMatrix ℝ *ᵥ w) ≤ F₂.adjSpectralRadius := by
    simpa [hw1] using F₂.adjSpectralRadius_dotProduct_mulVec_le w
  have hle : 2 * w i * w j ≤ F₂.adjSpectralRadius - F₁.adjSpectralRadius := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hwF₁] at hquad
    linarith
  exact ⟨mul_pos (mul_pos two_pos (hw_pos i)) (hw_pos j), hle⟩

/-- **Li–Wang–Van Mieghem (2012) two-sided edge-addition theorem**: when `F₁` is connected and
`F₂ = F₁ ⊔ fromEdgeSet {s(i, j)}` (`i ≠ j`, `¬ F₁.Adj i j`), there exist positive unit Perron
eigenvectors `w` of `F₁` and `x` of `F₂` such that
`0 < 2 w_i w_j ≤ ρ(F₂) - ρ(F₁) ≤ 2 x_i x_j ≤ 1`. -/
theorem Connected.exists_edge_add_spectralRadius_bounds {F₁ F₂ : SimpleGraph V}
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj] (hF₁ : F₁.Connected) {i j : V} (hij : i ≠ j)
    (hadj : ¬ F₁.Adj i j) (hF₂ : F₂ = F₁ ⊔ SimpleGraph.fromEdgeSet {s(i, j)}) :
    ∃ (w x : V → ℝ),
      (∀ k, 0 < w k) ∧ w ⬝ᵥ w = 1 ∧ F₁.adjMatrix ℝ *ᵥ w = F₁.adjSpectralRadius • w ∧
      (∀ k, 0 < x k) ∧ x ⬝ᵥ x = 1 ∧ F₂.adjMatrix ℝ *ᵥ x = F₂.adjSpectralRadius • x ∧
      0 < 2 * w i * w j ∧
      2 * w i * w j ≤ F₂.adjSpectralRadius - F₁.adjSpectralRadius ∧
      F₂.adjSpectralRadius - F₁.adjSpectralRadius ≤ 2 * x i * x j ∧
      2 * x i * x j ≤ 1 := by
  obtain ⟨w, hw_pos, hw1, heig_w⟩ := hF₁.exists_pos_unit_eigenvector_adjSpectralRadius
  have hF₂_conn : F₂.Connected := hF₁.mono (hF₂ ▸ le_sup_left)
  obtain ⟨x, hx_pos, hx1, heig_x⟩ := hF₂_conn.exists_pos_unit_eigenvector_adjSpectralRadius
  obtain ⟨hpos, hlow⟩ := adjSpectralRadius_edge_add_lower_bound hij hadj hF₂ hw_pos hw1 heig_w
  obtain ⟨_, hupp, hle1⟩ := adjSpectralRadius_edge_add_upper_bound hij hadj hF₂ hx1 heig_x
  exact ⟨w, x, hw_pos, hw1, heig_w, hx_pos, hx1, heig_x, hpos, hlow, hupp, hle1⟩

/-- Deleting a vertex `i` from a finite simple graph `F` does not increase the adjacency spectral
radius: `(F.induce {v : V | v ≠ i}).adjSpectralRadius ≤ F.adjSpectralRadius`. -/
theorem adjSpectralRadius_induce_ne_le [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (i : V) [DecidableRel (F.induce {v : V | v ≠ i}).Adj] :
    (F.induce {v : V | v ≠ i}).adjSpectralRadius ≤ F.adjSpectralRadius :=
  F.adjSpectralRadius_induce_le {v : V | v ≠ i}

/-- **Li–Wang–Van Mieghem (2012) vertex-deletion bounds**: if `F` is a connected finite simple
graph on at least `2` vertices and `x` is a positive unit eigenvector of `F` for
`F.adjSpectralRadius`, then
`(1 - 2 x_i^2) ρ(F) ≤ ρ(F.induce {v | v ≠ i}) ≤ ρ(F)`. -/
theorem Connected.adjSpectralRadius_induce_ne_bounds [DecidableEq V] {F : SimpleGraph V}
    [DecidableRel F.Adj] (hF : F.Connected) (hcard : 2 ≤ Fintype.card V) (i : V)
    [DecidableRel (F.induce {v : V | v ≠ i}).Adj] {x : V → ℝ} (hx_pos : ∀ k, 0 < x k)
    (hx1 : x ⬝ᵥ x = 1) (heig : F.adjMatrix ℝ *ᵥ x = F.adjSpectralRadius • x) :
    (1 - 2 * x i ^ 2) * F.adjSpectralRadius ≤ (F.induce {v : V | v ≠ i}).adjSpectralRadius ∧
      (F.induce {v : V | v ≠ i}).adjSpectralRadius ≤ F.adjSpectralRadius := by
  let S : Set V := {v : V | v ≠ i}
  let F' : SimpleGraph S := F.induce S
  obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card hcard i
  have hSne : S.Nonempty := ⟨j, hji⟩
  have hSlt : S ≠ Set.univ := fun huniv ↦ by
    have hi : i ∈ S := huniv ▸ Set.mem_univ i
    exact hi rfl
  have hupper : F'.adjSpectralRadius ≤ F.adjSpectralRadius :=
    (hF.adjSpectralRadius_induce_lt_of_ssubset hSne hSlt).le
  let y : S → ℝ := fun v ↦ x v.1
  have hy_ne : y ≠ 0 := Function.ne_iff.mpr ⟨⟨j, hji⟩, (hx_pos j).ne'⟩
  have hy_dot : y ⬝ᵥ y = 1 - x i ^ 2 := by
    have hsplit : ∑ v : V, x v * x v =
        x i * x i + ∑ v ∈ (Finset.univ.erase i), x v * x v := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have herase : (∑ v : S, x v.1 * x v.1) = ∑ v ∈ Finset.univ.erase i, x v * x v := by
      refine Finset.sum_bij (fun (v : S) _ ↦ v.1)
        (fun v _ ↦ Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [dotProduct] at hx1 ⊢
    change (∑ v : S, x v.1 * x v.1) = 1 - x i ^ 2
    linarith [show x i * x i = x i ^ 2 by ring]
  have hy_pos : 0 < y ⬝ᵥ y := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := y)).mpr hy_ne
  have hy_quad : y ⬝ᵥ (F'.adjMatrix ℝ *ᵥ y) = (1 - 2 * x i ^ 2) * F.adjSpectralRadius := by
    have hsum_y : y ⬝ᵥ (F'.adjMatrix ℝ *ᵥ y) =
        ∑ u ∈ Finset.univ.erase i, ∑ v ∈ Finset.univ.erase i, x u * F.adjMatrix ℝ u v * x v := by
      have h0 :
          y ⬝ᵥ (F'.adjMatrix ℝ *ᵥ y) =
            ∑ u : S, ∑ v : S, x u.1 * F.adjMatrix ℝ u.1 v.1 * x v.1 := by
        simp only [dotProduct, Matrix.mulVec, y, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [F', induce_adj, adjMatrix_apply]
        ring
      rw [h0]
      refine Finset.sum_bij (fun (u : S) _ ↦ u.1)
        (fun u _ ↦ Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun u hu ↦ ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩)
        (fun u _ ↦ ?_)
      refine Finset.sum_bij (fun (v : S) _ ↦ v.1)
        (fun v _ ↦ Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hrow_i : ∑ v : V, F.adjMatrix ℝ i v * x v = F.adjSpectralRadius * x i := by
      simpa [Matrix.mulVec, dotProduct] using congrFun heig i
    have hcol_i : ∑ u : V, x u * F.adjMatrix ℝ u i = F.adjSpectralRadius * x i := by
      have hcomm : ∑ u : V, x u * F.adjMatrix ℝ u i = ∑ u : V, F.adjMatrix ℝ i u * x u :=
        Finset.sum_congr rfl fun u _ ↦ by
          rw [← Matrix.transpose_apply (F.adjMatrix ℝ) i u, F.transpose_adjMatrix, mul_comm]
      rw [hcomm, hrow_i]
    have hx_quad : x ⬝ᵥ (F.adjMatrix ℝ *ᵥ x) = F.adjSpectralRadius := by
      rw [heig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
    have hx_expand :
        x ⬝ᵥ (F.adjMatrix ℝ *ᵥ x) =
          (∑ u ∈ Finset.univ.erase i, ∑ v ∈ Finset.univ.erase i, x u * F.adjMatrix ℝ u v * x v) +
            2 * x i ^ 2 * F.adjSpectralRadius := by
      have h1 :
          x ⬝ᵥ (F.adjMatrix ℝ *ᵥ x) =
            ∑ u : V, ∑ v : V, x u * F.adjMatrix ℝ u v * x v := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hfirst :
          (∑ v : V, x i * F.adjMatrix ℝ i v * x v) = F.adjSpectralRadius * x i ^ 2 := by
        calc (∑ v : V, x i * F.adjMatrix ℝ i v * x v)
            = x i * ∑ v : V, F.adjMatrix ℝ i v * x v := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = x i * (F.adjSpectralRadius * x i) := by rw [hrow_i]
          _ = F.adjSpectralRadius * x i ^ 2 := by ring
      have hrest :
          (∑ u ∈ Finset.univ.erase i, ∑ v : V, x u * F.adjMatrix ℝ u v * x v) =
            (∑ u ∈ Finset.univ.erase i, x u * F.adjMatrix ℝ u i * x i) +
              ∑ u ∈ Finset.univ.erase i, ∑ v ∈ Finset.univ.erase i,
                x u * F.adjMatrix ℝ u v * x v := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hcol_erase :
          (∑ u ∈ Finset.univ.erase i, x u * F.adjMatrix ℝ u i * x i) =
            F.adjSpectralRadius * x i ^ 2 := by
        have hdiag0 : x i * F.adjMatrix ℝ i i * x i = 0 := by simp
        have hfull :
            (∑ u : V, x u * F.adjMatrix ℝ u i * x i) =
              ∑ u ∈ Finset.univ.erase i, x u * F.adjMatrix ℝ u i * x i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag0, zero_add]
        rw [← hfull]
        calc (∑ u : V, x u * F.adjMatrix ℝ u i * x i)
            = (∑ u : V, x u * F.adjMatrix ℝ u i) * x i := (Finset.sum_mul _ _ _).symm
          _ = (F.adjSpectralRadius * x i) * x i := by rw [hcol_i]
          _ = F.adjSpectralRadius * x i ^ 2 := by ring
      rw [hfirst, hrest, hcol_erase]
      ring
    rw [hsum_y]
    linarith [show (1 - 2 * x i ^ 2) * F.adjSpectralRadius =
      F.adjSpectralRadius - 2 * x i ^ 2 * F.adjSpectralRadius by ring]
  have h1_sub_pos : 0 < 1 - x i ^ 2 := by linarith
  have hray_ge := F'.le_adjSpectralRadius_of_dotProduct_mulVec hy_ne
    (r := ((1 - 2 * x i ^ 2) * F.adjSpectralRadius) / (1 - x i ^ 2))
    (by rw [hy_dot, div_mul_cancel₀ _ h1_sub_pos.ne', hy_quad])
  have hmul_le :
      (1 - 2 * x i ^ 2) * F.adjSpectralRadius ≤ F'.adjSpectralRadius * (1 - x i ^ 2) :=
    (div_le_iff₀ h1_sub_pos).mp hray_ge
  have hrho_nn : 0 ≤ F'.adjSpectralRadius := F'.adjSpectralRadius_nonneg
  have h1_sub_le : F'.adjSpectralRadius * (1 - x i ^ 2) ≤ F'.adjSpectralRadius := by
    nlinarith [sq_nonneg (x i)]
  exact ⟨hmul_le.trans h1_sub_le, hupper⟩

/-- **Li–Wang–Van Mieghem (2012) edge-relocation bound**: if `F_mid` is obtained from `F₁` by
adding a single non-edge `s(u, v)` and also obtained from `F₂` by adding a single non-edge
`s(a, b)`, then `|F₂.adjSpectralRadius - F₁.adjSpectralRadius| ≤ 1`. -/
theorem adjSpectralRadius_abs_sub_le_one_of_edge_relocate
    {F₁ F₂ F_mid : SimpleGraph V} [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
    {u v a b : V} (huv : u ≠ v) (hnuv : ¬ F₁.Adj u v)
    (hmid₁ : F_mid = F₁ ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) (hab : a ≠ b) (hnab : ¬ F₂.Adj a b)
    (hmid₂ : F_mid = F₂ ⊔ SimpleGraph.fromEdgeSet {s(a, b)}) :
    |F₂.adjSpectralRadius - F₁.adjSpectralRadius| ≤ 1 := by
  classical
  have : Nonempty V := ⟨u⟩
  obtain ⟨x, _, hx1, heig⟩ := F_mid.exists_unit_nonneg_eigenvector_adjSpectralRadius
  obtain ⟨h1_nn, h1_le, h1_one⟩ := adjSpectralRadius_edge_add_upper_bound huv hnuv hmid₁ hx1 heig
  obtain ⟨h2_nn, h2_le, h2_one⟩ := adjSpectralRadius_edge_add_upper_bound hab hnab hmid₂ hx1 heig
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma adjSpectralRadius_induce_ne_eq_of_isIsolated [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V) [DecidableRel (G.induce {v : V | v ≠ b}).Adj]
    (hb : ∀ w, ¬ G.Adj b w) :
    (G.induce {v : V | v ≠ b}).adjSpectralRadius = G.adjSpectralRadius := by
  classical
  refine le_antisymm (G.adjSpectralRadius_induce_ne_le b) ?_
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjSpectralRadius_isEmpty]
    exact (G.induce {v : V | v ≠ b}).adjSpectralRadius_nonneg
  · obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    by_cases hρ0 : G.adjSpectralRadius = 0
    · rw [hρ0]
      exact (G.induce {v : V | v ≠ b}).adjSpectralRadius_nonneg
    · have hrow_b : (G.adjMatrix ℝ *ᵥ x) b = 0 := by
        simp only [Matrix.mulVec, dotProduct, adjMatrix_apply]
        exact Finset.sum_eq_zero fun w _ ↦ by simp [hb w]
      have hxb0 : x b = 0 := by
        have hmul : G.adjSpectralRadius * x b = 0 := by
          simpa [hrow_b] using congrFun heig b
        exact (mul_eq_zero.mp hmul).resolve_left hρ0
      let S : Set V := {v : V | v ≠ b}
      let y : S → ℝ := fun v ↦ x v.1
      have hy1 : y ⬝ᵥ y = 1 := by
        have hsplit : ∑ v : V, x v * x v =
            x b * x b + ∑ v ∈ Finset.univ.erase b, x v * x v := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
        have herase : (∑ v : S, x v.1 * x v.1) = ∑ v ∈ Finset.univ.erase b, x v * x v := by
          refine Finset.sum_bij (fun (v : S) _ ↦ v.1)
            (fun v _ ↦ Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [dotProduct] at hx1 ⊢
        change (∑ v : S, x v.1 * x v.1) = 1
        rw [hxb0, zero_mul, zero_add] at hsplit
        linarith
      have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy1
      have hquad : y ⬝ᵥ ((G.induce S).adjMatrix ℝ *ᵥ y) = G.adjSpectralRadius := by
        have hx_quad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.adjSpectralRadius := by
          rw [heig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
        have hx_eq :
            x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
              ∑ u ∈ Finset.univ.erase b, ∑ v ∈ Finset.univ.erase b,
                x u * G.adjMatrix ℝ u v * x v := by
          have h1 :
              x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
                ∑ u : V, ∑ v : V, x u * G.adjMatrix ℝ u v * x v := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
          rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
          have hb1 : ∑ v : V, x b * G.adjMatrix ℝ b v * x v = 0 := by simp [hxb0]
          rw [hb1, zero_add]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
          have hb2 : x u * G.adjMatrix ℝ u b * x b = 0 := by simp [hxb0]
          rw [hb2, zero_add]
        have hy_eq :
            y ⬝ᵥ ((G.induce S).adjMatrix ℝ *ᵥ y) =
              ∑ u ∈ Finset.univ.erase b, ∑ v ∈ Finset.univ.erase b,
                x u * G.adjMatrix ℝ u v * x v := by
          have h0 :
              y ⬝ᵥ ((G.induce S).adjMatrix ℝ *ᵥ y) =
                ∑ u : S, ∑ v : S, x u.1 * G.adjMatrix ℝ u.1 v.1 * x v.1 := by
            simp only [dotProduct, Matrix.mulVec, y, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            simp only [induce_adj, adjMatrix_apply]
            ring
          rw [h0]
          refine Finset.sum_bij (fun (u : S) _ ↦ u.1)
            (fun u _ ↦ Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun u hu ↦ ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩)
            (fun u _ ↦ ?_)
          refine Finset.sum_bij (fun (v : S) _ ↦ v.1)
            (fun v _ ↦ Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        linarith
      exact (G.induce S).le_adjSpectralRadius_of_dotProduct_mulVec hy_ne
        (r := G.adjSpectralRadius) (by rw [hy1, mul_one, hquad])

/-- **Li–Wang–Van Mieghem (2012) pendant-vertex merge bound**: if `F₁.degree b ≤ 1`,
`F₀ = F₁ ⊔ fromEdgeSet {s(b, c)}`, and `F₂ : SimpleGraph {v : V | v ≠ b}` is sandwiched between
`F₀.induce {v : V | v ≠ b}` and `(F₀.induce {v : V | v ≠ b}) ⊔
fromEdgeSet {s(⟨a, hab⟩, ⟨c, hcb⟩)}` (`a ≠ c`, `¬ F₀.Adj a c`), then
`|F₂.adjSpectralRadius - F₁.adjSpectralRadius| ≤ 1`. -/
theorem adjSpectralRadius_abs_sub_le_one_of_vertex_merge [DecidableEq V] {F₀ F₁ : SimpleGraph V}
    [DecidableRel F₁.Adj] {a b c : V} (hdeg : F₁.degree b ≤ 1)
    (hF₀ : F₀ = F₁ ⊔ SimpleGraph.fromEdgeSet {s(b, c)})
    (F₂ : SimpleGraph {v : V | v ≠ b}) [DecidableRel F₂.Adj]
    (hF₂_ge : F₀.induce {v : V | v ≠ b} ≤ F₂) (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c)
    (hnac : ¬ F₀.Adj a c)
    (hF₂_le : F₂ ≤ (F₀.induce {v : V | v ≠ b}) ⊔ SimpleGraph.fromEdgeSet {s(⟨a, hab⟩, ⟨c, hcb⟩)}) :
    |F₂.adjSpectralRadius - F₁.adjSpectralRadius| ≤ 1 := by
  classical
  let S : Set V := {v : V | v ≠ b}
  have hind_eq : F₀.induce S = F₁.induce S := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [induce_adj, hF₀, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
    constructor
    · rintro (huv | ⟨hs, _⟩)
      · exact huv
      · simp only [Sym2.eq_iff] at hs
        rcases hs with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact absurd rfl hu
        · exact absurd rfl hv
    · exact Or.inl
  let F₁' : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ b ∧ v ≠ b ∧ F₁.Adj u v
      symm := ⟨fun _ _ ⟨hu, hv, huv⟩ ↦ ⟨hv, hu, huv.symm⟩⟩
      loopless := ⟨fun u ⟨_, _, huu⟩ ↦ F₁.loopless.irrefl u huu⟩ }
  have hb_iso : ∀ w, ¬ F₁'.Adj b w := fun _ ⟨hb_ne, _, _⟩ ↦ hb_ne rfl
  have hind_F₁' : F₁'.induce S = F₁.induce S := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    have hu' : u ≠ b := hu
    have hv' : v ≠ b := hv
    simp [F₁', hu', hv']
  have hρ_F₁'_ind : (F₁'.induce S).adjSpectralRadius = (F₀.induce S).adjSpectralRadius := by
    have heq : F₁'.induce S = F₀.induce S := hind_F₁'.trans hind_eq.symm
    let e : F₁'.induce S ≃g F₀.induce S :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {x y} ↦ by simp [heq] }
    exact e.adjSpectralRadius_eq
  have hρ_F₁' : F₁'.adjSpectralRadius = (F₀.induce S).adjSpectralRadius := by
    rw [← F₁'.adjSpectralRadius_induce_ne_eq_of_isIsolated b hb_iso, hρ_F₁'_ind]
  have hF₁_le : F₁.adjSpectralRadius ≤ F₁'.adjSpectralRadius + 1 := by
    rcases (F₁.neighborFinset b).eq_empty_or_nonempty with hemp | hne
    · have hF₁_eq : F₁ = F₁' := by
        ext u v
        simp only [F₁']
        constructor
        · intro huv
          refine ⟨fun hub ↦ ?_, fun hvb ↦ ?_, huv⟩
          · subst hub
            have hmem : v ∈ F₁.neighborFinset u := (F₁.mem_neighborFinset u v).mpr huv
            rw [hemp] at hmem
            exact absurd hmem (Finset.notMem_empty v)
          · subst hvb
            have hmem : u ∈ F₁.neighborFinset v := (F₁.mem_neighborFinset v u).mpr huv.symm
            rw [hemp] at hmem
            exact absurd hmem (Finset.notMem_empty u)
        · exact fun ⟨_, _, huv⟩ ↦ huv
      have heq_ρ : F₁.adjSpectralRadius = F₁'.adjSpectralRadius := by
        rw [adjSpectralRadius_def, adjSpectralRadius_def,
          show F₁.adjMatrix ℝ = F₁'.adjMatrix ℝ by ext u v; simp [adjMatrix_apply, hF₁_eq]]
      linarith
    · have hcard1 : (F₁.neighborFinset b).card = 1 := by
        have hpos : 0 < (F₁.neighborFinset b).card := Finset.card_pos.mpr hne
        have hle1 : (F₁.neighborFinset b).card ≤ 1 := by
          simpa [card_neighborFinset_eq_degree] using hdeg
        omega
      obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hcard1
      have hbd : F₁.Adj b d := by
        rw [← F₁.mem_neighborFinset, hd_eq]
        exact Finset.mem_singleton_self d
      have hne_bd : b ≠ d := F₁.ne_of_adj hbd
      have hnbd' : ¬ F₁'.Adj b d := hb_iso d
      have hF₁_sup : F₁ = F₁' ⊔ SimpleGraph.fromEdgeSet {s(b, d)} := by
        ext u v
        simp only [F₁', sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
        constructor
        · intro huv
          by_cases hub : u = b
          · subst hub
            have hv_mem : v ∈ F₁.neighborFinset u := (F₁.mem_neighborFinset u v).mpr huv
            rw [hd_eq, Finset.mem_singleton] at hv_mem
            subst hv_mem
            exact Or.inr ⟨rfl, F₁.ne_of_adj huv⟩
          · by_cases hvb : v = b
            · subst hvb
              have hu_mem : u ∈ F₁.neighborFinset v := (F₁.mem_neighborFinset v u).mpr huv.symm
              rw [hd_eq, Finset.mem_singleton] at hu_mem
              subst hu_mem
              exact Or.inr ⟨Sym2.eq_swap, F₁.ne_of_adj huv⟩
            · exact Or.inl ⟨hub, hvb, huv⟩
        · rintro (⟨_, _, huv⟩ | ⟨hs, _⟩)
          · exact huv
          · simp only [Sym2.eq_iff] at hs
            rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hbd
            · exact hbd.symm
      have : Nonempty V := ⟨b⟩
      obtain ⟨x, _, hx1, heig⟩ := F₁.exists_unit_nonneg_eigenvector_adjSpectralRadius
      obtain ⟨_, hupp, hle1⟩ :=
        adjSpectralRadius_edge_add_upper_bound hne_bd hnbd' hF₁_sup hx1 heig
      linarith
  have hF₁_le_F₂ : F₁.adjSpectralRadius ≤ F₂.adjSpectralRadius + 1 := by
    have hmono := adjSpectralRadius_mono hF₂_ge
    linarith
  have hF₂_le_F₁ : F₂.adjSpectralRadius ≤ F₁.adjSpectralRadius + 1 := by
    let ha' : S := ⟨a, hab⟩
    let hc' : S := ⟨c, hcb⟩
    have hac' : ha' ≠ hc' := fun h ↦ hac (congrArg Subtype.val h)
    have hnac' : ¬ (F₀.induce S).Adj ha' hc' := hnac
    let F_top : SimpleGraph S := (F₀.induce S) ⊔ SimpleGraph.fromEdgeSet {s(ha', hc')}
    have : Nonempty S := ⟨ha'⟩
    obtain ⟨y, _, hy1, heig_y⟩ := F_top.exists_unit_nonneg_eigenvector_adjSpectralRadius
    obtain ⟨_, hupp, hle1⟩ :=
      adjSpectralRadius_edge_add_upper_bound hac' hnac' (rfl : F_top = _) hy1 heig_y
    have hmono1 : F₂.adjSpectralRadius ≤ F_top.adjSpectralRadius := adjSpectralRadius_mono hF₂_le
    have hmono2 : (F₀.induce S).adjSpectralRadius ≤ F₁.adjSpectralRadius := by
      let e : F₀.induce S ≃g F₁.induce S :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := fun {x y} ↦ by simp [hind_eq] }
      rw [e.adjSpectralRadius_eq]
      exact F₁.adjSpectralRadius_induce_ne_le b
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end LiWangVanMieghem

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Canonical map sending `i : Fin 3` to the `i`-th edge `s(0, i.succ)` of
`starGraph (0 : Fin 4)`. -/
def starGraphFinFourEdgeOfFin (i : Fin 3) : (starGraph (0 : Fin 4)).edgeSet :=
  ⟨s(0, i.succ), by simp [starGraph_adj, (Fin.succ_ne_zero i).symm]⟩

private lemma starGraphFinFourEdgeOfFin_injective :
    Function.Injective starGraphFinFourEdgeOfFin := by
  intro i j hij
  have hs : s(0, i.succ) = s(0, j.succ) := congrArg Subtype.val hij
  simp only [Sym2.eq_iff] at hs
  rcases hs with ⟨_, h⟩ | ⟨h0, _⟩
  · exact Fin.succ_injective _ h
  · exact absurd h0 (Fin.succ_ne_zero j).symm

/-- Canonical isomorphism identifying the line graph of the `3`-leaf star `starGraph (0 : Fin 4)`
(`K_{1,3}`) with the complete graph `⊤ : SimpleGraph (Fin 3)` (`K₃`). -/
def starGraphFinFourLineGraphIsoTop :
    (starGraph (0 : Fin 4)).lineGraph ≃g (⊤ : SimpleGraph (Fin 3)) where
  toFun e :=
    if h0 : e.1 = s(0, 1) then 0
    else if h1 : e.1 = s(0, 2) then 1
    else 2
  invFun := starGraphFinFourEdgeOfFin
  left_inv e := by
    rcases e with ⟨p, hp⟩
    induction p using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet, starGraph_adj] at hp
      rcases hp with ⟨huv, rfl | rfl⟩
      · fin_cases v
        · exact absurd rfl huv
        · simp [starGraphFinFourEdgeOfFin]
        · simp [starGraphFinFourEdgeOfFin]
        · simp [starGraphFinFourEdgeOfFin]
      · fin_cases u
        · exact absurd rfl huv
        · simp [starGraphFinFourEdgeOfFin, Sym2.eq_swap]
        · simp [starGraphFinFourEdgeOfFin, Sym2.eq_swap]
        · simp [starGraphFinFourEdgeOfFin, Sym2.eq_swap]
  right_inv i := by
    fin_cases i <;> simp [starGraphFinFourEdgeOfFin]
  map_rel_iff' := by
    intro e₁ e₂
    have hleft : ∀ e : (starGraph (0 : Fin 4)).edgeSet,
        starGraphFinFourEdgeOfFin (if h0 : e.1 = s(0, 1) then (0 : Fin 3)
          else if h1 : e.1 = s(0, 2) then 1
          else 2) = e := by
      intro e
      rcases e with ⟨p, hp⟩
      induction p using Sym2.ind with
      | _ u v =>
        rw [mem_edgeSet, starGraph_adj] at hp
        rcases hp with ⟨huv, rfl | rfl⟩
        · fin_cases v
          · exact absurd rfl huv
          · simp [starGraphFinFourEdgeOfFin]
          · simp [starGraphFinFourEdgeOfFin]
          · simp [starGraphFinFourEdgeOfFin]
        · fin_cases u
          · exact absurd rfl huv
          · simp [starGraphFinFourEdgeOfFin, Sym2.eq_swap]
          · simp [starGraphFinFourEdgeOfFin, Sym2.eq_swap]
          · simp [starGraphFinFourEdgeOfFin, Sym2.eq_swap]
    set i₁ := if h0 : e₁.1 = s(0, 1) then (0 : Fin 3) else if h1 : e₁.1 = s(0, 2) then 1 else 2
    set i₂ := if h0 : e₂.1 = s(0, 1) then (0 : Fin 3) else if h1 : e₂.1 = s(0, 2) then 1 else 2
    have he₁ : e₁ = starGraphFinFourEdgeOfFin i₁ := (hleft e₁).symm
    have he₂ : e₂ = starGraphFinFourEdgeOfFin i₂ := (hleft e₂).symm
    change (i₁ ≠ i₂) ↔ (starGraph (0 : Fin 4)).lineGraph.Adj e₁ e₂
    rw [he₁, he₂, lineGraph_adj_iff_exists]
    simp only [ne_eq, starGraphFinFourEdgeOfFin_injective.eq_iff]
    refine ⟨fun hne ↦ ⟨hne, 0, ?_, ?_⟩, fun ⟨hne, _⟩ ↦ hne⟩
    · simp [starGraphFinFourEdgeOfFin]
    · simp [starGraphFinFourEdgeOfFin]

/-- Inverse evaluation of `SimpleGraph.starGraphFinFourLineGraphIsoTop` on underlying pairs. -/
@[simp]
theorem starGraphFinFourLineGraphIsoTop_symm_apply_coe (i : Fin 3) :
    (starGraphFinFourLineGraphIsoTop.symm i).1 = s(0, i.succ) :=
  rfl

/-- Concrete `[Nontrivial]` incidence-Gram and spectral witness on `starGraph (0 : Fin 4)`
(`K_{1,3}`): `Bᵀ * B = A(L(K_{1,3})) + 2 I` and `ρ(L(K_{1,3})) = 2`. -/
theorem transpose_mul_edgeSetIncMatrix_starGraph_fin_four
    (hdec : DecidableRel (starGraph (0 : Fin 4)).lineGraph.Adj) :
    ((starGraph (0 : Fin 4)).edgeSetIncMatrix ℝ)ᵀ *
      (starGraph (0 : Fin 4)).edgeSetIncMatrix ℝ =
      (starGraph (0 : Fin 4)).lineGraph.adjMatrix ℝ +
        2 • (1 : Matrix (starGraph (0 : Fin 4)).edgeSet (starGraph (0 : Fin 4)).edgeSet ℝ) ∧
      (starGraph (0 : Fin 4)).lineGraph.adjSpectralRadius = 2 := by
  let _ := hdec
  refine ⟨(starGraph (0 : Fin 4)).transpose_mul_edgeSetIncMatrix ℝ, ?_⟩
  rw [starGraphFinFourLineGraphIsoTop.adjSpectralRadius_eq, adjSpectralRadius_top,
    Fintype.card_fin]
  norm_num

/-- On `Fin 3`, `completeGraph (Fin 3)` (`K₃`) equals `pathGraph 3` (`P₃`) plus the non-edge
`s(0, 2)`. -/
theorem completeGraph_fin_three_eq_pathGraph_three_sup_edge :
    completeGraph (Fin 3) = pathGraph 3 ⊔ SimpleGraph.fromEdgeSet {s(0, 2)} := by
  ext a b
  simp only [top_adj, sup_adj, pathGraph_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  fin_cases a <;> fin_cases b <;> decide

/-- Concrete `[Nontrivial]` strict Li–Wang–Van Mieghem witness on
`pathGraph 3 < completeGraph (Fin 3)` (`P₃ < K₃`): the Perron eigenvectors
`w = (1/2, √2/2, 1/2)` and `x = (1/√3, 1/√3, 1/√3)` satisfy
`0 < 2 w_0 w_2 = 1/2 < 2 - √2 = ρ(K₃) - ρ(P₃) < 2/3 = 2 x_0 x_2 < 1`. -/
theorem strict_edge_add_spectralRadius_bounds_pathGraph_three :
    ∃ (w x : Fin 3 → ℝ),
      (∀ k, 0 < w k) ∧ w ⬝ᵥ w = 1 ∧
      (pathGraph 3).adjMatrix ℝ *ᵥ w = (pathGraph 3).adjSpectralRadius • w ∧
      (∀ k, 0 < x k) ∧ x ⬝ᵥ x = 1 ∧
      (completeGraph (Fin 3)).adjMatrix ℝ *ᵥ x = (completeGraph (Fin 3)).adjSpectralRadius • x ∧
      0 < 2 * w 0 * w 2 ∧
      2 * w 0 * w 2 < (completeGraph (Fin 3)).adjSpectralRadius - (pathGraph 3).adjSpectralRadius ∧
      (completeGraph (Fin 3)).adjSpectralRadius - (pathGraph 3).adjSpectralRadius < 2 * x 0 * x 2 ∧
      2 * x 0 * x 2 < 1 := by
  let w : Fin 3 → ℝ := ![1 / 2, √2 / 2, 1 / 2]
  let x : Fin 3 → ℝ := Function.const (Fin 3) (1 / √3)
  have hsqrt2_sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hw_pos : ∀ k, 0 < w k := fun k ↦ by fin_cases k <;> norm_num [w]
  have hw1 : w ⬝ᵥ w = 1 := by
    simp only [w, dotProduct, Fin.sum_univ_three]
    norm_num
    linarith
  have heig_w : (pathGraph 3).adjMatrix ℝ *ᵥ w = (pathGraph 3).adjSpectralRadius • w := by
    rw [adjSpectralRadius_pathGraph_three]
    ext k
    fin_cases k
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply, pathGraph_adj,
        Pi.smul_apply, smul_eq_mul, w]
      norm_num
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply, pathGraph_adj,
        Pi.smul_apply, smul_eq_mul, w]
      norm_num
      linarith [show √2 * (√2 / 2) = (√2 * √2) / 2 by ring]
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply, pathGraph_adj,
        Pi.smul_apply, smul_eq_mul, w]
      norm_num
      ring
  have hx_pos : ∀ k, 0 < x k := fun _ ↦ div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  have hx1 : x ⬝ᵥ x = 1 := by
    simp only [x, dotProduct, Fin.sum_univ_three, Function.const_apply]
    have hsq : (1 / √3) * (1 / √3) = 1 / 3 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    linarith
  have heig_x :
      (completeGraph (Fin 3)).adjMatrix ℝ *ᵥ x = (completeGraph (Fin 3)).adjSpectralRadius • x := by
    rw [adjSpectralRadius_completeGraph_fin_three]
    ext k
    fin_cases k <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply, top_adj,
          Pi.smul_apply, smul_eq_mul, x, Function.const_apply]
        norm_num
        ring
  have hw_prod : 2 * w 0 * w 2 = 1 / 2 := by
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_two]
    norm_num
  have hx_prod : 2 * x 0 * x 2 = 2 / 3 := by
    simp only [x, Function.const_apply]
    have hsq : (1 / √3) * (1 / √3) = 1 / 3 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    linarith
  have hsqrt2_lt : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlt_sqrt2 : 4 / 3 < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  refine ⟨w, x, hw_pos, hw1, heig_w, hx_pos, hx1, heig_x, ?_, ?_, ?_, ?_⟩
  · linarith
  · rw [adjSpectralRadius_completeGraph_fin_three, adjSpectralRadius_pathGraph_three, hw_prod]
    linarith
  · rw [adjSpectralRadius_completeGraph_fin_three, adjSpectralRadius_pathGraph_three, hx_prod]
    linarith
  · linarith

end Witnesses

end SimpleGraph
