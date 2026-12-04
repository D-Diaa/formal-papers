module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.EquitableQuotient
public import PaperLib.Combinatorics.SpectralGraph.ExpanderToolkit.MixingHoffmanTanner
public import PaperLib.Combinatorics.SpectralGraph.RamanujanGraph
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.LinearAlgebra.Matrix.HermitianPerturbation.InertiaHomotopy
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Haemers Quotient Interlacing, Cvetković Inertia Bound, and Alon--Boppana Theorem

This module develops spectral interlacing and eigenvalue bounds for finite simple graphs on
`PaperLib.Analysis.Matrix.Interlacing`, `PaperLib.Combinatorics.SimpleGraph.Spectrum`,
`PaperLib.Combinatorics.SpectralGraph.EquitableQuotient`,
`PaperLib.Combinatorics.SpectralGraph.ExpanderToolkit.MixingHoffmanTanner`,
`PaperLib.Combinatorics.SpectralGraph.RamanujanGraph`,
`PaperLib.Combinatorics.SpectralGraph.SpectralRadius`,
`PaperLib.LinearAlgebra.Matrix.HermitianPerturbation.InertiaHomotopy`, and
`PaperLib.LinearAlgebra.Matrix.EquitablePartition`, under standard Lean axioms.

## Main declarations

- **Equitable partitions and Haemers quotient interlacing**: `IsEquitablePartition`,
  `isEquitablePartition_iff_matrix`, `isEquitablePartition_of_simpleGraph`,
  `partitionQuotientMatrix`, `partitionQuotientMatrix_def`, `partitionQuotientMatrix_apply`,
  `symmPartitionQuotientMatrix`, `symmPartitionQuotientMatrix_def`,
  `symmPartitionQuotientMatrix_apply`, `isSymm_symmPartitionQuotientMatrix`,
  `isHermitian_symmPartitionQuotientMatrix`,
  `symmPartitionQuotientMatrix_eq_symmetrizedEquitableQuotient`,
  `charpoly_symmPartitionQuotientMatrix`, `haemers_quotient_interlacing`,
  `partitionQuotientMatrix_eq_of_isEquitablePartition`, `equitable_quotient_interlacing`,
  `equitable_quotient_roots_charpoly_le`.
- **Cauchy induced-subgraph interlacing and Cvetković inertia bound**:
  `embedding_subgraph_interlacing`, `induced_subgraph_interlacing`,
  `cvetkovic_inertia_independentSet_le`, `cvetkovic_inertia_indepNum_le`,
  `cvetkovic_matrix_inertia_indepNum_le`.
- **Alon--Boppana finite-diameter and asymptotic bounds**: `alon_boppana_of_dist_ge`,
  `alon_boppana_diameter_lowerBound`, `card_closedBall_le_moore`, `card_le_moore_of_diam_le`,
  `two_mul_add_two_le_diam_of_moore_lt`, `two_le_card_of_connected_of_isRegularOfDegree`,
  `alon_boppana_asymptotic_two_sqrt`.
-/

public section

open scoped Matrix

namespace PaperLib.SimpleGraph.ExpanderToolkit

open _root_.SimpleGraph
open _root_.SimpleGraph.ExpanderToolkit

/-! ### 1. Equitable Partitions and Haemers Quotient Interlacing -/

section HaemersQuotient

/-- A vertex partition `π : V → κ` of a finite simple graph `G` is **equitable** with quotient
matrix `B : Matrix κ κ ℝ` when `Matrix.IsEquitablePartition π B (G.adjMatrix ℝ)`, i.e., every
vertex in cell `a` has constant neighbor sum `B a b` in cell `b`. -/
abbrev IsEquitablePartition {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) (B : Matrix κ κ ℝ) : Prop :=
  Matrix.IsEquitablePartition π B (G.adjMatrix ℝ)

/-- Characterizes `PaperLib.SimpleGraph.ExpanderToolkit.IsEquitablePartition` in terms of
`Matrix.IsEquitablePartition`. -/
theorem isEquitablePartition_iff_matrix {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) (B : Matrix κ κ ℝ) :
    IsEquitablePartition G π B ↔ Matrix.IsEquitablePartition π B (G.adjMatrix ℝ) :=
  Iff.rfl

/-- Bridges `PaperLib.SimpleGraph.IsEquitablePartition` to
`PaperLib.SimpleGraph.ExpanderToolkit.IsEquitablePartition` with quotient matrix
`PaperLib.SimpleGraph.equitableQuotientMatrix G P`. -/
theorem isEquitablePartition_of_simpleGraph {V : Type*} [Fintype V] {r : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : V → Fin r}
    (hP : PaperLib.SimpleGraph.IsEquitablePartition G P) :
    IsEquitablePartition G P (PaperLib.SimpleGraph.equitableQuotientMatrix G P) :=
  hP.isEquitablePartition_adjMatrix

/-- The unnormalized quotient adjacency matrix `B` of a finite simple graph `G` along a partition
`π : V → κ`, with `(a, b)` entry `e(V_a, V_b) / |V_a|`. -/
noncomputable def partitionQuotientMatrix {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) : Matrix κ κ ℝ :=
  Matrix.of fun a b ↦
    (orderedEdgesBetween G (Finset.univ.filter fun u ↦ π u = a)
      (Finset.univ.filter fun v ↦ π v = b) : ℝ) /
      ((Finset.univ.filter fun u ↦ π u = a).card : ℝ)

/-- Definitional expansion of `PaperLib.SimpleGraph.ExpanderToolkit.partitionQuotientMatrix`. -/
theorem partitionQuotientMatrix_def {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) :
    partitionQuotientMatrix G π =
      Matrix.of fun a b ↦
        (orderedEdgesBetween G (Finset.univ.filter fun u ↦ π u = a)
          (Finset.univ.filter fun v ↦ π v = b) : ℝ) /
          ((Finset.univ.filter fun u ↦ π u = a).card : ℝ) := by
  rfl

/-- Entrywise evaluation of `PaperLib.SimpleGraph.ExpanderToolkit.partitionQuotientMatrix`. -/
@[simp, grind =]
theorem partitionQuotientMatrix_apply {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) (a b : κ) :
    partitionQuotientMatrix G π a b =
      (orderedEdgesBetween G (Finset.univ.filter fun u ↦ π u = a)
        (Finset.univ.filter fun v ↦ π v = b) : ℝ) /
        ((Finset.univ.filter fun u ↦ π u = a).card : ℝ) := by
  rfl

/-- The normalized symmetric quotient matrix `B_sym` of a finite simple graph `G` along a
partition `π : V → κ`, with `(a, b)` entry `e(V_a, V_b) / √(|V_a| · |V_b|)`. -/
noncomputable def symmPartitionQuotientMatrix {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) : Matrix κ κ ℝ :=
  Matrix.of fun a b ↦
    (orderedEdgesBetween G (Finset.univ.filter fun u ↦ π u = a)
      (Finset.univ.filter fun v ↦ π v = b) : ℝ) /
      (Real.sqrt ((Finset.univ.filter fun u ↦ π u = a).card : ℝ) *
        Real.sqrt ((Finset.univ.filter fun v ↦ π v = b).card : ℝ))

/-- Definitional expansion of
`PaperLib.SimpleGraph.ExpanderToolkit.symmPartitionQuotientMatrix`. -/
theorem symmPartitionQuotientMatrix_def {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) :
    symmPartitionQuotientMatrix G π =
      Matrix.of fun a b ↦
        (orderedEdgesBetween G (Finset.univ.filter fun u ↦ π u = a)
          (Finset.univ.filter fun v ↦ π v = b) : ℝ) /
          (Real.sqrt ((Finset.univ.filter fun u ↦ π u = a).card : ℝ) *
            Real.sqrt ((Finset.univ.filter fun v ↦ π v = b).card : ℝ)) := by
  rfl

/-- Entrywise evaluation of `PaperLib.SimpleGraph.ExpanderToolkit.symmPartitionQuotientMatrix`. -/
@[simp, grind =]
theorem symmPartitionQuotientMatrix_apply {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) (a b : κ) :
    symmPartitionQuotientMatrix G π a b =
      (orderedEdgesBetween G (Finset.univ.filter fun u ↦ π u = a)
        (Finset.univ.filter fun v ↦ π v = b) : ℝ) /
        (Real.sqrt ((Finset.univ.filter fun u ↦ π u = a).card : ℝ) *
          Real.sqrt ((Finset.univ.filter fun v ↦ π v = b).card : ℝ)) := by
  rfl

/-- The normalized symmetric partition quotient matrix is symmetric. -/
theorem isSymm_symmPartitionQuotientMatrix {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) :
    (symmPartitionQuotientMatrix G π).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, symmPartitionQuotientMatrix_apply, mul_comm]
  rw [orderedEdgesBetween_symm]

/-- The normalized symmetric partition quotient matrix is Hermitian. -/
theorem isHermitian_symmPartitionQuotientMatrix {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) :
    (symmPartitionQuotientMatrix G π).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmPartitionQuotientMatrix G π)

/-- `symmPartitionQuotientMatrix G π` coincides with
`Matrix.symmetrizedEquitableQuotient π (partitionQuotientMatrix G π)`. -/
theorem symmPartitionQuotientMatrix_eq_symmetrizedEquitableQuotient
    {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) :
    symmPartitionQuotientMatrix G π =
      Matrix.symmetrizedEquitableQuotient π (partitionQuotientMatrix G π) := by
  ext a b
  simp only [symmPartitionQuotientMatrix_apply, Matrix.symmetrizedEquitableQuotient_apply,
    partitionQuotientMatrix_apply]
  set ca : ℝ := ((Finset.univ.filter fun u : V ↦ π u = a).card : ℝ)
  set cb : ℝ := ((Finset.univ.filter fun v : V ↦ π v = b).card : ℝ)
  set e : ℝ := (orderedEdgesBetween G (Finset.univ.filter fun u ↦ π u = a)
    (Finset.univ.filter fun v ↦ π v = b) : ℝ)
  by_cases ha : ca = 0
  · simp [ha]
  · have hsq : Real.sqrt ca * Real.sqrt ca = ca := Real.mul_self_sqrt (Nat.cast_nonneg _)
    by_cases hsb : Real.sqrt cb = 0
    · simp [hsb]
    · have hsa : Real.sqrt ca ≠ 0 := fun h0 ↦ ha (by rw [← hsq, h0, mul_zero])
      calc
        e / (Real.sqrt ca * Real.sqrt cb)
            = (Real.sqrt ca * e) / (Real.sqrt ca * (Real.sqrt ca * Real.sqrt cb)) := by
              rw [mul_div_mul_left _ _ hsa]
        _ = Real.sqrt ca * (e / ca) / Real.sqrt cb := by
              rw [← mul_assoc, hsq, ← div_div, mul_div_assoc]

/-- When `π : V → κ` is surjective, the normalized symmetric partition quotient matrix has the
same characteristic polynomial as the unnormalized quotient matrix `partitionQuotientMatrix G π`. -/
theorem charpoly_symmPartitionQuotientMatrix {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] {π : V → κ} (hπ : Function.Surjective π) :
    (symmPartitionQuotientMatrix G π).charpoly = (partitionQuotientMatrix G π).charpoly := by
  rw [symmPartitionQuotientMatrix_eq_symmetrizedEquitableQuotient,
    Matrix.charpoly_symmetrizedEquitableQuotient hπ]

private noncomputable def partitionIndicatorIsometry {V κ : Type*} [Fintype V] [DecidableEq κ]
    (π : V → κ) : Matrix V κ ℝ :=
  Matrix.of fun u a ↦
    if π u = a then (Real.sqrt ((Finset.univ.filter fun w : V ↦ π w = a).card : ℝ))⁻¹ else 0

private lemma partitionIndicatorIsometry_conjTranspose_mul_self
    {V κ : Type*} [Fintype V] [DecidableEq κ] {π : V → κ} (hπ : Function.Surjective π) :
    (partitionIndicatorIsometry π)ᴴ * partitionIndicatorIsometry π = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    partitionIndicatorIsometry, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab; rw [Matrix.one_apply_eq]
    set s : ℝ := Real.sqrt ((Finset.univ.filter fun w : V ↦ π w = a).card : ℝ)
    have hsum : ∑ u : V, (if π u = a then s⁻¹ else 0) * (if π u = a then s⁻¹ else 0) =
        ((Finset.univ.filter fun w : V ↦ π w = a).card : ℝ) * (s⁻¹ * s⁻¹) := by
      rw [Finset.sum_congr rfl fun u _ ↦ (by split_ifs <;> ring :
        (if π u = a then s⁻¹ else 0) * (if π u = a then s⁻¹ else 0) =
          if π u = a then s⁻¹ * s⁻¹ else 0),
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨u₀, hu₀⟩ := hπ a
    have hc_pos : 0 < ((Finset.univ.filter fun w : V ↦ π w = a).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩⟩)
    have hsq : s * s = ((Finset.univ.filter fun w : V ↦ π w = a).card : ℝ) :=
      Real.mul_self_sqrt hc_pos.le
    have hne : s ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
    rw [hsum, ← hsq]; field_simp [hne]
  · rw [Matrix.one_apply_ne hab]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hab
    · simp
    · simp
    · simp

private lemma partitionIndicatorIsometry_conjTranspose_mul_adjMatrix_mul
    {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) :
    (partitionIndicatorIsometry π)ᴴ * G.adjMatrix ℝ * partitionIndicatorIsometry π =
      symmPartitionQuotientMatrix G π := by
  classical
  rw [Matrix.mul_assoc]
  ext a b
  set ca : ℝ := Real.sqrt ((Finset.univ.filter fun w : V ↦ π w = a).card : ℝ)
  set cb : ℝ := Real.sqrt ((Finset.univ.filter fun w : V ↦ π w = b).card : ℝ)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    partitionIndicatorIsometry, Matrix.of_apply, symmPartitionQuotientMatrix_apply]
  have h1 :
      ∑ u : V, (if π u = a then ca⁻¹ else 0) *
          ∑ v : V, G.adjMatrix ℝ u v * (if π v = b then cb⁻¹ else 0) =
        (ca⁻¹ * cb⁻¹) *
          ((fun u : V ↦ if π u = a then (1 : ℝ) else 0) ⬝ᵥ
            (G.adjMatrix ℝ *ᵥ fun v : V ↦ if π v = b then (1 : ℝ) else 0)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hua : π u = a <;> by_cases hvb : π v = b <;> simp [hua, hvb]
  rw [h1, natCast_orderedEdgesBetween_eq_dotProduct]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [div_eq_mul_inv, mul_inv, mul_comm]

/-- **Haemers quotient interlacing theorem**: for any surjective vertex partition `π : V → κ` of
a finite simple graph `G`, the eigenvalues of the normalized symmetric quotient matrix
`symmPartitionQuotientMatrix G π` interlace the adjacency eigenvalues of `G`. -/
theorem haemers_quotient_interlacing
    {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] {π : V → κ} (hπ : Function.Surjective π) :
    Matrix.Interlaces (isHermitian_symmPartitionQuotientMatrix G π)
      G.isHermitian_adjMatrix_real := by
  obtain ⟨hcard, hbounds⟩ := Matrix.Interlaces.conjTranspose_mul_mul G.isHermitian_adjMatrix_real
    (partitionIndicatorIsometry_conjTranspose_mul_self hπ)
  exact ⟨hcard, fun i ↦ by
    rw [← Matrix.IsHermitian.eigenvaluesInc_congr
      (partitionIndicatorIsometry_conjTranspose_mul_adjMatrix_mul G π) _ _]; exact hbounds i⟩

/-- For a surjective equitable partition `π` with quotient matrix `B`,
`partitionQuotientMatrix G π = B`. -/
theorem partitionQuotientMatrix_eq_of_isEquitablePartition
    {V κ : Type*} [Fintype V] [DecidableEq κ]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → κ} {B : Matrix κ κ ℝ}
    (h : IsEquitablePartition G π B) (hπ : Function.Surjective π) :
    partitionQuotientMatrix G π = B := by
  classical
  ext a b
  rw [partitionQuotientMatrix_apply, natCast_orderedEdgesBetween_eq_dotProduct]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hdot :
      ((fun u : V ↦ if π u = a then (1 : ℝ) else 0) ⬝ᵥ
        (G.adjMatrix ℝ *ᵥ fun v : V ↦ if π v = b then (1 : ℝ) else 0)) =
      ((Finset.univ.filter fun u : V ↦ π u = a).card : ℝ) * B a b := by
    simp only [dotProduct, Matrix.mulVec, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    have hrow : ∀ u ∈ Finset.univ.filter (fun u : V ↦ π u = a),
        (∑ v : V, G.adjMatrix ℝ u v * if π v = b then (1 : ℝ) else 0) = B a b := by
      intro u hu
      have hsum : (∑ v : V, G.adjMatrix ℝ u v * if π v = b then (1 : ℝ) else 0) =
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = b), G.adjMatrix ℝ u v := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
      rw [hsum, h u b, (Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨u₀, hu₀⟩ := hπ a
  have hc_ne : ((Finset.univ.filter fun u : V ↦ π u = a).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩⟩)).ne'
  rw [hdot]; exact mul_div_cancel_left₀ _ hc_ne

/-- For any surjective equitable partition `π` of `G` with quotient matrix `B`, the symmetrized
equitable quotient `Matrix.symmetrizedEquitableQuotient π B` interlaces `G.adjMatrix ℝ`. -/
theorem equitable_quotient_interlacing
    {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → κ} {B : Matrix κ κ ℝ}
    (h : IsEquitablePartition G π B) (hπ : Function.Surjective π) :
    Matrix.Interlaces (h.isHermitian_symmetrizedEquitableQuotient G.isHermitian_adjMatrix_real)
      G.isHermitian_adjMatrix_real := by
  have heq : symmPartitionQuotientMatrix G π = Matrix.symmetrizedEquitableQuotient π B := by
    rw [symmPartitionQuotientMatrix_eq_symmetrizedEquitableQuotient,
      partitionQuotientMatrix_eq_of_isEquitablePartition h hπ]
  obtain ⟨hcard, hbounds⟩ := haemers_quotient_interlacing G hπ
  exact ⟨hcard, fun i ↦ by rw [← Matrix.IsHermitian.eigenvaluesInc_congr heq _ _]; exact hbounds i⟩

/-- Every characteristic root of the quotient matrix `B` of a surjective equitable partition of `G`
is a root of `(G.adjMatrix ℝ).charpoly` with at least the same multiplicity. -/
theorem equitable_quotient_roots_charpoly_le
    {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → κ} {B : Matrix κ κ ℝ}
    (h : IsEquitablePartition G π B) (hπ : Function.Surjective π) :
    B.charpoly.roots ≤ (G.adjMatrix ℝ).charpoly.roots :=
  h.roots_charpoly_le hπ

end HaemersQuotient

/-! ### 2. Cauchy Induced-Subgraph Interlacing and Cvetković Inertia Bound -/

section CvetkovicInertia

/-- **Cauchy induced-subgraph interlacing along graph embeddings**: if `f : H ↪g G` is a graph
embedding between finite simple graphs, the ascending adjacency eigenvalues of `H` interlace
those of `G`. -/
theorem embedding_subgraph_interlacing
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : H ↪g G) :
    Matrix.Interlaces H.isHermitian_adjMatrix_real G.isHermitian_adjMatrix_real := by
  have hsub : H.adjMatrix ℝ = (G.adjMatrix ℝ).submatrix f.toEmbedding f.toEmbedding := by
    ext u v; simp [SimpleGraph.adjMatrix_apply, f.map_rel_iff]
  obtain ⟨hcard, hbounds⟩ := Matrix.Interlaces.submatrix G.isHermitian_adjMatrix_real f.toEmbedding
  exact ⟨hcard, fun i ↦ by
    rw [← Matrix.IsHermitian.eigenvaluesInc_congr hsub.symm _ _]; exact hbounds i⟩

/-- **Cauchy induced-subgraph eigenvalue interlacing**: for any vertex subset `S : Finset V`, the
ascending adjacency eigenvalues of the induced subgraph `G[S]` interlace those of `G`. -/
theorem induced_subgraph_interlacing
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] :
    Matrix.Interlaces (G.induce (S : Set V)).isHermitian_adjMatrix_real
      G.isHermitian_adjMatrix_real :=
  embedding_subgraph_interlacing (SimpleGraph.Embedding.induce (S : Set V))

private lemma card_le_filter_of_fin_inj {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    {m : ℕ} (f : Fin m → Fin n) (hf_inj : Function.Injective f) (hf_P : ∀ i, P (f i)) :
    m ≤ (Finset.univ.filter P).card := by
  have hsub : Finset.univ.image f ⊆ Finset.univ.filter P := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_P i⟩
  calc
    m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (Finset.univ.filter P).card := Finset.card_le_card hsub

/-- **Cvetković inertia bound for independent sets**: the cardinality of any independent set `S`
of a finite simple graph `G` is at most both the number of nonnegative adjacency eigenvalues and
the number of nonpositive adjacency eigenvalues of `G`. -/
theorem cvetkovic_inertia_independentSet_le
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) :
    S.card ≤ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 ≤ G.adjEigenvalues i).card ∧
    S.card ≤ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i ≤ 0).card := by
  classical
  set H := G.induce (S : Set V)
  have hH_zero : H.adjMatrix ℝ = Matrix.diagonal (fun _ : S ↦ (0 : ℝ)) := by
    ext u v
    simp only [H, SimpleGraph.adjMatrix_apply, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype, Matrix.diagonal_apply]
    split_ifs with hadj huv huv
    · subst huv; exact False.elim (G.irrefl hadj)
    · exact False.elim (hS u.2 v.2 (Subtype.coe_ne_coe.mpr huv) hadj)
    · rfl
    · rfl
  let e : Fin S.card ≃ S :=
    (Fintype.equivOfCardEq ((Fintype.card_coe S).trans (Fintype.card_fin S.card).symm)).symm
  have hH_sub : H.adjMatrix ℝ =
      (Matrix.diagonal (fun _ : Fin S.card ↦ (0 : ℝ))).submatrix e.symm e.symm := by
    rw [hH_zero]; ext u v; simp [Matrix.diagonal_apply]
  have hD_herm : (Matrix.diagonal (fun _ : Fin S.card ↦ (0 : ℝ))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hH_eig : ∀ i : Fin (Fintype.card S), H.isHermitian_adjMatrix_real.eigenvaluesInc i = 0 := by
    intro i
    rw [Matrix.IsHermitian.eigenvaluesInc_congr hH_sub _ (hD_herm.submatrix e.symm)]
    obtain ⟨_, hbounds⟩ := Matrix.Interlaces.submatrix hD_herm e.symm.toEmbedding
    have hlow := (hbounds i).1
    have hup := (hbounds i).2
    rw [Matrix.IsHermitian.eigenvaluesInc_diagonal (fun _ _ _ ↦ le_rfl)] at hlow hup
    exact le_antisymm hup hlow
  obtain ⟨hcard, hbounds⟩ := induced_subgraph_interlacing G S
  have hScard : Fintype.card (S : Set V) = S.card := by simp
  rw [hScard] at hcard
  refine ⟨?_, ?_⟩
  · refine card_le_filter_of_fin_inj _
      (fun i : Fin S.card ↦ (⟨i.1 + (Fintype.card V - S.card), by
        have := i.2; omega⟩ : Fin (Fintype.card V)).rev)
      (fun i j hij ↦ by
        have h2 := congrArg Fin.val (Fin.rev_injective hij)
        dsimp only at h2
        exact Fin.ext (by omega))
      fun i ↦ ?_
    let iS : Fin (Fintype.card (S : Set V)) := Fin.cast hScard.symm i
    have hup := (hbounds iS).2
    have hH0 : H.isHermitian_adjMatrix_real.eigenvaluesInc iS = 0 :=
      hH_eig (Fin.cast (by simp) iS)
    rw [hH0, Matrix.IsHermitian.eigenvaluesInc_def] at hup
    simpa [SimpleGraph.adjEigenvalues_def, iS, hScard] using hup
  · refine card_le_filter_of_fin_inj _
      (fun i : Fin S.card ↦ (Fin.castLE hcard i).rev)
      (fun i j hij ↦ Fin.castLE_injective hcard (Fin.rev_injective hij))
      fun i ↦ ?_
    let iS : Fin (Fintype.card (S : Set V)) := Fin.cast hScard.symm i
    have hlow := (hbounds iS).1
    have hH0 : H.isHermitian_adjMatrix_real.eigenvaluesInc iS = 0 :=
      hH_eig (Fin.cast (by simp) iS)
    rw [hH0, Matrix.IsHermitian.eigenvaluesInc_def] at hlow
    rw [SimpleGraph.adjEigenvalues_def]
    convert hlow using 2; ext; simp [iS]

/-- **Cvetković inertia bound for the independence number**: `G.indepNum` is at most both the
number of nonnegative adjacency eigenvalues and the number of nonpositive adjacency eigenvalues
of `G`. -/
theorem cvetkovic_inertia_indepNum_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.indepNum ≤
      min (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 ≤ G.adjEigenvalues i).card
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i ≤ 0).card := by
  classical
  obtain ⟨S, hmax⟩ := G.maximumIndepSet_exists
  have hS := cvetkovic_inertia_independentSet_le (G := G) hmax.isIndepSet
  rw [G.maximumIndepSet_card_eq_indepNum S hmax] at hS
  exact le_min hS.1 hS.2

private lemma inertia_eq_of_adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    PaperLib.Matrix.inertia (G.adjMatrix ℝ) =
      ((Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < G.adjEigenvalues i).card,
       (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i < 0).card,
       (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i = 0).card) := by
  classical
  have hA : (G.adjMatrix ℝ).IsSymm := G.isHermitian_adjMatrix_real.isSymm
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have heig : ∀ i : Fin (Fintype.card V),
      PaperLib.Matrix.IsSymm.eigenvalues hA (e i) = G.adjEigenvalues i := by
    intro i
    rw [SimpleGraph.adjEigenvalues_def]
    change G.isHermitian_adjMatrix_real.eigenvalues (e i) = _
    simp only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply]
  have hcard : ∀ (P : ℝ → Prop) [DecidablePred P],
      (Finset.univ.filter fun v : V ↦ P (PaperLib.Matrix.IsSymm.eigenvalues hA v)).card =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ P (G.adjEigenvalues i)).card := fun P _ ↦
    Finset.card_bij (fun v _ ↦ e.symm v)
      (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hv).2; rwa [← heig (e.symm v), e.apply_symm_apply]⟩)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      fun i hi ↦ ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [heig i]; exact (Finset.mem_filter.mp hi).2⟩, e.symm_apply_apply i⟩
  rw [PaperLib.Matrix.inertia_def, PaperLib.Matrix.IsSymm.sigPos_eq_card_pos hA,
    PaperLib.Matrix.IsSymm.sigNeg_eq_card_neg hA,
    PaperLib.Matrix.IsSymm.finrank_radical_eq_card_zero hA,
    hcard (0 < ·), hcard (· < 0), hcard (· = 0)]

/-- **Cvetković inertia bound in terms of matrix inertia**: writing `(n₊, n₋, n₀)` for
`PaperLib.Matrix.inertia (G.adjMatrix ℝ)`, the independence number satisfies
`G.indepNum ≤ min (n₊ + n₀) (n₋ + n₀)`. -/
theorem cvetkovic_matrix_inertia_indepNum_le
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.indepNum ≤
      min ((PaperLib.Matrix.inertia (G.adjMatrix ℝ)).1 +
            (PaperLib.Matrix.inertia (G.adjMatrix ℝ)).2.2)
        ((PaperLib.Matrix.inertia (G.adjMatrix ℝ)).2.1 +
          (PaperLib.Matrix.inertia (G.adjMatrix ℝ)).2.2) := by
  classical
  have hsum_pred : ∀ (P Q R : ℝ → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R],
      (∀ x, R x ↔ P x ∨ Q x) → (∀ x, ¬ (P x ∧ Q x)) →
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ P (G.adjEigenvalues i)).card +
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ Q (G.adjEigenvalues i)).card =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ R (G.adjEigenvalues i)).card := by
    intro P Q R _ _ _ hiff hdisj
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ hdisj _ ⟨h1,
      h2⟩)]
    congr 1; ext i; simp [hiff]
  rw [inertia_eq_of_adjEigenvalues G]; dsimp only
  rw [hsum_pred (0 < ·) (· = 0) (0 ≤ ·) (fun x ↦ le_iff_lt_or_eq.trans (by simp [eq_comm]))
        (fun x h ↦ by linarith),
    hsum_pred (· < 0) (· = 0) (· ≤ 0) (fun x ↦ le_iff_lt_or_eq) (fun x h ↦ by linarith)]
  exact cvetkovic_inertia_indepNum_le G

end CvetkovicInertia

/-! ### 3. Alon--Boppana Finite-Diameter Bound (Nilli 1991) -/

section AlonBoppanaFinite

private lemma orderedEdgesBetween_eq_sum_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    orderedEdgesBetween G S T =
      ∑ x ∈ S, (Finset.univ.filter fun y : V ↦ G.Adj x y ∧ y ∈ T).card := by
  classical
  rw [orderedEdgesBetween_def, Rel.interedges, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show (Finset.univ.filter fun y : V ↦ G.Adj x y ∧ y ∈ T) = T.filter (G.Adj x ·) by
    ext y; simp [and_comm], Finset.card_filter]

private lemma card_adj_mem_le_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (T : Finset V) {x z : V} (hxz : G.Adj x z) (hz : z ∉ T) :
    (Finset.univ.filter fun y : V ↦ G.Adj x y ∧ y ∈ T).card ≤ d - 1 := by
  classical
  have hsub : (Finset.univ.filter fun y : V ↦ G.Adj x y ∧
    y ∈ T) ⊆ (G.neighborFinset x).erase z := fun y hy ↦ by
    obtain ⟨_, hadj, hyT⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_erase.mpr ⟨fun hyz ↦ hz (hyz ▸ hyT), (G.mem_neighborFinset x y).mpr hadj⟩
  calc
    (Finset.univ.filter fun y : V ↦ G.Adj x y ∧ y ∈ T).card
        ≤ ((G.neighborFinset x).erase z).card := Finset.card_le_card hsub
    _ = (G.neighborFinset x).card - 1 :=
        Finset.card_erase_of_mem ((G.mem_neighborFinset x z).mpr hxz)
    _ = d - 1 := by rw [G.card_neighborFinset_eq_degree, hreg x]

private lemma doubleSum_if_adj_mem_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) (c : ℝ) :
    (∑ x : V, ∑ y : V, if G.Adj x y ∧ x ∈ S ∧ y ∈ T then c else 0) =
      (orderedEdgesBetween G S T : ℝ) * c := by
  classical
  rw [orderedEdgesBetween_eq_sum_card_filter, Nat.cast_sum, Finset.sum_mul,
    ← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx ↦ by simp [hx])]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 3; ext y; simp [hx]

private lemma exists_adj_dist_eq_sub_one {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u w : V} (hw : 1 ≤ G.dist u w) :
    ∃ v : V, G.Adj w v ∧ G.dist u v = G.dist u w - 1 := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u w
  have hrev_len : p.reverse.length = G.dist u w := by simp [hp]
  cases hrev : p.reverse with
  | nil => rw [hrev, SimpleGraph.Walk.length_nil] at hrev_len; omega
  | @cons _ v _ hadj q =>
    refine ⟨v, hadj, ?_⟩
    rw [hrev, SimpleGraph.Walk.length_cons] at hrev_len
    have hle1 : G.dist u v ≤ G.dist u w - 1 := by
      rw [G.dist_comm]; exact (G.dist_le q).trans (by omega)
    have hle2 : G.dist u w ≤ G.dist u v + 1 :=
      hconn.dist_triangle.trans_eq (by rw [G.dist_eq_one_iff_adj.mpr hadj.symm])
    omega

private noncomputable def edgeDist {V : Type*} (G : SimpleGraph V) (u₁ u₂ w : V) : ℕ :=
  min (G.dist w u₁) (G.dist w u₂)

private lemma sum_if_adj_edgeDist_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (c : ℝ) :
    (∑ x : V, ∑ y : V, if G.Adj x y ∧ P (edgeDist G u₁ u₂ x) ∧ Q (edgeDist G u₁ u₂ y)
      then c else 0) =
      (orderedEdgesBetween G
        (Finset.univ.filter fun x : V ↦ P (edgeDist G u₁ u₂ x))
        (Finset.univ.filter fun y : V ↦ Q (edgeDist G u₁ u₂ y)) : ℝ) * c := by
  classical
  rw [← doubleSum_if_adj_mem_eq]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp

private lemma edgeDist_eq_zero_iff {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (u₁ u₂ w : V) :
    edgeDist G u₁ u₂ w = 0 ↔ w = u₁ ∨ w = u₂ := by
  simp only [edgeDist, Nat.min_eq_zero_iff, hconn.dist_eq_zero_iff]

private lemma edgeDist_le_add_one_of_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (u₁ u₂ : V) {x y : V} (hxy : G.Adj x y) :
    edgeDist G u₁ u₂ y ≤ edgeDist G u₁ u₂ x + 1 := by
  have h1 : G.dist y u₁ ≤ G.dist x u₁ + 1 :=
    hconn.dist_triangle.trans_eq (by rw [G.dist_eq_one_iff_adj.mpr hxy.symm, Nat.add_comm])
  have h2 : G.dist y u₂ ≤ G.dist x u₂ + 1 :=
    hconn.dist_triangle.trans_eq (by rw [G.dist_eq_one_iff_adj.mpr hxy.symm, Nat.add_comm])
  simp only [edgeDist]; omega

private lemma exists_adj_edgeDist_eq_sub_one {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (u₁ u₂ : V) {x : V} (hx : 1 ≤ edgeDist G u₁ u₂ x) :
    ∃ y : V, G.Adj x y ∧ edgeDist G u₁ u₂ y = edgeDist G u₁ u₂ x - 1 := by
  have hstep : ∀ u : V, edgeDist G u₁ u₂ x = G.dist x u →
      (∀ w : V, edgeDist G u₁ u₂ w ≤ G.dist w u) →
      ∃ y : V, G.Adj x y ∧ edgeDist G u₁ u₂ y = edgeDist G u₁ u₂ x - 1 := by
    intro u heq hmin
    obtain ⟨y, hxy, hy⟩ := exists_adj_dist_eq_sub_one hconn
      (show 1 ≤ G.dist u x by rw [G.dist_comm, ← heq]; exact hx)
    have hyu : G.dist y u = edgeDist G u₁ u₂ x - 1 := by
      rw [G.dist_comm, hy, G.dist_comm (u := u) (v := x), heq]
    have hle : edgeDist G u₁ u₂ y ≤ edgeDist G u₁ u₂ x - 1 := (hmin y).trans_eq hyu
    have hge : edgeDist G u₁ u₂ x ≤ edgeDist G u₁ u₂ y + 1 :=
      edgeDist_le_add_one_of_adj hconn u₁ u₂ hxy.symm
    exact ⟨y, hxy, by omega⟩
  rcases (min_cases (G.dist x u₁) (G.dist x u₂)).imp And.left And.left with heq | heq
  · exact hstep u₁ heq fun _ ↦ Nat.min_le_left _ _
  · exact hstep u₂ heq fun _ ↦ Nat.min_le_right _ _

private lemma exists_adj_edgeDist_le_of_eq {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u₁ u₂ : V} (hu : G.Adj u₁ u₂) {x : V} {m : ℕ} (hxm : edgeDist G u₁ u₂ x = m) :
    ∃ z : V, G.Adj x z ∧ edgeDist G u₁ u₂ z ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · rcases (edgeDist_eq_zero_iff hconn u₁ u₂ x).mp hxm with rfl | rfl
    · exact ⟨u₂, hu, by simp [edgeDist]⟩
    · exact ⟨u₁, hu.symm, by simp [edgeDist]⟩
  · obtain ⟨z, hxz, hz⟩ := exists_adj_edgeDist_eq_sub_one hconn u₁ u₂ (hxm ▸ hmpos)
    exact ⟨z, hxz, by omega⟩

private lemma card_edgeDist_layer_succ_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {u₁ u₂ : V} (hu : G.Adj u₁ u₂) (i : ℕ) :
    orderedEdgesBetween G
      (Finset.univ.filter fun x : V ↦ edgeDist G u₁ u₂ x = i)
      (Finset.univ.filter fun y : V ↦ edgeDist G u₁ u₂ y = i + 1) ≤
    (d - 1) * (Finset.univ.filter fun x : V ↦ edgeDist G u₁ u₂ x = i).card := by
  classical
  set Ai1 : Finset V := Finset.univ.filter fun y : V ↦ edgeDist G u₁ u₂ y = i + 1
  rw [orderedEdgesBetween_eq_sum_card_filter, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  obtain ⟨z, hxz, hzle⟩ := exists_adj_edgeDist_le_of_eq hconn hu (Finset.mem_filter.mp hx).2
  exact card_adj_mem_le_sub_one hreg Ai1 hxz fun hzmem ↦ by
    have := (Finset.mem_filter.mp hzmem).2; omega

private lemma card_edgeDist_tail_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {u₁ u₂ : V} (hu : G.Adj u₁ u₂) {k : ℕ} (hk : 1 ≤ k) :
    orderedEdgesBetween G
      (Finset.univ.filter fun x : V ↦ edgeDist G u₁ u₂ x = k - 1)
      (Finset.univ.filter fun y : V ↦ k ≤ edgeDist G u₁ u₂ y) ≤
    (d - 1) * (Finset.univ.filter fun x : V ↦ edgeDist G u₁ u₂ x = k - 1).card := by
  classical
  set Age : Finset V := Finset.univ.filter fun y : V ↦ k ≤ edgeDist G u₁ u₂ y
  rw [orderedEdgesBetween_eq_sum_card_filter, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  obtain ⟨z, hxz, hzle⟩ := exists_adj_edgeDist_le_of_eq hconn hu (Finset.mem_filter.mp hx).2
  exact card_adj_mem_le_sub_one hreg Age hxz fun hzmem ↦ by
    have := (Finset.mem_filter.mp hzmem).2; omega

private lemma card_edgeDist_layer_le_next {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {u₁ u₂ : V} (hu : G.Adj u₁ u₂) (i : ℕ) :
    (Finset.univ.filter fun y : V ↦ edgeDist G u₁ u₂ y = i + 1).card ≤
      (d - 1) * (Finset.univ.filter fun x : V ↦ edgeDist G u₁ u₂ x = i).card := by
  classical
  set Ai : Finset V := Finset.univ.filter fun x : V ↦ edgeDist G u₁ u₂ x = i
  set Ai1 : Finset V := Finset.univ.filter fun y : V ↦ edgeDist G u₁ u₂ y = i + 1
  have hprev : ∀ y : V, y ∈ Ai1 → ∃ x ∈ Ai, G.Adj x y := by
    intro y hy
    have hyi : edgeDist G u₁ u₂ y = i + 1 := (Finset.mem_filter.mp hy).2
    obtain ⟨x, hyx, hx⟩ :=
      exists_adj_edgeDist_eq_sub_one hconn u₁ u₂ (show 1 ≤ edgeDist G u₁ u₂ y by omega)
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hyx.symm⟩
  choose! f hfAi hfadj using hprev
  have hle1 : Ai1.card ≤ orderedEdgesBetween G Ai Ai1 := by
    rw [orderedEdgesBetween_def]
    exact Finset.card_le_card_of_injOn (fun y ↦ (f y, y))
      (fun y hy ↦ Rel.mem_interedges_iff.mpr ⟨hfAi y hy, hy, hfadj y hy⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
  exact hle1.trans (card_edgeDist_layer_succ_le hconn hreg hu i)

private lemma laplacian_quadForm_eq_half_sum {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (f : V → ℝ) :
    (d : ℝ) * (f ⬝ᵥ f) - f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) =
      ∑ x : V, ∑ y : V, if G.Adj x y then (1 / 2 : ℝ) * (f x - f y) ^ 2 else 0 := by
  classical
  have h1 : ∑ x : V, ∑ y : V, (if G.Adj x y then (1 / 2 : ℝ) * f x ^ 2 else 0) =
      (1 / 2 : ℝ) * ((d : ℝ) * (f ⬝ᵥ f)) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hrow : ∑ y : V, (if G.Adj x y then (1 / 2 : ℝ) * f x ^ 2 else 0) =
        (G.degree x : ℝ) * ((1 / 2 : ℝ) * f x ^ 2) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← G.card_neighborFinset_eq_degree]
      congr 1; exact congrArg (fun s : Finset V ↦ (s.card : ℝ)) (by ext y; simp)
    rw [hrow, hreg x]; ring
  have h2 : ∑ x : V, ∑ y : V, (if G.Adj x y then (1 / 2 : ℝ) * f y ^ 2 else 0) =
      (1 / 2 : ℝ) * ((d : ℝ) * (f ⬝ᵥ f)) := by
    rw [Finset.sum_comm]
    have hcomm : ∑ y : V, ∑ x : V, (if G.Adj x y then (1 / 2 : ℝ) * f y ^ 2 else 0) =
        ∑ y : V, ∑ x : V, (if G.Adj y x then (1 / 2 : ℝ) * f y ^ 2 else 0) :=
      Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by simp [adj_comm]
    rw [hcomm, h1]
  have h3 : ∑ x : V, ∑ y : V, (if G.Adj x y then f x * f y else 0) =
      f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, adjMatrix_apply]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
  have hsplit : (∑ x : V, ∑ y : V, if G.Adj x y then (1 / 2 : ℝ) * (f x - f y) ^ 2 else 0) =
      (∑ x : V, ∑ y : V, if G.Adj x y then (1 / 2 : ℝ) * f x ^ 2 else 0) +
      (∑ x : V, ∑ y : V, if G.Adj x y then (1 / 2 : ℝ) * f y ^ 2 else 0) -
      (∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
  rw [hsplit, h1, h2, h3]; ring

private noncomputable def nilliTestVec {V : Type*} (G : SimpleGraph V) (u₁ u₂ : V)
    (d k : ℕ) (x : V) : ℝ :=
  if edgeDist G u₁ u₂ x < k then (Real.sqrt ((d : ℝ) - 1)) ^ (- (edgeDist G u₁ u₂ x : ℤ)) else 0

private lemma nilliTestVec_nonneg {V : Type*} (G : SimpleGraph V) (u₁ u₂ : V) (d k : ℕ) (x : V) :
    0 ≤ nilliTestVec G u₁ u₂ d k x := by
  simp only [nilliTestVec]; split_ifs; exacts [zpow_nonneg (Real.sqrt_nonneg _) _, le_rfl]

private lemma nilliTestVec_self_left {V : Type*} (G : SimpleGraph V) (u₁ u₂ : V)
    (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    nilliTestVec G u₁ u₂ d k u₁ = 1 := by
  have h0 : edgeDist G u₁ u₂ u₁ = 0 := by simp [edgeDist]
  have hk0 : ¬ k = 0 := by omega
  simp [nilliTestVec, h0, hk0]

private lemma dist_le_of_nilliTestVec_ne_zero {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u₁ u₂ : V} (hu : G.Adj u₁ u₂) (d k : ℕ) {x : V}
    (hx : nilliTestVec G u₁ u₂ d k x ≠ 0) :
    G.dist x u₁ ≤ k := by
  have hlt : min (G.dist x u₁) (G.dist x u₂) < k := by
    by_contra hge; simp [nilliTestVec, edgeDist, hge] at hx
  rcases (min_cases (G.dist x u₁) (G.dist x u₂)).imp And.left And.left with heq | heq
  · omega
  · exact hconn.dist_triangle.trans (by
      rw [G.dist_eq_one_iff_adj.mpr hu.symm]; omega)

private lemma nilliTestVec_dotProduct_self {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u₁ u₂ : V) (d k : ℕ) :
    nilliTestVec G u₁ u₂ d k ⬝ᵥ nilliTestVec G u₁ u₂ d k =
      ∑ i ∈ Finset.range k,
        ((Finset.univ.filter fun x : V ↦ edgeDist G u₁ u₂ x = i).card : ℝ) *
          ((Real.sqrt ((d : ℝ) - 1)) ^ (- (i : ℤ))) ^ 2 := by
  classical
  simp only [dotProduct, nilliTestVec]
  have hterm :
      ∑ x : V,
        (if edgeDist G u₁ u₂ x < k then
          (Real.sqrt ((d : ℝ) - 1)) ^ (- (edgeDist G u₁ u₂ x : ℤ)) else 0) *
        (if edgeDist G u₁ u₂ x < k then
          (Real.sqrt ((d : ℝ) - 1)) ^ (- (edgeDist G u₁ u₂ x : ℤ)) else 0) =
      ∑ x ∈ Finset.univ.filter (fun x : V ↦ edgeDist G u₁ u₂ x < k),
        ((Real.sqrt ((d : ℝ) - 1)) ^ (- (edgeDist G u₁ u₂ x : ℤ))) ^ 2 := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  have hpart : (Finset.univ.filter fun x : V ↦ edgeDist G u₁ u₂ x < k) =
      (Finset.range k).biUnion fun i ↦ Finset.univ.filter fun x : V ↦ edgeDist G u₁ u₂ x = i := by
    ext x; simp
  rw [hterm, hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
      Finset.sum_const, nsmul_eq_mul]
  · intro i _ j _ hij; simp only [Function.onFun, Finset.disjoint_filter]
    intro x _ h1 h2; exact hij (h1.symm.trans h2)

private lemma nilliTestVec_laplacian_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {d k : ℕ} (hreg : G.IsRegularOfDegree d) (hk : 1 ≤ k) (u₁ u₂ : V) :
    let r := Real.sqrt ((d : ℝ) - 1)
    let f := nilliTestVec G u₁ u₂ d k
    let A : ℕ → Finset V := fun i ↦ Finset.univ.filter fun x : V ↦ edgeDist G u₁ u₂ x = i
    let Age : Finset V := Finset.univ.filter fun y : V ↦ k ≤ edgeDist G u₁ u₂ y
    (d : ℝ) * (f ⬝ᵥ f) - f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) =
      (∑ i ∈ Finset.range (k - 1),
        (orderedEdgesBetween G (A i) (A (i + 1)) : ℝ) *
          (r ^ (- (i : ℤ)) - r ^ (- ((i + 1 : ℕ) : ℤ))) ^ 2) +
      (orderedEdgesBetween G (A (k - 1)) Age : ℝ) * (r ^ (- ((k - 1 : ℕ) : ℤ))) ^ 2 := by
  classical
  intro r f A Age
  rw [laplacian_quadForm_eq_half_sum hreg f]
  have hp_layer : ∀ m₁ m₂ : ℕ, m₁ < k → m₂ < k →
      (∑ x : V, ∑ y : V,
        if G.Adj x y ∧ edgeDist G u₁ u₂ x = m₁ ∧ edgeDist G u₁ u₂ y = m₂ then
          (1 / 2 : ℝ) * (f x - f y) ^ 2 else 0) =
      (orderedEdgesBetween G (A m₁) (A m₂) : ℝ) *
        ((1 / 2 : ℝ) * (r ^ (- (m₁ : ℤ)) - r ^ (- (m₂ : ℤ))) ^ 2) := by
    intro m₁ m₂ hm₁ hm₂
    rw [← sum_if_adj_edgeDist_eq G u₁ u₂ (· = m₁) (· = m₂)]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hcond : G.Adj x y ∧ edgeDist G u₁ u₂ x = m₁ ∧ edgeDist G u₁ u₂ y = m₂
    · obtain ⟨hadj, hxm, hym⟩ := hcond
      have hfx : f x = r ^ (- (m₁ : ℤ)) := by simp only [f, nilliTestVec, hxm, hm₁, ↓reduceIte, r]
      have hfy : f y = r ^ (- (m₂ : ℤ)) := by simp only [f, nilliTestVec, hym, hm₂, ↓reduceIte, r]
      simp [hadj, hxm, hym, hfx, hfy]
    · simp [hcond]
  have h1_sum :
      (∑ i ∈ Finset.range (k - 1),
        (orderedEdgesBetween G (A i) (A (i + 1)) : ℝ) *
          (r ^ (- (i : ℤ)) - r ^ (- ((i + 1 : ℕ) : ℤ))) ^ 2) =
      ∑ x : V, ∑ y : V,
        if G.Adj x y ∧ edgeDist G u₁ u₂ x < k ∧ edgeDist G u₁ u₂ y < k then
          (1 / 2 : ℝ) * (f x - f y) ^ 2 else 0 := by
    have hsymm : ∀ i ∈ Finset.range (k - 1),
        (orderedEdgesBetween G (A i) (A (i + 1)) : ℝ) *
          (r ^ (- (i : ℤ)) - r ^ (- ((i + 1 : ℕ) : ℤ))) ^ 2 =
        (∑ x : V, ∑ y : V,
          if G.Adj x y ∧ edgeDist G u₁ u₂ x = i ∧ edgeDist G u₁ u₂ y = i + 1 then
            (1 / 2 : ℝ) * (f x - f y) ^ 2 else 0) +
        (∑ x : V, ∑ y : V,
          if G.Adj x y ∧ edgeDist G u₁ u₂ x = i + 1 ∧ edgeDist G u₁ u₂ y = i then
            (1 / 2 : ℝ) * (f x - f y) ^ 2 else 0) := by
      intro i hi
      have hik : i < k - 1 := Finset.mem_range.mp hi
      rw [hp_layer i (i + 1) (by omega) (by omega), hp_layer (i + 1) i (by omega) (by omega),
        orderedEdgesBetween_symm G (A (i + 1)) (A i)]; ring
    have hswap :
        ∑ i ∈ Finset.range (k - 1),
          ((∑ x : V, ∑ y : V,
            if G.Adj x y ∧ edgeDist G u₁ u₂ x = i ∧ edgeDist G u₁ u₂ y = i + 1 then
              (1 / 2 : ℝ) * (f x - f y) ^ 2 else 0) +
          (∑ x : V, ∑ y : V,
            if G.Adj x y ∧ edgeDist G u₁ u₂ x = i + 1 ∧ edgeDist G u₁ u₂ y = i then
              (1 / 2 : ℝ) * (f x - f y) ^ 2 else 0)) =
        ∑ x : V, ∑ y : V, ∑ i ∈ Finset.range (k - 1),
          ((if G.Adj x y ∧ edgeDist G u₁ u₂ x = i ∧ edgeDist G u₁ u₂ y = i + 1 then
              (1 / 2 : ℝ) * (f x - f y) ^ 2 else 0) +
           (if G.Adj x y ∧ edgeDist G u₁ u₂ x = i + 1 ∧ edgeDist G u₁ u₂ y = i then
              (1 / 2 : ℝ) * (f x - f y) ^ 2 else 0)) := by
      simp_rw [← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl hsymm, hswap]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hadj : G.Adj x y
    · by_cases hlt : edgeDist G u₁ u₂ x < k ∧ edgeDist G u₁ u₂ y < k
      · obtain ⟨hxk, hyk⟩ := hlt
        have hd1 := edgeDist_le_add_one_of_adj hconn u₁ u₂ hadj
        have hd2 := edgeDist_le_add_one_of_adj hconn u₁ u₂ hadj.symm
        rcases lt_trichotomy (edgeDist G u₁ u₂ x) (edgeDist G u₁ u₂ y) with hlt_xy | heq_xy | hgt_xy
        · have hy_eq : edgeDist G u₁ u₂ y = edgeDist G u₁ u₂ x + 1 := by omega
          have hmem : edgeDist G u₁ u₂ x ∈ Finset.range (k - 1) := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single (edgeDist G u₁ u₂ x)
            (fun j _ hj ↦ by
              have h1 : ¬ (edgeDist G u₁ u₂ x = j ∧ edgeDist G u₁ u₂ y = j + 1) := by omega
              have h2 : ¬ (edgeDist G u₁ u₂ x = j + 1 ∧ edgeDist G u₁ u₂ y = j) := by omega
              simp [h1, h2])
            (fun hnot ↦ absurd hmem hnot)]
          have hxk1 : edgeDist G u₁ u₂ x + 1 < k := by omega
          simp [hadj, hy_eq, hxk, hxk1]
        · have hfx_eq : f x = f y := by simp [f, nilliTestVec, heq_xy]
          simp [hadj, hxk, hyk, hfx_eq]
        · have hx_eq : edgeDist G u₁ u₂ x = edgeDist G u₁ u₂ y + 1 := by omega
          have hmem : edgeDist G u₁ u₂ y ∈ Finset.range (k - 1) := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single (edgeDist G u₁ u₂ y)
            (fun j _ hj ↦ by
              have h1 : ¬ (edgeDist G u₁ u₂ x = j ∧ edgeDist G u₁ u₂ y = j + 1) := by omega
              have h2 : ¬ (edgeDist G u₁ u₂ x = j + 1 ∧ edgeDist G u₁ u₂ y = j) := by omega
              simp [h1, h2])
            (fun hnot ↦ absurd hmem hnot)]
          have hyk1 : edgeDist G u₁ u₂ y + 1 < k := by omega
          simp [hadj, hx_eq, hyk, hyk1]
      · simp only [hadj, hlt, true_and, ↓reduceIte]
        exact Finset.sum_eq_zero fun j hj ↦ by
          have hjk : j < k - 1 := Finset.mem_range.mp hj
          have h1 : ¬ (edgeDist G u₁ u₂ x = j ∧ edgeDist G u₁ u₂ y = j + 1) := by omega
          have h2 : ¬ (edgeDist G u₁ u₂ x = j + 1 ∧ edgeDist G u₁ u₂ y = j) := by omega
          simp [h1, h2]
    · simp [hadj]
  have h2_sum :
      (orderedEdgesBetween G (A (k - 1)) Age : ℝ) * (r ^ (- ((k - 1 : ℕ) : ℤ))) ^ 2 =
      ∑ x : V, ∑ y : V,
        if G.Adj x y ∧ ¬ (edgeDist G u₁ u₂ x < k ∧ edgeDist G u₁ u₂ y < k) then
          (1 / 2 : ℝ) * (f x - f y) ^ 2 else 0 := by
    set c := (1 / 2 : ℝ) * (r ^ (- ((k - 1 : ℕ) : ℤ))) ^ 2
    have hk1 : k - 1 < k := by omega
    have hnk : ¬ k ≤ k - 1 := by omega
    have hhalf : ∀ x y : V,
        (if G.Adj x y ∧ ¬ (edgeDist G u₁ u₂ x < k ∧ edgeDist G u₁ u₂ y < k) then
          (1 / 2 : ℝ) * (f x - f y) ^ 2 else 0) =
        (if G.Adj x y ∧ edgeDist G u₁ u₂ x = k - 1 ∧ k ≤ edgeDist G u₁ u₂ y then c else 0) +
        (if G.Adj x y ∧ k ≤ edgeDist G u₁ u₂ x ∧ edgeDist G u₁ u₂ y = k - 1 then c else 0) := by
      intro x y
      by_cases hadj : G.Adj x y
      · have hd1 := edgeDist_le_add_one_of_adj hconn u₁ u₂ hadj
        have hd2 := edgeDist_le_add_one_of_adj hconn u₁ u₂ hadj.symm
        by_cases hxk : edgeDist G u₁ u₂ x < k <;> by_cases hyk : edgeDist G u₁ u₂ y < k
        · simp [hadj, hxk, hyk,
            show ¬ (edgeDist G u₁ u₂ x = k - 1 ∧ k ≤ edgeDist G u₁ u₂ y) by omega,
            show ¬ (k ≤ edgeDist G u₁ u₂ x ∧ edgeDist G u₁ u₂ y = k - 1) by omega]
        · have h1x : edgeDist G u₁ u₂ x = k - 1 := by omega
          have h1y : k ≤ edgeDist G u₁ u₂ y := by omega
          have hfx : f x = r ^ (- ((k - 1 : ℕ) : ℤ)) := by simp [f, nilliTestVec, h1x, hk1, r]
          have hfy : f y = 0 := by simp [f, nilliTestVec, hyk]
          simp [hadj, hyk, h1x, h1y, hnk, hfx, hfy, c]
        · have h2x : k ≤ edgeDist G u₁ u₂ x := by omega
          have h2y : edgeDist G u₁ u₂ y = k - 1 := by omega
          have hfx : f x = 0 := by simp [f, nilliTestVec, hxk]
          have hfy : f y = r ^ (- ((k - 1 : ℕ) : ℤ)) := by simp [f, nilliTestVec, h2y, hk1, r]
          simp [hadj, hxk, h2x, h2y, hnk, hfx, hfy, c]
        · have hfx : f x = 0 := by simp [f, nilliTestVec, hxk]
          have hfy : f y = 0 := by simp [f, nilliTestVec, hyk]
          have h1 : ¬ (edgeDist G u₁ u₂ x = k - 1 ∧ k ≤ edgeDist G u₁ u₂ y) := by omega
          have h2 : ¬ (k ≤ edgeDist G u₁ u₂ x ∧ edgeDist G u₁ u₂ y = k - 1) := by omega
          simp [hadj, hxk, hyk, h1, h2, hfx, hfy]
      · simp [hadj]
    simp only [hhalf, Finset.sum_add_distrib]
    rw [sum_if_adj_edgeDist_eq G u₁ u₂ (· = k - 1) (k ≤ ·) c,
      sum_if_adj_edgeDist_eq G u₁ u₂ (k ≤ ·) (· = k - 1) c,
      orderedEdgesBetween_symm G Age (A (k - 1))]
    dsimp only [A, Age, c]; ring
  rw [h1_sum, h2_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hadj : G.Adj x y <;> by_cases hlt : edgeDist G u₁ u₂ x < k ∧ edgeDist G u₁ u₂ y < k <;>
    simp [hadj, hlt]

private lemma nilliTestVec_quadForm_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {d k : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 3 ≤ d) (hk : 1 ≤ k)
    {u₁ u₂ : V} (hu : G.Adj u₁ u₂) :
    let r := Real.sqrt ((d : ℝ) - 1)
    let f := nilliTestVec G u₁ u₂ d k
    (2 * r - (2 * r - 1) / (k : ℝ)) * (f ⬝ᵥ f) ≤ f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) := by
  classical
  intro r f
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_gt_one : 1 < r := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hr_sq : r ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hd_sub_cast : ((d - 1 : ℕ) : ℝ) = r ^ 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, hr_sq]
  have hzpow : ∀ i : ℕ, r ^ (- ((i + 1 : ℕ) : ℤ)) = r ^ (- (i : ℤ)) * r⁻¹ := fun i ↦ by
    rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hr_pos.ne', zpow_neg_one]
  set A : ℕ → Finset V := fun i ↦ Finset.univ.filter fun x : V ↦ edgeDist G u₁ u₂ x = i
  set Age : Finset V := Finset.univ.filter fun y : V ↦ k ≤ edgeDist G u₁ u₂ y
  set b : ℕ → ℝ := fun i ↦ ((A i).card : ℝ) * (r ^ (- (i : ℤ))) ^ 2
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun i ↦ by
    have hcard_le : ((A (i + 1)).card : ℝ) ≤ r ^ 2 * ((A i).card : ℝ) := by
      have hnat : ((A (i + 1)).card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * ((A i).card : ℝ) := by
        exact_mod_cast card_edgeDist_layer_le_next hconn hreg hu i
      rwa [hd_sub_cast] at hnat
    dsimp only [b]; rw [hzpow]
    calc
      ((A (i + 1)).card : ℝ) * (r ^ (- (i : ℤ)) * r⁻¹) ^ 2
          ≤ (r ^ 2 * ((A i).card : ℝ)) * (r ^ (- (i : ℤ)) * r⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
      _ = ((A i).card : ℝ) * (r ^ (- (i : ℤ))) ^ 2 * (r * r⁻¹) ^ 2 := by ring
      _ = ((A i).card : ℝ) * (r ^ (- (i : ℤ))) ^ 2 := by
            rw [mul_inv_cancel₀ hr_pos.ne', one_pow, mul_one]
  have hff : f ⬝ᵥ f = ∑ i ∈ Finset.range k, b i := nilliTestVec_dotProduct_self G u₁ u₂ d k
  have hbk_le : (k : ℝ) * b (k - 1) ≤ f ⬝ᵥ f := by
    rw [hff]
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum fun i hi ↦ hb_anti (by have := Finset.mem_range.mp hi; omega) :
        ∑ _i ∈ Finset.range k, b (k - 1) ≤ ∑ i ∈ Finset.range k, b i)
  have hterm1 :
      (∑ i ∈ Finset.range (k - 1),
        (orderedEdgesBetween G (A i) (A (i + 1)) : ℝ) *
          (r ^ (- (i : ℤ)) - r ^ (- ((i + 1 : ℕ) : ℤ))) ^ 2) ≤
      (r - 1) ^ 2 * ∑ i ∈ Finset.range (k - 1), b i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have he_le : (orderedEdgesBetween G (A i) (A (i + 1)) : ℝ) ≤ r ^ 2 * ((A i).card : ℝ) := by
      have hnat : (orderedEdgesBetween G (A i) (A (i + 1)) : ℝ) ≤
          ((d - 1 : ℕ) : ℝ) * ((A i).card : ℝ) := by
        exact_mod_cast card_edgeDist_layer_succ_le hconn hreg hu i
      rwa [hd_sub_cast] at hnat
    rw [hzpow]
    calc
      (orderedEdgesBetween G (A i) (A (i + 1)) : ℝ) * (r ^ (- (i : ℤ)) - r ^ (- (i : ℤ)) * r⁻¹) ^ 2
          ≤ (r ^ 2 * ((A i).card : ℝ)) * (r ^ (- (i : ℤ)) - r ^ (- (i : ℤ)) * r⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_right he_le (sq_nonneg _)
      _ = ((A i).card : ℝ) * (r ^ (- (i : ℤ))) ^ 2 * (r - r * r⁻¹) ^ 2 := by ring
      _ = (r - 1) ^ 2 * b i := by rw [mul_inv_cancel₀ hr_pos.ne']; dsimp only [b]; ring
  have hterm2 :
      (orderedEdgesBetween G (A (k - 1)) Age : ℝ) * (r ^ (- ((k - 1 : ℕ) : ℤ))) ^ 2 ≤
        ((r - 1) ^ 2 + (2 * r - 1)) * b (k - 1) := by
    have he_le : (orderedEdgesBetween G (A (k - 1)) Age : ℝ) ≤ r ^ 2 * ((A (k - 1)).card : ℝ) := by
      have hnat : (orderedEdgesBetween G (A (k - 1)) Age : ℝ) ≤
          ((d - 1 : ℕ) : ℝ) * ((A (k - 1)).card : ℝ) := by
        exact_mod_cast card_edgeDist_tail_le hconn hreg hu hk
      rwa [hd_sub_cast] at hnat
    calc
      (orderedEdgesBetween G (A (k - 1)) Age : ℝ) * (r ^ (- ((k - 1 : ℕ) : ℤ))) ^ 2
          ≤ (r ^ 2 * ((A (k - 1)).card : ℝ)) * (r ^ (- ((k - 1 : ℕ) : ℤ))) ^ 2 :=
            mul_le_mul_of_nonneg_right he_le (sq_nonneg _)
      _ = ((r - 1) ^ 2 + (2 * r - 1)) * b (k - 1) := by dsimp only [b]; ring
  have hrange_split : (∑ i ∈ Finset.range (k - 1), b i) + b (k - 1) = f ⬝ᵥ f := by
    rw [hff]; conv_rhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
  have hbk_div : b (k - 1) ≤ (f ⬝ᵥ f) / (k : ℝ) :=
    (le_div_iff₀' (Nat.cast_pos.mpr hk)).mpr hbk_le
  have hlap_le :
      (d : ℝ) * (f ⬝ᵥ f) - f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) ≤
        ((r - 1) ^ 2 + (2 * r - 1) / (k : ℝ)) * (f ⬝ᵥ f) := by
    calc
      (d : ℝ) * (f ⬝ᵥ f) - f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)
          = (∑ i ∈ Finset.range (k - 1),
              (orderedEdgesBetween G (A i) (A (i + 1)) : ℝ) *
                (r ^ (- (i : ℤ)) - r ^ (- ((i + 1 : ℕ) : ℤ))) ^ 2) +
            (orderedEdgesBetween G (A (k - 1)) Age : ℝ) * (r ^ (- ((k - 1 : ℕ) : ℤ))) ^ 2 :=
            nilliTestVec_laplacian_eq hconn hreg hk u₁ u₂
      _ ≤ (r - 1) ^ 2 * (∑ i ∈ Finset.range (k - 1), b i) +
            ((r - 1) ^ 2 + (2 * r - 1)) * b (k - 1) := add_le_add hterm1 hterm2
      _ = (r - 1) ^ 2 * (f ⬝ᵥ f) + (2 * r - 1) * b (k - 1) := by rw [← hrange_split]; ring
      _ ≤ (r - 1) ^ 2 * (f ⬝ᵥ f) + (2 * r - 1) * ((f ⬝ᵥ f) / (k : ℝ)) :=
            add_le_add le_rfl
              (mul_le_mul_of_nonneg_left hbk_div (show (0 : ℝ) ≤ 2 * r - 1 by linarith))
      _ = ((r - 1) ^ 2 + (2 * r - 1) / (k : ℝ)) * (f ⬝ᵥ f) := by ring
  have hd_eq : (d : ℝ) = r ^ 2 + 1 := by linarith
  have hlin : ((d : ℝ) - ((r - 1) ^ 2 + (2 * r - 1) / (k : ℝ))) * (f ⬝ᵥ f) =
      (2 * r - (2 * r - 1) / (k : ℝ)) * (f ⬝ᵥ f) := by rw [hd_eq]; ring
  linarith

/-- **Alon--Boppana finite-distance bound (Nilli 1991)**: if `G` is a connected `d`-regular finite
simple graph (`d ≥ 3`) containing two vertices `u, v` at distance `G.dist u v ≥ 2 * k + 2`
(`k ≥ 1`), then the second-largest adjacency eigenvalue satisfies
`λ₁(G) ≥ 2 √(d - 1) - (2 √(d - 1) - 1) / k`. -/
theorem alon_boppana_of_dist_ge
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 3 ≤ d)
    {k : ℕ} (hk : 1 ≤ k) {u v : V} (hdist : 2 * k + 2 ≤ G.dist u v) :
    have : Nontrivial V := ⟨⟨u, v, fun huv ↦ by subst huv; simp at hdist⟩⟩
    2 * Real.sqrt ((d : ℝ) - 1) - (2 * Real.sqrt ((d : ℝ) - 1) - 1) / (k : ℝ) ≤
      G.adjEigenvalues ⟨1, Fintype.one_lt_card⟩ := by
  have hV : 2 ≤ Fintype.card V := by
    have : Nontrivial V := ⟨⟨u, v, fun huv ↦ by subst huv; simp at hdist⟩⟩
    exact Nat.succ_le_of_lt Fintype.one_lt_card
  obtain ⟨u₂, hu₂⟩ := show (G.neighborFinset u).Nonempty by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree, hreg u]; omega
  obtain ⟨v₂, hv₂⟩ := show (G.neighborFinset v).Nonempty by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree, hreg v]; omega
  have hu : G.Adj u u₂ := (G.mem_neighborFinset u u₂).mp hu₂
  have hv : G.Adj v v₂ := (G.mem_neighborFinset v v₂).mp hv₂
  set f := nilliTestVec G u u₂ d k
  set g := nilliTestVec G v v₂ d k
  have hfg_sep : ∀ x y : V, f x ≠ 0 → g y ≠ 0 → x ≠ y ∧ ¬ G.Adj x y := by
    intro x y hfx hgy
    have hxu := dist_le_of_nilliTestVec_ne_zero hconn hu d k hfx
    have hyv := dist_le_of_nilliTestVec_ne_zero hconn hv d k hgy
    have hxy_dist : 2 ≤ G.dist x y := by
      have htri1 := hconn.dist_triangle (u := u) (v := x) (w := v)
      have htri2 := hconn.dist_triangle (u := x) (v := y) (w := v)
      rw [G.dist_comm (u := u) (v := x)] at htri1; omega
    refine ⟨fun hxy ↦ by subst hxy; simp at hxy_dist, fun hadj ↦ ?_⟩
    rw [G.dist_eq_one_iff_adj.mpr hadj] at hxy_dist; omega
  have hg_sum_pos : 0 < ∑ x : V, g x := by
    refine lt_of_lt_of_le (zero_lt_one : (0 : ℝ) < 1) ?_
    rw [← nilliTestVec_self_left G v v₂ d hk]
    exact Finset.single_le_sum (fun x _ ↦ nilliTestVec_nonneg G v v₂ d k x) (Finset.mem_univ v)
  set c : ℝ := (∑ x : V, f x) / (∑ x : V, g x)
  set h : V → ℝ := fun x ↦ f x - c * g x
  have hh_sum : ∑ x : V, h x = 0 := by
    simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, c]
    rw [div_mul_cancel₀ _ hg_sum_pos.ne', sub_self]
  have hh_ne : h ≠ 0 := by
    intro h0
    have hval := congrFun h0 u
    have hfu : f u = 1 := nilliTestVec_self_left G u u₂ d hk
    have hgu : g u = 0 := by
      by_contra hgu_ne; exact (hfg_sep u u (by rw [hfu]; exact one_ne_zero) hgu_ne).1 rfl
    simp [h, hfu, hgu] at hval
  have hdot_fg : ∀ x : V, f x * g x = 0 := fun x ↦ by
    by_cases hfx : f x = 0; · simp [hfx]
    by_cases hgx : g x = 0; · simp [hgx]
    exact False.elim ((hfg_sep x x hfx hgx).1 rfl)
  have hquad_fg : ∀ x y : V, f x * (G.adjMatrix ℝ x y * g y) = 0 := fun x y ↦ by
    by_cases hfx : f x = 0; · simp [hfx]
    by_cases hgy : g y = 0; · simp [hgy]
    simp [SimpleGraph.adjMatrix_apply, (hfg_sep x y hfx hgy).2]
  have hh_norm : h ⬝ᵥ h = f ⬝ᵥ f + c ^ 2 * (g ⬝ᵥ g) := by
    simp only [dotProduct, h, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by linear_combination (-2 * c) * hdot_fg x
  have hh_quad : h ⬝ᵥ (G.adjMatrix ℝ *ᵥ h) =
      f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) + c ^ 2 * (g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g)) := by
    simp only [dotProduct, Matrix.mulVec, h, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hsymm : G.adjMatrix ℝ x y = G.adjMatrix ℝ y x := by
      simp [SimpleGraph.adjMatrix_apply, adj_comm]
    calc
      (f x - c * g x) * (G.adjMatrix ℝ x y * (f y - c * g y))
          = f x * (G.adjMatrix ℝ x y * f y) + c ^ 2 * (g x * (G.adjMatrix ℝ x y * g y)) -
              c * (f x * (G.adjMatrix ℝ x y * g y)) -
              c * (f y * (G.adjMatrix ℝ y x * g x)) := by rw [← hsymm]; ring
      _ = f x * (G.adjMatrix ℝ x y * f y) + c ^ 2 * (g x * (G.adjMatrix ℝ x y * g y)) := by
            rw [hquad_fg x y, hquad_fg y x]; ring
  set lam := 2 * Real.sqrt ((d : ℝ) - 1) - (2 * Real.sqrt ((d : ℝ) - 1) - 1) / (k : ℝ)
  have hh_bound : lam * (h ⬝ᵥ h) ≤ h ⬝ᵥ (G.adjMatrix ℝ *ᵥ h) := by
    rw [hh_norm, hh_quad, mul_add, ← mul_assoc, mul_comm lam (c ^ 2), mul_assoc]
    exact add_le_add (nilliTestVec_quadForm_bound hconn hreg hd hk hu)
      (mul_le_mul_of_nonneg_left (nilliTestVec_quadForm_bound hconn hreg hd hk hv) (sq_nonneg c))
  simpa using hreg.le_adjEigenvalues_one_of_sum_eq_zero hV hh_ne hh_sum hh_bound

/-- **Alon--Boppana finite-diameter bound (Nilli 1991)**: for any connected `d`-regular finite
simple graph `G` (`d ≥ 3`) with diameter `G.diam ≥ 2 * k + 2` (`k ≥ 1`), the second-largest
adjacency eigenvalue satisfies `λ₁(G) ≥ 2 √(d - 1) - (2 √(d - 1) - 1) / k`. -/
theorem alon_boppana_diameter_lowerBound
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 3 ≤ d)
    {k : ℕ} (hk : 1 ≤ k) (hdiam : 2 * k + 2 ≤ G.diam) :
    have : Nontrivial V := SimpleGraph.nontrivial_of_diam_ne_zero (G := G) (by omega)
    2 * Real.sqrt ((d : ℝ) - 1) - (2 * Real.sqrt ((d : ℝ) - 1) - 1) / (k : ℝ) ≤
      G.adjEigenvalues ⟨1, Fintype.one_lt_card⟩ := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  exact alon_boppana_of_dist_ge hconn hreg hd hk (huv.symm ▸ hdiam)

end AlonBoppanaFinite

/-! ### 4. Moore Neighborhood Bound and Asymptotic Alon--Boppana Theorem -/

section AlonBoppanaAsymptotic

private lemma card_dist_sphere_succ_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (v : V) (i : ℕ) :
    (Finset.univ.filter fun w : V ↦ G.dist v w = i + 2).card ≤
      (d - 1) * (Finset.univ.filter fun x : V ↦ G.dist v x = i + 1).card := by
  classical
  set S1 : Finset V := Finset.univ.filter fun x : V ↦ G.dist v x = i + 1
  set S2 : Finset V := Finset.univ.filter fun w : V ↦ G.dist v w = i + 2
  have hprev : ∀ w : V, w ∈ S2 → ∃ x ∈ S1, G.Adj x w := by
    intro w hw
    have hwi : G.dist v w = i + 2 := (Finset.mem_filter.mp hw).2
    obtain ⟨x, hwx, hx⟩ := exists_adj_dist_eq_sub_one hconn (show 1 ≤ G.dist v w by omega)
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hwx.symm⟩
  choose! f hfS1 hfadj using hprev
  have hle1 : S2.card ≤ orderedEdgesBetween G S1 S2 := by
    rw [orderedEdgesBetween_def]
    exact Finset.card_le_card_of_injOn (fun w ↦ (f w, w))
      (fun w hw ↦ Rel.mem_interedges_iff.mpr ⟨hfS1 w hw, hw, hfadj w hw⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
  refine hle1.trans ?_
  rw [orderedEdgesBetween_eq_sum_card_filter, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have hxi : G.dist v x = i + 1 := (Finset.mem_filter.mp hx).2
  obtain ⟨z, hxz, hz⟩ := exists_adj_dist_eq_sub_one hconn (show 1 ≤ G.dist v x by omega)
  exact card_adj_mem_le_sub_one hreg S2 hxz fun hzmem ↦ by
    have := (Finset.mem_filter.mp hzmem).2; omega

/-- **Moore ball cardinality upper bound**: in a connected `d`-regular finite simple graph, every
closed ball of radius `r` contains at most `1 + d ∑_{j < r} (d - 1)^j` vertices. -/
theorem card_closedBall_le_moore
    {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) (v : V) (r : ℕ) :
    (Finset.univ.filter fun w : V ↦ G.dist v w ≤ r).card ≤
      1 + d * ∑ j ∈ Finset.range r, (d - 1) ^ j := by
  classical
  set S : ℕ → Finset V := fun i ↦ Finset.univ.filter fun w : V ↦ G.dist v w = i
  have hS0 : (S 0).card = 1 := by
    have heq : S 0 = {v} := by
      ext w
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [hconn.dist_eq_zero_iff, eq_comm]
    rw [heq, Finset.card_singleton]
  have hS1 : (S 1).card ≤ d := by
    have hsub : S 1 ⊆ G.neighborFinset v := fun w hw ↦
      (G.mem_neighborFinset v w).mpr (G.dist_eq_one_iff_adj.mp (Finset.mem_filter.mp hw).2)
    exact (Finset.card_le_card hsub).trans_eq ((G.card_neighborFinset_eq_degree v).trans (hreg v))
  have hSj : ∀ j : ℕ, (S (j + 1)).card ≤ d * (d - 1) ^ j := by
    intro j
    induction j with
    | zero => simpa using hS1
    | succ j ih =>
      calc
        (S (j + 2)).card ≤ (d - 1) * (S (j + 1)).card := card_dist_sphere_succ_le hconn hreg v j
        _ ≤ (d - 1) * (d * (d - 1) ^ j) := Nat.mul_le_mul_left _ ih
        _ = d * (d - 1) ^ (j + 1) := by ring
  have hpart :
      (Finset.univ.filter fun w : V ↦ G.dist v w ≤ r) = (Finset.range (r + 1)).biUnion S := by
    ext w; simp [S]
  rw [hpart, Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun w h1 h2 ↦
      hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)),
    Finset.sum_range_succ', hS0, add_comm, Finset.mul_sum]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun j _ ↦ hSj j) 1

/-- **Moore diameter upper bound on vertex count**: a connected `d`-regular finite simple graph of
diameter `G.diam ≤ r` has at most `1 + d ∑_{j < r} (d - 1)^j` vertices. -/
theorem card_le_moore_of_diam_le
    {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {r : ℕ} (hdiam : G.diam ≤ r) :
    Fintype.card V ≤ 1 + d * ∑ j ∈ Finset.range r, (d - 1) ^ j := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨v⟩ := hconn.nonempty
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  have huniv : Finset.univ = (Finset.univ.filter fun w : V ↦ G.dist v w ≤ r) := by
    ext w; simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
    exact (G.dist_le_diam hediam).trans hdiam
  rw [← Finset.card_univ, huniv]; exact card_closedBall_le_moore hconn hreg v r

/-- Any connected `d`-regular finite simple graph with strictly more than
`1 + d ∑_{j < 2 * k + 1} (d - 1)^j` vertices has diameter at least `2 * k + 2`. -/
theorem two_mul_add_two_le_diam_of_moore_lt
    {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) (k : ℕ)
    (hlt : 1 + d * ∑ j ∈ Finset.range (2 * k + 1), (d - 1) ^ j < Fintype.card V) :
    2 * k + 2 ≤ G.diam := by
  by_contra hlt_diam; exact not_lt_of_ge (card_le_moore_of_diam_le hconn hreg (by omega)) hlt

/-- Every connected `d`-regular finite simple graph with `1 ≤ d` has at least `2` vertices. -/
theorem two_le_card_of_connected_of_isRegularOfDegree
    {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    2 ≤ Fintype.card V := by
  classical
  obtain ⟨v⟩ := hconn.nonempty
  obtain ⟨w, hw⟩ := show (G.neighborFinset v).Nonempty by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree, hreg v]; omega
  have : Nontrivial V := ⟨⟨v, w, G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)⟩⟩
  exact Nat.succ_le_of_lt Fintype.one_lt_card

/-- **Asymptotic Alon--Boppana theorem**: for any fixed degree `d ≥ 3` and any sequence of
connected `d`-regular finite simple graphs `G n` with `|V n| → ∞`, the second-largest adjacency
eigenvalue satisfies `liminf_{n → ∞} λ₁(G n) ≥ 2 √(d - 1)`. -/
theorem alon_boppana_asymptotic_two_sqrt
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj]
    {d : ℕ} (hd : 3 ≤ d)
    (hconn : ∀ n, (G n).Connected) (hreg : ∀ n, (G n).IsRegularOfDegree d)
    (hcard : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop) :
    2 * Real.sqrt ((d : ℝ) - 1) ≤
      Filter.liminf (fun n : ℕ ↦
        (G n).adjEigenvalues
          ⟨1, two_le_card_of_connected_of_isRegularOfDegree (hconn n) (hreg n) (by omega)⟩)
        Filter.atTop := by
  let f : ℕ → ℝ := fun n ↦
    (G n).adjEigenvalues
      ⟨1, two_le_card_of_connected_of_isRegularOfDegree (hconn n) (hreg n) (by omega)⟩
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f :=
    ⟨(d : ℝ), Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n : ℕ ↦
      (abs_le.mp ((abs_adjEigenvalues_le_secondAbsEigenvalue Nat.one_pos).trans
        (secondAbsEigenvalue_le_of_isRegularOfDegree (hreg n)))).2)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hr_ge : 1 ≤ Real.sqrt ((d : ℝ) - 1) := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (d : ℝ) - 1 by linarith)
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((2 * Real.sqrt ((d : ℝ) - 1) - 1) / ε)
  set k : ℕ := max k₀ 1
  have hk_pos : 1 ≤ k := le_max_right _ _
  have herr : (2 * Real.sqrt ((d : ℝ) - 1) - 1) / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hk_pos)]
    have hk_le : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left k₀ 1
    have hmul := (div_lt_iff₀ hε).mp (hk₀.trans_le hk_le); linarith
  set M : ℕ := 1 + d * ∑ j ∈ Finset.range (2 * k + 1), (d - 1) ^ j
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 2 * Real.sqrt ((d : ℝ) - 1) - ε ≤ f n := by
    refine (Filter.tendsto_atTop.mp hcard (M + 1)).mono fun n hn ↦ ?_
    have hab := alon_boppana_diameter_lowerBound (hconn n) (hreg n) hd hk_pos
      (two_mul_add_two_le_diam_of_moore_lt (hconn n) (hreg n) k (by omega))
    dsimp only [f]; linarith
  exact sub_le_iff_le_add.mp (Filter.le_liminf_of_le hbdd.isCoboundedUnder_ge hev)

end AlonBoppanaAsymptotic

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for equitable partitions and Haemers quotient interlacing on `C₄` with
bipartition `i ↦ i mod 2`: quotient matrix `![![0, 2], ![2, 0]]`, characteristic polynomial
`(X - 2)(X + 2)`, and eigenvalue interlacing with `C₄`. -/
private theorem equitable_haemers_cycleGraph_four_witness :
    let G := SimpleGraph.cycleGraph 4
    let π : Fin 4 → Fin 2 := fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
    let B : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 2], ![2, 0]]
    IsEquitablePartition G π B ∧ Function.Surjective π ∧
      symmPartitionQuotientMatrix G π = B ∧
      Matrix.Interlaces (isHermitian_symmPartitionQuotientMatrix G π)
        G.isHermitian_adjMatrix_real ∧
      (symmPartitionQuotientMatrix G π).charpoly =
        (Polynomial.X - Polynomial.C 2) * (Polynomial.X + Polynomial.C 2) := by
  intro G π B
  have heq : IsEquitablePartition G π B := by
    intro i b
    rw [Finset.sum_filter, Fin.sum_univ_four]
    have hG_adj : ∀ u v : Fin 4, G.adjMatrix ℝ u v = ((G.adjMatrix ℕ u v : ℕ) : ℝ) := fun u v ↦ by
      simp [SimpleGraph.adjMatrix_apply]
    have hB_nat : ∀ a c : Fin 2, B a c =
      ((![![0, 2], ![2, 0]] : Matrix (Fin 2) (Fin 2) ℕ) a c : ℝ) :=
      fun a c ↦ by fin_cases a <;> fin_cases c <;> simp [B]
    rw [hG_adj, hG_adj, hG_adj, hG_adj, hB_nat]; norm_cast
    fin_cases i <;> fin_cases b <;> decide
  have hsurj : Function.Surjective π := fun b ↦ by fin_cases b <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  have hsymm_eq : symmPartitionQuotientMatrix G π = B := by
    have hpm := partitionQuotientMatrix_eq_of_isEquitablePartition heq hsurj
    have hc : ∀ a : Fin 2, ((Finset.univ.filter fun j : Fin 4 ↦ π j = a).card : ℝ) = 2 := by
      intro a; fin_cases a <;>
      · dsimp only
        exact_mod_cast (by decide : (Finset.univ.filter fun j : Fin 4 ↦ π j = _).card = 2)
    ext a b
    have hba := congrFun (congrFun hpm a) b
    rw [partitionQuotientMatrix_apply, hc a] at hba
    rw [symmPartitionQuotientMatrix_apply, hc a, hc b, Real.mul_self_sqrt (by norm_num), hba]
  have hchar : (symmPartitionQuotientMatrix G π).charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X + Polynomial.C 2) := by
    have htr : B.trace = 0 := by simp [B, Matrix.trace, Matrix.diag]
    have hdet : B.det = -4 := by rw [Matrix.det_fin_two]; simp [B]; norm_num
    rw [hsymm_eq, Matrix.charpoly_fin_two, htr, hdet]
    simp only [map_zero, zero_mul, sub_zero, map_neg, show (4 : ℝ) = 2 ^ 2 by norm_num, map_pow]
    ring
  exact ⟨heq, hsurj, hsymm_eq, haemers_quotient_interlacing G hsurj, hchar⟩

/-- Sharpness witness for the Cvetković inertia bound on `K₃`: `α(K₃) = 1` matches the exact
count `1` of nonnegative eigenvalues (`(n₊, n₋, n₀) = (1, 2, 0)`). -/
private theorem cvetkovic_inertia_completeGraph_fin_three_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    G.indepNum = 1 ∧
      (Finset.univ.filter fun i : Fin (Fintype.card (Fin 3)) ↦
        0 ≤ G.adjEigenvalues i).card = 1 ∧
      (Finset.univ.filter fun i : Fin (Fintype.card (Fin 3)) ↦
        G.adjEigenvalues i ≤ 0).card = 2 ∧
      PaperLib.Matrix.inertia (G.adjMatrix ℝ) = (1, 2, 0) := by
  intro G
  have hspec := SimpleGraph.isSpectralExpander_top_fin_three
  have hlam0 : G.adjEigenvalues 0 = 2 := by simpa [G] using hspec.adjEigenvalues_zero_eq
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 3)))) = {0, 1, 2} := by decide
  have hsum : G.adjEigenvalues 0 + G.adjEigenvalues 1 + G.adjEigenvalues 2 = 0 := by
    have h0 := G.sum_adjEigenvalues_eq_zero; rw [huniv] at h0; simpa [add_assoc] using h0
  have hlam1_le := (abs_le.mp (hspec.abs_adjEigenvalues_le (i := 1) (by decide))).2
  have hlam2_ge := (abs_le.mp (hspec.abs_adjEigenvalues_le (i := 2) (by decide))).1
  have hanti : G.adjEigenvalues 2 ≤ G.adjEigenvalues 1 := G.adjEigenvalues_antitone (by decide)
  have hlam1 : G.adjEigenvalues 1 = -1 := by linarith
  have hlam2 : G.adjEigenvalues 2 = -1 := by linarith
  have hnonneg : (Finset.univ.filter fun i : Fin (Fintype.card (Fin 3)) ↦
      0 ≤ G.adjEigenvalues i).card = 1 := by
    rw [huniv]; simp [Finset.filter_insert, Finset.filter_singleton, hlam0, hlam1, hlam2]
    norm_num
  have hnonpos : (Finset.univ.filter fun i : Fin (Fintype.card (Fin 3)) ↦
      G.adjEigenvalues i ≤ 0).card = 2 := by
    rw [huniv]; simp [Finset.filter_insert, Finset.filter_singleton, hlam0, hlam1, hlam2]
    norm_num
  have hind : G.indepNum = 1 := by
    have hle := cvetkovic_inertia_indepNum_le G; rw [hnonneg, hnonpos] at hle
    have hi : G.IsIndepSet (({0} : Finset (Fin 3)) : Set (Fin 3)) := fun a ha b hb hab ↦ by
      simp at ha hb; exact absurd (ha.trans hb.symm) hab
    have hge : 1 ≤ G.indepNum := by simpa using hi.card_le_indepNum
    omega
  have hinert : PaperLib.Matrix.inertia (G.adjMatrix ℝ) = (1, 2, 0) := by
    rw [inertia_eq_of_adjEigenvalues, huniv]
    simp [Finset.filter_insert, Finset.filter_singleton, hlam0, hlam1, hlam2]
    norm_num
  exact ⟨hind, hnonneg, hnonpos, hinert⟩

/-- Non-vacuity witness for the Cvetković inertia bound on `C₄`: `α(C₄) = 2 ≤ min(3, 3) = 3`
with inertia `(n₊, n₋, n₀) = (1, 1, 2)`. -/
private theorem cvetkovic_inertia_cycleGraph_four_witness :
    let G := SimpleGraph.cycleGraph 4
    G.indepNum = 2 ∧
      (Finset.univ.filter fun i : Fin (Fintype.card (Fin 4)) ↦
        0 ≤ G.adjEigenvalues i).card = 3 ∧
      (Finset.univ.filter fun i : Fin (Fintype.card (Fin 4)) ↦
        G.adjEigenvalues i ≤ 0).card = 3 ∧
      PaperLib.Matrix.inertia (G.adjMatrix ℝ) = (1, 1, 2) := by
  intro G
  have hram := SimpleGraph.isRamanujan_cycleGraph (by decide : 3 ≤ 4)
  have hlam0 : G.adjEigenvalues 0 = 2 := by
    have hse := isSpectralExpander_secondAbsEigenvalue hram.isRegularOfDegree hram.connected
    simpa [G] using hse.adjEigenvalues_zero_eq
  have hrad : G.adjSpectralRadius = 2 := by
    rw [G.adjSpectralRadius_eq_adjEigenvalues_zero]; exact hlam0
  have hlam3 : G.adjEigenvalues 3 = -2 := by
    have h3 := SimpleGraph.adjEigenvalues_last_cycleGraph_four
    rw [show (SimpleGraph.cycleGraph 4).adjSpectralRadius = 2 from hrad] at h3
    exact h3
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 4)))) = {0, 1, 2, 3} := by decide
  have hsum : G.adjEigenvalues 0 + G.adjEigenvalues 1 + G.adjEigenvalues 2 +
      G.adjEigenvalues 3 = 0 := by
    have h0 := G.sum_adjEigenvalues_eq_zero; rw [huniv] at h0; simpa [add_assoc] using h0
  have hprod0 : G.adjEigenvalues 0 * G.adjEigenvalues 1 * G.adjEigenvalues 2 *
      G.adjEigenvalues 3 = 0 := by
    have hdet : (G.adjMatrix ℝ).det = 0 := by
      have hm := G.map_det_adjMatrix (Int.castRingHom ℝ)
      rw [(by decide : (G.adjMatrix ℤ).det = 0), map_zero] at hm; exact hm.symm
    rw [G.det_adjMatrix_real_eq_prod_adjEigenvalues, huniv] at hdet
    simpa [mul_assoc] using hdet
  rw [hlam0, hlam3] at hprod0
  have h12 : G.adjEigenvalues 1 * G.adjEigenvalues 2 = 0 := by nlinarith
  have hlam1 : G.adjEigenvalues 1 = 0 := by rcases mul_eq_zero.mp h12 with h1 | h2 <;> linarith
  have hlam2 : G.adjEigenvalues 2 = 0 := by linarith
  have hnonneg : (Finset.univ.filter fun i : Fin (Fintype.card (Fin 4)) ↦
      0 ≤ G.adjEigenvalues i).card = 3 := by
    rw [huniv]; simp [Finset.filter_insert, Finset.filter_singleton, hlam0, hlam1, hlam2, hlam3]
    norm_num
  have hnonpos : (Finset.univ.filter fun i : Fin (Fintype.card (Fin 4)) ↦
      G.adjEigenvalues i ≤ 0).card = 3 := by
    rw [huniv]; simp [Finset.filter_insert, Finset.filter_singleton, hlam0, hlam1, hlam2, hlam3]
    norm_num
  have hind : G.indepNum = 2 := by
    have hle2 : G.indepNum ≤ 2 := by
      obtain ⟨S, hmax⟩ := G.maximumIndepSet_exists
      rw [← G.maximumIndepSet_card_eq_indepNum S hmax]
      exact (by decide : ∀ T : Finset (Fin 4),
        (SimpleGraph.cycleGraph 4).IsIndepSet (T : Set (Fin 4)) → T.card ≤ 2) S hmax.isIndepSet
    have hi : G.IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro a ha b hb _ h
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rw [SimpleGraph.cycleGraph_adj] at h
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> revert h <;> decide
    have hge2 : 2 ≤ G.indepNum := by simpa using hi.card_le_indepNum
    omega
  have hinert : PaperLib.Matrix.inertia (G.adjMatrix ℝ) = (1, 1, 2) := by
    rw [inertia_eq_of_adjEigenvalues, huniv]
    simp [Finset.filter_insert, Finset.filter_singleton, hlam0, hlam1, hlam2, hlam3]
    norm_num
  exact ⟨hind, hnonneg, hnonpos, hinert⟩

/-- Non-vacuity witness for the finite-diameter Alon--Boppana bound on the `5`-regular `14`-vertex
bridge graph `SimpleGraph.fiveRegularBridgeGraph`: `4 ≤ G.dist (false, 4) (true, 4)`, `4 ≤ G.diam`,
and the `k = 1` Alon--Boppana lower bound `2 √4 - (2 √4 - 1) / 1 = 1 ≤ λ₁(G)` holds (sharpened by
`33 / 7 ≤ λ₁(G)`). -/
private theorem alon_boppana_fiveRegularBridgeGraph_witness :
    let G := SimpleGraph.fiveRegularBridgeGraph
    G.IsRegularOfDegree 5 ∧ G.Connected ∧
      4 ≤ G.dist (false, 4) (true, 4) ∧ 4 ≤ G.diam ∧
      (1 : ℝ) ≤ G.adjEigenvalues ⟨1, by decide⟩ := by
  intro G
  have hreg : G.IsRegularOfDegree 5 := SimpleGraph.isRegularOfDegree_fiveRegularBridgeGraph
  have hconn : G.Connected := SimpleGraph.connected_fiveRegularBridgeGraph
  have hdist : 4 ≤ G.dist (false, 4) (true, 4) := by
    by_contra hlt
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (false, 4) (true, 4)
    have hlen : p.length ≤ 3 := by omega
    cases p with
    | @cons _ w₁ _ h1 q1 =>
      cases q1 with
      | nil => exact absurd h1 (by decide)
      | @cons _ w₂ _ h2 q2 =>
        cases q2 with
        | nil => exact absurd ⟨w₁, h1, h2⟩ (by decide : ¬ ∃ x : Bool × Fin 7,
            G.Adj (false, 4) x ∧ G.Adj x (true, 4))
        | @cons _ w₃ _ h3 q3 =>
          cases q3 with
          | nil => exact absurd ⟨w₁, w₂, h1, h2, h3⟩ (by decide : ¬ ∃ x y : Bool × Fin 7,
              G.Adj (false, 4) x ∧ G.Adj x y ∧ G.Adj y (true, 4))
          | @cons _ _ _ _ _ => simp at hlen; omega
  have hdiam : 4 ≤ G.diam := hdist.trans (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hconn))
  have hab := alon_boppana_diameter_lowerBound (G := G) hconn hreg (by decide : 3 ≤ 5)
    (by decide : 1 ≤ 1) hdiam
  rw [show Real.sqrt (((5 : ℕ) : ℝ) - 1) = 2 by
    rw [show ((5 : ℕ) : ℝ) - 1 = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hab
  norm_num at hab
  exact ⟨hreg, hconn, hdist, hdiam, hab⟩

end Witnesses

end PaperLib.SimpleGraph.ExpanderToolkit
