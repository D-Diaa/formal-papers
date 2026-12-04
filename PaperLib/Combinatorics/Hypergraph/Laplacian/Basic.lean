/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Hypergraph.BergePath
public import PaperLib.Combinatorics.Hypergraph.Component
public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.Combinatorics.Hypergraph.TreeLike
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Combinatorial Hypergraph Laplacians: Matrix, Spectrum, Kernel, and Operations

This module develops Banerjee's normalized-weight combinatorial hypergraph Laplacian matrix
`Hypergraph.lapMatrix`, its real spectrum multiset `Hypergraph.lapSpectrum`, algebraic
multiplicity `Hypergraph.lapMultiplicity`, eigenspaces `Hypergraph.lapEigenspace`, and ascending
Laplacian eigenvalues `Hypergraph.ascLapEigenvalue` on finite hypergraphs `Hypergraph V`:

1. **Matrix action and SimpleGraph bridge**: vertex-level action formula summing `(f v - f u)` with
   pair weight `(|e| - 1)⁻¹` over hyperedges `e` of size `|e| ≥ 2`, exact identification of
   `G.toHypergraph.lapMatrix` with `G.lapMatrix ℝ`, symmetry, Hermiticity, and `L_H 1 = 0`.
2. **Quadratic form, positive semidefiniteness, and kernel nullity**: the nonnegative energy
   identity `f ⬝ᵥ (L_H *ᵥ f) = (1 / 2) ∑_{|e|≥2} (|e|-1)⁻¹ ∑_{u,v∈e} (f u - f v)^2`, positive
   semidefiniteness, `0 ≤ λ_i(H)` with `λ_0(H) = 0` on nonempty vertex types, exact
   characterization of `ker(L_H)` as functions constant on connected components when
   `V(H) = Set.univ` with `dim ker(L_H) = H.componentCount`, geometric-algebraic multiplicity
   equality, and `0 < λ_1(H)` on connected hypergraphs with `2 ≤ |V|`.
3. **Graph operations and isomorphism invariance**: spectrum invariance under `Hypergraph.Iso`,
   disjoint union `Hypergraph.disjSum` with block-diagonal Laplacian and additive spectrum
   multisets, and isolated-vertex adjunction adding `0` eigenvalues.

## Main declarations

- `Hypergraph.lapMatrix`, `Hypergraph.lapMatrix_mulVec_apply`, `Hypergraph.isSymm_lapMatrix`,
  `Hypergraph.isHermitian_lapMatrix`, `Hypergraph.lapMatrix_mulVec_one`,
  `SimpleGraph.lapMatrix_toHypergraph`.
- `Hypergraph.lapSpectrum`, `Hypergraph.lapMultiplicity`, `Hypergraph.lapEigenspace`,
  `Hypergraph.ascLapEigenvalue`, `Hypergraph.finrank_lapEigenspace_eq_lapMultiplicity`.
- `Hypergraph.dotProduct_lapMatrix_mulVec`, `Hypergraph.posSemidef_lapMatrix`,
  `Hypergraph.ascLapEigenvalue_nonneg`, `Hypergraph.ascLapEigenvalue_zero`,
  `Hypergraph.finrank_lapEigenspace_zero_eq_componentCount`,
  `Hypergraph.IsConnected.ascLapEigenvalue_one_pos`.
- `Hypergraph.Iso.lapSpectrum_eq`, `Hypergraph.disjSum`, `Hypergraph.lapMatrix_disjSum`,
  `Hypergraph.lapSpectrum_disjSum`, `Hypergraph.lapSpectrum_disjSum_trivialOn`,
  `Hypergraph.lapSpectrum_disjSum_trivialOn_unit`.
-/

@[expose] public section

open scoped Finset Matrix InnerProductSpace Polynomial

/-! ### Section 1: Hypergraph Laplacian Matrix and SimpleGraph Bridge -/

namespace Hypergraph

section LapMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Banerjee's normalized-weight combinatorial hypergraph Laplacian matrix `L_H` on a finite
vertex type `V`: the diagonal `(v, v)` entry counts hyperedges `e ∈ E(H)` containing `v` with
`2 ≤ #e`, and the off-diagonal `(v, u)` entry (`v ≠ u`) equals
`-∑ e ∈ E(H), v ∈ e ∧ u ∈ e ∧ 2 ≤ #e, (#e - 1)⁻¹`. -/
noncomputable def lapMatrix (H : Hypergraph V) : Matrix V V ℝ :=
  Matrix.of fun v u ↦
    if v = u then
      (((H.incEdgeFinset v).filter fun e ↦ 2 ≤ #e).card : ℝ)
    else
      -∑ e ∈ (H.incEdgeFinset v).filter fun e ↦ u ∈ e ∧ 2 ≤ #e,
        ((#e : ℝ) - 1)⁻¹

/-- Definitional unfolding of `Hypergraph.lapMatrix`. -/
lemma lapMatrix_def (H : Hypergraph V) :
    H.lapMatrix = Matrix.of fun v u ↦
      if v = u then
        (((H.incEdgeFinset v).filter fun e ↦ 2 ≤ #e).card : ℝ)
      else
        -∑ e ∈ (H.incEdgeFinset v).filter fun e ↦ u ∈ e ∧ 2 ≤ #e,
          ((#e : ℝ) - 1)⁻¹ := rfl

/-- Diagonal entry `(v, v)` of `H.lapMatrix`. -/
@[simp, grind =]
theorem lapMatrix_apply_self (H : Hypergraph V) (v : V) :
    H.lapMatrix v v = (((H.incEdgeFinset v).filter fun e ↦ 2 ≤ #e).card : ℝ) := by
  simp [lapMatrix_def]

/-- Off-diagonal entry `(v, u)` (`v ≠ u`) of `H.lapMatrix`. -/
@[simp, grind =]
theorem lapMatrix_apply_ne (H : Hypergraph V) {v u : V} (hvu : v ≠ u) :
    H.lapMatrix v u =
      -∑ e ∈ (H.incEdgeFinset v).filter fun e ↦ u ∈ e ∧ 2 ≤ #e,
        ((#e : ℝ) - 1)⁻¹ := by
  simp [lapMatrix_def, hvu]

/-- When every hyperedge of `H` has at least `2` vertices, the diagonal `(v, v)` entry of
`H.lapMatrix` equals the vertex degree `H.degree v`. -/
theorem lapMatrix_apply_self_of_two_le {H : Hypergraph V}
    (h2 : ∀ e ∈ E(H), 2 ≤ e.ncard) (v : V) :
    H.lapMatrix v v = (H.degree v : ℝ) := by
  rw [lapMatrix_apply_self, ← H.card_incEdgeFinset v]
  congr 2
  rw [Finset.filter_eq_self]
  intro e he
  rw [← Set.ncard_coe_finset e]
  exact h2 (e : Set V) (mem_incEdgeFinset.mp he).1

/-- The empty hypergraph `⊥` has zero Laplacian matrix. -/
@[simp]
theorem lapMatrix_bot : (⊥ : Hypergraph V).lapMatrix = 0 := by
  ext v u
  by_cases hvu : v = u
  · subst hvu; simp [incEdgeFinset_def, edgeFinset_def]
  · simp [hvu, incEdgeFinset_def, edgeFinset_def]

/-- Every edgeless hypergraph `trivialOn s` has zero Laplacian matrix. -/
@[simp]
theorem lapMatrix_trivialOn (s : Set V) : (trivialOn s).lapMatrix = 0 := by
  ext v u
  by_cases hvu : v = u
  · subst hvu; simp [incEdgeFinset_def, edgeFinset_def]
  · simp [hvu, incEdgeFinset_def, edgeFinset_def]

/-- Additivity of `Hypergraph.lapMatrix` over a hyperedge-set partition `E(H) = E(H₁) ∪ E(H₂)`
with `Disjoint E(H₁) E(H₂)`. -/
theorem lapMatrix_eq_add_of_disjoint_edgeSet {H H₁ H₂ : Hypergraph V}
    (hU : E(H) = E(H₁) ∪ E(H₂)) (hD : Disjoint E(H₁) E(H₂)) :
    H.lapMatrix = H₁.lapMatrix + H₂.lapMatrix := by
  have hinc_union : ∀ v : V, H.incEdgeFinset v = H₁.incEdgeFinset v ∪ H₂.incEdgeFinset v := by
    intro v; ext e; simp only [Finset.mem_union, mem_incEdgeFinset, hU, Set.mem_union]; tauto
  have hinc_disj : ∀ v : V, Disjoint (H₁.incEdgeFinset v) (H₂.incEdgeFinset v) := by
    intro v; rw [Finset.disjoint_left]
    intro e he₁ he₂
    exact Set.disjoint_left.mp hD (mem_incEdgeFinset.mp he₁).1 (mem_incEdgeFinset.mp he₂).1
  ext v u
  rw [Matrix.add_apply]
  by_cases hvu : v = u
  · subst hvu
    simp only [lapMatrix_apply_self, hinc_union v, Finset.filter_union]
    rw [Finset.card_union_of_disjoint
      ((hinc_disj v).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), Nat.cast_add]
  · simp only [lapMatrix_apply_ne _ hvu, hinc_union v, Finset.filter_union]
    rw [Finset.sum_union
      ((hinc_disj v).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), neg_add]

/-- The hypergraph Laplacian matrix `H.lapMatrix` is real symmetric. -/
theorem isSymm_lapMatrix (H : Hypergraph V) : H.lapMatrix.IsSymm := by
  ext u v
  rw [Matrix.transpose_apply]
  by_cases huv : u = v
  · subst huv; rfl
  · rw [lapMatrix_apply_ne _ huv, lapMatrix_apply_ne _ (Ne.symm huv)]
    congr 1
    refine Finset.sum_congr (by
      ext e
      simp only [Finset.mem_filter, mem_incEdgeFinset]
      tauto) fun _ _ ↦ rfl

/-- The hypergraph Laplacian matrix `H.lapMatrix` is real Hermitian. -/
theorem isHermitian_lapMatrix (H : Hypergraph V) : H.lapMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr H.isSymm_lapMatrix

/-- Vertex-level action formula for `H.lapMatrix`:
`(H.lapMatrix *ᵥ f) v = ∑ e ∈ H.edgeFinset.filter (fun e ↦ v ∈ e ∧ 2 ≤ #e),
  ((#e : ℝ) - 1)⁻¹ * ∑ u ∈ e, (f v - f u)`. -/
theorem lapMatrix_mulVec_apply (H : Hypergraph V) (f : V → ℝ) (v : V) :
    (H.lapMatrix *ᵥ f) v =
      ∑ e ∈ H.edgeFinset.filter (fun e ↦ v ∈ e ∧ 2 ≤ #e),
        ((#e : ℝ) - 1)⁻¹ * ∑ u ∈ e, (f v - f u) := by
  let Ev : Finset (Finset V) := (H.incEdgeFinset v).filter fun e ↦ 2 ≤ #e
  have hEv_eq : H.edgeFinset.filter (fun e ↦ v ∈ e ∧ 2 ≤ #e) = Ev := by
    ext e; simp [Ev, mem_incEdgeFinset, and_assoc]
  rw [hEv_eq]
  have hterm : ∀ e ∈ Ev,
      ((#e : ℝ) - 1)⁻¹ * ∑ u ∈ e, (f v - f u) =
        f v - ∑ u ∈ Finset.univ.erase v, (if u ∈ e then ((#e : ℝ) - 1)⁻¹ else 0) * f u := by
    intro e he
    have hve : v ∈ e := (mem_incEdgeFinset.mp (Finset.mem_filter.mp he).1).2
    have h2 : 2 ≤ #e := (Finset.mem_filter.mp he).2
    have hne0 : (#e : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (#e : ℝ) := by exact_mod_cast h2
      linarith
    have hcard_erase : (#(e.erase v) : ℝ) = (#e : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hve, Nat.cast_sub (by omega), Nat.cast_one]
    have hsub : ∑ u ∈ e, (f v - f u) =
        ((#e : ℝ) - 1) * f v - ∑ u ∈ e.erase v, f u := by
      rw [← Finset.add_sum_erase e (fun u ↦ f v - f u) hve, sub_self, zero_add,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_erase]
    have herase_eq : ∑ u ∈ e.erase v, ((#e : ℝ) - 1)⁻¹ * f u =
        ∑ u ∈ Finset.univ.erase v, (if u ∈ e then ((#e : ℝ) - 1)⁻¹ else 0) * f u := by
      have hite : ∀ u : V, (if u ∈ e then ((#e : ℝ) - 1)⁻¹ else 0) * f u =
          if u ∈ e then ((#e : ℝ) - 1)⁻¹ * f u else 0 := fun u ↦ by split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext u; simp [Finset.mem_erase, and_comm]) fun _ _ ↦ rfl
    rw [hsub, mul_sub, ← mul_assoc, inv_mul_cancel₀ hne0, one_mul, Finset.mul_sum, herase_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_comm]
  have hdiag : (Ev.card : ℝ) * f v = H.lapMatrix v v * f v := by
    rw [lapMatrix_apply_self]
  have hoff :
      (∑ u ∈ Finset.univ.erase v,
        ∑ e ∈ Ev, (if u ∈ e then ((#e : ℝ) - 1)⁻¹ else 0) * f u) =
      -∑ u ∈ Finset.univ.erase v, H.lapMatrix v u * f u := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hvu : v ≠ u := (Finset.mem_erase.mp hu).1.symm
    simp_rw [← Finset.sum_mul, lapMatrix_apply_ne _ hvu, neg_mul, neg_neg]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext e; simp only [Ev, Finset.mem_filter, mem_incEdgeFinset]; tauto) fun _ _ ↦ rfl
  rw [hdiag, hoff, sub_neg_eq_add, Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase Finset.univ (fun u ↦ H.lapMatrix v u * f u) (Finset.mem_univ v)]

/-- The all-ones vector lies in the kernel of `H.lapMatrix`: `H.lapMatrix *ᵥ 1 = 0`. -/
@[simp]
theorem lapMatrix_mulVec_one (H : Hypergraph V) : H.lapMatrix *ᵥ (1 : V → ℝ) = 0 := by
  ext v
  rw [lapMatrix_mulVec_apply]
  exact Finset.sum_eq_zero fun e _ ↦ by simp

/-- Every vector in the range of `H.lapMatrix` has sum zero:
`∑ v : V, (H.lapMatrix *ᵥ f) v = 0`. -/
@[simp]
theorem sum_lapMatrix_mulVec (H : Hypergraph V) (f : V → ℝ) :
    ∑ v : V, (H.lapMatrix *ᵥ f) v = 0 := by
  have h1 : (1 : V → ℝ) ⬝ᵥ (H.lapMatrix *ᵥ f) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, H.isSymm_lapMatrix.eq,
      H.lapMatrix_mulVec_one, zero_dotProduct]
  simpa [dotProduct] using h1

end LapMatrix

end Hypergraph

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Viewing a finite simple graph `G` as a `2`-uniform hypergraph `G.toHypergraph`, Banerjee's
hypergraph Laplacian `G.toHypergraph.lapMatrix` coincides with the standard combinatorial graph
Laplacian `G.lapMatrix ℝ`. -/
theorem lapMatrix_toHypergraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toHypergraph.lapMatrix = G.lapMatrix ℝ := by
  ext v u
  by_cases hvu : v = u
  · subst hvu
    rw [Hypergraph.lapMatrix_apply_self_of_two_le (fun e he ↦ by
      rw [G.toHypergraph_isUniform.ncard_eq he]), lapMatrix, Matrix.sub_apply,
      degMatrix, Matrix.diagonal_apply_eq, adjMatrix_apply]
    simp only [G.loopless.irrefl v, ↓reduceIte, sub_zero]
    congr 1
    rw [← G.toHypergraph.card_incEdgeFinset v, ← G.card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun w _ ↦ ({v, w} : Finset V)) (fun w hw ↦ ?_)
      (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun e he ↦ ?_)).symm
    · have hvw : G.Adj v w := (mem_neighborFinset G v w).mp hw
      exact Hypergraph.mem_incEdgeFinset.mpr
        ⟨by simpa using pair_mem_toHypergraph_edgeSet_iff.mpr hvw, by simp⟩
    · have hvw₁ : G.Adj v w₁ := (mem_neighborFinset G v w₁).mp hw₁
      have hvw₂ : G.Adj v w₂ := (mem_neighborFinset G v w₂).mp hw₂
      have hw₁_mem : w₁ ∈ ({v, w₂} : Finset V) := heq ▸ (by simp : w₁ ∈ ({v, w₁} : Finset V))
      rcases Finset.mem_insert.mp hw₁_mem with rfl | hw₁2
      · exact absurd rfl hvw₁.ne
      · exact Finset.mem_singleton.mp hw₁2
    · obtain ⟨heE, hv⟩ := Hypergraph.mem_incEdgeFinset.mp he
      rw [toHypergraph_edgeSet, Set.mem_ofPred_eq] at heE
      rcases heE with ⟨a, b, hab, heq⟩
      have hve : v ∈ (e : Set V) := hv
      rw [heq] at hve
      rcases hve with rfl | rfl
      · exact ⟨b, (mem_neighborFinset G v b).mpr hab,
          Finset.coe_injective (by simpa using heq.symm)⟩
      · exact ⟨a, (mem_neighborFinset G v a).mpr hab.symm,
          Finset.coe_injective (by simpa [Set.pair_comm] using heq.symm)⟩
  · rw [Hypergraph.lapMatrix_apply_ne _ hvu, lapMatrix, Matrix.sub_apply, degMatrix,
      Matrix.diagonal_apply_ne _ hvu, zero_sub, adjMatrix_apply]
    have hfilt :
        ((G.toHypergraph.incEdgeFinset v).filter fun e ↦ u ∈ e ∧ 2 ≤ #e) =
          if G.Adj v u then {{v, u}} else ∅ := by
      ext e
      simp only [Finset.mem_filter, Hypergraph.mem_incEdgeFinset]
      by_cases hadj : G.Adj v u
      · simp only [hadj, ↓reduceIte, Finset.mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨heE, hv⟩, hu, _⟩
          have h2 : #e = 2 := G.toHypergraph_isUniform.card_eq_of_mem_edgeFinset
            (Hypergraph.mem_edgeFinset.mpr heE)
          exact (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hu⟩)
            (by rw [h2, Finset.card_pair hvu])).symm
        · rintro rfl
          refine ⟨⟨by simpa using pair_mem_toHypergraph_edgeSet_iff.mpr hadj, by simp⟩, by simp, ?_⟩
          rw [Finset.card_pair hvu]
      · simp only [hadj, ↓reduceIte, Finset.notMem_empty, iff_false]
        rintro ⟨⟨heE, hv⟩, hu, _⟩
        have h2 : #e = 2 := G.toHypergraph_isUniform.card_eq_of_mem_edgeFinset
          (Hypergraph.mem_edgeFinset.mpr heE)
        have heq : e = {v, u} := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hu⟩)
          (by rw [h2, Finset.card_pair hvu])).symm
        rw [heq, Finset.coe_pair, pair_mem_toHypergraph_edgeSet_iff] at heE
        exact hadj heE
    rw [hfilt]
    split_ifs with hadj
    · rw [Finset.sum_singleton, Finset.card_pair hvu]
      norm_num
    · simp

/-- Viewing a finite simple graph `G` as `TauCeti.UniformHypergraph 2 V` and bridging to
`Hypergraph V` recovers `G.lapMatrix ℝ`. -/
theorem lapMatrix_toUniformHypergraph_toHypergraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toUniformHypergraph.toHypergraph.lapMatrix = G.lapMatrix ℝ := by
  rw [G.toUniformHypergraph_toHypergraph, G.lapMatrix_toHypergraph]

end SimpleGraph

/-! ### Section 2: Laplacian Spectrum, Multiplicity, Eigenspace, and Ascending Eigenvalues -/

namespace Hypergraph

section SpectrumDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real Laplacian spectrum multiset of a finite hypergraph `H`, defined as the multiset of
real roots of the characteristic polynomial `(H.lapMatrix).charpoly`. -/
noncomputable def lapSpectrum (H : Hypergraph V) : Multiset ℝ :=
  H.lapMatrix.charpoly.roots

/-- Definitional unfolding of `Hypergraph.lapSpectrum`. -/
lemma lapSpectrum_def (H : Hypergraph V) : H.lapSpectrum = H.lapMatrix.charpoly.roots := rfl

/-- The algebraic multiplicity of `μ : ℝ` as an eigenvalue of `H.lapMatrix`. -/
noncomputable def lapMultiplicity (H : Hypergraph V) (μ : ℝ) : ℕ :=
  H.lapSpectrum.count μ

/-- Definitional unfolding of `Hypergraph.lapMultiplicity`. -/
lemma lapMultiplicity_def (H : Hypergraph V) (μ : ℝ) :
    H.lapMultiplicity μ = H.lapSpectrum.count μ := rfl

/-- Counting `μ` in `H.lapSpectrum` recovers `H.lapMultiplicity μ`. -/
@[simp, grind =]
theorem count_lapSpectrum_eq_lapMultiplicity (H : Hypergraph V) (μ : ℝ) :
    H.lapSpectrum.count μ = H.lapMultiplicity μ := rfl

/-- A real number `μ` lies in `H.lapSpectrum` if and only if it is a root of
`H.lapMatrix.charpoly`. -/
theorem mem_lapSpectrum_iff_eval_charpoly_eq_zero (H : Hypergraph V) (μ : ℝ) :
    μ ∈ H.lapSpectrum ↔ H.lapMatrix.charpoly.eval μ = 0 := by
  rw [lapSpectrum_def, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    Polynomial.IsRoot.def]

/-- `μ` belongs to `H.lapSpectrum` if and only if `0 < H.lapMultiplicity μ`. -/
theorem mem_lapSpectrum_iff_pos_lapMultiplicity (H : Hypergraph V) (μ : ℝ) :
    μ ∈ H.lapSpectrum ↔ 0 < H.lapMultiplicity μ := by
  rw [lapMultiplicity_def, Multiset.count_pos]

/-- The real `μ`-eigenspace `ker (L_H - μ I)` of `H.lapMatrix` inside `V → ℝ`. -/
noncomputable def lapEigenspace (H : Hypergraph V) (μ : ℝ) : Submodule ℝ (V → ℝ) :=
  LinearMap.ker (H.lapMatrix.toLin' - μ • LinearMap.id)

/-- Definitional unfolding of `Hypergraph.lapEigenspace`. -/
lemma lapEigenspace_def (H : Hypergraph V) (μ : ℝ) :
    H.lapEigenspace μ = LinearMap.ker (H.lapMatrix.toLin' - μ • LinearMap.id) := rfl

/-- A vector `f : V → ℝ` lies in `H.lapEigenspace μ` iff `H.lapMatrix *ᵥ f = μ • f`. -/
@[simp, grind =]
theorem mem_lapEigenspace_iff (H : Hypergraph V) (μ : ℝ) (f : V → ℝ) :
    f ∈ H.lapEigenspace μ ↔ H.lapMatrix *ᵥ f = μ • f := by
  simp [lapEigenspace_def, LinearMap.mem_ker, sub_eq_zero]

/-- The ascending eigenvalues `λ_0(H) ≤ λ_1(H) ≤ ⋯ ≤ λ_{n-1}(H)` of `H.lapMatrix`, obtained by
reversing the decreasing Hermitian eigenvalue enumeration `eigenvalues₀`. -/
noncomputable def ascLapEigenvalue (H : Hypergraph V) (i : Fin (Fintype.card V)) : ℝ :=
  H.isHermitian_lapMatrix.eigenvalues₀ i.rev

/-- Definitional unfolding of `Hypergraph.ascLapEigenvalue`. -/
lemma ascLapEigenvalue_def (H : Hypergraph V) :
    H.ascLapEigenvalue = fun i ↦ H.isHermitian_lapMatrix.eigenvalues₀ i.rev := rfl

/-- Pointwise evaluation of `Hypergraph.ascLapEigenvalue`. -/
@[simp, grind =]
lemma ascLapEigenvalue_apply (H : Hypergraph V) (i : Fin (Fintype.card V)) :
    H.ascLapEigenvalue i = H.isHermitian_lapMatrix.eigenvalues₀ i.rev := rfl

/-- The ascending Laplacian eigenvalues `Hypergraph.ascLapEigenvalue` are monotone. -/
theorem ascLapEigenvalue_mono (H : Hypergraph V) : Monotone H.ascLapEigenvalue := by
  intro i j hij
  rw [ascLapEigenvalue_apply, ascLapEigenvalue_apply]
  exact H.isHermitian_lapMatrix.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- `H.lapSpectrum` coincides with the multiset of ascending eigenvalues `H.ascLapEigenvalue`. -/
theorem lapSpectrum_eq_map_ascLapEigenvalue (H : Hypergraph V) :
    H.lapSpectrum = Multiset.map H.ascLapEigenvalue Finset.univ.val := by
  rw [lapSpectrum_def, H.isHermitian_lapMatrix.roots_charpoly_eq_eigenvalues₀]
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp, ascLapEigenvalue_def]
  have hbi := Finset.map_univ_equiv (Fin.revPerm (n := Fintype.card V))
  conv_lhs => rw [(congrArg Finset.val hbi).symm, Finset.map_val, Multiset.map_map]
  rfl

/-- The total cardinality (with multiplicity) of `H.lapSpectrum` equals `Fintype.card V`. -/
@[simp, grind =]
theorem card_lapSpectrum (H : Hypergraph V) : H.lapSpectrum.card = Fintype.card V := by
  rw [lapSpectrum_eq_map_ascLapEigenvalue, Multiset.card_map]; simp

/-- Factorization of the real Laplacian characteristic polynomial into ascending eigenvalue linear
factors. -/
theorem charpoly_lapMatrix_eq_prod (H : Hypergraph V) :
    H.lapMatrix.charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (H.ascLapEigenvalue i)) := by
  rw [H.isHermitian_lapMatrix.charpoly_eq]
  let e : Fin (Fintype.card V) ≃ V :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
  refine (Fintype.prod_equiv e _ _ fun i ↦ ?_).symm
  simp [e, Matrix.IsHermitian.eigenvalues, ascLapEigenvalue_apply]

/-- `H.lapMultiplicity μ` equals the number of indices `i` with `H.ascLapEigenvalue i = μ`. -/
theorem lapMultiplicity_eq_card_filter_ascLapEigenvalue (H : Hypergraph V) (μ : ℝ) :
    H.lapMultiplicity μ = (Finset.univ.filter fun i ↦ H.ascLapEigenvalue i = μ).card := by
  rw [lapMultiplicity_def, lapSpectrum_eq_map_ascLapEigenvalue, Multiset.count_map]
  have hlen :
      (Multiset.filter (fun i ↦ μ = H.ascLapEigenvalue i) Finset.univ.val).card =
        (Multiset.filter (fun i ↦ H.ascLapEigenvalue i = μ) Finset.univ.val).card :=
    congrArg Multiset.card (Multiset.filter_congr (fun _ _ ↦ eq_comm))
  rw [Finset.card_def, Finset.filter_val]
  exact hlen

private noncomputable def lapEigenspaceEquivEuclideanEigenspace (H : Hypergraph V) (μ : ℝ) :
    H.lapEigenspace μ ≃ₗ[ℝ]
      Module.End.eigenspace (Matrix.toEuclideanLin H.lapMatrix) μ where
  toFun u := ⟨WithLp.toLp 2 u.1, by
    rw [Module.End.mem_eigenspace_iff]
    have hu := (H.mem_lapEigenspace_iff μ u.1).mp u.2
    exact WithLp.ofLp_injective 2 (by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hu)⟩
  invFun w := ⟨w.1.ofLp, by
    rw [mem_lapEigenspace_iff]
    have hw := congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp w.2)
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hw⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Because `H.lapMatrix` is real symmetric, the geometric multiplicity
`Module.finrank ℝ (H.lapEigenspace μ)` equals the algebraic multiplicity `H.lapMultiplicity μ`. -/
theorem finrank_lapEigenspace_eq_lapMultiplicity (H : Hypergraph V) (μ : ℝ) :
    Module.finrank ℝ (H.lapEigenspace μ) = H.lapMultiplicity μ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr H.isHermitian_lapMatrix
  have hcard := hT.card_filter_eigenvalues_eq (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) μ
  rw [(lapEigenspaceEquivEuclideanEigenspace H μ).finrank_eq, ← hcard,
    lapMultiplicity_eq_card_filter_ascLapEigenvalue]
  refine (Finset.card_bij (fun (i : Fin (Fintype.card V)) _ ↦ i.rev)
    (fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [ascLapEigenvalue_apply, Matrix.IsHermitian.eigenvalues₀] using hi.2)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun j hj ↦ by
      rw [Finset.mem_filter] at hj
      refine ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      simpa [ascLapEigenvalue_apply, Matrix.IsHermitian.eigenvalues₀] using hj.2)).symm

/-- A real number `μ` lies in `H.lapSpectrum` iff `H.lapMatrix` has a nonzero real eigenvector
for `μ`. -/
theorem mem_lapSpectrum_iff_exists_eigenvector (H : Hypergraph V) (μ : ℝ) :
    μ ∈ H.lapSpectrum ↔ ∃ f : V → ℝ, f ≠ 0 ∧ f ∈ H.lapEigenspace μ := by
  rw [mem_lapSpectrum_iff_pos_lapMultiplicity, ← finrank_lapEigenspace_eq_lapMultiplicity,
    Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
  exact ⟨fun ⟨f, hf, hne⟩ ↦ ⟨f, hne, hf⟩, fun ⟨f, hne, hf⟩ ↦ ⟨f, hf, hne⟩⟩

end SpectrumDefs

end Hypergraph

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a finite simple graph `G`, `G.toHypergraph.lapSpectrum` coincides with the roots of
`(G.lapMatrix ℝ).charpoly`. -/
theorem toHypergraph_lapSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toHypergraph.lapSpectrum = (G.lapMatrix ℝ).charpoly.roots := by
  rw [Hypergraph.lapSpectrum_def, G.lapMatrix_toHypergraph]

/-- For a finite simple graph `G`, the ascending Laplacian eigenvalues of `G.toHypergraph` agree
with `G.ascLapEigenvalue`. -/
theorem toHypergraph_ascLapEigenvalue (G : SimpleGraph V) (i : Fin (Fintype.card V)) :
    G.toHypergraph.ascLapEigenvalue i = G.ascLapEigenvalue i := by
  classical
  rw [Hypergraph.ascLapEigenvalue_apply, SimpleGraph.ascLapEigenvalue_def]
  change G.toHypergraph.isHermitian_lapMatrix.eigenvalues₀ i.rev =
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i.rev
  have hchar : G.toHypergraph.lapMatrix.charpoly = (G.lapMatrix ℝ).charpoly := by
    rw [G.lapMatrix_toHypergraph]
  have hlist : List.ofFn G.toHypergraph.isHermitian_lapMatrix.eigenvalues₀ =
      List.ofFn (G.isHermitian_lapMatrix ℝ).eigenvalues₀ := by
    rw [← G.toHypergraph.isHermitian_lapMatrix.sort_roots_charpoly_eq_eigenvalues₀,
      ← (G.isHermitian_lapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀, hchar]
  exact congrFun (List.ofFn_inj.mp hlist) i.rev

end SimpleGraph

/-! ### Section 3: Quadratic Form, Positive Semidefiniteness, Kernel Nullity, and Connectivity -/

namespace Hypergraph

section PsdAndKernel

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma sum_sq_pair_eq_two_mul_sum_mul_sub (e : Finset V) (f : V → ℝ) :
    ∑ u ∈ e, ∑ v ∈ e, (f u - f v) ^ 2 =
      2 * ∑ v ∈ e, f v * ∑ u ∈ e, (f v - f u) := by
  have h1 : ∀ u v : V, (f u - f v) ^ 2 = f u ^ 2 + f v ^ 2 - 2 * (f u * f v) := fun _ _ ↦ by ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hrhs : ∑ x ∈ e, f x * ((#e : ℝ) * f x - ∑ i ∈ e, f i) =
      (#e : ℝ) * ∑ x ∈ e, f x ^ 2 - (∑ x ∈ e, f x) * (∑ i ∈ e, f i) := by
    have hpt : ∀ x ∈ e, f x * ((#e : ℝ) * f x - ∑ i ∈ e, f i) =
        (#e : ℝ) * f x ^ 2 - f x * ∑ i ∈ e, f i := fun x _ ↦ by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Finset.sum_mul, hrhs]
  ring

/-- Quadratic form identity for Banerjee's hypergraph Laplacian:
`f ⬝ᵥ (H.lapMatrix *ᵥ f) =
  (1 / 2) * ∑ e ∈ H.edgeFinset.filter (fun e ↦ 2 ≤ #e), (#e - 1)⁻¹ * ∑ u ∈ e, ∑ v ∈ e,
    (f u - f v)^2`. -/
theorem dotProduct_lapMatrix_mulVec (H : Hypergraph V) (f : V → ℝ) :
    f ⬝ᵥ (H.lapMatrix *ᵥ f) =
      (1 / 2 : ℝ) *
        ∑ e ∈ H.edgeFinset.filter (fun e ↦ 2 ≤ #e),
          ((#e : ℝ) - 1)⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (f u - f v) ^ 2 := by
  let E2 : Finset (Finset V) := H.edgeFinset.filter fun e ↦ 2 ≤ #e
  calc f ⬝ᵥ (H.lapMatrix *ᵥ f)
      = ∑ v : V, f v *
          ∑ e ∈ E2.filter (v ∈ ·), ((#e : ℝ) - 1)⁻¹ * ∑ u ∈ e, (f v - f u) := by
          simp only [dotProduct, lapMatrix_mulVec_apply]
          refine Finset.sum_congr rfl fun v _ ↦ congrArg (f v * ·) ?_
          exact Finset.sum_congr (by ext e; simp [E2]; tauto) fun _ _ ↦ rfl
    _ = ∑ v : V, ∑ e ∈ E2,
          (if v ∈ e then f v * (((#e : ℝ) - 1)⁻¹ * ∑ u ∈ e, (f v - f u)) else 0) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
    _ = ∑ e ∈ E2, ∑ v ∈ e, f v * (((#e : ℝ) - 1)⁻¹ * ∑ u ∈ e, (f v - f u)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
    _ = ∑ e ∈ E2, ((#e : ℝ) - 1)⁻¹ * ∑ v ∈ e, f v * ∑ u ∈ e, (f v - f u) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by ring
    _ = (1 / 2 : ℝ) * ∑ e ∈ E2, ((#e : ℝ) - 1)⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (f u - f v) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [sum_sq_pair_eq_two_mul_sum_mul_sub]
          ring

/-- Nonnegativity of the Rayleigh quadratic form `f ⬝ᵥ (H.lapMatrix *ᵥ f)` for all `f : V → ℝ`. -/
theorem dotProduct_lapMatrix_mulVec_nonneg (H : Hypergraph V) (f : V → ℝ) :
    0 ≤ f ⬝ᵥ (H.lapMatrix *ᵥ f) := by
  rw [dotProduct_lapMatrix_mulVec]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun e he ↦ ?_)
  have h2 : (2 : ℝ) ≤ (#e : ℝ) := by exact_mod_cast (Finset.mem_filter.mp he).2
  have hden : 0 < (#e : ℝ) - 1 := by linarith
  exact mul_nonneg (inv_nonneg.mpr hden.le)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Banerjee's hypergraph Laplacian `H.lapMatrix` is positive semidefinite. -/
theorem posSemidef_lapMatrix (H : Hypergraph V) : H.lapMatrix.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg H.isHermitian_lapMatrix fun f ↦ by
    simpa [star_trivial] using H.dotProduct_lapMatrix_mulVec_nonneg f

/-- Every ascending Laplacian eigenvalue of a finite hypergraph is nonnegative. -/
theorem ascLapEigenvalue_nonneg (H : Hypergraph V) (i : Fin (Fintype.card V)) :
    0 ≤ H.ascLapEigenvalue i := by
  rw [ascLapEigenvalue_apply]
  let j := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i.rev
  have heq :
      H.isHermitian_lapMatrix.eigenvalues₀ i.rev = H.isHermitian_lapMatrix.eigenvalues j := by
    simp [Matrix.IsHermitian.eigenvalues, j]
  rw [heq, H.isHermitian_lapMatrix.eigenvalues_eq]
  simpa only [RCLike.re_to_real, star_trivial] using
    H.posSemidef_lapMatrix.dotProduct_mulVec_nonneg ⇑(H.isHermitian_lapMatrix.eigenvectorBasis j)

/-- Every real number in `H.lapSpectrum` is nonnegative. -/
theorem nonneg_of_mem_lapSpectrum {H : Hypergraph V} {μ : ℝ} (hμ : μ ∈ H.lapSpectrum) :
    0 ≤ μ := by
  rw [lapSpectrum_eq_map_ascLapEigenvalue, Multiset.mem_map] at hμ
  rcases hμ with ⟨i, _, rfl⟩
  exact H.ascLapEigenvalue_nonneg i

/-- On any nonempty finite vertex type, `0` lies in `H.lapSpectrum`. -/
theorem zero_mem_lapSpectrum [Nonempty V] (H : Hypergraph V) : (0 : ℝ) ∈ H.lapSpectrum := by
  rw [mem_lapSpectrum_iff_exists_eigenvector]
  refine ⟨1, fun h0 ↦ ?_, (H.mem_lapEigenspace_iff 0 1).mpr (by simp)⟩
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  exact one_ne_zero (congrFun h0 v₀)

/-- On any nonempty finite vertex type, the smallest ascending Laplacian eigenvalue `λ_0(H)` is
`0`. -/
theorem ascLapEigenvalue_zero [Nonempty V] (H : Hypergraph V) :
    H.ascLapEigenvalue ⟨0, Fintype.card_pos⟩ = 0 := by
  have hge := H.ascLapEigenvalue_nonneg ⟨0, Fintype.card_pos⟩
  have h0 := H.zero_mem_lapSpectrum
  rw [lapSpectrum_eq_map_ascLapEigenvalue, Multiset.mem_map] at h0
  rcases h0 with ⟨i, _, hi⟩
  have hle : H.ascLapEigenvalue ⟨0, Fintype.card_pos⟩ ≤ H.ascLapEigenvalue i :=
    H.ascLapEigenvalue_mono (Nat.zero_le _)
  linarith

/-- Kernel characterization in terms of hyperedges: `H.lapMatrix *ᵥ f = 0` iff `f` is constant on
every hyperedge `e ∈ E(H)`. -/
theorem lapMatrix_mulVec_eq_zero_iff_forall_mem_edge (H : Hypergraph V) (f : V → ℝ) :
    H.lapMatrix *ᵥ f = 0 ↔ ∀ e ∈ E(H), ∀ u ∈ e, ∀ v ∈ e, f u = f v := by
  constructor
  · intro hf e he u hu v hv
    have hdot : f ⬝ᵥ (H.lapMatrix *ᵥ f) = 0 := by rw [hf, dotProduct_zero]
    rw [dotProduct_lapMatrix_mulVec] at hdot
    have hsum0 :
        ∑ e ∈ H.edgeFinset.filter (fun e ↦ 2 ≤ #e),
          ((#e : ℝ) - 1)⁻¹ * ∑ x ∈ e, ∑ y ∈ e, (f x - f y) ^ 2 = 0 := by linarith
    by_cases huv : u = v
    · rw [huv]
    · let ef : Finset V := (Set.toFinite e).toFinset
      have hef_mem : ef ∈ H.edgeFinset := by
        rw [mem_edgeFinset]; simpa [ef] using he
      have hu_ef : u ∈ ef := (Set.Finite.mem_toFinset _).mpr hu
      have hv_ef : v ∈ ef := (Set.Finite.mem_toFinset _).mpr hv
      have hef2 : 2 ≤ #ef := by
        have hsub : ({u, v} : Finset V) ⊆ ef :=
          Finset.insert_subset_iff.mpr ⟨hu_ef, Finset.singleton_subset_iff.mpr hv_ef⟩
        simpa [Finset.card_pair huv] using Finset.card_le_card hsub
      have hef_filt : ef ∈ H.edgeFinset.filter (fun e ↦ 2 ≤ #e) :=
        Finset.mem_filter.mpr ⟨hef_mem, hef2⟩
      have hterm_nonneg : ∀ s ∈ H.edgeFinset.filter (fun e ↦ 2 ≤ #e),
          0 ≤ ((#s : ℝ) - 1)⁻¹ * ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 := fun s hs ↦ by
        have hs2 : (2 : ℝ) ≤ (#s : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hs).2
        have hden : 0 < (#s : ℝ) - 1 := by linarith
        exact mul_nonneg (inv_nonneg.mpr hden.le)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hef_zero :=
        (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum0 ef hef_filt
      have hden_pos : (0 : ℝ) < ((#ef : ℝ) - 1)⁻¹ := by
        have h2 : (2 : ℝ) ≤ (#ef : ℝ) := by exact_mod_cast hef2
        have hsub : 0 < (#ef : ℝ) - 1 := by linarith
        exact inv_pos.mpr hsub
      have hsum_x : ∑ x ∈ ef, ∑ y ∈ ef, (f x - f y) ^ 2 = 0 :=
        (mul_eq_zero.mp hef_zero).resolve_left hden_pos.ne'
      have hx0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum_x u hu_ef
      have hy0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hx0 v hv_ef
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hy0)
  · intro hconst
    ext v
    rw [lapMatrix_mulVec_apply]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have heE : (e : Set V) ∈ E(H) := (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
    have hv : v ∈ e := (Finset.mem_filter.mp he).2.1
    have hsum : ∑ u ∈ e, (f v - f u) = 0 := Finset.sum_eq_zero fun u hu ↦ by
      rw [hconst (e : Set V) heE v hv u hu, sub_self]
    rw [hsum, mul_zero]

/-- Kernel characterization in terms of vertex reachability: `H.lapMatrix *ᵥ f = 0` iff `f` takes
equal values on every pair of reachable vertices in `H`. -/
theorem lapMatrix_mulVec_eq_zero_iff_forall_vertReachable (H : Hypergraph V) (f : V → ℝ) :
    H.lapMatrix *ᵥ f = 0 ↔ ∀ u v : V, H.VertReachable u v → f u = f v := by
  rw [lapMatrix_mulVec_eq_zero_iff_forall_mem_edge]
  constructor
  · intro hconst u v ⟨_, _, hrel⟩
    have hfun : ∀ {x y : V}, Relation.ReflTransGen H.Adj x y → f x = f y := by
      intro x y h
      induction h with
      | refl => rfl
      | tail _ hadj ih =>
        obtain ⟨e, he, ha, hb⟩ := hadj
        exact ih.trans (hconst e he _ ha _ hb)
    exact hfun hrel
  · intro hreach e he u hu v hv
    exact hreach u v (VertReachable.of_mem_edgeSet he hu hv)

/-- When `V(H) = Set.univ`, `H.lapMatrix *ᵥ f = 0` iff `f` is constant on each connected component
of `H`. -/
theorem lapMatrix_mulVec_eq_zero_iff_const_on_components {H : Hypergraph V}
    (hV : V(H) = Set.univ) (f : V → ℝ) :
    H.lapMatrix *ᵥ f = 0 ↔ ∀ C ∈ H.components, ∀ u ∈ C, ∀ v ∈ C, f u = f v := by
  rw [lapMatrix_mulVec_eq_zero_iff_forall_vertReachable]
  constructor
  · rintro hreach _ ⟨w, -, rfl⟩ u hu v hv
    exact hreach u v ((mem_componentOf_iff.mp hu).symm.trans (mem_componentOf_iff.mp hv))
  · intro hcomp u v huv
    have huV : u ∈ V(H) := hV ▸ Set.mem_univ u
    exact hcomp (H.componentOf u) (H.componentOf_mem_components huV) u
      (H.mem_componentOf_self huV) v (mem_componentOf_iff.mpr huv)

/-- When `V(H) = Set.univ`, the dimension of `H.lapEigenspace 0` (`ker L_H`) equals the number of
connected components `H.componentCount`. -/
theorem finrank_lapEigenspace_zero_eq_componentCount {H : Hypergraph V}
    (hV : V(H) = Set.univ) :
    Module.finrank ℝ (H.lapEigenspace 0) = H.componentCount := by
  classical
  let _ : Fintype H.components := (H.finite_components (Set.toFinite V(H))).fintype
  let bFun : H.components → H.lapEigenspace 0 := fun C ↦
    ⟨fun v ↦ if v ∈ C.1 then 1 else 0, by
      rw [mem_lapEigenspace_iff, zero_smul, lapMatrix_mulVec_eq_zero_iff_forall_mem_edge]
      intro e he u hu v hv
      obtain ⟨w, hw, hCeq⟩ := C.2
      have hreach : H.VertReachable u v := VertReachable.of_mem_edgeSet he hu hv
      have hiff : u ∈ C.1 ↔ v ∈ C.1 := by
        rw [← hCeq, mem_componentOf_iff, mem_componentOf_iff]
        exact ⟨fun h ↦ h.trans hreach, fun h ↦ h.trans hreach.symm⟩
      simp [hiff]⟩
  have hb_li : LinearIndependent ℝ bFun := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum C
    obtain ⟨u, hu⟩ := H.nonempty_of_mem_components C.2
    have hval := congrFun (congrArg Subtype.val hsum) u
    have hsum_eval : (∑ D : H.components, g D * (bFun D : V → ℝ) u) = 0 := by
      simpa [bFun] using hval
    have hsingle : ∀ D : H.components, D ≠ C → g D * (bFun D : V → ℝ) u = 0 := fun D hDC ↦ by
      have hdisj : Disjoint D.1 C.1 :=
        H.pairwiseDisjoint_components D.2 C.2 (Subtype.coe_ne_coe.mpr hDC)
      have huD : u ∉ D.1 := Set.disjoint_right.mp hdisj hu
      simp [bFun, huD]
    rw [Finset.sum_eq_single C (fun D _ hDC ↦ hsingle D hDC) (fun h ↦ absurd (Finset.mem_univ C) h)]
      at hsum_eval
    simpa [bFun, hu] using hsum_eval
  have hb_span : Submodule.span ℝ (Set.range bFun) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    let rep : H.components → V := fun C ↦ (H.nonempty_of_mem_components C.2).some
    have hrep : ∀ C : H.components, rep C ∈ C.1 := fun C ↦
      (H.nonempty_of_mem_components C.2).some_mem
    have hf_reach : ∀ u v : V, H.VertReachable u v → f.1 u = f.1 v :=
      (H.lapMatrix_mulVec_eq_zero_iff_forall_vertReachable f.1).mp
        (by simpa using (H.mem_lapEigenspace_iff 0 f.1).mp f.2)
    have hfeq : f = ∑ C : H.components, f.1 (rep C) • bFun C := by
      ext v
      have hvV : v ∈ V(H) := hV ▸ Set.mem_univ v
      let C₀ : H.components := ⟨H.componentOf v, H.componentOf_mem_components hvV⟩
      have hmem_iff : ∀ C : H.components, v ∈ C.1 ↔ C = C₀ := fun C ↦
        ⟨fun hvC ↦ Subtype.ext (H.componentOf_eq_of_mem_components C.2 hvC).symm,
         fun hC ↦ hC ▸ H.mem_componentOf_self hvV⟩
      have hsum_val : (∑ C : H.components, f.1 (rep C) • (bFun C : V → ℝ) v) = f.1 (rep C₀) := by
        rw [Finset.sum_eq_single C₀
          (fun C _ hne ↦ by simp [bFun, (hmem_iff C).not.mpr hne])
          (fun h ↦ absurd (Finset.mem_univ C₀) h)]
        simp [bFun, (hmem_iff C₀).mpr rfl]
      have hreach_v : f.1 v = f.1 (rep C₀) :=
        hf_reach v (rep C₀) (mem_componentOf_iff.mp (hrep C₀))
      calc (f : V → ℝ) v = f.1 (rep C₀) := hreach_v
        _ = ∑ C : H.components, f.1 (rep C) • (bFun C : V → ℝ) v := hsum_val.symm
        _ = ((∑ C : H.components, f.1 (rep C) • bFun C : H.lapEigenspace 0) : V → ℝ) v := by
              simp
    rw [hfeq]
    exact Submodule.sum_mem _ fun C _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, rfl⟩)
  rw [← finrank_top ℝ (H.lapEigenspace 0), ← hb_span, finrank_span_eq_card hb_li,
    componentCount_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- When `V(H) = Set.univ`, the algebraic multiplicity `H.lapMultiplicity 0` equals
`H.componentCount`. -/
theorem lapMultiplicity_zero_eq_componentCount {H : Hypergraph V} (hV : V(H) = Set.univ) :
    H.lapMultiplicity 0 = H.componentCount := by
  rw [← H.finrank_lapEigenspace_eq_lapMultiplicity 0,
    H.finrank_lapEigenspace_zero_eq_componentCount hV]

/-- When `V(H) = Set.univ` and `H` is connected, `0` is a simple eigenvalue of `H.lapMatrix`. -/
theorem IsConnected.lapMultiplicity_zero {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hconn : H.IsConnected) : H.lapMultiplicity 0 = 1 := by
  rw [H.lapMultiplicity_zero_eq_componentCount hV, H.isConnected_iff_componentCount_eq_one.mp hconn]

/-- On a vertex type of cardinality at least `2`, if `V(H) = Set.univ` and `H` is connected,
then the second ascending Laplacian eigenvalue `λ_1(H)` is strictly positive. -/
theorem IsConnected.ascLapEigenvalue_one_pos [Nontrivial V] {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hconn : H.IsConnected) :
    0 < H.ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ := by
  have hm0 := hconn.lapMultiplicity_zero hV
  have h0_le := H.ascLapEigenvalue_nonneg ⟨1, Fintype.one_lt_card⟩
  refine lt_of_le_of_ne h0_le fun h0 ↦ ?_
  have h0_eq : H.ascLapEigenvalue ⟨0, Fintype.card_pos⟩ = 0 := H.ascLapEigenvalue_zero
  have h1_eq : H.ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ = 0 := h0.symm
  have hsub :
      ({⟨0, Fintype.card_pos⟩, ⟨1, Fintype.one_lt_card⟩} : Finset (Fin (Fintype.card V))) ⊆
        Finset.univ.filter fun i ↦ H.ascLapEigenvalue i = 0 := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact h0_eq
    · rw [Finset.mem_singleton.mp hi']; exact h1_eq
  have hne01 : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)) ≠ ⟨1, Fintype.one_lt_card⟩ := by
    simp [Fin.ext_iff]
  have hle2 := Finset.card_le_card hsub
  rw [Finset.card_pair hne01, ← H.lapMultiplicity_eq_card_filter_ascLapEigenvalue 0, hm0] at hle2
  omega

/-- On a vertex type of cardinality at least `2` with `V(H) = Set.univ`, `0 < λ_1(H)` if and only
if `H` is connected. -/
theorem ascLapEigenvalue_one_pos_iff_isConnected [Nontrivial V] {H : Hypergraph V}
    (hV : V(H) = Set.univ) :
    0 < H.ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ ↔ H.IsConnected := by
  refine ⟨fun hpos ↦ ?_, fun hconn ↦ hconn.ascLapEigenvalue_one_pos hV⟩
  rw [H.isConnected_iff_componentCount_eq_one, ← H.lapMultiplicity_zero_eq_componentCount hV,
    H.lapMultiplicity_eq_card_filter_ascLapEigenvalue 0]
  have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ H.ascLapEigenvalue i = 0) =
      {⟨0, Fintype.card_pos⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hne
      have hi1 : (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)) ≤ i := by
        change 1 ≤ i.1
        have : i.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        omega
      have hle := H.ascLapEigenvalue_mono hi1
      linarith
    · rintro rfl; exact H.ascLapEigenvalue_zero
  rw [hfilt, Finset.card_singleton]

end PsdAndKernel

/-! ### Section 4: Isomorphism Invariance, Disjoint Union, and Isolated Vertices -/

section IsoInvariance

variable {U V : Type*}

/-- Vertex bijection `U ≃ V` induced by a hypergraph isomorphism `φ : H₁.Iso H₂` when
`V(H₁) = Set.univ` and `V(H₂) = Set.univ`. -/
def Iso.vertexEquiv {H₁ : Hypergraph U} {H₂ : Hypergraph V} (φ : H₁.Iso H₂)
    (hU : V(H₁) = Set.univ) (hV : V(H₂) = Set.univ) : U ≃ V where
  toFun u := (φ.toEquiv ⟨u, hU ▸ Set.mem_univ u⟩ : V)
  invFun v := (φ.toEquiv.symm ⟨v, hV ▸ Set.mem_univ v⟩ : U)
  left_inv u := by simp
  right_inv v := by simp

@[simp]
theorem Iso.vertexEquiv_apply {H₁ : Hypergraph U} {H₂ : Hypergraph V} (φ : H₁.Iso H₂)
    (hU : V(H₁) = Set.univ) (hV : V(H₂) = Set.univ) (u : U) :
    φ.vertexEquiv hU hV u = (φ.toEquiv ⟨u, hU ▸ Set.mem_univ u⟩ : V) := rfl

@[simp]
theorem Iso.vertexEquiv_symm_apply {H₁ : Hypergraph U} {H₂ : Hypergraph V} (φ : H₁.Iso H₂)
    (hU : V(H₁) = Set.univ) (hV : V(H₂) = Set.univ) (v : V) :
    (φ.vertexEquiv hU hV).symm v = (φ.toEquiv.symm ⟨v, hV ▸ Set.mem_univ v⟩ : U) := rfl

variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- Reindexing `H₁.lapMatrix` along `φ.vertexEquiv hU hV` yields `H₂.lapMatrix`. -/
theorem Iso.reindex_lapMatrix {H₁ : Hypergraph U} {H₂ : Hypergraph V} (φ : H₁.Iso H₂)
    (hU : V(H₁) = Set.univ) (hV : V(H₂) = Set.univ) :
    H₁.lapMatrix.reindex (φ.vertexEquiv hU hV) (φ.vertexEquiv hU hV) = H₂.lapMatrix := by
  classical
  let e := φ.vertexEquiv hU hV
  have he_map : ∀ s : Finset U,
      (s.image e : Set V) ∈ E(H₂) ↔ (s : Set U) ∈ E(H₁) := fun s ↦ by
    have hmapSet : (s.image e : Set V) = Hypergraph.mapSet φ.toEquiv (s : Set U) := by
      ext v
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Hypergraph.mem_mapSet_iff, e]
      constructor
      · rintro ⟨u, hus, rfl⟩
        exact ⟨⟨u, hU ▸ Set.mem_univ u⟩, hus, rfl⟩
      · rintro ⟨⟨u, _⟩, hu, rfl⟩
        exact ⟨u, hu, rfl⟩
    rw [hmapSet]
    exact φ.mapSet_mem_edgeSet_iff (by rw [hU]; exact Set.subset_univ _)
  ext v₁ v₂
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  by_cases hv : v₁ = v₂
  · subst hv
    rw [lapMatrix_apply_self, lapMatrix_apply_self]
    congr 1
    refine Finset.card_bij (fun s _ ↦ s.image e) (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ Finset.image_injective e.injective h) (fun t ht ↦ ?_)
    · rw [Finset.mem_filter, mem_incEdgeFinset] at hs ⊢
      refine ⟨⟨(he_map s).mpr hs.1.1, Finset.mem_image.mpr ⟨e.symm v₁, hs.1.2, by simp⟩⟩, ?_⟩
      rw [Finset.card_image_of_injective s e.injective]
      exact hs.2
    · rw [Finset.mem_filter, mem_incEdgeFinset] at ht
      let s := t.image e.symm
      have hs_img : s.image e = t := by rw [Finset.image_image]; simp
      refine ⟨s, Finset.mem_filter.mpr ⟨mem_incEdgeFinset.mpr ⟨(he_map s).mp (hs_img.symm ▸ ht.1.1),
        Finset.mem_image_of_mem e.symm ht.1.2⟩, ?_⟩, hs_img⟩
      rw [Finset.card_image_of_injective t e.symm.injective]
      exact ht.2
  · have hsymm_ne : e.symm v₁ ≠ e.symm v₂ := e.symm.injective.ne hv
    rw [lapMatrix_apply_ne _ hsymm_ne, lapMatrix_apply_ne _ hv]
    congr 1
    refine Finset.sum_bij (fun s _ ↦ s.image e) (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ Finset.image_injective e.injective h) (fun t ht ↦ ?_)
      (fun s _ ↦ by rw [Finset.card_image_of_injective s e.injective])
    · rw [Finset.mem_filter, mem_incEdgeFinset] at hs ⊢
      refine ⟨⟨(he_map s).mpr hs.1.1, Finset.mem_image.mpr ⟨e.symm v₁, hs.1.2, by simp⟩⟩,
        Finset.mem_image.mpr ⟨e.symm v₂, hs.2.1, by simp⟩, ?_⟩
      rw [Finset.card_image_of_injective s e.injective]
      exact hs.2.2
    · rw [Finset.mem_filter, mem_incEdgeFinset] at ht
      let s := t.image e.symm
      have hs_img : s.image e = t := by rw [Finset.image_image]; simp
      refine ⟨s, Finset.mem_filter.mpr ⟨mem_incEdgeFinset.mpr
        ⟨(he_map s).mp (hs_img.symm ▸ ht.1.1), Finset.mem_image_of_mem e.symm ht.1.2⟩,
        Finset.mem_image_of_mem e.symm ht.2.1, ?_⟩, hs_img⟩
      rw [Finset.card_image_of_injective t e.symm.injective]
      exact ht.2.2

/-- Isomorphic hypergraphs on `Set.univ` have equal Laplacian characteristic polynomials. -/
theorem Iso.charpoly_lapMatrix_eq {H₁ : Hypergraph U} {H₂ : Hypergraph V} (φ : H₁.Iso H₂)
    (hU : V(H₁) = Set.univ) (hV : V(H₂) = Set.univ) :
    H₁.lapMatrix.charpoly = H₂.lapMatrix.charpoly := by
  rw [← φ.reindex_lapMatrix hU hV, Matrix.charpoly_reindex]

/-- Isomorphic hypergraphs on `Set.univ` have equal Laplacian spectrum multisets. -/
theorem Iso.lapSpectrum_eq {H₁ : Hypergraph U} {H₂ : Hypergraph V} (φ : H₁.Iso H₂)
    (hU : V(H₁) = Set.univ) (hV : V(H₂) = Set.univ) :
    H₁.lapSpectrum = H₂.lapSpectrum := by
  rw [lapSpectrum_def, lapSpectrum_def, φ.charpoly_lapMatrix_eq hU hV]

/-- Isomorphic hypergraphs on `Set.univ` have equal algebraic eigenvalue multiplicities. -/
theorem Iso.lapMultiplicity_eq {H₁ : Hypergraph U} {H₂ : Hypergraph V} (φ : H₁.Iso H₂)
    (hU : V(H₁) = Set.univ) (hV : V(H₂) = Set.univ) (μ : ℝ) :
    H₁.lapMultiplicity μ = H₂.lapMultiplicity μ := by
  rw [lapMultiplicity_def, lapMultiplicity_def, φ.lapSpectrum_eq hU hV]

/-- Isomorphic hypergraphs on `Set.univ` have equal ascending Laplacian eigenvalues. -/
theorem Iso.ascLapEigenvalue_eq {H₁ : Hypergraph U} {H₂ : Hypergraph V} (φ : H₁.Iso H₂)
    (hU : V(H₁) = Set.univ) (hV : V(H₂) = Set.univ) (i : Fin (Fintype.card V)) :
    H₁.ascLapEigenvalue (Fin.cast (Fintype.card_congr (φ.vertexEquiv hU hV)).symm i) =
      H₂.ascLapEigenvalue i := by
  have hcard : Fintype.card U = Fintype.card V := Fintype.card_congr (φ.vertexEquiv hU hV)
  have hlist : List.ofFn H₁.isHermitian_lapMatrix.eigenvalues₀ =
      List.ofFn H₂.isHermitian_lapMatrix.eigenvalues₀ := by
    rw [← H₁.isHermitian_lapMatrix.sort_roots_charpoly_eq_eigenvalues₀,
      ← H₂.isHermitian_lapMatrix.sort_roots_charpoly_eq_eigenvalues₀,
      φ.charpoly_lapMatrix_eq hU hV]
  have hrev : (Fin.cast hcard.symm i).rev = Fin.cast hcard.symm i.rev := by
    ext; simp [Fin.val_rev]; omega
  rw [ascLapEigenvalue_apply, ascLapEigenvalue_apply, hrev]
  have h1 : i.rev.1 < (List.ofFn H₁.isHermitian_lapMatrix.eigenvalues₀).length := by
    rw [List.length_ofFn]; omega
  have h2 : i.rev.1 < (List.ofFn H₂.isHermitian_lapMatrix.eigenvalues₀).length := by
    rw [List.length_ofFn]; exact i.rev.isLt
  have hget := congrArg (fun l : List ℝ ↦ l[i.rev.1]?) hlist
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, List.getElem_ofFn,
    List.getElem_ofFn, Option.some.injEq] at hget
  exact hget

end IsoInvariance

section DisjSum

variable {U V W : Type*}

/-- The disjoint union `H₁.disjSum H₂` of two hypergraphs `H₁ : Hypergraph U` and
`H₂ : Hypergraph V`, carried on the sum vertex type `U ⊕ V`. -/
def disjSum (H₁ : Hypergraph U) (H₂ : Hypergraph V) : Hypergraph (U ⊕ V) where
  vertexSet := Sum.inl '' V(H₁) ∪ Sum.inr '' V(H₂)
  edgeSet := (Set.image Sum.inl '' E(H₁)) ∪ (Set.image Sum.inr '' E(H₂))
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e (⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩)
    · exact (Set.image_mono (H₁.subset_vertexSet_of_mem_edgeSet he₁)).trans
        Set.subset_union_left
    · exact (Set.image_mono (H₂.subset_vertexSet_of_mem_edgeSet he₂)).trans
        Set.subset_union_right

/-- Definitional unfolding of `Hypergraph.disjSum`. -/
lemma disjSum_def (H₁ : Hypergraph U) (H₂ : Hypergraph V) :
    H₁.disjSum H₂ =
      ⟨Sum.inl '' V(H₁) ∪ Sum.inr '' V(H₂),
        (Set.image Sum.inl '' E(H₁)) ∪ (Set.image Sum.inr '' E(H₂)),
        (H₁.disjSum H₂).subset_vertexSet_of_mem_edgeSet'⟩ := rfl

@[simp]
theorem disjSum_vertexSet (H₁ : Hypergraph U) (H₂ : Hypergraph V) :
    V(H₁.disjSum H₂) = Sum.inl '' V(H₁) ∪ Sum.inr '' V(H₂) := rfl

@[simp]
theorem disjSum_edgeSet (H₁ : Hypergraph U) (H₂ : Hypergraph V) :
    E(H₁.disjSum H₂) = (Set.image Sum.inl '' E(H₁)) ∪ (Set.image Sum.inr '' E(H₂)) := rfl

/-- Membership characterization for `E(H₁.disjSum H₂)`. -/
@[grind =]
theorem mem_disjSum_edgeSet_iff {H₁ : Hypergraph U} {H₂ : Hypergraph V} {e : Set (U ⊕ V)} :
    e ∈ E(H₁.disjSum H₂) ↔
      (∃ e₁ ∈ E(H₁), Sum.inl '' e₁ = e) ∨ (∃ e₂ ∈ E(H₂), Sum.inr '' e₂ = e) := Iff.rfl

/-- If both summands have vertex set `Set.univ`, so does `H₁.disjSum H₂`. -/
theorem disjSum_vertexSet_eq_univ {H₁ : Hypergraph U} {H₂ : Hypergraph V}
    (hU : V(H₁) = Set.univ) (hV : V(H₂) = Set.univ) :
    V(H₁.disjSum H₂) = Set.univ := by
  ext (u | v)
  · simp [hU]
  · simp [hV]

/-- Disjoint union preserves `r`-uniformity. -/
theorem IsUniform.disjSum {H₁ : Hypergraph U} {H₂ : Hypergraph V} {r : ℕ}
    (h₁ : H₁.IsUniform r) (h₂ : H₂.IsUniform r) : (H₁.disjSum H₂).IsUniform r := by
  rintro e (⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩)
  · exact ⟨(h₁.finite_of_mem he₁).image Sum.inl,
      by rw [Sum.inl_injective.injOn.ncard_image, h₁.ncard_eq he₁]⟩
  · exact ⟨(h₂.finite_of_mem he₂).image Sum.inr,
      by rw [Sum.inr_injective.injOn.ncard_image, h₂.ncard_eq he₂]⟩

variable [Fintype U] [Fintype V]

private lemma map_inl_mem_incEdgeFinset_disjSum (H₁ : Hypergraph U) (H₂ : Hypergraph V)
    (u : U) (s : Finset U) :
    s.map Function.Embedding.inl ∈ (H₁.disjSum H₂).incEdgeFinset (.inl u) ↔
      s ∈ H₁.incEdgeFinset u := by
  simp only [mem_incEdgeFinset, Finset.coe_map, Function.Embedding.inl_apply,
    mem_disjSum_edgeSet_iff, Finset.mem_map]
  refine ⟨?_, fun ⟨hs, hu⟩ ↦ ⟨Or.inl ⟨s, hs, rfl⟩, ⟨u, hu, rfl⟩⟩⟩
  rintro ⟨⟨s₁, hs₁, hsq⟩ | ⟨s₂, -, hsq⟩, ⟨a, ha, haeq⟩⟩
  · have ha' : a = u := Sum.inl.inj haeq
    have hs' : s₁ = (s : Set U) := Set.image_injective.mpr Sum.inl_injective hsq
    exact ⟨hs' ▸ hs₁, ha' ▸ ha⟩
  · exfalso
    have hmem : (Sum.inl u : U ⊕ V) ∈ Sum.inr '' s₂ := by rw [hsq]; exact ⟨a, ha, haeq⟩
    rcases hmem with ⟨_, _, hcon⟩
    exact Sum.inr_ne_inl hcon

private lemma map_inr_mem_incEdgeFinset_disjSum (H₁ : Hypergraph U) (H₂ : Hypergraph V)
    (v : V) (s : Finset V) :
    s.map Function.Embedding.inr ∈ (H₁.disjSum H₂).incEdgeFinset (.inr v) ↔
      s ∈ H₂.incEdgeFinset v := by
  simp only [mem_incEdgeFinset, Finset.coe_map, Function.Embedding.inr_apply,
    mem_disjSum_edgeSet_iff, Finset.mem_map]
  refine ⟨?_, fun ⟨hs, hv⟩ ↦ ⟨Or.inr ⟨s, hs, rfl⟩, ⟨v, hv, rfl⟩⟩⟩
  rintro ⟨⟨s₁, -, hsq⟩ | ⟨s₂, hs₂, hsq⟩, ⟨b, hb, hbeq⟩⟩
  · exfalso
    have hmem : (Sum.inr v : U ⊕ V) ∈ Sum.inl '' s₁ := by rw [hsq]; exact ⟨b, hb, hbeq⟩
    rcases hmem with ⟨_, _, hcon⟩
    exact Sum.inl_ne_inr hcon
  · have hb' : b = v := Sum.inr.inj hbeq
    have hs' : s₂ = (s : Set V) := Set.image_injective.mpr Sum.inr_injective hsq
    exact ⟨hs' ▸ hs₂, hb' ▸ hb⟩

private lemma exists_preimage_inl_of_mem_incEdgeFinset_disjSum (H₁ : Hypergraph U)
    (H₂ : Hypergraph V) (u : U) (e : Finset (U ⊕ V))
    (he : e ∈ (H₁.disjSum H₂).incEdgeFinset (.inl u)) :
    ∃ s ∈ H₁.incEdgeFinset u, s.map Function.Embedding.inl = e := by
  rw [mem_incEdgeFinset, mem_disjSum_edgeSet_iff] at he
  rcases he with ⟨⟨s₁, hs₁, hs₁e⟩ | ⟨s₂, -, hs₂e⟩, hu⟩
  · have hs₁_fin : s₁.Finite := Set.Finite.of_finite_image (hs₁e ▸ e.finite_toSet)
      Sum.inl_injective.injOn
    let s : Finset U := hs₁_fin.toFinset
    have hse : s.map Function.Embedding.inl = e := Finset.coe_injective (by simpa [s] using hs₁e)
    refine ⟨s, (map_inl_mem_incEdgeFinset_disjSum H₁ H₂ u s).mp (hse.symm ▸ mem_incEdgeFinset.mpr
      ⟨by rw [mem_disjSum_edgeSet_iff]; exact Or.inl ⟨s₁, hs₁, hs₁e⟩, hu⟩), hse⟩
  · exfalso
    have hmem : (Sum.inl u : U ⊕ V) ∈ Sum.inr '' s₂ := hs₂e ▸ hu
    rcases hmem with ⟨_, _, hcon⟩
    exact Sum.inr_ne_inl hcon

private lemma exists_preimage_inr_of_mem_incEdgeFinset_disjSum (H₁ : Hypergraph U)
    (H₂ : Hypergraph V) (v : V) (e : Finset (U ⊕ V))
    (he : e ∈ (H₁.disjSum H₂).incEdgeFinset (.inr v)) :
    ∃ s ∈ H₂.incEdgeFinset v, s.map Function.Embedding.inr = e := by
  rw [mem_incEdgeFinset, mem_disjSum_edgeSet_iff] at he
  rcases he with ⟨⟨s₁, -, hs₁e⟩ | ⟨s₂, hs₂, hs₂e⟩, hv⟩
  · exfalso
    have hmem : (Sum.inr v : U ⊕ V) ∈ Sum.inl '' s₁ := hs₁e ▸ hv
    rcases hmem with ⟨_, _, hcon⟩
    exact Sum.inl_ne_inr hcon
  · have hs₂_fin : s₂.Finite := Set.Finite.of_finite_image (hs₂e ▸ e.finite_toSet)
      Sum.inr_injective.injOn
    let s : Finset V := hs₂_fin.toFinset
    have hse : s.map Function.Embedding.inr = e := Finset.coe_injective (by simpa [s] using hs₂e)
    refine ⟨s, (map_inr_mem_incEdgeFinset_disjSum H₁ H₂ v s).mp (hse.symm ▸ mem_incEdgeFinset.mpr
      ⟨by rw [mem_disjSum_edgeSet_iff]; exact Or.inr ⟨s₂, hs₂, hs₂e⟩, hv⟩), hse⟩

variable [DecidableEq U] [DecidableEq V]

/-- The Laplacian matrix of a disjoint union `H₁.disjSum H₂` is block diagonal:
`Matrix.fromBlocks H₁.lapMatrix 0 0 H₂.lapMatrix`. -/
theorem lapMatrix_disjSum (H₁ : Hypergraph U) (H₂ : Hypergraph V) :
    (H₁.disjSum H₂).lapMatrix = Matrix.fromBlocks H₁.lapMatrix 0 0 H₂.lapMatrix := by
  ext (u₁ | v₁) (u₂ | v₂)
  · simp only [Matrix.fromBlocks_apply₁₁]
    by_cases hu : u₁ = u₂
    · subst hu
      rw [lapMatrix_apply_self, lapMatrix_apply_self]
      congr 1
      refine (Finset.card_bij (fun s _ ↦ s.map Function.Embedding.inl)
        (fun s hs ↦ by
          rw [Finset.mem_filter] at hs ⊢
          exact ⟨(map_inl_mem_incEdgeFinset_disjSum H₁ H₂ u₁ s).mpr hs.1, by simp [hs.2]⟩)
        (fun _ _ _ _ h ↦ Finset.map_injective Function.Embedding.inl h)
        (fun e he ↦ by
          rw [Finset.mem_filter] at he
          obtain ⟨s, hs, rfl⟩ := exists_preimage_inl_of_mem_incEdgeFinset_disjSum H₁ H₂ u₁ e he.1
          exact ⟨s, Finset.mem_filter.mpr ⟨hs, by simpa using he.2⟩, rfl⟩)).symm
    · have hne : (Sum.inl u₁ : U ⊕ V) ≠ Sum.inl u₂ := fun h ↦ hu (Sum.inl.inj h)
      rw [lapMatrix_apply_ne _ hne, lapMatrix_apply_ne _ hu]
      congr 1
      refine (Finset.sum_bij (fun s _ ↦ s.map Function.Embedding.inl)
        (fun s hs ↦ by
          rw [Finset.mem_filter] at hs ⊢
          exact ⟨(map_inl_mem_incEdgeFinset_disjSum H₁ H₂ u₁ s).mpr hs.1,
            by simp [hs.2.1], by simp [hs.2.2]⟩)
        (fun _ _ _ _ h ↦ Finset.map_injective Function.Embedding.inl h)
        (fun e he ↦ by
          rw [Finset.mem_filter] at he
          obtain ⟨s, hs, rfl⟩ := exists_preimage_inl_of_mem_incEdgeFinset_disjSum H₁ H₂ u₁ e he.1
          exact ⟨s, Finset.mem_filter.mpr ⟨hs, by simpa using he.2.1, by simpa using he.2.2⟩, rfl⟩)
        (fun s _ ↦ by simp)).symm
  · rw [lapMatrix_apply_ne _ Sum.inl_ne_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    have hfilt : ((H₁.disjSum H₂).incEdgeFinset (.inl u₁)).filter
        (fun e ↦ Sum.inr v₂ ∈ e ∧ 2 ≤ #e) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro e he ⟨hv₂, -⟩
      obtain ⟨s, -, rfl⟩ := exists_preimage_inl_of_mem_incEdgeFinset_disjSum H₁ H₂ u₁ e he
      simp at hv₂
    simp [hfilt]
  · rw [lapMatrix_apply_ne _ Sum.inr_ne_inl, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    have hfilt : ((H₁.disjSum H₂).incEdgeFinset (.inr v₁)).filter
        (fun e ↦ Sum.inl u₂ ∈ e ∧ 2 ≤ #e) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro e he ⟨hu₂, -⟩
      obtain ⟨s, -, rfl⟩ := exists_preimage_inr_of_mem_incEdgeFinset_disjSum H₁ H₂ v₁ e he
      simp at hu₂
    simp [hfilt]
  · simp only [Matrix.fromBlocks_apply₂₂]
    by_cases hv : v₁ = v₂
    · subst hv
      rw [lapMatrix_apply_self, lapMatrix_apply_self]
      congr 1
      refine (Finset.card_bij (fun s _ ↦ s.map Function.Embedding.inr)
        (fun s hs ↦ by
          rw [Finset.mem_filter] at hs ⊢
          exact ⟨(map_inr_mem_incEdgeFinset_disjSum H₁ H₂ v₁ s).mpr hs.1, by simp [hs.2]⟩)
        (fun _ _ _ _ h ↦ Finset.map_injective Function.Embedding.inr h)
        (fun e he ↦ by
          rw [Finset.mem_filter] at he
          obtain ⟨s, hs, rfl⟩ := exists_preimage_inr_of_mem_incEdgeFinset_disjSum H₁ H₂ v₁ e he.1
          exact ⟨s, Finset.mem_filter.mpr ⟨hs, by simpa using he.2⟩, rfl⟩)).symm
    · have hne : (Sum.inr v₁ : U ⊕ V) ≠ Sum.inr v₂ := fun h ↦ hv (Sum.inr.inj h)
      rw [lapMatrix_apply_ne _ hne, lapMatrix_apply_ne _ hv]
      congr 1
      refine (Finset.sum_bij (fun s _ ↦ s.map Function.Embedding.inr)
        (fun s hs ↦ by
          rw [Finset.mem_filter] at hs ⊢
          exact ⟨(map_inr_mem_incEdgeFinset_disjSum H₁ H₂ v₁ s).mpr hs.1,
            by simp [hs.2.1], by simp [hs.2.2]⟩)
        (fun _ _ _ _ h ↦ Finset.map_injective Function.Embedding.inr h)
        (fun e he ↦ by
          rw [Finset.mem_filter] at he
          obtain ⟨s, hs, rfl⟩ := exists_preimage_inr_of_mem_incEdgeFinset_disjSum H₁ H₂ v₁ e he.1
          exact ⟨s, Finset.mem_filter.mpr ⟨hs, by simpa using he.2.1, by simpa using he.2.2⟩, rfl⟩)
        (fun s _ ↦ by simp)).symm

/-- Characteristic polynomial of a disjoint union `H₁.disjSum H₂`. -/
theorem charpoly_lapMatrix_disjSum (H₁ : Hypergraph U) (H₂ : Hypergraph V) :
    (H₁.disjSum H₂).lapMatrix.charpoly = H₁.lapMatrix.charpoly * H₂.lapMatrix.charpoly := by
  rw [lapMatrix_disjSum, Matrix.charpoly_fromBlocks_zero₁₂]

/-- Additivity of the Laplacian spectrum multiset under disjoint union. -/
theorem lapSpectrum_disjSum (H₁ : Hypergraph U) (H₂ : Hypergraph V) :
    (H₁.disjSum H₂).lapSpectrum = H₁.lapSpectrum + H₂.lapSpectrum := by
  rw [lapSpectrum_def, lapSpectrum_def, lapSpectrum_def, charpoly_lapMatrix_disjSum,
    Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
      (Matrix.charpoly_monic _).ne_zero)]

/-- Additivity of algebraic eigenvalue multiplicities under disjoint union. -/
theorem lapMultiplicity_disjSum (H₁ : Hypergraph U) (H₂ : Hypergraph V) (μ : ℝ) :
    (H₁.disjSum H₂).lapMultiplicity μ = H₁.lapMultiplicity μ + H₂.lapMultiplicity μ := by
  rw [lapMultiplicity_def, lapMultiplicity_def, lapMultiplicity_def, lapSpectrum_disjSum,
    Multiset.count_add]

/-- Characteristic polynomial of an edgeless hypergraph `trivialOn s`. -/
theorem charpoly_lapMatrix_trivialOn [Fintype W] [DecidableEq W] (s : Set W) :
    (trivialOn s).lapMatrix.charpoly = Polynomial.X ^ Fintype.card W := by
  rw [lapMatrix_trivialOn, Matrix.charpoly_zero]

/-- Laplacian spectrum multiset of an edgeless hypergraph `trivialOn s`. -/
@[simp]
theorem lapSpectrum_trivialOn [Fintype W] [DecidableEq W] (s : Set W) :
    (trivialOn s).lapSpectrum = Multiset.replicate (Fintype.card W) 0 := by
  rw [lapSpectrum_def, charpoly_lapMatrix_trivialOn, Polynomial.roots_X_pow,
    Multiset.nsmul_singleton]

/-- Adjoining `|W|` isolated vertices (`trivialOn s`) appends `|W|` copies of `0` to the
Laplacian spectrum multiset. -/
theorem lapSpectrum_disjSum_trivialOn [Fintype W] [DecidableEq W] (H : Hypergraph U) (s : Set W) :
    (H.disjSum (trivialOn s)).lapSpectrum =
      H.lapSpectrum + Multiset.replicate (Fintype.card W) 0 := by
  rw [lapSpectrum_disjSum, lapSpectrum_trivialOn]

/-- Adjoining a single isolated vertex (`K₁ = trivialOn (Set.univ : Set Unit)`) appends `{0}` to
the Laplacian spectrum multiset. -/
theorem lapSpectrum_disjSum_trivialOn_unit (H : Hypergraph U) :
    (H.disjSum (trivialOn (Set.univ : Set Unit))).lapSpectrum = H.lapSpectrum + {0} := by
  rw [lapSpectrum_disjSum_trivialOn, Fintype.card_unit, Multiset.replicate_one]

end DisjSum

end Hypergraph
