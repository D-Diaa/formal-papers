/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DistanceSpectrum.NormalizedLaplacian
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# The Distance Laplacian Spectrum, Monotonicity, Multipartite Spectra, Twins, and Multiplicity

This module develops the real spectral theory of the distance Laplacian matrix
`SimpleGraph.distLapMatrix` (`D^L(G) = \mathrm{Tr}(G) - D(G)`) of a finite simple graph `G`:
decreasingly ordered eigenvalues `SimpleGraph.distLapEigenvalue` (`\partial_i^L(G)`), spectral
radius `SimpleGraph.distLapSpectralRadius`, eigenvalue interval counts
`SimpleGraph.distLapEigenvalueCount`, and eigenvalue multiplicities
`SimpleGraph.distLapMultiplicity` with an exact eigenspace dimension bridge.

On top of this core spectral API, we establish spanning-subgraph and edge-deletion eigenvalue
monotonicity for connected graphs, the exact multiplicity `|\pi_0(G^c)| - 1` of `|V|` together
with `\partial_i^L(G) \ge |V|` for `i < |V| - 1`, clique-twin and independent-twin multiplicity
lower bounds, the complete distance Laplacian spectrum and sorted block profile of complete
multipartite graphs `SimpleGraph.completeMultipartiteGraphFin`, and concrete finite benchmarks.

## Main declarations

- **Core distance Laplacian spectrum & multiplicity (`SimpleGraph`)**:
  `dotProduct_distLapMatrix_mulVec_nonneg`, `posSemidef_distLapMatrix`,
  `distLapMatrix_mulVec_ones`, `sum_distLapMatrix_mulVec_eq_zero`,
  `Connected.distLapMatrix_mulVec_eq_zero_iff`, `distLapEigenvalue` (`_def`, `_antitone`,
  `_nonneg`, `_last`, `sum_distLapEigenvalue_eq_sum_transmission`), `distLapSpectralRadius`
  (`_def`, `_nonneg`, `_isEmpty`, `_bot`, `_eq_distLapEigenvalue_zero`, `_eq_if_nonempty`,
  `_eq_maxEigenvalue`), `distLapEigenvalue_le_distLapSpectralRadius`,
  `dotProduct_distLapMatrix_mulVec_div_le_distLapSpectralRadius`,
  `dotProduct_distLapMatrix_mulVec_le_distLapSpectralRadius_mul`,
  `le_distLapSpectralRadius_of_dotProduct_mulVec`, `distLapEigenvalueCount` (`_def`, `_mono`,
  `_Ico_add_Icc`), `le_distLapEigenvalue_of_lt_count_Ici`, `distLapEigenvalue_le_of_count_Ioi_le`,
  `distLapMultiplicity` (`_def`, `_le_distLapEigenvalueCount`,
  `finrank_ker_distLapMatrix_sub_smul`, `finrank_le_distLapMultiplicity_of_mulVec_eq_smul`),
  `Iso.distLapEigenvalue_eq`, `Iso.distLapSpectralRadius_eq`, `Iso.distLapEigenvalueCount_eq`,
  `Iso.distLapMultiplicity_eq`.
- **Spanning-subgraph & edge-deletion monotonicity (`SimpleGraph`)**:
  `Connected.distLapEigenvalue_le_of_le`, `Connected.distLapSpectralRadius_le_of_le`,
  `Connected.distLapEigenvalue_le_deleteEdges`, `Connected.distLapSpectralRadius_le_deleteEdges`.
- **Complement component multiplicity of `|V|` (`SimpleGraph`)**:
  `two_mul_dotProduct_distLapMatrix_sub_card_mul`,
  `Connected.card_mul_dotProduct_le_dotProduct_distLapMatrix_mulVec`,
  `Connected.card_le_distLapEigenvalue_of_lt_last`,
  `Connected.distLapMultiplicity_card_eq_natCard_compl_components_sub_one`,
  `Connected.distLapMultiplicity_card_eq_compl_components_sub_one`.
- **Clique twins, independent twins, multipartite spectra & benchmarks (`SimpleGraph`)**:
  `transmission_eq_of_isClique_twins`, `card_sub_one_le_distLapMultiplicity_of_isClique_twins`,
  `transmission_eq_of_isClique_neighborFinset`,
  `card_sub_one_le_distLapMultiplicity_of_isClique_neighborFinset`,
  `Connected.dist_eq_two_of_isIndepSet_twins`, `transmission_eq_of_isIndepSet_twins`,
  `Connected.card_sub_one_le_distLapMultiplicity_of_isIndepSet_twins`,
  `Connected.card_sub_one_le_distLapMultiplicity_of_isIndepSet_neighborFinset`,
  `connected_completeMultipartiteGraphFin`, `connected_completeMultipartiteGraphFin_iff`,
  `dist_completeMultipartiteGraphFin`, `transmission_completeMultipartiteGraphFin`,
  `map_distLapEigenvalue_completeMultipartiteGraphFin`,
  `distLapEigenvalue_completeMultipartiteGraphFin_of_antitone`,
  `distLapSpectralRadius_completeMultipartiteGraphFin_of_antitone`,
  `distLapSpectralRadius_completeMultipartiteGraphFin_two_two`,
  `distLapMultiplicity_pathGraph_three`, `distLapSpectralRadius_pathGraph_three`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

private lemma finrank_ker_of_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ E - 1 := by
  have hsurj : Function.Surjective f := fun c ↦ by
    have ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by by_contra! h0; exact hf (LinearMap.ext h0)
    exact ⟨(c / f x) • x, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]⟩
  have hrng : Module.finrank ℝ (LinearMap.range f) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have := LinearMap.finrank_range_add_finrank_ker f; omega

private lemma real_inner_toEuclideanLin_eq_dotProduct {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (y : EuclideanSpace ℝ V) :
    RCLike.re ⟪A.toEuclideanLin y, y⟫_ℝ = dotProduct y.ofLp (A *ᵥ y.ofLp) := by
  change ⟪A.toEuclideanLin y, y⟫_ℝ = dotProduct y.ofLp (A *ᵥ y.ofLp)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; rfl

/-! ### 1. Core Eigenvalue, Spectral Radius, Count, and Multiplicity API -/

section CoreMatrixProperties
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Nonnegativity of the real distance Laplacian quadratic form. -/
theorem dotProduct_distLapMatrix_mulVec_nonneg (G : SimpleGraph V) (x : V → ℝ) :
    0 ≤ dotProduct x (G.distLapMatrix ℝ *ᵥ x) := by
  rw [G.dotProduct_distLapMatrix_mulVec_eq_half_sum]; positivity

/-- Positive semidefiniteness of `G.distLapMatrix ℝ`. -/
theorem posSemidef_distLapMatrix (G : SimpleGraph V) : (G.distLapMatrix ℝ).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (G.isHermitian_distLapMatrix ℝ) fun x ↦ by
    rw [star_trivial]; exact G.dotProduct_distLapMatrix_mulVec_nonneg x

/-- The all-ones vector lies in the kernel of `G.distLapMatrix ℝ`. -/
theorem distLapMatrix_mulVec_ones (G : SimpleGraph V) :
    G.distLapMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext v; rw [distLapMatrix_mulVec_apply]; simp

/-- Every vector in the image of `G.distLapMatrix ℝ` has coordinate sum `0`. -/
theorem sum_distLapMatrix_mulVec_eq_zero (G : SimpleGraph V) (x : V → ℝ) :
    ∑ v : V, (G.distLapMatrix ℝ *ᵥ x) v = 0 := by
  calc ∑ v : V, (G.distLapMatrix ℝ *ᵥ x) v
      = dotProduct (fun _ : V ↦ (1 : ℝ)) (G.distLapMatrix ℝ *ᵥ x) := by simp [dotProduct]
    _ = dotProduct ((fun _ : V ↦ (1 : ℝ)) ᵥ* G.distLapMatrix ℝ) x := Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (G.distLapMatrix ℝ *ᵥ fun _ : V ↦ (1 : ℝ)) x := by
        rw [← Matrix.mulVec_transpose, (G.isSymm_distLapMatrix ℝ).eq]
    _ = 0 := by rw [G.distLapMatrix_mulVec_ones, zero_dotProduct]

/-- On a connected finite graph `G`, `G.distLapMatrix ℝ *ᵥ x = 0` iff `x` is constant on `V`. -/
theorem Connected.distLapMatrix_mulVec_eq_zero_iff {G : SimpleGraph V} (hG : G.Connected)
    (x : V → ℝ) : G.distLapMatrix ℝ *ᵥ x = 0 ↔ ∀ u v : V, x u = x v := by
  refine ⟨fun hx u v ↦ ?_, fun hx ↦ ?_⟩
  · by_cases huv : u = v; · subst huv; rfl
    have h0 : 2 * dotProduct x (G.distLapMatrix ℝ *ᵥ x) = 0 := by
      rw [hx, dotProduct_zero, mul_zero]
    rw [G.two_mul_dotProduct_distLapMatrix_mulVec] at h0
    have hterm : (G.dist u v : ℝ) * (x u - x v) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by positivity).mp h0 u (Finset.mem_univ u))
        v (Finset.mem_univ v)
    have hd : (0 : ℝ) < G.dist u v := Nat.cast_pos.mpr (hG.pos_dist_of_ne huv)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hd.ne'))
  · ext v; rw [distLapMatrix_mulVec_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun u _ ↦ by rw [hx v u, sub_self, mul_zero]

end CoreMatrixProperties

section EigenvaluesAndMultiplicity
variable {V : Type*} [Fintype V]

/-- The `i`-th decreasing eigenvalue `\partial_i^L(G)` of `G.distLapMatrix ℝ`. -/
noncomputable def distLapEigenvalue (G : SimpleGraph V) (i : Fin (Fintype.card V)) : ℝ := by
  classical exact (G.isHermitian_distLapMatrix ℝ).eigenvalues₀ i

theorem distLapEigenvalue_def [DecidableEq V] (G : SimpleGraph V) (i : Fin (Fintype.card V)) :
    G.distLapEigenvalue i = (G.isHermitian_distLapMatrix ℝ).eigenvalues₀ i := by
  unfold distLapEigenvalue; congr!

/-- Decreasing monotonicity of `SimpleGraph.distLapEigenvalue`. -/
theorem distLapEigenvalue_antitone (G : SimpleGraph V) : Antitone G.distLapEigenvalue := by
  classical
  intro i j hij; rw [distLapEigenvalue_def, distLapEigenvalue_def]
  exact (G.isHermitian_distLapMatrix ℝ).eigenvalues₀_antitone hij

/-- Every distance Laplacian eigenvalue is nonnegative. -/
theorem distLapEigenvalue_nonneg (G : SimpleGraph V) (i : Fin (Fintype.card V)) :
    0 ≤ G.distLapEigenvalue i := by
  classical
  rw [distLapEigenvalue_def]; exact G.posSemidef_distLapMatrix.eigenvalues₀_nonneg i

/-- On any nonempty finite graph, the smallest distance Laplacian eigenvalue is `0`. -/
theorem distLapEigenvalue_last [Nonempty V] (G : SimpleGraph V) :
    G.distLapEigenvalue ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 0 := by
  classical
  refine le_antisymm ?_ (G.distLapEigenvalue_nonneg _)
  have hx : (fun _ : V ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 ‹Nonempty V›.some; norm_num at h1
  have hray : Matrix.rayleighQuotient (G.distLapMatrix ℝ) (fun _ ↦ 1) = 0 := by
    rw [Matrix.rayleighQuotient_def, G.distLapMatrix_mulVec_ones, dotProduct_zero, zero_div]
  have hle := hray ▸ (G.isHermitian_distLapMatrix ℝ).eigenvaluesInc_zero_le_rayleighQuotient hx
  rw [Matrix.IsHermitian.eigenvaluesInc_def] at hle; rw [distLapEigenvalue_def]
  exact (le_of_eq (congrArg (G.isHermitian_distLapMatrix ℝ).eigenvalues₀
    (Fin.ext (by simp [Fin.val_rev])))).trans hle

/-- Trace identity: the sum of all distance Laplacian eigenvalues equals the sum of vertex
transmissions. -/
theorem sum_distLapEigenvalue_eq_sum_transmission (G : SimpleGraph V) :
    ∑ i : Fin (Fintype.card V), G.distLapEigenvalue i = ∑ v : V, (G.transmission v : ℝ) := by
  classical
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hsum : ∑ i : Fin (Fintype.card V), G.distLapEigenvalue i =
      ∑ v : V, (G.isHermitian_distLapMatrix ℝ).eigenvalues v := by
    simp_rw [distLapEigenvalue_def]
    exact Fintype.sum_equiv e _ _ fun i ↦
      ((G.isHermitian_distLapMatrix ℝ).eigenvalues_apply_equivOfCardEq i).symm
  have htr := (G.isHermitian_distLapMatrix ℝ).trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [hsum, ← htr, Matrix.trace]
  exact Finset.sum_congr rfl fun v _ ↦ G.distLapMatrix_apply_self ℝ v

/-- The *distance Laplacian spectral radius* of a finite simple graph `G`. -/
noncomputable def distLapSpectralRadius (G : SimpleGraph V) : ℝ := by
  classical exact (G.distLapMatrix ℝ).realSpectralRadius

theorem distLapSpectralRadius_def [DecidableEq V] (G : SimpleGraph V) :
    G.distLapSpectralRadius = (G.distLapMatrix ℝ).realSpectralRadius := by
  unfold distLapSpectralRadius; congr!

/-- Nonnegativity of `G.distLapSpectralRadius`. -/
theorem distLapSpectralRadius_nonneg (G : SimpleGraph V) : 0 ≤ G.distLapSpectralRadius := by
  classical
  rw [distLapSpectralRadius_def]; exact (G.distLapMatrix ℝ).realSpectralRadius_nonneg

@[simp] theorem distLapSpectralRadius_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.distLapSpectralRadius = 0 := by
  classical
  rw [distLapSpectralRadius_def]; exact (G.distLapMatrix ℝ).realSpectralRadius_isEmpty

@[simp] theorem distLapSpectralRadius_bot : (⊥ : SimpleGraph V).distLapSpectralRadius = 0 := by
  classical
  rw [distLapSpectralRadius_def, distLapMatrix_bot, Matrix.realSpectralRadius_zero]

/-- On a nonempty finite graph, `G.distLapSpectralRadius` equals
`G.distLapEigenvalue ⟨0, Fintype.card_pos⟩`. -/
theorem distLapSpectralRadius_eq_distLapEigenvalue_zero [Nonempty V] (G : SimpleGraph V) :
    G.distLapSpectralRadius = G.distLapEigenvalue ⟨0, Fintype.card_pos⟩ := by
  classical
  rw [distLapSpectralRadius_def,
    (G.isSymm_distLapMatrix ℝ).realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue]
  have hmin_nn : 0 ≤ (G.isSymm_distLapMatrix ℝ).minEigenvalue := by
    rw [Matrix.IsSymm.minEigenvalue_def]; refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨v, rfl⟩; let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    rw [← e.apply_symm_apply v,
      (G.isHermitian_distLapMatrix ℝ).eigenvalues_apply_equivOfCardEq (e.symm v)]
    exact G.posSemidef_distLapMatrix.eigenvalues₀_nonneg _
  have hmax_eq : (G.isSymm_distLapMatrix ℝ).maxEigenvalue =
      G.distLapEigenvalue ⟨0, Fintype.card_pos⟩ := by
    rw [(G.isSymm_distLapMatrix ℝ).maxEigenvalue_eq_eigenvalues₀_zero, distLapEigenvalue_def]
  have := hmax_eq ▸ G.distLapEigenvalue_nonneg ⟨0, Fintype.card_pos⟩
  rw [max_eq_left (by linarith), hmax_eq]

/-- Conditional top-eigenvalue formula for `G.distLapSpectralRadius`, valid on empty and nonempty
vertex types alike. -/
theorem distLapSpectralRadius_eq_if_nonempty (G : SimpleGraph V) :
    G.distLapSpectralRadius =
      if h : (Finset.univ : Finset V).Nonempty then
        G.distLapEigenvalue ⟨0, Finset.card_pos.mpr h⟩
      else 0 := by
  split_ifs with h
  · have : Nonempty V := Finset.univ_nonempty_iff.mp h
    exact G.distLapSpectralRadius_eq_distLapEigenvalue_zero
  · have : IsEmpty V := not_nonempty_iff.mp (mt Finset.univ_nonempty_iff.mpr h)
    exact G.distLapSpectralRadius_isEmpty

/-- On a nonempty finite graph, `G.distLapSpectralRadius` coincides with
`(G.isSymm_distLapMatrix ℝ).maxEigenvalue`. -/
theorem distLapSpectralRadius_eq_maxEigenvalue [Nonempty V] [DecidableEq V] (G : SimpleGraph V) :
    G.distLapSpectralRadius = (G.isSymm_distLapMatrix ℝ).maxEigenvalue := by
  rw [G.distLapSpectralRadius_eq_distLapEigenvalue_zero,
    (G.isSymm_distLapMatrix ℝ).maxEigenvalue_eq_eigenvalues₀_zero, distLapEigenvalue_def]

/-- Every distance Laplacian eigenvalue is bounded above by `G.distLapSpectralRadius`. -/
theorem distLapEigenvalue_le_distLapSpectralRadius (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) : G.distLapEigenvalue i ≤ G.distLapSpectralRadius := by
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.2)
  rw [G.distLapSpectralRadius_eq_distLapEigenvalue_zero]
  exact G.distLapEigenvalue_antitone (Fin.zero_le i)

/-- Rayleigh quotient upper bound for `G.distLapMatrix ℝ` at any nonzero `x : V → ℝ`. -/
theorem dotProduct_distLapMatrix_mulVec_div_le_distLapSpectralRadius [DecidableEq V]
    (G : SimpleGraph V) {x : V → ℝ} (hx : x ≠ 0) :
    dotProduct x (G.distLapMatrix ℝ *ᵥ x) / dotProduct x x ≤ G.distLapSpectralRadius := by
  obtain ⟨v₀, _⟩ := Function.ne_iff.mp hx; have : Nonempty V := ⟨v₀⟩
  have hle := (G.isHermitian_distLapMatrix ℝ).rayleighQuotient_le_eigenvaluesInc_last hx
  rw [Matrix.rayleighQuotient_def, Matrix.IsHermitian.eigenvaluesInc_def] at hle
  rw [G.distLapSpectralRadius_eq_distLapEigenvalue_zero, distLapEigenvalue_def]
  exact hle.trans_eq (congrArg (G.isHermitian_distLapMatrix ℝ).eigenvalues₀
    (Fin.ext (by simp [Fin.val_rev]; omega)))

/-- Division-free Rayleigh upper bound `xᵀ D^L(G) x ≤ \rho_L(G) xᵀ x` for all `x : V → ℝ`. -/
theorem dotProduct_distLapMatrix_mulVec_le_distLapSpectralRadius_mul [DecidableEq V]
    (G : SimpleGraph V) (x : V → ℝ) :
    dotProduct x (G.distLapMatrix ℝ *ᵥ x) ≤ G.distLapSpectralRadius * dotProduct x x := by
  by_cases hx : x = 0; · subst hx; simp
  exact (div_le_iff₀ (Matrix.dotProduct_self_star_pos_iff.mpr hx)).mp
    (G.dotProduct_distLapMatrix_mulVec_div_le_distLapSpectralRadius hx)

/-- Rayleigh lower-bound criterion: if `x ≠ 0` and `c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.distLapMatrix ℝ *ᵥ x)`,
then `c ≤ G.distLapSpectralRadius`. -/
theorem le_distLapSpectralRadius_of_dotProduct_mulVec [DecidableEq V] (G : SimpleGraph V)
    {c : ℝ} {x : V → ℝ} (hx : x ≠ 0)
    (hc : c * dotProduct x x ≤ dotProduct x (G.distLapMatrix ℝ *ᵥ x)) :
    c ≤ G.distLapSpectralRadius :=
  ((le_div_iff₀ (Matrix.dotProduct_self_star_pos_iff.mpr hx)).mpr hc).trans
    (G.dotProduct_distLapMatrix_mulVec_div_le_distLapSpectralRadius hx)

/-- Number of distance Laplacian eigenvalues of `G` (with multiplicity) belonging to `S`. -/
noncomputable def distLapEigenvalueCount (G : SimpleGraph V) (S : Set ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.distLapEigenvalue i ∈ S).card

theorem distLapEigenvalueCount_def (G : SimpleGraph V) (S : Set ℝ) [DecidablePred (· ∈ S)] :
    G.distLapEigenvalueCount S =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.distLapEigenvalue i ∈ S).card := by
  unfold distLapEigenvalueCount; congr 1; exact Finset.filter_congr_decidable _ _ _

/-- Monotonicity of `G.distLapEigenvalueCount` in `S`. -/
theorem distLapEigenvalueCount_mono (G : SimpleGraph V) {S T : Set ℝ} (hST : S ⊆ T) :
    G.distLapEigenvalueCount S ≤ G.distLapEigenvalueCount T := by
  classical
  rw [distLapEigenvalueCount_def, distLapEigenvalueCount_def]
  exact Finset.card_le_card fun i hi ↦ by rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hST hi.2⟩

/-- Partition identity splitting all `|V|` distance Laplacian eigenvalues across `[0, b)` and
`[b, G.distLapSpectralRadius]`. -/
theorem distLapEigenvalueCount_Ico_add_Icc (G : SimpleGraph V) (b : ℝ) :
    G.distLapEigenvalueCount (Set.Ico 0 b) +
      G.distLapEigenvalueCount (Set.Icc b G.distLapSpectralRadius) = Fintype.card V := by
  classical
  rw [distLapEigenvalueCount_def, distLapEigenvalueCount_def]
  let A := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.distLapEigenvalue i ∈ Set.Ico 0 b
  let B := Finset.univ.filter fun i : Fin (Fintype.card V) ↦
    G.distLapEigenvalue i ∈ Set.Icc b G.distLapSpectralRadius
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ ha hb ↦ not_lt_of_ge hb.1 ha.2
  have hunion : A ∪ B = Finset.univ := by
    ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_Ico, Set.mem_Icc, iff_true]
    exact (lt_or_ge (G.distLapEigenvalue i) b).imp
      (fun hlt ↦ ⟨G.distLapEigenvalue_nonneg i, hlt⟩)
      (fun hge ↦ ⟨hge, G.distLapEigenvalue_le_distLapSpectralRadius i⟩)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Counting lower bound: if more than `i.1` eigenvalues lie in `[c, ∞)`, then
`c ≤ G.distLapEigenvalue i`. -/
theorem le_distLapEigenvalue_of_lt_count_Ici (G : SimpleGraph V) {c : ℝ}
    {i : Fin (Fintype.card V)} (hi : i.1 < G.distLapEigenvalueCount (Set.Ici c)) :
    c ≤ G.distLapEigenvalue i := by
  classical
  rw [distLapEigenvalueCount_def] at hi; by_contra! hlt
  have hsub : (Finset.univ.filter fun k : Fin (Fintype.card V) ↦
      G.distLapEigenvalue k ∈ Set.Ici c) ⊆ Finset.Iio i := fun k hk ↦ by
    rw [Finset.mem_filter] at hk; rw [Finset.mem_Iio]; by_contra! hle
    exact not_lt_of_ge hk.2 ((G.distLapEigenvalue_antitone hle).trans_lt hlt)
  have := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i); omega

/-- Counting upper bound: if at most `i.1` eigenvalues lie in `(c, ∞)`, then
`G.distLapEigenvalue i ≤ c`. -/
theorem distLapEigenvalue_le_of_count_Ioi_le (G : SimpleGraph V) {c : ℝ}
    {i : Fin (Fintype.card V)} (hi : G.distLapEigenvalueCount (Set.Ioi c) ≤ i.1) :
    G.distLapEigenvalue i ≤ c := by
  classical
  rw [distLapEigenvalueCount_def] at hi; by_contra! hgt
  have hsub : Finset.Iic i ⊆ (Finset.univ.filter fun k : Fin (Fintype.card V) ↦
      G.distLapEigenvalue k ∈ Set.Ioi c) := fun k hk ↦ by
    rw [Finset.mem_Iic] at hk; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ k, hgt.trans_le (G.distLapEigenvalue_antitone hk)⟩
  have := (Fin.card_Iic i).symm.trans_le (Finset.card_le_card hsub); omega

/-- Multiplicity of `μ : ℝ` in the distance Laplacian spectrum of `G`. -/
noncomputable def distLapMultiplicity (G : SimpleGraph V) (μ : ℝ) : ℕ :=
  G.distLapEigenvalueCount {μ}

theorem distLapMultiplicity_def (G : SimpleGraph V) (μ : ℝ) :
    G.distLapMultiplicity μ = G.distLapEigenvalueCount {μ} := rfl

/-- Multiplicity of `μ ∈ S` is bounded above by `G.distLapEigenvalueCount S`. -/
theorem distLapMultiplicity_le_distLapEigenvalueCount (G : SimpleGraph V) {μ : ℝ} {S : Set ℝ}
    (hμ : μ ∈ S) : G.distLapMultiplicity μ ≤ G.distLapEigenvalueCount S :=
  G.distLapEigenvalueCount_mono (Set.singleton_subset_iff.mpr hμ)

/-- Exact eigenspace dimension bridge: the `μ`-eigenspace of `G.distLapMatrix ℝ` has dimension
`G.distLapMultiplicity μ`. -/
theorem finrank_ker_distLapMatrix_sub_smul [DecidableEq V] (G : SimpleGraph V) (μ : ℝ) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (G.distLapMatrix ℝ) - μ • LinearMap.id)) =
      G.distLapMultiplicity μ := by
  classical
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := (G.distLapMatrix ℝ).toEuclideanLin
  have hT : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_distLapMatrix ℝ)
  have hn : Module.finrank ℝ (EuclideanSpace ℝ V) = Fintype.card V := finrank_euclideanSpace
  let b := hT.eigenvectorBasis hn
  let e : (V → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ V := (EuclideanSpace.equiv V ℝ).symm.toLinearEquiv
  let s : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ G.distLapEigenvalue i = μ
  have heig : ∀ i, T (b i) = G.distLapEigenvalue i • b i := fun i ↦ by
    rw [distLapEigenvalue_def]; exact hT.apply_eigenvectorBasis hn i
  have hmap : LinearMap.ker (Matrix.toLin' (G.distLapMatrix ℝ) - μ • LinearMap.id) =
      (b.spanIndices ↑s).map e.symm.toLinearMap := by
    ext x; have hTe : T (e x) = e (G.distLapMatrix ℝ *ᵥ x) := rfl
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero, ← e.injective.eq_iff, map_smul, ← hTe, Submodule.mem_map]
    refine ⟨fun hx ↦ ⟨e x, b.mem_spanIndices_iff.mpr fun i hi ↦ ?_, e.symm_apply_apply x⟩, ?_⟩
    · have hci := b.repr_apply_of_eigenbasis T heig (e x) i
      rw [hx, map_smul, PiLp.smul_apply, smul_eq_mul] at hci
      have hne : G.distLapEigenvalue i ≠ μ := by simpa [s] using hi
      exact (mul_eq_zero.mp (by linarith : (G.distLapEigenvalue i - μ) * b.repr (e x) i = 0)
        ).resolve_left (sub_ne_zero.mpr hne)
    · rintro ⟨y, hy, rfl⟩
      change T (e (e.symm y)) = μ • e (e.symm y); rw [e.apply_symm_apply]
      refine b.repr.injective (by
        ext i; rw [b.repr_apply_of_eigenbasis T heig y i, map_smul, PiLp.smul_apply, smul_eq_mul]
        by_cases hi : i ∈ (↑s : Set (Fin (Fintype.card V)))
        · rw [show G.distLapEigenvalue i = μ by simpa [s] using hi]
        · rw [b.mem_spanIndices_iff.mp hy i hi, mul_zero, mul_zero])
  rw [hmap, (Submodule.equivMapOfInjective e.symm.toLinearMap e.symm.injective _).symm.finrank_eq,
    b.finrank_spanIndices s, distLapMultiplicity_def, distLapEigenvalueCount_def]; rfl

/-- Any subspace `W` of `μ`-eigenvectors of `G.distLapMatrix ℝ` has dimension at most
`G.distLapMultiplicity μ`. -/
theorem finrank_le_distLapMultiplicity_of_mulVec_eq_smul [DecidableEq V] (G : SimpleGraph V)
    {μ : ℝ} (W : Submodule ℝ (V → ℝ)) (hW : ∀ x ∈ W, G.distLapMatrix ℝ *ᵥ x = μ • x) :
    Module.finrank ℝ W ≤ G.distLapMultiplicity μ := by
  rw [← G.finrank_ker_distLapMatrix_sub_smul μ]; refine Submodule.finrank_mono fun x hx ↦ ?_
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]; exact hW x hx

/-- Graph-isomorphism invariance of `SimpleGraph.distLapEigenvalue`. -/
theorem Iso.distLapEigenvalue_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (i : Fin (Fintype.card W)) :
    H.distLapEigenvalue i =
      G.distLapEigenvalue (Fin.cast (Fintype.card_congr e.toEquiv).symm i) := by
  classical
  rw [distLapEigenvalue_def, distLapEigenvalue_def,
    ← (H.isHermitian_distLapMatrix ℝ).eigenvaluesInc_rev_eq_eigenvalues₀,
    ← (G.isHermitian_distLapMatrix ℝ).eigenvaluesInc_rev_eq_eigenvalues₀,
    Matrix.IsHermitian.eigenvaluesInc_congr (e.reindex_distLapMatrix ℝ).symm
      (H.isHermitian_distLapMatrix ℝ) ((G.isHermitian_distLapMatrix ℝ).reindex (e : V ≃ W)),
    (G.isHermitian_distLapMatrix ℝ).eigenvaluesInc_reindex (e : V ≃ W) i.rev]
  congr 1; exact Fin.ext (by simp [Fin.val_rev, Fintype.card_congr e.toEquiv])

/-- Graph-isomorphism invariance of `SimpleGraph.distLapSpectralRadius`. -/
theorem Iso.distLapSpectralRadius_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.distLapSpectralRadius = H.distLapSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [distLapSpectralRadius_isEmpty, distLapSpectralRadius_isEmpty]
  · have : Nonempty W := hV.map e
    rw [G.distLapSpectralRadius_eq_distLapEigenvalue_zero,
      H.distLapSpectralRadius_eq_distLapEigenvalue_zero, e.distLapEigenvalue_eq]; congr 1

/-- Graph-isomorphism invariance of `SimpleGraph.distLapEigenvalueCount`. -/
theorem Iso.distLapEigenvalueCount_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (S : Set ℝ) :
    G.distLapEigenvalueCount S = H.distLapEigenvalueCount S := by
  classical
  rw [distLapEigenvalueCount_def, distLapEigenvalueCount_def]
  let f : Fin (Fintype.card W) ≃ Fin (Fintype.card V) :=
    finCongr (Fintype.card_congr e.toEquiv).symm
  refine (Finset.card_bij (fun j _ ↦ f j) ?_ (fun _ _ _ _ h ↦ f.injective h) ?_).symm
  · intro j hj; rw [Finset.mem_filter] at hj ⊢; refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [f, finCongr_apply, e.distLapEigenvalue_eq j] using hj.2
  · intro i hi; refine ⟨f.symm i, ?_, f.apply_symm_apply i⟩
    rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, ?_⟩
    have h := e.distLapEigenvalue_eq (f.symm i)
    change H.distLapEigenvalue (f.symm i) = G.distLapEigenvalue (f (f.symm i)) at h
    rw [f.apply_symm_apply] at h; exact h.symm ▸ hi.2

/-- Graph-isomorphism invariance of `SimpleGraph.distLapMultiplicity`. -/
theorem Iso.distLapMultiplicity_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (μ : ℝ) :
    G.distLapMultiplicity μ = H.distLapMultiplicity μ := e.distLapEigenvalueCount_eq {μ}

end EigenvaluesAndMultiplicity

/-! ### 2. Spanning-Subgraph and Edge-Deletion Monotonicity -/

section Monotonicity
variable {V : Type*} [Fintype V]

/-- Adding edges to a connected graph `G` (`G ≤ H`) decreases or preserves every sorted distance
Laplacian eigenvalue. -/
theorem Connected.distLapEigenvalue_le_of_le {G H : SimpleGraph V} (hGH : G ≤ H)
    (hG : G.Connected) (i : Fin (Fintype.card V)) :
    H.distLapEigenvalue i ≤ G.distLapEigenvalue i := by
  classical
  have hdist : ∀ u v : V, H.dist u v ≤ G.dist u v := fun u v ↦ by
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    exact (H.dist_le (p.mapLe hGH)).trans_eq (by rw [Walk.length_mapLe, hp])
  rw [distLapEigenvalue_def, distLapEigenvalue_def]
  refine LinearMap.IsSymmetric.eigenvalue_mono
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (H.isHermitian_distLapMatrix ℝ))
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_distLapMatrix ℝ))
    finrank_euclideanSpace (fun y ↦ ?_) i
  rw [real_inner_toEuclideanLin_eq_dotProduct, real_inner_toEuclideanLin_eq_dotProduct,
    H.dotProduct_distLapMatrix_mulVec_eq_half_sum, G.dotProduct_distLapMatrix_mulVec_eq_half_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdist u v)) (sq_nonneg _)) (by positivity)

/-- Adding edges to a connected graph decreases or preserves `distLapSpectralRadius`. -/
theorem Connected.distLapSpectralRadius_le_of_le {G H : SimpleGraph V} (hGH : G ≤ H)
    (hG : G.Connected) : H.distLapSpectralRadius ≤ G.distLapSpectralRadius := by
  have : Nonempty V := hG.nonempty
  rw [H.distLapSpectralRadius_eq_distLapEigenvalue_zero,
    G.distLapSpectralRadius_eq_distLapEigenvalue_zero]
  exact hG.distLapEigenvalue_le_of_le hGH _

/-- Deleting edges while preserving connectivity increases or preserves every sorted distance
Laplacian eigenvalue. -/
theorem Connected.distLapEigenvalue_le_deleteEdges {G : SimpleGraph V} (s : Set (Sym2 V))
    (hconn : (G.deleteEdges s).Connected) (i : Fin (Fintype.card V)) :
    G.distLapEigenvalue i ≤ (G.deleteEdges s).distLapEigenvalue i :=
  hconn.distLapEigenvalue_le_of_le (G.deleteEdges_le s) i

/-- Deleting edges while preserving connectivity increases or preserves `distLapSpectralRadius`. -/
theorem Connected.distLapSpectralRadius_le_deleteEdges {G : SimpleGraph V} (s : Set (Sym2 V))
    (hconn : (G.deleteEdges s).Connected) :
    G.distLapSpectralRadius ≤ (G.deleteEdges s).distLapSpectralRadius :=
  hconn.distLapSpectralRadius_le_of_le (G.deleteEdges_le s)

end Monotonicity

/-! ### 3. Complement Component Multiplicity of `|V|` -/

section ComplementMultiplicity
variable {V : Type*} [Fintype V]

/-- Exact quadratic-form shift identity at `|V|` on zero-sum vectors `x : V → ℝ`. -/
theorem two_mul_dotProduct_distLapMatrix_sub_card_mul [DecidableEq V] (G : SimpleGraph V)
    {x : V → ℝ} (hx : ∑ v : V, x v = 0) :
    2 * (dotProduct x (G.distLapMatrix ℝ *ᵥ x) - (Fintype.card V : ℝ) * dotProduct x x) =
      ∑ u : V, ∑ v : V, (if u = v then 0 else ((G.dist u v : ℝ) - 1)) * (x u - x v) ^ 2 := by
  have hsq : ∑ u : V, ∑ v : V, (x u - x v) ^ 2 = 2 * (Fintype.card V : ℝ) * dotProduct x x := by
    have hexp : ∑ u : V, ∑ v : V, (x u - x v) ^ 2 =
        ∑ u : V, ((Fintype.card V : ℝ) * x u ^ 2 - 2 * x u * (∑ v : V, x v) +
          ∑ v : V, x v ^ 2) := Finset.sum_congr rfl fun u _ ↦ by
      have h1 : ∑ v : V, (x u - x v) ^ 2 =
          (∑ _v : V, x u ^ 2) - (∑ v : V, 2 * x u * x v) + ∑ v : V, x v ^ 2 := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hexp, hx]; simp only [mul_zero, sub_zero, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dotProduct]
    rw [show ∑ u : V, x u ^ 2 = ∑ u : V, x u * x u from Finset.sum_congr rfl fun _ _ ↦ sq _]; ring
  rw [mul_sub, G.two_mul_dotProduct_distLapMatrix_mulVec, ← mul_assoc, ← hsq,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u = v <;> simp [huv]; ring

/-- On any connected graph `G`, `|V| * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.distLapMatrix ℝ *ᵥ x)` when
`∑ v, x v = 0`. -/
theorem Connected.card_mul_dotProduct_le_dotProduct_distLapMatrix_mulVec [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {x : V → ℝ} (hx : ∑ v : V, x v = 0) :
    (Fintype.card V : ℝ) * dotProduct x x ≤ dotProduct x (G.distLapMatrix ℝ *ᵥ x) := by
  have hid := G.two_mul_dotProduct_distLapMatrix_sub_card_mul hx
  have hnn : 0 ≤ ∑ u : V, ∑ v : V,
      (if u = v then 0 else ((G.dist u v : ℝ) - 1)) * (x u - x v) ^ 2 :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
      by_cases huv : u = v; · simp [huv]
      simp only [huv, ↓reduceIte]
      exact mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr (hG.pos_dist_of_ne huv))) (sq_nonneg _)
  linarith

/-- Every non-last distance Laplacian eigenvalue of a connected finite graph is at least `|V|`. -/
theorem Connected.card_le_distLapEigenvalue_of_lt_last {G : SimpleGraph V} (hG : G.Connected)
    (i : Fin (Fintype.card V)) (hi : i.1 + 1 < Fintype.card V) :
    (Fintype.card V : ℝ) ≤ G.distLapEigenvalue i := by
  classical
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := (G.distLapMatrix ℝ).toEuclideanLin
  have hT : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_distLapMatrix ℝ)
  have hn : Module.finrank ℝ (EuclideanSpace ℝ V) = Fintype.card V := finrank_euclideanSpace
  let σ : EuclideanSpace ℝ V →ₗ[ℝ] ℝ :=
    { toFun y := ∑ v : V, y.ofLp v, map_add' _ _ := Finset.sum_add_distrib
      map_smul' _ _ := by simp [Finset.mul_sum] }
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by
    have h1 : σ (WithLp.toLp 2 fun _ : V ↦ (1 : ℝ)) = 0 := by rw [h0]; rfl
    exact (Nat.cast_pos.mpr (by omega : 0 < Fintype.card V)).ne'
      ((by simp [σ] : σ _ = (Fintype.card V : ℝ)).symm.trans h1)
  obtain ⟨y, hyU, hy1, hyle⟩ := hT.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank hn i
    (LinearMap.ker σ) (by rw [finrank_ker_of_ne_zero hσ_ne, hn]; omega)
  change ∑ v : V, y.ofLp v = 0 at hyU
  have hnorm : dotProduct y.ofLp y.ofLp = 1 := by
    have hsq : ‖y‖ ^ 2 = 1 := by rw [hy1, one_pow]
    rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq
  have hlow := hG.card_mul_dotProduct_le_dotProduct_distLapMatrix_mulVec hyU
  rw [hnorm, mul_one, ← real_inner_toEuclideanLin_eq_dotProduct] at hlow
  rw [distLapEigenvalue_def]; exact hlow.trans hyle

private lemma Connected.distLapMatrix_mulVec_eq_card_smul_iff [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (x : V → ℝ) :
    G.distLapMatrix ℝ *ᵥ x = (Fintype.card V : ℝ) • x ↔
      (∑ v : V, x v = 0) ∧ ∀ u v : V, Gᶜ.Adj u v → x u = x v := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx_sum, hx_compl⟩ ↦ ?_⟩
  · have hsum0 : ∑ v : V, x v = 0 := by
      have h0 := G.sum_distLapMatrix_mulVec_eq_zero x; rw [hx] at h0
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h0
      have : Nonempty V := hG.nonempty
      exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    refine ⟨hsum0, fun u v hadj ↦ ?_⟩; rw [compl_adj] at hadj
    have hid := G.two_mul_dotProduct_distLapMatrix_sub_card_mul hsum0
    rw [hx, dotProduct_smul, smul_eq_mul, sub_self, mul_zero] at hid
    have hnn : ∀ a b : V, 0 ≤ (if a = b then 0 else ((G.dist a b : ℝ) - 1)) * (x a - x b) ^ 2 :=
      fun a b ↦ by
        by_cases hab : a = b; · simp [hab]
        simp only [hab, ↓reduceIte]
        exact mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr (hG.pos_dist_of_ne hab)))
          (sq_nonneg _)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hnn u b).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hnn a b).mp
        hid.symm u (Finset.mem_univ u)) v (Finset.mem_univ v)
    simp only [hadj.1, ↓reduceIte] at hterm
    have hd2 : 2 ≤ G.dist u v := by
      have := hG.pos_dist_of_ne hadj.1
      have : G.dist u v ≠ 1 := fun h1 ↦ hadj.2 (dist_eq_one_iff_adj.mp h1); omega
    have hpos : (0 : ℝ) < (G.dist u v : ℝ) - 1 := by
      have : (2 : ℝ) ≤ G.dist u v := Nat.ofNat_le_cast.mpr hd2; linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hpos.ne'))
  · ext v; rw [G.distLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ u : V, (G.dist u v : ℝ) * (x v - x u) = x v - x u := fun u ↦ by
      by_cases huv : u = v; · subst huv; simp
      by_cases hadj : G.Adj u v
      · rw [dist_eq_one_iff_adj.mpr hadj, Nat.cast_one, one_mul]
      · rw [hx_compl u v ((compl_adj G u v).mpr ⟨huv, hadj⟩), sub_self, mul_zero]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hx_sum, sub_zero]

/-- For any connected finite graph `G`, `G.distLapMultiplicity |V| = Nat.card \pi_0(G^c) - 1`. -/
theorem Connected.distLapMultiplicity_card_eq_natCard_compl_components_sub_one
    {G : SimpleGraph V} (hG : G.Connected) :
    G.distLapMultiplicity (Fintype.card V : ℝ) = Nat.card Gᶜ.ConnectedComponent - 1 := by
  classical
  rw [← G.finrank_ker_distLapMatrix_sub_smul (Fintype.card V : ℝ), Nat.card_eq_fintype_card]
  let pull : (Gᶜ.ConnectedComponent → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun f v := f (Gᶜ.connectedComponentMk v), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hpull_inj : Function.Injective pull := fun _ _ hf ↦ funext fun c ↦ by
    obtain ⟨v, rfl⟩ := c.exists_rep; exact congrFun hf v
  let φ : (Gᶜ.ConnectedComponent → ℝ) →ₗ[ℝ] ℝ :=
    { toFun f := ∑ v : V, f (Gᶜ.connectedComponentMk v), map_add' _ _ := Finset.sum_add_distrib
      map_smul' _ _ := by simp [Finset.mul_sum] }
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have h1 : φ (fun _ ↦ 1) = 0 := by rw [h0]; rfl
    have : Nonempty V := hG.nonempty
    exact (Nat.cast_pos.mpr Fintype.card_pos).ne'
      ((by simp [φ] : φ (fun _ ↦ 1) = (Fintype.card V : ℝ)).symm.trans h1)
  have hker_eq :
      LinearMap.ker (Matrix.toLin' (G.distLapMatrix ℝ) - (Fintype.card V : ℝ) • LinearMap.id) =
        (LinearMap.ker φ).map pull := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero, hG.distLapMatrix_mulVec_eq_card_smul_iff, Submodule.mem_map]
    refine ⟨fun ⟨hsum, hadj⟩ ↦ ?_, fun ⟨f, hf, hfx⟩ ↦
      ⟨hfx ▸ hf, fun u v h ↦ hfx ▸ congrArg f (ConnectedComponent.sound h.reachable)⟩⟩
    have hwalk : ∀ {u v : V}, Gᶜ.Walk u v → x u = x v := fun p ↦ by
      induction p with | nil => rfl | cons h _ ih => exact (hadj _ _ h).trans ih
    exact ⟨Quot.lift x (fun _ _ ⟨p⟩ ↦ hwalk p), hsum, rfl⟩
  rw [hker_eq, (Submodule.equivMapOfInjective pull hpull_inj (LinearMap.ker φ)).symm.finrank_eq,
    finrank_ker_of_ne_zero hφ_ne, Module.finrank_pi]

/-- For any connected finite graph `G`,
`G.distLapMultiplicity |V| = Fintype.card Gᶜ.ConnectedComponent - 1`. -/
theorem Connected.distLapMultiplicity_card_eq_compl_components_sub_one {G : SimpleGraph V}
    [Fintype Gᶜ.ConnectedComponent] (hG : G.Connected) :
    G.distLapMultiplicity (Fintype.card V : ℝ) = Fintype.card Gᶜ.ConnectedComponent - 1 := by
  rw [hG.distLapMultiplicity_card_eq_natCard_compl_components_sub_one, Nat.card_eq_fintype_card]

end ComplementMultiplicity

/-! ### 4. Clique Twins and Independent-Set Twins -/

section TwinsMetric
variable {V : Type*}

private def twinSwapIso {G : SimpleGraph V} {u w : V} [DecidableEq V]
    (hswap : ∀ b : V, b ≠ u → b ≠ w → (G.Adj u b ↔ G.Adj w b)) : G ≃g G where
  toEquiv := Equiv.swap u w
  map_rel_iff' := by
    suffices hdir : ∀ a b, G.Adj a b → G.Adj (Equiv.swap u w a) (Equiv.swap u w b) from
      fun {a b} ↦ ⟨fun h ↦ by simpa using hdir _ _ h, hdir a b⟩
    have hleft : ∀ b, G.Adj u b → G.Adj (Equiv.swap u w u) (Equiv.swap u w b) := fun b h ↦ by
      rw [Equiv.swap_apply_left]; rcases eq_or_ne b w with rfl | hbw
      · rw [Equiv.swap_apply_right]; exact h.symm
      · rw [Equiv.swap_apply_of_ne_of_ne h.ne.symm hbw]; exact (hswap b h.ne.symm hbw).mp h
    have hright : ∀ b, G.Adj w b → G.Adj (Equiv.swap u w w) (Equiv.swap u w b) := fun b h ↦ by
      rw [Equiv.swap_apply_right]; rcases eq_or_ne b u with rfl | hbu
      · rw [Equiv.swap_apply_left]; exact h.symm
      · rw [Equiv.swap_apply_of_ne_of_ne hbu h.ne.symm]; exact (hswap b hbu h.ne.symm).mpr h
    intro a b hab
    rcases eq_or_ne a u with rfl | hau; · exact hleft b hab
    rcases eq_or_ne a w with rfl | haw; · exact hright b hab
    rcases eq_or_ne b u with rfl | hbu; · exact (hleft a hab.symm).symm
    rcases eq_or_ne b w with rfl | hbw; · exact (hright a hab.symm).symm
    rwa [Equiv.swap_apply_of_ne_of_ne hau haw, Equiv.swap_apply_of_ne_of_ne hbu hbw]

private lemma twinSwapIso_dist_eq_of_notMem {G : SimpleGraph V} {S : Finset V} {u v z : V}
    (hswap : ∀ b : V, b ≠ u → b ≠ v → (G.Adj u b ↔ G.Adj v b))
    (hz : z ∉ S) (hu : u ∈ S) (hv : v ∈ S) : G.dist z u = G.dist z v := by
  classical
  have h := (twinSwapIso hswap).dist_eq z u
  change G.dist (Equiv.swap u v z) (Equiv.swap u v u) = G.dist z u at h
  rw [Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hz hu) (by rintro rfl; exact hz hv),
    Equiv.swap_apply_left] at h; exact h.symm

private lemma isClique_twins_swap_adj {G : SimpleGraph V} {H : Finset V}
    (hH : G.IsClique (H : Set V))
    (htwin : ∀ u ∈ H, ∀ w ∈ H, G.neighborSet u \ (H : Set V) = G.neighborSet w \ (H : Set V))
    {u w : V} (hu : u ∈ H) (hw : w ∈ H) (b : V) (hbu : b ≠ u) (hbw : b ≠ w) :
    G.Adj u b ↔ G.Adj w b := by
  by_cases hbH : b ∈ H
  · exact iff_of_true (hH hu hbH hbu.symm) (hH hw hbH hbw.symm)
  · simpa [Set.mem_sdiff, mem_neighborSet, hbH] using Set.ext_iff.mp (htwin u hu w hw) b

/-- In a connected graph `G`, distinct independent twins lie at shortest-path distance `2`. -/
theorem Connected.dist_eq_two_of_isIndepSet_twins {G : SimpleGraph V} (hG : G.Connected)
    {M : Finset V} (hM : G.IsIndepSet (M : Set V))
    (htwin : ∀ u ∈ M, ∀ w ∈ M, G.neighborSet u = G.neighborSet w)
    {u w : V} (hu : u ∈ M) (hw : w ∈ M) (hne : u ≠ w) : G.dist u w = 2 := by
  obtain ⟨p⟩ := hG u w
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ =>
    rename_i y _
    have hyw : G.Adj w y := by
      have hy : y ∈ G.neighborSet u := hadj; rwa [htwin u hu w hw] at hy
    have hle : G.dist u w ≤ 2 := dist_le (Walk.cons hadj (Walk.cons hyw.symm Walk.nil))
    have := hG.pos_dist_of_ne hne
    have : G.dist u w ≠ 1 := fun h1 ↦ hM hu hw hne (dist_eq_one_iff_adj.mp h1); omega

end TwinsMetric

section TwinsSpectrum
variable {V : Type*} [Fintype V]

private lemma sum_card_sub_one_le_multiplicity_of_disjoint_twins {ι : Type*} [Fintype ι]
    (G : SimpleGraph V) (S : ι → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hne : ∀ i, (S i).Nonempty) (d : ℕ) (μ : ℝ)
    (htr : ∀ i, ∀ z ∈ S i, (G.transmission z : ℝ) + d = μ)
    (hout : ∀ i, ∀ z ∉ S i, ∃ c : ℝ, ∀ u ∈ S i, (G.dist z u : ℝ) = c)
    (hin : ∀ i, ∀ z ∈ S i, ∀ u ∈ S i, z ≠ u → G.dist z u = d) :
    ∑ i : ι, ((S i).card - 1) ≤ G.distLapMultiplicity μ := by
  classical
  let σ : ∀ i : ι, (S i → ℝ) →ₗ[ℝ] ℝ := fun i ↦
    { toFun g := ∑ u : S i, g u, map_add' _ _ := Finset.sum_add_distrib
      map_smul' _ _ := by simp [Finset.mul_sum] }
  have hσ_ne : ∀ i : ι, σ i ≠ 0 := fun i h0 ↦ by
    have h1 : σ i (fun _ ↦ 1) = 0 := by rw [h0]; rfl
    exact (Nat.cast_pos.mpr (Finset.card_pos.mpr (hne i))).ne'
      ((by simp [σ] : σ i (fun _ ↦ 1) = ((S i).card : ℝ)).symm.trans h1)
  let E := ∀ i : ι, LinearMap.ker (σ i)
  have hEdim : Module.finrank ℝ E = ∑ i : ι, ((S i).card - 1) := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ (finrank_ker_of_ne_zero (hσ_ne i)).trans
      (by rw [Module.finrank_pi, Fintype.card_coe])
  let single : ∀ i : ι, (S i → ℝ) →ₗ[ℝ] (V → ℝ) := fun i ↦
    { toFun g z := if hz : z ∈ S i then g ⟨z, hz⟩ else 0
      map_add' _ _ := by ext z; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' _ _ := by ext z; simp only [Pi.smul_apply]; split_ifs <;> simp }
  let emb : E →ₗ[ℝ] (V → ℝ) :=
    ∑ i : ι, (single i).comp ((Submodule.subtype (LinearMap.ker (σ i))).comp (LinearMap.proj i))
  have hemb_apply : ∀ f : E, emb f = ∑ i : ι, single i (f i).1 := fun f ↦ by
    simp only [emb, LinearMap.sum_apply, LinearMap.comp_apply, Submodule.coe_subtype]; rfl
  have hemb_inj : Function.Injective emb := fun f₁ f₂ hf ↦ funext fun i ↦ Subtype.ext <|
    funext fun u ↦ by
      have h := congrFun ((hemb_apply f₁).symm.trans (hf.trans (hemb_apply f₂))) u.1
      simp only [Finset.sum_apply] at h
      have single_val : ∀ f : E, ∑ j : ι, single j (f j).1 u.1 = (f i).1 u := fun f ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_zero fun j hj ↦ ?_,
          add_zero]
        · simp [single, u.2]
        · simp [single, Finset.disjoint_left.mp (hdisj (Finset.ne_of_mem_erase hj).symm) u.2]
      rwa [single_val f₁, single_val f₂] at h
  rw [← (LinearMap.finrank_range_of_inj hemb_inj).trans hEdim]
  refine G.finrank_le_distLapMultiplicity_of_mulVec_eq_smul (LinearMap.range emb) ?_
  rintro _ ⟨f, rfl⟩; rw [hemb_apply f, Matrix.mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsumS : ∑ u ∈ S i, single i (f i).1 u = 0 := by
    refine (?_ : _ = ∑ u : S i, (f i).1 u).trans (f i).2
    rw [← Finset.sum_coe_sort (S i)]; exact Finset.sum_congr rfl fun u _ ↦ by simp [single, u.2]
  have hsupp : ∀ u ∉ S i, single i (f i).1 u = 0 := fun u hu ↦ by simp [single, hu]
  ext z; rw [G.distLapMatrix_mulVec_apply_split, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_subset (Finset.subset_univ (S i)) (fun u _ hu ↦ by rw [hsupp u hu, mul_zero]),
    Finset.sum_congr rfl fun u _ ↦ by rw [G.dist_comm (u := u) (v := z)]]
  by_cases hz : z ∈ S i
  · rw [← htr i z hz, ← Finset.add_sum_erase _ _ hz, dist_self, Nat.cast_zero, zero_mul, zero_add]
    have heq : ∑ u ∈ (S i).erase z, (G.dist z u : ℝ) * single i (f i).1 u =
        (d : ℝ) * ∑ u ∈ (S i).erase z, single i (f i).1 u := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [hin i z hz u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu).symm]
    have h0 := hsumS; rw [← Finset.add_sum_erase _ _ hz] at h0
    rw [heq, show ∑ u ∈ (S i).erase z, single i (f i).1 u = -single i (f i).1 z by linarith]; ring
  · obtain ⟨c, hc⟩ := hout i z hz
    rw [hsupp z hz, mul_zero, mul_zero, zero_sub, neg_eq_zero,
      show ∑ u ∈ S i, (G.dist z u : ℝ) * single i (f i).1 u = c * ∑ u ∈ S i, single i (f i).1 u by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u hu ↦ by rw [hc u hu],
      hsumS, mul_zero]

/-- Clique twins have equal vertex transmissions. -/
theorem transmission_eq_of_isClique_twins (G : SimpleGraph V) {H : Finset V}
    (hH : G.IsClique (H : Set V))
    (htwin : ∀ u ∈ H, ∀ w ∈ H, G.neighborSet u \ (H : Set V) = G.neighborSet w \ (H : Set V))
    {u w : V} (hu : u ∈ H) (hw : w ∈ H) : G.transmission u = G.transmission w := by
  classical
  have h := (twinSwapIso (isClique_twins_swap_adj hH htwin hu hw)).transmission_eq u
  change G.transmission (Equiv.swap u w u) = G.transmission u at h
  rw [Equiv.swap_apply_left] at h; exact h.symm

/-- Clique-twin multiplicity bound: for `v ∈ H`,
`H.card - 1 ≤ G.distLapMultiplicity (G.transmission v + 1)`. -/
theorem card_sub_one_le_distLapMultiplicity_of_isClique_twins (G : SimpleGraph V) {H : Finset V}
    (hH : G.IsClique (H : Set V))
    (htwin : ∀ u ∈ H, ∀ w ∈ H, G.neighborSet u \ (H : Set V) = G.neighborSet w \ (H : Set V))
    {v : V} (hv : v ∈ H) :
    H.card - 1 ≤ G.distLapMultiplicity ((G.transmission v : ℝ) + 1) := by
  simpa using sum_card_sub_one_le_multiplicity_of_disjoint_twins (ι := Unit) G (fun _ ↦ H)
    (fun _ _ h ↦ absurd (Subsingleton.elim _ _) h) (fun _ ↦ ⟨v, hv⟩) 1
    ((G.transmission v : ℝ) + 1)
    (fun _ u hu ↦ by rw [G.transmission_eq_of_isClique_twins hH htwin hu hv, Nat.cast_one])
    (fun _ z hz ↦ ⟨G.dist z v, fun u hu ↦ by
      rw [twinSwapIso_dist_eq_of_notMem (isClique_twins_swap_adj hH htwin hu hv) hz hu hv]⟩)
    (fun _ _ hz _ hu hne ↦ dist_eq_one_iff_adj.mpr (hH hz hu hne))

/-- `Finset` neighborhood formulation of `SimpleGraph.transmission_eq_of_isClique_twins`. -/
theorem transmission_eq_of_isClique_neighborFinset [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H : Finset V} (hH : G.IsClique (H : Set V))
    (htwin : ∀ u ∈ H, ∀ w ∈ H, G.neighborFinset u \ H = G.neighborFinset w \ H)
    {u w : V} (hu : u ∈ H) (hw : w ∈ H) : G.transmission u = G.transmission w :=
  G.transmission_eq_of_isClique_twins hH (fun a ha b hb ↦ by
    simpa only [Finset.coe_sdiff, coe_neighborFinset] using
      congrArg (SetLike.coe : Finset V → Set V) (htwin a ha b hb)) hu hw

/-- `Finset` neighborhood formulation of
`SimpleGraph.card_sub_one_le_distLapMultiplicity_of_isClique_twins`. -/
theorem card_sub_one_le_distLapMultiplicity_of_isClique_neighborFinset [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : Finset V} (hH : G.IsClique (H : Set V))
    (htwin : ∀ u ∈ H, ∀ w ∈ H, G.neighborFinset u \ H = G.neighborFinset w \ H)
    {v : V} (hv : v ∈ H) :
    H.card - 1 ≤ G.distLapMultiplicity ((G.transmission v : ℝ) + 1) :=
  G.card_sub_one_le_distLapMultiplicity_of_isClique_twins hH (fun a ha b hb ↦ by
    simpa only [Finset.coe_sdiff, coe_neighborFinset] using
      congrArg (SetLike.coe : Finset V → Set V) (htwin a ha b hb)) hv

/-- Independent twins (`G.neighborSet u = G.neighborSet w`) have equal vertex transmissions. -/
theorem transmission_eq_of_isIndepSet_twins (G : SimpleGraph V) {M : Finset V}
    (htwin : ∀ u ∈ M, ∀ w ∈ M, G.neighborSet u = G.neighborSet w)
    {u w : V} (hu : u ∈ M) (hw : w ∈ M) : G.transmission u = G.transmission w := by
  classical
  have h := (twinSwapIso (G := G) (u := u) (w := w) fun b _ _ ↦ by
    simpa [mem_neighborSet] using Set.ext_iff.mp (htwin u hu w hw) b).transmission_eq u
  change G.transmission (Equiv.swap u w u) = G.transmission u at h
  rw [Equiv.swap_apply_left] at h; exact h.symm

/-- Independent-twin multiplicity bound: in a connected graph `G`, for `v ∈ M`,
`M.card - 1 ≤ G.distLapMultiplicity (G.transmission v + 2)`. -/
theorem Connected.card_sub_one_le_distLapMultiplicity_of_isIndepSet_twins {G : SimpleGraph V}
    (hG : G.Connected) {M : Finset V} (hM : G.IsIndepSet (M : Set V))
    (htwin : ∀ u ∈ M, ∀ w ∈ M, G.neighborSet u = G.neighborSet w)
    {v : V} (hv : v ∈ M) :
    M.card - 1 ≤ G.distLapMultiplicity ((G.transmission v : ℝ) + 2) := by
  simpa using sum_card_sub_one_le_multiplicity_of_disjoint_twins (ι := Unit) G (fun _ ↦ M)
    (fun _ _ h ↦ absurd (Subsingleton.elim _ _) h) (fun _ ↦ ⟨v, hv⟩) 2
    ((G.transmission v : ℝ) + 2)
    (fun _ u hu ↦ by rw [G.transmission_eq_of_isIndepSet_twins htwin hu hv, Nat.cast_ofNat])
    (fun _ z hz ↦ ⟨G.dist z v, fun u hu ↦ by
      rw [twinSwapIso_dist_eq_of_notMem (fun b _ _ ↦ by
        simpa [mem_neighborSet] using Set.ext_iff.mp (htwin u hu v hv) b) hz hu hv]⟩)
    (fun _ _ hz _ hu hne ↦ hG.dist_eq_two_of_isIndepSet_twins hM htwin hz hu hne)

/-- `Finset` neighborhood formulation of
`SimpleGraph.Connected.card_sub_one_le_distLapMultiplicity_of_isIndepSet_twins`. -/
theorem Connected.card_sub_one_le_distLapMultiplicity_of_isIndepSet_neighborFinset
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {M : Finset V}
    (hM : G.IsIndepSet (M : Set V))
    (htwin : ∀ u ∈ M, ∀ w ∈ M, G.neighborFinset u = G.neighborFinset w)
    {v : V} (hv : v ∈ M) :
    M.card - 1 ≤ G.distLapMultiplicity ((G.transmission v : ℝ) + 2) :=
  hG.card_sub_one_le_distLapMultiplicity_of_isIndepSet_twins hM (fun a ha b hb ↦ by
    simpa only [coe_neighborFinset] using
      congrArg (SetLike.coe : Finset V → Set V) (htwin a ha b hb)) hv

end TwinsSpectrum

/-! ### 5. Complete Multipartite Distance Laplacian Spectrum -/

section CompleteMultipartite

private lemma exists_ne_fin {t : ℕ} (ht : 2 ≤ t) (j : Fin t) : ∃ k : Fin t, k ≠ j := by
  by_cases hj : j.1 = 0
  · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h ↦ hj (congrArg Fin.val h).symm⟩

/-- A complete multipartite graph with `2 ≤ t` nonempty parts is connected. -/
theorem connected_completeMultipartiteGraphFin {t : ℕ} {p : Fin t → ℕ} (ht : 2 ≤ t)
    (hp : ∀ j, 1 ≤ p j) : (completeMultipartiteGraphFin p).Connected := by
  have : Nonempty (Σ r : Fin t, Fin (p r)) := ⟨⟨⟨0, by omega⟩, ⟨0, hp _⟩⟩⟩
  refine Connected.mk fun u v ↦ ?_
  by_cases h : u.1 = v.1
  · obtain ⟨k, hk⟩ := exists_ne_fin ht u.1
    have huw : (completeMultipartiteGraphFin p).Adj u ⟨k, ⟨0, hp k⟩⟩ := hk.symm
    have hwv : (completeMultipartiteGraphFin p).Adj ⟨k, ⟨0, hp k⟩⟩ v := by
      rw [completeMultipartiteGraphFin_adj, ← h]; exact hk
    exact huw.reachable.trans hwv.reachable
  · exact (completeMultipartiteGraphFin_adj.mpr h).reachable

/-- Connectivity characterization of `completeMultipartiteGraphFin p` when `∀ j, 1 ≤ p j`. -/
theorem connected_completeMultipartiteGraphFin_iff {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ j, 1 ≤ p j) :
    (completeMultipartiteGraphFin p).Connected ↔ 2 ≤ t ∨ (t = 1 ∧ ∀ j, p j = 1) := by
  rcases Nat.lt_trichotomy t 1 with ht0 | rfl | ht2
  · obtain rfl : t = 0 := by omega
    exact ⟨fun hconn ↦ Fin.elim0 hconn.nonempty.some.1, fun h ↦ by omega⟩
  · simp only [Nat.not_ofNat_le_one, true_and, false_or]
    refine ⟨fun hconn j ↦ ?_, fun hp1 ↦ ?_⟩
    · obtain rfl : j = 0 := Subsingleton.elim j 0; by_contra! hne
      have : 2 ≤ p 0 := by have := hp 0; omega
      obtain ⟨w⟩ := hconn ⟨0, ⟨0, by omega⟩⟩ ⟨0, ⟨1, by omega⟩⟩
      cases w with | cons hadj _ => exact hadj (Subsingleton.elim _ _)
    · have : Nonempty (Σ r : Fin 1, Fin (p r)) := ⟨⟨0, ⟨0, hp 0⟩⟩⟩
      refine Connected.mk fun ⟨ju, au⟩ ⟨jv, av⟩ ↦ ?_
      obtain rfl : ju = jv := Subsingleton.elim _ _
      have := au.2; have := av.2; have := hp1 ju
      obtain rfl : au = av := Fin.ext (by omega); exact Reachable.refl _
  · exact iff_of_true (connected_completeMultipartiteGraphFin ht2 hp) (Or.inl ht2)

private lemma dist_completeMultipartiteGraphFin_of_fst_ne {t : ℕ} {p : Fin t → ℕ}
    {u v : Σ j : Fin t, Fin (p j)} (h : u.1 ≠ v.1) :
    (completeMultipartiteGraphFin p).dist u v = 1 := dist_eq_one_iff_adj.mpr h

private lemma dist_completeMultipartiteGraphFin_of_ne_of_fst_eq {t : ℕ} {p : Fin t → ℕ} (ht : 2 ≤ t)
    (hp : ∀ j, 1 ≤ p j) {u v : Σ j : Fin t, Fin (p j)} (hne : u ≠ v) (hfst : u.1 = v.1) :
    (completeMultipartiteGraphFin p).dist u v = 2 := by
  have hpos := (connected_completeMultipartiteGraphFin ht hp).pos_dist_of_ne hne
  have hne1 : (completeMultipartiteGraphFin p).dist u v ≠ 1 := by
    rw [ne_eq, dist_eq_one_iff_adj, completeMultipartiteGraphFin_adj, not_not]; exact hfst
  obtain ⟨k, hk⟩ := exists_ne_fin ht u.1
  have huw : (completeMultipartiteGraphFin p).Adj u ⟨k, ⟨0, hp k⟩⟩ := hk.symm
  have hwv : (completeMultipartiteGraphFin p).Adj ⟨k, ⟨0, hp k⟩⟩ v := by
    rw [completeMultipartiteGraphFin_adj, ← hfst]; exact hk
  have hle := dist_le (Walk.cons huw (Walk.cons hwv Walk.nil))
  simp only [Walk.length_cons, Walk.length_nil] at hle; omega

/-- Exact all-pairs distances in `completeMultipartiteGraphFin p` (`2 ≤ t`, `∀ j, 1 ≤ p j`). -/
theorem dist_completeMultipartiteGraphFin {t : ℕ} {p : Fin t → ℕ} (ht : 2 ≤ t)
    (hp : ∀ j, 1 ≤ p j) (u v : Σ j : Fin t, Fin (p j)) :
    (completeMultipartiteGraphFin p).dist u v =
      if u = v then 0 else if u.1 ≠ v.1 then 1 else 2 := by
  split_ifs with heq hfst
  · subst heq; exact dist_self
  · exact dist_completeMultipartiteGraphFin_of_fst_ne hfst
  · push Not at hfst; exact dist_completeMultipartiteGraphFin_of_ne_of_fst_eq ht hp heq hfst

/-- Exact vertex transmission in `completeMultipartiteGraphFin p` (`2 ≤ t`, `∀ j, 1 ≤ p j`). -/
theorem transmission_completeMultipartiteGraphFin {t : ℕ} {p : Fin t → ℕ} (ht : 2 ≤ t)
    (hp : ∀ j, 1 ≤ p j) (u : Σ j : Fin t, Fin (p j)) :
    (completeMultipartiteGraphFin p).transmission u = (∑ j, p j) + p u.1 - 2 := by
  rw [transmission_def, Fintype.sum_sigma]
  have hpart : ∀ j : Fin t, ∑ b : Fin (p j), (completeMultipartiteGraphFin p).dist u ⟨j, b⟩ =
      if j = u.1 then 2 * (p u.1 - 1) else p j := fun j ↦ by
    split_ifs with hj
    · subst hj
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u.2),
        show (⟨u.1, u.2⟩ : Σ r, Fin (p r)) = u by cases u; rfl, dist_self, zero_add,
        Finset.sum_congr rfl fun b hb ↦ show (completeMultipartiteGraphFin p).dist u ⟨u.1, b⟩ = 2 by
          have hne : u ≠ ⟨u.1, b⟩ := fun h ↦ Finset.ne_of_mem_erase hb (by cases u; cases h; rfl)
          rw [dist_completeMultipartiteGraphFin ht hp]; simp [hne],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    · simp [fun b ↦ dist_completeMultipartiteGraphFin_of_fst_ne (v := ⟨j, b⟩) (Ne.symm hj)]
  simp_rw [hpart, ← Finset.add_sum_erase _ _ (Finset.mem_univ u.1)]
  have her : ∑ x ∈ Finset.univ.erase u.1, (if x = u.1 then 2 * (p u.1 - 1) else p x) =
      ∑ x ∈ Finset.univ.erase u.1, p x :=
    Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
  simp only [↓reduceIte, her]
  have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ u.1); have := hp u.1; omega

private lemma partConst_multiplicity_eq {t : ℕ} {p : Fin t → ℕ} (ht : 2 ≤ t)
    (hp : ∀ j, 1 ≤ p j) :
    (completeMultipartiteGraphFin p).distLapMultiplicity ((∑ j, p j : ℕ) : ℝ) = t - 1 := by
  let G := completeMultipartiteGraphFin p
  rw [show (∑ j, p j : ℕ) = Fintype.card (Σ j : Fin t, Fin (p j)) by simp [Fintype.card_sigma],
    (connected_completeMultipartiteGraphFin ht hp
      ).distLapMultiplicity_card_eq_natCard_compl_components_sub_one]
  have hwalk : ∀ {u v : Σ j : Fin t, Fin (p j)}, Gᶜ.Walk u v → u.1 = v.1 := fun w ↦ by
    induction w with
    | nil => rfl
    | cons hadj _ ih =>
      rw [compl_adj, completeMultipartiteGraphFin_adj, not_not] at hadj; exact hadj.2.trans ih
  have hequiv : Gᶜ.ConnectedComponent ≃ Fin t :=
    { toFun := Quot.lift Sigma.fst fun _ _ ⟨w⟩ ↦ hwalk w
      invFun := fun j ↦ Gᶜ.connectedComponentMk ⟨j, ⟨0, hp j⟩⟩
      left_inv := fun c ↦ by
        obtain ⟨⟨j, a⟩, rfl⟩ := c.exists_rep; rcases eq_or_ne a ⟨0, hp j⟩ with rfl | ha
        · exact ConnectedComponent.sound (Reachable.refl _)
        · refine ConnectedComponent.sound (Adj.reachable ((compl_adj G _ _).mpr ⟨?_, by simp [G]⟩))
          exact fun h ↦ ha (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma withinPart_eigenspace_le_multiplicity {t : ℕ} {p : Fin t → ℕ} (ht : 2 ≤ t)
    (hp : ∀ j, 1 ≤ p j) (μ : ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ (((∑ r, p r) + p j : ℕ) : ℝ) = μ), (p j - 1)) ≤
      (completeMultipartiteGraphFin p).distLapMultiplicity μ := by
  let J : Finset (Fin t) := Finset.univ.filter fun j ↦ (((∑ r, p r) + p j : ℕ) : ℝ) = μ
  let S : J → Finset (Σ j : Fin t, Fin (p j)) := fun j ↦
    Finset.univ.map ⟨fun a ↦ ⟨j.1, a⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  have hmemS : ∀ (j : J) (v : Σ r : Fin t, Fin (p r)), v ∈ S j ↔ v.1 = j.1 := fun j ⟨r, a⟩ ↦ by
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ (congrArg Sigma.fst h).symm, fun hr ↦ by subst hr; exact ⟨a, rfl⟩⟩
  rw [← Finset.sum_coe_sort J (fun j ↦ p j - 1)]
  simp_rw [← fun j : J ↦ (by simp [S] : (S j).card = p j.1)]
  refine sum_card_sub_one_le_multiplicity_of_disjoint_twins (completeMultipartiteGraphFin p) S
    (fun j₁ j₂ hj ↦ Finset.disjoint_left.mpr fun v h₁ h₂ ↦
      hj (Subtype.ext (((hmemS j₁ v).mp h₁).symm.trans ((hmemS j₂ v).mp h₂))))
    (fun j ↦ ⟨⟨j.1, ⟨0, hp j.1⟩⟩, (hmemS j _).mpr rfl⟩) 2 μ
    (fun j z hz ↦ ?_) (fun j z hz ↦ ⟨1, fun u hu ↦ ?_⟩) (fun j z hz u hu hne ↦ ?_)
  · rw [transmission_completeMultipartiteGraphFin ht hp, (hmemS j z).mp hz]
    have hn1 : 1 ≤ ∑ r, p r :=
      (hp j.1).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j.1))
    have hpr : 2 ≤ (∑ r, p r) + p j.1 := by have := hp j.1; omega
    rw [Nat.cast_sub hpr, ← (Finset.mem_filter.mp j.2).2]; push_cast; ring
  · rw [dist_completeMultipartiteGraphFin_of_fst_ne
      (((hmemS j u).mp hu) ▸ (mt (hmemS j z).mpr hz)), Nat.cast_one]
  · exact dist_completeMultipartiteGraphFin_of_ne_of_fst_eq ht hp hne
      (((hmemS j z).mp hz).trans ((hmemS j u).mp hu).symm)

private lemma countP_distLapEigenvalue_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set ℝ)
    [DecidablePred (· ∈ S)] :
    Multiset.countP (· ∈ S) (Multiset.map G.distLapEigenvalue Finset.univ.val) =
      G.distLapEigenvalueCount S := by
  rw [distLapEigenvalueCount_def, Finset.card_def, Finset.filter_val,
    Multiset.countP_map G.distLapEigenvalue Finset.univ.val (· ∈ S)]

private lemma countP_replicate_set (S : Set ℝ) [DecidablePred (· ∈ S)] (k : ℕ) (a : ℝ) :
    Multiset.countP (· ∈ S) (Multiset.replicate k a) = if a ∈ S then k else 0 := by
  split_ifs with ha
  · rw [Multiset.countP_eq_card.mpr fun _ hx ↦ (Multiset.eq_of_mem_replicate hx).symm ▸ ha,
      Multiset.card_replicate]
  · exact Multiset.countP_eq_zero.mpr fun _ hx ↦ (Multiset.eq_of_mem_replicate hx).symm ▸ ha

/-- Exact eigenvalue multiset of `completeMultipartiteGraphFin p` when connected with nonempty
parts (`∀ j, 1 ≤ p j`). -/
theorem map_distLapEigenvalue_completeMultipartiteGraphFin {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ j, 1 ≤ p j) (hconn : (completeMultipartiteGraphFin p).Connected) :
    Multiset.map (completeMultipartiteGraphFin p).distLapEigenvalue Finset.univ.val =
      {0} + Multiset.replicate (t - 1) ((∑ j, p j : ℕ) : ℝ) +
        ∑ j : Fin t, Multiset.replicate (p j - 1) (((∑ r, p r) + p j : ℕ) : ℝ) := by
  classical
  let G := completeMultipartiteGraphFin p
  let n : ℕ := ∑ j, p j
  let M : Multiset ℝ := {0} + Multiset.replicate (t - 1) (n : ℝ) +
    ∑ j : Fin t, Multiset.replicate (p j - 1) ((n + p j : ℕ) : ℝ)
  let L : Multiset ℝ := Multiset.map G.distLapEigenvalue Finset.univ.val
  have hcount_L : ∀ μ : ℝ, L.count μ = G.distLapMultiplicity μ := fun μ ↦ by
    rw [distLapMultiplicity_def, ← countP_distLapEigenvalue_eq G {μ}, Multiset.count]
    exact Multiset.countP_congr rfl fun _ _ ↦ by simp [eq_comm]
  have : Nonempty (Σ j : Fin t, Fin (p j)) := hconn.nonempty
  have hL0 : 1 ≤ G.distLapMultiplicity 0 := by
    rw [← hcount_L]
    exact Multiset.one_le_count_iff_mem.mpr (Multiset.mem_map.mpr
      ⟨⟨Fintype.card _ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩,
        Finset.mem_univ_val _, G.distLapEigenvalue_last⟩)
  have ht1 : 1 ≤ t := by obtain ⟨⟨j₀, _⟩⟩ := hconn.nonempty; have := j₀.2; omega
  have hcard_M : M.card = L.card := by
    simp only [M, L, Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate,
      Multiset.card_sum, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_sigma,
      Fintype.card_fin]
    have hsum : ∑ j : Fin t, (1 + (p j - 1)) = ∑ j : Fin t, p j :=
      Finset.sum_congr rfl fun j _ ↦ by have := hp j; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hsum; omega
  have hle : M ≤ L := Multiset.le_iff_count.mpr fun μ ↦ by
    rw [hcount_L, Multiset.count_add, Multiset.count_add, Multiset.count_singleton,
      Multiset.count_replicate, Multiset.count_sum']
    have hsum_eq :
        ∑ x : Fin t, Multiset.count μ (Multiset.replicate (p x - 1) ((n + p x : ℕ) : ℝ)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ ((n + p j : ℕ) : ℝ) = μ), (p j - 1) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Multiset.count_replicate, eq_comm]
    rw [hsum_eq]
    rcases (connected_completeMultipartiteGraphFin_iff hp).mp hconn with ht2 | ⟨rfl, hp1⟩
    · have hn_ge : 2 ≤ n := by
        have : t ≤ n := by simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hp j
        omega
      by_cases hμ0 : μ = 0
      · subst hμ0
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        have hflt : (Finset.univ.filter fun j : Fin t ↦ ((n + p j : ℕ) : ℝ) = 0) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun j _ ↦ by exact_mod_cast (by omega : n + p j ≠ 0)
        simpa only [↓reduceIte, hn0, hflt, Finset.sum_empty, add_zero] using hL0
      · by_cases hμn : μ = (n : ℝ)
        · subst hμn
          have hflt : (Finset.univ.filter fun j : Fin t ↦ ((n + p j : ℕ) : ℝ) = (n : ℝ)) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun j _ ↦ by
              have := hp j; exact_mod_cast (by omega : n + p j ≠ n)
          simpa only [hμ0, ↓reduceIte, hflt, Finset.sum_empty, zero_add, add_zero] using
            (partConst_multiplicity_eq ht2 hp).symm.le
        · simpa only [hμ0, Ne.symm hμn, ↓reduceIte, zero_add] using
            withinPart_eigenspace_le_multiplicity ht2 hp μ
    · simp only [Nat.sub_self, ite_self, add_zero,
        Finset.sum_eq_zero (fun j _ ↦ show p j - 1 = 0 by rw [hp1 j])]
      split_ifs with h0; · exact h0 ▸ hL0
      exact Nat.zero_le _
  obtain ⟨D, hD⟩ := Multiset.le_iff_exists_add.mp hle
  have hc := congrArg Multiset.card hD; rw [Multiset.card_add, hcard_M] at hc
  rw [Multiset.card_eq_zero.mp (by omega : D.card = 0), add_zero] at hD; exact hD

/-- Sorted block formula for `completeMultipartiteGraphFin p` when `Antitone p`. -/
theorem distLapEigenvalue_completeMultipartiteGraphFin_of_antitone {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ j, 1 ≤ p j) (hconn : (completeMultipartiteGraphFin p).Connected) (hanti : Antitone p)
    {j : Fin t} (i : Fin (Fintype.card (Σ r : Fin t, Fin (p r))))
    (hlo : (∑ r ∈ Finset.univ.filter (· < j), (p r - 1)) ≤ i.1)
    (hhi : i.1 < ∑ r ∈ Finset.univ.filter (· ≤ j), (p r - 1)) :
    (completeMultipartiteGraphFin p).distLapEigenvalue i = ((∑ r, p r) + p j : ℕ) := by
  classical
  let G := completeMultipartiteGraphFin p
  let n : ℕ := ∑ r, p r
  let c : ℝ := ((n + p j : ℕ) : ℝ)
  have hcount_M : ∀ S : Set ℝ, G.distLapEigenvalueCount S =
      (if (0 : ℝ) ∈ S then 1 else 0) + (if (n : ℝ) ∈ S then t - 1 else 0) +
        ∑ r : Fin t, if ((n + p r : ℕ) : ℝ) ∈ S then p r - 1 else 0 := fun S ↦ by
    rw [← countP_distLapEigenvalue_eq G S,
      map_distLapEigenvalue_completeMultipartiteGraphFin hp hconn]
    let cp : Multiset ℝ →+ ℕ :=
      { toFun := Multiset.countP (· ∈ S), map_zero' := Multiset.countP_zero _
        map_add' := Multiset.countP_add _ }
    change cp ({0} + Multiset.replicate (t - 1) (n : ℝ) +
      ∑ r : Fin t, Multiset.replicate (p r - 1) ((n + p r : ℕ) : ℝ)) = _
    rw [map_add, map_add, map_sum, ← Multiset.replicate_one (0 : ℝ)]
    simp only [cp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, countP_replicate_set]
  refine le_antisymm (G.distLapEigenvalue_le_of_count_Ioi_le ?_)
    (G.le_distLapEigenvalue_of_lt_count_Ici (hhi.trans_le ?_))
  · rw [hcount_M (Set.Ioi c)]
    have hc0 : (0 : ℝ) ∉ Set.Ioi c := Set.notMem_Ioi.mpr (Nat.cast_nonneg _)
    have hcn : (n : ℝ) ∉ Set.Ioi c :=
      Set.notMem_Ioi.mpr (Nat.cast_le.mpr (Nat.le_add_right n (p j)))
    simp only [hc0, hcn, ↓reduceIte, zero_add, Set.mem_Ioi]; rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset fun r hr ↦ ?_).trans hlo
    rw [Finset.mem_filter] at hr ⊢; refine ⟨Finset.mem_univ r, ?_⟩
    have := Nat.cast_lt.mp hr.2; by_contra! hge; have := hanti hge; omega
  · rw [hcount_M (Set.Ici c)]; simp only [Set.mem_Ici]
    refine (?_ : _ ≤ ∑ r : Fin t, if c ≤ ((n + p r : ℕ) : ℝ) then p r - 1 else 0).trans
      (Nat.le_add_left _ _)
    rw [← Finset.sum_filter]; refine Finset.sum_le_sum_of_subset fun r hr ↦ ?_
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨Finset.mem_univ r, Nat.cast_le.mpr (Nat.add_le_add_left (hanti hr.2) n)⟩

/-- Spectral radius of `completeMultipartiteGraphFin p` when `Antitone p` and `2 ≤ p ⟨0, ht⟩`. -/
theorem distLapSpectralRadius_completeMultipartiteGraphFin_of_antitone {t : ℕ} {p : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ j, 1 ≤ p j) (hconn : (completeMultipartiteGraphFin p).Connected)
    (hanti : Antitone p) (hp0 : 2 ≤ p ⟨0, ht⟩) :
    (completeMultipartiteGraphFin p).distLapSpectralRadius =
      ((∑ r, p r) + p ⟨0, ht⟩ : ℕ) := by
  have : Nonempty (Σ r : Fin t, Fin (p r)) := ⟨⟨⟨0, ht⟩, ⟨0, hp _⟩⟩⟩
  rw [(completeMultipartiteGraphFin p).distLapSpectralRadius_eq_distLapEigenvalue_zero]
  have h0 : Finset.univ.filter (· < (⟨0, ht⟩ : Fin t)) = ∅ := by ext r; simp [Fin.lt_def]
  refine distLapEigenvalue_completeMultipartiteGraphFin_of_antitone hp hconn hanti
    (j := ⟨0, ht⟩) ⟨0, Fintype.card_pos⟩ (by simp [h0]) ?_
  have hfilter : Finset.univ.filter (· ≤ (⟨0, ht⟩ : Fin t)) = {⟨0, ht⟩} := by
    ext r; simp [Fin.ext_iff, Fin.le_def]
  rw [hfilter, Finset.sum_singleton]; change 0 < p ⟨0, ht⟩ - 1; omega

end CompleteMultipartite

/-! ### 6. Concrete Benchmark Witnesses -/

section Benchmarks

/-- Concrete benchmark: `completeMultipartiteGraphFin ![2, 2]` (`K_{2, 2}`) has distance Laplacian
spectral radius `6`. -/
theorem distLapSpectralRadius_completeMultipartiteGraphFin_two_two :
    (completeMultipartiteGraphFin ![2, 2]).distLapSpectralRadius = 6 := by
  have hp : ∀ j : Fin 2, 1 ≤ (![2, 2] : Fin 2 → ℕ) j := by decide
  have hconn := connected_completeMultipartiteGraphFin (by decide : 2 ≤ 2) hp
  have hanti : Antitone (![2, 2] : Fin 2 → ℕ) := fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp
  rw [distLapSpectralRadius_completeMultipartiteGraphFin_of_antitone (by decide) hp hconn hanti
    (by decide)]
  norm_num [Fin.sum_univ_two]

private def pathGraphThreeIsoK21 : pathGraph 3 ≃g completeMultipartiteGraphFin ![2, 1] where
  toEquiv :=
    { toFun := fun i ↦ match i with
        | 0 => ⟨0, ⟨0, by decide⟩⟩ | 1 => ⟨1, ⟨0, by decide⟩⟩ | 2 => ⟨0, ⟨1, by decide⟩⟩
      invFun := fun v ↦ match v with
        | ⟨0, ⟨0, _⟩⟩ => 0 | ⟨0, ⟨1, _⟩⟩ => 2 | ⟨1, ⟨0, _⟩⟩ => 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨j, a⟩ ↦ by fin_cases j <;> fin_cases a <;> rfl }
  map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> simp [pathGraph_adj]

/-- Concrete benchmark: `pathGraph 3` has distance Laplacian eigenvalue `3` with multiplicity
`1`. -/
theorem distLapMultiplicity_pathGraph_three : (pathGraph 3).distLapMultiplicity 3 = 1 := by
  rw [pathGraphThreeIsoK21.distLapMultiplicity_eq]
  have hp : ∀ j : Fin 2, 1 ≤ (![2, 1] : Fin 2 → ℕ) j := by decide
  rw [show (3 : ℝ) = ((∑ j : Fin 2, (![2, 1] : Fin 2 → ℕ) j : ℕ) : ℝ) by
    norm_num [Fin.sum_univ_two], partConst_multiplicity_eq (by decide) hp]

/-- Concrete benchmark: `pathGraph 3` has distance Laplacian spectral radius `5`. -/
theorem distLapSpectralRadius_pathGraph_three : (pathGraph 3).distLapSpectralRadius = 5 := by
  rw [pathGraphThreeIsoK21.distLapSpectralRadius_eq]
  have hp : ∀ j : Fin 2, 1 ≤ (![2, 1] : Fin 2 → ℕ) j := by decide
  have hconn := connected_completeMultipartiteGraphFin (by decide : 2 ≤ 2) hp
  have hanti : Antitone (![2, 1] : Fin 2 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rw [distLapSpectralRadius_completeMultipartiteGraphFin_of_antitone (by decide) hp hconn hanti
    (by decide)]
  norm_num [Fin.sum_univ_two]

end Benchmarks

end SimpleGraph
