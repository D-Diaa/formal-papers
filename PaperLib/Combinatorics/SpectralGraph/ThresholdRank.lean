/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SpectralGraph.ExpanderMixing
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacianSpectrum

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger.CheegerInequality
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Graph Threshold Rank, Regular Cheeger Inequality, and Small-Set Spectral Variance Bounds

This module develops the spectral theory of matrix and graph threshold rank, fractional small-set
expansion, the unconditional regular discrete Cheeger inequality, Courant--Fischer subspace and
disjoint-set threshold-rank lower bounds, and spectral projection and higher-order lazy-walk
variance bounds for non-expanding small sets under standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.matThresholdRank`: number of eigenvalues `≥ τ` of a real Hermitian matrix.
- `PaperLib.SimpleGraph.thresholdRank`: threshold rank `r_τ(G)` of `G.normSymmAdjMatrix`.
- `PaperLib.SimpleGraph.normSymmAdjEigenbasis`: canonical orthonormal eigenbasis of
  `G.normSymmAdjMatrix`.
- `PaperLib.SimpleGraph.smallSetExpansion`: `δ`-small-set expansion `Φ(G, δ)` using `Nat.floor`.
- `PaperLib.SimpleGraph.lazyWalkMatrix`: symmetric lazy random-walk operator `(1 / 2) • (1 + M(G))`.

## Main results

- **Matrix & graph threshold rank**: `PaperLib.SimpleGraph.matThresholdRank_def`,
  `PaperLib.SimpleGraph.matThresholdRank_antitone`,
  `PaperLib.SimpleGraph.matThresholdRank_le_card`,
  `PaperLib.SimpleGraph.matThresholdRank_eq_card_of_le`,
  `PaperLib.SimpleGraph.matThresholdRank_eq_zero_of_lt`,
  `PaperLib.SimpleGraph.thresholdRank_def`,
  `PaperLib.SimpleGraph.thresholdRank_antitone`,
  `PaperLib.SimpleGraph.thresholdRank_le_card`,
  `PaperLib.SimpleGraph.one_le_thresholdRank_of_nonempty`,
  `PaperLib.SimpleGraph.thresholdRank_one_eq_card_connectedComponent`,
  `PaperLib.SimpleGraph.thresholdRank_eq_card_ascNormLapEigenvalue_le`,
  `PaperLib.SimpleGraph.Iso.thresholdRank_eq`.
- **Small-set expansion & regular discrete Cheeger**:
  `PaperLib.SimpleGraph.smallSetExpansion_def`,
  `PaperLib.SimpleGraph.smallSetExpansion_nonneg`,
  `PaperLib.SimpleGraph.smallSetExpansion_le_one`,
  `PaperLib.SimpleGraph.smallSetExpansion_le_cheegerCutRatio`,
  `PaperLib.SimpleGraph.exists_finset_cheegerCutRatio_eq_smallSetExpansion`,
  `PaperLib.SimpleGraph.smallSetExpansion_half_eq_edgeCheegerConstant`, disconnected vanishing of
  `normLapSecondEigenvalue` and `edgeCheegerConstant`, and
  `PaperLib.SimpleGraph.regular_cheeger_inequality`.
- **Subspace & disjoint-set threshold-rank lower bounds**:
  `PaperLib.SimpleGraph.le_matThresholdRank_of_subspace_rayleigh`,
  `PaperLib.SimpleGraph.le_thresholdRank_of_subspace_rayleigh`,
  `PaperLib.SimpleGraph.le_thresholdRank_of_pairwiseDisjoint_nonexpanding`.
- **Spectral projection, lazy-walk variance & delocalized bounds**:
  `PaperLib.SimpleGraph.dotProduct_normSymmAdjMatrix_indicator_eq`,
  `PaperLib.SimpleGraph.one_sub_mul_card_le_dotProduct_normSymmAdjMatrix_indicator`,
  `PaperLib.SimpleGraph.spectralProj_energy_ge_of_nonexpanding`,
  `PaperLib.SimpleGraph.lazyWalkMatrix_def`,
  `PaperLib.SimpleGraph.lazyWalkMatrix_pow_mulVec_eigenbasis`,
  `PaperLib.SimpleGraph.lazyWalk_pow_variance_bound`,
  `PaperLib.SimpleGraph.le_thresholdRank_of_delocalized_set`,
  `PaperLib.SimpleGraph.le_thresholdRank_of_delocalized_smallSetExpansion`,
  `PaperLib.SimpleGraph.le_thresholdRank_two_mul_of_delocalized_smallSetExpansion`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.thresholdRank_top_fin_three_zero`,
  `PaperLib.SimpleGraph.thresholdRank_cycleGraph_four_zero`,
  `PaperLib.SimpleGraph.thresholdRank_cycleGraph_four_one`,
  `PaperLib.SimpleGraph.thresholdRank_cycleGraph_four_neg_one`,
  `PaperLib.SimpleGraph.thresholdRank_twoDisjointEdges_one`,
  `PaperLib.SimpleGraph.cheeger_twoDisjointEdges`.

## References

- N. Alon and V. D. Milman, *λ₁, isoperimetric inequalities for graphs, and superconcentrators*,
  J. Combin. Theory Ser. B 38 (1985), no. 1, 73–88, DOI 10.1016/0095-8956(85)90092-9.
- S. Arora, B. Barak, and D. Steurer, *Subexponential algorithms for unique games and related
  problems*, J. ACM 62 (2015), no. 5, Art. 42 (preliminary version in FOCS 2010),
  DOI 10.1145/2775105.
- F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics,
  vol. 92, AMS, 1997, DOI 10.1090/cbms/092.
- S. Hoory, N. Linial, and A. Wigderson, *Expander graphs and their applications*, Bull. Amer.
  Math. Soc. (N.S.) 43 (2006), no. 4, 439–561, DOI 10.1090/S0273-0979-06-01126-8.
- B. Nica, *A Brief Introduction to Spectral Graph Theory*, EMS Textbooks in Mathematics,
  EMS Press, 2018, DOI 10.4171/188.
-/

public section

open Finset Matrix
open scoped InnerProductSpace

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Matrix and Graph Threshold Rank -/

section ThresholdRankDefs

/-- The threshold rank of a real Hermitian matrix `A : Matrix V V ℝ` at threshold `τ`, defined as
the number of decreasingly ordered eigenvalues `hA.eigenvalues₀ i` satisfying
`τ ≤ hA.eigenvalues₀ i`. -/
noncomputable def matThresholdRank {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (τ : ℝ) : ℕ :=
  let _ := Classical.decPred fun i : Fin (Fintype.card V) ↦ τ ≤ hA.eigenvalues₀ i
  (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ τ ≤ hA.eigenvalues₀ i).card

/-- Definitional expansion of `PaperLib.SimpleGraph.matThresholdRank`. -/
theorem matThresholdRank_def {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (τ : ℝ) :
    matThresholdRank hA τ =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ τ ≤ hA.eigenvalues₀ i).card := by
  classical
  unfold matThresholdRank
  congr!

/-- `matThresholdRank hA` is antitone (nonincreasing) in the threshold `τ`. -/
theorem matThresholdRank_antitone {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    Antitone (matThresholdRank hA) := by
  intro τ₁ τ₂ hτ
  classical
  rw [matThresholdRank_def, matThresholdRank_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hτ.trans hi

/-- Congruence / antitonicity of `matThresholdRank hA` in the threshold `τ`. -/
@[gcongr]
theorem matThresholdRank_le_matThresholdRank {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    matThresholdRank hA τ₂ ≤ matThresholdRank hA τ₁ :=
  matThresholdRank_antitone hA hτ

/-- `matThresholdRank hA τ` is at most `Fintype.card V`. -/
theorem matThresholdRank_le_card {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (τ : ℝ) :
    matThresholdRank hA τ ≤ Fintype.card V := by
  classical
  rw [matThresholdRank_def]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- If all eigenvalues of `A` are at least `τ`, then `matThresholdRank hA τ = Fintype.card V`. -/
theorem matThresholdRank_eq_card_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {τ : ℝ}
    (h : ∀ i : Fin (Fintype.card V), τ ≤ hA.eigenvalues₀ i) :
    matThresholdRank hA τ = Fintype.card V := by
  classical
  rw [matThresholdRank_def, Finset.filter_true_of_mem fun i _ ↦ h i, Finset.card_univ,
    Fintype.card_fin]

/-- If all eigenvalues of `A` are strictly less than `τ`, then `matThresholdRank hA τ = 0`. -/
theorem matThresholdRank_eq_zero_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {τ : ℝ}
    (h : ∀ i : Fin (Fintype.card V), hA.eigenvalues₀ i < τ) :
    matThresholdRank hA τ = 0 := by
  classical
  rw [matThresholdRank_def, Finset.filter_false_of_mem fun i _ ↦ not_le.mpr (h i),
    Finset.card_empty]

private lemma matThresholdRank_normSymmAdjMatrix_congr {V : Type*} [Fintype V]
    (d₁ d₂ : DecidableEq V) (G : _root_.SimpleGraph V) (r₁ r₂ : DecidableRel G.Adj) (τ : ℝ) :
    @matThresholdRank V _ d₁ (@normSymmAdjMatrix V _ G r₁ d₁)
        (@isHermitian_normSymmAdjMatrix V _ G r₁ d₁) τ =
      @matThresholdRank V _ d₂ (@normSymmAdjMatrix V _ G r₂ d₂)
        (@isHermitian_normSymmAdjMatrix V _ G r₂ d₂) τ := by
  cases Subsingleton.elim d₁ d₂
  cases Subsingleton.elim r₁ r₂
  rfl

/-- The threshold rank `r_τ(G)` of a finite simple graph `G` at threshold `τ`, defined as the
number of normalized adjacency eigenvalues `G.normAdjEigenvalue i` satisfying `τ ≤ μ_i(G)`. -/
noncomputable def thresholdRank {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) (τ : ℝ) : ℕ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  matThresholdRank G.isHermitian_normSymmAdjMatrix τ

/-- Definitional expansion of `PaperLib.SimpleGraph.thresholdRank`. -/
theorem thresholdRank_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) :
    thresholdRank G τ =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ τ ≤ G.normAdjEigenvalue i).card := by
  unfold thresholdRank
  rw [matThresholdRank_normSymmAdjMatrix_congr (Classical.decEq V) _ G (Classical.decRel G.Adj) _,
    matThresholdRank_def]
  congr!

/-- `thresholdRank G` is antitone (nonincreasing) in the threshold `τ`. -/
theorem thresholdRank_antitone {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) :
    Antitone (thresholdRank G) := by
  classical
  intro τ₁ τ₂ hτ
  rw [thresholdRank_def, thresholdRank_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hτ.trans hi

/-- `thresholdRank G τ` is at most `Fintype.card V`. -/
theorem thresholdRank_le_card {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) (τ : ℝ) :
    thresholdRank G τ ≤ Fintype.card V := by
  classical
  rw [thresholdRank_def]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- On any nonempty finite graph, `1 ≤ thresholdRank G τ` whenever `τ ≤ 1`. -/
theorem one_le_thresholdRank_of_nonempty {V : Type*} [Fintype V] [Nonempty V]
    (G : _root_.SimpleGraph V) {τ : ℝ} (hτ : τ ≤ 1) :
    1 ≤ thresholdRank G τ := by
  classical
  rw [thresholdRank_def, Finset.one_le_card]
  refine ⟨⟨0, Fintype.card_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [G.normAdjEigenvalue_zero_eq_one]
  exact hτ

/-- At threshold `τ = 1`, `thresholdRank G 1` equals the number of connected components of `G`. -/
theorem thresholdRank_one_eq_card_connectedComponent {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) [Fintype G.ConnectedComponent] :
    thresholdRank G 1 = Fintype.card G.ConnectedComponent := by
  classical
  rw [thresholdRank_def]
  have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 1 ≤ G.normAdjEigenvalue i) =
      Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.normAdjEigenvalue i = 1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ le_antisymm (G.normAdjEigenvalue_le_one i) h, fun h ↦ h.ge⟩
  rw [hfilt, G.card_filter_normAdjEigenvalue_eq_one]
  exact congrArg (@Fintype.card G.ConnectedComponent) (Subsingleton.elim _ _)

/-- Bridge between `thresholdRank` and ascending normalized Laplacian eigenvalues:
`thresholdRank G τ = #{i | G.ascNormLapEigenvalue i ≤ 1 - τ}`. -/
theorem thresholdRank_eq_card_ascNormLapEigenvalue_le {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (τ : ℝ) :
    thresholdRank G τ =
      (Finset.univ.filter
        fun i : Fin (Fintype.card V) ↦ G.ascNormLapEigenvalue i ≤ 1 - τ).card := by
  classical
  rw [thresholdRank_def]
  refine congrArg Finset.card ?_
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    G.normAdjEigenvalue_eq_one_sub_normLapMatrix, G.ascNormLapEigenvalue_apply]
  constructor <;> intro h <;> linarith

/-- Congruence / antitonicity of `thresholdRank G` in the threshold `τ`. -/
@[gcongr]
theorem thresholdRank_le_thresholdRank {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    thresholdRank G τ₂ ≤ thresholdRank G τ₁ :=
  thresholdRank_antitone G hτ

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.thresholdRank`. -/
theorem Iso.thresholdRank_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) (τ : ℝ) :
    thresholdRank H τ = thresholdRank G τ := by
  classical
  rw [thresholdRank_def, thresholdRank_def]
  let φ : Fin (Fintype.card W) ≃ Fin (Fintype.card V) :=
    finCongr (Fintype.card_congr e.toEquiv).symm
  refine Finset.card_bij (fun i _ ↦ φ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ φ.injective h)
    fun j hj ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rwa [← e.normAdjEigenvalue_eq i]
  · refine ⟨φ.symm j, ?_, φ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [e.normAdjEigenvalue_eq (φ.symm j), φ.apply_symm_apply j]
    exact hj

/-- Canonical orthonormal eigenbasis of `G.normSymmAdjMatrix` indexed by `Fin (Fintype.card V)`. -/
@[expose] noncomputable def normSymmAdjEigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
  G.isHermitian_normSymmAdjMatrix.eigenvectorBasis.reindex
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm

/-- Definitional expansion of `PaperLib.SimpleGraph.normSymmAdjEigenbasis`. -/
theorem normSymmAdjEigenbasis_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    normSymmAdjEigenbasis G =
      G.isHermitian_normSymmAdjMatrix.eigenvectorBasis.reindex
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm := rfl

/-- Each vector of `normSymmAdjEigenbasis G` is a `G.normAdjEigenvalue i`-eigenvector of
`G.normSymmAdjMatrix`. -/
theorem normSymmAdjMatrix_mulVec_normSymmAdjEigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    G.normSymmAdjMatrix *ᵥ ⇑(normSymmAdjEigenbasis G i) =
      G.normAdjEigenvalue i • ⇑(normSymmAdjEigenbasis G i) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hbi : (⇑(normSymmAdjEigenbasis G i) : V → ℝ) =
      ⇑(G.isHermitian_normSymmAdjMatrix.eigenvectorBasis (e i)) := by
    simp [normSymmAdjEigenbasis_def, OrthonormalBasis.reindex_apply, e]
  rw [hbi]
  simpa [e, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq, normAdjEigenvalue_def] using
    G.isHermitian_normSymmAdjMatrix.mulVec_eigenvectorBasis (e i)

end ThresholdRankDefs

/-! ### 2. Small-Set Expansion and Unconditional Regular Discrete Cheeger Inequality -/

section SmallSetAndCheeger

/-- The `δ`-small-set expansion `Φ(G, δ)` of `G`, defined as
`G.smallSetConductance (Nat.floor (δ * Fintype.card V))`. -/
@[expose] noncomputable def smallSetExpansion {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (δ : ℝ) : ℝ :=
  G.smallSetConductance (Nat.floor (δ * Fintype.card V))

/-- Definitional expansion of `PaperLib.SimpleGraph.smallSetExpansion`. -/
theorem smallSetExpansion_def {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) (δ : ℝ) :
    smallSetExpansion G δ = G.smallSetConductance (Nat.floor (δ * Fintype.card V)) := rfl

/-- Nonnegativity of `PaperLib.SimpleGraph.smallSetExpansion`. -/
theorem smallSetExpansion_nonneg {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) (δ : ℝ) :
    0 ≤ smallSetExpansion G δ :=
  G.smallSetConductance_nonneg _

/-- Uniform upper bound `smallSetExpansion G δ ≤ 1`. -/
theorem smallSetExpansion_le_one {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) (δ : ℝ) :
    smallSetExpansion G δ ≤ 1 :=
  G.smallSetConductance_le_one _

/-- Any nonempty proper subset `S` with `(S.card : ℝ) ≤ δ * Fintype.card V` bounds
`smallSetExpansion G δ ≤ cheegerCutRatio G S`. -/
theorem smallSetExpansion_le_cheegerCutRatio {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) {δ : ℝ} {S : Finset V}
    (hS1 : 1 ≤ S.card) (hSδ : (S.card : ℝ) ≤ δ * Fintype.card V)
    (hSn : S.card < Fintype.card V) :
    smallSetExpansion G δ ≤ cheegerCutRatio G S :=
  G.smallSetConductance_le_cheegerCutRatio hS1 (Nat.le_floor hSδ) hSn

/-- Attainment of `PaperLib.SimpleGraph.smallSetExpansion` when `2 ≤ Fintype.card V` and
`1 ≤ Nat.floor (δ * Fintype.card V)`. -/
theorem exists_finset_cheegerCutRatio_eq_smallSetExpansion {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) {δ : ℝ} (hV : 2 ≤ Fintype.card V)
    (hk : 1 ≤ Nat.floor (δ * Fintype.card V)) :
    ∃ S : Finset V, 1 ≤ S.card ∧ S.card ≤ Nat.floor (δ * Fintype.card V) ∧
      S.card < Fintype.card V ∧ cheegerCutRatio G S = smallSetExpansion G δ := by
  classical
  let k : ℕ := Nat.floor (δ * Fintype.card V)
  let cands : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V ↦ 1 ≤ S.card ∧ S.card ≤ k ∧ S.card < Fintype.card V
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hcands_ne : cands.Nonempty := ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simp, by simpa [k] using hk, by simp; omega⟩⟩
  obtain ⟨S, hS_mem, hS_min⟩ := cands.exists_min_image (cheegerCutRatio G) hcands_ne
  obtain ⟨hS1, hSk, hSn⟩ := (Finset.mem_filter.mp hS_mem).2
  refine ⟨S, hS1, hSk, hSn, le_antisymm ?_ (G.smallSetConductance_le_cheegerCutRatio hS1 hSk hSn)⟩
  exact G.le_smallSetConductance (k := k) hk (by omega) fun T hT1 hTk hTn ↦
    hS_min T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT1, hTk, hTn⟩)

private lemma nat_floor_half_mul_card {n : ℕ} :
    Nat.floor ((1 / 2 : ℝ) * (n : ℝ)) = n / 2 := by
  refine Nat.floor_eq_iff (by positivity) |>.mpr ⟨?_, ?_⟩
  · have h1 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have h1r : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  · have h2 : n < 2 * (n / 2 + 1) := by omega
    have h2r : (n : ℝ) < 2 * (((n / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast h2
    linarith

/-- At fraction `δ = 1 / 2`, `smallSetExpansion G (1 / 2)` equals `edgeCheegerConstant G` whenever
`2 ≤ Fintype.card V`. -/
theorem smallSetExpansion_half_eq_edgeCheegerConstant {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (hV : 2 ≤ Fintype.card V) :
    smallSetExpansion G (1 / 2) = edgeCheegerConstant G := by
  classical
  rw [smallSetExpansion_def, nat_floor_half_mul_card]
  have hk : 1 ≤ Fintype.card V / 2 := by omega
  refine le_antisymm ?_ (G.edgeCheegerConstant_le_smallSetConductance hk)
  obtain ⟨S, hS, hSc, hEq⟩ := exists_finset_cheegerCutRatio_eq_edgeCheegerConstant G hV
  have hS1 : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hSc1 : 1 ≤ Sᶜ.card := Finset.card_pos.mpr hSc
  have hsum : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
  have hdiv : 2 * (Fintype.card V / 2) ≤ Fintype.card V := Nat.mul_div_le _ 2
  by_cases hleft : S.card ≤ Fintype.card V / 2
  · exact (G.smallSetConductance_le_cheegerCutRatio hS1 hleft (by omega)).trans_eq hEq
  · have hSc_le : Sᶜ.card ≤ Fintype.card V / 2 := by omega
    calc G.smallSetConductance (Fintype.card V / 2)
        ≤ cheegerCutRatio G Sᶜ :=
          G.smallSetConductance_le_cheegerCutRatio hSc1 hSc_le (by omega)
      _ = cheegerCutRatio G S := cheegerCutRatio_compl G S
      _ = edgeCheegerConstant G := hEq

private lemma normLapSecondEigenvalue_eq_ascNormLapEigenvalue_one {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (hV : 2 ≤ Fintype.card V) :
    normLapSecondEigenvalue G = G.ascNormLapEigenvalue ⟨1, hV⟩ := by
  classical
  rw [normLapSecondEigenvalue_def, dite_eq_left hV, G.ascNormLapEigenvalue_apply]
  exact congrArg G.isHermitian_normLapMatrix.eigenvalues₀
    (Fin.ext (by simp only [Fin.val_rev]))

/-- On any nonempty disconnected finite simple graph, both `normLapSecondEigenvalue G` and
`edgeCheegerConstant G` vanish. -/
theorem normLapSecondEigenvalue_eq_zero_and_edgeCheegerConstant_eq_zero_of_not_connected
    {V : Type*} [Fintype V] [Nonempty V] (G : _root_.SimpleGraph V) (hconn : ¬ G.Connected) :
    normLapSecondEigenvalue G = 0 ∧ edgeCheegerConstant G = 0 := by
  classical
  by_cases hV : 2 ≤ Fintype.card V
  · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hlam : normLapSecondEigenvalue G = 0 := by
      rw [normLapSecondEigenvalue_eq_ascNormLapEigenvalue_one G hV]
      have hnot_pos : ¬ 0 < G.ascNormLapEigenvalue ⟨1, Fintype.one_lt_card⟩ := by
        rwa [G.ascNormLapEigenvalue_one_pos_iff_connected]
      exact le_antisymm (not_lt.mp hnot_pos) (G.ascNormLapEigenvalue_nonneg _)
    have hcheeg : edgeCheegerConstant G = 0 := by
      have hnot_pre : ¬ G.Preconnected := fun hp ↦ hconn ⟨hp⟩
      rw [SimpleGraph.Preconnected] at hnot_pre
      push Not at hnot_pre
      obtain ⟨u, w, huw⟩ := hnot_pre
      let S : Finset V := Finset.univ.filter fun v : V ↦ G.Reachable u v
      have hS_ne : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl u⟩⟩
      have hSc_ne : Sᶜ.Nonempty := ⟨w, Finset.mem_compl.mpr fun hm ↦
        huw (Finset.mem_filter.mp hm).2⟩
      have hcut0 : G.edgeCutCount S = 0 := by
        rw [G.edgeCutCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨x, y⟩ _ ⟨hxS, hyS, hxy⟩
        have hux : G.Reachable u x := (Finset.mem_filter.mp hxS).2
        exact hyS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux.trans hxy.reachable⟩)
      have hratio0 : cheegerCutRatio G S = 0 := by
        rw [G.cheegerCutRatio_eq_div_edgeCutCount, hcut0, Nat.cast_zero, zero_div]
      exact le_antisymm
        ((edgeCheegerConstant_le_cheegerCutRatio G hS_ne hSc_ne).trans_eq hratio0)
        (edgeCheegerConstant_nonneg G)
    exact ⟨hlam, hcheeg⟩
  · have hle1 : Fintype.card V ≤ 1 := by omega
    exact ⟨normLapSecondEigenvalue_of_card_le_one G hle1,
      edgeCheegerConstant_of_card_le_one G hle1⟩

/-- **Unconditional Regular Discrete Cheeger Inequality**: for every nonempty `d`-regular finite
simple graph `G` with `1 ≤ d` (without assuming connectedness),
`ν₂(G) / 2 ≤ h(G) ≤ √(2 * ν₂(G))`. -/
theorem regular_cheeger_inequality {V : Type*} [Fintype V] [Nonempty V]
    {G : _root_.SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    normLapSecondEigenvalue G / 2 ≤ edgeCheegerConstant G ∧
      edgeCheegerConstant G ≤ Real.sqrt (2 * normLapSecondEigenvalue G) := by
  classical
  have hV : 2 ≤ Fintype.card V :=
    G.one_lt_card_of_regular (fun v ↦ by convert hreg.degree_eq v) hd
  by_cases hconn : G.Connected
  · refine ⟨?_, ?_⟩
    · have hup := Connected.normLapSecondEigenvalue_le_two_mul_edgeCheegerConstant hconn hV
      linarith
    · have hlow := Connected.half_sq_edgeCheegerConstant_lt_normLapSecondEigenvalue hconn hV
      exact Real.le_sqrt_of_sq_le (by linarith)
  · obtain ⟨hlam0, hcheeg0⟩ :=
      normLapSecondEigenvalue_eq_zero_and_edgeCheegerConstant_eq_zero_of_not_connected G hconn
    rw [hlam0, hcheeg0]
    simp

end SmallSetAndCheeger

/-! ### 3. Courant--Fischer Subspace and Disjoint-Set Threshold-Rank Lower Bounds -/

section SubspaceAndDisjointBounds

/-- **Courant--Fischer subspace Rayleigh lower bound (Hermitian matrix form)**: if a subspace
`W ⊆ EuclideanSpace ℝ V` satisfies `τ * ‖x‖ ^ 2 ≤ ⟪x, A x⟫` for all `x ∈ W`, then
`Module.finrank ℝ W ≤ matThresholdRank hA τ`. -/
theorem le_matThresholdRank_of_subspace_rayleigh {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (τ : ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ V))
    (hW : ∀ x ∈ W, τ * ‖x‖ ^ 2 ≤ inner ℝ x (Matrix.toEuclideanLin A x)) :
    Module.finrank ℝ W ≤ matThresholdRank hA τ := by
  classical
  by_contra! hlt
  have hle_card : Module.finrank ℝ W ≤ Fintype.card V := by
    simpa [finrank_euclideanSpace] using Submodule.finrank_le W
  have hr_lt : matThresholdRank hA τ < Fintype.card V := hlt.trans_le hle_card
  let k : Fin (Fintype.card V) := ⟨matThresholdRank hA τ, hr_lt⟩
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin A
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hn : Module.finrank ℝ (EuclideanSpace ℝ V) = Fintype.card V := finrank_euclideanSpace
  obtain ⟨x, hxW, hx1, hx_ray⟩ :=
    hT.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank hn k W hlt
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    hA.eigenvectorBasis.reindex e.symm
  have hBeig : ∀ i : Fin (Fintype.card V), T (b i) = hA.eigenvalues₀ i • b i := fun i ↦ by
    apply PiLp.ext
    intro v
    have hbi : (⇑(b i) : V → ℝ) = ⇑(hA.eigenvectorBasis (e i)) := by
      simp [b, OrthonormalBasis.reindex_apply]
    have hev : A *ᵥ ⇑(b i) = hA.eigenvalues₀ i • ⇑(b i) := by
      rw [hbi]
      simpa [e, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] using
        hA.mulVec_eigenvectorBasis (e i)
    simpa [T, Matrix.toLpLin_apply] using congrFun hev v
  have heig_eq : hT.eigenvalues hn = hA.eigenvalues₀ :=
    hT.eigenvalues_eq_of_eigenbasis hn b hA.eigenvalues₀_antitone hBeig
  have hlt_eig : hA.eigenvalues₀ k < τ := by
    by_contra! hle_τ
    have hsub : Finset.Iic k ⊆
        Finset.univ.filter fun i : Fin (Fintype.card V) ↦ τ ≤ hA.eigenvalues₀ i := by
      intro j hj
      rw [Finset.mem_Iic] at hj
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ j, hle_τ.trans (hA.eigenvalues₀_antitone hj)⟩
    have hcard_iic : (Finset.Iic k).card ≤ matThresholdRank hA τ := by
      rw [matThresholdRank_def]
      exact Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard_iic
    dsimp only [k] at hcard_iic
    omega
  have hx_inner : inner ℝ x (T x) ≤ hA.eigenvalues₀ k := by
    rw [real_inner_comm]
    simpa [RCLike.re_to_real, heig_eq] using hx_ray
  have hW_x := hW x hxW
  rw [hx1, one_pow, mul_one] at hW_x
  linarith

/-- **Courant--Fischer subspace Rayleigh lower bound for `thresholdRank`**: if a subspace
`W ⊆ EuclideanSpace ℝ V` satisfies `τ * ‖x‖ ^ 2 ≤ ⟪x, M(G) x⟫` for all `x ∈ W`, then
`Module.finrank ℝ W ≤ thresholdRank G τ`. -/
theorem le_thresholdRank_of_subspace_rayleigh {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ V))
    (hW : ∀ x ∈ W, τ * ‖x‖ ^ 2 ≤ inner ℝ x (Matrix.toEuclideanLin G.normSymmAdjMatrix x)) :
    Module.finrank ℝ W ≤ thresholdRank G τ := by
  unfold thresholdRank
  rw [matThresholdRank_normSymmAdjMatrix_congr (Classical.decEq V) _ G (Classical.decRel G.Adj) _]
  exact le_matThresholdRank_of_subspace_rayleigh G.isHermitian_normSymmAdjMatrix τ W hW

private lemma dotProduct_sub_normSymmAdjMatrix_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (f : V → ℝ) :
    f ⬝ᵥ f - f ⬝ᵥ (G.normSymmAdjMatrix *ᵥ f) =
      (1 / (2 * (d : ℝ))) *
        ∑ u : V, ∑ v : V, if G.Adj u v then (f u - f v) ^ 2 else 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [G.normSymmAdjMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    sub_sub_cancel, normLapMatrix_eq_inv_smul_lapMatrix_of_regular hreg hd,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ f]
  ring

private lemma sq_sub_le_two_sum_indicator {V : Type*} [DecidableEq V] {k : ℕ}
    {S : Fin k → Finset V} (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (c : Fin k → ℝ) (u w : V) :
    let xf : V → ℝ := fun z ↦ ∑ j : Fin k, if z ∈ S j then c j else 0
    (xf u - xf w) ^ 2 ≤
      2 * ∑ j : Fin k, c j ^ 2 *
        ((if u ∈ S j ∧ w ∉ S j then (1 : ℝ) else 0) +
          (if w ∈ S j ∧ u ∉ S j then (1 : ℝ) else 0)) := by
  intro xf
  have huniq : ∀ z : V, (∃ i : Fin k, z ∈ S i) →
      ∀ i : Fin k, z ∈ S i → xf z = c i := fun z _ i hi ↦ by
    dsimp only [xf]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      have hnot : z ∉ S j := Finset.disjoint_left.mp (hdisj hji.symm) hi
      simp [hnot]) (by simp)]
    simp [hi]
  have hnone : ∀ z : V, (∀ i : Fin k, z ∉ S i) → xf z = 0 := fun z hz ↦ by
    dsimp only [xf]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hz j]
  have hnonneg_term : ∀ j : Fin k, 0 ≤ c j ^ 2 *
      ((if u ∈ S j ∧ w ∉ S j then (1 : ℝ) else 0) +
        (if w ∈ S j ∧ u ∉ S j then (1 : ℝ) else 0)) := fun j ↦ by
    refine mul_nonneg (sq_nonneg _) (add_nonneg ?_ ?_) <;> split_ifs <;> norm_num
  by_cases hu : ∃ i : Fin k, u ∈ S i
  · obtain ⟨i, hi⟩ := hu
    have hxfu : xf u = c i := huniq u ⟨i, hi⟩ i hi
    by_cases hw : ∃ j : Fin k, w ∈ S j
    · obtain ⟨j, hj⟩ := hw
      have hxfw : xf w = c j := huniq w ⟨j, hj⟩ j hj
      by_cases hij : i = j
      · subst hij
        rw [hxfu, hxfw, sub_self, zero_pow two_ne_zero]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ ↦ hnonneg_term m)
      · have hwi : w ∉ S i := Finset.disjoint_right.mp (hdisj hij) hj
        have huj : u ∉ S j := Finset.disjoint_left.mp (hdisj hij) hi
        have hpair : c i ^ 2 + c j ^ 2 ≤
            ∑ m : Fin k, c m ^ 2 *
              ((if u ∈ S m ∧ w ∉ S m then (1 : ℝ) else 0) +
                (if w ∈ S m ∧ u ∉ S m then (1 : ℝ) else 0)) := by
          have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
          have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ hnonneg_term m
          rw [Finset.sum_pair hij] at hsum_le
          have hterm_i : c i ^ 2 ≤ c i ^ 2 *
              ((if u ∈ S i ∧ w ∉ S i then (1 : ℝ) else 0) +
                (if w ∈ S i ∧ u ∉ S i then (1 : ℝ) else 0)) := by
            simp [hi, hwi]
          have hterm_j : c j ^ 2 ≤ c j ^ 2 *
              ((if u ∈ S j ∧ w ∉ S j then (1 : ℝ) else 0) +
                (if w ∈ S j ∧ u ∉ S j then (1 : ℝ) else 0)) := by
            simp [hj, huj]
          linarith
        have hsq : (xf u - xf w) ^ 2 ≤ 2 * (c i ^ 2 + c j ^ 2) := by
          rw [hxfu, hxfw]
          nlinarith [sq_nonneg (c i + c j)]
        linarith
    · push Not at hw
      have hxfw : xf w = 0 := hnone w hw
      have hsingle : c i ^ 2 ≤
          ∑ m : Fin k, c m ^ 2 *
            ((if u ∈ S m ∧ w ∉ S m then (1 : ℝ) else 0) +
              (if w ∈ S m ∧ u ∉ S m then (1 : ℝ) else 0)) := by
        have hmem := Finset.single_le_sum (fun m _ ↦ hnonneg_term m) (Finset.mem_univ i)
        have hterm_i : c i ^ 2 ≤ c i ^ 2 *
            ((if u ∈ S i ∧ w ∉ S i then (1 : ℝ) else 0) +
              (if w ∈ S i ∧ u ∉ S i then (1 : ℝ) else 0)) := by
          simp [hi, hw i]
        exact hterm_i.trans hmem
      have hsq : (xf u - xf w) ^ 2 ≤ 2 * c i ^ 2 := by
        rw [hxfu, hxfw, sub_zero]
        nlinarith [sq_nonneg (c i)]
      linarith
  · push Not at hu
    have hxfu : xf u = 0 := hnone u hu
    by_cases hw : ∃ j : Fin k, w ∈ S j
    · obtain ⟨j, hj⟩ := hw
      have hxfw : xf w = c j := huniq w ⟨j, hj⟩ j hj
      have hsingle : c j ^ 2 ≤
          ∑ m : Fin k, c m ^ 2 *
            ((if u ∈ S m ∧ w ∉ S m then (1 : ℝ) else 0) +
              (if w ∈ S m ∧ u ∉ S m then (1 : ℝ) else 0)) := by
        have hmem := Finset.single_le_sum (fun m _ ↦ hnonneg_term m) (Finset.mem_univ j)
        have hterm_j : c j ^ 2 ≤ c j ^ 2 *
            ((if u ∈ S j ∧ w ∉ S j then (1 : ℝ) else 0) +
              (if w ∈ S j ∧ u ∉ S j then (1 : ℝ) else 0)) := by
          simp [hj, hu j]
        exact hterm_j.trans hmem
      have hsq : (xf u - xf w) ^ 2 ≤ 2 * c j ^ 2 := by
        rw [hxfu, hxfw, zero_sub, neg_sq]
        nlinarith [sq_nonneg (c j)]
      linarith
    · push Not at hw
      have hxfw : xf w = 0 := hnone w hw
      rw [hxfu, hxfw, sub_self, zero_pow two_ne_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ ↦ hnonneg_term m)

private lemma sum_adj_cut_indicators_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (∑ u : V, ∑ w : V, if G.Adj u w then
        ((if u ∈ S ∧ w ∉ S then (1 : ℝ) else 0) +
          (if w ∈ S ∧ u ∉ S then (1 : ℝ) else 0))
      else 0) = 2 * (G.edgeCutCount S : ℝ) := by
  have hterm : ∀ u w : V,
      (if G.Adj u w then
        ((if u ∈ S ∧ w ∉ S then (1 : ℝ) else 0) +
          (if w ∈ S ∧ u ∉ S then (1 : ℝ) else 0)) else 0) =
      (if u ∈ S ∧ w ∉ S ∧ G.Adj u w then (1 : ℝ) else 0) +
        (if w ∈ S ∧ u ∉ S ∧ G.Adj u w then (1 : ℝ) else 0) := fun u w ↦ by
    by_cases hu : u ∈ S <;> by_cases hw : w ∈ S <;> by_cases huw : G.Adj u w <;>
      simp [hu, hw, huw]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ u : V, ∑ w : V, if u ∈ S ∧ w ∉ S ∧ G.Adj u w then (1 : ℝ) else 0) =
      (G.edgeCutCount S : ℝ) := by
    rw [G.edgeCutCount_eq_card_filter, Finset.card_filter,
      ← Fintype.sum_prod_type
        (fun p : V × V ↦ if p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 then 1 else 0)]
    simp
  have h2 : (∑ u : V, ∑ w : V, if w ∈ S ∧ u ∉ S ∧ G.Adj u w then (1 : ℝ) else 0) =
      (G.edgeCutCount S : ℝ) := by
    rw [Finset.sum_comm]
    have hswap : ∀ w u : V,
        (if w ∈ S ∧ u ∉ S ∧ G.Adj u w then (1 : ℝ) else 0) =
          (if w ∈ S ∧ u ∉ S ∧ G.Adj w u then (1 : ℝ) else 0) := fun w u ↦ by
      simp [G.adj_comm]
    simp_rw [hswap]
    rw [G.edgeCutCount_eq_card_filter, Finset.card_filter,
      ← Fintype.sum_prod_type
        (fun p : V × V ↦ if p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 then 1 else 0)]
    simp
  rw [h1, h2, two_mul]

/-- **Pairwise-disjoint non-expanding sets lower bound on threshold rank**: if
`S : Fin k → Finset V` are pairwise disjoint nonempty vertex sets in a `d`-regular graph (`1 ≤ d`)
each satisfying `(G.edgeCutCount (S j) : ℝ) ≤ ε * d * (S j).card`, then
`k ≤ thresholdRank G (1 - 2 * ε)`. -/
theorem le_thresholdRank_of_pairwiseDisjoint_nonexpanding {V : Type*} [Fintype V]
    [DecidableEq V] {k : ℕ} {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) {S : Fin k → Finset V}
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hne : ∀ j, (S j).Nonempty) {ε : ℝ}
    (hcut : ∀ j, (G.edgeCutCount (S j) : ℝ) ≤ ε * (d : ℝ) * (S j).card) :
    k ≤ thresholdRank G (1 - 2 * ε) := by
  let v : Fin k → EuclideanSpace ℝ V :=
    fun j ↦ WithLp.toLp 2 fun u ↦ if u ∈ S j then (1 : ℝ) else 0
  have hv_inner : ∀ i j : Fin k,
      inner ℝ (v i) (v j) = if i = j then ((S i).card : ℝ) else 0 := fun i j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    by_cases hij : i = j
    · subst hij
      simp [v]
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hui : u ∈ S i
      · have huj : u ∉ S j := Finset.disjoint_left.mp (hdisj hij) hui
        simp [v, hui, huj]
      · simp [v, hui]
  have hv_ne : ∀ j : Fin k, v j ≠ 0 := fun j h0 ↦ by
    obtain ⟨u, hu⟩ := hne j
    have hval := congrArg (fun z : EuclideanSpace ℝ V ↦ z u) h0
    simp [v, hu] at hval
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hinner : inner ℝ (v j) (∑ i : Fin k, c i • v i) = 0 := by
      rw [hc, inner_zero_right]
    rw [inner_sum] at hinner
    simp only [inner_smul_right] at hinner
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by
      simp [hv_inner j i, hij.symm]) (by simp)] at hinner
    rw [hv_inner j j] at hinner
    simp only [↓reduceIte] at hinner
    have hpos : (0 : ℝ) < ((S j).card : ℝ) := Nat.cast_pos.mpr (hne j).card_pos
    exact (mul_eq_zero.mp hinner).resolve_right hpos.ne'
  let W : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ (Set.range v)
  have hW_dim : Module.finrank ℝ W = k := by
    rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  rw [← hW_dim]
  refine le_thresholdRank_of_subspace_rayleigh G (1 - 2 * ε) W fun x hxW ↦ ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hxW
  have hx_norm_sq : ‖∑ j : Fin k, c j • v j‖ ^ 2 =
      ∑ j : Fin k, c j ^ 2 * ((S j).card : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j (fun i _ hij ↦ by
      simp [inner_smul_left, inner_smul_right, hv_inner j i, hij.symm]) (by simp)]
    rw [inner_smul_left, inner_smul_right, conj_trivial, hv_inner j j]
    simp only [↓reduceIte]
    ring
  let xf : V → ℝ := fun z ↦ ∑ j : Fin k, if z ∈ S j then c j else 0
  have hxf_eq : (∑ j : Fin k, c j • v j).ofLp = xf := by
    ext z
    simp [xf, v]
  have hx_inner_eq :
      inner ℝ (∑ j : Fin k, c j • v j)
          (Matrix.toEuclideanLin G.normSymmAdjMatrix (∑ j : Fin k, c j • v j)) =
        xf ⬝ᵥ (G.normSymmAdjMatrix *ᵥ xf) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, hxf_eq, dotProduct_comm]
  have hxf_dot : xf ⬝ᵥ xf = ‖∑ j : Fin k, c j • v j‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      hxf_eq]
  have hdir := dotProduct_sub_normSymmAdjMatrix_of_regular G hreg hd xf
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let term : V → V → Fin k → ℝ := fun u w j ↦
    c j ^ 2 * (if G.Adj u w then
      ((if u ∈ S j ∧ w ∉ S j then (1 : ℝ) else 0) +
        (if w ∈ S j ∧ u ∉ S j then (1 : ℝ) else 0)) else 0)
  have hsum_bd : (∑ u : V, ∑ w : V, if G.Adj u w then (xf u - xf w) ^ 2 else 0) ≤
      4 * ∑ j : Fin k, c j ^ 2 * (G.edgeCutCount (S j) : ℝ) := by
    calc (∑ u : V, ∑ w : V, if G.Adj u w then (xf u - xf w) ^ 2 else 0)
        ≤ ∑ u : V, ∑ w : V, 2 * ∑ j : Fin k, term u w j := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
          split_ifs with huw
          · refine (sq_sub_le_two_sum_indicator hdisj c u w).trans_eq ?_
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ by simp [term, huw]
          · simp [term, huw]
      _ = 2 * ∑ j : Fin k, c j ^ 2 *
            (∑ u : V, ∑ w : V, if G.Adj u w then
              ((if u ∈ S j ∧ w ∉ S j then (1 : ℝ) else 0) +
                (if w ∈ S j ∧ u ∉ S j then (1 : ℝ) else 0)) else 0) := by
          simp_rw [← Finset.mul_sum]
          congr 1
          calc (∑ u : V, ∑ w : V, ∑ j : Fin k, term u w j)
              = ∑ u : V, ∑ j : Fin k, ∑ w : V, term u w j :=
                  Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
            _ = ∑ j : Fin k, ∑ u : V, ∑ w : V, term u w j := Finset.sum_comm
            _ = ∑ j : Fin k, c j ^ 2 *
                  (∑ u : V, ∑ w : V, if G.Adj u w then
                    ((if u ∈ S j ∧ w ∉ S j then (1 : ℝ) else 0) +
                      (if w ∈ S j ∧ u ∉ S j then (1 : ℝ) else 0)) else 0) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  simp only [term, ← Finset.mul_sum]
      _ = 4 * ∑ j : Fin k, c j ^ 2 * (G.edgeCutCount (S j) : ℝ) := by
          simp_rw [sum_adj_cut_indicators_eq]
          rw [Finset.mul_sum]
          calc ∑ j : Fin k, 2 * (c j ^ 2 * (2 * (G.edgeCutCount (S j) : ℝ)))
              = ∑ j : Fin k, 4 * (c j ^ 2 * (G.edgeCutCount (S j) : ℝ)) :=
                  Finset.sum_congr rfl fun j _ ↦ by ring
            _ = 4 * ∑ j : Fin k, c j ^ 2 * (G.edgeCutCount (S j) : ℝ) := by
                  rw [← Finset.mul_sum]
  have hdiff_le : xf ⬝ᵥ xf - xf ⬝ᵥ (G.normSymmAdjMatrix *ᵥ xf) ≤
      2 * ε * ∑ j : Fin k, c j ^ 2 * ((S j).card : ℝ) := by
    calc xf ⬝ᵥ xf - xf ⬝ᵥ (G.normSymmAdjMatrix *ᵥ xf)
        = (1 / (2 * (d : ℝ))) *
            ∑ u : V, ∑ w : V, if G.Adj u w then (xf u - xf w) ^ 2 else 0 := hdir
      _ ≤ (1 / (2 * (d : ℝ))) * (4 * ∑ j : Fin k, c j ^ 2 * (G.edgeCutCount (S j) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ ≤ (1 / (2 * (d : ℝ))) *
            (4 * ∑ j : Fin k, c j ^ 2 * (ε * (d : ℝ) * ((S j).card : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            (by positivity)
          exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcut j) (sq_nonneg _)
      _ = 2 * ε * ∑ j : Fin k, c j ^ 2 * ((S j).card : ℝ) := by
          have hpull : ∑ j : Fin k, c j ^ 2 * (ε * (d : ℝ) * ((S j).card : ℝ)) =
              (ε * (d : ℝ)) * ∑ j : Fin k, c j ^ 2 * ((S j).card : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hpull]
          field_simp [hd_pos.ne']
          ring
  have hxx_sum : xf ⬝ᵥ xf = ∑ j : Fin k, c j ^ 2 * ((S j).card : ℝ) := hxf_dot.trans hx_norm_sq
  rw [← hxx_sum] at hdiff_le
  rw [hx_inner_eq, ← hxf_dot, sub_mul, one_mul, mul_assoc]
  linarith [hdiff_le]

end SubspaceAndDisjointBounds

/-! ### 4. Spectral Projection Energy, Lazy-Walk Variance, and Delocalized Lower Bounds -/

section SpectralVarianceAndDelocalized

private lemma spectral_quad_for_eigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hb : ∀ i : Fin (Fintype.card V),
      G.normSymmAdjMatrix *ᵥ ⇑(b i) = G.normAdjEigenvalue i • ⇑(b i))
    (y : V → ℝ) :
    let yL : EuclideanSpace ℝ V := WithLp.toLp 2 y
    (y ⬝ᵥ y = ∑ i : Fin (Fintype.card V), (b.repr yL i) ^ 2) ∧
      (y ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y) =
        ∑ i : Fin (Fintype.card V), G.normAdjEigenvalue i * (b.repr yL i) ^ 2) := by
  intro yL
  have hnorm : y ⬝ᵥ y = ∑ i : Fin (Fintype.card V), (b.repr yL i) ^ 2 := by
    calc y ⬝ᵥ y = ‖yL‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [yL, dotProduct, Real.norm_eq_abs, sq]
      _ = ‖b.repr yL‖ ^ 2 := (LinearIsometryEquiv.norm_map b.repr yL).symm ▸ rfl
      _ = ∑ i : Fin (Fintype.card V), (b.repr yL i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs, sq_abs]
  have hrepr : ∀ i : Fin (Fintype.card V),
      b.repr (Matrix.toEuclideanLin G.normSymmAdjMatrix yL) i =
        G.normAdjEigenvalue i * b.repr yL i := fun i ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply, yL]
    rw [dotProduct_comm, ← G.isSymm_normSymmAdjMatrix.dotProduct_mulVec_comm, hb i,
      dotProduct_smul, smul_eq_mul]
  have hquad : y ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y) =
      ∑ i : Fin (Fintype.card V), G.normAdjEigenvalue i * (b.repr yL i) ^ 2 := by
    calc y ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y)
        = ⟪yL, Matrix.toEuclideanLin G.normSymmAdjMatrix yL⟫_ℝ := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]; rfl
      _ = ⟪b.repr yL, b.repr (Matrix.toEuclideanLin G.normSymmAdjMatrix yL)⟫_ℝ :=
          (b.repr.inner_map_map _ _).symm
      _ = ∑ i : Fin (Fintype.card V), G.normAdjEigenvalue i * (b.repr yL i) ^ 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          simp only [dotProduct, hrepr]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨hnorm, hquad⟩

/-- Exact Rayleigh identity for a subset indicator vector `1_S` in a `d`-regular graph (`1 ≤ d`):
`1_S ⬝ᵥ (G.normSymmAdjMatrix *ᵥ 1_S) = S.card - G.edgeCutCount S / d`. -/
theorem dotProduct_normSymmAdjMatrix_indicator_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (S : Finset V) :
    let x : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
    x ⬝ᵥ (G.normSymmAdjMatrix *ᵥ x) = (S.card : ℝ) - (G.edgeCutCount S : ℝ) / (d : ℝ) := by
  intro x
  have hdir := dotProduct_sub_normSymmAdjMatrix_of_regular G hreg hd x
  have hxx : x ⬝ᵥ x = (S.card : ℝ) := by
    simp [dotProduct, x]
  have hsum : (∑ u : V, ∑ w : V, if G.Adj u w then (x u - x w) ^ 2 else 0) =
      2 * (G.edgeCutCount S : ℝ) := by
    have hpt : ∀ u w : V,
        (if G.Adj u w then (x u - x w) ^ 2 else 0) =
          (if G.Adj u w then ((if u ∈ S ∧ w ∉ S then (1 : ℝ) else 0) +
            (if w ∈ S ∧ u ∉ S then (1 : ℝ) else 0)) else 0) := fun u w ↦ by
      dsimp only [x]
      by_cases hu : u ∈ S <;> by_cases hw : w ∈ S <;> by_cases huw : G.Adj u w <;>
        simp [hu, hw, huw]
    simp_rw [hpt]
    exact sum_adj_cut_indicators_eq G S
  rw [hxx, hsum] at hdir
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  linarith [show (1 / (2 * (d : ℝ))) * (2 * (G.edgeCutCount S : ℝ)) =
    (G.edgeCutCount S : ℝ) / (d : ℝ) by field_simp [hd_ne]]

/-- Indicator Rayleigh lower bound for small non-expanding sets in a `d`-regular graph (`1 ≤ d`):
if `1 ≤ S.card`, `2 * S.card ≤ Fintype.card V`, and `cheegerCutRatio G S ≤ ε`, then
`(1 - ε) * S.card ≤ 1_S ⬝ᵥ (G.normSymmAdjMatrix *ᵥ 1_S)`. -/
theorem one_sub_mul_card_le_dotProduct_normSymmAdjMatrix_indicator {V : Type*} [Fintype V]
    [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) {S : Finset V}
    (hS1 : 1 ≤ S.card) (hS2 : 2 * S.card ≤ Fintype.card V) {ε : ℝ}
    (hε : cheegerCutRatio G S ≤ ε) :
    let x : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
    (1 - ε) * (S.card : ℝ) ≤ x ⬝ᵥ (G.normSymmAdjMatrix *ᵥ x) := by
  intro x
  have hcond := (G.cheegerCutRatio_eq_of_regular_of_card_le_half hreg hd hS1 hS2).2
  have hid := dotProduct_normSymmAdjMatrix_indicator_eq G hreg hd S
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcut_div : (G.edgeCutCount S : ℝ) / (d : ℝ) ≤ ε * (S.card : ℝ) := by
    have h1 : (G.edgeCutCount S : ℝ) / ((d : ℝ) * (S.card : ℝ)) ≤ ε := hcond ▸ hε
    have hs_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS1
    calc (G.edgeCutCount S : ℝ) / (d : ℝ)
        = ((G.edgeCutCount S : ℝ) / ((d : ℝ) * (S.card : ℝ))) * (S.card : ℝ) := by
          field_simp [hd_pos.ne', hs_pos.ne']
      _ ≤ ε * (S.card : ℝ) := mul_le_mul_of_nonneg_right h1 hs_pos.le
  change (1 - ε) * (S.card : ℝ) ≤ x ⬝ᵥ (G.normSymmAdjMatrix *ᵥ x)
  rw [hid]
  linarith

private lemma indicator_spectral_quad {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hb : ∀ i : Fin (Fintype.card V),
      G.normSymmAdjMatrix *ᵥ ⇑(b i) = G.normAdjEigenvalue i • ⇑(b i))
    (S : Finset V) :
    let x : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
    let xL : EuclideanSpace ℝ V := WithLp.toLp 2 x
    (S.card : ℝ) = ∑ i : Fin (Fintype.card V), (b.repr xL i) ^ 2 ∧
      x ⬝ᵥ (G.normSymmAdjMatrix *ᵥ x) =
        ∑ i : Fin (Fintype.card V), G.normAdjEigenvalue i * (b.repr xL i) ^ 2 := by
  intro x xL
  obtain ⟨hnorm, hquad⟩ := spectral_quad_for_eigenbasis G b hb x
  have hxx : x ⬝ᵥ x = (S.card : ℝ) := by simp [dotProduct, x]
  exact ⟨hxx.symm.trans hnorm, hquad⟩

/-- **Spectral projection energy bound for non-expanding sets**: for a `d`-regular graph (`1 ≤ d`),
a subset `S` with `1 ≤ S.card`, `2 * S.card ≤ Fintype.card V`, `cheegerCutRatio G S ≤ ε`, any
orthonormal eigenbasis `b` of `G.normSymmAdjMatrix`, and any `τ < 1`,
`(1 - ε / (1 - τ)) * S.card ≤ ∑ i with τ ≤ μ_i(G), (b.repr (toLp 2 1_S) i) ^ 2`. -/
theorem spectralProj_energy_ge_of_nonexpanding {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) {S : Finset V}
    (hS1 : 1 ≤ S.card) (hS2 : 2 * S.card ≤ Fintype.card V) {ε : ℝ}
    (hε : cheegerCutRatio G S ≤ ε)
    (b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hb : ∀ i : Fin (Fintype.card V),
      G.normSymmAdjMatrix *ᵥ ⇑(b i) = G.normAdjEigenvalue i • ⇑(b i))
    {τ : ℝ} (hτ : τ < 1) :
    let xL : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ if v ∈ S then (1 : ℝ) else 0
    (1 - ε / (1 - τ)) * (S.card : ℝ) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ τ ≤ G.normAdjEigenvalue i),
        (b.repr xL i) ^ 2 := by
  classical
  intro xL
  obtain ⟨hnorm, hquad⟩ := indicator_spectral_quad G b hb S
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin (Fintype.card V))))
    (p := fun i ↦ τ ≤ G.normAdjEigenvalue i)
    (f := fun i ↦ (b.repr xL i) ^ 2)
  have hsplit_q := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin (Fintype.card V))))
    (p := fun i ↦ τ ≤ G.normAdjEigenvalue i)
    (f := fun i ↦ G.normAdjEigenvalue i * (b.repr xL i) ^ 2)
  let E_ge : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ τ ≤ G.normAdjEigenvalue i),
    (b.repr xL i) ^ 2
  let E_lt : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ τ ≤ G.normAdjEigenvalue i),
    (b.repr xL i) ^ 2
  have hE_sum : E_ge + E_lt = (S.card : ℝ) := by
    simpa [E_ge, E_lt] using hsplit.trans hnorm.symm
  have hge_bd : (∑ i ∈ Finset.univ.filter (fun i ↦ τ ≤ G.normAdjEigenvalue i),
      G.normAdjEigenvalue i * (b.repr xL i) ^ 2) ≤ E_ge :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_of_le_one_left (sq_nonneg _) (G.normAdjEigenvalue_le_one i)
  have hlt_bd : (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ τ ≤ G.normAdjEigenvalue i),
      G.normAdjEigenvalue i * (b.repr xL i) ^ 2) ≤ τ * E_lt := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_lt : G.normAdjEigenvalue i < τ := not_le.mp (Finset.mem_filter.mp hi).2
    exact mul_le_mul_of_nonneg_right hi_lt.le (sq_nonneg _)
  have hray := one_sub_mul_card_le_dotProduct_normSymmAdjMatrix_indicator G hreg hd hS1 hS2 hε
  dsimp only at hray
  have hcomb : (1 - ε) * (S.card : ℝ) ≤ E_ge + τ * E_lt := by
    linarith [hray, hquad, hsplit_q, hge_bd, hlt_bd]
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ
  have hmul : (1 - τ - ε) * (S.card : ℝ) ≤ (1 - τ) * E_ge := by
    calc (1 - τ - ε) * (S.card : ℝ)
        = (1 - ε) * (S.card : ℝ) - τ * (S.card : ℝ) := by ring
      _ ≤ (E_ge + τ * E_lt) - τ * (S.card : ℝ) := sub_le_sub_right hcomb _
      _ = (1 - τ) * E_ge := by rw [← hE_sum]; ring
  calc (1 - ε / (1 - τ)) * (S.card : ℝ)
      = ((1 - τ - ε) * (S.card : ℝ)) / (1 - τ) := by field_simp [h1τ.ne']
    _ ≤ ((1 - τ) * E_ge) / (1 - τ) := div_le_div_of_nonneg_right hmul h1τ.le
    _ = E_ge := by field_simp [h1τ.ne']

/-- Symmetric lazy random-walk matrix `W(G) = (1 / 2) • (1 + G.normSymmAdjMatrix)`. -/
@[expose] noncomputable def lazyWalkMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  (1 / 2 : ℝ) • (1 + G.normSymmAdjMatrix)

/-- Definitional expansion of `PaperLib.SimpleGraph.lazyWalkMatrix`. -/
theorem lazyWalkMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    lazyWalkMatrix G = (1 / 2 : ℝ) • (1 + G.normSymmAdjMatrix) := rfl

/-- Powers of `lazyWalkMatrix G` act diagonally on any eigenbasis of `G.normSymmAdjMatrix` with
eigenvalues `((1 + G.normAdjEigenvalue i) / 2) ^ t`. -/
theorem lazyWalkMatrix_pow_mulVec_eigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hb : ∀ i : Fin (Fintype.card V),
      G.normSymmAdjMatrix *ᵥ ⇑(b i) = G.normAdjEigenvalue i • ⇑(b i))
    (t : ℕ) (i : Fin (Fintype.card V)) :
    (lazyWalkMatrix G ^ t) *ᵥ ⇑(b i) =
      ((1 + G.normAdjEigenvalue i) / 2) ^ t • ⇑(b i) := by
  have h1 : lazyWalkMatrix G *ᵥ ⇑(b i) = ((1 + G.normAdjEigenvalue i) / 2) • ⇑(b i) := by
    rw [lazyWalkMatrix_def, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hb i]
    ext v
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h1, smul_smul, pow_succ,
      mul_comm]

/-- **Higher-order lazy-walk spectral variance bound**: for a `d`-regular graph (`1 ≤ d`), a subset
`S` with `1 ≤ S.card`, `2 * S.card ≤ Fintype.card V`, and `cheegerCutRatio G S ≤ ε ≤ 2`, any
orthonormal eigenbasis `b` of `G.normSymmAdjMatrix`, any `-1 ≤ τ`, and any `t : ℕ`,
`(1 - ε / 2) ^ t * S.card ≤ ∑_{τ ≤ μ_i} ((1 + μ_i) / 2) ^ t * (b.repr (toLp 2 1_S) i) ^ 2 +
((1 + τ) / 2) ^ t * S.card`. -/
theorem lazyWalk_pow_variance_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) {S : Finset V}
    (hS1 : 1 ≤ S.card) (hS2 : 2 * S.card ≤ Fintype.card V) {ε : ℝ}
    (hε : cheegerCutRatio G S ≤ ε) (hε2 : ε ≤ 2)
    (b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hb : ∀ i : Fin (Fintype.card V),
      G.normSymmAdjMatrix *ᵥ ⇑(b i) = G.normAdjEigenvalue i • ⇑(b i))
    {τ : ℝ} (hτ : -1 ≤ τ) (t : ℕ) :
    let xL : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ if v ∈ S then (1 : ℝ) else 0
    (1 - ε / 2) ^ t * (S.card : ℝ) ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ τ ≤ G.normAdjEigenvalue i),
        ((1 + G.normAdjEigenvalue i) / 2) ^ t * (b.repr xL i) ^ 2) +
        ((1 + τ) / 2) ^ t * (S.card : ℝ) := by
  classical
  intro xL
  obtain ⟨hnorm, hquad⟩ := indicator_spectral_quad G b hb S
  have hs_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS1
  let w : Fin (Fintype.card V) → ℝ := fun i ↦ (b.repr xL i) ^ 2 / (S.card : ℝ)
  let z : Fin (Fintype.card V) → ℝ := fun i ↦ (1 + G.normAdjEigenvalue i) / 2
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin (Fintype.card V))), 0 ≤ w i :=
    fun i _ ↦ div_nonneg (sq_nonneg _) hs_pos.le
  have hw_sum : ∑ i : Fin (Fintype.card V), w i = 1 := by
    simp only [w, ← Finset.sum_div]
    rw [← hnorm, div_self hs_pos.ne']
  have hz_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin (Fintype.card V))), 0 ≤ z i :=
    fun i _ ↦ by dsimp only [z]; linarith [G.neg_one_le_normAdjEigenvalue i]
  have hjensen := Real.pow_arith_mean_le_arith_mean_pow Finset.univ w z hw_nonneg hw_sum
    hz_nonneg t
  have hray := one_sub_mul_card_le_dotProduct_normSymmAdjMatrix_indicator G hreg hd hS1 hS2 hε
  dsimp only at hray
  have hmean_ge : 1 - ε / 2 ≤ ∑ i : Fin (Fintype.card V), w i * z i := by
    have hrewrite : ∑ i : Fin (Fintype.card V), w i * z i =
        ((S.card : ℝ) + (fun v ↦ if v ∈ S then (1 : ℝ) else 0) ⬝ᵥ
          (G.normSymmAdjMatrix *ᵥ fun v ↦ if v ∈ S then (1 : ℝ) else 0)) /
          (2 * (S.card : ℝ)) := by
      have hterm : ∀ i : Fin (Fintype.card V), w i * z i =
          ((b.repr xL i) ^ 2 + G.normAdjEigenvalue i * (b.repr xL i) ^ 2) /
            (2 * (S.card : ℝ)) := fun i ↦ by
        dsimp only [w, z]
        ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
      rw [← hnorm, ← hquad]
    rw [hrewrite, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (S.card : ℝ))]
    linarith
  have hpow_ge : (1 - ε / 2) ^ t ≤ ∑ i : Fin (Fintype.card V), w i * z i ^ t :=
    (pow_le_pow_left₀ (by linarith) hmean_ge t).trans hjensen
  have htotal_ge : (1 - ε / 2) ^ t * (S.card : ℝ) ≤
      ∑ i : Fin (Fintype.card V), z i ^ t * (b.repr xL i) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hpow_ge hs_pos.le
    rw [Finset.sum_mul] at hmul
    refine hmul.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    dsimp only [w]
    rw [mul_assoc, mul_comm (z i ^ t), ← mul_assoc, div_mul_cancel₀ _ hs_pos.ne', mul_comm]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin (Fintype.card V))))
    (p := fun i ↦ τ ≤ G.normAdjEigenvalue i)
    (f := fun i ↦ z i ^ t * (b.repr xL i) ^ 2)
  have hlt_bd : (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ τ ≤ G.normAdjEigenvalue i),
      z i ^ t * (b.repr xL i) ^ 2) ≤ ((1 + τ) / 2) ^ t * (S.card : ℝ) := by
    have h1 : (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ τ ≤ G.normAdjEigenvalue i),
        z i ^ t * (b.repr xL i) ^ 2) ≤
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ τ ≤ G.normAdjEigenvalue i),
          ((1 + τ) / 2) ^ t * (b.repr xL i) ^ 2 := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_lt : G.normAdjEigenvalue i < τ := not_le.mp (Finset.mem_filter.mp hi).2
      have hzi_le : z i ≤ (1 + τ) / 2 := by dsimp only [z]; linarith
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hz_nonneg i (Finset.mem_univ i)) hzi_le t) (sq_nonneg _)
    have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ τ ≤ G.normAdjEigenvalue i),
        ((1 + τ) / 2) ^ t * (b.repr xL i) ^ 2 ≤
        ((1 + τ) / 2) ^ t * ∑ i : Fin (Fintype.card V), (b.repr xL i) ^ 2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
        (pow_nonneg (by linarith) t)
    exact h1.trans (h2.trans_eq (by rw [← hnorm]))
  linarith [htotal_ge, hsplit, hlt_bd]

private lemma sum_proj_sq_le_of_delocalized {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    {τ B : ℝ}
    (hdeloc : ∀ i : Fin (Fintype.card V), τ ≤ G.normAdjEigenvalue i →
      ∀ v : V, (b i v) ^ 2 ≤ B / Fintype.card V)
    (S : Finset V) :
    let xL : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ if v ∈ S then (1 : ℝ) else 0
    (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ τ ≤ G.normAdjEigenvalue i),
      (b.repr xL i) ^ 2) ≤ (thresholdRank G τ : ℝ) * (B / Fintype.card V) * (S.card : ℝ) ^ 2 := by
  classical
  intro xL
  have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ τ ≤ G.normAdjEigenvalue i),
      (b.repr xL i) ^ 2 ≤ (B / Fintype.card V) * (S.card : ℝ) ^ 2 := fun i hi ↦ by
    have hiτ : τ ≤ G.normAdjEigenvalue i := (Finset.mem_filter.mp hi).2
    have hinner : b.repr xL i = ∑ v ∈ S, b i v := by
      rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      simp [xL, Finset.sum_ite_mem]
    rw [hinner]
    have hcs : (∑ v ∈ S, b i v) ^ 2 ≤ (S.card : ℝ) * ∑ v ∈ S, (b i v) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun v ↦ b i v)
    have hsum_bd : ∑ v ∈ S, (b i v) ^ 2 ≤ (S.card : ℝ) * (B / Fintype.card V) := by
      calc ∑ v ∈ S, (b i v) ^ 2
          ≤ ∑ _ ∈ S, (B / Fintype.card V) := Finset.sum_le_sum fun v _ ↦ hdeloc i hiτ v
        _ = (S.card : ℝ) * (B / Fintype.card V) := by simp [nsmul_eq_mul]
    calc (∑ v ∈ S, b i v) ^ 2
        ≤ (S.card : ℝ) * ∑ v ∈ S, (b i v) ^ 2 := hcs
      _ ≤ (S.card : ℝ) * ((S.card : ℝ) * (B / Fintype.card V)) :=
          mul_le_mul_of_nonneg_left hsum_bd (Nat.cast_nonneg _)
      _ = (B / Fintype.card V) * (S.card : ℝ) ^ 2 := by ring
  calc (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ τ ≤ G.normAdjEigenvalue i),
        (b.repr xL i) ^ 2)
      ≤ ∑ _ ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ τ ≤ G.normAdjEigenvalue i),
          (B / Fintype.card V) * (S.card : ℝ) ^ 2 := Finset.sum_le_sum hterm
    _ = (thresholdRank G τ : ℝ) * (B / Fintype.card V) * (S.card : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, thresholdRank_def]
        ring

private lemma le_thresholdRank_of_energy_ge_delocalized {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hS1 : 1 ≤ S.card) (hS2 : 2 * S.card ≤ Fintype.card V) {δ : ℝ}
    (hδ : 0 < δ) (hSδ : (S.card : ℝ) ≤ δ * Fintype.card V)
    (b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    {τ B c : ℝ} (hB : 0 < B)
    (hdeloc : ∀ i : Fin (Fintype.card V), τ ≤ G.normAdjEigenvalue i →
      ∀ v : V, (b i v) ^ 2 ≤ B / Fintype.card V)
    (henergy : c * (S.card : ℝ) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ τ ≤ G.normAdjEigenvalue i),
        (b.repr (WithLp.toLp 2 fun v ↦ if v ∈ S then (1 : ℝ) else 0) i) ^ 2) :
    c / (B * δ) ≤ (thresholdRank G τ : ℝ) := by
  have hupper := sum_proj_sq_le_of_delocalized G b hdeloc S
  have hchain : c * (S.card : ℝ) ≤
      (thresholdRank G τ : ℝ) * (B / Fintype.card V) * (S.card : ℝ) ^ 2 :=
    henergy.trans hupper
  have hs_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS1
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V)
  have h1 : c ≤ (thresholdRank G τ : ℝ) * B * ((S.card : ℝ) / Fintype.card V) := by
    have hmul : c * (S.card : ℝ) ≤
        ((thresholdRank G τ : ℝ) * B * ((S.card : ℝ) / Fintype.card V)) * (S.card : ℝ) := by
      refine hchain.trans_eq ?_
      field_simp [hn_pos.ne']
    exact le_of_mul_le_mul_right hmul hs_pos
  have hratio_le : (S.card : ℝ) / Fintype.card V ≤ δ := (div_le_iff₀ hn_pos).mpr hSδ
  have h2 : c ≤ (thresholdRank G τ : ℝ) * (B * δ) := by
    calc c ≤ (thresholdRank G τ : ℝ) * B * ((S.card : ℝ) / Fintype.card V) := h1
      _ ≤ (thresholdRank G τ : ℝ) * B * δ :=
          mul_le_mul_of_nonneg_left hratio_le (mul_nonneg (Nat.cast_nonneg _) hB.le)
      _ = (thresholdRank G τ : ℝ) * (B * δ) := by ring
  exact (div_le_iff₀ (mul_pos hB hδ)).mpr h2

private lemma exists_attaining_smallSet {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hfloor : 1 ≤ Nat.floor (δ * Fintype.card V)) :
    ∃ S : Finset V, 1 ≤ S.card ∧ 2 * S.card ≤ Fintype.card V ∧
      (S.card : ℝ) ≤ δ * Fintype.card V ∧ cheegerCutRatio G S = smallSetExpansion G δ := by
  classical
  have hne : Nonempty V := by
    refine Fintype.card_pos_iff.mp ?_
    by_contra! h0
    have hcard0 : Fintype.card V = 0 := by omega
    rw [hcard0, Nat.cast_zero, mul_zero, Nat.floor_zero] at hfloor
    omega
  have hV : 2 ≤ Fintype.card V :=
    G.one_lt_card_of_regular (fun v ↦ by convert hreg.degree_eq v) hd
  obtain ⟨S, hS1, hSk, _, hSeq⟩ :=
    exists_finset_cheegerCutRatio_eq_smallSetExpansion G hV hfloor
  have hSδ : (S.card : ℝ) ≤ δ * Fintype.card V := by
    have hfloor_le : (Nat.floor (δ * Fintype.card V) : ℝ) ≤ δ * Fintype.card V :=
      Nat.floor_le (mul_nonneg hδ0.le (Nat.cast_nonneg _))
    have hSk_r : (S.card : ℝ) ≤ (Nat.floor (δ * Fintype.card V) : ℝ) := by exact_mod_cast hSk
    exact hSk_r.trans hfloor_le
  have hS2 : 2 * S.card ≤ Fintype.card V := by
    have h2r : (2 : ℝ) * (S.card : ℝ) ≤ (Fintype.card V : ℝ) := by
      have hn0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast h2r
  exact ⟨S, hS1, hS2, hSδ, hSeq⟩

/-- **Delocalized-eigenbasis threshold-rank lower bound (subset form)**: if `S` is a non-expanding
subset (`1 ≤ S.card`, `2 * S.card ≤ Fintype.card V`, `S.card ≤ δ * Fintype.card V`,
`cheegerCutRatio G S ≤ ε`) and the eigenbasis `b` satisfies `(b i v) ^ 2 ≤ B / Fintype.card V` for
all `i` with `τ ≤ G.normAdjEigenvalue i` (`B > 0`, `δ > 0`, `τ < 1`), then
`(1 - ε / (1 - τ)) / (B * δ) ≤ thresholdRank G τ`. -/
theorem le_thresholdRank_of_delocalized_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) {S : Finset V}
    (hS1 : 1 ≤ S.card) (hS2 : 2 * S.card ≤ Fintype.card V) {δ ε : ℝ}
    (hδ : 0 < δ) (hSδ : (S.card : ℝ) ≤ δ * Fintype.card V)
    (hε : cheegerCutRatio G S ≤ ε)
    (b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hb : ∀ i : Fin (Fintype.card V),
      G.normSymmAdjMatrix *ᵥ ⇑(b i) = G.normAdjEigenvalue i • ⇑(b i))
    {τ B : ℝ} (hτ : τ < 1) (hB : 0 < B)
    (hdeloc : ∀ i : Fin (Fintype.card V), τ ≤ G.normAdjEigenvalue i →
      ∀ v : V, (b i v) ^ 2 ≤ B / Fintype.card V) :
    (1 - ε / (1 - τ)) / (B * δ) ≤ (thresholdRank G τ : ℝ) :=
  le_thresholdRank_of_energy_ge_delocalized G hS1 hS2 hδ hSδ b hB hdeloc
    (spectralProj_energy_ge_of_nonexpanding G hreg hd hS1 hS2 hε b hb hτ)

/-- **Delocalized-eigenbasis threshold-rank lower bound (small-set expansion form)**: if
`0 < δ ≤ 1 / 2`, `1 ≤ Nat.floor (δ * Fintype.card V)`, `smallSetExpansion G δ ≤ ε`, and the
eigenbasis `b` satisfies `(b i v) ^ 2 ≤ B / Fintype.card V` for all `i` with
`τ ≤ G.normAdjEigenvalue i` (`B > 0`, `τ < 1`), then
`(1 - ε / (1 - τ)) / (B * δ) ≤ thresholdRank G τ`. -/
theorem le_thresholdRank_of_delocalized_smallSetExpansion {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hfloor : 1 ≤ Nat.floor (δ * Fintype.card V))
    (hΦ : smallSetExpansion G δ ≤ ε)
    (b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hb : ∀ i : Fin (Fintype.card V),
      G.normSymmAdjMatrix *ᵥ ⇑(b i) = G.normAdjEigenvalue i • ⇑(b i))
    {τ B : ℝ} (hτ : τ < 1) (hB : 0 < B)
    (hdeloc : ∀ i : Fin (Fintype.card V), τ ≤ G.normAdjEigenvalue i →
      ∀ v : V, (b i v) ^ 2 ≤ B / Fintype.card V) :
    (1 - ε / (1 - τ)) / (B * δ) ≤ (thresholdRank G τ : ℝ) := by
  obtain ⟨S, hS1, hS2, hSδ, hSeq⟩ := exists_attaining_smallSet G hreg hd hδ0 hδ hfloor
  exact le_thresholdRank_of_delocalized_set G hreg hd hS1 hS2 hδ0 hSδ
    (hSeq.le.trans hΦ) b hb hτ hB hdeloc

/-- **Arora--Barak--Steurer delocalized threshold-rank bound at `τ = 1 - 2 * ε`**: under the
hypotheses of `le_thresholdRank_of_delocalized_smallSetExpansion` with delocalization at
`τ = 1 - 2 * ε`, one has `1 / (2 * B * δ) ≤ thresholdRank G (1 - 2 * ε)`. -/
theorem le_thresholdRank_two_mul_of_delocalized_smallSetExpansion {V : Type*} [Fintype V]
    [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hfloor : 1 ≤ Nat.floor (δ * Fintype.card V))
    (hΦ : smallSetExpansion G δ ≤ ε)
    (b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hb : ∀ i : Fin (Fintype.card V),
      G.normSymmAdjMatrix *ᵥ ⇑(b i) = G.normAdjEigenvalue i • ⇑(b i))
    {B : ℝ} (hB : 0 < B)
    (hdeloc : ∀ i : Fin (Fintype.card V), 1 - 2 * ε ≤ G.normAdjEigenvalue i →
      ∀ v : V, (b i v) ^ 2 ≤ B / Fintype.card V) :
    1 / (2 * B * δ) ≤ (thresholdRank G (1 - 2 * ε) : ℝ) := by
  have hε0 : 0 ≤ ε := (smallSetExpansion_nonneg G δ).trans hΦ
  rcases hε0.eq_or_lt with rfl | hε_pos
  · simp only [mul_zero, sub_zero] at hdeloc ⊢
    obtain ⟨S, hS1, hS2, hSδ, hSeq⟩ := exists_attaining_smallSet G hreg hd hδ0 hδ hfloor
    have hS_zero : cheegerCutRatio G S = 0 :=
      le_antisymm (hSeq.le.trans hΦ) (cheegerCutRatio_nonneg G S)
    let xL : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ if v ∈ S then (1 : ℝ) else 0
    obtain ⟨hnorm, hquad⟩ := indicator_spectral_quad G b hb S
    have hray := one_sub_mul_card_le_dotProduct_normSymmAdjMatrix_indicator G hreg hd hS1 hS2
      hS_zero.le
    dsimp only at hray
    have hdiff0 : ∑ i : Fin (Fintype.card V),
        (1 - G.normAdjEigenvalue i) * (b.repr xL i) ^ 2 = 0 := by
      have hle0 : ∑ i : Fin (Fintype.card V),
          (1 - G.normAdjEigenvalue i) * (b.repr xL i) ^ 2 ≤ 0 := by
        have hsum_eq : ∑ i : Fin (Fintype.card V),
            (1 - G.normAdjEigenvalue i) * (b.repr xL i) ^ 2 =
            (S.card : ℝ) - (fun v ↦ if v ∈ S then (1 : ℝ) else 0) ⬝ᵥ
              (G.normSymmAdjMatrix *ᵥ fun v ↦ if v ∈ S then (1 : ℝ) else 0) := by
          rw [hnorm, hquad, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        linarith
      have hge0 : 0 ≤ ∑ i : Fin (Fintype.card V),
          (1 - G.normAdjEigenvalue i) * (b.repr xL i) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦
          mul_nonneg (sub_nonneg.mpr (G.normAdjEigenvalue_le_one i)) (sq_nonneg _)
      exact le_antisymm hle0 hge0
    have hterm0 : ∀ i : Fin (Fintype.card V),
        G.normAdjEigenvalue i < 1 → (b.repr xL i) ^ 2 = 0 := fun i hi ↦ by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (sub_nonneg.mpr (G.normAdjEigenvalue_le_one j)) (sq_nonneg _)).mp hdiff0
      exact (mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_left (sub_pos.mpr hi).ne'
    have henergy1 : (1 : ℝ) * (S.card : ℝ) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 1 ≤ G.normAdjEigenvalue i),
          (b.repr xL i) ^ 2 := by
      classical
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Fin (Fintype.card V))))
        (p := fun i ↦ 1 ≤ G.normAdjEigenvalue i)
        (f := fun i ↦ (b.repr xL i) ^ 2)
      have hlt0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 1 ≤ G.normAdjEigenvalue i),
          (b.repr xL i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hterm0 i (not_le.mp (Finset.mem_filter.mp hi).2)
      linarith [hnorm, hsplit, hlt0]
    have h2 := le_thresholdRank_of_energy_ge_delocalized G hS1 hS2 hδ0 hSδ b hB hdeloc henergy1
    have hhalf : 1 / (2 * B * δ) ≤ 1 / (B * δ) := by
      rw [div_le_div_iff₀ (by linarith [mul_pos hB hδ0]) (mul_pos hB hδ0)]
      linarith [mul_pos hB hδ0]
    exact hhalf.trans h2
  · have hτ : 1 - 2 * ε < 1 := by linarith
    have hbound := le_thresholdRank_of_delocalized_smallSetExpansion G hreg hd hδ0 hδ hfloor hΦ b hb
      hτ hB hdeloc
    have heq : (1 - ε / (1 - (1 - 2 * ε))) / (B * δ) = 1 / (2 * B * δ) := by
      field_simp [hε_pos.ne', hB.ne', hδ0.ne']
      ring
    exact heq ▸ hbound

end SpectralVarianceAndDelocalized

/-! ### 5. Concrete Witnesses and Non-Vacuity Examples -/

section Witnesses

/-- On the triangle `K_3 = (⊤ : SimpleGraph (Fin 3))`,
`thresholdRank (⊤ : SimpleGraph (Fin 3)) 0 = 1`. -/
theorem thresholdRank_top_fin_three_zero :
    thresholdRank (⊤ : SimpleGraph (Fin 3)) 0 = 1 := by
  classical
  rw [thresholdRank_def]
  have hfilt : (Finset.univ.filter fun i : Fin 3 ↦
      0 ≤ (⊤ : SimpleGraph (Fin 3)).normAdjEigenvalue i) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      normAdjEigenvalue_top_fin_three]
    fin_cases i <;> simp <;> norm_num
  change (Finset.univ.filter fun i : Fin 3 ↦
    0 ≤ (⊤ : SimpleGraph (Fin 3)).normAdjEigenvalue i).card = 1
  rw [hfilt, Finset.card_singleton]

private lemma isRegularOfDegree_cycleGraph_four :
    (cycleGraph 4).IsRegularOfDegree 2 := by
  intro v
  rw [← (cycleGraph 4).card_neighborFinset_eq_degree]
  fin_cases v <;> decide

private lemma normAdjEigenvalue_cycleGraph_four :
    (cycleGraph 4).normAdjEigenvalue = ![1, 0, 0, -1] := by
  ext i
  rw [(cycleGraph 4).normAdjEigenvalue_eq_normAdjMatrix_of_regular
    isRegularOfDegree_cycleGraph_four (by norm_num) i]
  simpa using congrFun eigenvalues₀_normAdjMatrix_cycleGraph_four i

/-- On the 4-cycle `cycleGraph 4`, `thresholdRank (cycleGraph 4) 0 = 3`. -/
theorem thresholdRank_cycleGraph_four_zero :
    thresholdRank (cycleGraph 4) 0 = 3 := by
  classical
  rw [thresholdRank_def]
  have hfilt : (Finset.univ.filter fun i : Fin 4 ↦
      0 ≤ (cycleGraph 4).normAdjEigenvalue i) = {0, 1, 2} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, normAdjEigenvalue_cycleGraph_four]
    fin_cases i <;> simp
  change (Finset.univ.filter fun i : Fin 4 ↦
    0 ≤ (cycleGraph 4).normAdjEigenvalue i).card = 3
  rw [hfilt]
  decide

/-- On the 4-cycle `cycleGraph 4`, `thresholdRank (cycleGraph 4) 1 = 1`. -/
theorem thresholdRank_cycleGraph_four_one :
    thresholdRank (cycleGraph 4) 1 = 1 := by
  classical
  rw [thresholdRank_def]
  have hfilt : (Finset.univ.filter fun i : Fin 4 ↦
      1 ≤ (cycleGraph 4).normAdjEigenvalue i) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      normAdjEigenvalue_cycleGraph_four]
    fin_cases i <;> simp
  change (Finset.univ.filter fun i : Fin 4 ↦
    1 ≤ (cycleGraph 4).normAdjEigenvalue i).card = 1
  rw [hfilt, Finset.card_singleton]

/-- On the 4-cycle `cycleGraph 4`, `thresholdRank (cycleGraph 4) (-1) = 4`. -/
theorem thresholdRank_cycleGraph_four_neg_one :
    thresholdRank (cycleGraph 4) (-1) = 4 := by
  classical
  rw [thresholdRank_def]
  have hfilt : (Finset.univ.filter fun i : Fin 4 ↦
      -1 ≤ (cycleGraph 4).normAdjEigenvalue i) = Finset.univ := by
    rw [Finset.filter_true_of_mem]
    intro i _
    rw [normAdjEigenvalue_cycleGraph_four]
    fin_cases i <;> simp
  change (Finset.univ.filter fun i : Fin 4 ↦
    -1 ≤ (cycleGraph 4).normAdjEigenvalue i).card = 4
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

private lemma not_connected_twoDisjointEdges : ¬ twoDisjointEdges.Connected := by
  intro hconn
  have hadj_div : ∀ {u v : Fin 4}, twoDisjointEdges.Adj u v → u.val / 2 = v.val / 2 :=
    fun h ↦ h.2
  have hwalk_div : ∀ {u v : Fin 4}, twoDisjointEdges.Walk u v → u.val / 2 = v.val / 2 :=
    @fun u v w ↦ by
      induction w with
      | nil => rfl
      | cons hadj _ ih => exact (hadj_div hadj).trans ih
  obtain ⟨w⟩ := hconn 0 2
  have hdiv := hwalk_div w
  revert hdiv
  decide

/-- On the disconnected 1-regular graph `twoDisjointEdges` (`K_2 ⊔ K_2`),
`thresholdRank twoDisjointEdges 1 = 2`. -/
theorem thresholdRank_twoDisjointEdges_one :
    thresholdRank twoDisjointEdges 1 = 2 := by
  classical
  rw [thresholdRank_one_eq_card_connectedComponent]
  have h01 : twoDisjointEdges.Reachable 0 1 := Adj.reachable (by decide)
  have h23 : twoDisjointEdges.Reachable 2 3 := Adj.reachable (by decide)
  have h02 : ¬ twoDisjointEdges.Reachable 0 2 := by
    intro ⟨w⟩
    have hdiv : ∀ {u v : Fin 4}, twoDisjointEdges.Walk u v → u.val / 2 = v.val / 2 :=
      @fun u v w' ↦ by
        induction w' with
        | nil => rfl
        | cons hadj _ ih => exact hadj.2.trans ih
    have h := hdiv w
    revert h
    decide
  let c0 := twoDisjointEdges.connectedComponentMk 0
  let c2 := twoDisjointEdges.connectedComponentMk 2
  have hne : c0 ≠ c2 := fun h ↦ h02 (ConnectedComponent.exact h)
  have huniv : (Finset.univ : Finset twoDisjointEdges.ConnectedComponent) = {c0, c2} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    induction c using ConnectedComponent.ind with
    | _ v =>
      fin_cases v
      · exact Or.inl rfl
      · exact Or.inl (ConnectedComponent.eq.mpr h01).symm
      · exact Or.inr rfl
      · exact Or.inr (ConnectedComponent.eq.mpr h23).symm
  rw [← Finset.card_univ, huniv, Finset.card_pair hne]

/-- Disconnected regular Cheeger and threshold-rank witness on `twoDisjointEdges` (`K_2 ⊔ K_2`):
`normLapSecondEigenvalue = 0`, `edgeCheegerConstant = 0`, and
`thresholdRank twoDisjointEdges 1 = 2`. -/
theorem cheeger_twoDisjointEdges :
    normLapSecondEigenvalue twoDisjointEdges = 0 ∧
      edgeCheegerConstant twoDisjointEdges = 0 ∧
      thresholdRank twoDisjointEdges 1 = 2 := by
  obtain ⟨hlam, hcheeg⟩ :=
    normLapSecondEigenvalue_eq_zero_and_edgeCheegerConstant_eq_zero_of_not_connected
      twoDisjointEdges not_connected_twoDisjointEdges
  exact ⟨hlam, hcheeg, thresholdRank_twoDisjointEdges_one⟩

/- Non-vacuity check: `K_2 ⊔ K_2` attains equality in
`le_thresholdRank_of_pairwiseDisjoint_nonexpanding` with `k = 2`, `S 0 = {0, 1}`, `S 1 = {2, 3}`,
`ε = 0`. -/
example :
    let S : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
    Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ j, (S j).Nonempty) ∧
      (∀ j, (twoDisjointEdges.edgeCutCount (S j) : ℝ) ≤ 0 * (1 : ℝ) * (S j).card) ∧
      2 = thresholdRank twoDisjointEdges (1 - 2 * 0) := by
  refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases j <;> decide
  · fin_cases j
    · have hcut : twoDisjointEdges.edgeCutCount ({0, 1} : Finset (Fin 4)) = 0 := by
        rw [twoDisjointEdges.edgeCutCount_eq_card_filter]; decide
      simp [hcut]
    · have hcut : twoDisjointEdges.edgeCutCount ({2, 3} : Finset (Fin 4)) = 0 := by
        rw [twoDisjointEdges.edgeCutCount_eq_card_filter]; decide
      simp [hcut]
  · simpa using thresholdRank_twoDisjointEdges_one.symm

/- Non-vacuity check: `C_4 = cycleGraph 4` satisfies the delocalized Fourier-basis
threshold-rank lower bound (`B = 1`, `δ = 1 / 2`, `ε = 1 / 2`, `τ = 0`). -/
example :
    (cycleGraph 4).IsRegularOfDegree 2 ∧
      smallSetExpansion (cycleGraph 4) (1 / 2) ≤ 1 / 2 ∧
      (1 - (1 / 2 : ℝ) / (1 - 0)) / (1 * (1 / 2)) ≤ (thresholdRank (cycleGraph 4) 0 : ℝ) := by
  refine ⟨isRegularOfDegree_cycleGraph_four, ?_, ?_⟩
  · rw [smallSetExpansion_half_eq_edgeCheegerConstant _ (by decide)]
    have hle : edgeCheegerConstant (cycleGraph 4) ≤ cheegerCutRatio (cycleGraph 4) {0, 1} :=
      edgeCheegerConstant_le_cheegerCutRatio (cycleGraph 4) (by decide) (by decide)
    have hratio : cheegerCutRatio (cycleGraph 4) {0, 1} = 1 / 2 := by
      rw [(cycleGraph 4).cheegerCutRatio_eq_of_regular_of_card_le_half
        isRegularOfDegree_cycleGraph_four (by norm_num) (by decide) (by decide) |>.2]
      have hcut : (cycleGraph 4).edgeCutCount {0, 1} = 2 := by
        rw [(cycleGraph 4).edgeCutCount_eq_card_filter]
        decide
      rw [hcut]
      norm_num
    linarith
  · rw [thresholdRank_cycleGraph_four_zero]
    norm_num

end Witnesses

end PaperLib.SimpleGraph
