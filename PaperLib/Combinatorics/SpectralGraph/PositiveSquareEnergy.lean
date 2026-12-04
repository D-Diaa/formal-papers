/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.CaroWeiPartition
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import PaperLib.LinearAlgebra.Matrix.SpectralPart
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import PaperLib.Combinatorics.SimpleGraph.Energy
import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Positive Square Energy of Finite Simple Graphs and Weighted Caro–Wei Bounds

Defines the positive and negative square energies `SimpleGraph.posSquareEnergy` and
`SimpleGraph.negSquareEnergy` on finite simple graphs, proves the general positive-part diagonal
lower bound `Matrix.IsHermitian.mul_sq_le_posPart_apply_self` and its connected-component Perron
consequence for graphs, packages the Caro–Wei random greedy partition into Mathlib's
`Finpartition` and `PMF` APIs, and establishes the Liu–Tang–Zhang (2026) weighted Caro–Wei
inequality and positive square-energy strengthening of Turán's theorem.

## Main declarations

- **Hermitian positive-part diagonal bound**: `Matrix.IsHermitian.mul_sq_le_posPart_apply_self`.
- **Graph positive & negative square energies**: `SimpleGraph.posSquareEnergy`,
  `SimpleGraph.negSquareEnergy`, `SimpleGraph.posSquareEnergy_eq_sum_pos_adjEigenvalues`,
  `SimpleGraph.posSquareEnergy_add_negSquareEnergy`, `SimpleGraph.Iso.posSquareEnergy_eq`,
  `SimpleGraph.posSquareEnergy_eq_sq_adjSpectralRadius_of_card_pos_eq_one`,
  `SimpleGraph.posSquareEnergy_completeEquipartiteGraph`,
  `SimpleGraph.posPart_adjMatrix_apply_self_pos_of_adj`.
- **Caro–Wei `Finpartition` & distribution**: `SimpleGraph.caroWeiFinpartition`,
  `SimpleGraph.sepEdgeWeightSum`, `SimpleGraph.caroWeiDist`,
  `SimpleGraph.weighted_caroWei_avg_sepEdgeWeightSum`,
  `SimpleGraph.weighted_caroWei_pmf_sepEdgeWeightSum`.
- **Liu–Tang–Zhang positive square-energy Turán bound**: `SimpleGraph.sqrt_posSquareEnergy_le`,
  `SimpleGraph.posSquareEnergy_le_sq`, and `Fin 3` / `K_{2,2}` witnesses.
-/

public section

open scoped ENNReal Matrix

/-! ### 1. Matrix Positive Spectral Part Diagonal Lower Bound -/

namespace Matrix

/-- For a real Hermitian matrix `Q` and a unit eigenvector `x` (`x ⬝ᵥ x = 1`) with nonnegative
eigenvalue `μ ≥ 0`, every diagonal entry of the positive spectral part `Q₊` satisfies
`Q₊ v v ≥ μ * (x v) ^ 2`. -/
theorem IsHermitian.mul_sq_le_posPart_apply_self {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsHermitian) {x : n → ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hx : x ⬝ᵥ x = 1) (hQx : Q *ᵥ x = μ • x) (v : n) :
    μ * x v ^ 2 ≤ hQ.posPart v v := by
  let y : n → ℝ := Pi.single v (1 : ℝ)
  let w : n → ℝ := y - x v • x
  have hQx_lin : Matrix.toEuclideanLin Q (WithLp.toLp 2 x) = μ • WithLp.toLp 2 x := by
    ext i
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun hQx i
  have hP_lin := hQ.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun t : ℝ ↦ max t 0) hQx_lin
  have hP_x : hQ.posPart *ᵥ x = μ • x := by
    rw [hQ.posPart_def]
    ext i
    have hi := congrArg (fun u : EuclideanSpace ℝ n ↦ u.ofLp i) hP_lin
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.ofReal_real_eq_id, id_eq,
      max_eq_left hμ] using hi
  have hyx : x ⬝ᵥ y = x v := by simp [y]
  have hxw : x ⬝ᵥ w = 0 := by
    simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, hyx, hx, mul_one, sub_self]
  have hxPx : x ⬝ᵥ (hQ.posPart *ᵥ x) = μ := by
    rw [hP_x, dotProduct_smul, smul_eq_mul, hx, mul_one]
  have hxPw : x ⬝ᵥ (hQ.posPart *ᵥ w) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ.posPart_transpose, hP_x, smul_dotProduct,
      smul_eq_mul, hxw, mul_zero]
  have hwPx : w ⬝ᵥ (hQ.posPart *ᵥ x) = 0 := by
    rw [hP_x, dotProduct_smul, smul_eq_mul, dotProduct_comm, hxw, mul_zero]
  have hw_nn : 0 ≤ w ⬝ᵥ (hQ.posPart *ᵥ w) := by
    simpa only [star_trivial] using hQ.posPart_posSemidef.dotProduct_mulVec_nonneg w
  have hy_diag : y ⬝ᵥ (hQ.posPart *ᵥ y) = hQ.posPart v v := by
    rw [Matrix.mulVec_single, op_smul_eq_smul, one_smul, single_dotProduct, one_mul]
    rfl
  have hy_split : y = x v • x + w := by ext i; simp [w]
  have hy_expand : y ⬝ᵥ (hQ.posPart *ᵥ y) = μ * x v ^ 2 + w ⬝ᵥ (hQ.posPart *ᵥ w) := by
    conv_lhs => rw [hy_split, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hxPx, hxPw, hwPx]
    ring
  linarith

end Matrix

/-! ### 2. Positive and Negative Square Energies of Finite Simple Graphs -/

namespace SimpleGraph

section SquareEnergy

variable {V : Type*} [Fintype V]

private lemma posSquareEnergy_decEq_congr (G : SimpleGraph V) [DecidableRel G.Adj]
    (d₁ d₂ : DecidableEq V) :
    @Matrix.IsHermitian.posSquareEnergy _ _ d₁ _ G.isHermitian_adjMatrix_real =
      @Matrix.IsHermitian.posSquareEnergy _ _ d₂ _ G.isHermitian_adjMatrix_real := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

private lemma negSquareEnergy_decEq_congr (G : SimpleGraph V) [DecidableRel G.Adj]
    (d₁ d₂ : DecidableEq V) :
    @Matrix.IsHermitian.negSquareEnergy _ _ d₁ _ G.isHermitian_adjMatrix_real =
      @Matrix.IsHermitian.negSquareEnergy _ _ d₂ _ G.isHermitian_adjMatrix_real := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

/-- The **positive square energy** `s⁺(G) = ∑_{λᵢ(G) > 0} λᵢ(G)²` of a finite simple graph `G`. -/
@[expose] noncomputable def posSquareEnergy (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  G.isHermitian_adjMatrix_real.posSquareEnergy

/-- The **negative square energy** `s⁻(G) = ∑_{λᵢ(G) < 0} λᵢ(G)²` of a finite simple graph `G`. -/
@[expose] noncomputable def negSquareEnergy (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  G.isHermitian_adjMatrix_real.negSquareEnergy

/-- Definitional unfolding of `SimpleGraph.posSquareEnergy`. -/
theorem posSquareEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.posSquareEnergy =
      @Matrix.IsHermitian.posSquareEnergy _ _ (Classical.decEq V) _
        G.isHermitian_adjMatrix_real :=
  rfl

/-- Definitional unfolding of `SimpleGraph.negSquareEnergy`. -/
theorem negSquareEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.negSquareEnergy =
      @Matrix.IsHermitian.negSquareEnergy _ _ (Classical.decEq V) _
        G.isHermitian_adjMatrix_real :=
  rfl

/-- `SimpleGraph.posSquareEnergy` equals `G.isHermitian_adjMatrix_real.posSquareEnergy` for any
`DecidableEq V` instance. -/
theorem posSquareEnergy_eq_isHermitian_posSquareEnergy [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.posSquareEnergy = G.isHermitian_adjMatrix_real.posSquareEnergy := by
  rw [posSquareEnergy_def]
  exact posSquareEnergy_decEq_congr G (Classical.decEq V) ‹DecidableEq V›

/-- `SimpleGraph.negSquareEnergy` equals `G.isHermitian_adjMatrix_real.negSquareEnergy` for any
`DecidableEq V` instance. -/
theorem negSquareEnergy_eq_isHermitian_negSquareEnergy [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.negSquareEnergy = G.isHermitian_adjMatrix_real.negSquareEnergy := by
  rw [negSquareEnergy_def]
  exact negSquareEnergy_decEq_congr G (Classical.decEq V) ‹DecidableEq V›

/-- `SimpleGraph.posSquareEnergy` is independent of the choice of `DecidableRel G.Adj`. -/
theorem posSquareEnergy_congr {G : SimpleGraph V} (d₁ d₂ : DecidableRel G.Adj) :
    @posSquareEnergy V _ G d₁ = @posSquareEnergy V _ G d₂ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

/-- `SimpleGraph.negSquareEnergy` is independent of the choice of `DecidableRel G.Adj`. -/
theorem negSquareEnergy_congr {G : SimpleGraph V} (d₁ d₂ : DecidableRel G.Adj) :
    @negSquareEnergy V _ G d₁ = @negSquareEnergy V _ G d₂ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

/-- `SimpleGraph.posSquareEnergy` is nonnegative. -/
theorem posSquareEnergy_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.posSquareEnergy := by
  classical
  rw [posSquareEnergy_eq_isHermitian_posSquareEnergy]
  exact G.isHermitian_adjMatrix_real.posSquareEnergy_nonneg

/-- `SimpleGraph.negSquareEnergy` is nonnegative. -/
theorem negSquareEnergy_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.negSquareEnergy := by
  classical
  rw [negSquareEnergy_eq_isHermitian_negSquareEnergy]
  exact G.isHermitian_adjMatrix_real.negSquareEnergy_nonneg

/-- Expressing `G.posSquareEnergy` as `∑ i, (max (G.adjEigenvalues i) 0) ^ 2`. -/
theorem posSquareEnergy_eq_sum_max_adjEigenvalues [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.posSquareEnergy = ∑ i : Fin (Fintype.card V), (max (G.adjEigenvalues i) 0) ^ 2 := by
  rw [posSquareEnergy_eq_isHermitian_posSquareEnergy, Matrix.IsHermitian.posSquareEnergy_def,
    adjEigenvalues_def]
  exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl

/-- Expressing `G.negSquareEnergy` as `∑ i, (max (-G.adjEigenvalues i) 0) ^ 2`. -/
theorem negSquareEnergy_eq_sum_max_neg_adjEigenvalues [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.negSquareEnergy = ∑ i : Fin (Fintype.card V), (max (-G.adjEigenvalues i) 0) ^ 2 := by
  rw [negSquareEnergy_eq_isHermitian_negSquareEnergy, Matrix.IsHermitian.negSquareEnergy_def,
    adjEigenvalues_def]
  exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl

/-- Expressing `G.posSquareEnergy` as the sum of squares of strictly positive eigenvalues
`∑ i with 0 < G.adjEigenvalues i, G.adjEigenvalues i ^ 2`. -/
theorem posSquareEnergy_eq_sum_pos_adjEigenvalues [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.posSquareEnergy =
      ∑ i : Fin (Fintype.card V) with 0 < G.adjEigenvalues i, G.adjEigenvalues i ^ 2 := by
  rw [posSquareEnergy_eq_sum_max_adjEigenvalues,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < G.adjEigenvalues i)]
  have hpos : ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < G.adjEigenvalues i),
      (max (G.adjEigenvalues i) 0) ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < G.adjEigenvalues i), G.adjEigenvalues i ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [max_eq_left (Finset.mem_filter.mp hi).2.le]
  have hnonpos : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < G.adjEigenvalues i),
      (max (G.adjEigenvalues i) 0) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [max_eq_right (not_lt.mp (Finset.mem_filter.mp hi).2)]; simp
  rw [hpos, hnonpos, add_zero]

/-- Expressing `G.negSquareEnergy` as the sum of squares of strictly negative eigenvalues
`∑ i with G.adjEigenvalues i < 0, G.adjEigenvalues i ^ 2`. -/
theorem negSquareEnergy_eq_sum_neg_adjEigenvalues [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.negSquareEnergy =
      ∑ i : Fin (Fintype.card V) with G.adjEigenvalues i < 0, G.adjEigenvalues i ^ 2 := by
  rw [negSquareEnergy_eq_sum_max_neg_adjEigenvalues,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ G.adjEigenvalues i < 0)]
  have hneg : ∑ i ∈ Finset.univ.filter (fun i ↦ G.adjEigenvalues i < 0),
      (max (-G.adjEigenvalues i) 0) ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i ↦ G.adjEigenvalues i < 0), G.adjEigenvalues i ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [max_eq_left (neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le), neg_sq]
  have hnonneg : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ G.adjEigenvalues i < 0),
      (max (-G.adjEigenvalues i) 0) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [max_eq_right (neg_nonpos.mpr (not_lt.mp (Finset.mem_filter.mp hi).2))]; simp
  rw [hneg, hnonneg, add_zero]

/-- On an empty vertex type, the positive square energy is `0`. -/
@[simp]
theorem posSquareEnergy_isEmpty [IsEmpty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.posSquareEnergy = 0 := by
  classical
  have hempty : IsEmpty (Fin (Fintype.card V)) := by
    rw [Fintype.card_eq_zero]
    exact Fin.isEmpty
  rw [posSquareEnergy_eq_sum_pos_adjEigenvalues, Finset.univ_eq_empty, Finset.filter_empty,
    Finset.sum_empty]

/-- On an empty vertex type, the negative square energy is `0`. -/
@[simp]
theorem negSquareEnergy_isEmpty [IsEmpty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.negSquareEnergy = 0 := by
  classical
  have hempty : IsEmpty (Fin (Fintype.card V)) := by
    rw [Fintype.card_eq_zero]
    exact Fin.isEmpty
  rw [negSquareEnergy_eq_sum_neg_adjEigenvalues, Finset.univ_eq_empty, Finset.filter_empty,
    Finset.sum_empty]

/-- The edgeless graph `⊥` has positive square energy `0`. -/
@[simp]
theorem posSquareEnergy_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).posSquareEnergy = 0 := by
  classical
  rw [posSquareEnergy_eq_isHermitian_posSquareEnergy, Matrix.IsHermitian.posSquareEnergy_def]
  have hbot : (⊥ : SimpleGraph V).adjMatrix ℝ = 0 := by ext i j; simp [adjMatrix_apply]
  have hcongr : ∀ i : V, (⊥ : SimpleGraph V).isHermitian_adjMatrix_real.eigenvalues i =
      (Matrix.isHermitian_zero (n := V) (α := ℝ)).eigenvalues i := by
    intro i
    simp [hbot]
  simp_rw [hcongr]
  rw [← Matrix.IsHermitian.posSquareEnergy_def]
  exact Matrix.IsHermitian.posSquareEnergy_zero

/-- The edgeless graph `⊥` has negative square energy `0`. -/
@[simp]
theorem negSquareEnergy_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).negSquareEnergy = 0 := by
  classical
  rw [negSquareEnergy_eq_isHermitian_negSquareEnergy, Matrix.IsHermitian.negSquareEnergy_def]
  have hbot : (⊥ : SimpleGraph V).adjMatrix ℝ = 0 := by ext i j; simp [adjMatrix_apply]
  have hcongr : ∀ i : V, (⊥ : SimpleGraph V).isHermitian_adjMatrix_real.eigenvalues i =
      (Matrix.isHermitian_zero (n := V) (α := ℝ)).eigenvalues i := by
    intro i
    simp [hbot]
  simp_rw [hcongr]
  rw [← Matrix.IsHermitian.negSquareEnergy_def]
  exact Matrix.IsHermitian.negSquareEnergy_zero

/-- The positive square energy equals `(A₊ᵀ A₊).trace`. -/
theorem posSquareEnergy_eq_trace_posPart_sq [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.posSquareEnergy =
      (G.isHermitian_adjMatrix_real.posPartᵀ * G.isHermitian_adjMatrix_real.posPart).trace := by
  rw [posSquareEnergy_eq_isHermitian_posSquareEnergy,
    G.isHermitian_adjMatrix_real.posSquareEnergy_eq_trace_posPart_sq]

/-- The positive square energy equals `(A(G)ᵀ A₊).trace`. -/
theorem posSquareEnergy_eq_trace_mul_posPart [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.posSquareEnergy =
      ((G.adjMatrix ℝ)ᵀ * G.isHermitian_adjMatrix_real.posPart).trace := by
  rw [posSquareEnergy_eq_isHermitian_posSquareEnergy,
    G.isHermitian_adjMatrix_real.posSquareEnergy_eq_trace_mul_posPart]

/-- The positive square energy equals the entrywise Frobenius sum `∑ u, ∑ v, (A₊ u v) ^ 2`. -/
theorem posSquareEnergy_eq_sum_sq_posPart [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.posSquareEnergy =
      ∑ u : V, ∑ v : V, G.isHermitian_adjMatrix_real.posPart u v ^ 2 := by
  rw [posSquareEnergy_eq_trace_posPart_sq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

/-- Pythagorean identity for adjacency square energies:
`s⁺(G) + s⁻(G) = 2 * |E(G)|`. -/
theorem posSquareEnergy_add_negSquareEnergy (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.posSquareEnergy + G.negSquareEnergy = 2 * (G.edgeFinset.card : ℝ) := by
  classical
  rw [posSquareEnergy_eq_sum_max_adjEigenvalues, negSquareEnergy_eq_sum_max_neg_adjEigenvalues,
    ← Finset.sum_add_distrib, ← G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total (G.adjEigenvalues i) 0 with hi | hi
  · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi)]; ring
  · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]; ring

/-- Graph isomorphisms preserve `SimpleGraph.posSquareEnergy`. -/
theorem Iso.posSquareEnergy_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.posSquareEnergy = H.posSquareEnergy := by
  classical
  rw [posSquareEnergy_eq_sum_max_adjEigenvalues, posSquareEnergy_eq_sum_max_adjEigenvalues,
    e.adjEigenvalues_eq]
  exact Fintype.sum_equiv (finCongr (Fintype.card_congr e.toEquiv)) _ _ fun _ ↦ rfl

/-- Graph isomorphisms preserve `SimpleGraph.negSquareEnergy`. -/
theorem Iso.negSquareEnergy_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.negSquareEnergy = H.negSquareEnergy := by
  classical
  rw [negSquareEnergy_eq_sum_max_neg_adjEigenvalues, negSquareEnergy_eq_sum_max_neg_adjEigenvalues,
    e.adjEigenvalues_eq]
  exact Fintype.sum_equiv (finCongr (Fintype.card_congr e.toEquiv)) _ _ fun _ ↦ rfl

/-- If `G.cliqueNum ≤ 1`, then `G` is edgeless and `G.posSquareEnergy = 0`. -/
theorem posSquareEnergy_eq_zero_of_cliqueNum_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hω : G.cliqueNum ≤ 1) : G.posSquareEnergy = 0 := by
  classical
  have hbot : G = ⊥ := by
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
      rw [Finset.coe_pair, isClique_pair]
      exact fun _ ↦ huv
    have hle := hcl.card_le_cliqueNum
    rw [Finset.card_pair huv.ne] at hle
    omega
  subst hbot
  exact posSquareEnergy_bot

/-- Any finite simple graph with exactly one strictly positive adjacency eigenvalue satisfies
`G.posSquareEnergy = G.adjSpectralRadius ^ 2`. -/
theorem posSquareEnergy_eq_sq_adjSpectralRadius_of_card_pos_eq_one [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < G.adjEigenvalues i).card = 1) :
    G.posSquareEnergy = G.adjSpectralRadius ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (hcard ▸ Nat.one_pos)
  have hi₀_pos : 0 < G.adjEigenvalues i₀ := (Finset.mem_filter.mp hi₀).2
  have hV : Nonempty V := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) i₀.isLt)
  let z₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hz₀_pos : 0 < G.adjEigenvalues z₀ :=
    lt_of_lt_of_le hi₀_pos (G.adjEigenvalues_antitone (Fin.zero_le i₀))
  have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < G.adjEigenvalues i) =
      {z₀} := by
    refine (Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ z₀, hz₀_pos⟩, fun j hj ↦ ?_⟩)
    by_contra hjne
    have hsub : {z₀, j} ⊆
        Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < G.adjEigenvalues i := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀_pos⟩
      · rwa [Finset.mem_singleton.mp hx]
    have h2 : 2 ≤ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < G.adjEigenvalues i).card :=
      (Finset.card_pair (Ne.symm hjne)).symm.le.trans (Finset.card_le_card hsub)
    omega
  rw [posSquareEnergy_eq_sum_pos_adjEigenvalues, hfilt, Finset.sum_singleton,
    G.adjSpectralRadius_eq_adjEigenvalues_zero]

/-- For `2 ≤ r` and nonempty part sizes `p : Fin r → ℕ`, the complete multipartite graph
`completeMultipartiteGraphFin p` satisfies `s⁺(K_p) = ρ(K_p)²`. -/
theorem posSquareEnergy_completeMultipartiteGraphFin {r : ℕ} (hr : 2 ≤ r) {p : Fin r → ℕ}
    (hp : ∀ i, 1 ≤ p i) :
    (completeMultipartiteGraphFin p).posSquareEnergy =
      (completeMultipartiteGraphFin p).adjSpectralRadius ^ 2 :=
  posSquareEnergy_eq_sq_adjSpectralRadius_of_card_pos_eq_one _
    (card_pos_adjEigenvalues_completeMultipartiteGraphFin hr hp)

/-- For `2 ≤ r` and `1 ≤ t`, the balanced complete `r`-partite graph `completeEquipartiteGraph r t`
has positive square energy `((r - 1) * t) ^ 2`. -/
theorem posSquareEnergy_completeEquipartiteGraph {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) :
    (completeEquipartiteGraph r t).posSquareEnergy = (((r - 1 : ℕ) : ℝ) * (t : ℝ)) ^ 2 := by
  have hr1 : 1 ≤ r := by omega
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr1
  have : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
  have hiso : completeEquipartiteGraph r t ≃g completeMultipartiteGraphFin (fun _ : Fin r ↦ t) :=
    { toFun := fun v ↦ ⟨v.1, v.2⟩
      invFun := fun v ↦ (v.1, v.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro a b; rfl }
  rw [hiso.posSquareEnergy_eq,
    posSquareEnergy_completeMultipartiteGraphFin hr (fun _ ↦ ht),
    ← hiso.adjSpectralRadius_eq,
    (completeEquipartiteGraph r t).adjSpectralRadius_eq_adjEigenvalues_zero,
    adjEigenvalues_completeEquipartiteGraph hr ht]
  simp

private lemma sum_filter_eq_sum_subtype_real {S : Set V} [Fintype S] [Nonempty S]
    (f : V → ℝ) (g : S → ℝ) (h0 : ∀ x, x ∉ S → f x = 0)
    (heq : ∀ x (hx : x ∈ S), f x = g ⟨x, hx⟩) :
    ∑ x : V, f x = ∑ x : S, g x := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have hz : ∑ x ∈ Finset.univ.filter (· ∉ S), f x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ h0 x (Finset.mem_filter.mp hx).2
  rw [hz, add_zero]
  refine Finset.sum_nbij'
    (fun x ↦ if hx : x ∈ S then ⟨x, hx⟩ else Classical.arbitrary S) (fun x ↦ x.1)
    (fun _ _ ↦ Finset.mem_univ _) (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun x hx ↦ by simp only [(Finset.mem_filter.mp hx).2, ↓reduceDIte])
    (fun x _ ↦ by simp only [x.2, ↓reduceDIte])
    (fun x hx ↦ by
      have hxs : x ∈ S := (Finset.mem_filter.mp hx).2
      simp only [hxs, ↓reduceDIte]
      exact heq x hxs)

/-- Every non-isolated vertex `v` (`∃ u, G.Adj u v`) has strictly positive diagonal entry in the
positive spectral part `A₊` of `G.adjMatrix ℝ`. -/
theorem posPart_adjMatrix_apply_self_pos_of_adj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    0 < G.isHermitian_adjMatrix_real.posPart v v := by
  classical
  let c : G.ConnectedComponent := G.connectedComponentMk v
  let G₁ := G.induce c.supp
  have hv_mem : v ∈ c.supp := rfl
  have hu_mem : u ∈ c.supp := c.mem_supp_of_adj_mem_supp hv_mem hadj.symm
  have : Nonempty c.supp := c.nonempty_supp.to_subtype
  have hconn : G₁.Connected := by
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
    obtain ⟨w⟩ := ConnectedComponent.exact (ha.trans hb.symm)
    refine ⟨Walk.induce c.supp w fun z hz ↦ ?_⟩
    have hrz : G.Reachable a z := ⟨w.takeUntil z hz⟩
    exact (ConnectedComponent.eq.mpr hrz).symm.trans ha
  obtain ⟨p, hp_pos, hp_unit, hp_eig⟩ := hconn.exists_pos_unit_eigenvector_adjSpectralRadius
  have hρ_pos : 0 < G₁.adjSpectralRadius := by
    have hquad : p ⟨u, hu_mem⟩ * p ⟨v, hv_mem⟩ ≤ p ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ p) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      have hterm : p ⟨u, hu_mem⟩ * (G₁.adjMatrix ℝ ⟨u, hu_mem⟩ ⟨v, hv_mem⟩ * p ⟨v, hv_mem⟩) ≤
          ∑ x : c.supp, p ⟨u, hu_mem⟩ * (G₁.adjMatrix ℝ ⟨u, hu_mem⟩ x * p x) :=
        Finset.single_le_sum (fun y _ ↦ by
          have hy_nn : 0 ≤ G₁.adjMatrix ℝ ⟨u, hu_mem⟩ y := by
            simp only [adjMatrix_apply]; split_ifs <;> norm_num
          exact mul_nonneg (hp_pos ⟨u, hu_mem⟩).le (mul_nonneg hy_nn (hp_pos y).le))
          (Finset.mem_univ (⟨v, hv_mem⟩ : c.supp))
      have houter : ∑ x : c.supp, p ⟨u, hu_mem⟩ * (G₁.adjMatrix ℝ ⟨u, hu_mem⟩ x * p x) ≤
          ∑ y : c.supp, ∑ x : c.supp, p y * (G₁.adjMatrix ℝ y x * p x) :=
        Finset.single_le_sum (fun y _ ↦ Finset.sum_nonneg fun z _ ↦ by
          have hz_nn : 0 ≤ G₁.adjMatrix ℝ y z := by
            simp only [adjMatrix_apply]; split_ifs <;> norm_num
          exact mul_nonneg (hp_pos y).le (mul_nonneg hz_nn (hp_pos z).le))
          (Finset.mem_univ (⟨u, hu_mem⟩ : c.supp))
      have hadj₁ : G₁.Adj ⟨u, hu_mem⟩ ⟨v, hv_mem⟩ := hadj
      simp only [adjMatrix_apply, hadj₁, ↓reduceIte, one_mul] at hterm
      exact hterm.trans houter
    rw [hp_eig, dotProduct_smul, smul_eq_mul, hp_unit, mul_one] at hquad
    exact lt_of_lt_of_le (mul_pos (hp_pos _) (hp_pos _)) hquad
  let x : V → ℝ := fun z ↦ if hz : z ∈ c.supp then p ⟨z, hz⟩ else 0
  have hx_unit : x ⬝ᵥ x = 1 := by
    simpa [dotProduct, x, ← hp_unit] using
      sum_filter_eq_sum_subtype_real (fun z ↦ x z * x z) (fun z ↦ p z * p z)
        (fun z hz ↦ by simp only [x, dite_eq_right fun h ↦ absurd h hz, mul_zero])
        (fun z hz ↦ by simp only [x, dite_eq_left hz])
  have hx_eig : G.adjMatrix ℝ *ᵥ x = G₁.adjSpectralRadius • x := by
    ext z
    by_cases hz : z ∈ c.supp
    · have hsum : (G.adjMatrix ℝ *ᵥ x) z = (G₁.adjMatrix ℝ *ᵥ p) ⟨z, hz⟩ := by
        simp only [Matrix.mulVec, dotProduct]
        refine sum_filter_eq_sum_subtype_real (fun y ↦ G.adjMatrix ℝ z y * x y)
          (fun y ↦ G₁.adjMatrix ℝ ⟨z, hz⟩ y * p y)
          (fun y hy ↦ by simp only [x, dite_eq_right fun h ↦ absurd h hy, mul_zero])
          (fun y hy ↦ by
            simp only [x, dite_eq_left hy, adjMatrix_apply]
            rfl)
      rw [hsum, hp_eig, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul]
      simp only [x, dite_eq_left hz]
    · have hz0 : (G.adjMatrix ℝ *ᵥ x) z = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hy : y ∈ c.supp
        · have hnadj : ¬ G.Adj z y := fun hzy ↦ hz (c.mem_supp_of_adj_mem_supp hy hzy.symm)
          simp only [adjMatrix_apply, hnadj, ↓reduceIte, zero_mul]
        · simp only [x, dite_eq_right fun h ↦ absurd h hy, mul_zero]
      rw [hz0, Pi.smul_apply, smul_eq_mul]
      simp only [x, dite_eq_right fun h ↦ absurd h hz, mul_zero]
  have hle := G.isHermitian_adjMatrix_real.mul_sq_le_posPart_apply_self hρ_pos.le hx_unit hx_eig v
  have hxv : x v = p ⟨v, hv_mem⟩ := by simp only [x, dite_eq_left hv_mem]
  rw [hxv] at hle
  exact lt_of_lt_of_le (mul_pos hρ_pos (sq_pos_of_pos (hp_pos _))) hle

end SquareEnergy

/-! ### 3. Caro–Wei `Finpartition`, Separated Mass, Distribution, and Weighted Bound -/

private lemma sum_dart_edge_eq_two_mul_sum_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ℝ) :
    ∑ d : G.Dart, f d.edge = 2 * ∑ e ∈ G.edgeFinset, f e := by
  classical
  have hfib (u v : V) (huv : G.Adj u v) :
      (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) =
        {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
    ext ⟨⟨a, b⟩, hab⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · cases h; rfl
      · cases h; exact Sym2.eq_swap
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.edgeFinset)
    (g := Dart.edge) (fun d _ ↦ mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := mem_edgeFinset.mp he
    rw [hfib u v huv, Finset.sum_insert (by simp [huv.ne]), Finset.sum_singleton]
    have hsymm : (⟨(v, u), huv.symm⟩ : G.Dart).edge = s(u, v) := Sym2.eq_swap
    have hd : (⟨(u, v), huv⟩ : G.Dart).edge = s(u, v) := rfl
    rw [hd, hsymm]; ring

section CaroWeiDistribution

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Caro–Wei partition of `Finset.univ : Finset V` produced by ordering `σ`, packaged as a
Mathlib `Finpartition (Finset.univ : Finset V)`. -/
@[expose] noncomputable def caroWeiFinpartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V ≃ Fin (Fintype.card V)) : Finpartition (Finset.univ : Finset V) :=
  Finpartition.ofExistsUnique (G.caroWeiBlocks σ).toFinset
    (fun _ _ ↦ Finset.subset_univ _)
    (fun v _ ↦ by
      let i₀ := G.caroWeiBlockIdx σ v
      refine ⟨(G.caroWeiBlocks σ)[i₀],
        ⟨List.mem_toFinset.mpr (List.getElem_mem i₀.isLt),
          G.mem_caroWeiBlocks_caroWeiBlockIdx σ v⟩,
        fun t ⟨ht, hvt⟩ ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ht)
      have hj_eq : i₀ = ⟨j, hj⟩ := (G.caroWeiBlockIdx_eq_iff σ v ⟨j, hj⟩).mpr hvt
      simp only [hj_eq]
      rfl)
    (fun h ↦ (G.caroWeiBlocks_nonempty σ (List.mem_toFinset.mp h)).ne_empty rfl)

/-- Definitional characterization of the parts of `SimpleGraph.caroWeiFinpartition`. -/
@[simp]
theorem caroWeiFinpartition_parts (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V ≃ Fin (Fintype.card V)) :
    (G.caroWeiFinpartition σ).parts = (G.caroWeiBlocks σ).toFinset :=
  Finpartition.ofExistsUnique_parts _ _ _ _

/-- Membership in `(G.caroWeiFinpartition σ).parts` agrees with membership in `G.caroWeiBlocks σ`.
-/
theorem mem_caroWeiFinpartition_parts_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V ≃ Fin (Fintype.card V)) (B : Finset V) :
    B ∈ (G.caroWeiFinpartition σ).parts ↔ B ∈ G.caroWeiBlocks σ := by
  rw [caroWeiFinpartition_parts, List.mem_toFinset]

/-- The number of parts of `G.caroWeiFinpartition σ` equals `(G.caroWeiBlocks σ).length`. -/
theorem card_caroWeiFinpartition_parts (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V ≃ Fin (Fintype.card V)) :
    (G.caroWeiFinpartition σ).parts.card = (G.caroWeiBlocks σ).length := by
  have hnodup : (G.caroWeiBlocks σ).Nodup :=
    List.Pairwise.imp_of_mem (S := (· ≠ ·))
      (fun {a b} ha _ hdisj heq ↦ by
        subst heq
        exact (G.caroWeiBlocks_nonempty σ ha).ne_empty (disjoint_self.mp hdisj))
      (G.caroWeiBlocks_pairwise_disjoint σ)
  rw [caroWeiFinpartition_parts, List.toFinset_card_of_nodup hnodup]

/-- Two vertices lie in distinct parts of `G.caroWeiFinpartition σ` if and only if they have
distinct `caroWeiBlockIdx` indices. -/
theorem caroWeiFinpartition_part_ne_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V ≃ Fin (Fintype.card V)) (u v : V) :
    (G.caroWeiFinpartition σ).part u ≠ (G.caroWeiFinpartition σ).part v ↔
      G.caroWeiBlockIdx σ u ≠ G.caroWeiBlockIdx σ v := by
  have hpart (x : V) :
      (G.caroWeiFinpartition σ).part x = (G.caroWeiBlocks σ)[G.caroWeiBlockIdx σ x] :=
    (G.caroWeiFinpartition σ).part_eq_of_mem
      ((mem_caroWeiFinpartition_parts_iff G σ _).mpr (List.getElem_mem _))
      (G.mem_caroWeiBlocks_caroWeiBlockIdx σ x)
  rw [hpart u, hpart v, ne_eq, ne_eq]
  refine not_congr ⟨fun h ↦ ?_,
    fun h ↦ congrArg (fun i : Fin (G.caroWeiBlocks σ).length ↦ (G.caroWeiBlocks σ)[i]) h⟩
  exact (G.caroWeiBlockIdx_eq_iff σ u (G.caroWeiBlockIdx σ v)).mpr
    (h ▸ G.mem_caroWeiBlocks_caroWeiBlockIdx σ u)

/-- When `G` is `K_{r+1}`-free, every Caro–Wei `Finpartition` has at most `r` parts. -/
theorem card_caroWeiFinpartition_parts_le_of_cliqueFree (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V ≃ Fin (Fintype.card V)) {r : ℕ} (hcf : G.CliqueFree (r + 1)) :
    (G.caroWeiFinpartition σ).parts.card ≤ r := by
  rw [card_caroWeiFinpartition_parts]
  exact G.caroWeiBlocks_length_le_of_cliqueFree σ hcf

/-- Every Caro–Wei `Finpartition` of `G` has at most `G.cliqueNum` parts. -/
theorem card_caroWeiFinpartition_parts_le_cliqueNum (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V ≃ Fin (Fintype.card V)) :
    (G.caroWeiFinpartition σ).parts.card ≤ G.cliqueNum := by
  refine G.card_caroWeiFinpartition_parts_le_of_cliqueFree σ fun s hs ↦ ?_
  have hle := hs.isClique.card_le_cliqueNum
  rw [hs.card_eq] at hle
  omega

/-- On a nonempty vertex set, every Caro–Wei `Finpartition` has at least one part. -/
theorem card_caroWeiFinpartition_parts_pos [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V ≃ Fin (Fintype.card V)) :
    0 < (G.caroWeiFinpartition σ).parts.card :=
  Finset.card_pos.mpr (Finpartition.parts_nonempty _ Finset.univ_nonempty.ne_empty)

/-- The **separated edge-weight mass** `W_P(a)` of a partition `P` of `Finset.univ` with respect to
edge weights `a : Sym2 V → ℝ`, summing `a e` over edges `e = {u, v}` whose endpoints lie in
distinct parts of `P`. -/
@[expose] noncomputable def sepEdgeWeightSum (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) (a : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ if P.part u ≠ P.part v then a s(u, v) else 0, by
      intro u v; by_cases h : P.part u = P.part v <;> simp [h, eq_comm, Sym2.eq_swap]⟩ e

/-- Definitional unfolding of `SimpleGraph.sepEdgeWeightSum`. -/
theorem sepEdgeWeightSum_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) (a : Sym2 V → ℝ) :
    G.sepEdgeWeightSum P a =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ if P.part u ≠ P.part v then a s(u, v) else 0, by
          intro u v; by_cases h : P.part u = P.part v <;> simp [h, eq_comm, Sym2.eq_swap]⟩ e :=
  rfl

/-- Nonnegativity of `SimpleGraph.sepEdgeWeightSum` for edge-nonnegative weights. -/
theorem sepEdgeWeightSum_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) {a : Sym2 V → ℝ}
    (ha : ∀ e ∈ G.edgeFinset, 0 ≤ a e) :
    0 ≤ G.sepEdgeWeightSum P a := by
  rw [sepEdgeWeightSum_def]
  refine Finset.sum_nonneg fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
    simp only [Sym2.lift_mk]
    split_ifs
    · exact ha s(u, v) he
    · exact le_rfl

/-- Congruence for `SimpleGraph.sepEdgeWeightSum` for weights agreeing on `G.edgeFinset`. -/
theorem sepEdgeWeightSum_congr (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) {a b : Sym2 V → ℝ}
    (hab : ∀ e ∈ G.edgeFinset, a e = b e) :
    G.sepEdgeWeightSum P a = G.sepEdgeWeightSum P b := by
  rw [sepEdgeWeightSum_def, sepEdgeWeightSum_def]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
    simp only [Sym2.lift_mk, hab s(u, v) he]

/-- Double-sum expansion of `2 * G.sepEdgeWeightSum P (Sym2.lift ⟨w, hw⟩)` over ordered vertex pairs
for any symmetric weight function `w : V → V → ℝ`. -/
theorem two_mul_sepEdgeWeightSum_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    2 * G.sepEdgeWeightSum P (Sym2.lift ⟨w, hw⟩) =
      ∑ u : V, ∑ v : V, if G.Adj u v ∧ P.part u ≠ P.part v then w u v else 0 := by
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ if P.part u ≠ P.part v then w u v else 0, by
      intro u v; by_cases h : P.part u = P.part v <;> simp [h, eq_comm, hw]⟩
  have hf_sum : 2 * G.sepEdgeWeightSum P (Sym2.lift ⟨w, hw⟩) = 2 * ∑ e ∈ G.edgeFinset, f e := by
    rw [sepEdgeWeightSum_def]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun e _ ↦ ?_)
    induction e using Sym2.ind with | _ u v => simp [f]
  have hdart : ∑ d : G.Dart, f d.edge = 2 * ∑ e ∈ G.edgeFinset, f e :=
    sum_dart_edge_eq_two_mul_sum_edgeFinset G f
  have hord : ∑ d : G.Dart, f d.edge =
      ∑ u : V, ∑ v : V, if G.Adj u v ∧ P.part u ≠ P.part v then w u v else 0 := by
    calc ∑ d : G.Dart, f d.edge
        = ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2),
            f s(p.1, p.2) := by
          refine Finset.sum_bij' (fun d _ ↦ (d.fst, d.snd))
            (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
            (fun d _ ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, d.adj⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      _ = ∑ u : V, ∑ v : V, if G.Adj u v then f s(u, v) else 0 := by
          rw [Finset.sum_filter, Finset.sum_product]
      _ = ∑ u : V, ∑ v : V, if G.Adj u v ∧ P.part u ≠ P.part v then w u v else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases huv : G.Adj u v <;> by_cases hpart : P.part u ≠ P.part v <;>
            simp [f, huv, hpart]
  rw [hf_sum, ← hdart, hord]

private lemma sum_inv_factorial_perm :
    ∑ _σ : V ≃ Fin (Fintype.card V), (((Fintype.card V).factorial : ℝ≥0∞))⁻¹ = 1 := by
  have hcard : Fintype.card (V ≃ Fin (Fintype.card V)) = (Fintype.card V).factorial :=
    Fintype.card_equiv (Fintype.equivFin V)
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (ENNReal.natCast_ne_top _)

/-- The probability distribution `D_{CW}` on `Finpartition (Finset.univ : Finset V)` induced by
choosing a linear ordering `σ : V ≃ Fin |V|` uniformly at random and running the Caro–Wei greedy
process. -/
noncomputable def caroWeiDist (G : SimpleGraph V) [DecidableRel G.Adj] :
    PMF (Finpartition (Finset.univ : Finset V)) :=
  (PMF.ofFintype (fun _ : V ≃ Fin (Fintype.card V) ↦ (((Fintype.card V).factorial : ℝ≥0∞))⁻¹)
    (sum_inv_factorial_perm (V := V))).map (G.caroWeiFinpartition)

/-- Definitional unfolding of `SimpleGraph.caroWeiDist`. -/
theorem caroWeiDist_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.caroWeiDist =
      (PMF.ofFintype
        (fun _ : V ≃ Fin (Fintype.card V) ↦ (((Fintype.card V).factorial : ℝ≥0∞))⁻¹)
        (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_equiv (Fintype.equivFin V),
            nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (ENNReal.natCast_ne_top _))).map (G.caroWeiFinpartition) := by
  rfl

/-- Explicit mass formula for `G.caroWeiDist P` as the fraction of vertex orderings producing `P`.
-/
theorem caroWeiDist_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) :
    G.caroWeiDist P =
      ((Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) ↦
          G.caroWeiFinpartition σ = P).card : ℝ≥0∞) *
        (((Fintype.card V).factorial : ℝ≥0∞))⁻¹ := by
  rw [caroWeiDist, PMF.map_ofFintype, PMF.ofFintype_apply, Finset.sum_const, nsmul_eq_mul]
  congr 3
  ext σ
  simp

/-- Real-valued probability formula for `G.caroWeiDist`. -/
theorem caroWeiDist_toReal_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) :
    (G.caroWeiDist P).toReal =
      ((Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) ↦
          G.caroWeiFinpartition σ = P).card : ℝ) /
        ((Fintype.card V).factorial : ℝ) := by
  rw [caroWeiDist_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- A partition `P` lies in the support of `G.caroWeiDist` iff it is realized as
`G.caroWeiFinpartition σ` for some linear ordering `σ`. -/
theorem mem_support_caroWeiDist_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) :
    P ∈ (G.caroWeiDist).support ↔ ∃ σ : V ≃ Fin (Fintype.card V), G.caroWeiFinpartition σ = P := by
  rw [caroWeiDist, PMF.mem_support_map_iff]
  simp only [PMF.support_ofFintype, Function.mem_support, ne_eq, ENNReal.inv_eq_zero,
    ENNReal.natCast_ne_top, not_false_eq_true, true_and]

/-- Every partition in the support of `G.caroWeiDist` has at most `G.cliqueNum` parts. -/
theorem card_parts_le_cliqueNum_of_mem_support_caroWeiDist (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Finpartition (Finset.univ : Finset V)} (hP : P ∈ (G.caroWeiDist).support) :
    P.parts.card ≤ G.cliqueNum := by
  obtain ⟨σ, rfl⟩ := (G.mem_support_caroWeiDist_iff P).mp hP
  exact G.card_caroWeiFinpartition_parts_le_cliqueNum σ

/-- The expectation of `G.sepEdgeWeightSum P a` under `P ∼ G.caroWeiDist` equals the uniform
average over all `|V|!` vertex orderings. -/
theorem expect_caroWeiDist_sepEdgeWeightSum_eq_avg (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Sym2 V → ℝ) :
    ∑ P : Finpartition (Finset.univ : Finset V),
        (G.caroWeiDist P).toReal * G.sepEdgeWeightSum P a =
      (∑ σ : V ≃ Fin (Fintype.card V), G.sepEdgeWeightSum (G.caroWeiFinpartition σ) a) /
        ((Fintype.card V).factorial : ℝ) := by
  simp_rw [caroWeiDist_toReal_apply, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := G.caroWeiFinpartition) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2],
    Finset.sum_const, nsmul_eq_mul]

/-- **Liu–Tang–Zhang (2026) Weighted Caro–Wei Inequality (ordering-average form)**: for any finite
simple graph `G` with `2 ≤ G.cliqueNum` and any edge-nonnegative weights `a : Sym2 V → ℝ`,
`2 / ((1 - 1 / ω(G)) * |V|²) * (∑_{e ∈ E(G)} √(a e))² ≤ (1 / |V|!) ∑_σ W_{P(σ)}(a)`. -/
theorem weighted_caroWei_avg_sepEdgeWeightSum (G : SimpleGraph V) [DecidableRel G.Adj]
    (hr2 : 2 ≤ G.cliqueNum) {a : Sym2 V → ℝ} (ha : ∀ e ∈ G.edgeFinset, 0 ≤ a e) :
    (2 / ((1 - 1 / (G.cliqueNum : ℝ)) * (Fintype.card V : ℝ) ^ 2)) *
        (∑ e ∈ G.edgeFinset, Real.sqrt (a e)) ^ 2 ≤
      (∑ σ : V ≃ Fin (Fintype.card V), G.sepEdgeWeightSum (G.caroWeiFinpartition σ) a) /
        ((Fintype.card V).factorial : ℝ) := by
  have hV : Nonempty V := by
    obtain ⟨S, _, hScard⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨v, _⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨v⟩
  rcases G.edgeFinset.eq_empty_or_nonempty with hempty | _
  · have hnonneg : 0 ≤
        (∑ σ : V ≃ Fin (Fintype.card V), G.sepEdgeWeightSum (G.caroWeiFinpartition σ) a) /
          ((Fintype.card V).factorial : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun σ _ ↦
        G.sepEdgeWeightSum_nonneg (G.caroWeiFinpartition σ) ha) (Nat.cast_nonneg _)
    simpa [hempty] using hnonneg
  · have hcf : G.CliqueFree (G.cliqueNum + 1) := by
      intro s hs
      have hle := hs.isClique.card_le_cliqueNum
      rw [hs.card_eq] at hle
      omega
    let r : ℝ := G.cliqueNum
    let n : ℝ := Fintype.card V
    have hr_pos : 0 < r := by positivity
    have hr2_r : (2 : ℝ) ≤ r := by
      dsimp only [r]
      exact_mod_cast hr2
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hc_pos : 0 < 1 - 1 / r := by
      rw [sub_pos, div_lt_one hr_pos]
      linarith
    let q : Sym2 V → ℝ := Sym2.lift ⟨G.caroWeiSepProb, G.caroWeiSepProb_symm⟩
    have hq_pos : ∀ e ∈ G.edgeFinset, 0 < q e := fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
        exact G.caroWeiSepProb_pos (G.mem_edgeFinset.mp he)
    have hq_sum_inv : ∑ e ∈ G.edgeFinset, 1 / q e ≤ (1 - 1 / r) * n ^ 2 / 2 := by
      have hp_sum : ∑ v : V, G.caroWeiPivotProb v ≤ r :=
        G.sum_caroWeiPivotProb_le_of_cliqueFree hcf
      have hcs_p : n ^ 2 ≤ (∑ v : V, G.caroWeiPivotProb v) * ∑ v : V, 1 / G.caroWeiPivotProb v := by
        have h1 : n = ∑ v : V, Real.sqrt (G.caroWeiPivotProb v) *
            (1 / Real.sqrt (G.caroWeiPivotProb v)) := by
          have hcard_sum : n = ∑ _v : V, (1 : ℝ) := by
            simp [n, Finset.sum_const, nsmul_eq_mul]
          rw [hcard_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hp_pos := Real.sqrt_pos.mpr (G.caroWeiPivotProb_pos v)
          field_simp [hp_pos.ne']
        rw [h1]
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
          (fun v ↦ Real.sqrt (G.caroWeiPivotProb v))
          (fun v ↦ 1 / Real.sqrt (G.caroWeiPivotProb v))
        refine hsq.trans_eq ?_
        congr 1
        · exact Finset.sum_congr rfl fun v _ ↦ Real.sq_sqrt (G.caroWeiPivotProb_pos v).le
        · exact Finset.sum_congr rfl fun v _ ↦ by
            rw [div_pow, one_pow, Real.sq_sqrt (G.caroWeiPivotProb_pos v).le]
      have hp_inv : n ^ 2 / r ≤ ∑ v : V, 1 / G.caroWeiPivotProb v := by
        rw [div_le_iff₀ hr_pos, mul_comm]
        exact hcs_p.trans (mul_le_mul_of_nonneg_right hp_sum
          (Finset.sum_nonneg fun v _ ↦ div_nonneg zero_le_one (G.caroWeiPivotProb_pos v).le))
      have hdouble : 2 * ∑ e ∈ G.edgeFinset, 1 / q e =
          ∑ v : V, ∑ u ∈ G.neighborFinset v, 1 / G.caroWeiSepProb u v := by
        have hdart : ∑ d : G.Dart, 1 / q d.edge = 2 * ∑ e ∈ G.edgeFinset, 1 / q e :=
          sum_dart_edge_eq_two_mul_sum_edgeFinset G (fun e ↦ 1 / q e)
        rw [← hdart]
        have hord : ∑ d : G.Dart, 1 / q d.edge =
            ∑ v : V, ∑ u ∈ G.neighborFinset v, 1 / G.caroWeiSepProb u v := by
          calc ∑ d : G.Dart, 1 / q d.edge
              = ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2),
                  1 / G.caroWeiSepProb p.2 p.1 := by
                refine Finset.sum_bij' (fun d _ ↦ (d.fst, d.snd))
                  (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
                  (fun d _ ↦ Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, d.adj⟩)
                  (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun d _ ↦ ?_
                have hd_edge : d.edge = s(d.fst, d.snd) := rfl
                simp only [q, hd_edge, Sym2.lift_mk, caroWeiSepProb_symm]
            _ = ∑ v : V, ∑ u ∈ G.neighborFinset v, 1 / G.caroWeiSepProb u v := by
                rw [Finset.sum_filter, Finset.sum_product]
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [neighborFinset_eq_filter, Finset.sum_filter]
        exact hord
      have hharm := G.sum_inv_caroWeiPivotProb_add_sum_inv_caroWeiSepProb_le
      rw [← hdouble] at hharm
      have h2sum : 2 * ∑ e ∈ G.edgeFinset, 1 / q e ≤ (1 - 1 / r) * n ^ 2 := by
        have hsub : (1 - 1 / r) * n ^ 2 = n ^ 2 - n ^ 2 / r := by field_simp [hr_pos.ne']
        linarith
      linarith
    have hcs_e : (∑ e ∈ G.edgeFinset, Real.sqrt (a e)) ^ 2 ≤
        (∑ e ∈ G.edgeFinset, q e * a e) * ∑ e ∈ G.edgeFinset, 1 / q e := by
      have h1 : ∑ e ∈ G.edgeFinset, Real.sqrt (a e) =
          ∑ e ∈ G.edgeFinset, Real.sqrt (q e * a e) * (1 / Real.sqrt (q e)) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hq0 := (hq_pos e he).le
        have hsqrt_q : Real.sqrt (q e) ≠ 0 := (Real.sqrt_pos.mpr (hq_pos e he)).ne'
        rw [Real.sqrt_mul hq0]
        field_simp [hsqrt_q]
      rw [h1]
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq G.edgeFinset
        (fun e ↦ Real.sqrt (q e * a e)) (fun e ↦ 1 / Real.sqrt (q e))
      refine hsq.trans_eq ?_
      congr 1
      · exact Finset.sum_congr rfl fun e he ↦
          Real.sq_sqrt (mul_nonneg (hq_pos e he).le (ha e he))
      · exact Finset.sum_congr rfl fun e he ↦ by
          rw [div_pow, one_pow, Real.sq_sqrt (hq_pos e he).le]
    have havg_eq : (∑ σ : V ≃ Fin (Fintype.card V),
          G.sepEdgeWeightSum (G.caroWeiFinpartition σ) a) /
          ((Fintype.card V).factorial : ℝ) = ∑ e ∈ G.edgeFinset, q e * a e := by
      let w : V → V → ℝ := fun u v ↦ a s(u, v)
      have hw : ∀ u v, w u v = w v u := fun u v ↦ by simp [w, Sym2.eq_swap]
      have ha_eq : ∀ e ∈ G.edgeFinset, a e = Sym2.lift ⟨w, hw⟩ e := fun e _ ↦ by
        induction e using Sym2.ind with | _ u v => rfl
      have hsep_eq (σ : V ≃ Fin (Fintype.card V)) :
          G.sepEdgeWeightSum (G.caroWeiFinpartition σ) a =
            G.sepEdgeWeightSum (G.caroWeiFinpartition σ) (Sym2.lift ⟨w, hw⟩) :=
        G.sepEdgeWeightSum_congr _ ha_eq
      simp_rw [hsep_eq]
      have hmul2 : 2 * ((∑ σ : V ≃ Fin (Fintype.card V),
            G.sepEdgeWeightSum (G.caroWeiFinpartition σ) (Sym2.lift ⟨w, hw⟩)) /
            ((Fintype.card V).factorial : ℝ)) = 2 * ∑ e ∈ G.edgeFinset, q e * a e := by
        rw [mul_div_assoc', Finset.mul_sum]
        simp_rw [two_mul_sepEdgeWeightSum_eq_sum, G.caroWeiFinpartition_part_ne_iff]
        rw [G.avg_separated_weight_eq_sum_caroWeiSepProb w]
        have hrhs : 2 * ∑ e ∈ G.edgeFinset, q e * a e =
            ∑ u : V, ∑ v : V, if G.Adj u v then G.caroWeiSepProb u v * w u v else 0 := by
          have hdart : ∑ d : G.Dart, q d.edge * a d.edge =
              2 * ∑ e ∈ G.edgeFinset, q e * a e :=
            sum_dart_edge_eq_two_mul_sum_edgeFinset G (fun e ↦ q e * a e)
          rw [← hdart]
          calc ∑ d : G.Dart, q d.edge * a d.edge
              = ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2),
                  G.caroWeiSepProb p.1 p.2 * w p.1 p.2 := by
                refine Finset.sum_bij' (fun d _ ↦ (d.fst, d.snd))
                  (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
                  (fun d _ ↦ Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, d.adj⟩)
                  (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
            _ = ∑ u : V, ∑ v : V, if G.Adj u v then G.caroWeiSepProb u v * w u v else 0 := by
                rw [Finset.sum_filter, Finset.sum_product]
        exact hrhs.symm
      linarith
    rw [havg_eq]
    have hq_sum_nonneg : 0 ≤ ∑ e ∈ G.edgeFinset, q e * a e :=
      Finset.sum_nonneg fun e he ↦ mul_nonneg (hq_pos e he).le (ha e he)
    have hprod : (∑ e ∈ G.edgeFinset, Real.sqrt (a e)) ^ 2 ≤
        (∑ e ∈ G.edgeFinset, q e * a e) * ((1 - 1 / r) * n ^ 2 / 2) :=
      hcs_e.trans (mul_le_mul_of_nonneg_left hq_sum_inv hq_sum_nonneg)
    have hden_pos : 0 < (1 - 1 / r) * n ^ 2 := mul_pos hc_pos (sq_pos_of_pos hn_pos)
    calc (2 / ((1 - 1 / r) * n ^ 2)) * (∑ e ∈ G.edgeFinset, Real.sqrt (a e)) ^ 2
        ≤ (2 / ((1 - 1 / r) * n ^ 2)) *
            ((∑ e ∈ G.edgeFinset, q e * a e) * ((1 - 1 / r) * n ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = ∑ e ∈ G.edgeFinset, q e * a e := by
          have hr1_ne : r - 1 ≠ 0 := by linarith
          field_simp [hden_pos.ne', hr_pos.ne', hr1_ne]

/-- **Liu–Tang–Zhang (2026) Weighted Caro–Wei Inequality (`PMF` expectation form)**. -/
theorem weighted_caroWei_pmf_sepEdgeWeightSum (G : SimpleGraph V) [DecidableRel G.Adj]
    (hr2 : 2 ≤ G.cliqueNum) {a : Sym2 V → ℝ} (ha : ∀ e ∈ G.edgeFinset, 0 ≤ a e) :
    (2 / ((1 - 1 / (G.cliqueNum : ℝ)) * (Fintype.card V : ℝ) ^ 2)) *
        (∑ e ∈ G.edgeFinset, Real.sqrt (a e)) ^ 2 ≤
      ∑ P : Finpartition (Finset.univ : Finset V),
        (G.caroWeiDist P).toReal * G.sepEdgeWeightSum P a := by
  rw [G.expect_caroWeiDist_sepEdgeWeightSum_eq_avg a]
  exact G.weighted_caroWei_avg_sepEdgeWeightSum hr2 ha

end CaroWeiDistribution

/-! ### 4. Liu–Tang–Zhang Positive Square-Energy Turán Bound and Witnesses -/

section PositiveSquareEnergyTuran

/-- **Liu–Tang–Zhang (2026) Positive Square-Energy Strengthening of Turán's Theorem**: for every
nonempty finite simple graph `G` on `V`, `√s⁺(G) ≤ (1 - 1 / ω(G)) * |V|`. -/
theorem sqrt_posSquareEnergy_le {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Real.sqrt G.posSquareEnergy ≤ (1 - 1 / (G.cliqueNum : ℝ)) * (Fintype.card V : ℝ) := by
  classical
  rcases G.edgeFinset.eq_empty_or_nonempty with hempty | hE
  · have hbot : G = ⊥ := G.edgeFinset_eq_empty.mp hempty
    subst hbot
    rw [posSquareEnergy_bot, Real.sqrt_zero]
    have hpos : 0 < (⊥ : SimpleGraph V).cliqueNum :=
      Nat.pos_of_ne_zero (⊥ : SimpleGraph V).cliqueNum_ne_zero_of_finite
    have h1 : (1 : ℝ) ≤ (⊥ : SimpleGraph V).cliqueNum := by exact_mod_cast hpos
    have hc : 0 ≤ 1 - 1 / ((⊥ : SimpleGraph V).cliqueNum : ℝ) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      exact h1
    exact mul_nonneg hc (Nat.cast_nonneg _)
  · obtain ⟨e₀, he₀⟩ := hE
    have hr2 : 2 ≤ G.cliqueNum := by
      induction e₀ using Sym2.ind with | _ u v =>
        have huv : G.Adj u v := G.mem_edgeFinset.mp he₀
        have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
          rw [Finset.coe_pair, isClique_pair]
          exact fun _ ↦ huv
        simpa [Finset.card_pair huv.ne] using hcl.card_le_cliqueNum
    let r : ℕ := G.cliqueNum
    let n : ℝ := Fintype.card V
    let c : ℝ := 1 - 1 / (r : ℝ)
    have hr_pos : 0 < (r : ℝ) := by positivity
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hc_pos : 0 < c := by
      simp only [c, sub_pos, div_lt_one hr_pos]
      exact_mod_cast (by omega : 1 < r)
    let X : Matrix V V ℝ := G.isHermitian_adjMatrix_real.posPart
    let M : Matrix V V ℝ := X ⊙ X
    have hM_psd : M.PosSemidef :=
      G.isHermitian_adjMatrix_real.posPart_posSemidef.hadamard
        G.isHermitian_adjMatrix_real.posPart_posSemidef
    have hM_nn : ∀ u v, 0 ≤ M u v := fun u v ↦ by simp [M, mul_self_nonneg]
    have hX_symm : ∀ u v, X u v = X v u := fun u v ↦ by
      have ht := G.isHermitian_adjMatrix_real.posPart_transpose
      exact congrFun (congrFun ht.symm u) v
    have hM_symm : ∀ u v, M u v = M v u := fun u v ↦ by
      simp only [M, Matrix.hadamard_apply, hX_symm u v]
    let T : ℝ := G.posSquareEnergy
    have hT_nn : 0 ≤ T := G.posSquareEnergy_nonneg
    have hT_sum : T = ∑ u : V, ∑ v : V, M u v := by
      dsimp only [T]
      rw [G.posSquareEnergy_eq_sum_sq_posPart]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp [M, X, sq]
    let a : Sym2 V → ℝ := Sym2.lift ⟨M, hM_symm⟩
    have ha_nn : ∀ e ∈ G.edgeFinset, 0 ≤ a e := fun e _ ↦ by
      induction e using Sym2.ind with | _ u v => exact hM_nn u v
    let S : ℝ := ∑ e ∈ G.edgeFinset, Real.sqrt (a e)
    have hT_le_2S : T ≤ 2 * S := by
      have htr : T = ∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * X u v := by
        dsimp only [T]
        rw [G.posSquareEnergy_eq_trace_mul_posPart, Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          G.adjMatrix_apply]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        have hXvu : G.isHermitian_adjMatrix_real.posPart v u = X u v := hX_symm v u
        rw [hXvu]
        simp only [G.adj_comm u v]
      have htr_2 : T = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨X, hX_symm⟩ e := by
        rw [htr]
        have hdart : ∑ d : G.Dart, Sym2.lift ⟨X, hX_symm⟩ d.edge =
            2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨X, hX_symm⟩ e :=
          sum_dart_edge_eq_two_mul_sum_edgeFinset G (Sym2.lift ⟨X, hX_symm⟩)
        rw [← hdart]
        calc ∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * X u v
            = ∑ u : V, ∑ v : V, if G.Adj u v then X u v else 0 := by
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
              simp [adjMatrix_apply]
          _ = ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2),
                X p.1 p.2 := by
              rw [Finset.sum_filter, Finset.sum_product]
          _ = ∑ d : G.Dart, Sym2.lift ⟨X, hX_symm⟩ d.edge :=
              (Finset.sum_bij' (fun d _ ↦ (d.fst, d.snd))
                (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
                (fun d _ ↦ Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, d.adj⟩)
                (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
                fun _ _ ↦ rfl).symm
      rw [htr_2]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) two_pos.le
      induction e using Sym2.ind with | _ u v =>
        simp only [a, Sym2.lift_mk, M, Matrix.hadamard_apply]
        rw [← sq, Real.sqrt_sq_eq_abs]
        exact le_abs_self _
    have hcw := G.weighted_caroWei_avg_sepEdgeWeightSum hr2 ha_nn
    have hcf : G.CliqueFree (r + 1) := by
      intro s hs
      have hle := hs.isClique.card_le_cliqueNum
      rw [hs.card_eq] at hle
      dsimp only [r] at hle
      omega
    have hpt (σ : V ≃ Fin (Fintype.card V)) :
        G.sepEdgeWeightSum (G.caroWeiFinpartition σ) a ≤ c * T / 2 := by
      let k := (G.caroWeiBlocks σ).length
      have hk_pos : 0 < k := by
        dsimp only [k]
        rw [← card_caroWeiFinpartition_parts]
        exact G.card_caroWeiFinpartition_parts_pos σ
      have hk_le : k ≤ r := G.caroWeiBlocks_length_le_of_cliqueFree σ hcf
      have h2 := G.two_mul_sepEdgeWeightSum_eq_sum (G.caroWeiFinpartition σ) M hM_symm
      change 2 * G.sepEdgeWeightSum (G.caroWeiFinpartition σ) a = _ at h2
      have hsub : (∑ u : V, ∑ v : V,
            if G.Adj u v ∧ (G.caroWeiFinpartition σ).part u ≠ (G.caroWeiFinpartition σ).part v
            then M u v else 0) ≤
          ∑ u : V, ∑ v : V,
            if G.caroWeiBlockIdx σ u ≠ G.caroWeiBlockIdx σ v then M u v else 0 := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
        have hiff := G.caroWeiFinpartition_part_ne_iff σ u v
        by_cases hadj : G.Adj u v <;> by_cases hpart :
            (G.caroWeiFinpartition σ).part u ≠ (G.caroWeiFinpartition σ).part v
        · have hidx : G.caroWeiBlockIdx σ u ≠ G.caroWeiBlockIdx σ v := hiff.mp hpart
          simp [hadj, hpart, hidx]
        · have hidx : ¬ G.caroWeiBlockIdx σ u ≠ G.caroWeiBlockIdx σ v := fun h ↦ hpart (hiff.mpr h)
          simp [hadj, hpart, hidx]
        · have hidx : G.caroWeiBlockIdx σ u ≠ G.caroWeiBlockIdx σ v := hiff.mp hpart
          simp [hadj, hpart, hidx, hM_nn u v]
        · have hidx : ¬ G.caroWeiBlockIdx σ u ≠ G.caroWeiBlockIdx σ v := fun h ↦ hpart (hiff.mpr h)
          simp [hadj, hpart, hidx]
      have hpsd := Matrix.sum_ne_le_of_posSemidef hM_psd hk_pos (G.caroWeiBlockIdx σ)
      have hc_mono : 1 - 1 / (k : ℝ) ≤ c := by
        have hk_r : (k : ℝ) ≤ r := by exact_mod_cast hk_le
        have hk_pos_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
        linarith [one_div_le_one_div_of_le hk_pos_r hk_r]
      have hc_bound : (1 - 1 / (k : ℝ)) * ∑ u : V, ∑ v : V, M u v ≤ c * T := by
        rw [← hT_sum]
        exact mul_le_mul_of_nonneg_right hc_mono hT_nn
      linarith
    have havg_le : (∑ σ : V ≃ Fin (Fintype.card V),
          G.sepEdgeWeightSum (G.caroWeiFinpartition σ) a) /
          ((Fintype.card V).factorial : ℝ) ≤ c * T / 2 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      calc ∑ σ : V ≃ Fin (Fintype.card V), G.sepEdgeWeightSum (G.caroWeiFinpartition σ) a
          ≤ ∑ _σ : V ≃ Fin (Fintype.card V), (c * T / 2) := Finset.sum_le_sum fun σ _ ↦ hpt σ
        _ = c * T / 2 * ((Fintype.card V).factorial : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_equiv (Fintype.equivFin V),
            nsmul_eq_mul, mul_comm]
    have h4S : (2 * S) ^ 2 ≤ (c * n) ^ 2 * T := by
      have hden_pos : 0 < c * n ^ 2 := mul_pos hc_pos (sq_pos_of_pos hn_pos)
      have hmid : (2 / (c * n ^ 2)) * S ^ 2 ≤ c * T / 2 := hcw.trans havg_le
      have hmul := mul_le_mul_of_nonneg_left hmid
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hden_pos.le)
      have hlhs : 2 * (c * n ^ 2) * ((2 / (c * n ^ 2)) * S ^ 2) = (2 * S) ^ 2 := by
        field_simp [hden_pos.ne']
      have hrhs : 2 * (c * n ^ 2) * (c * T / 2) = (c * n) ^ 2 * T := by ring
      linarith
    have hT_sq : T ^ 2 ≤ (c * n) ^ 2 * T := by
      have hTS := mul_self_le_mul_self hT_nn hT_le_2S
      rw [← sq, ← sq] at hTS
      exact hTS.trans h4S
    rcases eq_or_lt_of_le hT_nn with hT0 | hTpos
    · dsimp only [T] at hT0
      rw [← hT0, Real.sqrt_zero]
      exact mul_nonneg hc_pos.le hn_pos.le
    · have hle : T ≤ (c * n) ^ 2 := by nlinarith
      exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hc_pos.le hn_pos.le, hle⟩

/-- Squared form of the Liu–Tang–Zhang (2026) positive square-energy Turán bound:
`s⁺(G) ≤ ((1 - 1 / ω(G)) * |V|)²`. -/
theorem posSquareEnergy_le_sq {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.posSquareEnergy ≤ ((1 - 1 / (G.cliqueNum : ℝ)) * (Fintype.card V : ℝ)) ^ 2 := by
  have hsqrt := G.sqrt_posSquareEnergy_le
  have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt
  rw [Real.mul_self_sqrt G.posSquareEnergy_nonneg, ← sq] at h1
  exact h1

/-- Concrete witness on `K₃`: `s⁺(K₃) = 4`, matching `((1 - 1/3) * 3)² = 4`. -/
theorem posSquareEnergy_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).posSquareEnergy = 4 := by
  have hcm : completeEquipartiteGraph 3 1 ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toFun := fun ⟨i, _⟩ ↦ i
      invFun := fun i ↦ (i, 0)
      left_inv := fun ⟨i, j⟩ ↦ by ext <;> simp [Subsingleton.elim j 0]
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro a b; rfl }
  rw [← hcm.posSquareEnergy_eq, posSquareEnergy_completeEquipartiteGraph (by omega) (by omega)]
  norm_num

/-- Concrete witness on `K_{2,2}`: `s⁺(K_{2,2}) = 4`, matching `((1 - 1/2) * 4)² = 4`. -/
theorem posSquareEnergy_completeEquipartiteGraph_two_two :
    (completeEquipartiteGraph 2 2).posSquareEnergy = 4 := by
  rw [posSquareEnergy_completeEquipartiteGraph (by omega) (by omega)]
  norm_num

/-- Concrete witness on `⊥ : SimpleGraph (Fin 3)`: `s⁺(⊥) = 0`. -/
theorem posSquareEnergy_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).posSquareEnergy = 0 :=
  posSquareEnergy_bot

end PositiveSquareEnergyTuran

end SimpleGraph
