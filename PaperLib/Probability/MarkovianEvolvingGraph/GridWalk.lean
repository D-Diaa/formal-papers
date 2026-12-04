/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.MarkovianEvolvingGraph.StationaryFlooding
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import TauCeti.Probability.Kernel.Invariance

import Mathlib.Tactic.Positivity

/-!
# Planar Grid Random Walks, Universal Degree Ratios, and Multi-Walker Stationarity

This module constructs discrete random-walk dynamics on bounded planar grids
`GridPoint K = Fin (K + 1) × Fin (K + 1)` embedded in `EuclideanSpace ℝ (Fin 2)` with spacing `ε`,
establishes universal `[1 / 16, 16]` degree-ratio and stationary-density bounds across all `K`, `ε`,
and `r ≥ 0`, and lifts detailed balance, stationarity, and ergodic uniqueness to `V`-indexed
independent walker ensembles:

1. **Grid move neighborhoods and universal 16-ratio (`SimpleGraph.GridPoint`,
   `SimpleGraph.gridEmbed`, `SimpleGraph.moveBall`, `SimpleGraph.card_moveBall_le_sixteen_mul`)**:
   2D half-step coordinate folding proves `|Γ(y)| ≤ 16 |Γ(x)|` unconditionally for all `K : ℕ`,
   `ε : ℝ`, `r ≥ 0`, and `x, y : GridPoint K`, bounding every stationary atom `π(x)` within factor
   `16` of the uniform grid law `1 / (K + 1) ^ 2`.
2. **Single- and multi-walker reversible kernels (`SimpleGraph.gridMoveKernel`,
   `SimpleGraph.gridMoveStationary`, `SimpleGraph.walkersKernel`,
   `SimpleGraph.walkersStationary`)**: detailed balance (`Kernel.IsReversible`) and stationarity
   (`Kernel.Invariant`) hold for all `r ≥ 0`; when `0 < ε` and `ε ≤ r`, nearest-neighbor grid
   connectivity and self-loops yield irreducibility, aperiodicity, and unique stationarity, while
   for `0 ≤ r < ε` and `1 ≤ K` the move kernel reduces to `Kernel.id` with multiple stationary laws.

## Main declarations

* `SimpleGraph.GridPoint`, `SimpleGraph.gridEmbed`, `SimpleGraph.sq_dist_gridEmbed`.
* `SimpleGraph.moveBall`, `SimpleGraph.moveNeighbors`,
  `SimpleGraph.card_moveBall_le_sixteen_mul`.
* `SimpleGraph.gridMoveKernel`, `SimpleGraph.gridMoveStationary`,
  `SimpleGraph.isReversible_gridMoveKernel`, `SimpleGraph.invariant_gridMoveKernel`,
  `SimpleGraph.gridMoveStationary_real_singleton_bounds`.
* `SimpleGraph.walkersKernel`, `SimpleGraph.walkersStationary`,
  `SimpleGraph.isReversible_walkersKernel`, `SimpleGraph.invariant_walkersKernel`,
  `SimpleGraph.eq_walkersStationary_of_invariant`,
  `SimpleGraph.exists_ne_walkersStationary_invariant_of_lt`,
  `SimpleGraph.geometricSnapshot`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace SimpleGraph

/-! ### 1. Planar grid embedding, move balls, and universal 16-to-1 folding -/

section GridMoveBall

/-- Discrete `(K + 1) × (K + 1)` planar grid carrier `Fin (K + 1) × Fin (K + 1)`. -/
abbrev GridPoint (K : ℕ) : Type := Fin (K + 1) × Fin (K + 1)

/-- Cardinality `Fintype.card (GridPoint K) = (K + 1) ^ 2`. -/
theorem card_gridPoint (K : ℕ) : Fintype.card (GridPoint K) = (K + 1) ^ 2 := by
  simp [GridPoint, sq]

/-- `GridPoint K` is nontrivial whenever `1 ≤ K`. -/
theorem nontrivial_gridPoint {K : ℕ} (hK : 1 ≤ K) : Nontrivial (GridPoint K) :=
  ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩), fun h ↦ by
    have := congrArg (fun p : GridPoint K ↦ (p.1 : ℕ)) h
    simp at this⟩

/-- Planar Euclidean embedding `(i, j) ↦ (i * ε, j * ε)` of `GridPoint K` into
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def gridEmbed {K : ℕ} (ε : ℝ) (x : GridPoint K) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun c : Fin 2 ↦ if c = 0 then ((x.1 : ℕ) : ℝ) * ε else ((x.2 : ℕ) : ℝ) * ε

/-- Definitional unfolding of `SimpleGraph.gridEmbed`. -/
theorem gridEmbed_def {K : ℕ} (ε : ℝ) (x : GridPoint K) :
    gridEmbed ε x =
      WithLp.toLp 2 fun c : Fin 2 ↦
        if c = 0 then ((x.1 : ℕ) : ℝ) * ε else ((x.2 : ℕ) : ℝ) * ε := rfl

/-- Squared Euclidean distance formula between embedded grid points. -/
theorem sq_dist_gridEmbed {K : ℕ} (ε : ℝ) (x y : GridPoint K) :
    Dist.dist (gridEmbed ε x) (gridEmbed ε y) ^ (2 : ℕ) =
      ((((x.1 : ℕ) : ℝ) - ((y.1 : ℕ) : ℝ)) ^ (2 : ℕ) +
        (((x.2 : ℕ) : ℝ) - ((y.2 : ℕ) : ℝ)) ^ (2 : ℕ)) * ε ^ (2 : ℕ) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [gridEmbed_def, WithLp.ofLp_toLp, ↓reduceIte, h10, Real.dist_eq, sq_abs]
  ring

/-- Closed Euclidean move ball `Γ(x) = {y : GridPoint K | dist(x, y) ≤ r}` on `GridPoint K`. -/
noncomputable def moveBall {K : ℕ} (ε r : ℝ) (x : GridPoint K) : Finset (GridPoint K) :=
  by classical exact Finset.univ.filter fun y ↦ Dist.dist (gridEmbed ε x) (gridEmbed ε y) ≤ r

/-- Definitional unfolding of `SimpleGraph.moveBall`. -/
theorem moveBall_def {K : ℕ} (ε r : ℝ) (x : GridPoint K) :
    moveBall ε r x =
      by classical exact
        Finset.univ.filter fun y ↦ Dist.dist (gridEmbed ε x) (gridEmbed ε y) ≤ r := rfl

/-- Membership characterization for `SimpleGraph.moveBall`. -/
@[simp]
theorem mem_moveBall_iff {K : ℕ} {ε r : ℝ} {x y : GridPoint K} :
    y ∈ moveBall ε r x ↔ Dist.dist (gridEmbed ε x) (gridEmbed ε y) ≤ r := by
  classical
  simp [moveBall_def]

/-- Symmetry `y ∈ moveBall ε r x ↔ x ∈ moveBall ε r y`. -/
theorem mem_moveBall_comm {K : ℕ} (ε r : ℝ) (x y : GridPoint K) :
    y ∈ moveBall ε r x ↔ x ∈ moveBall ε r y := by
  rw [mem_moveBall_iff, mem_moveBall_iff, _root_.dist_comm]

/-- Self-loop membership `x ∈ moveBall ε r x` whenever `0 ≤ r`. -/
theorem self_mem_moveBall {K : ℕ} (ε : ℝ) {r : ℝ} (hr : 0 ≤ r) (x : GridPoint K) :
    x ∈ moveBall ε r x := by
  rw [mem_moveBall_iff, _root_.dist_self]
  exact hr

/-- Nonempty move neighborhood `insert x (moveBall ε r x)` (equals `moveBall ε r x` for `0 ≤ r`). -/
noncomputable def moveNeighbors {K : ℕ} (ε r : ℝ) (x : GridPoint K) : Finset (GridPoint K) :=
  by classical exact insert x (moveBall ε r x)

/-- When `0 ≤ r`, `moveNeighbors ε r x = moveBall ε r x`. -/
@[simp]
theorem moveNeighbors_eq_moveBall {K : ℕ} (ε : ℝ) {r : ℝ} (hr : 0 ≤ r) (x : GridPoint K) :
    moveNeighbors ε r x = moveBall ε r x := by
  classical
  exact Finset.insert_eq_of_mem (self_mem_moveBall ε hr x)

/-- Membership in `moveNeighbors ε r x` is symmetric in `x` and `y`. -/
theorem mem_moveNeighbors_comm {K : ℕ} (ε r : ℝ) (x y : GridPoint K) :
    y ∈ moveNeighbors ε r x ↔ x ∈ moveNeighbors ε r y := by
  classical
  simp only [moveNeighbors, Finset.mem_insert, mem_moveBall_iff, _root_.dist_comm]
  exact or_congr eq_comm Iff.rfl

/-- `1 ≤ (moveNeighbors ε r x).card` unconditionally for all `ε r : ℝ` and `x : GridPoint K`. -/
theorem one_le_card_moveNeighbors {K : ℕ} (ε r : ℝ) (x : GridPoint K) :
    1 ≤ (moveNeighbors ε r x).card := by
  classical
  exact Finset.card_pos.mpr ⟨x, Finset.mem_insert_self x _⟩

private def fold1D {K : ℕ} (x₀ y₀ z : Fin (K + 1)) : Fin (K + 1) :=
  let h := Int.natAbs (((z : ℕ) : ℤ) - ((y₀ : ℕ) : ℤ)) / 2
  ⟨if (x₀ : ℕ) + h ≤ K then (x₀ : ℕ) + h else (x₀ : ℕ) - h, by
    have hz := z.2
    have hy := y₀.2
    have hx := x₀.2
    dsimp [h]
    split_ifs <;> omega⟩

private lemma natAbs_fold1D_eq {K : ℕ} (x₀ y₀ z : Fin (K + 1)) :
    Int.natAbs (((fold1D x₀ y₀ z : ℕ) : ℤ) - ((x₀ : ℕ) : ℤ)) =
      Int.natAbs (((z : ℕ) : ℤ) - ((y₀ : ℕ) : ℤ)) / 2 := by
  have hz := z.2
  have hy := y₀.2
  have hx := x₀.2
  simp only [fold1D]
  split_ifs <;> omega

private lemma abs_nat_sub_eq_natAbs (a b : ℕ) :
    |(a : ℝ) - (b : ℝ)| = (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ) := by
  rcases le_total a b with hab | hba
  · have hle : (a : ℝ) - (b : ℝ) ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr hab)
    have hnat : Int.natAbs ((a : ℤ) - (b : ℤ)) = b - a := by omega
    rw [abs_of_nonpos hle, hnat, Nat.cast_sub hab]
    ring
  · have hge : 0 ≤ (a : ℝ) - (b : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hba)
    have hnat : Int.natAbs ((a : ℤ) - (b : ℤ)) = a - b := by omega
    rw [abs_of_nonneg hge, hnat, Nat.cast_sub hba]

private lemma sq_sub_fold1D_le {K : ℕ} (x₀ y₀ z : Fin (K + 1)) :
    (((fold1D x₀ y₀ z : ℕ) : ℝ) - ((x₀ : ℕ) : ℝ)) ^ (2 : ℕ) ≤
      (((z : ℕ) : ℝ) - ((y₀ : ℕ) : ℝ)) ^ (2 : ℕ) := by
  rw [sq_le_sq, abs_nat_sub_eq_natAbs, abs_nat_sub_eq_natAbs]
  exact_mod_cast (show Int.natAbs (((fold1D x₀ y₀ z : ℕ) : ℤ) - ((x₀ : ℕ) : ℤ)) ≤
    Int.natAbs (((z : ℕ) : ℤ) - ((y₀ : ℕ) : ℤ)) by rw [natAbs_fold1D_eq]; omega)

private lemma card_filter_fold1D_le_four {K : ℕ} (x₀ y₀ w : Fin (K + 1)) :
    (Finset.univ.filter fun z : Fin (K + 1) ↦ fold1D x₀ y₀ z = w).card ≤ 4 := by
  let h₀ : ℕ := Int.natAbs (((w : ℕ) : ℤ) - ((x₀ : ℕ) : ℤ))
  let yZ : ℤ := ((y₀ : ℕ) : ℤ)
  let cand : Finset ℤ :=
    {yZ + 2 * (h₀ : ℤ), yZ - 2 * (h₀ : ℤ), yZ + (2 * (h₀ : ℤ) + 1), yZ - (2 * (h₀ : ℤ) + 1)}
  have hcand_card : cand.card ≤ 4 := by
    dsimp [cand]
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    simp
  let emb : Fin (K + 1) → ℤ := fun z ↦ ((z : ℕ) : ℤ)
  have hemb_inj : Function.Injective emb := fun a b hab ↦ Fin.ext (Int.ofNat.inj hab)
  have hsub : (Finset.univ.filter fun z : Fin (K + 1) ↦ fold1D x₀ y₀ z = w).image emb ⊆ cand := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    have hfw : fold1D x₀ y₀ z = w := (Finset.mem_filter.mp hz).2
    have hdiv : Int.natAbs (((z : ℕ) : ℤ) - yZ) / 2 = h₀ := by
      have := (natAbs_fold1D_eq x₀ y₀ z).symm
      rwa [hfw] at this
    simp only [cand, emb, Finset.mem_insert, Finset.mem_singleton]
    omega
  calc (Finset.univ.filter fun z : Fin (K + 1) ↦ fold1D x₀ y₀ z = w).card
      = ((Finset.univ.filter fun z : Fin (K + 1) ↦ fold1D x₀ y₀ z = w).image emb).card :=
        (Finset.card_image_of_injective _ hemb_inj).symm
    _ ≤ cand.card := Finset.card_le_card hsub
    _ ≤ 4 := hcand_card

/-- **Universal Planar Grid Move-Ball Ratio (`|Γ(y)| ≤ 16 |Γ(x)|`)**: for every `K : ℕ`,
`ε r : ℝ`, and `x, y : GridPoint K`, `(moveBall ε r y).card ≤ 16 * (moveBall ε r x).card`. -/
theorem card_moveBall_le_sixteen_mul {K : ℕ} (ε r : ℝ) (x y : GridPoint K) :
    (moveBall ε r y).card ≤ 16 * (moveBall ε r x).card := by
  classical
  let fold2D : GridPoint K → GridPoint K := fun z ↦ (fold1D x.1 y.1 z.1, fold1D x.2 y.2 z.2)
  have hmaps : (moveBall ε r y).image fold2D ⊆ moveBall ε r x := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    rw [mem_moveBall_iff] at hz ⊢
    have hsq_le : Dist.dist (gridEmbed ε x) (gridEmbed ε (fold2D z)) ^ (2 : ℕ) ≤
        Dist.dist (gridEmbed ε y) (gridEmbed ε z) ^ (2 : ℕ) := by
      rw [sq_dist_gridEmbed, sq_dist_gridEmbed]
      have h1 : (((fold1D x.1 y.1 z.1 : ℕ) : ℝ) - ((x.1 : ℕ) : ℝ)) ^ (2 : ℕ) =
          (((x.1 : ℕ) : ℝ) - ((fold1D x.1 y.1 z.1 : ℕ) : ℝ)) ^ (2 : ℕ) := by ring
      have h2 : (((fold1D x.2 y.2 z.2 : ℕ) : ℝ) - ((x.2 : ℕ) : ℝ)) ^ (2 : ℕ) =
          (((x.2 : ℕ) : ℝ) - ((fold1D x.2 y.2 z.2 : ℕ) : ℝ)) ^ (2 : ℕ) := by ring
      have h3 : (((z.1 : ℕ) : ℝ) - ((y.1 : ℕ) : ℝ)) ^ (2 : ℕ) =
          (((y.1 : ℕ) : ℝ) - ((z.1 : ℕ) : ℝ)) ^ (2 : ℕ) := by ring
      have h4 : (((z.2 : ℕ) : ℝ) - ((y.2 : ℕ) : ℝ)) ^ (2 : ℕ) =
          (((y.2 : ℕ) : ℝ) - ((z.2 : ℕ) : ℝ)) ^ (2 : ℕ) := by ring
      have hs1 := sq_sub_fold1D_le x.1 y.1 z.1
      have hs2 := sq_sub_fold1D_le x.2 y.2 z.2
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ε)
    have hdist_le : Dist.dist (gridEmbed ε x) (gridEmbed ε (fold2D z)) ≤
        Dist.dist (gridEmbed ε y) (gridEmbed ε z) :=
      le_of_pow_le_pow_left₀ (by omega) _root_.dist_nonneg hsq_le
    exact hdist_le.trans hz
  have hfiber : ∀ w ∈ (moveBall ε r y).image fold2D,
      ((moveBall ε r y).filter fun z ↦ fold2D z = w).card ≤ 16 := by
    intro w _
    let F₁ := Finset.univ.filter fun z₁ : Fin (K + 1) ↦ fold1D x.1 y.1 z₁ = w.1
    let F₂ := Finset.univ.filter fun z₂ : Fin (K + 1) ↦ fold1D x.2 y.2 z₂ = w.2
    have hsub_prod : ((moveBall ε r y).filter fun z ↦ fold2D z = w) ⊆ F₁ ×ˢ F₂ := by
      intro z hz
      have hfz : fold2D z = w := (Finset.mem_filter.mp hz).2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hfz⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd hfz⟩⟩
    calc ((moveBall ε r y).filter fun z ↦ fold2D z = w).card
        ≤ (F₁ ×ˢ F₂).card := Finset.card_le_card hsub_prod
      _ = F₁.card * F₂.card := Finset.card_product F₁ F₂
      _ ≤ 4 * 4 := Nat.mul_le_mul (card_filter_fold1D_le_four x.1 y.1 w.1)
          (card_filter_fold1D_le_four x.2 y.2 w.2)
      _ = 16 := by norm_num
  calc (moveBall ε r y).card
      ≤ 16 * ((moveBall ε r y).image fold2D).card := Finset.card_le_mul_card_image _ 16 hfiber
    _ ≤ 16 * (moveBall ε r x).card := Nat.mul_le_mul_left 16 (Finset.card_le_card hmaps)

end GridMoveBall

/-! ### 2. Single- and multi-walker reversible kernels, stationarity, and uniqueness -/

section WalkersMarkovChain

/-- Single-walker transition weight on `GridPoint K`, uniform over `moveNeighbors ε r x`. -/
noncomputable def gridMoveWeight (K : ℕ) (ε r : ℝ) (x y : GridPoint K) : ℝ≥0∞ :=
  by classical exact
    if y ∈ moveNeighbors ε r x then (1 : ℝ≥0∞) / ((moveNeighbors ε r x).card : ℝ≥0∞) else 0

/-- Row-sum normalization `∑' y, gridMoveWeight K ε r x y = 1`. -/
theorem tsum_gridMoveWeight (K : ℕ) (ε r : ℝ) (x : GridPoint K) :
    ∑' y : GridPoint K, gridMoveWeight K ε r x y = 1 := by
  classical
  rw [tsum_fintype]
  simp only [gridMoveWeight]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hpos : (moveNeighbors ε r x).card ≠ 0 :=
    Nat.pos_iff_ne_zero.mp (one_le_card_moveNeighbors ε r x)
  exact ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _)

/-- Single-walker transition `PMF` on `GridPoint K`. -/
noncomputable def gridMovePMF (K : ℕ) (ε r : ℝ) (x : GridPoint K) : PMF (GridPoint K) :=
  ⟨gridMoveWeight K ε r x, CompleteLattice.summable.hasSum_iff.mpr (tsum_gridMoveWeight K ε r x)⟩

/-- **Single-walker grid move Markov kernel** on `GridPoint K`. -/
noncomputable def gridMoveKernel (K : ℕ) (ε r : ℝ) : Kernel (GridPoint K) (GridPoint K) :=
  Kernel.ofPMF (gridMovePMF K ε r)

/-- Definitional unfolding of `SimpleGraph.gridMoveKernel`. -/
theorem gridMoveKernel_def (K : ℕ) (ε r : ℝ) :
    gridMoveKernel K ε r = Kernel.ofPMF (gridMovePMF K ε r) := rfl

/-- `gridMoveKernel K ε r` is a Markov kernel. -/
instance instIsMarkovKernelGridMove (K : ℕ) (ε r : ℝ) : IsMarkovKernel (gridMoveKernel K ε r) := by
  rw [gridMoveKernel_def]; infer_instance

/-- Singleton transition mass of `gridMoveKernel K ε r`. -/
@[simp]
theorem gridMoveKernel_apply_singleton (K : ℕ) (ε r : ℝ) (x y : GridPoint K) :
    gridMoveKernel K ε r x {y} = gridMoveWeight K ε r x y := by
  rw [gridMoveKernel_def, Kernel.ofPMF_apply_singleton]; rfl

/-- Total degree sum `Z = ∑ z : GridPoint K, |moveNeighbors ε r z|`. -/
noncomputable def totalMoveDegree (K : ℕ) (ε r : ℝ) : ℕ :=
  ∑ z : GridPoint K, (moveNeighbors ε r z).card

private lemma totalMoveDegree_pos (K : ℕ) (ε r : ℝ) : 0 < totalMoveDegree K ε r := by
  have h0 : ((⟨0, Nat.succ_pos K⟩, ⟨0, Nat.succ_pos K⟩) : GridPoint K) ∈ Finset.univ :=
    Finset.mem_univ _
  exact lt_of_lt_of_le (one_le_card_moveNeighbors ε r _)
    (Finset.single_le_sum (fun z _ ↦ Nat.zero_le (moveNeighbors ε r z).card) h0)

/-- Stationary weight `|moveNeighbors ε r x| / totalMoveDegree K ε r` on `GridPoint K`. -/
noncomputable def gridMoveStatWeight (K : ℕ) (ε r : ℝ) (x : GridPoint K) : ℝ≥0∞ :=
  ((moveNeighbors ε r x).card : ℝ≥0∞) / (totalMoveDegree K ε r : ℝ≥0∞)

/-- Total stationary weight normalization `∑' x, gridMoveStatWeight K ε r x = 1`. -/
theorem tsum_gridMoveStatWeight (K : ℕ) (ε r : ℝ) :
    ∑' x : GridPoint K, gridMoveStatWeight K ε r x = 1 := by
  rw [tsum_fintype]
  simp only [gridMoveStatWeight, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
  change (totalMoveDegree K ε r : ℝ≥0∞) * (totalMoveDegree K ε r : ℝ≥0∞)⁻¹ = 1
  exact ENNReal.mul_inv_cancel
    (Nat.cast_ne_zero.mpr (totalMoveDegree_pos K ε r).ne') (ENNReal.natCast_ne_top _)

/-- Stationary `PMF` of a single grid random walker on `GridPoint K`. -/
noncomputable def gridMoveStationaryPMF (K : ℕ) (ε r : ℝ) : PMF (GridPoint K) :=
  ⟨gridMoveStatWeight K ε r,
    CompleteLattice.summable.hasSum_iff.mpr (tsum_gridMoveStatWeight K ε r)⟩

/-- **Single-walker stationary probability measure** `π` on `GridPoint K`. -/
noncomputable def gridMoveStationary (K : ℕ) (ε r : ℝ) : Measure (GridPoint K) :=
  (gridMoveStationaryPMF K ε r).toMeasure

/-- `gridMoveStationary K ε r` is a probability measure. -/
instance instIsProbabilityMeasureGridMoveStationary (K : ℕ) (ε r : ℝ) :
    IsProbabilityMeasure (gridMoveStationary K ε r) := by
  unfold gridMoveStationary; infer_instance

/-- Singleton mass of `gridMoveStationary K ε r`. -/
@[simp]
theorem gridMoveStationary_apply_singleton (K : ℕ) (ε r : ℝ) (x : GridPoint K) :
    gridMoveStationary K ε r {x} = gridMoveStatWeight K ε r x := by
  unfold gridMoveStationary
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
  rfl

private lemma gridMove_flux_symm (K : ℕ) (ε r : ℝ) (x y : GridPoint K) :
    gridMoveStatWeight K ε r x * gridMoveWeight K ε r x y =
      gridMoveStatWeight K ε r y * gridMoveWeight K ε r y x := by
  classical
  simp only [gridMoveStatWeight, gridMoveWeight]
  by_cases hxy : y ∈ moveNeighbors ε r x
  · have hyx : x ∈ moveNeighbors ε r y := (mem_moveNeighbors_comm ε r x y).mp hxy
    simp only [hxy, hyx, ↓reduceIte, div_eq_mul_inv, one_mul]
    have hx0 : ((moveNeighbors ε r x).card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (one_le_card_moveNeighbors ε r x))
    have hy0 : ((moveNeighbors ε r y).card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (one_le_card_moveNeighbors ε r y))
    calc ((moveNeighbors ε r x).card : ℝ≥0∞) * (totalMoveDegree K ε r : ℝ≥0∞)⁻¹ *
          ((moveNeighbors ε r x).card : ℝ≥0∞)⁻¹
        = (((moveNeighbors ε r x).card : ℝ≥0∞) * ((moveNeighbors ε r x).card : ℝ≥0∞)⁻¹) *
            (totalMoveDegree K ε r : ℝ≥0∞)⁻¹ := by ring
      _ = (totalMoveDegree K ε r : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hx0 (ENNReal.natCast_ne_top _), one_mul]
      _ = (((moveNeighbors ε r y).card : ℝ≥0∞) * ((moveNeighbors ε r y).card : ℝ≥0∞)⁻¹) *
            (totalMoveDegree K ε r : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hy0 (ENNReal.natCast_ne_top _), one_mul]
      _ = _ := by ring
  · have hyx : x ∉ moveNeighbors ε r y := fun h ↦ hxy ((mem_moveNeighbors_comm ε r x y).mpr h)
    simp [hxy, hyx]

/-- Detailed balance of `gridMoveKernel K ε r` with respect to `gridMoveStationary K ε r`. -/
theorem isReversible_gridMoveKernel (K : ℕ) (ε r : ℝ) :
    (gridMoveKernel K ε r).IsReversible (gridMoveStationary K ε r) := by
  rw [Kernel.isReversible_iff_singleton]
  intro x y
  simp [gridMove_flux_symm K ε r x y]

/-- Stationarity of `gridMoveStationary K ε r` under `gridMoveKernel K ε r`. -/
theorem invariant_gridMoveKernel (K : ℕ) (ε r : ℝ) :
    (gridMoveKernel K ε r).Invariant (gridMoveStationary K ε r) :=
  (isReversible_gridMoveKernel K ε r).invariant

/-- **Universal `[1 / 16, 16]` Stationary Density Bounds on `GridPoint K`**: for all `K : ℕ`,
`ε : ℝ`, `r ≥ 0`, and `x : GridPoint K`,
`1 / (16 * (K + 1) ^ 2) ≤ (gridMoveStationary K ε r).real {x} ≤ 16 / (K + 1) ^ 2`. -/
theorem gridMoveStationary_real_singleton_bounds {K : ℕ} (ε : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (x : GridPoint K) :
    1 / (16 * ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ)) ≤ (gridMoveStationary K ε r).real {x} ∧
      (gridMoveStationary K ε r).real {x} ≤ 16 / ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
  have hreal : (gridMoveStationary K ε r).real {x} =
      ((moveBall ε r x).card : ℝ) / (totalMoveDegree K ε r : ℝ) := by
    rw [Measure.real, gridMoveStationary_apply_singleton, gridMoveStatWeight,
      moveNeighbors_eq_moveBall ε hr x,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hZ_eq : (totalMoveDegree K ε r : ℝ) =
      ∑ z : GridPoint K, ((moveBall ε r z).card : ℝ) := by
    unfold totalMoveDegree
    push_cast
    exact Finset.sum_congr rfl fun z _ ↦ by rw [moveNeighbors_eq_moveBall ε hr z]
  have hZ_pos : (0 : ℝ) < (totalMoveDegree K ε r : ℝ) :=
    Nat.cast_pos.mpr (totalMoveDegree_pos K ε r)
  have hcard_grid : ((Fintype.card (GridPoint K) : ℕ) : ℝ) = ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
    rw [card_gridPoint]; push_cast; rfl
  have hZ_le : (totalMoveDegree K ε r : ℝ) ≤
      16 * ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ) * ((moveBall ε r x).card : ℝ) := by
    rw [hZ_eq]
    calc ∑ z : GridPoint K, ((moveBall ε r z).card : ℝ)
        ≤ ∑ _z : GridPoint K, (16 * ((moveBall ε r x).card : ℝ)) :=
          Finset.sum_le_sum fun z _ ↦ by exact_mod_cast card_moveBall_le_sixteen_mul ε r x z
      _ = 16 * ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ) * ((moveBall ε r x).card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_grid]; ring
  have hZ_ge : ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ) * ((moveBall ε r x).card : ℝ) / 16 ≤
      (totalMoveDegree K ε r : ℝ) := by
    rw [hZ_eq, div_le_iff₀ (by norm_num)]
    calc ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ) * ((moveBall ε r x).card : ℝ)
        = ∑ _z : GridPoint K, ((moveBall ε r x).card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_grid]
      _ ≤ ∑ z : GridPoint K, (16 * ((moveBall ε r z).card : ℝ)) :=
          Finset.sum_le_sum fun z _ ↦ by exact_mod_cast card_moveBall_le_sixteen_mul ε r z x
      _ = (∑ z : GridPoint K, ((moveBall ε r z).card : ℝ)) * 16 := by
          rw [← Finset.mul_sum]; ring
  have hx_pos : (0 : ℝ) < ((moveBall ε r x).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, self_mem_moveBall ε hr x⟩)
  rw [hreal]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hZ_pos, one_mul]
    linarith
  · rw [div_le_div_iff₀ hZ_pos (by positivity)]
    linarith

/-- Multi-walker transition weight `∏ i : V, gridMoveWeight K ε r (P i) (Q i)` on
`V → GridPoint K`. -/
noncomputable def walkersWeight (V : Type*) [Fintype V] (K : ℕ) (ε r : ℝ)
    (P Q : V → GridPoint K) : ℝ≥0∞ :=
  ∏ i : V, gridMoveWeight K ε r (P i) (Q i)

/-- Row-sum normalization `∑' Q, walkersWeight V K ε r P Q = 1`. -/
theorem tsum_walkersWeight (V : Type*) [Fintype V] (K : ℕ) (ε r : ℝ)
    (P : V → GridPoint K) :
    ∑' Q : V → GridPoint K, walkersWeight V K ε r P Q = 1 := by
  classical
  rw [tsum_fintype]
  unfold walkersWeight
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simpa [tsum_fintype] using tsum_gridMoveWeight K ε r (P i)

/-- Multi-walker transition `PMF` on `V → GridPoint K`. -/
noncomputable def walkersPMF (V : Type*) [Fintype V] (K : ℕ) (ε r : ℝ)
    (P : V → GridPoint K) : PMF (V → GridPoint K) :=
  ⟨walkersWeight V K ε r P, CompleteLattice.summable.hasSum_iff.mpr (tsum_walkersWeight V K ε r P)⟩

/-- **Multi-walker transition kernel** on `V → GridPoint K`. -/
noncomputable def walkersKernel (V : Type*) [Fintype V] (K : ℕ) (ε r : ℝ) :
    Kernel (V → GridPoint K) (V → GridPoint K) :=
  Kernel.ofPMF (walkersPMF V K ε r)

/-- Definitional unfolding of `SimpleGraph.walkersKernel`. -/
theorem walkersKernel_def (V : Type*) [Fintype V] (K : ℕ) (ε r : ℝ) :
    walkersKernel V K ε r = Kernel.ofPMF (walkersPMF V K ε r) := rfl

/-- `walkersKernel V K ε r` is a Markov kernel. -/
instance instIsMarkovKernelWalkers (V : Type*) [Fintype V] (K : ℕ) (ε r : ℝ) :
    IsMarkovKernel (walkersKernel V K ε r) := by
  rw [walkersKernel_def]; infer_instance

/-- Singleton transition mass of `walkersKernel V K ε r`. -/
@[simp]
theorem walkersKernel_apply_singleton (V : Type*) [Fintype V] (K : ℕ) (ε r : ℝ)
    (P Q : V → GridPoint K) :
    walkersKernel V K ε r P {Q} = ∏ i : V, gridMoveWeight K ε r (P i) (Q i) := by
  rw [walkersKernel_def, Kernel.ofPMF_apply_singleton]; rfl

/-- **Multi-walker stationary product measure**
`Measure.pi (fun _ : V ↦ gridMoveStationary K ε r)`. -/
noncomputable def walkersStationary (V : Type*) [Fintype V] (K : ℕ) (ε r : ℝ) :
    Measure (V → GridPoint K) :=
  Measure.pi fun _ : V ↦ gridMoveStationary K ε r

/-- Definitional unfolding of `SimpleGraph.walkersStationary`. -/
theorem walkersStationary_def (V : Type*) [Fintype V] (K : ℕ) (ε r : ℝ) :
    walkersStationary V K ε r = Measure.pi fun _ : V ↦ gridMoveStationary K ε r := rfl

/-- `walkersStationary V K ε r` is a probability measure. -/
instance instIsProbabilityMeasureWalkersStationary (V : Type*) [Fintype V] (K : ℕ) (ε r : ℝ) :
    IsProbabilityMeasure (walkersStationary V K ε r) := by
  rw [walkersStationary_def]; infer_instance

private lemma walkersStationary_apply_singleton (V : Type*) [Fintype V] (K : ℕ) (ε r : ℝ)
    (P : V → GridPoint K) :
    walkersStationary V K ε r {P} = ∏ i : V, gridMoveStatWeight K ε r (P i) := by
  rw [walkersStationary_def]
  have hpi : ({P} : Set (V → GridPoint K)) = Set.univ.pi fun i ↦ ({P i} : Set (GridPoint K)) := by
    ext Q; simp [funext_iff]
  rw [hpi, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ gridMoveStationary_apply_singleton K ε r (P i)

/-- **Detailed balance of `walkersKernel V K ε r`** with respect to `walkersStationary V K ε r`. -/
theorem isReversible_walkersKernel (V : Type*) [Fintype V] (K : ℕ) (ε r : ℝ) :
    (walkersKernel V K ε r).IsReversible (walkersStationary V K ε r) := by
  rw [Kernel.isReversible_iff_singleton]
  intro P Q
  rw [walkersStationary_apply_singleton, walkersStationary_apply_singleton,
    walkersKernel_apply_singleton, walkersKernel_apply_singleton,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ gridMove_flux_symm K ε r (P i) (Q i)

/-- **Stationarity of `walkersStationary V K ε r`** under `walkersKernel V K ε r` for all `K`, `ε`,
and `r`. -/
theorem invariant_walkersKernel (V : Type*) [Fintype V] (K : ℕ) (ε r : ℝ) :
    (walkersKernel V K ε r).Invariant (walkersStationary V K ε r) :=
  (isReversible_walkersKernel V K ε r).invariant

/-- Support displacement bound (`0 ≤ r`): whenever `walkersKernel V K ε r P {Q} ≠ 0`, every agent
`i : V` moves by Euclidean distance at most `r`. -/
theorem dist_le_of_walkersKernel_ne_zero {V : Type*} [Fintype V] {K : ℕ} {ε r : ℝ} (hr : 0 ≤ r)
    {P Q : V → GridPoint K} (hne : walkersKernel V K ε r P {Q} ≠ 0) (i : V) :
    Dist.dist (gridEmbed ε (P i)) (gridEmbed ε (Q i)) ≤ r := by
  rw [walkersKernel_apply_singleton, Finset.prod_ne_zero_iff] at hne
  have hi := hne i (Finset.mem_univ i)
  classical
  simp only [gridMoveWeight, moveNeighbors_eq_moveBall ε hr (P i), ne_eq, ite_eq_right_iff,
    not_forall] at hi
  exact mem_moveBall_iff.mp hi.choose

private lemma walkersKernel_pow_apply_singleton (V : Type*) [Fintype V] (K : ℕ) (ε r : ℝ)
    (n : ℕ) (P Q : V → GridPoint K) :
    ((walkersKernel V K ε r) ^ n) P {Q} =
      ∏ i : V, ((gridMoveKernel K ε r) ^ n) (P i) {Q i} := by
  induction n generalizing Q with
  | zero =>
    classical
    rw [show ((walkersKernel V K ε r) ^ 0 : Kernel _ _) = Kernel.id from rfl,
      show ((gridMoveKernel K ε r) ^ 0 : Kernel _ _) = Kernel.id from rfl,
      Kernel.id_apply]
    by_cases hPQ : Q = P
    · subst hPQ
      rw [Measure.dirac_apply_of_mem (Set.mem_singleton _)]
      symm
      exact Finset.prod_eq_one fun i _ ↦ by
        rw [Kernel.id_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hPQ
      rw [Measure.dirac_apply' _ (measurableSet_singleton Q),
        Set.indicator_of_notMem (by simpa [eq_comm] using hPQ)]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton (Q i₀)),
        Set.indicator_of_notMem (by simpa [eq_comm] using hi₀)]
  | succ n ih =>
    classical
    rw [Kernel.pow_add_apply_singleton, pow_one, tsum_fintype]
    simp_rw [ih, walkersKernel_apply_singleton, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (f := fun i z ↦
      ((gridMoveKernel K ε r ^ n) (P i)) {z} * gridMoveWeight K ε r z (Q i))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Kernel.pow_add_apply_singleton, pow_one, tsum_fintype]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [gridMoveKernel_apply_singleton]

private def natManhattan {K : ℕ} (a b : GridPoint K) : ℕ :=
  ((a.1 : ℕ) - (b.1 : ℕ)) + ((b.1 : ℕ) - (a.1 : ℕ)) +
    (((a.2 : ℕ) - (b.2 : ℕ)) + ((b.2 : ℕ) - (a.2 : ℕ)))

private lemma sq_sub_le_one_of_natDist_le_one {x y : ℕ} (h : (x - y) + (y - x) ≤ 1) :
    ((x : ℝ) - (y : ℝ)) ^ (2 : ℕ) ≤ ((x - y + (y - x) : ℕ) : ℝ) := by
  rcases (show x = y ∨ x = y + 1 ∨ y = x + 1 by omega) with rfl | rfl | rfl <;>
    { push_cast; norm_num }

private lemma isIrreducible_gridMoveKernel {K : ℕ} {ε r : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) :
    Kernel.IsIrreducible Measure.count (gridMoveKernel K ε r) := by
  have hr : 0 ≤ r := le_trans hε.le hεr
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hstep1 : ∀ a b : GridPoint K, natManhattan a b ≤ 1 →
      (gridMoveKernel K ε r).Reaches a b := by
    intro a b hman
    refine Kernel.reaches_of_pos ?_
    rw [gridMoveKernel_apply_singleton]
    classical
    have hmem : b ∈ moveNeighbors ε r a := by
      rw [moveNeighbors_eq_moveBall ε hr a, mem_moveBall_iff]
      have hsq : Dist.dist (gridEmbed ε a) (gridEmbed ε b) ^ (2 : ℕ) ≤ r ^ (2 : ℕ) := by
        rw [sq_dist_gridEmbed]
        have hman' := hman
        unfold natManhattan at hman'
        have hs1 := sq_sub_le_one_of_natDist_le_one (x := a.1) (y := b.1) (by omega)
        have hs2 := sq_sub_le_one_of_natDist_le_one (x := a.2) (y := b.2) (by omega)
        have htot : ((((a.1 : ℕ) - (b.1 : ℕ) + ((b.1 : ℕ) - (a.1 : ℕ)) : ℕ) : ℝ) +
            (((a.2 : ℕ) - (b.2 : ℕ) + ((b.2 : ℕ) - (a.2 : ℕ)) : ℕ) : ℝ)) ≤ 1 := by
          exact_mod_cast hman'
        have hsum_le1 : ((((a.1 : ℕ) : ℝ) - ((b.1 : ℕ) : ℝ)) ^ (2 : ℕ) +
            (((a.2 : ℕ) : ℝ) - ((b.2 : ℕ) : ℝ)) ^ (2 : ℕ)) ≤ 1 := by linarith
        calc _ ≤ 1 * ε ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hsum_le1 (sq_nonneg ε)
          _ = ε ^ (2 : ℕ) := one_mul _
          _ ≤ r ^ (2 : ℕ) := pow_le_pow_left₀ hε.le hεr 2
      exact le_of_pow_le_pow_left₀ (by omega) hr hsq
    simp only [gridMoveWeight, hmem, ↓reduceIte]
    exact ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top _)
  have hind : ∀ d : ℕ, ∀ a b : GridPoint K, natManhattan a b = d →
      (gridMoveKernel K ε r).Reaches a b := by
    intro d
    induction d with
    | zero =>
      intro a b h0
      exact hstep1 a b (by omega)
    | succ d ih =>
      intro a b hd
      unfold natManhattan at hd
      by_cases h1_lt : (a.1 : ℕ) < (b.1 : ℕ)
      · let c : GridPoint K := (⟨(a.1 : ℕ) + 1, by have := b.1.2; omega⟩, a.2)
        exact (hstep1 a c (by unfold natManhattan; dsimp [c]; omega)).trans
          (ih c b (by unfold natManhattan; dsimp [c]; omega))
      · by_cases h1_gt : (b.1 : ℕ) < (a.1 : ℕ)
        · let c : GridPoint K := (⟨(a.1 : ℕ) - 1, by have := a.1.2; omega⟩, a.2)
          exact (hstep1 a c (by unfold natManhattan; dsimp [c]; omega)).trans
            (ih c b (by unfold natManhattan; dsimp [c]; omega))
        · by_cases h2_lt : (a.2 : ℕ) < (b.2 : ℕ)
          · let c : GridPoint K := (a.1, ⟨(a.2 : ℕ) + 1, by have := b.2.2; omega⟩)
            exact (hstep1 a c (by unfold natManhattan; dsimp [c]; omega)).trans
              (ih c b (by unfold natManhattan; dsimp [c]; omega))
          · have h2_gt : (b.2 : ℕ) < (a.2 : ℕ) := by omega
            let c : GridPoint K := (a.1, ⟨(a.2 : ℕ) - 1, by have := a.2.2; omega⟩)
            exact (hstep1 a c (by unfold natManhattan; dsimp [c]; omega)).trans
              (ih c b (by unfold natManhattan; dsimp [c]; omega))
  intro a b
  exact hind _ a b rfl

private lemma isAperiodic_gridMoveKernel (K : ℕ) (ε r : ℝ) :
    (gridMoveKernel K ε r).IsAperiodic := by
  rw [Kernel.isAperiodic_iff]
  intro x
  refine Nat.dvd_one.mp (Kernel.period_dvd_of_mem_returnLengths ?_)
  rw [Kernel.mem_returnLengths, pow_one, gridMoveKernel_apply_singleton]
  classical
  have hmem : x ∈ moveNeighbors ε r x := Finset.mem_insert_self x _
  simp only [Nat.one_pos, true_and, gridMoveWeight, hmem, ↓reduceIte]
  exact ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top _)

/-- Irreducibility of `walkersKernel V K ε r` when `0 < ε` and `ε ≤ r`. -/
theorem isIrreducible_walkersKernel {V : Type*} [Fintype V] {K : ℕ} {ε r : ℝ}
    (hε : 0 < ε) (hεr : ε ≤ r) :
    Kernel.IsIrreducible Measure.count (walkersKernel V K ε r) := by
  let _ := isIrreducible_gridMoveKernel (K := K) hε hεr
  have hap := isAperiodic_gridMoveKernel K ε r
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro P Q
  have hev : ∀ i : V, ∀ᶠ n in Filter.atTop,
      0 < ((gridMoveKernel K ε r) ^ n) (P i) {Q i} :=
    fun i ↦ hap.eventually_pos_pow_apply_singleton (P i) (Q i)
  have hall : ∀ᶠ n in Filter.atTop, ∀ i : V,
      0 < ((gridMoveKernel K ε r) ^ n) (P i) {Q i} :=
    Filter.eventually_all.mpr hev
  obtain ⟨N, hN⟩ := hall.exists
  rw [Kernel.reaches_def]
  refine ⟨N, ?_⟩
  rw [walkersKernel_pow_apply_singleton]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hN i).ne')

/-- Aperiodicity of `walkersKernel V K ε r` for all `K`, `ε`, and `r`. -/
theorem isAperiodic_walkersKernel (V : Type*) [Fintype V] (K : ℕ) (ε r : ℝ) :
    (walkersKernel V K ε r).IsAperiodic := by
  rw [Kernel.isAperiodic_iff]
  intro P
  refine Nat.dvd_one.mp (Kernel.period_dvd_of_mem_returnLengths ?_)
  rw [Kernel.mem_returnLengths, pow_one, walkersKernel_apply_singleton]
  refine ⟨Nat.one_pos, pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)⟩
  classical
  have hmem : P i ∈ moveNeighbors ε r (P i) := Finset.mem_insert_self (P i) _
  simp only [gridMoveWeight, hmem, ↓reduceIte]
  exact (ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top _)).ne'

/-- **Unique Stationarity of `walkersStationary V K ε r` (`0 < ε`, `ε ≤ r`)**: when `0 < ε` and
`ε ≤ r`, `walkersStationary V K ε r` is the unique invariant probability measure of
`walkersKernel V K ε r`. -/
theorem eq_walkersStationary_of_invariant {V : Type*} [Fintype V] {K : ℕ} {ε r : ℝ}
    (hε : 0 < ε) (hεr : ε ≤ r) {μ : Measure (V → GridPoint K)} [IsProbabilityMeasure μ]
    (hμ : (walkersKernel V K ε r).Invariant μ) :
    μ = walkersStationary V K ε r := by
  let _ := isIrreducible_walkersKernel (V := V) (K := K) hε hεr
  exact eq_of_invariant_of_isIrreducible_of_isAperiodic
    (isAperiodic_walkersKernel V K ε r) hμ (invariant_walkersKernel V K ε r)

/-- **Non-Uniqueness Witness Below Grid Spacing (`0 ≤ r < ε`, `1 ≤ K`)**: when `1 ≤ K`, `0 ≤ r < ε`,
and `V` is nonempty, `walkersKernel V K ε r = Kernel.id`, so the point mass at the origin
configuration is invariant under `walkersKernel V K ε r` yet distinct from
`walkersStationary V K ε r`. -/
theorem exists_ne_walkersStationary_invariant_of_lt {V : Type*} [Fintype V] [Nonempty V]
    {K : ℕ} (hK : 1 ≤ K) {ε r : ℝ} (hr : 0 ≤ r) (hrε : r < ε) :
    ∃ μ : Measure (V → GridPoint K), IsProbabilityMeasure μ ∧
      (walkersKernel V K ε r).Invariant μ ∧ μ ≠ walkersStationary V K ε r := by
  have hball_singleton : ∀ x : GridPoint K, moveBall ε r x = {x} := by
    intro x
    ext y
    rw [mem_moveBall_iff, Finset.mem_singleton]
    constructor
    · intro hdist
      by_contra hne
      have hε_pos : 0 < ε := lt_of_le_of_lt hr hrε
      have hsq : ε ^ (2 : ℕ) ≤ Dist.dist (gridEmbed ε x) (gridEmbed ε y) ^ (2 : ℕ) := by
        rw [sq_dist_gridEmbed]
        have hsum_ge1 : (1 : ℝ) ≤ ((((x.1 : ℕ) : ℝ) - ((y.1 : ℕ) : ℝ)) ^ (2 : ℕ) +
            (((x.2 : ℕ) : ℝ) - ((y.2 : ℕ) : ℝ)) ^ (2 : ℕ)) := by
          have hne_pair : (x.1 : ℕ) ≠ (y.1 : ℕ) ∨ (x.2 : ℕ) ≠ (y.2 : ℕ) := by
            by_contra hall
            push Not at hall
            exact hne (Prod.ext (Fin.ext hall.1.symm) (Fin.ext hall.2.symm))
          rcases hne_pair with h1 | h2
          · have hge1 : (1 : ℝ) ≤ |((x.1 : ℕ) : ℝ) - ((y.1 : ℕ) : ℝ)| := by
              rw [abs_nat_sub_eq_natAbs]
              exact_mod_cast (show 1 ≤ Int.natAbs (((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ)) by omega)
            have hsq1 : (1 : ℝ) ≤ (((x.1 : ℕ) : ℝ) - ((y.1 : ℕ) : ℝ)) ^ (2 : ℕ) := by
              rw [← sq_abs]; nlinarith
            linarith [sq_nonneg (((x.2 : ℕ) : ℝ) - ((y.2 : ℕ) : ℝ))]
          · have hge2 : (1 : ℝ) ≤ |((x.2 : ℕ) : ℝ) - ((y.2 : ℕ) : ℝ)| := by
              rw [abs_nat_sub_eq_natAbs]
              exact_mod_cast (show 1 ≤ Int.natAbs (((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ)) by omega)
            have hsq2 : (1 : ℝ) ≤ (((x.2 : ℕ) : ℝ) - ((y.2 : ℕ) : ℝ)) ^ (2 : ℕ) := by
              rw [← sq_abs]; nlinarith
            linarith [sq_nonneg (((x.1 : ℕ) : ℝ) - ((y.1 : ℕ) : ℝ))]
        calc ε ^ (2 : ℕ) = 1 * ε ^ (2 : ℕ) := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hsum_ge1 (sq_nonneg ε)
      have hdist_ge : ε ≤ Dist.dist (gridEmbed ε x) (gridEmbed ε y) :=
        le_of_pow_le_pow_left₀ (by omega) _root_.dist_nonneg hsq
      linarith
    · rintro rfl
      rw [_root_.dist_self]
      exact hr
  have hkid : walkersKernel V K ε r = Kernel.id := by
    refine Kernel.ext fun P ↦ Measure.ext_iff_singleton.mpr fun Q ↦ ?_
    rw [walkersKernel_apply_singleton, Kernel.id_apply]
    classical
    by_cases hQP : Q = P
    · subst hQP
      rw [Measure.dirac_apply_of_mem (Set.mem_singleton _)]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp [gridMoveWeight, moveNeighbors_eq_moveBall ε hr (Q i), hball_singleton (Q i)]
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hQP
      rw [Measure.dirac_apply' _ (measurableSet_singleton Q),
        Set.indicator_of_notMem (by simpa [eq_comm] using hQP)]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [gridMoveWeight, moveNeighbors_eq_moveBall ε hr (P i₀), hball_singleton (P i₀), hi₀]
  let P₀ : V → GridPoint K := fun _ ↦ (⟨0, Nat.succ_pos K⟩, ⟨0, Nat.succ_pos K⟩)
  let P₁ : V → GridPoint K := fun _ ↦ (⟨1, by omega⟩, ⟨0, Nat.succ_pos K⟩)
  refine ⟨Measure.dirac P₀, inferInstance, ?_, ?_⟩
  · rw [hkid]; simp [Kernel.Invariant]
  · intro heq
    have hP0_ne_P1 : P₁ ≠ P₀ := by
      obtain ⟨i₀⟩ := ‹Nonempty V›
      intro h
      have := congrArg (fun f : V → GridPoint K ↦ ((f i₀).1 : ℕ)) h
      simp [P₀, P₁] at this
    have h0 : Measure.dirac P₀ {P₁} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton P₁),
        Set.indicator_of_notMem (by simpa using hP0_ne_P1.symm)]
    have hpos : 0 < walkersStationary V K ε r {P₁} := by
      rw [walkersStationary_apply_singleton]
      refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
      rw [gridMoveStatWeight, moveNeighbors_eq_moveBall ε hr (P₁ i), hball_singleton (P₁ i)]
      simp only [Finset.card_singleton, Nat.cast_one]
      exact (ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top _)).ne'
    rw [← heq, h0] at hpos
    exact lt_irrefl 0 hpos

/-- Geometric snapshot graph `G_t = geometricGraph (fun i ↦ gridEmbed ε (P i)) R` of a multi-walker
configuration `P : V → GridPoint K`. -/
noncomputable def geometricSnapshot {V : Type*} {K : ℕ} (ε R : ℝ)
    (P : V → GridPoint K) : SimpleGraph V :=
  SimpleGraph.geometricGraph (fun i ↦ gridEmbed ε (P i)) R

/-- Definitional unfolding of `SimpleGraph.geometricSnapshot`. -/
theorem geometricSnapshot_def {V : Type*} {K : ℕ} (ε R : ℝ) (P : V → GridPoint K) :
    geometricSnapshot ε R P = SimpleGraph.geometricGraph (fun i ↦ gridEmbed ε (P i)) R := rfl

/-- Adjacency characterization for `SimpleGraph.geometricSnapshot`. -/
@[simp]
theorem geometricSnapshot_adj {V : Type*} {K : ℕ} (ε R : ℝ) (P : V → GridPoint K) (u v : V) :
    (geometricSnapshot ε R P).Adj u v ↔
      u ≠ v ∧ Dist.dist (gridEmbed ε (P u)) (gridEmbed ε (P v)) ≤ R := by
  rw [geometricSnapshot_def, geometricGraph_adj]

/-- Measurability of `geometricSnapshot ε R` on finite `V`. -/
theorem measurable_geometricSnapshot {V : Type*} [Finite V] {K : ℕ} (ε R : ℝ) :
    Measurable (geometricSnapshot (V := V) (K := K) ε R) :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

end WalkersMarkovChain

end SimpleGraph
