/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.MovingLeastSquares
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Box-Constrained Moving Least Squares and Affine-Reproduction Convex-Hull Geometry

Variational, Karush–Kuhn–Tucker (KKT), and convex-geometric foundations for box-constrained
moment-reproducing quadratic minimization, building directly on
`PaperLib.NumericalAnalysis.Approximation.MovingLeastSquares`:

1. **Box-constrained moment polytopes and clamped dual map**:
   `MovingLeastSquares.IsBoxMomentFeasible`,
   `MovingLeastSquares.boxMomentSet`, elementary properties of
   `MovingLeastSquares.backusGilbertEnergy`, the dual clamping map
   `MovingLeastSquares.clampedShape`, its interval projection bridge
   `MovingLeastSquares.clampedShape_eq_projIcc` (`Set.projIcc`), and `TauCeti`'s
   interior active-set identity
   `MovingLeastSquares.unconstrained_eq_of_clampedShape_mem_Ioo`.
2. **Topological and variational well-posedness**: convexity, closedness, compactness, and
   boundedness of `boxMomentSet`, continuity and midpoint strong convexity of
   `backusGilbertEnergy`, unique global solvability
   `MovingLeastSquares.existsUnique_isMinOn_boxMomentSet`, and
   `MovingLeastSquares.boxMomentMinimizer`.
3. **Clamped dual KKT optimality and unconstrained reduction**: variational inequality and
   Pythagorean lower bound `MovingLeastSquares.backusGilbertEnergy_clampedShape_add_sq_le`,
   global optimality `MovingLeastSquares.clampedShape_eq_boxMomentMinimizer`,
   unconstrained reduction `MovingLeastSquares.unconstrained_eq_boxMomentMinimizer` and
   `MovingLeastSquares.generatingVec_eq_boxMomentMinimizer`, and weight reproduction
   `MovingLeastSquares.boxMomentMinimizer_eq_weights_of_row_one`.
4. **Affine reproduction, convex-hull containment, and separation obstructions**: module-level
   `MovingLeastSquares.IsAffineReproducing`, exact affine-map reproduction, matrix
   bridge with `basisMatrix (centeredLinearBasis d x) nodes` and
   `targetVec (centeredLinearBasis d x) x`, convex-hull containment and negative-weight necessity,
   strict half-space and open-ball (`‖nodes i‖ < R = ‖x‖`) obstructions, and planar 3-node
   barycentric weights `MovingLeastSquares.barycentricWeights2D` with zero-extended
   lifts `MovingLeastSquares.liftBarycentricWeights2D`.
5. **Concrete planar witnesses**: `Fin 3` witnesses in `EuclideanSpace ℝ (Fin 2)` for active
   clamped KKT optimality and open-ball non-negativity infeasibility vs negative-bound recovery.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `MovingLeastSquares.IsBoxMomentFeasible`,
  `MovingLeastSquares.boxMomentSet`,
  `MovingLeastSquares.clampedShape`,
  `MovingLeastSquares.boxMomentMinimizer`,
  `MovingLeastSquares.IsAffineReproducing`,
  `MovingLeastSquares.orientationDet2D`,
  `MovingLeastSquares.barycentricWeights2D`,
  `MovingLeastSquares.liftBarycentricWeights2D`.

## Main results

- `MovingLeastSquares.clampedShape_eq_projIcc`,
  `MovingLeastSquares.unconstrained_eq_of_clampedShape_mem_Ioo`.
- `MovingLeastSquares.convex_boxMomentSet`,
  `MovingLeastSquares.isClosed_boxMomentSet`,
  `MovingLeastSquares.isCompact_boxMomentSet`,
  `MovingLeastSquares.isBounded_boxMomentSet`,
  `MovingLeastSquares.continuous_backusGilbertEnergy`,
  `MovingLeastSquares.backusGilbertEnergy_midpoint`,
  `MovingLeastSquares.existsUnique_isMinOn_boxMomentSet`,
  `MovingLeastSquares.backusGilbertEnergy_lt_of_mem_boxMomentSet_of_ne`,
  `MovingLeastSquares.boxMomentMinimizer_eq_iff`.
- `MovingLeastSquares.backusGilbertEnergy_clampedShape_add_sq_le`,
  `MovingLeastSquares.clampedShape_eq_boxMomentMinimizer`,
  `MovingLeastSquares.clampedShape_eq_of_mem_Icc`,
  `MovingLeastSquares.unconstrained_eq_boxMomentMinimizer`,
  `MovingLeastSquares.generatingVec_eq_boxMomentMinimizer`,
  `MovingLeastSquares.boxMomentMinimizer_eq_weights_of_row_one`.
- `MovingLeastSquares.isAffineReproducing_iff_sum_smul`,
  `MovingLeastSquares.sum_smul_affineMap_eq_of_isAffineReproducing`,
  `MovingLeastSquares.sum_mul_affineMap_eq_of_isAffineReproducing`,
  `MovingLeastSquares.mulVec_basisMatrix_centeredLinearBasis_eq_iff`,
  `MovingLeastSquares.mem_convexHull_of_isAffineReproducing`,
  `MovingLeastSquares.exists_lt_zero_of_isAffineReproducing_of_notMem_convexHull`,
  `MovingLeastSquares.not_exists_nonneg_isAffineReproducing_of_inner_pos`,
  `MovingLeastSquares.not_exists_nonneg_isAffineReproducing_of_norm_lt`,
  `MovingLeastSquares.nonempty_boxMomentSet_centeredLinearBasis_of_nonneg`,
  `MovingLeastSquares.nonempty_boxMomentSet_centeredLinearBasis_of_bounds`.
- `MovingLeastSquares.exists_clamped_kkt_witness_fin3`,
  `MovingLeastSquares.exists_open_ball_obstruction_witness_fin3`.

## References

* G. Backus and F. Gilbert, *The resolving power of gross Earth data*, Geophys. J. R. Astr. Soc.
  **16** (1968), 169–205.
* D. Levin, *The approximation power of moving least-squares*, Math. Comp. **67** (1998),
  no. 224, 1517–1531.
* H. Wendland, *Scattered Data Approximation*, Cambridge Univ. Press, 2004, Ch. 4.
-/

public section

open Set
open scoped Affine BigOperators InnerProductSpace Matrix

namespace MovingLeastSquares

/-! ### Box-Constrained Moment Polytope and Weighted Quadratic Energy -/

section BoxMomentPolytope

variable {ι κ : Type*} [Fintype ι]

/-- Feasibility of `ψ : ι → ℝ` for `A *ᵥ ψ = b` and coordinatewise box bounds `l i ≤ ψ i ≤ u i`. -/
@[expose] def IsBoxMomentFeasible (A : Matrix κ ι ℝ) (b : κ → ℝ) (l u ψ : ι → ℝ) : Prop :=
  A *ᵥ ψ = b ∧ ∀ i, l i ≤ ψ i ∧ ψ i ≤ u i

/-- Definitional expansion of `MovingLeastSquares.IsBoxMomentFeasible`. -/
theorem isBoxMomentFeasible_def (A : Matrix κ ι ℝ) (b : κ → ℝ) (l u ψ : ι → ℝ) :
    IsBoxMomentFeasible A b l u ψ = (A *ᵥ ψ = b ∧ ∀ i, l i ≤ ψ i ∧ ψ i ≤ u i) := rfl

@[simp, grind =]
theorem isBoxMomentFeasible_iff {A : Matrix κ ι ℝ} {b : κ → ℝ} {l u ψ : ι → ℝ} :
    IsBoxMomentFeasible A b l u ψ ↔ A *ᵥ ψ = b ∧ ∀ i, l i ≤ ψ i ∧ ψ i ≤ u i := Iff.rfl

/-- Linear moment equality extracted from `MovingLeastSquares.IsBoxMomentFeasible`. -/
theorem IsBoxMomentFeasible.mulVec_eq {A : Matrix κ ι ℝ} {b : κ → ℝ} {l u ψ : ι → ℝ}
    (h : IsBoxMomentFeasible A b l u ψ) : A *ᵥ ψ = b := h.1

/-- Coordinatewise interval membership extracted from `MovingLeastSquares.IsBoxMomentFeasible`. -/
theorem IsBoxMomentFeasible.mem_Icc {A : Matrix κ ι ℝ} {b : κ → ℝ} {l u ψ : ι → ℝ}
    (h : IsBoxMomentFeasible A b l u ψ) (i : ι) : ψ i ∈ Icc (l i) (u i) := h.2 i

/-- Polytope of weight vectors `ψ : ι → ℝ` satisfying `A *ᵥ ψ = b` and `l ≤ ψ ≤ u`. -/
@[expose] def boxMomentSet (A : Matrix κ ι ℝ) (b : κ → ℝ) (l u : ι → ℝ) : Set (ι → ℝ) :=
  {ψ | IsBoxMomentFeasible A b l u ψ}

/-- Definitional expansion of `MovingLeastSquares.boxMomentSet`. -/
theorem boxMomentSet_def (A : Matrix κ ι ℝ) (b : κ → ℝ) (l u : ι → ℝ) :
    boxMomentSet A b l u = {ψ | IsBoxMomentFeasible A b l u ψ} := rfl

@[simp, grind =]
theorem mem_boxMomentSet_iff {A : Matrix κ ι ℝ} {b : κ → ℝ} {l u ψ : ι → ℝ} :
    ψ ∈ boxMomentSet A b l u ↔ IsBoxMomentFeasible A b l u ψ := Iff.rfl

/-- Decomposition of `boxMomentSet` into `{ψ | A *ᵥ ψ = b}` intersected with the product box. -/
theorem boxMomentSet_eq_inter (A : Matrix κ ι ℝ) (b : κ → ℝ) (l u : ι → ℝ) :
    boxMomentSet A b l u = {ψ | A *ᵥ ψ = b} ∩ univ.pi (fun i ↦ Icc (l i) (u i)) := by
  ext ψ; simp [boxMomentSet_def, IsBoxMomentFeasible, Pi.le_def, forall_and]

/-- Nonemptiness of `boxMomentSet A b l u` implies coordinatewise compatibility `l i ≤ u i`. -/
theorem lower_le_upper_of_nonempty_boxMomentSet {A : Matrix κ ι ℝ} {b : κ → ℝ} {l u : ι → ℝ}
    (hne : (boxMomentSet A b l u).Nonempty) (i : ι) : l i ≤ u i := by
  rcases hne with ⟨ψ, hψ⟩; exact (hψ.2 i).1.trans (hψ.2 i).2

end BoxMomentPolytope

section EnergyProps

variable {ι : Type*} [Fintype ι]

@[simp, grind =]
theorem backusGilbertEnergy_neg (w ψ : ι → ℝ) :
    backusGilbertEnergy w (-ψ) = backusGilbertEnergy w ψ := by simp [backusGilbertEnergy_def]

/-- Homogeneous quadratic scaling of `MovingLeastSquares.backusGilbertEnergy`. -/
theorem backusGilbertEnergy_smul (w : ι → ℝ) (c : ℝ) (ψ : ι → ℝ) :
    backusGilbertEnergy w (c • ψ) = c ^ 2 * backusGilbertEnergy w ψ := by
  simp only [backusGilbertEnergy_def, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_assoc,
    ← Finset.mul_sum]; ring

/-- Nonnegativity of `MovingLeastSquares.backusGilbertEnergy` for nonnegative prior weights. -/
theorem backusGilbertEnergy_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ψ : ι → ℝ) :
    0 ≤ backusGilbertEnergy w ψ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hw i))

/-- Under strictly positive prior weights `w > 0`, `backusGilbertEnergy w ψ = 0 ↔ ψ = 0`. -/
theorem backusGilbertEnergy_eq_zero_iff {w ψ : ι → ℝ} (hw : ∀ i, 0 < w i) :
    backusGilbertEnergy w ψ = 0 ↔ ψ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ backusGilbertEnergy_zero w⟩
  rw [backusGilbertEnergy_def, mul_eq_zero] at h
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    fun i _ ↦ div_nonneg (sq_nonneg (ψ i)) (hw i).le).mp (h.resolve_left (by norm_num))
  ext i
  exact sq_eq_zero_iff.mp
    ((div_eq_zero_iff.mp (hterm i (Finset.mem_univ i))).resolve_right (hw i).ne')

end EnergyProps

section ClampedDual

variable {ι κ : Type*} [Fintype κ]

/-- Coordinatewise clamped dual shape vector `min (max (w i * (Aᵀ *ᵥ lam) i) (l i)) (u i)`. -/
@[expose] def clampedShape (w : ι → ℝ) (A : Matrix κ ι ℝ) (l u : ι → ℝ) (lam : κ → ℝ) (i : ι) :
    ℝ :=
  min (max (w i * (A.transpose *ᵥ lam) i) (l i)) (u i)

/-- Definitional expansion of `MovingLeastSquares.clampedShape`. -/
theorem clampedShape_def (w : ι → ℝ) (A : Matrix κ ι ℝ) (l u : ι → ℝ) (lam : κ → ℝ) :
    clampedShape w A l u lam =
      fun i ↦ min (max (w i * (A.transpose *ᵥ lam) i) (l i)) (u i) := rfl

@[simp, grind =]
theorem clampedShape_apply (w : ι → ℝ) (A : Matrix κ ι ℝ) (l u : ι → ℝ) (lam : κ → ℝ) (i : ι) :
    clampedShape w A l u lam i = min (max (w i * (A.transpose *ᵥ lam) i) (l i)) (u i) := rfl

/-- Identification of `clampedShape` with `Set.projIcc (l i) (u i)` whenever `l i ≤ u i`. -/
theorem clampedShape_eq_projIcc (w : ι → ℝ) (A : Matrix κ ι ℝ) (l u : ι → ℝ) (lam : κ → ℝ)
    {i : ι} (hl : l i ≤ u i) : clampedShape w A l u lam i =
      (Set.projIcc (l i) (u i) hl (w i * (A.transpose *ᵥ lam) i) : ℝ) := by
  rw [clampedShape_apply, Set.coe_projIcc]
  set t := w i * (A.transpose *ᵥ lam) i
  rcases le_total t (l i) with htl | hlt
  · rw [max_eq_right htl, min_eq_left hl, min_eq_right (htl.trans hl), max_eq_left htl]
  · rw [max_eq_left hlt]
    rcases le_total t (u i) with htu | hut
    · rw [min_eq_left htu, min_eq_right htu, max_eq_right hlt]
    · rw [min_eq_right hut, min_eq_left hut, max_eq_right hl]

/-- Closed-interval membership `clampedShape w A l u lam i ∈ Icc (l i) (u i)` when `l i ≤ u i`. -/
theorem clampedShape_mem_Icc (w : ι → ℝ) (A : Matrix κ ι ℝ) (l u : ι → ℝ) (lam : κ → ℝ)
    {i : ι} (hl : l i ≤ u i) : clampedShape w A l u lam i ∈ Icc (l i) (u i) := by
  rw [clampedShape_eq_projIcc w A l u lam hl]; exact (Set.projIcc (l i) (u i) hl _).2

/-- Inactive-bound KKT identity via `Set.eq_of_coe_projIcc_eq` on `(l i, u i)`. -/
theorem unconstrained_eq_of_clampedShape_mem_Ioo (w : ι → ℝ) (A : Matrix κ ι ℝ) (l u : ι → ℝ)
    (lam : κ → ℝ) {i : ι} (hs : clampedShape w A l u lam i ∈ Ioo (l i) (u i)) :
    w i * (A.transpose *ᵥ lam) i = clampedShape w A l u lam i :=
  Set.eq_of_coe_projIcc_eq (clampedShape_eq_projIcc w A l u lam (hs.1.trans hs.2).le).symm hs

end ClampedDual

/-! ### Topological and Variational Well-Posedness -/

section WellPosednessEnergy

variable {ι : Type*} [Fintype ι]

/-- Continuity of `MovingLeastSquares.backusGilbertEnergy` on `ι → ℝ`. -/
@[fun_prop]
theorem continuous_backusGilbertEnergy (w : ι → ℝ) : Continuous (backusGilbertEnergy w) := by
  rw [funext (backusGilbertEnergy_def w)]; fun_prop

/-- Exact midpoint strong-convexity identity for `MovingLeastSquares.backusGilbertEnergy`. -/
theorem backusGilbertEnergy_midpoint (w ψ φ : ι → ℝ) :
    backusGilbertEnergy w ((1 / 2 : ℝ) • (ψ + φ)) =
      (1 / 2 : ℝ) * (backusGilbertEnergy w ψ + backusGilbertEnergy w φ) -
        (1 / 8 : ℝ) * ∑ i, (ψ i - φ i) ^ 2 / w i := by
  simp only [backusGilbertEnergy_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [div_eq_mul_inv]; ring

/-- Strict midpoint convexity of `backusGilbertEnergy` whenever `w > 0` and `ψ ≠ φ`. -/
theorem backusGilbertEnergy_midpoint_lt_of_ne {w ψ φ : ι → ℝ} (hw : ∀ i, 0 < w i) (hne : ψ ≠ φ) :
    backusGilbertEnergy w ((1 / 2 : ℝ) • (ψ + φ)) <
      (1 / 2 : ℝ) * (backusGilbertEnergy w ψ + backusGilbertEnergy w φ) := by
  have ⟨i₀, hi₀⟩ : ∃ i₀ : ι, ψ i₀ ≠ φ i₀ := by by_contra! hall; exact hne (funext hall)
  have hsum_pos : 0 < ∑ i, (ψ i - φ i) ^ 2 / w i :=
    Finset.sum_pos' (fun i _ ↦ div_nonneg (sq_nonneg _) (hw i).le)
      ⟨i₀, Finset.mem_univ i₀, div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)) (hw i₀)⟩
  rw [backusGilbertEnergy_midpoint]; linarith

end WellPosednessEnergy

section WellPosednessSet

variable {ι κ : Type*} [Fintype ι]

private lemma continuous_mulVec_const (A : Matrix κ ι ℝ) :
    Continuous (fun ψ : ι → ℝ ↦ A *ᵥ ψ) :=
  continuous_pi fun k ↦ by dsimp only [Matrix.mulVec, dotProduct]; fun_prop

/-- The box-constrained moment feasible set `boxMomentSet A b l u` is convex. -/
theorem convex_boxMomentSet (A : Matrix κ ι ℝ) (b : κ → ℝ) (l u : ι → ℝ) :
    Convex ℝ (boxMomentSet A b l u) := by
  intro ψ₁ hψ₁ ψ₂ hψ₂ a₁ a₂ ha₁ ha₂ hab
  refine ⟨?_, fun i ↦ (convex_Icc (l i) (u i)) (hψ₁.2 i) (hψ₂.2 i) ha₁ ha₂ hab⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hψ₁.1, hψ₂.1, ← add_smul, hab,
    one_smul]

/-- The box-constrained moment feasible set `boxMomentSet A b l u` is closed in `ι → ℝ`. -/
theorem isClosed_boxMomentSet (A : Matrix κ ι ℝ) (b : κ → ℝ) (l u : ι → ℝ) :
    IsClosed (boxMomentSet A b l u) := by
  rw [boxMomentSet_eq_inter]
  exact (isClosed_singleton.preimage (continuous_mulVec_const A)).inter
    (isClosed_set_pi fun _ _ ↦ isClosed_Icc)

/-- The box-constrained moment feasible set `boxMomentSet A b l u` is compact in `ι → ℝ`. -/
theorem isCompact_boxMomentSet (A : Matrix κ ι ℝ) (b : κ → ℝ) (l u : ι → ℝ) :
    IsCompact (boxMomentSet A b l u) := by
  rw [boxMomentSet_eq_inter]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_left
    (isClosed_singleton.preimage (continuous_mulVec_const A))

/-- The box-constrained moment feasible set `boxMomentSet A b l u` is metrically bounded. -/
theorem isBounded_boxMomentSet (A : Matrix κ ι ℝ) (b : κ → ℝ) (l u : ι → ℝ) :
    Bornology.IsBounded (boxMomentSet A b l u) :=
  (isCompact_boxMomentSet A b l u).isBounded

/-- Any minimizer `ψ₀` of `backusGilbertEnergy w` (`w > 0`) on `boxMomentSet A b l u` has strictly
smaller energy than every distinct feasible vector `φ ∈ boxMomentSet A b l u`. -/
theorem backusGilbertEnergy_lt_of_mem_boxMomentSet_of_ne {w : ι → ℝ} {A : Matrix κ ι ℝ}
    {b : κ → ℝ} {l u ψ₀ φ : ι → ℝ} (hw : ∀ i, 0 < w i) (hψ₀ : ψ₀ ∈ boxMomentSet A b l u)
    (hmin : IsMinOn (backusGilbertEnergy w) (boxMomentSet A b l u) ψ₀)
    (hφ : φ ∈ boxMomentSet A b l u) (hne : φ ≠ ψ₀) :
    backusGilbertEnergy w ψ₀ < backusGilbertEnergy w φ := by
  have hmid : (1 / 2 : ℝ) • (ψ₀ + φ) ∈ boxMomentSet A b l u := by
    rw [smul_add]
    exact convex_boxMomentSet A b l u hψ₀ hφ (by positivity) (by positivity) (by norm_num)
  have hle : backusGilbertEnergy w ψ₀ ≤ backusGilbertEnergy w ((1 / 2 : ℝ) • (ψ₀ + φ)) :=
    hmin hmid
  linarith [backusGilbertEnergy_midpoint_lt_of_ne hw hne.symm]

/-- Existence and uniqueness of the global minimizer of `backusGilbertEnergy w` over a nonempty
box-constrained moment polytope `boxMomentSet A b l u` when `∀ i, 0 < w i`. -/
theorem existsUnique_isMinOn_boxMomentSet {w : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {l u : ι → ℝ} (hw : ∀ i, 0 < w i) (hne : (boxMomentSet A b l u).Nonempty) :
    ∃! ψ₀ : ι → ℝ, ψ₀ ∈ boxMomentSet A b l u ∧
      IsMinOn (backusGilbertEnergy w) (boxMomentSet A b l u) ψ₀ := by
  obtain ⟨ψ₀, hψ₀_mem, hψ₀_min⟩ := (isCompact_boxMomentSet A b l u).exists_isMinOn hne
    (continuous_backusGilbertEnergy w).continuousOn
  refine ⟨ψ₀, ⟨hψ₀_mem, hψ₀_min⟩, fun φ ⟨hφ_mem, hφ_min⟩ ↦ ?_⟩
  by_contra hne_φ
  have hge : backusGilbertEnergy w φ ≤ backusGilbertEnergy w ψ₀ := hφ_min hψ₀_mem
  linarith [backusGilbertEnergy_lt_of_mem_boxMomentSet_of_ne hw hψ₀_mem hψ₀_min hφ_mem hne_φ]

/-- Canonical global minimizer of `backusGilbertEnergy w` over `boxMomentSet A b l u` for
`w > 0`. -/
@[expose] noncomputable def boxMomentMinimizer (w : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (l u : ι → ℝ) (hw : ∀ i, 0 < w i) (hne : (boxMomentSet A b l u).Nonempty) : ι → ℝ :=
  (existsUnique_isMinOn_boxMomentSet hw hne).choose

/-- Definitional expansion of `MovingLeastSquares.boxMomentMinimizer`. -/
theorem boxMomentMinimizer_def (w : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (l u : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hne : (boxMomentSet A b l u).Nonempty) :
    boxMomentMinimizer w A b l u hw hne =
      (existsUnique_isMinOn_boxMomentSet hw hne).choose := rfl

/-- Feasibility of `MovingLeastSquares.boxMomentMinimizer` in `boxMomentSet A b l u`. -/
theorem boxMomentMinimizer_mem (w : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (l u : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hne : (boxMomentSet A b l u).Nonempty) :
    boxMomentMinimizer w A b l u hw hne ∈ boxMomentSet A b l u :=
  (existsUnique_isMinOn_boxMomentSet hw hne).choose_spec.1.1

/-- Global optimality of `MovingLeastSquares.boxMomentMinimizer` on `boxMomentSet A b l u`. -/
theorem isMinOn_boxMomentMinimizer (w : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (l u : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hne : (boxMomentSet A b l u).Nonempty) :
    IsMinOn (backusGilbertEnergy w) (boxMomentSet A b l u)
      (boxMomentMinimizer w A b l u hw hne) :=
  (existsUnique_isMinOn_boxMomentSet hw hne).choose_spec.1.2

/-- Characterization of `boxMomentMinimizer` by feasibility and global optimality. -/
@[simp]
theorem boxMomentMinimizer_eq_iff {w : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ} {l u : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hne : (boxMomentSet A b l u).Nonempty) (ψ : ι → ℝ) :
    boxMomentMinimizer w A b l u hw hne = ψ ↔
      ψ ∈ boxMomentSet A b l u ∧ IsMinOn (backusGilbertEnergy w) (boxMomentSet A b l u) ψ := by
  refine ⟨?_, fun hψ ↦ ((existsUnique_isMinOn_boxMomentSet hw hne).choose_spec.2 ψ hψ).symm⟩
  rintro rfl
  exact ⟨boxMomentMinimizer_mem w A b l u hw hne, isMinOn_boxMomentMinimizer w A b l u hw hne⟩

/-- Strict energy gap between `boxMomentMinimizer` and any distinct feasible competitor. -/
theorem backusGilbertEnergy_boxMomentMinimizer_lt_of_ne {w : ι → ℝ} {A : Matrix κ ι ℝ}
    {b : κ → ℝ} {l u φ : ι → ℝ} (hw : ∀ i, 0 < w i) (hne : (boxMomentSet A b l u).Nonempty)
    (hφ : φ ∈ boxMomentSet A b l u) (hφ_ne : φ ≠ boxMomentMinimizer w A b l u hw hne) :
    backusGilbertEnergy w (boxMomentMinimizer w A b l u hw hne) < backusGilbertEnergy w φ :=
  backusGilbertEnergy_lt_of_mem_boxMomentSet_of_ne hw
    (boxMomentMinimizer_mem w A b l u hw hne) (isMinOn_boxMomentMinimizer w A b l u hw hne) hφ hφ_ne

end WellPosednessSet

/-! ### Clamped Dual KKT Optimality and Unconstrained Reduction -/

section ClampedKKT

private lemma clamp_sub_mul_sub_nonneg {t a b y : ℝ} (hab : a ≤ b) (hay : a ≤ y) (hyb : y ≤ b) :
    0 ≤ (min (max t a) b - t) * (y - min (max t a) b) := by
  rcases le_total t a with hta | hat
  · rw [max_eq_right hta, min_eq_left hab]
    exact mul_nonneg (sub_nonneg.mpr hta) (sub_nonneg.mpr hay)
  · rw [max_eq_left hat]
    rcases le_total t b with htb | hbt
    · rw [min_eq_left htb, sub_self, zero_mul]
    · rw [min_eq_right hbt]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hbt) (sub_nonpos.mpr hyb)

/-- Unconstrained reduction of `clampedShape` when `w i * (Aᵀ *ᵥ lam) i ∈ [l i, u i]`. -/
theorem clampedShape_eq_of_mem_Icc {ι κ : Type*} [Fintype κ] {w : ι → ℝ} {A : Matrix κ ι ℝ}
    {l u : ι → ℝ} {lam : κ → ℝ}
    (hmem : ∀ i, l i ≤ w i * (A.transpose *ᵥ lam) i ∧ w i * (A.transpose *ᵥ lam) i ≤ u i) :
    clampedShape w A l u lam = fun i ↦ w i * (A.transpose *ᵥ lam) i := by
  ext i; rw [clampedShape_apply, max_eq_left (hmem i).1, min_eq_left (hmem i).2]

section FiniteMoments

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Primal feasibility of `clampedShape w A l u lam` when `l ≤ u` and `A *ᵥ ψ = b`. -/
theorem clampedShape_mem_boxMomentSet {w : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {l u : ι → ℝ} {lam : κ → ℝ} (hlu : ∀ i, l i ≤ u i)
    (heq : A *ᵥ clampedShape w A l u lam = b) :
    clampedShape w A l u lam ∈ boxMomentSet A b l u :=
  ⟨heq, fun i ↦ clampedShape_mem_Icc w A l u lam (hlu i)⟩

/-- First-order variational inequality for a primal-feasible clamped dual vector. -/
theorem sum_clampedShape_mul_sub_div_nonneg {w : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {l u : ι → ℝ} {lam : κ → ℝ} {φ : ι → ℝ} (hw : ∀ i, 0 < w i) (hlu : ∀ i, l i ≤ u i)
    (heq : A *ᵥ clampedShape w A l u lam = b) (hφ : φ ∈ boxMomentSet A b l u) :
    0 ≤ ∑ i, clampedShape w A l u lam i * (φ i - clampedShape w A l u lam i) / w i := by
  set ψ := clampedShape w A l u lam
  have horth : ∑ i, (A.transpose *ᵥ lam) i * (φ i - ψ i) = 0 := by
    change (A.transpose *ᵥ lam) ⬝ᵥ (φ - ψ) = 0
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub, hφ.1, heq,
      sub_self, dotProduct_zero]
  have hpt : ∀ i : ι,
      0 ≤ ψ i * (φ i - ψ i) / w i - (A.transpose *ᵥ lam) i * (φ i - ψ i) := fun i ↦ by
    have hdiv : 0 ≤ (ψ i - w i * (A.transpose *ᵥ lam) i) * (φ i - ψ i) / w i :=
      div_nonneg (clamp_sub_mul_sub_nonneg (hlu i) (hφ.2 i).1 (hφ.2 i).2) (hw i).le
    have hwi : w i ≠ 0 := (hw i).ne'
    have hrew : (ψ i - w i * (A.transpose *ᵥ lam) i) * (φ i - ψ i) / w i =
        ψ i * (φ i - ψ i) / w i - (A.transpose *ᵥ lam) i * (φ i - ψ i) := by field_simp [hwi]
    rwa [← hrew]
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hpt i
  rwa [Finset.sum_sub_distrib, horth, sub_zero] at hsum

/-- Exact Pythagorean quadratic lower bound for a primal-feasible `clampedShape w A l u lam`. -/
theorem backusGilbertEnergy_clampedShape_add_sq_le {w : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {l u : ι → ℝ} {lam : κ → ℝ} {φ : ι → ℝ} (hw : ∀ i, 0 < w i) (hlu : ∀ i, l i ≤ u i)
    (heq : A *ᵥ clampedShape w A l u lam = b) (hφ : φ ∈ boxMomentSet A b l u) :
    backusGilbertEnergy w (clampedShape w A l u lam) +
      (1 / 2 : ℝ) * ∑ i, (φ i - clampedShape w A l u lam i) ^ 2 / w i ≤
        backusGilbertEnergy w φ := by
  set ψ := clampedShape w A l u lam
  have hvi := sum_clampedShape_mul_sub_div_nonneg hw hlu heq hφ
  have hexpand : backusGilbertEnergy w φ = backusGilbertEnergy w ψ +
      ∑ i, ψ i * (φ i - ψ i) / w i + (1 / 2 : ℝ) * ∑ i, (φ i - ψ i) ^ 2 / w i := by
    simp only [backusGilbertEnergy_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [div_eq_mul_inv]; ring
  linarith

/-- Global optimality of a primal-feasible `clampedShape w A l u lam` on `boxMomentSet A b l u`. -/
theorem isMinOn_clampedShape {w : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ} {l u : ι → ℝ}
    {lam : κ → ℝ} (hw : ∀ i, 0 < w i) (hlu : ∀ i, l i ≤ u i)
    (heq : A *ᵥ clampedShape w A l u lam = b) :
    IsMinOn (backusGilbertEnergy w) (boxMomentSet A b l u) (clampedShape w A l u lam) := by
  intro φ hφ
  change backusGilbertEnergy w (clampedShape w A l u lam) ≤ backusGilbertEnergy w φ
  have hsq : 0 ≤ (1 / 2 : ℝ) * ∑ i, (φ i - clampedShape w A l u lam i) ^ 2 / w i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hw i).le)
  linarith [backusGilbertEnergy_clampedShape_add_sq_le hw hlu heq hφ]

/-- Identification of a primal-feasible `clampedShape w A l u lam` with `boxMomentMinimizer`. -/
theorem clampedShape_eq_boxMomentMinimizer {w : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {l u : ι → ℝ} {lam : κ → ℝ} (hw : ∀ i, 0 < w i) (hlu : ∀ i, l i ≤ u i)
    (heq : A *ᵥ clampedShape w A l u lam = b) :
    clampedShape w A l u lam =
      boxMomentMinimizer w A b l u hw
        ⟨clampedShape w A l u lam, clampedShape_mem_boxMomentSet hlu heq⟩ :=
  ((boxMomentMinimizer_eq_iff hw
    ⟨clampedShape w A l u lam, clampedShape_mem_boxMomentSet hlu heq⟩
    (clampedShape w A l u lam)).mpr
      ⟨clampedShape_mem_boxMomentSet hlu heq, isMinOn_clampedShape hw hlu heq⟩).symm

/-- Unconstrained KKT optimality reduction when `fun i ↦ w i * (Aᵀ *ᵥ lam) i` is box-feasible. -/
theorem unconstrained_eq_boxMomentMinimizer {w : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {l u : ι → ℝ} {lam : κ → ℝ} (hw : ∀ i, 0 < w i)
    (heq : A *ᵥ (fun i ↦ w i * (A.transpose *ᵥ lam) i) = b)
    (hmem : ∀ i, l i ≤ w i * (A.transpose *ᵥ lam) i ∧ w i * (A.transpose *ᵥ lam) i ≤ u i) :
    (fun i ↦ w i * (A.transpose *ᵥ lam) i) =
      boxMomentMinimizer w A b l u hw ⟨fun i ↦ w i * (A.transpose *ᵥ lam) i, heq, hmem⟩ := by
  have hlu : ∀ i, l i ≤ u i := fun i ↦ (hmem i).1.trans (hmem i).2
  have hclamp := clampedShape_eq_of_mem_Icc hmem
  exact hclamp.symm.trans (clampedShape_eq_boxMomentMinimizer hw hlu (hclamp.symm ▸ heq))

/-- Reduction of `boxMomentMinimizer` to the unconstrained Backus–Gilbert generating vector
`generatingVec p nodes w x` whenever `generatingVec p nodes w x` lies inside `[l, u]`. -/
theorem generatingVec_eq_boxMomentMinimizer [DecidableEq κ] {α : Type*}
    {p : κ → α → ℝ} {nodes : ι → α} {w : ι → ℝ} {x : α} {l u : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hG : IsUnit (gramMatrix p nodes w))
    (hmem : ∀ i, l i ≤ generatingVec p nodes w x i ∧ generatingVec p nodes w x i ≤ u i) :
    generatingVec p nodes w x =
      boxMomentMinimizer w (basisMatrix p nodes) (targetVec p x) l u hw
        ⟨generatingVec p nodes w x, basisMatrix_mulVec_generatingVec hG x, hmem⟩ :=
  unconstrained_eq_boxMomentMinimizer (lam := multipliers p nodes w x) hw
    (basisMatrix_mulVec_generatingVec hG x) hmem

end FiniteMoments

/-- Identity reproduction of feasible positive weights `w` when `A` has an all-ones row. -/
theorem boxMomentMinimizer_eq_weights_of_row_one {ι κ : Type*} [Fintype ι] [Finite κ]
    {w : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ} {l u : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hfeas : w ∈ boxMomentSet A b l u) {k₀ : κ} (hrow : ∀ i, A k₀ i = 1) :
    boxMomentMinimizer w A b l u hw ⟨w, hfeas⟩ = w := by
  classical
  cases nonempty_fintype κ
  let lam : κ → ℝ := Pi.single k₀ 1
  have hAt : ∀ i, w i * (A.transpose *ᵥ lam) i = w i := fun i ↦ by
    simp [lam, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, hrow i]
  have hfun : (fun i ↦ w i * (A.transpose *ᵥ lam) i) = w := funext hAt
  have hopt := unconstrained_eq_boxMomentMinimizer (lam := lam) hw (hfun.symm ▸ hfeas.1)
    (fun i ↦ by simpa [hAt i] using hfeas.2 i)
  exact (hfun.symm.trans hopt).symm

end ClampedKKT

/-! ### Affine Reproduction, Convex-Hull Containment, and Half-Space / Open-Ball Obstructions -/

section AffineModule

variable {ι E F : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Discrete zeroth- and first-order moment reproduction of `x : E` from `nodes : ι → E`. -/
@[expose] def IsAffineReproducing (nodes : ι → E) (x : E) (ψ : ι → ℝ) : Prop :=
  (∑ i, ψ i = 1) ∧ (∑ i, ψ i • (nodes i - x) = 0)

/-- Definitional expansion of `MovingLeastSquares.IsAffineReproducing`. -/
theorem isAffineReproducing_def (nodes : ι → E) (x : E) (ψ : ι → ℝ) :
    IsAffineReproducing nodes x ψ = ((∑ i, ψ i = 1) ∧ (∑ i, ψ i • (nodes i - x) = 0)) := rfl

@[simp, grind =]
theorem isAffineReproducing_iff {nodes : ι → E} {x : E} {ψ : ι → ℝ} :
    IsAffineReproducing nodes x ψ ↔ (∑ i, ψ i = 1) ∧ (∑ i, ψ i • (nodes i - x) = 0) := Iff.rfl

/-- Zeroth-moment partition-of-unity sum extracted from `IsAffineReproducing`. -/
theorem IsAffineReproducing.sum_eq_one {nodes : ι → E} {x : E} {ψ : ι → ℝ}
    (h : IsAffineReproducing nodes x ψ) : ∑ i, ψ i = 1 := h.1

/-- Centered first-moment vanishing extracted from `IsAffineReproducing`. -/
theorem IsAffineReproducing.sum_smul_sub_eq_zero {nodes : ι → E} {x : E} {ψ : ι → ℝ}
    (h : IsAffineReproducing nodes x ψ) : ∑ i, ψ i • (nodes i - x) = 0 := h.2

/-- Equivalence between centered first-moment vanishing and `∑ i, ψ i • nodes i = x`. -/
theorem isAffineReproducing_iff_sum_smul {nodes : ι → E} {x : E} {ψ : ι → ℝ} :
    IsAffineReproducing nodes x ψ ↔ (∑ i, ψ i = 1) ∧ (∑ i, ψ i • nodes i = x) := by
  rw [isAffineReproducing_iff]
  refine and_congr_right fun hsum ↦ ?_
  have hexp : ∑ i, ψ i • (nodes i - x) = (∑ i, ψ i • nodes i) - x := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
  rw [hexp, sub_eq_zero]

/-- Barycentric node sum `∑ i, ψ i • nodes i = x` extracted from `IsAffineReproducing`. -/
theorem IsAffineReproducing.sum_smul_eq {nodes : ι → E} {x : E} {ψ : ι → ℝ}
    (h : IsAffineReproducing nodes x ψ) : ∑ i, ψ i • nodes i = x :=
  (isAffineReproducing_iff_sum_smul.mp h).2

/-- Exact reproduction of any vector-valued real affine map `L : E →ᵃ[ℝ] F`. -/
theorem sum_smul_affineMap_eq_of_isAffineReproducing {nodes : ι → E} {x : E} {ψ : ι → ℝ}
    (hψ : IsAffineReproducing nodes x ψ) (L : E →ᵃ[ℝ] F) :
    ∑ i, ψ i • L (nodes i) = L x := by
  have hlin : ∀ i : ι, L (nodes i) = L.linear (nodes i - x) + L x := fun i ↦ by
    have h := L.map_vadd x (nodes i - x); rwa [vadd_eq_add, vadd_eq_add, sub_add_cancel] at h
  calc
    ∑ i, ψ i • L (nodes i)
        = ∑ i, (L.linear (ψ i • (nodes i - x)) + ψ i • L x) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hlin i, smul_add, L.linear.map_smul]
    _ = L.linear (∑ i, ψ i • (nodes i - x)) + (∑ i, ψ i) • L x := by
      rw [Finset.sum_add_distrib, ← map_sum, ← Finset.sum_smul]
    _ = L x := by rw [hψ.2, map_zero, zero_add, hψ.1, one_smul]

/-- Exact reproduction of any scalar real affine functional `L : E →ᵃ[ℝ] ℝ`. -/
theorem sum_mul_affineMap_eq_of_isAffineReproducing {nodes : ι → E} {x : E} {ψ : ι → ℝ}
    (hψ : IsAffineReproducing nodes x ψ) (L : E →ᵃ[ℝ] ℝ) :
    ∑ i, ψ i * L (nodes i) = L x := by
  simpa only [smul_eq_mul] using sum_smul_affineMap_eq_of_isAffineReproducing hψ L

/-- Convex-hull containment: if `ψ ≥ 0` and `IsAffineReproducing nodes x ψ`, then
`x ∈ convexHull ℝ (Set.range nodes)`. -/
theorem mem_convexHull_of_isAffineReproducing {nodes : ι → E} {x : E} {ψ : ι → ℝ}
    (hψ : IsAffineReproducing nodes x ψ) (hnonneg : ∀ i, 0 ≤ ψ i) :
    x ∈ convexHull ℝ (Set.range nodes) := by
  rw [← hψ.sum_smul_eq]
  exact (convex_convexHull ℝ (Set.range nodes)).sum_mem (fun i _ ↦ hnonneg i) hψ.1
    fun i _ ↦ subset_convexHull ℝ (Set.range nodes) ⟨i, rfl⟩

/-- Upper-bound sum necessity `1 ≤ ∑ i, u i` when `IsAffineReproducing nodes x ψ` and `ψ ≤ u`. -/
theorem one_le_sum_of_isAffineReproducing_of_le {nodes : ι → E} {x : E} {ψ u : ι → ℝ}
    (hψ : IsAffineReproducing nodes x ψ) (hu : ∀ i, ψ i ≤ u i) : 1 ≤ ∑ i, u i := by
  rw [← hψ.1]; exact Finset.sum_le_sum fun i _ ↦ hu i

/-- Negative-weight necessity: when `x ∉ convexHull ℝ (Set.range nodes)`, any affine-reproducing
`ψ` has at least one strictly negative entry. -/
theorem exists_lt_zero_of_isAffineReproducing_of_notMem_convexHull {nodes : ι → E} {x : E}
    {ψ : ι → ℝ} (hψ : IsAffineReproducing nodes x ψ)
    (hx : x ∉ convexHull ℝ (Set.range nodes)) : ∃ i, ψ i < 0 := by
  by_contra! hnonneg; exact hx (mem_convexHull_of_isAffineReproducing hψ hnonneg)

end AffineModule

section InnerSeparation

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strict half-space separation obstruction (positive normal): if `0 < ⟪nodes i - x, ν⟫_ℝ` for all
`i`, no nonnegative `ψ ≥ 0` satisfies `IsAffineReproducing nodes x ψ`. -/
theorem not_exists_nonneg_isAffineReproducing_of_inner_pos {nodes : ι → E} {x : E}
    (hsep : ∃ ν : E, ∀ i, 0 < ⟪nodes i - x, ν⟫_ℝ) :
    ¬ ∃ ψ : ι → ℝ, (∀ i, 0 ≤ ψ i) ∧ IsAffineReproducing nodes x ψ := by
  rcases hsep with ⟨ν, hν⟩
  rintro ⟨ψ, hψ_nonneg, hsum1, hmom⟩
  have ⟨i₀, hi₀⟩ : ∃ i₀ : ι, 0 < ψ i₀ := by
    by_contra! hall; linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hall i]
  have hpos : 0 < ∑ i, ψ i * ⟪nodes i - x, ν⟫_ℝ :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (hψ_nonneg i) (hν i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hν i₀)⟩
  have hzero : ∑ i, ψ i * ⟪nodes i - x, ν⟫_ℝ = 0 := by
    calc
      ∑ i, ψ i * ⟪nodes i - x, ν⟫_ℝ = ∑ i, ⟪ψ i • (nodes i - x), ν⟫_ℝ :=
        Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
      _ = ⟪∑ i, ψ i • (nodes i - x), ν⟫_ℝ := (sum_inner _ _ _).symm
      _ = 0 := by rw [hmom, inner_zero_left]
  linarith

/-- Strict half-space separation obstruction (negative normal): if `⟪nodes i - x, ν⟫_ℝ < 0` for all
`i`, no nonnegative `ψ ≥ 0` satisfies `IsAffineReproducing nodes x ψ`. -/
theorem not_exists_nonneg_isAffineReproducing_of_inner_neg {nodes : ι → E} {x : E}
    (hsep : ∃ ν : E, ∀ i, ⟪nodes i - x, ν⟫_ℝ < 0) :
    ¬ ∃ ψ : ι → ℝ, (∀ i, 0 ≤ ψ i) ∧ IsAffineReproducing nodes x ψ := by
  rcases hsep with ⟨ν, hν⟩
  refine not_exists_nonneg_isAffineReproducing_of_inner_pos ⟨-ν, fun i ↦ ?_⟩
  rw [inner_neg_right, Left.neg_pos_iff]; exact hν i

/-- Exact polarization identity `2 * ⟪y - x, x⟫_ℝ = ‖y‖^2 - ‖x‖^2 - ‖y - x‖^2`. -/
theorem two_mul_inner_sub_right (x y : E) :
    2 * ⟪y - x, x⟫_ℝ = ‖y‖ ^ 2 - ‖x‖ ^ 2 - ‖y - x‖ ^ 2 := by
  have h := norm_add_sq_real (y - x) x; rw [sub_add_cancel] at h; linarith

/-- Every point `y` with `‖y‖ < R = ‖x‖` satisfies `⟪y - x, x⟫_ℝ < 0`. -/
theorem inner_sub_lt_zero_of_norm_lt {x y : E} {R : ℝ} (hx : ‖x‖ = R) (hy : ‖y‖ < R) :
    ⟪y - x, x⟫_ℝ < 0 := by
  have hlt : ‖y‖ < ‖x‖ := hx.symm ▸ hy
  have hsq : ‖y‖ ^ 2 < ‖x‖ ^ 2 :=
    sq_lt_sq.mpr ((abs_of_nonneg (norm_nonneg y)).symm ▸
      (abs_of_nonneg (norm_nonneg x)).symm ▸ hlt)
  linarith [sq_nonneg ‖y - x‖, two_mul_inner_sub_right x y]

/-- Open-ball one-sided obstruction: if `‖x‖ = R` and `∀ i, ‖nodes i‖ < R`, no nonnegative `ψ ≥ 0`
satisfies `IsAffineReproducing nodes x ψ`. -/
theorem not_exists_nonneg_isAffineReproducing_of_norm_lt {nodes : ι → E} {x : E} {R : ℝ}
    (hx : ‖x‖ = R) (hnodes : ∀ i, ‖nodes i‖ < R) :
    ¬ ∃ ψ : ι → ℝ, (∀ i, 0 ≤ ψ i) ∧ IsAffineReproducing nodes x ψ :=
  not_exists_nonneg_isAffineReproducing_of_inner_neg
    ⟨x, fun i ↦ inner_sub_lt_zero_of_norm_lt hx (hnodes i)⟩

end InnerSeparation

section EuclideanCenteredMatrix

/-- Equivalence between `basisMatrix (centeredLinearBasis d x) nodes *ᵥ ψ = Pi.single 0 1`
and `IsAffineReproducing nodes x ψ`. -/
@[simp, grind =]
theorem mulVec_basisMatrix_centeredLinearBasis_eq_pi_single_iff {ι : Type*} [Fintype ι]
    {d : ℕ} {nodes : ι → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)} {ψ : ι → ℝ} :
    basisMatrix (centeredLinearBasis d x) nodes *ᵥ ψ = Pi.single 0 1 ↔
      IsAffineReproducing nodes x ψ := by
  rw [funext_iff, Fin.forall_fin_succ, isAffineReproducing_iff]
  refine and_congr (by simp [Matrix.mulVec, dotProduct]) ?_
  rw [PiLp.ext_iff]; exact forall_congr' fun α ↦ by simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Equivalence between `basisMatrix (centeredLinearBasis d x) nodes *ᵥ ψ =
targetVec (centeredLinearBasis d x) x` and `IsAffineReproducing nodes x ψ`. -/
theorem mulVec_basisMatrix_centeredLinearBasis_eq_iff {ι : Type*} [Fintype ι]
    {d : ℕ} {nodes : ι → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)} {ψ : ι → ℝ} :
    basisMatrix (centeredLinearBasis d x) nodes *ᵥ ψ =
        targetVec (centeredLinearBasis d x) x ↔
      IsAffineReproducing nodes x ψ := by
  rw [targetVec_centeredLinearBasis, mulVec_basisMatrix_centeredLinearBasis_eq_pi_single_iff]

/-- Box-moment feasibility for `centeredLinearBasis d x` as `IsAffineReproducing` plus bounds. -/
theorem isBoxMomentFeasible_centeredLinearBasis_iff {ι : Type*} [Fintype ι] {d : ℕ}
    {nodes : ι → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)} {l u ψ : ι → ℝ} :
    IsBoxMomentFeasible (basisMatrix (centeredLinearBasis d x) nodes)
        (targetVec (centeredLinearBasis d x) x) l u ψ ↔
      IsAffineReproducing nodes x ψ ∧ ∀ i, l i ≤ ψ i ∧ ψ i ≤ u i := by
  rw [isBoxMomentFeasible_iff, mulVec_basisMatrix_centeredLinearBasis_eq_iff]

end EuclideanCenteredMatrix

section PlanarBarycentric
section BarycentricDefs
variable (p₀ p₁ p₂ x : EuclideanSpace ℝ (Fin 2))

/-- Twice the signed area (orientation determinant) of planar triangle `(p₀, p₁, p₂)`. -/
@[expose] def orientationDet2D : ℝ :=
  (p₁ 1 - p₂ 1) * (p₀ 0 - p₂ 0) + (p₂ 0 - p₁ 0) * (p₀ 1 - p₂ 1)

/-- Definitional expansion of `MovingLeastSquares.orientationDet2D`. -/
theorem orientationDet2D_def : orientationDet2D p₀ p₁ p₂ =
    (p₁ 1 - p₂ 1) * (p₀ 0 - p₂ 0) + (p₂ 0 - p₁ 0) * (p₀ 1 - p₂ 1) := rfl

/-- Explicit Cramer barycentric coordinates of `x` with respect to planar nodes `p₀, p₁, p₂`. -/
@[expose] noncomputable def barycentricWeights2D : Fin 3 → ℝ :=
  ![orientationDet2D x p₁ p₂ / orientationDet2D p₀ p₁ p₂,
    orientationDet2D p₀ x p₂ / orientationDet2D p₀ p₁ p₂,
    orientationDet2D p₀ p₁ x / orientationDet2D p₀ p₁ p₂]

/-- Definitional expansion of `MovingLeastSquares.barycentricWeights2D`. -/
theorem barycentricWeights2D_def : barycentricWeights2D p₀ p₁ p₂ x =
    ![orientationDet2D x p₁ p₂ / orientationDet2D p₀ p₁ p₂,
      orientationDet2D p₀ x p₂ / orientationDet2D p₀ p₁ p₂,
      orientationDet2D p₀ p₁ x / orientationDet2D p₀ p₁ p₂] := rfl

@[simp, grind =] theorem barycentricWeights2D_zero :
    barycentricWeights2D p₀ p₁ p₂ x 0 = orientationDet2D x p₁ p₂ / orientationDet2D p₀ p₁ p₂ := rfl

@[simp, grind =] theorem barycentricWeights2D_one :
    barycentricWeights2D p₀ p₁ p₂ x 1 = orientationDet2D p₀ x p₂ / orientationDet2D p₀ p₁ p₂ := rfl

@[simp, grind =] theorem barycentricWeights2D_two :
    barycentricWeights2D p₀ p₁ p₂ x 2 = orientationDet2D p₀ p₁ x / orientationDet2D p₀ p₁ p₂ := rfl

end BarycentricDefs

/-- Non-collinear planar nodes (`orientationDet2D p₀ p₁ p₂ ≠ 0`) yield affine reproduction at `x`
via `barycentricWeights2D p₀ p₁ p₂ x`. -/
theorem isAffineReproducing_barycentricWeights2D {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : orientationDet2D p₀ p₁ p₂ ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    IsAffineReproducing ![p₀, p₁, p₂] x (barycentricWeights2D p₀ p₁ p₂ x) := by
  rw [isAffineReproducing_iff_sum_smul]
  have hsum_num : orientationDet2D x p₁ p₂ + orientationDet2D p₀ x p₂ + orientationDet2D p₀ p₁ x =
      orientationDet2D p₀ p₁ p₂ := by simp only [orientationDet2D_def]; ring
  have hnum (α : Fin 2) : orientationDet2D x p₁ p₂ * p₀ α + orientationDet2D p₀ x p₂ * p₁ α +
      orientationDet2D p₀ p₁ x * p₂ α = orientationDet2D p₀ p₁ p₂ * x α := by
    fin_cases α <;> simp only [Fin.zero_eta, Fin.mk_one, orientationDet2D_def] <;> ring
  refine ⟨?_, ?_⟩
  · rw [Fin.sum_univ_three]
    simp only [barycentricWeights2D_zero, barycentricWeights2D_one, barycentricWeights2D_two,
      ← add_div, hsum_num, div_self hdet]
  · ext α; rw [Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      barycentricWeights2D_zero, barycentricWeights2D_one, barycentricWeights2D_two]
    have hα := hnum α; field_simp [hdet]; linarith

/-- Uniqueness of planar 3-node barycentric weights under `orientationDet2D p₀ p₁ p₂ ≠ 0`. -/
theorem eq_barycentricWeights2D_of_isAffineReproducing {p₀ p₁ p₂ x : EuclideanSpace ℝ (Fin 2)}
    {ψ : Fin 3 → ℝ} (hdet : orientationDet2D p₀ p₁ p₂ ≠ 0)
    (hψ : IsAffineReproducing ![p₀, p₁, p₂] x ψ) :
    ψ = barycentricWeights2D p₀ p₁ p₂ x := by
  obtain ⟨hsum, hpt⟩ := isAffineReproducing_iff_sum_smul.mp hψ
  rw [Fin.sum_univ_three] at hsum hpt
  have hx0 : ψ 0 * p₀ 0 + ψ 1 * p₁ 0 + ψ 2 * p₂ 0 = x 0 := by
    simpa [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using congrArg (fun v ↦ v 0) hpt
  have hx1 : ψ 0 * p₀ 1 + ψ 1 * p₁ 1 + ψ 2 * p₂ 1 = x 1 := by
    simpa [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using congrArg (fun v ↦ v 1) hpt
  ext r; fin_cases r
  · simp only [Fin.zero_eta, barycentricWeights2D_zero]
    rw [eq_div_iff hdet, orientationDet2D_def, orientationDet2D_def]
    linear_combination (p₁ 1 - p₂ 1) * hx0 + (p₂ 0 - p₁ 0) * hx1 +
      (p₁ 0 * p₂ 1 - p₂ 0 * p₁ 1) * hsum
  · simp only [Fin.mk_one, barycentricWeights2D_one]
    rw [eq_div_iff hdet, orientationDet2D_def, orientationDet2D_def]
    linear_combination (p₂ 1 - p₀ 1) * hx0 + (p₀ 0 - p₂ 0) * hx1 +
      (p₂ 0 * p₀ 1 - p₀ 0 * p₂ 1) * hsum
  · simp only [Fin.reduceFinMk, barycentricWeights2D_two]
    rw [eq_div_iff hdet, orientationDet2D_def, orientationDet2D_def]
    linear_combination (p₀ 1 - p₁ 1) * hx0 + (p₁ 0 - p₀ 0) * hx1 +
      (p₀ 0 * p₁ 1 - p₁ 0 * p₀ 1) * hsum

/-- Nonemptiness of `boxMomentSet` on a non-collinear `Fin 3` planar stencil when `[α, β]` contains
the three barycentric weights. -/
theorem nonempty_boxMomentSet_centeredLinearBasis_fin3
    (nodes : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) {α β : ℝ}
    (hdet : orientationDet2D (nodes 0) (nodes 1) (nodes 2) ≠ 0)
    (hbounds : ∀ r : Fin 3, α ≤ barycentricWeights2D (nodes 0) (nodes 1) (nodes 2) x r ∧
      barycentricWeights2D (nodes 0) (nodes 1) (nodes 2) x r ≤ β) :
    (boxMomentSet (basisMatrix (centeredLinearBasis 2 x) nodes)
      (targetVec (centeredLinearBasis 2 x) x) (fun _ ↦ α) (fun _ ↦ β)).Nonempty := by
  refine ⟨barycentricWeights2D (nodes 0) (nodes 1) (nodes 2) x, ?_⟩
  rw [mem_boxMomentSet_iff, isBoxMomentFeasible_centeredLinearBasis_iff]
  have hnodes : ![nodes 0, nodes 1, nodes 2] = nodes := by ext r; fin_cases r <;> rfl
  exact ⟨hnodes ▸ isAffineReproducing_barycentricWeights2D hdet x, hbounds⟩

/-- Zero-extension lift of 3-node planar barycentric weights along `σ : Fin 3 → ι`. -/
@[expose] noncomputable def liftBarycentricWeights2D {ι : Type*} [DecidableEq ι]
    (nodes : ι → EuclideanSpace ℝ (Fin 2)) (σ : Fin 3 → ι)
    (x : EuclideanSpace ℝ (Fin 2)) (i : ι) : ℝ :=
  ∑ r : Fin 3,
    if σ r = i then barycentricWeights2D (nodes (σ 0)) (nodes (σ 1)) (nodes (σ 2)) x r else 0

/-- Definitional expansion of `MovingLeastSquares.liftBarycentricWeights2D`. -/
theorem liftBarycentricWeights2D_def {ι : Type*} [DecidableEq ι]
    (nodes : ι → EuclideanSpace ℝ (Fin 2)) (σ : Fin 3 → ι)
    (x : EuclideanSpace ℝ (Fin 2)) (i : ι) :
    liftBarycentricWeights2D nodes σ x i = ∑ r : Fin 3,
      if σ r = i then barycentricWeights2D (nodes (σ 0)) (nodes (σ 1)) (nodes (σ 2)) x r
      else 0 := rfl

/-- Evaluation of `liftBarycentricWeights2D` on `σ r` for injective `σ`. -/
theorem liftBarycentricWeights2D_apply_map {ι : Type*} [DecidableEq ι]
    (nodes : ι → EuclideanSpace ℝ (Fin 2)) {σ : Fin 3 → ι} (hσ : Function.Injective σ)
    (x : EuclideanSpace ℝ (Fin 2)) (r : Fin 3) :
    liftBarycentricWeights2D nodes σ x (σ r) =
      barycentricWeights2D (nodes (σ 0)) (nodes (σ 1)) (nodes (σ 2)) x r := by
  rw [liftBarycentricWeights2D_def, Finset.sum_eq_single r]
  · simp
  · exact fun r' _ hr' ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hr' (hσ heq))
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ r))

@[simp, grind =] theorem liftBarycentricWeights2D_of_forall_ne {ι : Type*} [DecidableEq ι]
    (nodes : ι → EuclideanSpace ℝ (Fin 2)) (σ : Fin 3 → ι)
    (x : EuclideanSpace ℝ (Fin 2)) {i : ι} (hi : ∀ r, σ r ≠ i) :
    liftBarycentricWeights2D nodes σ x i = 0 := by
  rw [liftBarycentricWeights2D_def]
  exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hi r heq)

/-- Affine reproduction of `liftBarycentricWeights2D` on any non-collinear 3-node sub-stencil. -/
theorem isAffineReproducing_liftBarycentricWeights2D {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nodes : ι → EuclideanSpace ℝ (Fin 2)) (σ : Fin 3 → ι) (x : EuclideanSpace ℝ (Fin 2))
    (hdet : orientationDet2D (nodes (σ 0)) (nodes (σ 1)) (nodes (σ 2)) ≠ 0) :
    IsAffineReproducing nodes x (liftBarycentricWeights2D nodes σ x) := by
  have hbar := isAffineReproducing_barycentricWeights2D hdet x
  have hsub : ![nodes (σ 0), nodes (σ 1), nodes (σ 2)] = nodes ∘ σ := by
    ext r; fin_cases r <;> rfl
  rw [hsub] at hbar
  obtain ⟨hsum, hmom⟩ := hbar
  refine ⟨?_, ?_⟩
  · simp only [liftBarycentricWeights2D_def]; rw [Finset.sum_comm]; simpa using hsum
  · simp only [liftBarycentricWeights2D_def, Finset.sum_smul]; rw [Finset.sum_comm]
    have hinner : ∀ r : Fin 3, (∑ i : ι, (if σ r = i then
        barycentricWeights2D (nodes (σ 0)) (nodes (σ 1)) (nodes (σ 2)) x r else 0) •
          (nodes i - x)) = barycentricWeights2D (nodes (σ 0)) (nodes (σ 1)) (nodes (σ 2)) x r •
            (nodes (σ r) - x) := fun r ↦ by simp [ite_smul]
    simpa [hinner] using hmom

/-- Uniform-box feasibility for arbitrary `x` (including outside `convexHull`) via a non-collinear
3-node sub-stencil when `α ≤ 0` and `[α, β]` contains the three barycentric weights. -/
theorem nonempty_boxMomentSet_centeredLinearBasis_of_bounds {ι : Type*} [Fintype ι]
    (nodes : ι → EuclideanSpace ℝ (Fin 2)) {σ : Fin 3 → ι} (hσ : Function.Injective σ)
    (x : EuclideanSpace ℝ (Fin 2)) {α β : ℝ}
    (hdet : orientationDet2D (nodes (σ 0)) (nodes (σ 1)) (nodes (σ 2)) ≠ 0) (hα0 : α ≤ 0)
    (hbounds : ∀ r : Fin 3,
      α ≤ barycentricWeights2D (nodes (σ 0)) (nodes (σ 1)) (nodes (σ 2)) x r ∧
        barycentricWeights2D (nodes (σ 0)) (nodes (σ 1)) (nodes (σ 2)) x r ≤ β) :
    (boxMomentSet (basisMatrix (centeredLinearBasis 2 x) nodes)
      (targetVec (centeredLinearBasis 2 x) x) (fun _ ↦ α) (fun _ ↦ β)).Nonempty := by
  classical
  have hsum1 := (isAffineReproducing_barycentricWeights2D hdet x).1
  rw [Fin.sum_univ_three] at hsum1
  have hβ0 : 0 ≤ β := by linarith [(hbounds 0).2, (hbounds 1).2, (hbounds 2).2]
  refine ⟨liftBarycentricWeights2D nodes σ x, ?_⟩
  rw [mem_boxMomentSet_iff, isBoxMomentFeasible_centeredLinearBasis_iff]
  refine ⟨isAffineReproducing_liftBarycentricWeights2D nodes σ x hdet, fun i ↦ ?_⟩
  by_cases hi : ∃ r : Fin 3, σ r = i
  · rcases hi with ⟨r, rfl⟩
    rw [liftBarycentricWeights2D_apply_map nodes hσ x r]; exact hbounds r
  · push Not at hi
    rw [liftBarycentricWeights2D_of_forall_ne nodes σ x hi]; exact ⟨hα0, hβ0⟩

/-- Inside-triangle uniform-box feasibility: when `0 ≤ barycentricWeights2D ... r ≤ β` on an
injective non-collinear 3-node sub-stencil, `boxMomentSet` is nonempty for every `α ≤ 0`. -/
theorem nonempty_boxMomentSet_centeredLinearBasis_of_nonneg {ι : Type*} [Fintype ι]
    (nodes : ι → EuclideanSpace ℝ (Fin 2)) {σ : Fin 3 → ι} (hσ : Function.Injective σ)
    (x : EuclideanSpace ℝ (Fin 2)) {α β : ℝ}
    (hdet : orientationDet2D (nodes (σ 0)) (nodes (σ 1)) (nodes (σ 2)) ≠ 0) (hα0 : α ≤ 0)
    (hnonneg : ∀ r : Fin 3,
      0 ≤ barycentricWeights2D (nodes (σ 0)) (nodes (σ 1)) (nodes (σ 2)) x r ∧
        barycentricWeights2D (nodes (σ 0)) (nodes (σ 1)) (nodes (σ 2)) x r ≤ β) :
    (boxMomentSet (basisMatrix (centeredLinearBasis 2 x) nodes)
      (targetVec (centeredLinearBasis 2 x) x) (fun _ ↦ α) (fun _ ↦ β)).Nonempty :=
  nonempty_boxMomentSet_centeredLinearBasis_of_bounds nodes hσ x hdet hα0
    fun r ↦ ⟨hα0.trans (hnonneg r).1, (hnonneg r).2⟩

end PlanarBarycentric

/-! ### Concrete Planar Witnesses -/

section Witnesses

/-- Concrete positive clamped-KKT witness on `Fin 3` in `EuclideanSpace ℝ (Fin 2)` where
`clampedShape` actively clips an unconstrained weight, uniquely solves `boxMomentSet`, and strictly
beats a distinct feasible competitor. -/
theorem exists_clamped_kkt_witness_fin3 :
    let nodes : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[-1, 0], !₂[0, 0], !₂[1, 0]]
    let x : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let w : Fin 3 → ℝ := ![1, 4, 1]
    let l : Fin 3 → ℝ := fun _ ↦ 0
    let u : Fin 3 → ℝ := fun _ ↦ 1 / 2
    let lam : Fin 3 → ℝ := ![1 / 4, 0, 0]
    let A := basisMatrix (centeredLinearBasis 2 x) nodes
    let b := targetVec (centeredLinearBasis 2 x) x
    (w 1 * (A.transpose *ᵥ lam) 1 > u 1) ∧ clampedShape w A l u lam = ![1 / 4, 1 / 2, 1 / 4] ∧
      ![1 / 3, 1 / 3, 1 / 3] ∈ boxMomentSet A b l u ∧
      (∃ hhw : ∀ i, 0 < w i, ∃ hhne : (boxMomentSet A b l u).Nonempty,
        boxMomentMinimizer w A b l u hhw hhne = ![1 / 4, 1 / 2, 1 / 4] ∧
        backusGilbertEnergy w (![1 / 4, 1 / 2, 1 / 4]) <
          backusGilbertEnergy w (![1 / 3, 1 / 3, 1 / 3])) := by
  intro nodes x w l u lam A b
  have hw : ∀ i : Fin 3, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hlu : ∀ i : Fin 3, l i ≤ u i := fun _ ↦ by norm_num [l, u]
  have hclip : w 1 * (A.transpose *ᵥ lam) 1 > u 1 := by
    simp [w, u, lam, A, nodes, x, basisMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hclamp : clampedShape w A l u lam = ![1 / 4, 1 / 2, 1 / 4] := by
    ext i; fin_cases i <;>
      simp [w, l, u, lam, A, nodes, x, clampedShape_apply, basisMatrix_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three] <;> norm_num
  have heq : A *ᵥ clampedShape w A l u lam = b := by
    rw [hclamp, mulVec_basisMatrix_centeredLinearBasis_eq_iff, isAffineReproducing_iff]
    refine ⟨by simp [Fin.sum_univ_three]; norm_num, ?_⟩
    ext α; fin_cases α <;> simp [Fin.sum_univ_three, nodes, x]
  have hcomp : (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) ∈ boxMomentSet A b l u := by
    rw [mem_boxMomentSet_iff, isBoxMomentFeasible_centeredLinearBasis_iff, isAffineReproducing_iff]
    refine ⟨⟨by simp [Fin.sum_univ_three]; norm_num, ?_⟩,
      fun i ↦ by fin_cases i <;> norm_num [l, u]⟩
    ext α; fin_cases α <;> simp [Fin.sum_univ_three, nodes, x]
  have hne : (boxMomentSet A b l u).Nonempty := ⟨_, hcomp⟩
  have hmin_eq : boxMomentMinimizer w A b l u hw hne = ![1 / 4, 1 / 2, 1 / 4] :=
    (clampedShape_eq_boxMomentMinimizer hw hlu heq).symm.trans hclamp
  have hlt : backusGilbertEnergy w (![1 / 4, 1 / 2, 1 / 4]) <
      backusGilbertEnergy w (![1 / 3, 1 / 3, 1 / 3]) := by
    have hne_vec : (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) ≠ ![1 / 4, 1 / 2, 1 / 4] := fun h ↦ by
      have h0 : (1 / 3 : ℝ) = 1 / 4 := congrArg (fun v ↦ v 0) h; norm_num at h0
    rw [← hmin_eq]
    exact backusGilbertEnergy_boxMomentMinimizer_lt_of_ne hw hne hcomp (hmin_eq.symm ▸ hne_vec)
  exact ⟨hclip, hclamp, hcomp, hw, hne, hmin_eq, hlt⟩

/-- Concrete open-ball obstruction and negative-bound recovery witness on `Fin 3` in
`EuclideanSpace ℝ (Fin 2)` for `Metric.ball 0 1` at boundary marker `x = !₂[1, 0]`. -/
theorem exists_open_ball_obstruction_witness_fin3 :
    let nodes : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[1 / 2, 0], !₂[0, 1 / 2], !₂[0, -1 / 2]]
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let A := basisMatrix (centeredLinearBasis 2 x) nodes
    let b := targetVec (centeredLinearBasis 2 x) x
    (∀ i, nodes i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧ ‖x‖ = 1 ∧
      orientationDet2D (nodes 0) (nodes 1) (nodes 2) = 1 / 2 ∧
      (∀ u : Fin 3 → ℝ, boxMomentSet A b (fun _ ↦ 0) u = ∅) ∧
      ![2, -1 / 2, -1 / 2] ∈ boxMomentSet A b (fun _ ↦ -1 / 2) (fun _ ↦ 2) := by
  intro nodes x A b
  have hnorm_x : ‖x‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [x]
  have hball : ∀ i : Fin 3, nodes i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun i ↦ by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    fin_cases i <;> simp [nodes] <;> norm_num
  have hdet : orientationDet2D (nodes 0) (nodes 1) (nodes 2) = 1 / 2 := by
    simp only [orientationDet2D_def, nodes]; norm_num
  have hempty : ∀ u : Fin 3 → ℝ, boxMomentSet A b (fun _ ↦ 0) u = ∅ := fun u ↦ by
    rw [Set.eq_empty_iff_forall_notMem]; intro ψ hψ
    rw [mem_boxMomentSet_iff, isBoxMomentFeasible_centeredLinearBasis_iff] at hψ
    have hlt : ∀ i, ‖nodes i‖ < 1 := fun i ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hball i
    exact not_exists_nonneg_isAffineReproducing_of_norm_lt hnorm_x hlt ⟨ψ, fun i ↦ (hψ.2 i).1, hψ.1⟩
  have hfeas : (![2, -1 / 2, -1 / 2] : Fin 3 → ℝ) ∈
      boxMomentSet A b (fun _ ↦ -1 / 2) (fun _ ↦ 2) := by
    rw [mem_boxMomentSet_iff, isBoxMomentFeasible_centeredLinearBasis_iff]
    have hbar : barycentricWeights2D (nodes 0) (nodes 1) (nodes 2) x = ![2, -1 / 2, -1 / 2] := by
      ext r; fin_cases r <;> simp [orientationDet2D_def, nodes, x] <;> norm_num
    have hnodes : ![nodes 0, nodes 1, nodes 2] = nodes := by ext r; fin_cases r <;> rfl
    exact ⟨hnodes ▸ hbar ▸ isAffineReproducing_barycentricWeights2D (by linarith [hdet]) x,
      fun i ↦ by fin_cases i <;> norm_num⟩
  exact ⟨hball, hnorm_x, hdet, hempty, hfeas⟩

end Witnesses

end MovingLeastSquares
