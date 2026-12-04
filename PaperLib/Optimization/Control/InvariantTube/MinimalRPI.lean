/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Minimal Robust Positive Invariant (RPI) Set

Theory of the minimal robust positive invariant (mRPI) set $F_\infty(\Phi, W)$ for a Schur-stable
linear transition matrix $\Phi \in \mathbb{R}^{n \times n}$ under bounded additive disturbances
$w_k \in W \subseteq \mathbb{R}^n$:

$$F_\infty(\Phi, W) = \left\{ \sum_{k=0}^\infty \Phi^k w_k \;\middle|\;
  w : \mathbb{N} \to W \right\}.$$

All results are proved unconditionally under standard Lean axioms.

1. **Exponential operator contraction and summability**:
   `PaperLib.Matrix.exists_norm_pow_toEuclideanLin_le`,
   `PaperLib.Matrix.exists_uniform_norm_pow_toEuclideanLin_le`, and
   `PaperLib.Matrix.summable_pow_toEuclideanLin_of_isSchurStable` deduce uniform geometric norm
   decay and unconditional series convergence on bounded disturbance sets from
   `Matrix.IsSchurStable`.
2. **Definition and full API for `PaperLib.Matrix.minimalRPI`**: membership characterization,
   empty/nonempty and zero behavior, monotonicity, invariance step
   `PaperLib.Matrix.mem_minimalRPI_step`, Minkowski fixed-point identity
   `PaperLib.Matrix.image_add_minimalRPI_eq` ($\Phi F_\infty + W = F_\infty$), robust positive
   invariance `PaperLib.Matrix.isRobustPositiveInvariantSet_minimalRPI` (with respect to
   `Dynamics.IsRobustPositiveInvariantSet`), boundedness, compactness
   (`PaperLib.Matrix.isCompact_minimalRPI` via Tychonoff compactness of `ℕ → ↥W` and uniform
   convergence of the series), closedness, convexity, origin-in-interior preservation, order
   minimality among nonempty closed RPI sets
   (`PaperLib.Matrix.minimalRPI_subset_of_isRobustPositiveInvariantSet`), and linear
   support-function maximum attainment (`PaperLib.Matrix.exists_isMaxOn_inner_minimalRPI`,
   `PaperLib.Matrix.le_sSup_inner_minimalRPI`).
3. **Concrete witnesses on `EuclideanSpace ℝ (Fin 2)`**: exact closed-ball formula
   `minimalRPI ((1 / 2 : ℝ) • 1) (Metric.closedBall 0 1) = Metric.closedBall 0 2` with compactness,
   convexity, `0 ∈ interior`, and RPI verification
   (`PaperLib.Matrix.minimalRPI_half_closedBall_one`), plus sharpness/non-stability counterexample
   `PaperLib.Matrix.not_isSchurStable_one_fin_two_minimalRPI`.

## Main definitions

- `PaperLib.Matrix.minimalRPI`: minimal robust positive invariant set $F_\infty(\Phi, W)$ of
  infinite disturbance response sums $\sum_{k=0}^\infty \Phi^k w_k$.

## Main results

- `PaperLib.Matrix.minimalRPI_def`, `PaperLib.Matrix.mem_minimalRPI_iff`.
- `PaperLib.Matrix.exists_norm_pow_toEuclideanLin_le`,
  `PaperLib.Matrix.exists_uniform_norm_pow_toEuclideanLin_le`,
  `PaperLib.Matrix.summable_pow_toEuclideanLin_of_isSchurStable`.
- `PaperLib.Matrix.minimalRPI_empty`, `PaperLib.Matrix.minimalRPI_singleton_zero`,
  `PaperLib.Matrix.minimalRPI_nonempty`, `PaperLib.Matrix.zero_mem_minimalRPI`,
  `PaperLib.Matrix.minimalRPI_mono`, `PaperLib.Matrix.mem_minimalRPI_step`,
  `PaperLib.Matrix.subset_minimalRPI_of_zero_mem`, `PaperLib.Matrix.image_add_minimalRPI_eq`,
  `PaperLib.Matrix.isRobustPositiveInvariantSet_minimalRPI`,
  `PaperLib.Matrix.isBounded_minimalRPI`, `PaperLib.Matrix.isCompact_minimalRPI`,
  `PaperLib.Matrix.isClosed_minimalRPI`, `PaperLib.Matrix.convex_minimalRPI`,
  `PaperLib.Matrix.zero_mem_interior_minimalRPI`,
  `PaperLib.Matrix.minimalRPI_subset_of_isRobustPositiveInvariantSet`,
  `PaperLib.Matrix.exists_isMaxOn_inner_minimalRPI`, `PaperLib.Matrix.le_sSup_inner_minimalRPI`.
- `PaperLib.Matrix.minimalRPI_half_closedBall_one`,
  `PaperLib.Matrix.not_isSchurStable_one_fin_two_minimalRPI`.

## References

- D. Q. Mayne, M. M. Seron, and S. V. Raković, *Robust model predictive control of constrained
  linear systems with bounded disturbances*, Automatica **41** (2005), 219–224,
  `doi:10.1016/j.automatica.2004.08.019`.
- F. Borrelli, A. Bemporad, and M. Morari, *Predictive Control for Linear and Hybrid Systems*,
  Cambridge University Press, 2017, `doi:10.1017/9781139061759`.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press, 1993,
  `doi:10.1017/cbo9780511526282`.
-/

public section

open Filter _root_.Matrix
open scoped Pointwise Topology

namespace PaperLib.Matrix

/-! ### Definition and membership characterization -/

section MinimalRPIDef

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Minimal robust positive invariant (mRPI) set $F_\infty(\Phi, W)$ associated with a linear
dynamics matrix `Φ : Matrix n n ℝ` and disturbance set `W : Set (EuclideanSpace ℝ n)`, defined as
the set of all infinite series $\sum_{k=0}^\infty \Phi^k w_k$ with $w_k \in W$. -/
@[expose] noncomputable def minimalRPI (Φ : Matrix n n ℝ) (W : Set (EuclideanSpace ℝ n)) :
    Set (EuclideanSpace ℝ n) :=
  Set.range (fun w : ℕ → ↥W ↦ ∑' k : ℕ, (Φ ^ k).toEuclideanLin (w k).1)

/-- Definitional characterization of `PaperLib.Matrix.minimalRPI`. -/
theorem minimalRPI_def (Φ : Matrix n n ℝ) (W : Set (EuclideanSpace ℝ n)) :
    minimalRPI Φ W = Set.range (fun w : ℕ → ↥W ↦ ∑' k : ℕ, (Φ ^ k).toEuclideanLin (w k).1) :=
  rfl

/-- Membership characterization of `PaperLib.Matrix.minimalRPI`. -/
@[grind =]
lemma mem_minimalRPI_iff {Φ : Matrix n n ℝ} {W : Set (EuclideanSpace ℝ n)}
    {x : EuclideanSpace ℝ n} :
    x ∈ minimalRPI Φ W ↔ ∃ w : ℕ → ↥W, (∑' k : ℕ, (Φ ^ k).toEuclideanLin (w k).1) = x :=
  Set.mem_range

end MinimalRPIDef

/-! ### Exponential contraction and series summability -/

section ContractionAndSummability

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every Schur-stable real matrix `Φ` (satisfying `Matrix.IsSchurStable Φ`) obeys a uniform
geometric `L²`-operator contraction bound `‖(Φ ^ k).toEuclideanLin x‖ ≤ M * γ ^ k * ‖x‖` with
`M > 0` and `γ ∈ (0, 1)`. -/
theorem exists_norm_pow_toEuclideanLin_le {Φ : Matrix n n ℝ} (hΦ : Φ.IsSchurStable) :
    ∃ M > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (k : ℕ) (x : EuclideanSpace ℝ n),
        ‖(Φ ^ k).toEuclideanLin x‖ ≤ M * γ ^ k * ‖x‖ := by
  obtain ⟨M, hM, γ, hγ, hbound⟩ := isSchurStable_iff_exists_mulVec_norm_bound.mp hΦ
  refine ⟨M, hM, γ, hγ, fun k x ↦ ?_⟩
  simpa only [← Matrix.toLpLin_apply, WithLp.toLp_ofLp] using hbound k (WithLp.ofLp x)

/-- Uniform geometric norm bound `‖(Φ ^ k).toEuclideanLin (w k).1‖ ≤ C * γ ^ k` across all
disturbance sequences `w : ℕ → ↥W` when `Matrix.IsSchurStable Φ` and `W` is bounded. -/
theorem exists_uniform_norm_pow_toEuclideanLin_le {Φ : Matrix n n ℝ} (hΦ : Φ.IsSchurStable)
    {W : Set (EuclideanSpace ℝ n)} (hW : Bornology.IsBounded W) :
    ∃ C ≥ 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (w : ℕ → ↥W) (k : ℕ), ‖(Φ ^ k).toEuclideanLin (w k).1‖ ≤ C * γ ^ k := by
  obtain ⟨M, hM, γ, hγ, hpow⟩ := exists_norm_pow_toEuclideanLin_le hΦ
  obtain ⟨R, hR_pos, hR⟩ := hW.exists_pos_norm_le
  refine ⟨M * R, by positivity, γ, hγ, fun w k ↦ ?_⟩
  calc ‖(Φ ^ k).toEuclideanLin (w k).1‖
      ≤ M * γ ^ k * ‖(w k).1‖ := hpow k (w k).1
    _ ≤ M * γ ^ k * R := by
        have hγ_nonneg : 0 ≤ M * γ ^ k := mul_nonneg hM.le (pow_nonneg hγ.1.le k)
        exact mul_le_mul_of_nonneg_left (hR (w k).1 (w k).2) hγ_nonneg
    _ = (M * R) * γ ^ k := by ring

/-- Summability of the disturbance series `k ↦ (Φ ^ k).toEuclideanLin (w k).1` whenever
`Matrix.IsSchurStable Φ` and `W` is bounded. -/
theorem summable_pow_toEuclideanLin_of_isSchurStable {Φ : Matrix n n ℝ} (hΦ : Φ.IsSchurStable)
    {W : Set (EuclideanSpace ℝ n)} (hW : Bornology.IsBounded W) (w : ℕ → ↥W) :
    Summable (fun k : ℕ ↦ (Φ ^ k).toEuclideanLin (w k).1) := by
  obtain ⟨C, _, γ, hγ, hbound⟩ := exists_uniform_norm_pow_toEuclideanLin_le hΦ hW
  have hg : Summable (fun k : ℕ ↦ C * γ ^ k) :=
    (summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left C
  exact Summable.of_norm_bounded hg (hbound w)

end ContractionAndSummability

/-! ### Algebraic, topological, geometric, and minimality API -/

section MinimalRPIAPI

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma tsum_pow_toEuclideanLin_eq_add_tail {Φ : Matrix n n ℝ} (hΦ : Φ.IsSchurStable)
    {W : Set (EuclideanSpace ℝ n)} (hW : Bornology.IsBounded W) (w : ℕ → ↥W) :
    (∑' k : ℕ, (Φ ^ k).toEuclideanLin (w k).1) =
      Φ.toEuclideanLin (∑' k : ℕ, (Φ ^ k).toEuclideanLin (w (k + 1)).1) + (w 0).1 := by
  have hsum : Summable (fun k : ℕ ↦ (Φ ^ k).toEuclideanLin (w k).1) :=
    summable_pow_toEuclideanLin_of_isSchurStable hΦ hW w
  have hsum_tail : Summable (fun k : ℕ ↦ (Φ ^ k).toEuclideanLin (w (k + 1)).1) :=
    summable_pow_toEuclideanLin_of_isSchurStable hΦ hW (w ∘ Nat.succ)
  rw [hsum.tsum_eq_zero_add, pow_zero, Matrix.toLpLin_one, LinearMap.id_apply]
  have hshift :
      (∑' k : ℕ, (Φ ^ (k + 1)).toEuclideanLin (w (k + 1)).1) =
        ∑' k : ℕ,
          Φ.toEuclideanLin.toContinuousLinearMap ((Φ ^ k).toEuclideanLin (w (k + 1)).1) := by
    refine tsum_congr fun k ↦ ?_
    rw [pow_succ', Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap']
  rw [hshift, ← Φ.toEuclideanLin.toContinuousLinearMap.map_tsum hsum_tail,
    LinearMap.coe_toContinuousLinearMap', add_comm]

/-- The minimal RPI set `PaperLib.Matrix.minimalRPI Φ ∅` of the empty disturbance set is empty. -/
@[simp]
theorem minimalRPI_empty (Φ : Matrix n n ℝ) :
    minimalRPI Φ (∅ : Set (EuclideanSpace ℝ n)) = ∅ := by
  ext x
  simp only [mem_minimalRPI_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro w _
  exact (w 0).2

/-- The minimal RPI set `PaperLib.Matrix.minimalRPI Φ {0}` of the singleton zero disturbance set
`{0}` is `{0}`. -/
@[simp]
theorem minimalRPI_singleton_zero (Φ : Matrix n n ℝ) :
    minimalRPI Φ ({0} : Set (EuclideanSpace ℝ n)) = {0} := by
  ext x
  simp only [mem_minimalRPI_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hx ↦ ⟨fun _ ↦ ⟨0, rfl⟩, by simp [hx]⟩⟩
  rintro ⟨w, rfl⟩
  have hw0 : ∀ k : ℕ, (w k).1 = 0 := fun k ↦ (w k).2
  simp [hw0]

/-- If `W` is nonempty, then `PaperLib.Matrix.minimalRPI Φ W` is nonempty. -/
theorem minimalRPI_nonempty {Φ : Matrix n n ℝ} {W : Set (EuclideanSpace ℝ n)}
    (hW : W.Nonempty) : (minimalRPI Φ W).Nonempty := by
  obtain ⟨w₀, hw₀⟩ := hW
  exact ⟨_, mem_minimalRPI_iff.mpr ⟨fun _ ↦ ⟨w₀, hw₀⟩, rfl⟩⟩

/-- If `0 ∈ W`, then `0 ∈ PaperLib.Matrix.minimalRPI Φ W`. -/
theorem zero_mem_minimalRPI {Φ : Matrix n n ℝ} {W : Set (EuclideanSpace ℝ n)}
    (h0 : (0 : EuclideanSpace ℝ n) ∈ W) : (0 : EuclideanSpace ℝ n) ∈ minimalRPI Φ W := by
  refine mem_minimalRPI_iff.mpr ⟨fun _ ↦ ⟨0, h0⟩, ?_⟩
  simp

/-- Monotonicity of `PaperLib.Matrix.minimalRPI` in the disturbance set `W`. -/
theorem minimalRPI_mono {Φ : Matrix n n ℝ} {W₁ W₂ : Set (EuclideanSpace ℝ n)} (hW : W₁ ⊆ W₂) :
    minimalRPI Φ W₁ ⊆ minimalRPI Φ W₂ := by
  rintro x hx
  rcases mem_minimalRPI_iff.mp hx with ⟨w, rfl⟩
  exact mem_minimalRPI_iff.mpr ⟨fun k ↦ ⟨(w k).1, hW (w k).2⟩, rfl⟩

/-- One-step invariance of `PaperLib.Matrix.minimalRPI Φ W` under `(e, w) ↦ Φ.toEuclideanLin e + w`
for `Matrix.IsSchurStable Φ` and bounded `W`. -/
theorem mem_minimalRPI_step {Φ : Matrix n n ℝ} (hΦ : Φ.IsSchurStable)
    {W : Set (EuclideanSpace ℝ n)} (hW : Bornology.IsBounded W)
    {e w : EuclideanSpace ℝ n} (he : e ∈ minimalRPI Φ W) (hw : w ∈ W) :
    Φ.toEuclideanLin e + w ∈ minimalRPI Φ W := by
  rcases mem_minimalRPI_iff.mp he with ⟨u, rfl⟩
  let v : ℕ → ↥W := fun | 0 => ⟨w, hw⟩ | k + 1 => u k
  refine mem_minimalRPI_iff.mpr ⟨v, ?_⟩
  simpa [v] using tsum_pow_toEuclideanLin_eq_add_tail hΦ hW v

/-- If `Matrix.IsSchurStable Φ`, `W` is bounded, and `0 ∈ W`, then
`W ⊆ PaperLib.Matrix.minimalRPI Φ W`. -/
theorem subset_minimalRPI_of_zero_mem {Φ : Matrix n n ℝ} (hΦ : Φ.IsSchurStable)
    {W : Set (EuclideanSpace ℝ n)} (hW : Bornology.IsBounded W)
    (h0 : (0 : EuclideanSpace ℝ n) ∈ W) : W ⊆ minimalRPI Φ W := by
  intro w hw
  simpa only [map_zero, zero_add] using mem_minimalRPI_step hΦ hW (zero_mem_minimalRPI h0) hw

/-- Fixed-point Minkowski equation $\Phi F_\infty(\Phi, W) + W = F_\infty(\Phi, W)$ for
`Matrix.IsSchurStable Φ` and bounded `W`. -/
theorem image_add_minimalRPI_eq {Φ : Matrix n n ℝ} (hΦ : Φ.IsSchurStable)
    {W : Set (EuclideanSpace ℝ n)} (hW : Bornology.IsBounded W) :
    Φ.toEuclideanLin '' minimalRPI Φ W + W = minimalRPI Φ W := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨e, he, rfl⟩, w, hw, rfl⟩
    exact mem_minimalRPI_step hΦ hW he hw
  · intro x hx
    rcases mem_minimalRPI_iff.mp hx with ⟨w, rfl⟩
    rw [tsum_pow_toEuclideanLin_eq_add_tail hΦ hW w]
    refine Set.add_mem_add ⟨∑' k : ℕ, (Φ ^ k).toEuclideanLin (w (k + 1)).1, ?_, rfl⟩ (w 0).2
    exact mem_minimalRPI_iff.mpr ⟨w ∘ Nat.succ, rfl⟩

/-- `PaperLib.Matrix.minimalRPI Φ W` satisfies `Dynamics.IsRobustPositiveInvariantSet` inside
`Set.univ` under `W` for the linear disturbance dynamics `(e, w) ↦ Φ.toEuclideanLin e + w`. -/
theorem isRobustPositiveInvariantSet_minimalRPI {Φ : Matrix n n ℝ} (hΦ : Φ.IsSchurStable)
    {W : Set (EuclideanSpace ℝ n)} (hW : Bornology.IsBounded W) :
    Dynamics.IsRobustPositiveInvariantSet (fun e w ↦ Φ.toEuclideanLin e + w) Set.univ W
      (minimalRPI Φ W) :=
  Dynamics.isRobustPositiveInvariantSet_iff.mpr
    ⟨Set.subset_univ _, fun _ he _ hw ↦ mem_minimalRPI_step hΦ hW he hw⟩

/-- Boundedness of `PaperLib.Matrix.minimalRPI Φ W` for `Matrix.IsSchurStable Φ` and
bounded `W`. -/
theorem isBounded_minimalRPI {Φ : Matrix n n ℝ} (hΦ : Φ.IsSchurStable)
    {W : Set (EuclideanSpace ℝ n)} (hW : Bornology.IsBounded W) :
    Bornology.IsBounded (minimalRPI Φ W) := by
  obtain ⟨C, _, γ, hγ, hbound⟩ := exists_uniform_norm_pow_toEuclideanLin_le hΦ hW
  have hg : Summable (fun k : ℕ ↦ C * γ ^ k) :=
    (summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left C
  refine (Metric.isBounded_closedBall :
    Bornology.IsBounded
      (Metric.closedBall (0 : EuclideanSpace ℝ n) (∑' k : ℕ, C * γ ^ k))).subset ?_
  rintro x hx
  rcases mem_minimalRPI_iff.mp hx with ⟨w, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsum := summable_pow_toEuclideanLin_of_isSchurStable hΦ hW w
  exact (norm_tsum_le_tsum_norm hsum.norm).trans
    (hsum.norm.tsum_le_tsum (hbound w) hg)

/-- Compactness of `PaperLib.Matrix.minimalRPI Φ W` whenever `Matrix.IsSchurStable Φ` and `W` is
compact, via Tychonoff compactness of `ℕ → ↥W` and uniform convergence of the series. -/
theorem isCompact_minimalRPI {Φ : Matrix n n ℝ} (hΦ : Φ.IsSchurStable)
    {W : Set (EuclideanSpace ℝ n)} (hW : IsCompact W) :
    IsCompact (minimalRPI Φ W) := by
  have : CompactSpace ↥W := isCompact_iff_compactSpace.mp hW
  obtain ⟨C, _, γ, hγ, hbound⟩ := exists_uniform_norm_pow_toEuclideanLin_le hΦ hW.isBounded
  have hg : Summable (fun k : ℕ ↦ C * γ ^ k) :=
    (summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left C
  have hcont : Continuous (fun w : ℕ → ↥W ↦ ∑' k : ℕ, (Φ ^ k).toEuclideanLin (w k).1) :=
    continuous_tsum
      (fun k ↦ (Φ ^ k).toEuclideanLin.continuous_of_finiteDimensional.comp
        (continuous_subtype_val.comp (continuous_apply k)))
      hg (fun k w ↦ hbound w k)
  simpa only [minimalRPI_def] using isCompact_range hcont

/-- Closedness of `PaperLib.Matrix.minimalRPI Φ W` whenever `Matrix.IsSchurStable Φ` and `W` is
compact. -/
theorem isClosed_minimalRPI {Φ : Matrix n n ℝ} (hΦ : Φ.IsSchurStable)
    {W : Set (EuclideanSpace ℝ n)} (hW : IsCompact W) :
    IsClosed (minimalRPI Φ W) :=
  (isCompact_minimalRPI hΦ hW).isClosed

/-- Convexity of `PaperLib.Matrix.minimalRPI Φ W` whenever `Matrix.IsSchurStable Φ`, `W` is
bounded, and `W` is convex. -/
theorem convex_minimalRPI {Φ : Matrix n n ℝ} (hΦ : Φ.IsSchurStable)
    {W : Set (EuclideanSpace ℝ n)} (hW_bdd : Bornology.IsBounded W) (hW_conv : Convex ℝ W) :
    Convex ℝ (minimalRPI Φ W) := by
  intro x hx y hy a b ha hb hab
  rcases mem_minimalRPI_iff.mp hx with ⟨u, rfl⟩
  rcases mem_minimalRPI_iff.mp hy with ⟨v, rfl⟩
  let w : ℕ → ↥W := fun k ↦ ⟨a • (u k).1 + b • (v k).1, hW_conv (u k).2 (v k).2 ha hb hab⟩
  refine mem_minimalRPI_iff.mpr ⟨w, ?_⟩
  have hsum_u := summable_pow_toEuclideanLin_of_isSchurStable hΦ hW_bdd u
  have hsum_v := summable_pow_toEuclideanLin_of_isSchurStable hΦ hW_bdd v
  calc (∑' k : ℕ, (Φ ^ k).toEuclideanLin (w k).1)
      = ∑' k : ℕ,
          (a • (Φ ^ k).toEuclideanLin (u k).1 + b • (Φ ^ k).toEuclideanLin (v k).1) := by
        refine tsum_congr fun k ↦ ?_
        simp only [w, map_add, map_smul]
    _ = (∑' k : ℕ, a • (Φ ^ k).toEuclideanLin (u k).1) +
          (∑' k : ℕ, b • (Φ ^ k).toEuclideanLin (v k).1) :=
        (hsum_u.const_smul a).tsum_add (hsum_v.const_smul b)
    _ = a • (∑' k : ℕ, (Φ ^ k).toEuclideanLin (u k).1) +
          b • (∑' k : ℕ, (Φ ^ k).toEuclideanLin (v k).1) := by
        rw [hsum_u.tsum_const_smul a, hsum_v.tsum_const_smul b]

/-- If `Matrix.IsSchurStable Φ`, `W` is bounded, and `0 ∈ interior W`, then
`0 ∈ interior (PaperLib.Matrix.minimalRPI Φ W)`. -/
theorem zero_mem_interior_minimalRPI {Φ : Matrix n n ℝ} (hΦ : Φ.IsSchurStable)
    {W : Set (EuclideanSpace ℝ n)} (hW_bdd : Bornology.IsBounded W)
    (h0 : (0 : EuclideanSpace ℝ n) ∈ interior W) :
    (0 : EuclideanSpace ℝ n) ∈ interior (minimalRPI Φ W) :=
  interior_mono (subset_minimalRPI_of_zero_mem hΦ hW_bdd (interior_subset h0)) h0

/-- **Minimality of `PaperLib.Matrix.minimalRPI Φ W`**: every nonempty closed set `Ω` satisfying
`Dynamics.IsRobustPositiveInvariantSet` for `(e, w) ↦ Φ.toEuclideanLin e + w` under `W` contains
`PaperLib.Matrix.minimalRPI Φ W`. -/
theorem minimalRPI_subset_of_isRobustPositiveInvariantSet {Φ : Matrix n n ℝ}
    (hΦ : Φ.IsSchurStable) {W Ω : Set (EuclideanSpace ℝ n)} (hW : Bornology.IsBounded W)
    (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω)
    (hΩ_rpi : Dynamics.IsRobustPositiveInvariantSet (fun e w ↦ Φ.toEuclideanLin e + w)
      Set.univ W Ω) :
    minimalRPI Φ W ⊆ Ω := by
  obtain ⟨z₀, hz₀⟩ := hΩ_ne
  have hprefix : ∀ (m : ℕ) (u : ℕ → ↥W),
      (Φ ^ m).toEuclideanLin z₀ + ∑ k ∈ Finset.range m, (Φ ^ k).toEuclideanLin (u k).1 ∈ Ω := by
    intro m
    induction m with
    | zero =>
      intro u
      simpa using hz₀
    | succ m ih =>
      intro u
      have hm := hΩ_rpi.step_mem (ih (u ∘ Nat.succ)) (u 0).2
      have hstep :
          Φ.toEuclideanLin
              ((Φ ^ m).toEuclideanLin z₀ +
                ∑ k ∈ Finset.range m, (Φ ^ k).toEuclideanLin ((u ∘ Nat.succ) k).1) +
            (u 0).1 =
            (Φ ^ (m + 1)).toEuclideanLin z₀ +
              ∑ k ∈ Finset.range (m + 1), (Φ ^ k).toEuclideanLin (u k).1 := by
        rw [map_add, map_sum, pow_succ' Φ m, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
          Finset.sum_range_succ']
        simp only [Function.comp_apply, pow_zero, Matrix.toLpLin_one, LinearMap.id_apply,
          pow_succ' Φ, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        abel
      rwa [hstep] at hm
  intro x hx
  rcases mem_minimalRPI_iff.mp hx with ⟨w, rfl⟩
  obtain ⟨M, _, γ, hγ, hpow⟩ := exists_norm_pow_toEuclideanLin_le hΦ
  have hzero_lim : Tendsto (fun N : ℕ ↦ (Φ ^ N).toEuclideanLin z₀) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ hpow N z₀) ?_)
    have hpow_lim : Tendsto (fun N : ℕ ↦ γ ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2
    simpa using (hpow_lim.const_mul M).mul_const ‖z₀‖
  have hsum_lim :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (Φ ^ k).toEuclideanLin (w k).1) atTop
        (𝓝 (∑' k : ℕ, (Φ ^ k).toEuclideanLin (w k).1)) :=
    (summable_pow_toEuclideanLin_of_isSchurStable hΦ hW w).hasSum.tendsto_sum_nat
  have hlim := hzero_lim.add hsum_lim
  rw [zero_add] at hlim
  exact hΩ_closed.mem_of_tendsto hlim (Eventually.of_forall fun N ↦ hprefix N w)

/-- Support-function maximum attainment: when `Matrix.IsSchurStable Φ` and `W` is nonempty and
compact, every linear functional `y ↦ inner ℝ c y` attains its maximum on
`PaperLib.Matrix.minimalRPI Φ W`. -/
theorem exists_isMaxOn_inner_minimalRPI {Φ : Matrix n n ℝ} (hΦ : Φ.IsSchurStable)
    {W : Set (EuclideanSpace ℝ n)} (hW_ne : W.Nonempty) (hW_comp : IsCompact W)
    (c : EuclideanSpace ℝ n) :
    ∃ e ∈ minimalRPI Φ W, IsMaxOn (fun y ↦ inner ℝ c y) (minimalRPI Φ W) e :=
  (isCompact_minimalRPI hΦ hW_comp).exists_isMaxOn (minimalRPI_nonempty hW_ne)
    (continuous_const.inner continuous_id).continuousOn

/-- Support-function upper bound on `PaperLib.Matrix.minimalRPI Φ W`: for `Matrix.IsSchurStable Φ`
and bounded `W`, every `e ∈ PaperLib.Matrix.minimalRPI Φ W` satisfies
`inner ℝ c e ≤ sSup ((fun y ↦ inner ℝ c y) '' PaperLib.Matrix.minimalRPI Φ W)`. -/
theorem le_sSup_inner_minimalRPI {Φ : Matrix n n ℝ} (hΦ : Φ.IsSchurStable)
    {W : Set (EuclideanSpace ℝ n)} (hW : Bornology.IsBounded W)
    (c : EuclideanSpace ℝ n) {e : EuclideanSpace ℝ n} (he : e ∈ minimalRPI Φ W) :
    inner ℝ c e ≤ sSup ((fun y ↦ inner ℝ c y) '' minimalRPI Φ W) := by
  obtain ⟨R, _, hR⟩ := (isBounded_minimalRPI hΦ hW).exists_pos_norm_le
  have hbdd : BddAbove ((fun y ↦ inner ℝ c y) '' minimalRPI Φ W) := by
    refine ⟨‖c‖ * R, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    calc inner ℝ c y ≤ |inner ℝ c y| := le_abs_self _
      _ ≤ ‖c‖ * ‖y‖ := abs_real_inner_le_norm c y
      _ ≤ ‖c‖ * R := mul_le_mul_of_nonneg_left (hR y hy) (norm_nonneg c)
  exact le_csSup hbdd ⟨e, he, rfl⟩

end MinimalRPIAPI

/-! ### Concrete positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanFinTwoWitnesses

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)`: for $\Phi = \frac{1}{2} I_2$ and unit ball
$W = \overline{B}(0, 1)$, `PaperLib.Matrix.minimalRPI Φ W` equals $\overline{B}(0, 2)$ and is
compact, convex, contains `0` in its interior, and satisfies
`Dynamics.IsRobustPositiveInvariantSet`. -/
theorem minimalRPI_half_closedBall_one :
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let W : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    minimalRPI Φ W = Metric.closedBall 0 2 ∧
      IsCompact (minimalRPI Φ W) ∧
      Convex ℝ (minimalRPI Φ W) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (minimalRPI Φ W) ∧
      Dynamics.IsRobustPositiveInvariantSet (fun e w ↦ Φ.toEuclideanLin e + w)
        Set.univ W (minimalRPI Φ W) := by
  intro Φ W
  have hΦ : Φ.IsSchurStable := isSchurStable_smul_one (by norm_num)
  have hΦ_apply :
      ∀ x : EuclideanSpace ℝ (Fin 2), Φ.toEuclideanLin x = (1 / 2 : ℝ) • x := fun x ↦ by
    simp [Φ, map_smul, Matrix.toLpLin_one]
  have hΦ_pow : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
      (Φ ^ k).toEuclideanLin x = ((1 / 2 : ℝ) ^ k) • x := fun k x ↦ by
    simp [Φ, smul_pow, map_smul, Matrix.toLpLin_one]
  have hrpi_ball :
      Dynamics.IsRobustPositiveInvariantSet (fun e w ↦ Φ.toEuclideanLin e + w)
        Set.univ W (Metric.closedBall 0 2) := by
    refine Dynamics.isRobustPositiveInvariantSet_iff.mpr ⟨Set.subset_univ _, fun e he w hw ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at he hw ⊢
    rw [hΦ_apply]
    calc ‖(1 / 2 : ℝ) • e + w‖
        ≤ ‖(1 / 2 : ℝ) • e‖ + ‖w‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖e‖ + ‖w‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * 2 + 1 := by linarith
      _ = 2 := by norm_num
  have heq : minimalRPI Φ W = Metric.closedBall 0 2 := by
    refine Set.Subset.antisymm ?_ ?_
    · exact minimalRPI_subset_of_isRobustPositiveInvariantSet hΦ Metric.isBounded_closedBall
        ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ Metric.isClosed_closedBall hrpi_ball
    · intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hx_half : (1 / 2 : ℝ) • x ∈ W := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      refine mem_minimalRPI_iff.mpr ⟨fun _ ↦ ⟨(1 / 2 : ℝ) • x, hx_half⟩, ?_⟩
      have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hsum_val : (∑' k : ℕ, (1 / 2 : ℝ) ^ k) = 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      calc (∑' k : ℕ, (Φ ^ k).toEuclideanLin ((1 / 2 : ℝ) • x))
          = ∑' k : ℕ, ((1 / 2 : ℝ) ^ k) • ((1 / 2 : ℝ) • x) :=
            tsum_congr fun k ↦ hΦ_pow k ((1 / 2 : ℝ) • x)
        _ = (∑' k : ℕ, (1 / 2 : ℝ) ^ k) • ((1 / 2 : ℝ) • x) :=
            hgeom.tsum_smul_const ((1 / 2 : ℝ) • x)
        _ = (2 : ℝ) • ((1 / 2 : ℝ) • x) := by rw [hsum_val]
        _ = x := by rw [smul_smul]; norm_num
  have h0W : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior W :=
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)
  exact ⟨heq, isCompact_minimalRPI hΦ (isCompact_closedBall 0 1),
    convex_minimalRPI hΦ Metric.isBounded_closedBall (convex_closedBall 0 1),
    zero_mem_interior_minimalRPI hΦ Metric.isBounded_closedBall h0W,
    isRobustPositiveInvariantSet_minimalRPI hΦ Metric.isBounded_closedBall⟩

/-- Negative and sharpness witness on `EuclideanSpace ℝ (Fin 2)`: the identity matrix `1` fails
`Matrix.IsSchurStable`, its power series on `EuclideanSpace.single 0 1` fails to be summable, and
`PaperLib.Matrix.minimalRPI Φ ∅ = ∅`. -/
theorem not_isSchurStable_one_fin_two_minimalRPI :
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • I₂
    ¬ I₂.IsSchurStable ∧
      ¬ Summable (fun k : ℕ ↦ (I₂ ^ k).toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ))) ∧
      minimalRPI Φ (∅ : Set (EuclideanSpace ℝ (Fin 2))) = ∅ := by
  intro I₂ Φ
  refine ⟨?_, ?_, minimalRPI_empty Φ⟩
  · intro hI₂
    rw [isSchurStable_iff] at hI₂
    have hconst : Tendsto (fun _ : ℕ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) atTop (𝓝 0) :=
      hI₂.congr fun k ↦ by simp [I₂]
    have h10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
    have h00 := congr_fun (congr_fun h10 0) 0
    simp at h00
  · intro hsum
    have hlim : Tendsto (fun _ : ℕ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero.congr fun k ↦ by
        simp [I₂, Matrix.toLpLin_one]
    have heq : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hlim
    have hnorm := congrArg norm heq
    simp at hnorm

end EuclideanFinTwoWitnesses

end PaperLib.Matrix
