/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.GameTheory.CoerciveInequality

/-!
# Monotone Solution-Set Convexity and Tikhonov Regularization

This module extends `PaperLib.Optimization.GameTheory.CoerciveInequality` with Minty convexity of
monotone variational inequality solution sets, coercive strongly convex equilibrium selection,
Tikhonov regularization and hierarchical convergence, a global $O(\beta)$ convergence rate for
interior symmetric positive-semidefinite affine variational inequalities, and concrete sharpness
witnesses:

1. **Minty convexity of monotone VI solution sets**: half-space intersection formula and convexity
   of `viSolSet K F` for continuous monotone operators on convex subsets of real inner product
   spaces (`viSolSet_eq_inter_minty_of_isMonotoneOperatorOn`,
   `convex_viSolSet_of_isMonotoneOperatorOn`).
2. **Coercive strongly convex equilibrium selection**: unique global minimizer on nonempty closed
   convex sets in finite dimensions without differentiability or Lipschitz-gradient hypotheses
   (`existsUnique_isMinOn_of_closed_strongConvexOn`), specialization to `viSolSet K F`
   (`existsUnique_isMinOn_viSolSet`), and hierarchical VI bridges
   (`isMinOn_viSolSet_iff_isVariationalInequalitySol`,
   `existsUnique_isVariationalInequalitySol_viSolSet_grad`).
3. **Tikhonov regularization and hierarchical convergence**: `tikhonovOperator F G β`, `(β * μ)`
   strong monotonicity (`isStronglyMonotoneOperatorOn_tikhonovOperator`), monotonicity-canceling
   inequality (`inner_reg_nonneg_of_tikhonov`), uniform bound `‖xβ - xStar‖ ≤ ‖G xStar‖ / μ`
   (`norm_sub_le_of_tikhonov`), unique solvability, and convergence as `β → 0⁺` to the unique
   hierarchical solution (`tendsto_of_isVariationalInequalitySol_tikhonovOperator`,
   `tendsto_of_isVariationalInequalitySol_tikhonov_grad`).
4. **Global $O(\beta)$ rate for interior symmetric PSD affine VIs**: interior stationarity,
   positive Rayleigh quotient on `(ker L)ᗮ`, and global linear error bound `‖xβ - xStar‖ ≤ M * β`
   for all `0 < β` (`exists_norm_tikhonov_sub_le_mul_beta_of_symm_psd`,
   `exists_norm_tikhonov_sub_le_mul_beta_of_lipschitzOnWith`).
5. **Sharpness witnesses**: `hingeQuad` on `[0, 2] ⊆ ℝ` exhibiting exact `Θ(√β)` convergence at
   interior `xStar = 1` (`not_exists_lipschitz_rate_tikhonov_hingeQuad`), and `planarDiffOp` with
   `planarShiftId` on `EuclideanSpace ℝ (Fin 2)` showing spectral sensitivity of the `O(β)` constant
   (`gt_mul_norm_of_tikhonov_planarDiffOp`).

## Main definitions

- `GameTheory.tikhonovOperator`: Tikhonov-regularized operator `x ↦ F x + β • G x`.
- `GameTheory.hingeQuad`: degenerate $C^1$ monotone scalar operator `x ↦ (max 0 (x - 1)) ^ 2`.
- `GameTheory.planarDiffOp`, `GameTheory.planarShiftId`: symmetric PSD difference operator and
  shifted identity regularizer on `EuclideanSpace ℝ (Fin 2)`.

## Main results

- `GameTheory.viSolSet_eq_inter_minty_of_isMonotoneOperatorOn`,
  `GameTheory.convex_viSolSet_of_isMonotoneOperatorOn`: Minty intersection formula and convexity
  of monotone VI solution sets.
- `GameTheory.existsUnique_isMinOn_of_closed_strongConvexOn`,
  `GameTheory.existsUnique_isMinOn_viSolSet`,
  `GameTheory.mem_viSolSet_and_isMinOn_iff_isVariationalInequalitySol`,
  `GameTheory.isMinOn_viSolSet_iff_isVariationalInequalitySol`,
  `GameTheory.existsUnique_isVariationalInequalitySol_viSolSet_grad`: coercive strongly convex
  selection and first-order hierarchical VI characterization.
- `GameTheory.isStronglyMonotoneOperatorOn_tikhonovOperator`,
  `GameTheory.inner_reg_nonneg_of_tikhonov`, `GameTheory.norm_sub_le_of_tikhonov`,
  `GameTheory.existsUnique_isVariationalInequalitySol_tikhonovOperator`,
  `GameTheory.existsUnique_isVariationalInequalitySol_viSolSet`,
  `GameTheory.tendsto_of_isVariationalInequalitySol_tikhonovOperator`,
  `GameTheory.tendsto_of_isVariationalInequalitySol_tikhonov_grad`,
  `GameTheory.existsUnique_isMinOn_viSolSet_and_tendsto_tikhonov_grad`: Tikhonov regularization
  solvability, uniform trajectory bound, and convergence as `β → 0⁺`.
- `GameTheory.apply_eq_zero_of_isVariationalInequalitySol_of_ball_subset`,
  `GameTheory.isMonotoneOperatorOn_affine_of_psd`,
  `GameTheory.exists_pos_rayleigh_orthogonal_ker_of_symm_psd`,
  `GameTheory.exists_norm_tikhonov_sub_le_mul_beta_of_symm_psd`,
  `GameTheory.exists_norm_tikhonov_sub_le_mul_beta_of_lipschitzOnWith`: positive Rayleigh quotient
  on `(ker L)ᗮ` and global $O(\beta)$ error bound for interior symmetric PSD affine VIs.
- `GameTheory.sqrt_div_two_le_sub_one_of_tikhonov_hingeQuad`,
  `GameTheory.not_exists_lipschitz_rate_tikhonov_hingeQuad`,
  `GameTheory.gt_mul_norm_of_tikhonov_planarDiffOp`: rate and spectral-constant sharpness witnesses.

## References

* F. Facchinei and J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems*, Springer, New York, 2004, Ch. 2 and Ch. 12, doi:10.1007/b97544.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, Cham, 2017,
  doi:10.1007/978-3-319-48311-5, ISBN 978-3-319-48310-8.
* P. Hartman and G. Stampacchia, *On some non-linear elliptic differential-functional equations*,
  Acta Mathematica **115** (1966), 271–310, doi:10.1007/bf02392210.
* J.-L. Lions and G. Stampacchia, *Variational inequalities*, Communications on Pure and Applied
  Mathematics **20** (1967), no. 3, 493–519, doi:10.1002/cpa.3160200302.
* G. H. Golub, P. C. Hansen, and D. P. O'Leary, *Tikhonov Regularization and Total Least Squares*,
  SIAM Journal on Matrix Analysis and Applications **21** (1999), no. 1, 185–194,
  doi:10.1137/s0895479897326432.

## Tags

variational inequality, monotone operator, Minty lemma, Tikhonov regularization,
hierarchical equilibrium selection, strong convexity, convergence rate
-/

public section

open Filter Set Topology
open scoped NNReal

namespace GameTheory

/-! ### Minty Representation and Convexity of Monotone Solution Sets -/

section MonotoneSolutionSetConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Minty half-space intersection representation**: for any operator `F : E → E` that is
continuous and monotone on a convex subset `K` of a real inner product space `E`, `viSolSet K F` is
the intersection of `K` with `{x : E | 0 ≤ inner ℝ (F z) (z - x)}` over all `z ∈ K`. -/
theorem viSolSet_eq_inter_minty_of_isMonotoneOperatorOn {K : Set E} (hconv : Convex ℝ K)
    {F : E → E} (hcont : ContinuousOn F K) (hmono : IsMonotoneOperatorOn K F) :
    viSolSet K F = K ∩ ⋂ z ∈ K, {x : E | 0 ≤ inner ℝ (F z) (z - x)} := by
  ext x; rw [mem_viSolSet_iff, isVariationalInequalitySol_iff_minty hconv hmono hcont]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]

/-- **Convexity of monotone variational inequality solution sets**: if `K` is a convex subset of a
real inner product space `E` and `F : E → E` is continuous and monotone on `K`, then `viSolSet K F`
is convex over `ℝ`. -/
theorem convex_viSolSet_of_isMonotoneOperatorOn {K : Set E} (hconv : Convex ℝ K) {F : E → E}
    (hcont : ContinuousOn F K) (hmono : IsMonotoneOperatorOn K F) :
    Convex ℝ (viSolSet K F) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_viSolSet_iff, isVariationalInequalitySol_iff_minty hconv hmono hcont] at hy₁ hy₂ ⊢
  refine ⟨hconv hy₁.1 hy₂.1 ha hb hab, fun z hz ↦ ?_⟩
  have hsplit : z - (a • y₁ + b • y₂) = a • (z - y₁) + b • (z - y₂) := by
    calc z - (a • y₁ + b • y₂) = (a + b) • z - (a • y₁ + b • y₂) := by rw [hab, one_smul]
      _ = a • (z - y₁) + b • (z - y₂) := by module
  rw [hsplit, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg ha (hy₁.2 z hz)) (mul_nonneg hb (hy₂.2 z hz))

end MonotoneSolutionSetConvexity

/-! ### Coercive Strongly Convex Equilibrium Selection -/

section StrongConvexSelection

private lemma strongConvexOn_of_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S K : Set E} {μ : ℝ} {φ : E → ℝ} (hSK : S ⊆ K) (hconv : Convex ℝ S)
    (hφ : StrongConvexOn K μ φ) : StrongConvexOn S μ φ :=
  ⟨hconv, fun _ hx _ hy _ _ ha hb hab ↦ hφ.2 (hSK hx) (hSK hy) ha hb hab⟩

section CompleteHilbertBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Bilevel convex optimization bridge on `viSolSet K F`: when `K` is convex, `F` is continuous and
monotone on `K`, and `φ : E → ℝ` is convex on `K` with gradient `g` at every point of `K`, `xStar`
belongs to `viSolSet K F` and minimizes `φ` on `viSolSet K F` iff `xStar` solves
`VI(viSolSet K F, g)`. -/
theorem mem_viSolSet_and_isMinOn_iff_isVariationalInequalitySol {K : Set E} (hconv : Convex ℝ K)
    {F : E → E} (hF_cont : ContinuousOn F K) (hF_mono : IsMonotoneOperatorOn K F) {φ : E → ℝ}
    (hφ : ConvexOn ℝ K φ) {g : E → E} (hg : ∀ x ∈ K, HasGradientAt φ (g x) x) {xStar : E} :
    (xStar ∈ viSolSet K F ∧ IsMinOn φ (viSolSet K F) xStar) ↔
      IsVariationalInequalitySol (viSolSet K F) g xStar :=
  mem_and_isMinOn_iff_isVariationalInequalitySol_of_convexOn
    (hφ.subset viSolSet_subset (convex_viSolSet_of_isMonotoneOperatorOn hconv hF_cont hF_mono))
    (fun z hz ↦ hg z (viSolSet_subset hz))

/-- Pointwise first-order optimality characterization of minimizing a convex potential `φ` over
`viSolSet K F` at a feasible equilibrium `xStar ∈ viSolSet K F`. -/
theorem isMinOn_viSolSet_iff_isVariationalInequalitySol {K : Set E} (hconv : Convex ℝ K)
    {F : E → E} (hF_cont : ContinuousOn F K) (hF_mono : IsMonotoneOperatorOn K F) {φ : E → ℝ}
    (hφ : ConvexOn ℝ K φ) {g : E → E} (hg : ∀ x ∈ K, HasGradientAt φ (g x) x) {xStar : E}
    (hxStar : xStar ∈ viSolSet K F) :
    IsMinOn φ (viSolSet K F) xStar ↔ IsVariationalInequalitySol (viSolSet K F) g xStar :=
  isMinOn_iff_isVariationalInequalitySol_of_convexOn
    (hφ.subset viSolSet_subset (convex_viSolSet_of_isMonotoneOperatorOn hconv hF_cont hF_mono))
    hxStar (hg xStar (viSolSet_subset hxStar))

end CompleteHilbertBridge

section FiniteDimensionalSelection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Coercive unique existence for strongly convex minimization**: on a nonempty closed subset `S`
of a finite-dimensional real inner product space `E`, every continuous `μ`-strongly convex (`0 < μ`)
function `φ : E → ℝ` attains a unique global minimum on `S` without requiring differentiability or
gradient Lipschitz continuity. -/
theorem existsUnique_isMinOn_of_closed_strongConvexOn {S : Set E} (hne : S.Nonempty)
    (hclosed : IsClosed S) {μ : ℝ} (hμ : 0 < μ) {φ : E → ℝ} (hcont : ContinuousOn φ S)
    (hφ : StrongConvexOn S μ φ) : ∃! xStar, xStar ∈ S ∧ IsMinOn φ S xStar := by
  -- Step 1: Compactness on the unit ball around an anchor `u₀ ∈ S` yields a local lower bound `m₁`.
  obtain ⟨u₀, hu₀⟩ := hne
  let K₁ : Set E := S ∩ Metric.closedBall u₀ 1
  have hu₀_K₁ : u₀ ∈ K₁ := ⟨hu₀, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨z₁, -, hz₁_min⟩ := ((isCompact_closedBall u₀ 1).inter_left hclosed).exists_isMinOn
    ⟨u₀, hu₀_K₁⟩ (hcont.mono Set.inter_subset_left)
  set m₁ := φ z₁
  have hm₁_le : m₁ ≤ φ u₀ := isMinOn_iff.mp hz₁_min u₀ hu₀_K₁
  -- Step 2: Strong convexity forces coercivity `φ u₀ < φ x` outside the closed ball of radius `R`.
  set R := 1 + 2 * (φ u₀ - m₁) / μ
  have hR_ge_one : 1 ≤ R := by linarith [div_nonneg (show 0 ≤ 2 * (φ u₀ - m₁) by linarith) hμ.le]
  have hcoerc : ∀ x ∈ S, R < ‖x - u₀‖ → φ u₀ < φ x := fun x hx hgt ↦ by
    set r := ‖x - u₀‖
    have hr_gt_one : 1 < r := lt_of_le_of_lt hR_ge_one hgt
    have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt_one
    set t := 1 / r
    have ht_pos : 0 < t := one_div_pos.mpr hr_pos
    have ht_lt_one : t < 1 := (div_lt_one hr_pos).mpr hr_gt_one
    set w := (1 - t) • u₀ + t • x
    have hwS : w ∈ S := hφ.1 hu₀ hx (by linarith) ht_pos.le (sub_add_cancel 1 t)
    have hw_ball : w ∈ Metric.closedBall u₀ 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, show w - u₀ = t • (x - u₀) by dsimp only [w]; module,
        norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact le_of_eq (one_div_mul_cancel hr_pos.ne')
    have hsc := hφ.2 hu₀ hx (by linarith) ht_pos.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, norm_sub_rev u₀ x] at hsc
    have hmul := mul_le_mul_of_nonneg_left ((isMinOn_iff.mp hz₁_min w ⟨hwS, hw_ball⟩).trans hsc)
      hr_pos.le
    have hsimp : r * ((1 - t) * φ u₀ + t * φ x - (1 - t) * t * (μ / 2 * r ^ 2)) =
        (r - 1) * φ u₀ + φ x - μ / 2 * r * (r - 1) := by dsimp only [t]; field_simp [hr_pos.ne']
    rw [hsimp] at hmul
    have hgap : φ u₀ - m₁ < μ / 2 * (r - 1) := by
      have h1 : 2 * (φ u₀ - m₁) / μ < r - 1 := by dsimp only [R] at hgt; linarith
      linarith [(div_lt_iff₀ hμ).mp h1]
    linarith [mul_pos hr_pos (sub_pos.mpr hgap)]
  -- Step 3: Minimize on compact `S ∩ closedBall u₀ R`, lift globally, and deduce uniqueness.
  let KR : Set E := S ∩ Metric.closedBall u₀ R
  have hu₀_KR : u₀ ∈ KR := ⟨hu₀, Metric.mem_closedBall_self (zero_lt_one.trans_le hR_ge_one).le⟩
  obtain ⟨xStar, hxStar_KR, hxStar_min_KR⟩ :=
    ((isCompact_closedBall u₀ R).inter_left hclosed).exists_isMinOn ⟨u₀, hu₀_KR⟩
      (hcont.mono Set.inter_subset_left)
  have hxStar_le_u₀ : φ xStar ≤ φ u₀ := isMinOn_iff.mp hxStar_min_KR u₀ hu₀_KR
  have hxStar_min : IsMinOn φ S xStar := isMinOn_iff.mpr fun x hx ↦ by
    rcases le_or_gt ‖x - u₀‖ R with hle | hgt
    · exact isMinOn_iff.mp hxStar_min_KR x
        ⟨hx, by simpa only [Metric.mem_closedBall, dist_eq_norm] using hle⟩
    · exact hxStar_le_u₀.trans (hcoerc x hx hgt).le
  refine ⟨xStar, ⟨hxStar_KR.1, hxStar_min⟩, fun y ⟨hyS, hy_min⟩ ↦ ?_⟩
  by_contra hy_ne
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid := (hφ.strictConvexOn hμ).2 hyS hxStar_KR.1 hy_ne h12 h12 hsum
  have hmin_mid := isMinOn_iff.mp hxStar_min ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xStar)
    (hφ.1 hyS hxStar_KR.1 h12.le h12.le hsum)
  simp only [smul_eq_mul] at hmid
  linarith [isMinOn_iff.mp hy_min xStar hxStar_KR.1]

/-- **Strongly convex equilibrium selection on `viSolSet K F`**: when `K` is closed, `F` is
continuous and monotone on `K` with `(viSolSet K F).Nonempty`, and `φ : E → ℝ` is continuous and
`μ`-strongly convex (`0 < μ`) on `K`, `φ` has a unique minimizer on `viSolSet K F`. -/
theorem existsUnique_isMinOn_viSolSet {K : Set E} (hclosed : IsClosed K) {F : E → E}
    (hF_cont : ContinuousOn F K) (hF_mono : IsMonotoneOperatorOn K F)
    (hne : (viSolSet K F).Nonempty) {μ : ℝ} (hμ : 0 < μ) {φ : E → ℝ}
    (hφ_cont : ContinuousOn φ K) (hφ : StrongConvexOn K μ φ) :
    ∃! xStar, xStar ∈ viSolSet K F ∧ IsMinOn φ (viSolSet K F) xStar :=
  existsUnique_isMinOn_of_closed_strongConvexOn hne (isClosed_viSolSet hclosed hF_cont) hμ
    (hφ_cont.mono viSolSet_subset)
    (strongConvexOn_of_subset viSolSet_subset
      (convex_viSolSet_of_isMonotoneOperatorOn hφ.1 hF_cont hF_mono) hφ)

/-- Unique solvability of `VI(viSolSet K F, g)` when `φ : E → ℝ` is `μ`-strongly convex (`0 < μ`) on
closed `K` with gradient `g` on `K` and `F` is continuous and monotone with nonempty `viSolSet K F`.
-/
theorem existsUnique_isVariationalInequalitySol_viSolSet_grad {K : Set E} (hclosed : IsClosed K)
    {F : E → E} (hF_cont : ContinuousOn F K) (hF_mono : IsMonotoneOperatorOn K F)
    (hne : (viSolSet K F).Nonempty) {μ : ℝ} (hμ : 0 < μ) {φ : E → ℝ} (hφ : StrongConvexOn K μ φ)
    {g : E → E} (hg : ∀ x ∈ K, HasGradientAt φ (g x) x) :
    ∃! xStar, IsVariationalInequalitySol (viSolSet K F) g xStar := by
  have hφ_cont : ContinuousOn φ K := fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt
  have hiff : ∀ x, (x ∈ viSolSet K F ∧ IsMinOn φ (viSolSet K F) x) ↔
      IsVariationalInequalitySol (viSolSet K F) g x := fun _ ↦
    mem_viSolSet_and_isMinOn_iff_isVariationalInequalitySol hφ.1 hF_cont hF_mono
      (strongConvexOn_zero.mp (hφ.mono hμ.le)) hg
  obtain ⟨xStar, hxStar, huniq⟩ :=
    existsUnique_isMinOn_viSolSet hclosed hF_cont hF_mono hne hμ hφ_cont hφ
  exact ⟨xStar, (hiff xStar).mp hxStar, fun y hy ↦ huniq y ((hiff y).mpr hy)⟩

end FiniteDimensionalSelection

end StrongConvexSelection

/-! ### Tikhonov Operator Regularization and Hierarchical Convergence -/

section TikhonovOperatorAndConvergence

section TikhonovOperatorDef

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Tikhonov-regularized operator `x ↦ F x + β • G x` combining a base operator `F : E → E` with a
regularizing operator `G : E → E` weighted by `β : ℝ`. -/
@[expose] def tikhonovOperator (F G : E → E) (β : ℝ) : E → E := fun x ↦ F x + β • G x

/-- Definitional equality for `GameTheory.tikhonovOperator`. -/
theorem tikhonovOperator_def (F G : E → E) (β : ℝ) :
    tikhonovOperator F G β = fun x ↦ F x + β • G x := rfl

@[simp, grind =]
theorem tikhonovOperator_apply (F G : E → E) (β : ℝ) (x : E) :
    tikhonovOperator F G β x = F x + β • G x := rfl

@[simp]
theorem tikhonovOperator_zero (F G : E → E) : tikhonovOperator F G 0 = F := by ext x; simp

end TikhonovOperatorDef

section GeneralInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `F` is monotone on `K`, `G` is `μ`-strongly monotone on `K`, and `0 ≤ β`, then
`tikhonovOperator F G β` is `(β * μ)`-strongly monotone on `K`. -/
theorem isStronglyMonotoneOperatorOn_tikhonovOperator {K : Set E} {F G : E → E} {μ β : ℝ}
    (hF : IsMonotoneOperatorOn K F) (hG : IsStronglyMonotoneOperatorOn K μ G) (hβ : 0 ≤ β) :
    IsStronglyMonotoneOperatorOn K (β * μ) (tikhonovOperator F G β) := by
  rw [isStronglyMonotoneOperatorOn_iff]; intro x hx y hy
  rw [show tikhonovOperator F G β x - tikhonovOperator F G β y = (F x - F y) + β • (G x - G y) by
    simp only [tikhonovOperator_apply, smul_sub]; abel, inner_add_left, real_inner_smul_left]
  linarith [isMonotoneOperatorOn_iff.mp hF x hx y hy,
    mul_le_mul_of_nonneg_left (isStronglyMonotoneOperatorOn_iff.mp hG x hx y hy) hβ]

/-- **Monotonicity-canceling inequality for Tikhonov regularization**: if `F` is monotone on `K`,
`xStar ∈ viSolSet K F`, `0 < β`, and `xβ` solves `VI(K, tikhonovOperator F G β)`, then
`0 ≤ inner ℝ (G xβ) (xStar - xβ)`. -/
theorem inner_reg_nonneg_of_tikhonov {K : Set E} {F G : E → E} (hF : IsMonotoneOperatorOn K F)
    {xStar : E} (hxStar : xStar ∈ viSolSet K F) {β : ℝ} (hβ : 0 < β) {xβ : E}
    (hxβ : IsVariationalInequalitySol K (tikhonovOperator F G β) xβ) :
    0 ≤ inner ℝ (G xβ) (xStar - xβ) := by
  rw [mem_viSolSet_iff] at hxStar
  have h₁ := hxStar.inner_nonneg hxβ.mem
  rw [show xβ - xStar = -(xStar - xβ) by abel, inner_neg_right] at h₁
  have hm := isMonotoneOperatorOn_iff.mp hF xStar hxStar.mem xβ hxβ.mem
  rw [inner_sub_left] at hm
  have hreg := hxβ.inner_nonneg hxStar.mem
  rw [tikhonovOperator_apply, inner_add_left, real_inner_smul_left] at hreg
  exact (mul_nonneg_iff_of_pos_left hβ).mp (by linarith)

/-- **Uniform Tikhonov trajectory bound**: if `F` is monotone on `K`, `G` is `μ`-strongly monotone
(`0 < μ`) on `K`, `xStar ∈ viSolSet K F`, `0 < β`, and `xβ` solves `VI(K, tikhonovOperator F G β)`,
then `‖xβ - xStar‖ ≤ ‖G xStar‖ / μ` independently of `β`. -/
theorem norm_sub_le_of_tikhonov {K : Set E} {F G : E → E} (hF : IsMonotoneOperatorOn K F)
    {μ : ℝ} (hμ : 0 < μ) (hG : IsStronglyMonotoneOperatorOn K μ G) {xStar : E}
    (hxStar : xStar ∈ viSolSet K F) {β : ℝ} (hβ : 0 < β) {xβ : E}
    (hxβ : IsVariationalInequalitySol K (tikhonovOperator F G β) xβ) :
    ‖xβ - xStar‖ ≤ ‖G xStar‖ / μ := by
  rcases eq_or_ne xβ xStar with rfl | hne
  · simpa only [sub_self, norm_zero] using div_nonneg (norm_nonneg _) hμ.le
  · have hreg := inner_reg_nonneg_of_tikhonov hF hxStar hβ hxβ
    rw [show xStar - xβ = -(xβ - xStar) by abel, inner_neg_right] at hreg
    have hstr := isStronglyMonotoneOperatorOn_iff.mp hG xβ hxβ.mem xStar
      (mem_viSolSet_iff.mp hxStar).mem
    rw [inner_sub_left] at hstr
    have hcs : -inner ℝ (G xStar) (xβ - xStar) ≤ ‖G xStar‖ * ‖xβ - xStar‖ := by
      simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-G xStar) (xβ - xStar)
    have hsq : (μ * ‖xβ - xStar‖) * ‖xβ - xStar‖ ≤ ‖G xStar‖ * ‖xβ - xStar‖ := by
      simpa only [sq, mul_assoc] using (show μ * ‖xβ - xStar‖ ^ 2 ≤ ‖G xStar‖ * ‖xβ - xStar‖ by
        linarith)
    have hmul := le_of_mul_le_mul_right hsq (norm_sub_pos_iff.mpr hne)
    rwa [le_div_iff₀ hμ, mul_comm]

end GeneralInnerProduct

section FiniteDimensionalTikhonov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Unique solvability of Tikhonov-regularized VIs**: on a nonempty closed convex subset `K` of a
finite-dimensional real inner product space `E`, if `F` is continuous and monotone on `K`, `G` is
continuous and `μ`-strongly monotone (`0 < μ`) on `K`, and `0 < β`, then
`VI(K, tikhonovOperator F G β)` admits a unique solution. -/
theorem existsUnique_isVariationalInequalitySol_tikhonovOperator {K : Set E} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {F : E → E} (hF_cont : ContinuousOn F K)
    (hF_mono : IsMonotoneOperatorOn K F) {μ : ℝ} (hμ : 0 < μ) {G : E → E}
    (hG_cont : ContinuousOn G K) (hG_strong : IsStronglyMonotoneOperatorOn K μ G) {β : ℝ}
    (hβ : 0 < β) : ∃! xβ, IsVariationalInequalitySol K (tikhonovOperator F G β) xβ :=
  existsUnique_isVariationalInequalitySol_of_continuousOn_stronglyMonotone hne hclosed hconv
    (mul_pos hβ hμ) (hF_cont.add (continuousOn_const.smul hG_cont))
    (isStronglyMonotoneOperatorOn_tikhonovOperator hF_mono hG_strong hβ.le)

/-- **Unique solvability of the hierarchical selection VI**: on a closed convex subset `K` of a
finite-dimensional real inner product space `E`, if `F` is continuous and monotone on `K` with
`(viSolSet K F).Nonempty` and `G` is continuous and `μ`-strongly monotone (`0 < μ`) on `K`, then
`VI(viSolSet K F, G)` admits a unique solution. -/
theorem existsUnique_isVariationalInequalitySol_viSolSet {K : Set E} (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {F : E → E} (hF_cont : ContinuousOn F K)
    (hF_mono : IsMonotoneOperatorOn K F) (hne : (viSolSet K F).Nonempty) {μ : ℝ} (hμ : 0 < μ)
    {G : E → E} (hG_cont : ContinuousOn G K) (hG_strong : IsStronglyMonotoneOperatorOn K μ G) :
    ∃! xStar, IsVariationalInequalitySol (viSolSet K F) G xStar :=
  existsUnique_isVariationalInequalitySol_of_continuousOn_stronglyMonotone hne
    (isClosed_viSolSet hclosed hF_cont)
    (convex_viSolSet_of_isMonotoneOperatorOn hconv hF_cont hF_mono) hμ
    (hG_cont.mono viSolSet_subset)
    (isStronglyMonotoneOperatorOn_iff.mpr fun x hx y hy ↦
      isStronglyMonotoneOperatorOn_iff.mp hG_strong x (viSolSet_subset hx) y (viSolSet_subset hy))

/-- **Hierarchical convergence of Tikhonov regularization**: on a closed subset `K` of a
finite-dimensional real inner product space `E`, if `F` is continuous and monotone on `K`, `G` is
continuous and `μ`-strongly monotone (`0 < μ`) on `K`, `xStar` solves `VI(viSolSet K F, G)`, and
`xReg β` eventually solves `VI(K, tikhonovOperator F G β)` as `β → 0⁺`, then
`Tendsto xReg (𝓝[>] 0) (𝓝 xStar)`. -/
theorem tendsto_of_isVariationalInequalitySol_tikhonovOperator {K : Set E} (hclosed : IsClosed K)
    {F : E → E} (hF_cont : ContinuousOn F K) (hF_mono : IsMonotoneOperatorOn K F) {μ : ℝ}
    (hμ : 0 < μ) {G : E → E} (hG_cont : ContinuousOn G K)
    (hG_strong : IsStronglyMonotoneOperatorOn K μ G) {xStar : E}
    (hxStar : IsVariationalInequalitySol (viSolSet K F) G xStar) {xReg : ℝ → E}
    (hsol : ∀ᶠ β in 𝓝[>] 0, IsVariationalInequalitySol K (tikhonovOperator F G β) (xReg β)) :
    Tendsto xReg (𝓝[>] 0) (𝓝 xStar) := by
  -- Step 1: Uniform trajectory bound localizes `xReg β` eventually into a compact subset `C ⊆ K`.
  let C : Set E := K ∩ Metric.closedBall xStar (‖G xStar‖ / μ)
  have hmem_C : ∀ᶠ β in 𝓝[>] 0, xReg β ∈ C := by
    filter_upwards [hsol, self_mem_nhdsWithin] with β hβ_sol hβ_pos
    exact ⟨hβ_sol.mem, (Metric.mem_closedBall.mpr <| by
      simpa only [dist_eq_norm] using
        norm_sub_le_of_tikhonov hF_mono hμ hG_strong hxStar.mem hβ_pos hβ_sol)⟩
  refine ((isCompact_closedBall xStar _).inter_left hclosed).tendsto_nhds_of_unique_mapClusterPt
    hmem_C fun y hyC hcl ↦ ?_
  -- Step 2: Every cluster point `y ∈ C` solves both `VI(K, F)` and `VI(viSolSet K F, G)`.
  let l : Filter ℝ := (𝓝[>] 0) ⊓ Filter.comap xReg (𝓝 y)
  have hne_map : (Filter.map xReg l).NeBot := by
    rw [show Filter.map xReg l = Filter.map xReg (𝓝[>] 0) ⊓ 𝓝 y from
      Filter.push_pull xReg (𝓝[>] 0) (𝓝 y), inf_comm]; exact hcl.neBot
  have hl_ne : l.NeBot := hne_map.of_map
  have hl_pos : ∀ᶠ β in l, (0 : ℝ) < β := Eventually.filter_mono inf_le_left self_mem_nhdsWithin
  have hl_sol : ∀ᶠ β in l, IsVariationalInequalitySol K (tikhonovOperator F G β) (xReg β) :=
    Eventually.filter_mono inf_le_left hsol
  have hl_β : Tendsto (fun β : ℝ ↦ β) l (𝓝 0) :=
    (tendsto_nhdsWithin_iff.mp tendsto_id).1.mono_left inf_le_left
  have hl_x : Tendsto xReg l (𝓝 y) := tendsto_comap.mono_left inf_le_right
  have hl_xK : Tendsto xReg l (𝓝[K] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl_x, hl_sol.mono fun _ h ↦ h.mem⟩
  have hl_F : Tendsto (fun β ↦ F (xReg β)) l (𝓝 (F y)) := (hF_cont y hyC.1).tendsto.comp hl_xK
  have hl_G : Tendsto (fun β ↦ G (xReg β)) l (𝓝 (G y)) := (hG_cont y hyC.1).tendsto.comp hl_xK
  have hy_sol : y ∈ viSolSet K F := by
    rw [mem_viSolSet_iff, isVariationalInequalitySol_iff]; refine ⟨hyC.1, fun z hzK ↦ ?_⟩
    have hl_op : Tendsto (fun β ↦ tikhonovOperator F G β (xReg β)) l (𝓝 (F y)) := by
      simpa only [tikhonovOperator_apply, zero_smul, add_zero] using hl_F.add (hl_β.smul hl_G)
    refine ge_of_tendsto (hl_op.inner (tendsto_const_nhds.sub hl_x)) ?_
    filter_upwards [hl_sol] with _ hβ_sol; exact hβ_sol.inner_nonneg hzK
  have hy_hier : IsVariationalInequalitySol (viSolSet K F) G y := by
    rw [isVariationalInequalitySol_iff]; refine ⟨hy_sol, fun w hw ↦ ?_⟩
    refine ge_of_tendsto (hl_G.inner (tendsto_const_nhds.sub hl_x)) ?_
    filter_upwards [hl_pos, hl_sol] with β hβ_pos hβ_sol
    exact inner_reg_nonneg_of_tikhonov hF_mono hw hβ_pos hβ_sol
  -- Step 3: Strict monotonicity of `G` on `viSolSet K F` forces `y = xStar`.
  have hG_strict : IsStrictlyMonotoneOperatorOn (viSolSet K F) G :=
    isStrictlyMonotoneOperatorOn_iff.mpr fun u hu v hv huv ↦
      isStrictlyMonotoneOperatorOn_iff.mp (hG_strong.isStrictlyMonotoneOperatorOn hμ)
        u (viSolSet_subset hu) v (viSolSet_subset hv) huv
  exact eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn hG_strict hy_hier hxStar

/-- **Gradient-potential specialization of Tikhonov convergence**: when `φ : E → ℝ` is `μ`-strongly
convex (`0 < μ`) on closed `K` with continuous gradient `G` on `K`, `F` is continuous and monotone
on `K`, and `xStar ∈ viSolSet K F` minimizes `φ` on `viSolSet K F`, any trajectory `xReg β`
eventually solving `VI(K, tikhonovOperator F G β)` converges to `xStar` as `β → 0⁺`. -/
theorem tendsto_of_isVariationalInequalitySol_tikhonov_grad {K : Set E} (hclosed : IsClosed K)
    {F : E → E} (hF_cont : ContinuousOn F K) (hF_mono : IsMonotoneOperatorOn K F) {μ : ℝ}
    (hμ : 0 < μ) {φ : E → ℝ} (hφ : StrongConvexOn K μ φ) {G : E → E} (hG_cont : ContinuousOn G K)
    (hg : ∀ x ∈ K, HasGradientAt φ (G x) x) {xStar : E} (hxStar_mem : xStar ∈ viSolSet K F)
    (hxStar_min : IsMinOn φ (viSolSet K F) xStar) {xReg : ℝ → E}
    (hsol : ∀ᶠ β in 𝓝[>] 0, IsVariationalInequalitySol K (tikhonovOperator F G β) (xReg β)) :
    Tendsto xReg (𝓝[>] 0) (𝓝 xStar) :=
  tendsto_of_isVariationalInequalitySol_tikhonovOperator hclosed hF_cont hF_mono hμ hG_cont
    (isStronglyMonotoneOperatorOn_grad_of_strongConvexOn hφ hg)
    ((isMinOn_viSolSet_iff_isVariationalInequalitySol hφ.1 hF_cont hF_mono
      (strongConvexOn_zero.mp (hφ.mono hμ.le)) hg hxStar_mem).mp hxStar_min) hsol

/-- Combined existence, uniqueness, and Tikhonov convergence to the unique minimizer of a
`μ`-strongly convex potential `φ` with continuous gradient `G` over a nonempty `viSolSet K F`. -/
theorem existsUnique_isMinOn_viSolSet_and_tendsto_tikhonov_grad {K : Set E} (hclosed : IsClosed K)
    {F : E → E} (hF_cont : ContinuousOn F K) (hF_mono : IsMonotoneOperatorOn K F)
    (hne : (viSolSet K F).Nonempty) {μ : ℝ} (hμ : 0 < μ) {φ : E → ℝ} (hφ : StrongConvexOn K μ φ)
    {G : E → E} (hG_cont : ContinuousOn G K) (hg : ∀ x ∈ K, HasGradientAt φ (G x) x)
    {xReg : ℝ → E}
    (hsol : ∀ᶠ β in 𝓝[>] 0, IsVariationalInequalitySol K (tikhonovOperator F G β) (xReg β)) :
    ∃! xStar, xStar ∈ viSolSet K F ∧ IsMinOn φ (viSolSet K F) xStar ∧
      Tendsto xReg (𝓝[>] 0) (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hx_mem, hx_min⟩, huniq⟩ := existsUnique_isMinOn_viSolSet hclosed hF_cont hF_mono
    hne hμ (fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt) hφ
  exact ⟨xStar, ⟨hx_mem, hx_min,
    tendsto_of_isVariationalInequalitySol_tikhonov_grad hclosed hF_cont hF_mono hμ hφ hG_cont hg
      hx_mem hx_min hsol⟩, fun y ⟨hy_mem, hy_min, _⟩ ↦ huniq y ⟨hy_mem, hy_min⟩⟩

end FiniteDimensionalTikhonov

end TikhonovOperatorAndConvergence

/-! ### Quantitative $O(\beta)$ Rate for Interior Symmetric PSD Affine Operators -/

section TikhonovLinearRate

section GeneralStationarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Interior stationarity for variational inequalities**: if `x` solves `VI(K, H)` and `K`
contains an open ball `Metric.ball x r` with `0 < r`, then `H x = 0`. -/
theorem apply_eq_zero_of_isVariationalInequalitySol_of_ball_subset {K : Set E} {H : E → E} {x : E}
    (hx : IsVariationalInequalitySol K H x) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x r ⊆ K) : H x = 0 := by
  by_contra hne
  have hnorm : 0 < ‖H x‖ := norm_pos_iff.mpr hne
  set t := r / (2 * ‖H x‖)
  have ht_pos : 0 < t := div_pos hr (mul_pos two_pos hnorm)
  have hz_ball : x - t • H x ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, show x - t • H x - x = -(t • H x) by abel, norm_neg,
      norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hmul : t * ‖H x‖ = r / 2 := by dsimp only [t]; field_simp [hnorm.ne']
    linarith
  have hvi := hx.inner_nonneg (hball hz_ball)
  rw [show x - t • H x - x = -(t • H x) by abel, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hvi
  linarith [mul_pos ht_pos (sq_pos_of_pos hnorm)]

/-- Every affine operator `x ↦ L x + q` associated with a positive-semidefinite continuous linear
map `L : E →L[ℝ] E` (`∀ v, 0 ≤ inner ℝ (L v) v`) is monotone on any subset `K : Set E`. -/
theorem isMonotoneOperatorOn_affine_of_psd (K : Set E) (L : E →L[ℝ] E) (q : E)
    (hpsd : ∀ v : E, 0 ≤ inner ℝ (L v) v) : IsMonotoneOperatorOn K (fun x ↦ L x + q) :=
  isMonotoneOperatorOn_iff.mpr fun x _ y _ ↦ by
    rw [show (L x + q) - (L y + q) = L (x - y) by rw [map_sub]; abel]; exact hpsd (x - y)

private lemma map_eq_zero_of_inner_self_eq_zero_of_symm_psd {L : E →L[ℝ] E}
    (hsymm : ∀ u v : E, inner ℝ (L u) v = inner ℝ u (L v))
    (hpsd : ∀ v : E, 0 ≤ inner ℝ (L v) v) {w : E} (hw0 : inner ℝ (L w) w = 0) : L w = 0 := by
  have hden : 0 < ‖L‖ + 1 := by linarith [norm_nonneg L]
  set t : ℝ := 1 / (‖L‖ + 1)
  have hval := hpsd (w - t • L w)
  have hexp : inner ℝ (L (w - t • L w)) (w - t • L w) =
      inner ℝ (L w) w - 2 * t * ‖L w‖ ^ 2 + t ^ 2 * inner ℝ (L (L w)) (L w) := by
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      hsymm (L w) w, real_inner_self_eq_norm_sq]; ring
  rw [hexp, hw0] at hval
  have hcs : inner ℝ (L (L w)) (L w) ≤ ‖L‖ * ‖L w‖ ^ 2 :=
    (real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_right (L.le_opNorm (L w)) (norm_nonneg _)).trans_eq (by ring)
  have hmul : 0 ≤ (-2 * t + t ^ 2 * ‖L‖) * ‖L w‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg t)]
  have hcoef_neg : -2 * t + t ^ 2 * ‖L‖ < 0 := by
    rw [show -2 * t + t ^ 2 * ‖L‖ = -(‖L‖ + 2) / (‖L‖ + 1) ^ 2 by
      dsimp only [t]; field_simp [hden.ne']; ring]
    exact div_neg_of_neg_of_pos (by linarith [norm_nonneg L]) (sq_pos_of_pos hden)
  have hsq_le : ‖L w‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖L w‖]
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (L w)])

private lemma inner_ker_eq_zero_of_ball_subset {K : Set E} {L : E →L[ℝ] E} {q : E} {G : E → E}
    {xStar : E} (hxStar : IsVariationalInequalitySol (viSolSet K (fun x ↦ L x + q)) G xStar)
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball xStar r ⊆ K) {u : E}
    (huN : u ∈ LinearMap.ker L.toLinearMap) : inner ℝ (G xStar) u = 0 := by
  let F : E → E := fun x ↦ L x + q
  have hFxStar : F xStar = 0 :=
    apply_eq_zero_of_isVariationalInequalitySol_of_ball_subset
      (mem_viSolSet_iff.mp hxStar.mem) hr hball
  have hF_eq : ∀ x : E, F x = L (x - xStar) := fun x ↦ by
    calc L x + q = (L x + q) - F xStar := by rw [hFxStar, sub_zero]
      _ = L (x - xStar) := by dsimp only [F]; rw [map_sub]; abel
  have hden : 0 < ‖u‖ + 1 := by linarith [norm_nonneg u]
  set t := r / (2 * (‖u‖ + 1))
  have ht_pos : 0 < t := div_pos hr (mul_pos two_pos hden)
  have hmem_pm : ∀ s : ℝ, |s| = 1 → xStar + (s * t) • u ∈ viSolSet K F := fun s hs ↦ by
    have h_in_K : xStar + (s * t) • u ∈ K := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_mul, hs, one_mul, abs_of_pos ht_pos]
      have hlt : t * ‖u‖ < t * (‖u‖ + 1) := mul_lt_mul_of_pos_left (by linarith) ht_pos
      have heq : t * (‖u‖ + 1) = r / 2 := by dsimp only [t]; field_simp [hden.ne']
      linarith
    rw [mem_viSolSet_iff, isVariationalInequalitySol_iff]; refine ⟨h_in_K, fun _ _ ↦ ?_⟩
    have hLu : L u = 0 := huN
    rw [hF_eq, add_sub_cancel_left, map_smul, hLu, smul_zero, inner_zero_left]
  have h_plus := hxStar.inner_nonneg (hmem_pm 1 (by norm_num))
  have h_minus := hxStar.inner_nonneg (hmem_pm (-1) (by norm_num))
  rw [one_mul, add_sub_cancel_left, real_inner_smul_right] at h_plus
  rw [neg_one_mul, add_sub_cancel_left, neg_smul, inner_neg_right, real_inner_smul_right] at h_minus
  have hge := (mul_nonneg_iff_of_pos_left ht_pos).mp h_plus
  have hle := (mul_nonneg_iff_of_pos_left ht_pos).mp
    (show 0 ≤ t * (-inner ℝ (G xStar) u) by linarith)
  linarith

end GeneralStationarity

section FiniteDimensionalSymmPSD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Positive minimum Rayleigh quotient on `(ker L)ᗮ`**: for any symmetric positive-semidefinite
continuous linear operator `L : E →L[ℝ] E` on a finite-dimensional real inner product space `E`,
there exists `lam > 0` such that `lam * ‖w‖ ^ 2 ≤ inner ℝ (L w) w` for every
`w ∈ (LinearMap.ker L.toLinearMap)ᗮ` (taking `lam = 1` when `(ker L)ᗮ = ⊥`). -/
theorem exists_pos_rayleigh_orthogonal_ker_of_symm_psd (L : E →L[ℝ] E)
    (hsymm : ∀ u v : E, inner ℝ (L u) v = inner ℝ u (L v))
    (hpsd : ∀ v : E, 0 ≤ inner ℝ (L v) v) :
    ∃ lam > 0, ∀ w ∈ (LinearMap.ker L.toLinearMap)ᗮ, lam * ‖w‖ ^ 2 ≤ inner ℝ (L w) w := by
  let N : Submodule ℝ E := LinearMap.ker L.toLinearMap
  let W : Submodule ℝ E := Nᗮ
  have hw_pos : ∀ w ∈ W, w ≠ 0 → 0 < inner ℝ (L w) w := fun w hwW hw_ne ↦ by
    rcases eq_or_lt_of_le (hpsd w) with hzero | hpos
    · have hwN : w ∈ N := map_eq_zero_of_inner_self_eq_zero_of_symm_psd hsymm hpsd hzero.symm
      exact absurd (inner_self_eq_zero.mp (hwW w hwN)) hw_ne
    · exact hpos
  let S : Set E := (W : Set E) ∩ Metric.sphere 0 1
  by_cases hS : S.Nonempty
  · have hq_cont : Continuous (fun w : E ↦ inner ℝ (L w) w) := L.continuous.inner continuous_id
    obtain ⟨w₀, hw₀S, hw₀_min⟩ :=
      ((isCompact_sphere (0 : E) 1).inter_left W.isClosed_of_finiteDimensional).exists_isMinOn hS
        hq_cont.continuousOn
    have hw₀_norm : ‖w₀‖ = 1 := by simpa using hw₀S.2
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by simp [h0] at hw₀_norm
    refine ⟨inner ℝ (L w₀) w₀, hw_pos w₀ hw₀S.1 hw₀_ne, fun w hwW ↦ ?_⟩
    rcases eq_or_ne w 0 with rfl | hw_ne
    · simp
    · have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      set e := (‖w‖⁻¹) • w
      have heS : e ∈ S := ⟨W.smul_mem ‖w‖⁻¹ hwW, by
        simp only [e, mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hw_norm_pos.le), inv_mul_cancel₀ hw_norm_pos.ne']⟩
      have hmin : inner ℝ (L w₀) w₀ ≤ (‖w‖ ^ 2)⁻¹ * inner ℝ (L w) w := by
        simpa only [e, map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
          inv_pow] using isMinOn_iff.mp hw₀_min e heS
      have hw2_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_norm_pos
      exact (mul_le_mul_of_nonneg_right hmin hw2_pos.le).trans_eq (by field_simp [hw2_pos.ne'])
  · refine ⟨1, one_pos, fun w hwW ↦ ?_⟩
    have hw0 : w = 0 := by
      by_contra hw_ne
      have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      exact hS ⟨(‖w‖⁻¹) • w, W.smul_mem ‖w‖⁻¹ hwW, by
        simp only [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hw_norm_pos.le), inv_mul_cancel₀ hw_norm_pos.ne']⟩
    simp [hw0]

private lemma norm_dW_and_lt_half_of_rayleigh_bound {lam μ g r β a b : ℝ} (hlam : 0 < lam)
    (hμ : 0 < μ) (hg : 0 ≤ g) (hr : 0 < r) (hβ : 0 < β) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcomb : lam * a ^ 2 + β * (μ * b ^ 2) ≤ β * (g * a)) :
    a ≤ (g / lam) * β ∧ (β ≤ (r / 2) ^ 2 * (μ * lam) / (g ^ 2 + 1) → b < r / 2) := by
  have ha_bound : a ≤ (g / lam) * β := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · exact mul_nonneg (div_nonneg hg hlam.le) hβ.le
    · have hsq : (lam * a) * a ≤ (β * g) * a := by
        nlinarith [mul_nonneg hβ.le (mul_nonneg hμ.le (sq_nonneg b))]
      have hle := le_of_mul_le_mul_right hsq ha_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam]; linarith
  refine ⟨ha_bound, fun hβ_le ↦ ?_⟩
  have hg2_pos : 0 < g ^ 2 + 1 := by positivity
  have hμb : μ * b ^ 2 ≤ (g ^ 2 / lam) * β := by
    have hga : g * a ≤ (g ^ 2 / lam) * β :=
      (mul_le_mul_of_nonneg_left ha_bound hg).trans_eq (by ring)
    exact le_of_mul_le_mul_left
      (by linarith [mul_nonneg hlam.le (sq_nonneg a), mul_le_mul_of_nonneg_left hga hβ.le]) hβ
  have hb_sq_lt : b ^ 2 < (r / 2) ^ 2 := by
    have hb_sq_le : b ^ 2 ≤ (g ^ 2 / (μ * lam)) * β := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hμ hlam)]
      have hm := mul_le_mul_of_nonneg_right hμb hlam.le
      rw [show (g ^ 2 / lam) * β * lam = g ^ 2 * β by field_simp [hlam.ne']] at hm; linarith
    have hstep := hb_sq_le.trans (mul_le_mul_of_nonneg_left hβ_le (by positivity))
    rw [show (g ^ 2 / (μ * lam)) * ((r / 2) ^ 2 * (μ * lam) / (g ^ 2 + 1)) =
        (r / 2) ^ 2 * (g ^ 2 / (g ^ 2 + 1)) by field_simp [hμ.ne', hlam.ne', hg2_pos.ne']] at hstep
    have hfrac : g ^ 2 / (g ^ 2 + 1) < 1 := (div_lt_one hg2_pos).mpr (by linarith)
    nlinarith [sq_pos_of_pos (half_pos hr)]
  nlinarith [half_pos hr]

/-- **Global $O(\beta)$ Tikhonov error bound for interior symmetric PSD affine VIs**: on a
finite-dimensional real inner product space `E`, suppose `F x = L x + q` with `L : E →L[ℝ] E`
symmetric and positive-semidefinite, `G : E → E` is `μ`-strongly monotone (`0 < μ`) and
`L_G`-Lipschitz on `K`, and `xStar` solves `VI(viSolSet K F, G)` with `Metric.ball xStar r ⊆ K`
(`0 < r`). Then there exists `M > 0` such that `‖xβ - xStar‖ ≤ M * β` for every `0 < β` and every
`xβ` solving `VI(K, tikhonovOperator F G β)`. -/
theorem exists_norm_tikhonov_sub_le_mul_beta_of_symm_psd {K : Set E} (L : E →L[ℝ] E) (q : E)
    (hL_symm : ∀ u v : E, inner ℝ (L u) v = inner ℝ u (L v))
    (hL_psd : ∀ v : E, 0 ≤ inner ℝ (L v) v) {G : E → E} {μ L_G : ℝ} (hμ : 0 < μ)
    (hG_strong : IsStronglyMonotoneOperatorOn K μ G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L_G * ‖x - y‖) {xStar : E}
    (hxStar : IsVariationalInequalitySol (viSolSet K (fun x ↦ L x + q)) G xStar) {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball xStar r ⊆ K) :
    ∃ M > 0, ∀ β > 0, ∀ xβ,
      IsVariationalInequalitySol K (tikhonovOperator (fun x ↦ L x + q) G β) xβ →
        ‖xβ - xStar‖ ≤ M * β := by
  -- Step 1: Interior stationarity at `xStar`, kernel orthogonality, and Rayleigh bound.
  let F : E → E := fun x ↦ L x + q
  have hF_mono : IsMonotoneOperatorOn K F := isMonotoneOperatorOn_affine_of_psd K L q hL_psd
  have hxStar_sol : xStar ∈ viSolSet K F := hxStar.mem
  have hxStar_K : xStar ∈ K := (mem_viSolSet_iff.mp hxStar_sol).mem
  have hFxStar : F xStar = 0 :=
    apply_eq_zero_of_isVariationalInequalitySol_of_ball_subset
      (mem_viSolSet_iff.mp hxStar_sol) hr hball
  have hF_eq : ∀ x : E, L x + q = L (x - xStar) := fun x ↦ by
    calc L x + q = (L x + q) - F xStar := by rw [hFxStar, sub_zero]
      _ = L (x - xStar) := by dsimp only [F]; rw [map_sub]; abel
  let N : Submodule ℝ E := LinearMap.ker L.toLinearMap
  have hG_orth_N : ∀ u ∈ N, inner ℝ (G xStar) u = 0 :=
    fun _ huN ↦ inner_ker_eq_zero_of_ball_subset hxStar hr hball huN
  obtain ⟨lam, hlam_pos, hlam⟩ := exists_pos_rayleigh_orthogonal_ker_of_symm_psd L hL_symm hL_psd
  let L' : ℝ := max L_G 1
  have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right L_G 1)
  let β₀ : ℝ := (r / 2) ^ 2 * (μ * lam) / (‖G xStar‖ ^ 2 + 1)
  have hβ₀_pos : 0 < β₀ :=
    div_pos (mul_pos (sq_pos_of_pos (half_pos hr)) (mul_pos hμ hlam_pos)) (by positivity)
  let M : ℝ := max (L' * ‖G xStar‖ / (μ * lam)) (‖G xStar‖ / (μ * β₀)) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos
    (le_max_of_le_left (div_nonneg (mul_nonneg hL'_pos.le (norm_nonneg _))
      (mul_pos hμ hlam_pos).le)) one_pos
  refine ⟨M, hM_pos, fun β hβ xβ hxβ ↦ ?_⟩
  -- Step 2: Decompose `d = dN + dW` and combine the Rayleigh and strong-monotonicity estimates.
  set d := xβ - xStar
  obtain ⟨dN, hdN, dW, hdW, hd_sum⟩ := N.exists_add_mem_mem_orthogonal d
  have hLdN : L dN = 0 := hdN
  have hLd_rayleigh : lam * ‖dW‖ ^ 2 ≤ inner ℝ (L d) d := by
    have horth : inner ℝ (L dW) dN = 0 := by rw [hL_symm, hLdN, inner_zero_right]
    have hLd_eq : L d = L dW := by rw [hd_sum, map_add, hLdN, zero_add]
    calc lam * ‖dW‖ ^ 2 ≤ inner ℝ (L dW) dW := hlam dW hdW
      _ = inner ℝ (L dW) dN + inner ℝ (L dW) dW := by rw [horth, zero_add]
      _ = inner ℝ (L d) d := by rw [hLd_eq, hd_sum, inner_add_right]
  have htest_xStar := hxβ.inner_nonneg hxStar_K
  rw [tikhonovOperator_apply, hF_eq xβ, show xStar - xβ = -d by dsimp only [d]; abel,
    inner_neg_right, inner_add_left, real_inner_smul_left] at htest_xStar
  have hG_str_d : μ * ‖d‖ ^ 2 ≤ inner ℝ (G xβ - G xStar) d :=
    isStronglyMonotoneOperatorOn_iff.mp hG_strong xβ hxβ.mem xStar hxStar_K
  have hcomb : lam * ‖dW‖ ^ 2 + β * (μ * ‖d‖ ^ 2) ≤ β * (‖G xStar‖ * ‖dW‖) := by
    have hGxStar_d : inner ℝ (G xStar) d = inner ℝ (G xStar) dW := by
      rw [hd_sum, inner_add_right, hG_orth_N dN hdN, zero_add]
    have hcs : -(‖G xStar‖ * ‖dW‖) ≤ inner ℝ (G xStar) dW := by
      have h := real_inner_le_norm (-G xStar) dW
      rw [inner_neg_left, norm_neg] at h; exact neg_le.mp h
    have hGβ_d : μ * ‖d‖ ^ 2 - ‖G xStar‖ * ‖dW‖ ≤ inner ℝ (G xβ) d := by
      rw [show inner ℝ (G xβ) d = inner ℝ (G xβ - G xStar) d + inner ℝ (G xStar) d by
        rw [inner_sub_left]; ring, hGxStar_d]; linarith
    linarith [mul_le_mul_of_nonneg_left hGβ_d hβ.le]
  obtain ⟨hdW_bound, hlt_half_of_le⟩ := norm_dW_and_lt_half_of_rayleigh_bound hlam_pos hμ
    (norm_nonneg _) hr hβ (norm_nonneg _) (norm_nonneg _) hcomb
  rcases le_or_gt β β₀ with hβ_le | hβ_gt
  · -- Step 3: Small-`β` regime (`β ≤ β₀`): interior stationarity at `xβ` gives `O(β)` error.
    have hd_lt_half : ‖d‖ < r / 2 := hlt_half_of_le hβ_le
    have hball_xβ : Metric.ball xβ (r / 2) ⊆ K := fun z hz ↦ hball <| by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      rw [show z - xStar = (z - xβ) + d by dsimp only [d]; abel]
      linarith [norm_add_le (z - xβ) d]
    have hstat : tikhonovOperator F G β xβ = 0 :=
      apply_eq_zero_of_isVariationalInequalitySol_of_ball_subset hxβ (half_pos hr) hball_xβ
    rw [tikhonovOperator_apply, show F xβ = L (xβ - xStar) from hF_eq xβ] at hstat
    have hGβ_orth_dN : inner ℝ (G xβ) dN = 0 := by
      have h0 : inner ℝ (L d + β • G xβ) dN = 0 := by rw [hstat, inner_zero_left]
      rw [inner_add_left, hL_symm d dN, hLdN, inner_zero_right, zero_add,
        real_inner_smul_left] at h0
      exact (mul_eq_zero.mp h0).resolve_left hβ.ne'
    have hdiff_dW : inner ℝ (G xβ - G xStar) d = inner ℝ (G xβ - G xStar) dW := by
      rw [hd_sum, inner_add_right, inner_sub_left, hGβ_orth_dN, hG_orth_N dN hdN, sub_zero,
        zero_add]
    have hlip_d : ‖G xβ - G xStar‖ ≤ L' * ‖d‖ :=
      (hlip xβ hxβ.mem xStar hxStar_K).trans
        (mul_le_mul_of_nonneg_right (le_max_left L_G 1) (norm_nonneg _))
    have hd_le_dW : ‖d‖ ≤ (L' / μ) * ‖dW‖ := by
      rcases eq_or_ne d 0 with hd0 | hd_ne
      · rw [hd0, norm_zero]; exact mul_nonneg (div_nonneg hL'_pos.le hμ.le) (norm_nonneg _)
      · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
        have hcs : inner ℝ (G xβ - G xStar) dW ≤ (L' * ‖dW‖) * ‖d‖ :=
          (real_inner_le_norm _ _).trans <|
            (mul_le_mul_of_nonneg_right hlip_d (norm_nonneg _)).trans_eq (by ring)
        have hsq : (μ * ‖d‖) * ‖d‖ ≤ (L' * ‖dW‖) * ‖d‖ := by rw [hdiff_dW] at hG_str_d; nlinarith
        have hle := le_of_mul_le_mul_right hsq hd_pos
        rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith
    have hd_le_small : ‖d‖ ≤ (L' * ‖G xStar‖ / (μ * lam)) * β :=
      (hd_le_dW.trans (mul_le_mul_of_nonneg_left hdW_bound (div_nonneg hL'_pos.le hμ.le))).trans_eq
        (by ring)
    exact hd_le_small.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) hβ.le)
  · -- Step 4: Large-`β` regime (`β > β₀`): scale the uniform trajectory bound by `β / β₀`.
    have hd_unif : ‖d‖ ≤ ‖G xStar‖ / μ :=
      norm_sub_le_of_tikhonov hF_mono hμ hG_strong hxStar_sol hβ hxβ
    have h_large : ‖d‖ ≤ (‖G xStar‖ / (μ * β₀)) * β := by
      have h1 : (1 : ℝ) ≤ β / β₀ := (one_le_div hβ₀_pos).mpr hβ_gt.le
      calc ‖d‖ ≤ (‖G xStar‖ / μ) * 1 := by rw [mul_one]; exact hd_unif
        _ ≤ (‖G xStar‖ / μ) * (β / β₀) :=
            mul_le_mul_of_nonneg_left h1 (div_nonneg (norm_nonneg _) hμ.le)
        _ = (‖G xStar‖ / (μ * β₀)) * β := by ring
    exact h_large.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) hβ.le)

/-- `LipschitzOnWith` specialization of `exists_norm_tikhonov_sub_le_mul_beta_of_symm_psd`. -/
theorem exists_norm_tikhonov_sub_le_mul_beta_of_lipschitzOnWith {K : Set E} (L : E →L[ℝ] E)
    (q : E) (hL_symm : ∀ u v : E, inner ℝ (L u) v = inner ℝ u (L v))
    (hL_psd : ∀ v : E, 0 ≤ inner ℝ (L v) v) {G : E → E} {μ : ℝ} {LG : ℝ≥0} (hμ : 0 < μ)
    (hG_strong : IsStronglyMonotoneOperatorOn K μ G) (hlip : LipschitzOnWith LG G K) {xStar : E}
    (hxStar : IsVariationalInequalitySol (viSolSet K (fun x ↦ L x + q)) G xStar) {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball xStar r ⊆ K) :
    ∃ M > 0, ∀ β > 0, ∀ xβ,
      IsVariationalInequalitySol K (tikhonovOperator (fun x ↦ L x + q) G β) xβ →
        ‖xβ - xStar‖ ≤ M * β :=
  exists_norm_tikhonov_sub_le_mul_beta_of_symm_psd L q hL_symm hL_psd hμ hG_strong
    (fun x hx y hy ↦ by
      simpa only [dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.mp hlip) x hx y hy)
    hxStar hr hball

end FiniteDimensionalSymmPSD

end TikhonovLinearRate

/-! ### Sharpness Witnesses for Tikhonov Convergence Rates and Spectral Constants -/

section TikhonovSharpnessWitnesses

/-- Degenerate $C^1$ monotone scalar operator `x ↦ (max 0 (x - 1)) ^ 2` on `ℝ`. -/
@[expose] def hingeQuad (x : ℝ) : ℝ := (max 0 (x - 1)) ^ 2

/-- Definitional equality for `GameTheory.hingeQuad`. -/
theorem hingeQuad_def (x : ℝ) : hingeQuad x = (max 0 (x - 1)) ^ 2 := rfl

@[simp, grind =]
theorem hingeQuad_apply (x : ℝ) : hingeQuad x = (max 0 (x - 1)) ^ 2 := rfl

/-- `GameTheory.hingeQuad` is continuous on `ℝ`. -/
theorem continuous_hingeQuad : Continuous hingeQuad :=
  (continuous_const.max (continuous_id.sub continuous_const)).pow 2

/-- `GameTheory.hingeQuad` is monotone on every subset `K` of `ℝ`. -/
theorem isMonotoneOperatorOn_hingeQuad (K : Set ℝ) : IsMonotoneOperatorOn K hingeQuad := by
  rw [isMonotoneOperatorOn_iff]; intro x _ y _
  simp only [hingeQuad_apply, RCLike.inner_apply, conj_trivial]
  have hmono : Monotone (fun t : ℝ ↦ (max 0 (t - 1)) ^ 2) := fun a b hab ↦
    pow_le_pow_left₀ (le_max_left 0 (a - 1)) (max_le_max_left 0 (by linarith)) 2
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hmono hxy])
  · exact mul_nonneg (by linarith) (by linarith [hmono hyx])

/-- On `[0, 2] ⊆ ℝ`, `viSolSet (Set.Icc 0 2) hingeQuad` equals `[0, 1]`. -/
theorem viSolSet_Icc_hingeQuad : viSolSet (Set.Icc (0 : ℝ) 2) hingeQuad = Set.Icc (0 : ℝ) 1 := by
  ext x; rw [mem_viSolSet_iff, isVariationalInequalitySol_iff]
  refine ⟨fun ⟨⟨hx0, _⟩, hvi⟩ ↦ ⟨hx0, ?_⟩, fun ⟨hx0, hx1⟩ ↦ ⟨⟨hx0, by linarith⟩, fun y _ ↦ ?_⟩⟩
  · by_contra! hx_gt; have htest := hvi 0 (by norm_num)
    simp only [hingeQuad_apply, max_eq_right (by linarith : 0 ≤ x - 1), RCLike.inner_apply,
      conj_trivial, zero_sub] at htest
    linarith [mul_pos (show 0 < x by linarith) (sq_pos_of_pos (show 0 < x - 1 by linarith))]
  · simp [hingeQuad_apply, max_eq_left (by linarith : x - 1 ≤ 0)]

/-- On `viSolSet (Set.Icc 0 2) hingeQuad = [0, 1]`, `x ↦ x - 2` has unique solution `xStar = 1`. -/
theorem isVariationalInequalitySol_viSolSet_hingeQuad_iff {x : ℝ} :
    IsVariationalInequalitySol (viSolSet (Set.Icc (0 : ℝ) 2) hingeQuad) (fun z ↦ z - 2) x ↔
      x = 1 := by
  rw [viSolSet_Icc_hingeQuad, isVariationalInequalitySol_iff]
  refine ⟨fun ⟨⟨_, hx1⟩, hvi⟩ ↦ ?_, ?_⟩
  · have htest := hvi 1 (by norm_num)
    simp only [RCLike.inner_apply, conj_trivial] at htest; nlinarith
  · rintro rfl; refine ⟨by norm_num, fun y ⟨_, hy1⟩ ↦ ?_⟩
    simp only [RCLike.inner_apply, conj_trivial]; linarith

/-- **Sharp `Θ(√β)` Tikhonov convergence witness**: for `0 < β ≤ 1 / 2` and any solution `xβ` of
`VI([0, 2], tikhonovOperator hingeQuad (fun x ↦ x - 2) β)`,
`Real.sqrt (β / 2) ≤ xβ - 1 ∧ xβ - 1 ≤ Real.sqrt β`. -/
theorem sqrt_div_two_le_sub_one_of_tikhonov_hingeQuad {β xβ : ℝ} (hβ_pos : 0 < β)
    (hβ_le : β ≤ 1 / 2)
    (hxβ : IsVariationalInequalitySol (Set.Icc (0 : ℝ) 2)
      (tikhonovOperator hingeQuad (fun x ↦ x - 2) β) xβ) :
    Real.sqrt (β / 2) ≤ xβ - 1 ∧ xβ - 1 ≤ Real.sqrt β := by
  have hx_lt_two : xβ < 2 := lt_of_le_of_ne hxβ.mem.2 fun h2 ↦ by
    have htest := hxβ.inner_nonneg (by norm_num : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 2); rw [h2] at htest
    simp only [tikhonovOperator_apply, hingeQuad_apply, RCLike.inner_apply, conj_trivial,
      smul_eq_mul] at htest; norm_num at htest
  have hval_ge : 0 ≤ (max 0 (xβ - 1)) ^ 2 + β * (xβ - 2) := by
    have htest := hxβ.inner_nonneg (by norm_num : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 2)
    simp only [tikhonovOperator_apply, hingeQuad_apply, RCLike.inner_apply, conj_trivial,
      smul_eq_mul] at htest
    exact (mul_nonneg_iff_of_pos_left (sub_pos.mpr hx_lt_two)).mp htest
  have hx_gt_one : 1 < xβ := by
    by_contra! hle1; rw [max_eq_left (by linarith : xβ - 1 ≤ 0)] at hval_ge; nlinarith
  have hmax_eq : max 0 (xβ - 1) = xβ - 1 := max_eq_right (by linarith)
  rw [hmax_eq] at hval_ge
  have hval_le : (xβ - 1) ^ 2 + β * (xβ - 2) ≤ 0 := by
    have htest := hxβ.inner_nonneg (by norm_num : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 2)
    simp only [tikhonovOperator_apply, hingeQuad_apply, hmax_eq, RCLike.inner_apply, conj_trivial,
      smul_eq_mul] at htest; nlinarith
  set d := xβ - 1
  have hd_pos : 0 < d := sub_pos.mpr hx_gt_one
  have hd_eq : d ^ 2 = β * (1 - d) := by dsimp only [d]; linarith
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have hsqrt_le : Real.sqrt (β / 2) ≤ 1 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by linarith)
    have hd_sq_lt : d ^ 2 < β / 2 := by
      have h1 := pow_lt_pow_left₀ hlt hd_pos.le (by decide : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h1
    nlinarith [hlt.trans_le hsqrt_le]
  · have hd_sq_le : d ^ 2 ≤ (Real.sqrt β) ^ 2 := by rw [Real.sq_sqrt hβ_pos.le]; nlinarith
    nlinarith [Real.sqrt_nonneg β]

/-- **Failure of global $O(\beta)$ convergence for degenerate nonlinear monotone VIs**: no `M : ℝ`
satisfies `|xβ - 1| ≤ M * β` for all `0 < β` and `xβ` solving the `hingeQuad` Tikhonov VI. -/
theorem not_exists_lipschitz_rate_tikhonov_hingeQuad :
    ¬ ∃ M : ℝ, ∀ β > 0, ∀ xβ,
      IsVariationalInequalitySol (Set.Icc (0 : ℝ) 2)
        (tikhonovOperator hingeQuad (fun x ↦ x - 2) β) xβ → |xβ - 1| ≤ M * β := by
  rintro ⟨M, hM⟩
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let β : ℝ := min (1 / 2) (1 / (4 * M' ^ 2))
  have hβ_pos : 0 < β := lt_min (by norm_num) (by positivity)
  have hG_strong : IsStronglyMonotoneOperatorOn (Set.Icc (0 : ℝ) 2) 1 (fun x : ℝ ↦ x - 2) := by
    rw [isStronglyMonotoneOperatorOn_iff]; intro x _ y _
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]; linarith
  obtain ⟨xβ, hxβ, -⟩ := existsUnique_isVariationalInequalitySol_tikhonovOperator
    ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc 0 2) continuous_hingeQuad.continuousOn
    (isMonotoneOperatorOn_hingeQuad _) one_pos
    (continuous_id.sub continuous_const).continuousOn hG_strong hβ_pos
  have hlow := (sqrt_div_two_le_sub_one_of_tikhonov_hingeQuad hβ_pos (min_le_left _ _) hxβ).1
  have hle : Real.sqrt (β / 2) ≤ M' * β := hlow.trans <| (le_abs_self _).trans <|
    (hM β hβ_pos xβ hxβ).trans (mul_le_mul_of_nonneg_right (le_max_left M 1) hβ_pos.le)
  have hsq : β * (1 / 2) ≤ β * (M' ^ 2 * β) := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [Real.sq_sqrt (by positivity), mul_pow] at h1; linarith
  have hdiv : 1 / 2 ≤ M' ^ 2 * β := le_of_mul_le_mul_left hsq hβ_pos
  have hbound : M' ^ 2 * β ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg M')).trans_eq
      (by field_simp [hM'_pos.ne'])
  linarith

/-- Symmetric PSD operator `x ↦ (1 / 10) • (x 0 - x 1, x 1 - x 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def planarDiffOp (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 10 : ℝ) * (x 0 - x 1), (1 / 10 : ℝ) * (x 1 - x 0)]

/-- Definitional equality for `GameTheory.planarDiffOp`. -/
theorem planarDiffOp_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiffOp x = WithLp.toLp 2 ![(1 / 10 : ℝ) * (x 0 - x 1), (1 / 10 : ℝ) * (x 1 - x 0)] := rfl

@[simp, grind =]
theorem planarDiffOp_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiffOp x 0 = (1 / 10 : ℝ) * (x 0 - x 1) := rfl

@[simp, grind =]
theorem planarDiffOp_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiffOp x 1 = (1 / 10 : ℝ) * (x 1 - x 0) := rfl

private lemma inner_planarDiffOp (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (planarDiffOp u) v = (1 / 10 : ℝ) * (u 0 - u 1) * (v 0 - v 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [planarDiffOp_apply_zero, planarDiffOp_apply_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Symmetry of `GameTheory.planarDiffOp` with respect to the Euclidean inner product. -/
theorem inner_planarDiffOp_symm (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (planarDiffOp u) v = inner ℝ u (planarDiffOp v) := by
  rw [inner_planarDiffOp, real_inner_comm (planarDiffOp v) u, inner_planarDiffOp]; ring

/-- Positive-semidefiniteness of `GameTheory.planarDiffOp`. -/
theorem inner_planarDiffOp_self_nonneg (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ inner ℝ (planarDiffOp v) v := by
  rw [inner_planarDiffOp, show (1 / 10 : ℝ) * (v 0 - v 1) * (v 0 - v 1) =
    (1 / 10 : ℝ) * (v 0 - v 1) ^ 2 by ring]; positivity

/-- `GameTheory.planarDiffOp` is monotone on every subset `K` of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isMonotoneOperatorOn_planarDiffOp (K : Set (EuclideanSpace ℝ (Fin 2))) :
    IsMonotoneOperatorOn K planarDiffOp := by
  rw [isMonotoneOperatorOn_iff]; intro x _ y _
  have hsub : planarDiffOp x - planarDiffOp y = planarDiffOp (x - y) := by
    ext i; fin_cases i
    · change planarDiffOp x 0 - planarDiffOp y 0 = planarDiffOp (x - y) 0
      simp only [planarDiffOp_apply_zero, PiLp.sub_apply]; ring
    · change planarDiffOp x 1 - planarDiffOp y 1 = planarDiffOp (x - y) 1
      simp only [planarDiffOp_apply_one, PiLp.sub_apply]; ring
  rw [hsub]; exact inner_planarDiffOp_self_nonneg (x - y)

/-- On `Set.univ`, `viSolSet Set.univ planarDiffOp` is the diagonal `{x | x 0 = x 1}`. -/
theorem viSolSet_univ_planarDiffOp :
    viSolSet (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) planarDiffOp = {x | x 0 = x 1} := by
  ext x; rw [mem_viSolSet_iff, Set.mem_ofPred_eq]; refine ⟨fun hx ↦ ?_, fun hdiag ↦ ?_⟩
  · have hzero :=
      apply_eq_zero_of_isVariationalInequalitySol_of_ball_subset hx one_pos (Set.subset_univ _)
    have h0 : planarDiffOp x 0 = 0 := by rw [hzero]; rfl
    rw [planarDiffOp_apply_zero] at h0; linarith
  · rw [isVariationalInequalitySol_iff]; refine ⟨Set.mem_univ x, fun y _ ↦ ?_⟩
    rw [inner_planarDiffOp, hdiag]; simp

/-- Shifted identity operator `x ↦ (x 0 - 1, x 1 + 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def planarShiftId (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 - 1, x 1 + 1]

/-- Definitional equality for `GameTheory.planarShiftId`. -/
theorem planarShiftId_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarShiftId x = WithLp.toLp 2 ![x 0 - 1, x 1 + 1] := rfl

@[simp, grind =]
theorem planarShiftId_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : planarShiftId x 0 = x 0 - 1 := rfl

@[simp, grind =]
theorem planarShiftId_apply_one (x : EuclideanSpace ℝ (Fin 2)) : planarShiftId x 1 = x 1 + 1 := rfl

/-- `GameTheory.planarShiftId` is `1`-strongly monotone on every subset `K` of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isStronglyMonotoneOperatorOn_planarShiftId (K : Set (EuclideanSpace ℝ (Fin 2))) :
    IsStronglyMonotoneOperatorOn K 1 planarShiftId := by
  rw [isStronglyMonotoneOperatorOn_iff]; intro x _ y _
  have hsub : planarShiftId x - planarShiftId y = x - y := by
    ext i; fin_cases i
    · change planarShiftId x 0 - planarShiftId y 0 = (x - y) 0
      simp only [planarShiftId_apply_zero, PiLp.sub_apply]; ring
    · change planarShiftId x 1 - planarShiftId y 1 = (x - y) 1
      simp only [planarShiftId_apply_one, PiLp.sub_apply]; ring
  rw [hsub, real_inner_self_eq_norm_sq, one_mul]

/-- At the hierarchical limit `xStar = 0`, `‖planarShiftId 0‖ = Real.sqrt 2`. -/
@[simp]
theorem norm_planarShiftId_zero : ‖planarShiftId 0‖ = Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [planarShiftId_apply_zero, planarShiftId_apply_one, PiLp.zero_apply, Real.norm_eq_abs,
    sq_abs]; norm_num

/-- On `viSolSet Set.univ planarDiffOp`, `planarShiftId` has unique solution `xStar = 0`. -/
theorem isVariationalInequalitySol_viSolSet_planarDiffOp_iff {x : EuclideanSpace ℝ (Fin 2)} :
    IsVariationalInequalitySol (viSolSet Set.univ planarDiffOp) planarShiftId x ↔ x = 0 := by
  have h0_sol : IsVariationalInequalitySol (viSolSet Set.univ planarDiffOp) planarShiftId 0 := by
    rw [viSolSet_univ_planarDiffOp, isVariationalInequalitySol_iff]; refine ⟨rfl, fun y hy ↦ ?_⟩
    have hy_eq : y 0 = y 1 := hy
    rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [planarShiftId_apply_zero, planarShiftId_apply_one, PiLp.zero_apply,
      RCLike.inner_apply, conj_trivial]; linarith
  refine ⟨fun hx ↦ eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
    ((isStronglyMonotoneOperatorOn_planarShiftId _).isStrictlyMonotoneOperatorOn one_pos)
    hx h0_sol, fun h ↦ h ▸ h0_sol⟩

/-- For `0 < β`, `VI(Set.univ, tikhonovOperator planarDiffOp planarShiftId β)` has unique solution
`(5 * β / (1 + 5 * β), -(5 * β / (1 + 5 * β)))`. -/
theorem isVariationalInequalitySol_univ_tikhonov_planarDiffOp_iff {β : ℝ} (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin 2)} :
    IsVariationalInequalitySol Set.univ (tikhonovOperator planarDiffOp planarShiftId β) x ↔
      x = WithLp.toLp 2 ![5 * β / (1 + 5 * β), -(5 * β / (1 + 5 * β))] := by
  set c := 5 * β / (1 + 5 * β)
  let xSol : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c, -c]
  have hden : 1 + 5 * β ≠ 0 := by linarith
  have hxSol_zero : tikhonovOperator planarDiffOp planarShiftId β xSol = 0 := by
    ext i; fin_cases i
    · change tikhonovOperator planarDiffOp planarShiftId β xSol 0 = 0
      simp only [tikhonovOperator_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planarDiffOp_apply_zero, planarShiftId_apply_zero]
      change (1 / 10 : ℝ) * (c - -c) + β * (c - 1) = 0; dsimp only [c]; field_simp [hden]; ring
    · change tikhonovOperator planarDiffOp planarShiftId β xSol 1 = 0
      simp only [tikhonovOperator_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planarDiffOp_apply_one, planarShiftId_apply_one]
      change (1 / 10 : ℝ) * (-c - c) + β * (-c + 1) = 0; dsimp only [c]; field_simp [hden]; ring
  have hxSol_vi : IsVariationalInequalitySol Set.univ
      (tikhonovOperator planarDiffOp planarShiftId β) xSol :=
    isVariationalInequalitySol_iff.mpr ⟨Set.mem_univ xSol, fun _ _ ↦ by
      rw [hxSol_zero, inner_zero_left]⟩
  have hstrict : IsStrictlyMonotoneOperatorOn Set.univ
      (tikhonovOperator planarDiffOp planarShiftId β) :=
    (isStronglyMonotoneOperatorOn_tikhonovOperator (isMonotoneOperatorOn_planarDiffOp _)
      (isStronglyMonotoneOperatorOn_planarShiftId _) hβ.le).isStrictlyMonotoneOperatorOn
      (mul_pos hβ one_pos)
  exact ⟨fun hx ↦
    eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn hstrict hx hxSol_vi,
    fun h ↦ h ▸ hxSol_vi⟩

/-- **Spectral sensitivity of the linear $O(\beta)$ rate constant**: for `0 < β < 4 / 5`, the
solution `xβ` of `VI(Set.univ, tikhonovOperator planarDiffOp planarShiftId β)` satisfies
`(β / 1) * ‖planarShiftId 0‖ < ‖xβ - 0‖`. -/
theorem gt_mul_norm_of_tikhonov_planarDiffOp {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 4 / 5)
    {xβ : EuclideanSpace ℝ (Fin 2)}
    (hxβ : IsVariationalInequalitySol Set.univ
      (tikhonovOperator planarDiffOp planarShiftId β) xβ) :
    (β / 1) * ‖planarShiftId 0‖ < ‖xβ - 0‖ := by
  have hxβ_eq := (isVariationalInequalitySol_univ_tikhonov_planarDiffOp_iff hβ_pos).mp hxβ
  set c := 5 * β / (1 + 5 * β)
  have hden_pos : 0 < 1 + 5 * β := by linarith
  have hc_pos : 0 < c := div_pos (by linarith) hden_pos
  have hc_gt : β < c := by dsimp only [c]; rw [lt_div_iff₀ hden_pos]; nlinarith
  have hnorm_xβ : ‖xβ - 0‖ = Real.sqrt 2 * c := by
    rw [sub_zero, hxβ_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    rw [show c ^ 2 + (-c) ^ 2 = 2 * c ^ 2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hc_pos.le]
  rw [hnorm_xβ, norm_planarShiftId_zero, div_one, mul_comm β (Real.sqrt 2)]
  exact mul_lt_mul_of_pos_left hc_gt (Real.sqrt_pos.mpr two_pos)

end TikhonovSharpnessWitnesses

end GameTheory
