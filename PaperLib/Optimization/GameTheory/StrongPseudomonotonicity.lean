/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import PaperLib.Optimization.GameTheory.GeneralizedMonotonicity

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Strong Pseudomonotonicity and Kim–Vuong–Khanh Variational Inequalities

This module develops strong pseudomonotonicity, finite-dimensional weak continuity, and the
Kim–Vuong–Khanh existence, uniqueness, sensitivity, and projected-residual error bound theory for
Stampacchia variational inequalities on real inner product and Hilbert spaces, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Strong pseudomonotonicity and weighted hierarchy**: `γ`-strongly pseudomonotone operators on a
   subset `K` (`PaperLib.GameTheory.IsStronglyPseudoMonotoneOperatorOn`), hereditary domain
   restriction, congruence under equality on `K`, modulus monotonicity, nonnegative scalar scaling,
   inclusion between strong monotonicity and pseudo-monotonicity, `(M * μ)`-strong
   pseudomonotonicity of positively weighted strongly monotone operators `y ↦ a y • G y`, and the
   globally Lipschitz radial truncation `PaperLib.GameTheory.truncatedWeightedOp` on closed balls.
2. **Finite-dimensional weak continuity**: continuity of restrictions to `K ∩ V` into
   `WeakSpace ℝ E` for all finite-dimensional subspaces `V`
   (`PaperLib.GameTheory.IsFinDimWeaklyContinuousOn`), Fréchet–Riesz equivalence with scalar
   inner-product continuity on Hilbert spaces, and automatic satisfaction by norm-continuous and
   Lipschitz operators.
3. **Minty equivalence, sensitivity, and Kim–Vuong–Khanh theorems**: equivalence between Stampacchia
   and Minty variational inequalities under pseudo-monotonicity and finite-dimensional weak
   continuity on convex sets, operator-perturbation sensitivity `γ * ‖y₁ - y₂‖ ≤ ‖F₁ y₂ - F₂ y₂‖`
   and solution uniqueness, Kim–Vuong–Khanh unique solvability on arbitrary nonempty closed convex
   subsets of a real Hilbert space, and the Kim–Vuong–Khanh projected-residual error bound
   `‖y - yStar‖ ≤ ((L + 1) / γ + 1) * ‖y - P_K(y - F y)‖`.
4. **Separation and sharpness witnesses**: `y ↦ (2 + Real.sin y) * y` on `[0, 3π / 2]` is
   `1`-strongly pseudomonotone with unique variational inequality solution `0` yet is not monotone,
   while at `γ = 0` the zero operator on `[0, 1]` admits multiple solutions and the constant drift
   `-1` on `[0, ∞)` admits no solution.

## Main definitions

- `PaperLib.GameTheory.IsStronglyPseudoMonotoneOperatorOn`,
  `PaperLib.GameTheory.isStronglyPseudoMonotoneOperatorOn_def`,
  `PaperLib.GameTheory.isStronglyPseudoMonotoneOperatorOn_iff`,
  `PaperLib.GameTheory.IsStronglyPseudoMonotoneOperatorOn.mono`,
  `PaperLib.GameTheory.IsStronglyPseudoMonotoneOperatorOn.congr`,
  `PaperLib.GameTheory.IsStronglyPseudoMonotoneOperatorOn.mono_modulus`,
  `PaperLib.GameTheory.IsStronglyPseudoMonotoneOperatorOn.smul`:
  `γ`-strongly pseudomonotone operators on subsets and basic closure properties.
- `PaperLib.GameTheory.IsFinDimWeaklyContinuousOn`,
  `PaperLib.GameTheory.isFinDimWeaklyContinuousOn_def`,
  `PaperLib.GameTheory.isFinDimWeaklyContinuousOn_iff`,
  `PaperLib.GameTheory.IsFinDimWeaklyContinuousOn.mono`,
  `PaperLib.GameTheory.IsFinDimWeaklyContinuousOn.congr`,
  `PaperLib.GameTheory.IsFinDimWeaklyContinuousOn.continuousOn_inner`,
  `PaperLib.GameTheory.isFinDimWeaklyContinuousOn_iff_continuousOn_inner`,
  `PaperLib.GameTheory.isFinDimWeaklyContinuousOn_of_continuousOn`,
  `PaperLib.GameTheory.isFinDimWeaklyContinuousOn_of_continuous`,
  `PaperLib.GameTheory.isFinDimWeaklyContinuousOn_of_lipschitzOnWith`,
  `PaperLib.GameTheory.isFinDimWeaklyContinuousOn_of_lipschitzWith`:
  finite-dimensional weak continuity, inner-product characterization, and sufficient conditions.
- `PaperLib.GameTheory.truncatedWeightedOp`, `PaperLib.GameTheory.truncatedWeightedOp_def`:
  globally Lipschitz radial truncation of positively weighted affine operators on bounded domains.

## Main results

- `PaperLib.GameTheory.IsStronglyMonotoneOperatorOn.isStronglyPseudoMonotoneOperatorOn`,
  `PaperLib.GameTheory.IsStronglyPseudoMonotoneOperatorOn.isPseudoMonotoneOperatorOn`,
  `PaperLib.GameTheory.IsStronglyPseudoMonotoneOperatorOn.isQuasiMonotoneOperatorOn`,
  `PaperLib.GameTheory.isStronglyPseudoMonotoneOperatorOn_smul_of_isStronglyMonotoneOperatorOn`:
  hierarchy inclusions and positive scalar weighting of strongly monotone operators.
- Minty equivalence, sensitivity, uniqueness, Kim–Vuong–Khanh existence, and projected residual
  bounds in `PaperLib.GameTheory`: `isVariationalInequalitySol_congr`,
  `isVariationalInequalitySol_iff_minty_of_isPseudoMonotoneOperatorOn`,
  `mul_norm_sub_le_of_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn`,
  `norm_sub_le_of_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn`,
  `eq_of_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn`,
  `existsUnique_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn`,
  `existsUnique_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn_of_continuousOn`,
  `existsUnique_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn_of_lipschitzWith`,
  `norm_sub_le_projected_residual_of_isStronglyPseudoMonotoneOperatorOn`.
- `PaperLib.GameTheory.truncatedWeightedOp_eq_of_mem_closedBall`,
  `PaperLib.GameTheory.eqOn_truncatedWeightedOp`,
  `PaperLib.GameTheory.isStronglyPseudoMonotoneOperatorOn_truncatedWeighted`,
  `PaperLib.GameTheory.lipschitzWith_truncatedWeighted`,
  `PaperLib.GameTheory.existsUnique_isVariationalInequalitySol_of_pos_weighted_affine`:
  truncation properties and unique solvability for positively weighted affine operators.
- `PaperLib.GameTheory.isStronglyPseudoMonotoneOperatorOn_Ici_two_add_sin_mul`,
  `PaperLib.GameTheory.isStronglyPseudoMonotoneOperatorOn_Icc_two_add_sin_mul`,
  `PaperLib.GameTheory.not_isMonotoneOperatorOn_Icc_two_add_sin_mul`,
  `PaperLib.GameTheory.isVariationalInequalitySol_Icc_two_add_sin_mul_iff`,
  `PaperLib.GameTheory.isStronglyPseudoMonotoneOperatorOn_zero_zero`,
  `PaperLib.GameTheory.exists_ne_isVariationalInequalitySol_Icc_zero`,
  `PaperLib.GameTheory.isStronglyPseudoMonotoneOperatorOn_zero_const`,
  `PaperLib.GameTheory.not_exists_isVariationalInequalitySol_Ici_const_neg_one`:
  nontrivial separation and sharpness witnesses on `ℝ`.

## References

- S. S. Kim, P. T. Vuong, and P. D. Khanh, *An extragradient-type method for strongly
  pseudomonotone variational inequalities*, Optim. Lett. **10** (2016), 1669–1679.
- P. Q. Khanh and P. T. Vuong, *Modified projection method for strongly pseudomonotone variational
  inequalities*, J. Global Optim. **58** (2014), 341–350, `doi:10.1007/s10898-013-0042-5`.
- S. Karamardian and S. Schaible, *Seven kinds of monotone maps*, J. Optim. Theory Appl. **66**
  (1990), 37–46, `doi:10.1007/bf00940531`.
- F. Facchinei and J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems*, Springer, New York, 2004, `doi:10.1007/b97544`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, Cham, 2017,
  `doi:10.1007/978-3-319-48311-5`, ISBN `978-3-319-48310-8`.

## Tags

variational inequality, strong pseudomonotonicity, Kim-Vuong-Khanh theorem, Minty lemma,
projected residual, Hilbert space
-/

public section

open Filter Topology
open scoped NNReal

namespace PaperLib

open GameTheory

namespace GameTheory

/-! ### Strong Pseudomonotonicity and Monotonicity Hierarchy -/

section StrongPseudomonotonicityDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An operator `F : E → E` is `γ`-strongly pseudomonotone on `K : Set E` if for all `x, y ∈ K`,
`0 ≤ inner ℝ (F x) (y - x)` implies `γ * ‖y - x‖ ^ 2 ≤ inner ℝ (F y) (y - x)`. -/
@[expose] def IsStronglyPseudoMonotoneOperatorOn (K : Set E) (γ : ℝ) (F : E → E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, 0 ≤ inner ℝ (F x) (y - x) → γ * ‖y - x‖ ^ 2 ≤ inner ℝ (F y) (y - x)

/-- Definitional equality for `PaperLib.GameTheory.IsStronglyPseudoMonotoneOperatorOn`. -/
lemma isStronglyPseudoMonotoneOperatorOn_def (K : Set E) (γ : ℝ) (F : E → E) :
    IsStronglyPseudoMonotoneOperatorOn K γ F =
      (∀ x ∈ K, ∀ y ∈ K, 0 ≤ inner ℝ (F x) (y - x) → γ * ‖y - x‖ ^ 2 ≤ inner ℝ (F y) (y - x)) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.GameTheory.IsStronglyPseudoMonotoneOperatorOn`. -/
@[grind =]
lemma isStronglyPseudoMonotoneOperatorOn_iff {K : Set E} {γ : ℝ} {F : E → E} :
    IsStronglyPseudoMonotoneOperatorOn K γ F ↔
      ∀ x ∈ K, ∀ y ∈ K, 0 ≤ inner ℝ (F x) (y - x) → γ * ‖y - x‖ ^ 2 ≤ inner ℝ (F y) (y - x) :=
  Iff.rfl

/-- Strong pseudomonotonicity is hereditary under passing to subsets of the domain. -/
theorem IsStronglyPseudoMonotoneOperatorOn.mono {K₁ K₂ : Set E} {γ : ℝ} {F : E → E}
    (h : IsStronglyPseudoMonotoneOperatorOn K₂ γ F) (hsub : K₁ ⊆ K₂) :
    IsStronglyPseudoMonotoneOperatorOn K₁ γ F :=
  fun x hx y hy hxy ↦ h x (hsub hx) y (hsub hy) hxy

/-- Strong pseudomonotonicity on `K` is preserved under replacing the operator with any operator
that agrees with it on `K`. -/
theorem IsStronglyPseudoMonotoneOperatorOn.congr {K : Set E} {γ : ℝ} {F₁ F₂ : E → E}
    (h : IsStronglyPseudoMonotoneOperatorOn K γ F₁) (heq : Set.EqOn F₁ F₂ K) :
    IsStronglyPseudoMonotoneOperatorOn K γ F₂ := by
  intro x hx y hy hxy
  rw [← heq hx] at hxy
  rw [← heq hy]
  exact h x hx y hy hxy

/-- Strong pseudomonotonicity is monotone in the modulus `γ`: decreasing `γ` preserves the
property. -/
theorem IsStronglyPseudoMonotoneOperatorOn.mono_modulus {K : Set E} {γ₁ γ₂ : ℝ} {F : E → E}
    (h : IsStronglyPseudoMonotoneOperatorOn K γ₂ F) (hγ : γ₁ ≤ γ₂) :
    IsStronglyPseudoMonotoneOperatorOn K γ₁ F :=
  fun x hx y hy hxy ↦ le_trans (mul_le_mul_of_nonneg_right hγ (sq_nonneg ‖y - x‖)) (h x hx y hy hxy)

/-- Scaling a `γ`-strongly pseudomonotone operator on `K` by any nonnegative scalar `c` yields a
`(c * γ)`-strongly pseudomonotone operator on `K`. -/
theorem IsStronglyPseudoMonotoneOperatorOn.smul {K : Set E} {γ : ℝ} {F : E → E}
    (h : IsStronglyPseudoMonotoneOperatorOn K γ F) {c : ℝ} (hc : 0 ≤ c) :
    IsStronglyPseudoMonotoneOperatorOn K (c * γ) (fun x ↦ c • F x) := by
  intro x hx y hy hxy
  rcases hc.eq_or_lt with rfl | hpos
  · simp
  · rw [real_inner_smul_left] at hxy ⊢
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (h x hx y hy ((mul_nonneg_iff_of_pos_left hpos).mp hxy)) hpos.le

/-- Every `γ`-strongly monotone operator on `K` is `γ`-strongly pseudomonotone on `K`. -/
theorem IsStronglyMonotoneOperatorOn.isStronglyPseudoMonotoneOperatorOn {K : Set E} {γ : ℝ}
    {F : E → E} (h : IsStronglyMonotoneOperatorOn K γ F) :
    IsStronglyPseudoMonotoneOperatorOn K γ F := by
  intro x hx y hy hxy
  have hm := (isStronglyMonotoneOperatorOn_iff.mp h) y hy x hx
  rw [inner_sub_left] at hm
  linarith

/-- Every `γ`-strongly pseudomonotone operator on `K` with `0 ≤ γ` is pseudo-monotone on `K`. -/
theorem IsStronglyPseudoMonotoneOperatorOn.isPseudoMonotoneOperatorOn {K : Set E} {γ : ℝ}
    {F : E → E} (h : IsStronglyPseudoMonotoneOperatorOn K γ F) (hγ : 0 ≤ γ) :
    IsPseudoMonotoneOperatorOn K F :=
  isPseudoMonotoneOperatorOn_iff.mpr fun x hx y hy hxy ↦
    le_trans (mul_nonneg hγ (sq_nonneg ‖y - x‖)) (h x hx y hy hxy)

/-- Every `γ`-strongly pseudomonotone operator on `K` with `0 ≤ γ` is quasi-monotone on `K`. -/
theorem IsStronglyPseudoMonotoneOperatorOn.isQuasiMonotoneOperatorOn {K : Set E} {γ : ℝ}
    {F : E → E} (h : IsStronglyPseudoMonotoneOperatorOn K γ F) (hγ : 0 ≤ γ) :
    IsQuasiMonotoneOperatorOn K F :=
  (h.isPseudoMonotoneOperatorOn hγ).isQuasiMonotoneOperatorOn

/-- Multiplying a `μ`-strongly monotone operator `G` (`0 ≤ μ`) on `K` by a positive scalar weight
`a : E → ℝ` bounded below by `M > 0` on `K` produces an `(M * μ)`-strongly pseudomonotone operator
`y ↦ a y • G y` on `K`. -/
theorem isStronglyPseudoMonotoneOperatorOn_smul_of_isStronglyMonotoneOperatorOn {K : Set E}
    {μ M : ℝ} {G : E → E} {a : E → ℝ} (hμ : 0 ≤ μ) (hM : 0 < M)
    (ha : ∀ y ∈ K, M ≤ a y) (hG : IsStronglyMonotoneOperatorOn K μ G) :
    IsStronglyPseudoMonotoneOperatorOn K (M * μ) (fun y ↦ a y • G y) := by
  intro x hx y hy hxy
  have hax_pos : 0 < a x := lt_of_lt_of_le hM (ha x hx)
  have hay_ge : M ≤ a y := ha y hy
  have hay_nonneg : 0 ≤ a y := le_trans hM.le hay_ge
  rw [real_inner_smul_left] at hxy ⊢
  have hGx : 0 ≤ inner ℝ (G x) (y - x) := (mul_nonneg_iff_of_pos_left hax_pos).mp hxy
  have hGy : μ * ‖y - x‖ ^ 2 ≤ inner ℝ (G y) (y - x) :=
    IsStronglyMonotoneOperatorOn.isStronglyPseudoMonotoneOperatorOn hG x hx y hy hGx
  calc (M * μ) * ‖y - x‖ ^ 2
      = M * (μ * ‖y - x‖ ^ 2) := mul_assoc M μ _
    _ ≤ a y * (μ * ‖y - x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hay_ge (mul_nonneg hμ (sq_nonneg ‖y - x‖))
    _ ≤ a y * inner ℝ (G y) (y - x) := mul_le_mul_of_nonneg_left hGy hay_nonneg

end StrongPseudomonotonicityDefs

/-! ### Finite-Dimensional Weak Continuity -/

section FinDimWeakContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An operator `F : E → E` is finite-dimensionally weakly continuous on `K : Set E` if for every
finite-dimensional linear subspace `V : Submodule ℝ E`, the restriction of `F` to `K ∩ V` is
continuous from the norm subspace topology into `WeakSpace ℝ E`. -/
@[expose] def IsFinDimWeaklyContinuousOn (K : Set E) (F : E → E) : Prop :=
  ∀ (V : Submodule ℝ E) [FiniteDimensional ℝ V],
    ContinuousOn (fun x ↦ toWeakSpace ℝ E (F x)) (K ∩ (V : Set E))

/-- Definitional equality for `PaperLib.GameTheory.IsFinDimWeaklyContinuousOn`. -/
lemma isFinDimWeaklyContinuousOn_def (K : Set E) (F : E → E) :
    IsFinDimWeaklyContinuousOn K F =
      (∀ (V : Submodule ℝ E) [FiniteDimensional ℝ V],
        ContinuousOn (fun x ↦ toWeakSpace ℝ E (F x)) (K ∩ (V : Set E))) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.GameTheory.IsFinDimWeaklyContinuousOn`. -/
@[grind =]
lemma isFinDimWeaklyContinuousOn_iff {K : Set E} {F : E → E} :
    IsFinDimWeaklyContinuousOn K F ↔
      ∀ (V : Submodule ℝ E) [FiniteDimensional ℝ V],
        ContinuousOn (fun x ↦ toWeakSpace ℝ E (F x)) (K ∩ (V : Set E)) :=
  Iff.rfl

/-- Finite-dimensional weak continuity is hereditary under passing to subsets of `K`. -/
theorem IsFinDimWeaklyContinuousOn.mono {K₁ K₂ : Set E} {F : E → E}
    (h : IsFinDimWeaklyContinuousOn K₂ F) (hsub : K₁ ⊆ K₂) :
    IsFinDimWeaklyContinuousOn K₁ F :=
  fun V _ ↦ (h V).mono (Set.inter_subset_inter_left (V : Set E) hsub)

/-- Finite-dimensional weak continuity on `K` is preserved under replacing `F` with any operator
that agrees with `F` on `K`. -/
theorem IsFinDimWeaklyContinuousOn.congr {K : Set E} {F₁ F₂ : E → E}
    (h : IsFinDimWeaklyContinuousOn K F₁) (heq : Set.EqOn F₁ F₂ K) :
    IsFinDimWeaklyContinuousOn K F₂ :=
  fun V _ ↦ (h V).congr fun _ hx ↦ congrArg (toWeakSpace ℝ E) (heq hx.1).symm

private lemma continuous_inner_weakSpace_symm (w : E) :
    Continuous (fun z : WeakSpace ℝ E ↦ inner ℝ ((toWeakSpace ℝ E).symm z) w) := by
  have heval : Continuous (fun z : WeakSpace ℝ E ↦ (topDualPairing ℝ E).flip z (innerSL ℝ w)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ E).flip (innerSL ℝ w)
  have hfun : (fun z : WeakSpace ℝ E ↦ inner ℝ ((toWeakSpace ℝ E).symm z) w) =
      (fun z : WeakSpace ℝ E ↦ (topDualPairing ℝ E).flip z (innerSL ℝ w)) := by
    ext z
    exact real_inner_comm w ((toWeakSpace ℝ E).symm z)
  rwa [hfun]

/-- If `F` is finite-dimensionally weakly continuous on `K`, then for every finite-dimensional
subspace `V` and every vector `w : E`, the scalar pairing `x ↦ inner ℝ (F x) w` is continuous on
`K ∩ V`. -/
theorem IsFinDimWeaklyContinuousOn.continuousOn_inner {K : Set E} {F : E → E}
    (h : IsFinDimWeaklyContinuousOn K F) (V : Submodule ℝ E) [FiniteDimensional ℝ V] (w : E) :
    ContinuousOn (fun x ↦ inner ℝ (F x) w) (K ∩ (V : Set E)) := by
  have hcomp := (continuous_inner_weakSpace_symm w).comp_continuousOn (h V)
  exact hcomp.congr fun x _ ↦ by simp

/-- **Fréchet–Riesz characterization of finite-dimensional weak continuity**: in a complete real
inner product space `E`, an operator `F` is finite-dimensionally weakly continuous on `K` if and
only if `x ↦ inner ℝ (F x) w` is continuous on `K ∩ V` for every finite-dimensional subspace `V`
and every `w : E`. -/
theorem isFinDimWeaklyContinuousOn_iff_continuousOn_inner [CompleteSpace E] {K : Set E}
    {F : E → E} :
    IsFinDimWeaklyContinuousOn K F ↔
      ∀ (V : Submodule ℝ E) [FiniteDimensional ℝ V] (w : E),
        ContinuousOn (fun x ↦ inner ℝ (F x) w) (K ∩ (V : Set E)) := by
  refine ⟨fun h V _ w ↦ h.continuousOn_inner V w, fun h V _ ↦ ?_⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ E).flip fun f ↦ ?_
  let w : E := (InnerProductSpace.toDual ℝ E).symm f
  have hcont : Continuous (fun x : ↥(K ∩ (V : Set E)) ↦ inner ℝ (F x.1) w) :=
    continuousOn_iff_continuous_domRestrict.mp (h V w)
  refine hcont.congr fun x ↦ ?_
  change inner ℝ (F x.1) w = f (F x.1)
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

/-- Every operator that is norm-continuous on `K` is finite-dimensionally weakly continuous on
`K`. -/
theorem isFinDimWeaklyContinuousOn_of_continuousOn {K : Set E} {F : E → E}
    (h : ContinuousOn F K) :
    IsFinDimWeaklyContinuousOn K F :=
  fun _ _ ↦ (toWeakSpaceCLM ℝ E).continuous.comp_continuousOn (h.mono Set.inter_subset_left)

/-- Every globally norm-continuous operator is finite-dimensionally weakly continuous on any subset
`K`. -/
theorem isFinDimWeaklyContinuousOn_of_continuous {F : E → E} (h : Continuous F) (K : Set E) :
    IsFinDimWeaklyContinuousOn K F :=
  isFinDimWeaklyContinuousOn_of_continuousOn h.continuousOn

/-- Every operator that is `L`-Lipschitz on `K` is finite-dimensionally weakly continuous on `K`. -/
theorem isFinDimWeaklyContinuousOn_of_lipschitzOnWith {K : Set E} {L : ℝ≥0} {F : E → E}
    (h : LipschitzOnWith L F K) :
    IsFinDimWeaklyContinuousOn K F :=
  isFinDimWeaklyContinuousOn_of_continuousOn h.continuousOn

/-- Every globally `L`-Lipschitz operator is finite-dimensionally weakly continuous on any subset
`K`. -/
theorem isFinDimWeaklyContinuousOn_of_lipschitzWith {L : ℝ≥0} {F : E → E}
    (h : LipschitzWith L F) (K : Set E) :
    IsFinDimWeaklyContinuousOn K F :=
  isFinDimWeaklyContinuousOn_of_continuous h.continuous K

end FinDimWeakContinuity

/-! ### Minty Equivalence, Sensitivity, and Kim–Vuong–Khanh Variational Inequalities -/

section KimVuongKhanhVI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Stampacchia variational inequality solutions on `K` depend only on the restriction of the
operator to `K`. -/
theorem isVariationalInequalitySol_congr {K : Set E} {F₁ F₂ : E → E}
    (heq : Set.EqOn F₁ F₂ K) {y : E} :
    IsVariationalInequalitySol K F₁ y ↔ IsVariationalInequalitySol K F₂ y := by
  simp only [isVariationalInequalitySol_iff]
  exact and_congr_right fun hy ↦ by rw [heq hy]

/-- **Minty equivalence under pseudo-monotonicity and finite-dimensional weak continuity**: if
`K : Set E` is convex and `F : E → E` is pseudo-monotone and finite-dimensionally weakly continuous
on `K`, then `y` solves the Stampacchia variational inequality `VI(K, F)` if and only if `y ∈ K`
and `0 ≤ inner ℝ (F v) (v - y)` for all `v ∈ K`. -/
theorem isVariationalInequalitySol_iff_minty_of_isPseudoMonotoneOperatorOn {K : Set E}
    (hconv : Convex ℝ K) {F : E → E} (hpseudo : IsPseudoMonotoneOperatorOn K F)
    (hwc : IsFinDimWeaklyContinuousOn K F) {y : E} :
    IsVariationalInequalitySol K F y ↔ y ∈ K ∧ ∀ v ∈ K, 0 ≤ inner ℝ (F v) (v - y) := by
  refine ⟨fun hy ↦ ⟨hy.mem, fun v hv ↦ hpseudo.minty_of_isVariationalInequalitySol hy hv⟩,
    fun ⟨hy, hminty⟩ ↦ isVariationalInequalitySol_iff.mpr ⟨hy, fun v hv ↦ ?_⟩⟩
  let V : Submodule ℝ E := Submodule.span ℝ ({y, v} : Set E)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.toFinite ({y, v} : Set E))
  have hyV : y ∈ V := Submodule.subset_span (by simp)
  have hvV : v ∈ V := Submodule.subset_span (by simp)
  let seg : ℝ → E := fun t ↦ (1 - t) • y + t • v
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hmaps : Set.MapsTo seg (Set.Icc (0 : ℝ) 1) (K ∩ (V : Set E)) := by
    rintro t ⟨ht0, ht1⟩
    exact ⟨hconv hy hv (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t),
      V.add_mem (V.smul_mem (1 - t) hyV) (V.smul_mem t hvV)⟩
  have hscalar_cont : ContinuousOn (fun t : ℝ ↦ inner ℝ (F (seg t)) (v - y)) (Set.Icc 0 1) :=
    (hwc.continuousOn_inner V (v - y)).comp hseg_cont.continuousOn hmaps
  let tSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ht_pos : ∀ n, 0 < tSeq n := fun _ ↦ Nat.one_div_pos_of_nat
  have ht_mem : ∀ n, tSeq n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨(ht_pos n).le, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
  have hnonneg : ∀ n, 0 ≤ inner ℝ (F (seg (tSeq n))) (v - y) := by
    intro n
    have hsub : seg (tSeq n) - y = tSeq n • (v - y) := by
      dsimp only [seg]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hm := hminty (seg (tSeq n)) (hmaps (ht_mem n)).1
    rw [hsub, real_inner_smul_right] at hm
    exact (mul_nonneg_iff_of_pos_left (ht_pos n)).mp hm
  have ht_within : Tendsto tSeq atTop (𝓝[Set.Icc 0 1] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ht_mem⟩
  have hlim : Tendsto (fun n ↦ inner ℝ (F (seg (tSeq n))) (v - y)) atTop
      (𝓝 (inner ℝ (F (seg 0)) (v - y))) :=
    (hscalar_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp ht_within
  have hseg0 : seg 0 = y := by simp [seg]
  rw [hseg0] at hlim
  exact ge_of_tendsto' hlim hnonneg

/-- **Operator-perturbation sensitivity bound** under `γ`-strong pseudomonotonicity: if `F₁` is
`γ`-strongly pseudomonotone on `K`, `y₁` solves `VI(K, F₁)`, and `y₂` solves `VI(K, F₂)`, then
`γ * ‖y₁ - y₂‖ ≤ ‖F₁ y₂ - F₂ y₂‖`. -/
theorem mul_norm_sub_le_of_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn
    {K : Set E} {γ : ℝ} {F₁ F₂ : E → E} {y₁ y₂ : E}
    (hspm : IsStronglyPseudoMonotoneOperatorOn K γ F₁)
    (hy₁ : IsVariationalInequalitySol K F₁ y₁)
    (hy₂ : IsVariationalInequalitySol K F₂ y₂) :
    γ * ‖y₁ - y₂‖ ≤ ‖F₁ y₂ - F₂ y₂‖ := by
  rcases eq_or_ne y₁ y₂ with rfl | hne
  · simp
  · have hr : 0 < ‖y₁ - y₂‖ := norm_sub_pos_iff.mpr hne
    have h₁ : γ * ‖y₂ - y₁‖ ^ 2 ≤ inner ℝ (F₁ y₂) (y₂ - y₁) :=
      hspm y₁ hy₁.mem y₂ hy₂.mem (hy₁.inner_nonneg hy₂.mem)
    have h₂ : 0 ≤ inner ℝ (F₂ y₂) (y₁ - y₂) := hy₂.inner_nonneg hy₁.mem
    have hneg : y₁ - y₂ = -(y₂ - y₁) := by abel
    rw [hneg, inner_neg_right] at h₂
    have hmul : (γ * ‖y₁ - y₂‖) * ‖y₁ - y₂‖ ≤ ‖F₁ y₂ - F₂ y₂‖ * ‖y₁ - y₂‖ := by
      calc (γ * ‖y₁ - y₂‖) * ‖y₁ - y₂‖
          = γ * ‖y₂ - y₁‖ ^ 2 := by rw [norm_sub_rev y₁ y₂, mul_assoc, ← sq]
        _ ≤ inner ℝ (F₁ y₂) (y₂ - y₁) - inner ℝ (F₂ y₂) (y₂ - y₁) := by linarith
        _ = inner ℝ (F₁ y₂ - F₂ y₂) (y₂ - y₁) := (inner_sub_left _ _ _).symm
        _ ≤ ‖F₁ y₂ - F₂ y₂‖ * ‖y₂ - y₁‖ := real_inner_le_norm _ _
        _ = ‖F₁ y₂ - F₂ y₂‖ * ‖y₁ - y₂‖ := by rw [norm_sub_rev y₂ y₁]
    exact le_of_mul_le_mul_right hmul hr

/-- **Quantitative solution distance bound** under `γ`-strong pseudomonotonicity with `0 < γ`:
if `F₁` is `γ`-strongly pseudomonotone on `K`, `y₁` solves `VI(K, F₁)`, and `y₂` solves
`VI(K, F₂)`, then `‖y₁ - y₂‖ ≤ ‖F₁ y₂ - F₂ y₂‖ / γ`. -/
theorem norm_sub_le_of_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn
    {K : Set E} {γ : ℝ} (hγ : 0 < γ) {F₁ F₂ : E → E} {y₁ y₂ : E}
    (hspm : IsStronglyPseudoMonotoneOperatorOn K γ F₁)
    (hy₁ : IsVariationalInequalitySol K F₁ y₁)
    (hy₂ : IsVariationalInequalitySol K F₂ y₂) :
    ‖y₁ - y₂‖ ≤ ‖F₁ y₂ - F₂ y₂‖ / γ :=
  (le_div_iff₀' hγ).mpr
    (mul_norm_sub_le_of_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn
      hspm hy₁ hy₂)

/-- **Uniqueness of variational inequality solutions** for `γ`-strongly pseudomonotone operators
with `0 < γ`. -/
theorem eq_of_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn
    {K : Set E} {γ : ℝ} (hγ : 0 < γ) {F : E → E} {y₁ y₂ : E}
    (hspm : IsStronglyPseudoMonotoneOperatorOn K γ F)
    (hy₁ : IsVariationalInequalitySol K F y₁)
    (hy₂ : IsVariationalInequalitySol K F y₂) :
    y₁ = y₂ := by
  have h := norm_sub_le_of_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn
    hγ hspm hy₁ hy₂
  simp only [sub_self, norm_zero, zero_div] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

private lemma surjective_inclusionInDoubleDual_hilbert [CompleteSpace E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro Φ
  let dualEquiv := InnerProductSpace.toDual ℝ E
  let ℓ : StrongDual ℝ E := Φ.comp dualEquiv.toLinearIsometry.toContinuousLinearMap
  refine ⟨dualEquiv.symm ℓ, ContinuousLinearMap.ext fun f ↦ ?_⟩
  let z : E := dualEquiv.symm f
  have hf : f = dualEquiv z := (dualEquiv.apply_symm_apply f).symm
  change f (dualEquiv.symm ℓ) = Φ f
  rw [hf, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

private lemma exists_finset_minty_of_isPseudoMonotoneOperatorOn
    {K : Set E} (hconv : Convex ℝ K) {v₀ : E} (hv₀ : v₀ ∈ K) {F : E → E}
    (hpseudo : IsPseudoMonotoneOperatorOn K F) (hwc : IsFinDimWeaklyContinuousOn K F)
    (u : Finset ↥K) :
    ∃ y ∈ K, ∀ v ∈ u, 0 ≤ inner ℝ (F v.1) (v.1 - y) := by
  classical
  let s : Finset E := insert v₀ (u.image Subtype.val)
  have hs_sub : (s : Set E) ⊆ K := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · exact hv₀
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hx_img
      exact v.2
  let V : Submodule ℝ E := Submodule.span ℝ (s : Set E)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ s.finite_toSet
  let sV : Finset V := s.attach.image fun x ↦ ⟨x.1, Submodule.subset_span x.2⟩
  let CV : Set V := convexHull ℝ (sV : Set V)
  have hv₀_sV : (⟨v₀, Submodule.subset_span (Finset.mem_insert_self v₀ _)⟩ : V) ∈ sV :=
    Finset.mem_image.mpr ⟨⟨v₀, Finset.mem_insert_self v₀ _⟩, Finset.mem_attach _ _, rfl⟩
  have hCV_ne : CV.Nonempty := ⟨_, subset_convexHull ℝ (sV : Set V) hv₀_sV⟩
  have hCV_comp : IsCompact CV := sV.finite_toSet.isCompact_convexHull ℝ
  have hCV_conv : Convex ℝ CV := convex_convexHull ℝ (sV : Set V)
  have hCV_sub : ∀ x ∈ CV, x.1 ∈ K := by
    have hsV_pre : (sV : Set V) ⊆ V.subtype ⁻¹' K := by
      rintro x hx
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
      exact hs_sub z.2
    intro x hx
    exact convexHull_min hsV_pre (hconv.linear_preimage V.subtype) hx
  let GV : V → V := fun x ↦ V.orthogonalProjectionOnto (F x.1)
  have hGV_cont : ContinuousOn GV CV := by
    let b := stdOrthonormalBasis ℝ V
    have hGV_eq : GV = fun x : V ↦ ∑ i, inner ℝ (b i : E) (F x.1) • b i :=
      funext fun x ↦ b.orthogonalProjectionOnto_apply_eq_sum (F x.1)
    rw [hGV_eq]
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hmaps : Set.MapsTo (Subtype.val : V → E) CV (K ∩ (V : Set E)) :=
      fun x hx ↦ ⟨hCV_sub x hx, x.2⟩
    have hinner : ContinuousOn (fun x : V ↦ inner ℝ (F x.1) (b i : E)) CV :=
      (hwc.continuousOn_inner V (b i : E)).comp continuous_subtype_val.continuousOn hmaps
    have hinner' : ContinuousOn (fun x : V ↦ inner ℝ (b i : E) (F x.1)) CV :=
      hinner.congr fun x _ ↦ real_inner_comm (F x.1) (b i : E)
    exact hinner'.smul continuousOn_const
  obtain ⟨yV, hyV⟩ :=
    exists_isVariationalInequalitySol_of_compact_convex hCV_ne hCV_comp hCV_conv hGV_cont
  refine ⟨yV.1, hCV_sub yV hyV.mem, fun v hv ↦ ?_⟩
  have hv_s : v.1 ∈ s := Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hv)
  have hv_sV : (⟨v.1, Submodule.subset_span hv_s⟩ : V) ∈ sV :=
    Finset.mem_image.mpr ⟨⟨v.1, hv_s⟩, Finset.mem_attach _ _, rfl⟩
  have hv_CV : (⟨v.1, Submodule.subset_span hv_s⟩ : V) ∈ CV :=
    subset_convexHull ℝ (sV : Set V) hv_sV
  have hvi := hyV.inner_nonneg hv_CV
  have horth : inner ℝ (GV yV) (⟨v.1, Submodule.subset_span hv_s⟩ - yV) =
      inner ℝ (F yV.1) (v.1 - yV.1) := by
    dsimp only [GV]
    rw [V.inner_orthogonalProjectionOnto_eq_of_mem_right]
    rfl
  rw [horth] at hvi
  exact (isPseudoMonotoneOperatorOn_iff.mp hpseudo) yV.1 (hCV_sub yV hyV.mem) v.1 v.2 hvi

private lemma exists_isVariationalInequalitySol_closedBall_inter [CompleteSpace E]
    {K : Set E} (hclosed : IsClosed K) (hconv : Convex ℝ K) {v₀ : E} (hv₀ : v₀ ∈ K)
    {R : ℝ} (hR : 0 ≤ R) {F : E → E} (hpseudo : IsPseudoMonotoneOperatorOn K F)
    (hwc : IsFinDimWeaklyContinuousOn K F) :
    ∃ y, IsVariationalInequalitySol (K ∩ Metric.closedBall v₀ R) F y := by
  let KR : Set E := K ∩ Metric.closedBall v₀ R
  have hv₀_KR : v₀ ∈ KR := ⟨hv₀, Metric.mem_closedBall_self hR⟩
  have hKR_closed : IsClosed KR := hclosed.inter Metric.isClosed_closedBall
  have hKR_conv : Convex ℝ KR := hconv.inter (convex_closedBall v₀ R)
  have hKR_bdd : Bornology.IsBounded KR :=
    Metric.isBounded_closedBall.subset Set.inter_subset_right
  let W : Set (WeakSpace ℝ E) := toWeakSpace ℝ E '' KR
  have hW_comp : IsCompact W :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      surjective_inclusionInDoubleDual_hilbert hKR_closed hKR_conv hKR_bdd
  let T : ↥KR → Set (WeakSpace ℝ E) :=
    fun v ↦ {w : WeakSpace ℝ E | 0 ≤ inner ℝ (F v.1) (v.1 - (toWeakSpace ℝ E).symm w)}
  have hT_closed : ∀ v : ↥KR, IsClosed (T v) := by
    intro v
    have hcont : Continuous (fun w : WeakSpace ℝ E ↦
        inner ℝ (F v.1) v.1 - inner ℝ ((toWeakSpace ℝ E).symm w) (F v.1)) :=
      continuous_const.sub (continuous_inner_weakSpace_symm (F v.1))
    have hset : T v = {w : WeakSpace ℝ E |
        0 ≤ inner ℝ (F v.1) v.1 - inner ℝ ((toWeakSpace ℝ E).symm w) (F v.1)} := by
      ext w
      simp only [T, Set.mem_ofPred_eq, inner_sub_right,
        real_inner_comm (F v.1) ((toWeakSpace ℝ E).symm w)]
    rw [hset]
    exact isClosed_le continuous_const hcont
  have hfip : ∀ u : Finset ↥KR, (W ∩ ⋂ v ∈ u, T v).Nonempty := by
    intro u
    obtain ⟨y, hy_KR, hy_minty⟩ := exists_finset_minty_of_isPseudoMonotoneOperatorOn
      hKR_conv hv₀_KR (hpseudo.mono Set.inter_subset_left) (hwc.mono Set.inter_subset_left) u
    refine ⟨toWeakSpace ℝ E y, ⟨y, hy_KR, rfl⟩, Set.mem_iInter₂.mpr fun v hv ↦ ?_⟩
    simpa [T] using hy_minty v hv
  obtain ⟨wStar, ⟨yStar, hyStar_KR, rfl⟩, hw_mem⟩ := hW_comp.inter_iInter_nonempty T hT_closed hfip
  refine ⟨yStar, (isVariationalInequalitySol_iff_minty_of_isPseudoMonotoneOperatorOn
    hKR_conv (hpseudo.mono Set.inter_subset_left) (hwc.mono Set.inter_subset_left)).mpr
      ⟨hyStar_KR, fun v hv ↦ ?_⟩⟩
  have hmem := Set.mem_iInter.mp hw_mem ⟨v, hv⟩
  simpa [T] using hmem

/-- **Kim–Vuong–Khanh unique solvability theorem**: on any nonempty closed convex subset `K` of a
complete real inner product space `E`, every `γ`-strongly pseudomonotone operator `F : E → E` with
`0 < γ` that is finite-dimensionally weakly continuous on `K` admits a unique variational
inequality solution on `K`. -/
theorem existsUnique_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn
    [CompleteSpace E] {K : Set E} (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {γ : ℝ} (hγ : 0 < γ) {F : E → E} (hspm : IsStronglyPseudoMonotoneOperatorOn K γ F)
    (hwc : IsFinDimWeaklyContinuousOn K F) :
    ∃! y, IsVariationalInequalitySol K F y := by
  -- Step 1: Solve the variational inequality on a closed ball `K ∩ closedBall v₀ R`.
  obtain ⟨v₀, hv₀⟩ := hne
  let R : ℝ := ‖F v₀‖ / γ + 1
  have hR_pos : 0 < R := add_pos_of_nonneg_of_pos (div_nonneg (norm_nonneg _) hγ.le) one_pos
  obtain ⟨yStar, hyStar_KR⟩ := exists_isVariationalInequalitySol_closedBall_inter
    hclosed hconv hv₀ hR_pos.le (hspm.isPseudoMonotoneOperatorOn hγ.le) hwc
  have hyStar_K : yStar ∈ K := hyStar_KR.mem.1
  -- Step 2: Show `yStar` lies strictly inside `closedBall v₀ R` via strong pseudomonotonicity.
  have hrad : ‖yStar - v₀‖ < R := by
    have hv₀_KR : v₀ ∈ K ∩ Metric.closedBall v₀ R := ⟨hv₀, Metric.mem_closedBall_self hR_pos.le⟩
    have hvi₀ : 0 ≤ inner ℝ (F yStar) (v₀ - yStar) := hyStar_KR.inner_nonneg hv₀_KR
    have hle : ‖yStar - v₀‖ ≤ ‖F v₀‖ / γ := by
      rcases eq_or_ne yStar v₀ with rfl | hne_y
      · simp [div_nonneg (norm_nonneg _) hγ.le]
      · have hr : 0 < ‖v₀ - yStar‖ := norm_sub_pos_iff.mpr hne_y.symm
        have hsq : (γ * ‖v₀ - yStar‖) * ‖v₀ - yStar‖ ≤ ‖F v₀‖ * ‖v₀ - yStar‖ := by
          calc (γ * ‖v₀ - yStar‖) * ‖v₀ - yStar‖
              = γ * ‖v₀ - yStar‖ ^ 2 := by rw [mul_assoc, ← sq]
            _ ≤ inner ℝ (F v₀) (v₀ - yStar) := hspm yStar hyStar_K v₀ hv₀ hvi₀
            _ ≤ ‖F v₀‖ * ‖v₀ - yStar‖ := real_inner_le_norm _ _
        rw [norm_sub_rev]
        exact (le_div_iff₀' hγ).mpr (le_of_mul_le_mul_right hsq hr)
    exact lt_of_le_of_lt hle (lt_add_one _)
  -- Step 3: Extend the local variational inequality from `K ∩ closedBall v₀ R` to all of `K`.
  have hyStar_sol : IsVariationalInequalitySol K F yStar := by
    refine isVariationalInequalitySol_iff.mpr ⟨hyStar_K, fun v hv ↦ ?_⟩
    let δ : ℝ := R - ‖yStar - v₀‖
    have hδ_pos : 0 < δ := sub_pos.mpr hrad
    let t : ℝ := min 1 (δ / (‖v - yStar‖ + 1))
    have hden_pos : 0 < ‖v - yStar‖ + 1 := by positivity
    have ht_pos : 0 < t := lt_min one_pos (div_pos hδ_pos hden_pos)
    have ht_le_one : t ≤ 1 := min_le_left 1 _
    let z : E := (1 - t) • yStar + t • v
    have hz_sub : z - yStar = t • (v - yStar) := by
      dsimp only [z]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hz_K : z ∈ K :=
      hconv hyStar_K hv (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
    have hz_ball : z ∈ Metric.closedBall v₀ R := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsplit : z - v₀ = (yStar - v₀) + (z - yStar) := by abel
      have ht_mul : t * ‖v - yStar‖ ≤ δ := by
        calc t * ‖v - yStar‖
            ≤ (δ / (‖v - yStar‖ + 1)) * ‖v - yStar‖ :=
              mul_le_mul_of_nonneg_right (min_le_right 1 _) (norm_nonneg _)
          _ ≤ (δ / (‖v - yStar‖ + 1)) * (‖v - yStar‖ + 1) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
                (div_pos hδ_pos hden_pos).le
          _ = δ := div_mul_cancel₀ δ hden_pos.ne'
      calc ‖z - v₀‖
          = ‖(yStar - v₀) + t • (v - yStar)‖ := by rw [hsplit, hz_sub]
        _ ≤ ‖yStar - v₀‖ + ‖t • (v - yStar)‖ := norm_add_le _ _
        _ = ‖yStar - v₀‖ + t * ‖v - yStar‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ ≤ ‖yStar - v₀‖ + δ := add_le_add_right ht_mul _
        _ = R := add_sub_cancel _ _
    have hvi_z : 0 ≤ inner ℝ (F yStar) (z - yStar) := hyStar_KR.inner_nonneg ⟨hz_K, hz_ball⟩
    rw [hz_sub, real_inner_smul_right] at hvi_z
    exact (mul_nonneg_iff_of_pos_left ht_pos).mp hvi_z
  exact ⟨yStar, hyStar_sol, fun y hy ↦
    eq_of_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn hγ hspm hy hyStar_sol⟩

/-- **Kim–Vuong–Khanh unique solvability** for norm-continuous `γ`-strongly pseudomonotone
operators (`0 < γ`) on nonempty closed convex subsets of a real Hilbert space. -/
theorem
    existsUnique_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn_of_continuousOn
    [CompleteSpace E] {K : Set E} (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {γ : ℝ} (hγ : 0 < γ) {F : E → E} (hspm : IsStronglyPseudoMonotoneOperatorOn K γ F)
    (hcont : ContinuousOn F K) :
    ∃! y, IsVariationalInequalitySol K F y :=
  existsUnique_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn
    hne hclosed hconv hγ hspm (isFinDimWeaklyContinuousOn_of_continuousOn hcont)

/-- **Kim–Vuong–Khanh unique solvability** for `L`-Lipschitz `γ`-strongly pseudomonotone operators
(`0 < γ`) on nonempty closed convex subsets of a real Hilbert space. -/
theorem
    existsUnique_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn_of_lipschitzWith
    [CompleteSpace E] {K : Set E} (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {γ : ℝ} (hγ : 0 < γ) {L : ℝ≥0} {F : E → E} (hspm : IsStronglyPseudoMonotoneOperatorOn K γ F)
    (hlip : LipschitzWith L F) :
    ∃! y, IsVariationalInequalitySol K F y :=
  existsUnique_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn
    hne hclosed hconv hγ hspm (isFinDimWeaklyContinuousOn_of_lipschitzWith hlip K)

/-- **Kim–Vuong–Khanh projected-residual error bound**: on a nonempty complete convex subset `K` of
a real inner product space `E`, if `F : E → E` is `γ`-strongly pseudomonotone (`0 < γ`) and
`L`-Lipschitz (`0 ≤ L`) on `K` and `yStar` solves `VI(K, F)`, then every `y ∈ K` satisfies
`‖y - yStar‖ ≤ ((L + 1) / γ + 1) * ‖y - hilbertProjection K hne hcomp hconv (y - F y)‖`. -/
theorem norm_sub_le_projected_residual_of_isStronglyPseudoMonotoneOperatorOn
    {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) {F : E → E}
    (hspm : IsStronglyPseudoMonotoneOperatorOn K γ F)
    (hlip : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖F z₁ - F z₂‖ ≤ L * ‖z₁ - z₂‖)
    {yStar y : E} (hyStar : IsVariationalInequalitySol K F yStar) (hy : y ∈ K) :
    ‖y - yStar‖ ≤ ((L + 1) / γ + 1) * ‖y - hilbertProjection K hne hcomp hconv (y - F y)‖ := by
  let p := hilbertProjection K hne hcomp hconv (y - F y)
  have hp_mem : p ∈ K := hilbertProjection_mem K hne hcomp hconv (y - F y)
  have hp_bound : ‖p - yStar‖ ≤ ((L + 1) / γ) * ‖y - p‖ := by
    rcases eq_or_ne p yStar with rfl | hne_p
    · simp only [sub_self, norm_zero]
      exact mul_nonneg (div_nonneg (by linarith) hγ.le) (norm_nonneg _)
    · have hr : 0 < ‖p - yStar‖ := norm_sub_pos_iff.mpr hne_p
      have h_spm_p : γ * ‖p - yStar‖ ^ 2 ≤ inner ℝ (F p) (p - yStar) :=
        hspm yStar hyStar.mem p hp_mem (hyStar.inner_nonneg hp_mem)
      have h_proj : inner ℝ ((y - F y) - p) (yStar - p) ≤ 0 :=
        inner_hilbertProjection_le_zero hne hcomp hconv (y - F y) hyStar.mem
      have hneg : yStar - p = -(p - yStar) := by abel
      have hrew : (y - F y) - p = (y - p) - F y := by abel
      rw [hneg, hrew, inner_neg_right, inner_sub_left] at h_proj
      have hFy : inner ℝ (F y) (p - yStar) ≤ inner ℝ (y - p) (p - yStar) := by linarith
      have hmul : (γ * ‖p - yStar‖) * ‖p - yStar‖ ≤ ((L + 1) * ‖y - p‖) * ‖p - yStar‖ := by
        calc (γ * ‖p - yStar‖) * ‖p - yStar‖
            = γ * ‖p - yStar‖ ^ 2 := by rw [mul_assoc, ← sq]
          _ ≤ inner ℝ (F p) (p - yStar) := h_spm_p
          _ = inner ℝ (F p - F y) (p - yStar) + inner ℝ (F y) (p - yStar) := by
              rw [inner_sub_left, sub_add_cancel]
          _ ≤ inner ℝ (F p - F y) (p - yStar) + inner ℝ (y - p) (p - yStar) :=
              add_le_add_right hFy _
          _ ≤ ‖F p - F y‖ * ‖p - yStar‖ + ‖y - p‖ * ‖p - yStar‖ :=
              add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)
          _ = (‖F p - F y‖ + ‖y - p‖) * ‖p - yStar‖ := (add_mul _ _ _).symm
          _ ≤ (L * ‖p - y‖ + ‖y - p‖) * ‖p - yStar‖ :=
              mul_le_mul_of_nonneg_right (add_le_add_left (hlip p hp_mem y hy) _) hr.le
          _ = ((L + 1) * ‖y - p‖) * ‖p - yStar‖ := by rw [norm_sub_rev p y]; ring
      have hγ_le : γ * ‖p - yStar‖ ≤ (L + 1) * ‖y - p‖ := le_of_mul_le_mul_right hmul hr
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀' hγ).mpr hγ_le
  calc ‖y - yStar‖
      = ‖(y - p) + (p - yStar)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖y - p‖ + ‖p - yStar‖ := norm_add_le _ _
    _ ≤ ‖y - p‖ + ((L + 1) / γ) * ‖y - p‖ := add_le_add_right hp_bound _
    _ = ((L + 1) / γ + 1) * ‖y - p‖ := by ring

end KimVuongKhanhVI

/-! ### Truncated Positively Weighted Globally Lipschitz Construction -/

section TruncatedWeighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Radial Hilbert-projection truncation of a weighted affine operator `y ↦ g y • (A y + b)` onto
`Metric.closedBall (0 : E) R_K`, defined by `g (Π_R y) • (A (Π_R y) + b)`. -/
@[expose] noncomputable def truncatedWeightedOp (R_K : ℝ) (hR : 0 ≤ R_K) (g : E → ℝ)
    (A : E →L[ℝ] E) (b : E) (y : E) : E :=
  let proj := hilbertProjection (Metric.closedBall (0 : E) R_K)
    (Metric.nonempty_closedBall.mpr hR) Metric.isClosed_closedBall.isComplete
    (convex_closedBall 0 R_K) y
  g proj • (A proj + b)

/-- Definitional unfolding of `PaperLib.GameTheory.truncatedWeightedOp`. -/
lemma truncatedWeightedOp_def (R_K : ℝ) (hR : 0 ≤ R_K) (g : E → ℝ) (A : E →L[ℝ] E)
    (b : E) (y : E) :
    truncatedWeightedOp R_K hR g A b y =
      g (hilbertProjection (Metric.closedBall (0 : E) R_K)
        (Metric.nonempty_closedBall.mpr hR) Metric.isClosed_closedBall.isComplete
        (convex_closedBall 0 R_K) y) •
      (A (hilbertProjection (Metric.closedBall (0 : E) R_K)
        (Metric.nonempty_closedBall.mpr hR) Metric.isClosed_closedBall.isComplete
        (convex_closedBall 0 R_K) y) + b) :=
  rfl

/-- On `Metric.closedBall (0 : E) R_K`, `PaperLib.GameTheory.truncatedWeightedOp` coincides with the
untruncated weighted affine operator `y ↦ g y • (A y + b)`. -/
@[simp, grind =]
theorem truncatedWeightedOp_eq_of_mem_closedBall {R_K : ℝ} (hR : 0 ≤ R_K) (g : E → ℝ)
    (A : E →L[ℝ] E) (b : E) {y : E} (hy : y ∈ Metric.closedBall (0 : E) R_K) :
    truncatedWeightedOp R_K hR g A b y = g y • (A y + b) := by
  rw [truncatedWeightedOp_def, hilbertProjection_eq_self _ _ _ hy]

/-- For any subset `K ⊆ Metric.closedBall (0 : E) R_K`, `PaperLib.GameTheory.truncatedWeightedOp`
agrees pointwise with `y ↦ g y • (A y + b)` on `K`. -/
theorem eqOn_truncatedWeightedOp {K : Set E} {R_K : ℝ} (hR : 0 ≤ R_K)
    (hK : K ⊆ Metric.closedBall (0 : E) R_K) (g : E → ℝ) (A : E →L[ℝ] E) (b : E) :
    Set.EqOn (truncatedWeightedOp R_K hR g A b) (fun y ↦ g y • (A y + b)) K :=
  fun _ hy ↦ truncatedWeightedOp_eq_of_mem_closedBall hR g A b (hK hy)

/-- If `K ⊆ Metric.closedBall (0 : E) R_K`, `A : E →L[ℝ] E` satisfies
`γ_A * ‖z‖ ^ 2 ≤ inner ℝ (A z) z` with `0 ≤ γ_A`, and `g : E → ℝ` satisfies `M ≤ g z` on
`Metric.closedBall (0 : E) R_K` with `0 < M`, then `PaperLib.GameTheory.truncatedWeightedOp` is
`(M * γ_A)`-strongly pseudomonotone on `K`. -/
theorem isStronglyPseudoMonotoneOperatorOn_truncatedWeighted {K : Set E} {R_K : ℝ}
    (hR : 0 ≤ R_K) (hK : K ⊆ Metric.closedBall (0 : E) R_K) {A : E →L[ℝ] E} {γ_A : ℝ}
    (hγ_A : 0 ≤ γ_A) (hA : ∀ z : E, γ_A * ‖z‖ ^ 2 ≤ inner ℝ (A z) z) (b : E) {g : E → ℝ}
    {M : ℝ} (hM : 0 < M) (hg_lo : ∀ z ∈ Metric.closedBall (0 : E) R_K, M ≤ g z) :
    IsStronglyPseudoMonotoneOperatorOn K (M * γ_A) (truncatedWeightedOp R_K hR g A b) := by
  have hAff : IsStronglyMonotoneOperatorOn K γ_A (fun y ↦ A y + b) := by
    refine isStronglyMonotoneOperatorOn_iff.mpr fun x _ y _ ↦ ?_
    have h1 : (A x + b) - (A y + b) = A x - A y := by abel
    rw [h1, ← map_sub]
    exact hA (x - y)
  have hWeighted : IsStronglyPseudoMonotoneOperatorOn K (M * γ_A) (fun y ↦ g y • (A y + b)) :=
    isStronglyPseudoMonotoneOperatorOn_smul_of_isStronglyMonotoneOperatorOn
      hγ_A hM (fun y hy ↦ hg_lo y (hK hy)) hAff
  exact hWeighted.congr (eqOn_truncatedWeightedOp hR hK g A b).symm

/-- Global Lipschitz continuity of `PaperLib.GameTheory.truncatedWeightedOp` on all of `E` whenever
`g` is `L_g`-Lipschitz on `Metric.closedBall (0 : E) R_K`. -/
theorem lipschitzWith_truncatedWeighted {R_K : ℝ} (hR : 0 ≤ R_K) (A : E →L[ℝ] E) (b : E)
    {g : E → ℝ} {L_g : ℝ≥0} (hg_lip : LipschitzOnWith L_g g (Metric.closedBall (0 : E) R_K)) :
    LipschitzWith ((‖g 0‖₊ + L_g * Real.toNNReal R_K) * ‖A‖₊ +
      L_g * (‖A‖₊ * Real.toNNReal R_K + ‖b‖₊))
      (truncatedWeightedOp R_K hR g A b) := by
  let hne : (Metric.closedBall (0 : E) R_K).Nonempty := Metric.nonempty_closedBall.mpr hR
  let hcpl : IsComplete (Metric.closedBall (0 : E) R_K) :=
    Metric.isClosed_closedBall.isComplete
  let hconv : Convex ℝ (Metric.closedBall (0 : E) R_K) := convex_closedBall 0 R_K
  let P : E → E := hilbertProjection (Metric.closedBall (0 : E) R_K) hne hcpl hconv
  have hP_lip : LipschitzWith 1 P :=
    lipschitzWith_one_hilbertProjection (Metric.closedBall (0 : E) R_K) hne hcpl hconv
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  push_cast
  rw [Real.coe_toNNReal R_K hR, dist_eq_norm, dist_eq_norm]
  let u : E := P x
  let v : E := P y
  have hu_mem : u ∈ Metric.closedBall (0 : E) R_K :=
    hilbertProjection_mem (Metric.closedBall (0 : E) R_K) hne hcpl hconv x
  have hv_mem : v ∈ Metric.closedBall (0 : E) R_K :=
    hilbertProjection_mem (Metric.closedBall (0 : E) R_K) hne hcpl hconv y
  have hu_norm : ‖u‖ ≤ R_K := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_mem
  have hv_norm : ‖v‖ ≤ R_K := by simpa [Metric.mem_closedBall, dist_zero_right] using hv_mem
  have huv_le : ‖u - v‖ ≤ ‖x - y‖ := by
    have h := hP_lip.dist_le_mul x y
    simpa [u, v, dist_eq_norm] using h
  have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) R_K := Metric.mem_closedBall_self hR
  have hgu_le : ‖g u‖ ≤ ‖g 0‖ + (L_g : ℝ) * R_K := by
    have hg0 : ‖g u - g 0‖ ≤ (L_g : ℝ) * ‖u‖ := by
      have h := hg_lip.dist_le_mul u hu_mem 0 h0_mem
      simpa [dist_eq_norm] using h
    calc ‖g u‖ = ‖g 0 + (g u - g 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖g 0‖ + ‖g u - g 0‖ := norm_add_le _ _
      _ ≤ ‖g 0‖ + (L_g : ℝ) * ‖u‖ := add_le_add_right hg0 _
      _ ≤ ‖g 0‖ + (L_g : ℝ) * R_K :=
          add_le_add_right (mul_le_mul_of_nonneg_left hu_norm L_g.coe_nonneg) _
  have hg_diff : ‖g u - g v‖ ≤ (L_g : ℝ) * ‖u - v‖ := by
    have h := hg_lip.dist_le_mul u hu_mem v hv_mem
    simpa [dist_eq_norm] using h
  have hAv_le : ‖A v + b‖ ≤ ‖A‖ * R_K + ‖b‖ := by
    calc ‖A v + b‖ ≤ ‖A v‖ + ‖b‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖v‖ + ‖b‖ := add_le_add_left (A.le_opNorm v) _
      _ ≤ ‖A‖ * R_K + ‖b‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg A)) _
  have hsplit : g u • (A u + b) - g v • (A v + b) =
      g u • A (u - v) + (g u - g v) • (A v + b) := by
    simp only [map_sub, sub_smul, smul_add, smul_sub]
    abel
  change ‖g u • (A u + b) - g v • (A v + b)‖ ≤
    ((‖g 0‖ + (L_g : ℝ) * R_K) * ‖A‖ + (L_g : ℝ) * (‖A‖ * R_K + ‖b‖)) * ‖x - y‖
  calc ‖g u • (A u + b) - g v • (A v + b)‖
      = ‖g u • A (u - v) + (g u - g v) • (A v + b)‖ := by rw [hsplit]
    _ ≤ ‖g u • A (u - v)‖ + ‖(g u - g v) • (A v + b)‖ := norm_add_le _ _
    _ = ‖g u‖ * ‖A (u - v)‖ + ‖g u - g v‖ * ‖A v + b‖ := by rw [norm_smul, norm_smul]
    _ ≤ (‖g 0‖ + (L_g : ℝ) * R_K) * (‖A‖ * ‖u - v‖) +
          ((L_g : ℝ) * ‖u - v‖) * (‖A‖ * R_K + ‖b‖) :=
        add_le_add (mul_le_mul hgu_le (A.le_opNorm (u - v)) (norm_nonneg _) (by positivity))
          (mul_le_mul hg_diff hAv_le (norm_nonneg _) (by positivity))
    _ = ((‖g 0‖ + (L_g : ℝ) * R_K) * ‖A‖ + (L_g : ℝ) * (‖A‖ * R_K + ‖b‖)) * ‖u - v‖ := by ring
    _ ≤ ((‖g 0‖ + (L_g : ℝ) * R_K) * ‖A‖ + (L_g : ℝ) * (‖A‖ * R_K + ‖b‖)) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left huv_le (by positivity)

/-- Unique solvability of `VI(K, fun y ↦ g y • (A y + b))` on a nonempty closed convex subset
`K ⊆ Metric.closedBall (0 : E) R_K` of a real Hilbert space via the globally Lipschitz radial
truncation `PaperLib.GameTheory.truncatedWeightedOp`. -/
theorem existsUnique_isVariationalInequalitySol_of_pos_weighted_affine
    {K : Set E} (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {R_K : ℝ} (hR : 0 ≤ R_K) (hK : K ⊆ Metric.closedBall (0 : E) R_K)
    {A : E →L[ℝ] E} {γ_A : ℝ} (hγ_A : 0 < γ_A)
    (hA : ∀ z : E, γ_A * ‖z‖ ^ 2 ≤ inner ℝ (A z) z) (b : E)
    {g : E → ℝ} {M : ℝ} {L_g : ℝ≥0} (hM : 0 < M)
    (hg_lo : ∀ z ∈ Metric.closedBall (0 : E) R_K, M ≤ g z)
    (hg_lip : LipschitzOnWith L_g g (Metric.closedBall (0 : E) R_K)) :
    ∃! y, IsVariationalInequalitySol K (fun y ↦ g y • (A y + b)) y := by
  have hspm := isStronglyPseudoMonotoneOperatorOn_truncatedWeighted
    hR hK hγ_A.le hA b hM hg_lo
  have hlip := lipschitzWith_truncatedWeighted hR A b hg_lip
  obtain ⟨yStar, hyStar, huniq⟩ :=
    existsUnique_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn_of_lipschitzWith
      hne hclosed hconv (mul_pos hM hγ_A) hspm hlip
  have heq := eqOn_truncatedWeightedOp hR hK g A b
  exact ⟨yStar, (isVariationalInequalitySol_congr heq).mp hyStar,
    fun y hy ↦ huniq y ((isVariationalInequalitySol_congr heq).mpr hy)⟩

end TruncatedWeighted

/-! ### Separation and Sharpness Witnesses -/

section Witnesses

/-- On `[0, ∞) ⊆ ℝ`, the nonlinear oscillatory map `y ↦ (2 + Real.sin y) * y` is `1`-strongly
pseudomonotone. -/
theorem isStronglyPseudoMonotoneOperatorOn_Ici_two_add_sin_mul :
    IsStronglyPseudoMonotoneOperatorOn (Set.Ici (0 : ℝ)) 1
      (fun y : ℝ ↦ (2 + Real.sin y) * y) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
  have hsin_x : 1 ≤ 2 + Real.sin x := by linarith [Real.neg_one_le_sin x]
  have hsin_y : 1 ≤ 2 + Real.sin y := by linarith [Real.neg_one_le_sin y]
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, one_mul] at hxy ⊢
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp only [sub_zero]
    nlinarith [sq_nonneg y]
  · have hpos : 0 < (2 + Real.sin x) * x := mul_pos (by linarith) hx_pos
    have hdiff : 0 ≤ y - x := nonneg_of_mul_nonneg_left hxy hpos
    have hy_ge : y - x ≤ y := by linarith
    calc (y - x) ^ 2 = (y - x) * (y - x) := sq (y - x)
      _ ≤ (y - x) * y := mul_le_mul_of_nonneg_left hy_ge hdiff
      _ ≤ (y - x) * ((2 + Real.sin y) * y) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hy0 hsin_y) hdiff

/-- On `[0, 3 * Real.pi / 2] ⊆ ℝ`, the continuous map `y ↦ (2 + Real.sin y) * y` is `1`-strongly
pseudomonotone. -/
theorem isStronglyPseudoMonotoneOperatorOn_Icc_two_add_sin_mul :
    IsStronglyPseudoMonotoneOperatorOn (Set.Icc (0 : ℝ) (3 * Real.pi / 2)) 1
      (fun y : ℝ ↦ (2 + Real.sin y) * y) :=
  isStronglyPseudoMonotoneOperatorOn_Ici_two_add_sin_mul.mono fun _ hy ↦ hy.1

/-- On `[0, 3 * Real.pi / 2] ⊆ ℝ`, the `1`-strongly pseudomonotone map `y ↦ (2 + Real.sin y) * y`
is not monotone, separating positive-modulus strong pseudomonotonicity from monotonicity. -/
theorem not_isMonotoneOperatorOn_Icc_two_add_sin_mul :
    ¬ IsMonotoneOperatorOn (Set.Icc (0 : ℝ) (3 * Real.pi / 2))
        (fun y : ℝ ↦ (2 + Real.sin y) * y) := by
  intro hmono
  have hpi : Real.pi ∈ Set.Icc (0 : ℝ) (3 * Real.pi / 2) :=
    ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have h7pi6 : 7 * Real.pi / 6 ∈ Set.Icc (0 : ℝ) (3 * Real.pi / 2) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hm := (isMonotoneOperatorOn_iff.mp hmono) (7 * Real.pi / 6) h7pi6 Real.pi hpi
  have hsin7 : Real.sin (7 * Real.pi / 6) = -1 / 2 := by
    have hrew : 7 * Real.pi / 6 = Real.pi / 6 + Real.pi := by ring
    rw [hrew, Real.sin_add_pi, Real.sin_pi_div_six]
    ring
  simp only [RCLike.inner_apply, conj_trivial, hsin7, Real.sin_pi] at hm
  nlinarith [Real.pi_pos, sq_pos_of_pos Real.pi_pos]

/-- Despite failing monotonicity on `[0, 3 * Real.pi / 2]`, the `1`-strongly pseudomonotone map
`y ↦ (2 + Real.sin y) * y` admits `0` as its unique variational inequality solution on
`[0, 3 * Real.pi / 2]`. -/
theorem isVariationalInequalitySol_Icc_two_add_sin_mul_iff {y : ℝ} :
    IsVariationalInequalitySol (Set.Icc (0 : ℝ) (3 * Real.pi / 2))
      (fun z : ℝ ↦ (2 + Real.sin z) * z) y ↔ y = 0 := by
  have h0_sol : IsVariationalInequalitySol (Set.Icc (0 : ℝ) (3 * Real.pi / 2))
      (fun z : ℝ ↦ (2 + Real.sin z) * z) 0 :=
    isVariationalInequalitySol_iff.mpr ⟨⟨le_rfl, by positivity⟩, fun _ _ ↦ by simp⟩
  exact ⟨fun hy ↦ eq_of_isVariationalInequalitySol_of_isStronglyPseudoMonotoneOperatorOn
    one_pos isStronglyPseudoMonotoneOperatorOn_Icc_two_add_sin_mul hy h0_sol,
    fun h ↦ h ▸ h0_sol⟩

/-- The zero operator is `0`-strongly pseudomonotone on every subset `K` of a real inner product
space. -/
theorem isStronglyPseudoMonotoneOperatorOn_zero_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Set E) :
    IsStronglyPseudoMonotoneOperatorOn K 0 (fun _ : E ↦ (0 : E)) :=
  fun _ _ _ _ _ ↦ by simp

/-- Sharpness of `0 < γ` for uniqueness: on `[0, 1] ⊆ ℝ`, the `0`-strongly pseudomonotone zero
operator admits distinct variational inequality solutions `0` and `1`. -/
theorem exists_ne_isVariationalInequalitySol_Icc_zero :
    IsStronglyPseudoMonotoneOperatorOn (Set.Icc (0 : ℝ) 1) 0 (fun _ : ℝ ↦ (0 : ℝ)) ∧
      ∃ y₁ y₂ : ℝ, y₁ ≠ y₂ ∧
        IsVariationalInequalitySol (Set.Icc (0 : ℝ) 1) (fun _ : ℝ ↦ (0 : ℝ)) y₁ ∧
        IsVariationalInequalitySol (Set.Icc (0 : ℝ) 1) (fun _ : ℝ ↦ (0 : ℝ)) y₂ :=
  ⟨isStronglyPseudoMonotoneOperatorOn_zero_zero _, 0, 1, zero_ne_one,
    isVariationalInequalitySol_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, fun _ _ ↦ by simp⟩,
    isVariationalInequalitySol_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, fun _ _ ↦ by simp⟩⟩

/-- Every constant operator `fun _ ↦ c` is `0`-strongly pseudomonotone on any subset `K` of a real
inner product space. -/
theorem isStronglyPseudoMonotoneOperatorOn_zero_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Set E) (c : E) :
    IsStronglyPseudoMonotoneOperatorOn K 0 (fun _ : E ↦ c) := by
  intro x _ y _ hxy
  simpa using hxy

/-- Sharpness of `0 < γ` for existence on unbounded closed convex domains: on `[0, ∞) ⊆ ℝ`, the
constant drift `fun _ ↦ -1` is `0`-strongly pseudomonotone and `0`-Lipschitz yet admits no
variational inequality solution. -/
theorem not_exists_isVariationalInequalitySol_Ici_const_neg_one :
    IsStronglyPseudoMonotoneOperatorOn (Set.Ici (0 : ℝ)) 0 (fun _ : ℝ ↦ (-1 : ℝ)) ∧
      LipschitzWith 0 (fun _ : ℝ ↦ (-1 : ℝ)) ∧
      ¬ ∃ y : ℝ, IsVariationalInequalitySol (Set.Ici (0 : ℝ)) (fun _ : ℝ ↦ (-1 : ℝ)) y := by
  refine ⟨isStronglyPseudoMonotoneOperatorOn_zero_const _ (-1), LipschitzWith.const (-1), ?_⟩
  rintro ⟨y, hy⟩
  have hy0 : 0 ≤ y := Set.mem_Ici.mp hy.mem
  have htest := hy.inner_nonneg (Set.mem_Ici.mpr (by linarith : 0 ≤ y + 1))
  simp only [add_sub_cancel_left, RCLike.inner_apply, conj_trivial] at htest
  norm_num at htest

end Witnesses

end GameTheory

end PaperLib
