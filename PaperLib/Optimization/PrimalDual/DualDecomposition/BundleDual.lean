module

public import PaperLib.Optimization.PrimalDual.DualDecomposition.Basic
public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Concave Cutting-Plane Bundle Models and Quasi-Newton Dual Ascent

Cutting-plane bundle models, smooth quadratic epigraph reformulations, hereditary negative
definiteness of concave BFGS updates, bundle-cut quadratic surrogates, and QNDA subproblem
attainment for constraint-coupled Lagrangian dual optimization:

1. **Concave cutting-plane models and linearization error**:
   `PaperLib.Optimization.concaveCuttingModel` over an arbitrary real inner-product space `H`,
   global over-approximation `PaperLib.Optimization.le_concaveCuttingModel`, exactness at bundle
   points `PaperLib.Optimization.concaveCuttingModel_self_eq`, concavity
   `PaperLib.Optimization.concaveOn_concaveCuttingModel`, continuity
   `PaperLib.Optimization.continuous_concaveCuttingModel`, linearization error
   `PaperLib.Optimization.linearizationError`, shifted cutting-plane identity
   `PaperLib.Optimization.concaveCuttingModel_eq_sub_linearizationError`, smooth epigraph
   equivalence `PaperLib.Optimization.isNonsmoothBTMOpt_iff_isSmoothBTMOpt`, and
   finite-dimensional attainment `PaperLib.Optimization.exists_isNonsmoothBTMOpt`.
2. **Negative-definite BFGS updates**: coordinate-space supergradients
   `PaperLib.Optimization.IsDotSupergradient` bridged to `PaperLib.Optimization.IsSupergradient` on
   `EuclideanSpace ℝ ι` (`PaperLib.Optimization.isDotSupergradient_iff_isSupergradient`), BFGS sign
   reflection `PaperLib.Optimization.bfgsUpdate_neg_eq_neg_bfgsUpdate`, negative definiteness of
   `-I` (`PaperLib.Optimization.isNegDef_neg_one`), hereditary negative definiteness
   `PaperLib.Optimization.isNegDef_bfgsUpdate`, secant equation
   `PaperLib.Optimization.bfgsUpdate_neg_mulVec`, and concave supergradient curvature
   `PaperLib.Optimization.dotProduct_sub_le_zero_of_isDotSupergradient`.
3. **Bundle-cut quadratic surrogates and QNDA attainment**:
   `PaperLib.Optimization.quadDualSurrogate`, anchor gradient
   `PaperLib.Optimization.hasGradientAt_quadDualSurrogate`, strict concavity for negative definite
   matrices `PaperLib.Optimization.strictConcaveOn_quadDualSurrogate_of_negDef`, bundle-cut set
   `PaperLib.Optimization.bundleCutSet`, anchor feasibility
   `PaperLib.Optimization.mem_bundleCutSet_self`, cutting-plane domination
   `PaperLib.Optimization.quadDualSurrogate_le_concaveCuttingModel_of_mem_bundleCutSet`, closedness
   `PaperLib.Optimization.isClosed_bundleCutSet`, trust-region compactness
   `PaperLib.Optimization.isCompact_bundleCutSet_inter_ball`, and global QNDA attainment
   `PaperLib.Optimization.exists_isMaxOn_qndaSubproblem`.
4. **Sharpness witnesses**: nonconvexity of a bundle-cut feasible set in `Fin 1 → ℝ`
   (`PaperLib.Optimization.exists_bundleCutSet_nonconvex_fin_one`) and failure of hereditary
   negative definiteness under zero curvature in `Fin 2 → ℝ`
   (`PaperLib.Optimization.not_isNegDef_bfgsUpdate_zero_curv_fin_two`).

All results rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Optimization.concaveCuttingModel`, `PaperLib.Optimization.linearizationError`,
  `PaperLib.Optimization.IsNonsmoothBTMOpt`, `PaperLib.Optimization.IsSmoothBTMOpt`.
- `PaperLib.Optimization.IsDotSupergradient`.
- `PaperLib.Optimization.quadDualSurrogate`, `PaperLib.Optimization.bundleCutSet`.

## Main results

- `PaperLib.Optimization.le_concaveCuttingModel`,
  `PaperLib.Optimization.concaveCuttingModel_self_eq`,
  `PaperLib.Optimization.concaveOn_concaveCuttingModel`,
  `PaperLib.Optimization.continuous_concaveCuttingModel`,
  `PaperLib.Optimization.linearizationError_self`,
  `PaperLib.Optimization.linearizationError_nonpos_of_isSupergradient`,
  `PaperLib.Optimization.concaveCuttingModel_eq_sub_linearizationError`,
  `PaperLib.Optimization.isNonsmoothBTMOpt_iff_isSmoothBTMOpt`,
  `PaperLib.Optimization.exists_isNonsmoothBTMOpt`.
- `PaperLib.Optimization.isDotSupergradient_iff_isSupergradient`,
  `PaperLib.Optimization.bfgsUpdate_neg_eq_neg_bfgsUpdate`,
  `PaperLib.Optimization.isNegDef_neg_one`, `PaperLib.Optimization.isNegDef_bfgsUpdate`,
  `PaperLib.Optimization.bfgsUpdate_neg_mulVec`,
  `PaperLib.Optimization.dotProduct_sub_le_zero_of_isDotSupergradient`.
- `PaperLib.Optimization.quadDualSurrogate_self`,
  `PaperLib.Optimization.hasGradientAt_quadDualSurrogate_at`,
  `PaperLib.Optimization.hasGradientAt_quadDualSurrogate`,
  `PaperLib.Optimization.strictConcaveOn_quadDualSurrogate_of_negDef`,
  `PaperLib.Optimization.mem_bundleCutSet_self`,
  `PaperLib.Optimization.quadDualSurrogate_le_concaveCuttingModel_of_mem_bundleCutSet`,
  `PaperLib.Optimization.isClosed_bundleCutSet`,
  `PaperLib.Optimization.isCompact_bundleCutSet_inter_ball`,
  `PaperLib.Optimization.exists_isMaxOn_qndaSubproblem`.
- `PaperLib.Optimization.exists_bundleCutSet_nonconvex_fin_one`,
  `PaperLib.Optimization.not_isNegDef_bfgsUpdate_zero_curv_fin_two`.

## References

- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`.
- C. C. Carøe and R. Schultz, *Dual decomposition in stochastic integer programming*,
  Operations Research Letters, 1999, `doi:10.1016/s0167-6377(98)00050-9`.
- P. Giselsson, M. D. Doan, T. Keviczky, B. De Schutter, and A. Rantzer, *Accelerated gradient
  methods and dual decomposition in distributed model predictive control*, Automatica, 2013,
  `doi:10.1016/j.automatica.2013.01.009`.
- Q. Shi and M. Hong, *Penalty Dual Decomposition Method for Nonsmooth Nonconvex
  Optimization—Part I: Algorithms and Convergence Analysis*, IEEE Transactions on Signal
  Processing, 2020, `doi:10.1109/tsp.2020.3001906`.
-/

public section

open scoped InnerProductSpace Matrix
open Optimization (bfgsUpdate bfgsUpdate_apply bfgsUpdate_mulVec bfgsUpdate_mulVec_eq
  posDef_bfgsUpdate)

namespace PaperLib.Optimization

/-! ### 1. Concave Cutting-Plane Model and Linearization Error -/

section CuttingPlaneModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Concave cutting-plane model `W.inf' hW (fun l ↦ φ (lamHist l) + ⟪sHist l, lam - lamHist l⟫_ℝ)`
associated with a nonempty finite bundle indexed by `W`. -/
noncomputable def concaveCuttingModel {κ : Type*} (W : Finset κ) (hW : W.Nonempty)
    (φ : H → ℝ) (lamHist sHist : κ → H) (lam : H) : ℝ :=
  W.inf' hW (fun l ↦ φ (lamHist l) + ⟪sHist l, lam - lamHist l⟫_ℝ)

lemma concaveCuttingModel_def {κ : Type*} (W : Finset κ) (hW : W.Nonempty)
    (φ : H → ℝ) (lamHist sHist : κ → H) (lam : H) :
    concaveCuttingModel W hW φ lamHist sHist lam =
      W.inf' hW (fun l ↦ φ (lamHist l) + ⟪sHist l, lam - lamHist l⟫_ℝ) := by rfl

@[grind =] lemma concaveCuttingModel_apply {κ : Type*} (W : Finset κ) (hW : W.Nonempty)
    (φ : H → ℝ) (lamHist sHist : κ → H) (lam : H) :
    concaveCuttingModel W hW φ lamHist sHist lam =
      W.inf' hW (fun l ↦ φ (lamHist l) + ⟪sHist l, lam - lamHist l⟫_ℝ) := by rfl

/-- Cutting-plane over-approximation: when every bundle slope `sHist l` is a supergradient of `φ`
at `lamHist l`, `φ lam ≤ concaveCuttingModel W hW φ lamHist sHist lam` everywhere. -/
theorem le_concaveCuttingModel {κ : Type*} {W : Finset κ} (hW : W.Nonempty)
    {φ : H → ℝ} {lamHist sHist : κ → H}
    (hSup : ∀ l ∈ W, IsSupergradient φ (lamHist l) (sHist l)) (lam : H) :
    φ lam ≤ concaveCuttingModel W hW φ lamHist sHist lam := by
  rw [concaveCuttingModel_apply]
  exact Finset.le_inf' hW _ fun l hl ↦ isSupergradient_iff.mp (hSup l hl) lam

/-- Exactness at any active bundle point: if `l₀ ∈ W` has `lamHist l₀ = lam₀` and all bundle
entries carry valid supergradients, then `concaveCuttingModel W hW φ lamHist sHist lam₀ = φ lam₀`.
-/
theorem concaveCuttingModel_self_eq {κ : Type*} {W : Finset κ} (hW : W.Nonempty)
    {φ : H → ℝ} {lamHist sHist : κ → H}
    (hSup : ∀ l ∈ W, IsSupergradient φ (lamHist l) (sHist l))
    {l₀ : κ} (hl₀ : l₀ ∈ W) {lam₀ : H} (hLam : lamHist l₀ = lam₀) :
    concaveCuttingModel W hW φ lamHist sHist lam₀ = φ lam₀ := by
  refine le_antisymm ?_ (le_concaveCuttingModel hW hSup lam₀)
  rw [concaveCuttingModel_apply]
  have hLe := Finset.inf'_le (f := fun l ↦ φ (lamHist l) + ⟪sHist l, lam₀ - lamHist l⟫_ℝ) hl₀
  rw [hLam, sub_self, inner_zero_right, add_zero] at hLe
  exact hLe

/-- Concavity of the cutting-plane model `concaveCuttingModel W hW φ lamHist sHist` on `Set.univ`.
-/
theorem concaveOn_concaveCuttingModel {κ : Type*} (W : Finset κ) (hW : W.Nonempty)
    (φ : H → ℝ) (lamHist sHist : κ → H) :
    ConcaveOn ℝ Set.univ (concaveCuttingModel W hW φ lamHist sHist) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [concaveCuttingModel_apply, smul_eq_mul]
  refine Finset.le_inf' hW _ fun l hl ↦ ?_
  have hx : W.inf' hW (fun k ↦ φ (lamHist k) + ⟪sHist k, x - lamHist k⟫_ℝ) ≤
      φ (lamHist l) + ⟪sHist l, x - lamHist l⟫_ℝ :=
    Finset.inf'_le _ hl
  have hy : W.inf' hW (fun k ↦ φ (lamHist k) + ⟪sHist k, y - lamHist k⟫_ℝ) ≤
      φ (lamHist l) + ⟪sHist l, y - lamHist l⟫_ℝ :=
    Finset.inf'_le _ hl
  have hComb : a • x + b • y - lamHist l = a • (x - lamHist l) + b • (y - lamHist l) := by
    have h1 : lamHist l = (a + b) • lamHist l := by rw [hab, one_smul]
    conv_lhs => rw [h1]
    rw [add_smul, smul_sub, smul_sub]
    abel
  have hLin : φ (lamHist l) + ⟪sHist l, a • x + b • y - lamHist l⟫_ℝ =
      a * (φ (lamHist l) + ⟪sHist l, x - lamHist l⟫_ℝ) +
        b * (φ (lamHist l) + ⟪sHist l, y - lamHist l⟫_ℝ) := by
    rw [hComb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hPhi : φ (lamHist l) = a * φ (lamHist l) + b * φ (lamHist l) := by
      rw [← add_mul, hab, one_mul]
    conv_lhs => rw [hPhi]
    ring
  rw [hLin]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- Continuity of the cutting-plane model `concaveCuttingModel W hW φ lamHist sHist`. -/
theorem continuous_concaveCuttingModel {κ : Type*} (W : Finset κ) (hW : W.Nonempty)
    (φ : H → ℝ) (lamHist sHist : κ → H) :
    Continuous (concaveCuttingModel W hW φ lamHist sHist) := by
  change Continuous fun lam ↦ concaveCuttingModel W hW φ lamHist sHist lam
  simp only [concaveCuttingModel_apply]
  refine Continuous.finset_inf'_apply hW fun l _ ↦ ?_
  fun_prop

/-- Linearization error `φ lam₀ - φ lam_l - ⟪s_l, lam₀ - lam_l⟫_ℝ` of a cutting plane `(lam_l, s_l)`
relative to an anchor `lam₀`. -/
def linearizationError (φ : H → ℝ) (lam₀ lam_l s_l : H) : ℝ :=
  φ lam₀ - φ lam_l - ⟪s_l, lam₀ - lam_l⟫_ℝ

lemma linearizationError_def (φ : H → ℝ) (lam₀ lam_l s_l : H) :
    linearizationError φ lam₀ lam_l s_l = φ lam₀ - φ lam_l - ⟪s_l, lam₀ - lam_l⟫_ℝ := by rfl

@[grind =] lemma linearizationError_apply (φ : H → ℝ) (lam₀ lam_l s_l : H) :
    linearizationError φ lam₀ lam_l s_l = φ lam₀ - φ lam_l - ⟪s_l, lam₀ - lam_l⟫_ℝ := by rfl

/-- Vanishing of the linearization error when the bundle point equals the anchor `lam₀`. -/
theorem linearizationError_self (φ : H → ℝ) (lam₀ s_l : H) :
    linearizationError φ lam₀ lam₀ s_l = 0 := by
  simp [linearizationError_apply]

/-- Nonpositivity of `linearizationError φ lam₀ lam_l s_l` when `s_l` is a supergradient of `φ` at
`lam_l`. -/
theorem linearizationError_nonpos_of_isSupergradient {φ : H → ℝ} {lam₀ lam_l s_l : H}
    (hSup : IsSupergradient φ lam_l s_l) :
    linearizationError φ lam₀ lam_l s_l ≤ 0 := by
  have h := isSupergradient_iff.mp hSup lam₀
  rw [linearizationError_apply]
  linarith

/-- Linearization-error shift representation of `concaveCuttingModel` anchored at `lam₀`. -/
theorem concaveCuttingModel_eq_sub_linearizationError {κ : Type*} (W : Finset κ) (hW : W.Nonempty)
    (φ : H → ℝ) (lamHist sHist : κ → H) (lam₀ lam : H) :
    concaveCuttingModel W hW φ lamHist sHist lam =
      W.inf' hW (fun l ↦
        φ lam₀ + ⟪sHist l, lam - lam₀⟫_ℝ - linearizationError φ lam₀ (lamHist l) (sHist l)) := by
  rw [concaveCuttingModel_apply]
  have hFun :
      (fun l ↦ φ (lamHist l) + ⟪sHist l, lam - lamHist l⟫_ℝ) =
        (fun l ↦
          φ lam₀ + ⟪sHist l, lam - lam₀⟫_ℝ - linearizationError φ lam₀ (lamHist l) (sHist l)) := by
    ext l
    rw [linearizationError_apply]
    have hSub : lam - lamHist l = (lam - lam₀) + (lam₀ - lamHist l) := by abel
    rw [hSub, inner_add_right]
    ring
  rw [hFun]

/-- Optimality predicate for the nonsmooth bundle trust-region subproblem: `p` satisfies
`‖p‖ ^ 2 ≤ α` and maximizes `q ↦ concaveCuttingModel W hW φ lamHist sHist (lam₀ + q)` over
`{q | ‖q‖ ^ 2 ≤ α}`. -/
def IsNonsmoothBTMOpt {κ : Type*} (W : Finset κ) (hW : W.Nonempty)
    (φ : H → ℝ) (lamHist sHist : κ → H) (lam₀ : H) (α : ℝ) (p : H) : Prop :=
  ‖p‖ ^ 2 ≤ α ∧
    ∀ q : H, ‖q‖ ^ 2 ≤ α →
      concaveCuttingModel W hW φ lamHist sHist (lam₀ + q) ≤
        concaveCuttingModel W hW φ lamHist sHist (lam₀ + p)

lemma isNonsmoothBTMOpt_def {κ : Type*} (W : Finset κ) (hW : W.Nonempty)
    (φ : H → ℝ) (lamHist sHist : κ → H) (lam₀ : H) (α : ℝ) (p : H) :
    IsNonsmoothBTMOpt W hW φ lamHist sHist lam₀ α p =
      (‖p‖ ^ 2 ≤ α ∧
        ∀ q : H, ‖q‖ ^ 2 ≤ α →
          concaveCuttingModel W hW φ lamHist sHist (lam₀ + q) ≤
            concaveCuttingModel W hW φ lamHist sHist (lam₀ + p)) := by rfl

lemma isNonsmoothBTMOpt_iff {κ : Type*} {W : Finset κ} {hW : W.Nonempty}
    {φ : H → ℝ} {lamHist sHist : κ → H} {lam₀ : H} {α : ℝ} {p : H} :
    IsNonsmoothBTMOpt W hW φ lamHist sHist lam₀ α p ↔
      ‖p‖ ^ 2 ≤ α ∧
        ∀ q : H, ‖q‖ ^ 2 ≤ α →
          concaveCuttingModel W hW φ lamHist sHist (lam₀ + q) ≤
            concaveCuttingModel W hW φ lamHist sHist (lam₀ + p) := by exact Iff.rfl

/-- Optimality predicate for the smooth epigraph reformulation of the bundle trust-region
subproblem: `(p, v)` maximizes `(q, v') ↦ v'` subject to `‖q‖ ^ 2 ≤ α` and
`v' ≤ ⟪sHist l, q⟫_ℝ - β l` for all `l ∈ W`. -/
def IsSmoothBTMOpt {κ : Type*} (W : Finset κ) (sHist : κ → H) (β : κ → ℝ)
    (α : ℝ) (p : H) (v : ℝ) : Prop :=
  ‖p‖ ^ 2 ≤ α ∧
    (∀ l ∈ W, v ≤ ⟪sHist l, p⟫_ℝ - β l) ∧
    ∀ q : H, ∀ v' : ℝ, ‖q‖ ^ 2 ≤ α → (∀ l ∈ W, v' ≤ ⟪sHist l, q⟫_ℝ - β l) → v' ≤ v

lemma isSmoothBTMOpt_def {κ : Type*} (W : Finset κ) (sHist : κ → H) (β : κ → ℝ)
    (α : ℝ) (p : H) (v : ℝ) :
    IsSmoothBTMOpt W sHist β α p v =
      (‖p‖ ^ 2 ≤ α ∧
        (∀ l ∈ W, v ≤ ⟪sHist l, p⟫_ℝ - β l) ∧
        ∀ q : H, ∀ v' : ℝ, ‖q‖ ^ 2 ≤ α → (∀ l ∈ W, v' ≤ ⟪sHist l, q⟫_ℝ - β l) → v' ≤ v) := by rfl

lemma isSmoothBTMOpt_iff {κ : Type*} {W : Finset κ} {sHist : κ → H} {β : κ → ℝ}
    {α : ℝ} {p : H} {v : ℝ} :
    IsSmoothBTMOpt W sHist β α p v ↔
      ‖p‖ ^ 2 ≤ α ∧
        (∀ l ∈ W, v ≤ ⟪sHist l, p⟫_ℝ - β l) ∧
        ∀ q : H, ∀ v' : ℝ, ‖q‖ ^ 2 ≤ α → (∀ l ∈ W, v' ≤ ⟪sHist l, q⟫_ℝ - β l) → v' ≤ v := by
  exact Iff.rfl

private lemma inf'_const_add {κ : Type*} (W : Finset κ) (hW : W.Nonempty) (c : ℝ) (f : κ → ℝ) :
    W.inf' hW (fun l ↦ c + f l) = c + W.inf' hW f := by
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add']
    exact Finset.le_inf' hW _ fun l hl ↦ sub_le_iff_le_add'.mpr (Finset.inf'_le _ hl)
  · refine Finset.le_inf' hW _ fun l hl ↦ ?_
    exact add_le_add le_rfl (Finset.inf'_le _ hl)

private lemma concaveCuttingModel_sub_eq_inf' {κ : Type*} (W : Finset κ) (hW : W.Nonempty)
    (φ : H → ℝ) (lamHist sHist : κ → H) (lam₀ q : H) :
    concaveCuttingModel W hW φ lamHist sHist (lam₀ + q) - φ lam₀ =
      W.inf' hW (fun l ↦ ⟪sHist l, q⟫_ℝ - linearizationError φ lam₀ (lamHist l) (sHist l)) := by
  rw [concaveCuttingModel_eq_sub_linearizationError W hW φ lamHist sHist lam₀ (lam₀ + q)]
  have hFun :
      (fun l ↦ φ lam₀ + ⟪sHist l, lam₀ + q - lam₀⟫_ℝ -
          linearizationError φ lam₀ (lamHist l) (sHist l)) =
        (fun l ↦ φ lam₀ + (⟪sHist l, q⟫_ℝ - linearizationError φ lam₀ (lamHist l) (sHist l))) := by
    ext l
    rw [add_sub_cancel_left]
    ring
  rw [hFun, inf'_const_add, add_sub_cancel_left]

/-- Exact equivalence between the nonsmooth cutting-plane trust-region subproblem and its smooth
linear-inequality epigraph reformulation. -/
theorem isNonsmoothBTMOpt_iff_isSmoothBTMOpt {κ : Type*} (W : Finset κ) (hW : W.Nonempty)
    (φ : H → ℝ) (lamHist sHist : κ → H) (lam₀ : H) (α : ℝ) (p : H) :
    IsNonsmoothBTMOpt W hW φ lamHist sHist lam₀ α p ↔
      IsSmoothBTMOpt W sHist (fun l ↦ linearizationError φ lam₀ (lamHist l) (sHist l)) α p
        (concaveCuttingModel W hW φ lamHist sHist (lam₀ + p) - φ lam₀) := by
  rw [isNonsmoothBTMOpt_iff, isSmoothBTMOpt_iff]
  constructor
  · rintro ⟨hp, hMax⟩
    refine ⟨hp, fun l hl ↦ ?_, fun q v' hq hv' ↦ ?_⟩
    · rw [concaveCuttingModel_sub_eq_inf']
      exact Finset.inf'_le _ hl
    · have hvLe : v' ≤ concaveCuttingModel W hW φ lamHist sHist (lam₀ + q) - φ lam₀ := by
        rw [concaveCuttingModel_sub_eq_inf']
        exact Finset.le_inf' hW _ hv'
      linarith [hMax q hq]
  · rintro ⟨hp, _, hMax⟩
    refine ⟨hp, fun q hq ↦ ?_⟩
    have hqLe := hMax q (concaveCuttingModel W hW φ lamHist sHist (lam₀ + q) - φ lam₀) hq
      fun l hl ↦ by
        rw [concaveCuttingModel_sub_eq_inf']
        exact Finset.inf'_le _ hl
    linarith

/-- Existence of an optimal trust-region step for the nonsmooth cutting-plane model whenever `H`
is finite-dimensional and `0 ≤ α`. -/
theorem exists_isNonsmoothBTMOpt [FiniteDimensional ℝ H]
    {κ : Type*} (W : Finset κ) (hW : W.Nonempty)
    (φ : H → ℝ) (lamHist sHist : κ → H) (lam₀ : H) {α : ℝ} (hα : 0 ≤ α) :
    ∃ p : H, IsNonsmoothBTMOpt W hW φ lamHist sHist lam₀ α p := by
  let B : Set H := Metric.closedBall (0 : H) (Real.sqrt α)
  have hBeq : B = {q : H | ‖q‖ ^ 2 ≤ α} := by
    ext q
    simp only [B, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    rw [Real.le_sqrt (norm_nonneg _) hα]
  have hBne : B.Nonempty := ⟨0, by rw [hBeq]; simp [hα]⟩
  have hBcomp : IsCompact B := isCompact_closedBall 0 (Real.sqrt α)
  have hCont : Continuous (fun q : H ↦ concaveCuttingModel W hW φ lamHist sHist (lam₀ + q)) :=
    (continuous_concaveCuttingModel W hW φ lamHist sHist).comp (continuous_const.add continuous_id)
  obtain ⟨p, hpMem, hpMax⟩ := hBcomp.exists_isMaxOn hBne hCont.continuousOn
  rw [hBeq] at hpMem hpMax
  exact ⟨p, isNonsmoothBTMOpt_iff.mpr ⟨hpMem, fun q hq ↦ hpMax hq⟩⟩

end CuttingPlaneModel

/-! ### 2. Negative-Definite BFGS Update -/

section NegDefBFGS

variable {ι : Type*} [Fintype ι]

/-- Coordinate-space supergradient predicate: `ξ` is a supergradient of `φ : (ι → ℝ) → ℝ` at `χ₀`
if `φ χ ≤ φ χ₀ + ξ ⬝ᵥ (χ - χ₀)` for all `χ : ι → ℝ`. -/
def IsDotSupergradient (φ : (ι → ℝ) → ℝ) (χ₀ ξ : ι → ℝ) : Prop :=
  ∀ χ : ι → ℝ, φ χ ≤ φ χ₀ + ξ ⬝ᵥ (χ - χ₀)

lemma isDotSupergradient_def (φ : (ι → ℝ) → ℝ) (χ₀ ξ : ι → ℝ) :
    IsDotSupergradient φ χ₀ ξ = (∀ χ : ι → ℝ, φ χ ≤ φ χ₀ + ξ ⬝ᵥ (χ - χ₀)) := by rfl

lemma isDotSupergradient_iff {φ : (ι → ℝ) → ℝ} {χ₀ ξ : ι → ℝ} :
    IsDotSupergradient φ χ₀ ξ ↔ ∀ χ : ι → ℝ, φ χ ≤ φ χ₀ + ξ ⬝ᵥ (χ - χ₀) := by exact Iff.rfl

private lemma euclidean_inner_toLp (x y : ι → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct_comm]

/-- Bridge between coordinate-space supergradients `PaperLib.Optimization.IsDotSupergradient` and
Hilbert-space supergradients `PaperLib.Optimization.IsSupergradient` on `EuclideanSpace ℝ ι` via
`WithLp.toLp 2`. -/
theorem isDotSupergradient_iff_isSupergradient (φ : (ι → ℝ) → ℝ) (χ₀ ξ : ι → ℝ) :
    IsDotSupergradient φ χ₀ ξ ↔
      IsSupergradient (fun z : EuclideanSpace ℝ ι ↦ φ z.ofLp)
        (WithLp.toLp 2 χ₀) (WithLp.toLp 2 ξ) := by
  rw [isDotSupergradient_iff, isSupergradient_iff]
  constructor
  · intro h z
    have hSub : z - WithLp.toLp 2 χ₀ = WithLp.toLp 2 (z.ofLp - χ₀) := rfl
    rw [hSub, euclidean_inner_toLp]
    exact h z.ofLp
  · intro h χ
    have hSub : WithLp.toLp 2 χ - WithLp.toLp 2 χ₀ = WithLp.toLp 2 (χ - χ₀) := rfl
    have hZ := h (WithLp.toLp 2 χ)
    dsimp only at hZ
    rw [hSub, euclidean_inner_toLp] at hZ
    exact hZ

/-- Sign reflection identity for `Optimization.bfgsUpdate`: negating both the matrix and the
secant gradient difference negates the update. -/
theorem bfgsUpdate_neg_eq_neg_bfgsUpdate (B : Matrix ι ι ℝ) (s y : ι → ℝ) :
    bfgsUpdate B s y = -bfgsUpdate (-B) s (-y) := by
  ext i j
  simp only [bfgsUpdate_apply, Matrix.neg_apply, Matrix.neg_mulVec, Pi.neg_apply,
    dotProduct_neg, neg_dotProduct, one_div, div_neg, mul_neg, neg_mul, neg_neg]
  ring

/-- Hereditary negative definiteness of the primal BFGS update: if `-B` is positive definite,
`s ≠ 0`, and `y ⬝ᵥ s < 0`, then `-(bfgsUpdate B s y)` is positive definite. -/
theorem isNegDef_bfgsUpdate {B : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hB : (-B).PosDef) (hs : s ≠ 0) (hys : y ⬝ᵥ s < 0) :
    (-(bfgsUpdate B s y)).PosDef := by
  rw [bfgsUpdate_neg_eq_neg_bfgsUpdate, neg_neg]
  have hNegCurv : 0 < (-y) ⬝ᵥ s := by
    rw [neg_dotProduct]
    linarith
  exact posDef_bfgsUpdate hB hs hNegCurv

/-- Secant equation for negative-definite BFGS updates: if `-B` is positive definite, `s ≠ 0`,
and `y ⬝ᵥ s < 0`, then `bfgsUpdate B s y *ᵥ s = y`. -/
theorem bfgsUpdate_neg_mulVec {B : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hB : (-B).PosDef) (hs : s ≠ 0) (hys : y ⬝ᵥ s < 0) :
    bfgsUpdate B s y *ᵥ s = y := by
  have hPos : 0 < s ⬝ᵥ ((-B) *ᵥ s) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hs
  rw [Matrix.neg_mulVec, dotProduct_neg] at hPos
  exact bfgsUpdate_mulVec (by linarith) hys.ne

/-- Concave curvature inequality: for supergradients `g₀` at `lam₀` and `g₁` at `lam₁` of any
function `φ : (ι → ℝ) → ℝ`, `(g₁ - g₀) ⬝ᵥ (lam₁ - lam₀) ≤ 0`. -/
theorem dotProduct_sub_le_zero_of_isDotSupergradient {φ : (ι → ℝ) → ℝ}
    {lam₀ lam₁ g₀ g₁ : ι → ℝ}
    (hg₀ : IsDotSupergradient φ lam₀ g₀) (hg₁ : IsDotSupergradient φ lam₁ g₁) :
    (g₁ - g₀) ⬝ᵥ (lam₁ - lam₀) ≤ 0 := by
  have h0 := hg₀ lam₁
  have h1 := hg₁ lam₀
  have hNeg : g₁ ⬝ᵥ (lam₀ - lam₁) = -(g₁ ⬝ᵥ (lam₁ - lam₀)) := by
    rw [← neg_sub lam₁ lam₀, dotProduct_neg]
  rw [hNeg] at h1
  rw [sub_dotProduct]
  linarith

end NegDefBFGS

/-- The negative identity matrix `-1 : Matrix ι ι ℝ` is negative definite (`(-(-1)).PosDef`). -/
theorem isNegDef_neg_one {ι : Type*} [DecidableEq ι] : (-(-(1 : Matrix ι ι ℝ))).PosDef := by
  rw [neg_neg]
  exact Matrix.PosDef.one

/-! ### 3. Bundle-Cut Quadratic Surrogate and QNDA Attainment -/

section QNDASurrogate

variable {ι : Type*} [Fintype ι]

/-- Quasi-Newton quadratic surrogate
`(1 / 2) * ((lam - lam₀) ⬝ᵥ (B *ᵥ (lam - lam₀))) + s₀ ⬝ᵥ (lam - lam₀) + φ lam₀`
anchored at `(lam₀, s₀)`. -/
noncomputable def quadDualSurrogate (φ : (ι → ℝ) → ℝ) (B : Matrix ι ι ℝ)
    (lam₀ s₀ lam : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((lam - lam₀) ⬝ᵥ (B *ᵥ (lam - lam₀))) + s₀ ⬝ᵥ (lam - lam₀) + φ lam₀

lemma quadDualSurrogate_def (φ : (ι → ℝ) → ℝ) (B : Matrix ι ι ℝ) (lam₀ s₀ lam : ι → ℝ) :
    quadDualSurrogate φ B lam₀ s₀ lam =
      (1 / 2 : ℝ) * ((lam - lam₀) ⬝ᵥ (B *ᵥ (lam - lam₀))) + s₀ ⬝ᵥ (lam - lam₀) + φ lam₀ := by rfl

@[grind =] lemma quadDualSurrogate_apply (φ : (ι → ℝ) → ℝ) (B : Matrix ι ι ℝ)
    (lam₀ s₀ lam : ι → ℝ) :
    quadDualSurrogate φ B lam₀ s₀ lam =
      (1 / 2 : ℝ) * ((lam - lam₀) ⬝ᵥ (B *ᵥ (lam - lam₀))) + s₀ ⬝ᵥ (lam - lam₀) + φ lam₀ := by rfl

/-- Zero-order matching at the anchor: `quadDualSurrogate φ B lam₀ s₀ lam₀ = φ lam₀`. -/
theorem quadDualSurrogate_self (φ : (ι → ℝ) → ℝ) (B : Matrix ι ι ℝ) (lam₀ s₀ : ι → ℝ) :
    quadDualSurrogate φ B lam₀ s₀ lam₀ = φ lam₀ := by
  simp [quadDualSurrogate_apply]

private lemma continuous_mulVec_fun (B : Matrix ι ι ℝ) :
    Continuous (fun x : ι → ℝ ↦ B *ᵥ x) := by
  rw [continuous_pi_iff]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

private lemma continuous_dotProduct_fun :
    Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 ⬝ᵥ p.2) := by
  simp only [dotProduct]
  fun_prop

private lemma continuous_quadDualSurrogate (φ : (ι → ℝ) → ℝ) (B : Matrix ι ι ℝ)
    (lam₀ s₀ : ι → ℝ) :
    Continuous (quadDualSurrogate φ B lam₀ s₀) := by
  change Continuous fun lam ↦ quadDualSurrogate φ B lam₀ s₀ lam
  simp only [quadDualSurrogate_apply]
  have hDiff : Continuous (fun lam : ι → ℝ ↦ lam - lam₀) := continuous_id.sub continuous_const
  have hQuad : Continuous (fun lam : ι → ℝ ↦ (lam - lam₀) ⬝ᵥ (B *ᵥ (lam - lam₀))) :=
    continuous_dotProduct_fun.comp (hDiff.prodMk ((continuous_mulVec_fun B).comp hDiff))
  have hLin : Continuous (fun lam : ι → ℝ ↦ s₀ ⬝ᵥ (lam - lam₀)) :=
    continuous_dotProduct_fun.comp (continuous_const.prodMk hDiff)
  exact ((continuous_const.mul hQuad).add hLin).add continuous_const

/-- Full Euclidean gradient of `quadDualSurrogate` at any point `z : EuclideanSpace ℝ ι` when `B`
is symmetric: `∇ φ_B(z) = WithLp.toLp 2 (B *ᵥ (z.ofLp - lam₀) + s₀)`. -/
theorem hasGradientAt_quadDualSurrogate_at {φ : (ι → ℝ) → ℝ} {B : Matrix ι ι ℝ}
    (hB : B.IsSymm) (lam₀ s₀ : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    HasGradientAt (fun w : EuclideanSpace ℝ ι ↦ quadDualSurrogate φ B lam₀ s₀ w.ofLp)
      (WithLp.toLp 2 (B *ᵥ (z.ofLp - lam₀) + s₀)) z := by
  let Llin : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun u ↦ WithLp.toLp 2 (B *ᵥ u.ofLp)
      map_add' := fun u v ↦ by
        apply WithLp.ofLp_injective 2
        simpa using Matrix.mulVec_add B u.ofLp v.ofLp
      map_smul' := fun c u ↦ by
        apply WithLp.ofLp_injective 2
        simpa using Matrix.mulVec_smul B c u.ofLp }
  have hLcont : Continuous Llin :=
    (PiLp.continuous_toLp 2 _).comp ((continuous_mulVec_fun B).comp (PiLp.continuous_ofLp 2 _))
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := ⟨Llin, hLcont⟩
  let z₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 lam₀
  let g₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 s₀
  have hRewrite :
      (fun w : EuclideanSpace ℝ ι ↦ quadDualSurrogate φ B lam₀ s₀ w.ofLp) =
        fun w : EuclideanSpace ℝ ι ↦
          (1 / 2 : ℝ) * ⟪w - z₀, L (w - z₀)⟫_ℝ + (⟪g₀, w - z₀⟫_ℝ + φ lam₀) := by
    ext w
    simp only [quadDualSurrogate_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hLof : (L (w - z₀)).ofLp = B *ᵥ (w.ofLp - lam₀) := rfl
    have hzof : (w - z₀).ofLp = w.ofLp - lam₀ := rfl
    have hgof : g₀.ofLp = s₀ := rfl
    rw [hLof, hzof, hgof, dotProduct_comm (B *ᵥ (w.ofLp - lam₀)),
      dotProduct_comm (w.ofLp - lam₀) s₀]
    ring
  rw [hRewrite]
  have hDiff : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ w - z₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) z :=
    (hasFDerivAt_id z).sub_const z₀
  have hLdiff : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ L (w - z₀)) L z := by
    simpa [Function.comp_def, ContinuousLinearMap.comp_id] using L.hasFDerivAt.comp z hDiff
  have hInner :
      HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ ⟪w - z₀, L (w - z₀)⟫_ℝ)
        ((fderivInnerCLM ℝ (z - z₀, L (z - z₀))).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod L)) z :=
    hDiff.inner ℝ hLdiff
  have hSymmInner : ∀ h : EuclideanSpace ℝ ι,
      ⟪z - z₀, L h⟫_ℝ = ⟪L (z - z₀), h⟫_ℝ := by
    intro h
    change ⟪WithLp.toLp 2 (z.ofLp - lam₀), WithLp.toLp 2 (B *ᵥ h.ofLp)⟫_ℝ =
      ⟪WithLp.toLp 2 (B *ᵥ (z.ofLp - lam₀)), WithLp.toLp 2 h.ofLp⟫_ℝ
    rw [euclidean_inner_toLp, euclidean_inner_toLp, hB.dotProduct_mulVec_comm, dotProduct_comm]
  have hQuadGrad :
      HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪w - z₀, L (w - z₀)⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (L (z - z₀))) z := by
    convert hInner.const_mul (1 / 2 : ℝ) using 1
    ext h
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      InnerProductSpace.toDual_apply_apply, hSymmInner h, real_inner_comm h (L (z - z₀))]
    ring
  have hLinGrad :
      HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ ⟪g₀, w - z₀⟫_ℝ + φ lam₀)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g₀) z := by
    have hAff :
        HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ ⟪g₀, w - z₀⟫_ℝ)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g₀) z := by
      have hC := (hasFDerivAt_const g₀ z).inner ℝ hDiff
      convert hC using 1
      ext h
      simp [fderivInnerCLM_apply]
    exact hAff.add_const (φ lam₀)
  have hSum := hQuadGrad.add hLinGrad
  have hGradVec : L (z - z₀) + g₀ = WithLp.toLp 2 (B *ᵥ (z.ofLp - lam₀) + s₀) := by
    apply WithLp.ofLp_injective 2
    rfl
  rw [← map_add, hGradVec] at hSum
  have hGrad := hSum.hasGradientAt
  rw [LinearIsometryEquiv.symm_apply_apply] at hGrad
  exact hGrad

/-- First-order matching at the anchor: when `B` is symmetric, the Euclidean gradient of
`quadDualSurrogate φ B lam₀ s₀` at `WithLp.toLp 2 lam₀` is `WithLp.toLp 2 s₀`. -/
theorem hasGradientAt_quadDualSurrogate {φ : (ι → ℝ) → ℝ} {B : Matrix ι ι ℝ}
    (hB : B.IsSymm) (lam₀ s₀ : ι → ℝ) :
    HasGradientAt (fun z : EuclideanSpace ℝ ι ↦ quadDualSurrogate φ B lam₀ s₀ z.ofLp)
      (WithLp.toLp 2 s₀) (WithLp.toLp 2 lam₀) := by
  have h := hasGradientAt_quadDualSurrogate_at (φ := φ) hB lam₀ s₀ (WithLp.toLp 2 lam₀)
  simpa [WithLp.ofLp_toLp, sub_self, Matrix.mulVec_zero, zero_add] using h

/-- Strict concavity of `quadDualSurrogate φ B lam₀ s₀` on `Set.univ` whenever `-B` is positive
definite. -/
theorem strictConcaveOn_quadDualSurrogate_of_negDef (φ : (ι → ℝ) → ℝ)
    {B : Matrix ι ι ℝ} (hB : (-B).PosDef) (lam₀ s₀ : ι → ℝ) :
    StrictConcaveOn ℝ Set.univ (quadDualSurrogate φ B lam₀ s₀) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [quadDualSurrogate_apply, smul_eq_mul]
  let u : ι → ℝ := x - lam₀
  let v : ι → ℝ := y - lam₀
  have huv : u - v ≠ 0 := by
    intro h0
    apply hxy
    have hxy0 : x - y = 0 := by
      have : u - v = x - y := by dsimp only [u, v]; abel
      rwa [this] at h0
    exact sub_eq_zero.mp hxy0
  have hComb : a • x + b • y - lam₀ = a • u + b • v := by
    have h1 : lam₀ = (a + b) • lam₀ := by rw [hab, one_smul]
    conv_lhs => rw [h1]
    simp only [u, v, add_smul, smul_sub]
    abel
  have hSymm : (-B).IsSymm := hB.isHermitian.isSymm
  have hUdotV : u ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ (B *ᵥ u) := by
    have h0 : u ⬝ᵥ ((-B) *ᵥ v) = v ⬝ᵥ ((-B) *ᵥ u) := hSymm.dotProduct_mulVec_comm
    simpa only [Matrix.neg_mulVec, dotProduct_neg, neg_inj] using h0
  have hQuadPos : 0 < (u - v) ⬝ᵥ ((-B) *ᵥ (u - v)) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos huv
  have hQuadNeg : (u - v) ⬝ᵥ (B *ᵥ (u - v)) < 0 := by
    rw [Matrix.neg_mulVec, dotProduct_neg] at hQuadPos
    linarith
  have hGap :
      ((1 / 2 : ℝ) * ((a • x + b • y - lam₀) ⬝ᵥ (B *ᵥ (a • x + b • y - lam₀))) +
          s₀ ⬝ᵥ (a • x + b • y - lam₀) + φ lam₀) -
        (a * ((1 / 2 : ℝ) * ((x - lam₀) ⬝ᵥ (B *ᵥ (x - lam₀))) + s₀ ⬝ᵥ (x - lam₀) + φ lam₀) +
          b * ((1 / 2 : ℝ) * ((y - lam₀) ⬝ᵥ (B *ᵥ (y - lam₀))) + s₀ ⬝ᵥ (y - lam₀) + φ lam₀)) =
        -((1 / 2 : ℝ) * (a * b) * ((u - v) ⬝ᵥ (B *ᵥ (u - v)))) := by
    rw [hComb]
    change (1 / 2 : ℝ) * ((a • u + b • v) ⬝ᵥ (B *ᵥ (a • u + b • v))) +
        s₀ ⬝ᵥ (a • u + b • v) + φ lam₀ -
      (a * ((1 / 2 : ℝ) * (u ⬝ᵥ (B *ᵥ u)) + s₀ ⬝ᵥ u + φ lam₀) +
        b * ((1 / 2 : ℝ) * (v ⬝ᵥ (B *ᵥ v)) + s₀ ⬝ᵥ v + φ lam₀)) =
      -((1 / 2 : ℝ) * (a * b) * ((u - v) ⬝ᵥ (B *ᵥ (u - v))))
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, add_dotProduct,
      dotProduct_add, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hUdotV]
    have ha1 : a - a ^ 2 = a * b := by
      calc
        a - a ^ 2 = a * (1 - a) := by ring
        _ = a * b := by rw [← hab]; ring
    have hb1 : b - b ^ 2 = a * b := by
      calc
        b - b ^ 2 = b * (1 - b) := by ring
        _ = a * b := by rw [← hab]; ring
    calc
      (1 / 2 : ℝ) *
          (a * (a * (u ⬝ᵥ (B *ᵥ u)) + b * (v ⬝ᵥ (B *ᵥ u))) +
            b * (a * (v ⬝ᵥ (B *ᵥ u)) + b * (v ⬝ᵥ (B *ᵥ v)))) +
          (a * (s₀ ⬝ᵥ u) + b * (s₀ ⬝ᵥ v)) + φ lam₀ -
        (a * ((1 / 2 : ℝ) * (u ⬝ᵥ (B *ᵥ u)) + s₀ ⬝ᵥ u + φ lam₀) +
          b * ((1 / 2 : ℝ) * (v ⬝ᵥ (B *ᵥ v)) + s₀ ⬝ᵥ v + φ lam₀))
          = (1 / 2 : ℝ) * ((a ^ 2 - a) * (u ⬝ᵥ (B *ᵥ u)) + 2 * a * b * (v ⬝ᵥ (B *ᵥ u)) +
              (b ^ 2 - b) * (v ⬝ᵥ (B *ᵥ v))) + (1 - (a + b)) * φ lam₀ := by ring
      _ = (1 / 2 : ℝ) * (-(a - a ^ 2) * (u ⬝ᵥ (B *ᵥ u)) + 2 * a * b * (v ⬝ᵥ (B *ᵥ u)) -
              (b - b ^ 2) * (v ⬝ᵥ (B *ᵥ v))) := by rw [hab]; ring
      _ = -((1 / 2 : ℝ) * (a * b) *
            (u ⬝ᵥ (B *ᵥ u) - v ⬝ᵥ (B *ᵥ u) - (v ⬝ᵥ (B *ᵥ u) - v ⬝ᵥ (B *ᵥ v)))) := by
          rw [ha1, hb1]; ring
  have hStrict : 0 < -((1 / 2 : ℝ) * (a * b) * ((u - v) ⬝ᵥ (B *ᵥ (u - v)))) := by
    have hMul : (1 / 2 : ℝ) * (a * b) * ((u - v) ⬝ᵥ (B *ᵥ (u - v))) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by norm_num) (mul_pos ha hb)) hQuadNeg
    linarith
  linarith

/-- Bundle-cut feasible set of the QNDA trust-region subproblem: points `lam : ι → ℝ` where the
quadratic surrogate `quadDualSurrogate φ B lam₀ s₀ lam` stays below every linear bundle cut
`φ (lamHist l) + sHist l ⬝ᵥ (lam - lamHist l)` for `l ∈ W`. -/
def bundleCutSet {κ : Type*} (W : Finset κ) (φ : (ι → ℝ) → ℝ) (B : Matrix ι ι ℝ)
    (lam₀ s₀ : ι → ℝ) (lamHist sHist : κ → ι → ℝ) : Set (ι → ℝ) :=
  {lam : ι → ℝ | ∀ l ∈ W,
    quadDualSurrogate φ B lam₀ s₀ lam ≤ φ (lamHist l) + sHist l ⬝ᵥ (lam - lamHist l)}

lemma bundleCutSet_def {κ : Type*} (W : Finset κ) (φ : (ι → ℝ) → ℝ) (B : Matrix ι ι ℝ)
    (lam₀ s₀ : ι → ℝ) (lamHist sHist : κ → ι → ℝ) :
    bundleCutSet W φ B lam₀ s₀ lamHist sHist =
      {lam : ι → ℝ | ∀ l ∈ W,
        quadDualSurrogate φ B lam₀ s₀ lam ≤ φ (lamHist l) + sHist l ⬝ᵥ (lam - lamHist l)} := by
  rfl

lemma mem_bundleCutSet_iff {κ : Type*} {W : Finset κ} {φ : (ι → ℝ) → ℝ}
    {B : Matrix ι ι ℝ} {lam₀ s₀ : ι → ℝ} {lamHist sHist : κ → ι → ℝ} {lam : ι → ℝ} :
    lam ∈ bundleCutSet W φ B lam₀ s₀ lamHist sHist ↔
      ∀ l ∈ W,
        quadDualSurrogate φ B lam₀ s₀ lam ≤ φ (lamHist l) + sHist l ⬝ᵥ (lam - lamHist l) := by
  exact Iff.rfl

/-- Feasibility of the anchor `lam₀` in `bundleCutSet` whenever every bundle element carries a
valid coordinate-space supergradient. -/
theorem mem_bundleCutSet_self {κ : Type*} {W : Finset κ} {φ : (ι → ℝ) → ℝ}
    {B : Matrix ι ι ℝ} {lam₀ s₀ : ι → ℝ} {lamHist sHist : κ → ι → ℝ}
    (hSup : ∀ l ∈ W, IsDotSupergradient φ (lamHist l) (sHist l)) :
    lam₀ ∈ bundleCutSet W φ B lam₀ s₀ lamHist sHist := by
  rw [mem_bundleCutSet_iff]
  intro l hl
  rw [quadDualSurrogate_self]
  exact hSup l hl lam₀

/-- Cutting-plane domination on the bundle-cut set: every `lam ∈ bundleCutSet` satisfies
`quadDualSurrogate φ B lam₀ s₀ lam ≤ concaveCuttingModel ... (WithLp.toLp 2 lam)`. -/
theorem quadDualSurrogate_le_concaveCuttingModel_of_mem_bundleCutSet
    {κ : Type*} {W : Finset κ} (hW : W.Nonempty) {φ : (ι → ℝ) → ℝ}
    {B : Matrix ι ι ℝ} {lam₀ s₀ : ι → ℝ} {lamHist sHist : κ → ι → ℝ} {lam : ι → ℝ}
    (hMem : lam ∈ bundleCutSet W φ B lam₀ s₀ lamHist sHist) :
    quadDualSurrogate φ B lam₀ s₀ lam ≤
      concaveCuttingModel W hW (fun z : EuclideanSpace ℝ ι ↦ φ z.ofLp)
        (fun l ↦ WithLp.toLp 2 (lamHist l)) (fun l ↦ WithLp.toLp 2 (sHist l))
        (WithLp.toLp 2 lam) := by
  rw [concaveCuttingModel_apply]
  refine Finset.le_inf' hW _ fun l hl ↦ ?_
  have hSub : WithLp.toLp 2 lam - WithLp.toLp 2 (lamHist l) =
      WithLp.toLp 2 (lam - lamHist l) := rfl
  dsimp only
  rw [hSub, euclidean_inner_toLp]
  exact mem_bundleCutSet_iff.mp hMem l hl

/-- Closedness of the bundle-cut feasible set `bundleCutSet` in `ι → ℝ`. -/
theorem isClosed_bundleCutSet {κ : Type*} (W : Finset κ) (φ : (ι → ℝ) → ℝ)
    (B : Matrix ι ι ℝ) (lam₀ s₀ : ι → ℝ) (lamHist sHist : κ → ι → ℝ) :
    IsClosed (bundleCutSet W φ B lam₀ s₀ lamHist sHist) := by
  have hEq : bundleCutSet W φ B lam₀ s₀ lamHist sHist =
      ⋂ (l : κ) (_ : l ∈ W),
        {lam : ι → ℝ |
          quadDualSurrogate φ B lam₀ s₀ lam ≤ φ (lamHist l) + sHist l ⬝ᵥ (lam - lamHist l)} := by
    ext lam
    simp [mem_bundleCutSet_iff]
  rw [hEq]
  refine isClosed_iInter fun l ↦ isClosed_iInter fun _ ↦ ?_
  have hRhs : Continuous (fun lam : ι → ℝ ↦ φ (lamHist l) + sHist l ⬝ᵥ (lam - lamHist l)) :=
    continuous_const.add
      (continuous_dotProduct_fun.comp
        (continuous_const.prodMk (continuous_id.sub continuous_const)))
  exact isClosed_le (continuous_quadDualSurrogate φ B lam₀ s₀) hRhs

/-- Compactness of the QNDA trust-region feasible set
`bundleCutSet W φ B lam₀ s₀ lamHist sHist ∩ {lam : ι → ℝ | (lam - lam₀) ⬝ᵥ (lam - lam₀) ≤ α}`. -/
theorem isCompact_bundleCutSet_inter_ball {κ : Type*} (W : Finset κ) (φ : (ι → ℝ) → ℝ)
    (B : Matrix ι ι ℝ) (lam₀ s₀ : ι → ℝ) (lamHist sHist : κ → ι → ℝ) (α : ℝ) :
    IsCompact
      (bundleCutSet W φ B lam₀ s₀ lamHist sHist ∩
        {lam : ι → ℝ | (lam - lam₀) ⬝ᵥ (lam - lam₀) ≤ α}) := by
  let R : ℝ := Real.sqrt (max α 0)
  let box : Set (ι → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (lam₀ i - R) (lam₀ i + R)
  have hBoxComp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hBallClosed : IsClosed {lam : ι → ℝ | (lam - lam₀) ⬝ᵥ (lam - lam₀) ≤ α} := by
    have hDiff : Continuous (fun lam : ι → ℝ ↦ lam - lam₀) := continuous_id.sub continuous_const
    exact isClosed_le (continuous_dotProduct_fun.comp (hDiff.prodMk hDiff)) continuous_const
  have hClosed :
      IsClosed (bundleCutSet W φ B lam₀ s₀ lamHist sHist ∩
        {lam : ι → ℝ | (lam - lam₀) ⬝ᵥ (lam - lam₀) ≤ α}) :=
    (isClosed_bundleCutSet W φ B lam₀ s₀ lamHist sHist).inter hBallClosed
  refine hBoxComp.of_isClosed_subset hClosed fun lam hMem i _ ↦ ?_
  have hDot : (lam - lam₀) ⬝ᵥ (lam - lam₀) ≤ max α 0 := hMem.2.trans (le_max_left α 0)
  have hSqLe : (lam i - lam₀ i) ^ 2 ≤ (lam - lam₀) ⬝ᵥ (lam - lam₀) := by
    have hSingle : (lam i - lam₀ i) ^ 2 ≤ ∑ j : ι, (lam j - lam₀ j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (lam j - lam₀ j)) (Finset.mem_univ i)
    simpa only [dotProduct, Pi.sub_apply, sq] using hSingle
  have hAbs : |lam i - lam₀ i| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hSqLe.trans hDot)
  rw [abs_le] at hAbs
  exact ⟨by linarith, by linarith⟩

/-- Global QNDA subproblem attainment: for `0 ≤ α` and valid bundle supergradients, the feasible
set `bundleCutSet W φ B lam₀ s₀ lamHist sHist ∩ {lam | (lam - lam₀) ⬝ᵥ (lam - lam₀) ≤ α}` is
nonempty and compact, and `quadDualSurrogate φ B lam₀ s₀` attains its maximum on it. -/
theorem exists_isMaxOn_qndaSubproblem {κ : Type*} {W : Finset κ} {φ : (ι → ℝ) → ℝ}
    (B : Matrix ι ι ℝ) {lam₀ : ι → ℝ} (s₀ : ι → ℝ) {lamHist sHist : κ → ι → ℝ}
    {α : ℝ} (hα : 0 ≤ α)
    (hSup : ∀ l ∈ W, IsDotSupergradient φ (lamHist l) (sHist l)) :
    ∃ lamStar ∈
        bundleCutSet W φ B lam₀ s₀ lamHist sHist ∩
          {lam : ι → ℝ | (lam - lam₀) ⬝ᵥ (lam - lam₀) ≤ α},
      IsMaxOn (quadDualSurrogate φ B lam₀ s₀)
        (bundleCutSet W φ B lam₀ s₀ lamHist sHist ∩
          {lam : ι → ℝ | (lam - lam₀) ⬝ᵥ (lam - lam₀) ≤ α})
        lamStar := by
  let S : Set (ι → ℝ) :=
    bundleCutSet W φ B lam₀ s₀ lamHist sHist ∩
      {lam : ι → ℝ | (lam - lam₀) ⬝ᵥ (lam - lam₀) ≤ α}
  have hNe : S.Nonempty := by
    refine ⟨lam₀, mem_bundleCutSet_self hSup, ?_⟩
    simpa [sub_self] using hα
  have hComp : IsCompact S := isCompact_bundleCutSet_inter_ball W φ B lam₀ s₀ lamHist sHist α
  exact hComp.exists_isMaxOn hNe (continuous_quadDualSurrogate φ B lam₀ s₀).continuousOn

end QNDASurrogate

/-! ### 4. Witnesses -/

section Witnesses

/-- Nonconvexity witness for bundle-cut feasible sets on `Fin 1 → ℝ`: for the concave function
`φ lam = -(1 / 4) * |lam 0|`, anchor `lam₀ = 0`, `s₀ = 0`, bundle entry `lam₁ = 1`,
`s₁ = fun _ ↦ -(1 / 4)`, and `B = -1`, both slopes are supergradients, `0` and `fun _ ↦ 1 / 2`
belong to `bundleCutSet`, yet their midpoint `fun _ ↦ 1 / 4` lies outside it, so `bundleCutSet`
is not convex. -/
theorem exists_bundleCutSet_nonconvex_fin_one :
    let φ : (Fin 1 → ℝ) → ℝ := fun lam ↦ -(1 / 4 : ℝ) * |lam 0|
    let lam₀ : Fin 1 → ℝ := 0
    let s₀ : Fin 1 → ℝ := 0
    let lam₁ : Fin 1 → ℝ := 1
    let s₁ : Fin 1 → ℝ := fun _ ↦ -(1 / 4 : ℝ)
    let lamHist : Fin 2 → Fin 1 → ℝ := ![lam₀, lam₁]
    let sHist : Fin 2 → Fin 1 → ℝ := ![s₀, s₁]
    let BC := bundleCutSet (Finset.univ : Finset (Fin 2)) φ (-1) lam₀ s₀ lamHist sHist
    ConcaveOn ℝ Set.univ φ ∧
      (∀ l ∈ (Finset.univ : Finset (Fin 2)), IsDotSupergradient φ (lamHist l) (sHist l)) ∧
      (0 : Fin 1 → ℝ) ∈ BC ∧
      (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ BC ∧
      (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) ∉ BC ∧
      ¬ Convex ℝ BC := by
  intro φ lam₀ s₀ lam₁ s₁ lamHist sHist BC
  have hConc : ConcaveOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [φ, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    have hAbs : |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0| := by
      calc
        |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
        _ = a * |x 0| + b * |y 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    linarith
  have hSup0 : IsDotSupergradient φ lam₀ s₀ := by
    intro χ
    simp only [φ, lam₀, s₀, Pi.zero_apply, abs_zero, mul_zero, zero_dotProduct, zero_add]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _)
  have hSup1 : IsDotSupergradient φ lam₁ s₁ := by
    intro χ
    simp only [φ, lam₁, s₁, Pi.one_apply, abs_one, mul_one, dotProduct, Fin.sum_univ_one,
      Pi.sub_apply]
    have hLe : χ 0 ≤ |χ 0| := le_abs_self _
    linarith
  have hSup : ∀ l ∈ (Finset.univ : Finset (Fin 2)), IsDotSupergradient φ (lamHist l) (sHist l) := by
    intro l _
    fin_cases l
    · exact hSup0
    · exact hSup1
  have hMem0 : (0 : Fin 1 → ℝ) ∈ BC := mem_bundleCutSet_self hSup
  have hMemHalf : (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ BC := by
    rw [mem_bundleCutSet_iff]
    intro l _
    fin_cases l
    · simp only [quadDualSurrogate_apply, lam₀, s₀, φ, lamHist, sHist, sub_zero,
        Matrix.neg_mulVec, Matrix.one_mulVec, add_zero, Pi.zero_apply, abs_zero, mul_zero,
        dotProduct, Fin.sum_univ_one]
      norm_num
    · simp only [quadDualSurrogate_apply, lam₀, s₀, lam₁, s₁, φ, lamHist, sHist, sub_zero,
        Matrix.neg_mulVec, Matrix.one_mulVec, add_zero, Pi.zero_apply, abs_zero, mul_zero,
        dotProduct, Fin.sum_univ_one, Pi.sub_apply]
      norm_num
  have hNotMemQuarter : (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) ∉ BC := by
    intro hBad
    have h1 := mem_bundleCutSet_iff.mp hBad 1 (Finset.mem_univ 1)
    simp only [quadDualSurrogate_apply, lam₀, s₀, lam₁, s₁, φ, lamHist, sHist, sub_zero,
      Matrix.neg_mulVec, Matrix.one_mulVec, add_zero, Pi.zero_apply, abs_zero, mul_zero,
      dotProduct, Fin.sum_univ_one, Pi.sub_apply] at h1
    norm_num at h1
  have hNotConv : ¬ Convex ℝ BC := by
    intro hConv
    have hMid :
        (1 / 2 : ℝ) • (0 : Fin 1 → ℝ) + (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) =
          fun _ : Fin 1 ↦ (1 / 4 : ℝ) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      norm_num
    have hIn := hConv hMem0 hMemHalf (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [hMid] at hIn
    exact hNotMemQuarter hIn
  exact ⟨hConc, hSup, hMem0, hMemHalf, hNotMemQuarter, hNotConv⟩

/-- Sharpness witness for strict negative curvature in
`PaperLib.Optimization.isNegDef_bfgsUpdate`: on `Fin 2 → ℝ` with `B = -1`, `s = ![1, 0]`, and
`y = 0`, we have `y ⬝ᵥ s = 0` and `-(bfgsUpdate B s y)` fails positive definiteness. -/
theorem not_isNegDef_bfgsUpdate_zero_curv_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := -1
    let s : Fin 2 → ℝ := ![1, 0]
    let y : Fin 2 → ℝ := 0
    (-B).PosDef ∧ s ≠ 0 ∧ y ⬝ᵥ s = 0 ∧ ¬ (-(bfgsUpdate B s y)).PosDef := by
  intro B s y
  have hNegB : (-B).PosDef := by
    simpa [B] using isNegDef_neg_one (ι := Fin 2)
  have hs : s ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    simp [s] at h
  have hys : y ⬝ᵥ s = 0 := by simp [y]
  have hNotPD : ¬ (-(bfgsUpdate B s y)).PosDef := by
    intro hPD
    have hPos : 0 < s ⬝ᵥ ((-(bfgsUpdate B s y)) *ᵥ s) := by
      simpa only [star_trivial] using hPD.dotProduct_mulVec_pos hs
    have hMul : (-(bfgsUpdate B s y)) *ᵥ s = 0 := by
      rw [Matrix.neg_mulVec, bfgsUpdate_mulVec_eq]
      ext i
      fin_cases i <;> simp [B, y, s, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hMul, dotProduct_zero] at hPos
    exact lt_irrefl 0 hPos
  exact ⟨hNegB, hs, hys, hNotPD⟩

end Witnesses

end PaperLib.Optimization
