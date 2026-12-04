/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Separable Strictly Convex Budget-Constrained Optimization and Smooth Penalties

This module develops finite-network separable convex and strictly convex optimization over an
affine budget hyperplane `∑ i : V, x i = b`, together with smooth box-constraint penalties
(hinge-power penalties and log-sum-exp smoothings) for distributed resource allocation. All
results are proved using only standard Lean axioms.

## Main definitions

* `PaperLib.Optimization.budgetHyperplane`: affine budget hyperplane `{x : V → ℝ | ∑ i, x i = b}`.
* `PaperLib.Optimization.separableObj`: separable objective `∑ i : V, f i (x i)`.
* `PaperLib.Optimization.separableGrad`: coordinatewise gradient map `i ↦ df i (x i)`.
* `PaperLib.Optimization.hingePowPenalty`: one-sided hinge power penalty `(max u 0) ^ c`.
* `PaperLib.Optimization.boxHingePenalty`: two-sided box hinge penalty on `[m, M]`.
* `PaperLib.Optimization.logSumExpPenalty`: smooth log-sum-exp approximation of `σ * max u 0`.
* `PaperLib.Optimization.boxLogPenalty`: smooth two-sided box log-sum-exp penalty on `[m, M]`.

## Main results

* `PaperLib.Optimization.budgetHyperplane_def`, `PaperLib.Optimization.mem_budgetHyperplane_iff`,
  `PaperLib.Optimization.convex_budgetHyperplane`,
  `PaperLib.Optimization.isClosed_budgetHyperplane`,
  `PaperLib.Optimization.nonempty_budgetHyperplane`: geometry and nonemptiness of the budget
  hyperplane.
* `PaperLib.Optimization.separableObj_def`, `PaperLib.Optimization.separableGrad_def`,
  `PaperLib.Optimization.separableGrad_apply`, `PaperLib.Optimization.separableObj_add`,
  `PaperLib.Optimization.convexOn_separableObj`,
  `PaperLib.Optimization.strictConvexOn_separableObj`: additivity and convexity lifting for
  separable objectives.
* `PaperLib.Optimization.isMinOn_separableObj_budgetHyperplane_iff`,
  `PaperLib.Optimization.subsingleton_isMinOn_separableObj_budgetHyperplane`: first-order KKT
  consensus characterization and uniqueness under strict convexity.
* `PaperLib.Optimization.isCompact_sublevel_separableObj_budgetHyperplane_of_isMinOn`,
  `PaperLib.Optimization.isCompact_sublevel_separableObj_budgetHyperplane_of_coercive`,
  `PaperLib.Optimization.existsUnique_isMinOn_separableObj_budgetHyperplane_of_isCompact_sublevel`,
  `PaperLib.Optimization.existsUnique_isMinOn_separableObj_budgetHyperplane_of_coercive`,
  `PaperLib.Optimization.existsUnique_isMinOn_separableObj_budgetHyperplane_of_strongConvexOn`:
  sublevel compactness and unique attainment under strict convexity, coercivity, or strong
  convexity.
* `PaperLib.Optimization.hingePowPenalty_def`, `PaperLib.Optimization.boxHingePenalty_def`,
  `PaperLib.Optimization.hingePowPenalty_nonneg`,
  `PaperLib.Optimization.convexOn_hingePowPenalty`,
  `PaperLib.Optimization.hasDerivAt_hingePowPenalty`,
  `PaperLib.Optimization.contDiff_hingePowPenalty`,
  `PaperLib.Optimization.convexOn_boxHingePenalty`,
  `PaperLib.Optimization.contDiff_boxHingePenalty`: convexity and `C^1` smoothness of hinge-power
  box penalties.
* `PaperLib.Optimization.logSumExpPenalty_def`, `PaperLib.Optimization.boxLogPenalty_def`,
  `PaperLib.Optimization.hasDerivAt_logSumExpPenalty`,
  `PaperLib.Optimization.contDiff_logSumExpPenalty`,
  `PaperLib.Optimization.strictConvexOn_logSumExpPenalty`,
  `PaperLib.Optimization.logSumExpPenalty_sub_max_pos`,
  `PaperLib.Optimization.logSumExpPenalty_sub_max_le`,
  `PaperLib.Optimization.strictConvexOn_boxLogPenalty`,
  `PaperLib.Optimization.tendsto_boxLogPenalty_atTop`,
  `PaperLib.Optimization.tendsto_boxLogPenalty_atBot`: `C^∞` regularity, strict convexity,
  uniform approximation bounds, and coercivity of log-sum-exp box penalties.

## References

* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  `doi:10.1017/cbo9780511804441`.
* L. Xiao and S. Boyd, *Optimal Scaling of a Gradient Method for Distributed Resource Allocation*,
  Journal of Optimization Theory and Applications **129** (2006),
  `doi:10.1007/s10957-006-9080-1`.
* A. Nedić, A. Olshevsky, and W. Shi, *Achieving Geometric Convergence for Distributed Optimization
  Over Time-Varying Graphs*, SIAM Journal on Optimization **27** (2017),
  `doi:10.1137/16m1084316`.
-/

public section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped BigOperators

namespace PaperLib.Optimization

section BudgetHyperplaneAndSeparable

/-- The affine budget hyperplane `{x : V → ℝ | ∑ i : V, x i = b}` over a finite index type `V`. -/
def budgetHyperplane (V : Type*) [Fintype V] (b : ℝ) : Set (V → ℝ) :=
  {x | ∑ i : V, x i = b}

/-- Definitional formula for `PaperLib.Optimization.budgetHyperplane`. -/
theorem budgetHyperplane_def (V : Type*) [Fintype V] (b : ℝ) :
    budgetHyperplane V b = {x | ∑ i : V, x i = b} := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.budgetHyperplane`. -/
@[simp, grind =]
theorem mem_budgetHyperplane_iff {V : Type*} [Fintype V] {b : ℝ} {x : V → ℝ} :
    x ∈ budgetHyperplane V b ↔ ∑ i : V, x i = b := by
  exact Iff.rfl

/-- The budget hyperplane `PaperLib.Optimization.budgetHyperplane V b` is convex. -/
theorem convex_budgetHyperplane (V : Type*) [Fintype V] (b : ℝ) :
    Convex ℝ (budgetHyperplane V b) := by
  intro x hx y hy a c _ _ hac
  simp only [mem_budgetHyperplane_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy, ← add_mul, hac, one_mul]

private lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s has ih =>
    have hmem : ∀ i ∈ s, Continuous (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert has] using
      (hf a (Finset.mem_insert_self a s)).fun_add (ih hmem)

/-- The budget hyperplane `PaperLib.Optimization.budgetHyperplane V b` is closed in `V → ℝ`. -/
theorem isClosed_budgetHyperplane (V : Type*) [Fintype V] (b : ℝ) :
    IsClosed (budgetHyperplane V b) := by
  have hcont : Continuous (fun x : V → ℝ ↦ ∑ i : V, x i) :=
    continuous_finset_sum' Finset.univ (fun i (x : V → ℝ) ↦ x i) fun i _ ↦ continuous_apply i
  exact isClosed_eq hcont continuous_const

/-- On any nonempty finite index type `V`, the budget hyperplane `budgetHyperplane V b` is
nonempty. -/
theorem nonempty_budgetHyperplane (V : Type*) [Fintype V] [Nonempty V] (b : ℝ) :
    (budgetHyperplane V b).Nonempty := by
  classical
  let i₀ : V := Classical.arbitrary V
  refine ⟨fun i ↦ if i = i₀ then b else 0, ?_⟩
  simp [mem_budgetHyperplane_iff]

/-- Separable objective `∑ i : V, f i (x i)` over a finite agent set `V`. -/
def separableObj {V : Type*} [Fintype V] (f : V → ℝ → ℝ) (x : V → ℝ) : ℝ :=
  ∑ i : V, f i (x i)

/-- Coordinatewise gradient map `i ↦ df i (x i)` associated with a separable family of derivatives
`df : V → ℝ → ℝ`. -/
def separableGrad {V : Type*} (df : V → ℝ → ℝ) (x : V → ℝ) (i : V) : ℝ :=
  df i (x i)

/-- Definitional formula for `PaperLib.Optimization.separableObj`. -/
theorem separableObj_def {V : Type*} [Fintype V] (f : V → ℝ → ℝ) (x : V → ℝ) :
    separableObj f x = ∑ i : V, f i (x i) := by
  rfl

/-- Definitional formula for `PaperLib.Optimization.separableGrad`. -/
theorem separableGrad_def {V : Type*} (df : V → ℝ → ℝ) (x : V → ℝ) :
    separableGrad df x = fun i ↦ df i (x i) := by
  rfl

/-- Coordinate evaluation of `PaperLib.Optimization.separableGrad`. -/
@[simp, grind =]
theorem separableGrad_apply {V : Type*} (df : V → ℝ → ℝ) (x : V → ℝ) (i : V) :
    separableGrad df x i = df i (x i) := by
  rfl

/-- Additivity of `PaperLib.Optimization.separableObj` under pointwise sum of local objectives. -/
theorem separableObj_add {V : Type*} [Fintype V] (f g : V → ℝ → ℝ) (x : V → ℝ) :
    separableObj (fun i u ↦ f i u + g i u) x = separableObj f x + separableObj g x := by
  simp [separableObj_def, Finset.sum_add_distrib]

/-- If every local objective `f i` is convex on `ℝ`, then `PaperLib.Optimization.separableObj f`
is convex on `V → ℝ`. -/
theorem convexOn_separableObj {V : Type*} [Fintype V] {f : V → ℝ → ℝ}
    (hf : ∀ i, ConvexOn ℝ univ (f i)) :
    ConvexOn ℝ univ (separableObj f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [separableObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [smul_eq_mul] using (hf i).2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab

/-- If every local objective `f i` is strictly convex on `ℝ`, then
`PaperLib.Optimization.separableObj f` is strictly convex on `V → ℝ`. -/
theorem strictConvexOn_separableObj {V : Type*} [Fintype V] {f : V → ℝ → ℝ}
    (hf : ∀ i, StrictConvexOn ℝ univ (f i)) :
    StrictConvexOn ℝ univ (separableObj f) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hcoord : ∃ i₀ : V, x i₀ ≠ y i₀ := by
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  obtain ⟨i₀, hi₀⟩ := hcoord
  simp only [separableObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · simpa [smul_eq_mul] using
      (hf i).convexOn.2 (mem_univ (x i)) (mem_univ (y i)) ha.le hb.le hab
  · simpa [smul_eq_mul] using (hf i₀).2 (mem_univ (x i₀)) (mem_univ (y i₀)) hi₀ ha hb hab

end BudgetHyperplaneAndSeparable

section KKTAndUniqueness

/-- **KKT consensus characterization on the budget hyperplane**: for differentiable convex local
costs `f i` with derivatives `df i`, a feasible point `xStar ∈ budgetHyperplane V b` minimizes
`separableObj f` over `budgetHyperplane V b` if and only if all marginal costs `df i (xStar i)`
share a common Lagrange multiplier `lam : ℝ`. -/
theorem isMinOn_separableObj_budgetHyperplane_iff {V : Type*} [Fintype V] {b : ℝ}
    {f df : V → ℝ → ℝ} (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hdf : ∀ i u, HasDerivAt (f i) (df i u) u) {xStar : V → ℝ}
    (hx : xStar ∈ budgetHyperplane V b) :
    IsMinOn (separableObj f) (budgetHyperplane V b) xStar ↔
      ∃ lam : ℝ, ∀ i : V, df i (xStar i) = lam := by
  classical
  constructor
  · intro hmin
    by_cases hV : IsEmpty V
    · exact ⟨0, fun i ↦ isEmptyElim i⟩
    · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hV
      refine ⟨df i₀ (xStar i₀), fun i ↦ ?_⟩
      let γ : ℝ → V → ℝ := fun t j ↦
        xStar j + (if j = i then t else 0) - (if j = i₀ then t else 0)
      have hγ_mem : ∀ t : ℝ, γ t ∈ budgetHyperplane V b := fun t ↦ by
        simp only [mem_budgetHyperplane_iff, γ, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        linarith [mem_budgetHyperplane_iff.mp hx]
      have hγ_zero : γ 0 = xStar := by
        ext j
        simp [γ]
      have hloc : IsLocalMin (fun t : ℝ ↦ separableObj f (γ t)) 0 := by
        refine Filter.Eventually.of_forall fun t ↦ ?_
        have hle := hmin (hγ_mem t)
        simpa [hγ_zero] using hle
      let d : V → ℝ := fun j ↦ (if j = i then (1 : ℝ) else 0) - (if j = i₀ then 1 else 0)
      have hterm : ∀ j : V, HasDerivAt (fun t : ℝ ↦ f j (γ t j)) (df j (xStar j) * d j) 0 := by
        intro j
        have hpath : HasDerivAt (fun t : ℝ ↦ γ t j) (d j) 0 := by
          have h1 : HasDerivAt (fun t : ℝ ↦ if j = i then t else 0)
              (if j = i then (1 : ℝ) else 0) 0 := by
            split_ifs
            · exact hasDerivAt_id 0
            · exact hasDerivAt_const 0 0
          have h2 : HasDerivAt (fun t : ℝ ↦ if j = i₀ then t else 0)
              (if j = i₀ then (1 : ℝ) else 0) 0 := by
            split_ifs
            · exact hasDerivAt_id 0
            · exact hasDerivAt_const 0 0
          exact (((hasDerivAt_const 0 (xStar j)).fun_add h1).fun_sub h2).congr_deriv
            (by simp [d])
        have hfj : HasDerivAt (f j) (df j (xStar j)) (γ 0 j) := by
          simpa [hγ_zero] using hdf j (xStar j)
        exact hfj.comp 0 hpath
      have hsum : HasDerivAt (fun t : ℝ ↦ separableObj f (γ t))
          (∑ j : V, df j (xStar j) * d j) 0 :=
        HasDerivAt.fun_sum fun j _ ↦ hterm j
      have hderiv0 := hloc.hasDerivAt_eq_zero hsum
      have hval : ∑ j : V, df j (xStar j) * d j = df i (xStar i) - df i₀ (xStar i₀) := by
        simp only [d, mul_sub, Finset.sum_sub_distrib]
        have hs1 : ∑ j : V, df j (xStar j) * (if j = i then (1 : ℝ) else 0) = df i (xStar i) := by
          simp
        have hs2 : ∑ j : V, df j (xStar j) * (if j = i₀ then (1 : ℝ) else 0) =
            df i₀ (xStar i₀) := by
          simp
        rw [hs1, hs2]
      linarith
  · rintro ⟨lam, hlam⟩ y hy
    have htan : ∀ i : V, f i (xStar i) + lam * (y i - xStar i) ≤ f i (y i) := fun i ↦ by
      have hgrad : ∀ u ∈ (univ : Set ℝ), HasGradientAt (f i) (df i u) u := fun u _ ↦
        (hdf i u).hasGradientAt'
      have hineq := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ hgrad).mp
        (hf i) (xStar i) (mem_univ _) (y i) (mem_univ _)
      simpa [Real.inner_apply, hlam i, mul_comm] using hineq
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun i _ ↦ htan i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      mem_budgetHyperplane_iff.mp hx, mem_budgetHyperplane_iff.mp hy, sub_self, mul_zero,
      add_zero] at hsum
    exact hsum

/-- **Uniqueness of minimizers on the budget hyperplane**: when every local cost `f i` is strictly
convex on `ℝ`, `separableObj f` has at most one minimizer on `budgetHyperplane V b`. -/
theorem subsingleton_isMinOn_separableObj_budgetHyperplane {V : Type*} [Fintype V] {b : ℝ}
    {f : V → ℝ → ℝ} (hf : ∀ i, StrictConvexOn ℝ univ (f i)) {x₁ x₂ : V → ℝ}
    (hx₁ : x₁ ∈ budgetHyperplane V b) (hx₂ : x₂ ∈ budgetHyperplane V b)
    (hmin₁ : IsMinOn (separableObj f) (budgetHyperplane V b) x₁)
    (hmin₂ : IsMinOn (separableObj f) (budgetHyperplane V b) x₂) :
    x₁ = x₂ := by
  by_contra hne
  let mid : V → ℝ := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hmid_mem : mid ∈ budgetHyperplane V b :=
    (convex_budgetHyperplane V b) hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
  have hstrict := (strictConvexOn_separableObj hf).2 (mem_univ x₁) (mem_univ x₂) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle₁ : separableObj f x₁ ≤ separableObj f mid := hmin₁ hmid_mem
  have heq : separableObj f x₁ = separableObj f x₂ := le_antisymm (hmin₁ hx₂) (hmin₂ hx₁)
  simp only [smul_eq_mul] at hstrict
  linarith

end KKTAndUniqueness

section ExistenceAndCoercivity

private lemma continuous_separableObj {V : Type*} [Fintype V] {f : V → ℝ → ℝ}
    (hf_cont : ∀ i, Continuous (f i)) : Continuous (separableObj f) :=
  continuous_finset_sum' Finset.univ (fun i (x : V → ℝ) ↦ f i (x i)) fun i _ ↦
    (hf_cont i).comp (continuous_apply i)

private lemma exists_bddBelow_of_coercive {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_coerc : Tendsto g atTop atTop ∧ Tendsto g atBot atTop) :
    ∃ L : ℝ, ∀ u : ℝ, L ≤ g u := by
  obtain ⟨R₁, hR₁⟩ := tendsto_atTop_atTop.mp hg_coerc.1 (g 0)
  obtain ⟨R₂, hR₂⟩ := tendsto_atBot_atTop.mp hg_coerc.2 (g 0)
  let R : ℝ := max (max R₁ (-R₂)) 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR1 : R₁ ≤ R := (le_max_left R₁ (-R₂)).trans (le_max_left _ _)
  have hR2 : -R ≤ R₂ := neg_le.mp ((le_max_right R₁ (-R₂)).trans (le_max_left _ _))
  obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : -R ≤ R)) hg_cont.continuousOn
  refine ⟨min (g 0) (g u₀), fun u ↦ ?_⟩
  by_cases hu : u ∈ Icc (-R) R
  · exact (min_le_right _ _).trans (hu₀ hu)
  · rw [mem_Icc, not_and_or, not_le, not_le] at hu
    refine (min_le_left _ _).trans ?_
    rcases hu with hlt | hgt
    · exact hR₂ u (by linarith)
    · exact hR₁ u (by linarith)

/-- **Compactness of budget-constrained sublevel sets from strict convexity and attainment**: if
each local cost `f i` is continuous and strictly convex on `ℝ` and `separableObj f` attains a
global minimum on `budgetHyperplane V b` at `xStar ∈ budgetHyperplane V b`, then every
budget-constrained sublevel set `{x ∈ budgetHyperplane V b | separableObj f x ≤ c}` is compact. -/
theorem isCompact_sublevel_separableObj_budgetHyperplane_of_isMinOn {V : Type*} [Fintype V]
    {b : ℝ} {f : V → ℝ → ℝ} (hf_sc : ∀ i, StrictConvexOn ℝ univ (f i))
    (hf_cont : ∀ i, Continuous (f i)) {xStar : V → ℝ}
    (hxStar : xStar ∈ budgetHyperplane V b)
    (hmin : IsMinOn (separableObj f) (budgetHyperplane V b) xStar) (c : ℝ) :
    IsCompact {x ∈ budgetHyperplane V b | separableObj f x ≤ c} := by
  have hobj_cont : Continuous (separableObj f) := continuous_separableObj hf_cont
  have hobj_sc : StrictConvexOn ℝ univ (separableObj f) := strictConvexOn_separableObj hf_sc
  have hclosed : IsClosed {x ∈ budgetHyperplane V b | separableObj f x ≤ c} :=
    (isClosed_budgetHyperplane V b).inter (isClosed_le hobj_cont continuous_const)
  let S₁ : Set (V → ℝ) := {u : V → ℝ | ∑ i : V, u i = 0} ∩ Metric.sphere (0 : V → ℝ) 1
  have hS₁_closed : IsClosed S₁ :=
    (isClosed_eq (continuous_finset_sum' Finset.univ (fun i (u : V → ℝ) ↦ u i)
      fun i _ ↦ continuous_apply i) continuous_const).inter Metric.isClosed_sphere
  have hS₁_sub : S₁ ⊆ Metric.closedBall (0 : V → ℝ) 1 := fun u hu ↦
    Metric.sphere_subset_closedBall hu.2
  have hS₁_comp : IsCompact S₁ :=
    (isCompact_closedBall (0 : V → ℝ) 1).of_isClosed_subset hS₁_closed hS₁_sub
  by_cases hS₁_ne : S₁.Nonempty
  · obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hS₁_comp.exists_isMinOn hS₁_ne
      (f := fun u : V → ℝ ↦ separableObj f (xStar + u))
      (hobj_cont.comp ((continuous_const (y := xStar)).add continuous_id)).continuousOn
    let δ : ℝ := separableObj f (xStar + u₀) - separableObj f xStar
    have hδ_pos : 0 < δ := by
      have hu₀_bud : xStar + u₀ ∈ budgetHyperplane V b := by
        rw [mem_budgetHyperplane_iff]
        have hu₀_sum : ∑ i : V, u₀ i = 0 := hu₀_mem.1
        simp only [Pi.add_apply, Finset.sum_add_distrib, mem_budgetHyperplane_iff.mp hxStar,
          hu₀_sum, add_zero]
      have hu₀_ne : xStar + u₀ ≠ xStar := fun heq ↦ by
        have hu₀_zero : u₀ = 0 := add_eq_left.mp heq
        have hnorm := Metric.mem_sphere.mp hu₀_mem.2
        simp [hu₀_zero] at hnorm
      have hle : separableObj f xStar ≤ separableObj f (xStar + u₀) := hmin hu₀_bud
      refine sub_pos.mpr (lt_of_le_of_ne hle fun heq ↦ hu₀_ne ?_)
      exact subsingleton_isMinOn_separableObj_budgetHyperplane hf_sc hu₀_bud hxStar
        (fun y hy ↦ heq ▸ hmin hy) hmin
    let R : ℝ := ‖xStar‖ + max 1 ((max 0 (c - separableObj f xStar)) / δ + 1)
    have hsub_ball : {x ∈ budgetHyperplane V b | separableObj f x ≤ c} ⊆
        Metric.closedBall (0 : V → ℝ) R := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      let r : ℝ := ‖x - xStar‖
      by_cases hr1 : r ≤ 1
      · have hnorm_le : ‖x‖ ≤ ‖xStar‖ + 1 := by
          calc ‖x‖ = ‖xStar + (x - xStar)‖ := by abel_nf
            _ ≤ ‖xStar‖ + ‖x - xStar‖ := norm_add_le _ _
            _ ≤ ‖xStar‖ + 1 := add_le_add_right hr1 _
        exact hnorm_le.trans (add_le_add_right (le_max_left _ _) _)
      · push Not at hr1
        have hr_pos : 0 < r := zero_lt_one.trans hr1
        let u : V → ℝ := r⁻¹ • (x - xStar)
        have hu_mem : u ∈ S₁ := by
          refine ⟨?_, ?_⟩
          · change ∑ i : V, (r⁻¹ • (x - xStar)) i = 0
            simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
              Finset.sum_sub_distrib, mem_budgetHyperplane_iff.mp hx.1,
              mem_budgetHyperplane_iff.mp hxStar, sub_self, mul_zero]
          · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_inv, abs_of_pos hr_pos]
            exact inv_mul_cancel₀ hr_pos.ne'
        have hconv_eq : (1 - r⁻¹) • xStar + r⁻¹ • x = xStar + u := by
          ext i
          simp only [u, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring
        have hr_inv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
        have hr_inv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
        have hcomb := hobj_sc.convexOn.2 (mem_univ xStar) (mem_univ x)
          (sub_nonneg.mpr hr_inv_lt.le) hr_inv_pos.le (sub_add_cancel 1 r⁻¹)
        rw [hconv_eq] at hcomb
        have hu_ge : separableObj f (xStar + u₀) ≤ separableObj f (xStar + u) := hu₀_min hu_mem
        have hδ_le : δ ≤ r⁻¹ * (separableObj f x - separableObj f xStar) := by
          dsimp [δ]
          linarith [smul_eq_mul (1 - r⁻¹) (separableObj f xStar),
            smul_eq_mul r⁻¹ (separableObj f x)]
        have hr_mul : r * δ ≤ separableObj f x - separableObj f xStar := by
          have := mul_le_mul_of_nonneg_left hδ_le hr_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at this
        have hr_bound : r ≤ (max 0 (c - separableObj f xStar)) / δ := by
          rw [le_div_iff₀ hδ_pos]
          exact hr_mul.trans ((sub_le_sub_right hx.2 _).trans (le_max_right 0 _))
        have hnorm_le : ‖x‖ ≤ ‖xStar‖ + ((max 0 (c - separableObj f xStar)) / δ + 1) := by
          calc ‖x‖ = ‖xStar + (x - xStar)‖ := by abel_nf
            _ ≤ ‖xStar‖ + r := norm_add_le _ _
            _ ≤ ‖xStar‖ + ((max 0 (c - separableObj f xStar)) / δ + 1) := by linarith
        exact hnorm_le.trans (add_le_add_right (le_max_right _ _) _)
    exact (isCompact_closedBall (0 : V → ℝ) R).of_isClosed_subset hclosed hsub_ball
  · have hsub_single : {x ∈ budgetHyperplane V b | separableObj f x ≤ c} ⊆
        Metric.closedBall xStar 0 := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra hpos
      push Not at hpos
      let r : ℝ := ‖x - xStar‖
      have hr_pos : 0 < r := hpos
      let u : V → ℝ := r⁻¹ • (x - xStar)
      have hu_mem : u ∈ S₁ := by
        refine ⟨?_, ?_⟩
        · change ∑ i : V, (r⁻¹ • (x - xStar)) i = 0
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, mem_budgetHyperplane_iff.mp hx.1,
            mem_budgetHyperplane_iff.mp hxStar, sub_self, mul_zero]
        · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos hr_pos]
          exact inv_mul_cancel₀ hr_pos.ne'
      exact hS₁_ne ⟨u, hu_mem⟩
    exact (isCompact_closedBall xStar 0).of_isClosed_subset hclosed hsub_single

/-- **Compactness of budget-constrained sublevel sets under 1D coercivity**: if each local cost
`f i` is continuous and coercive at both `+∞` and `-∞`, then every sublevel set
`{x ∈ budgetHyperplane V b | separableObj f x ≤ c}` is compact. -/
theorem isCompact_sublevel_separableObj_budgetHyperplane_of_coercive {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} (hf_cont : ∀ i, Continuous (f i))
    (hf_coerc : ∀ i, Tendsto (f i) atTop atTop ∧ Tendsto (f i) atBot atTop) (b c : ℝ) :
    IsCompact {x ∈ budgetHyperplane V b | separableObj f x ≤ c} := by
  classical
  choose L hL using fun i : V ↦ exists_bddBelow_of_coercive (hf_cont i) (hf_coerc i)
  have hcoord_bdd : ∀ i : V, ∃ Mᵢ : ℝ, 0 ≤ Mᵢ ∧
      ∀ x : V → ℝ, separableObj f x ≤ c → |x i| ≤ Mᵢ := by
    intro i
    let Cᵢ : ℝ := c - ∑ j ∈ Finset.univ.erase i, L j
    obtain ⟨Uᵢ, hUᵢ⟩ := tendsto_atTop_atTop.mp (hf_coerc i).1 (Cᵢ + 1)
    obtain ⟨Bᵢ, hBᵢ⟩ := tendsto_atBot_atTop.mp (hf_coerc i).2 (Cᵢ + 1)
    refine ⟨max |Uᵢ| |Bᵢ| + 1, by positivity, fun x hx ↦ ?_⟩
    have hsum_erase : ∑ j ∈ Finset.univ.erase i, L j ≤
        ∑ j ∈ Finset.univ.erase i, f j (x j) :=
      Finset.sum_le_sum fun j _ ↦ hL j (x j)
    have hdecomp : f i (x i) + ∑ j ∈ Finset.univ.erase i, f j (x j) = separableObj f x :=
      Finset.add_sum_erase Finset.univ (fun j ↦ f j (x j)) (Finset.mem_univ i)
    have hfi_le : f i (x i) ≤ Cᵢ := by linarith
    have hlt_U : x i < Uᵢ := by
      by_contra hge
      push Not at hge
      linarith [hfi_le, hUᵢ (x i) hge]
    have hgt_B : Bᵢ < x i := by
      by_contra hle
      push Not at hle
      linarith [hfi_le, hBᵢ (x i) hle]
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_le_abs Bᵢ, le_max_right |Uᵢ| |Bᵢ|]
    · linarith [le_abs_self Uᵢ, le_max_left |Uᵢ| |Bᵢ|]
  choose M hM0 hM using hcoord_bdd
  let M_max : ℝ := ∑ i : V, M i
  have hM_max0 : 0 ≤ M_max := Finset.sum_nonneg fun i _ ↦ hM0 i
  have hsub : {x ∈ budgetHyperplane V b | separableObj f x ≤ c} ⊆
      Metric.closedBall (0 : V → ℝ) M_max := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM_max0]
    intro i
    rw [Real.norm_eq_abs]
    exact (hM i x hx.2).trans (Finset.single_le_sum (fun j _ ↦ hM0 j) (Finset.mem_univ i))
  have hclosed : IsClosed {x ∈ budgetHyperplane V b | separableObj f x ≤ c} :=
    (isClosed_budgetHyperplane V b).inter
      (isClosed_le (continuous_separableObj hf_cont) continuous_const)
  exact (isCompact_closedBall (0 : V → ℝ) M_max).of_isClosed_subset hclosed hsub

/-- **Existence and uniqueness under compact sublevels**: on a nonempty finite agent set `V`,
if each `f i` is continuous and strictly convex on `ℝ` and every budget-constrained sublevel set
is compact, then `separableObj f` admits a unique global minimizer on `budgetHyperplane V b`. -/
theorem existsUnique_isMinOn_separableObj_budgetHyperplane_of_isCompact_sublevel {V : Type*}
    [Fintype V] [Nonempty V] {b : ℝ} {f : V → ℝ → ℝ}
    (hf_sc : ∀ i, StrictConvexOn ℝ univ (f i)) (hf_cont : ∀ i, Continuous (f i))
    (hcomp : ∀ c : ℝ, IsCompact {x ∈ budgetHyperplane V b | separableObj f x ≤ c}) :
    ∃ xStar ∈ budgetHyperplane V b,
      IsMinOn (separableObj f) (budgetHyperplane V b) xStar ∧
      ∀ y ∈ budgetHyperplane V b,
        IsMinOn (separableObj f) (budgetHyperplane V b) y → y = xStar := by
  obtain ⟨x₀, hx₀⟩ := nonempty_budgetHyperplane V b
  let S : Set (V → ℝ) := {x ∈ budgetHyperplane V b | separableObj f x ≤ separableObj f x₀}
  obtain ⟨xStar, hxStar_S, hxStar_min⟩ := (hcomp (separableObj f x₀)).exists_isMinOn
    ⟨x₀, hx₀, le_rfl⟩ (continuous_separableObj hf_cont).continuousOn
  have hmin : IsMinOn (separableObj f) (budgetHyperplane V b) xStar := fun y hy ↦ by
    by_cases hyS : y ∈ S
    · exact hxStar_min hyS
    · have hlt : separableObj f x₀ < separableObj f y := by
        by_contra hle
        push Not at hle
        exact hyS ⟨hy, hle⟩
      exact hxStar_S.2.trans hlt.le
  exact ⟨xStar, hxStar_S.1, hmin, fun y hy hymin ↦
    subsingleton_isMinOn_separableObj_budgetHyperplane hf_sc hy hxStar_S.1 hymin hmin⟩

/-- **Existence and uniqueness under 1D coercivity**: on a nonempty finite agent set `V`, if
each `f i` is continuous, strictly convex on `ℝ`, and coercive at both `+∞` and `-∞`, then
`separableObj f` admits a unique global minimizer on `budgetHyperplane V b`. -/
theorem existsUnique_isMinOn_separableObj_budgetHyperplane_of_coercive {V : Type*} [Fintype V]
    [Nonempty V] (b : ℝ) {f : V → ℝ → ℝ} (hf_sc : ∀ i, StrictConvexOn ℝ univ (f i))
    (hf_cont : ∀ i, Continuous (f i))
    (hf_coerc : ∀ i, Tendsto (f i) atTop atTop ∧ Tendsto (f i) atBot atTop) :
    ∃ xStar ∈ budgetHyperplane V b,
      IsMinOn (separableObj f) (budgetHyperplane V b) xStar ∧
      ∀ y ∈ budgetHyperplane V b,
        IsMinOn (separableObj f) (budgetHyperplane V b) y → y = xStar :=
  existsUnique_isMinOn_separableObj_budgetHyperplane_of_isCompact_sublevel hf_sc hf_cont
    (isCompact_sublevel_separableObj_budgetHyperplane_of_coercive hf_cont hf_coerc b)

private lemma continuous_and_coercive_of_strongConvexOn {g : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hg : StrongConvexOn univ m g) :
    Continuous g ∧ Tendsto g atTop atTop ∧ Tendsto g atBot atTop := by
  have hcont : Continuous g := by
    have hφ : Continuous (fun x : ℝ ↦ g x - m / 2 * ‖x‖ ^ 2) :=
      continuousOn_univ.mp ((strongConvexOn_iff_convex.mp hg).continuousOn isOpen_univ)
    have heq : g = fun x : ℝ ↦ (g x - m / 2 * ‖x‖ ^ 2) + m / 2 * ‖x‖ ^ 2 := by
      ext x
      ring
    rw [heq]
    exact hφ.add (continuous_const.mul (continuous_norm.pow 2))
  refine ⟨hcont, tendsto_atTop_atTop.mpr fun C ↦ ?_, tendsto_atBot_atTop.mpr fun C ↦ ?_⟩
  · obtain ⟨R, hR⟩ := (isCompact_sublevel_of_strongConvexOn hm hg C).isBounded.subset_closedBall
      (0 : ℝ)
    refine ⟨max R 0 + 1, fun u hu ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hu_mem : u ∈ Metric.closedBall (0 : ℝ) R := hR hlt.le
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu_mem
    linarith [le_abs_self u, le_max_left R 0]
  · obtain ⟨R, hR⟩ := (isCompact_sublevel_of_strongConvexOn hm hg C).isBounded.subset_closedBall
      (0 : ℝ)
    refine ⟨-(max R 0 + 1), fun u hu ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hu_mem : u ∈ Metric.closedBall (0 : ℝ) R := hR hlt.le
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu_mem
    linarith [neg_le_abs u, le_max_left R 0]

/-- **Existence and uniqueness under strong convexity**: on a nonempty finite agent set `V`, if
each `f i` is `mᵢ`-strongly convex on `ℝ` for some `mᵢ > 0`, then `separableObj f` admits a
unique global minimizer on `budgetHyperplane V b`. -/
theorem existsUnique_isMinOn_separableObj_budgetHyperplane_of_strongConvexOn {V : Type*}
    [Fintype V] [Nonempty V] (b : ℝ) {f : V → ℝ → ℝ}
    (hf_sc : ∀ i, ∃ m > 0, StrongConvexOn univ m (f i)) :
    ∃ xStar ∈ budgetHyperplane V b,
      IsMinOn (separableObj f) (budgetHyperplane V b) xStar ∧
      ∀ y ∈ budgetHyperplane V b,
        IsMinOn (separableObj f) (budgetHyperplane V b) y → y = xStar := by
  choose m hm hsc using hf_sc
  have hcc : ∀ i, Continuous (f i) ∧ Tendsto (f i) atTop atTop ∧ Tendsto (f i) atBot atTop :=
    fun i ↦ continuous_and_coercive_of_strongConvexOn (hm i) (hsc i)
  exact existsUnique_isMinOn_separableObj_budgetHyperplane_of_coercive b
    (fun i ↦ (hsc i).strictConvexOn (hm i)) (fun i ↦ (hcc i).1) (fun i ↦ (hcc i).2)

end ExistenceAndCoercivity

section SmoothPenalties

/-- One-sided hinge power penalty `(max u 0) ^ c` of order `c : ℕ`. -/
def hingePowPenalty (c : ℕ) (u : ℝ) : ℝ :=
  (max u 0) ^ c

/-- Two-sided box hinge penalty `σ * (max (x - M) 0) ^ c + σ * (max (m - x) 0) ^ c` enforcing
box bounds `m ≤ x ≤ M` with penalty weight `σ` and exponent `c`. -/
def boxHingePenalty (m M σ : ℝ) (c : ℕ) (x : ℝ) : ℝ :=
  σ * hingePowPenalty c (x - M) + σ * hingePowPenalty c (m - x)

/-- Definitional formula for `PaperLib.Optimization.hingePowPenalty`. -/
theorem hingePowPenalty_def (c : ℕ) (u : ℝ) :
    hingePowPenalty c u = (max u 0) ^ c := by
  rfl

/-- Definitional formula for `PaperLib.Optimization.boxHingePenalty`. -/
theorem boxHingePenalty_def (m M σ : ℝ) (c : ℕ) (x : ℝ) :
    boxHingePenalty m M σ c x = σ * hingePowPenalty c (x - M) + σ * hingePowPenalty c (m - x) := by
  rfl

/-- Nonnegativity of `PaperLib.Optimization.hingePowPenalty`. -/
@[simp]
theorem hingePowPenalty_nonneg (c : ℕ) (u : ℝ) : 0 ≤ hingePowPenalty c u :=
  pow_nonneg (le_max_right u 0) c

/-- For any exponent `1 ≤ c`, `PaperLib.Optimization.hingePowPenalty c` is convex on `ℝ`. -/
theorem convexOn_hingePowPenalty {c : ℕ} (hc : 1 ≤ c) :
    ConvexOn ℝ univ (hingePowPenalty c) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hc
  have hmax : ConvexOn ℝ univ (fun u : ℝ ↦ max u 0) :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  have hpow : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (k + 1)) := convexOn_pow (k + 1)
  have hmono : MonotoneOn (fun t : ℝ ↦ t ^ (k + 1)) (Ici (0 : ℝ)) :=
    fun x hx y _ hxy ↦ pow_le_pow_left₀ hx hxy (k + 1)
  have himg : (fun u : ℝ ↦ max u 0) '' univ = Ici (0 : ℝ) := by
    ext t
    simp only [mem_image, mem_univ, true_and, mem_Ici]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ le_max_right u 0, fun ht ↦ ⟨t, max_eq_left ht⟩⟩
  exact (himg ▸ hpow).comp hmax (himg ▸ hmono)

/-- For `2 ≤ c`, `PaperLib.Optimization.hingePowPenalty c` is everywhere differentiable on `ℝ`
with derivative `(c : ℝ) * (max u 0) ^ (c - 1)`. -/
theorem hasDerivAt_hingePowPenalty {c : ℕ} (hc : 2 ≤ c) (u : ℝ) :
    HasDerivAt (hingePowPenalty c) ((c : ℝ) * (max u 0) ^ (c - 1)) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hc0 : c ≠ 0 := by omega
    have hc1 : c - 1 ≠ 0 := by omega
    have hev : hingePowPenalty c =ᶠ[𝓝 u] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu] with v hv
      simp [hingePowPenalty_def, max_eq_right (le_of_lt hv), zero_pow hc0]
    rw [max_eq_right hu.le, zero_pow hc1, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · have hc0 : c ≠ 0 := by omega
    have hc1 : c - 1 ≠ 0 := by omega
    rw [max_self, zero_pow hc1, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have htend : Tendsto (fun h : ℝ ↦ |h| ^ (c - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc_cont : Continuous (fun h : ℝ ↦ |h| ^ (c - 1)) :=
        continuous_abs.pow (c - 1)
      simpa [zero_pow hc1] using (hc_cont.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Filter.Eventually.of_forall fun h ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hne : h ≠ 0 := hh
    have habs_pos : 0 < |h| := abs_pos.mpr hne
    rw [slope_def_field, hingePowPenalty_def, hingePowPenalty_def, max_self, zero_pow hc0,
      sub_zero, sub_zero, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (pow_nonneg (le_max_right h 0) c)]
    have hmax_le : (max h 0) ^ c ≤ |h| ^ c :=
      pow_le_pow_left₀ (le_max_right h 0) (max_le (le_abs_self h) (abs_nonneg h)) c
    have hpow_div : |h| ^ c / |h| = |h| ^ (c - 1) := by
      have hsplit : c = (c - 1) + 1 := by omega
      nth_rw 1 [hsplit]
      rw [pow_succ, mul_div_cancel_right₀ _ habs_pos.ne']
    exact (div_le_div_of_nonneg_right hmax_le habs_pos.le).trans_eq hpow_div
  · have hev : hingePowPenalty c =ᶠ[𝓝 u] fun v : ℝ ↦ v ^ c := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      simp [hingePowPenalty_def, max_eq_left (le_of_lt hv)]
    rw [max_eq_left hu.le]
    exact (hasDerivAt_pow c u).congr_of_eventuallyEq hev

/-- For `2 ≤ c`, `PaperLib.Optimization.hingePowPenalty c` is continuously differentiable
(`ContDiff ℝ 1`) on `ℝ`. -/
theorem contDiff_hingePowPenalty {c : ℕ} (hc : 2 ≤ c) :
    ContDiff ℝ 1 (hingePowPenalty c) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_hingePowPenalty hc u).differentiableAt, ?_⟩
  have hderiv : deriv (hingePowPenalty c) = fun u : ℝ ↦ (c : ℝ) * (max u 0) ^ (c - 1) := by
    ext u
    exact (hasDerivAt_hingePowPenalty hc u).deriv
  rw [hderiv]
  exact continuous_const.mul ((continuous_id.max continuous_const).pow (c - 1))

/-- For `0 ≤ σ` and `1 ≤ c`, `PaperLib.Optimization.boxHingePenalty m M σ c` is convex on `ℝ`. -/
theorem convexOn_boxHingePenalty (m M : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) {c : ℕ} (hc : 1 ≤ c) :
    ConvexOn ℝ univ (boxHingePenalty m M σ c) := by
  let A₁ : ℝ →ᵃ[ℝ] ℝ := AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ M
  let A₂ : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ m - AffineMap.id ℝ ℝ
  have h1 : ConvexOn ℝ univ (fun x : ℝ ↦ hingePowPenalty c (x - M)) :=
    (convexOn_hingePowPenalty hc).comp_affineMap A₁
  have h2 : ConvexOn ℝ univ (fun x : ℝ ↦ hingePowPenalty c (m - x)) :=
    (convexOn_hingePowPenalty hc).comp_affineMap A₂
  have heq : boxHingePenalty m M σ c =
      (fun x : ℝ ↦ σ • hingePowPenalty c (x - M)) +
        (fun x : ℝ ↦ σ • hingePowPenalty c (m - x)) := by
    ext x
    simp [boxHingePenalty_def, smul_eq_mul]
  rw [heq]
  exact (h1.smul hσ).add (h2.smul hσ)

/-- For `2 ≤ c`, `PaperLib.Optimization.boxHingePenalty m M σ c` is `ContDiff ℝ 1` on `ℝ`. -/
theorem contDiff_boxHingePenalty (m M σ : ℝ) {c : ℕ} (hc : 2 ≤ c) :
    ContDiff ℝ 1 (boxHingePenalty m M σ c) := by
  have heq : boxHingePenalty m M σ c = fun x : ℝ ↦
      σ * hingePowPenalty c (x - M) + σ * hingePowPenalty c (m - x) := by
    rfl
  rw [heq]
  exact (contDiff_const.mul
    ((contDiff_hingePowPenalty hc).comp (contDiff_id.sub contDiff_const))).add
    (contDiff_const.mul ((contDiff_hingePowPenalty hc).comp (contDiff_const.sub contDiff_id)))

/-- Smooth log-sum-exp approximation `(σ / rho) * Real.log (1 + Real.exp (rho * u))` of the
hinge penalty `σ * max u 0`. -/
noncomputable def logSumExpPenalty (σ rho u : ℝ) : ℝ :=
  (σ / rho) * Real.log (1 + Real.exp (rho * u))

/-- Smooth two-sided box penalty built from `PaperLib.Optimization.logSumExpPenalty` on
`[m, M]`. -/
noncomputable def boxLogPenalty (m M σ rho x : ℝ) : ℝ :=
  logSumExpPenalty σ rho (x - M) + logSumExpPenalty σ rho (m - x)

/-- Definitional formula for `PaperLib.Optimization.logSumExpPenalty`. -/
theorem logSumExpPenalty_def (σ rho u : ℝ) :
    logSumExpPenalty σ rho u = (σ / rho) * Real.log (1 + Real.exp (rho * u)) := by
  rfl

/-- Definitional formula for `PaperLib.Optimization.boxLogPenalty`. -/
theorem boxLogPenalty_def (m M σ rho x : ℝ) :
    boxLogPenalty m M σ rho x =
      logSumExpPenalty σ rho (x - M) + logSumExpPenalty σ rho (m - x) := by
  rfl

/-- First derivative of `PaperLib.Optimization.logSumExpPenalty σ rho` for `rho ≠ 0`. -/
theorem hasDerivAt_logSumExpPenalty {σ rho : ℝ} (hrho : rho ≠ 0) (u : ℝ) :
    HasDerivAt (logSumExpPenalty σ rho)
      (σ * Real.exp (rho * u) / (1 + Real.exp (rho * u))) u := by
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (rho * t)) (Real.exp (rho * u) * rho) u := by
    simpa using ((hasDerivAt_id u).const_mul rho).exp.const_add 1
  have hlog : HasDerivAt (logSumExpPenalty σ rho)
      ((σ / rho) * ((Real.exp (rho * u) * rho) / (1 + Real.exp (rho * u)))) u :=
    (hinner.log (by positivity)).const_mul (σ / rho)
  refine hlog.congr_deriv ?_
  field_simp

/-- For `rho ≠ 0`, `PaperLib.Optimization.logSumExpPenalty σ rho` is infinitely differentiable
(`ContDiff ℝ ⊤`) on `ℝ`. -/
theorem contDiff_logSumExpPenalty (σ : ℝ) {rho : ℝ} (hrho : rho ≠ 0) :
    ContDiff ℝ ⊤ (logSumExpPenalty σ rho) := by
  have heq : logSumExpPenalty σ rho =
      fun u : ℝ ↦ (σ / rho) * Real.log (1 + Real.exp (rho * u)) := by
    rfl
  rw [heq]
  exact (contDiff_const.div contDiff_const fun _ ↦ hrho).mul
    ((contDiff_const.add (contDiff_const.mul contDiff_id).exp).log fun u ↦ by positivity)

/-- For `0 < σ` and `0 < rho`, `PaperLib.Optimization.logSumExpPenalty σ rho` is strictly convex
on `ℝ`. -/
theorem strictConvexOn_logSumExpPenalty {σ rho : ℝ} (hσ : 0 < σ) (hrho : 0 < rho) :
    StrictConvexOn ℝ univ (logSumExpPenalty σ rho) := by
  rw [strictConvexOn_iff_strictMono_deriv (fun u ↦ hasDerivAt_logSumExpPenalty hrho.ne' u)]
  intro u v huv
  have hexp : Real.exp (rho * u) < Real.exp (rho * v) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left huv hrho)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma mul_max_zero_eq_log_exp {σ rho : ℝ} (hrho : 0 < rho) (u : ℝ) :
    σ * max u 0 = (σ / rho) * Real.log (Real.exp (max (rho * u) 0)) := by
  calc
    σ * max u 0 = (σ / rho) * (rho * max u 0) := by field_simp
    _ = (σ / rho) * max (rho * u) 0 := by rw [mul_max_of_nonneg u 0 hrho.le, mul_zero]
    _ = (σ / rho) * Real.log (Real.exp (max (rho * u) 0)) := by rw [Real.log_exp]

/-- Strict positivity of the smoothing gap `logSumExpPenalty σ rho u - σ * max u 0`. -/
theorem logSumExpPenalty_sub_max_pos {σ rho : ℝ} (hσ : 0 < σ) (hrho : 0 < rho) (u : ℝ) :
    0 < logSumExpPenalty σ rho u - σ * max u 0 := by
  rw [logSumExpPenalty_def, mul_max_zero_eq_log_exp hrho u, ← mul_sub]
  refine mul_pos (div_pos hσ hrho) (sub_pos.mpr (Real.log_lt_log (Real.exp_pos _) ?_))
  rcases le_total (rho * u) 0 with hle | hge
  · rw [max_eq_right hle, Real.exp_zero]
    linarith [Real.exp_pos (rho * u)]
  · rw [max_eq_left hge]
    linarith

/-- Uniform upper bound `logSumExpPenalty σ rho u - σ * max u 0 ≤ σ * Real.log 2 / rho`. -/
theorem logSumExpPenalty_sub_max_le {σ rho : ℝ} (hσ : 0 < σ) (hrho : 0 < rho) (u : ℝ) :
    logSumExpPenalty σ rho u - σ * max u 0 ≤ σ * Real.log 2 / rho := by
  rw [logSumExpPenalty_def, mul_max_zero_eq_log_exp hrho u, ← mul_sub]
  have hlog_le : Real.log (1 + Real.exp (rho * u)) - Real.log (Real.exp (max (rho * u) 0)) ≤
      Real.log 2 := by
    rw [← Real.log_div (by positivity) (Real.exp_pos _).ne']
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (Real.exp_pos _)]
    rcases le_total (rho * u) 0 with hle | hge
    · rw [max_eq_right hle, Real.exp_zero, mul_one]
      linarith [Real.exp_le_one_iff.mpr hle]
    · rw [max_eq_left hge]
      linarith [Real.one_le_exp hge]
  calc
    (σ / rho) * (Real.log (1 + Real.exp (rho * u)) - Real.log (Real.exp (max (rho * u) 0)))
      ≤ (σ / rho) * Real.log 2 := mul_le_mul_of_nonneg_left hlog_le (div_pos hσ hrho).le
    _ = σ * Real.log 2 / rho := by ring

private lemma strictConvexOn_comp_affine {g : ℝ → ℝ} (hg : StrictConvexOn ℝ univ g)
    {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    StrictConvexOn ℝ univ (fun x : ℝ ↦ g (c * x + d)) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hne : c * x + d ≠ c * y + d := fun h ↦ hxy (mul_left_cancel₀ hc (add_right_cancel h))
  have hlin : c * (a • x + b • y) + d = a • (c * x + d) + b • (c * y + d) := by
    simp only [smul_eq_mul]
    calc
      c * (a * x + b * y) + d = a * (c * x + d) + b * (c * y + d) + d * (1 - (a + b)) := by ring
      _ = a * (c * x + d) + b * (c * y + d) := by rw [hab]; ring
  dsimp only
  rw [hlin]
  exact hg.2 (mem_univ _) (mem_univ _) hne ha hb hab

/-- For `0 < σ` and `0 < rho`, `PaperLib.Optimization.boxLogPenalty m M σ rho` is strictly convex
on `ℝ`. -/
theorem strictConvexOn_boxLogPenalty {m M σ rho : ℝ} (hσ : 0 < σ) (hrho : 0 < rho) :
    StrictConvexOn ℝ univ (boxLogPenalty m M σ rho) := by
  have h1 : StrictConvexOn ℝ univ (fun x : ℝ ↦ logSumExpPenalty σ rho (x - M)) := by
    simpa [sub_eq_add_neg] using
      strictConvexOn_comp_affine (strictConvexOn_logSumExpPenalty hσ hrho) one_ne_zero (-M)
  have h2 : StrictConvexOn ℝ univ (fun x : ℝ ↦ logSumExpPenalty σ rho (m - x)) := by
    simpa [sub_eq_neg_add] using
      strictConvexOn_comp_affine (strictConvexOn_logSumExpPenalty hσ hrho)
        (neg_ne_zero.mpr one_ne_zero) m
  have heq : boxLogPenalty m M σ rho =
      (fun x : ℝ ↦ logSumExpPenalty σ rho (x - M)) +
        (fun x : ℝ ↦ logSumExpPenalty σ rho (m - x)) := by
    rfl
  rw [heq]
  exact h1.add h2

private lemma mul_le_logSumExpPenalty {σ rho : ℝ} (hσ : 0 < σ) (hrho : 0 < rho) (u : ℝ) :
    σ * u ≤ logSumExpPenalty σ rho u := by
  have hpos := logSumExpPenalty_sub_max_pos hσ hrho u
  have hle : σ * u ≤ σ * max u 0 := mul_le_mul_of_nonneg_left (le_max_left u 0) hσ.le
  linarith

private lemma logSumExpPenalty_pos {σ rho : ℝ} (hσ : 0 < σ) (hrho : 0 < rho) (u : ℝ) :
    0 < logSumExpPenalty σ rho u := by
  have hpos := logSumExpPenalty_sub_max_pos hσ hrho u
  have hnn : 0 ≤ σ * max u 0 := mul_nonneg hσ.le (le_max_right u 0)
  linarith

/-- Positive coercivity (`x → +∞`) of `PaperLib.Optimization.boxLogPenalty` for `0 < σ` and
`0 < rho`. -/
theorem tendsto_boxLogPenalty_atTop (m M : ℝ) {σ rho : ℝ} (hσ : 0 < σ) (hrho : 0 < rho) :
    Tendsto (boxLogPenalty m M σ rho) atTop atTop := by
  have htend : Tendsto (fun x : ℝ ↦ σ * (x - M)) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop hσ (tendsto_atTop_add_const_right atTop (-M) tendsto_id)
  refine tendsto_atTop_mono (fun x ↦ ?_) htend
  have h1 := mul_le_logSumExpPenalty hσ hrho (x - M)
  have h2 := logSumExpPenalty_pos hσ hrho (m - x)
  rw [boxLogPenalty_def]
  linarith

/-- Negative coercivity (`x → -∞`) of `PaperLib.Optimization.boxLogPenalty` for `0 < σ` and
`0 < rho`. -/
theorem tendsto_boxLogPenalty_atBot (m M : ℝ) {σ rho : ℝ} (hσ : 0 < σ) (hrho : 0 < rho) :
    Tendsto (boxLogPenalty m M σ rho) atBot atTop := by
  have htend : Tendsto (fun x : ℝ ↦ σ * (m - x)) atBot atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_const_nhds.pos_mul_atTop hσ (tendsto_const_nhds.add_atTop tendsto_neg_atBot_atTop)
  refine tendsto_atTop_mono (fun x ↦ ?_) htend
  have h1 := logSumExpPenalty_pos hσ hrho (x - M)
  have h2 := mul_le_logSumExpPenalty hσ hrho (m - x)
  rw [boxLogPenalty_def]
  linarith

end SmoothPenalties

section Witnesses

private lemma hasDerivAt_unitLogSumExp_shift (a b u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ logSumExpPenalty 1 1 (a * t + b))
      (a * Real.exp (a * u + b) / (1 + Real.exp (a * u + b))) u := by
  have hsub : HasDerivAt (fun t : ℝ ↦ a * t + b) a u := by
    simpa using ((hasDerivAt_id' u).const_mul a).add_const b
  have hraw := (hasDerivAt_logSumExpPenalty (σ := 1) (rho := 1) one_ne_zero (a * u + b)).comp u
    hsub
  refine hraw.congr_deriv ?_
  simp only [one_mul]
  ring

/-- **Positive 2-agent quadratic + log-penalty minimizer witness**: for heterogeneous quadratic
costs regularized with symmetric `boxLogPenalty (-1) 1 1 1` on `Fin 2` with budget `b = 0`,
each agent objective is strictly convex on `ℝ` and `xStar = 0` is the unique global minimizer
on `budgetHyperplane (Fin 2) 0`. -/
private theorem exists_isMinOn_budgetHyperplane_witness :
    let f : Fin 2 → ℝ → ℝ := fun i x ↦
      (if i = 0 then x ^ 2 else 2 * x ^ 2) + boxLogPenalty (-1) 1 1 1 x
    (∀ i : Fin 2, StrictConvexOn ℝ univ (f i)) ∧
    ∃ xStar ∈ budgetHyperplane (Fin 2) 0,
      IsMinOn (separableObj f) (budgetHyperplane (Fin 2) 0) xStar ∧
      (∀ y ∈ budgetHyperplane (Fin 2) 0,
        IsMinOn (separableObj f) (budgetHyperplane (Fin 2) 0) y → y = xStar) ∧
      xStar = 0 := by
  intro f
  have hpen_sc : StrictConvexOn ℝ univ (boxLogPenalty (-1) 1 1 1) :=
    strictConvexOn_boxLogPenalty zero_lt_one zero_lt_one
  have hquad_sc : ∀ i : Fin 2, StrictConvexOn ℝ univ
      (fun x : ℝ ↦ if i = 0 then x ^ 2 else 2 * x ^ 2) := by
    intro i
    fin_cases i
    · exact (strictConvexOn_iff_strictMono_deriv
          fun x ↦ by simpa using hasDerivAt_pow 2 x).mpr
        fun x y hxy ↦ by linarith
    · have h2 : StrongConvexOn univ (4 : ℝ) (fun x : ℝ ↦ 2 * x ^ 2) :=
        strongConvexOn_of_deriv2_ge convex_univ (g := fun x ↦ 4 * x) (g' := fun _ ↦ 4)
          (fun x _ ↦ by convert (hasDerivAt_pow 2 x).const_mul (2 : ℝ) using 1; ring)
          (fun x _ ↦ by simpa using (hasDerivAt_id x).const_mul (4 : ℝ)) (fun _ _ ↦ le_rfl)
      simpa using h2.strictConvexOn (by norm_num)
  have hf_sc : ∀ i : Fin 2, StrictConvexOn ℝ univ (f i) := fun i ↦ (hquad_sc i).add hpen_sc
  have hf_conv : ∀ i : Fin 2, ConvexOn ℝ univ (f i) := fun i ↦ (hf_sc i).convexOn
  let df : Fin 2 → ℝ → ℝ := fun i u ↦
    (if i = 0 then 2 * u else 4 * u) +
      (Real.exp (u - 1) / (1 + Real.exp (u - 1)) +
        (-1 * Real.exp (-1 * u + -1) / (1 + Real.exp (-1 * u + -1))))
  have hdf : ∀ i u, HasDerivAt (f i) (df i u) u := by
    intro i u
    have hp1 : HasDerivAt (fun t : ℝ ↦ logSumExpPenalty 1 1 (t - 1))
        (Real.exp (u - 1) / (1 + Real.exp (u - 1))) u := by
      simpa [sub_eq_add_neg] using hasDerivAt_unitLogSumExp_shift 1 (-1) u
    have hp2 : HasDerivAt (fun t : ℝ ↦ logSumExpPenalty 1 1 (-1 - t))
        (-1 * Real.exp (-1 * u + -1) / (1 + Real.exp (-1 * u + -1))) u := by
      simpa [sub_eq_add_neg, add_comm] using hasDerivAt_unitLogSumExp_shift (-1) (-1) u
    have hbox : HasDerivAt (boxLogPenalty (-1) 1 1 1)
        (Real.exp (u - 1) / (1 + Real.exp (u - 1)) +
          (-1 * Real.exp (-1 * u + -1) / (1 + Real.exp (-1 * u + -1)))) u :=
      hp1.fun_add hp2
    fin_cases i
    · have hq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      simpa [f, df] using hq.fun_add hbox
    · have hq : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * u) u := by
        convert (hasDerivAt_pow 2 u).const_mul (2 : ℝ) using 1
        ring
      simpa [f, df] using hq.fun_add hbox
  have hx0 : (0 : Fin 2 → ℝ) ∈ budgetHyperplane (Fin 2) 0 := by
    simp [mem_budgetHyperplane_iff]
  have hmin0 : IsMinOn (separableObj f) (budgetHyperplane (Fin 2) 0) 0 := by
    rw [isMinOn_separableObj_budgetHyperplane_iff hf_conv hdf hx0]
    refine ⟨0, fun i ↦ ?_⟩
    fin_cases i <;> · simp [df]; ring
  exact ⟨hf_sc, 0, hx0, hmin0, fun y hy hymin ↦
    subsingleton_isMinOn_separableObj_budgetHyperplane hf_sc hy hx0 hymin hmin0, rfl⟩

/-- **Coercivity-sharpness witness on `Fin 2`**: for `f 0 x = Real.exp (-x)` and
`f 1 x = Real.exp x` on `Fin 2`, every local objective `f i` is strictly convex on `ℝ`, yet
`separableObj f` has no minimizer on `budgetHyperplane (Fin 2) 0` because the objective decreases
strictly along `(t, -t)` as `t → +∞`. -/
private theorem not_exists_isMinOn_budgetHyperplane_exp_witness :
    let f : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then Real.exp (-x) else Real.exp x
    (∀ i : Fin 2, StrictConvexOn ℝ univ (f i)) ∧
    ¬ ∃ xStar ∈ budgetHyperplane (Fin 2) 0,
      IsMinOn (separableObj f) (budgetHyperplane (Fin 2) 0) xStar := by
  intro f
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · simpa [f] using
        strictConvexOn_comp_affine strictConvexOn_exp (neg_ne_zero.mpr one_ne_zero) 0
    · simpa [f] using strictConvexOn_exp
  · rintro ⟨xStar, hxStar, hmin⟩
    have hsum : xStar 0 + xStar 1 = 0 := by
      simpa [mem_budgetHyperplane_iff, Fin.sum_univ_two] using hxStar
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then xStar 0 + 1 else -(xStar 0 + 1)
    have hy : y ∈ budgetHyperplane (Fin 2) 0 := by
      simp [mem_budgetHyperplane_iff, Fin.sum_univ_two, y]
    have hle : separableObj f xStar ≤ separableObj f y := hmin hy
    have hobj_x : separableObj f xStar = 2 * Real.exp (-xStar 0) := by
      have hx1 : xStar 1 = -xStar 0 := by linarith
      simp only [separableObj_def, Fin.sum_univ_two, f, Fin.isValue, ↓reduceIte, Fin.reduceEq, hx1]
      ring
    have hobj_y : separableObj f y = 2 * Real.exp (-xStar 0 - 1) := by
      simp only [separableObj_def, Fin.sum_univ_two, f, y, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      ring_nf
    have hexp : Real.exp (-xStar 0 - 1) < Real.exp (-xStar 0) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith

end Witnesses

end PaperLib.Optimization
